module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16243.JackLimit

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The `3 × 3` Counterexample for Theorem 6.5 (Jack Limit Column Commutation)

This module formalizes the explicit `3 × 3` counterexample from Section 6.2 of Frieden and
Schreier-Aigner (`arXiv:2403.16243`, `degenerations.tex:377-511`) showing that Theorem 6.5 fails
without the at-most-one-`1`-per-column hypothesis:

- `jackCounterexampleA`: the `3 × 3` `{0, 1}`-matrix with two `1`-entries in column `2`.
- `jackCounterexampleT`: the semistandard Young tableau of shape `(2, 2)`.
- `dRSKJackPProb_jackCounterexampleA_eq_zero`: `dRSKJackPProb α jackCounterexampleA
  jackCounterexampleT = 0`.
- `dRSKJackPProb_jackCounterexampleA_swap`: after swapping columns `1` and `2`, the Jack-limit
  marginal `P`-tableau probability equals `α / (2 * (1 + α) ^ 2)`.
- `dRSKJackPProb_jackCounterexampleA_swap_ne`: for all `α > 0`, the swapped probability differs
  strictly from the original probability.

All definitions and theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators
open Finset YoungDiagram

/-- Local decidable equality on `YoungDiagram` for `JackCounterexample`. -/
local instance instDecidableEqYDJackCE : DecidableEq YoungDiagram := decidableEqYD

private theorem eq_of_le_of_card_eq {d₁ d₂ : YoungDiagram} (hle : d₁ ≤ d₂)
    (hcard : d₁.card = d₂.card) : d₁ = d₂ := by
  have heq : d₁.cells = d₂.cells :=
    Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr hle) hcard.ge
  ext c; simp only [mem_cells, heq]

private theorem interlacedBy_self (d : YoungDiagram) : d.InterlacedBy d :=
  interlacedBy_iff.mpr fun i ↦ ⟨d.rowLen_anti i (i + 1) (Nat.le_succ i), le_rfl⟩

private theorem isVerticalStrip_self (d : YoungDiagram) : d.IsVerticalStrip d :=
  isVerticalStrip_iff.mpr fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩

private theorem jackFwdProb_self_interlaced (α : ℝ) {lam rho : YoungDiagram}
    (h : lam.InterlacedBy rho) : jackFwdProb α lam rho rho lam = 1 := by
  have h1 := jackFwdProb_eq_one_of_empty α (isCompatiblePair_of_interlacedBy h)
  rwa [inf_eq_right.mpr h.le, sup_eq_left.mpr h.le] at h1

private theorem jackFwdProb_self_vertical (α : ℝ) {lam rho : YoungDiagram}
    (h : rho.IsVerticalStrip lam) : jackFwdProb α lam rho lam rho = 1 := by
  have hc : IsCompatiblePair lam rho := by
    rw [isCompatiblePair_def, inf_eq_left.mpr h.le]; exact ⟨interlacedBy_self lam, h⟩
  have h1 := jackFwdProb_eq_one_of_empty α hc
  rwa [inf_eq_left.mpr h.le, sup_eq_right.mpr h.le] at h1

private theorem sigma_ssyt_eq_of_subShape {m : ℕ} {d₁ d₂ : YoungDiagram}
    (T₁ : TauCeti.BoundedSSYT m d₁) (T₂ : TauCeti.BoundedSSYT m d₂)
    (h : ∀ i : Fin (m + 1), subShape T₁ i.1 = subShape T₂ i.1) :
    (⟨d₁, T₁⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) = ⟨d₂, T₂⟩ := by
  have hd : d₁ = d₂ := by
    have hm := h (Fin.last m); rw [Fin.val_last, subShape_self, subShape_self] at hm; exact hm
  subst hd; congr 1
  refine Subtype.ext (SemistandardYoungTableau.ext fun r c ↦ ?_)
  by_cases hmem : (r, c) ∈ d₁
  · have hle : ∀ (A B : TauCeti.BoundedSSYT m d₁),
        (∀ i : Fin (m + 1), subShape A i.1 = subShape B i.1) → B.1 r c ≤ A.1 r c := fun A B hab ↦
      Nat.lt_succ_iff.mp (mem_subShape.mp ((hab ⟨A.1 r c + 1, Nat.succ_lt_succ (A.2 r c hmem)⟩) ▸
        mem_subShape.mpr ⟨hmem, Nat.lt_succ_self _⟩)).2
    exact le_antisymm (hle T₂ T₁ fun i ↦ (h i).symm) (hle T₁ T₂ h)
  · rw [T₁.1.zeros hmem, T₂.1.zeros hmem]

private theorem toP_sigma_eq_iff_grid_last {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A)
    {lam : YoungDiagram} (P : TauCeti.BoundedSSYT m lam) :
    (⟨Λ.toShape, Λ.toP⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) = ⟨lam, P⟩ ↔
      ∀ i : Fin (m + 1), Λ.grid i (Fin.last n) = subShape P i.1 := by
  refine ⟨fun h i ↦ ?_,
    fun h ↦ sigma_ssyt_eq_of_subShape Λ.toP P fun i ↦ (Λ.subShape_toP i).trans (h i)⟩
  rw [← Λ.subShape_toP i]
  exact (show ∀ {d₁ d₂ : YoungDiagram} (T₁ : TauCeti.BoundedSSYT m d₁)
      (T₂ : TauCeti.BoundedSSYT m d₂), (⟨d₁, T₁⟩ : Σ d, _) = ⟨d₂, T₂⟩ →
      subShape T₁ i.1 = subShape T₂ i.1 from by rintro d _ T₁ T₂ h'; cases h'; rfl) Λ.toP P h

section Counterexample

/-- The `3 × 3` matrix `A = [[0, 0, 1], [1, 1, 0], [0, 0, 1]]` from Section 6.2
(`degenerations.tex:377-381`), which has two `1`-entries in column `2`. -/
def jackCounterexampleA : BoolMatrix 3 3 :=
  Matrix.of ![![false, false, true], ![true, true, false], ![false, false, true]]

/-- The semistandard Young tableau `T = [[0, 1], [1, 2]]` (1-indexed `1 2 / 2 3`) of shape `(2, 2)`
from Section 6.2 (`degenerations.tex:385`). -/
def jackCounterexampleT : TauCeti.BoundedSSYT 3 (rectDiagram 2 2) :=
  ⟨{ entry := fun r c ↦ if r < 2 ∧ c < 2 then r + c else 0
     row_weak' := fun hlt hmem ↦ by have h2 := mem_rectDiagram.mp hmem; split_ifs <;> omega
     col_strict' := fun hlt hmem ↦ by have h2 := mem_rectDiagram.mp hmem; split_ifs <;> omega
     zeros' := fun hnot ↦ by
       split_ifs with h
       · exact absurd (mem_rectDiagram.mpr h) hnot
       · rfl },
    fun r c hmem ↦ by
      have h := mem_rectDiagram.mp hmem
      change (if r < 2 ∧ c < 2 then r + c else 0) < 3; split_ifs <;> omega⟩

private def yd1 : YoungDiagram := rectDiagram 1 1
private def yd2 : YoungDiagram := rectDiagram 1 2
private def yd11 : YoungDiagram := rectDiagram 2 1
private def yd22 : YoungDiagram := rectDiagram 2 2
private def yd21 : YoungDiagram := yd2.addCell (1, 0)

private theorem card_rectDiagram (a b : ℕ) : (rectDiagram a b).card = a * b := by
  have h : (rectDiagram a b).cells = Finset.range a ×ˢ Finset.range b := by
    ext ⟨r, c⟩; simp [mem_rectDiagram]
  rw [YoungDiagram.card, h, Finset.card_product, Finset.card_range, Finset.card_range]

private theorem rowLen_rectDiagram (a b r : ℕ) :
    (rectDiagram a b).rowLen r = if r < a then b else 0 := by
  split_ifs with hr
  · refine le_antisymm ?_ (le_rowLen_of_forall_mem fun c hc ↦ mem_rectDiagram.mpr ⟨hr, hc⟩)
    by_contra h; push Not at h
    exact absurd (mem_rectDiagram.mp (mem_iff_lt_rowLen.mpr h)).2 (by omega)
  · refine le_antisymm ?_ (Nat.zero_le _)
    by_contra h; push Not at h
    exact absurd (mem_rectDiagram.mp (mem_iff_lt_rowLen.mpr h)).1 hr

private theorem colLen_zero_le {d : YoungDiagram} (k : ℕ) (h : (k, 0) ∉ d) : d.colLen 0 ≤ k := by
  by_contra hc; push Not at hc; exact h (mem_iff_lt_colLen.mpr hc)

private theorem isAddable_mk {d : YoungDiagram} {r c : ℕ} (hnot : (r, c) ∉ d)
    (hlt : ∀ r' c', r' ≤ r → c' ≤ c → ¬(r' = r ∧ c' = c) → (r', c') ∈ d) :
    d.IsAddable (r, c) :=
  (isAddable_def d (r, c)).mpr ⟨hnot, fun ⟨r', c'⟩ h ↦ by
    rcases lt_iff_le_and_ne.mp h with ⟨⟨h1, h2⟩, hne⟩
    exact hlt r' c' h1 h2 (by simpa [Prod.mk.injEq] using hne)⟩

private theorem isAddable_bot_00 : (⊥ : YoungDiagram).IsAddable (0, 0) :=
  isAddable_mk (YoungDiagram.notMem_bot _) fun _ _ _ _ _ ↦ by omega

private theorem isAddable_yd1_01 : yd1.IsAddable (0, 1) :=
  isAddable_mk (by simp [yd1]) fun _ _ _ _ _ ↦ mem_rectDiagram.mpr ⟨by omega, by omega⟩

private theorem isAddable_yd2_10 : yd2.IsAddable (1, 0) :=
  isAddable_mk (by simp [yd2]) fun _ _ _ _ _ ↦ mem_rectDiagram.mpr ⟨by omega, by omega⟩

private theorem mem_yd21 {c : ℕ × ℕ} : c ∈ yd21 ↔ (c.1 < 1 ∧ c.2 < 2) ∨ c = (1, 0) := by
  rw [yd21, isAddable_yd2_10.mem_addCell_iff, yd2, mem_rectDiagram]

private theorem rowLen_yd21 (r : ℕ) :
    yd21.rowLen r = if r = 0 then 2 else if r = 1 then 1 else 0 := by
  rw [yd21, isAddable_yd2_10.rowLen_addCell, yd2, rowLen_rectDiagram]; split_ifs <;> omega

private theorem isAddable_yd21_11 : yd21.IsAddable (1, 1) :=
  isAddable_mk (by simp [mem_yd21]) fun _ _ _ _ _ ↦ by rw [mem_yd21, Prod.mk.injEq]; omega

private theorem yd1_eq_bot_add : yd1 = (⊥ : YoungDiagram).addCell (0, 0) := by
  ext ⟨r, c⟩
  simp only [mem_cells, isAddable_bot_00.mem_addCell_iff, yd1, mem_rectDiagram,
    YoungDiagram.notMem_bot, false_or, Prod.mk.injEq]; omega

private theorem yd2_eq_yd1_add : yd2 = yd1.addCell (0, 1) := by
  ext ⟨r, c⟩; rw [mem_cells, mem_cells, isAddable_yd1_01.mem_addCell_iff]
  simp only [yd2, yd1, mem_rectDiagram, Prod.mk.injEq]; omega

private theorem yd22_eq_yd21_add : yd22 = yd21.addCell (1, 1) := by
  ext ⟨r, c⟩; rw [mem_cells, mem_cells, isAddable_yd21_11.mem_addCell_iff]
  simp only [yd22, mem_rectDiagram, mem_yd21, Prod.mk.injEq]; omega

private theorem yd21_transpose : yd21.transpose = yd21 := by
  ext ⟨r, c⟩; simp only [mem_cells, mem_transpose, mem_yd21, Prod.swap, Prod.mk.injEq]; omega

private theorem card_yd21 : yd21.card = 3 := by
  rw [yd21, isAddable_yd2_10.card_addCell, yd2, card_rectDiagram]

private theorem rowI_eq_image (rho : YoungDiagram) (M : ℕ) :
    rowI rho M = (Finset.range M).image fun k ↦ (-(rho.rowLen k : ℤ), (k : ℤ) + 1) := by
  ext p; simp [mem_rowI_iff]

private theorem rowO_eq_image (lam : YoungDiagram) (M : ℕ) :
    rowO lam M = (Finset.range (M + 1)).image fun r ↦ (-(lam.rowLen r : ℤ), (r : ℤ)) := by
  ext p; simp [mem_rowO_iff]

private theorem subShape_counterexampleT :
    subShape jackCounterexampleT 0 = ⊥ ∧ subShape jackCounterexampleT 1 = yd1 ∧
    subShape jackCounterexampleT 2 = yd21 ∧ subShape jackCounterexampleT 3 = yd22 := by
  have he : ∀ r c : ℕ, jackCounterexampleT.1 r c = if r < 2 ∧ c < 2 then r + c else 0 :=
    fun _ _ ↦ rfl
  refine ⟨subShape_zero _, ?_, ?_, subShape_self _⟩
  · ext ⟨r, c⟩; simp only [mem_cells, mem_subShape, yd1, mem_rectDiagram, he]; split_ifs <;> omega
  · ext ⟨r, c⟩; simp only [mem_cells, mem_subShape, mem_yd21, mem_rectDiagram, he, Prod.mk.injEq]
    split_ifs <;> omega

/-- **Counterexample part 1 (`degenerations.tex:383-387`)**: no dual growth associated with
`jackCounterexampleA` has `P`-tableau `jackCounterexampleT`, so its Jack-limit probability is `0`.
-/
theorem dRSKJackPProb_jackCounterexampleA_eq_zero (α : ℝ) :
    dRSKJackPProb α jackCounterexampleA jackCounterexampleT = 0 := by
  classical
  rw [dRSKJackPProb_def]; refine Finset.sum_eq_zero fun Λ _ ↦ ?_
  suffices hne : (⟨Λ.toShape, Λ.toP⟩ : Σ d, TauCeti.BoundedSSYT 3 d) ≠
      ⟨rectDiagram 2 2, jackCounterexampleT⟩ by simp [hne]
  intro heq
  have hshape : Λ.grid 3 3 = rectDiagram 2 2 :=
    DualGrowth.toShape_def Λ ▸ congrArg Sigma.fst heq
  have hg12 : Λ.grid 1 2 = ⊥ := by
    have hc : (Λ.grid 1 2).card = 0 := by rw [Λ.card_eq, nwCount_def]; decide
    rw [YoungDiagram.card, Finset.card_eq_zero] at hc; ext c; simp [hc]
  have hrow1_22 : (Λ.grid 2 2).rowLen 1 = 0 := by
    have hint := (Λ.interlaced_row 1 2).rowLen_succ_le 0
    have h0 : (Λ.grid 1 2).rowLen 0 = 0 := by rw [hg12]; simp
    change (Λ.grid 2 2).rowLen 1 ≤ (Λ.grid 1 2).rowLen 0 at hint; omega
  have hg32_eq : Λ.grid 3 2 = Λ.grid 2 2 :=
    (eq_of_le_of_card_eq (Λ.interlaced_row 2 2).le (by
      change (Λ.grid 2 2).card = (Λ.grid 3 2).card
      rw [Λ.card_eq, Λ.card_eq, nwCount_def, nwCount_def]; decide)).symm
  have hvert := (Λ.vertical_col 3 2).rowLen_le_succ 1
  change (Λ.grid 3 3).rowLen 1 ≤ (Λ.grid 3 2).rowLen 1 + 1 at hvert
  rw [hshape, hg32_eq, hrow1_22, rowLen_rectDiagram] at hvert; simp at hvert

private theorem jackFwdProb_eq_one_of_remCount_zero (α : ℝ) {lam rho nu : YoungDiagram}
    (hcompat : IsCompatiblePair lam rho) (hrem : remCount lam rho = 0)
    {s : ℕ × ℕ} (hs : s ∈ addableCorners lam rho) (hnu : nu = (lam ⊔ rho).addCell s) :
    jackFwdProb α lam rho (lam ⊓ rho) nu = 1 := by
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (image_addCorner lam rho hcompat ▸ hs)
  have hp := jackFwdProb_muOfIdx_nuOfIdx α hcompat ∅ {j}
  rw [show muOfIdx lam rho ∅ = lam ⊓ rho by simp [muOfIdx_def, muOfCorners_empty],
    show nuOfIdx lam rho hcompat {j} = nu by
      rw [nuOfIdx_def, Finset.image_singleton, hj, nuOfCorners_singleton hs, hnu],
    jackFwdProbIdx_def] at hp
  have hSc : ({j} : Finset (Fin (remCount lam rho + 1)))ᶜ = ∅ := by
    ext x; simp only [Finset.mem_compl, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_not]
    exact Fin.ext (by have := x.isLt; have := j.isLt; omega)
  have hRc : (∅ : Finset (Fin (remCount lam rho)))ᶜ = ∅ := by ext x; exact absurd x.isLt (by omega)
  simpa [hSc, hRc] using hp

private theorem pair_iv {d₁ d₂ : YoungDiagram}
    (h : ∀ r : ℕ, d₁.rowLen (r + 1) ≤ d₂.rowLen r ∧ d₂.rowLen r ≤ d₁.rowLen r ∧
      d₁.rowLen r ≤ d₂.rowLen r + 1) : d₁.InterlacedBy d₂ ∧ d₁.IsVerticalStrip d₂ :=
  ⟨interlacedBy_iff.mpr fun r ↦ ⟨(h r).1, (h r).2.1⟩,
   isVerticalStrip_iff.mpr fun r ↦ ⟨(h r).2.1, (h r).2.2⟩⟩
private theorem iv_1_bot : yd1.InterlacedBy ⊥ ∧ yd1.IsVerticalStrip ⊥ :=
  pair_iv fun r ↦ by rcases r with _ | _ | r <;> simp [yd1, rowLen_rectDiagram]
private theorem iv_2_1 : yd2.InterlacedBy yd1 ∧ yd2.IsVerticalStrip yd1 :=
  pair_iv fun r ↦ by rcases r with _ | _ | r <;> simp [yd1, yd2, rowLen_rectDiagram]
private theorem iv_11_1 : yd11.InterlacedBy yd1 ∧ yd11.IsVerticalStrip yd1 :=
  pair_iv fun r ↦ by rcases r with _ | _ | r <;> simp [yd1, yd11, rowLen_rectDiagram]
private theorem iv_21_1 : yd21.InterlacedBy yd1 ∧ yd21.IsVerticalStrip yd1 :=
  pair_iv fun r ↦ by rcases r with _ | _ | r <;> simp [yd1, rowLen_rectDiagram, rowLen_yd21]
private theorem iv_21_2 : yd21.InterlacedBy yd2 ∧ yd21.IsVerticalStrip yd2 :=
  pair_iv fun r ↦ by rcases r with _ | _ | r <;> simp [yd2, rowLen_rectDiagram, rowLen_yd21]
private theorem iv_21_11 : yd21.InterlacedBy yd11 ∧ yd21.IsVerticalStrip yd11 :=
  pair_iv fun r ↦ by rcases r with _ | _ | r <;> simp [yd11, rowLen_rectDiagram, rowLen_yd21]
private theorem iv_22_21 : yd22.InterlacedBy yd21 ∧ yd22.IsVerticalStrip yd21 :=
  pair_iv fun r ↦ by rcases r with _ | _ | r <;> simp [yd22, rowLen_rectDiagram, rowLen_yd21]

private theorem jackFwdProb_1_1_bot_2 {α : ℝ} (hα : 0 < α) :
    jackFwdProb α yd1 yd1 ⊥ yd2 = 1 / (α + 1) := by
  have hbot : (⊥ : YoungDiagram) = yd1.erase (0, 0) := by
    rw [yd1_eq_bot_add, isAddable_bot_00.erase_addCell]
  have hrem : (0, 0) ∈ removableCorners yd1 yd1 := by
    rw [mem_removableCorners, isRemovableCorner_iff, inf_idem, ← hbot]
    exact ⟨yd1_eq_bot_add ▸ isAddable_bot_00.isCorner_addCell, iv_1_bot.1, iv_1_bot.2⟩
  have hadd : (0, 1) ∈ addableCorners yd1 yd1 := by
    rw [mem_addableCorners, isAddableCorner_iff, sup_idem, ← yd2_eq_yd1_add]
    exact ⟨isAddable_yd1_01, iv_2_1.2, iv_2_1.1⟩
  rw [hbot, yd2_eq_yd1_add, jackFwdProb_singleton_singleton_rowSet hα (interlacedBy_self yd1)
    hrem hadd (colLen_zero_le 1 (by simp [yd1]))]
  rw [show (rowI yd1 1).erase (ptUL (0, 0)) = ∅ by
        simp [rowI_eq_image, yd1, rowLen_rectDiagram, ptUL_def],
      show (rowO yd1 1).erase (ptLR (0, 1)) = {ptLR (1, 0)} by
        rw [rowO_eq_image, show Finset.range 2 = {0, 1} by decide]
        simp [yd1, rowLen_rectDiagram, ptLR_def]]
  simp only [Finset.prod_empty, Finset.prod_singleton, jackCoord_ptLR]; ring_nf
  have h1 : 1 + α ≠ 0 := (by linarith); have h2 : -1 - α ≠ 0 := (by linarith); field_simp; ring

private theorem jackFwdProb_2_1_1_21 {α : ℝ} (hα : 0 < α) :
    jackFwdProb α yd2 yd1 yd1 yd21 = α / (2 * α + 1) := by
  have hadd : (1, 0) ∈ addableCorners yd2 yd1 := by
    rw [mem_addableCorners, isAddableCorner_iff, sup_eq_left.mpr iv_2_1.1.le,
      show yd2.addCell (1, 0) = yd21 from rfl]
    exact ⟨isAddable_yd2_10, iv_21_2.2, iv_21_1.1⟩
  rw [show yd21 = yd2.addCell (1, 0) from rfl,
    jackFwdProb_empty_singleton_rowSet hα iv_2_1.1 hadd (colLen_zero_le 1 (by simp [yd1]))]
  rw [show rowI yd1 1 = {ptUL (0, 0)} by simp [rowI_eq_image, yd1, rowLen_rectDiagram, ptUL_def],
      show (rowO yd2 1).erase (ptLR (1, 0)) = {ptLR (0, 2)} by
        rw [rowO_eq_image, show Finset.range 2 = {0, 1} by decide]
        simp only [yd2, rowLen_rectDiagram, ptLR_def, Finset.image_insert, Finset.image_singleton,
          CharP.cast_eq_zero, Nat.cast_one]
        decide]
  simp only [Finset.prod_singleton, jackCoord_ptLR, jackCoord_ptUL]; ring_nf

private theorem jackFwdProb_21_21_2_22 {α : ℝ} (hα : 0 < α) :
    jackFwdProb α yd21 yd21 yd2 yd22 = (2 * α + 1) / (2 * (α + 1) ^ 2) := by
  have hrem : (1, 0) ∈ removableCorners yd21 yd21 := by
    rw [mem_removableCorners, isRemovableCorner_iff, inf_idem,
      show yd21.erase (1, 0) = yd2 from isAddable_yd2_10.erase_addCell]
    exact ⟨isAddable_yd2_10.isCorner_addCell, iv_21_2.1, iv_21_2.2⟩
  have hadd : (1, 1) ∈ addableCorners yd21 yd21 := by
    rw [mem_addableCorners, isAddableCorner_iff, sup_idem, ← yd22_eq_yd21_add]
    exact ⟨isAddable_yd21_11, iv_22_21.2, iv_22_21.1⟩
  rw [show yd2 = yd21.erase (1, 0) from isAddable_yd2_10.erase_addCell.symm, yd22_eq_yd21_add,
    jackFwdProb_singleton_singleton_rowSet hα (interlacedBy_self yd21) hrem hadd
      (colLen_zero_le 2 (by simp [mem_yd21]))]
  have hne : ptLR (0, 2) ≠ ptLR (2, 0) := by intro h; simp [ptLR_def] at h
  rw [show (rowI yd21 2).erase (ptUL (1, 0)) = {ptUL (0, 1)} by
        rw [rowI_eq_image, show Finset.range 2 = {0, 1} by decide]
        simp only [rowLen_yd21, ptUL_def, Finset.image_insert, Finset.image_singleton,
          CharP.cast_eq_zero, zero_add, Nat.cast_one, Int.reduceAdd]
        decide,
      show (rowO yd21 2).erase (ptLR (1, 1)) = {ptLR (0, 2), ptLR (2, 0)} by
        rw [rowO_eq_image, show Finset.range 3 = {0, 1, 2} by decide]
        ext p; simp [rowLen_yd21, ptLR_def]; grind,
      Finset.prod_singleton, Finset.prod_singleton, Finset.prod_pair hne, Finset.prod_pair hne]
  simp only [jackCoord_ptLR, jackCoord_ptUL]; ring_nf
  have h1 : α ≠ 0 := hα.ne'; have h2 : 1 + α ≠ 0 := (by linarith)
  have h3 : -1 - α * 2 - α ^ 2 ≠ 0 := by have : 0 < (α + 1) ^ 2 := (by positivity); nlinarith
  field_simp; ring

private def counterexampleA' : BoolMatrix 3 3 := swapAdjCols jackCounterexampleA 1 (by omega)

private theorem counterexampleA'_eq :
    counterexampleA' =
      Matrix.of ![![false, true, false], ![true, false, true], ![false, true, false]] := by
  ext i j
  rw [counterexampleA', swapAdjCols_apply]
  fin_cases i <;> fin_cases j <;> decide

private def counterexampleGrowth (mid : YoungDiagram) (hmid_card : mid.card = 2)
    (h1 : mid.InterlacedBy yd1) (h2 : mid.IsVerticalStrip yd1)
    (h3 : yd21.InterlacedBy mid) (h4 : yd21.IsVerticalStrip mid) :
    DualGrowth counterexampleA' where
  grid i j := match i.1, j.1 with
    | 0, _ => ⊥ | _, 0 => ⊥ | 1, 1 => ⊥
    | 1, 2 => yd1 | 1, 3 => yd1 | 2, 1 => yd1 | 2, 2 => mid | 2, 3 => yd21
    | 3, 1 => yd1 | 3, 2 => yd21 | 3, 3 => yd22 | _, _ => ⊥
  interlaced_row i j := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact interlacedBy_self _ | exact iv_1_bot.1 | exact iv_21_1.1 | exact iv_22_21.1
      | exact h1 | exact h3
  vertical_col i j := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact isVerticalStrip_self _ | exact iv_1_bot.2 | exact iv_21_1.2 | exact iv_22_21.2
      | exact h2 | exact h4
  card_eq i j := by
    have hc0 : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
    have hc1 : yd1.card = 1 := card_rectDiagram 1 1
    have hc22 : yd22.card = 4 := card_rectDiagram 2 2
    fin_cases i <;> fin_cases j <;>
      (simp only [hc0, hc1, hmid_card, card_yd21, hc22, nwCount_def, counterexampleA'_eq]; decide)

private def growth1 : DualGrowth (swapAdjCols jackCounterexampleA 1 (by omega)) :=
  counterexampleGrowth yd2 (card_rectDiagram 1 2) iv_2_1.1 iv_2_1.2 iv_21_2.1 iv_21_2.2

private def growth2 : DualGrowth (swapAdjCols jackCounterexampleA 1 (by omega)) :=
  counterexampleGrowth yd11 (card_rectDiagram 2 1) iv_11_1.1 iv_11_1.2 iv_21_11.1 iv_21_11.2

/-- **Counterexample part 2 (`degenerations.tex:388-511`)**: after interchanging columns `1` and `2`
of `jackCounterexampleA`, the Jack-limit probability of obtaining `jackCounterexampleT` as the
`P`-tableau equals `α / (2 * (1 + α) ^ 2)`. -/
theorem dRSKJackPProb_jackCounterexampleA_swap {α : ℝ} (hα : 0 < α) :
    dRSKJackPProb α (swapAdjCols jackCounterexampleA 1 (by omega)) jackCounterexampleT =
      α / (2 * (1 + α) ^ 2) := by
  classical
  set A' := swapAdjCols jackCounterexampleA 1 (by omega)
  have hA'_eq : A' =
      Matrix.of ![![false, true, false], ![true, false, true], ![false, true, false]] :=
    counterexampleA'_eq
  have h12_ne : growth1 ≠ growth2 := fun h ↦ by
    have h22 : yd2 = yd11 := congrArg (fun Λ : DualGrowth A' ↦ Λ.grid 2 2) h
    exact (by simp [yd11] : (0, 1) ∉ yd11) (h22 ▸ mem_rectDiagram.mpr ⟨by omega, by omega⟩)
  have hT_sub := subShape_counterexampleT
  have hP1 : (⟨growth1.toShape, growth1.toP⟩ : Σ d, TauCeti.BoundedSSYT 3 d) =
      ⟨rectDiagram 2 2, jackCounterexampleT⟩ :=
    (toP_sigma_eq_iff_grid_last _ _).mpr fun i ↦ by
      fin_cases i <;> simp only [growth1, counterexampleGrowth, Fin.val_last, hT_sub]
  have hP2 : (⟨growth2.toShape, growth2.toP⟩ : Σ d, TauCeti.BoundedSSYT 3 d) =
      ⟨rectDiagram 2 2, jackCounterexampleT⟩ :=
    (toP_sigma_eq_iff_grid_last _ _).mpr fun i ↦ by
      fin_cases i <;> simp only [growth2, counterexampleGrowth, Fin.val_last, hT_sub]
  have hmem_pair : ∀ Λ : DualGrowth A',
      (⟨Λ.toShape, Λ.toP⟩ : Σ d, TauCeti.BoundedSSYT 3 d) =
        ⟨rectDiagram 2 2, jackCounterexampleT⟩ → Λ = growth1 ∨ Λ = growth2 := by
    intro Λ hP
    have hcol3 := (toP_sigma_eq_iff_grid_last Λ jackCounterexampleT).mp hP
    have hrect_le : ∀ {d : YoungDiagram} {a b : ℕ}, (a, b) ∈ d → rectDiagram (a + 1) (b + 1) ≤ d :=
      fun {d} _ _ hm ⟨r, s⟩ h ↦ d.up_left_mem (by have := (mem_rectDiagram.mp h).1; omega)
        (by have := (mem_rectDiagram.mp h).2; omega) hm
    have hyd1_eq : ∀ d : YoungDiagram, d.card = 1 → d = yd1 := fun d hc ↦ by
      obtain ⟨c, hcm⟩ := Finset.card_pos.mp (by omega : 0 < d.card)
      have h00 : (0, 0) ∈ d :=
        d.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) ((mem_cells _).mp hcm)
      exact (eq_of_le_of_card_eq (hrect_le h00) (by rw [card_rectDiagram, hc])).symm
    have hg11 : Λ.grid 1 1 = ⊥ := by
      have hc : (Λ.grid 1 1).card = 0 := by rw [Λ.card_eq, nwCount_def, hA'_eq]; decide
      rw [YoungDiagram.card, Finset.card_eq_zero] at hc; ext c; simp [hc]
    have hg12 : Λ.grid 1 2 = yd1 := hyd1_eq _ (by rw [Λ.card_eq, nwCount_def, hA'_eq]; decide)
    have hg21 : Λ.grid 2 1 = yd1 := hyd1_eq _ (by rw [Λ.card_eq, nwCount_def, hA'_eq]; decide)
    have hg31 : Λ.grid 3 1 = yd1 := hyd1_eq _ (by rw [Λ.card_eq, nwCount_def, hA'_eq]; decide)
    have hg13 : Λ.grid 1 3 = yd1 := (hcol3 1).trans hT_sub.2.1
    have hg23 : Λ.grid 2 3 = yd21 := (hcol3 2).trans hT_sub.2.2.1
    have hg33 : Λ.grid 3 3 = yd22 := (hcol3 3).trans hT_sub.2.2.2
    have hg32 : Λ.grid 3 2 = yd21 := by
      have hle : Λ.grid 3 2 ≤ yd22 := hg33 ▸ (Λ.vertical_col 3 2).le
      have hc32 : (Λ.grid 3 2).card = 3 := by rw [Λ.card_eq, nwCount_def, hA'_eq]; decide
      have h11 : (1, 1) ∉ Λ.grid 3 2 := fun hm ↦ by
        have := Finset.card_le_card (cells_subset_iff.mpr (hrect_le hm))
        change (rectDiagram 2 2).card ≤ (Λ.grid 3 2).card at this
        rw [card_rectDiagram] at this; omega
      exact eq_of_le_of_card_eq (fun ⟨r, s⟩ hm ↦ by
        have h2 := mem_rectDiagram.mp (hle hm); rw [mem_yd21, Prod.mk.injEq]
        by_contra hc; exact h11 (by convert hm <;> omega)) (by rw [hc32, card_yd21])
    have hg22_cases : Λ.grid 2 2 = yd2 ∨ Λ.grid 2 2 = yd11 := by
      have hc22 : (Λ.grid 2 2).card = 2 := by rw [Λ.card_eq, nwCount_def, hA'_eq]; decide
      have hle : Λ.grid 2 2 ≤ yd21 := hg32 ▸ (Λ.interlaced_row 2 2).le
      by_cases h01 : (0, 1) ∈ Λ.grid 2 2
      · exact Or.inl (eq_of_le_of_card_eq (hrect_le h01) (by rw [card_rectDiagram, hc22])).symm
      · by_cases h10 : (1, 0) ∈ Λ.grid 2 2
        · exact Or.inr (eq_of_le_of_card_eq (hrect_le h10) (by rw [card_rectDiagram, hc22])).symm
        · exfalso
          have hsub : Λ.grid 2 2 ≤ yd1 := fun ⟨r, s⟩ hm ↦ by
            have h1 := mem_yd21.mp (hle hm); simp only [Prod.mk.injEq] at h1
            refine mem_rectDiagram.mpr ⟨?_, ?_⟩ <;> by_contra hc
            · exact h10 (by convert hm <;> omega)
            · exact h01 (by convert hm <;> omega)
          have := Finset.card_le_card (cells_subset_iff.mpr hsub)
          change (Λ.grid 2 2).card ≤ yd1.card at this; rw [yd1, card_rectDiagram] at this; omega
    refine hg22_cases.imp (fun h22 ↦ ?_) (fun h22 ↦ ?_) <;>
      (ext i j c; fin_cases i <;> fin_cases j <;>
        simp [growth1, growth2, counterexampleGrowth, Λ.grid_zero_left, Λ.grid_zero_right,
          hg11, hg12, hg13, hg21, hg23, hg31, hg32, hg33, h22])
  rw [dRSKJackPProb_def, show (∑ Λ : DualGrowth A',
      if (⟨Λ.toShape, Λ.toP⟩ : Σ d, TauCeti.BoundedSSYT 3 d) =
        ⟨rectDiagram 2 2, jackCounterexampleT⟩
      then dualGrowthJackFwdProb α Λ else 0) =
      dualGrowthJackFwdProb α growth1 + dualGrowthJackFwdProb α growth2 by
    rw [← Finset.sum_subset (Finset.subset_univ ({growth1, growth2} : Finset (DualGrowth A'))),
      Finset.sum_pair h12_ne]
    · simp only [hP1, hP2, ↓reduceIte]
    · intro Λ _ hnot; split_ifs with hp
      · exfalso; rcases hmem_pair Λ hp with rfl | rfl <;> simp at hnot
      · rfl]
  have hprob1 : ∀ {β : ℝ}, 0 < β → dualGrowthJackFwdProb β growth1 = β / (2 * (1 + β) ^ 3) := by
    intro β hβ; rw [dualGrowthJackFwdProb_def]
    simp only [Fin.prod_univ_three, growth1, counterexampleGrowth, Fin.val_succ, Fin.val_castSucc,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    have hb00 : jackFwdProb β ⊥ ⊥ ⊥ ⊥ = 1 := jackFwdProb_self_interlaced β (interlacedBy_self ⊥)
    have hb01 : jackFwdProb β ⊥ ⊥ ⊥ yd1 = 1 := by
      have hrem : remCount (⊥ : YoungDiagram) ⊥ = 0 :=
        remCount_def ⊥ ⊥ ▸ Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
          fun c hc ↦ YoungDiagram.notMem_bot c (removableCorners_subset_cells ⊥ ⊥ hc))
      have hadd : (0, 0) ∈ addableCorners (⊥ : YoungDiagram) ⊥ := by
        rw [mem_addableCorners, isAddableCorner_iff, sup_idem, ← yd1_eq_bot_add]
        exact ⟨isAddable_bot_00, iv_1_bot.2, iv_1_bot.1⟩
      simpa [inf_idem, sup_idem] using jackFwdProb_eq_one_of_remCount_zero β
        (isCompatiblePair_of_interlacedBy (interlacedBy_self ⊥)) hrem hadd yd1_eq_bot_add
    have hb02 : jackFwdProb β yd1 ⊥ ⊥ yd1 = 1 := jackFwdProb_self_interlaced β iv_1_bot.1
    have hb20 : jackFwdProb β ⊥ yd1 ⊥ yd1 = 1 := jackFwdProb_self_vertical β iv_1_bot.2
    have hb21 : jackFwdProb β yd1 yd2 yd1 yd21 = 1 := by
      have h12 : yd1 ≤ yd2 := iv_2_1.1.le
      have hcompat : IsCompatiblePair yd1 yd2 := by
        rw [isCompatiblePair_def, inf_eq_left.mpr h12]; exact ⟨interlacedBy_self yd1, iv_2_1.2⟩
      have hadd : (1, 0) ∈ addableCorners yd1 yd2 := by
        rw [mem_addableCorners, isAddableCorner_iff, sup_eq_right.mpr h12,
          show yd2.addCell (1, 0) = yd21 from rfl]
        exact ⟨isAddable_yd2_10, iv_21_1.2, iv_21_2.1⟩
      have hrem : remCount yd1 yd2 = 0 :=
        remCount_def yd1 yd2 ▸ Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
          fun c hc ↦ by
            have hcm := isRemovableCorner_iff.mp (mem_removableCorners.mp hc)
            rw [inf_eq_left.mpr h12] at hcm
            obtain rfl : c = (0, 0) := by have := mem_rectDiagram.mp hcm.1.mem; ext <;> omega
            rw [show yd1.erase (0, 0) = ⊥ by rw [yd1_eq_bot_add, isAddable_bot_00.erase_addCell]]
              at hcm
            have := hcm.2.2.rowLen_le_succ 0; rw [yd2, rowLen_rectDiagram] at this; simp at this)
      simpa [inf_eq_left.mpr h12] using jackFwdProb_eq_one_of_remCount_zero β hcompat hrem hadd
        (by rw [sup_eq_right.mpr h12]; rfl)
    rw [hb00, hb01, hb02, jackFwdProb_1_1_bot_2 hβ, jackFwdProb_2_1_1_21 hβ, hb20, hb21,
      jackFwdProb_21_21_2_22 hβ]
    have h1 : β + 1 ≠ 0 := (by linarith); have h2 : 2 * β + 1 ≠ 0 := (by linarith)
    field_simp; ring
  have hsymm : A'.transpose = A' := by
    rw [hA'_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have htr_g : dualGrowthJackFwdProb α growth2 = dualGrowthJackFwdProb α⁻¹ growth1 := by
    have htr_eq : growth2 = cast (congrArg DualGrowth hsymm) growth1.transpose := by
      ext i j c; rw [DualGrowth.dualGrowth_cast_grid hsymm, DualGrowth.transpose_grid]
      fin_cases i <;> fin_cases j <;>
        simp [growth1, growth2, counterexampleGrowth, transpose_bot_yd, yd1, yd2, yd11, yd22,
          yd21_transpose]
    have hcast : ∀ {B₁ B₂ : BoolMatrix 3 3} (heq : B₁ = B₂) (Λ : DualGrowth B₁),
        dualGrowthJackFwdProb α (cast (congrArg DualGrowth heq) Λ) =
          dualGrowthJackFwdProb α Λ := by rintro B _ rfl Λ; rfl
    rw [htr_eq, hcast hsymm, dualGrowthJackFwdProb_transpose hα]
  have hprob2 : dualGrowthJackFwdProb α growth2 = α ^ 2 / (2 * (1 + α) ^ 3) := by
    rw [htr_g, hprob1 (inv_pos.mpr hα)]
    have h1 : α ≠ 0 := hα.ne'; have h2 : 1 + α⁻¹ ≠ 0 := (by positivity)
    have h3 : 1 + α ≠ 0 := (by linarith); field_simp; ring
  rw [hprob1 hα, hprob2]; have h1 : 1 + α ≠ 0 := (by linarith); field_simp

/-- The `3 × 3` counterexample demonstrates that Theorem 6.5 does not extend to general
`{0, 1}`-matrices: swapping columns `1` and `2` of `jackCounterexampleA` strictly changes the
Jack-limit marginal `P`-tableau probability of `jackCounterexampleT`. -/
theorem dRSKJackPProb_jackCounterexampleA_swap_ne {α : ℝ} (hα : 0 < α) :
    dRSKJackPProb α (swapAdjCols jackCounterexampleA 1 (by omega)) jackCounterexampleT ≠
      dRSKJackPProb α jackCounterexampleA jackCounterexampleT := by
  rw [dRSKJackPProb_jackCounterexampleA_swap hα, dRSKJackPProb_jackCounterexampleA_eq_zero]
  positivity

end Counterexample

end Papers.arxiv_2403_16243
