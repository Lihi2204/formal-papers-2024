module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v4), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19503.SqrankRerank

/-!
# Worked Examples for `sqrank`, `rerank`, and Tables 1–2 at $n = 8$

Formalization of Examples 1, 2, 3, and 8 and Tables 1 and 2 from Sections 2 and 7 of Taichiro
Takagi, *A polynomial bosonic form of statistical configuration sums and the odd/even minimal
excludant in integer partitions* (`arXiv:2412.19503v4`, `takagi2024_2_revised_eps.tex`):
- **Examples 1, 2, and 8** (`ex1Diag`, `example1_example8_durfeeRect_zero`,
  `example2_example8_durfeeRect_one`): $\lambda = (19, 16, 9, 2, 1)$ with $n_0 = n_1 = 3$,
  $D_0 = (3, 3, 3)$, $A_0 = (16, 13, 6)$, $L_0 = (2, 1)$, $R_0 = (1, 1)$, $\mathrm{sqrank} = 2$,
  and $D_1 = (4, 4, 4)$, $A_1 = (15, 12, 5)$, $L_1 = (2, 1)$, $R_1 = (3, 3)$, $\mathrm{rerank} = 0$.
- **Example 3 and Tables 1–2** (`example3_tables_eight`): explicit verification of all 22
  partitions of $n = 8$, their `sqrank`, $\mathrm{mex}_{2, 1}$, `rerank`, and $\mathrm{mex}_{2, 2}$
  values, and the column totals $(7, 10, 5)$ and $(11, 9, 2)$.

## Main declarations

- `Papers.arxiv_2412_19503.ex1Diag`: partition $\lambda = (19, 16, 9, 2, 1)$.
- `Papers.arxiv_2412_19503.example1_example8_durfeeRect_zero`: Examples 1 and 8 ($a = 0$).
- `Papers.arxiv_2412_19503.example2_example8_durfeeRect_one`: Examples 2 and 8 ($a = 1$).
- `Papers.arxiv_2412_19503.example3_tables_eight`: Example 3, Table 1, and Table 2 at $n = 8$.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v4`):
  - Section 2, Examples 1–2 and Section 7, Example 8:
    `ex1Diag`, `example1_example8_durfeeRect_zero`, `example2_example8_durfeeRect_one`.
  - Section 2, Example 3, Table 1, and Table 2:
    `example3_tables_eight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_19503

open YoungDiagram
open scoped BigOperators Finset

/-! ### 1. Examples 1, 2, and 8 on $\lambda = (19, 16, 9, 2, 1)$ -/

section Examples128

private lemma antitone_vec1 (a : ℕ) : Antitone ![a] :=
  Fin.antitone_iff_succ_le.mpr fun i ↦ Fin.elim0 i

private lemma antitone_vec2 {a b : ℕ} (h : b ≤ a) : Antitone ![a, b] :=
  Fin.antitone_iff_succ_le.mpr fun i ↦ by match i with | ⟨0, _⟩ => exact h

private lemma antitone_vec3 {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) : Antitone ![a, b, c] :=
  Fin.antitone_iff_succ_le.mpr fun i ↦ by
    match i with | ⟨0, _⟩ => exact hab | ⟨1, _⟩ => exact hbc

private lemma rowLen_ofRowLensFin0 {n : ℕ} (f : Fin (n + 1) → ℕ) (hf : Antitone f) :
    (ofRowLensFin f hf).rowLen 0 = f ⟨0, Nat.zero_lt_succ n⟩ :=
  rowLen_ofRowLensFin f hf ⟨0, Nat.zero_lt_succ n⟩

private lemma rowLen_ofRowLensFin1 {n : ℕ} (f : Fin (n + 2) → ℕ) (hf : Antitone f) :
    (ofRowLensFin f hf).rowLen 1 = f ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ :=
  rowLen_ofRowLensFin f hf ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩

private lemma rowLen_ofRowLensFin2 {n : ℕ} (f : Fin (n + 3) → ℕ) (hf : Antitone f) :
    (ofRowLensFin f hf).rowLen 2 =
      f ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ n))⟩ :=
  rowLen_ofRowLensFin f hf ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ n))⟩

private lemma rowLen_ofRowLensFin3 {n : ℕ} (f : Fin (n + 4) → ℕ) (hf : Antitone f) :
    (ofRowLensFin f hf).rowLen 3 = f ⟨3, by omega⟩ :=
  rowLen_ofRowLensFin f hf ⟨3, by omega⟩

private lemma rowLen_ofRowLensFin4 {n : ℕ} (f : Fin (n + 5) → ℕ) (hf : Antitone f) :
    (ofRowLensFin f hf).rowLen 4 = f ⟨4, by omega⟩ :=
  rowLen_ofRowLensFin f hf ⟨4, by omega⟩

private theorem stripRightmostHookStep_three {n a r₀ r₁ r₂ r₀' r₁' r₂' : ℕ}
    (h : r₂ ≤ r₁ ∧ r₁ ≤ r₀) (h' : r₂' ≤ r₁' ∧ r₁' ≤ r₀')
    (hgt : n + a < r₀)
    (hcol : let c := r₀ - (n + a + 1)
      let col := if c < r₂ then 3 else if c < r₁ then 2 else 1
      r₀' = (if 0 + 1 < col then r₁ - 1 else if 0 + 1 = col then c else r₀) ∧
      r₁' = (if 1 + 1 < col then r₂ - 1 else if 1 + 1 = col then c else r₁) ∧
      r₂' = (if 2 + 1 < col then 0 - 1 else if 2 + 1 = col then c else r₂)) :
    let d := ofRowLensFin ![r₀, r₁, r₂] (antitone_vec3 h.2 h.1)
    let d' := ofRowLensFin ![r₀', r₁', r₂'] (antitone_vec3 h'.2 h'.1)
    stripRightmostHookStep n a d = d' := by
  intro d d'
  have hr0 : d.rowLen 0 = r₀ := rowLen_ofRowLensFin0 _ _
  have hr1 : d.rowLen 1 = r₁ := rowLen_ofRowLensFin1 _ _
  have hr2 : d.rowLen 2 = r₂ := rowLen_ofRowLensFin2 _ _
  have hr3 : ∀ i ≥ 3, d.rowLen i = 0 := fun _ hi ↦ rowLen_ofRowLensFin_eq_zero_of_le _ _ hi
  have hgt' : n + a < d.rowLen 0 := by rw [hr0]; exact hgt
  have hx := mem_stripTopCell hgt'
  have hcol_eq : d.colLen (d.rowLen 0 - (n + a + 1)) =
      if r₀ - (n + a + 1) < r₂ then 3 else if r₀ - (n + a + 1) < r₁ then 2 else 1 := by
    rw [hr0]; refine eq_of_forall_lt_iff fun k ↦ ?_
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    match k with
    | 0 => split_ifs <;> omega
    | 1 => rw [hr1]; split_ifs <;> omega
    | 2 => rw [hr2]; split_ifs <;> omega
    | k + 3 => rw [hr3 (k + 3) (by omega)]; split_ifs <;> omega
  dsimp only at hcol
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [stripRightmostHookStep_def, ite_eq_left hgt', rowLen_removeRimHook hx,
    removeRimHookRowLen_def]
  dsimp only; rw [hcol_eq, hr0]
  match i with
  | 0 =>
    rw [ite_eq_right (Nat.not_lt_zero _), hr1, hr0, rowLen_ofRowLensFin0]
    exact hcol.1.symm
  | 1 =>
    rw [ite_eq_right (Nat.not_lt_zero _), hr2, hr1, rowLen_ofRowLensFin1]
    exact hcol.2.1.symm
  | 2 =>
    rw [ite_eq_right (Nat.not_lt_zero _), hr3 3 le_rfl, hr2, rowLen_ofRowLensFin2]
    exact hcol.2.2.symm
  | k + 3 =>
    rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega), hr3 (k + 4) (by omega),
      ite_eq_right (Nat.not_lt_zero _),
      rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
    have hle1 : r₂ ≤ r₁ := h.1
    have hle2 : r₁ ≤ r₀ := h.2
    by_cases hc2 : r₀ - (n + a + 1) < r₂
    · simp [hc2]
    · by_cases hc1 : r₀ - (n + a + 1) < r₁ <;> simp [hc2, hc1]

/-- Partition diagram $\lambda = (19, 16, 9, 2, 1)$ used in Examples 1, 2, and 8. -/
def ex1Diag : YoungDiagram :=
  ofRowLensFin ![19, 16, 9, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))

private lemma eq_ofRowLensFin_three {μ : YoungDiagram} {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b)
    (h0 : μ.rowLen 0 = a) (h1 : μ.rowLen 1 = b) (h2 : μ.rowLen 2 = c) (hcol : μ.colLen 0 ≤ 3) :
    μ = ofRowLensFin ![a, b, c] (antitone_vec3 hab hbc) := by
  refine rowLen_injective (funext fun i ↦ ?_); match i with
  | 0 => rw [h0, rowLen_ofRowLensFin0]; rfl
  | 1 => rw [h1, rowLen_ofRowLensFin1]; rfl
  | 2 => rw [h2, rowLen_ofRowLensFin2]; rfl
  | k + 3 =>
    rw [rowLen_eq_zero_of_colLen_le (hcol.trans (by omega)),
      rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]

private lemma eq_ofRowLensFin_two' {μ : YoungDiagram} {a b : ℕ} (hab : b ≤ a)
    (h0 : μ.rowLen 0 = a) (h1 : μ.rowLen 1 = b) (hcol : μ.colLen 0 ≤ 2) :
    μ = ofRowLensFin ![a, b] (antitone_vec2 hab) := by
  refine rowLen_injective (funext fun i ↦ ?_); match i with
  | 0 => rw [h0, rowLen_ofRowLensFin0]; rfl
  | 1 => rw [h1, rowLen_ofRowLensFin1]; rfl
  | k + 2 =>
    rw [rowLen_eq_zero_of_colLen_le (hcol.trans (by omega)),
      rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]

private lemma eq_ofRowLensFin_one' {μ : YoungDiagram} {a : ℕ}
    (h0 : μ.rowLen 0 = a) (hcol : μ.colLen 0 ≤ 1) :
    μ = ofRowLensFin ![a] (antitone_vec1 a) := by
  refine rowLen_injective (funext fun i ↦ ?_); match i with
  | 0 => rw [h0, rowLen_ofRowLensFin0]; rfl
  | k + 1 =>
    rw [rowLen_eq_zero_of_colLen_le (hcol.trans (by omega)),
      rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]

private lemma frobeniusEps1_eq_of_bounds {μ : YoungDiagram} {n r : ℕ}
    (hle : ∀ i ≤ μ.durfee, frobeniusY n μ i - frobeniusXNext μ i - 1 ≤ (r : ℤ))
    (hge : ∃ i ≤ μ.durfee, (r : ℤ) ≤ frobeniusY n μ i - frobeniusXNext μ i - 1) :
    frobeniusEps1 μ n = r := by
  apply le_antisymm (frobeniusEps1_le_iff.mpr hle)
  by_contra! hlt
  obtain ⟨i, hi, hri⟩ := hge
  have := (frobeniusEps1_le_iff (μ := μ) (n := n) (r := frobeniusEps1 μ n)).mp le_rfl i hi
  omega

/-- **Examples 1 and 8 ($a = 0$)** for $\lambda = (19, 16, 9, 2, 1)$:
$n_0 = 3$, $D_0 = (3, 3, 3)$, $A_0 = (16, 13, 6)$, $L_0 = (2, 1)$, $R_0 = (1, 1)$ with
$F(R_0) = (0 \mid 1)$ and $\mathrm{sqrank}(\lambda) = 2$. -/
theorem example1_example8_durfeeRect_zero :
    let d333 := ofRowLensFin ![3, 3, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    let a16 := ofRowLensFin ![16, 13, 6] (Fin.antitone_iff_succ_le.mpr (by decide))
    let r11 := ofRowLensFin ![1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let l21 := ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    durfeeRectSide 0 ex1Diag = 3 ∧
      durfeeRectDiag 0 ex1Diag = d333 ∧
      rightArmDiag 0 ex1Diag = a16 ∧
      bottomLegDiag 0 ex1Diag = l21 ∧
      residualDiag 0 ex1Diag = r11 ∧
      r11.frobeniusTop = {0} ∧ r11.frobeniusBot = {1} ∧
      sqrank ex1Diag = 2 := by
  intro d333 a16 r11 l21
  have hn0 : durfeeRectSide 0 ex1Diag = 3 := by
    apply le_antisymm
    · rw [← not_lt, lt_durfeeRectSide_iff, mem_iff_lt_rowLen, ex1Diag, rowLen_ofRowLensFin3]
      decide
    · rw [le_durfeeRectSide_iff_subset]; intro i hi j hj
      rw [mem_iff_lt_rowLen, ex1Diag]
      match i with
      | 0 => rw [rowLen_ofRowLensFin0]; dsimp; omega
      | 1 => rw [rowLen_ofRowLensFin1]; dsimp; omega
      | 2 => rw [rowLen_ofRowLensFin2]; dsimp; omega
      | _ + 3 => omega
  have hD0 : durfeeRectDiag 0 ex1Diag = d333 := by
    refine eq_ofRowLensFin_three le_rfl le_rfl ?_ ?_ ?_ ?_
    · rw [rowLen_durfeeRectDiag, hn0]; decide
    · rw [rowLen_durfeeRectDiag, hn0]; decide
    · rw [rowLen_durfeeRectDiag, hn0]; decide
    · rw [← not_lt, ← mem_iff_lt_colLen, mem_durfeeRectDiag, hn0]; omega
  have hA0 : rightArmDiag 0 ex1Diag = a16 := by
    refine eq_ofRowLensFin_three (by decide) (by decide) ?_ ?_ ?_ ?_
    · rw [rowLen_rightArmDiag, hn0, add_zero, ex1Diag, rowLen_ofRowLensFin0]; decide
    · rw [rowLen_rightArmDiag, hn0, add_zero, ex1Diag, rowLen_ofRowLensFin1]; decide
    · rw [rowLen_rightArmDiag, hn0, add_zero, ex1Diag, rowLen_ofRowLensFin2]; decide
    · exact (colLen_zero_rightArmDiag_le 0 ex1Diag).trans_eq hn0
  have hL0 : bottomLegDiag 0 ex1Diag = l21 := by
    refine eq_ofRowLensFin_two' (by decide) ?_ ?_ ?_
    · rw [rowLen_bottomLegDiag, hn0, add_zero, ex1Diag, rowLen_ofRowLensFin3]; decide
    · rw [rowLen_bottomLegDiag, hn0, ex1Diag, rowLen_ofRowLensFin4]; decide
    · rw [← not_lt, ← mem_iff_lt_colLen, mem_bottomLegDiag, hn0, mem_iff_lt_rowLen, ex1Diag,
        rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]; omega
  have hs1 := stripRightmostHookStep_three (n := 3) (a := 0) (r₀ := 16) (r₁ := 13) (r₂ := 6)
    (r₀' := 12) (r₁' := 12) (r₂' := 6) (by decide) (by decide) (by decide) (by decide)
  have hs2 := stripRightmostHookStep_three (n := 3) (a := 0) (r₀ := 12) (r₁ := 12) (r₂ := 6)
    (r₀' := 11) (r₁' := 8) (r₂' := 6) (by decide) (by decide) (by decide) (by decide)
  have hs3 := stripRightmostHookStep_three (n := 3) (a := 0) (r₀ := 11) (r₁ := 8) (r₂ := 6)
    (r₀' := 7) (r₁' := 7) (r₂' := 6) (by decide) (by decide) (by decide) (by decide)
  have hs4 := stripRightmostHookStep_three (n := 3) (a := 0) (r₀ := 7) (r₁ := 7) (r₂ := 6)
    (r₀' := 6) (r₁' := 5) (r₂' := 3) (by decide) (by decide) (by decide) (by decide)
  have hs5 := stripRightmostHookStep_three (n := 3) (a := 0) (r₀ := 6) (r₁ := 5) (r₂ := 3)
    (r₀' := 4) (r₁' := 2) (r₂' := 2) (by decide) (by decide) (by decide) (by decide)
  have hs6 := stripRightmostHookStep_three (n := 3) (a := 0) (r₀ := 4) (r₁ := 2) (r₂ := 2)
    (r₀' := 1) (r₁' := 1) (r₂' := 0) (by decide) (by decide) (by decide) (by decide)
  have h110 : ofRowLensFin ![1, 1, 0] (antitone_vec3 (by decide) (by decide)) = r11 := by
    refine eq_ofRowLensFin_two' (by decide) ?_ ?_ ?_
    · exact rowLen_ofRowLensFin0 _ _
    · exact rowLen_ofRowLensFin1 _ _
    · rw [← not_lt, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, rowLen_ofRowLensFin2]; decide
  have hloop : stripRightmostLoop 3 0 a16 = r11 := by
    rw [stripRightmostLoop_step (by dsimp only [a16]; rw [rowLen_ofRowLensFin0]; decide), hs1]
    rw [stripRightmostLoop_step (by rw [rowLen_ofRowLensFin0]; decide), hs2]
    rw [stripRightmostLoop_step (by rw [rowLen_ofRowLensFin0]; decide), hs3]
    rw [stripRightmostLoop_step (by rw [rowLen_ofRowLensFin0]; decide), hs4]
    rw [stripRightmostLoop_step (by rw [rowLen_ofRowLensFin0]; decide), hs5]
    rw [stripRightmostLoop_step (by rw [rowLen_ofRowLensFin0]; decide), hs6, h110]
    exact stripRightmostLoop_of_le (by dsimp only [r11]; rw [rowLen_ofRowLensFin0]; decide)
  have hres : residualDiag 0 ex1Diag = r11 := by
    rw [residualDiag_eq_stripRightmostLoop, hn0, hA0, hloop]
  have hdur : r11.durfee = 1 := by
    apply le_antisymm
    · rw [← not_lt, lt_durfee_iff, mem_iff_lt_rowLen]; dsimp only [r11]
      rw [rowLen_ofRowLensFin1]; decide
    · exact Nat.succ_le_of_lt (lt_durfee_iff.mpr (by
        rw [mem_iff_lt_rowLen]; dsimp only [r11]; rw [rowLen_ofRowLensFin0]; decide))
  have hcol0 : r11.colLen 0 = 2 := by dsimp only [r11]; rw [colLen_ofRowLensFin]; decide
  have htop : r11.frobeniusTop = {0} := by
    rw [frobeniusTop_def, hdur, Finset.range_one, Finset.image_singleton,
      frobeniusArm_eq_rowLen_sub]; dsimp only [r11]
    rw [rowLen_ofRowLensFin0]; decide
  have hbot : r11.frobeniusBot = {1} := by
    rw [frobeniusBot_def, hdur, Finset.range_one, Finset.image_singleton,
      frobeniusLeg_eq_colLen_sub, hcol0]
  have heps : frobeniusEps1 r11 3 = 2 := by
    refine frobeniusEps1_eq_of_bounds (fun i hi ↦ ?_) ⟨0, Nat.zero_le _, ?_⟩
    · rw [hdur] at hi; match i with
      | 0 =>
        rw [frobeniusY_zero, frobeniusXNext_of_lt (hdur ▸ Nat.zero_lt_one),
          frobeniusArm_eq_rowLen_sub]; dsimp only [r11]
        rw [rowLen_ofRowLensFin0]; decide
      | 1 =>
        rw [frobeniusY_succ, frobeniusXNext_of_ge hdur.le, frobeniusLeg_eq_colLen_sub, hcol0]
        decide
      | _ + 2 => omega
    · rw [frobeniusY_zero, frobeniusXNext_of_lt (hdur ▸ Nat.zero_lt_one),
        frobeniusArm_eq_rowLen_sub]; dsimp only [r11]
      rw [rowLen_ofRowLensFin0]; decide
  have hsq : sqrank ex1Diag = 2 := by rw [sqrank_def, rankStat_def, hn0, hres, heps]
  exact ⟨hn0, hD0, hA0, hL0, hres, htop, hbot, hsq⟩

/-- **Examples 2 and 8 ($a = 1$)** for $\lambda = (19, 16, 9, 2, 1)$:
$n_1 = 3$, $D_1 = (4, 4, 4)$, $A_1 = (15, 12, 5)$, $L_1 = (2, 1)$, $R_1 = (3, 3)$ with
$F(R_1) = (2, 1 \mid 1, 0)$ and $\mathrm{rerank}(\lambda) = 0$. -/
theorem example2_example8_durfeeRect_one :
    let d444 := ofRowLensFin ![4, 4, 4] (Fin.antitone_iff_succ_le.mpr (by decide))
    let a15 := ofRowLensFin ![15, 12, 5] (Fin.antitone_iff_succ_le.mpr (by decide))
    let r33 := ofRowLensFin ![3, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    let l21 := ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    durfeeRectSide 1 ex1Diag = 3 ∧
      durfeeRectDiag 1 ex1Diag = d444 ∧
      rightArmDiag 1 ex1Diag = a15 ∧
      bottomLegDiag 1 ex1Diag = l21 ∧
      residualDiag 1 ex1Diag = r33 ∧
      r33.frobeniusTop = {2, 1} ∧ r33.frobeniusBot = {1, 0} ∧
      rerank ex1Diag = 0 := by
  intro d444 a15 r33 l21
  have hn1 : durfeeRectSide 1 ex1Diag = 3 := by
    apply le_antisymm
    · rw [← not_lt, lt_durfeeRectSide_iff, mem_iff_lt_rowLen, ex1Diag, rowLen_ofRowLensFin3]
      decide
    · rw [le_durfeeRectSide_iff_subset]; intro i hi j hj
      rw [mem_iff_lt_rowLen, ex1Diag]
      match i with
      | 0 => rw [rowLen_ofRowLensFin0]; dsimp; omega
      | 1 => rw [rowLen_ofRowLensFin1]; dsimp; omega
      | 2 => rw [rowLen_ofRowLensFin2]; dsimp; omega
      | _ + 3 => omega
  have hD1 : durfeeRectDiag 1 ex1Diag = d444 := by
    refine eq_ofRowLensFin_three le_rfl le_rfl ?_ ?_ ?_ ?_
    · rw [rowLen_durfeeRectDiag, hn1]; decide
    · rw [rowLen_durfeeRectDiag, hn1]; decide
    · rw [rowLen_durfeeRectDiag, hn1]; decide
    · rw [← not_lt, ← mem_iff_lt_colLen, mem_durfeeRectDiag, hn1]; omega
  have hA1 : rightArmDiag 1 ex1Diag = a15 := by
    refine eq_ofRowLensFin_three (by decide) (by decide) ?_ ?_ ?_ ?_
    · rw [rowLen_rightArmDiag, hn1, ex1Diag, rowLen_ofRowLensFin0]; decide
    · rw [rowLen_rightArmDiag, hn1, ex1Diag, rowLen_ofRowLensFin1]; decide
    · rw [rowLen_rightArmDiag, hn1, ex1Diag, rowLen_ofRowLensFin2]; decide
    · exact (colLen_zero_rightArmDiag_le 1 ex1Diag).trans_eq hn1
  have hL1 : bottomLegDiag 1 ex1Diag = l21 := by
    refine eq_ofRowLensFin_two' (by decide) ?_ ?_ ?_
    · rw [rowLen_bottomLegDiag, hn1, add_zero, ex1Diag, rowLen_ofRowLensFin3]; decide
    · rw [rowLen_bottomLegDiag, hn1, ex1Diag, rowLen_ofRowLensFin4]; decide
    · rw [← not_lt, ← mem_iff_lt_colLen, mem_bottomLegDiag, hn1, mem_iff_lt_rowLen, ex1Diag,
        rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]; omega
  have hs1 := stripRightmostHookStep_three (n := 3) (a := 1) (r₀ := 15) (r₁ := 12) (r₂ := 5)
    (r₀' := 11) (r₁' := 10) (r₂' := 5) (by decide) (by decide) (by decide) (by decide)
  have hs2 := stripRightmostHookStep_three (n := 3) (a := 1) (r₀ := 11) (r₁ := 10) (r₂ := 5)
    (r₀' := 9) (r₁' := 6) (r₂' := 5) (by decide) (by decide) (by decide) (by decide)
  have hs3 := stripRightmostHookStep_three (n := 3) (a := 1) (r₀ := 9) (r₁ := 6) (r₂ := 5)
    (r₀' := 5) (r₁' := 4) (r₂' := 4) (by decide) (by decide) (by decide) (by decide)
  have hs4 := stripRightmostHookStep_three (n := 3) (a := 1) (r₀ := 5) (r₁ := 4) (r₂ := 4)
    (r₀' := 3) (r₁' := 3) (r₂' := 0) (by decide) (by decide) (by decide) (by decide)
  have h330 : ofRowLensFin ![3, 3, 0] (antitone_vec3 le_rfl (by decide)) = r33 := by
    refine eq_ofRowLensFin_two' le_rfl ?_ ?_ ?_
    · exact rowLen_ofRowLensFin0 _ _
    · exact rowLen_ofRowLensFin1 _ _
    · rw [← not_lt, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, rowLen_ofRowLensFin2]; decide
  have hloop : stripRightmostLoop 3 1 a15 = r33 := by
    rw [stripRightmostLoop_step (by dsimp only [a15]; rw [rowLen_ofRowLensFin0]; decide), hs1]
    rw [stripRightmostLoop_step (by rw [rowLen_ofRowLensFin0]; decide), hs2]
    rw [stripRightmostLoop_step (by rw [rowLen_ofRowLensFin0]; decide), hs3]
    rw [stripRightmostLoop_step (by rw [rowLen_ofRowLensFin0]; decide), hs4, h330]
    exact stripRightmostLoop_of_le (by dsimp only [r33]; rw [rowLen_ofRowLensFin0]; decide)
  have hres : residualDiag 1 ex1Diag = r33 := by
    rw [residualDiag_eq_stripRightmostLoop, hn1, hA1, hloop]
  have hdur : r33.durfee = 2 := by
    apply le_antisymm
    · rw [← not_lt, lt_durfee_iff, mem_iff_lt_rowLen]; dsimp only [r33]
      rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]; decide
    · rw [le_durfee_iff_subset]; intro i hi j hj; rw [mem_iff_lt_rowLen]; dsimp only [r33]
      match i with
      | 0 => rw [rowLen_ofRowLensFin0]; dsimp; omega
      | 1 => rw [rowLen_ofRowLensFin1]; dsimp; omega
      | _ + 2 => omega
  have hcol0 : r33.colLen 0 = 2 := by dsimp only [r33]; rw [colLen_ofRowLensFin]; decide
  have hcol1 : r33.colLen 1 = 2 := by dsimp only [r33]; rw [colLen_ofRowLensFin]; decide
  have htop : r33.frobeniusTop = {2, 1} := by
    rw [frobeniusTop_def, hdur, show Finset.range 2 = {0, 1} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, frobeniusArm_eq_rowLen_sub]
    dsimp only [r33]
    rw [rowLen_ofRowLensFin0, rowLen_ofRowLensFin1]; decide
  have hbot : r33.frobeniusBot = {1, 0} := by
    rw [frobeniusBot_def, hdur, show Finset.range 2 = {0, 1} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, frobeniusLeg_eq_colLen_sub]
    rw [hcol0, hcol1]
  have heps : frobeniusEps1 r33 3 = 0 := by
    refine frobeniusEps1_eq_of_bounds (fun i hi ↦ ?_) ⟨0, Nat.zero_le _, ?_⟩
    · rw [hdur] at hi; match i with
      | 0 =>
        rw [frobeniusY_zero, frobeniusXNext_of_lt (by omega), frobeniusArm_eq_rowLen_sub]
        dsimp only [r33]; rw [rowLen_ofRowLensFin0]; decide
      | 1 =>
        rw [frobeniusY_succ, frobeniusXNext_of_lt (by omega), frobeniusArm_eq_rowLen_sub,
          frobeniusLeg_eq_colLen_sub, hcol0]; dsimp only [r33]
        rw [rowLen_ofRowLensFin1]; decide
      | 2 =>
        rw [frobeniusY_succ, frobeniusXNext_of_ge hdur.le, frobeniusLeg_eq_colLen_sub, hcol1]
        decide
      | _ + 3 => omega
    · rw [frobeniusY_zero, frobeniusXNext_of_lt (by omega), frobeniusArm_eq_rowLen_sub]
      dsimp only [r33]; rw [rowLen_ofRowLensFin0]; decide
  have hre : rerank ex1Diag = 0 := by rw [rerank_def, rankStat_def, hn1, hres, heps]
  exact ⟨hn1, hD1, hA1, hL1, hres, htop, hbot, hre⟩

end Examples128

/-! ### 2. Example 3 and Tables 1–2 at $n = 8$ -/

section Example3Tables

private def mkPart (xs : List ℕ) (hpos : ∀ x ∈ xs, 0 < x) (hsum : xs.sum = 8) :
    Nat.Partition 8 where
  parts := ↑xs
  parts_pos hx := hpos _ hx
  parts_sum := by simpa using hsum

private def p1_8 : Nat.Partition 8 := mkPart [1, 1, 1, 1, 1, 1, 1, 1] (by decide) (by decide)
private def p21_6 : Nat.Partition 8 := mkPart [2, 1, 1, 1, 1, 1, 1] (by decide) (by decide)
private def p2_2_1_4 : Nat.Partition 8 := mkPart [2, 2, 1, 1, 1, 1] (by decide) (by decide)
private def p2_3_1_2 : Nat.Partition 8 := mkPart [2, 2, 2, 1, 1] (by decide) (by decide)
private def p2_4 : Nat.Partition 8 := mkPart [2, 2, 2, 2] (by decide) (by decide)
private def p31_5 : Nat.Partition 8 := mkPart [3, 1, 1, 1, 1, 1] (by decide) (by decide)
private def p321_3 : Nat.Partition 8 := mkPart [3, 2, 1, 1, 1] (by decide) (by decide)
private def p32_2_1 : Nat.Partition 8 := mkPart [3, 2, 2, 1] (by decide) (by decide)
private def p3_2_1_2 : Nat.Partition 8 := mkPart [3, 3, 1, 1] (by decide) (by decide)
private def p3_2_2 : Nat.Partition 8 := mkPart [3, 3, 2] (by decide) (by decide)
private def p41_4 : Nat.Partition 8 := mkPart [4, 1, 1, 1, 1] (by decide) (by decide)
private def p421_2 : Nat.Partition 8 := mkPart [4, 2, 1, 1] (by decide) (by decide)
private def p42_2 : Nat.Partition 8 := mkPart [4, 2, 2] (by decide) (by decide)
private def p431 : Nat.Partition 8 := mkPart [4, 3, 1] (by decide) (by decide)
private def p4_2 : Nat.Partition 8 := mkPart [4, 4] (by decide) (by decide)
private def p51_3 : Nat.Partition 8 := mkPart [5, 1, 1, 1] (by decide) (by decide)
private def p521 : Nat.Partition 8 := mkPart [5, 2, 1] (by decide) (by decide)
private def p53 : Nat.Partition 8 := mkPart [5, 3] (by decide) (by decide)
private def p61_2 : Nat.Partition 8 := mkPart [6, 1, 1] (by decide) (by decide)
private def p62 : Nat.Partition 8 := mkPart [6, 2] (by decide) (by decide)
private def p71 : Nat.Partition 8 := mkPart [7, 1] (by decide) (by decide)
private def p8 : Nat.Partition 8 := mkPart [8] (by decide) (by decide)

private def sortedPartsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, _, 0 => [[]]
  | _ + 1, 0, _ + 1 => []
  | f + 1, m + 1, s + 1 =>
    (if m + 1 ≤ s + 1 then (sortedPartsFuel f (m + 1) (s - m)).map ((m + 1) :: ·) else []) ++
      sortedPartsFuel f m (s + 1)

private lemma mem_sortedPartsFuel :
    ∀ (f m s : ℕ), m + s < f →
      ∀ l : List ℕ, List.Pairwise (· ≥ ·) l → (∀ x ∈ l, 0 < x ∧ x ≤ m) → l.sum = s →
        l ∈ sortedPartsFuel f m s := by
  intro f
  induction f with
  | zero => intro m s hf; omega
  | succ f ih =>
    intro m s hf l hsort hbd hsum
    cases s with
    | zero =>
      cases l with
      | nil => simp [sortedPartsFuel]
      | cons x t =>
        have hx := (hbd x List.mem_cons_self).1
        simp only [List.sum_cons] at hsum; omega
    | succ s =>
      cases m with
      | zero =>
        cases l with
        | nil => simp at hsum
        | cons x t => have := hbd x List.mem_cons_self; omega
      | succ m =>
        rw [sortedPartsFuel, List.mem_append]
        rcases l with _ | ⟨x, t⟩
        · simp at hsum
        · have hxt := hbd x List.mem_cons_self
          rcases eq_or_lt_of_le hxt.2 with rfl | hxlt
          · left
            have hle : m + 1 ≤ s + 1 := by simp only [List.sum_cons] at hsum; omega
            rw [ite_eq_left hle, List.mem_map]
            refine ⟨t, ih (m + 1) (s - m) (by omega) t (List.pairwise_cons.mp hsort).2
              (fun y hy ↦ hbd y (List.mem_cons_of_mem _ hy))
              (by simp only [List.sum_cons] at hsum; omega), rfl⟩
          · right
            refine ih m (s + 1) (by omega) (x :: t) hsort (fun y hy ↦ ?_) hsum
            rcases List.mem_cons.mp hy with rfl | hyt
            · exact ⟨hxt.1, by omega⟩
            · exact ⟨(hbd y hy).1, ((List.pairwise_cons.mp hsort).1 y hyt).trans (by omega)⟩

private lemma list_sum_eq_eight_sorted :
    ∀ l : List ℕ, List.Pairwise (· ≥ ·) l → (∀ x ∈ l, 0 < x) → l.sum = 8 →
      l ∈ ([
        [1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1], [2, 2, 2, 1, 1],
        [2, 2, 2, 2], [3, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1], [3, 2, 2, 1], [3, 3, 1, 1], [3, 3, 2],
        [4, 1, 1, 1, 1], [4, 2, 1, 1], [4, 2, 2], [4, 3, 1], [4, 4], [5, 1, 1, 1], [5, 2, 1],
        [5, 3], [6, 1, 1], [6, 2], [7, 1], [8]
      ] : List (List ℕ)) := by
  intro l hsort hpos hsum
  have hbd : ∀ x ∈ l, 0 < x ∧ x ≤ 8 := fun x hx ↦
    ⟨hpos x hx, hsum ▸ List.le_sum_of_mem hx⟩
  have hmem := mem_sortedPartsFuel 17 8 8 (by decide) l hsort hbd hsum
  have hall : (sortedPartsFuel 17 8 8).all (fun xs ↦ xs ∈ ([
        [1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1], [2, 2, 2, 1, 1],
        [2, 2, 2, 2], [3, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1], [3, 2, 2, 1], [3, 3, 1, 1], [3, 3, 2],
        [4, 1, 1, 1, 1], [4, 2, 1, 1], [4, 2, 2], [4, 3, 1], [4, 4], [5, 1, 1, 1], [5, 2, 1],
        [5, 3], [6, 1, 1], [6, 2], [7, 1], [8]
      ] : List (List ℕ))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall l hmem)

private lemma sort_mkPart (xs : List ℕ) (hsort : List.Pairwise (· ≥ ·) xs)
    (hpos : ∀ x ∈ xs, 0 < x) (hsum : xs.sum = 8) :
    (mkPart xs hpos hsum).parts.sort (· ≥ ·) = xs := by
  change (↑xs : Multiset ℕ).sort (· ≥ ·) = xs
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self (· ≥ ·) hsort

private lemma map_sort_vals :
    ([p1_8, p21_6, p2_2_1_4, p2_3_1_2, p2_4, p31_5, p321_3, p32_2_1, p3_2_1_2, p3_2_2,
      p41_4, p421_2, p42_2, p431, p4_2, p51_3, p521, p53, p61_2, p62, p71, p8].map
      (fun q : Nat.Partition 8 ↦ q.parts.sort (· ≥ ·))) = [
        [1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1], [2, 2, 2, 1, 1],
        [2, 2, 2, 2], [3, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1], [3, 2, 2, 1], [3, 3, 1, 1], [3, 3, 2],
        [4, 1, 1, 1, 1], [4, 2, 1, 1], [4, 2, 2], [4, 3, 1], [4, 4], [5, 1, 1, 1], [5, 2, 1],
        [5, 3], [6, 1, 1], [6, 2], [7, 1], [8]] := by
  simp only [List.map_cons, List.map_nil, p1_8, p21_6, p2_2_1_4, p2_3_1_2, p2_4, p31_5, p321_3,
    p32_2_1, p3_2_1_2, p3_2_2, p41_4, p421_2, p42_2, p431, p4_2, p51_3, p521, p53, p61_2, p62,
    p71, p8]
  rw [sort_mkPart _ (by decide), sort_mkPart _ (by decide), sort_mkPart _ (by decide),
    sort_mkPart _ (by decide), sort_mkPart _ (by decide), sort_mkPart _ (by decide),
    sort_mkPart _ (by decide), sort_mkPart _ (by decide), sort_mkPart _ (by decide),
    sort_mkPart _ (by decide), sort_mkPart _ (by decide), sort_mkPart _ (by decide),
    sort_mkPart _ (by decide), sort_mkPart _ (by decide), sort_mkPart _ (by decide),
    sort_mkPart _ (by decide), sort_mkPart _ (by decide), sort_mkPart _ (by decide),
    sort_mkPart _ (by decide), sort_mkPart _ (by decide), sort_mkPart _ (by decide),
    sort_mkPart _ (by decide)]

private lemma partition_eight_univ_eq :
    (Finset.univ : Finset (Nat.Partition 8)) =
      ([p1_8, p21_6, p2_2_1_4, p2_3_1_2, p2_4, p31_5, p321_3, p32_2_1, p3_2_1_2, p3_2_2,
        p41_4, p421_2, p42_2, p431, p4_2, p51_3, p521, p53, p61_2, p62, p71, p8] :
        List (Nat.Partition 8)).toFinset := by
  ext p; simp only [Finset.mem_univ, List.mem_toFinset, true_iff]
  have hsum_sort : (p.parts.sort (· ≥ ·)).sum = 8 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  have hmem := list_sum_eq_eight_sorted (p.parts.sort (· ≥ ·)) (Multiset.pairwise_sort p.parts _)
    (fun x hx ↦ p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)) hsum_sort
  rw [← map_sort_vals, List.mem_map] at hmem
  obtain ⟨q, hq, hsort⟩ := hmem
  have hpq : p = q := Nat.Partition.ext <| by
    rw [← Multiset.sort_eq p.parts (· ≥ ·), ← Multiset.sort_eq q.parts (· ≥ ·), hsort]
  exact hpq ▸ hq

private lemma partition_eight_nodup :
    ([p1_8, p21_6, p2_2_1_4, p2_3_1_2, p2_4, p31_5, p321_3, p32_2_1, p3_2_1_2, p3_2_2,
      p41_4, p421_2, p42_2, p431, p4_2, p51_3, p521, p53, p61_2, p62, p71, p8] :
      List (Nat.Partition 8)).Nodup := by
  refine List.Nodup.of_map (fun p : Nat.Partition 8 ↦ p.parts.sort (· ≥ ·)) ?_
  rw [map_sort_vals]; decide

private lemma rowLen_ofPartition_sort {n : ℕ} (p : Nat.Partition n) (i : ℕ) :
    (ofPartition p).rowLen i = (p.parts.sort (· ≥ ·)).getD i 0 := by
  rw [← getD_rowLens, rowLens_ofPartition_eq_sort_parts]

private lemma rowLen_mkPart {xs : List ℕ} (hsort : List.Pairwise (· ≥ ·) xs)
    (hpos : ∀ x ∈ xs, 0 < x) (hsum : xs.sum = 8) (i : ℕ) :
    (ofPartition (mkPart xs hpos hsum)).rowLen i = xs.getD i 0 := by
  rw [rowLen_ofPartition_sort, sort_mkPart _ hsort]

private lemma durfeeRectSide_eq_of {a n : ℕ} {μ : YoungDiagram}
    (h1 : ∀ i < n, i + a < μ.rowLen i) (h2 : μ.rowLen n ≤ n + a) :
    durfeeRectSide a μ = n := by
  apply le_antisymm
  · rw [← not_lt, lt_durfeeRectSide_iff, mem_iff_lt_rowLen]; omega
  · rw [le_durfeeRectSide_iff_subset]; intro i hi j hj; rw [mem_iff_lt_rowLen]
    have := h1 (n - 1) (by omega); have := μ.rowLen_anti i (n - 1) (by omega); omega

private lemma durfeeRectSide_mkPart {xs : List ℕ} (hsort : List.Pairwise (· ≥ ·) xs)
    (hpos : ∀ x ∈ xs, 0 < x) (hsum : xs.sum = 8) {a n : ℕ}
    (h1 : ∀ i < n, i + a < xs.getD i 0) (h2 : xs.getD n 0 ≤ n + a) :
    durfeeRectSide a (ofPartition (mkPart xs hpos hsum)) = n :=
  durfeeRectSide_eq_of (fun i hi ↦ by rw [rowLen_mkPart hsort]; exact h1 i hi)
    (by rw [rowLen_mkPart hsort]; exact h2)

private lemma stripRightmostHookStep_one {n a r₀ : ℕ} (hgt : n + a < r₀) :
    stripRightmostHookStep n a (ofRowLensFin ![r₀] (antitone_vec1 r₀)) =
      ofRowLensFin ![r₀ - (n + a + 1)] (antitone_vec1 (r₀ - (n + a + 1))) := by
  set d := ofRowLensFin ![r₀] (antitone_vec1 r₀)
  have hr0 : d.rowLen 0 = r₀ := rowLen_ofRowLensFin0 _ _
  have hr1 : ∀ i ≥ 1, d.rowLen i = 0 := fun _ hi ↦ rowLen_ofRowLensFin_eq_zero_of_le _ _ hi
  have hgt' : n + a < d.rowLen 0 := by rw [hr0]; exact hgt
  have hx := mem_stripTopCell hgt'
  have hcol : d.colLen (d.rowLen 0 - (n + a + 1)) = 1 := by
    rw [hr0]; refine eq_of_forall_lt_iff fun k ↦ ?_; rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    rcases k with _ | k
    · rw [hr0]; omega
    · rw [hr1 (k + 1) (by omega)]; omega
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [stripRightmostHookStep_def, ite_eq_left hgt', rowLen_removeRimHook hx,
    removeRimHookRowLen_def]
  dsimp only; rw [hcol, hr0]
  rcases i with _ | i
  · rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_right (Nat.not_lt.mpr le_rfl),
      ite_eq_left rfl, rowLen_ofRowLensFin0]
    rfl
  · rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_right (by omega), ite_eq_right (by omega),
      hr1 (i + 1) (by omega), rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]

private lemma stripRightmostHookStep_two {n a r₀ r₁ r₀' r₁' : ℕ} (h : r₁ ≤ r₀) (h' : r₁' ≤ r₀')
    (hgt : n + a < r₀)
    (hcol : let c := r₀ - (n + a + 1)
      let col := if c < r₁ then 2 else 1
      r₀' = (if 1 < col then r₁ - 1 else c) ∧ r₁' = (if 2 = col then c else r₁)) :
    let d := ofRowLensFin ![r₀, r₁] (antitone_vec2 h)
    let d' := ofRowLensFin ![r₀', r₁'] (antitone_vec2 h')
    stripRightmostHookStep n a d = d' := by
  intro d d'
  have hr0 : d.rowLen 0 = r₀ := rowLen_ofRowLensFin0 _ _
  have hr1 : d.rowLen 1 = r₁ := rowLen_ofRowLensFin1 _ _
  have hr2 : ∀ i ≥ 2, d.rowLen i = 0 := fun _ hi ↦ rowLen_ofRowLensFin_eq_zero_of_le _ _ hi
  have hgt' : n + a < d.rowLen 0 := by rw [hr0]; exact hgt
  have hx := mem_stripTopCell hgt'
  have hcol_eq : d.colLen (d.rowLen 0 - (n + a + 1)) =
      if r₀ - (n + a + 1) < r₁ then 2 else 1 := by
    rw [hr0]; refine eq_of_forall_lt_iff fun k ↦ ?_; rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    rcases k with _ | _ | k
    · rw [hr0]; split_ifs <;> omega
    · rw [hr1]; split_ifs <;> omega
    · rw [hr2 (k + 2) (by omega)]; split_ifs <;> omega
  dsimp only at hcol
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [stripRightmostHookStep_def, ite_eq_left hgt', rowLen_removeRimHook hx,
    removeRimHookRowLen_def]
  dsimp only; rw [hcol_eq, hr0]
  rcases i with _ | _ | i
  · rw [ite_eq_right (Nat.not_lt_zero _), hr1, hr0, rowLen_ofRowLensFin0]
    rcases lt_or_ge (r₀ - (n + a + 1)) r₁ with hc | hc
    · rw [ite_eq_left hc, ite_eq_left (by decide : 0 + 1 < 2)]
      rw [ite_eq_left hc, ite_eq_left (by decide : 1 < 2)] at hcol
      exact hcol.1.symm
    · have hnot : ¬ (r₀ - (n + a + 1) < r₁) := not_lt.mpr hc
      rw [ite_eq_right hnot, ite_eq_right (by decide : ¬ (0 + 1 < 1)), ite_eq_left rfl]
      rw [ite_eq_right hnot, ite_eq_right (by decide : ¬ (1 < 1))] at hcol
      exact hcol.1.symm
  · rw [ite_eq_right (Nat.not_lt_zero _), hr2 2 le_rfl, hr1, rowLen_ofRowLensFin1]
    rcases lt_or_ge (r₀ - (n + a + 1)) r₁ with hc | hc
    · rw [ite_eq_left hc, ite_eq_right (by decide : ¬ (1 + 1 < 2)), ite_eq_left rfl]
      rw [ite_eq_left hc, ite_eq_left rfl] at hcol
      exact hcol.2.symm
    · have hnot : ¬ (r₀ - (n + a + 1) < r₁) := not_lt.mpr hc
      rw [ite_eq_right hnot, ite_eq_right (by decide : ¬ (1 + 1 < 1)),
        ite_eq_right (by decide : 1 + 1 ≠ 1)]
      rw [ite_eq_right hnot, ite_eq_right (by decide : (2 : ℕ) ≠ 1)] at hcol
      exact hcol.2.symm
  · rw [ite_eq_right (Nat.not_lt_zero _), hr2 (i + 2) (by omega), hr2 (i + 3) (by omega),
      rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
    by_cases hc : r₀ - (n + a + 1) < r₁ <;> simp [hc]

private lemma frobeniusEps1_one_row {k n : ℕ} (hk : 1 ≤ k) :
    frobeniusEps1 (ofRowLensFin ![k] (antitone_vec1 k)) n = n - k := by
  set d := ofRowLensFin ![k] (antitone_vec1 k)
  have hr0 : d.rowLen 0 = k := rowLen_ofRowLensFin0 _ _
  have hdur : d.durfee = 1 := by
    apply le_antisymm
    · rw [← not_lt, lt_durfee_iff, mem_iff_lt_rowLen,
        rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]; decide
    · rw [le_durfee_iff_subset]; intro i hi j hj
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      rw [mem_iff_lt_rowLen, hr0]; omega
  have hcol0 : d.colLen 0 = 1 := le_antisymm (colLen_zero_ofRowLensFin_le _ _)
    (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by rw [hr0]; omega)))
  refine frobeniusEps1_eq_of_bounds (fun i hi ↦ ?_) ?_
  · rw [hdur] at hi; rcases i with _ | _ | i
    · rw [frobeniusY_zero, frobeniusXNext_of_lt (hdur ▸ Nat.zero_lt_one),
        frobeniusArm_eq_rowLen_sub, hr0]; omega
    · rw [frobeniusY_succ, frobeniusXNext_of_ge hdur.le, frobeniusLeg_eq_colLen_sub, hcol0]; omega
    · omega
  · by_cases h : k ≤ n
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [frobeniusY_zero, frobeniusXNext_of_lt (hdur ▸ Nat.zero_lt_one),
        frobeniusArm_eq_rowLen_sub, hr0]; omega
    · refine ⟨1, hdur.ge, ?_⟩
      rw [frobeniusY_succ, frobeniusXNext_of_ge hdur.le, frobeniusLeg_eq_colLen_sub, hcol0]; omega

private lemma frobeniusEps1_two_row {k₁ k₂ n : ℕ} (hk2 : 2 ≤ k₂) (hk12 : k₂ ≤ k₁) :
    frobeniusEps1 (ofRowLensFin ![k₁, k₂] (antitone_vec2 hk12)) n = n - k₁ := by
  set d := ofRowLensFin ![k₁, k₂] (antitone_vec2 hk12)
  have hr0 : d.rowLen 0 = k₁ := rowLen_ofRowLensFin0 _ _
  have hr1 : d.rowLen 1 = k₂ := rowLen_ofRowLensFin1 _ _
  have hdur : d.durfee = 2 := by
    apply le_antisymm
    · rw [← not_lt, lt_durfee_iff, mem_iff_lt_rowLen,
        rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]; decide
    · rw [le_durfee_iff_subset]; intro i hi j hj; rw [mem_iff_lt_rowLen]
      rcases i with _ | _ | i <;> [rw [hr0]; rw [hr1]; omega] <;> omega
  have hcol0 : d.colLen 0 = 2 := le_antisymm (colLen_zero_ofRowLensFin_le _ _)
    (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by rw [hr1]; omega)))
  have hcol1 : d.colLen 1 = 2 := le_antisymm
    ((d.colLen_anti 0 1 (Nat.zero_le 1)).trans hcol0.le)
    (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by rw [hr1]; omega)))
  refine frobeniusEps1_eq_of_bounds (fun i hi ↦ ?_) ?_
  · rw [hdur] at hi; rcases i with _ | _ | _ | i
    · rw [frobeniusY_zero, frobeniusXNext_of_lt (by omega), frobeniusArm_eq_rowLen_sub, hr0]; omega
    · rw [frobeniusY_succ, frobeniusXNext_of_lt (by omega), frobeniusArm_eq_rowLen_sub,
        frobeniusLeg_eq_colLen_sub, hcol0, hr1]; omega
    · rw [frobeniusY_succ, frobeniusXNext_of_ge hdur.le, frobeniusLeg_eq_colLen_sub, hcol1]; omega
    · omega
  · by_cases h : k₁ ≤ n
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [frobeniusY_zero, frobeniusXNext_of_lt (by omega), frobeniusArm_eq_rowLen_sub, hr0]; omega
    · refine ⟨2, hdur.ge, ?_⟩
      rw [frobeniusY_succ, frobeniusXNext_of_ge hdur.le, frobeniusLeg_eq_colLen_sub, hcol1]; omega

private lemma frobeniusEps1_two_one {k₁ : ℕ} (hk1 : 1 ≤ k₁) (n : ℕ) :
    frobeniusEps1 (ofRowLensFin ![k₁, 1] (antitone_vec2 hk1)) n = max (n - k₁) 1 := by
  set d := ofRowLensFin ![k₁, 1] (antitone_vec2 hk1)
  have hr0 : d.rowLen 0 = k₁ := rowLen_ofRowLensFin0 _ _
  have hr1 : d.rowLen 1 = 1 := rowLen_ofRowLensFin1 _ _
  have hdur : d.durfee = 1 := by
    apply le_antisymm
    · rw [← not_lt, lt_durfee_iff, mem_iff_lt_rowLen, hr1]; decide
    · rw [le_durfee_iff_subset]; intro i hi j hj
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      rw [mem_iff_lt_rowLen, hr0]; omega
  have hcol0 : d.colLen 0 = 2 := le_antisymm (colLen_zero_ofRowLensFin_le _ _)
    (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by rw [hr1]; decide)))
  refine frobeniusEps1_eq_of_bounds (fun i hi ↦ ?_) ?_
  · rw [hdur] at hi; rcases i with _ | _ | i
    · rw [frobeniusY_zero, frobeniusXNext_of_lt (by omega), frobeniusArm_eq_rowLen_sub, hr0]; omega
    · rw [frobeniusY_succ, frobeniusXNext_of_ge hdur.le, frobeniusLeg_eq_colLen_sub, hcol0]; omega
    · omega
  · by_cases h : n - k₁ ≤ 1
    · refine ⟨1, hdur.ge, ?_⟩
      rw [frobeniusY_succ, frobeniusXNext_of_ge hdur.le, frobeniusLeg_eq_colLen_sub, hcol0]; omega
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [frobeniusY_zero, frobeniusXNext_of_lt (by omega), frobeniusArm_eq_rowLen_sub, hr0]; omega

private lemma rankStat_eval_bot {a n : ℕ} {p : Nat.Partition 8}
    (hs : durfeeRectSide a (ofPartition p) = n) (h0 : (ofPartition p).rowLen 0 ≤ n + a) :
    rankStat a (ofPartition p) = n := by
  have harm : rightArmDiag a (ofPartition p) = ⊥ := by
    ext ⟨i, j⟩; simp only [mem_cells, notMem_bot, iff_false]
    intro hc; rw [mem_rightArmDiag, hs, mem_iff_lt_rowLen] at hc
    have := (ofPartition p).rowLen_anti 0 i i.zero_le; dsimp only at hc; omega
  rw [rankStat_def, residualDiag_eq_stripRightmostLoop, hs, harm,
    stripRightmostLoop_of_le (by simp), frobeniusEps1_bot]

private lemma rankStat_eval_one {a n r₀ : ℕ} {p : Nat.Partition 8}
    (hs : durfeeRectSide a (ofPartition p) = n) (hn1 : 1 ≤ n)
    (hr0 : (ofPartition p).rowLen 0 = n + a + r₀) (hr0_pos : 1 ≤ r₀)
    (hr1 : n = 1 ∨ (ofPartition p).rowLen 1 ≤ n + a) :
    rankStat a (ofPartition p) =
      frobeniusEps1 (stripRightmostLoop n a (ofRowLensFin ![r₀] (antitone_vec1 r₀))) n := by
  have harm : rightArmDiag a (ofPartition p) = ofRowLensFin ![r₀] (antitone_vec1 r₀) := by
    refine eq_ofRowLensFin_one' ?_ ?_
    · rw [rowLen_rightArmDiag, hs, hr0]; omega
    · rcases hr1 with rfl | hle
      · exact (colLen_zero_rightArmDiag_le a (ofPartition p)).trans_eq hs
      · rw [← not_lt, ← mem_iff_lt_colLen, mem_rightArmDiag, hs, mem_iff_lt_rowLen]
        dsimp only; omega
  rw [rankStat_def, residualDiag_eq_stripRightmostLoop, hs, harm]

private lemma rankStat_eval_two {a n r₀ r₁ : ℕ} {p : Nat.Partition 8}
    (hs : durfeeRectSide a (ofPartition p) = n) (h2 : n = 2)
    (hr0 : (ofPartition p).rowLen 0 = n + a + r₀) (hr1 : (ofPartition p).rowLen 1 = n + a + r₁)
    (hle : r₁ ≤ r₀) :
    rankStat a (ofPartition p) =
      frobeniusEps1 (stripRightmostLoop n a (ofRowLensFin ![r₀, r₁] (antitone_vec2 hle))) n := by
  have harm : rightArmDiag a (ofPartition p) = ofRowLensFin ![r₀, r₁] (antitone_vec2 hle) := by
    refine eq_ofRowLensFin_two' hle ?_ ?_ ?_
    · rw [rowLen_rightArmDiag, hs, hr0]; omega
    · rw [rowLen_rightArmDiag, hs, hr1]; omega
    · exact (colLen_zero_rightArmDiag_le a (ofPartition p)).trans_eq (hs.trans h2)
  rw [rankStat_def, residualDiag_eq_stripRightmostLoop, hs, harm]

private lemma stripRightmostLoop_one_mod (n a r₀ : ℕ) :
    stripRightmostLoop n a (ofRowLensFin ![r₀] (antitone_vec1 r₀)) =
      ofRowLensFin ![r₀ % (n + a + 1)] (antitone_vec1 (r₀ % (n + a + 1))) := by
  induction r₀ using Nat.strong_induction_on with
  | _ r₀ ih =>
    by_cases hgt : n + a < r₀
    · have hsub : r₀ - (n + a + 1) < r₀ := by omega
      rw [stripRightmostLoop_step (by rw [rowLen_ofRowLensFin0]; dsimp; exact hgt),
        stripRightmostHookStep_one hgt, ih _ hsub]
      refine eq_ofRowLensFin_one' ?_ (colLen_zero_ofRowLensFin_le _ _)
      rw [rowLen_ofRowLensFin0]; dsimp; exact (Nat.mod_eq_sub_mod (by omega)).symm
    · rw [stripRightmostLoop_of_le (by rw [rowLen_ofRowLensFin0]; dsimp; omega)]
      refine eq_ofRowLensFin_one' ?_ (colLen_zero_ofRowLensFin_le _ _)
      rw [rowLen_ofRowLensFin0]; dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma ofRowLensFin_zero_one_eq_bot :
    ofRowLensFin ![0] (antitone_vec1 0) = ⊥ :=
  le_antisymm (le_of_forall_rowLen_le fun i ↦ by
    rcases i with _ | i
    · rw [rowLen_ofRowLensFin0]; simp
    · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]; simp) bot_le

private lemma rankStat_one_of_mod_zero {a n r₀ : ℕ} {p : Nat.Partition 8}
    (hs : durfeeRectSide a (ofPartition p) = n) (hn1 : 1 ≤ n)
    (hr0 : (ofPartition p).rowLen 0 = n + a + r₀) (hr0_pos : 1 ≤ r₀)
    (hr1 : n = 1 ∨ (ofPartition p).rowLen 1 ≤ n + a) (hmod : r₀ % (n + a + 1) = 0) :
    rankStat a (ofPartition p) = n := by
  rw [rankStat_eval_one hs hn1 hr0 hr0_pos hr1, stripRightmostLoop_one_mod]
  simp only [hmod, ofRowLensFin_zero_one_eq_bot, frobeniusEps1_bot]

private lemma rankStat_one_of_mod_pos {a n r₀ : ℕ} {p : Nat.Partition 8}
    (hs : durfeeRectSide a (ofPartition p) = n) (hn1 : 1 ≤ n)
    (hr0 : (ofPartition p).rowLen 0 = n + a + r₀) (hr0_pos : 1 ≤ r₀)
    (hr1 : n = 1 ∨ (ofPartition p).rowLen 1 ≤ n + a) (hk : 1 ≤ r₀ % (n + a + 1)) :
    rankStat a (ofPartition p) = n - r₀ % (n + a + 1) := by
  rw [rankStat_eval_one hs hn1 hr0 hr0_pos hr1, stripRightmostLoop_one_mod,
    frobeniusEps1_one_row hk]

private lemma mexOdd_mkPart {xs : List ℕ} {hpos : ∀ x ∈ xs, 0 < x} {hsum : xs.sum = 8}
    (r : ℕ) (h : (∀ k < r, 2 * k + 1 ∈ xs) ∧ 2 * r + 1 ∉ xs) :
    mexOdd (mkPart xs hpos hsum) = 2 * r + 1 :=
  mexOdd_eq_two_mul_add_one_iff.mpr h

private lemma mexEven_mkPart {xs : List ℕ} {hpos : ∀ x ∈ xs, 0 < x} {hsum : xs.sum = 8}
    (r : ℕ) (h : (∀ k < r, 2 * k + 2 ∈ xs) ∧ 2 * r + 2 ∉ xs) :
    mexEven (mkPart xs hpos hsum) = 2 * r + 2 :=
  mexEven_eq_two_mul_add_two_iff.mpr h

private lemma card_partition_eight_filter (f : Nat.Partition 8 → ℕ)
    (vals : List (Nat.Partition 8)) (hvals : vals.Nodup)
    (hmem : ∀ p : Nat.Partition 8, p ∈ vals) (v : ℕ) :
    #{p : Nat.Partition 8 | f p = v} = (vals.map f).count v := by
  have hu : (Finset.univ : Finset (Nat.Partition 8)) = vals.toFinset := by
    ext p; simp [hmem p]
  change (Finset.univ.filter (fun p : Nat.Partition 8 ↦ f p = v)).card = (vals.map f).count v
  rw [hu, show (vals.toFinset.filter fun p ↦ f p = v) =
      (vals.filter fun p ↦ f p == v).toFinset from by ext p; simp,
    List.toFinset_card_of_nodup (hvals.filter _), List.count_eq_length_filter,
    List.filter_map, List.length_map]
  rfl

private lemma sqrank_eval_bot {n : ℕ} {p : Nat.Partition 8}
    (hs : durfeeRectSide 0 (ofPartition p) = n) (h0 : (ofPartition p).rowLen 0 ≤ n) :
    sqrank (ofPartition p) = n := by
  rw [sqrank_def]; exact rankStat_eval_bot hs h0

private lemma rerank_eval_bot {n : ℕ} {p : Nat.Partition 8}
    (hs : durfeeRectSide 1 (ofPartition p) = n) (h0 : (ofPartition p).rowLen 0 ≤ n + 1) :
    rerank (ofPartition p) = n := by
  rw [rerank_def]; exact rankStat_eval_bot hs h0

private lemma sqrank_one_of_mod_zero {n r₀ : ℕ} {p : Nat.Partition 8}
    (hs : durfeeRectSide 0 (ofPartition p) = n) (hn1 : 1 ≤ n)
    (hr0 : (ofPartition p).rowLen 0 = n + 0 + r₀) (hr0_pos : 1 ≤ r₀)
    (hr1 : n = 1 ∨ (ofPartition p).rowLen 1 ≤ n + 0) (hmod : r₀ % (n + 0 + 1) = 0) :
    sqrank (ofPartition p) = n := by
  rw [sqrank_def]; exact rankStat_one_of_mod_zero hs hn1 hr0 hr0_pos hr1 hmod

private lemma sqrank_one_of_mod_pos {n r₀ : ℕ} {p : Nat.Partition 8}
    (hs : durfeeRectSide 0 (ofPartition p) = n) (hn1 : 1 ≤ n)
    (hr0 : (ofPartition p).rowLen 0 = n + 0 + r₀) (hr0_pos : 1 ≤ r₀)
    (hr1 : n = 1 ∨ (ofPartition p).rowLen 1 ≤ n + 0) (hk : 1 ≤ r₀ % (n + 0 + 1)) :
    sqrank (ofPartition p) = n - r₀ % (n + 0 + 1) := by
  rw [sqrank_def]; exact rankStat_one_of_mod_pos hs hn1 hr0 hr0_pos hr1 hk

private lemma rerank_one_of_mod_zero {n r₀ : ℕ} {p : Nat.Partition 8}
    (hs : durfeeRectSide 1 (ofPartition p) = n) (hn1 : 1 ≤ n)
    (hr0 : (ofPartition p).rowLen 0 = n + 1 + r₀) (hr0_pos : 1 ≤ r₀)
    (hr1 : n = 1 ∨ (ofPartition p).rowLen 1 ≤ n + 1) (hmod : r₀ % (n + 1 + 1) = 0) :
    rerank (ofPartition p) = n := by
  rw [rerank_def]; exact rankStat_one_of_mod_zero hs hn1 hr0 hr0_pos hr1 hmod

private lemma rerank_one_of_mod_pos {n r₀ : ℕ} {p : Nat.Partition 8}
    (hs : durfeeRectSide 1 (ofPartition p) = n) (hn1 : 1 ≤ n)
    (hr0 : (ofPartition p).rowLen 0 = n + 1 + r₀) (hr0_pos : 1 ≤ r₀)
    (hr1 : n = 1 ∨ (ofPartition p).rowLen 1 ≤ n + 1) (hk : 1 ≤ r₀ % (n + 1 + 1)) :
    rerank (ofPartition p) = n - r₀ % (n + 1 + 1) := by
  rw [rerank_def]; exact rankStat_one_of_mod_pos hs hn1 hr0 hr0_pos hr1 hk

private lemma mkPart_ext {p : Nat.Partition 8} (q : Nat.Partition 8) (h : p.parts = q.parts) :
    p = q :=
  Nat.Partition.ext h

/-- **Example 3, Table 1, and Table 2** at $n = 8$:
verifies the total partition count $22$, the exact `(sqrank, mex_{2,1}, rerank, mex_{2,2})`
quadruple on every one of the 22 partitions of $8$, and the column totals
$(7, 10, 5)$ for Table 1 and $(11, 9, 2)$ for Table 2. -/
theorem example3_tables_eight :
    Fintype.card (Nat.Partition 8) = 22 ∧
      (∀ p : Nat.Partition 8,
        let val := (sqrank (ofPartition p), mexOdd p, rerank (ofPartition p), mexEven p)
        (p.parts = ↑([1, 1, 1, 1, 1, 1, 1, 1] : List ℕ) → val = (1, 3, 0, 2)) ∧
        (p.parts = ↑([2, 1, 1, 1, 1, 1, 1] : List ℕ) → val = (0, 3, 1, 4)) ∧
        (p.parts = ↑([2, 2, 1, 1, 1, 1] : List ℕ) → val = (2, 3, 1, 4)) ∧
        (p.parts = ↑([2, 2, 2, 1, 1] : List ℕ) → val = (2, 3, 1, 4)) ∧
        (p.parts = ↑([2, 2, 2, 2] : List ℕ) → val = (2, 1, 1, 4)) ∧
        (p.parts = ↑([3, 1, 1, 1, 1, 1] : List ℕ) → val = (1, 5, 0, 2)) ∧
        (p.parts = ↑([3, 2, 1, 1, 1] : List ℕ) → val = (1, 5, 0, 4)) ∧
        (p.parts = ↑([3, 2, 2, 1] : List ℕ) → val = (1, 5, 0, 4)) ∧
        (p.parts = ↑([3, 3, 1, 1] : List ℕ) → val = (1, 5, 2, 2)) ∧
        (p.parts = ↑([3, 3, 2] : List ℕ) → val = (1, 1, 2, 4)) ∧
        (p.parts = ↑([4, 1, 1, 1, 1] : List ℕ) → val = (0, 3, 0, 2)) ∧
        (p.parts = ↑([4, 2, 1, 1] : List ℕ) → val = (0, 3, 0, 6)) ∧
        (p.parts = ↑([4, 2, 2] : List ℕ) → val = (0, 1, 0, 6)) ∧
        (p.parts = ↑([4, 3, 1] : List ℕ) → val = (1, 5, 1, 2)) ∧
        (p.parts = ↑([4, 4] : List ℕ) → val = (0, 1, 1, 2)) ∧
        (p.parts = ↑([5, 1, 1, 1] : List ℕ) → val = (1, 3, 1, 2)) ∧
        (p.parts = ↑([5, 2, 1] : List ℕ) → val = (2, 3, 1, 4)) ∧
        (p.parts = ↑([5, 3] : List ℕ) → val = (2, 1, 0, 2)) ∧
        (p.parts = ↑([6, 1, 1] : List ℕ) → val = (0, 3, 0, 2)) ∧
        (p.parts = ↑([6, 2] : List ℕ) → val = (1, 1, 0, 4)) ∧
        (p.parts = ↑([7, 1] : List ℕ) → val = (1, 3, 0, 2)) ∧
        (p.parts = ↑([8] : List ℕ) → val = (0, 1, 1, 2))) ∧
      (countSqrank 0 8 = 7 ∧ countSqrank 1 8 = 10 ∧ countSqrank 2 8 = 5) ∧
      (countMexOdd 0 8 = 7 ∧ countMexOdd 1 8 = 10 ∧ countMexOdd 2 8 = 5) ∧
      (countRerank 0 8 = 11 ∧ countRerank 1 8 = 9 ∧ countRerank 2 8 = 2) ∧
      (countMexEven 0 8 = 11 ∧ countMexEven 1 8 = 9 ∧ countMexEven 2 8 = 2) := by
  have h22 : Fintype.card (Nat.Partition 8) = 22 := by
    rw [← Finset.card_univ, partition_eight_univ_eq]
    exact List.toFinset_card_of_nodup partition_eight_nodup
  have r0_18 : durfeeRectSide 0 (ofPartition p1_8) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r0_216 : durfeeRectSide 0 (ofPartition p21_6) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r0_2214 : durfeeRectSide 0 (ofPartition p2_2_1_4) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_2312 : durfeeRectSide 0 (ofPartition p2_3_1_2) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_24 : durfeeRectSide 0 (ofPartition p2_4) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_315 : durfeeRectSide 0 (ofPartition p31_5) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r0_3213 : durfeeRectSide 0 (ofPartition p321_3) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_3221 : durfeeRectSide 0 (ofPartition p32_2_1) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_3212 : durfeeRectSide 0 (ofPartition p3_2_1_2) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_322 : durfeeRectSide 0 (ofPartition p3_2_2) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_414 : durfeeRectSide 0 (ofPartition p41_4) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r0_4212 : durfeeRectSide 0 (ofPartition p421_2) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_422 : durfeeRectSide 0 (ofPartition p42_2) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_431 : durfeeRectSide 0 (ofPartition p431) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_42 : durfeeRectSide 0 (ofPartition p4_2) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_513 : durfeeRectSide 0 (ofPartition p51_3) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r0_521 : durfeeRectSide 0 (ofPartition p521) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_53 : durfeeRectSide 0 (ofPartition p53) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_612 : durfeeRectSide 0 (ofPartition p61_2) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r0_62 : durfeeRectSide 0 (ofPartition p62) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r0_71 : durfeeRectSide 0 (ofPartition p71) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r0_8 : durfeeRectSide 0 (ofPartition p8) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_18 : durfeeRectSide 1 (ofPartition p1_8) = 0 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (by decide)
  have r1_216 : durfeeRectSide 1 (ofPartition p21_6) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_2214 : durfeeRectSide 1 (ofPartition p2_2_1_4) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_2312 : durfeeRectSide 1 (ofPartition p2_3_1_2) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_24 : durfeeRectSide 1 (ofPartition p2_4) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_315 : durfeeRectSide 1 (ofPartition p31_5) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_3213 : durfeeRectSide 1 (ofPartition p321_3) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_3221 : durfeeRectSide 1 (ofPartition p32_2_1) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_3212 : durfeeRectSide 1 (ofPartition p3_2_1_2) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r1_322 : durfeeRectSide 1 (ofPartition p3_2_2) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r1_414 : durfeeRectSide 1 (ofPartition p41_4) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_4212 : durfeeRectSide 1 (ofPartition p421_2) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_422 : durfeeRectSide 1 (ofPartition p42_2) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_431 : durfeeRectSide 1 (ofPartition p431) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r1_42 : durfeeRectSide 1 (ofPartition p4_2) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r1_513 : durfeeRectSide 1 (ofPartition p51_3) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_521 : durfeeRectSide 1 (ofPartition p521) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_53 : durfeeRectSide 1 (ofPartition p53) = 2 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i <;> decide) (by decide)
  have r1_612 : durfeeRectSide 1 (ofPartition p61_2) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_62 : durfeeRectSide 1 (ofPartition p62) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_71 : durfeeRectSide 1 (ofPartition p71) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have r1_8 : durfeeRectSide 1 (ofPartition p8) = 1 :=
    durfeeRectSide_mkPart (by decide) _ _ (fun i hi ↦ by interval_cases i; decide) (by decide)
  have hsq1 : sqrank (ofPartition p1_8) = 1 :=
    sqrank_eval_bot r0_18 (by rw [p1_8, rowLen_mkPart (by decide) _ _ 0]; decide)
  have hsq2 : sqrank (ofPartition p21_6) = 0 :=
    sqrank_one_of_mod_pos r0_216 le_rfl (by rw [p21_6, rowLen_mkPart (by decide) _ _ 0]; decide)
      le_rfl (Or.inl rfl) (by decide)
  have hsq3 : sqrank (ofPartition p2_2_1_4) = 2 :=
    sqrank_eval_bot r0_2214 (by rw [p2_2_1_4, rowLen_mkPart (by decide) _ _ 0]; decide)
  have hsq4 : sqrank (ofPartition p2_3_1_2) = 2 :=
    sqrank_eval_bot r0_2312 (by rw [p2_3_1_2, rowLen_mkPart (by decide) _ _ 0]; decide)
  have hsq5 : sqrank (ofPartition p2_4) = 2 :=
    sqrank_eval_bot r0_24 (by rw [p2_4, rowLen_mkPart (by decide) _ _ 0]; decide)
  have hsq6 : sqrank (ofPartition p31_5) = 1 :=
    sqrank_one_of_mod_zero (r₀ := 2) r0_315 le_rfl
      (by rw [p31_5, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hsq7 : sqrank (ofPartition p321_3) = 1 :=
    sqrank_one_of_mod_pos r0_3213 (by decide)
      (by rw [p321_3, rowLen_mkPart (by decide) _ _ 0]; decide)
      le_rfl (Or.inr (by rw [p321_3, rowLen_mkPart (by decide) _ _ 1]; decide)) (by decide)
  have hsq8 : sqrank (ofPartition p32_2_1) = 1 :=
    sqrank_one_of_mod_pos r0_3221 (by decide)
      (by rw [p32_2_1, rowLen_mkPart (by decide) _ _ 0]; decide)
      le_rfl (Or.inr (by rw [p32_2_1, rowLen_mkPart (by decide) _ _ 1]; decide)) (by decide)
  have hsq9 : sqrank (ofPartition p3_2_1_2) = 1 := by
    rw [sqrank_def, rankStat_eval_two (r₀ := 1) (r₁ := 1) r0_3212 rfl
        (by rw [p3_2_1_2, rowLen_mkPart (by decide) _ _ 0]; decide)
        (by rw [p3_2_1_2, rowLen_mkPart (by decide) _ _ 1]; decide) le_rfl,
      stripRightmostLoop_of_le (by rw [rowLen_ofRowLensFin0]; decide),
      frobeniusEps1_two_one le_rfl 2]
    decide
  have hsq10 : sqrank (ofPartition p3_2_2) = 1 := by
    rw [sqrank_def, rankStat_eval_two (r₀ := 1) (r₁ := 1) r0_322 rfl
        (by rw [p3_2_2, rowLen_mkPart (by decide) _ _ 0]; decide)
        (by rw [p3_2_2, rowLen_mkPart (by decide) _ _ 1]; decide) le_rfl,
      stripRightmostLoop_of_le (by rw [rowLen_ofRowLensFin0]; decide),
      frobeniusEps1_two_one le_rfl 2]
    decide
  have hsq11 : sqrank (ofPartition p41_4) = 0 :=
    sqrank_one_of_mod_pos (r₀ := 3) r0_414 le_rfl
      (by rw [p41_4, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hsq12 : sqrank (ofPartition p421_2) = 0 :=
    sqrank_one_of_mod_pos (r₀ := 2) r0_4212 (by decide)
      (by rw [p421_2, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inr (by rw [p421_2, rowLen_mkPart (by decide) _ _ 1]; decide)) (by decide)
  have hsq13 : sqrank (ofPartition p42_2) = 0 :=
    sqrank_one_of_mod_pos (r₀ := 2) r0_422 (by decide)
      (by rw [p42_2, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inr (by rw [p42_2, rowLen_mkPart (by decide) _ _ 1]; decide)) (by decide)
  have hsq14 : sqrank (ofPartition p431) = 1 := by
    rw [sqrank_def, rankStat_eval_two (r₀ := 2) (r₁ := 1) r0_431 rfl
        (by rw [p431, rowLen_mkPart (by decide) _ _ 0]; decide)
        (by rw [p431, rowLen_mkPart (by decide) _ _ 1]; decide) (by decide),
      stripRightmostLoop_of_le (by rw [rowLen_ofRowLensFin0]; decide),
      frobeniusEps1_two_one (by decide) 2]
    decide
  have hsq15 : sqrank (ofPartition p4_2) = 0 := by
    rw [sqrank_def, rankStat_eval_two (r₀ := 2) (r₁ := 2) r0_42 rfl
        (by rw [p4_2, rowLen_mkPart (by decide) _ _ 0]; decide)
        (by rw [p4_2, rowLen_mkPart (by decide) _ _ 1]; decide) le_rfl,
      stripRightmostLoop_of_le (by rw [rowLen_ofRowLensFin0]; decide),
      frobeniusEps1_two_row le_rfl le_rfl]
  have hsq16 : sqrank (ofPartition p51_3) = 1 :=
    sqrank_one_of_mod_zero (r₀ := 4) r0_513 le_rfl
      (by rw [p51_3, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hsq17 : sqrank (ofPartition p521) = 2 :=
    sqrank_one_of_mod_zero (r₀ := 3) r0_521 (by decide)
      (by rw [p521, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inr (by rw [p521, rowLen_mkPart (by decide) _ _ 1]; decide)) (by decide)
  have hsq18 : sqrank (ofPartition p53) = 2 := by
    have hs1 := stripRightmostHookStep_two (n := 2) (a := 0) (r₀ := 3) (r₁ := 1)
      (r₀' := 0) (r₁' := 0) (by decide) (by decide) (by decide) (by decide)
    have h00 : ofRowLensFin ![0, 0] (antitone_vec2 (by decide)) = ⊥ :=
      rowLen_injective (funext fun i ↦ by
        match i with
        | 0 => rw [rowLen_ofRowLensFin0]; simp
        | 1 => rw [rowLen_ofRowLensFin1]; simp
        | i + 2 => rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]; simp)
    rw [sqrank_def, rankStat_eval_two (r₀ := 3) (r₁ := 1) r0_53 rfl
        (by rw [p53, rowLen_mkPart (by decide) _ _ 0]; decide)
        (by rw [p53, rowLen_mkPart (by decide) _ _ 1]; decide) (by decide),
      stripRightmostLoop_step (by rw [rowLen_ofRowLensFin0]; decide), hs1, h00,
      stripRightmostLoop_of_le (by simp), frobeniusEps1_bot]
  have hsq19 : sqrank (ofPartition p61_2) = 0 :=
    sqrank_one_of_mod_pos (r₀ := 5) r0_612 le_rfl
      (by rw [p61_2, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hsq20 : sqrank (ofPartition p62) = 1 :=
    sqrank_one_of_mod_pos (r₀ := 4) r0_62 (by decide)
      (by rw [p62, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inr (by rw [p62, rowLen_mkPart (by decide) _ _ 1]; decide)) (by decide)
  have hsq21 : sqrank (ofPartition p71) = 1 :=
    sqrank_one_of_mod_zero (r₀ := 6) r0_71 le_rfl
      (by rw [p71, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hsq22 : sqrank (ofPartition p8) = 0 :=
    sqrank_one_of_mod_pos (r₀ := 7) r0_8 le_rfl
      (by rw [p8, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hre1 : rerank (ofPartition p1_8) = 0 :=
    rerank_eval_bot r1_18 (by rw [p1_8, rowLen_mkPart (by decide) _ _ 0]; decide)
  have hre2 : rerank (ofPartition p21_6) = 1 :=
    rerank_eval_bot r1_216 (by rw [p21_6, rowLen_mkPart (by decide) _ _ 0]; decide)
  have hre3 : rerank (ofPartition p2_2_1_4) = 1 :=
    rerank_eval_bot r1_2214 (by rw [p2_2_1_4, rowLen_mkPart (by decide) _ _ 0]; decide)
  have hre4 : rerank (ofPartition p2_3_1_2) = 1 :=
    rerank_eval_bot r1_2312 (by rw [p2_3_1_2, rowLen_mkPart (by decide) _ _ 0]; decide)
  have hre5 : rerank (ofPartition p2_4) = 1 :=
    rerank_eval_bot r1_24 (by rw [p2_4, rowLen_mkPart (by decide) _ _ 0]; decide)
  have hre6 : rerank (ofPartition p31_5) = 0 :=
    rerank_one_of_mod_pos (r₀ := 1) r1_315 le_rfl
      (by rw [p31_5, rowLen_mkPart (by decide) _ _ 0]; decide)
      le_rfl (Or.inl rfl) (by decide)
  have hre7 : rerank (ofPartition p321_3) = 0 :=
    rerank_one_of_mod_pos (r₀ := 1) r1_3213 le_rfl
      (by rw [p321_3, rowLen_mkPart (by decide) _ _ 0]; decide)
      le_rfl (Or.inl rfl) (by decide)
  have hre8 : rerank (ofPartition p32_2_1) = 0 :=
    rerank_one_of_mod_pos (r₀ := 1) r1_3221 le_rfl
      (by rw [p32_2_1, rowLen_mkPart (by decide) _ _ 0]; decide)
      le_rfl (Or.inl rfl) (by decide)
  have hre9 : rerank (ofPartition p3_2_1_2) = 2 :=
    rerank_eval_bot r1_3212 (by rw [p3_2_1_2, rowLen_mkPart (by decide) _ _ 0]; decide)
  have hre10 : rerank (ofPartition p3_2_2) = 2 :=
    rerank_eval_bot r1_322 (by rw [p3_2_2, rowLen_mkPart (by decide) _ _ 0]; decide)
  have hre11 : rerank (ofPartition p41_4) = 0 :=
    rerank_one_of_mod_pos (r₀ := 2) r1_414 le_rfl
      (by rw [p41_4, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hre12 : rerank (ofPartition p421_2) = 0 :=
    rerank_one_of_mod_pos (r₀ := 2) r1_4212 le_rfl
      (by rw [p421_2, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hre13 : rerank (ofPartition p42_2) = 0 :=
    rerank_one_of_mod_pos (r₀ := 2) r1_422 le_rfl
      (by rw [p42_2, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hre14 : rerank (ofPartition p431) = 1 :=
    rerank_one_of_mod_pos (r₀ := 1) r1_431 (by decide)
      (by rw [p431, rowLen_mkPart (by decide) _ _ 0]; decide)
      le_rfl (Or.inr (by rw [p431, rowLen_mkPart (by decide) _ _ 1]; decide)) (by decide)
  have hre15 : rerank (ofPartition p4_2) = 1 := by
    rw [rerank_def, rankStat_eval_two (r₀ := 1) (r₁ := 1) r1_42 rfl
        (by rw [p4_2, rowLen_mkPart (by decide) _ _ 0]; decide)
        (by rw [p4_2, rowLen_mkPart (by decide) _ _ 1]; decide) le_rfl,
      stripRightmostLoop_of_le (by rw [rowLen_ofRowLensFin0]; decide),
      frobeniusEps1_two_one le_rfl 2]
    decide
  have hre16 : rerank (ofPartition p51_3) = 1 :=
    rerank_one_of_mod_zero (r₀ := 3) r1_513 le_rfl
      (by rw [p51_3, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hre17 : rerank (ofPartition p521) = 1 :=
    rerank_one_of_mod_zero (r₀ := 3) r1_521 le_rfl
      (by rw [p521, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hre18 : rerank (ofPartition p53) = 0 :=
    rerank_one_of_mod_pos (r₀ := 2) r1_53 (by decide)
      (by rw [p53, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inr (by rw [p53, rowLen_mkPart (by decide) _ _ 1]; decide)) (by decide)
  have hre19 : rerank (ofPartition p61_2) = 0 :=
    rerank_one_of_mod_pos (r₀ := 4) r1_612 le_rfl
      (by rw [p61_2, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hre20 : rerank (ofPartition p62) = 0 :=
    rerank_one_of_mod_pos (r₀ := 4) r1_62 le_rfl
      (by rw [p62, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hre21 : rerank (ofPartition p71) = 0 :=
    rerank_one_of_mod_pos (r₀ := 5) r1_71 le_rfl
      (by rw [p71, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hre22 : rerank (ofPartition p8) = 1 :=
    rerank_one_of_mod_zero (r₀ := 6) r1_8 le_rfl
      (by rw [p8, rowLen_mkPart (by decide) _ _ 0]; decide)
      (by decide) (Or.inl rfl) (by decide)
  have hmo1 : mexOdd p1_8 = 3 :=
    mexOdd_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hmo2 : mexOdd p21_6 = 3 :=
    mexOdd_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hmo3 : mexOdd p2_2_1_4 = 3 :=
    mexOdd_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hmo4 : mexOdd p2_3_1_2 = 3 :=
    mexOdd_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hmo5 : mexOdd p2_4 = 1 :=
    mexOdd_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hmo6 : mexOdd p31_5 = 5 :=
    mexOdd_mkPart 2 ⟨fun k hk ↦ by interval_cases k <;> decide, by decide⟩
  have hmo7 : mexOdd p321_3 = 5 :=
    mexOdd_mkPart 2 ⟨fun k hk ↦ by interval_cases k <;> decide, by decide⟩
  have hmo8 : mexOdd p32_2_1 = 5 :=
    mexOdd_mkPart 2 ⟨fun k hk ↦ by interval_cases k <;> decide, by decide⟩
  have hmo9 : mexOdd p3_2_1_2 = 5 :=
    mexOdd_mkPart 2 ⟨fun k hk ↦ by interval_cases k <;> decide, by decide⟩
  have hmo10 : mexOdd p3_2_2 = 1 :=
    mexOdd_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hmo11 : mexOdd p41_4 = 3 :=
    mexOdd_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hmo12 : mexOdd p421_2 = 3 :=
    mexOdd_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hmo13 : mexOdd p42_2 = 1 :=
    mexOdd_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hmo14 : mexOdd p431 = 5 :=
    mexOdd_mkPart 2 ⟨fun k hk ↦ by interval_cases k <;> decide, by decide⟩
  have hmo15 : mexOdd p4_2 = 1 :=
    mexOdd_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hmo16 : mexOdd p51_3 = 3 :=
    mexOdd_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hmo17 : mexOdd p521 = 3 :=
    mexOdd_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hmo18 : mexOdd p53 = 1 :=
    mexOdd_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hmo19 : mexOdd p61_2 = 3 :=
    mexOdd_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hmo20 : mexOdd p62 = 1 :=
    mexOdd_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hmo21 : mexOdd p71 = 3 :=
    mexOdd_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hmo22 : mexOdd p8 = 1 :=
    mexOdd_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hme1 : mexEven p1_8 = 2 :=
    mexEven_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hme2 : mexEven p21_6 = 4 :=
    mexEven_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hme3 : mexEven p2_2_1_4 = 4 :=
    mexEven_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hme4 : mexEven p2_3_1_2 = 4 :=
    mexEven_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hme5 : mexEven p2_4 = 4 :=
    mexEven_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hme6 : mexEven p31_5 = 2 :=
    mexEven_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hme7 : mexEven p321_3 = 4 :=
    mexEven_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hme8 : mexEven p32_2_1 = 4 :=
    mexEven_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hme9 : mexEven p3_2_1_2 = 2 :=
    mexEven_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hme10 : mexEven p3_2_2 = 4 :=
    mexEven_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hme11 : mexEven p41_4 = 2 :=
    mexEven_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hme12 : mexEven p421_2 = 6 :=
    mexEven_mkPart 2 ⟨fun k hk ↦ by interval_cases k <;> decide, by decide⟩
  have hme13 : mexEven p42_2 = 6 :=
    mexEven_mkPart 2 ⟨fun k hk ↦ by interval_cases k <;> decide, by decide⟩
  have hme14 : mexEven p431 = 2 :=
    mexEven_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hme15 : mexEven p4_2 = 2 :=
    mexEven_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hme16 : mexEven p51_3 = 2 :=
    mexEven_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hme17 : mexEven p521 = 4 :=
    mexEven_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hme18 : mexEven p53 = 2 :=
    mexEven_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hme19 : mexEven p61_2 = 2 :=
    mexEven_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hme20 : mexEven p62 = 4 :=
    mexEven_mkPart 1 ⟨fun k hk ↦ by interval_cases k; decide, by decide⟩
  have hme21 : mexEven p71 = 2 :=
    mexEven_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hme22 : mexEven p8 = 2 :=
    mexEven_mkPart 0 ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by decide⟩
  have hmem : ∀ p : Nat.Partition 8,
      p ∈ ([p1_8, p21_6, p2_2_1_4, p2_3_1_2, p2_4, p31_5, p321_3, p32_2_1, p3_2_1_2, p3_2_2,
        p41_4, p421_2, p42_2, p431, p4_2, p51_3, p521, p53, p61_2, p62, p71, p8] :
        List (Nat.Partition 8)) := fun p ↦ by
    rw [← List.mem_toFinset, ← partition_eight_univ_eq]; exact Finset.mem_univ p
  have hsq_list : ([p1_8, p21_6, p2_2_1_4, p2_3_1_2, p2_4, p31_5, p321_3, p32_2_1, p3_2_1_2,
      p3_2_2, p41_4, p421_2, p42_2, p431, p4_2, p51_3, p521, p53, p61_2, p62, p71, p8].map
      fun p ↦ sqrank (ofPartition p)) =
      [1, 0, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 2, 2, 0, 1, 1, 0] := by
    simp only [List.map_cons, List.map_nil, hsq1, hsq2, hsq3, hsq4, hsq5, hsq6, hsq7, hsq8, hsq9,
      hsq10, hsq11, hsq12, hsq13, hsq14, hsq15, hsq16, hsq17, hsq18, hsq19, hsq20, hsq21, hsq22]
  have hmo_list : ([p1_8, p21_6, p2_2_1_4, p2_3_1_2, p2_4, p31_5, p321_3, p32_2_1, p3_2_1_2,
      p3_2_2, p41_4, p421_2, p42_2, p431, p4_2, p51_3, p521, p53, p61_2, p62, p71, p8].map
      mexOdd) =
      [3, 3, 3, 3, 1, 5, 5, 5, 5, 1, 3, 3, 1, 5, 1, 3, 3, 1, 3, 1, 3, 1] := by
    simp only [List.map_cons, List.map_nil, hmo1, hmo2, hmo3, hmo4, hmo5, hmo6, hmo7, hmo8, hmo9,
      hmo10, hmo11, hmo12, hmo13, hmo14, hmo15, hmo16, hmo17, hmo18, hmo19, hmo20, hmo21, hmo22]
  have hre_list : ([p1_8, p21_6, p2_2_1_4, p2_3_1_2, p2_4, p31_5, p321_3, p32_2_1, p3_2_1_2,
      p3_2_2, p41_4, p421_2, p42_2, p431, p4_2, p51_3, p521, p53, p61_2, p62, p71, p8].map
      fun p ↦ rerank (ofPartition p)) =
      [0, 1, 1, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1] := by
    simp only [List.map_cons, List.map_nil, hre1, hre2, hre3, hre4, hre5, hre6, hre7, hre8, hre9,
      hre10, hre11, hre12, hre13, hre14, hre15, hre16, hre17, hre18, hre19, hre20, hre21, hre22]
  have hme_list : ([p1_8, p21_6, p2_2_1_4, p2_3_1_2, p2_4, p31_5, p321_3, p32_2_1, p3_2_1_2,
      p3_2_2, p41_4, p421_2, p42_2, p431, p4_2, p51_3, p521, p53, p61_2, p62, p71, p8].map
      mexEven) =
      [2, 4, 4, 4, 4, 2, 4, 4, 2, 4, 2, 6, 6, 2, 2, 2, 4, 2, 2, 4, 2, 2] := by
    simp only [List.map_cons, List.map_nil, hme1, hme2, hme3, hme4, hme5, hme6, hme7, hme8, hme9,
      hme10, hme11, hme12, hme13, hme14, hme15, hme16, hme17, hme18, hme19, hme20, hme21, hme22]
  have hsq_cnt : ∀ r, countSqrank r 8 =
      [1, 0, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 2, 2, 0, 1, 1, 0].count r := fun r ↦ by
    rw [countSqrank_def,
      card_partition_eight_filter (fun p ↦ sqrank (ofPartition p)) _ partition_eight_nodup hmem r,
      hsq_list]
  have hmo_cnt : ∀ r, countMexOdd r 8 =
      [3, 3, 3, 3, 1, 5, 5, 5, 5, 1, 3, 3, 1, 5, 1, 3, 3, 1, 3, 1, 3, 1].count (2 * r + 1) :=
    fun r ↦ by
      rw [countMexOdd_def,
        card_partition_eight_filter mexOdd _ partition_eight_nodup hmem (2 * r + 1), hmo_list]
  have hre_cnt : ∀ r, countRerank r 8 =
      [0, 1, 1, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1].count r := fun r ↦ by
    rw [countRerank_def,
      card_partition_eight_filter (fun p ↦ rerank (ofPartition p)) _ partition_eight_nodup hmem r,
      hre_list]
  have hme_cnt : ∀ r, countMexEven r 8 =
      [2, 4, 4, 4, 4, 2, 4, 4, 2, 4, 2, 6, 6, 2, 2, 2, 4, 2, 2, 4, 2, 2].count (2 * r + 2) :=
    fun r ↦ by
      rw [countMexEven_def,
        card_partition_eight_filter mexEven _ partition_eight_nodup hmem (2 * r + 2), hme_list]
  refine ⟨h22, fun p ↦ ?_, ⟨by rw [hsq_cnt 0]; decide, by rw [hsq_cnt 1]; decide,
      by rw [hsq_cnt 2]; decide⟩,
    ⟨by rw [hmo_cnt 0]; decide, by rw [hmo_cnt 1]; decide, by rw [hmo_cnt 2]; decide⟩,
    ⟨by rw [hre_cnt 0]; decide, by rw [hre_cnt 1]; decide, by rw [hre_cnt 2]; decide⟩,
    ⟨by rw [hme_cnt 0]; decide, by rw [hme_cnt 1]; decide, by rw [hme_cnt 2]; decide⟩⟩
  refine ⟨fun h ↦ by rw [mkPart_ext p1_8 h, hsq1, hmo1, hre1, hme1],
    fun h ↦ by rw [mkPart_ext p21_6 h, hsq2, hmo2, hre2, hme2],
    fun h ↦ by rw [mkPart_ext p2_2_1_4 h, hsq3, hmo3, hre3, hme3],
    fun h ↦ by rw [mkPart_ext p2_3_1_2 h, hsq4, hmo4, hre4, hme4],
    fun h ↦ by rw [mkPart_ext p2_4 h, hsq5, hmo5, hre5, hme5],
    fun h ↦ by rw [mkPart_ext p31_5 h, hsq6, hmo6, hre6, hme6],
    fun h ↦ by rw [mkPart_ext p321_3 h, hsq7, hmo7, hre7, hme7],
    fun h ↦ by rw [mkPart_ext p32_2_1 h, hsq8, hmo8, hre8, hme8],
    fun h ↦ by rw [mkPart_ext p3_2_1_2 h, hsq9, hmo9, hre9, hme9],
    fun h ↦ by rw [mkPart_ext p3_2_2 h, hsq10, hmo10, hre10, hme10],
    fun h ↦ by rw [mkPart_ext p41_4 h, hsq11, hmo11, hre11, hme11],
    fun h ↦ by rw [mkPart_ext p421_2 h, hsq12, hmo12, hre12, hme12],
    fun h ↦ by rw [mkPart_ext p42_2 h, hsq13, hmo13, hre13, hme13],
    fun h ↦ by rw [mkPart_ext p431 h, hsq14, hmo14, hre14, hme14],
    fun h ↦ by rw [mkPart_ext p4_2 h, hsq15, hmo15, hre15, hme15],
    fun h ↦ by rw [mkPart_ext p51_3 h, hsq16, hmo16, hre16, hme16],
    fun h ↦ by rw [mkPart_ext p521 h, hsq17, hmo17, hre17, hme17],
    fun h ↦ by rw [mkPart_ext p53 h, hsq18, hmo18, hre18, hme18],
    fun h ↦ by rw [mkPart_ext p61_2 h, hsq19, hmo19, hre19, hme19],
    fun h ↦ by rw [mkPart_ext p62 h, hsq20, hmo20, hre20, hme20],
    fun h ↦ by rw [mkPart_ext p71 h, hsq21, hmo21, hre21, hme21],
    fun h ↦ by rw [mkPart_ext p8 h, hsq22, hmo22, hre22, hme22]⟩

end Example3Tables

end Papers.arxiv_2412_19503
