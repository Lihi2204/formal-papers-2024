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

public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import PaperLib.Combinatorics.Young.RimHookRemoval

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Bounded Partition Families and Rim-Hook Strip/Stick Operations

Formalization of the bounded partition families (`AtMostParts`, `PartsLe`, `BoundedParts`,
`PartsInIoc`), finite energy-`M` slices, the rim of a Ferrers diagram, rim-hook arm length, and
single-step longest rightmost rim-hook stripping/sticking operations from Sections 2 and 6 of
Taichiro Takagi, *A polynomial bosonic form of statistical configuration sums and the odd/even
minimal excludant in integer partitions* (`arXiv:2412.19503v4`, `takagi2024_2_revised_eps.tex`).

## Main declarations

- `Papers.arxiv_2412_19503.AtMostParts`, `Papers.arxiv_2412_19503.PartsLe`,
  `Papers.arxiv_2412_19503.BoundedParts`, `Papers.arxiv_2412_19503.PartsInIoc`,
  `Papers.arxiv_2412_19503.boundedPartsEquivFin`: restricted Young diagram families
  $\mathscr{P}^{(n)}$, $\mathscr{P}_l$, $\mathscr{P}^{(n)}_l$, and $\mathscr{P}_{(a, b]}$, together
  with finiteness instances on bounded diagrams and energy-`M` slices.
- `Papers.arxiv_2412_19503.rim`, `Papers.arxiv_2412_19503.IsRimHookOnRim`,
  `Papers.arxiv_2412_19503.rimHookCols`, `Papers.arxiv_2412_19503.rimHookArmLen`,
  `Papers.arxiv_2412_19503.frobeniusArm_rim`, `Papers.arxiv_2412_19503.frobeniusLeg_rim`:
  the rim of a Young diagram and the arm length of a rim hook.
- `Papers.arxiv_2412_19503.stripRightmostHookStep`,
  `Papers.arxiv_2412_19503.stripRightmostHookStep_unique_longest`,
  `Papers.arxiv_2412_19503.stripRightmostLoop`,
  `Papers.arxiv_2412_19503.stripRightmostLoop_spec`,
  `Papers.arxiv_2412_19503.stickRimHookStep`,
  `Papers.arxiv_2412_19503.stripRightmostHookStep_stickRimHookStep`,
  `Papers.arxiv_2412_19503.stickRimHookStep_stripRightmostHookStep`: stripping and sticking the
  longest rightmost rim hook of arm length $n + a$, the Section 2 iterative stripping loop, and
  their mutual invertibility.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v4`):
  - Section 2: `Papers.arxiv_2412_19503.rim`,
    `Papers.arxiv_2412_19503.frobeniusArm_rim`, `Papers.arxiv_2412_19503.frobeniusLeg_rim`,
    `Papers.arxiv_2412_19503.IsRimHookOnRim`, `Papers.arxiv_2412_19503.rimHookCols`,
    `Papers.arxiv_2412_19503.rimHookArmLen`,
    `Papers.arxiv_2412_19503.stripRightmostHookStep`,
    `Papers.arxiv_2412_19503.stripRightmostHookStep_unique_longest`,
    `Papers.arxiv_2412_19503.stripRightmostLoop`,
    `Papers.arxiv_2412_19503.stripRightmostLoop_spec`.
  - Sections 5–6: `Papers.arxiv_2412_19503.AtMostParts`,
    `Papers.arxiv_2412_19503.PartsLe`, `Papers.arxiv_2412_19503.BoundedParts`,
    `Papers.arxiv_2412_19503.PartsInIoc`, `Papers.arxiv_2412_19503.stickRimHookStep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_19503

open YoungDiagram
open scoped BigOperators Finset

/-! ### 1. Partition Families and Finite Energy Slices -/

/-- Young diagrams with at most `n` parts (`μ.colLen 0 ≤ n`, representing $\mathscr{P}^{(n)}$). -/
abbrev AtMostParts (n : ℕ) := {μ : YoungDiagram // μ.colLen 0 ≤ n}

/-- Young diagrams with each part at most `l` (`μ.rowLen 0 ≤ l`, representing $\mathscr{P}_l$). -/
abbrev PartsLe (l : ℕ) := {μ : YoungDiagram // μ.rowLen 0 ≤ l}

/-- Young diagrams with at most `n` parts, each at most `l` (representing
$\mathscr{P}^{(n)}_l$). -/
abbrev BoundedParts (n l : ℕ) := {μ : YoungDiagram // μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ l}

/-- Young diagrams whose parts all lie in `(a, b]`. -/
abbrev PartsInIoc (a b : ℕ) := {μ : YoungDiagram // ∀ p ∈ μ.rowLens, a < p ∧ p ≤ b}

theorem rowLen_zero_le_iff_forall_mem_rowLens {μ : YoungDiagram} {l : ℕ} :
    μ.rowLen 0 ≤ l ↔ ∀ p ∈ μ.rowLens, p ≤ l := by
  refine ⟨fun h p hp ↦ ?_, fun h ↦ ?_⟩
  · rw [rowLens, List.mem_map] at hp; obtain ⟨i, _, rfl⟩ := hp
    exact (μ.rowLen_anti 0 i (Nat.zero_le i)).trans h
  · rcases Nat.eq_zero_or_pos (μ.colLen 0) with h0 | hpos
    · rw [rowLen_eq_zero_of_colLen_le h0.le]; exact Nat.zero_le l
    · have hl : 0 < μ.rowLens.length := by rw [length_rowLens]; exact hpos
      exact h _ (by rw [← get_rowLens (h := hl)]; exact List.getElem_mem hl)

/-- Outside `(a, b]`, every diagram in `PartsInIoc a b` has zero row multiplicity. -/
theorem rowMult_eq_zero_of_partsInIoc {a b k : ℕ} {μ : YoungDiagram}
    (h : ∀ p ∈ μ.rowLens, a < p ∧ p ≤ b) (hk : k ≤ a ∨ b < k) : μ.rowMult k = 0 := by
  rw [rowMult_eq_count_rowLens, Multiset.coe_count, List.count_eq_zero]
  exact fun hm ↦ by have := h k hm; omega

private instance instDecidableAntitoneFin {n : ℕ} {α : Type*} [LinearOrder α] :
    DecidablePred (Antitone : (Fin n → α) → Prop) := fun f ↦
  decidable_of_iff (∀ i j : Fin n, i ≤ j → f j ≤ f i)
    ⟨fun h _ _ hij ↦ h _ _ hij, fun h _ _ hij ↦ h hij⟩

/-- Equivalence between `BoundedParts n l` and weakly decreasing `n`-tuples in `Fin (l + 1)`. -/
def boundedPartsEquivFin (n l : ℕ) :
    BoundedParts n l ≃ {f : Fin n → Fin (l + 1) // Antitone f} where
  toFun μ := ⟨fun i ↦ ⟨μ.1.rowLen i, by
    have := μ.1.rowLen_anti 0 i i.1.zero_le; have := μ.2.2; omega⟩,
    fun _ _ h ↦ Fin.mk_le_mk.mpr (μ.1.rowLen_anti _ _ h)⟩
  invFun f := ⟨ofRowLensFin (fun i ↦ (f.1 i).1) (fun _ _ h ↦ f.2 h),
    ⟨colLen_zero_ofRowLensFin_le _ _, by
      cases n with
      | zero => exact (rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl).le.trans (Nat.zero_le l)
      | succ n =>
        have h0 := rowLen_ofRowLensFin (fun i ↦ (f.1 i).1) (fun _ _ h ↦ f.2 h) ⟨0, Nat.succ_pos n⟩
        dsimp only at h0; rw [h0]; exact Nat.lt_succ_iff.mp (f.1 ⟨0, Nat.succ_pos n⟩).2⟩⟩
  left_inv μ := Subtype.ext (ofRowLensFin_rowLen μ.1 μ.2.1)
  right_inv f := Subtype.ext (funext fun i ↦ Fin.ext (rowLen_ofRowLensFin _ _ i))

@[simp] theorem boundedPartsEquivFin_apply_val (n l : ℕ) (μ : BoundedParts n l) (i : Fin n) :
    ((boundedPartsEquivFin n l μ).1 i : ℕ) = μ.1.rowLen i := by rfl

/-- Finiteness of `BoundedParts n l`. -/
scoped instance instFintypeBoundedParts (n l : ℕ) : Fintype (BoundedParts n l) :=
  Fintype.ofEquiv {f : Fin n → Fin (l + 1) // Antitone f} (boundedPartsEquivFin n l).symm

/-- Finiteness of the energy-`M` slice `{μ : YoungDiagram // μ.card = M}`. -/
noncomputable scoped instance instFintypeCardEq (M : ℕ) :
    Fintype {μ : YoungDiagram // μ.card = M} :=
  Fintype.ofEquiv (Nat.Partition M) equivPartition.symm

/-- Energy-`M` equivalence between `AtMostParts n` and partitions of `M` with `≤ n` parts. -/
def atMostPartsCardEquivPartition (n M : ℕ) :
    {μ : AtMostParts n // μ.1.card = M} ≃ {p : Nat.Partition M // p.parts.card ≤ n} where
  toFun μ := ⟨equivPartition ⟨μ.1.1, μ.2⟩, by
    change (μ.1.1.toPartition μ.2).parts.card ≤ n
    rw [toPartition_parts, Multiset.coe_card, length_rowLens]; exact μ.1.2⟩
  invFun p := ⟨⟨(equivPartition.symm p.1).1, by
    change (ofPartition p.1).colLen 0 ≤ n
    rw [colLen_zero_ofPartition]; exact p.2⟩, (equivPartition.symm p.1).2⟩
  left_inv μ := Subtype.ext (Subtype.ext (ofPartition_toPartition μ.2))
  right_inv _ := Subtype.ext toPartition_ofPartition

/-- Finiteness of the energy-`M` slice of `AtMostParts n`. -/
noncomputable scoped instance instFintypeAtMostPartsCardEq (n M : ℕ) :
    Fintype {μ : AtMostParts n // μ.1.card = M} :=
  Fintype.ofEquiv _ (atMostPartsCardEquivPartition n M).symm

private def restrictedCardEquiv (P : ℕ → Prop) [DecidablePred P] (M : ℕ) :
    {μ : {μ : YoungDiagram // ∀ p ∈ μ.rowLens, P p} // μ.1.card = M} ≃
      {p : Nat.Partition M // p ∈ Nat.Partition.restricted M P} where
  toFun μ := ⟨equivPartition ⟨μ.1.1, μ.2⟩, by
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun x hx ↦ μ.1.2 x hx⟩
  invFun p := ⟨⟨(equivPartition.symm p.1).1, by
    change ∀ x ∈ (ofPartition p.1).rowLens, P x; rw [rowLens_ofPartition_eq_sort_parts]
    intro x hx; rw [Multiset.mem_sort] at hx; exact (Finset.mem_filter.mp p.2).2 x hx⟩,
    (equivPartition.symm p.1).2⟩
  left_inv μ := Subtype.ext (Subtype.ext (ofPartition_toPartition μ.2))
  right_inv _ := Subtype.ext toPartition_ofPartition

/-- Energy-`M` equivalence between `PartsLe l` and `Nat.Partition.restricted M (· ≤ l)`. -/
def partsLeCardEquivRestricted (l M : ℕ) :
    {μ : PartsLe l // μ.1.card = M} ≃
      {p : Nat.Partition M // p ∈ Nat.Partition.restricted M (· ≤ l)} where
  toFun μ := restrictedCardEquiv (· ≤ l) M
    ⟨⟨μ.1.1, rowLen_zero_le_iff_forall_mem_rowLens.mp μ.1.2⟩, μ.2⟩
  invFun p := let r := (restrictedCardEquiv (· ≤ l) M).symm p
    ⟨⟨r.1.1, rowLen_zero_le_iff_forall_mem_rowLens.mpr r.1.2⟩, r.2⟩
  left_inv μ := Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1)
    ((restrictedCardEquiv (· ≤ l) M).left_inv
      ⟨⟨μ.1.1, rowLen_zero_le_iff_forall_mem_rowLens.mp μ.1.2⟩, μ.2⟩)))
  right_inv p := (restrictedCardEquiv (· ≤ l) M).right_inv p

/-- Finiteness of the energy-`M` slice of `PartsLe l`. -/
noncomputable scoped instance instFintypePartsLeCardEq (l M : ℕ) :
    Fintype {μ : PartsLe l // μ.1.card = M} :=
  Fintype.ofEquiv _ (partsLeCardEquivRestricted l M).symm

/-- Energy-`M` equivalence between `PartsInIoc a b` and restricted partitions in `(a, b]`. -/
def partsInIocCardEquivRestricted (a b M : ℕ) :
    {μ : PartsInIoc a b // μ.1.card = M} ≃
      {p : Nat.Partition M // p ∈ Nat.Partition.restricted M (fun k ↦ a < k ∧ k ≤ b)} :=
  restrictedCardEquiv (fun k ↦ a < k ∧ k ≤ b) M

/-- Finiteness of the energy-`M` slice of `PartsInIoc a b`. -/
noncomputable scoped instance instFintypePartsInIocCardEq (a b M : ℕ) :
    Fintype {μ : PartsInIoc a b // μ.1.card = M} :=
  Fintype.ofEquiv _ (partsInIocCardEquivRestricted a b M).symm

/-- Transposition identifies energy-`M` slices of `AtMostParts n` and `PartsLe n`. -/
def atMostPartsCardEquivPartsLe (n M : ℕ) :
    {μ : AtMostParts n // μ.1.card = M} ≃ {μ : PartsLe n // μ.1.card = M} where
  toFun μ := ⟨⟨μ.1.1.transpose, by simpa [rowLen_transpose] using μ.1.2⟩,
    by simpa [card_transpose] using μ.2⟩
  invFun μ := ⟨⟨μ.1.1.transpose, by simpa [colLen_transpose] using μ.1.2⟩,
    by simpa [card_transpose] using μ.2⟩
  left_inv _ := Subtype.ext (Subtype.ext (transpose_transpose _))
  right_inv _ := Subtype.ext (Subtype.ext (transpose_transpose _))

/-- Antidiagonal fiber equivalence for additive energy slices on product types. -/
def prodAntidiagSliceEquiv {α β : Type*} (w₁ : α → ℕ) (w₂ : β → ℕ) (M : ℕ) :
    {p : α × β // w₁ p.1 + w₂ p.2 = M} ≃
      Σ ab : Finset.antidiagonal M, {a : α // w₁ a = ab.1.1} × {b : β // w₂ b = ab.1.2} where
  toFun p := ⟨⟨(w₁ p.1.1, w₂ p.1.2), Finset.mem_antidiagonal.mpr p.2⟩,
    ⟨⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩⟩⟩
  invFun q := ⟨(q.2.1.1, q.2.2.1),
    by simpa [q.2.1.2, q.2.2.2] using Finset.mem_antidiagonal.mp q.1.2⟩
  left_inv _ := rfl
  right_inv q := by rcases q with ⟨⟨⟨_, _⟩, _⟩, ⟨_, ha⟩, ⟨_, hb⟩⟩; dsimp at ha hb; subst ha hb; rfl

/-- Finiteness of energy-`M` slices of `BoundedParts n l × PartsInIoc a b`. -/
noncomputable scoped instance instFintypeProdBoundedPartsInIocCardEq (n l a b M : ℕ) :
    Fintype {p : BoundedParts n l × PartsInIoc a b // p.1.1.card + p.2.1.card = M} :=
  Fintype.ofEquiv _ (prodAntidiagSliceEquiv (fun μ : BoundedParts n l ↦ μ.1.card)
    (fun μ : PartsInIoc a b ↦ μ.1.card) M).symm

/-- Finiteness of energy-`M` slices of `AtMostParts n × PartsLe l`. -/
noncomputable scoped instance instFintypeProdAtMostPartsLeCardEq (n l M : ℕ) :
    Fintype {p : AtMostParts n × PartsLe l // p.1.1.card + p.2.1.card = M} :=
  Fintype.ofEquiv _ (prodAntidiagSliceEquiv (fun μ : AtMostParts n ↦ μ.1.card)
    (fun μ : PartsLe l ↦ μ.1.card) M).symm

/-- Finiteness of energy-`M` slices of `BoundedParts n l × PartsLe l'`. -/
noncomputable scoped instance instFintypeProdBoundedPartsLeCardEq (n l l' M : ℕ) :
    Fintype {p : BoundedParts n l × PartsLe l' // p.1.1.card + p.2.1.card = M} :=
  Fintype.ofEquiv _ (prodAntidiagSliceEquiv (fun μ : BoundedParts n l ↦ μ.1.card)
    (fun μ : PartsLe l' ↦ μ.1.card) M).symm

/-! ### 2. Rim, Rim Hooks on the Rim, Arm Length, and Strip/Stick Steps -/

/-- Subdiagram remaining after removing the rim of `μ`: cells `(i, j)` with
`(i + 1, j + 1) ∈ μ`. -/
def rim (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.filter fun c ↦ (c.1 + 1, c.2 + 1) ∈ μ
  isLowerSet := fun ⟨_, _⟩ ⟨_, _⟩ ⟨hi, hj⟩ h ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, mem_cells] at h ⊢
    exact ⟨μ.up_left_mem hi hj h.1, μ.up_left_mem (by omega) (by omega) h.2⟩

theorem rim_def (μ : YoungDiagram) :
    (rim μ).cells = μ.cells.filter fun c ↦ (c.1 + 1, c.2 + 1) ∈ μ := by rfl

@[simp, grind =] theorem mem_rim {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ rim μ ↔ (c.1 + 1, c.2 + 1) ∈ μ := by
  rw [← mem_cells, rim_def, Finset.mem_filter, mem_cells]
  exact ⟨And.right, fun h ↦ ⟨μ.up_left_mem (Nat.le_succ _) (Nat.le_succ _) h, h⟩⟩

@[simp] theorem rim_bot : rim (⊥ : YoungDiagram) = ⊥ := by ext c; simp

@[simp, grind =] theorem rowLen_rim (μ : YoungDiagram) (i : ℕ) :
    (rim μ).rowLen i = μ.rowLen (i + 1) - 1 := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_rim, mem_iff_lt_rowLen]; dsimp only; omega

/-- Every diagram contains its rim subdiagram. -/
theorem rim_le (μ : YoungDiagram) : rim μ ≤ μ := fun c hc ↦
  μ.up_left_mem (Nat.le_succ c.1) (Nat.le_succ c.2) (mem_rim.mp hc)

/-- Removing the rim hook at `(0, 0)` coincides with `rim μ`. -/
theorem rim_eq_removeRimHook_zero (μ : YoungDiagram) : rim μ = μ.removeRimHook (0, 0) := by
  by_cases h0 : (0, 0) ∈ μ
  · refine rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_rim, rowLen_removeRimHook h0, removeRimHookRowLen_def]; dsimp only
    split_ifs <;> try omega
    · rw [rowLen_eq_zero_of_colLen_le (by omega)]
    · rw [rowLen_eq_zero_of_colLen_le (by omega), rowLen_eq_zero_of_colLen_le (by omega)]
  · have hbot : μ = ⊥ := by
      ext ⟨i, j⟩; simp only [mem_cells, notMem_bot, iff_false]
      exact fun hm ↦ h0 (μ.up_left_mem i.zero_le j.zero_le hm)
    subst hbot; rw [rim_bot, removeRimHook_bot]

/-- For every nonempty diagram `μ`, `μ / rim μ` is a rim hook. -/
theorem isRimHook_rim {μ : YoungDiagram} (hμ : μ ≠ ⊥) : μ.IsRimHook (rim μ) := by
  have h0 : (0, 0) ∈ μ := by
    by_contra hn; apply hμ; ext ⟨i, j⟩; simp only [mem_cells, notMem_bot, iff_false]
    exact fun hm ↦ hn (μ.up_left_mem i.zero_le j.zero_le hm)
  rw [rim_eq_removeRimHook_zero]; exact isRimHook_removeRimHook h0

@[simp] theorem durfee_rim (μ : YoungDiagram) : (rim μ).durfee = μ.durfee - 1 := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [lt_durfee_iff, mem_rim]; dsimp only; rw [← lt_durfee_iff]; omega

/-- Shifting off the rim advances Frobenius arm entries by one index. -/
theorem frobeniusArm_rim (μ : YoungDiagram) (i : ℕ) :
    (rim μ).frobeniusArm i = μ.frobeniusArm (i + 1) := by
  rw [frobeniusArm_eq_rowLen_sub, frobeniusArm_eq_rowLen_sub, rowLen_rim]; omega

/-- Shifting off the rim advances Frobenius leg entries by one index. -/
theorem frobeniusLeg_rim (μ : YoungDiagram) (i : ℕ) :
    (rim μ).frobeniusLeg i = μ.frobeniusLeg (i + 1) := by
  have hcol : (rim μ).colLen i = μ.colLen (i + 1) - 1 := by
    refine eq_of_forall_lt_iff fun j ↦ ?_
    rw [← mem_iff_lt_colLen, mem_rim, mem_iff_lt_colLen]; dsimp only; omega
  rw [frobeniusLeg_eq_colLen_sub, frobeniusLeg_eq_colLen_sub, hcol]; omega

/-- Every rim hook `μ / ν` lies along the rim of `μ` (`rim μ ≤ ν`). -/
theorem rim_le_of_isRimHook {μ ν : YoungDiagram} (h : μ.IsRimHook ν) : rim μ ≤ ν := by
  rintro ⟨i, j⟩ hij; rw [mem_rim] at hij; by_contra hnot
  exact hnot (ν.up_left_mem (Nat.le_succ i) (Nat.le_succ j)
    (h.mem_succ_succ_of_notMem (μ.up_left_mem (Nat.le_succ i) (Nat.le_succ j) hij) hnot hij))

/-- A rim hook `μ / ν` lying along the rim of `μ` (`μ.IsRimHook ν ∧ rim μ ≤ ν`). -/
def IsRimHookOnRim (μ ν : YoungDiagram) : Prop := μ.IsRimHook ν ∧ rim μ ≤ ν

theorem isRimHookOnRim_def (μ ν : YoungDiagram) :
    IsRimHookOnRim μ ν ↔ μ.IsRimHook ν ∧ rim μ ≤ ν := Iff.rfl

@[simp, grind =] theorem isRimHookOnRim_iff {μ ν : YoungDiagram} :
    IsRimHookOnRim μ ν ↔ μ.IsRimHook ν := ⟨fun h ↦ h.1, fun h ↦ ⟨h, rim_le_of_isRimHook h⟩⟩

/-- The set of columns occupied by the skew shape `μ / ν`. -/
def rimHookCols (μ ν : YoungDiagram) : Finset ℕ :=
  (Finset.range (μ.rowLen 0)).filter fun j ↦ ν.colLen j < μ.colLen j

theorem rimHookCols_def (μ ν : YoungDiagram) :
    rimHookCols μ ν = (Finset.range (μ.rowLen 0)).filter fun j ↦ ν.colLen j < μ.colLen j := by rfl

@[simp, grind =] theorem mem_rimHookCols {μ ν : YoungDiagram} {j : ℕ} :
    j ∈ rimHookCols μ ν ↔ ν.colLen j < μ.colLen j := by
  simp only [rimHookCols_def, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hj; have : μ.colLen j = 0 := by
    rw [← Nat.le_zero, ← not_lt, ← mem_iff_lt_colLen, mem_iff_lt_rowLen]; omega
  omega

@[simp, grind =] theorem rimHookCols_removeRimHook {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    rimHookCols μ (μ.removeRimHook x) = Finset.Ico x.2 (μ.rowLen x.1) := by
  ext j; rw [mem_rimHookCols, Finset.mem_Ico]
  have hx_row := mem_iff_lt_rowLen.mp hx; have hx_col := mem_iff_lt_colLen.mp hx
  constructor
  · intro hlt; by_cases hj : j < x.2
    · exfalso; have hcol_le := μ.colLen_anti j x.2 hj.le
      have hmem : (μ.colLen j - 1, j) ∈ μ :=
        mem_iff_lt_colLen.mpr (Nat.sub_lt (by omega) Nat.one_pos)
      have hrow := mem_iff_lt_rowLen.mp hmem
      have hrem : (μ.colLen j - 1, j) ∈ μ.removeRimHook x := by
        rw [mem_iff_lt_rowLen, rowLen_removeRimHook hx, removeRimHookRowLen_def]
        rcases eq_or_lt_of_le hcol_le with _ | _
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; exact hj
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact hrow
      have := mem_iff_lt_colLen.mp hrem; omega
    · refine ⟨Nat.le_of_not_lt hj, ?_⟩; by_contra hge
      have hcol_le : μ.colLen j ≤ x.1 :=
        by_contra fun hlt' ↦ hge (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (lt_of_not_ge hlt')))
      have hmem : (μ.colLen j - 1, j) ∈ μ :=
        mem_iff_lt_colLen.mpr (Nat.sub_lt (by omega) Nat.one_pos)
      have hrow := mem_iff_lt_rowLen.mp hmem
      have hrem : (μ.colLen j - 1, j) ∈ μ.removeRimHook x := by
        rw [mem_iff_lt_rowLen, rowLen_removeRimHook hx, removeRimHookRowLen_def,
          ite_eq_left (by omega)]
        exact hrow
      have := mem_iff_lt_colLen.mp hrem; omega
  · rintro ⟨hxj, hjrow⟩; have hcol_gt := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hjrow)
    have hcol_le := μ.colLen_anti x.2 j hxj
    have hnext_row : μ.rowLen (μ.colLen j - 1 + 1) ≤ j := by
      by_contra! hlt'; have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hlt'); omega
    have hnot : (μ.colLen j - 1, j) ∉ μ.removeRimHook x := by
      rw [mem_iff_lt_rowLen, rowLen_removeRimHook hx, removeRimHookRowLen_def]; split_ifs <;> omega
    have := not_lt.mp fun h ↦ hnot (mem_iff_lt_colLen.mpr h); omega

/-- The **arm length** of a skew shape `μ / ν`: one less than the number of columns it occupies. -/
def rimHookArmLen (μ ν : YoungDiagram) : ℕ := (rimHookCols μ ν).card - 1

theorem rimHookArmLen_def (μ ν : YoungDiagram) :
    rimHookArmLen μ ν = (rimHookCols μ ν).card - 1 := by rfl

@[simp, grind =] theorem rimHookArmLen_removeRimHook {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    rimHookArmLen μ (μ.removeRimHook x) = μ.armLength x := by
  rw [rimHookArmLen_def, rimHookCols_removeRimHook hx, Nat.card_Ico, armLength_def]

/-- One step of stripping the longest rightmost rim hook of arm length `n + a` along the rim of
`μ` (removing `μ.removeRimHook (0, μ.rowLen 0 - (n + a + 1))` when `n + a < μ.rowLen 0`). -/
def stripRightmostHookStep (n a : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  if n + a < μ.rowLen 0 then μ.removeRimHook (0, μ.rowLen 0 - (n + a + 1)) else μ

theorem stripRightmostHookStep_def (n a : ℕ) (μ : YoungDiagram) :
    stripRightmostHookStep n a μ =
      if n + a < μ.rowLen 0 then μ.removeRimHook (0, μ.rowLen 0 - (n + a + 1)) else μ := by rfl

@[simp] theorem stripRightmostHookStep_of_le {n a : ℕ} {μ : YoungDiagram}
    (h : μ.rowLen 0 ≤ n + a) : stripRightmostHookStep n a μ = μ :=
  ite_eq_right (not_lt.mpr h)

theorem mem_stripTopCell {n a : ℕ} {μ : YoungDiagram} (h : n + a < μ.rowLen 0) :
    (0, μ.rowLen 0 - (n + a + 1)) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)

theorem armLength_stripTopCell {n a : ℕ} {μ : YoungDiagram} (h : n + a < μ.rowLen 0) :
    μ.armLength (0, μ.rowLen 0 - (n + a + 1)) = n + a := by rw [armLength_def]; dsimp only; omega

/-- When `n + a < μ.rowLen 0`, `stripRightmostHookStep n a μ` leaves a rim hook on the rim. -/
theorem isRimHookOnRim_stripRightmostHookStep {n a : ℕ} {μ : YoungDiagram}
    (h : n + a < μ.rowLen 0) : IsRimHookOnRim μ (stripRightmostHookStep n a μ) := by
  rw [stripRightmostHookStep_def, ite_eq_left h, isRimHookOnRim_iff]
  exact isRimHook_removeRimHook (mem_stripTopCell h)

/-- When `n + a < μ.rowLen 0`, the stripped rim hook has arm length `n + a`. -/
theorem rimHookArmLen_stripRightmostHookStep {n a : ℕ} {μ : YoungDiagram}
    (h : n + a < μ.rowLen 0) : rimHookArmLen μ (stripRightmostHookStep n a μ) = n + a := by
  rw [stripRightmostHookStep_def, ite_eq_left h, rimHookArmLen_removeRimHook (mem_stripTopCell h)]
  exact armLength_stripTopCell h

/-- Size accounting: `(stripRightmostHookStep n a μ).card + (n + a + μ.colLen c) = μ.card`
where `c = μ.rowLen 0 - (n + a + 1)`. -/
theorem card_stripRightmostHookStep_add {n a : ℕ} {μ : YoungDiagram} (h : n + a < μ.rowLen 0) :
    (stripRightmostHookStep n a μ).card + (n + a + μ.colLen (μ.rowLen 0 - (n + a + 1))) =
      μ.card := by
  have hx := mem_stripTopCell h
  have hcol : 0 < μ.colLen (μ.rowLen 0 - (n + a + 1)) := mem_iff_lt_colLen.mp hx
  have hcard := card_removeRimHook_add_hookLength hx
  rw [hookLength_def, armLength_stripTopCell h, legLength_def] at hcard; dsimp only at hcard
  rw [stripRightmostHookStep_def, ite_eq_left h]; omega

/-- **Uniqueness of the longest rightmost rim hook**: among all rim hooks `ν` on the rim of `μ`
with arm length `n + a` reaching `μ.rowLen 0 - 1`, `stripRightmostHookStep n a μ` removes the
strictly largest number of cells. -/
theorem stripRightmostHookStep_unique_longest {n a : ℕ} {μ ν : YoungDiagram}
    (h : n + a < μ.rowLen 0) (hν : IsRimHookOnRim μ ν) (harm : rimHookArmLen μ ν = n + a)
    (hright : μ.rowLen 0 - 1 ∈ rimHookCols μ ν) :
    (stripRightmostHookStep n a μ).card ≤ ν.card ∧
      ((stripRightmostHookStep n a μ).card = ν.card ↔ ν = stripRightmostHookStep n a μ) := by
  have hrim : μ.IsRimHook ν := isRimHookOnRim_iff.mp hν
  let x := (μ.cellsEquivRimHook.symm ⟨ν, hrim⟩).1
  have hx : x ∈ μ := (mem_cells _).mp (μ.cellsEquivRimHook.symm ⟨ν, hrim⟩).2
  have hν_eq : ν = μ.removeRimHook x := by
    have := congrArg Subtype.val (μ.cellsEquivRimHook.apply_symm_apply ⟨ν, hrim⟩)
    rw [cellsEquivRimHook_apply] at this; exact this.symm
  rw [hν_eq, rimHookArmLen_removeRimHook hx, armLength_def] at harm
  rw [hν_eq, rimHookCols_removeRimHook hx, Finset.mem_Ico] at hright
  have hx_row : x.2 < μ.rowLen x.1 := mem_iff_lt_rowLen.mp hx
  have hx_col : x.1 < μ.colLen x.2 := mem_iff_lt_colLen.mp hx
  have hanti := μ.rowLen_anti 0 x.1 x.1.zero_le
  have hx2_eq : x.2 = μ.rowLen 0 - (n + a + 1) := by omega
  have hcard_ν : ν.card + (n + a + (μ.colLen x.2 - x.1)) = μ.card := by
    have hc := card_removeRimHook_add_hookLength hx
    rw [hookLength_def, armLength_def, legLength_def, ← hν_eq] at hc; omega
  have hcard_s := card_stripRightmostHookStep_add h; rw [← hx2_eq] at hcard_s
  refine ⟨by omega, ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq]⟩⟩
  have hx1 : x.1 = 0 := by omega
  rw [hν_eq, stripRightmostHookStep_def, ite_eq_left h, ← hx2_eq]; congr 1; exact Prod.ext hx1 rfl

theorem rowLen_stripRightmostHookStep_zero_lt {n a : ℕ} {μ : YoungDiagram}
    (h : n + a < μ.rowLen 0) : (stripRightmostHookStep n a μ).rowLen 0 < μ.rowLen 0 := by
  have hx := mem_stripTopCell h
  have hcol : 0 < μ.colLen (μ.rowLen 0 - (n + a + 1)) := mem_iff_lt_colLen.mp hx
  rw [stripRightmostHookStep_def, ite_eq_left h, rowLen_removeRimHook hx, removeRimHookRowLen_def]
  dsimp only; have := μ.rowLen_anti 0 (0 + 1) (Nat.zero_le 1); split_ifs <;> omega

theorem colLen_zero_stripRightmostHookStep_le (n a : ℕ) (μ : YoungDiagram) :
    (stripRightmostHookStep n a μ).colLen 0 ≤ μ.colLen 0 := by
  by_cases h : n + a < μ.rowLen 0
  · rw [stripRightmostHookStep_def, ite_eq_left h]; exact colLen_le_of_le (μ.removeRimHook_le _) 0
  · rw [stripRightmostHookStep_of_le (not_lt.mp h)]

theorem colLen_stripRightmostHookStep_of_lt {n a j : ℕ} {μ : YoungDiagram}
    (h : n + a < μ.rowLen 0) (hj : j < μ.rowLen 0 - (n + a + 1)) :
    (stripRightmostHookStep n a μ).colLen j = μ.colLen j := by
  have hnot : j ∉ rimHookCols μ (stripRightmostHookStep n a μ) := by
    rw [stripRightmostHookStep_def, ite_eq_left h, rimHookCols_removeRimHook (mem_stripTopCell h),
      Finset.mem_Ico]; omega
  have hle : (stripRightmostHookStep n a μ).colLen j ≤ μ.colLen j := by
    rw [stripRightmostHookStep_def, ite_eq_left h]; exact colLen_le_of_le (μ.removeRimHook_le _) j
  rw [mem_rimHookCols] at hnot; omega

/-- Row lengths after sticking a rim hook of length `len` and leg length `l - 1` at
`(l - 1, μ.rowLen (l - 1))`. -/
def stickRimHookRowLen (l len : ℕ) (μ : YoungDiagram) (i : ℕ) : ℕ :=
  if i = 0 then μ.rowLen (l - 1) + (len + 1 - l)
  else if i < l then μ.rowLen (i - 1) + 1 else μ.rowLen i

theorem stickRimHookRowLen_def (l len : ℕ) (μ : YoungDiagram) (i : ℕ) :
    stickRimHookRowLen l len μ i = if i = 0 then μ.rowLen (l - 1) + (len + 1 - l)
      else if i < l then μ.rowLen (i - 1) + 1 else μ.rowLen i := by rfl

/-- Under valid gluing hypotheses, `stickRimHookRowLen` is weakly decreasing. -/
theorem stickRimHookRowLen_anti {l len : ℕ} {μ : YoungDiagram}
    (hl : 1 ≤ l) (hlen : l ≤ len) (hgap : μ.rowLen 0 ≤ μ.rowLen (l - 1) + (len - l)) :
    Antitone (stickRimHookRowLen l len μ) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_; rw [stickRimHookRowLen_def, stickRimHookRowLen_def]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [ite_eq_right (Nat.succ_ne_zero 0), ite_eq_left rfl, Nat.add_sub_cancel]
    by_cases hl1 : 1 < l <;> [rw [ite_eq_left hl1]; rw [ite_eq_right hl1]]
    · omega
    · have := μ.rowLen_anti 0 (0 + 1) (Nat.zero_le 1); omega
  · rw [ite_eq_right hi0, ite_eq_right (Nat.succ_ne_zero i)]
    rcases lt_trichotomy (i + 1) l with hlt | _ | _
    · rw [ite_eq_left hlt, ite_eq_left (by omega : i < l), Nat.add_sub_cancel]
      have := μ.rowLen_anti (i - 1) i (Nat.sub_le i 1); omega
    · rw [ite_eq_right (by omega : ¬ i + 1 < l), ite_eq_left (by omega : i < l)]
      have := μ.rowLen_anti (i - 1) (i + 1) (by omega); omega
    · rw [ite_eq_right (by omega : ¬ i + 1 < l), ite_eq_right (by omega : ¬ i < l)]
      exact μ.rowLen_anti i (i + 1) (Nat.le_succ i)

/-- Inverse insertion step: sticks a rim hook of length `len` and leg length `l - 1` onto `μ`
with lower-leftmost cell `(l - 1, μ.rowLen (l - 1))`. -/
def stickRimHookStep (l len : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  if h : 1 ≤ l ∧ l ≤ len ∧ μ.rowLen 0 ≤ μ.rowLen (l - 1) + (len - l) then
    ofRowLensFin (fun i : Fin (max (μ.colLen 0) l) ↦ stickRimHookRowLen l len μ i)
      (fun _ _ hij ↦ stickRimHookRowLen_anti h.1 h.2.1 h.2.2 hij)
  else μ

theorem stickRimHookStep_def (l len : ℕ) (μ : YoungDiagram) :
    stickRimHookStep l len μ =
      if h : 1 ≤ l ∧ l ≤ len ∧ μ.rowLen 0 ≤ μ.rowLen (l - 1) + (len - l) then
        ofRowLensFin (fun i : Fin (max (μ.colLen 0) l) ↦ stickRimHookRowLen l len μ i)
          (fun _ _ hij ↦ stickRimHookRowLen_anti h.1 h.2.1 h.2.2 hij)
      else μ := by rfl

@[simp] theorem rowLen_stickRimHookStep {l len : ℕ} {μ : YoungDiagram}
    (hl : 1 ≤ l) (hlen : l ≤ len) (hgap : μ.rowLen 0 ≤ μ.rowLen (l - 1) + (len - l)) (i : ℕ) :
    (stickRimHookStep l len μ).rowLen i = stickRimHookRowLen l len μ i := by
  rw [stickRimHookStep_def, dite_eq_left ⟨hl, hlen, hgap⟩]; by_cases hi : i < max (μ.colLen 0) l
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · have hi' : max (μ.colLen 0) l ≤ i := Nat.not_lt.mp hi
    have hzero : (ofRowLensFin (fun j : Fin (max (μ.colLen 0) l) ↦ stickRimHookRowLen l len μ j)
        (fun _ _ hij ↦ stickRimHookRowLen_anti hl hlen hgap hij)).rowLen i = 0 :=
      rowLen_ofRowLensFin_eq_zero_of_le _ _ hi'
    have hrow : μ.rowLen i = 0 := rowLen_eq_zero_of_colLen_le ((le_max_left _ _).trans hi')
    change (ofRowLensFin (fun j : Fin (max (μ.colLen 0) l) ↦ stickRimHookRowLen l len μ j)
      _).rowLen i = _
    rw [hzero, stickRimHookRowLen_def, ite_eq_right (by omega), ite_eq_right (by omega), hrow]

theorem le_stickRimHookStep (l len : ℕ) (μ : YoungDiagram) :
    μ ≤ stickRimHookStep l len μ := by
  by_cases h : 1 ≤ l ∧ l ≤ len ∧ μ.rowLen 0 ≤ μ.rowLen (l - 1) + (len - l)
  · refine le_of_forall_rowLen_le fun i ↦ ?_
    rw [rowLen_stickRimHookStep h.1 h.2.1 h.2.2, stickRimHookRowLen_def]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [ite_eq_left rfl]; omega
    · rw [ite_eq_right hi0]; split_ifs
      · have := μ.rowLen_anti (i - 1) i (Nat.sub_le i 1); omega
      · exact le_rfl
  · rw [stickRimHookStep_def, dite_eq_right h]

theorem colLen_zero_stickRimHookStep_le {l len : ℕ} {μ : YoungDiagram}
    (hl : 1 ≤ l) (hlen : l ≤ len) (hgap : μ.rowLen 0 ≤ μ.rowLen (l - 1) + (len - l)) :
    (stickRimHookStep l len μ).colLen 0 ≤ max (μ.colLen 0) l := by
  rw [stickRimHookStep_def, dite_eq_left ⟨hl, hlen, hgap⟩]; exact colLen_zero_ofRowLensFin_le _ _

private theorem rimHookRows_stickRimHookStep {l len : ℕ} {μ : YoungDiagram}
    (hl : 1 ≤ l) (hlen : l ≤ len) (hgap : μ.rowLen 0 ≤ μ.rowLen (l - 1) + (len - l)) :
    (stickRimHookStep l len μ).rimHookRows μ = Finset.Icc 0 (l - 1) := by
  ext i; rw [mem_rimHookRows, rowLen_stickRimHookStep hl hlen hgap, stickRimHookRowLen_def,
    Finset.mem_Icc]; rcases eq_or_ne i 0 with rfl | hi0
  · rw [ite_eq_left rfl]; omega
  · rw [ite_eq_right hi0]; split_ifs
    · have := μ.rowLen_anti (i - 1) i (Nat.sub_le i 1); omega
    · omega

/-- Under valid gluing hypotheses, `stickRimHookStep l len μ` yields a rim hook on the rim. -/
theorem isRimHookOnRim_stickRimHookStep {l len : ℕ} {μ : YoungDiagram}
    (hl : 1 ≤ l) (hlen : l ≤ len) (hgap : μ.rowLen 0 ≤ μ.rowLen (l - 1) + (len - l)) :
    IsRimHookOnRim (stickRimHookStep l len μ) μ := by
  rw [isRimHookOnRim_iff]; refine ⟨le_stickRimHookStep l len μ, ?_, ?_, ?_⟩
  · intro heq; have h0 : μ.rowLen 0 < (stickRimHookStep l len μ).rowLen 0 := by
      rw [rowLen_stickRimHookStep hl hlen hgap, stickRimHookRowLen_def, ite_eq_left rfl]; omega
    have := congrArg (fun d ↦ d.rowLen 0) heq; omega
  · have hset : {i | μ.rowLen i < (stickRimHookStep l len μ).rowLen i} = Set.Icc 0 (l - 1) := by
      ext i; rw [Set.mem_ofPred_eq, ← mem_rimHookRows, rimHookRows_stickRimHookStep hl hlen hgap,
        Finset.mem_Icc, Set.mem_Icc]
    rw [hset]; exact Set.ordConnected_Icc
  · intro i _ hi'; rw [← mem_rimHookRows, rimHookRows_stickRimHookStep hl hlen hgap,
      Finset.mem_Icc] at hi'
    rw [rowLen_stickRimHookStep hl hlen hgap (i + 1), stickRimHookRowLen_def,
      ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (by omega), Nat.add_sub_cancel]

/-- Sticking a rim hook of length `len` adds `len` cells to `μ.card`. -/
theorem card_stickRimHookStep {l len : ℕ} {μ : YoungDiagram}
    (hl : 1 ≤ l) (hlen : l ≤ len) (hgap : μ.rowLen 0 ≤ μ.rowLen (l - 1) + (len - l)) :
    (stickRimHookStep l len μ).card = μ.card + len := by
  have hrim := isRimHookOnRim_iff.mp (isRimHookOnRim_stickRimHookStep hl hlen hgap)
  have hcard := hrim.card_add_rowLen (rimHookRows_stickRimHookStep hl hlen hgap)
  rw [rowLen_stickRimHookStep hl hlen hgap 0, stickRimHookRowLen_def, ite_eq_left rfl] at hcard
  omega

theorem colLen_stickRimHookStep_rowLen {l len : ℕ} {μ : YoungDiagram}
    (hl : 1 ≤ l) (hlen : l ≤ len) (hgap : μ.rowLen 0 ≤ μ.rowLen (l - 1) + (len - l)) :
    (stickRimHookStep l len μ).colLen (μ.rowLen (l - 1)) = l := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, rowLen_stickRimHookStep hl hlen hgap,
    stickRimHookRowLen_def]; rcases eq_or_ne i 0 with rfl | hi0
  · rw [ite_eq_left rfl]; omega
  · rw [ite_eq_right hi0]; rcases lt_or_ge i l with hil | hil
    · rw [ite_eq_left hil]; have := μ.rowLen_anti (i - 1) (l - 1) (by omega); omega
    · rw [ite_eq_right (not_lt.mpr hil)]; have := μ.rowLen_anti (l - 1) i (by omega); omega

/-- Stripping after sticking a rim hook of length `n + a + l` and leg length `l - 1` recovers
`μ`. -/
theorem stripRightmostHookStep_stickRimHookStep {n a l : ℕ} {μ : YoungDiagram}
    (hl : 1 ≤ l) (hgap : μ.rowLen 0 ≤ μ.rowLen (l - 1) + (n + a)) :
    stripRightmostHookStep n a (stickRimHookStep l (n + a + l) μ) = μ := by
  have hlen : l ≤ n + a + l := Nat.le_add_left l (n + a)
  have hgap' : μ.rowLen 0 ≤ μ.rowLen (l - 1) + (n + a + l - l) := by simpa using hgap
  set ν := stickRimHookStep l (n + a + l) μ
  have hν0 : ν.rowLen 0 = μ.rowLen (l - 1) + (n + a + 1) := by
    rw [rowLen_stickRimHookStep hl hlen hgap', stickRimHookRowLen_def, ite_eq_left rfl]; omega
  have hgt : n + a < ν.rowLen 0 := by omega
  have hc : ν.rowLen 0 - (n + a + 1) = μ.rowLen (l - 1) := by omega
  have hcol : ν.colLen (ν.rowLen 0 - (n + a + 1)) = l :=
    hc ▸ colLen_stickRimHookStep_rowLen hl hlen hgap'
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [stripRightmostHookStep_def, ite_eq_left hgt, rowLen_removeRimHook (mem_stripTopCell hgt),
    removeRimHookRowLen_def]; dsimp only; rw [hcol, hc]
  rcases lt_trichotomy (i + 1) l with hi | heq | hlt
  · rw [ite_eq_right (Nat.not_lt_zero i), ite_eq_left hi,
      rowLen_stickRimHookStep hl hlen hgap' (i + 1), stickRimHookRowLen_def,
      ite_eq_right (Nat.succ_ne_zero i), ite_eq_left hi]; simp only [Nat.add_sub_cancel]
  · rw [ite_eq_right (Nat.not_lt_zero i), ite_eq_right (by omega), ite_eq_left heq,
      show i = l - 1 by omega]
  · rw [ite_eq_right (Nat.not_lt_zero i), ite_eq_right (by omega), ite_eq_right hlt.ne',
      rowLen_stickRimHookStep hl hlen hgap' i, stickRimHookRowLen_def, ite_eq_right (by omega),
      ite_eq_right (by omega)]

/-- Sticking after stripping a rightmost rim hook recovers `μ`. -/
theorem stickRimHookStep_stripRightmostHookStep {n a : ℕ} {μ : YoungDiagram}
    (h : n + a < μ.rowLen 0) :
    let c := μ.rowLen 0 - (n + a + 1); let l := μ.colLen c
    stickRimHookStep l (n + a + l) (stripRightmostHookStep n a μ) = μ := by
  intro c l; have hx := mem_stripTopCell h; have hl : 1 ≤ l := mem_iff_lt_colLen.mp hx
  have hlen : l ≤ n + a + l := Nat.le_add_left l (n + a); set μ' := stripRightmostHookStep n a μ
  have hμ'_row : ∀ i, μ'.rowLen i = μ.removeRimHookRowLen (0, c) i := fun i ↦ by
    change (stripRightmostHookStep n a μ).rowLen i = _
    rw [stripRightmostHookStep_def, ite_eq_left h, rowLen_removeRimHook hx]
  have hμ'_l : μ'.rowLen (l - 1) = c := by
    rw [hμ'_row, removeRimHookRowLen_def]; dsimp only
    rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_right (by omega),
      ite_eq_left (Nat.sub_add_cancel hl)]
  have hμ'_0 : μ'.rowLen 0 ≤ μ'.rowLen (l - 1) + (n + a + l - l) := by
    rw [hμ'_l, hμ'_row, removeRimHookRowLen_def]; dsimp only
    have := μ.rowLen_anti 0 (0 + 1) (Nat.zero_le 1); rw [show n + a + l - l = n + a by omega]
    split_ifs <;> omega
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_stickRimHookStep hl hlen hμ'_0 i, stickRimHookRowLen_def]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [ite_eq_left rfl, hμ'_l]; omega
  · rw [ite_eq_right hi0]; rcases lt_or_ge i l with hil | hil
    · rw [ite_eq_left hil, hμ'_row (i - 1), removeRimHookRowLen_def]; dsimp only
      have hpos : c < μ.rowLen i := mem_iff_lt_rowLen.mp ((mem_iff_lt_colLen (j := c)).mpr hil)
      rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_left (by omega),
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]; omega
    · rw [ite_eq_right (not_lt.mpr hil), hμ'_row i, removeRimHookRowLen_def]; dsimp only
      rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Section 2 iterative stripping loop: repeatedly strips the longest rightmost rim hook of arm
length `n + a` via `stripRightmostHookStep n a` until `ν.rowLen 0 ≤ n + a`. -/
def stripRightmostLoop (n a : ℕ) (ν : YoungDiagram) : YoungDiagram :=
  if h : n + a < ν.rowLen 0 then
    have _hlt := rowLen_stripRightmostHookStep_zero_lt h
    stripRightmostLoop n a (stripRightmostHookStep n a ν)
  else ν
termination_by ν.rowLen 0
decreasing_by exact _hlt

theorem stripRightmostLoop_of_le {n a : ℕ} {ν : YoungDiagram} (h : ν.rowLen 0 ≤ n + a) :
    stripRightmostLoop n a ν = ν := by
  rw [stripRightmostLoop, dite_eq_right (not_lt.mpr h)]

theorem stripRightmostLoop_step {n a : ℕ} {ν : YoungDiagram} (h : n + a < ν.rowLen 0) :
    stripRightmostLoop n a ν = stripRightmostLoop n a (stripRightmostHookStep n a ν) := by
  rw [stripRightmostLoop, dite_eq_left h]

theorem rowLen_zero_stripRightmostLoop_le (n a : ℕ) (ν : YoungDiagram) :
    (stripRightmostLoop n a ν).rowLen 0 ≤ n + a := by
  rw [stripRightmostLoop]; split_ifs with h
  · have _hlt := rowLen_stripRightmostHookStep_zero_lt h
    exact rowLen_zero_stripRightmostLoop_le n a (stripRightmostHookStep n a ν)
  · exact not_lt.mp h
termination_by ν.rowLen 0
decreasing_by exact _hlt

theorem colLen_zero_stripRightmostLoop_le (n a : ℕ) {ν : YoungDiagram} (hν : ν.colLen 0 ≤ n) :
    (stripRightmostLoop n a ν).colLen 0 ≤ n := by
  rw [stripRightmostLoop]; split_ifs with h
  · have _hlt := rowLen_stripRightmostHookStep_zero_lt h
    exact colLen_zero_stripRightmostLoop_le n a
      ((colLen_zero_stripRightmostHookStep_le n a ν).trans hν)
  · exact hν
termination_by ν.rowLen 0
decreasing_by exact _hlt

/-- Each step of `stripRightmostLoop` strips the unique longest rightmost rim hook of arm length
`n + a` reaching column `ν.rowLen 0 - 1`, and the loop stops once `rowLen 0 ≤ n + a`. -/
theorem stripRightmostLoop_spec (n a : ℕ) (ν : YoungDiagram) :
    (stripRightmostLoop n a ν).rowLen 0 ≤ n + a ∧
      (n + a < ν.rowLen 0 →
        let ν₁ := stripRightmostHookStep n a ν
        IsRimHookOnRim ν ν₁ ∧ rimHookArmLen ν ν₁ = n + a ∧
          ν.rowLen 0 - 1 ∈ rimHookCols ν ν₁ ∧
          (∀ γ, IsRimHookOnRim ν γ → rimHookArmLen ν γ = n + a →
            ν.rowLen 0 - 1 ∈ rimHookCols ν γ →
              ν₁.card ≤ γ.card ∧ (ν₁.card = γ.card ↔ γ = ν₁)) ∧
          stripRightmostLoop n a ν = stripRightmostLoop n a ν₁) := by
  refine ⟨rowLen_zero_stripRightmostLoop_le n a ν, fun h ↦ ?_⟩
  refine ⟨isRimHookOnRim_stripRightmostHookStep h, rimHookArmLen_stripRightmostHookStep h, ?_,
    fun γ hγ harm hright ↦ stripRightmostHookStep_unique_longest h hγ harm hright,
    stripRightmostLoop_step h⟩
  rw [stripRightmostHookStep_def, ite_eq_left h, rimHookCols_removeRimHook (mem_stripTopCell h),
    Finset.mem_Ico]
  dsimp only; omega

end Papers.arxiv_2412_19503
