module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Brindle, "Combinatorial
   interpretation of the Schlesinger–Zudilin stuffle product", arXiv:2409.16966,
   https://arxiv.org/abs/2409.16966, DOI: https://doi.org/10.1016/j.jcta.2025.106103. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_16966/README.md.
-/

public import Papers.arxiv_2409_16966.MarkedPartitionPhi
public import Papers.arxiv_2409_16966.StuffleRecursion

/-!
# Worked Examples from `arXiv:2409.16966` (Including the Example 1.10 Erratum)

This module verifies the worked combinatorial examples in Benjamin Brindle's paper,
`arXiv:2409.16966v2`, in Lean with standard axioms:

- **Example 1.2** (`example_1_2_mpType`): word type $u_2 u_0^2 u_1 u_1 u_0$ for
  `(9,9,9,5,5,2,2)`, rows `{1,3,5,7}`, cols `{1,2,5,6,7,9}` (1-indexed).
- **Example 1.7** (`example_1_7_phi`): explicit pairing $\Phi(\widehat{p}_1, \widehat{p}_2)$.
- **Example 3.2** (`example_3_2_decomp`): minimal-block decomposition $(\widehat{p})_{-1}$ and
  $(\widehat{p})_1$ for `(9,8,8,5,5,2,2,2)`, rows `{1,3,5,8}`, cols `{1,2,5,8,9}`.
- **Example 1.10** (`example_1_10_partitionStuffleMult`, `example_1_10_agreement`): proves that
  $m_{W_1, W_2; \widehat{p}} = 6 = m_{W_1, W_2; W}$ (rather than `4` as displayed in the paper)
  by exhibiting and exhausting all 6 preimage pairs on genuine admissible words.
- **Line 1033 proof-summary display** (`proof_display_line1033_counterexample`): witnesses the
  omission of $-\varepsilon$ in the second sum of the summary display of Theorem 1.9.

## Source correspondence

Corresponds to `Brindle_Rev2_Paper.tex` (`arXiv:2409.16966v2`):
- Section 1: Example 1.2 (`ex:firstmp`), Example 1.7, Example 1.10
- Section 3: Example 3.2, Theorem 1.9 proof summary display (line 1033)

## Formalization Notes

In `arXiv:2409.16966v2`:
1. Example 1.10 (`Brindle_Rev2_Paper.tex` lines 686–720) states that
   $m_{W_1, W_2; \widehat{p}} = 4 = m_{W_1, W_2; W}$ for $W_1 = u_1 u_0 u_1 u_0$,
   $W_2 = u_2 u_0^2$, $W = u_3 u_0^2 u_1 u_0$, and $\widehat{p}$ of shape `(8,8,8,8,8,3,3,3)` with
   row markings `{2,3,5,8}` and column markings `{1,3,5,6,8}`. Both quantities equal `6`.
2. In the summary display inside the proof of Theorem 1.9 (line 1033), the second sum prints
   $u_0^{n_1 - j}$ in place of $u_0^{n_1 - j - \varepsilon}$ (used in `\eqref{eq:MPproof2}` on
   line 979 and Proposition 2.3(iv) on line 792).
-/

@[expose] public section

namespace Papers.arxiv_2409_16966

open SchlesingerZudilin

/-- Helper constructing a `MarkedPartition` from explicit horizontal blocks and column markings. -/
def mkMP (bs : List HorizontalBlock) (C : Finset ℕ)
    (hch : bs.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len))
    (hC_lt : ∀ j ∈ C, j < blocksTopWidth bs)
    (hC_cor : ∀ b ∈ bs, b.len - 1 ∈ C) : MarkedPartition :=
  markedPartitionOfBlocks ⟨bs, C, hch, hC_lt, hC_cor⟩

@[simp]
lemma toHorizontalBlocks_mkMP (bs : List HorizontalBlock) (C : Finset ℕ)
    (hch : bs.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len))
    (hC_lt : ∀ j ∈ C, j < blocksTopWidth bs)
    (hC_cor : ∀ b ∈ bs, b.len - 1 ∈ C) :
    toHorizontalBlocks (mkMP bs C hch hC_lt hC_cor) = bs :=
  toHorizontalBlocks_markedPartitionOfBlocks _

@[simp]
lemma colMarks_mkMP (bs : List HorizontalBlock) (C : Finset ℕ)
    (hch : bs.IsChain (fun b₁ b₂ ↦ b₂.len < b₁.len))
    (hC_lt : ∀ j ∈ C, j < blocksTopWidth bs)
    (hC_cor : ∀ b ∈ bs, b.len - 1 ∈ C) :
    (mkMP bs C hch hC_lt hC_cor).colMarks = C := rfl

/-- Example 1.2 (`ex:firstmp`): The marked partition of shape `(9,9,9,5,5,2,2)` (size `41`),
1-indexed row markings `{1,3,5,7}`, and 1-indexed column markings `{1,2,5,6,7,9}` has word type
$u_2 u_0 u_0 u_1 u_1 u_0$. -/
theorem example_1_2_mpType :
    let p := mkMP
      [ ⟨9, 3, {0, 2}, by decide, by decide, by decide, by decide⟩,
        ⟨5, 2, {1}, by decide, by decide, by decide, by decide⟩,
        ⟨2, 2, {1}, by decide, by decide, by decide, by decide⟩ ]
      {0, 1, 4, 5, 6, 8} (by decide) (by decide) (by decide)
    p.size = 41 ∧
      mpType p =
        szLetter 2 * szLetter 0 * szLetter 0 * szLetter 1 * szLetter 1 * szLetter 0 := by
  intro p
  refine ⟨?_, ?_⟩
  · rw [size_eq_sum_blocks, toHorizontalBlocks_mkMP]
    decide
  · rw [mpType_def, mpWordBlocks_def, toHorizontalBlocks_mkMP, colMarks_mkMP]
    rw [mpWordBlocksAux_cons, mpWordBlocksAux_cons, mpWordBlocksAux_cons, mpWordBlocksAux_nil]
    rw [blocksTopWidth_cons, blocksTopWidth_cons, blocksTopWidth_nil]
    have hc1 : ({0, 1, 4, 5, 6, 8} : Finset ℕ).filter (fun j ↦ 5 ≤ j ∧ j < 9) = {5, 6, 8} := by
      decide
    have hc2 : ({0, 1, 4, 5, 6, 8} : Finset ℕ).filter (fun j ↦ 2 ≤ j ∧ j < 5) = {4} := by
      decide
    have hc3 : ({0, 1, 4, 5, 6, 8} : Finset ℕ).filter (fun j ↦ 0 ≤ j ∧ j < 2) = {0, 1} := by
      decide
    have hr1 : ({0, 2} : Finset ℕ).card = 2 := by decide
    have hr2 : ({1} : Finset ℕ).card = 1 := by decide
    dsimp only
    rw [hc1, hc2, hc3]
    have hcard : ({5, 6, 8} : Finset ℕ).card - 1 = 2 ∧ ({4} : Finset ℕ).card - 1 = 0 ∧
        ({0, 1} : Finset ℕ).card - 1 = 1 := by decide
    have hcon :
        [(⟨({0, 2} : Finset ℕ).card, by decide⟩, ({5, 6, 8} : Finset ℕ).card - 1),
         (⟨({1} : Finset ℕ).card, by decide⟩, ({4} : Finset ℕ).card - 1),
         (⟨({1} : Finset ℕ).card, by decide⟩, ({0, 1} : Finset ℕ).card - 1)] =
        ([(2, 2), (1, 0), (1, 1)] : List (ℕ+ × ℕ)) := by
      refine List.cons_eq_cons.mpr ⟨Prod.ext (PNat.eq hr1) hcard.1,
        List.cons_eq_cons.mpr ⟨Prod.ext (PNat.eq hr2) hcard.2.1,
          List.cons_eq_cons.mpr ⟨Prod.ext (PNat.eq hr2) hcard.2.2, rfl⟩⟩⟩
    rw [hcon, szWordOfBlocks_cons, szWordOfBlocks_cons, szWordOfBlocks_cons, szWordOfBlocks_nil]
    change szLetter 2 * szLetter 0 ^ 2 *
        (szLetter 1 * szLetter 0 ^ 0 * (szLetter 1 * szLetter 0 ^ 1 * 1)) =
      szLetter 2 * szLetter 0 * szLetter 0 * szLetter 1 * szLetter 1 * szLetter 0
    simp only [mul_one, pow_two, pow_one, pow_zero, mul_assoc]

/-- Example 1.7: $\Phi(\widehat{p}_1, \widehat{p}_2)$ for
$\widehat{p}_1 = ((8,8,8,5,5,2,2,2), \{1,3,5,8\}, \{1,2,5,8\})$ and
$\widehat{p}_2 = ((9,5,5,5,3,3,3,2,2), \{1,2,4,7,9\}, \{2,3,5,7,9\})$ equals
$((9,8,8,8,5,5,5,5,5,3,3,3,2,2,2,2,2), \{1,2,4,6,7,9,12,15,17\}, \{1,2,3,5,7,8,9\})$
(in 1-indexed notation). -/
theorem example_1_7_phi :
    let p₁ := mkMP
      [ ⟨8, 3, {0, 2}, by decide, by decide, by decide, by decide⟩,
        ⟨5, 2, {1}, by decide, by decide, by decide, by decide⟩,
        ⟨2, 3, {2}, by decide, by decide, by decide, by decide⟩ ]
      {0, 1, 4, 7} (by decide) (by decide) (by decide)
    let p₂ := mkMP
      [ ⟨9, 1, {0}, by decide, by decide, by decide, by decide⟩,
        ⟨5, 3, {0, 2}, by decide, by decide, by decide, by decide⟩,
        ⟨3, 3, {2}, by decide, by decide, by decide, by decide⟩,
        ⟨2, 2, {1}, by decide, by decide, by decide, by decide⟩ ]
      {1, 2, 4, 6, 8} (by decide) (by decide) (by decide)
    let p := mkMP
      [ ⟨9, 1, {0}, by decide, by decide, by decide, by decide⟩,
        ⟨8, 3, {0, 2}, by decide, by decide, by decide, by decide⟩,
        ⟨5, 5, {1, 2, 4}, by decide, by decide, by decide, by decide⟩,
        ⟨3, 3, {2}, by decide, by decide, by decide, by decide⟩,
        ⟨2, 5, {2, 4}, by decide, by decide, by decide, by decide⟩ ]
      {0, 1, 2, 4, 6, 7, 8} (by decide) (by decide) (by decide)
    phi p₁ p₂ = p := by
  intro p₁ p₂ p
  apply markedPartitionBlocksEquiv.injective
  refine MarkedPartitionBlockData.ext ?_ ?_
  · change toHorizontalBlocks (phi p₁ p₂) = toHorizontalBlocks p
    rw [toHorizontalBlocks_phi, toHorizontalBlocks_mkMP, toHorizontalBlocks_mkMP,
      toHorizontalBlocks_mkMP]
    rw [mergeHorizontalBlocks_cons_cons, ite_eq_right (by decide : ¬ 9 < 8),
      ite_eq_left (by decide : 8 < 9)]
    rw [mergeHorizontalBlocks_cons_cons, ite_eq_left (by decide : 5 < 8)]
    rw [mergeHorizontalBlocks_cons_cons, ite_eq_right (by decide : ¬ 5 < 5),
      ite_eq_right (by decide : ¬ 5 < 5)]
    rw [mergeHorizontalBlocks_cons_cons, ite_eq_right (by decide : ¬ 3 < 2),
      ite_eq_left (by decide : 2 < 3)]
    rw [mergeHorizontalBlocks_cons_cons, ite_eq_right (by decide : ¬ 2 < 2),
      ite_eq_right (by decide : ¬ 2 < 2), mergeHorizontalBlocks_nil_left]
    refine congrArg (_ :: ·) (congrArg (_ :: ·) (congrArg₂ (· :: ·)
      (HorizontalBlock.ext rfl rfl (by decide)) (congrArg (_ :: ·) (congrArg (· :: [])
        (HorizontalBlock.ext rfl rfl (by decide))))))
  · change (phi p₁ p₂).colMarks = p.colMarks
    rw [colMarks_phi, colMarks_mkMP, colMarks_mkMP, colMarks_mkMP]
    decide

/-- Example 3.2: For $\widehat{p} = ((9,8,8,5,5,2,2,2), \{1,3,5,8\}, \{1,2,5,8,9\})$ (1-indexed),
$\mathrm{sm}(\widehat{p}) = 2$, $\mathcal{C}(\widehat{p}) = \{1,2\}$ (`{0,1}` 0-indexed),
$(\widehat{p})_{-1} = ((9,8,8,5,5), \{1,3,5\}, \{5,8,9\})$, and
$(\widehat{p})_1 = ((2,2,2), \{3\}, \{1,2\})$. -/
theorem example_3_2_decomp :
    let p := mkMP
      [ ⟨9, 1, {0}, by decide, by decide, by decide, by decide⟩,
        ⟨8, 2, {1}, by decide, by decide, by decide, by decide⟩,
        ⟨5, 2, {0, 1}, by decide, by decide, by decide, by decide⟩,
        ⟨2, 3, {2}, by decide, by decide, by decide, by decide⟩ ]
      {0, 1, 4, 7, 8} (by decide) (by decide) (by decide)
    let p_init := mkMP
      [ ⟨9, 1, {0}, by decide, by decide, by decide, by decide⟩,
        ⟨8, 2, {1}, by decide, by decide, by decide, by decide⟩,
        ⟨5, 2, {0, 1}, by decide, by decide, by decide, by decide⟩ ]
      {4, 7, 8} (by decide) (by decide) (by decide)
    let p_last := mkMP
      [ ⟨2, 3, {2}, by decide, by decide, by decide, by decide⟩ ]
      {0, 1} (by decide) (by decide) (by decide)
    smPart p = 2 ∧ minColMarks p = {0, 1} ∧ dropMinBlock p = p_init ∧ minBlock p = p_last := by
  intro p p_init p_last
  have hsm : smPart p = 2 := by
    rw [smPart_def, toHorizontalBlocks_mkMP]
    rfl
  have hmc : minColMarks p = {0, 1} := by
    rw [minColMarks_def, hsm, colMarks_mkMP]
    decide
  refine ⟨hsm, hmc, ?_, ?_⟩
  · apply markedPartitionBlocksEquiv.injective
    refine MarkedPartitionBlockData.ext ?_ ?_
    · change toHorizontalBlocks (dropMinBlock p) = toHorizontalBlocks p_init
      rw [toHorizontalBlocks_dropMinBlock, toHorizontalBlocks_mkMP, toHorizontalBlocks_mkMP]
      rfl
    · change (dropMinBlock p).colMarks = p_init.colMarks
      rw [colMarks_dropMinBlock, hsm, colMarks_mkMP, colMarks_mkMP]
      decide
  · apply markedPartitionBlocksEquiv.injective
    refine MarkedPartitionBlockData.ext ?_ ?_
    · change toHorizontalBlocks (minBlock p) = toHorizontalBlocks p_last
      rw [toHorizontalBlocks_minBlock, toHorizontalBlocks_mkMP, toHorizontalBlocks_mkMP]
      rfl
    · change (minBlock p).colMarks = p_last.colMarks
      rw [colMarks_minBlock, hmc, colMarks_mkMP]

/-- Example 1.10 (erratum counterexample): For $W_1 = u_1 u_0 u_1 u_0$, $W_2 = u_2 u_0^2$, and
$\widehat{p} = ((8,8,8,8,8,3,3,3), \{2,3,5,8\}, \{1,3,5,6,8\})$ (1-indexed), the preimage card
$m_{W_1, W_2; \widehat{p}}$ equals `6` (not `4` as displayed in the paper, because two more
pairs with column `3` marked in $\widehat{p}_2$ also satisfy $\Phi(\widehat{p}_1, \widehat{p}_2) =
\widehat{p}$). -/
theorem example_1_10_partitionStuffleMult :
    let w₁ := szLetter 1 * szLetter 0 * szLetter 1 * szLetter 0
    let w₂ := szLetter 2 * szLetter 0 ^ 2
    let p := mkMP
      [ ⟨8, 5, {1, 2, 4}, by decide, by decide, by decide, by decide⟩,
        ⟨3, 3, {2}, by decide, by decide, by decide, by decide⟩ ]
      {0, 2, 4, 5, 7} (by decide) (by decide) (by decide)
    partitionStuffleMult w₁ w₂ p = 6 := by
  intro w₁ w₂ p
  let b1_8 : HorizontalBlock := ⟨8, 2, {1}, by decide, by decide, by decide, by decide⟩
  let b1_3 : HorizontalBlock := ⟨3, 3, {2}, by decide, by decide, by decide, by decide⟩
  let b2_8 : HorizontalBlock := ⟨8, 3, {0, 2}, by decide, by decide, by decide, by decide⟩
  let mkP1 (C₁ : Finset ℕ) (hlt : ∀ j ∈ C₁, j < 8)
      (hcor : 7 ∈ C₁ ∧ 2 ∈ C₁) : MarkedPartition :=
    markedPartitionOfBlocks
      { blocks := [b1_8, b1_3]
        colMarks := C₁
        chain_len := by decide
        colMarks_lt := hlt
        colMarks_corner := fun b hb ↦ by
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hcor.1
          · rw [List.mem_singleton] at hb'; subst hb'; exact hcor.2 }
  let mkP2 (C₂ : Finset ℕ) (hlt : ∀ j ∈ C₂, j < 8) (hcor : 7 ∈ C₂) : MarkedPartition :=
    markedPartitionOfBlocks
      { blocks := [b2_8]
        colMarks := C₂
        chain_len := List.isChain_singleton _
        colMarks_lt := hlt
        colMarks_corner := fun b hb ↦ by
          rw [List.mem_singleton] at hb; subst hb; exact hcor }
  let p0_1 := mkP1 {0, 2, 4, 7} (by decide) (by decide)
  let p0_2 := mkP2 {0, 5, 7} (by decide) (by decide)
  let p1_1 := mkP1 {0, 2, 5, 7} (by decide) (by decide)
  let p1_2 := mkP2 {0, 4, 7} (by decide) (by decide)
  let p2_2 := mkP2 {4, 5, 7} (by decide) (by decide)
  let p4_2 := mkP2 {2, 5, 7} (by decide) (by decide)
  let p5_2 := mkP2 {2, 4, 7} (by decide) (by decide)
  let isWitnessPair (q : MarkedPartition × MarkedPartition) : Prop :=
    (q.1 = p0_1 ∧ q.2 = p0_2) ∨ (q.1 = p1_1 ∧ q.2 = p1_2) ∨
    (q.1 = p0_1 ∧ q.2 = p2_2) ∨ (q.1 = p1_1 ∧ q.2 = p2_2) ∨
    (q.1 = p0_1 ∧ q.2 = p4_2) ∨ (q.1 = p1_1 ∧ q.2 = p5_2)
  have hw₁_eq : w₁ = szWordOfBlocks [(1, 1), (1, 1)] := by
    rw [szWordOfBlocks_cons, szWordOfBlocks_cons, szWordOfBlocks_nil]
    change w₁ = szLetter 1 * szLetter 0 ^ 1 * (szLetter 1 * szLetter 0 ^ 1 * 1)
    simp only [pow_one, mul_one, w₁, mul_assoc]
  have hw₂_eq : w₂ = szWordOfBlocks [(2, 2)] := by
    rw [szWordOfBlocks_cons, szWordOfBlocks_nil]
    change w₂ = szLetter 2 * szLetter 0 ^ 2 * 1
    simp only [mul_one, w₂]
  have hmem_pre : ∀ q : MarkedPartition × MarkedPartition,
      q ∈ (finite_partitionStufflePreimage w₁ w₂ p).toFinset ↔ isWitnessPair q := by
    rintro ⟨p₁, p₂⟩
    simp only [Set.Finite.mem_toFinset, mem_partitionStufflePreimage, isWitnessPair]
    refine ⟨?_, ?_⟩
    · rintro ⟨hw₁, hw₂, hphi⟩
      have hwb₁ : mpWordBlocks p₁ = [(1, 1), (1, 1)] := by
        apply szBlockEquiv.injective
        apply Subtype.ext
        rw [szBlockEquiv_mpWordBlocks, hw₁, szBlockEquiv_apply, hw₁_eq]
      have hwb₂ : mpWordBlocks p₂ = [(2, 2)] := by
        apply szBlockEquiv.injective
        apply Subtype.ext
        rw [szBlockEquiv_mpWordBlocks, hw₂, szBlockEquiv_apply, hw₂_eq]
      have hd₁ : (toHorizontalBlocks p₁).length = 2 := by
        rw [← length_mpWordBlocksAux p₁.colMarks, ← mpWordBlocks_def, hwb₁]; rfl
      have hd₂ : (toHorizontalBlocks p₂).length = 1 := by
        rw [← length_mpWordBlocksAux p₂.colMarks, ← mpWordBlocks_def, hwb₂]; rfl
      obtain ⟨x₁, y₁, hx₁y₁⟩ : ∃ x₁ y₁, toHorizontalBlocks p₁ = [x₁, y₁] := by
        rcases htb₁ : toHorizontalBlocks p₁ with _ | ⟨x₁, _ | ⟨y₁, _ | _⟩⟩
        · simp [htb₁] at hd₁
        · simp [htb₁] at hd₁
        · exact ⟨x₁, y₁, rfl⟩
        · simp [htb₁] at hd₁
      obtain ⟨x₂, hx₂⟩ : ∃ x₂, toHorizontalBlocks p₂ = [x₂] := by
        rcases htb₂ : toHorizontalBlocks p₂ with _ | ⟨x₂, _ | _⟩
        · simp [htb₂] at hd₂
        · exact ⟨x₂, rfl⟩
        · simp [htb₂] at hd₂
      have hblks_p : toHorizontalBlocks p =
          [⟨8, 5, {1, 2, 4}, by decide, by decide, by decide, by decide⟩, b1_3] :=
        toHorizontalBlocks_mkMP _ _ _ _ _
      have hmerge : mergeHorizontalBlocks [x₁, y₁] [x₂] =
          [⟨8, 5, {1, 2, 4}, by decide, by decide, by decide, by decide⟩, b1_3] := by
        rw [← hx₁y₁, ← hx₂, ← toHorizontalBlocks_phi, hphi, hblks_p]
      have hcard_x₁ : x₁.rowMarks.card = 1 := by
        have := congrArg (·[0]?.map (fun kz : ℕ+ × ℕ ↦ kz.1.val)) hwb₁
        simp only [mpWordBlocks_def, hx₁y₁, mpWordBlocksAux_cons, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq] at this
        exact this
      have hcard_y₁ : y₁.rowMarks.card = 1 := by
        have := congrArg (·[1]?.map (fun kz : ℕ+ × ℕ ↦ kz.1.val)) hwb₁
        simp only [mpWordBlocks_def, hx₁y₁, mpWordBlocksAux_cons, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at this
        exact this
      have hcard_x₂ : x₂.rowMarks.card = 2 := by
        have := congrArg (·[0]?.map (fun kz : ℕ+ × ℕ ↦ kz.1.val)) hwb₂
        simp only [mpWordBlocks_def, hx₂, mpWordBlocksAux_cons, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq] at this
        exact this
      have hlen_x₁ : x₁.len = 8 ∧ x₂.len = 8 ∧ y₁.len = 3 ∧
          x₁.height + x₂.height = 5 ∧ y₁.height = 3 := by
        rw [mergeHorizontalBlocks_cons_cons] at hmerge
        by_cases h1 : x₂.len < x₁.len
        · rw [ite_eq_left h1] at hmerge
          have hlen_m := congrArg List.length hmerge
          simp only [List.length_cons, List.length_nil] at hlen_m
          have hm1 : (mergeHorizontalBlocks [y₁] [x₂]).length = 1 := by omega
          rw [mergeHorizontalBlocks_cons_cons] at hm1
          by_cases h3 : x₂.len < y₁.len
          · rw [ite_eq_left h3, List.length_cons, mergeHorizontalBlocks_nil_left,
              List.length_singleton] at hm1
            omega
          · by_cases h4 : y₁.len < x₂.len
            · rw [ite_eq_right h3, ite_eq_left h4, List.length_cons,
                mergeHorizontalBlocks_nil_right, List.length_singleton] at hm1
              omega
            · rw [ite_eq_right h3, ite_eq_right h4] at hm1
              injection hmerge with hhead _
              have hc : x₁.rowMarks.card = 3 := by
                rw [congrArg HorizontalBlock.rowMarks hhead]; decide
              omega
        · by_cases h2 : x₁.len < x₂.len
          · rw [ite_eq_right h1, ite_eq_left h2] at hmerge
            have hlen_m := congrArg List.length hmerge
            simp only [mergeHorizontalBlocks_nil_right, List.length_cons, List.length_nil] at hlen_m
            omega
          · rw [ite_eq_right h1, ite_eq_right h2] at hmerge
            injection hmerge with hhead htail
            have hyx : y₁.len = 3 ∧ y₁.height = 3 := by
              rw [mergeHorizontalBlocks_nil_right] at htail
              injection htail with hy
              exact ⟨congrArg HorizontalBlock.len hy, congrArg HorizontalBlock.height hy⟩
            have hx₁_len' : x₁.len = 8 := congrArg HorizontalBlock.len hhead
            have hx₂_len' : x₂.len = 8 := by omega
            exact ⟨hx₁_len', hx₂_len', hyx.1, congrArg HorizontalBlock.height hhead, hyx.2⟩
      rcases hlen_x₁ with ⟨hx₁_len, hx₂_len, hy₁_len, hhsum, hy₁_ht⟩
      have hhead_rm : x₁.rowMarks ∪ shiftFinset x₁.height x₂.rowMarks = {1, 2, 4} := by
        rw [mergeHorizontalBlocks_cons_cons, ite_eq_right (by omega : ¬ x₂.len < x₁.len),
          ite_eq_right (by omega : ¬ x₁.len < x₂.len)] at hmerge
        injection hmerge with hhead _
        exact congrArg HorizontalBlock.rowMarks hhead
      have hx₁_bot : x₁.height - 1 ∈ x₁.rowMarks := x₁.bottom_mem
      have hx₁_rm : x₁.rowMarks = {x₁.height - 1} := by
        have hs := Finset.card_eq_one.mp hcard_x₁
        rcases hs with ⟨a, ha⟩
        rw [ha] at hx₁_bot
        rw [Finset.mem_singleton] at hx₁_bot
        rw [ha, hx₁_bot]
      have hx₂_bot : x₂.height - 1 ∈ x₂.rowMarks := x₂.bottom_mem
      have hx₂_sub : shiftFinset x₁.height x₂.rowMarks ⊆ {1, 2, 4} :=
        Finset.subset_union_right.trans (le_of_eq hhead_rm)
      have hx₂_bot_in : x₁.height + (x₂.height - 1) ∈ ({1, 2, 4} : Finset ℕ) :=
        hx₂_sub (mem_shiftFinset.mpr ⟨x₂.height - 1, hx₂_bot, rfl⟩)
      have h4_eq : x₁.height + (x₂.height - 1) = 4 := by
        have hlt_5 : ∀ a ∈ ({1, 2, 4} : Finset ℕ), a ≤ 4 := by decide
        have := hlt_5 _ hx₂_bot_in
        have := x₁.height_pos
        have := x₂.height_pos
        omega
      have hx₁_h_mem : x₁.height - 1 ∈ ({1, 2, 4} : Finset ℕ) := by
        rw [← hhead_rm]
        exact Finset.mem_union_left _ hx₁_bot
      have hx₁_ht_val : x₁.height = 2 ∨ x₁.height = 3 ∨ x₁.height = 5 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_h_mem
        omega
      have hx₁_ht : x₁.height = 2 := by
        rcases hx₁_ht_val with h2 | h3 | h5
        · exact h2
        · exfalso
          have hx₂_ht : x₂.height = 2 := by omega
          have hsub1 : ({x₁.height - 1} : Finset ℕ) ∪ shiftFinset x₁.height x₂.rowMarks =
              {1, 2, 4} := hx₁_rm ▸ hhead_rm
          have h1_in :
              (1 : ℕ) ∈ ({x₁.height - 1} : Finset ℕ) ∪ shiftFinset x₁.height x₂.rowMarks := by
            rw [hsub1]; decide
          simp only [Finset.mem_union, Finset.mem_singleton, mem_shiftFinset, h3] at h1_in
          omega
        · exfalso
          have := x₂.height_pos
          omega
      have hx₂_ht : x₂.height = 3 := by omega
      have hx₁_eq : x₁ = b1_8 := HorizontalBlock.ext hx₁_len hx₁_ht (by simpa [hx₁_ht] using hx₁_rm)
      have hy₁_rm : y₁.rowMarks = {2} := by
        rw [mergeHorizontalBlocks_cons_cons, ite_eq_right (by omega : ¬ x₂.len < x₁.len),
          ite_eq_right (by omega : ¬ x₁.len < x₂.len)] at hmerge
        injection hmerge with _ htail
        rw [mergeHorizontalBlocks_nil_right] at htail
        injection htail with hy
        exact congrArg HorizontalBlock.rowMarks hy
      have hy₁_eq : y₁ = b1_3 := HorizontalBlock.ext hy₁_len hy₁_ht hy₁_rm
      have hx₂_rm : x₂.rowMarks = {0, 2} := by
        have hrm' : {1} ∪ shiftFinset 2 x₂.rowMarks = ({1, 2, 4} : Finset ℕ) := by
          simpa [hx₁_rm, hx₁_ht] using hhead_rm
        have hc2 : (2 : ℕ) ∈ shiftFinset 2 x₂.rowMarks := by
          have : (2 : ℕ) ∈ ({1} : Finset ℕ) ∪ shiftFinset 2 x₂.rowMarks := by
            rw [hrm']; decide
          simpa using this
        have hc4 : (4 : ℕ) ∈ shiftFinset 2 x₂.rowMarks := by
          have : (4 : ℕ) ∈ ({1} : Finset ℕ) ∪ shiftFinset 2 x₂.rowMarks := by
            rw [hrm']; decide
          simpa using this
        have h0_in : (0 : ℕ) ∈ x₂.rowMarks := by
          obtain ⟨z, hz, hz2⟩ := mem_shiftFinset.mp hc2
          have : z = 0 := by omega
          rwa [← this]
        have h2_in : (2 : ℕ) ∈ x₂.rowMarks := by
          obtain ⟨z, hz, hz4⟩ := mem_shiftFinset.mp hc4
          have : z = 2 := by omega
          rwa [← this]
        have hsub : {0, 2} ⊆ x₂.rowMarks := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_x₂]; decide)).symm
      have hx₂_eq : x₂ = b2_8 := HorizontalBlock.ext hx₂_len hx₂_ht hx₂_rm
      have hC_union : p₁.colMarks ∪ p₂.colMarks = {0, 2, 4, 5, 7} := by
        have := congrArg MarkedPartition.colMarks hphi
        simpa [colMarks_phi, p] using this
      have hC₁_sub : p₁.colMarks ⊆ {0, 2, 4, 5, 7} :=
        Finset.subset_union_left.trans (le_of_eq hC_union)
      have hC₂_sub : p₂.colMarks ⊆ {0, 2, 4, 5, 7} :=
        Finset.subset_union_right.trans (le_of_eq hC_union)
      have hcor_7 : 7 ∈ p₁.colMarks := by
        have h := (markedPartitionBlocksEquiv p₁).colMarks_corner x₁
          (by change x₁ ∈ toHorizontalBlocks p₁; rw [hx₁y₁]; exact List.mem_cons_self)
        change x₁.len - 1 ∈ p₁.colMarks at h
        rwa [hx₁_len] at h
      have hcor_2 : 2 ∈ p₁.colMarks := by
        have h := (markedPartitionBlocksEquiv p₁).colMarks_corner y₁
          (by change y₁ ∈ toHorizontalBlocks p₁
              rw [hx₁y₁]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        change y₁.len - 1 ∈ p₁.colMarks at h
        rwa [hy₁_len] at h
      have hC₁_card_lo : (p₁.colMarks.filter fun j ↦ 3 ≤ j ∧ j < 8).card = 2 := by
        have hget := congrArg (·[0]?.map Prod.snd) hwb₁
        simp only [mpWordBlocks_def, hx₁y₁, hx₁_eq, hy₁_eq, mpWordBlocksAux_cons,
          blocksTopWidth_cons, b1_3, b1_8, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hget
        have hget' : (p₁.colMarks.filter fun j ↦ 3 ≤ j ∧ j < 8).card - 1 = 1 := hget
        have hpos1 : 0 < (p₁.colMarks.filter fun j ↦ 3 ≤ j ∧ j < 8).card :=
          Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨hcor_7, by decide⟩⟩
        omega
      have hC₁_card_hi : (p₁.colMarks.filter fun j ↦ j < 3).card = 2 := by
        have hget := congrArg (·[1]?.map Prod.snd) hwb₁
        simp only [mpWordBlocks_def, hx₁y₁, hx₁_eq, hy₁_eq, mpWordBlocksAux_cons,
          blocksTopWidth_nil, Nat.zero_le, true_and, b1_3, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hget
        have hget' : (p₁.colMarks.filter fun j ↦ j < 3).card - 1 = 1 := hget
        have hpos2 : 0 < (p₁.colMarks.filter fun j ↦ j < 3).card :=
          Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨hcor_2, by decide⟩⟩
        omega
      have hC₁_eq_cases : p₁.colMarks = {0, 2, 4, 7} ∨ p₁.colMarks = {0, 2, 5, 7} := by
        have hlt_all : ∀ j ∈ p₁.colMarks, j < 8 := fun j hj ↦ by
          have h := (markedPartitionBlocksEquiv p₁).colMarks_lt j hj
          change j < blocksTopWidth (toHorizontalBlocks p₁) at h
          rwa [hx₁y₁, blocksTopWidth_cons, hx₁_len] at h
        have hsub_lt3 : p₁.colMarks.filter (· < 3) ⊆ {0, 2} := fun j hj ↦ by
          have hj1 := hC₁_sub (Finset.mem_filter.mp hj).1
          have hj2 := (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj1 ⊢
          omega
        have hflt1 : p₁.colMarks.filter (· < 3) = {0, 2} :=
          Finset.eq_of_subset_of_card_le hsub_lt3 (by rw [hC₁_card_hi]; decide)
        have hhi_sub : p₁.colMarks.filter (fun j ↦ 3 ≤ j ∧ j < 8) ⊆ {4, 5, 7} := fun j hj ↦ by
          have hj1 := hC₁_sub (Finset.mem_filter.mp hj).1
          have hj2 := (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj1 ⊢
          omega
        have hhi_mem : ∃ a ∈ ({4, 5} : Finset ℕ),
            p₁.colMarks.filter (fun j ↦ 3 ≤ j ∧ j < 8) = {a, 7} := by
          have h7_in : 7 ∈ p₁.colMarks.filter (fun j ↦ 3 ≤ j ∧ j < 8) :=
            Finset.mem_filter.mpr ⟨hcor_7, by decide⟩
          have hsub' : (p₁.colMarks.filter (fun j ↦ 3 ≤ j ∧ j < 8)).erase 7 ⊆ {4, 5} := by
            intro j hj
            have hj' := Finset.mem_erase.mp hj
            have hmem := hhi_sub hj'.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
            omega
          have hcard' : ((p₁.colMarks.filter (fun j ↦ 3 ≤ j ∧ j < 8)).erase 7).card = 1 := by
            rw [Finset.card_erase_of_mem h7_in, hC₁_card_lo]
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard'
          have ha_in : a ∈ ({4, 5} : Finset ℕ) :=
            hsub' (by rw [ha]; exact Finset.mem_singleton_self a)
          refine ⟨a, ha_in, ?_⟩
          rw [← Finset.insert_erase h7_in, ha, Finset.pair_comm]
        have hp1_split : p₁.colMarks =
            p₁.colMarks.filter (· < 3) ∪ p₁.colMarks.filter (fun j ↦ 3 ≤ j ∧ j < 8) := by
          ext j
          simp only [Finset.mem_union, Finset.mem_filter]
          refine ⟨fun hj ↦ ?_, fun h ↦ by rcases h with h | h <;> exact h.1⟩
          by_cases hj3 : j < 3
          · exact Or.inl ⟨hj, hj3⟩
          · exact Or.inr ⟨hj, by omega, hlt_all j hj⟩
        rcases hhi_mem with ⟨a, ha_in, hhi_eq⟩
        rw [hp1_split, hflt1, hhi_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with rfl | rfl
        · left; decide
        · right; decide
      have hcor2_7 : 7 ∈ p₂.colMarks := by
        have h := (markedPartitionBlocksEquiv p₂).colMarks_corner x₂
          (by change x₂ ∈ toHorizontalBlocks p₂; rw [hx₂]; exact List.mem_cons_self)
        change x₂.len - 1 ∈ p₂.colMarks at h
        rwa [hx₂_len] at h
      have hC₂_card : p₂.colMarks.card = 3 := by
        have hget := congrArg (·[0]?.map Prod.snd) hwb₂
        simp only [mpWordBlocks_def, hx₂, mpWordBlocksAux_cons, blocksTopWidth_nil, Nat.zero_le,
          true_and, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hget
        have hfilt_eq : p₂.colMarks.filter (· < x₂.len) = p₂.colMarks :=
          Finset.filter_true_of_mem fun j hj ↦ by
            have h := (markedPartitionBlocksEquiv p₂).colMarks_lt j hj
            change j < blocksTopWidth (toHorizontalBlocks p₂) at h
            rw [hx₂, blocksTopWidth_cons] at h
            exact h
        rw [hfilt_eq] at hget
        have hget' : p₂.colMarks.card - 1 = 2 := hget
        have hpos2 : 0 < p₂.colMarks.card := Finset.card_pos.mpr ⟨7, hcor2_7⟩
        omega
      have hp₁_mk : ∀ C₁ hlt hcor, p₁.colMarks = C₁ → p₁ = mkP1 C₁ hlt hcor := by
        intro C₁ hlt hcor hC₁_eq
        apply markedPartitionBlocksEquiv.injective
        refine MarkedPartitionBlockData.ext ?_ hC₁_eq
        change toHorizontalBlocks p₁ = toHorizontalBlocks (mkP1 C₁ hlt hcor)
        rw [toHorizontalBlocks_markedPartitionOfBlocks, hx₁y₁, hx₁_eq, hy₁_eq]
      have hp₂_mk : ∀ C₂ hlt hcor, p₂.colMarks = C₂ → p₂ = mkP2 C₂ hlt hcor := by
        intro C₂ hlt hcor hC₂_eq
        apply markedPartitionBlocksEquiv.injective
        refine MarkedPartitionBlockData.ext ?_ hC₂_eq
        change toHorizontalBlocks p₂ = toHorizontalBlocks (mkP2 C₂ hlt hcor)
        rw [toHorizontalBlocks_markedPartitionOfBlocks, hx₂, hx₂_eq]
      rcases hC₁_eq_cases with hC1_4 | hC1_5
      · have h5_in : 5 ∈ p₂.colMarks := by
          have : 5 ∈ p₁.colMarks ∪ p₂.colMarks := by rw [hC_union]; decide
          rw [hC1_4] at this
          simpa using this
        have hC₂_sub' : (p₂.colMarks.erase 5).erase 7 ⊆ {0, 2, 4} := by
          intro j hj
          have hj1 := Finset.mem_erase.mp hj
          have hj2 := Finset.mem_erase.mp hj1.2
          have hj_u := hC₂_sub hj2.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj_u ⊢
          omega
        have hcard'' : ((p₂.colMarks.erase 5).erase 7).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, hcor2_7⟩),
            Finset.card_erase_of_mem h5_in, hC₂_card]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard''
        have ha_in : a ∈ ({0, 2, 4} : Finset ℕ) :=
          hC₂_sub' (by rw [ha]; exact Finset.mem_singleton_self a)
        have hC₂_eq : p₂.colMarks = {a, 5, 7} := by
          rw [← Finset.insert_erase h5_in,
            ← Finset.insert_erase (Finset.mem_erase.mpr ⟨by decide, hcor2_7⟩), ha]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with rfl | rfl | rfl
        · left
          exact ⟨hp₁_mk {0, 2, 4, 7} (by decide) (by decide) hC1_4,
            hp₂_mk {0, 5, 7} (by decide) (by decide) hC₂_eq⟩
        · right; right; right; right; left
          exact ⟨hp₁_mk {0, 2, 4, 7} (by decide) (by decide) hC1_4,
            hp₂_mk {2, 5, 7} (by decide) (by decide) hC₂_eq⟩
        · right; right; left
          exact ⟨hp₁_mk {0, 2, 4, 7} (by decide) (by decide) hC1_4,
            hp₂_mk {4, 5, 7} (by decide) (by decide) hC₂_eq⟩
      · have h4_in : 4 ∈ p₂.colMarks := by
          have : 4 ∈ p₁.colMarks ∪ p₂.colMarks := by rw [hC_union]; decide
          rw [hC1_5] at this
          simpa using this
        have hC₂_sub' : (p₂.colMarks.erase 4).erase 7 ⊆ {0, 2, 5} := by
          intro j hj
          have hj1 := Finset.mem_erase.mp hj
          have hj2 := Finset.mem_erase.mp hj1.2
          have hj_u := hC₂_sub hj2.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj_u ⊢
          omega
        have hcard'' : ((p₂.colMarks.erase 4).erase 7).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, hcor2_7⟩),
            Finset.card_erase_of_mem h4_in, hC₂_card]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard''
        have ha_in : a ∈ ({0, 2, 5} : Finset ℕ) :=
          hC₂_sub' (by rw [ha]; exact Finset.mem_singleton_self a)
        have hC₂_eq : p₂.colMarks = {a, 4, 7} := by
          rw [← Finset.insert_erase h4_in,
            ← Finset.insert_erase (Finset.mem_erase.mpr ⟨by decide, hcor2_7⟩), ha]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with rfl | rfl | rfl
        · right; left
          exact ⟨hp₁_mk {0, 2, 5, 7} (by decide) (by decide) hC1_5,
            hp₂_mk {0, 4, 7} (by decide) (by decide) hC₂_eq⟩
        · right; right; right; right; right
          exact ⟨hp₁_mk {0, 2, 5, 7} (by decide) (by decide) hC1_5,
            hp₂_mk {2, 4, 7} (by decide) (by decide) hC₂_eq⟩
        · right; right; right; left
          exact ⟨hp₁_mk {0, 2, 5, 7} (by decide) (by decide) hC1_5,
            hp₂_mk {4, 5, 7} (by decide) (by decide) (by rw [hC₂_eq]; decide)⟩
    · intro hmem
      have hphi_ok : ∀ (C₁ C₂ : Finset ℕ) (hlt₁ hcor₁ hlt₂ hcor₂),
          C₁ ∪ C₂ = {0, 2, 4, 5, 7} →
          phi (mkP1 C₁ hlt₁ hcor₁) (mkP2 C₂ hlt₂ hcor₂) = p := by
        intro C₁ C₂ hlt₁ hcor₁ hlt₂ hcor₂ hU
        apply markedPartitionBlocksEquiv.injective
        refine MarkedPartitionBlockData.ext ?_ ?_
        · change toHorizontalBlocks (phi (mkP1 C₁ hlt₁ hcor₁) (mkP2 C₂ hlt₂ hcor₂)) =
            toHorizontalBlocks p
          rw [toHorizontalBlocks_phi, toHorizontalBlocks_markedPartitionOfBlocks,
            toHorizontalBlocks_markedPartitionOfBlocks, toHorizontalBlocks_mkMP]
          rw [mergeHorizontalBlocks_cons_cons, ite_eq_right (by decide : ¬ 8 < 8),
            ite_eq_right (by decide : ¬ 8 < 8), mergeHorizontalBlocks_nil_right]
          refine congrArg (· :: [b1_3]) (HorizontalBlock.ext rfl rfl (by decide))
        · change (phi (mkP1 C₁ hlt₁ hcor₁) (mkP2 C₂ hlt₂ hcor₂)).colMarks = p.colMarks
          rw [colMarks_phi]
          exact hU
      have hw₁_ok : ∀ (C₁ : Finset ℕ) (hlt₁ : ∀ j ∈ C₁, j < 8) (hcor₁ : 7 ∈ C₁ ∧ 2 ∈ C₁),
          (C₁.filter fun j ↦ 3 ≤ j ∧ j < 8).card = 2 →
          (C₁.filter fun j ↦ j < 3).card = 2 →
          mpType (mkP1 C₁ hlt₁ hcor₁) = w₁ := by
        intro C₁ hlt₁ hcor₁ hc1 hc2
        rw [mpType_def, mpWordBlocks_def, toHorizontalBlocks_markedPartitionOfBlocks]
        rw [mpWordBlocksAux_cons, mpWordBlocksAux_cons, mpWordBlocksAux_nil,
          blocksTopWidth_cons, blocksTopWidth_nil]
        change szWordOfBlocks
          [(⟨b1_8.rowMarks.card, b1_8.card_rowMarks_pos⟩,
              (C₁.filter fun j ↦ b1_3.len ≤ j ∧ j < b1_8.len).card - 1),
           (⟨b1_3.rowMarks.card, b1_3.card_rowMarks_pos⟩,
              (C₁.filter fun j ↦ 0 ≤ j ∧ j < b1_3.len).card - 1)] = w₁
        have h0_le : (C₁.filter fun j ↦ 0 ≤ j ∧ j < 3) = C₁.filter (· < 3) := by
          ext j; simp only [Finset.mem_filter, Nat.zero_le, true_and]
        have hrm1 : b1_8.rowMarks.card = 1 := rfl
        have hrm2 : b1_3.rowMarks.card = 1 := rfl
        have hcm1 : (C₁.filter fun j ↦ b1_3.len ≤ j ∧ j < b1_8.len).card - 1 = 1 := by
          change (C₁.filter fun j ↦ 3 ≤ j ∧ j < 8).card - 1 = 1; omega
        have hcm2 : (C₁.filter fun j ↦ 0 ≤ j ∧ j < b1_3.len).card - 1 = 1 := by
          change (C₁.filter fun j ↦ 0 ≤ j ∧ j < 3).card - 1 = 1
          rw [h0_le, hc2]
        have hwb_eq :
            [(⟨b1_8.rowMarks.card, b1_8.card_rowMarks_pos⟩,
                (C₁.filter fun j ↦ b1_3.len ≤ j ∧ j < b1_8.len).card - 1),
             (⟨b1_3.rowMarks.card, b1_3.card_rowMarks_pos⟩,
                (C₁.filter fun j ↦ 0 ≤ j ∧ j < b1_3.len).card - 1)] =
            ([(1, 1), (1, 1)] : List (ℕ+ × ℕ)) :=
          List.cons_eq_cons.mpr ⟨Prod.ext (PNat.eq hrm1) hcm1,
            List.cons_eq_cons.mpr ⟨Prod.ext (PNat.eq hrm2) hcm2, rfl⟩⟩
        rw [hwb_eq, ← hw₁_eq]
      have hw₂_ok : ∀ (C₂ : Finset ℕ) (hlt₂ : ∀ j ∈ C₂, j < 8) (hcor₂ : 7 ∈ C₂),
          C₂.card = 3 → mpType (mkP2 C₂ hlt₂ hcor₂) = w₂ := by
        intro C₂ hlt₂ hcor₂ hc2
        rw [mpType_def, mpWordBlocks_def, toHorizontalBlocks_markedPartitionOfBlocks,
          mpWordBlocksAux_cons, mpWordBlocksAux_nil, blocksTopWidth_nil]
        change szWordOfBlocks
          [(⟨b2_8.rowMarks.card, b2_8.card_rowMarks_pos⟩,
              (C₂.filter fun j ↦ 0 ≤ j ∧ j < b2_8.len).card - 1)] = w₂
        have hflt : (C₂.filter fun j ↦ 0 ≤ j ∧ j < b2_8.len) = C₂ :=
          Finset.filter_true_of_mem fun j hj ↦ ⟨Nat.zero_le j, hlt₂ j hj⟩
        have hrm : b2_8.rowMarks.card = 2 := by decide
        have hcm : (C₂.filter fun j ↦ 0 ≤ j ∧ j < b2_8.len).card - 1 = 2 := by
          rw [hflt, hc2]
        have hwb_eq :
            [(⟨b2_8.rowMarks.card, b2_8.card_rowMarks_pos⟩,
                (C₂.filter fun j ↦ 0 ≤ j ∧ j < b2_8.len).card - 1)] =
            ([(2, 2)] : List (ℕ+ × ℕ)) :=
          List.cons_eq_cons.mpr ⟨Prod.ext (PNat.eq hrm) hcm, rfl⟩
        rw [hwb_eq, ← hw₂_eq]
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hw₁_ok {0, 2, 4, 7} (by decide) (by decide) (by decide) (by decide),
          hw₂_ok {0, 5, 7} (by decide) (by decide) (by decide),
          hphi_ok {0, 2, 4, 7} {0, 5, 7} (by decide) (by decide)
            (by decide) (by decide) (by decide)⟩
      · exact ⟨hw₁_ok {0, 2, 5, 7} (by decide) (by decide) (by decide) (by decide),
          hw₂_ok {0, 4, 7} (by decide) (by decide) (by decide),
          hphi_ok {0, 2, 5, 7} {0, 4, 7} (by decide) (by decide)
            (by decide) (by decide) (by decide)⟩
      · exact ⟨hw₁_ok {0, 2, 4, 7} (by decide) (by decide) (by decide) (by decide),
          hw₂_ok {4, 5, 7} (by decide) (by decide) (by decide),
          hphi_ok {0, 2, 4, 7} {4, 5, 7} (by decide) (by decide)
            (by decide) (by decide) (by decide)⟩
      · exact ⟨hw₁_ok {0, 2, 5, 7} (by decide) (by decide) (by decide) (by decide),
          hw₂_ok {4, 5, 7} (by decide) (by decide) (by decide),
          hphi_ok {0, 2, 5, 7} {4, 5, 7} (by decide) (by decide)
            (by decide) (by decide) (by decide)⟩
      · exact ⟨hw₁_ok {0, 2, 4, 7} (by decide) (by decide) (by decide) (by decide),
          hw₂_ok {2, 5, 7} (by decide) (by decide) (by decide),
          hphi_ok {0, 2, 4, 7} {2, 5, 7} (by decide) (by decide)
            (by decide) (by decide) (by decide)⟩
      · exact ⟨hw₁_ok {0, 2, 5, 7} (by decide) (by decide) (by decide) (by decide),
          hw₂_ok {2, 4, 7} (by decide) (by decide) (by decide),
          hphi_ok {0, 2, 5, 7} {2, 4, 7} (by decide) (by decide)
            (by decide) (by decide) (by decide)⟩
  rw [partitionStuffleMult_def]
  let pairs : Fin 6 → MarkedPartition × MarkedPartition := fun i ↦
    match i with
    | 0 => (p0_1, p0_2)
    | 1 => (p1_1, p1_2)
    | 2 => (p0_1, p2_2)
    | 3 => (p1_1, p2_2)
    | 4 => (p0_1, p4_2)
    | 5 => (p1_1, p5_2)
  let colsOf : Fin 6 → Finset ℕ × Finset ℕ := fun i ↦
    match i with
    | 0 => ({0, 2, 4, 7}, {0, 5, 7})
    | 1 => ({0, 2, 5, 7}, {0, 4, 7})
    | 2 => ({0, 2, 4, 7}, {4, 5, 7})
    | 3 => ({0, 2, 5, 7}, {4, 5, 7})
    | 4 => ({0, 2, 4, 7}, {2, 5, 7})
    | 5 => ({0, 2, 5, 7}, {2, 4, 7})
  have hcols_eq : ∀ i : Fin 6,
      ((pairs i).1.colMarks, (pairs i).2.colMarks) = colsOf i := fun i ↦ by
    fin_cases i <;> rfl
  have hcard_six : (Finset.univ : Finset (Fin 6)).card =
      (finite_partitionStufflePreimage w₁ w₂ p).toFinset.card := by
    refine Finset.card_bij (fun i _ ↦ pairs i) (fun i _ ↦ ?_) (fun i _ j _ hij ↦ ?_)
      (fun x hx ↦ ?_)
    · rw [hmem_pre]
      fin_cases i
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · have hceq := congrArg (fun q : MarkedPartition × MarkedPartition ↦
        (q.1.colMarks, q.2.colMarks)) hij
      rw [hcols_eq i, hcols_eq j] at hceq
      have hne_cols : ∀ a b : Fin 6, a ≠ b → colsOf a ≠ colsOf b := by
        intro a b hab
        revert a b hab
        decide
      by_contra hne_ij
      exact hne_cols i j hne_ij hceq
    · rw [hmem_pre] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨0, Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩
      · exact ⟨1, Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩
      · exact ⟨2, Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩
      · exact ⟨3, Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩
      · exact ⟨4, Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩
      · exact ⟨5, Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩
  rw [← hcard_six, Finset.card_fin]

/-- Joint non-vacuity and Theorem 1.9 agreement check on Example 1.10: all three words are
admissible, $\widehat{p} \in \mathcal{MP}_W$, and both $m_{W_1, W_2; \widehat{p}}$ and
$m_{W_1, W_2; W}$ equal `6`. -/
theorem example_1_10_agreement :
    let w₁ := szLetter 1 * szLetter 0 * szLetter 1 * szLetter 0
    let w₂ := szLetter 2 * szLetter 0 ^ 2
    let w := szLetter 3 * szLetter 0 ^ 2 * szLetter 1 * szLetter 0
    let p := mkMP
      [ ⟨8, 5, {1, 2, 4}, by decide, by decide, by decide, by decide⟩,
        ⟨3, 3, {2}, by decide, by decide, by decide, by decide⟩ ]
      {0, 2, 4, 5, 7} (by decide) (by decide) (by decide)
    IsAdmissibleSZWord w₁ ∧ IsAdmissibleSZWord w₂ ∧ IsAdmissibleSZWord w ∧
      p ∈ markedPartitionsOfType w ∧
      partitionStuffleMult w₁ w₂ p = 6 ∧ stuffleMult w₁ w₂ w = 6 := by
  intro w₁ w₂ w p
  have hadm₁ : IsAdmissibleSZWord w₁ := by
    dsimp only [w₁]; rw [mul_assoc, mul_assoc]
    exact isAdmissibleSZWord_szLetter_mul_of_pos Nat.one_pos _
  have hadm₂ : IsAdmissibleSZWord w₂ :=
    isAdmissibleSZWord_szLetter_mul_of_pos Nat.two_pos _
  have hadm : IsAdmissibleSZWord w := by
    dsimp only [w]; rw [mul_assoc, mul_assoc]
    exact isAdmissibleSZWord_szLetter_mul_of_pos (by decide) _
  have hp_mem : p ∈ markedPartitionsOfType w := by
    rw [mem_markedPartitionsOfType, mpType_def, mpWordBlocks_def, toHorizontalBlocks_mkMP,
      colMarks_mkMP, mpWordBlocksAux_cons, mpWordBlocksAux_cons, mpWordBlocksAux_nil,
      blocksTopWidth_cons, blocksTopWidth_nil]
    have hc1 : ({0, 2, 4, 5, 7} : Finset ℕ).filter (fun j ↦ 3 ≤ j ∧ j < 8) = {4, 5, 7} := by
      decide
    have hc2 : ({0, 2, 4, 5, 7} : Finset ℕ).filter (fun j ↦ 0 ≤ j ∧ j < 3) = {0, 2} := by
      decide
    have hr1 : ({1, 2, 4} : Finset ℕ).card = 3 := by decide
    have hr2 : ({2} : Finset ℕ).card = 1 := by decide
    dsimp only
    rw [hc1, hc2]
    have hcard : ({4, 5, 7} : Finset ℕ).card - 1 = 2 ∧ ({0, 2} : Finset ℕ).card - 1 = 1 := by
      decide
    have hcon :
        [(⟨({1, 2, 4} : Finset ℕ).card, by decide⟩, ({4, 5, 7} : Finset ℕ).card - 1),
         (⟨({2} : Finset ℕ).card, by decide⟩, ({0, 2} : Finset ℕ).card - 1)] =
        ([(3, 2), (1, 1)] : List (ℕ+ × ℕ)) :=
      List.cons_eq_cons.mpr ⟨Prod.ext (PNat.eq hr1) hcard.1,
        List.cons_eq_cons.mpr ⟨Prod.ext (PNat.eq hr2) hcard.2, rfl⟩⟩
    rw [hcon, szWordOfBlocks_cons, szWordOfBlocks_cons, szWordOfBlocks_nil]
    change szLetter 3 * szLetter 0 ^ 2 * (szLetter 1 * szLetter 0 ^ 1 * 1) =
      szLetter 3 * szLetter 0 ^ 2 * szLetter 1 * szLetter 0
    simp only [pow_one, mul_one, mul_assoc]
  exact ⟨hadm₁, hadm₂, hadm, hp_mem, example_1_10_partitionStuffleMult,
    stuffleMult_u1u0u1u0_u2u0u0_u3u0u0u1u0⟩

/-- Witness for the typographical omission of $-\varepsilon$ in the second sum of the summary
display inside the proof of Theorem 1.9 (`Brindle_Rev2_Paper.tex`, line 1033). For
$W_1 = u_1 u_0$, $W_2 = u_2$, and $W = u_1 u_2$, all three words are admissible and nonempty,
$m_{W_1, W_2; W} = 1$, whereas evaluating the displayed right-hand side literally with
$u_0^{n_1 - j}$ in place of $u_0^{n_1 - j - \varepsilon}$ produces `0`. -/
theorem proof_display_line1033_counterexample :
    let w₁' : SZWord := 1
    let w₂' : SZWord := 1
    let w' : SZWord := szLetter 1
    let j₁ := 1
    let j₂ := 2
    let j₃ := 2
    let n₁ := 1
    let n₂ := 0
    let n₃ := 0
    let w₁ := szSnoc w₁' j₁ n₁
    let w₂ := szSnoc w₂' j₂ n₂
    let w := szSnoc w' j₃ n₃
    let displayedRHS :=
      (∑ x ∈ stuffleRecTriples n₂,
        Nat.choose (n₁ + x.1) n₁ * Nat.choose n₁ (x.2.1 - x.1) *
          stuffleMult w₁' (szSnoc w₂' j₂ (n₂ - x.2.1 - x.2.2)) w' *
          kroneckerDelta (j₁ = j₃) * kroneckerDelta (n₁ + x.1 = n₃)) +
      (∑ x ∈ stuffleRecTriples n₁,
        Nat.choose (n₂ + x.1) n₂ * Nat.choose n₂ (x.2.1 - x.1) *
          stuffleMult (szSnoc w₁' j₁ (n₁ - x.2.1)) w₂' w' *
          kroneckerDelta (j₂ = j₃) * kroneckerDelta (n₂ + x.1 = n₃)) +
      (∑ k ∈ Finset.Iic n₂,
        Nat.choose (n₁ + k) n₁ * Nat.choose n₁ (n₂ - k) *
          stuffleMult w₁' w₂' w' *
          kroneckerDelta (j₁ + j₂ = j₃) * kroneckerDelta (n₁ + k = n₃))
    IsAdmissibleSZWord w₁ ∧ IsAdmissibleSZWord w₂ ∧ IsAdmissibleSZWord w ∧
      w₁ ≠ 1 ∧ w₂ ≠ 1 ∧ w ≠ 1 ∧
      stuffleMult w₁ w₂ w = 1 ∧ displayedRHS = 0 := by
  intro w₁' w₂' w' j₁ j₂ j₃ n₁ n₂ n₃ w₁ w₂ w displayedRHS
  have hadm₁ : IsAdmissibleSZWord w₁ :=
    isAdmissibleSZWord_szSnoc isAdmissibleSZWord_one Nat.one_pos n₁
  have hadm₂ : IsAdmissibleSZWord w₂ :=
    isAdmissibleSZWord_szSnoc isAdmissibleSZWord_one Nat.two_pos n₂
  have hadm : IsAdmissibleSZWord w :=
    isAdmissibleSZWord_szSnoc (isAdmissibleSZWord_szLetter_of_pos Nat.one_pos) Nat.two_pos n₃
  have hne₁ : w₁ ≠ 1 := fun h0 ↦ by
    have := congrArg wordDepth h0
    rw [wordDepth_szSnoc _ Nat.one_pos, wordDepth_one] at this; omega
  have hne₂ : w₂ ≠ 1 := fun h0 ↦ by
    have := congrArg wordDepth h0
    rw [wordDepth_szSnoc _ Nat.two_pos, wordDepth_one] at this; omega
  have hne : w ≠ 1 := fun h0 ↦ by
    have := congrArg wordDepth h0
    rw [wordDepth_szSnoc _ Nat.two_pos, wordDepth_one] at this; omega
  have hne_u1u0_u1 : szLetter 1 ≠ szSnoc 1 1 1 := fun h0 ↦ by
    have := congrArg wordLen h0
    simp [szSnoc_def] at this
  have hm_true : stuffleMult w₁ w₂ w = 1 := by
    dsimp only [w₁, w₂, w, w₁', w₂', w', j₁, j₂, j₃, n₁, n₂, n₃]
    rw [stuffleMult_szSnoc_eq_intBinom_sum _ _ _ Nat.one_pos Nat.two_pos Nat.two_pos 1 0 0,
      kroneckerDelta_of_false (by decide : ¬ (1 = 2)),
      kroneckerDelta_of_true (rfl : 2 = 2),
      kroneckerDelta_of_false (by decide : ¬ (1 + 2 = 2))]
    simp only [mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_one,
      Nat.choose_self, one_mul]
    rw [show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
    have hterm0 : (∑ ε ∈ Finset.Iic (min 1 (1 - 0)),
        intBinom 0 (((0 : ℕ) : ℤ) - (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) *
          stuffleMult (szSnoc 1 1 (1 - 0 - ε)) 1 (szLetter 1)) = 1 := by
      rw [show Finset.Iic (min 1 (1 - 0)) = ({0, 1} : Finset ℕ) by decide,
        Finset.sum_pair (by decide)]
      have h00 : stuffleMult (szSnoc 1 1 (1 - 0 - 0)) 1 (szLetter 1) = 0 := by
        rw [stuffleMult_empty_right _ _ rfl, kroneckerDelta_of_false hne_u1u0_u1]
      have h01 : stuffleMult (szSnoc 1 1 (1 - 0 - 1)) 1 (szLetter 1) = 1 := by
        have hs1 : szSnoc 1 1 (1 - 0 - 1) = szLetter 1 := by simp [szSnoc_def]
        rw [hs1, stuffleMult_empty_right _ _ rfl, kroneckerDelta_of_true rfl]
      rw [show (((0 : ℕ) : ℤ) - (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) = ((0 : ℕ) : ℤ) by rfl,
        intBinom_natCast, Nat.choose_zero_right, one_mul, one_mul, h00, h01]
    have hterm1 : (∑ ε ∈ Finset.Iic (min 1 (1 - 1)),
        intBinom 0 (((1 : ℕ) : ℤ) - (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) *
          stuffleMult (szSnoc 1 1 (1 - 1 - ε)) 1 (szLetter 1)) = 0 := by
      rw [show (((1 : ℕ) : ℤ) - (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) = ((1 : ℕ) : ℤ) by rfl,
        intBinom_natCast]
      simp
    rw [hterm0, hterm1]
  have hdisp : displayedRHS = 0 := by
    dsimp only [displayedRHS, w₁', w₂', w', j₁, j₂, j₃, n₁, n₂, n₃]
    rw [sum_stuffleRecTriples, sum_stuffleRecTriples,
      kroneckerDelta_of_false (by decide : ¬ (1 = 2)),
      kroneckerDelta_of_true (rfl : 2 = 2),
      kroneckerDelta_of_false (by decide : ¬ (1 + 2 = 2))]
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, mul_one]
    rw [show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
    have hs0 : stuffleMult (szSnoc 1 1 (1 - 0)) 1 (szLetter 1) = 0 := by
      rw [stuffleMult_empty_right _ _ rfl, kroneckerDelta_of_false hne_u1u0_u1]
    have hs1 : (∑ k ∈ Finset.Iic 1, ∑ ε ∈ Finset.Iic (min 1 (1 - 1)),
        Nat.choose k 0 * Nat.choose 0 (1 - k) *
          stuffleMult (szSnoc 1 1 (1 - 1)) 1 (szLetter 1) * kroneckerDelta (k = 0)) = 0 := by
      rw [show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide, Finset.sum_pair (by decide),
        kroneckerDelta_of_true rfl, kroneckerDelta_of_false (by decide : ¬ (1 = 0))]
      simp
    rw [hs1, add_zero]
    simp [hs0]
  exact ⟨hadm₁, hadm₂, hadm, hne₁, hne₂, hne, hm_true, hdisp⟩

end Papers.arxiv_2409_16966
