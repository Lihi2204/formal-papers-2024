module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Combinatorics of
   q,r-analogues of Stirling numbers of type B", arXiv:2401.08365,
   https://arxiv.org/abs/2401.08365, DOI: https://doi.org/10.1016/j.disc.2025.114876. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08365.QStirlingSecond
public import Papers.arxiv_2401_08365.TypeAFirstQStirling
public import Papers.arxiv_2401_08365.TypeBFirstKind
public import Papers.arxiv_2401_08365.SaganSwanson

/-!
# Formalization Notes Witnesses for Sections 2–5

This module formalizes literal readings and standard-axiom counterexamples for the verified source
errata in Sections 2–5 of Eli Bagno and David Garber, *Combinatorics of $q,r$-analogues of
Stirling numbers of type $B$* (`arXiv:2401.08365v2`). Section 6 errata witnesses (`Lemma
\ref{specialization in h}` and `Theorem \ref{orthogonality}`) reside in
`Papers.arxiv_2401_08365.OrthogonalityPowerSums`.

## Main declarations

- `Papers.arxiv_2401_08365.typeBStirlingFirst_two_zero_ne_one`,
  `Papers.arxiv_2401_08365.typeBStirlingFirst_zero_right_ne_one`: refutation of
  $s^B(n, 0) = 1$ for $n \ge 2$.
- `Papers.arxiv_2401_08365.LiteralIsRDistinguished`,
  `Papers.arxiv_2401_08365.literalTypeBRStirlingSecond`,
  `Papers.arxiv_2401_08365.examZeroBlockFreeSignedPart2`,
  `Papers.arxiv_2401_08365.literalTypeBRStirlingSecond_1_0_1`,
  `Papers.arxiv_2401_08365.literalTypeBRStirlingSecond_2_1_2`,
  `Papers.arxiv_2401_08365.literalTypeBRStirlingSecond_0_0_1`: literal $r$-distinguished
  signed set partitions and counterexamples at `(1, 0, 1)`, `(2, 1, 2)` (including the
  zero-block-free partition `{{1, -2}, {-1, 2}}`), and `(0, 0, 1)`.
- `Papers.arxiv_2401_08365.LiteralIsTypeBRGWordSecond`,
  `Papers.arxiv_2401_08365.literalTypeBRGWordsSecond`,
  `Papers.arxiv_2401_08365.examNonRGWordSecond_literal`,
  `Papers.arxiv_2401_08365.literalTypeBRGWordsSecond_2_2_ne`: literal second-kind type $B$
  RG-words accepting the paper's non-RG word and `![1, -2]` at $(2, 2)$.
- `Papers.arxiv_2401_08365.LiteralIsTypeARGWordFirst`,
  `Papers.arxiv_2401_08365.literalTypeARGWordsFirst`,
  `Papers.arxiv_2401_08365.literalTypeARGWordFirst_3_1_not_inj`,
  `Papers.arxiv_2401_08365.literalTypeARGWordsFirst_3_1_ne`: literal first-kind type $A$
  RG-words omitting injectivity and yielding cardinality `3 ≠ 2` at $(3, 1)$.
- `Papers.arxiv_2401_08365.LiteralIsTypeBRGWordFirst`,
  `Papers.arxiv_2401_08365.literalTypeBRGWordsFirst`,
  `Papers.arxiv_2401_08365.literalIsTypeBRGWordFirst_false_neg_small`,
  `Papers.arxiv_2401_08365.literalIsTypeBRGWordFirst_false_neg_split`,
  `Papers.arxiv_2401_08365.literalIsTypeBRGWordFirst_false_neg_nonSplit`,
  `Papers.arxiv_2401_08365.literalIsTypeBRGWordFirst_false_pos_nonInj`,
  `Papers.arxiv_2401_08365.literalTypeBRGWordsFirst_2_0_ne`,
  `Papers.arxiv_2401_08365.phiB_examRG1SplitPerm_sixth_fst_erratum`: literal first-kind type $B$
  RG-words failing in both directions (`2 ≠ 3` at $(2, 0)$) and the line 683 inverse typo.
- `Papers.arxiv_2401_08365.qrStirlingFirstA_zero_zero_conflict`,
  `Papers.arxiv_2401_08365.qrStirlingFirstB_zero_zero_conflict`: boundary conflicts at
  $n = k = 0, r \ge 1$.
- `Papers.arxiv_2401_08365.saSwShortWord_abs_fourth_entry_erratum`,
  `Papers.arxiv_2401_08365.literal_saSwInv_false_B9`,
  `Papers.arxiv_2401_08365.literal_saSwInv_false_B2`: Sagan--Swanson $|\sigma|$ misprint and
  $\mathrm{inv}(\pi)$ double-counting witnesses.

## Source correspondence & Source discrepancies

- `main.tex`, line 292: claims $s^B(n, n) = s^B(n, 0) = 1$ for
  all $n \ge 0$, whereas $s^B(n, 0) = \prod_{j < n} (2j + 1) \ne 1$ for $n \ge 2$.
- `main.tex`, lines 315–317: literal
  prose forbids only collisions among $\{1, \dots, r\}$, allowing zero blocks at `(1, 0, 1)`,
  mixed-sign blocks `{{1, -2}, {-1, 2}}` at `(2, 1, 2)`, and $n < r$ at `(0, 0, 1)`.
- `main.tex`, lines 347–350 (`\label{def_RGB}`, Eq. `\ref{cond 2b}`)
  and line 364: omits absolute value in the positivity condition on a new maximum.
- `main.tex`, lines 478–492: omits
  pairwise distinctness of pairs in $\omega$, admitting `![(1, 1), (1, 2), (1, 2)]`.
- `main.tex`, lines 643–658 and lines
  680, 683: writes $j_t - 1$ instead of $|j_t| - 1$, omits injectivity of $(|i_t|, |j_t|)$, and
  writes $|i_t|$ instead of $t$ for the opening element of cycle $|i_t|$.
- `main.tex`, lines 625 and 930: conflicting boundary
  conditions $s_q(n, k, r) = 0$ ($0 \le k < r$) and $s_q(0, k, r) = \delta_{0k}$ at
  $n = k = 0, r \ge 1$.
- `main.tex`, lines 1195 and 1217–1220: $|\sigma|$ misprints
  $|-4| = 4$ as $3$, and $\mathrm{inv}(\pi) = 2(p_A + p_B) + (p_C + p_D)$ double-counts
  $C \subseteq D$.
-/

public section

namespace Papers.arxiv_2401_08365

open scoped Finset

/-! ### Section 2.3 (line 292): $s^B(n, 0) \neq 1$ for $n \ge 2$ -/

/-- Counterexample at $n = 2$ to the prose claim $s^B(n, 0) = 1$ for all $n \ge 0$. -/
theorem typeBStirlingFirst_two_zero_ne_one : typeBStirlingFirst 2 0 ≠ 1 := by
  rw [typeBStirlingFirst_two_zero]
  decide

private theorem one_lt_prod_range_odd {n : ℕ} (hn : 2 ≤ n) :
    1 < ∏ j ∈ Finset.range n, (2 * j + 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [Finset.prod_range_succ]
    exact lt_of_lt_of_le ih (Nat.le_mul_of_pos_right _ (by omega))

/-- For every $n \ge 2$, $s^B(n, 0) = (2n - 1)!! \ne 1$. -/
theorem typeBStirlingFirst_zero_right_ne_one {n : ℕ} (hn : 2 ≤ n) :
    typeBStirlingFirst n 0 ≠ 1 := by
  rw [typeBStirlingFirst_zero_right]
  exact Nat.ne_of_gt (one_lt_prod_range_odd hn)

/-! ### Section 3.1 (`\label{special elements}`, lines 315–317): literal $r$-distinguished
partitions -/

/-- Literal reading of `\label{special elements}`: no two distinct elements of $\{1, \dots, r\}$
(with indices `< n`) lie in the same block of `P`. -/
def LiteralIsRDistinguished {n : ℕ} (r : ℕ) (P : SignedSetPartition n) : Prop :=
  ∀ i j : Fin r, (hi : i.1 < n) → (hj : j.1 < n) →
    P.part (posMemPmSet ⟨i.1, hi⟩) = P.part (posMemPmSet ⟨j.1, hj⟩) → i = j

/-- Unfolding equivalence for `LiteralIsRDistinguished`. -/
@[simp]
theorem literalIsRDistinguished_iff {n r : ℕ} {P : SignedSetPartition n} :
    LiteralIsRDistinguished r P ↔
      ∀ i j : Fin r, (hi : i.1 < n) → (hj : j.1 < n) →
        P.part (posMemPmSet ⟨i.1, hi⟩) = P.part (posMemPmSet ⟨j.1, hj⟩) → i = j := by rfl

/-- Decidability of `LiteralIsRDistinguished`. -/
instance instDecidablePredLiteralIsRDistinguished {n : ℕ} (r : ℕ) :
    DecidablePred (@LiteralIsRDistinguished n r) :=
  fun _ ↦ decidable_of_iff _ literalIsRDistinguished_iff.symm

/-- Literal $r$-Stirling count of type $B$ of the second kind using `LiteralIsRDistinguished`. -/
def literalTypeBRStirlingSecond (n k r : ℕ) : ℕ :=
  #{P : SignedSetPartition n | #P.repNonzeroBlocks = k ∧ LiteralIsRDistinguished r P}

/-- Definitional unfolding of `literalTypeBRStirlingSecond`. -/
theorem literalTypeBRStirlingSecond_def (n k r : ℕ) :
    literalTypeBRStirlingSecond n k r =
      #{P : SignedSetPartition n | #P.repNonzeroBlocks = k ∧ LiteralIsRDistinguished r P} := by
  rfl

private def fiberFinpartition {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (g : α → β) : Finpartition (Finset.univ : Finset α) where
  parts := Finset.univ.image (fun x : α ↦ Finset.univ.filter fun y ↦ g y = g x)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun B₁ hB₁ B₂ hB₂ hne ↦ by
    rcases Finset.mem_image.mp hB₁ with ⟨x₁, -, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨x₂, -, rfl⟩
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    rw [← hy₁, ← hy₂] at hne
    exact hne rfl
  sup_parts := by
    ext y
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
    exact ⟨fun _ ↦ trivial, fun _ ↦
      ⟨Finset.univ.filter (fun z ↦ g z = g y), ⟨y, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩⟩⟩
  bot_notMem hbot := by
    rcases Finset.mem_image.mp hbot with ⟨x, -, hx⟩
    have hxmem : x ∈ (⊥ : Finset α) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
    exact Finset.notMem_empty x hxmem

private theorem mem_parts_fiberFinpartition {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] {g : α → β} {B : Finset α} :
    B ∈ (fiberFinpartition g).parts ↔ ∃ x : α, (Finset.univ.filter fun y ↦ g y = g x) = B := by
  simp [fiberFinpartition]

private theorem part_fiberFinpartition {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (g : α → β) (x : α) :
    (fiberFinpartition g).part x = Finset.univ.filter (fun y ↦ g y = g x) :=
  (fiberFinpartition g).part_eq_of_mem (mem_parts_fiberFinpartition.mpr ⟨x, rfl⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)

private def signedPartOfOddFun {n : ℕ} (g : pmSet n → ℤ)
    (hg : ∀ x : pmSet n, g (pmNeg x) = -g x) : SignedSetPartition n where
  toFinpartition := fiberFinpartition g
  neg_mem_parts {B} hB := by
    rw [mem_parts_fiberFinpartition] at hB ⊢
    rcases hB with ⟨x, rfl⟩
    refine ⟨pmNeg x, ?_⟩
    ext y
    simp only [mem_negPmBlock, Finset.mem_filter, Finset.mem_univ, true_and, hg]
    omega
  zero_block_unique {B₁ B₂} hB₁ hz₁ hB₂ hz₂ := by
    rw [mem_parts_fiberFinpartition] at hB₁ hB₂
    rcases hB₁ with ⟨x₁, rfl⟩
    rcases hB₂ with ⟨x₂, rfl⟩
    have hzero : ∀ x : pmSet n,
        negPmBlock (Finset.univ.filter fun y ↦ g y = g x) =
          Finset.univ.filter (fun y ↦ g y = g x) → g x = 0 := by
      intro x hz
      have hx : pmNeg x ∈ Finset.univ.filter (fun y ↦ g y = g x) := by
        rw [← hz, mem_negPmBlock, pmNeg_pmNeg]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg] at hx
      omega
    have hg1 := hzero x₁ hz₁
    have hg2 := hzero x₂ hz₂
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg1, hg2]

private theorem signedPartOfOddFun_parts {n : ℕ} (g : pmSet n → ℤ)
    (hg : ∀ x : pmSet n, g (pmNeg x) = -g x) :
    (signedPartOfOddFun g hg).parts =
      Finset.univ.image (fun x : pmSet n ↦ Finset.univ.filter fun y ↦ g y = g x) := rfl

private theorem mem_signedPartOfOddFun_parts {n : ℕ} (g : pmSet n → ℤ)
    (hg : ∀ x : pmSet n, g (pmNeg x) = -g x) {B : Finset (pmSet n)} :
    B ∈ (signedPartOfOddFun g hg).parts ↔
      ∃ x : pmSet n, (Finset.univ.filter fun y ↦ g y = g x) = B :=
  mem_parts_fiberFinpartition

private theorem signedPartOfOddFun_part {n : ℕ} (g : pmSet n → ℤ)
    (hg : ∀ x : pmSet n, g (pmNeg x) = -g x) (x : pmSet n) :
    (signedPartOfOddFun g hg).part x = Finset.univ.filter (fun y ↦ g y = g x) :=
  part_fiberFinpartition g x

private theorem signedPartOfOddFun_part_eq_iff {n : ℕ} (g : pmSet n → ℤ)
    (hg : ∀ x : pmSet n, g (pmNeg x) = -g x) (x y : pmSet n) :
    (signedPartOfOddFun g hg).part x = (signedPartOfOddFun g hg).part y ↔ g x = g y := by
  rw [signedPartOfOddFun_part, signedPartOfOddFun_part]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hx : x ∈ Finset.univ.filter (fun z ↦ g z = g y) :=
    h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
  exact (Finset.mem_filter.mp hx).2

private theorem card_parts_signedPartOfOddFun {n : ℕ} (g : pmSet n → ℤ)
    (hg : ∀ x : pmSet n, g (pmNeg x) = -g x) :
    #(signedPartOfOddFun g hg).parts = #(Finset.univ.image g) := by
  rw [signedPartOfOddFun_parts]
  have himg : (Finset.univ.image fun x : pmSet n ↦ Finset.univ.filter fun y ↦ g y = g x) =
      (Finset.univ.image g).image (fun c ↦ Finset.univ.filter fun y ↦ g y = c) := by
    ext B
    simp
  rw [himg, Finset.card_image_of_injOn]
  intro c₁ hc₁ c₂ _ heq
  rcases Finset.mem_image.mp hc₁ with ⟨x₁, -, rfl⟩
  have hx₁ : x₁ ∈ Finset.univ.filter (fun y ↦ g y = c₂) := by
    dsimp only at heq
    rw [← heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, rfl⟩
  exact (Finset.mem_filter.mp hx₁).2

private theorem pmSet_zero_false (x : pmSet 0) : False := by
  have := mem_pmSet.mp x.2
  omega

private theorem pmSet2_cases (x : pmSet 2) :
    x = posMemPmSet 0 ∨ x = negMemPmSet 0 ∨ x = posMemPmSet 1 ∨ x = negMemPmSet 1 := by
  rcases x with ⟨v, hv⟩
  rw [mem_pmSet] at hv
  have hv' : v = 1 ∨ v = -1 ∨ v = 2 ∨ v = -2 := by omega
  rcases hv' with rfl | rfl | rfl | rfl
  · left; ext; simp
  · right; left; ext; simp
  · right; right; left; ext; simp
  · right; right; right; ext; simp

/-- When $n < r$, `literalTypeBRStirlingSecond 0 0 1 = 1 \ne 0`, refuting the boundary condition
$S^B(n, k, r) = 0$ for $n < r$ under the literal prose definition. -/
theorem literalTypeBRStirlingSecond_0_0_1 :
    literalTypeBRStirlingSecond 0 0 1 = 1 ∧ literalTypeBRStirlingSecond 0 0 1 ≠ 0 := by
  let P0 : SignedSetPartition 0 := signedPartOfOddFun (fun _ ↦ 0) (fun _ ↦ by simp)
  have hparts : P0.parts = ∅ := by
    ext B
    simp only [Finset.notMem_empty, iff_false]
    intro hB
    obtain ⟨x, _⟩ := Finset.nonempty_iff_ne_empty.mpr (P0.ne_bot hB)
    exact pmSet_zero_false x
  have hrep : #P0.repNonzeroBlocks = 0 := by
    rw [P0.card_repNonzeroBlocks, hparts, Finset.card_empty]
  have hlit : LiteralIsRDistinguished 1 P0 := by
    intro _ _ hi
    omega
  have hset : (Finset.univ.filter fun P : SignedSetPartition 0 ↦
      #P.repNonzeroBlocks = 0 ∧ LiteralIsRDistinguished 1 P) = {P0} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep, hlit⟩, fun P _ ↦
        SignedSetPartition.ext_of_part fun x ↦ False.elim (pmSet_zero_false x)⟩
  rw [literalTypeBRStirlingSecond_def, hset, Finset.card_singleton]
  exact ⟨rfl, by decide⟩

/-- At $(n, k, r) = (1, 0, 1)$, the single-zero-block partition $\{\{1, -1\}\}$ satisfies
`LiteralIsRDistinguished`, giving
`literalTypeBRStirlingSecond 1 0 1 = 1 \ne typeBRStirlingSecond 1 0 1`. -/
theorem literalTypeBRStirlingSecond_1_0_1 :
    literalTypeBRStirlingSecond 1 0 1 = 1 ∧
      literalTypeBRStirlingSecond 1 0 1 ≠ typeBRStirlingSecond 1 0 1 := by
  let P1 : SignedSetPartition 1 := signedPartOfOddFun (fun _ ↦ 0) (fun _ ↦ by simp)
  have hparts1 : P1.parts = {Finset.univ} := by
    change (signedPartOfOddFun (fun _ ↦ 0) _).parts = _
    rw [signedPartOfOddFun_parts]
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨_, hB⟩ ↦ ?_, fun hB ↦ ⟨posMemPmSet 0, ?_⟩⟩
    · subst hB; ext y; simp
    · subst hB; ext y; simp
  have hrep1 : #P1.repNonzeroBlocks = 0 := by
    rw [P1.card_repNonzeroBlocks, hparts1, Finset.card_singleton]
  have hlit1 : LiteralIsRDistinguished 1 P1 := by
    intro i j _ _ _
    exact Subsingleton.elim i j
  have hset : (Finset.univ.filter fun P : SignedSetPartition 1 ↦
      #P.repNonzeroBlocks = 0 ∧ LiteralIsRDistinguished 1 P) = {P1} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep1, hlit1⟩, fun P hP ↦ ?_⟩
    have hcard0 : #P.repNonzeroBlocks = 0 := (Finset.mem_filter.mp hP).2.1
    rw [P.card_repNonzeroBlocks] at hcard0
    have hle1 : #P.parts ≤ 1 := by omega
    have hne : P.parts.Nonempty :=
      Finpartition.parts_nonempty _ (Finset.Nonempty.ne_empty ⟨posMemPmSet 0, Finset.mem_univ _⟩)
    have hcard1 : #P.parts = 1 := le_antisymm hle1 (Finset.card_pos.mpr hne)
    rcases Finset.card_eq_one.mp hcard1 with ⟨B, hB⟩
    have hBuniv : B = Finset.univ := by
      have hsup := P.sup_parts
      rw [hB, Finset.sup_singleton, id_eq] at hsup
      exact hsup
    apply SignedSetPartition.ext
    rw [hparts1, hB, hBuniv]
  rw [literalTypeBRStirlingSecond_def, hset, Finset.card_singleton,
    typeBRStirlingSecond_eq_zero (Or.inl (by omega))]
  exact ⟨rfl, by decide⟩

/-- Zero-block-free signed set partition $\{\{1, -2\}, \{-1, 2\}\}$ of $[\pm 2]$. -/
def examZeroBlockFreeSignedPart2 : SignedSetPartition 2 :=
  signedPartOfOddFun
    (fun x : pmSet 2 ↦ if x = posMemPmSet 0 ∨ x = negMemPmSet 1 then 1 else -1)
    (fun x ↦ by
      rcases pmSet2_cases x with rfl | rfl | rfl | rfl <;>
        simp [Subtype.ext_iff])

/-- Explicit two-block set of parts $\{\{1, -2\}, \{-1, 2\}\}$ of
`examZeroBlockFreeSignedPart2`. -/
theorem examZeroBlockFreeSignedPart2_parts :
    examZeroBlockFreeSignedPart2.parts =
      ({({posMemPmSet 0, negMemPmSet 1} : Finset (pmSet 2)),
        ({negMemPmSet 0, posMemPmSet 1} : Finset (pmSet 2))} :
        Finset (Finset (pmSet 2))) := by
  let g2 : pmSet 2 → ℤ :=
    fun x ↦ if x = posMemPmSet 0 ∨ x = negMemPmSet 1 then 1 else -1
  have hfib : ∀ x : pmSet 2,
      (Finset.univ.filter fun y : pmSet 2 ↦ g2 y = g2 x) =
        if g2 x = 1 then {posMemPmSet 0, negMemPmSet 1}
        else {negMemPmSet 0, posMemPmSet 1} := by
    intro x
    ext y
    rcases pmSet2_cases x with rfl | rfl | rfl | rfl <;>
      rcases pmSet2_cases y with rfl | rfl | rfl | rfl <;>
      simp [g2, Subtype.ext_iff]
  ext B
  change B ∈ (signedPartOfOddFun g2 _).parts ↔ _
  rw [mem_signedPartOfOddFun_parts]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hB ↦ ?_⟩
  · rw [hfib x] at hx
    split_ifs at hx <;> simp [hx.symm]
  · rcases hB with rfl | rfl
    · refine ⟨posMemPmSet 0, ?_⟩
      simpa [g2] using hfib (posMemPmSet 0)
    · refine ⟨negMemPmSet 0, ?_⟩
      have hne : g2 (negMemPmSet 0) ≠ 1 := by simp [g2, Subtype.ext_iff]
      simpa [hne] using hfib (negMemPmSet 0)

private theorem examZeroBlockFreeSignedPart2_part_iff (x y : pmSet 2) :
    examZeroBlockFreeSignedPart2.part x = examZeroBlockFreeSignedPart2.part y ↔
      (if x = posMemPmSet 0 ∨ x = negMemPmSet 1 then (1 : ℤ) else -1) =
        (if y = posMemPmSet 0 ∨ y = negMemPmSet 1 then 1 else -1) := by
  change (signedPartOfOddFun _ _).part x = (signedPartOfOddFun _ _).part y ↔ _
  exact signedPartOfOddFun_part_eq_iff _ _ x y

/-- Even without a zero block, `examZeroBlockFreeSignedPart2` satisfies `LiteralIsRDistinguished 2`
and has one representative non-zero block, yet is not `IsRDistinguished 2`. -/
theorem examZeroBlockFreeSignedPart2_erratum :
    LiteralIsRDistinguished 2 examZeroBlockFreeSignedPart2 ∧
      #examZeroBlockFreeSignedPart2.repNonzeroBlocks = 1 ∧
      ¬ examZeroBlockFreeSignedPart2.IsRDistinguished 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j _ _ h
    rw [examZeroBlockFreeSignedPart2_part_iff] at h
    fin_cases i <;> fin_cases j
    · rfl
    · simp [Subtype.ext_iff] at h
    · simp [Subtype.ext_iff] at h
    · rfl
  · have hne : ({posMemPmSet 0, negMemPmSet 1} : Finset (pmSet 2)) ≠
        {negMemPmSet 0, posMemPmSet 1} := by
      intro h
      have hmem : posMemPmSet (0 : Fin 2) ∈
          ({negMemPmSet 0, posMemPmSet 1} : Finset (pmSet 2)) :=
        h ▸ Finset.mem_insert_self _ _
      simp [Subtype.ext_iff] at hmem
    rw [examZeroBlockFreeSignedPart2.card_repNonzeroBlocks, examZeroBlockFreeSignedPart2_parts,
      Finset.card_pair hne]
  · rw [SignedSetPartition.isRDistinguished_iff]
    rintro ⟨_, hinj⟩
    have hp : examZeroBlockFreeSignedPart2.part (posMemPmSet 0) =
        examZeroBlockFreeSignedPart2.part (negMemPmSet 1) := by
      rw [examZeroBlockFreeSignedPart2_part_iff]
      simp
    have hx := hinj (posMemPmSet 0) (negMemPmSet 1)
      (by rw [val_posMemPmSet]; decide) (by rw [val_negMemPmSet]; decide) hp
    simp [Subtype.ext_iff] at hx

private theorem part_eq_of_blocks_eq {n : ℕ} {P : SignedSetPartition n} {x y : pmSet n} :
    P.part x = P.part y ↔ y ∈ P.part x :=
  ⟨fun h ↦ h ▸ P.mem_part (Finset.mem_univ y),
    fun hy ↦ (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ x)) hy).symm⟩

private theorem iff_of_four_class {α : Type*} {r₁ r₂ : α → α → Prop}
    (a b c d : α) (hx : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d)
    (hab : r₁ a b ↔ r₂ a b) (hac : r₁ a c ↔ r₂ a c) (had : r₁ a d ↔ r₂ a d)
    (hbc : r₁ b c ↔ r₂ b c) (hbd : r₁ b d ↔ r₂ b d) (hcd : r₁ c d ↔ r₂ c d)
    (hrefl₁ : ∀ x, r₁ x x) (hsym₁ : ∀ {x y}, r₁ x y → r₁ y x)
    (hrefl₂ : ∀ x, r₂ x x) (hsym₂ : ∀ {x y}, r₂ x y → r₂ y x) :
    ∀ x y, r₁ x y ↔ r₂ x y := by
  have sym : ∀ {u v}, (r₁ u v ↔ r₂ u v) → (r₁ v u ↔ r₂ v u) := fun h ↦
    ⟨fun hvu ↦ hsym₂ (h.mp (hsym₁ hvu)), fun hvu ↦ hsym₁ (h.mpr (hsym₂ hvu))⟩
  intro x y
  rcases hx x with rfl | rfl | rfl | rfl <;> rcases hx y with rfl | rfl | rfl | rfl
  · exact iff_of_true (hrefl₁ _) (hrefl₂ _)
  · exact hab
  · exact hac
  · exact had
  · exact sym hab
  · exact iff_of_true (hrefl₁ _) (hrefl₂ _)
  · exact hbc
  · exact hbd
  · exact sym hac
  · exact sym hbc
  · exact iff_of_true (hrefl₁ _) (hrefl₂ _)
  · exact hcd
  · exact sym had
  · exact sym hbd
  · exact sym hcd
  · exact iff_of_true (hrefl₁ _) (hrefl₂ _)

/-- At $(n, k, r) = (2, 1, 2)$, `literalTypeBRStirlingSecond 2 1 2 = 3` whereas
`typeBRStirlingSecond 2 1 2 = 0`, witnessed by `{{1, -1}, {2}, {-2}}`, `{{1}, {-1}, {2, -2}}`,
and `examZeroBlockFreeSignedPart2`. -/
theorem literalTypeBRStirlingSecond_2_1_2 :
    literalTypeBRStirlingSecond 2 1 2 = 3 ∧
      literalTypeBRStirlingSecond 2 1 2 ≠ typeBRStirlingSecond 2 1 2 := by
  let g1 : pmSet 2 → ℤ := fun x ↦ if x.1.natAbs = 1 then 0 else x.1
  let g3 : pmSet 2 → ℤ := fun x ↦ if x.1.natAbs = 2 then 0 else x.1
  have hg1 : ∀ x : pmSet 2, g1 (pmNeg x) = -g1 x := fun x ↦ by
    rcases pmSet2_cases x with rfl | rfl | rfl | rfl <;> simp [g1]
  have hg3 : ∀ x : pmSet 2, g3 (pmNeg x) = -g3 x := fun x ↦ by
    rcases pmSet2_cases x with rfl | rfl | rfl | rfl <;> simp [g3]
  let P1 : SignedSetPartition 2 := signedPartOfOddFun g1 hg1
  let P2 : SignedSetPartition 2 := examZeroBlockFreeSignedPart2
  let P3 : SignedSetPartition 2 := signedPartOfOddFun g3 hg3
  have hp1 : #P1.parts = 3 := by
    change #(signedPartOfOddFun g1 hg1).parts = 3
    rw [card_parts_signedPartOfOddFun]
    have himg : Finset.univ.image g1 = {0, 2, -2} := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, rfl⟩
        rcases pmSet2_cases x with rfl | rfl | rfl | rfl <;> simp [g1]
      · rintro (rfl | rfl | rfl)
        · exact ⟨posMemPmSet 0, by simp [g1]⟩
        · exact ⟨posMemPmSet 1, by simp [g1]⟩
        · exact ⟨negMemPmSet 1, by simp [g1]⟩
    rw [himg]
    decide
  have hp3 : #P3.parts = 3 := by
    change #(signedPartOfOddFun g3 hg3).parts = 3
    rw [card_parts_signedPartOfOddFun]
    have himg : Finset.univ.image g3 = {0, 1, -1} := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, rfl⟩
        rcases pmSet2_cases x with rfl | rfl | rfl | rfl <;> simp [g3]
      · rintro (rfl | rfl | rfl)
        · exact ⟨posMemPmSet 1, by simp [g3]⟩
        · exact ⟨posMemPmSet 0, by simp [g3]⟩
        · exact ⟨negMemPmSet 0, by simp [g3]⟩
    rw [himg]
    decide
  have hP1_rep : #P1.repNonzeroBlocks = 1 := by
    rw [P1.card_repNonzeroBlocks, hp1]
  have hP3_rep : #P3.repNonzeroBlocks = 1 := by
    rw [P3.card_repNonzeroBlocks, hp3]
  have hP1_lit : LiteralIsRDistinguished 2 P1 := by
    intro i j _ _ h
    change (signedPartOfOddFun g1 hg1).part _ = (signedPartOfOddFun g1 hg1).part _ at h
    rw [signedPartOfOddFun_part_eq_iff] at h
    fin_cases i <;> fin_cases j
    · rfl
    · simp [g1] at h
    · simp [g1] at h
    · rfl
  have hP3_lit : LiteralIsRDistinguished 2 P3 := by
    intro i j _ _ h
    change (signedPartOfOddFun g3 hg3).part _ = (signedPartOfOddFun g3 hg3).part _ at h
    rw [signedPartOfOddFun_part_eq_iff] at h
    fin_cases i <;> fin_cases j
    · rfl
    · simp [g3] at h
    · simp [g3] at h
    · rfl
  have h12 : P1 ≠ P2 := by
    intro h
    have heq := congrArg (fun P : SignedSetPartition 2 ↦
      P.part (posMemPmSet 0) = P.part (negMemPmSet 0)) h
    have hL : P1.part (posMemPmSet 0) = P1.part (negMemPmSet 0) := by
      change (signedPartOfOddFun g1 hg1).part _ = (signedPartOfOddFun g1 hg1).part _
      rw [signedPartOfOddFun_part_eq_iff]
      simp [g1]
    have hR : P2.part (posMemPmSet 0) = P2.part (negMemPmSet 0) := heq ▸ hL
    change examZeroBlockFreeSignedPart2.part _ = examZeroBlockFreeSignedPart2.part _ at hR
    rw [examZeroBlockFreeSignedPart2_part_iff] at hR
    simp [Subtype.ext_iff] at hR
  have h13 : P1 ≠ P3 := by
    intro h
    have heq := congrArg (fun P : SignedSetPartition 2 ↦
      P.part (posMemPmSet 0) = P.part (negMemPmSet 0)) h
    have hL : P1.part (posMemPmSet 0) = P1.part (negMemPmSet 0) := by
      change (signedPartOfOddFun g1 hg1).part _ = (signedPartOfOddFun g1 hg1).part _
      rw [signedPartOfOddFun_part_eq_iff]
      simp [g1]
    have hR : P3.part (posMemPmSet 0) = P3.part (negMemPmSet 0) := heq ▸ hL
    change (signedPartOfOddFun g3 hg3).part _ = (signedPartOfOddFun g3 hg3).part _ at hR
    rw [signedPartOfOddFun_part_eq_iff] at hR
    simp [g3] at hR
  have h23 : P2 ≠ P3 := by
    intro h
    have heq := congrArg (fun P : SignedSetPartition 2 ↦
      P.part (posMemPmSet 0) = P.part (negMemPmSet 1)) h
    have hL : P2.part (posMemPmSet 0) = P2.part (negMemPmSet 1) := by
      change examZeroBlockFreeSignedPart2.part _ = examZeroBlockFreeSignedPart2.part _
      rw [examZeroBlockFreeSignedPart2_part_iff]
      simp
    have hR : P3.part (posMemPmSet 0) = P3.part (negMemPmSet 1) := heq ▸ hL
    change (signedPartOfOddFun g3 hg3).part _ = (signedPartOfOddFun g3 hg3).part _ at hR
    rw [signedPartOfOddFun_part_eq_iff] at hR
    simp [g3] at hR
  have hclass : ∀ P : SignedSetPartition 2,
      #P.repNonzeroBlocks = 1 → LiteralIsRDistinguished 2 P → P = P1 ∨ P = P2 ∨ P = P3 := by
    intro P hrep hlit
    have hp01 : P.part (posMemPmSet 0) ≠ P.part (posMemPmSet 1) := fun h ↦ by
      have := hlit 0 1 (by decide) (by decide) h
      contradiction
    have hpart_neg : ∀ x y : pmSet 2,
        P.part x = P.part y ↔ P.part (pmNeg x) = P.part (pmNeg y) := by
      intro x y
      refine ⟨fun h ↦ by rw [P.part_pmNeg, P.part_pmNeg, h], fun h ↦ ?_⟩
      have h' := congrArg negPmBlock h
      rw [P.part_pmNeg, P.part_pmNeg, negPmBlock_negPmBlock, negPmBlock_negPmBlock] at h'
      exact h'
    have heq_of_rel : ∀ Q : SignedSetPartition 2,
        (∀ x y : pmSet 2, P.part x = P.part y ↔ Q.part x = Q.part y) → P = Q := by
      intro Q hrel
      apply SignedSetPartition.ext_of_part
      intro x
      ext y
      rw [← part_eq_of_blocks_eq, ← part_eq_of_blocks_eq, hrel]
    by_cases hn0 : P.part (posMemPmSet 0) = P.part (negMemPmSet 0)
    · have hz0 : negPmBlock (P.part (posMemPmSet 0)) = P.part (posMemPmSet 0) := by
        rw [← P.part_pmNeg, pmNeg_posMemPmSet, hn0]
      have hp0n1 : P.part (posMemPmSet 0) ≠ P.part (negMemPmSet 1) := fun h ↦ hp01 (by
        have h' := (hpart_neg (posMemPmSet 0) (negMemPmSet 1)).mp h
        rw [pmNeg_posMemPmSet, pmNeg_negMemPmSet] at h'
        exact hn0.trans h')
      have hp1n1 : P.part (posMemPmSet 1) ≠ P.part (negMemPmSet 1) := fun h ↦ by
        have hz1 : negPmBlock (P.part (posMemPmSet 1)) = P.part (posMemPmSet 1) := by
          rw [← P.part_pmNeg, pmNeg_posMemPmSet, h]
        exact hp01 (P.zero_block_unique (P.part_mem.mpr (Finset.mem_univ _)) hz0
          (P.part_mem.mpr (Finset.mem_univ _)) hz1)
      have hn0p1 : P.part (negMemPmSet 0) ≠ P.part (posMemPmSet 1) := fun h ↦ hp01 (hn0.trans h)
      have hn0n1 : P.part (negMemPmSet 0) ≠ P.part (negMemPmSet 1) := fun h ↦ hp0n1 (hn0.trans h)
      left
      apply heq_of_rel P1
      refine iff_of_four_class (posMemPmSet 0) (negMemPmSet 0) (posMemPmSet 1) (negMemPmSet 1)
        pmSet2_cases ?_ ?_ ?_ ?_ ?_ ?_ (fun _ ↦ rfl) Eq.symm (fun _ ↦ rfl) Eq.symm
      · change _ ↔ (signedPartOfOddFun g1 hg1).part _ = (signedPartOfOddFun g1 hg1).part _
        rw [signedPartOfOddFun_part_eq_iff]; exact iff_of_true hn0 (by simp [g1])
      · change _ ↔ (signedPartOfOddFun g1 hg1).part _ = (signedPartOfOddFun g1 hg1).part _
        rw [signedPartOfOddFun_part_eq_iff]; exact iff_of_false hp01 (by simp [g1])
      · change _ ↔ (signedPartOfOddFun g1 hg1).part _ = (signedPartOfOddFun g1 hg1).part _
        rw [signedPartOfOddFun_part_eq_iff]; exact iff_of_false hp0n1 (by simp [g1])
      · change _ ↔ (signedPartOfOddFun g1 hg1).part _ = (signedPartOfOddFun g1 hg1).part _
        rw [signedPartOfOddFun_part_eq_iff]; exact iff_of_false hn0p1 (by simp [g1])
      · change _ ↔ (signedPartOfOddFun g1 hg1).part _ = (signedPartOfOddFun g1 hg1).part _
        rw [signedPartOfOddFun_part_eq_iff]; exact iff_of_false hn0n1 (by simp [g1])
      · change _ ↔ (signedPartOfOddFun g1 hg1).part _ = (signedPartOfOddFun g1 hg1).part _
        rw [signedPartOfOddFun_part_eq_iff]; exact iff_of_false hp1n1 (by simp [g1])
    · by_cases hn1 : P.part (posMemPmSet 0) = P.part (negMemPmSet 1)
      · have hn0p1 : P.part (negMemPmSet 0) = P.part (posMemPmSet 1) := by
          have h' := (hpart_neg (posMemPmSet 0) (negMemPmSet 1)).mp hn1
          rw [pmNeg_posMemPmSet, pmNeg_negMemPmSet] at h'
          exact h'
        have hp1n1 : P.part (posMemPmSet 1) ≠ P.part (negMemPmSet 1) := fun h ↦
          hp01 (hn1.trans h.symm)
        have hn0n1 : P.part (negMemPmSet 0) ≠ P.part (negMemPmSet 1) := fun h ↦
          hn0 (hn1.trans h.symm)
        right; left
        apply heq_of_rel P2
        refine iff_of_four_class (posMemPmSet 0) (negMemPmSet 0) (posMemPmSet 1) (negMemPmSet 1)
          pmSet2_cases ?_ ?_ ?_ ?_ ?_ ?_ (fun _ ↦ rfl) Eq.symm (fun _ ↦ rfl) Eq.symm
        · change _ ↔ examZeroBlockFreeSignedPart2.part _ = examZeroBlockFreeSignedPart2.part _
          rw [examZeroBlockFreeSignedPart2_part_iff]
          exact iff_of_false hn0 (by simp [Subtype.ext_iff])
        · change _ ↔ examZeroBlockFreeSignedPart2.part _ = examZeroBlockFreeSignedPart2.part _
          rw [examZeroBlockFreeSignedPart2_part_iff]
          exact iff_of_false hp01 (by simp [Subtype.ext_iff])
        · change _ ↔ examZeroBlockFreeSignedPart2.part _ = examZeroBlockFreeSignedPart2.part _
          rw [examZeroBlockFreeSignedPart2_part_iff]
          exact iff_of_true hn1 (by simp)
        · change _ ↔ examZeroBlockFreeSignedPart2.part _ = examZeroBlockFreeSignedPart2.part _
          rw [examZeroBlockFreeSignedPart2_part_iff]
          exact iff_of_true hn0p1 (by simp [Subtype.ext_iff])
        · change _ ↔ examZeroBlockFreeSignedPart2.part _ = examZeroBlockFreeSignedPart2.part _
          rw [examZeroBlockFreeSignedPart2_part_iff]
          exact iff_of_false hn0n1 (by simp [Subtype.ext_iff])
        · change _ ↔ examZeroBlockFreeSignedPart2.part _ = examZeroBlockFreeSignedPart2.part _
          rw [examZeroBlockFreeSignedPart2_part_iff]
          exact iff_of_false hp1n1 (by simp [Subtype.ext_iff])
      · have hn0p1 : P.part (negMemPmSet 0) ≠ P.part (posMemPmSet 1) := fun h ↦ hn1 (by
          have h' := (hpart_neg (negMemPmSet 0) (posMemPmSet 1)).mp h
          rw [pmNeg_negMemPmSet, pmNeg_posMemPmSet] at h'
          exact h')
        have hn0n1 : P.part (negMemPmSet 0) ≠ P.part (negMemPmSet 1) := fun h ↦ hp01 (by
          have h' := (hpart_neg (negMemPmSet 0) (negMemPmSet 1)).mp h
          rw [pmNeg_negMemPmSet, pmNeg_negMemPmSet] at h'
          exact h')
        have hp1n1 : P.part (posMemPmSet 1) = P.part (negMemPmSet 1) := by
          by_contra hne
          have hsub : {P.part (posMemPmSet 0), P.part (negMemPmSet 0), P.part (posMemPmSet 1),
              P.part (negMemPmSet 1)} ⊆ P.parts := by
            intro B hB
            simp only [Finset.mem_insert, Finset.mem_singleton] at hB
            rcases hB with rfl | rfl | rfl | rfl <;> exact P.part_mem.mpr (Finset.mem_univ _)
          have hcard4 : #{P.part (posMemPmSet 0), P.part (negMemPmSet 0),
              P.part (posMemPmSet 1), P.part (negMemPmSet 1)} = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_pair hne]
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hn0p1, hn0n1⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hn0, hp01, hn1⟩
          have hle := Finset.card_le_card hsub
          rw [hcard4] at hle
          have hrc := P.card_repNonzeroBlocks
          omega
        right; right
        apply heq_of_rel P3
        refine iff_of_four_class (posMemPmSet 0) (negMemPmSet 0) (posMemPmSet 1) (negMemPmSet 1)
          pmSet2_cases ?_ ?_ ?_ ?_ ?_ ?_ (fun _ ↦ rfl) Eq.symm (fun _ ↦ rfl) Eq.symm
        · change _ ↔ (signedPartOfOddFun g3 hg3).part _ = (signedPartOfOddFun g3 hg3).part _
          rw [signedPartOfOddFun_part_eq_iff]; exact iff_of_false hn0 (by simp [g3])
        · change _ ↔ (signedPartOfOddFun g3 hg3).part _ = (signedPartOfOddFun g3 hg3).part _
          rw [signedPartOfOddFun_part_eq_iff]; exact iff_of_false hp01 (by simp [g3])
        · change _ ↔ (signedPartOfOddFun g3 hg3).part _ = (signedPartOfOddFun g3 hg3).part _
          rw [signedPartOfOddFun_part_eq_iff]; exact iff_of_false hn1 (by simp [g3])
        · change _ ↔ (signedPartOfOddFun g3 hg3).part _ = (signedPartOfOddFun g3 hg3).part _
          rw [signedPartOfOddFun_part_eq_iff]; exact iff_of_false hn0p1 (by simp [g3])
        · change _ ↔ (signedPartOfOddFun g3 hg3).part _ = (signedPartOfOddFun g3 hg3).part _
          rw [signedPartOfOddFun_part_eq_iff]; exact iff_of_false hn0n1 (by simp [g3])
        · change _ ↔ (signedPartOfOddFun g3 hg3).part _ = (signedPartOfOddFun g3 hg3).part _
          rw [signedPartOfOddFun_part_eq_iff]; exact iff_of_true hp1n1 (by simp [g3])
  have hset : (Finset.univ.filter fun P : SignedSetPartition 2 ↦
      #P.repNonzeroBlocks = 1 ∧ LiteralIsRDistinguished 2 P) = {P1, P2, P3} := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ ↦ hclass P h1 h2, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨hP1_rep, hP1_lit⟩
    · exact ⟨examZeroBlockFreeSignedPart2_erratum.2.1, examZeroBlockFreeSignedPart2_erratum.1⟩
    · exact ⟨hP3_rep, hP3_lit⟩
  have hcard : #{P1, P2, P3} = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  rw [literalTypeBRStirlingSecond_def, hset, hcard,
    typeBRStirlingSecond_eq_zero (Or.inl (by omega))]
  exact ⟨rfl, by decide⟩

/-! ### Section 3.2 (`\label{def_RGB}`, Eq. `\ref{cond 2b}`, lines 347–350): literal type $B$
RG-words of the second kind -/

/-- Literal reading of Definition `\ref{def_RGB}` (Equation `\ref{cond 2b}`), writing positivity
for `ω i = M + 1` rather than `|ω i| = M + 1`. -/
def LiteralIsTypeBRGWordSecond {n : ℕ} (ω : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, (ω i).natAbs ≤ n) ∧
  ((h0 : 0 < n) → ω ⟨0, h0⟩ = 0 ∨ ω ⟨0, h0⟩ = 1) ∧
  ∀ i : Fin n, 0 < i.val →
    absZeroLE (ω i) (((Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs) : ℕ) + 1 : ℤ) ∧
    (ω i = (((Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs) : ℕ) + 1 : ℤ) → 0 < ω i)

/-- Unfolding equivalence for `LiteralIsTypeBRGWordSecond`. -/
@[simp]
theorem literalIsTypeBRGWordSecond_iff {n : ℕ} {ω : Fin n → ℤ} :
    LiteralIsTypeBRGWordSecond ω ↔
      (∀ i : Fin n, (ω i).natAbs ≤ n) ∧
      ((h0 : 0 < n) → ω ⟨0, h0⟩ = 0 ∨ ω ⟨0, h0⟩ = 1) ∧
      ∀ i : Fin n, 0 < i.val →
        absZeroLE (ω i)
          (((Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs) : ℕ) + 1 : ℤ) ∧
        (ω i = (((Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs) : ℕ) + 1 : ℤ) →
          0 < ω i) := by rfl

/-- Decidability of `LiteralIsTypeBRGWordSecond`. -/
instance instDecidablePredLiteralIsTypeBRGWordSecond {n : ℕ} :
    DecidablePred (@LiteralIsTypeBRGWordSecond n) :=
  fun _ ↦ decidable_of_iff _ literalIsTypeBRGWordSecond_iff.symm

/-- Finite set of words satisfying `LiteralIsTypeBRGWordSecond` with maximum absolute value `k`. -/
def literalTypeBRGWordsSecond (n k : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun ω ↦
    LiteralIsTypeBRGWordSecond ω ∧ typeBRGWordSecondMax ω = k

/-- Definitional unfolding of `literalTypeBRGWordsSecond`. -/
theorem literalTypeBRGWordsSecond_def (n k : ℕ) :
    literalTypeBRGWordsSecond n k =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun ω ↦
        LiteralIsTypeBRGWordSecond ω ∧ typeBRGWordSecondMax ω = k := by rfl

/-- Membership characterization for `literalTypeBRGWordsSecond`. -/
@[simp]
theorem mem_literalTypeBRGWordsSecond {n k : ℕ} {ω : Fin n → ℤ} :
    ω ∈ literalTypeBRGWordsSecond n k ↔
      LiteralIsTypeBRGWordSecond ω ∧ typeBRGWordSecondMax ω = k := by
  simp only [literalTypeBRGWordsSecond, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  exact fun ⟨hω, _⟩ i ↦ by have := hω.1 i; omega

/-- The paper's own non-RG example `(1, 0, -2, 2, 0, -2, -1)` satisfies the literal definition
`LiteralIsTypeBRGWordSecond` while failing `IsTypeBRGWordSecond`. -/
theorem examNonRGWordSecond_literal :
    LiteralIsTypeBRGWordSecond (![1, 0, -2, 2, 0, -2, -1] : Fin 7 → ℤ) ∧
      ¬ IsTypeBRGWordSecond (![1, 0, -2, 2, 0, -2, -1] : Fin 7 → ℤ) :=
  ⟨by decide, not_isTypeBRGWordSecond_example⟩

/-- At $(n, k) = (2, 2)$, `literalTypeBRGWordsSecond` erroneously accepts `![1, -2]` alongside
`![1, 2]`, yielding `#(literalTypeBRGWordsSecond 2 2) = 2 \ne typeBStirlingSecond 2 2`. -/
theorem literalTypeBRGWordsSecond_2_2_ne :
    #(literalTypeBRGWordsSecond 2 2) = 2 ∧
      #(literalTypeBRGWordsSecond 2 2) ≠ typeBStirlingSecond 2 2 := by
  have hset : literalTypeBRGWordsSecond 2 2 = {![1, 2], ![1, -2]} := by
    ext ω
    rw [mem_literalTypeBRGWordsSecond, literalIsTypeBRGWordSecond_iff, typeBRGWordSecondMax_def,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hbnd, h0, hstep⟩, hmax⟩ ↦ ?_, ?_⟩
    · have h0' : ω 0 = 0 ∨ ω 0 = 1 := h0 (by omega)
      have h1_step := (hstep 1 (by decide)).1
      rw [absZeroLE_iff] at h1_step
      have hsup : (Finset.univ.filter (· < (1 : Fin 2))).sup (fun j ↦ (ω j).natAbs) =
          (ω 0).natAbs := by
        have hf : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
        rw [hf, Finset.sup_singleton]
      rw [hsup] at h1_step
      have hmax' : max (ω 0).natAbs (ω 1).natAbs = 2 := by
        have h12 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
        simpa [h12] using hmax
      have hω1_abs : (ω 1).natAbs = 2 := by rcases h0' with h | h <;> rw [h] at hmax' <;> omega
      have hω0 : ω 0 = 1 := by
        rcases h0' with h | h
        · rw [h] at h1_step; omega
        · exact h
      have hω1 : ω 1 = 2 ∨ ω 1 = -2 := by omega
      rcases hω1 with h1 | h1
      · left; funext i; fin_cases i <;> assumption
      · right; funext i; fin_cases i <;> assumption
    · rintro (rfl | rfl) <;> exact ⟨by decide, by decide⟩
  rw [hset, Finset.card_pair (by decide), typeBStirlingSecond_self]
  exact ⟨rfl, by decide⟩

/-! ### Section 4.1 (`\label{definition of RGA}`, lines 478–492): literal type $A$ RG-words of
the first kind -/

/-- Literal reading of Definition `\ref{definition of RGA}`, containing conditions (1)–(3b)
without pairwise injectivity `Function.Injective ω`. -/
def LiteralIsTypeARGWordFirst {n : ℕ} (ω : Fin n → ℕ × ℕ) : Prop :=
  (∀ t : Fin n, 1 ≤ (ω t).1 ∧ (ω t).1 ≤ n ∧ 1 ≤ (ω t).2 ∧ (ω t).2 ≤ n) ∧
  (∀ h0 : 0 < n, ω ⟨0, h0⟩ = (1, 1)) ∧
  (∀ t : Fin n, 0 < t.val →
    (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1) ∧
  (∀ t : Fin n, 0 < t.val →
    (ω t).1 = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1 → (ω t).2 = 1) ∧
  (∀ t : Fin n, 0 < t.val →
    (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) →
      ∃ s : Fin n, ω s = ((ω t).1, (ω t).2 - 1))

/-- Unfolding equivalence for `LiteralIsTypeARGWordFirst`. -/
@[simp]
theorem literalIsTypeARGWordFirst_iff {n : ℕ} {ω : Fin n → ℕ × ℕ} :
    LiteralIsTypeARGWordFirst ω ↔
      (∀ t : Fin n, 1 ≤ (ω t).1 ∧ (ω t).1 ≤ n ∧ 1 ≤ (ω t).2 ∧ (ω t).2 ≤ n) ∧
      (∀ h0 : 0 < n, ω ⟨0, h0⟩ = (1, 1)) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1 = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1 → (ω t).2 = 1) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) →
          ∃ s : Fin n, ω s = ((ω t).1, (ω t).2 - 1)) := by rfl

/-- Decidability of `LiteralIsTypeARGWordFirst`. -/
instance instDecidablePredLiteralIsTypeARGWordFirst {n : ℕ} :
    DecidablePred (@LiteralIsTypeARGWordFirst n) :=
  fun ω ↦ decidable_of_iff
    ((∀ t : Fin n, 1 ≤ (ω t).1 ∧ (ω t).1 ≤ n ∧ 1 ≤ (ω t).2 ∧ (ω t).2 ≤ n) ∧
      (if h0 : 0 < n then ω ⟨0, h0⟩ = (1, 1) else True) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1 = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) + 1 → (ω t).2 = 1) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1 ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1) →
          ∃ s : Fin n, ω s = ((ω t).1, (ω t).2 - 1)))
    (by
      rw [literalIsTypeARGWordFirst_iff]
      refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
      by_cases h0 : 0 < n <;> simp [h0])

/-- Finite set of words satisfying `LiteralIsTypeARGWordFirst` with maximum first coordinate `k`. -/
def literalTypeARGWordsFirst (n k : ℕ) : Finset (Fin n → ℕ × ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun ω ↦
    LiteralIsTypeARGWordFirst ω ∧ typeARGWordFirstMax ω = k

/-- Definitional unfolding of `literalTypeARGWordsFirst`. -/
theorem literalTypeARGWordsFirst_def (n k : ℕ) :
    literalTypeARGWordsFirst n k =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun ω ↦
        LiteralIsTypeARGWordFirst ω ∧ typeARGWordFirstMax ω = k := by rfl

/-- Membership characterization for `literalTypeARGWordsFirst`. -/
@[simp]
theorem mem_literalTypeARGWordsFirst {n k : ℕ} {ω : Fin n → ℕ × ℕ} :
    ω ∈ literalTypeARGWordsFirst n k ↔
      LiteralIsTypeARGWordFirst ω ∧ typeARGWordFirstMax ω = k := by
  simp only [literalTypeARGWordsFirst, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product,
    Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨hω, -⟩ t
  obtain ⟨h1, h2, h3, h4⟩ := hω.1 t
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-- The non-injective word `![(1, 1), (1, 2), (1, 2)]` belongs to `literalTypeARGWordsFirst 3 1`
but not to `typeARGWordsFirst 3 1`. -/
theorem literalTypeARGWordFirst_3_1_not_inj :
    (![(1, 1), (1, 2), (1, 2)] : Fin 3 → ℕ × ℕ) ∈ literalTypeARGWordsFirst 3 1 ∧
      (![(1, 1), (1, 2), (1, 2)] : Fin 3 → ℕ × ℕ) ∉ typeARGWordsFirst 3 1 := by
  rw [mem_literalTypeARGWordsFirst, mem_typeARGWordsFirst, typeARGWordFirstMax_def]
  decide

/-- At $(n, k) = (3, 1)$, `#(literalTypeARGWordsFirst 3 1) = 3 \ne Nat.stirlingFirst 3 1`
(= `2`). -/
theorem literalTypeARGWordsFirst_3_1_ne :
    #(literalTypeARGWordsFirst 3 1) = 3 ∧
      #(literalTypeARGWordsFirst 3 1) ≠ Nat.stirlingFirst 3 1 := by
  let w1 : Fin 3 → ℕ × ℕ := ![(1, 1), (1, 2), (1, 3)]
  let w2 : Fin 3 → ℕ × ℕ := ![(1, 1), (1, 3), (1, 2)]
  let w3 : Fin 3 → ℕ × ℕ := ![(1, 1), (1, 2), (1, 2)]
  have hset : literalTypeARGWordsFirst 3 1 = {w1, w2, w3} := by
    ext ω
    rw [mem_literalTypeARGWordsFirst, literalIsTypeARGWordFirst_iff, typeARGWordFirstMax_def,
      Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hbnd, h0, _, _, hpred⟩, hmax⟩ ↦ ?_, ?_⟩
    · have hle_one : ∀ t : Fin 3, (ω t).1 ≤ 1 := fun t ↦
        hmax ▸ Finset.le_sup (f := fun s : Fin 3 ↦ (ω s).1) (Finset.mem_univ t)
      have hfst : ∀ t : Fin 3, (ω t).1 = 1 := fun t ↦ le_antisymm (hle_one t) (hbnd t).1
      have hω0 : ω 0 = (1, 1) := h0 (by omega)
      have hp1 : ∃ s : Fin 3, ω s = (1, (ω 1).2 - 1) := by
        have hs1 := hpred 1 (by decide) (by
          have hf : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
          rw [hf, Finset.sup_singleton, hfst 0, hfst 1])
        rwa [hfst 1] at hs1
      have hp2 : ∃ s : Fin 3, ω s = (1, (ω 2).2 - 1) := by
        have hs2 := hpred 2 (by decide) (by
          have hf : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by decide
          rw [hf, Finset.sup_insert, Finset.sup_singleton, hfst 0, hfst 1, hfst 2]
          decide)
        rwa [hfst 2] at hs2
      have hs1_ne0 : (ω 1).2 - 1 ≠ 0 := by
        rcases hp1 with ⟨s, hs⟩
        have := (hbnd s).2.2.1
        rw [hs] at this
        exact Nat.ne_of_gt this
      have hs2_ne0 : (ω 2).2 - 1 ≠ 0 := by
        rcases hp2 with ⟨s, hs⟩
        have := (hbnd s).2.2.1
        rw [hs] at this
        exact Nat.ne_of_gt this
      have hb1 := (hbnd 1).2.2
      have hb2 := (hbnd 2).2.2
      have h1 : (ω 1).2 = 2 ∨ (ω 1).2 = 3 := by omega
      have h2 : (ω 2).2 = 2 ∨ (ω 2).2 = 3 := by omega
      rcases h1 with h1v | h1v
      · rcases h2 with h2v | h2v
        · right; right; funext i; fin_cases i
          · exact hω0
          · exact Prod.ext (hfst 1) h1v
          · exact Prod.ext (hfst 2) h2v
        · left; funext i; fin_cases i
          · exact hω0
          · exact Prod.ext (hfst 1) h1v
          · exact Prod.ext (hfst 2) h2v
      · rcases h2 with h2v | h2v
        · right; left; funext i; fin_cases i
          · exact hω0
          · exact Prod.ext (hfst 1) h1v
          · exact Prod.ext (hfst 2) h2v
        · exfalso
          rcases hp1 with ⟨s, hs⟩
          have hs012 : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
          rcases hs012 with rfl | rfl | rfl
          · have hsnd := congrArg Prod.snd hs; simp [hω0, h1v] at hsnd
          · have hsnd := congrArg Prod.snd hs; simp [h1v] at hsnd
          · have hsnd := congrArg Prod.snd hs; simp [h1v, h2v] at hsnd
    · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, by decide⟩
  have hcard : #{w1, w2, w3} = 3 := by
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have hst : Nat.stirlingFirst 3 1 = 2 := by decide
  rw [hset, hcard, hst]
  exact ⟨rfl, by decide⟩

/-! ### Section 4.2.1 (`\label{def_RGB_kind1}`, lines 643–658 and 683): literal type $B$
RG-words of the first kind -/

/-- Literal reading of Definition `\ref{def_RGB_kind1}`: writes `(ω t).2 - 1` and
`-((ω t).2 - 1)` instead of `|(ω t).2| - 1` and omits injectivity of `t ↦ (|i_t|, |j_t|)`. -/
def LiteralIsTypeBRGWordFirst {n : ℕ} (ω : Fin n → ℤ × ℤ) : Prop :=
  (∀ t : Fin n,
    1 ≤ (ω t).1.natAbs ∧ (ω t).1.natAbs ≤ n ∧ 1 ≤ (ω t).2.natAbs ∧ (ω t).2.natAbs ≤ n) ∧
  ((h0 : 0 < n) → ω ⟨0, h0⟩ = (1, 1) ∨ ω ⟨0, h0⟩ = (-1, 1)) ∧
  (∀ t : Fin n, 0 < t.val →
    (ω t).1.natAbs ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1) ∧
  (∀ t : Fin n, 0 < t.val →
    (ω t).1.natAbs = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1 →
      (ω t).2 = 1) ∧
  (∀ t : Fin n, 0 < t.val →
    (ω t).1.natAbs ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) →
      ∃ s : Fin n, ω s = ((ω t).1, (ω t).2 - 1) ∨ ω s = ((ω t).1, -((ω t).2 - 1)))

/-- Unfolding equivalence for `LiteralIsTypeBRGWordFirst`. -/
@[simp]
theorem literalIsTypeBRGWordFirst_iff {n : ℕ} {ω : Fin n → ℤ × ℤ} :
    LiteralIsTypeBRGWordFirst ω ↔
      (∀ t : Fin n,
        1 ≤ (ω t).1.natAbs ∧ (ω t).1.natAbs ≤ n ∧ 1 ≤ (ω t).2.natAbs ∧ (ω t).2.natAbs ≤ n) ∧
      ((h0 : 0 < n) → ω ⟨0, h0⟩ = (1, 1) ∨ ω ⟨0, h0⟩ = (-1, 1)) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1.natAbs ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1.natAbs = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1 →
          (ω t).2 = 1) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1.natAbs ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) →
          ∃ s : Fin n,
            ω s = ((ω t).1, (ω t).2 - 1) ∨ ω s = ((ω t).1, -((ω t).2 - 1))) := by rfl

/-- Decidability of `LiteralIsTypeBRGWordFirst`. -/
instance instDecidablePredLiteralIsTypeBRGWordFirst {n : ℕ} :
    DecidablePred (@LiteralIsTypeBRGWordFirst n) := fun ω ↦
  let P :=
    (∀ t : Fin n,
      1 ≤ (ω t).1.natAbs ∧ (ω t).1.natAbs ≤ n ∧ 1 ≤ (ω t).2.natAbs ∧ (ω t).2.natAbs ≤ n) ∧
    (if h0 : 0 < n then ω ⟨0, h0⟩ = (1, 1) ∨ ω ⟨0, h0⟩ = (-1, 1) else True) ∧
    (∀ t : Fin n, 0 < t.val →
      (ω t).1.natAbs ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1) ∧
    (∀ t : Fin n, 0 < t.val →
      (ω t).1.natAbs = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1 →
        (ω t).2 = 1) ∧
    (∀ t : Fin n, 0 < t.val →
      (ω t).1.natAbs ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) →
        ∃ s : Fin n, ω s = ((ω t).1, (ω t).2 - 1) ∨ ω s = ((ω t).1, -((ω t).2 - 1)))
  decidable_of_iff P (by
    simp only [P, literalIsTypeBRGWordFirst_iff]
    by_cases h0 : 0 < n <;> simp [h0])

/-- Finite set of words satisfying `LiteralIsTypeBRGWordFirst` with `k` negative cycle labels. -/
def literalTypeBRGWordsFirst (n k : ℕ) : Finset (Fin n → ℤ × ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ pmSet n ×ˢ pmSet n).filter fun ω ↦
    LiteralIsTypeBRGWordFirst ω ∧ typeBRGWordFirstNegLabels ω = k

/-- Definitional unfolding of `literalTypeBRGWordsFirst`. -/
theorem literalTypeBRGWordsFirst_def (n k : ℕ) :
    literalTypeBRGWordsFirst n k =
      (Fintype.piFinset fun _ : Fin n ↦ pmSet n ×ˢ pmSet n).filter fun ω ↦
        LiteralIsTypeBRGWordFirst ω ∧ typeBRGWordFirstNegLabels ω = k := by rfl

/-- Membership characterization for `literalTypeBRGWordsFirst`. -/
@[simp]
theorem mem_literalTypeBRGWordsFirst {n k : ℕ} {ω : Fin n → ℤ × ℤ} :
    ω ∈ literalTypeBRGWordsFirst n k ↔
      LiteralIsTypeBRGWordFirst ω ∧ typeBRGWordFirstNegLabels ω = k := by
  simp only [literalTypeBRGWordsFirst, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product,
    mem_pmSet, and_iff_right_iff_imp]
  rintro ⟨hω, -⟩ t
  have hb := hω.1 t
  refine ⟨⟨?_, hb.2.1⟩, ⟨?_, hb.2.2.2⟩⟩ <;> omega

/-- False negative of `LiteralIsTypeBRGWordFirst`: `![(1, 1), (1, -2)]` is a valid RG-word of
type $B$ of the first kind but fails the literal condition `(3b)`. -/
theorem literalIsTypeBRGWordFirst_false_neg_small :
    IsTypeBRGWordFirst (![(1, 1), (1, -2)] : Fin 2 → ℤ × ℤ) ∧
      ¬ LiteralIsTypeBRGWordFirst (![(1, 1), (1, -2)] : Fin 2 → ℤ × ℤ) := by
  decide

/-- False negative on the paper's split-cycle $B_9$ example (`examRG1SplitPerm`): `phiB` yields a
valid RG-word that fails the literal condition `(3b)`. -/
theorem literalIsTypeBRGWordFirst_false_neg_split :
    IsTypeBRGWordFirst (phiB examRG1SplitPerm) ∧
      ¬ LiteralIsTypeBRGWordFirst (phiB examRG1SplitPerm) :=
  ⟨isTypeBRGWordFirst_phiB _, by rw [phiB_examRG1SplitPerm]; decide⟩

/-- False negative on the non-split $B_9$ example (`examRG1NonSplitPerm`): `phiB` yields a valid
RG-word that fails the literal condition `(3b)`. -/
theorem literalIsTypeBRGWordFirst_false_neg_nonSplit :
    IsTypeBRGWordFirst (phiB examRG1NonSplitPerm) ∧
      ¬ LiteralIsTypeBRGWordFirst (phiB examRG1NonSplitPerm) :=
  ⟨isTypeBRGWordFirst_phiB _, by rw [phiB_examRG1NonSplitPerm]; decide⟩

/-- False positive of `LiteralIsTypeBRGWordFirst`: `![(1, 1), (1, 2), (1, 2)]` satisfies the
literal conditions while failing injectivity in `IsTypeBRGWordFirst`. -/
theorem literalIsTypeBRGWordFirst_false_pos_nonInj :
    LiteralIsTypeBRGWordFirst (![(1, 1), (1, 2), (1, 2)] : Fin 3 → ℤ × ℤ) ∧
      ¬ IsTypeBRGWordFirst (![(1, 1), (1, 2), (1, 2)] : Fin 3 → ℤ × ℤ) := by
  decide

private theorem isTypeBRGWordFirst_of_literal_two {ω : Fin 2 → ℤ × ℤ}
    (hω : LiteralIsTypeBRGWordFirst ω) : IsTypeBRGWordFirst ω := by
  rcases hω with ⟨hbnd, h0, hle, hnew, hpred⟩
  have h0' : ω 0 = (1, 1) ∨ ω 0 = (-1, 1) := h0 (by decide)
  have h0abs1 : (ω 0).1.natAbs = 1 := by rcases h0' with h | h <;> simp [h]
  have h0snd : (ω 0).2 = 1 := by rcases h0' with h | h <;> simp [h]
  have hsup1 : (Finset.univ.filter (· < (1 : Fin 2))).sup (fun s ↦ (ω s).1.natAbs) = 1 := by
    have hf : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
    rw [hf, Finset.sup_singleton, h0abs1]
  have h1b := hbnd 1
  have hdiff : ((ω 0).1.natAbs, (ω 0).2.natAbs) ≠ ((ω 1).1.natAbs, (ω 1).2.natAbs) := by
    rcases (by omega : (ω 1).1.natAbs = 1 ∨ (ω 1).1.natAbs = 2) with ha1 | ha2
    · have hp := hpred 1 (by decide) (by rw [hsup1, ha1])
      rcases hp with ⟨s, hs | hs⟩ <;>
        (have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
         rcases hs01 with rfl | rfl
         · have := congrArg Prod.snd hs; dsimp only at this; rw [h0snd] at this
           have h12 : (ω 1).2 = 2 := by omega
           simp [h0snd, h12]
         · have := congrArg Prod.snd hs; dsimp only at this; omega)
    · simp [h0abs1, ha2]
  rw [isTypeBRGWordFirst_iff]
  refine ⟨hbnd, ?_, h0, hle, hnew, ?_⟩
  · intro s t hst
    have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    have ht01 : t = 0 ∨ t = 1 := by fin_cases t <;> simp
    rcases hs01 with rfl | rfl <;> rcases ht01 with rfl | rfl
    · rfl
    · exact absurd hst hdiff
    · exact absurd hst.symm hdiff
    · rfl
  · intro t ht htle
    have ht1 : t = 1 := Fin.ext (by have := t.2; omega)
    subst ht1
    have h1a : (ω 1).1.natAbs = 1 := by rw [hsup1] at htle; omega
    rcases hpred 1 (by decide) (by rw [hsup1, h1a]) with ⟨s, hs | hs⟩
    · have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
      rcases hs01 with rfl | rfl
      · have hsnd := congrArg Prod.snd hs; dsimp only at hsnd; rw [h0snd] at hsnd
        have h12 : (ω 1).2 = 2 := by omega
        exact ⟨0, Or.inl (by simpa [h12] using hs)⟩
      · have hsnd := congrArg Prod.snd hs; dsimp only at hsnd; omega
    · have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
      rcases hs01 with rfl | rfl
      · have hsnd := congrArg Prod.snd hs; dsimp only at hsnd; rw [h0snd] at hsnd
        have h12 : (ω 1).2 = 2 := by omega
        exact ⟨0, Or.inr (by simpa [h12] using hs)⟩
      · have hsnd := congrArg Prod.snd hs; dsimp only at hsnd; omega

/-- At $(n, k) = (2, 0)$, `#(literalTypeBRGWordsFirst 2 0) = 2 \ne typeBStirlingFirst 2 0`
(= `3`), because `![(1, 1), (1, -2)]` is excluded by literal `(3b)`. -/
theorem literalTypeBRGWordsFirst_2_0_ne :
    #(literalTypeBRGWordsFirst 2 0) = 2 ∧
      #(literalTypeBRGWordsFirst 2 0) ≠ typeBStirlingFirst 2 0 := by
  let w1 : Fin 2 → ℤ × ℤ := ![(1, 1), (2, 1)]
  let w2 : Fin 2 → ℤ × ℤ := ![(1, 1), (1, 2)]
  have hset : literalTypeBRGWordsFirst 2 0 = {w1, w2} := by
    ext ω
    rw [mem_literalTypeBRGWordsFirst, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hlit, hneg⟩ ↦ ?_, ?_⟩
    · have hval := isTypeBRGWordFirst_of_literal_two hlit
      rw [hval.typeBRGWordFirstNegLabels_eq_card_filter, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hneg
      rcases hlit with ⟨hbnd, h0, _, hnew, hpred⟩
      have h0' : ω 0 = (1, 1) ∨ ω 0 = (-1, 1) := h0 (by decide)
      have hω0 : ω 0 = (1, 1) := by
        rcases h0' with h | h
        · exact h
        · exfalso
          have hmem := hneg (Finset.mem_univ 0)
          rw [h] at hmem
          simp at hmem
      have hsup1 : (Finset.univ.filter (· < (1 : Fin 2))).sup (fun s ↦ (ω s).1.natAbs) = 1 := by
        have hf : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
        rw [hf, Finset.sup_singleton, hω0]; rfl
      have h1b := hbnd 1
      rcases (by omega : (ω 1).1.natAbs = 1 ∨ (ω 1).1.natAbs = 2) with ha1 | ha2
      · right
        rcases hpred 1 (by decide) (by rw [hsup1, ha1]) with ⟨s, hs | hs⟩ <;>
          (have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
           rcases hs01 with rfl | rfl
           · rw [hω0] at hs
             have hf1 : (ω 1).1 = 1 := (congrArg Prod.fst hs).symm
             have h12 : (ω 1).2 = 2 := by
               have hsnd := congrArg Prod.snd hs; dsimp only at hsnd; omega
             funext i
             have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
             rcases hi01 with rfl | rfl <;> [exact hω0; exact Prod.ext hf1 h12]
           · have hsnd := congrArg Prod.snd hs; dsimp only at hsnd; omega)
      · left
        have h1snd : (ω 1).2 = 1 := hnew 1 (by decide) (by rw [hsup1, ha2])
        have h1pos : 0 < (ω 1).1 := by
          by_contra! hle
          have hlt : (ω 1).1 < 0 := by omega
          have hmem := hneg (Finset.mem_univ 1)
          exact hmem ⟨hlt, h1snd⟩
        have hf1 : (ω 1).1 = 2 := by omega
        funext i
        have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi01 with rfl | rfl <;> [exact hω0; exact Prod.ext hf1 h1snd]
    · rintro (rfl | rfl)
      · exact ⟨by decide, by
          rw [(by decide : IsTypeBRGWordFirst _).typeBRGWordFirstNegLabels_eq_card_filter]
          decide⟩
      · exact ⟨by decide, by
          rw [(by decide : IsTypeBRGWordFirst _).typeBRGWordFirstNegLabels_eq_card_filter]
          decide⟩
  rw [hset, Finset.card_pair (by decide), typeBStirlingFirst_two_zero]
  exact ⟨rfl, by decide⟩

/-- Erratum witness for line 683: at index `t = 6` (`⟨5, _⟩`), `(phiB examRG1SplitPerm 5).1 = -4`
with `|-4| = 4 \ne 6`, whereas cycle $C_4 = (6, -6)$ opens with `t = 6`, not `|i_6| = 4`. -/
theorem phiB_examRG1SplitPerm_sixth_fst_erratum :
    (phiB examRG1SplitPerm ⟨5, by decide⟩).1 = -4 ∧
      (phiB examRG1SplitPerm ⟨5, by decide⟩).1.natAbs ≠ 5 + 1 := by
  rw [phiB_examRG1SplitPerm]
  decide

/-! ### Sections 4.1.3 & 4.2.2 (lines 625 and 930): $n = k = 0, r \ge 1$ boundary conflicts -/

/-- Boundary conflict in `\label{recursion q,r version type A}`: when $r \neq 0$,
$s_q^A(0, 0, r) = 0 \neq \delta_{00} = 1$. -/
theorem qrStirlingFirstA_zero_zero_conflict {A : Type*} [Semiring A] [Nontrivial A] (q : A)
    {r : ℕ} (hr : r ≠ 0) :
    qrStirlingFirstA q 0 0 r = 0 ∧
      qrStirlingFirstA q 0 0 r ≠ (if (0 : ℕ) = 0 then (1 : A) else 0) := by
  rw [qrStirlingFirstA_zero_left_ne q hr]
  exact ⟨rfl, zero_ne_one⟩

/-- Boundary conflict in `\label{recursion q,r version}`: when $r \neq 0$,
$s_q^B(0, 0, r) = 0 \neq \delta_{00} = 1$. -/
theorem qrStirlingFirstB_zero_zero_conflict {A : Type*} [Semiring A] [Nontrivial A] (q : A)
    {r : ℕ} (hr : r ≠ 0) :
    qrStirlingFirstB q 0 0 r = 0 ∧
      qrStirlingFirstB q 0 0 r ≠ (if (0 : ℕ) = 0 then (1 : A) else 0) := by
  rw [qrStirlingFirstB_zero_left_ne q hr]
  exact ⟨rfl, zero_ne_one⟩

/-! ### Section 5.2 (lines 1195 and 1217–1220): Sagan--Swanson $|\sigma|$ misprint and
$\mathrm{inv}(\pi)$ double-counting -/

/-- Misprint witness at line 1195: the fourth entry of `saSwShortWord examRG1NonSplitPerm` is
`-4`, whose absolute value is `4 \ne 3`. -/
theorem saSwShortWord_abs_fourth_entry_erratum :
    (saSwShortWord examRG1NonSplitPerm 3).natAbs = 4 ∧
      (saSwShortWord examRG1NonSplitPerm 3).natAbs ≠ 3 := by
  rw [saSwShortWord_examRG1NonSplitPerm]
  decide

/-- Erratum witness in $B_9$ refuting $\mathrm{inv}(\pi) = 2(p_A + p_B) + (p_C + p_D)$
(`34 \ne 36`). -/
theorem literal_saSwInv_false_B9 :
    saSwInv examRG1NonSplitPerm = 34 ∧
      pA examRG1NonSplitPerm = 11 ∧
      pB examRG1NonSplitPerm = 4 ∧
      pC examRG1NonSplitPerm = 2 ∧
      pD examRG1NonSplitPerm = 4 ∧
      2 * (pA examRG1NonSplitPerm + pB examRG1NonSplitPerm) +
        (pC examRG1NonSplitPerm + pD examRG1NonSplitPerm) = 36 ∧
      saSwInv examRG1NonSplitPerm ≠
        2 * (pA examRG1NonSplitPerm + pB examRG1NonSplitPerm) +
          (pC examRG1NonSplitPerm + pD examRG1NonSplitPerm) := by
  obtain ⟨hA, hB, hC, hD⟩ := saSwParams_examRG1NonSplitPerm
  refine ⟨saSwInv_examRG1NonSplitPerm, hA, hB, hC, hD, ?_, saSwInv_examRG1NonSplitPerm_erratum⟩
  rw [hA, hB, hC, hD]

/-- Minimal erratum witness in $B_2$ refuting $\mathrm{inv}(\pi) = 2(p_A + p_B) + (p_C + p_D)$
(`1 \ne 2`). -/
theorem literal_saSwInv_false_B2 :
    saSwInv examSaSwErratumB2 = 1 ∧
      pA examSaSwErratumB2 = 0 ∧
      pB examSaSwErratumB2 = 0 ∧
      pC examSaSwErratumB2 = 1 ∧
      pD examSaSwErratumB2 = 1 ∧
      2 * (pA examSaSwErratumB2 + pB examSaSwErratumB2) +
        (pC examSaSwErratumB2 + pD examSaSwErratumB2) = 2 ∧
      saSwInv examSaSwErratumB2 ≠
        2 * (pA examSaSwErratumB2 + pB examSaSwErratumB2) +
          (pC examSaSwErratumB2 + pD examSaSwErratumB2) := by
  obtain ⟨_, _, hInv, hA, hB, hC, hD⟩ := saSwParams_examSaSwErratumB2
  refine ⟨hInv, hA, hB, hC, hD, ?_, saSwInv_examSaSwErratumB2_erratum⟩
  rw [hA, hB, hC, hD]

end Papers.arxiv_2401_08365
