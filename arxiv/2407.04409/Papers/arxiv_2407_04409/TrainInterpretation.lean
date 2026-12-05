module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yahia Djemmada, Abdelghani Mehdaoui,
László Németh, and László Szalay, "The Fibonacci-Fubini and Lucas-Fubini numbers",
arXiv:2407.04409 (v1), https://arxiv.org/abs/2407.04409. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.BoardTiling.Counting
public import Papers.arxiv_2407_04409.Defs

/-!
# Combinatorial Train-Loading Interpretation of Fibonacci-Fubini Numbers

This module formalizes the two-stage combinatorial interpretation of the Fibonacci-Fubini triangle
$\mathcal{F}(n, k) = F_{k+1} \genfrac{\{}{\}}{0pt}{}{n}{k}$ and the Fibonacci-Fubini numbers
$\mathcal{F}_n$ from Section 5 of Djemmada, Mehdaoui, Németh, and Szalay (`arXiv:2407.04409v1`):

1. **Sequential box-filling schedules (restricted growth words)**: `IsSequentialBoxFilling` and
   `SequentialBoxFilling n k` model the sequential placement of $n$ labeled items into $k$ labeled
   nonempty boxes so that each new item enters either an already occupied box or the next unused box
   (`isSequentialBoxFilling_iff_step`). The explicit bijection
   `sequentialBoxFillingEquivFinpartition` identifies `SequentialBoxFilling n k` with $k$-block
   unordered partitions `{P : Finpartition (Finset.Icc 1 n) // #P.parts = k}` via ascending-minimum
   block sorting `minSortedBlocks`, yielding `card_sequentialBoxFilling`.
2. **`{1, 2}`-board train layouts and sliding-container loading**: `TrainLayout k` represents a
   $k$-slot train equipped with open single-box slots and $2$-box containers as a `{1, 2}`-board
   tiling of `Finset.Icc 1 k`, counted by $F_{k+1}$ (`card_trainLayout`). Extracting the $2$-box
   container front positions `containerIndices` establishes `trainLayoutEquivNonAdjacentSubset` and
   the sliding-container loading bijection `trainLayoutEquivBandwidthOnePerm` onto bandwidth-one
   permutations of `Fin k`, verified pointwise on open slots and $2$-box containers.
3. **Full train-packing bijection and enumeration**: `PackedTrain n k` and `TotalPackedTrain n`
   biject canonically with fixed-block and arbitrary `FibonacciOrderedPartition n` via
   `packedTrainEquivFibonacciOrderedPartition` and `totalPackedTrainEquivFibonacciOrderedPartition`,
   recovering $\mathcal{F}(n, k)$ and $\mathcal{F}_n = \sum_{k=1}^n \mathcal{F}(n, k)$ for
   $n \ge 1$.
4. **Row evaluations and concrete train-loading witnesses**: explicit verifications of the row and
   sum counts for $1 \le n \le 4$ together with concrete $k = 4$ and $k = 3$ train-loading witnesses
   matching $1|2|4|3$, $2|1|4|3$, and $1|34|2$.

## Main declarations

- `Papers.arxiv_2407_04409.IsSequentialBoxFilling`,
  `Papers.arxiv_2407_04409.isSequentialBoxFilling_iff_step`,
  `Papers.arxiv_2407_04409.SequentialBoxFilling`,
  `Papers.arxiv_2407_04409.boxBlock`,
  `Papers.arxiv_2407_04409.sequentialBoxFillingEquivFinpartition`,
  `Papers.arxiv_2407_04409.card_sequentialBoxFilling`.
- `Papers.arxiv_2407_04409.TrainLayout`,
  `Papers.arxiv_2407_04409.card_trainLayout`,
  `Papers.arxiv_2407_04409.containerIndices`,
  `Papers.arxiv_2407_04409.isNonAdjacentSubset_containerIndices`,
  `Papers.arxiv_2407_04409.trainLayoutEquivNonAdjacentSubset`,
  `Papers.arxiv_2407_04409.trainLayoutEquivBandwidthOnePerm`,
  `Papers.arxiv_2407_04409.trainLayoutEquivBandwidthOnePerm_apply_of_singleton_mem`,
  `Papers.arxiv_2407_04409.trainLayoutEquivBandwidthOnePerm_apply_front_of_pair_mem`,
  `Papers.arxiv_2407_04409.trainLayoutEquivBandwidthOnePerm_apply_back_of_pair_mem`.
- `Papers.arxiv_2407_04409.PackedTrain`,
  `Papers.arxiv_2407_04409.TotalPackedTrain`,
  `Papers.arxiv_2407_04409.packedTrainEquivFibonacciOrderedPartition`,
  `Papers.arxiv_2407_04409.blocks_packedTrainEquivFibonacciOrderedPartition`,
  `Papers.arxiv_2407_04409.totalPackedTrainEquivFibonacciOrderedPartition`,
  `Papers.arxiv_2407_04409.card_packedTrain_eq_fibFubiniTriangle`,
  `Papers.arxiv_2407_04409.card_totalPackedTrain_eq_fibFubini`,
  `Papers.arxiv_2407_04409.sum_Icc_card_packedTrain_eq_fibFubini`.
- `Papers.arxiv_2407_04409.card_packedTrain_row_one`,
  `Papers.arxiv_2407_04409.card_packedTrain_row_two`,
  `Papers.arxiv_2407_04409.card_packedTrain_row_three`,
  `Papers.arxiv_2407_04409.card_packedTrain_row_four`,
  `Papers.arxiv_2407_04409.identityBoxFilling`,
  `Papers.arxiv_2407_04409.trainLayoutSquSquRec`,
  `Papers.arxiv_2407_04409.trainLayoutRecRec`,
  `Papers.arxiv_2407_04409.partition2143`,
  `Papers.arxiv_2407_04409.packedTrainEquiv_identity_trainLayoutSquSquRec`,
  `Papers.arxiv_2407_04409.packedTrainEquiv_identity_trainLayoutRecRec`,
  `Papers.arxiv_2407_04409.packedTrainEquiv_boxFilling1234Three_trainLayoutSquRec`.

## Source correspondence

- Section 5 (Sequential box-filling interpretation, `\label{fig:Fibo_Stir_01}`):
  `IsSequentialBoxFilling`, `isSequentialBoxFilling_iff_step`, `SequentialBoxFilling`,
  `sequentialBoxFillingEquivFinpartition`, `card_sequentialBoxFilling`.
- Section 5 (Train layouts with $2$-box containers and sliding-container loading,
  `\label{fig:Fibo_Stir_train01}`, `\label{fig:Fibo_Stir_train02}`):
  `TrainLayout`, `card_trainLayout`, `containerIndices`, `isNonAdjacentSubset_containerIndices`,
  `trainLayoutEquivNonAdjacentSubset`, `trainLayoutEquivBandwidthOnePerm`,
  `trainLayoutEquivBandwidthOnePerm_apply_of_singleton_mem`,
  `trainLayoutEquivBandwidthOnePerm_apply_front_of_pair_mem`,
  `trainLayoutEquivBandwidthOnePerm_apply_back_of_pair_mem`.
- Section 5 (Full train-packing enumeration by $\mathcal{F}(n, k)$ and $\mathcal{F}_n$):
  `PackedTrain`, `TotalPackedTrain`, `packedTrainEquivFibonacciOrderedPartition`,
  `totalPackedTrainEquivFibonacciOrderedPartition`, `card_packedTrain_eq_fibFubiniTriangle`,
  `card_totalPackedTrain_eq_fibFubini`, `sum_Icc_card_packedTrain_eq_fibFubini`.
- Section 5, Example 3 ($1 \le n \le 4$ row evaluations and train-loading correspondences):
  `card_packedTrain_row_one`, `card_packedTrain_row_two`, `card_packedTrain_row_three`,
  `card_packedTrain_row_four`, `packedTrainEquiv_identity_trainLayoutSquSquRec`,
  `packedTrainEquiv_identity_trainLayoutRecRec`,
  `packedTrainEquiv_boxFilling1234Three_trainLayoutSquRec`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2407_04409

/-! ### 1. Sequential box-filling schedules and restricted growth words -/

section SequentialBoxFilling

/-- A box assignment `f : Fin n → Fin k` of `n` sequentially arriving items into `k` labeled boxes
is a *sequential box-filling schedule* (surjective restricted growth word) if every box receives at
least one item and, before any item is placed in box `f i`, every smaller-labeled box `b < f i` has
already received an earlier item `j < i`. -/
def IsSequentialBoxFilling {n k : ℕ} (f : Fin n → Fin k) : Prop :=
  Function.Surjective f ∧ ∀ (i : Fin n) (b : Fin k), b < f i → ∃ j : Fin n, j < i ∧ f j = b

theorem isSequentialBoxFilling_def {n k : ℕ} (f : Fin n → Fin k) :
    IsSequentialBoxFilling f ↔
      Function.Surjective f ∧
        ∀ (i : Fin n) (b : Fin k), b < f i → ∃ j : Fin n, j < i ∧ f j = b := by
  rfl

@[simp, grind =]
theorem isSequentialBoxFilling_iff {n k : ℕ} {f : Fin n → Fin k} :
    IsSequentialBoxFilling f ↔
      Function.Surjective f ∧
        ∀ (i : Fin n) (b : Fin k), b < f i → ∃ j : Fin n, j < i ∧ f j = b := by
  rfl

/-- Decidability of `IsSequentialBoxFilling`. -/
instance instDecidablePredIsSequentialBoxFilling {n k : ℕ} :
    DecidablePred (IsSequentialBoxFilling (n := n) (k := k)) :=
  fun f ↦ decidable_of_iff
    (Function.Surjective f ∧ ∀ (i : Fin n) (b : Fin k), b < f i → ∃ j : Fin n, j < i ∧ f j = b)
    isSequentialBoxFilling_iff.symm

/-- Under a sequential box-filling schedule, the initial item at index `0` is always placed into
the first box (index `0`). -/
theorem IsSequentialBoxFilling.apply_eq_zero_of_val_eq_zero {n k : ℕ} {f : Fin n → Fin k}
    (hf : IsSequentialBoxFilling f) {i : Fin n} (hi : (i : ℕ) = 0) :
    (f i : ℕ) = 0 := by
  by_contra hne
  have hpos : 0 < (f i : ℕ) := Nat.pos_of_ne_zero hne
  let b : Fin k := ⟨0, lt_trans hpos (f i).isLt⟩
  obtain ⟨j, hj, -⟩ := hf.2 i b (Fin.lt_def.mpr hpos)
  have hji : (j : ℕ) < (i : ℕ) := hj
  omega

/-- Step-by-step next-box characterization of `IsSequentialBoxFilling`: a surjective assignment
`f : Fin n → Fin k` is a sequential box-filling schedule if and only if each item `i` is placed
either in the first box (`(f i : ℕ) = 0`) or in a box of index at most `(f j : ℕ) + 1` for some
previously placed item `j < i` (i.e. an already nonempty box or the next labeled box). -/
theorem isSequentialBoxFilling_iff_step {n k : ℕ} (f : Fin n → Fin k) :
    IsSequentialBoxFilling f ↔
      Function.Surjective f ∧
        ∀ i : Fin n, (f i : ℕ) = 0 ∨ ∃ j : Fin n, j < i ∧ (f i : ℕ) ≤ (f j : ℕ) + 1 := by
  rw [isSequentialBoxFilling_iff]
  refine and_congr_right fun _ ↦ ⟨fun hrg i ↦ ?_, fun hstep ↦ ?_⟩
  · by_cases h0 : (f i : ℕ) = 0
    · exact Or.inl h0
    · let b : Fin k := ⟨(f i : ℕ) - 1, by omega⟩
      obtain ⟨j, hj, hfj⟩ := hrg i b (Fin.lt_def.mpr (by dsimp [b]; omega))
      have hval : (f j : ℕ) = (f i : ℕ) - 1 := congrArg Fin.val hfj
      exact Or.inr ⟨j, hj, by omega⟩
  · suffices ∀ m : ℕ, ∀ i : Fin n, (i : ℕ) = m →
        ∀ b : Fin k, b < f i → ∃ j : Fin n, j < i ∧ f j = b from
      fun i b hb ↦ this i.val i rfl b hb
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i him b hb
      have hbf : (b : ℕ) < (f i : ℕ) := hb
      rcases hstep i with h0 | ⟨j, hji, hle⟩
      · omega
      · by_cases hbj : (b : ℕ) = (f j : ℕ)
        · exact ⟨j, hji, Fin.ext hbj.symm⟩
        · have hlt : b < f j := Fin.lt_def.mpr (by omega)
          have hjlt : (j : ℕ) < m := by
            have : (j : ℕ) < (i : ℕ) := hji
            omega
          obtain ⟨j', hj'j, hfj'⟩ := ih j.val hjlt j rfl b hlt
          exact ⟨j', lt_trans hj'j hji, hfj'⟩

/-- The type of sequential box-filling schedules placing `n` items into `k` labeled nonempty
boxes. -/
@[expose]
def SequentialBoxFilling (n k : ℕ) : Type :=
  {f : Fin n → Fin k // IsSequentialBoxFilling f}

/-- Decidable equality on `SequentialBoxFilling n k`. -/
instance instDecidableEqSequentialBoxFilling (n k : ℕ) :
    DecidableEq (SequentialBoxFilling n k) :=
  inferInstanceAs (DecidableEq {f : Fin n → Fin k // IsSequentialBoxFilling f})

/-- Finite-type instance on `SequentialBoxFilling n k`. -/
instance instFintypeSequentialBoxFilling (n k : ℕ) :
    Fintype (SequentialBoxFilling n k) :=
  inferInstanceAs (Fintype {f : Fin n → Fin k // IsSequentialBoxFilling f})

/-- The subset of `1`-indexed items `{1, ..., n}` placed into box `b : Fin k` by an assignment
`f : Fin n → Fin k`. -/
def boxBlock {n k : ℕ} (f : Fin n → Fin k) (b : Fin k) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ f i = b).image fun i : Fin n ↦ (i : ℕ) + 1

theorem boxBlock_def {n k : ℕ} (f : Fin n → Fin k) (b : Fin k) :
    boxBlock f b =
      (Finset.univ.filter fun i : Fin n ↦ f i = b).image fun i : Fin n ↦ (i : ℕ) + 1 := by
  rfl

@[simp, grind =]
theorem mem_boxBlock_iff {n k : ℕ} {f : Fin n → Fin k} {b : Fin k} {m : ℕ} :
    m ∈ boxBlock f b ↔ ∃ i : Fin n, f i = b ∧ (i : ℕ) + 1 = m := by
  simp [boxBlock]

/-- Item `(i : ℕ) + 1` belongs to `boxBlock f b` if and only if `f i = b`. -/
@[simp high]
theorem add_one_mem_boxBlock_iff {n k : ℕ} {f : Fin n → Fin k} {b : Fin k} (i : Fin n) :
    (i : ℕ) + 1 ∈ boxBlock f b ↔ f i = b := by
  rw [mem_boxBlock_iff]
  exact ⟨fun ⟨j, hfj, hij⟩ ↦ (Fin.ext (Nat.add_right_cancel hij.symm) : i = j) ▸ hfj,
    fun hfi ↦ ⟨i, hfi, rfl⟩⟩

/-- Membership of `m ∈ Finset.Icc 1 n` in `boxBlock f b` is equivalent to `f ⟨m - 1, _⟩ = b`. -/
theorem mem_boxBlock_iff_of_mem_Icc {n k : ℕ} {f : Fin n → Fin k} {b : Fin k} {m : ℕ}
    (hm : m ∈ Finset.Icc 1 n) :
    m ∈ boxBlock f b ↔
      f ⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩ = b := by
  have hm' := Finset.mem_Icc.mp hm
  let i : Fin n := ⟨m - 1, by omega⟩
  have him : (i : ℕ) + 1 = m := by dsimp [i]; omega
  conv_lhs => rw [← him]
  exact add_one_mem_boxBlock_iff i

private lemma boxBlock_nonempty {n k : ℕ} {f : Fin n → Fin k} (hf : Function.Surjective f)
    (b : Fin k) : (boxBlock f b).Nonempty := by
  obtain ⟨i, rfl⟩ := hf b
  exact ⟨(i : ℕ) + 1, (add_one_mem_boxBlock_iff i).mpr rfl⟩

private lemma disjoint_boxBlock {n k : ℕ} (f : Fin n → Fin k) {b₁ b₂ : Fin k} (hne : b₁ ≠ b₂) :
    Disjoint (boxBlock f b₁) (boxBlock f b₂) := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  obtain ⟨i₁, rfl, rfl⟩ := mem_boxBlock_iff.mp hm₁
  exact hne ((add_one_mem_boxBlock_iff i₁).mp hm₂)

private lemma boxBlock_injective {n k : ℕ} {f : Fin n → Fin k} (hf : Function.Surjective f) :
    Function.Injective (boxBlock f) := by
  intro b₁ b₂ heq
  by_contra hne
  have hdisj := disjoint_boxBlock f hne
  rw [heq, disjoint_self, Finset.bot_eq_empty] at hdisj
  exact (boxBlock_nonempty hf b₂).ne_empty hdisj

private lemma strictMono_min'_boxBlock {n k : ℕ} {f : Fin n → Fin k}
    (hf : IsSequentialBoxFilling f) :
    StrictMono fun b : Fin k ↦ (boxBlock f b).min' (boxBlock_nonempty hf.1 b) := by
  intro b₁ b₂ hb
  dsimp only
  set m₂ := (boxBlock f b₂).min' (boxBlock_nonempty hf.1 b₂)
  have hm₂ : m₂ ∈ boxBlock f b₂ := Finset.min'_mem _ _
  obtain ⟨i₂, hfi₂, hi₂⟩ := mem_boxBlock_iff.mp hm₂
  obtain ⟨i₁, hi₁₂, hfi₁⟩ := hf.2 i₂ b₁ (hfi₂ ▸ hb)
  have hm₁_mem : (i₁ : ℕ) + 1 ∈ boxBlock f b₁ := (add_one_mem_boxBlock_iff i₁).mpr hfi₁
  have hle : (boxBlock f b₁).min' (boxBlock_nonempty hf.1 b₁) ≤ (i₁ : ℕ) + 1 :=
    Finset.min'_le _ _ hm₁_mem
  have hlt : (i₁ : ℕ) < (i₂ : ℕ) := hi₁₂
  omega

private def finpartitionOfBoxFilling {n k : ℕ} (f : SequentialBoxFilling n k) :
    Finpartition (Finset.Icc 1 n) where
  parts := Finset.univ.image (boxBlock f.1)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun B₁ hB₁ B₂ hB₂ hne ↦ by
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₁)
    obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₂)
    exact disjoint_boxBlock f.1 fun hb ↦ hne (congrArg (boxBlock f.1) hb)
  sup_parts := by
    rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion]
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_boxBlock_iff, Finset.mem_Icc]
    refine ⟨fun ⟨_, i, _, hm⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hm1, hmn⟩ ↦ ?_⟩
    let i : Fin n := ⟨m - 1, by omega⟩
    exact ⟨f.1 i, i, rfl, by dsimp [i]; omega⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨b, -, hemp⟩
    exact (boxBlock_nonempty f.2.1 b).ne_empty hemp

private lemma card_parts_finpartitionOfBoxFilling {n k : ℕ} (f : SequentialBoxFilling n k) :
    #(finpartitionOfBoxFilling f).parts = k := by
  change #(Finset.univ.image (boxBlock f.1)) = k
  rw [Finset.card_image_of_injective _ (boxBlock_injective f.2.1), Finset.card_univ,
    Fintype.card_fin]

private lemma strictMono_val_le_fin {k : ℕ} {g : Fin k → Fin k} (hg : StrictMono g) (x : Fin k) :
    (x : ℕ) ≤ (g x : ℕ) := by
  suffices ∀ m : ℕ, ∀ y : Fin k, y.val = m → (y : ℕ) ≤ (g y : ℕ) from this x.val x rfl
  intro m
  induction m with
  | zero => intro _ _; omega
  | succ m ih =>
    intro y hy
    let y' : Fin k := ⟨m, by omega⟩
    have hy' : y' < y := Fin.lt_def.mpr (by dsimp [y']; omega)
    have h1 : m ≤ (g y' : ℕ) := ih y' rfl
    have h2 : (g y' : ℕ) < (g y : ℕ) := hg hy'
    omega

private lemma strictMono_fin_eq_id {k : ℕ} {g : Fin k → Fin k} (hg : StrictMono g) :
    g = id := by
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg.injective, rfl⟩
  obtain ⟨ginv, hleft, hright⟩ := Function.bijective_iff_has_inverse.mp hbij
  have hginv_mono : StrictMono ginv := by
    intro a b hab
    by_contra hnot
    have hba : ginv b ≤ ginv a := le_of_not_gt hnot
    have hle' : b ≤ a := by
      rw [← hright a, ← hright b]
      exact hg.monotone hba
    exact not_lt_of_ge hle' hab
  funext x
  apply Fin.ext
  have h1 : (x : ℕ) ≤ (g x : ℕ) := strictMono_val_le_fin hg x
  have h2 : (g x : ℕ) ≤ (ginv (g x) : ℕ) := strictMono_val_le_fin hginv_mono (g x)
  rw [hleft x] at h2
  dsimp only [id_eq]
  omega

private lemma minSortedBlocks_finpartitionOfBoxFilling {n k : ℕ} (f : SequentialBoxFilling n k)
    (b : Fin k) :
    minSortedBlocks (finpartitionOfBoxFilling f)
      (Fin.cast (card_parts_finpartitionOfBoxFilling f).symm b) = boxBlock f.1 b := by
  let P := finpartitionOfBoxFilling f
  have hcard : #P.parts = k := card_parts_finpartitionOfBoxFilling f
  have hex : ∀ x : Fin k, ∃ y : Fin k,
      minSortedBlocks P (Fin.cast hcard.symm y) = boxBlock f.1 x := by
    intro x
    have hmem : boxBlock f.1 x ∈ Finset.univ.image (minSortedBlocks P) := by
      rw [image_univ_minSortedBlocks]
      exact Finset.mem_image_of_mem (boxBlock f.1) (Finset.mem_univ x)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨Fin.cast hcard j, by simpa using hj⟩
  choose g hg using hex
  have hg_mono : StrictMono g := by
    intro x₁ x₂ hx
    have hm₁ := strictMono_min'_boxBlock f.2 hx
    dsimp only at hm₁
    by_contra hnot
    have hge : g x₂ ≤ g x₁ := le_of_not_gt hnot
    have hm_sorted :
        (minSortedBlocks P (Fin.cast hcard.symm (g x₂))).min' (nonempty_minSortedBlocks P _) ≤
          (minSortedBlocks P (Fin.cast hcard.symm (g x₁))).min' (nonempty_minSortedBlocks P _) :=
      (strictMono_min'_minSortedBlocks P).monotone
        (by rwa [Fin.le_iff_val_le_val, Fin.val_cast, Fin.val_cast])
    simp_rw [hg] at hm_sorted
    exact not_lt_of_ge hm_sorted hm₁
  have hgid : g = id := strictMono_fin_eq_id hg_mono
  have hgb := hg b
  rwa [hgid, id_eq] at hgb

private lemma existsUnique_box_of_finpartition {n k : ℕ} (P : Finpartition (Finset.Icc 1 n))
    (hP : #P.parts = k) (i : Fin n) :
    ∃! b : Fin k, (i : ℕ) + 1 ∈ minSortedBlocks P (Fin.cast hP.symm b) := by
  have hi_mem : (i : ℕ) + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨B, hB, hiB⟩ := P.exists_mem hi_mem
  have hB' : B ∈ Finset.univ.image (minSortedBlocks P) := by
    rwa [image_univ_minSortedBlocks]
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hB'
  refine ⟨Fin.cast hP j, by simpa using hiB, fun b hb ↦ ?_⟩
  have heq := P.eq_of_mem_parts
    (minSortedBlocks_mem_parts P (Fin.cast hP.symm b))
    (minSortedBlocks_mem_parts P j) hb hiB
  have hj := minSortedBlocks_injective P heq
  ext
  simpa using congrArg Fin.val hj

private def boxFillingFunOfFinpartition {n k : ℕ} (P : Finpartition (Finset.Icc 1 n))
    (hP : #P.parts = k) (i : Fin n) : Fin k :=
  Fintype.choose _ (existsUnique_box_of_finpartition P hP i)

private lemma boxFillingFunOfFinpartition_eq_iff {n k : ℕ} (P : Finpartition (Finset.Icc 1 n))
    (hP : #P.parts = k) (i : Fin n) (b : Fin k) :
    boxFillingFunOfFinpartition P hP i = b ↔
      (i : ℕ) + 1 ∈ minSortedBlocks P (Fin.cast hP.symm b) := by
  refine ⟨fun h ↦ h ▸ Fintype.choose_spec _ (existsUnique_box_of_finpartition P hP i), fun hb ↦ ?_⟩
  exact ((existsUnique_box_of_finpartition P hP i).unique
    (Fintype.choose_spec _ (existsUnique_box_of_finpartition P hP i)) hb)

private lemma isSequentialBoxFilling_boxFillingFunOfFinpartition {n k : ℕ}
    (P : Finpartition (Finset.Icc 1 n)) (hP : #P.parts = k) :
    IsSequentialBoxFilling (boxFillingFunOfFinpartition P hP) := by
  refine ⟨fun b ↦ ?_, fun i b hb ↦ ?_⟩
  · obtain ⟨m, hm⟩ := nonempty_minSortedBlocks P (Fin.cast hP.symm b)
    have hmIcc := Finset.mem_Icc.mp (P.subset (minSortedBlocks_mem_parts P _) hm)
    let i : Fin n := ⟨m - 1, by omega⟩
    refine ⟨i, (boxFillingFunOfFinpartition_eq_iff P hP i b).mpr ?_⟩
    rwa [show (i : ℕ) + 1 = m by dsimp [i]; omega]
  · set b' := boxFillingFunOfFinpartition P hP i
    have hi_mem : (i : ℕ) + 1 ∈ minSortedBlocks P (Fin.cast hP.symm b') :=
      (boxFillingFunOfFinpartition_eq_iff P hP i b').mp rfl
    have hlt_cast : Fin.cast hP.symm b < Fin.cast hP.symm b' := by
      rwa [Fin.lt_def, Fin.val_cast, Fin.val_cast]
    have hmin_lt :
        (minSortedBlocks P (Fin.cast hP.symm b)).min' (nonempty_minSortedBlocks P _) <
          (minSortedBlocks P (Fin.cast hP.symm b')).min' (nonempty_minSortedBlocks P _) :=
      strictMono_min'_minSortedBlocks P hlt_cast
    have hmin_le :
        (minSortedBlocks P (Fin.cast hP.symm b')).min' (nonempty_minSortedBlocks P _) ≤
          (i : ℕ) + 1 :=
      Finset.min'_le _ _ hi_mem
    set mb := (minSortedBlocks P (Fin.cast hP.symm b)).min' (nonempty_minSortedBlocks P _)
    have hmb_mem : mb ∈ minSortedBlocks P (Fin.cast hP.symm b) := Finset.min'_mem _ _
    have hmb_Icc := Finset.mem_Icc.mp (P.subset (minSortedBlocks_mem_parts P _) hmb_mem)
    let j : Fin n := ⟨mb - 1, by omega⟩
    refine ⟨j, Fin.lt_def.mpr (by dsimp [j]; omega),
      (boxFillingFunOfFinpartition_eq_iff P hP j b).mpr ?_⟩
    rwa [show (j : ℕ) + 1 = mb by dsimp [j]; omega]

/-- Canonical equivalence between sequential box-filling schedules `SequentialBoxFilling n k` and
unordered `k`-block set partitions `{P : Finpartition (Finset.Icc 1 n) // #P.parts = k}`, matching
each box `b : Fin k` with the `b`-th minimum-sorted block `minSortedBlocks P (Fin.cast _ b)`. -/
def sequentialBoxFillingEquivFinpartition (n k : ℕ) :
    SequentialBoxFilling n k ≃ {P : Finpartition (Finset.Icc 1 n) // #P.parts = k} where
  toFun f := ⟨finpartitionOfBoxFilling f, card_parts_finpartitionOfBoxFilling f⟩
  invFun P := ⟨boxFillingFunOfFinpartition P.1 P.2,
    isSequentialBoxFilling_boxFillingFunOfFinpartition P.1 P.2⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    rw [boxFillingFunOfFinpartition_eq_iff, minSortedBlocks_finpartitionOfBoxFilling,
      add_one_mem_boxBlock_iff]
  right_inv := fun ⟨P, hP⟩ ↦ by
    apply Subtype.ext
    ext B
    change B ∈ Finset.univ.image (boxBlock (boxFillingFunOfFinpartition P hP)) ↔ B ∈ P.parts
    rw [← image_univ_minSortedBlocks P]
    have hblock : ∀ b : Fin k,
        boxBlock (boxFillingFunOfFinpartition P hP) b =
          minSortedBlocks P (Fin.cast hP.symm b) := by
      intro b
      ext m
      rw [mem_boxBlock_iff]
      refine ⟨fun ⟨i, hfi, hm⟩ ↦ hm ▸ (boxFillingFunOfFinpartition_eq_iff P hP i b).mp hfi,
        fun hm ↦ ?_⟩
      have hmIcc := Finset.mem_Icc.mp (P.subset (minSortedBlocks_mem_parts P _) hm)
      let i : Fin n := ⟨m - 1, by omega⟩
      have him : (i : ℕ) + 1 = m := by dsimp [i]; omega
      exact ⟨i, (boxFillingFunOfFinpartition_eq_iff P hP i b).mpr (him.symm ▸ hm), him⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hblock]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨Fin.cast hP.symm b, hb⟩,
      fun ⟨j, hj⟩ ↦ ⟨Fin.cast hP j, by simpa using hj⟩⟩

@[simp]
theorem minSortedBlocks_sequentialBoxFillingEquivFinpartition {n k : ℕ}
    (f : SequentialBoxFilling n k) (b : Fin k) :
    minSortedBlocks (sequentialBoxFillingEquivFinpartition n k f).1
      (Fin.cast (sequentialBoxFillingEquivFinpartition n k f).2.symm b) = boxBlock f.1 b :=
  minSortedBlocks_finpartitionOfBoxFilling f b

@[simp]
theorem sequentialBoxFillingEquivFinpartition_symm_apply_eq_iff {n k : ℕ}
    (P : {P : Finpartition (Finset.Icc 1 n) // #P.parts = k}) (i : Fin n) (b : Fin k) :
    ((sequentialBoxFillingEquivFinpartition n k).symm P).1 i = b ↔
      (i : ℕ) + 1 ∈ minSortedBlocks P.1 (Fin.cast P.2.symm b) :=
  boxFillingFunOfFinpartition_eq_iff P.1 P.2 i b

/-- The number of sequential box-filling schedules placing `n` items into `k` labeled nonempty
boxes equals the Stirling number of the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem card_sequentialBoxFilling (n k : ℕ) :
    Fintype.card (SequentialBoxFilling n k) = n.stirlingSecond k := by
  rw [Fintype.card_congr (sequentialBoxFillingEquivFinpartition n k), Fintype.card_subtype,
    Finpartition.card_filter_card_parts_eq, Nat.card_Icc, Nat.add_sub_cancel]

end SequentialBoxFilling

/-! ### 2. `{1, 2}`-board train layouts and the sliding-container loading bijection -/

section TrainLayout

private instance instDecidablePredMemOneTwo : DecidablePred (· ∈ ({1, 2} : Set ℕ)) :=
  fun x ↦ decidable_of_iff (x = 1 ∨ x = 2) (by simp)

/-- A `k`-box-long train layout of open single-box slots and `2`-box-long containers, modeled
canonically as a `{1, 2}`-board tiling of `Finset.Icc 1 k`. -/
@[expose]
def TrainLayout (k : ℕ) : Type :=
  {T : Finpartition (Finset.Icc 1 k) // T.IsBoardTiling ({1, 2} : Set ℕ)}

/-- Decidable equality on `TrainLayout k`. -/
instance instDecidableEqTrainLayout (k : ℕ) : DecidableEq (TrainLayout k) :=
  inferInstanceAs (DecidableEq {T : Finpartition (Finset.Icc 1 k) //
    T.IsBoardTiling ({1, 2} : Set ℕ)})

/-- Finite-type instance on `TrainLayout k`. -/
instance instFintypeTrainLayout (k : ℕ) : Fintype (TrainLayout k) :=
  inferInstanceAs (Fintype {T : Finpartition (Finset.Icc 1 k) //
    T.IsBoardTiling ({1, 2} : Set ℕ)})

/-- The number of `k`-box-long train layouts with `1`-box open slots and `2`-box containers equals
the Fibonacci number `Nat.fib (k + 1)`. -/
theorem card_trainLayout (k : ℕ) : Fintype.card (TrainLayout k) = Nat.fib (k + 1) := by
  have hsub :
      Fintype.card (TrainLayout k) =
        #(Finset.univ.filter fun T : Finpartition (Finset.Icc 1 k) ↦
          T.IsBoardTiling ({1, 2} : Set ℕ)) :=
    Fintype.card_subtype _
  have hfilter :
      (Finset.univ.filter fun T : Finpartition (Finset.Icc 1 k) ↦
        T.IsBoardTiling ({1, 2} : Set ℕ)) =
        Finpartition.boardTilings ({1, 2} : Set ℕ) k := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finpartition.mem_boardTilings]
  rw [hsub, hfilter, Finpartition.card_boardTilings_one_two]

/-- The set of `0`-indexed front positions `i : Fin (k - 1)` at which a train layout `T` carries a
`2`-box container `{(i : ℕ) + 1, (i : ℕ) + 2}`. -/
def containerIndices {k : ℕ} (T : TrainLayout k) : Finset (Fin (k - 1)) :=
  Finset.univ.filter fun i : Fin (k - 1) ↦
    ({(i : ℕ) + 1, (i : ℕ) + 2} : Finset ℕ) ∈ T.1.parts

theorem containerIndices_def {k : ℕ} (T : TrainLayout k) :
    containerIndices T =
      Finset.univ.filter fun i : Fin (k - 1) ↦
        ({(i : ℕ) + 1, (i : ℕ) + 2} : Finset ℕ) ∈ T.1.parts := by
  rfl

@[simp, grind =]
theorem mem_containerIndices {k : ℕ} {T : TrainLayout k} {i : Fin (k - 1)} :
    i ∈ containerIndices T ↔ ({(i : ℕ) + 1, (i : ℕ) + 2} : Finset ℕ) ∈ T.1.parts := by
  simp [containerIndices]

private lemma pair_succ_eq_Icc (a : ℕ) :
    ({a + 1, a + 2} : Finset ℕ) = Finset.Icc (a + 1) (a + 2) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
  omega

private lemma isContiguousInterval_pair_succ (a : ℕ) :
    Finpartition.IsContiguousInterval ({a + 1, a + 2} : Finset ℕ) := by
  rw [pair_succ_eq_Icc]
  exact Finpartition.isContiguousInterval_Icc (by omega) (by omega)

private lemma pair_succ_inj {a b : ℕ}
    (h : ({a + 1, a + 2} : Finset ℕ) = {b + 1, b + 2}) : a = b := by
  have h1 : a + 1 ∈ ({b + 1, b + 2} : Finset ℕ) := h ▸ by simp
  have h2 : a + 2 ∈ ({b + 1, b + 2} : Finset ℕ) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  omega

/-- Because distinct `2`-box containers on a train are disjoint, `containerIndices T` is a
non-adjacent subset of `Fin (k - 1)`. -/
theorem isNonAdjacentSubset_containerIndices {k : ℕ} (T : TrainLayout k) :
    Equiv.Perm.IsNonAdjacentSubset (containerIndices T) := by
  rw [Equiv.Perm.isNonAdjacentSubset_iff]
  intro i j hi hj hij
  rw [mem_containerIndices] at hi hj
  have hne_parts :
      ({(i : ℕ) + 1, (i : ℕ) + 2} : Finset ℕ) ≠ {(j : ℕ) + 1, (j : ℕ) + 2} :=
    fun h ↦ hij (Fin.ext (pair_succ_inj h))
  have hdisj : Disjoint ({(i : ℕ) + 1, (i : ℕ) + 2} : Finset ℕ) {(j : ℕ) + 1, (j : ℕ) + 2} :=
    T.1.disjoint hi hj hne_parts
  rw [Finset.disjoint_left] at hdisj
  have hval_ne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  by_contra hnot
  rcases (by omega : (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1) with h | h
  · exact hdisj (a := (i : ℕ) + 2) (by simp) (by simp [h])
  · exact hdisj (a := (j : ℕ) + 2) (by simp [h]) (by simp)

private def containerTiles {k : ℕ} (I : Finset (Fin (k - 1))) : Finset (Finset ℕ) :=
  I.image fun i : Fin (k - 1) ↦ ({(i : ℕ) + 1, (i : ℕ) + 2} : Finset ℕ)

private def openSlotTiles {k : ℕ} (I : Finset (Fin (k - 1))) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 k) \ (containerTiles I).biUnion id).image fun m : ℕ ↦ ({m} : Finset ℕ)

private def finpartitionOfNonAdjacentSubset {k : ℕ} (I : Finset (Fin (k - 1)))
    (hI : Equiv.Perm.IsNonAdjacentSubset I) : Finpartition (Finset.Icc 1 k) where
  parts := containerTiles I ∪ openSlotTiles I
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
    change Disjoint A B
    simp only [Finset.mem_coe, Finset.mem_union, containerTiles, openSlotTiles,
      Finset.mem_image] at hA hB
    rcases hA with ⟨i, hi, rfl⟩ | ⟨m₁, hm₁, rfl⟩ <;>
      rcases hB with ⟨j, hj, rfl⟩ | ⟨m₂, hm₂, rfl⟩
    · have hij : i ≠ j := fun h ↦ hAB (by rw [h])
      have hsep := (Equiv.Perm.isNonAdjacentSubset_iff I).mp hI hi hj hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj
      omega
    · rw [Finset.disjoint_singleton_right]
      intro hm
      have hcov : m₂ ∈ (containerTiles I).biUnion id :=
        Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hi, hm⟩
      exact (Finset.mem_sdiff.mp hm₂).2 hcov
    · rw [Finset.disjoint_singleton_left]
      intro hm
      have hcov : m₁ ∈ (containerTiles I).biUnion id :=
        Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hj, hm⟩
      exact (Finset.mem_sdiff.mp hm₁).2 hcov
    · rw [Finset.disjoint_singleton]
      exact fun h ↦ hAB (by rw [h])
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_union, id_eq, Finset.mem_Icc]
    refine ⟨fun ⟨B, hB, hx⟩ ↦ ?_, fun ⟨hx1, hxk⟩ ↦ ?_⟩
    · rcases hB with hB | hB
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hB
        have hi := i.isLt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        omega
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
        rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1
    · by_cases hcov : x ∈ (containerTiles I).biUnion id
      · obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hcov
        exact ⟨B, Or.inl hB, hxB⟩
      · refine ⟨{x}, Or.inr (Finset.mem_image.mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxk⟩, hcov⟩, rfl⟩),
          Finset.mem_singleton_self x⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_union]
    rintro (h | h)
    · obtain ⟨i, -, hemp⟩ := Finset.mem_image.mp h
      exact (Finset.insert_nonempty _ _).ne_empty hemp
    · obtain ⟨m, -, hemp⟩ := Finset.mem_image.mp h
      exact (Finset.singleton_nonempty m).ne_empty hemp

private lemma isBoardTiling_finpartitionOfNonAdjacentSubset {k : ℕ} (I : Finset (Fin (k - 1)))
    (hI : Equiv.Perm.IsNonAdjacentSubset I) :
    (finpartitionOfNonAdjacentSubset I hI).IsBoardTiling ({1, 2} : Set ℕ) := by
  rw [Finpartition.isBoardTiling_iff]
  intro B hB
  change B ∈ containerTiles I ∪ openSlotTiles I at hB
  rcases Finset.mem_union.mp hB with hB | hB
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hB
    refine ⟨?_, ?_⟩
    · rw [pair_succ_eq_Icc]
      exact Finpartition.isContiguousInterval_Icc (by omega) (by omega)
    · rw [Finset.card_pair (by omega)]
      simp
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hB
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1).1
    exact ⟨Finpartition.isContiguousInterval_singleton hm1, by simp⟩

private lemma block_dichotomy_of_trainLayout {k : ℕ} (T : TrainLayout k) {B : Finset ℕ}
    (hB : B ∈ T.1.parts) :
    (∃ m ∈ Finset.Icc 1 k, B = {m}) ∨
      ∃ i : Fin (k - 1), B = {(i : ℕ) + 1, (i : ℕ) + 2} := by
  obtain ⟨hcont, hcard⟩ := Finpartition.isBoardTiling_iff.mp T.2 B hB
  obtain ⟨a, b, ha, hab, rfl⟩ := Finpartition.isContiguousInterval_iff.mp hcont
  have hbk : b ≤ k :=
    (Finset.mem_Icc.mp (T.1.subset hB (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))).2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.card_Icc] at hcard
  rcases hcard with h1 | h2
  · have hba : b = a := by omega
    rw [hba]
    exact Or.inl ⟨a, Finset.mem_Icc.mpr ⟨ha, hba ▸ hbk⟩, Finset.Icc_self a⟩
  · have hba : b = a + 1 := by omega
    rw [hba]
    refine Or.inr ⟨⟨a - 1, by omega⟩, ?_⟩
    rw [pair_succ_eq_Icc]
    congr 1 <;> dsimp only <;> omega

private lemma eq_of_parts_subset_finpartition {k : ℕ}
    {P Q : Finpartition (Finset.Icc 1 k)} (hPQ : P.parts ⊆ Q.parts) : P = Q := by
  ext B
  refine ⟨fun hB ↦ hPQ hB, fun hB ↦ ?_⟩
  obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hB
  obtain ⟨A, hA, hxA⟩ := P.exists_mem (Q.subset hB hx)
  exact Q.eq_of_mem_parts (hPQ hA) hB hxA hx ▸ hA

/-- Canonical equivalence between `k`-box-long train layouts `TrainLayout k` and non-adjacent
subsets of `Fin (k - 1)`, recording the front positions of the `2`-box containers. -/
def trainLayoutEquivNonAdjacentSubset (k : ℕ) :
    TrainLayout k ≃ {I : Finset (Fin (k - 1)) // Equiv.Perm.IsNonAdjacentSubset I} where
  toFun T := ⟨containerIndices T, isNonAdjacentSubset_containerIndices T⟩
  invFun I := (⟨finpartitionOfNonAdjacentSubset I.1 I.2,
    isBoardTiling_finpartitionOfNonAdjacentSubset I.1 I.2⟩ : TrainLayout k)
  left_inv T := by
    apply Subtype.ext
    symm
    apply eq_of_parts_subset_finpartition
    intro B hB
    change B ∈ containerTiles (containerIndices T) ∪ openSlotTiles (containerIndices T)
    rcases block_dichotomy_of_trainLayout T hB with ⟨m, hmIcc, rfl⟩ | ⟨i, rfl⟩
    · refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨m, Finset.mem_sdiff.mpr ⟨hmIcc, fun hcov ↦ ?_⟩, rfl⟩))
      obtain ⟨C, hC, hmC⟩ := Finset.mem_biUnion.mp hcov
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
      have heq := T.1.eq_of_mem_parts hB (mem_containerIndices.mp hi)
        (Finset.mem_singleton_self m) hmC
      have hcards := congrArg Finset.card heq
      rw [Finset.card_singleton, Finset.card_pair (by omega)] at hcards
      omega
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (mem_containerIndices.mpr hB)))
  right_inv := fun ⟨I, hI⟩ ↦ by
    apply Subtype.ext
    let T : TrainLayout k := ⟨finpartitionOfNonAdjacentSubset I hI,
      isBoardTiling_finpartitionOfNonAdjacentSubset I hI⟩
    change containerIndices T = I
    ext i
    rw [mem_containerIndices]
    change ({(i : ℕ) + 1, (i : ℕ) + 2} : Finset ℕ) ∈ containerTiles I ∪ openSlotTiles I ↔ i ∈ I
    rw [Finset.mem_union]
    refine ⟨fun h ↦ ?_, fun hi ↦ Or.inl (Finset.mem_image_of_mem _ hi)⟩
    rcases h with h | h
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
      exact (Fin.ext (pair_succ_inj heq) : j = i) ▸ hj
    · obtain ⟨m, -, heq⟩ := Finset.mem_image.mp h
      have hcards := congrArg Finset.card heq
      rw [Finset.card_singleton, Finset.card_pair (by omega)] at hcards
      omega

@[simp]
theorem trainLayoutEquivNonAdjacentSubset_apply {k : ℕ} (T : TrainLayout k) :
    (trainLayoutEquivNonAdjacentSubset k T).1 = containerIndices T := by
  rfl

/-- **Sliding-container loading equivalence**: canonical bijection between `k`-box-long train
layouts `TrainLayout k` and bandwidth-one permutations
`{σ : Equiv.Perm (Fin k) // σ.IsBandwidthOne}` obtained by composing
`trainLayoutEquivNonAdjacentSubset k` with `(Equiv.Perm.isBandwidthOneEquiv k).symm`. -/
def trainLayoutEquivBandwidthOnePerm (k : ℕ) :
    TrainLayout k ≃ {σ : Equiv.Perm (Fin k) // σ.IsBandwidthOne} :=
  (trainLayoutEquivNonAdjacentSubset k).trans (Equiv.Perm.isBandwidthOneEquiv k).symm

theorem trainLayoutEquivBandwidthOnePerm_def (k : ℕ) :
    trainLayoutEquivBandwidthOnePerm k =
      (trainLayoutEquivNonAdjacentSubset k).trans (Equiv.Perm.isBandwidthOneEquiv k).symm := by
  rfl

@[simp]
theorem trainLayoutEquivBandwidthOnePerm_apply_coe {k : ℕ} (T : TrainLayout k) :
    (trainLayoutEquivBandwidthOnePerm k T).1 =
      Equiv.Perm.adjTranspositionProd (containerIndices T)
        (isNonAdjacentSubset_containerIndices T) := by
  rfl

@[simp]
theorem containerIndices_trainLayoutEquivBandwidthOnePerm_symm {k : ℕ}
    (σ : {σ : Equiv.Perm (Fin k) // σ.IsBandwidthOne}) :
    containerIndices ((trainLayoutEquivBandwidthOnePerm k).symm σ) =
      (Equiv.Perm.isBandwidthOneEquiv k σ).1 := by
  change (trainLayoutEquivNonAdjacentSubset k
    ((trainLayoutEquivNonAdjacentSubset k).symm (Equiv.Perm.isBandwidthOneEquiv k σ))).1 = _
  rw [Equiv.apply_symm_apply]

/-- Pointwise sliding-container loading rule on open slots (`1`-box tiles): if position `i : Fin k`
is an open single-box slot (`{(i : ℕ) + 1} ∈ T.1.parts`), then the `i`-th box stays at position `i`
on the train (`σ i = i`). -/
theorem trainLayoutEquivBandwidthOnePerm_apply_of_singleton_mem {k : ℕ} (T : TrainLayout k)
    {i : Fin k} (hi : ({(i : ℕ) + 1} : Finset ℕ) ∈ T.1.parts) :
    (trainLayoutEquivBandwidthOnePerm k T).1 i = i := by
  rw [trainLayoutEquivBandwidthOnePerm_apply_coe]
  apply Equiv.Perm.adjTranspositionProd_apply_of_notMem
  intro j hj
  have hj_mem : ({(j : ℕ) + 1, (j : ℕ) + 2} : Finset ℕ) ∈ T.1.parts :=
    mem_containerIndices.mp hj
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hval : (i : ℕ) = (j : ℕ) := by
      simpa [TauCeti.BraidGroup.val_strand] using congrArg Fin.val h
    have heq := T.1.eq_of_mem_parts hi hj_mem
      (Finset.mem_singleton_self _) (by simp [hval])
    have hcards := congrArg Finset.card heq
    rw [Finset.card_singleton, Finset.card_pair (by omega)] at hcards
    omega
  · have hval : (i : ℕ) = (j : ℕ) + 1 := by
      simpa [TauCeti.BraidGroup.val_strandSucc] using congrArg Fin.val h
    have heq := T.1.eq_of_mem_parts hi hj_mem
      (Finset.mem_singleton_self _) (by simp [hval])
    have hcards := congrArg Finset.card heq
    rw [Finset.card_singleton, Finset.card_pair (by omega)] at hcards
    omega

/-- Pointwise sliding-container loading rule at the front of a `2`-box container: if
`{(i : ℕ) + 1, (i : ℕ) + 2} ∈ T.1.parts` for `i : Fin (k - 1)`, then the front slot `⟨i, _⟩` of
the container holds box `⟨i + 1, _⟩` (the second box entering the container). -/
theorem trainLayoutEquivBandwidthOnePerm_apply_front_of_pair_mem {k : ℕ} (T : TrainLayout k)
    {i : Fin (k - 1)} (hi : ({(i : ℕ) + 1, (i : ℕ) + 2} : Finset ℕ) ∈ T.1.parts) :
    (trainLayoutEquivBandwidthOnePerm k T).1 ⟨(i : ℕ), by omega⟩ =
      ⟨(i : ℕ) + 1, by omega⟩ := by
  rw [trainLayoutEquivBandwidthOnePerm_apply_coe]
  have hi' : i ∈ containerIndices T := mem_containerIndices.mpr hi
  have hst : (⟨(i : ℕ), by omega⟩ : Fin k) = TauCeti.BraidGroup.strand i :=
    Fin.ext (by simp [TauCeti.BraidGroup.val_strand])
  have hst' : (⟨(i : ℕ) + 1, by omega⟩ : Fin k) = TauCeti.BraidGroup.strandSucc i :=
    Fin.ext (by simp [TauCeti.BraidGroup.val_strandSucc])
  rw [hst, hst']
  exact Equiv.Perm.adjTranspositionProd_apply_strand_of_mem
    (isNonAdjacentSubset_containerIndices T) hi'

/-- Pointwise sliding-container loading rule at the back of a `2`-box container: if
`{(i : ℕ) + 1, (i : ℕ) + 2} ∈ T.1.parts` for `i : Fin (k - 1)`, then the back slot `⟨i + 1, _⟩` of
the container holds box `⟨i, _⟩` (the first box, which slid backwards into the container). -/
theorem trainLayoutEquivBandwidthOnePerm_apply_back_of_pair_mem {k : ℕ} (T : TrainLayout k)
    {i : Fin (k - 1)} (hi : ({(i : ℕ) + 1, (i : ℕ) + 2} : Finset ℕ) ∈ T.1.parts) :
    (trainLayoutEquivBandwidthOnePerm k T).1 ⟨(i : ℕ) + 1, by omega⟩ =
      ⟨(i : ℕ), by omega⟩ := by
  rw [trainLayoutEquivBandwidthOnePerm_apply_coe]
  have hi' : i ∈ containerIndices T := mem_containerIndices.mpr hi
  have hst : (⟨(i : ℕ), by omega⟩ : Fin k) = TauCeti.BraidGroup.strand i :=
    Fin.ext (by simp [TauCeti.BraidGroup.val_strand])
  have hst' : (⟨(i : ℕ) + 1, by omega⟩ : Fin k) = TauCeti.BraidGroup.strandSucc i :=
    Fin.ext (by simp [TauCeti.BraidGroup.val_strandSucc])
  rw [hst, hst']
  exact Equiv.Perm.adjTranspositionProd_apply_strandSucc_of_mem
    (isNonAdjacentSubset_containerIndices T) hi'

/-- Complete fixed-point characterization of open slots: position `i : Fin k` is fixed by the
loading permutation `(trainLayoutEquivBandwidthOnePerm k T).1` if and only if `{(i : ℕ) + 1}` is a
singleton tile of `T`. -/
theorem trainLayoutEquivBandwidthOnePerm_apply_eq_self_iff {k : ℕ} (T : TrainLayout k)
    (i : Fin k) :
    (trainLayoutEquivBandwidthOnePerm k T).1 i = i ↔
      ({(i : ℕ) + 1} : Finset ℕ) ∈ T.1.parts := by
  refine ⟨fun hfix ↦ ?_, trainLayoutEquivBandwidthOnePerm_apply_of_singleton_mem T⟩
  have hiIcc : (i : ℕ) + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨B, hB, hiB⟩ := T.1.exists_mem hiIcc
  rcases block_dichotomy_of_trainLayout T hB with ⟨m, -, rfl⟩ | ⟨j, rfl⟩
  · have hm : m = (i : ℕ) + 1 := (Finset.mem_singleton.mp hiB).symm
    rwa [hm] at hB
  · have hj := j.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiB
    rcases hiB with hij | hij
    · have hi_eq : i = ⟨(j : ℕ), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq] at hfix
      have hfront := trainLayoutEquivBandwidthOnePerm_apply_front_of_pair_mem T hB
      have hval := congrArg Fin.val (hfront.symm.trans hfix)
      dsimp only at hval
      omega
    · have hi_eq : i = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq] at hfix
      have hback := trainLayoutEquivBandwidthOnePerm_apply_back_of_pair_mem T hB
      have hval := congrArg Fin.val (hback.symm.trans hfix)
      dsimp only at hval
      omega

end TrainLayout

/-! ### 3. Full train-packing bijection and enumeration -/

section PackedTrain

/-- A packed train of `n` labeled items distributed into `k` nonempty boxes and loaded onto a
`k`-slot train layout of open slots and `2`-box containers. -/
@[expose]
def PackedTrain (n k : ℕ) : Type :=
  SequentialBoxFilling n k × TrainLayout k

/-- Decidable equality on `PackedTrain n k`. -/
instance instDecidableEqPackedTrain (n k : ℕ) : DecidableEq (PackedTrain n k) :=
  inferInstanceAs (DecidableEq (SequentialBoxFilling n k × TrainLayout k))

/-- Finite-type instance on `PackedTrain n k`. -/
instance instFintypePackedTrain (n k : ℕ) : Fintype (PackedTrain n k) :=
  inferInstanceAs (Fintype (SequentialBoxFilling n k × TrainLayout k))

/-- A packed train of `n` labeled items summed over all possible box counts `0 ≤ k ≤ n`. -/
@[expose]
def TotalPackedTrain (n : ℕ) : Type :=
  Σ k : Fin (n + 1), PackedTrain n k.val

/-- Decidable equality on `TotalPackedTrain n`. -/
instance instDecidableEqTotalPackedTrain (n : ℕ) : DecidableEq (TotalPackedTrain n) :=
  inferInstanceAs (DecidableEq (Σ k : Fin (n + 1), PackedTrain n k.val))

/-- Finite-type instance on `TotalPackedTrain n`. -/
instance instFintypeTotalPackedTrain (n : ℕ) : Fintype (TotalPackedTrain n) :=
  inferInstanceAs (Fintype (Σ k : Fin (n + 1), PackedTrain n k.val))

/-- **Fixed-block train-packing bijection**: canonical equivalence between `PackedTrain n k` and
Fibonacci-ordered set partitions of `[n]` with `k` blocks, combining
`sequentialBoxFillingEquivFinpartition n k` with `trainLayoutEquivBandwidthOnePerm k` and
`(fibonacciOrderedPartitionBlocksEquiv n k).symm`. -/
def packedTrainEquivFibonacciOrderedPartition (n k : ℕ) :
    PackedTrain n k ≃ {π : FibonacciOrderedPartition n // π.1.numBlocks = k} :=
  ((sequentialBoxFillingEquivFinpartition n k).prodCongr
    (trainLayoutEquivBandwidthOnePerm k)).trans
    (fibonacciOrderedPartitionBlocksEquiv n k).symm

theorem packedTrainEquivFibonacciOrderedPartition_def (n k : ℕ) :
    packedTrainEquivFibonacciOrderedPartition n k =
      ((sequentialBoxFillingEquivFinpartition n k).prodCongr
        (trainLayoutEquivBandwidthOnePerm k)).trans
        (fibonacciOrderedPartitionBlocksEquiv n k).symm := by
  rfl

private lemma blocks_congr_of_eq {n k : ℕ} {π₁ π₂ : OrderedSetPartition n}
    (h : π₁ = π₂) (h₁ : π₁.numBlocks = k) (h₂ : π₂.numBlocks = k) (i : Fin k) :
    π₁.blocks (Fin.cast h₁.symm i) = π₂.blocks (Fin.cast h₂.symm i) := by
  subst h
  rfl

/-- Explicit block-by-block evaluation of `packedTrainEquivFibonacciOrderedPartition`: for any
`(f, T) : PackedTrain n k` and train slot `i : Fin k`, the block occupying slot `i` along the
train is `boxBlock f.1 ((trainLayoutEquivBandwidthOnePerm k T).1 i)`. -/
theorem blocks_packedTrainEquivFibonacciOrderedPartition {n k : ℕ} (p : PackedTrain n k)
    (i : Fin k) :
    ((packedTrainEquivFibonacciOrderedPartition n k p).1).1.blocks
      (Fin.cast (packedTrainEquivFibonacciOrderedPartition n k p).2.symm i) =
      boxBlock p.1.1 ((trainLayoutEquivBandwidthOnePerm k p.2).1 i) := by
  rcases p with ⟨f, T⟩
  let P := sequentialBoxFillingEquivFinpartition n k f
  let σ := trainLayoutEquivBandwidthOnePerm k T
  have hblocks :
      ((packedTrainEquivFibonacciOrderedPartition n k (f, T)).1).1 =
        OrderedSetPartition.ofFinpartitionPerm P.1 ((finCongr P.2.symm).permCongr σ.1) :=
    fibonacciOrderedPartitionBlocksEquiv_symm_apply_coe (P, σ)
  have hnum₂ :
      (OrderedSetPartition.ofFinpartitionPerm P.1 ((finCongr P.2.symm).permCongr σ.1)).numBlocks =
        k :=
    (OrderedSetPartition.numBlocks_ofFinpartitionPerm P.1 _).trans P.2
  refine (blocks_congr_of_eq hblocks
    (packedTrainEquivFibonacciOrderedPartition n k (f, T)).2 hnum₂ i).trans ?_
  refine (OrderedSetPartition.blocks_ofFinpartitionPerm P.1
    ((finCongr P.2.symm).permCongr σ.1) (Fin.cast hnum₂.symm i)).trans ?_
  have hperm :
      ((finCongr P.2.symm).permCongr σ.1) (Fin.cast hnum₂.symm i) =
        Fin.cast P.2.symm (σ.1 i) := by
    have hcast_id : Fin.cast P.2 (Fin.cast hnum₂.symm i) = i := Fin.ext rfl
    simp [hcast_id]
  rw [hperm]
  exact minSortedBlocks_sequentialBoxFillingEquivFinpartition f (σ.1 i)

private def sigmaBlocksEquivFibonacciOrderedPartition (n : ℕ) :
    (Σ k : Fin (n + 1), {π : FibonacciOrderedPartition n // π.1.numBlocks = k.val}) ≃
      FibonacciOrderedPartition n where
  toFun x := x.2.1
  invFun π := ⟨⟨π.1.numBlocks, Nat.lt_succ_of_le π.1.numBlocks_le⟩, ⟨π, rfl⟩⟩
  left_inv := fun ⟨k, ⟨π, hk⟩⟩ ↦ by
    have hk' : (⟨π.1.numBlocks, Nat.lt_succ_of_le π.1.numBlocks_le⟩ : Fin (n + 1)) = k :=
      Fin.ext hk
    cases hk'
    rfl
  right_inv _ := rfl

/-- **Total train-packing bijection**: canonical equivalence between `TotalPackedTrain n` and
`FibonacciOrderedPartition n` across all box counts `0 ≤ k ≤ n`. -/
def totalPackedTrainEquivFibonacciOrderedPartition (n : ℕ) :
    TotalPackedTrain n ≃ FibonacciOrderedPartition n :=
  (Equiv.sigmaCongrRight fun k : Fin (n + 1) ↦
    packedTrainEquivFibonacciOrderedPartition n k.val).trans
    (sigmaBlocksEquivFibonacciOrderedPartition n)

@[simp]
theorem totalPackedTrainEquivFibonacciOrderedPartition_apply {n : ℕ}
    (x : TotalPackedTrain n) :
    totalPackedTrainEquivFibonacciOrderedPartition n x =
      (packedTrainEquivFibonacciOrderedPartition n x.1.val x.2).1 := by
  rfl

@[simp]
theorem totalPackedTrainEquivFibonacciOrderedPartition_symm_fst_val {n : ℕ}
    (π : FibonacciOrderedPartition n) :
    (((totalPackedTrainEquivFibonacciOrderedPartition n).symm π).1 : ℕ) = π.1.numBlocks := by
  rfl

/-- The number of packed trains of `n` items in `k` boxes equals the Fibonacci-Fubini triangle
entry $\mathcal{F}(n, k) = F_{k+1} \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem card_packedTrain_eq_fibFubiniTriangle (n k : ℕ) :
    Fintype.card (PackedTrain n k) = fibFubiniTriangle n k := by
  have hprod :
      Fintype.card (PackedTrain n k) =
        Fintype.card (SequentialBoxFilling n k) * Fintype.card (TrainLayout k) :=
    Fintype.card_prod _ _
  rw [hprod, card_sequentialBoxFilling, card_trainLayout, mul_comm, fibFubiniTriangle_def]

/-- The total number of packed trains of `n` items across `0 ≤ k ≤ n` equals the $n$-th
Fibonacci-Fubini number $\mathcal{F}_n$. -/
theorem card_totalPackedTrain_eq_fibFubini (n : ℕ) :
    Fintype.card (TotalPackedTrain n) = fibFubini n := by
  rw [Fintype.card_congr (totalPackedTrainEquivFibonacciOrderedPartition n), ← fibFubini_def]

/-- For every `n ≥ 1`, summing the number of packed trains of `n` items in `k` boxes over
`1 ≤ k ≤ n` yields the $n$-th Fibonacci-Fubini number $\mathcal{F}_n$. -/
theorem sum_Icc_card_packedTrain_eq_fibFubini {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, Fintype.card (PackedTrain n k) = fibFubini n := by
  simp_rw [card_packedTrain_eq_fibFubiniTriangle]
  rw [fibFubini_eq_sum_fibFubiniTriangle]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hrange : Finset.range (m + 1 + 1) = insert 0 (Finset.Icc 1 (m + 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), fibFubiniTriangle_succ_zero, zero_add]

end PackedTrain

/-! ### 4. Row evaluations for $1 \le n \le 4$ and concrete train-loading witnesses -/

section ExampleFour

/-- Row evaluation for $n = 1$: $\mathcal{F}(1, 1) = 1$ and $\mathcal{F}_1 = 1$. -/
theorem card_packedTrain_row_one :
    Fintype.card (PackedTrain 1 1) = 1 ∧ fibFubiniTriangle 1 1 = 1 ∧ fibFubini 1 = 1 := by
  rw [card_packedTrain_eq_fibFubiniTriangle, fibFubini_one]
  simp only [fibFubiniTriangle_def]
  decide

/-- Row evaluation for $n = 2$: $(\mathcal{F}(2, 1), \mathcal{F}(2, 2)) = (1, 2)$ and
$\mathcal{F}_2 = 3$. -/
theorem card_packedTrain_row_two :
    [1, 2].map (fun k ↦ Fintype.card (PackedTrain 2 k)) = [1, 2] ∧
      [1, 2].map (fibFubiniTriangle 2) = [1, 2] ∧ fibFubini 2 = 3 := by
  simp only [List.map_cons, List.map_nil, card_packedTrain_eq_fibFubiniTriangle, fibFubini_two,
    fibFubiniTriangle_def]
  decide

/-- Row evaluation for $n = 3$:
$(\mathcal{F}(3, 1), \mathcal{F}(3, 2), \mathcal{F}(3, 3)) = (1, 6, 3)$ and $\mathcal{F}_3 = 10$. -/
theorem card_packedTrain_row_three :
    [1, 2, 3].map (fun k ↦ Fintype.card (PackedTrain 3 k)) = [1, 6, 3] ∧
      [1, 2, 3].map (fibFubiniTriangle 3) = [1, 6, 3] ∧ fibFubini 3 = 10 := by
  simp only [List.map_cons, List.map_nil, card_packedTrain_eq_fibFubiniTriangle, fibFubini_three,
    fibFubiniTriangle_def]
  decide

/-- Row evaluation for $n = 4$:
$(\mathcal{F}(4, 1), \mathcal{F}(4, 2), \mathcal{F}(4, 3), \mathcal{F}(4, 4)) = (1, 14, 18, 5)$ and
$\mathcal{F}_4 = 38$. -/
theorem card_packedTrain_row_four :
    [1, 2, 3, 4].map (fun k ↦ Fintype.card (PackedTrain 4 k)) = [1, 14, 18, 5] ∧
      [1, 2, 3, 4].map (fibFubiniTriangle 4) = [1, 14, 18, 5] ∧ fibFubini 4 = 38 := by
  simp only [List.map_cons, List.map_nil, card_packedTrain_eq_fibFubiniTriangle, fibFubini_four,
    fibFubiniTriangle_def]
  decide

/-- Placing each of the `n` items into its own box (`id : Fin n → Fin n`) is always a sequential
box-filling schedule. -/
theorem isSequentialBoxFilling_id (n : ℕ) : IsSequentialBoxFilling (id : Fin n → Fin n) :=
  ⟨Function.surjective_id, fun _ b hb ↦ ⟨b, hb, rfl⟩⟩

/-- The canonical singleton sequential box-filling schedule placing item `i` into box `i` for
each `i : Fin n`. -/
@[expose]
def identityBoxFilling (n : ℕ) : SequentialBoxFilling n n :=
  ⟨id, isSequentialBoxFilling_id n⟩

@[simp]
theorem boxBlock_identityBoxFilling {n : ℕ} (i : Fin n) :
    boxBlock (identityBoxFilling n).1 i = {(i : ℕ) + 1} := by
  ext m
  simp only [mem_boxBlock_iff, identityBoxFilling, id_eq, Finset.mem_singleton]
  exact ⟨fun ⟨_, rfl, hm⟩ ↦ hm.symm, fun hm ↦ ⟨i, rfl, hm.symm⟩⟩

/-- Concrete `4`-slot train layout `{{1}, {2}, {3, 4}}` consisting of two open slots followed by a
`2`-box container at the back. -/
@[expose]
def trainLayoutSquSquRec : TrainLayout 4 :=
  ⟨{ parts := {{1}, {2}, {3, 4}}
     supIndep := by
       rw [Finset.supIndep_iff_pairwiseDisjoint]
       intro A hA B hB hAB
       simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
       rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
         first | exact (hAB rfl).elim | decide
     sup_parts := by decide
     bot_notMem := by decide },
   by
     rw [Finpartition.isBoardTiling_iff]
     intro I hI
     simp only [Finset.mem_insert, Finset.mem_singleton] at hI
     rcases hI with rfl | rfl | rfl
     · exact ⟨Finpartition.isContiguousInterval_singleton (by omega), by simp⟩
     · exact ⟨Finpartition.isContiguousInterval_singleton (by omega), by simp⟩
     · exact ⟨isContiguousInterval_pair_succ 2, by decide⟩⟩

@[simp]
theorem parts_trainLayoutSquSquRec :
    trainLayoutSquSquRec.1.parts = {{1}, {2}, {3, 4}} := by
  rfl

/-- Concrete `4`-slot train layout `{{1, 2}, {3, 4}}` consisting of two consecutive `2`-box
containers. -/
@[expose]
def trainLayoutRecRec : TrainLayout 4 :=
  ⟨{ parts := {{1, 2}, {3, 4}}
     supIndep := by
       rw [Finset.supIndep_iff_pairwiseDisjoint]
       intro A hA B hB hAB
       simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
       rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
         first | exact (hAB rfl).elim | decide
     sup_parts := by decide
     bot_notMem := by decide },
   by
     rw [Finpartition.isBoardTiling_iff]
     intro I hI
     simp only [Finset.mem_insert, Finset.mem_singleton] at hI
     rcases hI with rfl | rfl
     · exact ⟨isContiguousInterval_pair_succ 0, by decide⟩
     · exact ⟨isContiguousInterval_pair_succ 2, by decide⟩⟩

@[simp]
theorem parts_trainLayoutRecRec :
    trainLayoutRecRec.1.parts = {{1, 2}, {3, 4}} := by
  rfl

/-- The singleton-block ordered partition $\{2\} | \{1\} | \{4\} | \{3\}$ of $[4]$. -/
@[expose]
def partition2143 : OrderedSetPartition 4 where
  numBlocks := 4
  blocks := ![{2}, {1}, {4}, {3}]
  nonempty_blocks i := by fin_cases i <;> decide
  pairwiseDisjoint i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  biUnion_blocks := by decide

private lemma orderedSetPartition_eq_of_blocks_fin {n k : ℕ} {π₁ π₂ : OrderedSetPartition n}
    (h₁ : π₁.numBlocks = k) (h₂ : π₂.numBlocks = k)
    (h : ∀ i : Fin k, π₁.blocks (Fin.cast h₁.symm i) = π₂.blocks (Fin.cast h₂.symm i)) :
    π₁ = π₂ := by
  refine OrderedSetPartition.ext_of_blocks (h₁.trans h₂.symm) fun j ↦ ?_
  simpa using h (Fin.cast h₁ j)

/-- Loading the singleton boxes of `[4]` onto `trainLayoutSquSquRec` (`{{1}, {2}, {3, 4}}`) yields
the Fibonacci-ordered partition `partition1243` (`{1} | {2} | {4} | {3}`). -/
theorem packedTrainEquiv_identity_trainLayoutSquSquRec :
    ((packedTrainEquivFibonacciOrderedPartition 4 4
      (identityBoxFilling 4, trainLayoutSquSquRec)).1).1 = partition1243 := by
  refine orderedSetPartition_eq_of_blocks_fin
    (packedTrainEquivFibonacciOrderedPartition 4 4
      (identityBoxFilling 4, trainLayoutSquSquRec)).2 rfl fun i ↦ ?_
  refine (blocks_packedTrainEquivFibonacciOrderedPartition
    (identityBoxFilling 4, trainLayoutSquSquRec) i).trans ?_
  dsimp only
  rw [boxBlock_identityBoxFilling]
  fin_cases i
  · exact congrArg (fun x : Fin 4 ↦ {(x : ℕ) + 1})
      (trainLayoutEquivBandwidthOnePerm_apply_of_singleton_mem trainLayoutSquSquRec
        (i := 0) (by decide))
  · exact congrArg (fun x : Fin 4 ↦ {(x : ℕ) + 1})
      (trainLayoutEquivBandwidthOnePerm_apply_of_singleton_mem trainLayoutSquSquRec
        (i := 1) (by decide))
  · exact congrArg (fun x : Fin 4 ↦ {(x : ℕ) + 1})
      (trainLayoutEquivBandwidthOnePerm_apply_front_of_pair_mem trainLayoutSquSquRec
        (i := (2 : Fin 3)) (by decide))
  · exact congrArg (fun x : Fin 4 ↦ {(x : ℕ) + 1})
      (trainLayoutEquivBandwidthOnePerm_apply_back_of_pair_mem trainLayoutSquSquRec
        (i := (2 : Fin 3)) (by decide))

/-- Loading the singleton boxes of `[4]` onto `trainLayoutRecRec` (`{{1, 2}, {3, 4}}`) yields the
Fibonacci-ordered partition `partition2143` (`{2} | {1} | {4} | {3}`). -/
theorem packedTrainEquiv_identity_trainLayoutRecRec :
    ((packedTrainEquivFibonacciOrderedPartition 4 4
      (identityBoxFilling 4, trainLayoutRecRec)).1).1 = partition2143 := by
  refine orderedSetPartition_eq_of_blocks_fin
    (packedTrainEquivFibonacciOrderedPartition 4 4
      (identityBoxFilling 4, trainLayoutRecRec)).2 rfl fun i ↦ ?_
  refine (blocks_packedTrainEquivFibonacciOrderedPartition
    (identityBoxFilling 4, trainLayoutRecRec) i).trans ?_
  dsimp only
  rw [boxBlock_identityBoxFilling]
  fin_cases i
  · exact congrArg (fun x : Fin 4 ↦ {(x : ℕ) + 1})
      (trainLayoutEquivBandwidthOnePerm_apply_front_of_pair_mem trainLayoutRecRec
        (i := (0 : Fin 3)) (by decide))
  · exact congrArg (fun x : Fin 4 ↦ {(x : ℕ) + 1})
      (trainLayoutEquivBandwidthOnePerm_apply_back_of_pair_mem trainLayoutRecRec
        (i := (0 : Fin 3)) (by decide))
  · exact congrArg (fun x : Fin 4 ↦ {(x : ℕ) + 1})
      (trainLayoutEquivBandwidthOnePerm_apply_front_of_pair_mem trainLayoutRecRec
        (i := (2 : Fin 3)) (by decide))
  · exact congrArg (fun x : Fin 4 ↦ {(x : ℕ) + 1})
      (trainLayoutEquivBandwidthOnePerm_apply_back_of_pair_mem trainLayoutRecRec
        (i := (2 : Fin 3)) (by decide))

/-- Non-singleton sequential box-filling schedule of `[4]` into `3` boxes sending `(1, 2, 3, 4)`
to boxes `(0, 1, 2, 2)`, corresponding to the unordered partition `{{1}, {2}, {3, 4}}`. -/
@[expose]
def boxFilling1234Three : SequentialBoxFilling 4 3 :=
  ⟨![0, 1, 2, 2], by decide⟩

/-- Concrete `3`-slot train layout `{{1}, {2, 3}}` consisting of an open slot at the front and a
`2`-box container at the back. -/
@[expose]
def trainLayoutSquRec : TrainLayout 3 :=
  ⟨{ parts := {{1}, {2, 3}}
     supIndep := by
       rw [Finset.supIndep_iff_pairwiseDisjoint]
       intro A hA B hB hAB
       simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
       rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
         first | exact (hAB rfl).elim | decide
     sup_parts := by decide
     bot_notMem := by decide },
   by
     rw [Finpartition.isBoardTiling_iff]
     intro I hI
     simp only [Finset.mem_insert, Finset.mem_singleton] at hI
     rcases hI with rfl | rfl
     · exact ⟨Finpartition.isContiguousInterval_singleton (by omega), by simp⟩
     · exact ⟨isContiguousInterval_pair_succ 1, by decide⟩⟩

/-- The `3`-block ordered partition `{1} | {3, 4} | {2}` of `[4]`. -/
@[expose]
def partition1342Three : OrderedSetPartition 4 where
  numBlocks := 3
  blocks := ![{1}, {3, 4}, {2}]
  nonempty_blocks i := by fin_cases i <;> decide
  pairwiseDisjoint i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  biUnion_blocks := by decide

/-- Loading the `3`-box schedule `boxFilling1234Three` (`{1}`, `{2}`, `{3, 4}`) onto
`trainLayoutSquRec` (`{{1}, {2, 3}}`) slides `{2}` to the back of the container and places
`{3, 4}` in front of it, yielding `partition1342Three` (`{1} | {3, 4} | {2}`). -/
theorem packedTrainEquiv_boxFilling1234Three_trainLayoutSquRec :
    ((packedTrainEquivFibonacciOrderedPartition 4 3
      (boxFilling1234Three, trainLayoutSquRec)).1).1 = partition1342Three := by
  refine orderedSetPartition_eq_of_blocks_fin
    (packedTrainEquivFibonacciOrderedPartition 4 3
      (boxFilling1234Three, trainLayoutSquRec)).2 rfl fun i ↦ ?_
  refine (blocks_packedTrainEquivFibonacciOrderedPartition
    (boxFilling1234Three, trainLayoutSquRec) i).trans ?_
  dsimp only
  fin_cases i
  · exact (congrArg (boxBlock boxFilling1234Three.1)
      (trainLayoutEquivBandwidthOnePerm_apply_of_singleton_mem trainLayoutSquRec
        (i := 0) (by decide))).trans (by decide)
  · exact (congrArg (boxBlock boxFilling1234Three.1)
      (trainLayoutEquivBandwidthOnePerm_apply_front_of_pair_mem trainLayoutSquRec
        (i := (1 : Fin 2)) (by decide))).trans (by decide)
  · exact (congrArg (boxBlock boxFilling1234Three.1)
      (trainLayoutEquivBandwidthOnePerm_apply_back_of_pair_mem trainLayoutSquRec
        (i := (1 : Fin 2)) (by decide))).trans (by decide)

end ExampleFour

end Papers.arxiv_2407_04409
