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

public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.GroupTheory.Perm.BandwidthOne
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Ordered Set Partitions, Fibonacci-Fubini Numbers, Lucas-Fubini Numbers, and Triangle Definitions

This module develops the foundational combinatorial objects and enumerative sequences of
Djemmada, Mehdaoui, Németh, and Szalay (`arXiv:2407.04409v1`):

1. **Canonical ascending-minimum block ordering**: for any finite set partition
   `P : Finpartition (Finset.Icc 1 n)` of $[n] = \{1, \dots, n\}$, `minSortedBlocks P` indexes the
   nonempty blocks $B_1 | B_2 | \dots | B_k$ of `P` in strictly increasing order of their minimum
   elements $\min B_1 < \min B_2 < \cdots < \min B_k$.
2. **Ordered set partitions and Fubini numbers**: `OrderedSetPartition n` represents an ordered
   partition of $[n]$ into pairwise disjoint nonempty blocks, equipped with the canonical bijection
   `orderedSetPartitionEquivSigmaPerm` onto pairs `(P, σ)` consisting of an unordered partition
   `P : Finpartition (Finset.Icc 1 n)` and a block permutation `σ : Equiv.Perm (Fin #P.parts)`,
   yielding the exact Fubini enumeration `card_orderedSetPartition`.
3. **Fibonacci-ordered partitions and Fibonacci-Fubini numbers**:
   `OrderedSetPartition.IsFibonacciOrdered` requires the relative block permutation `π.blockPerm`
   to have bandwidth at most $1$ (`Equiv.Perm.IsBandwidthOne`, i.e., $|\sigma_i - i| \le 1$),
   defining `FibonacciOrderedPartition n` and its cardinality `fibFubini n`, together with the
   Stirling--Fibonacci identity $\mathcal{F}_n = \sum_{k=0}^n F_{k+1} \genfrac{\{}{\}}{0pt}{}{n}{k}$
   (`fibFubini_eq_sum_fib_mul_stirlingSecond`).
4. **Lucas Binet formula and Lucas-Fubini numbers**: Binet's formula
   $L_n = \varphi^n + \psi^n$ (`coe_lucas_eq`), the Lucas-Fubini sequence
   $\mathcal{L}_n = \sum_{k=0}^n L_{k+1} \genfrac{\{}{\}}{0pt}{}{n}{k}$ (`lucasFubini`), small-value
   evaluations, sequence-table benchmarks through $n = 7$, and positive/negative concrete witnesses
   on $[4]$.
5. **Fibonacci-Fubini arithmetic triangle**: `fibFubiniTriangle n k` given by
   $\mathcal{F}(n, k) = F_{k+1} \genfrac{\{}{\}}{0pt}{}{n}{k}$, boundary evaluations, fixed-block
   combinatorial interpretation `card_fibonacciOrderedPartition_numBlocks_eq_fibFubiniTriangle`, and
   row-sum identity `fibFubini_eq_sum_fibFubiniTriangle`.

## Main declarations

- `Papers.arxiv_2407_04409.minSortedBlocks`,
  `Papers.arxiv_2407_04409.minSortedBlocks_mem_parts`,
  `Papers.arxiv_2407_04409.minSortedBlocks_injective`,
  `Papers.arxiv_2407_04409.image_univ_minSortedBlocks`,
  `Papers.arxiv_2407_04409.nonempty_minSortedBlocks`,
  `Papers.arxiv_2407_04409.strictMono_min'_minSortedBlocks`.
- `Papers.arxiv_2407_04409.OrderedSetPartition`,
  `Papers.arxiv_2407_04409.OrderedSetPartition.toFinpartition`,
  `Papers.arxiv_2407_04409.OrderedSetPartition.ofFinpartitionPerm`,
  `Papers.arxiv_2407_04409.OrderedSetPartition.blockPerm`,
  `Papers.arxiv_2407_04409.OrderedSetPartition.blockPerm_eq_of_strictMono_min'`,
  `Papers.arxiv_2407_04409.orderedSetPartitionEquivSigmaPerm`,
  `Papers.arxiv_2407_04409.card_orderedSetPartition`,
  `Papers.arxiv_2407_04409.card_orderedSetPartition_three`.
- `Papers.arxiv_2407_04409.OrderedSetPartition.IsFibonacciOrdered`,
  `Papers.arxiv_2407_04409.FibonacciOrderedPartition`,
  `Papers.arxiv_2407_04409.fibonacciOrderedPartitionEquivSigma`,
  `Papers.arxiv_2407_04409.fibonacciOrderedPartitionBlocksEquiv`,
  `Papers.arxiv_2407_04409.fibFubini`,
  `Papers.arxiv_2407_04409.card_fibonacciOrderedPartition_numBlocks_eq`,
  `Papers.arxiv_2407_04409.fibFubini_eq_sum_fib_mul_stirlingSecond`.
- `Papers.arxiv_2407_04409.coe_lucas_eq`,
  `Papers.arxiv_2407_04409.lucasFubini`,
  `Papers.arxiv_2407_04409.fibFubini_lucasFubini_table`,
  `Papers.arxiv_2407_04409.partition1243`,
  `Papers.arxiv_2407_04409.partition1423`,
  `Papers.arxiv_2407_04409.isFibonacciOrdered_partition1243`,
  `Papers.arxiv_2407_04409.not_isFibonacciOrdered_partition1423`.
- `Papers.arxiv_2407_04409.fibFubiniTriangle`,
  `Papers.arxiv_2407_04409.card_fibonacciOrderedPartition_numBlocks_eq_fibFubiniTriangle`,
  `Papers.arxiv_2407_04409.fibFubini_eq_sum_fibFubiniTriangle`.

## Source correspondence

- Section 1 (Ordered partitions and Fubini numbers $w_n$, Example 1):
  `minSortedBlocks`, `OrderedSetPartition`, `orderedSetPartitionEquivSigmaPerm`,
  `card_orderedSetPartition`, `card_orderedSetPartition_three`.
- Section 2, Equation (5) (`\label{LucB}`): `coe_lucas_eq`.
- Section 2, Definition 1 & Proposition 1 (`\label{eq:Fibo-Stir}`):
  `OrderedSetPartition.IsFibonacciOrdered`, `FibonacciOrderedPartition`, `fibFubini`,
  `fibFubini_eq_sum_fib_mul_stirlingSecond`.
- Section 2, Equation (7) (`\label{eq:Lucas-Stir}`) and sequence table:
  `lucasFubini`, `fibFubini_lucasFubini_table`, `isFibonacciOrdered_partition1243`,
  `not_isFibonacciOrdered_partition1423`.
- Section 4, Fibonacci-Fubini triangle (`\label{tab:Triangle_FS}`):
  `fibFubiniTriangle`, `card_fibonacciOrderedPartition_numBlocks_eq_fibFubiniTriangle`,
  `fibFubini_eq_sum_fibFubiniTriangle`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2407_04409

/-! ### 1. Canonical ascending-minimum block ordering on `Finpartition (Finset.Icc 1 n)` -/

section MinSortedBlocks

private def blockMins {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) : Finset ℕ :=
  P.parts.attach.image fun B ↦ B.1.min' (P.nonempty_of_mem_parts B.2)

private lemma injective_min'_parts {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    Function.Injective (fun B : P.parts ↦ B.1.min' (P.nonempty_of_mem_parts B.2)) := by
  intro B₁ B₂ h
  dsimp only at h
  apply Subtype.ext
  exact P.eq_of_mem_parts B₁.2 B₂.2
    (h ▸ Finset.min'_mem B₁.1 (P.nonempty_of_mem_parts B₁.2))
    (Finset.min'_mem B₂.1 (P.nonempty_of_mem_parts B₂.2))

private lemma card_blockMins {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    #(blockMins P) = #P.parts := by
  rw [blockMins, Finset.card_image_of_injective _ (injective_min'_parts P), Finset.card_attach]

private lemma exists_mem_parts_min'_eq {n : ℕ} (P : Finpartition (Finset.Icc 1 n))
    (i : Fin #P.parts) :
    ∃ B, ∃ hB : B ∈ P.parts,
      B.min' (P.nonempty_of_mem_parts hB) =
        (blockMins P).orderEmbOfFin (card_blockMins P) i := by
  have hmem := (blockMins P).orderEmbOfFin_mem (card_blockMins P) i
  simp only [blockMins, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
  exact hmem

/-- Canonical enumeration $B_1, \dots, B_k$ of the nonempty blocks of a finite set partition
`P : Finpartition (Finset.Icc 1 n)` sorted in strictly ascending order of their minimum elements
$\min B_1 < \min B_2 < \cdots < \min B_k$. -/
def minSortedBlocks {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) (i : Fin #P.parts) : Finset ℕ :=
  P.part ((blockMins P).orderEmbOfFin (card_blockMins P) i)

/-- Every block returned by `minSortedBlocks P` belongs to `P.parts`. -/
@[simp]
theorem minSortedBlocks_mem_parts {n : ℕ} (P : Finpartition (Finset.Icc 1 n))
    (i : Fin #P.parts) : minSortedBlocks P i ∈ P.parts := by
  obtain ⟨B, hB, hmin⟩ := exists_mem_parts_min'_eq P i
  have hmB : (blockMins P).orderEmbOfFin (card_blockMins P) i ∈ B :=
    hmin ▸ Finset.min'_mem B (P.nonempty_of_mem_parts hB)
  rw [minSortedBlocks, P.part_eq_of_mem hB hmB]
  exact hB

/-- Every block returned by `minSortedBlocks P` is nonempty. -/
theorem nonempty_minSortedBlocks {n : ℕ} (P : Finpartition (Finset.Icc 1 n))
    (i : Fin #P.parts) : (minSortedBlocks P i).Nonempty :=
  P.nonempty_of_mem_parts (minSortedBlocks_mem_parts P i)

private lemma min'_minSortedBlocks_eq_orderEmbOfFin {n : ℕ} (P : Finpartition (Finset.Icc 1 n))
    (i : Fin #P.parts) :
    (minSortedBlocks P i).min' (nonempty_minSortedBlocks P i) =
      (blockMins P).orderEmbOfFin (card_blockMins P) i := by
  obtain ⟨B, hB, hmin⟩ := exists_mem_parts_min'_eq P i
  have hmB : (blockMins P).orderEmbOfFin (card_blockMins P) i ∈ B :=
    hmin ▸ Finset.min'_mem B (P.nonempty_of_mem_parts hB)
  have hpart : minSortedBlocks P i = B := P.part_eq_of_mem hB hmB
  simp_rw [hpart]
  exact hmin

/-- The minimum elements of `minSortedBlocks P` are strictly increasing in the block index. -/
theorem strictMono_min'_minSortedBlocks {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    StrictMono fun i : Fin #P.parts ↦
      (minSortedBlocks P i).min' (nonempty_minSortedBlocks P i) := by
  intro i j hij
  dsimp only
  rw [min'_minSortedBlocks_eq_orderEmbOfFin, min'_minSortedBlocks_eq_orderEmbOfFin]
  exact ((blockMins P).orderEmbOfFin (card_blockMins P)).strictMono hij

/-- The canonical enumeration `minSortedBlocks P` is injective. -/
theorem minSortedBlocks_injective {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    Function.Injective (minSortedBlocks P) := by
  intro i j hij
  apply (strictMono_min'_minSortedBlocks P).injective
  dsimp only
  simp_rw [hij]

/-- The image of `Finset.univ` under `minSortedBlocks P` recovers all blocks `P.parts`. -/
@[simp]
theorem image_univ_minSortedBlocks {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    Finset.univ.image (minSortedBlocks P) = P.parts := by
  refine Finset.eq_of_subset_of_card_le (fun B hB ↦ ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
    exact minSortedBlocks_mem_parts P i
  · rw [Finset.card_image_of_injective _ (minSortedBlocks_injective P), Finset.card_univ,
      Fintype.card_fin]

private lemma minSortedBlocks_congr {n : ℕ} {P Q : Finpartition (Finset.Icc 1 n)} (h : P = Q)
    (i : Fin #P.parts) :
    minSortedBlocks Q (Fin.cast (congrArg (fun R ↦ #R.parts) h) i) = minSortedBlocks P i := by
  subst h
  rfl

end MinSortedBlocks

/-! ### 2. Ordered set partitions of `[n] = Finset.Icc 1 n` and Fubini enumeration -/

/-- An ordered set partition $B_1 | B_2 | \dots | B_k$ of $[n] = \{1, \dots, n\}$ into `numBlocks`
nonempty, pairwise disjoint subsets whose union is `Finset.Icc 1 n`. -/
@[ext]
structure OrderedSetPartition (n : ℕ) where
  /-- The number $k$ of blocks in the ordered partition. -/
  numBlocks : ℕ
  /-- The indexed sequence of blocks $B_1, \dots, B_k \subseteq \mathbb{N}$. -/
  blocks : Fin numBlocks → Finset ℕ
  /-- Every block is nonempty. -/
  nonempty_blocks : ∀ i, (blocks i).Nonempty
  /-- Distinct blocks are disjoint. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (blocks i) (blocks j)
  /-- The blocks partition $\{1, \dots, n\}$. -/
  biUnion_blocks : Finset.univ.biUnion blocks = Finset.Icc 1 n
  deriving DecidableEq

namespace OrderedSetPartition

section Basic

variable {n : ℕ}

/-- Extensionality for `OrderedSetPartition n` from equal block counts and pointwise equal blocks
along `Fin.cast`. -/
theorem ext_of_blocks {π₁ π₂ : OrderedSetPartition n} (hnum : π₁.numBlocks = π₂.numBlocks)
    (hblocks : ∀ i : Fin π₁.numBlocks, π₁.blocks i = π₂.blocks (Fin.cast hnum i)) :
    π₁ = π₂ := by
  rcases π₁ with ⟨k₁, b₁, _, _, _⟩
  rcases π₂ with ⟨k₂, b₂, _, _, _⟩
  dsimp only at hnum hblocks
  subst hnum
  congr
  funext i
  exact hblocks i

/-- The block sequence of an ordered set partition is injective. -/
theorem blocks_injective (π : OrderedSetPartition n) : Function.Injective π.blocks := by
  intro i j hij
  by_contra hne
  have hdisj : Disjoint (π.blocks i) (π.blocks j) := π.pairwiseDisjoint hne
  rw [hij, disjoint_self, Finset.bot_eq_empty] at hdisj
  exact (π.nonempty_blocks j).ne_empty hdisj

/-- Every block of `π : OrderedSetPartition n` is a subset of `Finset.Icc 1 n`. -/
theorem blocks_subset_Icc (π : OrderedSetPartition n) (i : Fin π.numBlocks) :
    π.blocks i ⊆ Finset.Icc 1 n := by
  rw [← π.biUnion_blocks]
  exact Finset.subset_biUnion_of_mem π.blocks (Finset.mem_univ i)

/-- The underlying unordered partition `Finpartition (Finset.Icc 1 n)` obtained by forgetting the
ordering of the blocks of `π`. -/
def toFinpartition (π : OrderedSetPartition n) : Finpartition (Finset.Icc 1 n) where
  parts := Finset.univ.image π.blocks
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun B₁ hB₁ B₂ hB₂ hne ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    exact π.pairwiseDisjoint fun hij ↦ hne (congrArg π.blocks hij)
  sup_parts := by
    rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion, π.biUnion_blocks]
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨i, -, hemp⟩
    exact (π.nonempty_blocks i).ne_empty hemp

/-- The blocks of `π.toFinpartition` are the image of `Finset.univ` under `π.blocks`. -/
theorem parts_toFinpartition (π : OrderedSetPartition n) :
    π.toFinpartition.parts = Finset.univ.image π.blocks := by
  rfl

@[simp]
theorem blocks_mem_parts_toFinpartition (π : OrderedSetPartition n) (i : Fin π.numBlocks) :
    π.blocks i ∈ π.toFinpartition.parts :=
  Finset.mem_image_of_mem π.blocks (Finset.mem_univ i)

@[simp]
theorem card_parts_toFinpartition (π : OrderedSetPartition n) :
    #π.toFinpartition.parts = π.numBlocks := by
  rw [parts_toFinpartition, Finset.card_image_of_injective _ π.blocks_injective,
    Finset.card_univ, Fintype.card_fin]

/-- The number of blocks in an ordered set partition of `[n]` is at most `n`. -/
theorem numBlocks_le (π : OrderedSetPartition n) : π.numBlocks ≤ n := by
  have hle := π.toFinpartition.card_parts_le_card
  rwa [π.card_parts_toFinpartition, Nat.card_Icc, Nat.add_sub_cancel] at hle

@[simp]
theorem numBlocks_eq_zero_iff (π : OrderedSetPartition n) : π.numBlocks = 0 ↔ n = 0 := by
  constructor
  · intro h0
    by_contra hn
    have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨le_rfl, Nat.pos_of_ne_zero hn⟩
    rw [← π.biUnion_blocks, Finset.mem_biUnion] at h1
    obtain ⟨i, -, -⟩ := h1
    have hi := i.isLt
    omega
  · rintro rfl
    exact Nat.eq_zero_of_le_zero π.numBlocks_le

/-- Constructs the ordered set partition $B_{\sigma_1} | \dots | B_{\sigma_k}$ from an unordered
partition `P : Finpartition (Finset.Icc 1 n)` with minimum-sorted blocks `minSortedBlocks P` and a
permutation `σ : Equiv.Perm (Fin #P.parts)`. -/
@[expose]
def ofFinpartitionPerm (P : Finpartition (Finset.Icc 1 n))
    (σ : Equiv.Perm (Fin #P.parts)) : OrderedSetPartition n where
  numBlocks := #P.parts
  blocks i := minSortedBlocks P (σ i)
  nonempty_blocks i := nonempty_minSortedBlocks P (σ i)
  pairwiseDisjoint i j hij := P.disjoint
    (minSortedBlocks_mem_parts P (σ i))
    (minSortedBlocks_mem_parts P (σ j))
    (fun h ↦ hij (σ.injective (minSortedBlocks_injective P h)))
  biUnion_blocks := by
    refine Eq.trans ?_ P.biUnion_parts
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨i, hx⟩
      exact ⟨minSortedBlocks P (σ i), minSortedBlocks_mem_parts P (σ i), hx⟩
    · rintro ⟨B, hB, hx⟩
      rw [← image_univ_minSortedBlocks P, Finset.mem_image] at hB
      obtain ⟨j, -, rfl⟩ := hB
      exact ⟨σ.symm j, by simpa using hx⟩

@[simp]
theorem numBlocks_ofFinpartitionPerm (P : Finpartition (Finset.Icc 1 n))
    (σ : Equiv.Perm (Fin #P.parts)) :
    (ofFinpartitionPerm P σ).numBlocks = #P.parts := by
  rfl

@[simp]
theorem blocks_ofFinpartitionPerm (P : Finpartition (Finset.Icc 1 n))
    (σ : Equiv.Perm (Fin #P.parts)) (i : Fin #P.parts) :
    (ofFinpartitionPerm P σ).blocks i = minSortedBlocks P (σ i) := by
  rfl

@[simp]
theorem toFinpartition_ofFinpartitionPerm (P : Finpartition (Finset.Icc 1 n))
    (σ : Equiv.Perm (Fin #P.parts)) :
    (ofFinpartitionPerm P σ).toFinpartition = P := by
  ext B
  rw [parts_toFinpartition, ← image_univ_minSortedBlocks P]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

private lemma existsUnique_minSortedIndex (π : OrderedSetPartition n) (i : Fin π.numBlocks) :
    ∃! j : Fin π.numBlocks,
      minSortedBlocks π.toFinpartition (Fin.cast π.card_parts_toFinpartition.symm j) =
        π.blocks i := by
  have hmem : π.blocks i ∈ Finset.univ.image (minSortedBlocks π.toFinpartition) := by
    rw [image_univ_minSortedBlocks]
    exact π.blocks_mem_parts_toFinpartition i
  obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.1 hmem
  have hcast :
      Fin.cast π.card_parts_toFinpartition.symm (Fin.cast π.card_parts_toFinpartition j₀) = j₀ := by
    ext
    rfl
  refine ⟨Fin.cast π.card_parts_toFinpartition j₀,
    by dsimp only; rw [hcast]; exact hj₀, fun j hj ↦ ?_⟩
  have heq := minSortedBlocks_injective π.toFinpartition (hj.trans hj₀.symm)
  ext
  simpa only [Fin.val_cast] using congrArg Fin.val heq

private lemma existsUnique_blockIndex (π : OrderedSetPartition n) (j : Fin π.numBlocks) :
    ∃! i : Fin π.numBlocks,
      π.blocks i =
        minSortedBlocks π.toFinpartition (Fin.cast π.card_parts_toFinpartition.symm j) := by
  have hmem :
      minSortedBlocks π.toFinpartition (Fin.cast π.card_parts_toFinpartition.symm j) ∈
        Finset.univ.image π.blocks := by
    rw [← parts_toFinpartition]
    exact minSortedBlocks_mem_parts π.toFinpartition _
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.1 hmem
  refine ⟨i₀, hi₀, fun i hi ↦ π.blocks_injective (hi.trans hi₀.symm)⟩

/-- The unique permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,\pi.\mathrm{numBlocks})$
expressing the blocks of `π` relative to the ascending-minimum block ordering
`minSortedBlocks π.toFinpartition`, so that $\pi.\mathrm{blocks}(i) = B_{\sigma(i)}$. -/
def blockPerm (π : OrderedSetPartition n) : Equiv.Perm (Fin π.numBlocks) where
  toFun i := Fintype.choose _ (existsUnique_minSortedIndex π i)
  invFun j := Fintype.choose _ (existsUnique_blockIndex π j)
  left_inv i := by
    have h1 :
        minSortedBlocks π.toFinpartition
          (Fin.cast π.card_parts_toFinpartition.symm
            (Fintype.choose _ (existsUnique_minSortedIndex π i))) = π.blocks i :=
      Fintype.choose_spec _ (existsUnique_minSortedIndex π i)
    have h2 := Fintype.choose_spec _
      (existsUnique_blockIndex π (Fintype.choose _ (existsUnique_minSortedIndex π i)))
    exact π.blocks_injective (h2.trans h1)
  right_inv j := by
    have h1 :
        π.blocks (Fintype.choose _ (existsUnique_blockIndex π j)) =
          minSortedBlocks π.toFinpartition (Fin.cast π.card_parts_toFinpartition.symm j) :=
      Fintype.choose_spec _ (existsUnique_blockIndex π j)
    have h2 := Fintype.choose_spec _
      (existsUnique_minSortedIndex π (Fintype.choose _ (existsUnique_blockIndex π j)))
    have heq := minSortedBlocks_injective π.toFinpartition (h2.trans h1)
    exact (Fin.cast_injective _) heq

@[simp]
theorem minSortedBlocks_blockPerm (π : OrderedSetPartition n) (i : Fin π.numBlocks) :
    minSortedBlocks π.toFinpartition
      (Fin.cast π.card_parts_toFinpartition.symm (π.blockPerm i)) = π.blocks i :=
  Fintype.choose_spec _ (existsUnique_minSortedIndex π i)

@[simp]
theorem blocks_blockPerm_symm (π : OrderedSetPartition n) (j : Fin π.numBlocks) :
    π.blocks (π.blockPerm.symm j) =
      minSortedBlocks π.toFinpartition (Fin.cast π.card_parts_toFinpartition.symm j) :=
  Fintype.choose_spec _ (existsUnique_blockIndex π j)

private lemma strictMono_val_le {k : ℕ} {g : Fin k → Fin k} (hg : StrictMono g) (x : Fin k) :
    (x : ℕ) ≤ (g x : ℕ) := by
  suffices ∀ m : ℕ, ∀ y : Fin k, y.val = m → (y : ℕ) ≤ (g y : ℕ) from this x.val x rfl
  intro m
  induction m with
  | zero =>
    intro y _
    omega
  | succ m ih =>
    intro y hy
    let y' : Fin k := ⟨m, by omega⟩
    have hy' : y' < y := by
      rw [Fin.lt_def]
      dsimp [y']
      omega
    have h1 : m ≤ (g y' : ℕ) := ih y' rfl
    have h2 : (g y' : ℕ) < (g y : ℕ) := hg hy'
    omega

private lemma strictMono_perm_eq_one {k : ℕ} {τ : Equiv.Perm (Fin k)} (hτ : StrictMono τ) :
    τ = 1 := by
  have hsymm : StrictMono τ.symm := by
    intro a b hab
    by_contra hnot
    have hba : τ.symm b ≤ τ.symm a := le_of_not_gt hnot
    have hle' : b ≤ a := by simpa using hτ.monotone hba
    exact not_lt_of_ge hle' hab
  ext x
  have h1 : (x : ℕ) ≤ (τ x : ℕ) := strictMono_val_le hτ x
  have h2 : (τ x : ℕ) ≤ (x : ℕ) := by
    simpa using strictMono_val_le hsymm (τ x)
  simp only [Equiv.Perm.coe_one, id_eq]
  omega

/-- Unique characterization of `π.blockPerm`: if `σ : Equiv.Perm (Fin π.numBlocks)` arranges the
blocks `j ↦ π.blocks (σ.symm j)` in strictly increasing order of minimum elements, then
`π.blockPerm = σ`. -/
theorem blockPerm_eq_of_strictMono_min' (π : OrderedSetPartition n)
    (σ : Equiv.Perm (Fin π.numBlocks))
    (hmono : StrictMono fun j : Fin π.numBlocks ↦
      (π.blocks (σ.symm j)).min' (π.nonempty_blocks (σ.symm j))) :
    π.blockPerm = σ := by
  let τ : Equiv.Perm (Fin π.numBlocks) := σ.symm.trans π.blockPerm
  let f : Fin π.numBlocks → ℕ := fun j ↦
    (minSortedBlocks π.toFinpartition (Fin.cast π.card_parts_toFinpartition.symm j)).min'
      (nonempty_minSortedBlocks _ _)
  have hf : StrictMono f :=
    (strictMono_min'_minSortedBlocks π.toFinpartition).comp
      (fun a b hab ↦ by rwa [Fin.lt_def, Fin.val_cast, Fin.val_cast])
  have hfτ : ∀ j : Fin π.numBlocks,
      f (τ j) = (π.blocks (σ.symm j)).min' (π.nonempty_blocks (σ.symm j)) := by
    intro j
    dsimp only [f, τ, Equiv.trans_apply]
    simp_rw [minSortedBlocks_blockPerm]
  have hτ_mono : StrictMono τ := by
    intro a b hab
    have hlt : f (τ a) < f (τ b) := by
      rw [hfτ a, hfτ b]
      exact hmono hab
    by_contra hnot
    exact not_le_of_gt hlt (hf.monotone (le_of_not_gt hnot))
  have hτ_one : τ = 1 := strictMono_perm_eq_one hτ_mono
  refine Equiv.ext fun i ↦ ?_
  have hval := Equiv.Perm.ext_iff.1 hτ_one (σ i)
  simpa [τ] using hval

@[simp]
theorem blockPerm_ofFinpartitionPerm (P : Finpartition (Finset.Icc 1 n))
    (σ : Equiv.Perm (Fin #P.parts)) :
    (ofFinpartitionPerm P σ).blockPerm = σ := by
  ext i
  have h1 :
      minSortedBlocks (ofFinpartitionPerm P σ).toFinpartition
        (Fin.cast (ofFinpartitionPerm P σ).card_parts_toFinpartition.symm
          ((ofFinpartitionPerm P σ).blockPerm i)) =
      minSortedBlocks P (σ i) :=
    minSortedBlocks_blockPerm (ofFinpartitionPerm P σ) i
  have h2 := minSortedBlocks_congr (toFinpartition_ofFinpartitionPerm P σ)
    (Fin.cast (ofFinpartitionPerm P σ).card_parts_toFinpartition.symm
      ((ofFinpartitionPerm P σ).blockPerm i))
  have h3 := minSortedBlocks_injective P (h2.trans h1)
  exact congrArg Fin.val h3

@[simp]
theorem ofFinpartitionPerm_toFinpartition_blockPerm (π : OrderedSetPartition n) :
    ofFinpartitionPerm π.toFinpartition
      ((finCongr π.card_parts_toFinpartition.symm).permCongr π.blockPerm) = π := by
  refine ext_of_blocks
    (show (ofFinpartitionPerm π.toFinpartition _).numBlocks = π.numBlocks from
      π.card_parts_toFinpartition) fun i ↦ ?_
  exact minSortedBlocks_blockPerm π (Fin.cast π.card_parts_toFinpartition i)

end Basic

end OrderedSetPartition

section OrderedSetPartitionEnumeration

private lemma sigma_perm_eq {n : ℕ} {P Q : Finpartition (Finset.Icc 1 n)} (hPQ : P = Q)
    {τ : Equiv.Perm (Fin #P.parts)} {σ : Equiv.Perm (Fin #Q.parts)}
    (hval : ∀ i : Fin #P.parts,
      (τ i : ℕ) = (σ (Fin.cast (congrArg (fun R ↦ #R.parts) hPQ) i) : ℕ)) :
    (⟨P, τ⟩ : Σ R : Finpartition (Finset.Icc 1 n), Equiv.Perm (Fin #R.parts)) = ⟨Q, σ⟩ := by
  subst hPQ
  refine Sigma.ext rfl (heq_of_eq (Equiv.ext fun i ↦ Fin.ext (hval i)))

/-- Canonical equivalence between ordered set partitions of `[n]` and pairs `(P, σ)` consisting of
an unordered partition `P : Finpartition (Finset.Icc 1 n)` and a permutation
`σ : Equiv.Perm (Fin #P.parts)` of its minimum-sorted blocks. -/
def orderedSetPartitionEquivSigmaPerm (n : ℕ) :
    OrderedSetPartition n ≃
      Σ P : Finpartition (Finset.Icc 1 n), Equiv.Perm (Fin #P.parts) where
  toFun π := ⟨π.toFinpartition, (finCongr π.card_parts_toFinpartition.symm).permCongr π.blockPerm⟩
  invFun p := OrderedSetPartition.ofFinpartitionPerm p.1 p.2
  left_inv π := OrderedSetPartition.ofFinpartitionPerm_toFinpartition_blockPerm π
  right_inv := fun ⟨P, σ⟩ ↦ by
    refine sigma_perm_eq (OrderedSetPartition.toFinpartition_ofFinpartitionPerm P σ) fun i ↦ ?_
    dsimp only [Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
    have hσ := OrderedSetPartition.blockPerm_ofFinpartitionPerm P σ
    exact congrArg (fun ρ : Equiv.Perm (Fin #P.parts) ↦
      (ρ (Fin.cast (OrderedSetPartition.ofFinpartitionPerm P σ).card_parts_toFinpartition i) :
        ℕ)) hσ

@[simp]
theorem orderedSetPartitionEquivSigmaPerm_apply_fst {n : ℕ} (π : OrderedSetPartition n) :
    (orderedSetPartitionEquivSigmaPerm n π).1 = π.toFinpartition := by rfl

@[simp]
theorem orderedSetPartitionEquivSigmaPerm_symm_apply {n : ℕ}
    (p : Σ P : Finpartition (Finset.Icc 1 n), Equiv.Perm (Fin #P.parts)) :
    (orderedSetPartitionEquivSigmaPerm n).symm p =
      OrderedSetPartition.ofFinpartitionPerm p.1 p.2 := by rfl

/-- Finite-type instance on `OrderedSetPartition n` induced by
`orderedSetPartitionEquivSigmaPerm n`. -/
instance instFintypeOrderedSetPartition (n : ℕ) : Fintype (OrderedSetPartition n) :=
  Fintype.ofEquiv _ (orderedSetPartitionEquivSigmaPerm n).symm

private lemma card_parts_mem_range_succ {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    #P.parts ∈ Finset.range (n + 1) := by
  have hle := P.card_parts_le_card
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
  exact Finset.mem_range.2 (Nat.lt_succ_of_le hle)

/-- The number of ordered set partitions of $[n] = \{1, \dots, n\}$ equals the $n$-th ordered Bell
(Fubini) number $w_n = \sum_{k=0}^n k! \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem card_orderedSetPartition (n : ℕ) :
    Fintype.card (OrderedSetPartition n) = Nat.orderedBell n := by
  rw [Fintype.card_congr (orderedSetPartitionEquivSigmaPerm n), Fintype.card_sigma]
  simp_rw [Fintype.card_perm, Fintype.card_fin]
  let u : Finset (Finpartition (Finset.Icc 1 n)) := Finset.univ
  have hmaps : ∀ P ∈ u, #P.parts ∈ Finset.range (n + 1) :=
    fun P _ ↦ card_parts_mem_range_succ P
  change ∑ P ∈ u, (#P.parts).factorial = Nat.orderedBell n
  rw [← Finset.sum_fiberwise_of_maps_to hmaps,
    Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∑ P ∈ u with #P.parts = k, (#P.parts).factorial =
        ∑ _P ∈ u with #_P.parts = k, k.factorial :=
    Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.1 hP).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, Finpartition.card_filter_card_parts_eq,
    Nat.card_Icc, Nat.add_sub_cancel, mul_comm]

/-- There are $w_3 = 13$ ordered set partitions of $[3] = \{1, 2, 3\}$. -/
theorem card_orderedSetPartition_three : Fintype.card (OrderedSetPartition 3) = 13 := by
  rw [card_orderedSetPartition, Nat.orderedBell_three]

end OrderedSetPartitionEnumeration

/-! ### 3. Fibonacci-ordered partitions and Fibonacci-Fubini numbers -/

private lemma isBandwidthOne_permCongr_finCongr {a b : ℕ} (h : a = b)
    (σ : Equiv.Perm (Fin a)) :
    ((finCongr h).permCongr σ).IsBandwidthOne ↔ σ.IsBandwidthOne := by
  subst h
  have hrefl : (finCongr rfl).permCongr σ = σ := by ext i; simp
  rw [hrefl]

namespace OrderedSetPartition

section IsFibonacciOrdered

variable {n : ℕ}

/-- An ordered set partition $\pi = B_{\sigma_1} | \dots | B_{\sigma_k}$ of $[n]$ is
*Fibonacci-ordered* if its block permutation $\sigma = \pi.\mathrm{blockPerm}$ has bandwidth at most
$1$, i.e., $|\sigma_i - i| \le 1$ for every block index $i$. -/
def IsFibonacciOrdered (π : OrderedSetPartition n) : Prop :=
  π.blockPerm.IsBandwidthOne

theorem isFibonacciOrdered_def (π : OrderedSetPartition n) :
    π.IsFibonacciOrdered ↔ π.blockPerm.IsBandwidthOne := by rfl

@[simp, grind =]
theorem isFibonacciOrdered_iff (π : OrderedSetPartition n) :
    π.IsFibonacciOrdered ↔ π.blockPerm.IsBandwidthOne := by rfl

/-- Decidability of `OrderedSetPartition.IsFibonacciOrdered`. -/
instance instDecidablePredIsFibonacciOrdered :
    DecidablePred (IsFibonacciOrdered (n := n)) :=
  fun π ↦ inferInstanceAs (Decidable π.blockPerm.IsBandwidthOne)

@[simp high]
theorem isFibonacciOrdered_ofFinpartitionPerm_iff (P : Finpartition (Finset.Icc 1 n))
    (σ : Equiv.Perm (Fin #P.parts)) :
    (ofFinpartitionPerm P σ).IsFibonacciOrdered ↔ σ.IsBandwidthOne := by
  rw [isFibonacciOrdered_iff, blockPerm_ofFinpartitionPerm]; exact Iff.rfl

end IsFibonacciOrdered

end OrderedSetPartition

section FibonacciFubini

private lemma sigma_subtype_isBandwidthOne_eq {n : ℕ} {P Q : Finpartition (Finset.Icc 1 n)}
    (hPQ : P = Q)
    {τ : {ρ : Equiv.Perm (Fin #P.parts) // ρ.IsBandwidthOne}}
    {σ : {ρ : Equiv.Perm (Fin #Q.parts) // ρ.IsBandwidthOne}}
    (hval : ∀ i : Fin #P.parts,
      (τ.1 i : ℕ) = (σ.1 (Fin.cast (congrArg (fun R ↦ #R.parts) hPQ) i) : ℕ)) :
    (⟨P, τ⟩ :
      Σ R : Finpartition (Finset.Icc 1 n),
        {ρ : Equiv.Perm (Fin #R.parts) // ρ.IsBandwidthOne}) = ⟨Q, σ⟩ := by
  subst hPQ
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Equiv.ext fun i ↦ Fin.ext (hval i))))

/-- The type of Fibonacci-ordered set partitions of $[n] = \{1, \dots, n\}$. -/
@[expose]
def FibonacciOrderedPartition (n : ℕ) : Type :=
  {π : OrderedSetPartition n // π.IsFibonacciOrdered}

/-- Decidable equality on `FibonacciOrderedPartition n`. -/
instance instDecidableEqFibonacciOrderedPartition (n : ℕ) :
    DecidableEq (FibonacciOrderedPartition n) :=
  inferInstanceAs (DecidableEq {π : OrderedSetPartition n // π.IsFibonacciOrdered})

/-- Finite-type instance on `FibonacciOrderedPartition n`. -/
instance instFintypeFibonacciOrderedPartition (n : ℕ) :
    Fintype (FibonacciOrderedPartition n) :=
  inferInstanceAs (Fintype {π : OrderedSetPartition n // π.IsFibonacciOrdered})

/-- Canonical equivalence between Fibonacci-ordered set partitions of $[n]$ and dependent pairs
`(P, σ)` consisting of an unordered partition `P : Finpartition (Finset.Icc 1 n)` and a
bandwidth-one block permutation `σ : {σ : Equiv.Perm (Fin #P.parts) // σ.IsBandwidthOne}`. -/
def fibonacciOrderedPartitionEquivSigma (n : ℕ) :
    FibonacciOrderedPartition n ≃
      Σ P : Finpartition (Finset.Icc 1 n),
        {σ : Equiv.Perm (Fin #P.parts) // σ.IsBandwidthOne} where
  toFun π :=
    ⟨π.1.toFinpartition,
      ⟨(finCongr π.1.card_parts_toFinpartition.symm).permCongr π.1.blockPerm,
        (isBandwidthOne_permCongr_finCongr π.1.card_parts_toFinpartition.symm
          π.1.blockPerm).mpr ((OrderedSetPartition.isFibonacciOrdered_def π.1).mp π.2)⟩⟩
  invFun p :=
    ⟨OrderedSetPartition.ofFinpartitionPerm p.1 p.2.1,
      (OrderedSetPartition.isFibonacciOrdered_ofFinpartitionPerm_iff p.1 p.2.1).mpr p.2.2⟩
  left_inv π := Subtype.ext (OrderedSetPartition.ofFinpartitionPerm_toFinpartition_blockPerm π.1)
  right_inv := fun ⟨P, ⟨σ, hσ⟩⟩ ↦ by
    refine sigma_subtype_isBandwidthOne_eq
      (OrderedSetPartition.toFinpartition_ofFinpartitionPerm P σ) fun i ↦ ?_
    dsimp only [Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
    have hperm := OrderedSetPartition.blockPerm_ofFinpartitionPerm P σ
    exact congrArg (fun ρ : Equiv.Perm (Fin #P.parts) ↦
      (ρ (Fin.cast (OrderedSetPartition.ofFinpartitionPerm P σ).card_parts_toFinpartition i) :
        ℕ)) hperm

@[simp]
theorem fibonacciOrderedPartitionEquivSigma_apply_fst {n : ℕ}
    (π : FibonacciOrderedPartition n) :
    (fibonacciOrderedPartitionEquivSigma n π).1 = π.1.toFinpartition := by rfl

@[simp]
theorem fibonacciOrderedPartitionEquivSigma_symm_apply_coe {n : ℕ}
    (p : Σ P : Finpartition (Finset.Icc 1 n),
      {σ : Equiv.Perm (Fin #P.parts) // σ.IsBandwidthOne}) :
    ((fibonacciOrderedPartitionEquivSigma n).symm p).1 =
      OrderedSetPartition.ofFinpartitionPerm p.1 p.2.1 := by rfl

/-- Canonical equivalence stratifying Fibonacci-ordered set partitions of $[n]$ with `k` blocks into
`k`-block unordered partitions of $[n]` paired with bandwidth-one permutations on `Fin k`. -/
def fibonacciOrderedPartitionBlocksEquiv (n k : ℕ) :
    {π : FibonacciOrderedPartition n // π.1.numBlocks = k} ≃
      {P : Finpartition (Finset.Icc 1 n) // #P.parts = k} ×
        {σ : Equiv.Perm (Fin k) // σ.IsBandwidthOne} where
  toFun x :=
    (⟨x.1.1.toFinpartition, x.1.1.card_parts_toFinpartition.trans x.2⟩,
      ⟨(finCongr x.2).permCongr x.1.1.blockPerm,
        (isBandwidthOne_permCongr_finCongr x.2 x.1.1.blockPerm).mpr
          ((OrderedSetPartition.isFibonacciOrdered_def x.1.1).mp x.1.2)⟩)
  invFun y :=
    ⟨⟨OrderedSetPartition.ofFinpartitionPerm y.1.1
        ((finCongr y.1.2.symm).permCongr y.2.1),
      (OrderedSetPartition.isFibonacciOrdered_ofFinpartitionPerm_iff y.1.1 _).mpr
        ((isBandwidthOne_permCongr_finCongr y.1.2.symm y.2.1).mpr y.2.2)⟩,
      y.1.2⟩
  left_inv := fun ⟨⟨π, hπ⟩, hk⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext; dsimp only
    have hcomp :
        (finCongr (π.card_parts_toFinpartition.trans hk).symm).permCongr
          ((finCongr hk).permCongr π.blockPerm) =
          (finCongr π.card_parts_toFinpartition.symm).permCongr π.blockPerm := by
      ext i; simp
    rw [hcomp, OrderedSetPartition.ofFinpartitionPerm_toFinpartition_blockPerm]
  right_inv := fun ⟨⟨P, hP⟩, ⟨σ, hσ⟩⟩ ↦ by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact OrderedSetPartition.toFinpartition_ofFinpartitionPerm P _
    · dsimp only
      have hperm := OrderedSetPartition.blockPerm_ofFinpartitionPerm P
        ((finCongr hP.symm).permCongr σ)
      ext i
      dsimp only [Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
      have hi := congrArg (fun ρ : Equiv.Perm (Fin #P.parts) ↦
        (ρ (Fin.cast hP.symm i) : ℕ)) hperm
      exact hi.trans (by simp)

@[simp]
theorem fibonacciOrderedPartitionBlocksEquiv_apply_fst_coe {n k : ℕ}
    (x : {π : FibonacciOrderedPartition n // π.1.numBlocks = k}) :
    ((fibonacciOrderedPartitionBlocksEquiv n k x).1).1 = x.1.1.toFinpartition := by rfl

@[simp]
theorem fibonacciOrderedPartitionBlocksEquiv_apply_snd_coe {n k : ℕ}
    (x : {π : FibonacciOrderedPartition n // π.1.numBlocks = k}) :
    ((fibonacciOrderedPartitionBlocksEquiv n k x).2).1 =
      (finCongr x.2).permCongr x.1.1.blockPerm := by rfl

@[simp]
theorem fibonacciOrderedPartitionBlocksEquiv_symm_apply_coe {n k : ℕ}
    (y : {P : Finpartition (Finset.Icc 1 n) // #P.parts = k} ×
      {σ : Equiv.Perm (Fin k) // σ.IsBandwidthOne}) :
    (((fibonacciOrderedPartitionBlocksEquiv n k).symm y).1).1 =
      OrderedSetPartition.ofFinpartitionPerm y.1.1
        ((finCongr y.1.2.symm).permCongr y.2.1) := by rfl

/-- The $n$-th *Fibonacci-Fubini number* $\mathcal{F}_n$, defined combinatorially as the total
number of Fibonacci-ordered set partitions of $[n] = \{1, \dots, n\}$. -/
def fibFubini (n : ℕ) : ℕ :=
  Fintype.card (FibonacciOrderedPartition n)

theorem fibFubini_def (n : ℕ) : fibFubini n = Fintype.card (FibonacciOrderedPartition n) := by rfl

/-- The number of Fibonacci-ordered set partitions of $[n]$ into exactly $k$ blocks equals
$F_{k+1} \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem card_fibonacciOrderedPartition_numBlocks_eq (n k : ℕ) :
    Fintype.card {π : FibonacciOrderedPartition n // π.1.numBlocks = k} =
      Nat.fib (k + 1) * n.stirlingSecond k := by
  rw [Fintype.card_congr (fibonacciOrderedPartitionBlocksEquiv n k), Fintype.card_prod,
    Fintype.card_subtype, Fintype.card_subtype, Finpartition.card_filter_card_parts_eq,
    Nat.card_Icc, Nat.add_sub_cancel, Equiv.Perm.card_filter_isBandwidthOne, mul_comm]

/-- **Stirling--Fibonacci formula for Fibonacci-Fubini numbers**: for every $n \in \mathbb{N}$,
$\mathcal{F}_n = \sum_{k=0}^n F_{k+1} \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem fibFubini_eq_sum_fib_mul_stirlingSecond (n : ℕ) :
    fibFubini n = ∑ k ∈ Finset.range (n + 1), Nat.fib (k + 1) * n.stirlingSecond k := by
  rw [fibFubini_def, Fintype.card_congr (fibonacciOrderedPartitionEquivSigma n), Fintype.card_sigma]
  have hbw : ∀ P : Finpartition (Finset.Icc 1 n),
      Fintype.card {σ : Equiv.Perm (Fin #P.parts) // σ.IsBandwidthOne} =
        Nat.fib (#P.parts + 1) := fun P ↦ by
    rw [Fintype.card_subtype, Equiv.Perm.card_filter_isBandwidthOne]
  simp_rw [hbw]
  let u : Finset (Finpartition (Finset.Icc 1 n)) := Finset.univ
  have hmaps : ∀ P ∈ u, #P.parts ∈ Finset.range (n + 1) :=
    fun P _ ↦ card_parts_mem_range_succ P
  change ∑ P ∈ u, Nat.fib (#P.parts + 1) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∑ P ∈ u with #P.parts = k, Nat.fib (#P.parts + 1) =
        ∑ _P ∈ u with #_P.parts = k, Nat.fib (k + 1) :=
    Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.1 hP).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, Finpartition.card_filter_card_parts_eq,
    Nat.card_Icc, Nat.add_sub_cancel, mul_comm]

end FibonacciFubini

/-! ### 4. Lucas Binet formula, Lucas-Fubini numbers, evaluations, and witnesses -/

section LucasFubini

/-- **Binet's formula for the Lucas numbers**: for every $n \in \mathbb{N}$,
$L_n = \varphi^n + \psi^n$, where $\varphi = (1 + \sqrt{5}) / 2$ is `Real.goldenRatio` and
$\psi = (1 - \sqrt{5}) / 2$ is `Real.goldenConj`. -/
theorem coe_lucas_eq (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.lucas_zero]
    norm_num
  | one =>
    rw [Nat.lucas_one, pow_one, pow_one, Real.goldenRatio_add_goldenConj, Nat.cast_one]
  | more n ih0 ih1 =>
    rw [Nat.lucas_add_two, Nat.cast_add, ih0, ih1]
    calc
      Real.goldenRatio ^ n + Real.goldenConj ^ n +
          (Real.goldenRatio ^ (n + 1) + Real.goldenConj ^ (n + 1))
        = Real.goldenRatio ^ n * (Real.goldenRatio + 1) +
            Real.goldenConj ^ n * (Real.goldenConj + 1) := by ring
      _ = Real.goldenRatio ^ n * Real.goldenRatio ^ 2 +
            Real.goldenConj ^ n * Real.goldenConj ^ 2 := by
          rw [Real.goldenRatio_sq, Real.goldenConj_sq]
      _ = Real.goldenRatio ^ (n + 2) + Real.goldenConj ^ (n + 2) := by ring

/-- The $n$-th *Lucas-Fubini number* $\mathcal{L}_n = \sum_{k=0}^n L_{k+1}
\genfrac{\{}{\}}{0pt}{}{n}{k}$, defined analogously to the Stirling expansion of the
Fibonacci-Fubini numbers using the companion Lucas sequence `Nat.lucas`. -/
def lucasFubini (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.lucas (k + 1) * n.stirlingSecond k

theorem lucasFubini_def (n : ℕ) :
    lucasFubini n = ∑ k ∈ Finset.range (n + 1), Nat.lucas (k + 1) * n.stirlingSecond k := by rfl

@[simp] theorem fibFubini_zero : fibFubini 0 = 1 := by
  rw [fibFubini_eq_sum_fib_mul_stirlingSecond]; decide

@[simp] theorem fibFubini_one : fibFubini 1 = 1 := by
  rw [fibFubini_eq_sum_fib_mul_stirlingSecond]; decide

@[simp] theorem fibFubini_two : fibFubini 2 = 3 := by
  rw [fibFubini_eq_sum_fib_mul_stirlingSecond]; decide

@[simp] theorem fibFubini_three : fibFubini 3 = 10 := by
  rw [fibFubini_eq_sum_fib_mul_stirlingSecond]; decide

@[simp] theorem fibFubini_four : fibFubini 4 = 38 := by
  rw [fibFubini_eq_sum_fib_mul_stirlingSecond]; decide

@[simp] theorem lucasFubini_zero : lucasFubini 0 = 1 := by
  simp only [lucasFubini_def, Finset.sum_range_succ, Finset.sum_range_zero, Nat.lucas_one,
    zero_add]; decide

@[simp] theorem lucasFubini_one : lucasFubini 1 = 3 := by
  simp only [lucasFubini_def, Finset.sum_range_succ, Finset.sum_range_zero, Nat.lucas_add_two,
    Nat.lucas_one, Nat.lucas_zero, zero_add]; decide

@[simp] theorem lucasFubini_two : lucasFubini 2 = 7 := by
  simp only [lucasFubini_def, Finset.sum_range_succ, Finset.sum_range_zero, Nat.lucas_add_two,
    Nat.lucas_one, Nat.lucas_zero, zero_add]; decide

@[simp] theorem lucasFubini_three : lucasFubini 3 = 22 := by
  simp only [lucasFubini_def, Finset.sum_range_succ, Finset.sum_range_zero, Nat.lucas_add_two,
    Nat.lucas_one, Nat.lucas_zero, zero_add]; decide

@[simp] theorem lucasFubini_four : lucasFubini 4 = 84 := by
  simp only [lucasFubini_def, Finset.sum_range_succ, Finset.sum_range_zero, Nat.lucas_add_two,
    Nat.lucas_one, Nat.lucas_zero, zero_add]; decide

/-- Sequence-table verification for the Fibonacci-Fubini and Lucas-Fubini numbers across
$0 \le n \le 7$:
$(\mathcal{F}_n)_{0 \le n \le 7} = (1, 1, 3, 10, 38, 164, 791, 4194)$ and
$(\mathcal{L}_n)_{0 \le n \le 7} = (1, 3, 7, 22, 84, 366, 1771, 9388)$. -/
theorem fibFubini_lucasFubini_table :
    [0, 1, 2, 3, 4, 5, 6, 7].map fibFubini = [1, 1, 3, 10, 38, 164, 791, 4194] ∧
      [0, 1, 2, 3, 4, 5, 6, 7].map lucasFubini = [1, 3, 7, 22, 84, 366, 1771, 9388] := by
  refine ⟨?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, fibFubini_eq_sum_fib_mul_stirlingSecond]; decide
  · simp only [List.map_cons, List.map_nil, lucasFubini_def, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_zero, zero_add]; decide

/-- The singleton-block ordered partition $\{1\} | \{2\} | \{4\} | \{3\}$ of $[4]$. -/
@[expose]
def partition1243 : OrderedSetPartition 4 where
  numBlocks := 4
  blocks := ![{1}, {2}, {4}, {3}]
  nonempty_blocks i := by fin_cases i <;> decide
  pairwiseDisjoint i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  biUnion_blocks := by decide

/-- The singleton-block ordered partition $\{1\} | \{4\} | \{2\} | \{3\}$ of $[4]$. -/
@[expose]
def partition1423 : OrderedSetPartition 4 where
  numBlocks := 4
  blocks := ![{1}, {4}, {2}, {3}]
  nonempty_blocks i := by fin_cases i <;> decide
  pairwiseDisjoint i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  biUnion_blocks := by decide

private lemma numBlocks_partition1243_eq : (4 : ℕ) = partition1243.numBlocks := rfl

private lemma numBlocks_partition1423_eq : (4 : ℕ) = partition1423.numBlocks := rfl

private lemma blockPerm_partition1243 :
    partition1243.blockPerm =
      (finCongr numBlocks_partition1243_eq).permCongr
        (Equiv.swap (2 : Fin 4) 3 : Equiv.Perm (Fin 4)) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (2 : Fin 4) 3
  have hstep : ∀ a' b' : Fin 4, a' < b' →
      (![({1} : Finset ℕ), {2}, {4}, {3}] (σ.symm a')).min'
        (partition1243.nonempty_blocks (σ.symm a')) <
      (![({1} : Finset ℕ), {2}, {4}, {3}] (σ.symm b')).min'
        (partition1243.nonempty_blocks (σ.symm b')) := by
    intro a' b' hab'; fin_cases a' <;> fin_cases b' <;> revert hab' <;> decide
  exact OrderedSetPartition.blockPerm_eq_of_strictMono_min' partition1243
    ((finCongr numBlocks_partition1243_eq).permCongr σ)
    (fun a b hab ↦ hstep ⟨a.val, a.isLt⟩ ⟨b.val, b.isLt⟩ hab)

private lemma blockPerm_partition1423 :
    partition1423.blockPerm =
      (finCongr numBlocks_partition1423_eq).permCongr
        (Equiv.swap (1 : Fin 4) 3 * Equiv.swap (2 : Fin 4) 3) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) 3 * Equiv.swap (2 : Fin 4) 3
  have hstep : ∀ a' b' : Fin 4, a' < b' →
      (![({1} : Finset ℕ), {4}, {2}, {3}] (σ.symm a')).min'
        (partition1423.nonempty_blocks (σ.symm a')) <
      (![({1} : Finset ℕ), {4}, {2}, {3}] (σ.symm b')).min'
        (partition1423.nonempty_blocks (σ.symm b')) := by
    intro a' b' hab'; fin_cases a' <;> fin_cases b' <;> revert hab' <;> decide
  exact OrderedSetPartition.blockPerm_eq_of_strictMono_min' partition1423
    ((finCongr numBlocks_partition1423_eq).permCongr σ)
    (fun a b hab ↦ hstep ⟨a.val, a.isLt⟩ ⟨b.val, b.isLt⟩ hab)

/-- Concrete positive witness: the ordered partition $\{1\} | \{2\} | \{4\} | \{3\}$ of $[4]$ is
Fibonacci-ordered. -/
theorem isFibonacciOrdered_partition1243 : partition1243.IsFibonacciOrdered := by
  rw [OrderedSetPartition.isFibonacciOrdered_iff, blockPerm_partition1243,
    isBandwidthOne_permCongr_finCongr, Equiv.Perm.isBandwidthOne_iff]
  intro i; fin_cases i <;> decide

/-- Concrete negative witness: the ordered partition $\{1\} | \{4\} | \{2\} | \{3\}$ of $[4]$ is
not Fibonacci-ordered because the block $\{4\}$ at position $2$ has canonical index $4$
($|4 - 2| = 2 > 1$). -/
theorem not_isFibonacciOrdered_partition1423 : ¬ partition1423.IsFibonacciOrdered := by
  rw [OrderedSetPartition.isFibonacciOrdered_iff, blockPerm_partition1423,
    isBandwidthOne_permCongr_finCongr, Equiv.Perm.isBandwidthOne_iff]
  push Not; exact ⟨1, by decide⟩

end LucasFubini

/-! ### 5. Fibonacci-Fubini arithmetic triangle -/

section FibFubiniTriangle

/-- Entry $\mathcal{F}(n, k) = F_{k+1} \genfrac{\{}{\}}{0pt}{}{n}{k}$ of the Fibonacci-Fubini
arithmetic triangle $\mathcal{T}_{FF}$ for $n, k \in \mathbb{N}$. -/
def fibFubiniTriangle (n k : ℕ) : ℕ :=
  Nat.fib (k + 1) * n.stirlingSecond k

theorem fibFubiniTriangle_def (n k : ℕ) :
    fibFubiniTriangle n k = Nat.fib (k + 1) * n.stirlingSecond k := by rfl

@[simp high, grind =]
theorem fibFubiniTriangle_zero_zero : fibFubiniTriangle 0 0 = 1 := by
  simp [fibFubiniTriangle_def]

@[simp, grind =]
theorem fibFubiniTriangle_zero_succ (k : ℕ) : fibFubiniTriangle 0 (k + 1) = 0 := by
  simp [fibFubiniTriangle_def]

@[simp, grind =]
theorem fibFubiniTriangle_succ_zero (n : ℕ) : fibFubiniTriangle (n + 1) 0 = 0 := by
  simp [fibFubiniTriangle_def]

/-- Entries of the Fibonacci-Fubini triangle vanish strictly above the main diagonal ($n < k$). -/
theorem fibFubiniTriangle_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    fibFubiniTriangle n k = 0 := by
  rw [fibFubiniTriangle_def, Nat.stirlingSecond_eq_zero_of_lt h, mul_zero]

@[simp]
theorem fibFubiniTriangle_self (n : ℕ) : fibFubiniTriangle n n = Nat.fib (n + 1) := by
  rw [fibFubiniTriangle_def, Nat.stirlingSecond_self, mul_one]

@[simp]
theorem fibFubiniTriangle_succ_one (n : ℕ) : fibFubiniTriangle (n + 1) 1 = 1 := by
  rw [fibFubiniTriangle_def, Nat.stirlingSecond_one_right]; rfl

/-- Combinatorial interpretation of the Fibonacci-Fubini triangle entry $\mathcal{F}(n, k)$ as the
number of Fibonacci-ordered set partitions of $[n]$ into $k$ blocks. -/
theorem card_fibonacciOrderedPartition_numBlocks_eq_fibFubiniTriangle (n k : ℕ) :
    Fintype.card {π : FibonacciOrderedPartition n // π.1.numBlocks = k} =
      fibFubiniTriangle n k := by
  rw [card_fibonacciOrderedPartition_numBlocks_eq, fibFubiniTriangle_def]

/-- Each Fibonacci-Fubini number $\mathcal{F}_n$ equals the $n$-th row sum
$\sum_{k=0}^n \mathcal{F}(n, k)$ of the Fibonacci-Fubini triangle. -/
theorem fibFubini_eq_sum_fibFubiniTriangle (n : ℕ) :
    fibFubini n = ∑ k ∈ Finset.range (n + 1), fibFubiniTriangle n k := by
  simp_rw [fibFubiniTriangle_def, fibFubini_eq_sum_fib_mul_stirlingSecond]

end FibFubiniTriangle

end Papers.arxiv_2407_04409
