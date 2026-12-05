module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Acharyya,
   "Type B Set partitions, an analogue of restricted growth functions",
   arXiv:2404.14439 (v1), https://arxiv.org/abs/2404.14439v1.
   Original paper copyright (c) 2024 Amrita Acharyya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Partition.Finpartition

/-!
# Type B Ordered and Standard Signed Set Partitions and Statistics

This module defines the signed ground set $\langle n \rangle = \{-n, \dots, n\} \subset \mathbb{Z}$,
ordered signed (type B) set partitions $S_B^o(\langle n \rangle, k)$, standard signed set
partitions $S_B(\langle n \rangle, k)$, block extreme magnitudes $m_i = \min |S_i|$ and
$M_i = \max |S_i|$, Sagan--Swanson's inversion statistic $\mathrm{inv}$, and Acharyya's ten type B
analogues of Steingrímsson's statistics (together with unguarded-left variants $los_{B'},
lob_{B'}$) (`arXiv:2404.14439v1`, Section 2, lines 212--276).

## Main declarations

- `Papers.arxiv_2404_14439.signedRange`: the signed interval $\langle n \rangle = [-n, n]$.
- `OrderedSignedPartition`: ordered type B partition $\omega \in S_B^o(\langle n \rangle, k)$
  into $2k + 1$ nonempty blocks, with `Finpartition`, `Fintype`, `minAbs`, `maxAbs`, and `blockOf`.
- `StandardSignedPartition`: standard type B partition $\rho \in S_B(\langle n \rangle, k)$ with
  $m_{2i} \in S_{2i}$ and $0 = m_0 < m_2 < \cdots < m_{2k}$.
- `OrderedSignedPartition.inv`, `rosB`, `robB`, `rcsB`, `rcbB`, `losB`, `losB'`, `lobB`, `lobB'`,
  `lcsB`, `lcbB`, `rsbB`, `lsbB`: Sagan--Swanson and Acharyya type B partition statistics.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.14439v1`, lines 212--276):
- Sagan--Swanson signed partitions & standard form (lines 212--232): `signedRange`,
  `OrderedSignedPartition`, `OrderedSignedPartition.IsStandard`, `StandardSignedPartition`.
- Sagan--Swanson inversions & ordered signed partitions (lines 233--250):
  `OrderedSignedPartition.inv`, `OrderedSignedPartition`.
- Ten type B Steingrímsson statistics (Definition 12, lines 261--276; lines 297, 330):
  `OrderedSignedPartition.rosB`--`OrderedSignedPartition.lsbB`, `losB'`, `lobB'`.
-/

@[expose] public section

namespace Papers.arxiv_2404_14439

open scoped Finset

/-! ### 1. The Signed Interval ⟨n⟩ -/

/-- The signed integer interval $\langle n \rangle = \{-n, \ldots, 0, \ldots, n\} \subset
\mathbb{Z}$. -/
def signedRange (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)

lemma signedRange_def (n : ℕ) : signedRange n = Finset.Icc (-(n : ℤ)) (n : ℤ) := rfl

@[simp, grind =]
lemma mem_signedRange_iff (n : ℕ) (x : ℤ) :
    x ∈ signedRange n ↔ -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := Finset.mem_Icc

lemma zero_mem_signedRange (n : ℕ) : (0 : ℤ) ∈ signedRange n := by
  rw [mem_signedRange_iff]; omega

lemma neg_mem_signedRange_iff (n : ℕ) (x : ℤ) :
    -x ∈ signedRange n ↔ x ∈ signedRange n := by
  simp only [mem_signedRange_iff]; omega

lemma natAbs_le_of_mem_signedRange {n : ℕ} {x : ℤ} (hx : x ∈ signedRange n) :
    x.natAbs ≤ n := by
  rw [mem_signedRange_iff] at hx; omega

lemma mem_signedRange_of_natAbs_le {n : ℕ} {x : ℤ} (hx : x.natAbs ≤ n) :
    x ∈ signedRange n := by
  rw [mem_signedRange_iff]; omega

@[simp]
lemma signedRange_zero : signedRange 0 = {0} := by
  ext x; simp only [mem_signedRange_iff, Finset.mem_singleton]; omega

/-! ### 2. Ordered and Standard Signed Set Partitions -/

/-- An ordered signed (type B) set partition of $\langle n \rangle$ into $2k + 1$ nonempty
pairwise disjoint blocks $S_0 / S_1 / \cdots / S_{2k}$ with $0 \in S_0 = -S_0$ and
$S_{2i} = -S_{2i-1}$ for $1 \le i \le k$, representing an element of $S_B^o(\langle n \rangle, k)$.
-/
@[ext]
structure OrderedSignedPartition (n k : ℕ) where
  /-- Indexed sequence of $2k + 1$ blocks $S_0, S_1, \ldots, S_{2k}$. -/
  blocks : Fin (2 * k + 1) → Finset ℤ
  /-- Every block is nonempty. -/
  nonempty : ∀ i : Fin (2 * k + 1), (blocks i).Nonempty
  /-- Distinct blocks are disjoint. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (blocks i) (blocks j)
  /-- The union of all blocks is $\langle n \rangle$. -/
  biUnion_eq : Finset.univ.biUnion blocks = signedRange n
  /-- $0 \in S_0$. -/
  zero_mem_zeroBlock : (0 : ℤ) ∈ blocks 0
  /-- $S_0$ is symmetric under negation: $x \in S_0 \implies -x \in S_0$. -/
  neg_mem_zeroBlock : ∀ {x : ℤ}, x ∈ blocks 0 → -x ∈ blocks 0
  /-- Each pair satisfies $S_{2i+2} = -S_{2i+1}$ (1-indexed $S_{2j} = -S_{2j-1}$). -/
  pair_neg_eq : ∀ i : Fin k,
    blocks ⟨2 * i.1 + 2, by omega⟩ = (blocks ⟨2 * i.1 + 1, by omega⟩).image Neg.neg
  deriving DecidableEq

namespace OrderedSignedPartition

lemma subset_signedRange {n k : ℕ} (π : OrderedSignedPartition n k) (i : Fin (2 * k + 1)) :
    π.blocks i ⊆ signedRange n := fun _ hx ↦
  π.biUnion_eq ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩

lemma blocks_injective {n k : ℕ} (π : OrderedSignedPartition n k) :
    Function.Injective π.blocks := by
  intro i j hij; by_contra hne
  have hdisj : Disjoint (π.blocks i) (π.blocks j) := π.pairwiseDisjoint hne
  rw [hij, disjoint_self, Finset.bot_eq_empty] at hdisj
  exact (π.nonempty j).ne_empty hdisj

/-- Equivalence between `OrderedSignedPartition n k` and valid tuples of subsets of
`signedRange n`. -/
def equivPowersetTuple (n k : ℕ) :
    OrderedSignedPartition n k ≃
      {f : Fin (2 * k + 1) → (signedRange n).powerset //
        (∀ i, (f i).1.Nonempty) ∧
        (∀ i j : Fin (2 * k + 1), i ≠ j → Disjoint (f i).1 (f j).1) ∧
        Finset.univ.biUnion (fun i ↦ (f i).1) = signedRange n ∧
        (0 : ℤ) ∈ (f 0).1 ∧
        (∀ x ∈ (f 0).1, -x ∈ (f 0).1) ∧
        (∀ i : Fin k, (f ⟨2 * i.1 + 2, by omega⟩).1 =
          ((f ⟨2 * i.1 + 1, by omega⟩).1).image Neg.neg)} where
  toFun π := ⟨fun i ↦ ⟨π.blocks i, Finset.mem_powerset.mpr (π.subset_signedRange i)⟩,
    π.nonempty, fun _ _ h ↦ π.pairwiseDisjoint h, π.biUnion_eq, π.zero_mem_zeroBlock,
    fun _ hx ↦ π.neg_mem_zeroBlock hx, π.pair_neg_eq⟩
  invFun f := ⟨fun i ↦ (f.1 i).1, f.2.1, fun _ _ h ↦ f.2.2.1 _ _ h, f.2.2.2.1, f.2.2.2.2.1,
    fun hx ↦ f.2.2.2.2.2.1 _ hx, f.2.2.2.2.2.2⟩
  left_inv π := by ext i x; rfl
  right_inv f := by ext i x; rfl

/-- Constructive `Fintype` instance on $S_B^o(\langle n \rangle, k)$. -/
instance instFintype (n k : ℕ) : Fintype (OrderedSignedPartition n k) :=
  Fintype.ofEquiv _ (equivPowersetTuple n k).symm

section BasicAPI
variable {n k : ℕ}

/-- Canonical forgetful map to `Finpartition (signedRange n)`. -/
def toFinpartition (π : OrderedSignedPartition n k) : Finpartition (signedRange n) where
  parts := Finset.univ.image π.blocks
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ hA _ hB hAB ↦ by
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
    exact π.pairwiseDisjoint fun hij ↦ hAB (congrArg π.blocks hij)
  sup_parts := by rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion, π.biUnion_eq]
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨j, _, hj⟩; exact (π.nonempty j).ne_empty hj

lemma toFinpartition_def (π : OrderedSignedPartition n k) :
    π.toFinpartition.parts = Finset.univ.image π.blocks := rfl

@[simp, grind =]
lemma parts_toFinpartition (π : OrderedSignedPartition n k) :
    π.toFinpartition.parts = Finset.univ.image π.blocks := rfl

lemma existsUnique_mem_blocks (π : OrderedSignedPartition n k) {x : ℤ}
    (hx : x ∈ signedRange n) : ∃! b : Fin (2 * k + 1), x ∈ π.blocks b := by
  obtain ⟨b, _, hxb⟩ := Finset.mem_biUnion.mp (π.biUnion_eq.symm ▸ hx)
  refine ⟨b, hxb, fun b' hxb' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (π.pairwiseDisjoint hne) hxb' hxb

/-- Unique block index `b : Fin (2 * k + 1)` containing `x ∈ signedRange n`. -/
def blockOf (π : OrderedSignedPartition n k) (x : ℤ) (hx : x ∈ signedRange n) :
    Fin (2 * k + 1) :=
  Finset.univ.choose (fun b : Fin (2 * k + 1) ↦ x ∈ π.blocks b) <| by
    obtain ⟨b, hb, huniq⟩ := π.existsUnique_mem_blocks hx
    exact ⟨b, ⟨Finset.mem_univ b, hb⟩, fun b' hb' ↦ huniq b' hb'.2⟩

lemma blockOf_def (π : OrderedSignedPartition n k) (x : ℤ) (hx : x ∈ signedRange n) :
    π.blockOf x hx = Finset.univ.choose (fun b : Fin (2 * k + 1) ↦ x ∈ π.blocks b)
      (by obtain ⟨b, hb, huniq⟩ := π.existsUnique_mem_blocks hx
          exact ⟨b, ⟨Finset.mem_univ b, hb⟩, fun b' hb' ↦ huniq b' hb'.2⟩) := rfl

@[simp]
lemma mem_blocks_blockOf (π : OrderedSignedPartition n k) (x : ℤ) (hx : x ∈ signedRange n) :
    x ∈ π.blocks (π.blockOf x hx) :=
  (Finset.choose_spec (fun b : Fin (2 * k + 1) ↦ x ∈ π.blocks b) Finset.univ _).2

lemma blockOf_eq_iff (π : OrderedSignedPartition n k) {x : ℤ} (hx : x ∈ signedRange n)
    {b : Fin (2 * k + 1)} : π.blockOf x hx = b ↔ x ∈ π.blocks b :=
  ⟨fun h ↦ h ▸ π.mem_blocks_blockOf x hx,
    fun hxb ↦ (π.existsUnique_mem_blocks hx).unique (π.mem_blocks_blockOf x hx) hxb⟩

@[simp]
lemma blockOf_zero (π : OrderedSignedPartition n k) :
    π.blockOf 0 (zero_mem_signedRange n) = 0 :=
  (π.blockOf_eq_iff _).mpr π.zero_mem_zeroBlock

lemma zero_notMem_of_ne_zero (π : OrderedSignedPartition n k) {i : Fin (2 * k + 1)}
    (hi : i ≠ 0) : (0 : ℤ) ∉ π.blocks i := fun h0 ↦
  Finset.disjoint_left.mp (π.pairwiseDisjoint hi) h0 π.zero_mem_zeroBlock

lemma mem_pair_even_iff_neg_mem_odd (π : OrderedSignedPartition n k) (i : Fin k) (x : ℤ) :
    x ∈ π.blocks ⟨2 * i.1 + 2, by omega⟩ ↔ -x ∈ π.blocks ⟨2 * i.1 + 1, by omega⟩ := by
  rw [π.pair_neg_eq i, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy, fun hx ↦ ⟨-x, hx, by simp⟩⟩

lemma mem_pair_odd_iff_neg_mem_even (π : OrderedSignedPartition n k) (i : Fin k) (x : ℤ) :
    x ∈ π.blocks ⟨2 * i.1 + 1, by omega⟩ ↔ -x ∈ π.blocks ⟨2 * i.1 + 2, by omega⟩ := by
  simpa using (π.mem_pair_even_iff_neg_mem_odd i (-x)).symm

lemma neg_mem_zeroBlock_iff (π : OrderedSignedPartition n k) (x : ℤ) :
    -x ∈ π.blocks 0 ↔ x ∈ π.blocks 0 :=
  ⟨fun h ↦ by simpa using π.neg_mem_zeroBlock h, π.neg_mem_zeroBlock⟩

lemma blockOf_neg_eq_zero_iff (π : OrderedSignedPartition n k) {x : ℤ}
    (hx : x ∈ signedRange n) :
    π.blockOf (-x) ((neg_mem_signedRange_iff n x).mpr hx) = 0 ↔ π.blockOf x hx = 0 := by
  rw [π.blockOf_eq_iff, π.blockOf_eq_iff, π.neg_mem_zeroBlock_iff]

/-- Minimum absolute value $m_i = \min |S_i|$ of block $S_i$. -/
def minAbs (π : OrderedSignedPartition n k) (i : Fin (2 * k + 1)) : ℕ :=
  ((π.blocks i).image Int.natAbs).min' ((π.nonempty i).image Int.natAbs)

lemma minAbs_def (π : OrderedSignedPartition n k) (i : Fin (2 * k + 1)) :
    π.minAbs i = ((π.blocks i).image Int.natAbs).min' ((π.nonempty i).image Int.natAbs) := rfl

/-- Maximum absolute value $M_i = \max |S_i|$ of block $S_i$. -/
def maxAbs (π : OrderedSignedPartition n k) (i : Fin (2 * k + 1)) : ℕ :=
  ((π.blocks i).image Int.natAbs).max' ((π.nonempty i).image Int.natAbs)

lemma maxAbs_def (π : OrderedSignedPartition n k) (i : Fin (2 * k + 1)) :
    π.maxAbs i = ((π.blocks i).image Int.natAbs).max' ((π.nonempty i).image Int.natAbs) := rfl

lemma minAbs_le_natAbs_of_mem (π : OrderedSignedPartition n k) {i : Fin (2 * k + 1)}
    {x : ℤ} (hx : x ∈ π.blocks i) : π.minAbs i ≤ x.natAbs :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem Int.natAbs hx)

lemma natAbs_le_maxAbs_of_mem (π : OrderedSignedPartition n k) {i : Fin (2 * k + 1)}
    {x : ℤ} (hx : x ∈ π.blocks i) : x.natAbs ≤ π.maxAbs i :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem Int.natAbs hx)

lemma exists_mem_natAbs_eq_minAbs (π : OrderedSignedPartition n k) (i : Fin (2 * k + 1)) :
    ∃ x ∈ π.blocks i, x.natAbs = π.minAbs i :=
  Finset.mem_image.mp (Finset.min'_mem _ ((π.nonempty i).image Int.natAbs))

lemma exists_mem_natAbs_eq_maxAbs (π : OrderedSignedPartition n k) (i : Fin (2 * k + 1)) :
    ∃ x ∈ π.blocks i, x.natAbs = π.maxAbs i :=
  Finset.mem_image.mp (Finset.max'_mem _ ((π.nonempty i).image Int.natAbs))

@[simp, grind =]
lemma minAbs_zero (π : OrderedSignedPartition n k) : π.minAbs 0 = 0 :=
  Nat.le_zero.mp (π.minAbs_le_natAbs_of_mem π.zero_mem_zeroBlock)

lemma minAbs_pos_of_ne_zero (π : OrderedSignedPartition n k) {i : Fin (2 * k + 1)}
    (hi : i ≠ 0) : 0 < π.minAbs i := by
  obtain ⟨x, hx, hax⟩ := π.exists_mem_natAbs_eq_minAbs i
  have hx0 : x ≠ 0 := fun h ↦ π.zero_notMem_of_ne_zero hi (h ▸ hx)
  omega

lemma minAbs_le_maxAbs (π : OrderedSignedPartition n k) (i : Fin (2 * k + 1)) :
    π.minAbs i ≤ π.maxAbs i := by
  obtain ⟨x, hx, hax⟩ := π.exists_mem_natAbs_eq_minAbs i
  exact hax ▸ π.natAbs_le_maxAbs_of_mem hx

lemma maxAbs_le (π : OrderedSignedPartition n k) (i : Fin (2 * k + 1)) : π.maxAbs i ≤ n := by
  obtain ⟨x, hx, hax⟩ := π.exists_mem_natAbs_eq_maxAbs i
  exact hax ▸ natAbs_le_of_mem_signedRange (π.subset_signedRange i hx)

lemma minAbs_le (π : OrderedSignedPartition n k) (i : Fin (2 * k + 1)) : π.minAbs i ≤ n :=
  (π.minAbs_le_maxAbs i).trans (π.maxAbs_le i)

lemma image_natAbs_pair_eq (π : OrderedSignedPartition n k) (i : Fin k) :
    (π.blocks ⟨2 * i.1 + 2, by omega⟩).image Int.natAbs =
      (π.blocks ⟨2 * i.1 + 1, by omega⟩).image Int.natAbs := by
  rw [π.pair_neg_eq i, Finset.image_image]
  congr 1; funext x; exact Int.natAbs_neg x

@[simp, grind =]
lemma minAbs_pair_even (π : OrderedSignedPartition n k) (i : Fin k) :
    π.minAbs ⟨2 * i.1 + 2, by omega⟩ = π.minAbs ⟨2 * i.1 + 1, by omega⟩ := by
  simp only [minAbs_def, π.image_natAbs_pair_eq i]

@[simp, grind =]
lemma maxAbs_pair_even (π : OrderedSignedPartition n k) (i : Fin k) :
    π.maxAbs ⟨2 * i.1 + 2, by omega⟩ = π.maxAbs ⟨2 * i.1 + 1, by omega⟩ := by
  simp only [maxAbs_def, π.image_natAbs_pair_eq i]

lemma minAbs_even_mem_or_neg (π : OrderedSignedPartition n k) (i : Fin k) :
    (π.minAbs ⟨2 * i.1 + 2, by omega⟩ : ℤ) ∈ π.blocks ⟨2 * i.1 + 2, by omega⟩ ∨
      -(π.minAbs ⟨2 * i.1 + 2, by omega⟩ : ℤ) ∈ π.blocks ⟨2 * i.1 + 2, by omega⟩ := by
  obtain ⟨x, hx, hax⟩ := π.exists_mem_natAbs_eq_minAbs ⟨2 * i.1 + 2, by omega⟩
  rcases Int.natAbs_eq x with h | h
  · left; rwa [← hax, ← h]
  · right; have hneg : -(x.natAbs : ℤ) = x := by omega
    rwa [← hax, hneg]

lemma minAbs_pair_injective (π : OrderedSignedPartition n k) :
    Function.Injective fun i : Fin k ↦ π.minAbs ⟨2 * i.1 + 2, by omega⟩ := by
  intro i₁ i₂ heq
  by_contra hne
  let m : ℕ := π.minAbs ⟨2 * i₁.1 + 2, by omega⟩
  have heq' : π.minAbs ⟨2 * i₁.1 + 2, by omega⟩ = π.minAbs ⟨2 * i₂.1 + 2, by omega⟩ := heq
  have h1 := π.minAbs_even_mem_or_neg i₁
  have h2 := π.minAbs_even_mem_or_neg i₂
  rw [← heq'] at h2
  rcases h1 with hm1 | hm1 <;> rcases h2 with hm2 | hm2
  · exact Finset.disjoint_left.mp
      (π.pairwiseDisjoint (by simp [Fin.ext_iff]; omega)) hm1 hm2
  · have hm2' := (π.mem_pair_even_iff_neg_mem_odd i₂ (-m)).mp hm2
    simp only [neg_neg] at hm2'
    exact Finset.disjoint_left.mp
      (π.pairwiseDisjoint (by simp [Fin.ext_iff]; omega)) hm1 hm2'
  · have hm2' := (π.mem_pair_even_iff_neg_mem_odd i₂ m).mp hm2
    exact Finset.disjoint_left.mp
      (π.pairwiseDisjoint (by simp [Fin.ext_iff]; omega)) hm1 hm2'
  · exact Finset.disjoint_left.mp
      (π.pairwiseDisjoint (by simp [Fin.ext_iff]; omega)) hm1 hm2

/-- Standard-form predicate on $S_B^o(\langle n \rangle, k)$: $m_{2i} \in S_{2i}$ for all
$1 \le i \le k$ and $0 = m_0 < m_2 < m_4 < \cdots < m_{2k}$. -/
def IsStandard (π : OrderedSignedPartition n k) : Prop :=
  (∀ i : Fin k, (π.minAbs ⟨2 * i.1 + 2, by omega⟩ : ℤ) ∈ π.blocks ⟨2 * i.1 + 2, by omega⟩) ∧
    StrictMono (fun i : Fin (k + 1) ↦ π.minAbs ⟨2 * i.1, by omega⟩)

lemma isStandard_def (π : OrderedSignedPartition n k) :
    π.IsStandard ↔
      (∀ i : Fin k, (π.minAbs ⟨2 * i.1 + 2, by omega⟩ : ℤ) ∈ π.blocks ⟨2 * i.1 + 2, by omega⟩) ∧
        StrictMono (fun i : Fin (k + 1) ↦ π.minAbs ⟨2 * i.1, by omega⟩) := Iff.rfl

@[simp, grind =]
lemma isStandard_iff (π : OrderedSignedPartition n k) :
    π.IsStandard ↔
      (∀ i : Fin k, (π.minAbs ⟨2 * i.1 + 2, by omega⟩ : ℤ) ∈ π.blocks ⟨2 * i.1 + 2, by omega⟩) ∧
        StrictMono (fun i : Fin (k + 1) ↦ π.minAbs ⟨2 * i.1, by omega⟩) := Iff.rfl

/-- Computable decidability of `OrderedSignedPartition.IsStandard`. -/
instance instDecidablePredIsStandard : DecidablePred (@IsStandard n k) := fun π ↦ by
  rw [isStandard_def]
  change Decidable ((∀ i : Fin k, _) ∧ ∀ a b : Fin (k + 1), a < b → _)
  exact inferInstance

end BasicAPI
end OrderedSignedPartition

/-- A standard signed (type B) set partition $\rho \in S_B(\langle n \rangle, k)$ of
$\langle n \rangle$ into $2k + 1$ blocks $S_0 / S_1 / \cdots / S_{2k}$ satisfying
$m_{2i} \in S_{2i}$ and $0 = m_0 < m_2 < m_4 < \cdots < m_{2k}$. -/
@[ext]
structure StandardSignedPartition (n k : ℕ) extends OrderedSignedPartition n k where
  /-- Standard-form condition. -/
  isStandard : toOrderedSignedPartition.IsStandard
  deriving DecidableEq

namespace StandardSignedPartition

/-- Canonical equivalence with `{π : OrderedSignedPartition n k // π.IsStandard}`. -/
def equivSubtype (n k : ℕ) :
    StandardSignedPartition n k ≃ {π : OrderedSignedPartition n k // π.IsStandard} where
  toFun ρ := ⟨ρ.toOrderedSignedPartition, ρ.isStandard⟩
  invFun π := ⟨π.1, π.2⟩
  left_inv ρ := by cases ρ; rfl
  right_inv π := by cases π; rfl

/-- Constructive `Fintype` instance on $S_B(\langle n \rangle, k)$. -/
instance instFintype (n k : ℕ) : Fintype (StandardSignedPartition n k) :=
  Fintype.ofEquiv _ (equivSubtype n k).symm

section BasicAPI
variable {n k : ℕ}

lemma minAbs_mem_even (ρ : StandardSignedPartition n k) (i : Fin k) :
    (ρ.minAbs ⟨2 * i.1 + 2, by omega⟩ : ℤ) ∈ ρ.blocks ⟨2 * i.1 + 2, by omega⟩ :=
  ρ.isStandard.1 i

lemma neg_minAbs_mem_odd (ρ : StandardSignedPartition n k) (i : Fin k) :
    -(ρ.minAbs ⟨2 * i.1 + 1, by omega⟩ : ℤ) ∈ ρ.blocks ⟨2 * i.1 + 1, by omega⟩ := by
  rw [← ρ.minAbs_pair_even i, ← ρ.mem_pair_even_iff_neg_mem_odd i]
  exact ρ.minAbs_mem_even i

lemma strictMono_evenMinAbs (ρ : StandardSignedPartition n k) :
    StrictMono fun i : Fin (k + 1) ↦ ρ.minAbs ⟨2 * i.1, by omega⟩ :=
  ρ.isStandard.2

lemma minAbs_pair_lt_of_lt (ρ : StandardSignedPartition n k) {a b : Fin k} (hab : a < b) :
    ρ.minAbs ⟨2 * a.1 + 2, by omega⟩ < ρ.minAbs ⟨2 * b.1 + 2, by omega⟩ := by
  have hlt : (⟨a.1 + 1, by omega⟩ : Fin (k + 1)) < ⟨b.1 + 1, by omega⟩ :=
    Fin.lt_def.mpr (Nat.add_lt_add_right hab 1)
  simpa [Nat.mul_add] using ρ.strictMono_evenMinAbs hlt

end BasicAPI
end StandardSignedPartition

/-! ### 3. Inversions and Type B Steingrímsson Statistics -/

namespace OrderedSignedPartition
section Statistics
variable {n k : ℕ}

/-- Sagan--Swanson inversion statistic $\mathrm{inv}(\pi)$ (matching $ros_B\,\pi$): number of
pairs $(s, S_j)$ with $s \in S_i$ for some $i < j$ and $s \ge m_j$. -/
def inv (π : OrderedSignedPartition n k) : ℕ :=
  ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Iio j, #((π.blocks i).filter fun s ↦ (π.minAbs j : ℤ) ≤ s)

lemma inv_def (π : OrderedSignedPartition n k) :
    π.inv = ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Iio j,
      #((π.blocks i).filter fun s ↦ (π.minAbs j : ℤ) ≤ s) := rfl

/-- Type B right-opener-smaller statistic $ros_B\,\pi$ (equals `π.inv`). -/
def rosB (π : OrderedSignedPartition n k) : ℕ := π.inv
lemma rosB_def (π : OrderedSignedPartition n k) : π.rosB = π.inv := rfl

/-- Type B right-opener-bigger statistic $rob_B\,\pi = \#\{(s, S_j) \mid s \in S_i,\, i < j,\,
0 < s \le m_j\}$. -/
def robB (π : OrderedSignedPartition n k) : ℕ :=
  ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Iio j,
    #((π.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (π.minAbs j : ℤ))
lemma robB_def (π : OrderedSignedPartition n k) :
    π.robB = ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Iio j,
      #((π.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (π.minAbs j : ℤ)) := rfl

/-- Type B right-closer-smaller statistic $rcs_B\,\pi = \#\{(s, S_j) \mid s \in S_i,\, i < j,\,
s \ge M_j\}$. -/
def rcsB (π : OrderedSignedPartition n k) : ℕ :=
  ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Iio j, #((π.blocks i).filter fun s ↦ (π.maxAbs j : ℤ) ≤ s)
lemma rcsB_def (π : OrderedSignedPartition n k) :
    π.rcsB = ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Iio j,
      #((π.blocks i).filter fun s ↦ (π.maxAbs j : ℤ) ≤ s) := rfl

/-- Type B right-closer-bigger statistic $rcb_B\,\pi = \#\{(s, S_j) \mid s \in S_i,\, i < j,\,
0 < s \le M_j\}$. -/
def rcbB (π : OrderedSignedPartition n k) : ℕ :=
  ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Iio j,
    #((π.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (π.maxAbs j : ℤ))
lemma rcbB_def (π : OrderedSignedPartition n k) :
    π.rcbB = ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Iio j,
      #((π.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (π.maxAbs j : ℤ)) := rfl

/-- Type B left-opener-smaller statistic $los_B\,\pi = \#\{(s, S_j) \mid s \in S_i,\, i > j > 0,\,
s \ge m_j\}$. -/
def losB (π : OrderedSignedPartition n k) : ℕ :=
  ∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1),
    ∑ i ∈ Finset.Ioi j, #((π.blocks i).filter fun s ↦ (π.minAbs j : ℤ) ≤ s)
lemma losB_def (π : OrderedSignedPartition n k) :
    π.losB = ∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1),
      ∑ i ∈ Finset.Ioi j, #((π.blocks i).filter fun s ↦ (π.minAbs j : ℤ) ≤ s) := rfl

/-- Unguarded-left variant $los_{B'}\,\pi$ dropping the condition $j > 0$. -/
def losB' (π : OrderedSignedPartition n k) : ℕ :=
  ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Ioi j,
    #((π.blocks i).filter fun s ↦ (π.minAbs j : ℤ) ≤ s)
lemma losB'_def (π : OrderedSignedPartition n k) :
    π.losB' = ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Ioi j,
      #((π.blocks i).filter fun s ↦ (π.minAbs j : ℤ) ≤ s) := rfl

/-- Type B left-opener-bigger statistic $lob_B\,\pi = \#\{(s, S_j) \mid s \in S_i,\, i > j > 0,\,
0 < s \le m_j\}$. -/
def lobB (π : OrderedSignedPartition n k) : ℕ :=
  ∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1),
    ∑ i ∈ Finset.Ioi j, #((π.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (π.minAbs j : ℤ))
lemma lobB_def (π : OrderedSignedPartition n k) :
    π.lobB = ∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1),
      ∑ i ∈ Finset.Ioi j, #((π.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (π.minAbs j : ℤ)) := rfl

/-- Unguarded-left variant $lob_{B'}\,\pi$ dropping $j > 0$. -/
def lobB' (π : OrderedSignedPartition n k) : ℕ :=
  ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Ioi j,
    #((π.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (π.minAbs j : ℤ))
lemma lobB'_def (π : OrderedSignedPartition n k) :
    π.lobB' = ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Ioi j,
      #((π.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (π.minAbs j : ℤ)) := rfl

/-- Since $m_0 = 0$ leaves $0 < s \le m_0$ unsatisfiable, $lob_{B'}\,\pi = lob_B\,\pi$
identically. -/
@[simp, grind =]
lemma lobB'_eq_lobB (π : OrderedSignedPartition n k) : π.lobB' = π.lobB := by
  rw [lobB'_def, lobB_def]
  have huniv : (Finset.univ : Finset (Fin (2 * k + 1))) =
      insert 0 ((Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      Fin.ext_iff, Fin.val_zero, true_iff]
    exact Nat.eq_zero_or_pos j.1
  have hnot : (0 : Fin (2 * k + 1)) ∉
      (Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1) := by
    simp
  conv_lhs => rw [huniv, Finset.sum_insert hnot]
  have hzero : ∑ i ∈ Finset.Ioi (0 : Fin (2 * k + 1)),
      #((π.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (π.minAbs 0 : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _; rw [π.minAbs_zero]; omega
  rw [hzero, zero_add]

/-- Type B left-closer-smaller statistic $lcs_B\,\pi = \#\{(s, S_j) \mid s \in S_i,\, i > j > 0,\,
s \ge M_j\}$. -/
def lcsB (π : OrderedSignedPartition n k) : ℕ :=
  ∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1),
    ∑ i ∈ Finset.Ioi j, #((π.blocks i).filter fun s ↦ (π.maxAbs j : ℤ) ≤ s)
lemma lcsB_def (π : OrderedSignedPartition n k) :
    π.lcsB = ∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1),
      ∑ i ∈ Finset.Ioi j, #((π.blocks i).filter fun s ↦ (π.maxAbs j : ℤ) ≤ s) := rfl

/-- Type B left-closer-bigger statistic $lcb_B\,\pi = \#\{(s, S_j) \mid s \in S_i,\, i > j > 0,\,
0 < s \le M_j\}$. -/
def lcbB (π : OrderedSignedPartition n k) : ℕ :=
  ∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1),
    ∑ i ∈ Finset.Ioi j, #((π.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (π.maxAbs j : ℤ))
lemma lcbB_def (π : OrderedSignedPartition n k) :
    π.lcbB = ∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1),
      ∑ i ∈ Finset.Ioi j, #((π.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (π.maxAbs j : ℤ)) := rfl

/-- Type B right-smaller-bigger statistic $rsb_B\,\pi = \#\{(s, S_j) \mid s \in S_i,\, i < j,\,
m_j \le s \le M_j\}$. -/
def rsbB (π : OrderedSignedPartition n k) : ℕ :=
  ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Iio j,
    #((π.blocks i).filter fun s ↦ (π.minAbs j : ℤ) ≤ s ∧ s ≤ (π.maxAbs j : ℤ))
lemma rsbB_def (π : OrderedSignedPartition n k) :
    π.rsbB = ∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Iio j,
      #((π.blocks i).filter fun s ↦ (π.minAbs j : ℤ) ≤ s ∧ s ≤ (π.maxAbs j : ℤ)) := rfl

/-- Type B left-smaller-bigger statistic $lsb_B\,\pi = \#\{(s, S_j) \mid s \in S_i,\, i > j > 0,\,
m_j \le s \le M_j\}$. -/
def lsbB (π : OrderedSignedPartition n k) : ℕ :=
  ∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1),
    ∑ i ∈ Finset.Ioi j,
      #((π.blocks i).filter fun s ↦ (π.minAbs j : ℤ) ≤ s ∧ s ≤ (π.maxAbs j : ℤ))
lemma lsbB_def (π : OrderedSignedPartition n k) :
    π.lsbB = ∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1),
      ∑ i ∈ Finset.Ioi j,
        #((π.blocks i).filter fun s ↦ (π.minAbs j : ℤ) ≤ s ∧ s ≤ (π.maxAbs j : ℤ)) := rfl

end Statistics

end OrderedSignedPartition

end Papers.arxiv_2404_14439
