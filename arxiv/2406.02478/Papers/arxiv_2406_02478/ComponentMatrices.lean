module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A Schur-Weyl duality
   analogue based on a commutative bilinear operation", arXiv:2406.02478v1,
   https://arxiv.org/abs/2406.02478v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02478.DiagramOrbits

/-!
# Component Labeling Matrices, Row Partitions, and Paper Examples

This module continues Section 2 of John M. Campbell's preprint
*"A Schur--Weyl duality analogue based on a commutative bilinear operation"*
(`arXiv:2406.02478`, `CommutativeTensorV91.tex`, lines 616--775).

## Main declarations

- `Papers.arxiv_2406_02478.blockMinRank`, `Papers.arxiv_2406_02478.orderedBlocks`, and
  `Papers.arxiv_2406_02478.componentLabel`: canonical ordering of blocks of `S : SetPartition k`
  by minimum vertex rank under `1 < ⋯ < k < 1' < ⋯ < k'`, and 1-based component labeling.
- `Papers.arxiv_2406_02478.componentMatrix`: the `2 × k` integer matrix `M(S)` recording upper
  and lower component labels.
- `Papers.arxiv_2406_02478.upperRowPartition` and
  `Papers.arxiv_2406_02478.lowerRowPartition`: the integer partitions `λ(S)` and `μ(S)` formed
  by rows `0` and `1` of `M(S)`.
- `Papers.arxiv_2406_02478.exampleK2Left`, `Papers.arxiv_2406_02478.exampleK2Right`,
  `Papers.arxiv_2406_02478.exampleK5First`, and `Papers.arxiv_2406_02478.exampleK5Second`:
  verified formalizations of the paper's `k = 2` and `k = 5` relabeling examples, component
  matrices, and row partitions.

## Source correspondence

- `CommutativeTensorV91.tex`, lines 616--678: `exampleK2Left`, `exampleK2Right`,
  `exampleK2_lozenge`, `exampleK5First`, `exampleK5Second`, `exampleK5_lozenge`.
- `CommutativeTensorV91.tex`, lines 680--775: `blockMinRank`, `orderedBlocks`, `componentLabel`,
  `componentMatrix`, `upperRowPartition`, `lowerRowPartition`, and the `k = 5` evaluations.
-/

@[expose] public section

namespace Papers.arxiv_2406_02478

open Finset

/-! ### Component matrix `M(S)` and row partitions `λ(S)`, `μ(S)` -/

/-- Minimum `vertexRank` among the vertices of a nonempty block `B`. -/
def blockMinRank {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) (hB : B.Nonempty) : ℕ :=
  (B.image vertexRank).min' (hB.image vertexRank)

/-- Every nonempty block `B` contains a vertex attaining `blockMinRank B hB`. -/
theorem blockMinRank_mem {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) (hB : B.Nonempty) :
    ∃ v ∈ B, vertexRank v = blockMinRank B hB := by
  have hmem := Finset.min'_mem (B.image vertexRank) (hB.image vertexRank)
  exact Finset.mem_image.1 hmem

/-- `blockMinRank B hB` is at most the `vertexRank` of every vertex in `B`. -/
theorem blockMinRank_le {k : ℕ} {B : Finset (Fin k ⊕ Fin k)} (hB : B.Nonempty)
    {v : Fin k ⊕ Fin k} (hv : v ∈ B) : blockMinRank B hB ≤ vertexRank v :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)

/-- Distinct blocks of a set partition `S` have distinct minimum vertex ranks. -/
theorem blockMinRank_injOn_parts {k : ℕ} (S : SetPartition k) :
    ∀ A ∈ S.parts, ∀ B ∈ S.parts, ∀ (hA : A.Nonempty) (hB : B.Nonempty),
      blockMinRank A hA = blockMinRank B hB → A = B := by
  intro A hA B hB hAne hBne hmin
  obtain ⟨u, hu, hu_rank⟩ := blockMinRank_mem A hAne
  obtain ⟨v, hv, hv_rank⟩ := blockMinRank_mem B hBne
  have huv : u = v := vertexRank_injective (hu_rank.trans (hmin.trans hv_rank.symm))
  subst huv
  exact S.eq_of_mem_parts hA hB hu hv

/-- Auxiliary total key encoding a block's minimum rank (or `2k` if empty). -/
def blockOrderKey {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) : ℕ :=
  if hB : B.Nonempty then blockMinRank B hB else k + k

/-- Binary bitmask encoding the vertices of a block `B` under `vertexRank`. -/
def blockBitmask {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) : ℕ :=
  ∑ v ∈ B, 2 ^ vertexRank v

private theorem sum_two_pow_lt_of_lt {n : ℕ} (s : Finset ℕ) (hs : ∀ x ∈ s, x < n) :
    ∑ x ∈ s, 2 ^ x < 2 ^ n := by
  induction n generalizing s with
  | zero =>
    have hs0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => Nat.not_lt_zero _ (hs x hx)
    subst hs0; simp
  | succ n ih =>
    by_cases hn : n ∈ s
    · have hs' : ∀ x ∈ s.erase n, x < n := fun x hx => by
        rcases Finset.mem_erase.1 hx with ⟨hne, hxs⟩
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (hs x hxs)) hne
      have hrec := ih (s.erase n) hs'
      rw [← Finset.add_sum_erase s (fun x => 2 ^ x) hn, pow_succ]
      omega
    · have hs' : ∀ x ∈ s, x < n := fun x hx =>
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (hs x hx)) (fun h => hn (h ▸ hx))
      calc ∑ x ∈ s, 2 ^ x < 2 ^ n := ih s hs'
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ n)

private theorem sum_two_pow_injective :
    Function.Injective (fun s : Finset ℕ => ∑ x ∈ s, 2 ^ x) := by
  intro s t h
  by_contra hne
  have hs_sub : (s \ t ∪ t \ s).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hne
    ext x
    have h1 : x ∉ s \ t := fun hx => by
      have : x ∈ s \ t ∪ t \ s := Finset.mem_union_left _ hx
      rw [hemp] at this; exact Finset.notMem_empty x this
    have h2 : x ∉ t \ s := fun hx => by
      have : x ∈ s \ t ∪ t \ s := Finset.mem_union_right _ hx
      rw [hemp] at this; exact Finset.notMem_empty x this
    simp only [Finset.mem_sdiff] at h1 h2; tauto
  let m := (s \ t ∪ t \ s).max' hs_sub
  have hm_mem : m ∈ s \ t ∪ t \ s := Finset.max'_mem _ hs_sub
  have hdiff : ∑ x ∈ s \ t, 2 ^ x = ∑ x ∈ t \ s, 2 ^ x := by
    have hs_eq : ∑ x ∈ s, 2 ^ x = ∑ x ∈ s \ t, 2 ^ x + ∑ x ∈ s ∩ t, 2 ^ x := by
      have hd : Disjoint (s \ t) (s ∩ t) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.1 hx1).2 (Finset.mem_inter.1 hx2).2
      rw [← Finset.sum_union hd, Finset.sdiff_union_inter]
    have ht_eq : ∑ x ∈ t, 2 ^ x = ∑ x ∈ t \ s, 2 ^ x + ∑ x ∈ s ∩ t, 2 ^ x := by
      have hd : Disjoint (t \ s) (s ∩ t) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.1 hx1).2 (Finset.mem_inter.1 hx2).1
      rw [← Finset.sum_union hd, Finset.inter_comm s t, Finset.sdiff_union_inter]
    have h' : ∑ x ∈ s, 2 ^ x = ∑ x ∈ t, 2 ^ x := h
    omega
  rcases Finset.mem_union.1 hm_mem with hm | hm
  · have hlt : ∑ x ∈ t \ s, 2 ^ x < 2 ^ m := by
      apply sum_two_pow_lt_of_lt
      intro x hx
      have hle : x ≤ m := Finset.le_max' _ x (Finset.mem_union_right _ hx)
      have hne_xm : x ≠ m := by
        rintro rfl
        exact (Finset.mem_sdiff.1 hm).2 (Finset.mem_sdiff.1 hx).1
      exact Nat.lt_of_le_of_ne hle hne_xm
    have hge : 2 ^ m ≤ ∑ x ∈ s \ t, 2 ^ x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
    omega
  · have hlt : ∑ x ∈ s \ t, 2 ^ x < 2 ^ m := by
      apply sum_two_pow_lt_of_lt
      intro x hx
      have hle : x ≤ m := Finset.le_max' _ x (Finset.mem_union_left _ hx)
      have hne_xm : x ≠ m := by
        rintro rfl
        exact (Finset.mem_sdiff.1 hm).2 (Finset.mem_sdiff.1 hx).1
      exact Nat.lt_of_le_of_ne hle hne_xm
    have hge : 2 ^ m ≤ ∑ x ∈ t \ s, 2 ^ x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
    omega

private theorem blockBitmask_lt {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) :
    blockBitmask B < 2 ^ (k + k) := by
  unfold blockBitmask
  rw [← Finset.sum_image (g := vertexRank) (f := fun x => 2 ^ x)
    (fun x _ y _ h => vertexRank_injective h)]
  apply sum_two_pow_lt_of_lt
  intro x hx
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hx
  exact vertexRank_lt v

private theorem blockBitmask_injective {k : ℕ} :
    Function.Injective (blockBitmask (k := k)) := by
  intro A B h
  have h1 : ∑ x ∈ A.image vertexRank, 2 ^ x = ∑ x ∈ B.image vertexRank, 2 ^ x := by
    rw [Finset.sum_image (fun x _ y _ hxy => vertexRank_injective hxy),
      Finset.sum_image (fun x _ y _ hxy => vertexRank_injective hxy)]
    exact h
  have himg := sum_two_pow_injective h1
  ext v
  constructor <;> intro hv
  · have : vertexRank v ∈ B.image vertexRank := by rw [← himg]; exact Finset.mem_image_of_mem _ hv
    obtain ⟨w, hw, hvw⟩ := Finset.mem_image.1 this
    rwa [← vertexRank_injective hvw]
  · have : vertexRank v ∈ A.image vertexRank := by rw [himg]; exact Finset.mem_image_of_mem _ hv
    obtain ⟨w, hw, hvw⟩ := Finset.mem_image.1 this
    rwa [← vertexRank_injective hvw]

/-- Injective lexicographic integer key combining `blockOrderKey` and `blockBitmask`. -/
def blockCode {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) : ℕ :=
  blockOrderKey B * 2 ^ (k + k) + blockBitmask B

private theorem blockCode_injective {k : ℕ} :
    Function.Injective (blockCode (k := k)) := by
  intro A B h
  have hA := blockBitmask_lt A
  have hB := blockBitmask_lt B
  have hmod : blockBitmask A = blockBitmask B := by
    have := congrArg (· % 2 ^ (k + k)) h
    simp only [blockCode, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hA,
      Nat.mod_eq_of_lt hB] at this
    exact this
  exact blockBitmask_injective hmod

private theorem blockOrderKey_le_of_blockCode_le {k : ℕ} {A B : Finset (Fin k ⊕ Fin k)}
    (h : blockCode A ≤ blockCode B) : blockOrderKey A ≤ blockOrderKey B := by
  have hA := blockBitmask_lt A
  have hB := blockBitmask_lt B
  by_contra hlt
  have hgt : blockOrderKey B + 1 ≤ blockOrderKey A := Nat.lt_of_not_ge hlt
  have h1 : blockCode B < (blockOrderKey B + 1) * 2 ^ (k + k) := by
    dsimp [blockCode]
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left hB _
  have h2 : (blockOrderKey B + 1) * 2 ^ (k + k) ≤ blockCode A := by
    dsimp [blockCode]
    exact le_trans (Nat.mul_le_mul_right _ hgt) (Nat.le_add_right _ _)
  omega

/-- Decidable linear order relation on `Finset (Fin k ⊕ Fin k)` compatible with `blockMinRank`. -/
def blockRel {k : ℕ} (A B : Finset (Fin k ⊕ Fin k)) : Prop :=
  blockCode A ≤ blockCode B

/-- Decidability of `blockRel` via comparison of integer `blockCode`s. -/
instance instDecidableRelBlockRel {k : ℕ} : DecidableRel (blockRel (k := k)) :=
  fun A B => Nat.decLe (blockCode A) (blockCode B)

/-- Transitivity of `blockRel`. -/
instance instIsTransBlockRel {k : ℕ} : IsTrans (Finset (Fin k ⊕ Fin k)) (blockRel (k := k)) where
  trans _ _ _ h₁ h₂ := le_trans h₁ h₂

/-- Totality of `blockRel`. -/
instance instTotalBlockRel {k : ℕ} : Std.Total (blockRel (k := k)) where
  total A B := le_total (blockCode A) (blockCode B)

/-- Antisymmetry of `blockRel`, using injectivity of `blockCode`. -/
instance instAntisymmBlockRel {k : ℕ} : Std.Antisymm (blockRel (k := k)) where
  antisymm _ _ h₁ h₂ := blockCode_injective (le_antisymm h₁ h₂)

/-- The list of blocks of `S : SetPartition k` ordered strictly by increasing minimum vertex
rank (`blockMinRank`). -/
def orderedBlocks {k : ℕ} (S : SetPartition k) : List (Finset (Fin k ⊕ Fin k)) :=
  S.parts.sort (blockRel (k := k))

/-- The canonically ordered block list `orderedBlocks S` has no duplicate entries. -/
theorem orderedBlocks_nodup {k : ℕ} (S : SetPartition k) :
    (orderedBlocks S).Nodup :=
  S.parts.sort_nodup (blockRel (k := k))

/-- The length of `orderedBlocks S` equals the number of blocks in `S.parts`. -/
theorem orderedBlocks_length {k : ℕ} (S : SetPartition k) :
    (orderedBlocks S).length = S.parts.card :=
  S.parts.length_sort (blockRel (k := k))

/-- A finset `B` belongs to `orderedBlocks S` iff `B ∈ S.parts`. -/
theorem mem_orderedBlocks_iff {k : ℕ} (S : SetPartition k) (B : Finset (Fin k ⊕ Fin k)) :
    B ∈ orderedBlocks S ↔ B ∈ S.parts :=
  S.parts.mem_sort (blockRel (k := k))

/-- Blocks in `orderedBlocks S` appear in strictly increasing order of minimum vertex rank. -/
theorem orderedBlocks_pairwise_lt {k : ℕ} (S : SetPartition k) :
    (orderedBlocks S).Pairwise fun A B =>
      ∃ (hA : A.Nonempty) (hB : B.Nonempty), blockMinRank A hA < blockMinRank B hB := by
  have hp : (orderedBlocks S).Pairwise (blockRel (k := k)) :=
    S.parts.pairwise_sort (blockRel (k := k))
  have hnd := orderedBlocks_nodup S
  rw [List.pairwise_iff_getElem] at hp ⊢
  intro i j hi hj hij
  have hrel : blockRel (orderedBlocks S)[i] (orderedBlocks S)[j] := hp i j hi hj hij
  have hAi : (orderedBlocks S)[i] ∈ S.parts := (mem_orderedBlocks_iff S _).1 (List.getElem_mem hi)
  have hBj : (orderedBlocks S)[j] ∈ S.parts := (mem_orderedBlocks_iff S _).1 (List.getElem_mem hj)
  have hAne : (orderedBlocks S)[i].Nonempty := S.nonempty_of_mem_parts hAi
  have hBne : (orderedBlocks S)[j].Nonempty := S.nonempty_of_mem_parts hBj
  have hle : blockMinRank (orderedBlocks S)[i] hAne ≤ blockMinRank (orderedBlocks S)[j] hBne := by
    have h1 := blockOrderKey_le_of_blockCode_le hrel
    simpa [blockOrderKey, hAne, hBne] using h1
  have hne : (orderedBlocks S)[i] ≠ (orderedBlocks S)[j] :=
    (List.nodup_iff_injective_getElem.1 hnd).ne
      (Fin.mk.inj_iff.not.2 (Nat.ne_of_lt hij) : (⟨i, hi⟩ : Fin _) ≠ ⟨j, hj⟩)
  have hlt : blockMinRank (orderedBlocks S)[i] hAne < blockMinRank (orderedBlocks S)[j] hBne := by
    refine Nat.lt_of_le_of_ne hle fun heq => ?_
    exact hne (blockMinRank_injOn_parts S _ hAi _ hBj hAne hBne heq)
  exact ⟨hAne, hBne, hlt⟩

/-- Any duplicate-free, `blockRel`-sorted list containing the same blocks as `S.parts` equals
`orderedBlocks S`. -/
theorem orderedBlocks_eq_of_perm_sorted {k : ℕ} (S : SetPartition k)
    (l : List (Finset (Fin k ⊕ Fin k))) (hmem : ∀ B, B ∈ l ↔ B ∈ S.parts)
    (hl_nd : l.Nodup)
    (hl_sorted : l.Pairwise (blockRel (k := k))) :
    orderedBlocks S = l := by
  have hperm : List.Perm (orderedBlocks S) l := by
    rw [List.perm_iff_count]
    intro B
    by_cases hB : B ∈ S.parts
    · have h1 : B ∈ orderedBlocks S := (mem_orderedBlocks_iff S B).2 hB
      have h2 : B ∈ l := (hmem B).2 hB
      rw [List.count_eq_one_of_mem (orderedBlocks_nodup S) h1,
        List.count_eq_one_of_mem hl_nd h2]
    · have h1 : B ∉ orderedBlocks S := mt (mem_orderedBlocks_iff S B).1 hB
      have h2 : B ∉ l := mt (hmem B).1 hB
      rw [List.count_eq_zero.2 h1, List.count_eq_zero.2 h2]
  exact hperm.eq_of_pairwise' (S.parts.pairwise_sort (blockRel (k := k))) hl_sorted

/-- The 1-based component label of a vertex `v : Fin k ⊕ Fin k` in `S : SetPartition k`,
numbered according to `orderedBlocks S`. -/
def componentLabel {k : ℕ} (S : SetPartition k) (v : Fin k ⊕ Fin k) : ℕ :=
  1 + (orderedBlocks S).idxOf (S.part v)

/-- Unfolding lemma for `componentLabel` in terms of `orderedBlocks S`. -/
theorem componentLabel_def {k : ℕ} (S : SetPartition k) (v : Fin k ⊕ Fin k) :
    componentLabel S v = 1 + (orderedBlocks S).idxOf (S.part v) :=
  rfl

/-- Every component label is at least `1`. -/
theorem one_le_componentLabel {k : ℕ} (S : SetPartition k) (v : Fin k ⊕ Fin k) :
    1 ≤ componentLabel S v :=
  Nat.le_add_right 1 _

/-- Every component label in `S` is at most the number of blocks `S.parts.card`. -/
theorem componentLabel_le_parts_card {k : ℕ} (S : SetPartition k) (v : Fin k ⊕ Fin k) :
    componentLabel S v ≤ S.parts.card := by
  have hmem : S.part v ∈ orderedBlocks S :=
    (mem_orderedBlocks_iff S _).2 (S.part_mem.2 (mem_univ v))
  have hlt : (orderedBlocks S).idxOf (S.part v) < (orderedBlocks S).length :=
    List.idxOf_lt_length_of_mem hmem
  rw [orderedBlocks_length] at hlt
  unfold componentLabel
  omega

/-- A set partition of `Fin k ⊕ Fin k` has at most `2 * k` blocks. -/
theorem parts_card_le_two_mul {k : ℕ} (S : SetPartition k) :
    S.parts.card ≤ 2 * k := by
  have h := S.card_parts_le_card
  have hu : (Finset.univ : Finset (Fin k ⊕ Fin k)).card = 2 * k := by
    simp [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, two_mul]
  rwa [hu] at h

/-- Every component label in `SetPartition k` is at most `2 * k`. -/
theorem componentLabel_le_two_mul {k : ℕ} (S : SetPartition k) (v : Fin k ⊕ Fin k) :
    componentLabel S v ≤ 2 * k :=
  le_trans (componentLabel_le_parts_card S v) (parts_card_le_two_mul S)

/-- Two vertices have the same component label in `S` iff they lie in the same block. -/
theorem componentLabel_eq_iff {k : ℕ} (S : SetPartition k) (u v : Fin k ⊕ Fin k) :
    componentLabel S u = componentLabel S v ↔ S.part u = S.part v := by
  unfold componentLabel
  constructor
  · intro h
    have hidx : (orderedBlocks S).idxOf (S.part u) = (orderedBlocks S).idxOf (S.part v) := by
      omega
    have hu : S.part u ∈ orderedBlocks S :=
      (mem_orderedBlocks_iff S _).2 (S.part_mem.2 (mem_univ u))
    have hv : S.part v ∈ orderedBlocks S :=
      (mem_orderedBlocks_iff S _).2 (S.part_mem.2 (mem_univ v))
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hu),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)]
    simp [hidx]
  · intro h
    rw [h]

/-- Explicit formula for `componentLabel S v` when `orderedBlocks S` is known to equal `l`. -/
theorem componentLabel_eq_of_orderedBlocks_eq {k : ℕ} (S : SetPartition k)
    {l : List (Finset (Fin k ⊕ Fin k))} (hord : orderedBlocks S = l)
    {v : Fin k ⊕ Fin k} {B : Finset (Fin k ⊕ Fin k)}
    (hB : B ∈ S.parts) (hv : v ∈ B) :
    componentLabel S v = 1 + l.idxOf B := by
  rw [componentLabel, hord, S.part_eq_of_mem hB hv]

/-- The `2 × k` integer matrix `M(S)` recording the 1-based component labels of the upper row
`1, ..., k` in row `0` and the lower row `1', ..., k'` in row `1`. -/
def componentMatrix {k : ℕ} (S : SetPartition k) : Matrix (Fin 2) (Fin k) ℕ :=
  Matrix.of fun r j =>
    match r with
    | 0 => componentLabel S (Sum.inl j)
    | 1 => componentLabel S (Sum.inr j)

/-- Entrywise evaluation of `componentMatrix S` at row `r` and column `j`. -/
@[simp]
theorem componentMatrix_apply {k : ℕ} (S : SetPartition k) (r : Fin 2) (j : Fin k) :
    componentMatrix S r j =
      match r with
      | 0 => componentLabel S (Sum.inl j)
      | 1 => componentLabel S (Sum.inr j) :=
  rfl

/-- Row `0` of `componentMatrix S` records the component labels of the upper vertices. -/
theorem componentMatrix_zero {k : ℕ} (S : SetPartition k) (j : Fin k) :
    componentMatrix S 0 j = componentLabel S (Sum.inl j) :=
  rfl

/-- Row `1` of `componentMatrix S` records the component labels of the lower vertices. -/
theorem componentMatrix_one {k : ℕ} (S : SetPartition k) (j : Fin k) :
    componentMatrix S 1 j = componentLabel S (Sum.inr j) :=
  rfl

/-- The integer partition `λ(S)` formed by the `k` entries of row `0` of `M(S)`. -/
def upperRowPartition {k : ℕ} (S : SetPartition k) : Σ m : ℕ, m.Partition :=
  let parts : Multiset ℕ := (Finset.univ : Finset (Fin k)).val.map fun j => componentMatrix S 0 j
  ⟨parts.sum, ⟨parts, by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hi
    exact one_le_componentLabel S (Sum.inl j), rfl⟩⟩

/-- The integer partition `μ(S)` formed by the `k` entries of row `1` of `M(S)`. -/
def lowerRowPartition {k : ℕ} (S : SetPartition k) : Σ m : ℕ, m.Partition :=
  let parts : Multiset ℕ := (Finset.univ : Finset (Fin k)).val.map fun j => componentMatrix S 1 j
  ⟨parts.sum, ⟨parts, by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hi
    exact one_le_componentLabel S (Sum.inr j), rfl⟩⟩

/-- The multiset of parts of `upperRowPartition S` consists of the row-`0` entries of
`componentMatrix S`. -/
theorem upperRowPartition_parts {k : ℕ} (S : SetPartition k) :
    (upperRowPartition S).2.parts =
      (Finset.univ : Finset (Fin k)).val.map fun j => componentMatrix S 0 j :=
  rfl

/-- The multiset of parts of `lowerRowPartition S` consists of the row-`1` entries of
`componentMatrix S`. -/
theorem lowerRowPartition_parts {k : ℕ} (S : SetPartition k) :
    (lowerRowPartition S).2.parts =
      (Finset.univ : Finset (Fin k)).val.map fun j => componentMatrix S 1 j :=
  rfl

/-- Bounds on every part of the upper row partition `(upperRowPartition S).2`. -/
theorem mem_upperRowPartition_bounds {k : ℕ} (S : SetPartition k) {p : ℕ}
    (hp : p ∈ (upperRowPartition S).2.parts) :
    1 ≤ p ∧ p ≤ S.parts.card ∧ S.parts.card ≤ 2 * k := by
  rw [upperRowPartition_parts] at hp
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hp
  exact ⟨one_le_componentLabel S (Sum.inl j),
    componentLabel_le_parts_card S (Sum.inl j), parts_card_le_two_mul S⟩

/-- Bounds on every part of the lower row partition `(lowerRowPartition S).2`. -/
theorem mem_lowerRowPartition_bounds {k : ℕ} (S : SetPartition k) {p : ℕ}
    (hp : p ∈ (lowerRowPartition S).2.parts) :
    1 ≤ p ∧ p ≤ S.parts.card ∧ S.parts.card ≤ 2 * k := by
  rw [lowerRowPartition_parts] at hp
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hp
  exact ⟨one_le_componentLabel S (Sum.inr j),
    componentLabel_le_parts_card S (Sum.inr j), parts_card_le_two_mul S⟩

/-- The upper row partition `(upperRowPartition S).2` has exactly `k` parts. -/
theorem card_upperRowPartition_parts {k : ℕ} (S : SetPartition k) :
    (upperRowPartition S).2.parts.card = k := by
  rw [upperRowPartition_parts, Multiset.card_map, Finset.card_val, Finset.card_fin]

/-- The lower row partition `(lowerRowPartition S).2` has exactly `k` parts. -/
theorem card_lowerRowPartition_parts {k : ℕ} (S : SetPartition k) :
    (lowerRowPartition S).2.parts.card = k := by
  rw [lowerRowPartition_parts, Multiset.card_map, Finset.card_val, Finset.card_fin]

/-! ### Verification of the paper's `k = 2` and `k = 5` examples -/

/-- The `k = 2` set partition `{{1}, {2, 1', 2'}}`. -/
def exampleK2Left : SetPartition 2 :=
  mkSetPartition
    {{Sum.inl 0}, {Sum.inl 1, Sum.inr 0, Sum.inr 1}}
    (by decide) (finPairwiseDisjointOfForall _ (by decide)) (by decide)

/-- The `k = 2` set partition `{{2}, {1, 1', 2'}}`. -/
def exampleK2Right : SetPartition 2 :=
  mkSetPartition
    {{Sum.inl 1}, {Sum.inl 0, Sum.inr 0, Sum.inr 1}}
    (by decide) (finPairwiseDisjointOfForall _ (by decide)) (by decide)

/-- Verification that `exampleK2Left` and `exampleK2Right` are `\wasylozenge`-equivalent. -/
theorem exampleK2_lozenge : LozengeRel 2 exampleK2Left exampleK2Right := by
  refine ⟨Equiv.swap 0 1, 1, ?_⟩
  ext B
  rw [relabelSetPartition_parts]
  simp only [exampleK2Left, exampleK2Right, mkSetPartition_parts, mem_insert, mem_singleton]
  constructor
  · rintro ⟨A, rfl | rfl, rfl⟩
    · left; decide
    · right; decide
  · rintro (rfl | rfl)
    · exact ⟨{Sum.inl 0}, Or.inl rfl, by decide⟩
    · exact ⟨{Sum.inl 1, Sum.inr 0, Sum.inr 1}, Or.inr rfl, by decide⟩

/-- Swapping the upper vertices of `exampleK2Left` produces `exampleK2Right`. -/
theorem exampleK2_lozenge_explicit :
    relabelSetPartition (Equiv.swap 0 1) 1 exampleK2Left = exampleK2Right := by
  ext B
  rw [relabelSetPartition_parts]
  simp only [exampleK2Left, exampleK2Right, mkSetPartition_parts, mem_insert, mem_singleton]
  constructor
  · rintro ⟨A, rfl | rfl, rfl⟩
    · left; decide
    · right; decide
  · rintro (rfl | rfl)
    · exact ⟨{Sum.inl 0}, Or.inl rfl, by decide⟩
    · exact ⟨{Sum.inl 1, Sum.inr 0, Sum.inr 1}, Or.inr rfl, by decide⟩

/-- The first `k = 5` set partition `{{1, 2, 3, 5'}, {4, 5}, {1', 2'}, {3', 4'}}`. -/
def exampleK5First : SetPartition 5 :=
  mkSetPartition
    { {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 4},
      {Sum.inl 3, Sum.inl 4},
      {Sum.inr 0, Sum.inr 1},
      {Sum.inr 2, Sum.inr 3} }
    (by
      intro B hB
      simp only [mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact ⟨Sum.inl 0, by simp⟩
      · exact ⟨Sum.inl 3, by simp⟩
      · exact ⟨Sum.inr 0, by simp⟩
      · exact ⟨Sum.inr 2, by simp⟩)
    (finPairwiseDisjointOfForall _ (by
      intro A hA B hB hAB
      simp only [mem_insert, mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
        (first | exact False.elim (hAB rfl) | decide)))
    (by
      intro v
      rcases v with i | j
      · fin_cases i
        · exact ⟨{Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 4}, by simp, by simp⟩
        · exact ⟨{Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 4}, by simp, by simp⟩
        · exact ⟨{Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 4}, by simp, by simp⟩
        · exact ⟨{Sum.inl 3, Sum.inl 4}, by simp, by simp⟩
        · exact ⟨{Sum.inl 3, Sum.inl 4}, by simp, by simp⟩
      · fin_cases j
        · exact ⟨{Sum.inr 0, Sum.inr 1}, by simp, by simp⟩
        · exact ⟨{Sum.inr 0, Sum.inr 1}, by simp, by simp⟩
        · exact ⟨{Sum.inr 2, Sum.inr 3}, by simp, by simp⟩
        · exact ⟨{Sum.inr 2, Sum.inr 3}, by simp, by simp⟩
        · exact ⟨{Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 4}, by simp, by simp⟩)

/-- The second `k = 5` set partition `{{2, 3, 4, 5'}, {5, 1}, {1', 3'}, {2', 4'}}`. -/
def exampleK5Second : SetPartition 5 :=
  mkSetPartition
    { {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 4},
      {Sum.inl 4, Sum.inl 0},
      {Sum.inr 0, Sum.inr 2},
      {Sum.inr 1, Sum.inr 3} }
    (by
      intro B hB
      simp only [mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact ⟨Sum.inl 1, by simp⟩
      · exact ⟨Sum.inl 4, by simp⟩
      · exact ⟨Sum.inr 0, by simp⟩
      · exact ⟨Sum.inr 1, by simp⟩)
    (finPairwiseDisjointOfForall _ (by
      intro A hA B hB hAB
      simp only [mem_insert, mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
        (first | exact False.elim (hAB rfl) | decide)))
    (by
      intro v
      rcases v with i | j
      · fin_cases i
        · exact ⟨{Sum.inl 4, Sum.inl 0}, by simp, by simp⟩
        · exact ⟨{Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 4}, by simp, by simp⟩
        · exact ⟨{Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 4}, by simp, by simp⟩
        · exact ⟨{Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 4}, by simp, by simp⟩
        · exact ⟨{Sum.inl 4, Sum.inl 0}, by simp, by simp⟩
      · fin_cases j
        · exact ⟨{Sum.inr 0, Sum.inr 2}, by simp, by simp⟩
        · exact ⟨{Sum.inr 1, Sum.inr 3}, by simp, by simp⟩
        · exact ⟨{Sum.inr 0, Sum.inr 2}, by simp, by simp⟩
        · exact ⟨{Sum.inr 1, Sum.inr 3}, by simp, by simp⟩
        · exact ⟨{Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 4}, by simp, by simp⟩)

/-- Verification that `exampleK5First` and `exampleK5Second` are `\wasylozenge`-equivalent. -/
theorem exampleK5_lozenge : LozengeRel 5 exampleK5First exampleK5Second := by
  let α : Equiv.Perm (Fin 5) :=
    ⟨fun i => i + 1, fun i => i - 1, fun i => by simp, fun i => by simp⟩
  let β : Equiv.Perm (Fin 5) := Equiv.swap 1 2
  refine ⟨α, β, ?_⟩
  ext B
  rw [relabelSetPartition_parts]
  simp only [exampleK5First, exampleK5Second, mkSetPartition_parts, mem_insert, mem_singleton]
  have h1 : ({Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 4} : Finset (Fin 5 ⊕ Fin 5)).map
      (Equiv.sumCongr α β).toEmbedding = {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 4} := by
    ext v; rw [Finset.mem_map_equiv]
    rcases v with i | j
    · fin_cases i <;> decide
    · fin_cases j <;> decide
  have h2 : ({Sum.inl 3, Sum.inl 4} : Finset (Fin 5 ⊕ Fin 5)).map
      (Equiv.sumCongr α β).toEmbedding = {Sum.inl 4, Sum.inl 0} := by
    ext v; rw [Finset.mem_map_equiv]
    rcases v with i | j
    · fin_cases i <;> decide
    · fin_cases j <;> decide
  have h3 : ({Sum.inr 0, Sum.inr 1} : Finset (Fin 5 ⊕ Fin 5)).map
      (Equiv.sumCongr α β).toEmbedding = {Sum.inr 0, Sum.inr 2} := by
    ext v; rw [Finset.mem_map_equiv]
    rcases v with i | j
    · fin_cases i <;> decide
    · fin_cases j <;> decide
  have h4 : ({Sum.inr 2, Sum.inr 3} : Finset (Fin 5 ⊕ Fin 5)).map
      (Equiv.sumCongr α β).toEmbedding = {Sum.inr 1, Sum.inr 3} := by
    ext v; rw [Finset.mem_map_equiv]
    rcases v with i | j
    · fin_cases i <;> decide
    · fin_cases j <;> decide
  constructor
  · rintro ⟨A, rfl | rfl | rfl | rfl, rfl⟩
    · left; exact h1
    · right; left; exact h2
    · right; right; left; exact h3
    · right; right; right; exact h4
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, h1⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h2⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h3⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), h4⟩

private theorem blockRel_of_blockMinRank_lt {k : ℕ} {A B : Finset (Fin k ⊕ Fin k)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hlt : blockMinRank A hA < blockMinRank B hB) :
    blockRel A B := by
  change blockOrderKey A * 2 ^ (k + k) + blockBitmask A ≤
    blockOrderKey B * 2 ^ (k + k) + blockBitmask B
  have h1 : blockOrderKey A + 1 ≤ blockOrderKey B := by
    simpa [blockOrderKey, hA, hB] using hlt
  have hmA : blockBitmask A < 2 ^ (k + k) := blockBitmask_lt A
  have hm1 : (blockOrderKey A + 1) * 2 ^ (k + k) ≤ blockOrderKey B * 2 ^ (k + k) :=
    Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at hm1
  omega

private theorem exampleK5First_orderedBlocks :
    orderedBlocks exampleK5First =
      [ {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 4},
        {Sum.inl 3, Sum.inl 4},
        {Sum.inr 0, Sum.inr 1},
        {Sum.inr 2, Sum.inr 3} ] := by
  apply orderedBlocks_eq_of_perm_sorted
  · intro B; simp [exampleK5First]
  · decide
  · have hlt01 : blockRel
        ({Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 4} : Finset (Fin 5 ⊕ Fin 5))
        {Sum.inl 3, Sum.inl 4} :=
      blockRel_of_blockMinRank_lt (by decide) (by decide) (by decide)
    have hlt02 : blockRel
        ({Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 4} : Finset (Fin 5 ⊕ Fin 5))
        {Sum.inr 0, Sum.inr 1} :=
      blockRel_of_blockMinRank_lt (by decide) (by decide) (by decide)
    have hlt03 : blockRel
        ({Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 4} : Finset (Fin 5 ⊕ Fin 5))
        {Sum.inr 2, Sum.inr 3} :=
      blockRel_of_blockMinRank_lt (by decide) (by decide) (by decide)
    have hlt12 : blockRel ({Sum.inl 3, Sum.inl 4} : Finset (Fin 5 ⊕ Fin 5))
        {Sum.inr 0, Sum.inr 1} :=
      blockRel_of_blockMinRank_lt (by decide) (by decide) (by decide)
    have hlt13 : blockRel ({Sum.inl 3, Sum.inl 4} : Finset (Fin 5 ⊕ Fin 5))
        {Sum.inr 2, Sum.inr 3} :=
      blockRel_of_blockMinRank_lt (by decide) (by decide) (by decide)
    have hlt23 : blockRel ({Sum.inr 0, Sum.inr 1} : Finset (Fin 5 ⊕ Fin 5))
        {Sum.inr 2, Sum.inr 3} :=
      blockRel_of_blockMinRank_lt (by decide) (by decide) (by decide)
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_,
        List.pairwise_cons.2 ⟨?_, List.pairwise_singleton _ _⟩⟩⟩
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> assumption
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> assumption
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl; exact hlt23

private theorem exampleK5Second_orderedBlocks :
    orderedBlocks exampleK5Second =
      [ {Sum.inl 4, Sum.inl 0},
        {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 4},
        {Sum.inr 0, Sum.inr 2},
        {Sum.inr 1, Sum.inr 3} ] := by
  apply orderedBlocks_eq_of_perm_sorted
  · intro B; simp [exampleK5Second]; tauto
  · decide
  · have hlt01 : blockRel ({Sum.inl 4, Sum.inl 0} : Finset (Fin 5 ⊕ Fin 5))
        {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 4} :=
      blockRel_of_blockMinRank_lt (by decide) (by decide) (by decide)
    have hlt02 : blockRel ({Sum.inl 4, Sum.inl 0} : Finset (Fin 5 ⊕ Fin 5))
        {Sum.inr 0, Sum.inr 2} :=
      blockRel_of_blockMinRank_lt (by decide) (by decide) (by decide)
    have hlt03 : blockRel ({Sum.inl 4, Sum.inl 0} : Finset (Fin 5 ⊕ Fin 5))
        {Sum.inr 1, Sum.inr 3} :=
      blockRel_of_blockMinRank_lt (by decide) (by decide) (by decide)
    have hlt12 : blockRel
        ({Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 4} : Finset (Fin 5 ⊕ Fin 5))
        {Sum.inr 0, Sum.inr 2} :=
      blockRel_of_blockMinRank_lt (by decide) (by decide) (by decide)
    have hlt13 : blockRel
        ({Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 4} : Finset (Fin 5 ⊕ Fin 5))
        {Sum.inr 1, Sum.inr 3} :=
      blockRel_of_blockMinRank_lt (by decide) (by decide) (by decide)
    have hlt23 : blockRel ({Sum.inr 0, Sum.inr 2} : Finset (Fin 5 ⊕ Fin 5))
        {Sum.inr 1, Sum.inr 3} :=
      blockRel_of_blockMinRank_lt (by decide) (by decide) (by decide)
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_,
        List.pairwise_cons.2 ⟨?_, List.pairwise_singleton _ _⟩⟩⟩
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> assumption
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> assumption
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl; exact hlt23

/-- Explicit component matrix `M(exampleK5First)` for the first `k = 5` example. -/
theorem exampleK5First_componentMatrix :
    componentMatrix exampleK5First = ![![1, 1, 1, 2, 2], ![3, 3, 4, 4, 1]] := by
  have hB0 : ({Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 4} : Finset (Fin 5 ⊕ Fin 5)) ∈
      exampleK5First.parts := by simp [exampleK5First]
  have hB1 : ({Sum.inl 3, Sum.inl 4} : Finset (Fin 5 ⊕ Fin 5)) ∈ exampleK5First.parts := by
    simp [exampleK5First]
  have hB2 : ({Sum.inr 0, Sum.inr 1} : Finset (Fin 5 ⊕ Fin 5)) ∈ exampleK5First.parts := by
    simp [exampleK5First]
  have hB3 : ({Sum.inr 2, Sum.inr 3} : Finset (Fin 5 ⊕ Fin 5)) ∈ exampleK5First.parts := by
    simp [exampleK5First]
  have hl := fun v B hv hB =>
    componentLabel_eq_of_orderedBlocks_eq exampleK5First exampleK5First_orderedBlocks
      (v := v) (B := B) hB hv
  ext r j
  fin_cases r <;> fin_cases j <;> simp only [componentMatrix, Matrix.of_apply]
  · rw [hl _ _ (by decide) hB0]; decide
  · rw [hl _ _ (by decide) hB0]; decide
  · rw [hl _ _ (by decide) hB0]; decide
  · rw [hl _ _ (by decide) hB1]; decide
  · rw [hl _ _ (by decide) hB1]; decide
  · rw [hl _ _ (by decide) hB2]; decide
  · rw [hl _ _ (by decide) hB2]; decide
  · rw [hl _ _ (by decide) hB3]; decide
  · rw [hl _ _ (by decide) hB3]; decide
  · rw [hl _ _ (by decide) hB0]; decide

/-- Explicit component matrix `M(exampleK5Second)` for the second `k = 5` example. -/
theorem exampleK5Second_componentMatrix :
    componentMatrix exampleK5Second = ![![1, 2, 2, 2, 1], ![3, 4, 3, 4, 2]] := by
  have hB0 : ({Sum.inl 4, Sum.inl 0} : Finset (Fin 5 ⊕ Fin 5)) ∈ exampleK5Second.parts := by
    simp [exampleK5Second]
  have hB1 : ({Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 4} : Finset (Fin 5 ⊕ Fin 5)) ∈
      exampleK5Second.parts := by simp [exampleK5Second]
  have hB2 : ({Sum.inr 0, Sum.inr 2} : Finset (Fin 5 ⊕ Fin 5)) ∈ exampleK5Second.parts := by
    simp [exampleK5Second]
  have hB3 : ({Sum.inr 1, Sum.inr 3} : Finset (Fin 5 ⊕ Fin 5)) ∈ exampleK5Second.parts := by
    simp [exampleK5Second]
  have hl := fun v B hv hB =>
    componentLabel_eq_of_orderedBlocks_eq exampleK5Second exampleK5Second_orderedBlocks
      (v := v) (B := B) hB hv
  ext r j
  fin_cases r <;> fin_cases j <;> simp only [componentMatrix, Matrix.of_apply]
  · rw [hl _ _ (by decide) hB0]; decide
  · rw [hl _ _ (by decide) hB1]; decide
  · rw [hl _ _ (by decide) hB1]; decide
  · rw [hl _ _ (by decide) hB1]; decide
  · rw [hl _ _ (by decide) hB0]; decide
  · rw [hl _ _ (by decide) hB2]; decide
  · rw [hl _ _ (by decide) hB3]; decide
  · rw [hl _ _ (by decide) hB2]; decide
  · rw [hl _ _ (by decide) hB3]; decide
  · rw [hl _ _ (by decide) hB1]; decide

private theorem multiset_sort_ge_eq {m : Multiset ℕ} {l : List ℕ}
    (hm : m = ↑l) (hl : l.Pairwise (· ≥ ·)) :
    m.sort (· ≥ ·) = l := by
  subst hm
  have hperm : List.Perm ((l : Multiset ℕ).sort (· ≥ ·)) l :=
    Multiset.coe_eq_coe.1 (Multiset.sort_eq (r := (· ≥ ·)) (s := (l : Multiset ℕ)))
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hl

/-- The descending-sorted upper row partition of `exampleK5First` is `[2, 2, 1, 1, 1]`. -/
theorem exampleK5First_upperRowPartition :
    (upperRowPartition exampleK5First).2.parts.sort (· ≥ ·) = [2, 2, 1, 1, 1] := by
  refine multiset_sort_ge_eq ?_ (by decide)
  have huniv : (Finset.univ : Finset (Fin 5)).val = ↑(List.finRange 5) := by simp [Fin.univ_def]
  rw [upperRowPartition_parts, huniv, Multiset.map_coe, exampleK5First_componentMatrix]
  exact Quot.sound (by decide)

/-- The descending-sorted lower row partition of `exampleK5First` is `[4, 4, 3, 3, 1]`. -/
theorem exampleK5First_lowerRowPartition :
    (lowerRowPartition exampleK5First).2.parts.sort (· ≥ ·) = [4, 4, 3, 3, 1] := by
  refine multiset_sort_ge_eq ?_ (by decide)
  have huniv : (Finset.univ : Finset (Fin 5)).val = ↑(List.finRange 5) := by simp [Fin.univ_def]
  rw [lowerRowPartition_parts, huniv, Multiset.map_coe, exampleK5First_componentMatrix]
  exact Quot.sound (by decide)

/-- The descending-sorted upper row partition of `exampleK5Second` is `[2, 2, 2, 1, 1]`. -/
theorem exampleK5Second_upperRowPartition :
    (upperRowPartition exampleK5Second).2.parts.sort (· ≥ ·) = [2, 2, 2, 1, 1] := by
  refine multiset_sort_ge_eq ?_ (by decide)
  have huniv : (Finset.univ : Finset (Fin 5)).val = ↑(List.finRange 5) := by simp [Fin.univ_def]
  rw [upperRowPartition_parts, huniv, Multiset.map_coe, exampleK5Second_componentMatrix]
  exact Quot.sound (by decide)

/-- The descending-sorted lower row partition of `exampleK5Second` is `[4, 4, 3, 3, 2]`. -/
theorem exampleK5Second_lowerRowPartition :
    (lowerRowPartition exampleK5Second).2.parts.sort (· ≥ ·) = [4, 4, 3, 3, 2] := by
  refine multiset_sort_ge_eq ?_ (by decide)
  have huniv : (Finset.univ : Finset (Fin 5)).val = ↑(List.finRange 5) := by simp [Fin.univ_def]
  rw [lowerRowPartition_parts, huniv, Multiset.map_coe, exampleK5Second_componentMatrix]
  exact Quot.sound (by decide)

end Papers.arxiv_2406_02478
