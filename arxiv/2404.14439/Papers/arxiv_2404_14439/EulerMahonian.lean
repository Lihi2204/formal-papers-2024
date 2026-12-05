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

public import PaperLib.Combinatorics.Enumerative.QStirling
public import Papers.arxiv_2404_14439.SteingrimssonStats

/-!
# Steingrímsson's Euler--Mahonian Theorem on Ordered Set Partitions

This module proves Steingrímsson's Euler--Mahonian generating-function theorem for
$\mathrm{ROS}, \mathrm{RCB}, \mathrm{LOS}, \mathrm{LCB}$ over $O\Pi_{n,k}$ in terms of
Carlitz $q$-Stirling numbers $S_q(n, k)$ and $q$-factorials $[k]_q!$ (`arXiv:2404.14439v1`,
lines 185--192).

## Main declarations

- `Papers.arxiv_2404_14439.OrderedSetPartition.sum_pow_capROS`, `sum_pow_capRCB`,
  `sum_pow_capLOS`, `sum_pow_capLCB`, `card_eq`.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.14439v1`, lines 185--192):
- Theorem 4 (lines 185--192): `OrderedSetPartition.sum_pow_capROS`,
  `OrderedSetPartition.sum_pow_capRCB`, `OrderedSetPartition.sum_pow_capLOS`,
  `OrderedSetPartition.sum_pow_capLCB`.
-/

public section

namespace Papers.arxiv_2404_14439

open scoped Finset

namespace OrderedSetPartition

/-! ### 5. Inductive Insertion Bijections and Steingrímsson's Euler--Mahonian Theorem -/

private lemma card_filter_gt_fin {k : ℕ} (r : Fin (k + 1)) :
    #(Finset.univ.filter fun b : Fin (k + 1) ↦ r < b) = k - r.1 := by
  rw [← Finset.card_fin (k - r.1)]
  refine (Finset.card_nbij (fun j : Fin (k - r.1) ↦ (⟨r.1 + 1 + j.1, by omega⟩ : Fin (k + 1)))
    ?_ ?_ ?_).symm
  · intro j _; rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by change r.1 < r.1 + 1 + j.1; omega⟩
  · intro j₁ _ j₂ _ h; have := Fin.mk.inj h; exact Fin.ext (by omega)
  · intro b hb; have hlt : r.1 < b.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    exact ⟨⟨b.1 - (r.1 + 1), by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
      Fin.ext (by change r.1 + 1 + (b.1 - (r.1 + 1)) = b.1; omega)⟩

private lemma sum_fin_pow_sub {A : Type*} [Semiring A] (q : A) (k : ℕ) :
    ∑ r : Fin (k + 1), q ^ (k - r.1) = QAnalogue.qInt q (k + 1) := by
  rw [QAnalogue.qInt_def]
  refine Finset.sum_nbij (fun r : Fin (k + 1) ↦ k - r.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro r _; rw [Finset.mem_range]; omega
  · intro r₁ _ r₂ _ h; dsimp only at h; exact Fin.ext (by omega)
  · intro m hm; have hm' : m < k + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hm)
    exact ⟨⟨k - m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
      by change k - (k - m) = m; omega⟩

private lemma sum_attach_Icc_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : (x : ℕ) → x ∈ Finset.Icc 1 (n + 1) → M) :
    ∑ i ∈ (Finset.Icc 1 (n + 1)).attach, f i.1 i.2 =
      (∑ i ∈ (Finset.Icc 1 n).attach,
        f i.1 (Finset.Icc_subset_Icc_right (Nat.le_succ n) i.2)) +
      f (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) := by
  let emb : {x // x ∈ Finset.Icc 1 n} ↪ {x // x ∈ Finset.Icc 1 (n + 1)} :=
    ⟨fun i ↦ ⟨i.1, Finset.Icc_subset_Icc_right (Nat.le_succ n) i.2⟩,
      fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let topEl : {x // x ∈ Finset.Icc 1 (n + 1)} := ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  have hnotmem : topEl ∉ (Finset.Icc 1 n).attach.map emb := by
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.ext_iff, emb, topEl]
    rintro ⟨⟨x, hx⟩, rfl⟩; have := (Finset.mem_Icc.mp hx).2; omega
  have hunion : (Finset.Icc 1 (n + 1)).attach = insert topEl ((Finset.Icc 1 n).attach.map emb) := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_map, true_and, Subtype.ext_iff,
      emb, topEl]
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    have hx' := Finset.mem_Icc.mp hx
    rcases eq_or_lt_of_le hx'.2 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨x, Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩⟩, rfl⟩
  rw [hunion, Finset.sum_insert hnotmem, Finset.sum_map, add_comm]; rfl

private def IsSingletonTop {n k : ℕ} (π : OrderedSetPartition (n + 1) (k + 1)) : Prop :=
  π.blocks (π.blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) = {n + 1}

private instance instDecidablePredIsSingletonTop {n k : ℕ} :
    DecidablePred (@IsSingletonTop n k) := fun π ↦ by unfold IsSingletonTop; exact inferInstance

private def insertSingleton {n k : ℕ} (r : Fin (k + 1)) (π' : OrderedSetPartition n k) :
    OrderedSetPartition (n + 1) (k + 1) where
  blocks := r.insertNth {n + 1} π'.blocks
  nonempty b := by rcases r.eq_self_or_eq_succAbove b with rfl | ⟨j, rfl⟩ <;> simp [π'.nonempty]
  pairwiseDisjoint b₁ b₂ hne := by
    dsimp only
    rcases r.eq_self_or_eq_succAbove b₁ with hb₁ | ⟨j₁, rfl⟩ <;>
      rcases r.eq_self_or_eq_succAbove b₂ with hb₂ | ⟨j₂, rfl⟩
    · exact absurd (hb₁.trans hb₂.symm) hne
    · subst hb₁
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Finset.disjoint_singleton_left]
      intro hm; have := (Finset.mem_Icc.mp (π'.subset_Icc j₂ hm)).2; omega
    · subst hb₂
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, Finset.disjoint_singleton_right]
      intro hm; have := (Finset.mem_Icc.mp (π'.subset_Icc j₁ hm)).2; omega
    · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact π'.pairwiseDisjoint fun h ↦ hne (congrArg r.succAbove h)
  biUnion_eq := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨?_, fun ⟨hx1, hxn1⟩ ↦ ?_⟩
    · rintro ⟨b, hxb⟩; rcases r.eq_self_or_eq_succAbove b with hb | ⟨j, rfl⟩
      · subst hb; rw [Fin.insertNth_apply_same, Finset.mem_singleton] at hxb; omega
      · rw [Fin.insertNth_apply_succAbove] at hxb
        have := Finset.mem_Icc.mp (π'.subset_Icc j hxb); omega
    · rcases eq_or_lt_of_le hxn1 with rfl | hlt
      · exact ⟨r, by simp⟩
      · have hx' : x ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hx1, by omega⟩
        rw [← π'.biUnion_eq, Finset.mem_biUnion] at hx'
        rcases hx' with ⟨j, _, hxj⟩; exact ⟨r.succAbove j, by simpa using hxj⟩

private lemma blockOf_top_insertSingleton {n k : ℕ} (r : Fin (k + 1))
    (π' : OrderedSetPartition n k) :
    (insertSingleton r π').blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) = r := by
  rw [blockOf_eq_iff]; simp [insertSingleton]

private lemma isSingletonTop_insertSingleton {n k : ℕ} (r : Fin (k + 1))
    (π' : OrderedSetPartition n k) : IsSingletonTop (insertSingleton r π') := by
  unfold IsSingletonTop; rw [blockOf_top_insertSingleton]; simp [insertSingleton]

private def eraseSingleton {n k : ℕ} (π : OrderedSetPartition (n + 1) (k + 1))
    (h : IsSingletonTop π) : OrderedSetPartition n k where
  blocks j := π.blocks ((π.blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).succAbove j)
  nonempty j := π.nonempty _
  pairwiseDisjoint _ _ hne := π.pairwiseDisjoint (Fin.succAbove_right_injective.ne hne)
  biUnion_eq := by
    let r := π.blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨fun ⟨j, hxj⟩ ↦ ?_, fun ⟨hx1, hxn⟩ ↦ ?_⟩
    · have hxIcc := Finset.mem_Icc.mp (π.subset_Icc (r.succAbove j) hxj)
      have : x ≠ n + 1 := fun heq ↦ Finset.disjoint_left.mp
        (π.pairwiseDisjoint (Fin.succAbove_ne r j)) (heq ▸ hxj)
        (π.mem_blocks_blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      omega
    · have hxIcc : x ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨hx1, by omega⟩
      let b := π.blockOf x hxIcc
      have hxb : x ∈ π.blocks b := π.mem_blocks_blockOf x hxIcc
      rcases r.eq_self_or_eq_succAbove b with hbr | ⟨j, hbj⟩
      · rw [hbr, (h : π.blocks r = {n + 1}), Finset.mem_singleton] at hxb; omega
      · rw [hbj] at hxb; exact ⟨j, hxb⟩

private lemma insertSingleton_eraseSingleton {n k : ℕ} (π : OrderedSetPartition (n + 1) (k + 1))
    (h : IsSingletonTop π) :
    insertSingleton (π.blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      (eraseSingleton π h) = π := by
  let r := π.blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  ext b x; change x ∈ (insertSingleton r (eraseSingleton π h)).blocks b ↔ x ∈ π.blocks b
  rcases r.eq_self_or_eq_succAbove b with hb | ⟨j, rfl⟩
  · subst hb; have hr : π.blocks r = {n + 1} := h
    rw [hr]; simp [insertSingleton]
  · simp [insertSingleton, eraseSingleton, r]

private lemma ros_insertSingleton {n k : ℕ} (r : Fin (k + 1)) (π' : OrderedSetPartition n k) :
    (insertSingleton r π').ros = π'.ros + (k - r.1) := by
  let π := insertSingleton r π'
  have hop_r : π.opener r = n + 1 := by rw [opener_def]; simp [π, insertSingleton]
  have hop_succ : ∀ j : Fin k, π.opener (r.succAbove j) = π'.opener j := fun j ↦ by
    rw [opener_def, opener_def]; simp [π, insertSingleton]
  have h1 : ∑ i ∈ (Finset.Icc 1 n).attach,
      π.rosCoord i.1 (Finset.Icc_subset_Icc_right (Nat.le_succ n) i.2) = π'.ros := by
    rw [π'.ros_def]; refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
    have hx' : x ∈ Finset.Icc 1 (n + 1) := Finset.Icc_subset_Icc_right (Nat.le_succ n) hx
    have hxn : x ≤ n := (Finset.mem_Icc.mp hx).2
    have hblk_x : π.blockOf x hx' = r.succAbove (π'.blockOf x hx) := by
      rw [π.blockOf_eq_iff hx']; simp [π, insertSingleton, π'.mem_blocks_blockOf x hx]
    rw [π.rosCoord_eq_card_blocks x hx', π'.rosCoord_eq_card_blocks x hx, hblk_x]
    refine (Finset.card_nbij r.succAbove ?_
      (fun _ _ _ _ h ↦ r.succAbove_right_injective h) ?_).symm
    · intro j hj; rcases Finset.mem_filter.mp (Finset.mem_coe.mp hj) with ⟨_, hj1, hj2⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hop_succ]; exact hj1, Fin.succAbove_lt_succAbove_iff.mpr hj2⟩)
    · intro b hb; rcases Finset.mem_filter.mp (Finset.mem_coe.mp hb) with ⟨_, hb1, hb2⟩
      rcases r.eq_self_or_eq_succAbove b with hb' | ⟨j, rfl⟩
      · subst hb'; rw [hop_r] at hb1; omega
      · rw [hop_succ] at hb1; rw [Fin.succAbove_lt_succAbove_iff] at hb2
        exact ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1, hb2⟩), rfl⟩
  have h2 : π.rosCoord (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) = k - r.1 := by
    have htop : n + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [π.rosCoord_eq_card_blocks (n + 1) htop, blockOf_top_insertSingleton r π',
      ← card_filter_gt_fin r]
    congr 1; ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hrb; rcases r.eq_self_or_eq_succAbove b with hb | ⟨j, rfl⟩
    · subst hb; exact absurd rfl (ne_of_gt hrb)
    · rw [hop_succ]; have := (Finset.mem_Icc.mp (π'.opener_mem_Icc j)).2; omega
  rw [ros_def, sum_attach_Icc_succ, h1, h2]

private lemma capROS_insertSingleton {n k : ℕ} (r : Fin (k + 1)) (π' : OrderedSetPartition n k) :
    (insertSingleton r π').capROS = k + (k - r.1) + π'.capROS := by
  have hchoose : (k + 1).choose 2 = k + k.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  rw [capROS_def, capROS_def, ros_insertSingleton, hchoose]; omega

private def insertIntoBlock {n k : ℕ} (r : Fin (k + 1)) (π' : OrderedSetPartition n (k + 1)) :
    OrderedSetPartition (n + 1) (k + 1) where
  blocks b := if b = r then insert (n + 1) (π'.blocks r) else π'.blocks b
  nonempty b := by
    split_ifs
    · exact Finset.insert_nonempty _ _
    · exact π'.nonempty b
  pairwiseDisjoint b₁ b₂ hne := by
    dsimp only
    have hnot : ∀ b : Fin (k + 1), n + 1 ∉ π'.blocks b := fun b hm ↦ by
      have := (Finset.mem_Icc.mp (π'.subset_Icc b hm)).2; omega
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hne
    · subst h1; exact Finset.disjoint_insert_left.mpr ⟨hnot b₂, π'.pairwiseDisjoint hne⟩
    · subst h2; exact Finset.disjoint_insert_right.mpr ⟨hnot b₁, π'.pairwiseDisjoint hne⟩
    · exact π'.pairwiseDisjoint hne
  biUnion_eq := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨?_, fun ⟨hx1, hxn1⟩ ↦ ?_⟩
    · rintro ⟨b, hxb⟩; split_ifs at hxb with hbr
      · rcases Finset.mem_insert.mp hxb with rfl | hxb'
        · omega
        · have := Finset.mem_Icc.mp (π'.subset_Icc r hxb'); omega
      · have := Finset.mem_Icc.mp (π'.subset_Icc b hxb); omega
    · rcases eq_or_lt_of_le hxn1 with rfl | hlt
      · exact ⟨r, by simp⟩
      · have hx' : x ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hx1, by omega⟩
        rw [← π'.biUnion_eq, Finset.mem_biUnion] at hx'
        rcases hx' with ⟨b, _, hxb⟩; refine ⟨b, ?_⟩
        split_ifs with hbr
        · subst hbr; exact Finset.mem_insert_of_mem hxb
        · exact hxb

private lemma blockOf_top_insertIntoBlock {n k : ℕ} (r : Fin (k + 1))
    (π' : OrderedSetPartition n (k + 1)) :
    (insertIntoBlock r π').blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) = r := by
  rw [blockOf_eq_iff]; simp [insertIntoBlock]

private lemma not_isSingletonTop_insertIntoBlock {n k : ℕ} (r : Fin (k + 1))
    (π' : OrderedSetPartition n (k + 1)) : ¬ IsSingletonTop (insertIntoBlock r π') := by
  unfold IsSingletonTop; rw [blockOf_top_insertIntoBlock]; intro hsing
  obtain ⟨y, hy⟩ := π'.nonempty r
  have := Finset.mem_Icc.mp (π'.subset_Icc r hy)
  have hyin : y ∈ (insertIntoBlock r π').blocks r := by simp [insertIntoBlock, hy]
  rw [hsing, Finset.mem_singleton] at hyin; omega

private def eraseFromBlock {n k : ℕ} (π : OrderedSetPartition (n + 1) (k + 1))
    (h : ¬ IsSingletonTop π) : OrderedSetPartition n (k + 1) where
  blocks b := (π.blocks b).erase (n + 1)
  nonempty b := by
    by_cases hmem : n + 1 ∈ π.blocks b
    · have hb : π.blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) = b :=
        (π.blockOf_eq_iff _).mpr hmem
      have hne_sing : π.blocks b ≠ {n + 1} := fun hs ↦ h (by unfold IsSingletonTop; rwa [hb])
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hempty
      exact hempty.elim (π.nonempty b).ne_empty hne_sing
    · rw [Finset.erase_eq_of_notMem hmem]; exact π.nonempty b
  pairwiseDisjoint b₁ b₂ hne :=
    (π.pairwiseDisjoint hne).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  biUnion_eq := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_Icc]
    exact ⟨fun ⟨b, _, hxb⟩ ↦ by have := Finset.mem_Icc.mp (π.subset_Icc b hxb); omega,
      fun ⟨hx1, hxn⟩ ↦ ⟨π.blockOf x (Finset.mem_Icc.mpr ⟨hx1, by omega⟩), by omega,
        π.mem_blocks_blockOf x _⟩⟩

private lemma insertIntoBlock_eraseFromBlock {n k : ℕ}
    (π : OrderedSetPartition (n + 1) (k + 1)) (h : ¬ IsSingletonTop π) :
    insertIntoBlock (π.blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      (eraseFromBlock π h) = π := by
  let r := π.blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  ext b x; simp only [insertIntoBlock, eraseFromBlock]
  split_ifs with hbr
  · subst hbr
    rw [Finset.insert_erase (π.mem_blocks_blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))]
  · have hnot : n + 1 ∉ π.blocks b := fun hm ↦
      Finset.disjoint_left.mp (π.pairwiseDisjoint hbr) hm
        (π.mem_blocks_blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    rw [Finset.erase_eq_of_notMem hnot]

private lemma opener_insertIntoBlock {n k : ℕ} (r : Fin (k + 1))
    (π' : OrderedSetPartition n (k + 1)) (b : Fin (k + 1)) :
    (insertIntoBlock r π').opener b = π'.opener b := by
  by_cases hbr : b = r
  · subst hbr
    refine le_antisymm ((insertIntoBlock b π').opener_le_of_mem
      (by simp [insertIntoBlock, π'.opener_mem b])) ?_
    rw [(insertIntoBlock b π').opener_def, Finset.le_min'_iff]; intro y hy
    simp only [insertIntoBlock, ↓reduceIte, Finset.mem_insert] at hy
    rcases hy with rfl | hy'
    · have := (Finset.mem_Icc.mp (π'.opener_mem_Icc b)).2; omega
    · exact π'.opener_le_of_mem hy'
  · simp [opener_def, insertIntoBlock, hbr]

private lemma ros_insertIntoBlock {n k : ℕ} (r : Fin (k + 1))
    (π' : OrderedSetPartition n (k + 1)) :
    (insertIntoBlock r π').ros = π'.ros + (k - r.1) := by
  let π := insertIntoBlock r π'
  have h1 : ∑ i ∈ (Finset.Icc 1 n).attach,
      π.rosCoord i.1 (Finset.Icc_subset_Icc_right (Nat.le_succ n) i.2) = π'.ros := by
    rw [π'.ros_def]; refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
    have hx' : x ∈ Finset.Icc 1 (n + 1) := Finset.Icc_subset_Icc_right (Nat.le_succ n) hx
    have hblk : π.blockOf x hx' = π'.blockOf x hx := by
      rw [π.blockOf_eq_iff hx']; dsimp [π, insertIntoBlock]
      split_ifs with hbr
      · subst hbr; exact Finset.mem_insert_of_mem (π'.mem_blocks_blockOf x hx)
      · exact π'.mem_blocks_blockOf x hx
    rw [π.rosCoord_eq_card_blocks x hx', π'.rosCoord_eq_card_blocks x hx, hblk]
    congr 1; ext b; simp [π, opener_insertIntoBlock]
  have h2 : π.rosCoord (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) = k - r.1 := by
    have htop : n + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [π.rosCoord_eq_card_blocks (n + 1) htop, blockOf_top_insertIntoBlock r π',
      ← card_filter_gt_fin r]
    congr 1; ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, opener_insertIntoBlock,
      and_iff_right_iff_imp]
    intro _; have := (Finset.mem_Icc.mp (π'.opener_mem_Icc b)).2; omega
  rw [ros_def, sum_attach_Icc_succ, h1, h2]

private lemma capROS_insertIntoBlock {n k : ℕ} (r : Fin (k + 1))
    (π' : OrderedSetPartition n (k + 1)) :
    (insertIntoBlock r π').capROS = (k - r.1) + π'.capROS := by
  rw [capROS_def, capROS_def, ros_insertIntoBlock]; omega

private lemma sum_singletonTop_pow_capROS {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ π ∈ (Finset.univ : Finset (OrderedSetPartition (n + 1) (k + 1))).filter IsSingletonTop,
      q ^ π.capROS =
      q ^ k * QAnalogue.qInt q (k + 1) * ∑ π' : OrderedSetPartition n k, q ^ π'.capROS := by
  have hbij :
      ∑ π ∈ (Finset.univ : Finset (OrderedSetPartition (n + 1) (k + 1))).filter IsSingletonTop,
        q ^ π.capROS =
        ∑ p : Fin (k + 1) × OrderedSetPartition n k, q ^ (insertSingleton p.1 p.2).capROS := by
    refine (Finset.sum_nbij (fun p : Fin (k + 1) × OrderedSetPartition n k ↦
      insertSingleton p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro p _; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isSingletonTop_insertSingleton p.1 p.2⟩)
    · rintro ⟨r₁, π₁⟩ _ ⟨r₂, π₂⟩ _ h; dsimp only at h
      have hr : r₁ = r₂ := by
        rw [← blockOf_top_insertSingleton r₁ π₁, ← blockOf_top_insertSingleton r₂ π₂, h]
      subst hr
      refine Prod.ext rfl (OrderedSetPartition.ext (funext fun j ↦ ?_))
      have hj := congrArg (fun π ↦ π.blocks (r₁.succAbove j)) h
      simpa [insertSingleton] using hj
    · intro π hπ; have hs : IsSingletonTop π := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ)).2
      exact ⟨(π.blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), eraseSingleton π hs),
        Finset.mem_coe.mpr (Finset.mem_univ _), insertSingleton_eraseSingleton π hs⟩
  calc
    ∑ π ∈ (Finset.univ : Finset (OrderedSetPartition (n + 1) (k + 1))).filter IsSingletonTop,
        q ^ π.capROS
      = ∑ r : Fin (k + 1), ∑ π' : OrderedSetPartition n k,
          (q ^ k * q ^ (k - r.1)) * q ^ π'.capROS := by
          rw [hbij, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun π' _ ↦ ?_
          rw [capROS_insertSingleton, pow_add, pow_add]
    _ = q ^ k * QAnalogue.qInt q (k + 1) * ∑ π' : OrderedSetPartition n k, q ^ π'.capROS := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_fin_pow_sub]

private lemma sum_not_singletonTop_pow_capROS {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ π ∈ (Finset.univ : Finset (OrderedSetPartition (n + 1) (k + 1))).filter
        (fun π ↦ ¬ IsSingletonTop π), q ^ π.capROS =
      QAnalogue.qInt q (k + 1) * ∑ π' : OrderedSetPartition n (k + 1), q ^ π'.capROS := by
  have hbij :
      ∑ π ∈ (Finset.univ : Finset (OrderedSetPartition (n + 1) (k + 1))).filter
          (fun π ↦ ¬ IsSingletonTop π), q ^ π.capROS =
        ∑ p : Fin (k + 1) × OrderedSetPartition n (k + 1),
          q ^ (insertIntoBlock p.1 p.2).capROS := by
    refine (Finset.sum_nbij (fun p : Fin (k + 1) × OrderedSetPartition n (k + 1) ↦
      insertIntoBlock p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro p _; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        not_isSingletonTop_insertIntoBlock p.1 p.2⟩)
    · rintro ⟨r₁, π₁⟩ _ ⟨r₂, π₂⟩ _ h; dsimp only at h
      have hr : r₁ = r₂ := by
        rw [← blockOf_top_insertIntoBlock r₁ π₁, ← blockOf_top_insertIntoBlock r₂ π₂, h]
      subst hr
      refine Prod.ext rfl (OrderedSetPartition.ext (funext fun b ↦ ?_))
      have hb := congrArg (fun π ↦ (π.blocks b).erase (n + 1)) h
      have hn1 : n + 1 ∉ π₁.blocks b := fun hm ↦ by
        have := (Finset.mem_Icc.mp (π₁.subset_Icc b hm)).2; omega
      have hn2 : n + 1 ∉ π₂.blocks b := fun hm ↦ by
        have := (Finset.mem_Icc.mp (π₂.subset_Icc b hm)).2; omega
      dsimp only [insertIntoBlock] at hb
      split_ifs at hb with hbr
      · subst hbr; simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using hb
      · simpa [Finset.erase_eq_of_notMem hn1, Finset.erase_eq_of_notMem hn2] using hb
    · intro π hπ
      have hns : ¬ IsSingletonTop π := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ)).2
      exact ⟨(π.blockOf (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), eraseFromBlock π hns),
        Finset.mem_coe.mpr (Finset.mem_univ _), insertIntoBlock_eraseFromBlock π hns⟩
  calc
    ∑ π ∈ (Finset.univ : Finset (OrderedSetPartition (n + 1) (k + 1))).filter
        (fun π ↦ ¬ IsSingletonTop π), q ^ π.capROS
      = ∑ r : Fin (k + 1), ∑ π' : OrderedSetPartition n (k + 1),
          q ^ (k - r.1) * q ^ π'.capROS := by
          rw [hbij, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun π' _ ↦ ?_
          rw [capROS_insertIntoBlock, pow_add]
    _ = QAnalogue.qInt q (k + 1) * ∑ π' : OrderedSetPartition n (k + 1), q ^ π'.capROS := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_fin_pow_sub]

private lemma isEmpty_zero_succ (k : ℕ) : IsEmpty (OrderedSetPartition 0 (k + 1)) :=
  ⟨fun π ↦ by
    obtain ⟨x, hx⟩ := π.nonempty ⟨0, Nat.succ_pos k⟩
    have hxIcc := π.subset_Icc ⟨0, Nat.succ_pos k⟩ hx; simp at hxIcc⟩

private lemma isEmpty_succ_zero (n : ℕ) : IsEmpty (OrderedSetPartition (n + 1) 0) :=
  ⟨fun π ↦ by
    have h1 : 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩
    rw [← π.biUnion_eq] at h1; simp at h1⟩

private def emptyPartition : OrderedSetPartition 0 0 :=
  ⟨Fin.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0, by simp⟩

private lemma unique_zero_zero : ∀ π : OrderedSetPartition 0 0, π = emptyPartition := fun π ↦ by
  ext j; exact j.elim0

/-- Steingrímsson's Euler--Mahonian generating function for $\mathrm{ROS}$ over any commutative
semiring `A`: $\sum_{\pi \in O\Pi_{n,k}} q^{\mathrm{ROS}\,\pi} = [k]_q!\, S_q(n, k)$. -/
theorem sum_pow_capROS {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ π : OrderedSetPartition n k, q ^ (capROS π) =
      QAnalogue.qFactorial q k * QAnalogue.qStirlingSecond q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have hsub : (Finset.univ : Finset (OrderedSetPartition 0 0)) = {emptyPartition} := by
        ext π; simp [unique_zero_zero π]
      rw [hsub, Finset.sum_singleton, QAnalogue.qStirlingSecond_zero_zero]
      have hempty : (Finset.Icc 1 0).attach = ∅ := by simp
      simp [capROS_def, ros_def, hempty]
    | succ k => have := isEmpty_zero_succ k; simp
  | succ n ih =>
    cases k with
    | zero => have := isEmpty_succ_zero n; simp
    | succ k =>
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset
        (OrderedSetPartition (n + 1) (k + 1))) IsSingletonTop,
        sum_singletonTop_pow_capROS, sum_not_singletonTop_pow_capROS,
        ih k, ih (k + 1), QAnalogue.qFactorial_succ q k,
        QAnalogue.qStirlingSecond_succ_succ q n k]
      ring

/-- Steingrímsson's Euler--Mahonian generating function for $\mathrm{RCB}$ over any commutative
semiring `A`: $\sum_{\pi \in O\Pi_{n,k}} q^{\mathrm{RCB}\,\pi} = [k]_q!\, S_q(n, k)$. -/
theorem sum_pow_capRCB {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ π : OrderedSetPartition n k, q ^ (capRCB π) =
      QAnalogue.qFactorial q k * QAnalogue.qStirlingSecond q n k := by
  rw [← (complementEquiv n k).sum_comp]
  simp_rw [complementEquiv_apply, capRCB_complement]
  exact sum_pow_capROS q n k

/-- Steingrímsson's Euler--Mahonian generating function for $\mathrm{LOS}$ over any commutative
semiring `A`: $\sum_{\pi \in O\Pi_{n,k}} q^{\mathrm{LOS}\,\pi} = [k]_q!\, S_q(n, k)$. -/
theorem sum_pow_capLOS {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ π : OrderedSetPartition n k, q ^ (capLOS π) =
      QAnalogue.qFactorial q k * QAnalogue.qStirlingSecond q n k := by
  rw [← (reverseBlocksEquiv n k).sum_comp]
  simp_rw [reverseBlocksEquiv_apply, capLOS_reverseBlocks]
  exact sum_pow_capROS q n k

/-- Steingrímsson's Euler--Mahonian generating function for $\mathrm{LCB}$ over any commutative
semiring `A`: $\sum_{\pi \in O\Pi_{n,k}} q^{\mathrm{LCB}\,\pi} = [k]_q!\, S_q(n, k)$. -/
theorem sum_pow_capLCB {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ π : OrderedSetPartition n k, q ^ (capLCB π) =
      QAnalogue.qFactorial q k * QAnalogue.qStirlingSecond q n k := by
  rw [← (reverseBlocksEquiv n k).sum_comp]
  simp_rw [reverseBlocksEquiv_apply, capLCB_reverseBlocks]
  exact sum_pow_capRCB q n k

/-- Specialization of `sum_pow_capROS` at $q = 1 \in \mathbb{N}$: `#(OΠ_{n,k}) = k! S(n, k)`. -/
theorem card_eq (n k : ℕ) :
    Fintype.card (OrderedSetPartition n k) = k.factorial * Nat.stirlingSecond n k := by
  simpa using sum_pow_capROS (1 : ℕ) n k


end OrderedSetPartition

end Papers.arxiv_2404_14439
