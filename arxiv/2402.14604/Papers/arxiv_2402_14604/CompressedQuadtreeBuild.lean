module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14604.CompressedQuadtree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressed Quadtree Construction and Multi-Orthant Roots (`arXiv:2402.14604`, Section 5)

This module implements the genuine `TimeM ℕ` compressed quadtree construction algorithm
`buildCompressedQuadtreeM` (via `Cslib.Algorithms.Lean.TimeM.mergeSort`, adjacent LCAs,
deduplication, and ordinary-node child expansion) with its $2^{O(D)} n \log n$ time bound,
together with multi-orthant bounding roots `orthantRoots` and `boundingLevel` for arbitrary
finite subsets of $\mathbb{B}^D$.
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-- Helper loop counting how many children in `chs` contain a descendant in `skelArr`. -/
def countNonemptyChildrenM {D : ℕ} (skelArr : Array (ZOrderKey D)) :
    List (DiscPoint D) → TimeM ℕ ℕ
  | [] => pure 0
  | ch :: chs => do
    let ox ← succInSortedM skelArr ⟨ch⟩
    let c ← countNonemptyChildrenM skelArr chs
    match ox with
    | some y => if DiscPoint.IsAncestorOrEq ch y then pure (c + 1) else pure c
    | none => pure c

theorem countNonemptyChildrenM_time {D : ℕ} (skelArr : Array (ZOrderKey D))
    (chs : List (DiscPoint D)) :
    (countNonemptyChildrenM skelArr chs).time ≤ chs.length * Nat.clog 2 (skelArr.size + 1) := by
  induction chs with
  | nil => simp [countNonemptyChildrenM]
  | cons ch chs ih =>
    simp only [countNonemptyChildrenM, TimeM.time_bind, List.length_cons]
    have h1 := succInSortedM_time skelArr ⟨ch⟩
    cases (succInSortedM skelArr ⟨ch⟩).ret with
    | none =>
      simp only [TimeM.time_pure, Nat.add_zero]
      calc _ ≤ Nat.clog 2 (skelArr.size + 1) + chs.length * Nat.clog 2 (skelArr.size + 1) :=
            Nat.add_le_add h1 ih
        _ = (chs.length + 1) * Nat.clog 2 (skelArr.size + 1) := by ring
    | some y =>
      dsimp only
      split_ifs <;> simp only [TimeM.time_pure, Nat.add_zero] <;>
        (calc _ ≤ Nat.clog 2 (skelArr.size + 1) + chs.length * Nat.clog 2 (skelArr.size + 1) :=
              Nat.add_le_add h1 ih
          _ = (chs.length + 1) * Nat.clog 2 (skelArr.size + 1) := by ring)

theorem countNonemptyChildrenM_correct {D : ℕ} (skelArr : Array (ZOrderKey D))
    (S : Finset (DiscPoint D))
    (hs : List.Pairwise (· < ·) skelArr.toList)
    (hmem : ∀ x : ZOrderKey D, x ∈ skelArr.toList ↔ x.pt ∈ S)
    (chs : List (DiscPoint D)) :
    (countNonemptyChildrenM skelArr chs).ret =
      (chs.filter fun ch => decide (∃ y ∈ S, DiscPoint.IsAncestorOrEq ch y)).length := by
  induction chs with
  | nil => simp [countNonemptyChildrenM]
  | cons ch chs ih =>
    simp only [countNonemptyChildrenM, TimeM.ret_bind, List.filter_cons]
    have hcor := succInSortedM_correct skelArr hs ⟨ch⟩
    have hiff : (match (succInSortedM skelArr ⟨ch⟩).ret with
        | some y => DiscPoint.IsAncestorOrEq ch y
        | none => False) ↔ ∃ y ∈ S, DiscPoint.IsAncestorOrEq ch y := by
      cases hres : (succInSortedM skelArr ⟨ch⟩).ret with
      | none =>
        rw [hres] at hcor
        simp only [false_iff, not_exists, not_and]
        intro y hy hcy
        exact not_lt_of_ge (zOrder_le_of_isAncestorOrEq hcy) (hcor ⟨y⟩ ((hmem ⟨y⟩).mpr hy))
      | some y =>
        rw [hres] at hcor
        obtain ⟨hy_arr, hy_ge, hy_min⟩ := hcor
        constructor
        · intro hcy; exact ⟨y, (hmem ⟨y⟩).mp hy_arr, hcy⟩
        · rintro ⟨z, hz, hcz⟩
          have hyz := hy_min ⟨z⟩ ((hmem ⟨z⟩).mpr hz) (zOrder_le_of_isAncestorOrEq hcz)
          exact isAncestorOrEq_of_zOrder_between hcz hy_ge hyz
    cases hres : (succInSortedM skelArr ⟨ch⟩).ret with
    | none =>
      rw [hres] at hiff
      have hfalse : ¬ ∃ y ∈ S, DiscPoint.IsAncestorOrEq ch y := by simpa using hiff
      simp [TimeM.ret_pure, hfalse, ih]
    | some y =>
      rw [hres] at hiff
      dsimp only at hiff ⊢
      by_cases hcy : DiscPoint.IsAncestorOrEq ch y
      · have htrue : ∃ z ∈ S, DiscPoint.IsAncestorOrEq ch z := hiff.mp hcy
        simp [hcy, htrue, ih]
      · have hfalse : ¬ ∃ z ∈ S, DiscPoint.IsAncestorOrEq ch z := mt hiff.mpr hcy
        simp [hcy, hfalse, ih]

/-- Clean recursive version of `expandOrdinaryChildrenM` using `countNonemptyChildrenM`. -/
noncomputable def collectOrdinaryChildrenM {D : ℕ} (skelArr : Array (ZOrderKey D)) :
    List (ZOrderKey D) → TimeM ℕ (List (ZOrderKey D))
  | [] => pure []
  | x :: xs => do
    let chs := x.pt.childrenFinset.toList
    let cnt ← countNonemptyChildrenM skelArr chs
    let rest ← collectOrdinaryChildrenM skelArr xs
    if 2 ≤ cnt then pure ((chs.map ZOrderKey.mk) ++ rest)
    else pure rest

theorem collectOrdinaryChildrenM_time {D : ℕ} (skelArr : Array (ZOrderKey D))
    (l : List (ZOrderKey D)) :
    (collectOrdinaryChildrenM skelArr l).time ≤
      l.length * (2 ^ (D - 1) * Nat.clog 2 (skelArr.size + 1)) := by
  induction l with
  | nil => simp [collectOrdinaryChildrenM]
  | cons x xs ih =>
    simp only [collectOrdinaryChildrenM, TimeM.time_bind, List.length_cons]
    have h1 := countNonemptyChildrenM_time skelArr x.pt.childrenFinset.toList
    have hlen : x.pt.childrenFinset.toList.length = 2 ^ (D - 1) := by
      rw [Finset.length_toList, DiscPoint.card_childrenFinset]
    rw [hlen] at h1
    split_ifs <;> simp only [TimeM.time_pure, Nat.add_zero] <;>
      (calc _ ≤ 2 ^ (D - 1) * Nat.clog 2 (skelArr.size + 1) +
            xs.length * (2 ^ (D - 1) * Nat.clog 2 (skelArr.size + 1)) := Nat.add_le_add h1 ih
        _ = (xs.length + 1) * (2 ^ (D - 1) * Nat.clog 2 (skelArr.size + 1)) := by ring)

theorem collectOrdinaryChildrenM_length_le {D : ℕ} (skelArr : Array (ZOrderKey D))
    (l : List (ZOrderKey D)) :
    (collectOrdinaryChildrenM skelArr l).ret.length ≤ l.length * 2 ^ (D - 1) := by
  induction l with
  | nil => simp [collectOrdinaryChildrenM]
  | cons x xs ih =>
    simp only [collectOrdinaryChildrenM, TimeM.ret_bind, List.length_cons]
    have hlen : x.pt.childrenFinset.toList.length = 2 ^ (D - 1) := by
      rw [Finset.length_toList, DiscPoint.card_childrenFinset]
    split_ifs <;> simp only [TimeM.ret_pure, List.length_append, List.length_map, hlen]
    · calc 2 ^ (D - 1) + (collectOrdinaryChildrenM skelArr xs).ret.length
          ≤ 2 ^ (D - 1) + xs.length * 2 ^ (D - 1) := Nat.add_le_add_left ih _
        _ = (xs.length + 1) * 2 ^ (D - 1) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem mem_collectOrdinaryChildrenM_iff {D : ℕ} (skelArr : Array (ZOrderKey D))
    (S : Finset (DiscPoint D))
    (hs : List.Pairwise (· < ·) skelArr.toList)
    (hmem : ∀ x : ZOrderKey D, x ∈ skelArr.toList ↔ x.pt ∈ S)
    (l : List (ZOrderKey D)) (z : ZOrderKey D) :
    z ∈ (collectOrdinaryChildrenM skelArr l).ret ↔
      ∃ x ∈ l,
        2 ≤ (x.pt.childrenFinset.filter fun ch =>
          ∃ y ∈ S, DiscPoint.IsAncestorOrEq ch y).card ∧
        z.pt ∈ x.pt.childrenFinset := by
  induction l with
  | nil => simp [collectOrdinaryChildrenM]
  | cons x xs ih =>
    simp only [collectOrdinaryChildrenM, TimeM.ret_bind]
    have hcnt := countNonemptyChildrenM_correct skelArr S hs hmem x.pt.childrenFinset.toList
    have hcard_eq :
        (x.pt.childrenFinset.toList.filter fun ch =>
          decide (∃ y ∈ S, DiscPoint.IsAncestorOrEq ch y)).length =
        (x.pt.childrenFinset.filter fun ch =>
          ∃ y ∈ S, DiscPoint.IsAncestorOrEq ch y).card := by
      have hnd : (x.pt.childrenFinset.toList.filter fun ch =>
          decide (∃ y ∈ S, DiscPoint.IsAncestorOrEq ch y)).Nodup :=
        (Finset.nodup_toList _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext ch
      simp [Finset.mem_filter]
    rw [hcard_eq] at hcnt
    split_ifs with h2
    · rw [hcnt] at h2
      simp only [TimeM.ret_pure, List.mem_append, List.mem_map, Finset.mem_toList, ih,
        List.mem_cons]
      constructor
      · rintro (⟨c, hc, hcz⟩ | ⟨x', hx', h2', hz'⟩)
        · exact ⟨x, Or.inl rfl, h2, by rwa [← hcz]⟩
        · exact ⟨x', Or.inr hx', h2', hz'⟩
      · rintro ⟨x', rfl | hx', h2', hz'⟩
        · exact Or.inl ⟨z.pt, hz', rfl⟩
        · exact Or.inr ⟨x', hx', h2', hz'⟩
    · rw [hcnt] at h2
      simp only [TimeM.ret_pure, ih, List.mem_cons]
      constructor
      · rintro ⟨x', hx', h2', hz'⟩; exact ⟨x', Or.inr hx', h2', hz'⟩
      · rintro ⟨x', rfl | hx', h2', hz'⟩
        · exact absurd h2' h2
        · exact ⟨x', hx', h2', hz'⟩

/-- Pure computational pipeline for compressed quadtree construction in `TimeM ℕ`. -/
noncomputable def buildCompressedQuadtreeRawM {D : ℕ} (root : DiscPoint D)
    (pts : List (DiscPoint D)) :
    TimeM ℕ (List (ZOrderKey D) × List (ZOrderKey D) × List (ZOrderKey D)) := do
  let sortedPtsRaw ← TimeM.mergeSort (pts.map ZOrderKey.mk)
  let dedupPts ← dedupSortedM sortedPtsRaw
  let sortedWithRoot ← TimeM.mergeSort (⟨root⟩ :: dedupPts)
  let dedupBase ← dedupSortedM sortedWithRoot
  let lcas ← adjLCAsM dedupBase
  let sortedSkelRaw ← TimeM.mergeSort (dedupBase ++ lcas)
  let dedupSkel ← dedupSortedM sortedSkelRaw
  let skelArr := dedupSkel.toArray
  let extraCh ← collectOrdinaryChildrenM skelArr dedupSkel
  let sortedNodesRaw ← TimeM.mergeSort (dedupSkel ++ extraCh)
  let dedupNodes ← dedupSortedM sortedNodesRaw
  pure (dedupPts, dedupSkel, dedupNodes)

/-- **Genuine `TimeM ℕ` compressed quadtree construction** (`main.tex:857`):
given `root` and `pts ⊆ subtree(root)`, constructs `CompressedQuadtree D` using
`Cslib.Algorithms.Lean.TimeM.mergeSort`, adjacent LCAs, deduplication, and ordinary-node child
expansion. -/
noncomputable def buildCompressedQuadtreeM {D : ℕ} (root : DiscPoint D) (pts : List (DiscPoint D))
    (hpts : ∀ p ∈ pts, DiscPoint.IsAncestorOrEq root p) :
    TimeM ℕ (CompressedQuadtree D) := do
  let _ ← buildCompressedQuadtreeRawM root pts
  let sortedPtsRaw := (TimeM.mergeSort (pts.map ZOrderKey.mk)).ret
  let dedupPts := (dedupSortedM sortedPtsRaw).ret
  let sortedWithRoot := (TimeM.mergeSort (⟨root⟩ :: dedupPts)).ret
  let dedupBase := (dedupSortedM sortedWithRoot).ret
  let lcas := (adjLCAsM dedupBase).ret
  let sortedSkelRaw := (TimeM.mergeSort (dedupBase ++ lcas)).ret
  let dedupSkel := (dedupSortedM sortedSkelRaw).ret
  let skelArr := dedupSkel.toArray
  let extraCh := (collectOrdinaryChildrenM skelArr dedupSkel).ret
  let sortedNodesRaw := (TimeM.mergeSort (dedupSkel ++ extraCh)).ret
  let dedupNodes := (dedupSortedM sortedNodesRaw).ret
  let nodesArr := dedupNodes.toArray
  let ptsArr := dedupPts.toArray
  -- Proof fields are computationally erased (`Prop`), using the exact computed arrays above
  pure
    { root := root
      points := pts.toFinset
      points_sub := fun p hp => hpts p (List.mem_toFinset.mp hp)
      skeleton := (dedupSkel.map ZOrderKey.pt).toFinset
      nodes := (dedupNodes.map ZOrderKey.pt).toFinset
      root_mem_skeleton := by
        simp only [List.mem_toFinset, List.mem_map]
        refine ⟨⟨root⟩, ?_, rfl⟩
        rw [dedupSortedM_mem]
        have hperm := TimeM.mergeSort_perm (dedupBase ++ lcas)
        rw [hperm.mem_iff, List.mem_append]
        left
        rw [dedupSortedM_mem]
        have hperm2 := TimeM.mergeSort_perm (⟨root⟩ :: dedupPts)
        rw [hperm2.mem_iff]
        exact List.mem_cons_self ..
      points_subset_skeleton := by
        intro p hp
        simp only [List.mem_toFinset, List.mem_map] at hp ⊢
        refine ⟨⟨p⟩, ?_, rfl⟩
        rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append]
        left
        rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_cons]
        right
        rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_map]
        exact ⟨p, hp, rfl⟩
      skeleton_sub := by
        intro ν hν
        simp only [List.mem_toFinset, List.mem_map] at hν
        obtain ⟨x, hx, rfl⟩ := hν
        rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append] at hx
        have hbase : ∀ z ∈ dedupBase, DiscPoint.IsAncestorOrEq root z.pt := by
          intro z hz
          rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_cons] at hz
          rcases hz with rfl | hdp
          · exact DiscPoint.isAncestorOrEq_of_ancestor root 0
          · rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_map] at hdp
            obtain ⟨p, hp, rfl⟩ := hdp
            exact hpts p hp
        rcases hx with hb | hlca
        · exact hbase x hb
        · rw [mem_adjLCAsM_iff] at hlca
          obtain ⟨i, hi, heq⟩ := hlca
          have h1 := hbase dedupBase[i] (List.getElem_mem _)
          have h2 := hbase dedupBase[i + 1] (List.getElem_mem _)
          exact (cellLCA_spec heq).2.2 root h1 h2
      skeleton_lca_closed := by
        intro a ha b hb c hlca
        have hbase_sub : ∀ z ∈ dedupBase, DiscPoint.IsAncestorOrEq root z.pt := by
          intro z hz
          rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_cons] at hz
          rcases hz with rfl | hdp
          · exact DiscPoint.isAncestorOrEq_of_ancestor root 0
          · rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_map] at hdp
            obtain ⟨p, hp, rfl⟩ := hdp
            exact hpts p hp
        have hbase_sorted : List.Pairwise (· ≤ ·) dedupBase :=
          (dedupSortedM_strictly_sorted _ (TimeM.mergeSort_sorted _)).imp le_of_lt
        -- Every element of `dedupSkel` has a witness `w ∈ dedupBase` below it (in fact `= LCA`
        -- of 1 or 2 elements of `dedupBase`), so `c` is the LCA of two elements of `dedupBase`!
        have hmem_base_or_lca : ∀ u, u ∈ (dedupSkel.map ZOrderKey.pt).toFinset →
            ∃ u₁ u₂ : DiscPoint D, ⟨u₁⟩ ∈ dedupBase ∧ ⟨u₂⟩ ∈ dedupBase ∧
              cellLCA u₁ u₂ = some u := by
          intro u hu
          simp only [List.mem_toFinset, List.mem_map] at hu
          obtain ⟨x, hx, rfl⟩ := hu
          rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append] at hx
          rcases hx with hb' | hlca'
          · exact ⟨x.pt, x.pt, hb', hb', cellLCA_self x.pt⟩
          · rw [mem_adjLCAsM_iff] at hlca'
            obtain ⟨i, hi, heq⟩ := hlca'
            exact ⟨dedupBase[i].pt, dedupBase[i + 1].pt, List.getElem_mem _,
              List.getElem_mem _, heq⟩
        obtain ⟨a₁, a₂, ha₁, ha₂, hla⟩ := hmem_base_or_lca a ha
        obtain ⟨b₁, b₂, hb₁, hb₂, hlb⟩ := hmem_base_or_lca b hb
        -- Among the 4 base points `{a₁, a₂, b₁, b₂}`, at least one pair has LCA `c`!
        have hlca_in_skel : ∀ u v d, ⟨u⟩ ∈ dedupBase → ⟨v⟩ ∈ dedupBase →
            cellLCA u v = some d → d ∈ (dedupSkel.map ZOrderKey.pt).toFinset := by
          intro u v d hu hv huv
          rcases exists_adjacent_lca_of_sorted dedupBase hbase_sorted hbase_sub hu hv huv with
            rfl | rfl | ⟨i, hi, hadj⟩
          · simp only [List.mem_toFinset, List.mem_map]
            refine ⟨⟨d⟩, ?_, rfl⟩
            rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append]
            exact Or.inl hu
          · simp only [List.mem_toFinset, List.mem_map]
            refine ⟨⟨d⟩, ?_, rfl⟩
            rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append]
            exact Or.inl hv
          · simp only [List.mem_toFinset, List.mem_map]
            refine ⟨⟨d⟩, ?_, rfl⟩
            rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append]
            right
            rw [mem_adjLCAsM_iff]
            exact ⟨i, hi, hadj⟩
        by_cases hca : c = a
        · rwa [hca]
        · by_cases hcb : c = b
          · rwa [hcb]
          · -- `c` is a strict ancestor of both `a` and `b` in distinct children of `c`, hence also
            -- the exact LCA of `a₁` and `b₁`!
            have hspec_c := cellLCA_spec hlca
            have hca₁ : DiscPoint.IsAncestorOrEq c a₁ := hspec_c.1.trans (cellLCA_spec hla).1
            have hcb₁ : DiscPoint.IsAncestorOrEq c b₁ := hspec_c.2.1.trans (cellLCA_spec hlb).1
            obtain ⟨d, hd, hcd⟩ := cellLCA_of_common_ancestor hca₁ hcb₁
            have hdc : d = c := by
              have hle := (DiscPoint.isAncestorOrEq_iff.mp hcd).1
              rcases eq_or_lt_of_le hle with hlev | hlt
              · have h0 : (c.level - d.level).toNat = 0 := by omega
                have := (DiscPoint.isAncestorOrEq_iff.mp hcd).2
                rw [h0, DiscPoint.ancestor_zero] at this
                exact this
              · exfalso
                -- `a` and `b` lie in distinct children `c₁ ≠ c₂` of `c`, while `d < c` lies in
                -- one child `c₀` of `c` and is an ancestor of both `a₁` and `b₁`!
                have hspec_d := cellLCA_spec hd
                have hstrict_a : DiscPoint.IsAncestor c a :=
                  (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hspec_c.1).resolve_left hca
                have hstrict_b : DiscPoint.IsAncestor c b :=
                  (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hspec_c.2.1).resolve_left hcb
                have hlt_a := (DiscPoint.isAncestor_iff_level_lt.mp hstrict_a).1
                have hlt_b := (DiscPoint.isAncestor_iff_level_lt.mp hstrict_b).1
                set ch_a := a.ancestor (c.level - 1 - a.level).toNat
                set ch_b := b.ancestor (c.level - 1 - b.level).toNat
                set ch_d := d.ancestor (c.level - 1 - d.level).toNat
                have hcha_eq : ch_d = ch_a := by
                  have h1 := DiscPoint.isAncestorOrEq_iff.mp hspec_d.1
                  have h2 := DiscPoint.isAncestorOrEq_iff.mp ((cellLCA_spec hla).1)
                  have h3 : (d.level - a₁.level).toNat + (c.level - 1 - d.level).toNat =
                      (a.level - a₁.level).toNat + (c.level - 1 - a.level).toNat := by omega
                  calc ch_d = a₁.ancestor ((d.level - a₁.level).toNat +
                        (c.level - 1 - d.level).toNat) := by
                          simp only [ch_d]; rw [DiscPoint.ancestor_add, h1.2]
                    _ = a₁.ancestor ((a.level - a₁.level).toNat +
                        (c.level - 1 - a.level).toNat) := by rw [h3]
                    _ = ch_a := by simp only [ch_a]; rw [DiscPoint.ancestor_add, h2.2]
                have hchb_eq : ch_d = ch_b := by
                  have h1 := DiscPoint.isAncestorOrEq_iff.mp hspec_d.2.1
                  have h2 := DiscPoint.isAncestorOrEq_iff.mp ((cellLCA_spec hlb).1)
                  have h3 : (d.level - b₁.level).toNat + (c.level - 1 - d.level).toNat =
                      (b.level - b₁.level).toNat + (c.level - 1 - b.level).toNat := by omega
                  calc ch_d = b₁.ancestor ((d.level - b₁.level).toNat +
                        (c.level - 1 - d.level).toNat) := by
                          simp only [ch_d]; rw [DiscPoint.ancestor_add, h1.2]
                    _ = b₁.ancestor ((b.level - b₁.level).toNat +
                        (c.level - 1 - b.level).toNat) := by rw [h3]
                    _ = ch_b := by simp only [ch_b]; rw [DiscPoint.ancestor_add, h2.2]
                have hch_ab : ch_a = ch_b := hcha_eq.symm.trans hchb_eq
                have hch_a_anc : DiscPoint.IsAncestorOrEq ch_a a :=
                  DiscPoint.isAncestorOrEq_of_ancestor a _
                have hch_b_anc : DiscPoint.IsAncestorOrEq ch_a b := by
                  rw [hch_ab]; exact DiscPoint.isAncestorOrEq_of_ancestor b _
                have hc_le := (DiscPoint.isAncestorOrEq_iff.mp
                  (hspec_c.2.2 ch_a hch_a_anc hch_b_anc)).1
                have hch_lev : ch_a.level = c.level - 1 := by simp [ch_a]; omega
                omega
            rw [hdc] at hd
            exact hlca_in_skel a₁ b₁ c ha₁ hb₁ hd
      skeleton_nonempty_of_ne_root := by
        intro ν hν hne
        simp only [List.mem_toFinset, List.mem_map] at hν
        obtain ⟨x, hx, rfl⟩ := hν
        rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append] at hx
        have hbase_mem : ∀ z ∈ dedupBase, z.pt = root ∨ z.pt ∈ pts := by
          intro z hz
          rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_cons] at hz
          rcases hz with rfl | hdp
          · exact Or.inl rfl
          · right
            rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_map] at hdp
            obtain ⟨p, hp, rfl⟩ := hdp
            exact hp
        rcases hx with hb | hlca
        · rcases hbase_mem x hb with heq | hmem
          · exact absurd heq hne
          · exact ⟨x.pt, List.mem_toFinset.mpr hmem, DiscPoint.isAncestorOrEq_of_ancestor _ 0⟩
        · rw [mem_adjLCAsM_iff] at hlca
          obtain ⟨i, hi, heq⟩ := hlca
          have h1 := hbase_mem dedupBase[i] (List.getElem_mem _)
          have h2 := hbase_mem dedupBase[i + 1] (List.getElem_mem _)
          rcases h1 with h1r | h1p
          · exfalso
            have hroot_anc : DiscPoint.IsAncestorOrEq root dedupBase[i + 1].pt := by
              rcases h2 with h2r | h2p
              · rw [h2r]; exact DiscPoint.isAncestorOrEq_of_ancestor _ 0
              · exact hpts _ h2p
            rw [h1r, cellLCA_of_isAncestorOrEq hroot_anc] at heq
            exact hne (Option.some.inj heq).symm
          · exact ⟨dedupBase[i].pt, List.mem_toFinset.mpr h1p, (cellLCA_spec heq).1⟩
      skeleton_card_le := by
        have hpts_len : dedupPts.length = pts.toFinset.card := by
          have hnd : dedupPts.Nodup :=
            (dedupSortedM_strictly_sorted _ (TimeM.mergeSort_sorted _)).imp (fun h => ne_of_lt h)
          have hnd_pt : (dedupPts.map ZOrderKey.pt).Nodup :=
            hnd.map (fun a b h => ZOrderKey.ext h)
          have hfin : (dedupPts.map ZOrderKey.pt).toFinset = pts.toFinset := by
            ext p
            simp only [List.mem_toFinset, List.mem_map]
            constructor
            · rintro ⟨x, hx, rfl⟩
              rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_map] at hx
              obtain ⟨q, hq, hqe⟩ := hx
              rwa [← congrArg ZOrderKey.pt hqe]
            · intro hp
              refine ⟨⟨p⟩, ?_, rfl⟩
              rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_map]
              exact ⟨p, hp, rfl⟩
          rw [← hfin, List.toFinset_card_of_nodup hnd_pt, List.length_map]
        have hbase_len : dedupBase.length ≤ pts.toFinset.card + 1 := by
          calc dedupBase.length ≤ sortedWithRoot.length := dedupSortedM_length_le _
            _ = (⟨root⟩ :: dedupPts).length := TimeM.mergeSort_same_length _
            _ = dedupPts.length + 1 := rfl
            _ = pts.toFinset.card + 1 := by rw [hpts_len]
        have hlca_len : lcas.length ≤ dedupBase.length - 1 := adjLCAsM_length_le _
        have hsk_len : dedupSkel.length ≤ 2 * pts.toFinset.card + 1 := by
          calc dedupSkel.length ≤ sortedSkelRaw.length := dedupSortedM_length_le _
            _ = (dedupBase ++ lcas).length := TimeM.mergeSort_same_length _
            _ = dedupBase.length + lcas.length := List.length_append
            _ ≤ 2 * pts.toFinset.card + 1 := by omega
        calc (dedupSkel.map ZOrderKey.pt).toFinset.card
            ≤ (dedupSkel.map ZOrderKey.pt).length := List.toFinset_card_le _
          _ = dedupSkel.length := List.length_map _
          _ ≤ 2 * pts.toFinset.card + 1 := hsk_len
      nodes_eq := by
        ext p
        have hsk_strict : List.Pairwise (· < ·) skelArr.toList := by
          change List.Pairwise (· < ·) dedupSkel
          exact dedupSortedM_strictly_sorted _ (TimeM.mergeSort_sorted _)
        have hsk_mem : ∀ x : ZOrderKey D,
            x ∈ skelArr.toList ↔ x.pt ∈ (dedupSkel.map ZOrderKey.pt).toFinset := by
          intro x
          simp only [skelArr, List.mem_toFinset, List.mem_map]
          constructor
          · intro hx; exact ⟨x, hx, rfl⟩
          · rintro ⟨y, hy, hye⟩; rwa [show x = y from ZOrderKey.ext hye.symm]
        simp only [List.mem_toFinset, List.mem_map, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_filter]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append] at hx
          rcases hx with hsk | hex
          · exact Or.inl ⟨x, hsk, rfl⟩
          · right
            rw [mem_collectOrdinaryChildrenM_iff skelArr (dedupSkel.map ZOrderKey.pt).toFinset
              hsk_strict hsk_mem dedupSkel x] at hex
            obtain ⟨y, hy, h2, hch⟩ := hex
            exact ⟨y.pt, ⟨⟨y, hy, rfl⟩, h2⟩, hch⟩
        · rintro (⟨x, hx, rfl⟩ | ⟨μ, ⟨⟨y, hy, rfl⟩, h2⟩, hch⟩)
          · refine ⟨x, ?_, rfl⟩
            rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append]
            exact Or.inl hx
          · refine ⟨⟨p⟩, ?_, rfl⟩
            rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_append]
            right
            rw [mem_collectOrdinaryChildrenM_iff skelArr (dedupSkel.map ZOrderKey.pt).toFinset
              hsk_strict hsk_mem dedupSkel ⟨p⟩]
            exact ⟨y, hy, h2, hch⟩
      sortedNodes := nodesArr
      sortedNodes_strict := by
        change List.Pairwise (· < ·) dedupNodes
        exact dedupSortedM_strictly_sorted _ (TimeM.mergeSort_sorted _)
      sortedNodes_mem := by
        intro x
        simp only [nodesArr, List.mem_toFinset, List.mem_map]
        constructor
        · intro hx; exact ⟨x, hx, rfl⟩
        · rintro ⟨y, hy, hye⟩; rwa [show x = y from ZOrderKey.ext hye.symm]
      sortedPoints := ptsArr
      sortedPoints_strict := by
        change List.Pairwise (· < ·) dedupPts
        exact dedupSortedM_strictly_sorted _ (TimeM.mergeSort_sorted _)
      sortedPoints_mem := by
        intro x
        simp only [ptsArr, List.mem_toFinset]
        rw [dedupSortedM_mem, (TimeM.mergeSort_perm _).mem_iff, List.mem_map]
        constructor
        · rintro ⟨q, hq, hqe⟩; rwa [← congrArg ZOrderKey.pt hqe]
        · intro hp; exact ⟨x.pt, hp, rfl⟩ }

theorem buildCompressedQuadtreeM_root {D : ℕ} (root : DiscPoint D) (pts : List (DiscPoint D))
    (hpts : ∀ p ∈ pts, DiscPoint.IsAncestorOrEq root p) :
    (buildCompressedQuadtreeM root pts hpts).ret.root = root := by
  simp [buildCompressedQuadtreeM]

theorem buildCompressedQuadtreeM_points {D : ℕ} (root : DiscPoint D) (pts : List (DiscPoint D))
    (hpts : ∀ p ∈ pts, DiscPoint.IsAncestorOrEq root p) :
    (buildCompressedQuadtreeM root pts hpts).ret.points = pts.toFinset := by
  simp [buildCompressedQuadtreeM]

private theorem clog2_mul_le (a b : ℕ) :
    Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · rw [Nat.clog_le_iff_le_pow one_lt_two, pow_add]
      exact Nat.mul_le_mul (Nat.le_pow_clog one_lt_two a) (Nat.le_pow_clog one_lt_two b)

/-- **`2^{O(D)} n log n` construction time bound** for `buildCompressedQuadtreeM`. -/
theorem buildCompressedQuadtreeM_time {D : ℕ} (root : DiscPoint D) (pts : List (DiscPoint D))
    (hpts : ∀ p ∈ pts, DiscPoint.IsAncestorOrEq root p) :
    let n := pts.length
    (buildCompressedQuadtreeM root pts hpts).time ≤
      12 * (2 ^ (D - 1) + 1) * (n + 1) * (D + Nat.clog 2 (n + 2) + 4) := by
  set n := pts.length
  unfold buildCompressedQuadtreeM buildCompressedQuadtreeRawM
  simp only [TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
  set sortedPtsRaw := (TimeM.mergeSort (pts.map ZOrderKey.mk)).ret
  set dedupPts := (dedupSortedM sortedPtsRaw).ret
  set sortedWithRoot := (TimeM.mergeSort (⟨root⟩ :: dedupPts)).ret
  set dedupBase := (dedupSortedM sortedWithRoot).ret
  set lcas := (adjLCAsM dedupBase).ret
  set sortedSkelRaw := (TimeM.mergeSort (dedupBase ++ lcas)).ret
  set dedupSkel := (dedupSortedM sortedSkelRaw).ret
  set skelArr := dedupSkel.toArray
  set extraCh := (collectOrdinaryChildrenM skelArr dedupSkel).ret
  set sortedNodesRaw := (TimeM.mergeSort (dedupSkel ++ extraCh)).ret
  -- Length bounds along the pipeline
  have hl1 : sortedPtsRaw.length = n := by
    simp [sortedPtsRaw, n]
  have hl2 : dedupPts.length ≤ n := (dedupSortedM_length_le _).trans hl1.le
  have hl3 : sortedWithRoot.length ≤ n + 1 := by
    rw [show sortedWithRoot.length = dedupPts.length + 1 from TimeM.mergeSort_same_length _]
    omega
  have hl4 : dedupBase.length ≤ n + 1 := (dedupSortedM_length_le _).trans hl3
  have hl5 : lcas.length ≤ n := (adjLCAsM_length_le _).trans (by omega)
  have hl6 : (dedupBase ++ lcas).length ≤ 2 * (n + 1) := by
    rw [List.length_append]; omega
  have hl7 : dedupSkel.length ≤ 2 * (n + 1) :=
    (dedupSortedM_length_le _).trans (by rw [TimeM.mergeSort_same_length]; exact hl6)
  have hl8 : extraCh.length ≤ 2 * (n + 1) * 2 ^ (D - 1) :=
    (collectOrdinaryChildrenM_length_le _ _).trans (Nat.mul_le_mul_right _ hl7)
  have hl9 : (dedupSkel ++ extraCh).length ≤ 2 * (2 ^ (D - 1) + 1) * (n + 1) := by
    rw [List.length_append]
    calc dedupSkel.length + extraCh.length
        ≤ 2 * (n + 1) + 2 * (n + 1) * 2 ^ (D - 1) := Nat.add_le_add hl7 hl8
      _ = 2 * (2 ^ (D - 1) + 1) * (n + 1) := by ring
  -- Log bounds
  set L := D + Nat.clog 2 (n + 2) + 4
  have hlog_n : Nat.clog 2 n ≤ L := by
    have := Nat.clog_monotone 2 (show n ≤ n + 2 by omega); omega
  have hlog_n1 : Nat.clog 2 (n + 1) ≤ L := by
    have := Nat.clog_monotone 2 (show n + 1 ≤ n + 2 by omega); omega
  have hlog_2n : Nat.clog 2 (2 * (n + 1)) ≤ L := by
    have h1 := clog2_mul_le 2 (n + 1)
    have h2 : Nat.clog 2 2 = 1 := by decide
    have h3 := Nat.clog_monotone 2 (show n + 1 ≤ n + 2 by omega)
    omega
  have hlog_sk1 : Nat.clog 2 (skelArr.size + 1) ≤ L := by
    have hsz : skelArr.size + 1 ≤ 4 * (n + 2) := by
      have : skelArr.size = dedupSkel.length := List.size_toArray
      omega
    have h1 := Nat.clog_monotone 2 hsz
    have h2 := clog2_mul_le 4 (n + 2)
    have h3 : Nat.clog 2 4 = 2 := by decide
    omega
  have hlog_nodes : Nat.clog 2 (2 * (2 ^ (D - 1) + 1) * (n + 1)) ≤ L := by
    have hpow : 2 ^ (D - 1) + 1 ≤ 2 ^ (D + 1) := by
      have h1 : 2 ^ (D - 1) ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) (Nat.sub_le D 1)
      have h2 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
      have h3 : 2 ^ (D + 1) = 2 ^ D + 2 ^ D := by ring
      omega
    have hle : 2 * (2 ^ (D - 1) + 1) * (n + 1) ≤ (2 ^ (D + 2)) * (n + 2) := by
      calc 2 * (2 ^ (D - 1) + 1) * (n + 1)
          ≤ 2 * (2 ^ (D + 1)) * (n + 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpow) (by omega)
        _ = 2 ^ (D + 2) * (n + 2) := by ring
    have h1 := Nat.clog_monotone 2 hle
    have h2 := clog2_mul_le (2 ^ (D + 2)) (n + 2)
    have h3 : Nat.clog 2 (2 ^ (D + 2)) = D + 2 := Nat.clog_pow 2 (D + 2) one_lt_two
    omega
  -- Time bounds for each step
  have ht1 : (TimeM.mergeSort (pts.map ZOrderKey.mk)).time ≤ (n + 1) * L := by
    have := TimeM.mergeSort_time (pts.map ZOrderKey.mk)
    simp only [List.length_map] at this
    exact this.trans (Nat.mul_le_mul (by omega) hlog_n)
  have ht2 : (dedupSortedM sortedPtsRaw).time ≤ n + 1 :=
    (dedupSortedM_time _).trans (by omega)
  have ht3 : (TimeM.mergeSort (⟨root⟩ :: dedupPts)).time ≤ (n + 1) * L := by
    have := TimeM.mergeSort_time (⟨root⟩ :: dedupPts)
    have hlen : (⟨root⟩ :: dedupPts).length ≤ n + 1 := by simp; omega
    exact this.trans (Nat.mul_le_mul hlen ((Nat.clog_monotone 2 hlen).trans hlog_n1))
  have ht4 : (dedupSortedM sortedWithRoot).time ≤ n + 1 :=
    (dedupSortedM_time _).trans hl3
  have ht5 : (adjLCAsM dedupBase).time ≤ n + 1 :=
    (adjLCAsM_time _).trans hl4
  have ht6 : (TimeM.mergeSort (dedupBase ++ lcas)).time ≤ 2 * (n + 1) * L := by
    have := TimeM.mergeSort_time (dedupBase ++ lcas)
    exact this.trans (Nat.mul_le_mul hl6 ((Nat.clog_monotone 2 hl6).trans hlog_2n))
  have ht7 : (dedupSortedM sortedSkelRaw).time ≤ 2 * (n + 1) :=
    (dedupSortedM_time _).trans (by rw [TimeM.mergeSort_same_length]; exact hl6)
  have ht8 : (collectOrdinaryChildrenM skelArr dedupSkel).time ≤
      2 * (2 ^ (D - 1) + 1) * (n + 1) * L := by
    have h1 := collectOrdinaryChildrenM_time skelArr dedupSkel
    have h2 : dedupSkel.length * (2 ^ (D - 1) * Nat.clog 2 (skelArr.size + 1)) ≤
        (2 * (n + 1)) * (2 ^ (D - 1) * L) :=
      Nat.mul_le_mul hl7 (Nat.mul_le_mul_left _ hlog_sk1)
    have h3 : (2 * (n + 1)) * (2 ^ (D - 1) * L) ≤ 2 * (2 ^ (D - 1) + 1) * (n + 1) * L := by
      have : 2 * (n + 1) * (2 ^ (D - 1) * L) = 2 * 2 ^ (D - 1) * (n + 1) * L := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    exact h1.trans (h2.trans h3)
  have ht9 : (TimeM.mergeSort (dedupSkel ++ extraCh)).time ≤
      2 * (2 ^ (D - 1) + 1) * (n + 1) * L := by
    have := TimeM.mergeSort_time (dedupSkel ++ extraCh)
    exact this.trans (Nat.mul_le_mul hl9 ((Nat.clog_monotone 2 hl9).trans hlog_nodes))
  have ht10 : (dedupSortedM sortedNodesRaw).time ≤ 2 * (2 ^ (D - 1) + 1) * (n + 1) :=
    (dedupSortedM_time _).trans (by rw [TimeM.mergeSort_same_length]; exact hl9)
  set B := (2 ^ (D - 1) + 1) * (n + 1) * L
  have h1le : 1 ≤ 2 ^ (D - 1) + 1 := Nat.succ_pos _
  have hL4 : 4 ≤ L := by omega
  have hle_B : (n + 1) * L ≤ B := by
    calc (n + 1) * L = 1 * (n + 1) * L := by ring
      _ ≤ (2 ^ (D - 1) + 1) * (n + 1) * L :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1le)
  have h4n1 : 4 * (n + 1) ≤ B := by
    calc 4 * (n + 1) = (n + 1) * 4 := by ring
      _ ≤ (n + 1) * L := Nat.mul_le_mul_left _ hL4
      _ ≤ B := hle_B
  have h4nodes : 2 * (2 ^ (D - 1) + 1) * (n + 1) ≤ B := by
    calc 2 * (2 ^ (D - 1) + 1) * (n + 1)
        = (2 ^ (D - 1) + 1) * (n + 1) * 2 := by ring
      _ ≤ (2 ^ (D - 1) + 1) * (n + 1) * L := Nat.mul_le_mul_left _ (by omega)
  have ht6' : (TimeM.mergeSort (dedupBase ++ lcas)).time ≤ 2 * B := by
    have : 2 * (n + 1) * L = 2 * ((n + 1) * L) := by ring
    omega
  have ht8' : (collectOrdinaryChildrenM skelArr dedupSkel).time ≤ 2 * B := by
    have : 2 * (2 ^ (D - 1) + 1) * (n + 1) * L = 2 * B := by ring
    omega
  have ht9' : (TimeM.mergeSort (dedupSkel ++ extraCh)).time ≤ 2 * B := by
    have : 2 * (2 ^ (D - 1) + 1) * (n + 1) * L = 2 * B := by ring
    omega
  have hgoal : 12 * (2 ^ (D - 1) + 1) * (n + 1) * L = 12 * B := by ring
  rw [hgoal]
  omega

/-! ### Multi-orthant bounding roots for arbitrary finite `P : Finset (DiscPoint D)` -/

/-- The `2^{D-1}` orthant root cells `{-1, 0}^{D-1} × {M}` at level `M`. -/
def orthantRoots (D : ℕ) (M : ℤ) : Finset (DiscPoint D) :=
  Finset.univ.image fun σ : Fin (D - 1) → Bool =>
    { coord := fun r => if σ r then 0 else -1, level := M }

theorem card_orthantRoots (D : ℕ) (M : ℤ) : (orthantRoots D M).card = 2 ^ (D - 1) := by
  unfold orthantRoots
  rw [Finset.card_image_of_injective]
  · simp
  · intro σ₁ σ₂ h
    funext r
    have hr := congrArg (fun p => p.coord r) h
    dsimp only at hr
    cases h1 : σ₁ r <;> cases h2 : σ₂ r <;> simp_all

/-- Every orthant root in `orthantRoots D M` lies at level `M`. -/
theorem orthantRoots_level {D : ℕ} {M : ℤ} {r : DiscPoint D} (hr : r ∈ orthantRoots D M) :
    r.level = M := by
  rw [orthantRoots, Finset.mem_image] at hr
  obtain ⟨_, -, rfl⟩ := hr
  rfl

theorem mem_orthantRoots_iff {D : ℕ} {M : ℤ} {r : DiscPoint D} :
    r ∈ orthantRoots D M ↔
      r.level = M ∧ ∀ i : Fin (D - 1), r.coord i = 0 ∨ r.coord i = -1 := by
  rw [orthantRoots, Finset.mem_image]
  constructor
  · rintro ⟨σ, -, rfl⟩
    refine ⟨rfl, fun i => ?_⟩
    cases σ i <;> simp
  · rintro ⟨hlev, hcoord⟩
    refine ⟨fun i => decide (r.coord i = 0), Finset.mem_univ _, ?_⟩
    ext i
    · dsimp only
      rcases hcoord i with h0 | hm1
      · simp [h0]
      · simp [hm1]
    · exact hlev.symm

/-- Any two orthant roots at the same level `M` have horizontal distance `≤ 1` (equal or
horizontal neighbors). -/
theorem orthantRoots_horizDist_le_one {D : ℕ} {M : ℤ} {r₁ r₂ : DiscPoint D}
    (h1 : r₁ ∈ orthantRoots D M) (h2 : r₂ ∈ orthantRoots D M) :
    DiscPoint.horizDist r₁ r₂ ≤ 1 := by
  rw [orthantRoots, Finset.mem_image] at h1 h2
  obtain ⟨σ₁, -, rfl⟩ := h1
  obtain ⟨σ₂, -, rfl⟩ := h2
  rw [DiscPoint.horizDist_le_iff]
  intro r
  dsimp only
  cases σ₁ r <;> cases σ₂ r <;> simp

/-- Explicit bounding level `M` for a finite set `P : Finset (DiscPoint D)` such that every
`p ∈ P` has `p.level ≤ M` and lies strictly inside one of the `2^{D-1}` cells of
`orthantRoots D M`. -/
def boundingLevel {D : ℕ} (P : Finset (DiscPoint D)) : ℤ :=
  let maxL : ℤ := if h : P.Nonempty then (P.image DiscPoint.level).max' (h.image _) else 0
  let maxC : ℕ :=
    P.sup fun p => Finset.univ.sup fun r : Fin (D - 1) => (p.coord r).natAbs
  maxL + (maxC : ℤ) + 2

theorem level_le_boundingLevel {D : ℕ} {P : Finset (DiscPoint D)} {p : DiscPoint D}
    (hp : p ∈ P) : p.level ≤ boundingLevel P := by
  unfold boundingLevel
  dsimp only
  have hne : P.Nonempty := ⟨p, hp⟩
  simp only [hne, ↓reduceDIte]
  have hle := Finset.le_max' (P.image DiscPoint.level) p.level (Finset.mem_image_of_mem _ hp)
  omega

/-- Every `p ∈ P` lies in `subtree(r)` for a unique orthant root
`r ∈ orthantRoots D (boundingLevel P)`. -/
theorem ancestor_boundingLevel_mem_orthantRoots {D : ℕ} {P : Finset (DiscPoint D)}
    {p : DiscPoint D} (hp : p ∈ P) :
    p.ancestor (boundingLevel P - p.level).toNat ∈ orthantRoots D (boundingLevel P) := by
  have hlev := level_le_boundingLevel hp
  rw [orthantRoots, Finset.mem_image]
  refine ⟨fun r => decide (0 ≤ p.coord r), Finset.mem_univ _, ?_⟩
  ext r
  · rw [DiscPoint.ancestor_coord]
    set k := (boundingLevel P - p.level).toNat
    have hmaxC : (p.coord r).natAbs < 2 ^ k := by
      have hne : P.Nonempty := ⟨p, hp⟩
      have h1 : (p.coord r).natAbs ≤
          Finset.univ.sup (fun s : Fin (D - 1) => (p.coord s).natAbs) :=
        Finset.le_sup (f := fun s : Fin (D - 1) => (p.coord s).natAbs) (Finset.mem_univ r)
      have h2 : Finset.univ.sup (fun s : Fin (D - 1) => (p.coord s).natAbs) ≤
          P.sup (fun q => Finset.univ.sup fun s : Fin (D - 1) => (q.coord s).natAbs) :=
        Finset.le_sup (f := fun q => Finset.univ.sup fun s : Fin (D - 1) => (q.coord s).natAbs) hp
      have hmaxL : p.level ≤ (P.image DiscPoint.level).max' (hne.image _) :=
        Finset.le_max' _ p.level (Finset.mem_image_of_mem _ hp)
      have hk_ge : (p.coord r).natAbs + 1 ≤ k := by
        simp only [k, boundingLevel, hne, ↓reduceDIte]
        omega
      exact lt_of_le_of_lt (by omega : (p.coord r).natAbs ≤ k) Nat.lt_two_pow_self
    have hpow : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
    have ha' : ((p.coord r).natAbs : ℤ) < (2 ^ k : ℤ) := by exact_mod_cast hmaxC
    by_cases hnn : 0 ≤ p.coord r
    · simp only [decide_eq_true_eq, hnn, ↓reduceIte]
      exact (Int.ediv_eq_zero_of_lt hnn (by omega)).symm
    · simp only [decide_eq_true_eq, hnn, ↓reduceIte]
      have hle : -1 ≤ p.coord r / (2 ^ k : ℤ) := (Int.le_ediv_iff_mul_le hpow).mpr (by omega)
      have hlt : p.coord r / (2 ^ k : ℤ) < 0 := (Int.ediv_lt_iff_lt_mul hpow).mpr (by omega)
      omega
  · simp; omega

/-- For any two points `p, q ∈ P`, their bridge level is at most `boundingLevel P`. -/
theorem bridgeLevel_le_boundingLevel {D : ℕ} {P : Finset (DiscPoint D)}
    {p q : DiscPoint D} (hp : p ∈ P) (hq : q ∈ P) :
    bridgeLevel p q ≤ boundingLevel P :=
  bridgeLevel_le_of_horizDist_le_one (level_le_boundingLevel hp) (level_le_boundingLevel hq)
    (orthantRoots_horizDist_le_one (ancestor_boundingLevel_mem_orthantRoots hp)
      (ancestor_boundingLevel_mem_orthantRoots hq))

end Papers.arxiv_2402_14604

