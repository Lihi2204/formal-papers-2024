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

public import Papers.arxiv_2402_14604.ApproximateVoronoiCore
public import Papers.arxiv_2402_14604.DiscreteSpanner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AVD Preprocessing Subroutines (`arXiv:2402.14604`, Section 8)

This module implements the `TimeM ℕ` preprocessing primitives and correctness proofs for the
Section 8 approximate Voronoi diagram (`main.tex:1143-1206`):
- `binarySearchIndexM`: `O(log |arr|)` index lookup in strictly Z-order sorted arrays;
- `buildAVDForestM_level_spec` and `buildAVDForestM_level_time`: generic multi-root compressed
  quadtree forest builder instantiated for both `orthantRoots D M` and `refRoots D M`;
- `collectRefPtsM`: gathers all nodes of the base forest `𝒯` and all their horizontal neighbors
  (`≤ 3^{D-1} · ∑ |T.nodes|` points);
- `computeHighestTreeM`: single Z-order recursive-descent bottom-up pass computing
  `(h(ν), hStrict(ν))` aligned with `T.sortedNodes`;
- `pickMinD2M`: exact `d_2` minimum selection primitive (`TimeM ℕ`).
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-! ### Exact `O(log m)` binary search returning an array index -/

/-- Auxiliary binary search over `[lo, hi)` returning `some idx` with `arr[idx] = key`. -/
def binarySearchIndexAuxM {D : ℕ} (arr : Array (ZOrderKey D)) (key : ZOrderKey D)
    (lo hi : ℕ) : TimeM ℕ (Option (Fin arr.size)) :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    if hmid : mid < arr.size then do
      TimeM.tick 1
      if arr[mid] = key then
        pure (some ⟨mid, hmid⟩)
      else if arr[mid] < key then
        binarySearchIndexAuxM arr key (mid + 1) hi
      else
        binarySearchIndexAuxM arr key lo mid
    else pure none
  else pure none
termination_by hi - lo

/-- Binary search in a strictly Z-order sorted array returning `some idx` with `arr[idx] = key`,
in `≤ Nat.clog 2 (arr.size + 1)` ticks. -/
def binarySearchIndexM {D : ℕ} (arr : Array (ZOrderKey D)) (key : ZOrderKey D) :
    TimeM ℕ (Option (Fin arr.size)) :=
  binarySearchIndexAuxM arr key 0 arr.size

private theorem clog2_half_lt_succ {m : ℕ} (hm : 0 < m) :
    Nat.clog 2 (m / 2 + 1) + 1 ≤ Nat.clog 2 (m + 1) := by
  have h1 : 2 * (m / 2 + 1) ≤ m + 2 := by omega
  have hlt : m / 2 + 1 ≤ m := by omega
  have hpos : 0 < Nat.clog 2 (m + 1) := Nat.clog_pos one_lt_two (by omega)
  have h2 : Nat.clog 2 (m / 2 + 1) ≤ Nat.clog 2 (m + 1) - 1 := by
    rw [Nat.clog_le_iff_le_pow one_lt_two]
    have hpow := Nat.le_pow_clog one_lt_two (m + 1)
    have hsplit : 2 ^ Nat.clog 2 (m + 1) = 2 * 2 ^ (Nat.clog 2 (m + 1) - 1) := by
      cases hc : Nat.clog 2 (m + 1) with
      | zero => omega
      | succ k => simp [pow_succ']
    omega
  omega

private theorem binarySearchIndexAuxM_time {D : ℕ} (arr : Array (ZOrderKey D))
    (key : ZOrderKey D) (lo hi : ℕ) :
    (binarySearchIndexAuxM arr key lo hi).time ≤ Nat.clog 2 (hi - lo + 1) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    rw [binarySearchIndexAuxM]
    split_ifs with hlt
    · dsimp only
      split_ifs with hmid heq hlt_k
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        have : 1 ≤ Nat.clog 2 (d + 1) := Nat.clog_pos one_lt_two (by omega)
        omega
      · simp only [TimeM.time_bind, TimeM.time_tick]
        set mid := lo + (hi - lo) / 2
        have hsub : hi - (mid + 1) < d := by omega
        have hih := ih (hi - (mid + 1)) hsub (mid + 1) hi rfl
        have hle : hi - (mid + 1) + 1 ≤ d / 2 + 1 := by omega
        have hc1 := Nat.clog_monotone 2 hle
        have hc2 := clog2_half_lt_succ (show 0 < d by omega)
        omega
      · simp only [TimeM.time_bind, TimeM.time_tick]
        set mid := lo + (hi - lo) / 2
        have hsub : mid - lo < d := by omega
        have hih := ih (mid - lo) hsub lo mid rfl
        have hle : mid - lo + 1 ≤ d / 2 + 1 := by omega
        have hc1 := Nat.clog_monotone 2 hle
        have hc2 := clog2_half_lt_succ (show 0 < d by omega)
        omega
      · simp
    · simp

theorem binarySearchIndexM_time {D : ℕ} (arr : Array (ZOrderKey D)) (key : ZOrderKey D) :
    (binarySearchIndexM arr key).time ≤ Nat.clog 2 (arr.size + 1) := by
  simpa [binarySearchIndexM] using binarySearchIndexAuxM_time arr key 0 arr.size

private theorem binarySearchIndexAuxM_spec {D : ℕ} (arr : Array (ZOrderKey D))
    (hsort : List.Pairwise (· < ·) arr.toList) (key : ZOrderKey D) (lo hi : ℕ)
    (hhi : hi ≤ arr.size) :
    match (binarySearchIndexAuxM arr key lo hi).ret with
    | some idx => arr[idx] = key
    | none => ∀ i (hi' : i < arr.size), lo ≤ i → i < hi → arr[i] ≠ key := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    rw [binarySearchIndexAuxM]
    have hpw := List.pairwise_iff_getElem.mp hsort
    split_ifs with hlt
    · dsimp only
      split_ifs with hmid heq hlt_k
      · simp [heq]
      · simp only [TimeM.ret_bind]
        set mid := lo + (hi - lo) / 2
        have hih := ih (hi - (mid + 1)) (by omega) (mid + 1) hi hhi rfl
        cases hres : (binarySearchIndexAuxM arr key (mid + 1) hi).ret with
        | some idx => rw [hres] at hih; exact hih
        | none =>
          rw [hres] at hih
          intro i hi' hlo_i hi_lt
          rcases lt_trichotomy i mid with him | rfl | hmi
          · have h1 : arr[i] < arr[mid] := hpw i mid hi' hmid him
            exact ne_of_lt (h1.trans hlt_k)
          · exact heq
          · exact hih i hi' (by omega) hi_lt
      · simp only [TimeM.ret_bind]
        set mid := lo + (hi - lo) / 2
        have hih := ih (mid - lo) (by omega) lo mid (by omega) rfl
        cases hres : (binarySearchIndexAuxM arr key lo mid).ret with
        | some idx => rw [hres] at hih; exact hih
        | none =>
          rw [hres] at hih
          intro i hi' hlo_i hi_lt
          rcases lt_trichotomy i mid with him | rfl | hmi
          · exact hih i hi' hlo_i him
          · exact heq
          · have h1 : arr[mid] < arr[i] := hpw mid i hmid hi' hmi
            have h2 : key < arr[mid] := lt_of_le_of_ne (not_lt.mp hlt_k) (Ne.symm heq)
            exact ne_of_gt (h2.trans h1)
      · exfalso; omega
    · simp only [TimeM.ret_pure]
      intro i _ hlo_i hi_lt; omega

theorem binarySearchIndexM_spec {D : ℕ} (arr : Array (ZOrderKey D))
    (hsort : List.Pairwise (· < ·) arr.toList) (key : ZOrderKey D) :
    match (binarySearchIndexM arr key).ret with
    | some idx => arr[idx] = key
    | none => key ∉ arr.toList := by
  have h := binarySearchIndexAuxM_spec arr hsort key 0 arr.size le_rfl
  unfold binarySearchIndexM
  cases hres : (binarySearchIndexAuxM arr key 0 arr.size).ret with
  | some idx => rw [hres] at h; exact h
  | none =>
    rw [hres] at h
    intro hmem
    rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hmem
    obtain ⟨i, hi, hEq⟩ := hmem
    exact h i hi (Nat.zero_le i) hi hEq

theorem binarySearchIndexM_some_of_mem {D : ℕ} (arr : Array (ZOrderKey D))
    (hsort : List.Pairwise (· < ·) arr.toList) {key : ZOrderKey D}
    (hmem : key ∈ arr.toList) :
    ∃ idx : Fin arr.size, (binarySearchIndexM arr key).ret = some idx ∧ arr[idx] = key := by
  have h := binarySearchIndexM_spec arr hsort key
  cases hres : (binarySearchIndexM arr key).ret with
  | none => rw [hres] at h; exact absurd hmem h
  | some idx => rw [hres] at h; exact ⟨idx, rfl, h⟩

/-! ### Generic multi-root forest builder (`buildAVDForestM`) -/

/-- Builds a list of non-empty compressed quadtrees rooted at the given list of roots `rs`,
storing the subset of `pts` in each root's subtree. -/
noncomputable def buildAVDForestM {D : ℕ} (pts : List (DiscPoint D)) :
    List (DiscPoint D) → TimeM ℕ (List (CompressedQuadtree D))
  | [] => pure []
  | r :: rs => do
    let _ ← filterSubtreeM r pts
    let sub := (filterSubtreeM r pts).ret
    let rest ← buildAVDForestM pts rs
    if sub = [] then pure rest
    else do
      let T ← buildCompressedQuadtreeM r sub (fun p hp => by
        dsimp only [sub] at hp
        rw [filterSubtreeM_ret, List.mem_filter] at hp
        exact of_decide_eq_true hp.2)
      pure (T :: rest)

theorem same_level_roots_disjoint_ancestor {D : ℕ} {M : ℤ} {r₁ r₂ x : DiscPoint D}
    (h1 : r₁.level = M) (h2 : r₂.level = M)
    (ha1 : DiscPoint.IsAncestorOrEq r₁ x) (ha2 : DiscPoint.IsAncestorOrEq r₂ x) : r₁ = r₂ := by
  have he1 := (DiscPoint.isAncestorOrEq_iff.mp ha1).2
  have he2 := (DiscPoint.isAncestorOrEq_iff.mp ha2).2
  rw [h1] at he1; rw [h2] at he2
  exact he1.symm.trans he2

theorem buildAVDForestM_level_spec {D : ℕ} (Q : Finset (DiscPoint D)) (M : ℤ)
    (rs : List (DiscPoint D)) (hrs_nd : rs.Nodup) (hrs_lev : ∀ r ∈ rs, r.level = M) :
    let trees := (buildAVDForestM Q.toList rs).ret
    (∀ T ∈ trees, T.root ∈ rs ∧ T.root.level = M ∧
      T.points = Q.filter (fun p => DiscPoint.IsAncestorOrEq T.root p) ∧ T.points.Nonempty) ∧
    (trees.map CompressedQuadtree.root).Nodup ∧
    trees.length ≤ rs.length ∧
    (∀ r ∈ rs, (Q.filter fun p => DiscPoint.IsAncestorOrEq r p).Nonempty →
      ∃ T ∈ trees, T.root = r) := by
  induction rs with
  | nil => simp [buildAVDForestM]
  | cons r rs ih =>
    simp only [buildAVDForestM, TimeM.ret_bind]
    have hrs_nd' := List.nodup_cons.mp hrs_nd
    obtain ⟨h1, hnd, hlen, hcov⟩ :=
      ih hrs_nd'.2 (fun x hx => hrs_lev x (List.mem_cons_of_mem _ hx))
    have hsub_eq : (filterSubtreeM r Q.toList).ret.toFinset =
        Q.filter (fun p => DiscPoint.IsAncestorOrEq r p) := by
      ext p
      rw [filterSubtreeM_ret, List.mem_toFinset, List.mem_filter, Finset.mem_toList,
        decide_eq_true_eq, Finset.mem_filter]
    split_ifs with hempty
    · simp only [TimeM.ret_pure, List.length_cons]
      refine ⟨fun T hT => ?_, hnd, by omega, fun r' hr' hne => ?_⟩
      · obtain ⟨hm, hl, hpts, hne⟩ := h1 T hT
        exact ⟨List.mem_cons_of_mem _ hm, hl, hpts, hne⟩
      · rcases List.mem_cons.mp hr' with rfl | hr''
        · exfalso; obtain ⟨p, hp⟩ := hne
          rw [← hsub_eq, hempty] at hp; exact List.not_mem_nil (List.mem_toFinset.mp hp)
        · exact hcov r' hr'' hne
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
      set T₀ := (buildCompressedQuadtreeM r (filterSubtreeM r Q.toList).ret _).ret
      have hT₀_root : T₀.root = r := buildCompressedQuadtreeM_root r _ _
      have hT₀_pts : T₀.points = Q.filter (fun p => DiscPoint.IsAncestorOrEq r p) := by
        rw [buildCompressedQuadtreeM_points]; exact hsub_eq
      have hT₀_ne : T₀.points.Nonempty := by
        rw [buildCompressedQuadtreeM_points]
        cases hsub : (filterSubtreeM r Q.toList).ret with
        | nil => exact absurd hsub hempty
        | cons x _ => exact ⟨x, List.mem_toFinset.mpr (by simp)⟩
      refine ⟨fun T hT => ?_, ?_, by omega, fun r' hr' hne => ?_⟩
      · rcases List.mem_cons.mp hT with rfl | hT'
        · refine ⟨hT₀_root ▸ List.mem_cons_self ..,
            hT₀_root ▸ hrs_lev r (List.mem_cons_self ..), ?_, hT₀_ne⟩
          rw [hT₀_root]; exact hT₀_pts
        · obtain ⟨hm, hl, hpts, hne⟩ := h1 T hT'
          exact ⟨List.mem_cons_of_mem _ hm, hl, hpts, hne⟩
      · rw [List.map_cons, List.nodup_cons, hT₀_root]
        refine ⟨fun hr_in => ?_, hnd⟩
        rw [List.mem_map] at hr_in
        obtain ⟨T, hT, hTr⟩ := hr_in
        exact hrs_nd'.1 (hTr ▸ (h1 T hT).1)
      · rcases List.mem_cons.mp hr' with rfl | hr''
        · exact ⟨T₀, List.mem_cons_self .., hT₀_root⟩
        · obtain ⟨T, hT, hTr⟩ := hcov r' hr'' hne
          exact ⟨T, List.mem_cons_of_mem _ hT, hTr⟩

theorem buildAVDForestM_level_time {D : ℕ} (Q : Finset (DiscPoint D)) (M : ℤ)
    (rs : List (DiscPoint D)) (hrs_nd : rs.Nodup) (hrs_lev : ∀ r ∈ rs, r.level = M) :
    let trees := (buildAVDForestM Q.toList rs).ret
    (buildAVDForestM Q.toList rs).time ≤
      rs.length * Q.card +
      12 * (2 ^ (D - 1) + 1) * ((trees.map fun T => T.points.card).sum + rs.length) *
        (D + Nat.clog 2 (Q.card + 2) + 4) ∧
    (trees.map fun T => T.points.card).sum ≤ Q.card ∧
    (trees.map fun T => T.nodes.card).sum ≤
      (2 ^ (D - 1) + 1) * (2 * Q.card + rs.length) := by
  induction rs with
  | nil => simp [buildAVDForestM]
  | cons r rs ih =>
    have hrs_nd' := List.nodup_cons.mp hrs_nd
    have hih := ih hrs_nd'.2 (fun x hx => hrs_lev x (List.mem_cons_of_mem _ hx))
    have hspec_rest := buildAVDForestM_level_spec Q M rs hrs_nd'.2
      (fun x hx => hrs_lev x (List.mem_cons_of_mem _ hx))
    dsimp only at hih hspec_rest
    set rest := (buildAVDForestM Q.toList rs).ret
    set sub := (filterSubtreeM r Q.toList).ret
    have hsub_eq : sub = Q.toList.filter (fun p => decide (DiscPoint.IsAncestorOrEq r p)) :=
      filterSubtreeM_ret r Q.toList
    have hsub_len : sub.length ≤ Q.card := by
      rw [hsub_eq]; exact (List.length_filter_le _ _).trans (by simp)
    have hsub_card : sub.toFinset.card = sub.length := by
      rw [List.toFinset_card_of_nodup]
      rw [hsub_eq]; exact (Finset.nodup_toList Q).filter _
    have hsub_disj : ∀ T ∈ rest, Disjoint sub.toFinset T.points := by
      intro T hT
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [hsub_eq, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp1
      have hT_info := hspec_rest.1 T hT
      rw [hT_info.2.2.1, Finset.mem_filter] at hp2
      have heq := same_level_roots_disjoint_ancestor (hrs_lev r (List.mem_cons_self ..))
        hT_info.2.1 hp1.2 hp2.2
      exact hrs_nd'.1 (heq ▸ hT_info.1)
    have hsum_add : sub.toFinset.card + (rest.map fun T => T.points.card).sum ≤ Q.card := by
      have hbi : (rest.map fun T => T.points.card).sum ≤ (Q \ sub.toFinset).card := by
        clear hih
        have hdisj_all : ∀ (l : List (CompressedQuadtree D)),
            (l.map CompressedQuadtree.root).Nodup →
            (∀ T ∈ l, T.root.level = M ∧
              T.points = Q.filter (fun p => DiscPoint.IsAncestorOrEq T.root p)) →
            l.Pairwise (fun T₁ T₂ => Disjoint T₁.points T₂.points) := by
          intro l
          induction l with
          | nil => intro _ _; simp
          | cons T ts iht =>
            intro hnd_r hinfo
            rw [List.map_cons, List.nodup_cons] at hnd_r
            rw [List.pairwise_cons]
            refine ⟨fun T' hT' => ?_,
              iht hnd_r.2 (fun x hx => hinfo x (List.mem_cons_of_mem _ hx))⟩
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            have hi1 := hinfo T (List.mem_cons_self ..)
            have hi2 := hinfo T' (List.mem_cons_of_mem _ hT')
            rw [hi1.2, Finset.mem_filter] at hp1
            rw [hi2.2, Finset.mem_filter] at hp2
            have heq := same_level_roots_disjoint_ancestor hi1.1 hi2.1 hp1.2 hp2.2
            exact hnd_r.1 (List.mem_map.mpr ⟨T', hT', heq.symm⟩)
        have hdisj_rest := hdisj_all rest hspec_rest.2.1
          (fun T hT => ⟨(hspec_rest.1 T hT).2.1, (hspec_rest.1 T hT).2.2.1⟩)
        have hsub_all : ∀ T ∈ rest, T.points ⊆ Q \ sub.toFinset := by
          intro T hT p hp
          rw [Finset.mem_sdiff]
          have hi := hspec_rest.1 T hT
          rw [hi.2.2.1, Finset.mem_filter] at hp
          exact ⟨hp.1, fun hp' => Finset.disjoint_left.mp (hsub_disj T hT) hp'
            (by rw [hi.2.2.1, Finset.mem_filter]; exact hp)⟩
        have hfold : ∀ (l : List (CompressedQuadtree D)) (U : Finset (DiscPoint D)),
            l.Pairwise (fun T₁ T₂ => Disjoint T₁.points T₂.points) →
            (∀ T ∈ l, T.points ⊆ U) →
            (l.map fun T => T.points.card).sum ≤ U.card := by
          intro l
          induction l with
          | nil => intro _ _ _; simp
          | cons T ts ihl =>
            intro U hpw hsu
            rw [List.pairwise_cons] at hpw
            rw [List.map_cons, List.sum_cons]
            have hTsub : T.points ⊆ U := hsu T (List.mem_cons_self ..)
            have hts : ∀ T' ∈ ts, T'.points ⊆ U \ T.points := fun T' hT' p hp =>
              Finset.mem_sdiff.mpr ⟨hsu T' (List.mem_cons_of_mem _ hT') hp,
                fun h1 => Finset.disjoint_left.mp (hpw.1 T' hT') h1 hp⟩
            have h1 := ihl (U \ T.points) hpw.2 hts
            have h2 := Finset.card_sdiff_add_card_eq_card hTsub
            omega
        exact hfold rest (Q \ sub.toFinset) hdisj_rest hsub_all
      have hsub_Q : sub.toFinset ⊆ Q := by
        intro p hp; rw [hsub_eq, List.mem_toFinset, List.mem_filter, Finset.mem_toList] at hp
        exact hp.1
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub_Q
      omega
    have hfilt_tm : (filterSubtreeM r Q.toList).time ≤ Q.card := by
      have := filterSubtreeM_time r Q.toList; rwa [Finset.length_toList] at this
    simp only [buildAVDForestM, TimeM.ret_bind, TimeM.time_bind]
    set A := 2 ^ (D - 1) + 1
    set L := D + Nat.clog 2 (Q.card + 2) + 4
    split_ifs with hempty
    · simp only [TimeM.ret_pure, TimeM.time_pure, List.length_cons]
      have h1 : (rs.length + 1) * Q.card = Q.card + rs.length * Q.card := by ring
      have h2 : 12 * A * ((rest.map fun T => T.points.card).sum + (rs.length + 1)) * L =
          12 * A * ((rest.map fun T => T.points.card).sum + rs.length) * L + 12 * A * L := by ring
      have h3 : A * (2 * Q.card + (rs.length + 1)) = A * (2 * Q.card + rs.length) + A := by ring
      change (filterSubtreeM r Q.toList).time + ((buildAVDForestM Q.toList rs).time + 0) ≤
          (rs.length + 1) * Q.card +
            12 * A * ((rest.map fun T => T.points.card).sum + (rs.length + 1)) * L ∧
        (rest.map fun T => T.points.card).sum ≤ Q.card ∧
        (rest.map fun T => T.nodes.card).sum ≤ A * (2 * Q.card + (rs.length + 1))
      exact ⟨by omega, hih.2.1, hih.2.2.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
        List.map_cons, List.sum_cons, List.length_cons]
      have hsub_anc : ∀ p ∈ sub, DiscPoint.IsAncestorOrEq r p := fun p hp => by
        rw [hsub_eq, List.mem_filter] at hp; exact of_decide_eq_true hp.2
      set T₀ := (buildCompressedQuadtreeM r sub hsub_anc).ret
      have hT₀_pts : T₀.points.card = sub.toFinset.card := by
        rw [buildCompressedQuadtreeM_points]
      have hT₀_nodes : T₀.nodes.card ≤ A * (2 * sub.length + 1) := by
        have := T₀.nodes_card_le; rw [hT₀_pts, hsub_card] at this; exact this
      have hT₀_tm : (buildCompressedQuadtreeM r sub hsub_anc).time ≤
          12 * A * (sub.length + 1) * L := by
        have h1 := buildCompressedQuadtreeM_time r sub hsub_anc
        dsimp only at h1
        exact h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.clog_monotone 2 (by omega)) D) 4))
      have hnodes_all : T₀.nodes.card + (rest.map fun T => T.nodes.card).sum ≤
          A * (2 * Q.card + (rs.length + 1)) := by
        have hsum_nodes : ∀ (l : List (CompressedQuadtree D)),
            (l.map fun T => T.nodes.card).sum ≤
              A * (2 * (l.map fun T => T.points.card).sum + l.length) := by
          intro l; induction l with
          | nil => simp
          | cons T ts ihl =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hTn : T.nodes.card ≤ A * (2 * T.points.card + 1) := T.nodes_card_le
            have hmul : A * (2 * (T.points.card + (ts.map fun T => T.points.card).sum) +
                (ts.length + 1)) =
                A * (2 * T.points.card + 1) +
                A * (2 * (ts.map fun T => T.points.card).sum + ts.length) := by ring
            omega
        have hrest_n := hsum_nodes rest
        have hrest_len := hspec_rest.2.2.1
        have h1 : T₀.nodes.card + (rest.map fun T => T.nodes.card).sum ≤
            A * (2 * (sub.toFinset.card + (rest.map fun T => T.points.card).sum) +
              (rs.length + 1)) := by
          have hmul : A * (2 * (sub.toFinset.card + (rest.map fun T => T.points.card).sum) +
              (rs.length + 1)) =
              A * (2 * sub.length + 1) +
              A * (2 * (rest.map fun T => T.points.card).sum + rs.length) := by
            rw [← hsub_card]; ring
          have hle_len : A * (2 * (rest.map fun T => T.points.card).sum + rest.length) ≤
              A * (2 * (rest.map fun T => T.points.card).sum + rs.length) :=
            Nat.mul_le_mul_left A (by omega)
          omega
        exact h1.trans (Nat.mul_le_mul_left A (by omega))
      have h1 : (rs.length + 1) * Q.card = Q.card + rs.length * Q.card := by ring
      have h2 : 12 * A * ((T₀.points.card + (rest.map fun T => T.points.card).sum) +
            (rs.length + 1)) * L =
          12 * A * (sub.length + 1) * L +
          12 * A * ((rest.map fun T => T.points.card).sum + rs.length) * L := by
        rw [hT₀_pts, hsub_card]; ring
      change (filterSubtreeM r Q.toList).time +
          ((buildAVDForestM Q.toList rs).time +
            ((buildCompressedQuadtreeM r sub hsub_anc).time + 0)) ≤
          (rs.length + 1) * Q.card +
            12 * A * ((T₀.points.card + (rest.map fun T => T.points.card).sum) +
              (rs.length + 1)) * L ∧
        T₀.points.card + (rest.map fun T => T.points.card).sum ≤ Q.card ∧
        T₀.nodes.card + (rest.map fun T => T.nodes.card).sum ≤ A * (2 * Q.card + (rs.length + 1))
      exact ⟨by omega, by rw [hT₀_pts]; exact hsum_add, hnodes_all⟩

/-! ### Collecting refinement points (nodes + horizontal neighbors) -/

/-- Collects every node `u` in `us` together with all its `≤ 3^{D-1} - 1` horizontal neighbors. -/
noncomputable def collectNodesNbrsM {D : ℕ} : List (ZOrderKey D) → TimeM ℕ (List (DiscPoint D))
  | [] => pure []
  | u :: us => do
    TimeM.tick (3 ^ (D - 1))
    let rest ← collectNodesNbrsM us
    pure (u.pt :: (u.pt.horizNeighborFinset.toList ++ rest))

/-- Collects all nodes and horizontal neighbors across a forest of compressed quadtrees. -/
noncomputable def collectRefPtsM {D : ℕ} :
    List (CompressedQuadtree D) → TimeM ℕ (List (DiscPoint D))
  | [] => pure []
  | T :: ts => do
    let a ← collectNodesNbrsM T.sortedNodes.toList
    let b ← collectRefPtsM ts
    pure (a ++ b)

private theorem collectNodesNbrsM_spec {D : ℕ} (us : List (ZOrderKey D)) :
    (collectNodesNbrsM us).ret.length ≤ us.length * 3 ^ (D - 1) ∧
    (collectNodesNbrsM us).time = us.length * 3 ^ (D - 1) ∧
    ∀ x, x ∈ (collectNodesNbrsM us).ret ↔
      ∃ u ∈ us, x = u.pt ∨ DiscPoint.IsHorizNeighbor u.pt x := by
  induction us with
  | nil => simp [collectNodesNbrsM]
  | cons u us ih =>
    simp only [collectNodesNbrsM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_tick, TimeM.time_pure, List.length_cons, List.length_append,
      Finset.length_toList, List.mem_cons, List.mem_append, Finset.mem_toList,
      DiscPoint.mem_horizNeighborFinset_iff]
    have hcard := DiscPoint.card_horizNeighborFinset u.pt
    have hpow : 1 ≤ 3 ^ (D - 1) := Nat.one_le_pow _ _ (by omega)
    have hmul : (us.length + 1) * 3 ^ (D - 1) = 3 ^ (D - 1) + us.length * 3 ^ (D - 1) := by ring
    refine ⟨by omega, by omega, fun x => ?_⟩
    rw [ih.2.2 x]
    constructor
    · rintro (rfl | hnbr | ⟨v, hv, hx⟩)
      · exact ⟨u, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨u, Or.inl rfl, Or.inr hnbr⟩
      · exact ⟨v, Or.inr hv, hx⟩
    · rintro ⟨v, rfl | hv, hx⟩
      · rcases hx with rfl | hnbr
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hnbr)
      · exact Or.inr (Or.inr ⟨v, hv, hx⟩)

theorem collectRefPtsM_spec {D : ℕ} (trees : List (CompressedQuadtree D)) :
    (collectRefPtsM trees).ret.length ≤ (trees.map fun T => T.nodes.card).sum * 3 ^ (D - 1) ∧
    (collectRefPtsM trees).time = (trees.map fun T => T.nodes.card).sum * 3 ^ (D - 1) ∧
    ∀ x, x ∈ (collectRefPtsM trees).ret ↔
      ∃ T ∈ trees, ∃ u ∈ T.nodes, x = u ∨ DiscPoint.IsHorizNeighbor u x := by
  induction trees with
  | nil => simp [collectRefPtsM]
  | cons T ts ih =>
    simp only [collectRefPtsM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
      List.length_append, List.map_cons, List.sum_cons, List.mem_append, List.mem_cons]
    have h1 := collectNodesNbrsM_spec T.sortedNodes.toList
    have hlen : T.sortedNodes.toList.length = T.nodes.card := by
      rw [Array.length_toList, T.sortedNodes_size]
    rw [hlen] at h1
    have hmul : (T.nodes.card + (ts.map fun T => T.nodes.card).sum) * 3 ^ (D - 1) =
        T.nodes.card * 3 ^ (D - 1) + (ts.map fun T => T.nodes.card).sum * 3 ^ (D - 1) := by ring
    refine ⟨by omega, by omega, fun x => ?_⟩
    rw [h1.2.2 x, ih.2.2 x]
    constructor
    · rintro (⟨u, hu, hx⟩ | ⟨T', hT', u, hu, hx⟩)
      · exact ⟨T, Or.inl rfl, u.pt, (T.sortedNodes_mem u).mp hu, hx⟩
      · exact ⟨T', Or.inr hT', u, hu, hx⟩
    · rintro ⟨T', rfl | hT', u, hu, hx⟩
      · exact Or.inl ⟨⟨u⟩, (T'.sortedNodes_mem ⟨u⟩).mpr hu, hx⟩
      · exact Or.inr ⟨T', hT', u, hu, hx⟩

/-! ### Base-forest membership test and bottom-up highest-point computation -/

/-- Finds the first tree in `trees` whose root is an ancestor-or-equal of `x`, in
`≤ trees.length` ticks. -/
def findTreeAVDM {D : ℕ} (x : DiscPoint D) :
    List (CompressedQuadtree D) → TimeM ℕ (Option (CompressedQuadtree D))
  | [] => pure none
  | T :: ts => do
    TimeM.tick 1
    if DiscPoint.IsAncestorOrEq T.root x then pure (some T)
    else findTreeAVDM x ts

private theorem findTreeAVDM_time {D : ℕ} (x : DiscPoint D) (ts : List (CompressedQuadtree D)) :
    (findTreeAVDM x ts).time ≤ ts.length := by
  induction ts with
  | nil => simp [findTreeAVDM]
  | cons T ts ih =>
    simp only [findTreeAVDM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp only [TimeM.time_pure]; omega
    · omega

private theorem findTreeAVDM_some {D : ℕ} {x : DiscPoint D} {ts : List (CompressedQuadtree D)}
    {T : CompressedQuadtree D} (h : (findTreeAVDM x ts).ret = some T) :
    T ∈ ts ∧ DiscPoint.IsAncestorOrEq T.root x := by
  induction ts with
  | nil => simp [findTreeAVDM] at h
  | cons T₀ ts ih =>
    simp only [findTreeAVDM, TimeM.ret_bind] at h
    split_ifs at h with hanc
    · simp only [TimeM.ret_pure, Option.some.injEq] at h
      subst h; exact ⟨List.mem_cons_self .., hanc⟩
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- Membership check `x ∈ P` via `baseForest` in
`≤ baseForest.length + Nat.clog 2 (n + 1)` ticks. -/
def isInBasePM {D : ℕ} (baseForest : List (CompressedQuadtree D)) (x : DiscPoint D) :
    TimeM ℕ Bool := do
  let oT ← findTreeAVDM x baseForest
  match oT with
  | none => pure false
  | some T =>
    let oidx ← binarySearchIndexM T.sortedPoints ⟨x⟩
    pure oidx.isSome

theorem isInBasePM_time {D : ℕ} (baseForest : List (CompressedQuadtree D)) (x : DiscPoint D)
    (n : ℕ) (hpts : ∀ T ∈ baseForest, T.points.card ≤ n) :
    (isInBasePM baseForest x).time ≤ baseForest.length + Nat.clog 2 (n + 1) := by
  unfold isInBasePM
  simp only [TimeM.time_bind]
  have hf := findTreeAVDM_time x baseForest
  cases hfind : (findTreeAVDM x baseForest).ret with
  | none => simp only [TimeM.time_pure]; omega
  | some T =>
    have hT := (findTreeAVDM_some hfind).1
    simp only [TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
    have hb := binarySearchIndexM_time T.sortedPoints ⟨x⟩
    have hsz : T.sortedPoints.size = T.points.card := T.sortedPoints_size
    have hle := Nat.clog_monotone 2 (show T.sortedPoints.size + 1 ≤ n + 1 by
      have := hpts T hT; omega)
    omega

theorem isInBasePM_correct {D : ℕ} {P : Finset (DiscPoint D)}
    (baseForest : List (CompressedQuadtree D))
    (hpts : ∀ T ∈ baseForest, T.points = P.filter fun p => DiscPoint.IsAncestorOrEq T.root p)
    (hcov : ∀ p ∈ P, ∃ T ∈ baseForest, DiscPoint.IsAncestorOrEq T.root p)
    (x : DiscPoint D) :
    (isInBasePM baseForest x).ret = true ↔ x ∈ P := by
  unfold isInBasePM
  simp only [TimeM.ret_bind]
  cases hfind : (findTreeAVDM x baseForest).ret with
  | none =>
    simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff]
    intro hxP
    obtain ⟨T, hT, hanc⟩ := hcov x hxP
    have hne : (findTreeAVDM x baseForest).ret ≠ none := by
      clear hfind hpts hcov hxP
      induction baseForest with
      | nil => cases hT
      | cons T₀ ts ih =>
        simp only [findTreeAVDM, TimeM.ret_bind]
        split_ifs
        · simp
        · rcases List.mem_cons.mp hT with rfl | hT'
          · exact absurd hanc ‹_›
          · exact ih hT'
    exact hne hfind
  | some T =>
    obtain ⟨hT, hanc⟩ := findTreeAVDM_some hfind
    simp only [TimeM.ret_bind, TimeM.ret_pure, Option.isSome_iff_exists]
    constructor
    · rintro ⟨idx, hidx⟩
      have hsp := binarySearchIndexM_spec T.sortedPoints T.sortedPoints_strict ⟨x⟩
      rw [hidx] at hsp
      have hmem : (⟨x⟩ : ZOrderKey D) ∈ T.sortedPoints.toList := by
        rw [← hsp]; exact Array.getElem_mem_toList idx.2
      have hxT : x ∈ T.points := (T.sortedPoints_mem ⟨x⟩).mp hmem
      rw [hpts T hT, Finset.mem_filter] at hxT
      exact hxT.1
    · intro hxP
      have hxT : x ∈ T.points := by rw [hpts T hT, Finset.mem_filter]; exact ⟨hxP, hanc⟩
      obtain ⟨idx, hidx, _⟩ :=
        binarySearchIndexM_some_of_mem T.sortedPoints T.sortedPoints_strict
          ((T.sortedPoints_mem ⟨x⟩).mpr hxT)
      exact ⟨idx, hidx⟩

/-- Selects the option with the higher `DiscPoint.level`. -/
def maxLevelOpt {D : ℕ} (a b : Option (DiscPoint D)) : Option (DiscPoint D) :=
  match a, b with
  | none, y => y
  | x, none => x
  | some p, some q => if q.level ≤ p.level then some p else some q

/-- Specification predicate: `o` is a highest point of `P` among `S`. -/
def IsHighestIn {D : ℕ} (P : Finset (DiscPoint D)) (S : DiscPoint D → Prop)
    (o : Option (DiscPoint D)) : Prop :=
  match o with
  | none => ∀ p ∈ P, ¬ S p
  | some h => h ∈ P ∧ S h ∧ ∀ p ∈ P, S p → p.level ≤ h.level

theorem isHighestIn_none_iff {D : ℕ} {P : Finset (DiscPoint D)} {S : DiscPoint D → Prop} :
    IsHighestIn P S none ↔ ∀ p ∈ P, ¬ S p := by
  rfl

theorem isHighestIn_some_iff {D : ℕ} {P : Finset (DiscPoint D)} {S : DiscPoint D → Prop}
    {h : DiscPoint D} :
    IsHighestIn P S (some h) ↔ h ∈ P ∧ S h ∧ ∀ p ∈ P, S p → p.level ≤ h.level := by
  rfl

/-- An ordinary node's discrete region is the singleton `{ν}`. -/
theorem eq_of_mem_discRegion_of_isOrdinary {D : ℕ} {T : CompressedQuadtree D} {ν q : DiscPoint D}
    (hord : T.IsOrdinary ν) (hq : q ∈ T.discRegion ν) : q = ν := by
  have hdeep := T.mem_discRegion_iff_deepest.mp hq
  obtain ⟨hle, heq⟩ := DiscPoint.isAncestorOrEq_iff.mp hdeep.2.1
  rcases eq_or_lt_of_le hle with hlev | hlt
  · have h0 : (ν.level - q.level).toNat = 0 := by omega
    rw [h0, DiscPoint.ancestor_zero] at heq; exact heq
  · exfalso
    set ch := q.ancestor (ν.level - 1 - q.level).toNat
    have hch_par : ch.parent = ν := by
      have hsum : (ν.level - q.level).toNat = (ν.level - 1 - q.level).toNat + 1 := by omega
      rw [← DiscPoint.ancestor_succ, ← hsum]; exact heq
    have hch_mem : ch ∈ T.nodes := T.children_subset_nodes_of_isOrdinary hord
      (DiscPoint.mem_childrenFinset_iff.mpr (DiscPoint.isChild_iff.mpr hch_par))
    have h1 := (DiscPoint.isAncestorOrEq_iff.mp
      (hdeep.2.2 ch hch_mem (DiscPoint.isAncestorOrEq_of_ancestor q _))).1
    have h2 : ch.level = ν.level - 1 := by simp [ch]; omega
    omega

theorem isHighestIn_maxLevelOpt {D : ℕ} {P : Finset (DiscPoint D)}
    {S₁ S₂ : DiscPoint D → Prop} {o₁ o₂ : Option (DiscPoint D)}
    (h₁ : IsHighestIn P S₁ o₁) (h₂ : IsHighestIn P S₂ o₂) :
    IsHighestIn P (fun p => S₁ p ∨ S₂ p) (maxLevelOpt o₁ o₂) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none =>
      simp only [maxLevelOpt, IsHighestIn] at h₁ h₂ ⊢
      intro p hp hor
      rcases hor with h | h
      · exact h₁ p hp h
      · exact h₂ p hp h
    | some p₂ =>
      simp only [maxLevelOpt, IsHighestIn] at h₁ h₂ ⊢
      refine ⟨h₂.1, Or.inr h₂.2.1, fun p hp hor => ?_⟩
      rcases hor with h | h
      · exact absurd h (h₁ p hp)
      · exact h₂.2.2 p hp h
  | some p₁ =>
    cases o₂ with
    | none =>
      simp only [maxLevelOpt, IsHighestIn] at h₁ h₂ ⊢
      refine ⟨h₁.1, Or.inl h₁.2.1, fun p hp hor => ?_⟩
      rcases hor with h | h
      · exact h₁.2.2 p hp h
      · exact absurd h (h₂ p hp)
    | some p₂ =>
      simp only [maxLevelOpt, IsHighestIn] at h₁ h₂ ⊢
      split_ifs with hle
      · refine ⟨h₁.1, Or.inl h₁.2.1, fun p hp hor => ?_⟩
        rcases hor with h | h
        · exact h₁.2.2 p hp h
        · exact (h₂.2.2 p hp h).trans hle
      · refine ⟨h₂.1, Or.inr h₂.2.1, fun p hp hor => ?_⟩
        rcases hor with h | h
        · exact (h₁.2.2 p hp h).trans (by omega)
        · exact h₂.2.2 p hp h

/-- Single-pass Z-order bottom-up DFS computing `(h_P(v), hStrict_P(v))` for every strict descendant
of `u` in `rem`, emitting outputs in exact preorder alignment with the consumed prefix. -/
def computeHighestAuxM {D : ℕ} (baseForest : List (CompressedQuadtree D)) :
    ℕ → DiscPoint D → List (ZOrderKey D) →
    TimeM ℕ (Option (DiscPoint D) ×
      List (Option (DiscPoint D) × Option (DiscPoint D)) ×
      List (ZOrderKey D))
  | 0, _, rem => pure (none, [], rem)
  | _ + 1, _, [] => pure (none, [], [])
  | fuel + 1, u, x :: xs => do
    TimeM.tick 1
    if DiscPoint.IsAncestor u x.pt then
      let (hStrictX, subOut, afterX) ← computeHighestAuxM baseForest fuel x.pt xs
      let inP ← isInBasePM baseForest x.pt
      let hX := if inP then some x.pt else hStrictX
      let (hSibs, sibOut, rest) ← computeHighestAuxM baseForest fuel u afterX
      pure (maxLevelOpt hX hSibs, (hX, hStrictX) :: (subOut ++ sibOut), rest)
    else
      pure (none, [], x :: xs)

/-- Builds the array aligned with `T.sortedNodes` storing `(h_P(ν), hStrict_P(ν))` for every
`ν ∈ T.nodes`. -/
def computeHighestTreeM {D : ℕ} (baseForest : List (CompressedQuadtree D))
    (T : CompressedQuadtree D) :
    TimeM ℕ (Array (Option (DiscPoint D) × Option (DiscPoint D))) :=
  match T.sortedNodes.toList with
  | [] => pure #[]
  | r :: rest => do
    let (hStrictR, subOut, _) ← computeHighestAuxM baseForest rest.length r.pt rest
    let inP ← isInBasePM baseForest r.pt
    let hR := if inP then some r.pt else hStrictR
    pure (((hR, hStrictR) :: subOut).toArray)

private theorem computeHighestAuxM_spec {D : ℕ} {P : Finset (DiscPoint D)}
    (baseForest : List (CompressedQuadtree D)) (n : ℕ)
    (hpts_card : ∀ T ∈ baseForest, T.points.card ≤ n)
    (hinP : ∀ x, (isInBasePM baseForest x).ret = true ↔ x ∈ P)
    (fuel : ℕ) :
    ∀ (u : DiscPoint D) (rem : List (ZOrderKey D)),
      rem.length ≤ fuel →
      List.Pairwise (· < ·) rem →
      (∀ z ∈ rem, (⟨u⟩ : ZOrderKey D) < z) →
      let res := (computeHighestAuxM baseForest fuel u rem).ret
      let hAll := res.1
      let out := res.2.1
      let rest := res.2.2
      ∃ pref : List (ZOrderKey D),
        rem = pref ++ rest ∧
        out.length = pref.length ∧
        (computeHighestAuxM baseForest fuel u rem).time ≤
          (2 * pref.length + 1) * (baseForest.length + Nat.clog 2 (n + 1) + 2) ∧
        (∀ z ∈ pref, DiscPoint.IsAncestor u z.pt) ∧
        (∀ z ∈ rest, ¬ DiscPoint.IsAncestor u z.pt) ∧
        IsHighestIn P (fun p => (⟨p⟩ : ZOrderKey D) ∈ pref) hAll ∧
        (∀ i (hi : i < pref.length) (hi' : i < out.length),
          IsHighestIn P
            (fun p => (⟨p⟩ : ZOrderKey D) ∈ pref ∧ DiscPoint.IsAncestorOrEq pref[i].pt p)
            (out[i]'hi').1 ∧
          IsHighestIn P
            (fun p => (⟨p⟩ : ZOrderKey D) ∈ pref ∧ DiscPoint.IsAncestor pref[i].pt p)
            (out[i]'hi').2) := by
  induction fuel with
  | zero =>
    intro u rem hle _ _
    cases rem with
    | nil =>
      refine ⟨[], rfl, rfl, by simp [computeHighestAuxM], by simp, by simp [computeHighestAuxM],
        by simp [computeHighestAuxM, IsHighestIn], fun i hi _ => by simp at hi⟩
    | cons _ _ => simp at hle
  | succ fuel ih =>
    intro u rem hle hsort hgt
    cases rem with
    | nil =>
      refine ⟨[], rfl, rfl, by simp [computeHighestAuxM], by simp, by simp [computeHighestAuxM],
        by simp [computeHighestAuxM, IsHighestIn], fun i hi _ => by simp at hi⟩
    | cons x xs =>
      simp only [computeHighestAuxM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hsort' := List.pairwise_cons.mp hsort
      set C := baseForest.length + Nat.clog 2 (n + 1) + 2
      split_ifs with hanc_ux
      · have ih1 := ih x.pt xs (by simp at hle; omega) hsort'.2 (fun z hz => hsort'.1 z hz)
        dsimp only at ih1
        obtain ⟨pref1, hxs_eq, hout1_len, htm1, hp1_anc, hrest1_not, hhStrictX, hout1⟩ := ih1
        set hStrictX := (computeHighestAuxM baseForest fuel x.pt xs).ret.1
        set subOut := (computeHighestAuxM baseForest fuel x.pt xs).ret.2.1
        set afterX := (computeHighestAuxM baseForest fuel x.pt xs).ret.2.2
        have hafter_sub : ∀ z ∈ afterX, z ∈ xs := fun z hz => by
          rw [hxs_eq]; exact List.mem_append_right _ hz
        have hafter_len : afterX.length ≤ fuel := by
          have := congrArg List.length hxs_eq
          simp only [List.length_append] at this
          simp only [List.length_cons] at hle; omega
        have hafter_sort : List.Pairwise (· < ·) afterX := by
          rw [hxs_eq] at hsort'; exact (List.pairwise_append.mp hsort'.2).2.1
        have hafter_gt : ∀ z ∈ afterX, (⟨u⟩ : ZOrderKey D) < z :=
          fun z hz => hgt z (List.mem_cons_of_mem _ (hafter_sub z hz))
        have ih2 := ih u afterX hafter_len hafter_sort hafter_gt
        dsimp only at ih2
        obtain ⟨pref2, hafter_eq, hout2_len, htm2, hp2_anc, hrest2_not, hhSibs, hout2⟩ := ih2
        set hSibs := (computeHighestAuxM baseForest fuel u afterX).ret.1
        set sibOut := (computeHighestAuxM baseForest fuel u afterX).ret.2.1
        have hlt_p1_p2 : ∀ y ∈ pref1, ∀ z ∈ pref2, y < z := by
          intro y hy z hz
          have hpw := List.pairwise_append.mp (by rw [← hxs_eq]; exact hsort'.2)
          exact hpw.2.2 y hy z (by rw [hafter_eq]; exact List.mem_append_left _ hz)
        -- `hX := if (isInBasePM baseForest x.pt).ret then some x.pt else hStrictX`
        -- is highest in `{x} ∪ pref1`!
        let hX := if (isInBasePM baseForest x.pt).ret then some x.pt else hStrictX
        have hhX : IsHighestIn P (fun p => (⟨p⟩ : ZOrderKey D) = x ∨ (⟨p⟩ : ZOrderKey D) ∈ pref1)
            hX := by
          dsimp only [hX]
          by_cases hxP : (isInBasePM baseForest x.pt).ret = true
          · simp only [hxP, ↓reduceIte, IsHighestIn]
            refine ⟨(hinP x.pt).mp hxP, Or.inl trivial, fun p _ hp => ?_⟩
            rcases hp with heq | hp1
            · have hpe : p = x.pt := congrArg ZOrderKey.pt heq
              rw [hpe]
            · exact (hp1_anc ⟨p⟩ hp1).level_lt.le
          · simp only [hxP]
            have hnotx : x.pt ∉ P := fun h => hxP ((hinP x.pt).mpr h)
            cases hh : hStrictX with
            | none =>
              rw [hh] at hhStrictX
              simp only [IsHighestIn] at hhStrictX ⊢
              intro p hp hor
              rcases hor with heq | hp1
              · exact hnotx (congrArg ZOrderKey.pt heq ▸ hp)
              · exact hhStrictX p hp hp1
            | some q =>
              rw [hh] at hhStrictX
              simp only [IsHighestIn] at hhStrictX ⊢
              refine ⟨hhStrictX.1, Or.inr hhStrictX.2.1, fun p hp hor => ?_⟩
              rcases hor with heq | hp1
              · exact absurd (congrArg ZOrderKey.pt heq ▸ hp) hnotx
              · exact hhStrictX.2.2 p hp hp1
        have hAll_spec : IsHighestIn P
            (fun p => (⟨p⟩ : ZOrderKey D) ∈ (x :: pref1) ++ pref2) (maxLevelOpt hX hSibs) := by
          have h1 := isHighestIn_maxLevelOpt hhX hhSibs
          have heq_pred : (fun p : DiscPoint D =>
              ((⟨p⟩ : ZOrderKey D) = x ∨ (⟨p⟩ : ZOrderKey D) ∈ pref1) ∨
              (⟨p⟩ : ZOrderKey D) ∈ pref2) =
              (fun p : DiscPoint D => (⟨p⟩ : ZOrderKey D) ∈ (x :: pref1) ++ pref2) := by
            funext p; apply propext; simp only [List.mem_append, List.mem_cons]
          rwa [heq_pred] at h1
        have hinP_tm : (isInBasePM baseForest x.pt).time ≤ C - 2 := by
          have := isInBasePM_time baseForest x.pt n hpts_card; omega
        simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
        refine ⟨(x :: pref1) ++ pref2, ?_, ?_, ?_, ?_, hrest2_not, hAll_spec, ?_⟩
        · conv_lhs => rw [hxs_eq, hafter_eq]
          simp only [List.cons_append, List.append_assoc]
          rfl
        · simp only [List.length_cons, List.length_append]
          change (subOut.length + sibOut.length) + 1 = _
          omega
        · simp only [List.length_append, List.length_cons]
          change 1 + ((computeHighestAuxM baseForest fuel x.pt xs).time +
            ((isInBasePM baseForest x.pt).time +
            ((computeHighestAuxM baseForest fuel u afterX).time + 0))) ≤ _
          have hmul : (2 * (pref1.length + 1 + pref2.length) + 1) * C =
              (2 * pref1.length + 1) * C + C + (2 * pref2.length + 1) * C := by ring
          have hC2 : 2 ≤ C := by omega
          have htm_le : 1 + (isInBasePM baseForest x.pt).time ≤ C := by omega
          omega
        · intro z hz
          simp only [List.mem_append, List.mem_cons] at hz
          rcases hz with (rfl | hz1) | hz2
          · exact hanc_ux
          · exact hanc_ux.trans (hp1_anc z hz1)
          · exact hp2_anc z hz2
        · intro i hi hi'
          cases i with
          | zero =>
            simp only [List.cons_append, List.getElem_cons_zero]
            have hpred1 : (fun p : DiscPoint D =>
                (⟨p⟩ : ZOrderKey D) ∈ x :: (pref1 ++ pref2) ∧ DiscPoint.IsAncestorOrEq x.pt p) =
                (fun p : DiscPoint D => (⟨p⟩ : ZOrderKey D) = x ∨ (⟨p⟩ : ZOrderKey D) ∈ pref1) := by
              funext p; apply propext
              simp only [List.mem_cons, List.mem_append]
              constructor
              · rintro ⟨rfl | hp1 | hp2, hxp⟩
                · exact Or.inl rfl
                · exact Or.inr hp1
                · exfalso
                  rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hxp with heq | hstrict
                  · have hlt := hsort'.1 ⟨p⟩ (hafter_sub ⟨p⟩
                      (by rw [hafter_eq]; exact List.mem_append_left _ hp2))
                    have hx_eq : x = ⟨p⟩ := by cases x; simp only [ZOrderKey.mk.injEq]; exact heq
                    rw [hx_eq] at hlt; exact lt_irrefl _ hlt
                  · exact hrest1_not ⟨p⟩ (by rw [hafter_eq]; exact List.mem_append_left _ hp2)
                      hstrict
              · rintro (heq | hp1)
                · refine ⟨Or.inl heq, ?_⟩
                  have hpe : p = x.pt := congrArg ZOrderKey.pt heq
                  rw [hpe]; exact DiscPoint.isAncestorOrEq_of_ancestor _ 0
                · exact ⟨Or.inr (Or.inl hp1),
                    DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr (hp1_anc ⟨p⟩ hp1))⟩
            have hpred2 : (fun p : DiscPoint D =>
                (⟨p⟩ : ZOrderKey D) ∈ x :: (pref1 ++ pref2) ∧ DiscPoint.IsAncestor x.pt p) =
                (fun p : DiscPoint D => (⟨p⟩ : ZOrderKey D) ∈ pref1) := by
              funext p; apply propext
              simp only [List.mem_cons, List.mem_append]
              constructor
              · rintro ⟨heq | hp1 | hp2, hxp⟩
                · exfalso; exact hxp.ne (congrArg ZOrderKey.pt heq).symm
                · exact hp1
                · exfalso
                  exact hrest1_not ⟨p⟩ (by rw [hafter_eq]; exact List.mem_append_left _ hp2) hxp
              · intro hp1
                exact ⟨Or.inr (Or.inl hp1), hp1_anc ⟨p⟩ hp1⟩
            rw [hpred1, hpred2]
            exact ⟨hhX, hhStrictX⟩
          | succ j =>
            simp only [List.cons_append, List.getElem_cons_succ]
            have hj_p : j < (pref1 ++ pref2).length := by
              simp only [List.cons_append, List.length_cons, List.length_append] at hi ⊢; omega
            have hj_o : j < (subOut ++ sibOut).length := by
              simp only [List.length_cons, List.length_append] at hi' ⊢
              change j + 1 < (subOut.length + sibOut.length) + 1 at hi'
              omega
            by_cases hj : j < pref1.length
            · have hget_p : (pref1 ++ pref2)[j]'hj_p = pref1[j] :=
                List.getElem_append_left hj
              have hget_o : (subOut ++ sibOut)[j]'hj_o =
                  subOut[j]'(by omega) := List.getElem_append_left (by omega)
              rw [hget_p, hget_o]
              have h1 := hout1 j hj (by omega)
              have hp_eq1 : (fun p : DiscPoint D =>
                  (⟨p⟩ : ZOrderKey D) ∈ x :: (pref1 ++ pref2) ∧
                  DiscPoint.IsAncestorOrEq pref1[j].pt p) =
                  (fun p : DiscPoint D =>
                    (⟨p⟩ : ZOrderKey D) ∈ pref1 ∧ DiscPoint.IsAncestorOrEq pref1[j].pt p) := by
                funext p; apply propext
                simp only [List.mem_cons, List.mem_append]
                constructor
                · rintro ⟨heq | hp1 | hp2, hvp⟩
                  · exfalso
                    have hlt1 : x < pref1[j] := hsort'.1 pref1[j]
                      (by rw [hxs_eq]; exact List.mem_append_left _ (List.getElem_mem hj))
                    have hle2 : pref1[j] ≤ ⟨p⟩ := zOrder_le_of_isAncestorOrEq hvp
                    rw [heq] at hle2; exact not_lt_of_ge hle2 hlt1
                  · exact ⟨hp1, hvp⟩
                  · exfalso
                    have hxp : DiscPoint.IsAncestor x.pt p := by
                      have hanc_xp : DiscPoint.IsAncestorOrEq x.pt p :=
                        (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr
                          (Or.inr (hp1_anc pref1[j] (List.getElem_mem hj)))).trans hvp
                      exact (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hanc_xp).resolve_left
                        (fun h => by
                          have l1 := (hp1_anc pref1[j] (List.getElem_mem hj)).level_lt
                          have l2 := (DiscPoint.isAncestorOrEq_iff.mp hvp).1
                          rw [← h] at l2; omega)
                    exact hrest1_not ⟨p⟩ (by rw [hafter_eq]; exact List.mem_append_left _ hp2) hxp
                · rintro ⟨hp1, hvp⟩; exact ⟨Or.inr (Or.inl hp1), hvp⟩
              have hp_eq2 : (fun p : DiscPoint D =>
                  (⟨p⟩ : ZOrderKey D) ∈ x :: (pref1 ++ pref2) ∧
                  DiscPoint.IsAncestor pref1[j].pt p) =
                  (fun p : DiscPoint D =>
                    (⟨p⟩ : ZOrderKey D) ∈ pref1 ∧ DiscPoint.IsAncestor pref1[j].pt p) := by
                funext p; apply propext
                constructor
                · rintro ⟨hm, hvp⟩
                  have h1' : (⟨p⟩ : ZOrderKey D) ∈ x :: (pref1 ++ pref2) ∧
                      DiscPoint.IsAncestorOrEq pref1[j].pt p :=
                    ⟨hm, DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hvp)⟩
                  have h1'' := (congrFun hp_eq1 p).mp h1'
                  exact ⟨h1''.1, hvp⟩
                · rintro ⟨hp1, hvp⟩
                  exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hp1), hvp⟩
              rw [hp_eq1, hp_eq2]
              exact h1
            · push Not at hj
              have hj2 : j - pref1.length < pref2.length := by
                simp only [List.length_cons, List.length_append] at hi; omega
              have hget_p : (pref1 ++ pref2)[j]'hj_p = pref2[j - pref1.length] :=
                List.getElem_append_right hj
              have hget_o : (subOut ++ sibOut)[j]'hj_o =
                  sibOut[j - subOut.length]'(by omega) := List.getElem_append_right (by omega)
              rw [hget_p, hget_o]
              have h2 := hout2 (j - pref1.length) hj2 (by omega)
              have hidx_eq : j - subOut.length = j - pref1.length := by omega
              simp only [hidx_eq]
              have hp_eq1 : (fun p : DiscPoint D =>
                  (⟨p⟩ : ZOrderKey D) ∈ x :: (pref1 ++ pref2) ∧
                  DiscPoint.IsAncestorOrEq pref2[j - pref1.length].pt p) =
                  (fun p : DiscPoint D =>
                    (⟨p⟩ : ZOrderKey D) ∈ pref2 ∧
                    DiscPoint.IsAncestorOrEq pref2[j - pref1.length].pt p) := by
                funext p; apply propext
                simp only [List.mem_cons, List.mem_append]
                constructor
                · rintro ⟨heq | hp1 | hp2, hvp⟩
                  · exfalso
                    have hlt1 : x < pref2[j - pref1.length] :=
                      hsort'.1 _ (hafter_sub _ (by
                        rw [hafter_eq]; exact List.mem_append_left _ (List.getElem_mem hj2)))
                    have hle2 : pref2[j - pref1.length] ≤ ⟨p⟩ := zOrder_le_of_isAncestorOrEq hvp
                    rw [heq] at hle2; exact not_lt_of_ge hle2 hlt1
                  · exfalso
                    have hlt1 : (⟨p⟩ : ZOrderKey D) < pref2[j - pref1.length] :=
                      hlt_p1_p2 ⟨p⟩ hp1 _ (List.getElem_mem hj2)
                    have hle2 : pref2[j - pref1.length] ≤ ⟨p⟩ := zOrder_le_of_isAncestorOrEq hvp
                    exact not_lt_of_ge hle2 hlt1
                  · exact ⟨hp2, hvp⟩
                · rintro ⟨hp2, hvp⟩; exact ⟨Or.inr (Or.inr hp2), hvp⟩
              have hp_eq2 : (fun p : DiscPoint D =>
                  (⟨p⟩ : ZOrderKey D) ∈ x :: (pref1 ++ pref2) ∧
                  DiscPoint.IsAncestor pref2[j - pref1.length].pt p) =
                  (fun p : DiscPoint D =>
                    (⟨p⟩ : ZOrderKey D) ∈ pref2 ∧
                    DiscPoint.IsAncestor pref2[j - pref1.length].pt p) := by
                funext p; apply propext
                constructor
                · rintro ⟨hm, hvp⟩
                  have h1' : (⟨p⟩ : ZOrderKey D) ∈ x :: (pref1 ++ pref2) ∧
                      DiscPoint.IsAncestorOrEq pref2[j - pref1.length].pt p :=
                    ⟨hm, DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hvp)⟩
                  have h1'' := (congrFun hp_eq1 p).mp h1'
                  exact ⟨h1''.1, hvp⟩
                · rintro ⟨hp2, hvp⟩
                  exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ hp2), hvp⟩
              rw [hp_eq1, hp_eq2]
              exact h2
      · simp only [TimeM.ret_pure, TimeM.time_pure]
        have hC2 : 2 ≤ C := by dsimp only [C]; omega
        refine ⟨[], rfl, rfl, by simp only [List.length_nil, mul_zero, zero_add, one_mul]; omega,
          by simp, fun z hz => ?_, by simp [IsHighestIn], fun i hi _ => by simp at hi⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hanc_ux
        · intro hanc_uz
          have h1 : (⟨u⟩ : ZOrderKey D) ≤ x := (hgt x (List.mem_cons_self ..)).le
          have h2 : x ≤ z := (hsort'.1 z hz').le
          have hux : DiscPoint.IsAncestorOrEq u x.pt :=
            isAncestorOrEq_of_zOrder_between
              (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_uz)) h1 h2
          rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hux with heq | hstrict
          · have hlt := hgt x (List.mem_cons_self ..)
            have hx_eq : x = ⟨u⟩ := by cases x; simp only [ZOrderKey.mk.injEq]; exact heq.symm
            rw [hx_eq] at hlt; exact lt_irrefl _ hlt
          · exact hanc_ux hstrict

/-- Exact specification of `computeHighestTreeM`: outputs an array aligned 1-to-1 with
`T.sortedNodes` storing `(h_P(ν), hStrict_P(ν))` for every `ν ∈ T.nodes`, in
`O(|T.nodes| * (|baseForest| + log n))` ticks. -/
theorem computeHighestTreeM_spec {D : ℕ} {P : Finset (DiscPoint D)}
    (baseForest : List (CompressedQuadtree D)) (T : CompressedQuadtree D) (n : ℕ)
    (hpts_card : ∀ S ∈ baseForest, S.points.card ≤ n)
    (hinP : ∀ x, (isInBasePM baseForest x).ret = true ↔ x ∈ P)
    (hP_sub_nodes : ∀ p ∈ P, DiscPoint.IsAncestorOrEq T.root p → p ∈ T.nodes) :
    let arr := (computeHighestTreeM baseForest T).ret
    arr.size = T.sortedNodes.size ∧
    (computeHighestTreeM baseForest T).time ≤
      (2 * T.nodes.card + 1) * (baseForest.length + Nat.clog 2 (n + 1) + 2) ∧
    ∀ i (hi : i < T.sortedNodes.size) (hi' : i < arr.size),
      IsHighestIn P (fun p => DiscPoint.IsAncestorOrEq (T.sortedNodes[i]'hi).pt p)
        (arr[i]'hi').1 ∧
      IsHighestIn P (fun p => DiscPoint.IsAncestor (T.sortedNodes[i]'hi).pt p)
        (arr[i]'hi').2 := by
  unfold computeHighestTreeM
  have hroot_mem : (⟨T.root⟩ : ZOrderKey D) ∈ T.sortedNodes.toList :=
    (T.sortedNodes_mem ⟨T.root⟩).mpr T.root_mem_nodes
  cases hlist : T.sortedNodes.toList with
  | nil =>
    rw [hlist] at hroot_mem; simp at hroot_mem
  | cons r rest =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    have hsort := T.sortedNodes_strict
    rw [hlist] at hsort
    have hsort' := List.pairwise_cons.mp hsort
    -- `r` must be `⟨T.root⟩` since `T.root` is the ancestor of every node in `T.nodes`.
    have hr_eq : r = ⟨T.root⟩ := by
      have hroot_le_r : (⟨T.root⟩ : ZOrderKey D) ≤ r :=
        zOrder_le_of_isAncestorOrEq (T.nodes_sub ((T.sortedNodes_mem r).mp
          (by rw [hlist]; exact List.mem_cons_self ..)))
      rw [hlist] at hroot_mem
      rcases List.mem_cons.mp hroot_mem with heq | hmem_rest
      · exact heq.symm
      · exact absurd (hsort'.1 ⟨T.root⟩ hmem_rest) (not_lt_of_ge hroot_le_r)
    have hr_pt : r.pt = T.root := congrArg ZOrderKey.pt hr_eq
    -- Every element of `rest` is a strict descendant of `T.root`.
    have hrest_anc : ∀ z ∈ rest, DiscPoint.IsAncestor r.pt z.pt := by
      intro z hz
      have hmem : z.pt ∈ T.nodes := (T.sortedNodes_mem z).mp
        (by rw [hlist]; exact List.mem_cons_of_mem _ hz)
      have hanc := T.nodes_sub hmem
      rw [hr_pt]
      rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hanc with heq | hstrict
      · exfalso
        have hz_eq : z = r := by
          cases z; cases r; simp only [ZOrderKey.mk.injEq]; exact heq.symm.trans hr_pt.symm
        have hlt := hsort'.1 z hz
        rw [hz_eq] at hlt; exact lt_irrefl _ hlt
      · exact hstrict
    have hspec := computeHighestAuxM_spec baseForest n hpts_card hinP rest.length r.pt rest
      (le_refl _) hsort'.2 (fun z hz => hsort'.1 z hz)
    dsimp only at hspec
    obtain ⟨pref, hrest_eq, hout_len, htm, _, hrem_not, hhStrictR, hout⟩ := hspec
    set hStrictR := (computeHighestAuxM baseForest rest.length r.pt rest).ret.1
    set subOut := (computeHighestAuxM baseForest rest.length r.pt rest).ret.2.1
    set rem := (computeHighestAuxM baseForest rest.length r.pt rest).ret.2.2
    -- Since every `z ∈ rest` has `r.pt.IsAncestor z.pt`, `rem` must be `[]`, so `pref = rest`!
    have hrem_nil : rem = [] := by
      cases hrem : rem with
      | nil => rfl
      | cons z zs =>
        exfalso
        have hz_mem : z ∈ rest := by rw [hrest_eq, hrem]; exact List.mem_append_right _ (by simp)
        exact hrem_not z (by rw [hrem]; exact List.mem_cons_self ..) (hrest_anc z hz_mem)
    have hpref_eq : pref = rest := by
      rw [hrem_nil, List.append_nil] at hrest_eq; exact hrest_eq.symm
    have hsz : T.sortedNodes.size = rest.length + 1 := by
      have := congrArg List.length hlist
      simpa using this
    have hcard_eq : T.nodes.card = rest.length + 1 := by
      rw [← T.sortedNodes_size, hsz]
    set C := baseForest.length + Nat.clog 2 (n + 1) + 2
    have harr_size :
        ((if (isInBasePM baseForest r.pt).ret then some r.pt else hStrictR, hStrictR) ::
          subOut).toArray.size = T.sortedNodes.size := by
      simp only [List.size_toArray, List.length_cons, hsz, hout_len, hpref_eq]
    have hinP_tm : (isInBasePM baseForest r.pt).time ≤ C - 2 := by
      have := isInBasePM_time baseForest r.pt n hpts_card; omega
    have htm_all : (computeHighestAuxM baseForest rest.length r.pt rest).time +
        ((isInBasePM baseForest r.pt).time + 0) ≤ (2 * T.nodes.card + 1) * C := by
      rw [hpref_eq] at htm
      rw [hcard_eq]
      have hmul : (2 * (rest.length + 1) + 1) * C = (2 * rest.length + 1) * C + 2 * C := by ring
      have hC2 : 2 ≤ C := by omega
      omega
    refine ⟨harr_size, htm_all, ?_⟩
    -- Prove every `p ∈ P` below `T.root` lies in `r :: rest`.
    have hP_in_rest : ∀ p ∈ P, DiscPoint.IsAncestor T.root p → (⟨p⟩ : ZOrderKey D) ∈ rest := by
      intro p hp hanc
      have hmem : (⟨p⟩ : ZOrderKey D) ∈ T.sortedNodes.toList :=
        (T.sortedNodes_mem ⟨p⟩).mpr (hP_sub_nodes p hp
          (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc)))
      rw [hlist] at hmem
      rcases List.mem_cons.mp hmem with heq | hm
      · exfalso; exact hanc.ne (hr_pt ▸ congrArg ZOrderKey.pt heq).symm
      · exact hm
    -- Upgrade `hhStrictR` and `hR` at `r = ⟨T.root⟩`.
    have hpred_strictR : ∀ p ∈ P, ((⟨p⟩ : ZOrderKey D) ∈ pref ↔ DiscPoint.IsAncestor T.root p) := by
      intro p hp
      rw [hpref_eq]
      exact ⟨fun hm => hr_pt ▸ hrest_anc ⟨p⟩ hm, hP_in_rest p hp⟩
    have hhStrictR' : IsHighestIn P (fun p => DiscPoint.IsAncestor T.root p) hStrictR := by
      cases hh : hStrictR with
      | none =>
        rw [hh] at hhStrictR; simp only [IsHighestIn] at hhStrictR ⊢
        intro p hp hanc; exact hhStrictR p hp ((hpred_strictR p hp).mpr hanc)
      | some q =>
        rw [hh] at hhStrictR; simp only [IsHighestIn] at hhStrictR ⊢
        exact ⟨hhStrictR.1, (hpred_strictR q hhStrictR.1).mp hhStrictR.2.1,
          fun p hp hanc => hhStrictR.2.2 p hp ((hpred_strictR p hp).mpr hanc)⟩
    let hR := if (isInBasePM baseForest r.pt).ret then some r.pt else hStrictR
    have hhR' : IsHighestIn P (fun p => DiscPoint.IsAncestorOrEq T.root p) hR := by
      dsimp only [hR]
      split_ifs with hrP
      · simp only [IsHighestIn, hr_pt]
        refine ⟨hr_pt ▸ (hinP r.pt).mp hrP, DiscPoint.isAncestorOrEq_of_ancestor _ 0,
          fun p _ hp => (DiscPoint.isAncestorOrEq_iff.mp hp).1⟩
      · have hnotr : T.root ∉ P := fun h => hrP ((hinP r.pt).mpr (hr_pt ▸ h))
        cases hh : hStrictR with
        | none =>
          rw [hh] at hhStrictR'; simp only [IsHighestIn] at hhStrictR' ⊢
          intro p hp hanc
          rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hanc with rfl | hstrict
          · exact hnotr hp
          · exact hhStrictR' p hp hstrict
        | some q =>
          rw [hh] at hhStrictR'; simp only [IsHighestIn] at hhStrictR' ⊢
          refine ⟨hhStrictR'.1,
            DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hhStrictR'.2.1),
            fun p hp hanc => ?_⟩
          rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hanc with rfl | hstrict
          · exact absurd hp hnotr
          · exact hhStrictR'.2.2 p hp hstrict
    intro i hi hi'
    have hget_sn : T.sortedNodes[i]'hi = (r :: rest)[i]'(by rw [← hlist]; exact hi) := by
      simp [← hlist]
    rw [hget_sn]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_toArray]
      change IsHighestIn P (fun p => DiscPoint.IsAncestorOrEq r.pt p) hR ∧
        IsHighestIn P (fun p => DiscPoint.IsAncestor r.pt p) hStrictR
      rw [hr_pt]
      exact ⟨hhR', hhStrictR'⟩
    | succ j =>
      simp only [List.getElem_cons_succ, List.getElem_toArray]
      have hj_r : j < rest.length := by rw [hsz] at hi; omega
      have hj : j < pref.length := by rw [hpref_eq]; exact hj_r
      have h1 := hout j hj (by omega)
      have hpref_j : pref[j]'hj = rest[j]'hj_r := by subst hpref_eq; rfl
      rw [hpref_j] at h1
      have hr_anc_j : DiscPoint.IsAncestor T.root (rest[j]'hj_r).pt :=
        hr_pt ▸ hrest_anc _ (List.getElem_mem hj_r)
      have hiff1 : ∀ p ∈ P,
          (((⟨p⟩ : ZOrderKey D) ∈ pref ∧
            DiscPoint.IsAncestorOrEq (rest[j]'hj_r).pt p) ↔
            DiscPoint.IsAncestorOrEq (rest[j]'hj_r).pt p) := by
        intro p hp
        constructor
        · exact fun h => h.2
        · intro hvp
          have hrp : DiscPoint.IsAncestor T.root p :=
            (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
              ((DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hr_anc_j)).trans
                hvp)).resolve_left
              (fun h => by
                have l1 := hr_anc_j.level_lt
                have l2 := (DiscPoint.isAncestorOrEq_iff.mp hvp).1
                rw [← h] at l2; omega)
          exact ⟨hpref_eq ▸ hP_in_rest p hp hrp, hvp⟩
      have hiff2 : ∀ p ∈ P,
          (((⟨p⟩ : ZOrderKey D) ∈ pref ∧
            DiscPoint.IsAncestor (rest[j]'hj_r).pt p) ↔
            DiscPoint.IsAncestor (rest[j]'hj_r).pt p) := by
        intro p hp
        constructor
        · exact fun h => h.2
        · intro hvp
          exact ⟨hpref_eq ▸ hP_in_rest p hp (hr_anc_j.trans hvp), hvp⟩
      change IsHighestIn P _ (subOut[j]'(by omega)).1 ∧
        IsHighestIn P _ (subOut[j]'(by omega)).2
      constructor
      · cases hh : (subOut[j]'(by omega)).1 with
        | none =>
          have h1' := h1.1; rw [hh] at h1'; simp only [IsHighestIn] at h1' ⊢
          intro p hp hvp; exact h1' p hp ((hiff1 p hp).mpr hvp)
        | some q =>
          have h1' := h1.1; rw [hh] at h1'; simp only [IsHighestIn] at h1' ⊢
          exact ⟨h1'.1, (hiff1 q h1'.1).mp h1'.2.1,
            fun p hp hvp => h1'.2.2 p hp ((hiff1 p hp).mpr hvp)⟩
      · cases hh : (subOut[j]'(by omega)).2 with
        | none =>
          have h2' := h1.2; rw [hh] at h2'; simp only [IsHighestIn] at h2' ⊢
          intro p hp hvp; exact h2' p hp ((hiff2 p hp).mpr hvp)
        | some q =>
          have h2' := h1.2; rw [hh] at h2'; simp only [IsHighestIn] at h2' ⊢
          exact ⟨h2'.1, (hiff2 q h2'.1).mp h2'.2.1,
            fun p hp hvp => h2'.2.2 p hp ((hiff2 p hp).mpr hvp)⟩

/-! ### Exact `d_2` Minimum Selection Primitive (`TimeM ℕ`) -/

/-- Selects a point from `cs` minimizing `d2 q ·` (breaking ties by first occurrence), returning
`none` iff `cs = []`, in `cs.length` ticks (charging unit cost per `d_2` comparison in the
Word-RAM model of `main.tex:828-830`). -/
noncomputable def pickMinD2M {D : ℕ} (q : DiscPoint D) :
    List (DiscPoint D) → TimeM ℕ (Option (DiscPoint D))
  | [] => pure none
  | c :: cs => do
    TimeM.tick 1
    let ob ← pickMinD2M q cs
    match ob with
    | none => pure (some c)
    | some b => if d2 q c ≤ d2 q b then pure (some c) else pure (some b)

theorem pickMinD2M_time {D : ℕ} (q : DiscPoint D) (cs : List (DiscPoint D)) :
    (pickMinD2M q cs).time = cs.length := by
  induction cs with
  | nil => simp [pickMinD2M]
  | cons c cs ih =>
    simp only [pickMinD2M, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    cases (pickMinD2M q cs).ret with
    | none => simp [ih]; omega
    | some b => dsimp only; split_ifs <;> simp [ih] <;> omega

theorem pickMinD2M_none_iff {D : ℕ} (q : DiscPoint D) (cs : List (DiscPoint D)) :
    (pickMinD2M q cs).ret = none ↔ cs = [] := by
  cases cs with
  | nil => simp [pickMinD2M]
  | cons c cs =>
    simp only [pickMinD2M, TimeM.ret_bind, reduceCtorEq, iff_false]
    cases (pickMinD2M q cs).ret with
    | none => simp
    | some b => dsimp only; split_ifs <;> simp

theorem pickMinD2M_some_spec {D : ℕ} {q : DiscPoint D} {cs : List (DiscPoint D)}
    {r : DiscPoint D} (h : (pickMinD2M q cs).ret = some r) :
    r ∈ cs ∧ ∀ c ∈ cs, d2 q r ≤ d2 q c := by
  induction cs generalizing r with
  | nil => simp [pickMinD2M] at h
  | cons c cs ih =>
    simp only [pickMinD2M, TimeM.ret_bind] at h
    cases hob : (pickMinD2M q cs).ret with
    | none =>
      rw [hob] at h
      simp only [TimeM.ret_pure, Option.some.injEq] at h
      have hcs : cs = [] := (pickMinD2M_none_iff q cs).mp hob
      subst h hcs
      exact ⟨List.mem_cons_self .., fun x hx => by
        rw [List.mem_singleton.mp hx]⟩
    | some b =>
      rw [hob] at h
      obtain ⟨hb_mem, hb_min⟩ := ih hob
      dsimp only at h
      split_ifs at h with hle
      · simp only [TimeM.ret_pure, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_self .., fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_refl _
        · exact hle.trans (hb_min x hx')
      · simp only [TimeM.ret_pure, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_of_mem _ hb_mem, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hb_min x hx'

theorem pickMinD2M_of_nonempty {D : ℕ} (q : DiscPoint D) {cs : List (DiscPoint D)}
    (hne : cs ≠ []) :
    ∃ r, (pickMinD2M q cs).ret = some r ∧ r ∈ cs ∧ ∀ c ∈ cs, d2 q r ≤ d2 q c := by
  cases h : (pickMinD2M q cs).ret with
  | none => exact absurd ((pickMinD2M_none_iff q cs).mp h) hne
  | some r => exact ⟨r, rfl, pickMinD2M_some_spec h⟩

end Papers.arxiv_2402_14604

