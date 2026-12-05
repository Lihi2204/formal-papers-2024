module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17814.DAWGSpec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# DAWG Suffix Links, Amortized Edge-Jump Counterexample & Failure-Link Simulation

This module builds on `DAWGSpec` to establish the suffix-link theory of `DAWG(𝒮)` used by the
online DAWG update and dynamic APSP algorithm (Sections 3.3 and 5.1 of `arXiv:2407.17814`,
`main.tex:497–554, 766–836`):

## Main definitions

* `dawgSlink`: suffix link `slink(v) = [short(v).tail]_𝒮`.
* `dawgSlinkChain`: suffix-link path from `v` to `endPos S []`.

## Main results

* `dawg_update_worst_case_edge_jump_counterexample`: edge-jump counterexample
  (`main.tex:548–554`), showing a single length-1 insertion can increase `|E(DAWG)|` by
  `m = σ - 2`, so `O(|S_i| log σ)` is amortized rather than worst-case per insertion.
* `dawgSlink_long_length`: `|Long(slink(v))| + 1 = |short(v)|` for every non-root vertex `v`.
* `dawgSlink_edge_length_le` & `dawgSlink2_edge_length_le`: Blumer et al. (1987) universal 1-step
  and 2-step suffix-link length bounds along every DAWG edge.
* `dawg_slink_simulates_flink`: walking `slink` from `[u]_𝒮` and filtering to trie nodes yields
  `(flinkChain S u).map (endPos S)` in exact decreasing-length order without NMA
  (`main.tex:766–776, 830–836`).
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick

/-! ## Section 1: Worst-Case Edge-Jump Counterexample (`main.tex:548–554`) -/

section Counterexample

private theorem list_finRange_succ (k : ℕ) :
    List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  by_cases hlt : i < k
  · rw [List.getElem_append_left (by simp [hlt])]; simp
  · rw [List.getElem_append_right (by simp; omega)]
    have hi : i = k := by simp at h1; omega
    subst hi
    simp only [List.getElem_finRange, List.length_map, List.length_finRange, Nat.sub_self,
      List.getElem_singleton]
    exact Fin.ext rfl

/-- **Counterexample (`main.tex:548–554`, Theorem 2 / Section 5)**:
Inserting a single length-1 string `[0]` into `{[1, 0, 2, 1, 0, 3, ..., 1, 0, m+1]}` over
alphabet `Fin (m + 2)` splits the node `[[1, 0]]` from `[[0]]`, creating `m` brand-new outgoing
edges from `[[0]]` labeled `2, ..., m + 1`. Consequently, `|E(DAWG)|` jumps by at least
`m = σ - 2` on a single length-1 insertion, proving that `O(|S_i| log σ)` is **amortized** rather
than worst-case per insertion. -/
theorem dawg_update_worst_case_edge_jump_counterexample (m : ℕ) (hm : 1 ≤ m) :
    let σ := m + 2
    let a : Fin σ := ⟨0, by omega⟩
    let b : Fin σ := ⟨1, by omega⟩
    let s₁ : List (Fin σ) :=
      ((List.finRange m).map fun r => [b, a, (⟨r.val + 2, by omega⟩ : Fin σ)]).flatten
    let s₂ : List (Fin σ) := [a]
    s₂.length = 1 ∧
    (dawgEdges [s₁]).card + m ≤ (dawgEdges [s₁, s₂]).card := by
  intro σ a b s₁ s₂
  refine ⟨rfl, ?_⟩
  let block : Fin m → List (Fin σ) := fun r => [b, a, ⟨r.val + 2, by omega⟩]
  let prefixBlocks (k : ℕ) (hk : k ≤ m) : List (Fin σ) :=
    (((List.finRange k).map fun r => block ⟨r.val, by omega⟩)).flatten
  have hpb_succ : ∀ k (hk : k + 1 ≤ m),
      prefixBlocks (k + 1) hk = prefixBlocks k (by omega) ++ [b, a, ⟨k + 2, by omega⟩] := by
    intro k hk
    unfold prefixBlocks
    rw [list_finRange_succ k, List.map_append, List.flatten_append]
    simp [List.map_map, Function.comp_def, block]
  have hpb_len : ∀ k (hk : k ≤ m), (prefixBlocks k hk).length = 3 * k := by
    intro k
    induction k with
    | zero => intro _; simp [prefixBlocks]
    | succ k ih =>
      intro hk
      rw [hpb_succ k hk, List.length_append, ih (by omega)]
      simp; omega
  have hpb_get : ∀ k (hk : k ≤ m) (idx : ℕ) (hidx : idx < (prefixBlocks k hk).length),
      (prefixBlocks k hk)[idx] =
        if idx % 3 = 0 then b
        else if idx % 3 = 1 then a
        else ⟨idx / 3 + 2, by have := hpb_len k hk; omega⟩ := by
    intro k
    induction k with
    | zero => intro hk idx hidx; simp [prefixBlocks] at hidx
    | succ k ih =>
      intro hk idx hidx
      have hlen_k : (prefixBlocks k (by omega)).length = 3 * k := hpb_len k (by omega)
      have hlen_sk : (prefixBlocks (k + 1) hk).length = 3 * (k + 1) := hpb_len (k + 1) hk
      simp only [hpb_succ k hk] at hidx ⊢
      by_cases hlt : idx < 3 * k
      · rw [List.getElem_append_left (by omega)]
        exact ih (by omega) idx (by omega)
      · rw [List.getElem_append_right (by omega)]
        have hrem : idx - 3 * k = 0 ∨ idx - 3 * k = 1 ∨ idx - 3 * k = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · have hm0 : idx % 3 = 0 := by omega
          simp [hlen_k, h0, hm0]
        · have hm1 : idx % 3 = 1 := by omega
          simp [hlen_k, h1, hm1]
        · have hm1 : idx % 3 = 2 := by omega
          have hdiv : idx / 3 = k := by omega
          simp [hlen_k, h2, hm1, hdiv]
  have hs1_pb : s₁ = prefixBlocks m le_rfl := by simp [s₁, prefixBlocks, block]
  have hs1_len : s₁.length = 3 * m := hs1_pb ▸ hpb_len m le_rfl
  have hs1_get : ∀ (idx : ℕ) (hidx : idx < s₁.length),
      s₁[idx] = if idx % 3 = 0 then b
                else if idx % 3 = 1 then a
                else ⟨idx / 3 + 2, by omega⟩ := by
    intro idx hidx
    have h := hpb_get m le_rfl idx (hs1_pb ▸ hidx)
    simpa only [← hs1_pb] using h
  -- Substring `[b, a, c_r]` occurs in `s₁` for every `r : Fin m`.
  have htriple_inf : ∀ (r : Fin m), [b, a, (⟨r.val + 2, by omega⟩ : Fin σ)] <:+: s₁ := by
    intro r
    refine ⟨s₁.take (3 * r.val), s₁.drop (3 * r.val + 3), ?_⟩
    have hmid : (s₁.take (3 * r.val + 3)).drop (3 * r.val) = [b, a, ⟨r.val + 2, by omega⟩] := by
      apply List.ext_getElem
      · simp [hs1_len]; omega
      · intro t ht1 ht2
        rw [List.getElem_drop, List.getElem_take]
        have hlt : 3 * r.val + t < s₁.length := by rw [hs1_len]; simp at ht2; omega
        rw [hs1_get (3 * r.val + t) hlt]
        have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht2; omega
        rcases ht3 with rfl | rfl | rfl
        · simp
        · have hm1 : (3 * r.val + 1) % 3 = 1 := by omega
          simp [hm1]
        · have hm2 : (3 * r.val + 2) % 3 = 2 := by omega
          have hdiv : (3 * r.val + 2) / 3 = r.val := by omega
          simp [hm2, hdiv]
    have h1 : s₁.take (3 * r.val) ++ (s₁.take (3 * r.val + 3)).drop (3 * r.val) =
        s₁.take (3 * r.val + 3) := by
      have : s₁.take (3 * r.val) = (s₁.take (3 * r.val + 3)).take (3 * r.val) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [this, List.take_append_drop]
    rw [← hmid, h1, List.take_append_drop]
  -- In `[s₁]`, every `[a]` is preceded by `b`, so `endPos [s₁] [a] = endPos [s₁] [b, a]`.
  have hep_ba : endPos [s₁] [a] = endPos [s₁] [b, a] := by
    apply Finset.Subset.antisymm
    · intro ⟨i, j⟩ hij
      obtain ⟨hi, hj, hsuf⟩ := mem_endPos_iff.mp hij
      dsimp only at hi hj hsuf
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.getElem_cons_zero] at hj hsuf
      have hj1 : 1 ≤ j := by
        have h := hsuf.length_le; rw [List.length_take, Nat.min_eq_left hj] at h; simp at h; omega
      have htk_j : s₁.take j = s₁.take (j - 1) ++ [s₁[j - 1]'(by omega)] := by
        have h1 := List.take_succ_eq_append_getElem (l := s₁) (i := j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at h1; exact h1
      have hlast : s₁[j - 1]'(by omega) = a := by
        rcases hsuf with ⟨p, hp⟩
        rw [htk_j] at hp
        exact (List.singleton_inj.mp (List.append_inj_right' hp rfl)).symm
      have hlast_eq := hlast
      rw [hs1_get (j - 1) (by omega)] at hlast
      have hmod : (j - 1) % 3 = 1 := by
        split_ifs at hlast with h0 h1
        · have : (1 : ℕ) = 0 := congrArg Fin.val hlast; omega
        · exact h1
        · have : (j - 1) / 3 + 2 = 0 := congrArg Fin.val hlast; omega
      have hj2 : 2 ≤ j := by omega
      have hprev : s₁[j - 2]'(by omega) = b := by
        rw [hs1_get (j - 2) (by omega)]
        have h0 : (j - 2) % 3 = 0 := by omega
        simp [h0]
      have htk_j1 : s₁.take (j - 1) = s₁.take (j - 2) ++ [s₁[j - 2]'(by omega)] := by
        have h1 := List.take_succ_eq_append_getElem (l := s₁) (i := j - 2) (by omega)
        rw [show j - 2 + 1 = j - 1 by omega] at h1; exact h1
      refine mem_endPos_iff.mpr ⟨hi, by simpa using hj, ?_⟩
      dsimp only
      simp only [List.getElem_cons_zero]
      refine ⟨s₁.take (j - 2), ?_⟩
      rw [htk_j, htk_j1, hprev, hlast_eq, List.append_assoc]
      rfl
    · exact endPos_subset_of_suffix ⟨[b], rfl⟩
  -- Projection from `[s₁, s₂]` positions to `[s₁]` positions preserves `endPos`.
  have hproj_ep : ∀ w : List (Fin σ),
      (endPos [s₁, s₂] w).filter (fun p => p.1 = 0) = endPos [s₁] w := by
    intro w
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, mem_endPos_iff]
    constructor
    · rintro ⟨⟨hi, hj, hsuf⟩, rfl⟩
      exact ⟨by simp, by simpa using hj, by simpa using hsuf⟩
    · rintro ⟨hi, hj, hsuf⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact ⟨⟨by simp, by simpa using hj, by simpa using hsuf⟩, rfl⟩
  let proj : Finset (ℕ × ℕ) × Fin σ × Finset (ℕ × ℕ) →
      Finset (ℕ × ℕ) × Fin σ × Finset (ℕ × ℕ) :=
    fun e => (e.1.filter (fun p => p.1 = 0), e.2.1, e.2.2.filter (fun p => p.1 = 0))
  let E_old := (dawgEdges [s₁, s₂]).filter fun e => e.1 ≠ endPos [s₁, s₂] [a]
  let mkNewEdge : Fin m → Finset (ℕ × ℕ) × Fin σ × Finset (ℕ × ℕ) := fun r =>
    (endPos [s₁, s₂] [a], ⟨r.val + 2, by omega⟩, endPos [s₁, s₂] [a, ⟨r.val + 2, by omega⟩])
  let E_new : Finset (Finset (ℕ × ℕ) × Fin σ × Finset (ℕ × ℕ)) :=
    (Finset.univ : Finset (Fin m)).image mkNewEdge
  have hdisj : Disjoint E_old E_new := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hne : e.1 ≠ endPos [s₁, s₂] [a] := (Finset.mem_filter.mp he1).2
    rcases Finset.mem_image.mp he2 with ⟨r, _, rfl⟩
    exact hne rfl
  have hE_new_sub : E_new ⊆ dawgEdges [s₁, s₂] := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
    have ha_sub : IsSubstr [s₁, s₂] [a] :=
      isSubstr_of_infix (s := s₂) (by simp) List.infix_rfl
    have hsub : [a, (⟨r.val + 2, by omega⟩ : Fin σ)] <:+:
        [b, a, ⟨r.val + 2, by omega⟩] := ⟨[b], [], by simp⟩
    have hac_sub : IsSubstr [s₁, s₂] [a, ⟨r.val + 2, by omega⟩] :=
      isSubstr_of_infix (by simp) (hsub.trans (htriple_inf r))
    exact mem_dawgEdges_iff.mpr ⟨[a], ha_sub, hac_sub, rfl, rfl⟩
  have hE_new_card : E_new.card = m := by
    have hinj : Function.Injective mkNewEdge := by
      intro r₁ r₂ hEq
      have hchr : (⟨r₁.val + 2, by omega⟩ : Fin σ) = ⟨r₂.val + 2, by omega⟩ :=
        (Prod.mk.inj (Prod.mk.inj hEq).2).1
      have hval := congrArg Fin.val hchr
      simp only at hval
      exact Fin.ext (by omega)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hE_old_surj : dawgEdges [s₁] ⊆ E_old.image proj := by
    intro ⟨u, d, v⟩ he
    obtain ⟨x, hx, hxd, rfl, rfl⟩ := mem_dawgEdges_iff.mp he
    set L := dawgLong [s₁] x
    have hL_cls : IsSubstr [s₁] L ∧ endPos [s₁] L = endPos [s₁] x :=
      mem_dawgClass_iff.mp (dawgLong_mem_class hx)
    have hL_sub1 : IsSubstr [s₁] L := hL_cls.1
    have hL_ep1 : endPos [s₁] L = endPos [s₁] x := hL_cls.2
    have hLd_ep1 : endPos [s₁] (L ++ [d]) = endPos [s₁] (x ++ [d]) :=
      endPos_append_singleton_eq hL_ep1 d
    have hLd_sub1 : IsSubstr [s₁] (L ++ [d]) :=
      (endPos_nonempty_iff (by simp)).mp (hLd_ep1.symm ▸ (endPos_nonempty_iff (by simp)).mpr hxd)
    have lift_sub : ∀ w, IsSubstr [s₁] w → IsSubstr [s₁, s₂] w := by
      intro w hw
      rcases isSubstr_iff.mp hw with rfl | ⟨s, hs, hinf⟩
      · exact isSubstr_nil _
      · simp only [List.mem_singleton] at hs
        exact isSubstr_of_infix (by simp [hs]) hinf
    have hL_ne_a : endPos [s₁, s₂] L ≠ endPos [s₁, s₂] [a] := by
      intro hEq
      by_cases hL0 : L = []
      · rw [hL0] at hEq
        have h0 : (1, 0) ∈ endPos [s₁, s₂] [] :=
          mem_endPos_iff.mpr ⟨by simp, Nat.zero_le _, List.nil_suffix⟩
        rw [hEq] at h0
        obtain ⟨_, _, hsuf⟩ := mem_endPos_iff.mp h0
        simp at hsuf
      · have h11 : (1, 1) ∈ endPos [s₁, s₂] [a] :=
          mem_endPos_iff.mpr ⟨by simp, by simp [s₂], by simp [s₂]⟩
        rw [← hEq] at h11
        obtain ⟨_, _, hsuf⟩ := mem_endPos_iff.mp h11
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, s₂, List.take_succ_cons,
          List.take_zero] at hsuf
        have hL_eq_a : L = [a] := by
          rcases hsuf with ⟨p, hp⟩
          have hlen := congrArg List.length hp
          have hLp : 0 < L.length := List.length_pos_of_ne_nil hL0
          simp only [List.length_append, List.length_singleton] at hlen
          have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hp0; simpa using hp
        have hinf1 : [b, a] <:+: [b, a, (⟨2, by omega⟩ : Fin σ)] := ⟨[], [⟨2, by omega⟩], rfl⟩
        have hba_sub : IsSubstr [s₁] [b, a] :=
          isSubstr_of_infix (List.mem_singleton_self _) (hinf1.trans (htriple_inf ⟨0, by omega⟩))
        have hle := length_le_dawgLong hba_sub (hep_ba.symm.trans (hL_eq_a ▸ hL_ep1))
        change [b, a].length ≤ L.length at hle
        rw [hL_eq_a] at hle
        simp at hle
    have hmem_old : (endPos [s₁, s₂] L, d, endPos [s₁, s₂] (L ++ [d])) ∈ E_old := by
      refine Finset.mem_filter.mpr ⟨mem_dawgEdges_iff.mpr
        ⟨L, lift_sub L hL_sub1, lift_sub _ hLd_sub1, rfl, rfl⟩, hL_ne_a⟩
    refine Finset.mem_image.mpr ⟨_, hmem_old, ?_⟩
    simp [proj, hproj_ep, hL_ep1, hLd_ep1]
  have h1 : (dawgEdges [s₁]).card ≤ E_old.card :=
    (Finset.card_le_card hE_old_surj).trans Finset.card_image_le
  have h2 : E_old.card + E_new.card ≤ (dawgEdges [s₁, s₂]).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hE_new_sub)
  omega

end Counterexample

/-! ## Section 2: DAWG Suffix Links, Potential Lemmas, and Failure-Link Simulation -/

section DAWGSlinkTheory

variable {α : Type*} [DecidableEq α]

/-- DAWG suffix link `slink(v) = [short(v).tail]_𝒮` (`main.tex:497–501, 527`);
at the root `endPos S []`, `slink` maps to `endPos S []`. -/
noncomputable def dawgSlink (S : List (List α)) (v : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  endPos S (dawgShortOf S v).tail

/-- Semantic characterization of `dawgSlink` across module boundaries. -/
theorem dawgSlink_eq (S : List (List α)) (v : Finset (ℕ × ℕ)) :
    dawgSlink S v = endPos S (dawgShortOf S v).tail := by rfl

theorem dawgSlink_root {S : List (List α)} :
    dawgSlink S (endPos S []) = endPos S [] := by
  have hsh0 : dawgShort S [] = [] := by
    have hle := dawgShort_length_le (S := S) (w := []) (u := []) (isSubstr_nil S) rfl
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
  simp [dawgSlink, dawgShortOf_endPos (isSubstr_nil S), hsh0]

/-- Fundamental Blumer et al. (1985) suffix-link length identity:
for every non-root DAWG node `v ∈ dawgNodes S`, `|Long(slink(v))| + 1 = |short(v)|`. -/
theorem dawgSlink_long_length {S : List (List α)} (hS : S ≠ []) {v : Finset (ℕ × ℕ)}
    (hv : v ∈ dawgNodes S) (hne : v ≠ endPos S []) :
    dawgSlink S v ∈ dawgNodes S ∧
    (dawgLongOf S (dawgSlink S v)).length + 1 = (dawgShortOf S v).length := by
  rcases mem_dawgNodes_iff.mp hv with ⟨w, hw_sub, rfl⟩
  rw [dawgShortOf_endPos hw_sub]
  set sh := dawgShort S w
  have hsh_cls : IsSubstr S sh ∧ endPos S sh = endPos S w :=
    mem_dawgClass_iff.mp (dawgShort_mem_class hw_sub)
  have hsh_ne : sh ≠ [] := fun h0 => hne (by rw [← hsh_cls.2, h0])
  have htail_suf : sh.tail <:+ sh := by
    cases hsh : sh with
    | nil => exact absurd hsh hsh_ne
    | cons a t => exact ⟨[a], rfl⟩
  have htail_sub : IsSubstr S sh.tail := by
    rcases isSubstr_iff.mp hsh_cls.1 with h0 | ⟨s, hs, hinf⟩
    · exact absurd h0 hsh_ne
    · exact isSubstr_of_infix hs (htail_suf.isInfix.trans hinf)
  have hmem_slink : dawgSlink S (endPos S w) ∈ dawgNodes S := by
    rw [dawgSlink, dawgShortOf_endPos hw_sub]
    exact mem_dawgNodes_iff.mpr ⟨sh.tail, htail_sub, rfl⟩
  refine ⟨hmem_slink, ?_⟩
  rw [dawgSlink, dawgShortOf_endPos hw_sub, dawgLongOf_endPos htail_sub]
  have hge : sh.tail.length ≤ (dawgLong S sh.tail).length :=
    length_le_dawgLong htail_sub rfl
  have hlen_tail : sh.tail.length + 1 = sh.length := by
    cases hsh : sh with
    | nil => exact absurd hsh hsh_ne
    | cons a t => simp
  have hlt : (dawgLong S sh.tail).length < sh.length := by
    by_contra hnot
    push Not at hnot
    have hL_cls := mem_dawgClass_iff.mp (dawgLong_mem_class htail_sub)
    obtain ⟨p, hp⟩ := (endPos_nonempty_iff hS).mpr hsh_cls.1
    have hp_L : p ∈ endPos S (dawgLong S sh.tail) :=
      hL_cls.2.symm ▸ endPos_subset_of_suffix htail_suf hp
    have hsh_suf_L : sh <:+ dawgLong S sh.tail := by
      rcases suffix_or_suffix_of_mem_endPos hp hp_L with h1 | h2
      · exact h1
      · have hEq := h2.eq_of_length (Nat.le_antisymm h2.length_le hnot)
        exact ⟨[], by simpa using hEq.symm⟩
    have heq_ep : endPos S sh.tail = endPos S w := by
      apply Finset.Subset.antisymm
      · intro q hq
        rw [← hL_cls.2] at hq
        have hq' := endPos_subset_of_suffix hsh_suf_L hq
        rwa [hsh_cls.2] at hq'
      · intro q hq
        rw [← hsh_cls.2] at hq
        exact endPos_subset_of_suffix htail_suf hq
    have hmin : sh.length ≤ sh.tail.length := dawgShort_length_le htail_sub heq_ep
    omega
  omega

/-- Every proper suffix `y <:+ w` with `endPos S y ≠ endPos S w` is a suffix of
`Long(slink([w]_𝒮))`. -/
theorem suffix_dawgLong_slink_of_ne {S : List (List α)} (hS : S ≠ []) {w y : List α}
    (hw : IsSubstr S w) (hyw : y <:+ w) (hne : endPos S y ≠ endPos S w) :
    y <:+ dawgLongOf S (dawgSlink S (endPos S w)) := by
  set sh := dawgShort S w
  have hsh_cls : IsSubstr S sh ∧ endPos S sh = endPos S w :=
    mem_dawgClass_iff.mp (dawgShort_mem_class hw)
  have hsh_ne : sh ≠ [] := by
    intro h0
    have hroot : endPos S w = endPos S [] := by rw [← hsh_cls.2, h0]
    have hsub1 : endPos S w ⊆ endPos S y := endPos_subset_of_suffix hyw
    have hsub2 : endPos S y ⊆ endPos S [] := endPos_subset_of_suffix List.nil_suffix
    exact hne (Finset.Subset.antisymm (hsub2.trans (by rw [hroot])) hsub1)
  have hsh_suf_w : sh <:+ w := by
    obtain ⟨p, hp⟩ := (endPos_nonempty_iff hS).mpr hw
    have hp_sh : p ∈ endPos S sh := hsh_cls.2.symm ▸ hp
    rcases suffix_or_suffix_of_mem_endPos hp_sh hp with h1 | h2
    · exact h1
    · have hmin : sh.length ≤ w.length := dawgShort_length_le hw rfl
      exact (h2.eq_of_length (Nat.le_antisymm h2.length_le hmin)) ▸ List.suffix_rfl
  have hy_lt_sh : y.length < sh.length := by
    by_contra hnot
    push Not at hnot
    obtain ⟨p, hp⟩ := (endPos_nonempty_iff hS).mpr hw
    have hp_y : p ∈ endPos S y := endPos_subset_of_suffix hyw hp
    have hp_sh : p ∈ endPos S sh := hsh_cls.2.symm ▸ hp
    have hsh_suf_y : sh <:+ y := by
      rcases suffix_or_suffix_of_mem_endPos hp_sh hp_y with h1 | h2
      · exact h1
      · exact (h2.eq_of_length (Nat.le_antisymm h2.length_le hnot)) ▸ List.suffix_rfl
    have heq : endPos S y = endPos S w := by
      apply Finset.Subset.antisymm
      · intro q hq
        rw [← hsh_cls.2]
        exact endPos_subset_of_suffix hsh_suf_y hq
      · exact endPos_subset_of_suffix hyw
    exact hne heq
  have htail_suf : sh.tail <:+ sh := by
    cases hsh : sh with
    | nil => exact absurd hsh hsh_ne
    | cons a t => exact ⟨[a], rfl⟩
  have hlen_t : sh.tail.length + 1 = sh.length := by
    cases hsh : sh with
    | nil => exact absurd hsh hsh_ne
    | cons a t => simp
  have hy_suf_tail : y <:+ sh.tail := by
    obtain ⟨p, hp⟩ := (endPos_nonempty_iff hS).mpr hw
    have hp_y : p ∈ endPos S y := endPos_subset_of_suffix hyw hp
    have hp_t : p ∈ endPos S sh.tail :=
      endPos_subset_of_suffix (htail_suf.trans hsh_suf_w) hp
    rcases suffix_or_suffix_of_mem_endPos hp_y hp_t with h1 | h2
    · exact h1
    · exact (h2.eq_of_length (Nat.le_antisymm h2.length_le (by omega))) ▸ List.suffix_rfl
  have htail_sub : IsSubstr S sh.tail := by
    rcases isSubstr_iff.mp hsh_cls.1 with h0 | ⟨s, hs, hinf⟩
    · exact absurd h0 hsh_ne
    · exact isSubstr_of_infix hs (htail_suf.isInfix.trans hinf)
  rw [dawgSlink, dawgShortOf_endPos hw, dawgLongOf_endPos htail_sub]
  have hLt_cls := mem_dawgClass_iff.mp (dawgLong_mem_class htail_sub)
  have htail_suf_L : sh.tail <:+ dawgLong S sh.tail := by
    obtain ⟨p, hp⟩ := (endPos_nonempty_iff hS).mpr htail_sub
    have hpL : p ∈ endPos S (dawgLong S sh.tail) := hLt_cls.2.symm ▸ hp
    rcases suffix_or_suffix_of_mem_endPos hp hpL with h1 | h2
    · exact h1
    · have hle := length_le_dawgLong htail_sub rfl
      have hEq := h2.eq_of_length (Nat.le_antisymm h2.length_le hle)
      exact ⟨[], by simpa using hEq.symm⟩
  exact hy_suf_tail.trans htail_suf_L

/-- `Long(slink(v))` is always a suffix of `Long(v)` (and strictly shorter when `v ≠ root`). -/
theorem dawgLong_slink_suffix {S : List (List α)} (hS : S ≠ []) {v : Finset (ℕ × ℕ)}
    (hv : v ∈ dawgNodes S) :
    dawgLongOf S (dawgSlink S v) <:+ dawgLongOf S v := by
  rcases mem_dawgNodes_iff.mp hv with ⟨w, hw_sub, rfl⟩
  by_cases hroot : endPos S w = endPos S []
  · rw [hroot, dawgSlink_root]
  · have hlen_info := dawgSlink_long_length hS hv hroot
    rcases mem_dawgNodes_iff.mp hlen_info.1 with ⟨z, hz_sub, hz_eq⟩
    have hL_w := mem_dawgClass_iff.mp (dawgLong_mem_class hw_sub)
    have hL_z := mem_dawgClass_iff.mp (dawgLong_mem_class hz_sub)
    obtain ⟨p, hp⟩ := (endPos_nonempty_iff hS).mpr hw_sub
    have hsh_cls := mem_dawgClass_iff.mp (dawgShort_mem_class hw_sub)
    have hsh_ne : dawgShort S w ≠ [] := fun h0 => hroot (by rw [← hsh_cls.2, h0])
    have htail_suf : (dawgShort S w).tail <:+ dawgShort S w := by
      cases hsh : dawgShort S w with
      | nil => exact absurd hsh hsh_ne
      | cons a t => exact ⟨[a], rfl⟩
    have hp_slink : p ∈ dawgSlink S (endPos S w) := by
      rw [dawgSlink, dawgShortOf_endPos hw_sub]
      exact endPos_subset_of_suffix htail_suf (hsh_cls.2.symm ▸ hp)
    have hp_Lw : p ∈ endPos S (dawgLongOf S (endPos S w)) := by
      rw [dawgLongOf_endPos hw_sub, hL_w.2]; exact hp
    have hp_Ls : p ∈ endPos S (dawgLongOf S (dawgSlink S (endPos S w))) := by
      rw [← hz_eq, dawgLongOf_endPos hz_sub, hL_z.2, hz_eq]; exact hp_slink
    have hsh_le_L : (dawgShortOf S (endPos S w)).length ≤ (dawgLongOf S (endPos S w)).length := by
      rw [dawgShortOf_endPos hw_sub, dawgLongOf_endPos hw_sub]
      exact dawgShort_length_le hL_w.1 hL_w.2
    rcases suffix_or_suffix_of_mem_endPos hp_Ls hp_Lw with h1 | h2
    · exact h1
    · have hle := h2.length_le; omega

/-- **Universal 1-step suffix-link inequality (Blumer et al. 1987)**:
for any edge `(v, a, q) ∈ dawgEdges S`, `|Long(slink(q))| ≤ |Long(slink(v))| + 1`. -/
theorem dawgSlink_edge_length_le {S : List (List α)} (hS : S ≠ []) {v q : Finset (ℕ × ℕ)} {a : α}
    (he : (v, a, q) ∈ dawgEdges S) :
    (dawgLongOf S (dawgSlink S q)).length ≤ (dawgLongOf S (dawgSlink S v)).length + 1 := by
  obtain ⟨x, hx, hxa, rfl, rfl⟩ := mem_dawgEdges_iff.mp he
  have hq_mem : endPos S (x ++ [a]) ∈ dawgNodes S := mem_dawgNodes_iff.mpr ⟨x ++ [a], hxa, rfl⟩
  have hq_ne : endPos S (x ++ [a]) ≠ endPos S [] := by
    intro hEq
    have hlen := dawgEdge_length_le he
    rw [hEq, dawgLongOf_endPos (isSubstr_nil S), dawgLong_nil hS] at hlen
    simp at hlen
  have hq_slink := (dawgSlink_long_length hS hq_mem hq_ne).2
  have hsh_v := mem_dawgClass_iff.mp (dawgShort_mem_class hx)
  have hsh_va_ep : endPos S (dawgShort S x ++ [a]) = endPos S (x ++ [a]) :=
    endPos_append_singleton_eq hsh_v.2 a
  have hsh_va_sub : IsSubstr S (dawgShort S x ++ [a]) :=
    (endPos_nonempty_iff hS).mp (hsh_va_ep.symm ▸ (endPos_nonempty_iff hS).mpr hxa)
  have hsh_q_le : (dawgShortOf S (endPos S (x ++ [a]))).length ≤ (dawgShort S x).length + 1 := by
    rw [dawgShortOf_endPos hxa]
    simpa using dawgShort_length_le hsh_va_sub hsh_va_ep
  by_cases hv_root : endPos S x = endPos S []
  · have hsh_v0 : dawgShort S x = [] := by
      have hle := dawgShort_length_le (S := S) (w := x) (u := []) (isSubstr_nil S) hv_root.symm
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    rw [hsh_v0] at hsh_q_le
    simp only [List.length_nil, zero_add] at hsh_q_le
    omega
  · have hv_mem : endPos S x ∈ dawgNodes S := mem_dawgNodes_iff.mpr ⟨x, hx, rfl⟩
    have hv_slink := (dawgSlink_long_length hS hv_mem hv_root).2
    rw [dawgShortOf_endPos hx] at hv_slink
    omega

/-- **Universal 2-step suffix-link potential inequality (Blumer et al. 1987)**:
for any edge `(v, a, q) ∈ dawgEdges S`, `|Long(slink²(q))| ≤ |Long(slink²(v))| + 1`. -/
theorem dawgSlink2_edge_length_le {S : List (List α)} (hS : S ≠ []) {v q : Finset (ℕ × ℕ)} {a : α}
    (he : (v, a, q) ∈ dawgEdges S) :
    (dawgLongOf S (dawgSlink S (dawgSlink S q))).length ≤
      (dawgLongOf S (dawgSlink S (dawgSlink S v))).length + 1 := by
  have h1 := dawgSlink_edge_length_le hS he
  obtain ⟨x, hx, hxa, rfl, rfl⟩ := mem_dawgEdges_iff.mp he
  have hq_mem : endPos S (x ++ [a]) ∈ dawgNodes S := mem_dawgNodes_iff.mpr ⟨x ++ [a], hxa, rfl⟩
  have hq_ne : endPos S (x ++ [a]) ≠ endPos S [] := by
    intro hEq
    have hlen := dawgEdge_length_le he
    rw [hEq, dawgLongOf_endPos (isSubstr_nil S), dawgLong_nil hS] at hlen
    simp at hlen
  have hsq_mem : dawgSlink S (endPos S (x ++ [a])) ∈ dawgNodes S :=
    (dawgSlink_long_length hS hq_mem hq_ne).1
  by_cases hsq_root : dawgSlink S (endPos S (x ++ [a])) = endPos S []
  · rw [hsq_root, dawgSlink_root, dawgLongOf_endPos (isSubstr_nil S), dawgLong_nil hS]
    simp
  · set sq := dawgSlink S (endPos S (x ++ [a]))
    set sv := dawgSlink S (endPos S x)
    have hLsq_ne : dawgLongOf S sq ≠ [] := by
      intro h0
      rcases mem_dawgNodes_iff.mp hsq_mem with ⟨z, hz_sub, hz_eq⟩
      rw [← hz_eq, dawgLongOf_endPos hz_sub] at h0
      have hLz := mem_dawgClass_iff.mp (dawgLong_mem_class hz_sub)
      rw [h0] at hLz
      exact hsq_root (hz_eq.symm.trans hLz.2.symm)
    have hLsq_suf_Lq : dawgLongOf S sq <:+ dawgLongOf S (endPos S (x ++ [a])) :=
      dawgLong_slink_suffix hS hq_mem
    have hLq_end : ∃ pre, dawgLongOf S (endPos S (x ++ [a])) = pre ++ [a] := by
      have hLq := mem_dawgClass_iff.mp (dawgLong_mem_class hxa)
      obtain ⟨p, hp⟩ := (endPos_nonempty_iff hS).mpr hxa
      have hpL : p ∈ endPos S (dawgLong S (x ++ [a])) := hLq.2.symm ▸ hp
      have hlen_ge := length_le_dawgLong hxa rfl
      rcases suffix_or_suffix_of_mem_endPos hp hpL with h1s | h2s
      · rcases h1s with ⟨pre, hpre⟩
        rw [dawgLongOf_endPos hxa]
        exact ⟨pre ++ x, by simpa [List.append_assoc] using hpre.symm⟩
      · have hEq := h2s.eq_of_length (Nat.le_antisymm h2s.length_le hlen_ge)
        rw [dawgLongOf_endPos hxa]
        exact ⟨x, hEq⟩
    have hLsq_snoc : ∃ y, dawgLongOf S sq = y ++ [a] := by
      have hdl := List.dropLast_append_getLast hLsq_ne
      rcases hLsq_suf_Lq with ⟨p, hp⟩
      rcases hLq_end with ⟨pre, hpre⟩
      rw [← hdl, ← List.append_assoc, hpre] at hp
      have hch : (dawgLongOf S sq).getLast hLsq_ne = a :=
        List.singleton_inj.mp (List.append_inj_right' hp rfl)
      exact ⟨(dawgLongOf S sq).dropLast, by rw [← hch, hdl]⟩
    rcases hLsq_snoc with ⟨y, hy_eq⟩
    have hy_len : y.length ≤ (dawgLongOf S sv).length := by
      have := congrArg List.length hy_eq
      simp only [List.length_append, List.length_singleton] at this
      omega
    have hy_suf_Lsv : y <:+ dawgLongOf S sv := by
      have hLsv_suf_Lv : dawgLongOf S sv <:+ dawgLongOf S (endPos S x) :=
        dawgLong_slink_suffix hS (mem_dawgNodes_iff.mpr ⟨x, hx, rfl⟩)
      have hLsv_a_suf : dawgLongOf S sv ++ [a] <:+ dawgLongOf S (endPos S x) ++ [a] := by
        rcases hLsv_suf_Lv with ⟨p, hp⟩
        exact ⟨p, by rw [← List.append_assoc, hp]⟩
      have hLv_a_ep : endPos S (dawgLongOf S (endPos S x) ++ [a]) = endPos S (x ++ [a]) := by
        rw [dawgLongOf_endPos hx]
        exact endPos_append_singleton_eq (mem_dawgClass_iff.mp (dawgLong_mem_class hx)).2 a
      obtain ⟨p, hp⟩ := (endPos_nonempty_iff hS).mpr hxa
      have hp_Lsv_a : p ∈ endPos S (dawgLongOf S sv ++ [a]) :=
        endPos_subset_of_suffix hLsv_a_suf (hLv_a_ep.symm ▸ hp)
      have hp_Lq : p ∈ endPos S (dawgLongOf S (endPos S (x ++ [a]))) := by
        rw [dawgLongOf_endPos hxa, (mem_dawgClass_iff.mp (dawgLong_mem_class hxa)).2]; exact hp
      have hp_ya : p ∈ endPos S (y ++ [a]) := by
        rw [← hy_eq]; exact endPos_subset_of_suffix hLsq_suf_Lq hp_Lq
      rcases suffix_or_suffix_of_mem_endPos hp_ya hp_Lsv_a with hya | hsva
      · rcases hya with ⟨pre, hpre⟩
        rw [← List.append_assoc] at hpre
        exact ⟨pre, List.append_inj_left' hpre rfl⟩
      · have hEq := hsva.eq_of_length (Nat.le_antisymm hsva.length_le (by simp; omega))
        have hy_eq_sv := List.append_inj_left' hEq rfl
        exact hy_eq_sv ▸ List.suffix_rfl
    have hLsq_ep : endPos S (y ++ [a]) = sq := by
      rw [← hy_eq]
      rcases mem_dawgNodes_iff.mp hsq_mem with ⟨z, hz_sub, hz_eq⟩
      rw [← hz_eq, dawgLongOf_endPos hz_sub]
      exact (mem_dawgClass_iff.mp (dawgLong_mem_class hz_sub)).2
    have hsq_sub : IsSubstr S (y ++ [a]) := by
      rw [← hy_eq]
      rcases mem_dawgNodes_iff.mp hsq_mem with ⟨z, hz_sub, hz_eq⟩
      rw [← hz_eq, dawgLongOf_endPos hz_sub]
      exact (mem_dawgClass_iff.mp (dawgLong_mem_class hz_sub)).1
    have hy_sub : IsSubstr S y := by
      rcases isSubstr_iff.mp hsq_sub with h0 | ⟨s, hs, hinf⟩
      · simp at h0
      · exact isSubstr_of_infix hs ((List.prefix_append y [a]).isInfix.trans hinf)
    by_cases hy_eq_sv : endPos S y = sv
    · have hedge : (sv, a, sq) ∈ dawgEdges S :=
        mem_dawgEdges_iff.mpr ⟨y, hy_sub, hsq_sub, hy_eq_sv, hLsq_ep⟩
      exact dawgSlink_edge_length_le hS hedge
    · have hsv_mem : sv ∈ dawgNodes S := by
        by_cases hv_root : endPos S x = endPos S []
        · have hsv_eq : sv = endPos S [] := by
            dsimp only [sv]; rw [hv_root, dawgSlink_root]
          rw [hsv_eq]
          exact mem_dawgNodes_iff.mpr ⟨[], isSubstr_nil S, rfl⟩
        · exact (dawgSlink_long_length hS (mem_dawgNodes_iff.mpr ⟨x, hx, rfl⟩) hv_root).1
      rcases mem_dawgNodes_iff.mp hsv_mem with ⟨u, hu_sub, hu_eq⟩
      have hLu := mem_dawgClass_iff.mp (dawgLong_mem_class hu_sub)
      have hLsv_eq : dawgLongOf S sv = dawgLong S u := by
        rw [← hu_eq, dawgLongOf_endPos hu_sub]
      have hy_ne_Lu : endPos S y ≠ endPos S (dawgLong S u) := by
        rw [hLu.2, hu_eq]; exact hy_eq_sv
      have hy_suf_ssv : y <:+ dawgLongOf S (dawgSlink S sv) := by
        have h := suffix_dawgLong_slink_of_ne hS hLu.1 (hLsv_eq ▸ hy_suf_Lsv) hy_ne_Lu
        rwa [hLu.2, hu_eq] at h
      have hssq_lt : (dawgLongOf S (dawgSlink S sq)).length < (dawgLongOf S sq).length := by
        have hlen := (dawgSlink_long_length hS hsq_mem hsq_root).2
        have hsh_le : (dawgShortOf S sq).length ≤ (dawgLongOf S sq).length := by
          rcases mem_dawgNodes_iff.mp hsq_mem with ⟨z, hz_sub, hz_eq⟩
          rw [← hz_eq, dawgShortOf_endPos hz_sub, dawgLongOf_endPos hz_sub]
          exact dawgShort_length_le
            (mem_dawgClass_iff.mp (dawgLong_mem_class hz_sub)).1
            (mem_dawgClass_iff.mp (dawgLong_mem_class hz_sub)).2
        omega
      have hy_le_ssv := hy_suf_ssv.length_le
      have hLsq_len : (dawgLongOf S sq).length = y.length + 1 := by
        simpa using congrArg List.length hy_eq
      omega

/-- Suffix-link chain `dawgSlinkChain S v` starting at `v` and ending at `endPos S []`,
terminating because `|Long(slink(v))| < |Long(v)|` for every non-root `v`. -/
@[expose] noncomputable def dawgSlinkChainAux (S : List (List α)) :
    ℕ → Finset (ℕ × ℕ) → List (Finset (ℕ × ℕ))
  | 0, v => [v]
  | fuel + 1, v =>
    if v = endPos S [] then [v]
    else v :: dawgSlinkChainAux S fuel (dawgSlink S v)

/-- Full DAWG suffix-link chain from `v` to `endPos S []`. -/
@[expose] noncomputable def dawgSlinkChain (S : List (List α)) (v : Finset (ℕ × ℕ)) :
    List (Finset (ℕ × ℕ)) :=
  dawgSlinkChainAux S (dawgLongOf S v).length v

theorem dawgSlinkChainAux_zero (S : List (List α)) (v : Finset (ℕ × ℕ)) :
    dawgSlinkChainAux S 0 v = [v] := rfl

theorem dawgSlinkChainAux_succ (S : List (List α)) (fuel : ℕ) (v : Finset (ℕ × ℕ)) :
    dawgSlinkChainAux S (fuel + 1) v =
      if v = endPos S [] then [v] else v :: dawgSlinkChainAux S fuel (dawgSlink S v) := rfl

theorem dawgSlinkChain_eq_aux (S : List (List α)) (v : Finset (ℕ × ℕ)) :
    dawgSlinkChain S v = dawgSlinkChainAux S (dawgLongOf S v).length v := rfl

/-- **Failure-link simulation without NMA (Section 5.1 & Remark, `main.tex:766–776, 830–836`)**:
for any `u ∈ Trie(𝒮)`, filtering `dawgSlinkChain S (endPos S u)` to nodes whose longest
representative lies in `Trie(𝒮)` yields **exactly** `(flinkChain S u).map (endPos S)` in the
same decreasing-length order, and the total chain length is at most `|u| + 1`. -/
theorem dawg_slink_simulates_flink {S : List (List α)} (hS : S ≠ []) {u : List α}
    (hu : IsNode S u) :
    (dawgSlinkChain S (endPos S u)).length ≤ u.length + 1 ∧
    ((dawgSlinkChain S (endPos S u)).filter fun v => decide (IsNode S (dawgLongOf S v))) =
      (flinkChain S u).map (endPos S) := by
  classical
  have haux_len : ∀ (fuel : ℕ) (v : Finset (ℕ × ℕ)),
      (dawgSlinkChainAux S fuel v).length ≤ fuel + 1 := by
    intro fuel
    induction fuel with
    | zero => intro v; simp [dawgSlinkChainAux]
    | succ fuel ih =>
      intro v
      unfold dawgSlinkChainAux
      split_ifs
      · simp
      · simp only [List.length_cons]
        have := ih (dawgSlink S v)
        omega
  have haux_irrel : ∀ (fuel₁ fuel₂ : ℕ) (v : Finset (ℕ × ℕ)),
      v ∈ dawgNodes S → (dawgLongOf S v).length ≤ fuel₁ → (dawgLongOf S v).length ≤ fuel₂ →
      dawgSlinkChainAux S fuel₁ v = dawgSlinkChainAux S fuel₂ v := by
    intro fuel₁
    induction fuel₁ with
    | zero =>
      intro fuel₂ v hv h1 h2
      have hroot : v = endPos S [] := by
        by_contra hne
        have hlen := (dawgSlink_long_length hS hv hne).2
        rcases mem_dawgNodes_iff.mp hv with ⟨w, hw_sub, rfl⟩
        have hsh_le : (dawgShortOf S (endPos S w)).length ≤ (dawgLongOf S (endPos S w)).length := by
          rw [dawgShortOf_endPos hw_sub, dawgLongOf_endPos hw_sub]
          exact dawgShort_length_le
            (mem_dawgClass_iff.mp (dawgLong_mem_class hw_sub)).1
            (mem_dawgClass_iff.mp (dawgLong_mem_class hw_sub)).2
        omega
      cases fuel₂ with
      | zero => rfl
      | succ f₂ => simp [dawgSlinkChainAux, hroot]
    | succ f₁ ih =>
      intro fuel₂ v hv h1 h2
      by_cases hroot : v = endPos S []
      · cases fuel₂ with
        | zero => simp [dawgSlinkChainAux, hroot]
        | succ f₂ => simp [dawgSlinkChainAux, hroot]
      · have hlen := dawgSlink_long_length hS hv hroot
        have hlt : (dawgLongOf S (dawgSlink S v)).length < (dawgLongOf S v).length := by
          rcases mem_dawgNodes_iff.mp hv with ⟨w, hw_sub, rfl⟩
          have hsh_le : (dawgShortOf S (endPos S w)).length ≤
              (dawgLongOf S (endPos S w)).length := by
            rw [dawgShortOf_endPos hw_sub, dawgLongOf_endPos hw_sub]
            exact dawgShort_length_le
              (mem_dawgClass_iff.mp (dawgLong_mem_class hw_sub)).1
              (mem_dawgClass_iff.mp (dawgLong_mem_class hw_sub)).2
          omega
        cases fuel₂ with
        | zero => omega
        | succ f₂ =>
          simp only [dawgSlinkChainAux, hroot, ↓reduceIte]
          congr 1
          exact ih f₂ (dawgSlink S v) hlen.1 (by omega) (by omega)
  have hfilter_gen : ∀ (n : ℕ) (v : Finset (ℕ × ℕ)) (u : List α),
      (dawgLongOf S v).length = n →
      v ∈ dawgNodes S → IsNode S u →
      u <:+ dawgLongOf S v →
      (∀ y, y <:+ dawgLongOf S v → IsNode S y → y.length ≤ u.length) →
      ((dawgSlinkChain S v).filter fun w => decide (IsNode S (dawgLongOf S w))) =
        (flinkChain S u).map (endPos S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v u hlen hv hu_node hu_suf hmax
      have hu_sub : IsSubstr S u := by
        rcases hu_node with rfl | ⟨s, hs, hpref⟩
        · exact isSubstr_nil S
        · exact isSubstr_of_infix hs hpref.isInfix
      have hu_long : dawgLong S u = u := by
        rcases hu_node with rfl | ⟨s, hs, hpref⟩
        · exact dawgLong_nil hS
        · exact (obs_LPT hS hs hpref).symm
      have hv_L_sub : IsSubstr S (dawgLongOf S v) := by
        rcases mem_dawgNodes_iff.mp hv with ⟨z, hz_sub, rfl⟩
        rw [dawgLongOf_endPos hz_sub]
        exact (mem_dawgClass_iff.mp (dawgLong_mem_class hz_sub)).1
      have hv_L_ep : endPos S (dawgLongOf S v) = v := by
        rcases mem_dawgNodes_iff.mp hv with ⟨z, hz_sub, rfl⟩
        rw [dawgLongOf_endPos hz_sub]
        exact (mem_dawgClass_iff.mp (dawgLong_mem_class hz_sub)).2
      by_cases hroot : v = endPos S []
      · have hLv0 : dawgLongOf S v = [] := by
          rw [hroot, dawgLongOf_endPos (isSubstr_nil S), dawgLong_nil hS]
        have hu0 : u = [] := List.suffix_nil.mp (hLv0 ▸ hu_suf)
        subst hu0
        rw [flinkChain_nil, List.map_singleton]
        unfold dawgSlinkChain
        rw [hLv0, List.length_nil, dawgSlinkChainAux]
        simp only [List.filter_cons, List.filter_nil, hroot]
        have hnode0 : IsNode S (dawgLongOf S (endPos S [])) := by
          rw [dawgLongOf_endPos (isSubstr_nil S), dawgLong_nil hS]
          exact isNode_nil S
        simp [hnode0]
      · have hstep := dawgSlink_long_length hS hv hroot
        have hlt : (dawgLongOf S (dawgSlink S v)).length < n := by
          rcases mem_dawgNodes_iff.mp hv with ⟨w, hw_sub, rfl⟩
          have hsh_le : (dawgShortOf S (endPos S w)).length ≤
              (dawgLongOf S (endPos S w)).length := by
            rw [dawgShortOf_endPos hw_sub, dawgLongOf_endPos hw_sub]
            exact dawgShort_length_le
              (mem_dawgClass_iff.mp (dawgLong_mem_class hw_sub)).1
              (mem_dawgClass_iff.mp (dawgLong_mem_class hw_sub)).2
          omega
        have hchain_eq : dawgSlinkChain S v = v :: dawgSlinkChain S (dawgSlink S v) := by
          unfold dawgSlinkChain
          rw [hlen]
          cases hn : n with
          | zero => omega
          | succ m =>
            simp only [dawgSlinkChainAux, hroot, ↓reduceIte]
            congr 1
            exact haux_irrel m (dawgLongOf S (dawgSlink S v)).length (dawgSlink S v)
              hstep.1 (by omega) le_rfl
        rw [hchain_eq, List.filter_cons]
        by_cases hv_trie : IsNode S (dawgLongOf S v)
        · have hu_eq_Lv : u = dawgLongOf S v :=
            hu_suf.eq_of_length (Nat.le_antisymm hu_suf.length_le (hmax _ List.suffix_rfl hv_trie))
          have hv_eq_u : v = endPos S u := by rw [hu_eq_Lv, hv_L_ep]
          have hu_ne : u ≠ [] := fun h0 => hroot (by rw [hv_eq_u, h0])
          simp only [decide_eq_true hv_trie, ↓reduceIte]
          set f := failure S u
          have hf_spec := (eq_failure_iff (P := S) (u := u) (v := f) hu_ne).mp rfl
          have hf_suf : f <:+ u := hf_spec.1
          have hf_lt_u : f.length < u.length := hf_spec.2.1
          have hf_node : IsNode S f := hf_spec.2.2.1
          have hf_ne_ep : endPos S f ≠ endPos S u := by
            intro hEq
            have hf_long : dawgLong S f = f := by
              rcases hf_node with hf0 | ⟨s, hs, hpref⟩
              · rw [hf0, dawgLong_nil hS]
              · exact (obs_LPT hS hs hpref).symm
            have : f = u := by rw [← hf_long, dawgLong_congr hEq, hu_long]
            rw [this] at hf_lt_u; omega
          have hf_suf_sv : f <:+ dawgLongOf S (dawgSlink S v) := by
            rw [hv_eq_u]
            exact suffix_dawgLong_slink_of_ne hS hu_sub hf_suf hf_ne_ep
          have hf_max : ∀ y, y <:+ dawgLongOf S (dawgSlink S v) → IsNode S y →
              y.length ≤ f.length := by
            intro y hy_suf hy_node
            have hy_suf_u : y <:+ u := by
              rw [hu_eq_Lv]
              exact hy_suf.trans (dawgLong_slink_suffix hS hv)
            have hy_lt_u : y.length < u.length := by
              have hle := hy_suf.length_le
              rw [hu_eq_Lv]; omega
            exact hf_spec.2.2.2 y hy_suf_u hy_lt_u hy_node
          have hrec := ih (dawgLongOf S (dawgSlink S v)).length hlt (dawgSlink S v) f rfl
            hstep.1 hf_node hf_suf_sv hf_max
          rw [hrec, flinkChain_of_ne_nil S hu_ne, List.map_cons, hv_eq_u]
        · simp only [decide_eq_false hv_trie, Bool.false_eq_true, ↓reduceIte]
          have hu_ne_ep : endPos S u ≠ v := by
            intro hEq
            have hLv_eq_u : dawgLongOf S v = u := by
              rw [← hEq, dawgLongOf_endPos hu_sub, hu_long]
            exact hv_trie (hLv_eq_u ▸ hu_node)
          have hu_suf_sv : u <:+ dawgLongOf S (dawgSlink S v) := by
            have h := suffix_dawgLong_slink_of_ne hS hv_L_sub hu_suf (hv_L_ep.symm ▸ hu_ne_ep)
            rwa [hv_L_ep] at h
          have hu_max_sv : ∀ y, y <:+ dawgLongOf S (dawgSlink S v) → IsNode S y →
              y.length ≤ u.length := fun y hy hy_node =>
            hmax y (hy.trans (dawgLong_slink_suffix hS hv)) hy_node
          exact ih (dawgLongOf S (dawgSlink S v)).length hlt (dawgSlink S v) u rfl
            hstep.1 hu_node hu_suf_sv hu_max_sv
  have hu_sub : IsSubstr S u := by
    rcases hu with rfl | ⟨s, hs, hpref⟩
    · exact isSubstr_nil S
    · exact isSubstr_of_infix hs hpref.isInfix
  have hu_long : dawgLongOf S (endPos S u) = u := by
    rw [dawgLongOf_endPos hu_sub]
    rcases hu with rfl | ⟨s, hs, hpref⟩
    · exact dawgLong_nil hS
    · exact (obs_LPT hS hs hpref).symm
  refine ⟨?_, ?_⟩
  · unfold dawgSlinkChain
    rw [hu_long]
    exact haux_len u.length (endPos S u)
  · exact hfilter_gen u.length (endPos S u) u (by rw [hu_long])
      (mem_dawgNodes_iff.mpr ⟨u, hu_sub, rfl⟩)
      hu (by rw [hu_long])
      (fun y hy _ => by rw [hu_long] at hy; exact hy.length_le)

end DAWGSlinkTheory

end Papers.arxiv_2407_17814
