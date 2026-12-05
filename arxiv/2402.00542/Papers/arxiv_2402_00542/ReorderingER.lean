module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Alexis de Colnet, Friedrich
   Slivovsky, Stefan Szeider, "Hardness of Random Reordered Encodings of Parity for Resolution
   and CDCL", arXiv:2402.00542, https://arxiv.org/abs/2402.00542. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00542.ERTreeOps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# O(n log n) Parity Reordering in Extended Resolution

This module formalizes the Extended Resolution counterpart of Lemma `\label{reordering}`
(Section *Sorting and Upper Bounds*, lines 1035–1041 and 1169–1177 of `arXiv:2402.00542`),
building on the ER tree operations in `ERTreeOps.lean`:

* `swapAnyTwo_er`: swaps any two positions in `t.leaves ++ [q₁, q₂]` in `≤ 288 * t.depth` ER lines.
* `applyPerm_er`: applies any permutation `π ∈ Equiv.Perm (Fin (m + 4))` in
  `≤ (m + 4) * (288 * t.depth)` ER lines.
* `reordering_er`: transforms `(parity n X S σ₁).relabel Sum.inl` into a reordered chain
  `parity n (fun i => (Sum.inl (X i).1, (X i).2)) T' σ₂` in `≤ 400 * n * (Nat.log 2 n + 1)` ER
  lines, tracking fresh-variable provenance for multi-constraint composition in `rAddPar`.
-/

public section

namespace Papers.arxiv_2402_00542

open Cslib Cslib.Logic.PL

section ERReordering

variable {V : Type*} [DecidableEq V]

/-- Helper: single leaf-with-`q₁` swap at index `k < u.size` in `≤ 96 * u.depth` ER lines. -/
private theorem swapLeafQ1_er {φ : CNF V} {ls : CNF (V ⊕ ℕ)} {fresh : ℕ}
    (hp : ERProof (φ.relabel Sum.inl) ls) (hfr : FreshFrom ls fresh)
    (u : ParityTree (V ⊕ ℕ)) (a b : Literal (V ⊕ ℕ)) {k : ℕ} (hk : k < u.size)
    (huv : u.Valid) (hlv : LeavesInl u) (haux : AuxLt fresh u)
    (ha_inl : ∃ v, a.1 = Sum.inl v) (hb_inl : ∃ v, b.1 = Sum.inl v) (hab : a.1 ≠ b.1)
    (hlu : ∀ l ∈ u.leaves, l.1 ≠ a.1 ∧ l.1 ≠ b.1)
    (hau : ∀ p ∈ u.auxVars, p ≠ a.1 ∧ p ≠ b.1) (hu : HasTreeCNF ls u a b) :
    let a' := u.leaves[k]'(by rw [ParityTree.length_leaves]; exact hk)
    ∃ (u' : ParityTree (V ⊕ ℕ)) (ext : CNF (V ⊕ ℕ)) (fresh' : ℕ),
      fresh ≤ fresh' ∧ ERProof (φ.relabel Sum.inl) (ext ++ ls) ∧
      ext.length ≤ 96 * u.depth ∧ FreshFrom (ext ++ ls) fresh' ∧
      u.SameShape u' ∧ u'.Valid ∧ LeavesInl u' ∧ AuxLt fresh' u' ∧
      u'.leaves = u.leaves.set k a ∧ (∃ v, a'.1 = Sum.inl v) ∧ a'.1 ≠ b.1 ∧
      (∀ l ∈ u'.leaves, l.1 ≠ a'.1 ∧ l.1 ≠ b.1) ∧
      (∀ p ∈ u'.auxVars, p ≠ a'.1 ∧ p ≠ b.1) ∧
      (∀ q ∈ u'.auxVars, q ∈ u.auxVars ∨ ∃ j, fresh ≤ j ∧ j < fresh' ∧ q = Sum.inr j) ∧
      HasTreeCNF (ext ++ ls) u' a' b := by
  have hb_lt : ∀ j ≥ fresh, b.1 ≠ Sum.inr j := fun j _ => by
    obtain ⟨v, hvb⟩ := hb_inl; rw [hvb]; intro h; cases h
  obtain ⟨u', ext, fresh', hfle, hp', hlen, hfr', hsh, hlv', hv', hInl', hprov, ht'⟩ :=
    swapAtPath_er hp hfr u (u.pathToIdx_valid hk) huv hlv haux ha_inl hb_lt hab hlu hau hu
  set a' := u.leaves[k]'(by rw [ParityTree.length_leaves]; exact hk)
  have hget : u.getLeaf (u.pathToIdx k) a = a' := u.getLeaf_pathToIdx hk a
  have hset : u'.leaves = u.leaves.set k a := hlv'.trans (u.setLeaf_pathToIdx_leaves hk a)
  have ha'_mem : a' ∈ u.leaves := List.getElem_mem _
  have ha'_inl : ∃ v, a'.1 = Sum.inl v := hlv a' ha'_mem
  have hplen := u.pathToIdx_length_le_depth k
  rw [hget] at ht'
  refine ⟨u', ext, fresh', hfle, hp', by omega, hfr', hsh, hv', hInl',
    auxLt_of_prov haux hfle hprov, hset, ha'_inl, (hlu a' ha'_mem).2, fun l hl => ?_,
    fun p hp_mem => ?_, hprov, ht'⟩
  · rw [hset] at hl
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hl
    simp only [List.length_set] at hr
    by_cases hrk : r = k
    · subst hrk; rw [List.getElem_set_self]; exact ⟨(hlu a' ha'_mem).1.symm, hab⟩
    · rw [List.getElem_set_ne (Ne.symm hrk)]
      have hnod := huv.2.1
      rw [List.nodup_iff_injective_getElem] at hnod
      refine ⟨fun heq => hrk (congrArg Fin.val (@hnod ⟨r, by simp [hr]⟩
        ⟨k, by rw [List.length_map, ParityTree.length_leaves]; exact hk⟩
        (by simpa [List.getElem_map] using heq))), (hlu _ (List.getElem_mem hr)).2⟩
  · rcases hprov p hp_mem with h1 | ⟨j, _, _, rfl⟩
    · exact ⟨huv.2.2 p h1 a' ha'_mem, (hau p h1).2⟩
    · obtain ⟨v1, hv1⟩ := ha'_inl; obtain ⟨v2, hv2⟩ := hb_inl
      exact ⟨(by rw [hv1]; intro h; cases h), (by rw [hv2]; intro h; cases h)⟩

/-- Swap any two positions `i, j : Fin (m + 4)` in `t.leaves ++ [q₁, q₂]` in `≤ 288 * t.depth`
ER lines, preserving tree shape, validity, and `LeavesInl`. -/
private theorem swapAnyTwo_er {φ : CNF V} {ls : CNF (V ⊕ ℕ)} {fresh m : ℕ}
    (hp : ERProof (φ.relabel Sum.inl) ls) (hfr : FreshFrom ls fresh)
    (t : ParityTree (V ⊕ ℕ)) (hsz : t.size = m + 2)
    (hv : t.Valid) (hlv : LeavesInl t) (haux : AuxLt fresh t)
    (q₁ q₂ : Literal (V ⊕ ℕ))
    (hq₁_inl : ∃ v, q₁.1 = Sum.inl v) (hq₂_inl : ∃ v, q₂.1 = Sum.inl v) (hq₁₂ : q₁.1 ≠ q₂.1)
    (hlv_q : ∀ l ∈ t.leaves, l.1 ≠ q₁.1 ∧ l.1 ≠ q₂.1)
    (haux_q : ∀ p ∈ t.auxVars, p ≠ q₁.1 ∧ p ≠ q₂.1)
    (ht : HasTreeCNF ls t q₁ q₂) (i j : Fin (m + 4)) :
    ∃ (t' : ParityTree (V ⊕ ℕ)) (q₁' q₂' : Literal (V ⊕ ℕ)) (ext : CNF (V ⊕ ℕ)) (fresh' : ℕ)
      (hsh : t.SameShape t'),
      fresh ≤ fresh' ∧ ERProof (φ.relabel Sum.inl) (ext ++ ls) ∧
      ext.length ≤ 288 * t.depth ∧ FreshFrom (ext ++ ls) fresh' ∧
      t'.Valid ∧ LeavesInl t' ∧ AuxLt fresh' t' ∧
      (∃ v, q₁'.1 = Sum.inl v) ∧ (∃ v, q₂'.1 = Sum.inl v) ∧ q₁'.1 ≠ q₂'.1 ∧
      (∀ l ∈ t'.leaves, l.1 ≠ q₁'.1 ∧ l.1 ≠ q₂'.1) ∧
      (∀ p ∈ t'.auxVars, p ≠ q₁'.1 ∧ p ≠ q₂'.1) ∧
      (∀ q ∈ t'.auxVars, q ∈ t.auxVars ∨ ∃ k, fresh ≤ k ∧ k < fresh' ∧ q = Sum.inr k) ∧
      (∀ k : Fin (m + 4),
        (t'.leaves ++ [q₁', q₂'])[k.val]'(by
          rw [List.length_append, ParityTree.length_leaves, ← hsh.size_eq]; simp [hsz]) =
        (t.leaves ++ [q₁, q₂])[(Equiv.swap i j k).val]'(by
          rw [List.length_append, ParityTree.length_leaves]; simp [hsz])) ∧
      HasTreeCNF (ext ++ ls) t' q₁' q₂' := by
  have hget_ext : ∀ (L : List (Literal (V ⊕ ℕ))) (hL : L.length = m + 2) (a b : Literal (V ⊕ ℕ))
      (r : Fin (m + 4)),
      (L ++ [a, b])[r.val]'(by simp [hL]) =
        if h : r.val < m + 2 then L[r.val]'(by omega)
        else if r.val = m + 2 then a else b := by
    intro L hL a b r
    split_ifs with h1 h2
    · rw [List.getElem_append_left (by omega)]
    · rw [List.getElem_append_right (by omega)]; simp [hL, h2]
    · rw [List.getElem_append_right (by omega)]
      have : r.val - L.length = 1 := by omega
      simp [this]
  have hswapTop : ∀ {ls' : CNF (V ⊕ ℕ)} {u : ParityTree (V ⊕ ℕ)} {a b : Literal (V ⊕ ℕ)},
      HasTreeCNF ls' u a b → HasTreeCNF ls' u b a := fun h =>
    ⟨h.1.of_perm (List.Perm.cons _ (List.Perm.swap _ _ _)), h.2⟩
  by_cases hij : i = j
  · subst hij
    exact ⟨t, q₁, q₂, [], fresh, ParityTree.SameShape.refl t, le_rfl, hp, Nat.zero_le _, hfr,
      hv, hlv, haux, hq₁_inl, hq₂_inl, hq₁₂, hlv_q, haux_q, fun _ h => Or.inl h,
      fun _ => by simp, ht⟩
  have ht_len : t.leaves.length = m + 2 := by rw [ParityTree.length_leaves, hsz]
  by_cases hi : i.val < m + 2 <;> by_cases hj : j.val < m + 2
  · -- Both `i, j < m + 2`: 3 `swapLeafQ1_er` calls (`i`, `j`, `i`).
    have hi_ne_j : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hki_sz : i.val < t.size := by omega
    obtain ⟨t₁, ext1, f1, hfle1, hp1, hlen1, hfr1, hsh1, hv1, hInl1, haux1, hlv1, ha1_inl,
        ha1_ne, hlu1, hau1, hprov1, ht1⟩ :=
      swapLeafQ1_er hp hfr t q₁ q₂ hki_sz hv hlv haux hq₁_inl hq₂_inl hq₁₂ hlv_q haux_q ht
    set a₁ := t.leaves[i.val]'(by rw [ParityTree.length_leaves]; exact hki_sz)
    have hkj_sz : j.val < t₁.size := by rw [← hsh1.size_eq]; omega
    obtain ⟨t₂, ext2, f2, hfle2, hp2, hlen2, hfr2, hsh2, hv2, hInl2, haux2, hlv2, ha2_inl,
        ha2_ne, hlu2, hau2, hprov2, ht2⟩ :=
      swapLeafQ1_er hp1 hfr1 t₁ a₁ q₂ hkj_sz hv1 hInl1 haux1 ha1_inl
        hq₂_inl ha1_ne hlu1 hau1 ht1
    set a₂ := t₁.leaves[j.val]'(by rw [ParityTree.length_leaves]; exact hkj_sz)
    have hki2_sz : i.val < t₂.size := by rw [← hsh2.size_eq, ← hsh1.size_eq]; omega
    obtain ⟨t₃, ext3, f3, hfle3, hp3, hlen3, hfr3, hsh3, hv3, hInl3, haux3, hlv3, ha3_inl,
        ha3_ne, hlu3, hau3, hprov3, ht3⟩ :=
      swapLeafQ1_er hp2 hfr2 t₂ a₂ q₂ hki2_sz hv2 hInl2
        haux2 ha2_inl hq₂_inl ha2_ne hlu2 hau2 ht2
    set a₃ := t₂.leaves[i.val]'(by rw [ParityTree.length_leaves]; exact hki2_sz)
    have ha₂_eq : a₂ = t.leaves[j.val]'(by rw [ParityTree.length_leaves]; omega) := by
      simp only [a₂, hlv1, List.getElem_set_ne hi_ne_j]
    have ha₃_eq : a₃ = q₁ := by
      simp only [a₃, hlv2, List.getElem_set_ne (Ne.symm hi_ne_j), hlv1, List.getElem_set_self]
    have hsh : t.SameShape t₃ := (hsh1.trans hsh2).trans hsh3
    have hlv3' : t₃.leaves = ((t.leaves.set i.val q₁).set j.val a₁).set i.val a₂ := by
      rw [hlv3, hlv2, hlv1]
    have hdep1 : t₁.depth = t.depth := hsh1.depth_eq.symm
    have hdep2 : t₂.depth = t.depth := (hsh1.trans hsh2).depth_eq.symm
    refine ⟨t₃, a₃, q₂, ext3 ++ ext2 ++ ext1, f3, hsh, by omega,
      by simpa only [List.append_assoc] using hp3,
      by simp only [List.length_append]; omega, by simpa only [List.append_assoc] using hfr3,
      hv3, hInl3, haux3, ha3_inl, hq₂_inl, ha3_ne, hlu3, hau3, fun q hq => ?_, fun k => ?_,
      by simpa only [List.append_assoc] using ht3⟩
    · rcases hprov3 q hq with h2 | ⟨k, hk1, hk2, hk⟩
      · rcases hprov2 q h2 with h1 | ⟨k, hk1, hk2, hk⟩
        · exact (hprov1 q h1).imp id fun ⟨m, hm1, hm2, hm⟩ => ⟨m, hm1, by omega, hm⟩
        · exact Or.inr ⟨k, by omega, by omega, hk⟩
      · exact Or.inr ⟨k, by omega, hk2, hk⟩
    · have ht3_len : t₃.leaves.length = m + 2 := by
        rw [ParityTree.length_leaves, ← hsh.size_eq, hsz]
      rw [hget_ext t₃.leaves ht3_len, hget_ext t.leaves ht_len]
      by_cases hki : k = i
      · subst hki
        simp only [hi, ↓reduceDIte, Equiv.swap_apply_left, hj, hlv3', List.getElem_set_self, ha₂_eq]
      · by_cases hkj : k = j
        · subst hkj
          simp only [hj, ↓reduceDIte, Equiv.swap_apply_right, hi, hlv3',
            List.getElem_set_ne hi_ne_j, List.getElem_set_self, a₁]
        · have hne1 : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
          have hne2 : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
          rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          split_ifs with hk1 hk2
          · simp only [hlv3', List.getElem_set_ne hne1, List.getElem_set_ne hne2]
          · exact ha₃_eq
          · rfl
  · -- `i < m + 2`, `j ∈ {m + 2, m + 3}`.
    have hki_sz : i.val < t.size := by omega
    by_cases hj2 : j.val = m + 2
    · obtain ⟨t₁, ext1, f1, hfle1, hp1, hlen1, hfr1, hsh1, hv1, hInl1, haux1, hlv1, ha1_inl,
          ha1_ne, hlu1, hau1, hprov1, ht1⟩ :=
        swapLeafQ1_er hp hfr t q₁ q₂ hki_sz hv hlv haux hq₁_inl hq₂_inl hq₁₂ hlv_q haux_q ht
      set a₁ := t.leaves[i.val]'(by rw [ParityTree.length_leaves]; exact hki_sz)
      refine ⟨t₁, a₁, q₂, ext1, f1, hsh1, hfle1, hp1, by omega, hfr1, hv1, hInl1, haux1,
        ha1_inl, hq₂_inl, ha1_ne, hlu1, hau1, hprov1, fun k => ?_, ht1⟩
      have ht1_len : t₁.leaves.length = m + 2 := by
        rw [ParityTree.length_leaves, ← hsh1.size_eq, hsz]
      rw [hget_ext t₁.leaves ht1_len, hget_ext t.leaves ht_len]
      by_cases hki : k = i
      · subst hki; simp [hi, hj2, hlv1]
      · by_cases hkj : k = j
        · subst hkj; simp [hj2, hi, a₁]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          have hne : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
          split_ifs with hk1 hk2
          · simp [hlv1, List.getElem_set_ne hne]
          · exact absurd (Fin.ext (hk2.trans hj2.symm)) hkj
          · rfl
    · have hj3 : j.val = m + 3 := by omega
      obtain ⟨t₁, ext1, f1, hfle1, hp1, hlen1, hfr1, hsh1, hv1, hInl1, haux1, hlv1, ha1_inl,
          ha1_ne, hlu1, hau1, hprov1, ht1⟩ :=
        swapLeafQ1_er hp hfr t q₂ q₁ hki_sz hv hlv haux hq₂_inl hq₁_inl hq₁₂.symm
          (fun l hl => (hlv_q l hl).symm) (fun p hp_m => (haux_q p hp_m).symm) (hswapTop ht)
      set a₁ := t.leaves[i.val]'(by rw [ParityTree.length_leaves]; exact hki_sz)
      refine ⟨t₁, q₁, a₁, ext1, f1, hsh1, hfle1, hp1, by omega, hfr1, hv1, hInl1, haux1,
        hq₁_inl, ha1_inl, ha1_ne.symm, fun l hl => (hlu1 l hl).symm,
        fun p hp_m => (hau1 p hp_m).symm, hprov1, fun k => ?_, hswapTop ht1⟩
      have ht1_len : t₁.leaves.length = m + 2 := by
        rw [ParityTree.length_leaves, ← hsh1.size_eq, hsz]
      rw [hget_ext t₁.leaves ht1_len, hget_ext t.leaves ht_len]
      by_cases hki : k = i
      · subst hki; simp [hi, hj, hj2, hlv1]
      · by_cases hkj : k = j
        · subst hkj; simp [hj, hj2, hi, a₁]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          have hne : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
          split_ifs with hk1 hk2
          · simp [hlv1, List.getElem_set_ne hne]
          · rfl
          · exact absurd (Fin.ext ((show k.val = m + 3 by omega).trans hj3.symm)) hkj
  · -- `i ∈ {m + 2, m + 3}`, `j < m + 2`.
    have hkj_sz : j.val < t.size := by omega
    by_cases hi2 : i.val = m + 2
    · obtain ⟨t₁, ext1, f1, hfle1, hp1, hlen1, hfr1, hsh1, hv1, hInl1, haux1, hlv1, ha1_inl,
          ha1_ne, hlu1, hau1, hprov1, ht1⟩ :=
        swapLeafQ1_er hp hfr t q₁ q₂ hkj_sz hv hlv haux hq₁_inl hq₂_inl hq₁₂ hlv_q haux_q ht
      set a₁ := t.leaves[j.val]'(by rw [ParityTree.length_leaves]; exact hkj_sz)
      refine ⟨t₁, a₁, q₂, ext1, f1, hsh1, hfle1, hp1, by omega, hfr1, hv1, hInl1, haux1,
        ha1_inl, hq₂_inl, ha1_ne, hlu1, hau1, hprov1, fun k => ?_, ht1⟩
      have ht1_len : t₁.leaves.length = m + 2 := by
        rw [ParityTree.length_leaves, ← hsh1.size_eq, hsz]
      rw [hget_ext t₁.leaves ht1_len, hget_ext t.leaves ht_len]
      by_cases hki : k = i
      · subst hki; simp [hi2, hj, a₁]
      · by_cases hkj : k = j
        · subst hkj; simp [hj, hi2, hlv1]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
          split_ifs with hk1 hk2
          · simp [hlv1, List.getElem_set_ne hne]
          · exact absurd (Fin.ext (hk2.trans hi2.symm)) hki
          · rfl
    · have hi3 : i.val = m + 3 := by omega
      obtain ⟨t₁, ext1, f1, hfle1, hp1, hlen1, hfr1, hsh1, hv1, hInl1, haux1, hlv1, ha1_inl,
          ha1_ne, hlu1, hau1, hprov1, ht1⟩ :=
        swapLeafQ1_er hp hfr t q₂ q₁ hkj_sz hv hlv haux hq₂_inl hq₁_inl hq₁₂.symm
          (fun l hl => (hlv_q l hl).symm) (fun p hp_m => (haux_q p hp_m).symm) (hswapTop ht)
      set a₁ := t.leaves[j.val]'(by rw [ParityTree.length_leaves]; exact hkj_sz)
      refine ⟨t₁, q₁, a₁, ext1, f1, hsh1, hfle1, hp1, by omega, hfr1, hv1, hInl1, haux1,
        hq₁_inl, ha1_inl, ha1_ne.symm, fun l hl => (hlu1 l hl).symm,
        fun p hp_m => (hau1 p hp_m).symm, hprov1, fun k => ?_, hswapTop ht1⟩
      have ht1_len : t₁.leaves.length = m + 2 := by
        rw [ParityTree.length_leaves, ← hsh1.size_eq, hsz]
      rw [hget_ext t₁.leaves ht1_len, hget_ext t.leaves ht_len]
      by_cases hki : k = i
      · subst hki; simp [hi, hi2, hj, a₁]
      · by_cases hkj : k = j
        · subst hkj; simp [hj, hi, hi2, hlv1]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
          split_ifs with hk1 hk2
          · simp [hlv1, List.getElem_set_ne hne]
          · rfl
          · exact absurd (Fin.ext ((show k.val = m + 3 by omega).trans hi3.symm)) hki
  · -- Both `i, j ∈ {m + 2, m + 3}` with `i ≠ j`: 0 ER lines (`hswapTop`)!
    refine ⟨t, q₂, q₁, [], fresh, ParityTree.SameShape.refl t, le_rfl, hp, Nat.zero_le _, hfr,
      hv, hlv, haux, hq₂_inl, hq₁_inl, hq₁₂.symm, fun l hl => (hlv_q l hl).symm,
      fun p hp_m => (haux_q p hp_m).symm, fun _ h => Or.inl h, fun k => ?_, hswapTop ht⟩
    rw [hget_ext t.leaves ht_len, hget_ext t.leaves ht_len]
    have hcases : (i.val = m + 2 ∧ j.val = m + 3) ∨ (i.val = m + 3 ∧ j.val = m + 2) := by
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega
    by_cases hki : k = i
    · subst hki
      rcases hcases with ⟨hi2, hj3⟩ | ⟨hi3, hj2⟩
      · simp [hi2, hj3]
      · simp [hi3, hj2]
    · by_cases hkj : k = j
      · subst hkj
        rcases hcases with ⟨hi2, hj3⟩ | ⟨hi3, hj2⟩
        · simp [hi2, hj3]
        · simp [hi3, hj2]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        have hk_lt : k.val < m + 2 := by
          have hne1 : k.val ≠ i.val := fun h => hki (Fin.ext h)
          have hne2 : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          have hne3 : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        simp [hk_lt]

/-- Apply any permutation `π ∈ Equiv.Perm (Fin (m + 4))` to `t.leaves ++ [q₁, q₂]` in
`≤ (m + 4) * (288 * t.depth)` ER lines. -/
private theorem applyPerm_er {φ : CNF V} {ls : CNF (V ⊕ ℕ)} {fresh m : ℕ}
    (hp : ERProof (φ.relabel Sum.inl) ls) (hfr : FreshFrom ls fresh)
    (t : ParityTree (V ⊕ ℕ)) (hsz : t.size = m + 2)
    (hv : t.Valid) (hlv : LeavesInl t) (haux : AuxLt fresh t)
    (q₁ q₂ : Literal (V ⊕ ℕ))
    (hq₁_inl : ∃ v, q₁.1 = Sum.inl v) (hq₂_inl : ∃ v, q₂.1 = Sum.inl v) (hq₁₂ : q₁.1 ≠ q₂.1)
    (hlv_q : ∀ l ∈ t.leaves, l.1 ≠ q₁.1 ∧ l.1 ≠ q₂.1)
    (haux_q : ∀ p ∈ t.auxVars, p ≠ q₁.1 ∧ p ≠ q₂.1)
    (ht : HasTreeCNF ls t q₁ q₂) (π : Equiv.Perm (Fin (m + 4))) :
    ∃ (t' : ParityTree (V ⊕ ℕ)) (q₁' q₂' : Literal (V ⊕ ℕ)) (ext : CNF (V ⊕ ℕ)) (fresh' : ℕ)
      (hsh : t.SameShape t'),
      fresh ≤ fresh' ∧ ERProof (φ.relabel Sum.inl) (ext ++ ls) ∧
      ext.length ≤ (m + 4) * (288 * t.depth) ∧ FreshFrom (ext ++ ls) fresh' ∧
      t'.Valid ∧ LeavesInl t' ∧ AuxLt fresh' t' ∧
      (∀ q ∈ t'.auxVars, q ∈ t.auxVars ∨ ∃ k, fresh ≤ k ∧ k < fresh' ∧ q = Sum.inr k) ∧
      (∀ k : Fin (m + 4),
        (t'.leaves ++ [q₁', q₂'])[k.val]'(by
          rw [List.length_append, ParityTree.length_leaves, ← hsh.size_eq]; simp [hsz]) =
        (t.leaves ++ [q₁, q₂])[(π k).val]'(by
          rw [List.length_append, ParityTree.length_leaves]; simp [hsz])) ∧
      HasTreeCNF (ext ++ ls) t' q₁' q₂' := by
  obtain ⟨sw, hsw_len, hsw_eq⟩ := exists_swap_list_perm (m + 4) π
  suffices ∀ (sw : List (Fin (m + 4) × Fin (m + 4))) (ρ : Equiv.Perm (Fin (m + 4)))
      (u : ParityTree (V ⊕ ℕ)) (a b : Literal (V ⊕ ℕ)) (ls' : CNF (V ⊕ ℕ)) (f : ℕ)
      (hshu : t.SameShape u), u.Valid → LeavesInl u → AuxLt f u →
      (∃ v, a.1 = Sum.inl v) → (∃ v, b.1 = Sum.inl v) → a.1 ≠ b.1 →
      (∀ l ∈ u.leaves, l.1 ≠ a.1 ∧ l.1 ≠ b.1) →
      (∀ p ∈ u.auxVars, p ≠ a.1 ∧ p ≠ b.1) →
      (∀ k : Fin (m + 4),
        (u.leaves ++ [a, b])[k.val]'(by
          rw [List.length_append, ParityTree.length_leaves, ← hshu.size_eq]; simp [hsz]) =
        (t.leaves ++ [q₁, q₂])[(ρ k).val]'(by
          rw [List.length_append, ParityTree.length_leaves]; simp [hsz])) →
      ERProof (φ.relabel Sum.inl) ls' → FreshFrom ls' f → HasTreeCNF ls' u a b →
      ∃ (t' : ParityTree (V ⊕ ℕ)) (q₁' q₂' : Literal (V ⊕ ℕ)) (ext : CNF (V ⊕ ℕ)) (f' : ℕ)
        (hsh' : t.SameShape t'),
        f ≤ f' ∧ ERProof (φ.relabel Sum.inl) (ext ++ ls') ∧
        ext.length ≤ sw.length * (288 * t.depth) ∧ FreshFrom (ext ++ ls') f' ∧
        t'.Valid ∧ LeavesInl t' ∧ AuxLt f' t' ∧
        (∀ q ∈ t'.auxVars, q ∈ u.auxVars ∨ ∃ k, f ≤ k ∧ k < f' ∧ q = Sum.inr k) ∧
        (∀ k : Fin (m + 4),
          (t'.leaves ++ [q₁', q₂'])[k.val]'(by
            rw [List.length_append, ParityTree.length_leaves, ← hsh'.size_eq]; simp [hsz]) =
          (t.leaves ++ [q₁, q₂])[(sw.foldl (fun τ p => (Equiv.swap p.1 p.2).trans τ) ρ k).val]'(by
            rw [List.length_append, ParityTree.length_leaves]; simp [hsz])) ∧
        HasTreeCNF (ext ++ ls') t' q₁' q₂' by
    obtain ⟨t', q₁', q₂', ext, f', hsh, hfle, hp', hlen, hfr', hv', hInl', haux', hprov, hget,
        ht'⟩ := this sw (Equiv.refl _) t q₁ q₂ ls fresh (ParityTree.SameShape.refl t) hv hlv haux
      hq₁_inl hq₂_inl hq₁₂ hlv_q haux_q (fun _ => rfl) hp hfr ht
    refine ⟨t', q₁', q₂', ext, f', hsh, hfle, hp', hlen.trans (Nat.mul_le_mul_right _ hsw_len),
      hfr', hv', hInl', haux', hprov, ?_, ht'⟩
    intro k; rw [← hsw_eq]; exact hget k
  intro sw
  induction sw with
  | nil =>
    intro ρ u a b ls' f hsh huv hInl hauxU ha hb hab hlu hau hget hp' hfr' hu
    exact ⟨u, a, b, [], f, hsh, le_rfl, hp', Nat.zero_le _, hfr', huv, hInl, hauxU,
      fun _ h => Or.inl h, hget, hu⟩
  | cons p sw ih =>
    intro ρ u a b ls' f hsh huv hInl hauxU ha hb hab hlu hau hget hp' hfr' hu
    have hu_sz : u.size = m + 2 := (hsh.size_eq).symm.trans hsz
    have hu_dep : u.depth = t.depth := hsh.depth_eq.symm
    obtain ⟨u₁, a₁, b₁, ext1, f1, hsh1, hfle1, hp1, hlen1, hfr1, hv1, hInl1, haux1, ha1, hb1,
        hab1, hlu1, hau1, hprov1, hget1, hu1⟩ :=
      swapAnyTwo_er hp' hfr' u hu_sz huv hInl hauxU a b ha hb hab hlu hau hu p.1 p.2
    have hsh_t1 : t.SameShape u₁ := hsh.trans hsh1
    have hget1' : ∀ k : Fin (m + 4),
        (u₁.leaves ++ [a₁, b₁])[k.val]'(by
          rw [List.length_append, ParityTree.length_leaves, ← hsh_t1.size_eq]; simp [hsz]) =
        (t.leaves ++ [q₁, q₂])[(((Equiv.swap p.1 p.2).trans ρ) k).val]'(by
          rw [List.length_append, ParityTree.length_leaves]; simp [hsz]) := fun k =>
      (hget1 k).trans (hget (Equiv.swap p.1 p.2 k))
    obtain ⟨t', q₁', q₂', ext2, f', hsh', hfle2, hp2, hlen2, hfr2, hv', hInl', haux', hprov2,
        hget', ht'⟩ := ih ((Equiv.swap p.1 p.2).trans ρ) u₁ a₁ b₁ (ext1 ++ ls') f1 hsh_t1 hv1
      hInl1 haux1 ha1 hb1 hab1 hlu1 hau1 hget1' hp1 hfr1 hu1
    refine ⟨t', q₁', q₂', ext2 ++ ext1, f', hsh', by omega,
      by simpa only [List.append_assoc] using hp2,
      by rw [List.length_append, List.length_cons, Nat.succ_mul]; omega,
      by simpa only [List.append_assoc] using hfr2, hv', hInl', haux', fun q hq => ?_,
      hget', by simpa only [List.append_assoc] using ht'⟩
    rcases hprov2 q hq with h1 | ⟨k, hk1, hk2, hk⟩
    · exact (hprov1 q h1).imp id fun ⟨j, hj1, hj2, hj⟩ => ⟨j, hj1, by omega, hj⟩
    · exact Or.inr ⟨k, by omega, hk2, hk⟩

/-- **O(n log n) Parity Reordering in Extended Resolution**:
Given an ER proof `ls` (with fresh watermark `fresh`) covering `(parity n X S σ₁).relabel Sum.inl`,
there is an ER extension `ext` of length `≤ 400 * n * (Nat.log 2 n + 1)` advancing the watermark to
`fresh'` and an injective tuple `T' : Fin (n - 3) → V ⊕ ℕ` whose entries are either original `S`
variables (`Sum.inl (S j₀)`) or fresh variables in `[fresh, fresh')` (`Sum.inr k`), such that
`ext ++ ls` covers every clause of `parity n (fun i => (Sum.inl (X i).1, (X i).2)) T' σ₂` up to
`ClauseEquiv`. -/
theorem reordering_er {φ : CNF V} {ls : CNF (V ⊕ ℕ)} {fresh : ℕ}
    (hp : ERProof (φ.relabel Sum.inl) ls) (hfr : FreshFrom ls fresh)
    (n : ℕ) (X : Fin n → Literal V) (S : Fin (n - 3) → V)
    (σ₁ σ₂ : Equiv.Perm (Fin n))
    (hX_inj : Function.Injective fun i => (X i).1)
    (hS_inj : Function.Injective S)
    (hXS_disj : ∀ i j, (X i).1 ≠ S j)
    (hcov : ∀ cl ∈ (parity n X S σ₁).relabel Sum.inl, ∃ d ∈ ls, ClauseEquiv cl d) :
    ∃ (T' : Fin (n - 3) → V ⊕ ℕ) (ext : CNF (V ⊕ ℕ)) (fresh' : ℕ),
      fresh ≤ fresh' ∧ ERProof (φ.relabel Sum.inl) (ext ++ ls) ∧
      ext.length ≤ 400 * n * (Nat.log 2 n + 1) ∧ FreshFrom (ext ++ ls) fresh' ∧
      Function.Injective T' ∧
      (∀ j, (∃ j₀, T' j = Sum.inl (S j₀)) ∨ ∃ k, fresh ≤ k ∧ k < fresh' ∧ T' j = Sum.inr k) ∧
      (∀ cl ∈ parity n (fun i => (Sum.inl (X i).1, (X i).2)) T' σ₂,
        ∃ d ∈ ext ++ ls, ClauseEquiv cl d) := by
  match n, X, S, σ₁, σ₂, hX_inj, hS_inj, hXS_disj, hcov with
  | 0, X, S, _, _, _, hS_inj, _, _ =>
    exact ⟨fun j => Sum.inl (S j), [], fresh, le_rfl, hp, Nat.zero_le _, hfr,
      fun _ _ h => hS_inj (Sum.inl.inj h), fun j => Or.inl ⟨j, rfl⟩,
      fun cl hcl => by simp [parity_eq, parityChain_zero] at hcl⟩
  | 1, X, S, σ₁, σ₂, _, hS_inj, _, hcov =>
    have hσ : σ₁ = σ₂ := Subsingleton.elim σ₁ σ₂
    subst hσ
    exact ⟨fun j => Sum.inl (S j), [], fresh, le_rfl, hp, Nat.zero_le _, hfr,
      fun _ _ h => hS_inj (Sum.inl.inj h), fun j => Or.inl ⟨j, rfl⟩, fun cl hcl =>
      hcov cl (by rw [parity_eq, relabel_parityChain]; exact hcl)⟩
  | 2, X, S, σ₁, σ₂, _, hS_inj, _, hcov =>
    let Xl : Fin 2 → Literal (V ⊕ ℕ) := fun i => (Sum.inl (X i).1, (X i).2)
    have hcov' : ∀ cl ∈ parity 2 Xl (fun j => Sum.inl (S j)) σ₁, ∃ d ∈ ls, ClauseEquiv cl d :=
      fun cl hcl => hcov cl (by rw [parity_eq, relabel_parityChain]; exact hcl)
    refine ⟨fun j => Sum.inl (S j), [], fresh, le_rfl, hp, Nat.zero_le _, hfr,
      fun _ _ h => hS_inj (Sum.inl.inj h), fun j => Or.inl ⟨j, rfl⟩, fun cl hcl => ?_⟩
    by_cases h0 : σ₁ 0 = σ₂ 0
    · have hσ : σ₁ = σ₂ := by
        ext i; fin_cases i
        · exact congrArg Fin.val h0
        · change (σ₁ 1).val = (σ₂ 1).val
          have h1 := σ₁.injective.ne (by decide : (1 : Fin 2) ≠ 0)
          have h2 := σ₂.injective.ne (by decide : (1 : Fin 2) ≠ 0)
          have := (σ₁ 1).isLt; have := (σ₂ 1).isLt
          have h1' : (σ₁ 1).val ≠ (σ₁ 0).val := fun h => h1 (Fin.ext h)
          have h2' : (σ₂ 1).val ≠ (σ₂ 0).val := fun h => h2 (Fin.ext h)
          have h0' : (σ₁ 0).val = (σ₂ 0).val := congrArg Fin.val h0
          omega
      subst hσ; exact hcov' cl hcl
    · have h01 : σ₂ 0 = σ₁ 1 := by
        have h1 := σ₁.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        have := (σ₂ 0).isLt; have := (σ₁ 0).isLt; have := (σ₁ 1).isLt
        have hne : (σ₂ 0).val ≠ (σ₁ 0).val := fun h => h0 (Fin.ext h.symm)
        have hne1 : (σ₁ 1).val ≠ (σ₁ 0).val := fun h => h1 (Fin.ext h)
        exact Fin.ext (by omega)
      have h10 : σ₂ 1 = σ₁ 0 := by
        have h2 := σ₂.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        have := (σ₂ 1).isLt; have := (σ₂ 0).isLt; have := (σ₁ 0).isLt
        have hne2 : (σ₂ 1).val ≠ (σ₂ 0).val := fun h => h2 (Fin.ext h)
        have hne : (σ₁ 0).val ≠ (σ₂ 0).val := fun h => h0 (Fin.ext h)
        exact Fin.ext (by omega)
      simp only [parity_eq, parityChain_two, Function.comp_apply, h01, h10, xor2_eq, List.mem_cons,
        List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl
      · obtain ⟨d, hd, heq⟩ := hcov' [Xl (σ₁ 0), (Xl (σ₁ 1)).negate] (by
          simp [parity_eq, parityChain_two, xor2_eq])
        exact ⟨d, hd, (clauseEquiv_iff.2 fun _ => by simp [or_comm, Xl]).trans heq⟩
      · obtain ⟨d, hd, heq⟩ := hcov' [(Xl (σ₁ 0)).negate, Xl (σ₁ 1)] (by
          simp [parity_eq, parityChain_two, xor2_eq])
        exact ⟨d, hd, (clauseEquiv_iff.2 fun _ => by simp [or_comm, Xl]).trans heq⟩
  | 3, X, S, σ₁, σ₂, _, hS_inj, _, hcov =>
    let Xl : Fin 3 → Literal (V ⊕ ℕ) := fun i => (Sum.inl (X i).1, (X i).2)
    have hcov' : ∀ cl ∈ parity 3 Xl (fun j => Sum.inl (S j)) σ₁, ∃ d ∈ ls, ClauseEquiv cl d :=
      fun cl hcl => hcov cl (by rw [parity_eq, relabel_parityChain]; exact hcl)
    refine ⟨fun j => Sum.inl (S j), [], fresh, le_rfl, hp, Nat.zero_le _, hfr,
      fun _ _ h => hS_inj (Sum.inl.inj h), fun j => Or.inl ⟨j, rfl⟩, fun cl hcl => ?_⟩
    have hperm : List.Perm [Xl (σ₁ 0), Xl (σ₁ 1), Xl (σ₁ 2)] [Xl (σ₂ 0), Xl (σ₂ 1), Xl (σ₂ 2)] := by
      have hp_fin : ∀ σ : Equiv.Perm (Fin 3),
          List.Perm [Xl (σ 0), Xl (σ 1), Xl (σ 2)] [Xl 0, Xl 1, Xl 2] := fun σ => by
        have hnd : ([σ 0, σ 1, σ 2] : List (Fin 3)).Nodup := by simp [σ.injective.ne]
        have hsub : ∀ i ∈ ([0, 1, 2] : List (Fin 3)), i ∈ [σ 0, σ 1, σ 2] := fun i _ => by
          have := σ.apply_symm_apply i
          generalize hk : σ.symm i = k at *
          fin_cases k <;> simp_all
        have hsub' : ∀ i ∈ ([σ 0, σ 1, σ 2] : List (Fin 3)), i ∈ ([0, 1, 2] : List (Fin 3)) :=
          fun i _ => by fin_cases i <;> simp
        exact ((List.perm_ext_iff_of_nodup hnd (by decide)).2 fun i => ⟨hsub' i, hsub i⟩).map Xl
      exact (hp_fin σ₁).trans (hp_fin σ₂).symm
    obtain ⟨cl', hcl', heq⟩ := xor3_clauseEquiv_of_perm hperm cl hcl
    obtain ⟨d, hd, heq'⟩ := hcov' cl' hcl'
    exact ⟨d, hd, heq.trans heq'⟩
  | m + 4, X, S, σ₁, σ₂, hX_inj, hS_inj, hXS_disj, hcov =>
    let Xl : Fin (m + 4) → Literal (V ⊕ ℕ) := fun i => (Sum.inl (X i).1, (X i).2)
    let Sl : Fin (m + 1) → V ⊕ ℕ := fun j => Sum.inl (S j)
    have hcov' : ∀ cl ∈ parity (m + 4) Xl Sl σ₁, ∃ d ∈ ls, ClauseEquiv cl d :=
      fun cl hcl => hcov cl (by rw [parity_eq, relabel_parityChain]; exact hcl)
    let X₁ : Fin (m + 4) → Literal (V ⊕ ℕ) := Xl ∘ σ₁
    let ls₀ : List (Literal (V ⊕ ℕ)) := (List.finRange (m + 2)).map fun i => X₁ ⟨i.val, by omega⟩
    let ts₀ : List (V ⊕ ℕ) := (List.finRange (m + 1)).map Sl
    let t₀ : ParityTree (V ⊕ ℕ) := ParityTree.buildLeftComb ls₀ ts₀ (by simp [ls₀, ts₀])
    let q₁ : Literal (V ⊕ ℕ) := X₁ ⟨m + 2, by omega⟩
    let q₂ : Literal (V ⊕ ℕ) := X₁ ⟨m + 3, by omega⟩
    have ht₀_lv : t₀.leaves = ls₀ := ParityTree.buildLeftComb_leaves _ _ _
    have ht₀_aux : t₀.auxVars = ts₀.reverse := ParityTree.buildLeftComb_auxVars _ _ _
    have ht₀_lc : t₀.IsLeftComb := ParityTree.buildLeftComb_isLeftComb _ _ _
    have ht₀_sz : t₀.size = m + 2 := by rw [← t₀.length_leaves, ht₀_lv]; simp [ls₀]
    have hX₁_inj : Function.Injective fun i => (X₁ i).1 := fun i j h =>
      σ₁.injective (hX_inj (Sum.inl.inj h))
    have hSl_inj : Function.Injective Sl := fun i j h => hS_inj (Sum.inl.inj h)
    have ht₀_valid : t₀.Valid := by
      refine ⟨?_, ?_, ?_⟩
      · rw [ht₀_aux, List.nodup_reverse]
        exact (List.nodup_finRange _).map hSl_inj
      · rw [ht₀_lv, List.map_map]
        exact (List.nodup_finRange _).map fun i j h => by
          have := hX₁_inj h; exact Fin.ext (by simpa using congrArg Fin.val this)
      · intro p hp l hl
        rw [ht₀_aux, List.mem_reverse] at hp
        rw [ht₀_lv] at hl
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
        exact fun h => (hXS_disj (σ₁ ⟨i.val, by omega⟩) j).symm (Sum.inl.inj h)
    have ht₀_inl : LeavesInl t₀ := fun l hl => by
      rw [ht₀_lv] at hl; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl; exact ⟨_, rfl⟩
    have ht₀_auxLt : AuxLt fresh t₀ := fun p hp k _ => by
      rw [ht₀_aux, List.mem_reverse] at hp
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
      intro h; cases h
    have hperm_t₀ : List.Perm (t₀.treeCNF q₁ q₂) (parity (m + 4) Xl Sl σ₁) :=
      ParityTree.leftComb_treeCNF_perm_parityChain t₀ ht₀_lc ht₀_sz q₁ q₂ X₁ Sl
        (fun i => by simp [ht₀_lv, ls₀]) rfl rfl
        (fun j => by simp [ht₀_aux, List.reverse_reverse, ts₀])
    have ht₀_cov : HasTreeCNF ls t₀ q₁ q₂ := by
      have hall : ∀ cl ∈ t₀.treeCNF q₁ q₂, ∃ d ∈ ls, ClauseEquiv cl d :=
        fun cl hcl => hcov' cl (hperm_t₀.subset hcl)
      exact ⟨fun cl hcl => hall cl (List.mem_append_left _ hcl),
        HasTree.of_clauses_covered fun cl hcl => hall cl (List.mem_append_right _ hcl)⟩
    let bal : ParityTree Unit := ParityTree.buildBalShape (m + 2) (by omega)
    have hbal_sz : bal.size = m + 2 := ParityTree.buildBalShape_size (m + 2) (by omega)
    have hbal_nls : bal.nonLeftSpine ≤ m + 1 := by
      have h1 := bal.nonLeftSpine_le_auxVars
      have h2 := bal.length_auxVars_add_one
      omega
    have hbal_dep : bal.depth ≤ Nat.log 2 (m + 4) + 1 := by
      have h1 := ParityTree.buildBalShape_depth_le (m + 2) (by omega)
      have h2 : Nat.log 2 (m + 2) ≤ Nat.log 2 (m + 4) := Nat.log_mono_right (by omega)
      dsimp only [bal]
      omega
    obtain ⟨t₁, ext1, f1, hfle1, hp1, hlen1, hfr1, hsh1, hv1, hroot1, hlv1, hInl1, hprov1,
        ht1_tree⟩ := unflattenFromLeftComb_er hp hfr bal t₀ ht₀_lc (ht₀_sz.trans hbal_sz.symm)
      ht₀_valid ht₀_inl ht₀_auxLt ht₀_cov.2
    have hsub1 : ∀ c ∈ ls, c ∈ ext1 ++ ls := fun _ h => List.mem_append_right _ h
    have ht1_cnf : HasTreeCNF (ext1 ++ ls) t₁ q₁ q₂ :=
      ⟨by rw [hroot1]; exact ht₀_cov.1.mono hsub1, ht1_tree⟩
    have ht1_sz : t₁.size = m + 2 := hsh1.size_eq.symm.trans hbal_sz
    have ht1_dep : t₁.depth = bal.depth := hsh1.depth_eq.symm
    have haux1 := auxLt_of_prov ht₀_auxLt hfle1 hprov1
    have hq₁_inl : ∃ v, q₁.1 = Sum.inl v := ⟨_, rfl⟩
    have hq₂_inl : ∃ v, q₂.1 = Sum.inl v := ⟨_, rfl⟩
    have hq₁₂ : q₁.1 ≠ q₂.1 := fun h => by
      have := hX₁_inj h
      have := congrArg (Fin.val (n := m + 4)) this; dsimp at this; omega
    have hlv1_q : ∀ l ∈ t₁.leaves, l.1 ≠ q₁.1 ∧ l.1 ≠ q₂.1 := fun l hl => by
      rw [hlv1, ht₀_lv] at hl
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
      exact ⟨fun h => by
          have := hX₁_inj h; have := congrArg (Fin.val (n := m + 4)) this; dsimp at this; omega,
        fun h => by
          have := hX₁_inj h; have := congrArg (Fin.val (n := m + 4)) this; dsimp at this; omega⟩
    have haux1_q : ∀ p ∈ t₁.auxVars, p ≠ q₁.1 ∧ p ≠ q₂.1 := fun p hp_m => by
      rcases hprov1 p hp_m with h0 | ⟨k, _, _, rfl⟩
      · rw [ht₀_aux, List.mem_reverse] at h0
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 h0
        exact ⟨fun h => (hXS_disj _ j).symm (Sum.inl.inj h),
          fun h => (hXS_disj _ j).symm (Sum.inl.inj h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    let π : Equiv.Perm (Fin (m + 4)) := σ₂.trans σ₁.symm
    obtain ⟨t₂, q₁', q₂', ext2, f2, hsh2, hfle2, hp2, hlen2, hfr2, hv2, hInl2, haux2, hprov2,
        hget2, ht2_cnf⟩ := applyPerm_er hp1 hfr1 t₁ ht1_sz hv1 hInl1 haux1 q₁ q₂ hq₁_inl hq₂_inl
      hq₁₂ hlv1_q haux1_q ht1_cnf π
    have ht₂_sz : t₂.size = m + 2 := hsh2.size_eq.symm.trans ht1_sz
    have ht₂_nls : t₂.nonLeftSpine ≤ m + 1 := by
      have h1 := t₂.nonLeftSpine_le_auxVars
      have h2 := t₂.length_auxVars_add_one
      omega
    obtain ⟨t₃, ext3, f3, hfle3, hp3, hlen3, hfr3, hlc3, hv3, hroot3, hlv3, _, hprov3, ht3_tree⟩ :=
      flattenToLeftComb_er hp2 hfr2 t₂ hv2 hInl2 haux2 ht2_cnf.2
    have hsub3 : ∀ c ∈ ext2 ++ (ext1 ++ ls), c ∈ ext3 ++ (ext2 ++ (ext1 ++ ls)) :=
      fun _ h => List.mem_append_right _ h
    have ht3_cnf : HasTreeCNF (ext3 ++ (ext2 ++ (ext1 ++ ls))) t₃ q₁' q₂' :=
      ⟨by rw [hroot3]; exact ht2_cnf.1.mono hsub3, ht3_tree⟩
    have ht₃_sz : t₃.size = m + 2 := by
      rw [← t₃.length_leaves, hlv3, t₂.length_leaves, ht₂_sz]
    have ht₃_aux_len : t₃.auxVars.length = m + 1 := by
      have := t₃.length_auxVars_add_one; omega
    let T' : Fin (m + 1) → V ⊕ ℕ := fun j =>
      t₃.auxVars.reverse[j.val]'(by rw [List.length_reverse]; omega)
    have hT'_inj : Function.Injective T' := fun i j h => by
      have hnd : t₃.auxVars.reverse.Nodup := List.nodup_reverse.2 hv3.1
      rw [List.nodup_iff_injective_getElem] at hnd
      exact Fin.ext (congrArg (Fin.val (n := t₃.auxVars.reverse.length))
        (@hnd ⟨i.val, by rw [List.length_reverse]; omega⟩
          ⟨j.val, by rw [List.length_reverse]; omega⟩ h))
    have hT'_prov : ∀ j : Fin (m + 1),
        (∃ j₀, T' j = Sum.inl (S j₀)) ∨ ∃ k, fresh ≤ k ∧ k < f3 ∧ T' j = Sum.inr k := by
      intro j
      have hmem : T' j ∈ t₃.auxVars := List.mem_reverse.1 (List.getElem_mem _)
      rcases hprov3 _ hmem with h2 | ⟨k, hk1, hk2, hk⟩
      · rcases hprov2 _ h2 with h1 | ⟨k, hk1, hk2, hk⟩
        · rcases hprov1 _ h1 with h0 | ⟨k, hk1, hk2, hk⟩
          · rw [ht₀_aux, List.mem_reverse] at h0
            obtain ⟨j₀, -, hj₀⟩ := List.mem_map.1 h0
            exact Or.inl ⟨j₀, hj₀.symm⟩
          · exact Or.inr ⟨k, hk1, by omega, hk⟩
        · exact Or.inr ⟨k, by omega, by omega, hk⟩
      · exact Or.inr ⟨k, by omega, hk2, hk⟩
    have ht₀_get : ∀ k : Fin (m + 4),
        (t₀.leaves ++ [q₁, q₂])[k.val]'(by
          rw [List.length_append, ParityTree.length_leaves, ht₀_sz]; simp) = X₁ k := fun k => by
      by_cases hk : k.val < m + 2
      · rw [List.getElem_append_left (by rw [ParityTree.length_leaves, ht₀_sz]; omega)]
        simp [ht₀_lv, ls₀]
      · rw [List.getElem_append_right (by rw [ParityTree.length_leaves, ht₀_sz]; omega)]
        have hlen : t₀.leaves.length = m + 2 := by rw [ParityTree.length_leaves, ht₀_sz]
        by_cases hk2 : k.val = m + 2
        · have hk_eq : k = ⟨m + 2, by omega⟩ := Fin.ext hk2
          simp only [hk_eq, hlen, Nat.sub_self, List.getElem_cons_zero, q₁]
        · have hk3 : k.val = m + 3 := by have := k.isLt; omega
          have hk_eq : k = ⟨m + 3, by omega⟩ := Fin.ext hk3
          have hsub : m + 3 - t₀.leaves.length = 1 := by omega
          simp only [hk_eq, hsub, List.getElem_cons_succ, List.getElem_cons_zero, q₂]
    have ht₃_get : ∀ k : Fin (m + 4),
        (t₃.leaves ++ [q₁', q₂'])[k.val]'(by
          rw [List.length_append, ParityTree.length_leaves, ht₃_sz]; simp) =
          Xl (σ₂ k) := fun k => by
      have h1 : (t₃.leaves ++ [q₁', q₂'])[k.val]'(by
            rw [List.length_append, ParityTree.length_leaves, ht₃_sz]; simp) =
          (t₂.leaves ++ [q₁', q₂'])[k.val]'(by
            rw [List.length_append, ParityTree.length_leaves, ht₂_sz]; simp) := by
        simp only [hlv3]
      have h2 := hget2 k
      have h3 : (t₁.leaves ++ [q₁, q₂])[(π k).val]'(by
            rw [List.length_append, ParityTree.length_leaves, ht1_sz]; simp) =
          (t₀.leaves ++ [q₁, q₂])[(π k).val]'(by
            rw [List.length_append, ParityTree.length_leaves, ht₀_sz]; simp) := by
        simp only [hlv1]
      rw [h1, h2, h3, ht₀_get]
      simp [X₁, π]
    have hperm_fin : List.Perm (t₃.treeCNF q₁' q₂') (parity (m + 4) Xl T' σ₂) :=
      ParityTree.leftComb_treeCNF_perm_parityChain t₃ hlc3 ht₃_sz q₁' q₂' (Xl ∘ σ₂) T'
        (fun i => by
          have h := ht₃_get ⟨i.val, by omega⟩
          rwa [List.getElem_append_left (by rw [ParityTree.length_leaves, ht₃_sz]; exact i.isLt)]
            at h)
        (by
          have h := ht₃_get ⟨m + 2, by omega⟩
          rw [List.getElem_append_right (by rw [ParityTree.length_leaves, ht₃_sz])] at h
          simpa [ParityTree.length_leaves, ht₃_sz] using h)
        (by
          have h := ht₃_get ⟨m + 3, by omega⟩
          have hlen : t₃.leaves.length = m + 2 := by rw [ParityTree.length_leaves, ht₃_sz]
          rw [List.getElem_append_right (by simp [hlen])] at h
          have hsub : m + 3 - t₃.leaves.length = 1 := by omega
          simpa [hsub] using h)
        (fun _ => rfl)
    have htotal_len : (ext3 ++ ext2 ++ ext1).length ≤ 400 * (m + 4) * (Nat.log 2 (m + 4) + 1) := by
      simp only [List.length_append]
      have hstep1 : ext1.length ≤ 48 * (m + 1) := hlen1.trans (Nat.mul_le_mul_left 48 hbal_nls)
      have hstep2 : ext2.length ≤ (m + 4) * (288 * (Nat.log 2 (m + 4) + 1)) := by
        rw [ht1_dep] at hlen2
        exact hlen2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 288 hbal_dep))
      have hstep3 : ext3.length ≤ 48 * (m + 1) := hlen3.trans (Nat.mul_le_mul_left 48 ht₂_nls)
      have hlog_pos : 1 ≤ Nat.log 2 (m + 4) + 1 := Nat.succ_pos _
      nlinarith
    refine ⟨T', ext3 ++ ext2 ++ ext1, f3, by omega,
      by simpa only [List.append_assoc] using hp3, htotal_len,
      by simpa only [List.append_assoc] using hfr3, hT'_inj, hT'_prov, fun cl hcl => ?_⟩
    have hmem_t3 : cl ∈ t₃.treeCNF q₁' q₂' := hperm_fin.symm.subset hcl
    simp only [ParityTree.treeCNF_eq, List.mem_append] at hmem_t3
    rcases hmem_t3 with htop | hcl_t3
    · simpa only [List.append_assoc] using ht3_cnf.1 cl htop
    · simpa only [List.append_assoc] using ht3_cnf.2.clauses_covered cl hcl_t3

end ERReordering

end Papers.arxiv_2402_00542
