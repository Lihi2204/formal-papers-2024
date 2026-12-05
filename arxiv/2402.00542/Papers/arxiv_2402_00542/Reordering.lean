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


public import Papers.arxiv_2402_00542.DRATTreeOps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# O(n log n) Parity Reordering in DRAT⁻ and DRAT

This module formalizes Lemma `\label{reordering}` (Section *Sorting and Upper Bounds*, lines
1006–1019 of `arXiv:2402.00542`) in DRAT⁻ and DRAT:

* `DRATPerm`: clause-permutation-invariant bounded DRAT⁻ derivations.
* `flattenToLeftComb_dratMinus` & `unflattenFromLeftComb_dratMinus`: `≤ 40 * m` DRAT⁻ steps
  between any left comb and any tree shape of size `m`.
* `swapAtPath_dratMinus` & `swapAnyTwo_dratMinus`: top-down leaf swaps in `O(depth)` DRAT⁻ steps.
* `reordering_dratMinus`: transforms `parity n X S σ₁ ++ F` into `parity n X (S ∘ π_S) σ₂ ++ F` in
  `≤ 300 * n * (Nat.log 2 n + 1) + 8` DRAT⁻ steps (zero new variables).
* **Lemma `\label{reordering}` (`lemma_reordering`)**: transforms `parity n X S σ₁ ++ F` into
  `parity n X T σ₂ ++ F` (for disjoint `X, S, T` with `S, T` absent from `F`) in
  `≤ 340 * n * (Nat.log 2 n + 1) + 8` DRAT steps.
-/

public section

namespace Papers.arxiv_2402_00542

open Cslib Cslib.Logic.PL

/-! ### DRAT⁻ Parity Tree Rotations, Swaps, and Lemma `\label{reordering}` -/

section ReorderingHelpers

variable {V : Type*}

/-- Helper: given `List.Perm l ((List.finRange k).map S)` with `S` injective, extract a
permutation `π_S : Equiv.Perm (Fin k)` such that `l[j] = S (π_S j)`. -/
private theorem perm_finRange_map_equiv {k : ℕ} {S : Fin k → V} (hS : Function.Injective S)
    {l : List V} (hp : List.Perm l ((List.finRange k).map S)) :
    ∃ π_S : Equiv.Perm (Fin k),
      ∀ j : Fin k, l[j.val]'(by rw [hp.length_eq]; simp) = S (π_S j) := by
  have hlen : l.length = k := by rw [hp.length_eq]; simp
  have hmem : ∀ j : Fin k, ∃ i : Fin k, S i = l[j.val]'(by omega) := fun j => by
    have h := hp.mem_iff.1 (List.getElem_mem (by omega : j.val < l.length))
    obtain ⟨i, -, hi⟩ := List.mem_map.1 h
    exact ⟨i, hi⟩
  choose f hf using hmem
  have hnod : l.Nodup := hp.nodup_iff.2 ((List.nodup_finRange k).map hS)
  have hinj : Function.Injective f := by
    intro j₁ j₂ heq
    have hget : l[j₁.val]'(by omega) = l[j₂.val]'(by omega) := by
      rw [← hf j₁, ← hf j₂, heq]
    rw [List.nodup_iff_injective_getElem] at hnod
    have hfin := @hnod ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ hget
    exact Fin.ext (congrArg (Fin.val (n := l.length)) hfin)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj),
    fun j => (hf j).symm⟩

end ReorderingHelpers

section DRATReordering

variable {V : Type*} [DecidableEq V]

/-- Swap any two positions `i, j : Fin (m + 4)` in the literal tuple `t.leaves ++ [q₁, q₂]`
in `≤ 192 * t.depth + 24` DRAT⁻ steps, keeping `t.auxVars` and tree shape unchanged. -/
private theorem swapAnyTwo_dratMinus {allowed : Finset V} {m : ℕ}
    (t : ParityTree V) (hsz : t.size = m + 2) (hv : t.Valid)
    (q₁ q₂ : Literal V) {F : CNF V}
    (hq₁₂ : q₁.1 ≠ q₂.1)
    (hlv_q : ∀ l ∈ t.leaves, l.1 ≠ q₁.1 ∧ l.1 ≠ q₂.1)
    (haux_q : ∀ p ∈ t.auxVars, p ≠ q₁.1 ∧ p ≠ q₂.1 ∧ ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p)
    (hallow_aux : ∀ p ∈ t.auxVars, p ∈ allowed)
    (hallow_lv : ∀ l ∈ t.leaves, l.1 ∈ allowed)
    (hallow_q : q₁.1 ∈ allowed ∧ q₂.1 ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed)
    (i j : Fin (m + 4)) :
    ∃ (t' : ParityTree V) (q₁' q₂' : Literal V) (hsh : t.SameShape t'),
      t'.Valid ∧ t'.auxVars = t.auxVars ∧
      (∀ k : Fin (m + 4),
        (t'.leaves ++ [q₁', q₂'])[k.val]'(by
          rw [List.length_append, ParityTree.length_leaves, ← hsh.size_eq]; simp [hsz]) =
        (t.leaves ++ [q₁, q₂])[(Equiv.swap i j k).val]'(by
          rw [List.length_append, ParityTree.length_leaves]; simp [hsz])) ∧
      DRATPerm allowed (t.treeCNF q₁ q₂ ++ F) (t'.treeCNF q₁' q₂' ++ F)
        (192 * t.depth + 24) := by
  -- Helper: swapping `q₁` and `q₂` in 8 DRAT⁻ steps.
  have hswapTop : ∀ (u : ParityTree V) (a b : Literal V),
      (∀ p ∈ u.auxVars, p ∈ allowed) → (∀ l ∈ u.leaves, l.1 ∈ allowed) →
      a.1 ∈ allowed → b.1 ∈ allowed →
      DRATPerm allowed (u.treeCNF a b ++ F) (u.treeCNF b a ++ F) 8 := fun u a b ha hl hA hB => by
    simp only [ParityTree.treeCNF_eq, List.append_assoc]
    exact xor3_perm_dratMinus (List.Perm.cons u.rootLit (List.Perm.swap b a []))
      ⟨allow_rootLit_of_allow_tree ha hl, hA, hB⟩
      (fun cl hcl l hl' => (List.mem_append.1 hcl).elim
        (fun h => allow_clauses_of_allow_tree ha hl cl h l hl') (hallow_F cl · l hl'))
  -- Helper: swapping leaf `k < m + 2` with `q₁` in `≤ 64 * t.depth + 8` steps.
  have hswapLeafQ1 : ∀ (u : ParityTree V) (a b : Literal V) (k : ℕ) (hk : k < u.size),
      u.Valid → a.1 ≠ b.1 → (∀ l ∈ u.leaves, l.1 ≠ a.1 ∧ l.1 ≠ b.1) →
      (∀ p ∈ u.auxVars, p ≠ a.1 ∧ p ≠ b.1 ∧ ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p) →
      (∀ p ∈ u.auxVars, p ∈ allowed) → (∀ l ∈ u.leaves, l.1 ∈ allowed) →
      a.1 ∈ allowed ∧ b.1 ∈ allowed →
      let u' := u.setLeaf (u.pathToIdx k) a
      let a' := u.leaves[k]'(by rw [ParityTree.length_leaves]; exact hk)
      u.SameShape u' ∧ u'.Valid ∧ u'.auxVars = u.auxVars ∧ u'.leaves = u.leaves.set k a ∧
      a'.1 ≠ b.1 ∧ (∀ l ∈ u'.leaves, l.1 ≠ a'.1 ∧ l.1 ≠ b.1) ∧
      (∀ p ∈ u'.auxVars, p ≠ a'.1 ∧ p ≠ b.1 ∧ ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p) ∧
      (∀ l ∈ u'.leaves, l.1 ∈ allowed) ∧ a'.1 ∈ allowed ∧
      DRATPerm allowed (u.treeCNF a b ++ F) (u'.treeCNF a' b ++ F) (64 * u.depth + 8) := by
    intro u a b k hk huv hab hlu hau haU hlU habA
    let u' := u.setLeaf (u.pathToIdx k) a
    let a' := u.leaves[k]'(by rw [ParityTree.length_leaves]; exact hk)
    have hlv' : u'.leaves = u.leaves.set k a := u.setLeaf_pathToIdx_leaves hk a
    have hget : u.getLeaf (u.pathToIdx k) a = a' := u.getLeaf_pathToIdx hk a
    have ha'_mem : a' ∈ u.leaves := List.getElem_mem _
    have huv' : u'.Valid := u.setLeaf_valid huv hk (fun p hp => (hau p hp).1)
      (fun l hl => (hlu l hl).1)
    have hder := swapAtPath_dratMinus u (u.pathToIdx_valid hk) huv hab hlu hau haU hlU habA hallow_F
    rw [hget] at hder
    have hlen := u.pathToIdx_length_le_depth k
    refine ⟨u.setLeaf_sameShape _ _, huv', u.setLeaf_auxVars _ _, hlv', (hlu a' ha'_mem).2, ?_,
      fun p hp => ?_, fun l hl => ?_, hlU a' ha'_mem, hder.mono (by omega)⟩
    · intro l hl
      rw [hlv'] at hl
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
    · rw [u.setLeaf_auxVars] at hp
      exact ⟨huv.2.2 p hp a' ha'_mem, (hau p hp).2.1, (hau p hp).2.2⟩
    · rw [hlv'] at hl
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hl
      simp only [List.length_set] at hr
      by_cases hrk : r = k
      · subst hrk; rw [List.getElem_set_self]; exact habA.1
      · rw [List.getElem_set_ne (Ne.symm hrk)]; exact hlU _ (List.getElem_mem hr)
  -- Helper for indexing into `L ++ [a, b]`.
  have hget_ext : ∀ (L : List (Literal V)) (hL : L.length = m + 2) (a b : Literal V)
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
  by_cases hij : i = j
  · subst hij
    exact ⟨t, q₁, q₂, ParityTree.SameShape.refl t, hv, rfl, fun k => by simp,
      (DRATPerm.refl _).mono (Nat.zero_le _)⟩
  -- Split cases on whether `i, j < m + 2` or in `{m + 2, m + 3}`.
  by_cases hi : i.val < m + 2 <;> by_cases hj : j.val < m + 2
  · -- Both `i, j` are leaves of `t` (`i ≠ j`): 3 `swapAtPath` calls (`i`, `j`, `i`)!
    have hi_ne_j : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have h1 := hswapLeafQ1 t q₁ q₂ i.val (by omega) hv hq₁₂ hlv_q haux_q hallow_aux hallow_lv
      hallow_q
    set t₁ := t.setLeaf (t.pathToIdx i.val) q₁
    set a₁ := t.leaves[i.val]'(by rw [ParityTree.length_leaves]; omega)
    have h2 := hswapLeafQ1 t₁ a₁ q₂ j.val (by rw [← h1.1.size_eq]; omega) h1.2.1 h1.2.2.2.2.1
      h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.1
      (fun p hp => hallow_aux p (h1.2.2.1 ▸ hp)) h1.2.2.2.2.2.2.2.1
      ⟨h1.2.2.2.2.2.2.2.2.1, hallow_q.2⟩
    set t₂ := t₁.setLeaf (t₁.pathToIdx j.val) a₁
    set a₂ := t₁.leaves[j.val]'(by rw [ParityTree.length_leaves, ← h1.1.size_eq]; omega)
    have h3 := hswapLeafQ1 t₂ a₂ q₂ i.val
      (by rw [← h2.1.size_eq, ← h1.1.size_eq]; omega) h2.2.1 h2.2.2.2.2.1
      h2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1
      (fun p hp => hallow_aux p (h1.2.2.1 ▸ h2.2.2.1 ▸ hp)) h2.2.2.2.2.2.2.2.1
      ⟨h2.2.2.2.2.2.2.2.2.1, hallow_q.2⟩
    set t₃ := t₂.setLeaf (t₂.pathToIdx i.val) a₂
    set a₃ := t₂.leaves[i.val]'(by
      rw [ParityTree.length_leaves, ← h2.1.size_eq, ← h1.1.size_eq]; omega)
    have ha₂_eq : a₂ = t.leaves[j.val]'(by rw [ParityTree.length_leaves]; omega) := by
      simp only [a₂, h1.2.2.2.1, List.getElem_set_ne hi_ne_j]
    have ha₃_eq : a₃ = q₁ := by
      simp only [a₃, h2.2.2.2.1, List.getElem_set_ne (Ne.symm hi_ne_j), h1.2.2.2.1,
        List.getElem_set_self]
    have hsh : t.SameShape t₃ := (h1.1.trans h2.1).trans h3.1
    have hlv3 : t₃.leaves = ((t.leaves.set i.val q₁).set j.val a₁).set i.val a₂ := by
      rw [h3.2.2.2.1, h2.2.2.2.1, h1.2.2.2.1]
    have hdep1 : t₁.depth = t.depth := h1.1.depth_eq.symm
    have hdep2 : t₂.depth = t.depth := (h1.1.trans h2.1).depth_eq.symm
    refine ⟨t₃, a₃, q₂, hsh, h3.2.1, by rw [h3.2.2.1, h2.2.2.1, h1.2.2.1], fun k => ?_,
      ((h1.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2).trans
        h3.2.2.2.2.2.2.2.2.2).mono (by omega)⟩
    have ht3_len : t₃.leaves.length = m + 2 := by
      rw [ParityTree.length_leaves, ← hsh.size_eq, hsz]
    have ht_len : t.leaves.length = m + 2 := by rw [ParityTree.length_leaves, hsz]
    rw [hget_ext t₃.leaves ht3_len, hget_ext t.leaves ht_len]
    by_cases hki : k = i
    · subst hki
      simp only [hi, ↓reduceDIte, Equiv.swap_apply_left, hj, hlv3, List.getElem_set_self, ha₂_eq]
    · by_cases hkj : k = j
      · subst hkj
        simp only [hj, ↓reduceDIte, Equiv.swap_apply_right, hi, hlv3,
          List.getElem_set_ne hi_ne_j, List.getElem_set_self, a₁]
      · have hne1 : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
        have hne2 : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
        rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        split_ifs with hk1 hk2
        · simp only [hlv3, List.getElem_set_ne hne1, List.getElem_set_ne hne2]
        · exact ha₃_eq
        · rfl
  · -- `i < m + 2`, `j ∈ {m + 2, m + 3}`.
    have ht_len : t.leaves.length = m + 2 := by rw [ParityTree.length_leaves, hsz]
    by_cases hj2 : j.val = m + 2
    · -- Swap leaf `i` with `q₁` directly (1 `swapAtPath`).
      have h1 := hswapLeafQ1 t q₁ q₂ i.val (by omega) hv hq₁₂ hlv_q haux_q hallow_aux hallow_lv
        hallow_q
      set t₁ := t.setLeaf (t.pathToIdx i.val) q₁
      set a₁ := t.leaves[i.val]'(by rw [ParityTree.length_leaves]; omega)
      refine ⟨t₁, a₁, q₂, h1.1, h1.2.1, h1.2.2.1, fun k => ?_,
        h1.2.2.2.2.2.2.2.2.2.mono (by omega)⟩
      have ht1_len : t₁.leaves.length = m + 2 := by
        rw [ParityTree.length_leaves, ← h1.1.size_eq, hsz]
      rw [hget_ext t₁.leaves ht1_len, hget_ext t.leaves ht_len]
      by_cases hki : k = i
      · subst hki; simp [hi, hj2, h1.2.2.2.1]
      · by_cases hkj : k = j
        · subst hkj; simp [hj2, hi, a₁]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          have hne : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
          split_ifs with hk1 hk2
          · simp [h1.2.2.2.1, List.getElem_set_ne hne]
          · exact absurd (Fin.ext (hk2.trans hj2.symm)) hkj
          · rfl
    · -- `j = m + 3`: `swapTop` → `swapAtPath i` → `swapTop`!
      have hj3 : j.val = m + 3 := by omega
      have hs0 := hswapTop t q₁ q₂ hallow_aux hallow_lv hallow_q.1 hallow_q.2
      have h1 := hswapLeafQ1 t q₂ q₁ i.val (by omega) hv hq₁₂.symm
        (fun l hl => (hlv_q l hl).symm)
        (fun p hp => ⟨(haux_q p hp).2.1, (haux_q p hp).1, (haux_q p hp).2.2⟩)
        hallow_aux hallow_lv hallow_q.symm
      set t₁ := t.setLeaf (t.pathToIdx i.val) q₂
      set a₁ := t.leaves[i.val]'(by rw [ParityTree.length_leaves]; omega)
      have hs2 := hswapTop t₁ a₁ q₁ (fun p hp => hallow_aux p (h1.2.2.1 ▸ hp))
        h1.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.1 hallow_q.1
      refine ⟨t₁, q₁, a₁, h1.1, h1.2.1, h1.2.2.1, fun k => ?_,
        ((hs0.trans h1.2.2.2.2.2.2.2.2.2).trans hs2).mono (by omega)⟩
      have ht1_len : t₁.leaves.length = m + 2 := by
        rw [ParityTree.length_leaves, ← h1.1.size_eq, hsz]
      rw [hget_ext t₁.leaves ht1_len, hget_ext t.leaves ht_len]
      by_cases hki : k = i
      · subst hki; simp [hi, hj, hj2, h1.2.2.2.1]
      · by_cases hkj : k = j
        · subst hkj; simp [hj, hj2, hi, a₁]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          have hne : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
          split_ifs with hk1 hk2
          · simp [h1.2.2.2.1, List.getElem_set_ne hne]
          · rfl
          · have : k.val = m + 3 := by omega
            exact absurd (Fin.ext (this.trans hj3.symm)) hkj
  · -- `i ∈ {m + 2, m + 3}`, `j < m + 2` (symmetric to previous case).
    have ht_len : t.leaves.length = m + 2 := by rw [ParityTree.length_leaves, hsz]
    by_cases hi2 : i.val = m + 2
    · have h1 := hswapLeafQ1 t q₁ q₂ j.val (by omega) hv hq₁₂ hlv_q haux_q hallow_aux hallow_lv
        hallow_q
      set t₁ := t.setLeaf (t.pathToIdx j.val) q₁
      set a₁ := t.leaves[j.val]'(by rw [ParityTree.length_leaves]; omega)
      refine ⟨t₁, a₁, q₂, h1.1, h1.2.1, h1.2.2.1, fun k => ?_,
        h1.2.2.2.2.2.2.2.2.2.mono (by omega)⟩
      have ht1_len : t₁.leaves.length = m + 2 := by
        rw [ParityTree.length_leaves, ← h1.1.size_eq, hsz]
      rw [hget_ext t₁.leaves ht1_len, hget_ext t.leaves ht_len]
      by_cases hki : k = i
      · subst hki; simp [hi2, hj, a₁]
      · by_cases hkj : k = j
        · subst hkj; simp [hj, hi2, h1.2.2.2.1]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
          split_ifs with hk1 hk2
          · simp [h1.2.2.2.1, List.getElem_set_ne hne]
          · exact absurd (Fin.ext (hk2.trans hi2.symm)) hki
          · rfl
    · have hi3 : i.val = m + 3 := by omega
      have hs0 := hswapTop t q₁ q₂ hallow_aux hallow_lv hallow_q.1 hallow_q.2
      have h1 := hswapLeafQ1 t q₂ q₁ j.val (by omega) hv hq₁₂.symm
        (fun l hl => (hlv_q l hl).symm)
        (fun p hp => ⟨(haux_q p hp).2.1, (haux_q p hp).1, (haux_q p hp).2.2⟩)
        hallow_aux hallow_lv hallow_q.symm
      set t₁ := t.setLeaf (t.pathToIdx j.val) q₂
      set a₁ := t.leaves[j.val]'(by rw [ParityTree.length_leaves]; omega)
      have hs2 := hswapTop t₁ a₁ q₁ (fun p hp => hallow_aux p (h1.2.2.1 ▸ hp))
        h1.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.1 hallow_q.1
      refine ⟨t₁, q₁, a₁, h1.1, h1.2.1, h1.2.2.1, fun k => ?_,
        ((hs0.trans h1.2.2.2.2.2.2.2.2.2).trans hs2).mono (by omega)⟩
      have ht1_len : t₁.leaves.length = m + 2 := by
        rw [ParityTree.length_leaves, ← h1.1.size_eq, hsz]
      rw [hget_ext t₁.leaves ht1_len, hget_ext t.leaves ht_len]
      by_cases hki : k = i
      · subst hki; simp [hi, hi2, hj, a₁]
      · by_cases hkj : k = j
        · subst hkj; simp [hj, hi, hi2, h1.2.2.2.1]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
          split_ifs with hk1 hk2
          · simp [h1.2.2.2.1, List.getElem_set_ne hne]
          · rfl
          · have : k.val = m + 3 := by omega
            exact absurd (Fin.ext (this.trans hi3.symm)) hki
  · -- Both `i, j ∈ {m + 2, m + 3}` and `i ≠ j`: single `swapTop` (8 steps)!
    have ht_len : t.leaves.length = m + 2 := by rw [ParityTree.length_leaves, hsz]
    refine ⟨t, q₂, q₁, ParityTree.SameShape.refl t, hv, rfl, fun k => ?_,
      (hswapTop t q₁ q₂ hallow_aux hallow_lv hallow_q.1 hallow_q.2).mono (by omega)⟩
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
        have hklt : k.val < m + 2 := by
          rcases hcases with ⟨hi2, hj3⟩ | ⟨hi3, hj2⟩
          · have h1 : k.val ≠ m + 2 := fun h => hki (Fin.ext (h.trans hi2.symm))
            have h2 : k.val ≠ m + 3 := fun h => hkj (Fin.ext (h.trans hj3.symm))
            omega
          · have h1 : k.val ≠ m + 3 := fun h => hki (Fin.ext (h.trans hi3.symm))
            have h2 : k.val ≠ m + 2 := fun h => hkj (Fin.ext (h.trans hj2.symm))
            omega
        simp [hklt]

/-- Apply any permutation `π ∈ Equiv.Perm (Fin (m + 4))` to the literal tuple
`t.leaves ++ [q₁, q₂]` in at most `(m + 4) * (192 * t.depth + 24)` DRAT⁻ steps, keeping
`t.auxVars` and tree shape unchanged. -/
private theorem applyPerm_dratMinus {allowed : Finset V} {m : ℕ}
    (t : ParityTree V) (hsz : t.size = m + 2) (hv : t.Valid)
    (q₁ q₂ : Literal V) {F : CNF V}
    (hq₁₂ : q₁.1 ≠ q₂.1)
    (hlv_q : ∀ l ∈ t.leaves, l.1 ≠ q₁.1 ∧ l.1 ≠ q₂.1)
    (haux_q : ∀ p ∈ t.auxVars, p ≠ q₁.1 ∧ p ≠ q₂.1 ∧ ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p)
    (hallow_aux : ∀ p ∈ t.auxVars, p ∈ allowed)
    (hallow_lv : ∀ l ∈ t.leaves, l.1 ∈ allowed)
    (hallow_q : q₁.1 ∈ allowed ∧ q₂.1 ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed)
    (π : Equiv.Perm (Fin (m + 4))) :
    ∃ (t' : ParityTree V) (q₁' q₂' : Literal V) (hsh : t.SameShape t'),
      t'.Valid ∧ t'.auxVars = t.auxVars ∧
      (∀ k : Fin (m + 4),
        (t'.leaves ++ [q₁', q₂'])[k.val]'(by
          rw [List.length_append, ParityTree.length_leaves, ← hsh.size_eq]; simp [hsz]) =
        (t.leaves ++ [q₁, q₂])[(π k).val]'(by
          rw [List.length_append, ParityTree.length_leaves]; simp [hsz])) ∧
      DRATPerm allowed (t.treeCNF q₁ q₂ ++ F) (t'.treeCNF q₁' q₂' ++ F)
        ((m + 4) * (192 * t.depth + 24)) := by
  obtain ⟨sw, hsw_len, hsw_eq⟩ := exists_swap_list_perm (m + 4) π
  have hfold : ∀ (ls : List (Fin (m + 4) × Fin (m + 4)))
      (u : ParityTree V) (hu_sz : u.size = m + 2) (huv : u.Valid) (a b : Literal V)
      (hab : a.1 ≠ b.1) (hlv : ∀ l ∈ u.leaves, l.1 ≠ a.1 ∧ l.1 ≠ b.1)
      (haux : ∀ p ∈ u.auxVars, p ≠ a.1 ∧ p ≠ b.1 ∧ ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p)
      (haU : ∀ p ∈ u.auxVars, p ∈ allowed) (hlU : ∀ l ∈ u.leaves, l.1 ∈ allowed)
      (habA : a.1 ∈ allowed ∧ b.1 ∈ allowed),
      ∃ (u' : ParityTree V) (a' b' : Literal V) (hsh : u.SameShape u'),
        u'.Valid ∧ u'.auxVars = u.auxVars ∧
        (∀ k : Fin (m + 4),
          (u'.leaves ++ [a', b'])[k.val]'(by
            rw [List.length_append, ParityTree.length_leaves, ← hsh.size_eq]
            simp [hu_sz]) =
          (u.leaves ++ [a, b])[(ls.foldl (fun ρ p => (Equiv.swap p.1 p.2).trans ρ)
              (Equiv.refl _) k).val]'(by
            rw [List.length_append, ParityTree.length_leaves]; simp [hu_sz])) ∧
        DRATPerm allowed (u.treeCNF a b ++ F) (u'.treeCNF a' b' ++ F)
          (ls.length * (192 * u.depth + 24)) := by
    intro ls
    induction ls with
    | nil =>
      intro u _ huv a b _ _ _ _ _ _
      exact ⟨u, a, b, ParityTree.SameShape.refl u, huv, rfl, fun _ => rfl,
        by simpa using DRATPerm.refl (allowed := allowed) (u.treeCNF a b ++ F)⟩
    | cons p rest ih =>
      intro u hu_sz huv a b hab hlv haux haU hlU habA
      obtain ⟨u₁, a₁, b₁, hsh₁, huv₁, haux₁, hvec₁, hder₁⟩ :=
        swapAnyTwo_dratMinus u hu_sz huv a b hab hlv haux haU hlU habA hallow_F p.1 p.2
      have hu₁_sz : u₁.size = m + 2 := (hsh₁.size_eq.symm).trans hu_sz
      have hlen_u : (u.leaves ++ [a, b]).length = m + 4 := by
        rw [List.length_append, ParityTree.length_leaves, hu_sz]; rfl
      have hlen_u1 : (u₁.leaves ++ [a₁, b₁]).length = m + 4 := by
        rw [List.length_append, ParityTree.length_leaves, hu₁_sz]; rfl
      have hnod_u : ((u.leaves ++ [a, b]).map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨huv.2.1, ?_, fun x hx y hy => ?_⟩
        · simp [hab]
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact (hlv l hl).1
          · exact (hlv l hl).2
      have hnod_u1 : ((u₁.leaves ++ [a₁, b₁]).map Prod.fst).Nodup := by
        rw [List.nodup_iff_injective_getElem] at hnod_u ⊢
        intro i j hij
        have hi : i.val < m + 4 := Nat.lt_of_lt_of_eq i.isLt (by rw [List.length_map, hlen_u1])
        have hj : j.val < m + 4 := Nat.lt_of_lt_of_eq j.isLt (by rw [List.length_map, hlen_u1])
        have hlen_map : ((u.leaves ++ [a, b]).map Prod.fst).length = m + 4 := by
          rw [List.length_map, hlen_u]
        have heq1 : ((u.leaves ++ [a, b]).map Prod.fst)[(Equiv.swap p.1 p.2 ⟨i.val, hi⟩).val]'(by
            rw [hlen_map]; exact (Equiv.swap p.1 p.2 ⟨i.val, hi⟩).isLt) =
            ((u.leaves ++ [a, b]).map Prod.fst)[(Equiv.swap p.1 p.2 ⟨j.val, hj⟩).val]'(by
            rw [hlen_map]; exact (Equiv.swap p.1 p.2 ⟨j.val, hj⟩).isLt) := by
          have hi_eq := congrArg Prod.fst (hvec₁ ⟨i.val, hi⟩)
          have hj_eq := congrArg Prod.fst (hvec₁ ⟨j.val, hj⟩)
          simp only [List.getElem_map] at hij ⊢
          rw [← hi_eq, ← hj_eq]
          exact hij
        have hidx := @hnod_u
          ⟨(Equiv.swap p.1 p.2 ⟨i.val, hi⟩).val,
            by rw [hlen_map]; exact (Equiv.swap p.1 p.2 ⟨i.val, hi⟩).isLt⟩
          ⟨(Equiv.swap p.1 p.2 ⟨j.val, hj⟩).val,
            by rw [hlen_map]; exact (Equiv.swap p.1 p.2 ⟨j.val, hj⟩).isLt⟩ heq1
        have hfin : Equiv.swap p.1 p.2 ⟨i.val, hi⟩ = Equiv.swap p.1 p.2 ⟨j.val, hj⟩ :=
          Fin.ext (congrArg (Fin.val (n := ((u.leaves ++ [a, b]).map Prod.fst).length)) hidx)
        exact Fin.ext (congrArg (Fin.val (n := m + 4)) ((Equiv.swap p.1 p.2).injective hfin))
      have hmem_u1 : ∀ l ∈ u₁.leaves ++ [a₁, b₁], l ∈ u.leaves ++ [a, b] := fun l hl => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hl
        have hk' : k < m + 4 := by omega
        rw [hvec₁ ⟨k, hk'⟩]
        exact List.getElem_mem _
      have hab₁ : a₁.1 ≠ b₁.1 := by
        rw [List.map_append, List.nodup_append] at hnod_u1
        simpa using hnod_u1.2.1
      have hlv₁ : ∀ l ∈ u₁.leaves, l.1 ≠ a₁.1 ∧ l.1 ≠ b₁.1 := by
        rw [List.map_append, List.nodup_append] at hnod_u1
        intro l hl
        exact ⟨hnod_u1.2.2 l.1 (List.mem_map.2 ⟨l, hl, rfl⟩) a₁.1 (by simp),
          hnod_u1.2.2 l.1 (List.mem_map.2 ⟨l, hl, rfl⟩) b₁.1 (by simp)⟩
      have haux_mem_ne : ∀ q ∈ u.auxVars, ∀ l ∈ u.leaves ++ [a, b], q ≠ l.1 := fun q hq l hl => by
        rcases List.mem_append.1 hl with h | h
        · exact huv.2.2 q hq l h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact (haux q hq).1
          · exact (haux q hq).2.1
      have haux₁' : ∀ q ∈ u₁.auxVars, q ≠ a₁.1 ∧ q ≠ b₁.1 ∧ ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ q := by
        intro q hq
        rw [haux₁] at hq
        exact ⟨haux_mem_ne q hq a₁ (hmem_u1 a₁ (by simp)),
          haux_mem_ne q hq b₁ (hmem_u1 b₁ (by simp)), (haux q hq).2.2⟩
      have hallow_mem : ∀ l ∈ u.leaves ++ [a, b], l.1 ∈ allowed := fun l hl => by
        rcases List.mem_append.1 hl with h | h
        · exact hlU l h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact habA.1
          · exact habA.2
      obtain ⟨u₂, a₂, b₂, hsh₂, huv₂, haux₂, hvec₂, hder₂⟩ := ih u₁ hu₁_sz huv₁ a₁ b₁ hab₁ hlv₁
        haux₁' (fun q hq => haU q (haux₁ ▸ hq))
        (fun l hl => hallow_mem l (hmem_u1 l (List.mem_append_left _ hl)))
        ⟨hallow_mem a₁ (hmem_u1 a₁ (by simp)), hallow_mem b₁ (hmem_u1 b₁ (by simp))⟩
      have hfold_init : ∀ (ks : List (Fin (m + 4) × Fin (m + 4))) (ρ₀ : Equiv.Perm (Fin (m + 4))),
          ks.foldl (fun ρ q => (Equiv.swap q.1 q.2).trans ρ) ρ₀ =
            (ks.foldl (fun ρ q => (Equiv.swap q.1 q.2).trans ρ) (Equiv.refl _)).trans ρ₀ := by
        intro ks
        induction ks with
        | nil => intro ρ₀; ext x; simp
        | cons q ks ihk =>
          intro ρ₀
          simp only [List.foldl_cons]
          rw [ihk ((Equiv.swap q.1 q.2).trans ρ₀), ihk ((Equiv.swap q.1 q.2).trans (Equiv.refl _))]
          ext x; simp
      have hdep₁ : u₁.depth = u.depth := hsh₁.depth_eq.symm
      refine ⟨u₂, a₂, b₂, hsh₁.trans hsh₂, huv₂, haux₂.trans haux₁, fun k => ?_,
        (hder₁.trans hder₂).mono (by rw [List.length_cons, hdep₁]; ring_nf; omega)⟩
      rw [hvec₂ k, hvec₁]
      congr 1
      simp only [List.foldl_cons]
      rw [hfold_init rest ((Equiv.swap p.1 p.2).trans (Equiv.refl _))]
      simp
  obtain ⟨t', q₁', q₂', hsh, hv', haux', hvec, hder⟩ :=
    hfold sw t hsz hv q₁ q₂ hq₁₂ hlv_q haux_q hallow_aux hallow_lv hallow_q
  refine ⟨t', q₁', q₂', hsh, hv', haux', fun k => by rw [hvec k, hsw_eq],
    hder.mono (Nat.mul_le_mul_right _ hsw_len)⟩

/-- **DRAT⁻ `O(n log n)` parity reordering (zero new variables)**:
for every `n`, injective `X : Fin n → Literal V`, injective `S : Fin (n - 3) → V` disjoint from
`X` and `F`, and any two orderings `σ₁, σ₂ ∈ Equiv.Perm (Fin n)`, there exists a permutation
`π_S ∈ Equiv.Perm (Fin (n - 3))` such that `parity n X S σ₁ ++ F` transforms (up to clause
permutation) into `parity n X (S ∘ π_S) σ₂ ++ F` in at most `300 * n * (Nat.log 2 n + 1) + 8`
DRAT⁻ steps using only variables in `allowed`. -/
theorem reordering_dratMinus {allowed : Finset V} (n : ℕ)
    (X : Fin n → Literal V) (S : Fin (n - 3) → V)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) {F : CNF V}
    (hX_inj : Function.Injective (fun i => (X i).1))
    (hS_inj : Function.Injective S)
    (hXS : ∀ i j, (X i).1 ≠ S j)
    (hSF : ∀ j, ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ S j)
    (hallow_X : ∀ i, (X i).1 ∈ allowed)
    (hallow_S : ∀ j, S j ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) :
    ∃ π_S : Equiv.Perm (Fin (n - 3)),
      DRATPerm allowed (parity n X S σ₁ ++ F) (parity n X (S ∘ π_S) σ₂ ++ F)
        (300 * n * (Nat.log 2 n + 1) + 8) := by
  match n with
  | 0 =>
    exact ⟨Equiv.refl _, (DRATPerm.refl _).mono (Nat.zero_le _)⟩
  | 1 =>
    have hσ : σ₁ = σ₂ := Subsingleton.elim _ _
    subst hσ
    exact ⟨Equiv.refl _, (DRATPerm.refl _).mono (Nat.zero_le _)⟩
  | 2 =>
    refine ⟨Equiv.refl _, ?_⟩
    by_cases h0 : σ₁ 0 = σ₂ 0
    · have hσ : σ₁ = σ₂ := by
        ext i
        fin_cases i
        · exact congrArg Fin.val h0
        · change (σ₁ 1).val = (σ₂ 1).val
          have h1 := σ₁.injective.ne (by decide : (1 : Fin 2) ≠ 0)
          have h2 := σ₂.injective.ne (by decide : (1 : Fin 2) ≠ 0)
          have := (σ₁ 1).isLt; have := (σ₂ 1).isLt
          have h1' : (σ₁ 1).val ≠ (σ₁ 0).val := fun h => h1 (Fin.ext h)
          have h2' : (σ₂ 1).val ≠ (σ₂ 0).val := fun h => h2 (Fin.ext h)
          have h0' : (σ₁ 0).val = (σ₂ 0).val := congrArg Fin.val h0
          omega
      subst hσ
      exact (DRATPerm.refl _).mono (Nat.zero_le _)
    · have h01 : σ₁ 0 = σ₂ 1 := by
        have h2 := σ₂.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        have := (σ₁ 0).isLt; have := (σ₂ 0).isLt; have := (σ₂ 1).isLt
        have hne : (σ₁ 0).val ≠ (σ₂ 0).val := fun h => h0 (Fin.ext h)
        have hne2 : (σ₂ 1).val ≠ (σ₂ 0).val := fun h => h2 (Fin.ext h)
        exact Fin.ext (by omega)
      have h10 : σ₁ 1 = σ₂ 0 := by
        have h1 := σ₁.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        have := (σ₁ 1).isLt; have := (σ₁ 0).isLt; have := (σ₂ 0).isLt
        have hne1 : (σ₁ 1).val ≠ (σ₁ 0).val := fun h => h1 (Fin.ext h)
        have hne : (σ₁ 0).val ≠ (σ₂ 0).val := fun h => h0 (Fin.ext h)
        exact Fin.ext (by omega)
      have hsw := xor2_swap_dratMinus (allowed := allowed) (a := X (σ₁ 0)) (b := X (σ₁ 1)) (F := F)
        ⟨hallow_X _, hallow_X _⟩ hallow_F
      simpa only [parity_eq, parityChain_two, Function.comp_apply, h01, h10] using
        hsw.mono (by omega)
  | 3 =>
    refine ⟨Equiv.refl _, ?_⟩
    have hperm : List.Perm [X (σ₁ 0), X (σ₁ 1), X (σ₁ 2)] [X (σ₂ 0), X (σ₂ 1), X (σ₂ 2)] := by
      have hp_fin : ∀ σ : Equiv.Perm (Fin 3),
          List.Perm [X (σ 0), X (σ 1), X (σ 2)] [X 0, X 1, X 2] := fun σ => by
        have hnd : ([σ 0, σ 1, σ 2] : List (Fin 3)).Nodup := by
          simp [σ.injective.ne]
        have hsub : ∀ i ∈ ([0, 1, 2] : List (Fin 3)), i ∈ [σ 0, σ 1, σ 2] := fun i _ => by
          have := σ.apply_symm_apply i
          generalize hk : σ.symm i = k at *
          fin_cases k <;> simp_all
        have hsub' : ∀ i ∈ ([σ 0, σ 1, σ 2] : List (Fin 3)), i ∈ ([0, 1, 2] : List (Fin 3)) :=
          fun i _ => by fin_cases i <;> simp
        have hp : List.Perm [σ 0, σ 1, σ 2] [0, 1, 2] :=
          (List.perm_ext_iff_of_nodup hnd (by decide)).2 fun i => ⟨hsub' i, hsub i⟩
        exact hp.map X
      exact (hp_fin σ₁).trans (hp_fin σ₂).symm
    have hd := xor3_perm_dratMinus (allowed := allowed) (F := F) hperm
      ⟨hallow_X _, hallow_X _, hallow_X _⟩ hallow_F
    simpa only [parity_eq, parityChain_three, Function.comp_apply] using hd.mono (by omega)
  | m + 4 =>
    let ls₀ : List (Literal V) := (List.finRange (m + 2)).map fun i => X (σ₁ ⟨i.val, by omega⟩)
    let ts₀ : List V := (List.finRange (m + 1)).map S
    have hlen₀ : ls₀.length = ts₀.length + 1 := by simp [ls₀, ts₀]
    let t₀ : ParityTree V := ParityTree.buildLeftComb ls₀ ts₀ hlen₀
    let q₁ : Literal V := X (σ₁ ⟨m + 2, by omega⟩)
    let q₂ : Literal V := X (σ₁ ⟨m + 3, by omega⟩)
    have ht₀_lc : t₀.IsLeftComb := ParityTree.buildLeftComb_isLeftComb ls₀ ts₀ hlen₀
    have ht₀_lv : t₀.leaves = ls₀ := ParityTree.buildLeftComb_leaves ls₀ ts₀ hlen₀
    have ht₀_aux : t₀.auxVars = ts₀.reverse := ParityTree.buildLeftComb_auxVars ls₀ ts₀ hlen₀
    have ht₀_sz : t₀.size = m + 2 := by rw [← ParityTree.length_leaves, ht₀_lv]; simp [ls₀]
    have ht₀_v : t₀.Valid := by
      refine ⟨?_, ?_, fun p hp l hl => ?_⟩
      · rw [ht₀_aux, List.nodup_reverse]
        exact (List.nodup_finRange _).map hS_inj
      · rw [ht₀_lv, List.map_map]
        exact (List.nodup_finRange _).map fun i j hij => by
          have h := congrArg (Fin.val (n := m + 4)) (σ₁.injective (hX_inj hij))
          exact Fin.ext (by simpa using h)
      · rw [ht₀_aux, List.mem_reverse] at hp
        rw [ht₀_lv] at hl
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
        exact (hXS _ _).symm
    have hp_start : List.Perm (parity (m + 4) X S σ₁ ++ F) (t₀.treeCNF q₁ q₂ ++ F) := by
      refine List.Perm.append_right F ?_
      exact (ParityTree.leftComb_treeCNF_perm_parityChain t₀ ht₀_lc ht₀_sz q₁ q₂ (X ∘ σ₁) S
        (fun i => by simp [ht₀_lv, ls₀]) rfl rfl
        (fun j => by simp [ht₀_aux, ts₀])).symm
    let target := ParityTree.buildBalShape (m + 2) (by omega)
    have htar_sz : t₀.size = target.size := by rw [ht₀_sz, ParityTree.buildBalShape_size]
    have htar_nls : target.nonLeftSpine ≤ m + 1 := by
      have h1 := target.nonLeftSpine_le_auxVars
      have h2 := target.length_auxVars_add_one
      have h3 := ParityTree.buildBalShape_size (m + 2) (by omega)
      omega
    have hallow_t0_aux : ∀ p ∈ t₀.auxVars, p ∈ allowed := fun p hp => by
      rw [ht₀_aux, List.mem_reverse] at hp
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
      exact hallow_S j
    have hallow_t0_lv : ∀ l ∈ t₀.leaves, l.1 ∈ allowed := fun l hl => by
      rw [ht₀_lv] at hl
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
      exact hallow_X _
    have hq₁₂ : q₁.1 ≠ q₂.1 := fun h => by
      have := σ₁.injective (hX_inj h)
      have := congrArg (Fin.val (n := m + 4)) this; dsimp at this; omega
    have hF1_allow : ∀ cl ∈ xor3 t₀.rootLit q₁ q₂ ++ F, ∀ l ∈ cl, l.1 ∈ allowed :=
      fun cl hcl l hl => by
        rcases List.mem_append.1 hcl with h1 | h2
        · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · simpa using allow_rootLit_of_allow_tree hallow_t0_aux hallow_t0_lv
          · simpa using hallow_X _
          · simpa using hallow_X _
        · exact hallow_F cl h2 l hl
    have hF1_aux : ∀ v ∈ t₀.auxVars, v ≠ t₀.rootLit.1 →
        ∀ cl ∈ xor3 t₀.rootLit q₁ q₂ ++ F, ∀ l ∈ cl, l.1 ≠ v := by
      intro v hv hne cl hcl l hl
      rw [ht₀_aux, List.mem_reverse] at hv
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
      rcases List.mem_append.1 hcl with h1 | h2
      · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · simpa using hne.symm
        · simpa using hXS _ _
        · simpa using hXS _ _
      · exact hSF j cl h2 l hl
    obtain ⟨t₁, hsh₁, hv₁, hroot₁, hlv₁, haux₁, hder₁⟩ := unflattenFromLeftComb_dratMinus target t₀
      ht₀_lc htar_sz ht₀_v hF1_aux hallow_t0_aux hallow_t0_lv hF1_allow
    have hder₁' : DRATPerm allowed (t₀.treeCNF q₁ q₂ ++ F) (t₁.treeCNF q₁ q₂ ++ F)
        (40 * target.nonLeftSpine) := by
      have hp1 : List.Perm (t₀.treeCNF q₁ q₂ ++ F)
          (t₀.clauses ++ (xor3 t₀.rootLit q₁ q₂ ++ F)) := by
        simp only [ParityTree.treeCNF_eq, ← List.append_assoc]
        exact List.perm_append_comm.append_right F
      have hp2 : List.Perm (t₁.clauses ++ (xor3 t₀.rootLit q₁ q₂ ++ F))
          (t₁.treeCNF q₁ q₂ ++ F) := by
        simp only [ParityTree.treeCNF_eq, hroot₁, ← List.append_assoc]
        exact List.perm_append_comm.append_right F
      exact (hder₁.of_perm_left hp1).of_perm_right hp2
    have ht₁_sz : t₁.size = m + 2 := (hsh₁.size_eq.symm).trans (ParityTree.buildBalShape_size _ _)
    have ht₁_dep : t₁.depth ≤ Nat.log 2 (m + 4) + 1 := by
      rw [← hsh₁.depth_eq]
      exact (ParityTree.buildBalShape_depth_le (m + 2) (by omega)).trans
        (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
    have hlv₁_q : ∀ l ∈ t₁.leaves, l.1 ≠ q₁.1 ∧ l.1 ≠ q₂.1 := fun l hl => by
      rw [hlv₁, ht₀_lv] at hl
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
      exact ⟨fun h => by
          have := congrArg (Fin.val (n := m + 4)) (σ₁.injective (hX_inj h)); dsimp at this; omega,
        fun h => by
          have := congrArg (Fin.val (n := m + 4)) (σ₁.injective (hX_inj h)); dsimp at this; omega⟩
    have haux₁_q : ∀ p ∈ t₁.auxVars, p ≠ q₁.1 ∧ p ≠ q₂.1 ∧ ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p := by
      intro p hp
      have hp0 := haux₁.mem_iff.1 hp
      rw [ht₀_aux, List.mem_reverse] at hp0
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp0
      exact ⟨(hXS _ _).symm, (hXS _ _).symm, hSF j⟩
    obtain ⟨t₂, q₁', q₂', hsh₂, hv₂, haux₂, hvec₂, hder₂⟩ := applyPerm_dratMinus t₁ ht₁_sz hv₁ q₁ q₂
      hq₁₂ hlv₁_q haux₁_q (fun p hp => hallow_t0_aux p (haux₁.mem_iff.1 hp))
      (fun l hl => hallow_t0_lv l (hlv₁ ▸ hl)) ⟨hallow_X _, hallow_X _⟩ hallow_F (σ₂.trans σ₁.symm)
    have hvec₀ : ∀ k : Fin (m + 4),
        (t₁.leaves ++ [q₁, q₂])[k.val]'(by
          rw [List.length_append, ParityTree.length_leaves, ht₁_sz]; simp) = X (σ₁ k) := by
      intro k
      simp only [hlv₁, ht₀_lv]
      by_cases hk : k.val < m + 2
      · rw [List.getElem_append_left (by simp [ls₀, hk])]; simp [ls₀]
      · rw [List.getElem_append_right (by simp [ls₀]; omega)]
        by_cases hk2 : k.val = m + 2
        · have hk' : k = ⟨m + 2, by omega⟩ := Fin.ext hk2
          simp only [hk', ls₀, List.length_map, List.length_finRange, Nat.sub_self,
            List.getElem_cons_zero, q₁]
        · have hk3 : k.val = m + 3 := by omega
          have hk' : k = ⟨m + 3, by omega⟩ := Fin.ext hk3
          have hsub : m + 3 - ls₀.length = 1 := by simp [ls₀]
          simp only [hk', hsub, List.getElem_cons_succ, List.getElem_cons_zero, q₂]
    have hvec₂_eq : ∀ k : Fin (m + 4),
        (t₂.leaves ++ [q₁', q₂'])[k.val]'(by
          rw [List.length_append, ParityTree.length_leaves, ← hsh₂.size_eq, ht₁_sz]; simp) =
          X (σ₂ k) := by
      intro k
      rw [hvec₂ k, hvec₀]
      simp
    have ht₂_sz : t₂.size = m + 2 := (hsh₂.size_eq.symm).trans ht₁_sz
    have ht₂_nls : t₂.nonLeftSpine ≤ m + 1 := by
      have h1 := t₂.nonLeftSpine_le_auxVars
      have h2 := t₂.length_auxVars_add_one
      omega
    have hallow_t2_aux : ∀ p ∈ t₂.auxVars, p ∈ allowed := fun p hp =>
      hallow_t0_aux p (haux₁.mem_iff.1 (haux₂ ▸ hp))
    have hallow_t2_lv : ∀ l ∈ t₂.leaves, l.1 ∈ allowed := fun l hl => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hl
      have hk2 : k < m + 2 := by rw [ParityTree.length_leaves, ht₂_sz] at hk; exact hk
      have hget := hvec₂_eq ⟨k, by omega⟩
      rw [List.getElem_append_left (by rw [ParityTree.length_leaves, ht₂_sz]; exact hk2)] at hget
      rw [hget]; exact hallow_X _
    have hq₁'_eq : q₁' = X (σ₂ ⟨m + 2, by omega⟩) := by
      have h := hvec₂_eq ⟨m + 2, by omega⟩
      rw [List.getElem_append_right (by rw [ParityTree.length_leaves, ht₂_sz])] at h
      simpa [ParityTree.length_leaves, ht₂_sz] using h
    have hq₂'_eq : q₂' = X (σ₂ ⟨m + 3, by omega⟩) := by
      have h := hvec₂_eq ⟨m + 3, by omega⟩
      have hlen : t₂.leaves.length = m + 2 := by rw [ParityTree.length_leaves, ht₂_sz]
      rw [List.getElem_append_right (by simp [hlen])] at h
      have h1 : m + 3 - t₂.leaves.length = 1 := by omega
      simpa [h1] using h
    have hF2_allow : ∀ cl ∈ xor3 t₂.rootLit q₁' q₂' ++ F, ∀ l ∈ cl, l.1 ∈ allowed :=
      fun cl hcl l hl => by
        rcases List.mem_append.1 hcl with h1 | h2
        · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · simpa using allow_rootLit_of_allow_tree hallow_t2_aux hallow_t2_lv
          · simpa [hq₁'_eq] using hallow_X _
          · simpa [hq₂'_eq] using hallow_X _
        · exact hallow_F cl h2 l hl
    have hF2_aux : ∀ v ∈ t₂.auxVars, v ≠ t₂.rootLit.1 →
        ∀ cl ∈ xor3 t₂.rootLit q₁' q₂' ++ F, ∀ l ∈ cl, l.1 ≠ v := by
      intro v hv hne cl hcl l hl
      have hv0 := haux₁.mem_iff.1 (haux₂ ▸ hv)
      rw [ht₀_aux, List.mem_reverse] at hv0
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv0
      rcases List.mem_append.1 hcl with h1 | h2
      · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · simpa using hne.symm
        · simpa [hq₁'_eq] using hXS _ _
        · simpa [hq₂'_eq] using hXS _ _
      · exact hSF j cl h2 l hl
    obtain ⟨t₃, hlc₃, hv₃, hroot₃, hlv₃, haux₃, hder₃⟩ :=
      flattenToLeftComb_dratMinus t₂ hv₂ hF2_aux hallow_t2_aux hallow_t2_lv hF2_allow
    have hder₃' : DRATPerm allowed (t₂.treeCNF q₁' q₂' ++ F) (t₃.treeCNF q₁' q₂' ++ F)
        (40 * t₂.nonLeftSpine) := by
      have hp1 : List.Perm (t₂.treeCNF q₁' q₂' ++ F)
          (t₂.clauses ++ (xor3 t₂.rootLit q₁' q₂' ++ F)) := by
        simp only [ParityTree.treeCNF_eq, ← List.append_assoc]
        exact List.perm_append_comm.append_right F
      have hp2 : List.Perm (t₃.clauses ++ (xor3 t₂.rootLit q₁' q₂' ++ F))
          (t₃.treeCNF q₁' q₂' ++ F) := by
        simp only [ParityTree.treeCNF_eq, hroot₃, ← List.append_assoc]
        exact List.perm_append_comm.append_right F
      exact (hder₃.of_perm_left hp1).of_perm_right hp2
    have haux₃_perm : List.Perm t₃.auxVars.reverse ts₀ := by
      have hp : List.Perm t₃.auxVars ts₀.reverse :=
        (haux₃.trans (haux₂ ▸ haux₁)).trans (by rw [ht₀_aux])
      exact (List.reverse_perm t₃.auxVars).trans (hp.trans (List.reverse_perm ts₀))
    obtain ⟨π_S, hπ_S⟩ := perm_finRange_map_equiv hS_inj haux₃_perm
    have ht₃_sz : t₃.size = m + 2 := by
      rw [← ParityTree.length_leaves, hlv₃, ParityTree.length_leaves, ht₂_sz]
    have hp_end : List.Perm (t₃.treeCNF q₁' q₂' ++ F) (parity (m + 4) X (S ∘ π_S) σ₂ ++ F) := by
      refine List.Perm.append_right F ?_
      exact ParityTree.leftComb_treeCNF_perm_parityChain t₃ hlc₃ ht₃_sz q₁' q₂' (X ∘ σ₂) (S ∘ π_S)
        (fun i => by
          have h := hvec₂_eq ⟨i.val, by omega⟩
          rw [List.getElem_append_left
            (by rw [ParityTree.length_leaves, ht₂_sz]; exact i.isLt)] at h
          simpa [hlv₃] using h) hq₁'_eq hq₂'_eq hπ_S
    have htotal := (((hder₁'.of_perm_left hp_start).trans hder₂).trans hder₃').of_perm_right hp_end
    refine ⟨π_S, htotal.mono ?_⟩
    have h1 : (m + 4) * (192 * t₁.depth + 24) ≤
        (m + 4) * (192 * (Nat.log 2 (m + 4) + 1) + 24) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht₁_dep) _)
    have h2 : 40 * target.nonLeftSpine + 40 * t₂.nonLeftSpine ≤ 80 * (m + 4) := by omega
    have h3 : (m + 4) * (192 * (Nat.log 2 (m + 4) + 1) + 24) + 80 * (m + 4) ≤
        300 * (m + 4) * (Nat.log 2 (m + 4) + 1) + 8 := by
      have hpos : 1 ≤ Nat.log 2 (m + 4) + 1 := Nat.succ_le_succ (Nat.zero_le _)
      nlinarith
    omega

/-- Replace disjoint auxiliary variables `S'` by `T` in a linear parity chain
`parityChain (m + 4) X S' ++ F` in `32 * (m + 1)` DRAT⁻ steps (one `switching_dratPerm` per
internal Tseitin variable). -/
theorem replaceAuxVars_dratMinus {allowed : Finset V} {m : ℕ}
    (X : Fin (m + 4) → Literal V) (S' T : Fin (m + 1) → V) {F : CNF V}
    (hS'_inj : Function.Injective S') (hT_inj : Function.Injective T)
    (hXS' : ∀ i j, (X i).1 ≠ S' j) (hXT : ∀ i j, (X i).1 ≠ T j)
    (hS'T : ∀ i j, S' i ≠ T j)
    (hS'F : ∀ j, ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ S' j)
    (hTF : ∀ j, ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ T j)
    (hallow_X : ∀ i, (X i).1 ∈ allowed)
    (hallow_S' : ∀ j, S' j ∈ allowed) (hallow_T : ∀ j, T j ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) :
    DRATPerm allowed (parityChain (m + 4) X S' ++ F) (parityChain (m + 4) X T ++ F)
      (32 * (m + 1)) := by
  let H (k : ℕ) : Fin (m + 1) → V := fun j => if j.val < k then T j else S' j
  have hH_allow : ∀ k j, H k j ∈ allowed := fun k j => by
    dsimp only [H]; split_ifs
    · exact hallow_T j
    · exact hallow_S' j
  have hH_ne : ∀ k (j₁ j₂ : Fin (m + 1)), j₁ ≠ j₂ → H k j₁ ≠ H k j₂ := fun k j₁ j₂ hne => by
    dsimp only [H]; split_ifs
    · exact hT_inj.ne hne
    · exact (hS'T j₂ j₁).symm
    · exact hS'T j₁ j₂
    · exact hS'_inj.ne hne
  have hH_ne_T : ∀ k (j₁ j₂ : Fin (m + 1)), j₁.val ≠ k → j₂.val = k → H k j₁ ≠ T j₂ := by
    intro k j₁ j₂ h1 h2
    dsimp only [H]; split_ifs with hlt
    · exact hT_inj.ne (fun h => h1 (by rw [h, h2]))
    · exact hS'T j₁ j₂
  have hstep : ∀ k (hk : k < m + 1),
      DRATPerm allowed (parityChain (m + 4) X (H k) ++ F)
        (parityChain (m + 4) X (H (k + 1)) ++ F) 32 := by
    intro k hk
    let pk : Fin (m + 1) := ⟨k, hk⟩
    let gate (U : Fin (m + 1) → V) (g : Fin (m + 2)) : CNF V :=
      if h0 : g.val = 0 then xor3 (X ⟨0, by omega⟩) (X ⟨1, by omega⟩) (U ⟨0, by omega⟩, true)
      else if hlast : g.val = m + 1 then
        xor3 (U ⟨m, by omega⟩, true) (X ⟨m + 2, by omega⟩) (X ⟨m + 3, by omega⟩)
      else
        xor3 (U ⟨g.val - 1, by omega⟩, true) (X ⟨g.val + 1, by omega⟩) (U ⟨g.val, by omega⟩, true)
    have hpc_perm : ∀ U : Fin (m + 1) → V,
        List.Perm (parityChain (m + 4) X U) ((List.finRange (m + 2)).flatMap (gate U)) := by
      intro U
      rw [parityChain_add_four, List.finRange_succ_last, List.flatMap_append,
        List.flatMap_singleton,
        List.flatMap_map, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      have h0 : gate U (Fin.castSucc (0 : Fin (m + 1))) =
          xor3 (X ⟨0, by omega⟩) (X ⟨1, by omega⟩) (U ⟨0, by omega⟩, true) := by
        simp [gate]
      have hlast : gate U (Fin.last (m + 1)) =
          xor3 (U ⟨m, by omega⟩, true) (X ⟨m + 2, by omega⟩) (X ⟨m + 3, by omega⟩) := by
        simp [gate]
      have hmid : (List.finRange m).flatMap (fun j : Fin m => gate U (Fin.castSucc j.succ)) =
          (List.finRange m).flatMap (fun j : Fin m =>
            xor3 (U ⟨j.val, by omega⟩, true) (X ⟨j.val + 2, by omega⟩)
              (U ⟨j.val + 1, by omega⟩, true)) := by
        refine List.flatMap_congr fun j _ => ?_
        have h1 : (Fin.castSucc j.succ).val ≠ 0 := by simp
        have h2 : (Fin.castSucc j.succ).val ≠ m + 1 := by simp; omega
        dsimp only [gate]
        simp only [h1, h2, ↓reduceDIte]
        congr 2
      rw [h0, hlast, hmid]
      exact List.Perm.refl _
    let g₁ : Fin (m + 2) := ⟨k, by omega⟩
    let g₂ : Fin (m + 2) := ⟨k + 1, by omega⟩
    let others : List (Fin (m + 2)) := (List.finRange (m + 2)).filter fun g => g ≠ g₁ ∧ g ≠ g₂
    have hfr_perm : List.Perm (List.finRange (m + 2)) (g₁ :: g₂ :: others) := by
      have hnd1 : (List.finRange (m + 2)).Nodup := List.nodup_finRange _
      have hg12 : g₁ ≠ g₂ := fun h => by have := congrArg Fin.val h; dsimp [g₁, g₂] at this; omega
      have hnd2 : (g₁ :: g₂ :: others).Nodup := by
        refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hnd1.filter _⟩⟩
        · simp [others, hg12]
        · simp [others]
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).2 fun g => ?_
      simp only [List.mem_finRange, List.mem_cons, others, List.mem_filter, decide_eq_true_eq,
        true_and, true_iff]
      by_cases h1 : g = g₁ <;> by_cases h2 : g = g₂ <;> simp [h1, h2]
    have hgate_eq_others : ∀ g ∈ others, gate (H k) g = gate (H (k + 1)) g := fun g hg => by
      have hne : g ≠ g₁ ∧ g ≠ g₂ := of_decide_eq_true (List.mem_filter.1 hg).2
      have hne1 : g.val ≠ k := fun h => hne.1 (Fin.ext h)
      have hne2 : g.val ≠ k + 1 := fun h => hne.2 (Fin.ext h)
      have hHeq : ∀ j : Fin (m + 1), j.val ≠ k → H k j = H (k + 1) j := fun j hj => by
        dsimp only [H]; split_ifs <;> first | rfl | omega
      dsimp only [gate]
      split_ifs with h0 hlast
      · rw [hHeq ⟨0, by omega⟩ (by dsimp; omega)]
      · rw [hHeq ⟨m, by omega⟩ (by dsimp; omega)]
      · rw [hHeq ⟨g.val - 1, by omega⟩ (by dsimp; omega), hHeq ⟨g.val, by omega⟩ (by dsimp; omega)]
    let a : Literal V :=
      if h0 : k = 0 then X ⟨0, by omega⟩ else (H k ⟨k - 1, by omega⟩, true)
    let b : Literal V :=
      if h0 : k = 0 then X ⟨1, by omega⟩ else X ⟨k + 1, by omega⟩
    let c : Literal V :=
      if hm : k = m then X ⟨m + 2, by omega⟩ else X ⟨k + 2, by omega⟩
    let d : Literal V :=
      if hm : k = m then X ⟨m + 3, by omega⟩ else (H k ⟨k + 1, by omega⟩, true)
    have hHk_pk : H k pk = S' pk := by simp [H, pk]
    have hHk1_pk : H (k + 1) pk = T pk := by simp [H, pk]
    have hHeq_ne : ∀ j : Fin (m + 1), j.val ≠ k → H (k + 1) j = H k j := fun j hj => by
      dsimp only [H]; split_ifs <;> first | rfl | omega
    have hg1_k : gate (H k) g₁ = xor3 a b (S' pk, true) := by
      dsimp only [gate, a, b, g₁]
      by_cases h0 : k = 0
      · subst h0; simp [H, pk]
      · have hlast : k ≠ m + 1 := by omega
        simp only [h0, hlast, ↓reduceDIte]
        exact congrArg (fun v => xor3 (H k ⟨k - 1, by omega⟩, true) (X ⟨k + 1, by omega⟩) (v, true))
          hHk_pk
    have hg1_k1 : gate (H (k + 1)) g₁ = xor3 a b (T pk, true) := by
      dsimp only [gate, a, b, g₁]
      by_cases h0 : k = 0
      · subst h0; simp [H, pk]
      · have hlast : k ≠ m + 1 := by omega
        simp only [h0, hlast, ↓reduceDIte]
        rw [hHeq_ne ⟨k - 1, by omega⟩ (by dsimp; omega)]
        exact congrArg (fun v => xor3 (H k ⟨k - 1, by omega⟩, true) (X ⟨k + 1, by omega⟩) (v, true))
          hHk1_pk
    have hg2_k : gate (H k) g₂ = xor3 (S' pk, true) c d := by
      dsimp only [gate, c, d, g₂]
      have h0 : k + 1 ≠ 0 := by omega
      by_cases hm : k = m
      · subst hm
        simp only [h0, ↓reduceDIte]
        exact congrArg (fun v => xor3 (v, true) (X ⟨k + 2, by omega⟩) (X ⟨k + 3, by omega⟩)) hHk_pk
      · have hlast : k + 1 ≠ m + 1 := by omega
        simp only [h0, hlast, hm, ↓reduceDIte]
        have hsub : (⟨k + 1 - 1, by omega⟩ : Fin (m + 1)) = pk := Fin.ext (by simp [pk])
        rw [hsub, hHk_pk]
    have hg2_k1 : gate (H (k + 1)) g₂ = xor3 (T pk, true) c d := by
      dsimp only [gate, c, d, g₂]
      have h0 : k + 1 ≠ 0 := by omega
      by_cases hm : k = m
      · subst hm
        simp only [h0, ↓reduceDIte]
        exact congrArg (fun v => xor3 (v, true) (X ⟨k + 2, by omega⟩) (X ⟨k + 3, by omega⟩))
          hHk1_pk
      · have hlast : k + 1 ≠ m + 1 := by omega
        simp only [h0, hlast, hm, ↓reduceDIte]
        rw [hHeq_ne ⟨k + 1, by omega⟩ (by dsimp; omega)]
        have hsub : (⟨k + 1 - 1, by omega⟩ : Fin (m + 1)) = pk := Fin.ext (by simp [pk])
        rw [hsub, hHk1_pk]
    let rest := others.flatMap (gate (H k)) ++ F
    have hgate_vars : ∀ g ∈ others, ∀ cl ∈ gate (H k) g, ∀ l ∈ cl,
        l.1 ∈ allowed ∧ l.1 ≠ S' pk ∧ l.1 ≠ T pk := by
      intro g hg cl hcl l hl
      have hne : g ≠ g₁ ∧ g ≠ g₂ := of_decide_eq_true (List.mem_filter.1 hg).2
      have hne1 : g.val ≠ k := fun h => hne.1 (Fin.ext h)
      have hne2 : g.val ≠ k + 1 := fun h => hne.2 (Fin.ext h)
      have hxor : ∀ {u₁ u₂ u₃ : Literal V}, cl ∈ xor3 u₁ u₂ u₃ →
          (u₁.1 ∈ allowed ∧ u₁.1 ≠ S' pk ∧ u₁.1 ≠ T pk) →
          (u₂.1 ∈ allowed ∧ u₂.1 ≠ S' pk ∧ u₂.1 ≠ T pk) →
          (u₃.1 ∈ allowed ∧ u₃.1 ≠ S' pk ∧ u₃.1 ≠ T pk) →
          l.1 ∈ allowed ∧ l.1 ≠ S' pk ∧ l.1 ≠ T pk := fun hx h1 h2 h3 => by
        obtain ⟨b1, b2, b3, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> simpa using ‹_›
      dsimp only [gate] at hcl
      split_ifs at hcl with h0 hlast
      · exact hxor hcl ⟨hallow_X _, hXS' _ _, hXT _ _⟩ ⟨hallow_X _, hXS' _ _, hXT _ _⟩
          ⟨hH_allow k _, by rw [← hHk_pk]; exact hH_ne k _ pk (fun h => hne1 (by
            have := congrArg Fin.val h; dsimp [pk] at this; omega)),
            hH_ne_T k _ pk (by dsimp; omega) rfl⟩
      · exact hxor hcl
          ⟨hH_allow k _, by rw [← hHk_pk]; exact hH_ne k _ pk (fun h => hne2 (by
            have := congrArg Fin.val h; dsimp [pk] at this; omega)),
            hH_ne_T k _ pk (by dsimp; omega) rfl⟩
          ⟨hallow_X _, hXS' _ _, hXT _ _⟩ ⟨hallow_X _, hXS' _ _, hXT _ _⟩
      · exact hxor hcl
          ⟨hH_allow k _, by rw [← hHk_pk]; exact hH_ne k _ pk (fun h => hne2 (by
            have := congrArg Fin.val h; dsimp [pk] at this; omega)),
            hH_ne_T k _ pk (by dsimp; omega) rfl⟩
          ⟨hallow_X _, hXS' _ _, hXT _ _⟩
          ⟨hH_allow k _, by rw [← hHk_pk]; exact hH_ne k _ pk (fun h => hne1 (by
            have := congrArg Fin.val h; dsimp [pk] at this; omega)),
            hH_ne_T k _ pk (by dsimp; omega) rfl⟩
    have hrest_S : ∀ cl ∈ rest, ∀ l ∈ cl, l.1 ≠ S' pk := fun cl hcl l hl => by
      rcases List.mem_append.1 hcl with h1 | h2
      · obtain ⟨g, hg, hcl'⟩ := List.mem_flatMap.1 h1
        exact (hgate_vars g hg cl hcl' l hl).2.1
      · exact hS'F pk cl h2 l hl
    have hrest_T : ∀ cl ∈ rest, ∀ l ∈ cl, l.1 ≠ T pk := fun cl hcl l hl => by
      rcases List.mem_append.1 hcl with h1 | h2
      · obtain ⟨g, hg, hcl'⟩ := List.mem_flatMap.1 h1
        exact (hgate_vars g hg cl hcl' l hl).2.2
      · exact hTF pk cl h2 l hl
    have hrest_a : ∀ cl ∈ rest, ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
      rcases List.mem_append.1 hcl with h1 | h2
      · obtain ⟨g, hg, hcl'⟩ := List.mem_flatMap.1 h1
        exact (hgate_vars g hg cl hcl' l hl).1
      · exact hallow_F cl h2 l hl
    have ha_ne : S' pk ≠ a.1 ∧ T pk ≠ a.1 ∧ a.1 ∈ allowed := by
      dsimp only [a]; split_ifs with h0
      · exact ⟨(hXS' _ _).symm, (hXT _ _).symm, hallow_X _⟩
      · exact ⟨by rw [← hHk_pk]; exact (hH_ne k _ pk (fun h => by
          have := congrArg Fin.val h; dsimp [pk] at this; omega)).symm,
          (hH_ne_T k _ pk (by dsimp; omega) rfl).symm, hH_allow k _⟩
    have hb_ne : S' pk ≠ b.1 ∧ T pk ≠ b.1 ∧ b.1 ∈ allowed := by
      dsimp only [b]; split_ifs <;> exact ⟨(hXS' _ _).symm, (hXT _ _).symm, hallow_X _⟩
    have hc_ne : S' pk ≠ c.1 ∧ T pk ≠ c.1 ∧ c.1 ∈ allowed := by
      dsimp only [c]; split_ifs <;> exact ⟨(hXS' _ _).symm, (hXT _ _).symm, hallow_X _⟩
    have hd_ne : S' pk ≠ d.1 ∧ T pk ≠ d.1 ∧ d.1 ∈ allowed := by
      dsimp only [d]; split_ifs with hm
      · exact ⟨(hXS' _ _).symm, (hXT _ _).symm, hallow_X _⟩
      · exact ⟨by rw [← hHk_pk]; exact (hH_ne k _ pk (fun h => by
          have := congrArg Fin.val h; dsimp [pk] at this; omega)).symm,
          (hH_ne_T k _ pk (by dsimp; omega) rfl).symm, hH_allow k _⟩
    have hsw := switching_dratPerm (allowed := allowed) (F := rest) (p := S' pk) (p' := T pk)
      (List.Perm.refl [d, a, b, c]) ha_ne.1 hb_ne.1 hc_ne.1 hd_ne.1 ha_ne.2.1 hb_ne.2.1 hc_ne.2.1
      hd_ne.2.1 hrest_S hrest_T
      ⟨ha_ne.2.2, hb_ne.2.2, hc_ne.2.2, hd_ne.2.2, hallow_S' pk, hallow_T pk⟩ hrest_a
    have hp_in : List.Perm (parityChain (m + 4) X (H k) ++ F)
        (xor3 a b (S' pk, true) ++ xor3 (S' pk, true) c d ++ rest) := by
      have h1 := ((hpc_perm (H k)).trans (hfr_perm.flatMap_right (gate (H k)))).append_right F
      simpa only [List.flatMap_cons, hg1_k, hg2_k, rest, List.append_assoc] using h1
    have hp_out : List.Perm (xor3 a b (T pk, true) ++ xor3 (T pk, true) c d ++ rest)
        (parityChain (m + 4) X (H (k + 1)) ++ F) := by
      have h1 := ((hpc_perm (H (k + 1))).trans
        (hfr_perm.flatMap_right (gate (H (k + 1))))).append_right F
      have hoth : others.flatMap (gate (H k)) = others.flatMap (gate (H (k + 1))) :=
        List.flatMap_congr hgate_eq_others
      simpa only [List.flatMap_cons, hg1_k1, hg2_k1, rest, hoth, List.append_assoc] using h1.symm
    exact (hsw.of_perm_left hp_in).of_perm_right hp_out
  have hfold : ∀ k (hk : k ≤ m + 1),
      DRATPerm allowed (parityChain (m + 4) X (H 0) ++ F) (parityChain (m + 4) X (H k) ++ F)
        (32 * k) := by
    intro k
    induction k with
    | zero => intro _; exact DRATPerm.refl _
    | succ k ih =>
      intro hk
      exact ((ih (by omega)).trans (hstep k (by omega))).mono (by omega)
  have hH0 : H 0 = S' := by funext j; simp [H]
  have hHm : H (m + 1) = T := by funext j; simp [H, j.isLt]
  simpa only [hH0, hHm] using hfold (m + 1) le_rfl

/-- **Lemma (`\label{reordering}`, Section *Sorting and Upper Bounds*, lines 1006–1019)**:
Given two permutations `σ₁, σ₂ ∈ Equiv.Perm (Fin n)` and pairwise disjoint variable sets
`X`, `S`, `T` where neither `S` nor `T` appears in `F`, `parity n X S σ₁ ++ F` can be
transformed (up to clause permutation) into `parity n X T σ₂ ++ F` in at most
`340 * n * (Nat.log 2 n + 1) + 8` DRAT steps. -/
theorem lemma_reordering (n : ℕ) (X : Fin n → Literal V) (S T : Fin (n - 3) → V)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) {F : CNF V}
    (hX_inj : Function.Injective (fun i => (X i).1))
    (hS_inj : Function.Injective S) (hT_inj : Function.Injective T)
    (hXS : ∀ i j, (X i).1 ≠ S j) (hXT : ∀ i j, (X i).1 ≠ T j)
    (hST : ∀ i j, S i ≠ T j)
    (hSF : ∀ j, ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ S j)
    (hTF : ∀ j, ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ T j) :
    ∃ ψ k, k ≤ 340 * n * (Nat.log 2 n + 1) + 8 ∧
      List.Perm (parity n X T σ₂ ++ F) ψ ∧
      DRATDerives (parity n X S σ₁ ++ F) ψ k := by
  let allowed : Finset V :=
    (Finset.univ.image fun i : Fin n => (X i).1) ∪
    (Finset.univ.image S) ∪ (Finset.univ.image T) ∪ F.vars.toFinset
  have hallow_X : ∀ i, (X i).1 ∈ allowed := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)))
  have hallow_S : ∀ j, S j ∈ allowed := fun j =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)))
  have hallow_T : ∀ j, T j ∈ allowed := fun j =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))
  have hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl =>
    Finset.mem_union_right _ (List.mem_toFinset.2 (CNF.mem_vars.2 ⟨cl, hcl, l.2, hl⟩))
  obtain ⟨π_S, hreord⟩ := reordering_dratMinus (allowed := allowed) n X S σ₁ σ₂
    hX_inj hS_inj hXS hSF hallow_X hallow_S hallow_F
  match n with
  | 0 | 1 | 2 | 3 =>
    have hT_eq : S ∘ π_S = T := by funext j; exact Fin.elim0 j
    rw [hT_eq] at hreord
    obtain ⟨ψ, k, hk, hp, hd⟩ := hreord
    exact ⟨ψ, k, hk.trans (by omega), hp, hd.toDRAT⟩
  | m + 4 =>
    have hrep := replaceAuxVars_dratMinus (allowed := allowed) (X ∘ σ₂) (S ∘ π_S) T
      (hS_inj.comp π_S.injective) hT_inj (fun i j => hXS _ _) (fun i j => hXT _ _)
      (fun i j => hST _ _) (fun j => hSF _) hTF
      (fun i => hallow_X _) (fun j => hallow_S _) hallow_T hallow_F
    have htot := hreord.trans hrep
    obtain ⟨ψ, k, hk, hp, hd⟩ := htot
    refine ⟨ψ, k, hk.trans ?_, hp, hd.toDRAT⟩
    have hpos : 1 ≤ Nat.log 2 (m + 4) + 1 := Nat.succ_le_succ (Nat.zero_le _)
    nlinarith

end DRATReordering

end Papers.arxiv_2402_00542
