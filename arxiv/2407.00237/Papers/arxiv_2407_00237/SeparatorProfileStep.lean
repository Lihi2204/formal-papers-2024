module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/



public import Papers.arxiv_2407_00237.SeparatorProfileSplit

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 1d): Bottom-Up DP Table Completeness

Proves `stepRow_complete_of_validChildSep` and the bottom-up induction `tableComplete_iter`
showing that every profile realized on a bag separator and component of size `≤ k` is recorded
in round `k` of `stepTable`.

## Main results

* `Papers.arxiv_2407_00237.tableComplete_iter`
-/

public section

namespace Papers.arxiv_2407_00237

section SeparatorProfileStep

/-- Helper: given a `RealizesPid` witness on `(code, C)` and a valid child separator `code'` such
that `table` is already complete on all child components `C' ⊆ C \ sepFinset code'`, `stepRow`
sets bit `pid`. -/
private theorem stepRow_complete_of_validChildSep {w n : ℕ} {adj : List Bool}
    {v₁ v₂ v₃ v₄ code r code' pid : ℕ} {table : List Bool}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n)
    (hcode' : code' < n ^ (w + 1))
    (hvc : validChildSep w n adj v₁ v₂ v₃ v₄ code r code' = true)
    (hreal : RealizesPid w n adj v₁ v₂ v₃ v₄ code (compFinset w n adj v₁ v₂ v₃ v₄ code r) pid)
    (hchild : ∀ r' < n,
      (compMask w n adj v₁ v₂ v₃ v₄ code r).getD r' false = true →
      isMinCompRep w n adj v₁ v₂ v₃ v₄ code' r' = true →
      ∀ pid' < profileCard w,
        RealizesPid w n adj v₁ v₂ v₃ v₄ code' (compFinset w n adj v₁ v₂ v₃ v₄ code' r') pid' →
        (tableRow w n table code' r').getD pid' false = true) :
    (stepRow w n adj v₁ v₂ v₃ v₄ code r table).getD pid false = true := by
  classical
  have hn : 0 < n := by omega
  let G := digraphOfBits n adj
  let S := sepFinset w n v₁ v₂ v₃ v₄ code
  let S' := sepFinset w n v₁ v₂ v₃ v₄ code'
  let C := compFinset w n adj v₁ v₂ v₃ v₄ code r
  let cm := compMask w n adj v₁ v₂ v₃ v₄ code r
  obtain ⟨hval, Q, hQ, hdisjQ⟩ := hreal
  obtain ⟨hpid_lt, hv⟩ := isValidPid_elim hval
  -- Partition active slots of `pid` into direct arcs (`(Q i).length ≤ 2`) and internal-visiting
  -- paths (`2 < (Q i).length`).
  let isDirect (i : ℕ) : Prop :=
    ∃ hi : i < w + 5, pSlotVal w pid i ≠ 0 ∧ (Q ⟨i, hi⟩).length ≤ 2
  let isInt (i : ℕ) : Prop :=
    ∃ hi : i < w + 5, pSlotVal w pid i ≠ 0 ∧ 2 < (Q ⟨i, hi⟩).length
  let pid_dir := packProfile w fun i ↦ if isDirect i then pSlotVal w pid i else 0
  let pid_int := packProfile w fun i ↦ if isInt i then pSlotVal w pid i else 0
  have hdir_lt : pid_dir < profileCard w :=
    packProfile_lt w fun i _ ↦ by split_ifs <;> [exact pSlotVal_lt ..; exact valBase_pos w]
  have hint_lt : pid_int < profileCard w :=
    packProfile_lt w fun i _ ↦ by split_ifs <;> [exact pSlotVal_lt ..; exact valBase_pos w]
  have hdir_dig : ∀ i < w + 5, pSlotVal w pid_dir i = if isDirect i then pSlotVal w pid i else 0 :=
    fun i hi ↦ pSlotVal_packProfile w
      (fun j _ ↦ by split_ifs <;> [exact pSlotVal_lt ..; exact valBase_pos w]) hi
  have hint_dig : ∀ i < w + 5, pSlotVal w pid_int i = if isInt i then pSlotVal w pid i else 0 :=
    fun i hi ↦ pSlotVal_packProfile w
      (fun j _ ↦ by split_ifs <;> [exact pSlotVal_lt ..; exact valBase_pos w]) hi
  -- Direct-arc part lies in `baseMask`.
  have hdir_base : isBasePid w n adj v₁ v₂ v₃ v₄ code pid_dir = true := by
    rw [isBasePid_eq_true_iff, isValidPid_eq_true_iff]
    refine ⟨⟨hdir_lt, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
    · rw [hdir_dig i hi]
      split_ifs with hd
      · right
        obtain ⟨_, hne, _⟩ := hd
        obtain ⟨hcI, hjlt, hcJ, hij, hinj⟩ := hv i hi hne
        refine ⟨hcI, hjlt, hcJ, hij, fun i' hi' ↦ ?_⟩
        by_cases hii' : i' = i
        · exact Or.inl hii'
        · rw [hdir_dig i' hi']
          split_ifs with hd'
          · exact Or.inr (Or.inr fun heq ↦ hii' (hinj i' hi' hd'.2.1 heq))
          · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rw [hdir_dig i hi]
      split_ifs with hd
      · right
        obtain ⟨_, hne, hlen⟩ := hd
        obtain ⟨hs, ht, hdip, hpar, _⟩ := hQ ⟨i, hi⟩ hne
        have hQne : Q ⟨i, hi⟩ ≠ [] := isDipath_ne_nil hdip
        rcases hQc : Q ⟨i, hi⟩ with _ | ⟨a, rest⟩
        · exact absurd hQc hQne
        have ha : a = ⟨_, hs⟩ := Option.some.inj (by simpa [hQc] using hdip.2.1)
        subst ha
        rcases rest with _ | ⟨b, rest'⟩
        · exfalso
          have hlast := hdip.2.2.1; rw [hQc] at hlast
          have heq : (⟨_, hs⟩ : Fin n) = ⟨_, ht⟩ := Option.some.inj (by simpa using hlast)
          obtain ⟨hcI, _, hcJ, hij, _⟩ := hv i hi hne
          exact hij (slotVal_inj_of_isCanon hcI hcJ (congrArg Fin.val heq))
        · have hrest'_nil : rest' = [] := by
            cases rest' with
            | nil => rfl
            | cons _ _ => rw [hQc] at hlen; simp at hlen
          subst hrest'_nil
          have hb : b = ⟨_, ht⟩ := Option.some.inj (by simpa [hQc] using hdip.2.2.1)
          subst hb
          have hadj : G.Adj ⟨_, hs⟩ ⟨_, ht⟩ := by
            have hc := hdip.2.2.2; rw [hQc] at hc
            exact (List.isChain_cons_cons.mp hc).1
          have hodd : (pSlotVal w pid i - 1) % 2 = 1 := by
            rw [hQc] at hpar
            simp only [pathParity_eq_length, List.length_cons, List.length_nil] at hpar
            by_contra hno
            simp only [decide_eq_false hno, Bool.false_eq_true, ↓reduceIte] at hpar
            exact (by decide : (1 : ZMod 2) ≠ 0) hpar
          exact ⟨hodd, hadj⟩
      · exact Or.inl rfl
  -- Every endpoint of an internal-visiting `Q i` lies in `N_H(C) ⊆ S'`.
  have hvc' := validChildSep_eq_true_iff.mp hvc
  have hnbr_in_S' : ∀ u ∈ S, (∃ c ∈ C, (underlyingGraph G).Adj u c) → u ∈ S' := by
    intro u huS ⟨c, hcC, hadj⟩
    rw [mem_sepFinset_iff] at huS
    rcases hvc'.1 u.val u.isLt with hF | hno | huS'
    · rw [huS] at hF; cases hF
    · exfalso
      have hc1 : cm.getD c.val false = true := mem_compFinset_iff.mp hcC
      have hc2 : uAdjBits n adj u.val c.val = true := uAdjBits_eq_true_iff.mpr hadj
      have hbad := hno c.val c.isLt hc1
      rw [hc2] at hbad; cases hbad
    · exact mem_sepFinset_iff.mpr huS'
  -- For each active internal-visiting slot `i`, split `Q i` at `S'` into minimal `S'`-to-`S'`
  -- segments `(k i, u_seg i, R_seg i)`.
  have hsplit_i : ∀ (i : Fin (w + 5)), isInt i.val →
      ∃ (k : ℕ) (u : ℕ → Fin n) (R : ℕ → List (Fin n))
        (hs : slotVal n v₁ v₂ v₃ v₄ code i.val < n)
        (ht : slotVal n v₁ v₂ v₃ v₄ code ((pSlotVal w pid i.val - 1) / 2) < n),
        1 ≤ k ∧ u 0 = ⟨_, hs⟩ ∧ u k = ⟨_, ht⟩ ∧
        (∀ t ≤ k, u t ∈ S') ∧
        (∀ t, 0 < t → t < k → u t ∈ C) ∧
        (∀ t₁ t₂, t₁ ≤ k → t₂ ≤ k → u t₁ = u t₂ → t₁ = t₂) ∧
        (∀ t < k, G.IsDipath (u t) (u (t + 1)) (R t) ∧
          ∀ x ∈ R t, x ≠ u t → x ≠ u (t + 1) → x ∈ C \ S') ∧
        (∀ t < k, ∀ x ∈ R t, x ∈ Q i) ∧
        (∀ t₁ t₂, t₁ < k → t₂ < k → t₁ ≠ t₂ →
          ∀ x ∈ C \ S', x ∈ R t₁ → x ∈ R t₂ → False) ∧
        pathParity (Q i) =
          (List.range k).foldl (fun acc t ↦ acc + pathParity (R t)) (0 : ZMod 2) := by
    intro i hiInt
    obtain ⟨_, hne, hlen⟩ := hiInt
    obtain ⟨hs, ht, hdip, hpar, hint⟩ := hQ i hne
    obtain ⟨hcI, hjlt, hcJ, hij, _⟩ := hv i.val i.isLt hne
    have hst_ne : (⟨_, hs⟩ : Fin n) ≠ ⟨_, ht⟩ := fun h ↦
      hij (slotVal_inj_of_isCanon hcI hcJ (congrArg Fin.val h))
    -- Both endpoints lie in `S'` because the first/last edges of `Q i` enter/exit `C`!
    have hs_inS' : (⟨_, hs⟩ : Fin n) ∈ S' := by
      have hQne : Q i ≠ [] := isDipath_ne_nil hdip
      rcases hQc : Q i with _ | ⟨a, rest⟩
      · exact absurd hQc hQne
      have ha : a = ⟨_, hs⟩ := Option.some.inj (by simpa [hQc] using hdip.2.1)
      subst ha
      rcases rest with _ | ⟨b, rest'⟩
      · rw [hQc] at hlen; simp at hlen
      have hb_ne_s : b ≠ ⟨_, hs⟩ := fun h ↦ (List.nodup_cons.mp (hQc ▸ hdip.1)).1 (by simp [h])
      have hb_ne_t : b ≠ ⟨_, ht⟩ := by
        intro h; subst h
        have hlast := hdip.2.2.1; rw [hQc] at hlast
        rcases rest' with _ | ⟨c, cs⟩
        · rw [hQc] at hlen; simp at hlen
        · have hmem : (⟨_, ht⟩ : Fin n) ∈ c :: cs :=
            List.mem_of_getLast? (by simpa using hlast)
          exact (List.nodup_cons.mp (List.nodup_cons.mp (hQc ▸ hdip.1)).2).1 hmem
      have hbC : b ∈ C := hint b (by rw [hQc]; simp) hb_ne_s hb_ne_t
      have hab : (underlyingGraph G).Adj ⟨_, hs⟩ b :=
        ⟨hb_ne_s.symm, Or.inl (List.isChain_cons_cons.mp (hQc ▸ hdip.2.2.2)).1⟩
      have hsS : (⟨_, hs⟩ : Fin n) ∈ S := by
        simp only [S, mem_sepFinset_iff, inSep_eq_true_iff]
        exact ⟨i.val, i.isLt, rfl⟩
      exact hnbr_in_S' ⟨_, hs⟩ hsS ⟨b, hbC, hab⟩
    have ht_inS' : (⟨_, ht⟩ : Fin n) ∈ S' := by
      have hQne : Q i ≠ [] := isDipath_ne_nil hdip
      have hdl := List.dropLast_append_getLast hQne
      have hlast : (Q i).getLast hQne = ⟨_, ht⟩ := by
        have := hdip.2.2.1; rw [List.getLast?_eq_some_getLast hQne] at this
        exact Option.some.inj this
      have hdl_ne : (Q i).dropLast ≠ [] := by
        intro h; rw [← hdl, h] at hlen; simp at hlen
      have hpen_eq := List.dropLast_append_getLast hdl_ne
      let pen := (Q i).dropLast.getLast hdl_ne
      have hQeq : Q i = (Q i).dropLast.dropLast ++ [pen, ⟨_, ht⟩] := by
        conv_lhs => rw [← hdl, hlast, ← hpen_eq]
        simp [pen, List.append_assoc]
      have hpen_ne_t : pen ≠ ⟨_, ht⟩ := by
        intro h
        have hnd := hdip.1; rw [hQeq, List.nodup_append] at hnd
        exact (List.nodup_cons.mp hnd.2.1).1 (by simp [h])
      have hpen_ne_s : pen ≠ ⟨_, hs⟩ := by
        intro h
        have hhd := hdip.2.1; rw [hQeq] at hhd
        cases hdd : (Q i).dropLast.dropLast with
        | nil => rw [hQeq, hdd] at hlen; simp at hlen
        | cons x xs =>
          rw [hdd] at hhd
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          have hnd := hdip.1; rw [hQeq, hdd] at hnd
          exact (List.nodup_cons.mp hnd).1 (by simp [h])
      have hpenC : pen ∈ C := hint pen (by rw [hQeq]; simp) hpen_ne_s hpen_ne_t
      have hchain2 : ([pen, ⟨_, ht⟩] : List (Fin n)).IsChain G.Adj := by
        have hc := hdip.2.2.2; rw [hQeq] at hc
        exact hc.right_of_append
      have hadj : (underlyingGraph G).Adj ⟨_, ht⟩ pen :=
        ⟨hpen_ne_t.symm, Or.inr (List.isChain_cons_cons.mp hchain2).1⟩
      have htS : (⟨_, ht⟩ : Fin n) ∈ S := by
        simp only [S, mem_sepFinset_iff, inSep_eq_true_iff]
        exact ⟨_, hjlt, rfl⟩
      exact hnbr_in_S' ⟨_, ht⟩ htS ⟨pen, hpenC, hadj⟩
    obtain ⟨k, u, R, hk1, hu0, huk, huS', hu_inj, hRseg, hRmem, _, _, hRdisj, _, hRpar⟩ :=
      split_dipath_at_finset hdip hs_inS' ht_inS' hst_ne
    refine ⟨k, u, R, hs, ht, hk1, hu0, huk, huS', ?_, hu_inj, ?_, hRmem, ?_, hRpar⟩
    · intro t ht0 htk
      have hut_mem : u t ∈ Q i := hRmem t htk (u t) (isDipath_start_mem (hRseg t htk).1)
      have hne0 : u t ≠ ⟨_, hs⟩ := fun h ↦ by
        have := hu_inj t 0 (by omega) (by omega) (h.trans hu0.symm); omega
      have hnek : u t ≠ ⟨_, ht⟩ := fun h ↦ by
        have := hu_inj t k (by omega) le_rfl (h.trans huk.symm); omega
      exact hint (u t) hut_mem hne0 hnek
    · intro t htk
      refine ⟨(hRseg t htk).1,
        fun x hx hxu hxv ↦ Finset.mem_sdiff.mpr ⟨?_, (hRseg t htk).2 x hx hxu hxv⟩⟩
      have hxQ : x ∈ Q i := hRmem t htk x hx
      have hxs : x ≠ ⟨_, hs⟩ := fun h ↦ (hRseg t htk).2 x hx hxu hxv (h ▸ hs_inS')
      have hxt : x ≠ ⟨_, ht⟩ := fun h ↦ (hRseg t htk).2 x hx hxu hxv (h ▸ ht_inS')
      exact hint x hxQ hxs hxt
    · intro t₁ t₂ h1 h2 hne' x hxCS hx1 hx2
      exact hRdisj t₁ t₂ h1 h2 hne' x (Finset.mem_sdiff.mp hxCS).2 hx1 hx2
  -- Bundle the chosen decomposition for each active internal-visiting slot `i` as opaque functions
  -- via `choose` so `whnf`/`simp` never unfolds `Classical.choice` terms.
  have hseg_all : ∃ (kOf : Fin (w + 5) → ℕ) (uOf : Fin (w + 5) → ℕ → Fin n)
      (ROf : Fin (w + 5) → ℕ → List (Fin n)),
      ∀ (i : Fin (w + 5)), isInt i.val →
        ∃ (hs : slotVal n v₁ v₂ v₃ v₄ code i.val < n)
          (ht : slotVal n v₁ v₂ v₃ v₄ code ((pSlotVal w pid i.val - 1) / 2) < n),
          1 ≤ kOf i ∧ uOf i 0 = ⟨_, hs⟩ ∧ uOf i (kOf i) = ⟨_, ht⟩ ∧
          (∀ t ≤ kOf i, uOf i t ∈ S') ∧
          (∀ t, 0 < t → t < kOf i → uOf i t ∈ C) ∧
          (∀ t₁ t₂, t₁ ≤ kOf i → t₂ ≤ kOf i → uOf i t₁ = uOf i t₂ → t₁ = t₂) ∧
          (∀ t < kOf i, G.IsDipath (uOf i t) (uOf i (t + 1)) (ROf i t) ∧
            ∀ x ∈ ROf i t, x ≠ uOf i t → x ≠ uOf i (t + 1) → x ∈ C \ S') ∧
          (∀ t < kOf i, ∀ x ∈ ROf i t, x ∈ Q i) ∧
          (∀ t₁ t₂, t₁ < kOf i → t₂ < kOf i → t₁ ≠ t₂ →
            ∀ x ∈ C \ S', x ∈ ROf i t₁ → x ∈ ROf i t₂ → False) ∧
          pathParity (Q i) =
            (List.range (kOf i)).foldl (fun acc t ↦ acc + pathParity (ROf i t)) (0 : ZMod 2) := by
    have hex : ∀ i : Fin (w + 5), ∃ d : ℕ × (ℕ → Fin n) × (ℕ → List (Fin n)),
        isInt i.val →
          ∃ (hs : slotVal n v₁ v₂ v₃ v₄ code i.val < n)
            (ht : slotVal n v₁ v₂ v₃ v₄ code ((pSlotVal w pid i.val - 1) / 2) < n),
            1 ≤ d.1 ∧ d.2.1 0 = ⟨_, hs⟩ ∧ d.2.1 d.1 = ⟨_, ht⟩ ∧
            (∀ t ≤ d.1, d.2.1 t ∈ S') ∧
            (∀ t, 0 < t → t < d.1 → d.2.1 t ∈ C) ∧
            (∀ t₁ t₂, t₁ ≤ d.1 → t₂ ≤ d.1 → d.2.1 t₁ = d.2.1 t₂ → t₁ = t₂) ∧
            (∀ t < d.1, G.IsDipath (d.2.1 t) (d.2.1 (t + 1)) (d.2.2 t) ∧
              ∀ x ∈ d.2.2 t, x ≠ d.2.1 t → x ≠ d.2.1 (t + 1) → x ∈ C \ S') ∧
            (∀ t < d.1, ∀ x ∈ d.2.2 t, x ∈ Q i) ∧
            (∀ t₁ t₂, t₁ < d.1 → t₂ < d.1 → t₁ ≠ t₂ →
              ∀ x ∈ C \ S', x ∈ d.2.2 t₁ → x ∈ d.2.2 t₂ → False) ∧
            pathParity (Q i) =
              (List.range d.1).foldl (fun acc t ↦ acc + pathParity (d.2.2 t)) (0 : ZMod 2) := by
      intro i
      by_cases hi : isInt i.val
      · obtain ⟨k, u, R, h⟩ := hsplit_i i hi
        exact ⟨(k, u, R), fun _ ↦ h⟩
      · exact ⟨(0, fun _ ↦ ⟨v₁, hv₁⟩, fun _ ↦ []), fun h ↦ absurd h hi⟩
    choose d hd using hex
    exact ⟨fun i ↦ (d i).1, fun i ↦ (d i).2.1, fun i ↦ (d i).2.2, hd⟩
  obtain ⟨kOf, uOf, ROf, hspec_i⟩ := hseg_all
  -- Key uniqueness: distinct pairs `(i, t)` (`isInt i`, `t < kOf i`) have pairwise distinct
  -- start vertices `uOf i t` AND pairwise distinct end vertices `uOf i (t + 1)`.
  have hstart_inj : ∀ i₁ i₂ : Fin (w + 5), ∀ (h1 : isInt i₁.val) (h2 : isInt i₂.val)
      (t₁ t₂ : ℕ), t₁ < kOf i₁ → t₂ < kOf i₂ → uOf i₁ t₁ = uOf i₂ t₂ → i₁ = i₂ ∧ t₁ = t₂ := by
    intro i₁ i₂ h1 h2 t₁ t₂ ht1 ht2 heq
    obtain ⟨hs1, _, _, hu01, _, _, hmid1, hinj1, _, hmem1, _, _⟩ := hspec_i i₁ h1
    obtain ⟨hs2, _, _, hu02, _, _, hmid2, hinj2, _, hmem2, _, _⟩ := hspec_i i₂ h2
    have hdisjCS : Disjoint C S := compFinset_disjoint_sepFinset w n adj v₁ v₂ v₃ v₄ code r
    rcases Nat.eq_zero_or_pos t₁ with rfl | ht1pos
    · rcases Nat.eq_zero_or_pos t₂ with rfl | ht2pos
      · rw [hu01, hu02] at heq
        have hc1 := (hv i₁.val i₁.isLt h1.2.1).1
        have hc2 := (hv i₂.val i₂.isLt h2.2.1).1
        exact ⟨Fin.ext (slotVal_inj_of_isCanon hc1 hc2 (congrArg Fin.val heq)), rfl⟩
      · exfalso
        have hu1S : uOf i₁ 0 ∈ S := by
          rw [hu01]; simp only [S, mem_sepFinset_iff,
            inSep_eq_true_iff]
          exact ⟨i₁.val, i₁.isLt, rfl⟩
        exact Finset.disjoint_left.mp hdisjCS (hmid2 t₂ ht2pos ht2) (heq ▸ hu1S)
    · rcases Nat.eq_zero_or_pos t₂ with rfl | ht2pos
      · exfalso
        have hu2S : uOf i₂ 0 ∈ S := by
          rw [hu02]; simp only [S, mem_sepFinset_iff,
            inSep_eq_true_iff]
          exact ⟨i₂.val, i₂.isLt, rfl⟩
        exact Finset.disjoint_left.mp hdisjCS (hmid1 t₁ ht1pos ht1) (heq.symm ▸ hu2S)
      · by_cases hi : i₁ = i₂
        · subst hi; exact ⟨rfl, hinj1 t₁ t₂ (by omega) (by omega) heq⟩
        · exfalso
          have hx1 : uOf i₁ t₁ ∈ Q i₁ :=
            hmem1 t₁ ht1 _ (isDipath_start_mem
              ((hspec_i i₁ h1 |> fun ⟨_, _, _, _, _, _, _, _, hR, _, _, _⟩ ↦ (hR t₁ ht1).1)))
          have hx2 : uOf i₁ t₁ ∈ Q i₂ :=
            heq ▸ hmem2 t₂ ht2 _ (isDipath_start_mem
              ((hspec_i i₂ h2 |> fun ⟨_, _, _, _, _, _, _, _, hR, _, _, _⟩ ↦ (hR t₂ ht2).1)))
          exact hdisjQ i₁ i₂ hi h1.2.1 h2.2.1 (uOf i₁ t₁) (hmid1 t₁ ht1pos ht1) hx1 hx2
  have hend_inj : ∀ i₁ i₂ : Fin (w + 5), ∀ (h1 : isInt i₁.val) (h2 : isInt i₂.val)
      (t₁ t₂ : ℕ), t₁ < kOf i₁ → t₂ < kOf i₂ → uOf i₁ (t₁ + 1) = uOf i₂ (t₂ + 1) →
      i₁ = i₂ ∧ t₁ = t₂ := by
    intro i₁ i₂ h1 h2 t₁ t₂ ht1 ht2 heq
    obtain ⟨_, ht1', _, _, huk1, _, hmid1, hinj1, hR1, hmem1, _, _⟩ := hspec_i i₁ h1
    obtain ⟨_, ht2', _, _, huk2, _, hmid2, hinj2, hR2, hmem2, _, _⟩ := hspec_i i₂ h2
    have hdisjCS : Disjoint C S := compFinset_disjoint_sepFinset w n adj v₁ v₂ v₃ v₄ code r
    by_cases he1 : t₁ + 1 = kOf i₁
    · by_cases he2 : t₂ + 1 = kOf i₂
      · rw [he1, huk1, he2, huk2] at heq
        obtain ⟨_, hj1lt, hcj1, _, hinjP⟩ := hv i₁.val i₁.isLt h1.2.1
        obtain ⟨_, hj2lt, hcj2, _, _⟩ := hv i₂.val i₂.isLt h2.2.1
        have hjeq := slotVal_inj_of_isCanon hcj1 hcj2 (congrArg Fin.val heq)
        have hieq : i₁ = i₂ := Fin.ext (hinjP i₂.val i₂.isLt h2.2.1 hjeq.symm).symm
        subst hieq; exact ⟨rfl, by omega⟩
      · exfalso
        have hu1S : uOf i₁ (t₁ + 1) ∈ S := by
          rw [he1, huk1]; simp only [S, mem_sepFinset_iff,
            inSep_eq_true_iff]
          exact ⟨_, (hv i₁.val i₁.isLt h1.2.1).2.1, rfl⟩
        exact Finset.disjoint_left.mp hdisjCS (hmid2 (t₂ + 1) (by omega) (by omega)) (heq ▸ hu1S)
    · by_cases he2 : t₂ + 1 = kOf i₂
      · exfalso
        have hu2S : uOf i₂ (t₂ + 1) ∈ S := by
          rw [he2, huk2]; simp only [S, mem_sepFinset_iff,
            inSep_eq_true_iff]
          exact ⟨_, (hv i₂.val i₂.isLt h2.2.1).2.1, rfl⟩
        exact Finset.disjoint_left.mp hdisjCS
          (hmid1 (t₁ + 1) (by omega) (by omega)) (heq.symm ▸ hu2S)
      · by_cases hi : i₁ = i₂
        · subst hi
          have := hinj1 (t₁ + 1) (t₂ + 1) (by omega) (by omega) heq
          exact ⟨rfl, by omega⟩
        · exfalso
          have hx1 : uOf i₁ (t₁ + 1) ∈ Q i₁ := hmem1 t₁ ht1 _ (isDipath_end_mem (hR1 t₁ ht1).1)
          have hx2 : uOf i₁ (t₁ + 1) ∈ Q i₂ :=
            heq ▸ hmem2 t₂ ht2 _ (isDipath_end_mem (hR2 t₂ ht2).1)
          exact hdisjQ i₁ i₂ hi h1.2.1 h2.2.1 (uOf i₁ (t₁ + 1))
            (hmid1 (t₁ + 1) (by omega) (by omega)) hx1 hx2
  -- Define slot-value functions on `code'` for `pid'_base` and each child component `r'`.
  let hasSegAt (s' : ℕ) : Prop :=
    ∃ (i : Fin (w + 5)) (h : isInt i.val) (t : ℕ), t < kOf i ∧
      canonSlot w n v₁ v₂ v₃ v₄ code' (uOf i t).val = s'
  let segDigit (i : Fin (w + 5)) (t : ℕ) : ℕ :=
    1 + 2 * canonSlot w n v₁ v₂ v₃ v₄ code' (uOf i (t + 1)).val +
      (decide (pathParity (ROf i t) = 1)).toNat
  let hasBaseSeg (s' : ℕ) : Prop :=
    ∃ (i : Fin (w + 5)) (h : isInt i.val) (t : ℕ), t < kOf i ∧
      canonSlot w n v₁ v₂ v₃ v₄ code' (uOf i t).val = s' ∧ (ROf i t).length ≤ 2
  let hasCompSeg (r' s' : ℕ) : Prop :=
    ∃ (i : Fin (w + 5)) (h : isInt i.val) (t : ℕ), t < kOf i ∧
      canonSlot w n v₁ v₂ v₃ v₄ code' (uOf i t).val = s' ∧ 2 < (ROf i t).length ∧
      ∀ x ∈ ROf i t, x ≠ uOf i t → x ≠ uOf i (t + 1) →
        x ∈ compFinset w n adj v₁ v₂ v₃ v₄ code' r'
  have hsegDigit_lt : ∀ (i : Fin (w + 5)), isInt i.val → ∀ t < kOf i,
      segDigit i t < valBase w ∧ segDigit i t ≠ 0 ∧
      (segDigit i t - 1) / 2 = canonSlot w n v₁ v₂ v₃ v₄ code' (uOf i (t + 1)).val ∧
      decide ((segDigit i t - 1) % 2 = 1) = decide (pathParity (ROf i t) = 1) := by
    intro i hi t ht
    obtain ⟨_, _, _, _, _, huS', _, _, _, _, _, _⟩ := hspec_i i hi
    have hin : inSep w n v₁ v₂ v₃ v₄ code' (uOf i (t + 1)).val = true := by
      simpa [S', mem_sepFinset_iff] using huS' (t + 1) (by omega)
    have hlt := (canonSlot_spec_of_inSep hin).1
    rw [valBase_eq]
    dsimp only [segDigit]
    by_cases hpar : pathParity (ROf i t) = 1
    · simp only [hpar, decide_true, Bool.toNat_true]
      exact ⟨by omega, by omega, by omega, decide_eq_true (by omega)⟩
    · simp only [hpar, decide_false, Bool.toNat_false]
      exact ⟨by omega, by omega, by omega, decide_eq_false (by omega)⟩
  -- Helper: canonical slot equality implies vertex equality for vertices in `S'`.
  have hcan_eq_imp : ∀ {x y : Fin n}, x ∈ S' → y ∈ S' →
      canonSlot w n v₁ v₂ v₃ v₄ code' x.val = canonSlot w n v₁ v₂ v₃ v₄ code' y.val → x = y := by
    intro x y hx hy heq
    have hx' : inSep w n v₁ v₂ v₃ v₄ code' x.val = true := by simpa [S', mem_sepFinset_iff] using hx
    have hy' : inSep w n v₁ v₂ v₃ v₄ code' y.val = true := by simpa [S', mem_sepFinset_iff] using hy
    have h1 := (canonSlot_spec_of_inSep hx').2.1
    have h2 := (canonSlot_spec_of_inSep hy').2.1
    exact Fin.ext (by rw [← h1, heq, h2])
  let baseFn (s' : ℕ) : ℕ :=
    if h : hasBaseSeg s' then segDigit h.choose h.choose_spec.choose_spec.choose else 0
  let compFn (r' s' : ℕ) : ℕ :=
    if h : hasCompSeg r' s' then segDigit h.choose h.choose_spec.choose_spec.choose else 0
  let pid'_base := packProfile w baseFn
  let pidComp (r' : ℕ) : ℕ := packProfile w (compFn r')
  have hbaseFn_lt : ∀ s' < w + 5, baseFn s' < valBase w := fun s' _ ↦ by
    dsimp only [baseFn]; split_ifs with h
    · exact (hsegDigit_lt h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
        h.choose_spec.choose_spec.choose_spec.1).1
    · exact valBase_pos w
  have hcompFn_lt : ∀ r' s', s' < w + 5 → compFn r' s' < valBase w := fun r' s' _ ↦ by
    dsimp only [compFn]; split_ifs with h
    · exact (hsegDigit_lt h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
        h.choose_spec.choose_spec.choose_spec.1).1
    · exact valBase_pos w
  have hbase_lt : pid'_base < profileCard w := packProfile_lt w hbaseFn_lt
  have hcomp_lt : ∀ r', pidComp r' < profileCard w := fun r' ↦ packProfile_lt w (hcompFn_lt r')
  -- Verify `baseFn` / `compFn` exact values when triggered.
  have hbase_at : ∀ {s' : ℕ} {i : Fin (w + 5)} (hi : isInt i.val) {t : ℕ} (ht : t < kOf i),
      canonSlot w n v₁ v₂ v₃ v₄ code' (uOf i t).val = s' → (ROf i t).length ≤ 2 →
      baseFn s' = segDigit i t := by
    intro s' i hi t ht hcs hlen
    have hex : hasBaseSeg s' := ⟨i, hi, t, ht, hcs, hlen⟩
    simp only [baseFn, hex, ↓reduceDIte]
    set i0 := hex.choose
    have hi0 := hex.choose_spec.choose
    set t0 := hex.choose_spec.choose_spec.choose
    have hsp0 := hex.choose_spec.choose_spec.choose_spec
    have hu_eq : uOf i0 t0 = uOf i t := hcan_eq_imp
      ((hspec_i i0 hi0 |> fun ⟨_, _, _, _, _, huS', _, _, _, _, _, _⟩ ↦
        huS' t0 (Nat.le_of_lt hsp0.1)))
      ((hspec_i i hi |> fun ⟨_, _, _, _, _, huS', _, _, _, _, _, _⟩ ↦
        huS' t (Nat.le_of_lt ht)))
      (hsp0.2.1.trans hcs.symm)
    obtain ⟨rfl, rfl⟩ := hstart_inj i0 i hi0 hi t0 t hsp0.1 ht hu_eq
    rfl
  have hcomp_at : ∀ {r' s' : ℕ} {i : Fin (w + 5)} (hi : isInt i.val) {t : ℕ} (ht : t < kOf i),
      canonSlot w n v₁ v₂ v₃ v₄ code' (uOf i t).val = s' → 2 < (ROf i t).length →
      (∀ x ∈ ROf i t, x ≠ uOf i t → x ≠ uOf i (t + 1) →
        x ∈ compFinset w n adj v₁ v₂ v₃ v₄ code' r') →
      compFn r' s' = segDigit i t := by
    intro r' s' i hi t ht hcs hlen hintC
    have hex : hasCompSeg r' s' := ⟨i, hi, t, ht, hcs, hlen, hintC⟩
    simp only [compFn, hex, ↓reduceDIte]
    set i0 := hex.choose
    have hi0 := hex.choose_spec.choose
    set t0 := hex.choose_spec.choose_spec.choose
    have hsp0 := hex.choose_spec.choose_spec.choose_spec
    have hu_eq : uOf i0 t0 = uOf i t := hcan_eq_imp
      ((hspec_i i0 hi0 |> fun ⟨_, _, _, _, _, huS', _, _, _, _, _, _⟩ ↦
        huS' t0 (Nat.le_of_lt hsp0.1)))
      ((hspec_i i hi |> fun ⟨_, _, _, _, _, huS', _, _, _, _, _, _⟩ ↦
        huS' t (Nat.le_of_lt ht)))
      (hsp0.2.1.trans hcs.symm)
    obtain ⟨rfl, rfl⟩ := hstart_inj i0 i hi0 hi t0 t hsp0.1 ht hu_eq
    rfl
  -- Prove `isBasePid ... code' pid'_base = true`!
  have hpid'_base_ok : isBasePid w n adj v₁ v₂ v₃ v₄ code' pid'_base = true := by
    rw [isBasePid_eq_true_iff, isValidPid_eq_true_iff]
    refine ⟨⟨hbase_lt, fun s' hs' ↦ ?_⟩, fun s' hs' ↦ ?_⟩
    · rw [pSlotVal_packProfile w hbaseFn_lt hs']
      by_cases hex : hasBaseSeg s'
      · right
        obtain ⟨i, hi, t, ht, hcs, hlen⟩ := hex
        rw [hbase_at hi ht hcs hlen]
        obtain ⟨_, _, _, _, _, huS', _, hinj_u, _, _, _, _⟩ := hspec_i i hi
        have hin0 : inSep w n v₁ v₂ v₃ v₄ code' (uOf i t).val = true := by
          simpa [S', mem_sepFinset_iff] using huS' t (by omega)
        have hin1 : inSep w n v₁ v₂ v₃ v₄ code' (uOf i (t + 1)).val = true := by
          simpa [S', mem_sepFinset_iff] using huS' (t + 1) (by omega)
        obtain ⟨_, _, hcan0⟩ := canonSlot_spec_of_inSep hin0
        obtain ⟨hlt1, _, hcan1⟩ := canonSlot_spec_of_inSep hin1
        obtain ⟨_, _, hdiv, _⟩ := hsegDigit_lt i hi t ht
        refine ⟨hcs ▸ hcan0, hdiv ▸ hlt1, hdiv ▸ hcan1, ?_, fun s2 hs2 ↦ ?_⟩
        · intro heq; rw [hdiv] at heq
          have hueq := hcan_eq_imp (huS' t (by omega)) (huS' (t + 1) (by omega)) (hcs.trans heq)
          have := hinj_u t (t + 1) (by omega) (by omega) hueq; omega
        · by_cases hs12 : s2 = s'
          · exact Or.inl hs12
          · rw [pSlotVal_packProfile w hbaseFn_lt hs2]
            by_cases hex2 : hasBaseSeg s2
            · right; right
              obtain ⟨i2, hi2, t2, ht2, hcs2, hlen2⟩ := hex2
              rw [hbase_at hi2 ht2 hcs2 hlen2, hdiv, (hsegDigit_lt i2 hi2 t2 ht2).2.2.1]
              intro heq
              obtain ⟨_, _, _, _, _, huS2', _, _, _, _, _, _⟩ := hspec_i i2 hi2
              have hueq := hcan_eq_imp (huS2' (t2 + 1) (by omega)) (huS' (t + 1) (by omega)) heq
              obtain ⟨rfl, rfl⟩ := hend_inj i2 i hi2 hi t2 t ht2 ht hueq
              exact hs12 (hcs2.symm.trans hcs)
            · exact Or.inr (Or.inl (by simp [baseFn, hex2]))
      · exact Or.inl (by simp [baseFn, hex])
    · rw [pSlotVal_packProfile w hbaseFn_lt hs']
      by_cases hex : hasBaseSeg s'
      · right
        obtain ⟨i, hi, t, ht, hcs, hlen⟩ := hex
        rw [hbase_at hi ht hcs hlen]
        obtain ⟨_, _, _, _, _, huS', _, hinj_u, hR, _, _, _⟩ := hspec_i i hi
        have hdip := (hR t ht).1
        obtain ⟨_, _, hdiv, hmod⟩ := hsegDigit_lt i hi t ht
        have hRne : ROf i t ≠ [] := isDipath_ne_nil hdip
        rcases hRc : ROf i t with _ | ⟨a, rest⟩
        · exact absurd hRc hRne
        have ha : a = uOf i t := Option.some.inj (by simpa [hRc] using hdip.2.1)
        subst ha
        rcases rest with _ | ⟨b, rest'⟩
        · exfalso
          have hlast := hdip.2.2.1; rw [hRc] at hlast
          have heq : uOf i t = uOf i (t + 1) := Option.some.inj (by simpa using hlast)
          have := hinj_u t (t + 1) (by omega) (by omega) heq; omega
        · have hnil : rest' = [] := by
            cases rest' with
            | nil => rfl
            | cons _ _ => rw [hRc] at hlen; simp at hlen
          subst hnil
          have hb : b = uOf i (t + 1) := Option.some.inj (by simpa [hRc] using hdip.2.2.1)
          subst hb
          have hadj : G.Adj (uOf i t) (uOf i (t + 1)) := by
            have hc := hdip.2.2.2; rw [hRc] at hc; exact (List.isChain_cons_cons.mp hc).1
          have hpar1 : pathParity (ROf i t) = 1 := by rw [hRc]; simp [pathParity_eq_length]
          have hodd : (segDigit i t - 1) % 2 = 1 := by
            simpa [hpar1] using hmod
          have hin0 : inSep w n v₁ v₂ v₃ v₄ code' (uOf i t).val = true := by
            simpa [S', mem_sepFinset_iff] using huS' t (by omega)
          have hin1 : inSep w n v₁ v₂ v₃ v₄ code' (uOf i (t + 1)).val = true := by
            simpa [S', mem_sepFinset_iff] using huS' (t + 1) (by omega)
          have hv0 := (canonSlot_spec_of_inSep hin0).2.1
          have hv1 := (canonSlot_spec_of_inSep hin1).2.1
          rw [hdiv, ← hcs, hv0, hv1]
          exact ⟨hodd, hadj⟩
      · exact Or.inl (by simp [baseFn, hex])
  -- Prove `RealizesPid ... code' (compFinset code' r') (pidComp r')` for each active child `r'`.
  have hcomp_real : ∀ r' < n, cm.getD r' false = true →
      isMinCompRep w n adj v₁ v₂ v₃ v₄ code' r' = true →
      RealizesPid w n adj v₁ v₂ v₃ v₄ code'
        (compFinset w n adj v₁ v₂ v₃ v₄ code' r') (pidComp r') := by
    intro r' hr' hrcm hrmin
    have hval_c : isValidPid w n v₁ v₂ v₃ v₄ code' (pidComp r') = true := by
      rw [isValidPid_eq_true_iff]
      refine ⟨hcomp_lt r', fun s' hs' ↦ ?_⟩
      rw [pSlotVal_packProfile w (hcompFn_lt r') hs']
      by_cases hex : hasCompSeg r' s'
      · right
        obtain ⟨i, hi, t, ht, hcs, hlen, hintC⟩ := hex
        rw [hcomp_at hi ht hcs hlen hintC]
        obtain ⟨_, _, _, _, _, huS', _, hinj_u, _, _, _, _⟩ := hspec_i i hi
        have hin0 : inSep w n v₁ v₂ v₃ v₄ code' (uOf i t).val = true := by
          simpa [S', mem_sepFinset_iff] using huS' t (by omega)
        have hin1 : inSep w n v₁ v₂ v₃ v₄ code' (uOf i (t + 1)).val = true := by
          simpa [S', mem_sepFinset_iff] using huS' (t + 1) (by omega)
        obtain ⟨_, _, hcan0⟩ := canonSlot_spec_of_inSep hin0
        obtain ⟨hlt1, _, hcan1⟩ := canonSlot_spec_of_inSep hin1
        obtain ⟨_, _, hdiv, _⟩ := hsegDigit_lt i hi t ht
        refine ⟨hcs ▸ hcan0, hdiv ▸ hlt1, hdiv ▸ hcan1, ?_, fun s2 hs2 ↦ ?_⟩
        · intro heq; rw [hdiv] at heq
          have hueq := hcan_eq_imp (huS' t (by omega)) (huS' (t + 1) (by omega)) (hcs.trans heq)
          have := hinj_u t (t + 1) (by omega) (by omega) hueq; omega
        · by_cases hs12 : s2 = s'
          · exact Or.inl hs12
          · rw [pSlotVal_packProfile w (hcompFn_lt r') hs2]
            by_cases hex2 : hasCompSeg r' s2
            · right; right
              obtain ⟨i2, hi2, t2, ht2, hcs2, hlen2, hintC2⟩ := hex2
              rw [hcomp_at hi2 ht2 hcs2 hlen2 hintC2, hdiv, (hsegDigit_lt i2 hi2 t2 ht2).2.2.1]
              intro heq
              obtain ⟨_, _, _, _, _, huS2', _, _, _, _, _, _⟩ := hspec_i i2 hi2
              have hueq := hcan_eq_imp (huS2' (t2 + 1) (by omega)) (huS' (t + 1) (by omega)) heq
              obtain ⟨rfl, rfl⟩ := hend_inj i2 i hi2 hi t2 t ht2 ht hueq
              exact hs12 (hcs2.symm.trans hcs)
            · exact Or.inr (Or.inl (by simp [compFn, hex2]))
      · exact Or.inl (by simp [compFn, hex])
    let Q' : Fin (w + 5) → List (Fin n) := fun s' ↦
      if h : hasCompSeg r' s'.val then ROf h.choose h.choose_spec.choose_spec.choose else []
    refine ⟨hval_c, Q', fun s' hs'_act ↦ ?_, fun s1 s2 hne hact1 hact2 x hxC hx1 hx2 ↦ ?_⟩
    · rw [pSlotVal_packProfile w (hcompFn_lt r') s'.isLt] at hs'_act ⊢
      have hex : hasCompSeg r' s'.val := by
        by_contra hno; exact hs'_act (by simp [compFn, hno])
      set i := hex.choose
      have hi := hex.choose_spec.choose
      set t := hex.choose_spec.choose_spec.choose
      obtain ⟨ht, hcs, hlen, hintC⟩ := hex.choose_spec.choose_spec.choose_spec
      have hQ'eq : Q' s' = ROf i t := by simp [Q', hex, i, t]
      have hcf_eq : compFn r' s'.val = segDigit i t := hcomp_at hi ht hcs hlen hintC
      obtain ⟨_, _, _, _, _, huS', _, _, hR, _, _, _⟩ := hspec_i i hi
      obtain ⟨_, _, hdiv, hmod⟩ := hsegDigit_lt i hi t ht
      have hin0 : inSep w n v₁ v₂ v₃ v₄ code' (uOf i t).val = true := by
        simpa [S', mem_sepFinset_iff] using huS' t (Nat.le_of_lt ht)
      have hin1 : inSep w n v₁ v₂ v₃ v₄ code' (uOf i (t + 1)).val = true := by
        simpa [S', mem_sepFinset_iff] using huS' (t + 1) ht
      have hv0 := (canonSlot_spec_of_inSep hin0).2.1
      have hv1 := (canonSlot_spec_of_inSep hin1).2.1
      rw [hcf_eq, hdiv, hmod]
      have hu0_eq : (⟨slotVal n v₁ v₂ v₃ v₄ code' s'.val, slotVal_lt hn hv₁ hv₂ hv₃ hv₄⟩ : Fin n) =
          uOf i t := Fin.ext (by rw [← hcs]; exact hv0)
      have hu1_eq : (⟨slotVal n v₁ v₂ v₃ v₄ code'
            (canonSlot w n v₁ v₂ v₃ v₄ code' (uOf i (t + 1)).val),
          slotVal_lt hn hv₁ hv₂ hv₃ hv₄⟩ : Fin n) = uOf i (t + 1) := Fin.ext hv1
      refine ⟨slotVal_lt hn hv₁ hv₂ hv₃ hv₄, slotVal_lt hn hv₁ hv₂ hv₃ hv₄, ?_, ?_, ?_⟩
      · rw [hQ'eq, hu0_eq, hu1_eq]; exact (hR t ht).1
      · rw [hQ'eq]
        have hzm2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases hzm2 (pathParity (ROf i t)) with h0 | h0 <;> simp [h0]
      · intro x hx hxs hxt
        rw [hQ'eq] at hx
        exact hintC x hx (hu0_eq ▸ hxs) (hu1_eq ▸ hxt)
    · rw [pSlotVal_packProfile w (hcompFn_lt r') s1.isLt] at hact1
      rw [pSlotVal_packProfile w (hcompFn_lt r') s2.isLt] at hact2
      have hex1 : hasCompSeg r' s1.val := by by_contra hno; exact hact1 (by simp [compFn, hno])
      have hex2 : hasCompSeg r' s2.val := by by_contra hno; exact hact2 (by simp [compFn, hno])
      set i1 := hex1.choose; have hi1 := hex1.choose_spec.choose
      set t1 := hex1.choose_spec.choose_spec.choose
      obtain ⟨ht1, hcs1, _, _⟩ := hex1.choose_spec.choose_spec.choose_spec
      set i2 := hex2.choose; have hi2 := hex2.choose_spec.choose
      set t2 := hex2.choose_spec.choose_spec.choose
      obtain ⟨ht2, hcs2, _, _⟩ := hex2.choose_spec.choose_spec.choose_spec
      have hx1' : x ∈ ROf i1 t1 := by simpa [Q', hex1, i1, t1] using hx1
      have hx2' : x ∈ ROf i2 t2 := by simpa [Q', hex2, i2, t2] using hx2
      have hxCS : x ∈ C \ S' := compFinset_subset_of_validChildSep hvc hr' hrcm hxC
      obtain ⟨_, _, _, _, _, _, _, _, _, hmem1, hdisj1, _⟩ := hspec_i i1 hi1
      obtain ⟨_, _, _, _, _, _, _, _, _, hmem2, _, _⟩ := hspec_i i2 hi2
      by_cases hii : i1 = i2
      · have htne : t1 ≠ t2 := fun h ↦ hne (Fin.ext (by
          rw [← hcs1, ← hcs2]
          change canonSlot w n v₁ v₂ v₃ v₄ code' (uOf i1 t1).val =
            canonSlot w n v₁ v₂ v₃ v₄ code' (uOf i2 t2).val
          rw [hii, h]))
        have hx2'' : x ∈ ROf i1 t2 := by rw [hii]; exact hx2'
        have ht2' : t2 < kOf i1 := by rw [hii]; exact ht2
        exact hdisj1 t1 t2 ht1 ht2' htne x hxCS hx1' hx2''
      · exact hdisjQ i1 i2 hii hi1.2.1 hi2.2.1 x (Finset.mem_sdiff.mp hxCS).1
          (hmem1 t1 ht1 x hx1') (hmem2 t2 ht2 x hx2')
  -- Apply `fold_mergeMasks_complete` to show `pid'` lies in `combineChildren`!
  let pred (r' : ℕ) : Bool := cm.getD r' false && isMinCompRep w n adj v₁ v₂ v₃ v₄ code' r'
  have hbase_mem : (baseMask w n adj v₁ v₂ v₃ v₄ code').getD pid'_base false = true :=
    baseMask_getD_eq_true_iff.mpr ⟨hbase_lt, hpid'_base_ok⟩
  have hrow_mem : ∀ r' < n, pred r' = true →
      (tableRow w n table code' r').getD (pidComp r') false = true := by
    intro r' hr' hpr
    simp only [pred, Bool.and_eq_true] at hpr
    exact hchild r' hr' hpr.1 hpr.2 (pidComp r') (hcomp_lt r') (hcomp_real r' hr' hpr.1 hpr.2)
  have hdisj_src : ∀ s' < w + 5,
      (pSlotVal w pid'_base s' ≠ 0 → ∀ r' < n, pred r' = true → pSlotVal w (pidComp r') s' = 0) ∧
      (∀ r₁ < n, ∀ r₂ < n, pred r₁ = true → pred r₂ = true → r₁ ≠ r₂ →
        pSlotVal w (pidComp r₁) s' ≠ 0 → pSlotVal w (pidComp r₂) s' = 0) := by
    intro s' hs'
    rw [pSlotVal_packProfile w hbaseFn_lt hs']
    refine ⟨fun hact r' hr' hpr ↦ ?_, fun r₁ hr1 r₂ hr2 hp1 hp2 hne hact1 ↦ ?_⟩
    · rw [pSlotVal_packProfile w (hcompFn_lt r') hs']
      have hexB : hasBaseSeg s' := by by_contra hno; exact hact (by simp [baseFn, hno])
      by_contra hneC
      have hexC : hasCompSeg r' s' := by by_contra hno; exact hneC (by simp [compFn, hno])
      obtain ⟨i1, hi1, t1, ht1, hcs1, hlen1⟩ := hexB
      obtain ⟨i2, hi2, t2, ht2, hcs2, hlen2, _⟩ := hexC
      have hu_eq := hcan_eq_imp
        ((hspec_i i1 hi1 |> fun ⟨_, _, _, _, _, huS', _, _, _, _, _, _⟩ ↦ huS' t1 (by omega)))
        ((hspec_i i2 hi2 |> fun ⟨_, _, _, _, _, huS', _, _, _, _, _, _⟩ ↦ huS' t2 (by omega)))
        (hcs1.trans hcs2.symm)
      obtain ⟨rfl, rfl⟩ := hstart_inj i1 i2 hi1 hi2 t1 t2 ht1 ht2 hu_eq
      omega
    · rw [pSlotVal_packProfile w (hcompFn_lt r₁) hs'] at hact1
      rw [pSlotVal_packProfile w (hcompFn_lt r₂) hs']
      have hex1 : hasCompSeg r₁ s' := by by_contra hno; exact hact1 (by simp [compFn, hno])
      by_contra hne2
      have hex2 : hasCompSeg r₂ s' := by by_contra hno; exact hne2 (by simp [compFn, hno])
      obtain ⟨i1, hi1, t1, ht1, hcs1, hlen1, hint1⟩ := hex1
      obtain ⟨i2, hi2, t2, ht2, hcs2, _, hint2⟩ := hex2
      have hu_eq := hcan_eq_imp
        ((hspec_i i1 hi1 |> fun ⟨_, _, _, _, _, huS', _, _, _, _, _, _⟩ ↦ huS' t1 (by omega)))
        ((hspec_i i2 hi2 |> fun ⟨_, _, _, _, _, huS', _, _, _, _, _, _⟩ ↦ huS' t2 (by omega)))
        (hcs1.trans hcs2.symm)
      obtain ⟨rfl, rfl⟩ := hstart_inj i1 i2 hi1 hi2 t1 t2 ht1 ht2 hu_eq
      -- `ROf i1 t1` has length `> 2`, so pick an internal vertex in both `compFinset`s.
      obtain ⟨_, _, _, _, _, _, _, _, hR, _, _, _⟩ := hspec_i i1 hi1
      have hdip := (hR t1 ht1).1
      rcases hRc : ROf i1 t1 with _ | ⟨a, rest⟩
      · exact absurd hRc (isDipath_ne_nil hdip)
      rcases rest with _ | ⟨b, rest'⟩
      · rw [hRc] at hlen1; simp at hlen1
      have ha : a = uOf i1 t1 := Option.some.inj (by simpa [hRc] using hdip.2.1)
      subst ha
      have hbu : b ≠ uOf i1 t1 := fun h ↦ (List.nodup_cons.mp (hRc ▸ hdip.1)).1 (by simp [h])
      have hbv : b ≠ uOf i1 (t1 + 1) := by
        intro h; subst h
        rcases rest' with _ | ⟨c, cs⟩
        · rw [hRc] at hlen1; simp at hlen1
        · have hmem : uOf i1 (t1 + 1) ∈ c :: cs :=
            List.mem_of_getLast? (by simpa [hRc] using hdip.2.2.1)
          exact (List.nodup_cons.mp (List.nodup_cons.mp (hRc ▸ hdip.1)).2).1 hmem
      have hb1 := hint1 b (by rw [hRc]; simp) hbu hbv
      have hb2 := hint2 b (by rw [hRc]; simp) hbu hbv
      simp only [pred, Bool.and_eq_true] at hp1 hp2
      exact Finset.disjoint_left.mp
        (compFinset_disjoint_of_ne_minRep (r₁ := ⟨r₁, hr1⟩) (r₂ := ⟨r₂, hr2⟩) hp1.2 hp2.2
          (fun h ↦ hne (congrArg Fin.val h))) hb1 hb2
  have hdisj_tgt : ∀ s1 < w + 5, ∀ s2 < w + 5,
      (pSlotVal w pid'_base s1 ≠ 0 → ∀ r' < n, pred r' = true → pSlotVal w (pidComp r') s2 ≠ 0 →
        (pSlotVal w pid'_base s1 - 1) / 2 ≠ (pSlotVal w (pidComp r') s2 - 1) / 2) ∧
      (∀ r₁ < n, ∀ r₂ < n, pred r₁ = true → pred r₂ = true → r₁ ≠ r₂ →
        pSlotVal w (pidComp r₁) s1 ≠ 0 → pSlotVal w (pidComp r₂) s2 ≠ 0 →
        (pSlotVal w (pidComp r₁) s1 - 1) / 2 ≠ (pSlotVal w (pidComp r₂) s2 - 1) / 2) := by
    intro s1 hs1 s2 hs2
    rw [pSlotVal_packProfile w hbaseFn_lt hs1]
    refine ⟨fun hact1 r' hr' hpr hact2 heq ↦ ?_, fun r₁ hr1 r₂ hr2 hp1 hp2 hne hact1 hact2 heq ↦ ?_⟩
    · rw [pSlotVal_packProfile w (hcompFn_lt r') hs2] at hact2 heq
      have hex1 : hasBaseSeg s1 := by by_contra hno; exact hact1 (by simp [baseFn, hno])
      have hex2 : hasCompSeg r' s2 := by by_contra hno; exact hact2 (by simp [compFn, hno])
      obtain ⟨i1, hi1, t1, ht1, hcs1, hlen1⟩ := hex1
      obtain ⟨i2, hi2, t2, ht2, hcs2, hlen2, _⟩ := hex2
      rw [hbase_at hi1 ht1 hcs1 hlen1, hcomp_at hi2 ht2 hcs2 hlen2 (by assumption),
        (hsegDigit_lt i1 hi1 t1 ht1).2.2.1, (hsegDigit_lt i2 hi2 t2 ht2).2.2.1] at heq
      have hu_eq := hcan_eq_imp
        ((hspec_i i1 hi1 |> fun ⟨_, _, _, _, _, huS', _, _, _, _, _, _⟩ ↦
          huS' (t1 + 1) (by omega)))
        ((hspec_i i2 hi2 |> fun ⟨_, _, _, _, _, huS', _, _, _, _, _, _⟩ ↦
          huS' (t2 + 1) (by omega))) heq
      obtain ⟨rfl, rfl⟩ := hend_inj i1 i2 hi1 hi2 t1 t2 ht1 ht2 hu_eq
      omega
    · rw [pSlotVal_packProfile w (hcompFn_lt r₁) hs1] at hact1 heq
      rw [pSlotVal_packProfile w (hcompFn_lt r₂) hs2] at hact2 heq
      have hex1 : hasCompSeg r₁ s1 := by by_contra hno; exact hact1 (by simp [compFn, hno])
      have hex2 : hasCompSeg r₂ s2 := by by_contra hno; exact hact2 (by simp [compFn, hno])
      obtain ⟨i1, hi1, t1, ht1, hcs1, hlen1, hint1⟩ := hex1
      obtain ⟨i2, hi2, t2, ht2, hcs2, hlen2, hint2⟩ := hex2
      rw [hcomp_at hi1 ht1 hcs1 hlen1 hint1, hcomp_at hi2 ht2 hcs2 hlen2 hint2,
        (hsegDigit_lt i1 hi1 t1 ht1).2.2.1, (hsegDigit_lt i2 hi2 t2 ht2).2.2.1] at heq
      have hu_eq := hcan_eq_imp
        ((hspec_i i1 hi1 |> fun ⟨_, _, _, _, _, huS', _, _, _, _, _, _⟩ ↦
          huS' (t1 + 1) (by omega)))
        ((hspec_i i2 hi2 |> fun ⟨_, _, _, _, _, huS', _, _, _, _, _, _⟩ ↦
          huS' (t2 + 1) (by omega))) heq
      obtain ⟨rfl, rfl⟩ := hend_inj i1 i2 hi1 hi2 t1 t2 ht1 ht2 hu_eq
      obtain ⟨_, _, _, _, _, _, _, _, hR, _, _, _⟩ := hspec_i i1 hi1
      have hdip := (hR t1 ht1).1
      rcases hRc : ROf i1 t1 with _ | ⟨a, rest⟩
      · exact absurd hRc (isDipath_ne_nil hdip)
      rcases rest with _ | ⟨b, rest'⟩
      · rw [hRc] at hlen1; simp at hlen1
      have ha : a = uOf i1 t1 := Option.some.inj (by simpa [hRc] using hdip.2.1)
      subst ha
      have hbu : b ≠ uOf i1 t1 := fun h ↦ (List.nodup_cons.mp (hRc ▸ hdip.1)).1 (by simp [h])
      have hbv : b ≠ uOf i1 (t1 + 1) := by
        intro h; subst h
        rcases rest' with _ | ⟨c, cs⟩
        · rw [hRc] at hlen1; simp at hlen1
        · have hmem : uOf i1 (t1 + 1) ∈ c :: cs :=
            List.mem_of_getLast? (by simpa [hRc] using hdip.2.2.1)
          exact (List.nodup_cons.mp (List.nodup_cons.mp (hRc ▸ hdip.1)).2).1 hmem
      simp only [pred, Bool.and_eq_true] at hp1 hp2
      exact Finset.disjoint_left.mp
        (compFinset_disjoint_of_ne_minRep (r₁ := ⟨r₁, hr1⟩) (r₂ := ⟨r₂, hr2⟩) hp1.2 hp2.2
          (fun h ↦ hne (congrArg Fin.val h)))
        (hint1 b (by rw [hRc]; simp) hbu hbv) (hint2 b (by rw [hRc]; simp) hbu hbv)
  have hcomb_mem := fold_mergeMasks_complete pred (fun r' ↦ tableRow w n table code' r')
    (baseMask w n adj v₁ v₂ v₃ v₄ code') pid'_base hbase_lt hbase_mem pidComp
    (fun r' _ _ ↦ hcomp_lt r') hrow_mem hdisj_src hdisj_tgt
  set pid' := packProfile w fun s' ↦
    if pSlotVal w pid'_base s' ≠ 0 then pSlotVal w pid'_base s'
    else (List.range n).foldl
      (fun a r' ↦ if pred r' && decide (pSlotVal w (pidComp r') s' ≠ 0)
        then pSlotVal w (pidComp r') s' else a) 0
  -- Exact slot values of `pid'`: active iff `hasSegAt s'`, with value `segDigit i t`!
  have hpid'_lt : pid' < profileCard w := by
    refine packProfile_lt w fun s' hs' ↦ ?_
    split_ifs with h0
    · exact pSlotVal_lt ..
    · have haux : ∀ m, (List.range m).foldl
          (fun a r' ↦ if pred r' && decide (pSlotVal w (pidComp r') s' ≠ 0)
            then pSlotVal w (pidComp r') s' else a) 0 < valBase w := by
        intro m; induction m with
        | zero => exact valBase_pos w
        | succ m ihm =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          split_ifs
          · exact pSlotVal_lt ..
          · exact ihm
      exact haux n
  have hpid'_dig : ∀ s' < w + 5,
      (∀ (i : Fin (w + 5)) (hi : isInt i.val) (t : ℕ), t < kOf i →
        canonSlot w n v₁ v₂ v₃ v₄ code' (uOf i t).val = s' →
        pSlotVal w pid' s' = segDigit i t) ∧
      (¬ hasSegAt s' → pSlotVal w pid' s' = 0) := by
    intro s' hs'
    have hfold_val : ∀ (m : ℕ),
        (∀ r' < m, pred r' = true → pSlotVal w (pidComp r') s' = 0) →
        (List.range m).foldl
          (fun a r' ↦ if pred r' && decide (pSlotVal w (pidComp r') s' ≠ 0)
            then pSlotVal w (pidComp r') s' else a) 0 = 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hall
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h0 := ihm fun r' hr' hpr ↦ hall r' (by omega) hpr
        rw [h0]
        by_cases hpm : pred m = true
        · simp [hall m (by omega) hpm]
        · simp [Bool.eq_false_iff.mpr hpm]
    have hfold_hit : ∀ (m r₀ : ℕ), r₀ < m → pred r₀ = true → pSlotVal w (pidComp r₀) s' ≠ 0 →
        (∀ r' < m, pred r' = true → r' ≠ r₀ → pSlotVal w (pidComp r') s' = 0) →
        (List.range m).foldl
          (fun a r' ↦ if pred r' && decide (pSlotVal w (pidComp r') s' ≠ 0)
            then pSlotVal w (pidComp r') s' else a) 0 = pSlotVal w (pidComp r₀) s' := by
      intro m
      induction m with
      | zero => intro _ h; omega
      | succ m ihm =>
        intro r₀ hr0 hpr0 hne0 hrest
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr0 with hlt | rfl
        · rw [ihm r₀ hlt hpr0 hne0 fun r' hr' hpr hne ↦ hrest r' (by omega) hpr hne]
          by_cases hpm : pred m = true
          · simp [hrest m (by omega) hpm (by omega)]
          · simp [Bool.eq_false_iff.mpr hpm]
        · simp [hpr0, hne0]
    have hdig_raw : pSlotVal w pid' s' =
        if pSlotVal w pid'_base s' ≠ 0 then pSlotVal w pid'_base s'
        else (List.range n).foldl
          (fun a r' ↦ if pred r' && decide (pSlotVal w (pidComp r') s' ≠ 0)
            then pSlotVal w (pidComp r') s' else a) 0 :=
      pSlotVal_packProfile w (fun j hj ↦ by
        split_ifs
        · exact pSlotVal_lt ..
        · have hflt : ∀ m, (List.range m).foldl
              (fun a r' ↦ if pred r' && decide (pSlotVal w (pidComp r') j ≠ 0)
                then pSlotVal w (pidComp r') j else a) 0 < valBase w := by
            intro m; induction m with
            | zero => exact valBase_pos w
            | succ m ihm =>
              simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              split_ifs
              · exact pSlotVal_lt ..
              · exact ihm
          exact hflt n) hs'
    refine ⟨fun i hi t ht hcs ↦ ?_, fun hno ↦ ?_⟩
    · rw [hdig_raw]
      by_cases hlen : (ROf i t).length ≤ 2
      · have hbv : pSlotVal w pid'_base s' = segDigit i t := by
          rw [pSlotVal_packProfile w hbaseFn_lt hs']; exact hbase_at hi ht hcs hlen
        have hbv_ne : pSlotVal w pid'_base s' ≠ 0 := by
          rw [hbv]; exact (hsegDigit_lt i hi t ht).2.1
        split_ifs
        exact hbv
      · have hlen2 : 2 < (ROf i t).length := by omega
        obtain ⟨_, _, _, _, _, _, _, _, hR, _, _, _⟩ := hspec_i i hi
        obtain ⟨r₀, hr0cm, hr0min, hr0int⟩ :=
          segment_internals_in_single_comp hvc (hR t ht).1 hlen2 (hR t ht).2
        have hpr0 : pred r₀.val = true := by
          simp only [pred, cm, hr0cm, hr0min, Bool.and_self]
        have hcv : pSlotVal w (pidComp r₀.val) s' = segDigit i t := by
          rw [pSlotVal_packProfile w (hcompFn_lt r₀.val) hs']
          exact hcomp_at hi ht hcs hlen2 hr0int
        have hne0 : pSlotVal w (pidComp r₀.val) s' ≠ 0 := by
          rw [hcv]; exact (hsegDigit_lt i hi t ht).2.1
        have hbase0 : pSlotVal w pid'_base s' = 0 := by
          by_contra hbn
          exact hne0 ((hdisj_src s' hs').1 hbn r₀.val r₀.isLt hpr0)
        simp only [hbase0, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [hfold_hit n r₀.val r₀.isLt hpr0 hne0 (fun r' hr' hpr hner ↦
          (hdisj_src s' hs').2 r₀.val r₀.isLt r' hr' hpr0 hpr hner.symm hne0), hcv]
    · rw [hdig_raw]
      have hbase0 : pSlotVal w pid'_base s' = 0 := by
        rw [pSlotVal_packProfile w hbaseFn_lt hs']
        have hnb : ¬ hasBaseSeg s' := fun ⟨i, hi, t, ht, hcs, _⟩ ↦ hno ⟨i, hi, t, ht, hcs⟩
        simp [baseFn, hnb]
      simp only [hbase0, ne_eq, not_true_eq_false, ↓reduceIte]
      refine hfold_val n fun r' _ _ ↦ ?_
      rw [pSlotVal_packProfile w (hcompFn_lt r') hs']
      have hnc : ¬ hasCompSeg r' s' := fun ⟨i, hi, t, ht, hcs, _, _⟩ ↦ hno ⟨i, hi, t, ht, hcs⟩
      simp [compFn, hnc]
  -- Check `isValidPid ... code' pid' = true`!
  have hpid'_valid : isValidPid w n v₁ v₂ v₃ v₄ code' pid' = true := by
    rw [isValidPid_eq_true_iff]
    refine ⟨hpid'_lt, fun s' hs' ↦ ?_⟩
    by_cases hex : hasSegAt s'
    · right
      obtain ⟨i, hi, t, ht, hcs⟩ := hex
      rw [(hpid'_dig s' hs').1 i hi t ht hcs]
      obtain ⟨_, _, _, _, _, huS', _, hinj_u, _, _, _, _⟩ := hspec_i i hi
      have hin0 : inSep w n v₁ v₂ v₃ v₄ code' (uOf i t).val = true := by
        simpa [S', mem_sepFinset_iff] using huS' t (by omega)
      have hin1 : inSep w n v₁ v₂ v₃ v₄ code' (uOf i (t + 1)).val = true := by
        simpa [S', mem_sepFinset_iff] using huS' (t + 1) (by omega)
      obtain ⟨_, _, hcan0⟩ := canonSlot_spec_of_inSep hin0
      obtain ⟨hlt1, _, hcan1⟩ := canonSlot_spec_of_inSep hin1
      obtain ⟨_, _, hdiv, _⟩ := hsegDigit_lt i hi t ht
      refine ⟨hcs ▸ hcan0, hdiv ▸ hlt1, hdiv ▸ hcan1, ?_, fun s2 hs2 ↦ ?_⟩
      · intro heq; rw [hdiv] at heq
        have hueq := hcan_eq_imp (huS' t (by omega)) (huS' (t + 1) (by omega)) (hcs.trans heq)
        have := hinj_u t (t + 1) (by omega) (by omega) hueq; omega
      · by_cases hs12 : s2 = s'
        · exact Or.inl hs12
        · by_cases hex2 : hasSegAt s2
          · right; right
            obtain ⟨i2, hi2, t2, ht2, hcs2⟩ := hex2
            rw [(hpid'_dig s2 hs2).1 i2 hi2 t2 ht2 hcs2, hdiv, (hsegDigit_lt i2 hi2 t2 ht2).2.2.1]
            intro heq
            obtain ⟨_, _, _, _, _, huS2', _, _, _, _, _, _⟩ := hspec_i i2 hi2
            have hueq := hcan_eq_imp (huS2' (t2 + 1) (by omega)) (huS' (t + 1) (by omega)) heq
            obtain ⟨rfl, rfl⟩ := hend_inj i2 i hi2 hi t2 t ht2 ht hueq
            exact hs12 (hcs2.symm.trans hcs)
          · exact Or.inr (Or.inl ((hpid'_dig s2 hs2).2 hex2))
    · exact Or.inl ((hpid'_dig s' hs').2 hex)
  -- Check `followSlotVal ... code' code pid' i cm = pSlotVal w pid_int i` for every canonical `i`!
  have hfollow_eq : ∀ i < w + 5, isCanonSlot n v₁ v₂ v₃ v₄ code i = true →
      followSlotVal w n v₁ v₂ v₃ v₄ code' code pid' i cm = pSlotVal w pid_int i := by
    intro i hi hcanI
    rw [hint_dig i hi]
    by_cases hiInt : isInt i
    · simp only [hiInt, ↓reduceIte]
      let iF : Fin (w + 5) := ⟨i, hi⟩
      obtain ⟨hs, ht, hk1, hu0, huk, huS', hmidC, hinj_u, _, _, _, hparQ⟩ := hspec_i iF hiInt
      have hin0' : inSep w n v₁ v₂ v₃ v₄ code' (slotVal n v₁ v₂ v₃ v₄ code i) = true := by
        have := huS' 0 (by omega); rw [hu0] at this; simpa [S', mem_sepFinset_iff] using this
      obtain ⟨hi'_lt, hi'_val, _⟩ := canonSlot_spec_of_inSep hin0'
      set i' := canonSlot w n v₁ v₂ v₃ v₄ code' (slotVal n v₁ v₂ v₃ v₄ code i)
      have hi'_ne : i' ≠ w + 5 := by omega
      have hcs0 : canonSlot w n v₁ v₂ v₃ v₄ code' (uOf iF 0).val = i' := by rw [hu0]
      have hv0_eq : pSlotVal w pid' i' = segDigit iF 0 :=
        (hpid'_dig i' hi'_lt).1 iF hiInt 0 (by omega) hcs0
      have hv0_ne : pSlotVal w pid' i' ≠ 0 := by
        rw [hv0_eq]; exact (hsegDigit_lt iF hiInt 0 (by omega)).2.1
      -- Bound `kOf iF ≤ w + 5` via distinctness of `uOf iF t ∈ S'`.
      have hk_le : kOf iF ≤ w + 5 := by
        let fcan : Fin (kOf iF + 1) → Fin (w + 5) := fun t ↦
          ⟨canonSlot w n v₁ v₂ v₃ v₄ code' (uOf iF t.val).val,
            (canonSlot_spec_of_inSep
              (by simpa [S', mem_sepFinset_iff] using huS' t.val (by omega))).1⟩
        have hf_inj : Function.Injective fcan := fun a b hab ↦ Fin.ext <|
          hinj_u a.val b.val (by omega) (by omega) <| hcan_eq_imp
            (huS' a.val (by omega)) (huS' b.val (by omega)) (congrArg Fin.val hab)
        have := Fintype.card_le_of_injective fcan hf_inj
        simp only [Fintype.card_fin] at this
        omega
      let seq (t : ℕ) : ℕ := canonSlot w n v₁ v₂ v₃ v₄ code' (uOf iF (t + 1)).val
      let pars (t : ℕ) : Bool :=
        (List.range (t + 1)).foldl (fun acc s ↦ xor acc (decide (pathParity (ROf iF s) = 1))) false
      have hchain := followStep_complete_chain (w := w) (n := n) (v₁ := v₁) (v₂ := v₂)
        (v₃ := v₃) (v₄ := v₄) (code' := code') (code := code) (pid' := pid') (i := i) (cm := cm)
        (m := kOf iF) hk1 hk_le seq pars
        (fun t ht ↦ by
          have hin_t : inSep w n v₁ v₂ v₃ v₄ code' (uOf iF (t + 1)).val = true := by
            simpa [S', mem_sepFinset_iff] using huS' (t + 1) (by omega)
          obtain ⟨hst_lt, hst_val, _⟩ := canonSlot_spec_of_inSep hin_t
          have huC : uOf iF (t + 1) ∈ C := hmidC (t + 1) (by omega) (by omega)
          have hnotS : uOf iF (t + 1) ∉ S :=
            Finset.disjoint_left.mp (compFinset_disjoint_sepFinset w n adj v₁ v₂ v₃ v₄ code r) huC
          have hnotS_b : inSep w n v₁ v₂ v₃ v₄ code (uOf iF (t + 1)).val = false := by
            simp only [S, mem_sepFinset_iff] at hnotS
            exact Bool.eq_false_iff.mpr hnotS
          have hcm_b : cm.getD (uOf iF (t + 1)).val false = true := mem_compFinset_iff.mp huC
          have hdig_t : pSlotVal w pid' (seq t) = segDigit iF (t + 1) :=
            (hpid'_dig (seq t) hst_lt).1 iF hiInt (t + 1) (by omega) rfl
          obtain ⟨_, hne_t, hdiv_t, hmod_t⟩ := hsegDigit_lt iF hiInt (t + 1) (by omega)
          refine ⟨by dsimp only [seq]; rw [hst_val]; exact hnotS_b,
            by dsimp only [seq]; rw [hst_val]; exact hcm_b,
            by rw [hdig_t]; exact hne_t,
            by rw [hdig_t, hdiv_t], ?_⟩
          rw [hdig_t, hmod_t]
          simp only [pars, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil])
        (by
          have hk0 : kOf iF - 1 + 1 = kOf iF := by omega
          have hin_end : inSep w n v₁ v₂ v₃ v₄ code' (uOf iF (kOf iF)).val = true := by
            simpa [S', mem_sepFinset_iff] using huS' (kOf iF) le_rfl
          have hval_end := (canonSlot_spec_of_inSep hin_end).2.1
          dsimp only [seq]
          rw [hk0, hval_end, huk]
          exact inSep_eq_true_iff.mpr ⟨_, (hv i hi hiInt.2.1).2.1, rfl⟩)
        (by
          have hk0 : kOf iF - 1 + 1 = kOf iF := by omega
          have hin_end : inSep w n v₁ v₂ v₃ v₄ code' (uOf iF (kOf iF)).val = true := by
            simpa [S', mem_sepFinset_iff] using huS' (kOf iF) le_rfl
          have hval_end := (canonSlot_spec_of_inSep hin_end).2.1
          dsimp only [seq]
          rw [hk0, hval_end, huk]
          obtain ⟨_, hjlt, hcanJ, hij, _⟩ := hv i hi hiInt.2.1
          rw [canonSlot_eq_self_of_isCanon hjlt hcanJ]
          exact hij.symm)
      have hinit_eq : (((pSlotVal w pid' i' - 1) / 2, decide ((pSlotVal w pid' i' - 1) % 2 = 1)),
          (false, true)) = ((seq 0, pars 0), (false, true)) := by
        rw [hv0_eq]
        obtain ⟨_, _, hdiv0, hmod0⟩ := hsegDigit_lt iF hiInt 0 (by omega)
        simp [seq, pars, hdiv0, hmod0]
      rw [followSlotVal_eq]
      dsimp only
      change (if i' = w + 5 then 0
        else if pSlotVal w pid' i' = 0 then 0
        else
          let res := (followStep w n v₁ v₂ v₃ v₄ code' code pid' i cm)^[w + 5]
            (((pSlotVal w pid' i' - 1) / 2, decide ((pSlotVal w pid' i' - 1) % 2 = 1)),
              (false, true))
          if (res.2.2 && res.2.1) = true then 1 + 2 * res.1.1 + res.1.2.toNat
          else valBase w) = _
      simp only [hi'_ne, hv0_ne, ↓reduceIte]
      rw [hinit_eq, hchain]
      dsimp only
      simp only [Bool.and_self, ↓reduceIte]
      have hk0 : kOf iF - 1 + 1 = kOf iF := by omega
      have hin_end : inSep w n v₁ v₂ v₃ v₄ code' (uOf iF (kOf iF)).val = true := by
        simpa [S', mem_sepFinset_iff] using huS' (kOf iF) le_rfl
      have hval_end := (canonSlot_spec_of_inSep hin_end).2.1
      obtain ⟨_, hjlt, hcanJ, _, _⟩ := hv i hi hiInt.2.1
      have hslot_end : canonSlot w n v₁ v₂ v₃ v₄ code
          (slotVal n v₁ v₂ v₃ v₄ code' (seq (kOf iF - 1))) = (pSlotVal w pid i - 1) / 2 := by
        dsimp only [seq]
        rw [hk0, hval_end, huk]
        exact canonSlot_eq_self_of_isCanon hjlt hcanJ
      have hpar_end : pars (kOf iF - 1) = decide ((pSlotVal w pid i - 1) % 2 = 1) := by
        have hQpar := (hQ iF hiInt.2.1).choose_spec.choose_spec.2.1
        have hzm := zmod2_foldl_eq_bool_xor (fun t ↦ pathParity (ROf iF t)) (kOf iF)
        rw [← hparQ, hQpar] at hzm
        have hp_eq : pars (kOf iF - 1) =
            (List.range (kOf iF)).foldl
              (fun acc s ↦ acc ^^ decide (pathParity (ROf iF s) = 1)) false := by
          simp [pars, hk0]
        rw [hp_eq]
        dsimp only [iF] at hzm
        cases h1 : (List.range (kOf iF)).foldl
            (fun acc s ↦ acc ^^ decide (pathParity (ROf iF s) = 1)) false <;>
          cases h2 : decide ((pSlotVal w pid i - 1) % 2 = 1)
        · rfl
        · rw [h1, h2] at hzm; exact absurd hzm (by decide)
        · rw [h1, h2] at hzm; exact absurd hzm (by decide)
        · rfl
      rw [hslot_end, hpar_end]
      have hpos : 0 < pSlotVal w pid i := Nat.pos_of_ne_zero hiInt.2.1
      have hmod2 : (pSlotVal w pid i - 1) % 2 = 0 ∨ (pSlotVal w pid i - 1) % 2 = 1 := by omega
      rcases hmod2 with hm0 | hm1
      · simp only [hm0, zero_ne_one, decide_false, Bool.toNat_false, add_zero]; omega
      · simp only [hm1, decide_true, Bool.toNat_true]; omega
    · simp only [hiInt, ↓reduceIte]
      rw [followSlotVal_eq]
      dsimp only
      set i' := canonSlot w n v₁ v₂ v₃ v₄ code' (slotVal n v₁ v₂ v₃ v₄ code i)
      by_cases hi'_eq : i' = w + 5
      · simp [hi'_eq]
      · simp only [hi'_eq, ↓reduceIte]
        have hin' : inSep w n v₁ v₂ v₃ v₄ code' (slotVal n v₁ v₂ v₃ v₄ code i) = true := by
          by_contra hno; exact hi'_eq (canonSlot_eq_of_not_inSep (Bool.eq_false_iff.mpr hno))
        obtain ⟨hi'_lt, hi'_val, _⟩ := canonSlot_spec_of_inSep hin'
        have hno_seg : ¬ hasSegAt i' := by
          rintro ⟨i2, hi2, t2, ht2, hcs2⟩
          obtain ⟨hs2, _, _, hu02, _, huS2', hmid2, _, _, _, _, _⟩ := hspec_i i2 hi2
          have hu_val : (uOf i2 t2).val = slotVal n v₁ v₂ v₃ v₄ code i := by
            have hin2 : inSep w n v₁ v₂ v₃ v₄ code' (uOf i2 t2).val = true := by
              simpa [S', mem_sepFinset_iff] using huS2' t2 (by omega)
            rw [← (canonSlot_spec_of_inSep hin2).2.1, hcs2, hi'_val]
          rcases Nat.eq_zero_or_pos t2 with rfl | ht2pos
          · rw [hu02] at hu_val
            have hc2 := (hv i2.val i2.isLt hi2.2.1).1
            have heq := slotVal_inj_of_isCanon hc2 hcanI hu_val
            exact hiInt (heq ▸ hi2)
          · have huC : uOf i2 t2 ∈ C := hmid2 t2 ht2pos ht2
            have huS : uOf i2 t2 ∈ S := by
              simp only [S, mem_sepFinset_iff,
                inSep_eq_true_iff]
              exact ⟨i, hi, hu_val.symm⟩
            exact Finset.disjoint_left.mp
              (compFinset_disjoint_sepFinset w n adj v₁ v₂ v₃ v₄ code r) huC huS
        rw [(hpid'_dig i' hi'_lt).2 hno_seg]
        simp
  -- Hence `projectPidVal ... pid' cm = pid_int`, `projectPidValid = true`, and
  -- `mergePid w pid_dir pid_int = pid`!
  have hproj_eq : projectPidVal w n v₁ v₂ v₃ v₄ code' code pid' cm = pid_int := by
    have hfl_lt : ∀ i < w + 5,
        (if isCanonSlot n v₁ v₂ v₃ v₄ code i then
          followSlotVal w n v₁ v₂ v₃ v₄ code' code pid' i cm else 0) < valBase w := by
      intro i hi
      split_ifs with hc
      · rw [hfollow_eq i hi hc]; exact pSlotVal_lt ..
      · exact valBase_pos w
    refine pid_ext w (packProfile_lt w hfl_lt) hint_lt fun i hi ↦ ?_
    rw [projectPidVal_eq_packProfile]
    rw [pSlotVal_packProfile w hfl_lt hi]
    split_ifs with hc
    · exact hfollow_eq i hi hc
    · rw [hint_dig i hi]
      have hni : ¬ isInt i := fun h ↦ hc (hv i hi h.2.1).1
      simp [hni]
  have hint_valid : isValidPid w n v₁ v₂ v₃ v₄ code pid_int = true := by
    rw [isValidPid_eq_true_iff]
    refine ⟨hint_lt, fun i hi ↦ ?_⟩
    rw [hint_dig i hi]
    split_ifs with hI
    · right
      obtain ⟨hcI, hjlt, hcJ, hij, hinj⟩ := hv i hi hI.2.1
      refine ⟨hcI, hjlt, hcJ, hij, fun i' hi' ↦ ?_⟩
      by_cases hii' : i' = i
      · exact Or.inl hii'
      · rw [hint_dig i' hi']
        split_ifs with hI'
        · exact Or.inr (Or.inr fun heq ↦ hii' (hinj i' hi' hI'.2.1 heq))
        · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  have hproj_valid : projectPidValid w n v₁ v₂ v₃ v₄ code' code pid' cm = true := by
    rw [projectPidValid_eq_true_iff]
    refine ⟨hpid'_valid, fun i hi ↦ ?_, hproj_eq ▸ hint_valid⟩
    by_cases hc : isCanonSlot n v₁ v₂ v₃ v₄ code i = true
    · right; rw [hfollow_eq i hi hc]; exact pSlotVal_lt ..
    · left; exact Bool.eq_false_iff.mpr hc
  have hcan_di : canMergePid w pid_dir pid_int = true := by
    rw [canMergePid_eq_true_iff]
    refine ⟨fun i hi ↦ ?_, fun i1 hi1 ↦ ?_⟩
    · rw [hdir_dig i hi, hint_dig i hi]
      by_cases hd : isDirect i
      · right; have hni : ¬ isInt i := fun hI ↦ by omega
        simp [hni]
      · left; simp [hd]
    · rw [hdir_dig i1 hi1]
      by_cases hd : isDirect i1
      · right; intro i2 hi2
        rw [hint_dig i2 hi2]
        by_cases hI : isInt i2
        · right
          simp only [hd, hI, ↓reduceIte]
          intro heq
          have h12 := (hv i1 hi1 hd.2.1).2.2.2.2 i2 hi2 hI.2.1 heq.symm
          subst h12; omega
        · left; simp [hI]
      · left; simp [hd]
  have hmerge_eq : mergePid w pid_dir pid_int = pid := by
    refine pid_ext w
      (packProfile_lt w fun i _ ↦ by split_ifs <;> exact pSlotVal_lt ..) hpid_lt fun i hi ↦ ?_
    rw [mergePid_eq_packProfile]
    rw [pSlotVal_packProfile w (fun j _ ↦ by split_ifs <;> exact pSlotVal_lt ..) hi,
      hdir_dig i hi, hint_dig i hi]
    by_cases h0 : pSlotVal w pid i = 0
    · have hnd : ¬ isDirect i := fun h ↦ h.2.1 h0
      have hni : ¬ isInt i := fun h ↦ h.2.1 h0
      simp [hnd, hni, h0]
    · by_cases hlen : (Q ⟨i, hi⟩).length ≤ 2
      · have hd : isDirect i := ⟨hi, h0, hlen⟩
        simp [hd, h0]
      · have hnd : ¬ isDirect i := fun h ↦ hlen h.2.2
        have hI : isInt i := ⟨hi, h0, by omega⟩
        simp [hnd, hI]
  have hproj_mem : (projectMask w n v₁ v₂ v₃ v₄ code' code cm
      (combineChildren w n adj v₁ v₂ v₃ v₄ code r code' table)).getD pid_int false = true := by
    rw [← hproj_eq]
    exact projectMask_getD_eq_true_of hpid'_lt hcomb_mem hproj_valid
  have hbm_dir : (baseMask w n adj v₁ v₂ v₃ v₄ code).getD pid_dir false = true :=
    baseMask_getD_eq_true_iff.mpr ⟨hdir_lt, hdir_base⟩
  have hmerged_mem : (mergeMasks w (baseMask w n adj v₁ v₂ v₃ v₄ code)
      (projectMask w n v₁ v₂ v₃ v₄ code' code cm
        (combineChildren w n adj v₁ v₂ v₃ v₄ code r code' table))).getD pid false = true := by
    rw [← hmerge_eq]
    exact mergeMasks_getD_eq_true_of hdir_lt hint_lt hbm_dir hproj_mem hcan_di
  exact stepRow_getD_of_branch hcode' hpid_lt hvc hmerged_mem

/-- Main bottom-up induction on `k`: for every bag `t` of a width-`≤ w` tree decomposition `(T, X)`,
every `r < n` with `|compFinset (bagCode t) r| ≤ k`, and every profile `pid` realized on
`(bagCode t, compFinset (bagCode t) r)`, round `k` of `stepTable` sets bit `(bagCode t, r, pid)`. -/
theorem tableComplete_iter {w n m : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ : ℕ}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n)
    {T : SimpleGraph (Fin m)} {X : Fin m → Set (Fin n)}
    (hTD : (underlyingGraph (digraphOfBits n adj)).IsTreeDecomposition T X)
    (bagCode : Fin m → ℕ)
    (hbag_lt : ∀ t : Fin m, bagCode t < n ^ (w + 1))
    (hbag_eq : ∀ (t : Fin m) (u : Fin n),
      u ∈ sepFinset w n v₁ v₂ v₃ v₄ (bagCode t) ↔
        u ∈ X t ∨ u ∈ ({⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩, ⟨v₄, hv₄⟩} : Finset (Fin n))) :
    ∀ k (t : Fin m) (r : Fin n) (pid : ℕ),
      (compFinset w n adj v₁ v₂ v₃ v₄ (bagCode t) r.val).card ≤ k →
      RealizesPid w n adj v₁ v₂ v₃ v₄ (bagCode t)
        (compFinset w n adj v₁ v₂ v₃ v₄ (bagCode t) r.val) pid →
      ((stepTable w n adj v₁ v₂ v₃ v₄)^[k] (initTable w n adj v₁ v₂ v₃ v₄)).getD
        ((bagCode t * n + r.val) * profileCard w + pid) false = true := by
  intro k
  induction k with
  | zero =>
    intro t r pid hcard hreal
    have hempty : compFinset w n adj v₁ v₂ v₃ v₄ (bagCode t) r.val = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    obtain ⟨hval, Q, hQ, _⟩ := hreal
    obtain ⟨hpid_lt, hv⟩ := isValidPid_elim hval
    have hbase : isBasePid w n adj v₁ v₂ v₃ v₄ (bagCode t) pid = true := by
      rw [isBasePid_eq_true_iff]
      refine ⟨hval, fun i hi ↦ ?_⟩
      by_cases h0 : pSlotVal w pid i = 0
      · exact Or.inl h0
      · right
        obtain ⟨hs, ht, hdip, hpar, hint⟩ := hQ ⟨i, hi⟩ h0
        have hQne : Q ⟨i, hi⟩ ≠ [] := isDipath_ne_nil hdip
        rcases hQc : Q ⟨i, hi⟩ with _ | ⟨a, rest⟩
        · exact absurd hQc hQne
        have ha : a = ⟨_, hs⟩ := Option.some.inj (by simpa [hQc] using hdip.2.1)
        subst ha
        rcases rest with _ | ⟨b, rest'⟩
        · exfalso
          have heq : (⟨_, hs⟩ : Fin n) = ⟨_, ht⟩ :=
            Option.some.inj (by simpa [hQc] using hdip.2.2.1)
          obtain ⟨hcI, _, hcJ, hij, _⟩ := hv i hi h0
          exact hij (slotVal_inj_of_isCanon hcI hcJ (congrArg Fin.val heq))
        · have hnil : rest' = [] := by
            cases rest' with
            | nil => rfl
            | cons c cs =>
              exfalso
              have hb_ne_s : b ≠ ⟨_, hs⟩ := fun h ↦
                (List.nodup_cons.mp (hQc ▸ hdip.1)).1 (by simp [h])
              have hb_ne_t : b ≠ ⟨_, ht⟩ := fun h ↦ by
                subst h
                have hmem : (⟨_, ht⟩ : Fin n) ∈ c :: cs :=
                  List.mem_of_getLast? (by simpa [hQc] using hdip.2.2.1)
                exact (List.nodup_cons.mp (List.nodup_cons.mp (hQc ▸ hdip.1)).2).1 hmem
              have hb_mem := hint b (by rw [hQc]; simp) hb_ne_s hb_ne_t
              rw [hempty] at hb_mem; cases hb_mem
          subst hnil
          have hb : b = ⟨_, ht⟩ := Option.some.inj (by simpa [hQc] using hdip.2.2.1)
          subst hb
          have hadj := (List.isChain_cons_cons.mp (hQc ▸ hdip.2.2.2)).1
          have hodd : (pSlotVal w pid i - 1) % 2 = 1 := by
            rw [hQc] at hpar
            simp only [pathParity_eq_length, List.length_cons, List.length_nil] at hpar
            by_contra hno
            simp only [decide_eq_false hno, Bool.false_eq_true, ↓reduceIte] at hpar
            exact (by decide : (1 : ZMod 2) ≠ 0) hpar
          exact ⟨hodd, hadj⟩
    rw [Function.iterate_zero_apply, initTable_getD_eq_true_iff (hbag_lt t) r.isLt hpid_lt]
    exact hbase
  | succ k ih =>
    intro t r pid hcard hreal
    rw [Function.iterate_succ_apply']
    have hpid_lt : pid < profileCard w := (isValidPid_elim hreal.1).1
    by_cases hle : (compFinset w n adj v₁ v₂ v₃ v₄ (bagCode t) r.val).card ≤ k
    · exact stepTable_mono_bit (hbag_lt t) r.isLt hpid_lt (ih t r pid hle hreal)
    · have hr_notS : r ∉ sepFinset w n v₁ v₂ v₃ v₄ (bagCode t) := by
        intro hrS
        have hempty : compFinset w n adj v₁ v₂ v₃ v₄ (bagCode t) r.val = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          rw [mem_compFinset_iff] at hu
          obtain ⟨p, hav⟩ := (compMask_getD_eq_true_iff (r := r) (u := u)).mp hu
          exact hav r (SimpleGraph.Walk.start_mem_support p) hrS
        rw [hempty, Finset.card_empty] at hle; exact hle (Nat.zero_le k)
      obtain ⟨t₁, hvc⟩ := exists_child_bag_of_comp hv₁ hv₂ hv₃ hv₄ hTD bagCode hbag_eq t r hr_notS
      have hrow : (stepRow w n adj v₁ v₂ v₃ v₄ (bagCode t) r.val
          ((stepTable w n adj v₁ v₂ v₃ v₄)^[k] (initTable w n adj v₁ v₂ v₃ v₄))).getD
          pid false = true := by
        refine stepRow_complete_of_validChildSep hv₁ hv₂ hv₃ hv₄ (hbag_lt t₁) hvc hreal ?_
        intro r' hr' hrcm _ pid' hpid' hreal'
        -- Strict cardinality drop: `C' ⊆ C \ S'` and `C ∩ S' ≠ ∅`, so `|C'| < |C| ≤ k + 1`!
        have hsub : compFinset w n adj v₁ v₂ v₃ v₄ (bagCode t₁) r' ⊆
            compFinset w n adj v₁ v₂ v₃ v₄ (bagCode t) r.val \
              sepFinset w n v₁ v₂ v₃ v₄ (bagCode t₁) :=
          compFinset_subset_of_validChildSep hvc hr' hrcm
        have hlt_card : (compFinset w n adj v₁ v₂ v₃ v₄ (bagCode t₁) r').card <
            (compFinset w n adj v₁ v₂ v₃ v₄ (bagCode t) r.val).card := by
          obtain ⟨_, c, hcn, hcC, hcS1⟩ := validChildSep_eq_true_iff.mp hvc
          have hc_memC : (⟨c, hcn⟩ : Fin n) ∈ compFinset w n adj v₁ v₂ v₃ v₄ (bagCode t) r.val :=
            mem_compFinset_iff.mpr hcC
          have hc_not : (⟨c, hcn⟩ : Fin n) ∉
              compFinset w n adj v₁ v₂ v₃ v₄ (bagCode t) r.val \
                sepFinset w n v₁ v₂ v₃ v₄ (bagCode t₁) := by
            simp [mem_sepFinset_iff, hcS1]
          exact lt_of_le_of_lt (Finset.card_le_card hsub)
            (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset, fun h ↦ hc_not (h.symm ▸ hc_memC)⟩))
        have hbit := ih t₁ ⟨r', hr'⟩ pid'
          (by change (compFinset _ _ _ _ _ _ _ _ r').card ≤ k; omega) hreal'
        exact tableRow_getD_eq_true_iff.mpr ⟨hpid', hbit⟩
      rw [stepTable_getD_eq_true_iff (hbag_lt t) r.isLt hpid_lt]
      exact hrow


end SeparatorProfileStep

end Papers.arxiv_2407_00237
