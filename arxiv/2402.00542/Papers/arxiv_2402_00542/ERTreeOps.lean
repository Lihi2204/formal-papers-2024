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

/-!
# Extended Resolution Parity Tree Rotations and Top-Down Leaf Swaps

This module provides the Extended Resolution tree-manipulation primitives over `V ⊕ ℕ` used to
prove the ER parity reordering lemma (`ReorderingER.lean`):

* `HasTree`, `HasTreeCNF`, `FreshFrom`, `AuxLt`, `LeavesInl`: tree coverage and fresh-variable
  watermark invariants.
* `flattenToLeftComb_er` & `unflattenFromLeftComb_er`: `≤ 48 * m` ER lines between left combs and
  balanced binary trees.
* `swapAtPath_er`: top-down swap of any leaf at depth `d` with the top literal in `≤ 96 * d` ER
  lines without changing tree shape.
-/

public section

namespace Papers.arxiv_2402_00542

open Cslib Cslib.Logic.PL

section ERTreePreds

variable {V : Type*}

/-- Every internal node of `t` has its `xor3` clauses covered (up to `ClauseEquiv`) in `ls`. -/
@[expose] def HasTree (ls : CNF (V ⊕ ℕ)) : ParityTree (V ⊕ ℕ) → Prop
  | .leaf _ => True
  | .node L R p => HasXor3 ls L.rootLit R.rootLit (p, true) ∧ HasTree ls L ∧ HasTree ls R

/-- Complete tree-CNF coverage in `ls`: both the top gate `xor3 t.rootLit q₁ q₂` and `HasTree`. -/
@[expose] def HasTreeCNF (ls : CNF (V ⊕ ℕ)) (t : ParityTree (V ⊕ ℕ))
    (q₁ q₂ : Literal (V ⊕ ℕ)) : Prop :=
  HasXor3 ls t.rootLit q₁ q₂ ∧ HasTree ls t

/-- Fresh-variable watermark for an ER proof over `V ⊕ ℕ`: no literal in `ls` uses `Sum.inr k`
with `k ≥ fresh`. -/
@[expose] def FreshFrom (ls : CNF (V ⊕ ℕ)) (fresh : ℕ) : Prop :=
  ∀ cl ∈ ls, ∀ l ∈ cl, ∀ k ≥ fresh, l.1 ≠ Sum.inr k

/-- All internal variables of `t` avoid `Sum.inr k` for `k ≥ hi`. -/
@[expose] def AuxLt (hi : ℕ) (t : ParityTree (V ⊕ ℕ)) : Prop :=
  ∀ p ∈ t.auxVars, ∀ k ≥ hi, p ≠ Sum.inr k

/-- All leaf variables of `t` are embedded original variables `Sum.inl _`. -/
@[expose] def LeavesInl (t : ParityTree (V ⊕ ℕ)) : Prop :=
  ∀ l ∈ t.leaves, ∃ v, l.1 = Sum.inl v

theorem HasTree.mono {ls₁ ls₂ : CNF (V ⊕ ℕ)} (hsub : ∀ c ∈ ls₁, c ∈ ls₂)
    {t : ParityTree (V ⊕ ℕ)} (ht : HasTree ls₁ t) : HasTree ls₂ t := by
  induction t with
  | leaf _ => trivial
  | node L R p ihL ihR => exact ⟨ht.1.mono hsub, ihL ht.2.1, ihR ht.2.2⟩

theorem HasTreeCNF.mono {ls₁ ls₂ : CNF (V ⊕ ℕ)} (hsub : ∀ c ∈ ls₁, c ∈ ls₂)
    {t : ParityTree (V ⊕ ℕ)} {q₁ q₂ : Literal (V ⊕ ℕ)} (ht : HasTreeCNF ls₁ t q₁ q₂) :
    HasTreeCNF ls₂ t q₁ q₂ :=
  ⟨ht.1.mono hsub, ht.2.mono hsub⟩

theorem FreshFrom.mono {ls : CNF (V ⊕ ℕ)} {f₁ f₂ : ℕ} (hle : f₁ ≤ f₂) (h : FreshFrom ls f₁) :
    FreshFrom ls f₂ :=
  fun cl hcl l hl k hk => h cl hcl l hl k (hle.trans hk)

theorem AuxLt.mono {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) {t : ParityTree (V ⊕ ℕ)} (h : AuxLt h₁ t) :
    AuxLt h₂ t :=
  fun p hp k hk => h p hp k (hle.trans hk)

theorem HasXor3.of_perm {ls : CNF (V ⊕ ℕ)} {a b c a' b' c' : Literal (V ⊕ ℕ)}
    (hp : List.Perm [a, b, c] [a', b', c']) (h : HasXor3 ls a b c) : HasXor3 ls a' b' c' := by
  intro cl hcl
  obtain ⟨cl', hcl', heq⟩ := xor3_clauseEquiv_of_perm hp cl hcl
  obtain ⟨d, hd, heq'⟩ := h cl' hcl'
  exact ⟨d, hd, heq.trans heq'⟩

theorem HasTree.of_clauses_covered {ls : CNF (V ⊕ ℕ)} {t : ParityTree (V ⊕ ℕ)}
    (h : ∀ cl ∈ t.clauses, ∃ d ∈ ls, ClauseEquiv cl d) : HasTree ls t := by
  induction t with
  | leaf _ => trivial
  | node L R p ihL ihR =>
    refine ⟨fun cl hcl => h cl (List.mem_append_left _ (List.mem_append_left _ hcl)),
      ihL fun cl hcl => h cl (List.mem_append_left _ (List.mem_append_right _ hcl)),
      ihR fun cl hcl => h cl (List.mem_append_right _ hcl)⟩

theorem HasTree.clauses_covered {ls : CNF (V ⊕ ℕ)} {t : ParityTree (V ⊕ ℕ)}
    (ht : HasTree ls t) : ∀ cl ∈ t.clauses, ∃ d ∈ ls, ClauseEquiv cl d := by
  induction t with
  | leaf _ => intro cl hcl; simp at hcl
  | node L R p ihL ihR =>
    intro cl hcl
    simp only [ParityTree.clauses_node, List.mem_append] at hcl
    rcases hcl with (h | h) | h
    · exact ht.1 cl h
    · exact ihL ht.2.1 cl h
    · exact ihR ht.2.2 cl h

/-- Relabeling commutes with `parityChain`. -/
theorem relabel_parityChain {W : Type*} (f : V → W) (n : ℕ)
    (X : Fin n → Literal V) (T : Fin (n - 3) → V) :
    (parityChain n X T).relabel f =
      parityChain n (fun i => (f (X i).1, (X i).2)) (fun j => f (T j)) := by
  match n with
  | 0 => rfl
  | 1 =>
    simp only [parityChain_one, CNF.relabel, Clause.relabel, List.map_cons, List.map_nil]
    rcases X 0 with ⟨v, b⟩; rfl
  | 2 =>
    simp only [parityChain_two, xor2_eq, CNF.relabel, Clause.relabel, List.map_cons, List.map_nil]
    rcases X 0 with ⟨v0, b0⟩; rcases X 1 with ⟨v1, b1⟩; rfl
  | 3 =>
    simp only [parityChain_three]
    exact relabel_xor3 f (X 0) (X 1) (X 2)
  | m + 4 =>
    simp only [parityChain_add_four, CNF.relabel, List.map_append, List.map_flatMap]
    have h1 := relabel_xor3 f (X 0) (X 1) (T ⟨0, by omega⟩, true)
    have h3 := relabel_xor3 f (T ⟨m, by omega⟩, true) (X ⟨m + 2, by omega⟩) (X ⟨m + 3, by omega⟩)
    simp only [CNF.relabel] at h1 h3
    rw [h1, h3]
    congr 2
    refine List.flatMap_congr fun j _ => ?_
    exact relabel_xor3 f (T ⟨j.val, by omega⟩, true) (X ⟨j.val + 2, by omega⟩)
      (T ⟨j.val + 1, by omega⟩, true)

/-- Helper: `t.rootLit.1 ≠ Sum.inr k` for `k ≥ hi` when `LeavesInl t` and `AuxLt hi t`. -/
theorem rootLit_ne_inr {hi : ℕ} {t : ParityTree (V ⊕ ℕ)}
    (hlv : LeavesInl t) (haux : AuxLt hi t) :
    ∀ k ≥ hi, t.rootLit.1 ≠ Sum.inr k := by
  intro k hk
  rcases t.rootLit_mem_leaves_or_aux with h | h
  · obtain ⟨v, hv⟩ := hlv _ h; rw [hv]; intro heq; cases heq
  · exact haux _ h k hk

/-- Helper: provenance implies `AuxLt fresh' t'`. -/
theorem auxLt_of_prov {fresh fresh' : ℕ} {t t' : ParityTree (V ⊕ ℕ)}
    (haux : AuxLt fresh t) (hfle : fresh ≤ fresh')
    (hprov : ∀ q ∈ t'.auxVars, q ∈ t.auxVars ∨ ∃ k, fresh ≤ k ∧ k < fresh' ∧ q = Sum.inr k) :
    AuxLt fresh' t' := by
  intro q hq k hk
  rcases hprov q hq with h1 | ⟨j, _, hj, rfl⟩
  · exact haux q h1 k (hfle.trans hk)
  · intro heq; have := Sum.inr.inj heq; omega

/-- Helper: `setLeaf` preserves `Nodup` of leaf variables when `newL.1` is absent from
`t.leaves`. -/
private theorem setLeaf_leaves_nodup {W : Type*} {t : ParityTree W} {path : List Bool}
    (hpath : t.ValidPath path) (hnd : (t.leaves.map Prod.fst).Nodup)
    {newL : Literal W} (hnew : ∀ l ∈ t.leaves, l.1 ≠ newL.1) :
    ((t.setLeaf path newL).leaves.map Prod.fst).Nodup := by
  induction t generalizing path with
  | leaf _ =>
    cases path with
    | nil => simp
    | cons _ _ => exact hpath.elim
  | node L R _ ihL ihR =>
    cases path with
    | nil => exact hpath.elim
    | cons b rest =>
      simp only [ParityTree.leaves_node, List.map_append, List.nodup_append] at hnd
      cases b
      · simp only [ParityTree.setLeaf_node_false, ParityTree.leaves_node, List.map_append,
          List.nodup_append]
        refine ⟨ihL hpath hnd.1 fun l hl => hnew l (List.mem_append_left _ hl), hnd.2.1,
          fun x hx y hy => ?_⟩
        obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.1 hx
        obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.1 hy
        rcases L.mem_setLeaf_leaves rest newL l₁ hl₁ with rfl | hl₁'
        · exact (hnew l₂ (List.mem_append_right _ hl₂)).symm
        · exact hnd.2.2 _ (List.mem_map.2 ⟨l₁, hl₁', rfl⟩) _ (List.mem_map.2 ⟨l₂, hl₂, rfl⟩)
      · simp only [ParityTree.setLeaf_node_true, ParityTree.leaves_node, List.map_append,
          List.nodup_append]
        refine ⟨hnd.1, ihR hpath hnd.2.1 fun l hl => hnew l (List.mem_append_right _ hl),
          fun x hx y hy => ?_⟩
        obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.1 hx
        obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.1 hy
        rcases R.mem_setLeaf_leaves rest newL l₂ hl₂ with rfl | hl₂'
        · exact hnew l₁ (List.mem_append_left _ hl₁)
        · exact hnd.2.2 _ (List.mem_map.2 ⟨l₁, hl₁, rfl⟩) _ (List.mem_map.2 ⟨l₂, hl₂', rfl⟩)

/-- Helper: `Valid` for right rotation replacing `r` by fresh `k ≥ hi`. -/
private theorem valid_replace_child_aux {hi : ℕ}
    {L A B : ParityTree (V ⊕ ℕ)} {r p : V ⊕ ℕ} {k : ℕ} (hk : hi ≤ k)
    (hv : (ParityTree.node L (ParityTree.node A B r) p).Valid)
    (hlv : LeavesInl (ParityTree.node L (ParityTree.node A B r) p))
    (haux : AuxLt hi (ParityTree.node L (ParityTree.node A B r) p)) :
    (ParityTree.node (ParityTree.node L A (Sum.inr k)) B p).Valid := by
  have hk_not_old : ∀ q ∈ (ParityTree.node L (ParityTree.node A B r) p).auxVars, q ≠ Sum.inr k :=
    fun q hq => haux q hq k hk
  rcases hv with ⟨hnd_aux, hnd_lv, hdisj⟩
  have haux_nd : (ParityTree.node (ParityTree.node L A (Sum.inr k)) B p).auxVars.Nodup := by
    simp only [ParityTree.auxVars_node, List.nodup_cons, List.mem_append, List.mem_cons, not_or,
      List.nodup_append] at hnd_aux ⊢
    refine ⟨⟨⟨fun h => hk_not_old p (by simp) h,
        ⟨hnd_aux.1.1, hnd_aux.1.2.2.1⟩⟩, hnd_aux.1.2.2.2⟩,
      ⟨⟨fun h => hk_not_old (Sum.inr k) (by simp [h]) rfl,
        fun h => hk_not_old (Sum.inr k) (by simp [h]) rfl⟩,
       ⟨hnd_aux.2.1, hnd_aux.2.2.1.2.1,
        fun x hx y hy => hnd_aux.2.2.2 x hx y (Or.inr (Or.inl hy))⟩⟩,
      hnd_aux.2.2.1.2.2.1,
      fun x hx y hy => by
        rcases hx with rfl | (hx | hx)
        · exact (hk_not_old y (by simp [hy])).symm
        · exact hnd_aux.2.2.2 x hx y (Or.inr (Or.inr hy))
        · exact hnd_aux.2.2.1.2.2.2 x hx y hy⟩
  refine ⟨haux_nd, by simpa [List.append_assoc] using hnd_lv,
    fun q hq l hl => ?_⟩
  have hl' : l ∈ (ParityTree.node L (ParityTree.node A B r) p).leaves := by
    simpa [List.append_assoc] using hl
  simp only [ParityTree.auxVars_node, List.mem_cons, List.mem_append] at hq
  rcases hq with rfl | ((rfl | (h | h)) | h)
  · exact hdisj q (by simp) l hl'
  · obtain ⟨v, hv_l⟩ := hlv l hl'; rw [hv_l]; intro h; cases h
  · exact hdisj q (by simp [h]) l hl'
  · exact hdisj q (by simp [h]) l hl'
  · exact hdisj q (by simp [h]) l hl'

/-- Symmetric `Valid` preservation for left rotation replacing `r` by fresh `k ≥ hi`. -/
private theorem valid_replace_left_aux {hi : ℕ}
    {L A B : ParityTree (V ⊕ ℕ)} {r p : V ⊕ ℕ} {k : ℕ} (hk : hi ≤ k)
    (hv : (ParityTree.node (ParityTree.node L A r) B p).Valid)
    (hlv : LeavesInl (ParityTree.node (ParityTree.node L A r) B p))
    (haux : AuxLt hi (ParityTree.node (ParityTree.node L A r) B p)) :
    (ParityTree.node L (ParityTree.node A B (Sum.inr k)) p).Valid := by
  have hk_not_old : ∀ q ∈ (ParityTree.node (ParityTree.node L A r) B p).auxVars, q ≠ Sum.inr k :=
    fun q hq => haux q hq k hk
  rcases hv with ⟨hnd_aux, hnd_lv, hdisj⟩
  have haux_nd : (ParityTree.node L (ParityTree.node A B (Sum.inr k)) p).auxVars.Nodup := by
    simp only [ParityTree.auxVars_node, List.nodup_cons, List.mem_append, List.mem_cons, not_or,
      List.nodup_append] at hnd_aux ⊢
    refine ⟨⟨hnd_aux.1.1.2.1, ⟨fun h => hk_not_old p (by simp) h,
        ⟨hnd_aux.1.1.2.2, hnd_aux.1.2⟩⟩⟩,
      hnd_aux.2.1.2.1,
      ⟨⟨fun h => hk_not_old (Sum.inr k) (by simp [h]) rfl,
        fun h => hk_not_old (Sum.inr k) (by simp [h]) rfl⟩,
       ⟨hnd_aux.2.1.2.2.1, hnd_aux.2.2.1, fun x hx y hy =>
         hnd_aux.2.2.2 x (Or.inr (Or.inr hx)) y hy⟩⟩,
      fun x hx y hy => by
        rcases hy with rfl | (hy | hy)
        · exact hk_not_old x (by simp [hx])
        · exact hnd_aux.2.1.2.2.2 x hx y hy
        · exact hnd_aux.2.2.2 x (Or.inr (Or.inl hx)) y hy⟩
  refine ⟨haux_nd, by simpa [List.append_assoc] using hnd_lv,
    fun q hq l hl => ?_⟩
  have hl' : l ∈ (ParityTree.node (ParityTree.node L A r) B p).leaves := by
    simpa [List.append_assoc] using hl
  simp only [ParityTree.auxVars_node, List.mem_cons, List.mem_append] at hq
  rcases hq with rfl | (h | (rfl | (h | h)))
  · exact hdisj q (by simp) l hl'
  · exact hdisj q (by simp [h]) l hl'
  · obtain ⟨v, hv_l⟩ := hlv l hl'; rw [hv_l]; intro h; cases h
  · exact hdisj q (by simp [h]) l hl'
  · exact hdisj q (by simp [h]) l hl'

/-- Helper: reassembling `node L' (leaf r) p` preserves `Valid` under provenance on `L'`. -/
private theorem valid_node_leaf_of_prov {fresh fresh' : ℕ}
    {L L' : ParityTree (V ⊕ ℕ)} {r : Literal (V ⊕ ℕ)} {p : V ⊕ ℕ}
    (hv : (ParityTree.node L (.leaf r) p).Valid)
    (hlv : LeavesInl (ParityTree.node L (.leaf r) p))
    (haux : AuxLt fresh (ParityTree.node L (.leaf r) p))
    (hLv : L'.Valid) (hLlv : L'.leaves = L.leaves)
    (hprov : ∀ q ∈ L'.auxVars, q ∈ L.auxVars ∨ ∃ k, fresh ≤ k ∧ k < fresh' ∧ q = Sum.inr k) :
    (ParityTree.node L' (.leaf r) p).Valid := by
  have hp_not_L' : p ∉ L'.auxVars := by
    intro hm
    rcases hprov p hm with h1 | ⟨k, hk, _, heq⟩
    · have hnd := hv.1
      simp only [ParityTree.auxVars_node, ParityTree.auxVars_leaf, List.append_nil,
        List.nodup_cons] at hnd
      exact hnd.1 h1
    · exact haux p (by simp) k hk heq
  have hr_inl : ∃ v, r.1 = Sum.inl v := hlv r (by simp)
  refine ⟨by simp [hp_not_L', hLv.1],
    by simpa [hLlv] using hv.2.1, fun q hq l hl => ?_⟩
  have hl_old : l ∈ (ParityTree.node L (.leaf r) p).leaves := by
    simpa [hLlv] using hl
  simp only [ParityTree.auxVars_node, ParityTree.auxVars_leaf, List.append_nil, List.mem_cons] at hq
  rcases hq with rfl | hqL'
  · exact hv.2.2 q (by simp) l hl_old
  · simp only [ParityTree.leaves_node, ParityTree.leaves_leaf, List.mem_append,
      List.mem_singleton] at hl
    rcases hl with hlL' | rfl
    · exact hLv.2.2 q hqL' l hlL'
    · rcases hprov q hqL' with h1 | ⟨k, _, _, rfl⟩
      · exact hv.2.2 q (by simp [h1]) l (by simp)
      · obtain ⟨v, hv_r⟩ := hr_inl; rw [hv_r]; intro heq; cases heq

end ERTreePreds

section ERTreeOps

variable {V : Type*} [DecidableEq V]

/-- Convenience wrapper for `switching_perm4_er` allocating the 4 fresh variables
`Sum.inr fresh .. Sum.inr (fresh + 3)` and advancing the watermark to `fresh + 4`. -/
private theorem switching_er_alloc {φ : CNF V} {ls : CNF (V ⊕ ℕ)} {fresh : ℕ}
    (hp : ERProof (φ.relabel Sum.inl) ls) (hfr : FreshFrom ls fresh)
    {q x y z d a b c : Literal (V ⊕ ℕ)} {p : V ⊕ ℕ}
    (hperm : List.Perm [q, x, y, z] [d, a, b, c])
    (hpx : p ≠ x.1) (hpy : p ≠ y.1) (hpz : p ≠ z.1) (hpq : p ≠ q.1)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (ha_lt : ∀ k ≥ fresh, a.1 ≠ Sum.inr k) (hb_lt : ∀ k ≥ fresh, b.1 ≠ Sum.inr k)
    (hc_lt : ∀ k ≥ fresh, c.1 ≠ Sum.inr k) (hd_lt : ∀ k ≥ fresh, d.1 ≠ Sum.inr k)
    (hx1 : HasXor3 ls x y (p, true)) (hx2 : HasXor3 ls (p, true) z q) :
    ∃ ext : CNF (V ⊕ ℕ), ERProof (φ.relabel Sum.inl) (ext ++ ls) ∧ ext.length ≤ 48 ∧
      FreshFrom (ext ++ ls) (fresh + 4) ∧
      HasXor3 (ext ++ ls) a b (Sum.inr (fresh + 3), true) ∧
      HasXor3 (ext ++ ls) (Sum.inr (fresh + 3), true) c d := by
  let h₁ : V ⊕ ℕ := Sum.inr fresh
  let h₂ : V ⊕ ℕ := Sum.inr (fresh + 1)
  let h₃ : V ⊕ ℕ := Sum.inr (fresh + 2)
  let p' : V ⊕ ℕ := Sum.inr (fresh + 3)
  have hmem_ge : ∀ v ∈ ({h₁, h₂, h₃, p'} : Finset (V ⊕ ℕ)), ∃ k ≥ fresh, v = Sum.inr k := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨fresh, le_rfl, rfl⟩
    · exact ⟨fresh + 1, by omega, rfl⟩
    · exact ⟨fresh + 2, by omega, rfl⟩
    · exact ⟨fresh + 3, by omega, rfl⟩
  have hfresh_φ : ∀ v ∈ ({h₁, h₂, h₃, p'} : Finset (V ⊕ ℕ)), v ∉ (φ.relabel Sum.inl).vars := by
    intro v hv hmem
    obtain ⟨k, -, rfl⟩ := hmem_ge v hv
    rw [CNF.vars_relabel] at hmem
    obtain ⟨w, -, hw⟩ := List.mem_map.1 hmem
    cases hw
  have hfresh_ls : ∀ v ∈ ({h₁, h₂, h₃, p'} : Finset (V ⊕ ℕ)),
      ∀ cl ∈ ls, ∀ l ∈ cl, l.1 ≠ v := fun v hv cl hcl l hl => by
    obtain ⟨k, hk, rfl⟩ := hmem_ge v hv
    exact hfr cl hcl l hl k hk
  have hfresh_lits : ∀ v ∈ ({h₁, h₂, h₃, p'} : Finset (V ⊕ ℕ)),
      v ≠ a.1 ∧ v ≠ b.1 ∧ v ≠ c.1 ∧ v ≠ d.1 := fun v hv => by
    obtain ⟨k, hk, rfl⟩ := hmem_ge v hv
    exact ⟨(ha_lt k hk).symm, (hb_lt k hk).symm, (hc_lt k hk).symm, (hd_lt k hk).symm⟩
  obtain ⟨ext, hp', hlen, ha3, hb3, hvars⟩ := switching_perm4_er hp hperm hpx hpy hpz hpq
    hab hac had hbc hbd (by simp [h₁, h₂]) (by simp [h₁, h₃]) (by simp [h₁, p'])
    (by simp [h₂, h₃]) (by simp [h₂, p']) (by simp [h₃, p'])
    hfresh_φ hfresh_ls hfresh_lits hx1 hx2
  refine ⟨ext, hp', hlen, fun cl hcl l hl k hk => ?_, ha3, hb3⟩
  rcases List.mem_append.1 hcl with h1 | h2
  · rcases hvars cl h1 l hl with hnew | ⟨e, he, s, hls⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, h₁, h₂, h₃, p'] at hnew
      rcases hnew with h | h | h | h <;> (rw [h]; intro heq; have := Sum.inr.inj heq; omega)
    · exact hfr e he (l.1, s) hls k (by omega)
  · exact hfr cl h2 l hl k (by omega)

/-- **Right rotation in ER (`≤ 48` lines, 4 fresh variables)**:
`node L (node A B r) p ↦ node (node L A r') B p`. -/
private theorem rotateRight_er {φ : CNF V} {ls : CNF (V ⊕ ℕ)} {fresh : ℕ}
    (hp : ERProof (φ.relabel Sum.inl) ls) (hfr : FreshFrom ls fresh)
    {L A B : ParityTree (V ⊕ ℕ)} {r p : V ⊕ ℕ}
    (hv : (ParityTree.node L (ParityTree.node A B r) p).Valid)
    (hlv : LeavesInl (ParityTree.node L (ParityTree.node A B r) p))
    (haux : AuxLt fresh (ParityTree.node L (ParityTree.node A B r) p))
    (ht : HasTree ls (ParityTree.node L (ParityTree.node A B r) p)) :
    let t' := ParityTree.node (ParityTree.node L A (Sum.inr (fresh + 3))) B p
    ∃ ext : CNF (V ⊕ ℕ), ERProof (φ.relabel Sum.inl) (ext ++ ls) ∧ ext.length ≤ 48 ∧
      FreshFrom (ext ++ ls) (fresh + 4) ∧ t'.Valid ∧ LeavesInl t' ∧
      (∀ q ∈ t'.auxVars, q ∈ (ParityTree.node L (ParityTree.node A B r) p).auxVars ∨
        ∃ k, fresh ≤ k ∧ k < fresh + 4 ∧ q = Sum.inr k) ∧
      HasTree (ext ++ ls) t' := by
  have hsep_top := hv.node_sep
  have hsep_R := hv.right.node_sep
  have hrp : r ≠ p := (hsep_top.2.2.2.2.2.2 r (by simp)).1
  have hrL : r ≠ L.rootLit.1 := (hsep_top.2.2.2.2.2.2 r (by simp)).2.1
  have hLA : L.rootLit.1 ≠ A.rootLit.1 := by
    rcases L.rootLit_mem_leaves_or_aux with h1 | h1 <;>
    rcases A.rootLit_mem_leaves_or_aux with h2 | h2
    · have hnd := hv.2.1
      simp only [ParityTree.leaves_node, List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 _ (List.mem_map.2 ⟨_, h1, rfl⟩) _
        (List.mem_append_left _ (List.mem_map.2 ⟨_, h2, rfl⟩))
    · exact (hv.2.2 _ (by simp [h2]) _ (List.mem_append_left _ h1)).symm
    · exact hv.2.2 _ (by simp [h1]) _
        (List.mem_append_right _ (List.mem_append_left _ h2))
    · have hnd := hv.1
      simp only [ParityTree.auxVars_node, List.nodup_cons, List.nodup_append] at hnd
      exact hnd.2.2.2 _ h1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ h2))
  have hLB : L.rootLit.1 ≠ B.rootLit.1 := by
    rcases L.rootLit_mem_leaves_or_aux with h1 | h1 <;>
    rcases B.rootLit_mem_leaves_or_aux with h2 | h2
    · have hnd := hv.2.1
      simp only [ParityTree.leaves_node, List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 _ (List.mem_map.2 ⟨_, h1, rfl⟩) _
        (List.mem_append_right _ (List.mem_map.2 ⟨_, h2, rfl⟩))
    · exact (hv.2.2 _ (by simp [h2]) _ (List.mem_append_left _ h1)).symm
    · exact hv.2.2 _ (by simp [h1]) _
        (List.mem_append_right _ (List.mem_append_right _ h2))
    · have hnd := hv.1
      simp only [ParityTree.auxVars_node, List.nodup_cons, List.nodup_append] at hnd
      exact hnd.2.2.2 _ h1 _ (List.mem_cons_of_mem _ (List.mem_append_right _ h2))
  have hAp : A.rootLit.1 ≠ p := by
    rcases A.rootLit_mem_leaves_or_aux with h1 | h1
    · exact (hv.2.2 p (by simp) _
        (List.mem_append_right _ (List.mem_append_left _ h1))).symm
    · exact (hsep_top.2.2.2.2.2.2 _ (by simp [h1])).1
  have hperm4 : List.Perm [(p, true), A.rootLit, B.rootLit, L.rootLit]
      [(p, true), L.rootLit, A.rootLit, B.rootLit] :=
    List.Perm.cons _ ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
  have hL_lt := rootLit_ne_inr (t := L) (fun l hl => hlv l (by simp [hl]))
    (fun q hq => haux q (by simp [hq]))
  have hA_lt := rootLit_ne_inr (t := A) (fun l hl => hlv l (by simp [hl]))
    (fun q hq => haux q (by simp [hq]))
  have hB_lt := rootLit_ne_inr (t := B) (fun l hl => hlv l (by simp [hl]))
    (fun q hq => haux q (by simp [hq]))
  have hp_lt : ∀ k ≥ fresh, p ≠ Sum.inr k := haux p (by simp)
  obtain ⟨ext, hp', hlen, hfr', hLA3, hBp3⟩ := switching_er_alloc hp hfr hperm4
    hsep_R.1 hsep_R.2.1 hrL hrp hLA hLB hsep_top.1.symm hsep_R.2.2.1 hAp
    hL_lt hA_lt hB_lt hp_lt ht.2.2.1 (ht.1.of_perm (List.Perm.swap (r, true) L.rootLit [(p, true)]))
  have hv' := valid_replace_child_aux (k := fresh + 3) (by omega) hv hlv haux
  have hsub : ∀ c ∈ ls, c ∈ ext ++ ls := fun _ h => List.mem_append_right _ h
  refine ⟨ext, hp', hlen, hfr', hv', fun l hl => hlv l
    (by simpa [List.append_assoc] using hl), fun q hq => ?_,
    ⟨hBp3, ⟨hLA3, ht.2.1.mono hsub, ht.2.2.2.1.mono hsub⟩, ht.2.2.2.2.mono hsub⟩⟩
  simp only [ParityTree.auxVars_node, List.mem_cons, List.mem_append] at hq
  rcases hq with rfl | ((rfl | (h | h)) | h)
  · exact Or.inl (by simp)
  · exact Or.inr ⟨fresh + 3, by omega, by omega, rfl⟩
  · exact Or.inl (by simp [h])
  · exact Or.inl (by simp [h])
  · exact Or.inl (by simp [h])

/-- **Left rotation in ER (`≤ 48` lines, 4 fresh variables)**:
`node (node L A r) B p ↦ node L (node A B r') p`. -/
private theorem rotateLeft_er {φ : CNF V} {ls : CNF (V ⊕ ℕ)} {fresh : ℕ}
    (hp : ERProof (φ.relabel Sum.inl) ls) (hfr : FreshFrom ls fresh)
    {L A B : ParityTree (V ⊕ ℕ)} {r p : V ⊕ ℕ}
    (hv : (ParityTree.node (ParityTree.node L A r) B p).Valid)
    (hlv : LeavesInl (ParityTree.node (ParityTree.node L A r) B p))
    (haux : AuxLt fresh (ParityTree.node (ParityTree.node L A r) B p))
    (ht : HasTree ls (ParityTree.node (ParityTree.node L A r) B p)) :
    let t' := ParityTree.node L (ParityTree.node A B (Sum.inr (fresh + 3))) p
    ∃ ext : CNF (V ⊕ ℕ), ERProof (φ.relabel Sum.inl) (ext ++ ls) ∧ ext.length ≤ 48 ∧
      FreshFrom (ext ++ ls) (fresh + 4) ∧ t'.Valid ∧ LeavesInl t' ∧
      (∀ q ∈ t'.auxVars, q ∈ (ParityTree.node (ParityTree.node L A r) B p).auxVars ∨
        ∃ k, fresh ≤ k ∧ k < fresh + 4 ∧ q = Sum.inr k) ∧
      HasTree (ext ++ ls) t' := by
  have hsep_top := hv.node_sep
  have hsep_L := hv.left.node_sep
  have hrp : r ≠ p := (hsep_top.2.2.2.2.2.1 r (by simp)).1
  have hrB : r ≠ B.rootLit.1 := (hsep_top.2.2.2.2.2.1 r (by simp)).2.1
  have hAB : A.rootLit.1 ≠ B.rootLit.1 := by
    rcases A.rootLit_mem_leaves_or_aux with h1 | h1 <;>
    rcases B.rootLit_mem_leaves_or_aux with h2 | h2
    · have hnd := hv.2.1
      simp only [ParityTree.leaves_node, List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 _ (List.mem_append_right _ (List.mem_map.2 ⟨_, h1, rfl⟩)) _
        (List.mem_map.2 ⟨_, h2, rfl⟩)
    · exact (hv.2.2 _ (by simp [h2]) _
        (List.mem_append_left _ (List.mem_append_right _ h1))).symm
    · exact hv.2.2 _ (by simp [h1]) _ (List.mem_append_right _ h2)
    · have hnd := hv.1
      simp only [ParityTree.auxVars_node, List.nodup_cons, List.nodup_append] at hnd
      exact hnd.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_append_right _ h1)) _ h2
  have hLB : L.rootLit.1 ≠ B.rootLit.1 := by
    rcases L.rootLit_mem_leaves_or_aux with h1 | h1 <;>
    rcases B.rootLit_mem_leaves_or_aux with h2 | h2
    · have hnd := hv.2.1
      simp only [ParityTree.leaves_node, List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 _ (List.mem_append_left _ (List.mem_map.2 ⟨_, h1, rfl⟩)) _
        (List.mem_map.2 ⟨_, h2, rfl⟩)
    · exact (hv.2.2 _ (by simp [h2]) _
        (List.mem_append_left _ (List.mem_append_left _ h1))).symm
    · exact hv.2.2 _ (by simp [h1]) _ (List.mem_append_right _ h2)
    · have hnd := hv.1
      simp only [ParityTree.auxVars_node, List.nodup_cons, List.nodup_append] at hnd
      exact hnd.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_append_left _ h1)) _ h2
  have hAp : A.rootLit.1 ≠ p := by
    rcases A.rootLit_mem_leaves_or_aux with h1 | h1
    · exact (hv.2.2 p (by simp) _
        (List.mem_append_left _ (List.mem_append_right _ h1))).symm
    · exact (hsep_top.2.2.2.2.2.1 _ (by simp [h1])).1
  have hperm4 : List.Perm [(p, true), L.rootLit, A.rootLit, B.rootLit]
      [(p, true), A.rootLit, B.rootLit, L.rootLit] :=
    List.Perm.cons _ ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
  have hL_lt := rootLit_ne_inr (t := L) (fun l hl => hlv l (by simp [hl]))
    (fun q hq => haux q (by simp [hq]))
  have hA_lt := rootLit_ne_inr (t := A) (fun l hl => hlv l (by simp [hl]))
    (fun q hq => haux q (by simp [hq]))
  have hB_lt := rootLit_ne_inr (t := B) (fun l hl => hlv l (by simp [hl]))
    (fun q hq => haux q (by simp [hq]))
  have hp_lt : ∀ k ≥ fresh, p ≠ Sum.inr k := haux p (by simp)
  obtain ⟨ext, hp', hlen, hfr', hAB3, hLp3⟩ := switching_er_alloc hp hfr hperm4
    hsep_L.1 hsep_L.2.1 hrB hrp hAB hsep_L.2.2.1.symm hAp hLB.symm hsep_top.2.1.symm
    hA_lt hB_lt hL_lt hp_lt ht.2.1.1 ht.1
  have hv' := valid_replace_left_aux (k := fresh + 3) (by omega) hv hlv haux
  have hsub : ∀ c ∈ ls, c ∈ ext ++ ls := fun _ h => List.mem_append_right _ h
  refine ⟨ext, hp', hlen, hfr', hv', fun l hl => hlv l
    (by simpa [List.append_assoc] using hl), fun q hq => ?_,
    ⟨hLp3.of_perm (List.Perm.swap _ _ _), ht.2.1.2.1.mono hsub,
     ⟨hAB3, ht.2.1.2.2.mono hsub, ht.2.2.mono hsub⟩⟩⟩
  simp only [ParityTree.auxVars_node, List.mem_cons, List.mem_append] at hq
  rcases hq with rfl | (h | (rfl | (h | h)))
  · exact Or.inl (by simp)
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨fresh + 3, by omega, by omega, rfl⟩
  · exact Or.inl (by simp [h])
  · exact Or.inl (by simp [h])

/-- **Flatten any valid `ParityTree` to a left comb in `≤ 48 * t.nonLeftSpine` ER lines**,
preserving `rootLit` and `leaves`. -/
theorem flattenToLeftComb_er {φ : CNF V} {ls : CNF (V ⊕ ℕ)} {fresh : ℕ}
    (hp : ERProof (φ.relabel Sum.inl) ls) (hfr : FreshFrom ls fresh)
    (t : ParityTree (V ⊕ ℕ)) (hv : t.Valid) (hlv : LeavesInl t)
    (haux : AuxLt fresh t) (ht : HasTree ls t) :
    ∃ (t' : ParityTree (V ⊕ ℕ)) (ext : CNF (V ⊕ ℕ)) (fresh' : ℕ),
      fresh ≤ fresh' ∧ ERProof (φ.relabel Sum.inl) (ext ++ ls) ∧
      ext.length ≤ 48 * t.nonLeftSpine ∧ FreshFrom (ext ++ ls) fresh' ∧
      t'.IsLeftComb ∧ t'.Valid ∧ t'.rootLit = t.rootLit ∧ t'.leaves = t.leaves ∧
      LeavesInl t' ∧
      (∀ q ∈ t'.auxVars, q ∈ t.auxVars ∨ ∃ k, fresh ≤ k ∧ k < fresh' ∧ q = Sum.inr k) ∧
      HasTree (ext ++ ls) t' := by
  suffices ∀ (k : ℕ) (t : ParityTree (V ⊕ ℕ)) (ls : CNF (V ⊕ ℕ)) (fresh : ℕ),
      t.nonLeftSpine ≤ k → ERProof (φ.relabel Sum.inl) ls → FreshFrom ls fresh →
      t.Valid → LeavesInl t → AuxLt fresh t → HasTree ls t →
      ∃ (t' : ParityTree (V ⊕ ℕ)) (ext : CNF (V ⊕ ℕ)) (fresh' : ℕ),
        fresh ≤ fresh' ∧ ERProof (φ.relabel Sum.inl) (ext ++ ls) ∧
        ext.length ≤ 48 * k ∧ FreshFrom (ext ++ ls) fresh' ∧
        t'.IsLeftComb ∧ t'.Valid ∧ t'.rootLit = t.rootLit ∧ t'.leaves = t.leaves ∧
        LeavesInl t' ∧
        (∀ q ∈ t'.auxVars, q ∈ t.auxVars ∨ ∃ k, fresh ≤ k ∧ k < fresh' ∧ q = Sum.inr k) ∧
        HasTree (ext ++ ls) t' from
    this t.nonLeftSpine t ls fresh le_rfl hp hfr hv hlv haux ht
  intro k
  induction k with
  | zero =>
    intro t ls fresh hk hp hfr hv hlv _ ht
    have hlc : ∀ u : ParityTree (V ⊕ ℕ), u.nonLeftSpine ≤ 0 → u.IsLeftComb := by
      intro u hu
      induction u with
      | leaf _ => trivial
      | node L R _ ihL _ =>
        cases R with
        | leaf _ => exact ihL (by simp at hu; omega)
        | node _ _ _ => simp at hu
    exact ⟨t, [], fresh, le_rfl, hp, le_rfl, hfr, hlc t hk, hv, rfl, rfl, hlv,
      fun _ h => Or.inl h, ht⟩
  | succ k ih =>
    intro t
    induction t with
    | leaf l =>
      intro ls fresh _ hp hfr hv hlv _ ht
      exact ⟨.leaf l, [], fresh, le_rfl, hp, Nat.zero_le _, hfr, trivial, hv, rfl, rfl, hlv,
        fun _ h => Or.inl h, ht⟩
    | node L R p ihL _ =>
      cases R with
      | leaf r =>
        intro ls fresh hk hp hfr hv hlv haux ht
        obtain ⟨L', ext, fresh', hfle, hp', hlen, hfr', hLlc, hLv, hLroot, hLlv, _, hLprov,
            hLht⟩ := ihL ls fresh (by simpa using hk)
          hp hfr hv.left (fun l hl => hlv l (by simp [hl]))
          (fun q hq => haux q (by simp [hq])) ht.2.1
        have hv' := valid_node_leaf_of_prov hv hlv haux hLv hLlv hLprov
        have hsub : ∀ c ∈ ls, c ∈ ext ++ ls := fun _ h => List.mem_append_right _ h
        refine ⟨.node L' (.leaf r) p, ext, fresh', hfle, hp', hlen, hfr', hLlc, hv', rfl,
          by simp [hLlv], fun l hl => hlv l (by simpa [hLlv]
            using hl), fun q hq => ?_,
          ⟨by rw [hLroot]; exact ht.1.mono hsub, hLht, trivial⟩⟩
        simp only [ParityTree.auxVars_node, ParityTree.auxVars_leaf, List.append_nil,
          List.mem_cons] at hq
        rcases hq with rfl | hqL'
        · exact Or.inl (by simp)
        · exact (hLprov q hqL').imp (fun h => by simp [h]) id
      | node A B r =>
        intro ls fresh hk hp hfr hv hlv haux ht
        obtain ⟨ext1, hp1, hlen1, hfr1, hv1, hlv1, hprov1, ht1⟩ :=
          rotateRight_er hp hfr hv hlv haux ht
        have haux1 := auxLt_of_prov haux (by omega : fresh ≤ fresh + 4) hprov1
        have hpot : (ParityTree.node (ParityTree.node L A (Sum.inr (fresh + 3))) B p).nonLeftSpine ≤
            k := by
          simp only [ParityTree.nonLeftSpine_node, ParityTree.auxVars_node, List.length_cons,
            List.length_append] at hk ⊢
          omega
        obtain ⟨t', ext2, fresh', hfle, hp2, hlen2, hfr2, hlc', hv', hroot', hlv', hInl', hprov2,
            ht'⟩ := ih _ (ext1 ++ ls) (fresh + 4) hpot hp1 hfr1 hv1 hlv1 haux1 ht1
        refine ⟨t', ext2 ++ ext1, fresh', by omega, by simpa only [List.append_assoc] using hp2,
          by rw [List.length_append]; omega, by simpa only [List.append_assoc] using hfr2,
          hlc', hv', hroot', by simpa only [ParityTree.leaves_node, List.append_assoc] using hlv',
          hInl', fun q hq => ?_, by simpa only [List.append_assoc] using ht'⟩
        rcases hprov2 q hq with h1 | ⟨j, hj1, hj2, hj⟩
        · exact (hprov1 q h1).imp id fun ⟨m, hm1, hm2, hm⟩ => ⟨m, hm1, by omega, hm⟩
        · exact Or.inr ⟨j, by omega, hj2, hj⟩

/-- **Unflatten any valid left comb `t` into an arbitrary target shape `target` of the same size
in `≤ 48 * target.nonLeftSpine` ER lines**, preserving `rootLit` and `leaves`. -/
theorem unflattenFromLeftComb_er {φ : CNF V} {ls : CNF (V ⊕ ℕ)} {fresh : ℕ}
    (hp : ERProof (φ.relabel Sum.inl) ls) (hfr : FreshFrom ls fresh)
    (target : ParityTree Unit) (t : ParityTree (V ⊕ ℕ))
    (hlc : t.IsLeftComb) (hsz : t.size = target.size)
    (hv : t.Valid) (hlv : LeavesInl t) (haux : AuxLt fresh t) (ht : HasTree ls t) :
    ∃ (t' : ParityTree (V ⊕ ℕ)) (ext : CNF (V ⊕ ℕ)) (fresh' : ℕ),
      fresh ≤ fresh' ∧ ERProof (φ.relabel Sum.inl) (ext ++ ls) ∧
      ext.length ≤ 48 * target.nonLeftSpine ∧ FreshFrom (ext ++ ls) fresh' ∧
      target.SameShape t' ∧ t'.Valid ∧ t'.rootLit = t.rootLit ∧ t'.leaves = t.leaves ∧
      LeavesInl t' ∧
      (∀ q ∈ t'.auxVars, q ∈ t.auxVars ∨ ∃ k, fresh ≤ k ∧ k < fresh' ∧ q = Sum.inr k) ∧
      HasTree (ext ++ ls) t' := by
  suffices ∀ (k : ℕ) (target : ParityTree Unit) (t : ParityTree (V ⊕ ℕ)) (ls : CNF (V ⊕ ℕ))
      (fresh : ℕ), target.nonLeftSpine ≤ k → t.IsLeftComb → t.size = target.size →
      ERProof (φ.relabel Sum.inl) ls → FreshFrom ls fresh →
      t.Valid → LeavesInl t → AuxLt fresh t → HasTree ls t →
      ∃ (t' : ParityTree (V ⊕ ℕ)) (ext : CNF (V ⊕ ℕ)) (fresh' : ℕ),
        fresh ≤ fresh' ∧ ERProof (φ.relabel Sum.inl) (ext ++ ls) ∧
        ext.length ≤ 48 * k ∧ FreshFrom (ext ++ ls) fresh' ∧
        target.SameShape t' ∧ t'.Valid ∧ t'.rootLit = t.rootLit ∧ t'.leaves = t.leaves ∧
        LeavesInl t' ∧
        (∀ q ∈ t'.auxVars, q ∈ t.auxVars ∨ ∃ k, fresh ≤ k ∧ k < fresh' ∧ q = Sum.inr k) ∧
        HasTree (ext ++ ls) t' from
    this target.nonLeftSpine target t ls fresh le_rfl hlc hsz hp hfr hv hlv haux ht
  intro k
  induction k with
  | zero =>
    intro target t ls fresh hk hlc hsz hp hfr hv hlv _ ht
    have hsh : ∀ (tgt : ParityTree Unit) (u : ParityTree (V ⊕ ℕ)),
        tgt.nonLeftSpine ≤ 0 → u.IsLeftComb → u.size = tgt.size → tgt.SameShape u := by
      intro tgt
      induction tgt with
      | leaf _ =>
        intro u _ _ hsz'
        cases u with
        | leaf _ => trivial
        | node L R _ =>
          have := L.size_pos; have := R.size_pos; simp at hsz'; omega
      | node tL tR _ ihL _ =>
        intro u hk' hlc' hsz'
        cases tR with
        | node _ _ _ => simp at hk'
        | leaf _ =>
          cases u with
          | leaf _ => have := tL.size_pos; simp at hsz'; omega
          | node L R _ =>
            cases R with
            | node _ _ _ => exact hlc'.elim
            | leaf _ =>
              exact ⟨ihL L (by simp at hk'; omega)
                hlc' (by simp at hsz'; omega), trivial⟩
    exact ⟨t, [], fresh, le_rfl, hp, le_rfl, hfr, hsh target t hk hlc hsz, hv, rfl, rfl, hlv,
      fun _ h => Or.inl h, ht⟩
  | succ k ih =>
    intro target
    induction target with
    | leaf _ =>
      intro t ls fresh _ _ hsz hp hfr hv hlv _ ht
      cases t with
      | leaf l =>
        exact ⟨.leaf l, [], fresh, le_rfl, hp, Nat.zero_le _, hfr, trivial, hv, rfl, rfl, hlv,
          fun _ h => Or.inl h, ht⟩
      | node L R _ =>
        have := L.size_pos; have := R.size_pos; simp at hsz; omega
    | node tL tR _ ihL _ =>
      cases tR with
      | leaf _ =>
        intro t ls fresh hk hlc hsz hp hfr hv hlv haux ht
        cases t with
        | leaf _ => have := tL.size_pos; simp at hsz; omega
        | node L R p =>
          cases R with
          | node _ _ _ => exact hlc.elim
          | leaf r =>
            obtain ⟨L', ext, fresh', hfle, hp', hlen, hfr', hLsh, hLv, hLroot, hLlv, _, hLprov,
                hLht⟩ := ihL L ls fresh
              (by simpa using hk) hlc
              (by simp at hsz; omega) hp hfr hv.left
              (fun l hl => hlv l (by simp [hl]))
              (fun q hq => haux q (by simp [hq])) ht.2.1
            have hv' := valid_node_leaf_of_prov hv hlv haux hLv hLlv hLprov
            have hsub : ∀ c ∈ ls, c ∈ ext ++ ls := fun _ h => List.mem_append_right _ h
            refine ⟨.node L' (.leaf r) p, ext, fresh', hfle, hp', hlen, hfr', ⟨hLsh, trivial⟩,
              hv', rfl, by simp [hLlv],
              fun l hl => hlv l (by simpa [hLlv] using hl), fun q hq => ?_,
              ⟨by rw [hLroot]; exact ht.1.mono hsub, hLht, trivial⟩⟩
            simp only [ParityTree.auxVars_node, ParityTree.auxVars_leaf, List.append_nil,
          List.mem_cons] at hq
            rcases hq with rfl | hqL'
            · exact Or.inl (by simp)
            · exact (hLprov q hqL').imp (fun h => by simp [h]) id
      | node tA tB _ =>
        intro t ls fresh hk hlc hsz hp hfr hv hlv haux ht
        let target' : ParityTree Unit := .node (.node tL tA ()) tB ()
        have hpot' : target'.nonLeftSpine ≤ k := by
          simp only [target', ParityTree.nonLeftSpine_node, ParityTree.auxVars_node,
            List.length_cons,
            List.length_append] at hk ⊢
          omega
        have hsz' : t.size = target'.size := by
          simpa [target', Nat.add_assoc] using hsz
        obtain ⟨tMid, ext1, fresh1, hfle1, hp1, hlen1, hfr1, hshMid, hvMid, hrootMid, hlvMid,
            hInlMid, hprov1, htMid⟩ := ih target' t ls fresh hpot' hlc hsz' hp hfr hv hlv haux ht
        cases tMid with
        | leaf _ => exact hshMid.elim
        | node tLA B p =>
          cases tLA with
          | leaf _ => exact hshMid.1.elim
          | node L A r =>
            have hauxMid := auxLt_of_prov haux hfle1 hprov1
            obtain ⟨ext2, hp2, hlen2, hfr2, hv2, hlv2, hprov2, ht2⟩ :=
              rotateLeft_er hp1 hfr1 hvMid hInlMid hauxMid htMid
            refine ⟨.node L (.node A B (Sum.inr (fresh1 + 3))) p, ext2 ++ ext1, fresh1 + 4,
              by omega, by simpa only [List.append_assoc] using hp2,
              by rw [List.length_append]; omega, by simpa only [List.append_assoc] using hfr2,
              ⟨hshMid.1.1, ⟨hshMid.1.2, hshMid.2⟩⟩, hv2, hrootMid,
              by simpa only [ParityTree.leaves_node, List.append_assoc] using hlvMid, hlv2,
              fun q hq => ?_, by simpa only [List.append_assoc] using ht2⟩
            rcases hprov2 q hq with h1 | ⟨j, hj1, hj2, hj⟩
            · exact (hprov1 q h1).imp id fun ⟨m, hm1, hm2, hm⟩ => ⟨m, hm1, by omega, hm⟩
            · exact Or.inr ⟨j, by omega, hj2, hj⟩

/-- **Top-down swap of a leaf at `path` with the top literal `q₁` in `≤ 96 * path.length` ER
lines**, preserving tree shape and replacing the leaf at `path` by `q₁`. -/
theorem swapAtPath_er {φ : CNF V} {ls : CNF (V ⊕ ℕ)} {fresh : ℕ}
    (hp : ERProof (φ.relabel Sum.inl) ls) (hfr : FreshFrom ls fresh)
    (t : ParityTree (V ⊕ ℕ)) {path : List Bool} (hpath : t.ValidPath path)
    (hv : t.Valid) (hlv : LeavesInl t) (haux : AuxLt fresh t)
    {q₁ q₂ : Literal (V ⊕ ℕ)}
    (hq₁_inl : ∃ v, q₁.1 = Sum.inl v) (hq₂_lt : ∀ k ≥ fresh, q₂.1 ≠ Sum.inr k)
    (hq₁₂ : q₁.1 ≠ q₂.1)
    (hlv_q : ∀ l ∈ t.leaves, l.1 ≠ q₁.1 ∧ l.1 ≠ q₂.1)
    (haux_q : ∀ p ∈ t.auxVars, p ≠ q₁.1 ∧ p ≠ q₂.1)
    (ht : HasTreeCNF ls t q₁ q₂) :
    ∃ (t' : ParityTree (V ⊕ ℕ)) (ext : CNF (V ⊕ ℕ)) (fresh' : ℕ),
      fresh ≤ fresh' ∧ ERProof (φ.relabel Sum.inl) (ext ++ ls) ∧
      ext.length ≤ 96 * path.length ∧ FreshFrom (ext ++ ls) fresh' ∧
      t.SameShape t' ∧ t'.leaves = (t.setLeaf path q₁).leaves ∧ t'.Valid ∧ LeavesInl t' ∧
      (∀ q ∈ t'.auxVars, q ∈ t.auxVars ∨ ∃ k, fresh ≤ k ∧ k < fresh' ∧ q = Sum.inr k) ∧
      HasTreeCNF (ext ++ ls) t' (t.getLeaf path q₁) q₂ := by
  induction t generalizing path ls fresh q₂ with
  | leaf l =>
    cases path with
    | cons _ _ => exact hpath.elim
    | nil =>
      refine ⟨.leaf q₁, [], fresh, le_rfl, hp, le_rfl, hfr, trivial, rfl,
        ⟨List.nodup_nil, by simp, fun _ h => by simp at h⟩,
        fun m hm => by
          simp only [ParityTree.leaves_leaf, List.mem_singleton] at hm; rw [hm]; exact hq₁_inl,
        fun _ h => Or.inl h, ⟨ht.1.of_perm (List.Perm.swap q₁ l [q₂]), trivial⟩⟩
  | node L R p ihL ihR =>
    cases path with
    | nil => exact hpath.elim
    | cons b rest =>
      have hsep := hv.node_sep
      have hL_lt := rootLit_ne_inr (t := L) (fun l hl => hlv l (by simp [hl]))
        (fun q hq => haux q (by simp [hq]))
      have hR_lt := rootLit_ne_inr (t := R) (fun l hl => hlv l (by simp [hl]))
        (fun q hq => haux q (by simp [hq]))
      have hq₁_lt : ∀ k ≥ fresh, q₁.1 ≠ Sum.inr k := fun k _ => by
        obtain ⟨v, hv₁⟩ := hq₁_inl; rw [hv₁]; intro h; cases h
      have hLq₁ : L.rootLit.1 ≠ q₁.1 := by
        rcases L.rootLit_mem_leaves_or_aux with h | h
        · exact (hlv_q _ (List.mem_append_left _ h)).1
        · exact (haux_q _ (by simp [h])).1
      have hLq₂ : L.rootLit.1 ≠ q₂.1 := by
        rcases L.rootLit_mem_leaves_or_aux with h | h
        · exact (hlv_q _ (List.mem_append_left _ h)).2
        · exact (haux_q _ (by simp [h])).2
      have hRq₁ : R.rootLit.1 ≠ q₁.1 := by
        rcases R.rootLit_mem_leaves_or_aux with h | h
        · exact (hlv_q _ (List.mem_append_right _ h)).1
        · exact (haux_q _ (by simp [h])).1
      have hRq₂ : R.rootLit.1 ≠ q₂.1 := by
        rcases R.rootLit_mem_leaves_or_aux with h | h
        · exact (hlv_q _ (List.mem_append_right _ h)).2
        · exact (haux_q _ (by simp [h])).2
      have hpq₁ : p ≠ q₁.1 := (haux_q p (by simp)).1
      have hpq₂ : p ≠ q₂.1 := (haux_q p (by simp)).2
      cases b
      · -- Recurse into left subtree `L`.
        let p' : V ⊕ ℕ := Sum.inr (fresh + 3)
        have hperm1 : List.Perm [q₂, L.rootLit, R.rootLit, q₁] [q₂, L.rootLit, q₁, R.rootLit] :=
          List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
        obtain ⟨ext1, hp1, hlen1, hfr1, hLq1, hRp'⟩ := switching_er_alloc hp hfr hperm1
          hsep.1 hsep.2.1 hpq₁ hpq₂ hLq₁ hsep.2.2.1 hLq₂ hRq₁.symm hq₁₂
          hL_lt hq₁_lt hR_lt hq₂_lt ht.2.1 ht.1
        have hsub1 : ∀ c ∈ ls, c ∈ ext1 ++ ls := fun _ h => List.mem_append_right _ h
        obtain ⟨L', ext2, fresh2, hfle2, hp2, hlen2, hfr2, hshL, hlvL', hvL', hInlL', hprovL,
            htL'⟩ := ihL hp1 hfr1 hpath hv.left
          (fun l hl => hlv l (by simp [hl]))
          (fun q hq k hk => haux q (by simp [hq]) k (by omega))
          (fun k hk heq => by have := Sum.inr.inj heq; omega)
          (by obtain ⟨v, hv₁⟩ := hq₁_inl; rw [hv₁]; intro h; cases h)
          (fun l hl => ⟨(hlv_q l (List.mem_append_left _ hl)).1, by
            obtain ⟨v, hvl⟩ := hlv l (by simp [hl])
            rw [hvl]; intro h; cases h⟩)
          (fun a ha => ⟨(haux_q a (by simp [ha])).1,
            haux a (by simp [ha]) (fresh + 3) (by omega)⟩)
          ⟨hLq1, ht.2.2.1.mono hsub1⟩
        have hsub2 : ∀ c ∈ ext1 ++ ls, c ∈ ext2 ++ (ext1 ++ ls) :=
          fun _ h => List.mem_append_right _ h
        set oldL := L.getLeaf rest q₁
        have holdL_mem : oldL ∈ L.leaves := L.getLeaf_mem_leaves hpath q₁
        have holdL_inl : ∃ v, oldL.1 = Sum.inl v := hlv oldL (List.mem_append_left _ holdL_mem)
        have hauxL' : AuxLt fresh2 L' := auxLt_of_prov
          (fun q hq k hk => haux q (by simp [hq]) k (by omega)) hfle2 hprovL
        have hL'_lt := rootLit_ne_inr (t := L') hInlL' hauxL'
        have hR_lt2 : ∀ k ≥ fresh2, R.rootLit.1 ≠ Sum.inr k := fun k hk => hR_lt k (by omega)
        have holdL_lt : ∀ k ≥ fresh2, oldL.1 ≠ Sum.inr k := fun k _ => by
          obtain ⟨v, hv₀⟩ := holdL_inl; rw [hv₀]; intro h; cases h
        have hp'L' : p' ≠ L'.rootLit.1 := by
          rcases L'.rootLit_mem_leaves_or_aux with h | h
          · obtain ⟨v, hvl⟩ := hInlL' _ h; dsimp only [p']; rw [hvl]; intro heq; cases heq
          · rcases hprovL _ h with h1 | ⟨k, hk1, _, hk⟩
            · exact (haux _ (by simp [h1]) (fresh + 3) (by omega)).symm
            · rw [hk]; intro heq; have := Sum.inr.inj heq; omega
        have hp'old : p' ≠ oldL.1 := by
          obtain ⟨v, hv₀⟩ := holdL_inl; dsimp only [p']; rw [hv₀]; intro h; cases h
        have hp'R : p' ≠ R.rootLit.1 := (hR_lt (fresh + 3) (by omega)).symm
        have hp'q₂ : p' ≠ q₂.1 := (hq₂_lt (fresh + 3) (by omega)).symm
        have hL'R : L'.rootLit.1 ≠ R.rootLit.1 := by
          rcases L'.rootLit_mem_leaves_or_aux with h1 | h1 <;>
          rcases R.rootLit_mem_leaves_or_aux with h2 | h2
          · rw [hlvL'] at h1
            rcases L.mem_setLeaf_leaves rest q₁ _ h1 with rfl | h1'
            · exact (hlv_q _ (List.mem_append_right _ h2)).1.symm
            · have hnd := hv.2.1
              simp only [ParityTree.leaves_node, List.map_append, List.nodup_append] at hnd
              exact hnd.2.2 _ (List.mem_map.2 ⟨_, h1', rfl⟩) _ (List.mem_map.2 ⟨_, h2, rfl⟩)
          · rw [hlvL'] at h1
            rcases L.mem_setLeaf_leaves rest q₁ _ h1 with rfl | h1'
            · exact (haux_q _ (by simp [h2])).1.symm
            · exact (hv.2.2 _ (by simp [h2]) _
                (List.mem_append_left _ h1')).symm
          · rcases hprovL _ h1 with h1' | ⟨k, _, _, hk⟩
            · exact hv.2.2 _ (by simp [h1']) _ (List.mem_append_right _ h2)
            · obtain ⟨v, hvR⟩ := hlv _ (List.mem_append_right _ h2)
              rw [hk, hvR]; intro h; cases h
          · rcases hprovL _ h1 with h1' | ⟨k, hk1, _, hk⟩
            · have hnd := hv.1
              simp only [ParityTree.auxVars_node, List.nodup_cons, List.nodup_append] at hnd
              exact hnd.2.2.2 _ h1' _ h2
            · rw [hk]; exact (haux _ (by simp [h2]) k (by omega)).symm
        have hL'old : L'.rootLit.1 ≠ oldL.1 := by
          cases L' with
          | leaf l' =>
            cases L with
            | node _ _ _ => exact hshL.elim
            | leaf l₀ =>
              cases rest with
              | cons _ _ => exact hpath.elim
              | nil =>
                have hl'_eq : l' = q₁ := by
                  simpa using hlvL'
                have hold_eq : oldL = l₀ := rfl
                rw [ParityTree.rootLit_leaf, hl'_eq, hold_eq]
                exact (hlv_q l₀ (by simp)).1.symm
          | node _ _ pL' =>
            rcases hprovL pL' (by simp) with h1 | ⟨k, _, _, hk⟩
            · exact hv.2.2 pL' (by simp [h1]) oldL
                (List.mem_append_left _ holdL_mem)
            · obtain ⟨v, hv₀⟩ := holdL_inl
              rw [ParityTree.rootLit_node, hk, hv₀]; intro h; cases h
        have hL'q₂ : L'.rootLit.1 ≠ q₂.1 := by
          rcases L'.rootLit_mem_leaves_or_aux with h1 | h1
          · rw [hlvL'] at h1
            rcases L.mem_setLeaf_leaves rest q₁ _ h1 with rfl | h1'
            · exact hq₁₂
            · exact (hlv_q _ (List.mem_append_left _ h1')).2
          · rcases hprovL _ h1 with h1' | ⟨k, hk1, _, hk⟩
            · exact (haux_q _ (by simp [h1'])).2
            · rw [hk]; exact (hq₂_lt k (by omega)).symm
        have hRold : R.rootLit.1 ≠ oldL.1 := by
          rcases R.rootLit_mem_leaves_or_aux with h1 | h1
          · have hnd := hv.2.1
            simp only [ParityTree.leaves_node, List.map_append, List.nodup_append] at hnd
            exact (hnd.2.2 _ (List.mem_map.2 ⟨_, holdL_mem, rfl⟩) _
              (List.mem_map.2 ⟨_, h1, rfl⟩)).symm
          · exact hv.2.2 _ (by simp [h1]) oldL
              (List.mem_append_left _ holdL_mem)
        have hperm2 : List.Perm [q₂, L'.rootLit, oldL, R.rootLit]
            [q₂, L'.rootLit, R.rootLit, oldL] :=
          List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
        obtain ⟨ext3, hp3, hlen3, hfr3, hL'R3, holdq₂3⟩ := switching_er_alloc hp2 hfr2 hperm2
          hp'L' hp'old hp'R hp'q₂ hL'R hL'old hL'q₂ hRold hRq₂
          hL'_lt hR_lt2 holdL_lt (fun k hk => hq₂_lt k (by omega))
          htL'.1 (hRp'.mono hsub2)
        let p'' : V ⊕ ℕ := Sum.inr (fresh2 + 3)
        let t' : ParityTree (V ⊕ ℕ) := .node L' R p''
        have hlv_t' : t'.leaves = ((ParityTree.node L R p).setLeaf (false :: rest) q₁).leaves := by
          simp [t', hlvL']
        have haux_nd : t'.auxVars.Nodup := by
          simp only [t', ParityTree.auxVars_node, List.nodup_cons, List.mem_append, not_or,
            List.nodup_append]
          refine ⟨⟨fun hm => hauxL' p'' hm (fresh2 + 3) (by omega) rfl,
              fun hm => haux p'' (by simp [hm]) (fresh2 + 3) (by omega) rfl⟩,
            hvL'.1, hv.right.1, fun x hx y hy => ?_⟩
          rcases hprovL x hx with h1 | ⟨k, hk1, _, rfl⟩
          · have hnd := hv.1
            simp only [ParityTree.auxVars_node, List.nodup_cons, List.nodup_append] at hnd
            exact hnd.2.2.2 x h1 y hy
          · exact (haux y (by simp [hy]) k (by omega)).symm
        have hlv_nd : (t'.leaves.map Prod.fst).Nodup := by
          rw [hlv_t']
          exact setLeaf_leaves_nodup hpath hv.2.1 fun l hl => (hlv_q l hl).1
        have hInl_t' : LeavesInl t' := fun l hl => by
          rw [hlv_t'] at hl
          rcases (ParityTree.node L R p).mem_setLeaf_leaves (false :: rest) q₁ l hl with rfl | hl'
          · exact hq₁_inl
          · exact hlv l hl'
        have hdisj_t' : ∀ a ∈ t'.auxVars, ∀ l ∈ t'.leaves, a ≠ l.1 := fun a ha l hl => by
          simp only [t', ParityTree.auxVars_node, List.mem_cons, List.mem_append] at ha
          rcases ha with rfl | (haL' | haR)
          · obtain ⟨v, hvl⟩ := hInl_t' l hl; dsimp only [p'']; rw [hvl]; intro h; cases h
          · simp only [t', ParityTree.leaves_node, List.mem_append] at hl
            rcases hl with hlL' | hlR
            · exact hvL'.2.2 a haL' l hlL'
            · rcases hprovL a haL' with h1 | ⟨k, _, _, rfl⟩
              · exact hv.2.2 a (by simp [h1]) l (List.mem_append_right _ hlR)
              · obtain ⟨v, hvl⟩ := hlv l (List.mem_append_right _ hlR)
                rw [hvl]; intro h; cases h
          · simp only [t', ParityTree.leaves_node, List.mem_append] at hl
            rcases hl with hlL' | hlR
            · rw [hlvL'] at hlL'
              rcases L.mem_setLeaf_leaves rest q₁ l hlL' with rfl | hlL
              · exact (haux_q a (by simp [haR])).1
              · exact hv.2.2 a (by simp [haR]) l (List.mem_append_left _ hlL)
            · exact hv.right.2.2 a haR l hlR
        have hsub3 : ∀ c ∈ ext2 ++ (ext1 ++ ls), c ∈ ext3 ++ (ext2 ++ (ext1 ++ ls)) :=
          fun _ h => List.mem_append_right _ h
        refine ⟨t', ext3 ++ ext2 ++ ext1, fresh2 + 4, by omega,
          by simpa only [List.append_assoc] using hp3,
          by simp only [List.length_append, List.length_cons]; omega,
          by simpa only [List.append_assoc] using hfr3, ⟨hshL, ParityTree.SameShape.refl R⟩,
          hlv_t', ⟨haux_nd, hlv_nd, hdisj_t'⟩, hInl_t', fun q hq => ?_,
          ⟨by simpa only [List.append_assoc, t', p'', ParityTree.rootLit_node,
                ParityTree.getLeaf_node_false, oldL] using holdq₂3,
           ⟨by simpa only [List.append_assoc] using hL'R3,
            by simpa only [List.append_assoc] using htL'.2.mono hsub3,
            by simpa only [List.append_assoc] using
              ht.2.2.2.mono fun _ h => hsub3 _ (hsub2 _ (hsub1 _ h))⟩⟩⟩
        simp only [t', ParityTree.auxVars_node, List.mem_cons, List.mem_append] at hq
        rcases hq with rfl | (h | h)
        · exact Or.inr ⟨fresh2 + 3, by omega, by omega, rfl⟩
        · rcases hprovL q h with h1 | ⟨k, hk1, hk2, hk⟩
          · exact Or.inl (by simp [h1])
          · exact Or.inr ⟨k, by omega, by omega, hk⟩
        · exact Or.inl (by simp [h])
      · -- Recurse into right subtree `R` (symmetric).
        let p' : V ⊕ ℕ := Sum.inr (fresh + 3)
        have hperm1 : List.Perm [q₂, L.rootLit, R.rootLit, q₁] [q₂, R.rootLit, q₁, L.rootLit] :=
          List.Perm.cons _ ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
        obtain ⟨ext1, hp1, hlen1, hfr1, hRq1, hLp'⟩ := switching_er_alloc hp hfr hperm1
          hsep.1 hsep.2.1 hpq₁ hpq₂ hRq₁ hsep.2.2.1.symm hRq₂ hLq₁.symm hq₁₂
          hR_lt hq₁_lt hL_lt hq₂_lt ht.2.1 ht.1
        have hsub1 : ∀ c ∈ ls, c ∈ ext1 ++ ls := fun _ h => List.mem_append_right _ h
        obtain ⟨R', ext2, fresh2, hfle2, hp2, hlen2, hfr2, hshR, hlvR', hvR', hInlR', hprovR,
            htR'⟩ := ihR hp1 hfr1 hpath hv.right
          (fun l hl => hlv l (by simp [hl]))
          (fun q hq k hk => haux q (by simp [hq]) k (by omega))
          (fun k hk heq => by have := Sum.inr.inj heq; omega)
          (by obtain ⟨v, hv₁⟩ := hq₁_inl; rw [hv₁]; intro h; cases h)
          (fun l hl => ⟨(hlv_q l (List.mem_append_right _ hl)).1, by
            obtain ⟨v, hvl⟩ := hlv l (by simp [hl])
            rw [hvl]; intro h; cases h⟩)
          (fun a ha => ⟨(haux_q a (by simp [ha])).1,
            haux a (by simp [ha]) (fresh + 3) (by omega)⟩)
          ⟨hRq1, ht.2.2.2.mono hsub1⟩
        have hsub2 : ∀ c ∈ ext1 ++ ls, c ∈ ext2 ++ (ext1 ++ ls) :=
          fun _ h => List.mem_append_right _ h
        set oldR := R.getLeaf rest q₁
        have holdR_mem : oldR ∈ R.leaves := R.getLeaf_mem_leaves hpath q₁
        have holdR_inl : ∃ v, oldR.1 = Sum.inl v := hlv oldR (List.mem_append_right _ holdR_mem)
        have hauxR' : AuxLt fresh2 R' := auxLt_of_prov
          (fun q hq k hk => haux q (by simp [hq]) k (by omega)) hfle2 hprovR
        have hR'_lt := rootLit_ne_inr (t := R') hInlR' hauxR'
        have hL_lt2 : ∀ k ≥ fresh2, L.rootLit.1 ≠ Sum.inr k := fun k hk => hL_lt k (by omega)
        have holdR_lt : ∀ k ≥ fresh2, oldR.1 ≠ Sum.inr k := fun k _ => by
          obtain ⟨v, hv₀⟩ := holdR_inl; rw [hv₀]; intro h; cases h
        have hp'R' : p' ≠ R'.rootLit.1 := by
          rcases R'.rootLit_mem_leaves_or_aux with h | h
          · obtain ⟨v, hvl⟩ := hInlR' _ h; dsimp only [p']; rw [hvl]; intro heq; cases heq
          · rcases hprovR _ h with h1 | ⟨k, hk1, _, hk⟩
            · exact (haux _ (by simp [h1]) (fresh + 3) (by omega)).symm
            · rw [hk]; intro heq; have := Sum.inr.inj heq; omega
        have hp'old : p' ≠ oldR.1 := by
          obtain ⟨v, hv₀⟩ := holdR_inl; dsimp only [p']; rw [hv₀]; intro h; cases h
        have hp'L : p' ≠ L.rootLit.1 := (hL_lt (fresh + 3) (by omega)).symm
        have hp'q₂ : p' ≠ q₂.1 := (hq₂_lt (fresh + 3) (by omega)).symm
        have hLR' : L.rootLit.1 ≠ R'.rootLit.1 := by
          rcases L.rootLit_mem_leaves_or_aux with h1 | h1 <;>
          rcases R'.rootLit_mem_leaves_or_aux with h2 | h2
          · rw [hlvR'] at h2
            rcases R.mem_setLeaf_leaves rest q₁ _ h2 with rfl | h2'
            · exact (hlv_q _ (List.mem_append_left _ h1)).1
            · have hnd := hv.2.1
              simp only [ParityTree.leaves_node, List.map_append, List.nodup_append] at hnd
              exact hnd.2.2 _ (List.mem_map.2 ⟨_, h1, rfl⟩) _ (List.mem_map.2 ⟨_, h2', rfl⟩)
          · rcases hprovR _ h2 with h2' | ⟨k, _, _, hk⟩
            · exact (hv.2.2 _ (by simp [h2']) _
                (List.mem_append_left _ h1)).symm
            · obtain ⟨v, hvL⟩ := hlv _ (List.mem_append_left _ h1)
              rw [hk, hvL]; intro h; cases h
          · rw [hlvR'] at h2
            rcases R.mem_setLeaf_leaves rest q₁ _ h2 with rfl | h2'
            · exact (haux_q _ (by simp [h1])).1
            · exact hv.2.2 _ (by simp [h1]) _ (List.mem_append_right _ h2')
          · rcases hprovR _ h2 with h2' | ⟨k, hk1, _, hk⟩
            · have hnd := hv.1
              simp only [ParityTree.auxVars_node, List.nodup_cons, List.nodup_append] at hnd
              exact hnd.2.2.2 _ h1 _ h2'
            · rw [hk]; exact haux _ (by simp [h1]) k (by omega)
        have hR'old : R'.rootLit.1 ≠ oldR.1 := by
          cases R' with
          | leaf r' =>
            cases R with
            | node _ _ _ => exact hshR.elim
            | leaf r₀ =>
              cases rest with
              | cons _ _ => exact hpath.elim
              | nil =>
                have hr'_eq : r' = q₁ := by
                  simpa using hlvR'
                have hold_eq : oldR = r₀ := rfl
                rw [ParityTree.rootLit_leaf, hr'_eq, hold_eq]
                exact (hlv_q r₀ (by simp)).1.symm
          | node _ _ pR' =>
            rcases hprovR pR' (by simp) with h1 | ⟨k, _, _, hk⟩
            · exact hv.2.2 pR' (by simp [h1]) oldR
                (List.mem_append_right _ holdR_mem)
            · obtain ⟨v, hv₀⟩ := holdR_inl
              rw [ParityTree.rootLit_node, hk, hv₀]; intro h; cases h
        have hR'q₂ : R'.rootLit.1 ≠ q₂.1 := by
          rcases R'.rootLit_mem_leaves_or_aux with h1 | h1
          · rw [hlvR'] at h1
            rcases R.mem_setLeaf_leaves rest q₁ _ h1 with rfl | h1'
            · exact hq₁₂
            · exact (hlv_q _ (List.mem_append_right _ h1')).2
          · rcases hprovR _ h1 with h1' | ⟨k, hk1, _, hk⟩
            · exact (haux_q _ (by simp [h1'])).2
            · rw [hk]; exact (hq₂_lt k (by omega)).symm
        have hLold : L.rootLit.1 ≠ oldR.1 := by
          rcases L.rootLit_mem_leaves_or_aux with h1 | h1
          · have hnd := hv.2.1
            simp only [ParityTree.leaves_node, List.map_append, List.nodup_append] at hnd
            exact hnd.2.2 _ (List.mem_map.2 ⟨_, h1, rfl⟩) _ (List.mem_map.2 ⟨_, holdR_mem, rfl⟩)
          · exact hv.2.2 _ (by simp [h1]) oldR
              (List.mem_append_right _ holdR_mem)
        have hperm2 : List.Perm [q₂, R'.rootLit, oldR, L.rootLit]
            [q₂, L.rootLit, R'.rootLit, oldR] :=
          List.Perm.cons _ ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
        obtain ⟨ext3, hp3, hlen3, hfr3, hLR'3, holdq₂3⟩ := switching_er_alloc hp2 hfr2 hperm2
          hp'R' hp'old hp'L hp'q₂ hLR' hLold hLq₂ hR'old hR'q₂
          hL_lt2 hR'_lt holdR_lt (fun k hk => hq₂_lt k (by omega))
          htR'.1 (hLp'.mono hsub2)
        let p'' : V ⊕ ℕ := Sum.inr (fresh2 + 3)
        let t' : ParityTree (V ⊕ ℕ) := .node L R' p''
        have hlv_t' : t'.leaves = ((ParityTree.node L R p).setLeaf (true :: rest) q₁).leaves := by
          simp [t', hlvR']
        have haux_nd : t'.auxVars.Nodup := by
          simp only [t', ParityTree.auxVars_node, List.nodup_cons, List.mem_append, not_or,
            List.nodup_append]
          refine ⟨⟨fun hm =>
                haux p'' (by simp [hm]) (fresh2 + 3) (by omega) rfl,
              fun hm => hauxR' p'' hm (fresh2 + 3) (by omega) rfl⟩,
            hv.left.1, hvR'.1, fun x hx y hy => ?_⟩
          rcases hprovR y hy with h1 | ⟨k, hk1, _, rfl⟩
          · have hnd := hv.1
            simp only [ParityTree.auxVars_node, List.nodup_cons, List.nodup_append] at hnd
            exact hnd.2.2.2 x hx y h1
          · exact haux x (by simp [hx]) k (by omega)
        have hlv_nd : (t'.leaves.map Prod.fst).Nodup := by
          rw [hlv_t']
          exact setLeaf_leaves_nodup hpath hv.2.1 fun l hl => (hlv_q l hl).1
        have hInl_t' : LeavesInl t' := fun l hl => by
          rw [hlv_t'] at hl
          rcases (ParityTree.node L R p).mem_setLeaf_leaves (true :: rest) q₁ l hl with rfl | hl'
          · exact hq₁_inl
          · exact hlv l hl'
        have hdisj_t' : ∀ a ∈ t'.auxVars, ∀ l ∈ t'.leaves, a ≠ l.1 := fun a ha l hl => by
          simp only [t', ParityTree.auxVars_node, List.mem_cons, List.mem_append] at ha
          rcases ha with rfl | (haL | haR')
          · obtain ⟨v, hvl⟩ := hInl_t' l hl; dsimp only [p'']; rw [hvl]; intro h; cases h
          · simp only [t', ParityTree.leaves_node, List.mem_append] at hl
            rcases hl with hlL | hlR'
            · exact hv.left.2.2 a haL l hlL
            · rw [hlvR'] at hlR'
              rcases R.mem_setLeaf_leaves rest q₁ l hlR' with rfl | hlR
              · exact (haux_q a (by simp [haL])).1
              · exact hv.2.2 a (by simp [haL]) l (List.mem_append_right _ hlR)
          · simp only [t', ParityTree.leaves_node, List.mem_append] at hl
            rcases hl with hlL | hlR'
            · rcases hprovR a haR' with h1 | ⟨k, _, _, rfl⟩
              · exact hv.2.2 a (by simp [h1]) l (List.mem_append_left _ hlL)
              · obtain ⟨v, hvl⟩ := hlv l (List.mem_append_left _ hlL)
                rw [hvl]; intro h; cases h
            · exact hvR'.2.2 a haR' l hlR'
        have hsub3 : ∀ c ∈ ext2 ++ (ext1 ++ ls), c ∈ ext3 ++ (ext2 ++ (ext1 ++ ls)) :=
          fun _ h => List.mem_append_right _ h
        refine ⟨t', ext3 ++ ext2 ++ ext1, fresh2 + 4, by omega,
          by simpa only [List.append_assoc] using hp3,
          by simp only [List.length_append, List.length_cons]; omega,
          by simpa only [List.append_assoc] using hfr3, ⟨ParityTree.SameShape.refl L, hshR⟩,
          hlv_t', ⟨haux_nd, hlv_nd, hdisj_t'⟩, hInl_t', fun q hq => ?_,
          ⟨by simpa only [List.append_assoc, t', p'', ParityTree.rootLit_node,
                ParityTree.getLeaf_node_true, oldR] using holdq₂3,
           ⟨by simpa only [List.append_assoc] using hLR'3,
            by simpa only [List.append_assoc] using
              ht.2.2.1.mono fun _ h => hsub3 _ (hsub2 _ (hsub1 _ h)),
            by simpa only [List.append_assoc] using htR'.2.mono hsub3⟩⟩⟩
        simp only [t', ParityTree.auxVars_node, List.mem_cons, List.mem_append] at hq
        rcases hq with rfl | (h | h)
        · exact Or.inr ⟨fresh2 + 3, by omega, by omega, rfl⟩
        · exact Or.inl (by simp [h])
        · rcases hprovR q h with h1 | ⟨k, hk1, hk2, hk⟩
          · exact Or.inl (by simp [h1])
          · exact Or.inr ⟨k, by omega, by omega, hk⟩

end ERTreeOps

end Papers.arxiv_2402_00542
