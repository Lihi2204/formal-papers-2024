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

public import Papers.arxiv_2402_00542.ParityTree

/-!
# DRAT⁻ Parity Tree Rotations and Top-Down Leaf Swaps

This module implements the core DRAT⁻ tree-manipulation primitives over `ParityTree` used in the
proof of Lemma `\label{reordering}` (`Reordering.lean`):

* `DRATPerm`: clause-permutation-invariant bounded DRAT⁻ derivations.
* `xor3_perm_dratMinus` & `xor2_swap_dratMinus`: literal permutation of 3- and 2-literal XORs.
* `flattenToLeftComb_dratMinus` & `unflattenFromLeftComb_dratMinus`: `≤ 40 * m` DRAT⁻ steps
  between any left comb and any tree shape of size `m`.
* `swapAtPath_dratMinus`: top-down swap of any leaf at depth `d` with the top literal in
  `≤ 64 * d + 8` DRAT⁻ steps without changing tree shape.
-/

public section

namespace Papers.arxiv_2402_00542

open Cslib Cslib.Logic.PL

/-! ### DRAT⁻ Parity Tree Rotations, Swaps, and Lemma `\label{reordering}` -/

section DRATReorderingHelpers

variable {V : Type*}

/-- Permuting the 3 literals of `xor3` yields `ClauseEquiv` clauses. -/
theorem xor3_clauseEquiv_of_perm {a b c a' b' c' : Literal V}
    (hperm : List.Perm [a, b, c] [a', b', c']) :
    ∀ cl ∈ xor3 a' b' c', ∃ cl' ∈ xor3 a b c, ClauseEquiv cl cl' := by
  have hgen : ∀ {L₁ L₂ : List (Literal V)}, List.Perm L₁ L₂ →
      ∀ bs : List Bool, bs.length = L₂.length →
        ∃ bs' : List Bool, bs'.length = L₁.length ∧ bs'.foldl xor false = bs.foldl xor false ∧
          List.Perm (List.zipWith flipLit L₂ bs) (List.zipWith flipLit L₁ bs') := by
    intro L₁ L₂ hp
    induction hp with
    | nil =>
      intro bs hbs
      cases bs with
      | nil => exact ⟨[], rfl, rfl, .nil⟩
      | cons _ _ => simp at hbs
    | @cons x l₁ l₂ _ ih =>
      intro bs hbs
      cases bs with
      | nil => simp at hbs
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hbs
        obtain ⟨bs', hlen', hfold', hzp⟩ := ih bs hbs
        refine ⟨b :: bs', by simp [hlen'], ?_, by simpa using hzp.cons (flipLit x b)⟩
        have hf : ∀ (init : Bool) (ks : List Bool),
            ks.foldl xor init = (init ^^ ks.foldl xor false) := by
          intro init ks
          induction ks generalizing init with
          | nil => simp
          | cons k ks ihk =>
            simp only [List.foldl_cons, Bool.false_xor]
            rw [ihk (init ^^ k), ihk k]
            cases init <;> cases k <;> simp
        simp only [List.foldl_cons, Bool.false_xor]
        rw [hf b bs', hf b bs, hfold']
    | swap x y l =>
      intro bs hbs
      match bs, hbs with
      | b₁ :: b₂ :: bs, hbs =>
        refine ⟨b₂ :: b₁ :: bs, by simpa using hbs, ?_, by
          simp only [List.zipWith_cons_cons]; exact List.Perm.swap _ _ _⟩
        simp only [List.foldl_cons, Bool.false_xor, Bool.xor_comm b₁ b₂]
    | trans _ _ ih₁ ih₂ =>
      intro bs hbs
      obtain ⟨bs₁, hl₁, hf₁, hp₁⟩ := ih₂ bs hbs
      obtain ⟨bs₂, hl₂, hf₂, hp₂⟩ := ih₁ bs₁ hl₁
      exact ⟨bs₂, hl₂, hf₂.trans hf₁, hp₁.trans hp₂⟩
  intro cl hcl
  obtain ⟨ba', bb', bc', hpar, rfl⟩ := (mem_xor3_iff _ _ _ _).1 hcl
  obtain ⟨bs', hlen, hfold, hzp⟩ := hgen hperm [ba', bb', bc'] rfl
  match bs', hlen, hfold, hzp with
  | [ba, bb, bc], _, hfold, hzp =>
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right] at hzp
    refine ⟨[flipLit a ba, flipLit b bb, flipLit c bc],
      (mem_xor3_iff _ _ _ _).2 ⟨ba, bb, bc, ?_, rfl⟩,
      clauseEquiv_iff.2 fun l => hzp.mem_iff⟩
    simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor] at hfold
    exact hfold.trans hpar

/-- Helper: variables of `t.clauses` belong to `allowed` whenever all `t.auxVars` and `t.leaves`
belong to `allowed`. -/
theorem allow_clauses_of_allow_tree {allowed : Finset V} {t : ParityTree V}
    (haux : ∀ p ∈ t.auxVars, p ∈ allowed) (hlv : ∀ l ∈ t.leaves, l.1 ∈ allowed) :
    ∀ cl ∈ t.clauses, ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
  rcases t.mem_clauses_var hcl hl with h | ⟨m, hm, heq⟩
  · exact haux l.1 h
  · rw [heq]; exact hlv m hm

/-- Helper: `t.rootLit.1 ∈ allowed` whenever all `t.auxVars` and `t.leaves` belong to `allowed`. -/
theorem allow_rootLit_of_allow_tree {allowed : Finset V} {t : ParityTree V}
    (haux : ∀ p ∈ t.auxVars, p ∈ allowed) (hlv : ∀ l ∈ t.leaves, l.1 ∈ allowed) :
    t.rootLit.1 ∈ allowed := by
  rcases t.rootLit_mem_leaves_or_aux with h | h
  · exact hlv _ h
  · exact haux _ h

end DRATReorderingHelpers

section DRATReordering

variable {V : Type*} [DecidableEq V]

/-- DRAT⁻ derivation up to clause permutation with an upper bound on the step count. -/
@[expose] def DRATPerm (allowed : Finset V) (φ₁ φ₂ : CNF V) (bound : ℕ) : Prop :=
  ∃ ψ k, k ≤ bound ∧ List.Perm φ₂ ψ ∧ DRATMinusDerives allowed φ₁ ψ k

namespace DRATPerm

theorem refl {allowed : Finset V} (φ : CNF V) : DRATPerm allowed φ φ 0 :=
  ⟨φ, 0, le_rfl, .refl _, .refl _⟩

theorem mono {allowed : Finset V} {φ₁ φ₂ : CNF V} {b₁ b₂ : ℕ}
    (h : DRATPerm allowed φ₁ φ₂ b₁) (hle : b₁ ≤ b₂) : DRATPerm allowed φ₁ φ₂ b₂ :=
  let ⟨ψ, k, hk, hp, hd⟩ := h; ⟨ψ, k, hk.trans hle, hp, hd⟩

theorem of_perm_left {allowed : Finset V} {φ₁ φ₁' φ₂ : CNF V} {b : ℕ}
    (hp : List.Perm φ₁ φ₁') (h : DRATPerm allowed φ₁' φ₂ b) : DRATPerm allowed φ₁ φ₂ b := by
  obtain ⟨ψ, k, hk, hp₂, hd⟩ := h
  obtain ⟨ψ', hψ', hd'⟩ := hd.of_perm hp.symm
  exact ⟨ψ', k, hk, hp₂.trans hψ', hd'⟩

theorem of_perm_right {allowed : Finset V} {φ₁ φ₂ φ₂' : CNF V} {b : ℕ}
    (hp : List.Perm φ₂ φ₂') (h : DRATPerm allowed φ₁ φ₂ b) : DRATPerm allowed φ₁ φ₂' b := by
  obtain ⟨ψ, k, hk, hp₂, hd⟩ := h
  exact ⟨ψ, k, hk, hp.symm.trans hp₂, hd⟩

theorem trans {allowed : Finset V} {φ₁ φ₂ φ₃ : CNF V} {b₁ b₂ : ℕ}
    (h₁ : DRATPerm allowed φ₁ φ₂ b₁) (h₂ : DRATPerm allowed φ₂ φ₃ b₂) :
    DRATPerm allowed φ₁ φ₃ (b₁ + b₂) := by
  obtain ⟨ψ₁, k₁, hk₁, hp₁, hd₁⟩ := h₁
  obtain ⟨ψ₂, k₂, hk₂, hp₂, hd₂⟩ := h₂
  obtain ⟨ψ₃, hp₃, hd₂'⟩ := hd₂.of_perm hp₁
  exact ⟨ψ₃, k₁ + k₂, Nat.add_le_add hk₁ hk₂, hp₂.trans hp₃, hd₁.trans hd₂'⟩

end DRATPerm

/-- Reordering the 3 literals of a `xor3` block takes at most `8` DRAT⁻ steps (4 ATA + 4 ATE). -/
theorem xor3_perm_dratMinus {allowed : Finset V} {a b c a' b' c' : Literal V} {F : CNF V}
    (hperm : List.Perm [a, b, c] [a', b', c'])
    (hallow_lits : a.1 ∈ allowed ∧ b.1 ∈ allowed ∧ c.1 ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) :
    DRATPerm allowed (xor3 a b c ++ F) (xor3 a' b' c' ++ F) 8 := by
  have hallow_1 : ∀ cl ∈ xor3 a b c, ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
    obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 hcl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [hallow_lits]
  have hallow_2 : ∀ cl ∈ xor3 a' b' c', ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
    obtain ⟨cl', hcl', heq⟩ := xor3_clauseEquiv_of_perm hperm cl hcl
    exact hallow_1 cl' hcl' l ((heq.mem_iff l).1 hl)
  have hat_2 : ∀ cl ∈ xor3 a' b' c', IsAT (xor3 a b c ++ F) cl := fun cl hcl => by
    obtain ⟨cl', hcl', heq⟩ := xor3_clauseEquiv_of_perm hperm cl hcl
    exact isAT_mono_clause (isAT_of_mem (List.mem_append_left F hcl'))
      fun l hl => (heq.mem_iff l).2 hl
  have hat_1 : ∀ cl ∈ xor3 a b c, IsAT (xor3 a' b' c' ++ F) cl := fun cl hcl => by
    obtain ⟨cl', hcl', heq⟩ := xor3_clauseEquiv_of_perm hperm.symm cl hcl
    exact isAT_mono_clause (isAT_of_mem (List.mem_append_left F hcl'))
      fun l hl => (heq.mem_iff l).2 hl
  have hadd := dratMinus_add_list_at
    (fun d hd => (List.mem_append.1 hd).elim (hallow_1 d) (hallow_F d)) hallow_2 hat_2
  have hdel := dratMinus_del_list_at
    (fun d hd => (List.mem_append.1 hd).elim (hallow_2 d) (hallow_F d)) hallow_1 hat_1
  rw [length_xor3] at hadd hdel
  have h1 : DRATPerm allowed (xor3 a b c ++ F) (xor3 a' b' c' ++ (xor3 a b c ++ F)) 4 :=
    ⟨_, _, le_rfl, .refl _, hadd⟩
  have h2 : DRATPerm allowed (xor3 a b c ++ (xor3 a' b' c' ++ F)) (xor3 a' b' c' ++ F) 4 :=
    ⟨_, _, le_rfl, .refl _, hdel⟩
  have hmid : List.Perm (xor3 a' b' c' ++ (xor3 a b c ++ F))
      (xor3 a b c ++ (xor3 a' b' c' ++ F)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right F
  exact (h1.of_perm_right hmid).trans h2

/-- Swapping the 2 literals of `xor2 a b` takes at most `4` DRAT⁻ steps (for `n = 2`). -/
theorem xor2_swap_dratMinus {allowed : Finset V} {a b : Literal V} {F : CNF V}
    (hallow_lits : a.1 ∈ allowed ∧ b.1 ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) :
    DRATPerm allowed (xor2 a b ++ F) (xor2 b a ++ F) 4 := by
  have hallow_1 : ∀ cl ∈ xor2 a b, ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
    simp only [xor2_eq, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
       rcases hl with rfl | rfl <;> simp [hallow_lits, Std.Sat.Literal.negate])
  have hallow_2 : ∀ cl ∈ xor2 b a, ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
    simp only [xor2_eq, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
       rcases hl with rfl | rfl <;> simp [hallow_lits, Std.Sat.Literal.negate])
  have hat_2 : ∀ cl ∈ xor2 b a, IsAT (xor2 a b ++ F) cl := fun cl hcl => by
    simp only [xor2_eq, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · exact isAT_mono_clause (isAT_of_mem (c := [a, b.negate])
        (List.mem_append_left F (by simp [xor2_eq])))
        fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢; tauto
    · exact isAT_mono_clause (isAT_of_mem (c := [a.negate, b])
        (List.mem_append_left F (by simp [xor2_eq])))
        fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢; tauto
  have hat_1 : ∀ cl ∈ xor2 a b, IsAT (xor2 b a ++ F) cl := fun cl hcl => by
    simp only [xor2_eq, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · exact isAT_mono_clause (isAT_of_mem (c := [b, a.negate])
        (List.mem_append_left F (by simp [xor2_eq])))
        fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢; tauto
    · exact isAT_mono_clause (isAT_of_mem (c := [b.negate, a])
        (List.mem_append_left F (by simp [xor2_eq])))
        fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢; tauto
  have hadd := dratMinus_add_list_at
    (fun d hd => (List.mem_append.1 hd).elim (hallow_1 d) (hallow_F d)) hallow_2 hat_2
  have hdel := dratMinus_del_list_at
    (fun d hd => (List.mem_append.1 hd).elim (hallow_2 d) (hallow_F d)) hallow_1 hat_1
  have h1 : DRATPerm allowed (xor2 a b ++ F) (xor2 b a ++ (xor2 a b ++ F)) 2 :=
    ⟨_, _, le_rfl, .refl _, hadd⟩
  have h2 : DRATPerm allowed (xor2 a b ++ (xor2 b a ++ F)) (xor2 b a ++ F) 2 :=
    ⟨_, _, le_rfl, .refl _, hdel⟩
  have hmid : List.Perm (xor2 b a ++ (xor2 a b ++ F)) (xor2 a b ++ (xor2 b a ++ F)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right F
  exact (h1.of_perm_right hmid).trans h2

/-- Convenience wrapper for `switching_perm4_dratMinus` returning `DRATPerm`. -/
theorem switching_dratPerm {allowed : Finset V} {q x y z d a b c : Literal V} {p p' : V}
    {F : CNF V} (hperm : List.Perm [q, x, y, z] [d, a, b, c])
    (hpx : p ≠ x.1) (hpy : p ≠ y.1) (hpz : p ≠ z.1) (hpq : p ≠ q.1)
    (hpa : p' ≠ a.1) (hpb : p' ≠ b.1) (hpc : p' ≠ c.1) (hpd : p' ≠ d.1)
    (hpF : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p)
    (hp'F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p')
    (hallow_lits : x.1 ∈ allowed ∧ y.1 ∈ allowed ∧ z.1 ∈ allowed ∧ q.1 ∈ allowed ∧
      p ∈ allowed ∧ p' ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) :
    DRATPerm allowed
      (xor3 x y (p, true) ++ xor3 (p, true) z q ++ F)
      (xor3 a b (p', true) ++ xor3 (p', true) c d ++ F) 32 := by
  have hd := switching_perm4_dratMinus hperm hpx hpy hpz hpq hpa hpb hpc hpd hpF hp'F
    hallow_lits hallow_F
  refine ⟨_, 32, le_rfl, ?_, hd⟩
  exact List.perm_append_comm.append_right F

/-- **Right rotation in DRAT⁻ (`≤ 40` steps)**:
`node L (node A B r) p ↦ node (node L A r) B p`, preserving `rootLit = (p, true)`, `leaves`,
`Valid`, and `List.Perm auxVars`, while decreasing `nonLeftSpine` by `1`. -/
private theorem rotateRight_dratMinus {allowed : Finset V}
    {L A B : ParityTree V} {r p : V} {F : CNF V}
    (hv : (ParityTree.node L (ParityTree.node A B r) p).Valid)
    (hFaux : ∀ v ∈ (ParityTree.node L (ParityTree.node A B r) p).auxVars,
      v ≠ p → ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ v)
    (hallow_aux : ∀ v ∈ (ParityTree.node L (ParityTree.node A B r) p).auxVars, v ∈ allowed)
    (hallow_lv : ∀ l ∈ (ParityTree.node L (ParityTree.node A B r) p).leaves, l.1 ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) :
    (ParityTree.node (ParityTree.node L A r) B p).Valid ∧
    List.Perm (ParityTree.node (ParityTree.node L A r) B p).auxVars
      (ParityTree.node L (ParityTree.node A B r) p).auxVars ∧
    DRATPerm allowed
      ((ParityTree.node L (ParityTree.node A B r) p).clauses ++ F)
      ((ParityTree.node (ParityTree.node L A r) B p).clauses ++ F) 40 := by
  have hperm_aux : List.Perm (ParityTree.node (ParityTree.node L A r) B p).auxVars
      (ParityTree.node L (ParityTree.node A B r) p).auxVars := by
    simp only [ParityTree.auxVars_node, List.cons_append, List.append_assoc]
    exact List.Perm.cons p (List.perm_middle.symm.trans (List.Perm.refl _))
  have hv' : (ParityTree.node (ParityTree.node L A r) B p).Valid := by
    rcases hv with ⟨haux, hlv, hdisj⟩
    refine ⟨hperm_aux.nodup_iff.2 haux, ?_, fun q hq l hl => ?_⟩
    · simpa only [ParityTree.leaves_node, List.append_assoc] using hlv
    · exact hdisj q (hperm_aux.mem_iff.1 hq) l
        (by simpa only [ParityTree.leaves_node, List.append_assoc] using hl)
  have hsep_top := hv.node_sep
  have hsep_R := hv.right.node_sep
  have hr_mem : r ∈ (ParityTree.node L (ParityTree.node A B r) p).auxVars := by
    simp
  have hrL : r ≠ L.rootLit.1 := (hsep_top.2.2.2.2.2.2 r (by simp)).2.1
  have hrp : r ≠ p := (hsep_top.2.2.2.2.2.2 r (by simp)).1
  have hrLcl : ∀ cl ∈ L.clauses, ∀ l ∈ cl, l.1 ≠ r :=
    (hsep_top.2.2.2.2.2.2 r (by simp)).2.2
  have hallow_L : ∀ cl ∈ L.clauses, ∀ l ∈ cl, l.1 ∈ allowed :=
    allow_clauses_of_allow_tree (fun q hq => hallow_aux q (by simp [hq]))
      (fun l hl => hallow_lv l (by simp [hl]))
  have hallow_A : ∀ cl ∈ A.clauses, ∀ l ∈ cl, l.1 ∈ allowed :=
    allow_clauses_of_allow_tree (fun q hq => hallow_aux q (by simp [hq]))
      (fun l hl => hallow_lv l (by simp [hl]))
  have hallow_B : ∀ cl ∈ B.clauses, ∀ l ∈ cl, l.1 ∈ allowed :=
    allow_clauses_of_allow_tree (fun q hq => hallow_aux q (by simp [hq]))
      (fun l hl => hallow_lv l (by simp [hl]))
  have haL : L.rootLit.1 ∈ allowed :=
    allow_rootLit_of_allow_tree (fun q hq => hallow_aux q (by simp [hq]))
      (fun l hl => hallow_lv l (by simp [hl]))
  have haA : A.rootLit.1 ∈ allowed :=
    allow_rootLit_of_allow_tree (fun q hq => hallow_aux q (by simp [hq]))
      (fun l hl => hallow_lv l (by simp [hl]))
  have haB : B.rootLit.1 ∈ allowed :=
    allow_rootLit_of_allow_tree (fun q hq => hallow_aux q (by simp [hq]))
      (fun l hl => hallow_lv l (by simp [hl]))
  have har : r ∈ allowed := hallow_aux r hr_mem
  have hap : p ∈ allowed := hallow_aux p (by simp)
  let rest := L.clauses ++ A.clauses ++ B.clauses ++ F
  have hallow_rest : ∀ cl ∈ rest, ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
    simp only [rest, List.mem_append] at hcl
    rcases hcl with ((h | h) | h) | h
    · exact hallow_L cl h l hl
    · exact hallow_A cl h l hl
    · exact hallow_B cl h l hl
    · exact hallow_F cl h l hl
  have hr_rest : ∀ cl ∈ rest, ∀ l ∈ cl, l.1 ≠ r := fun cl hcl l hl => by
    simp only [rest, List.mem_append] at hcl
    rcases hcl with ((h | h) | h) | h
    · exact hrLcl cl h l hl
    · exact hsep_R.2.2.2.1 cl h l hl
    · exact hsep_R.2.2.2.2.1 cl h l hl
    · exact hFaux r hr_mem hrp cl h l hl
  have hstep1 : DRATPerm allowed
      (xor3 L.rootLit (r, true) (p, true) ++ (xor3 A.rootLit B.rootLit (r, true) ++ rest))
      (xor3 (r, true) L.rootLit (p, true) ++ (xor3 A.rootLit B.rootLit (r, true) ++ rest)) 8 :=
    xor3_perm_dratMinus (List.Perm.swap _ _ _) ⟨haL, har, hap⟩ fun cl hcl l hl => by
      rcases List.mem_append.1 hcl with h1 | h2
      · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> simp [haA, haB, har]
      · exact hallow_rest cl h2 l hl
  have hperm4 : List.Perm [(p, true), A.rootLit, B.rootLit, L.rootLit]
      [(p, true), L.rootLit, A.rootLit, B.rootLit] :=
    List.Perm.cons _ ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
  have hstep2 := switching_dratPerm (allowed := allowed) (F := rest) (p := r) (p' := r) hperm4
    hsep_R.1 hsep_R.2.1 hrL hrp hrL hsep_R.1 hsep_R.2.1 hrp hr_rest hr_rest
    ⟨haA, haB, haL, hap, har, har⟩ hallow_rest
  have hp_in : List.Perm ((ParityTree.node L (ParityTree.node A B r) p).clauses ++ F)
      (xor3 L.rootLit (r, true) (p, true) ++ (xor3 A.rootLit B.rootLit (r, true) ++ rest)) := by
    rw [ParityTree.clauses_node, ParityTree.clauses_node, ParityTree.rootLit_node]
    simp only [rest, List.append_assoc]
    refine List.Perm.append_left _ ?_
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := L.clauses)
        (l₂ := xor3 A.rootLit B.rootLit (r, true))).append_right (A.clauses ++ B.clauses ++ F)
  have hp_mid : List.Perm
      (xor3 (r, true) L.rootLit (p, true) ++ (xor3 A.rootLit B.rootLit (r, true) ++ rest))
      (xor3 A.rootLit B.rootLit (r, true) ++ xor3 (r, true) L.rootLit (p, true) ++ rest) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right rest
  have hp_out : List.Perm
      (xor3 L.rootLit A.rootLit (r, true) ++ xor3 (r, true) B.rootLit (p, true) ++ rest)
      ((ParityTree.node (ParityTree.node L A r) B p).clauses ++ F) := by
    rw [ParityTree.clauses_node, ParityTree.clauses_node, ParityTree.rootLit_node]
    simpa only [rest, List.append_assoc] using
      (List.perm_append_comm (l₁ := xor3 L.rootLit A.rootLit (r, true))
        (l₂ := xor3 (r, true) B.rootLit (p, true))).append_right rest
  exact ⟨hv', hperm_aux, ((hstep1.of_perm_left hp_in).of_perm_right hp_mid).trans
    (hstep2.of_perm_right hp_out)⟩

/-- **Left rotation in DRAT⁻ (`≤ 40` steps)**:
`node (node L A r) B p ↦ node L (node A B r) p`, preserving `rootLit = (p, true)`, `leaves`,
`Valid`, and `List.Perm auxVars`. -/
private theorem rotateLeft_dratMinus {allowed : Finset V}
    {L A B : ParityTree V} {r p : V} {F : CNF V}
    (hv : (ParityTree.node (ParityTree.node L A r) B p).Valid)
    (hFaux : ∀ v ∈ (ParityTree.node (ParityTree.node L A r) B p).auxVars,
      v ≠ p → ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ v)
    (hallow_aux : ∀ v ∈ (ParityTree.node (ParityTree.node L A r) B p).auxVars, v ∈ allowed)
    (hallow_lv : ∀ l ∈ (ParityTree.node (ParityTree.node L A r) B p).leaves, l.1 ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) :
    (ParityTree.node L (ParityTree.node A B r) p).Valid ∧
    List.Perm (ParityTree.node L (ParityTree.node A B r) p).auxVars
      (ParityTree.node (ParityTree.node L A r) B p).auxVars ∧
    DRATPerm allowed
      ((ParityTree.node (ParityTree.node L A r) B p).clauses ++ F)
      ((ParityTree.node L (ParityTree.node A B r) p).clauses ++ F) 40 := by
  have hperm_aux : List.Perm (ParityTree.node L (ParityTree.node A B r) p).auxVars
      (ParityTree.node (ParityTree.node L A r) B p).auxVars := by
    simp only [ParityTree.auxVars_node, List.cons_append, List.append_assoc]
    exact List.Perm.cons p List.perm_middle
  have hv' : (ParityTree.node L (ParityTree.node A B r) p).Valid := by
    rcases hv with ⟨haux, hlv, hdisj⟩
    refine ⟨hperm_aux.nodup_iff.2 haux, ?_, fun q hq l hl => ?_⟩
    · simpa only [ParityTree.leaves_node, List.append_assoc] using hlv
    · exact hdisj q (hperm_aux.mem_iff.1 hq) l
        (by simpa only [ParityTree.leaves_node, List.append_assoc] using hl)
  have hsep_top := hv.node_sep
  have hsep_L := hv.left.node_sep
  have hr_mem : r ∈ (ParityTree.node (ParityTree.node L A r) B p).auxVars := by
    simp
  have hrB : r ≠ B.rootLit.1 := (hsep_top.2.2.2.2.2.1 r (by simp)).2.1
  have hrp : r ≠ p := (hsep_top.2.2.2.2.2.1 r (by simp)).1
  have hrBcl : ∀ cl ∈ B.clauses, ∀ l ∈ cl, l.1 ≠ r :=
    (hsep_top.2.2.2.2.2.1 r (by simp)).2.2
  have hallow_L : ∀ cl ∈ L.clauses, ∀ l ∈ cl, l.1 ∈ allowed :=
    allow_clauses_of_allow_tree (fun q hq => hallow_aux q (by simp [hq]))
      (fun l hl => hallow_lv l (by simp [hl]))
  have hallow_A : ∀ cl ∈ A.clauses, ∀ l ∈ cl, l.1 ∈ allowed :=
    allow_clauses_of_allow_tree (fun q hq => hallow_aux q (by simp [hq]))
      (fun l hl => hallow_lv l (by simp [hl]))
  have hallow_B : ∀ cl ∈ B.clauses, ∀ l ∈ cl, l.1 ∈ allowed :=
    allow_clauses_of_allow_tree (fun q hq => hallow_aux q (by simp [hq]))
      (fun l hl => hallow_lv l (by simp [hl]))
  have haL : L.rootLit.1 ∈ allowed :=
    allow_rootLit_of_allow_tree (fun q hq => hallow_aux q (by simp [hq]))
      (fun l hl => hallow_lv l (by simp [hl]))
  have haA : A.rootLit.1 ∈ allowed :=
    allow_rootLit_of_allow_tree (fun q hq => hallow_aux q (by simp [hq]))
      (fun l hl => hallow_lv l (by simp [hl]))
  have haB : B.rootLit.1 ∈ allowed :=
    allow_rootLit_of_allow_tree (fun q hq => hallow_aux q (by simp [hq]))
      (fun l hl => hallow_lv l (by simp [hl]))
  have har : r ∈ allowed := hallow_aux r hr_mem
  have hap : p ∈ allowed := hallow_aux p (by simp)
  let rest := L.clauses ++ A.clauses ++ B.clauses ++ F
  have hallow_rest : ∀ cl ∈ rest, ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
    simp only [rest, List.mem_append] at hcl
    rcases hcl with ((h | h) | h) | h
    · exact hallow_L cl h l hl
    · exact hallow_A cl h l hl
    · exact hallow_B cl h l hl
    · exact hallow_F cl h l hl
  have hr_rest : ∀ cl ∈ rest, ∀ l ∈ cl, l.1 ≠ r := fun cl hcl l hl => by
    simp only [rest, List.mem_append] at hcl
    rcases hcl with ((h | h) | h) | h
    · exact hsep_L.2.2.2.1 cl h l hl
    · exact hsep_L.2.2.2.2.1 cl h l hl
    · exact hrBcl cl h l hl
    · exact hFaux r hr_mem hrp cl h l hl
  have hperm4 : List.Perm [(p, true), L.rootLit, A.rootLit, B.rootLit]
      [(p, true), A.rootLit, B.rootLit, L.rootLit] :=
    List.Perm.cons _ ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
  have hstep1 := switching_dratPerm (allowed := allowed) (F := rest) (p := r) (p' := r) hperm4
    hsep_L.1 hsep_L.2.1 hrB hrp hsep_L.2.1 hrB hsep_L.1 hrp hr_rest hr_rest
    ⟨haL, haA, haB, hap, har, har⟩ hallow_rest
  have hstep2 : DRATPerm allowed
      (xor3 (r, true) L.rootLit (p, true) ++ (xor3 A.rootLit B.rootLit (r, true) ++ rest))
      (xor3 L.rootLit (r, true) (p, true) ++ (xor3 A.rootLit B.rootLit (r, true) ++ rest)) 8 :=
    xor3_perm_dratMinus (List.Perm.swap _ _ _) ⟨har, haL, hap⟩ fun cl hcl l hl => by
      rcases List.mem_append.1 hcl with h1 | h2
      · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> simp [haA, haB, har]
      · exact hallow_rest cl h2 l hl
  have hp_in : List.Perm ((ParityTree.node (ParityTree.node L A r) B p).clauses ++ F)
      (xor3 L.rootLit A.rootLit (r, true) ++ xor3 (r, true) B.rootLit (p, true) ++ rest) := by
    rw [ParityTree.clauses_node, ParityTree.clauses_node, ParityTree.rootLit_node]
    simpa only [rest, List.append_assoc] using
      (List.perm_append_comm (l₁ := xor3 (r, true) B.rootLit (p, true))
        (l₂ := xor3 L.rootLit A.rootLit (r, true))).append_right rest
  have hp_mid : List.Perm
      (xor3 A.rootLit B.rootLit (r, true) ++ xor3 (r, true) L.rootLit (p, true) ++ rest)
      (xor3 (r, true) L.rootLit (p, true) ++ (xor3 A.rootLit B.rootLit (r, true) ++ rest)) := by
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := xor3 A.rootLit B.rootLit (r, true))
        (l₂ := xor3 (r, true) L.rootLit (p, true))).append_right rest
  have hp_out : List.Perm
      (xor3 L.rootLit (r, true) (p, true) ++ (xor3 A.rootLit B.rootLit (r, true) ++ rest))
      ((ParityTree.node L (ParityTree.node A B r) p).clauses ++ F) := by
    rw [ParityTree.clauses_node, ParityTree.clauses_node, ParityTree.rootLit_node]
    simp only [rest, List.append_assoc]
    refine List.Perm.append_left _ ?_
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := xor3 A.rootLit B.rootLit (r, true))
        (l₂ := L.clauses)).append_right (A.clauses ++ B.clauses ++ F)
  exact ⟨hv', hperm_aux, ((hstep1.of_perm_left hp_in).of_perm_right hp_mid).trans
    (hstep2.of_perm_right hp_out)⟩

/-- **Flatten any valid `ParityTree` to a left comb in `≤ 40 * t.nonLeftSpine` DRAT⁻ steps**,
preserving `rootLit`, `leaves`, `Valid`, and `List.Perm auxVars`. -/
theorem flattenToLeftComb_dratMinus {allowed : Finset V} (t : ParityTree V) (hv : t.Valid)
    {F : CNF V}
    (hFaux : ∀ v ∈ t.auxVars, v ≠ t.rootLit.1 → ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ v)
    (hallow_aux : ∀ v ∈ t.auxVars, v ∈ allowed)
    (hallow_lv : ∀ l ∈ t.leaves, l.1 ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) :
    ∃ t' : ParityTree V, t'.IsLeftComb ∧ t'.Valid ∧
      t'.rootLit = t.rootLit ∧ t'.leaves = t.leaves ∧ List.Perm t'.auxVars t.auxVars ∧
      DRATPerm allowed (t.clauses ++ F) (t'.clauses ++ F) (40 * t.nonLeftSpine) := by
  suffices ∀ (k : ℕ) (t : ParityTree V), t.nonLeftSpine ≤ k → t.Valid →
      ∀ (F : CNF V), (∀ v ∈ t.auxVars, v ≠ t.rootLit.1 → ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ v) →
      (∀ v ∈ t.auxVars, v ∈ allowed) → (∀ l ∈ t.leaves, l.1 ∈ allowed) →
      (∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) →
      ∃ t' : ParityTree V, t'.IsLeftComb ∧ t'.Valid ∧
        t'.rootLit = t.rootLit ∧ t'.leaves = t.leaves ∧ List.Perm t'.auxVars t.auxVars ∧
        DRATPerm allowed (t.clauses ++ F) (t'.clauses ++ F) (40 * k) from
    this t.nonLeftSpine t le_rfl hv F hFaux hallow_aux hallow_lv hallow_F
  intro k
  induction k with
  | zero =>
    intro t hk hv F _ _ _ _
    have hlc : ∀ u : ParityTree V, u.nonLeftSpine ≤ 0 → u.IsLeftComb := by
      intro u hu
      induction u with
      | leaf _ => trivial
      | node L R _ ihL _ =>
        cases R with
        | leaf _ => exact ihL (by simp at hu; omega)
        | node _ _ _ => simp at hu
    exact ⟨t, hlc t hk, hv, rfl, rfl, .refl _, DRATPerm.refl _⟩
  | succ k ih =>
    intro t hk hv F hFaux hallow_aux hallow_lv hallow_F
    induction t generalizing F with
    | leaf l =>
      exact ⟨.leaf l, trivial, hv, rfl, rfl, .refl _, (DRATPerm.refl _).mono (Nat.zero_le _)⟩
    | node L R p ihL _ =>
      cases R with
      | leaf r =>
        have hsep := hv.node_sep
        let F' := xor3 L.rootLit r (p, true) ++ F
        have hF'aux : ∀ v ∈ L.auxVars, v ≠ L.rootLit.1 → ∀ cl ∈ F', ∀ l ∈ cl, l.1 ≠ v := by
          intro v hvL hvroot cl hcl l hl
          rcases List.mem_append.1 hcl with h1 | h2
          · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · simpa using hvroot.symm
            · simpa using (hsep.2.2.2.2.2.1 v hvL).2.1.symm
            · simpa using (hsep.2.2.2.2.2.1 v hvL).1.symm
          · exact hFaux v (by simp [hvL]) (hsep.2.2.2.2.2.1 v hvL).1 cl h2 l hl
        have haL : L.rootLit.1 ∈ allowed :=
          allow_rootLit_of_allow_tree (fun q hq => hallow_aux q (by simp [hq]))
            (fun l hl => hallow_lv l (by simp [hl]))
        have har : r.1 ∈ allowed := hallow_lv r (by simp)
        have hap : p ∈ allowed := hallow_aux p (by simp)
        have hallow_F' : ∀ cl ∈ F', ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
          rcases List.mem_append.1 hcl with h1 | h2
          · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> simp [haL, har, hap]
          · exact hallow_F cl h2 l hl
        obtain ⟨L', hLlc, hLv, hLroot, hLlv, hLaux, hLder⟩ :=
          ihL (by simpa using hk) hv.left F' hF'aux
            (fun q hq => hallow_aux q (by simp [hq]))
            (fun l hl => hallow_lv l (by simp [hl])) hallow_F'
        have hperm_aux : List.Perm (ParityTree.node L' (.leaf r) p).auxVars
            (ParityTree.node L (.leaf r) p).auxVars := by
          simpa only [ParityTree.auxVars_node, ParityTree.auxVars_leaf, List.append_nil] using
            hLaux.cons p
        have hv' : (ParityTree.node L' (.leaf r) p).Valid := by
          rcases hv with ⟨haux, hlv, hdisj⟩
          refine ⟨hperm_aux.nodup_iff.2 haux,
            by simpa only [ParityTree.leaves_node, hLlv] using hlv,
            fun q hq l hl => hdisj q (hperm_aux.mem_iff.1 hq) l
              (by simpa [hLlv] using hl)⟩
        have hp_in : List.Perm ((ParityTree.node L (.leaf r) p).clauses ++ F)
            (L.clauses ++ F') := by
          rw [ParityTree.clauses_node, ParityTree.clauses_leaf, ParityTree.rootLit_leaf]
          simpa only [F', List.append_nil, ← List.append_assoc] using
            (List.perm_append_comm (l₁ := xor3 L.rootLit r (p, true))
              (l₂ := L.clauses)).append_right F
        have hp_out : List.Perm (L'.clauses ++ F')
            ((ParityTree.node L' (.leaf r) p).clauses ++ F) := by
          rw [ParityTree.clauses_node, ParityTree.clauses_leaf, ParityTree.rootLit_leaf, hLroot]
          simpa only [F', List.append_nil, ← List.append_assoc] using
            (List.perm_append_comm (l₁ := L'.clauses)
              (l₂ := xor3 L.rootLit r (p, true))).append_right F
        exact ⟨.node L' (.leaf r) p, hLlc, hv', rfl, by simp [hLlv],
          hperm_aux, (hLder.of_perm_left hp_in).of_perm_right hp_out⟩
      | node A B r =>
        obtain ⟨hv1, hperm1, hrot⟩ := rotateRight_dratMinus hv hFaux hallow_aux hallow_lv hallow_F
        have hpot : (ParityTree.node (ParityTree.node L A r) B p).nonLeftSpine ≤ k := by
          simp only [ParityTree.nonLeftSpine_node, ParityTree.auxVars_node, List.length_cons,
            List.length_append] at hk ⊢
          omega
        obtain ⟨t', hlc', hv', hroot', hlv', haux', hder⟩ := ih
          (ParityTree.node (ParityTree.node L A r) B p) hpot hv1 F
          (fun v hv' hne => hFaux v (hperm1.mem_iff.1 hv') hne)
          (fun v hv' => hallow_aux v (hperm1.mem_iff.1 hv'))
          (fun l hl' =>
            hallow_lv l (by simpa only [ParityTree.leaves_node, List.append_assoc] using hl'))
          hallow_F
        refine ⟨t', hlc', hv', hroot',
          by simpa only [ParityTree.leaves_node, List.append_assoc] using hlv',
          haux'.trans hperm1, (hrot.trans hder).mono (by omega)⟩

/-- **Unflatten any valid left comb to any target binary-tree shape `target` in
`≤ 40 * target.nonLeftSpine` DRAT⁻ steps**, preserving `rootLit`, `leaves`, `Valid`, and
`List.Perm auxVars`. -/
theorem unflattenFromLeftComb_dratMinus {allowed : Finset V} (target : ParityTree Unit)
    (t : ParityTree V) (hlc : t.IsLeftComb) (hsz : t.size = target.size) (hv : t.Valid)
    {F : CNF V}
    (hFaux : ∀ v ∈ t.auxVars, v ≠ t.rootLit.1 → ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ v)
    (hallow_aux : ∀ v ∈ t.auxVars, v ∈ allowed)
    (hallow_lv : ∀ l ∈ t.leaves, l.1 ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) :
    ∃ t' : ParityTree V, target.SameShape t' ∧ t'.Valid ∧
      t'.rootLit = t.rootLit ∧ t'.leaves = t.leaves ∧ List.Perm t'.auxVars t.auxVars ∧
      DRATPerm allowed (t.clauses ++ F) (t'.clauses ++ F) (40 * target.nonLeftSpine) := by
  suffices ∀ (k : ℕ) (target : ParityTree Unit) (t : ParityTree V),
      target.nonLeftSpine ≤ k → t.IsLeftComb → t.size = target.size → t.Valid →
      ∀ (F : CNF V), (∀ v ∈ t.auxVars, v ≠ t.rootLit.1 → ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ v) →
      (∀ v ∈ t.auxVars, v ∈ allowed) → (∀ l ∈ t.leaves, l.1 ∈ allowed) →
      (∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) →
      ∃ t' : ParityTree V, target.SameShape t' ∧ t'.Valid ∧
        t'.rootLit = t.rootLit ∧ t'.leaves = t.leaves ∧ List.Perm t'.auxVars t.auxVars ∧
        DRATPerm allowed (t.clauses ++ F) (t'.clauses ++ F) (40 * k) from
    this target.nonLeftSpine target t le_rfl hlc hsz hv F hFaux hallow_aux hallow_lv hallow_F
  intro k
  induction k with
  | zero =>
    intro target t hk hlc hsz hv F _ _ _ _
    have hshape : ∀ (tgt : ParityTree Unit) (u : ParityTree V),
        tgt.nonLeftSpine ≤ 0 → u.IsLeftComb → u.size = tgt.size → tgt.SameShape u := by
      intro tgt
      induction tgt with
      | leaf _ =>
        intro u _ _ hsz'
        cases u with
        | leaf _ => trivial
        | node L R _ =>
          have := L.size_pos; have := R.size_pos; simp at hsz'; omega
      | node L R _ ihL _ =>
        intro u hk' hlc' hsz'
        cases R with
        | node _ _ _ => simp at hk'
        | leaf _ =>
          cases u with
          | leaf _ => have := L.size_pos; simp at hsz'; omega
          | node Lt Rt _ =>
            cases Rt with
            | node _ _ _ => exact hlc'.elim
            | leaf _ =>
              exact ⟨ihL Lt (by simp at hk'; omega)
                hlc' (by simp at hsz'; omega), trivial⟩
    exact ⟨t, hshape target t hk hlc hsz, hv, rfl, rfl, .refl _, DRATPerm.refl _⟩
  | succ k ih =>
    intro target
    induction target with
    | leaf _ =>
      intro t _ _ hsz hv F _ _ _ _
      cases t with
      | leaf l =>
        exact ⟨.leaf l, trivial, hv, rfl, rfl, .refl _, (DRATPerm.refl _).mono (Nat.zero_le _)⟩
      | node L R _ => have := L.size_pos; have := R.size_pos; simp at hsz; omega
    | node L R _ ihL _ =>
      cases R with
      | leaf _ =>
        intro t hk hlc hsz hv F hFaux hallow_aux hallow_lv hallow_F
        cases t with
        | leaf _ => have := L.size_pos; simp at hsz; omega
        | node Lt Rt p =>
          cases Rt with
          | node _ _ _ => exact hlc.elim
          | leaf r =>
            have hsep := hv.node_sep
            let F' := xor3 Lt.rootLit r (p, true) ++ F
            have hF'aux : ∀ v ∈ Lt.auxVars, v ≠ Lt.rootLit.1 → ∀ cl ∈ F', ∀ l ∈ cl, l.1 ≠ v := by
              intro v hvL hvroot cl hcl l hl
              rcases List.mem_append.1 hcl with h1 | h2
              · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl
                · simpa using hvroot.symm
                · simpa using (hsep.2.2.2.2.2.1 v hvL).2.1.symm
                · simpa using (hsep.2.2.2.2.2.1 v hvL).1.symm
              · exact hFaux v (by simp [hvL])
                  (hsep.2.2.2.2.2.1 v hvL).1 cl h2 l hl
            have haL : Lt.rootLit.1 ∈ allowed :=
              allow_rootLit_of_allow_tree
                (fun q hq => hallow_aux q (by simp [hq]))
                (fun l hl => hallow_lv l (by simp [hl]))
            have har : r.1 ∈ allowed := hallow_lv r (by simp)
            have hap : p ∈ allowed := hallow_aux p (by simp)
            have hallow_F' : ∀ cl ∈ F', ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
              rcases List.mem_append.1 hcl with h1 | h2
              · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl <;> simp [haL, har, hap]
              · exact hallow_F cl h2 l hl
            obtain ⟨L', hLs, hLv, hLroot, hLlv, hLaux, hLder⟩ := ihL Lt
              (by simpa using hk)
              hlc (by simp at hsz; omega) hv.left F' hF'aux
              (fun q hq => hallow_aux q (by simp [hq]))
              (fun l hl => hallow_lv l (by simp [hl])) hallow_F'
            have hperm_aux : List.Perm (ParityTree.node L' (.leaf r) p).auxVars
                (ParityTree.node Lt (.leaf r) p).auxVars := by
              simpa only [ParityTree.auxVars_node, ParityTree.auxVars_leaf, List.append_nil] using
                hLaux.cons p
            have hv' : (ParityTree.node L' (.leaf r) p).Valid := by
              rcases hv with ⟨haux, hlv, hdisj⟩
              refine ⟨hperm_aux.nodup_iff.2 haux,
                by simpa only [ParityTree.leaves_node, hLlv] using hlv,
                fun q hq l hl => hdisj q (hperm_aux.mem_iff.1 hq) l
                  (by simpa [hLlv] using hl)⟩
            have hp_in : List.Perm ((ParityTree.node Lt (.leaf r) p).clauses ++ F)
                (Lt.clauses ++ F') := by
              rw [ParityTree.clauses_node, ParityTree.clauses_leaf, ParityTree.rootLit_leaf]
              simpa only [F', List.append_nil, ← List.append_assoc] using
                (List.perm_append_comm (l₁ := xor3 Lt.rootLit r (p, true))
                  (l₂ := Lt.clauses)).append_right F
            have hp_out : List.Perm (L'.clauses ++ F')
                ((ParityTree.node L' (.leaf r) p).clauses ++ F) := by
              rw [ParityTree.clauses_node, ParityTree.clauses_leaf, ParityTree.rootLit_leaf, hLroot]
              simpa only [F', List.append_nil, ← List.append_assoc] using
                (List.perm_append_comm (l₁ := L'.clauses)
                  (l₂ := xor3 Lt.rootLit r (p, true))).append_right F
            exact ⟨.node L' (.leaf r) p, ⟨hLs, trivial⟩, hv', rfl,
              by simp [hLlv],
              hperm_aux, (hLder.of_perm_left hp_in).of_perm_right hp_out⟩
      | node A B _ =>
        intro t hk hlc hsz hv F hFaux hallow_aux hallow_lv hallow_F
        let target₁ : ParityTree Unit := .node (.node L A ()) B ()
        have hpot : target₁.nonLeftSpine ≤ k := by
          simp only [target₁, ParityTree.nonLeftSpine_node, ParityTree.auxVars_node,
            List.length_cons,
            List.length_append] at hk ⊢
          omega
        have hsz₁ : t.size = target₁.size := by
          simpa only [target₁, ParityTree.size_node, Nat.add_assoc] using hsz
        obtain ⟨t₁, hs₁, hv₁, hroot₁, hlv₁, haux₁, hder₁⟩ :=
          ih target₁ t hpot hlc hsz₁ hv F hFaux hallow_aux hallow_lv hallow_F
        cases t₁ with
        | leaf _ => exact hs₁.elim
        | node LA Bt p =>
          cases LA with
          | leaf _ => exact hs₁.1.elim
          | node Lt At r =>
            obtain ⟨hv₂, hperm₂, hrot⟩ := rotateLeft_dratMinus hv₁
              (fun v hv' hne => hFaux v (haux₁.mem_iff.1 hv') (by rw [← hroot₁]; exact hne))
              (fun v hv' => hallow_aux v (haux₁.mem_iff.1 hv'))
              (fun l hl' => hallow_lv l (hlv₁ ▸ hl')) hallow_F
            refine ⟨.node Lt (.node At Bt r) p, ⟨hs₁.1.1, ⟨hs₁.1.2, hs₁.2⟩⟩, hv₂, hroot₁,
              by simpa only [ParityTree.leaves_node, List.append_assoc] using hlv₁,
              hperm₂.trans haux₁, (hder₁.trans hrot).mono (by omega)⟩

/-- **Top-down leaf swap in DRAT⁻ (`≤ 64 * path.length + 8` steps)**:
swaps the leaf at `path` inside `t` with the top literal `q₁` without changing tree shape,
preserving `t.auxVars` identically. -/
theorem swapAtPath_dratMinus {allowed : Finset V} (t : ParityTree V) {path : List Bool}
    (hpath : t.ValidPath path) (hv : t.Valid) {q₁ q₂ : Literal V} {F : CNF V}
    (hq₁₂ : q₁.1 ≠ q₂.1)
    (hlv_q : ∀ l ∈ t.leaves, l.1 ≠ q₁.1 ∧ l.1 ≠ q₂.1)
    (haux_q : ∀ p ∈ t.auxVars, p ≠ q₁.1 ∧ p ≠ q₂.1 ∧ ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p)
    (hallow_aux : ∀ p ∈ t.auxVars, p ∈ allowed)
    (hallow_lv : ∀ l ∈ t.leaves, l.1 ∈ allowed)
    (hallow_q : q₁.1 ∈ allowed ∧ q₂.1 ∈ allowed)
    (hallow_F : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ∈ allowed) :
    DRATPerm allowed
      (t.treeCNF q₁ q₂ ++ F)
      ((t.setLeaf path q₁).treeCNF (t.getLeaf path q₁) q₂ ++ F)
      (64 * path.length + 8) := by
  induction t generalizing path q₁ q₂ F with
  | leaf l =>
    cases path with
    | cons _ _ => exact hpath.elim
    | nil =>
      simp only [ParityTree.treeCNF_eq, ParityTree.clauses_leaf, ParityTree.rootLit_leaf,
        ParityTree.setLeaf_leaf, ParityTree.getLeaf_leaf, List.append_nil, List.length_nil,
        mul_zero, zero_add]
      exact xor3_perm_dratMinus (List.Perm.swap q₁ l [q₂])
        ⟨hallow_lv l (by simp), hallow_q.1, hallow_q.2⟩ hallow_F
  | node L R p ihL ihR =>
    cases path with
    | nil => exact hpath.elim
    | cons b rest =>
      have hsep := hv.node_sep
      have hp_mem : p ∈ (ParityTree.node L R p).auxVars := by simp
      have hpq₁ : p ≠ q₁.1 := (haux_q p hp_mem).1
      have hpq₂ : p ≠ q₂.1 := (haux_q p hp_mem).2.1
      have hpF : ∀ cl ∈ F, ∀ l ∈ cl, l.1 ≠ p := (haux_q p hp_mem).2.2
      have haL : L.rootLit.1 ∈ allowed :=
        allow_rootLit_of_allow_tree (fun v h => hallow_aux v (by simp [h]))
          (fun l h => hallow_lv l (by simp [h]))
      have haR : R.rootLit.1 ∈ allowed :=
        allow_rootLit_of_allow_tree (fun v h => hallow_aux v (by simp [h]))
          (fun l h => hallow_lv l (by simp [h]))
      have hap : p ∈ allowed := hallow_aux p hp_mem
      have hallow_L : ∀ cl ∈ L.clauses, ∀ l ∈ cl, l.1 ∈ allowed :=
        allow_clauses_of_allow_tree (fun v h => hallow_aux v (by simp [h]))
          (fun l h => hallow_lv l (by simp [h]))
      have hallow_R : ∀ cl ∈ R.clauses, ∀ l ∈ cl, l.1 ∈ allowed :=
        allow_clauses_of_allow_tree (fun v h => hallow_aux v (by simp [h]))
          (fun l h => hallow_lv l (by simp [h]))
      cases b
      · -- Descend into left child `L`.
        let L' := L.setLeaf rest q₁
        let lv := L.getLeaf rest q₁
        have hlv_mem : lv ∈ L.leaves := L.getLeaf_mem_leaves hpath q₁
        have hlv_p : p ≠ lv.1 := hv.2.2 p hp_mem lv (List.mem_append_left _ hlv_mem)
        have ha_lv : lv.1 ∈ allowed := hallow_lv lv (List.mem_append_left _ hlv_mem)
        have hL'_p : p ≠ L'.rootLit.1 := by
          rcases L'.rootLit_mem_leaves_or_aux with h1 | h1
          · rcases L.mem_setLeaf_leaves rest q₁ _ h1 with h2 | h2
            · rw [h2]; exact hpq₁
            · exact hv.2.2 p hp_mem _ (List.mem_append_left _ h2)
          · rw [ParityTree.setLeaf_auxVars] at h1
            exact (hsep.2.2.2.2.2.1 _ h1).1.symm
        have hL'_cl_p : ∀ cl ∈ L'.clauses, ∀ l ∈ cl, l.1 ≠ p := fun cl hcl l hl => by
          rcases L'.mem_clauses_var hcl hl with h1 | ⟨m, hm, heq⟩
          · rw [ParityTree.setLeaf_auxVars] at h1
            exact (hsep.2.2.2.2.2.1 _ h1).1
          · rw [heq]
            rcases L.mem_setLeaf_leaves rest q₁ m hm with rfl | h2
            · exact hpq₁.symm
            · exact (hv.2.2 p hp_mem m (List.mem_append_left _ h2)).symm
        have haL' : L'.rootLit.1 ∈ allowed := by
          rcases L'.rootLit_mem_leaves_or_aux with h1 | h1
          · rcases L.mem_setLeaf_leaves rest q₁ _ h1 with h2 | h2
            · rw [h2]; exact hallow_q.1
            · exact hallow_lv _ (List.mem_append_left _ h2)
          · rw [ParityTree.setLeaf_auxVars] at h1
            exact hallow_aux _ (by simp [h1])
        have hallow_L' : ∀ cl ∈ L'.clauses, ∀ l ∈ cl, l.1 ∈ allowed :=
          allow_clauses_of_allow_tree (t := L')
            (fun v (h : v ∈ L'.auxVars) => by
              rw [ParityTree.setLeaf_auxVars] at h
              exact hallow_aux v (by simp [h]))
            (fun l hl => (L.mem_setLeaf_leaves rest q₁ l hl).elim
              (fun h => h ▸ hallow_q.1) (fun h => hallow_lv l (List.mem_append_left _ h)))
        -- Step 1 (32 steps): switch `p` to push `q₁` down to `L` and park `R.rootLit` with `q₂`.
        have hperm1 : List.Perm [q₂, L.rootLit, R.rootLit, q₁] [q₂, L.rootLit, q₁, R.rootLit] :=
          List.Perm.cons q₂ (List.Perm.cons L.rootLit (List.Perm.swap _ _ _))
        have hrest1_p : ∀ cl ∈ L.clauses ++ R.clauses ++ F, ∀ l ∈ cl, l.1 ≠ p :=
          fun cl hcl l hl => by
            simp only [List.mem_append] at hcl
            rcases hcl with (h | h) | h
            · exact hsep.2.2.2.1 cl h l hl
            · exact hsep.2.2.2.2.1 cl h l hl
            · exact hpF cl h l hl
        have hrest1_a : ∀ cl ∈ L.clauses ++ R.clauses ++ F, ∀ l ∈ cl, l.1 ∈ allowed :=
          fun cl hcl l hl => by
            simp only [List.mem_append] at hcl
            rcases hcl with (h | h) | h
            · exact hallow_L cl h l hl
            · exact hallow_R cl h l hl
            · exact hallow_F cl h l hl
        have hs1 := switching_dratPerm (allowed := allowed) (F := L.clauses ++ R.clauses ++ F)
          (p := p) (p' := p) hperm1 hsep.1 hsep.2.1 hpq₁ hpq₂ hsep.1 hpq₁ hsep.2.1 hpq₂
          hrest1_p hrest1_p ⟨haL, haR, hallow_q.1, hallow_q.2, hap, hap⟩ hrest1_a
        -- Step 2 (`64 * rest.length + 8` steps): recursive `swapAtPath` on `L`.
        let F' := xor3 (p, true) R.rootLit q₂ ++ R.clauses ++ F
        have hF'_aux : ∀ v ∈ L.auxVars, v ≠ q₁.1 ∧ v ≠ p ∧ ∀ cl ∈ F', ∀ l ∈ cl, l.1 ≠ v := by
          intro v hvL
          have h1 := haux_q v (by simp [hvL])
          have h2 := hsep.2.2.2.2.2.1 v hvL
          refine ⟨h1.1, h2.1, fun cl hcl l hl => ?_⟩
          simp only [F', List.mem_append] at hcl
          rcases hcl with (h | h) | h
          · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · simpa using h2.1.symm
            · simpa using h2.2.1.symm
            · simpa using h1.2.1.symm
          · exact h2.2.2 cl h l hl
          · exact h1.2.2 cl h l hl
        have hallow_F' : ∀ cl ∈ F', ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
          simp only [F', List.mem_append] at hcl
          rcases hcl with (h | h) | h
          · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> simp [hap, haR, hallow_q.2]
          · exact hallow_R cl h l hl
          · exact hallow_F cl h l hl
        have hs2 := ihL hpath hv.left (q₁ := q₁) (q₂ := (p, true)) (F := F') hpq₁.symm
          (fun l hl => ⟨(hlv_q l (List.mem_append_left _ hl)).1,
            (hv.2.2 p hp_mem l (List.mem_append_left _ hl)).symm⟩)
          hF'_aux
          (fun v h => hallow_aux v (by simp [h]))
          (fun l h => hallow_lv l (List.mem_append_left _ h))
          ⟨hallow_q.1, hap⟩ hallow_F'
        -- Step 3 (32 steps): switch `p` back to restore `(node L' R p, lv, q₂)`.
        have hperm3 : List.Perm [q₂, L'.rootLit, lv, R.rootLit] [q₂, L'.rootLit, R.rootLit, lv] :=
          List.Perm.cons q₂ (List.Perm.cons L'.rootLit (List.Perm.swap _ _ _))
        have hrest3_p : ∀ cl ∈ L'.clauses ++ R.clauses ++ F, ∀ l ∈ cl, l.1 ≠ p :=
          fun cl hcl l hl => by
            simp only [List.mem_append] at hcl
            rcases hcl with (h | h) | h
            · exact hL'_cl_p cl h l hl
            · exact hsep.2.2.2.2.1 cl h l hl
            · exact hpF cl h l hl
        have hrest3_a : ∀ cl ∈ L'.clauses ++ R.clauses ++ F, ∀ l ∈ cl, l.1 ∈ allowed :=
          fun cl hcl l hl => by
            simp only [List.mem_append] at hcl
            rcases hcl with (h | h) | h
            · exact hallow_L' cl h l hl
            · exact hallow_R cl h l hl
            · exact hallow_F cl h l hl
        have hs3 := switching_dratPerm (allowed := allowed) (F := L'.clauses ++ R.clauses ++ F)
          (p := p) (p' := p) hperm3 hL'_p hlv_p hsep.2.1 hpq₂ hL'_p hsep.2.1 hlv_p hpq₂
          hrest3_p hrest3_p ⟨haL', ha_lv, haR, hallow_q.2, hap, hap⟩ hrest3_a
        -- Stitch the 3 steps via list permutations.
        have hp_in : List.Perm ((ParityTree.node L R p).treeCNF q₁ q₂ ++ F)
            (xor3 L.rootLit R.rootLit (p, true) ++ xor3 (p, true) q₁ q₂ ++
              (L.clauses ++ R.clauses ++ F)) := by
          rw [ParityTree.treeCNF_eq, ParityTree.clauses_node, ParityTree.rootLit_node]
          simpa only [List.append_assoc] using
            (List.perm_append_comm (l₁ := xor3 (p, true) q₁ q₂)
              (l₂ := xor3 L.rootLit R.rootLit (p, true))).append_right
              (L.clauses ++ R.clauses ++ F)
        have hp_12 : List.Perm
            (xor3 L.rootLit q₁ (p, true) ++ xor3 (p, true) R.rootLit q₂ ++
              (L.clauses ++ R.clauses ++ F))
            (L.treeCNF q₁ (p, true) ++ F') := by
          simp only [ParityTree.treeCNF_eq, F', List.append_assoc]
          refine List.Perm.append_left _ ?_
          rw [← List.append_assoc (xor3 (p, true) R.rootLit q₂), ← List.append_assoc L.clauses]
          exact List.perm_append_comm.append_right _
        have hp_23 : List.Perm (L'.treeCNF lv (p, true) ++ F')
            (xor3 L'.rootLit lv (p, true) ++ xor3 (p, true) R.rootLit q₂ ++
              (L'.clauses ++ R.clauses ++ F)) := by
          simp only [ParityTree.treeCNF_eq, F', List.append_assoc]
          refine List.Perm.append_left _ ?_
          rw [← List.append_assoc L'.clauses, ← List.append_assoc (xor3 (p, true) R.rootLit q₂)]
          exact List.perm_append_comm.append_right _
        have hp_out : List.Perm
            (xor3 L'.rootLit R.rootLit (p, true) ++ xor3 (p, true) lv q₂ ++
              (L'.clauses ++ R.clauses ++ F))
            ((ParityTree.node L' R p).treeCNF lv q₂ ++ F) := by
          rw [ParityTree.treeCNF_eq, ParityTree.clauses_node, ParityTree.rootLit_node]
          simpa only [List.append_assoc] using
            (List.perm_append_comm (l₁ := xor3 L'.rootLit R.rootLit (p, true))
              (l₂ := xor3 (p, true) lv q₂)).append_right (L'.clauses ++ R.clauses ++ F)
        have htot := (((hs1.of_perm_left hp_in).of_perm_right hp_12).trans
          (hs2.of_perm_right hp_23)).trans (hs3.of_perm_right hp_out)
        simpa only [ParityTree.setLeaf_node_false, ParityTree.getLeaf_node_false,
          List.length_cons] using
          htot.mono (by omega)
      · -- Descend into right child `R` (symmetric).
        let R' := R.setLeaf rest q₁
        let lv := R.getLeaf rest q₁
        have hlv_mem : lv ∈ R.leaves := R.getLeaf_mem_leaves hpath q₁
        have hlv_p : p ≠ lv.1 := hv.2.2 p hp_mem lv (List.mem_append_right _ hlv_mem)
        have ha_lv : lv.1 ∈ allowed := hallow_lv lv (List.mem_append_right _ hlv_mem)
        have hR'_p : p ≠ R'.rootLit.1 := by
          rcases R'.rootLit_mem_leaves_or_aux with h1 | h1
          · rcases R.mem_setLeaf_leaves rest q₁ _ h1 with h2 | h2
            · rw [h2]; exact hpq₁
            · exact hv.2.2 p hp_mem _ (List.mem_append_right _ h2)
          · rw [ParityTree.setLeaf_auxVars] at h1
            exact (hsep.2.2.2.2.2.2 _ h1).1.symm
        have hR'_cl_p : ∀ cl ∈ R'.clauses, ∀ l ∈ cl, l.1 ≠ p := fun cl hcl l hl => by
          rcases R'.mem_clauses_var hcl hl with h1 | ⟨m, hm, heq⟩
          · rw [ParityTree.setLeaf_auxVars] at h1
            exact (hsep.2.2.2.2.2.2 _ h1).1
          · rw [heq]
            rcases R.mem_setLeaf_leaves rest q₁ m hm with rfl | h2
            · exact hpq₁.symm
            · exact (hv.2.2 p hp_mem m (List.mem_append_right _ h2)).symm
        have haR' : R'.rootLit.1 ∈ allowed := by
          rcases R'.rootLit_mem_leaves_or_aux with h1 | h1
          · rcases R.mem_setLeaf_leaves rest q₁ _ h1 with h2 | h2
            · rw [h2]; exact hallow_q.1
            · exact hallow_lv _ (List.mem_append_right _ h2)
          · rw [ParityTree.setLeaf_auxVars] at h1
            exact hallow_aux _ (by simp [h1])
        have hallow_R' : ∀ cl ∈ R'.clauses, ∀ l ∈ cl, l.1 ∈ allowed :=
          allow_clauses_of_allow_tree (t := R')
            (fun v (h : v ∈ R'.auxVars) => by
              rw [ParityTree.setLeaf_auxVars] at h
              exact hallow_aux v (by simp [h]))
            (fun l hl => (R.mem_setLeaf_leaves rest q₁ l hl).elim
              (fun h => h ▸ hallow_q.1) (fun h => hallow_lv l (List.mem_append_right _ h)))
        have hperm1 : List.Perm [q₂, L.rootLit, R.rootLit, q₁] [q₂, R.rootLit, q₁, L.rootLit] :=
          List.Perm.cons q₂ ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
        have hrest1_p : ∀ cl ∈ L.clauses ++ R.clauses ++ F, ∀ l ∈ cl, l.1 ≠ p :=
          fun cl hcl l hl => by
            simp only [List.mem_append] at hcl
            rcases hcl with (h | h) | h
            · exact hsep.2.2.2.1 cl h l hl
            · exact hsep.2.2.2.2.1 cl h l hl
            · exact hpF cl h l hl
        have hrest1_a : ∀ cl ∈ L.clauses ++ R.clauses ++ F, ∀ l ∈ cl, l.1 ∈ allowed :=
          fun cl hcl l hl => by
            simp only [List.mem_append] at hcl
            rcases hcl with (h | h) | h
            · exact hallow_L cl h l hl
            · exact hallow_R cl h l hl
            · exact hallow_F cl h l hl
        have hs1 := switching_dratPerm (allowed := allowed) (F := L.clauses ++ R.clauses ++ F)
          (p := p) (p' := p) hperm1 hsep.1 hsep.2.1 hpq₁ hpq₂ hsep.2.1 hpq₁ hsep.1 hpq₂
          hrest1_p hrest1_p ⟨haL, haR, hallow_q.1, hallow_q.2, hap, hap⟩ hrest1_a
        let F' := xor3 (p, true) L.rootLit q₂ ++ L.clauses ++ F
        have hF'_aux : ∀ v ∈ R.auxVars, v ≠ q₁.1 ∧ v ≠ p ∧ ∀ cl ∈ F', ∀ l ∈ cl, l.1 ≠ v := by
          intro v hvR
          have h1 := haux_q v (by simp [hvR])
          have h2 := hsep.2.2.2.2.2.2 v hvR
          refine ⟨h1.1, h2.1, fun cl hcl l hl => ?_⟩
          simp only [F', List.mem_append] at hcl
          rcases hcl with (h | h) | h
          · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · simpa using h2.1.symm
            · simpa using h2.2.1.symm
            · simpa using h1.2.1.symm
          · exact h2.2.2 cl h l hl
          · exact h1.2.2 cl h l hl
        have hallow_F' : ∀ cl ∈ F', ∀ l ∈ cl, l.1 ∈ allowed := fun cl hcl l hl => by
          simp only [F', List.mem_append] at hcl
          rcases hcl with (h | h) | h
          · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> simp [hap, haL, hallow_q.2]
          · exact hallow_L cl h l hl
          · exact hallow_F cl h l hl
        have hs2 := ihR hpath hv.right (q₁ := q₁) (q₂ := (p, true)) (F := F') hpq₁.symm
          (fun l hl => ⟨(hlv_q l (List.mem_append_right _ hl)).1,
            (hv.2.2 p hp_mem l (List.mem_append_right _ hl)).symm⟩)
          hF'_aux
          (fun v h => hallow_aux v (by simp [h]))
          (fun l h => hallow_lv l (List.mem_append_right _ h))
          ⟨hallow_q.1, hap⟩ hallow_F'
        have hperm3 : List.Perm [q₂, R'.rootLit, lv, L.rootLit] [q₂, L.rootLit, R'.rootLit, lv] :=
          List.Perm.cons q₂ ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
        have hrest3_p : ∀ cl ∈ L.clauses ++ R'.clauses ++ F, ∀ l ∈ cl, l.1 ≠ p :=
          fun cl hcl l hl => by
            simp only [List.mem_append] at hcl
            rcases hcl with (h | h) | h
            · exact hsep.2.2.2.1 cl h l hl
            · exact hR'_cl_p cl h l hl
            · exact hpF cl h l hl
        have hrest3_a : ∀ cl ∈ L.clauses ++ R'.clauses ++ F, ∀ l ∈ cl, l.1 ∈ allowed :=
          fun cl hcl l hl => by
            simp only [List.mem_append] at hcl
            rcases hcl with (h | h) | h
            · exact hallow_L cl h l hl
            · exact hallow_R' cl h l hl
            · exact hallow_F cl h l hl
        have hs3 := switching_dratPerm (allowed := allowed) (F := L.clauses ++ R'.clauses ++ F)
          (p := p) (p' := p) hperm3 hR'_p hlv_p hsep.1 hpq₂ hsep.1 hR'_p hlv_p hpq₂
          hrest3_p hrest3_p ⟨haR', ha_lv, haL, hallow_q.2, hap, hap⟩ hrest3_a
        have hp_in : List.Perm ((ParityTree.node L R p).treeCNF q₁ q₂ ++ F)
            (xor3 L.rootLit R.rootLit (p, true) ++ xor3 (p, true) q₁ q₂ ++
              (L.clauses ++ R.clauses ++ F)) := by
          rw [ParityTree.treeCNF_eq, ParityTree.clauses_node, ParityTree.rootLit_node]
          simpa only [List.append_assoc] using
            (List.perm_append_comm (l₁ := xor3 (p, true) q₁ q₂)
              (l₂ := xor3 L.rootLit R.rootLit (p, true))).append_right
              (L.clauses ++ R.clauses ++ F)
        have hp_12 : List.Perm
            (xor3 R.rootLit q₁ (p, true) ++ xor3 (p, true) L.rootLit q₂ ++
              (L.clauses ++ R.clauses ++ F))
            (R.treeCNF q₁ (p, true) ++ F') := by
          simp only [ParityTree.treeCNF_eq, F', List.append_assoc]
          refine List.Perm.append_left _ ?_
          have h1 : List.Perm (xor3 (p, true) L.rootLit q₂ ++ (L.clauses ++ (R.clauses ++ F)))
              (R.clauses ++ (xor3 (p, true) L.rootLit q₂ ++ (L.clauses ++ F))) := by
            have h2 : List.Perm ((xor3 (p, true) L.rootLit q₂ ++ L.clauses) ++ R.clauses)
                (R.clauses ++ (xor3 (p, true) L.rootLit q₂ ++ L.clauses)) := List.perm_append_comm
            simpa only [List.append_assoc] using h2.append_right F
          exact h1
        have hp_23 : List.Perm (R'.treeCNF lv (p, true) ++ F')
            (xor3 R'.rootLit lv (p, true) ++ xor3 (p, true) L.rootLit q₂ ++
              (L.clauses ++ R'.clauses ++ F)) := by
          simp only [ParityTree.treeCNF_eq, F', List.append_assoc]
          refine List.Perm.append_left _ ?_
          have h2 : List.Perm (R'.clauses ++ (xor3 (p, true) L.rootLit q₂ ++ L.clauses))
              ((xor3 (p, true) L.rootLit q₂ ++ L.clauses) ++ R'.clauses) := List.perm_append_comm
          simpa only [List.append_assoc] using h2.append_right F
        have hp_out : List.Perm
            (xor3 L.rootLit R'.rootLit (p, true) ++ xor3 (p, true) lv q₂ ++
              (L.clauses ++ R'.clauses ++ F))
            ((ParityTree.node L R' p).treeCNF lv q₂ ++ F) := by
          rw [ParityTree.treeCNF_eq, ParityTree.clauses_node, ParityTree.rootLit_node]
          simpa only [List.append_assoc] using
            (List.perm_append_comm (l₁ := xor3 L.rootLit R'.rootLit (p, true))
              (l₂ := xor3 (p, true) lv q₂)).append_right (L.clauses ++ R'.clauses ++ F)
        have htot := (((hs1.of_perm_left hp_in).of_perm_right hp_12).trans
          (hs2.of_perm_right hp_23)).trans (hs3.of_perm_right hp_out)
        simpa only [ParityTree.setLeaf_node_true, ParityTree.getLeaf_node_true,
          List.length_cons] using
          htot.mono (by omega)


end DRATReordering

end Papers.arxiv_2402_00542
