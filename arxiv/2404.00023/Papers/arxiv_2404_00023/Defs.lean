module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo A. Fernandez-Alcober, Matteo
   Pintonello, "Conciseness on normal subgroups and new concise words from outer commutator
   words", arXiv:2404.00023, https://arxiv.org/abs/2404.00023. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.VerbalConciseness.ExtendedWord
public import PaperLib.GroupTheory.VerbalConciseness.OuterCommutatorHeight

import PaperLib.GroupTheory.Commutator.ThreeSubgroups

/-!
# Definitions, Linearity Lifting, and Base Linear Series

This module sets up the slot-evaluation and linearity-modulo-normal-subgroup machinery (`[Fe-Pi]`,
§2), outer commutator term combinators, the group-independent `LinearSeriesRecipe` and
`LinearSeriesWitness` structures for `arXiv:2404.00023` Theorem 1.1,
and the base cases of height `0` and height `1` (`[Fe-Pi]`, Theorem 2.9).

## Main declarations

* **Tree height & term combinators**:
  `Papers.arxiv_2404_00023.height_eq_zero_iff`,
  `Papers.arxiv_2404_00023.height_eq_one_iff`,
  `Papers.arxiv_2404_00023.exists_tree_equiv_of_isOuterCommutatorOn_univ`,
  `Papers.arxiv_2404_00023.projTerm`, `Papers.arxiv_2404_00023.treeTerm`,
  `Papers.arxiv_2404_00023.liftLeftTerm`, `Papers.arxiv_2404_00023.liftRightTerm`.
* **Slot evaluation & linearity modulo normal subgroups**:
  `Papers.arxiv_2404_00023.slotSubgroup`, `Papers.arxiv_2404_00023.slotVal`,
  `Papers.arxiv_2404_00023.evalAtSlot`, `Papers.arxiv_2404_00023.IsLinearAtSlotMod`,
  `Papers.arxiv_2404_00023.zpow_eval_eq_evalAtSlot_zpow_mod`.
* **Linearity lifting lemmas**:
  `Papers.arxiv_2404_00023.IsLinearAtSlotMod.comm_base_right`,
  `Papers.arxiv_2404_00023.IsLinearAtSlotMod.wrapLeft`,
  `Papers.arxiv_2404_00023.IsLinearAtSlotMod.comm_base_left`,
  `Papers.arxiv_2404_00023.isLinearAtSlotMod_bottom`.
* **Linear series structures & base cases**:
  `Papers.arxiv_2404_00023.LinearStepRecipe`, `Papers.arxiv_2404_00023.LinearSeriesRecipe`,
  `Papers.arxiv_2404_00023.LinearSeriesWitness`,
  `Papers.arxiv_2404_00023.recipeZero`, `Papers.arxiv_2404_00023.witnessZero`,
  `Papers.arxiv_2404_00023.recipeOne`, `Papers.arxiv_2404_00023.witnessOne`.
* **Arity & auxiliary-count positivity helpers**:
  `zero_lt_auxCount_bottom`, `zero_lt_arity_leaf`,
  `zero_lt_arity_comm_leaf_leaf`, `one_lt_arity_comm_leaf_leaf`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2404_00023

open Group

/-! ### 1. Tree Height Equivalences and Term Combinators -/

/-- An outer commutator tree has height `0` iff it is `.leaf`. -/
theorem height_eq_zero_iff {t : OuterCommutatorTree} :
    t.height = 0 ↔ t = .leaf := by
  cases t with
  | leaf => simp
  | comm l r =>
    rw [OuterCommutatorTree.height_comm]
    constructor
    · intro h; omega
    · intro h; cases h

/-- An outer commutator tree has height `1` iff it is `.comm .leaf .leaf`. -/
theorem height_eq_one_iff {t : OuterCommutatorTree} :
    t.height = 1 ↔ t = .comm .leaf .leaf := by
  cases t with
  | leaf => simp
  | comm l r =>
    rw [OuterCommutatorTree.height_comm]
    constructor
    · intro h
      have hl : l.height = 0 := by omega
      have hr : r.height = 0 := by omega
      rw [height_eq_zero_iff] at hl hr
      subst hl hr
      rfl
    · rintro h
      cases h
      simp

/-- Any outer commutator word on `Set.univ : Set (Fin r)` arises from a unique-shape tree
together with a bijection `Fin t.arity ≃ Fin r`. -/
theorem exists_tree_equiv_of_isOuterCommutatorOn_univ {r : ℕ} {w : FreeGroup (Fin r)}
    (hw : FreeGroup.IsOuterCommutatorOn Set.univ w) :
    ∃ (t : OuterCommutatorTree) (e : Fin t.arity ≃ Fin r),
      t.toFreeGroupIn e = w ∧ t.height = FreeGroup.ocwHeight w := by
  obtain ⟨t, ι, hrange, htw⟩ := FreeGroup.exists_outerCommutatorTree_of_isOuterCommutatorOn hw
  have hsurj : Function.Surjective ι := fun b ↦ Set.mem_range.mp (hrange ▸ Set.mem_univ b)
  let e : Fin t.arity ≃ Fin r := Equiv.ofBijective ι ⟨ι.injective, hsurj⟩
  have he : (e : Fin t.arity → Fin r) = ι := rfl
  refine ⟨t, e, ?_, ?_⟩
  · simpa [he] using htw
  · rw [← htw, FreeGroup.ocwHeight_toFreeGroupIn]

/-- Evaluation of `t.toFreeGroup` on `x` lies in `t.evalSubgroup N` whenever `∀ i, x i ∈ N i`. -/
theorem evalWord_toFreeGroup_mem_evalSubgroup {G : Type*} [Group G] :
    ∀ (t : OuterCommutatorTree) {N : Fin t.arity → Subgroup G} {x : Fin t.arity → G},
      (∀ i, x i ∈ N i) → FreeGroup.evalWord t.toFreeGroup x ∈ t.evalSubgroup N
  | .leaf, _, _, hx => by
    rw [OuterCommutatorTree.toFreeGroup_leaf, FreeGroup.evalWord_of,
      OuterCommutatorTree.evalSubgroup_leaf]
    exact hx 0
  | .comm l r, N, x, hx => by
    rw [OuterCommutatorTree.evalWord_toFreeGroup_comm, OuterCommutatorTree.evalSubgroup_comm]
    exact Subgroup.commutator_mem_commutator
      (evalWord_toFreeGroup_mem_evalSubgroup l fun j ↦ hx (Fin.castAdd r.arity j))
      (evalWord_toFreeGroup_mem_evalSubgroup r fun k ↦ hx (Fin.natAdd l.arity k))

/-- Single-variable projection term `x_i` in `r` ambient variables. -/
@[expose] def projTerm (r : ℕ) (i : Fin r) : OuterCommutatorTerm r where
  tree := .leaf
  vars := fun _ ↦ i

@[simp] theorem projTerm_tree (r : ℕ) (i : Fin r) : (projTerm r i).tree = .leaf := rfl
@[simp] theorem projTerm_vars (r : ℕ) (i : Fin r) : (projTerm r i).vars = fun _ ↦ i := rfl

@[simp] theorem projTerm_evalSubgroup {r : ℕ} {G : Type*} [Group G] (i : Fin r)
    (N : Fin r → Subgroup G) : (projTerm r i).evalSubgroup N = N i :=
  OuterCommutatorTree.evalSubgroup_leaf _

@[simp] theorem projTerm_evalSet {r : ℕ} {G : Type*} [Group G] (i : Fin r)
    (S : Fin r → Set G) : (projTerm r i).evalSet S = S i :=
  OuterCommutatorTree.evalSet_leaf _

/-- Ambient identity term evaluating `t` directly on `Fin t.arity`. -/
@[expose] def treeTerm (t : OuterCommutatorTree) : OuterCommutatorTerm t.arity where
  tree := t
  vars := id

@[simp] theorem treeTerm_tree (t : OuterCommutatorTree) : (treeTerm t).tree = t := rfl
@[simp] theorem treeTerm_vars (t : OuterCommutatorTree) : (treeTerm t).vars = id := rfl

@[simp] theorem treeTerm_evalSubgroup {G : Type*} [Group G] (t : OuterCommutatorTree)
    (N : Fin t.arity → Subgroup G) : (treeTerm t).evalSubgroup N = t.evalSubgroup N :=
  rfl

@[simp] theorem treeTerm_evalSet {G : Type*} [Group G] (t : OuterCommutatorTree)
    (S : Fin t.arity → Set G) : (treeTerm t).evalSet S = t.evalSet S :=
  rfl

/-- Lift an outer commutator term from the left subtree of `.comm tl tr` to the whole tree. -/
@[expose] def liftLeftTerm (tl tr : OuterCommutatorTree) (w : OuterCommutatorTerm tl.arity) :
    OuterCommutatorTerm (OuterCommutatorTree.comm tl tr).arity where
  tree := w.tree
  vars := fun j ↦ Fin.castAdd tr.arity (w.vars j)

@[simp] theorem liftLeftTerm_tree (tl tr : OuterCommutatorTree)
    (w : OuterCommutatorTerm tl.arity) : (liftLeftTerm tl tr w).tree = w.tree :=
  rfl

@[simp] theorem liftLeftTerm_vars (tl tr : OuterCommutatorTree)
    (w : OuterCommutatorTerm tl.arity) (j : Fin w.tree.arity) :
    (liftLeftTerm tl tr w).vars j = Fin.castAdd tr.arity (w.vars j) :=
  rfl

@[simp] theorem liftLeftTerm_evalSubgroup {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    (w : OuterCommutatorTerm tl.arity)
    (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G) :
    (liftLeftTerm tl tr w).evalSubgroup N =
      w.evalSubgroup (fun i ↦ N (Fin.castAdd tr.arity i)) :=
  rfl

@[simp] theorem liftLeftTerm_evalSet {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    (w : OuterCommutatorTerm tl.arity)
    (S : Fin (OuterCommutatorTree.comm tl tr).arity → Set G) :
    (liftLeftTerm tl tr w).evalSet S =
      w.evalSet (fun i ↦ S (Fin.castAdd tr.arity i)) :=
  rfl

/-- Lift an outer commutator term from the right subtree of `.comm tl tr` to the whole tree. -/
@[expose] def liftRightTerm (tl tr : OuterCommutatorTree) (w : OuterCommutatorTerm tr.arity) :
    OuterCommutatorTerm (OuterCommutatorTree.comm tl tr).arity where
  tree := w.tree
  vars := fun j ↦ Fin.natAdd tl.arity (w.vars j)

@[simp] theorem liftRightTerm_tree (tl tr : OuterCommutatorTree)
    (w : OuterCommutatorTerm tr.arity) : (liftRightTerm tl tr w).tree = w.tree :=
  rfl

@[simp] theorem liftRightTerm_vars (tl tr : OuterCommutatorTree)
    (w : OuterCommutatorTerm tr.arity) (j : Fin w.tree.arity) :
    (liftRightTerm tl tr w).vars j = Fin.natAdd tl.arity (w.vars j) :=
  rfl

@[simp] theorem liftRightTerm_evalSubgroup {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    (w : OuterCommutatorTerm tr.arity)
    (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G) :
    (liftRightTerm tl tr w).evalSubgroup N =
      w.evalSubgroup (fun k ↦ N (Fin.natAdd tl.arity k)) :=
  rfl

@[simp] theorem liftRightTerm_evalSet {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    (w : OuterCommutatorTerm tr.arity)
    (S : Fin (OuterCommutatorTree.comm tl tr).arity → Set G) :
    (liftRightTerm tl tr w).evalSet S =
      w.evalSet (fun k ↦ S (Fin.natAdd tl.arity k)) :=
  rfl

/-! ### 2. Slot Evaluation and Linearity Modulo Normal Subgroups -/

section Linearity

/-- Subgroup assigned to a primary or auxiliary slot of an `ExtendedWord t`. -/
@[expose] def slotSubgroup {G : Type*} [Group G] {t : OuterCommutatorTree} {v : ExtendedWord t}
    (NX : Fin t.arity → Subgroup G) (NY : Fin v.auxCount → Subgroup G)
    (slot : Fin t.arity ⊕ Fin v.auxCount) : Subgroup G :=
  Sum.elim NX NY slot

@[simp] theorem slotSubgroup_inl {G : Type*} [Group G] {t : OuterCommutatorTree}
    {v : ExtendedWord t} (NX : Fin t.arity → Subgroup G) (NY : Fin v.auxCount → Subgroup G)
    (i : Fin t.arity) : slotSubgroup NX NY (.inl i) = NX i :=
  rfl

@[simp] theorem slotSubgroup_inr {G : Type*} [Group G] {t : OuterCommutatorTree}
    {v : ExtendedWord t} (NX : Fin t.arity → Subgroup G) (NY : Fin v.auxCount → Subgroup G)
    (j : Fin v.auxCount) : slotSubgroup NX NY (.inr j) = NY j :=
  rfl

/-- Value of `(x, y)` at `slot : Fin t.arity ⊕ Fin v.auxCount`. -/
@[expose] def slotVal {G : Type*} {n m : ℕ} (x : Fin n → G) (y : Fin m → G)
    (slot : Fin n ⊕ Fin m) : G :=
  Sum.elim x y slot

@[simp] theorem slotVal_inl {G : Type*} {n m : ℕ} (x : Fin n → G) (y : Fin m → G) (i : Fin n) :
    slotVal x y (.inl i) = x i :=
  rfl

@[simp] theorem slotVal_inr {G : Type*} {n m : ℕ} (x : Fin n → G) (y : Fin m → G) (j : Fin m) :
    slotVal x y (.inr j) = y j :=
  rfl

theorem slotVal_mem_slotSubgroup {G : Type*} [Group G] {t : OuterCommutatorTree}
    {v : ExtendedWord t} {NX : Fin t.arity → Subgroup G} {NY : Fin v.auxCount → Subgroup G}
    {x : Fin t.arity → G} {y : Fin v.auxCount → G}
    (hx : ∀ i, x i ∈ NX i) (hy : ∀ j, y j ∈ NY j) (slot : Fin t.arity ⊕ Fin v.auxCount) :
    slotVal x y slot ∈ slotSubgroup NX NY slot := by
  cases slot with
  | inl i => exact hx i
  | inr j => exact hy j

/-- Single-variable evaluation of `v : ExtendedWord t` at `slot`, keeping the other coordinates
of `(x, y)` fixed and replacing `slot` by `g : G`. -/
@[expose] def evalAtSlot {G : Type*} [Group G] {t : OuterCommutatorTree} (v : ExtendedWord t)
    (slot : Fin t.arity ⊕ Fin v.auxCount) (x : Fin t.arity → G) (y : Fin v.auxCount → G)
    (g : G) : G :=
  match slot with
  | .inl i => v.eval (Function.update x i g) y
  | .inr j => v.eval x (Function.update y j g)

@[simp] theorem evalAtSlot_inl {G : Type*} [Group G] {t : OuterCommutatorTree}
    (v : ExtendedWord t) (i : Fin t.arity) (x : Fin t.arity → G) (y : Fin v.auxCount → G)
    (g : G) : evalAtSlot v (.inl i) x y g = v.eval (Function.update x i g) y :=
  rfl

@[simp] theorem evalAtSlot_inr {G : Type*} [Group G] {t : OuterCommutatorTree}
    (v : ExtendedWord t) (j : Fin v.auxCount) (x : Fin t.arity → G) (y : Fin v.auxCount → G)
    (g : G) : evalAtSlot v (.inr j) x y g = v.eval x (Function.update y j g) :=
  rfl

theorem evalAtSlot_slotVal {G : Type*} [Group G] {t : OuterCommutatorTree} (v : ExtendedWord t)
    (slot : Fin t.arity ⊕ Fin v.auxCount) (x : Fin t.arity → G) (y : Fin v.auxCount → G) :
    evalAtSlot v slot x y (slotVal x y slot) = v.eval x y := by
  cases slot with
  | inl i => simp [Function.update_eq_self]
  | inr j => simp [Function.update_eq_self]

theorem evalAtSlot_mem_evalSet {G : Type*} [Group G] {t : OuterCommutatorTree}
    (v : ExtendedWord t) {slot : Fin t.arity ⊕ Fin v.auxCount}
    {SX : Fin t.arity → Set G} {SY : Fin v.auxCount → Set G}
    {x : Fin t.arity → G} {y : Fin v.auxCount → G}
    (hx : ∀ i, x i ∈ SX i) (hy : ∀ j, y j ∈ SY j) {g : G}
    (hg : g ∈ Sum.elim SX SY slot) :
    evalAtSlot v slot x y g ∈ v.evalSet SX SY := by
  classical
  cases slot with
  | inl i =>
    dsimp only [evalAtSlot_inl]
    refine ExtendedWord.eval_mem_evalSet v (fun k ↦ ?_) hy
    rcases eq_or_ne k i with rfl | hki
    · simpa using hg
    · simp [Function.update_of_ne hki, hx k]
  | inr j =>
    dsimp only [evalAtSlot_inr]
    refine ExtendedWord.eval_mem_evalSet v hx (fun k ↦ ?_)
    rcases eq_or_ne k j with rfl | hkj
    · simpa using hg
    · simp [Function.update_of_ne hkj, hy k]

theorem evalAtSlot_mem_evalSubgroup {G : Type*} [Group G] {t : OuterCommutatorTree}
    (v : ExtendedWord t) {slot : Fin t.arity ⊕ Fin v.auxCount}
    {NX : Fin t.arity → Subgroup G} {NY : Fin v.auxCount → Subgroup G}
    (hNX : ∀ i, (NX i).Normal) (hNY : ∀ j, (NY j).Normal)
    {x : Fin t.arity → G} {y : Fin v.auxCount → G}
    (hx : ∀ i, x i ∈ NX i) (hy : ∀ j, y j ∈ NY j) {g : G}
    (hg : g ∈ slotSubgroup NX NY slot) :
    evalAtSlot v slot x y g ∈ v.evalSubgroup NX NY := by
  rw [ExtendedWord.evalSubgroup_eq_closure_evalSet v NX NY hNX hNY]
  refine Subgroup.subset_closure ?_
  have hg' : g ∈ Sum.elim (fun i ↦ (NX i : Set G)) (fun j ↦ (NY j : Set G)) slot := by
    cases slot <;> exact hg
  exact evalAtSlot_mem_evalSet v hx hy hg'

/-- `v` is linear in component `slot` of `(NX, NY)` modulo the normal subgroup `K`: fixing any
coordinates in `(NX, NY)` away from `slot`, the single-variable evaluation `a ↦ v(..., a, ...) K`
is a group homomorphism from `slotSubgroup NX NY slot` to `G ⧸ K`. -/
@[expose] def IsLinearAtSlotMod {G : Type*} [Group G] {t : OuterCommutatorTree}
    (v : ExtendedWord t) (slot : Fin t.arity ⊕ Fin v.auxCount)
    (NX : Fin t.arity → Subgroup G) (NY : Fin v.auxCount → Subgroup G)
    (K : Subgroup G) [K.Normal] : Prop :=
  ∀ (x : Fin t.arity → G) (y : Fin v.auxCount → G),
    (∀ i, x i ∈ NX i) → (∀ j, y j ∈ NY j) →
    ∀ a b : G, a ∈ slotSubgroup NX NY slot → b ∈ slotSubgroup NX NY slot →
      QuotientGroup.mk (s := K) (evalAtSlot v slot x y (a * b)) =
        QuotientGroup.mk (s := K) (evalAtSlot v slot x y a) *
          QuotientGroup.mk (s := K) (evalAtSlot v slot x y b)

/-- Characterization of `IsLinearAtSlotMod`. -/
theorem isLinearAtSlotMod_iff {G : Type*} [Group G] {t : OuterCommutatorTree}
    (v : ExtendedWord t) (slot : Fin t.arity ⊕ Fin v.auxCount)
    (NX : Fin t.arity → Subgroup G) (NY : Fin v.auxCount → Subgroup G)
    (K : Subgroup G) [K.Normal] :
    IsLinearAtSlotMod v slot NX NY K ↔
      ∀ (x : Fin t.arity → G) (y : Fin v.auxCount → G),
        (∀ i, x i ∈ NX i) → (∀ j, y j ∈ NY j) →
        ∀ a b : G, a ∈ slotSubgroup NX NY slot → b ∈ slotSubgroup NX NY slot →
          QuotientGroup.mk (s := K) (evalAtSlot v slot x y (a * b)) =
            QuotientGroup.mk (s := K) (evalAtSlot v slot x y a) *
              QuotientGroup.mk (s := K) (evalAtSlot v slot x y b) :=
  Iff.rfl

/-- Equation `(1.10)` of `arXiv:2404.00023`: linearity at `slot` modulo `K` pulls arbitrary integer
exponents `k : ℤ` from `v(x, y)^k` into the `slot` coordinate modulo `K`. -/
theorem zpow_eval_eq_evalAtSlot_zpow_mod {G : Type*} [Group G]
    {t : OuterCommutatorTree} {v : ExtendedWord t} {slot : Fin t.arity ⊕ Fin v.auxCount}
    {NX : Fin t.arity → Subgroup G} {NY : Fin v.auxCount → Subgroup G}
    {K : Subgroup G} [K.Normal]
    (hlin : IsLinearAtSlotMod v slot NX NY K)
    {x : Fin t.arity → G} {y : Fin v.auxCount → G}
    (hx : ∀ i, x i ∈ NX i) (hy : ∀ j, y j ∈ NY j) (k : ℤ) :
    QuotientGroup.mk (s := K) ((v.eval x y) ^ k) =
      QuotientGroup.mk (s := K) (evalAtSlot v slot x y (slotVal x y slot ^ k)) := by
  let φ : slotSubgroup NX NY slot →* G ⧸ K :=
    { toFun := fun a ↦ QuotientGroup.mk (s := K) (evalAtSlot v slot x y a.1)
      map_one' := by
        have hmul := hlin x y hx hy 1 1 (one_mem _) (one_mem _)
        rw [one_mul] at hmul
        let q : G ⧸ K := QuotientGroup.mk (s := K) (evalAtSlot v slot x y 1)
        have h1 : q * q = 1 * q := by rw [one_mul]; exact hmul.symm
        exact mul_right_cancel h1
      map_mul' := fun a b ↦ hlin x y hx hy a.1 b.1 a.2 b.2 }
  let g₀ : slotSubgroup NX NY slot := ⟨slotVal x y slot, slotVal_mem_slotSubgroup hx hy slot⟩
  have hmk : QuotientGroup.mk (s := K) (v.eval x y) = φ g₀ := by
    change QuotientGroup.mk (s := K) (v.eval x y) =
      QuotientGroup.mk (s := K) (evalAtSlot v slot x y (slotVal x y slot))
    rw [evalAtSlot_slotVal]
  have hz := map_zpow φ g₀ k
  have hz' : QuotientGroup.mk (s := K) (evalAtSlot v slot x y (slotVal x y slot ^ k)) =
      (QuotientGroup.mk (s := K) (v.eval x y)) ^ k := by
    rw [hmk]
    simpa [φ, g₀] using hz
  rw [hz']
  exact (QuotientGroup.mk' K).map_zpow (v.eval x y) k

/-- Rewrite `IsLinearAtSlotMod` along pointwise subgroup equalities and normal kernel equality. -/
theorem IsLinearAtSlotMod.congr {G : Type*} [Group G] {t : OuterCommutatorTree}
    {v : ExtendedWord t} {slot : Fin t.arity ⊕ Fin v.auxCount}
    {NX NX' : Fin t.arity → Subgroup G} {NY NY' : Fin v.auxCount → Subgroup G}
    {K K' : Subgroup G} [K.Normal] [K'.Normal]
    (hlin : IsLinearAtSlotMod v slot NX NY K)
    (hNX : ∀ i, NX i = NX' i) (hNY : ∀ j, NY j = NY' j) (hK : K = K') :
    IsLinearAtSlotMod v slot NX' NY' K' := by
  subst hK
  have hNX' : NX = NX' := funext hNX
  have hNY' : NY = NY' := funext hNY
  subst hNX' hNY'
  exact hlin

/-- Lift a slot of `v : ExtendedWord tl` into `ExtendedWord.comm v (.base tr)`. -/
@[expose] def commBaseRightSlot {tl : OuterCommutatorTree} (tr : OuterCommutatorTree)
    (v : ExtendedWord tl) :
    Fin tl.arity ⊕ Fin v.auxCount →
      Fin (OuterCommutatorTree.comm tl tr).arity ⊕ Fin (ExtendedWord.comm v (.base tr)).auxCount
  | .inl i => .inl (Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.castAdd tr.arity i))
  | .inr j => .inr (Fin.cast (ExtendedWord.auxCount_comm v (.base tr)).symm
      (Fin.castAdd (ExtendedWord.base tr).auxCount j))

@[simp] theorem commBaseRightSlot_inl {tl : OuterCommutatorTree} (tr : OuterCommutatorTree)
    (v : ExtendedWord tl) (i : Fin tl.arity) :
    commBaseRightSlot tr v (.inl i) =
      .inl (Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.castAdd tr.arity i)) :=
  rfl

@[simp] theorem commBaseRightSlot_inr {tl : OuterCommutatorTree} (tr : OuterCommutatorTree)
    (v : ExtendedWord tl) (j : Fin v.auxCount) :
    commBaseRightSlot tr v (.inr j) =
      .inr (Fin.cast (ExtendedWord.auxCount_comm v (.base tr)).symm
        (Fin.castAdd (ExtendedWord.base tr).auxCount j)) :=
  rfl

/-- Lift a slot of `v : ExtendedWord tr` into `ExtendedWord.wrapLeft c v`. -/
@[expose] def wrapLeftSlot (c : OuterCommutatorTree) {tr : OuterCommutatorTree}
    (v : ExtendedWord tr) :
    Fin tr.arity ⊕ Fin v.auxCount → Fin tr.arity ⊕ Fin (ExtendedWord.wrapLeft c v).auxCount
  | .inl i => .inl i
  | .inr j => .inr (Fin.cast (ExtendedWord.auxCount_wrapLeft c v).symm (Fin.natAdd c.arity j))

@[simp] theorem wrapLeftSlot_inl (c : OuterCommutatorTree) {tr : OuterCommutatorTree}
    (v : ExtendedWord tr) (i : Fin tr.arity) :
    wrapLeftSlot c v (.inl i) = .inl i :=
  rfl

@[simp] theorem wrapLeftSlot_inr (c : OuterCommutatorTree) {tr : OuterCommutatorTree}
    (v : ExtendedWord tr) (j : Fin v.auxCount) :
    wrapLeftSlot c v (.inr j) =
      .inr (Fin.cast (ExtendedWord.auxCount_wrapLeft c v).symm (Fin.natAdd c.arity j)) :=
  rfl

/-- Lift a slot of `v : ExtendedWord tr` into `ExtendedWord.comm (.base tl) v`. -/
@[expose] def commBaseLeftSlot (tl : OuterCommutatorTree) {tr : OuterCommutatorTree}
    (v : ExtendedWord tr) :
    Fin tr.arity ⊕ Fin v.auxCount →
      Fin (OuterCommutatorTree.comm tl tr).arity ⊕ Fin (ExtendedWord.comm (.base tl) v).auxCount
  | .inl i => .inl (Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.natAdd tl.arity i))
  | .inr j => .inr (Fin.cast (ExtendedWord.auxCount_comm (.base tl) v).symm
      (Fin.natAdd (ExtendedWord.base tl).auxCount j))

@[simp] theorem commBaseLeftSlot_inl (tl : OuterCommutatorTree) {tr : OuterCommutatorTree}
    (v : ExtendedWord tr) (i : Fin tr.arity) :
    commBaseLeftSlot tl v (.inl i) =
      .inl (Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.natAdd tl.arity i)) :=
  rfl

@[simp] theorem commBaseLeftSlot_inr (tl : OuterCommutatorTree) {tr : OuterCommutatorTree}
    (v : ExtendedWord tr) (j : Fin v.auxCount) :
    commBaseLeftSlot tl v (.inr j) =
      .inr (Fin.cast (ExtendedWord.auxCount_comm (.base tl) v).symm
        (Fin.natAdd (ExtendedWord.base tl).auxCount j)) :=
  rfl

private theorem evalAtSlot_comm_base_right {G : Type*} [Group G]
    {tl tr : OuterCommutatorTree} (v : ExtendedWord tl) (slot : Fin tl.arity ⊕ Fin v.auxCount)
    (x : Fin (OuterCommutatorTree.comm tl tr).arity → G)
    (y : Fin (ExtendedWord.comm v (.base tr)).auxCount → G) (g : G) :
    evalAtSlot (.comm v (.base tr)) (commBaseRightSlot tr v slot) x y g =
      ⁅evalAtSlot v slot (fun j ↦ x (Fin.castAdd tr.arity j))
          (fun j ↦ y (Fin.castAdd (ExtendedWord.base tr).auxCount j)) g,
        FreeGroup.evalWord tr.toFreeGroup (fun k ↦ x (Fin.natAdd tl.arity k))⁆ := by
  classical
  cases slot with
  | inl i =>
    rw [commBaseRightSlot_inl, evalAtSlot_inl, evalAtSlot_inl, ExtendedWord.eval_comm,
      ExtendedWord.eval_base]
    refine congrArg₂ (fun a b : G ↦ ⁅a, b⁆) ?_ ?_
    · congr 1
      funext j
      change Function.update x
          (Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.castAdd tr.arity i)) g
          (Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.castAdd tr.arity j)) =
        Function.update (fun j ↦ x (Fin.castAdd tr.arity j)) i g j
      rw [Function.update_apply, Function.update_apply]
      simp only [Fin.cast_inj, Fin.castAdd_inj]
      split_ifs <;> rfl
    · congr 1
      funext k
      change Function.update x
          (Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.castAdd tr.arity i)) g
          (Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.natAdd tl.arity k)) =
        x (Fin.natAdd tl.arity k)
      rw [Function.update_apply]
      have hne :
          Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.natAdd tl.arity k) ≠
            Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.castAdd tr.arity i) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      simp only [hne, ↓reduceIte]
      rfl
  | inr j =>
    rw [commBaseRightSlot_inr, evalAtSlot_inr, evalAtSlot_inr, ExtendedWord.eval_comm,
      ExtendedWord.eval_base]
    refine congrArg₂ (fun a b : G ↦ ⁅a, b⁆) ?_ rfl
    congr 1

/-- `IsLinearAtSlotMod` passes through `.comm v (.base tr)` using left commutator linearity
(`Fe-Pi`, Lemma 2.8). -/
theorem IsLinearAtSlotMod.comm_base_right {G : Type*} [Group G]
    {tl : OuterCommutatorTree} (tr : OuterCommutatorTree)
    {v : ExtendedWord tl} {slot : Fin tl.arity ⊕ Fin v.auxCount}
    {NX_l : Fin tl.arity → Subgroup G} {NY_l : Fin v.auxCount → Subgroup G}
    (NX_r : Fin tr.arity → Subgroup G)
    (NX : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G)
    (NY : Fin (ExtendedWord.comm v (.base tr)).auxCount → Subgroup G)
    {A₀ N_A K : Subgroup G} [A₀.Normal] [K.Normal]
    (hNX_l : ∀ i, (NX_l i).Normal) (hNY_l : ∀ j, (NY_l j).Normal)
    (hNXl : ∀ j, NX (Fin.castAdd tr.arity j) = NX_l j)
    (hNXr : ∀ k, NX (Fin.natAdd tl.arity k) = NX_r k)
    (hNYl : ∀ j, NY (Fin.castAdd (ExtendedWord.base tr).auxCount j) = NY_l j)
    (hlin : IsLinearAtSlotMod v slot NX_l NY_l A₀)
    (hvN : v.evalSubgroup NX_l NY_l ≤ N_A)
    (hA₀B : ⁅A₀, tr.evalSubgroup NX_r⁆ ≤ K)
    (hNANAB : ⁅N_A, ⁅N_A, tr.evalSubgroup NX_r⁆⁆ ≤ K)
    (hNAB_comm : ⁅⁅N_A, tr.evalSubgroup NX_r⁆, ⁅N_A, tr.evalSubgroup NX_r⁆⁆ ≤ K) :
    IsLinearAtSlotMod (ExtendedWord.comm v (.base tr)) (commBaseRightSlot tr v slot) NX NY K := by
  intro x y hx hy a b ha hb
  let xl : Fin tl.arity → G := fun j ↦ x (Fin.castAdd tr.arity j)
  let xr : Fin tr.arity → G := fun k ↦ x (Fin.natAdd tl.arity k)
  let yl : Fin v.auxCount → G := fun j ↦ y (Fin.castAdd (ExtendedWord.base tr).auxCount j)
  have hxl : ∀ j, xl j ∈ NX_l j := fun j ↦ by
    rw [← hNXl j]
    exact hx (Fin.castAdd tr.arity j)
  have hxr : ∀ k, xr k ∈ NX_r k := fun k ↦ by
    rw [← hNXr k]
    exact hx (Fin.natAdd tl.arity k)
  have hyl : ∀ j, yl j ∈ NY_l j := fun j ↦ by
    rw [← hNYl j]
    exact hy (Fin.castAdd (ExtendedWord.base tr).auxCount j)
  have hslot_eq :
      slotSubgroup NX NY (commBaseRightSlot tr v slot) = slotSubgroup NX_l NY_l slot := by
    cases slot with
    | inl i => exact hNXl i
    | inr j => exact hNYl j
  rw [hslot_eq] at ha hb
  let M := slotSubgroup NX_l NY_l slot
  let f : M → G := fun m ↦ evalAtSlot v slot xl yl m.1
  have hfA : ∀ m : M, f m ∈ v.evalSubgroup NX_l NY_l := fun m ↦
    evalAtSlot_mem_evalSubgroup v hNX_l hNY_l hxl hyl m.2
  have hfhom : ∀ m₁ m₂ : M,
      QuotientGroup.mk (s := A₀) (f (m₁ * m₂)) =
        QuotientGroup.mk (s := A₀) (f m₁ * f m₂) := fun m₁ m₂ ↦ by
    rw [QuotientGroup.mk_mul]
    exact hlin xl yl hxl hyl m₁.1 m₂.1 m₁.2 m₂.2
  have hb_mem : FreeGroup.evalWord tr.toFreeGroup xr ∈ tr.evalSubgroup NX_r :=
    evalWord_toFreeGroup_mem_evalSubgroup tr hxr
  have hcomm := Subgroup.commutator_left_isMultiplicative_mod hvN hA₀B hNANAB hNAB_comm f hfA hfhom
    hb_mem ⟨a, ha⟩ ⟨b, hb⟩
  rw [QuotientGroup.mk_mul] at hcomm
  simpa only [f, evalAtSlot_comm_base_right, Subgroup.coe_mul] using hcomm

private theorem evalAtSlot_wrapLeft {G : Type*} [Group G]
    (c : OuterCommutatorTree) {tr : OuterCommutatorTree} (v : ExtendedWord tr)
    (slot : Fin tr.arity ⊕ Fin v.auxCount)
    (x : Fin tr.arity → G) (y : Fin (ExtendedWord.wrapLeft c v).auxCount → G) (g : G) :
    evalAtSlot (.wrapLeft c v) (wrapLeftSlot c v slot) x y g =
      ⁅FreeGroup.evalWord c.toFreeGroup (fun i ↦ y (Fin.castAdd v.auxCount i)),
        evalAtSlot v slot x (fun k ↦ y (Fin.natAdd c.arity k)) g⁆ := by
  classical
  cases slot with
  | inl i =>
    rw [wrapLeftSlot_inl, evalAtSlot_inl, evalAtSlot_inl, ExtendedWord.eval_wrapLeft]
  | inr j =>
    rw [wrapLeftSlot_inr, evalAtSlot_inr, evalAtSlot_inr, ExtendedWord.eval_wrapLeft]
    refine congrArg₂ (fun a b : G ↦ ⁅a, b⁆) ?_ ?_
    · congr 1
      funext i
      change Function.update y
          (Fin.cast (ExtendedWord.auxCount_wrapLeft c v).symm (Fin.natAdd c.arity j)) g
          (Fin.cast (ExtendedWord.auxCount_wrapLeft c v).symm (Fin.castAdd v.auxCount i)) =
        y (Fin.castAdd v.auxCount i)
      rw [Function.update_apply]
      have hne :
          Fin.cast (ExtendedWord.auxCount_wrapLeft c v).symm (Fin.castAdd v.auxCount i) ≠
            Fin.cast (ExtendedWord.auxCount_wrapLeft c v).symm (Fin.natAdd c.arity j) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      simp only [hne, ↓reduceIte]
      rfl
    · congr 1
      funext k
      change Function.update y
          (Fin.cast (ExtendedWord.auxCount_wrapLeft c v).symm (Fin.natAdd c.arity j)) g
          (Fin.cast (ExtendedWord.auxCount_wrapLeft c v).symm (Fin.natAdd c.arity k)) =
        Function.update (fun k ↦ y (Fin.natAdd c.arity k)) j g k
      rw [Function.update_apply, Function.update_apply]
      simp only [Fin.cast_inj, Fin.natAdd_inj]
      split_ifs <;> rfl

/-- `IsLinearAtSlotMod` passes through `.wrapLeft c v` using right commutator linearity
(`Fe-Pi`, Lemma 2.8). -/
theorem IsLinearAtSlotMod.wrapLeft {G : Type*} [Group G]
    (c : OuterCommutatorTree) {tr : OuterCommutatorTree} (v : ExtendedWord tr)
    {slot : Fin tr.arity ⊕ Fin v.auxCount}
    (NC : Fin c.arity → Subgroup G)
    {NX_r : Fin tr.arity → Subgroup G} {NY_r : Fin v.auxCount → Subgroup G}
    (NY : Fin (ExtendedWord.wrapLeft c v).auxCount → Subgroup G)
    {B₀ N_B K : Subgroup G} [B₀.Normal] [K.Normal]
    (hNX_r : ∀ i, (NX_r i).Normal) (hNY_r : ∀ j, (NY_r j).Normal)
    (hNYc : ∀ i, NY (Fin.castAdd v.auxCount i) = NC i)
    (hNYr : ∀ k, NY (Fin.natAdd c.arity k) = NY_r k)
    (hlin : IsLinearAtSlotMod v slot NX_r NY_r B₀)
    (hvN : v.evalSubgroup NX_r NY_r ≤ N_B)
    (hAB₀ : ⁅c.evalSubgroup NC, B₀⁆ ≤ K)
    (hNBANB : ⁅N_B, ⁅c.evalSubgroup NC, N_B⁆⁆ ≤ K)
    (hANB_comm : ⁅⁅c.evalSubgroup NC, N_B⁆, ⁅c.evalSubgroup NC, N_B⁆⁆ ≤ K) :
    IsLinearAtSlotMod (ExtendedWord.wrapLeft c v) (wrapLeftSlot c v slot) NX_r NY K := by
  intro x y hx hy a b ha hb
  let yc : Fin c.arity → G := fun i ↦ y (Fin.castAdd v.auxCount i)
  let yr : Fin v.auxCount → G := fun k ↦ y (Fin.natAdd c.arity k)
  have hyc : ∀ i, yc i ∈ NC i := fun i ↦ by
    rw [← hNYc i]
    exact hy (Fin.castAdd v.auxCount i)
  have hyr : ∀ k, yr k ∈ NY_r k := fun k ↦ by
    rw [← hNYr k]
    exact hy (Fin.natAdd c.arity k)
  have hslot_eq : slotSubgroup NX_r NY (wrapLeftSlot c v slot) = slotSubgroup NX_r NY_r slot := by
    cases slot with
    | inl i => rfl
    | inr j => exact hNYr j
  rw [hslot_eq] at ha hb
  let M := slotSubgroup NX_r NY_r slot
  let f : M → G := fun m ↦ evalAtSlot v slot x yr m.1
  have hfB : ∀ m : M, f m ∈ v.evalSubgroup NX_r NY_r := fun m ↦
    evalAtSlot_mem_evalSubgroup v hNX_r hNY_r hx hyr m.2
  have hfhom : ∀ m₁ m₂ : M,
      QuotientGroup.mk (s := B₀) (f (m₁ * m₂)) =
        QuotientGroup.mk (s := B₀) (f m₁ * f m₂) := fun m₁ m₂ ↦ by
    rw [QuotientGroup.mk_mul]
    exact hlin x yr hx hyr m₁.1 m₂.1 m₁.2 m₂.2
  have ha_mem : FreeGroup.evalWord c.toFreeGroup yc ∈ c.evalSubgroup NC :=
    evalWord_toFreeGroup_mem_evalSubgroup c hyc
  have hcomm := Subgroup.commutator_right_isMultiplicative_mod hvN hAB₀ hNBANB hANB_comm f hfB hfhom
    ha_mem ⟨a, ha⟩ ⟨b, hb⟩
  rw [QuotientGroup.mk_mul] at hcomm
  simpa only [f, evalAtSlot_wrapLeft, Subgroup.coe_mul] using hcomm

private theorem evalAtSlot_comm_base_left {G : Type*} [Group G]
    (tl : OuterCommutatorTree) {tr : OuterCommutatorTree} (v : ExtendedWord tr)
    (slot : Fin tr.arity ⊕ Fin v.auxCount)
    (x : Fin (OuterCommutatorTree.comm tl tr).arity → G)
    (y : Fin (ExtendedWord.comm (.base tl) v).auxCount → G) (g : G) :
    evalAtSlot (.comm (.base tl) v) (commBaseLeftSlot tl v slot) x y g =
      ⁅FreeGroup.evalWord tl.toFreeGroup (fun j ↦ x (Fin.castAdd tr.arity j)),
        evalAtSlot v slot (fun k ↦ x (Fin.natAdd tl.arity k))
          (fun k ↦ y (Fin.natAdd (ExtendedWord.base tl).auxCount k)) g⁆ := by
  classical
  cases slot with
  | inl i =>
    rw [commBaseLeftSlot_inl, evalAtSlot_inl, evalAtSlot_inl, ExtendedWord.eval_comm,
      ExtendedWord.eval_base]
    refine congrArg₂ (fun a b : G ↦ ⁅a, b⁆) ?_ ?_
    · congr 1
      funext j
      change Function.update x
          (Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.natAdd tl.arity i)) g
          (Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.castAdd tr.arity j)) =
        x (Fin.castAdd tr.arity j)
      rw [Function.update_apply]
      have hne :
          Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.castAdd tr.arity j) ≠
            Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.natAdd tl.arity i) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      simp only [hne, ↓reduceIte]
      rfl
    · congr 1
      funext k
      change Function.update x
          (Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.natAdd tl.arity i)) g
          (Fin.cast (OuterCommutatorTree.arity_comm tl tr).symm (Fin.natAdd tl.arity k)) =
        Function.update (fun k ↦ x (Fin.natAdd tl.arity k)) i g k
      rw [Function.update_apply, Function.update_apply]
      simp only [Fin.cast_inj, Fin.natAdd_inj]
      split_ifs <;> rfl
  | inr j =>
    rw [commBaseLeftSlot_inr, evalAtSlot_inr, evalAtSlot_inr, ExtendedWord.eval_comm,
      ExtendedWord.eval_base]
    refine congrArg₂ (fun a b : G ↦ ⁅a, b⁆) rfl ?_
    congr 1
    funext k
    change Function.update y
        (Fin.cast (ExtendedWord.auxCount_comm (.base tl) v).symm
          (Fin.natAdd (ExtendedWord.base tl).auxCount j)) g
        (Fin.cast (ExtendedWord.auxCount_comm (.base tl) v).symm
          (Fin.natAdd (ExtendedWord.base tl).auxCount k)) =
      Function.update (fun k ↦ y (Fin.natAdd (ExtendedWord.base tl).auxCount k)) j g k
    rw [Function.update_apply, Function.update_apply]
    simp only [Fin.cast_inj, Fin.natAdd_inj]
    split_ifs <;> rfl

/-- `IsLinearAtSlotMod` passes through `.comm (.base tl) v` using right commutator linearity
(`Fe-Pi`, Lemma 2.8). -/
theorem IsLinearAtSlotMod.comm_base_left {G : Type*} [Group G]
    (tl : OuterCommutatorTree) {tr : OuterCommutatorTree} (v : ExtendedWord tr)
    {slot : Fin tr.arity ⊕ Fin v.auxCount}
    (NX_l : Fin tl.arity → Subgroup G)
    {NX_r : Fin tr.arity → Subgroup G} {NY_r : Fin v.auxCount → Subgroup G}
    (NX : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G)
    (NY : Fin (ExtendedWord.comm (.base tl) v).auxCount → Subgroup G)
    {B₀ N_B K : Subgroup G} [B₀.Normal] [K.Normal]
    (hNX_r : ∀ i, (NX_r i).Normal) (hNY_r : ∀ j, (NY_r j).Normal)
    (hNXl : ∀ j, NX (Fin.castAdd tr.arity j) = NX_l j)
    (hNXr : ∀ k, NX (Fin.natAdd tl.arity k) = NX_r k)
    (hNYr : ∀ k, NY (Fin.natAdd (ExtendedWord.base tl).auxCount k) = NY_r k)
    (hlin : IsLinearAtSlotMod v slot NX_r NY_r B₀)
    (hvN : v.evalSubgroup NX_r NY_r ≤ N_B)
    (hAB₀ : ⁅tl.evalSubgroup NX_l, B₀⁆ ≤ K)
    (hNBANB : ⁅N_B, ⁅tl.evalSubgroup NX_l, N_B⁆⁆ ≤ K)
    (hANB_comm : ⁅⁅tl.evalSubgroup NX_l, N_B⁆, ⁅tl.evalSubgroup NX_l, N_B⁆⁆ ≤ K) :
    IsLinearAtSlotMod (ExtendedWord.comm (.base tl) v) (commBaseLeftSlot tl v slot) NX NY K := by
  intro x y hx hy a b ha hb
  let xl : Fin tl.arity → G := fun j ↦ x (Fin.castAdd tr.arity j)
  let xr : Fin tr.arity → G := fun k ↦ x (Fin.natAdd tl.arity k)
  let yr : Fin v.auxCount → G := fun k ↦ y (Fin.natAdd (ExtendedWord.base tl).auxCount k)
  have hxl : ∀ j, xl j ∈ NX_l j := fun j ↦ by
    rw [← hNXl j]
    exact hx (Fin.castAdd tr.arity j)
  have hxr : ∀ k, xr k ∈ NX_r k := fun k ↦ by
    rw [← hNXr k]
    exact hx (Fin.natAdd tl.arity k)
  have hyr : ∀ k, yr k ∈ NY_r k := fun k ↦ by
    rw [← hNYr k]
    exact hy (Fin.natAdd (ExtendedWord.base tl).auxCount k)
  have hslot_eq :
      slotSubgroup NX NY (commBaseLeftSlot tl v slot) = slotSubgroup NX_r NY_r slot := by
    cases slot with
    | inl i => exact hNXr i
    | inr j => exact hNYr j
  rw [hslot_eq] at ha hb
  let M := slotSubgroup NX_r NY_r slot
  let f : M → G := fun m ↦ evalAtSlot v slot xr yr m.1
  have hfB : ∀ m : M, f m ∈ v.evalSubgroup NX_r NY_r := fun m ↦
    evalAtSlot_mem_evalSubgroup v hNX_r hNY_r hxr hyr m.2
  have hfhom : ∀ m₁ m₂ : M,
      QuotientGroup.mk (s := B₀) (f (m₁ * m₂)) =
        QuotientGroup.mk (s := B₀) (f m₁ * f m₂) := fun m₁ m₂ ↦ by
    rw [QuotientGroup.mk_mul]
    exact hlin xr yr hxr hyr m₁.1 m₂.1 m₁.2 m₂.2
  have ha_mem : FreeGroup.evalWord tl.toFreeGroup xl ∈ tl.evalSubgroup NX_l :=
    evalWord_toFreeGroup_mem_evalSubgroup tl hxl
  have hcomm := Subgroup.commutator_right_isMultiplicative_mod hvN hAB₀ hNBANB hANB_comm f hfB hfhom
    ha_mem ⟨a, ha⟩ ⟨b, hb⟩
  rw [QuotientGroup.mk_mul] at hcomm
  simpa only [f, evalAtSlot_comm_base_left, Subgroup.coe_mul] using hcomm

theorem zero_lt_auxCount_bottom (tl tr : OuterCommutatorTree) :
    0 < (ExtendedWord.comm (.base tl) (.wrapLeft .leaf (.base tr))).auxCount := by
  simp

/-- Bottom-step linearity for `v₁ = [α(x_1..x_q), [y_1, β(x_{q+1}..x_r)]]` at slot `y_1` modulo
`[w(N), w(N)]`. -/
theorem isLinearAtSlotMod_bottom {G : Type*} [Group G]
    (tl tr : OuterCommutatorTree) (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G)
    (hN : ∀ i, (N i).Normal) :
    let W : Subgroup G := (OuterCommutatorTree.comm tl tr).evalSubgroup N
    have _ : W.Normal := OuterCommutatorTree.evalSubgroup_normal _ N hN
    IsLinearAtSlotMod (ExtendedWord.comm (.base tl) (.wrapLeft .leaf (.base tr)))
      (.inr ⟨0, zero_lt_auxCount_bottom tl tr⟩) N (fun _ ↦ W) ⁅W, W⁆ := by
  intro W _ x y hx _ a b ha hb
  let A : Subgroup G := tl.evalSubgroup fun j ↦ N (Fin.castAdd tr.arity j)
  let B : Subgroup G := tr.evalSubgroup fun k ↦ N (Fin.natAdd tl.arity k)
  have hA : A.Normal := OuterCommutatorTree.evalSubgroup_normal tl _
    fun j ↦ hN (Fin.castAdd tr.arity j)
  have hB : B.Normal := OuterCommutatorTree.evalSubgroup_normal tr _
    fun k ↦ hN (Fin.natAdd tl.arity k)
  have hW_eq : W = ⁅A, B⁆ := OuterCommutatorTree.evalSubgroup_comm tl tr N
  have hW_norm : W.Normal := inferInstance
  let K : Subgroup G := ⁅W, W⁆
  let a₀ : G := FreeGroup.evalWord tl.toFreeGroup fun j ↦ x (Fin.castAdd tr.arity j)
  let b₀ : G := FreeGroup.evalWord tr.toFreeGroup fun k ↦ x (Fin.natAdd tl.arity k)
  have ha₀ : a₀ ∈ A := evalWord_toFreeGroup_mem_evalSubgroup tl fun j ↦ hx (Fin.castAdd tr.arity j)
  have hb₀ : b₀ ∈ B := evalWord_toFreeGroup_mem_evalSubgroup tr fun k ↦ hx (Fin.natAdd tl.arity k)
  let f₁ : W → G := fun w ↦ ⁅w.1, b₀⁆
  have hf₁W : ∀ w : W, f₁ w ∈ W := fun w ↦ by
    change ⁅w.1, b₀⁆ ∈ W
    have : ⁅W, B⁆ ≤ W := Subgroup.commutator_le_left W B
    exact this (Subgroup.commutator_mem_commutator w.2 hb₀)
  have hf₁_hom : ∀ w₁ w₂ : W,
      QuotientGroup.mk (s := K) (f₁ (w₁ * w₂)) =
        QuotientGroup.mk (s := K) (f₁ w₁ * f₁ w₂) := by
    refine Subgroup.commutator_left_isMultiplicative_mod (A₀ := ⊥) (A₁ := W) (N_A := W)
      (B := B) (K := K) le_rfl ?_ ?_ ?_ (fun w : W ↦ w.1) (fun w ↦ w.2) ?_ hb₀
    · rw [Subgroup.commutator_bot_left]; exact bot_le
    · exact Subgroup.commutator_mono le_rfl (Subgroup.commutator_le_left W B)
    · have hWB : ⁅W, B⁆ ≤ W := Subgroup.commutator_le_left W B
      exact Subgroup.commutator_mono hWB hWB
    · intro w₁ w₂
      rfl
  have hright := Subgroup.commutator_right_isMultiplicative_mod (A := A) (B₀ := K) (B₁ := W)
    (N_B := W) (K := K) le_rfl (Subgroup.commutator_le_right A K)
    (Subgroup.commutator_mono le_rfl (Subgroup.commutator_le_right A W))
    (let hAW : ⁅A, W⁆ ≤ W := Subgroup.commutator_le_right A W
     Subgroup.commutator_mono hAW hAW)
    f₁ hf₁W hf₁_hom ha₀ ⟨a, ha⟩ ⟨b, hb⟩
  have heval (g : G) :
      evalAtSlot (ExtendedWord.comm (.base tl) (.wrapLeft .leaf (.base tr)))
        (.inr ⟨0, zero_lt_auxCount_bottom tl tr⟩) x y g = ⁅a₀, ⁅g, b₀⁆⁆ := by
    rw [evalAtSlot_inr, ExtendedWord.eval_comm, ExtendedWord.eval_base,
      ExtendedWord.eval_wrapLeft, ExtendedWord.eval_base, OuterCommutatorTree.toFreeGroup_leaf,
      FreeGroup.evalWord_of]
    refine congrArg₂ (fun u v : G ↦ ⁅u, v⁆) rfl (congrArg₂ (fun u v : G ↦ ⁅u, v⁆) ?_ rfl)
    change Function.update y ⟨0, zero_lt_auxCount_bottom tl tr⟩ g
      ⟨0, zero_lt_auxCount_bottom tl tr⟩ = g
    exact Function.update_self _ _ _
  rw [heval, heval, heval]
  simpa only [f₁, Subgroup.coe_mul, QuotientGroup.mk_mul] using hright

end Linearity

/-! ### 3. Linear Series Recipes, Witnesses, and Base Cases -/

/-- A single step in the linear series for `t`: an extended word `word` of `t`, outer commutator
term recipes `primaryTerms` and `auxTerms` depending only on `t`, and a linear slot `linSlot`. -/
structure LinearStepRecipe (t : OuterCommutatorTree) where
  /-- Extended word of `t` generating the section `V_i / V_{i-1}`. -/
  word : ExtendedWord t
  /-- Outer commutator terms defining the primary components of `M_i` from `N`. -/
  primaryTerms : Fin t.arity → OuterCommutatorTerm t.arity
  /-- Outer commutator terms defining the auxiliary components of `M_i` from `N`. -/
  auxTerms : Fin word.auxCount → OuterCommutatorTerm t.arity
  /-- Component index in which `word` is linear modulo `V_{i-1}`. -/
  linSlot : Fin t.arity ⊕ Fin word.auxCount
  /-- Degree bound: `0` when `t.height = 0`, and at most `t.height - 1` otherwise. -/
  degree_le : if t.height = 0 then word.degree = 0 else word.degree ≤ t.height - 1
  /-- Every primary term `M_i(a)` for `a : Fin t.arity` involves the `a`-th input subgroup. -/
  primary_mem_range : ∀ a : Fin t.arity, a ∈ Set.range (primaryTerms a).vars
  /-- Every primary term has tree height at most `t.height`. -/
  primary_height_le : ∀ a : Fin t.arity, (primaryTerms a).tree.height ≤ t.height
  /-- Every auxiliary term has tree height at most `t.height`. -/
  aux_height_le : ∀ j : Fin word.auxCount, (auxTerms j).tree.height ≤ t.height

/-- Group-independent recipe for a linear series of `t`
(Theorem 1.1(2)–(3) of `arXiv:2404.00023`). -/
structure LinearSeriesRecipe (t : OuterCommutatorTree) where
  /-- Length `len` of the normal series `V_0 ≤ ... ≤ V_len`. -/
  len : ℕ
  /-- Positivity of `len`. -/
  len_pos : 0 < len
  /-- Length bound: `1` if `t.height = 0`, and at most `2^h + 2^(h-1) - 1` if `h ≥ 1`. -/
  len_bound : if t.height = 0 then len = 1 else len ≤ 2 ^ t.height + 2 ^ (t.height - 1) - 1
  /-- Step recipes for the `len` consecutive quotients `V_{k+1} / V_k`. -/
  steps : Fin len → LinearStepRecipe t

/-- Realization of a `LinearSeriesRecipe t` on a specific group `G` and normal subgroup tuple
`N : Fin t.arity → Subgroup G`. -/
structure LinearSeriesWitness (t : OuterCommutatorTree) (recipe : LinearSeriesRecipe t)
    {G : Type*} [Group G] (N : Fin t.arity → Subgroup G) where
  /-- Terms `V_0 ≤ V_1 ≤ ... ≤ V_len` of the linear series. -/
  series : Fin (recipe.len + 1) → Subgroup G
  /-- Every subgroup `V_k` in the series is normal in `G`. -/
  normal : ∀ k, (series k).Normal
  /-- Monotonicity `V_k ≤ V_l` for `k ≤ l`. -/
  monotone : Monotone series
  /-- Bottom term `V_0 = [w(N), w(N)]`. -/
  bot_eq : series 0 = ⁅t.evalSubgroup N, t.evalSubgroup N⁆
  /-- Top term `V_len = w(N)`. -/
  top_eq : series ⟨recipe.len, Nat.lt_succ_self _⟩ = t.evalSubgroup N
  /-- Every section `V_{k+1} / V_k` is the image of `v_k(M_k)` modulo `V_k`. -/
  section_eq : ∀ k : Fin recipe.len,
    let s := recipe.steps k
    let MX := fun i ↦ (s.primaryTerms i).evalSubgroup N
    let MY := fun j ↦ (s.auxTerms j).evalSubgroup N
    s.word.evalSubgroup MX MY ⊔ series k.castSucc = series k.succ
  /-- Every `v_k` is linear in `linSlot k` modulo `V_k`. -/
  linear_at_slot : ∀ k : Fin recipe.len,
    let s := recipe.steps k
    let MX := fun i ↦ (s.primaryTerms i).evalSubgroup N
    let MY := fun j ↦ (s.auxTerms j).evalSubgroup N
    have _ : (series k.castSucc).Normal := normal k.castSucc
    IsLinearAtSlotMod s.word s.linSlot MX MY (series k.castSucc)

theorem LinearSeriesWitness.evalSubgroup_step_le_series {t : OuterCommutatorTree}
    {recipe : LinearSeriesRecipe t} {G : Type*} [Group G] {N : Fin t.arity → Subgroup G}
    (W : LinearSeriesWitness t recipe N) (k : Fin recipe.len) :
    let s := recipe.steps k
    let MX := fun i ↦ (s.primaryTerms i).evalSubgroup N
    let MY := fun j ↦ (s.auxTerms j).evalSubgroup N
    s.word.evalSubgroup MX MY ≤ W.series k.succ := by
  dsimp only
  rw [← W.section_eq k]
  exact le_sup_left

theorem LinearSeriesWitness.section_map_eq {t : OuterCommutatorTree}
    {recipe : LinearSeriesRecipe t} {G : Type*} [Group G] {N : Fin t.arity → Subgroup G}
    (W : LinearSeriesWitness t recipe N) (k : Fin recipe.len) :
    let s := recipe.steps k
    let MX := fun i ↦ (s.primaryTerms i).evalSubgroup N
    let MY := fun j ↦ (s.auxTerms j).evalSubgroup N
    have _ : (W.series k.castSucc).Normal := W.normal k.castSucc
    let π := QuotientGroup.mk' (W.series k.castSucc)
    (s.word.evalSubgroup MX MY).map π = (W.series k.succ).map π := by
  intro s MX MY _ π
  rw [← W.section_eq k, Subgroup.map_sup]
  have hker : (W.series k.castSucc).map π = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact (QuotientGroup.eq_one_iff x).mpr hx
  rw [hker, sup_bot_eq]

theorem zero_lt_arity_leaf : 0 < OuterCommutatorTree.leaf.arity := by
  decide

theorem zero_lt_arity_comm_leaf_leaf :
    0 < (OuterCommutatorTree.comm .leaf .leaf).arity := by
  decide

theorem one_lt_arity_comm_leaf_leaf :
    1 < (OuterCommutatorTree.comm .leaf .leaf).arity := by
  decide

/-- Height-`0` recipe (`t = .leaf`): `len = 1`, `v₁ = .base .leaf`, `M₁ = (N₀)`. -/
@[expose] def recipeZero : LinearSeriesRecipe .leaf where
  len := 1
  len_pos := Nat.one_pos
  len_bound := by simp
  steps := fun _ ↦
    { word := .base .leaf
      primaryTerms := fun i ↦ projTerm OuterCommutatorTree.leaf.arity i
      auxTerms := Fin.elim0
      linSlot := .inl ⟨0, zero_lt_arity_leaf⟩
      degree_le := by simp
      primary_mem_range := fun a ↦ ⟨0, by fin_cases a; rfl⟩
      primary_height_le := fun _ ↦ by
        simp only [projTerm, OuterCommutatorTree.height_leaf, le_rfl]
      aux_height_le := fun j ↦ Fin.elim0 j }

/-- Height-`0` witness (`t = .leaf`): `V₀ = [N₀, N₀] ≤ V₁ = N₀`. -/
def witnessZero {G : Type*} [Group G] (N : Fin (OuterCommutatorTree.leaf).arity → Subgroup G)
    (hN : ∀ i, (N i).Normal) : LinearSeriesWitness .leaf recipeZero N :=
  let V : Fin (recipeZero.len + 1) → Subgroup G := fun k ↦
    if k.1 = 0 then ⁅N 0, N 0⁆ else N 0
  have hV_norm : ∀ k, (V k).Normal := fun k ↦ by
    by_cases hk : k.1 = 0
    · simp only [V, hk, ↓reduceIte]; have _ := hN 0; infer_instance
    · simp only [V, hk, ↓reduceIte]; exact hN 0
  { series := V
    normal := hV_norm
    monotone := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · simp only [V, Fin.isValue, ↓reduceIte, one_ne_zero]
        have _ := hN 0
        exact Subgroup.commutator_le_left (N 0) (N 0)
      · exact absurd hij (by decide)
      · exact le_rfl
    bot_eq := by simp [V, OuterCommutatorTree.evalSubgroup_leaf]
    top_eq := by simp [V, recipeZero, OuterCommutatorTree.evalSubgroup_leaf]
    section_eq := fun k ↦ by
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      have _ := hN 0
      have hle : ⁅N 0, N 0⁆ ≤ N 0 := Subgroup.commutator_le_left (N 0) (N 0)
      change ((ExtendedWord.base .leaf).evalSubgroup
        (fun i ↦ (projTerm OuterCommutatorTree.leaf.arity i).evalSubgroup N)
        (fun j ↦ (Fin.elim0 j : OuterCommutatorTerm _).evalSubgroup N)) ⊔ ⁅N 0, N 0⁆ = N 0
      rw [ExtendedWord.evalSubgroup_base, OuterCommutatorTree.evalSubgroup_leaf,
        projTerm_evalSubgroup]
      exact sup_of_le_left hle
    linear_at_slot := fun k ↦ by
      have _ := hN 0
      have _ : (V k.castSucc).Normal := hV_norm k.castSucc
      have _ : (⁅N 0, N 0⁆ : Subgroup G).Normal := inferInstance
      have hk_cs : k.castSucc.1 = 0 := Nat.lt_one_iff.mp k.2
      have hker : V k.castSucc = ⁅N 0, N 0⁆ := by simp only [V, hk_cs, ↓reduceIte]
      refine IsLinearAtSlotMod.congr (K := ⁅N 0, N 0⁆) ?_ (fun _ ↦ rfl) (fun _ ↦ rfl) hker.symm
      dsimp only [recipeZero]
      intro x y _ _ a b _ _
      have heval (g : G) :
          evalAtSlot (.base .leaf) (.inl ⟨0, zero_lt_arity_leaf⟩) x y g = g := by
        rw [evalAtSlot_inl, ExtendedWord.eval_base, OuterCommutatorTree.toFreeGroup_leaf,
          FreeGroup.evalWord_of]
        exact Function.update_self _ _ _
      rw [heval, heval, heval, QuotientGroup.mk_mul] }

/-- Height-`1` recipe (`t = .comm .leaf .leaf`, `Fe-Pi` Theorem 2.9):
`len = 2`, `v₁ = v₂ = [x₁, x₂]`, `M₁ = (N₁, [N₁, N₂])` (linear at slot `1`),
`M₂ = (N₁, N₂)` (linear at slot `0`). -/
@[expose] def recipeOne : LinearSeriesRecipe (.comm .leaf .leaf) where
  len := 2
  len_pos := by decide
  len_bound := by simp
  steps := fun k ↦
    if k.1 = 0 then
      { word := .base (.comm .leaf .leaf)
        primaryTerms := fun i ↦
          if i.1 = 0 then
            projTerm (OuterCommutatorTree.comm .leaf .leaf).arity ⟨0, zero_lt_arity_comm_leaf_leaf⟩
          else treeTerm (.comm .leaf .leaf)
        auxTerms := Fin.elim0
        linSlot := .inl ⟨1, one_lt_arity_comm_leaf_leaf⟩
        degree_le := by simp
        primary_mem_range := fun a ↦ by
          fin_cases a
          · exact ⟨⟨0, zero_lt_arity_leaf⟩, rfl⟩
          · exact ⟨⟨1, one_lt_arity_comm_leaf_leaf⟩, rfl⟩
        primary_height_le := fun a ↦ by
          fin_cases a
          · simp only [projTerm]; decide
          · simp
        aux_height_le := fun j ↦ Fin.elim0 j }
    else
      { word := .base (.comm .leaf .leaf)
        primaryTerms := fun i ↦ projTerm (OuterCommutatorTree.comm .leaf .leaf).arity i
        auxTerms := Fin.elim0
        linSlot := .inl ⟨0, zero_lt_arity_comm_leaf_leaf⟩
        degree_le := by simp
        primary_mem_range := fun a ↦ ⟨⟨0, zero_lt_arity_leaf⟩, rfl⟩
        primary_height_le := fun _ ↦ by simp only [projTerm]; decide
        aux_height_le := fun j ↦ Fin.elim0 j }

/-- Height-`1` witness (`Fe-Pi` Theorem 2.9):
`V₀ = [[N₀, N₁], [N₀, N₁]] ≤ V₁ = [N₀, [N₀, N₁]] ≤ V₂ = [N₀, N₁]`. -/
def witnessOne {G : Type*} [Group G]
    (N : Fin (OuterCommutatorTree.comm .leaf .leaf).arity → Subgroup G)
    (hN : ∀ i, (N i).Normal) : LinearSeriesWitness (.comm .leaf .leaf) recipeOne N :=
  let W : Subgroup G := ⁅N 0, N 1⁆
  have hN0 : (N 0).Normal := hN 0
  have hN1 : (N 1).Normal := hN 1
  have hW : W.Normal := inferInstance
  have hW_le0 : W ≤ N 0 := Subgroup.commutator_le_left (N 0) (N 1)
  have h01_eq : (OuterCommutatorTree.comm .leaf .leaf).evalSubgroup N = W := by
    rw [OuterCommutatorTree.evalSubgroup_comm]
    simp only [OuterCommutatorTree.evalSubgroup_leaf]
    rfl
  let V : Fin (recipeOne.len + 1) → Subgroup G := fun k ↦
    if k.1 = 0 then ⁅W, W⁆
    else if k.1 = 1 then ⁅N 0, W⁆
    else W
  have hV_norm : ∀ k, (V k).Normal := fun k ↦ by
    have h20 : (2 : ℕ) ≠ 0 := by decide
    have h21 : (2 : ℕ) ≠ 1 := by decide
    fin_cases k <;> dsimp only [V]
    · simp only [↓reduceIte]; infer_instance
    · simp only [one_ne_zero, ↓reduceIte]; infer_instance
    · simp only [h20, h21, ↓reduceIte]; exact hW
  { series := V
    normal := hV_norm
    monotone := fun i j hij ↦ by
      have h01 : ⁅W, W⁆ ≤ ⁅N 0, W⁆ := Subgroup.commutator_mono hW_le0 le_rfl
      have h12 : ⁅N 0, W⁆ ≤ W := Subgroup.commutator_le_right (N 0) W
      have h20 : (2 : ℕ) ≠ 0 := by decide
      have h21 : (2 : ℕ) ≠ 1 := by decide
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · simpa only [V, ↓reduceIte, one_ne_zero] using h01
      · simpa only [V, ↓reduceIte, h20, h21] using h01.trans h12
      · exact absurd hij (by decide)
      · exact le_rfl
      · simpa only [V, one_ne_zero, ↓reduceIte, h20, h21] using h12
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact le_rfl
    bot_eq := by simp [V, h01_eq]
    top_eq := by simp [V, recipeOne, h01_eq]
    section_eq := fun k ↦ by
      have h01 : ⁅W, W⁆ ≤ ⁅N 0, W⁆ := Subgroup.commutator_mono hW_le0 le_rfl
      have h12 : ⁅N 0, W⁆ ≤ W := Subgroup.commutator_le_right (N 0) W
      rcases k with ⟨k, hk⟩
      have hk_bound : k < 2 := hk
      interval_cases k
      · change ((ExtendedWord.base (.comm .leaf .leaf)).evalSubgroup
            (fun i ↦
              (if i.1 = 0 then
                projTerm (OuterCommutatorTree.comm .leaf .leaf).arity
                  ⟨0, zero_lt_arity_comm_leaf_leaf⟩
              else treeTerm (.comm .leaf .leaf)).evalSubgroup N)
            (fun j ↦ (Fin.elim0 j : OuterCommutatorTerm _).evalSubgroup N)) ⊔ ⁅W, W⁆ = ⁅N 0, W⁆
        rw [ExtendedWord.evalSubgroup_base, OuterCommutatorTree.evalSubgroup_comm,
          OuterCommutatorTree.evalSubgroup_leaf, OuterCommutatorTree.evalSubgroup_leaf]
        have hl : (Fin.castAdd OuterCommutatorTree.leaf.arity
            (0 : Fin OuterCommutatorTree.leaf.arity)).1 = 0 := rfl
        have hr : (Fin.natAdd OuterCommutatorTree.leaf.arity
            (0 : Fin OuterCommutatorTree.leaf.arity)).1 = 1 := rfl
        simp only [hl, ↓reduceIte, hr, one_ne_zero, projTerm_evalSubgroup, treeTerm_evalSubgroup,
          h01_eq]
        exact sup_of_le_left h01
      · change ((ExtendedWord.base (.comm .leaf .leaf)).evalSubgroup
            (fun i ↦ (projTerm (OuterCommutatorTree.comm .leaf .leaf).arity i).evalSubgroup N)
            (fun j ↦ (Fin.elim0 j : OuterCommutatorTerm _).evalSubgroup N)) ⊔ ⁅N 0, W⁆ = W
        rw [ExtendedWord.evalSubgroup_base, OuterCommutatorTree.evalSubgroup_comm,
          OuterCommutatorTree.evalSubgroup_leaf, OuterCommutatorTree.evalSubgroup_leaf]
        change ⁅N 0, N 1⁆ ⊔ ⁅N 0, W⁆ = W
        exact sup_of_le_left h12
    linear_at_slot := fun k ↦ by
      rcases k with ⟨k, hk⟩
      have hk2 : k < 2 := hk
      interval_cases k
      · have _ : (V (⟨0, hk⟩ : Fin recipeOne.len).castSucc).Normal :=
          hV_norm (⟨0, hk⟩ : Fin recipeOne.len).castSucc
        have _ : (⁅W, W⁆ : Subgroup G).Normal := inferInstance
        have hker : V (⟨0, hk⟩ : Fin recipeOne.len).castSucc = ⁅W, W⁆ := by simp [V]
        refine IsLinearAtSlotMod.congr (K := ⁅W, W⁆) ?_ (fun _ ↦ rfl) (fun _ ↦ rfl) hker.symm
        dsimp only [recipeOne]
        change IsLinearAtSlotMod (ExtendedWord.base (.comm .leaf .leaf))
          (.inl ⟨1, one_lt_arity_comm_leaf_leaf⟩)
          (fun i ↦ (if i.1 = 0 then
            projTerm (OuterCommutatorTree.comm .leaf .leaf).arity
              ⟨0, zero_lt_arity_comm_leaf_leaf⟩
            else treeTerm (.comm .leaf .leaf)).evalSubgroup N)
          (fun j ↦ (Fin.elim0 j : OuterCommutatorTerm _).evalSubgroup N) ⁅W, W⁆
        intro x y hx _ a b ha hb
        let a₀ : G := x ⟨0, zero_lt_arity_comm_leaf_leaf⟩
        have ha₀ : a₀ ∈ N 0 := by
          have hx0 := hx ⟨0, zero_lt_arity_comm_leaf_leaf⟩
          dsimp only at hx0
          simp only [↓reduceIte, projTerm_evalSubgroup] at hx0
          exact hx0
        let f : W → G := fun w ↦ w.1
        have hfB : ∀ w : W, f w ∈ W := fun w ↦ w.2
        have hfhom : ∀ w₁ w₂ : W,
            QuotientGroup.mk (s := ⊥) (f (w₁ * w₂)) =
              QuotientGroup.mk (s := ⊥) (f w₁ * f w₂) :=
          fun _ _ ↦ rfl
        have ha' : a ∈ W := by
          change a ∈ (treeTerm (.comm .leaf .leaf)).evalSubgroup N at ha
          rwa [treeTerm_evalSubgroup, h01_eq] at ha
        have hb' : b ∈ W := by
          change b ∈ (treeTerm (.comm .leaf .leaf)).evalSubgroup N at hb
          rwa [treeTerm_evalSubgroup, h01_eq] at hb
        have hright := Subgroup.commutator_right_isMultiplicative_mod (A := N 0) (B₀ := ⊥)
          (B₁ := W) (N_B := W) (K := ⁅W, W⁆) le_rfl
          (by rw [Subgroup.commutator_bot_right]; exact bot_le)
          (Subgroup.commutator_mono le_rfl (Subgroup.commutator_le_right (N 0) W))
          (let hNW : ⁅N 0, W⁆ ≤ W := Subgroup.commutator_le_right (N 0) W
           Subgroup.commutator_mono hNW hNW)
          f hfB hfhom ha₀ ⟨a, ha'⟩ ⟨b, hb'⟩
        have heval (g : G) :
            evalAtSlot (.base (.comm .leaf .leaf)) (.inl ⟨1, one_lt_arity_comm_leaf_leaf⟩) x y g =
              ⁅a₀, g⁆ := by
          rw [evalAtSlot_inl, ExtendedWord.eval_base, OuterCommutatorTree.evalWord_toFreeGroup_comm,
            OuterCommutatorTree.toFreeGroup_leaf, FreeGroup.evalWord_of, FreeGroup.evalWord_of]
          refine congrArg₂ (fun u v : G ↦ ⁅u, v⁆) ?_ ?_
          · change Function.update x ⟨1, one_lt_arity_comm_leaf_leaf⟩ g
                ⟨0, zero_lt_arity_comm_leaf_leaf⟩ = a₀
            rw [Function.update_apply]
            simp only [show (⟨0, zero_lt_arity_comm_leaf_leaf⟩ :
              Fin (OuterCommutatorTree.comm .leaf .leaf).arity) ≠
              ⟨1, one_lt_arity_comm_leaf_leaf⟩ by decide, ↓reduceIte]
            rfl
          · change Function.update x ⟨1, one_lt_arity_comm_leaf_leaf⟩ g
                ⟨1, one_lt_arity_comm_leaf_leaf⟩ = g
            rw [Function.update_self]
        rw [heval, heval, heval]
        simpa only [f, Subgroup.coe_mul, QuotientGroup.mk_mul] using hright
      · have _ : (V (⟨1, hk⟩ : Fin recipeOne.len).castSucc).Normal :=
          hV_norm (⟨1, hk⟩ : Fin recipeOne.len).castSucc
        have _ : (⁅N 0, W⁆ : Subgroup G).Normal := inferInstance
        have hker : V (⟨1, hk⟩ : Fin recipeOne.len).castSucc = ⁅N 0, W⁆ := by simp [V]
        refine IsLinearAtSlotMod.congr (K := ⁅N 0, W⁆) ?_ (fun _ ↦ rfl) (fun _ ↦ rfl) hker.symm
        dsimp only [recipeOne]
        change IsLinearAtSlotMod (ExtendedWord.base (.comm .leaf .leaf))
          (.inl ⟨0, zero_lt_arity_comm_leaf_leaf⟩)
          (fun i ↦ (projTerm (OuterCommutatorTree.comm .leaf .leaf).arity i).evalSubgroup N)
          (fun j ↦ (Fin.elim0 j : OuterCommutatorTerm _).evalSubgroup N) ⁅N 0, W⁆
        intro x y hx _ a b ha hb
        let b₀ : G := x ⟨1, one_lt_arity_comm_leaf_leaf⟩
        have hb₀ : b₀ ∈ N 1 := by
          have hx1 := hx ⟨1, one_lt_arity_comm_leaf_leaf⟩
          dsimp only at hx1
          rw [projTerm_evalSubgroup] at hx1
          exact hx1
        let f : N 0 → G := fun u ↦ u.1
        have hfA : ∀ u : N 0, f u ∈ N 0 := fun u ↦ u.2
        have hfhom : ∀ u₁ u₂ : N 0,
            QuotientGroup.mk (s := ⊥) (f (u₁ * u₂)) =
              QuotientGroup.mk (s := ⊥) (f u₁ * f u₂) :=
          fun _ _ ↦ rfl
        have ha' : a ∈ N 0 := by
          change a ∈ N 0 at ha
          exact ha
        have hb' : b ∈ N 0 := by
          change b ∈ N 0 at hb
          exact hb
        have hleft := Subgroup.commutator_left_isMultiplicative_mod (A₀ := ⊥) (A₁ := N 0)
          (N_A := N 0) (B := N 1) (K := ⁅N 0, W⁆) le_rfl
          (by rw [Subgroup.commutator_bot_left]; exact bot_le)
          le_rfl
          (Subgroup.commutator_mono hW_le0 le_rfl)
          f hfA hfhom hb₀ ⟨a, ha'⟩ ⟨b, hb'⟩
        have heval (g : G) :
            evalAtSlot (.base (.comm .leaf .leaf)) (.inl ⟨0, zero_lt_arity_comm_leaf_leaf⟩) x y g =
              ⁅g, b₀⁆ := by
          rw [evalAtSlot_inl, ExtendedWord.eval_base, OuterCommutatorTree.evalWord_toFreeGroup_comm,
            OuterCommutatorTree.toFreeGroup_leaf, FreeGroup.evalWord_of, FreeGroup.evalWord_of]
          refine congrArg₂ (fun u v : G ↦ ⁅u, v⁆) ?_ ?_
          · change Function.update x ⟨0, zero_lt_arity_comm_leaf_leaf⟩ g
                ⟨0, zero_lt_arity_comm_leaf_leaf⟩ = g
            rw [Function.update_self]
          · change Function.update x ⟨0, zero_lt_arity_comm_leaf_leaf⟩ g
                ⟨1, one_lt_arity_comm_leaf_leaf⟩ = b₀
            rw [Function.update_apply]
            simp only [show (⟨1, one_lt_arity_comm_leaf_leaf⟩ :
              Fin (OuterCommutatorTree.comm .leaf .leaf).arity) ≠
              ⟨0, zero_lt_arity_comm_leaf_leaf⟩ by decide, ↓reduceIte]
            rfl
        rw [heval, heval, heval]
        simpa only [f, Subgroup.coe_mul, QuotientGroup.mk_mul] using hleft }

end Papers.arxiv_2404_00023

end
