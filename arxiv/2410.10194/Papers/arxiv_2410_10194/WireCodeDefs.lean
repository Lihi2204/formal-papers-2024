module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouédyn Baspin, Dominic Williamson, "Wire
   Codes", arXiv:2410.10194, https://arxiv.org/abs/2410.10194, DOI:
   https://doi.org/10.22331/q-2026-04-24-2083. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10194.SubsystemCode

/-!
# Wire Code Architecture: Check Trees, $P$-Branches, Weight and Degree Bounds

This module defines the general tree-and-branch wire code construction unifying all wire code
constructions in Baspin–Williamson (`arXiv:2410.10194`), proves its exact qubit count, check-weight
bound (`≤ 3`), multi-qubit degree bound (`≤ 3`, excluding single-qubit checks), and fundamental
check-product identities.

## Main definitions

* `Papers.arxiv_2410_10194.CheckTree`: rooted tree on `Fin (numAnc + 1)` modeling the
  check-ancilla gadget $\Gamma_s^{\mathrm{anc}}$ of a stabilizer check.
* `Papers.arxiv_2410_10194.WireCodeSpec`: specification of $P$-branch copy lengths
  (Definition `def:branch`), copy-qubit attachment indices, check trees, and port nodes.
* `Papers.arxiv_2410_10194.WireQubit`, `Papers.arxiv_2410_10194.WireCheck`,
  `Papers.arxiv_2410_10194.WireCodeSpec.toPresentedSubsystemCode`: qubit register
  (`data ∪ copy ∪ anc`), gauge checks
  ($\Gamma^{\mathrm{single\text{-}site}} \cup \Gamma^{\mathrm{copy}} \cup \Gamma^{\mathrm{anc}}$),
  and resulting check-presented subsystem code.

## Main results

* `Papers.arxiv_2410_10194.CheckTree.existsUnique_nodeParity_eq`: existence and uniqueness of a
  tree ancilla $X$-assignment matching balanced node parities.
* `Papers.arxiv_2410_10194.CheckTree.exists_edgeInCut_of_nonempty_of_ne_univ`: every proper
  nonempty cut of a check tree has at least one boundary ancilla edge.
* `Papers.arxiv_2410_10194.WireCodeSpec.card_wireQubit`: exact qubit count formula.
* `Papers.arxiv_2410_10194.WireCodeSpec.hasMaxWeight_three` and
  `Papers.arxiv_2410_10194.WireCodeSpec.hasMaxMultiQubitDegree_three`: weight-3 and
  multi-qubit-degree-3 guarantees.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.10194`), Section 2.1,
Definition `def:branch` (lines 480–483), and Section 3 setup (lines 906–920).
-/

public section

noncomputable section

open Finset Submodule InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2410_10194

private lemma zmod2_add_self_w (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod2_add_eq_zero_iff_w (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

/-- Single-qubit binary symplectic inner product `u.1 * v.2 + u.2 * v.1` over `ZMod 2`. -/
def symp1 (u v : ZMod 2 × ZMod 2) : ZMod 2 :=
  u.1 * v.2 + u.2 * v.1

theorem symp1_eq (u v : ZMod 2 × ZMod 2) : symp1 u v = u.1 * v.2 + u.2 * v.1 := by rfl

theorem symp1_zero_left (v : ZMod 2 × ZMod 2) : symp1 0 v = 0 := by simp [symp1]
theorem symp1_zero_right (u : ZMod 2 × ZMod 2) : symp1 u 0 = 0 := by simp [symp1]

theorem symp1_add_left (u₁ u₂ v : ZMod 2 × ZMod 2) :
    symp1 (u₁ + u₂) v = symp1 u₁ v + symp1 u₂ v := by
  simp only [symp1, Prod.fst_add, Prod.snd_add]; ring

theorem symp1_add_right (u v₁ v₂ : ZMod 2 × ZMod 2) :
    symp1 u (v₁ + v₂) = symp1 u v₁ + symp1 u v₂ := by
  simp only [symp1, Prod.fst_add, Prod.snd_add]; ring

theorem symp1_smul_left (c : ZMod 2) (u v : ZMod 2 × ZMod 2) :
    symp1 (c • u) v = c * symp1 u v := by
  simp only [symp1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem symp1_comm (u v : ZMod 2 × ZMod 2) : symp1 u v = symp1 v u := by
  simp only [symp1]; ring

theorem symp1_x_z (x z : ZMod 2) : symp1 (x, 0) (0, z) = x * z := by simp [symp1]
theorem symp1_x_x (x₁ x₂ : ZMod 2) : symp1 (x₁, 0) (x₂, 0) = 0 := by simp [symp1]

/-! ### 1. Rooted check-ancilla trees (`CheckTree`) -/

/-- A rooted tree on `Fin (numAnc + 1)` whose nodes are the checks in $\Gamma_s^{\mathrm{anc}}$
and whose `numAnc` edges (connecting `e.succ` to `parent e.succ`) are the ancilla qubits in
$\mathrm{anc}(s)$. -/
@[ext]
structure CheckTree where
  /-- Number of ancilla qubits (tree edges). -/
  numAnc : ℕ
  /-- Parent pointer on `Fin (numAnc + 1)` with root `0` and strictly decreasing parent index. -/
  parent : Fin (numAnc + 1) → Fin (numAnc + 1)
  /-- The root `0` is its own parent sentinel. -/
  parent_zero : parent 0 = 0
  /-- Every non-root node has strictly smaller parent index. -/
  parent_lt : ∀ v : Fin (numAnc + 1), v ≠ 0 → (parent v).val < v.val

namespace CheckTree

/-- Edge `e : Fin T.numAnc` is incident to node `v : Fin (T.numAnc + 1)`. -/
def incident (T : CheckTree) (v : Fin (T.numAnc + 1)) (e : Fin T.numAnc) : Prop :=
  v = e.succ ∨ v = T.parent e.succ

theorem incident_iff (T : CheckTree) (v : Fin (T.numAnc + 1)) (e : Fin T.numAnc) :
    T.incident v e ↔ v = e.succ ∨ v = T.parent e.succ := Iff.rfl

theorem incident_succ (T : CheckTree) (e : Fin T.numAnc) : T.incident e.succ e := Or.inl rfl

theorem incident_parent (T : CheckTree) (e : Fin T.numAnc) : T.incident (T.parent e.succ) e :=
  Or.inr rfl

theorem not_incident_of_ne {T : CheckTree} {v : Fin (T.numAnc + 1)} {e : Fin T.numAnc}
    (h1 : v ≠ e.succ) (h2 : v ≠ T.parent e.succ) : ¬ T.incident v e := fun hi ↦ hi.elim h1 h2

instance instDecidableIncident (T : CheckTree) (v : Fin (T.numAnc + 1)) (e : Fin T.numAnc) :
    Decidable (T.incident v e) :=
  decidable_of_iff (v = e.succ ∨ v = T.parent e.succ) (T.incident_iff v e).symm

theorem parent_succ_lt (T : CheckTree) (e : Fin T.numAnc) :
    (T.parent e.succ).val < e.succ.val :=
  T.parent_lt e.succ (Fin.succ_ne_zero e)

theorem parent_succ_ne_succ (T : CheckTree) (e : Fin T.numAnc) :
    T.parent e.succ ≠ e.succ :=
  fun h ↦ Nat.lt_irrefl _ (h ▸ T.parent_succ_lt e)

/-- Number of tree edges (ancilla qubits) incident to node `v`. -/
def edgeDeg (T : CheckTree) (v : Fin (T.numAnc + 1)) : ℕ :=
  (Finset.univ.filter fun e : Fin T.numAnc ↦ T.incident v e).card

theorem edgeDeg_eq (T : CheckTree) (v : Fin (T.numAnc + 1)) :
    T.edgeDeg v = (Finset.univ.filter fun e : Fin T.numAnc ↦ T.incident v e).card := by rfl

/-- Boundary parity at node `v` of a `ZMod 2` edge assignment `x : Fin T.numAnc → ZMod 2`. -/
def nodeParity (T : CheckTree) (x : Fin T.numAnc → ZMod 2) (v : Fin (T.numAnc + 1)) : ZMod 2 :=
  ∑ e : Fin T.numAnc, if T.incident v e then x e else 0

theorem nodeParity_eq (T : CheckTree) (x : Fin T.numAnc → ZMod 2) (v : Fin (T.numAnc + 1)) :
    T.nodeParity x v = ∑ e : Fin T.numAnc, if T.incident v e then x e else 0 := by rfl

theorem nodeParity_add (T : CheckTree) (x y : Fin T.numAnc → ZMod 2) (v : Fin (T.numAnc + 1)) :
    T.nodeParity (x + y) v = T.nodeParity x v + T.nodeParity y v := by
  simp only [nodeParity, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

theorem nodeParity_smul (T : CheckTree) (c : ZMod 2) (x : Fin T.numAnc → ZMod 2)
    (v : Fin (T.numAnc + 1)) :
    T.nodeParity (c • x) v = c * T.nodeParity x v := by
  simp only [nodeParity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

/-- Every tree edge contributes twice to the total node parity, so the sum over all nodes is `0`. -/
theorem sum_nodeParity_eq_zero (T : CheckTree) (x : Fin T.numAnc → ZMod 2) :
    ∑ v : Fin (T.numAnc + 1), T.nodeParity x v = 0 := by
  simp only [nodeParity]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hne : e.succ ≠ T.parent e.succ := (T.parent_succ_ne_succ e).symm
  have hpair : (Finset.univ.filter fun v : Fin (T.numAnc + 1) ↦ T.incident v e) =
      {e.succ, T.parent e.succ} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, incident_iff]
  rw [← Finset.sum_filter, hpair, Finset.sum_pair hne]
  exact zmod2_add_self_w _

theorem nodeParity_succ (T : CheckTree) (x : Fin T.numAnc → ZMod 2) (e : Fin T.numAnc) :
    T.nodeParity x e.succ =
      x e + ∑ e' : Fin T.numAnc, if T.parent e'.succ = e.succ then x e' else 0 := by
  rw [nodeParity, ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  have hself : T.incident e.succ e := Or.inl rfl
  simp only [hself, ↓reduceIte]
  congr 1
  have hnot : T.parent e.succ ≠ e.succ := T.parent_succ_ne_succ e
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  simp only [hnot, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  have hne : e' ≠ e := (Finset.mem_erase.mp he').1
  have hsucc_ne : e.succ ≠ e'.succ := fun h ↦ hne (Fin.succ_inj.mp h).symm
  simp only [incident_iff, hsucc_ne, false_or, eq_comm]

/-- Canonical downward-recursive tree boundary solver `solveNodeParity T b`. When `∑ v, b v = 0`,
this is the unique edge assignment `x` satisfying `∀ v, T.nodeParity x v = b v`. -/
def solveNodeParity (T : CheckTree) (b : Fin (T.numAnc + 1) → ZMod 2) :
    Fin T.numAnc → ZMod 2 :=
  fun e ↦
    b e.succ + ∑ e' : Fin T.numAnc,
      if h : T.parent e'.succ = e.succ then
        have _hlt : T.numAnc - e'.val < T.numAnc - e.val := by
          have hlt := T.parent_succ_lt e'
          rw [h] at hlt
          simp only [Fin.val_succ] at hlt
          omega
        solveNodeParity T b e'
      else 0
termination_by e => T.numAnc - e.val

theorem solveNodeParity_spec (T : CheckTree) (b : Fin (T.numAnc + 1) → ZMod 2)
    (e : Fin T.numAnc) :
    T.solveNodeParity b e =
      b e.succ + ∑ e' : Fin T.numAnc,
        if T.parent e'.succ = e.succ then T.solveNodeParity b e' else 0 := by
  conv_lhs => rw [solveNodeParity]
  rfl

theorem nodeParity_solveNodeParity_succ (T : CheckTree) (b : Fin (T.numAnc + 1) → ZMod 2)
    (e : Fin T.numAnc) :
    T.nodeParity (T.solveNodeParity b) e.succ = b e.succ := by
  rw [nodeParity_succ, solveNodeParity_spec, add_assoc, zmod2_add_self_w, add_zero]

theorem nodeParity_solveNodeParity_of_sum_eq_zero (T : CheckTree)
    (b : Fin (T.numAnc + 1) → ZMod 2) (hsum : ∑ v : Fin (T.numAnc + 1), b v = 0)
    (v : Fin (T.numAnc + 1)) :
    T.nodeParity (T.solveNodeParity b) v = b v := by
  refine Fin.cases ?_ (fun e ↦ T.nodeParity_solveNodeParity_succ b e) v
  have h1 := T.sum_nodeParity_eq_zero (T.solveNodeParity b)
  rw [Fin.sum_univ_succ] at h1 hsum
  have htail : ∑ e : Fin T.numAnc, T.nodeParity (T.solveNodeParity b) e.succ =
      ∑ e : Fin T.numAnc, b e.succ :=
    Finset.sum_congr rfl fun e _ ↦ T.nodeParity_solveNodeParity_succ b e
  rw [htail] at h1
  have hadd : T.nodeParity (T.solveNodeParity b) 0 + b 0 = 0 := by
    have := congrArg₂ (· + ·) h1 hsum
    simp only [add_zero] at this
    calc T.nodeParity (T.solveNodeParity b) 0 + b 0
      _ = T.nodeParity (T.solveNodeParity b) 0 + b 0 +
            ((∑ e : Fin T.numAnc, b e.succ) + (∑ e : Fin T.numAnc, b e.succ)) := by
          rw [zmod2_add_self_w, add_zero]
      _ = (T.nodeParity (T.solveNodeParity b) 0 + ∑ e : Fin T.numAnc, b e.succ) +
            (b 0 + ∑ e : Fin T.numAnc, b e.succ) := by ring
      _ = 0 := this
  exact (zmod2_add_eq_zero_iff_w _ _).mp hadd

theorem eq_solveNodeParity_of_nodeParity_eq (T : CheckTree) (x : Fin T.numAnc → ZMod 2)
    (b : Fin (T.numAnc + 1) → ZMod 2) (hx : ∀ e : Fin T.numAnc, T.nodeParity x e.succ = b e.succ) :
    x = T.solveNodeParity b := by
  suffices h : ∀ k : ℕ, ∀ e : Fin T.numAnc, T.numAnc - e.val = k → x e = T.solveNodeParity b e by
    funext e; exact h (T.numAnc - e.val) e rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro e hk
    have h1 := hx e
    rw [nodeParity_succ] at h1
    rw [solveNodeParity_spec]
    have hsum_eq :
        (∑ e' : Fin T.numAnc, if T.parent e'.succ = e.succ then x e' else 0) =
        (∑ e' : Fin T.numAnc, if T.parent e'.succ = e.succ then T.solveNodeParity b e' else 0) := by
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      split_ifs with hp
      · have hlt := T.parent_succ_lt e'
        rw [hp] at hlt
        simp only [Fin.val_succ] at hlt
        exact ih (T.numAnc - e'.val) (by omega) e' rfl
      · rfl
    rw [hsum_eq] at h1
    set s := ∑ e' : Fin T.numAnc, if T.parent e'.succ = e.succ then T.solveNodeParity b e' else 0
    have hadd : x e + (b e.succ + s) = 0 := by
      rw [← h1]
      calc x e + (x e + s + s) = (x e + x e) + (s + s) := by ring
        _ = 0 := by rw [zmod2_add_self_w, zmod2_add_self_w, add_zero]
    exact (zmod2_add_eq_zero_iff_w _ _).mp hadd

theorem solveNodeParity_add (T : CheckTree) (b₁ b₂ : Fin (T.numAnc + 1) → ZMod 2) :
    T.solveNodeParity (b₁ + b₂) = T.solveNodeParity b₁ + T.solveNodeParity b₂ := by
  symm
  refine T.eq_solveNodeParity_of_nodeParity_eq _ (b₁ + b₂) fun e ↦ ?_
  rw [nodeParity_add, nodeParity_solveNodeParity_succ, nodeParity_solveNodeParity_succ,
    Pi.add_apply]

theorem solveNodeParity_smul (T : CheckTree) (c : ZMod 2) (b : Fin (T.numAnc + 1) → ZMod 2) :
    T.solveNodeParity (c • b) = c • T.solveNodeParity b := by
  symm
  refine T.eq_solveNodeParity_of_nodeParity_eq _ (c • b) fun e ↦ ?_
  rw [nodeParity_smul, nodeParity_solveNodeParity_succ, Pi.smul_apply, smul_eq_mul]

/-- Existence and uniqueness of an ancilla $X$-assignment matching prescribed node parities. -/
theorem existsUnique_nodeParity_eq (T : CheckTree) (b : Fin (T.numAnc + 1) → ZMod 2) :
    (∃! x : Fin T.numAnc → ZMod 2, ∀ v, T.nodeParity x v = b v) ↔
      ∑ v : Fin (T.numAnc + 1), b v = 0 := by
  constructor
  · rintro ⟨x, hx, _⟩
    have := T.sum_nodeParity_eq_zero x
    simpa [hx] using this
  · intro hsum
    exact ⟨T.solveNodeParity b,
      fun v ↦ T.nodeParity_solveNodeParity_of_sum_eq_zero b hsum v,
      fun y hy ↦ T.eq_solveNodeParity_of_nodeParity_eq y b fun e ↦ hy e.succ⟩

/-- Any non-trivial proper subset `U` of nodes in `CheckTree` cuts at least one tree edge. -/
theorem exists_edgeInCut_of_nonempty_of_ne_univ (T : CheckTree)
    {U : Finset (Fin (T.numAnc + 1))} (hne : U.Nonempty) (hnu : U ≠ Finset.univ) :
    ∃ e : Fin T.numAnc, (e.succ ∈ U) ≠ (T.parent e.succ ∈ U) := by
  let S : Finset (Fin (T.numAnc + 1)) :=
    Finset.univ.filter fun v ↦ (v ∈ U) ≠ ((0 : Fin (T.numAnc + 1)) ∈ U)
  have hSne : S.Nonempty := by
    by_cases h0 : (0 : Fin (T.numAnc + 1)) ∈ U
    · have hex : ∃ v : Fin (T.numAnc + 1), v ∉ U := by
        by_contra hall
        push Not at hall
        exact hnu (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨v, hv⟩ := hex
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hv, h0]⟩⟩
    · obtain ⟨v, hv⟩ := hne
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hv, h0]⟩⟩
  let v := S.min' hSne
  have hvS : v ∈ S := Finset.min'_mem S hSne
  have hv_diff : (v ∈ U) ≠ ((0 : Fin (T.numAnc + 1)) ∈ U) := (Finset.mem_filter.mp hvS).2
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hv_diff
    exact hv_diff rfl
  let e : Fin T.numAnc := v.pred hv0
  have he_succ : e.succ = v := Fin.succ_pred v hv0
  refine ⟨e, ?_⟩
  rw [he_succ]
  have hp_lt : T.parent v < v := T.parent_lt v hv0
  have hp_notS : T.parent v ∉ S := fun hpS ↦ not_le_of_gt hp_lt (Finset.min'_le S _ hpS)
  have hp_eq : (T.parent v ∈ U) = ((0 : Fin (T.numAnc + 1)) ∈ U) := by
    by_contra hne'
    exact hp_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
  rw [hp_eq]
  exact hv_diff

/-- If a `ZMod 2` function on tree nodes is constant across every tree edge, it is constant
everywhere. -/
theorem const_of_eq_parent (T : CheckTree) (f : Fin (T.numAnc + 1) → ZMod 2)
    (h : ∀ e : Fin T.numAnc, f e.succ = f (T.parent e.succ)) (v : Fin (T.numAnc + 1)) :
    f v = f 0 := by
  suffices hall : ∀ k : ℕ, ∀ w : Fin (T.numAnc + 1), w.val = k → f w = f 0 from hall v.val v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]
    · let e := w.pred hw0
      have he : e.succ = w := Fin.succ_pred w hw0
      rw [← he, h e, he]
      exact ih (T.parent w).val (hw ▸ T.parent_lt w hw0) (T.parent w) rfl

end CheckTree

/-! ### 2. Wire code specification, qubits, and gauge checks -/

/-- General wire code specification for a check-presented stabilizer code `C`:
- for each data qubit `q` and Pauli type `p ∈ {X, Y, Z}`, a $P$-branch of `copyLen q p` copy qubits
  (Definition `def:branch`),
- for each incident check-qubit pair `(s, q)` with `C.pauliAt q s = some p`, an attachment copy
  qubit `attachIdx s q p h : Fin (copyLen q p)`,
- for each stabilizer check `s`, a rooted `CheckTree` `tree s` and port node `portNode s q h`. -/
structure WireCodeSpec {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (C : PresentedStabilizerCode ι κ) where
  /-- Length of the `p`-branch of copy qubits for data qubit `q`. -/
  copyLen : ι → NonTrivPauli → ℕ
  /-- Attachment index on `q`'s `p`-branch where check `s` connects. -/
  attachIdx : ∀ (s : κ) (q : ι) (p : NonTrivPauli), C.pauliAt q s = some p → Fin (copyLen q p)
  /-- Rooted check-ancilla tree implementing check `s`. -/
  tree : κ → CheckTree
  /-- Node in `tree s` to which the port of qubit `q ∈ (C.check s).support` connects. -/
  portNode : ∀ (s : κ) (q : ι), q ∈ (C.check s).support → Fin ((tree s).numAnc + 1)

/-- Qubit register of the wire code: `data`, `copy` ($P$-branches), and `anc` (check trees). -/
inductive WireQubit {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {C : PresentedStabilizerCode ι κ} (spec : WireCodeSpec C)
  | data (q : ι)
  | copy (q : ι) (p : NonTrivPauli) (i : Fin (spec.copyLen q p))
  | anc (s : κ) (e : Fin (spec.tree s).numAnc)

/-- Gauge check index type of the wire code: single-site $X$ checks on copy and ancilla qubits,
two-body $P$-branch copy checks, and $Z$-type check-ancilla tree checks. -/
inductive WireCheck {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {C : PresentedStabilizerCode ι κ} (spec : WireCodeSpec C)
  | singleCopy (q : ι) (p : NonTrivPauli) (i : Fin (spec.copyLen q p))
  | singleAnc (s : κ) (e : Fin (spec.tree s).numAnc)
  | copyCheck (q : ι) (p : NonTrivPauli) (j : Fin (spec.copyLen q p))
  | ancCheck (s : κ) (v : Fin ((spec.tree s).numAnc + 1))

namespace WireCodeSpec

section Base

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {C : PresentedStabilizerCode ι κ}

/-- Explicit equivalence witnessing finiteness and cardinality of `WireQubit spec`. -/
def wireQubitEquiv (spec : WireCodeSpec C) :
    WireQubit spec ≃
      ι ⊕ (Σ q : ι, Σ p : NonTrivPauli, Fin (spec.copyLen q p)) ⊕
        (Σ s : κ, Fin (spec.tree s).numAnc) where
  toFun
    | .data q => Sum.inl q
    | .copy q p i => Sum.inr (Sum.inl ⟨q, p, i⟩)
    | .anc s e => Sum.inr (Sum.inr ⟨s, e⟩)
  invFun
    | Sum.inl q => .data q
    | Sum.inr (Sum.inl ⟨q, p, i⟩) => .copy q p i
    | Sum.inr (Sum.inr ⟨s, e⟩) => .anc s e
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _, _⟩ | ⟨_, _⟩) <;> rfl

/-- Fintype instance on `WireQubit spec`. -/
instance instFintypeWireQubit (spec : WireCodeSpec C) : Fintype (WireQubit spec) :=
  Fintype.ofEquiv _ (wireQubitEquiv spec).symm

/-- DecidableEq instance on `WireQubit spec` (via `wireQubitEquiv`). -/
instance instDecidableEqWireQubit [DecidableEq κ] (spec : WireCodeSpec C) :
    DecidableEq (WireQubit spec) :=
  (wireQubitEquiv spec).decidableEq

/-- Exact qubit count $n_{\mathrm{wire}} = n + \sum_{q, p} L_{q, p} + \sum_s |\mathrm{anc}(s)|$. -/
theorem card_wireQubit (spec : WireCodeSpec C) :
    Fintype.card (WireQubit spec) =
      Fintype.card ι + (∑ q : ι, ∑ p : NonTrivPauli, spec.copyLen q p) +
        ∑ s : κ, (spec.tree s).numAnc := by
  rw [Fintype.card_congr (wireQubitEquiv spec), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_sigma, Fintype.card_fin]
  omega

/-- Explicit equivalence witnessing finiteness of `WireCheck spec`. -/
def wireCheckEquiv (spec : WireCodeSpec C) :
    WireCheck spec ≃
      (Σ q : ι, Σ p : NonTrivPauli, Fin (spec.copyLen q p)) ⊕
        (Σ s : κ, Fin (spec.tree s).numAnc) ⊕
        (Σ q : ι, Σ p : NonTrivPauli, Fin (spec.copyLen q p)) ⊕
        (Σ s : κ, Fin ((spec.tree s).numAnc + 1)) where
  toFun
    | .singleCopy q p i => Sum.inl ⟨q, p, i⟩
    | .singleAnc s e => Sum.inr (Sum.inl ⟨s, e⟩)
    | .copyCheck q p j => Sum.inr (Sum.inr (Sum.inl ⟨q, p, j⟩))
    | .ancCheck s v => Sum.inr (Sum.inr (Sum.inr ⟨s, v⟩))
  invFun
    | Sum.inl ⟨q, p, i⟩ => .singleCopy q p i
    | Sum.inr (Sum.inl ⟨s, e⟩) => .singleAnc s e
    | Sum.inr (Sum.inr (Sum.inl ⟨q, p, j⟩)) => .copyCheck q p j
    | Sum.inr (Sum.inr (Sum.inr ⟨s, v⟩)) => .ancCheck s v
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩) <;> rfl

/-- Fintype instance on `WireCheck spec`. -/
instance instFintypeWireCheck (spec : WireCodeSpec C) : Fintype (WireCheck spec) :=
  Fintype.ofEquiv _ (wireCheckEquiv spec).symm

/-- DecidableEq instance on `WireCheck spec`. -/
instance instDecidableEqWireCheck (spec : WireCodeSpec C) :
    DecidableEq (WireCheck spec) :=
  fun a b ↦ Classical.propDecidable (a = b)

/-- Predicate: check `s` connects data qubit `q` (with Pauli type `p`) to copy qubit `i` and
tree node `v`. -/
def isPortAt (spec : WireCodeSpec C) (s : κ) (v : Fin ((spec.tree s).numAnc + 1))
    (q : ι) (p : NonTrivPauli) (i : Fin (spec.copyLen q p)) : Prop :=
  ∃ h : C.pauliAt q s = some p,
    spec.attachIdx s q p h = i ∧
      spec.portNode s q (C.pauliAt_isSome_iff.mp (by rw [h]; rfl)) = v

theorem isPortAt_iff (spec : WireCodeSpec C) (s : κ) (v : Fin ((spec.tree s).numAnc + 1))
    (q : ι) (p : NonTrivPauli) (i : Fin (spec.copyLen q p)) :
    spec.isPortAt s v q p i ↔
      ∃ h : C.pauliAt q s = some p,
        spec.attachIdx s q p h = i ∧
          spec.portNode s q (C.pauliAt_isSome_iff.mp (by rw [h]; rfl)) = v := Iff.rfl

instance instDecidableIsPortAt (spec : WireCodeSpec C) (s : κ)
    (v : Fin ((spec.tree s).numAnc + 1)) (q : ι) (p : NonTrivPauli)
    (i : Fin (spec.copyLen q p)) : Decidable (spec.isPortAt s v q p i) :=
  decidable_of_iff
    (∃ h : C.pauliAt q s = some p,
      spec.attachIdx s q p h = i ∧
        spec.portNode s q (C.pauliAt_isSome_iff.mp (by rw [h]; rfl)) = v)
    (spec.isPortAt_iff s v q p i).symm

/-- Predicate: check `s` attaches to copy qubit `(q, p, i)` (at some tree node). -/
def isPortCopy (spec : WireCodeSpec C) (s : κ) (q : ι) (p : NonTrivPauli)
    (i : Fin (spec.copyLen q p)) : Prop :=
  ∃ h : C.pauliAt q s = some p, spec.attachIdx s q p h = i

theorem isPortCopy_iff (spec : WireCodeSpec C) (s : κ) (q : ι) (p : NonTrivPauli)
    (i : Fin (spec.copyLen q p)) :
    spec.isPortCopy s q p i ↔ ∃ h : C.pauliAt q s = some p, spec.attachIdx s q p h = i := Iff.rfl

instance instDecidableIsPortCopy (spec : WireCodeSpec C) (s : κ) (q : ι) (p : NonTrivPauli)
    (i : Fin (spec.copyLen q p)) : Decidable (spec.isPortCopy s q p i) :=
  decidable_of_iff
    (∃ h : C.pauliAt q s = some p, spec.attachIdx s q p h = i)
    (spec.isPortCopy_iff s q p i).symm

/-- Helper: symplectic inner product on `WireQubit spec` decomposes over `data`, `copy`, `anc`. -/
theorem symplecticInner_wireQubit (spec : WireCodeSpec C)
    (u v : WireQubit spec → ZMod 2 × ZMod 2) :
    PauliOp.symplecticInner u v =
      (∑ q : ι, symp1 (u (.data q)) (v (.data q))) +
      (∑ q : ι, ∑ p : NonTrivPauli, ∑ i : Fin (spec.copyLen q p),
        symp1 (u (.copy q p i)) (v (.copy q p i))) +
      (∑ s : κ, ∑ e : Fin (spec.tree s).numAnc,
        symp1 (u (.anc s e)) (v (.anc s e))) := by
  rw [PauliOp.symplecticInner_def]
  have hsum := Fintype.sum_equiv (wireQubitEquiv spec)
    (fun r : WireQubit spec ↦ (u r).1 * (v r).2 + (u r).2 * (v r).1)
    (fun x ↦ symp1 (u ((wireQubitEquiv spec).symm x)) (v ((wireQubitEquiv spec).symm x)))
    (fun r ↦ by simp [symp1])
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [Fintype.sum_sigma, wireQubitEquiv, Equiv.coe_fn_symm_mk]
  ring

/-- Decompose any finite sum over `WireCheck spec` into its four check families. -/
theorem sum_wireCheck (spec : WireCodeSpec C) {M : Type*} [AddCommMonoid M]
    (f : WireCheck spec → M) :
    ∑ g : WireCheck spec, f g =
      (∑ q : ι, ∑ p : NonTrivPauli, ∑ i : Fin (spec.copyLen q p), f (.singleCopy q p i)) +
      (∑ s : κ, ∑ e : Fin (spec.tree s).numAnc, f (.singleAnc s e)) +
      (∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (spec.copyLen q p), f (.copyCheck q p j)) +
      (∑ s : κ, ∑ v : Fin ((spec.tree s).numAnc + 1), f (.ancCheck s v)) := by
  have hsum := Fintype.sum_equiv (wireCheckEquiv spec) f
    (fun x ↦ f ((wireCheckEquiv spec).symm x)) (fun g ↦ by simp)
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [Fintype.sum_sigma, wireCheckEquiv, Equiv.coe_fn_symm_mk]
  ac_rfl

/-- Node parity demand induced on `tree s` by a data symplectic vector `v : ι → ZMod 2 × ZMod 2`. -/
def nodeDemand (spec : WireCodeSpec C) (v : ι → ZMod 2 × ZMod 2) (s : κ)
    (w : Fin ((spec.tree s).numAnc + 1)) : ZMod 2 :=
  ∑ q : ι,
    if h : q ∈ (C.check s).support then
      if spec.portNode s q h = w then symp1 (v q) ((C.check s).symplecticVec q) else 0
    else 0

theorem nodeDemand_eq (spec : WireCodeSpec C) (v : ι → ZMod 2 × ZMod 2) (s : κ)
    (w : Fin ((spec.tree s).numAnc + 1)) :
    spec.nodeDemand v s w =
      ∑ q : ι,
        if h : q ∈ (C.check s).support then
          if spec.portNode s q h = w then symp1 (v q) ((C.check s).symplecticVec q) else 0
        else 0 := by rfl

theorem sum_nodeDemand (spec : WireCodeSpec C) (v : ι → ZMod 2 × ZMod 2) (s : κ) :
    ∑ w : Fin ((spec.tree s).numAnc + 1), spec.nodeDemand v s w =
      PauliOp.symplecticInner v (C.check s).symplecticVec := by
  simp only [nodeDemand]
  rw [Finset.sum_comm, PauliOp.symplecticInner_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases h : q ∈ (C.check s).support
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_ite_eq]
    simp [symp1]
  · simp only [h, ↓reduceDIte, Finset.sum_const_zero]
    have hz : (C.check s).symplecticVec q = 0 := by
      by_contra hne
      exact h (PauliOp.mem_support_iff_symplecticVec_ne_zero.mpr hne)
    rw [hz]; simp

theorem nodeDemand_add (spec : WireCodeSpec C) (v₁ v₂ : ι → ZMod 2 × ZMod 2) (s : κ) :
    spec.nodeDemand (v₁ + v₂) s = spec.nodeDemand v₁ s + spec.nodeDemand v₂ s := by
  funext w
  simp only [nodeDemand, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs
  · exact symp1_add_left _ _ _
  · simp
  · simp

theorem nodeDemand_smul (spec : WireCodeSpec C) (c : ZMod 2) (v : ι → ZMod 2 × ZMod 2) (s : κ) :
    spec.nodeDemand (c • v) s = c • spec.nodeDemand v s := by
  funext w
  simp only [nodeDemand, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs
  · exact symp1_smul_left _ _ _
  · simp
  · simp

end Base

section Checks

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {C : PresentedStabilizerCode ι κ}

/-- Pauli operator for the `j`-th check on the `p`-branch of data qubit `q`:
`P_q ⊗ Z_{(q, p, 0)}` for `j = 0`, and `Z_{(q, p, j-1)} ⊗ Z_{(q, p, j)}` for `j ≥ 1`. -/
def copyCheckOp (spec : WireCodeSpec C) (q : ι) (p : NonTrivPauli)
    (j : Fin (spec.copyLen q p)) : PauliOp (WireQubit spec) :=
  if hj : j.val = 0 then
    ⟨0,
      fun r ↦ if r = .data q then p.toSymp.1 else 0,
      fun r ↦ if r = .data q then p.toSymp.2 else if r = .copy q p j then 1 else 0⟩
  else
    let jPrev : Fin (spec.copyLen q p) := ⟨j.val - 1, by omega⟩
    ⟨0,
      0,
      fun r ↦ if r = .copy q p jPrev ∨ r = .copy q p j then 1 else 0⟩

/-- Pauli operator for node `v` of check tree `tree s`: pure $Z$-type acting on ports assigned to
`v` and on ancilla edges incident to `v`. -/
def ancCheckOp (spec : WireCodeSpec C) (s : κ) (v : Fin ((spec.tree s).numAnc + 1)) :
    PauliOp (WireQubit spec) :=
  ⟨0,
    0,
    fun r ↦ match r with
      | .data _ => 0
      | .copy q p i => if spec.isPortAt s v q p i then 1 else 0
      | .anc s' e => if h : s' = s then if (spec.tree s).incident v (h ▸ e) then 1 else 0 else 0⟩

/-- Gauge check operator associated to each `WireCheck spec`. -/
def wireCheckOp (spec : WireCodeSpec C) : WireCheck spec → PauliOp (WireQubit spec)
  | .singleCopy q p i => NonTrivPauli.singleOp (.copy q p i) .X
  | .singleAnc s e => NonTrivPauli.singleOp (.anc s e) .X
  | .copyCheck q p j => spec.copyCheckOp q p j
  | .ancCheck s v => spec.ancCheckOp s v

@[simp] theorem wireCheckOp_singleCopy (spec : WireCodeSpec C) (q : ι) (p : NonTrivPauli)
    (i : Fin (spec.copyLen q p)) :
    spec.wireCheckOp (.singleCopy q p i) = NonTrivPauli.singleOp (.copy q p i) .X := by rfl

@[simp] theorem wireCheckOp_singleAnc (spec : WireCodeSpec C) (s : κ)
    (e : Fin (spec.tree s).numAnc) :
    spec.wireCheckOp (.singleAnc s e) = NonTrivPauli.singleOp (.anc s e) .X := by rfl

@[simp] theorem wireCheckOp_copyCheck (spec : WireCodeSpec C) (q : ι) (p : NonTrivPauli)
    (j : Fin (spec.copyLen q p)) :
    spec.wireCheckOp (.copyCheck q p j) = spec.copyCheckOp q p j := by rfl

@[simp] theorem wireCheckOp_ancCheck (spec : WireCodeSpec C) (s : κ)
    (v : Fin ((spec.tree s).numAnc + 1)) :
    spec.wireCheckOp (.ancCheck s v) = spec.ancCheckOp s v := by rfl

/-- The check-presented subsystem wire code induced by `spec`. -/
def toPresentedSubsystemCode (spec : WireCodeSpec C) :
    PresentedSubsystemCode (WireQubit spec) (WireCheck spec) where
  check := spec.wireCheckOp

@[simp] theorem check_toPresentedSubsystemCode (spec : WireCodeSpec C) (g : WireCheck spec) :
    spec.toPresentedSubsystemCode.check g = spec.wireCheckOp g := by rfl

/-! #### Basic symplectic-vector and support formulas -/

theorem symplecticVec_copyCheckOp_zero (spec : WireCodeSpec C) (q : ι) (p : NonTrivPauli)
    (j : Fin (spec.copyLen q p)) (hj : j.val = 0) (r : WireQubit spec) :
    (spec.copyCheckOp q p j).symplecticVec r =
      if r = .data q then p.toSymp
      else if r = .copy q p j then (0, 1) else 0 := by
  rw [PauliOp.symplecticVec_apply]
  unfold copyCheckOp
  simp only [hj, ↓reduceDIte]
  by_cases h1 : r = .data q
  · subst h1; simp
  · by_cases h2 : r = .copy q p j
    · subst h2; simp
    · simp [h1, h2]

theorem symplecticVec_copyCheckOp_pos (spec : WireCodeSpec C) (q : ι) (p : NonTrivPauli)
    (j : Fin (spec.copyLen q p)) (hj : j.val ≠ 0) (r : WireQubit spec) :
    (spec.copyCheckOp q p j).symplecticVec r =
      if r = .copy q p ⟨j.val - 1, by omega⟩ ∨ r = .copy q p j then (0, 1) else 0 := by
  rw [PauliOp.symplecticVec_apply]
  unfold copyCheckOp
  simp only [hj, ↓reduceDIte, Pi.zero_apply]
  split_ifs <;> rfl

theorem support_copyCheckOp_zero (spec : WireCodeSpec C) (q : ι) (p : NonTrivPauli)
    (j : Fin (spec.copyLen q p)) (hj : j.val = 0) :
    (spec.copyCheckOp q p j).support = {.data q, .copy q p j} := by
  ext r
  rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, symplecticVec_copyCheckOp_zero _ _ _ _ hj]
  by_cases h1 : r = .data q
  · subst h1; simp [p.toSymp_ne_zero]
  · by_cases h2 : r = .copy q p j
    · subst h2; simp
    · simp [h1, h2]

theorem support_copyCheckOp_pos (spec : WireCodeSpec C) (q : ι) (p : NonTrivPauli)
    (j : Fin (spec.copyLen q p)) (hj : j.val ≠ 0) :
    (spec.copyCheckOp q p j).support = {.copy q p ⟨j.val - 1, by omega⟩, .copy q p j} := by
  ext r
  rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, symplecticVec_copyCheckOp_pos _ _ _ _ hj]
  by_cases h : r = .copy q p ⟨j.val - 1, by omega⟩ ∨ r = .copy q p j
  · rcases h with h1 | h2
    · subst h1; simp
    · subst h2; simp
  · push Not at h
    simp [h.1, h.2]

theorem weight_copyCheckOp (spec : WireCodeSpec C) (q : ι) (p : NonTrivPauli)
    (j : Fin (spec.copyLen q p)) : (spec.copyCheckOp q p j).weight = 2 := by
  rw [PauliOp.weight_def]
  by_cases hj : j.val = 0
  · rw [support_copyCheckOp_zero _ _ _ _ hj, Finset.card_pair]
    intro h; cases h
  · rw [support_copyCheckOp_pos _ _ _ _ hj, Finset.card_pair]
    intro h
    have hv : j.val - 1 = j.val :=
      congrArg Fin.val (eq_of_heq (WireQubit.copy.inj h).2.2)
    omega

theorem symplecticVec_ancCheckOp_data (spec : WireCodeSpec C) (s : κ)
    (v : Fin ((spec.tree s).numAnc + 1)) (q : ι) :
    (spec.ancCheckOp s v).symplecticVec (.data q) = 0 := by
  rw [PauliOp.symplecticVec_apply]; rfl

theorem symplecticVec_ancCheckOp_copy (spec : WireCodeSpec C) (s : κ)
    (v : Fin ((spec.tree s).numAnc + 1)) (q : ι) (p : NonTrivPauli)
    (i : Fin (spec.copyLen q p)) :
    (spec.ancCheckOp s v).symplecticVec (.copy q p i) =
      (0, if spec.isPortAt s v q p i then 1 else 0) := by
  rw [PauliOp.symplecticVec_apply]; rfl

theorem symplecticVec_ancCheckOp_anc (spec : WireCodeSpec C) (s s' : κ)
    (v : Fin ((spec.tree s).numAnc + 1)) (e : Fin (spec.tree s').numAnc) :
    (spec.ancCheckOp s v).symplecticVec (.anc s' e) =
      (0, if h : s' = s then if (spec.tree s).incident v (h ▸ e) then 1 else 0 else 0) := by
  rw [PauliOp.symplecticVec_apply]; rfl

theorem mem_support_ancCheckOp_iff (spec : WireCodeSpec C) (s : κ)
    (v : Fin ((spec.tree s).numAnc + 1)) (r : WireQubit spec) :
    r ∈ (spec.ancCheckOp s v).support ↔
      (∃ q p i, r = .copy q p i ∧ spec.isPortAt s v q p i) ∨
      (∃ e : Fin (spec.tree s).numAnc, r = .anc s e ∧ (spec.tree s).incident v e) := by
  rw [PauliOp.mem_support_iff_symplecticVec_ne_zero]
  cases r with
  | data q =>
    rw [symplecticVec_ancCheckOp_data]; simp
  | copy q p i =>
    rw [symplecticVec_ancCheckOp_copy]
    constructor
    · intro h
      left
      refine ⟨q, p, i, rfl, ?_⟩
      by_contra hn; simp [hn] at h
    · rintro (⟨q', p', i', heq, hp⟩ | ⟨e, heq, _⟩)
      · cases heq; simp [hp]
      · cases heq
  | anc s' e' =>
    rw [symplecticVec_ancCheckOp_anc]
    constructor
    · intro h
      right
      by_cases hs : s' = s
      · subst hs
        refine ⟨e', rfl, ?_⟩
        by_contra hn; simp [hn] at h
      · simp [hs] at h
    · rintro (⟨_, _, _, heq, _⟩ | ⟨e, heq, hinc⟩)
      · cases heq
      · cases heq; simp [hinc]

/-! ### 3. Weight and multi-qubit degree bounds -/

/-- Number of input data-qubit ports of check `s` attached to tree node `v`. -/
def portDeg (spec : WireCodeSpec C) (s : κ) (v : Fin ((spec.tree s).numAnc + 1)) : ℕ :=
  (Finset.univ.filter fun q : ι ↦
    ∃ h : q ∈ (C.check s).support, spec.portNode s q h = v).card

omit [DecidableEq κ] in
theorem portDeg_eq (spec : WireCodeSpec C) (s : κ) (v : Fin ((spec.tree s).numAnc + 1)) :
    spec.portDeg s v =
      (Finset.univ.filter fun q : ι ↦
        ∃ h : q ∈ (C.check s).support, spec.portNode s q h = v).card := by rfl

/-- Exact check weight of `ancCheckOp s v`: number of attached ports plus incident tree edges. -/
theorem weight_ancCheckOp (spec : WireCodeSpec C) (s : κ) (v : Fin ((spec.tree s).numAnc + 1)) :
    (spec.ancCheckOp s v).weight = spec.portDeg s v + (spec.tree s).edgeDeg v := by
  rw [PauliOp.weight_def]
  let copySupp : Finset (WireQubit spec) :=
    (Finset.univ.filter fun q : ι ↦
        ∃ h : q ∈ (C.check s).support, spec.portNode s q h = v).attach.image
      fun ⟨q, hq⟩ ↦
        let hsup : q ∈ (C.check s).support := (Finset.mem_filter.mp hq).2.1
        let hp := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr hsup)
        WireQubit.copy q hp.choose (spec.attachIdx s q hp.choose hp.choose_spec)
  let ancSupp : Finset (WireQubit spec) :=
    (Finset.univ.filter fun e : Fin (spec.tree s).numAnc ↦ (spec.tree s).incident v e).image
      fun e ↦ WireQubit.anc s e
  have hdisj : Disjoint copySupp ancSupp := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hr1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hr2
    cases heq
  have heq : (spec.ancCheckOp s v).support = copySupp ∪ ancSupp := by
    ext r
    rw [mem_support_ancCheckOp_iff, Finset.mem_union]
    constructor
    · rintro (⟨q, p, i, rfl, hpa, hi, hv⟩ | ⟨e, rfl, hinc⟩)
      · left
        have hsup : q ∈ (C.check s).support := C.pauliAt_isSome_iff.mp (by rw [hpa]; rfl)
        have hqf : q ∈ Finset.univ.filter fun q : ι ↦
            ∃ h : q ∈ (C.check s).support, spec.portNode s q h = v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ q, hsup, hv⟩
        refine Finset.mem_image.mpr ⟨⟨q, hqf⟩, Finset.mem_attach _ _, ?_⟩
        dsimp only
        have hp_eq :
            (Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr hsup)).choose = p := by
          have hspec := (Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr hsup)).choose_spec
          exact Option.some.inj (hspec.symm.trans hpa)
        subst hp_eq
        rw [hi]
      · right
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hinc⟩, rfl⟩
    · rintro (hc | ha)
      · left
        obtain ⟨⟨q, hqf⟩, _, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hsup, hv⟩ := (Finset.mem_filter.mp hqf).2
        let hp := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr hsup)
        exact ⟨q, hp.choose, spec.attachIdx s q hp.choose hp.choose_spec, rfl,
          hp.choose_spec, rfl, hv⟩
      · right
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨e, rfl, (Finset.mem_filter.mp he).2⟩
  have hcopyCard : copySupp.card = spec.portDeg s v := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach]; rfl
    · rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ h
      exact Subtype.ext (WireQubit.copy.inj h).1
  have hancCard : ancSupp.card = (spec.tree s).edgeDeg v := by
    rw [Finset.card_image_of_injective]
    · rfl
    · intro e₁ e₂ h
      exact eq_of_heq (WireQubit.anc.inj h).2
  rw [heq, Finset.card_union_of_disjoint hdisj, hcopyCard, hancCard]

/-- If every check tree node has `portDeg + edgeDeg ≤ 3`, max check weight is `≤ 3`. -/
theorem hasMaxWeight_three (spec : WireCodeSpec C)
    (hnode : ∀ s : κ, ∀ v : Fin ((spec.tree s).numAnc + 1),
      spec.portDeg s v + (spec.tree s).edgeDeg v ≤ 3) :
    spec.toPresentedSubsystemCode.HasMaxWeight 3 := by
  rw [PresentedSubsystemCode.hasMaxWeight_iff]
  intro g
  rw [check_toPresentedSubsystemCode]
  cases g with
  | singleCopy q p i =>
    rw [wireCheckOp, NonTrivPauli.weight_singleOp]; omega
  | singleAnc s e =>
    rw [wireCheckOp, NonTrivPauli.weight_singleOp]; omega
  | copyCheck q p j =>
    rw [wireCheckOp, weight_copyCheckOp]; omega
  | ancCheck s v =>
    rw [wireCheckOp, weight_ancCheckOp]
    exact hnode s v

/-- Injectivity condition on copy-qubit attachments: at most one check `s` connects to each
copy qubit `(q, p, i)`. -/
def AttachInjective (spec : WireCodeSpec C) : Prop :=
  ∀ (q : ι) (p : NonTrivPauli) (s₁ s₂ : κ) (h₁ : C.pauliAt q s₁ = some p)
    (h₂ : C.pauliAt q s₂ = some p),
    spec.attachIdx s₁ q p h₁ = spec.attachIdx s₂ q p h₂ → s₁ = s₂

omit [DecidableEq κ] in
theorem attachInjective_iff (spec : WireCodeSpec C) :
    spec.AttachInjective ↔
      ∀ (q : ι) (p : NonTrivPauli) (s₁ s₂ : κ) (h₁ : C.pauliAt q s₁ = some p)
        (h₂ : C.pauliAt q s₂ = some p),
        spec.attachIdx s₁ q p h₁ = spec.attachIdx s₂ q p h₂ → s₁ = s₂ := by rfl

/-- Every wire code with injective copy attachments has multi-qubit degree at most `3`
(excluding single-qubit gauge checks). -/
theorem hasMaxMultiQubitDegree_three (spec : WireCodeSpec C) (hinj : spec.AttachInjective) :
    spec.toPresentedSubsystemCode.HasMaxMultiQubitDegree 3 := by
  classical
  rw [PresentedSubsystemCode.hasMaxMultiQubitDegree_iff]
  intro r
  rw [PresentedSubsystemCode.multiQubitDegree_eq]
  cases r with
  | data q =>
    let S : Finset (WireCheck spec) :=
      Finset.univ.biUnion fun p : NonTrivPauli ↦
        if h : 0 < spec.copyLen q p then {WireCheck.copyCheck q p ⟨0, h⟩} else ∅
    have hsub :
        (Finset.univ.filter fun g : WireCheck spec ↦
          WireQubit.data q ∈ (spec.toPresentedSubsystemCode.check g).support ∧
            2 ≤ (spec.toPresentedSubsystemCode.check g).weight) ⊆ S := by
      intro g hg
      obtain ⟨hmem, hwt⟩ := (Finset.mem_filter.mp hg).2
      rw [check_toPresentedSubsystemCode] at hmem hwt
      cases g with
      | singleCopy q' p' i' =>
        rw [wireCheckOp, NonTrivPauli.weight_singleOp] at hwt; omega
      | singleAnc s' e' =>
        rw [wireCheckOp, NonTrivPauli.weight_singleOp] at hwt; omega
      | ancCheck s' v' =>
        rw [wireCheckOp, PauliOp.mem_support_iff_symplecticVec_ne_zero,
          symplecticVec_ancCheckOp_data] at hmem
        exact (hmem rfl).elim
      | copyCheck q' p' j' =>
        rw [wireCheckOp] at hmem
        by_cases hj : j'.val = 0
        · rw [support_copyCheckOp_zero _ _ _ _ hj, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · cases h1
            have hpos : 0 < spec.copyLen q p' := hj ▸ j'.isLt
            refine Finset.mem_biUnion.mpr ⟨p', Finset.mem_univ p', ?_⟩
            simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
            congr 1; exact Fin.ext hj
          · cases h2
        · rw [support_copyCheckOp_pos _ _ _ _ hj, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h <;> cases h
    have hScard : S.card ≤ 3 := by
      calc S.card
        _ ≤ ∑ p : NonTrivPauli,
              (if h : 0 < spec.copyLen q p then ({WireCheck.copyCheck q p ⟨0, h⟩} : Finset _).card
               else (∅ : Finset (WireCheck spec)).card) := by
            refine Finset.card_biUnion_le.trans ?_
            refine Finset.sum_le_sum fun p _ ↦ ?_
            split_ifs <;> rfl
        _ ≤ ∑ _p : NonTrivPauli, 1 := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            split_ifs <;> simp
        _ = 3 := by simp
    exact (Finset.card_le_card hsub).trans hScard
  | anc s e =>
    let S : Finset (WireCheck spec) :=
      {WireCheck.ancCheck s e.succ, WireCheck.ancCheck s ((spec.tree s).parent e.succ)}
    have hsub :
        (Finset.univ.filter fun g : WireCheck spec ↦
          WireQubit.anc s e ∈ (spec.toPresentedSubsystemCode.check g).support ∧
            2 ≤ (spec.toPresentedSubsystemCode.check g).weight) ⊆ S := by
      intro g hg
      obtain ⟨hmem, hwt⟩ := (Finset.mem_filter.mp hg).2
      rw [check_toPresentedSubsystemCode] at hmem hwt
      cases g with
      | singleCopy q' p' i' =>
        rw [wireCheckOp, NonTrivPauli.weight_singleOp] at hwt; omega
      | singleAnc s' e' =>
        rw [wireCheckOp, NonTrivPauli.weight_singleOp] at hwt; omega
      | copyCheck q' p' j' =>
        rw [wireCheckOp] at hmem
        by_cases hj : j'.val = 0
        · rw [support_copyCheckOp_zero _ _ _ _ hj, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h <;> cases h
        · rw [support_copyCheckOp_pos _ _ _ _ hj, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h <;> cases h
      | ancCheck s' v' =>
        rw [wireCheckOp, mem_support_ancCheckOp_iff] at hmem
        rcases hmem with ⟨_, _, _, heq, _⟩ | ⟨e', heq, hinc⟩
        · cases heq
        · cases heq
          rcases hinc with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega))
  | copy q p i =>
    let S_copy : Finset (WireCheck spec) :=
      {WireCheck.copyCheck q p i} ∪
        (if h : i.val + 1 < spec.copyLen q p then {WireCheck.copyCheck q p ⟨i.val + 1, h⟩} else ∅)
    let S_anc : Finset (WireCheck spec) :=
      Finset.univ.filter fun g : WireCheck spec ↦
        match g with
        | .ancCheck s v => spec.isPortAt s v q p i
        | _ => False
    have hsub :
        (Finset.univ.filter fun g : WireCheck spec ↦
          WireQubit.copy q p i ∈ (spec.toPresentedSubsystemCode.check g).support ∧
            2 ≤ (spec.toPresentedSubsystemCode.check g).weight) ⊆ S_copy ∪ S_anc := by
      intro g hg
      obtain ⟨hmem, hwt⟩ := (Finset.mem_filter.mp hg).2
      rw [check_toPresentedSubsystemCode] at hmem hwt
      cases g with
      | singleCopy q' p' i' =>
        rw [wireCheckOp, NonTrivPauli.weight_singleOp] at hwt; omega
      | singleAnc s' e' =>
        rw [wireCheckOp, NonTrivPauli.weight_singleOp] at hwt; omega
      | copyCheck q' p' j' =>
        refine Finset.mem_union_left _ ?_
        rw [wireCheckOp] at hmem
        by_cases hj : j'.val = 0
        · rw [support_copyCheckOp_zero _ _ _ _ hj, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · cases h1
          · cases h2
            exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
        · rw [support_copyCheckOp_pos _ _ _ _ hj, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · have hq : q = q' := (WireQubit.copy.inj h1).1
            have hp : p = p' := (WireQubit.copy.inj h1).2.1
            subst hq; subst hp
            have hval : i.val = j'.val - 1 :=
              congrArg Fin.val (eq_of_heq (WireQubit.copy.inj h1).2.2)
            have hlt : i.val + 1 < spec.copyLen q p := by omega
            refine Finset.mem_union_right _ ?_
            simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · cases h2
            exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      | ancCheck s' v' =>
        refine Finset.mem_union_right _ ?_
        rw [wireCheckOp, mem_support_ancCheckOp_iff] at hmem
        rcases hmem with ⟨q', p', i', heq, hpa⟩ | ⟨_, heq, _⟩
        · cases heq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩
        · cases heq
    have hcopyCard : S_copy.card ≤ 2 := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_singleton]
      split_ifs <;> simp
    have hancCard : S_anc.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro g₁ hg₁ g₂ hg₂
      have h1 := (Finset.mem_filter.mp hg₁).2
      have h2 := (Finset.mem_filter.mp hg₂).2
      cases g₁ <;> try exact h1.elim
      cases g₂ <;> try exact h2.elim
      rename_i s₁ v₁ s₂ v₂
      obtain ⟨hp₁, ha₁, hv₁⟩ := h1
      obtain ⟨hp₂, ha₂, hv₂⟩ := h2
      have hs : s₁ = s₂ := hinj q p s₁ s₂ hp₁ hp₂ (ha₁.trans ha₂.symm)
      subst hs
      rw [← hv₁, ← hv₂]
    calc (Finset.univ.filter fun g : WireCheck spec ↦
            WireQubit.copy q p i ∈ (spec.toPresentedSubsystemCode.check g).support ∧
              2 ≤ (spec.toPresentedSubsystemCode.check g).weight).card
      _ ≤ (S_copy ∪ S_anc).card := Finset.card_le_card hsub
      _ ≤ S_copy.card + S_anc.card := Finset.card_union_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add hcopyCard hancCard
      _ = 3 := rfl

/-! ### 4. Core telescoping check-product identity (reused in `lem:bare` and check relations) -/

/-- Summing all `ancCheckOp s v` together with the `copyCheckOp` prefix up to `attachIdx s q p h`
on every port of check `s` reproduces `C.check s` on `data` and `0` on `copy ∪ anc`. -/
theorem ancSum_add_copyPrefix_eq (spec : WireCodeSpec C) (s : κ) (r : WireQubit spec) :
    (∑ v : Fin ((spec.tree s).numAnc + 1), (spec.ancCheckOp s v).symplecticVec r) +
      (∑ q : ι, ∑ p : NonTrivPauli,
        if h : C.pauliAt q s = some p then
          ∑ j : Fin (spec.copyLen q p),
            if j.val ≤ (spec.attachIdx s q p h).val then
              (spec.copyCheckOp q p j).symplecticVec r
            else 0
        else 0) =
      match r with
      | .data q => (C.check s).symplecticVec q
      | _ => 0 := by
  cases r with
  | data q =>
    have ha0 : (∑ v : Fin ((spec.tree s).numAnc + 1),
        (spec.ancCheckOp s v).symplecticVec (.data q)) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ symplecticVec_ancCheckOp_data spec s v q
    rw [ha0, zero_add, Finset.sum_eq_single q]
    · by_cases hnone : C.pauliAt q s = none
      · dsimp only
        rw [C.pauliAt_eq_none_iff_symplecticVec_eq_zero.mp hnone]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hnot : C.pauliAt q s ≠ some p := by rw [hnone]; simp
        simp [hnot]
      · let hex := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hnone)
        let p₀ := hex.choose
        have hp₀ : C.pauliAt q s = some p₀ := hex.choose_spec
        rw [Finset.sum_eq_single p₀]
        · simp only [hp₀, ↓reduceDIte]
          let j₀ : Fin (spec.copyLen q p₀) := ⟨0, Nat.pos_of_ne_zero (by
            have := (spec.attachIdx s q p₀ hp₀).isLt; omega)⟩
          rw [Finset.sum_eq_single j₀]
          · simp only [j₀, Nat.zero_le, ↓reduceIte]
            rw [symplecticVec_copyCheckOp_zero _ _ _ _ rfl]
            simp only [↓reduceIte]
            exact (C.pauliAt_eq_some_iff.mp hp₀).symm
          · intro j _ hjne
            have hjpos : j.val ≠ 0 := fun h0 ↦ hjne (Fin.ext h0)
            split_ifs
            · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hjpos]; simp
            · rfl
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro p _ hpne
          have hnot : C.pauliAt q s ≠ some p := by rw [hp₀]; simp [hpne.symm]
          simp [hnot]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · intro q' _ hqne
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      split_ifs with h
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs
        · by_cases hj : j.val = 0
          · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]
            have hne : (WireQubit.data q : WireQubit spec) ≠ .data q' :=
              fun he ↦ hqne (WireQubit.data.inj he).symm
            simp [hne]
          · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]; simp
        · rfl
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  | anc s' e =>
    have hc0 : (∑ q : ι, ∑ p : NonTrivPauli,
        if h : C.pauliAt q s = some p then
          ∑ j : Fin (spec.copyLen q p),
            if j.val ≤ (spec.attachIdx s q p h).val then
              (spec.copyCheckOp q p j).symplecticVec (.anc s' e)
            else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
      split_ifs with h
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs
        · by_cases hj : j.val = 0
          · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]; simp
          · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]; simp
        · rfl
      · rfl
    rw [hc0, add_zero]
    by_cases hs : s' = s
    · subst hs
      have hne : e.succ ≠ (spec.tree s').parent e.succ :=
        ((spec.tree s').parent_succ_ne_succ e).symm
      rw [← Finset.sum_subset
          (Finset.subset_univ ({e.succ, (spec.tree s').parent e.succ} : Finset _))]
      · rw [Finset.sum_pair hne, symplecticVec_ancCheckOp_anc, symplecticVec_ancCheckOp_anc]
        have h1 : (spec.tree s').incident e.succ e := Or.inl rfl
        have h2 : (spec.tree s').incident ((spec.tree s').parent e.succ) e := Or.inr rfl
        simp only [↓reduceDIte, h1, h2, ↓reduceIte]
        ext <;> exact zmod2_add_self_w _
      · intro v _ hv
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        rw [symplecticVec_ancCheckOp_anc]
        have hni : ¬ (spec.tree s').incident v e := fun hi ↦ hi.elim hv.1 hv.2
        simp [hni]
    · refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [symplecticVec_ancCheckOp_anc]; simp [hs]
  | copy q p i =>
    have ha : (∑ v : Fin ((spec.tree s).numAnc + 1),
        (spec.ancCheckOp s v).symplecticVec (.copy q p i)) =
        if spec.isPortCopy s q p i then (0, 1) else 0 := by
      by_cases hpc : spec.isPortCopy s q p i
      · obtain ⟨hp, hi⟩ := hpc
        let v₀ := spec.portNode s q (C.pauliAt_isSome_iff.mp (by rw [hp]; rfl))
        rw [Finset.sum_eq_single v₀]
        · rw [symplecticVec_ancCheckOp_copy]
          have hpa : spec.isPortAt s v₀ q p i := ⟨hp, hi, rfl⟩
          simp [hpa, show spec.isPortCopy s q p i from ⟨hp, hi⟩]
        · intro v _ hvne
          rw [symplecticVec_ancCheckOp_copy]
          have hnot : ¬ spec.isPortAt s v q p i := fun ⟨_, _, hv⟩ ↦ hvne hv.symm
          simp [hnot]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hpc, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [symplecticVec_ancCheckOp_copy]
        have hnot : ¬ spec.isPortAt s v q p i := fun ⟨hp, hi, _⟩ ↦ hpc ⟨hp, hi⟩
        simp [hnot]
    have hc : (∑ q' : ι, ∑ p' : NonTrivPauli,
        if h : C.pauliAt q' s = some p' then
          ∑ j : Fin (spec.copyLen q' p'),
            if j.val ≤ (spec.attachIdx s q' p' h).val then
              (spec.copyCheckOp q' p' j).symplecticVec (.copy q p i)
            else 0
        else 0) = if spec.isPortCopy s q p i then (0, 1) else 0 := by
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · by_cases hp : C.pauliAt q s = some p
          · simp only [hp, ↓reduceDIte]
            let a := spec.attachIdx s q p hp
            by_cases hia : i.val = a.val
            · have hieq : i = a := Fin.ext hia
              have hpc : spec.isPortCopy s q p i := ⟨hp, hieq.symm⟩
              simp only [hpc, ↓reduceIte]
              rw [Finset.sum_eq_single i]
              · have hle_a : i.val ≤ (spec.attachIdx s q p hp).val := by rw [hia]
                simp only [hle_a, ↓reduceIte]
                by_cases hi0 : i.val = 0
                · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hi0]; simp
                · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hi0]; simp
              · intro j _ hjne
                split_ifs with hjle
                · by_cases hj0 : j.val = 0
                  · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj0]
                    have hne : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p j :=
                      fun h ↦ hjne (eq_of_heq (WireQubit.copy.inj h).2.2).symm
                    simp [hne]
                  · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj0]
                    have hne1 : (WireQubit.copy q p i : WireQubit spec) ≠
                        .copy q p ⟨j.val - 1, by omega⟩ := by
                      intro h
                      have hval := congrArg Fin.val (eq_of_heq (WireQubit.copy.inj h).2.2)
                      simp only at hval; omega
                    have hne2 : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p j :=
                      fun h ↦ hjne (eq_of_heq (WireQubit.copy.inj h).2.2).symm
                    simp [hne1, hne2]
                · rfl
              · intro h; exact (h (Finset.mem_univ _)).elim
            · have hnpc : ¬ spec.isPortCopy s q p i :=
                fun ⟨_, hi⟩ ↦ hia (congrArg Fin.val hi).symm
              simp only [hnpc, ↓reduceIte]
              by_cases hilt : i.val < a.val
              · let iNext : Fin (spec.copyLen q p) := ⟨i.val + 1, by omega⟩
                have hne_pair : i ≠ iNext := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [iNext] at this; omega
                rw [← Finset.sum_subset (Finset.subset_univ ({i, iNext} : Finset _))]
                · rw [Finset.sum_pair hne_pair]
                  have hle1 : i.val ≤ (spec.attachIdx s q p hp).val := Nat.le_of_lt hilt
                  have hle2 : iNext.val ≤ (spec.attachIdx s q p hp).val := hilt
                  simp only [hle1, hle2, ↓reduceIte]
                  have hv1 : (spec.copyCheckOp q p i).symplecticVec (.copy q p i) = (0, 1) := by
                    by_cases hi0 : i.val = 0
                    · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hi0]; simp
                    · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hi0]; simp
                  have hv2 :
                      (spec.copyCheckOp q p iNext).symplecticVec (.copy q p i) = (0, 1) := by
                    have hpos : iNext.val ≠ 0 := by dsimp [iNext]; omega
                    rw [symplecticVec_copyCheckOp_pos _ _ _ _ hpos]
                    have hprev : (⟨iNext.val - 1, by omega⟩ : Fin (spec.copyLen q p)) = i :=
                      Fin.ext (by simp [iNext])
                    rw [hprev]; simp
                  rw [hv1, hv2]
                  ext <;> exact zmod2_add_self_w _
                · intro j _ hjnot
                  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
                  split_ifs with hjle
                  · by_cases hj0 : j.val = 0
                    · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj0]
                      have hne : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p j :=
                        fun h ↦ hjnot.1 (eq_of_heq (WireQubit.copy.inj h).2.2).symm
                      simp [hne]
                    · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj0]
                      have hne1 : (WireQubit.copy q p i : WireQubit spec) ≠
                          .copy q p ⟨j.val - 1, by omega⟩ := by
                        intro h
                        have hval := congrArg Fin.val (eq_of_heq (WireQubit.copy.inj h).2.2)
                        simp only at hval
                        exact hjnot.2 (Fin.ext (by dsimp [iNext]; omega))
                      have hne2 : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p j :=
                        fun h ↦ hjnot.1 (eq_of_heq (WireQubit.copy.inj h).2.2).symm
                      simp [hne1, hne2]
                  · rfl
              · refine Finset.sum_eq_zero fun j _ ↦ ?_
                split_ifs with hjle
                · by_cases hj0 : j.val = 0
                  · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj0]
                    have hne : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p j := by
                      intro h
                      have hval := congrArg Fin.val (eq_of_heq (WireQubit.copy.inj h).2.2)
                      omega
                    simp [hne]
                  · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj0]
                    have hne1 : (WireQubit.copy q p i : WireQubit spec) ≠
                        .copy q p ⟨j.val - 1, by omega⟩ := by
                      intro h
                      have hval := congrArg Fin.val (eq_of_heq (WireQubit.copy.inj h).2.2)
                      simp only at hval; omega
                    have hne2 : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p j := by
                      intro h
                      have hval := congrArg Fin.val (eq_of_heq (WireQubit.copy.inj h).2.2)
                      omega
                    simp [hne1, hne2]
                · rfl
          · have hnpc : ¬ spec.isPortCopy s q p i := fun ⟨hp', _⟩ ↦ hp hp'
            simp [hp, hnpc]
        · intro p' _ hpne
          split_ifs with h
          · refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs
            · by_cases hj : j.val = 0
              · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]
                have hne : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p' j :=
                  fun he ↦ hpne (WireQubit.copy.inj he).2.1.symm
                simp [hne]
              · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]
                have hne1 : (WireQubit.copy q p i : WireQubit spec) ≠
                    .copy q p' ⟨j.val - 1, by omega⟩ :=
                  fun he ↦ hpne (WireQubit.copy.inj he).2.1.symm
                have hne2 : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p' j :=
                  fun he ↦ hpne (WireQubit.copy.inj he).2.1.symm
                simp [hne1, hne2]
            · rfl
          · rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro q' _ hqne
        refine Finset.sum_eq_zero fun p' _ ↦ ?_
        split_ifs with h
        · refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs
          · by_cases hj : j.val = 0
            · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]
              have hne : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q' p' j :=
                fun he ↦ hqne (WireQubit.copy.inj he).1.symm
              simp [hne]
            · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]
              have hne1 : (WireQubit.copy q p i : WireQubit spec) ≠
                  .copy q' p' ⟨j.val - 1, by omega⟩ :=
                fun he ↦ hqne (WireQubit.copy.inj he).1.symm
              have hne2 : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q' p' j :=
                fun he ↦ hqne (WireQubit.copy.inj he).1.symm
              simp [hne1, hne2]
          · rfl
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [ha, hc]
    split_ifs
    · ext <;> exact zmod2_add_self_w _
    · simp

end Checks

end WireCodeSpec

end Papers.arxiv_2410_10194
