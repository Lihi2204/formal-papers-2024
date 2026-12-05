module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.LowerSpecs

/-!
# Static Temporal Path State and Single-Copy Query Engine

This module defines `TemporalPathState n`, its canonical forward/reversed/negated `TemporalForest`
views, path-reversal EA invariance (`EA_toForwardForest_rev`), and the single-copy upward-EA engine
(`pathCopyLowerSpec`, `pathCopyUpwardEA_spec`, `pathCopyLinkFromDict_spec`) used in Theorem 1
(`\label{thm:static_path}`, `main.tex:202-286`).

## Main definitions

* `TemporalPathState`, `TemporalPathState.toForwardForest`, `TemporalPathState.rev`,
  `TemporalPathState.neg`, `TemporalPathState.addLabel`, `TemporalPathState.delLabel`.
* `pathCopyLowerSpec`, `pathCopyCharge`, `pathCopySpace`, `pathCopyImpl`, `pathCopyInv`.
* `pathCopyUpwardEA`, `pathCopyLinkFromDict`, `pathSubforestInv`.

## Main results

* `EA_toForwardForest_rev`: path-reversal EA invariance.
* `pathCopyUpwardEA_spec`: `O(log M)` correctness and charge bound for single-copy upward EA.
* `pathCopyLinkFromDict_spec`: `O(log M)` Phase-3 linking invariant preservation.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

/-! ### Static Temporal Path State and Canonical Rooted-Forest Views (`main.tex:207-209`) -/

/-- A static temporal path on `n` vertices (`Fin n`), where `labels i` stores the timestamps on
edge `e_i = (v_i, v_{i+1})` for `i + 1 < n` (`main.tex:207, 215`). -/
@[ext]
structure TemporalPathState (n : ℕ) where
  /-- Edge label sets; `labels i` is the label set on `(v_i, v_{i+1})`. -/
  labels : Fin n → Finset ℤ
  /-- The last vertex `v_{n-1}` has no outgoing forward edge. -/
  labels_last_empty : ∀ i : Fin n, i.val + 1 = n → labels i = ∅

namespace TemporalPathState

/-- Total number of labels `M = ∑_i |λ(e_i)|` on the path. -/
@[expose] def totalLabels {n : ℕ} (P : TemporalPathState n) : ℕ :=
  Finset.univ.sum (fun i : Fin n => (P.labels i).card)

theorem totalLabels_eq {n : ℕ} (P : TemporalPathState n) :
    P.totalLabels = Finset.univ.sum (fun i : Fin n => (P.labels i).card) := rfl

/-- Maximum number of labels `L = max_i |λ(e_i)|` on any single edge of the path. -/
@[expose] def maxEdgeLabels {n : ℕ} (P : TemporalPathState n) : ℕ :=
  Finset.univ.sup (fun i : Fin n => (P.labels i).card)

theorem maxEdgeLabels_eq {n : ℕ} (P : TemporalPathState n) :
    P.maxEdgeLabels = Finset.univ.sup (fun i : Fin n => (P.labels i).card) := rfl

theorem card_le_totalLabels {n : ℕ} (P : TemporalPathState n) (i : Fin n) :
    (P.labels i).card ≤ P.totalLabels := by
  unfold totalLabels
  exact Finset.single_le_sum (f := fun j : Fin n => (P.labels j).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem card_le_maxEdgeLabels {n : ℕ} (P : TemporalPathState n) (i : Fin n) :
    (P.labels i).card ≤ P.maxEdgeLabels := by
  unfold maxEdgeLabels
  exact Finset.le_sup (f := fun j : Fin n => (P.labels j).card) (Finset.mem_univ i)

/-- The rooted path forest on `Fin n` rooted at `v_{n-1}` (`p(i) = i + 1`, `main.tex:208`). -/
@[expose] def forwardRootedForest (n : ℕ) : RootedForest (Fin n) where
  verts := Finset.univ
  parent i := if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none
  parent_of_notMem i hi := (hi (Finset.mem_univ i)).elim
  parent_mem _ := Finset.mem_univ _
  acyclic := by
    let rank : Fin n → ℕ := fun i => n - 1 - i.val
    refine InvImage.wf rank Nat.lt_wfRel.wf |>.mono ?_
    intro p i h
    split_ifs at h with hi
    simp only [Option.some.injEq] at h
    subst h
    change n - 1 - (i.val + 1) < n - 1 - i.val
    omega

theorem forwardRootedForest_parent {n : ℕ} (i : Fin n) :
    (forwardRootedForest n).parent i = if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none := by
  unfold forwardRootedForest; rfl

theorem forwardRootedForest_depth {n : ℕ} (i : Fin n) :
    (forwardRootedForest n).depth i = n - 1 - i.val := by
  induction i using (forwardRootedForest n).acyclic.induction with
  | h x ih =>
    by_cases hx : x.val + 1 < n
    · have hp : (forwardRootedForest n).parent x = some ⟨x.val + 1, hx⟩ := by
        rw [forwardRootedForest_parent]; simp [hx]
      rw [(forwardRootedForest n).depth_eq_succ_of_parent_some hp, ih _ hp]
      dsimp only; omega
    · have hp : (forwardRootedForest n).parent x = none := by
        rw [forwardRootedForest_parent]; simp [hx]
      rw [(forwardRootedForest n).depth_eq_zero_of_parent_none hp]
      omega

theorem forwardRootedForest_isAncestor_iff {n : ℕ} {j i : Fin n} :
    (forwardRootedForest n).IsAncestor j i ↔ i.val ≤ j.val := by
  constructor
  · intro h
    have hd := (forwardRootedForest n).depth_le_of_isAncestor h
    rw [forwardRootedForest_depth, forwardRootedForest_depth] at hd
    omega
  · intro hle
    generalize hd : j.val - i.val = k
    induction k generalizing i with
    | zero =>
      have hij : i = j := Fin.ext (by omega)
      subst hij; exact (forwardRootedForest n).isAncestor_refl i
    | succ m ih =>
      have hi : i.val + 1 < n := by omega
      have hp : (forwardRootedForest n).parent i = some ⟨i.val + 1, hi⟩ := by
        rw [forwardRootedForest_parent]; simp [hi]
      exact (forwardRootedForest n).isAncestor_trans
        (ih (i := ⟨i.val + 1, hi⟩) (by dsimp only; omega) (by dsimp only; omega))
        ((forwardRootedForest n).isAncestor_of_parent_some hp)

theorem forwardRootedForest_isProperAncestor_iff {n : ℕ} {j i : Fin n} :
    (forwardRootedForest n).IsProperAncestor j i ↔ i < j := by
  rw [(forwardRootedForest n).isProperAncestor_iff, forwardRootedForest_isAncestor_iff, Fin.lt_def]
  constructor
  · rintro ⟨hle, hne⟩; exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
  · intro hlt; exact ⟨le_of_lt hlt, fun h => by subst h; exact lt_irrefl _ hlt⟩

/-- Canonical forward `TemporalForest (Fin n)` rooted at `v_{n-1}` (`main.tex:208`). -/
@[expose] def toForwardForest {n : ℕ} (P : TemporalPathState n) : TemporalForest (Fin n) where
  forest := forwardRootedForest n
  labels := P.labels
  labels_empty_of_root i hi := by
    rw [forwardRootedForest_parent] at hi
    split_ifs at hi with hlt
    exact P.labels_last_empty i (by omega)

@[simp] theorem toForwardForest_forest {n : ℕ} (P : TemporalPathState n) :
    P.toForwardForest.forest = forwardRootedForest n := rfl

@[simp] theorem toForwardForest_labels {n : ℕ} (P : TemporalPathState n) (i : Fin n) :
    P.toForwardForest.labels i = P.labels i := rfl

@[simp] theorem toForwardForest_totalLabels {n : ℕ} (P : TemporalPathState n) :
    P.toForwardForest.totalLabels = P.totalLabels := by
  rw [TemporalForest.totalLabels_eq]
  unfold toForwardForest forwardRootedForest totalLabels
  rfl

/-- Negated temporal path `-P` (`main.tex:164, 209`). -/
@[expose] def neg {n : ℕ} (P : TemporalPathState n) : TemporalPathState n where
  labels i := (P.labels i).image (fun ℓ => -ℓ)
  labels_last_empty i hi := by simp [P.labels_last_empty i hi]

@[simp] theorem neg_labels {n : ℕ} (P : TemporalPathState n) (i : Fin n) :
    P.neg.labels i = (P.labels i).image (fun ℓ => -ℓ) := rfl

theorem toForwardForest_neg {n : ℕ} (P : TemporalPathState n) :
    P.neg.toForwardForest = P.toForwardForest.neg := by
  ext i <;> rfl

/-- Reversed temporal path `P.rev` (`v_0 ↔ v_{n-1}`), mapping edge `(i, i + 1)` of `P` to edge
`(n - 2 - i, n - 1 - i)` of `P.rev` (`main.tex:209`). -/
@[expose] def rev {n : ℕ} (P : TemporalPathState n) : TemporalPathState n where
  labels i := if h : i.val + 1 < n then P.labels ⟨n - 2 - i.val, by omega⟩ else ∅
  labels_last_empty i hi := by
    have hnot : ¬(i.val + 1 < n) := by omega
    simp [hnot]

@[simp] theorem rev_labels {n : ℕ} (P : TemporalPathState n) (i : Fin n) :
    P.rev.labels i =
      if h : i.val + 1 < n then P.labels ⟨n - 2 - i.val, by omega⟩ else ∅ := rfl

/-- Add label `ℓ` to edge `e_i = (v_i, v_{i+1})` (`i + 1 < n`). -/
@[expose] def addLabel {n : ℕ} (P : TemporalPathState n) (i : Fin n) (ℓ : ℤ) :
    TemporalPathState n where
  labels j := if j = i ∧ i.val + 1 < n then Insert.insert ℓ (P.labels i) else P.labels j
  labels_last_empty j hj := by
    by_cases h : j = i ∧ i.val + 1 < n
    · omega
    · simp [h, P.labels_last_empty j hj]

@[simp] theorem addLabel_labels {n : ℕ} (P : TemporalPathState n) (i j : Fin n) (ℓ : ℤ) :
    (P.addLabel i ℓ).labels j =
      if j = i ∧ i.val + 1 < n then Insert.insert ℓ (P.labels i) else P.labels j := rfl

/-- Delete label `ℓ` from edge `e_i = (v_i, v_{i+1})`. -/
@[expose] def delLabel {n : ℕ} (P : TemporalPathState n) (i : Fin n) (ℓ : ℤ) :
    TemporalPathState n where
  labels j := if j = i then (P.labels i).erase ℓ else P.labels j
  labels_last_empty j hj := by
    by_cases h : j = i
    · subst h; simp [P.labels_last_empty j hj]
    · simp [h, P.labels_last_empty j hj]

@[simp] theorem delLabel_labels {n : ℕ} (P : TemporalPathState n) (i j : Fin n) (ℓ : ℤ) :
    (P.delLabel i ℓ).labels j = if j = i then (P.labels i).erase ℓ else P.labels j := rfl

theorem neg_addLabel {n : ℕ} (P : TemporalPathState n) (i : Fin n) (ℓ : ℤ) :
    (P.addLabel i ℓ).neg = P.neg.addLabel i (-ℓ) := by
  ext j z
  unfold neg addLabel
  by_cases h : j = i ∧ i.val + 1 < n
  · simp [h, Finset.image_insert]
  · simp [h]

theorem neg_delLabel {n : ℕ} (P : TemporalPathState n) (i : Fin n) (ℓ : ℤ) :
    (P.delLabel i ℓ).neg = P.neg.delLabel i (-ℓ) := by
  ext j z
  unfold neg delLabel
  by_cases h : j = i
  · subst h
    simp only [↓reduceIte]
    have hinj : Function.Injective (fun x : ℤ => -x) := neg_injective
    rw [Finset.image_erase hinj]
  · simp [h]

theorem rev_addLabel {n : ℕ} (P : TemporalPathState n) {i : Fin n} (hi : i.val + 1 < n) (ℓ : ℤ) :
    (P.addLabel i ℓ).rev = P.rev.addLabel ⟨n - 2 - i.val, by omega⟩ ℓ := by
  ext j z
  unfold rev addLabel
  by_cases hj : j.val + 1 < n
  · simp only [hj, ↓reduceDIte]
    have hidx : (⟨n - 2 - j.val, by omega⟩ : Fin n) = i ↔ j = ⟨n - 2 - i.val, by omega⟩ := by
      constructor
      · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
      · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
    by_cases hEq : j = ⟨n - 2 - i.val, by omega⟩
    · have h2 : n - 2 - i.val + 1 < n := by omega
      have h3 : (⟨n - 2 - (n - 2 - i.val), by omega⟩ : Fin n) = i := by
        apply Fin.ext; dsimp only; omega
      simp [hi, hEq, h2, h3]
    · have h1 : (⟨n - 2 - j.val, by omega⟩ : Fin n) ≠ i := fun h => hEq (hidx.mp h)
      simp [h1, hEq]
  · have hne : j ≠ ⟨n - 2 - i.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp [hj, hne]

theorem rev_delLabel {n : ℕ} (P : TemporalPathState n) {i : Fin n} (hi : i.val + 1 < n) (ℓ : ℤ) :
    (P.delLabel i ℓ).rev = P.rev.delLabel ⟨n - 2 - i.val, by omega⟩ ℓ := by
  ext j z
  unfold rev delLabel
  by_cases hj : j.val + 1 < n
  · simp only [hj, ↓reduceDIte]
    have hidx : (⟨n - 2 - j.val, by omega⟩ : Fin n) = i ↔ j = ⟨n - 2 - i.val, by omega⟩ := by
      constructor
      · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
      · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
    by_cases hEq : j = ⟨n - 2 - i.val, by omega⟩
    · have h2 : n - 2 - i.val + 1 < n := by omega
      have h3 : (⟨n - 2 - (n - 2 - i.val), by omega⟩ : Fin n) = i := by
        apply Fin.ext; dsimp only; omega
      simp [hEq, h2, h3]
    · have h1 : (⟨n - 2 - j.val, by omega⟩ : Fin n) ≠ i := fun h => hEq (hidx.mp h)
      simp [h1, hEq]
  · have hne : j ≠ ⟨n - 2 - i.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp [hj, hne]

theorem totalLabels_neg {n : ℕ} (P : TemporalPathState n) : P.neg.totalLabels = P.totalLabels := by
  unfold neg totalLabels
  refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ neg_injective

theorem maxEdgeLabels_neg {n : ℕ} (P : TemporalPathState n) :
    P.neg.maxEdgeLabels = P.maxEdgeLabels := by
  unfold neg maxEdgeLabels
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · rw [Finset.card_image_of_injective _ neg_injective]
    exact Finset.le_sup (f := fun j : Fin n => (P.labels j).card) (Finset.mem_univ i)
  · calc (P.labels i).card = ((P.labels i).image (fun ℓ => -ℓ)).card :=
        (Finset.card_image_of_injective _ neg_injective).symm
      _ ≤ Finset.univ.sup (fun j : Fin n => ((P.labels j).image (fun ℓ => -ℓ)).card) :=
        Finset.le_sup (f := fun j : Fin n => ((P.labels j).image (fun ℓ => -ℓ)).card)
          (Finset.mem_univ i)

theorem totalLabels_rev {n : ℕ} (P : TemporalPathState n) : P.rev.totalLabels = P.totalLabels := by
  unfold rev totalLabels
  let f : Fin n → Fin n := fun i =>
    if h : i.val + 1 < n then ⟨n - 2 - i.val, by omega⟩ else i
  refine Finset.sum_bij (fun i _ => f i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i _ j _ heq
    dsimp only [f] at heq
    split_ifs at heq with hi hj
    · apply Fin.ext; have := congrArg Fin.val heq; dsimp only at this; omega
    · exfalso; have := congrArg Fin.val heq; dsimp only at this; omega
    · exfalso; have := congrArg Fin.val heq; dsimp only at this; omega
    · exact heq
  · intro j _
    by_cases hj : j.val + 1 < n
    · refine ⟨⟨n - 2 - j.val, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [f]
      have h1 : n - 2 - j.val + 1 < n := by omega
      simp only [h1, ↓reduceDIte]
      apply Fin.ext; dsimp only; omega
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      dsimp only [f]; simp [hj]
  · intro i _
    dsimp only [f]
    split_ifs with hi
    · rfl
    · exact (P.labels_last_empty i (by omega) ▸ rfl)

theorem maxEdgeLabels_rev {n : ℕ} (P : TemporalPathState n) :
    P.rev.maxEdgeLabels = P.maxEdgeLabels := by
  unfold rev maxEdgeLabels
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · by_cases hi : i.val + 1 < n
    · simp only [hi, ↓reduceDIte]
      exact Finset.le_sup (f := fun j : Fin n => (P.labels j).card) (Finset.mem_univ _)
    · simp [hi]
  · by_cases hi : i.val + 1 < n
    · have h1 : n - 2 - i.val + 1 < n := by omega
      have hidx : (⟨n - 2 - (n - 2 - i.val), by omega⟩ : Fin n) = i := by
        apply Fin.ext; dsimp only; omega
      calc (P.labels i).card =
            (if h : (⟨n - 2 - i.val, by omega⟩ : Fin n).val + 1 < n then
              P.labels ⟨n - 2 - (⟨n - 2 - i.val, by omega⟩ : Fin n).val, by omega⟩
            else ∅).card := by
            simp only [h1, ↓reduceDIte, hidx]
        _ ≤ _ := Finset.le_sup (f := fun j : Fin n =>
            (if h : j.val + 1 < n then P.labels ⟨n - 2 - j.val, by omega⟩ else ∅).card)
            (Finset.mem_univ _)
    · rw [P.labels_last_empty i (by omega)]; simp

/-- Path reversal `Fin.rev` is an edge-label-preserving graph isomorphism between
`P.toForwardForest` and `P.rev.toForwardForest`. -/
private theorem rev_adj_iff {n : ℕ} {a b : Fin n} :
    (forwardRootedForest n).toSimpleGraph.Adj a b ↔
      (forwardRootedForest n).toSimpleGraph.Adj a.rev b.rev := by
  rw [RootedForest.toSimpleGraph_adj_iff, RootedForest.toSimpleGraph_adj_iff,
    forwardRootedForest_parent, forwardRootedForest_parent,
    forwardRootedForest_parent, forwardRootedForest_parent]
  constructor
  · rintro (h | h)
    · split_ifs at h with ha
      have hbv : b.val = a.val + 1 := (congrArg Fin.val (Option.some.inj h)).symm
      right
      have hbr : b.rev.val + 1 < n := by simp [Fin.val_rev]; omega
      simp only [hbr, ↓reduceDIte, Option.some.injEq]
      apply Fin.ext; simp [Fin.val_rev]; omega
    · split_ifs at h with hb
      have hav : a.val = b.val + 1 := (congrArg Fin.val (Option.some.inj h)).symm
      left
      have har : a.rev.val + 1 < n := by simp [Fin.val_rev]; omega
      simp only [har, ↓reduceDIte, Option.some.injEq]
      apply Fin.ext; simp [Fin.val_rev]; omega
  · rintro (h | h)
    · split_ifs at h with har
      have hbrv : b.rev.val = a.rev.val + 1 := (congrArg Fin.val (Option.some.inj h)).symm
      right
      have hb : b.val + 1 < n := by simp [Fin.val_rev] at hbrv har; omega
      simp only [hb, ↓reduceDIte, Option.some.injEq]
      apply Fin.ext; dsimp only; simp [Fin.val_rev] at hbrv har; omega
    · split_ifs at h with hbr
      have harv : a.rev.val = b.rev.val + 1 := (congrArg Fin.val (Option.some.inj h)).symm
      left
      have ha : a.val + 1 < n := by simp [Fin.val_rev] at harv hbr; omega
      simp only [ha, ↓reduceDIte, Option.some.injEq]
      apply Fin.ext; dsimp only; simp [Fin.val_rev] at harv hbr; omega

private theorem rev_edgeLabels {n : ℕ} (P : TemporalPathState n) {a b : Fin n}
    (hadj : (forwardRootedForest n).toSimpleGraph.Adj a b) :
    P.toForwardForest.edgeLabels a b = P.rev.toForwardForest.edgeLabels a.rev b.rev := by
  rcases (RootedForest.toSimpleGraph_adj_iff (forwardRootedForest n)).mp hadj with hab | hba
  · have hba' : (forwardRootedForest n).parent b.rev = some a.rev := by
      rw [forwardRootedForest_parent] at hab ⊢
      split_ifs at hab with ha
      have hbv : b.val = a.val + 1 := (congrArg Fin.val (Option.some.inj hab)).symm
      have hbr : b.rev.val + 1 < n := by simp [Fin.val_rev]; omega
      simp only [hbr, ↓reduceDIte, Option.some.injEq]
      apply Fin.ext; simp [Fin.val_rev]; omega
    rw [P.toForwardForest.edgeLabels_of_parent hab, P.rev.toForwardForest.edgeLabels_symm,
      P.rev.toForwardForest.edgeLabels_of_parent hba']
    unfold toForwardForest rev
    dsimp only
    rw [forwardRootedForest_parent] at hab
    split_ifs at hab with ha
    have hbv : b.val = a.val + 1 := (congrArg Fin.val (Option.some.inj hab)).symm
    have hbr : b.rev.val + 1 < n := by simp [Fin.val_rev]; omega
    simp only [hbr, ↓reduceDIte]
    congr 1; apply Fin.ext; simp [Fin.val_rev]; omega
  · have hab' : (forwardRootedForest n).parent a.rev = some b.rev := by
      rw [forwardRootedForest_parent] at hba ⊢
      split_ifs at hba with hb
      have hav : a.val = b.val + 1 := (congrArg Fin.val (Option.some.inj hba)).symm
      have har : a.rev.val + 1 < n := by simp [Fin.val_rev]; omega
      simp only [har, ↓reduceDIte, Option.some.injEq]
      apply Fin.ext; simp [Fin.val_rev]; omega
    rw [P.toForwardForest.edgeLabels_symm, P.toForwardForest.edgeLabels_of_parent hba,
      P.rev.toForwardForest.edgeLabels_of_parent hab']
    unfold toForwardForest rev
    dsimp only
    rw [forwardRootedForest_parent] at hba
    split_ifs at hba with hb
    have hav : a.val = b.val + 1 := (congrArg Fin.val (Option.some.inj hba)).symm
    have har : a.rev.val + 1 < n := by simp [Fin.val_rev]; omega
    simp only [har, ↓reduceDIte]
    congr 1; apply Fin.ext; simp [Fin.val_rev]; omega

private def mapWalkRev {n : ℕ} {a b : Fin n}
    (w : (forwardRootedForest n).toSimpleGraph.Walk a b) :
    (forwardRootedForest n).toSimpleGraph.Walk a.rev b.rev :=
  match w with
  | .nil => .nil
  | .cons hadj rest => .cons (rev_adj_iff.mp hadj) (mapWalkRev rest)

private theorem mapWalkRev_support {n : ℕ} {a b : Fin n}
    (w : (forwardRootedForest n).toSimpleGraph.Walk a b) :
    (mapWalkRev w).support = w.support.map Fin.rev := by
  induction w with
  | nil => rfl
  | cons hadj rest ih => simp [mapWalkRev, ih]

private theorem mapWalkRev_isPath {n : ℕ} {a b : Fin n}
    {w : (forwardRootedForest n).toSimpleGraph.Walk a b} (hp : w.IsPath) :
    (mapWalkRev w).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, mapWalkRev_support]
  exact hp.support_nodup.map (fun _ _ h => Fin.rev_injective h)

private theorem mapWalkRev_validTimes {n : ℕ} {P : TemporalPathState n} {a b : Fin n}
    {w : P.toForwardForest.forest.toSimpleGraph.Walk a b} {ts : List ℤ}
    (hv : P.toForwardForest.ValidTimes w ts) :
    P.rev.toForwardForest.ValidTimes (mapWalkRev w) ts := by
  induction hv with
  | @nil u => exact TemporalForest.ValidTimes.nil (a := u.rev)
  | cons hadj rest ℓ ts' hℓ _ hchain ih =>
    exact .cons (rev_adj_iff.mp hadj) (mapWalkRev rest) ℓ ts'
      (by rwa [← rev_edgeLabels P hadj]) ih hchain

/-- Path-reversal invariance of `EA` (`main.tex:209`):
`EA P.toForwardForest i j t = EA P.rev.toForwardForest i.rev j.rev t`. -/
theorem EA_toForwardForest_rev {n : ℕ} (P : TemporalPathState n) (i j : Fin n) (t : ExtInt) :
    EA P.toForwardForest i j t = EA P.rev.toForwardForest i.rev j.rev t := by
  by_cases hij : i = j
  · subst hij; simp
  · have hne' : i.rev ≠ j.rev := fun h => hij (Fin.rev_injective h)
    have hmap : ∀ (Q : TemporalPathState n) (u v : Fin n) (π : TemporalPath Q.toForwardForest u v),
        ∃ π' : TemporalPath Q.rev.toForwardForest u.rev v.rev,
          π'.departure = π.departure ∧ π'.arrival = π.arrival := by
      intro Q u v π
      refine ⟨⟨mapWalkRev π.walk, mapWalkRev_isPath π.isPath,
        fun h => π.ne (Fin.rev_injective h), π.times, mapWalkRev_validTimes π.valid⟩, ?_, ?_⟩
      · rw [TemporalPath.departure_eq_head, TemporalPath.departure_eq_head]
      · rw [TemporalPath.arrival_eq_getLast, TemporalPath.arrival_eq_getLast]
    have hcast_path : ∀ {F₁ F₂ : TemporalForest (Fin n)} {a₁ a₂ b₁ b₂ : Fin n},
        F₁ = F₂ → a₁ = a₂ → b₁ = b₂ → (π : TemporalPath F₁ a₁ b₁) →
        ∃ π' : TemporalPath F₂ a₂ b₂, π'.departure = π.departure ∧ π'.arrival = π.arrival := by
      rintro _ _ _ _ _ _ rfl rfl rfl π; exact ⟨π, rfl, rfl⟩
    have hrev_rev : P.rev.rev = P := by
      ext k z; unfold rev
      by_cases hk : k.val + 1 < n
      · have h1 : n - 2 - k.val + 1 < n := by omega
        have hidx : (⟨n - 2 - (n - 2 - k.val), by omega⟩ : Fin n) = k := by
          apply Fin.ext; dsimp only; omega
        simp [hk, h1, hidx]
      · simp [hk, P.labels_last_empty k (by omega)]
    have hexists_iff : ∀ a : ℤ,
        (∃ π : TemporalPath P.toForwardForest i j, t ≤ ofInt π.departure ∧ π.arrival = a) ↔
        (∃ π' : TemporalPath P.rev.toForwardForest i.rev j.rev,
          t ≤ ofInt π'.departure ∧ π'.arrival = a) := by
      intro a
      constructor
      · rintro ⟨π, hdep, harr⟩
        obtain ⟨π', hd, ha⟩ := hmap P i j π
        exact ⟨π', hd ▸ hdep, ha ▸ harr⟩
      · rintro ⟨π', hdep, harr⟩
        obtain ⟨π'', hd, ha⟩ := hmap P.rev i.rev j.rev π'
        obtain ⟨π, hd', ha'⟩ := hcast_path (by rw [hrev_rev]) (Fin.rev_rev i) (Fin.rev_rev j) π''
        exact ⟨π, by rw [hd', hd]; exact hdep, by rw [ha', ha]; exact harr⟩
    rw [EA_eq_latEA_toLatency, EA_eq_latEA_toLatency]
    cases h1 : latEA P.toForwardForest.toLatency i j t using extInt_cases with
    | hbot => exact (latEA_ne_bot_of_ne _ hij t h1).elim
    | htop =>
      symm
      rw [latEA_eq_top_iff _ hne']
      intro π'
      by_contra hge
      have hdep' : t ≤ ofInt π'.departure := le_of_not_gt hge
      let hπ := TemporalPath.ofLatency π'
      have hdep_π : t ≤ ofInt hπ.departure := by
        change t ≤ ofInt (TemporalPath.ofLatency π').departure
        rwa [TemporalPath.ofLatency_departure]
      obtain ⟨π, hdep, _⟩ := (hexists_iff hπ.arrival).mpr ⟨hπ, hdep_π, rfl⟩
      rw [latEA_eq_top_iff _ hij] at h1
      have hlt := h1 π.toLatency
      rw [TemporalPath.toLatency_departure] at hlt
      exact not_lt_of_ge hdep hlt
    | hfin a =>
      symm
      rw [latEA_eq_ofInt_iff _ hne' t a]
      rw [latEA_eq_ofInt_iff _ hij t a] at h1
      rcases h1 with ⟨⟨π, hdep, harr⟩, hmin⟩
      let hπ := TemporalPath.ofLatency π
      have hdep_π : t ≤ ofInt hπ.departure := by
        change t ≤ ofInt (TemporalPath.ofLatency π).departure
        rwa [TemporalPath.ofLatency_departure]
      have harr_π : hπ.arrival = a := by
        change (TemporalPath.ofLatency π).arrival = a
        rwa [TemporalPath.ofLatency_arrival]
      obtain ⟨π', hdep', harr'⟩ := (hexists_iff a).mp ⟨hπ, hdep_π, harr_π⟩
      refine ⟨⟨π'.toLatency, ?_, ?_⟩, fun σ' hdepσ' => ?_⟩
      · rwa [TemporalPath.toLatency_departure]
      · rwa [TemporalPath.toLatency_arrival]
      · let hσ' := TemporalPath.ofLatency σ'
        have hdep_σ' : t ≤ ofInt hσ'.departure := by
          change t ≤ ofInt (TemporalPath.ofLatency σ').departure
          rwa [TemporalPath.ofLatency_departure]
        obtain ⟨σ, hdepσ, harrσ⟩ := (hexists_iff hσ'.arrival).mpr ⟨hσ', hdep_σ', rfl⟩
        have hle := hmin σ.toLatency (by rwa [TemporalPath.toLatency_departure])
        rw [TemporalPath.toLatency_arrival, harrσ] at hle
        change a ≤ (TemporalPath.ofLatency σ').arrival at hle
        rwa [TemporalPath.ofLatency_arrival] at hle

end TemporalPathState

/-! ### Single-Copy Upward-EA Path Engine (`dwfSpec × avlDictSpec`) -/

/-- Lower specification for one directional copy of the static temporal path structure:
a Top Tree for `ℱ(λ)` paired with `AVLTree`-backed dictionaries `D_i` (`main.tex:253-259`). -/
noncomputable abbrev pathCopyLowerSpec (n : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  product (dwfSpec (AuxNode (Fin n))) (avlDictSpec (Fin n) ℤ)

/-- Componentwise logarithmic charge for one path copy. -/
@[expose] noncomputable def pathCopyCharge (n : ℕ) :
    (pathCopyLowerSpec n).State → (pathCopyLowerSpec n).Op → ℕ :=
  productCharge (dwfCharge (K := AuxNode (Fin n))) (avlDictCharge (I := Fin n) (K := ℤ))

/-- Space of one path copy (`|V(ℱ)| + ∑_i |D_i|` nodes). -/
@[expose] def pathCopySpace (n : ℕ) (e : (pathCopyLowerSpec n).State) : ℕ :=
  dwfSpace e.1 + e.2.totalNodes

/-- Concrete implementation of one path copy via `productImpl`. -/
noncomputable def pathCopyImpl (n : ℕ) :=
  productImpl (dwfSemanticImpl (AuxNode (Fin n))) (avlDictImpl (Fin n) ℤ)

theorem pathCopyImpl_bound (n : ℕ) : Bound (pathCopyImpl n) id (pathCopyCharge n) :=
  productBound (dwfSemanticImpl_bound (AuxNode (Fin n))) (avlDict_nodeVisitBound (Fin n) ℤ)

theorem pathCopyImpl_rep_iff (n : ℕ) {s c} : (pathCopyImpl n).rep s c ↔ s = c := by
  unfold pathCopyImpl
  rw [productImpl_rep_iff, dwfSemanticImpl_rep_iff, avlDictImpl_rep_iff]
  exact ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Representation invariant for one directional copy storing `P : TemporalPathState n`. -/
@[expose] def pathCopyInv (n : ℕ) (P : TemporalPathState n)
    (e : (pathCopyLowerSpec n).State) : Prop :=
  e.1 = WeightedRootedForest.ofAuxForest P.toForwardForest ∧
  ∀ i : Fin n, e.2.setAt i = P.labels i

theorem pathCopySpace_le (n : ℕ) {P : TemporalPathState n} {e : (pathCopyLowerSpec n).State}
    (hi : pathCopyInv n P e) : pathCopySpace n e ≤ 2 * P.totalLabels := by
  unfold pathCopySpace
  rw [dwfSpace_eq_card, hi.1]
  have h1 : (WeightedRootedForest.ofAuxForest P.toForwardForest).forest.verts.card =
      P.totalLabels := by
    change (auxForest P.toForwardForest).verts.card = P.totalLabels
    rw [auxForest_verts, auxNodes_card, P.toForwardForest_totalLabels]
  have h2 : e.2.totalNodes ≤ P.totalLabels := by
    rw [e.2.totalNodes_eq_sum_card]
    calc e.2.keys.sum (fun i => (e.2.setAt i).card)
        = e.2.keys.sum (fun i => (P.labels i).card) :=
          Finset.sum_congr rfl fun i _ => by rw [hi.2 i]
      _ ≤ Finset.univ.sum (fun i => (P.labels i).card) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  omega

/-- Helper: lift a `dwfSpec` call into `pathCopyLowerSpec n`. -/
noncomputable def pcAux {n : ℕ} (o : DynamicWeightedForestOp (AuxNode (Fin n))) :
    (pathCopyLowerSpec n).Client o.Result :=
  (pathCopyLowerSpec n).call (.inl o)

/-- Helper: lift an `avlDictSpec` call into `pathCopyLowerSpec n`. -/
noncomputable def pcDict {n : ℕ} (o : AVLDictFamilyOp (Fin n) ℤ) :
    (pathCopyLowerSpec n).Client o.Result :=
  (pathCopyLowerSpec n).call (.inr o)

/-- `runClient` of `pcAux o` (with `no_index` on `o.Result` for `simp` matching). -/
theorem runClient_pcAux {n : ℕ} (e : (pathCopyLowerSpec n).State)
    (o : DynamicWeightedForestOp (AuxNode (Fin n))) :
    @StateTransitionSpec.runClient (pathCopyLowerSpec n) _ _ (no_index o.Result) e (pcAux o) =
      ((dwfStep e.1 o).2, ((dwfStep e.1 o).1, e.2), [.inl o]) := by
  unfold pcAux; rfl

/-- `runClient` of `pcDict o` (with `no_index` on `o.Result` for `simp` matching). -/
theorem runClient_pcDict {n : ℕ} (e : (pathCopyLowerSpec n).State)
    (o : AVLDictFamilyOp (Fin n) ℤ) :
    @StateTransitionSpec.runClient (pathCopyLowerSpec n) _ _ (no_index o.Result) e (pcDict o) =
      ((avlDictStep e.2 o).2, (e.1, (avlDictStep e.2 o).1), [.inr o]) := by
  unfold pcDict; rfl

/-- `CostHoare` rule for a single `pcDict` call. -/
theorem pcDict_costHoare {n : ℕ} (o : AVLDictFamilyOp (Fin n) ℤ)
    {pre : (pathCopyLowerSpec n).State → Prop}
    {post : o.Result → (pathCopyLowerSpec n).State → Prop}
    (h : ∀ e, pre e → post (avlDictStep e.2 o).2 (e.1, (avlDictStep e.2 o).1)) :
    (pathCopyLowerSpec n).CostHoare (pathCopyCharge n) pre (pcDict o) post
      (fun e => avlDictCharge e.2 o) := by
  unfold pcDict
  exact StateTransitionSpec.CostHoare.call_ofFn (D := pathCopyLowerSpec n) (Sum.inr o)
    (fun e he => ⟨trivial, h e he⟩)

/-- `CostHoare` rule for a single `pcAux` call. -/
theorem pcAux_costHoare {n : ℕ} (o : DynamicWeightedForestOp (AuxNode (Fin n)))
    {pre : (pathCopyLowerSpec n).State → Prop}
    {post : o.Result → (pathCopyLowerSpec n).State → Prop}
    (h : ∀ e, pre e → dwfValid e.1 o ∧ post (dwfStep e.1 o).2 ((dwfStep e.1 o).1, e.2)) :
    (pathCopyLowerSpec n).CostHoare (pathCopyCharge n) pre (pcAux o) post
      (fun e => dwfCharge e.1 o) := by
  unfold pcAux
  exact StateTransitionSpec.CostHoare.call_ofFn (D := pathCopyLowerSpec n) (Sum.inl o) h

/-- Upward EA query on one copy (`i < j`, `main.tex:261-263`). -/
noncomputable def pathCopyUpwardEA {n : ℕ} (i j : Fin n) (t : ExtInt) :
    (pathCopyLowerSpec n).Client ExtInt :=
  WithTop.recTopCoe (pure ⊤)
    (WithBot.recBotCoe
      (do
        let m ← pcDict (.minSuffix i (fun _ => true))
        match m with
        | none => pure ⊤
        | some ℓ =>
          let ans ← pcAux (.weightedLA ⟨ℓ, i⟩ (j.val - i.val - 1))
          match ans with
          | none => pure ⊤
          | some b => pure (ofInt b.time))
      (fun z => do
        let m ← pcDict (.minSuffix i (fun ℓ => decide (z ≤ ℓ)))
        match m with
        | none => pure ⊤
        | some ℓ =>
          let ans ← pcAux (.weightedLA ⟨ℓ, i⟩ (j.val - i.val - 1))
          match ans with
          | none => pure ⊤
          | some b => pure (ofInt b.time))) t

/-- Compute `auxSigma` on a path from `D_k` and `D_{k+1}` (`main.tex:218-226`) and link `a` to it
in `auxF` (assuming `a` is currently a root in `auxF` and `D` reflects the target state). -/
noncomputable def pathCopyLinkFromDict {n : ℕ} (a : AuxNode (Fin n)) :
    (pathCopyLowerSpec n).Client Unit := do
  let sSucc ← pcDict (.minSuffix a.vertex (fun z => decide (a.time < z)))
  if h1 : a.vertex.val + 1 < n then
    let v : Fin n := ⟨a.vertex.val + 1, h1⟩
    if _ : v.val + 1 < n then
      let lNext ← pcDict (.minSuffix v (fun z => decide (a.time ≤ z)))
      match sSucc, lNext with
      | none, none => pure ()
      | none, some ℓ' => pcAux (.link a ⟨ℓ', v⟩ 1)
      | some ℓp, none => pcAux (.link a ⟨ℓp, a.vertex⟩ 0)
      | some ℓp, some ℓ' =>
        if ℓp ≤ ℓ' then pcAux (.link a ⟨ℓp, a.vertex⟩ 0)
        else pcAux (.link a ⟨ℓ', v⟩ 1)
    else
      match sSucc with
      | none => pure ()
      | some ℓp => pcAux (.link a ⟨ℓp, a.vertex⟩ 0)
  else
    pure ()


/-! ### Verification of Single-Copy Operations (`CostHoare` = Correctness + `O(log M)` Charge) -/

private theorem auxBlock_path_eq {n : ℕ} (P : TemporalPathState n) {i : Fin n}
    (hi : i.val + 1 < n) :
    auxBlock P.toForwardForest ⟨i.val + 1, hi⟩ = (P.labels i).image (fun ℓ => ⟨ℓ, i⟩) := by
  ext a
  rw [mem_auxBlock_iff, Finset.mem_image]
  constructor
  · rintro ⟨hp, hℓ⟩
    have hp' : (TemporalPathState.forwardRootedForest n).parent a.vertex =
        some ⟨i.val + 1, hi⟩ := hp
    rw [TemporalPathState.forwardRootedForest_parent] at hp'
    split_ifs at hp' with ha
    have hv : a.vertex = i := by
      apply Fin.ext; have := congrArg Fin.val (Option.some.inj hp'); dsimp only at this; omega
    subst hv
    exact ⟨a.time, hℓ, rfl⟩
  · rintro ⟨ℓ, hℓ, rfl⟩
    refine ⟨?_, hℓ⟩
    change (TemporalPathState.forwardRootedForest n).parent i = some ⟨i.val + 1, hi⟩
    rw [TemporalPathState.forwardRootedForest_parent]; simp [hi]

private theorem auxBlock_path_zero {n : ℕ} (P : TemporalPathState n) (h0 : 0 < n) :
    auxBlock P.toForwardForest ⟨0, h0⟩ = ∅ := by
  ext a
  rw [mem_auxBlock_iff]
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨hp, _⟩
  have hp' : (TemporalPathState.forwardRootedForest n).parent a.vertex = some ⟨0, h0⟩ := hp
  rw [TemporalPathState.forwardRootedForest_parent] at hp'
  split_ifs at hp' with ha
  have := congrArg Fin.val (Option.some.inj hp'); dsimp only at this; omega

private theorem finsetStrictSucc_path_block {n : ℕ} (P : TemporalPathState n) {i : Fin n}
    (hi : i.val + 1 < n) (ℓ : ℤ) :
    finsetStrictSucc (auxBlock P.toForwardForest ⟨i.val + 1, hi⟩) ⟨ℓ, i⟩ =
      (finsetStrictSucc (P.labels i) ℓ).map (fun z => ⟨z, i⟩) := by
  rw [auxBlock_path_eq P hi]
  cases h : finsetStrictSucc (P.labels i) ℓ with
  | none =>
    simp only [Option.map_none]
    rw [finsetStrictSucc_eq_none_iff] at h ⊢
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    exact AuxNode.le_iff.mpr (by
      have hle := h z hz
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, le_rfl⟩)
  | some m =>
    simp only [Option.map_some]
    obtain ⟨hm, hℓm, hmin⟩ := finsetStrictSucc_eq_some_iff.mp h
    refine finsetStrictSucc_eq_some_iff.mpr
      ⟨Finset.mem_image.mpr ⟨m, hm, rfl⟩, AuxNode.lt_iff.mpr (Or.inl hℓm), fun x hx hlt => ?_⟩
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    have hℓz : ℓ < z := by
      rcases AuxNode.lt_iff.mp hlt with h1 | ⟨_, h2⟩
      · exact h1
      · exact (lt_irrefl i h2).elim
    exact AuxNode.le_iff.mpr (by
      rcases lt_or_eq_of_le (hmin z hz hℓz) with hlt' | rfl
      · exact Or.inl hlt'
      · exact Or.inr ⟨rfl, le_rfl⟩)

/-- Strict predecessor in a path auxiliary block reduces to `finsetStrictPred` on `P.labels i`. -/
theorem finsetStrictPred_path_block {n : ℕ} (P : TemporalPathState n) {i : Fin n}
    (hi : i.val + 1 < n) (ℓ : ℤ) :
    finsetStrictPred (auxBlock P.toForwardForest ⟨i.val + 1, hi⟩) ⟨ℓ, i⟩ =
      (finsetStrictPred (P.labels i) ℓ).map (fun z => ⟨z, i⟩) := by
  rw [auxBlock_path_eq P hi]
  cases h : finsetStrictPred (P.labels i) ℓ with
  | none =>
    simp only [Option.map_none]
    rw [finsetStrictPred_eq_none_iff] at h ⊢
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    exact AuxNode.le_iff.mpr (by
      have hle := h z hz
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, le_rfl⟩)
  | some m =>
    simp only [Option.map_some]
    obtain ⟨hm, hmℓ, hmax⟩ := finsetStrictPred_eq_some_iff.mp h
    refine finsetStrictPred_eq_some_iff.mpr
      ⟨Finset.mem_image.mpr ⟨m, hm, rfl⟩, AuxNode.lt_iff.mpr (Or.inl hmℓ), fun x hx hlt => ?_⟩
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    have hzℓ : z < ℓ := by
      rcases AuxNode.lt_iff.mp hlt with h1 | ⟨_, h2⟩
      · exact h1
      · exact (lt_irrefl i h2).elim
    exact AuxNode.le_iff.mpr (by
      rcases lt_or_eq_of_le (hmax z hz hzℓ) with hlt' | rfl
      · exact Or.inl hlt'
      · exact Or.inr ⟨rfl, le_rfl⟩)

/-- `blockPredAtTime` on a path reduces to `finsetPred` on the preceding edge labels. -/
theorem blockPredAtTime_path {n : ℕ} (P : TemporalPathState n) (i : Fin n) (ℓ : ℤ) :
    blockPredAtTime P.toForwardForest i ℓ =
      if h0 : 0 < i.val then
        (finsetPred (P.labels ⟨i.val - 1, by omega⟩) ℓ).map
          (fun z => ⟨z, ⟨i.val - 1, by omega⟩⟩)
      else none := by
  by_cases h0 : 0 < i.val
  · simp only [h0, ↓reduceDIte]
    have hi' : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp only; omega
    have hieq : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, hi'⟩ : Fin n) = i := by
      apply Fin.ext; dsimp only; omega
    have hB : auxBlock P.toForwardForest i =
        (P.labels ⟨i.val - 1, by omega⟩).image (fun z => ⟨z, ⟨i.val - 1, by omega⟩⟩) := by
      have hB' := auxBlock_path_eq P hi'
      rwa [hieq] at hB'
    cases h : finsetPred (P.labels ⟨i.val - 1, by omega⟩) ℓ with
    | none =>
      simp only [Option.map_none]
      rw [blockPredAtTime_eq_none_iff, hB]
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨z, hz, rfl⟩
      exact (finsetPred_eq_none_iff.mp h) z hz
    | some m =>
      simp only [Option.map_some]
      obtain ⟨hm, hmℓ, hmax⟩ := finsetPred_eq_some_iff.mp h
      rw [blockPredAtTime_eq_some_iff, hB]
      refine ⟨Finset.mem_image.mpr ⟨m, hm, rfl⟩, hmℓ, fun a ha hat => ?_⟩
      rcases Finset.mem_image.mp ha with ⟨z, hz, rfl⟩
      exact AuxNode.le_iff.mpr (by
        rcases lt_or_eq_of_le (hmax z hz hat) with hlt | rfl
        · exact Or.inl hlt
        · exact Or.inr ⟨rfl, le_rfl⟩)
  · simp only [h0, ↓reduceDIte]
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hi0 : i = ⟨0, hn⟩ := Fin.ext (show i.val = 0 by omega)
    rw [blockPredAtTime_eq_none_iff, hi0, auxBlock_path_zero P hn]
    intro a ha; exact (Finset.notMem_empty a ha).elim

/-- Correctness and `O(log M)` charge bound for single-copy `pathCopyUpwardEA`. -/
theorem pathCopyUpwardEA_spec {n : ℕ} (P : TemporalPathState n) {i j : Fin n} (hij : i < j)
    (t : ExtInt) :
    StateTransitionSpec.CostHoare (pathCopyCharge n)
      (pathCopyInv n P) (pathCopyUpwardEA i j t)
      (fun ans e' => ans = EA P.toForwardForest i j t ∧ pathCopyInv n P e')
      (fun _ => 3 * logBound P.totalLabels) := by
  have hanc : P.toForwardForest.forest.IsProperAncestor j i :=
    TemporalPathState.forwardRootedForest_isProperAncestor_iff.mpr hij
  have hdiff : P.toForwardForest.forest.depth i - P.toForwardForest.forest.depth j - 1 =
      j.val - i.val - 1 := by
    change (TemporalPathState.forwardRootedForest n).depth i -
        (TemporalPathState.forwardRootedForest n).depth j - 1 = j.val - i.val - 1
    rw [TemporalPathState.forwardRootedForest_depth, TemporalPathState.forwardRootedForest_depth]
    have hlt : i.val < j.val := Fin.lt_def.mp hij
    omega
  have hEA := lemma_correctness_ea_query P.toForwardForest hanc t
  rw [hdiff] at hEA
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  have hcheck : ∀ e, pathCopyInv n P e →
      (pathCopyLowerSpec n).ValidHistory e
        ((pathCopyLowerSpec n).clientHistory e (pathCopyUpwardEA i j t)) ∧
      (pathCopyLowerSpec n).clientResult e (pathCopyUpwardEA i j t) = EA P.toForwardForest i j t ∧
      (pathCopyLowerSpec n).clientState e (pathCopyUpwardEA i j t) = e ∧
      (pathCopyLowerSpec n).totalCost (pathCopyCharge n) e
        ((pathCopyLowerSpec n).clientHistory e (pathCopyUpwardEA i j t)) ≤
          3 * logBound P.totalLabels := by
    intro e hi
    have hcard_i : (e.2.setAt i).card ≤ P.totalLabels := by
      rw [hi.2 i]; exact P.card_le_totalLabels i
    have hcard_F : e.1.forest.verts.card = P.totalLabels := by
      rw [hi.1]
      change (auxForest P.toForwardForest).verts.card = P.totalLabels
      rw [auxForest_verts, auxNodes_card, P.toForwardForest_totalLabels]
    cases t using extInt_cases with
    | htop =>
      have htop_ea : EA P.toForwardForest i j ⊤ = ⊤ := hEA.1 (extSucc_top _)
      refine ⟨by simp [pathCopyUpwardEA, client_simps],
        by simp [pathCopyUpwardEA, client_simps, htop_ea],
        by simp [pathCopyUpwardEA, client_simps],
        by simp [pathCopyUpwardEA, client_simps]⟩
    | hbot =>
      have hprog : pathCopyUpwardEA i j ⊥ = (do
          let m ← pcDict (.minSuffix i (fun _ => true))
          match m with
          | none => pure ⊤
          | some ℓ =>
            let ans ← pcAux (.weightedLA ⟨ℓ, i⟩ (j.val - i.val - 1))
            match ans with
            | none => pure ⊤
            | some b => pure (ofInt b.time)) := rfl
      rw [hprog]
      have hmin : avlMinSuffix (fun _ => true) (e.2.trees i) =
          WithTop.recTopCoe (none : Option ℤ) some ((P.labels i).min) := by
        rw [avlMinSuffix_eq_min (fun _ => true) (fun _ _ _ h => h) (e.2.valid i).ordered]
        have hs := hi.2 i; rw [AVLDictFamilyState.setAt_eq_elements] at hs
        have hfilt : (e.2.trees i).elements.filter (fun _ => true = true) = P.labels i := by
          simp [hs]
        rw [hfilt]
      have hext : extSucc (P.labels i) ⊥ =
          match avlMinSuffix (fun _ => true) (e.2.trees i) with
          | none => ⊤
          | some ℓ => ofInt ℓ := by
        rw [hmin]
        cases hm : (P.labels i).min with
        | top =>
          rw [WithTop.recTopCoe_top]
          rw [Finset.min_eq_top] at hm
          rw [hm, extSucc_eq_top_iff]; simp
        | coe ℓ =>
          rw [WithTop.recTopCoe_coe]
          refine extSucc_eq_ofInt_iff.mpr ⟨Finset.mem_of_min hm, bot_le, fun z hz _ => ?_⟩
          exact Finset.min_le_of_eq hz hm
      cases hm : avlMinSuffix (fun _ => true) (e.2.trees i) with
      | none =>
        rw [hm] at hext
        have hcost : 2 * logBound (e.2.setAt i).card ≤ 3 * logBound P.totalLabels := by
          have := logBound_mono hcard_i; omega
        refine ⟨by simp [client_simps, StateTransitionSpec.clientResult,
          StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict, hm],
          by simp [client_simps, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
            runClient_pcDict, hm, hEA.1 hext],
          by simp [client_simps, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
            runClient_pcDict, hm],
          by simpa [client_simps, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
            StateTransitionSpec.clientHistory, runClient_pcDict, hm,
              pathCopyCharge, productCharge] using hcost⟩
      | some ℓ =>
        rw [hm] at hext
        have hla_eq : e.1.weightedLA ⟨ℓ, i⟩ (j.val - i.val - 1) =
            weightedLA P.toForwardForest ⟨ℓ, i⟩ (j.val - i.val - 1) := by
          rw [hi.1]; exact WeightedRootedForest.ofAuxForest_weightedLA P.toForwardForest _ _
        have hcost : 2 * logBound (e.2.setAt i).card + logBound e.1.forest.verts.card ≤
            3 * logBound P.totalLabels := by
          have := logBound_mono hcard_i; rw [hcard_F]; omega
        cases hla : e.1.weightedLA ⟨ℓ, i⟩ (j.val - i.val - 1) with
        | none =>
          have htop' := (hEA.2 ℓ hext).1 (hla_eq.symm.trans hla)
          refine ⟨by simp [client_simps, StateTransitionSpec.clientResult,
            StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict,
              runClient_pcAux, hm, hla],
            by simp [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, runClient_pcDict, runClient_pcAux, hm, hla, htop'],
            by simp [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, runClient_pcDict, runClient_pcAux, hm, hla],
            by simpa [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict,
                runClient_pcAux, hm, hla, pathCopyCharge, productCharge,
                dwfCharge_eq_logBound] using hcost⟩
        | some b =>
          have hfin' := ((hEA.2 ℓ hext).2 b (hla_eq.symm.trans hla)).2.2
          refine ⟨by simp [client_simps, StateTransitionSpec.clientResult,
            StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict,
              runClient_pcAux, hm, hla],
            by simp [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, runClient_pcDict, runClient_pcAux, hm, hla, hfin'],
            by simp [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, runClient_pcDict, runClient_pcAux, hm, hla],
            by simpa [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict,
                runClient_pcAux, hm, hla, pathCopyCharge, productCharge,
                dwfCharge_eq_logBound] using hcost⟩
    | hfin z =>
      have hprog : pathCopyUpwardEA i j (ofInt z) = (do
          let m ← pcDict (.minSuffix i (fun ℓ => decide (z ≤ ℓ)))
          match m with
          | none => pure ⊤
          | some ℓ =>
            let ans ← pcAux (.weightedLA ⟨ℓ, i⟩ (j.val - i.val - 1))
            match ans with
            | none => pure ⊤
            | some b => pure (ofInt b.time)) := rfl
      rw [hprog]
      have hmin : avlMinSuffix (fun ℓ => decide (z ≤ ℓ)) (e.2.trees i) =
          finsetSucc (P.labels i) z := by
        rw [avlMinSuffix_eq_min _ (fun x y hxy hx => by simp at hx ⊢; omega) (e.2.valid i).ordered]
        have hfilt : (e.2.trees i).elements.filter (fun ℓ => decide (z ≤ ℓ) = true) =
            (P.labels i).filter (fun ℓ => z ≤ ℓ) := by
          have hs := hi.2 i; rw [AVLDictFamilyState.setAt_eq_elements] at hs; rw [hs]
          ext x; simp
        rw [hfilt]
        cases hmin' : ((P.labels i).filter (fun ℓ => z ≤ ℓ)).min with
        | top =>
          rw [WithTop.recTopCoe_top]
          symm; rw [finsetSucc_eq_none_iff]
          rw [Finset.min_eq_top, Finset.filter_eq_empty_iff] at hmin'
          intro x hx; exact lt_of_not_ge (hmin' hx)
        | coe ℓ =>
          rw [WithTop.recTopCoe_coe]
          symm; have hmem := Finset.mem_of_min hmin'; rw [Finset.mem_filter] at hmem
          exact finsetSucc_eq_some_iff.mpr
            ⟨hmem.1, hmem.2, fun x hx hzx =>
              Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨hx, hzx⟩) hmin'⟩
      cases hm : avlMinSuffix (fun ℓ => decide (z ≤ ℓ)) (e.2.trees i) with
      | none =>
        have hext : extSucc (P.labels i) (ofInt z) = ⊤ := by
          rw [extSucc_ofInt, ← hmin, hm]
        have hcost : 2 * logBound (e.2.setAt i).card ≤ 3 * logBound P.totalLabels := by
          have := logBound_mono hcard_i; omega
        refine ⟨by simp [client_simps, StateTransitionSpec.clientResult,
          StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict, hm],
          by simp [client_simps, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
            runClient_pcDict, hm, hEA.1 hext],
          by simp [client_simps, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
            runClient_pcDict, hm],
          by simpa [client_simps, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
            StateTransitionSpec.clientHistory, runClient_pcDict, hm,
              pathCopyCharge, productCharge] using hcost⟩
      | some ℓ =>
        have hext : extSucc (P.labels i) (ofInt z) = ofInt ℓ := by
          rw [extSucc_ofInt, ← hmin, hm]
        have hla_eq : e.1.weightedLA ⟨ℓ, i⟩ (j.val - i.val - 1) =
            weightedLA P.toForwardForest ⟨ℓ, i⟩ (j.val - i.val - 1) := by
          rw [hi.1]; exact WeightedRootedForest.ofAuxForest_weightedLA P.toForwardForest _ _
        have hcost : 2 * logBound (e.2.setAt i).card + logBound e.1.forest.verts.card ≤
            3 * logBound P.totalLabels := by
          have := logBound_mono hcard_i; rw [hcard_F]; omega
        cases hla : e.1.weightedLA ⟨ℓ, i⟩ (j.val - i.val - 1) with
        | none =>
          have htop' := (hEA.2 ℓ hext).1 (hla_eq.symm.trans hla)
          refine ⟨by simp [client_simps, StateTransitionSpec.clientResult,
            StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict,
              runClient_pcAux, hm, hla],
            by simp [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, runClient_pcDict, runClient_pcAux, hm, hla, htop'],
            by simp [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, runClient_pcDict, runClient_pcAux, hm, hla],
            by simpa [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict,
                runClient_pcAux, hm, hla, pathCopyCharge, productCharge,
                dwfCharge_eq_logBound] using hcost⟩
        | some b =>
          have hfin' := ((hEA.2 ℓ hext).2 b (hla_eq.symm.trans hla)).2.2
          refine ⟨by simp [client_simps, StateTransitionSpec.clientResult,
            StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict,
              runClient_pcAux, hm, hla],
            by simp [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, runClient_pcDict, runClient_pcAux, hm, hla, hfin'],
            by simp [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, runClient_pcDict, runClient_pcAux, hm, hla],
            by simpa [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict,
                runClient_pcAux, hm, hla, pathCopyCharge, productCharge,
                dwfCharge_eq_logBound] using hcost⟩
  refine ⟨fun e hi => ?_, fun e hi => (hcheck e hi).2.2.2⟩
  obtain ⟨hv, hres, hst, _⟩ := hcheck e hi
  exact ⟨hv, hres, by rw [hst]; exact hi⟩

/-- Helper invariant during Phase 3 linking: `e.1` has exact vertex set
`auxNodes P.toForwardForest`, is a subforest of `auxForest P.toForwardForest` matching
`ofAuxForest` on all existing edges, and `e.2` represents `P.labels`. -/
@[expose] def pathSubforestInv (n : ℕ) (P : TemporalPathState n)
    (unlinked : Finset (AuxNode (Fin n))) (e : (pathCopyLowerSpec n).State) : Prop :=
  e.1.forest.verts = auxNodes P.toForwardForest ∧
  (∀ x, x ∈ unlinked → e.1.forest.parent x = none) ∧
  (∀ x, x ∉ unlinked →
    e.1.forest.parent x = auxSigma P.toForwardForest x ∧
    e.1.weight x = (WeightedRootedForest.ofAuxForest P.toForwardForest).weight x) ∧
  (∀ i : Fin n, e.2.setAt i = P.labels i)

/-- When the unlinked set is empty, `pathSubforestInv` yields `pathCopyInv`. -/
theorem pathSubforestInv_empty {n : ℕ} {P : TemporalPathState n}
    {e : (pathCopyLowerSpec n).State} (h : pathSubforestInv n P ∅ e) :
    pathCopyInv n P e := by
  refine ⟨WeightedRootedForest.ext (RootedForest.ext ?_ ?_) ?_, h.2.2.2⟩
  · change e.1.forest.verts = (auxForest P.toForwardForest).verts
    rw [auxForest_verts]; exact h.1
  · funext x
    change e.1.forest.parent x = (auxForest P.toForwardForest).parent x
    rw [auxForest_parent]; exact (h.2.2.1 x (Finset.notMem_empty x)).1
  · funext x
    exact (h.2.2.1 x (Finset.notMem_empty x)).2

/-- Linking a single node `a ∈ unlinked` via `pathCopyLinkFromDict` removes `a` from `unlinked`
while preserving `pathSubforestInv` and costing at most `5 * logBound P.totalLabels`. -/
theorem pathCopyLinkFromDict_spec {n : ℕ} (P : TemporalPathState n)
    (U : Finset (AuxNode (Fin n))) (a : AuxNode (Fin n)) (ha : a ∈ auxNodes P.toForwardForest)
    (haU : a ∈ U) :
    StateTransitionSpec.CostHoare (pathCopyCharge n)
      (pathSubforestInv n P U) (pathCopyLinkFromDict a)
      (fun _ e' => pathSubforestInv n P (U.erase a) e')
      (fun _ => 5 * logBound P.totalLabels) := by
  have ha_mem := (mem_auxNodes_iff P.toForwardForest).mp ha
  have hi_lt : a.vertex.val + 1 < n := by
    have hne := parent_ne_none_of_mem_auxNodes P.toForwardForest ha
    change (TemporalPathState.forwardRootedForest n).parent a.vertex ≠ none at hne
    rw [TemporalPathState.forwardRootedForest_parent] at hne
    by_contra hge; exact hne (by simp [hge])
  have hpa : P.toForwardForest.forest.parent a.vertex = some ⟨a.vertex.val + 1, hi_lt⟩ := by
    change (TemporalPathState.forwardRootedForest n).parent a.vertex =
      some ⟨a.vertex.val + 1, hi_lt⟩
    rw [TemporalPathState.forwardRootedForest_parent]; simp [hi_lt]
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  have hstep : ∀ e, pathSubforestInv n P U e →
      (pathCopyLowerSpec n).ValidHistory e
        ((pathCopyLowerSpec n).clientHistory e (pathCopyLinkFromDict a)) ∧
      pathSubforestInv n P (U.erase a)
        ((pathCopyLowerSpec n).clientState e (pathCopyLinkFromDict a)) ∧
      (pathCopyLowerSpec n).totalCost (pathCopyCharge n) e
        ((pathCopyLowerSpec n).clientHistory e (pathCopyLinkFromDict a)) ≤
        5 * logBound P.totalLabels := by
    intro e hsub
    have hcard_F : e.1.forest.verts.card = P.totalLabels := by
      rw [hsub.1, auxNodes_card, P.toForwardForest_totalLabels]
    have hcard_d : ∀ k, (e.2.setAt k).card ≤ P.totalLabels := fun k => by
      rw [hsub.2.2.2 k]; exact P.card_le_totalLabels k
    have hsub_all : ∀ x p, e.1.forest.parent x = some p →
        (auxForest P.toForwardForest).parent x = some p := by
      intro x p hxp
      by_cases hxU : x ∈ U
      · rw [hsub.2.1 x hxU] at hxp; cases hxp
      · rw [auxForest_parent, ← (hsub.2.2.1 x hxU).1]; exact hxp
    -- Helper: link `a` to `target` when `auxSigma = some target` and `w = auxEdgeWeight a target`.
    have hlink_ok : ∀ (target : AuxNode (Fin n)) (w : ℕ),
        auxSigma P.toForwardForest a = some target → w = auxEdgeWeight P.toForwardForest a target →
        dwfValid e.1 (.link a target w) ∧
        pathSubforestInv n P (U.erase a) (e.1.link a target w, e.2) := by
      intro target w hsig hw
      have htar_mem : target ∈ e.1.forest.verts := hsub.1 ▸ auxSigma_mem P.toForwardForest hsig
      have ha_v : a ∈ e.1.forest.verts := hsub.1 ▸ ha
      have ha_r : e.1.forest.parent a = none := hsub.2.1 a haU
      have hdiff : e.1.forest.rootOf a ≠ e.1.forest.rootOf target :=
        WeightedRootedForest.rootOf_ne_of_subforest_parent hsub_all ha_r
          (by rw [auxForest_parent]; exact hsig)
      have hlk := e.1.link_of_valid (w := w) ha_v htar_mem ha_r hdiff
      refine ⟨⟨ha_v, htar_mem, ha_r, hdiff⟩, hlk.1.trans hsub.1, fun x hx => ?_, fun x hx => ?_,
        hsub.2.2.2⟩
      · have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
        rw [hlk.2.1 x]; simp [hxa, hsub.2.1 x (Finset.mem_erase.mp hx).2]
      · by_cases hxa : x = a
        · subst x
          rw [hlk.2.1 a, hlk.2.2 a]
          simp only [↓reduceIte, hsig, hw, true_and]
          simp [hsig]
        · have hxU : x ∉ U := fun h => hx (Finset.mem_erase.mpr ⟨hxa, h⟩)
          rw [hlk.2.1 x, hlk.2.2 x]
          simp only [hxa, ↓reduceIte]
          exact hsub.2.2.1 x hxU
    have hnone_ok : auxSigma P.toForwardForest a = none → pathSubforestInv n P (U.erase a) e := by
      intro hsig
      refine ⟨hsub.1, fun x hx => hsub.2.1 x (Finset.mem_erase.mp hx).2, fun x hx => ?_, hsub.2.2.2⟩
      by_cases hxa : x = a
      · subst x
        refine ⟨(hsub.2.1 a haU).trans hsig.symm, ?_⟩
        rw [e.1.weight_root a (hsub.2.1 a haU)]
        simp [hsig]
      · exact hsub.2.2.1 x (fun h => hx (Finset.mem_erase.mpr ⟨hxa, h⟩))
    -- Compute `avlMinSuffix` on `D_{a.vertex}` and `D_{v}`:
    have hsSucc_eq : avlMinSuffix (fun z => decide (a.time < z)) (e.2.trees a.vertex) =
        finsetStrictSucc (P.labels a.vertex) a.time := by
      rw [avlMinSuffix_eq_min _ (fun x y hxy hx => by simp at hx ⊢; omega)
        (e.2.valid a.vertex).ordered]
      have hfilt : (e.2.trees a.vertex).elements.filter (fun z => decide (a.time < z) = true) =
          (P.labels a.vertex).filter (fun z => a.time < z) := by
        have hs := hsub.2.2.2 a.vertex; rw [AVLDictFamilyState.setAt_eq_elements] at hs; rw [hs]
        ext z; simp
      rw [hfilt]
      cases hm : ((P.labels a.vertex).filter (fun z => a.time < z)).min with
      | top =>
        rw [WithTop.recTopCoe_top]; symm; rw [finsetStrictSucc_eq_none_iff]
        rw [Finset.min_eq_top, Finset.filter_eq_empty_iff] at hm
        intro z hz; exact not_lt.mp (hm hz)
      | coe m =>
        rw [WithTop.recTopCoe_coe]; symm
        have hmem := Finset.mem_of_min hm; rw [Finset.mem_filter] at hmem
        exact finsetStrictSucc_eq_some_iff.mpr
          ⟨hmem.1, hmem.2, fun z hz hlt => Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨hz, hlt⟩) hm⟩
    let v : Fin n := ⟨a.vertex.val + 1, hi_lt⟩
    have hss_blk : finsetStrictSucc (auxBlock P.toForwardForest v) a =
        (finsetStrictSucc (P.labels a.vertex) a.time).map (fun z => ⟨z, a.vertex⟩) := by
      simpa using finsetStrictSucc_path_block P hi_lt a.time
    unfold pathCopyLinkFromDict
    simp only [hi_lt, ↓reduceDIte]
    by_cases hv_lt : v.val + 1 < n
    · have hv_lt' : a.vertex.val + 1 + 1 < n := hv_lt
      simp only [hv_lt', ↓reduceDIte]
      have hpv : P.toForwardForest.forest.parent v = some ⟨v.val + 1, hv_lt⟩ := by
        change (TemporalPathState.forwardRootedForest n).parent v = some ⟨v.val + 1, hv_lt⟩
        rw [TemporalPathState.forwardRootedForest_parent]; simp [hv_lt]
      have hlNext_eq : avlMinSuffix (fun z => decide (a.time ≤ z)) (e.2.trees v) =
          finsetSucc (P.labels v) a.time := by
        rw [avlMinSuffix_eq_min _ (fun x y hxy hx => by simp at hx ⊢; omega) (e.2.valid v).ordered]
        have hfilt : (e.2.trees v).elements.filter (fun z => decide (a.time ≤ z) = true) =
            (P.labels v).filter (fun z => a.time ≤ z) := by
          have hs := hsub.2.2.2 v; rw [AVLDictFamilyState.setAt_eq_elements] at hs; rw [hs]
          ext z; simp
        rw [hfilt]
        cases hm : ((P.labels v).filter (fun z => a.time ≤ z)).min with
        | top =>
          rw [WithTop.recTopCoe_top]; symm; rw [finsetSucc_eq_none_iff]
          rw [Finset.min_eq_top, Finset.filter_eq_empty_iff] at hm
          intro z hz; exact lt_of_not_ge (hm hz)
        | coe m =>
          rw [WithTop.recTopCoe_coe]; symm
          have hmem := Finset.mem_of_min hm; rw [Finset.mem_filter] at hmem
          exact finsetSucc_eq_some_iff.mpr
            ⟨hmem.1, hmem.2, fun z hz hle =>
              Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨hz, hle⟩) hm⟩
      have hcost_all : 2 * logBound (e.2.setAt a.vertex).card +
          2 * logBound (e.2.setAt v).card + logBound e.1.forest.verts.card ≤
          5 * logBound P.totalLabels := by
        have h1 := logBound_mono (hcard_d a.vertex)
        have h2 := logBound_mono (hcard_d v)
        rw [hcard_F]; omega
      have hsig_eq : auxSigma P.toForwardForest a =
          match finsetStrictSucc (P.labels a.vertex) a.time, finsetSucc (P.labels v) a.time with
          | none, none => none
          | none, some ℓ' => some ⟨ℓ', v⟩
          | some ℓp, none => some ⟨ℓp, a.vertex⟩
          | some ℓp, some ℓ' => if ℓp ≤ ℓ' then some ⟨ℓp, a.vertex⟩ else some ⟨ℓ', v⟩ := by
        rw [auxSigma_of_parent_nonroot P.toForwardForest ha hpa hpv, hss_blk]
        have hlab : P.toForwardForest.labels v = P.labels v := rfl
        rw [hlab]
        cases finsetStrictSucc (P.labels a.vertex) a.time <;>
          cases finsetSucc (P.labels v) a.time <;> rfl
      have hw0 : ∀ z, auxEdgeWeight P.toForwardForest a ⟨z, a.vertex⟩ = 0 := fun z => by
        rw [auxEdgeWeight_eq]; simp
      have hw1 : ∀ z, auxEdgeWeight P.toForwardForest a ⟨z, v⟩ = 1 := fun z => by
        rw [auxEdgeWeight_eq]
        have hne : P.toForwardForest.forest.parent a.vertex ≠
            P.toForwardForest.forest.parent v := by
          rw [hpa, hpv]; intro h
          exact P.toForwardForest.forest.parent_ne_self hpv (Option.some.inj h)
        simp only [hne, ↓reduceIte]
      dsimp only [v] at hcost_all hlNext_eq
      cases hs1 : avlMinSuffix (fun z => decide (a.time < z)) (e.2.trees a.vertex) with
      | none =>
        cases hs2 : avlMinSuffix (fun z => decide (a.time ≤ z))
            (e.2.trees ⟨a.vertex.val + 1, hi_lt⟩) with
        | none =>
          rw [← hsSucc_eq, hs1, ← hlNext_eq, hs2] at hsig_eq
          refine ⟨by simp [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, StateTransitionSpec.clientHistory,
              runClient_pcDict, hs1, hs2],
            by simpa [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, runClient_pcDict, hs1, hs2] using hnone_ok hsig_eq,
            by
              simp only [client_simps, StateTransitionSpec.clientResult,
                StateTransitionSpec.clientState, StateTransitionSpec.clientHistory,
                runClient_pcDict, hs1, hs2, pathCopyCharge, productCharge,
                avlDictCharge_minSuffix, StateTransitionSpec.totalCost_append,
                StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil,
                StateTransitionSpec.run_cons, StateTransitionSpec.run_nil,
                avlDictStep_minSuffix, add_zero]
              omega⟩
        | some ℓ' =>
          rw [← hsSucc_eq, hs1, ← hlNext_eq, hs2] at hsig_eq
          obtain ⟨hval, hinv'⟩ := hlink_ok ⟨ℓ', v⟩ 1 hsig_eq (hw1 ℓ').symm
          dsimp only [v] at hval hinv'
          refine ⟨by simp [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict,
              runClient_pcAux, hs1, hs2, hval],
            by simpa [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, runClient_pcDict, runClient_pcAux, hs1, hs2]
              using hinv',
            by
              simp only [client_simps, StateTransitionSpec.clientResult,
                StateTransitionSpec.clientState, StateTransitionSpec.clientHistory,
                runClient_pcDict, runClient_pcAux, hs1, hs2, pathCopyCharge, productCharge,
                avlDictCharge_minSuffix, dwfCharge_eq_logBound,
                StateTransitionSpec.totalCost_append, StateTransitionSpec.totalCost_cons,
                StateTransitionSpec.totalCost_nil, StateTransitionSpec.run_cons,
                StateTransitionSpec.run_nil, avlDictStep_minSuffix, dwfStep_link, add_zero]
              omega⟩
      | some ℓp =>
        cases hs2 : avlMinSuffix (fun z => decide (a.time ≤ z))
            (e.2.trees ⟨a.vertex.val + 1, hi_lt⟩) with
        | none =>
          rw [← hsSucc_eq, hs1, ← hlNext_eq, hs2] at hsig_eq
          obtain ⟨hval, hinv'⟩ := hlink_ok ⟨ℓp, a.vertex⟩ 0 hsig_eq (hw0 ℓp).symm
          refine ⟨by simp [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict,
              runClient_pcAux, hs1, hs2, hval],
            by simpa [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, runClient_pcDict, runClient_pcAux, hs1, hs2]
              using hinv',
            by
              simp only [client_simps, StateTransitionSpec.clientResult,
                StateTransitionSpec.clientState, StateTransitionSpec.clientHistory,
                runClient_pcDict, runClient_pcAux, hs1, hs2, pathCopyCharge, productCharge,
                avlDictCharge_minSuffix, dwfCharge_eq_logBound,
                StateTransitionSpec.totalCost_append, StateTransitionSpec.totalCost_cons,
                StateTransitionSpec.totalCost_nil, StateTransitionSpec.run_cons,
                StateTransitionSpec.run_nil, avlDictStep_minSuffix, dwfStep_link, add_zero]
              omega⟩
        | some ℓ' =>
          rw [← hsSucc_eq, hs1, ← hlNext_eq, hs2] at hsig_eq
          by_cases hle : ℓp ≤ ℓ'
          · simp only [hle, ↓reduceIte] at hsig_eq ⊢
            obtain ⟨hval, hinv'⟩ := hlink_ok ⟨ℓp, a.vertex⟩ 0 hsig_eq (hw0 ℓp).symm
            refine ⟨by simp [client_simps, StateTransitionSpec.clientResult,
                StateTransitionSpec.clientState, StateTransitionSpec.clientHistory,
                runClient_pcDict, runClient_pcAux, hs1, hs2, hle, hval],
              by simpa [client_simps, StateTransitionSpec.clientResult,
                StateTransitionSpec.clientState, runClient_pcDict, runClient_pcAux, hs1, hs2, hle]
                using hinv',
              by
                simp only [client_simps, StateTransitionSpec.clientResult,
                  StateTransitionSpec.clientState, StateTransitionSpec.clientHistory,
                  runClient_pcDict, runClient_pcAux, hs1, hs2, hle, ↓reduceIte, pathCopyCharge,
                  productCharge, avlDictCharge_minSuffix, dwfCharge_eq_logBound,
                  StateTransitionSpec.totalCost_append, StateTransitionSpec.totalCost_cons,
                  StateTransitionSpec.totalCost_nil, StateTransitionSpec.run_cons,
                  StateTransitionSpec.run_nil, avlDictStep_minSuffix, dwfStep_link, add_zero]
                omega⟩
          · simp only [hle, ↓reduceIte] at hsig_eq ⊢
            obtain ⟨hval, hinv'⟩ := hlink_ok ⟨ℓ', v⟩ 1 hsig_eq (hw1 ℓ').symm
            dsimp only [v] at hval hinv'
            refine ⟨by simp [client_simps, StateTransitionSpec.clientResult,
                StateTransitionSpec.clientState, StateTransitionSpec.clientHistory,
                runClient_pcDict, runClient_pcAux, hs1, hs2, hle, hval],
              by simpa [client_simps, StateTransitionSpec.clientResult,
                StateTransitionSpec.clientState, runClient_pcDict, runClient_pcAux, hs1, hs2, hle]
                using hinv',
              by
                simp only [client_simps, StateTransitionSpec.clientResult,
                  StateTransitionSpec.clientState, StateTransitionSpec.clientHistory,
                  runClient_pcDict, runClient_pcAux, hs1, hs2, hle, ↓reduceIte, pathCopyCharge,
                  productCharge, avlDictCharge_minSuffix, dwfCharge_eq_logBound,
                  StateTransitionSpec.totalCost_append, StateTransitionSpec.totalCost_cons,
                  StateTransitionSpec.totalCost_nil, StateTransitionSpec.run_cons,
                  StateTransitionSpec.run_nil, avlDictStep_minSuffix, dwfStep_link, add_zero]
                omega⟩
    · have hv_lt' : ¬(a.vertex.val + 1 + 1 < n) := hv_lt
      simp only [hv_lt', ↓reduceDIte]
      have hpv : P.toForwardForest.forest.parent v = none := by
        change (TemporalPathState.forwardRootedForest n).parent v = none
        rw [TemporalPathState.forwardRootedForest_parent]; simp [hv_lt]
      have hcost_all : 2 * logBound (e.2.setAt a.vertex).card + logBound e.1.forest.verts.card ≤
          5 * logBound P.totalLabels := by
        have h1 := logBound_mono (hcard_d a.vertex); rw [hcard_F]; omega
      have hsig_eq : auxSigma P.toForwardForest a =
          (finsetStrictSucc (P.labels a.vertex) a.time).map (fun z => ⟨z, a.vertex⟩) := by
        rw [auxSigma_of_parent_root P.toForwardForest ha hpa hpv, hss_blk]
      cases hs1 : avlMinSuffix (fun z => decide (a.time < z)) (e.2.trees a.vertex) with
      | none =>
        rw [← hsSucc_eq, hs1] at hsig_eq
        refine ⟨by simp [client_simps, StateTransitionSpec.clientResult,
            StateTransitionSpec.clientState, StateTransitionSpec.clientHistory,
            runClient_pcDict, hs1],
          by simpa [client_simps, StateTransitionSpec.clientResult,
            StateTransitionSpec.clientState, runClient_pcDict, hs1] using hnone_ok hsig_eq,
          by
            simp only [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict,
              hs1, pathCopyCharge, productCharge, avlDictCharge_minSuffix,
              StateTransitionSpec.totalCost_append, StateTransitionSpec.totalCost_cons,
              StateTransitionSpec.totalCost_nil, StateTransitionSpec.run_cons,
              StateTransitionSpec.run_nil, avlDictStep_minSuffix, add_zero]
            omega⟩
      | some ℓp =>
        rw [← hsSucc_eq, hs1] at hsig_eq
        have hw0 : auxEdgeWeight P.toForwardForest a ⟨ℓp, a.vertex⟩ = 0 := by
          rw [auxEdgeWeight_eq]; simp
        obtain ⟨hval, hinv'⟩ := hlink_ok ⟨ℓp, a.vertex⟩ 0 hsig_eq hw0.symm
        refine ⟨by simp [client_simps, StateTransitionSpec.clientResult,
            StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict,
            runClient_pcAux, hs1, hval],
          by simpa [client_simps, StateTransitionSpec.clientResult,
            StateTransitionSpec.clientState, runClient_pcDict, runClient_pcAux, hs1] using hinv',
          by
            simp only [client_simps, StateTransitionSpec.clientResult,
              StateTransitionSpec.clientState, StateTransitionSpec.clientHistory, runClient_pcDict,
              runClient_pcAux, hs1, pathCopyCharge, productCharge, avlDictCharge_minSuffix,
              dwfCharge_eq_logBound, StateTransitionSpec.totalCost_append,
              StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil,
              StateTransitionSpec.run_cons, StateTransitionSpec.run_nil,
              avlDictStep_minSuffix, dwfStep_link, add_zero]
            omega⟩
  exact ⟨fun e h => ⟨(hstep e h).1, (hstep e h).2.1⟩, fun e h => (hstep e h).2.2⟩


end Papers.arxiv_2409_18750
