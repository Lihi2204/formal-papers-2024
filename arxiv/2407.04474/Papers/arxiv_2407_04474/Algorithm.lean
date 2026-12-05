module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Kurt Mehlhorn, Nidhi
   Rathi, "Welfare-Optimal Serial Dictatorships have Polynomial Query Complexity",
   arXiv:2407.04474, https://arxiv.org/abs/2407.04474. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.RandomAssignment.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2407_04474.Defs
public import Papers.arxiv_2407_04474.PoSD

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1: Query-Efficient Welfare-Optimal Serial Dictatorship

This module formalizes Algorithm 1 (`alg:matching-poly`, `main.tex:359-415`) of Caragiannis,
Mehlhorn, and Rathi (`arXiv:2407.04474`), taking strictly `QueryOracle n` access (never peeking
directly at the underlying weights or rankings of `G`).

To restore rank consistency on line 410 (`step:rank`) and in Phase 2 (`main.tex:382-386`) while
preserving known-before-unknown tie breaking within equal-proxy-weight buckets, we implement
single-item rank reinsertion (`reinsertPred`), which moves only the single updated item without
altering the relative order of the remaining `n - 1` items.

## Main definitions

* `Papers.arxiv_2407_04474.moveRank`, `reinsertPred`: single-item rank reinsertion preserving
  relative order of all other items.
* `Papers.arxiv_2407_04474.KnownBeforeUnknown`: tie-breaking invariant placing known edges
  (`∈ E*`) before unknown edges within every equal-proxy-weight bucket.
* `Papers.arxiv_2407_04474.ProxyState`, `AlgState`: proxy graph and algorithm execution state
  tracking distinct oracle queries (`queryLog`), raw oracle calls, and update counters.
* `Papers.arxiv_2407_04474.phase1`, `phase2`, `whileStep`, `runWhileLoop`, `algMatchingPoly`:
  the phases and full execution of Algorithm 1.
-/

public section

namespace Papers.arxiv_2407_04474

open Cslib.GameTheory.RandomAssignment

/-! ### Single-item rank reinsertion -/

/-- Underlying map moving rank `old` to rank `pos` and shifting the intervening ranks by `1`. -/
private def moveRankFun {n : ℕ} (old pos r : Fin n) : Fin n :=
  if r = old then pos
  else if old.val < pos.val then
    if h : old.val < r.val ∧ r.val ≤ pos.val then ⟨r.val - 1, by omega⟩ else r
  else if pos.val < old.val then
    if h : pos.val ≤ r.val ∧ r.val < old.val then ⟨r.val + 1, by have := old.isLt; omega⟩ else r
  else r

private lemma moveRankFun_left_inv {n : ℕ} (old pos r : Fin n) :
    moveRankFun pos old (moveRankFun old pos r) = r := by
  apply Fin.ext
  unfold moveRankFun
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- The permutation on `Fin n` that moves `old` to `pos` while preserving the relative order of
all other ranks. -/
def moveRank {n : ℕ} (old pos : Fin n) : Equiv.Perm (Fin n) where
  toFun := moveRankFun old pos
  invFun := moveRankFun pos old
  left_inv := moveRankFun_left_inv old pos
  right_inv := moveRankFun_left_inv pos old

lemma moveRank_self {n : ℕ} (old pos : Fin n) : moveRank old pos old = pos := by
  change moveRankFun old pos old = pos
  simp [moveRankFun]

lemma moveRank_lt_iff_of_ne {n : ℕ} (old pos : Fin n) {r₁ r₂ : Fin n}
    (h₁ : r₁ ≠ old) (h₂ : r₂ ≠ old) :
    moveRank old pos r₁ < moveRank old pos r₂ ↔ r₁ < r₂ := by
  have h1v : r₁.val ≠ old.val := fun h => h₁ (Fin.ext h)
  have h2v : r₂.val ≠ old.val := fun h => h₂ (Fin.ext h)
  change (moveRankFun old pos r₁).val < (moveRankFun old pos r₂).val ↔ r₁.val < r₂.val
  unfold moveRankFun
  simp only [h₁, h₂, ↓reduceIte]
  split_ifs <;> simp_all <;> omega

/-- Reinsert item `x` in strict ranking `π : Equiv.Perm (Fin n)` immediately after all items
`y ≠ x` satisfying `P y`, preserving the relative order of all items `y ≠ x`. -/
def reinsertPred {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) (P : Fin n → Prop)
    [DecidablePred P] : Equiv.Perm (Fin n) :=
  let k := (Finset.univ.filter fun y : Fin n => y ≠ x ∧ P y).card
  have hk : k < n := by
    have hss : (Finset.univ.filter fun y : Fin n => y ≠ x ∧ P y) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨x, Finset.mem_univ x, by simp⟩
    simpa [k] using Finset.card_lt_card hss
  (moveRank (π.symm x) ⟨k, hk⟩).symm.trans π

lemma reinsertPred_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) (P : Fin n → Prop)
    [DecidablePred P] (y : Fin n) :
    (reinsertPred π x P).symm y =
      moveRank (π.symm x)
        ⟨(Finset.univ.filter fun z : Fin n => z ≠ x ∧ P z).card, by
          have hss : (Finset.univ.filter fun z : Fin n => z ≠ x ∧ P z) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
            exact ⟨x, Finset.mem_univ x, by simp⟩
          simpa using Finset.card_lt_card hss⟩
        (π.symm y) := by
  rfl

lemma reinsertPred_symm_self {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) (P : Fin n → Prop)
    [DecidablePred P] :
    ((reinsertPred π x P).symm x).val =
      (Finset.univ.filter fun z : Fin n => z ≠ x ∧ P z).card := by
  rw [reinsertPred_symm_apply, moveRank_self]

/-- `reinsertPred` preserves the relative order of all pairs of items different from `x`. -/
lemma reinsertPred_rank_lt_iff_of_ne {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n)
    (P : Fin n → Prop) [DecidablePred P] {y₁ y₂ : Fin n} (h₁ : y₁ ≠ x) (h₂ : y₂ ≠ x) :
    (reinsertPred π x P).symm y₁ < (reinsertPred π x P).symm y₂ ↔ π.symm y₁ < π.symm y₂ := by
  rw [reinsertPred_symm_apply, reinsertPred_symm_apply]
  exact moveRank_lt_iff_of_ne _ _ (fun h => h₁ (π.symm.injective h))
    (fun h => h₂ (π.symm.injective h))

/-- When `P` is downward-closed on `{y | y ≠ x}` under `π`, an item `y ≠ x` precedes `x` after
`reinsertPred π x P` if and only if `P y` holds. -/
lemma reinsertPred_rank_lt_self_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n)
    (P : Fin n → Prop) [DecidablePred P]
    (hdown : ∀ y₁ y₂ : Fin n, y₁ ≠ x → y₂ ≠ x → π.symm y₁ < π.symm y₂ → P y₂ → P y₁)
    {y : Fin n} (hy : y ≠ x) :
    (reinsertPred π x P).symm y < (reinsertPred π x P).symm x ↔ P y := by
  let S : Finset (Fin n) := Finset.univ.filter fun z => z ≠ x ∧ P z
  let pos : Fin n := (reinsertPred π x P).symm x
  let T : Finset (Fin n) := Finset.univ.filter fun z => (reinsertPred π x P).symm z < pos
  have hpos_val : pos.val = S.card := reinsertPred_symm_self π x P
  have hT_card : T.card = S.card := by
    have hbij : T.card = (Finset.univ.filter fun r : Fin n => r < pos).card := by
      refine Finset.card_nbij (fun z => (reinsertPred π x P).symm z) ?_ ?_ ?_
      · intro z hz
        simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hz
      · intro a _ b _ hab
        exact (reinsertPred π x P).symm.injective hab
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨reinsertPred π x P r, ?_, by simp⟩
        simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply]
        exact hr
    rw [hbij, ← hpos_val]
    have hlt_card : (Finset.univ.filter fun r : Fin n => r < pos).card = pos.val := by
      have hbij2 : (Finset.univ.filter fun r : Fin n => r < pos).card =
          (Finset.range pos.val).card := by
        refine Finset.card_nbij Fin.val ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr hr)
        · intro a _ b _ hab
          exact Fin.ext hab
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_range] at hm
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hm
      rw [hbij2, Finset.card_range]
    exact hlt_card
  have hST : S = T := by
    apply Finset.eq_of_subset_of_card_le _ hT_card.le
    intro a ha
    by_contra haT
    have hnot_sub : ¬ T ⊆ S := by
      intro hTS
      have heq : T = S := Finset.eq_of_subset_of_card_le hTS hT_card.ge
      exact haT (heq ▸ ha)
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨b, hbT, hbS⟩ := hnot_sub
    rw [Finset.mem_filter] at ha hbT
    have hax : a ≠ x := ha.2.1
    have hPa : P a := ha.2.2
    have hbx : b ≠ x := by
      intro h; subst h
      exact lt_irrefl _ hbT.2
    have hnotPb : ¬ P b := fun hPb => hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbx, hPb⟩)
    have hlt_ab : (reinsertPred π x P).symm b < (reinsertPred π x P).symm a := by
      have hpos_le : pos ≤ (reinsertPred π x P).symm a := by
        by_contra hlt
        push Not at hlt
        exact haT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact lt_of_lt_of_le hbT.2 hpos_le
    have hlt_old : π.symm b < π.symm a :=
      (reinsertPred_rank_lt_iff_of_ne π x P hbx hax).mp hlt_ab
    exact hnotPb (hdown b a hbx hax hlt_old hPa)
  have hmem : y ∈ T ↔ y ∈ S := by rw [hST]
  simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem.trans ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩

/-! ### Proxy graph updates and tie-breaking invariant -/

/-- Within every equal-proxy-weight bucket of agent `i`, every known edge (`∈ E*`) precedes every
unknown edge (`∉ E*`). -/
@[expose] def KnownBeforeUnknown {n : ℕ} (w' : Fin n → Fin n → ℝ) (p' : Profile n)
    (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ i j₁ j₂ : Fin n, w' i j₁ = w' i j₂ → (i, j₁) ∈ E → (i, j₂) ∉ E →
    (p' i).symm j₁ < (p' i).symm j₂

/-- Update a single edge weight `(a, x)` to `v`. -/
@[expose] def updateEdgeWeight {n : ℕ} (w' : Fin n → Fin n → ℝ) (a x : Fin n) (v : ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j => if i = a ∧ j = x then v else w' i j

lemma updateEdgeWeight_self {n : ℕ} (w' : Fin n → Fin n → ℝ) (a x : Fin n) (v : ℝ) :
    updateEdgeWeight w' a x v a x = v := by
  simp [updateEdgeWeight]

lemma updateEdgeWeight_of_ne {n : ℕ} (w' : Fin n → Fin n → ℝ) (a x : Fin n) (v : ℝ)
    {i j : Fin n} (h : i ≠ a ∨ j ≠ x) :
    updateEdgeWeight w' a x v i j = w' i j := by
  unfold updateEdgeWeight
  split_ifs with heq
  · rcases h with hi | hj
    · exact (hi heq.1).elim
    · exact (hj heq.2).elim
  · rfl

/-- Update a single agent `a`'s ranking in `p'` by reinserting item `x` at the TOP of its
equal-weight bucket (`P y := w' a y > v`, used when `(a, x)` becomes known in Phase 2 / C2). -/
noncomputable def reinsertProfileTop {n : ℕ} (p' : Profile n) (w' : Fin n → Fin n → ℝ)
    (a x : Fin n) (v : ℝ) : Profile n := by
  classical
  exact Function.update p' a (reinsertPred (p' a) x (fun y => v < w' a y))

/-- Update a single agent `a`'s ranking in `p'` by reinserting item `x` at the BOTTOM of its
equal-weight bucket (`P y := w' a y ≥ v`, used when unknown `(a, x)` decreases weight in C3). -/
noncomputable def reinsertProfileBottom {n : ℕ} (p' : Profile n) (w' : Fin n → Fin n → ℝ)
    (a x : Fin n) (v : ℝ) : Profile n := by
  classical
  exact Function.update p' a (reinsertPred (p' a) x (fun y => v ≤ w' a y))

/-- Swap the ranks of items `x` and `y` in agent `a`'s proxy ranking (Case C4, line 408). -/
def swapProfileItems {n : ℕ} (p' : Profile n) (a x y : Fin n) : Profile n :=
  Function.update p' a ((p' a).trans (Equiv.swap x y))

lemma swapProfileItems_symm_apply {n : ℕ} (p' : Profile n) (a x y j : Fin n) :
    (swapProfileItems p' a x y a).symm j = (p' a).symm (Equiv.swap x y j) := by
  simp [swapProfileItems]

lemma swapProfileItems_apply_ne {n : ℕ} (p' : Profile n) (a x y : Fin n) {i : Fin n} (hi : i ≠ a) :
    swapProfileItems p' a x y i = p' i := by
  simp [swapProfileItems, hi]

lemma reinsertProfileTop_apply_ne {n : ℕ} (p' : Profile n) (w' : Fin n → Fin n → ℝ)
    (a x : Fin n) (v : ℝ) {i : Fin n} (hi : i ≠ a) :
    reinsertProfileTop p' w' a x v i = p' i := by
  simp [reinsertProfileTop, hi]

lemma reinsertProfileBottom_apply_ne {n : ℕ} (p' : Profile n) (w' : Fin n → Fin n → ℝ)
    (a x : Fin n) (v : ℝ) {i : Fin n} (hi : i ≠ a) :
    reinsertProfileBottom p' w' a x v i = p' i := by
  simp [reinsertProfileBottom, hi]

lemma reinsertProfileTop_rank_lt_iff_of_ne {n : ℕ} (p' : Profile n) (w' : Fin n → Fin n → ℝ)
    (a x : Fin n) (v : ℝ) {y₁ y₂ : Fin n} (h₁ : y₁ ≠ x) (h₂ : y₂ ≠ x) :
    (reinsertProfileTop p' w' a x v a).symm y₁ < (reinsertProfileTop p' w' a x v a).symm y₂ ↔
      (p' a).symm y₁ < (p' a).symm y₂ := by
  classical
  simp only [reinsertProfileTop, Function.update_self]
  exact reinsertPred_rank_lt_iff_of_ne (p' a) x _ h₁ h₂

lemma reinsertProfileBottom_rank_lt_iff_of_ne {n : ℕ} (p' : Profile n) (w' : Fin n → Fin n → ℝ)
    (a x : Fin n) (v : ℝ) {y₁ y₂ : Fin n} (h₁ : y₁ ≠ x) (h₂ : y₂ ≠ x) :
    (reinsertProfileBottom p' w' a x v a).symm y₁ <
      (reinsertProfileBottom p' w' a x v a).symm y₂ ↔ (p' a).symm y₁ < (p' a).symm y₂ := by
  classical
  simp only [reinsertProfileBottom, Function.update_self]
  exact reinsertPred_rank_lt_iff_of_ne (p' a) x _ h₁ h₂

/-- Reinserting a newly known item `(a, x)` with weight `v` at the top of its bucket preserves
`RankConsistent` and `KnownBeforeUnknown`. -/
lemma reinsertProfileTop_preserves {n : ℕ} {w' : Fin n → Fin n → ℝ} {p' : Profile n}
    {E : Finset (Fin n × Fin n)} (hrc : RankConsistent w' p')
    (hkbu : KnownBeforeUnknown w' p' E) (a x : Fin n) (v : ℝ) :
    RankConsistent (updateEdgeWeight w' a x v) (reinsertProfileTop p' w' a x v) ∧
      KnownBeforeUnknown (updateEdgeWeight w' a x v) (reinsertProfileTop p' w' a x v)
        (insert (a, x) E) := by
  classical
  have hdown : ∀ y₁ y₂ : Fin n, y₁ ≠ x → y₂ ≠ x → (p' a).symm y₁ < (p' a).symm y₂ →
      v < w' a y₂ → v < w' a y₁ := fun y₁ y₂ _ _ hlt hv =>
    lt_of_lt_of_le hv (hrc.weight_le_of_rank_lt hlt)
  have hlt_x : ∀ y : Fin n, y ≠ x →
      ((reinsertProfileTop p' w' a x v a).symm y < (reinsertProfileTop p' w' a x v a).symm x ↔
        v < w' a y) := by
    intro y hy
    simp only [reinsertProfileTop, Function.update_self]
    exact reinsertPred_rank_lt_self_iff (p' a) x _ hdown hy
  constructor
  · intro i j₁ j₂ hgt
    by_cases hi : i = a
    · subst hi
      by_cases h1 : j₁ = x <;> by_cases h2 : j₂ = x
      · subst h1 h2; exact (lt_irrefl _ hgt).elim
      · subst h1
        rw [updateEdgeWeight_self, updateEdgeWeight_of_ne _ _ _ _ (Or.inr h2)] at hgt
        have hnot : ¬ (reinsertProfileTop p' w' i j₁ v i).symm j₂ <
            (reinsertProfileTop p' w' i j₁ v i).symm j₁ := by
          rw [hlt_x j₂ h2]; linarith
        exact lt_of_le_of_ne (not_lt.mp hnot)
          (fun h => h2 ((reinsertProfileTop p' w' i j₁ v i).symm.injective h.symm))
      · subst h2
        rw [updateEdgeWeight_self, updateEdgeWeight_of_ne _ _ _ _ (Or.inr h1)] at hgt
        exact (hlt_x j₁ h1).mpr hgt
      · rw [updateEdgeWeight_of_ne _ _ _ _ (Or.inr h1),
          updateEdgeWeight_of_ne _ _ _ _ (Or.inr h2)] at hgt
        exact (reinsertProfileTop_rank_lt_iff_of_ne p' w' i x v h1 h2).mpr (hrc i j₁ j₂ hgt)
    · rw [updateEdgeWeight_of_ne _ _ _ _ (Or.inl hi),
        updateEdgeWeight_of_ne _ _ _ _ (Or.inl hi)] at hgt
      rw [reinsertProfileTop_apply_ne p' w' a x v hi]
      exact hrc i j₁ j₂ hgt
  · intro i j₁ j₂ heq h1in h2out
    have h2ne_ax : (i, j₂) ≠ (a, x) := fun h => h2out (h ▸ Finset.mem_insert_self _ _)
    have h2outE : (i, j₂) ∉ E := fun h => h2out (Finset.mem_insert_of_mem h)
    by_cases hi : i = a
    · subst hi
      have h2x : j₂ ≠ x := fun h => h2ne_ax (by rw [h])
      by_cases h1x : j₁ = x
      · subst h1x
        rw [updateEdgeWeight_self, updateEdgeWeight_of_ne _ _ _ _ (Or.inr h2x)] at heq
        have hnot : ¬ (reinsertProfileTop p' w' i j₁ v i).symm j₂ <
            (reinsertProfileTop p' w' i j₁ v i).symm j₁ := by
          rw [hlt_x j₂ h2x]; linarith
        exact lt_of_le_of_ne (not_lt.mp hnot)
          (fun h => h2x ((reinsertProfileTop p' w' i j₁ v i).symm.injective h.symm))
      · have h1inE : (i, j₁) ∈ E := by
          rcases Finset.mem_insert.mp h1in with h | h
          · exact (h1x (Prod.mk.inj h).2).elim
          · exact h
        rw [updateEdgeWeight_of_ne _ _ _ _ (Or.inr h1x),
          updateEdgeWeight_of_ne _ _ _ _ (Or.inr h2x)] at heq
        exact (reinsertProfileTop_rank_lt_iff_of_ne p' w' i x v h1x h2x).mpr
          (hkbu i j₁ j₂ heq h1inE h2outE)
    · have h1inE : (i, j₁) ∈ E := by
        rcases Finset.mem_insert.mp h1in with h | h
        · exact (hi (Prod.mk.inj h).1).elim
        · exact h
      rw [updateEdgeWeight_of_ne _ _ _ _ (Or.inl hi),
        updateEdgeWeight_of_ne _ _ _ _ (Or.inl hi)] at heq
      rw [reinsertProfileTop_apply_ne p' w' a x v hi]
      exact hkbu i j₁ j₂ heq h1inE h2outE

/-- Reinserting an unknown item `(a, x) ∉ E` whose weight decreased to `v` at the bottom of its
bucket preserves `RankConsistent` and `KnownBeforeUnknown`. -/
lemma reinsertProfileBottom_preserves {n : ℕ} {w' : Fin n → Fin n → ℝ} {p' : Profile n}
    {E : Finset (Fin n × Fin n)} (hrc : RankConsistent w' p')
    (hkbu : KnownBeforeUnknown w' p' E) {a x : Fin n} (hx : (a, x) ∉ E) (v : ℝ) :
    RankConsistent (updateEdgeWeight w' a x v) (reinsertProfileBottom p' w' a x v) ∧
      KnownBeforeUnknown (updateEdgeWeight w' a x v) (reinsertProfileBottom p' w' a x v) E := by
  classical
  have hdown : ∀ y₁ y₂ : Fin n, y₁ ≠ x → y₂ ≠ x → (p' a).symm y₁ < (p' a).symm y₂ →
      v ≤ w' a y₂ → v ≤ w' a y₁ := fun y₁ y₂ _ _ hlt hv =>
    le_trans hv (hrc.weight_le_of_rank_lt hlt)
  have hlt_x : ∀ y : Fin n, y ≠ x →
      ((reinsertProfileBottom p' w' a x v a).symm y <
        (reinsertProfileBottom p' w' a x v a).symm x ↔ v ≤ w' a y) := by
    intro y hy
    simp only [reinsertProfileBottom, Function.update_self]
    exact reinsertPred_rank_lt_self_iff (p' a) x _ hdown hy
  constructor
  · intro i j₁ j₂ hgt
    by_cases hi : i = a
    · subst hi
      by_cases h1 : j₁ = x <;> by_cases h2 : j₂ = x
      · subst h1 h2; exact (lt_irrefl _ hgt).elim
      · subst h1
        rw [updateEdgeWeight_self, updateEdgeWeight_of_ne _ _ _ _ (Or.inr h2)] at hgt
        have hnot : ¬ (reinsertProfileBottom p' w' i j₁ v i).symm j₂ <
            (reinsertProfileBottom p' w' i j₁ v i).symm j₁ := by
          rw [hlt_x j₂ h2]; linarith
        exact lt_of_le_of_ne (not_lt.mp hnot)
          (fun h => h2 ((reinsertProfileBottom p' w' i j₁ v i).symm.injective h.symm))
      · subst h2
        rw [updateEdgeWeight_self, updateEdgeWeight_of_ne _ _ _ _ (Or.inr h1)] at hgt
        exact (hlt_x j₁ h1).mpr hgt.le
      · rw [updateEdgeWeight_of_ne _ _ _ _ (Or.inr h1),
          updateEdgeWeight_of_ne _ _ _ _ (Or.inr h2)] at hgt
        exact (reinsertProfileBottom_rank_lt_iff_of_ne p' w' i x v h1 h2).mpr (hrc i j₁ j₂ hgt)
    · rw [updateEdgeWeight_of_ne _ _ _ _ (Or.inl hi),
        updateEdgeWeight_of_ne _ _ _ _ (Or.inl hi)] at hgt
      rw [reinsertProfileBottom_apply_ne p' w' a x v hi]
      exact hrc i j₁ j₂ hgt
  · intro i j₁ j₂ heq h1in h2out
    by_cases hi : i = a
    · subst hi
      have h1x : j₁ ≠ x := fun h => hx (h ▸ h1in)
      by_cases h2x : j₂ = x
      · subst h2x
        rw [updateEdgeWeight_self, updateEdgeWeight_of_ne _ _ _ _ (Or.inr h1x)] at heq
        exact (hlt_x j₁ h1x).mpr heq.ge
      · rw [updateEdgeWeight_of_ne _ _ _ _ (Or.inr h1x),
          updateEdgeWeight_of_ne _ _ _ _ (Or.inr h2x)] at heq
        exact (reinsertProfileBottom_rank_lt_iff_of_ne p' w' i x v h1x h2x).mpr
          (hkbu i j₁ j₂ heq h1in h2out)
    · rw [updateEdgeWeight_of_ne _ _ _ _ (Or.inl hi),
        updateEdgeWeight_of_ne _ _ _ _ (Or.inl hi)] at heq
      rw [reinsertProfileBottom_apply_ne p' w' a x v hi]
      exact hkbu i j₁ j₂ heq h1in h2out

/-- Swapping two known items `(a, x), (a, y) ∈ E` of equal proxy weight preserves both
`RankConsistent` and `KnownBeforeUnknown`. -/
lemma swapProfileItems_preserves {n : ℕ} {w' : Fin n → Fin n → ℝ} {p' : Profile n}
    {E : Finset (Fin n × Fin n)} (hrc : RankConsistent w' p')
    (hkbu : KnownBeforeUnknown w' p' E) {a x y : Fin n} (hw : w' a x = w' a y)
    (hxE : (a, x) ∈ E) (hyE : (a, y) ∈ E) :
    RankConsistent w' (swapProfileItems p' a x y) ∧
      KnownBeforeUnknown w' (swapProfileItems p' a x y) E := by
  have hswap_w : ∀ j : Fin n, w' a (Equiv.swap x y j) = w' a j := by
    intro j
    by_cases hjx : j = x
    · subst hjx; simp [hw]
    · by_cases hjy : j = y
      · subst hjy; simp [hw]
      · simp [Equiv.swap_apply_of_ne_of_ne hjx hjy]
  have hswap_mem : ∀ j : Fin n, (a, Equiv.swap x y j) ∈ E ↔ (a, j) ∈ E := by
    intro j
    by_cases hjx : j = x
    · subst hjx; simp [hxE, hyE]
    · by_cases hjy : j = y
      · subst hjy; simp [hxE, hyE]
      · simp [Equiv.swap_apply_of_ne_of_ne hjx hjy]
  constructor
  · intro i j₁ j₂ hgt
    by_cases hi : i = a
    · subst hi
      rw [swapProfileItems_symm_apply, swapProfileItems_symm_apply]
      exact hrc i _ _ (by rw [hswap_w, hswap_w]; exact hgt)
    · rw [swapProfileItems_apply_ne p' a x y hi]
      exact hrc i j₁ j₂ hgt
  · intro i j₁ j₂ heq h1in h2out
    by_cases hi : i = a
    · subst hi
      rw [swapProfileItems_symm_apply, swapProfileItems_symm_apply]
      exact hkbu i _ _ (by rw [hswap_w, hswap_w]; exact heq) ((hswap_mem j₁).mpr h1in)
        (fun h => h2out ((hswap_mem j₂).mp h))
    · rw [swapProfileItems_apply_ne p' a x y hi]
      exact hkbu i j₁ j₂ heq h1in h2out

/-! ### Maximum-weight matching restricted to `E*` -/

/-- A maximum-weight matching using only edges in `E` (when `HasPerfectMatchingIn E`). -/
noncomputable def maxMatchingIn {n : ℕ} (w' : Fin n → Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) : Equiv.Perm (Fin n) := by
  classical
  exact if h : HasPerfectMatchingIn E then
    let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun M => MatchingIn E M
    have hne : S.Nonempty := by
      obtain ⟨M, hM⟩ := h
      exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩⟩
    Classical.choose (Finset.exists_max_image S (matchingWeight w') hne)
  else
    Equiv.refl _

lemma maxMatchingIn_spec {n : ℕ} {w' : Fin n → Fin n → ℝ} {E : Finset (Fin n × Fin n)}
    (h : HasPerfectMatchingIn E) :
    IsMaxWeightMatchingIn w' E (maxMatchingIn w' E) := by
  classical
  simp only [maxMatchingIn, h, ↓reduceDIte]
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun M => MatchingIn E M
  have hne : S.Nonempty := by
    obtain ⟨M, hM⟩ := h
    exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩⟩
  have hspec := Classical.choose_spec (Finset.exists_max_image S (matchingWeight w') hne)
  refine ⟨(Finset.mem_filter.mp hspec.1).2, fun M' hM' => ?_⟩
  exact hspec.2 M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)

/-! ### Algorithm 1 state and phases -/

/-- The proxy graph `G'` and known edge set `E*` maintained by Algorithm 1. -/
@[ext]
structure ProxyState (n : ℕ) where
  /-- Current proxy edge weights `w'`. -/
  weight' : Fin n → Fin n → ℝ
  /-- Current proxy strict rankings `r'` (stored as `Profile n`). -/
  profile' : Profile n
  /-- Set `E*` of edges whose true weights have been learned. -/
  knownEdges : Finset (Fin n × Fin n)

/-- Full execution state of Algorithm 1, including oracle query logs and update counters. -/
@[ext]
structure AlgState (n : ℕ) where
  /-- Current proxy graph `G'` and known edge set `E*`. -/
  proxy : ProxyState n
  /-- Set of distinct queries `(i, S)` sent to the query oracle so far. -/
  queryLog : Finset (ActionQuery n)
  /-- Raw uncached oracle call count (1 pass of `n` queries per while-loop iteration). -/
  rawQueryCount : ℕ
  /-- Raw oracle call count if lines 399–402 are not merged with line 394. -/
  rawQueryCountTwoPass : ℕ
  /-- Number of times a new edge was inserted into `E*` (Corollary 4.9). -/
  edgeUpdates : ℕ
  /-- Number of times proxy weight `w'(i, j)` was set or decreased (Corollary 4.10). -/
  weightUpdates : Fin n → Fin n → ℕ
  /-- Number of Case (C4) rank-swap iterations executed. -/
  c4Steps : ℕ
  /-- Whether the termination condition (C1) has been met. -/
  done : Bool
  /-- Output action sequence `π` (valid when `done = true`). -/
  output : Equiv.Perm (Fin n)

/-- Increment a single matrix counter at `(a, x)`. -/
def incEdgeCounter {n : ℕ} (c : Fin n → Fin n → ℕ) (a x : Fin n) : Fin n → Fin n → ℕ :=
  fun i j => if i = a ∧ j = x then c i j + 1 else c i j

lemma incEdgeCounter_self {n : ℕ} (c : Fin n → Fin n → ℕ) (a x : Fin n) :
    incEdgeCounter c a x a x = c a x + 1 := by
  simp [incEdgeCounter]

lemma incEdgeCounter_of_ne {n : ℕ} (c : Fin n → Fin n → ℕ) (a x : Fin n) {i j : Fin n}
    (h : i ≠ a ∨ j ≠ x) : incEdgeCounter c a x i j = c i j := by
  unfold incEdgeCounter
  split_ifs with heq
  · rcases h with hi | hj
    · exact (hi heq.1).elim
    · exact (hj heq.2).elim
  · rfl

/-- Phase 1 of Algorithm 1 (`main.tex:371-376`): query `(i, ∅)` for each `i ∈ [n]`, initialize
`w'(i, j) ← v_i(∅)` for all `j`, add `(i, t_i)` to `E*`, and place `t_i` at rank `0`. -/
def phase1 {n : ℕ} (q : QueryOracle n) : AlgState n where
  proxy :=
    { weight' := fun i _ => (q (emptyQuery i)).1
      profile' := fun i => Equiv.swap ⟨0, Fin.pos i⟩ (q (emptyQuery i)).2
      knownEdges := Finset.univ.image fun i : Fin n => (i, (q (emptyQuery i)).2) }
  queryLog := Finset.univ.image emptyQuery
  rawQueryCount := n
  rawQueryCountTwoPass := n
  edgeUpdates := n
  weightUpdates := fun _ _ => 1
  c4Steps := 0
  done := false
  output := Equiv.refl _

lemma phase1_weight' {n : ℕ} (q : QueryOracle n) (i j : Fin n) :
    (phase1 q).proxy.weight' i j = (q (emptyQuery i)).1 := by rfl

lemma phase1_profile' {n : ℕ} (q : QueryOracle n) (i : Fin n) :
    (phase1 q).proxy.profile' i = Equiv.swap ⟨0, Fin.pos i⟩ (q (emptyQuery i)).2 := by rfl

lemma phase1_knownEdges {n : ℕ} (q : QueryOracle n) :
    (phase1 q).proxy.knownEdges = Finset.univ.image fun i : Fin n => (i, (q (emptyQuery i)).2) := by
  rfl

lemma phase1_queryLog {n : ℕ} (q : QueryOracle n) :
    (phase1 q).queryLog = Finset.univ.image emptyQuery := by rfl

lemma phase1_rawQueryCount {n : ℕ} (q : QueryOracle n) :
    (phase1 q).rawQueryCount = n := by rfl

lemma phase1_rawQueryCountTwoPass {n : ℕ} (q : QueryOracle n) :
    (phase1 q).rawQueryCountTwoPass = n := by rfl

lemma phase1_edgeUpdates {n : ℕ} (q : QueryOracle n) :
    (phase1 q).edgeUpdates = n := by rfl

lemma phase1_weightUpdates {n : ℕ} (q : QueryOracle n) (i j : Fin n) :
    (phase1 q).weightUpdates i j = 1 := by rfl

lemma phase1_c4Steps {n : ℕ} (q : QueryOracle n) : (phase1 q).c4Steps = 0 := by rfl

lemma phase1_done {n : ℕ} (q : QueryOracle n) : (phase1 q).done = false := by rfl

/-- One iteration (`i ≥ 1`) of Phase 2 (`main.tex:379-387`): query `(i, O_{i-1})`, update
`w'(i, t)` and `E*`, and restore rank consistency by reinserting `t` at the top of its bucket. -/
noncomputable def phase2Step {n : ℕ} (q : QueryOracle n) (st : AlgState n)
    (i : Fin n) : AlgState n := by
  classical
  let qry := orderedQuery i
  let ans := q qry
  let v := ans.1
  let t := ans.2
  let log' := insert qry st.queryLog
  let rc' := st.rawQueryCount + 1
  let rc2' := st.rawQueryCountTwoPass + 1
  exact if (i, t) ∈ st.proxy.knownEdges then
    { st with queryLog := log', rawQueryCount := rc', rawQueryCountTwoPass := rc2' }
  else
    let w'' := updateEdgeWeight st.proxy.weight' i t v
    let p'' := reinsertProfileTop st.proxy.profile' st.proxy.weight' i t v
    let wu' := if v < st.proxy.weight' i t then incEdgeCounter st.weightUpdates i t
      else st.weightUpdates
    { st with
      proxy := { weight' := w'', profile' := p'', knownEdges := insert (i, t) st.proxy.knownEdges }
      queryLog := log'
      rawQueryCount := rc'
      rawQueryCountTwoPass := rc2'
      edgeUpdates := st.edgeUpdates + 1
      weightUpdates := wu' }

lemma phase2Step_of_mem {n : ℕ} (q : QueryOracle n) (st : AlgState n) (i : Fin n)
    (hmem : (i, (q (orderedQuery i)).2) ∈ st.proxy.knownEdges) :
    phase2Step q st i =
      { st with
        queryLog := insert (orderedQuery i) st.queryLog
        rawQueryCount := st.rawQueryCount + 1
        rawQueryCountTwoPass := st.rawQueryCountTwoPass + 1 } := by
  simp [phase2Step, hmem]

lemma phase2Step_of_not_mem {n : ℕ} (q : QueryOracle n) (st : AlgState n) (i : Fin n)
    (hnot : (i, (q (orderedQuery i)).2) ∉ st.proxy.knownEdges) :
    let v := (q (orderedQuery i)).1
    let t := (q (orderedQuery i)).2
    phase2Step q st i =
      { st with
        proxy :=
          { weight' := updateEdgeWeight st.proxy.weight' i t v
            profile' := reinsertProfileTop st.proxy.profile' st.proxy.weight' i t v
            knownEdges := insert (i, t) st.proxy.knownEdges }
        queryLog := insert (orderedQuery i) st.queryLog
        rawQueryCount := st.rawQueryCount + 1
        rawQueryCountTwoPass := st.rawQueryCountTwoPass + 1
        edgeUpdates := st.edgeUpdates + 1
        weightUpdates := if v < st.proxy.weight' i t then incEdgeCounter st.weightUpdates i t
          else st.weightUpdates } := by
  simp [phase2Step, hnot]

/-- Phase 2 of Algorithm 1 (`main.tex:377-387`): run `phase2Step` for `i = 1, …, n - 1`
(1-indexed: `i = 2, …, n`) so `E*` contains the perfect matching induced by `(0, …, n - 1)`. -/
noncomputable def phase2 {n : ℕ} (q : QueryOracle n) : AlgState n :=
  ((List.finRange n).tail).foldl (phase2Step q) (phase1 q)

lemma phase2_eq_foldl {n : ℕ} (q : QueryOracle n) :
    phase2 q = ((List.finRange n).tail).foldl (phase2Step q) (phase1 q) := by rfl

/-- The first turn `k : Fin n` along `π` where the oracle returns an edge `(π k, t) ∉ E* ∩ M'`. -/
noncomputable def firstDeviatingIndex {n : ℕ} (q : QueryOracle n) (E : Finset (Fin n × Fin n))
    (M' π : Equiv.Perm (Fin n)) : Option (Fin n) := by
  classical
  let bad : Finset (Fin n) :=
    Finset.univ.filter fun k : Fin n =>
      let t := (q (prefixQuery π k)).2
      (π k, t) ∉ E ∨ t ≠ M' (π k)
  exact if h : bad.Nonempty then some (bad.min' h) else none

lemma firstDeviatingIndex_eq_none_iff {n : ℕ} (q : QueryOracle n) (E : Finset (Fin n × Fin n))
    (M' π : Equiv.Perm (Fin n)) :
    firstDeviatingIndex q E M' π = none ↔
      ∀ k : Fin n, (π k, (q (prefixQuery π k)).2) ∈ E ∧ (q (prefixQuery π k)).2 = M' (π k) := by
  classical
  simp only [firstDeviatingIndex]
  split_ifs with h
  · simp only [false_iff, not_forall, not_and]
    obtain ⟨k, hk⟩ := h
    rw [Finset.mem_filter] at hk
    refine ⟨k, fun hmem => ?_⟩
    rcases hk.2 with hnot | hne
    · exact (hnot hmem).elim
    · exact hne
  · simp only [true_iff]
    intro k
    by_contra hbad
    apply h
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    tauto

lemma firstDeviatingIndex_eq_some_spec {n : ℕ} {q : QueryOracle n} {E : Finset (Fin n × Fin n)}
    {M' π : Equiv.Perm (Fin n)} {k : Fin n} (hk : firstDeviatingIndex q E M' π = some k) :
    ((π k, (q (prefixQuery π k)).2) ∉ E ∨ (q (prefixQuery π k)).2 ≠ M' (π k)) ∧
    ∀ s : Fin n, s < k →
      (π s, (q (prefixQuery π s)).2) ∈ E ∧ (q (prefixQuery π s)).2 = M' (π s) := by
  classical
  simp only [firstDeviatingIndex] at hk
  split_ifs at hk with h
  have hkeq : _ = k := Option.some.inj hk
  subst hkeq
  constructor
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · intro s hs
    by_contra hbad
    have hsmem : s ∈ Finset.univ.filter (fun k : Fin n =>
        (π k, (q (prefixQuery π k)).2) ∉ E ∨ (q (prefixQuery π k)).2 ≠ M' (π k)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩
    exact (Finset.min'_le _ s hsmem).not_gt hs

/-- One iteration of the while-loop of Algorithm 1 (`main.tex:393-413`). Once `st.done = true`,
further calls leave `st` unchanged. -/
noncomputable def whileStep {n : ℕ} (q : QueryOracle n) (st : AlgState n) : AlgState n := by
  classical
  exact if st.done then st else
    let Mstar := maxMatchingIn st.proxy.weight' st.proxy.knownEdges
    let pair := mwpo st.proxy.weight' st.proxy.profile'
    let M' := pair.1
    let π := pair.2
    let sw := ∑ k : Fin n, (q (prefixQuery π k)).1
    let log' := st.queryLog ∪ Finset.univ.image (prefixQuery π)
    let rc' := st.rawQueryCount + n
    if sw = matchingWeight st.proxy.weight' M' ∧
        matchingWeight st.proxy.weight' M' = matchingWeight st.proxy.weight' Mstar then
      { st with
        queryLog := log'
        rawQueryCount := rc'
        rawQueryCountTwoPass := st.rawQueryCountTwoPass + n
        done := true
        output := π }
    else
      match firstDeviatingIndex q st.proxy.knownEdges M' π with
      | none =>
        { st with
          queryLog := log'
          rawQueryCount := rc'
          rawQueryCountTwoPass := st.rawQueryCountTwoPass + 2 * n
          output := π }
      | some k =>
        let a := π k
        let ans := q (prefixQuery π k)
        let v := ans.1
        let t := ans.2
        let rc2' := st.rawQueryCountTwoPass + n + (k.val + 1)
        if (a, t) ∉ st.proxy.knownEdges then
          let w'' := updateEdgeWeight st.proxy.weight' a t v
          let p'' := reinsertProfileTop st.proxy.profile' st.proxy.weight' a t v
          let wu' := if v < st.proxy.weight' a t then incEdgeCounter st.weightUpdates a t
            else st.weightUpdates
          { st with
            proxy :=
              { weight' := w''
                profile' := p''
                knownEdges := insert (a, t) st.proxy.knownEdges }
            queryLog := log'
            rawQueryCount := rc'
            rawQueryCountTwoPass := rc2'
            edgeUpdates := st.edgeUpdates + 1
            weightUpdates := wu'
            output := π }
        else if v < st.proxy.weight' a (M' a) then
          let m := M' a
          let w'' := updateEdgeWeight st.proxy.weight' a m v
          let p'' := reinsertProfileBottom st.proxy.profile' st.proxy.weight' a m v
          { st with
            proxy := { st.proxy with weight' := w'', profile' := p'' }
            queryLog := log'
            rawQueryCount := rc'
            rawQueryCountTwoPass := rc2'
            weightUpdates := incEdgeCounter st.weightUpdates a m
            output := π }
        else if v = st.proxy.weight' a (M' a) then
          let m := M' a
          let p'' := swapProfileItems st.proxy.profile' a t m
          { st with
            proxy := { st.proxy with profile' := p'' }
            queryLog := log'
            rawQueryCount := rc'
            rawQueryCountTwoPass := rc2'
            c4Steps := st.c4Steps + 1
            output := π }
        else
          { st with
            queryLog := log'
            rawQueryCount := rc'
            rawQueryCountTwoPass := rc2'
            output := π }

/-- State of Algorithm 1 after `t` iterations of the while-loop starting from `phase2 q`. -/
noncomputable def iterState {n : ℕ} (q : QueryOracle n) (t : ℕ) : AlgState n :=
  (whileStep q)^[t] (phase2 q)

lemma iterState_zero {n : ℕ} (q : QueryOracle n) : iterState q 0 = phase2 q := by rfl

lemma iterState_succ {n : ℕ} (q : QueryOracle n) (t : ℕ) :
    iterState q (t + 1) = whileStep q (iterState q t) :=
  Function.iterate_succ_apply' (whileStep q) t (phase2 q)

lemma whileStep_of_done {n : ℕ} (q : QueryOracle n) {st : AlgState n} (hd : st.done = true) :
    whileStep q st = st := by
  simp [whileStep, hd]

lemma whileStep_of_c1 {n : ℕ} (q : QueryOracle n) {st : AlgState n} (hd : st.done = false)
    (h1 : (∑ k : Fin n, (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).1) =
      matchingWeight st.proxy.weight' (mwpo st.proxy.weight' st.proxy.profile').1)
    (h2 : matchingWeight st.proxy.weight' (mwpo st.proxy.weight' st.proxy.profile').1 =
      matchingWeight st.proxy.weight' (maxMatchingIn st.proxy.weight' st.proxy.knownEdges)) :
    whileStep q st =
      { st with
        queryLog := st.queryLog ∪
          Finset.univ.image (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2)
        rawQueryCount := st.rawQueryCount + n
        rawQueryCountTwoPass := st.rawQueryCountTwoPass + n
        done := true
        output := (mwpo st.proxy.weight' st.proxy.profile').2 } := by
  simp [whileStep, hd, h1, h2]

lemma whileStep_of_c2 {n : ℕ} (q : QueryOracle n) {st : AlgState n} (hd : st.done = false)
    (hnot : ¬ ((∑ k : Fin n,
        (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).1) =
        matchingWeight st.proxy.weight' (mwpo st.proxy.weight' st.proxy.profile').1 ∧
      matchingWeight st.proxy.weight' (mwpo st.proxy.weight' st.proxy.profile').1 =
        matchingWeight st.proxy.weight' (maxMatchingIn st.proxy.weight' st.proxy.knownEdges)))
    {k : Fin n}
    (hk : firstDeviatingIndex q st.proxy.knownEdges
      (mwpo st.proxy.weight' st.proxy.profile').1
      (mwpo st.proxy.weight' st.proxy.profile').2 = some k)
    (hnotE : ((mwpo st.proxy.weight' st.proxy.profile').2 k,
      (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).2) ∉
      st.proxy.knownEdges) :
    whileStep q st =
      { st with
        proxy :=
          { weight' := updateEdgeWeight st.proxy.weight'
              ((mwpo st.proxy.weight' st.proxy.profile').2 k)
              (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).2
              (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).1
            profile' := reinsertProfileTop st.proxy.profile' st.proxy.weight'
              ((mwpo st.proxy.weight' st.proxy.profile').2 k)
              (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).2
              (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).1
            knownEdges := insert
              ((mwpo st.proxy.weight' st.proxy.profile').2 k,
                (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).2)
              st.proxy.knownEdges }
        queryLog := st.queryLog ∪
          Finset.univ.image (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2)
        rawQueryCount := st.rawQueryCount + n
        rawQueryCountTwoPass := st.rawQueryCountTwoPass + n + (k.val + 1)
        edgeUpdates := st.edgeUpdates + 1
        weightUpdates :=
          if (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).1 <
              st.proxy.weight' ((mwpo st.proxy.weight' st.proxy.profile').2 k)
                (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).2
          then incEdgeCounter st.weightUpdates
              ((mwpo st.proxy.weight' st.proxy.profile').2 k)
              (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).2
          else st.weightUpdates
        output := (mwpo st.proxy.weight' st.proxy.profile').2 } := by
  simp [whileStep, hd, hnot, hk, hnotE]

lemma whileStep_of_c3 {n : ℕ} (q : QueryOracle n) {st : AlgState n} (hd : st.done = false)
    (hnot : ¬ ((∑ k : Fin n,
        (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).1) =
        matchingWeight st.proxy.weight' (mwpo st.proxy.weight' st.proxy.profile').1 ∧
      matchingWeight st.proxy.weight' (mwpo st.proxy.weight' st.proxy.profile').1 =
        matchingWeight st.proxy.weight' (maxMatchingIn st.proxy.weight' st.proxy.knownEdges)))
    {k : Fin n}
    (hk : firstDeviatingIndex q st.proxy.knownEdges
      (mwpo st.proxy.weight' st.proxy.profile').1
      (mwpo st.proxy.weight' st.proxy.profile').2 = some k)
    (hE : ((mwpo st.proxy.weight' st.proxy.profile').2 k,
      (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).2) ∈
      st.proxy.knownEdges)
    (hlt : (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).1 <
      st.proxy.weight' ((mwpo st.proxy.weight' st.proxy.profile').2 k)
        ((mwpo st.proxy.weight' st.proxy.profile').1
          ((mwpo st.proxy.weight' st.proxy.profile').2 k))) :
    whileStep q st =
      { st with
        proxy :=
          { st.proxy with
            weight' := updateEdgeWeight st.proxy.weight'
              ((mwpo st.proxy.weight' st.proxy.profile').2 k)
              ((mwpo st.proxy.weight' st.proxy.profile').1
                ((mwpo st.proxy.weight' st.proxy.profile').2 k))
              (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).1
            profile' := reinsertProfileBottom st.proxy.profile' st.proxy.weight'
              ((mwpo st.proxy.weight' st.proxy.profile').2 k)
              ((mwpo st.proxy.weight' st.proxy.profile').1
                ((mwpo st.proxy.weight' st.proxy.profile').2 k))
              (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).1 }
        queryLog := st.queryLog ∪
          Finset.univ.image (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2)
        rawQueryCount := st.rawQueryCount + n
        rawQueryCountTwoPass := st.rawQueryCountTwoPass + n + (k.val + 1)
        weightUpdates := incEdgeCounter st.weightUpdates
          ((mwpo st.proxy.weight' st.proxy.profile').2 k)
          ((mwpo st.proxy.weight' st.proxy.profile').1
            ((mwpo st.proxy.weight' st.proxy.profile').2 k))
        output := (mwpo st.proxy.weight' st.proxy.profile').2 } := by
  simp [whileStep, hd, hnot, hk, hE, hlt]

lemma whileStep_of_c4 {n : ℕ} (q : QueryOracle n) {st : AlgState n} (hd : st.done = false)
    (hnot : ¬ ((∑ k : Fin n,
        (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).1) =
        matchingWeight st.proxy.weight' (mwpo st.proxy.weight' st.proxy.profile').1 ∧
      matchingWeight st.proxy.weight' (mwpo st.proxy.weight' st.proxy.profile').1 =
        matchingWeight st.proxy.weight' (maxMatchingIn st.proxy.weight' st.proxy.knownEdges)))
    {k : Fin n}
    (hk : firstDeviatingIndex q st.proxy.knownEdges
      (mwpo st.proxy.weight' st.proxy.profile').1
      (mwpo st.proxy.weight' st.proxy.profile').2 = some k)
    (hE : ((mwpo st.proxy.weight' st.proxy.profile').2 k,
      (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).2) ∈
      st.proxy.knownEdges)
    (heq : (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).1 =
      st.proxy.weight' ((mwpo st.proxy.weight' st.proxy.profile').2 k)
        ((mwpo st.proxy.weight' st.proxy.profile').1
          ((mwpo st.proxy.weight' st.proxy.profile').2 k))) :
    whileStep q st =
      { st with
        proxy :=
          { st.proxy with
            profile' := swapProfileItems st.proxy.profile'
              ((mwpo st.proxy.weight' st.proxy.profile').2 k)
              (q (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2 k)).2
              ((mwpo st.proxy.weight' st.proxy.profile').1
                ((mwpo st.proxy.weight' st.proxy.profile').2 k)) }
        queryLog := st.queryLog ∪
          Finset.univ.image (prefixQuery (mwpo st.proxy.weight' st.proxy.profile').2)
        rawQueryCount := st.rawQueryCount + n
        rawQueryCountTwoPass := st.rawQueryCountTwoPass + n + (k.val + 1)
        c4Steps := st.c4Steps + 1
        output := (mwpo st.proxy.weight' st.proxy.profile').2 } := by
  simp [whileStep, hd, hnot, hk, hE, heq]

/-- Full execution of Algorithm 1 (`alg:matching-poly`, `main.tex:359-415`) on query oracle `q`.
We prove in `Complexity.lean` that `n ^ 2 * (n - 1) + 1` iterations always suffice for `done = true`
on every `n`-agent OSM instance `G.queryOracle`. -/
noncomputable def algMatchingPoly {n : ℕ} (q : QueryOracle n) : AlgState n :=
  iterState q (n ^ 2 * (n - 1) + 1)

lemma algMatchingPoly_eq_iterState {n : ℕ} (q : QueryOracle n) :
    algMatchingPoly q = iterState q (n ^ 2 * (n - 1) + 1) := by rfl

end Papers.arxiv_2407_04474
