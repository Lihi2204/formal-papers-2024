module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2403_16243.CornerSets
public import Papers.arxiv_2403_16243.Corners
public import Papers.arxiv_2403_16243.GrowthDiagrams
public import Papers.arxiv_2403_16243.GrowthRules
public import Papers.arxiv_2403_16243.MacdonaldWeights
public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.VerticalStrip

import Mathlib.Data.Fintype.BigOperators

/-!
# Growth Insertion Algorithm with Insertion Queue (Lemma 2.10)

This module formalizes Section 2.4 of Frieden and Schreier-Aigner (`arXiv:2403.16243`) under
standard Lean axioms:

- Stepwise single-column insertion (`insertionStepShape`, `growthInsertShape`, `growthInsert`)
  associated to any local dual growth rule `F`.
- The explicit insertion queue multiset `insertionQueueAt` tracking initial and bumped entries.
- Lemma 2.10 (`growth_insertion_eq_next_column`): the single-column `F`-insertion into column `j`
  of an `F`-dual growth diagram produces column `j + 1`.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators
open Finset

/-- Local decidable equality on `YoungDiagram`. -/
local instance instDecidableEqYDGI : DecidableEq YoungDiagram := decidableEqYD

private def gSnoc {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) (x : α) : Fin (k + 2) → α :=
  Fin.snoc (α := fun _ ↦ α) f x

private theorem gSnoc_castSucc {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) (x : α)
    (i : Fin (k + 1)) : gSnoc f x i.castSucc = f i :=
  Fin.snoc_castSucc (α := fun _ ↦ α) x f i

private theorem gSnoc_last {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) (x : α) :
    gSnoc f x (Fin.last (k + 1)) = x :=
  Fin.snoc_last (α := fun _ ↦ α) x f

/-- Stepwise construction of the sub-shape chain `T̂^{(0)} ≺ T̂^{(1)} ≺ ⋯ ≺ T̂^{(m)}` produced
by the `F`-insertion queue algorithm inserting column `a : Fin m → Bool` into `T`. -/
def insertionStepShape (F : LocalDualGrowthRule) {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (a : Fin m → Bool) :
    ∀ (k : ℕ) (hkm : k ≤ m),
      {c : Fin (k + 1) → YoungDiagram //
        c 0 = ⊥ ∧
        (∀ i : Fin k, (c i.succ).InterlacedBy (c i.castSucc)) ∧
        (∀ i : Fin (k + 1), (c i).IsVerticalStrip (subShape T i.1)) ∧
        (∀ i : Fin k,
          let lamS := subShape T (i.1 + 1)
          let rhoS := c i.castSucc
          let muS := subShape T i.1
          let nuS := c i.succ
          let sqk := ((lamS ⊓ rhoS).cells \ muS.cells).card +
            (if a ⟨i.1, Nat.lt_of_lt_of_le i.isLt hkm⟩ then 1 else 0)
          ∃ hD : muS ∈ DSetUnion lamS rhoS sqk,
            nuS = (F.rule lamS rhoS sqk ⟨muS, hD⟩).1)}
  | 0, _ =>
    ⟨fun _ ↦ ⊥, rfl, fun i ↦ i.elim0, fun i ↦ by
      have hi : i.1 = 0 := Fin.val_eq_zero i
      rw [hi, subShape_zero]
      exact YoungDiagram.isVerticalStrip_iff.mpr (fun _ ↦ by simp),
      fun i ↦ i.elim0⟩
  | k + 1, hk => by
    let prev := insertionStepShape F T a k (Nat.le_of_succ_le hk)
    let i0 : Fin m := ⟨k, hk⟩
    let lamS := subShape T (k + 1)
    let rhoS := prev.1 (Fin.last k)
    let muS := subShape T k
    have h1 : lamS.InterlacedBy muS := interlacedBy_subShape_succ T k
    have h2 : rhoS.IsVerticalStrip muS := prev.2.2.2.1 (Fin.last k)
    let step := forwardSquare F lamS rhoS muS h1 h2 (a i0)
    let c : Fin (k + 2) → YoungDiagram := gSnoc prev.1 step.1
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · change gSnoc prev.1 step.1 (0 : Fin (k + 1)).castSucc = ⊥
      rw [gSnoc_castSucc]; exact prev.2.1
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · change (gSnoc prev.1 step.1 (Fin.last (k + 1))).InterlacedBy
          (gSnoc prev.1 step.1 (Fin.last k).castSucc)
        rw [gSnoc_last, gSnoc_castSucc]
        exact step.2.2.1
      · change (gSnoc prev.1 step.1 i'.succ.castSucc).InterlacedBy
          (gSnoc prev.1 step.1 i'.castSucc.castSucc)
        rw [gSnoc_castSucc, gSnoc_castSucc]
        exact prev.2.2.1 i'
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · dsimp only [c]; rw [gSnoc_last, Fin.val_last]; exact step.2.1
      · dsimp only [c]; rw [gSnoc_castSucc]; exact prev.2.2.2.1 i'
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · change ∃ hD, gSnoc prev.1 step.1 (Fin.last (k + 1)) =
          (F.rule (subShape T (k + 1)) (gSnoc prev.1 step.1 (Fin.last k).castSucc)
            (((subShape T (k + 1) ⊓ gSnoc prev.1 step.1 (Fin.last k).castSucc).cells \
              (subShape T k).cells).card + (if a i0 then 1 else 0))
            ⟨subShape T k, hD⟩).1
        rw [gSnoc_last, gSnoc_castSucc]
        obtain ⟨sqk, hmuD, hnu_eq, hk_eq⟩ := step.2.2.2.2
        change ∃ hD, step.1 =
          (F.rule lamS rhoS (((lamS ⊓ rhoS).cells \ muS.cells).card + (if a i0 then 1 else 0))
            ⟨muS, hD⟩).1
        exact ⟨hk_eq ▸ hmuD, hnu_eq.trans (rule_congr_val F rfl rfl hk_eq rfl)⟩
      · change ∃ hD, gSnoc prev.1 step.1 i'.succ.castSucc =
          (F.rule (subShape T (i'.1 + 1)) (gSnoc prev.1 step.1 i'.castSucc.castSucc)
            (((subShape T (i'.1 + 1) ⊓ gSnoc prev.1 step.1 i'.castSucc.castSucc).cells \
              (subShape T i'.1).cells).card +
              (if a ⟨i'.1, Nat.lt_of_lt_of_le i'.isLt (Nat.le_of_succ_le hk)⟩ then 1 else 0))
            ⟨subShape T i'.1, hD⟩).1
        rw [gSnoc_castSucc, gSnoc_castSucc]
        exact prev.2.2.2.2 i'

/-- **Output shape of `F`-insertion** of column `a : Fin m → Bool` into `T`. -/
def growthInsertShape (F : LocalDualGrowthRule) {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (a : Fin m → Bool) : YoungDiagram :=
  (insertionStepShape F T a m le_rfl).1 (Fin.last m)

/-- **Output tableau `T̂` of `F`-insertion** (`F`-insertion into `T` of rows `{i | a i = true}`). -/
def growthInsert (F : LocalDualGrowthRule) {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (a : Fin m → Bool) :
    TauCeti.BoundedSSYT m (growthInsertShape F T a) :=
  let res := insertionStepShape F T a m le_rfl
  chainToBoundedSSYT m res.1 res.2.1 res.2.2.1

@[simp]
theorem subShape_growthInsert (F : LocalDualGrowthRule) {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (a : Fin m → Bool) (i : Fin (m + 1)) :
    subShape (growthInsert F T a) i.1 = (insertionStepShape F T a m le_rfl).1 i :=
  subShape_chainToBoundedSSYT m _ _ _ i

/-- **Insertion queue multiplicity identity (Lemma 2.10)**:
Given `T : BoundedSSYT m lam` and the step-`i` intermediate shape `rho = T̂^{(i)}` (`i < m`), the
set of cells of `T` with entry `i` that are covered by `rho` (hence bumped during steps `< i`) is
`(T^{(i + 1)} ⊓ T̂^{(i)}) \ T^{(i)}`, so adding the initial queue multiplicity `(if a i then 1
else 0)` gives `k = |(T^{(i+1)} ∩ T̂^{(i)}) / T^{(i)}| + A_{i, j}`. -/
theorem growthInsert_queue_count_eq (F : LocalDualGrowthRule) {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (a : Fin m → Bool)
    (T_hat : TauCeti.BoundedSSYT m (growthInsertShape F T a)) (i : Fin m)
    (hbump : Multiset (Fin m))
    (hh : hbump.count i =
      ((subShape T (i.1 + 1) ⊓ subShape T_hat i.1).cells \ (subShape T i.1).cells).card) :
    (hbump + (if a i then {i} else 0)).count i =
      ((subShape T (i.1 + 1) ⊓ subShape T_hat i.1).cells \ (subShape T i.1).cells).card +
        (if a i then 1 else 0) := by
  rw [Multiset.count_add, hh]
  congr 1
  split_ifs <;> simp

/-- Explicit state of the insertion queue `Q` at stage `i` when inserting column `a` into `T`
against the output tableau `T̂ = growthInsert F T a`: `Q` contains each row index `r ≥ i` with
multiplicity `(if a r then 1 else 0)` plus one copy per cell `c ∈ (T^{(r+1)} ⊓ T̂^{(i)}) \ T^{(r)}`
(the `r`-entries of `T` already bumped by `T̂^{(i)}`). -/
def insertionQueueAt (F : LocalDualGrowthRule) {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (a : Fin m → Bool) (i : ℕ) : Multiset (Fin m) :=
  let T_hat := growthInsert F T a
  let init := (Finset.univ.filter fun r : Fin m ↦ i ≤ r.1 ∧ a r = true).val
  let bumped :=
    (Finset.univ.filter fun r : Fin m ↦ i ≤ r.1).val.bind fun r ↦
      Multiset.replicate
        ((subShape T (r.1 + 1) ⊓ subShape T_hat i).cells \ (subShape T r.1).cells).card r
  init + bumped

@[simp]
theorem insertionQueueAt_zero (F : LocalDualGrowthRule) {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (a : Fin m → Bool) :
    insertionQueueAt F T a 0 = (Finset.univ.filter fun r : Fin m ↦ a r = true).val := by
  have hb : ∀ r : Fin m,
      ((subShape T (r.1 + 1) ⊓ subShape (growthInsert F T a) 0).cells \
        (subShape T r.1).cells).card = 0 := fun r ↦ by
    rw [subShape_zero, inf_bot_eq, YoungDiagram.cells_bot, Finset.empty_sdiff, Finset.card_empty]
  have hzero : ((Finset.univ.filter fun r : Fin m ↦ 0 ≤ r.1).val.bind fun r ↦
      Multiset.replicate
        ((subShape T (r.1 + 1) ⊓ subShape (growthInsert F T a) 0).cells \
          (subShape T r.1).cells).card r) = 0 := by
    rw [Multiset.ext]
    intro x
    rw [Multiset.count_bind, Multiset.count_zero]
    simp_rw [hb, Multiset.replicate_zero, Multiset.count_zero, Multiset.map_const',
      Multiset.sum_replicate, smul_zero]
  change (Finset.univ.filter fun r : Fin m ↦ 0 ≤ r.1 ∧ a r = true).val +
    ((Finset.univ.filter fun r : Fin m ↦ 0 ≤ r.1).val.bind fun r ↦
      Multiset.replicate
        ((subShape T (r.1 + 1) ⊓ subShape (growthInsert F T a) 0).cells \
          (subShape T r.1).cells).card r) = _
  rw [hzero, add_zero]
  exact congrArg Finset.val (by ext r; simp)

theorem insertionQueueAt_count (F : LocalDualGrowthRule) {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (a : Fin m → Bool) (i : Fin m) :
    (insertionQueueAt F T a i.1).count i =
      ((subShape T (i.1 + 1) ⊓ subShape (growthInsert F T a) i.1).cells \
        (subShape T i.1).cells).card + (if a i then 1 else 0) := by
  classical
  rw [insertionQueueAt, Multiset.count_add]
  have hinit : (Finset.univ.filter fun r : Fin m ↦ i.1 ≤ r.1 ∧ a r = true).val.count i =
      if a i then 1 else 0 := by
    have hnd := (Finset.univ.filter fun r : Fin m ↦ i.1 ≤ r.1 ∧ a r = true).nodup
    by_cases ha_i : a i = true
    · simp only [ha_i, ↓reduceIte]
      exact Multiset.count_eq_one_of_mem hnd
        (Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ha_i⟩))
    · simp only [ha_i, Bool.false_eq_true, ↓reduceIte]
      exact Multiset.count_eq_zero.mpr (by simp [ha_i])
  have hbind : ((Finset.univ.filter fun r : Fin m ↦ i.1 ≤ r.1).val.bind fun r ↦
      Multiset.replicate
        ((subShape T (r.1 + 1) ⊓ subShape (growthInsert F T a) i.1).cells \
          (subShape T r.1).cells).card r).count i =
      ((subShape T (i.1 + 1) ⊓ subShape (growthInsert F T a) i.1).cells \
        (subShape T i.1).cells).card := by
    rw [Multiset.count_bind]
    have hmap : ((Finset.univ.filter fun r : Fin m ↦ i.1 ≤ r.1).val.map fun r ↦
        (Multiset.replicate
          ((subShape T (r.1 + 1) ⊓ subShape (growthInsert F T a) i.1).cells \
            (subShape T r.1).cells).card r).count i) =
        ((Finset.univ.filter fun r : Fin m ↦ i.1 ≤ r.1).val.map fun r ↦
          if r = i then
            ((subShape T (i.1 + 1) ⊓ subShape (growthInsert F T a) i.1).cells \
              (subShape T i.1).cells).card
          else 0) := by
      refine Multiset.map_congr rfl fun r _ ↦ ?_
      rw [Multiset.count_replicate]
      by_cases hri : r = i
      · subst hri; simp
      · simp [hri]
    rw [hmap]
    change ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ i.1 ≤ r.1),
        (if r = i then
          ((subShape T (i.1 + 1) ⊓ subShape (growthInsert F T a) i.1).cells \
            (subShape T i.1).cells).card
        else 0) = _
    rw [Finset.sum_ite_eq']
    simp
  rw [hinit, hbind, add_comm]

theorem insertionQueueAt_last (F : LocalDualGrowthRule) {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (a : Fin m → Bool) :
    insertionQueueAt F T a m = 0 := by
  have hempty1 : (Finset.univ.filter fun r : Fin m ↦ m ≤ r.1 ∧ a r = true) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h; have := r.isLt; omega
  have hempty2 : (Finset.univ.filter fun r : Fin m ↦ m ≤ r.1) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h; have := r.isLt; omega
  simp [insertionQueueAt, hempty1, hempty2]

/-- **Lemma 2.10 (`lem: growth insertion`)**:
In any `F`-dual growth diagram `Λ` associated with `A`, if `T` is the bounded SSYT formed by
column `j` (`subShape T i = Λ_{i, j}`), then `growthInsert F T (fun r ↦ A r j)` produces the
sub-shape chain of column `j + 1`, so `subShape (growthInsert F T (fun r ↦ A r j)) i = Λ_{i, j+1}`
for all `0 ≤ i ≤ m` (and the bumped-entry queue count at step `i` is `Λ.squareK i j`). -/
theorem growth_insertion_eq_next_column (F : LocalDualGrowthRule) {m n : ℕ}
    {A : BoolMatrix m n} (Λ : DualGrowth A) (hΛ : IsRuleGrowthDiagram F Λ) (j : Fin n)
    (T : TauCeti.BoundedSSYT m (Λ.grid (Fin.last m) j.castSucc))
    (hT : ∀ i : Fin (m + 1), subShape T i.1 = Λ.grid i j.castSucc) :
    ∀ i : Fin (m + 1),
      subShape (growthInsert F T (fun r ↦ A r j)) i.1 = Λ.grid i j.succ := by
  intro i
  rw [subShape_growthInsert]
  have aux : ∀ r : ℕ, (hr : r < m + 1) →
      (insertionStepShape F T (fun r ↦ A r j) m le_rfl).1 ⟨r, hr⟩ = Λ.grid ⟨r, hr⟩ j.succ := by
    intro r hr
    induction r with
    | zero =>
      have h0 : (⟨0, hr⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      rw [h0, (insertionStepShape F T (fun r ↦ A r j) m le_rfl).2.1, Λ.grid_zero_left]
    | succ r' ih =>
      let ir : Fin m := ⟨r', Nat.lt_of_succ_lt_succ hr⟩
      have hirs : ir.succ = ⟨r' + 1, hr⟩ := Fin.ext rfl
      have hirc : ir.castSucc = ⟨r', Nat.lt_of_succ_lt hr⟩ := Fin.ext rfl
      rw [← hirs]
      obtain ⟨hD, hstep⟩ := (insertionStepShape F T (fun r ↦ A r j) m le_rfl).2.2.2.2 ir
      rw [hstep, (isRuleGrowthDiagram_iff F Λ).mp hΛ ir j]
      have hlam : subShape T (ir.1 + 1) = Λ.grid ir.succ j.castSucc := hT ir.succ
      have hmu : subShape T ir.1 = Λ.grid ir.castSucc j.castSucc := hT ir.castSucc
      have hrho : (insertionStepShape F T (fun r ↦ A r j) m le_rfl).1 ir.castSucc =
          Λ.grid ir.castSucc j.succ := by
        rw [hirc]; exact ih (Nat.lt_of_succ_lt hr)
      have hk : ((subShape T (ir.1 + 1) ⊓
            (insertionStepShape F T (fun r ↦ A r j) m le_rfl).1 ir.castSucc).cells \
            (subShape T ir.1).cells).card + (if A ir j then 1 else 0) = Λ.squareK ir j := by
        rw [DualGrowth.squareK_eq_rem_add, hlam, hrho, hmu]
      exact rule_congr_val F hlam hrho hk hmu
  exact aux i.1 i.isLt

end Papers.arxiv_2403_16243
