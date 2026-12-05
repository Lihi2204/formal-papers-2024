module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Potechin and Aaron Zhang, "Bounds on
   the Total Coefficient Size of Nullstellensatz Proofs of the Pigeonhole Principle",
   lipics-icalp-2024-117, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2024.117. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2024_117.OrderingPrinciple

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Tauto

/-!
# Explicit Nullstellensatz Upper Bound for `ORD_n` (Theorem 32)

This module formalizes **Theorem 32** (Appendix C) of *Bounds on the Total Coefficient Size of
Nullstellensatz Proofs of the Pigeonhole Principle* (`lipics-icalp-2024-117`,
`doi:10.4230/LIPIcs.ICALP.2024.117`):

For every `n ≥ 3`, we construct inductively the family `S_n` of `2^n - 2n` nice transitivity
weakenings and combine it with the `n` non-minimality axioms to obtain an explicit
`{0, 1}`-coefficient unary Nullstellensatz proof of `ORD_n` of size and total coefficient size
`2^n - n`.
-/

public section

namespace Papers.lipics_icalp_2024_117

open MvPolynomial Cslib.Logic.PL

private theorem disjoint_image_of_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {A B : Finset α} (h : Disjoint A B) :
    Disjoint (A.image f) (B.image f) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rcases Finset.mem_image.1 hy1 with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.1 hy2 with ⟨b, hb, hab⟩
  exact Finset.disjoint_left.1 h ha (hf hab ▸ hb)

/-- A single transitivity weakening entry `(t, r)` in the inductive family `S_n`. -/
private structure OrdTransEntry (n : ℕ) where
  t : OrdTransIndex n
  r : BoolMonomial (OrdVar n)
  disjPosNeg : Disjoint r.pos (ordTransMonomial n t).neg
  disjNegPos : Disjoint (ordTransMonomial n t).pos r.neg
  disjPosPos : Disjoint r.pos (ordTransMonomial n t).pos
  disjNegNeg : Disjoint r.neg (ordTransMonomial n t).neg

private def OrdTransEntry.monomial {n : ℕ} (w : OrdTransEntry n) : BoolMonomial (OrdVar n) :=
  w.r.mulCompatible (ordTransMonomial n w.t) w.disjPosNeg w.disjNegPos

private theorem OrdTransEntry.edgeCount_eq {n : ℕ} (w : OrdTransEntry n) :
    ordWeakeningEdgeCount w.monomial = w.r.pos.card + w.r.neg.card + 3 := by
  rw [ordWeakeningEdgeCount_eq, OrdTransEntry.monomial, BoolMonomial.pos_mulCompatible,
    BoolMonomial.neg_mulCompatible]
  rw [Finset.card_union_of_disjoint w.disjPosPos, Finset.card_union_of_disjoint w.disjNegNeg]
  have h3 : (ordTransMonomial n w.t).pos.card + (ordTransMonomial n w.t).neg.card = 3 := by
    have hne : (⟨w.t.i, w.t.j, w.t.hij⟩ : OrdVar n) ≠ ⟨w.t.j, w.t.k, w.t.hjk⟩ := fun h ↦
      ne_of_lt w.t.hij (congrArg OrdVar.fst h)
    cases hb : w.t.isPos
    · rw [pos_ordTransMonomial_of_not_isPos hb, neg_ordTransMonomial_of_not_isPos hb]; simp [hne]
    · rw [pos_ordTransMonomial_of_isPos hb, neg_ordTransMonomial_of_isPos hb]; simp [hne]
  omega

private theorem OrdTransEntry.satisfies_iff {n : ℕ} (w : OrdTransEntry n) (x : OrdVar n → Bool) :
    w.monomial.satisfies x ↔ w.r.satisfies x ∧ (ordTransMonomial n w.t).satisfies x :=
  BoolMonomial.satisfies_mulCompatible_iff _ _ _ _ x

private def ordVarCastSucc {n : ℕ} (e : OrdVar n) : OrdVar (n + 1) :=
  ⟨e.fst.castSucc, e.snd.castSucc, Fin.castSucc_lt_castSucc_iff.2 e.lt⟩

private theorem ordVarCastSucc_injective (n : ℕ) : Function.Injective (@ordVarCastSucc n) :=
  fun _ _ h ↦ OrdVar.ext (Fin.castSucc_injective n (congrArg OrdVar.fst h))
    (Fin.castSucc_injective n (congrArg OrdVar.snd h))

private def ordVarSucc {n : ℕ} (e : OrdVar n) : OrdVar (n + 1) :=
  ⟨e.fst.succ, e.snd.succ, Fin.succ_lt_succ_iff.2 e.lt⟩

private theorem ordVarSucc_injective (n : ℕ) : Function.Injective (@ordVarSucc n) :=
  fun _ _ h ↦ OrdVar.ext (Fin.succ_injective n (congrArg OrdVar.fst h))
    (Fin.succ_injective n (congrArg OrdVar.snd h))

private def ordTransIndexCastSucc {n : ℕ} (t : OrdTransIndex n) : OrdTransIndex (n + 1) :=
  ⟨t.i.castSucc, t.j.castSucc, t.k.castSucc, Fin.castSucc_lt_castSucc_iff.2 t.hij,
    Fin.castSucc_lt_castSucc_iff.2 t.hjk, t.isPos⟩

private def ordTransIndexSucc {n : ℕ} (t : OrdTransIndex n) : OrdTransIndex (n + 1) :=
  ⟨t.i.succ, t.j.succ, t.k.succ, Fin.succ_lt_succ_iff.2 t.hij,
    Fin.succ_lt_succ_iff.2 t.hjk, t.isPos⟩

private theorem pos_ordTransMonomial_castSucc {n : ℕ} (t : OrdTransIndex n) :
    (ordTransMonomial (n + 1) (ordTransIndexCastSucc t)).pos =
      (ordTransMonomial n t).pos.image ordVarCastSucc := by
  cases hb : t.isPos
  · rw [pos_ordTransMonomial_of_not_isPos (t := ordTransIndexCastSucc t) hb,
      pos_ordTransMonomial_of_not_isPos hb]; simp [ordTransIndexCastSucc, ordVarCastSucc]
  · rw [pos_ordTransMonomial_of_isPos (t := ordTransIndexCastSucc t) hb,
      pos_ordTransMonomial_of_isPos hb]; simp [ordTransIndexCastSucc, ordVarCastSucc]

private theorem neg_ordTransMonomial_castSucc {n : ℕ} (t : OrdTransIndex n) :
    (ordTransMonomial (n + 1) (ordTransIndexCastSucc t)).neg =
      (ordTransMonomial n t).neg.image ordVarCastSucc := by
  cases hb : t.isPos
  · rw [neg_ordTransMonomial_of_not_isPos (t := ordTransIndexCastSucc t) hb,
      neg_ordTransMonomial_of_not_isPos hb]; simp [ordTransIndexCastSucc, ordVarCastSucc]
  · rw [neg_ordTransMonomial_of_isPos (t := ordTransIndexCastSucc t) hb,
      neg_ordTransMonomial_of_isPos hb]; simp [ordTransIndexCastSucc, ordVarCastSucc]

private theorem pos_ordTransMonomial_succ {n : ℕ} (t : OrdTransIndex n) :
    (ordTransMonomial (n + 1) (ordTransIndexSucc t)).pos =
      (ordTransMonomial n t).pos.image ordVarSucc := by
  cases hb : t.isPos
  · rw [pos_ordTransMonomial_of_not_isPos (t := ordTransIndexSucc t) hb,
      pos_ordTransMonomial_of_not_isPos hb]; simp [ordTransIndexSucc, ordVarSucc]
  · rw [pos_ordTransMonomial_of_isPos (t := ordTransIndexSucc t) hb,
      pos_ordTransMonomial_of_isPos hb]; simp [ordTransIndexSucc, ordVarSucc]

private theorem neg_ordTransMonomial_succ {n : ℕ} (t : OrdTransIndex n) :
    (ordTransMonomial (n + 1) (ordTransIndexSucc t)).neg =
      (ordTransMonomial n t).neg.image ordVarSucc := by
  cases hb : t.isPos
  · rw [neg_ordTransMonomial_of_not_isPos (t := ordTransIndexSucc t) hb,
      neg_ordTransMonomial_of_not_isPos hb]; simp [ordTransIndexSucc, ordVarSucc]
  · rw [neg_ordTransMonomial_of_isPos (t := ordTransIndexSucc t) hb,
      neg_ordTransMonomial_of_isPos hb]; simp [ordTransIndexSucc, ordVarSucc]

private def ordZeroLastVar {n : ℕ} (hn : 1 ≤ n) : OrdVar (n + 1) :=
  ⟨0, Fin.last n, by change (0 : ℕ) < n; omega⟩

/-- Point 2 lift: `W' = W · x_{0, n}` on `Fin (n + 1)` (Appendix C). -/
private def liftLeftEntry {n : ℕ} (hn : 1 ≤ n) (w : OrdTransEntry n) : OrdTransEntry (n + 1) :=
  let e0n := ordZeroLastVar hn
  let t' := ordTransIndexCastSucc w.t
  have hnot_img : ∀ s : Finset (OrdVar n), e0n ∉ s.image ordVarCastSucc := by
    intro s hmem
    rcases Finset.mem_image.1 hmem with ⟨e, _, heq⟩
    exact (ne_of_lt e.snd.isLt) (congrArg (fun u : OrdVar (n + 1) ↦ u.snd.val) heq)
  have hpos_eq := pos_ordTransMonomial_castSucc w.t
  have hneg_eq := neg_ordTransMonomial_castSucc w.t
  have hmap_disj : ∀ {A B : Finset (OrdVar n)}, Disjoint A B →
      Disjoint (A.image ordVarCastSucc) (B.image ordVarCastSucc) := fun h ↦
    disjoint_image_of_inj (ordVarCastSucc_injective n) h
  { t := t'
    r :=
      { pos := insert e0n (w.r.pos.image ordVarCastSucc)
        neg := w.r.neg.image ordVarCastSucc
        disjoint := Finset.disjoint_insert_left.2
          ⟨hnot_img w.r.neg, hmap_disj w.r.disjoint⟩ }
    disjPosNeg := by
      rw [hneg_eq]
      exact Finset.disjoint_insert_left.2 ⟨hnot_img _, hmap_disj w.disjPosNeg⟩
    disjNegPos := by
      rw [hpos_eq]
      exact hmap_disj w.disjNegPos
    disjPosPos := by
      rw [hpos_eq]
      exact Finset.disjoint_insert_left.2 ⟨hnot_img _, hmap_disj w.disjPosPos⟩
    disjNegNeg := by
      rw [hneg_eq]
      exact hmap_disj w.disjNegNeg }

/-- Point 3 lift: shift `W` by `+1` and multiply by `x_{n, 0} = \bar{x}_{0, n}` (Appendix C). -/
private def liftRightEntry {n : ℕ} (hn : 1 ≤ n) (w : OrdTransEntry n) : OrdTransEntry (n + 1) :=
  let e0n := ordZeroLastVar hn
  let t' := ordTransIndexSucc w.t
  have hnot_img : ∀ s : Finset (OrdVar n), e0n ∉ s.image ordVarSucc := by
    intro s hmem
    rcases Finset.mem_image.1 hmem with ⟨e, _, heq⟩
    have hfst : e.fst.val + 1 = 0 := congrArg (fun u : OrdVar (n + 1) ↦ u.fst.val) heq
    omega
  have hpos_eq := pos_ordTransMonomial_succ w.t
  have hneg_eq := neg_ordTransMonomial_succ w.t
  have hmap_disj : ∀ {A B : Finset (OrdVar n)}, Disjoint A B →
      Disjoint (A.image ordVarSucc) (B.image ordVarSucc) := fun h ↦
    disjoint_image_of_inj (ordVarSucc_injective n) h
  { t := t'
    r :=
      { pos := w.r.pos.image ordVarSucc
        neg := insert e0n (w.r.neg.image ordVarSucc)
        disjoint := Finset.disjoint_insert_right.2
          ⟨hnot_img w.r.pos, hmap_disj w.r.disjoint⟩ }
    disjPosNeg := by
      rw [hneg_eq]
      exact hmap_disj w.disjPosNeg
    disjNegPos := by
      rw [hpos_eq]
      exact Finset.disjoint_insert_right.2 ⟨hnot_img _, hmap_disj w.disjNegPos⟩
    disjPosPos := by
      rw [hpos_eq]
      exact hmap_disj w.disjPosPos
    disjNegNeg := by
      rw [hneg_eq]
      exact Finset.disjoint_insert_left.2 ⟨hnot_img _, hmap_disj w.disjNegNeg⟩ }

/-- Point 4 star weakening for middle element `i` (`0 < i < Fin.last n`) and orientation `isPos`
(Appendix C). -/
private def starEntry {n : ℕ} (i : Fin (n + 1)) (h0 : (0 : Fin (n + 1)) < i)
    (hlast : i < Fin.last n) (isPos : Bool) : OrdTransEntry (n + 1) :=
  let t : OrdTransIndex (n + 1) := ⟨0, i, Fin.last n, h0, hlast, isPos⟩
  let rPos : Finset (OrdVar (n + 1)) :=
    Finset.univ.filter fun e ↦ e.fst = i ∧ e.snd ≠ Fin.last n
  let rNeg : Finset (OrdVar (n + 1)) :=
    Finset.univ.filter fun e ↦ e.snd = i ∧ e.fst ≠ 0
  have hnot_t (e : OrdVar (n + 1)) (he : e ∈ rPos ∨ e ∈ rNeg) :
      e ≠ ⟨0, i, h0⟩ ∧ e ≠ ⟨i, Fin.last n, hlast⟩ ∧ e ≠ ⟨0, Fin.last n, h0.trans hlast⟩ := by
    rcases he with hp | hn
    · rcases (Finset.mem_filter.1 hp).2 with ⟨hf, hs⟩
      refine ⟨fun h ↦ ne_of_lt h0 (hf ▸ congrArg OrdVar.fst h).symm,
        fun h ↦ hs (congrArg OrdVar.snd h),
        fun h ↦ hs (congrArg OrdVar.snd h)⟩
    · rcases (Finset.mem_filter.1 hn).2 with ⟨hs, hf⟩
      refine ⟨fun h ↦ hf (congrArg OrdVar.fst h),
        fun h ↦ ne_of_lt hlast (hs ▸ congrArg OrdVar.snd h),
        fun h ↦ hf (congrArg OrdVar.fst h)⟩
  have hsub_t : (ordTransMonomial (n + 1) t).pos ⊆
        {⟨0, i, h0⟩, ⟨i, Fin.last n, hlast⟩, ⟨0, Fin.last n, h0.trans hlast⟩} ∧
      (ordTransMonomial (n + 1) t).neg ⊆
        {⟨0, i, h0⟩, ⟨i, Fin.last n, hlast⟩, ⟨0, Fin.last n, h0.trans hlast⟩} := by
    cases isPos
    · rw [pos_ordTransMonomial_of_not_isPos (t := t) rfl,
        neg_ordTransMonomial_of_not_isPos (t := t) rfl]
      exact ⟨fun e he ↦ by simp_all [t],
        fun e he ↦ by simp only [t, Finset.mem_insert, Finset.mem_singleton] at he ⊢; tauto⟩
    · rw [pos_ordTransMonomial_of_isPos (t := t) rfl,
        neg_ordTransMonomial_of_isPos (t := t) rfl]
      exact ⟨fun e he ↦ by simp only [t, Finset.mem_insert, Finset.mem_singleton] at he ⊢; tauto,
        fun e he ↦ by simp_all [t]⟩
  have hdisj_of (A B : Finset (OrdVar (n + 1))) (hA : ∀ e ∈ A, e ∈ rPos ∨ e ∈ rNeg)
      (hB : B ⊆ {⟨0, i, h0⟩, ⟨i, Fin.last n, hlast⟩, ⟨0, Fin.last n, h0.trans hlast⟩}) :
      Disjoint A B := Finset.disjoint_left.2 fun e heA heB ↦ by
    have hnt := hnot_t e (hA e heA)
    have hm := hB heB; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> tauto
  { t := t
    r :=
      { pos := rPos
        neg := rNeg
        disjoint := by
          rw [Finset.disjoint_left]
          intro e hp hn
          have h1 := (Finset.mem_filter.1 hp).2.1
          have h2 := (Finset.mem_filter.1 hn).2.1
          exact (ne_of_lt e.lt) (h1.trans h2.symm) }
    disjPosNeg := hdisj_of _ _ (fun _ h ↦ Or.inl h) hsub_t.2
    disjNegPos := (hdisj_of _ _ (fun _ h ↦ Or.inr h) hsub_t.1).symm
    disjPosPos := hdisj_of _ _ (fun _ h ↦ Or.inl h) hsub_t.1
    disjNegNeg := hdisj_of _ _ (fun _ h ↦ Or.inr h) hsub_t.2 }

/-- List of all Point 4 star weakenings on `Fin (n + 1)`. -/
private def starEntries (n : ℕ) : List (OrdTransEntry (n + 1)) :=
  (List.finRange (n + 1)).flatMap fun i ↦
    if h0 : (0 : Fin (n + 1)) < i then
      if hlast : i < Fin.last n then
        [starEntry i h0 hlast true, starEntry i h0 hlast false]
      else []
    else []

/-- Base transitivity entries for `n = 3`: the 2 transitivity axioms `T^+_{0,1,2}` and
`T^-_{0,1,2}`. -/
private def baseEntries3 : List (OrdTransEntry 3) :=
  let tPos : OrdTransIndex 3 := ⟨0, 1, 2, by decide, by decide, true⟩
  let tNeg : OrdTransIndex 3 := ⟨0, 1, 2, by decide, by decide, false⟩
  [ ⟨tPos, BoolMonomial.one, Finset.disjoint_empty_left _, Finset.disjoint_empty_right _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩,
    ⟨tNeg, BoolMonomial.one, Finset.disjoint_empty_left _, Finset.disjoint_empty_right _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩ ]

/-- Inductive family `S_n` of transitivity weakenings for `n ≥ 3` (Theorem 32). -/
private def ordTransFamily : (n : ℕ) → 3 ≤ n → List (OrdTransEntry n)
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, h => absurd h (by omega)
  | 3, _ => baseEntries3
  | n + 4, _ =>
    let prev := ordTransFamily (n + 3) (by omega)
    prev.map (liftLeftEntry (by omega)) ++
      prev.map (liftRightEntry (by omega)) ++
      starEntries (n + 3)

private theorem starEntries_length {n : ℕ} (hn : 2 ≤ n) :
    (starEntries n).length = 2 * (n - 1) := by
  rw [starEntries, List.length_flatMap]
  have hsum : ((List.finRange (n + 1)).map fun i : Fin (n + 1) ↦
      (if h0 : (0 : Fin (n + 1)) < i then
        if hlast : i < Fin.last n then
          [starEntry i h0 hlast true, starEntry i h0 hlast false]
        else []
      else []).length).sum =
      ∑ i : Fin (n + 1), if (0 : Fin (n + 1)) < i ∧ i < Fin.last n then 2 else 0 := by
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp_all
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hcard : (Finset.univ.filter fun i : Fin (n + 1) ↦
      (0 : Fin (n + 1)) < i ∧ i < Fin.last n).card = n - 1 := by
    have heq : (Finset.univ.filter fun i : Fin (n + 1) ↦
        (0 : Fin (n + 1)) < i ∧ i < Fin.last n) =
        (Finset.univ.erase (0 : Fin (n + 1))).erase (Fin.last n) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
        Fin.lt_def, Fin.val_zero, Fin.val_last, ne_eq, Fin.ext_iff]
      have hi := i.isLt
      omega
    have hne : (Fin.last n : Fin (n + 1)) ∈ Finset.univ.erase (0 : Fin (n + 1)) := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, Fin.val_last,
        Fin.val_zero]
      omega
    rw [heq, Finset.card_erase_of_mem hne, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [hcard, mul_comm]

private theorem ordTransFamily_length (n : ℕ) (hn : 3 ≤ n) :
    (ordTransFamily n hn).length = 2 ^ n - 2 * n := by
  induction n with
  | zero => omega
  | succ m ih =>
    match m with
    | 0 | 1 => omega
    | 2 => simp [ordTransFamily, baseEntries3]
    | k + 3 =>
      have hk3 : 3 ≤ k + 3 := by omega
      have hprev := ih hk3
      have hpow : 2 * (k + 3) ≤ 2 ^ (k + 3) := by
        clear ih hprev
        induction k with
        | zero => decide
        | succ t iht =>
          have hstep : 2 ^ (t + 1 + 3) = 2 * 2 ^ (t + 3) := by
            rw [show t + 1 + 3 = (t + 3) + 1 by omega, pow_succ, mul_comm]
          omega
      simp only [ordTransFamily, List.length_append, List.length_map, hprev,
        starEntries_length (show 2 ≤ k + 3 by omega)]
      have hpow' : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by rw [pow_succ, mul_comm]
      omega

private theorem liftLeftEntry_isNice {n : ℕ} (hn : 1 ≤ n) {w : OrdTransEntry n}
    (hw : IsNiceTransitivityWeakening n w.t w.monomial) :
    IsNiceTransitivityWeakening (n + 1) (liftLeftEntry hn w).t (liftLeftEntry hn w).monomial := by
  rcases hw with ⟨_, _, hedge, hreach⟩
  have hr_card : w.r.pos.card + w.r.neg.card + 3 = n := by
    rw [← OrdTransEntry.edgeCount_eq w, hedge]
  have hnot_pos : ordZeroLastVar hn ∉ w.r.pos.image ordVarCastSucc := by
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨e, _, heq⟩
    exact (ne_of_lt e.snd.isLt) (congrArg (fun u : OrdVar (n + 1) ↦ u.snd.val) heq)
  refine ⟨Finset.subset_union_right, Finset.subset_union_right, ?_, ?_⟩
  · rw [OrdTransEntry.edgeCount_eq]
    dsimp only [liftLeftEntry]
    rw [Finset.card_insert_of_notMem hnot_pos,
      Finset.card_image_of_injective _ (ordVarCastSucc_injective n),
      Finset.card_image_of_injective _ (ordVarCastSucc_injective n)]
    omega
  · have hpos_eq : (ordTransMonomial (n + 1) (liftLeftEntry hn w).t).pos =
        (ordTransMonomial n w.t).pos.image ordVarCastSucc := pos_ordTransMonomial_castSucc w.t
    have hneg_eq : (ordTransMonomial (n + 1) (liftLeftEntry hn w).t).neg =
        (ordTransMonomial n w.t).neg.image ordVarCastSucc := neg_ordTransMonomial_castSucc w.t
    have hstep : ∀ {u v : Fin n}, ordWeakeningGraph w.monomial u v →
        ordWeakeningGraph (liftLeftEntry hn w).monomial u.castSucc v.castSucc := by
      intro u v huv
      rcases huv with ⟨h, hmem⟩ | ⟨h, hmem⟩
      · left
        refine ⟨Fin.castSucc_lt_castSucc_iff.2 h, ?_⟩
        simp only [OrdTransEntry.monomial, BoolMonomial.pos_mulCompatible, Finset.mem_union]
          at hmem ⊢
        rcases hmem with hr | ht
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ordVarCastSucc hr))
        · exact Or.inr (hpos_eq ▸ Finset.mem_image_of_mem ordVarCastSucc ht)
      · right
        refine ⟨Fin.castSucc_lt_castSucc_iff.2 h, ?_⟩
        simp only [OrdTransEntry.monomial, BoolMonomial.neg_mulCompatible, Finset.mem_union]
          at hmem ⊢
        rcases hmem with hr | ht
        · exact Or.inl (Finset.mem_image_of_mem ordVarCastSucc hr)
        · exact Or.inr (hneg_eq ▸ Finset.mem_image_of_mem ordVarCastSucc ht)
    have hlift_reach : ∀ v : Fin n,
        Relation.ReflTransGen (ordWeakeningGraph (liftLeftEntry hn w).monomial)
          w.t.i.castSucc v.castSucc := fun v ↦ by
      induction hreach v with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih => exact ih.tail (hstep h)
    intro v
    refine Fin.lastCases ?_ (fun v' ↦ hlift_reach v') v
    have h0 : Relation.ReflTransGen (ordWeakeningGraph (liftLeftEntry hn w).monomial)
        w.t.i.castSucc (0 : Fin (n + 1)) := by
      simpa using hlift_reach ⟨0, hn⟩
    have hedge0 : ordWeakeningGraph (liftLeftEntry hn w).monomial
        (0 : Fin (n + 1)) (Fin.last n) := by
      left
      refine ⟨(ordZeroLastVar hn).lt, ?_⟩
      simp only [OrdTransEntry.monomial, BoolMonomial.pos_mulCompatible, Finset.mem_union,
        liftLeftEntry]
      exact Or.inl (Finset.mem_insert_self _ _)
    exact h0.tail hedge0

private theorem liftRightEntry_isNice {n : ℕ} (hn : 1 ≤ n) {w : OrdTransEntry n}
    (hw : IsNiceTransitivityWeakening n w.t w.monomial) :
    IsNiceTransitivityWeakening (n + 1) (liftRightEntry hn w).t (liftRightEntry hn w).monomial := by
  rcases hw with ⟨_, _, hedge, hreach⟩
  have hr_card : w.r.pos.card + w.r.neg.card + 3 = n := by
    rw [← OrdTransEntry.edgeCount_eq w, hedge]
  have hnot_neg : ordZeroLastVar hn ∉ w.r.neg.image ordVarSucc := by
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨e, _, heq⟩
    have := congrArg (fun u : OrdVar (n + 1) ↦ u.fst.val) heq
    dsimp [ordVarSucc, ordZeroLastVar] at this
    omega
  refine ⟨Finset.subset_union_right, Finset.subset_union_right, ?_, ?_⟩
  · rw [OrdTransEntry.edgeCount_eq]
    dsimp only [liftRightEntry]
    rw [Finset.card_insert_of_notMem hnot_neg,
      Finset.card_image_of_injective _ (ordVarSucc_injective n),
      Finset.card_image_of_injective _ (ordVarSucc_injective n)]
    omega
  · have hpos_eq : (ordTransMonomial (n + 1) (liftRightEntry hn w).t).pos =
        (ordTransMonomial n w.t).pos.image ordVarSucc := pos_ordTransMonomial_succ w.t
    have hneg_eq : (ordTransMonomial (n + 1) (liftRightEntry hn w).t).neg =
        (ordTransMonomial n w.t).neg.image ordVarSucc := neg_ordTransMonomial_succ w.t
    have hstep : ∀ {u v : Fin n}, ordWeakeningGraph w.monomial u v →
        ordWeakeningGraph (liftRightEntry hn w).monomial u.succ v.succ := by
      intro u v huv
      rcases huv with ⟨h, hmem⟩ | ⟨h, hmem⟩
      · left
        refine ⟨Fin.succ_lt_succ_iff.2 h, ?_⟩
        simp only [OrdTransEntry.monomial, BoolMonomial.pos_mulCompatible, Finset.mem_union]
          at hmem ⊢
        rcases hmem with hr | ht
        · exact Or.inl (Finset.mem_image_of_mem ordVarSucc hr)
        · exact Or.inr (hpos_eq ▸ Finset.mem_image_of_mem ordVarSucc ht)
      · right
        refine ⟨Fin.succ_lt_succ_iff.2 h, ?_⟩
        simp only [OrdTransEntry.monomial, BoolMonomial.neg_mulCompatible, Finset.mem_union]
          at hmem ⊢
        rcases hmem with hr | ht
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ordVarSucc hr))
        · exact Or.inr (hneg_eq ▸ Finset.mem_image_of_mem ordVarSucc ht)
    have hlift_reach : ∀ v : Fin n,
        Relation.ReflTransGen (ordWeakeningGraph (liftRightEntry hn w).monomial)
          w.t.i.succ v.succ := fun v ↦ by
      induction hreach v with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih => exact ih.tail (hstep h)
    intro v
    refine Fin.cases ?_ (fun v' ↦ hlift_reach v') v
    have hlast_eq : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := by
      ext; simp; omega
    have hlast : Relation.ReflTransGen (ordWeakeningGraph (liftRightEntry hn w).monomial)
        w.t.i.succ (Fin.last n) := hlast_eq ▸ hlift_reach ⟨n - 1, by omega⟩
    have hedge0 : ordWeakeningGraph (liftRightEntry hn w).monomial (Fin.last n) 0 := by
      right
      refine ⟨(ordZeroLastVar hn).lt, ?_⟩
      simp only [OrdTransEntry.monomial, BoolMonomial.neg_mulCompatible, Finset.mem_union,
        liftRightEntry]
      exact Or.inl (Finset.mem_insert_self _ _)
    exact hlast.tail hedge0

private theorem starEntry_isNice {n : ℕ} (i : Fin (n + 1)) (h0 : (0 : Fin (n + 1)) < i)
    (hlast : i < Fin.last n) (isPos : Bool) :
    IsNiceTransitivityWeakening (n + 1) (starEntry i h0 hlast isPos).t
      (starEntry i h0 hlast isPos).monomial := by
  let w := starEntry i h0 hlast isPos
  refine ⟨Finset.subset_union_right, Finset.subset_union_right, ?_, ?_⟩
  · rw [OrdTransEntry.edgeCount_eq]
    have hpos_card : w.r.pos.card = (Finset.univ.filter fun j : Fin (n + 1) ↦
        i < j ∧ j < Fin.last n).card := by
      refine Finset.card_bij (fun e _ ↦ e.snd) (fun e he ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun j hj ↦ ?_)
      · rcases (Finset.mem_filter.1 he).2 with ⟨hf, hs⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hf ▸ e.lt, ?_⟩
        exact lt_of_le_of_ne (Fin.le_last e.snd) hs
      · have ha' := (Finset.mem_filter.1 ha).2.1
        have hb' := (Finset.mem_filter.1 hb).2.1
        exact OrdVar.ext (ha'.trans hb'.symm) hab
      · rcases (Finset.mem_filter.1 hj).2 with ⟨hij, hjl⟩
        exact ⟨⟨i, j, hij⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ne_of_lt hjl⟩, rfl⟩
    have hneg_card : w.r.neg.card = (Finset.univ.filter fun j : Fin (n + 1) ↦
        (0 : Fin (n + 1)) < j ∧ j < i).card := by
      refine Finset.card_bij (fun e _ ↦ e.fst) (fun e he ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun j hj ↦ ?_)
      · rcases (Finset.mem_filter.1 he).2 with ⟨hs, hf⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hs ▸ e.lt⟩
        exact Fin.pos_iff_ne_zero.2 hf
      · have ha' := (Finset.mem_filter.1 ha).2.1
        have hb' := (Finset.mem_filter.1 hb).2.1
        exact OrdVar.ext hab (ha'.trans hb'.symm)
      · rcases (Finset.mem_filter.1 hj).2 with ⟨hj0, hji⟩
        exact ⟨⟨j, i, hji⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ne_of_gt hj0⟩, rfl⟩
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin (n + 1) ↦ i < j ∧ j < Fin.last n)
        (Finset.univ.filter fun j : Fin (n + 1) ↦ (0 : Fin (n + 1)) < j ∧ j < i) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact lt_asymm (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h2).2.2
    have h0v : 0 < i.val := h0
    have hlv : i.val < n := hlast
    have hunion :
        (Finset.univ.filter fun j : Fin (n + 1) ↦ i < j ∧ j < Fin.last n) ∪
          (Finset.univ.filter fun j : Fin (n + 1) ↦ (0 : Fin (n + 1)) < j ∧ j < i) =
        ((Finset.univ.erase (0 : Fin (n + 1))).erase (Fin.last n)).erase i := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        Finset.mem_erase, Fin.lt_def, Fin.val_zero, Fin.val_last, ne_eq, Fin.ext_iff]
      have hjv := j.isLt
      omega
    have hlast_mem : (Fin.last n : Fin (n + 1)) ∈ Finset.univ.erase (0 : Fin (n + 1)) := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ne_of_gt (h0.trans hlast)
    have hi_mem : i ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase (Fin.last n) := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨ne_of_lt hlast, ne_of_gt h0⟩
    have hsum : (starEntry i h0 hlast isPos).r.pos.card +
        (starEntry i h0 hlast isPos).r.neg.card = n - 2 := by
      change w.r.pos.card + w.r.neg.card = n - 2
      rw [hpos_card, hneg_card, ← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem hlast_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hsum]
    omega
  · have hreach_i : Relation.ReflTransGen (ordWeakeningGraph w.monomial) 0 i := by
      cases hb : isPos
      · have e1 : ordWeakeningGraph w.monomial 0 (Fin.last n) := by
          left
          refine ⟨h0.trans hlast, Finset.mem_union_right _ ?_⟩
          rw [pos_ordTransMonomial_of_not_isPos (t := w.t) hb]; simp [w, starEntry]
        have e2 : ordWeakeningGraph w.monomial (Fin.last n) i := by
          right
          refine ⟨hlast, Finset.mem_union_right _ ?_⟩
          rw [neg_ordTransMonomial_of_not_isPos (t := w.t) hb]; simp [w, starEntry]
        exact (Relation.ReflTransGen.single e1).tail e2
      · have e1 : ordWeakeningGraph w.monomial 0 i := by
          left
          refine ⟨h0, Finset.mem_union_right _ ?_⟩
          rw [pos_ordTransMonomial_of_isPos (t := w.t) hb]; simp [w, starEntry]
        exact Relation.ReflTransGen.single e1
    have hreach_last : Relation.ReflTransGen (ordWeakeningGraph w.monomial) 0 (Fin.last n) := by
      cases hb : isPos
      · have e1 : ordWeakeningGraph w.monomial 0 (Fin.last n) := by
          left
          refine ⟨h0.trans hlast, Finset.mem_union_right _ ?_⟩
          rw [pos_ordTransMonomial_of_not_isPos (t := w.t) hb]; simp [w, starEntry]
        exact Relation.ReflTransGen.single e1
      · have e2 : ordWeakeningGraph w.monomial i (Fin.last n) := by
          left
          refine ⟨hlast, Finset.mem_union_right _ ?_⟩
          rw [pos_ordTransMonomial_of_isPos (t := w.t) hb]; simp [w, starEntry]
        exact hreach_i.tail e2
    intro v
    by_cases hv0 : v = 0
    · subst hv0; exact Relation.ReflTransGen.refl
    · by_cases hvlast : v = Fin.last n
      · subst hvlast; exact hreach_last
      · by_cases hvi : v = i
        · subst hvi; exact hreach_i
        · rcases lt_or_gt_of_ne hvi with hlt | hgt
          · have hedge : ordWeakeningGraph w.monomial i v := by
              right
              refine ⟨hlt, Finset.mem_union_left _ ?_⟩
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hv0⟩
            exact hreach_i.tail hedge
          · have hedge : ordWeakeningGraph w.monomial i v := by
              left
              refine ⟨hgt, Finset.mem_union_left _ ?_⟩
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hvlast⟩
            exact hreach_i.tail hedge

private theorem ordTransFamily_all_nice (n : ℕ) (hn : 3 ≤ n) :
    ∀ w ∈ ordTransFamily n hn, IsNiceTransitivityWeakening n w.t w.monomial := by
  induction n with
  | zero => omega
  | succ m ih =>
    match m with
    | 0 | 1 => omega
    | 2 =>
      intro w hw
      simp only [ordTransFamily, baseEntries3, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · refine ⟨Finset.subset_union_right, Finset.subset_union_right, ?_, ?_⟩
        · rw [OrdTransEntry.edgeCount_eq]; simp
        · intro v
          have hp := pos_ordTransMonomial_of_isPos
            (t := (⟨0, 1, 2, by decide, by decide, true⟩ : OrdTransIndex 3)) rfl
          fin_cases v
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single
              (Or.inl ⟨by decide, Finset.mem_union_right _ (by rw [hp]; simp)⟩)
          · exact Relation.ReflTransGen.tail (b := (1 : Fin 3))
              (Relation.ReflTransGen.single
                (Or.inl ⟨by decide, Finset.mem_union_right _ (by rw [hp]; simp)⟩))
              (Or.inl ⟨by decide, Finset.mem_union_right _ (by rw [hp]; simp)⟩)
      · refine ⟨Finset.subset_union_right, Finset.subset_union_right, ?_, ?_⟩
        · rw [OrdTransEntry.edgeCount_eq]; simp
        · intro v
          have hp := pos_ordTransMonomial_of_not_isPos
            (t := (⟨0, 1, 2, by decide, by decide, false⟩ : OrdTransIndex 3)) rfl
          have hn' := neg_ordTransMonomial_of_not_isPos
            (t := (⟨0, 1, 2, by decide, by decide, false⟩ : OrdTransIndex 3)) rfl
          fin_cases v
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.tail (b := (2 : Fin 3))
              (Relation.ReflTransGen.single
                (Or.inl ⟨by decide, Finset.mem_union_right _ (by rw [hp]; simp)⟩))
              (Or.inr ⟨by decide, Finset.mem_union_right _ (by rw [hn']; simp)⟩)
          · exact Relation.ReflTransGen.single
              (Or.inl ⟨by decide, Finset.mem_union_right _ (by rw [hp]; simp)⟩)
    | k + 3 =>
      intro w hw
      simp only [ordTransFamily, List.mem_append, List.mem_map] at hw
      rcases hw with (⟨w₀, hw₀, rfl⟩ | ⟨w₀, hw₀, rfl⟩) | hstar
      · exact liftLeftEntry_isNice (by omega) (ih (by omega) w₀ hw₀)
      · exact liftRightEntry_isNice (by omega) (ih (by omega) w₀ hw₀)
      · simp only [starEntries, List.mem_flatMap, List.mem_finRange, true_and] at hstar
        rcases hstar with ⟨i, hi⟩
        split_ifs at hi with h0 hlast
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact starEntry_isNice i h0 hlast true
          · exact starEntry_isNice i h0 hlast false
        all_goals simp at hi

private theorem ordTransFamily_nodup_key (n : ℕ) (hn : 3 ≤ n) :
    ((ordTransFamily n hn).map fun w ↦ (w.t, w.r)).Nodup := by
  induction n with
  | zero => omega
  | succ m ih =>
    match m with
    | 0 | 1 => omega
    | 2 =>
      simp [ordTransFamily, baseEntries3]
    | k + 3 =>
      have hk : 3 ≤ k + 3 := by omega
      have hprev := ih hk
      have hn1 : 1 ≤ k + 3 := by omega
      let L1 := (ordTransFamily (k + 3) hk).map (liftLeftEntry hn1)
      let L2 := (ordTransFamily (k + 3) hk).map (liftRightEntry hn1)
      let L3 := starEntries (k + 3)
      change ((L1 ++ L2 ++ L3).map fun w ↦ (w.t, w.r)).Nodup
      simp only [List.map_append, List.nodup_append]
      let f1 : OrdTransIndex (k + 3) × BoolMonomial (OrdVar (k + 3)) →
          OrdTransIndex (k + 4) × BoolMonomial (OrdVar (k + 4)) := fun p ↦
        (ordTransIndexCastSucc p.1,
          ⟨insert (ordZeroLastVar hn1) (p.2.pos.image ordVarCastSucc),
            p.2.neg.image ordVarCastSucc, by
              refine Finset.disjoint_insert_left.2 ⟨?_,
                disjoint_image_of_inj (ordVarCastSucc_injective _) p.2.disjoint⟩
              intro hmem
              rcases Finset.mem_image.1 hmem with ⟨e, _, heq⟩
              exact (ne_of_lt e.snd.isLt)
                (congrArg (fun u : OrdVar (k + 4) ↦ u.snd.val) heq)⟩)
      have hinj1 : Function.Injective f1 := by
        intro a b h
        have ht : a.1 = b.1 := by
          have h1 : ordTransIndexCastSucc a.1 = ordTransIndexCastSucc b.1 := congrArg Prod.fst h
          exact OrdTransIndex.ext
            (Fin.castSucc_injective _ (congrArg OrdTransIndex.i h1))
            (Fin.castSucc_injective _ (congrArg OrdTransIndex.j h1))
            (Fin.castSucc_injective _ (congrArg OrdTransIndex.k h1))
            (congrArg (OrdTransIndex.isPos (n := k + 4)) h1)
        have hpos : a.2.pos = b.2.pos := by
          have h1 := congrArg (fun p ↦ p.2.pos) h
          dsimp only [f1] at h1
          have hnotA : ordZeroLastVar hn1 ∉ a.2.pos.image ordVarCastSucc := by
            intro hmem; rcases Finset.mem_image.1 hmem with ⟨e, _, heq⟩
            exact (ne_of_lt e.snd.isLt) (congrArg (fun u : OrdVar (k + 4) ↦ u.snd.val) heq)
          have hnotB : ordZeroLastVar hn1 ∉ b.2.pos.image ordVarCastSucc := by
            intro hmem; rcases Finset.mem_image.1 hmem with ⟨e, _, heq⟩
            exact (ne_of_lt e.snd.isLt) (congrArg (fun u : OrdVar (k + 4) ↦ u.snd.val) heq)
          have her := congrArg (fun s ↦ s.erase (ordZeroLastVar hn1)) h1
          rw [Finset.erase_insert hnotA, Finset.erase_insert hnotB] at her
          exact Finset.image_injective (ordVarCastSucc_injective _) her
        have hneg : a.2.neg = b.2.neg := by
          have h1 := congrArg (fun p ↦ p.2.neg) h
          dsimp only [f1] at h1
          exact Finset.image_injective (ordVarCastSucc_injective _) h1
        exact Prod.ext ht (BoolMonomial.ext hpos hneg)
      let f2 : OrdTransIndex (k + 3) × BoolMonomial (OrdVar (k + 3)) →
          OrdTransIndex (k + 4) × BoolMonomial (OrdVar (k + 4)) := fun p ↦
        (ordTransIndexSucc p.1,
          ⟨p.2.pos.image ordVarSucc,
            insert (ordZeroLastVar hn1) (p.2.neg.image ordVarSucc), by
              refine Finset.disjoint_insert_right.2 ⟨?_,
                disjoint_image_of_inj (ordVarSucc_injective _) p.2.disjoint⟩
              intro hmem
              rcases Finset.mem_image.1 hmem with ⟨e, _, heq⟩
              have := congrArg (fun u : OrdVar (k + 4) ↦ u.fst.val) heq
              dsimp [ordVarSucc, ordZeroLastVar] at this
              omega⟩)
      have hinj2 : Function.Injective f2 := by
        intro a b h
        have ht : a.1 = b.1 := by
          have h1 : ordTransIndexSucc a.1 = ordTransIndexSucc b.1 := congrArg Prod.fst h
          exact OrdTransIndex.ext
            (Fin.succ_injective _ (congrArg OrdTransIndex.i h1))
            (Fin.succ_injective _ (congrArg OrdTransIndex.j h1))
            (Fin.succ_injective _ (congrArg OrdTransIndex.k h1))
            (congrArg (OrdTransIndex.isPos (n := k + 4)) h1)
        have hpos : a.2.pos = b.2.pos := by
          have h1 := congrArg (fun p ↦ p.2.pos) h
          dsimp only [f2] at h1
          exact Finset.image_injective (ordVarSucc_injective _) h1
        have hneg : a.2.neg = b.2.neg := by
          have h1 := congrArg (fun p ↦ p.2.neg) h
          dsimp only [f2] at h1
          have hnotA : ordZeroLastVar hn1 ∉ a.2.neg.image ordVarSucc := by
            intro hmem; rcases Finset.mem_image.1 hmem with ⟨e, _, heq⟩
            have := congrArg (fun u : OrdVar (k + 4) ↦ u.fst.val) heq
            dsimp [ordVarSucc, ordZeroLastVar] at this; omega
          have hnotB : ordZeroLastVar hn1 ∉ b.2.neg.image ordVarSucc := by
            intro hmem; rcases Finset.mem_image.1 hmem with ⟨e, _, heq⟩
            have := congrArg (fun u : OrdVar (k + 4) ↦ u.fst.val) heq
            dsimp [ordVarSucc, ordZeroLastVar] at this; omega
          have her := congrArg (fun s ↦ s.erase (ordZeroLastVar hn1)) h1
          rw [Finset.erase_insert hnotA, Finset.erase_insert hnotB] at her
          exact Finset.image_injective (ordVarSucc_injective _) her
        exact Prod.ext ht (BoolMonomial.ext hpos hneg)
      have hnd1 : (L1.map fun w ↦ (w.t, w.r)).Nodup := by
        have hcomp : (L1.map fun w ↦ (w.t, w.r)) =
            ((ordTransFamily (k + 3) hk).map fun w ↦ (w.t, w.r)).map f1 := by
          simp only [L1, List.map_map]
          rfl
        rw [hcomp]
        exact hprev.map hinj1
      have hnd2 : (L2.map fun w ↦ (w.t, w.r)).Nodup := by
        have hcomp : (L2.map fun w ↦ (w.t, w.r)) =
            ((ordTransFamily (k + 3) hk).map fun w ↦ (w.t, w.r)).map f2 := by
          simp only [L2, List.map_map]
          rfl
        rw [hcomp]
        exact hprev.map hinj2
      have hnd3 : (L3.map fun w ↦ (w.t, w.r)).Nodup := by
        rw [show L3 = starEntries (k + 3) from rfl, starEntries, List.map_flatMap,
          List.nodup_flatMap]
        refine ⟨fun i _ ↦ ?_, ?_⟩
        · split_ifs with h0 hlast
          · simp [starEntry]
          · simp
          · simp
        · refine (List.nodup_finRange (k + 4)).imp_of_mem fun {i₁ i₂} _ _ hne x hx₁ hx₂ ↦ ?_
          dsimp only at hx₁ hx₂
          split_ifs at hx₁ hx₂ with h1 h1' h2 h2'
          · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hx₁ hx₂
            rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
              exact hne (congrArg (fun p ↦ p.1.j) h)
          all_goals simp at hx₁ hx₂
      refine ⟨⟨hnd1, hnd2, ?_⟩, hnd3, ?_⟩
      · intro p hp1 q hq2 heq
        subst heq
        simp only [L1, L2, List.mem_map] at hp1 hq2
        rcases hp1 with ⟨_, ⟨w₁, _, rfl⟩, h1⟩
        rcases hq2 with ⟨_, ⟨w₂, _, rfl⟩, h2⟩
        have hr : (liftLeftEntry hn1 w₁).r = (liftRightEntry hn1 w₂).r :=
          (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
        have hpos : ordZeroLastVar hn1 ∈ (liftLeftEntry hn1 w₁).r.pos := by
          simp [liftLeftEntry]
        have hneg : ordZeroLastVar hn1 ∈ (liftRightEntry hn1 w₂).r.neg := by
          simp [liftRightEntry]
        rw [hr] at hpos
        exact Finset.disjoint_left.1 (liftRightEntry hn1 w₂).r.disjoint hpos hneg
      · intro p hp12 q hq3 heq
        subst heq
        simp only [L3, starEntries, List.mem_map, List.mem_flatMap, List.mem_finRange,
          true_and] at hq3
        rcases hq3 with ⟨w₃, ⟨i, hi⟩, h3⟩
        split_ifs at hi with h0 hlast
        · have hi0 : p.1.i = 0 ∧ p.1.k = Fin.last (k + 3) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl <;>
              exact ⟨(congrArg (fun x ↦ x.1.i) h3).symm, (congrArg (fun x ↦ x.1.k) h3).symm⟩
          simp only [List.mem_append, L1, L2, List.mem_map] at hp12
          rcases hp12 with ⟨_, ⟨w₁, _, rfl⟩, h1⟩ | ⟨_, ⟨w₂, _, rfl⟩, h2⟩
          · have hk_eq : w₁.t.k.castSucc = Fin.last (k + 3) :=
              (congrArg (fun x ↦ x.1.k) h1).trans hi0.2
            have := congrArg Fin.val hk_eq
            simp only [Fin.val_castSucc, Fin.val_last] at this
            exact (ne_of_lt w₁.t.k.isLt) this
          · have hi_eq : w₂.t.i.succ = 0 :=
              (congrArg (fun x ↦ x.1.i) h2).trans hi0.1
            have := congrArg Fin.val hi_eq
            simp only [Fin.val_succ, Fin.val_zero] at this
            omega
        all_goals simp at hi

private def restrictLeft {n : ℕ} (x : OrdVar (n + 1) → Bool) : OrdVar n → Bool :=
  fun e ↦ x (ordVarCastSucc e)

private def restrictRight {n : ℕ} (x : OrdVar (n + 1) → Bool) : OrdVar n → Bool :=
  fun e ↦ x (ordVarSucc e)

private theorem ordEdgeBool_restrictLeft {n : ℕ} (x : OrdVar (n + 1) → Bool) (u v : Fin n) :
    ordEdgeBool (restrictLeft x) u v = ordEdgeBool x u.castSucc v.castSucc := by
  by_cases h1 : u < v
  · rw [ordEdgeBool_lt _ h1, ordEdgeBool_lt _ (Fin.castSucc_lt_castSucc_iff.2 h1)]; rfl
  · by_cases h2 : v < u
    · rw [ordEdgeBool_gt _ h2, ordEdgeBool_gt _ (Fin.castSucc_lt_castSucc_iff.2 h2)]; rfl
    · have heq : u = v := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
      subst heq; simp [ordEdgeBool_self]

private theorem ordEdgeBool_restrictRight {n : ℕ} (x : OrdVar (n + 1) → Bool) (u v : Fin n) :
    ordEdgeBool (restrictRight x) u v = ordEdgeBool x u.succ v.succ := by
  by_cases h1 : u < v
  · rw [ordEdgeBool_lt _ h1, ordEdgeBool_lt _ (Fin.succ_lt_succ_iff.2 h1)]; rfl
  · by_cases h2 : v < u
    · rw [ordEdgeBool_gt _ h2, ordEdgeBool_gt _ (Fin.succ_lt_succ_iff.2 h2)]; rfl
    · have heq : u = v := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
      subst heq; simp [ordEdgeBool_self]

private theorem satisfies_liftLeftEntry_iff {n : ℕ} (hn : 1 ≤ n) (w : OrdTransEntry n)
    (x : OrdVar (n + 1) → Bool) :
    (liftLeftEntry hn w).monomial.satisfies x ↔
      w.monomial.satisfies (restrictLeft x) ∧ ordEdgeBool x 0 (Fin.last n) = true := by
  rw [OrdTransEntry.satisfies_iff, OrdTransEntry.satisfies_iff]
  have htrans : (ordTransMonomial (n + 1) (liftLeftEntry hn w).t).satisfies x ↔
      (ordTransMonomial n w.t).satisfies (restrictLeft x) := by
    rw [satisfies_ordTransMonomial_iff, satisfies_ordTransMonomial_iff]
    dsimp only [liftLeftEntry, ordTransIndexCastSucc]
    simp only [ordEdgeBool_restrictLeft]
    rfl
  have hr : (liftLeftEntry hn w).r.satisfies x ↔
      w.r.satisfies (restrictLeft x) ∧ ordEdgeBool x 0 (Fin.last n) = true := by
    simp only [liftLeftEntry, BoolMonomial.satisfies_iff, Finset.mem_insert, Finset.mem_image,
      forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    have h0l : ordEdgeBool x 0 (Fin.last n) = x (ordZeroLastVar hn) :=
      ordEdgeBool_lt x (ordZeroLastVar hn).lt
    rw [h0l]
    change ((x (ordZeroLastVar hn) = true ∧ ∀ a ∈ w.r.pos, restrictLeft x a = true) ∧
        ∀ a ∈ w.r.neg, restrictLeft x a = false) ↔ _
    tauto
  rw [htrans, hr]
  tauto

private theorem satisfies_liftRightEntry_iff {n : ℕ} (hn : 1 ≤ n) (w : OrdTransEntry n)
    (x : OrdVar (n + 1) → Bool) :
    (liftRightEntry hn w).monomial.satisfies x ↔
      w.monomial.satisfies (restrictRight x) ∧ ordEdgeBool x (Fin.last n) 0 = true := by
  rw [OrdTransEntry.satisfies_iff, OrdTransEntry.satisfies_iff]
  have htrans : (ordTransMonomial (n + 1) (liftRightEntry hn w).t).satisfies x ↔
      (ordTransMonomial n w.t).satisfies (restrictRight x) := by
    rw [satisfies_ordTransMonomial_iff, satisfies_ordTransMonomial_iff]
    dsimp only [liftRightEntry, ordTransIndexSucc]
    simp only [ordEdgeBool_restrictRight]
    rfl
  have hr : (liftRightEntry hn w).r.satisfies x ↔
      w.r.satisfies (restrictRight x) ∧ ordEdgeBool x (Fin.last n) 0 = true := by
    simp only [liftRightEntry, BoolMonomial.satisfies_iff, Finset.mem_insert, Finset.mem_image,
      forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    have hl0 : ordEdgeBool x (Fin.last n) 0 = !x (ordZeroLastVar hn) :=
      ordEdgeBool_gt x (ordZeroLastVar hn).lt
    rw [hl0]
    change ((∀ a ∈ w.r.pos, restrictRight x a = true) ∧
        (x (ordZeroLastVar hn) = false ∧ ∀ a ∈ w.r.neg, restrictRight x a = false)) ↔ _
    constructor
    · rintro ⟨hp, h0n, hn'⟩
      exact ⟨⟨hp, hn'⟩, by simp [h0n]⟩
    · rintro ⟨⟨hp, hn'⟩, h0n⟩
      exact ⟨hp, by simpa using h0n, hn'⟩
  rw [htrans, hr]
  tauto

private theorem satisfies_starEntry_iff {n : ℕ} (i : Fin (n + 1)) (h0 : (0 : Fin (n + 1)) < i)
    (hlast : i < Fin.last n) (isPos : Bool) (x : OrdVar (n + 1) → Bool) :
    (starEntry i h0 hlast isPos).monomial.satisfies x ↔
      (if isPos then
        ordEdgeBool x 0 i = true ∧ ordEdgeBool x i (Fin.last n) = true ∧
          ordEdgeBool x (Fin.last n) 0 = true
      else
        ordEdgeBool x (Fin.last n) i = true ∧ ordEdgeBool x i 0 = true ∧
          ordEdgeBool x 0 (Fin.last n) = true) ∧
      ∀ j : Fin (n + 1), (0 : Fin (n + 1)) < j → j < Fin.last n → j ≠ i →
        ordEdgeBool x i j = true := by
  rw [OrdTransEntry.satisfies_iff, satisfies_ordTransMonomial_iff]
  dsimp only [starEntry]
  rw [and_comm]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨hp, hn⟩ j hj0 hjlast hji
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rw [ordEdgeBool_gt x hlt]
      have hmem : (⟨j, i, hlt⟩ : OrdVar (n + 1)) ∈
          Finset.univ.filter fun e : OrdVar (n + 1) ↦ e.snd = i ∧ e.fst ≠ 0 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ne_of_gt hj0⟩
      simp [hn _ hmem]
    · rw [ordEdgeBool_lt x hgt]
      have hmem : (⟨i, j, hgt⟩ : OrdVar (n + 1)) ∈
          Finset.univ.filter fun e : OrdVar (n + 1) ↦ e.fst = i ∧ e.snd ≠ Fin.last n :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ne_of_lt hjlast⟩
      exact hp _ hmem
  · intro hall
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rcases (Finset.mem_filter.1 he).2 with ⟨hf, hs⟩
      have hlt : i < e.snd := hf ▸ e.lt
      have := hall e.snd (h0.trans hlt) (lt_of_le_of_ne (Fin.le_last _) hs) (ne_of_gt hlt)
      rw [ordEdgeBool_lt x hlt] at this
      have heq : e = ⟨i, e.snd, hlt⟩ := OrdVar.ext hf rfl
      rw [heq]; exact this
    · rcases (Finset.mem_filter.1 he).2 with ⟨hs, hf⟩
      have hlt : e.fst < i := hs ▸ e.lt
      have := hall e.fst (Fin.pos_iff_ne_zero.2 hf) (hlt.trans hlast) (ne_of_lt hlt)
      rw [ordEdgeBool_gt x hlt] at this
      have hfalse : x ⟨e.fst, i, hlt⟩ = false := by simpa using this
      have heq : e = ⟨e.fst, i, hlt⟩ := OrdVar.ext rfl hs
      rw [heq]; exact hfalse

private theorem list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun a ↦ (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [List.sum_append, ih]

/-- Exact 1-evaluation property for `ORD_n`: on every Boolean assignment `x`, the sum of all `n`
non-minimality axioms plus all weakenings in `ordTransFamily n hn` evaluates to `1`. -/
private theorem ordTransFamily_eval_sum_eq_one (n : ℕ) (hn : 3 ≤ n) (x : OrdVar n → Bool) :
    (∑ i : Fin n, if (ordNonMinMonomial n i).satisfies x then (1 : ℝ) else 0) +
      ((ordTransFamily n hn).map fun w ↦ if w.monomial.satisfies x then (1 : ℝ) else 0).sum =
    1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    match m with
    | 0 | 1 => omega
    | 2 =>
      rw [Fin.sum_univ_three]
      simp only [ordTransFamily, baseEntries3, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, OrdTransEntry.satisfies_iff, BoolMonomial.satisfies_one, true_and,
        satisfies_ordTransMonomial_iff]
      have hmin0 : (ordNonMinMonomial 3 0).satisfies x ↔
          x ⟨0, 1, by decide⟩ = true ∧ x ⟨0, 2, by decide⟩ = true := by
        rw [satisfies_ordNonMinMonomial_iff]
        constructor
        · intro h
          exact ⟨by simpa [ordEdgeBool_lt x (show (0 : Fin 3) < 1 by decide)] using h 1 (by decide),
            by simpa [ordEdgeBool_lt x (show (0 : Fin 3) < 2 by decide)] using h 2 (by decide)⟩
        · rintro ⟨h1, h2⟩ j hj
          fin_cases j
          · exact (hj rfl).elim
          · simpa [ordEdgeBool_lt x (show (0 : Fin 3) < 1 by decide)] using h1
          · simpa [ordEdgeBool_lt x (show (0 : Fin 3) < 2 by decide)] using h2
      have hmin1 : (ordNonMinMonomial 3 1).satisfies x ↔
          x ⟨0, 1, by decide⟩ = false ∧ x ⟨1, 2, by decide⟩ = true := by
        rw [satisfies_ordNonMinMonomial_iff]
        constructor
        · intro h
          exact ⟨by simpa [ordEdgeBool_gt x (show (0 : Fin 3) < 1 by decide)] using h 0 (by decide),
            by simpa [ordEdgeBool_lt x (show (1 : Fin 3) < 2 by decide)] using h 2 (by decide)⟩
        · rintro ⟨h1, h2⟩ j hj
          fin_cases j
          · simp [ordEdgeBool_gt x (show (0 : Fin 3) < 1 by decide), h1]
          · exact (hj rfl).elim
          · simpa [ordEdgeBool_lt x (show (1 : Fin 3) < 2 by decide)] using h2
      have hmin2 : (ordNonMinMonomial 3 2).satisfies x ↔
          x ⟨0, 2, by decide⟩ = false ∧ x ⟨1, 2, by decide⟩ = false := by
        rw [satisfies_ordNonMinMonomial_iff]
        constructor
        · intro h
          exact ⟨by simpa [ordEdgeBool_gt x (show (0 : Fin 3) < 2 by decide)] using h 0 (by decide),
            by simpa [ordEdgeBool_gt x (show (1 : Fin 3) < 2 by decide)] using h 1 (by decide)⟩
        · rintro ⟨h1, h2⟩ j hj
          fin_cases j
          · simp [ordEdgeBool_gt x (show (0 : Fin 3) < 2 by decide), h1]
          · simp [ordEdgeBool_gt x (show (1 : Fin 3) < 2 by decide), h2]
          · exact (hj rfl).elim
      simp only [hmin0, hmin1, hmin2, ordEdgeBool_lt x (show (0 : Fin 3) < 1 by decide),
        ordEdgeBool_lt x (show (1 : Fin 3) < 2 by decide),
        ordEdgeBool_lt x (show (0 : Fin 3) < 2 by decide),
        ordEdgeBool_gt x (show (0 : Fin 3) < 1 by decide),
        ordEdgeBool_gt x (show (1 : Fin 3) < 2 by decide),
        ordEdgeBool_gt x (show (0 : Fin 3) < 2 by decide)]
      cases h1 : x ⟨0, 1, by decide⟩ <;> cases h2 : x ⟨0, 2, by decide⟩ <;>
        cases h3 : x ⟨1, 2, by decide⟩ <;> simp
    | k + 3 =>
      have hk : 3 ≤ k + 3 := by omega
      have hn1 : 1 ≤ k + 3 := by omega
      by_cases hhasMin : ∃ m₀ : Fin (k + 4), IsOrdMin x m₀
      · rcases hhasMin with ⟨m₀, hm₀⟩
        have hnonmin :
            (∑ i : Fin (k + 4), if (ordNonMinMonomial (k + 4) i).satisfies x then (1 : ℝ) else 0) =
            1 := by
          rw [Finset.sum_eq_single m₀]
          · simp [satisfies_ordNonMinMonomial_iff, hm₀]
          · intro i _ hne
            have hnot : ¬ (ordNonMinMonomial (k + 4) i).satisfies x := by
              rw [satisfies_ordNonMinMonomial_iff]
              exact fun hi ↦ hne (isOrdMin_unique hi hm₀)
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have htrans0 :
            ((ordTransFamily (k + 4) (by omega)).map fun w ↦
              if w.monomial.satisfies x then (1 : ℝ) else 0).sum = 0 := by
          refine List.sum_eq_zero fun r hr ↦ ?_
          rcases List.mem_map.1 hr with ⟨w, hw, rfl⟩
          have hnot := not_satisfies_of_isNiceTransitivityWeakening_of_isOrdMin
            (ordTransFamily_all_nice (k + 4) (by omega) w hw) hm₀
          simp [hnot]
        rw [hnonmin, htrans0, add_zero]
      · have hnoMin : ∀ i : Fin (k + 4), ¬ IsOrdMin x i := fun i hi ↦ hhasMin ⟨i, hi⟩
        have hnonmin0 :
            (∑ i : Fin (k + 4), if (ordNonMinMonomial (k + 4) i).satisfies x then (1 : ℝ) else 0) =
            0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp [satisfies_ordNonMinMonomial_iff, hnoMin i]
        rw [hnonmin0, zero_add]
        simp only [ordTransFamily, List.map_append, List.sum_append, List.map_map]
        have hstar_sum :
            ((starEntries (k + 3)).map fun w ↦
                if w.monomial.satisfies x then (1 : ℝ) else 0).sum =
              ∑ i : Fin (k + 4),
                if h0 : (0 : Fin (k + 4)) < i then
                  if hlast : i < Fin.last (k + 3) then
                    (if (starEntry i h0 hlast true).monomial.satisfies x then (1 : ℝ) else 0) +
                    (if (starEntry i h0 hlast false).monomial.satisfies x then (1 : ℝ) else 0)
                  else 0
                else 0 := by
          rw [starEntries, List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h0 : (0 : Fin (k + 4)) < i
          · by_cases hlast : i < Fin.last (k + 3)
            · simp [h0, hlast]
            · simp [h0, hlast]
          · simp [h0]
        rw [hstar_sum]
        cases h0n : ordEdgeBool x 0 (Fin.last (k + 3))
        · have hn0 : ordEdgeBool x (Fin.last (k + 3)) 0 = true := by
            rw [ordEdgeBool_antisymm x (show (0 : Fin (k + 4)) ≠ Fin.last (k + 3) by
              simp [Fin.ext_iff]), h0n]
            rfl
          have hleft0 :
              ((ordTransFamily (k + 3) hk).map
                ((fun w : OrdTransEntry (k + 4) ↦ if w.monomial.satisfies x then (1 : ℝ) else 0) ∘
                  liftLeftEntry hn1)).sum = 0 := by
            refine List.sum_eq_zero fun r hr ↦ ?_
            rcases List.mem_map.1 hr with ⟨w, _, rfl⟩
            simp [Function.comp, satisfies_liftLeftEntry_iff, h0n]
          have hright_eq :
              ((ordTransFamily (k + 3) hk).map
                ((fun w : OrdTransEntry (k + 4) ↦ if w.monomial.satisfies x then (1 : ℝ) else 0) ∘
                  liftRightEntry hn1)).sum =
              ((ordTransFamily (k + 3) hk).map fun w ↦
                if w.monomial.satisfies (restrictRight x) then (1 : ℝ) else 0).sum := by
            congr 1
            refine List.map_congr_left fun w _ ↦ ?_
            simp [Function.comp, satisfies_liftRightEntry_iff, hn0]
          rw [hleft0, zero_add, hright_eq]
          have hstar_eq :
              (∑ i : Fin (k + 4),
                if h0 : (0 : Fin (k + 4)) < i then
                  if hlast : i < Fin.last (k + 3) then
                    (if (starEntry i h0 hlast true).monomial.satisfies x then (1 : ℝ) else 0) +
                    (if (starEntry i h0 hlast false).monomial.satisfies x then (1 : ℝ) else 0)
                  else 0
                else 0) =
              ∑ j : Fin (k + 3),
                if (ordNonMinMonomial (k + 3) j).satisfies (restrictRight x) then (1 : ℝ)
                  else 0 := by
            rw [Fin.sum_univ_succ]
            simp only [lt_irrefl, ↓reduceDIte, zero_add]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hj0 : (0 : Fin (k + 4)) < j.succ := Fin.succ_pos j
            simp only [hj0, ↓reduceDIte]
            by_cases hjlast : j.succ < Fin.last (k + 3)
            · simp only [hjlast, ↓reduceDIte]
              have hfalse0 : ¬ (starEntry j.succ hj0 hjlast false).monomial.satisfies x := by
                rw [satisfies_starEntry_iff]; simp [h0n]
              simp only [hfalse0, ↓reduceIte, add_zero]
              have hiff : (starEntry j.succ hj0 hjlast true).monomial.satisfies x ↔
                  (ordNonMinMonomial (k + 3) j).satisfies (restrictRight x) := by
                rw [satisfies_ordNonMinMonomial_iff, satisfies_starEntry_iff]
                simp only [↓reduceIte, hn0, and_true]
                constructor
                · rintro ⟨⟨_, hjl⟩, hall⟩ u huj
                  rw [ordEdgeBool_restrictRight]
                  by_cases hul : u.succ = Fin.last (k + 3)
                  · rw [hul]; exact hjl
                  · exact hall u.succ (Fin.succ_pos u)
                      (lt_of_le_of_ne (Fin.le_last _) hul) (fun h ↦ huj (Fin.succ_injective _ h))
                · intro hminR
                  have hjl : ordEdgeBool x j.succ (Fin.last (k + 3)) = true := by
                    have hlast_eq : (⟨k + 2, by omega⟩ : Fin (k + 3)).succ = Fin.last (k + 3) := by
                      ext; simp
                    have hne : (⟨k + 2, by omega⟩ : Fin (k + 3)) ≠ j := by
                      intro h
                      have := congrArg Fin.succ h
                      rw [hlast_eq] at this
                      exact ne_of_lt hjlast this.symm
                    rw [← hlast_eq, ← ordEdgeBool_restrictRight]
                    exact hminR _ hne
                  have h0j : ordEdgeBool x 0 j.succ = true := by
                    by_contra hnot
                    have hfalse : ordEdgeBool x 0 j.succ = false := Bool.eq_false_iff.2 hnot
                    have hj0' : ordEdgeBool x j.succ 0 = true := by
                      rw [ordEdgeBool_antisymm x (ne_of_lt hj0), hfalse]; rfl
                    refine hnoMin j.succ fun u ↦
                      Fin.cases (fun _ ↦ hj0') (fun u' hu ↦ ?_) u
                    rw [← ordEdgeBool_restrictRight]
                    exact hminR u' (fun h ↦ hu (congrArg Fin.succ h))
                  refine ⟨⟨h0j, hjl⟩, fun u hu0 hulast huj ↦ ?_⟩
                  obtain ⟨u', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt hu0)
                  rw [← ordEdgeBool_restrictRight]
                  exact hminR u' (fun h ↦ huj (congrArg Fin.succ h))
              simp [hiff]
            · simp only [hjlast, ↓reduceDIte]
              have hjeq : j.succ = Fin.last (k + 3) :=
                le_antisymm (Fin.le_last _) (le_of_not_gt hjlast)
              have hnotMinR : ¬ (ordNonMinMonomial (k + 3) j).satisfies (restrictRight x) := by
                rw [satisfies_ordNonMinMonomial_iff]
                intro hminR
                refine hnoMin (Fin.last (k + 3)) fun u ↦
                  Fin.cases (fun _ ↦ hn0) (fun u' hu ↦ ?_) u
                rw [← hjeq, ← ordEdgeBool_restrictRight]
                exact hminR u' (fun h ↦ hu (hjeq ▸ congrArg Fin.succ h))
              simp [hnotMinR]
          rw [hstar_eq, add_comm]
          exact ih hk (restrictRight x)
        · have hn0 : ordEdgeBool x (Fin.last (k + 3)) 0 = false := by
            rw [ordEdgeBool_antisymm x (show (0 : Fin (k + 4)) ≠ Fin.last (k + 3) by
              simp [Fin.ext_iff]), h0n]
            rfl
          have hright0 :
              ((ordTransFamily (k + 3) hk).map
                ((fun w : OrdTransEntry (k + 4) ↦ if w.monomial.satisfies x then (1 : ℝ) else 0) ∘
                  liftRightEntry hn1)).sum = 0 := by
            refine List.sum_eq_zero fun r hr ↦ ?_
            rcases List.mem_map.1 hr with ⟨w, _, rfl⟩
            simp [Function.comp, satisfies_liftRightEntry_iff, hn0]
          have hleft_eq :
              ((ordTransFamily (k + 3) hk).map
                ((fun w : OrdTransEntry (k + 4) ↦ if w.monomial.satisfies x then (1 : ℝ) else 0) ∘
                  liftLeftEntry hn1)).sum =
              ((ordTransFamily (k + 3) hk).map fun w ↦
                if w.monomial.satisfies (restrictLeft x) then (1 : ℝ) else 0).sum := by
            congr 1
            refine List.map_congr_left fun w _ ↦ ?_
            simp [Function.comp, satisfies_liftLeftEntry_iff, h0n]
          rw [hright0, add_zero, hleft_eq]
          have hstar_eq :
              (∑ i : Fin (k + 4),
                if h0 : (0 : Fin (k + 4)) < i then
                  if hlast : i < Fin.last (k + 3) then
                    (if (starEntry i h0 hlast true).monomial.satisfies x then (1 : ℝ) else 0) +
                    (if (starEntry i h0 hlast false).monomial.satisfies x then (1 : ℝ) else 0)
                  else 0
                else 0) =
              ∑ j : Fin (k + 3),
                if (ordNonMinMonomial (k + 3) j).satisfies (restrictLeft x) then (1 : ℝ)
                  else 0 := by
            rw [Fin.sum_univ_castSucc]
            have hlast_term :
                (if h0 : (0 : Fin (k + 4)) < Fin.last (k + 3) then
                  if hlast : Fin.last (k + 3) < Fin.last (k + 3) then
                    (if (starEntry (Fin.last (k + 3)) h0 hlast true).monomial.satisfies x then
                      (1 : ℝ) else 0) +
                    (if (starEntry (Fin.last (k + 3)) h0 hlast false).monomial.satisfies x then
                      (1 : ℝ) else 0)
                  else 0
                else 0) = 0 := by
              simp
            rw [hlast_term, add_zero]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hjlast : j.castSucc < Fin.last (k + 3) := Fin.castSucc_lt_last j
            by_cases hj0 : (0 : Fin (k + 4)) < j.castSucc
            · simp only [hj0, hjlast, ↓reduceDIte]
              have htrue0 : ¬ (starEntry j.castSucc hj0 hjlast true).monomial.satisfies x := by
                rw [satisfies_starEntry_iff]; simp [hn0]
              simp only [htrue0, ↓reduceIte, zero_add]
              have hiff : (starEntry j.castSucc hj0 hjlast false).monomial.satisfies x ↔
                  (ordNonMinMonomial (k + 3) j).satisfies (restrictLeft x) := by
                rw [satisfies_ordNonMinMonomial_iff, satisfies_starEntry_iff]
                simp only [Bool.false_eq_true, ↓reduceIte, h0n, and_true]
                constructor
                · rintro ⟨⟨_, hj0'⟩, hall⟩ u huj
                  rw [ordEdgeBool_restrictLeft]
                  by_cases hu0 : u.castSucc = 0
                  · rw [hu0]; exact hj0'
                  · exact hall u.castSucc (Fin.pos_iff_ne_zero.2 hu0) (Fin.castSucc_lt_last u)
                      (fun h ↦ huj (Fin.castSucc_injective _ h))
                · intro hminL
                  have hj0' : ordEdgeBool x j.castSucc 0 = true := by
                    have h0_eq : (0 : Fin (k + 3)).castSucc = 0 := rfl
                    have hne : (0 : Fin (k + 3)) ≠ j := by
                      intro h
                      have := congrArg Fin.castSucc h
                      rw [h0_eq] at this
                      exact ne_of_lt hj0 this
                    rw [← h0_eq, ← ordEdgeBool_restrictLeft]
                    exact hminL _ hne
                  have hlj : ordEdgeBool x (Fin.last (k + 3)) j.castSucc = true := by
                    by_contra hnot
                    have hfalse : ordEdgeBool x (Fin.last (k + 3)) j.castSucc = false :=
                      Bool.eq_false_iff.2 hnot
                    have hjl' : ordEdgeBool x j.castSucc (Fin.last (k + 3)) = true := by
                      rw [ordEdgeBool_antisymm x (ne_of_gt hjlast), hfalse]; rfl
                    refine hnoMin j.castSucc fun u ↦
                      Fin.lastCases (fun _ ↦ hjl') (fun u' hu ↦ ?_) u
                    rw [← ordEdgeBool_restrictLeft]
                    exact hminL u' (fun h ↦ hu (congrArg Fin.castSucc h))
                  refine ⟨⟨hlj, hj0'⟩, fun u hu0 hulast huj ↦ ?_⟩
                  obtain ⟨u', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hulast)
                  rw [← ordEdgeBool_restrictLeft]
                  exact hminL u' (fun h ↦ huj (congrArg Fin.castSucc h))
              simp [hiff]
            · simp only [hj0, ↓reduceDIte]
              have hjeq : j.castSucc = 0 := le_antisymm (le_of_not_gt hj0) (Fin.zero_le _)
              have hnotMinL : ¬ (ordNonMinMonomial (k + 3) j).satisfies (restrictLeft x) := by
                rw [satisfies_ordNonMinMonomial_iff]
                intro hminL
                refine hnoMin 0 fun u ↦
                  Fin.lastCases (fun _ ↦ h0n) (fun u' hu ↦ ?_) u
                rw [← hjeq, ← ordEdgeBool_restrictLeft]
                exact hminL u' (fun h ↦ hu (hjeq ▸ congrArg Fin.castSucc h))
              simp [hnotMinL]
          rw [hstar_eq, add_comm]
          exact ih hk (restrictLeft x)

private theorem sum_partition_ordTrans {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : OrdTransEntry n → M) (L : List (OrdTransEntry n)) :
    (∑ t ∈ (ordTransIndexList n).toFinset, ((L.filter fun w ↦ w.t = t).map f).sum) =
      (L.map f).sum := by
  classical
  induction L with
  | nil => simp
  | cons w tl ihL =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have hpoint (t : OrdTransIndex n) :
        ((if decide (w.t = t) then w :: tl.filter fun w' ↦ w'.t = t
          else tl.filter fun w' ↦ w'.t = t).map f).sum =
        (if w.t = t then f w else 0) + ((tl.filter fun w' ↦ w'.t = t).map f).sum := by
      by_cases hwt : w.t = t <;> simp [hwt]
    simp_rw [hpoint, Finset.sum_add_distrib, ihL]
    congr 1
    rw [Finset.sum_eq_single w.t]
    · simp
    · intro t _ hne; simp [Ne.symm hne]
    · intro hnot; exact (hnot (List.mem_toFinset.2 (mem_ordTransIndexList w.t))).elim

/-- **Theorem 32**: For every `n ≥ 3`, there is a unary Nullstellensatz proof `P` of `ORD_n`
satisfying all four structural properties of Theorem 32:
1. `P.unarySize = 2 ^ n - n` and total monomial count `= 2 ^ n - n` (hence
   `P.toNSProof.totalCoeffSize ≤ 2 ^ n - n` and `P.toNSProof.monomialSize ≤ 2 ^ n - n`),
2. every coefficient `P.c k r` is `0` or `1`,
3. every non-minimality axiom has multiplier `1` (`c_A = 1`, `c_W = 0` on strict weakenings), and
4. every nonzero transitivity weakening is a nice transitivity weakening (Definition 31). -/
theorem theorem32_ord_upper_bound {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : UnaryNSProof (OrdVar n) (ordAxioms n),
      P.unarySize = 2 ^ n - n ∧
      (∑ k, (P.c k).support.card) = 2 ^ n - n ∧
      (∀ k r, P.c k r = 0 ∨ P.c k r = 1) ∧
      (∀ i : Fin n, P.c (ordNonMinIdx n i) = Finsupp.single BoolMonomial.one 1) ∧
      (∀ (t : OrdTransIndex n) (r : BoolMonomial (OrdVar n)),
        P.c (ordTransIdx n t) r ≠ 0 →
          ∃ (h1 : Disjoint r.pos (ordTransMonomial n t).neg)
            (h2 : Disjoint (ordTransMonomial n t).pos r.neg),
            IsNiceTransitivityWeakening n t (r.mulCompatible (ordTransMonomial n t) h1 h2)) := by
  classical
  let fam := ordTransFamily n hn
  let c : Fin (ordAxiomList n).length → BoolMonomial (OrdVar n) →₀ ℤ := fun k ↦
    if k.val < n then
      Finsupp.single BoolMonomial.one 1
    else
      ((fam.filter fun w ↦ ordTransIdx n w.t = k).map fun w ↦ Finsupp.single w.r (1 : ℤ)).sum
  have hc_nonmin (i : Fin n) : c (ordNonMinIdx n i) = Finsupp.single BoolMonomial.one 1 := by
    have hlt : (ordNonMinIdx n i).val < n := by rw [ordNonMinIdx_val]; exact i.isLt
    simp [c, hlt]
  have hc_trans (t : OrdTransIndex n) :
      c (ordTransIdx n t) =
        ((fam.filter fun w ↦ w.t = t).map fun w ↦ Finsupp.single w.r (1 : ℤ)).sum := by
    have hnot : ¬ (ordTransIdx n t).val < n := not_lt_of_ge (ordTransIdx_val_ge n t)
    simp only [c, hnot, ↓reduceIte]
    congr 2
    refine List.filter_congr fun w _ ↦ ?_
    simp [(ordTransIdx_injective n).eq_iff]
  have hfilter_nodup (t : OrdTransIndex n) :
      ((fam.filter fun w ↦ w.t = t).map fun w ↦ w.r).Nodup := by
    have hkey := ordTransFamily_nodup_key n hn
    have hfilt : ∀ L : List (OrdTransEntry n),
        (L.filter fun w ↦ w.t = t).map (fun w ↦ (w.t, w.r)) =
          (L.map fun w ↦ (w.t, w.r)).filter fun p ↦ p.1 = t := by
      intro L
      induction L with
      | nil => rfl
      | cons w tl ihL => by_cases h : w.t = t <;> simp [h, ihL]
    have hsub : ((fam.filter fun w ↦ w.t = t).map fun w ↦ (w.t, w.r)).Nodup := by
      rw [hfilt fam]
      exact hkey.filter _
    have hmap : ((fam.filter fun w ↦ w.t = t).map fun w ↦ (w.t, w.r)) =
        ((fam.filter fun w ↦ w.t = t).map fun w ↦ w.r).map (fun r ↦ (t, r)) := by
      rw [List.map_map]
      refine List.map_congr_left fun w hw ↦ ?_
      have hwt : w.t = t := of_decide_eq_true (List.mem_filter.1 hw).2
      simp [hwt]
    rw [hmap] at hsub
    exact List.Nodup.of_map _ hsub
  have hsum_single_apply : ∀ (L : List (BoolMonomial (OrdVar n))), L.Nodup →
      ∀ r : BoolMonomial (OrdVar n),
        ((L.map fun m ↦ Finsupp.single m (1 : ℤ)).sum) r = if r ∈ L then 1 else 0 := by
    intro L hnd r
    induction L with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ih hnd.2,
        List.mem_cons]
      by_cases h : a = r
      · subst h; simp [hnd.1]
      · simp [h, Ne.symm h]
  have hc_trans_apply (t : OrdTransIndex n) (r : BoolMonomial (OrdVar n)) :
      c (ordTransIdx n t) r =
        if r ∈ (fam.filter fun w ↦ w.t = t).map (fun w ↦ w.r) then 1 else 0 := by
    rw [hc_trans t]
    have hrewrite :
        ((fam.filter fun w ↦ w.t = t).map fun w ↦ Finsupp.single w.r (1 : ℤ)) =
          (((fam.filter fun w ↦ w.t = t).map fun w ↦ w.r).map fun m ↦
            Finsupp.single m (1 : ℤ)) := by
      rw [List.map_map]; rfl
    rw [hrewrite]
    exact hsum_single_apply _ (hfilter_nodup t) r
  have hsum_split : ∀ {M : Type} [AddCommMonoid M] (f : Fin (ordAxiomList n).length → M),
      (∑ k, f k) = (∑ i : Fin n, f (ordNonMinIdx n i)) +
        ∑ t ∈ (ordTransIndexList n).toFinset, f (ordTransIdx n t) := by
    intro M _ f
    let s1 : Finset (Fin (ordAxiomList n).length) := Finset.univ.image (ordNonMinIdx n)
    let s2 : Finset (Fin (ordAxiomList n).length) :=
      (ordTransIndexList n).toFinset.image (ordTransIdx n)
    have hdisj : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rcases Finset.mem_image.1 hk1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 hk2 with ⟨t, _, h⟩
      exact ordNonMinIdx_ne_ordTransIdx n i t h.symm
    have huniv : Finset.univ = s1 ∪ s2 := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_union, s1, s2, Finset.mem_image, List.mem_toFinset,
        true_and, true_iff]
      rcases ordAxiomIdx_dichotomy k with ⟨i, rfl⟩ | ⟨t, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨t, mem_ordTransIndexList t, rfl⟩
    rw [huniv, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ ordNonMinIdx_injective n h),
      Finset.sum_image (fun a _ b _ h ↦ ordTransIdx_injective n h)]
  have heval : ∀ x : OrdVar n → Bool,
      eval (Literal.toPolyAssignment ℝ x)
        (∑ k, ordAxioms n k * ((c k).sum fun r a ↦ C (a : ℝ) * r.toPoly ℝ)) = 1 := by
    intro x
    rw [map_sum]
    have hsplit :
        (∑ k : Fin (ordAxiomList n).length,
          eval (Literal.toPolyAssignment ℝ x)
            (ordAxioms n k * ((c k).sum fun r a ↦ C (a : ℝ) * r.toPoly ℝ))) =
        (∑ i : Fin n, if (ordNonMinMonomial n i).satisfies x then (1 : ℝ) else 0) +
        (∑ t ∈ (ordTransIndexList n).toFinset,
          eval (Literal.toPolyAssignment ℝ x)
            (ordTransAxiom n t *
              ((c (ordTransIdx n t)).sum fun r a ↦ C (a : ℝ) * r.toPoly ℝ))) := by
      rw [hsum_split]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ordAxioms_ordNonMinIdx, hc_nonmin i, ordNonMinAxiom_eq_toPoly,
          Finsupp.sum_single_index (by simp)]
        simp [BoolMonomial.eval_toPoly]
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [ordAxioms_ordTransIdx]
    rw [hsplit]
    have htrans_eval :
        (∑ t ∈ (ordTransIndexList n).toFinset,
          eval (Literal.toPolyAssignment ℝ x)
            (ordTransAxiom n t *
              ((c (ordTransIdx n t)).sum fun r a ↦ C (a : ℝ) * r.toPoly ℝ))) =
        (fam.map fun w ↦ if w.monomial.satisfies x then (1 : ℝ) else 0).sum := by
      have hterm (t : OrdTransIndex n) :
          eval (Literal.toPolyAssignment ℝ x)
              (ordTransAxiom n t *
                ((c (ordTransIdx n t)).sum fun r a ↦ C (a : ℝ) * r.toPoly ℝ)) =
            ((fam.filter fun w ↦ w.t = t).map fun w ↦
              if w.monomial.satisfies x then (1 : ℝ) else 0).sum := by
        rw [map_mul, eval_ordTransAxiom, Finsupp.sum, map_sum, Finset.mul_sum]
        have hsupp : (c (ordTransIdx n t)).support =
            ((fam.filter fun w ↦ w.t = t).map fun w ↦ w.r).toFinset := by
          ext r
          simp only [Finsupp.mem_support_iff, hc_trans_apply t r, List.mem_toFinset]
          by_cases h : r ∈ (fam.filter fun w ↦ w.t = t).map (fun w ↦ w.r) <;> simp [h]
        rw [hsupp]
        have hsum_eq :
            ∑ r ∈ ((fam.filter fun w ↦ w.t = t).map fun w ↦ w.r).toFinset,
                (if (ordTransMonomial n t).satisfies x then (1 : ℝ) else 0) *
                  eval (Literal.toPolyAssignment ℝ x)
                    (C (c (ordTransIdx n t) r : ℝ) * r.toPoly ℝ) =
              ∑ r ∈ ((fam.filter fun w ↦ w.t = t).map fun w ↦ w.r).toFinset,
                (if r.satisfies x ∧ (ordTransMonomial n t).satisfies x then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hmem := List.mem_toFinset.1 hr
          simp only [hc_trans_apply t r, hmem, ↓reduceIte, Int.cast_one, map_mul, eval_C, one_mul,
            BoolMonomial.eval_toPoly]
          by_cases h1 : r.satisfies x <;> by_cases h2 : (ordTransMonomial n t).satisfies x <;>
            simp [h1, h2]
        rw [hsum_eq, List.sum_toFinset _ (hfilter_nodup t), List.map_map]
        congr 1
        refine List.map_congr_left fun w hw ↦ ?_
        have hwt : w.t = t := of_decide_eq_true (List.mem_filter.1 hw).2
        simp only [Function.comp, OrdTransEntry.satisfies_iff, hwt]
      simp_rw [hterm]
      exact sum_partition_ordTrans (fun w ↦ if w.monomial.satisfies x then (1 : ℝ) else 0) fam
    rw [htrans_eval]
    exact ordTransFamily_eval_sum_eq_one n hn x
  obtain ⟨P, hPc⟩ := exists_unaryNSProof_of_eval_eq_one c heval
  have hcard_eq : ∀ k : Fin (ordAxiomList n).length,
      ((c k).sum fun _ a ↦ a.natAbs) = (c k).support.card := by
    intro k
    rw [Finsupp.sum]
    calc
      ∑ r ∈ (c k).support, (c k r).natAbs = ∑ _ ∈ (c k).support, 1 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hne : c k r ≠ 0 := Finsupp.mem_support_iff.1 hr
        rcases ordAxiomIdx_dichotomy k with ⟨i, rfl⟩ | ⟨t, rfl⟩
        · rw [hc_nonmin i] at hne ⊢
          have hr1 : r = BoolMonomial.one := by
            by_contra h
            exact hne (by simp [Ne.symm h])
          subst hr1; simp
        · rw [hc_trans_apply t r] at hne ⊢
          split_ifs at hne ⊢
          · rfl
          · exact (hne rfl).elim
      _ = (c k).support.card := by simp
  have htot_card : (∑ k, (c k).support.card) = 2 ^ n - n := by
    rw [hsum_split]
    have h1 : (∑ i : Fin n, (c (ordNonMinIdx n i)).support.card) = n := by
      have : ∀ i : Fin n, (c (ordNonMinIdx n i)).support.card = 1 := fun i ↦ by
        rw [hc_nonmin i]; simp
      simp [this]
    have h2 : (∑ t ∈ (ordTransIndexList n).toFinset, (c (ordTransIdx n t)).support.card) =
        fam.length := by
      have hterm (t : OrdTransIndex n) :
          (c (ordTransIdx n t)).support.card = (fam.filter fun w ↦ w.t = t).length := by
        have hsupp : (c (ordTransIdx n t)).support =
            ((fam.filter fun w ↦ w.t = t).map fun w ↦ w.r).toFinset := by
          ext r
          simp only [Finsupp.mem_support_iff, hc_trans_apply t r, List.mem_toFinset]
          by_cases h : r ∈ (fam.filter fun w ↦ w.t = t).map (fun w ↦ w.r) <;> simp [h]
        rw [hsupp, List.toFinset_card_of_nodup (hfilter_nodup t), List.length_map]
      simp_rw [hterm]
      have hlen_eq : ∀ L : List (OrdTransEntry n), (L.map fun _ ↦ (1 : ℕ)).sum = L.length := by
        intro L; simp
      simpa [hlen_eq] using sum_partition_ordTrans (fun _ : OrdTransEntry n ↦ (1 : ℕ)) fam
    have hpow : 2 * n ≤ 2 ^ n := by
      have aux : ∀ m : ℕ, 3 ≤ m → 2 * m ≤ 2 ^ m := by
        intro m
        induction m with
        | zero => omega
        | succ m ihm =>
          intro hm
          by_cases h3 : 3 ≤ m
          · have hih := ihm h3
            rw [pow_succ, mul_comm]
            omega
          · have hm2 : m = 2 := by omega
            subst hm2; decide
      exact aux n hn
    rw [h1, h2, show fam.length = 2 ^ n - 2 * n from ordTransFamily_length n hn]
    omega
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · rw [UnaryNSProof.unarySize_eq_sum, hPc]
    simp_rw [hcard_eq]
    exact htot_card
  · rw [hPc]; exact htot_card
  · intro k r
    rw [hPc]
    rcases ordAxiomIdx_dichotomy k with ⟨i, rfl⟩ | ⟨t, rfl⟩
    · rw [hc_nonmin i, Finsupp.single_apply]
      split_ifs <;> simp
    · rw [hc_trans_apply t r]
      split_ifs <;> simp
  · intro i
    rw [hPc]; exact hc_nonmin i
  · intro t r hr
    rw [hPc, hc_trans_apply t r] at hr
    have hmem : r ∈ (fam.filter fun w ↦ w.t = t).map (fun w ↦ w.r) := by
      by_contra hnot
      exact hr (by simp [hnot])
    rcases List.mem_map.1 hmem with ⟨w, hw, rfl⟩
    have hwfam : w ∈ fam := (List.mem_filter.1 hw).1
    have hwt : w.t = t := of_decide_eq_true (List.mem_filter.1 hw).2
    subst hwt
    exact ⟨w.disjPosNeg, w.disjNegPos, ordTransFamily_all_nice n hn w hwfam⟩

end Papers.lipics_icalp_2024_117
