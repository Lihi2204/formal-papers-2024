module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.PolyTimeHungarian
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polynomial-Time Certificate for Hungarian Dual Solver (`hungarianDualList_polyTime`)

Proves `Turing.MultiTapeTM.ComputableInPolyTime` for the executable list-encoded Hungarian dual
potential solver `hungarianDualList` defined and proved sound in `PolyTimeHungarian.lean`, using
the bounded-potential invariants `HgOuterBound` and `HgStepInv` from `CslibFrontier`.
-/

public section

namespace Papers.arxiv_2409_16173

open Cslib.Algorithms.Lean.MaxFlow
open Turing.MultiTapeTM

section HungarianPolyTime

private lemma getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma getD_of_ge {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private theorem encList_bool_len_le (l : List Bool) :
    (encList encBool l).length ≤ 3 * l.length := by
  have := length_encList_le encBool l (b := 1) (fun _ _ => le_refl 1)
  omega

private theorem hg_fst {γ α β : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {eB : β ↪ List Bool} {f : γ → α × β}
    (hf : ComputableInPolyTime f eI (encPair eA eB)) :
    ComputableInPolyTime (fun x => (f x).1) eI eA :=
  (ComputableInPolyTime.fst eA eB).comp hf

private theorem hg_snd {γ α β : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {eB : β ↪ List Bool} {f : γ → α × β}
    (hf : ComputableInPolyTime f eI (encPair eA eB)) :
    ComputableInPolyTime (fun x => (f x).2) eI eB :=
  (ComputableInPolyTime.snd eA eB).comp hf

private theorem hg_range {γ : Type} {eI : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f eI encUnary) :
    ComputableInPolyTime (fun x => List.range (f x)) eI (encList encUnary) :=
  ComputableInPolyTime.range.comp hf

private theorem hg_and {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x && g x) encIn encBool :=
  ComputableInPolyTime.bool_and.comp (hf.prod hg)

private theorem hg_ite {γ β : Type} {encIn : γ ↪ List Bool} {encB : β ↪ List Bool}
    {c : γ → Bool} {t f : γ → β}
    (hc : ComputableInPolyTime c encIn encBool)
    (ht : ComputableInPolyTime t encIn encB)
    (hf : ComputableInPolyTime f encIn encB) :
    ComputableInPolyTime (fun x => if c x then t x else f x) encIn encB :=
  ComputableInPolyTime.ite (encC := encBool) hc ht hf

private theorem hg_intLt {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin) (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x => decide (f x < g x)) encIn encBool :=
  ComputableInPolyTime.intBin_lt.comp (hf.prod hg)

private theorem hg_intLe {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin) (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) encIn encBool :=
  ComputableInPolyTime.intBin_le.comp (hf.prod hg)

private theorem hg_intAdd {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin) (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x => f x + g x) encIn encIntBin :=
  ComputableInPolyTime.intBin_add.comp (hf.prod hg)

private theorem hg_intSub {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin) (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x => f x - g x) encIn encIntBin :=
  ComputableInPolyTime.intBin_sub.comp (hf.prod hg)

private theorem hg_intNeg {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin) :
    ComputableInPolyTime (fun x => -f x) encIn encIntBin :=
  ComputableInPolyTime.intBin_neg.comp hf

private theorem hg_intMul {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin) (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x => f x * g x) encIn encIntBin :=
  ComputableInPolyTime.intBin_mul.comp (hf.prod hg)

private theorem hg_unaryLt {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x < g x)) encIn encBool :=
  ComputableInPolyTime.unary_lt.comp (hf.prod hg)

private theorem hg_unaryLe {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) encIn encBool :=
  ComputableInPolyTime.unary_le.comp (hf.prod hg)

private theorem hg_getD {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} {idx : γ → ℕ} (d : α)
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) d) encIn encA :=
  ComputableInPolyTime.listGetDWithInput hl hi d

private theorem hg_matGet {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {C : γ → List ℤ} {u v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hC : ComputableInPolyTime C encIn (encList encIntBin))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => matGet (n x) (C x) (u x) (v x)) encIn encIntBin := by
  simp_rw [matGet_eq]
  exact hg_getD (0 : ℤ) hC (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' hu hn) hv)

private theorem hg_red {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {C y z : γ → List ℤ} {u v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hC : ComputableInPolyTime C encIn (encList encIntBin))
    (hy : ComputableInPolyTime y encIn (encList encIntBin))
    (hz : ComputableInPolyTime z encIn (encList encIntBin))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => hgRedList (n x) (C x) (y x) (z x) (u x) (v x))
      encIn encIntBin := by
  simp_rw [hgRedList_eq]
  exact hg_intSub (hg_intSub (hg_matGet hn hC hu hv) (hg_getD 0 hy hu)) (hg_getD 0 hz hv)

private theorem maxAbsStep_polyTime :
    ComputableInPolyTime (fun p : ℤ × ℤ => maxAbsStep p.1 p.2)
      (encPair encIntBin encIntBin) encIntBin := by
  simp_rw [maxAbsStep_eq]
  have haz : ComputableInPolyTime (fun p : ℤ × ℤ => if decide (p.2 < 0) then -p.2 else p.2)
      (encPair encIntBin encIntBin) encIntBin :=
    hg_ite (hg_intLt (by polytime) (.const 0)) (hg_intNeg (by polytime)) (by polytime)
  exact hg_ite (hg_intLt (by polytime) haz) haz (by polytime)

private theorem maxAbsList_polyTime :
    ComputableInPolyTime maxAbsList (encList encIntBin) encIntBin := by
  rw [funext maxAbsList_eq]
  refine ComputableInPolyTime.foldl' (encA := encIntBin) (encB := encIntBin)
    (encL := encList encIntBin) (list := fun cost => cost) (init := fun _ => (0 : ℤ))
    (step := maxAbsStep) .id' (.const 0) maxAbsStep_polyTime
    (B := fun cost => (encList encIntBin cost).length + 2)
    (PolyBounded.self.add (.const 2)) ?_
  intro cost i _
  have hmem := maxAbsList_mem_or_zero (cost.take i)
  rw [maxAbsList_eq] at hmem
  rcases hmem with h0 | ⟨z, hz, hval⟩
  · rw [h0, encIntBin_zero]; simp
  · rw [hval, length_encIntBin, Int.natAbs_abs]
    have hz_in : z ∈ cost := List.mem_of_mem_take hz
    have hle := SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encList encIntBin)
      cost z hz_in
    rw [length_encIntBin] at hle
    omega

private theorem shiftCostList_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List ℤ) × ℤ => shiftCostList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encIntBin)) encIntBin) (encList encIntBin) := by
  simp_rw [shiftCostList_eq]
  refine ComputableInPolyTime.mapWithInput (by polytime) ?_
  exact hg_intAdd (hg_getD 0 (by polytime) (by polytime)) (by polytime)

private theorem hgRowMinList_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List ℤ) × ℕ => hgRowMinList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encIntBin)) encUnary) encIntBin := by
  simp_rw [hgRowMinList_eq_foldl]
  let encStep := encPair (encPair (encPair (encPair encUnary (encList encIntBin)) encUnary)
    encIntBin) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × List ℤ) × ℕ) × ℤ) × ℕ =>
        let cv := matGet q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2
        if decide (cv < q.1.2) then cv else q.1.2)
      encStep encIntBin := by
    have hcv : ComputableInPolyTime
        (fun q : (((ℕ × List ℤ) × ℕ) × ℤ) × ℕ => matGet q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2)
        encStep encIntBin :=
      hg_matGet (by polytime) (by polytime) (by polytime) (by polytime)
    exact hg_ite (hg_intLt hcv (by polytime)) hcv (by polytime)
  have hmem_fold : ∀ (C : List ℤ) (n u : ℕ) (l : List ℕ) (acc : ℤ),
      (acc = 0 ∨ acc ∈ C) →
      let res := l.foldl (fun a v =>
        let cv := matGet n C u v
        if decide (cv < a) then cv else a) acc
      res = 0 ∨ res ∈ C := by
    intro C n u l
    induction l with
    | nil => intro acc h; exact h
    | cons v l ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · rw [matGet_eq]
        by_cases hlt : u * n + v < C.length
        · rw [getD_of_lt _ _ hlt]; exact Or.inr (List.getElem_mem hlt)
        · rw [getD_of_ge _ _ (not_lt.mp hlt)]; exact Or.inl rfl
      · exact h
  let encIn := encPair (encPair encUnary (encList encIntBin)) encUnary
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encIntBin)
    (encL := encList encUnary) (encP := encIn) (par := fun p => p)
    (list := fun p => List.range p.1.1) (init := fun p => matGet p.1.1 p.1.2 p.2 p.2)
    (step := fun p a v =>
      let cv := matGet p.1.1 p.1.2 p.2 v
      if decide (cv < a) then cv else a)
    .id' (by polytime) (hg_matGet (by polytime) (by polytime) (by polytime) (by polytime)) hstep
    (B := fun p => (encIn p).length + 2) (PolyBounded.self.add (.const 2)) ?_
  intro p i _
  have hinit_mem : matGet p.1.1 p.1.2 p.2 p.2 = 0 ∨ matGet p.1.1 p.1.2 p.2 p.2 ∈ p.1.2 := by
    simp only [matGet_eq]
    by_cases hlt : p.2 * p.1.1 + p.2 < p.1.2.length
    · rw [getD_of_lt _ _ hlt]; exact Or.inr (List.getElem_mem hlt)
    · rw [getD_of_ge _ _ (not_lt.mp hlt)]; exact Or.inl rfl
  rcases hmem_fold p.1.2 p.1.1 p.2 ((List.range p.1.1).take i) _ hinit_mem with h0 | hmem
  · dsimp only at h0 ⊢; rw [h0, encIntBin_zero]; simp
  · dsimp only at hmem ⊢
    have h1 := SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encList encIntBin)
      p.1.2 _ hmem
    have h2 := length_le_encPair_right encUnary (encList encIntBin) p.1
    have h3 := length_le_encPair_left (encPair encUnary (encList encIntBin)) encUnary p
    dsimp only [encIn]
    omega

private theorem hgArgminList_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List ℤ => hgArgminList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBool)) (encList encIntBin)) (encOption encUnary) := by
  simp_rw [hgArgminList_eq_foldl]
  have hstep : ComputableInPolyTime
      (fun q : ((List Bool × List ℤ) × Option ℕ) × ℕ =>
        hgArgminStepList q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encList encBool) (encList encIntBin)) (encOption encUnary))
        encUnary) (encOption encUnary) := by
    simp_rw [hgArgminStepList_eq]
    refine hg_ite (hg_getD false (by polytime) (by polytime)) (by polytime) ?_
    refine ComputableInPolyTime.optionElimWithInput (by polytime) (by polytime) ?_
    exact hg_ite (hg_intLt (hg_getD 0 (by polytime) (by polytime))
      (hg_getD 0 (by polytime) (by polytime))) (by polytime) (by polytime)
  have hle_fold : ∀ (used : List Bool) (minv : List ℤ) (n : ℕ) (l : List ℕ) (b : Option ℕ),
      (∀ k, b = some k → k ≤ n) → (∀ j ∈ l, j ≤ n) →
      ∀ k, l.foldl (hgArgminStepList used minv) b = some k → k ≤ n := by
    intro used minv n l
    induction l with
    | nil => intro b hb _ k hk; exact hb k hk
    | cons a l ih =>
      intro b hb hl k hk
      simp only [List.foldl_cons] at hk
      apply ih _ _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)) k hk
      intro m hm
      rw [hgArgminStepList_eq] at hm
      split_ifs at hm
      · exact hb m hm
      · cases b with
        | none =>
          simp only [Option.elim_none, Option.some.injEq] at hm
          subst hm; exact hl a (List.mem_cons_self ..)
        | some j =>
          simp only [Option.elim_some] at hm
          split_ifs at hm <;> simp only [Option.some.injEq] at hm
          · subst hm; exact hl a (List.mem_cons_self ..)
          · subst hm; exact hb j rfl
  let encIn := encPair (encPair encUnary (encList encBool)) (encList encIntBin)
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encOption encUnary)
    (encL := encList encUnary) (encP := encPair (encList encBool) (encList encIntBin))
    (par := fun p => (p.1.2, p.2)) (list := fun p => List.range p.1.1) (init := fun _ => none)
    (step := fun q b j => hgArgminStepList q.1 q.2 b j)
    (by polytime) (by polytime) (.const none) hstep
    (B := fun p => (encIn p).length + 1) (PolyBounded.self.add (.const 1)) ?_
  intro p i _
  cases h : ((List.range p.1.1).take i).foldl (hgArgminStepList p.1.2 p.2) none with
  | none => simp [encOption_none]
  | some k =>
    have hk := hle_fold p.1.2 p.2 p.1.1 ((List.range p.1.1).take i) none
      (fun _ hc => nomatch hc) (fun j hj => by
        have := List.mem_range.mp (List.mem_of_mem_take hj); omega) k h
    have hn_le : p.1.1 ≤ (encIn p).length := by
      have h1 := length_le_encPair_left encUnary (encList encBool) p.1
      have h2 := length_le_encPair_left (encPair encUnary (encList encBool)) (encList encIntBin) p
      simp only [encUnary_apply, List.length_replicate] at h1
      dsimp only [encIn]
      omega
    simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
    omega

private theorem listSetN_polyTime {α : Type} {encA : α ↪ List Bool} (fallback : α) :
    ComputableInPolyTime
      (fun p : ((ℕ × List α) × ℕ) × α => listSetN p.1.1.1 p.1.1.2 p.1.2 p.2 fallback)
      (encPair (encPair (encPair encUnary (encList encA)) encUnary) encA) (encList encA) := by
  simp_rw [listSetN_eq]
  refine ComputableInPolyTime.mapWithInput (by polytime) ?_
  exact hg_ite (ComputableInPolyTime.unary_beq (by polytime) (by polytime)) (by polytime)
    (hg_getD fallback (by polytime) (by polytime))

private theorem hgDualList_polyTime :
    ComputableInPolyTime (fun p : (ℕ × HgPhaseList) × ℤ => hgDualList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encHgPhaseList) encIntBin) encHgPhaseList := by
  simp_rw [hgDualList_eq]
  have hy' : ComputableInPolyTime
      (fun p : (ℕ × HgPhaseList) × ℤ => (List.range p.1.1).map fun i =>
        if p.1.2.1.2.2.getD i false then p.1.2.1.1.1.1.getD i 0 + p.2
        else p.1.2.1.1.1.1.getD i 0)
      (encPair (encPair encUnary encHgPhaseList) encIntBin) (encList encIntBin) := by
    refine ComputableInPolyTime.mapWithInput (by polytime) ?_
    exact hg_ite (hg_getD false (by polytime) (by polytime))
      (hg_intAdd (hg_getD 0 (by polytime) (by polytime)) (by polytime))
      (hg_getD 0 (by polytime) (by polytime))
  have hz' : ComputableInPolyTime
      (fun p : (ℕ × HgPhaseList) × ℤ => (List.range p.1.1).map fun j =>
        if p.1.2.1.2.1.getD j false then p.1.2.1.1.1.2.getD j 0 - p.2
        else p.1.2.1.1.1.2.getD j 0)
      (encPair (encPair encUnary encHgPhaseList) encIntBin) (encList encIntBin) := by
    refine ComputableInPolyTime.mapWithInput (by polytime) ?_
    exact hg_ite (hg_getD false (by polytime) (by polytime))
      (hg_intSub (hg_getD 0 (by polytime) (by polytime)) (by polytime))
      (hg_getD 0 (by polytime) (by polytime))
  have hmv' : ComputableInPolyTime
      (fun p : (ℕ × HgPhaseList) × ℤ => (List.range p.1.1).map fun j =>
        if p.1.2.1.2.1.getD j false then p.1.2.2.1.1.getD j 0
        else p.1.2.2.1.1.getD j 0 - p.2)
      (encPair (encPair encUnary encHgPhaseList) encIntBin) (encList encIntBin) := by
    refine ComputableInPolyTime.mapWithInput (by polytime) ?_
    exact hg_ite (hg_getD false (by polytime) (by polytime))
      (hg_getD 0 (by polytime) (by polytime))
      (hg_intSub (hg_getD 0 (by polytime) (by polytime)) (by polytime))
  exact (((hy'.prod hz').prod (by polytime)).prod (by polytime)).prod
    ((hmv'.prod (by polytime)).prod (by polytime))

private theorem hgExtendUsed_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℤ) × HgPhaseList) × (ℕ × ℕ) =>
        listSetN p.1.1.1 p.1.2.1.2.1 p.2.1 true false)
      (encPair (encPair (encPair encUnary (encList encIntBin)) encHgPhaseList)
        (encPair encUnary encUnary))
      (encList encBool) := by
  let encP := encPair (encPair (encPair encUnary (encList encIntBin)) encHgPhaseList)
    (encPair encUnary encUnary)
  have hIdP : ComputableInPolyTime (fun p : ((ℕ × List ℤ) × HgPhaseList) × (ℕ × ℕ) => p)
      encP encP := .id'
  have hN := hg_fst (hg_fst (hg_fst hIdP))
  have hUsed := hg_fst (hg_snd (hg_fst (hg_snd (hg_fst hIdP))))
  have hJ1 := hg_fst (hg_snd hIdP)
  exact ((listSetN_polyTime (encA := encBool) false).comp
    (((hN.prod hUsed).prod hJ1).prod (.const true))).of_enc_eq fun _ => rfl

private theorem hgExtendTree_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℤ) × HgPhaseList) × (ℕ × ℕ) =>
        listSetN p.1.1.1 p.1.2.1.2.2 p.2.2 true false)
      (encPair (encPair (encPair encUnary (encList encIntBin)) encHgPhaseList)
        (encPair encUnary encUnary))
      (encList encBool) := by
  let encP := encPair (encPair (encPair encUnary (encList encIntBin)) encHgPhaseList)
    (encPair encUnary encUnary)
  have hIdP : ComputableInPolyTime (fun p : ((ℕ × List ℤ) × HgPhaseList) × (ℕ × ℕ) => p)
      encP encP := .id'
  have hN := hg_fst (hg_fst (hg_fst hIdP))
  have hTree := hg_snd (hg_snd (hg_fst (hg_snd (hg_fst hIdP))))
  have hI0 := hg_snd (hg_snd hIdP)
  exact ((listSetN_polyTime (encA := encBool) false).comp
    (((hN.prod hTree).prod hI0).prod (.const true))).of_enc_eq fun _ => rfl

private theorem hgExtendMinv_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℤ) × HgPhaseList) × (ℕ × ℕ) =>
        let used' := listSetN p.1.1.1 p.1.2.1.2.1 p.2.1 true false
        (List.range p.1.1.1).map fun j =>
          if used'.getD j false then p.1.2.2.1.1.getD j 0
          else
            let r := hgRedList p.1.1.1 p.1.1.2 p.1.2.1.1.1.1 p.1.2.1.1.1.2 p.2.2 j
            let m := p.1.2.2.1.1.getD j 0
            if decide (r < m) then r else m)
      (encPair (encPair (encPair encUnary (encList encIntBin)) encHgPhaseList)
        (encPair encUnary encUnary))
      (encList encIntBin) := by
  let encP := encPair (encPair (encPair encUnary (encList encIntBin)) encHgPhaseList)
    (encPair encUnary encUnary)
  let encPN := encPair encP encUnary
  have hIdP : ComputableInPolyTime (fun p : ((ℕ × List ℤ) × HgPhaseList) × (ℕ × ℕ) => p)
      encP encP := .id'
  have hIdQ : ComputableInPolyTime (fun q : (((ℕ × List ℤ) × HgPhaseList) × (ℕ × ℕ)) × ℕ => q)
      encPN encPN := .id'
  have hQP := hg_fst hIdQ
  have hQj := hg_snd hIdQ
  have hQS := hg_snd (hg_fst hQP)
  have hQred := hg_red (hg_fst (hg_fst (hg_fst hQP))) (hg_snd (hg_fst (hg_fst hQP)))
    (hg_fst (hg_fst (hg_fst (hg_fst hQS)))) (hg_snd (hg_fst (hg_fst (hg_fst hQS))))
    (hg_snd (hg_snd hQP)) hQj
  have hQm := hg_getD (0 : ℤ) (hg_fst (hg_fst (hg_snd hQS))) hQj
  have hQusedj := hg_getD false (hgExtendUsed_polyTime.comp hQP) hQj
  exact (ComputableInPolyTime.mapWithInput (hg_range (hg_fst (hg_fst (hg_fst hIdP))))
    (hg_ite hQusedj hQm (hg_ite (hg_intLt hQred hQm) hQred hQm))).of_enc_eq fun _ => rfl

private theorem hgExtendPath_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℤ) × HgPhaseList) × (ℕ × ℕ) =>
        let used' := listSetN p.1.1.1 p.1.2.1.2.1 p.2.1 true false
        let pj₁ := p.1.2.2.1.2.getD p.2.1 []
        (List.range p.1.1.1).map fun j =>
          if !used'.getD j false &&
              decide (hgRedList p.1.1.1 p.1.1.2 p.1.2.1.1.1.1 p.1.2.1.1.1.2 p.2.2 j <
                p.1.2.2.1.1.getD j 0) then
            (p.2.2, j) :: pj₁
          else p.1.2.2.1.2.getD j [])
      (encPair (encPair (encPair encUnary (encList encIntBin)) encHgPhaseList)
        (encPair encUnary encUnary))
      (encList (encList (encPair encUnary encUnary))) := by
  let encP := encPair (encPair (encPair encUnary (encList encIntBin)) encHgPhaseList)
    (encPair encUnary encUnary)
  let encPN := encPair encP encUnary
  have hIdP : ComputableInPolyTime (fun p : ((ℕ × List ℤ) × HgPhaseList) × (ℕ × ℕ) => p)
      encP encP := .id'
  have hIdQ : ComputableInPolyTime (fun q : (((ℕ × List ℤ) × HgPhaseList) × (ℕ × ℕ)) × ℕ => q)
      encPN encPN := .id'
  have hQP := hg_fst hIdQ
  have hQj := hg_snd hIdQ
  have hQS := hg_snd (hg_fst hQP)
  have hQI0 := hg_snd (hg_snd hQP)
  have hQpa := hg_snd (hg_fst (hg_snd hQS))
  have hQred := hg_red (hg_fst (hg_fst (hg_fst hQP))) (hg_snd (hg_fst (hg_fst hQP)))
    (hg_fst (hg_fst (hg_fst (hg_fst hQS)))) (hg_snd (hg_fst (hg_fst (hg_fst hQS))))
    hQI0 hQj
  have hQm := hg_getD (0 : ℤ) (hg_fst (hg_fst (hg_snd hQS))) hQj
  have hQusedj := hg_getD false (hgExtendUsed_polyTime.comp hQP) hQj
  exact (ComputableInPolyTime.mapWithInput (hg_range (hg_fst (hg_fst (hg_fst hIdP))))
    (hg_ite (hg_and (ComputableInPolyTime.bool_not.comp hQusedj) (hg_intLt hQred hQm))
      ((ComputableInPolyTime.cons (encPair encUnary encUnary)).comp
        ((hQI0.prod hQj).prod (hg_getD ([] : List (ℕ × ℕ)) hQpa (hg_fst (hg_snd hQP)))))
      (hg_getD ([] : List (ℕ × ℕ)) hQpa hQj))).of_enc_eq fun _ => rfl

private theorem hgExtendList_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℤ) × HgPhaseList) × (ℕ × ℕ) =>
        hgExtendList p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary (encList encIntBin)) encHgPhaseList)
        (encPair encUnary encUnary))
      encHgPhaseList := by
  let encP := encPair (encPair (encPair encUnary (encList encIntBin)) encHgPhaseList)
    (encPair encUnary encUnary)
  have hIdP : ComputableInPolyTime (fun p : ((ℕ × List ℤ) × HgPhaseList) × (ℕ × ℕ) => p)
      encP encP := .id'
  have hOut := hg_fst (hg_fst (hg_snd (hg_fst hIdP)))
  exact ((hOut.prod (hgExtendUsed_polyTime.prod hgExtendTree_polyTime)).prod
    ((hgExtendMinv_polyTime.prod hgExtendPath_polyTime).prod (.const false))).of_enc_eq
    fun _ => rfl

private theorem hgApplyEdgesList_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × List (Option ℕ)) × List (ℕ × ℕ) => hgApplyEdgesList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encOption encUnary)))
        (encList (encPair encUnary encUnary)))
      (encList (encOption encUnary)) := by
  simp_rw [hgApplyEdgesList_eq]
  have hsetO := listSetN_polyTime (encA := encOption encUnary) none
  let encStep := encPair (encPair encUnary (encList (encOption encUnary)))
    (encPair encUnary encUnary)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (Option ℕ)) × (ℕ × ℕ) => listSetN q.1.1 q.1.2 q.2.2 (some q.2.1) none)
      encStep (encList (encOption encUnary)) :=
    hsetO.comp ((((by polytime : ComputableInPolyTime (fun q => q.1.1) encStep encUnary).prod
      (by polytime : ComputableInPolyTime (fun q => q.1.2) encStep
        (encList (encOption encUnary)))).prod
      (by polytime : ComputableInPolyTime (fun q => q.2.2) encStep encUnary)).prod
      ((ComputableInPolyTime.optionSome encUnary).comp
        (by polytime : ComputableInPolyTime (fun q => q.2.1) encStep encUnary)))
  have hinv : ∀ (n : ℕ) (mt0 : List (Option ℕ)) (es : List (ℕ × ℕ)) (B : ℕ),
      (∀ m ∈ mt0, ∀ u, m = some u → u ≤ B) →
      (∀ e ∈ es, e.1 ≤ B) →
      let res := es.foldl (fun mt e => listSetN n mt e.2 (some e.1) none) mt0
      res.length ≤ max mt0.length n ∧ ∀ m ∈ res, ∀ u, m = some u → u ≤ B := by
    intro n mt0 es B
    induction es generalizing mt0 with
    | nil => intro h0 _; exact ⟨le_max_left _ _, h0⟩
    | cons e es ih =>
      intro h0 hes
      simp only [List.foldl_cons]
      have h1 : ∀ m ∈ listSetN n mt0 e.2 (some e.1) none, ∀ u, m = some u → u ≤ B := by
        intro m hm u hu
        rw [listSetN_eq] at hm
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
        split_ifs at hu
        · injection hu with hu; subst hu; exact hes e (List.mem_cons_self ..)
        · by_cases hk : k < mt0.length
          · rw [getD_of_lt _ _ hk] at hu
            exact h0 _ (List.getElem_mem hk) u hu
          · rw [getD_of_ge _ _ (not_lt.mp hk)] at hu; cases hu
      obtain ⟨hlen, hbd⟩ := ih _ h1 (fun x hx => hes x (List.mem_cons_of_mem _ hx))
      have hset_len : (listSetN n mt0 e.2 (some e.1) none).length = n := listSetN_length ..
      rw [hset_len, max_self] at hlen
      exact ⟨hlen.trans (le_max_right _ _), hbd⟩
  let encIn := encPair (encPair encUnary (encList (encOption encUnary)))
    (encList (encPair encUnary encUnary))
  refine ComputableInPolyTime.foldlWith (encA := encPair encUnary encUnary)
    (encB := encList (encOption encUnary)) (encL := encList (encPair encUnary encUnary))
    (encP := encUnary) (par := fun p => p.1.1) (list := fun p => p.2) (init := fun p => p.1.2)
    (step := fun n mt e => listSetN n mt e.2 (some e.1) none)
    (by polytime) (by polytime) (by polytime) hstep
    (B := fun p => (encIn p).length * (2 * ((encIn p).length + 1) + 1))
    (PolyBounded.self.mul (((PolyBounded.const 2).mul (PolyBounded.self.add (.const 1))).add
      (.const 1))) ?_
  intro p i _
  have hB0 : ∀ m ∈ p.1.2, ∀ u, m = some u → u ≤ (encIn p).length := by
    intro m hm u hu
    have h1 := SizedListEncoding.length_elem_le (encA := encOption encUnary)
      (encL := encList (encOption encUnary)) p.1.2 m hm
    rw [hu, encOption_some, List.length_cons, encUnary_apply, List.length_replicate] at h1
    have h2 := length_le_encPair_right encUnary (encList (encOption encUnary)) p.1
    have h3 := length_le_encPair_left (encPair encUnary (encList (encOption encUnary)))
      (encList (encPair encUnary encUnary)) p
    dsimp only [encIn]
    omega
  have hBes : ∀ e ∈ p.2.take i, e.1 ≤ (encIn p).length := by
    intro e he
    have h1 := SizedListEncoding.length_elem_le (encA := encPair encUnary encUnary)
      (encL := encList (encPair encUnary encUnary)) p.2 e (List.mem_of_mem_take he)
    have h2 := length_le_encPair_left encUnary encUnary e
    have h3 := length_le_encPair_right (encPair encUnary (encList (encOption encUnary)))
      (encList (encPair encUnary encUnary)) p
    simp only [encUnary_apply, List.length_replicate] at h2
    dsimp only [encIn]
    omega
  obtain ⟨hlen, hbd⟩ := hinv p.1.1 p.1.2 (p.2.take i) (encIn p).length hB0 hBes
  have hmax : max p.1.2.length p.1.1 ≤ (encIn p).length := by
    have h1 : p.1.2.length ≤ (encIn p).length :=
      (SizedListEncoding.length_le (encA := encOption encUnary)
        (encL := encList (encOption encUnary)) p.1.2).trans
        ((length_le_encPair_right encUnary (encList (encOption encUnary)) p.1).trans
          (length_le_encPair_left _ _ p))
    have h2 : p.1.1 ≤ (encIn p).length := by
      have ha := length_le_encPair_left encUnary (encList (encOption encUnary)) p.1
      have hb := length_le_encPair_left (encPair encUnary (encList (encOption encUnary)))
        (encList (encPair encUnary encUnary)) p
      simp only [encUnary_apply, List.length_replicate] at ha
      dsimp only [encIn]
      omega
    exact max_le h1 h2
  have hlist := length_encList_le (encOption encUnary)
    ((p.2.take i).foldl (fun mt e => listSetN p.1.1 mt e.2 (some e.1) none) p.1.2)
    (b := (encIn p).length + 1) (fun m hm => by
      cases m with
      | none => simp [encOption_none]
      | some u =>
        simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
        have := hbd (some u) hm u rfl; omega)
  exact hlist.trans (Nat.mul_le_mul_right _ (hlen.trans hmax))

private theorem hgLoopStepList_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × List ℤ) × HgPhaseList => hgLoopStepList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encIntBin)) encHgPhaseList) encHgPhaseList := by
  simp_rw [hgLoopStepList_eq]
  let encP := encPair (encPair encUnary (encList encIntBin)) encHgPhaseList
  let encPN := encPair encP encUnary
  let encPNN := encPair encPN encUnary
  have hIdP : ComputableInPolyTime (fun p : (ℕ × List ℤ) × HgPhaseList => p) encP encP := .id'
  have hPn := hg_fst (hg_fst hIdP)
  have hPs := hg_snd hIdP
  have hPused := hg_fst (hg_snd (hg_fst hPs))
  have hPmv := hg_fst (hg_fst (hg_snd hPs))
  have hPdone := hg_snd (hg_snd hPs)
  have harg : ComputableInPolyTime
      (fun p : (ℕ × List ℤ) × HgPhaseList => hgArgminList p.1.1 p.2.1.2.1 p.2.2.1.1)
      encP (encOption encUnary) :=
    (hgArgminList_polyTime.comp ((hPn.prod hPused).prod hPmv)).of_enc_eq fun _ => rfl
  have hPnone : ComputableInPolyTime
      (fun p : (ℕ × List ℤ) × HgPhaseList => (p.2.1, (p.2.2.1, true))) encP encHgPhaseList :=
    (hg_fst hPs).prod ((hg_fst (hg_snd hPs)).prod (.const true))
  refine hg_ite hPdone hPs (ComputableInPolyTime.optionElimWithInput harg hPnone ?_)
  have hIdQ : ComputableInPolyTime (fun q : ((ℕ × List ℤ) × HgPhaseList) × ℕ => q)
      encPN encPN := .id'
  have hQP := hg_fst hIdQ
  have hQj1 := hg_snd hIdQ
  have hQn := hg_fst (hg_fst hQP)
  have hQs := hg_snd hQP
  have hQmv := hg_fst (hg_fst (hg_snd hQs))
  have hs1 : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × HgPhaseList) × ℕ =>
        hgDualList q.1.1.1 q.1.2 (q.1.2.2.1.1.getD q.2 0))
      encPN encHgPhaseList :=
    (hgDualList_polyTime.comp ((hQn.prod hQs).prod (hg_getD (0 : ℤ) hQmv hQj1))).of_enc_eq
      fun _ => rfl
  have hs1_out := hg_fst (hg_fst hs1)
  have hs1_yz := hg_fst hs1_out
  have hs1_mate := hg_snd hs1_out
  have hs1_ut := hg_snd (hg_fst hs1)
  have hs1_mp := hg_fst (hg_snd hs1)
  have hs1_path := hg_snd hs1_mp
  have hopt : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × HgPhaseList) × ℕ =>
        (hgDualList q.1.1.1 q.1.2 (q.1.2.2.1.1.getD q.2 0)).1.1.2.getD q.2 none)
      encPN (encOption encUnary) :=
    hg_getD (none : Option ℕ) hs1_mate hQj1
  refine ComputableInPolyTime.optionElimWithInput hopt ?_ ?_
  · have hmate' := (hgApplyEdgesList_polyTime.comp
      ((hQn.prod hs1_mate).prod (hg_getD ([] : List (ℕ × ℕ)) hs1_path hQj1))).of_enc_eq
      fun _ => rfl
    exact ((hs1_yz.prod hmate').prod hs1_ut).prod (hs1_mp.prod (.const true))
  · have hIdR : ComputableInPolyTime (fun q : (((ℕ × List ℤ) × HgPhaseList) × ℕ) × ℕ => q)
        encPNN encPNN := .id'
    have hRQ := hg_fst hIdR
    have hRi0 := hg_snd hIdR
    have hRnC := hg_fst (hg_fst hRQ)
    have hRj1 := hg_snd hRQ
    exact (hgExtendList_polyTime.comp ((hRnC.prod (hs1.comp hRQ)).prod (hRj1.prod hRi0))).of_enc_eq
      fun _ => rfl

private theorem hgInitMinv_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℤ) × HgOuterList) × ℕ =>
        (List.range p.1.1.1).map fun j => hgRedList p.1.1.1 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.2 j)
      (encPair (encPair (encPair encUnary (encList encIntBin)) encHgOuterList) encUnary)
      (encList encIntBin) := by
  let encP := encPair (encPair (encPair encUnary (encList encIntBin)) encHgOuterList) encUnary
  let encPN := encPair encP encUnary
  have hIdP : ComputableInPolyTime (fun p : ((ℕ × List ℤ) × HgOuterList) × ℕ => p) encP encP :=
    .id'
  have hIdQ : ComputableInPolyTime (fun q : (((ℕ × List ℤ) × HgOuterList) × ℕ) × ℕ => q)
      encPN encPN := .id'
  have hQP := hg_fst hIdQ
  have hQo := hg_snd (hg_fst hQP)
  exact ComputableInPolyTime.mapWithInput (hg_range (hg_fst (hg_fst (hg_fst hIdP))))
    (hg_red (hg_fst (hg_fst (hg_fst hQP))) (hg_snd (hg_fst (hg_fst hQP)))
      (hg_fst (hg_fst hQo)) (hg_snd (hg_fst hQo)) (hg_snd hQP) (hg_snd hIdQ))

private theorem hgInitTree_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℤ) × HgOuterList) × ℕ => (List.range p.1.1.1).map fun i => i == p.2)
      (encPair (encPair (encPair encUnary (encList encIntBin)) encHgOuterList) encUnary)
      (encList encBool) := by
  let encP := encPair (encPair (encPair encUnary (encList encIntBin)) encHgOuterList) encUnary
  let encPN := encPair encP encUnary
  have hIdP : ComputableInPolyTime (fun p : ((ℕ × List ℤ) × HgOuterList) × ℕ => p) encP encP :=
    .id'
  have hIdQ : ComputableInPolyTime (fun q : (((ℕ × List ℤ) × HgOuterList) × ℕ) × ℕ => q)
      encPN encPN := .id'
  exact ComputableInPolyTime.mapWithInput (hg_range (hg_fst (hg_fst (hg_fst hIdP))))
    (ComputableInPolyTime.unary_beq (hg_snd hIdQ) (hg_snd (hg_fst hIdQ)))

private theorem hgInitPathCore_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map fun j => [(p.2, j)])
      (encPair encUnary encUnary)
      (encList (encList (encPair encUnary encUnary))) := by
  let encP := encPair encUnary encUnary
  let encPN := encPair encP encUnary
  have hIdP : ComputableInPolyTime (fun p : ℕ × ℕ => p) encP encP := .id'
  have hIdQ : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q) encPN encPN := .id'
  have hNil : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℕ => ([] : List (ℕ × ℕ)))
      encPN (encList (encPair encUnary encUnary)) := .const []
  have hElem : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => [(q.1.2, q.2)])
      encPN (encList (encPair encUnary encUnary)) :=
    ((ComputableInPolyTime.cons (encPair encUnary encUnary)).comp
      (((hg_snd (hg_fst hIdQ)).prod (hg_snd hIdQ)).prod hNil)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.mapWithInput (hg_range (hg_fst hIdP)) hElem).of_enc_eq fun _ => rfl

private theorem hgInitPath_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℤ) × HgOuterList) × ℕ => (List.range p.1.1.1).map fun j => [(p.2, j)])
      (encPair (encPair (encPair encUnary (encList encIntBin)) encHgOuterList) encUnary)
      (encList (encList (encPair encUnary encUnary))) := by
  let encP := encPair (encPair (encPair encUnary (encList encIntBin)) encHgOuterList) encUnary
  have hIdP : ComputableInPolyTime (fun p : ((ℕ × List ℤ) × HgOuterList) × ℕ => p) encP encP :=
    .id'
  exact hgInitPathCore_polyTime.comp ((hg_fst (hg_fst (hg_fst hIdP))).prod (hg_snd hIdP))

private theorem hgInitList_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℤ) × HgOuterList) × ℕ => hgInitList p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList encIntBin)) encHgOuterList) encUnary)
      encHgPhaseList := by
  let encP := encPair (encPair (encPair encUnary (encList encIntBin)) encHgOuterList) encUnary
  have hIdP : ComputableInPolyTime (fun p : ((ℕ × List ℤ) × HgOuterList) × ℕ => p) encP encP :=
    .id'
  have hPn := hg_fst (hg_fst (hg_fst hIdP))
  have hPo := hg_snd (hg_fst hIdP)
  exact ((hPo.prod ((ComputableInPolyTime.replicate hPn (.const false)).prod
      hgInitTree_polyTime)).prod
    ((hgInitMinv_polyTime.prod hgInitPath_polyTime).prod (.const false))).of_enc_eq fun _ => rfl

private theorem length_encHgOuterList_le {n W : ℕ} {o : HgOuterList}
    (hly : o.1.1.length = n) (hlz : o.1.2.length = n) (hlm : o.2.length = n)
    (hy : ∀ z ∈ o.1.1, 0 ≤ z ∧ z ≤ (W : ℤ))
    (hz : ∀ z ∈ o.1.2, -(W : ℤ) ≤ z ∧ z ≤ 0)
    (hm : ∀ m ∈ o.2, ∀ i, m = some i → i < n) :
    (encHgOuterList o).length ≤
      6 * n * (2 * (W.size + 1) + 1) + n * (2 * (n + 1) + 1) + 4 := by
  have hy_len : (encList encIntBin o.1.1).length ≤ n * (2 * (W.size + 1) + 1) := by
    rw [← hly]
    refine length_encList_le encIntBin o.1.1 (b := W.size + 1) fun z hz' => ?_
    rw [length_encIntBin]
    have hna : z.natAbs ≤ W := by have := hy z hz'; omega
    have := Nat.size_le_size hna
    omega
  have hz_len : (encList encIntBin o.1.2).length ≤ n * (2 * (W.size + 1) + 1) := by
    rw [← hlz]
    refine length_encList_le encIntBin o.1.2 (b := W.size + 1) fun z hz' => ?_
    rw [length_encIntBin]
    have hna : z.natAbs ≤ W := by have := hz z hz'; omega
    have := Nat.size_le_size hna
    omega
  have hm_len : (encList (encOption encUnary) o.2).length ≤ n * (2 * (n + 1) + 1) := by
    calc (encList (encOption encUnary) o.2).length
        ≤ o.2.length * (2 * (n + 1) + 1) :=
          length_encList_le (encOption encUnary) o.2 (b := n + 1) fun m hm' => by
            cases m with
            | none => simp [encOption_none]
            | some i =>
              simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
              have := hm (some i) hm' i rfl; omega
      _ = n * (2 * (n + 1) + 1) := by rw [hlm]
  rw [encHgOuterList_eq]
  simp only [length_encPair]
  linarith

private theorem length_encHgPhaseList_le {n W : ℕ} {sL : HgPhaseList}
    (hly : sL.1.1.1.1.length = n) (hlz : sL.1.1.1.2.length = n) (hlm : sL.1.1.2.length = n)
    (hlu : sL.1.2.1.length = n) (hlt : sL.1.2.2.length = n)
    (hlmv : sL.2.1.1.length = n) (hlp : sL.2.1.2.length = n)
    (hy : ∀ z ∈ sL.1.1.1.1, 0 ≤ z ∧ z ≤ (W : ℤ))
    (hz : ∀ z ∈ sL.1.1.1.2, -(W : ℤ) ≤ z ∧ z ≤ 0)
    (hm : ∀ m ∈ sL.1.1.2, ∀ i, m = some i → i < n)
    (hmv : ∀ z ∈ sL.2.1.1, 0 ≤ z ∧ z ≤ 2 * (W : ℤ))
    (hp : ∀ p ∈ sL.2.1.2, p.length ≤ n ∧ ∀ e ∈ p, e.1 < n ∧ e.2 < n) :
    (encHgPhaseList sL).length ≤
      20 * (n + 1) ^ 3 * (W.size + 10) + 100 := by
  have ho := length_encHgOuterList_le hly hlz hlm hy hz hm
  have hu : (encList encBool sL.1.2.1).length ≤ 3 * n := by
    have := encList_bool_len_le sL.1.2.1; omega
  have ht : (encList encBool sL.1.2.2).length ≤ 3 * n := by
    have := encList_bool_len_le sL.1.2.2; omega
  have hmv_len : (encList encIntBin sL.2.1.1).length ≤ n * (2 * (W.size + 2) + 1) := by
    rw [← hlmv]
    refine length_encList_le encIntBin sL.2.1.1 (b := W.size + 2) fun z hz' => ?_
    rw [length_encIntBin]
    have hna : z.natAbs ≤ 2 * W := by have := hmv z hz'; omega
    have hsz : (2 * W).size ≤ W.size + 1 := by
      cases W with
      | zero => simp
      | succ k =>
        rw [Nat.size_le]
        have hlt2 : k + 1 < 2 ^ (k + 1).size := Nat.lt_size_self (k + 1)
        calc 2 * (k + 1) < 2 * 2 ^ (k + 1).size := by omega
          _ = 2 ^ ((k + 1).size + 1) := by ring
    have := Nat.size_le_size hna
    omega
  have hp_len :
      (encList (encList (encPair encUnary encUnary)) sL.2.1.2).length ≤
        n * (2 * (n * (2 * (3 * n + 1) + 1)) + 1) := by
    calc (encList (encList (encPair encUnary encUnary)) sL.2.1.2).length
        ≤ sL.2.1.2.length * (2 * (n * (2 * (3 * n + 1) + 1)) + 1) :=
          length_encList_le (encList (encPair encUnary encUnary)) sL.2.1.2
            (b := n * (2 * (3 * n + 1) + 1)) fun p hp' => by
              obtain ⟨hpl, hpe⟩ := hp p hp'
              have hinner := length_encList_le (encPair encUnary encUnary) p (b := 3 * n + 1)
                fun e he => by
                  obtain ⟨h1, h2⟩ := hpe e he
                  simp only [length_encPair, encUnary_apply, List.length_replicate]
                  omega
              exact hinner.trans (Nat.mul_le_mul_right _ hpl)
      _ = n * (2 * (n * (2 * (3 * n + 1) + 1)) + 1) := by rw [hlp]
  have hbool : (encBool sL.2.2).length = 1 := rfl
  have hexp : (encHgPhaseList sL).length =
      2 * (2 * (encHgOuterList sL.1.1).length + 1 +
        (2 * (encList encBool sL.1.2.1).length + 1 + (encList encBool sL.1.2.2).length)) + 1 +
      (2 * (2 * (encList encIntBin sL.2.1.1).length + 1 +
        (encList (encList (encPair encUnary encUnary)) sL.2.1.2).length) + 1 +
        (encBool sL.2.2).length) := by
    rw [encHgPhaseList_eq]
    simp only [length_encPair]
  rw [hexp, hbool]
  nlinarith

/-- Clipped invariant check guaranteeing polynomial bit-length of `HgPhaseList` on arbitrary
inputs while remaining unconditionally `true` on every reachable state of `hgRunShifted`. -/
private def hgClipB (n : ℕ) (W : ℤ) (s : HgPhaseList) : Bool :=
  decide (0 ≤ W) &&
  (s.1.1.1.1.length == n) &&
  (s.1.1.1.2.length == n) &&
  (s.1.1.2.length == n) &&
  (s.1.2.1.length == n) &&
  (s.1.2.2.length == n) &&
  (s.2.1.1.length == n) &&
  (s.2.1.2.length == n) &&
  s.1.1.1.1.all (fun z => decide (0 ≤ z) && decide (z ≤ W)) &&
  s.1.1.1.2.all (fun z => decide (-W ≤ z) && decide (z ≤ 0)) &&
  s.1.1.2.all (fun m => m.elim true fun i => decide (i < n)) &&
  s.2.1.1.all (fun z => decide (0 ≤ z) && decide (z ≤ 2 * W)) &&
  s.2.1.2.all (fun pl => decide (pl.length ≤ n) &&
    pl.all (fun e => decide (e.1 < n) && decide (e.2 < n)))

private theorem hgClipB_polyTime :
    ComputableInPolyTime (fun q : (ℕ × ℤ) × HgPhaseList => hgClipB q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encIntBin) encHgPhaseList) encBool := by
  unfold hgClipB
  let encQ := encPair (encPair encUnary encIntBin) encHgPhaseList
  have hlenEq : ∀ {α : Type} {encA : α ↪ List Bool} {f : (ℕ × ℤ) × HgPhaseList → List α},
      ComputableInPolyTime f encQ (encList encA) →
      ComputableInPolyTime (fun q => (f q).length == q.1.1) encQ encBool :=
    fun hf => ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list _).comp hf)
      (by polytime)
  have h0 : ComputableInPolyTime (fun q : (ℕ × ℤ) × HgPhaseList => decide (0 ≤ q.1.2)) encQ
      encBool := hg_intLe (.const 0) (by polytime)
  have h1 := hlenEq (f := fun q => q.2.1.1.1.1) (by polytime)
  have h2 := hlenEq (f := fun q => q.2.1.1.1.2) (by polytime)
  have h3 := hlenEq (f := fun q => q.2.1.1.2) (by polytime)
  have h4 := hlenEq (f := fun q => q.2.1.2.1) (by polytime)
  have h5 := hlenEq (f := fun q => q.2.1.2.2) (by polytime)
  have h6 := hlenEq (f := fun q => q.2.2.1.1) (by polytime)
  have h7 := hlenEq (f := fun q => q.2.2.1.2) (by polytime)
  have hy : ComputableInPolyTime
      (fun q : (ℕ × ℤ) × HgPhaseList =>
        q.2.1.1.1.1.all (fun z => decide (0 ≤ z) && decide (z ≤ q.1.2))) encQ encBool :=
    ComputableInPolyTime.allWithInput (by polytime)
      (hg_and (hg_intLe (.const 0) (by polytime)) (hg_intLe (by polytime) (by polytime)))
  have hz : ComputableInPolyTime
      (fun q : (ℕ × ℤ) × HgPhaseList =>
        q.2.1.1.1.2.all (fun z => decide (-q.1.2 ≤ z) && decide (z ≤ 0))) encQ encBool :=
    ComputableInPolyTime.allWithInput (by polytime)
      (hg_and (hg_intLe (hg_intNeg (by polytime)) (by polytime))
        (hg_intLe (by polytime) (.const 0)))
  have hm : ComputableInPolyTime
      (fun q : (ℕ × ℤ) × HgPhaseList =>
        q.2.1.1.2.all (fun m => m.elim true fun i => decide (i < q.1.1))) encQ encBool :=
    ComputableInPolyTime.allWithInput (by polytime)
      (ComputableInPolyTime.optionElimWithInput (by polytime) (.const true)
        (hg_unaryLt (by polytime) (by polytime)))
  have hmv : ComputableInPolyTime
      (fun q : (ℕ × ℤ) × HgPhaseList =>
        q.2.2.1.1.all (fun z => decide (0 ≤ z) && decide (z ≤ 2 * q.1.2))) encQ encBool :=
    ComputableInPolyTime.allWithInput (by polytime)
      (hg_and (hg_intLe (.const 0) (by polytime))
        (hg_intLe (by polytime) (hg_intMul (.const 2) (by polytime))))
  have hp : ComputableInPolyTime
      (fun q : (ℕ × ℤ) × HgPhaseList =>
        q.2.2.1.2.all (fun pl => decide (pl.length ≤ q.1.1) &&
          pl.all (fun e => decide (e.1 < q.1.1) && decide (e.2 < q.1.1)))) encQ encBool := by
    refine ComputableInPolyTime.allWithInput (by polytime) (hg_and ?_ ?_)
    · exact hg_unaryLe ((ComputableInPolyTime.length_list _).comp (by polytime)) (by polytime)
    · exact ComputableInPolyTime.allWithInput (by polytime)
        (hg_and (hg_unaryLt (by polytime) (by polytime)) (hg_unaryLt (by polytime) (by polytime)))
  exact hg_and (hg_and (hg_and (hg_and (hg_and (hg_and (hg_and (hg_and (hg_and (hg_and (hg_and
    (hg_and h0 h1) h2) h3) h4) h5) h6) h7) hy) hz) hm) hmv) hp

private def hgSafeFallback (n : ℕ) : HgPhaseList :=
  ((((List.replicate n 0, List.replicate n 0), List.replicate n none),
    (List.replicate n false, List.replicate n false)),
   ((List.replicate n 0, List.replicate n []), true))

private def hgSafeLoopStep (par : (ℕ × List ℤ) × ℤ) (s : HgPhaseList) : HgPhaseList :=
  let s' := hgLoopStepList par.1.1 par.1.2 s
  if hgClipB par.1.1 par.2 s' then s' else s

private def hgSafePhase (par : (ℕ × List ℤ) × ℤ) (o : HgOuterList) (r : ℕ) : HgOuterList :=
  let init := hgInitList par.1.1 par.1.2 o r
  let init' := if hgClipB par.1.1 par.2 init then init else hgSafeFallback par.1.1
  ((hgSafeLoopStep par)^[par.1.1] init').1.1

private theorem hgSafePhase_polyTime :
    ComputableInPolyTime
      (fun q : (((ℕ × List ℤ) × ℤ) × HgOuterList) × ℕ => hgSafePhase q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encUnary (encList encIntBin)) encIntBin) encHgOuterList)
        encUnary)
      encHgOuterList := by
  let encQ := encPair (encPair (encPair (encPair encUnary (encList encIntBin)) encIntBin)
    encHgOuterList) encUnary
  let encStep := encPair (encPair (encPair encUnary (encList encIntBin)) encIntBin) encHgPhaseList
  have hstep_poly : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × ℤ) × HgPhaseList => hgSafeLoopStep q.1 q.2)
      encStep encHgPhaseList := by
    unfold hgSafeLoopStep
    have hIdS : ComputableInPolyTime (fun q : ((ℕ × List ℤ) × ℤ) × HgPhaseList => q)
        encStep encStep := .id'
    have hSnC := hg_fst (hg_fst hIdS)
    have hSn := hg_fst hSnC
    have hSW := hg_snd (hg_fst hIdS)
    have hSs := hg_snd hIdS
    have hs' : ComputableInPolyTime
        (fun q : ((ℕ × List ℤ) × ℤ) × HgPhaseList => hgLoopStepList q.1.1.1 q.1.1.2 q.2)
        encStep encHgPhaseList :=
      (hgLoopStepList_polyTime.comp (hSnC.prod hSs)).of_enc_eq fun _ => rfl
    exact hg_ite ((hgClipB_polyTime.comp ((hSn.prod hSW).prod hs')).of_enc_eq fun _ => rfl)
      hs' hSs
  have hIdQ : ComputableInPolyTime (fun q : (((ℕ × List ℤ) × ℤ) × HgOuterList) × ℕ => q)
      encQ encQ := .id'
  have hQpar := hg_fst (hg_fst hIdQ)
  have hQnC := hg_fst hQpar
  have hQn := hg_fst hQnC
  have hQW := hg_snd hQpar
  have hQo := hg_snd (hg_fst hIdQ)
  have hQr := hg_snd hIdQ
  have hinit_p : ComputableInPolyTime
      (fun q : (((ℕ × List ℤ) × ℤ) × HgOuterList) × ℕ =>
        let init := hgInitList q.1.1.1.1 q.1.1.1.2 q.1.2 q.2
        if hgClipB q.1.1.1.1 q.1.1.2 init then init else hgSafeFallback q.1.1.1.1)
      encQ encHgPhaseList := by
    have hinit : ComputableInPolyTime
        (fun q : (((ℕ × List ℤ) × ℤ) × HgOuterList) × ℕ =>
          hgInitList q.1.1.1.1 q.1.1.1.2 q.1.2 q.2) encQ encHgPhaseList :=
      (hgInitList_polyTime.comp ((hQnC.prod hQo).prod hQr)).of_enc_eq fun _ => rfl
    have hfb : ComputableInPolyTime
        (fun q : (((ℕ × List ℤ) × ℤ) × HgOuterList) × ℕ => hgSafeFallback q.1.1.1.1)
        encQ encHgPhaseList := by
      unfold hgSafeFallback
      exact (((ComputableInPolyTime.replicate hQn (.const (0 : ℤ))).prod
        (ComputableInPolyTime.replicate hQn (.const (0 : ℤ)))).prod
        (ComputableInPolyTime.replicate hQn (.const (none : Option ℕ)))).prod
        ((ComputableInPolyTime.replicate hQn (.const false)).prod
          (ComputableInPolyTime.replicate hQn (.const false)))
        |>.prod
        (((ComputableInPolyTime.replicate hQn (.const (0 : ℤ))).prod
          (ComputableInPolyTime.replicate hQn (.const ([] : List (ℕ × ℕ))))).prod (.const true))
    exact hg_ite ((hgClipB_polyTime.comp ((hQn.prod hQW).prod hinit)).of_enc_eq fun _ => rfl)
      hinit hfb
  have hclip_len : ∀ (n : ℕ) (W : ℤ) (s : HgPhaseList),
      hgClipB n W s = true →
      (encHgPhaseList s).length ≤ 20 * (n + 1) ^ 3 * (W.natAbs.size + 10) + 100 := by
    intro n W s hcb
    unfold hgClipB at hcb
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hW0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hy⟩, hz⟩, hm⟩, hmv⟩, hp⟩ := hcb
    have hW_eq : (W.natAbs : ℤ) = W := Int.natAbs_of_nonneg hW0
    refine length_encHgPhaseList_le (W := W.natAbs) h1 h2 h3 h4 h5 h6 h7
      (fun z hz' => by have := hy z hz'; omega)
      (fun z hz' => by have := hz z hz'; omega)
      (fun m hm' i hi => by
        have h := hm m hm'
        rw [hi] at h
        simp only [Option.elim_some, decide_eq_true_eq] at h
        exact h)
      (fun z hz' => by have := hmv z hz'; omega)
      (fun pl hpl => by obtain ⟨hl, he⟩ := hp pl hpl; exact ⟨hl, fun e he' => he e he'⟩)
  unfold hgSafePhase
  have hiter := ComputableInPolyTime.iterateWith (encIn := encQ) (encState := encHgPhaseList)
    (encPar := encPair (encPair encUnary (encList encIntBin)) encIntBin)
    (par := fun q => q.1.1) (count := fun q => q.1.1.1.1)
    (init := fun q =>
      let init := hgInitList q.1.1.1.1 q.1.1.1.2 q.1.2 q.2
      if hgClipB q.1.1.1.1 q.1.1.2 init then init else hgSafeFallback q.1.1.1.1)
    (step := hgSafeLoopStep)
    hQpar hQn hinit_p hstep_poly
    (bound := fun q => 20 * ((encQ q).length + 1) ^ 3 * ((encQ q).length + 10) + 100)
    ((((PolyBounded.const 20).mul ((PolyBounded.self.add (.const 1)).pow 3)).mul
      (PolyBounded.self.add (.const 10))).add (.const 100)) ?_
  · exact (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hiter)
  · intro q k _
    have hq_n : q.1.1.1.1 ≤ (encQ q).length := by
      let encPar := encPair (encPair encUnary (encList encIntBin)) encIntBin
      have h1 := length_le_encPair_left encUnary (encList encIntBin) q.1.1.1
      have h2 := length_le_encPair_left (encPair encUnary (encList encIntBin)) encIntBin q.1.1
      have h3 := length_le_encPair_left encPar encHgOuterList q.1
      have h4 := length_le_encPair_left (encPair encPar encHgOuterList) encUnary q
      simp only [encUnary_apply, List.length_replicate] at h1
      dsimp only [encQ, encPar] at *
      omega
    have hq_W : q.1.1.2.natAbs.size ≤ (encQ q).length := by
      let encPar := encPair (encPair encUnary (encList encIntBin)) encIntBin
      have h1 := length_le_encPair_right (encPair encUnary (encList encIntBin)) encIntBin q.1.1
      have h2 := length_le_encPair_left encPar encHgOuterList q.1
      have h3 := length_le_encPair_left (encPair encPar encHgOuterList) encUnary q
      rw [length_encIntBin] at h1
      dsimp only [encQ, encPar] at *
      omega
    have hstep_pres : ∀ s, (hgClipB q.1.1.1.1 q.1.1.2 s = true ∨ s = hgSafeFallback q.1.1.1.1) →
        hgClipB q.1.1.1.1 q.1.1.2 (hgSafeLoopStep q.1.1 s) = true ∨
        hgSafeLoopStep q.1.1 s = hgSafeFallback q.1.1.1.1 := by
      intro s hs
      unfold hgSafeLoopStep
      dsimp only
      split_ifs with h1
      · exact Or.inl h1
      · exact hs
    have hiter_ok : ∀ i,
        let st := (hgSafeLoopStep q.1.1)^[i] (
          let init := hgInitList q.1.1.1.1 q.1.1.1.2 q.1.2 q.2
          if hgClipB q.1.1.1.1 q.1.1.2 init then init else hgSafeFallback q.1.1.1.1)
        hgClipB q.1.1.1.1 q.1.1.2 st = true ∨ st = hgSafeFallback q.1.1.1.1 := by
      intro i; induction i with
      | zero =>
        dsimp only [Function.iterate_zero_apply]
        split_ifs with h <;> [exact Or.inl h; exact Or.inr rfl]
      | succ i ih => rw [Function.iterate_succ_apply']; exact hstep_pres _ ih
    rcases hiter_ok k with hcb | hfb
    · have hle := hclip_len q.1.1.1.1 q.1.1.2 _ hcb
      have hpow : (q.1.1.1.1 + 1) ^ 3 ≤ ((encQ q).length + 1) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hpow)
        (show q.1.1.2.natAbs.size + 10 ≤ (encQ q).length + 10 by omega)
      omega
    · rw [hfb]
      have hle := length_encHgPhaseList_le (n := q.1.1.1.1) (W := 0)
        (sL := hgSafeFallback q.1.1.1.1)
        (by simp [hgSafeFallback]) (by simp [hgSafeFallback]) (by simp [hgSafeFallback])
        (by simp [hgSafeFallback]) (by simp [hgSafeFallback]) (by simp [hgSafeFallback])
        (by simp [hgSafeFallback])
        (fun z hz => by simp [hgSafeFallback] at hz; omega)
        (fun z hz => by simp [hgSafeFallback] at hz; omega)
        (fun m hm i hi => by
          rcases List.mem_replicate.mp hm with ⟨_, rfl⟩
          cases hi)
        (fun z hz => by simp [hgSafeFallback] at hz; omega)
        (fun pl hpl => by
          rcases List.mem_replicate.mp hpl with ⟨_, rfl⟩
          simp)
      have hpow : (q.1.1.1.1 + 1) ^ 3 ≤ ((encQ q).length + 1) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      have h0 : (0 : ℕ).size + 10 ≤ (encQ q).length + 10 := by simp
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hpow) h0
      omega

private theorem hgSafePhase_eq_hgPhaseList (p : ℕ × List ℤ) (o : HgOuterList)
    (y z : Vector ℤ p.1) (mate : Vector (Option (Fin p.1)) p.1) (r : Fin p.1)
    (hrel : HgOuterRel p.1 o y z mate)
    (hob : HgOuterBound (fun e => decodeCostMatrix p.1 p.2 e + maxAbsList p.2)
      (2 * maxAbsList p.2).toNat y z mate)
    (hr : r ∉ matchedLeft (mateMatching mate)) :
    let M := maxAbsList p.2
    let C := shiftCostList p.1 p.2 M
    hgSafePhase ((p.1, C), 2 * M) o r.val = hgPhaseList p.1 C o r.val := by
  intro M C
  let cShift : Fin p.1 × Fin p.1 → ℤ := fun e => decodeCostMatrix p.1 p.2 e + M
  have hC : ∀ u v : Fin p.1, matGet p.1 C u.val v.val = cShift (u, v) :=
    fun u v => shiftCostList_matGet p.1 p.2 M u v
  have hcb := shiftCost_bounds p.1 p.2
  obtain ⟨htrace, _, _, _⟩ := hgPhaseList_trace hC hcb hrel hob hr
  have hM0 : 0 ≤ M := (maxAbsList_spec p.2).1
  have hW_eq : ((2 * M).toNat : ℤ) = 2 * M := Int.toNat_of_nonneg (by omega)
  have hclip_of_trace : ∀ k ≤ p.1,
      hgClipB p.1 (2 * M) ((hgLoopStepList p.1 C)^[k] (hgInitList p.1 C o r.val)) = true := by
    intro k hk
    have htr := htrace k hk
    unfold hgClipB
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, htr.len_y⟩, htr.len_z⟩, htr.len_mate⟩, htr.len_used⟩,
      htr.len_tree⟩, htr.len_minv⟩, htr.len_path⟩,
      fun z hz => by have := htr.y_bd z hz; omega⟩,
      fun z hz => by have := htr.z_bd z hz; omega⟩,
      fun m hm => by
        cases m with
        | none => simp
        | some i => simp [htr.mate_bd (some i) hm i rfl]⟩,
      fun z hz => by have := htr.minv_bd z hz; omega⟩,
      fun pl hpl => htr.path_bd pl hpl⟩
  have hiter_eq : ∀ k ≤ p.1,
      (hgSafeLoopStep ((p.1, C), 2 * M))^[k] (hgInitList p.1 C o r.val) =
        (hgLoopStepList p.1 C)^[k] (hgInitList p.1 C o r.val) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      unfold hgSafeLoopStep
      have hc := hclip_of_trace (k + 1) hk
      rw [Function.iterate_succ_apply'] at hc
      simp [hc]
  unfold hgSafePhase
  rw [hgPhaseList_eq]
  dsimp only
  have hc0 : hgClipB p.1 (2 * M) (hgInitList p.1 C o r.val) = true :=
    hclip_of_trace 0 (Nat.zero_le _)
  simp only [hc0, ↓reduceIte]
  exact congrArg (fun s => s.1.1) (hiter_eq p.1 (le_refl p.1))

private theorem hgSafeFold_eq (p : ℕ × List ℤ) (k : ℕ) (hk : k ≤ p.1) :
    let M := maxAbsList p.2
    let C := shiftCostList p.1 p.2 M
    let initO : HgOuterList :=
      (((List.range p.1).map (hgRowMinList p.1 C), List.replicate p.1 0), List.replicate p.1 none)
    ((List.range p.1).take k).foldl (hgSafePhase ((p.1, C), 2 * M)) initO =
    ((List.range p.1).take k).foldl (hgPhaseList p.1 C) initO := by
  intro M C initO
  induction k with
  | zero => rfl
  | succ k ih =>
    have htakeN : (List.range p.1).take (k + 1) = (List.range p.1).take k ++ [k] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
    rw [htakeN, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    let cShift : Fin p.1 × Fin p.1 → ℤ := fun e => decodeCostMatrix p.1 p.2 e + M
    have hC : ∀ u v : Fin p.1, matGet p.1 C u.val v.val = cShift (u, v) :=
      fun u v => shiftCostList_matGet p.1 p.2 M u v
    have hcb := shiftCost_bounds p.1 p.2
    let sK := hgRows cShift ((List.finRange p.1).take k)
      (hgStartState (Vector.ofFn (hgRowMin cShift)) (Vector.replicate p.1 0)
        (Vector.replicate p.1 none))
    obtain ⟨hrelK, hobK, hmlK⟩ := hgRowsList_trace hC hcb k (by omega)
    have hfree : (⟨k, hk⟩ : Fin p.1) ∉ matchedLeft (mateMatching sK.mate) := by
      rw [hmlK, List.mem_toFinset]
      intro hmem
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      have hj_lt : j < k := by have := List.length_take_le k (List.finRange p.1); omega
      have hget : ((List.finRange p.1).take k)[j]'hj = ⟨j, by omega⟩ := by simp
      rw [hget] at hjeq
      have : j = k := congrArg Fin.val hjeq
      omega
    exact hgSafePhase_eq_hgPhaseList p _ sK.y sK.z sK.mate ⟨k, hk⟩ hrelK hobK hfree

private theorem hungarianDualList_polyTime_core :
    ComputableInPolyTime (fun p : ℕ × List ℤ =>
      let M := maxAbsList p.2
      let C := shiftCostList p.1 p.2 M
      hgRunShifted p.1 C)
      (encPair encUnary (encList encIntBin)) (encPair (encList encIntBin) (encList encIntBin)) := by
  let encIn := encPair encUnary (encList encIntBin)
  let Mfn (p : ℕ × List ℤ) : ℤ := maxAbsList p.2
  let Cfn (p : ℕ × List ℤ) : List ℤ := shiftCostList p.1 p.2 (Mfn p)
  have hM_poly : ComputableInPolyTime Mfn encIn encIntBin :=
    maxAbsList_polyTime.comp (ComputableInPolyTime.snd encUnary (encList encIntBin))
  have hC_poly : ComputableInPolyTime Cfn encIn (encList encIntBin) :=
    shiftCostList_polyTime.comp (ComputableInPolyTime.id'.prod hM_poly)
  let maxW (p : ℕ × List ℤ) : ℕ := (2 * maxAbsList p.2).toNat
  have hW_size_le : ∀ p : ℕ × List ℤ, (maxW p).size ≤ (encIn p).length + 2 := by
    intro p
    have hM := maxAbsList_mem_or_zero p.2
    have hna : maxW p = 2 * (maxAbsList p.2).natAbs := by
      have hM0 := (maxAbsList_spec p.2).1
      dsimp only [maxW]; omega
    rw [hna]
    have hMsz : (maxAbsList p.2).natAbs.size ≤ (encIn p).length := by
      rcases hM with h0 | ⟨z, hz, hval⟩
      · simp [h0]
      · rw [hval, Int.natAbs_abs]
        have h1 := SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encList encIntBin)
          p.2 z hz
        rw [length_encIntBin] at h1
        have h2 := length_le_encPair_right encUnary (encList encIntBin) p
        dsimp only [encIn]
        omega
    cases h : (maxAbsList p.2).natAbs with
    | zero => simp
    | succ k =>
      have hsz : (2 * (k + 1)).size ≤ (k + 1).size + 1 := by
        rw [Nat.size_le]
        have hlt := Nat.lt_size_self (k + 1)
        calc 2 * (k + 1) < 2 * 2 ^ (k + 1).size := by omega
          _ = 2 ^ ((k + 1).size + 1) := by ring
      rw [h] at hMsz; omega
  have hn_le : ∀ p : ℕ × List ℤ, p.1 ≤ (encIn p).length := fun p => by
    have h := length_le_encPair_left encUnary (encList encIntBin) p
    simp only [encUnary_apply, List.length_replicate] at h
    exact h
  have hinit_p : ComputableInPolyTime
      (fun p : ℕ × List ℤ =>
        (((List.range p.1).map (hgRowMinList p.1 (Cfn p)), List.replicate p.1 (0 : ℤ)),
          List.replicate p.1 (none : Option ℕ)))
      encIn encHgOuterList := by
    let encInN := encPair encIn encUnary
    have hIdQ : ComputableInPolyTime (fun q : (ℕ × List ℤ) × ℕ => q) encInN encInN := .id'
    have hQP := hg_fst hIdQ
    have hQn := hg_fst hQP
    have hQu := hg_snd hIdQ
    have hPn : ComputableInPolyTime (fun p : ℕ × List ℤ => p.1) encIn encUnary :=
      ComputableInPolyTime.fst encUnary (encList encIntBin)
    have hy0 : ComputableInPolyTime
        (fun p : ℕ × List ℤ => (List.range p.1).map (hgRowMinList p.1 (Cfn p)))
        encIn (encList encIntBin) :=
      ComputableInPolyTime.mapWithInput (hg_range hPn)
        ((hgRowMinList_polyTime.comp ((hQn.prod (hC_poly.comp hQP)).prod hQu)).of_enc_eq
          fun _ => rfl)
    exact (hy0.prod (ComputableInPolyTime.replicate hPn (.const (0 : ℤ)))).prod
      (ComputableInPolyTime.replicate hPn (.const (none : Option ℕ)))
  have hpar_p : ComputableInPolyTime (fun p : ℕ × List ℤ => ((p.1, Cfn p), 2 * Mfn p))
      encIn (encPair (encPair encUnary (encList encIntBin)) encIntBin) :=
    ((ComputableInPolyTime.fst encUnary (encList encIntBin)).prod hC_poly).prod
      (hg_intMul (.const 2) hM_poly)
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List ℤ =>
        ((List.range p.1).foldl (hgSafePhase ((p.1, Cfn p), 2 * Mfn p))
          (((List.range p.1).map (hgRowMinList p.1 (Cfn p)), List.replicate p.1 0),
            List.replicate p.1 none)).1)
      encIn (encPair (encList encIntBin) (encList encIntBin)) := by
    refine (ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encHgOuterList)
        (encL := encList encUnary)
        (encP := encPair (encPair encUnary (encList encIntBin)) encIntBin)
        (par := fun p => ((p.1, Cfn p), 2 * Mfn p))
        (list := fun p => List.range p.1)
        (init := fun p =>
          (((List.range p.1).map (hgRowMinList p.1 (Cfn p)), List.replicate p.1 0),
            List.replicate p.1 none))
        (step := hgSafePhase) hpar_p (by polytime) hinit_p hgSafePhase_polyTime
        (B := fun p => 20 * ((encIn p).length + 1) ^ 2 +
          20 * (encIn p).length * ((encIn p).length + 3) + 10)
        ((((PolyBounded.const 20).mul ((PolyBounded.self.add (.const 1)).pow 2)).add
          (((PolyBounded.const 20).mul .self).mul (PolyBounded.self.add (.const 3)))).add
          (.const 10)) ?_)
    intro p i hi
    have hi_le : i ≤ p.1 := by simpa using hi
    rw [hgSafeFold_eq p i hi_le]
    let M := maxAbsList p.2
    let C := shiftCostList p.1 p.2 M
    let cShift : Fin p.1 × Fin p.1 → ℤ := fun e => decodeCostMatrix p.1 p.2 e + M
    have hC : ∀ u v : Fin p.1, matGet p.1 C u.val v.val = cShift (u, v) :=
      fun u v => shiftCostList_matGet p.1 p.2 M u v
    have hcb := shiftCost_bounds p.1 p.2
    obtain ⟨hrelK, hobK, _⟩ := hgRowsList_trace hC hcb i hi_le
    set oL := ((List.range p.1).take i).foldl (hgPhaseList p.1 C)
      (((List.range p.1).map (hgRowMinList p.1 C), List.replicate p.1 0), List.replicate p.1 none)
    have hy_bd : ∀ z ∈ oL.1.1, 0 ≤ z ∧ z ≤ ((maxW p : ℕ) : ℤ) := fun z hz => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
      have hk' : k < p.1 := by rw [hrelK.len_y] at hk; exact hk
      have hget := getD_of_lt oL.1.1 0 hk
      rw [← hget, hrelK.eq_y ⟨k, hk'⟩]; exact hobK.y_bounds ⟨k, hk'⟩
    have hz_bd : ∀ z ∈ oL.1.2, -((maxW p : ℕ) : ℤ) ≤ z ∧ z ≤ 0 := fun z hz => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
      have hk' : k < p.1 := by rw [hrelK.len_z] at hk; exact hk
      have hget := getD_of_lt oL.1.2 0 hk
      rw [← hget, hrelK.eq_z ⟨k, hk'⟩]; exact hobK.z_bounds ⟨k, hk'⟩
    have hm_bd : ∀ m ∈ oL.2, ∀ u, m = some u → u < p.1 := fun m hm u hu => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
      have hk' : k < p.1 := by rw [hrelK.len_mate] at hk; exact hk
      have hget := getD_of_lt oL.2 none hk
      rw [← hget, hrelK.eq_mate ⟨k, hk'⟩] at hu
      let sI := hgRows cShift ((List.finRange p.1).take i)
        (hgStartState (Vector.ofFn (hgRowMin cShift)) (Vector.replicate p.1 0)
          (Vector.replicate p.1 none))
      cases hv : vget sI.mate ⟨k, hk'⟩ with
      | none => change (Option.map Fin.val (vget sI.mate ⟨k, hk'⟩)) = some u at hu; simp [hv] at hu
      | some v =>
        change (Option.map Fin.val (vget sI.mate ⟨k, hk'⟩)) = some u at hu
        simp only [hv, Option.map_some, Option.some.injEq] at hu; subst hu; exact v.isLt
    have hlen := length_encHgOuterList_le hrelK.len_y hrelK.len_z hrelK.len_mate hy_bd hz_bd hm_bd
    have h1 := hn_le p
    have h2 := hW_size_le p
    nlinarith
  refine hfold.of_enc_eq fun p => ?_
  congr 1
  rw [hgRunShifted_eq]
  have htake : (List.range p.1).take p.1 = List.range p.1 := List.take_of_length_le (by simp)
  have hfinal := hgSafeFold_eq p p.1 (le_refl p.1)
  rw [htake] at hfinal
  exact congrArg Prod.fst hfinal.symm

/-- **Polynomial-time computability of Hungarian dual potentials (`hungarianDualList`)**. -/
theorem hungarianDualList_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℤ => hungarianDualList p.1 p.2)
      (encPair encUnary (encList encIntBin)) (encPair (encList encIntBin) (encList encIntBin)) := by
  simp_rw [hungarianDualList_eq]
  have hM : ComputableInPolyTime (fun p : ℕ × List ℤ => maxAbsList p.2)
      (encPair encUnary (encList encIntBin)) encIntBin :=
    maxAbsList_polyTime.comp (ComputableInPolyTime.snd encUnary (encList encIntBin))
  have hcore := hungarianDualList_polyTime_core
  have hy : ComputableInPolyTime
      (fun p : ℕ × List ℤ =>
        (hgRunShifted p.1 (shiftCostList p.1 p.2 (maxAbsList p.2))).1.map (· - maxAbsList p.2))
      (encPair encUnary (encList encIntBin)) (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.fst _ _).comp hcore)
      (hg_intSub (by polytime) (hM.comp (by polytime)))
  exact hy.prod ((ComputableInPolyTime.snd _ _).comp hcore)

end HungarianPolyTime

end Papers.arxiv_2409_16173
