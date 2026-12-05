module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Mehlhorn, "Maximizing Nash Social
   Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case", arXiv:2411.06924,
   https://arxiv.org/abs/2411.06924. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06924.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Raw Computational Representation of Half-Integer 2-Value Instances

This module defines `RawHalfIntInstance`, its canonical binary/unary bitstring encoding
`encRawHalfIntInstance` (`q = ⌊s⌋` encoded in binary `encNat`, agent count `numAgents` in unary
`encUnary`, and `heavyTable : List (List Bool)`), the functional list-update primitive `listSetD`,
exact bridge lemmas to `HalfIntInstance` / `BundleAllocation` / `HeavyAlloc`, and native multitape
Turing machine `ComputableInPolyTime` certificates for all basic queries (`isHeavyAt`,
`isHeavyGoodAt`, `hdegAt`, `ldegAt`, `doubledValAt`).

## Main definitions

* `Papers.arxiv_2411_06924.RawHalfIntInstance`: concrete executable instance representation.
* `Papers.arxiv_2411_06924.encRawHalfIntInstance`: canonical strongly-polynomial encoding.
* `Papers.arxiv_2411_06924.listSetD`: functional polynomial-time list update.

## Main results

* `Papers.arxiv_2411_06924.RawHalfIntInstance.toBundleAllocation_isHeavyRespecting`,
  `toBundleAllocation_hdeg`, `toBundleAllocation_ldeg`, `toBundleAllocation_doubledVal`: exact
  bridges between list assignments and `HalfIntInstance` bundle allocations.
* `Papers.arxiv_2411_06924.computableInPolyTime_rawDoubledValAt`: native polynomial-time
  certificate for binary bundle-value evaluation.
-/

namespace Papers.arxiv_2411_06924

public section

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM

/-! ### 1. Raw instance representation and polynomial-time list-update primitive -/

/-- Concrete executable representation of a half-integer 2-value instance (`s = q + 1/2`):
`q` is encoded in binary (`encNat`), `numAgents` is the unary agent count `n`, and `heavyTable`
has `m` rows (one per good), where entry `(heavyTable.getD g []).getD a false` records whether
agent `a` values good `g` heavily (`s`). -/
@[ext]
structure RawHalfIntInstance where
  /-- Integer part `q = ⌊s⌋` (`s = q + 1/2`), encoded in binary. -/
  q : ℕ
  /-- Number of agents `n`. -/
  numAgents : ℕ
  /-- Good-by-agent Boolean adjacency table (`m` rows of length `n`). -/
  heavyTable : List (List Bool)
  deriving DecidableEq

/-- Canonical encoding of `RawHalfIntInstance`: `q` in binary `encNat`, `numAgents` in unary
`encUnary`, and `heavyTable` in `encList (encList encBool)`. -/
def encRawHalfIntInstance : RawHalfIntInstance ↪ List Bool :=
  Function.Embedding.trans
    ⟨fun raw => (raw.q, (raw.numAgents, raw.heavyTable)), by
      intro a b h
      cases a; cases b
      injection h with hq hr
      injection hr with hn ht
      subst hq; subst hn; subst ht; rfl⟩
    (encPair encNat (encPair encUnary (encList (encList encBool))))

/-- Polynomial-time-friendly functional list update at index `idx` (using default `d` only for
unreachable out-of-range reads). -/
@[expose] def listSetD {α : Type} (d : α) (l : List α) (idx : ℕ) (val : α) : List α :=
  (List.range l.length).map fun j => if j == idx then val else l.getD j d

theorem listSetD_length {α : Type} (d : α) (l : List α) (idx : ℕ) (val : α) :
    (listSetD d l idx val).length = l.length := by
  simp [listSetD]

theorem listSetD_getD {α : Type} (d : α) (l : List α) (idx : ℕ) (val : α) {j : ℕ}
    (hj : j < l.length) :
    (listSetD d l idx val).getD j d = if j = idx then val else l.getD j d := by
  rw [listSetD, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
  simp only [beq_iff_eq]

theorem mem_listSetD {α : Type} {d : α} {l : List α} {idx : ℕ} {val x : α}
    (hx : x ∈ listSetD d l idx val) : x = val ∨ x ∈ l := by
  rcases List.mem_map.1 hx with ⟨j, hj, rfl⟩
  have hlt : j < l.length := List.mem_range.1 hj
  by_cases h : j = idx
  · left; simp [h]
  · right; simp only [beq_iff_eq, h, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt

/-- Functional list update `listSetD` is computable in polynomial time. -/
theorem computableInPolyTime_listSetD {α : Type} {encA : α ↪ List Bool} (d : α) :
    ComputableInPolyTime (fun p : (List α × ℕ) × α => listSetD d p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encA) encUnary) encA) (encList encA) := by
  let encP := encPair (encPair (encList encA) encUnary) encA
  have hl : ComputableInPolyTime (fun p : (List α × ℕ) × α => p.1.1) encP (encList encA) :=
    (ComputableInPolyTime.fst (encList encA) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encList encA) encUnary) encA)
  have hidx : ComputableInPolyTime (fun p : (List α × ℕ) × α => p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd (encList encA) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encList encA) encUnary) encA)
  have hval : ComputableInPolyTime (fun p : (List α × ℕ) × α => p.2) encP encA :=
    ComputableInPolyTime.snd (encPair (encList encA) encUnary) encA
  apply ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length encA).comp hl))
  let encQ := encPair encP encUnary
  have hj : ComputableInPolyTime (fun q : ((List α × ℕ) × α) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd encP encUnary
  have hidx' : ComputableInPolyTime (fun q : ((List α × ℕ) × α) × ℕ => q.1.1.2) encQ encUnary :=
    hidx.comp (ComputableInPolyTime.fst encP encUnary)
  have hval' : ComputableInPolyTime (fun q : ((List α × ℕ) × α) × ℕ => q.1.2) encQ encA :=
    hval.comp (ComputableInPolyTime.fst encP encUnary)
  have hl' : ComputableInPolyTime (fun q : ((List α × ℕ) × α) × ℕ => q.1.1.1) encQ (encList encA) :=
    hl.comp (ComputableInPolyTime.fst encP encUnary)
  have hget : ComputableInPolyTime
      (fun q : ((List α × ℕ) × α) × ℕ => q.1.1.1.getD q.2 d) encQ encA :=
    (ComputableInPolyTime.listGetD (encA := encA) d).comp (hl'.prod hj)
  exact (hj.beq hidx').ite hval' hget

namespace RawHalfIntInstance

/-- Doubled value `2q + 1` of a heavy good. -/
@[expose] def heavyDoubled (raw : RawHalfIntInstance) : ℕ := 2 * raw.q + 1

/-- Whether agent `a` values good `g` heavily (`s`). -/
@[expose] def isHeavyAt (raw : RawHalfIntInstance) (a g : ℕ) : Bool :=
  (raw.heavyTable.getD g []).getD a false

/-- Whether good `g` is valued heavily by at least one agent `a < raw.numAgents`. -/
@[expose] def isHeavyGoodAt (raw : RawHalfIntInstance) (g : ℕ) : Bool :=
  (List.range raw.numAgents).any fun a => raw.isHeavyAt a g

/-- Number of heavy goods assigned to agent `a` under `assign` (entries equal to `raw.numAgents`
are treated as unassigned). -/
@[expose] def hdegAt (raw : RawHalfIntInstance) (assign : List ℕ) (a : ℕ) : ℕ :=
  (List.range raw.heavyTable.length).countP fun g =>
    raw.isHeavyGoodAt g && (assign.getD g raw.numAgents == a)

/-- Number of light goods assigned to agent `a` under `assign`. -/
@[expose] def ldegAt (raw : RawHalfIntInstance) (assign : List ℕ) (a : ℕ) : ℕ :=
  (List.range raw.heavyTable.length).countP fun g =>
    !raw.isHeavyGoodAt g && (assign.getD g raw.numAgents == a)

/-- Doubled bundle value `(2q + 1) * hdeg + 2 * ldeg` of agent `a` under `assign`. -/
@[expose] def doubledValAt (raw : RawHalfIntInstance) (assign : List ℕ) (a : ℕ) : ℕ :=
  raw.heavyDoubled * raw.hdegAt assign a + 2 * raw.ldegAt assign a

/-- Canonical `HalfIntInstance` determined by a `RawHalfIntInstance` with `1 ≤ raw.q`. -/
@[expose] def toHalfIntInstance (raw : RawHalfIntInstance) (hq : 1 ≤ raw.q) :
    HalfIntInstance raw.numAgents raw.heavyTable.length where
  q := raw.q
  hq := hq
  isHeavy a g := raw.isHeavyAt a.1 g.1

/-- Canonical `BundleAllocation` induced by an agent-assignment list `assign` of length `m`
(with out-of-range fallback `0`). -/
def toBundleAllocation (raw : RawHalfIntInstance) (hn : 0 < raw.numAgents) (assign : List ℕ) :
    BundleAllocation raw.numAgents raw.heavyTable.length :=
  BundleAllocation.ofAssignment fun g =>
    if h : assign.getD g.1 raw.numAgents < raw.numAgents then
      ⟨assign.getD g.1 raw.numAgents, h⟩
    else ⟨0, hn⟩

/-- Predicate expressing that `assign` is a valid complete heavy-respecting assignment list. -/
@[expose] def IsValidAssign (raw : RawHalfIntInstance) (assign : List ℕ) : Prop :=
  assign.length = raw.heavyTable.length ∧
  (∀ g < raw.heavyTable.length, assign.getD g raw.numAgents < raw.numAgents) ∧
  (∀ g < raw.heavyTable.length, raw.isHeavyGoodAt g = true →
    raw.isHeavyAt (assign.getD g raw.numAgents) g = true)

theorem heavyDoubled_eq_two_mul_add_one (raw : RawHalfIntInstance) :
    raw.heavyDoubled = 2 * raw.q + 1 := rfl

theorem isHeavyGoodAt_eq (raw : RawHalfIntInstance) (g : ℕ) :
    raw.isHeavyGoodAt g = (List.range raw.numAgents).any (fun a => raw.isHeavyAt a g) := rfl

theorem hdegAt_eq_countP (raw : RawHalfIntInstance) (assign : List ℕ) (a : ℕ) :
    raw.hdegAt assign a =
      (List.range raw.heavyTable.length).countP
        (fun g => raw.isHeavyGoodAt g && (assign.getD g raw.numAgents == a)) := rfl

theorem ldegAt_eq_countP (raw : RawHalfIntInstance) (assign : List ℕ) (a : ℕ) :
    raw.ldegAt assign a =
      (List.range raw.heavyTable.length).countP
        (fun g => !raw.isHeavyGoodAt g && (assign.getD g raw.numAgents == a)) := rfl

theorem doubledValAt_eq_mul_add (raw : RawHalfIntInstance) (assign : List ℕ) (a : ℕ) :
    raw.doubledValAt assign a =
      raw.heavyDoubled * raw.hdegAt assign a + 2 * raw.ldegAt assign a := rfl

theorem toHalfIntInstance_heavyDoubled (raw : RawHalfIntInstance) (hq : 1 ≤ raw.q) :
    (raw.toHalfIntInstance hq).heavyDoubled = raw.heavyDoubled := by
  simp [toHalfIntInstance, HalfIntInstance.heavyDoubled_eq_two_mul_add_one, heavyDoubled]

theorem toHalfIntInstance_isHeavyGood_iff (raw : RawHalfIntInstance) (hq : 1 ≤ raw.q)
    (g : Fin raw.heavyTable.length) :
    (raw.toHalfIntInstance hq).IsHeavyGood g ↔ raw.isHeavyGoodAt g.1 = true := by
  simp only [HalfIntInstance.isHeavyGood_iff, toHalfIntInstance, isHeavyGoodAt, List.any_eq_true,
    List.mem_range]
  exact ⟨fun ⟨a, ha⟩ => ⟨a.1, a.2, ha⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩

theorem isValidAssign_mem_lt {raw : RawHalfIntInstance} {assign : List ℕ}
    (hv : raw.IsValidAssign assign) {a : ℕ} (ha : a ∈ assign) : a < raw.numAgents := by
  rcases List.getElem_of_mem ha with ⟨g, hg, rfl⟩
  have hlt : g < raw.heavyTable.length := hv.1 ▸ hg
  have := hv.2.1 g hlt
  rwa [List.getD_eq_getElem _ _ hg] at this

theorem toBundleAllocation_mem_iff {raw : RawHalfIntInstance} (hn : 0 < raw.numAgents)
    {assign : List ℕ} (hv : raw.IsValidAssign assign) (v : Fin raw.numAgents)
    (g : Fin raw.heavyTable.length) :
    g ∈ (raw.toBundleAllocation hn assign).bundle v ↔ assign.getD g.1 raw.numAgents = v.1 := by
  rw [toBundleAllocation, BundleAllocation.mem_ofAssignment, dite_eq_left (hv.2.1 g.1 g.2)]
  exact ⟨congrArg Fin.val, fun h => Fin.ext h⟩

theorem toBundleAllocation_isHeavyRespecting {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q)
    {hn : 0 < raw.numAgents} {assign : List ℕ} (hv : raw.IsValidAssign assign) :
    (raw.toHalfIntInstance hq).IsHeavyRespecting (raw.toBundleAllocation hn assign) := by
  refine ⟨BundleAllocation.isComplete_ofAssignment _, ?_⟩
  intro i g hgi hhg
  have hown := BundleAllocation.mem_ofAssignment.1 hgi
  have hlt := hv.2.1 g.1 g.2
  simp only [dite_eq_left hlt] at hown
  have hhg' : raw.isHeavyGoodAt g.1 = true := (raw.toHalfIntInstance_isHeavyGood_iff hq g).1 hhg
  have hact := hv.2.2 g.1 g.2 hhg'
  have hi_eq : assign.getD g.1 raw.numAgents = i.1 := congrArg Fin.val hown
  rw [toHalfIntInstance]; dsimp only; rw [← hi_eq]; exact hact

theorem toBundleAllocation_hdeg {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q)
    {hn : 0 < raw.numAgents} {assign : List ℕ} (hv : raw.IsValidAssign assign)
    (a : Fin raw.numAgents) :
    (raw.toHalfIntInstance hq).hdeg (raw.toBundleAllocation hn assign) a =
      raw.hdegAt assign a.1 := by
  simp only [HalfIntInstance.hdeg_eq_card, hdegAt]
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range raw.heavyTable.length).filter fun g =>
      raw.isHeavyGoodAt g && (assign.getD g raw.numAgents == a.1)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun g _ => g.1) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
  · intro g hg
    obtain ⟨hgb, hgh⟩ := Finset.mem_inter.1 hg
    have hown := BundleAllocation.mem_ofAssignment.1 hgb
    have hlt := hv.2.1 g.1 g.2
    simp only [dite_eq_left hlt] at hown
    have hhg' := (raw.toHalfIntInstance_isHeavyGood_iff hq g).1
      ((HalfIntInstance.mem_heavyGoods _).1 hgh)
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    exact ⟨g.2, hhg', congrArg Fin.val hown⟩
  · intro g hg
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      beq_iff_eq] at hg
    refine ⟨⟨g, hg.1⟩, Finset.mem_inter.2 ⟨?_, ?_⟩, rfl⟩
    · rw [toBundleAllocation, BundleAllocation.mem_ofAssignment]
      have hlt := hv.2.1 g hg.1
      simp only [dite_eq_left hlt]
      exact Fin.ext hg.2.2
    · exact (HalfIntInstance.mem_heavyGoods _).2
        ((raw.toHalfIntInstance_isHeavyGood_iff hq ⟨g, hg.1⟩).2 hg.2.1)

theorem toBundleAllocation_ldeg {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q)
    {hn : 0 < raw.numAgents} {assign : List ℕ} (hv : raw.IsValidAssign assign)
    (a : Fin raw.numAgents) :
    (raw.toHalfIntInstance hq).ldeg (raw.toBundleAllocation hn assign) a =
      raw.ldegAt assign a.1 := by
  simp only [HalfIntInstance.ldeg_eq_card, ldegAt]
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range raw.heavyTable.length).filter fun g =>
      !raw.isHeavyGoodAt g && (assign.getD g raw.numAgents == a.1)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun g _ => g.1) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
  · intro g hg
    obtain ⟨hgb, hgl⟩ := Finset.mem_inter.1 hg
    have hown := BundleAllocation.mem_ofAssignment.1 hgb
    have hlt := hv.2.1 g.1 g.2
    simp only [dite_eq_left hlt] at hown
    have hnh : ¬ (raw.toHalfIntInstance hq).IsHeavyGood g :=
      (raw.toHalfIntInstance hq).isLightGood_iff_not_isHeavyGood.1
        ((HalfIntInstance.mem_lightGoods _).1 hgl)
    have hnh' : raw.isHeavyGoodAt g.1 = false := by
      cases h : raw.isHeavyGoodAt g.1
      · rfl
      · exact absurd ((raw.toHalfIntInstance_isHeavyGood_iff hq g).2 h) hnh
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq]
    exact ⟨g.2, hnh', congrArg Fin.val hown⟩
  · intro g hg
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq] at hg
    refine ⟨⟨g, hg.1⟩, Finset.mem_inter.2 ⟨?_, ?_⟩, rfl⟩
    · rw [toBundleAllocation, BundleAllocation.mem_ofAssignment]
      have hlt := hv.2.1 g hg.1
      simp only [dite_eq_left hlt]
      exact Fin.ext hg.2.2
    · apply (HalfIntInstance.mem_lightGoods _).2
      rw [HalfIntInstance.isLightGood_iff_not_isHeavyGood]
      intro hh
      have := (raw.toHalfIntInstance_isHeavyGood_iff hq ⟨g, hg.1⟩).1 hh
      rw [hg.2.1] at this; exact Bool.false_ne_true this

theorem toBundleAllocation_doubledVal {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q)
    {hn : 0 < raw.numAgents} {assign : List ℕ} (hv : raw.IsValidAssign assign)
    (a : Fin raw.numAgents) :
    (raw.toHalfIntInstance hq).doubledVal (raw.toBundleAllocation hn assign) a =
      raw.doubledValAt assign a.1 := by
  simp only [HalfIntInstance.doubledVal_eq_mul_add, doubledValAt]
  rw [raw.toHalfIntInstance_heavyDoubled hq, raw.toBundleAllocation_hdeg hq hv a,
    raw.toBundleAllocation_ldeg hq hv a]

/-- Heavy allocation induced by a valid assignment list `assign`. -/
@[expose] def toHeavyAlloc (raw : RawHalfIntInstance) (hq : 1 ≤ raw.q) {assign : List ℕ}
    (hv : raw.IsValidAssign assign) :
    HeavyAlloc (raw.toHalfIntInstance hq) where
  owner g := ⟨assign.getD g.1.1 raw.numAgents, hv.2.1 g.1.1 g.1.2⟩
  heavy_mem g := hv.2.2 g.1.1 g.1.2 ((raw.toHalfIntInstance_isHeavyGood_iff hq g.1).1 g.2)

theorem toHeavyAlloc_owner_val {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q) {assign : List ℕ}
    (hv : raw.IsValidAssign assign)
    (g : { g : Fin raw.heavyTable.length // (raw.toHalfIntInstance hq).IsHeavyGood g }) :
    ((raw.toHeavyAlloc hq hv).owner g).1 = assign.getD g.1.1 raw.numAgents := rfl

theorem toHeavyAlloc_eq_ofBundle {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q)
    {hn : 0 < raw.numAgents} {assign : List ℕ} (hv : raw.IsValidAssign assign) :
    raw.toHeavyAlloc hq hv =
      HeavyAlloc.ofBundle (raw.toBundleAllocation hn assign)
        (raw.toBundleAllocation_isHeavyRespecting hq hv) := by
  ext g
  symm
  apply congrArg Fin.val
  rw [HeavyAlloc.ofBundle_owner_eq_iff]
  rw [toBundleAllocation, BundleAllocation.mem_ofAssignment]
  simp only [dite_eq_left (hv.2.1 g.1.1 g.1.2), toHeavyAlloc]

theorem toHeavyAlloc_hdeg {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q)
    {hn : 0 < raw.numAgents} {assign : List ℕ} (hv : raw.IsValidAssign assign)
    (a : Fin raw.numAgents) :
    (raw.toHeavyAlloc hq hv).hdeg a = raw.hdegAt assign a.1 := by
  rw [raw.toHeavyAlloc_eq_ofBundle hq (hn := hn) hv, HeavyAlloc.ofBundle_hdeg,
    raw.toBundleAllocation_hdeg hq hv a]

theorem hdegAt_le_length (raw : RawHalfIntInstance) (assign : List ℕ) (a : ℕ) :
    raw.hdegAt assign a ≤ raw.heavyTable.length := by
  dsimp only [hdegAt]
  exact le_trans List.countP_le_length (by simp)

theorem sum_hdegAt_le (raw : RawHalfIntInstance) {assign : List ℕ} (hn : 0 < raw.numAgents)
    (hv : raw.IsValidAssign assign) :
    (∑ a : Fin raw.numAgents, raw.hdegAt assign a.1) ≤ raw.heavyTable.length := by
  let raw1 : RawHalfIntInstance := { raw with q := 1 }
  have hv1 : raw1.IsValidAssign assign := hv
  have h1 : ∑ a : Fin raw.numAgents, raw.hdegAt assign a.1 =
      (raw1.toHalfIntInstance le_rfl).heavyGoods.card := by
    have := (raw1.toHalfIntInstance le_rfl).sum_hdeg_eq_card_heavyGoods
      (raw1.toBundleAllocation_isHeavyRespecting le_rfl (hn := hn) hv1).1
    rw [← this]
    exact Finset.sum_congr rfl fun a _ =>
      (raw1.toBundleAllocation_hdeg le_rfl hv1 a).symm
  rw [h1]
  exact le_trans (Finset.card_le_univ _) (by simp [raw1])

end RawHalfIntInstance

/-- Convert any abstract `HalfIntInstance n m` into its canonical `RawHalfIntInstance`. -/
def HalfIntInstance.toRaw {n m : ℕ} (I : HalfIntInstance n m) : RawHalfIntInstance where
  q := I.q
  numAgents := n
  heavyTable := (List.finRange m).map fun g => (List.finRange n).map fun a => I.isHeavy a g

theorem HalfIntInstance.toRaw_numAgents {n m : ℕ} (I : HalfIntInstance n m) :
    I.toRaw.numAgents = n := by
  simp [HalfIntInstance.toRaw]

theorem HalfIntInstance.toRaw_heavyTable_length {n m : ℕ} (I : HalfIntInstance n m) :
    I.toRaw.heavyTable.length = m := by
  simp [HalfIntInstance.toRaw]

theorem HalfIntInstance.toRaw_isHeavyAt {n m : ℕ} (I : HalfIntInstance n m)
    (a : Fin n) (g : Fin m) :
    I.toRaw.isHeavyAt a.1 g.1 = I.isHeavy a g := by
  dsimp only [RawHalfIntInstance.isHeavyAt, HalfIntInstance.toRaw]
  have hg : g.1 < ((List.finRange m).map fun g =>
      (List.finRange n).map fun a => I.isHeavy a g).length := by simp [g.2]
  rw [List.getD_eq_getElem _ _ hg, List.getElem_map, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]
  have ha : a.1 < ((List.finRange n).map fun a => I.isHeavy a g).length := by simp [a.2]
  rw [List.getD_eq_getElem _ _ ha, List.getElem_map, List.getElem_finRange]
  simp

/-! ### 2. Basic `ComputableInPolyTime` projections and primitives on `RawHalfIntInstance` -/

private theorem computableInPolyTime_rawUnpack :
    ComputableInPolyTime
      (fun raw : RawHalfIntInstance => (raw.q, (raw.numAgents, raw.heavyTable)))
      encRawHalfIntInstance
      (encPair encNat (encPair encUnary (encList (encList encBool)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem computableInPolyTime_rawQ :
    ComputableInPolyTime RawHalfIntInstance.q encRawHalfIntInstance encNat :=
  (ComputableInPolyTime.fst encNat (encPair encUnary (encList (encList encBool)))).comp
    computableInPolyTime_rawUnpack

theorem computableInPolyTime_rawNumAgents :
    ComputableInPolyTime RawHalfIntInstance.numAgents encRawHalfIntInstance encUnary :=
  ((ComputableInPolyTime.fst encUnary (encList (encList encBool))).comp
    (ComputableInPolyTime.snd encNat (encPair encUnary (encList (encList encBool))))).comp
    computableInPolyTime_rawUnpack

theorem computableInPolyTime_rawHeavyTable :
    ComputableInPolyTime RawHalfIntInstance.heavyTable encRawHalfIntInstance
      (encList (encList encBool)) :=
  ((ComputableInPolyTime.snd encUnary (encList (encList encBool))).comp
    (ComputableInPolyTime.snd encNat (encPair encUnary (encList (encList encBool))))).comp
    computableInPolyTime_rawUnpack

theorem computableInPolyTime_rawNumGoods :
    ComputableInPolyTime (fun raw : RawHalfIntInstance => raw.heavyTable.length)
      encRawHalfIntInstance encUnary :=
  (ComputableInPolyTime.length (encList encBool)).comp computableInPolyTime_rawHeavyTable

theorem computableInPolyTime_rawHeavyDoubled :
    ComputableInPolyTime RawHalfIntInstance.heavyDoubled encRawHalfIntInstance encNat := by
  unfold RawHalfIntInstance.heavyDoubled
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) computableInPolyTime_rawQ)
    (ComputableInPolyTime.const 1)

theorem computableInPolyTime_rawIsHeavyAt :
    ComputableInPolyTime
      (fun p : (RawHalfIntInstance × ℕ) × ℕ => p.1.1.isHeavyAt p.1.2 p.2)
      (encPair (encPair encRawHalfIntInstance encUnary) encUnary) encBool := by
  unfold RawHalfIntInstance.isHeavyAt
  let encP := encPair (encPair encRawHalfIntInstance encUnary) encUnary
  have ht : ComputableInPolyTime
      (fun p : (RawHalfIntInstance × ℕ) × ℕ => p.1.1.heavyTable) encP
      (encList (encList encBool)) :=
    computableInPolyTime_rawHeavyTable.comp
      ((ComputableInPolyTime.fst encRawHalfIntInstance encUnary).comp
        (ComputableInPolyTime.fst (encPair encRawHalfIntInstance encUnary) encUnary))
  have ha : ComputableInPolyTime (fun p : (RawHalfIntInstance × ℕ) × ℕ => p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd encRawHalfIntInstance encUnary).comp
      (ComputableInPolyTime.fst (encPair encRawHalfIntInstance encUnary) encUnary)
  have hg : ComputableInPolyTime (fun p : (RawHalfIntInstance × ℕ) × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd (encPair encRawHalfIntInstance encUnary) encUnary
  have hrow := (ComputableInPolyTime.listGetD (encA := encList encBool) []).comp (ht.prod hg)
  exact (ComputableInPolyTime.listGetD (encA := encBool) false).comp (hrow.prod ha)

theorem computableInPolyTime_rawIsHeavyGoodAt :
    ComputableInPolyTime
      (fun p : RawHalfIntInstance × ℕ => p.1.isHeavyGoodAt p.2)
      (encPair encRawHalfIntInstance encUnary) encBool := by
  unfold RawHalfIntInstance.isHeavyGoodAt
  let encP := encPair encRawHalfIntInstance encUnary
  apply ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.range.comp
      (computableInPolyTime_rawNumAgents.comp (ComputableInPolyTime.fst _ _)))
  let encQ := encPair encP encUnary
  have hraw : ComputableInPolyTime (fun q : (RawHalfIntInstance × ℕ) × ℕ => q.1.1) encQ
      encRawHalfIntInstance :=
    (ComputableInPolyTime.fst encRawHalfIntInstance encUnary).comp
      (ComputableInPolyTime.fst encP encUnary)
  have hg : ComputableInPolyTime (fun q : (RawHalfIntInstance × ℕ) × ℕ => q.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd encRawHalfIntInstance encUnary).comp
      (ComputableInPolyTime.fst encP encUnary)
  have ha : ComputableInPolyTime (fun q : (RawHalfIntInstance × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd encP encUnary
  exact computableInPolyTime_rawIsHeavyAt.comp ((hraw.prod ha).prod hg)

private theorem computableInPolyTime_assignGetN :
    ComputableInPolyTime
      (fun q : ((RawHalfIntInstance × List ℕ) × ℕ) × ℕ =>
        q.1.1.2.getD q.2 q.1.1.1.numAgents)
      (encPair (encPair (encPair encRawHalfIntInstance (encList encUnary)) encUnary) encUnary)
      encUnary := by
  let encP := encPair (encPair encRawHalfIntInstance (encList encUnary)) encUnary
  have hp := ComputableInPolyTime.fst encP encUnary
  have hg := ComputableInPolyTime.snd encP encUnary
  have hpair := (ComputableInPolyTime.fst (encPair encRawHalfIntInstance (encList encUnary))
    encUnary).comp hp
  have hraw' := (ComputableInPolyTime.fst encRawHalfIntInstance (encList encUnary)).comp hpair
  have hass' := (ComputableInPolyTime.snd encRawHalfIntInstance (encList encUnary)).comp hpair
  have hget := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hass'.prod hg)
  have hlen := (ComputableInPolyTime.length encUnary).comp hass'
  have hlt := ComputableInPolyTime.unary_lt' hg hlen
  have hite := hlt.ite hget (computableInPolyTime_rawNumAgents.comp hraw')
  convert hite using 1
  funext q
  dsimp only [Function.comp_def]
  by_cases h : q.2 < q.1.1.2.length
  · simp only [decide_eq_true h, ↓reduceIte, List.getD_eq_getElem _ _ h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
      List.getD_eq_default _ _ (Nat.le_of_not_lt h)]

theorem computableInPolyTime_rawHdegAt :
    ComputableInPolyTime
      (fun p : (RawHalfIntInstance × List ℕ) × ℕ => p.1.1.hdegAt p.1.2 p.2)
      (encPair (encPair encRawHalfIntInstance (encList encUnary)) encUnary) encUnary := by
  unfold RawHalfIntInstance.hdegAt
  let encP := encPair (encPair encRawHalfIntInstance (encList encUnary)) encUnary
  have hraw : ComputableInPolyTime (fun p : (RawHalfIntInstance × List ℕ) × ℕ => p.1.1) encP
      encRawHalfIntInstance :=
    (ComputableInPolyTime.fst encRawHalfIntInstance (encList encUnary)).comp
      (ComputableInPolyTime.fst (encPair encRawHalfIntInstance (encList encUnary)) encUnary)
  apply ComputableInPolyTime.countPWithInput
    (ComputableInPolyTime.range.comp (computableInPolyTime_rawNumGoods.comp hraw))
  have hp := ComputableInPolyTime.fst encP encUnary
  have hg := ComputableInPolyTime.snd encP encUnary
  have ha' := (ComputableInPolyTime.snd (encPair encRawHalfIntInstance (encList encUnary))
    encUnary).comp hp
  have hhg := computableInPolyTime_rawIsHeavyGoodAt.comp ((hraw.comp hp).prod hg)
  have heq := computableInPolyTime_assignGetN.beq ha'
  exact (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    fun b : Bool × Bool => b.1 && b.2).comp (hhg.prod heq)

theorem computableInPolyTime_rawLdegAt :
    ComputableInPolyTime
      (fun p : (RawHalfIntInstance × List ℕ) × ℕ => p.1.1.ldegAt p.1.2 p.2)
      (encPair (encPair encRawHalfIntInstance (encList encUnary)) encUnary) encUnary := by
  unfold RawHalfIntInstance.ldegAt
  let encP := encPair (encPair encRawHalfIntInstance (encList encUnary)) encUnary
  have hraw : ComputableInPolyTime (fun p : (RawHalfIntInstance × List ℕ) × ℕ => p.1.1) encP
      encRawHalfIntInstance :=
    (ComputableInPolyTime.fst encRawHalfIntInstance (encList encUnary)).comp
      (ComputableInPolyTime.fst (encPair encRawHalfIntInstance (encList encUnary)) encUnary)
  apply ComputableInPolyTime.countPWithInput
    (ComputableInPolyTime.range.comp (computableInPolyTime_rawNumGoods.comp hraw))
  have hp := ComputableInPolyTime.fst encP encUnary
  have hg := ComputableInPolyTime.snd encP encUnary
  have ha' := (ComputableInPolyTime.snd (encPair encRawHalfIntInstance (encList encUnary))
    encUnary).comp hp
  have hnh := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_rawIsHeavyGoodAt.comp ((hraw.comp hp).prod hg))
  have heq := computableInPolyTime_assignGetN.beq ha'
  exact (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    fun b : Bool × Bool => b.1 && b.2).comp (hnh.prod heq)

theorem computableInPolyTime_rawDoubledValAt :
    ComputableInPolyTime
      (fun p : (RawHalfIntInstance × List ℕ) × ℕ => p.1.1.doubledValAt p.1.2 p.2)
      (encPair (encPair encRawHalfIntInstance (encList encUnary)) encUnary) encNat := by
  unfold RawHalfIntInstance.doubledValAt
  have hhd := computableInPolyTime_rawHeavyDoubled.comp
    ((ComputableInPolyTime.fst encRawHalfIntInstance (encList encUnary)).comp
      (ComputableInPolyTime.fst (encPair encRawHalfIntInstance (encList encUnary)) encUnary))
  have hh := ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_rawHdegAt
  have hl := ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_rawLdegAt
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' hhd hh)
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hl)


end

end Papers.arxiv_2411_06924
