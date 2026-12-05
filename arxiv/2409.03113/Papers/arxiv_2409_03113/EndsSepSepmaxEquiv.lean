/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03113.EndsSepSepmaxHelpers
public import Papers.arxiv_2409_03113.SeparationFixedResults

import PaperLib.Computability.Primrec.Code
import Mathlib.Computability.PartrecCode
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Universal

/-!
# Uniform Oracle Equivalence between $\mathbf{Sepmax}(G)$ and $(\mathbf{Sep}(G), \mathbf{Ends}(G))$

Formalizes Theorem 3.14 (`\label{ends+sep=sepmax}`,
`main.tex`, L564–595) of
*Paths, Ends and The Separation Problem for Infinite Graphs* (`arXiv:2409.03113`) on
`SubNatSimpleGraph` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `sepCodeSet`, `sepmaxCodeSet`: encoded sets in `ℕ` representing `G.sep` and `G.sepmax` via
  `Sym2NatFinset`.
* `findSepmaxRadius`, `endsFromSepmaxAlgo`, `sepFromSepmaxAlgo`, `sepmaxFromSepAndEndsAlgo`:
  explicit uniform oracle algorithms realizing both directions of Theorem 3.14.
* `theorem_3_14_part1`, `theorem_3_14_part2`, `theorem_3_14`: uniform oracle-computability of
  `G.ends.toNat` and `G.sep` from `G.sepmax`, and of `G.sepmax` from `(G.ends.toNat, G.sep)`.
-/

public section

open Encodable Denumerable Set Function
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. `RecursiveIn` Combinators -/

section ComputabilityHelpers

private lemma recursiveIn_bind {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : α →. β} {g : β →. σ}
    (hf : RecursiveIn O f) (hg : RecursiveIn O g) :
    RecursiveIn O (fun a ↦ (f a).bind g) := by
  refine (Nat.RecursiveIn.comp hg hf).of_eq fun n ↦ ?_
  cases decode (α := α) n with
  | none => simp
  | some a =>
    ext y
    simp only [Part.coe_some, Part.bind_some, Part.bind_eq_bind, Part.bind_map, encodek,
      Part.mem_bind_iff, Part.mem_map_iff]
    exact ⟨fun ⟨b, hb, c, hc, h⟩ ↦ ⟨c, Part.mem_bind_iff.mpr ⟨b, hb, hc⟩, h⟩,
      fun ⟨c, hbc, h⟩ ↦ let ⟨b, hb, hc⟩ := Part.mem_bind_iff.mp hbc; ⟨b, hb, c, hc, h⟩⟩

private lemma recursiveIn_comp {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : β →. σ} {g : α → β}
    (hf : RecursiveIn O f) (hg : ComputableIn O g) :
    RecursiveIn O (fun a ↦ f (g a)) :=
  (recursiveIn_bind hg.recursiveIn hf).of_eq fun a ↦ Part.bind_some (g a) f

private lemma recursiveIn_pair {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : α →. β} {g : α →. σ}
    (hf : RecursiveIn O f) (hg : RecursiveIn O g) :
    RecursiveIn O (fun a ↦ Prod.mk <$> f a <*> g a) := by
  refine (Nat.RecursiveIn.pair hf hg).of_eq fun n ↦ ?_
  cases hd : decode (α := α) n with
  | none => simp [Seq.seq]
  | some a =>
    ext p
    simp only [Part.coe_some, Part.bind_some, Part.map_eq_map, Seq.seq,
      Part.mem_bind_iff, Part.mem_map_iff]
    constructor
    · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨(b, c), ⟨_, ⟨b, hb, rfl⟩, c, hc, rfl⟩, (encode_prod_val b c).symm⟩
    · rintro ⟨⟨b, c⟩, ⟨_, ⟨b', hb, rfl⟩, c', hc, heq⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨_, ⟨_, ⟨b', hb, rfl⟩, rfl⟩, _, ⟨c', hc, rfl⟩, encode_prod_val b' c'⟩

private lemma recursiveIn_bind₂ {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : α →. β} {g : α → β →. σ}
    (hf : RecursiveIn O f) (hg : RecursiveIn₂ O g) :
    RecursiveIn O (fun a ↦ (f a).bind (g a)) := by
  have h1 : RecursiveIn O (fun a : α ↦ Prod.mk <$> Part.some a <*> f a) :=
    recursiveIn_pair RecursiveIn.some hf
  refine (recursiveIn_bind h1 hg).of_eq fun a ↦ ?_
  ext c
  rw [Part.mem_bind_iff, Part.mem_bind_iff (f := (f a : Part β)) (g := fun b ↦ (g a b : Part σ))]
  simp only [Part.map_eq_map, Seq.seq, Part.mem_bind_iff, Part.mem_map_iff, Part.mem_some_iff]
  constructor
  · rintro ⟨⟨a', b⟩, ⟨_, ⟨a'', rfl, rfl⟩, b', hb, heq⟩, hc⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨b', hb, hc⟩
  · rintro ⟨b, hb, hc⟩
    exact ⟨(a, b), ⟨_, ⟨a, rfl, rfl⟩, b, hb, rfl⟩, hc⟩

private lemma recursiveIn_map {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : α →. β} {g : α → β → σ}
    (hf : RecursiveIn O f) (hg : ComputableIn₂ O g) :
    RecursiveIn O (fun a ↦ (f a).map (g a)) :=
  (recursiveIn_bind₂ hf hg.recursiveIn₂).of_eq fun a ↦ Part.bind_some_eq_map (g a) (f a)

private lemma recursiveIn_rfind_bool {α : Type} [Primcodable α] {O : Set (ℕ →. ℕ)}
    {p : α → ℕ →. Bool} (hp : RecursiveIn₂ O p) :
    RecursiveIn O (fun a ↦ Nat.rfind fun k ↦ p a k) := by
  have h01 : ComputableIn₂ O (fun (_ : α × ℕ) (b : Bool) ↦ bif b then (0 : ℕ) else 1) :=
    (Primrec.cond Primrec.snd (Primrec.const 0) (Primrec.const 1)).computableIn
  have hp' : RecursiveIn O (fun q : α × ℕ ↦ (p q.1 q.2).map fun b ↦ bif b then (0 : ℕ) else 1) :=
    recursiveIn_map hp h01
  refine (Nat.RecursiveIn.rfind hp').of_eq fun n ↦ ?_
  cases hd : decode (α := α) n with
  | none =>
    rw [Part.coe_none, Part.bind_none]
    exact Nat.rfind_zero_none _ (by simp [decode_prod_val, hd])
  | some a =>
    rw [Part.coe_some, Part.bind_some]
    have hstep : ∀ k, ((fun m ↦ decide (m = 0)) <$>
        ((decode (α := α × ℕ) (Nat.pair n k) : Part (α × ℕ)).bind fun q ↦
          ((p q.1 q.2).map fun b ↦ bif b then 0 else 1).map encode)) = p a k := by
      intro k
      simp only [decode_prod_val, Nat.unpair_pair, hd, decode_nat, Option.map_some,
        Option.bind_some, Part.coe_some, Part.bind_some, Part.map_eq_map, Part.map_map]
      exact Part.map_id' (fun b ↦ by cases b <;> rfl) (p a k)
    simp only [hstep]
    exact (Part.map_id' encode_nat _).symm

private lemma recursiveIn_prec_nat {α σ : Type} [Primcodable α] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {z : α →. σ} {s : α → ℕ → σ →. σ}
    (hz : RecursiveIn O z) (hs : RecursiveIn O (fun p : α × ℕ × σ ↦ s p.1 p.2.1 p.2.2)) :
    RecursiveIn O (fun p : α × ℕ ↦ p.2.rec (z p.1) fun y ih ↦ ih.bind (s p.1 y)) := by
  refine (Nat.RecursiveIn.prec hz hs).of_eq fun m ↦ ?_
  simp only [Part.bind_eq_bind]
  cases hd1 : decode (α := α) (Nat.unpair m).1 with
  | none =>
    simp only [decode_prod_val, hd1, Option.bind_none, Part.coe_none, Part.bind_none]
    induction (Nat.unpair m).2 with
    | zero => rfl
    | succ y ih => dsimp only; rw [ih, Part.bind_none]
  | some a =>
    conv_rhs =>
      simp only [decode_prod_val, hd1, decode_nat, Option.bind_some, Option.map_some,
        Part.coe_some, Part.bind_some]
    generalize (Nat.unpair m).2 = k
    induction k with
    | zero => simp only [Part.coe_some, Part.bind_some]; rfl
    | succ y ih =>
      dsimp only
      rw [ih, Part.bind_map]
      have hstep : ∀ v : σ,
          ((decode (α := α × ℕ × σ) (Nat.pair (Nat.unpair m).1 (Nat.pair y (encode v))) :
            Part (α × ℕ × σ)).bind fun q ↦ (s q.1 q.2.1 q.2.2).map encode) =
            (s a y v).map encode := fun v ↦ by
        simp only [decode_prod_val, Nat.unpair_pair, hd1, decode_nat, encodek,
          Option.bind_some, Option.map_some, Part.coe_some, Part.bind_some]
      simp_rw [hstep]
      exact (Part.map_bind (fun v ↦ s a y v) _ encode).symm

private lemma recursiveIn_cond {α σ : Type} [Primcodable α] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {c : α → Bool} {f g : α →. σ}
    (hc : ComputableIn O c) (hf : RecursiveIn O f) (hg : RecursiveIn O g) :
    RecursiveIn O (fun a ↦ bif c a then f a else g a) := by
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    let c' : ℕ → Bool := fun n ↦
      (decode (α := α) n).isSome && c ((decode (α := α) n).getD a₀)
    have hc' : ComputableIn O c' :=
      Primrec.and.computableIn.comp <|
        (Primrec.option_isSome.comp Primrec.decode).computableIn.pair <|
          hc.comp (Primrec.option_getD.comp Primrec.decode
            (Primrec.const a₀)).computableIn
    refine (Nat.RecursiveIn.cond hc' hf hg).of_eq fun n ↦ ?_
    cases hd : decode (α := α) n with
    | none => simp [c']
    | some a => cases ha : c a <;> simp [c', hd, ha]
  · refine (Nat.RecursiveIn.cond (ComputableIn.const false) hf hg).of_eq fun n ↦ ?_
    cases hd : decode (α := α) n with
    | none => simp
    | some a => exact False.elim (hα ⟨a⟩)

end ComputabilityHelpers

/-! ### 2. Uniform Oracle Algorithms and Theorem 3.14 -/

section MainTheorem314

/-- Encoded set in `ℕ` representing finite separating edge sets in `G.sep`. -/
def sepCodeSet (G : SubNatSimpleGraph) : Set ℕ :=
  {n : ℕ | ∃ E : Sym2NatFinset,
    @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable E = n ∧
      (E : Set (Sym2 ℕ)) ∈ G.sep}

theorem sepCodeSet_def (G : SubNatSimpleGraph) :
    sepCodeSet G =
      {n : ℕ | ∃ E : Sym2NatFinset,
        @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable E = n ∧
          (E : Set (Sym2 ℕ)) ∈ G.sep} := by
  rw [sepCodeSet]

/-- Encoded set in `ℕ` representing finite maximally separating edge sets in `G.sepmax`. -/
def sepmaxCodeSet (G : SubNatSimpleGraph) : Set ℕ :=
  {n : ℕ | ∃ E : Sym2NatFinset,
    @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable E = n ∧
      (E : Set (Sym2 ℕ)) ∈ G.sepmax}

theorem sepmaxCodeSet_def (G : SubNatSimpleGraph) :
    sepmaxCodeSet G =
      {n : ℕ | ∃ E : Sym2NatFinset,
        @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable E = n ∧
          (E : Set (Sym2 ℕ)) ∈ G.sepmax} := by
  rw [sepmaxCodeSet]

private def oracleQueryFinset (O : ℕ →. ℕ) (F : Sym2NatFinset) : Part Bool :=
  (O (@encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable F)).map
    fun y ↦ decide (y = 1)

private lemma recursiveIn_oracleQueryFinset (O : ℕ →. ℕ) :
    RecursiveIn {O} (oracleQueryFinset O) := by
  have ho : RecursiveIn {O} O := RecursiveIn.oracle O (Set.mem_singleton O)
  have henc : ComputableIn {O}
      (@encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable) :=
    (Primrec.encode (α := Sym2NatFinset)).computableIn
  have hcomp : RecursiveIn {O} (fun F : Sym2NatFinset ↦
      O (@encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable F)) :=
    recursiveIn_comp ho henc
  exact recursiveIn_map hcomp ((Primrec.eq.comp Primrec.snd (Primrec.const 1)).decide).computableIn

private lemma mem_sepmaxCodeSet_iff {G : SubNatSimpleGraph} (F : Sym2NatFinset) :
    @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable F ∈
        sepmaxCodeSet G ↔
      (F : Set (Sym2 ℕ)) ∈ G.sepmax := by
  rw [sepmaxCodeSet_def]
  refine ⟨?_, fun hmem ↦ ⟨F, rfl, hmem⟩⟩
  rintro ⟨F', hF', hmem⟩
  rw [@encode_injective Sym2NatFinset
    (Primcodable.ofDenumerable Sym2NatFinset).toEncodable F' F hF'] at hmem
  exact hmem

private lemma mem_sepCodeSet_iff {G : SubNatSimpleGraph} (F : Sym2NatFinset) :
    @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable F ∈
        sepCodeSet G ↔
      (F : Set (Sym2 ℕ)) ∈ G.sep := by
  rw [sepCodeSet_def]
  refine ⟨?_, fun hmem ↦ ⟨F, rfl, hmem⟩⟩
  rintro ⟨F', hF', hmem⟩
  rw [@encode_injective Sym2NatFinset
    (Primcodable.ofDenumerable Sym2NatFinset).toEncodable F' F hF'] at hmem
  exact hmem

private lemma oracleQueryFinset_sepmax_eq {G : SubNatSimpleGraph}
    [∀ E : Sym2NatFinset, Decidable ((E : Set (Sym2 ℕ)) ∈ G.sepmax)] (F : Sym2NatFinset) :
    oracleQueryFinset (sepmaxCodeSet G).oracle F =
      Part.some (decide ((F : Set (Sym2 ℕ)) ∈ G.sepmax)) := by
  rw [oracleQueryFinset, Set.oracle_apply, Part.map_some, Part.some_inj]
  by_cases hmem : (F : Set (Sym2 ℕ)) ∈ G.sepmax
  · have h1 := (mem_sepmaxCodeSet_iff F).mpr hmem
    rw [Set.indicator_of_mem h1, decide_eq_true hmem]; rfl
  · have h0 : @encode Sym2NatFinset
        (Primcodable.ofDenumerable Sym2NatFinset).toEncodable F ∉ sepmaxCodeSet G :=
      fun hx ↦ hmem ((mem_sepmaxCodeSet_iff F).mp hx)
    rw [Set.indicator_of_notMem h0, decide_eq_false hmem]; rfl

private lemma oracleQueryFinset_sep_eq {G : SubNatSimpleGraph}
    [∀ E : Sym2NatFinset, Decidable ((E : Set (Sym2 ℕ)) ∈ G.sep)] (F : Sym2NatFinset) :
    oracleQueryFinset (sepCodeSet G).oracle F =
      Part.some (decide ((F : Set (Sym2 ℕ)) ∈ G.sep)) := by
  rw [oracleQueryFinset, Set.oracle_apply, Part.map_some, Part.some_inj]
  by_cases hmem : (F : Set (Sym2 ℕ)) ∈ G.sep
  · have h1 := (mem_sepCodeSet_iff F).mpr hmem
    rw [Set.indicator_of_mem h1, decide_eq_true hmem]; rfl
  · have h0 : @encode Sym2NatFinset
        (Primcodable.ofDenumerable Sym2NatFinset).toEncodable F ∉ sepCodeSet G :=
      fun hx ↦ hmem ((mem_sepCodeSet_iff F).mp hx)
    rw [Set.indicator_of_notMem h0, decide_eq_false hmem]; rfl

private def filterPrefixOracle (O : ℕ →. ℕ) (l : List Sym2NatFinset) :
    ℕ → Part (List Sym2NatFinset)
  | 0 => Part.some []
  | n + 1 =>
    (filterPrefixOracle O l n).bind fun acc ↦
      match l[n]? with
      | none => Part.some acc
      | some F => (oracleQueryFinset O F).map fun b ↦ bif b then acc ++ [F] else acc

private lemma recursiveIn_filterSome (O : ℕ →. ℕ) :
    RecursiveIn {O}
      (fun q : (List Sym2NatFinset × ℕ × List Sym2NatFinset) × Sym2NatFinset ↦
        (oracleQueryFinset O q.2).map fun b ↦ bif b then q.1.2.2 ++ [q.2] else q.1.2.2) := by
  have hb : Primrec (fun p : ((List Sym2NatFinset × ℕ × List Sym2NatFinset) × Sym2NatFinset) ×
      Bool ↦ bif p.2 then p.1.1.2.2 ++ [p.1.2] else p.1.1.2.2) :=
    Primrec.cond Primrec.snd
      (Primrec.list_append.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.const [])))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact recursiveIn_map
    (recursiveIn_comp (recursiveIn_oracleQueryFinset O) Primrec.snd.computableIn)
    (hb.computableIn : ComputableIn₂ {O}
      (fun q : (List Sym2NatFinset × ℕ × List Sym2NatFinset) × Sym2NatFinset ↦
        fun b : Bool ↦ bif b then q.1.2.2 ++ [q.2] else q.1.2.2))

private lemma recursiveIn_filterOptStep (O : ℕ →. ℕ) :
    RecursiveIn₂ {O} (fun (p : List Sym2NatFinset × ℕ × List Sym2NatFinset)
      (opt : Option Sym2NatFinset) ↦
      match opt with
      | none => Part.some p.2.2
      | some F => (oracleQueryFinset O F).map fun b ↦ bif b then p.2.2 ++ [F] else p.2.2) := by
  have hnone : RecursiveIn {O}
      (fun q : (List Sym2NatFinset × ℕ × List Sym2NatFinset) × Option Sym2NatFinset ↦
        Part.some q.1.2.2) :=
    (ComputableIn.snd.comp (ComputableIn.snd.comp ComputableIn.fst)).recursiveIn
  have harg : ComputableIn {O}
      (fun q : (List Sym2NatFinset × ℕ × List Sym2NatFinset) × Option Sym2NatFinset ↦
        (q.1, q.2.getD (∅ : Sym2NatFinset))) :=
    ComputableIn.fst.pair
      (Primrec.option_getD.comp Primrec.snd (Primrec.const (∅ : Sym2NatFinset))).computableIn
  have hgetd := recursiveIn_comp (recursiveIn_filterSome O) harg
  have hcond : ComputableIn {O}
      (fun q : (List Sym2NatFinset × ℕ × List Sym2NatFinset) × Option Sym2NatFinset ↦
        q.2.isSome) :=
    (Primrec.option_isSome.comp Primrec.snd).computableIn
  refine RecursiveIn.of_eq (recursiveIn_cond hcond hgetd hnone) fun q ↦ ?_
  cases q.2 <;> simp

private lemma recursiveIn_filterStep (O : ℕ →. ℕ) :
    RecursiveIn {O} (fun p : List Sym2NatFinset × ℕ × List Sym2NatFinset ↦
      match p.1[p.2.1]? with
      | none => Part.some p.2.2
      | some F => (oracleQueryFinset O F).map fun b ↦ bif b then p.2.2 ++ [F] else p.2.2) := by
  have hget : RecursiveIn {O} (fun p : List Sym2NatFinset × ℕ × List Sym2NatFinset ↦
      Part.some (p.1[p.2.1]?)) :=
    (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).computableIn
  exact (recursiveIn_bind₂ hget (recursiveIn_filterOptStep O)).of_eq fun p ↦ Part.bind_some _ _

private lemma recursiveIn_filterPrefixOracle (O : ℕ →. ℕ) :
    RecursiveIn {O} (fun p : List Sym2NatFinset × ℕ ↦ filterPrefixOracle O p.1 p.2) := by
  have hz : RecursiveIn {O} (fun _ : List Sym2NatFinset ↦ Part.some ([] : List Sym2NatFinset)) :=
    (Computable.const ([] : List Sym2NatFinset)).computableIn
  have hs : RecursiveIn {O} (fun p : List Sym2NatFinset × ℕ × List Sym2NatFinset ↦
      match p.1[p.2.1]? with
      | none => Part.some p.2.2
      | some F => (oracleQueryFinset O F).map fun b ↦ bif b then p.2.2 ++ [F] else p.2.2) :=
    recursiveIn_filterStep O
  refine (recursiveIn_prec_nat
    (s := fun l n acc ↦
      match l[n]? with
      | none => Part.some acc
      | some F => (oracleQueryFinset O F).map fun b ↦ bif b then acc ++ [F] else acc)
    hz hs).of_eq fun p ↦ ?_
  induction p.2 with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [ih, filterPrefixOracle]

private def listFilterOracle (O : ℕ →. ℕ) (l : List Sym2NatFinset) :
    Part (List Sym2NatFinset) :=
  filterPrefixOracle O l l.length

private lemma recursiveIn_listFilterOracle (O : ℕ →. ℕ) :
    RecursiveIn {O} (listFilterOracle O) :=
  (recursiveIn_comp (recursiveIn_filterPrefixOracle O)
    (Primrec.id.pair Primrec.list_length).computableIn).of_eq fun _ ↦ rfl

private lemma listFilterOracle_eq {O : ℕ →. ℕ} {pred : Sym2NatFinset → Bool}
    (hO : ∀ F : Sym2NatFinset, oracleQueryFinset O F = Part.some (pred F))
    (l : List Sym2NatFinset) :
    listFilterOracle O l = Part.some (l.filter pred) := by
  suffices h : ∀ k (hk : k ≤ l.length),
      filterPrefixOracle O l k = Part.some ((l.take k).filter pred) by
    simpa [listFilterOracle, List.take_length] using h l.length le_rfl
  intro k hk; induction k with
  | zero => simp [filterPrefixOracle]
  | succ k ih =>
    simp only [filterPrefixOracle, ih (Nat.le_of_lt hk), Part.bind_some,
      List.getElem?_eq_getElem (by omega : k < l.length), hO, Part.map_some,
      List.take_add_one, Option.toList_some, List.filter_append, List.filter_cons,
      List.filter_nil]
    cases pred l[k] <;> simp

/-- Uniform oracle search finding the smallest positive radius `r₀ ≥ 1` such that
$E_{r_0}$ is accepted by oracle `O` (`G.sepmax`). -/
def findSepmaxRadius (O : ℕ →. ℕ) (c : NatGraphCode) : Part ℕ :=
  (Nat.rfind fun m ↦
    (sphereEdgesCode (c, m + 1)).bind (oracleQueryFinset O)).map (· + 1)

theorem recursiveIn_findSepmaxRadius (O : ℕ →. ℕ) :
    RecursiveIn {O} (findSepmaxRadius O) :=
  recursiveIn_map
    (recursiveIn_rfind_bool
      (recursiveIn_bind₂
        (partrec_sphereEdgesCode.comp
          (Primrec.fst.pair (Primrec.succ.comp Primrec.snd)).to_comp).recursiveIn
        (recursiveIn_comp (recursiveIn_oracleQueryFinset O) Primrec.snd.computableIn)))
    (Primrec.succ.comp Primrec.snd).computableIn

private lemma findSepmaxRadius_eq {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) (hends : G.ends < ⊤) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ findSepmaxRadius (sepmaxCodeSet G).oracle c = Part.some r₀ ∧
      metricSphereEdges G (sInf G.verts) r₀ ∈ G.sepmax := by
  classical
  have hvne : G.verts.Nonempty := G.vertexSet_toGraph ▸ hconn.nonempty
  have hw₀ : sInf G.verts ∈ V(G.toGraph) := G.vertexSet_toGraph ▸ @Nat.sInf_mem G.verts hvne
  have hstep : ∀ m : ℕ, ((sphereEdgesCode (c, m + 1)).bind
      (oracleQueryFinset (sepmaxCodeSet G).oracle)) =
      Part.some (decide (metricSphereEdges G (sInf G.verts) (m + 1) ∈ G.sepmax)) := by
    intro m
    obtain ⟨E, hE, hEco⟩ := sphereEdgesCode_eq hc hloc hvne (m + 1)
    rw [hE, Part.bind_some, oracleQueryFinset_sepmax_eq, hEco]
  obtain ⟨r₁, hr₁_pos, hr₁_mem⟩ := exists_pos_metricSphereEdges_mem_sepmax hconn hloc hends hw₀
  have hdom : (Nat.rfind fun m ↦
      (sphereEdgesCode (c, m + 1)).bind (oracleQueryFinset (sepmaxCodeSet G).oracle)).Dom := by
    refine Nat.rfind_dom.mpr ⟨r₁ - 1, ?_, fun {m} _ ↦ ?_⟩
    · rw [hstep (r₁ - 1), Nat.sub_add_cancel hr₁_pos]
      exact Part.mem_some_iff.mpr (decide_eq_true hr₁_mem).symm
    · rw [hstep m]; exact Part.some_dom _
  obtain ⟨m₀, hm₀⟩ := Part.dom_iff_mem.mp hdom
  have hm₀_true := Nat.rfind_spec hm₀
  rw [hstep m₀, Part.mem_some_iff] at hm₀_true
  refine ⟨m₀ + 1, Nat.le_add_left 1 _, ?_, of_decide_eq_true hm₀_true.symm⟩
  rw [findSepmaxRadius, Part.eq_some_iff.mpr hm₀, Part.map_some]

private lemma recursiveIn_filterAllSubsets (O : ℕ →. ℕ) :
    RecursiveIn {O} (fun Er : Sym2NatFinset ↦ listFilterOracle O (allSubsetsFinset Er)) :=
  (recursiveIn_comp (recursiveIn_listFilterOracle O)
    primrec_allSubsetsFinset.computableIn).of_eq fun _ ↦ rfl

private lemma recursiveIn₂_filterAllSubsets_fromCode (O : ℕ →. ℕ) :
    RecursiveIn₂ {O} (fun (_ : NatGraphCode) (Er : Sym2NatFinset) ↦
      listFilterOracle O (allSubsetsFinset Er)) :=
  recursiveIn_comp
    (f := fun Er ↦ listFilterOracle O (allSubsetsFinset Er))
    (g := (Prod.snd : NatGraphCode × Sym2NatFinset → Sym2NatFinset))
    (recursiveIn_filterAllSubsets O) ComputableIn.snd

private lemma computableIn₂_countMinimal_fromCode (O : ℕ →. ℕ) :
    ComputableIn₂ {O} (fun (_ : NatGraphCode × Sym2NatFinset) (l : List Sym2NatFinset) ↦
      countMinimalInList l) :=
  (primrec_countMinimalInList.comp Primrec.snd).computableIn

private lemma recursiveIn₂_endsInner (O : ℕ →. ℕ) :
    RecursiveIn₂ {O} (fun (_ : NatGraphCode) (Er : Sym2NatFinset) ↦
      (listFilterOracle O (allSubsetsFinset Er)).map countMinimalInList) :=
  recursiveIn_map
    (g := fun (_ : NatGraphCode × Sym2NatFinset) (l : List Sym2NatFinset) ↦
      countMinimalInList l)
    (recursiveIn₂_filterAllSubsets_fromCode O) (computableIn₂_countMinimal_fromCode O)

private lemma recursiveIn₂_endsMid (O : ℕ →. ℕ) :
    RecursiveIn₂ {O} (fun (c : NatGraphCode) (r₀ : ℕ) ↦
      (sphereEdgesCode (c, r₀)).bind fun Er ↦
        (listFilterOracle O (allSubsetsFinset Er)).map countMinimalInList) :=
  recursiveIn_bind₂ partrec_sphereEdgesCode.recursiveIn (recursiveIn₂_endsInner O)

/-- Uniform oracle algorithm computing `G.ends.toNat` from a `NatGraphCode` and oracle access
to `sepmaxCodeSet G` (`main.tex` L591). -/
def endsFromSepmaxAlgo (O : ℕ →. ℕ) (c : NatGraphCode) : Part ℕ :=
  (findSepmaxRadius O c).bind fun r₀ ↦
    (sphereEdgesCode (c, r₀)).bind fun Er ↦
      (listFilterOracle O (allSubsetsFinset Er)).map countMinimalInList

theorem recursiveIn_endsFromSepmaxAlgo (O : ℕ →. ℕ) :
    RecursiveIn {O} (endsFromSepmaxAlgo O) :=
  recursiveIn_bind₂ (recursiveIn_findSepmaxRadius O) (recursiveIn₂_endsMid O)

theorem endsFromSepmaxAlgo_eq {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hinf : V(G.toGraph).Infinite) (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) (hends : G.ends < ⊤) :
    endsFromSepmaxAlgo (sepmaxCodeSet G).oracle c = Part.some G.ends.toNat := by
  classical
  have hvne : G.verts.Nonempty := G.vertexSet_toGraph ▸ hconn.nonempty
  have hw₀ : sInf G.verts ∈ V(G.toGraph) := G.vertexSet_toGraph ▸ @Nat.sInf_mem G.verts hvne
  obtain ⟨r₀, _, hr₀, hEr₀_mem⟩ := findSepmaxRadius_eq hc hconn hloc hends
  obtain ⟨Er, hEr, hEr_coe⟩ := sphereEdgesCode_eq hc hloc hvne r₀
  rw [endsFromSepmaxAlgo, hr₀, Part.bind_some, hEr, Part.bind_some,
    listFilterOracle_eq (oracleQueryFinset_sepmax_eq (G := G)) (allSubsetsFinset Er),
    Part.map_some, Part.some_inj]
  refine countMinimalInList_eq_ends_toNat hinf hconn hloc hends hw₀ hEr_coe
    (hEr_coe ▸ hEr₀_mem) fun F ↦ ?_
  simp [mem_allSubsetsFinset_iff]

private def sepFromSepmaxStep1 (O : ℕ →. ℕ) (c : NatGraphCode) : Part (Sym2NatFinset × ℕ) :=
  (findSepmaxRadius O c).bind fun r₀ ↦
    (sphereEdgesCode (c, r₀)).bind fun Er ↦
      (endsFromSepmaxAlgo O c).map fun k ↦ (Er, k)

private lemma recursiveIn_sepFromSepmaxStep1 (O : ℕ →. ℕ) :
    RecursiveIn {O} (sepFromSepmaxStep1 O) := by
  have hsp : RecursiveIn₂ {O} (fun (c : NatGraphCode) (r₀ : ℕ) ↦ sphereEdgesCode (c, r₀)) :=
    partrec_sphereEdgesCode.recursiveIn
  have hends : RecursiveIn₂ {O} (fun (p : NatGraphCode × ℕ) (_ : Sym2NatFinset) ↦
      endsFromSepmaxAlgo O p.1) :=
    recursiveIn_comp (recursiveIn_endsFromSepmaxAlgo O)
      (Primrec.fst.comp Primrec.fst).computableIn
  have hpair : ComputableIn₂ {O}
      (fun (q : (NatGraphCode × ℕ) × Sym2NatFinset) (k : ℕ) ↦ (q.2, k)) :=
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).computableIn
  have hinner : RecursiveIn₂ {O} (fun (p : NatGraphCode × ℕ) (Er : Sym2NatFinset) ↦
      (endsFromSepmaxAlgo O p.1).map fun k ↦ (Er, k)) :=
    recursiveIn_map hends hpair
  exact recursiveIn_bind₂ (recursiveIn_findSepmaxRadius O) (recursiveIn_bind₂ hsp hinner)

private def mkSepMagicArg
    (t : ((NatGraphCode × Sym2NatFinset) × (Sym2NatFinset × ℕ)) × Bool) :
    NatGraphCode × Sym2NatFinset × ℕ × Sym2NatFinset :=
  (t.1.1.1, t.1.2.1, t.1.2.2, t.1.1.2)

private lemma primrec_mkSepMagicArg : Primrec mkSepMagicArg :=
  ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))).of_eq fun _ ↦ rfl

private def sepFromSepmaxStep2
    (q : (NatGraphCode × Sym2NatFinset) × (Sym2NatFinset × ℕ)) : Part Bool :=
  (edgeSubsetGraphCode q.1).bind fun hsub ↦
    bif !hsub then Part.some false
    else (magicCompCode (q.1.1, q.2.1, q.2.2, q.1.2)).map fun m ↦ decide (2 ≤ m)

private lemma partrec_sepFromSepmaxStep2 : Partrec sepFromSepmaxStep2 := by
  have h1 : Partrec fun q : (NatGraphCode × Sym2NatFinset) × (Sym2NatFinset × ℕ) ↦
      edgeSubsetGraphCode q.1 :=
    partrec_edgeSubsetGraphCode.comp Computable.fst
  have h2 : Partrec fun t : ((NatGraphCode × Sym2NatFinset) × (Sym2NatFinset × ℕ)) × Bool ↦
      (magicCompCode (mkSepMagicArg t)).map fun m ↦ decide (2 ≤ m) :=
    (partrec_magicCompCode.comp primrec_mkSepMagicArg.to_comp).map
      ((Primrec.nat_le.comp (Primrec.const 2) Primrec.snd).decide).to₂.to_comp
  exact h1.bind (Partrec.cond (Primrec.not.comp Primrec.snd).to_comp
    (Computable.const false).partrec h2)

/-- Uniform oracle algorithm deciding `(E : Set (Sym2 ℕ)) ∈ G.sep` from a `NatGraphCode` and
oracle access to `sepmaxCodeSet G` (`main.tex` L591). -/
def sepFromSepmaxAlgo (O : ℕ →. ℕ) (p : NatGraphCode × Sym2NatFinset) : Part Bool :=
  (sepFromSepmaxStep1 O p.1).bind fun rk ↦ sepFromSepmaxStep2 (p, rk)

theorem recursiveIn_sepFromSepmaxAlgo (O : ℕ →. ℕ) :
    RecursiveIn {O} (sepFromSepmaxAlgo O) :=
  recursiveIn_bind₂
    (recursiveIn_comp (recursiveIn_sepFromSepmaxStep1 O) Primrec.fst.computableIn)
    partrec_sepFromSepmaxStep2.recursiveIn

theorem sepFromSepmaxAlgo_eq {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hinf : V(G.toGraph).Infinite) (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) (hends : G.ends < ⊤)
    (E : Sym2NatFinset) [Decidable ((E : Set (Sym2 ℕ)) ∈ G.sep)] :
    sepFromSepmaxAlgo (sepmaxCodeSet G).oracle (c, E) =
      Part.some (decide ((E : Set (Sym2 ℕ)) ∈ G.sep)) := by
  classical
  have hvne : G.verts.Nonempty := G.vertexSet_toGraph ▸ hconn.nonempty
  obtain ⟨r₀, _, hr₀, hEr₀_mem⟩ := findSepmaxRadius_eq hc hconn hloc hends
  obtain ⟨Er, hEr, hEr_coe⟩ := sphereEdgesCode_eq hc hloc hvne r₀
  have hk_eq : (G.ends.toNat : ℕ∞) = G.ends := ENat.natCast_toNat hends.ne
  have hs1 : sepFromSepmaxStep1 (sepmaxCodeSet G).oracle c = Part.some (Er, G.ends.toNat) := by
    rw [sepFromSepmaxStep1, hr₀, Part.bind_some, hEr, Part.bind_some,
      endsFromSepmaxAlgo_eq hc hinf hconn hloc hends, Part.map_some]
  rw [sepFromSepmaxAlgo, hs1, Part.bind_some, sepFromSepmaxStep2,
    edgeSubsetGraphCode_eq hc E, Part.bind_some]
  by_cases hsub : (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph)
  · simp only [hsub, decide_true, Bool.not_true, Bool.cond_false,
      magicCompCode_eq hc hconn (hEr_coe ▸ hEr₀_mem) hk_eq E, Part.map_some, Part.some_inj]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
      SubNatSimpleGraph.sep_def, Graph.mem_sepSet_iff, SubNatSimpleGraph.comp_def]
    have hcast := hconn.cast_compCountNat_eq E.finite_toSet
    exact ⟨fun h2 ↦ ⟨hsub, E.finite_toSet, hcast ▸ by exact_mod_cast h2⟩,
      fun ⟨_, _, h2⟩ ↦ by rw [← hcast] at h2; exact_mod_cast h2⟩
  · simp only [hsub, decide_false, Bool.not_false, Bool.cond_true, Part.some_inj]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.false_eq_true, false_iff]
    intro hmem
    rw [SubNatSimpleGraph.sep_def, Graph.mem_sepSet_iff] at hmem
    exact hsub hmem.1

private def checkSepmaxSublist (k : ℕ) (sepSubs : List Sym2NatFinset) : Bool :=
  (listSublists (minimalInList sepSubs)).any fun sub ↦
    decide (sub.length = k) && pairwiseDisjointBool sub

private lemma primrec₂_checkSepmaxSublist : Primrec₂ checkSepmaxSublist := by
  have hsub : Primrec fun p : ℕ × List Sym2NatFinset ↦
      listSublists (minimalInList p.2) :=
    primrec_listSublists.comp (primrec_minimalInList.comp Primrec.snd)
  have hlen : Primrec fun q : (ℕ × List Sym2NatFinset) × List Sym2NatFinset ↦
      decide (q.2.length = q.1.1) :=
    (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).decide
  have hdisj : Primrec fun q : (ℕ × List Sym2NatFinset) × List Sym2NatFinset ↦
      pairwiseDisjointBool q.2 :=
    primrec_pairwiseDisjointBool.comp Primrec.snd
  have hpred : Primrec₂ fun (p : ℕ × List Sym2NatFinset) (sub : List Sym2NatFinset) ↦
      decide (sub.length = p.1) && pairwiseDisjointBool sub :=
    (Primrec.and.comp hlen hdisj).to₂.of_eq fun _ _ ↦ rfl
  exact (primrec_listAny_bool hsub hpred).to₂.of_eq fun _ _ ↦ rfl

private def findSepmaxRadiusFromSep (O : ℕ →. ℕ) (p : NatGraphCode × ℕ) : Part ℕ :=
  bif decide (p.2 = 1) then Part.some 1
  else
    (Nat.rfind fun m ↦
      (sphereEdgesCode (p.1, m + 1)).bind fun Er ↦
        (listFilterOracle O (allSubsetsFinset Er)).map fun sepSubs ↦
          checkSepmaxSublist p.2 sepSubs).map (· + 1)

private lemma recursiveIn₂_sphereNext (O : ℕ →. ℕ) :
    RecursiveIn₂ {O} (fun (q : NatGraphCode × ℕ) (m : ℕ) ↦
      sphereEdgesCode (q.1, m + 1)) :=
  (partrec_sphereEdgesCode.comp
    ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.succ.comp Primrec.snd)).to_comp).recursiveIn

private lemma recursiveIn₂_filterSubsetsFromPair (O : ℕ →. ℕ) :
    RecursiveIn₂ {O} (fun (_ : (NatGraphCode × ℕ) × ℕ) (Er : Sym2NatFinset) ↦
      listFilterOracle O (allSubsetsFinset Er)) :=
  recursiveIn_comp
    (f := fun Er ↦ listFilterOracle O (allSubsetsFinset Er))
    (g := (Prod.snd : ((NatGraphCode × ℕ) × ℕ) × Sym2NatFinset → Sym2NatFinset))
    (recursiveIn_filterAllSubsets O) ComputableIn.snd

private lemma computableIn₂_checkSepmaxFromPair (O : ℕ →. ℕ) :
    ComputableIn₂ {O} (fun (q : ((NatGraphCode × ℕ) × ℕ) × Sym2NatFinset)
      (sepSubs : List Sym2NatFinset) ↦ checkSepmaxSublist q.1.1.2 sepSubs) :=
  (primrec₂_checkSepmaxSublist.comp
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    Primrec.snd).to₂.computableIn

private lemma recursiveIn₂_findSepmaxStep2 (O : ℕ →. ℕ) :
    RecursiveIn₂ {O} (fun (q : (NatGraphCode × ℕ) × ℕ) (Er : Sym2NatFinset) ↦
      (listFilterOracle O (allSubsetsFinset Er)).map fun sepSubs ↦
        checkSepmaxSublist q.1.2 sepSubs) :=
  recursiveIn_map (recursiveIn₂_filterSubsetsFromPair O) (computableIn₂_checkSepmaxFromPair O)

private lemma recursiveIn₂_findSepmaxBody (O : ℕ →. ℕ) :
    RecursiveIn₂ {O} (fun (q : NatGraphCode × ℕ) (m : ℕ) ↦
      (sphereEdgesCode (q.1, m + 1)).bind fun Er ↦
        (listFilterOracle O (allSubsetsFinset Er)).map fun sepSubs ↦
          checkSepmaxSublist q.2 sepSubs) :=
  recursiveIn_bind₂ (recursiveIn₂_sphereNext O) (recursiveIn₂_findSepmaxStep2 O)

private lemma recursiveIn_findSepmaxRfind (O : ℕ →. ℕ) :
    RecursiveIn {O} (fun p : NatGraphCode × ℕ ↦
      (Nat.rfind fun m ↦
        (sphereEdgesCode (p.1, m + 1)).bind fun Er ↦
          (listFilterOracle O (allSubsetsFinset Er)).map fun sepSubs ↦
            checkSepmaxSublist p.2 sepSubs).map (· + 1)) :=
  recursiveIn_map
    (recursiveIn_rfind_bool (recursiveIn₂_findSepmaxBody O))
    (Primrec.succ.comp Primrec.snd).computableIn

private lemma recursiveIn_findSepmaxRadiusFromSep (O : ℕ →. ℕ) :
    RecursiveIn {O} (findSepmaxRadiusFromSep O) :=
  recursiveIn_cond
    ((Primrec.eq.comp Primrec.snd (Primrec.const 1)).decide.computableIn)
    (Computable.const (1 : ℕ)).computableIn
    (recursiveIn_findSepmaxRfind O)

private lemma findSepmaxRadiusFromSep_eq {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hinf : V(G.toGraph).Infinite) (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) (hends : G.ends < ⊤) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      findSepmaxRadiusFromSep (sepCodeSet G).oracle (c, G.ends.toNat) = Part.some r₀ ∧
      metricSphereEdges G (sInf G.verts) r₀ ∈ G.sepmax := by
  classical
  have hvne : G.verts.Nonempty := G.vertexSet_toGraph ▸ hconn.nonempty
  have hw₀ : sInf G.verts ∈ V(G.toGraph) := G.vertexSet_toGraph ▸ @Nat.sInf_mem G.verts hvne
  have hEinf : E(G.toGraph).Infinite := hconn.infinite_edgeSet_of_infinite_vertexSet hinf
  have h1_le : 1 ≤ G.ends := G.ends_def ▸ hconn.one_le_edgeEndCount hEinf
  let k : ℕ := G.ends.toNat
  have hk : (k : ℕ∞) = G.ends := ENat.natCast_toNat hends.ne
  have hk1 : 1 ≤ k := by rw [← hk] at h1_le; exact_mod_cast h1_le
  rcases Nat.eq_or_lt_of_le hk1 with hk_eq1 | hk_gt1
  · have h1 : G.ends = 1 := by rw [← hk, ← hk_eq1]; rfl
    refine ⟨1, le_rfl, ?_, (lemma_3_15_part3_ends_eq_one hconn hloc h1 (sInf G.verts) 1).1⟩
    have hk1' : G.ends.toNat = 1 := hk_eq1.symm
    rw [findSepmaxRadiusFromSep, hk1']
    rfl
  · have hk2 : 2 ≤ k := hk_gt1
    have h2 : 2 ≤ G.ends := by rw [← hk]; exact_mod_cast hk2
    have hne1 : k ≠ 1 := by omega
    have hstep : ∀ m : ℕ,
        ((sphereEdgesCode (c, m + 1)).bind fun Er ↦
          (listFilterOracle (sepCodeSet G).oracle (allSubsetsFinset Er)).map fun sepSubs ↦
            checkSepmaxSublist k sepSubs) =
          Part.some (decide (metricSphereEdges G (sInf G.verts) (m + 1) ∈ G.sepmax)) := by
      intro m
      obtain ⟨Er, hEr, hEr_coe⟩ := sphereEdgesCode_eq hc hloc hvne (m + 1)
      rw [hEr, Part.bind_some, listFilterOracle_eq (oracleQueryFinset_sep_eq (G := G)),
        Part.map_some, Part.some_inj, Bool.eq_iff_iff, checkSepmaxSublist, List.any_eq_true,
        decide_eq_true_iff]
      simp only [Bool.and_eq_true, decide_eq_true_iff]
      rw [← hEr_coe]
      dsimp only [k]
      refine exists_pairwiseDisjoint_sublist_iff_mem_sepmax hinf hconn hloc hends h2 hw₀ hEr_coe
        fun F ↦ ?_
      simp [List.mem_filter, mem_allSubsetsFinset_iff]
    obtain ⟨r₁, hr₁_pos, hr₁_mem⟩ :=
      exists_pos_metricSphereEdges_mem_sepmax hconn hloc hends hw₀
    have hdom : (Nat.rfind fun m ↦
        (sphereEdgesCode (c, m + 1)).bind fun Er ↦
          (listFilterOracle (sepCodeSet G).oracle (allSubsetsFinset Er)).map fun sepSubs ↦
            checkSepmaxSublist k sepSubs).Dom := by
      refine Nat.rfind_dom.mpr ⟨r₁ - 1, ?_, fun {m} _ ↦ ?_⟩
      · rw [hstep (r₁ - 1), Nat.sub_add_cancel hr₁_pos]
        exact Part.mem_some_iff.mpr (decide_eq_true hr₁_mem).symm
      · rw [hstep m]; exact Part.some_dom _
    obtain ⟨m₀, hm₀⟩ := Part.dom_iff_mem.mp hdom
    have hm₀_true := Nat.rfind_spec hm₀
    rw [hstep m₀, Part.mem_some_iff] at hm₀_true
    refine ⟨m₀ + 1, Nat.le_add_left 1 _, ?_, of_decide_eq_true hm₀_true.symm⟩
    have hne1' : G.ends.toNat ≠ 1 := hne1
    have hdec : decide (G.ends.toNat = 1) = false := decide_eq_false hne1'
    rw [findSepmaxRadiusFromSep, hdec, Bool.cond_false,
      show (Nat.rfind fun m ↦
        (sphereEdgesCode (c, m + 1)).bind fun Er ↦
          (listFilterOracle (sepCodeSet G).oracle (allSubsetsFinset Er)).map fun sepSubs ↦
            checkSepmaxSublist G.ends.toNat sepSubs) = Part.some m₀ from
        Part.eq_some_iff.mpr hm₀, Part.map_some]

private def sepmaxStep1 (O : ℕ →. ℕ) (p : NatGraphCode × ℕ) : Part Sym2NatFinset :=
  (findSepmaxRadiusFromSep O p).bind fun r₀ ↦ sphereEdgesCode (p.1, r₀)

private lemma recursiveIn_sepmaxStep1 (O : ℕ →. ℕ) :
    RecursiveIn {O} (sepmaxStep1 O) :=
  recursiveIn_bind₂ (recursiveIn_findSepmaxRadiusFromSep O)
    (partrec_sphereEdgesCode.comp
      ((Primrec.fst.comp Primrec.fst).pair Primrec.snd).to_comp).recursiveIn

private def mkSepmaxEdgeArg
    (q : ((NatGraphCode × ℕ) × Sym2NatFinset) × Sym2NatFinset) :
    NatGraphCode × Sym2NatFinset :=
  (q.1.1.1, q.1.2)

private lemma primrec_mkSepmaxEdgeArg : Primrec mkSepmaxEdgeArg :=
  ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
    (Primrec.snd.comp Primrec.fst)).of_eq fun _ ↦ rfl

private def mkSepmaxMagicArg
    (t : (((NatGraphCode × ℕ) × Sym2NatFinset) × Sym2NatFinset) × Bool) :
    NatGraphCode × Sym2NatFinset × ℕ × Sym2NatFinset :=
  (t.1.1.1.1, t.1.2, t.1.1.1.2, t.1.1.2)

private lemma primrec_mkSepmaxMagicArg : Primrec mkSepmaxMagicArg :=
  ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
    ((Primrec.snd.comp Primrec.fst).pair
      ((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))).of_eq fun _ ↦ rfl

private def mkSepmaxEqArg
    (t : (((NatGraphCode × ℕ) × Sym2NatFinset) × Sym2NatFinset) × Bool) : ℕ :=
  t.1.1.1.2

private lemma primrec_mkSepmaxEqArg : Primrec mkSepmaxEqArg :=
  (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).of_eq fun _ ↦ rfl

private def sepmaxStep2
    (q : ((NatGraphCode × ℕ) × Sym2NatFinset) × Sym2NatFinset) : Part Bool :=
  (edgeSubsetGraphCode (q.1.1.1, q.1.2)).bind fun hsub ↦
    bif !hsub then Part.some false
    else (magicCompCode (q.1.1.1, q.2, q.1.1.2, q.1.2)).map fun m ↦ decide (m = q.1.1.2)

private lemma partrec_sepmaxStep2 : Partrec sepmaxStep2 := by
  have h1 : Partrec fun q : ((NatGraphCode × ℕ) × Sym2NatFinset) × Sym2NatFinset ↦
      edgeSubsetGraphCode (mkSepmaxEdgeArg q) :=
    partrec_edgeSubsetGraphCode.comp primrec_mkSepmaxEdgeArg.to_comp
  have h2 : Partrec fun t : (((NatGraphCode × ℕ) × Sym2NatFinset) × Sym2NatFinset) × Bool ↦
      (magicCompCode (mkSepmaxMagicArg t)).map fun m ↦ decide (m = mkSepmaxEqArg t) :=
    (partrec_magicCompCode.comp primrec_mkSepmaxMagicArg.to_comp).map
      ((Primrec.eq.comp Primrec.snd (primrec_mkSepmaxEqArg.comp Primrec.fst)).decide).to₂.to_comp
  exact h1.bind (Partrec.cond (Primrec.not.comp Primrec.snd).to_comp
    (Computable.const false).partrec h2)

/-- Uniform oracle algorithm deciding `(E : Set (Sym2 ℕ)) ∈ G.sepmax` from `(c, k)` with
`k = G.ends.toNat` and oracle access to `sepCodeSet G` (`main.tex` L594). -/
def sepmaxFromSepAndEndsAlgo (O : ℕ →. ℕ) (p : (NatGraphCode × ℕ) × Sym2NatFinset) : Part Bool :=
  (sepmaxStep1 O p.1).bind fun Er ↦ sepmaxStep2 (p, Er)

theorem recursiveIn_sepmaxFromSepAndEndsAlgo (O : ℕ →. ℕ) :
    RecursiveIn {O} (sepmaxFromSepAndEndsAlgo O) :=
  recursiveIn_bind₂
    (recursiveIn_comp (recursiveIn_sepmaxStep1 O) Primrec.fst.computableIn)
    partrec_sepmaxStep2.recursiveIn

theorem sepmaxFromSepAndEndsAlgo_eq {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hinf : V(G.toGraph).Infinite) (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) (hends : G.ends < ⊤)
    (E : Sym2NatFinset) [Decidable ((E : Set (Sym2 ℕ)) ∈ G.sepmax)] :
    sepmaxFromSepAndEndsAlgo (sepCodeSet G).oracle ((c, G.ends.toNat), E) =
      Part.some (decide ((E : Set (Sym2 ℕ)) ∈ G.sepmax)) := by
  classical
  have hvne : G.verts.Nonempty := G.vertexSet_toGraph ▸ hconn.nonempty
  obtain ⟨r₀, _, hr₀, hEr₀_mem⟩ := findSepmaxRadiusFromSep_eq hc hinf hconn hloc hends
  obtain ⟨Er, hEr, hEr_coe⟩ := sphereEdgesCode_eq hc hloc hvne r₀
  have hk_eq : (G.ends.toNat : ℕ∞) = G.ends := ENat.natCast_toNat hends.ne
  have hs1 : sepmaxStep1 (sepCodeSet G).oracle (c, G.ends.toNat) = Part.some Er := by
    rw [sepmaxStep1, hr₀, Part.bind_some, hEr]
  rw [sepmaxFromSepAndEndsAlgo, hs1, Part.bind_some, sepmaxStep2,
    edgeSubsetGraphCode_eq hc E, Part.bind_some]
  by_cases hsub : (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph)
  · simp only [hsub, decide_true, Bool.not_true, Bool.cond_false,
      magicCompCode_eq hc hconn (hEr_coe ▸ hEr₀_mem) hk_eq E, Part.map_some, Part.some_inj]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
      SubNatSimpleGraph.sepmax_def, Graph.mem_sepmaxSet_iff, SubNatSimpleGraph.comp_def,
      ← SubNatSimpleGraph.ends_def]
    have hcast := hconn.cast_compCountNat_eq E.finite_toSet
    exact ⟨fun heq ↦ ⟨hsub, E.finite_toSet, by rw [← hcast, heq, hk_eq]⟩,
      fun ⟨_, _, heq⟩ ↦ by rw [← hcast, ← hk_eq, Nat.cast_inj] at heq; exact heq⟩
  · simp only [hsub, decide_false, Bool.not_false, Bool.cond_true, Part.some_inj]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.false_eq_true, false_iff]
    intro hmem
    rw [SubNatSimpleGraph.sepmax_def, Graph.mem_sepmaxSet_iff] at hmem
    exact hsub hmem.1

/-- **Theorem 3.14, Part 1** (`\label{ends+sep=sepmax}`, `main.tex` L567, L591): for every
infinite, connected, highly computable `SubNatSimpleGraph` `G` with finitely many ends:
1. Uniformly in any `c : NatGraphCode` realizing `G` and oracle access to `sepmaxCodeSet G`,
   `endsFromSepmaxAlgo` computes `G.ends.toNat` and `sepFromSepmaxAlgo` decides membership in
   `G.sep`.
2. In particular, `(E : Set (Sym2 ℕ)) ∈ G.sep` is computable relative to `(sepmaxCodeSet G).oracle`,
   and `(sepCodeSet G).oracle ≤ᵀ (sepmaxCodeSet G).oracle`. -/
theorem theorem_3_14_part1 {G : SubNatSimpleGraph}
    (hinf : V(G.toGraph).Infinite) (hG : IsHighlyComputable G)
    (hconn : G.toGraph.Connected) (hends : G.ends < ⊤)
    [∀ E : Sym2NatFinset, Decidable ((E : Set (Sym2 ℕ)) ∈ G.sep)] :
    (∀ O : ℕ →. ℕ, RecursiveIn {O} (endsFromSepmaxAlgo O)) ∧
    (∀ O : ℕ →. ℕ, RecursiveIn {O} (sepFromSepmaxAlgo O)) ∧
    (∀ c : NatGraphCode, RealizesCode c G →
      endsFromSepmaxAlgo (sepmaxCodeSet G).oracle c = Part.some G.ends.toNat ∧
      ∀ E : Sym2NatFinset,
        sepFromSepmaxAlgo (sepmaxCodeSet G).oracle (c, E) =
          Part.some (decide ((E : Set (Sym2 ℕ)) ∈ G.sep))) ∧
    ComputableIn {(sepmaxCodeSet G).oracle}
      (fun E : Sym2NatFinset ↦ decide ((E : Set (Sym2 ℕ)) ∈ G.sep)) ∧
    (sepCodeSet G).oracle ≤ᵀ (sepmaxCodeSet G).oracle := by
  have hloc := ((isHighlyComputable_def G).mp hG).2.1
  obtain ⟨c₀, hc₀⟩ := hG.exists_realizesCode
  have hdec : ComputableIn {(sepmaxCodeSet G).oracle}
      (fun E : Sym2NatFinset ↦ decide ((E : Set (Sym2 ℕ)) ∈ G.sep)) := by
    have hcomp := recursiveIn_comp (recursiveIn_sepFromSepmaxAlgo (sepmaxCodeSet G).oracle)
      ((Computable.const c₀).pair Computable.id).computableIn
    exact hcomp.of_eq fun E ↦ sepFromSepmaxAlgo_eq hc₀ hinf hconn hloc hends E
  have hred : (sepCodeSet G).oracle ≤ᵀ (sepmaxCodeSet G).oracle := by
    have hraw := @turingReducible_encodable_of_computableIn_bool Sym2NatFinset
      (Primcodable.ofDenumerable Sym2NatFinset) (fun E ↦ (E : Set (Sym2 ℕ)) ∈ G.sep)
      (fun E ↦ decide ((E : Set (Sym2 ℕ)) ∈ G.sep)) (sepmaxCodeSet G) hdec
      (fun _ ↦ decide_eq_true_iff)
    have hset : {n : ℕ | ∃ x : Sym2NatFinset,
        @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable x = n ∧
          (x : Set (Sym2 ℕ)) ∈ G.sep} = sepCodeSet G := by
      rw [sepCodeSet_def]
    rwa [hset] at hraw
  exact ⟨recursiveIn_endsFromSepmaxAlgo, recursiveIn_sepFromSepmaxAlgo,
    fun c hc ↦ ⟨endsFromSepmaxAlgo_eq hc hinf hconn hloc hends,
      fun E ↦ sepFromSepmaxAlgo_eq hc hinf hconn hloc hends E⟩,
    hdec, hred⟩

/-- **Theorem 3.14, Part 2** (`\label{ends+sep=sepmax}`, `main.tex` L568, L594): for every
infinite, connected, highly computable `SubNatSimpleGraph` `G` with finitely many ends:
1. Uniformly in any `c : NatGraphCode` realizing `G`, `k = G.ends.toNat`, and oracle access to
   `sepCodeSet G`, `sepmaxFromSepAndEndsAlgo` decides membership in `G.sepmax`.
2. In particular, `(E : Set (Sym2 ℕ)) ∈ G.sepmax` is computable relative to
   `(sepCodeSet G).oracle`, and `(sepmaxCodeSet G).oracle ≤ᵀ (sepCodeSet G).oracle`. -/
theorem theorem_3_14_part2 {G : SubNatSimpleGraph}
    (hinf : V(G.toGraph).Infinite) (hG : IsHighlyComputable G)
    (hconn : G.toGraph.Connected) (hends : G.ends < ⊤)
    [∀ E : Sym2NatFinset, Decidable ((E : Set (Sym2 ℕ)) ∈ G.sepmax)] :
    (∀ O : ℕ →. ℕ, RecursiveIn {O} (sepmaxFromSepAndEndsAlgo O)) ∧
    (∀ c : NatGraphCode, RealizesCode c G →
      ∀ E : Sym2NatFinset,
        sepmaxFromSepAndEndsAlgo (sepCodeSet G).oracle ((c, G.ends.toNat), E) =
          Part.some (decide ((E : Set (Sym2 ℕ)) ∈ G.sepmax))) ∧
    ComputableIn {(sepCodeSet G).oracle}
      (fun E : Sym2NatFinset ↦ decide ((E : Set (Sym2 ℕ)) ∈ G.sepmax)) ∧
    (sepmaxCodeSet G).oracle ≤ᵀ (sepCodeSet G).oracle := by
  have hloc := ((isHighlyComputable_def G).mp hG).2.1
  obtain ⟨c₀, hc₀⟩ := hG.exists_realizesCode
  have hdec : ComputableIn {(sepCodeSet G).oracle}
      (fun E : Sym2NatFinset ↦ decide ((E : Set (Sym2 ℕ)) ∈ G.sepmax)) := by
    have hcomp := recursiveIn_comp (recursiveIn_sepmaxFromSepAndEndsAlgo (sepCodeSet G).oracle)
      ((Computable.const (c₀, G.ends.toNat)).pair Computable.id).computableIn
    exact hcomp.of_eq fun E ↦ sepmaxFromSepAndEndsAlgo_eq hc₀ hinf hconn hloc hends E
  have hred : (sepmaxCodeSet G).oracle ≤ᵀ (sepCodeSet G).oracle := by
    have hraw := @turingReducible_encodable_of_computableIn_bool Sym2NatFinset
      (Primcodable.ofDenumerable Sym2NatFinset) (fun E ↦ (E : Set (Sym2 ℕ)) ∈ G.sepmax)
      (fun E ↦ decide ((E : Set (Sym2 ℕ)) ∈ G.sepmax)) (sepCodeSet G) hdec
      (fun _ ↦ decide_eq_true_iff)
    have hset : {n : ℕ | ∃ x : Sym2NatFinset,
        @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable x = n ∧
          (x : Set (Sym2 ℕ)) ∈ G.sepmax} = sepmaxCodeSet G := by
      rw [sepmaxCodeSet_def]
    rwa [hset] at hraw
  exact ⟨recursiveIn_sepmaxFromSepAndEndsAlgo,
    fun c hc E ↦ sepmaxFromSepAndEndsAlgo_eq hc hinf hconn hloc hends E,
    hdec, hred⟩

/-- **Theorem 3.14** (`\label{ends+sep=sepmax}`, `main.tex`,
L564–570 & L590–595): for a connected highly computable graph `G` with finitely many ends,
oracle access to `G.sepmax` uniformly computes `G.ends` and `G.sep`, and conversely `G.ends`
together with oracle access to `G.sep` uniformly decides `G.sepmax`. -/
theorem theorem_3_14 {G : SubNatSimpleGraph}
    (hinf : V(G.toGraph).Infinite) (hG : IsHighlyComputable G)
    (hconn : G.toGraph.Connected) (hends : G.ends < ⊤)
    [∀ E : Sym2NatFinset, Decidable ((E : Set (Sym2 ℕ)) ∈ G.sep)]
    [∀ E : Sym2NatFinset, Decidable ((E : Set (Sym2 ℕ)) ∈ G.sepmax)] :
    ((∀ O : ℕ →. ℕ, RecursiveIn {O} (endsFromSepmaxAlgo O)) ∧
     (∀ O : ℕ →. ℕ, RecursiveIn {O} (sepFromSepmaxAlgo O)) ∧
     (∀ c : NatGraphCode, RealizesCode c G →
       endsFromSepmaxAlgo (sepmaxCodeSet G).oracle c = Part.some G.ends.toNat ∧
       ∀ E : Sym2NatFinset,
         sepFromSepmaxAlgo (sepmaxCodeSet G).oracle (c, E) =
           Part.some (decide ((E : Set (Sym2 ℕ)) ∈ G.sep)))) ∧
    ((∀ O : ℕ →. ℕ, RecursiveIn {O} (sepmaxFromSepAndEndsAlgo O)) ∧
     (∀ c : NatGraphCode, RealizesCode c G →
       ∀ E : Sym2NatFinset,
         sepmaxFromSepAndEndsAlgo (sepCodeSet G).oracle ((c, G.ends.toNat), E) =
           Part.some (decide ((E : Set (Sym2 ℕ)) ∈ G.sepmax)))) :=
  ⟨let h1 := theorem_3_14_part1 hinf hG hconn hends; ⟨h1.1, h1.2.1, h1.2.2.1⟩,
    let h2 := theorem_3_14_part2 hinf hG hconn hends; ⟨h2.1, h2.2.1⟩⟩

end MainTheorem314

end Papers.arxiv_2409_03113
