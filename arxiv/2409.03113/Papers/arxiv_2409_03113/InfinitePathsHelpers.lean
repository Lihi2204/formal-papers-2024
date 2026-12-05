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
public import Papers.arxiv_2409_03113.SeparationAttachFamilies
public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.SingleOracle.Universal

import PaperLib.Combinatorics.SimpleGraph.KonigRay
import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Computability.Primrec.Code
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Interval
import TauCeti.Computability.RecursiveIn

/-!
# Helpers for Infinite Paths and Separation (Section 4)

Provides core Section 4 definitions (`NatExtensiblePaths`, `pathCodeSet`, `sepSetCode`,
`incidentPairSet`), single-oracle `TauCeti.Oracle.Single.Code` combinators, primitive-recursive and
partial-recursive path and incident-cut evaluators, König ray extensions starting at a given vertex,
and the sound connected-cut criterion `infCompAtIncident_of_connected_cut` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Core Section 4 Definitions and APIs -/

section CoreDefs

/-- Finite sequences of natural numbers extending to a `SimpleGraph.Ray` in
`G.inducedSimpleGraph`. Corresponds to `ExtensiblePaths G.inducedSimpleGraph` (`Path(G)`). -/
def NatExtensiblePaths (G : SubNatSimpleGraph) : Set (List ℕ) :=
  {l : List ℕ | ∃ r : G.inducedSimpleGraph.Ray, l ≠ [] ∧
    ∀ i (hi : i < l.length), (r.1 i).1 = l[i]}

theorem natExtensiblePaths_def (G : SubNatSimpleGraph) :
    NatExtensiblePaths G =
      {l : List ℕ | ∃ r : G.inducedSimpleGraph.Ray, l ≠ [] ∧
        ∀ i (hi : i < l.length), (r.1 i).1 = l[i]} := by
  rw [NatExtensiblePaths]

theorem mem_natExtensiblePaths_iff {G : SubNatSimpleGraph} {l : List ℕ} :
    l ∈ NatExtensiblePaths G ↔ ∃ r : G.inducedSimpleGraph.Ray, l ≠ [] ∧
      ∀ i (hi : i < l.length), (r.1 i).1 = l[i] := by
  rw [NatExtensiblePaths]; rfl

theorem mem_natExtensiblePaths_iff_extensiblePaths {G : SubNatSimpleGraph} {l : List ℕ} :
    l ∈ NatExtensiblePaths G ↔
      ∃ hl : ∀ v ∈ l, v ∈ G.verts,
        l.pmap (fun v hv ↦ (⟨v, hv⟩ : G.verts)) hl ∈ ExtensiblePaths G.inducedSimpleGraph := by
  constructor
  · rintro ⟨r, hne, hall⟩
    have hl : ∀ v ∈ l, v ∈ G.verts := fun v hv ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [← hall i hi]
      exact (r.1 i).2
    refine ⟨hl, mem_extensiblePaths_iff.mpr ⟨r, by simp [hne], fun i hi ↦ ?_⟩⟩
    have hi' : i < l.length := by simpa using hi
    ext
    simpa [hi'] using hall i hi'
  · rintro ⟨hl, hmem⟩
    obtain ⟨r, hne, hall⟩ := mem_extensiblePaths_iff.mp hmem
    refine ⟨r, by intro h0; subst h0; simp at hne, fun i hi ↦ ?_⟩
    have hi' : i < (l.pmap (fun v hv ↦ (⟨v, hv⟩ : G.verts)) hl).length := by simpa using hi
    have h := congrArg Subtype.val (hall i hi')
    simpa [hi] using h

/-- Encoded set in `ℕ` representing `NatExtensiblePaths G` (`Path(G)`). -/
def pathCodeSet (G : SubNatSimpleGraph) : Set ℕ :=
  {n : ℕ | ∃ l : List ℕ, encode l = n ∧ l ∈ NatExtensiblePaths G}

theorem pathCodeSet_def (G : SubNatSimpleGraph) :
    pathCodeSet G = {n : ℕ | ∃ l : List ℕ, encode l = n ∧ l ∈ NatExtensiblePaths G} := by
  rw [pathCodeSet]

@[simp]
theorem mem_pathCodeSet_iff {G : SubNatSimpleGraph} {n : ℕ} :
    n ∈ pathCodeSet G ↔ ∃ l : List ℕ, encode l = n ∧ l ∈ NatExtensiblePaths G := by
  rw [pathCodeSet_def]; rfl

/-- Encoded set in `ℕ` representing `G.sep` via `Sym2NatFinset`. -/
def sepSetCode (G : SubNatSimpleGraph) : Set ℕ :=
  {n : ℕ | ∃ E : Sym2NatFinset,
    @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable E = n ∧
      (E : Set (Sym2 ℕ)) ∈ G.sep}

theorem sepSetCode_def (G : SubNatSimpleGraph) :
    sepSetCode G =
      {n : ℕ | ∃ E : Sym2NatFinset,
        @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable E = n ∧
          (E : Set (Sym2 ℕ)) ∈ G.sep} := by
  rw [sepSetCode]

@[simp]
theorem mem_sepSetCode_iff {G : SubNatSimpleGraph} {n : ℕ} :
    n ∈ sepSetCode G ↔
      ∃ E : Sym2NatFinset,
        @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable E = n ∧
          (E : Set (Sym2 ℕ)) ∈ G.sep := by
  rw [sepSetCode_def]; rfl

theorem encode_mem_sepSetCode_iff {G : SubNatSimpleGraph} (E : Sym2NatFinset) :
    @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable E ∈ sepSetCode G ↔
      (E : Set (Sym2 ℕ)) ∈ G.sep := by
  rw [mem_sepSetCode_iff]
  refine ⟨?_, fun h ↦ ⟨E, rfl, h⟩⟩
  rintro ⟨E', hE', hmem⟩
  rw [@encode_injective Sym2NatFinset
    (Primcodable.ofDenumerable Sym2NatFinset).toEncodable E' E hE'] at hmem
  exact hmem

/-- Set `P` from Lemma 4.3: pairs `(E, v)` with `E ⊆ E(G.toGraph)`,
`v` incident to `E`, and the connected component of `v` in `G \ E` having infinitely many edges. -/
def incidentPairSet (G : SubNatSimpleGraph) : Set (Sym2NatFinset × ℕ) :=
  {p | (p.1 : Set (Sym2 ℕ)) ⊆ E(G.toGraph) ∧ p.2 ∈ incidentVerts G p.1 ∧
    ∃ hv : p.2 ∈ DelV G p.1,
      E(((G.toGraph.deleteEdges (p.1 : Set (Sym2 ℕ))).connectedComponentOf p.2 hv).1).Infinite}

theorem incidentPairSet_def (G : SubNatSimpleGraph) :
    incidentPairSet G =
      {p | (p.1 : Set (Sym2 ℕ)) ⊆ E(G.toGraph) ∧ p.2 ∈ incidentVerts G p.1 ∧
        ∃ hv : p.2 ∈ DelV G p.1,
          E(((G.toGraph.deleteEdges (p.1 : Set (Sym2 ℕ))).connectedComponentOf
            p.2 hv).1).Infinite} := by
  rw [incidentPairSet]

theorem mem_incidentPairSet_iff {G : SubNatSimpleGraph} {E : Sym2NatFinset} {v : ℕ} :
    (E, v) ∈ incidentPairSet G ↔
      (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph) ∧ v ∈ incidentVerts G E ∧
        ∃ hv : v ∈ DelV G E,
          E(((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf v hv).1).Infinite := by
  rw [incidentPairSet_def]; rfl

end CoreDefs

/-! ### 2. Single-Oracle Code Combinators and `Partrec` Graph/Path Evaluators -/

section SCodeCombinators

theorem scode_of_partrec {α : Type} [Primcodable α] {f : α →. ℕ} (hf : Partrec f) :
    ∃ c : TauCeti.Oracle.Single.Code,
      ∀ (O : ℕ →. ℕ) (a : α), TauCeti.Oracle.Single.Code.eval O c (encode a) = f a := by
  obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.1 hf
  refine ⟨cf.toSingleOracleCode, fun O a ↦ ?_⟩
  rw [TauCeti.Oracle.Single.Code.eval_toSingleOracleCode, hcf]
  simp only [encodek, Part.coe_some, Part.bind_some]
  ext x
  simp

theorem scode_of_nat_partrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ c : TauCeti.Oracle.Single.Code,
      ∀ (O : ℕ →. ℕ) (n : ℕ), TauCeti.Oracle.Single.Code.eval O c n = f n := by
  obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.1 hf
  exact ⟨cf.toSingleOracleCode, fun O n ↦ by
    rw [TauCeti.Oracle.Single.Code.eval_toSingleOracleCode, hcf]⟩

theorem scode_of_computable {α : Type} [Primcodable α] {f : α → ℕ} (hf : Computable f) :
    ∃ c : TauCeti.Oracle.Single.Code,
      ∀ (O : ℕ →. ℕ) (a : α), TauCeti.Oracle.Single.Code.eval O c (encode a) = Part.some (f a) :=
  scode_of_partrec hf.partrec

private def scodeIfTrue (cBody : TauCeti.Oracle.Single.Code) : TauCeti.Oracle.Single.Code :=
  TauCeti.Oracle.Single.Code.prec TauCeti.Oracle.Single.Code.right
    (TauCeti.Oracle.Single.Code.comp cBody
      (TauCeti.Oracle.Single.Code.comp TauCeti.Oracle.Single.Code.left
        TauCeti.Oracle.Single.Code.left))

private lemma part_bind_some_nat (a : ℕ) (f : ℕ →. ℕ) :
    (Part.some a >>= f) = f a := Part.bind_some a f

private lemma part_bind_some_part (a : ℕ) (f : ℕ → Part ℕ) :
    (Part.some a >>= f) = f a := Part.bind_some a f

private lemma part_pair_some (a b : ℕ) :
    (Nat.pair <$> Part.some a <*> Part.some b) = Part.some (Nat.pair a b) := by
  rw [Part.map_eq_map, Part.map_some]
  change Part.bind (Part.some (Nat.pair a)) (fun f ↦ Part.map f (Part.some b)) = _
  rw [Part.bind_some, Part.map_some]

private lemma mem_part_bind_nat {p : Part ℕ} {f : ℕ →. ℕ} {y : ℕ} :
    y ∈ (p >>= f) ↔ ∃ a ∈ p, y ∈ f a := Part.mem_bind_iff

private lemma eval_scodeIfTrue_zero (O : ℕ →. ℕ) (cBody : TauCeti.Oracle.Single.Code) (x v : ℕ) :
    TauCeti.Oracle.Single.Code.eval O (scodeIfTrue cBody) (Nat.pair (Nat.pair x v) 0) =
      Part.some v := by
  rw [scodeIfTrue, TauCeti.Oracle.Single.Code.eval_prec_zero,
    TauCeti.Oracle.Single.Code.eval_right, Nat.unpair_pair]

private lemma eval_scodeIfTrue_one (O : ℕ →. ℕ) (cBody : TauCeti.Oracle.Single.Code) (x v : ℕ) :
    TauCeti.Oracle.Single.Code.eval O (scodeIfTrue cBody) (Nat.pair (Nat.pair x v) 1) =
      TauCeti.Oracle.Single.Code.eval O cBody x := by
  rw [scodeIfTrue, TauCeti.Oracle.Single.Code.eval_prec_succ,
    TauCeti.Oracle.Single.Code.eval_prec_zero, TauCeti.Oracle.Single.Code.eval_right,
    Nat.unpair_pair, part_bind_some_part]
  simp only [TauCeti.Oracle.Single.Code.eval_comp, TauCeti.Oracle.Single.Code.eval_left,
    Nat.unpair_pair, part_bind_some_nat]

theorem scode_cond_exists (cGuard cTrue cFalse : TauCeti.Oracle.Single.Code) :
    ∃ c : TauCeti.Oracle.Single.Code,
      (∀ O x, TauCeti.Oracle.Single.Code.eval O cGuard x = Part.some 1 →
        TauCeti.Oracle.Single.Code.eval O c x = TauCeti.Oracle.Single.Code.eval O cTrue x) ∧
      (∀ O x, TauCeti.Oracle.Single.Code.eval O cGuard x = Part.some 0 →
        TauCeti.Oracle.Single.Code.eval O c x = TauCeti.Oracle.Single.Code.eval O cFalse x) := by
  obtain ⟨cId, hId⟩ := scode_of_computable (Computable.id (α := ℕ))
  obtain ⟨cFlip, hflip⟩ := scode_of_computable
    (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).to_comp
  have hId' : ∀ O n, TauCeti.Oracle.Single.Code.eval O cId n = Part.some n := hId
  have hflip' : ∀ O n, TauCeti.Oracle.Single.Code.eval O cFlip n = Part.some (1 - n) := hflip
  let cStep1 := TauCeti.Oracle.Single.Code.comp (scodeIfTrue cFalse)
    (TauCeti.Oracle.Single.Code.pair
      (TauCeti.Oracle.Single.Code.pair cId TauCeti.Oracle.Single.Code.zero)
      (TauCeti.Oracle.Single.Code.comp cFlip cGuard))
  let c := TauCeti.Oracle.Single.Code.comp (scodeIfTrue cTrue)
    (TauCeti.Oracle.Single.Code.pair (TauCeti.Oracle.Single.Code.pair cId cStep1) cGuard)
  refine ⟨c, fun O x hg ↦ ?_, fun O x hg ↦ ?_⟩
  · have hst1 : TauCeti.Oracle.Single.Code.eval O cStep1 x = Part.some 0 := by
      simp only [cStep1, TauCeti.Oracle.Single.Code.eval_comp, TauCeti.Oracle.Single.Code.eval_pair,
        hId', TauCeti.Oracle.Single.Code.eval_zero, hg, part_bind_some_nat, hflip',
        Nat.sub_self, part_pair_some, eval_scodeIfTrue_zero]
    simp only [c, TauCeti.Oracle.Single.Code.eval_comp, TauCeti.Oracle.Single.Code.eval_pair,
      hId', hst1, hg, part_pair_some, part_bind_some_nat, eval_scodeIfTrue_one]
  · have hst1 : TauCeti.Oracle.Single.Code.eval O cStep1 x =
        TauCeti.Oracle.Single.Code.eval O cFalse x := by
      simp only [cStep1, TauCeti.Oracle.Single.Code.eval_comp, TauCeti.Oracle.Single.Code.eval_pair,
        hId', TauCeti.Oracle.Single.Code.eval_zero, hg, part_bind_some_nat, hflip',
        Nat.sub_zero, part_pair_some, eval_scodeIfTrue_one]
    ext y
    simp only [c, TauCeti.Oracle.Single.Code.eval_comp, mem_part_bind_nat,
      TauCeti.Oracle.Single.Code.mem_eval_pair, hId', hg, hst1, Part.mem_some_iff]
    constructor
    · rintro ⟨_, ⟨_, ⟨_, rfl, _, hv, rfl⟩, _, rfl, rfl⟩, hy⟩
      rw [eval_scodeIfTrue_zero, Part.mem_some_iff] at hy
      exact hy ▸ hv
    · intro hy
      refine ⟨Nat.pair (Nat.pair x y) 0, ⟨Nat.pair x y, ⟨x, rfl, y, hy, rfl⟩, 0, rfl, rfl⟩, ?_⟩
      rw [eval_scodeIfTrue_zero]
      exact Part.mem_some _

theorem scode_anyLoop_exists (cStep : TauCeti.Oracle.Single.Code) :
    ∃ cLoop : TauCeti.Oracle.Single.Code, ∀ (O : ℕ →. ℕ) (a m : ℕ),
      (∀ k < m, ∃ b : Bool, TauCeti.Oracle.Single.Code.eval O cStep (Nat.pair a k) =
        Part.some (if b then 1 else 0)) →
      ∃ b : Bool,
        TauCeti.Oracle.Single.Code.eval O cLoop (Nat.pair a m) = Part.some (if b then 1 else 0) ∧
        (b = true ↔ ∃ k < m, TauCeti.Oracle.Single.Code.eval O cStep (Nat.pair a k) =
          Part.some 1) := by
  obtain ⟨cEq1, hEq1⟩ := scode_of_computable
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
      (Primrec.const 1) (Primrec.const 0)).to_comp
  have hEq1' : ∀ O n, TauCeti.Oracle.Single.Code.eval O cEq1 n =
      Part.some (if n = 1 then 1 else 0) := hEq1
  let cGuard := TauCeti.Oracle.Single.Code.comp cEq1
    (TauCeti.Oracle.Single.Code.comp TauCeti.Oracle.Single.Code.right
      TauCeti.Oracle.Single.Code.right)
  let cOne := TauCeti.Oracle.Single.Code.comp TauCeti.Oracle.Single.Code.succ
    TauCeti.Oracle.Single.Code.zero
  let cRun := TauCeti.Oracle.Single.Code.comp cStep
    (TauCeti.Oracle.Single.Code.pair TauCeti.Oracle.Single.Code.left
      (TauCeti.Oracle.Single.Code.comp TauCeti.Oracle.Single.Code.left
        TauCeti.Oracle.Single.Code.right))
  obtain ⟨cBody, hBody1, hBody0⟩ := scode_cond_exists cGuard cOne cRun
  refine ⟨TauCeti.Oracle.Single.Code.prec TauCeti.Oracle.Single.Code.zero cBody,
    fun O a m hstep ↦ ?_⟩
  induction m with
  | zero =>
    refine ⟨false, ?_, by simp⟩
    rw [TauCeti.Oracle.Single.Code.eval_prec_zero, TauCeti.Oracle.Single.Code.eval_zero]
    rfl
  | succ k ih =>
    obtain ⟨bk, hbk, hbk_iff⟩ := ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    rw [TauCeti.Oracle.Single.Code.eval_prec_succ, hbk, part_bind_some_part]
    cases bk
    · have hg : TauCeti.Oracle.Single.Code.eval O cGuard
          (Nat.pair a (Nat.pair k (if false = true then 1 else 0))) = Part.some 0 := by
        simp only [cGuard, TauCeti.Oracle.Single.Code.eval_comp,
          TauCeti.Oracle.Single.Code.eval_right, Nat.unpair_pair, part_bind_some_nat, hEq1',
          Bool.false_eq_true, ↓reduceIte, zero_ne_one]
      rw [hBody0 O _ hg]
      simp only [cRun, TauCeti.Oracle.Single.Code.eval_comp, TauCeti.Oracle.Single.Code.eval_pair,
        TauCeti.Oracle.Single.Code.eval_left, TauCeti.Oracle.Single.Code.eval_right,
        Nat.unpair_pair, part_bind_some_nat, part_pair_some]
      obtain ⟨b, hb⟩ := hstep k (Nat.lt_succ_self k)
      refine ⟨b, hb, ?_⟩
      constructor
      · intro hbt
        exact ⟨k, Nat.lt_succ_self k, by simp [hb, hbt]⟩
      · rintro ⟨j, hj, hj1⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact absurd (hbk_iff.mpr ⟨j, hlt, hj1⟩) (by decide)
        · rw [hb] at hj1
          have := Part.some_inj.mp hj1
          cases b <;> simp_all
    · have hg : TauCeti.Oracle.Single.Code.eval O cGuard
          (Nat.pair a (Nat.pair k (if true = true then 1 else 0))) = Part.some 1 := by
        simp only [cGuard, TauCeti.Oracle.Single.Code.eval_comp,
          TauCeti.Oracle.Single.Code.eval_right, Nat.unpair_pair, part_bind_some_nat, hEq1',
          ↓reduceIte]
      rw [hBody1 O _ hg]
      refine ⟨true, by simp only [cOne, TauCeti.Oracle.Single.Code.eval_comp,
        TauCeti.Oracle.Single.Code.eval_zero, part_bind_some_nat,
        TauCeti.Oracle.Single.Code.eval_succ, ↓reduceIte], ?_⟩
      simp only [true_iff]
      obtain ⟨j, hj, hj1⟩ := hbk_iff.mp rfl
      exact ⟨j, Nat.lt_succ_of_lt hj, hj1⟩

end SCodeCombinators

section GraphPathEvaluators

open Primrec (fst snd const pair eq ite cond option_some option_bind option_map list_cons
  list_append list_length list_foldr list_map nat_add unpair)

private def adjPairsStep (x : ℕ) (acc : Option ℕ × List (ℕ × ℕ)) : Option ℕ × List (ℕ × ℕ) :=
  (some x, Option.casesOn acc.1 acc.2 fun y ↦ (x, y) :: acc.2)

private lemma primrec₂_adjPairsStep :
    Primrec₂ fun (_ : List ℕ) (p : ℕ × Option ℕ × List (ℕ × ℕ)) ↦ adjPairsStep p.1 p.2 := by
  have h1 : Primrec fun q : List ℕ × ℕ × Option ℕ × List (ℕ × ℕ) ↦ some q.2.1 :=
    option_some.comp (fst.comp snd)
  have hcons : Primrec₂ (fun (q : List ℕ × ℕ × Option ℕ × List (ℕ × ℕ)) (y : ℕ) ↦
      (q.2.1, y) :: q.2.2.2) :=
    (list_cons.comp ((fst.comp (snd.comp fst)).pair snd)
      (snd.comp (snd.comp (snd.comp fst)))).to₂
  let h2 := Primrec.option_casesOn (α := List ℕ × ℕ × Option ℕ × List (ℕ × ℕ))
    (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)) hcons
  exact (h1.pair h2).to₂.of_eq fun _ _ ↦ rfl

/-- Consecutive vertex pairs along a list `[v₀, v₁, ..., vₙ]`. -/
def adjPairs (l : List ℕ) : List (ℕ × ℕ) :=
  (l.foldr adjPairsStep (none, [])).2

theorem primrec_adjPairs : Primrec adjPairs :=
  (snd.comp (list_foldr Primrec.id (const (none, [])) primrec₂_adjPairsStep)).of_eq fun _ ↦ rfl

theorem mem_adjPairs_iff {l : List ℕ} {a b : ℕ} :
    (a, b) ∈ adjPairs l ↔ ∃ i, ∃ hi : i + 1 < l.length, l[i] = a ∧ l[i + 1] = b := by
  induction l with
  | nil => simp [adjPairs]
  | cons x xs ih =>
    cases xs with
    | nil => simp [adjPairs, adjPairsStep]
    | cons y ys =>
      have h1 : ((y :: ys).foldr adjPairsStep (none, [])).1 = some y := by
        simp [List.foldr_cons, adjPairsStep]
      change (a, b) ∈ (adjPairsStep x ((y :: ys).foldr adjPairsStep (none, []))).2 ↔ _
      rw [adjPairsStep, h1]
      dsimp only
      change (a, b) ∈ (x, y) :: adjPairs (y :: ys) ↔ _
      simp only [List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
        · exact ⟨0, by simp, rfl, rfl⟩
        · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, rfl, rfl⟩
      · rintro ⟨i, hi, ha, hb⟩
        cases i with
        | zero => exact .inl ⟨ha.symm, hb.symm⟩
        | succ i =>
          exact .inr ⟨i, by simp only [List.length_cons] at hi ⊢; omega, ha, hb⟩

/-- Primitive-recursive `Nodup` check on `List ℕ`. -/
def listNodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !decide (x ∈ xs) && listNodupBool xs

theorem primrec_listNodupBool : Primrec listNodupBool := by
  have hstep : Primrec₂ fun (_ : List ℕ) (p : ℕ × List ℕ × Bool) ↦
      !decide (p.1 ∈ p.2.1) && p.2.2 :=
    (Primrec.and.comp (Primrec.not.comp
      (primrecRel_listMem.comp (fst.comp snd) (fst.comp (snd.comp snd))).decide)
      (snd.comp (snd.comp snd))).to₂
  exact (Primrec.list_rec Primrec.id (const true) hstep).of_eq fun l ↦ by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      exact congrArg (fun b ↦ !decide (x ∈ xs) && b) ih

theorem listNodupBool_eq_true_iff {l : List ℕ} : listNodupBool l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [listNodupBool]
  | cons x xs ih => simp [listNodupBool, ih]

/-- Bounded check whether `l` is a valid simple path in the graph realized by `cs.1`. -/
def trySimplePath (cs : CS) (l : List ℕ) : Option Bool :=
  if l = [] || !listNodupBool l then some false
  else
    (listFlatMapOpt (fun (cs' : CS) (v : ℕ) ↦
      (tryVert cs' v).map fun b ↦ [b]) cs l).bind fun vs ↦
      (listFlatMapOpt (fun (cs' : CS) (p : ℕ × ℕ) ↦
        (tryEdge cs' p.1 p.2).map fun b ↦ [b]) cs (adjPairs l)).map fun es ↦
        vs.all id && es.all id

theorem primrec₂_trySimplePath : Primrec₂ trySimplePath := by
  have hbad : Primrec₂ fun (_ : CS) (l : List ℕ) ↦ l = [] || !listNodupBool l :=
    (Primrec.or.comp (eq.comp snd (const [])).decide
      (Primrec.not.comp (primrec_listNodupBool.comp snd))).to₂
  have hvs : Primrec₂ fun (cs : CS) (l : List ℕ) ↦
      listFlatMapOpt (fun (cs' : CS) (v : ℕ) ↦ (tryVert cs' v).map fun b ↦ [b]) cs l :=
    (primrec_listFlatMapOpt
      (option_map primrec₂_tryVert (list_cons.comp snd (const [])).to₂).to₂ fst snd).to₂
  have hes : Primrec₂ fun (cs : CS) (l : List ℕ) ↦
      listFlatMapOpt (fun (cs' : CS) (p : ℕ × ℕ) ↦ (tryEdge cs' p.1 p.2).map fun b ↦ [b])
        cs (adjPairs l) :=
    (primrec_listFlatMapOpt (option_map
      (primrec_tryEdge.comp (fst.pair ((fst.comp snd).pair (snd.comp snd))))
      (list_cons.comp snd (const [])).to₂).to₂ fst (primrec_adjPairs.comp snd)).to₂
  have hall : Primrec (fun l : List Bool ↦ l.all id) :=
    primrec_listAll_bool Primrec.id snd.to₂
  exact (ite (eq.comp (hbad.comp fst snd) (const true)) (const (some false))
    (option_bind (hvs.comp fst snd)
      (option_map (hes.comp (fst.comp fst) (snd.comp fst))
        (Primrec.and.comp (hall.comp (snd.comp fst)) (hall.comp snd)).to₂).to₂)).to₂.of_eq
    fun _ _ ↦ rfl

theorem trySimplePath_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph} (hc : RealizesCode c G)
    {s : ℕ} {l : List ℕ} {b : Bool} (h : trySimplePath (c, s) l = some b) :
    b = true ↔ l ≠ [] ∧ l.Nodup ∧ (∀ v ∈ l, v ∈ G.verts) ∧
      ∀ i (hi : i + 1 < l.length), G.graph.Adj l[i] l[i + 1] := by
  rw [trySimplePath] at h
  split_ifs at h with hbad
  · obtain rfl := Option.some.inj h
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hne hnd _ _
    simp [hne, listNodupBool_eq_true_iff.mpr hnd] at hbad
  · have hgood : l ≠ [] ∧ l.Nodup := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or,
        Bool.not_eq_false, listNodupBool_eq_true_iff] at hbad
      exact hbad
    obtain ⟨vs, hvs, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp hrest
    obtain ⟨hall_vs, hm_vs⟩ := mem_listFlatMapOpt hvs
    obtain ⟨hall_es, hm_es⟩ := mem_listFlatMapOpt hes
    simp only [Bool.and_eq_true, List.all_eq_true, id_eq]
    constructor
    · rintro ⟨hvT, heT⟩
      refine ⟨hgood.1, hgood.2, fun v hv ↦ ?_, fun i hi ↦ ?_⟩
      · obtain ⟨_, hopt⟩ := hall_vs v hv
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hopt
        have hbin : b ∈ vs := (hm_vs b).mpr ⟨v, hv, [b], hopt, List.mem_singleton.mpr rfl⟩
        rw [hvT b hbin] at hb
        exact (tryVert_eq_some hc hb).mp rfl
      · have hp : (l[i], l[i + 1]) ∈ adjPairs l := mem_adjPairs_iff.mpr ⟨i, hi, rfl, rfl⟩
        obtain ⟨_, hopt_p⟩ := hall_es (l[i], l[i + 1]) hp
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hopt_p
        have hbin : b ∈ es := (hm_es b).mpr
          ⟨(l[i], l[i + 1]), hp, [b], hopt_p, List.mem_singleton.mpr rfl⟩
        rw [heT b hbin] at hb
        exact (tryEdge_eq_some hc hb).mp rfl
    · rintro ⟨_, _, hV, hE⟩
      refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
      · obtain ⟨v, hv, _, hopt, hmem⟩ := (hm_vs b).mp hb
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hopt
        rw [List.mem_singleton] at hmem; subst hmem
        exact (tryVert_eq_some hc hb').mpr (hV v hv)
      · obtain ⟨p, hp, _, hopt, hmem⟩ := (hm_es b).mp hb
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hopt
        rw [List.mem_singleton] at hmem; subst hmem
        obtain ⟨i, hi, ha, hb⟩ := mem_adjPairs_iff.mp hp
        rw [← ha, ← hb] at hb'
        exact (tryEdge_eq_some hc hb').mpr (hE i hi)

theorem trySimplePath_exists {c : NatGraphCode} {G : SubNatSimpleGraph} (hc : RealizesCode c G)
    (l : List ℕ) : ∃ s b, trySimplePath (c, s) l = some b := by
  by_cases hbad : (l = [] || !listNodupBool l) = true
  · exact ⟨0, false, by rw [trySimplePath]; simp [hbad]⟩
  · have hrc := (realizesCode_def c G).mp hc
    obtain ⟨sv, hsv⟩ := evaln_exists_bound (Nat.Partrec.Code.ofNatCode c.vCode) l.toFinset
      fun v _ ↦ Part.dom_iff_mem.mpr ⟨_, (hrc.1 v).choose_spec.1⟩
    let ps := (adjPairs l).toFinset.image fun p ↦ Nat.pair p.1 p.2
    obtain ⟨se, hse⟩ := evaln_exists_bound (Nat.Partrec.Code.ofNatCode c.eCode) ps fun n hn ↦ by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hn
      exact Part.dom_iff_mem.mpr ⟨_, (hrc.2.1 p.1 p.2).choose_spec.1⟩
    let s := max sv se
    have hsv' : ∀ v ∈ l, ∃ b, tryVert (c, s) v = some b := fun v hv ↦ by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hsv v (List.mem_toFinset.mpr hv))
      exact ⟨decide (y = 1), by
        rw [tryVert_def, Nat.Partrec.Code.evaln_mono (le_max_left _ _) hy]; rfl⟩
    have hse' : ∀ p ∈ adjPairs l, ∃ b, tryEdge (c, s) p.1 p.2 = some b := fun p hp ↦ by
      have hp' : Nat.pair p.1 p.2 ∈ ps := Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hse _ hp')
      exact ⟨decide (y = 1), by
        rw [tryEdge_def, Nat.Partrec.Code.evaln_mono (le_max_right _ _) hy]; rfl⟩
    obtain ⟨vs, hvs⟩ := isSome_listFlatMapOpt
      (f := fun (cs' : CS) (v : ℕ) ↦ (tryVert cs' v).map fun b ↦ [b]) (a := (c, s)) (l := l)
      fun v hv ↦ let ⟨b, hb⟩ := hsv' v hv; ⟨[b], by rw [hb]; rfl⟩
    obtain ⟨es, hes⟩ := isSome_listFlatMapOpt
      (f := fun (cs' : CS) (p : ℕ × ℕ) ↦ (tryEdge cs' p.1 p.2).map fun b ↦ [b])
      (a := (c, s)) (l := adjPairs l) fun p hp ↦ let ⟨b, hb⟩ := hse' p hp; ⟨[b], by rw [hb]; rfl⟩
    refine ⟨s, vs.all id && es.all id, ?_⟩
    rw [trySimplePath, ite_eq_right_iff.mpr fun hy ↦ absurd hy hbad, hvs, Option.bind_some, hes,
      Option.map_some]

/-- Partial-recursive check whether `l` is a non-empty simple path in `G` realized by `c`. -/
def simplePathCode (p : NatGraphCode × List ℕ) : Part Bool :=
  Nat.rfindOpt fun s ↦ trySimplePath (p.1, s) p.2

theorem partrec_simplePathCode : Partrec simplePathCode :=
  Partrec.rfindOpt (primrec₂_trySimplePath.comp
    ((fst.comp fst).pair snd) (snd.comp fst)).to₂.to_comp

theorem simplePathCode_eq {c : NatGraphCode} {G : SubNatSimpleGraph} (hc : RealizesCode c G)
    (l : List ℕ) :
    ∃ b : Bool, simplePathCode (c, l) = Part.some b ∧
      (b = true ↔ l ≠ [] ∧ l.Nodup ∧ (∀ v ∈ l, v ∈ G.verts) ∧
        ∀ i (hi : i + 1 < l.length), G.graph.Adj l[i] l[i + 1]) := by
  classical
  have hdec : simplePathCode (c, l) = Part.some (decide (l ≠ [] ∧ l.Nodup ∧
      (∀ v ∈ l, v ∈ G.verts) ∧ ∀ i (hi : i + 1 < l.length), G.graph.Adj l[i] l[i + 1])) := by
    rw [simplePathCode]
    refine rfindOpt_eq_some_of (trySimplePath_exists hc l) fun s b hb ↦ ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact trySimplePath_eq_some hc hb
  exact ⟨_, hdec, decide_eq_true_iff⟩

/-- Bounded enumeration of all edges of `G` incident to vertices in `S`. -/
def tryIncidentEdgesOfFinset (cs : CS) (S : Finset ℕ) : Option Sym2NatFinset :=
  (tryIncidentEdgesBy (fun (_ : Unit) _ _ ↦ true) (cs, ()) (finsetToList S)).map List.toFinset

theorem primrec₂_tryIncidentEdgesOfFinset : Primrec₂ tryIncidentEdgesOfFinset := by
  have hinc : Primrec₂ (tryIncidentEdgesBy (fun (_ : Unit) (_ _ : ℕ) ↦ true)) :=
    primrec₂_tryIncidentEdgesBy (const true)
  have h1 : Primrec fun p : CS × Finset ℕ ↦
      tryIncidentEdgesBy (fun (_ : Unit) (_ _ : ℕ) ↦ true) (p.1, ()) (finsetToList p.2) :=
    hinc.comp (fst.pair (const ())) (primrec_finsetToList.comp snd)
  exact (option_map h1 (primrec_listToFinset.comp snd).to₂).to₂.of_eq fun _ _ ↦ rfl

/-- Partial-recursive computation of all edges of `G` incident to some vertex in `S`. -/
def incidentEdgesOfFinsetCode (p : NatGraphCode × Finset ℕ) : Part Sym2NatFinset :=
  Nat.rfindOpt fun s ↦ tryIncidentEdgesOfFinset (p.1, s) p.2

theorem partrec_incidentEdgesOfFinsetCode : Partrec incidentEdgesOfFinsetCode :=
  Partrec.rfindOpt (primrec₂_tryIncidentEdgesOfFinset.comp
    ((fst.comp fst).pair snd) (snd.comp fst)).to₂.to_comp

theorem incidentEdgesOfFinsetCode_eq {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {S : Finset ℕ} (hSV : (S : Set ℕ) ⊆ G.verts) :
    ∃ E : Sym2NatFinset, incidentEdgesOfFinsetCode (c, S) = Part.some E ∧
      (E : Set (Sym2 ℕ)) = {e ∈ E(G.toGraph) | ∃ u ∈ S, G.toGraph.Inc e u} := by
  obtain ⟨B, s, hcr, hcov, _⟩ := exists_codeReady_covering hc (S : Set ℕ) S.finite_toSet ∅
  obtain ⟨out, hout⟩ := tryIncidentEdgesBy_ready (fun (_ : Unit) _ _ ↦ true) (cs := (c, s))
    (a := ()) (vs := finsetToList S) fun u hu ↦
      have huS := hcov u (mem_finsetToList.mp hu)
      tryNeighbors_ready hc hcr huS.1 huS.2
  have hex : ∃ s, ∃ E : Sym2NatFinset, tryIncidentEdgesOfFinset (c, s) S = some E :=
    ⟨s, out.toFinset, by rw [tryIncidentEdgesOfFinset, hout, Option.map_some]⟩
  have hdom : (incidentEdgesOfFinsetCode (c, S)).Dom :=
    let ⟨s', E', h'⟩ := hex; Nat.rfindOpt_dom.mpr ⟨s', E', h'⟩
  obtain ⟨E, hE⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec hE
  rw [tryIncidentEdgesOfFinset] at hs'
  obtain ⟨raw, hraw, rfl⟩ := Option.map_eq_some_iff.mp hs'
  obtain ⟨_, hm⟩ := tryIncidentEdgesBy_eq_some hc hraw
  refine ⟨raw.toFinset, Part.eq_some_iff.mpr hE, ?_⟩
  ext e
  simp only [List.coe_toFinset, hm, mem_finsetToList, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, huS, w, hadj, _, rfl⟩
    have huG : u ∈ G.verts := hSV huS
    have hwG : w ∈ G.verts := (G.mem_of_adj hadj).2
    have hlink : G.toGraph.IsLink s(u, w) u w := G.toGraph_isLink.mpr ⟨huG, hwG, hadj, rfl⟩
    exact ⟨hlink.edge_mem, u, huS, hlink.inc_left⟩
  · rintro ⟨_, u, huS, w, hlink⟩
    obtain ⟨_, _, hadj, rfl⟩ := G.toGraph_isLink.mp hlink
    exact ⟨u, huS, w, hadj, trivial, rfl⟩

/-- Bounded enumeration of neighbors of `v` in `G` not appearing in `l`. -/
def tryNeighborsNotIn (cs : CS) (p : ℕ × List ℕ) : Option (List ℕ) :=
  (tryNeighbors cs p.1).map fun ws ↦ ws.filter fun w ↦ !decide (w ∈ p.2)

theorem primrec₂_tryNeighborsNotIn : Primrec₂ tryNeighborsNotIn := by
  have hnb : Primrec fun q : CS × ℕ × List ℕ ↦ tryNeighbors q.1 q.2.1 :=
    primrec₂_tryNeighbors.comp fst (fst.comp snd)
  have hpred : Primrec₂ fun (q : (CS × ℕ × List ℕ) × List ℕ) (w : ℕ) ↦ !decide (w ∈ q.1.2.2) :=
    (Primrec.not.comp (primrecRel_listMem.comp snd
      (snd.comp (snd.comp (fst.comp fst)))).decide).to₂
  have hflt : Primrec₂ fun (q : CS × ℕ × List ℕ) (ws : List ℕ) ↦
      ws.filter fun w ↦ !decide (w ∈ q.2.2) :=
    (primrec_listFilter_bool (α := (CS × ℕ × List ℕ) × List ℕ) (β := ℕ) snd hpred).to₂
  exact (option_map hnb hflt).to₂.of_eq fun _ _ ↦ rfl

/-- Partial-recursive list of neighbors of `v` not in `l`. -/
def neighborsNotInCode (p : NatGraphCode × ℕ × List ℕ) : Part (List ℕ) :=
  Nat.rfindOpt fun s ↦ tryNeighborsNotIn (p.1, s) p.2

theorem partrec_neighborsNotInCode : Partrec neighborsNotInCode :=
  Partrec.rfindOpt (primrec₂_tryNeighborsNotIn.comp
    ((fst.comp fst).pair snd) (snd.comp fst)).to₂.to_comp

theorem neighborsNotInCode_eq {c : NatGraphCode} {G : SubNatSimpleGraph} (hc : RealizesCode c G)
    (v : ℕ) (l : List ℕ) :
    ∃ U : List ℕ, neighborsNotInCode (c, v, l) = Part.some U ∧
      U.Nodup ∧ ∀ u, u ∈ U ↔ G.graph.Adj v u ∧ u ∉ l := by
  obtain ⟨B, s, hcr, hcov, _⟩ := exists_codeReady_covering hc {v} (Set.finite_singleton v) ∅
  obtain ⟨ws0, hws0⟩ := tryNeighbors_ready hc hcr (hcov v rfl).1 (hcov v rfl).2
  have hex : ∃ s U, tryNeighborsNotIn (c, s) (v, l) = some U :=
    ⟨s, _, by rw [tryNeighborsNotIn, hws0, Option.map_some]⟩
  have hdom : (neighborsNotInCode (c, v, l)).Dom :=
    let ⟨s', U', h'⟩ := hex; Nat.rfindOpt_dom.mpr ⟨s', U', h'⟩
  obtain ⟨U, hU⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec hU
  rw [tryNeighborsNotIn] at hs'
  obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.mp hs'
  obtain ⟨hnd, hadj⟩ := tryNeighbors_eq_some hc hws
  refine ⟨ws.filter fun w ↦ !decide (w ∈ l), Part.eq_some_iff.mpr hU, hnd.filter _, fun u ↦ ?_⟩
  simp [hadj u]

private def cutInfFilterAux (p : NatGraphCode × Sym2NatFinset × ℕ) (m : ℕ) :
    Option (List (Sym2 ℕ)) :=
  tryFilterEdges (p.1, m.unpair.2) p.2.1

private lemma primrec_cutInfFilterAux :
    Primrec fun q : (NatGraphCode × Sym2NatFinset × ℕ) × ℕ ↦ cutInfFilterAux q.1 q.2 :=
  primrec₂_tryFilterEdges.comp ((fst.comp fst).pair (snd.comp (unpair.comp snd)))
    (fst.comp (snd.comp fst))

private def cutInfCompAux (q : (NatGraphCode × Sym2NatFinset × ℕ) × ℕ)
    (eL : List (Sym2 ℕ)) : Option ℕ :=
  tryCompApproxList (((q.1.1, q.2.unpair.2), eL), q.2.unpair.1)

private lemma primrec₂_cutInfCompAux : Primrec₂ cutInfCompAux :=
  (primrec_tryCompApproxList.comp
    ((((fst.comp (fst.comp fst)).pair (snd.comp (unpair.comp (snd.comp fst)))).pair snd).pair
      (fst.comp (unpair.comp (snd.comp fst))))).to₂.of_eq fun _ _ ↦ rfl

private def cutInfStableAux (q : (NatGraphCode × Sym2NatFinset × ℕ) × ℕ)
    (eL : List (Sym2 ℕ)) : Option (Bool × List (Sym2 ℕ)) :=
  tryBallStable (((q.1.1, q.2.unpair.2), eL), q.2.unpair.1) q.1.2.2

private lemma primrec₂_cutInfStableAux : Primrec₂ cutInfStableAux :=
  (primrec₂_tryBallStable.comp
    ((((fst.comp (fst.comp fst)).pair (snd.comp (unpair.comp (snd.comp fst)))).pair snd).pair
      (fst.comp (unpair.comp (snd.comp fst))))
    (snd.comp (snd.comp (fst.comp fst)))).to₂.of_eq fun _ _ ↦ rfl

/-- Bounded step for deciding infinite component in the `E ∉ G.sep` branch of Lemma 4.3. -/
def tryCutInfNotSep (p : NatGraphCode × Sym2NatFinset × ℕ) (m : ℕ) : Option Bool :=
  (cutInfFilterAux p m).bind fun eL ↦
    (cutInfCompAux (p, m) eL).bind fun ca ↦
      if ca ≠ 1 then none else (cutInfStableAux (p, m) eL).map fun r ↦ !r.1

theorem primrec₂_tryCutInfNotSep : Primrec₂ tryCutInfNotSep := by
  have hst : Primrec₂ fun (q : ((NatGraphCode × Sym2NatFinset × ℕ) × ℕ) × List (Sym2 ℕ)) (_ : ℕ) ↦
      (cutInfStableAux q.1 q.2).map fun r ↦ !r.1 :=
    (option_map (primrec₂_cutInfStableAux.comp (fst.comp fst) (snd.comp fst))
      (Primrec.not.comp (fst.comp snd)).to₂).to₂
  have hcheck : Primrec₂ fun (q : ((NatGraphCode × Sym2NatFinset × ℕ) × ℕ) × List (Sym2 ℕ))
      (ca : ℕ) ↦ if ca ≠ 1 then none else (cutInfStableAux q.1 q.2).map fun r ↦ !r.1 :=
    (ite (eq.comp snd (const 1)) hst (const none)).to₂.of_eq fun q ca ↦ by
      by_cases h1 : ca = 1 <;> simp [h1]
  have hinner : Primrec₂ fun (q : (NatGraphCode × Sym2NatFinset × ℕ) × ℕ)
      (eL : List (Sym2 ℕ)) ↦ (cutInfCompAux q eL).bind fun ca ↦
        if ca ≠ 1 then none else (cutInfStableAux q eL).map fun r ↦ !r.1 :=
    (option_bind primrec₂_cutInfCompAux hcheck).to₂
  exact (option_bind primrec_cutInfFilterAux hinner).to₂.of_eq fun _ _ ↦ rfl

/-- Partial-recursive decider for the `E ∉ G.sep` branch of Lemma 4.3. -/
def cutInfNotSepCode (p : NatGraphCode × Sym2NatFinset × ℕ) : Part Bool :=
  Nat.rfindOpt (tryCutInfNotSep p)

theorem partrec_cutInfNotSepCode : Partrec cutInfNotSepCode :=
  Partrec.rfindOpt primrec₂_tryCutInfNotSep.to_comp

private def cutInfRes (r : Bool × List (Sym2 ℕ)) : ℕ :=
  if r.1 = true then 1 else
    2 + @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable r.2.toFinset

private lemma primrec_cutInfRes : Primrec cutInfRes :=
  (ite (eq.comp fst (const true)) (const 1)
    (nat_add.comp (const 2)
      ((@Primrec.encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset)).comp
        (primrec_listToFinset.comp snd)))).of_eq
    fun ⟨b, _⟩ ↦ by cases b <;> rfl

private def cutInfStepAux (q : (NatGraphCode × Sym2NatFinset × ℕ) × ℕ)
    (eL : List (Sym2 ℕ)) : ℕ :=
  Option.casesOn (cutInfStableAux q eL) 0 cutInfRes

private lemma primrec₂_cutInfStepAux : Primrec₂ cutInfStepAux :=
  (Primrec.option_casesOn (α := ((NatGraphCode × Sym2NatFinset × ℕ) × ℕ) × List (Sym2 ℕ))
    primrec₂_cutInfStableAux (const 0) (primrec_cutInfRes.comp snd).to₂).to₂.of_eq fun _ _ ↦ rfl

/-- Total primitive-recursive step evaluator for the `E ∈ G.sep` branch of Lemma 4.3.
Outputs `0` if fuel is insufficient, `1` if `walkEdgeSet` stabilized (component is finite),
or `2 + encode bs.toFinset` when `walkEdgeSet` grew at radius `r`. -/
def tryCutInfSepStep (p : NatGraphCode × Sym2NatFinset × ℕ) (m : ℕ) : ℕ :=
  match cutInfFilterAux p m with
  | none => 0
  | some eL =>
    match cutInfStableAux (p, m) eL with
    | none => 0
    | some r => cutInfRes r

theorem primrec₂_tryCutInfSepStep : Primrec₂ tryCutInfSepStep :=
  (Primrec.option_casesOn (α := (NatGraphCode × Sym2NatFinset × ℕ) × ℕ)
    primrec_cutInfFilterAux (const 0) primrec₂_cutInfStepAux).to₂.of_eq fun p m ↦ by
      dsimp only [tryCutInfSepStep]
      cases cutInfFilterAux p m with
      | none => rfl
      | some eL =>
        dsimp only [cutInfStepAux]
        cases cutInfStableAux (p, m) eL <;> rfl

end GraphPathEvaluators

/-! ### 3. König Ray Extensions and Connected-Cut Criterion -/

section KonigAndCutAnalysis

private lemma path_to_ray_start {V : Type*} {H : SimpleGraph V} {r' : ℕ → V} (hr' : H.IsRay r')
    {a b : V} (p : H.Walk a b) (hp : p.IsPath) (hb : b ∈ Set.range r') :
    ∃ ρ : ℕ → V, H.IsRay ρ ∧ ρ 0 = a ∧ Set.range ρ ⊆ {z : V | z ∈ p.support} ∪ Set.range r' := by
  induction p with
  | nil =>
    obtain ⟨m, rfl⟩ := hb
    refine ⟨fun n ↦ r' (m + n), ⟨fun _ _ h ↦ by have := hr'.1 h; omega, fun n ↦ hr'.2 (m + n)⟩,
      rfl, fun _ ⟨n, hn⟩ ↦ .inr ⟨m + n, hn⟩⟩
  | @cons a u b hadj q ih =>
    by_cases ha : a ∈ Set.range r'
    · obtain ⟨m, rfl⟩ := ha
      refine ⟨fun n ↦ r' (m + n), ⟨fun _ _ h ↦ by have := hr'.1 h; omega, fun n ↦ hr'.2 (m + n)⟩,
        rfl, fun _ ⟨n, hn⟩ ↦ .inr ⟨m + n, hn⟩⟩
    · have hnd : (SimpleGraph.Walk.cons hadj q).support.Nodup := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hq_path : q.IsPath := hp.of_cons
      obtain ⟨ρ', hρ'_ray, hρ'0, hρ'_range⟩ := ih hq_path hb
      let ρ : ℕ → V := fun n ↦ match n with | 0 => a | k + 1 => ρ' k
      have ha_not : a ∉ Set.range ρ' := by
        rintro ⟨k, hk⟩
        rcases hρ'_range ⟨k, hk⟩ with hq | hr
        · exact hnd.1 hq
        · exact ha hr
      refine ⟨ρ, ⟨fun i j hij ↦ ?_, fun n ↦ ?_⟩, rfl, fun z ⟨n, hn⟩ ↦ ?_⟩
      · cases i <;> cases j
        · rfl
        · exact absurd ⟨_, hij.symm⟩ ha_not
        · exact absurd ⟨_, hij⟩ ha_not
        · exact congrArg Nat.succ (hρ'_ray.1 hij)
      · cases n with
        | zero => change H.Adj a (ρ' 0); rw [hρ'0]; exact hadj
        | succ k => exact hρ'_ray.2 k
      · cases n with
        | zero => exact .inl (by rw [← hn]; exact SimpleGraph.Walk.start_mem_support _)
        | succ k =>
          rcases hρ'_range ⟨k, hn⟩ with hq | hr
          · exact .inl (List.mem_cons_of_mem a hq)
          · exact .inr hr

/-- Every infinite-edge connected component `C` of `G \ F` (when `G` is locally finite) admits a
`SimpleGraph.Ray` in `delSG G F` starting at any vertex `u ∈ V(C.1)` and staying inside `V(C.1)`.
-/
theorem exists_ray_starting_at_of_infinite_component {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {F : Set (Sym2 ℕ)} {u : ℕ} (hu : u ∈ DelV G F)
    (hinf : E(((G.toGraph.deleteEdges F).connectedComponentOf u hu).1).Infinite) :
    ∃ ρ : (delSG G F).Ray, (ρ.1 0).1 = u ∧
      ∀ n : ℕ, (ρ.1 n).1 ∈ V(((G.toGraph.deleteEdges F).connectedComponentOf u hu).1) := by
  let H := G.toGraph.deleteEdges F
  let C := H.connectedComponentOf u hu
  have hlocC : ∀ x ∈ V(C.1), (C.1.incidenceSet x).Finite := fun x hx ↦
    (hloc x (G.vertexSet_toGraph ▸ Graph.deleteEdges_le.vertexSet_mono
      (C.2.le.vertexSet_mono hx))).subset
      fun _ he ↦ (G.toGraph.mem_incidenceSet x _).mpr
        (((C.1.mem_incidenceSet x _).mp he).mono (C.2.le.trans Graph.deleteEdges_le))
  have hVinf : V(C.1).Infinite :=
    Graph.infinite_vertexSet_of_infinite_edgeSet_of_locallyFinite hlocC hinf
  have _ : Infinite V(C.1) := hVinf.to_subtype
  have hCconn : C.1.toSimpleGraph.Connected :=
    Graph.connected_iff_toSimpleGraph_connected.mp C.2.connected
  have hnoInf : ¬ ∃ v : V(C.1), (C.1.toSimpleGraph.neighborSet v).Infinite := by
    rintro ⟨v, hvinf⟩
    have hvfin : (C.1.toSimpleGraph.neighborSet v).Finite := by
      refine Set.Finite.of_finite_image (f := fun w : V(C.1) ↦ s(v.1, w.1))
        ((hlocC v.1 v.2).subset ?_) ?_
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨e, he⟩ := hw.2
        have hlink : C.1.IsLink e v.1 w.1 := he
        have he_eq : e = s(v.1, w.1) :=
          (G.toGraph_isLink.mp (Graph.IsLink.mono (C.2.le.trans Graph.deleteEdges_le) hlink)).2.2.2
        rw [C.1.mem_incidenceSet]
        dsimp only
        rw [← he_eq]
        exact hlink.inc_left
      · intro a ha b _ hab
        rcases Sym2.eq_iff.mp hab with ⟨_, h⟩ | ⟨_, h⟩
        · exact Subtype.ext h
        · exact absurd (Subtype.ext h.symm) (C.1.toSimpleGraph.ne_of_adj ha)
    exact hvinf hvfin
  obtain ⟨r', hr'⟩ := hCconn.exists_infinite_neighborSet_or_exists_isRay.resolve_left hnoInf
  have huC : u ∈ V(C.1) := H.mem_vertexSet_connectedComponentOf_self hu
  obtain ⟨p, hp⟩ := (hCconn ⟨u, huC⟩ (r' 0)).exists_isPath
  obtain ⟨ρ, hρ_ray, hρ0, _⟩ := path_to_ray_start hr' p hp ⟨0, rfl⟩
  have hleSG : ∀ {x y : V(C.1)}, C.1.toSimpleGraph.Adj x y →
      (delSG G F).Adj ⟨x.1, C.2.le.vertexSet_mono x.2⟩ ⟨y.1, C.2.le.vertexSet_mono y.2⟩ := by
    intro x y hadj
    obtain ⟨e, he⟩ := hadj.2
    have hlH : H.IsLink e x.1 y.1 := Graph.IsLink.mono C.2.le he
    rw [Graph.deleteEdges_isLink] at hlH
    obtain ⟨_, _, hadjG, rfl⟩ := G.toGraph_isLink.mp hlH.1
    exact delSG_adj.mpr ⟨hadjG, hlH.2⟩
  refine ⟨⟨fun n ↦ ⟨(ρ n).1, C.2.le.vertexSet_mono (ρ n).2⟩,
    fun m n hmn ↦ hρ_ray.1 (Subtype.ext (congrArg (Subtype.val : DelV G F → ℕ) hmn)),
    fun n ↦ hleSG (hρ_ray.2 n)⟩, ?_, fun n ↦ (ρ n).2⟩
  dsimp only
  rw [hρ0]

/-- Combinatorial characterization of `l ∈ NatExtensiblePaths G` for a valid finite simple path `l`
via König's Infinity Lemma: `l` extends to a ray iff some neighbor `u` of `l.getLast` outside `l`
lies in an infinite component of `G \ E(l)`. -/
theorem mem_natExtensiblePaths_iff_exists_neighbor_infinite_comp {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {l : List ℕ} (hne : l ≠ []) (hnd : l.Nodup) (hV : ∀ v ∈ l, v ∈ G.verts)
    (hadj : ∀ i (hi : i + 1 < l.length), G.graph.Adj l[i] l[i + 1])
    {E : Set (Sym2 ℕ)} (hE : E = {e ∈ E(G.toGraph) | ∃ u ∈ l, G.toGraph.Inc e u}) :
    l ∈ NatExtensiblePaths G ↔
      ∃ u ∈ G.verts, u ∉ l ∧ G.graph.Adj (l.getLast hne) u ∧
        ∃ hu : u ∈ DelV G E,
          E(((G.toGraph.deleteEdges E).connectedComponentOf u hu).1).Infinite := by
  constructor
  · intro hl
    obtain ⟨r, _, hr⟩ := mem_natExtensiblePaths_iff.mp hl
    let k := l.length
    have hk_pos : 0 < k := List.length_pos_iff_ne_nil.mpr hne
    let u := (r.1 k).1
    have huG : u ∈ G.verts := (r.1 k).2
    have hu_not : u ∉ l := by
      intro hul
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hul
      have hri : r.1 i = r.1 k := Subtype.ext ((hr i hi).trans heq)
      have := r.injective hri
      omega
    have hadj_last : G.graph.Adj (l.getLast hne) u := by
      have hlast : l.getLast hne = (r.1 (k - 1)).1 := by
        rw [List.getLast_eq_getElem]
        exact (hr (k - 1) (Nat.sub_lt hk_pos zero_lt_one)).symm
      rw [hlast]
      have hstep := r.adj (k - 1)
      rw [Nat.sub_add_cancel hk_pos] at hstep
      exact (G.inducedSimpleGraph_adj _ _).mp hstep
    have hu_del : u ∈ DelV G E := mem_delVerts.mpr huG
    let C := (G.toGraph.deleteEdges E).connectedComponentOf u hu_del
    have hr_not_l : ∀ n, (r.1 (k + n)).1 ∉ l := fun n hmem ↦ by
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      have := r.injective (Subtype.ext ((hr i hi).trans heq))
      omega
    have hreach : ∀ n, (G.toGraph.deleteEdges E).Reachable u (r.1 (k + n)).1 := fun n ↦ by
      induction n with
      | zero => exact Graph.Reachable.refl hu_del
      | succ n ih =>
        have hadj_n : G.graph.Adj (r.1 (k + n)).1 (r.1 (k + n + 1)).1 :=
          (G.inducedSimpleGraph_adj _ _).mp (r.adj (k + n))
        have hnotE : s((r.1 (k + n)).1, (r.1 (k + n + 1)).1) ∉ E := by
          rw [hE]
          rintro ⟨_, x, hx, hinc⟩
          have hlink := G.toGraph_isLink.mpr ⟨(r.1 (k + n)).2, (r.1 (k + n + 1)).2, hadj_n, rfl⟩
          rcases hinc.eq_or_eq_of_isLink hlink with rfl | rfl
          · exact hr_not_l n hx
          · exact hr_not_l (n + 1) hx
        exact ih.trans (Graph.IsLink.reachable ((Graph.deleteEdges_isLink ..).mpr
          ⟨G.toGraph_isLink.mpr ⟨(r.1 (k + n)).2, (r.1 (k + n + 1)).2, hadj_n, rfl⟩, hnotE⟩))
    have hinj : Function.Injective (fun n : ℕ ↦ (r.1 (k + n)).1) := fun m n hmn ↦ by
      have := r.injective (Subtype.ext hmn); omega
    have hVinf : V(C.1).Infinite :=
      (Set.infinite_univ.image hinj.injOn).mono (by
        rintro _ ⟨n, _, rfl⟩
        exact (Graph.mem_vertexSet_connectedComponentOf_iff hu_del).mpr (hreach n))
    exact ⟨u, huG, hu_not, hadj_last, hu_del,
      C.2.connected.infinite_edgeSet_of_infinite_vertexSet hVinf⟩
  · rintro ⟨u, huG, hu_not, hadj_last, hu_del, hinf⟩
    obtain ⟨ρ, hρ0, hρC⟩ := exists_ray_starting_at_of_infinite_component hloc hu_del hinf
    let C := (G.toGraph.deleteEdges E).connectedComponentOf u hu_del
    have hC_disj : ∀ x ∈ V(C.1), x ∉ l := fun x hx hxl ↦ by
      have hrx : (G.toGraph.deleteEdges E).Reachable u x :=
        (Graph.mem_vertexSet_connectedComponentOf_iff hu_del).mp hx
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hrx
      have hwalk : ∀ a b, (G.toGraph.deleteEdges E).Walk a b → a ∉ l → b ∉ l := by
        intro a b q; induction q with
        | nil => exact id
        | @cons a' y b' e hl _ ih =>
          intro _ hbl
          apply ih _ hbl
          intro hy
          rw [Graph.deleteEdges_isLink] at hl
          apply hl.2
          rw [hE]
          exact ⟨hl.1.edge_mem, y, hy, hl.1.inc_right⟩
      exact hwalk u x p hu_not hxl
    let k := l.length
    have hk_pos : 0 < k := List.length_pos_iff_ne_nil.mpr hne
    let rf : ℕ → G.verts := fun n ↦
      if hn : n < k then ⟨l[n], hV _ (List.getElem_mem hn)⟩
      else ⟨(ρ.1 (n - k)).1, mem_delVerts.mp (ρ.1 (n - k)).2⟩
    have hinj : Function.Injective rf := fun m n hmn ↦ by
      dsimp only [rf] at hmn
      by_cases hm : m < k <;> by_cases hn : n < k
      · simp only [hm, hn, ↓reduceDIte, Subtype.mk.injEq] at hmn
        exact hnd.getElem_inj_iff.mp hmn
      · simp only [hm, hn, ↓reduceDIte, Subtype.mk.injEq] at hmn
        exact absurd (hmn ▸ List.getElem_mem hm) (hC_disj _ (hρC (n - k)))
      · simp only [hm, hn, ↓reduceDIte, Subtype.mk.injEq] at hmn
        exact absurd (hmn.symm ▸ List.getElem_mem hn) (hC_disj _ (hρC (m - k)))
      · simp only [hm, hn, ↓reduceDIte, Subtype.mk.injEq] at hmn
        have hsub := ρ.injective (Subtype.ext hmn)
        omega
    have hadj_rf : ∀ n : ℕ, G.inducedSimpleGraph.Adj (rf n) (rf (n + 1)) := fun n ↦ by
      rw [G.inducedSimpleGraph_adj]
      dsimp only [rf]
      by_cases hn1 : n + 1 < k
      · have hn : n < k := Nat.lt_of_succ_lt hn1
        simp only [hn, hn1, ↓reduceDIte]
        exact hadj n hn1
      · by_cases hn : n < k
        · have heq : n + 1 = k := by omega
          simp only [hn, ↓reduceDIte, heq]
          split_ifs with hklt
          · omega
          · simp only [Nat.sub_self, hρ0]
            have hlast : l[n] = l.getLast hne := by
              rw [List.getLast_eq_getElem]
              congr 1; omega
            rw [hlast]
            exact hadj_last
        · have hsub : n + 1 - k = (n - k) + 1 := by omega
          simp only [hn, hn1, ↓reduceDIte, hsub]
          exact (delSG_adj.mp (ρ.adj (n - k))).1
    refine mem_natExtensiblePaths_iff.mpr ⟨⟨rf, hinj, hadj_rf⟩, hne, fun i hi ↦ ?_⟩
    dsimp only [rf]
    split_ifs with hilt
    · rfl
    · exact absurd hi hilt

/-- Lemma 4.3 (`E ∉ G.sep` branch, `main.tex` L648): when `E ∉ G.sep`, `compApprox G n E = 1`
captures `G.comp E = 1` and decides `E(C_v).Infinite` without an oracle. -/
theorem infCompAtIncident_of_not_sep {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) (hinf : V(G.toGraph).Infinite)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {E : Sym2NatFinset} (hEsub : (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph))
    (hnotsep : (E : Set (Sym2 ℕ)) ∉ G.sep) {v : ℕ} (hv_inc : v ∈ incidentVerts G E)
    (hv : v ∈ DelV G E) :
    G.comp E = 1 ∧
    (∀ n : ℕ, compApprox G n E = 1 →
      (E(((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf v hv).1).Infinite ↔
        walkEdgeSet G E v n ≠ walkEdgeSet G E v (n + 1))) ∧
    (∀ c : NatGraphCode, RealizesCode c G →
      ∃ b : Bool, cutInfNotSepCode (c, E, v) = Part.some b ∧
        (b = true ↔
          E(((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf
            v hv).1).Infinite)) := by
  have hEinf : E(G.toGraph).Infinite := hconn.infinite_edgeSet_of_infinite_vertexSet hinf
  have h1le : 1 ≤ G.comp E := by
    rw [SubNatSimpleGraph.comp_def]
    exact hconn.one_le_compCountNat hEinf E.finite_toSet
  have hlt2 : G.comp E < 2 := by
    by_contra hge
    apply hnotsep
    rw [SubNatSimpleGraph.sep_def, Graph.mem_sepSet_iff,
      ← hconn.cast_compCountNat_eq E.finite_toSet, ← G.comp_def]
    exact ⟨hEsub, E.finite_toSet, by exact_mod_cast (not_lt.mp hge)⟩
  have hcomp1 : G.comp E = 1 := by omega
  have hcrit : ∀ n : ℕ, compApprox G n E = 1 →
      (E(((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf v hv).1).Infinite ↔
        walkEdgeSet G E v n ≠ walkEdgeSet G E v (n + 1)) := fun n hn ↦
    (walkEdgeSet_ne_iff_infinite_component_of_compApprox_eq hconn hloc (hn.trans hcomp1.symm)
      hv_inc hv).symm
  refine ⟨hcomp1, hcrit, fun c hc ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_compApprox_eq_comp hconn hloc E
  have hcaN : compApprox G N E = 1 := (hN N le_rfl).trans hcomp1
  let F := (E : Set (Sym2 ℕ)) ∩ E(G.toGraph)
  let _ : (delSG G ∅).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc ∅ u).fintype
  let _ : (delSG G F).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc F u).fintype
  have hVne : G.verts.Nonempty := G.vertexSet_toGraph ▸ hconn.nonempty
  let U : Set ℕ := (⋃ (hv0 : sInf G.verts ∈ DelV G ∅),
      Subtype.val '' (delSG G ∅).metricBall ⟨sInf G.verts, hv0⟩ (N + 1)) ∪
    ⋃ u ∈ incidentVerts G E, ⋃ (hu : u ∈ DelV G F),
      Subtype.val '' (delSG G F).metricBall ⟨u, hu⟩ (N + 1)
  have hU : U.Finite := (Set.finite_iUnion fun _ ↦
      ((delSG G ∅).finite_metricBall _ _).image _).union
    ((finite_incidentVerts E.finite_toSet).biUnion fun _ _ ↦ Set.finite_iUnion fun hu ↦
      ((delSG G F).finite_metricBall ⟨_, hu⟩ _).image _)
  obtain ⟨B, s, hcr, hcov, hEB⟩ := exists_codeReady_covering hc U hU E
  obtain ⟨eL, heL⟩ := tryFilterEdges_ready hcr hEB
  have heL_iff := tryFilterEdges_eq_some hc heL
  obtain ⟨k, hk⟩ := tryCompApproxList_ready hc hVne hcr heL_iff
    (hcov _ (.inl (mem_iUnion.mpr ⟨mem_delVerts.mpr (Nat.sInf_mem hVne),
      ⟨_, (delSG G ∅).self_mem_metricBall _ _, rfl⟩⟩))).1
    (fun u hu ↦ hcov u.1 (.inl (mem_iUnion.mpr ⟨_, ⟨u, hu, rfl⟩⟩)))
    (fun u hu w hw ↦ hcov w.1 (.inr (mem_biUnion hu (mem_iUnion.mpr ⟨_, ⟨w, hw, rfl⟩⟩))))
  have hk1 : k = 1 := (tryCompApproxList_eq_some hc heL_iff hk).trans hcaN
  obtain ⟨r, hr⟩ := tryBallStable_ready hc (incidentVerts_subset_verts hv_inc) heL_iff (n := N)
    fun w hw ↦
      have hwU := hcov w.1 (.inr (mem_biUnion hv_inc (mem_iUnion.mpr ⟨_, ⟨w, hw, rfl⟩⟩)))
      tryNeighbors_ready hc hcr hwU.1 hwU.2
  have hex : ∃ m b, tryCutInfNotSep (c, E, v) m = some b := by
    refine ⟨Nat.pair N s, !r.1, ?_⟩
    dsimp only [tryCutInfNotSep, cutInfFilterAux, cutInfCompAux, cutInfStableAux]
    simp only [Nat.unpair_pair, heL, Option.bind_some, hk, hk1, ne_eq, not_true_eq_false,
      ↓reduceIte, hr, Option.map_some]
  have hdom : (cutInfNotSepCode (c, E, v)).Dom :=
    let ⟨m, b, hb⟩ := hex; Nat.rfindOpt_dom.mpr ⟨m, b, hb⟩
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨m, hm⟩ := Nat.rfindOpt_spec hb
  dsimp only [tryCutInfNotSep, cutInfFilterAux, cutInfCompAux, cutInfStableAux] at hm
  obtain ⟨eL', heL', hm1⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨ca, hca, hm2⟩ := Option.bind_eq_some_iff.mp hm1
  split_ifs at hm2 with hca1
  obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hm2
  have hca_eq : ca = compApprox G m.unpair.1 E :=
    tryCompApproxList_eq_some hc (tryFilterEdges_eq_some hc heL') hca
  have hca_one : compApprox G m.unpair.1 E = 1 := hca_eq.symm.trans (not_ne_iff.mp hca1)
  have hst := (tryBallStable_eq_some hc (incidentVerts_subset_verts hv_inc)
    (tryFilterEdges_eq_some hc heL') hr').1
  simp only [walkEdgeSet_eq_inter_edgeSet] at hst
  refine ⟨!r'.1, Part.eq_some_iff.mpr hb, ?_⟩
  rw [Bool.not_eq_true', Bool.eq_false_iff, hcrit _ hca_one]
  exact not_iff_not.mpr hst

private lemma disjoint_component_of_notMem_cut {G : SubNatSimpleGraph} {S : Finset ℕ}
    {E : Set (Sym2 ℕ)} (hE : E = {e ∈ E(G.toGraph) | ∃ u ∈ S, G.toGraph.Inc e u})
    {v : ℕ} (hvS : v ∉ S) (hv : v ∈ DelV G E) :
    ∀ x ∈ V(((G.toGraph.deleteEdges E).connectedComponentOf v hv).1), x ∉ S := by
  intro x hx hxS
  have hreach := ((G.toGraph.deleteEdges E).mem_vertexSet_connectedComponentOf_iff hv).mp hx
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  have hwalk : ∀ a b, (G.toGraph.deleteEdges E).Walk a b → a ∉ S → b ∉ S := by
    intro a b q; induction q with
    | nil => exact id
    | @cons a' y b' e hl _ ih =>
      intro _ hbS
      apply ih _ hbS
      intro hy
      rw [Graph.deleteEdges_isLink] at hl
      apply hl.2
      rw [hE]
      exact ⟨hl.1.edge_mem, y, hy, hl.1.inc_right⟩
  exact hwalk v x p hvS hxS

private lemma walkEdgeSet_subset_edgeSet_comp {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)}
    {v : ℕ} (hv : v ∈ DelV G E) (m : ℕ) :
    walkEdgeSet G E v m ⊆ E(((G.toGraph.deleteEdges E).connectedComponentOf v hv).1) := by
  cases m with
  | zero => rw [walkEdgeSet_zero]; exact Set.empty_subset _
  | succ k =>
    intro e he
    rw [walkEdgeSet_succ] at he
    obtain ⟨_, u, hud, w, hl⟩ := he
    have huR : (G.toGraph.deleteEdges E).Reachable v u.1 :=
      delSG_reachable_iff.mp (SimpleGraph.edist_ne_top_iff_reachable.mp
        (lt_of_le_of_lt hud (ENat.natCast_lt_top k)).ne)
    have huC : u.1 ∈ V(((G.toGraph.deleteEdges E).connectedComponentOf v hv).1) :=
      ((G.toGraph.deleteEdges E).mem_vertexSet_connectedComponentOf_iff hv).mpr huR
    have hwC : w ∈ V(((G.toGraph.deleteEdges E).connectedComponentOf v hv).1) :=
      ((G.toGraph.deleteEdges E).mem_vertexSet_connectedComponentOf_iff hv).mpr
        (huR.trans hl.reachable)
    exact mem_edgeSet_connectedComponent_of_isLink hl huC hwC

private lemma finite_walkEdgeSet {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite) {E : Set (Sym2 ℕ)}
    {v : ℕ} (hv : v ∈ DelV G E) (m : ℕ) : (walkEdgeSet G E v m).Finite := by
  cases m with
  | zero => rw [walkEdgeSet_zero]; exact Set.finite_empty
  | succ k =>
    let _ : (delSG G E).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc E u).fintype
    refine (((delSG G E).finite_metricBall ⟨v, hv⟩ k).biUnion fun u _ ↦
      hloc u.1 (G.vertexSet_toGraph ▸ mem_delVerts.mp u.2)).subset ?_
    intro e he
    rw [walkEdgeSet_succ] at he
    obtain ⟨_, u, hu, w, hl⟩ := he
    rw [Graph.deleteEdges_isLink] at hl
    exact Set.mem_biUnion (SimpleGraph.mem_metricBall_iff.mpr hu)
      ((G.toGraph.mem_incidenceSet u.1 e).mpr hl.1.inc_left)

/-- Sharp connected-cut lemma (direction 1): if `S` is connected in `G.graph`, `E` consists of all
edges incident to `S`, `v ∉ S`, and `C_v` is finite, then `walkEdgeSet G E v (r + 1) ∉ G.sep` for
all `r`. -/
theorem not_walkEdgeSet_mem_sep_of_finite_comp_of_connected_cut {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) {S : Finset ℕ} (hSne : S.Nonempty) (hSV : (S : Set ℕ) ⊆ G.verts)
    (hSconn : (G.graph.induce (S : Set ℕ)).Connected) {E : Set (Sym2 ℕ)}
    (hE : E = {e ∈ E(G.toGraph) | ∃ u ∈ S, G.toGraph.Inc e u})
    {v : ℕ} (hvS : v ∉ S) (hv : v ∈ DelV G E)
    (hfin : ¬ E(((G.toGraph.deleteEdges E).connectedComponentOf v hv).1).Infinite) (r : ℕ) :
    walkEdgeSet G E v (r + 1) ∉ G.sep := by
  let Cv := (G.toGraph.deleteEdges E).connectedComponentOf v hv
  have hCv_disj : ∀ x ∈ V(Cv.1), x ∉ S := disjoint_component_of_notMem_cut hE hvS hv
  let F := walkEdgeSet G E v (r + 1)
  have hF_sub_Cv : F ⊆ E(Cv.1) := walkEdgeSet_subset_edgeSet_comp hv (r + 1)
  have hF_end_Cv : ∀ {e a b}, G.toGraph.IsLink e a b → e ∈ F → a ∈ V(Cv.1) ∧ b ∈ V(Cv.1) := by
    intro e a b hl heF
    obtain ⟨x, y, hlC⟩ := Cv.1.exists_isLink_of_mem_edgeSet (hF_sub_Cv heF)
    have hlG := Graph.IsLink.mono (Cv.2.le.trans Graph.deleteEdges_le) hlC
    have hs : s(a, b) = s(x, y) :=
      (G.toGraph_isLink.mp hl).2.2.2.symm.trans (G.toGraph_isLink.mp hlG).2.2.2
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hlC.left_mem, hlC.right_mem⟩
    · exact ⟨hlC.right_mem, hlC.left_mem⟩
  obtain ⟨s₀, hs₀⟩ := hSne
  have hs₀H : s₀ ∈ V(G.toGraph.deleteEdges F) := mem_delVerts.mpr (hSV hs₀)
  have hS_reach : ∀ s ∈ S, (G.toGraph.deleteEdges F).Reachable s₀ s := fun s hs ↦ by
    obtain ⟨p⟩ := hSconn ⟨s₀, hs₀⟩ ⟨s, hs⟩
    have hp : ∀ {a b : (S : Set ℕ)} (q : (G.graph.induce (S : Set ℕ)).Walk a b),
        (G.toGraph.deleteEdges F).Reachable a.1 b.1 := fun q ↦ by
      induction q with
      | @nil a => exact Graph.Reachable.refl (mem_delVerts.mpr (hSV a.2))
      | @cons a x b hadj _ ih =>
        have hnotF : s(a.1, x.1) ∉ F := fun heF ↦ by
          have hl : G.toGraph.IsLink s(a.1, x.1) a.1 x.1 :=
            G.toGraph_isLink.mpr ⟨hSV a.2, hSV x.2, hadj, rfl⟩
          exact hCv_disj a.1 (hF_end_Cv hl heF).1 a.2
        exact (Graph.IsLink.reachable ((Graph.deleteEdges_isLink ..).mpr
          ⟨G.toGraph_isLink.mpr ⟨hSV a.2, hSV x.2, hadj, rfl⟩, hnotF⟩)).trans ih
    exact hp p
  have houtside_reach : ∀ x ∈ V(G.toGraph), x ∉ V(Cv.1) →
      (G.toGraph.deleteEdges F).Reachable s₀ x := fun x hxG hxCv ↦ by
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (hconn.reachable hxG (G.vertexSet_toGraph ▸ hSV hs₀))
    have haux : ∀ a b, G.toGraph.Walk a b → a ∉ V(Cv.1) → b = s₀ →
        (G.toGraph.deleteEdges F).Reachable s₀ a := fun a b q ↦ by
      induction q with
      | nil => rintro _ rfl; exact Graph.Reachable.refl hs₀H
      | @cons a' y b' e hl q' ih =>
        intro ha hb
        by_cases hyCv : y ∈ V(Cv.1)
        · have heE : e ∈ E := by
            by_contra he_notE
            have ha_reach : (G.toGraph.deleteEdges E).Reachable y a' :=
              ((Graph.deleteEdges_isLink ..).mpr ⟨hl.symm, he_notE⟩).reachable
            have hy_reach : (G.toGraph.deleteEdges E).Reachable v y :=
              ((G.toGraph.deleteEdges E).mem_vertexSet_connectedComponentOf_iff hv).mp hyCv
            exact ha (((G.toGraph.deleteEdges E).mem_vertexSet_connectedComponentOf_iff hv).mpr
              (hy_reach.trans ha_reach))
          rw [hE] at heE
          obtain ⟨_, s, hsS, hinc⟩ := heE
          rcases hinc.eq_or_eq_of_isLink hl with heq | heq
          · exact hS_reach a' (heq ▸ hsS)
          · exact absurd hyCv (fun h ↦ hCv_disj y h (heq ▸ hsS))
        · have hnotF : e ∉ F := fun heF ↦ ha (hF_end_Cv hl heF).1
          exact (ih hyCv hb).trans
            (Graph.IsLink.reachable ((Graph.deleteEdges_isLink ..).mpr ⟨hl.symm, hnotF⟩))
    exact haux x s₀ p hxCv rfl
  let C₀ := (G.toGraph.deleteEdges F).connectedComponentOf s₀ hs₀H
  have h_only : ∀ D : (G.toGraph.deleteEdges F).ConnectedComponent,
      E(D.1).Infinite → D = C₀ := fun D hDinf ↦ by
    by_contra hneD
    have hD_sub : V(D.1) ⊆ V(Cv.1) := fun x hxD ↦ by
      by_contra hxCv
      have hr := houtside_reach x (Graph.deleteEdges_le.vertexSet_mono
        (D.2.le.vertexSet_mono hxD)) hxCv
      have hxC₀ : x ∈ V(C₀.1) :=
        ((G.toGraph.deleteEdges F).mem_vertexSet_connectedComponentOf_iff hs₀H).mpr hr
      exact hneD (Graph.ConnectedComponent.eq_of_mem_of_mem hxD hxC₀)
    have hED_sub : E(D.1) ⊆ E(Cv.1) := fun e heD ↦ by
      obtain ⟨x, y, hlD⟩ := D.1.exists_isLink_of_mem_edgeSet heD
      have hlG : G.toGraph.IsLink e x y := Graph.IsLink.mono (D.2.le.trans Graph.deleteEdges_le) hlD
      have hnotE : e ∉ E := by
        rw [hE]
        rintro ⟨_, s, hsS, hinc⟩
        rcases hinc.eq_or_eq_of_isLink hlG with heq | heq
        · exact hCv_disj x (hD_sub hlD.left_mem) (heq ▸ hsS)
        · exact hCv_disj y (hD_sub hlD.right_mem) (heq ▸ hsS)
      exact mem_edgeSet_connectedComponent_of_isLink ((Graph.deleteEdges_isLink ..).mpr ⟨hlG,
        hnotE⟩) (hD_sub hlD.left_mem) (hD_sub hlD.right_mem)
    exact hfin (hDinf.mono hED_sub)
  intro hsep
  rw [G.sep_def, Graph.mem_sepSet_iff, Graph.infCompCount_def] at hsep
  have _ : Subsingleton {D : (G.toGraph.deleteEdges F).ConnectedComponent // E(D.1).Infinite} :=
    ⟨fun ⟨D₁, h₁⟩ ⟨D₂, h₂⟩ ↦ Subtype.ext ((h_only D₁ h₁).trans (h_only D₂ h₂).symm)⟩
  exact absurd (hsep.2.2.trans ENat.card_le_one) (by decide)

/-- Sharp connected-cut lemma (direction 2): if `S` is connected in `G.graph`, `E` consists of all
edges incident to `S`, `E ∈ G.sep`, `v ∉ S`, and `C_v` is infinite, then
`∃ r, walkEdgeSet G E v (r + 1) ∈ G.sep`. -/
theorem exists_walkEdgeSet_mem_sep_of_infinite_comp_of_connected_cut {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {S : Finset ℕ} {E : Sym2NatFinset}
    (hE : (E : Set (Sym2 ℕ)) = {e ∈ E(G.toGraph) | ∃ u ∈ S, G.toGraph.Inc e u})
    (hsep : (E : Set (Sym2 ℕ)) ∈ G.sep) {v : ℕ} (hvS : v ∉ S) (hv : v ∈ DelV G E)
    (hinf : E(((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf v hv).1).Infinite) :
    ∃ r : ℕ, walkEdgeSet G E v (r + 1) ∈ G.sep := by
  classical
  let H := G.toGraph.deleteEdges (E : Set (Sym2 ℕ))
  let Cv := H.connectedComponentOf v hv
  have hCv_disj : ∀ x ∈ V(Cv.1), x ∉ S := disjoint_component_of_notMem_cut hE hvS hv
  let W : Set ℕ := V(Cv.1) ∩ incidentVerts G E
  have hW_fin : W.Finite := (finite_incidentVerts E.finite_toSet).subset Set.inter_subset_right
  let distW : ℕ → ℕ := fun w ↦
    if hw : w ∈ DelV G E then ((delSG G E).edist ⟨v, hv⟩ ⟨w, hw⟩).toNat else 0
  let r₀ : ℕ := hW_fin.toFinset.sup distW
  let F : Set (Sym2 ℕ) := walkEdgeSet G E v (r₀ + 1)
  have hF_fin : F.Finite := finite_walkEdgeSet hloc hv (r₀ + 1)
  have hF_sub_Cv : F ⊆ E(Cv.1) := walkEdgeSet_subset_edgeSet_comp hv (r₀ + 1)
  have hF_sub_G : F ⊆ E(G.toGraph) :=
    hF_sub_Cv.trans (Cv.2.le.edgeSet_mono.trans Graph.deleteEdges_le.edgeSet_mono)
  let B : Set ℕ :=
    {u ∈ V(Cv.1) | ∃ hu : u ∈ DelV G E, (delSG G E).edist ⟨v, hv⟩ ⟨u, hu⟩ ≤ r₀}
  have hW_sub_B : W ⊆ B := by
    rintro w ⟨hwCv, hwInc⟩
    have hw_del : w ∈ DelV G E := Cv.2.le.vertexSet_mono hwCv
    have hreach : (delSG G E).Reachable ⟨v, hv⟩ ⟨w, hw_del⟩ :=
      delSG_reachable_iff.mpr ((H.mem_vertexSet_connectedComponentOf_iff hv).mp hwCv)
    have hne_top : (delSG G E).edist ⟨v, hv⟩ ⟨w, hw_del⟩ ≠ ⊤ :=
      SimpleGraph.edist_ne_top_iff_reachable.mpr hreach
    refine ⟨hwCv, hw_del, ?_⟩
    rw [← ENat.natCast_toNat hne_top]
    have hle : distW w ≤ r₀ := Finset.le_sup (f := distW) (hW_fin.mem_toFinset.mpr ⟨hwCv, hwInc⟩)
    dsimp only [distW] at hle
    split_ifs at hle
    exact_mod_cast hle
  have hB_inc_F : ∀ {u e}, u ∈ B → H.Inc e u → e ∈ F := by
    intro u e ⟨_, hu_del, hed⟩ hinc
    dsimp only [F]
    rw [walkEdgeSet_succ]
    exact ⟨hv, ⟨u, hu_del⟩, hed, hinc⟩
  have h1_inf : 1 ≤ Cv.1.infCompCount F := Cv.2.connected.one_le_infCompCount hinf hF_fin
  rw [Graph.infCompCount_def] at h1_inf
  obtain ⟨Dv⟩ := (ENat.one_le_card_iff_nonempty _).mp h1_inf
  obtain ⟨e_v, he_v⟩ := Dv.2.nonempty
  obtain ⟨z₀, z₁, hl_v⟩ := Dv.1.1.exists_isLink_of_mem_edgeSet he_v
  have hl_v_Cv : (Cv.1.deleteEdges F).IsLink e_v z₀ z₁ := Graph.IsLink.mono Dv.1.2.le hl_v
  rw [Graph.deleteEdges_isLink] at hl_v_Cv
  have hz₀_Cv : z₀ ∈ V(Cv.1) := hl_v_Cv.1.left_mem
  have hz₀_notB : z₀ ∉ B := fun hz₀B ↦
    hl_v_Cv.2 (hB_inc_F hz₀B (hl_v_Cv.1.inc_left.mono Cv.2.le))
  have hsep_inf := hsep
  rw [G.sep_def, Graph.mem_sepSet_iff, Graph.infCompCount_def] at hsep_inf
  have hnot_sub : ¬ Subsingleton {C : H.ConnectedComponent // E(C.1).Infinite} := fun _ ↦
    absurd (hsep_inf.2.2.trans ENat.card_le_one) (by decide)
  rw [not_subsingleton_iff_nontrivial] at hnot_sub
  obtain ⟨C₁, C₂, hC12⟩ := exists_pair_ne {C : H.ConnectedComponent // E(C.1).Infinite}
  let C' : {C : H.ConnectedComponent // E(C.1).Infinite} :=
    if C₁.1 = Cv then C₂ else C₁
  have hC'_ne : C'.1 ≠ Cv := by
    dsimp only [C']
    split_ifs with h
    · exact fun heq ↦ hC12 (Subtype.ext (h.trans heq.symm))
    · exact h
  obtain ⟨x₀, hx₀C'⟩ := C'.1.2.nonempty
  have hx₀_notCv : x₀ ∉ V(Cv.1) := fun hx₀Cv ↦
    hC'_ne (Graph.ConnectedComponent.eq_of_mem_of_mem hx₀C' hx₀Cv)
  have hnot_reach : ¬ (G.toGraph.deleteEdges F).Reachable z₀ x₀ := by
    intro hr
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    have hwalk : ∀ a b, (G.toGraph.deleteEdges F).Walk a b →
        a ∈ V(Cv.1) ∧ a ∉ B → b ∈ V(Cv.1) ∧ b ∉ B := fun a b q ↦ by
      induction q with
      | nil => exact id
      | @cons a' y b' e hl q' ih =>
        rintro ⟨haCv, haB⟩
        rw [Graph.deleteEdges_isLink] at hl
        have hyCv : y ∈ V(Cv.1) := by
          by_contra hy_not
          have heE : e ∈ (E : Set (Sym2 ℕ)) := by
            by_contra he_notE
            have ha_mem := (H.mem_vertexSet_connectedComponentOf_iff hv).mp haCv
            have hy_reach := ha_mem.trans ((Graph.deleteEdges_isLink ..).mpr
              ⟨hl.1, he_notE⟩).reachable
            exact hy_not ((H.mem_vertexSet_connectedComponentOf_iff hv).mpr hy_reach)
          exact haB (hW_sub_B ⟨haCv, mem_incidentVerts_iff.mpr ⟨e, ⟨heE, hl.1.edge_mem⟩,
            hl.1.inc_left⟩⟩)
        have he_notE : e ∉ (E : Set (Sym2 ℕ)) := by
          rw [hE]
          rintro ⟨_, s, hsS, hinc⟩
          rcases hinc.eq_or_eq_of_isLink hl.1 with heq | heq
          · exact hCv_disj a' haCv (heq ▸ hsS)
          · exact hCv_disj y hyCv (heq ▸ hsS)
        have hy_notB : y ∉ B := fun hyB ↦
          hl.2 (hB_inc_F hyB ((Graph.deleteEdges_isLink ..).mpr ⟨hl.1, he_notE⟩).inc_right)
        exact ih ⟨hyCv, hy_notB⟩
    exact hx₀_notCv (hwalk z₀ x₀ p ⟨hz₀_Cv, hz₀_notB⟩).1
  have hz₀_del : z₀ ∈ DelV G F := mem_delVerts.mpr (mem_delVerts.mp (Cv.2.le.vertexSet_mono hz₀_Cv))
  have hx₀_del : x₀ ∈ DelV G F :=
    mem_delVerts.mpr (mem_delVerts.mp (C'.1.2.le.vertexSet_mono hx₀C'))
  let Dz := (G.toGraph.deleteEdges F).connectedComponentOf z₀ hz₀_del
  let Dx := (G.toGraph.deleteEdges F).connectedComponentOf x₀ hx₀_del
  have hDz_le : Dv.1 ≤ G.toGraph.deleteEdges F := by
    refine ⟨fun x hx ↦ mem_delVerts.mpr (mem_delVerts.mp (Cv.2.le.vertexSet_mono
      ((Dv.1.2.le.trans Graph.deleteEdges_le).vertexSet_mono hx))), fun e x y hl ↦ ?_⟩
    have hl' := Graph.IsLink.mono Dv.1.2.le hl
    rw [Graph.deleteEdges_isLink] at hl' ⊢
    exact ⟨Graph.IsLink.mono (Cv.2.le.trans Graph.deleteEdges_le) hl'.1, hl'.2⟩
  have hDz_inf : E(Dz.1).Infinite := Dv.2.mono fun e he ↦ by
    obtain ⟨x, y, hl⟩ := Dv.1.1.exists_isLink_of_mem_edgeSet he
    have hlF : (G.toGraph.deleteEdges F).IsLink e x y := Graph.IsLink.mono hDz_le hl
    have hxDz : x ∈ V(Dz.1) := ((G.toGraph.deleteEdges F).mem_vertexSet_connectedComponentOf_iff
      hz₀_del).mpr (Graph.Reachable.mono hDz_le
        (Dv.1.2.connected.reachable hl_v.left_mem hl.left_mem))
    have hyDz : y ∈ V(Dz.1) := ((G.toGraph.deleteEdges F).mem_vertexSet_connectedComponentOf_iff
      hz₀_del).mpr (Graph.Reachable.mono hDz_le
        (Dv.1.2.connected.reachable hl_v.left_mem hl.right_mem))
    exact mem_edgeSet_connectedComponent_of_isLink hlF hxDz hyDz
  have hDx_le : C'.1.1 ≤ G.toGraph.deleteEdges F := by
    refine ⟨fun x hx ↦ mem_delVerts.mpr (mem_delVerts.mp (C'.1.2.le.vertexSet_mono hx)),
      fun e x y hl ↦ ?_⟩
    have hlG : G.toGraph.IsLink e x y := Graph.IsLink.mono (C'.1.2.le.trans Graph.deleteEdges_le) hl
    refine (Graph.deleteEdges_isLink ..).mpr ⟨hlG, fun heF ↦ ?_⟩
    have heCv : e ∈ E(Cv.1) := hF_sub_Cv heF
    obtain ⟨a, b, hlCv⟩ := Cv.1.exists_isLink_of_mem_edgeSet heCv
    have hlCvG : G.toGraph.IsLink e a b :=
      Graph.IsLink.mono (Cv.2.le.trans Graph.deleteEdges_le) hlCv
    rcases hlG.left_eq_or_eq hlCvG with rfl | rfl
    · exact hC'_ne (Graph.ConnectedComponent.eq_of_mem_of_mem hl.left_mem hlCv.left_mem)
    · exact hC'_ne (Graph.ConnectedComponent.eq_of_mem_of_mem hl.left_mem hlCv.right_mem)
  have hDx_inf : E(Dx.1).Infinite := C'.2.mono fun e he ↦ by
    obtain ⟨x, y, hl⟩ := C'.1.1.exists_isLink_of_mem_edgeSet he
    have hlF : (G.toGraph.deleteEdges F).IsLink e x y := Graph.IsLink.mono hDx_le hl
    have hxDx : x ∈ V(Dx.1) := ((G.toGraph.deleteEdges F).mem_vertexSet_connectedComponentOf_iff
      hx₀_del).mpr (Graph.Reachable.mono hDx_le (C'.1.2.connected.reachable hx₀C' hl.left_mem))
    have hyDx : y ∈ V(Dx.1) := ((G.toGraph.deleteEdges F).mem_vertexSet_connectedComponentOf_iff
      hx₀_del).mpr (Graph.Reachable.mono hDx_le (C'.1.2.connected.reachable hx₀C' hl.right_mem))
    exact mem_edgeSet_connectedComponent_of_isLink hlF hxDx hyDx
  have hDzx_ne : Dz ≠ Dx := fun heq ↦
    hnot_reach (((G.toGraph.deleteEdges F).connectedComponentOf_eq_connectedComponentOf_iff
      hz₀_del hx₀_del).mp heq)
  refine ⟨r₀, ?_⟩
  rw [G.sep_def, Graph.mem_sepSet_iff, Graph.infCompCount_def]
  refine ⟨hF_sub_G, hF_fin, ?_⟩
  let f : Bool → {C : (G.toGraph.deleteEdges F).ConnectedComponent // E(C.1).Infinite} :=
    fun b ↦ if b then ⟨Dz, hDz_inf⟩ else ⟨Dx, hDx_inf⟩
  have hinj : Function.Injective f := fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd (Subtype.mk.inj h).symm hDzx_ne
    · exact absurd (Subtype.mk.inj h) hDzx_ne
    · rfl
  calc (2 : ℕ∞) = ENat.card Bool := by simp
    _ ≤ _ := ENat.card_le_card_of_injective hinj

/-- **Lemma 4.3 (`\label{sep-y-vecinos}`, sharp connected-cut repair)**: if `S` is a nonempty
finite connected vertex set in `G.graph`, `E` consists of all edges of `G` incident to `S`, and
`v ∈ G.verts \ S` is adjacent to `S`, then `(E, v) ∈ incidentPairSet G` if and only if either
`(E ∉ G.sep ∧ v` has infinite component in `G \ E)` or `(E ∈ G.sep ∧ ∃ r, E_{v, r+1} ∈ G.sep)`. -/
theorem infCompAtIncident_of_connected_cut {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {S : Finset ℕ} (hSne : S.Nonempty) (hSV : (S : Set ℕ) ⊆ G.verts)
    (hSconn : (G.graph.induce (S : Set ℕ)).Connected) {E : Sym2NatFinset}
    (hE : (E : Set (Sym2 ℕ)) = {e ∈ E(G.toGraph) | ∃ u ∈ S, G.toGraph.Inc e u})
    {v : ℕ} (hvG : v ∈ G.verts) (hvS : v ∉ S) (hs_adj : ∃ s ∈ S, G.graph.Adj s v) :
    (E, v) ∈ incidentPairSet G ↔
      ((E : Set (Sym2 ℕ)) ∉ G.sep ∧ ∃ hv : v ∈ DelV G E,
        E(((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf v hv).1).Infinite) ∨
      ((E : Set (Sym2 ℕ)) ∈ G.sep ∧ ∃ r : ℕ, walkEdgeSet G E v (r + 1) ∈ G.sep) := by
  have hEsub : (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph) := fun e he ↦ by
    rw [hE] at he; exact he.1
  obtain ⟨s, hsS, hadj⟩ := hs_adj
  have hlink : G.toGraph.IsLink s(s, v) s v := G.toGraph_isLink.mpr ⟨hSV hsS, hvG, hadj, rfl⟩
  have heE : s(s, v) ∈ (E : Set (Sym2 ℕ)) := by
    rw [hE]; exact ⟨hlink.edge_mem, s, hsS, hlink.inc_left⟩
  have hv_inc : v ∈ incidentVerts G E :=
    mem_incidentVerts_iff.mpr ⟨s(s, v), ⟨heE, hlink.edge_mem⟩, hlink.inc_right⟩
  have hv_del : v ∈ DelV G E := mem_delVerts.mpr hvG
  rw [mem_incidentPairSet_iff]
  constructor
  · rintro ⟨_, _, hv', hinf⟩
    by_cases hsep : (E : Set (Sym2 ℕ)) ∈ G.sep
    · exact .inr ⟨hsep, exists_walkEdgeSet_mem_sep_of_infinite_comp_of_connected_cut hloc
        hE hsep hvS hv' hinf⟩
    · exact .inl ⟨hsep, hv', hinf⟩
  · rintro (⟨_, hv', hinf⟩ | ⟨hsep, r, hr_sep⟩)
    · exact ⟨hEsub, hv_inc, hv', hinf⟩
    · refine ⟨hEsub, hv_inc, hv_del, ?_⟩
      by_contra hfin
      exact not_walkEdgeSet_mem_sep_of_finite_comp_of_connected_cut hconn hSne hSV hSconn hE hvS
        hv_del hfin r hr_sep

end KonigAndCutAnalysis

end Papers.arxiv_2409_03113
