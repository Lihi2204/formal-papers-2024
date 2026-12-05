module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.InclusionExclusionTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import Mathlib.Computability.Primrec.List
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.Primrec.Bitwise

/-!
# Parameterized Hardness: Theorem 3.6 (`thm:hardness-w`) and Section 7 Conjecture

This module completes the parameterized counting hardness pipeline under standard Lean axioms:

* `parColSub_to_parIndSub_rat`, `parColSub_to_parIndSub_zmod`: inclusion-exclusion FPT Turing
  reductions from `#ParColSub(ℋ)` to `#ParIndSub(Φ)` over `ℚ` and `ZMod p`.
* `hardness_w_rat`, `hardness_w_mod`: **Theorem 3.6 (`thm:hardness-w`)** parts (a) and (b).
* `curticapeanDN25_conjecture`: Section 7 open conjecture (`[CurticapeanDN25, Conjecture 4.2]`).
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

section InclusionExclusionReduction

private theorem primrec_pow_const (c : ℕ) : Primrec (fun n : ℕ => n ^ c) :=
  Primrec.nat_pow.comp Primrec.id (Primrec.const c)

private theorem primrec_getD {α β : Type} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fi : α → ℕ} (hl : Primrec fl) (hi : Primrec fi) (d : β) :
    Primrec fun a => (fl a).getD (fi a) d :=
  (Primrec.option_casesOn (Primrec.list_getElem?.comp hl hi) (Primrec.const d)
    (show Primrec₂ (fun (_ : α) (x : β) => x) from Primrec.snd)).of_eq
    fun a => by rw [List.getD_eq_getElem?_getD]; cases (fl a)[fi a]? <;> rfl

/-- Precomputed `(i, 2^i)` for `i < max k (pairList k).length`, allowing polynomial-time `testBit`
via `(mask / 2^i) % 2 = 1` without unary bit-shift exponentiation. -/
private abbrev IEPre2 : Type :=
  (List (ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)) × (List (ℕ × ℕ) × List (ℕ × ℕ))

private abbrev encIEPre2 : IEPre2 ↪ List Bool :=
  encPair (encPair (encList (encPair encNat encNat))
    (encList (encPair (encPair encNat encNat) encNat)))
    (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat)))

private def mkIEPre2 (k : ℕ) : IEPre2 :=
  let ps := pairList k
  (((List.range k).map fun i => (i, 2 ^ i),
    (ps.zipIdx).map fun p => (p.1, 2 ^ p.2)),
   ((List.range (2 ^ k)).map fun m => (m, popCount k m),
    (List.range (2 ^ ps.length)).map fun m => (m, popCount ps.length m)))

private theorem isComputable_mkIEPre2 : IsComputable mkIEPre2 encNat encIEPre2 := by
  have hmLen : Primrec fun k : ℕ => (pairList k).length :=
    Primrec.list_length.comp primrec_pairList
  have h1 : Primrec fun k : ℕ => (List.range k).map fun i => (i, 2 ^ i) :=
    Primrec.list_map Primrec.list_range
      (Primrec.pair Primrec.snd (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd))
  have h2 : Primrec fun k : ℕ =>
      (List.range (pairList k).length).map fun idx =>
        ((pairList k).getD idx (0, 0), 2 ^ idx) :=
    Primrec.list_map (Primrec.list_range.comp hmLen)
      (Primrec.pair (primrec_getD (primrec_pairList.comp Primrec.fst) Primrec.snd (0, 0))
        (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd))
  have h2_eq (k : ℕ) :
      (List.range (pairList k).length).map (fun idx => ((pairList k).getD idx (0, 0), 2 ^ idx)) =
        ((pairList k).zipIdx).map fun p => (p.1, 2 ^ p.2) := by
    apply List.ext_getElem
    · simp
    · intro i h1' h2'
      simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, zero_add]
      have hilt : i < (pairList k).length := by simpa using h1'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
  have h3 : Primrec fun k : ℕ => (List.range (2 ^ k)).map fun m => (m, popCount k m) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2) Primrec.id))
      (Primrec.pair Primrec.snd (primrec_popCount.comp Primrec.fst Primrec.snd))
  have h4 : Primrec fun k : ℕ =>
      (List.range (2 ^ (pairList k).length)).map fun m => (m, popCount (pairList k).length m) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2) hmLen))
      (Primrec.pair Primrec.snd (primrec_popCount.comp (hmLen.comp Primrec.fst) Primrec.snd))
  have hpre : Primrec mkIEPre2 :=
    (Primrec.pair (Primrec.pair h1 h2) (Primrec.pair h3 h4)).of_eq fun k => by
      dsimp only [mkIEPre2]; rw [h2_eq]
  have henc : Primrec encIEPre2 :=
    primrec_encPair
      (primrec_encPair (primrec_encList (primrec_encPair primrec_encNat primrec_encNat))
        (primrec_encList (primrec_encPair (primrec_encPair primrec_encNat primrec_encNat)
          primrec_encNat)))
      (primrec_encPair (primrec_encList (primrec_encPair primrec_encNat primrec_encNat))
        (primrec_encList (primrec_encPair primrec_encNat primrec_encNat)))
  exact isComputable_of_computable_enc (henc.comp hpre).to_comp

private theorem computableInPolyTime_colSubInst_val {ℋ : Set EncSimpleGraph} :
    ComputableInPolyTime (fun p : ColSubInst ℋ => p.1)
      (encColSubInst ℋ) (encPair encSimpleGraph encColoredGraph) :=
  (ComputableInPolyTime.id' (encIn := encColSubInst ℋ)).of_enc_eq fun p =>
    (encColSubInst_apply ℋ p).symm

private theorem computableInPolyTime_colSubInst_H {ℋ : Set EncSimpleGraph} :
    ComputableInPolyTime (fun p : ColSubInst ℋ => p.1.1)
      (encColSubInst ℋ) encSimpleGraph :=
  (ComputableInPolyTime.fst encSimpleGraph encColoredGraph).comp computableInPolyTime_colSubInst_val

private theorem computableInPolyTime_colSubParam {ℋ : Set EncSimpleGraph} :
    ComputableInPolyTime (colSubParam (ℋ := ℋ)) (encColSubInst ℋ) encNat :=
  (ComputableInPolyTime.fst encNat (encList (encPair encNat encNat))).comp
    computableInPolyTime_colSubInst_H

private theorem isCountingFPT_queriesIE {ℋ : Set EncSimpleGraph} :
    IsCountingFPT (fun p : ColSubInst ℋ => queriesIE p.1.1 p.1.2)
      (encColSubInst ℋ) (encList (encPair encNat encGraph)) colSubParam := by
  -- Precompute `mkIEPre2 (colSubParam p)` together with `pow2s := (List.range m).map (2 ^ ·)`.
  have hraw := computableInPolyTime_colSubInst_val (ℋ := ℋ)
  have hparam_pt := computableInPolyTime_colSubParam (ℋ := ℋ)
  let preFn : ℕ → IEPre2 × List ℕ := fun k =>
    (mkIEPre2 k, (List.range ((pairList k).length + 1)).map fun i => 2 ^ i)
  have hpreFn_c : IsComputable preFn encNat (encPair encIEPre2 (encList encNat)) := by
    have hpow : Primrec fun k : ℕ =>
        (List.range ((pairList k).length + 1)).map fun i => 2 ^ i :=
      Primrec.list_map
        (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp primrec_pairList)))
        (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd)
    have h1 : IsComputable (fun k => (List.range ((pairList k).length + 1)).map fun i => 2 ^ i)
        encNat (encList encNat) :=
      isComputable_of_computable_enc ((primrec_encList primrec_encNat).comp hpow).to_comp
    exact isComputable_mkIEPre2.prod h1
  have hpre_fpt := IsCountingFPT.of_computable_on_param hparam_pt hpreFn_c
  -- Compute `queriesIE` in polynomial time from `((H, G), (pre2, pow2s))`.
  let QIn := (EncSimpleGraph × EncColoredGraph) × (IEPre2 × List ℕ)
  let eQIn := encPair (encPair encSimpleGraph encColoredGraph) (encPair encIEPre2 (encList encNat))
  have hH : ComputableInPolyTime (fun q : QIn => q.1.1) eQIn encSimpleGraph :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hG : ComputableInPolyTime (fun q : QIn => q.1.2) eQIn encColoredGraph :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hpre : ComputableInPolyTime (fun q : QIn => q.2.1) eQIn encIEPre2 :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hpow2s : ComputableInPolyTime (fun q : QIn => q.2.2) eQIn (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hps : ComputableInPolyTime (fun q : QIn => (q.2.1.1.2).map Prod.fst)
      eQIn (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) .id'
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hpre)))
  -- `eH := ps.filter (fun e => memEdgeList H.2 e.1 e.2)`
  have heH : ComputableInPolyTime
      (fun q : QIn => ((q.2.1.1.2).map Prod.fst).filter fun e =>
        EncColoredGraph.memEdgeList q.1.1.2 e.1 e.2)
      eQIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hps ?_
    exact EncColoredGraph.computableInPolyTime_memEdgeList_comp
      ((ComputableInPolyTime.snd _ _).comp (hH.comp (ComputableInPolyTime.fst _ _)))
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  -- `G' := G.restrictToH H.1 eH`
  have hG' : ComputableInPolyTime
      (fun q : QIn => q.1.2.restrictToH q.1.1.1
        (((q.2.1.1.2).map Prod.fst).filter fun e => EncColoredGraph.memEdgeList q.1.1.2 e.1 e.2))
      eQIn encColoredGraph :=
    EncColoredGraph.computableInPolyTime_restrictToH.comp
      ((((ComputableInPolyTime.fst _ _).comp hH).prod heH).prod hG)
  -- `eHPow := eH.zip pow2s` (pairs `(e, 2^idx)` for `idx < eH.length`)
  have heHPow : ComputableInPolyTime
      (fun q : QIn => (((q.2.1.1.2).map Prod.fst).filter fun e =>
        EncColoredGraph.memEdgeList q.1.1.2 e.1 e.2).zip q.2.2)
      eQIn (encList (encPair (encPair encNat encNat) encNat)) :=
    (ComputableInPolyTime.zip (encPair encNat encNat) encNat).comp (heH.prod hpow2s)
  -- `twoPowEH := pow2s.getD eH.length 0`
  have htwoPowEH : ComputableInPolyTime
      (fun q : QIn => q.2.2.getD
        ((((q.2.1.1.2).map Prod.fst).filter fun e =>
          EncColoredGraph.memEdgeList q.1.1.2 e.1 e.2).length) 0)
      eQIn encNat :=
    ComputableInPolyTime.listGetD_binary 0 hpow2s
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp heH))
  -- `rangeY := (q.2.1.2.2.map Prod.fst).filter (fun m => decide (m < twoPowEH))`
  have hrangeY : ComputableInPolyTime
      (fun q : QIn => (q.2.1.2.2.map Prod.fst).filter fun m =>
        decide (m < q.2.2.getD
          ((((q.2.1.1.2).map Prod.fst).filter fun e =>
            EncColoredGraph.memEdgeList q.1.1.2 e.1 e.2).length) 0))
      eQIn (encList encNat) := by
    have hms : ComputableInPolyTime (fun q : QIn => q.2.1.2.2.map Prod.fst) eQIn (encList encNat) :=
      ComputableInPolyTime.mapWith
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) .id'
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hpre))
    refine ComputableInPolyTime.filterWithInput hms ?_
    exact ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd _ _)
      (htwoPowEH.comp (ComputableInPolyTime.fst _ _))
  -- `rangeX := q.2.1.2.1.map Prod.fst`
  have hrangeX : ComputableInPolyTime (fun q : QIn => q.2.1.2.1.map Prod.fst)
      eQIn (encList encNat) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) .id'
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hpre))
  have hnatEq {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ}
      (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
      ComputableInPolyTime (fun x => decide (a x = b x)) enc encBool :=
    (show ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encPair encNat encNat) encBool by fun_prop).comp (ha.prod hb)
  have hbitTest {γ : Type} {enc : γ ↪ List Bool} {m p2 : γ → ℕ}
      (hm : ComputableInPolyTime m enc encNat) (hp2 : ComputableInPolyTime p2 enc encNat) :
      ComputableInPolyTime (fun x => decide ((m x / p2 x) % 2 = 1)) enc encBool :=
    hnatEq (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_div' hm hp2) (.const 2))
      (.const 1)
  have hbody_pt : ComputableInPolyTime
      (fun q : QIn =>
        (q.2.1.2.1.map Prod.fst).flatMap fun maskX =>
          let X := (q.2.1.1.1.filter fun ip => decide ((maskX / ip.2) % 2 = 1)).map Prod.fst
          ((q.2.1.2.2.map Prod.fst).filter fun m =>
            decide (m < q.2.2.getD
              ((((q.2.1.1.2).map Prod.fst).filter fun e =>
                EncColoredGraph.memEdgeList q.1.1.2 e.1 e.2).length) 0)).map fun maskY =>
            let Y := (((((q.2.1.1.2).map Prod.fst).filter fun e =>
              EncColoredGraph.memEdgeList q.1.1.2 e.1 e.2).zip q.2.2).filter fun ep =>
                decide ((maskY / ep.2) % 2 = 1)).map Prod.fst
            (q.1.1.1,
              (q.1.2.restrictToH q.1.1.1
                (((q.2.1.1.2).map Prod.fst).filter fun e =>
                  EncColoredGraph.memEdgeList q.1.1.2 e.1 e.2)).deleteColorsAndColorEdges X Y))
      eQIn (encList (encPair encNat encGraph)) := by
    refine ComputableInPolyTime.flatMapWithInput hrangeX ?_
    let eQX := encPair eQIn encNat
    have hX : ComputableInPolyTime
        (fun w : QIn × ℕ =>
          (w.1.2.1.1.1.filter fun ip => decide ((w.2 / ip.2) % 2 = 1)).map Prod.fst)
        eQX (encList encNat) := by
      have hf : ComputableInPolyTime
          (fun w : QIn × ℕ => w.1.2.1.1.1.filter fun ip => decide ((w.2 / ip.2) % 2 = 1))
          eQX (encList (encPair encNat encNat)) := by
        refine ComputableInPolyTime.filterWithInput
          (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
            (hpre.comp (ComputableInPolyTime.fst _ _))))) ?_
        exact hbitTest ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.mapWith
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) .id' hf
    have hrangeY_w : ComputableInPolyTime
        (fun w : QIn × ℕ => (w.1.2.1.2.2.map Prod.fst).filter fun m =>
          decide (m < w.1.2.2.getD
            ((((w.1.2.1.1.2).map Prod.fst).filter fun e =>
              EncColoredGraph.memEdgeList w.1.1.1.2 e.1 e.2).length) 0))
        eQX (encList encNat) :=
      hrangeY.comp (ComputableInPolyTime.fst _ _)
    refine ComputableInPolyTime.mapWithInput hrangeY_w ?_
    let eQXY := encPair eQX encNat
    have hY : ComputableInPolyTime
        (fun z : (QIn × ℕ) × ℕ =>
          (((((z.1.1.2.1.1.2).map Prod.fst).filter fun e =>
            EncColoredGraph.memEdgeList z.1.1.1.1.2 e.1 e.2).zip z.1.1.2.2).filter fun ep =>
              decide ((z.2 / ep.2) % 2 = 1)).map Prod.fst)
        eQXY (encList (encPair encNat encNat)) := by
      have hf : ComputableInPolyTime
          (fun z : (QIn × ℕ) × ℕ =>
            ((((z.1.1.2.1.1.2).map Prod.fst).filter fun e =>
              EncColoredGraph.memEdgeList z.1.1.1.1.2 e.1 e.2).zip z.1.1.2.2).filter fun ep =>
                decide ((z.2 / ep.2) % 2 = 1))
          eQXY (encList (encPair (encPair encNat encNat) encNat)) := by
        refine ComputableInPolyTime.filterWithInput
          (heHPow.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
        exact hbitTest ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.mapWith
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) .id' hf
    have hk_z : ComputableInPolyTime (fun z : (QIn × ℕ) × ℕ => z.1.1.1.1.1) eQXY encNat :=
      (ComputableInPolyTime.fst _ _).comp
        (hH.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hG'_z : ComputableInPolyTime
        (fun z : (QIn × ℕ) × ℕ => z.1.1.1.2.restrictToH z.1.1.1.1.1
          (((z.1.1.2.1.1.2).map Prod.fst).filter fun e =>
            EncColoredGraph.memEdgeList z.1.1.1.1.2 e.1 e.2))
        eQXY encColoredGraph :=
      hG'.comp ((ComputableInPolyTime.fst eQIn encNat).comp (ComputableInPolyTime.fst eQX encNat))
    have hX_z := hX.comp (ComputableInPolyTime.fst eQX encNat)
    exact hk_z.prod
      (EncColoredGraph.computableInPolyTime_deleteColorsAndColorEdges.comp
        ((hG'_z.prod hX_z).prod hY))
  have hcomp := (IsCountingFPT.of_polyTime hbody_pt (fun _ => 0)).comp
    ((IsCountingFPT.of_polyTime hraw colSubParam).prod hpre_fpt)
    (isComputable_of_computable_enc (computable_encNat.comp (Computable.const 0)))
    (fun _ => le_rfl)
  refine hcomp.of_eq fun p => ?_
  -- Verify equality with `queriesIE p.1.1 p.1.2`
  rcases p with ⟨⟨H, G⟩, _⟩
  rw [queriesIE_eq_flatMap]
  dsimp only [Function.comp_apply, preFn, mkIEPre2]
  rw [colSubParam_apply]
  have hps_eq : (((pairList H.1).zipIdx).map fun x => (x.1, 2 ^ x.2)).map Prod.fst =
    pairList H.1 := by
    simp [List.map_map, Function.comp_def]
  have hrX_eq : (((List.range (2 ^ H.1)).map fun m => (m, popCount H.1 m)).map Prod.fst) =
      List.range (2 ^ H.1) := by simp [List.map_map, Function.comp_def]
  have heH_len : (canonicalEdges H).length ≤ (pairList H.1).length := List.length_filter_le _ _
  have hpow_get : ((List.range ((pairList H.1).length + 1)).map fun i => 2 ^ i).getD
      (canonicalEdges H).length 0 = 2 ^ (canonicalEdges H).length := by
    have hlt : (canonicalEdges H).length <
        ((List.range ((pairList H.1).length + 1)).map fun i => 2 ^ i).length := by
      simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; simp
  have hrY_eq :
      ((((List.range (2 ^ (pairList H.1).length)).map fun m =>
          (m, popCount (pairList H.1).length m)).map Prod.fst).filter fun m =>
        decide (m < 2 ^ (canonicalEdges H).length)) =
          List.range (2 ^ (canonicalEdges H).length) := by
    simp only [List.map_map, Function.comp_def, List.map_id']
    have hle : 2 ^ (canonicalEdges H).length ≤ 2 ^ (pairList H.1).length :=
      Nat.pow_le_pow_right (by decide) heH_len
    have hgen : ∀ (a b : ℕ), a ≤ b →
        (List.range b).filter (fun m => decide (m < a)) = List.range a := by
      intro a b hab
      induction b generalizing a with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; rfl
      | succ b ih =>
        rw [List.range_succ, List.filter_append]
        by_cases h : b < a
        · have ha : a = b + 1 := by omega
          subst ha
          have hf : (List.range b).filter (fun m => decide (m < b + 1)) = List.range b :=
            List.filter_eq_self.mpr fun m hm =>
              decide_eq_true ((List.mem_range.mp hm).trans (Nat.lt_succ_self b))
          rw [hf, List.filter_cons, List.filter_nil, List.range_succ]; simp
        · rw [ih a (by omega), List.filter_cons, List.filter_nil]; simp [h]
    exact hgen _ _ hle
  rw [hps_eq, hrX_eq,
    show (pairList H.1).filter (fun e => EncColoredGraph.memEdgeList H.2 e.1 e.2) =
    canonicalEdges H from rfl, hpow_get, hrY_eq]
  refine List.flatMap_congr fun maskX _ => ?_
  have hXeq : (((List.range H.1).map fun i => (i, 2 ^ i)).filter fun ip =>
      decide ((maskX / ip.2) % 2 = 1)).map Prod.fst =
      (List.range H.1).filter fun i => maskX.testBit i := by
    rw [List.filter_map, List.map_map]
    simp only [Function.comp_def, List.map_id']
    refine List.filter_congr fun i _ => ?_
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [hXeq]
  refine List.map_congr_left fun maskY _ => ?_
  have hYeq :
      (((canonicalEdges H).zip ((List.range ((pairList H.1).length + 1)).map fun i => 2 ^ i)).filter
          fun ep => decide ((maskY / ep.2) % 2 = 1)).map Prod.fst =
      (List.range (canonicalEdges H).length).flatMap fun idx =>
        if maskY.testBit idx then [(canonicalEdges H).getD idx (0, 0)] else [] := by
    have hgen : ∀ (l : List (ℕ × ℕ)) (M : ℕ), l.length ≤ M →
        ((l.zip ((List.range M).map fun i => 2 ^ i)).filter
          fun ep => decide ((maskY / ep.2) % 2 = 1)).map Prod.fst =
        (List.range l.length).flatMap fun idx =>
          if maskY.testBit idx then [l.getD idx (0, 0)] else [] := by
      intro l M hle
      have hzip : l.zip ((List.range M).map fun i => 2 ^ i) =
          (List.range l.length).map fun idx => (l.getD idx (0, 0), 2 ^ idx) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1' h2'
          have hilt : i < l.length := by simpa using h2'
          simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
      rw [hzip, List.filter_map, List.map_map]
      simp only [Function.comp_def]
      induction (List.range l.length) with
      | nil => simp
      | cons idx rest ih =>
        rw [List.filter_cons, List.flatMap_cons]
        by_cases hb : maskY.testBit idx = true
        · have hb' : decide ((maskY / 2 ^ idx) % 2 = 1) = true := by
            rwa [← Nat.testBit_eq_decide_div_mod_eq]
          simp only [hb, hb', ↓reduceIte, List.map_cons, List.singleton_append]
          exact congrArg _ ih
        · have hb' : decide ((maskY / 2 ^ idx) % 2 = 1) = false := by
            rw [← Nat.testBit_eq_decide_div_mod_eq]; exact Bool.eq_false_iff.mpr hb
          simp only [hb, hb', Bool.false_eq_true, ↓reduceIte, List.nil_append]
          exact ih
    exact hgen (canonicalEdges H) ((pairList H.1).length + 1) (by omega)
  rw [hYeq]

/-- Compute `signsIE H` in `IsCountingFPT` from `ColSubInst ℋ`. -/
private theorem isCountingFPT_signsIE {ℋ : Set EncSimpleGraph} :
    IsCountingFPT (fun p : ColSubInst ℋ => signsIE p.1.1)
      (encColSubInst ℋ) (encList encBool) colSubParam := by
  have hH_pt := computableInPolyTime_colSubInst_H (ℋ := ℋ)
  have hparam_pt := computableInPolyTime_colSubParam (ℋ := ℋ)
  let preFn : ℕ → IEPre2 × List ℕ := fun k =>
    (mkIEPre2 k, (List.range ((pairList k).length + 1)).map fun i => 2 ^ i)
  have hpreFn_c : IsComputable preFn encNat (encPair encIEPre2 (encList encNat)) := by
    have hpow : Primrec fun k : ℕ =>
        (List.range ((pairList k).length + 1)).map fun i => 2 ^ i :=
      Primrec.list_map
        (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp primrec_pairList)))
        (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd)
    exact isComputable_mkIEPre2.prod
      (isComputable_of_computable_enc ((primrec_encList primrec_encNat).comp hpow).to_comp)
  have hpre_fpt := IsCountingFPT.of_computable_on_param hparam_pt hpreFn_c
  let SIn := EncSimpleGraph × (IEPre2 × List ℕ)
  let eSIn := encPair encSimpleGraph (encPair encIEPre2 (encList encNat))
  have hH : ComputableInPolyTime (fun q : SIn => q.1) eSIn encSimpleGraph :=
    ComputableInPolyTime.fst _ _
  have hpre : ComputableInPolyTime (fun q : SIn => q.2.1) eSIn encIEPre2 :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hpow2s : ComputableInPolyTime (fun q : SIn => q.2.2) eSIn (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hps : ComputableInPolyTime (fun q : SIn => (q.2.1.1.2).map Prod.fst)
      eSIn (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) .id'
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hpre))
  have heH : ComputableInPolyTime
      (fun q : SIn => ((q.2.1.1.2).map Prod.fst).filter fun e =>
        EncColoredGraph.memEdgeList q.1.2 e.1 e.2)
      eSIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hps ?_
    exact EncColoredGraph.computableInPolyTime_memEdgeList_comp
      ((ComputableInPolyTime.snd _ _).comp (hH.comp (ComputableInPolyTime.fst _ _)))
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have htwoPowEH : ComputableInPolyTime
      (fun q : SIn => q.2.2.getD
        ((((q.2.1.1.2).map Prod.fst).filter fun e =>
          EncColoredGraph.memEdgeList q.1.2 e.1 e.2).length) 0)
      eSIn encNat :=
    ComputableInPolyTime.listGetD_binary 0 hpow2s
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp heH))
  have hrangeY : ComputableInPolyTime
      (fun q : SIn => q.2.1.2.2.filter fun mp =>
        decide (mp.1 < q.2.2.getD
          ((((q.2.1.1.2).map Prod.fst).filter fun e =>
            EncColoredGraph.memEdgeList q.1.2 e.1 e.2).length) 0))
      eSIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hpre)) ?_
    exact ComputableInPolyTime.binary_lt'
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      (htwoPowEH.comp (ComputableInPolyTime.fst _ _))
  have hrangeX : ComputableInPolyTime (fun q : SIn => q.2.1.2.1)
      eSIn (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hpre)
  have hbody : ComputableInPolyTime
      (fun q : SIn =>
        q.2.1.2.1.flatMap fun mpX =>
          (q.2.1.2.2.filter fun mpY =>
            decide (mpY.1 < q.2.2.getD
              ((((q.2.1.1.2).map Prod.fst).filter fun e =>
                EncColoredGraph.memEdgeList q.1.2 e.1 e.2).length) 0)).map fun mpY =>
            decide ((mpX.2 + mpY.2) % 2 = 1))
      eSIn (encList encBool) := by
    refine ComputableInPolyTime.flatMapWithInput hrangeX ?_
    have hrangeY_w : ComputableInPolyTime
        (fun w : SIn × (ℕ × ℕ) => w.1.2.1.2.2.filter fun mpY =>
          decide (mpY.1 < w.1.2.2.getD
            ((((w.1.2.1.1.2).map Prod.fst).filter fun e =>
              EncColoredGraph.memEdgeList w.1.1.2 e.1 e.2).length) 0))
        (encPair eSIn (encPair encNat encNat)) (encList (encPair encNat encNat)) :=
      hrangeY.comp (ComputableInPolyTime.fst _ _)
    refine ComputableInPolyTime.mapWithInput hrangeY_w ?_
    have hpX : ComputableInPolyTime (fun z : (SIn × (ℕ × ℕ)) × (ℕ × ℕ) => z.1.2.2)
        (encPair (encPair eSIn (encPair encNat encNat)) (encPair encNat encNat)) encNat :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hpY : ComputableInPolyTime (fun z : (SIn × (ℕ × ℕ)) × (ℕ × ℕ) => z.2.2)
        (encPair (encPair eSIn (encPair encNat encNat)) (encPair encNat encNat)) encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    exact (show ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encPair encNat encNat) encBool by fun_prop).comp
      ((ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hpX hpY) (.const 2)).prod
        (.const 1))
  have hcomp := (IsCountingFPT.of_polyTime hbody (fun _ => 0)).comp
    ((IsCountingFPT.of_polyTime hH_pt colSubParam).prod hpre_fpt)
    (isComputable_of_computable_enc (computable_encNat.comp (Computable.const 0)))
    (fun _ => le_rfl)
  refine hcomp.of_eq fun p => ?_
  rcases p with ⟨⟨H, G⟩, _⟩
  rw [signsIE_eq_flatMap]
  dsimp only [Function.comp_apply, preFn, mkIEPre2]
  rw [colSubParam_apply]
  have hps_eq : (((pairList H.1).zipIdx).map fun x => (x.1, 2 ^ x.2)).map Prod.fst =
    pairList H.1 := by
    simp [List.map_map, Function.comp_def]
  have heH_len : (canonicalEdges H).length ≤ (pairList H.1).length := List.length_filter_le _ _
  have hpow_get : ((List.range ((pairList H.1).length + 1)).map fun i => 2 ^ i).getD
      (canonicalEdges H).length 0 = 2 ^ (canonicalEdges H).length := by
    have hlt : (canonicalEdges H).length <
        ((List.range ((pairList H.1).length + 1)).map fun i => 2 ^ i).length := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; simp
  rw [hps_eq, show (pairList H.1).filter (fun e => EncColoredGraph.memEdgeList H.2 e.1 e.2) =
    canonicalEdges H from rfl, hpow_get, List.flatMap_map]
  refine List.flatMap_congr fun maskX _ => ?_
  rw [List.filter_map, List.map_map]
  have hfilt : (List.range (2 ^ (pairList H.1).length)).filter
      (fun m => decide (m < 2 ^ (canonicalEdges H).length)) =
      List.range (2 ^ (canonicalEdges H).length) := by
    have hle : 2 ^ (canonicalEdges H).length ≤ 2 ^ (pairList H.1).length :=
      Nat.pow_le_pow_right (by decide) heH_len
    have hgen : ∀ (a b : ℕ), a ≤ b →
        (List.range b).filter (fun m => decide (m < a)) = List.range a := by
      intro a b hab
      induction b generalizing a with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; rfl
      | succ b ih =>
        rw [List.range_succ, List.filter_append]
        by_cases h : b < a
        · have ha : a = b + 1 := by omega
          subst ha
          have hf : (List.range b).filter (fun m => decide (m < b + 1)) = List.range b :=
            List.filter_eq_self.mpr fun m hm =>
              decide_eq_true ((List.mem_range.mp hm).trans (Nat.lt_succ_self b))
          rw [hf, List.filter_cons, List.filter_nil, List.range_succ]; simp
        · rw [ih a (by omega), List.filter_cons, List.filter_nil]; simp [h]
    exact hgen _ _ hle
  change ((List.range (2 ^ (pairList H.1).length)).filter
      (fun m => decide (m < 2 ^ (canonicalEdges H).length))).map
      (fun maskY => decide ((popCount H.1 maskX + popCount (pairList H.1).length maskY) % 2 = 1)) =
    (List.range (2 ^ (canonicalEdges H).length)).map
      (fun maskY => decide ((popCount H.1 maskX + popCount (canonicalEdges H).length maskY) % 2 =
        1))
  rw [hfilt]
  refine List.map_congr_left fun maskY hmY => ?_
  have hltY : maskY < 2 ^ (canonicalEdges H).length := List.mem_range.mp hmY
  have hpop_eq : popCount (pairList H.1).length maskY =
    popCount (canonicalEdges H).length maskY := by
    rw [popCount_eq_card_filter, popCount_eq_card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hbi⟩
      refine ⟨?_, hbi⟩
      by_contra hge
      have h0 := Nat.testBit_eq_false_of_lt (hltY.trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)))
      rw [h0] at hbi; exact Bool.noConfusion hbi
    · rintro ⟨hi, hbi⟩
      exact ⟨hi.trans_le heH_len, hbi⟩
  rw [hpop_eq]

private theorem foldl_fpt_arith {L cP cL lP lL Fp B ds listLen lEncLen pEncLen : ℕ}
    (hlen : listLen ≤ lEncLen) (hlL : lEncLen ≤ lL * (Fp * (L + 1) ^ cL + 1))
    (hpL : pEncLen ≤ lP * ((L + 1) ^ cP + 1)) :
    let cB := max cP cL + 1
    let M := 16 * (lP + lL + 1) * (Fp + B + 1) + 16
    let cOut := cB * (ds + 2) + 2
    let Fout := 20 * M * (M ^ ds + 4 * M) + 20
    let St := (2 * (2 * (lP * ((L + 1) ^ cP + 1)) + 1 + B * (L + 1)) + 1 +
      lL * (Fp * (L + 1) ^ cL + 1) + 1) ^ ds
    (L + (L + 1) ^ cP + Fp * (L + 1) ^ cL +
        (listLen + 1) * (St + B * (L + 1) + pEncLen + lEncLen) ≤ Fout * (L + 1) ^ cOut) ∧
    (L + (L + 1) ^ cP + Fp * (L + 1) ^ cL + St + B * (L + 1) + pEncLen + lEncLen ≤
        Fout * (L + 1) ^ cOut) := by
  intro cB M cOut Fout St
  set P := (L + 1) ^ cB
  set Pds := (L + 1) ^ (cB * ds)
  set Pbig := (L + 1) ^ cOut
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have hPds1 : 1 ≤ Pds := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have hPbig1 : 1 ≤ Pbig := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have hL1 : L + 1 ≤ P := Nat.le_self_pow (by dsimp only [cB]; omega) _
  have hcP : (L + 1) ^ cP ≤ P := Nat.pow_le_pow_right (Nat.succ_pos L) (by dsimp only [cB]; omega)
  have hcL : (L + 1) ^ cL ≤ P := Nat.pow_le_pow_right (Nat.succ_pos L) (by dsimp only [cB]; omega)
  have hPPds : P * Pds ≤ Pbig := by
    dsimp only [P, Pds, Pbig, cOut]; rw [← pow_add]
    exact Nat.pow_le_pow_right (Nat.succ_pos L) (by nlinarith)
  have hP_Pbig : P ≤ Pbig := (Nat.le_mul_of_pos_right P hPds1).trans hPPds
  have hPds_Pbig : Pds ≤ Pbig := (Nat.le_mul_of_pos_left Pds hP1).trans hPPds
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hMds : 1 ≤ M ^ ds := Nat.one_le_pow _ _ hM1
  have hPenc : lP * ((L + 1) ^ cP + 1) ≤ 2 * ((lP + lL + 1) * (Fp + B + 1)) * P := by
    have h1 : (L + 1) ^ cP + 1 ≤ 2 * P := by omega
    have h2 : lP * (2 * P) = (2 * lP) * P := by ring
    have h3 : 2 * lP ≤ 2 * ((lP + lL + 1) * (Fp + B + 1)) := by nlinarith
    exact (Nat.mul_le_mul_left lP h1).trans (h2.le.trans (Nat.mul_le_mul_right P h3))
  have hLenc : lL * (Fp * (L + 1) ^ cL + 1) ≤ (lP + lL + 1) * (Fp + B + 1) * P := by
    have h1 : Fp * (L + 1) ^ cL + 1 ≤ (Fp + 1) * P := by
      have := Nat.mul_le_mul_left Fp hcL; rw [Nat.add_mul, one_mul]; omega
    have h2 : lL * ((Fp + 1) * P) = (lL * (Fp + 1)) * P := by ring
    have h3 : lL * (Fp + 1) ≤ (lP + lL + 1) * (Fp + B + 1) := by nlinarith
    exact (Nat.mul_le_mul_left lL h1).trans (h2.le.trans (Nat.mul_le_mul_right P h3))
  have hBenc : B * (L + 1) ≤ (lP + lL + 1) * (Fp + B + 1) * P := by
    have h1 := Nat.mul_le_mul_left B hL1
    have h2 : B ≤ (lP + lL + 1) * (Fp + B + 1) := by nlinarith
    exact h1.trans (Nat.mul_le_mul_right P h2)
  have hBase : 2 * (2 * (lP * ((L + 1) ^ cP + 1)) + 1 + B * (L + 1)) + 1 +
      lL * (Fp * (L + 1) ^ cL + 1) + 1 ≤ M * P := by
    set K := (lP + lL + 1) * (Fp + B + 1)
    have hM_eq : M * P = 16 * (K * P) + 16 * P := by dsimp only [M, K]; ring
    have hPenc' : lP * ((L + 1) ^ cP + 1) ≤ 2 * (K * P) := by
      simpa only [Nat.mul_assoc] using hPenc
    rw [hM_eq]; omega
  have hSt : St ≤ M ^ ds * Pds := by
    have h1 : (M * P) ^ ds = M ^ ds * Pds := by
      rw [Nat.mul_pow]; dsimp only [P, Pds]; rw [← pow_mul]
    exact (Nat.pow_le_pow_left hBase ds).trans h1.le
  have hL1M : listLen + 1 ≤ M * P := by
    set K := (lP + lL + 1) * (Fp + B + 1)
    have hM_eq : M * P = 16 * (K * P) + 16 * P := by dsimp only [M, K]; ring
    have hle : listLen ≤ K * P := hlen.trans (hlL.trans hLenc)
    omega
  have hB_M : B * (L + 1) ≤ M * P := by
    set K := (lP + lL + 1) * (Fp + B + 1)
    have hM_eq : M * P = 16 * (K * P) + 16 * P := by dsimp only [M, K]; ring
    omega
  have hp_M : pEncLen ≤ M * P := by
    set K := (lP + lL + 1) * (Fp + B + 1)
    have hM_eq : M * P = 16 * (K * P) + 16 * P := by dsimp only [M, K]; ring
    have hPenc' : lP * ((L + 1) ^ cP + 1) ≤ 2 * (K * P) := by
      simpa only [Nat.mul_assoc] using hPenc
    omega
  have hl_M : lEncLen ≤ M * P := by
    set K := (lP + lL + 1) * (Fp + B + 1)
    have hM_eq : M * P = 16 * (K * P) + 16 * P := by dsimp only [M, K]; ring
    omega
  have hprod_St : (listLen + 1) * St ≤ M * M ^ ds * Pbig := by
    calc (listLen + 1) * St ≤ (M * P) * (M ^ ds * Pds) := Nat.mul_le_mul hL1M hSt
      _ = M * M ^ ds * (P * Pds) := by ring
      _ ≤ M * M ^ ds * Pbig := Nat.mul_le_mul_left _ hPPds
  have hprod_rest : (listLen + 1) * (B * (L + 1) + pEncLen + lEncLen) ≤ 3 * M * M * Pbig := by
    have hPP : P * P ≤ Pbig := by
      dsimp only [P, Pbig, cOut]; rw [← pow_add]
      exact Nat.pow_le_pow_right (Nat.succ_pos L) (by nlinarith)
    have hsum3 : B * (L + 1) + pEncLen + lEncLen ≤ 3 * M * P := by
      have h3 : M * P + M * P + M * P = 3 * M * P := by ring
      omega
    calc (listLen + 1) * (B * (L + 1) + pEncLen + lEncLen)
        ≤ (M * P) * (3 * M * P) := Nat.mul_le_mul hL1M hsum3
      _ = 3 * M * M * (P * P) := by ring
      _ ≤ 3 * M * M * Pbig := Nat.mul_le_mul_left _ hPP
  have hprod_all : (listLen + 1) * (St + B * (L + 1) + pEncLen + lEncLen) ≤
      (M * M ^ ds + 3 * M * M) * Pbig := by
    have hsplit : (listLen + 1) * (St + B * (L + 1) + pEncLen + lEncLen) =
        (listLen + 1) * St + (listLen + 1) * (B * (L + 1) + pEncLen + lEncLen) := by ring
    have hrhs : (M * M ^ ds + 3 * M * M) * Pbig = M * M ^ ds * Pbig + 3 * M * M * Pbig := by ring
    rw [hsplit, hrhs]; omega
  have hFp_M : Fp * (L + 1) ^ cL ≤ M * Pbig := by
    have h1 : Fp ≤ M := by dsimp only [M]; nlinarith
    exact (Nat.mul_le_mul h1 hcL).trans (Nat.mul_le_mul_left M hP_Pbig)
  have hFout_eq : Fout * Pbig =
      20 * (M * M ^ ds * Pbig) + 80 * (M * M * Pbig) + 20 * Pbig := by
    dsimp only [Fout]; ring
  have hMP_MM : M * Pbig ≤ M * M * Pbig :=
    Nat.mul_le_mul_right Pbig (Nat.le_mul_of_pos_right M hM1)
  have hP_MM : Pbig ≤ M * M * Pbig :=
    Nat.le_mul_of_pos_left Pbig (Nat.mul_pos hM1 hM1)
  have hSt_big : St ≤ M * M ^ ds * Pbig := by
    have h1 := hSt.trans (Nat.mul_le_mul_left (M ^ ds) hPds_Pbig)
    have h2 : M ^ ds ≤ M * M ^ ds := Nat.le_mul_of_pos_left _ hM1
    exact h1.trans (Nat.mul_le_mul_right Pbig h2)
  have hB_big : B * (L + 1) ≤ M * Pbig := hB_M.trans (Nat.mul_le_mul_left M hP_Pbig)
  have hp_big : pEncLen ≤ M * Pbig := hp_M.trans (Nat.mul_le_mul_left M hP_Pbig)
  have hl_big : lEncLen ≤ M * Pbig := hl_M.trans (Nat.mul_le_mul_left M hP_Pbig)
  have hL_big : L ≤ Pbig := by omega
  have hcP_big : (L + 1) ^ cP ≤ Pbig := hcP.trans hP_Pbig
  have hprod_all' : (listLen + 1) * (St + B * (L + 1) + pEncLen + lEncLen) ≤
      M * M ^ ds * Pbig + 3 * (M * M * Pbig) := by
    have : (M * M ^ ds + 3 * M * M) * Pbig = M * M ^ ds * Pbig + 3 * (M * M * Pbig) := by ring
    omega
  constructor <;> (rw [hFout_eq]; omega)

/-- Reusable FPT `foldl` combinator: folding a polynomial-time step over an `IsCountingFPT` list
whose intermediate accumulator bit-lengths stay within `Bparam (κ x) * (|encIn x| + 1)` is
`IsCountingFPT`. -/
private theorem isCountingFPT_foldl_of_polyStep {γ π α β : Type}
    {encIn : γ ↪ List Bool} {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {κ : γ → ℕ} {P : γ → π} {L : γ → List α} {step : π → β → α → β} (b0 : β)
    {Bparam : ℕ → ℕ}
    (hP : ComputableInPolyTime P encIn encP)
    (hL : IsCountingFPT L encIn (encList encA) κ)
    (hstep : ComputableInPolyTime (fun q : (π × β) × α => step q.1.1 q.1.2 q.2)
      (encPair (encPair encP encB) encA) encB)
    (hB_c : IsComputable Bparam encNat encNat)
    (hacc : ∀ x i, i ≤ (L x).length →
      (encB (((L x).take i).foldl (step (P x)) b0)).length ≤
        Bparam (κ x) * ((encIn x).length + 1)) :
    IsCountingFPT (fun x => (L x).foldl (step (P x)) b0) encIn encB κ := by
  obtain ⟨Fp, cL, hFp_c, hL_O⟩ := hL
  obtain ⟨lL, hlL⟩ := hL_O.length_le
  obtain ⟨cP, _, hcP⟩ := hP.exists_degree
  obtain ⟨lP, hlP⟩ := hcP.inO.length_le
  obtain ⟨ds, _, hds⟩ := hstep.exists_degree
  let St (x : γ) : ℕ :=
    (2 * (2 * (lP * (((encIn x).length + 1) ^ cP + 1)) + 1 + Bparam (κ x) * ((encIn x).length + 1))
      + 1 + lL * (Fp (κ x) * ((encIn x).length + 1) ^ cL + 1) + 1) ^ ds
  let B (x : γ) : ℕ := Bparam (κ x) * ((encIn x).length + 1)
  have hfold := ComputableInO.foldlWith
    (encIn := encIn) (encP := encP) (encB := encB) (encA := encA) (encL := encList encA)
    (step := step) hcP.inO hL_O (ComputableInO.const b0) hds.inO (R := St) (Q := St) (B := B)
    (fun x i hi => by
      have ha := hacc x i hi.le
      have he : (encA (L x)[i]).length ≤ lL * (Fp (κ x) * ((encIn x).length + 1) ^ cL + 1) :=
        (length_le_encList_of_mem encA (List.getElem_mem hi)).trans (hlL x)
      have hp := hlP x
      rw [length_encPair, length_encPair]
      exact Nat.pow_le_pow_left (by dsimp only [B]; omega) ds)
    (fun x i hi => by
      have ha := hacc x i hi.le
      have he : (encA (L x)[i]).length ≤ lL * (Fp (κ x) * ((encIn x).length + 1) ^ cL + 1) :=
        (length_le_encList_of_mem encA (List.getElem_mem hi)).trans (hlL x)
      have hp := hlP x
      rw [length_encPair, length_encPair]
      exact Nat.pow_le_pow_left (by dsimp only [B]; omega) ds)
    hacc
  let cB := max cP cL + 1
  let cOut := cB * (ds + 2) + 2
  let M (k : ℕ) : ℕ := 16 * (lP + lL + 1) * (Fp k + Bparam k + 1) + 16
  let Fout (k : ℕ) : ℕ := 20 * M k * (M k ^ ds + 4 * M k) + 20
  have hFout_c : IsComputable Fout encNat encNat := by
    have h1 := hFp_c.computable computable_encNat primrec_bitsToNat.to_comp bitsToNat_bits
    have h2 := hB_c.computable computable_encNat primrec_bitsToNat.to_comp bitsToNat_bits
    have hM_p : Primrec fun q : ℕ × ℕ => 16 * (lP + lL + 1) * (q.1 + q.2 + 1) + 16 :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const (16 * (lP + lL + 1)))
          (Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)))
        (Primrec.const 16)
    have hF_p : Primrec fun m : ℕ => 20 * m * (m ^ ds + 4 * m) + 20 :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 20) Primrec.id)
          (Primrec.nat_add.comp ((primrec_pow_const ds).comp Primrec.id)
            (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)))
        (Primrec.const 20)
    exact isComputable_of_computable_enc
      (computable_encNat.comp (hF_p.to_comp.comp ((hM_p.to_comp.comp (Computable.pair h1 h2)).of_eq
        fun _ => rfl)))
  refine ⟨Fout, cOut, hFout_c, hfold.mono_le (fun x => ?_) (fun x => ?_)⟩
  · have h := (foldl_fpt_arith (B := Bparam (κ x)) (ds := ds)
      (length_le_length_encList encA (L x)) (hlL x) (hlP x)).1
    dsimp only [St, B, Fout, M, cOut, cB] at h ⊢; omega
  · have h := (foldl_fpt_arith (B := Bparam (κ x)) (ds := ds)
      (length_le_length_encList encA (L x)) (hlL x) (hlP x)).2
    dsimp only [St, B, Fout, M, cOut, cB] at h ⊢; omega

/-- Computing `maskOfEncSimpleGraph H` in `IsCountingFPT` from `ColSubInst ℋ`. -/
private theorem isCountingFPT_maskOfEncSimpleGraph {ℋ : Set EncSimpleGraph} :
    IsCountingFPT (fun p : ColSubInst ℋ => maskOfEncSimpleGraph p.1.1)
      (encColSubInst ℋ) encNat colSubParam := by
  have hH_pt := computableInPolyTime_colSubInst_H (ℋ := ℋ)
  have hparam_pt := computableInPolyTime_colSubParam (ℋ := ℋ)
  let pairPows : ℕ → List ((ℕ × ℕ) × ℕ) := fun k => (pairList k).zipIdx.map fun p => (p.1, 2 ^ p.2)
  have hpp_c : IsComputable pairPows encNat
      (encList (encPair (encPair encNat encNat) encNat)) := by
    have hproj : ComputableInPolyTime (fun x : IEPre2 => x.1.2) encIEPre2
        (encList (encPair (encPair encNat encNat) encNat)) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    exact hproj.isComputable.comp isComputable_mkIEPre2
  have hpp_fpt := IsCountingFPT.of_computable_on_param hparam_pt hpp_c
  let step : EncSimpleGraph → ℕ → (ℕ × ℕ) × ℕ → ℕ := fun H acc ep =>
    if EncColoredGraph.memEdgeList H.2 ep.1.1 ep.1.2 then acc + ep.2 else acc
  have hstep_pt : ComputableInPolyTime
      (fun q : (EncSimpleGraph × ℕ) × ((ℕ × ℕ) × ℕ) => step q.1.1 q.1.2 q.2)
      (encPair (encPair encSimpleGraph encNat)
        (encPair (encPair encNat encNat) encNat)) encNat := by
    have hcond : ComputableInPolyTime
        (fun q : (EncSimpleGraph × ℕ) × ((ℕ × ℕ) × ℕ) =>
          EncColoredGraph.memEdgeList q.1.1.2 q.2.1.1 q.2.1.2)
        (encPair (encPair encSimpleGraph encNat) (encPair (encPair encNat encNat) encNat))
        encBool :=
      EncColoredGraph.computableInPolyTime_memEdgeList_comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
    have hacc : ComputableInPolyTime
        (fun q : (EncSimpleGraph × ℕ) × ((ℕ × ℕ) × ℕ) => q.1.2)
        (encPair (encPair encSimpleGraph encNat) (encPair (encPair encNat encNat) encNat)) encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hp2 : ComputableInPolyTime
        (fun q : (EncSimpleGraph × ℕ) × ((ℕ × ℕ) × ℕ) => q.2.2)
        (encPair (encPair encSimpleGraph encNat) (encPair (encPair encNat encNat) encNat)) encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    exact hcond.ite (ComputableInPolyTime.binary_add' hacc hp2) hacc
  have hB_c : IsComputable (fun k => (pairList k).length + 1) encNat encNat :=
    isComputable_of_computable_enc
      (computable_encNat.comp
        (Primrec.succ.comp (Primrec.list_length.comp primrec_pairList)).to_comp)
  have hfold_fpt := isCountingFPT_foldl_of_polyStep (step := step) 0 hH_pt hpp_fpt hstep_pt hB_c
    fun p i hi => by
      have hsum_le : ∀ j ≤ (pairList (colSubParam p)).length,
          (((pairPows (colSubParam p)).take j).foldl (step p.1.1) 0) < 2 ^ j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          have hjlt : j < (pairPows (colSubParam p)).length := by simp [pairPows]; omega
          rw [List.take_succ_eq_append_getElem hjlt, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
          have hih := ih (by omega)
          have hget : ((pairPows (colSubParam p))[j]'hjlt).2 = 2 ^ j := by
            simp [pairPows, List.getElem_map, List.getElem_zipIdx]
          have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ', two_mul]
          dsimp only [step] at hih ⊢; rw [hget, hpow]; split_ifs <;> omega
      have hi' : i ≤ (pairList (colSubParam p)).length := by simpa [pairPows] using hi
      have hlt := (hsum_le i hi').trans_le (Nat.pow_le_pow_right (by decide) hi')
      have hsize : (((pairPows (colSubParam p)).take i).foldl (step p.1.1) 0).size ≤
          (pairList (colSubParam p)).length := Nat.size_le.mpr hlt
      have h1 : (encNat (((pairPows (colSubParam p)).take i).foldl (step p.1.1) 0)).length ≤
          (pairList (colSubParam p)).length + 1 := by
        simpa [encNat_apply, Nat.size_eq_bits_len] using hsize.trans (Nat.le_succ _)
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact hfold_fpt.of_eq fun p => by
    rw [maskOfEncSimpleGraph_eq_foldl]
    dsimp only [pairPows, step]
    rw [colSubParam_apply, List.foldl_map]

private theorem length_encRat_neg (q : ℚ) : (encRat (-q)).length = (encRat q).length := by
  simp

private noncomputable def altTableSRat (Φ : GraphInvariant ℚ) (k : ℕ) : List SRat :=
  (List.range (2 ^ (pairList k).length)).map fun m => altEnumFromTable (evalTable Φ k) k m

private noncomputable def altTableRat (Φ : GraphInvariant ℚ) (k : ℕ) : List ℚ :=
  (altTableSRat Φ k).map sRatToRat

private theorem isComputable_altTableRat {Φ : GraphInvariant ℚ}
    (hΦ : ComputableGraphInvariantRat Φ) :
    IsComputable (altTableRat Φ) encNat (encList encRat) := by
  have hcomp : Computable (altTableSRat Φ) :=
    Computable.list_map
      (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2)
        (Primrec.list_length.comp primrec_pairList))).to_comp
      (primrec_altEnumFromTable.to_comp.comp
        (Computable.pair ((computable_evalTable_rat hΦ).comp Computable.fst) Computable.id)).to₂
  have haltSRat_c : IsComputable (altTableSRat Φ) encNat (encList encSRat) :=
    isComputable_of_computable_enc ((primrec_encList primrec_encSRat).to_comp.comp hcomp)
  have hmap : ComputableInPolyTime (fun l : List SRat => l.map sRatToRat)
      (encList encSRat) (encList encRat) :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_sRatToRat.comp (ComputableInPolyTime.snd encUnit encSRat))
      (ComputableInPolyTime.const (encIn := encList encSRat) (encOut := encUnit) ()) .id'
  exact hmap.isComputable.comp haltSRat_c

private def stepRat : Unit → ℚ → Bool × ℚ → ℚ :=
  fun _ acc sq => if sq.1 then acc - sq.2 else acc + sq.2

private def ieRatBound (k : ℕ) : ℕ :=
  let m := 2 ^ (k + (pairList k).length)
  3 ^ m * (4 + m)

private theorem isCountingFPT_ieRatSum {ℋ : Set EncSimpleGraph} :
    IsCountingFPT
      (fun p : ColSubInst ℋ × List ℚ => ((signsIE p.1.1.1).zip p.2).foldl (stepRat ()) 0)
      (encPair (encColSubInst ℋ) (encList encRat)) encRat (fun p => colSubParam p.1) := by
  let ePairIn := encPair (encColSubInst ℋ) (encList encRat)
  have hfst_pt : ComputableInPolyTime (fun p : ColSubInst ℋ × List ℚ => p.1)
      ePairIn (encColSubInst ℋ) := ComputableInPolyTime.fst _ _
  have hsnd_pt : ComputableInPolyTime (fun p : ColSubInst ℋ × List ℚ => p.2)
      ePairIn (encList encRat) := ComputableInPolyTime.snd _ _
  have hsigns_fpt : IsCountingFPT (fun p : ColSubInst ℋ × List ℚ => signsIE p.1.1.1)
      ePairIn (encList encBool) (fun p => colSubParam p.1) :=
    isCountingFPT_signsIE.comp (IsCountingFPT.of_polyTime hfst_pt _)
      ComputableInPolyTime.id'.isComputable (fun _ => le_rfl)
  have hzip_fpt : IsCountingFPT (fun p : ColSubInst ℋ × List ℚ => (signsIE p.1.1.1).zip p.2)
      ePairIn (encList (encPair encBool encRat)) (fun p => colSubParam p.1) :=
    (IsCountingFPT.of_polyTime (ComputableInPolyTime.zip encBool encRat) (fun _ => 0)).comp
      (hsigns_fpt.prod (IsCountingFPT.of_polyTime hsnd_pt _))
      (isComputable_of_computable_enc (computable_encNat.comp (Computable.const 0)))
      (fun _ => le_rfl)
  have hstepRat_pt : ComputableInPolyTime
      (fun q : (Unit × ℚ) × (Bool × ℚ) => stepRat q.1.1 q.1.2 q.2)
      (encPair (encPair encUnit encRat) (encPair encBool encRat)) encRat :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).ite
      (ComputableInPolyTime.rat_sub'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
      (ComputableInPolyTime.rat_add'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hBrat_c : IsComputable ieRatBound encNat encNat := by
    have hM : Primrec fun k : ℕ => 2 ^ (k + (pairList k).length) :=
      Primrec.nat_pow.comp (Primrec.const 2)
        (Primrec.nat_add.comp Primrec.id (Primrec.list_length.comp primrec_pairList))
    have hB : Primrec ieRatBound :=
      (Primrec.nat_mul.comp (Primrec.nat_pow.comp (Primrec.const 3) hM)
        (Primrec.nat_add.comp (Primrec.const 4) hM)).of_eq fun _ => rfl
    exact isComputable_of_computable_enc (computable_encNat.comp hB.to_comp)
  refine isCountingFPT_foldl_of_polyStep (step := stepRat) (0 : ℚ)
    (ComputableInPolyTime.const ()) hzip_fpt hstepRat_pt hBrat_c fun p i hi => ?_
  have hlen_le : ((signsIE p.1.1.1).zip p.2).length ≤
      2 ^ (colSubParam p.1 + (pairList (colSubParam p.1)).length) := by
    rw [List.length_zip]; exact (Nat.min_le_left _ _).trans (signsIE_length_le p.1.1.1)
  have hj_bound : ∀ j ≤ ((signsIE p.1.1.1).zip p.2).length,
      (encRat ((((signsIE p.1.1.1).zip p.2).take j).foldl (stepRat ()) 0)).length ≤
        3 ^ j * (4 + j * ((ePairIn p).length + 1)) := by
    intro j hj
    induction j with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, pow_zero, one_mul, zero_mul, add_zero,
        length_encRat]
      change 2 * (0 : ℕ).size + (1 : ℕ).size + 3 ≤ 4; decide
    | succ j ih =>
      have hjlt : j < ((signsIE p.1.1.1).zip p.2).length := by omega
      rw [List.take_succ_eq_append_getElem hjlt, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      set sq := ((signsIE p.1.1.1).zip p.2)[j]
      have hq_mem : sq.2 ∈ p.2 := (List.of_mem_zip (List.getElem_mem hjlt)).2
      have hq_len : (encRat sq.2).length ≤ (ePairIn p).length + 1 := by
        have h1 := length_le_encList_of_mem encRat hq_mem
        have h2 : (encList encRat p.2).length ≤ (ePairIn p).length := by
          dsimp only [ePairIn]; rw [length_encPair]; omega
        omega
      have hstep_le :
          (encRat (stepRat () ((((signsIE p.1.1.1).zip p.2).take j).foldl (stepRat ()) 0)
            sq)).length ≤
          3 * ((encRat ((((signsIE p.1.1.1).zip p.2).take j).foldl (stepRat ()) 0)).length +
            (encRat sq.2).length) := by
        dsimp only [stepRat]
        split_ifs
        · rw [sub_eq_add_neg]
          simpa only [length_encRat_neg] using length_encRat_add_le _ (-sq.2)
        · exact length_encRat_add_le _ sq.2
      have hih := ih (by omega)
      have hpow1 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by decide)
      have hmul1 : (ePairIn p).length + 1 ≤ 3 ^ j * ((ePairIn p).length + 1) :=
        Nat.le_mul_of_pos_left _ hpow1
      calc _ ≤ 3 * (3 ^ j * (4 + j * ((ePairIn p).length + 1)) + ((ePairIn p).length + 1)) := by
            omega
        _ ≤ 3 * (3 ^ j * (4 + j * ((ePairIn p).length + 1)) +
              3 ^ j * ((ePairIn p).length + 1)) := Nat.mul_le_mul_left 3 (by omega)
        _ = 3 ^ (j + 1) * (4 + (j + 1) * ((ePairIn p).length + 1)) := by rw [pow_succ']; ring
  set m := 2 ^ (colSubParam p.1 + (pairList (colSubParam p.1)).length)
  have hiM : i ≤ m := hi.trans hlen_le
  refine (hj_bound i hi).trans ?_
  have h1 : 3 ^ i ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hiM
  have h2 : 4 + i * ((ePairIn p).length + 1) ≤ (4 + m) * ((ePairIn p).length + 1) := by
    rw [Nat.add_mul]
    have h4 : 4 ≤ 4 * ((ePairIn p).length + 1) := by omega
    have hi' := Nat.mul_le_mul_right ((ePairIn p).length + 1) hiM
    omega
  calc _ ≤ 3 ^ m * ((4 + m) * ((ePairIn p).length + 1)) := Nat.mul_le_mul h1 h2
    _ = ieRatBound (colSubParam p.1) * ((ePairIn p).length + 1) := by
      dsimp only [ieRatBound, m]; rw [Nat.mul_assoc]

/-- Inclusion-exclusion parameterized Turing reduction `#ParColSub(ℋ) ≤_T #ParIndSub(Φ)` over `ℚ`
whenever `Φ` is computable and `Φ↓(H) ≠ 0` for all `H ∈ ℋ`. -/
theorem parColSub_to_parIndSub_rat {Φ : GraphInvariant ℚ} (hΦ : ComputableGraphInvariantRat Φ)
    {ℋ : Set EncSimpleGraph} (hnonzero : ∀ H ∈ ℋ, Φ.altEnum H.toSimpleGraph ≠ 0) :
    ParamTuringReducible (fun x => (parColSub ℋ x : ℚ)) (parIndSub Φ)
      (encColSubInst ℋ) (encPair encNat encGraph) encRat encRat colSubParam Prod.fst := by
  let ePairIn := encPair (encColSubInst ℋ) (encList encRat)
  have haltRat_c := isComputable_altTableRat hΦ
  have hfst_pt : ComputableInPolyTime (fun p : ColSubInst ℋ × List ℚ => p.1)
      ePairIn (encColSubInst ℋ) := ComputableInPolyTime.fst _ _
  have hparam_pt : ComputableInPolyTime (fun p : ColSubInst ℋ × List ℚ => colSubParam p.1)
      ePairIn encNat := by
    have hraw : ComputableInPolyTime (fun p : ColSubInst ℋ => p.1)
        (encColSubInst ℋ) (encPair encSimpleGraph encColoredGraph) :=
      (ComputableInPolyTime.id' (encIn := encColSubInst ℋ)).of_enc_eq fun p =>
        (encColSubInst_apply ℋ p).symm
    exact ((ComputableInPolyTime.fst encNat _).comp
      ((ComputableInPolyTime.fst encSimpleGraph _).comp hraw)).comp hfst_pt
  have hsum_fpt : IsCountingFPT
      (fun p : ColSubInst ℋ × List ℚ => ((signsIE p.1.1.1).zip p.2).foldl (stepRat ()) 0)
      ePairIn encRat (fun p => colSubParam p.1) := isCountingFPT_ieRatSum
  -- Look up `c_H = (altTableRat Φ k).getD (maskOfEncSimpleGraph H) 0` and divide `S / c_H`.
  have htab_fpt : IsCountingFPT (fun p : ColSubInst ℋ × List ℚ => altTableRat Φ (colSubParam p.1))
      ePairIn (encList encRat) (fun p => colSubParam p.1) :=
    IsCountingFPT.of_computable_on_param hparam_pt haltRat_c
  have hmask_fpt : IsCountingFPT (fun p : ColSubInst ℋ × List ℚ => maskOfEncSimpleGraph p.1.1.1)
      ePairIn encNat (fun p => colSubParam p.1) :=
    isCountingFPT_maskOfEncSimpleGraph.comp (IsCountingFPT.of_polyTime hfst_pt _)
      ComputableInPolyTime.id'.isComputable (fun _ => le_rfl)
  have hcoeff_fpt : IsCountingFPT
      (fun p : ColSubInst ℋ × List ℚ =>
        (altTableRat Φ (colSubParam p.1)).getD (maskOfEncSimpleGraph p.1.1.1) 0)
      ePairIn encRat (fun p => colSubParam p.1) :=
    (IsCountingFPT.of_polyTime (ComputableInPolyTime.listGetD_binary (0 : ℚ)
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)) (fun _ => 0)).comp
      (htab_fpt.prod hmask_fpt)
      (isComputable_of_computable_enc (computable_encNat.comp (Computable.const 0)))
      (fun _ => le_rfl)
  have hcomb_fpt :=
    (IsCountingFPT.of_polyTime ComputableInPolyTime.rat_div (fun _ => 0)).comp
      (hsum_fpt.prod hcoeff_fpt)
      (isComputable_of_computable_enc (computable_encNat.comp (Computable.const 0)))
      (fun _ => le_rfl)
  refine ⟨fun x => queriesIE x.1.1 x.1.2, _, id, isCountingFPT_queriesIE, hcomb_fpt,
    ComputableInPolyTime.id'.isComputable, fun x y hy => ?_, fun x => ?_⟩
  · rw [mem_queriesIE_fst hy, colSubParam_apply]; exact le_rfl
  · -- Verify `combine (x, (queriesIE x.1.1 x.1.2).map (parIndSub Φ)) = (parColSub ℋ x : ℚ)`.
    dsimp only [Function.comp_apply]
    have hmap_eq : (queriesIE x.1.1 x.1.2).map (parIndSub Φ) =
        (queriesIE x.1.1 x.1.2).map fun q => (Φ.slice q.1).indSubCount q.2.induced := by
      refine List.map_congr_left fun q _ => parIndSub_eq Φ q
    rw [hmap_eq, show stepRat () = fun acc (p : Bool × ℚ) => if p.1 then acc - p.2 else acc + p.2
      from rfl, foldl_signsIE_eq_altEnum_mul_colSubCount Φ x.1.1 x.1.2]
    have hmask_lt : maskOfEncSimpleGraph x.1.1 < 2 ^ (pairList x.1.1.1).length :=
      maskOfEncSimpleGraph_lt x.1.1
    have hcoeff_eq : (altTableRat Φ (colSubParam x)).getD (maskOfEncSimpleGraph x.1.1) 0 =
        Φ.altEnum x.1.1.toSimpleGraph := by
      rw [colSubParam_apply]
      have hlen : maskOfEncSimpleGraph x.1.1 < (altTableRat Φ x.1.1.1).length := by
        simpa [altTableRat, altTableSRat] using hmask_lt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      simp only [altTableRat, altTableSRat, List.getElem_map, List.getElem_range]
      rw [(altEnumFromTable_correct Φ x.1.1.1 (maskOfEncSimpleGraph x.1.1)).1,
        graphOfMask_maskOfEncSimpleGraph]
    rw [hcoeff_eq, mul_div_cancel_left₀ _ (hnonzero x.1.1 x.2), parColSub_eq]

private theorem computableInPolyTime_zmod_pow (p : ℕ) [NeZero p] (e : ℕ) :
    ComputableInPolyTime (fun x : ZMod p => x ^ e) (encZMod p) (encZMod p) := by
  induction e with
  | zero =>
    exact (ComputableInPolyTime.const (encIn := encZMod p) (encOut := encZMod p)
      (1 : ZMod p)).of_enc_eq fun _ => by simp
  | succ k ih =>
    exact ((computableInPolyTime_zmod_mul p).comp (ih.prod .id')).of_enc_eq fun x => by
      simp [pow_succ]

private noncomputable def altTableNat (p : ℕ) (Φ : GraphInvariant (ZMod p))
    (k : ℕ) : List ℕ :=
  (List.range (2 ^ (pairList k).length)).map fun m =>
    altEnumZModFromTable p (evalTableZMod p Φ k) k m

private noncomputable def altTableZMod (p : ℕ) (Φ : GraphInvariant (ZMod p))
    (k : ℕ) : List (ZMod p) :=
  (altTableNat p Φ k).map (Nat.cast : ℕ → ZMod p)

private theorem isComputable_altTableZMod (p : ℕ) [NeZero p] {Φ : GraphInvariant (ZMod p)}
    (hΦ : ComputableGraphInvariantZMod p Φ) :
    IsComputable (altTableZMod p Φ) encNat (encList (encZMod p)) := by
  have hcomp : Computable (altTableNat p Φ) :=
    Computable.list_map
      (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2)
        (Primrec.list_length.comp primrec_pairList))).to_comp
      ((primrec_altEnumZModFromTable p).to_comp.comp
        (Computable.pair ((computable_evalTable_zmod p hΦ).comp Computable.fst)
          Computable.id)).to₂
  have haltNat_c : IsComputable (altTableNat p Φ) encNat (encList encNat) :=
    isComputable_of_computable_enc ((primrec_encList primrec_encNat).to_comp.comp hcomp)
  have hmap : ComputableInPolyTime (fun l : List ℕ => l.map (Nat.cast : ℕ → ZMod p))
      (encList encNat) (encList (encZMod p)) :=
    ComputableInPolyTime.mapWith
      ((computableInPolyTime_zmod_natCast p).comp (ComputableInPolyTime.snd encUnit encNat))
      (ComputableInPolyTime.const (encIn := encList encNat) (encOut := encUnit) ()) .id'
  exact hmap.isComputable.comp haltNat_c

/-- Inclusion-exclusion parameterized Turing reduction `#_p ParColSub(ℋ) ≤_T #_p ParIndSub(Φ)` over
`ZMod p` for prime `p`, whenever `Φ` is computable and `Φ↓(H) ≠ 0` in `ZMod p` for all `H ∈ ℋ`. -/
theorem parColSub_to_parIndSub_zmod (p : ℕ) [Fact p.Prime] {Φ : GraphInvariant (ZMod p)}
    (hΦ : ComputableGraphInvariantZMod p Φ) {ℋ : Set EncSimpleGraph}
    (hnonzero : ∀ H ∈ ℋ, Φ.altEnum H.toSimpleGraph ≠ 0) :
    ParamTuringReducible (parModColSub p ℋ) (parModIndSub p Φ)
      (encColSubInst ℋ) (encPair encNat encGraph) (encZMod p) (encZMod p) colSubParam Prod.fst := by
  let ePairIn := encPair (encColSubInst ℋ) (encList (encZMod p))
  have haltZMod_c := isComputable_altTableZMod p hΦ
  have hfst_pt : ComputableInPolyTime (fun q : ColSubInst ℋ × List (ZMod p) => q.1)
      ePairIn (encColSubInst ℋ) := ComputableInPolyTime.fst _ _
  have hsnd_pt : ComputableInPolyTime (fun q : ColSubInst ℋ × List (ZMod p) => q.2)
      ePairIn (encList (encZMod p)) := ComputableInPolyTime.snd _ _
  have hparam_pt : ComputableInPolyTime (fun q : ColSubInst ℋ × List (ZMod p) => colSubParam q.1)
      ePairIn encNat := by
    have hraw : ComputableInPolyTime (fun q : ColSubInst ℋ => q.1)
        (encColSubInst ℋ) (encPair encSimpleGraph encColoredGraph) :=
      (ComputableInPolyTime.id' (encIn := encColSubInst ℋ)).of_enc_eq fun q =>
        (encColSubInst_apply ℋ q).symm
    exact ((ComputableInPolyTime.fst encNat _).comp
      ((ComputableInPolyTime.fst encSimpleGraph _).comp hraw)).comp hfst_pt
  have hsigns_fpt : IsCountingFPT (fun q : ColSubInst ℋ × List (ZMod p) => signsIE q.1.1.1)
      ePairIn (encList encBool) (fun q => colSubParam q.1) :=
    isCountingFPT_signsIE.comp (IsCountingFPT.of_polyTime hfst_pt _)
      ComputableInPolyTime.id'.isComputable (fun _ => le_rfl)
  have hzip_fpt :
      IsCountingFPT (fun q : ColSubInst ℋ × List (ZMod p) => (signsIE q.1.1.1).zip q.2)
        ePairIn (encList (encPair encBool (encZMod p))) (fun q => colSubParam q.1) :=
    (IsCountingFPT.of_polyTime (ComputableInPolyTime.zip encBool (encZMod p)) (fun _ => 0)).comp
      (hsigns_fpt.prod (IsCountingFPT.of_polyTime hsnd_pt _))
      (isComputable_of_computable_enc (computable_encNat.comp (Computable.const 0)))
      (fun _ => le_rfl)
  let stepZ : Unit → ZMod p → Bool × ZMod p → ZMod p :=
    fun _ acc sq => if sq.1 then acc - sq.2 else acc + sq.2
  have hstepZ_pt : ComputableInPolyTime
      (fun q : (Unit × ZMod p) × (Bool × ZMod p) => stepZ q.1.1 q.1.2 q.2)
      (encPair (encPair encUnit (encZMod p)) (encPair encBool (encZMod p))) (encZMod p) :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).ite
      ((computableInPolyTime_zmod_sub p).comp
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
      ((computableInPolyTime_zmod_add p).comp
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
  have hB_c : IsComputable (fun _ : ℕ => p + 1) encNat encNat :=
    isComputable_of_computable_enc (computable_encNat.comp (Computable.const (p + 1)))
  have hsum_fpt := isCountingFPT_foldl_of_polyStep (step := stepZ) (0 : ZMod p)
    (ComputableInPolyTime.const ()) hzip_fpt hstepZ_pt hB_c fun q i _ => by
      have hlt : ((((signsIE q.1.1.1).zip q.2).take i).foldl (stepZ ()) 0).val < p := ZMod.val_lt _
      have hsize : ((((signsIE q.1.1.1).zip q.2).take i).foldl (stepZ ()) 0).val.size ≤ p :=
        (Nat.size_le.mpr Nat.lt_two_pow_self).trans hlt.le
      have h1 : (encZMod p ((((signsIE q.1.1.1).zip q.2).take i).foldl (stepZ ()) 0)).length ≤
          p + 1 := by
        have hlen := Nat.size_eq_bits_len
          ((((signsIE q.1.1.1).zip q.2).take i).foldl (stepZ ()) 0).val
        rw [encZMod_apply, encNat_apply]; omega
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have htab_fpt :
      IsCountingFPT (fun q : ColSubInst ℋ × List (ZMod p) => altTableZMod p Φ (colSubParam q.1))
        ePairIn (encList (encZMod p)) (fun q => colSubParam q.1) :=
    IsCountingFPT.of_computable_on_param hparam_pt haltZMod_c
  have hmask_fpt :
      IsCountingFPT (fun q : ColSubInst ℋ × List (ZMod p) => maskOfEncSimpleGraph q.1.1.1)
        ePairIn encNat (fun q => colSubParam q.1) :=
    isCountingFPT_maskOfEncSimpleGraph.comp (IsCountingFPT.of_polyTime hfst_pt _)
      ComputableInPolyTime.id'.isComputable (fun _ => le_rfl)
  have hcoeff_fpt : IsCountingFPT
      (fun q : ColSubInst ℋ × List (ZMod p) =>
        (altTableZMod p Φ (colSubParam q.1)).getD (maskOfEncSimpleGraph q.1.1.1) 0)
      ePairIn (encZMod p) (fun q => colSubParam q.1) :=
    (IsCountingFPT.of_polyTime (ComputableInPolyTime.listGetD_binary (0 : ZMod p)
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)) (fun _ => 0)).comp
      (htab_fpt.prod hmask_fpt)
      (isComputable_of_computable_enc (computable_encNat.comp (Computable.const 0)))
      (fun _ => le_rfl)
  have hinv_fpt : IsCountingFPT
      (fun q : ColSubInst ℋ × List (ZMod p) =>
        ((altTableZMod p Φ (colSubParam q.1)).getD (maskOfEncSimpleGraph q.1.1.1) 0) ^ (p - 2))
      ePairIn (encZMod p) (fun q => colSubParam q.1) :=
    (IsCountingFPT.of_polyTime (computableInPolyTime_zmod_pow p (p - 2)) (fun _ => 0)).comp
      hcoeff_fpt
      (isComputable_of_computable_enc (computable_encNat.comp (Computable.const 0)))
      (fun _ => le_rfl)
  let combine : ColSubInst ℋ × List (ZMod p) → ZMod p := fun q =>
    (((signsIE q.1.1.1).zip q.2).foldl (stepZ ()) 0) *
      (((altTableZMod p Φ (colSubParam q.1)).getD (maskOfEncSimpleGraph q.1.1.1) 0) ^ (p - 2))
  have hcomb_fpt : IsCountingFPT combine ePairIn (encZMod p) (fun q => colSubParam q.1) :=
    (IsCountingFPT.of_polyTime (computableInPolyTime_zmod_mul p) (fun _ => 0)).comp
      (hsum_fpt.prod hinv_fpt)
      (isComputable_of_computable_enc (computable_encNat.comp (Computable.const 0)))
      (fun _ => le_rfl)
  refine ⟨fun x => queriesIE x.1.1 x.1.2, combine, id, isCountingFPT_queriesIE, hcomb_fpt,
    ComputableInPolyTime.id'.isComputable, fun x y hy => ?_, fun x => ?_⟩
  · rw [mem_queriesIE_fst hy, colSubParam_apply]; exact le_rfl
  · dsimp only [combine]
    have hmap_eq : (queriesIE x.1.1 x.1.2).map (parModIndSub p Φ) =
        (queriesIE x.1.1 x.1.2).map fun q => (Φ.slice q.1).indSubCount q.2.induced := by
      refine List.map_congr_left fun q _ => parModIndSub_eq p Φ q
    rw [hmap_eq, show stepZ () = fun acc (q : Bool × ZMod p) => if q.1 then acc - q.2 else acc + q.2
      from rfl, foldl_signsIE_eq_altEnum_mul_colSubCount Φ x.1.1 x.1.2]
    have hmask_lt : maskOfEncSimpleGraph x.1.1 < 2 ^ (pairList x.1.1.1).length :=
      maskOfEncSimpleGraph_lt x.1.1
    have hcoeff_eq : (altTableZMod p Φ (colSubParam x)).getD (maskOfEncSimpleGraph x.1.1) 0 =
        Φ.altEnum x.1.1.toSimpleGraph := by
      rw [colSubParam_apply]
      have hlen : maskOfEncSimpleGraph x.1.1 < (altTableZMod p Φ x.1.1.1).length := by
        simpa [altTableZMod, altTableNat] using hmask_lt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      simp only [altTableZMod, altTableNat, List.getElem_map, List.getElem_range]
      rw [altEnumZModFromTable_correct p Φ x.1.1.1 (maskOfEncSimpleGraph x.1.1),
        graphOfMask_maskOfEncSimpleGraph]
    rw [hcoeff_eq]
    have hne : Φ.altEnum x.1.1.toSimpleGraph ≠ 0 := hnonzero x.1.1 x.2
    have hfermat : Φ.altEnum x.1.1.toSimpleGraph * Φ.altEnum x.1.1.toSimpleGraph ^ (p - 2) = 1 := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      rw [← pow_succ', show (p - 2) + 1 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hne
    calc Φ.altEnum x.1.1.toSimpleGraph *
            (EncColoredGraph.encColSubCount x.1.1.toSimpleGraph x.1.2 : ZMod p) *
            Φ.altEnum x.1.1.toSimpleGraph ^ (p - 2)
        = (Φ.altEnum x.1.1.toSimpleGraph * Φ.altEnum x.1.1.toSimpleGraph ^ (p - 2)) *
            (EncColoredGraph.encColSubCount x.1.1.toSimpleGraph x.1.2 : ZMod p) := by ring
      _ = (EncColoredGraph.encColSubCount x.1.1.toSimpleGraph x.1.2 : ZMod p) := by
            rw [hfermat, one_mul]
      _ = parModColSub p ℋ x := by rw [parModColSub_eq, parColSub_eq]

end InclusionExclusionReduction

/-! ### Section 3: Theorem 3.6 (`thm:hardness-w`) and Section 7 Conjecture -/

section Theorem36AndConjecture

private theorem encSimpleGraph_toSimpleGraph_edgesOfMask (k mask : ℕ) :
    EncSimpleGraph.toSimpleGraph (k, edgesOfMask k mask) = graphOfMask k mask := by
  ext u v
  rw [EncSimpleGraph.toSimpleGraph_adj, graphOfMask_adj_iff_memEdgeList]

private noncomputable def activeEnumRat (Φ : GraphInvariant ℚ) (F₀ : EncSimpleGraph)
    (n : ℕ) : EncSimpleGraph :=
  let k := n.unpair.1
  let mask := n.unpair.2
  if mask < 2 ^ (pairList k).length ∧ (altEnumFromTable (evalTable Φ k) k mask).1.2 ≠ 0 then
    (k, edgesOfMask k mask)
  else F₀

private theorem isComputable_activeEnumRat {Φ : GraphInvariant ℚ}
    (hΦ : ComputableGraphInvariantRat Φ) (F₀ : EncSimpleGraph) :
    IsComputable (activeEnumRat Φ F₀) encNat encSimpleGraph := by
  have hk : Computable fun n : ℕ => n.unpair.1 := (Primrec.fst.comp Primrec.unpair).to_comp
  have hm : Computable fun n : ℕ => n.unpair.2 := (Primrec.snd.comp Primrec.unpair).to_comp
  have hpow : Computable fun n : ℕ => 2 ^ (pairList n.unpair.1).length :=
    (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.list_length.comp primrec_pairList)).to_comp.comp hk
  have hev : Computable fun n : ℕ => evalTable Φ n.unpair.1 :=
    ((computable_evalTable_rat hΦ).comp hk).of_eq fun _ => rfl
  have harg : Computable fun n : ℕ => (evalTable Φ n.unpair.1, (n.unpair.1, n.unpair.2)) :=
    (Computable.pair hev (Computable.pair hk hm)).of_eq fun _ => rfl
  have halt0 : Computable fun n : ℕ =>
      altEnumFromTable (evalTable Φ n.unpair.1) n.unpair.1 n.unpair.2 :=
    (primrec_altEnumFromTable.to_comp.comp harg).of_eq fun _ => rfl
  have halt : Computable fun n : ℕ =>
      (altEnumFromTable (evalTable Φ n.unpair.1) n.unpair.1 n.unpair.2).1.2 :=
    ((Primrec.snd.comp Primrec.fst).to_comp.comp halt0).of_eq fun _ => rfl
  have hcond1 : Computable fun n : ℕ =>
      decide (n.unpair.2 < 2 ^ (pairList n.unpair.1).length) :=
    ((Primrec.nat_lt.decide).to_comp.comp hm hpow).of_eq fun _ => rfl
  have hcond2 : Computable fun n : ℕ =>
      !(decide ((altEnumFromTable (evalTable Φ n.unpair.1) n.unpair.1 n.unpair.2).1.2 = 0)) :=
    (Primrec.not.to_comp.comp
      ((Primrec.eq.decide).to_comp.comp halt (Computable.const 0))).of_eq fun _ => rfl
  have hcondB : Computable fun n : ℕ =>
      decide (n.unpair.2 < 2 ^ (pairList n.unpair.1).length) &&
        !(decide ((altEnumFromTable (evalTable Φ n.unpair.1) n.unpair.1 n.unpair.2).1.2 = 0)) :=
    (Primrec.and.to_comp.comp hcond1 hcond2).of_eq fun _ => rfl
  have hedges : Computable fun n : ℕ => edgesOfMask n.unpair.1 n.unpair.2 :=
    (primrec_edgesOfMask.to_comp.comp hk hm).of_eq fun _ => rfl
  have hthen : Computable fun n : ℕ => (n.unpair.1, edgesOfMask n.unpair.1 n.unpair.2) :=
    (Computable.pair hk hedges).of_eq fun _ => rfl
  have henum_c : Computable (activeEnumRat Φ F₀) :=
    (Computable.cond hcondB hthen (Computable.const F₀)).of_eq fun n => by
      dsimp only [activeEnumRat]
      by_cases h1 : n.unpair.2 < 2 ^ (pairList n.unpair.1).length <;>
        by_cases h2 : (altEnumFromTable (evalTable Φ n.unpair.1) n.unpair.1 n.unpair.2).1.2 = 0 <;>
        simp [h1, h2]
  have henc_sg : Primrec encSimpleGraph :=
    primrec_encPair primrec_encNat
      (primrec_encList (primrec_encPair primrec_encNat primrec_encNat))
  exact isComputable_of_computable_enc (henc_sg.to_comp.comp henum_c)

/-- **Theorem 3.6 (`thm:hardness-w`), part (a)**: let `(H_t)` be a sequence of finite graphs of
unbounded treewidth and `Φ : GraphInvariant ℚ` be a computable graph invariant with `Φ↓(H_t) ≠ 0`
for all `t`. Then `#ParIndSub(Φ)` is `#W[1]`-hard. -/
theorem hardness_w_rat {Φ : GraphInvariant ℚ} (hΦ : ComputableGraphInvariantRat Φ)
    {V : ℕ → Type*} [∀ t, Fintype (V t)] (H : ∀ t, SimpleGraph (V t))
    (htw : ∀ w : ℕ, ∃ t : ℕ, w ≤ (H t).treewidth)
    (hnonzero : ∀ t : ℕ, Φ.altEnum (H t) ≠ 0) :
    SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst := by
  let ℋ : Set EncSimpleGraph :=
    {F | ∃ k mask, mask < 2 ^ (pairList k).length ∧ F = (k, edgesOfMask k mask) ∧
      Φ.altEnum F.toSimpleGraph ≠ 0}
  have hmem_of_t (t : ℕ) : ∃ F ∈ ℋ, (H t).treewidth ≤ F.toSimpleGraph.treewidth := by
    let k := Fintype.card (V t)
    let e : V t ≃ Fin k := Fintype.equivFin (V t)
    let Hfin : SimpleGraph (Fin k) := (H t).comap e.symm
    let iso : H t ≃g Hfin :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b; change (H t).Adj (e.symm (e a)) (e.symm (e b)) ↔ (H t).Adj a b; simp }
    let m : Fin (2 ^ (pairList k).length) := (graphOfMaskEquiv k).symm Hfin
    have hgm : graphOfMask k m.1 = Hfin := by
      rw [← graphOfMaskEquiv_apply, Equiv.apply_symm_apply]
    let F : EncSimpleGraph := (k, edgesOfMask k m.1)
    have hF_eq : F.toSimpleGraph = Hfin := by
      rw [encSimpleGraph_toSimpleGraph_edgesOfMask, hgm]
    refine ⟨F, ⟨k, m.1, m.2, rfl, ?_⟩, ?_⟩
    · rw [hF_eq, ← Φ.altEnum_congr iso]; exact hnonzero t
    · rw [hF_eq, ← iso.treewidth_eq]
  obtain ⟨F₀, hF₀_mem, _⟩ := hmem_of_t 0
  have hREC : IsRECGraphClass ℋ := by
    refine ⟨activeEnumRat Φ F₀, isComputable_activeEnumRat hΦ F₀, ?_⟩
    ext F; simp only [Set.mem_range]; constructor
    · rintro ⟨n, rfl⟩
      dsimp only [activeEnumRat]; split_ifs with h
      · refine ⟨n.unpair.1, n.unpair.2, h.1, rfl, ?_⟩
        rw [encSimpleGraph_toSimpleGraph_edgesOfMask]
        obtain ⟨hval, hden⟩ := altEnumFromTable_correct Φ n.unpair.1 n.unpair.2
        rw [← hval]; exact mt (sRatToRat_eq_zero_iff hden).mp h.2
      · exact hF₀_mem
    · rintro ⟨k, mask, hlt, rfl, hne⟩
      refine ⟨Nat.pair k mask, ?_⟩
      dsimp only [activeEnumRat]; rw [Nat.unpair_pair]
      have hmag : (altEnumFromTable (evalTable Φ k) k mask).1.2 ≠ 0 := by
        obtain ⟨hval, hden⟩ := altEnumFromTable_correct Φ k mask
        intro h0; apply hne
        rw [encSimpleGraph_toSimpleGraph_edgesOfMask, ← hval]
        exact (sRatToRat_eq_zero_iff hden).mpr h0
      simp [hlt, hmag]
  have hTw : HasUnboundedTreewidth ℋ := fun w => by
    obtain ⟨t, ht⟩ := htw w; obtain ⟨F, hF_mem, hF_tw⟩ := hmem_of_t t
    exact ⟨F, hF_mem, ht.trans hF_tw⟩
  have hstep1 := (parsimonious_parClique_to_gridColSub.trans
    (parsimonious_gridColSub_to_colSub hREC hTw)).map_output (fun n : ℕ => (n : ℚ))
  have hstep2 := parColSub_to_parIndSub_rat hΦ (ℋ := ℋ)
    (fun F hF => by rcases hF with ⟨_, _, _, _, hne⟩; exact hne)
  exact hstep2.trans_parsimonious_left hstep1

private noncomputable def activeEnumZMod (p : ℕ) (Φ : GraphInvariant (ZMod p))
    (F₀ : EncSimpleGraph) (n : ℕ) : EncSimpleGraph :=
  let k := n.unpair.1
  let mask := n.unpair.2
  if mask < 2 ^ (pairList k).length ∧
      altEnumZModFromTable p (evalTableZMod p Φ k) k mask % p ≠ 0 then
    (k, edgesOfMask k mask)
  else F₀

private theorem isComputable_activeEnumZMod (p : ℕ) [NeZero p] {Φ : GraphInvariant (ZMod p)}
    (hΦ : ComputableGraphInvariantZMod p Φ) (F₀ : EncSimpleGraph) :
    IsComputable (activeEnumZMod p Φ F₀) encNat encSimpleGraph := by
  have hk : Computable fun n : ℕ => n.unpair.1 := (Primrec.fst.comp Primrec.unpair).to_comp
  have hm : Computable fun n : ℕ => n.unpair.2 := (Primrec.snd.comp Primrec.unpair).to_comp
  have hpow : Computable fun n : ℕ => 2 ^ (pairList n.unpair.1).length :=
    (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.list_length.comp primrec_pairList)).to_comp.comp hk
  have hev : Computable fun n : ℕ => evalTableZMod p Φ n.unpair.1 :=
    ((computable_evalTable_zmod p hΦ).comp hk).of_eq fun _ => rfl
  have harg : Computable fun n : ℕ =>
      (evalTableZMod p Φ n.unpair.1, (n.unpair.1, n.unpair.2)) :=
    (Computable.pair hev (Computable.pair hk hm)).of_eq fun _ => rfl
  have halt0 : Computable fun n : ℕ =>
      altEnumZModFromTable p (evalTableZMod p Φ n.unpair.1) n.unpair.1 n.unpair.2 :=
    ((primrec_altEnumZModFromTable p).to_comp.comp harg).of_eq fun _ => rfl
  have halt : Computable fun n : ℕ =>
      altEnumZModFromTable p (evalTableZMod p Φ n.unpair.1) n.unpair.1 n.unpair.2 % p :=
    ((Primrec.nat_mod.comp Primrec.id (Primrec.const p)).to_comp.comp halt0).of_eq fun _ => rfl
  have hcond1 : Computable fun n : ℕ =>
      decide (n.unpair.2 < 2 ^ (pairList n.unpair.1).length) :=
    ((Primrec.nat_lt.decide).to_comp.comp hm hpow).of_eq fun _ => rfl
  have hcond2 : Computable fun n : ℕ =>
      !(decide (altEnumZModFromTable p (evalTableZMod p Φ n.unpair.1)
        n.unpair.1 n.unpair.2 % p = 0)) :=
    (Primrec.not.to_comp.comp
      ((Primrec.eq.decide).to_comp.comp halt (Computable.const 0))).of_eq fun _ => rfl
  have hcondB : Computable fun n : ℕ =>
      decide (n.unpair.2 < 2 ^ (pairList n.unpair.1).length) &&
        !(decide (altEnumZModFromTable p (evalTableZMod p Φ n.unpair.1)
          n.unpair.1 n.unpair.2 % p = 0)) :=
    (Primrec.and.to_comp.comp hcond1 hcond2).of_eq fun _ => rfl
  have hedges : Computable fun n : ℕ => edgesOfMask n.unpair.1 n.unpair.2 :=
    (primrec_edgesOfMask.to_comp.comp hk hm).of_eq fun _ => rfl
  have hthen : Computable fun n : ℕ => (n.unpair.1, edgesOfMask n.unpair.1 n.unpair.2) :=
    (Computable.pair hk hedges).of_eq fun _ => rfl
  have henum_c : Computable (activeEnumZMod p Φ F₀) :=
    (Computable.cond hcondB hthen (Computable.const F₀)).of_eq fun n => by
      dsimp only [activeEnumZMod]
      by_cases h1 : n.unpair.2 < 2 ^ (pairList n.unpair.1).length <;>
        by_cases h2 : altEnumZModFromTable p (evalTableZMod p Φ n.unpair.1)
          n.unpair.1 n.unpair.2 % p = 0 <;>
        simp [h1, h2]
  have henc_sg : Primrec encSimpleGraph :=
    primrec_encPair primrec_encNat
      (primrec_encList (primrec_encPair primrec_encNat primrec_encNat))
  exact isComputable_of_computable_enc (henc_sg.to_comp.comp henum_c)

/-- **Theorem 3.6 (`thm:hardness-w`), part (b)**: let `p` be prime, `(H_t)` be a sequence of finite
graphs of unbounded treewidth, and `Φ : GraphInvariant (ZMod p)` be a computable graph invariant
with `Φ↓(H_t) ≠ 0` in `ZMod p` for all `t`. Then `#_p ParIndSub(Φ)` is `Mod_p W[1]`-hard. -/
theorem hardness_w_mod (p : ℕ) [Fact p.Prime] {Φ : GraphInvariant (ZMod p)}
    (hΦ : ComputableGraphInvariantZMod p Φ)
    {V : ℕ → Type*} [∀ t, Fintype (V t)] (H : ∀ t, SimpleGraph (V t))
    (htw : ∀ w : ℕ, ∃ t : ℕ, w ≤ (H t).treewidth)
    (hnonzero : ∀ t : ℕ, Φ.altEnum (H t) ≠ 0) :
    ModW1Hard p (parModIndSub p Φ) (encPair encNat encGraph) (encZMod p) Prod.fst := by
  let ℋ : Set EncSimpleGraph :=
    {F | ∃ k mask, mask < 2 ^ (pairList k).length ∧ F = (k, edgesOfMask k mask) ∧
      Φ.altEnum F.toSimpleGraph ≠ 0}
  have hmem_of_t (t : ℕ) : ∃ F ∈ ℋ, (H t).treewidth ≤ F.toSimpleGraph.treewidth := by
    let k := Fintype.card (V t)
    let e : V t ≃ Fin k := Fintype.equivFin (V t)
    let Hfin : SimpleGraph (Fin k) := (H t).comap e.symm
    let iso : H t ≃g Hfin :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b; change (H t).Adj (e.symm (e a)) (e.symm (e b)) ↔ (H t).Adj a b; simp }
    let m : Fin (2 ^ (pairList k).length) := (graphOfMaskEquiv k).symm Hfin
    have hgm : graphOfMask k m.1 = Hfin := by
      rw [← graphOfMaskEquiv_apply, Equiv.apply_symm_apply]
    let F : EncSimpleGraph := (k, edgesOfMask k m.1)
    have hF_eq : F.toSimpleGraph = Hfin := by
      rw [encSimpleGraph_toSimpleGraph_edgesOfMask, hgm]
    refine ⟨F, ⟨k, m.1, m.2, rfl, ?_⟩, ?_⟩
    · rw [hF_eq, ← Φ.altEnum_congr iso]; exact hnonzero t
    · rw [hF_eq, ← iso.treewidth_eq]
  obtain ⟨F₀, hF₀_mem, _⟩ := hmem_of_t 0
  have hREC : IsRECGraphClass ℋ := by
    refine ⟨activeEnumZMod p Φ F₀, isComputable_activeEnumZMod p hΦ F₀, ?_⟩
    ext F; simp only [Set.mem_range]; constructor
    · rintro ⟨n, rfl⟩
      dsimp only [activeEnumZMod]; split_ifs with h
      · refine ⟨n.unpair.1, n.unpair.2, h.1, rfl, ?_⟩
        rw [encSimpleGraph_toSimpleGraph_edgesOfMask,
          ← altEnumZModFromTable_correct p Φ n.unpair.1 n.unpair.2]
        intro h0
        have := congrArg ZMod.val h0
        rw [ZMod.val_natCast, ZMod.val_zero] at this
        exact h.2 this
      · exact hF₀_mem
    · rintro ⟨k, mask, hlt, rfl, hne⟩
      refine ⟨Nat.pair k mask, ?_⟩
      dsimp only [activeEnumZMod]; rw [Nat.unpair_pair]
      have hmod : altEnumZModFromTable p (evalTableZMod p Φ k) k mask % p ≠ 0 := by
        intro h0; apply hne
        rw [encSimpleGraph_toSimpleGraph_edgesOfMask, ← altEnumZModFromTable_correct p Φ k mask]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
      simp [hlt, hmod]
  have hTw : HasUnboundedTreewidth ℋ := fun w => by
    obtain ⟨t, ht⟩ := htw w; obtain ⟨F, hF_mem, hF_tw⟩ := hmem_of_t t
    exact ⟨F, hF_mem, ht.trans hF_tw⟩
  have hstep1 := (parsimonious_parClique_to_gridColSub.trans
    (parsimonious_gridColSub_to_colSub hREC hTw)).map_output (fun n : ℕ => (n : ZMod p))
  have h1 : (fun x => (parCliqueCount x : ZMod p)) = parModCliqueCount p :=
    funext fun x => (parModCliqueCount_eq p x).symm
  have h2 : (fun y => (parColSub ℋ y : ZMod p)) = parModColSub p ℋ :=
    funext fun y => (parModColSub_eq p ℋ y).symm
  rw [h1, h2] at hstep1
  have hstep2 := parColSub_to_parIndSub_zmod p hΦ (ℋ := ℋ)
    (fun F hF => by rcases hF with ⟨_, _, _, _, hne⟩; exact hne)
  exact hstep2.trans_parsimonious_left hstep1

/-- **Section 7 Open Conjecture (`[CurticapeanDN25, Conjecture 4.2]`)**: if `Φ` is a computable
graph property and `(H_k)` is a sequence of finite graphs of unbounded vertex cover number with
`Φ↓(H_k) ≠ 0` for all `k`, then `#ParIndSub(Φ)` is `#W[1]`-hard. Stated strictly as a `Prop`
definition (never assumed as an axiom). -/
@[expose] def curticapeanDN25_conjecture : Prop :=
  ∀ (Φ : GraphInvariant ℚ),
    Φ.IsGraphProperty →
    ComputableGraphInvariantRat Φ →
    ∀ (n : ℕ → ℕ) (H : ∀ t, SimpleGraph (Fin (n t))),
      (∀ w : ℕ, ∃ t : ℕ, w ≤ (H t).vertexCoverNum.toNat) →
      (∀ t : ℕ, Φ.altEnum (H t) ≠ 0) →
      SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst

end Theorem36AndConjecture

end Papers.arxiv_2407_07051

