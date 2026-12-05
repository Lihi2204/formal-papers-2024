module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2402_00921.Complexity
public import Papers.arxiv_2402_00921.WidthTwo
import CslibFrontier.Algorithms.WordRAM.ChainCover
import CslibFrontier.Algorithms.WordRAM.Hungarian.Instance
import CslibFrontier.Algorithms.WordRAM.Hungarian.Programs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Computability.WordRAM.Signed.Encoding
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Computability.WordRAM.Turing.ListOutput
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Complexity for Preference Graphs of Width at Most Two (Theorem 11)

Formalizes the Turing-machine polynomial-time complexity of Theorem `th:width-two-MINMAX-MINSUM`
(`arXiv:2402.00921`, Section 4 and Appendix A) by bridging the Word-RAM minimum chain-cover
program (`Cslib.Algorithms.WordRAM.ChainCover.chainLabelsProgram`) and the Word-RAM Hungarian
assignment programs (`Cslib.Algorithms.WordRAM.Hungarian.minCostProgram`, `assignmentProgram`)
to `Turing.MultiTapeTM.ComputableInPolyTime` and `Cslib.Complexity.P`.

## Main definitions

* `Papers.arxiv_2402_00921.isWidthLeTwoBool`: polynomial-time recognizer for DAGs of width at
  most `2` on `Cslib.Complexity.Graph`.
* `Papers.arxiv_2402_00921.MinSumWidthLeTwo`: decision language for `CG Min-Sum Dissatisfaction`
  on preference graphs of width at most `2` (with binary `k` and `d`).
* `Papers.arxiv_2402_00921.chainLabelsOfGraph`: polynomial-time 2-chain partition labels via
  `Cslib.Algorithms.WordRAM.ChainCover.chainLabelsProgram`.
* `Papers.arxiv_2402_00921.widthTwoOptVal`, `widthTwoAssignment`: polynomial-time optimal total
  dissatisfaction and padded Hungarian assignment for width-`≤ 2` preference graphs.

## Main results

* `Papers.arxiv_2402_00921.isWidthLeTwoBool_eq_true_iff`,
  `computableInPolyTime_isWidthLeTwoBool`: exact polynomial-time recognition of width-`≤ 2` DAGs.
* `Papers.arxiv_2402_00921.computableInPolyTime_widthTwoOptVal`,
  `computableInPolyTime_widthTwoAssignment`, `widthTwoOptVal_eq_optDissatisfaction`: exact
  Turing-machine polynomial-time evaluation of optimal dissatisfaction and matching assignment.
* `Papers.arxiv_2402_00921.minSumWidthLeTwo_mem_P` (Theorem `th:width-two-MINMAX-MINSUM`):
  `MinSumWidthLeTwo ∈ Cslib.Complexity.P` for arbitrary binary `k` and `d`.

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921, Section 4 (Theorem 11) and Appendix A (Lemma 19).
-/

public section

namespace Papers.arxiv_2402_00921

open Relation Cslib.Complexity Cslib.WordRAM Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.ChainCover Cslib.Algorithms.WordRAM.Hungarian
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time recognizer for DAGs of width at most `2` -/

/-- Executable test that `G` is a DAG with no 3-element antichain (i.e., width at most `2`). -/
@[expose] def isWidthLeTwoBool (G : Graph) : Bool :=
  isDAGBool G &&
    G.distinctVertices.all fun u =>
      G.distinctVertices.all fun v =>
        G.distinctVertices.all fun w =>
          decide (u = v) || decide (u = w) || decide (v = w) ||
          reachBool G u v || reachBool G v u ||
          reachBool G u w || reachBool G w u ||
          reachBool G v w || reachBool G w v

theorem isWidthLeTwoBool_eq_true_iff (G : Graph) :
    isWidthLeTwoBool G = true ↔
      IsDAG (graphToDigraph G) ∧ width (graphToDigraph G) ≤ 2 := by
  simp only [isWidthLeTwoBool, Bool.and_eq_true, isDAGBool_eq_true_iff, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Graph.mem_distinctVertices, width_le_iff]
  constructor
  · rintro ⟨hdag, hno3⟩
    refine ⟨hdag, fun S hS => ?_⟩
    by_contra hgt
    have h2lt : 2 < S.card := by omega
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp h2lt
    have hanti := isAntichain_iff.mp hS
    have hcases := hno3 u.1 u.2 v.1 v.2 w.1 w.2
    rcases hcases with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · exact huv (Subtype.ext h)
    · exact huw (Subtype.ext h)
    · exact hvw (Subtype.ext h)
    · exact hanti u hu v hv huv ((reachBool_eq_true_iff G u v).mp h)
    · exact hanti v hv u hu huv.symm ((reachBool_eq_true_iff G v u).mp h)
    · exact hanti u hu w hw huw ((reachBool_eq_true_iff G u w).mp h)
    · exact hanti w hw u hu huw.symm ((reachBool_eq_true_iff G w u).mp h)
    · exact hanti v hv w hw hvw ((reachBool_eq_true_iff G v w).mp h)
    · exact hanti w hw v hv hvw.symm ((reachBool_eq_true_iff G w v).mp h)
  · rintro ⟨hdag, hw⟩
    refine ⟨hdag, fun u hu v hv w hwv => ?_⟩
    by_contra h
    push Not at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨huv, huw⟩, hvw⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    let u' : {x // x ∈ G.vertices} := ⟨u, hu⟩
    let v' : {x // x ∈ G.vertices} := ⟨v, hv⟩
    let w' : {x // x ∈ G.vertices} := ⟨w, hwv⟩
    have huv' : u' ≠ v' := fun heq => huv (congrArg Subtype.val heq)
    have huw' : u' ≠ w' := fun heq => huw (congrArg Subtype.val heq)
    have hvw' : v' ≠ w' := fun heq => hvw (congrArg Subtype.val heq)
    let S : Finset {x // x ∈ G.vertices} := {u', v', w'}
    have hanti : IsAntichain (graphToDigraph G) S := by
      rw [isAntichain_iff]
      intro a ha b hb hab hr
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
      have hrb : reachBool G a.1 b.1 = true := (reachBool_eq_true_iff G a b).mpr hr
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact hab rfl
      · exact h1 hrb
      · exact h3 hrb
      · exact h2 hrb
      · exact hab rfl
      · exact h5 hrb
      · exact h4 hrb
      · exact h6 hrb
      · exact hab rfl
    have hcard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hvw']
      · simp [huv', huw']
    have := hw S hanti
    omega

@[fun_prop]
theorem computableInPolyTime_isWidthLeTwoBool :
    ComputableInPolyTime isWidthLeTwoBool encGraph encBool := by
  unfold isWidthLeTwoBool
  have hV := Graph.computableInPolyTime_distinctVertices
  have hG : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ => p.1.1.1)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encGraph := by fun_prop
  have hu : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ => p.1.1.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat := by fun_prop
  have hv : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ => p.1.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat := by fun_prop
  have hw : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ => p.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat := by fun_prop
  have hrb := fun a b (ha : ComputableInPolyTime a _ encNat)
      (hb : ComputableInPolyTime b _ encNat) =>
    computableInPolyTime_reachBool.comp ((hG.prod ha).prod hb)
  have hbody :=
    bool_or' (bool_or' (bool_or' (bool_or' (bool_or' (bool_or' (bool_or' (bool_or'
      (decide_eq' hu hv) (decide_eq' hu hw)) (decide_eq' hv hw))
      (hrb _ _ hu hv)) (hrb _ _ hv hu))
      (hrb _ _ hu hw)) (hrb _ _ hw hu))
      (hrb _ _ hv hw)) (hrb _ _ hw hv)
  exact bool_and' computableInPolyTime_isDAGBool
    (allWithInput hV (allWithInput (hV.comp (fst _ _))
      (allWithInput (hV.comp ((fst _ _).comp (fst _ _))) hbody)))

/-! ### Word-RAM `ChainCover` lift on `Cslib.Complexity.Graph` -/

/-- `PosetInstance` induced by reachability on `G.distinctVertices`. -/
private def posetInstOfGraph (G : Graph) : PosetInstance where
  n := G.distinctVertices.length
  lt := fun p =>
    decide (p.1 ≠ p.2) &&
      reachBool G (G.distinctVertices.getD p.1.val 0) (G.distinctVertices.getD p.2.val 0)

/-- Chain-cover label list `[c₀, …, c_{n - 1}]` for `G.distinctVertices`. -/
def chainLabelsOfGraph (G : Graph) : List ℕ :=
  (posetInstOfGraph G).chainLabelsList

private theorem map_val_finRange_eq_range (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

private theorem flatMap_finRange_eq_range {n : ℕ} {α : Type*} (f : ℕ → List α) :
    (List.finRange n).flatMap (fun i => f i.val) = (List.range n).flatMap f := by
  rw [← map_val_finRange_eq_range n, List.flatMap_map]

private theorem map_finRange_eq_range {n : ℕ} {α : Type*} (f : ℕ → α) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f := by
  rw [← map_val_finRange_eq_range n, List.map_map]; rfl

private def posetEntry (G : Graph) (i j : ℕ) : ℕ :=
  if decide (i ≠ j) &&
      reachBool G (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) then 1 else 0

private def posetRow (G : Graph) (i : ℕ) : List ℕ :=
  (List.range G.distinctVertices.length).map (posetEntry G i)

private theorem computableInPolyTime_map_range {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {cell : α → ℕ → ℕ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hcell : ComputableInPolyTime (fun p : α × ℕ => cell p.1 p.2) (encPair enc encUnary) encNat) :
    ComputableInPolyTime (fun x => (List.range (m x)).map (cell x)) enc (encList encNat) :=
  mapWithInput (unary_range' hm) hcell

private theorem computableInPolyTime_cons_flatMap_range {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {row : α → ℕ → List ℕ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hrow : ComputableInPolyTime (fun p : α × ℕ => row p.1 p.2) (encPair enc encUnary)
      (encList encNat)) :
    ComputableInPolyTime (fun x => m x :: (List.range (m x)).flatMap (row x))
      enc (encList encNat) :=
  (ComputableInPolyTime.cons encNat).comp
    ((unary_to_binary.comp hm).prod (flatMapWithInput (unary_range' hm) hrow))

private theorem posetInstOfGraph_encode_eq (G : Graph) :
    (posetInstOfGraph G).encode =
      G.distinctVertices.length ::
        (List.range G.distinctVertices.length).flatMap (posetRow G) := by
  simp only [PosetInstance.encode, posetInstOfGraph]
  congr 1
  rw [← flatMap_finRange_eq_range]
  congr 1
  funext i
  unfold posetRow posetEntry
  rw [← map_finRange_eq_range]
  refine List.map_congr_left fun j _ => ?_
  simp [Fin.ext_iff]

private theorem computableInPolyTime_posetEntry :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => posetEntry p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) encUnary) encNat := by
  unfold posetEntry
  have hV2 := Graph.computableInPolyTime_distinctVertices.comp'
    ((fst (encPair encGraph encUnary) encUnary).fst')
  have hi := (fst (encPair encGraph encUnary) encUnary).snd'
  have hj := snd (encPair encGraph encUnary) encUnary
  have hui := listGetDWithInput hV2 hi 0
  have huj := listGetDWithInput hV2 hj 0
  have hne : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => decide (p.1.2 ≠ p.2))
      (encPair (encPair encGraph encUnary) encUnary) encBool := by
    have h : (fun p : (Graph × ℕ) × ℕ => decide (p.1.2 ≠ p.2)) =
        fun p => !(decide (p.1.2 = p.2)) := by funext p; simp
    rw [h]; exact bool_not.comp' (decide_eq' hi hj)
  have hrb := computableInPolyTime_reachBool.comp'
    ((((fst (encPair encGraph encUnary) encUnary).fst').prod hui).prod huj)
  exact ite' (bool_and' hne hrb) (const 1) (const 0)

private theorem computableInPolyTime_posetRow :
    ComputableInPolyTime (fun p : Graph × ℕ => posetRow p.1 p.2)
      (encPair encGraph encUnary) (encList encNat) :=
  computableInPolyTime_map_range
    ((length_list encNat).comp' (Graph.computableInPolyTime_distinctVertices.comp'
      (fst encGraph encUnary)))
    computableInPolyTime_posetEntry

private theorem computableInPolyTime_posetInstOfGraph_encode :
    ComputableInPolyTime (fun G : Graph => (posetInstOfGraph G).encode)
      encGraph (encList encNat) := by
  have heq : (fun G : Graph => (posetInstOfGraph G).encode) =
      fun G => G.distinctVertices.length ::
        (List.range G.distinctVertices.length).flatMap (posetRow G) :=
    funext posetInstOfGraph_encode_eq
  rw [heq]
  exact computableInPolyTime_cons_flatMap_range
    ((length_list encNat).comp' Graph.computableInPolyTime_distinctVertices)
    computableInPolyTime_posetRow

private theorem fits_of_le_width {w a : ℕ} (h : a ≤ w) : Fits w a :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) h)

@[fun_prop]
theorem computableInPolyTime_chainLabelsOfGraph :
    ComputableInPolyTime chainLabelsOfGraph encGraph (encList encNat) := by
  have hpbW : PolyBounded (fun G : Graph => (encGraph G).length)
      (fun G => (posetInstOfGraph G).wordBound) :=
    PolyBounded.of_forall_le 34 2 fun G => by
      have hn := G.length_distinctVertices_le
      simp only [PosetInstance.wordBound, posetInstOfGraph]
      nlinarith
  obtain ⟨width, hwidth, hge⟩ := exists_unary_majorant hpbW
  refine Program.ComputesListInTime.turingComputableInPolyTime_of_width
    (p := chainLabelsProgram) (encode := fun _ G => (posetInstOfGraph G).encode)
    (time := fun G _ => chainCoverTime (posetInstOfGraph G).n)
    (allowed := fun G w => Fits w (posetInstOfGraph G).wordBound)
    (f := chainLabelsOfGraph)
    Cslib.WordRAM.checkedOp_polyTime
    (fun G w hw _ => computesListInTime_chainLabels (posetInstOfGraph G) w hw
      ((posetInstOfGraph G).inputFits_encode hw))
    hwidth
    (fun G => fits_of_le_width (hge G))
    (fun G => (posetInstOfGraph G).inputFits_encode (fits_of_le_width (hge G)))
    computableInPolyTime_posetInstOfGraph_encode
    (PolyBounded.of_forall_le 600 3 fun G => by
      set n := G.distinctVertices.length
      set L := (encGraph G).length
      have hn : n ≤ L := G.length_distinctVertices_le
      have hsq : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
      have hsqL : Nat.sqrt n ≤ L := hsq.trans hn
      have h2 : n * n ≤ L * L := Nat.mul_le_mul hn hn
      have h3 : Nat.sqrt n * (n * n) ≤ L * (L * L) := Nat.mul_le_mul hsqL h2
      have h3' : Nat.sqrt n * n ≤ L * L := Nat.mul_le_mul hsqL hn
      have hpow : (L + 1) ^ 3 = L * (L * L) + 3 * (L * L) + 3 * L + 1 := by ring
      simp only [chainCoverTime, posetInstOfGraph]
      rw [hpow]
      nlinarith)
    (PolyBounded.of_forall_le 1 1 fun G => by
      have hn := G.length_distinctVertices_le
      simp only [chainLabelsOfGraph, PosetInstance.chainLabelsList, posetInstOfGraph,
        List.length_map, List.length_finRange, pow_one]
      omega)

private theorem posetInstOfGraph_eq_ofEnum {G : Graph} (hG : IsDAG (graphToDigraph G))
    (instD : @DecidableLT {v // v ∈ G.vertices} hG.toPartialOrder.toLT) :
    posetInstOfGraph G =
      @PosetInstance.ofEnum _ _ hG.toPartialOrder.toLT instD G.vertexEquiv := by
  unfold posetInstOfGraph PosetInstance.ofEnum
  congr 1
  funext ⟨i, j⟩
  dsimp only [enumLtGraph, ltGraph]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← Graph.vertexEquiv_apply,
    reachBool_eq_true_iff]
  have hlt_iff : ∀ a b : {v // v ∈ G.vertices},
      hG.toPartialOrder.lt a b ↔ ReflTransGen (graphToDigraph G).Adj a b ∧ a ≠ b :=
    fun a b => @lt_iff_le_and_ne _ hG.toPartialOrder a b
  rw [hlt_iff]
  constructor
  · rintro ⟨hne, hreach⟩
    exact ⟨hreach, fun heq => hne (G.vertexEquiv.injective heq)⟩
  · rintro ⟨hreach, hne⟩
    exact ⟨fun heq => hne (congrArg G.vertexEquiv heq), hreach⟩

/-- Two-chain coloring extracted from `chainLabelsOfGraph G` on `Fin G.distinctVertices.length`. -/
@[expose] def chainColorOfLabels (labels : List ℕ) (i : ℕ) : Fin 2 :=
  if labels.getD i 0 = labels.getD 0 0 then 0 else 1

private theorem chainColorOfLabels_isChain {G : Graph} (hG : IsDAG (graphToDigraph G))
    (hw : width (graphToDigraph G) ≤ 2) :
    let c : {v // v ∈ G.vertices} → Fin 2 :=
      fun v => chainColorOfLabels (chainLabelsOfGraph G) (G.vertexEquiv.symm v).val
    ∀ i : Fin 2, IsChain (graphToDigraph G) (Finset.univ.filter fun v => c v = i) := by
  classical
  let instPO : PartialOrder {v // v ∈ G.vertices} := hG.toPartialOrder
  let instD : @DecidableLT {v // v ∈ G.vertices} instPO.toLT := Classical.decRel _
  let e := G.vertexEquiv
  have hcorr_raw := @minChainCover_correct _ _ instPO instD e
  have hlabels_raw : chainLabelsOfGraph G =
      (List.finRange G.distinctVertices.length).map fun i =>
        (vget (@minChainCover _ _ instPO.toLT instD e).labels i).val := by
    rw [chainLabelsOfGraph, posetInstOfGraph_eq_ofEnum hG instD,
      @PosetInstance.chainLabelsList_ofEnum _ _ instPO.toLT instD e]
  obtain ⟨out, hout⟩ :
      ∃ out, out = @minChainCover _ _ instPO.toLT instD e :=
    ⟨@minChainCover _ _ instPO.toLT instD e, rfl⟩
  rw [← hout] at hcorr_raw hlabels_raw
  have hgetD : ∀ i : Fin G.distinctVertices.length,
      (chainLabelsOfGraph G).getD i.val 0 = (vget out.labels i).val := by
    intro i
    rw [hlabels_raw, List.getD_eq_getElem _ _ (by simp [i.isLt])]
    simp
  have hnum_le : out.numChains ≤ 2 := by
    have hcard_ac : out.antichain.card ≤ 2 := by
      let A : Finset {v // v ∈ G.vertices} := out.antichain.image e
      have hA_anti : IsAntichain (graphToDigraph G) A := by
        rw [isAntichain_iff]
        intro u hu v hv huv
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
        exact hcorr_raw.2.1 (Set.mem_image_of_mem e (Finset.mem_coe.mpr hi))
          (Set.mem_image_of_mem e (Finset.mem_coe.mpr hj)) huv
      have hcardA : A.card = out.antichain.card :=
        Finset.card_image_of_injective _ e.injective
      rw [← hcardA]
      exact (width_le_iff.mp hw) A hA_anti
    have h1 : out.numChains = out.antichain.card := hcorr_raw.2.2.1
    omega
  intro c i
  rw [isChain_iff]
  intro u hu v hv huv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have hpos : 0 < G.distinctVertices.length := Fin.pos (e.symm u)
  let c0 : Fin G.distinctVertices.length := vget out.labels ⟨0, hpos⟩
  have hget0 : (chainLabelsOfGraph G).getD 0 0 = c0.val := hgetD ⟨0, hpos⟩
  have hc_eq : ∀ x : {v // v ∈ G.vertices},
      c x = if out.label e x = c0 then 0 else 1 := by
    intro x
    simp only [c, e, chainColorOfLabels, hgetD (G.vertexEquiv.symm x), hget0,
      ChainCoverOutput.label, Fin.ext_iff]
  rw [hc_eq u] at hu
  rw [hc_eq v] at hv
  have hlab_eq : out.label e u = out.label e v := by
    fin_cases i
    · split_ifs at hu with h1
      · split_ifs at hv with h2
        · exact h1.trans h2.symm
        · exact absurd hv (by decide)
      · exact absurd hu (by decide)
    · split_ifs at hu with h1
      · exact absurd hu (by decide)
      · split_ifs at hv with h2
        · exact absurd hv (by decide)
        · let S := Finset.univ.image (vget out.labels)
          have hc0S : c0 ∈ S := Finset.mem_image.mpr ⟨⟨0, hpos⟩, Finset.mem_univ _, rfl⟩
          have huS : out.label e u ∈ S := Finset.mem_image.mpr ⟨e.symm u, Finset.mem_univ _, rfl⟩
          have hvS : out.label e v ∈ S := Finset.mem_image.mpr ⟨e.symm v, Finset.mem_univ _, rfl⟩
          by_contra hne_uv
          have hsub : ({c0, out.label e u, out.label e v} :
              Finset (Fin G.distinctVertices.length)) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have h3 : ({c0, out.label e u, out.label e v} :
              Finset (Fin G.distinctVertices.length)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hne_uv]
            · simp [Ne.symm h1, Ne.symm h2]
          have hS2 : S.card ≤ 2 := hnum_le
          have := Finset.card_le_card hsub
          omega
  exact hcorr_raw.1 (out.label e u) rfl hlab_eq.symm huv

/-! ### Word-RAM `Hungarian` lift on the padded width-`≤ 2` bipartite graph -/

/-- Executable bipartite edge indicator matching `widthTwoEdge` on `G.distinctVertices`. -/
@[expose] def w2EdgeBool (G : Graph) (labels : List ℕ) (i j : ℕ) : Bool :=
  let ui := G.distinctVertices.getD i 0
  let uj := G.distinctVertices.getD j 0
  decide (i = j) ||
    (decide (labels.getD i 0 = labels.getD 0 0) &&
     !(decide (labels.getD j 0 = labels.getD 0 0)) &&
     !(reachBool G ui uj) && !(reachBool G uj ui))

/-- Executable edge weight matching `widthTwoWeight` on `G.distinctVertices`. -/
@[expose] def w2WeightNat (G : Graph) (i j : ℕ) : ℕ :=
  let ui := G.distinctVertices.getD i 0
  let uj := G.distinctVertices.getD j 0
  G.distinctVertices.countP fun x => !(reachBool G ui x || reachBool G uj x)

/-- Executable supremum weight `sup_{i, j} w2WeightNat G i j` (bounded by `|V|`). -/
@[expose] def w2SupWeight (G : Graph) : ℕ :=
  let n := G.distinctVertices.length
  ((List.range (n + 1)).find? fun m =>
    (List.range n).all fun i => (List.range n).all fun j =>
      decide (w2WeightNat G i j ≤ m)).getD 0

/-- Padded Hungarian `Instance` for `(G, k, labels)` (with `k' = min |V| k`). -/
private def w2HungInst (p : (Graph × ℕ) × List ℕ) : Instance :=
  let G := p.1.1
  let k' := min G.distinctVertices.length p.1.2
  let n := G.distinctVertices.length
  let Efin : Fin n × Fin n → Bool := fun q => w2EdgeBool G p.2 q.1.val q.2.val
  let wfin : Fin n × Fin n → ℕ := fun q => w2WeightNat G q.1.val q.2.val
  { n := n + (n - k'), cost := paddedKMatchingCost Efin wfin k' }

private theorem w2WeightNat_le_length (G : Graph) (i j : ℕ) :
    w2WeightNat G i j ≤ G.distinctVertices.length :=
  List.countP_le_length

private theorem w2SupWeight_eq_sup (G : Graph) :
    w2SupWeight G =
      Finset.univ.sup (fun q : Fin G.distinctVertices.length × Fin G.distinctVertices.length =>
        w2WeightNat G q.1.val q.2.val) := by
  let n := G.distinctVertices.length
  let S := Finset.univ.sup (fun q : Fin n × Fin n => w2WeightNat G q.1.val q.2.val)
  let P : ℕ → Bool := fun m =>
    (List.range n).all fun i => (List.range n).all fun j => decide (w2WeightNat G i j ≤ m)
  have hP_iff : ∀ m, P m = true ↔ S ≤ m := by
    intro m
    simp only [P, List.all_eq_true, List.mem_range, decide_eq_true_eq, S, Finset.sup_le_iff,
      Finset.mem_univ, forall_const, Prod.forall]
    constructor
    · intro h i j; exact h i.val i.isLt j.val j.isLt
    · intro h i hi j hj; exact h ⟨i, hi⟩ ⟨j, hj⟩
  have hS_le : S ≤ n := Finset.sup_le fun q _ => w2WeightNat_le_length G q.1.val q.2.val
  have hS_mem : S ∈ List.range (n + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hS_le)
  unfold w2SupWeight
  change ((List.range (n + 1)).find? P).getD 0 = S
  cases hfind : (List.range (n + 1)).find? P with
  | none =>
    have hf := (List.find?_eq_none.mp hfind) S hS_mem
    exact absurd ((hP_iff S).mpr le_rfl) hf
  | some m =>
    rw [Option.getD_some]
    have hmP : P m = true := List.find?_some hfind
    have hS_le_m : S ≤ m := (hP_iff m).mp hmP
    have hm_le_S : m ≤ S := by
      by_contra hgt
      have hidx : S < (List.range (n + 1)).length := by simp; omega
      have hget : (List.range (n + 1))[S]'hidx = S := List.getElem_range hidx
      obtain ⟨_, k, hk, hkm, hprev⟩ := List.find?_eq_some_iff_getElem.mp hfind
      have hkeq : k = m := by simpa using hkm
      subst hkeq
      have hfalse := hprev S (by omega)
      rw [hget] at hfalse
      exact absurd ((hP_iff S).mpr le_rfl) (by simpa using hfalse)
    exact le_antisymm hm_le_S hS_le_m

private def w2CellWord (G : Graph) (labels : List ℕ) (i j : ℕ) : ℕ :=
  let n := G.distinctVertices.length
  let B := 1 + n * (w2SupWeight G + 1)
  2 * (if i < n then
         if j < n then
           if w2EdgeBool G labels i j then w2WeightNat G i j else B
         else 0
       else if j < n then 0 else B)

private theorem w2HungInst_encode_eq (p : (Graph × ℕ) × List ℕ) :
    let G := p.1.1
    let n := G.distinctVertices.length
    let k' := min n p.1.2
    let m := n + (n - k')
    (w2HungInst p).encode =
      m :: (List.range m).flatMap fun i =>
        (List.range m).map fun j => w2CellWord G p.2 i j := by
  dsimp only
  simp only [Instance.encode, w2HungInst]
  congr 1
  rw [← flatMap_finRange_eq_range]
  congr 1
  funext i
  rw [← map_finRange_eq_range]
  congr 1
  funext j
  rw [paddedKMatchingCost_apply, kMatchingBigM_eq, ← w2SupWeight_eq_sup]
  have henc_nat : ∀ a : ℕ, Signed.encode (a : ℤ) = 2 * a := fun a => by
    simp [Signed.encode]
  unfold w2CellWord
  dsimp only
  split_ifs
  · exact henc_nat _
  · exact henc_nat (1 + p.1.1.distinctVertices.length * (w2SupWeight p.1.1 + 1))
  · exact henc_nat 0
  · exact henc_nat 0
  · exact henc_nat (1 + p.1.1.distinctVertices.length * (w2SupWeight p.1.1 + 1))

private theorem computableInPolyTime_w2WeightNat :
    ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => w2WeightNat q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary := by
  unfold w2WeightNat
  have hV : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices)
      (encPair (encPair encGraph encUnary) encUnary) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp ((fst _ _).comp (fst _ _))
  have hui : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.1.2 0)
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    listGetDWithInput hV ((snd _ _).comp (fst _ _)) 0
  have huj : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.2 0)
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    listGetDWithInput hV (snd _ _) 0
  have hG : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.1.1)
      (encPair (encPair (encPair encGraph encUnary) encUnary) encNat) encGraph := by fun_prop
  have hr1 := computableInPolyTime_reachBool.comp
    ((hG.prod (hui.comp (fst _ _))).prod (snd _ _))
  have hr2 := computableInPolyTime_reachBool.comp
    ((hG.prod (huj.comp (fst _ _))).prod (snd _ _))
  exact countPWithInput hV (bool_not.comp (bool_or' hr1 hr2))

private theorem computableInPolyTime_w2SupWeight :
    ComputableInPolyTime w2SupWeight encGraph encUnary := by
  unfold w2SupWeight
  have hlen : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have hrng : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) := unary_range' hlen
  have hrng1 : ComputableInPolyTime (fun G : Graph => List.range (G.distinctVertices.length + 1))
      encGraph (encList encUnary) := unary_range' (unary_add' hlen (const 1))
  have hw : ComputableInPolyTime
      (fun r : ((Graph × ℕ) × ℕ) × ℕ => w2WeightNat r.1.1.1 r.1.2 r.2)
      (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary :=
    computableInPolyTime_w2WeightNat.comp
      ((((fst _ _).comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _))).prod (snd _ _))
  have hm : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.1.2)
      (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary := by fun_prop
  have hinner : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        (List.range q.1.1.distinctVertices.length).all fun j =>
          decide (w2WeightNat q.1.1 q.2 j ≤ q.1.2))
      (encPair (encPair encGraph encUnary) encUnary) encBool :=
    allWithInput (hrng.comp ((fst encGraph encUnary).comp (fst _ _))) (unary_le' hw hm)
  have htest : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (List.range p.1.distinctVertices.length).all fun i =>
          (List.range p.1.distinctVertices.length).all fun j =>
            decide (w2WeightNat p.1 i j ≤ p.2))
      (encPair encGraph encUnary) encBool :=
    allWithInput (hrng.comp (fst encGraph encUnary)) hinner
  exact optionGetDWithInput (findWithInput hrng1 htest) (const 0)

private theorem computableInPolyTime_w2Cell_comb {α : Type} {enc : α ↪ List Bool}
    {i j n w B : α → ℕ} {e : α → Bool}
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hB : ComputableInPolyTime B enc encUnary) (he : ComputableInPolyTime e enc encBool) :
    ComputableInPolyTime
      (fun x => 2 * (if i x < n x then
                       if j x < n x then
                         if e x then w x else B x
                       else 0
                     else if j x < n x then 0 else B x))
      enc encNat := by
  have hlti := unary_lt' hi hn
  have hltj := unary_lt' hj hn
  have h1 := ite' he hw hB
  have h2 := ite_decide hltj h1 (const 0)
  have h3 := ite_decide hltj (const 0) hB
  have h4 := ite_decide hlti h2 h3
  exact unary_to_binary.comp' (unary_mul' (const 2) h4)

private theorem computableInPolyTime_w2Edge_comb {α : Type} {enc : α ↪ List Bool}
    {G : α → Graph} {labels : α → List ℕ} {i j : α → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hlab : ComputableInPolyTime labels enc (encList encNat))
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => w2EdgeBool (G x) (labels x) (i x) (j x)) enc encBool := by
  unfold w2EdgeBool
  have hV := Graph.computableInPolyTime_distinctVertices.comp' hG
  have hui := listGetDWithInput hV hi 0
  have huj := listGetDWithInput hV hj 0
  have hli := listGetDWithInput hlab hi 0
  have hlj := listGetDWithInput hlab hj 0
  have hl0 := listGetDWithInput hlab (const 0) 0
  have hr1 := computableInPolyTime_reachBool.comp' ((hG.prod hui).prod huj)
  have hr2 := computableInPolyTime_reachBool.comp' ((hG.prod huj).prod hui)
  exact bool_or' (decide_eq' hi hj)
    (bool_and' (bool_and' (bool_and' (decide_eq' hli hl0) (bool_not.comp' (decide_eq' hlj hl0)))
      (bool_not.comp' hr1)) (bool_not.comp' hr2))

private theorem computableInPolyTime_w2CellWord :
    ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ => w2CellWord q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary) encNat := by
  unfold w2CellWord
  have hGq := ((fst (encPair (encPair encGraph (encList encNat)) encUnary) encUnary).fst').fst'
  have hlabq := ((fst (encPair (encPair encGraph (encList encNat)) encUnary) encUnary).fst').snd'
  have hiq := (fst (encPair (encPair encGraph (encList encNat)) encUnary) encUnary).snd'
  have hjq := snd (encPair (encPair encGraph (encList encNat)) encUnary) encUnary
  have hnq := (length_list encNat).comp' (Graph.computableInPolyTime_distinctVertices.comp' hGq)
  have hBq := unary_add' (const 1)
    (unary_mul' hnq (unary_add' (computableInPolyTime_w2SupWeight.comp' hGq) (const 1)))
  have hWt := computableInPolyTime_w2WeightNat.comp' ((hGq.prod hiq).prod hjq)
  have hEdge := computableInPolyTime_w2Edge_comb hGq hlabq hiq hjq
  exact computableInPolyTime_w2Cell_comb hiq hjq hnq hWt hBq hEdge

private theorem computableInPolyTime_cons_flatMap_map_range {α : Type} {encA : α ↪ List Bool}
    {cell : α → ℕ → ℕ → ℕ}
    (hcell : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => cell q.1.1 q.1.2 q.2)
      (encPair (encPair encA encUnary) encUnary) encNat) :
    ComputableInPolyTime
      (fun x : α × ℕ =>
        x.2 :: (List.range x.2).flatMap fun i => (List.range x.2).map (cell x.1 i))
      (encPair encA encUnary) (encList encNat) := by
  have hproj : ComputableInPolyTime (fun q : ((α × ℕ) × ℕ) × ℕ => ((q.1.1.1, q.1.2), q.2))
      (encPair (encPair (encPair encA encUnary) encUnary) encUnary)
      (encPair (encPair encA encUnary) encUnary) :=
    ((((fst _ _).fst').fst').prod ((fst _ _).snd')).prod (snd _ _)
  have hrow : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => (List.range p.1.2).map (cell p.1.1 p.2))
      (encPair (encPair encA encUnary) encUnary) (encList encNat) :=
    computableInPolyTime_map_range
      ((fst (encPair encA encUnary) encUnary).snd')
      (hcell.comp' hproj)
  exact computableInPolyTime_cons_flatMap_range (snd encA encUnary) hrow

private theorem computableInPolyTime_w2HungInst_encode :
    ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => (w2HungInst p).encode)
      (encPair (encPair encGraph encNat) (encList encNat)) (encList encNat) := by
  have heq : (fun p : (Graph × ℕ) × List ℕ => (w2HungInst p).encode) =
      fun p =>
        (fun x : (Graph × List ℕ) × ℕ =>
          x.2 :: (List.range x.2).flatMap fun i =>
            (List.range x.2).map (w2CellWord x.1.1 x.1.2 i))
          ((p.1.1, p.2), p.1.1.distinctVertices.length +
            (p.1.1.distinctVertices.length - min p.1.1.distinctVertices.length p.1.2)) :=
    funext w2HungInst_encode_eq
  rw [heq]
  have hG := (fst (encPair encGraph encNat) (encList encNat)).fst'
  have hk := (fst (encPair encGraph encNat) (encList encNat)).snd'
  have hlab := snd (encPair encGraph encNat) (encList encNat)
  have hn := (length_list encNat).comp' (Graph.computableInPolyTime_distinctVertices.comp' hG)
  have hm := unary_add' hn (unary_sub' hn (binary_min_unary' hn hk))
  have hmat := computableInPolyTime_cons_flatMap_map_range
    (α := Graph × List ℕ) (encA := encPair encGraph (encList encNat))
    (cell := fun gl i j => w2CellWord gl.1 gl.2 i j)
    computableInPolyTime_w2CellWord
  exact hmat.comp ((hG.prod hlab).prod hm)

private theorem w2HungInst_maxMag_le (p : (Graph × ℕ) × List ℕ) :
    (w2HungInst p).maxMag ≤
      1 + p.1.1.distinctVertices.length * (p.1.1.distinctVertices.length + 1) := by
  let G := p.1.1
  let n := G.distinctVertices.length
  let k' := min n p.1.2
  let Efin : Fin n × Fin n → Bool := fun q => w2EdgeBool G p.2 q.1.val q.2.val
  let wfin : Fin n × Fin n → ℕ := fun q => w2WeightNat G q.1.val q.2.val
  have hsup : Finset.univ.sup wfin ≤ n :=
    Finset.sup_le fun q _ => w2WeightNat_le_length G q.1.val q.2.val
  have hB : kMatchingBigM wfin ≤ 1 + n * (n + 1) := by
    rw [kMatchingBigM_eq]
    have := Nat.mul_le_mul_left n (Nat.add_le_add_right hsup 1)
    omega
  change Finset.univ.sup (fun q : Fin (n + (n - k')) × Fin (n + (n - k')) =>
    (paddedKMatchingCost Efin wfin k' q).natAbs) ≤ 1 + n * (n + 1)
  refine Finset.sup_le fun q _ => ?_
  rw [paddedKMatchingCost_apply]
  split_ifs
  · have h1 := w2WeightNat_le_length G q.1.val q.2.val
    simp only [wfin, Int.natAbs_natCast]
    nlinarith
  · simp only [Int.natAbs_natCast]; exact hB
  · simp
  · simp
  · simp only [Int.natAbs_natCast]; exact hB

private theorem exists_w2HungWidth :
    ∃ width : (Graph × ℕ) × List ℕ → ℕ,
      ComputableInPolyTime width (encPair (encPair encGraph encNat) (encList encNat)) encUnary ∧
      ∀ p, Fits (width p) (w2HungInst p).wordBound := by
  have hpb : PolyBounded
      (fun p : (Graph × ℕ) × List ℕ =>
        (encPair (encPair encGraph encNat) (encList encNat) p).length)
      (fun p => (w2HungInst p).wordBound) :=
    PolyBounded.of_forall_le 40 3 fun p => by
      have hn1 : p.1.1.distinctVertices.length ≤ (encGraph p.1.1).length :=
        p.1.1.length_distinctVertices_le
      have hn2 : (encGraph p.1.1).length ≤
          (encPair (encPair encGraph encNat) (encList encNat) p).length := by enc_len
      set L := (encPair (encPair encGraph encNat) (encList encNat) p).length
      set m := (w2HungInst p).n
      have hnL : p.1.1.distinctVertices.length ≤ L := hn1.trans hn2
      have hmn : m ≤ 2 * p.1.1.distinctVertices.length := by
        simp only [m, w2HungInst]; omega
      have hmL : m ≤ 2 * L := by omega
      have hmag : (w2HungInst p).maxMag ≤ 1 + L * (L + 1) :=
        (w2HungInst_maxMag_le p).trans (by nlinarith)
      have hprod : (m + 1) * (w2HungInst p).maxMag ≤ (2 * L + 1) * (1 + L * (L + 1)) :=
        Nat.mul_le_mul (by omega) hmag
      have hm2 : m * m ≤ 4 * (L * L) := by nlinarith
      have hpow : (L + 1) ^ 3 = L * (L * L) + 3 * (L * L) + 3 * L + 1 := by ring
      have hprod' :
          (2 * L + 1) * (1 + L * (L + 1)) = 2 * (L * (L * L)) + 3 * (L * L) + 3 * L + 1 := by
        ring
      simp only [Instance.wordBound]
      rw [hpow]
      nlinarith
  obtain ⟨width, hwidth, hge⟩ := exists_unary_majorant hpb
  exact ⟨width, hwidth, fun p => fits_of_le_width (hge p)⟩

private theorem hungarianTime_w2_polyBounded :
    PolyBounded
      (fun p : (Graph × ℕ) × List ℕ =>
        (encPair (encPair encGraph encNat) (encList encNat) p).length)
      (fun p => hungarianTime (w2HungInst p).n) :=
  PolyBounded.of_forall_le 1300 3 fun p => by
    have hn1 := p.1.1.length_distinctVertices_le
    have hn2 : (encGraph p.1.1).length ≤
        (encPair (encPair encGraph encNat) (encList encNat) p).length := by enc_len
    set L := (encPair (encPair encGraph encNat) (encList encNat) p).length
    set m := (w2HungInst p).n
    have hmn : m ≤ 2 * p.1.1.distinctVertices.length := by
      simp only [m, w2HungInst]; omega
    have hL : m ≤ 2 * L := by omega
    have h2 : m ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left hL 2
    have h3 : m ^ 3 ≤ (2 * L) ^ 3 := Nat.pow_le_pow_left hL 3
    have hp2 : (2 * L) ^ 2 = 4 * (L * L) := by ring
    have hp3 : (2 * L) ^ 3 = 8 * (L * (L * L)) := by ring
    have hpow : (L + 1) ^ 3 = L * (L * L) + 3 * (L * L) + 3 * L + 1 := by ring
    simp only [hungarianTime]
    rw [hpow]
    omega

private theorem computableInPolyTime_w2Hung_encodedMinCost :
    ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => (w2HungInst p).encodedMinCost)
      (encPair (encPair encGraph encNat) (encList encNat)) encNat := by
  obtain ⟨width, hwidth, hfit⟩ := exists_w2HungWidth
  exact Program.ComputesInTime.turingComputableInPolyTime_of_width
    (p := minCostProgram) (encode := fun _ p => (w2HungInst p).encode)
    (time := fun p _ => hungarianTime (w2HungInst p).n)
    (allowed := fun p w => Fits w (w2HungInst p).wordBound)
    (f := fun p => (w2HungInst p).encodedMinCost)
    Cslib.WordRAM.checkedOp_polyTime
    (fun p w hw _ => computesInTime_minCost (w2HungInst p) w hw
      ((w2HungInst p).inputFits_encode hw))
    hwidth hfit (fun p => (w2HungInst p).inputFits_encode (hfit p))
    computableInPolyTime_w2HungInst_encode
    hungarianTime_w2_polyBounded

/-- Constructive polynomial-time optimal dissatisfaction for width-`≤ 2` preference graphs on
`Cslib.Complexity.Graph` (for arbitrary binary `k`). -/
def widthTwoOptVal (G : Graph) (k : ℕ) : ℕ :=
  if k < G.distinctVertices.length then
    (w2HungInst ((G, k), chainLabelsOfGraph G)).encodedMinCost >>> 1
  else
    lowerBoundVal G k

/-- Constructive polynomial-time padded Hungarian assignment list for width-`≤ 2` preference graphs
(via `Cslib.Algorithms.WordRAM.Hungarian.assignmentProgram`). -/
def widthTwoAssignment (G : Graph) (k : ℕ) : List ℕ :=
  (w2HungInst ((G, k), chainLabelsOfGraph G)).assignment

@[fun_prop]
theorem computableInPolyTime_widthTwoOptVal :
    ComputableInPolyTime (fun p : Graph × ℕ => widthTwoOptVal p.1 p.2)
      (encPair encGraph encNat) encNat := by
  unfold widthTwoOptVal
  have hlen : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices.length)
      (encPair encGraph encNat) encNat :=
    unary_to_binary.comp ((length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp (fst _ _)))
  have hcond := binary_lt' (snd encGraph encNat) hlen
  have harg : ComputableInPolyTime
      (fun p : Graph × ℕ => ((p.1, p.2), chainLabelsOfGraph p.1))
      (encPair encGraph encNat) (encPair (encPair encGraph encNat) (encList encNat)) :=
    id'.prod (computableInPolyTime_chainLabelsOfGraph.comp (fst _ _))
  have hmin := binary_shiftRight' (computableInPolyTime_w2Hung_encodedMinCost.comp harg) (const 1)
  exact ite_decide hcond hmin computableInPolyTime_lowerBoundVal

@[fun_prop]
theorem computableInPolyTime_widthTwoAssignment :
    ComputableInPolyTime (fun p : Graph × ℕ => widthTwoAssignment p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  obtain ⟨width, hwidth, hfit⟩ := exists_w2HungWidth
  have hass : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => (w2HungInst p).assignment)
      (encPair (encPair encGraph encNat) (encList encNat)) (encList encNat) :=
    Program.ComputesListInTime.turingComputableInPolyTime_of_width
      (p := assignmentProgram) (encode := fun _ p => (w2HungInst p).encode)
      (time := fun p _ => hungarianTime (w2HungInst p).n)
      (allowed := fun p w => Fits w (w2HungInst p).wordBound)
      (f := fun p => (w2HungInst p).assignment)
      Cslib.WordRAM.checkedOp_polyTime
      (fun p w hw _ => computesListInTime_assignment (w2HungInst p) w hw
        ((w2HungInst p).inputFits_encode hw))
      hwidth hfit (fun p => (w2HungInst p).inputFits_encode (hfit p))
      computableInPolyTime_w2HungInst_encode
      hungarianTime_w2_polyBounded
      (PolyBounded.of_forall_le 2 1 fun p => by
        have hn1 := p.1.1.length_distinctVertices_le
        have hn2 : (encGraph p.1.1).length ≤
            (encPair (encPair encGraph encNat) (encList encNat) p).length := by enc_len
        rw [Instance.length_assignment, pow_one]
        simp only [w2HungInst]; omega)
  have harg : ComputableInPolyTime
      (fun p : Graph × ℕ => ((p.1, p.2), chainLabelsOfGraph p.1))
      (encPair encGraph encNat) (encPair (encPair encGraph encNat) (encList encNat)) :=
    id'.prod (computableInPolyTime_chainLabelsOfGraph.comp (fst _ _))
  exact hass.comp harg

/-! ### Exact correctness of `widthTwoOptVal` and Theorem 11 in `Cslib.Complexity.P` -/

theorem widthTwoOptVal_eq_optDissatisfaction (G : Graph) (k : ℕ)
    (hG : IsDAG (graphToDigraph G)) (hw : width (graphToDigraph G) ≤ 2) :
    widthTwoOptVal G k = optDissatisfaction (Fin k) (graphToDigraph G) := by
  classical
  let eV := G.vertexEquiv
  let n := G.distinctVertices.length
  have hcardV : Fintype.card {v // v ∈ G.vertices} = n := by
    simpa [Fintype.card_fin] using (Fintype.card_congr eV).symm
  unfold widthTwoOptVal
  by_cases hlt : k < n
  · have hlt' : Fintype.card (Fin k) < Fintype.card {v // v ∈ G.vertices} := by
      rw [Fintype.card_fin, hcardV]; exact hlt
    rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
    let labels := chainLabelsOfGraph G
    let c : {v // v ∈ G.vertices} → Fin 2 := fun v => chainColorOfLabels labels (eV.symm v).val
    have hc : ∀ i : Fin 2,
        IsChain (graphToDigraph G) (Finset.univ.filter fun v => c v = i) :=
      chainColorOfLabels_isChain hG hw
    let Efin : Fin n × Fin n → Bool := fun q => w2EdgeBool G labels q.1.val q.2.val
    let wfin : Fin n × Fin n → ℕ := fun q => w2WeightNat G q.1.val q.2.val
    have hEeq : ∀ q : Fin n × Fin n,
        Efin q = widthTwoEdge (graphToDigraph G) c (eV q.1, eV q.2) := by
      intro ⟨i, j⟩
      rw [Bool.eq_iff_iff, widthTwoEdge_eq_true_iff]
      simp only [Efin, w2EdgeBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ← Graph.vertexEquiv_apply,
        reachBool_eq_true_iff, c, chainColorOfLabels, Equiv.symm_apply_apply]
      constructor
      · rintro (hij | ⟨⟨⟨hi, hj⟩, h1⟩, h2⟩)
        · exact Or.inl (congrArg eV (Fin.ext hij))
        · exact Or.inr ⟨by simp only [hi, ↓reduceIte], by simp only [hj, ↓reduceIte], h1, h2⟩
      · rintro (heq | ⟨hc1, hc2, h1, h2⟩)
        · exact Or.inl (congrArg Fin.val (eV.injective heq))
        · have hi : labels.getD i.val 0 = labels.getD 0 0 := by
            by_contra hne; simp only [hne, ↓reduceIte] at hc1; exact absurd hc1 (by decide)
          have hj : labels.getD j.val 0 ≠ labels.getD 0 0 := by
            intro heq0; simp only [heq0, ↓reduceIte] at hc2; exact absurd hc2 (by decide)
          exact Or.inr ⟨⟨⟨hi, hj⟩, h1⟩, h2⟩
    have hweq : ∀ q : Fin n × Fin n,
        wfin q = widthTwoWeight (graphToDigraph G) (eV q.1, eV q.2) := by
      intro ⟨i, j⟩
      rw [widthTwoWeight_eq]
      simp only [wfin, w2WeightNat, ← Graph.vertexEquiv_apply]
      have hcnt : (G.distinctVertices.countP fun x =>
            !(reachBool G (eV i).1 x || reachBool G (eV j).1 x)) =
          (Finset.univ.filter fun x : {v // v ∈ G.vertices} =>
            ¬ (ReflTransGen (graphToDigraph G).Adj (eV i) x ∨
               ReflTransGen (graphToDigraph G).Adj (eV j) x)).card := by
        rw [List.countP_eq_length_filter]
        have hnd : (G.distinctVertices.filter fun x =>
            !(reachBool G (eV i).1 x || reachBool G (eV j).1 x)).Nodup :=
          G.nodup_distinctVertices.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        symm
        refine Finset.card_nbij (fun x : {v // v ∈ G.vertices} => x.1)
          (fun x hx => ?_) (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hx
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter]
          refine ⟨Graph.mem_distinctVertices.mpr x.2, ?_⟩
          rw [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff]
          exact ⟨fun h1 => hx.2 (Or.inl ((reachBool_eq_true_iff G (eV i) x).mp h1)),
            fun h2 => hx.2 (Or.inr ((reachBool_eq_true_iff G (eV j) x).mp h2))⟩
        · rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hw
          refine ⟨⟨w, Graph.mem_distinctVertices.mp hw.1⟩, Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), rfl⟩
          have hw2 := hw.2
          rw [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff] at hw2
          rintro (h1 | h2)
          · exact hw2.1 ((reachBool_eq_true_iff G (eV i) ⟨w,
              Graph.mem_distinctVertices.mp hw.1⟩).mpr h1)
          · exact hw2.2 ((reachBool_eq_true_iff G (eV j) ⟨w,
              Graph.mem_distinctVertices.mp hw.1⟩).mpr h2)
      rw [hcnt]
      have hcompl : (Finset.univ.filter fun x : {v // v ∈ G.vertices} =>
            ¬ (ReflTransGen (graphToDigraph G).Adj (eV i) x ∨
               ReflTransGen (graphToDigraph G).Adj (eV j) x)) =
          Finset.univ \ (succClosed (graphToDigraph G) (eV i) ∪
            succClosed (graphToDigraph G) (eV j)) := by
        ext x; simp [mem_succClosed]
      rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hPM : ∃ M₀, IsPerfectMatching Efin M₀ := by
      refine ⟨Finset.univ.image fun i => (i, i), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_image.mp hq with ⟨i, -, rfl⟩
        rw [hEeq]; exact (widthTwoEdge_eq_true_iff _ _ _).mpr (Or.inl rfl)
      · intro u v₁ v₂ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨a, -, ha⟩
        rcases Finset.mem_image.mp h2 with ⟨b, -, hb⟩
        have h1' : u = a ∧ v₁ = a := by simpa [Prod.ext_iff] using ha.symm
        have h2' : u = b ∧ v₂ = b := by simpa [Prod.ext_iff] using hb.symm
        rw [h1'.2, h2'.2, ← h1'.1, h2'.1]
      · intro u₁ u₂ v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨a, -, ha⟩
        rcases Finset.mem_image.mp h2 with ⟨b, -, hb⟩
        have h1' : u₁ = a ∧ v = a := by simpa [Prod.ext_iff] using ha.symm
        have h2' : u₂ = b ∧ v = b := by simpa [Prod.ext_iff] using hb.symm
        rw [h1'.1, h2'.1, ← h1'.2, h2'.2]
      · ext u; simp [matchedLeft]
      · ext v; simp [matchedRight]
    have hmin_eq : min n k = k := min_eq_right hlt.le
    have hinst_eq : w2HungInst ((G, k), labels) =
        { n := n + (n - k), cost := paddedKMatchingCost Efin wfin k } := by
      dsimp only [w2HungInst]
      generalize hk' : min G.distinctVertices.length k = k'
      have hk'e : k' = k := hk'.symm.trans hmin_eq
      subst hk'e
      rfl
    have hlhs : (w2HungInst ((G, k), labels)).encodedMinCost >>> 1 =
        matchingCost wfin (minWeightKMatching Efin wfin k) := by
      rw [hinst_eq, Nat.shiftRight_eq_div_pow, pow_one, Instance.encodedMinCost,
        Signed.encode_div_two]
      have hcost : matchingCost (paddedKMatchingCost Efin wfin k)
          (hungarian (paddedKMatchingCost Efin wfin k)).matching =
          ((matchingCost wfin (minWeightKMatching Efin wfin k) : ℕ) : ℤ) :=
        matchingCost_hungarian_paddedKMatchingCost Efin wfin hPM hlt.le
      rw [hcost, Int.natAbs_natCast]
    rw [hlhs]
    have hminK := isMinWeightKMatching_iff.mp (isMinWeightKMatching_minWeightKMatching Efin wfin hPM
      hlt.le)
    have hminK_match := isKMatching_iff.mp hminK.1
    let fE : Fin n × Fin n ≃ {v // v ∈ G.vertices} × {v // v ∈ G.vertices} :=
      Equiv.prodCongr eV eV
    let M := (minWeightKMatching Efin wfin k).image fE
    have hM : IsKMatching (widthTwoEdge (graphToDigraph G) c) k M := by
      rw [isKMatching_iff]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        change widthTwoEdge (graphToDigraph G) c (eV q.1, eV q.2) = true
        rw [← hEeq q]; exact hminK_match.1.1 q hq
      · intro u v₁ v₂ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨⟨a₁, b₁⟩, hq1, he1⟩
        rcases Finset.mem_image.mp h2 with ⟨⟨a₂, b₂⟩, hq2, he2⟩
        have ha : a₁ = a₂ := eV.injective ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
        subst ha
        have hb : b₁ = b₂ := hminK_match.1.2.1 a₁ b₁ b₂ hq1 hq2
        rw [← (Prod.mk.inj he1).2, ← (Prod.mk.inj he2).2, hb]
      · intro u₁ u₂ v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨⟨a₁, b₁⟩, hq1, he1⟩
        rcases Finset.mem_image.mp h2 with ⟨⟨a₂, b₂⟩, hq2, he2⟩
        have hb : b₁ = b₂ := eV.injective ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm)
        subst hb
        have ha : a₁ = a₂ := hminK_match.1.2.2 a₁ a₂ b₁ hq1 hq2
        rw [← (Prod.mk.inj he1).1, ← (Prod.mk.inj he2).1, ha]
      · rw [Finset.card_image_of_injective _ fE.injective, hminK_match.2]
    have hM' := isKMatching_iff.mp hM
    have hM_cost : matchingCost (widthTwoWeight (graphToDigraph G)) M =
        matchingCost wfin (minWeightKMatching Efin wfin k) := by
      rw [matchingCost, matchingCost, Finset.sum_image (fun _ _ _ _ h => fE.injective h)]
      exact Finset.sum_congr rfl fun q _ => (hweq q).symm
    let πM : Allocation {v // v ∈ G.vertices} (Fin k) :=
      allocationOfWidthTwoMatching (graphToDigraph G) c hM'.1 (M.equivFinOfCardEq hM'.2).symm
    have hπM_opt : IsOptimal (graphToDigraph G) πM := by
      rw [isOptimal_iff]
      obtain ⟨π', hπ'_opt, hπ'_all⟩ :=
        exists_optimal_nonempty_antichains (K := Fin k) (graphToDigraph G) hG hlt'
      obtain ⟨M', hM'match_raw, hM'cost⟩ :=
        exists_kMatching_of_nonempty_antichains hc hw π'
          (fun i => (hπ'_all i).2) (fun i => (hπ'_all i).1)
      have hM'match := isKMatching_iff.mp hM'match_raw
      let M'fin := M'.image fE.symm
      have hM'fin : IsKMatching Efin k M'fin := by
        rw [isKMatching_iff]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro q hq
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          rw [hEeq]
          simpa [fE] using hM'match.1.1 p hp
        · intro u v₁ v₂ h1 h2
          rcases Finset.mem_image.mp h1 with ⟨⟨a₁, b₁⟩, hp1, he1⟩
          rcases Finset.mem_image.mp h2 with ⟨⟨a₂, b₂⟩, hp2, he2⟩
          have ha : a₁ = a₂ :=
            eV.symm.injective ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
          subst ha
          have hb : b₁ = b₂ := hM'match.1.2.1 a₁ b₁ b₂ hp1 hp2
          rw [← (Prod.mk.inj he1).2, ← (Prod.mk.inj he2).2, hb]
        · intro u₁ u₂ v h1 h2
          rcases Finset.mem_image.mp h1 with ⟨⟨a₁, b₁⟩, hp1, he1⟩
          rcases Finset.mem_image.mp h2 with ⟨⟨a₂, b₂⟩, hp2, he2⟩
          have hb : b₁ = b₂ :=
            eV.symm.injective ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm)
          subst hb
          have ha : a₁ = a₂ := hM'match.1.2.2 a₁ a₂ b₁ hp1 hp2
          rw [← (Prod.mk.inj he1).1, ← (Prod.mk.inj he2).1, ha]
        · rw [Finset.card_image_of_injective _ fE.symm.injective]
          simpa [Fintype.card_fin] using hM'match.2
      have hM'fin_cost : matchingCost wfin M'fin =
          matchingCost (widthTwoWeight (graphToDigraph G)) M' := by
        rw [matchingCost, matchingCost, Finset.sum_image (fun _ _ _ _ h => fE.symm.injective h)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hweq]; simp [fE]
      intro π
      calc
        totalDissatisfaction (graphToDigraph G) πM
            = matchingCost (widthTwoWeight (graphToDigraph G)) M :=
              totalDissatisfaction_allocationOfWidthTwoMatching _ c hM'.1 _
        _ = matchingCost wfin (minWeightKMatching Efin wfin k) := hM_cost
        _ ≤ matchingCost wfin M'fin := hminK.2 M'fin hM'fin
        _ = matchingCost (widthTwoWeight (graphToDigraph G)) M' := hM'fin_cost
        _ = totalDissatisfaction (graphToDigraph G) π' := hM'cost
        _ ≤ totalDissatisfaction (graphToDigraph G) π := (isOptimal_iff.mp hπ'_opt) π
    rw [← hπM_opt.totalDissatisfaction_eq,
      totalDissatisfaction_allocationOfWidthTwoMatching _ c hM'.1 _, hM_cost]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hlt, lowerBoundVal_eq]
    have hle : Fintype.card {v // v ∈ G.vertices} ≤ Fintype.card (Fin k) := by
      rw [Fintype.card_fin, hcardV]; omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
    exact (canonical_isGood_of_embedding (graphToDigraph G) f).optDissatisfaction_eq_lowerBound.symm

/-- Decision language for `CG Min-Sum Dissatisfaction` restricted to preference graphs of width
at most `2` (Theorem `th:width-two-MINMAX-MINSUM`). -/
def MinSumWidthLeTwo : Set ((Graph × ℕ) × ℕ) :=
  {x | IsDAG (graphToDigraph x.1.1) ∧ width (graphToDigraph x.1.1) ≤ 2 ∧ x ∈ MinSumLang}

/-- **Theorem `th:width-two-MINMAX-MINSUM` (`P` membership)**: `CG Min-Sum Dissatisfaction` on
preference graphs of width at most `2` belongs to `Cslib.Complexity.P` for arbitrary binary `k`
and `d`. -/
theorem minSumWidthLeTwo_mem_P :
    MinSumWidthLeTwo ∈ P (encPair (encPair encGraph encNat) encNat) := by
  rw [mem_P]
  let dec : (Graph × ℕ) × ℕ → Bool := fun x =>
    isWidthLeTwoBool x.1.1 && !(decide (x.2 < widthTwoOptVal x.1.1 x.1.2))
  refine ⟨dec, ?_, fun ⟨⟨G, k⟩, d⟩ => ?_⟩
  · exact bool_and'
      (computableInPolyTime_isWidthLeTwoBool.comp' ((fst _ _).fst'))
      (bool_not.comp' (binary_lt' (snd _ _) (computableInPolyTime_widthTwoOptVal.comp' (fst _ _))))
  · simp only [MinSumWidthLeTwo, Set.mem_ofPred_eq, mem_minSumLang, dec, Bool.and_eq_true,
      isWidthLeTwoBool_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    constructor
    · rintro ⟨hdag, hw, -, π, hle⟩
      refine ⟨⟨hdag, hw⟩, ?_⟩
      rw [widthTwoOptVal_eq_optDissatisfaction G k hdag hw]
      exact (optDissatisfaction_le (graphToDigraph G) π).trans hle
    · rintro ⟨⟨hdag, hw⟩, hle⟩
      rw [widthTwoOptVal_eq_optDissatisfaction G k hdag hw] at hle
      obtain ⟨π, hopt⟩ := exists_isOptimal (K := Fin k) (graphToDigraph G)
      exact ⟨hdag, hw, hdag, π, hopt.totalDissatisfaction_eq.trans_le hle⟩

end Papers.arxiv_2402_00921
