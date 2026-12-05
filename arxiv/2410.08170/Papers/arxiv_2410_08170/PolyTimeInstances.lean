module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Ellis Hershkowitz, Richard Z Huang,
   "Simple Length-Constrained Minimum Spanning Trees", arXiv:2410.08170,
   https://arxiv.org/abs/2410.08170. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08170.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Discrete LCMST Instances, Dyadic Parameters, and Polynomial-Time BFS

This module defines the discrete Multi-Tape Turing Machine input representation `LCMSTInstance`
with binary-encoded edge weights and hop bound, dyadic coin parameters `algRoundCount` and
`algCoinBits` realizing probability `2 ^ (-b) ∈ (n ^ (-ε) / 4, n ^ (-ε)]`, deterministic
polynomial-time BFS tree construction `bfsTreeMat`, and deterministic edge-weight summation
`matEdgeWeightSum`.

## Main definitions

* `Papers.arxiv_2410_08170.LCMSTInstance`, `encLCMSTInstance`, `LCMSTInstance.Valid`: discrete
  graph instance, canonical bit-string encoding, and well-formedness predicate.
* `Papers.arxiv_2410_08170.algRoundCount`, `algCoinBits`, `dyadicProb`: exact round count
  `⌈3 / ε⌉` and dyadic coin budget `b = ⌈ε (⌊log₂ n⌋ + 1)⌉`.
* `Papers.arxiv_2410_08170.bfsDists`, `bfsParentDet`, `bfsTreeMat`: deterministic `n`-round
  BFS tree algorithm on `n × n` Boolean adjacency matrices.
* `Papers.arxiv_2410_08170.matEdgeWeightSum`: deterministic binary weight summation.

## Main results

* `dyadicProb_le_rpow`, `two_div_dyadicProb_le`: two-sided dyadic approximation bounds
  `2 ^ (-b) ≤ n ^ (-ε)` and `2 / 2 ^ (-b) ≤ 8 n ^ ε`.
* `computableInPolyTime_bfsTreeMat`, `bfsTreeMat_le`, `isBFSTree_bfsTreeMat`: polynomial-time
  certificate and `SimpleGraph.IsBFSTree` correctness for deterministic BFS.
* `computableInPolyTime_matEdgeWeightSum`, `matEdgeWeightSum_cast_eq`: polynomial-time binary
  weight sum matching `SimpleGraph.edgeWeightSum`.
* `list_getD_of_lt`, `list_getD_of_ge`, `length_encOption_le`: shared list-indexing and option
  encoding size helpers reused across the polynomial-time DP and round modules.
-/

public section

namespace Papers.arxiv_2410_08170

open SimpleGraph Turing.MultiTapeTM
open scoped NNReal

/-! ### List `getD` and Encoding Size Helpers -/

/-- Index `l.getD i d` equals `l[i]` when `i < l.length`. -/
lemma list_getD_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Index `l.getD i d` equals the fallback `d` when `l.length ≤ i`. -/
lemma list_getD_of_ge {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

/-- Upper bound on the encoded length of an `Option α` value. -/
lemma length_encOption_le {α : Type} (enc : α ↪ List Bool) (o : Option α) {B : ℕ}
    (h : ∀ a, o = some a → (enc a).length ≤ B) :
    (encOption enc o).length ≤ B + 1 := by
  cases o with
  | none => simp
  | some a =>
    simp only [encOption_some, List.length_cons]
    have := h a rfl
    omega

/-! ### Instance Representation, Encodings, and Graph Decoding -/

/-- Discrete input instance for the length-constrained minimum spanning tree problem.
Vertices are `Fin adj.length`, edge weights and `hopBound` are encoded in binary, and `root`,
`epsNum`, `epsDen` are encoded in unary (matching the paper's `1 / ε = poly(n)` regime). -/
structure LCMSTInstance where
  /-- Square `n × n` adjacency-weight matrix (`some w` for an edge of weight `w`, `none` absent). -/
  adj : List (List (Option ℕ))
  /-- Hop constraint `h : ℕ`. -/
  hopBound : ℕ
  /-- Designated root vertex `r < n`. -/
  root : ℕ
  /-- Numerator of rational `ε = epsNum / epsDen ∈ (0, 1]`. -/
  epsNum : ℕ
  /-- Denominator of rational `ε = epsNum / epsDen ∈ (0, 1]`. -/
  epsDen : ℕ
  deriving DecidableEq

/-- Canonical encoding for an `n × n` `Option ℕ` weight matrix (binary edge weights). -/
abbrev encWeightMat : List (List (Option ℕ)) ↪ List Bool :=
  encList (encList (encOption encNat))

/-- Canonical encoding for an `n × n` Boolean adjacency matrix. -/
abbrev encBoolMat : List (List Bool) ↪ List Bool :=
  encList (encList encBool)

/-- Canonical encoding for a Bellman-Ford DP layer (`List (Option (ℕ × ℕ))`). -/
abbrev encBfLayer : List (Option (ℕ × ℕ)) ↪ List Bool :=
  encList (encOption (encPair encNat encUnary))

/-- Canonical encoding for a Bellman-Ford layer stack (`List (List (Option (ℕ × ℕ)))`). -/
abbrev encBfLayers : List (List (Option (ℕ × ℕ))) ↪ List Bool :=
  encList encBfLayer

/-- Tuple encoding underlying `encLCMSTInstance`. -/
abbrev encLCMSTTuple :
    (List (List (Option ℕ)) × (ℕ × (ℕ × (ℕ × ℕ)))) ↪ List Bool :=
  encPair encWeightMat
    (encPair encNat (encPair encUnary (encPair encUnary encUnary)))

private def lcmstToTuple (x : LCMSTInstance) :
    List (List (Option ℕ)) × (ℕ × (ℕ × (ℕ × ℕ))) :=
  (x.adj, (x.hopBound, (x.root, (x.epsNum, x.epsDen))))

/-- Canonical multi-tape Turing machine encoding of `LCMSTInstance`. -/
def encLCMSTInstance : LCMSTInstance ↪ List Bool :=
  ⟨fun x => encLCMSTTuple (lcmstToTuple x), by
    intro a b h
    have ht := encLCMSTTuple.injective h
    cases a; cases b
    simp only [lcmstToTuple, Prod.mk.injEq] at ht
    rcases ht with ⟨h1, h2, h3, h4, h5⟩
    subst h1; subst h2; subst h3; subst h4; subst h5; rfl⟩

lemma length_encWeightMat_le_encLCMSTInstance (x : LCMSTInstance) :
    (encWeightMat x.adj).length ≤ (encLCMSTInstance x).length :=
  length_le_encPair_left encWeightMat _ (lcmstToTuple x)

/-- Extracting the adjacency matrix from an `LCMSTInstance` is polynomial-time. -/
theorem computableInPolyTime_lcmst_adj :
    ComputableInPolyTime LCMSTInstance.adj encLCMSTInstance encWeightMat := by
  have h0 : ComputableInPolyTime lcmstToTuple encLCMSTInstance encLCMSTTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst _ _).comp h0

/-- Extracting the binary hop bound from an `LCMSTInstance` is polynomial-time. -/
theorem computableInPolyTime_lcmst_hopBound :
    ComputableInPolyTime LCMSTInstance.hopBound encLCMSTInstance encNat := by
  have h0 : ComputableInPolyTime lcmstToTuple encLCMSTInstance encLCMSTTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp h0

/-- Extracting the unary root vertex from an `LCMSTInstance` is polynomial-time. -/
theorem computableInPolyTime_lcmst_root :
    ComputableInPolyTime LCMSTInstance.root encLCMSTInstance encUnary := by
  have h0 : ComputableInPolyTime lcmstToTuple encLCMSTInstance encLCMSTTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp h0

/-- Extracting the unary numerator `epsNum` from an `LCMSTInstance` is polynomial-time. -/
theorem computableInPolyTime_lcmst_epsNum :
    ComputableInPolyTime LCMSTInstance.epsNum encLCMSTInstance encUnary := by
  have h0 : ComputableInPolyTime lcmstToTuple encLCMSTInstance encLCMSTTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))).comp h0

/-- Extracting the unary denominator `epsDen` from an `LCMSTInstance` is polynomial-time. -/
theorem computableInPolyTime_lcmst_epsDen :
    ComputableInPolyTime LCMSTInstance.epsDen encLCMSTInstance encUnary := by
  have h0 : ComputableInPolyTime lcmstToTuple encLCMSTInstance encLCMSTTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))).comp h0

/-- Matrix entry lookup `(u, v)` in `inst.adj`. -/
def LCMSTInstance.weightMat (inst : LCMSTInstance) (u v : Fin inst.adj.length) : Option ℕ :=
  (inst.adj.getD u.val []).getD v.val none

lemma LCMSTInstance.weightMat_eq (inst : LCMSTInstance) (u v : Fin inst.adj.length) :
    inst.weightMat u v = (inst.adj.getD u.val []).getD v.val none := by rfl

/-- Simple graph decoded from an `LCMSTInstance`. -/
def LCMSTInstance.graph (inst : LCMSTInstance) : SimpleGraph (Fin inst.adj.length) where
  Adj u v := u ≠ v ∧ (inst.weightMat u v).isSome ∧ (inst.weightMat v u).isSome
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma LCMSTInstance.graph_adj_iff (inst : LCMSTInstance) (u v : Fin inst.adj.length) :
    inst.graph.Adj u v ↔ u ≠ v ∧ (inst.weightMat u v).isSome ∧ (inst.weightMat v u).isSome := by
  rfl

/-- Natural-number edge weight function decoded from `inst.adj`. -/
def LCMSTInstance.edgeWeightNat (inst : LCMSTInstance) : Sym2 (Fin inst.adj.length) → ℕ :=
  Sym2.lift ⟨fun u v => min ((inst.weightMat u v).getD 0) ((inst.weightMat v u).getD 0),
    fun _ _ => by simp [min_comm]⟩

/-- Real-valued edge weight function decoded from `inst.adj`. -/
def LCMSTInstance.edgeWeight (inst : LCMSTInstance) (e : Sym2 (Fin inst.adj.length)) : ℝ :=
  (inst.edgeWeightNat e : ℝ)

lemma LCMSTInstance.edgeWeight_eq_cast (inst : LCMSTInstance) (e : Sym2 (Fin inst.adj.length)) :
    inst.edgeWeight e = (inst.edgeWeightNat e : ℝ) := by rfl

lemma LCMSTInstance.edgeWeight_nonneg (inst : LCMSTInstance) (e : Sym2 (Fin inst.adj.length)) :
    0 ≤ inst.edgeWeight e :=
  Nat.cast_nonneg _

/-- Rational accuracy parameter `ε = epsNum / epsDen` of an instance. -/
noncomputable def LCMSTInstance.eps (inst : LCMSTInstance) : ℝ :=
  (inst.epsNum : ℝ) / (inst.epsDen : ℝ)

/-- Well-formedness and feasibility predicate for an `LCMSTInstance`. -/
structure LCMSTInstance.Valid (inst : LCMSTInstance) : Prop where
  /-- At least two vertices (`n ≥ 2`). -/
  two_le : 2 ≤ inst.adj.length
  /-- Every row of `adj` has length `n`. -/
  square : ∀ row ∈ inst.adj, row.length = inst.adj.length
  /-- Symmetric weight matrix. -/
  symm : ∀ u v : Fin inst.adj.length, inst.weightMat u v = inst.weightMat v u
  /-- Zero self-loops. -/
  loopless : ∀ u : Fin inst.adj.length, inst.weightMat u u = none
  /-- Root vertex lies in `Fin n`. -/
  root_lt : inst.root < inst.adj.length
  /-- Positive numerator `epsNum > 0`. -/
  epsNum_pos : 0 < inst.epsNum
  /-- Standing accuracy range `ε ≤ 1` (`epsNum ≤ epsDen`). -/
  epsNum_le_epsDen : inst.epsNum ≤ inst.epsDen
  /-- The input graph admits an `h`-diameter spanning tree. -/
  feasible : HasLengthConstrainedSpanningTree inst.graph inst.hopBound

lemma LCMSTInstance.Valid.eps_pos {inst : LCMSTInstance} (hv : inst.Valid) :
    0 < inst.eps := by
  have h1 : (0 : ℝ) < inst.epsNum := by exact_mod_cast hv.epsNum_pos
  have h2 : (0 : ℝ) < inst.epsDen := by
    exact_mod_cast lt_of_lt_of_le hv.epsNum_pos hv.epsNum_le_epsDen
  exact div_pos h1 h2

lemma LCMSTInstance.Valid.eps_le_one {inst : LCMSTInstance} (hv : inst.Valid) :
    inst.eps ≤ 1 := by
  have h2 : (0 : ℝ) < inst.epsDen := by
    exact_mod_cast lt_of_lt_of_le hv.epsNum_pos hv.epsNum_le_epsDen
  rw [LCMSTInstance.eps, div_le_one h2]
  exact_mod_cast hv.epsNum_le_epsDen

lemma LCMSTInstance.Valid.adj_iff {inst : LCMSTInstance} (hv : inst.Valid)
    {u v : Fin inst.adj.length} :
    inst.graph.Adj u v ↔ (inst.weightMat u v).isSome := by
  constructor
  · intro h; exact h.2.1
  · intro h
    have hne : u ≠ v := by
      intro heq
      subst heq
      rw [hv.loopless] at h
      simp at h
    exact ⟨hne, h, hv.symm u v ▸ h⟩

lemma LCMSTInstance.Valid.edgeWeightNat_eq {inst : LCMSTInstance} (hv : inst.Valid)
    (u v : Fin inst.adj.length) :
    inst.edgeWeightNat s(u, v) = (inst.weightMat u v).getD 0 := by
  change min ((inst.weightMat u v).getD 0) ((inst.weightMat v u).getD 0) = _
  rw [hv.symm u v, min_self]

lemma LCMSTInstance.Valid.edgeWeight_eq {inst : LCMSTInstance} (hv : inst.Valid)
    (u v : Fin inst.adj.length) :
    inst.edgeWeight s(u, v) = ((inst.weightMat u v).getD 0 : ℝ) := by
  rw [LCMSTInstance.edgeWeight, hv.edgeWeightNat_eq]

/-- Decode an `n × n` Boolean adjacency matrix into a `SimpleGraph (Fin n)`. -/
def decodeAdjGraph (n : ℕ) (mat : List (List Bool)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (mat.getD u.val []).getD v.val false = true ∧
    (mat.getD v.val []).getD u.val false = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma decodeAdjGraph_adj_iff (n : ℕ) (mat : List (List Bool)) (u v : Fin n) :
    (decodeAdjGraph n mat).Adj u v ↔
      u ≠ v ∧ (mat.getD u.val []).getD v.val false = true ∧
        (mat.getD v.val []).getD u.val false = true := by rfl

/-- Decode a length-`n` Boolean vector into an active vertex subset `Finset (Fin n)`. -/
def decodeActive (n : ℕ) (bits : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => bits.getD v.val false = true

lemma mem_decodeActive_iff (n : ℕ) (bits : List Bool) (v : Fin n) :
    v ∈ decodeActive n bits ↔ bits.getD v.val false = true := by
  simp [decodeActive]

/-- Decode a deterministic `(adjMat, activeBits)` pair into a `RoundState (Fin n)`. -/
def decodeRoundState (n : ℕ) (st : List (List Bool) × List Bool) : RoundState (Fin n) :=
  ⟨decodeAdjGraph n st.1, decodeActive n st.2⟩

lemma decodeRoundState_subgraph (n : ℕ) (st : List (List Bool) × List Bool) :
    (decodeRoundState n st).subgraph = decodeAdjGraph n st.1 := by rfl

lemma decodeRoundState_active (n : ℕ) (st : List (List Bool) × List Bool) :
    (decodeRoundState n st).active = decodeActive n st.2 := by rfl

/-! ### Round Count and Dyadic Sampling Probability -/

/-- Exact integer round count `⌈3 / ε⌉ = ⌈3 * epsDen / epsNum⌉`. -/
def algRoundCount (inst : LCMSTInstance) : ℕ :=
  if inst.epsNum = 0 then 0 else (3 * inst.epsDen + inst.epsNum - 1) / inst.epsNum

/-- Number of fair coin bits per vertex per round: `b = ⌈ε * (⌊log₂ n⌋ + 1)⌉`. -/
def algCoinBits (inst : LCMSTInstance) : ℕ :=
  if inst.epsDen = 0 then 0
  else (inst.epsNum * (Nat.log 2 inst.adj.length + 1) + inst.epsDen - 1) / inst.epsDen

/-- Dyadic sampling probability `2 ^ (-b)` realized by checking `b` fair coins are all `true`. -/
noncomputable def dyadicProb (b : ℕ) : ℝ≥0 :=
  ((1 : ℝ≥0) / 2) ^ b

lemma dyadicProb_coe (b : ℕ) : (dyadicProb b : ℝ) = ((1 : ℝ) / 2) ^ b := by
  simp [dyadicProb]

lemma dyadicProb_pos (b : ℕ) : (0 : ℝ) < (dyadicProb b : ℝ) := by
  rw [dyadicProb_coe]
  positivity

lemma dyadicProb_le_one (b : ℕ) : dyadicProb b ≤ 1 := by
  change ((1 : ℝ≥0) / 2) ^ b ≤ 1
  exact pow_le_one₀ (by positivity) (by norm_num)

private lemma nat_div_ceil_eq {a b : ℕ} (hb : 0 < b) :
    ((a + b - 1) / b : ℕ) = Nat.ceil ((a : ℝ) / (b : ℝ)) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  symm
  by_cases ha : a = 0
  · subst ha
    have h0 : (0 + b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0]
    simp
  · have hpos : 1 ≤ (a + b - 1) / b := Nat.div_pos (by omega) hb
    rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · have hlt : ((a + b - 1) / b - 1) * b < a := by
        have h1 : (a + b - 1) / b * b ≤ a + b - 1 := Nat.div_mul_le_self _ _
        have hsub : ((a + b - 1) / b - 1) * b = (a + b - 1) / b * b - b := by
          rw [Nat.sub_mul, one_mul]
        omega
      have hltR : (((a + b - 1) / b - 1 : ℕ) : ℝ) * (b : ℝ) < (a : ℝ) := by
        exact_mod_cast hlt
      exact (lt_div_iff₀ hbR).mpr hltR
    · rw [div_le_iff₀ hbR]
      have hmul : a ≤ ((a + b - 1) / b) * b := by
        have hdiv : ((a + b - 1) / b) * b + (a + b - 1) % b = a + b - 1 := by
          rw [mul_comm]; exact Nat.div_add_mod (a + b - 1) b
        have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
        omega
      exact_mod_cast hmul

lemma algRoundCount_ge {inst : LCMSTInstance} (hv : inst.Valid) :
    3 / inst.eps ≤ (algRoundCount inst : ℝ) := by
  have ha : inst.epsNum ≠ 0 := hv.epsNum_pos.ne'
  rw [algRoundCount, ite_eq_right ha, nat_div_ceil_eq hv.epsNum_pos]
  have hden : (inst.epsDen : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le hv.epsNum_pos hv.epsNum_le_epsDen).ne'
  have hnum : (inst.epsNum : ℝ) ≠ 0 := by exact_mod_cast ha
  have hEq : 3 / inst.eps = ((3 * inst.epsDen : ℕ) : ℝ) / (inst.epsNum : ℝ) := by
    unfold LCMSTInstance.eps
    push_cast
    field_simp [hden, hnum]
  rw [hEq]
  exact Nat.le_ceil _

lemma algRoundCount_lt {inst : LCMSTInstance} (hv : inst.Valid) :
    (algRoundCount inst : ℝ) < 3 / inst.eps + 1 := by
  have ha : inst.epsNum ≠ 0 := hv.epsNum_pos.ne'
  rw [algRoundCount, ite_eq_right ha, nat_div_ceil_eq hv.epsNum_pos]
  have hden : (inst.epsDen : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le hv.epsNum_pos hv.epsNum_le_epsDen).ne'
  have hnum : (inst.epsNum : ℝ) ≠ 0 := by exact_mod_cast ha
  have hEq : 3 / inst.eps = ((3 * inst.epsDen : ℕ) : ℝ) / (inst.epsNum : ℝ) := by
    unfold LCMSTInstance.eps
    push_cast
    field_simp [hden, hnum]
  rw [hEq]
  exact Nat.ceil_lt_add_one (by positivity)

lemma two_mul_algRoundCount_le {inst : LCMSTInstance} (hv : inst.Valid) :
    2 * (algRoundCount inst : ℝ) ≤ 8 / inst.eps := by
  have hlt := algRoundCount_lt hv
  have hε0 := hv.eps_pos
  have hε1 := hv.eps_le_one
  have h1le : (1 : ℝ) ≤ 1 / inst.eps := (one_le_div hε0).mpr hε1
  have h4 : 2 * (3 / inst.eps + 1 / inst.eps) = 8 / inst.eps := by ring
  linarith

lemma dyadicProb_le_rpow {inst : LCMSTInstance} (hv : inst.Valid) :
    (dyadicProb (algCoinBits inst) : ℝ) ≤ (inst.adj.length : ℝ) ^ (-inst.eps) := by
  set n := inst.adj.length
  set L := Nat.log 2 n + 1
  set b := algCoinBits inst
  have hden_pos : 0 < inst.epsDen := lt_of_lt_of_le hv.epsNum_pos hv.epsNum_le_epsDen
  have hb_eq : b = Nat.ceil (inst.eps * (L : ℝ)) := by
    change algCoinBits inst = _
    rw [algCoinBits, ite_eq_right hden_pos.ne', nat_div_ceil_eq hden_pos]
    congr 1
    rw [LCMSTInstance.eps, Nat.cast_mul, mul_div_right_comm]
  have hεL_le_b : inst.eps * (L : ℝ) ≤ (b : ℝ) := by
    rw [hb_eq]; exact Nat.le_ceil _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hv.two_le)
  have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ L := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    exact_mod_cast this.le
  have hpow : (n : ℝ) ^ inst.eps ≤ (2 : ℝ) ^ b := by
    calc
      (n : ℝ) ^ inst.eps
        ≤ ((2 : ℝ) ^ L) ^ inst.eps :=
          Real.rpow_le_rpow hn_pos.le hn_lt hv.eps_pos.le
      _ = (2 : ℝ) ^ ((L : ℝ) * inst.eps) := by
          rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (inst.eps * (L : ℝ)) := by ring_nf
      _ ≤ (2 : ℝ) ^ (b : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hεL_le_b
      _ = (2 : ℝ) ^ b := Real.rpow_natCast 2 b
  rw [dyadicProb_coe, one_div, inv_pow, Real.rpow_neg hn_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hpow

lemma two_div_dyadicProb_le {inst : LCMSTInstance} (hv : inst.Valid) :
    2 / (dyadicProb (algCoinBits inst) : ℝ) ≤ 8 * (inst.adj.length : ℝ) ^ inst.eps := by
  set n := inst.adj.length
  set L := Nat.log 2 n + 1
  set b := algCoinBits inst
  have hden_pos : 0 < inst.epsDen := lt_of_lt_of_le hv.epsNum_pos hv.epsNum_le_epsDen
  have hb_eq : b = Nat.ceil (inst.eps * (L : ℝ)) := by
    change algCoinBits inst = _
    rw [algCoinBits, ite_eq_right hden_pos.ne', nat_div_ceil_eq hden_pos]
    congr 1
    rw [LCMSTInstance.eps, Nat.cast_mul, mul_div_right_comm]
  have hb_le : (b : ℝ) ≤ inst.eps * (Nat.log 2 n : ℝ) + 2 := by
    have hlt : (b : ℝ) < inst.eps * (L : ℝ) + 1 := by
      rw [hb_eq]
      exact Nat.ceil_lt_add_one (mul_nonneg hv.eps_pos.le (Nat.cast_nonneg _))
    have hL : (L : ℝ) = (Nat.log 2 n : ℝ) + 1 := by push_cast [L]; rfl
    have hε1 : inst.eps ≤ 1 := hv.eps_le_one
    rw [hL] at hlt
    linarith
  have hpow_le : (2 : ℝ) ^ b ≤ 4 * (n : ℝ) ^ inst.eps := by
    have h2log_le : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by
      have hn0 : n ≠ 0 := by have := hv.two_le; omega
      exact_mod_cast Nat.pow_log_le_self 2 hn0
    calc
      (2 : ℝ) ^ b
        = (2 : ℝ) ^ (b : ℝ) := (Real.rpow_natCast 2 b).symm
      _ ≤ (2 : ℝ) ^ (inst.eps * (Nat.log 2 n : ℝ) + 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hb_le
      _ = (2 : ℝ) ^ (inst.eps * (Nat.log 2 n : ℝ)) * (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = 4 * ((2 : ℝ) ^ (Nat.log 2 n : ℝ)) ^ inst.eps := by
          rw [← Real.rpow_mul (by norm_num), mul_comm (Nat.log 2 n : ℝ) inst.eps]
          norm_num
          ring
      _ = 4 * ((2 : ℝ) ^ Nat.log 2 n) ^ inst.eps := by rw [Real.rpow_natCast]
      _ ≤ 4 * (n : ℝ) ^ inst.eps := by
          gcongr
          exact hv.eps_pos.le
  rw [dyadicProb_coe, one_div, inv_pow, div_inv_eq_mul]
  linarith

theorem computableInPolyTime_algRoundCount :
    ComputableInPolyTime algRoundCount encLCMSTInstance encUnary := by
  have hc : ComputableInPolyTime (fun x : LCMSTInstance => x.epsNum == 0)
      encLCMSTInstance encBool :=
    ComputableInPolyTime.unary_beq computableInPolyTime_lcmst_epsNum
      (ComputableInPolyTime.const 0)
  have hmul : ComputableInPolyTime (fun x : LCMSTInstance => 3 * x.epsDen)
      encLCMSTInstance encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
      computableInPolyTime_lcmst_epsDen
  have hadd : ComputableInPolyTime (fun x : LCMSTInstance => 3 * x.epsDen + x.epsNum)
      encLCMSTInstance encUnary :=
    ComputableInPolyTime.unary_add' hmul computableInPolyTime_lcmst_epsNum
  have hsub : ComputableInPolyTime (fun x : LCMSTInstance => 3 * x.epsDen + x.epsNum - 1)
      encLCMSTInstance encUnary :=
    ComputableInPolyTime.unary_sub' hadd (ComputableInPolyTime.const 1)
  have hdiv : ComputableInPolyTime
      (fun x : LCMSTInstance => (3 * x.epsDen + x.epsNum - 1) / x.epsNum)
      encLCMSTInstance encUnary :=
    ComputableInPolyTime.unary_div' hsub computableInPolyTime_lcmst_epsNum
  have hite := ComputableInPolyTime.ite' hc (ComputableInPolyTime.const 0) hdiv
  convert hite using 1
  funext x
  unfold algRoundCount
  simp [beq_iff_eq]

theorem computableInPolyTime_algCoinBits :
    ComputableInPolyTime algCoinBits encLCMSTInstance encUnary := by
  have hc : ComputableInPolyTime (fun x : LCMSTInstance => x.epsDen == 0)
      encLCMSTInstance encBool :=
    ComputableInPolyTime.unary_beq computableInPolyTime_lcmst_epsDen
      (ComputableInPolyTime.const 0)
  have hlen : ComputableInPolyTime (fun x : LCMSTInstance => x.adj.length)
      encLCMSTInstance encUnary := by
    have h1 : ComputableInPolyTime (List.length (α := List (Option ℕ)))
        encWeightMat encUnary := by fun_prop
    exact h1.comp computableInPolyTime_lcmst_adj
  have hlog : ComputableInPolyTime (fun x : LCMSTInstance => Nat.log 2 x.adj.length)
      encLCMSTInstance encUnary :=
    ComputableInPolyTime.unary_log_two.comp hlen
  have hL : ComputableInPolyTime (fun x : LCMSTInstance => Nat.log 2 x.adj.length + 1)
      encLCMSTInstance encUnary :=
    ComputableInPolyTime.unary_add' hlog (ComputableInPolyTime.const 1)
  have hmul : ComputableInPolyTime
      (fun x : LCMSTInstance => x.epsNum * (Nat.log 2 x.adj.length + 1))
      encLCMSTInstance encUnary :=
    ComputableInPolyTime.unary_mul' computableInPolyTime_lcmst_epsNum hL
  have hadd : ComputableInPolyTime
      (fun x : LCMSTInstance => x.epsNum * (Nat.log 2 x.adj.length + 1) + x.epsDen)
      encLCMSTInstance encUnary :=
    ComputableInPolyTime.unary_add' hmul computableInPolyTime_lcmst_epsDen
  have hsub : ComputableInPolyTime
      (fun x : LCMSTInstance => x.epsNum * (Nat.log 2 x.adj.length + 1) + x.epsDen - 1)
      encLCMSTInstance encUnary :=
    ComputableInPolyTime.unary_sub' hadd (ComputableInPolyTime.const 1)
  have hdiv : ComputableInPolyTime
      (fun x : LCMSTInstance =>
        (x.epsNum * (Nat.log 2 x.adj.length + 1) + x.epsDen - 1) / x.epsDen)
      encLCMSTInstance encUnary :=
    ComputableInPolyTime.unary_div' hsub computableInPolyTime_lcmst_epsDen
  have hite := ComputableInPolyTime.ite' hc (ComputableInPolyTime.const 0) hdiv
  convert hite using 1
  funext x
  unfold algCoinBits
  simp [beq_iff_eq]

/-! ### Deterministic Polynomial-Time BFS Tree Construction -/

/-- One level-by-level BFS relaxation step on an `n × n` Boolean adjacency matrix. -/
def bfsDistStep (mat : List (List Bool)) (dists : List (Option ℕ)) (k : ℕ) :
    List (Option ℕ) :=
  (List.range mat.length).map fun v =>
    (dists.getD v none).elim
      (if (List.range mat.length).any (fun x =>
          (x != v) && (mat.getD x []).getD v false && (mat.getD v []).getD x false &&
            (dists.getD x none).isSome)
        then some (k + 1) else none)
      some

/-- Compute unweighted BFS distances from `r` in `mat` in `n` relaxation steps. -/
def bfsDists (mat : List (List Bool)) (r : ℕ) : List (Option ℕ) :=
  (List.range mat.length).foldl (bfsDistStep mat)
    ((List.range mat.length).map fun v => if v == r then some 0 else none)

/-- Choose the smallest-index BFS parent of `v` in `mat` relative to `dists` and root `r`. -/
def bfsParentDet (mat : List (List Bool)) (dists : List (Option ℕ)) (r v : ℕ) : Option ℕ :=
  if v == r then none
  else (dists.getD v none).elim none fun dv =>
    (List.range mat.length).find? fun x =>
      (x != v) && (mat.getD x []).getD v false && (mat.getD v []).getD x false &&
        ((dists.getD x none).elim false fun dx => dx + 1 == dv)

/-- Build the `n × n` Boolean adjacency matrix of the deterministic BFS tree rooted at `r`. -/
def bfsTreeMat (mat : List (List Bool)) (r : ℕ) : List (List Bool) :=
  let dists := bfsDists mat r
  let parents := (List.range mat.length).map (bfsParentDet mat dists r)
  (List.range mat.length).map fun u =>
    (List.range mat.length).map fun v =>
      (u != v) &&
        (((parents.getD u none).elim false fun pu => pu == v) ||
         ((parents.getD v none).elim false fun pv => pv == u))

/-- Polynomial-time certificate for `bfsDistStep`. -/
theorem computableInPolyTime_bfsDistStep :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (Option ℕ)) × ℕ => bfsDistStep p.1.1 p.1.2 p.2)
      (encPair (encPair encBoolMat (encList (encOption encUnary))) encUnary)
      (encList (encOption encUnary)) := by
  unfold bfsDistStep
  let encP := encPair (encPair encBoolMat (encList (encOption encUnary))) encUnary
  have hlen : ComputableInPolyTime
      (fun p : (List (List Bool) × List (Option ℕ)) × ℕ => p.1.1.length) encP encUnary := by
    fun_prop
  have hrange : ComputableInPolyTime
      (fun p : (List (List Bool) × List (Option ℕ)) × ℕ => List.range p.1.1.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.unary_range' hlen
  refine ComputableInPolyTime.mapWithInput hrange ?_
  let encPV := encPair encP encUnary
  have hdv : ComputableInPolyTime
      (fun q : ((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ => q.1.1.2.getD q.2 none)
      encPV (encOption encUnary) := by
    fun_prop
  have hany : ComputableInPolyTime
      (fun q : ((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ =>
        (List.range q.1.1.1.length).any fun x =>
          (x != q.2) && (q.1.1.1.getD x []).getD q.2 false &&
            (q.1.1.1.getD q.2 []).getD x false && (q.1.1.2.getD x none).isSome)
      encPV encBool := by
    have hr2 : ComputableInPolyTime
        (fun q : ((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ => List.range q.1.1.1.length)
        encPV (encList encUnary) := by
      fun_prop
    refine ComputableInPolyTime.anyWithInput hr2 ?_
    fun_prop
  have hnone : ComputableInPolyTime
      (fun q : ((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ =>
        if (List.range q.1.1.1.length).any (fun x =>
            (x != q.2) && (q.1.1.1.getD x []).getD q.2 false &&
              (q.1.1.1.getD q.2 []).getD x false && (q.1.1.2.getD x none).isSome)
          then some (q.1.2 + 1) else none)
      encPV (encOption encUnary) := by
    have hk1 : ComputableInPolyTime
        (fun q : ((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ => some (q.1.2 + 1))
        encPV (encOption encUnary) := by
      have hk : ComputableInPolyTime
          (fun q : ((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ => q.1.2)
          encPV encUnary := by fun_prop
      exact (ComputableInPolyTime.optionSome encUnary).comp
        (ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.ite' hany hk1 (ComputableInPolyTime.const none)
  have hsome : ComputableInPolyTime
      (fun r : (((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ) × ℕ => some r.2)
      (encPair encPV encUnary) (encOption encUnary) :=
    (ComputableInPolyTime.optionSome encUnary).comp (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.optionElimWithInput hdv hnone hsome

/-- Polynomial-time certificate for `bfsDists`. -/
theorem computableInPolyTime_bfsDists :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ => bfsDists p.1 p.2)
      (encPair encBoolMat encUnary) (encList (encOption encUnary)) := by
  unfold bfsDists
  let encIn := encPair encBoolMat encUnary
  have hpar : ComputableInPolyTime (fun p : List (List Bool) × ℕ => p.1) encIn encBoolMat := by
    fun_prop
  have hlist : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ => List.range p.1.length) encIn (encList encUnary) := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ =>
        (List.range p.1.length).map fun v => if v == p.2 then some 0 else none)
      encIn (encList (encOption encUnary)) := by
    refine ComputableInPolyTime.mapWithInput hlist ?_
    have hbeq : ComputableInPolyTime
        (fun q : (List (List Bool) × ℕ) × ℕ => q.2 == q.1.2)
        (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.ite' hbeq
      (ComputableInPolyTime.const (some 0)) (ComputableInPolyTime.const none)
  let B : (List (List Bool) × ℕ) → ℕ :=
    fun p => (encIn p).length * (2 * ((encIn p).length + 1) + 1)
  have hB : PolyBounded (fun p => (encIn p).length) B := by
    dsimp [B]
    exact PolyBounded.self.mul
      (((PolyBounded.const 2).mul (PolyBounded.self.add (.const 1))).add (.const 1))
  refine ComputableInPolyTime.foldlWith hpar hlist hinit computableInPolyTime_bfsDistStep hB ?_
  intro p i hi
  have hinv : ∀ (ks : List ℕ), (∀ k ∈ ks, k < p.1.length) →
      let ds := ks.foldl (bfsDistStep p.1)
        ((List.range p.1.length).map fun v => if v == p.2 then some 0 else none)
      ds.length = p.1.length ∧ ∀ o ∈ ds, ∀ d, o = some d → d ≤ p.1.length := by
    intro ks
    suffices ∀ (acc : List (Option ℕ)),
        acc.length = p.1.length →
        (∀ o ∈ acc, ∀ d, o = some d → d ≤ p.1.length) →
        (∀ k ∈ ks, k < p.1.length) →
        (ks.foldl (bfsDistStep p.1) acc).length = p.1.length ∧
          ∀ o ∈ ks.foldl (bfsDistStep p.1) acc, ∀ d, o = some d → d ≤ p.1.length by
      intro hks
      refine this _ (by simp) ?_ hks
      intro o ho d hd
      simp only [List.mem_map, List.mem_range] at ho
      obtain ⟨v, _, hv⟩ := ho
      split_ifs at hv
      · rw [← hv] at hd; simp only [Option.some.injEq] at hd; subst hd; exact Nat.zero_le _
      · rw [← hv] at hd; cases hd
    induction ks with
    | nil => intro acc h1 h2 _; exact ⟨h1, h2⟩
    | cons k ks ih =>
      intro acc h1 h2 hks
      simp only [List.foldl_cons]
      have hk : k < p.1.length := hks k List.mem_cons_self
      refine ih (bfsDistStep p.1 acc k) (by simp [bfsDistStep]) ?_
        (fun j hj => hks j (List.mem_cons_of_mem k hj))
      intro o ho d hd
      simp only [bfsDistStep, List.mem_map, List.mem_range] at ho
      obtain ⟨v, _, hv⟩ := ho
      rw [← hv] at hd
      cases hacc : acc.getD v none with
      | none =>
        rw [hacc] at hd
        dsimp only [Option.elim_none] at hd
        split_ifs at hd
        simp only [Option.some.injEq] at hd; omega
      | some d0 =>
        rw [hacc] at hd
        simp only [Option.elim_some, Option.some.injEq] at hd
        subst hd
        by_cases hvl : v < acc.length
        · rw [list_getD_of_lt _ _ _ hvl] at hacc
          exact h2 _ (List.getElem_mem hvl) d0 hacc
        · rw [list_getD_of_ge _ _ _ (by omega)] at hacc; cases hacc
  obtain ⟨hds_len, hds_bd⟩ := hinv ((List.range p.1.length).take i)
    (fun k hk => List.mem_range.mp (List.mem_of_mem_take hk))
  have hn_le : p.1.length ≤ (encIn p).length :=
    (length_le_length_encList _ p.1).trans (length_le_encPair_left _ _ _)
  refine (length_encList_le (encOption encUnary) _ (b := (encIn p).length + 1) ?_).trans ?_
  · intro o ho
    refine length_encOption_le encUnary o fun d hd => ?_
    simp only [encUnary_apply, List.length_replicate]
    exact (hds_bd o ho d hd).trans hn_le
  · rw [hds_len]
    exact Nat.mul_le_mul_right _ hn_le

attribute [local fun_prop] computableInPolyTime_bfsDists

/-- Polynomial-time certificate for `bfsParentDet`. -/
theorem computableInPolyTime_bfsParentDet :
    ComputableInPolyTime
      (fun p : ((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ =>
        bfsParentDet p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encBoolMat (encList (encOption encUnary))) encUnary) encUnary)
      (encOption encUnary) := by
  unfold bfsParentDet
  let encIn := encPair (encPair (encPair encBoolMat (encList (encOption encUnary))) encUnary)
    encUnary
  have hvr : ComputableInPolyTime
      (fun p : ((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ => p.2 == p.1.2)
      encIn encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hdv : ComputableInPolyTime
      (fun p : ((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ => p.1.1.2.getD p.2 none)
      encIn (encOption encUnary) := by
    fun_prop
  have hbody : ComputableInPolyTime
      (fun q : (((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ) × ℕ =>
        (List.range q.1.1.1.1.length).find? fun x =>
          (x != q.1.2) && (q.1.1.1.1.getD x []).getD q.1.2 false &&
            (q.1.1.1.1.getD q.1.2 []).getD x false &&
            ((q.1.1.1.2.getD x none).elim false fun dx => dx + 1 == q.2))
      (encPair encIn encUnary) (encOption encUnary) := by
    have hrange : ComputableInPolyTime
        (fun q : (((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ) × ℕ =>
          List.range q.1.1.1.1.length)
        (encPair encIn encUnary) (encList encUnary) := by
      fun_prop
    refine ComputableInPolyTime.findWithInput hrange ?_
    let encQ := encPair (encPair encIn encUnary) encUnary
    have hpart1 : ComputableInPolyTime
        (fun r : ((((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ) × ℕ) × ℕ =>
          (r.2 != r.1.1.2) && (r.1.1.1.1.1.getD r.2 []).getD r.1.1.2 false &&
            (r.1.1.1.1.1.getD r.1.1.2 []).getD r.2 false)
        encQ encBool := by
      fun_prop
    have hdxo : ComputableInPolyTime
        (fun r : ((((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ) × ℕ) × ℕ =>
          r.1.1.1.1.2.getD r.2 none)
        encQ (encOption encUnary) := by
      fun_prop
    have hpart2 : ComputableInPolyTime
        (fun r : ((((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ) × ℕ) × ℕ =>
          (r.1.1.1.1.2.getD r.2 none).elim false fun dx => dx + 1 == r.1.2)
        encQ encBool := by
      refine ComputableInPolyTime.optionElimWithInput hdxo (ComputableInPolyTime.const false) ?_
      have hdx1 : ComputableInPolyTime
          (fun s : (((((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => s.2 + 1)
          (encPair encQ encUnary) encUnary :=
        ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.const 1)
      have hdv' : ComputableInPolyTime
          (fun s : (((((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.2)
          (encPair encQ encUnary) encUnary := by
        fun_prop
      exact ComputableInPolyTime.unary_beq hdx1 hdv'
    exact ComputableInPolyTime.bool_and.comp (hpart1.prod hpart2)
  exact ComputableInPolyTime.ite' hvr (ComputableInPolyTime.const none)
    (ComputableInPolyTime.optionElimWithInput hdv (ComputableInPolyTime.const none) hbody)

attribute [local fun_prop] computableInPolyTime_bfsParentDet

/-- Polynomial-time certificate for `bfsTreeMat`. -/
theorem computableInPolyTime_bfsTreeMat :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ => bfsTreeMat p.1 p.2)
      (encPair encBoolMat encUnary) encBoolMat := by
  unfold bfsTreeMat
  let encIn := encPair encBoolMat encUnary
  have hparents : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ =>
        (List.range p.1.length).map (bfsParentDet p.1 (bfsDists p.1 p.2) p.2))
      encIn (encList (encOption encUnary)) := by
    refine ComputableInPolyTime.mapWithInput
      (by fun_prop : ComputableInPolyTime (fun p : List (List Bool) × ℕ => List.range p.1.length)
        encIn (encList encUnary)) ?_
    exact computableInPolyTime_bfsParentDet.comp (by
      fun_prop : ComputableInPolyTime
        (fun q : (List (List Bool) × ℕ) × ℕ => (((q.1.1, bfsDists q.1.1 q.1.2), q.1.2), q.2))
        (encPair encIn encUnary)
        (encPair (encPair (encPair encBoolMat (encList (encOption encUnary))) encUnary) encUnary))
  let encPar := encPair encBoolMat (encList (encOption encUnary))
  have hpar := (ComputableInPolyTime.fst encBoolMat encUnary).prod hparents
  have hmat : ComputableInPolyTime
      (fun q : List (List Bool) × List (Option ℕ) =>
        (List.range q.1.length).map fun u =>
          (List.range q.1.length).map fun v =>
            (u != v) &&
              (((q.2.getD u none).elim false fun pu => pu == v) ||
               ((q.2.getD v none).elim false fun pv => pv == u)))
      encPar encBoolMat := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    let encUV := encPair (encPair encPar encUnary) encUnary
    have hne : ComputableInPolyTime
        (fun s : ((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ => s.1.2 != s.2)
        encUV encBool := by
      have hnot := ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.unary_beq
          ((ComputableInPolyTime.snd encPar encUnary).comp
            (ComputableInPolyTime.fst (encPair encPar encUnary) encUnary))
          (ComputableInPolyTime.snd (encPair encPar encUnary) encUnary))
      convert hnot using 1
      funext s; rfl
    have hpu : ComputableInPolyTime
        (fun s : ((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ =>
          (s.1.1.2.getD s.1.2 none).elim false fun pu => pu == s.2) encUV encBool :=
      ComputableInPolyTime.optionElimWithInput (by fun_prop) (ComputableInPolyTime.const false)
        (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hpv : ComputableInPolyTime
        (fun s : ((List (List Bool) × List (Option ℕ)) × ℕ) × ℕ =>
          (s.1.1.2.getD s.2 none).elim false fun pv => pv == s.1.2) encUV encBool :=
      ComputableInPolyTime.optionElimWithInput (by fun_prop) (ComputableInPolyTime.const false)
        (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
          (by fun_prop : ComputableInPolyTime _ (encPair encUV encUnary) encUnary))
    exact ComputableInPolyTime.bool_and.comp (hne.prod (ComputableInPolyTime.bool_or.comp
      (hpu.prod hpv)))
  exact hmat.comp hpar

private lemma bfsDists_fold_spec (mat : List (List Bool)) (r : Fin mat.length) :
    ∀ k ≤ mat.length,
      let ds := ((List.range mat.length).take k).foldl (bfsDistStep mat)
        ((List.range mat.length).map fun v => if v == r.val then some 0 else none)
      ds.length = mat.length ∧
        ∀ v : Fin mat.length, ∀ d : ℕ,
          ds.getD v.val none = some d ↔
            (decodeAdjGraph mat.length mat).edist r v = (d : ℕ∞) ∧ d ≤ k := by
  set H := decodeAdjGraph mat.length mat
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp, fun v d => ?_⟩
    simp only [List.take_zero, List.foldl_nil]
    rw [list_getD_of_lt _ _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    by_cases hvr : v = r
    · subst hvr
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, SimpleGraph.edist_self,
        Nat.le_zero]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨_, rfl⟩; rfl
    · have hbeq : (v.val == r.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hvr)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hed hle
      have hd0 : d = 0 := Nat.le_zero.mp hle
      subst hd0
      rw [Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at hed
      exact hvr hed.symm
  | succ k ih =>
    intro hk
    obtain ⟨hlen, hspec⟩ := ih (by omega)
    have htake : (List.range mat.length).take (k + 1) =
        (List.range mat.length).take k ++ [k] := by
      have := List.take_succ_eq_append_getElem (l := List.range mat.length) (i := k)
        (by simp; omega)
      simpa using this
    set ds := ((List.range mat.length).take k).foldl (bfsDistStep mat)
      ((List.range mat.length).map fun v => if v == r.val then some 0 else none)
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp [bfsDistStep], fun v d => ?_⟩
    rw [list_getD_of_lt _ _ _ (by simp [bfsDistStep, v.isLt])]
    simp only [bfsDistStep, List.getElem_map, List.getElem_range]
    cases hdv : ds.getD v.val none with
    | some d0 =>
      simp only [Option.elim_some, Option.some.injEq]
      obtain ⟨hed0, hle0⟩ := (hspec v d0).mp hdv
      constructor
      · rintro rfl; exact ⟨hed0, hle0.trans (Nat.le_succ k)⟩
      · rintro ⟨hed, _⟩
        have : (d0 : ℕ∞) = (d : ℕ∞) := hed0.symm.trans hed
        exact Nat.cast_injective this
    | none =>
      simp only [Option.elim_none]
      have hgt : ∀ d0 ≤ k, H.edist r v ≠ (d0 : ℕ∞) := by
        intro d0 hd0 hed
        have := (hspec v d0).mpr ⟨hed, hd0⟩
        rw [hdv] at this; cases this
      by_cases hany : (List.range mat.length).any (fun x =>
          (x != v.val) && (mat.getD x []).getD v.val false &&
            (mat.getD v.val []).getD x false && (ds.getD x none).isSome) = true
      · rw [ite_eq_left hany, Option.some.injEq]
        rw [List.any_eq_true] at hany
        obtain ⟨x, hx_mem, hx_ok⟩ := hany
        have hx_lt : x < mat.length := List.mem_range.mp hx_mem
        let xF : Fin mat.length := ⟨x, hx_lt⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hx_ok
        obtain ⟨⟨⟨hne, hm1⟩, hm2⟩, hsome⟩ := hx_ok
        have hadj : H.Adj xF v := ⟨fun h => hne (congrArg Fin.val h), hm1, hm2⟩
        cases hdx : ds.getD x none with
        | none => rw [hdx] at hsome; simp at hsome
        | some dx =>
          obtain ⟨hedx, hlex⟩ := (hspec xF dx).mp hdx
          have hed_le : H.edist r v ≤ ((k + 1 : ℕ) : ℕ∞) := by
            calc H.edist r v
                ≤ H.edist r xF + H.edist xF v := SimpleGraph.edist_triangle
              _ ≤ (dx : ℕ∞) + 1 := by
                  rw [hedx]
                  gcongr
                  exact SimpleGraph.edist_le hadj.toWalk
              _ = ((dx + 1 : ℕ) : ℕ∞) := by norm_cast
              _ ≤ ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.add_le_add_right hlex 1
          have hreach : H.Reachable r v :=
            SimpleGraph.reachable_of_edist_ne_top
              (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed_le)
          have hdist_le : H.dist r v ≤ k + 1 := by
            rw [← hreach.coe_dist_eq_edist] at hed_le
            exact_mod_cast hed_le
          have hdist_ge : k + 1 ≤ H.dist r v := by
            by_contra hlt
            exact hgt (H.dist r v) (by omega) hreach.coe_dist_eq_edist.symm
          have hed_eq : H.edist r v = ((k + 1 : ℕ) : ℕ∞) := by
            rw [← hreach.coe_dist_eq_edist]
            exact_mod_cast le_antisymm hdist_le hdist_ge
          constructor
          · rintro rfl; exact ⟨hed_eq, le_rfl⟩
          · rintro ⟨hed, _⟩
            have : ((k + 1 : ℕ) : ℕ∞) = (d : ℕ∞) := hed_eq.symm.trans hed
            exact Nat.cast_injective this
      · rw [ite_eq_right hany]
        simp only [reduceCtorEq, false_iff, not_and]
        intro hed hle
        by_cases hlek : d ≤ k
        · exact hgt d hlek hed
        · have hdeq : d = k + 1 := by omega
          subst hdeq
          have hed' : H.edist r v = (k + 1 : ℕ) := by
            simpa [Nat.cast_add, Nat.cast_one] using hed
          obtain ⟨xF, hadj, hedx⟩ :=
            SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hed'
          have hdx := (hspec xF k).mpr ⟨hedx, le_rfl⟩
          apply hany
          rw [List.any_eq_true]
          refine ⟨xF.val, List.mem_range.mpr xF.isLt, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
          refine ⟨⟨⟨Fin.val_ne_of_ne hadj.ne, hadj.2.1⟩, hadj.2.2⟩, ?_⟩
          rw [hdx]; rfl

private lemma bfsTreeMat_getD (mat : List (List Bool)) (r : ℕ) (u v : Fin mat.length) :
    ((bfsTreeMat mat r).getD u.val []).getD v.val false =
      ((u.val != v.val) &&
        (((bfsParentDet mat (bfsDists mat r) r u.val).elim false fun pu => pu == v.val) ||
         ((bfsParentDet mat (bfsDists mat r) r v.val).elim false fun pv => pv == u.val))) := by
  simp only [bfsTreeMat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range u.isLt, List.getElem?_range v.isLt, Option.map_some, Option.getD_some]

lemma bfsTreeMat_le (mat : List (List Bool)) (r : Fin mat.length) :
    decodeAdjGraph mat.length (bfsTreeMat mat r.val) ≤ decodeAdjGraph mat.length mat := by
  set H := decodeAdjGraph mat.length mat
  have hpar_adj : ∀ u v : Fin mat.length,
      bfsParentDet mat (bfsDists mat r.val) r.val u.val = some v.val → H.Adj v u := by
    intro u v hp
    unfold bfsParentDet at hp
    by_cases hur : (u.val == r.val) = true
    · rw [ite_eq_left hur] at hp; cases hp
    · rw [ite_eq_right hur] at hp
      cases hdu : (bfsDists mat r.val).getD u.val none with
      | none => rw [hdu] at hp; cases hp
      | some du =>
        rw [hdu] at hp
        dsimp only [Option.elim_some] at hp
        have hpred := List.find?_some hp
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hpred
        exact ⟨fun h => hpred.1.1.1 (congrArg Fin.val h), hpred.1.1.2, hpred.1.2⟩
  intro u v huv
  have h1 := huv.2.1
  rw [bfsTreeMat_getD] at h1
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
  rcases h1.2 with hu | hv
  · cases hpu : bfsParentDet mat (bfsDists mat r.val) r.val u.val with
    | none => rw [hpu] at hu; simp at hu
    | some pu =>
      rw [hpu] at hu
      simp only [Option.elim_some, beq_iff_eq] at hu
      subst hu
      exact (hpar_adj u v hpu).symm
  · cases hpv : bfsParentDet mat (bfsDists mat r.val) r.val v.val with
    | none => rw [hpv] at hv; simp at hv
    | some pv =>
      rw [hpv] at hv
      simp only [Option.elim_some, beq_iff_eq] at hv
      subst hv
      exact hpar_adj v u hpv

lemma isBFSTree_bfsTreeMat (mat : List (List Bool)) (r : Fin mat.length)
    (hconn : (decodeAdjGraph mat.length mat).Connected) :
    (decodeAdjGraph mat.length mat).IsBFSTree
      (decodeAdjGraph mat.length (bfsTreeMat mat r.val)) r := by
  set H := decodeAdjGraph mat.length mat
  set T := decodeAdjGraph mat.length (bfsTreeMat mat r.val)
  set dists := bfsDists mat r.val
  have hds_spec : ∀ v : Fin mat.length, dists.getD v.val none = some (H.dist r v) := by
    intro v
    have hspec := (bfsDists_fold_spec mat r mat.length le_rfl).2 v (H.dist r v)
    have htake : (List.range mat.length).take mat.length = List.range mat.length := by simp
    rw [htake] at hspec
    have hreach : H.Reachable r v := hconn r v
    have hdist_le : H.dist r v ≤ mat.length := by
      obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
      have hbp := p.bypass_isPath
      have hnd := hbp.support_nodup.length_le_card
      simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at hnd
      have hle := SimpleGraph.dist_le p.bypass
      omega
    exact hspec.mpr ⟨hreach.coe_dist_eq_edist.symm, hdist_le⟩
  have hpar_spec : ∀ v : Fin mat.length, v ≠ r →
      ∃ p : Fin mat.length,
        bfsParentDet mat dists r.val v.val = some p.val ∧
        H.Adj p v ∧ H.dist r p + 1 = H.dist r v := by
    intro v hne
    have hreach : H.Reachable r v := hconn r v
    have hd_pos : 0 < H.dist r v := by
      by_contra h0
      have hd0 : H.dist r v = 0 := by omega
      exact hne (hreach.dist_eq_zero_iff.mp hd0).symm
    have hed_eq : H.edist r v = ((H.dist r v - 1) + 1 : ℕ) := by
      rw [← hreach.coe_dist_eq_edist]
      exact_mod_cast (Nat.sub_add_cancel hd_pos).symm
    obtain ⟨x, hadj_xv, hedx⟩ :=
      SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hed_eq
    have hdx_eq : H.dist r x = H.dist r v - 1 := by
      have hrx : H.Reachable r x := hconn r x
      rw [← hrx.coe_dist_eq_edist] at hedx
      exact_mod_cast hedx
    have hex_find : ∃ y ∈ List.range mat.length,
        ((y != v.val) && (mat.getD y []).getD v.val false &&
          (mat.getD v.val []).getD y false &&
          ((dists.getD y none).elim false fun dx => dx + 1 == H.dist r v)) = true := by
      refine ⟨x.val, List.mem_range.mpr x.isLt, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨⟨⟨Fin.val_ne_of_ne hadj_xv.ne, hadj_xv.2.1⟩, hadj_xv.2.2⟩, ?_⟩
      rw [hds_spec x]
      simp only [Option.elim_some, beq_iff_eq]
      omega
    obtain ⟨y, hy_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_find)
    have hy_mem : y ∈ List.range mat.length := List.mem_of_find?_eq_some hy_eq
    have hy_pred := List.find?_some hy_eq
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hy_pred
    let p : Fin mat.length := ⟨y, List.mem_range.mp hy_mem⟩
    have hp_dist : H.dist r p + 1 = H.dist r v := by
      have h4 := hy_pred.2
      rw [hds_spec p] at h4
      simpa [Option.elim_some, beq_iff_eq] using h4
    have hp_det : bfsParentDet mat dists r.val v.val = some p.val := by
      unfold bfsParentDet
      have hvr : (v.val == r.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hne)
      simp only [hvr, Bool.false_eq_true, ↓reduceIte, hds_spec v]
      exact hy_eq
    exact ⟨p, hp_det, ⟨fun h => hy_pred.1.1.1 (congrArg Fin.val h), hy_pred.1.1.2, hy_pred.1.2⟩,
      hp_dist⟩
  have hT_adj_iff : ∀ u v : Fin mat.length,
      T.Adj u v ↔
        u ≠ v ∧ (bfsParentDet mat dists r.val u.val = some v.val ∨
          bfsParentDet mat dists r.val v.val = some u.val) := by
    intro u v
    constructor
    · intro huv
      have h1 := huv.2.1
      rw [bfsTreeMat_getD] at h1
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
      refine ⟨huv.1, ?_⟩
      rcases h1.2 with hu | hv
      · left
        cases hpu : bfsParentDet mat (bfsDists mat r.val) r.val u.val with
        | none => rw [hpu] at hu; simp at hu
        | some pu =>
          rw [hpu] at hu; simp only [Option.elim_some, beq_iff_eq] at hu; subst hu; rfl
      · right
        cases hpv : bfsParentDet mat (bfsDists mat r.val) r.val v.val with
        | none => rw [hpv] at hv; simp at hv
        | some pv =>
          rw [hpv] at hv; simp only [Option.elim_some, beq_iff_eq] at hv; subst hv; rfl
    · rintro ⟨hne, hor⟩
      refine ⟨hne, ?_, ?_⟩
      · rw [bfsTreeMat_getD]
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
        refine ⟨Fin.val_ne_of_ne hne, ?_⟩
        rcases hor with hu | hv
        · left; rw [hu]; simp
        · right; rw [hv]; simp
      · rw [bfsTreeMat_getD]
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
        refine ⟨Fin.val_ne_of_ne hne.symm, ?_⟩
        rcases hor with hu | hv
        · right; rw [hu]; simp
        · left; rw [hv]; simp
  have hT_le : T ≤ H := bfsTreeMat_le mat r
  have hT_edist : ∀ v : Fin mat.length, T.edist r v = H.edist r v := by
    intro v
    apply le_antisymm
    · rw [← (hconn r v).coe_dist_eq_edist]
      suffices ∀ d : ℕ, ∀ x : Fin mat.length, H.dist r x = d → T.edist r x ≤ d from
        this (H.dist r v) v rfl
      intro d
      induction d with
      | zero =>
        intro x hdx
        have hxr : x = r := ((hconn r x).dist_eq_zero_iff.mp hdx).symm
        subst hxr; simp
      | succ d ih =>
        intro x hdx
        have hne : x ≠ r := by
          intro heq; subst heq; simp at hdx
        obtain ⟨p, hp_det, hadj, hdp⟩ := hpar_spec x hne
        have hTadj : T.Adj p x := (hT_adj_iff p x).mpr ⟨hadj.ne, Or.inr hp_det⟩
        calc T.edist r x
            ≤ T.edist r p + T.edist p x := SimpleGraph.edist_triangle
          _ ≤ (d : ℕ∞) + 1 := by
              gcongr
              · exact ih p (by omega)
              · exact SimpleGraph.edist_le hTadj.toWalk
          _ = ((d + 1 : ℕ) : ℕ∞) := by norm_cast
    · exact SimpleGraph.edist_anti hT_le
  have hT_conn : T.Connected := by
    have : Nonempty (Fin mat.length) := ⟨r⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hru : T.Reachable r u := SimpleGraph.reachable_of_edist_ne_top (by
      rw [hT_edist u]; exact SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn r u))
    have hrv : T.Reachable r v := SimpleGraph.reachable_of_edist_ne_top (by
      rw [hT_edist v]; exact SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn r v))
    exact hru.symm.trans hrv
  have hT_acyc : T.IsAcyclic := by
    classical
    intro v c hc
    have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image c.support.toFinset (H.dist r) hne
    have hu_supp : u ∈ c.support := List.mem_toFinset.mp hu_mem
    let c' : T.Walk u u := c.rotate u hu_supp
    have hc' : c'.IsCycle := hc.rotate hu_supp
    have hlen3 : 3 ≤ c'.length := hc'.three_le_length
    have hsupp_sub : ∀ x ∈ c'.support, H.dist r x ≤ H.dist r u := fun x hx =>
      hu_max x (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c u hu_supp).mp hx))
    have hpar_of_le : ∀ x : Fin mat.length, T.Adj u x → H.dist r x ≤ H.dist r u →
        bfsParentDet mat dists r.val u.val = some x.val := by
      intro x hadj hle
      rcases ((hT_adj_iff u x).mp hadj).2 with hu | hx
      · exact hu
      · have hxr : x ≠ r := by
          intro heq; subst heq; simp [bfsParentDet] at hx
        obtain ⟨p, hp_det, _, hdp⟩ := hpar_spec x hxr
        rw [hx, Option.some.injEq] at hp_det
        have hpu : p = u := Fin.ext hp_det.symm
        subst hpu
        omega
    cases hce : c' with
    | nil => simp [hce] at hlen3
    | @cons _ a _ hadj_ua rest =>
      cases hre : rest with
      | nil => simp [hce, hre] at hlen3
      | cons _ _ =>
        obtain ⟨b, q, hadj_bu, hq_eq⟩ := Walk.exists_cons_eq_concat hadj_ua rest
        have ha_le : H.dist r a ≤ H.dist r u := hsupp_sub a (by rw [hce]; simp)
        have hb_le : H.dist r b ≤ H.dist r u :=
          hsupp_sub b (by rw [hce, hq_eq]; simp [Walk.support_concat])
        have ha_par := hpar_of_le a hadj_ua ha_le
        have hb_par := hpar_of_le b hadj_bu.symm hb_le
        have hab : a = b := Fin.ext (Option.some.inj (ha_par.symm.trans hb_par))
        have hnd : c'.support.tail.Nodup := hc'.support_nodup
        rw [hce] at hnd
        simp only [Walk.support_cons, List.tail_cons] at hnd
        cases hq_cases : q with
        | nil =>
          have hlen1 : (Walk.cons hadj_ua rest).length = 1 := by rw [hq_eq, hq_cases]; rfl
          rw [hce] at hlen3; omega
        | @cons _ a' _ hadj_ua' q' =>
          have ha_eq : a' = a := by
            have hpair := congrArg (fun p : T.Walk u u => p.snd)
              (hq_eq.trans (by rw [hq_cases]))
            simpa using hpair.symm
          subst ha_eq
          have hrest_eq : rest = q'.concat hadj_bu := by
            have hpair := hq_eq.trans (by rw [hq_cases])
            rw [Walk.concat_cons] at hpair
            exact eq_of_heq (Walk.cons.inj hpair).2
          rw [hrest_eq, Walk.support_concat] at hnd
          cases hq' : q' with
          | nil =>
            have hlen2 : c'.length = 2 := by rw [hce, hq_eq, hq_cases, hq']; rfl
            omega
          | cons _ q'' =>
            have hb_mem : b ∈ (q''.concat hadj_bu).support := by
              rw [Walk.support_concat]
              simp [Walk.end_mem_support]
            rw [hq', Walk.support_cons, List.cons_append, List.nodup_cons] at hnd
            have hb_in : b ∈ q''.support ++ [u] := by
              rw [← Walk.support_concat]
              exact hb_mem
            exact hnd.1 (hab ▸ hb_in)
  refine ⟨⟨hT_conn, hT_acyc⟩, hT_le, fun v => ?_⟩
  have h1 := hT_edist v
  rw [← (hT_conn r v).coe_dist_eq_edist, ← (hconn r v).coe_dist_eq_edist] at h1
  exact_mod_cast h1

lemma bfsTreeMat_congr_decode (n : ℕ) (m1 m2 : List (List Bool)) (r : ℕ)
    (h1 : m1.length = n) (h2 : m2.length = n)
    (hdec : decodeAdjGraph n m1 = decodeAdjGraph n m2) :
    bfsTreeMat m1 r = bfsTreeMat m2 r := by
  have hadj : ∀ x y : ℕ, x < n → y < n →
      ((x != y) && (m1.getD x []).getD y false && (m1.getD y []).getD x false) =
      ((x != y) && (m2.getD x []).getD y false && (m2.getD y []).getD x false) := by
    intro x y hx hy
    have h := congrFun (congrFun (congrArg SimpleGraph.Adj hdec) ⟨x, hx⟩) ⟨y, hy⟩
    rw [decodeAdjGraph_adj_iff, decodeAdjGraph_adj_iff] at h
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, bne_iff_ne, and_assoc]
    simpa [Fin.ext_iff] using h
  have hdists : bfsDists m1 r = bfsDists m2 r := by
    unfold bfsDists; rw [h1, h2]
    refine List.foldl_ext _ _ _ fun acc _ _ => ?_
    unfold bfsDistStep; rw [h1, h2]
    refine List.map_congr_left fun v hv => ?_
    have hvlt := List.mem_range.mp hv
    have hany :
        (List.range n).any (fun x =>
          (x != v) && (m1.getD x []).getD v false && (m1.getD v []).getD x false &&
            (acc.getD x none).isSome) =
        (List.range n).any (fun x =>
          (x != v) && (m2.getD x []).getD v false && (m2.getD v []).getD x false &&
            (acc.getD x none).isSome) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range]
      constructor <;> rintro ⟨x, hx, hok⟩ <;> refine ⟨x, hx, ?_⟩
      · rwa [← hadj x v hx hvlt]
      · rwa [hadj x v hx hvlt]
    rw [hany]
  unfold bfsTreeMat; rw [h1, h2, hdists]
  have hpar : ∀ v ∈ List.range n,
      bfsParentDet m1 (bfsDists m2 r) r v = bfsParentDet m2 (bfsDists m2 r) r v := by
    intro v hv; have hvlt := List.mem_range.mp hv
    unfold bfsParentDet; rw [h1, h2]
    split_ifs
    · rfl
    · cases (bfsDists m2 r).getD v none with
      | none => rfl
      | some dv =>
        dsimp only [Option.elim_some]
        suffices ∀ xs : List ℕ, (∀ x ∈ xs, x < n) →
            xs.find? (fun x =>
              (x != v) && (m1.getD x []).getD v false && (m1.getD v []).getD x false &&
                ((bfsDists m2 r).getD x none).elim false fun dx => dx + 1 == dv) =
            xs.find? (fun x =>
              (x != v) && (m2.getD x []).getD v false && (m2.getD v []).getD x false &&
                ((bfsDists m2 r).getD x none).elim false fun dx => dx + 1 == dv) from
          this (List.range n) fun x hx => List.mem_range.mp hx
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hxs; simp only [List.find?_cons]
          rw [hadj x v (hxs x List.mem_cons_self) hvlt,
            ih fun y hy => hxs y (List.mem_cons_of_mem x hy)]
  dsimp only
  rw [List.map_congr_left hpar]

/-! ### Deterministic Edge Weight Sum -/

/-- Compute the total natural-number edge weight of the graph represented by `mat` under `adj`. -/
def matEdgeWeightSum (adj : List (List (Option ℕ))) (mat : List (List Bool)) : ℕ :=
  ((List.range adj.length).map fun u =>
    ((List.range adj.length).map fun v =>
      if u < v && (mat.getD u []).getD v false && (mat.getD v []).getD u false then
        ((adj.getD u []).getD v none).getD 0
      else 0).sum).sum

/-- Polynomial-time certificate for `matEdgeWeightSum` (binary output). -/
theorem computableInPolyTime_matEdgeWeightSum :
    ComputableInPolyTime (fun p : List (List (Option ℕ)) × List (List Bool) =>
        matEdgeWeightSum p.1 p.2)
      (encPair encWeightMat encBoolMat) encNat := by
  unfold matEdgeWeightSum
  have hinner : ComputableInPolyTime
      (fun q : (List (List (Option ℕ)) × List (List Bool)) × ℕ =>
        ((List.range q.1.1.length).map fun v =>
          if q.2 < v && (q.1.2.getD q.2 []).getD v false && (q.1.2.getD v []).getD q.2 false then
            ((q.1.1.getD q.2 []).getD v none).getD 0
          else 0).sum)
      (encPair (encPair encWeightMat encBoolMat) encUnary) encNat := by
    refine ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapWithInput (by fun_prop) ?_)
    let encS := encPair (encPair (encPair encWeightMat encBoolMat) encUnary) encUnary
    have hlt := ComputableInPolyTime.unary_lt'
      ((ComputableInPolyTime.snd (encPair encWeightMat encBoolMat) encUnary).comp
        (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
    have hm1 : ComputableInPolyTime
        (fun s : ((List (List (Option ℕ)) × List (List Bool)) × ℕ) × ℕ =>
          (s.1.1.2.getD s.1.2 []).getD s.2 false) encS encBool := by fun_prop
    have hm2 : ComputableInPolyTime
        (fun s : ((List (List (Option ℕ)) × List (List Bool)) × ℕ) × ℕ =>
          (s.1.1.2.getD s.2 []).getD s.1.2 false) encS encBool := by fun_prop
    have hcond : ComputableInPolyTime
        (fun s : ((List (List (Option ℕ)) × List (List Bool)) × ℕ) × ℕ =>
          decide (s.1.2 < s.2) && (s.1.1.2.getD s.1.2 []).getD s.2 false &&
            (s.1.1.2.getD s.2 []).getD s.1.2 false) encS encBool :=
      ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (hlt.prod hm1)).prod hm2)
    exact ComputableInPolyTime.ite' hcond (by fun_prop) (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapWithInput (by fun_prop) hinner)

lemma matEdgeWeightSum_cast_eq {inst : LCMSTInstance} (hv : inst.Valid)
    (mat : List (List Bool)) :
    (matEdgeWeightSum inst.adj mat : ℝ) =
      (decodeAdjGraph inst.adj.length mat).edgeWeightSum inst.edgeWeight := by
  classical
  set n := inst.adj.length
  set H := decodeAdjGraph n mat
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  have hnat : matEdgeWeightSum inst.adj mat =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2),
        inst.edgeWeightNat s(p.1, p.2) := by
    unfold matEdgeWeightSum
    have hsum_range : ∀ (m : ℕ) (f : ℕ → ℕ),
        ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
      intro m f
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp
    rw [hsum_range]
    simp_rw [hsum_range]
    rw [← Fin.sum_univ_eq_sum_range (fun u => ∑ v ∈ Finset.range n,
      if u < v && (mat.getD u []).getD v false && (mat.getD v []).getD u false then
        ((inst.adj.getD u []).getD v none).getD 0
      else 0) n]
    have hinner : ∀ u : Fin n,
        (∑ v ∈ Finset.range n,
          if u.val < v && (mat.getD u.val []).getD v false && (mat.getD v []).getD u.val false then
            ((inst.adj.getD u.val []).getD v none).getD 0
          else 0) =
        ∑ v : Fin n,
          if u < v ∧ H.Adj u v then inst.edgeWeightNat s(u, v) else 0 := by
      intro u
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcond : (u.val < v.val && (mat.getD u.val []).getD v.val false &&
          (mat.getD v.val []).getD u.val false) = true ↔ u < v ∧ H.Adj u v := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hlt, h1⟩, h2⟩
          exact ⟨hlt, ⟨ne_of_lt hlt, h1, h2⟩⟩
        · rintro ⟨hlt, _, h1, h2⟩
          exact ⟨⟨hlt, h1⟩, h2⟩
      by_cases hc : u < v ∧ H.Adj u v
      · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, hv.edgeWeightNat_eq]
        rfl
      · have hf : (u.val < v.val && (mat.getD u.val []).getD v.val false &&
            (mat.getD v.val []).getD u.val false) = false := by
          cases h : (u.val < v.val && (mat.getD u.val []).getD v.val false &&
              (mat.getD v.val []).getD u.val false) with
          | false => rfl
          | true => exact (hc (hcond.mp h)).elim
        simp only [hf, Bool.false_eq_true, ↓reduceIte, ite_eq_right hc]
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
  rw [hnat, Nat.cast_sum]
  refine Finset.sum_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact SimpleGraph.mem_edgeFinset.mpr hp.2
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have := hp1.1
      rw [h1, h2] at this
      exact lt_asymm this hp2.1
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases lt_or_gt_of_ne he.ne with huv | hvu
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, he⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, he.symm⟩, Sym2.eq_swap⟩
  · intro p _
    rfl

lemma length_encNat_matEdgeWeightSum_le (adj : List (List (Option ℕ))) (mat : List (List Bool)) :
    (encNat (matEdgeWeightSum adj mat)).length ≤ 3 * (encWeightMat adj).length + 2 := by
  set M := (encWeightMat adj).length
  have hn : adj.length ≤ M := length_le_length_encList _ adj
  have hsum_le : matEdgeWeightSum adj mat ≤ M * M * 2 ^ M := by
    unfold matEdgeWeightSum
    have hrow : ∀ u ∈ List.range adj.length,
        ((List.range adj.length).map fun v =>
          if u < v && (mat.getD u []).getD v false && (mat.getD v []).getD u false then
            ((adj.getD u []).getD v none).getD 0
          else 0).sum ≤ M * 2 ^ M := by
      intro u _
      have h1 : ∀ a ∈ (List.range adj.length).map (fun v =>
          if u < v && (mat.getD u []).getD v false && (mat.getD v []).getD u false then
            ((adj.getD u []).getD v none).getD 0
          else 0), a ≤ 2 ^ M := by
        intro a ha
        simp only [List.mem_map, List.mem_range] at ha
        obtain ⟨v, _, rfl⟩ := ha
        split_ifs
        · cases hval : (adj.getD u []).getD v none with
          | none => simp
          | some w =>
            dsimp only [Option.getD_some]
            by_cases hu : u < adj.length
            · rw [list_getD_of_lt adj u [] hu] at hval
              set row := adj[u]
              by_cases hv : v < row.length
              · rw [list_getD_of_lt row v none hv] at hval
                have h1 : (encNat w).length ≤ (encOption encNat (some w)).length := by
                  simp [encOption_some]
                have h2 : (encOption encNat (some w)).length ≤
                    (encList (encOption encNat) row).length :=
                  (List.le_sum_of_mem (List.mem_map.mpr ⟨some w, hval ▸ List.getElem_mem hv,
                    rfl⟩)).trans (sum_length_le_length_encList _ row)
                have h3 : (encList (encOption encNat) row).length ≤ M :=
                  (List.le_sum_of_mem (List.mem_map.mpr ⟨row, List.getElem_mem hu, rfl⟩)).trans
                    (sum_length_le_length_encList _ adj)
                have hsz : w.size ≤ M := by
                  rw [← length_encNat_eq_size]; exact h1.trans (h2.trans h3)
                exact (Nat.lt_size_self w).le.trans (Nat.pow_le_pow_right (by norm_num) hsz)
              · rw [list_getD_of_ge row v none (by omega)] at hval; cases hval
            · rw [list_getD_of_ge adj u [] (by omega)] at hval; simp at hval
        · exact Nat.zero_le _
      simpa using (List.sum_le_length_nsmul _ (2 ^ M) h1).trans
        (Nat.mul_le_mul_right _ (by simpa using hn))
    have houter := List.sum_le_length_nsmul ((List.range adj.length).map fun u =>
        ((List.range adj.length).map fun v =>
          if u < v && (mat.getD u []).getD v false && (mat.getD v []).getD u false then
            ((adj.getD u []).getD v none).getD 0
          else 0).sum) (M * 2 ^ M) (by
      intro a ha; simp only [List.mem_map] at ha; obtain ⟨u, hu, rfl⟩ := ha; exact hrow u hu)
    simp only [List.length_map, List.length_range, smul_eq_mul] at houter
    calc _ ≤ adj.length * (M * 2 ^ M) := houter
      _ ≤ M * (M * 2 ^ M) := Nat.mul_le_mul_right _ hn
      _ = M * M * 2 ^ M := by ring
  have h1 : (encNat (matEdgeWeightSum adj mat)).length ≤ (encNat (M * M * 2 ^ M)).length := by
    rw [length_encNat_eq_size, length_encNat_eq_size]; exact Nat.size_le_size hsum_le
  have h2 := length_encNat_mul_le (M * M) (2 ^ M)
  have h3 := length_encNat_mul_le M M
  have h4 : (encNat M).length ≤ M := by rw [length_encNat_eq_size]; exact Nat.size_le_self M
  have h5 : (encNat (2 ^ M)).length ≤ M + 1 := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self M))
  omega

end Papers.arxiv_2410_08170
