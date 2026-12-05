module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Sutcliffe, "Smarter k-Partitioning
   of ZX-Diagrams for Improved Quantum Circuit Simulation", arXiv:2409.00828,
   https://arxiv.org/abs/2409.00828. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CSP.FactorTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Explicit
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pairwise Partition Regrouping and Algorithm 1 Soundness

This module formalizes Sections 3.2 and 3.3 (including Equation (1), Table 1, and Algorithm 1
`regroup_pair`) of Matthew Sutcliffe, *"Smarter k-Partitioning of ZX-Diagrams for Improved
Quantum Circuit Simulation"* (`arXiv:2409.00828`, `main.tex:133-271`).

We represent partitioned ZX-diagram segments directly on the canonical upstream carrier
`Cslib.Logic.PL.CSP.FactorTable R V` (with `R = ℂ` in quantum circuit simulation and
polymorphic `[CommSemiring R]` throughout), bridging Sutcliffe's MSB-first bitstring indexing
in Table 1 / Algorithm 1 directly to `Cslib.Logic.PL.CSP.FactorTable.contraction` and
`Cslib.Circuits.Frontier.ExplicitTensorNetwork.contraction`.

## Main definitions

* `Papers.arxiv_2409_00828.Segment`: alias for `Cslib.Logic.PL.CSP.FactorTable R V`.
* `Papers.arxiv_2409_00828.decToBin`, `Papers.arxiv_2409_00828.binToDec`,
  `Papers.arxiv_2409_00828.localiseBits`: MSB-first binary encoding/decoding and parameter
  bitstring localization (`alg:regroupPseudo`, `main.tex:225-236`).
* `Papers.arxiv_2409_00828.commonParams`, `Papers.arxiv_2409_00828.exclusiveParams`,
  `Papers.arxiv_2409_00828.eliminatedParams`: the union `A ∪ B`, hypergraph-aware surviving
  parameters `A Δ* B = (A Δ B) ∪ (A ∩ B ∩ R)`, and summed-out parameters `(A ∩ B) \ R`.
* `Papers.arxiv_2409_00828.regroupPair`: executable Lean implementation of Algorithm 1
  (`alg:regroupPseudo`, `main.tex:211-250`).
* `Papers.arxiv_2409_00828.regroupStep`: one pairwise regrouping step on a segment network.
* `Papers.arxiv_2409_00828.EveryParamShared`: invariant that every active cut parameter
  connects at least two segments.

## Main results

* `Papers.arxiv_2409_00828.msbContraction_eq_factorTable` and
  `Papers.arxiv_2409_00828.msbContractionOn_eq_explicitTensorNetwork`: exact bridges to
  `Cslib.Logic.PL.CSP.FactorTable.contraction` and `ExplicitTensorNetwork.contraction`.
* `Papers.arxiv_2409_00828.msbEval_regroupPair`: exact sum-product characterization of
  Algorithm 1 (`alg:regroupPseudo`).
* `Papers.arxiv_2409_00828.msbContraction_regroupStep`: pairwise regrouping preserves the
  global contraction unconditionally over any commutative semiring.
* `Papers.arxiv_2409_00828.everyParamShared_regroupStep` and
  `Papers.arxiv_2409_00828.singleton_entry_eq_msbContraction`: shared-cut invariance and
  exact 1-scalar termination (`main.tex:179, 315`).
* `Papers.arxiv_2409_00828.table1_regroup_exact`,
  `Papers.arxiv_2409_00828.abcd_regroup_sound`,
  `Papers.arxiv_2409_00828.three_way_hyperedge_witness`: exact verification of Table 1,
  Equation (1), and a non-degenerate 3-way hyperedge witness.
-/

public section

namespace Papers.arxiv_2409_00828

open Cslib.Logic.PL.CSP Cslib.Circuits.Frontier
open scoped BigOperators Finset

/-- A partitioned ZX-diagram segment storing its ordered local cut parameters (`scope`) and
precomputed table of `2 ^ scope.length` scalars (`entries`), reusing
`Cslib.Logic.PL.CSP.FactorTable` directly. -/
public abbrev Segment (R V : Type*) := FactorTable R V

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD, hi]

private lemma array_getD_set_self {R : Type*} [Zero R] (a : Array R) {i : ℕ} (v : R)
    (hi : i < a.size) : (a.set i v hi).getD i 0 = v := by
  simp [Array.getD, hi]

private lemma array_getD_set_ne {R : Type*} [Zero R] (a : Array R) {i j : ℕ} (v : R)
    (hi : i < a.size) (hne : i ≠ j) : (a.set i v hi).getD j 0 = a.getD j 0 := by
  by_cases hj : j < a.size
  · simp [Array.getD, hj, hne]
  · simp [Array.getD, hj]

private lemma list_range_map_sum_eq_fin_sum {R : Type*} [AddCommMonoid R] (m : ℕ)
    (f : ℕ → R) : ((List.range m).map f).sum = ∑ i : Fin m, f i.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

/-! ### MSB-first bitstrings and localization (`alg:regroupPseudo`) -/

/-- Interpret an MSB-first list of bits as a natural number (`bin_to_dec` in Algorithm 1,
`main.tex:230-237`). -/
@[expose] def binToDec (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b ↦ 2 * acc + b.toNat) 0

/-- Convert a natural number `i` to an `n`-bit MSB-first binary list (`dec_to_bin(i, n)` in
Algorithm 1, `main.tex:225`). -/
@[expose] def decToBin (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n + 1 => decToBin (i / 2) n ++ [decide (i % 2 = 1)]

/-- Localize an MSB-first bitstring `bs` indexed by `params` onto the parameter list `subset`
(`localise_bits(bitstr, P, p)` in Algorithm 1, `main.tex:228-236`). -/
@[expose] def localiseBits {V : Type*} [DecidableEq V]
    (bs : List Bool) (params subset : List V) : List Bool :=
  subset.map fun v ↦ bs.getD (params.idxOf v) false

@[simp]
theorem binToDec_nil : binToDec [] = 0 := rfl

/-- Appending one LSB bit `b` shifts `binToDec` left and adds `b.toNat`. -/
theorem binToDec_append_singleton (bs : List Bool) (b : Bool) :
    binToDec (bs ++ [b]) = 2 * binToDec bs + b.toNat := by
  simp [binToDec]

/-- MSB-first `binToDec bs` equals Mathlib's `Nat.ofDigits 2` on the reversed bitstring. -/
theorem binToDec_eq_ofDigits_reverse (bs : List Bool) :
    binToDec bs = Nat.ofDigits 2 (bs.reverse.map Bool.toNat) := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [binToDec_append_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, Nat.ofDigits_cons, ← ih, add_comm]

/-- MSB-first `binToDec bs` equals `Cslib.BitString.lsbValue bs.reverse`. -/
theorem binToDec_eq_lsbValue_reverse (bs : List Bool) :
    binToDec bs = Cslib.BitString.lsbValue bs.reverse := by
  rw [binToDec_eq_ofDigits_reverse, Cslib.Logic.PL.CSP.ofDigits_two_eq_lsbValue]

/-- Prepending one MSB bit `b` adds `b.toNat * 2 ^ bs.length`. -/
theorem binToDec_cons (b : Bool) (bs : List Bool) :
    binToDec (b :: bs) = b.toNat * 2 ^ bs.length + binToDec bs := by
  induction bs using List.reverseRecOn with
  | nil => simp [binToDec]
  | append_singleton l c ih =>
    rw [← List.cons_append, binToDec_append_singleton, ih, binToDec_append_singleton,
      List.length_append, List.length_singleton, pow_succ]
    ring

@[simp]
theorem length_decToBin (i n : ℕ) : (decToBin i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [decToBin, ih]

@[simp]
theorem length_localiseBits {V : Type*} [DecidableEq V]
    (bs : List Bool) (params subset : List V) :
    (localiseBits bs params subset).length = subset.length := by
  simp [localiseBits]

/-- `binToDec bs` is strictly below `2 ^ bs.length`. -/
theorem binToDec_lt_two_pow (bs : List Bool) : binToDec bs < 2 ^ bs.length := by
  rw [binToDec_eq_ofDigits_reverse]
  have hlt : ∀ x ∈ bs.reverse.map Bool.toNat, x < 2 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    cases b <;> decide
  simpa [List.length_map, List.length_reverse] using
    Cslib.Logic.PL.CSP.ofDigits_lt_pow_length (d := 2) _ hlt

/-- Round-trip: `binToDec (decToBin i n) = i` for all `i < 2 ^ n`. -/
theorem binToDec_decToBin {i n : ℕ} (hi : i < 2 ^ n) : binToDec (decToBin i n) = i := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero] at hi
    have h0 : i = 0 := by omega
    subst h0
    rfl
  | succ n ih =>
    have hdiv : i / 2 < 2 ^ n := by
      rw [pow_succ'] at hi
      omega
    rw [decToBin, binToDec_append_singleton, ih hdiv]
    have hmod : (decide (i % 2 = 1)).toNat = i % 2 := by
      rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hmod]
    omega

/-- Round-trip: `decToBin (binToDec bs) bs.length = bs`. -/
theorem decToBin_binToDec (bs : List Bool) : decToBin (binToDec bs) bs.length = bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [binToDec_append_singleton, List.length_append, List.length_singleton, decToBin]
    have hdiv : (2 * binToDec l + b.toNat) / 2 = binToDec l := by
      cases b
      · simp
      · simp only [Bool.toNat_true]; omega
    have hmod : decide ((2 * binToDec l + b.toNat) % 2 = 1) = b := by
      cases b <;> simp
    rw [hdiv, hmod, ih]

/-- Equal-length bitstrings with the same `binToDec` value are equal. -/
theorem binToDec_injective_of_length_eq {bs₁ bs₂ : List Bool}
    (hlen : bs₁.length = bs₂.length) (h : binToDec bs₁ = binToDec bs₂) : bs₁ = bs₂ := by
  rw [← decToBin_binToDec bs₁, ← decToBin_binToDec bs₂, hlen, h]

/-- Bit `k < n` (from MSB) of `decToBin i n` equals `i.testBit (n - 1 - k)`. -/
theorem getElem_decToBin (i n k : ℕ) (hk : k < n) :
    (decToBin i n)[k]'(by simpa using hk) = i.testBit (n - 1 - k) := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    simp only [decToBin]
    by_cases hkn : k < n
    · rw [List.getElem_append_left (by simpa using hkn), ih (i / 2) k hkn]
      have hsub : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
      rw [hsub, Nat.testBit_succ]
    · have hkeq : k = n := by omega
      subst hkeq
      rw [List.getElem_append_right (by simp)]
      simp only [length_decToBin, Nat.sub_self, List.getElem_singleton, Nat.add_sub_cancel,
        Nat.testBit_zero]

/-- Localizing `params.map x` onto `subset ⊆ params` yields `subset.map x`. -/
theorem localiseBits_map_of_subset {V : Type*} [DecidableEq V]
    {params subset : List V} (hsub : ∀ v ∈ subset, v ∈ params) (x : V → Bool) :
    localiseBits (params.map x) params subset = subset.map x := by
  rw [localiseBits]
  refine List.map_congr_left fun v hv ↦ ?_
  have hvmem : v ∈ params := hsub v hv
  have hlt : params.idxOf v < (params.map x).length := by
    rw [List.length_map]
    exact List.idxOf_lt_length_of_mem hvmem
  rw [list_getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_idxOf]

/-- Exact check of the `localise_bits` illustration from Algorithm 1 (`main.tex:229`):
`localise_bits("110", [A, B, C], [A, C]) = "10"`. -/
theorem localiseBits_paper_example :
    localiseBits [true, true, false] ([0, 1, 2] : List ℕ) [0, 2] = [true, false] := by
  decide

/-- One-step recursion equation for `decToBin`. -/
theorem decToBin_succ (i n : ℕ) :
    decToBin i (n + 1) = decToBin (i / 2) n ++ [decide (i % 2 = 1)] :=
  rfl

/-- Appending an unused parameter `p` to `params` leaves `localiseBits` unchanged. -/
theorem localiseBits_append_singleton_not_mem {V : Type*} [DecidableEq V]
    {bs : List Bool} {b : Bool} {ps subset : List V} {p : V} (hlen : bs.length = ps.length)
    (hsub : ∀ v ∈ subset, v ∈ ps) :
    localiseBits (bs ++ [b]) (ps ++ [p]) subset = localiseBits bs ps subset := by
  simp only [localiseBits]
  refine List.map_congr_left fun v hv ↦ ?_
  have hvps : v ∈ ps := hsub v hv
  have hidx : (ps ++ [p]).idxOf v = ps.idxOf v := List.idxOf_append_of_mem hvps
  have hlt : ps.idxOf v < bs.length := by
    rw [hlen]
    exact List.idxOf_lt_length_of_mem hvps
  rw [hidx, list_getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt,
    list_getD_eq_getElem _ _ hlt]

/-- Appending a fresh included parameter `p` to both `params` and `subset` appends bit `b` to
`localiseBits`. -/
theorem localiseBits_append_singleton_mem {V : Type*} [DecidableEq V]
    {bs : List Bool} {b : Bool} {ps subset' : List V} {p : V} (hlen : bs.length = ps.length)
    (hp : p ∉ ps) (hsub : ∀ v ∈ subset', v ∈ ps) :
    localiseBits (bs ++ [b]) (ps ++ [p]) (subset' ++ [p]) =
      localiseBits bs ps subset' ++ [b] := by
  simp only [localiseBits, List.map_append, List.map_singleton]
  congr 1
  · exact localiseBits_append_singleton_not_mem hlen hsub
  · have hidx : (ps ++ [p]).idxOf p = ps.length := by
      rw [List.idxOf_append_of_notMem hp, List.idxOf_cons_self, add_zero]
    rw [hidx, ← hlen, list_getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
    simp

/-! ### MSB segment evaluation and bridges to `CslibFrontier` -/

/-- Reverse a segment's parameter list to convert between MSB-first and `FactorTable`'s LSB-first
indexing while keeping the underlying scalar array unchanged. -/
@[expose] def reverseScope {R V : Type*} (s : Segment R V) : FactorTable R V :=
  { scope := s.scope.reverse, entries := s.entries }

/-- Evaluate a segment under an assignment `x : V → Bool` using MSB-first binary indexing
(`binToDec`), matching Table 1 and Algorithm 1 (`main.tex:192-250`). -/
@[expose] def msbEval {R V : Type*} [Zero R] (s : Segment R V) (x : V → Bool) : R :=
  s.entries.getD (binToDec (s.scope.map x)) 0

/-- MSB evaluation depends only on values assigned to `s.scope`. -/
theorem msbEval_congr {R V : Type*} [Zero R] {s : Segment R V} {x y : V → Bool}
    (h : ∀ v ∈ s.scope, x v = y v) : msbEval s x = msbEval s y := by
  simp only [msbEval]
  congr 2
  exact List.map_congr_left h

/-- MSB evaluation of `s` equals `Cslib.Logic.PL.CSP.FactorTable.evalAt 2` of `reverseScope s`. -/
theorem msbEval_eq_factorTable_evalAt {R V : Type*} [Zero R] (s : Segment R V) (x : V → Bool) :
    msbEval s x = (reverseScope s).evalAt 2 (fun v ↦ (x v).toNat) := by
  simp only [msbEval, reverseScope, FactorTable.evalAt, binToDec_eq_ofDigits_reverse,
    List.map_reverse, List.map_map]
  rfl

/-- Global contraction of a list of segments over a declared parameter set `declared`, using
MSB-first segment indexing (`eqn:abcdSummandTerms`, `main.tex:144`). -/
@[expose] def msbContractionOn {R V : Type*} [Semiring R] [DecidableEq V]
    (segs : List (Segment R V)) (declared : Finset V) : R :=
  ∑ x : declared → Bool,
    (segs.map fun s ↦ msbEval s fun v ↦ if h : v ∈ declared then x ⟨v, h⟩ else false).prod

/-- Global contraction of a list of segments over all occurring cut parameters
`FactorTable.vars segs`. -/
@[expose] def msbContraction {R V : Type*} [Semiring R] [DecidableEq V]
    (segs : List (Segment R V)) : R :=
  msbContractionOn segs (FactorTable.vars segs)

@[simp]
theorem vars_map_reverseScope {R V : Type*} [DecidableEq V] (segs : List (Segment R V)) :
    FactorTable.vars (segs.map reverseScope) = FactorTable.vars segs := by
  ext v
  simp [FactorTable.vars, reverseScope]

/-- Bridge to `Cslib.Logic.PL.CSP.FactorTable.contractionOn`: MSB segment contraction equals
LSB `FactorTable.contractionOn 2` after reversing each segment's scope list. -/
theorem msbContractionOn_eq_factorTable {R V : Type*} [Semiring R] [DecidableEq V]
    (segs : List (Segment R V)) (declared : Finset V) :
    msbContractionOn segs declared =
      FactorTable.contractionOn 2 (segs.map reverseScope) declared := by
  let eBit : Bool ≃ Fin 2 :=
    { toFun := fun b ↦ ⟨b.toNat, by cases b <;> decide⟩
      invFun := fun k ↦ decide (k.1 = 1)
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  let eAssign : (declared → Bool) ≃ (declared → Fin 2) :=
    Equiv.piCongrRight fun _ ↦ eBit
  rw [msbContractionOn, FactorTable.contractionOn]
  refine Fintype.sum_equiv eAssign _ _ fun x ↦ ?_
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun s _ ↦ ?_
  simp only [Function.comp_def, msbEval_eq_factorTable_evalAt]
  refine FactorTable.evalAt_congr fun v _ ↦ ?_
  by_cases hv : v ∈ declared
  · simp [hv, eAssign, eBit]
  · simp [hv]

/-- Bridge to `Cslib.Logic.PL.CSP.FactorTable.contraction`: MSB segment contraction over all
occurring parameters equals `FactorTable.contraction 2` on reversed scopes. -/
theorem msbContraction_eq_factorTable {R V : Type*} [Semiring R] [DecidableEq V]
    (segs : List (Segment R V)) :
    msbContraction segs = FactorTable.contraction 2 (segs.map reverseScope) := by
  rw [msbContraction, FactorTable.contraction, vars_map_reverseScope,
    msbContractionOn_eq_factorTable]

/-- Bridge to `Cslib.Circuits.Frontier.ExplicitTensorNetwork.contraction` for `ℕ`-named cut
parameters `0, ..., m - 1`. -/
theorem msbContractionOn_eq_explicitTensorNetwork {R : Type*} [CommSemiring R]
    (m : ℕ) (segs : List (Segment R ℕ)) :
    msbContractionOn segs (Finset.range m) =
      (FactorTable.toExplicitTensorNetwork m (segs.map reverseScope)).contraction := by
  rw [msbContractionOn_eq_factorTable, FactorTable.contraction_toExplicitTensorNetwork]

/-- Disconnected subgraphs multiply (`sec:background:partitioning`, `main.tex:93`): if two lists
of segments share no cut parameters, their combined contraction is the product of their
independent contractions (directly reusing `FactorTable.contraction_append_of_disjoint`). -/
theorem msbContraction_append_of_disjoint {R V : Type*} [CommSemiring R] [DecidableEq V]
    {segs₁ segs₂ : List (Segment R V)}
    (hdisj : Disjoint (FactorTable.vars segs₁) (FactorTable.vars segs₂)) :
    msbContraction (segs₁ ++ segs₂) = msbContraction segs₁ * msbContraction segs₂ := by
  rw [msbContraction_eq_factorTable, msbContraction_eq_factorTable, msbContraction_eq_factorTable,
    List.map_append]
  refine FactorTable.contraction_append_of_disjoint 2 ?_
  simpa only [vars_map_reverseScope] using hdisj

/-! ### Collective, exclusive (`Δ*`), and eliminated parameter sets -/

/-- Collective parameter list `segA.localParams ∪ segB.localParams` (`commonParams` in
Algorithm 1, `main.tex:216`). -/
@[expose] def commonParams {V : Type*} [DecidableEq V] (pA pB : List V) : List V :=
  (pA ++ pB).dedup

/-- Hypergraph-aware surviving parameters `segA.localParams Δ* segB.localParams =
(A Δ B) ∪ (A ∩ B ∩ R)` (`exclusiveParams` in Algorithm 1, `main.tex:217-218`). -/
@[expose] def exclusiveParams {V : Type*} [DecidableEq V] (pA pB restVars : List V) : List V :=
  (commonParams pA pB).filter fun v ↦
    decide ((v ∈ pA ∧ v ∉ pB) ∨ (v ∈ pB ∧ v ∉ pA) ∨
      (v ∈ pA ∧ v ∈ pB ∧ v ∈ restVars))

/-- Parameters eliminated (summed out) when regrouping `pA` and `pB` in the presence of
`restVars`: those belonging to both `pA` and `pB` and to no other segment. -/
@[expose] def eliminatedParams {V : Type*} [DecidableEq V] (pA pB restVars : List V) : Finset V :=
  (pA.toFinset ∩ pB.toFinset) \ restVars.toFinset

theorem nodup_commonParams {V : Type*} [DecidableEq V] (pA pB : List V) :
    (commonParams pA pB).Nodup :=
  List.nodup_dedup _

theorem nodup_exclusiveParams {V : Type*} [DecidableEq V] (pA pB restVars : List V) :
    (exclusiveParams pA pB restVars).Nodup :=
  (nodup_commonParams pA pB).filter _

theorem exclusiveParams_sublist_commonParams {V : Type*} [DecidableEq V]
    (pA pB restVars : List V) :
    (exclusiveParams pA pB restVars).Sublist (commonParams pA pB) :=
  List.filter_sublist

theorem mem_commonParams_iff {V : Type*} [DecidableEq V] {pA pB : List V} {v : V} :
    v ∈ commonParams pA pB ↔ v ∈ pA ∨ v ∈ pB := by
  simp [commonParams]

theorem toFinset_commonParams {V : Type*} [DecidableEq V] (pA pB : List V) :
    (commonParams pA pB).toFinset = pA.toFinset ∪ pB.toFinset := by
  ext v
  simp [commonParams]

/-- Exact set characterization of `exclusiveParams` (`Δ*`, `main.tex:218`):
`(A Δ B) ∪ (A ∩ B ∩ R)`. -/
theorem toFinset_exclusiveParams {V : Type*} [DecidableEq V] (pA pB restVars : List V) :
    (exclusiveParams pA pB restVars).toFinset =
      symmDiff pA.toFinset pB.toFinset ∪
        (pA.toFinset ∩ pB.toFinset ∩ restVars.toFinset) := by
  ext v
  simp only [exclusiveParams, List.toFinset_filter, Finset.mem_filter, List.mem_toFinset,
    mem_commonParams_iff, decide_eq_true_eq, Finset.mem_union, Finset.mem_symmDiff,
    Finset.mem_inter]
  tauto

/-- `exclusiveParams` is precisely the complement of `eliminatedParams` inside `commonParams`. -/
theorem toFinset_exclusiveParams_eq_sdiff {V : Type*} [DecidableEq V]
    (pA pB restVars : List V) :
    (exclusiveParams pA pB restVars).toFinset =
      (pA.toFinset ∪ pB.toFinset) \ eliminatedParams pA pB restVars := by
  ext v
  simp only [toFinset_exclusiveParams, eliminatedParams, Finset.mem_union, Finset.mem_symmDiff,
    Finset.mem_inter, Finset.mem_sdiff]
  tauto

/-- On a 2-uniform connectivity graph (no cut parameter belongs to 3 or more segments),
`exclusiveParams` reduces to the ordinary symmetric difference `A Δ B` (`main.tex:278`). -/
theorem toFinset_exclusiveParams_eq_symmDiff_of_disjoint {V : Type*} [DecidableEq V]
    {pA pB restVars : List V} (h : Disjoint (pA.toFinset ∩ pB.toFinset) restVars.toFinset) :
    (exclusiveParams pA pB restVars).toFinset = symmDiff pA.toFinset pB.toFinset := by
  rw [toFinset_exclusiveParams, Finset.disjoint_iff_inter_eq_empty.mp h, Finset.union_empty]

/-- Size bound: regrouping never creates a segment with more parameters than `commonParams`
(`main.tex:505`). -/
theorem length_exclusiveParams_le_commonParams {V : Type*} [DecidableEq V]
    (pA pB restVars : List V) :
    (exclusiveParams pA pB restVars).length ≤ (commonParams pA pB).length :=
  (exclusiveParams_sublist_commonParams pA pB restVars).length_le

/-! ### Algorithm 1 (`regroup_pair`) and exact entry-level soundness -/

/-- Executable Lean implementation of Algorithm 1 (`regroup_pair`, `alg:regroupPseudo`,
`main.tex:211-250`): iterates `i = 0, ..., 2^n - 1` over `commonParams`, localizes the bitstring
onto `segA`, `segB`, and `exclusiveParams`, multiplies the looked-up scalars, and accumulates
into `newScalars`. -/
@[expose] def regroupPair {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (segA segB : Segment R V) (restVars : List V) : Segment R V :=
  let common := commonParams segA.scope segB.scope
  let excl := exclusiveParams segA.scope segB.scope restVars
  let n := common.length
  let m := excl.length
  let init : Array R := Array.replicate (2 ^ m) 0
  let finalScalars := (List.range (2 ^ n)).foldl (fun acc i ↦
    let bitstr := decToBin i n
    let ab := localiseBits bitstr common segA.scope
    let bc := localiseBits bitstr common segB.scope
    let prodVal := segA.entries.getD (binToDec ab) 0 * segB.entries.getD (binToDec bc) 0
    let acIdx := binToDec (localiseBits bitstr common excl)
    if h : acIdx < acc.size then
      acc.set acIdx (acc[acIdx] + prodVal) h
    else
      acc) init
  { scope := excl, entries := finalScalars }

private lemma foldl_array_add_size {R α : Type*} [Add R] (l : List α)
    (idx : α → ℕ) (val : α → R) (init : Array R) :
    (l.foldl (fun acc a ↦
      if h : idx a < acc.size then acc.set (idx a) (acc[idx a] + val a) h else acc) init).size =
      init.size := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split_ifs with h
    · simp
    · rfl

private lemma foldl_array_add_getD {R α : Type*} [AddCommMonoid R] (l : List α)
    (idx : α → ℕ) (val : α → R) (init : Array R) (k : ℕ) (hk : k < init.size) :
    (l.foldl (fun acc a ↦
      if h : idx a < acc.size then acc.set (idx a) (acc[idx a] + val a) h else acc) init).getD k 0 =
      init.getD k 0 + (l.map fun a ↦ if idx a = k then val a else 0).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hsz :
        (if h : idx a < init.size then init.set (idx a) (init[idx a] + val a) h else init).size =
          init.size := by
      split_ifs <;> simp
    rw [ih _ (by omega)]
    by_cases ha : idx a = k
    · have hlt : idx a < init.size := by omega
      rw [dite_eq_left hlt, ite_eq_left ha]
      have hset :
          (init.set (idx a) (init[idx a] + val a) hlt).getD k 0 = init.getD k 0 + val a := by
        subst ha
        rw [array_getD_set_self]
        simp [Array.getD, hlt]
      rw [hset, add_assoc]
    · rw [ite_eq_right ha, zero_add]
      split_ifs with hlt
      · rw [array_getD_set_ne init _ hlt ha]
        simp [Array.getD, hk]
      · rfl

/-- The output scope of `regroupPair` is `exclusiveParams`. -/
theorem regroupPair_scope {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (segA segB : Segment R V) (restVars : List V) :
    (regroupPair segA segB restVars).scope = exclusiveParams segA.scope segB.scope restVars :=
  rfl

/-- `regroupPair` always produces a well-formed radix-2 factor table of size
`2 ^ exclusiveParams.length` (`main.tex:222`). -/
theorem regroupPair_wellFormed {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (segA segB : Segment R V) (restVars : List V) :
    (regroupPair segA segB restVars).WellFormed 2 := by
  simp only [FactorTable.WellFormed, regroupPair]
  rw [foldl_array_add_size]
  simp

/-- The output scope of `regroupPair` is duplicate-free. -/
theorem regroupPair_nodup {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (segA segB : Segment R V) (restVars : List V) :
    (regroupPair segA segB restVars).scope.Nodup :=
  nodup_exclusiveParams _ _ _

/-- Number of loop iterations executed by `regroupPair`: `2 ^ |P_A ∪ P_B|` (`main.tex:224`). -/
theorem regroupPair_loop_count {V : Type*} [DecidableEq V] (pA pB : List V) :
    (List.range (2 ^ (commonParams pA pB).length)).length =
      2 ^ (pA.toFinset ∪ pB.toFinset).card := by
  rw [List.length_range, ← toFinset_commonParams,
    List.toFinset_card_of_nodup (nodup_commonParams pA pB)]

/-- Exact thread-sum characterization of entry `k < 2 ^ m` of `regroupPair`, used directly by
both the global soundness theorem and the Appendix A CUDA kernel equivalence proof. -/
theorem regroupPair_entry_eq_sum_fin {R V : Type*} [AddCommMonoid R] [Mul R] [DecidableEq V]
    (segA segB : Segment R V) (restVars : List V)
    (k : ℕ) (hk : k < 2 ^ (exclusiveParams segA.scope segB.scope restVars).length) :
    let common := commonParams segA.scope segB.scope
    let excl := exclusiveParams segA.scope segB.scope restVars
    (regroupPair segA segB restVars).entries.getD k 0 =
      ∑ idx : Fin (2 ^ common.length),
        let bitstr := decToBin idx.1 common.length
        if binToDec (localiseBits bitstr common excl) = k then
          segA.entries.getD (binToDec (localiseBits bitstr common segA.scope)) 0 *
            segB.entries.getD (binToDec (localiseBits bitstr common segB.scope)) 0
        else 0 := by
  intro common excl
  dsimp only [regroupPair]
  rw [foldl_array_add_getD (List.range (2 ^ common.length))
    (fun i ↦ binToDec (localiseBits (decToBin i common.length) common excl))
    (fun i ↦
      segA.entries.getD (binToDec (localiseBits (decToBin i common.length) common segA.scope)) 0 *
      segB.entries.getD (binToDec (localiseBits (decToBin i common.length) common segB.scope)) 0)
    (Array.replicate (2 ^ excl.length) 0) k (by simpa [excl] using hk)]
  have hinit : (Array.replicate (2 ^ excl.length) (0 : R)).getD k 0 = 0 := by
    simp [Array.getD]
  rw [hinit, zero_add, list_range_map_sum_eq_fin_sum]

/-- **Exact semantic soundness of Algorithm 1 (`alg:regroupPseudo`)**: evaluating
`regroupPair segA segB restVars` at any Boolean assignment `e : V → Bool` equals summing
`msbEval segA x * msbEval segB x` over all assignments to the eliminated parameters
`K = (P_A ∩ P_B) \ restVars`. -/
theorem msbEval_regroupPair {R V : Type*} [CommSemiring R] [DecidableEq V]
    (segA segB : Segment R V) (restVars : List V) (e : V → Bool) :
    msbEval (regroupPair segA segB restVars) e =
      ∑ w : eliminatedParams segA.scope segB.scope restVars → Bool,
        msbEval segA
            (fun v ↦ if h : v ∈ eliminatedParams segA.scope segB.scope restVars
              then w ⟨v, h⟩ else e v) *
          msbEval segB
            (fun v ↦ if h : v ∈ eliminatedParams segA.scope segB.scope restVars
              then w ⟨v, h⟩ else e v) := by
  set common := commonParams segA.scope segB.scope
  set excl := exclusiveParams segA.scope segB.scope restVars
  set elim := eliminatedParams segA.scope segB.scope restVars
  set n := common.length
  set m := excl.length
  have hnd : common.Nodup := nodup_commonParams segA.scope segB.scope
  have hsubA : ∀ v ∈ segA.scope, v ∈ common := fun v hv ↦
    mem_commonParams_iff.mpr (Or.inl hv)
  have hsubB : ∀ v ∈ segB.scope, v ∈ common := fun v hv ↦
    mem_commonParams_iff.mpr (Or.inr hv)
  have hsubE : ∀ v ∈ excl, v ∈ common := fun v hv ↦
    (exclusiveParams_sublist_commonParams segA.scope segB.scope restVars).subset hv
  set k : ℕ := binToDec (excl.map e)
  have hk : k < 2 ^ m := by
    simpa [k, m, List.length_map] using binToDec_lt_two_pow (excl.map e)
  change (regroupPair segA segB restVars).entries.getD k 0 = _
  rw [regroupPair_entry_eq_sum_fin segA segB restVars k hk]
  -- Reindex `Fin (2 ^ n)` via assignments `common.toFinset → Bool`.
  let toBitFn (i : Fin (2 ^ n)) : common.toFinset → Bool :=
    fun v ↦ (decToBin i.1 n).getD (common.idxOf v.1) false
  let ofBitFn (f : common.toFinset → Bool) : Fin (2 ^ n) :=
    ⟨binToDec (common.map fun v ↦ if h : v ∈ common.toFinset then f ⟨v, h⟩ else false), by
      simpa [n, List.length_map] using
        binToDec_lt_two_pow (common.map fun v ↦
          if h : v ∈ common.toFinset then f ⟨v, h⟩ else false)⟩
  let eIdx : (common.toFinset → Bool) ≃ Fin (2 ^ n) :=
    { toFun := ofBitFn
      invFun := toBitFn
      left_inv := fun f ↦ by
        funext ⟨v, hv⟩
        have hvmem : v ∈ common := List.mem_toFinset.mp hv
        have hdec : decToBin (ofBitFn f).1 n =
            common.map fun u ↦ if h : u ∈ common.toFinset then f ⟨u, h⟩ else false := by
          simpa [ofBitFn, n, List.length_map] using
            decToBin_binToDec (common.map fun u ↦
              if h : u ∈ common.toFinset then f ⟨u, h⟩ else false)
        have hlt : common.idxOf v < (decToBin (ofBitFn f).1 n).length := by
          rw [length_decToBin]
          exact List.idxOf_lt_length_of_mem hvmem
        simp only [toBitFn]
        rw [list_getD_eq_getElem _ _ hlt]
        simp only [hdec, List.getElem_map, List.getElem_idxOf, hv, ↓reduceDIte]
      right_inv := fun i ↦ by
        apply Fin.ext
        have hmap :
            (common.map fun v ↦
                if h : v ∈ common.toFinset then toBitFn i ⟨v, h⟩ else false) =
              decToBin i.1 n := by
          refine List.ext_getElem (by simp [n]) fun j hj₁ hj₂ ↦ ?_
          have hjc : j < common.length := by simpa using hj₁
          rw [List.getElem_map]
          have hmem : common[j]'hjc ∈ common.toFinset :=
            List.mem_toFinset.mpr (List.getElem_mem hjc)
          simp only [hmem, ↓reduceDIte, toBitFn]
          rw [List.Nodup.idxOf_getElem hnd j hjc]
          exact list_getD_eq_getElem _ _ hj₂
        simp only [ofBitFn, hmap]
        exact binToDec_decToBin i.2 }
  rw [← Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl]
  -- Simplify each summand at `f : common.toFinset → Bool`.
  have hterm : ∀ f : common.toFinset → Bool,
      (let bitstr := decToBin (eIdx f).1 n
       if binToDec (localiseBits bitstr common excl) = k then
         segA.entries.getD (binToDec (localiseBits bitstr common segA.scope)) 0 *
           segB.entries.getD (binToDec (localiseBits bitstr common segB.scope)) 0
       else 0) =
      let extF : V → Bool := fun v ↦ if h : v ∈ common.toFinset then f ⟨v, h⟩ else false
      if ∀ v ∈ excl, extF v = e v then
        msbEval segA extF * msbEval segB extF
      else 0 := by
    intro f
    set extF : V → Bool := fun v ↦ if h : v ∈ common.toFinset then f ⟨v, h⟩ else false
    have hdec : decToBin (eIdx f).1 n = common.map extF := by
      simpa [eIdx, ofBitFn, extF, n, List.length_map] using
        decToBin_binToDec (common.map extF)
    have hlocE : localiseBits (common.map extF) common excl = excl.map extF :=
      localiseBits_map_of_subset hsubE extF
    have hlocA : localiseBits (common.map extF) common segA.scope = segA.scope.map extF :=
      localiseBits_map_of_subset hsubA extF
    have hlocB : localiseBits (common.map extF) common segB.scope = segB.scope.map extF :=
      localiseBits_map_of_subset hsubB extF
    have hcond : binToDec (excl.map extF) = k ↔ ∀ v ∈ excl, extF v = e v := by
      constructor
      · intro h
        have hlist := binToDec_injective_of_length_eq (by simp) h
        intro v hv
        have hlt : excl.idxOf v < excl.length := List.idxOf_lt_length_of_mem hv
        have hget := congrArg (fun l ↦ l.getD (excl.idxOf v) false) hlist
        rw [list_getD_eq_getElem _ _ (by simpa using hlt),
          list_getD_eq_getElem _ _ (by simpa using hlt),
          List.getElem_map, List.getElem_map, List.getElem_idxOf] at hget
        exact hget
      · intro h
        exact congrArg binToDec (List.map_congr_left h)
    dsimp only
    rw [hdec, hlocE, hlocA, hlocB]
    exact if_congr hcond rfl rfl
  rw [Finset.sum_congr rfl fun f _ ↦ hterm f]
  -- Split `common.toFinset = excl.toFinset ⊔ elim`.
  have hdisj : Disjoint excl.toFinset elim := by
    rw [toFinset_exclusiveParams_eq_sdiff]
    exact disjoint_sdiff_self_left
  have hunion : excl.toFinset ∪ elim = common.toFinset := by
    rw [toFinset_exclusiveParams_eq_sdiff, toFinset_commonParams]
    refine Finset.sdiff_union_of_subset ?_
    intro v hv
    simp only [eliminatedParams, Finset.mem_sdiff, Finset.mem_inter] at hv
    exact Finset.mem_union_left _ hv.1.1
  let eDom : (excl.toFinset ∪ elim : Finset V) ≃ common.toFinset :=
    Equiv.subtypeEquivRight fun v ↦ by rw [hunion]
  let eSplit : (common.toFinset → Bool) ≃ (excl.toFinset → Bool) × (elim → Bool) :=
    (Equiv.piCongrLeft' (fun _ ↦ Bool) eDom.symm).trans
      (Equiv.piFinsetUnion (fun _ ↦ Bool) hdisj).symm
  rw [← Fintype.sum_equiv eSplit.symm _ _ fun _ ↦ rfl, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  let eFixed : excl.toFinset → Bool := fun v ↦ e v.1
  rw [Finset.sum_eq_single eFixed]
  · have hagree : ∀ v ∈ excl,
        (if h : v ∈ common.toFinset then (eSplit.symm (eFixed, w)) ⟨v, h⟩ else false) =
          e v := by
      intro v hv
      have hvE : v ∈ excl.toFinset := List.mem_toFinset.mpr hv
      have hvC : v ∈ common.toFinset := hunion ▸ Finset.mem_union_left _ hvE
      rw [dite_eq_left hvC]
      have hleft := Equiv.piFinsetUnion_left (fun _ ↦ Bool) hdisj (f := eFixed) (g := w)
        hvE (Finset.mem_union_left elim hvE)
      exact hleft
    rw [ite_eq_left hagree]
    have hmatch : ∀ v ∈ common,
        (if h : v ∈ common.toFinset then (eSplit.symm (eFixed, w)) ⟨v, h⟩ else false) =
          if h : v ∈ elim then w ⟨v, h⟩ else e v := by
      intro v hv
      have hvC : v ∈ common.toFinset := List.mem_toFinset.mpr hv
      by_cases hvK : v ∈ elim
      · rw [dite_eq_left hvC, dite_eq_left hvK]
        have hright := Equiv.piFinsetUnion_right (fun _ ↦ Bool) hdisj (f := eFixed) (g := w)
          hvK (Finset.mem_union_right excl.toFinset hvK)
        exact hright
      · have hvE : v ∈ excl := by
          have hvU : v ∈ excl.toFinset ∪ elim := hunion.symm ▸ hvC
          rcases Finset.mem_union.mp hvU with hE | hK
          · exact List.mem_toFinset.mp hE
          · exact absurd hK hvK
        rw [dite_eq_right hvK]
        exact hagree v hvE
    congr 1
    · exact msbEval_congr fun v hv ↦ hmatch v (hsubA v hv)
    · exact msbEval_congr fun v hv ↦ hmatch v (hsubB v hv)
  · intro g _ hg
    have hne : ∃ v ∈ excl,
        (if h : v ∈ common.toFinset then (eSplit.symm (g, w)) ⟨v, h⟩ else false) ≠ e v := by
      have hne_g : ∃ u : excl.toFinset, g u ≠ eFixed u := by
        by_contra h
        push Not at h
        exact hg (funext h)
      rcases hne_g with ⟨⟨v, hvE⟩, hgv⟩
      refine ⟨v, List.mem_toFinset.mp hvE, ?_⟩
      have hvC : v ∈ common.toFinset := hunion ▸ Finset.mem_union_left _ hvE
      rw [dite_eq_left hvC]
      have hleft := Equiv.piFinsetUnion_left (fun _ ↦ Bool) hdisj (f := g) (g := w)
        hvE (Finset.mem_union_left elim hvE)
      change Equiv.piFinsetUnion (fun _ ↦ Bool) hdisj (g, w) ⟨v, _⟩ ≠ e v
      rw [hleft]
      exact hgv
    rw [ite_eq_right (by push Not; exact hne)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Pairwise regrouping step on a segment network -/

/-- Remove two distinct indices `i ≠ j` from a list, preserving the remaining elements. -/
@[expose] def removeTwo {α : Type*} (l : List α) (i j : Fin l.length) : List α :=
  ((List.finRange l.length).filter fun k ↦ decide (k ≠ i ∧ k ≠ j)).map fun k ↦ l[k]

private lemma mem_removeTwo_iff {α : Type*} {l : List α} {i j : Fin l.length} {a : α} :
    a ∈ removeTwo l i j ↔ ∃ k : Fin l.length, k ≠ i ∧ k ≠ j ∧ l[k] = a := by
  simp [removeTwo, and_assoc]

private lemma length_removeTwo {α : Type*} (l : List α) {i j : Fin l.length} (hij : i ≠ j) :
    (removeTwo l i j).length = l.length - 2 := by
  rw [removeTwo, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  have hset :
      ((List.finRange l.length).filter fun k ↦ decide (k ≠ i ∧ k ≠ j)).toFinset =
        (Finset.univ : Finset (Fin l.length)) \ {i, j} := by
    ext k
    simp
  rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hij]

private lemma list_prod_eq_mul_mul_removeTwo {R α : Type*} [CommMonoid R]
    (l : List α) (f : α → R) {i j : Fin l.length} (hij : i ≠ j) :
    (l.map f).prod = f l[i] * f l[j] * ((removeTwo l i j).map f).prod := by
  have hmap_all : (l.map f).prod = ∏ k : Fin l.length, f l[k] := by
    have h1 : l.map f = (List.finRange l.length).map fun k ↦ f l[k] := by
      refine List.ext_getElem (by simp) (by simp)
    rw [h1, ← List.prod_toFinset _ (List.nodup_finRange _)]
    congr 1
    ext k
    simp
  have hmap_rem :
      ((removeTwo l i j).map f).prod =
        ∏ k ∈ (Finset.univ : Finset (Fin l.length)) \ {i, j}, f l[k] := by
    rw [removeTwo, List.map_map, ← List.prod_toFinset _ ((List.nodup_finRange _).filter _)]
    congr 1
    ext k
    simp
  rw [hmap_all, hmap_rem]
  have hsplit := Finset.prod_sdiff (s₁ := ({i, j} : Finset (Fin l.length)))
    (s₂ := Finset.univ) (f := fun k ↦ f l[k]) (Finset.subset_univ _)
  rw [Finset.prod_pair hij] at hsplit
  rw [← hsplit, mul_comm]

/-- One pairwise regrouping step on a segment network (`main.tex:161-179, 295`): replace segments
`i` and `j` (`i ≠ j`) by `regroupPair segs[i] segs[j] restVars`. -/
@[expose] def regroupStep {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (segs : List (Segment R V)) (i j : Fin segs.length) : List (Segment R V) :=
  let rest := removeTwo segs i j
  let restVars := rest.flatMap FactorTable.scope
  regroupPair segs[i] segs[j] restVars :: rest

/-- One pairwise regrouping step decreases the number of segments by 1 (`k → k - 1`,
`main.tex:270`). -/
theorem length_regroupStep {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (segs : List (Segment R V)) {i j : Fin segs.length} (hij : i ≠ j) :
    (regroupStep segs i j).length = segs.length - 1 := by
  have hge : 2 ≤ segs.length := by
    have hcard : 2 ≤ Fintype.card (Fin segs.length) := by
      have : ({i, j} : Finset (Fin segs.length)).card ≤ Finset.univ.card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_pair hij, Finset.card_univ] at this
      exact this
    simpa using hcard
  simp only [regroupStep, List.length_cons, length_removeTwo segs hij]
  omega

/-- Active parameters after one regrouping step are precisely the old parameters minus the
eliminated set `(P_i ∩ P_j) \ R`. -/
theorem vars_regroupStep {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    (segs : List (Segment R V)) {i j : Fin segs.length} (hij : i ≠ j) :
    FactorTable.vars (regroupStep segs i j) =
      FactorTable.vars segs \
        eliminatedParams segs[i].scope segs[j].scope
          ((removeTwo segs i j).flatMap FactorTable.scope) := by
  set rest := removeTwo segs i j
  set restVars := rest.flatMap FactorTable.scope
  have hvars_orig :
      FactorTable.vars segs =
        segs[i].scope.toFinset ∪ segs[j].scope.toFinset ∪ restVars.toFinset := by
    ext v
    simp only [FactorTable.vars, restVars, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
    constructor
    · rintro ⟨s, hs, hv⟩
      rcases List.mem_iff_getElem.mp hs with ⟨idx, hidx, rfl⟩
      let k : Fin segs.length := ⟨idx, hidx⟩
      by_cases hki : k = i
      · subst hki; exact Or.inl (Or.inl hv)
      · by_cases hkj : k = j
        · subst hkj; exact Or.inl (Or.inr hv)
        · exact Or.inr ⟨segs[k], mem_removeTwo_iff.mpr ⟨k, hki, hkj, rfl⟩, hv⟩
    · rintro ((hv | hv) | ⟨s, hs, hv⟩)
      · exact ⟨segs[i], List.getElem_mem _, hv⟩
      · exact ⟨segs[j], List.getElem_mem _, hv⟩
      · rcases mem_removeTwo_iff.mp hs with ⟨k, _, _, rfl⟩
        exact ⟨segs[k], List.getElem_mem _, hv⟩
  have hvars_new :
      FactorTable.vars (regroupStep segs i j) =
        (exclusiveParams segs[i].scope segs[j].scope restVars).toFinset ∪ restVars.toFinset := by
    ext v
    simp [regroupStep, regroupPair_scope, FactorTable.vars, rest, restVars]
  rw [hvars_new, hvars_orig, toFinset_exclusiveParams_eq_sdiff]
  ext v
  simp only [eliminatedParams, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- **Main Soundness Theorem of Pairwise Partition Regrouping (`sec:methods:regrouping`,
`main.tex:156-250`)**: replacing any two distinct segments `i ≠ j` in a segment network by
`regroupPair` (Algorithm 1) preserves the global contraction exactly, unconditionally over any
commutative semiring `R`. -/
theorem msbContraction_regroupStep {R V : Type*} [CommSemiring R] [DecidableEq V]
    (segs : List (Segment R V)) {i j : Fin segs.length} (hij : i ≠ j) :
    msbContraction (regroupStep segs i j) = msbContraction segs := by
  set rest := removeTwo segs i j
  set restVars := rest.flatMap FactorTable.scope
  set elim := eliminatedParams segs[i].scope segs[j].scope restVars
  set S := FactorTable.vars segs
  set S' := FactorTable.vars (regroupStep segs i j)
  have hS' : S' = S \ elim := vars_regroupStep segs hij
  have helim_sub : elim ⊆ S := by
    intro v hv
    simp only [elim, eliminatedParams, Finset.mem_sdiff, Finset.mem_inter, List.mem_toFinset] at hv
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨segs[i], List.getElem_mem _, hv.1.1⟩)
  have hdisj : Disjoint S' elim := by
    rw [hS']
    exact disjoint_sdiff_self_left
  have hunion : S' ∪ elim = S := by
    rw [hS']
    exact Finset.sdiff_union_of_subset helim_sub
  let eDom : (S' ∪ elim : Finset V) ≃ S :=
    Equiv.subtypeEquivRight fun v ↦ by rw [hunion]
  let eSplit : (S → Bool) ≃ (S' → Bool) × (elim → Bool) :=
    (Equiv.piCongrLeft' (fun _ ↦ Bool) eDom.symm).trans
      (Equiv.piFinsetUnion (fun _ ↦ Bool) hdisj).symm
  rw [msbContraction, msbContraction, msbContractionOn, msbContractionOn]
  symm
  rw [← Fintype.sum_equiv eSplit.symm _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  set extY : V → Bool := fun v ↦ if h : v ∈ S' then y ⟨v, h⟩ else false
  -- Rewrite the product over `segs` as `seg_i * seg_j * prod rest`.
  have hinner : ∀ w : elim → Bool,
      (segs.map fun s ↦
          msbEval s fun v ↦ if h : v ∈ S then (eSplit.symm (y, w)) ⟨v, h⟩ else false).prod =
        (msbEval segs[i] (fun v ↦ if h : v ∈ elim then w ⟨v, h⟩ else extY v) *
          msbEval segs[j] (fun v ↦ if h : v ∈ elim then w ⟨v, h⟩ else extY v)) *
        (rest.map fun s ↦ msbEval s extY).prod := by
    intro w
    rw [list_prod_eq_mul_mul_removeTwo segs _ hij]
    have hval : ∀ v : V,
        (if h : v ∈ S then (eSplit.symm (y, w)) ⟨v, h⟩ else false) =
          if h : v ∈ elim then w ⟨v, h⟩ else extY v := by
      intro v
      by_cases hvK : v ∈ elim
      · have hvS : v ∈ S := helim_sub hvK
        rw [dite_eq_left hvS, dite_eq_left hvK]
        exact Equiv.piFinsetUnion_right (fun _ ↦ Bool) hdisj (f := y) (g := w)
          hvK (Finset.mem_union_right S' hvK)
      · by_cases hvS' : v ∈ S'
        · have hvS : v ∈ S := hunion ▸ Finset.mem_union_left elim hvS'
          rw [dite_eq_left hvS, dite_eq_right hvK]
          change Equiv.piFinsetUnion (fun _ ↦ Bool) hdisj (y, w) ⟨v, _⟩ = extY v
          rw [Equiv.piFinsetUnion_left (fun _ ↦ Bool) hdisj (f := y) (g := w)
            hvS' (Finset.mem_union_left elim hvS')]
          simp [extY, hvS']
        · have hvS : v ∉ S := by
            intro hmem
            have : v ∈ S' ∪ elim := hunion.symm ▸ hmem
            rcases Finset.mem_union.mp this with h1 | h2
            · exact hvS' h1
            · exact hvK h2
          simp [hvS, hvK, extY, hvS']
    congr 1
    · congr 1
      · exact msbEval_congr fun v _ ↦ hval v
      · exact msbEval_congr fun v _ ↦ hval v
    · congr 1
      refine List.map_congr_left fun s hs ↦ msbEval_congr fun v hv ↦ ?_
      rw [hval v]
      have hvR : v ∈ restVars := List.mem_flatMap.mpr ⟨s, hs, hv⟩
      have hvNotElim : v ∉ elim := fun h ↦
        (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hvR)
      rw [dite_eq_right hvNotElim]
  rw [Finset.sum_congr rfl fun w _ ↦ hinner w]
  rw [← Finset.sum_mul, ← msbEval_regroupPair segs[i] segs[j] restVars extY]
  simp [regroupStep, rest, restVars]

/-- Upstream `FactorTable.contraction` soundness corollary of `msbContraction_regroupStep`. -/
theorem factorTable_contraction_regroupStep {R V : Type*} [CommSemiring R] [DecidableEq V]
    (segs : List (Segment R V)) {i j : Fin segs.length} (hij : i ≠ j) :
    FactorTable.contraction 2 ((regroupStep segs i j).map reverseScope) =
      FactorTable.contraction 2 (segs.map reverseScope) := by
  rw [← msbContraction_eq_factorTable, ← msbContraction_eq_factorTable]
  exact msbContraction_regroupStep segs hij

/-! ### Shared-cut invariant and 1-scalar termination (`main.tex:179, 315`) -/

/-- Every active cut parameter appears in at least two distinct segments (the structural
property of cut hypergraphs in Section 3.3). -/
def EveryParamShared {R V : Type*} [DecidableEq V] (segs : List (Segment R V)) : Prop :=
  ∀ v ∈ FactorTable.vars segs, 2 ≤ (segs.countP fun s ↦ decide (v ∈ s.scope))

private lemma countP_eq_add_removeTwo {α : Type*} (p : α → Bool) (l : List α)
    {i j : Fin l.length} (hij : i ≠ j) :
    l.countP p = (p l[i]).toNat + (p l[j]).toNat + (removeTwo l i j).countP p := by
  have hcount_map : ∀ ks : List (Fin l.length), ks.Nodup →
      (ks.map fun k ↦ l[k]).countP p = ∑ k ∈ ks.toFinset, (p l[k]).toNat := by
    intro ks hnd
    induction ks with
    | nil => simp
    | cons k ks ih =>
      rcases List.nodup_cons.mp hnd with ⟨hk, hnd'⟩
      rw [List.map_cons, List.countP_cons, List.toFinset_cons,
        Finset.sum_insert (by simpa using hk), ih hnd']
      cases p l[k]
      · simp
      · simp only [↓reduceIte, Bool.toNat_true]; omega
  have hall : l.countP p = ∑ k : Fin l.length, (p l[k]).toNat := by
    have h1 : l = (List.finRange l.length).map fun k ↦ l[k] :=
      List.ext_getElem (by simp) (by simp)
    conv_lhs => rw [h1]
    rw [hcount_map _ (List.nodup_finRange _)]
    congr 1
    ext k
    simp
  have hrem : (removeTwo l i j).countP p =
      ∑ k ∈ (Finset.univ : Finset (Fin l.length)) \ {i, j}, (p l[k]).toNat := by
    rw [removeTwo, hcount_map _ ((List.nodup_finRange _).filter _)]
    congr 1
    ext k
    simp
  rw [hall, hrem]
  have hsplit := Finset.sum_sdiff (s₁ := ({i, j} : Finset (Fin l.length)))
    (s₂ := Finset.univ) (f := fun k ↦ (p l[k]).toNat) (Finset.subset_univ _)
  rw [Finset.sum_pair hij] at hsplit
  omega

/-- `EveryParamShared` is preserved by every pairwise regrouping step `regroupStep`. -/
theorem everyParamShared_regroupStep {R V : Type*} [Add R] [Mul R] [Zero R] [DecidableEq V]
    {segs : List (Segment R V)} {i j : Fin segs.length} (hij : i ≠ j)
    (hshared : EveryParamShared segs) :
    EveryParamShared (regroupStep segs i j) := by
  intro v hv
  set rest := removeTwo segs i j
  set restVars := rest.flatMap FactorTable.scope
  have hv' := (vars_regroupStep segs hij) ▸ hv
  rcases Finset.mem_sdiff.mp hv' with ⟨hvS, hvNotElim⟩
  have hcount_orig : 2 ≤ segs.countP (fun s ↦ decide (v ∈ s.scope)) := hshared v hvS
  have hdecomp := countP_eq_add_removeTwo (fun s ↦ decide (v ∈ s.scope)) segs hij
  change (segs.countP fun s ↦ decide (v ∈ s.scope)) =
    (decide (v ∈ segs[i].scope)).toNat + (decide (v ∈ segs[j].scope)).toNat +
      (rest.countP fun s ↦ decide (v ∈ s.scope)) at hdecomp
  have hcount_new :
      ((regroupStep segs i j).countP fun s ↦ decide (v ∈ s.scope)) =
        (decide (v ∈ exclusiveParams segs[i].scope segs[j].scope restVars)).toNat +
          (rest.countP fun s ↦ decide (v ∈ s.scope)) := by
    rw [regroupStep, List.countP_cons, regroupPair_scope]
    cases decide (v ∈ exclusiveParams segs[i].scope segs[j].scope restVars)
    · simp [rest]
    · simp only [rest, ↓reduceIte, Bool.toNat_true]; omega
  rw [hcount_new]
  have hrest_pos_iff : v ∈ restVars ↔ 0 < rest.countP (fun s ↦ decide (v ∈ s.scope)) := by
    rw [List.countP_pos_iff]
    simp only [restVars, List.mem_flatMap, decide_eq_true_eq]
  by_cases hvi : v ∈ segs[i].scope <;> by_cases hvj : v ∈ segs[j].scope
  · have hvR : v ∈ restVars := by
      by_contra hnotR
      have hnotR' : v ∉ restVars.toFinset := by simpa using hnotR
      exact hvNotElim (Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr hvi, List.mem_toFinset.mpr hvj⟩, hnotR'⟩)
    have hrest_pos : 0 < rest.countP (fun s ↦ decide (v ∈ s.scope)) := hrest_pos_iff.mp hvR
    have hvE : v ∈ exclusiveParams segs[i].scope segs[j].scope restVars := by
      rw [← List.mem_toFinset, toFinset_exclusiveParams]
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hvi, List.mem_toFinset.mpr hvj⟩,
          List.mem_toFinset.mpr hvR⟩)
    simp only [hvE, decide_true, Bool.toNat_true]
    omega
  · have hvE : v ∈ exclusiveParams segs[i].scope segs[j].scope restVars := by
      rw [← List.mem_toFinset, toFinset_exclusiveParams]
      exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr
        (Or.inl ⟨List.mem_toFinset.mpr hvi, by simpa using hvj⟩))
    simp only [hvi, hvj, hvE, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false]
      at hdecomp ⊢
    omega
  · have hvE : v ∈ exclusiveParams segs[i].scope segs[j].scope restVars := by
      rw [← List.mem_toFinset, toFinset_exclusiveParams]
      exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr
        (Or.inr ⟨List.mem_toFinset.mpr hvj, by simpa using hvi⟩))
    simp only [hvi, hvj, hvE, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false]
      at hdecomp ⊢
    omega
  · simp only [hvi, hvj, decide_false, Bool.toNat_false] at hdecomp
    omega

/-- When all segments have been regrouped into a single segment under `EveryParamShared`, that
final segment has zero remaining parameters (`scope = []`, `main.tex:179, 315`). -/
theorem scope_eq_nil_of_singleton_everyParamShared {R V : Type*} [DecidableEq V]
    {s : Segment R V} (hshared : EveryParamShared [s]) : s.scope = [] := by
  by_contra hne
  rcases List.exists_mem_of_ne_nil s.scope hne with ⟨v, hv⟩
  have hvVars : v ∈ FactorTable.vars [s] := by
    simp [FactorTable.vars, hv]
  have hge := hshared v hvVars
  simp [hv] at hge

/-- A single 0-parameter segment's contraction is its unique scalar entry `s.entries.getD 0 0`
(`2^0 = 1` scalar, `main.tex:179, 315`). -/
theorem singleton_entry_eq_msbContraction {R V : Type*} [Semiring R] [DecidableEq V]
    {s : Segment R V} (hscope : s.scope = []) :
    s.entries.getD 0 0 = msbContraction [s] := by
  have hvars : FactorTable.vars [s] = ∅ := by
    simp [FactorTable.vars, hscope]
  rw [msbContraction, hvars, msbContractionOn]
  have huniq : Unique ((∅ : Finset V) → Bool) := inferInstance
  rw [Fintype.sum_unique]
  simp [msbEval, hscope]

/-! ### Worked paper examples (`table:regroup`, `eqn:abcdSummandTerms`, 3-way hyperedge) -/

private lemma array_eq_four_of_getD {R : Type*} [Zero R] (a : Array R) (x0 x1 x2 x3 : R)
    (hsz : a.size = 4)
    (h0 : a.getD 0 0 = x0) (h1 : a.getD 1 0 = x1)
    (h2 : a.getD 2 0 = x2) (h3 : a.getD 3 0 = x3) :
    a = #[x0, x1, x2, x3] := by
  apply Array.ext
  · simpa using hsz
  · intro i hi1 hi2
    have hi : i < 4 := by simpa using hi2
    have hget : a[i]'hi1 = a.getD i 0 := by simp [Array.getD, hi1]
    rw [hget]
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

/-- **Table 1 exact verification** (`table:regroup`, `main.tex:183-208`): regrouping `A(a, b)`
and `B(b, c)` with external parameters `{a, c}` performs `2^3 = 8` steps and yields the exact
4-entry scalar table `(AB)_{ac} = A_{a0} B_{0c} + A_{a1} B_{1c}` for all complex amplitudes. -/
theorem table1_regroup_exact (A00 A01 A10 A11 B00 B01 B10 B11 : ℂ) :
    let segA : Segment ℂ ℕ := { scope := [0, 1], entries := #[A00, A01, A10, A11] }
    let segB : Segment ℂ ℕ := { scope := [1, 2], entries := #[B00, B01, B10, B11] }
    let segAB := regroupPair segA segB [0, 2]
    segAB.scope = [0, 2] ∧
      segAB.entries =
        #[A00 * B00 + A01 * B10,
          A00 * B01 + A01 * B11,
          A10 * B00 + A11 * B10,
          A10 * B01 + A11 * B11] := by
  intro segA segB segAB
  have hexcl : exclusiveParams [0, 1] [1, 2] [0, 2] = [0, 2] := by decide
  have hcommon : commonParams [0, 1] [1, 2] = [0, 1, 2] := by decide
  have hscope : segAB.scope = [0, 2] := hexcl
  have hwf : segAB.entries.size = 4 := by
    have h := regroupPair_wellFormed segA segB [0, 2]
    rw [FactorTable.WellFormed, regroupPair_scope] at h
    have hlen : (exclusiveParams [0, 1] [1, 2] [0, 2]).length = 2 := by rw [hexcl]; rfl
    exact h.trans (by
      change 2 ^ (exclusiveParams [0, 1] [1, 2] [0, 2]).length = 4
      rw [hlen]
      norm_num)
  have hget : ∀ k : ℕ, k < 4 →
      segAB.entries.getD k 0 =
        ∑ idx : Fin 8,
          let bitstr := decToBin idx.1 3
          if binToDec (localiseBits bitstr [0, 1, 2] [0, 2]) = k then
            segA.entries.getD (binToDec (localiseBits bitstr [0, 1, 2] [0, 1])) 0 *
              segB.entries.getD (binToDec (localiseBits bitstr [0, 1, 2] [1, 2])) 0
          else 0 := by
    intro k hk
    have hscA : segA.scope = [0, 1] := rfl
    have hscB : segB.scope = [1, 2] := rfl
    have hsum := regroupPair_entry_eq_sum_fin segA segB [0, 2] k
      (by change k < 2 ^ (exclusiveParams [0, 1] [1, 2] [0, 2]).length; rw [hexcl]; exact hk)
    dsimp only at hsum ⊢
    rw [Fin.sum_univ_eq_sum_range (f := fun i ↦
      if binToDec (localiseBits (decToBin i (commonParams segA.scope segB.scope).length)
          (commonParams segA.scope segB.scope) (exclusiveParams segA.scope segB.scope [0, 2])) = k
      then segA.entries.getD (binToDec (localiseBits
          (decToBin i (commonParams segA.scope segB.scope).length)
          (commonParams segA.scope segB.scope) segA.scope)) 0 *
        segB.entries.getD (binToDec (localiseBits
          (decToBin i (commonParams segA.scope segB.scope).length)
          (commonParams segA.scope segB.scope) segB.scope)) 0
      else 0)] at hsum
    rw [Fin.sum_univ_eq_sum_range (f := fun i ↦
      if binToDec (localiseBits (decToBin i 3) [0, 1, 2] [0, 2]) = k then
        segA.entries.getD (binToDec (localiseBits (decToBin i 3) [0, 1, 2] [0, 1])) 0 *
          segB.entries.getD (binToDec (localiseBits (decToBin i 3) [0, 1, 2] [1, 2])) 0
      else 0)]
    have hlen3 : ([0, 1, 2] : List ℕ).length = 3 := rfl
    have hpow8 : (2 : ℕ) ^ 3 = 8 := by norm_num
    change (regroupPair segA segB [0, 2]).entries.getD k 0 = _
    simpa only [hscA, hscB, hcommon, hexcl, hlen3, hpow8] using hsum
  refine ⟨hscope, array_eq_four_of_getD segAB.entries _ _ _ _ hwf ?_ ?_ ?_ ?_⟩
  · rw [hget 0 (by decide), Fin.sum_univ_eight]
    simp [segA, segB, decToBin, binToDec, localiseBits, Array.getD]
  · rw [hget 1 (by decide), Fin.sum_univ_eight]
    simp [segA, segB, decToBin, binToDec, localiseBits, Array.getD]
  · rw [hget 2 (by decide), Fin.sum_univ_eight]
    simp [segA, segB, decToBin, binToDec, localiseBits, Array.getD]
  · rw [hget 3 (by decide), Fin.sum_univ_eight]
    simp [segA, segB, decToBin, binToDec, localiseBits, Array.getD]

/-- **Equation (1) 4-segment chain soundness & cost comparison** (`eqn:abcdSummandTerms`,
`main.tex:137-180`): for any 4 segments `A(a,b,c)`, `B(a,b,c,d,e,f)`, `C(d,e,f,g,h,i)`,
`D(g,h,i)`, regrouping `(A, B) ↦ AB`, `(C, D) ↦ CD`, and `(AB, CD) ↦ ABCD` terminates in a
single 0-parameter scalar equal to the exact global contraction over all `2^9 = 512` bitstrings,
using `2^3 + 2^6 + 2^6 + 2^3 = 144` local precomputations and `2^6 + 2^6 + 2^3 = 136`
cross-reference steps. -/
theorem abcd_regroup_sound (segA segB segC segD : Segment ℂ ℕ)
    (hA : segA.scope = [0, 1, 2])
    (hB : segB.scope = [0, 1, 2, 3, 4, 5])
    (hC : segC.scope = [3, 4, 5, 6, 7, 8])
    (hD : segD.scope = [6, 7, 8]) :
    let s0 : List (Segment ℂ ℕ) := [segA, segB, segC, segD]
    let i0 : Fin s0.length := ⟨0, by simp [s0]⟩
    let j0 : Fin s0.length := ⟨1, by simp [s0]⟩
    let s1 := regroupStep s0 i0 j0
    let h1 : s1.length = 3 := length_regroupStep s0 (by intro h; simp [i0, j0] at h)
    let i1 : Fin s1.length := ⟨1, by omega⟩
    let j1 : Fin s1.length := ⟨2, by omega⟩
    let s2 := regroupStep s1 i1 j1
    let h2 : s2.length = 2 := by
      rw [length_regroupStep s1 (by intro h; simp [i1, j1] at h), h1]
    let i2 : Fin s2.length := ⟨0, by omega⟩
    let j2 : Fin s2.length := ⟨1, by omega⟩
    let s3 := regroupStep s2 i2 j2
    ∃ segFinal : Segment ℂ ℕ,
      s3 = [segFinal] ∧
      segFinal.scope = [] ∧
      segFinal.entries.size = 1 ∧
      segFinal.entries.getD 0 0 = msbContraction s0 ∧
      (2 ^ segA.scope.length + 2 ^ segB.scope.length +
        2 ^ segC.scope.length + 2 ^ segD.scope.length = 144) ∧
      (2 ^ (commonParams segA.scope segB.scope).length +
        2 ^ (commonParams segC.scope segD.scope).length +
        2 ^ (commonParams (exclusiveParams segA.scope segB.scope (segC.scope ++ segD.scope))
          (exclusiveParams segC.scope segD.scope
            (exclusiveParams segA.scope segB.scope (segC.scope ++ segD.scope)))).length = 136) := by
  intro s0 i0 j0 s1 h1 i1 j1 s2 h2 i2 j2 s3
  have hne0 : i0 ≠ j0 := by intro h; simp [i0, j0] at h
  have hne1 : i1 ≠ j1 := by intro h; simp [i1, j1] at h
  have hne2 : i2 ≠ j2 := by intro h; simp [i2, j2] at h
  have hshared0 : EveryParamShared s0 := by
    intro v hv
    have hvars0 : FactorTable.vars s0 = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by
      ext u
      simp only [s0, FactorTable.vars, hA, hB, hC, hD, List.mem_toFinset, List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hvars0] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s0, hA, hB, hC, hD]
  have hlen3 : s3.length = 1 := by
    rw [length_regroupStep s2 hne2, h2]
  rcases List.length_eq_one_iff.mp hlen3 with ⟨segFinal, hsf⟩
  have hshared1 : EveryParamShared s1 := everyParamShared_regroupStep hne0 hshared0
  have hshared2 : EveryParamShared s2 := everyParamShared_regroupStep hne1 hshared1
  have hshared3 : EveryParamShared s3 := everyParamShared_regroupStep hne2 hshared2
  have hscope : segFinal.scope = [] :=
    scope_eq_nil_of_singleton_everyParamShared (hsf ▸ hshared3)
  have hwf : segFinal.WellFormed 2 := by
    have hhead : s3[0]'(by omega) = segFinal := by simp [hsf]
    rw [← hhead]
    exact regroupPair_wellFormed _ _ _
  have hsize : segFinal.entries.size = 1 := by
    simpa [FactorTable.WellFormed, hscope] using hwf
  have hcontr : segFinal.entries.getD 0 0 = msbContraction s0 := by
    rw [singleton_entry_eq_msbContraction hscope, ← hsf,
      msbContraction_regroupStep s2 hne2,
      msbContraction_regroupStep s1 hne1,
      msbContraction_regroupStep s0 hne0]
  refine ⟨segFinal, hsf, hscope, hsize, hcontr, ?_, ?_⟩
  · simp [hA, hB, hC, hD]
  · simp only [hA, hB, hC, hD]
    decide

/-- **Non-degenerate 3-way hyperedge witness** (`main.tex:218, 255`): a concrete 3-segment
complex network with a cut parameter `0` touching all 3 segments (`A(0,1)`, `B(0,1,2)`,
`C(0,2)`), witnessing simultaneously that:
1. `exclusiveParams` strictly contains `symmDiff` (preserving parameter `0` because it is also
   in `C`),
2. `EveryParamShared` holds and all segments are well-formed,
3. Two pairwise regrouping steps terminate at a single nonzero complex scalar equal to the exact
   global contraction (and `ExplicitTensorNetwork.contraction`). -/
theorem three_way_hyperedge_witness :
    let segA : Segment ℂ ℕ := { scope := [0, 1], entries := #[1, Complex.I, 2, 1 + Complex.I] }
    let segB : Segment ℂ ℕ :=
      { scope := [0, 1, 2], entries := #[1, 2, -1, 1, Complex.I, 1, 2, -Complex.I] }
    let segC : Segment ℂ ℕ := { scope := [0, 2], entries := #[2, 1, 1 - Complex.I, 3] }
    let s0 : List (Segment ℂ ℕ) := [segA, segB, segC]
    let i0 : Fin s0.length := ⟨0, by simp [s0]⟩
    let j0 : Fin s0.length := ⟨1, by simp [s0]⟩
    let s1 := regroupStep s0 i0 j0
    let h1 : s1.length = 2 := length_regroupStep s0 (by intro h; simp [i0, j0] at h)
    let i1 : Fin s1.length := ⟨0, by omega⟩
    let j1 : Fin s1.length := ⟨1, by omega⟩
    let s2 := regroupStep s1 i1 j1
    (0 ∈ (exclusiveParams segA.scope segB.scope segC.scope).toFinset ∧
      0 ∉ symmDiff segA.scope.toFinset segB.scope.toFinset) ∧
    EveryParamShared s0 ∧
    (∀ s ∈ s0, s.WellFormed 2) ∧
    ∃ segFinal : Segment ℂ ℕ,
      s2 = [segFinal] ∧
      segFinal.scope = [] ∧
      segFinal.entries.getD 0 0 = msbContraction s0 ∧
      segFinal.entries.getD 0 0 =
        (FactorTable.toExplicitTensorNetwork 3 (s0.map reverseScope)).contraction ∧
      segFinal.entries.getD 0 0 ≠ 0 := by
  intro segA segB segC s0 i0 j0 s1 h1 i1 j1 s2
  have hne0 : i0 ≠ j0 := by intro h; simp [i0, j0] at h
  have hne1 : i1 ≠ j1 := by intro h; simp [i1, j1] at h
  have hvars3 : FactorTable.vars s0 = Finset.range 3 := by
    ext u
    simp only [s0, segA, segB, segC, FactorTable.vars, Finset.mem_range, List.mem_toFinset,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left]
    omega
  have hshared0 : EveryParamShared s0 := by
    intro v hv
    rw [hvars3, Finset.mem_range] at hv
    interval_cases v <;> simp [s0, segA, segB, segC]
  have hwf0 : ∀ s ∈ s0, s.WellFormed 2 := by
    intro s hs
    simp only [s0, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp [FactorTable.WellFormed, segA, segB, segC]
  have hlen2 : s2.length = 1 := by
    rw [length_regroupStep s1 hne1, h1]
  rcases List.length_eq_one_iff.mp hlen2 with ⟨segFinal, hsf⟩
  have hshared1 : EveryParamShared s1 := everyParamShared_regroupStep hne0 hshared0
  have hshared2 : EveryParamShared s2 := everyParamShared_regroupStep hne1 hshared1
  have hscope : segFinal.scope = [] :=
    scope_eq_nil_of_singleton_everyParamShared (hsf ▸ hshared2)
  have hcontr : segFinal.entries.getD 0 0 = msbContraction s0 := by
    rw [singleton_entry_eq_msbContraction hscope, ← hsf,
      msbContraction_regroupStep s1 hne1,
      msbContraction_regroupStep s0 hne0]
  have het : segFinal.entries.getD 0 0 =
      (FactorTable.toExplicitTensorNetwork 3 (s0.map reverseScope)).contraction := by
    rw [hcontr, msbContraction, hvars3, msbContractionOn_eq_explicitTensorNetwork]
  -- Evaluate `msbContraction s0` explicitly across all `2^3 = 8` assignments to `{0, 1, 2}`.
  have hne : segFinal.entries.getD 0 0 ≠ 0 := by
    rw [hcontr, msbContraction, hvars3, msbContractionOn]
    let e3 : (Finset.range 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun f ↦ (f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩)
        invFun := fun t i ↦ match i.1 with | 0 => t.1 | 1 => t.2.1 | _ => t.2.2
        left_inv := fun f ↦ by
          funext ⟨i, hi⟩
          have hi3 : i < 3 := Finset.mem_range.mp hi
          interval_cases i <;> rfl
        right_inv := fun ⟨a, b, c⟩ ↦ rfl }
    rw [← Fintype.sum_equiv e3.symm _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [s0, segA, segB, segC, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, msbEval, binToDec, e3, Equiv.coe_fn_symm_mk]
    intro h0
    have hre := congrArg Complex.re h0
    simp [Array.getD] at hre
    norm_num at hre
  refine ⟨⟨by decide, by decide⟩, hshared0, hwf0,
    ⟨segFinal, hsf, hscope, hcontr, het, hne⟩⟩

end Papers.arxiv_2409_00828
