module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.QuantumCircuitModel
public import Papers.arxiv_2411_00946.SparseProofCompile

import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Parallel Sparse-Proof Quantum Sampler

Polynomial-time uniform proof-free quantum circuit (`sparseProofSampler`) compiling a `q`-query
`UniformDualOracleCircuit` `V` on every sparse indicator proof `1_S` with `|S| ≤ d` into disjoint
parallel blocks, outputting `T |x|` independent Bernoulli samples of `V`'s acceptance bit for each
`S ∈ subsetsUpTo d (N |x|)`.

## Main definitions

* `sparseProofSampler`: proof-free uniform quantum circuit running `T |x|` independent copies of
  `V` on every `S ∈ subsetsUpTo d (N |x|)` in parallel on disjoint register blocks.

## Main results

* `outLen_sparseProofSampler`, `isProofFree_sparseProofSampler`, `isOracleFree_sparseProofSampler`:
  output length, proof-freeness, and oracle-freeness preservation.
* `outputDist_sparseProofSampler`: exact independent product-of-Bernoullis distribution of
  `sparseProofSampler`.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-- Helper: grouping a heterogeneous product sum over `Fin K → α` by a single readout map. -/
private theorem sum_prod_fiber_hetero {α β : Type*} [Fintype α] [DecidableEq β] {K : ℕ}
    (φ : α → β) (f : Fin K → α → ℝ) (zs : Fin K → β) :
    (∑ u : Fin K → α with (fun j => φ (u j)) = zs, ∏ j, f j (u j)) =
      ∏ j : Fin K, ∑ a ∈ univ.filter (fun a => φ a = zs j), f j a := by
  rw [prod_univ_sum]
  have hset : Fintype.piFinset (fun j : Fin K => univ.filter fun a => φ a = zs j) =
      univ.filter fun u : Fin K → α => (fun j => φ (u j)) = zs := by
    ext u
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hset]

/-- Helper: list product over `List.finRange K` equals `Finset.prod` over `Fin K`. -/
private theorem prod_map_finRange {α : Type*} [CommMonoid α] :
    ∀ (K : ℕ) (f : Fin K → α), ((List.finRange K).map f).prod = ∏ j : Fin K, f j
  | 0, _ => by simp
  | K + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, Fin.prod_univ_succ,
      List.map_map, Function.comp_def, prod_map_finRange]

/-- **Parallel sparse-proof quantum sampler**: given a uniform dual-oracle circuit `V` (with
`0 < V.outLen n`), fixed degree `d`, unary polynomial-time variable count `N` and repetition count
`T`, builds a proof-free `UniformDualOracleCircuit` outputting `(subsetsUpTo d (N n)).length * T n`
bits: `T n` independent samples of `V`'s acceptance bit on `indicatorBits (N n) S` for each
`S ∈ subsetsUpTo d (N n)`. -/
def sparseProofSampler (V : UniformDualOracleCircuit) (hVout : ∀ n, 0 < V.outLen n) (d : ℕ)
    (N : ℕ → ℕ) (hN : ComputableInPolyTime N encUnary encUnary)
    (T : ℕ → ℕ) (hT : ComputableInPolyTime T encUnary encUnary) : UniformDualOracleCircuit where
  width n :=
    let M := (subsetsUpTo d (N n)).length
    let K := M * T n
    let bw := 2 * V.width n + 1
    n + K * bw + K + 1
  outStart n :=
    let M := (subsetsUpTo d (N n)).length
    let K := M * T n
    let bw := 2 * V.width n + 1
    n + K * bw
  outLen n := (subsetsUpTo d (N n)).length * T n
  gates n :=
    let Slist := subsetsUpTo d (N n)
    let M := Slist.length
    let Tn := T n
    let K := M * Tn
    let w := V.width n
    let bw := 2 * w + 1
    let outB := n + K * bw
    let copies := (List.range K).flatMap fun j =>
      (copyBlockCodes 0 (n + j * bw) n).map .elem
    let runs := Slist.zipIdx.flatMap fun p =>
      (List.range Tn).flatMap fun r =>
        (compileSparseGates w p.1 (V.gates n)).map
          (DualOracleGateCode.shift (n + (p.2 * Tn + r) * bw))
    let readOuts := (List.range K).flatMap fun j =>
      [DualOracleGateCode.elem (false, outB + j, [n + j * bw + V.outStart n])]
    copies ++ runs ++ readOuts
  computableInPolyTime_width := by
    have hS := (computableInPolyTime_subsetsUpTo d).comp hN
    have hM : ComputableInPolyTime (fun n => (subsetsUpTo d (N n)).length) encUnary encUnary :=
      (ComputableInPolyTime.length_list (encList encUnary)).comp hS
    have hw := V.computableInPolyTime_width
    fun_prop
  computableInPolyTime_outStart := by
    have hS := (computableInPolyTime_subsetsUpTo d).comp hN
    have hM : ComputableInPolyTime (fun n => (subsetsUpTo d (N n)).length) encUnary encUnary :=
      (ComputableInPolyTime.length_list (encList encUnary)).comp hS
    have hw := V.computableInPolyTime_width
    fun_prop
  computableInPolyTime_outLen := by
    have hS := (computableInPolyTime_subsetsUpTo d).comp hN
    have hM : ComputableInPolyTime (fun n => (subsetsUpTo d (N n)).length) encUnary encUnary :=
      (ComputableInPolyTime.length_list (encList encUnary)).comp hS
    fun_prop
  computableInPolyTime_gates := by
    have hS := (computableInPolyTime_subsetsUpTo d).comp hN
    have hM : ComputableInPolyTime (fun n => (subsetsUpTo d (N n)).length) encUnary encUnary :=
      (ComputableInPolyTime.length_list (encList encUnary)).comp hS
    have hK : ComputableInPolyTime (fun n => (subsetsUpTo d (N n)).length * T n)
        encUnary encUnary := ComputableInPolyTime.unary_mul' hM hT
    have hw := V.computableInPolyTime_width
    have hos := V.computableInPolyTime_outStart
    have hg := V.computableInPolyTime_gates
    have hbw : ComputableInPolyTime (fun n => 2 * V.width n + 1) encUnary encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hw) (.const 1)
    have houtB : ComputableInPolyTime
        (fun n => n + (subsetsUpTo d (N n)).length * T n * (2 * V.width n + 1))
        encUnary encUnary :=
      ComputableInPolyTime.unary_add' .id' (ComputableInPolyTime.unary_mul' hK hbw)
    have hcopies : ComputableInPolyTime
        (fun n => (List.range ((subsetsUpTo d (N n)).length * T n)).flatMap fun j =>
          (copyBlockCodes 0 (n + j * (2 * V.width n + 1)) n).map DualOracleGateCode.elem)
        encUnary (encList DualOracleGateCode.enc) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hK) ?_
      have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
        ComputableInPolyTime.fst _ _
      have hj : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hdst : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2 * (2 * V.width p.1 + 1))
          (encPair encUnary encUnary) encUnary :=
        ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.unary_mul' hj (hbw.comp hn))
      exact (ComputableInPolyTime.map (DualOracleGateCode.computableInPolyTime_elem .id')).comp
        (computableInPolyTime_copyBlockCodes (.const 0) hdst hn)
    have hreadOuts : ComputableInPolyTime
        (fun n => (List.range ((subsetsUpTo d (N n)).length * T n)).flatMap fun j =>
          [DualOracleGateCode.elem
            (false, n + (subsetsUpTo d (N n)).length * T n * (2 * V.width n + 1) + j,
              [n + j * (2 * V.width n + 1) + V.outStart n])])
        encUnary (encList DualOracleGateCode.enc) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hK) ?_
      have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
        ComputableInPolyTime.fst _ _
      have hj : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have htar : ComputableInPolyTime
          (fun p : ℕ × ℕ => p.1 + (subsetsUpTo d (N p.1)).length * T p.1 * (2 * V.width p.1 + 1) +
            p.2)
          (encPair encUnary encUnary) encUnary :=
        ComputableInPolyTime.unary_add' (houtB.comp hn) hj
      have hsrc : ComputableInPolyTime
          (fun p : ℕ × ℕ => p.1 + p.2 * (2 * V.width p.1 + 1) + V.outStart p.1)
          (encPair encUnary encUnary) encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.unary_mul' hj (hbw.comp hn)))
          (hos.comp hn)
      have hgc : ComputableInPolyTime
          (fun p : ℕ × ℕ => ((false,
            p.1 + (subsetsUpTo d (N p.1)).length * T p.1 * (2 * V.width p.1 + 1) + p.2,
            [p.1 + p.2 * (2 * V.width p.1 + 1) + V.outStart p.1]) : GateCode))
          (encPair encUnary encUnary) encGateCode :=
        (ComputableInPolyTime.const false).prod
          (htar.prod (ComputableInPolyTime.cons' hsrc (.const [])))
      exact ComputableInPolyTime.cons' (DualOracleGateCode.computableInPolyTime_elem hgc)
        (.const [])
    have hruns : ComputableInPolyTime
        (fun n => (subsetsUpTo d (N n)).zipIdx.flatMap fun p =>
          (List.range (T n)).flatMap fun r =>
            (compileSparseGates (V.width n) p.1 (V.gates n)).map
              (DualOracleGateCode.shift (n + (p.2 * T n + r) * (2 * V.width n + 1))))
        encUnary (encList DualOracleGateCode.enc) := by
      let encPair1 := encPair encUnary (encPair (encList encUnary) encUnary)
      have hzip : ComputableInPolyTime (fun n => (subsetsUpTo d (N n)).zipIdx)
          encUnary (encList (encPair (encList encUnary) encUnary)) :=
        (ComputableInPolyTime.zipIdx (encList encUnary)).comp hS
      refine ComputableInPolyTime.flatMapWithInput hzip ?_
      have hrangeT : ComputableInPolyTime (fun q : ℕ × (List ℕ × ℕ) => List.range (T q.1))
          encPair1 (encList encUnary) :=
        ComputableInPolyTime.range.comp (hT.comp (ComputableInPolyTime.fst _ _))
      refine ComputableInPolyTime.flatMapWithInput hrangeT ?_
      let encPair2 := encPair encPair1 encUnary
      have hn2 : ComputableInPolyTime (fun q : (ℕ × (List ℕ × ℕ)) × ℕ => q.1.1)
          encPair2 encUnary :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hS2 : ComputableInPolyTime (fun q : (ℕ × (List ℕ × ℕ)) × ℕ => q.1.2.1)
          encPair2 (encList encUnary) :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hidx2 : ComputableInPolyTime (fun q : (ℕ × (List ℕ × ℕ)) × ℕ => q.1.2.2)
          encPair2 encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hr2 : ComputableInPolyTime (fun q : (ℕ × (List ℕ × ℕ)) × ℕ => q.2)
          encPair2 encUnary := ComputableInPolyTime.snd _ _
      have hcomp : ComputableInPolyTime
          (fun q : (ℕ × (List ℕ × ℕ)) × ℕ =>
            compileSparseGates (V.width q.1.1) q.1.2.1 (V.gates q.1.1))
          encPair2 (encList DualOracleGateCode.enc) :=
        computableInPolyTime_compileSparseGates (hw.comp hn2) hS2 (hg.comp hn2)
      have hoff : ComputableInPolyTime
          (fun q : (ℕ × (List ℕ × ℕ)) × ℕ =>
            q.1.1 + (q.1.2.2 * T q.1.1 + q.2) * (2 * V.width q.1.1 + 1))
          encPair2 encUnary :=
        ComputableInPolyTime.unary_add' hn2
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' hidx2 (hT.comp hn2)) hr2)
            (hbw.comp hn2))
      exact ComputableInPolyTime.mapWithInput hcomp
        (DualOracleGateCode.computableInPolyTime_shift
          (hoff.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hcopies hruns) hreadOuts
  le_width n := by dsimp only; omega
  out_le_width n := by dsimp only; omega
  width_pos n := by dsimp only; omega
  wellFormed n g hg := by
    dsimp only at hg ⊢
    set M := (subsetsUpTo d (N n)).length
    set Tn := T n
    set K := M * Tn
    set w := V.width n
    set bw := 2 * w + 1
    set outB := n + K * bw
    have hnw : n ≤ w := V.le_width n
    have how : V.outStart n + V.outLen n ≤ w := V.out_le_width n
    have hov : 0 < V.outLen n := hVout n
    have hbl (j : ℕ) (hj : j < K) : n + j * bw + bw ≤ outB := by
      have : (j + 1) * bw ≤ K * bw := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
        have hbj := hbl j (List.mem_range.mp hj)
        exact (isClassical_copyBlockCodes (W := outB + K + 1)
          (Or.inl (by omega)) (by omega) (by omega) c hc).2
      · obtain ⟨p, hp, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨r, hr, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
        have hp_lt : p.2 < M := by simpa only [Nat.zero_add] using (List.mem_zipIdx hp).2.1
        have hr_lt : r < Tn := List.mem_range.mp hr
        have hj_lt : p.2 * Tn + r < K := by
          have : (p.2 + 1) * Tn ≤ M * Tn := Nat.mul_le_mul_right _ hp_lt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hbj := hbl (p.2 * Tn + r) hj_lt
        exact (wellFormed_compileSparseGates (V.wellFormed n) c hc).shift (by omega)
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      obtain rfl := List.mem_singleton.mp hg
      have hj_lt : j < K := List.mem_range.mp hj
      have hbj := hbl j hj_lt
      refine ⟨by simp, by simp; omega, fun a ha => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> omega

/-- Output length of `sparseProofSampler`. -/
@[simp] theorem outLen_sparseProofSampler (V : UniformDualOracleCircuit)
    (hVout : ∀ n, 0 < V.outLen n) (d : ℕ)
    (N : ℕ → ℕ) (hN : ComputableInPolyTime N encUnary encUnary)
    (T : ℕ → ℕ) (hT : ComputableInPolyTime T encUnary encUnary) (n : ℕ) :
    (sparseProofSampler V hVout d N hN T hT).outLen n = (subsetsUpTo d (N n)).length * T n := by
  simp [sparseProofSampler]

/-- `sparseProofSampler` makes zero proof oracle queries. -/
theorem isProofFree_sparseProofSampler (V : UniformDualOracleCircuit)
    (hVout : ∀ n, 0 < V.outLen n) (d : ℕ)
    (N : ℕ → ℕ) (hN : ComputableInPolyTime N encUnary encUnary)
    (T : ℕ → ℕ) (hT : ComputableInPolyTime T encUnary encUnary) :
    (sparseProofSampler V hVout d N hN T hT).IsProofFree := fun n => by
  simp only [sparseProofSampler, DualOracleGateCode.proofQueryCount_append]
  have h1 : DualOracleGateCode.proofQueryCount
      ((List.range ((subsetsUpTo d (N n)).length * T n)).flatMap fun j =>
        (copyBlockCodes 0 (n + j * (2 * V.width n + 1)) n).map DualOracleGateCode.elem) = 0 := by
    rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
    intro g hg; obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp
  have h2 : DualOracleGateCode.proofQueryCount ((subsetsUpTo d (N n)).zipIdx.flatMap fun p =>
      (List.range (T n)).flatMap fun r =>
        (compileSparseGates (V.width n) p.1 (V.gates n)).map
          (DualOracleGateCode.shift (n + (p.2 * T n + r) * (2 * V.width n + 1)))) = 0 := by
    rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
    intro g hg
    obtain ⟨p, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨r, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    have hc0 := List.countP_eq_zero.mp
      (proofQueryCount_compileSparseGates (V.width n) p.1 (V.gates n)) c hc
    cases c <;> simp at hc0 ⊢
  have h3 : DualOracleGateCode.proofQueryCount
      ((List.range ((subsetsUpTo d (N n)).length * T n)).flatMap fun j =>
        [DualOracleGateCode.elem
          (false, n + (subsetsUpTo d (N n)).length * T n * (2 * V.width n + 1) + j,
            [n + j * (2 * V.width n + 1) + V.outStart n])]) = 0 := by
    rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
    intro g hg; obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain rfl := List.mem_singleton.mp hg; simp
  omega

/-- `sparseProofSampler` preserves oracle-freeness of `V`. -/
theorem isOracleFree_sparseProofSampler {V : UniformDualOracleCircuit} (hVo : V.IsOracleFree)
    (hVout : ∀ n, 0 < V.outLen n) (d : ℕ)
    (N : ℕ → ℕ) (hN : ComputableInPolyTime N encUnary encUnary)
    (T : ℕ → ℕ) (hT : ComputableInPolyTime T encUnary encUnary) :
    (sparseProofSampler V hVout d N hN T hT).IsOracleFree := fun n => by
  simp only [sparseProofSampler, DualOracleGateCode.extQueryCount_append]
  have h1 : DualOracleGateCode.extQueryCount
      ((List.range ((subsetsUpTo d (N n)).length * T n)).flatMap fun j =>
        (copyBlockCodes 0 (n + j * (2 * V.width n + 1)) n).map DualOracleGateCode.elem) = 0 := by
    rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
    intro g hg; obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp
  have h2 : DualOracleGateCode.extQueryCount ((subsetsUpTo d (N n)).zipIdx.flatMap fun p =>
      (List.range (T n)).flatMap fun r =>
        (compileSparseGates (V.width n) p.1 (V.gates n)).map
          (DualOracleGateCode.shift (n + (p.2 * T n + r) * (2 * V.width n + 1)))) = 0 := by
    rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
    intro g hg
    obtain ⟨p, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨r, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    have hc0 := List.countP_eq_zero.mp (extQueryCount_compileSparseGates_eq_zero (hVo n)) c hc
    cases c <;> simp at hc0 ⊢
  have h3 : DualOracleGateCode.extQueryCount
      ((List.range ((subsetsUpTo d (N n)).length * T n)).flatMap fun j =>
        [DualOracleGateCode.elem
          (false, n + (subsetsUpTo d (N n)).length * T n * (2 * V.width n + 1) + j,
            [n + j * (2 * V.width n + 1) + V.outStart n])]) = 0 := by
    rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
    intro g hg; obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain rfl := List.mem_singleton.mp hg; simp
  omega

/-- **Exact product-of-Bernoullis distribution of `sparseProofSampler`**: the output bitstring of
length `M * T n` has independent Bernoulli coordinates where coordinate `(sIdx, rep)` (at flat
index `sIdx * T n + rep`) is `true` with exact probability
`V.acceptProb O (indicatorBits (N n) ((subsetsUpTo d (N n))[sIdx])) x`. -/
theorem outputDist_sparseProofSampler (V : UniformDualOracleCircuit)
    (hVout : ∀ n, 0 < V.outLen n) (d : ℕ)
    (N : ℕ → ℕ) (hN : ComputableInPolyTime N encUnary encUnary)
    (T : ℕ → ℕ) (hT : ComputableInPolyTime T encUnary encUnary)
    (O : Set (List Bool)) (y x : List Bool) :
    let n := x.length
    let Slist := subsetsUpTo d (N n)
    (sparseProofSampler V hVout d N hN T hT).outputDist O y x =
      (Cslib.Probability.PMF.pi fun p : Fin Slist.length × Fin (T n) =>
        bernoulliPMF (V.acceptProb O (indicatorBits (N n) (Slist[p.1.1]'p.1.2)) x)
          (V.acceptProb_nonneg O _ x) (V.acceptProb_le_one O _ x)).map
        fun bits => (List.finRange Slist.length).flatMap fun i =>
          (List.finRange (T n)).map fun r => bits (i, r) := by
  classical
  intro n Slist
  let F := sparseProofSampler V hVout d N hN T hT
  set M := Slist.length
  set Tn := T n
  set K := M * Tn
  set w := V.width n
  set bw := 2 * w + 1
  set outB := n + K * bw
  let W := F.width n
  have hW_eq : W = outB + K + 1 := rfl
  have hnw : n ≤ w := V.le_width n
  have how : V.outStart n + V.outLen n ≤ w := V.out_le_width n
  have hov : 0 < V.outLen n := hVout n
  have hbw_pos : 0 < bw := by omega
  have hbl' (j : ℕ) (hj : j < K) : n + j * bw + bw ≤ outB := by
    have : (j + 1) * bw ≤ K * bw := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hbl (j : Fin K) : n + j.1 * bw + bw ≤ outB := hbl' j.1 j.2
  -- Bijection between `Fin M × Fin Tn` and `Fin K` via `(i, r) ↦ i * Tn + r`.
  let flatIdx (p : Fin M × Fin Tn) : Fin K :=
    ⟨p.1.1 * Tn + p.2.1, by
      have : (p.1.1 + 1) * Tn ≤ M * Tn := Nat.mul_le_mul_right _ p.1.2
      rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
  have hflat_bij : Function.Bijective flatIdx := by
    refine ⟨fun p q hpq => ?_, fun j => ?_⟩
    · have hval : p.1.1 * Tn + p.2.1 = q.1.1 * Tn + q.2.1 := congrArg Fin.val hpq
      have hdiv := Nat.eq_of_add_mul_eq p.2.2 q.2.2
        (show p.2.1 + p.1.1 * Tn = q.2.1 + q.1.1 * Tn by omega)
      exact Prod.ext (Fin.ext hdiv.2) (Fin.ext hdiv.1)
    · have hTn_pos : 0 < Tn := by
        rcases Nat.eq_zero_or_pos Tn with h0 | hp
        · exact absurd j.2 (by simp [K, h0])
        · exact hp
      refine ⟨(⟨j.1 / Tn, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact j.2)⟩,
          ⟨j.1 % Tn, Nat.mod_lt _ hTn_pos⟩), Fin.ext ?_⟩
      dsimp only [flatIdx]
      rw [mul_comm (j.1 / Tn) Tn]
      exact Nat.div_add_mod j.1 Tn
  let flatEquiv : Fin M × Fin Tn ≃ Fin K := Equiv.ofBijective flatIdx hflat_bij
  -- Disjoint block embeddings `blk j : Fin bw ↪ Fin W` for `j : Fin K`.
  let blk (j : Fin K) : Fin bw ↪ Fin W := blockEmb (n + j.1 * bw) (by have := hbl j; omega)
  let blks : Fin K × Fin bw ↪ Fin W :=
    ⟨fun p => blk p.1 p.2, fun p q hpq => by
      have hval : p.2.1 + (n + p.1.1 * bw) = q.2.1 + (n + q.1.1 * bw) := congrArg Fin.val hpq
      have hdiv := Nat.eq_of_add_mul_eq p.2.2 q.2.2
        (show p.2.1 + p.1.1 * bw = q.2.1 + q.1.1 * bw by omega)
      exact Prod.ext (Fin.ext hdiv.2) (Fin.ext hdiv.1)⟩
  -- Stage 1: input copy into every block.
  let copyGs : List GateCode := (List.range K).flatMap fun j => copyBlockCodes 0 (n + j * bw) n
  have hcopy_cl : GateCode.IsClassical W copyGs :=
    GateCode.IsClassical.flatMap fun j hj =>
      isClassical_copyBlockCodes (Or.inl (by omega)) (by omega)
        (by have := hbl' j (List.mem_range.mp hj); omega)
  have hcopy_read : ∀ p, readBit (GateCode.classicalRun copyGs (inputState W x)) p =
      if ∃ j < K, n + j * bw ≤ p ∧ p < n + j * bw + n then x.getD ((p - n) % bw) false
      else readBit (inputState W x) p := by
    intro p
    have hread : ∀ g ∈ copyGs, ∀ g' ∈ copyGs, g.2.1 ∉ g'.2.2 := by
      intro g hg g' hg'
      obtain ⟨j, _, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨j', _, hg'⟩ := List.mem_flatMap.mp hg'
      obtain ⟨i, hi, rfl⟩ := mem_copyBlockCodes.mp hg
      obtain ⟨i', hi', rfl⟩ := mem_copyBlockCodes.mp hg'
      simp; omega
    rw [GateCode.readBit_classicalRun_of_forall_notMem hcopy_cl hread]
    dsimp only [copyGs]
    rw [List.foldl_flatMap]
    have hinner (b : Bool) (j : ℕ) :
        (copyBlockCodes 0 (n + j * bw) n).foldl
          (fun b g => b ^^ (decide (p = g.target) && g.controls.all (readBit (inputState W x)))) b =
        (b ^^ (decide (n + j * bw ≤ p ∧ p < n + j * bw + n) &&
          x.getD (p - (n + j * bw)) false)) := by
      rw [copyBlockCodes_eq, List.foldl_map]
      by_cases hp : n + j * bw ≤ p ∧ p < n + j * bw + n
      · rw [GateCode.foldl_xor_range n (p - (n + j * bw)) _ _ fun i hi hne => by
          simp [show p ≠ n + j * bw + i by omega]]
        have hpeq : decide (p = n + j * bw + (p - (n + j * bw))) = true := decide_eq_true (by omega)
        simp only [hp, and_self, decide_true, Bool.true_and, show p - (n + j * bw) < n by omega,
          GateCode.target_mk, GateCode.controls_mk, hpeq, List.all_cons, List.all_nil,
          Bool.and_true, Nat.zero_add, readBit_inputState (show x.length ≤ W by omega)]
      · rw [GateCode.foldl_xor_range n n _ _ fun i hi _ => by
          simp [show p ≠ n + j * bw + i by omega]]
        simp [hp]
    simp only [hinner]
    by_cases hp : ∃ j < K, n + j * bw ≤ p ∧ p < n + j * bw + n
    · obtain ⟨j₀, hj₀, hlo, hhi⟩ := hp
      rw [ite_eq_left ⟨j₀, hj₀, hlo, hhi⟩, GateCode.foldl_xor_range K j₀ _ _ fun j hj hne => ?_]
      · have h0 : readBit (inputState W x) p = false :=
          readBit_inputState_of_le (show x.length ≤ p by omega)
        have hmod : (p - n) % bw = p - (n + j₀ * bw) := by
          have : p - n = (p - (n + j₀ * bw)) + j₀ * bw := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        simp [hj₀, hlo, hhi, h0, hmod]
      · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and]
        left; intro h1 h2
        have : (p - n) / bw = j₀ := by
          have : p - n = (p - (n + j₀ * bw)) + j₀ * bw := by omega
          rw [this, Nat.add_mul_div_right _ _ hbw_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have : (p - n) / bw = j := by
          have : p - n = (p - (n + j * bw)) + j * bw := by omega
          rw [this, Nat.add_mul_div_right _ _ hbw_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        omega
    · rw [ite_eq_right hp, GateCode.foldl_xor_range K K _ _ fun j hj _ => by
        simp [show ¬ (n + j * bw ≤ p ∧ p < n + j * bw + n) from fun h => hp ⟨j, hj, h⟩]]
      simp
  set X := GateCode.classicalRun copyGs (inputState W x)
  have hX_blk (j : Fin K) : X ∘ blk j = inputState bw x := by
    funext i
    rw [Function.comp_apply, ← readBit_fin X, show (blk j i : ℕ) = i.1 + (n + j.1 * bw) from rfl,
      hcopy_read]
    by_cases hin : i.1 < n
    · rw [ite_eq_left ⟨j.1, j.2, by omega, by omega⟩]
      have hmod : (i.1 + (n + j.1 * bw) - n) % bw = i.1 := by
        have : i.1 + (n + j.1 * bw) - n = i.1 + j.1 * bw := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
      rw [hmod]; rfl
    · rw [ite_eq_right (by
        rintro ⟨j', hj', h1, h2⟩
        have hdiv1 : (i.1 + (n + j.1 * bw) - n) / bw = j.1 := by
          have : i.1 + (n + j.1 * bw) - n = i.1 + j.1 * bw := by omega
          rw [this, Nat.add_mul_div_right _ _ hbw_pos, Nat.div_eq_of_lt i.2, Nat.zero_add]
        have hdiv2 : (i.1 + (n + j.1 * bw) - n) / bw = j' := by
          have : i.1 + (n + j.1 * bw) - n =
              (i.1 + (n + j.1 * bw) - (n + j' * bw)) + j' * bw := by omega
          rw [this, Nat.add_mul_div_right _ _ hbw_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hjj : j.1 = j' := by omega
        subst hjj; omega), readBit_inputState_of_le (show x.length ≤ i.1 + (n + j.1 * bw) by omega)]
      symm
      exact List.getD_eq_default _ _ (show x.length ≤ i.1 by omega)
  have hX_out_zero (p : ℕ) (hp : outB ≤ p) : readBit X p = false := by
    rw [hcopy_read, ite_eq_right, readBit_inputState_of_le (show x.length ≤ p by omega)]
    rintro ⟨j, hj, _, h2⟩
    have := hbl' j hj; omega
  -- Stage 2: heterogeneous parallel circuits on each block `j : Fin K`.
  let blockS (j : Fin K) : List ℕ := Slist[(flatEquiv.symm j).1.1]'(flatEquiv.symm j).1.2
  let blockCirc (j : Fin K) : Circuit bw :=
    DualOracleGateCode.toCircuit bw O [] (compileSparseGates w (blockS j) (V.gates n))
  let L_pairs : List ((Fin bw ↪ Fin W) × Circuit bw) :=
    (List.finRange M).flatMap fun i =>
      (List.finRange Tn).map fun r => (blk (flatEquiv (i, r)), blockCirc (flatEquiv (i, r)))
  have hL_nodup_idx : ((List.finRange M).flatMap fun i =>
      (List.finRange Tn).map fun r => flatEquiv (i, r)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_finRange Tn).map fun r₁ r₂ h =>
        congrArg Prod.snd (flatEquiv.injective h),
      (List.nodup_finRange M).imp fun {i₁ i₂} hne => List.disjoint_left.mpr fun j hj₁ hj₂ => ?_⟩
    obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hj₁
    obtain ⟨r₂, _, heq⟩ := List.mem_map.mp hj₂
    exact hne (congrArg Prod.fst (flatEquiv.injective heq.symm))
  have hL_perm : ((List.finRange M).flatMap fun i =>
      (List.finRange Tn).map fun r => flatEquiv (i, r)).Perm (List.finRange K) := by
    rw [List.perm_ext_iff_of_nodup hL_nodup_idx (List.nodup_finRange K)]
    intro j
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨(flatEquiv.symm j).1, (flatEquiv.symm j).2, flatEquiv.apply_symm_apply j⟩
  have hL_pair : L_pairs.Pairwise fun p q => ∀ i i', p.1 i ≠ q.1 i' := by
    have hmap : L_pairs = ((List.finRange M).flatMap fun i =>
        (List.finRange Tn).map fun r => flatEquiv (i, r)).map fun j => (blk j, blockCirc j) := by
      simp [L_pairs, List.map_flatMap, List.map_map, Function.comp_def]
    rw [hmap, List.pairwise_map]
    refine hL_nodup_idx.imp fun {j₁ j₂} hne i₁ i₂ h => hne ?_
    exact congrArg Prod.fst (blks.injective (show blks (j₁, i₁) = blks (j₂, i₂) from h))
  have hruns_eq : Circuit.eval (DualOracleGateCode.toCircuit W O y
      (Slist.zipIdx.flatMap fun p =>
        (List.range Tn).flatMap fun r =>
          (compileSparseGates w p.1 (V.gates n)).map
            (DualOracleGateCode.shift (n + (p.2 * Tn + r) * bw)))) =
      Circuit.eval (L_pairs.flatMap fun p => Circuit.mapWires p.1 p.2) := by
    have hzip_eq : Slist.zipIdx = (List.finRange M).map fun i => (Slist[i.1]'i.2, i.1) := by
      apply List.ext_getElem (by simp [M])
      intro i hi₁ hi₂
      have hi : i < M := by simpa [M] using hi₁
      simp [List.getElem_zipIdx]
    have hrg_eq : List.range Tn = (List.finRange Tn).map Fin.val := by
      apply List.ext_getElem (by simp)
      intro r hr₁ hr₂; simp
    have hff : ∀ {α β γ} (l : List α) (f : α → List β) (g : β → List γ),
        (l.flatMap f).flatMap g = l.flatMap fun x => (f x).flatMap g := by
      intro α β γ l f g; induction l <;> simp [*]
    dsimp only [L_pairs]
    rw [hzip_eq, List.flatMap_map, hff]
    have hpf_runs : DualOracleGateCode.toCircuit W O y
        ((List.finRange M).flatMap fun i =>
          (List.range Tn).flatMap fun r =>
            (compileSparseGates w (Slist[i.1]'i.2) (V.gates n)).map
              (DualOracleGateCode.shift (n + (i.1 * Tn + r) * bw))) =
        DualOracleGateCode.toCircuit W O []
          ((List.finRange M).flatMap fun i =>
            (List.range Tn).flatMap fun r =>
              (compileSparseGates w (Slist[i.1]'i.2) (V.gates n)).map
                (DualOracleGateCode.shift (n + (i.1 * Tn + r) * bw))) := by
      refine DualOracleGateCode.toCircuit_congr_of_proofQueryCount_eq_zero W O y [] ?_
      rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
      intro g hg
      obtain ⟨i, _, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨r, _, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      have hc0 := List.countP_eq_zero.mp
        (proofQueryCount_compileSparseGates w (Slist[i.1]'i.2) (V.gates n)) c hc
      cases c <;> simp at hc0 ⊢
    rw [hpf_runs, hrg_eq]
    have htc_flatMap {α : Type} (l : List α) (f : α → List DualOracleGateCode) :
        DualOracleGateCode.toCircuit W O [] (l.flatMap f) =
          l.flatMap fun a => DualOracleGateCode.toCircuit W O [] (f a) := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.flatMap_cons, List.flatMap_cons, DualOracleGateCode.toCircuit_append, ih]
    have hmat_flatMap {α : Type} (l : List α) (f g : α → Circuit W)
        (h : ∀ a ∈ l, Circuit.matrix (f a) = Circuit.matrix (g a)) :
        Circuit.matrix (l.flatMap f) = Circuit.matrix (l.flatMap g) := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.flatMap_cons, List.flatMap_cons, Circuit.matrix_append, Circuit.matrix_append,
          h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    have hmat : Circuit.matrix (DualOracleGateCode.toCircuit W O []
        ((List.finRange M).flatMap fun i =>
          ((List.finRange Tn).map Fin.val).flatMap fun r =>
            (compileSparseGates w (Slist[i.1]'i.2) (V.gates n)).map
              (DualOracleGateCode.shift (n + (i.1 * Tn + r) * bw)))) =
        Circuit.matrix ((List.finRange M).flatMap fun i =>
          ((List.finRange Tn).map fun r =>
            (blk (flatEquiv (i, r)), blockCirc (flatEquiv (i, r)))).flatMap
            fun p => Circuit.mapWires p.1 p.2) := by
      rw [htc_flatMap]
      refine hmat_flatMap _ _ _ fun i _ => ?_
      rw [List.flatMap_map, htc_flatMap, List.flatMap_map]
      refine hmat_flatMap _ _ _ fun r _ => ?_
      have hS_eq : blockS (flatEquiv (i, r)) = Slist[i.1]'i.2 := by
        simp [blockS, flatEquiv.symm_apply_apply]
      have hbl_ir := hbl (flatEquiv (i, r))
      have hwf := wellFormed_compileSparseGates (S := Slist[i.1]'i.2) (V.wellFormed n)
      have hshift_eq : Circuit.matrix (DualOracleGateCode.toCircuit W O []
          ((compileSparseGates w (Slist[i.1]'i.2) (V.gates n)).map
            (DualOracleGateCode.shift (n + (i.1 * Tn + r.1) * bw)))) =
          Circuit.matrix ((DualOracleGateCode.toCircuit bw O []
            (compileSparseGates w (Slist[i.1]'i.2) (V.gates n))).mapWires
            (blk (flatEquiv (i, r)))) :=
        DualOracleGateCode.matrix_toCircuit_map_shift
          (by simp only [flatEquiv, Equiv.ofBijective_apply, flatIdx] at hbl_ir; omega)
          O [] hwf
      rw [hshift_eq, show blockCirc (flatEquiv (i, r)) =
        DualOracleGateCode.toCircuit bw O [] (compileSparseGates w (Slist[i.1]'i.2) (V.gates n)) by
          simp [blockCirc, hS_eq]]
    simp only [Circuit.eval, hmat]
  set ψ₂ : Qubits W := Circuit.eval (L_pairs.flatMap fun p => Circuit.mapWires p.1 p.2) (ket X)
  have hψ₂_amp (Y : Fin W → Bool) :
      ψ₂.ofLp Y = if AgreeOff blks Y X then
          ∏ j : Fin K, ((blockCirc j).eval (ket (inputState bw x))).ofLp (Y ∘ blk j)
        else 0 := by
    dsimp only [ψ₂]
    rw [Circuit.eval_ket_apply, matrix_flatMap_mapWires_hetero L_pairs hL_pair Y X]
    have hcond : (∀ j, (∀ p ∈ L_pairs, ∀ i, p.1 i ≠ j) → Y j = X j) ↔ AgreeOff blks Y X := by
      constructor
      · intro h j hj
        refine h j fun p hp i => ?_
        obtain ⟨s, _, hp⟩ := List.mem_flatMap.mp hp
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
        exact hj (flatEquiv (s, r), i)
      · intro h j hj
        refine h j fun p => ?_
        have hmem : (blk p.1, blockCirc p.1) ∈ L_pairs := by
          dsimp only [L_pairs]
          rw [List.mem_flatMap]
          refine ⟨(flatEquiv.symm p.1).1, List.mem_finRange _, List.mem_map.mpr
            ⟨(flatEquiv.symm p.1).2, List.mem_finRange _, by simp⟩⟩
        exact hj _ hmem p.2
    rw [if_congr hcond rfl rfl]
    split_ifs
    · have hmap : L_pairs.map (fun p => (Circuit.matrix p.2 : Matrix _ _ ℂ) (Y ∘ p.1) (X ∘ p.1)) =
          ((List.finRange M).flatMap fun i => (List.finRange Tn).map fun r => flatEquiv (i, r)).map
            fun j => (Circuit.matrix (blockCirc j) : Matrix _ _ ℂ) (Y ∘ blk j) (X ∘ blk j) := by
        simp [L_pairs, List.map_flatMap, List.map_map, Function.comp_def]
      rw [hmap, (hL_perm.map _).prod_eq, prod_map_finRange]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hX_blk j, Circuit.eval_ket_apply]
    · rfl
  -- Stage 3: readout copy of bit `V.outStart n` from each block `j` to `outB + j`.
  let outGs : List GateCode := (List.range K).map fun j =>
    (false, outB + j, [n + j * bw + V.outStart n])
  have hout_cl : GateCode.IsClassical W outGs := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    have hbj := hbl' j hj'
    refine ⟨rfl, by simp, by simp; omega, fun a ha => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> omega
  have hout_read (Y : Fin W → Bool) (hY : ∀ p, outB ≤ p → readBit Y p = false) :
      F.readout n (GateCode.classicalRun outGs Y) =
        (List.finRange K).map fun j => (Y ∘ blk j) ⟨V.outStart n, by omega⟩ := by
    have hread : ∀ g ∈ outGs, ∀ g' ∈ outGs, g.2.1 ∉ g'.2.2 := by
      intro g hg g' hg'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hg'
      have := hbl' j' (List.mem_range.mp hj')
      simp; omega
    have hbit (j : Fin K) :
        readBit (GateCode.classicalRun outGs Y) (outB + j.1) =
          (Y ∘ blk j) ⟨V.outStart n, by omega⟩ := by
      rw [GateCode.readBit_classicalRun_of_forall_notMem hout_cl hread,
        hY (outB + j.1) (by omega)]
      dsimp only [outGs]
      rw [List.foldl_map, GateCode.foldl_xor_range K j.1 _ _ fun j' _ hne => by
        simp [GateCode.target_mk, hne.symm]]
      simp only [GateCode.target_mk, GateCode.controls_mk, j.2, decide_true, Bool.true_and,
        List.all_cons, List.all_nil, Bool.and_true, Bool.false_xor]
      rw [Function.comp_apply, ← readBit_fin Y]
      congr 1; simp [blk, blockEmb_apply_val]; omega
    apply List.ext_getElem (by
      rw [UniformDualOracleCircuit.length_readout]
      change K = ((List.finRange K).map _).length
      simp)
    intro j hj₁ hj₂
    have hj : j < K := by simpa [F, sparseProofSampler, M, Tn, K] using hj₁
    change (List.ofFn fun k : Fin K => (GateCode.classicalRun outGs Y)
      ⟨outB + k.1, by omega⟩)[j]'(by simp [hj]) = _
    rw [List.getElem_ofFn, ← readBit_fin (GateCode.classicalRun outGs Y) ⟨outB + j, by omega⟩,
      List.getElem_map, List.getElem_finRange]
    exact hbit ⟨j, hj⟩
  have hrun_full : F.runState O y x = Circuit.eval (Circuit.ofCodes W outGs) ψ₂ := by
    rw [UniformDualOracleCircuit.runState_eq_run]
    have hgates : F.gates x.length =
        copyGs.map .elem ++
          (Slist.zipIdx.flatMap fun p => (List.range Tn).flatMap fun r =>
            (compileSparseGates w p.1 (V.gates n)).map
              (DualOracleGateCode.shift (n + (p.2 * Tn + r) * bw))) ++
          outGs.map .elem := by
      change ((List.range K).flatMap fun j =>
          (copyBlockCodes 0 (n + j * bw) n).map DualOracleGateCode.elem) ++
        _ ++
        ((List.range K).flatMap fun j =>
          [DualOracleGateCode.elem (false, outB + j, [n + j * bw + V.outStart n])]) = _
      congr 1
      · congr 1; simp [copyGs, List.map_flatMap]
      · rw [← List.flatMap_singleton' (outGs.map DualOracleGateCode.elem), List.flatMap_map,
          List.flatMap_map]
    rw [hgates, DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_append,
      DualOracleGateCode.toCircuit_map_elem, DualOracleGateCode.toCircuit_map_elem,
      Circuit.run, Circuit.eval_append, Circuit.eval_append, Circuit.eval_ofCodes_ket hcopy_cl,
      hruns_eq]
  -- Exact acceptance probability of each block `j : Fin K`.
  have hblock_prob (j : Fin K) (b : Bool) :
      (∑ a ∈ univ.filter (fun a : Fin bw → Bool => a ⟨V.outStart n, by omega⟩ = b),
        ‖((blockCirc j).eval (ket (inputState bw x))).ofLp a‖ ^ 2) =
      if b then V.acceptProb O (indicatorBits (N n) (blockS j)) x
      else 1 - V.acceptProb O (indicatorBits (N n) (blockS j)) x := by
    have hSmem : blockS j ∈ subsetsUpTo d (N n) := List.getElem_mem _
    obtain ⟨_, hSpw, hSlt⟩ := mem_subsetsUpTo_iff.mp hSmem
    have hSnd : (blockS j).Nodup := hSpw.imp ne_of_lt
    let emb₀ : Fin w ↪ Fin bw := blockEmb 0 (by omega)
    let u₀ : Fin bw → Bool := fun _ => false
    have hinit : ket (inputState bw x) = embedState emb₀ u₀ (ket (inputState w x)) := by
      rw [embedState_ket]; congr 1; apply funext_readBit; intro p
      by_cases hp : p < w
      · have hpos : p = ((emb₀ ⟨p, hp⟩ : Fin bw) : ℕ) := by simp [emb₀, blockEmb_apply_val]
        rw [hpos, readBit_fin, readBit_fin, glue_apply_emb, ← readBit_fin (inputState w x),
          readBit_inputState hnw, ← readBit_fin (inputState bw x), ← hpos,
          readBit_inputState (by omega)]
      · rw [GateCode.readBit_glue_of_forall_ne emb₀ _ _ fun i => by
            simp only [emb₀, blockEmb_apply_val]; omega,
          readBit_inputState_of_le (by omega)]
        by_cases hpb : p < bw
        · rw [readBit_of_lt u₀ hpb]
        · rw [readBit_of_le u₀ (not_lt.mp hpb)]
    have heval : (blockCirc j).eval (ket (inputState bw x)) =
        embedState emb₀ u₀ (V.runState O (indicatorBits (N n) (blockS j)) x) := by
      dsimp only [blockCirc]
      rw [hinit]
      exact eval_toCircuit_compileSparseGates O hSnd hSlt (V.wellFormed n) u₀
        (fun p _ => by
          by_cases hp : p < bw
          · rw [readBit_of_lt _ hp]
          · rw [readBit_of_le _ (not_lt.mp hp)])
        (ket (inputState w x))
    rw [heval]
    have htrue : (∑ a ∈ univ.filter (fun a : Fin bw → Bool => a ⟨V.outStart n, by omega⟩ = true),
        ‖(embedState emb₀ u₀ (V.runState O (indicatorBits (N n) (blockS j)) x)).ofLp a‖ ^ 2) =
        V.acceptProb O (indicatorBits (N n) (blockS j)) x := by
      rw [UniformDualOracleCircuit.acceptProb_eq_measureProb, measureProb, sum_filter]
      have hterm (a : Fin bw → Bool) :
          ‖(embedState emb₀ u₀ (V.runState O (indicatorBits (N n) (blockS j)) x)).ofLp a‖ ^ 2 =
            if AgreeOff emb₀ a u₀ then
              ‖(V.runState O (indicatorBits (N n) (blockS j)) x).ofLp (a ∘ emb₀)‖ ^ 2
            else 0 := by
        rw [embedState_apply]
        split_ifs <;> simp
      simp_rw [hterm]
      rw [show (∑ a : Fin bw → Bool, if a ⟨V.outStart n, by omega⟩ = true then
            (if AgreeOff emb₀ a u₀ then
              ‖(V.runState O (indicatorBits (N n) (blockS j)) x).ofLp (a ∘ emb₀)‖ ^ 2
            else 0) else 0) =
          ∑ a : Fin bw → Bool, if AgreeOff emb₀ a u₀ then
            (if a ⟨V.outStart n, by omega⟩ = true then
              ‖(V.runState O (indicatorBits (N n) (blockS j)) x).ofLp (a ∘ emb₀)‖ ^ 2
            else 0) else 0 from
        sum_congr rfl fun _ _ => by split_ifs <;> rfl]
      rw [sum_agreeOff emb₀ u₀]
      have hpos : (⟨V.outStart n, by omega⟩ : Fin bw) = emb₀ ⟨V.outStart n, by omega⟩ := by
        ext; simp [emb₀, blockEmb_apply_val]
      simp_rw [hpos, glue_apply_emb, glue_comp, ← sum_filter]
      congr 1; ext z
      simp only [onesAt, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton,
        forall_eq, n]
      have how' := V.out_le_width x.length
      have hov' := hVout x.length
      exact ⟨fun hz => ⟨by omega, hz⟩, fun ⟨_, hz⟩ => hz⟩
    cases b
    · rw [ite_eq_right Bool.false_ne_true]
      have htot : (∑ a : Fin bw → Bool,
          ‖(embedState emb₀ u₀ (V.runState O (indicatorBits (N n) (blockS j)) x)).ofLp a‖ ^ 2) =
          1 := by
        have hterm (a : Fin bw → Bool) :
            ‖(embedState emb₀ u₀ (V.runState O (indicatorBits (N n) (blockS j)) x)).ofLp a‖ ^ 2 =
              if AgreeOff emb₀ a u₀ then
                ‖(V.runState O (indicatorBits (N n) (blockS j)) x).ofLp (a ∘ emb₀)‖ ^ 2
              else 0 := by rw [embedState_apply]; split_ifs <;> simp
        simp_rw [hterm]
        rw [sum_agreeOff emb₀ u₀]
        simp_rw [glue_comp]
        rw [← EuclideanSpace.norm_sq_eq, UniformDualOracleCircuit.norm_runState, one_pow]
      have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin bw → Bool))
        (fun a => a ⟨V.outStart n, by omega⟩ = true)
        (fun a =>
          ‖(embedState emb₀ u₀ (V.runState O (indicatorBits (N n) (blockS j)) x)).ofLp a‖ ^ 2)
      have hcompl : (univ.filter fun a : Fin bw → Bool => a ⟨V.outStart n, by omega⟩ = false) =
          univ.filter fun a : Fin bw → Bool => ¬ a ⟨V.outStart n, by omega⟩ = true := by
        ext a; cases a ⟨V.outStart n, by omega⟩ <;> simp
      rw [hcompl]; linarith
    · rw [ite_eq_left rfl]; exact htrue
  -- Combine all 3 stages to match the `PMF.pi` map.
  let packBits (bits : Fin M × Fin Tn → Bool) : List Bool :=
    (List.finRange M).flatMap fun i => (List.finRange Tn).map fun r => bits (i, r)
  have hpack_eq (zs : Fin K → Bool) :
      (List.finRange K).map zs = packBits (zs ∘ flatEquiv) := by
    apply List.ext_getElem (by simp [packBits, List.length_flatMap, K, M, Tn])
    intro j hj₁ hj₂
    have hj : j < K := by simpa using hj₁
    have hTn_pos : 0 < Tn := by
      rcases Nat.eq_zero_or_pos Tn with h0 | hp
      · exact absurd hj (by simp [K, h0])
      · exact hp
    let i₀ : Fin M := ⟨j / Tn, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩
    let r₀ : Fin Tn := ⟨j % Tn, Nat.mod_lt _ hTn_pos⟩
    have hj_eq : flatEquiv (i₀, r₀) = ⟨j, hj⟩ := by
      ext; dsimp only [flatEquiv, Equiv.ofBijective_apply, flatIdx, i₀, r₀]
      rw [mul_comm (j / Tn) Tn]; exact Nat.div_add_mod j Tn
    simp only [List.getElem_map, List.getElem_finRange]
    dsimp only [packBits]
    have hsplit : List.finRange M =
        (List.finRange M).take i₀.1 ++ i₀ :: (List.finRange M).drop (i₀.1 + 1) := by
      conv_lhs => rw [← List.take_append_drop i₀.1 (List.finRange M)]
      congr 1
      rw [List.drop_eq_getElem_cons (by simp [i₀.2])]
      simp
    have hpre_len : (((List.finRange M).take i₀.1).flatMap fun i =>
        (List.finRange Tn).map fun r => (zs ∘ flatEquiv) (i, r)).length = i₀.1 * Tn := by
      rw [List.length_flatMap]
      have hmap : (((List.finRange M).take i₀.1).map fun i =>
          ((List.finRange Tn).map fun r => (zs ∘ flatEquiv) (i, r)).length) =
          ((List.finRange M).take i₀.1).map fun _ => Tn := List.map_congr_left fun _ _ => by simp
      rw [hmap, List.map_const', List.sum_replicate, List.length_take, List.length_finRange,
        Nat.min_eq_left i₀.2.le, smul_eq_mul]
    have hdivmod : i₀.1 * Tn + r₀.1 = j := by
      dsimp only [i₀, r₀]; rw [mul_comm (j / Tn) Tn]; exact Nat.div_add_mod j Tn
    have hj_ge : i₀.1 * Tn ≤ j := by omega
    have hj_sub : j - i₀.1 * Tn = r₀.1 := by omega
    have hlt_blk : j - (((List.finRange M).take i₀.1).flatMap fun i =>
        (List.finRange Tn).map fun r => (zs ∘ flatEquiv) (i, r)).length <
        ((List.finRange Tn).map fun r => (zs ∘ flatEquiv) (i₀, r)).length := by
      rw [hpre_len, hj_sub, List.length_map, List.length_finRange]; exact r₀.2
    conv_rhs =>
      arg 1; rw [hsplit, List.flatMap_append, List.flatMap_cons]
    rw [List.getElem_append_right (by rw [hpre_len]; exact hj_ge),
      List.getElem_append_left hlt_blk]
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
    congr 1
    apply Fin.ext
    change j = i₀.1 * Tn + (j - (((List.finRange M).take i₀.1).flatMap fun i =>
      (List.finRange Tn).map fun r => (zs ∘ flatEquiv) (i, r)).length)
    rw [hpre_len, hj_sub, hdivmod]
  have hpack_inj : Function.Injective packBits := by
    intro b₁ b₂ heq
    have h1 : (List.finRange K).map (b₁ ∘ flatEquiv.symm) =
        (List.finRange K).map (b₂ ∘ flatEquiv.symm) := by
      rw [hpack_eq, hpack_eq]
      simpa [Function.comp_def] using heq
    funext p
    have hget := congrArg (fun l => l[(flatEquiv p).1]?) h1
    simpa using hget
  refine PMF.ext fun s => ?_
  change F.outputDist O y x s = _
  rw [UniformDualOracleCircuit.outputDist_eq_measureOut, measureOut_eq_ofReal_measureProb,
    hrun_full,
    PMF.map_apply]
  have hmp_s : measureProb (Circuit.eval (Circuit.ofCodes W outGs) ψ₂)
      (univ.filter fun Z => F.readout n Z = s) =
      ∑ Y ∈ univ.filter (fun Y : Fin W → Bool =>
          AgreeOff blks Y X ∧
            (List.finRange K).map (fun j => (Y ∘ blk j) ⟨V.outStart n, by omega⟩) = s),
        ‖ψ₂.ofLp Y‖ ^ 2 := by
    rw [Circuit.measureProb_eval_ofCodes hout_cl]
    have hY_zero : ∀ Y : Fin W → Bool, AgreeOff blks Y X → ∀ p, outB ≤ p → readBit Y p = false := by
      intro Y hY p hp
      by_cases hpW : p < W
      · rw [readBit_of_lt Y hpW, hY ⟨p, hpW⟩ fun q => by
          intro h
          have hval : (blk q.1 q.2 : ℕ) = p := congrArg Fin.val h
          simp only [blk, blockEmb_apply_val] at hval
          have := hbl q.1; omega, ← readBit_of_lt X hpW]
        exact hX_out_zero p hp
      · rw [readBit_of_le Y (not_lt.mp hpW)]
    rw [sum_filter]
    refine sum_congr rfl fun Y _ => ?_
    by_cases hA : AgreeOff blks Y X
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hout_read Y (hY_zero Y hA)]
      simp only [hA, true_and]
    · have h0 : ψ₂.ofLp Y = 0 := by rw [hψ₂_amp Y, ite_eq_right hA]
      simp [h0, hA]
  by_cases hs : ∃ bits : Fin M × Fin Tn → Bool, packBits bits = s
  · obtain ⟨bits, rfl⟩ := hs
    rw [tsum_eq_single bits]
    swap
    · intro b' hb'
      exact ite_eq_right fun heq => hb' (hpack_inj heq.symm)
    rw [ite_eq_left rfl, Cslib.Probability.PMF.pi_apply]
    have hprod_ofReal : (∏ p : Fin M × Fin Tn,
        bernoulliPMF (V.acceptProb O (indicatorBits (N n) (Slist[p.1.1]'p.1.2)) x)
          (V.acceptProb_nonneg O _ x) (V.acceptProb_le_one O _ x) (bits p)) =
        ENNReal.ofReal (∏ j : Fin K,
          if bits (flatEquiv.symm j) then V.acceptProb O (indicatorBits (N n) (blockS j)) x
          else 1 - V.acceptProb O (indicatorBits (N n) (blockS j)) x) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun j _ => by
        split_ifs
        · exact V.acceptProb_nonneg O _ x
        · linarith [V.acceptProb_le_one O (indicatorBits (N n) (blockS j)) x]]
      refine Fintype.prod_equiv flatEquiv _ _ fun p => ?_
      have hS_eq : blockS (flatEquiv p) = Slist[p.1.1]'p.1.2 := by
        simp [blockS, flatEquiv.symm_apply_apply]
      simp only [flatEquiv.symm_apply_apply, hS_eq]
      cases bits p <;> simp
    rw [hprod_ofReal, hmp_s]
    congr 1
    have hsum_eq : (∑ Y ∈ univ.filter (fun Y : Fin W → Bool =>
          AgreeOff blks Y X ∧
            (List.finRange K).map (fun j => (Y ∘ blk j) ⟨V.outStart n, by omega⟩) =
              packBits bits),
          ‖ψ₂.ofLp Y‖ ^ 2) =
        ∑ Y : Fin W → Bool, if AgreeOff blks Y X then
          if (fun j : Fin K => (Y ∘ blk j) ⟨V.outStart n, by omega⟩) = bits ∘ flatEquiv.symm then
            ∏ j : Fin K, ‖((blockCirc j).eval (ket (inputState bw x))).ofLp (Y ∘ blk j)‖ ^ 2
          else 0 else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun Y _ => ?_
      by_cases hA : AgreeOff blks Y X
      · rw [ite_eq_left hA]
        have hlist_iff : (List.finRange K).map (fun j => (Y ∘ blk j) ⟨V.outStart n, by omega⟩) =
            packBits bits ↔
            (fun j : Fin K => (Y ∘ blk j) ⟨V.outStart n, by omega⟩) = bits ∘ flatEquiv.symm := by
          rw [hpack_eq]
          constructor
          · intro heq
            have hinv := hpack_inj heq
            funext j
            have := congrFun hinv (flatEquiv.symm j)
            simpa [Function.comp_def] using this
          · intro hfun; rw [hfun]; congr 1; funext p; simp [Function.comp_def]
        by_cases hL : (fun j : Fin K => (Y ∘ blk j) ⟨V.outStart n, by omega⟩) =
            bits ∘ flatEquiv.symm
        · rw [ite_eq_left ⟨hA, hlist_iff.mpr hL⟩, ite_eq_left hL, hψ₂_amp Y, ite_eq_left hA,
            norm_prod, Finset.prod_pow]
        · rw [ite_eq_right (fun h => hL (hlist_iff.mp h.2)), ite_eq_right hL]
      · simp [hA]
    rw [hsum_eq, sum_agreeOff blks X]
    let curryEquiv : (Fin K × Fin bw → Bool) ≃ (Fin K → Fin bw → Bool) := Equiv.curry _ _ _
    have hcomp_blk (u : Fin K × Fin bw → Bool) (j : Fin K) :
        (glue blks u X) ∘ blk j = curryEquiv u j := by
      funext i; exact glue_apply_emb blks u X (j, i)
    simp_rw [hcomp_blk]
    rw [Fintype.sum_equiv curryEquiv _ (fun u : Fin K → Fin bw → Bool =>
      if (fun j : Fin K => u j ⟨V.outStart n, by omega⟩) = bits ∘ flatEquiv.symm then
        ∏ j : Fin K, ‖((blockCirc j).eval (ket (inputState bw x))).ofLp (u j)‖ ^ 2 else 0)
      (fun _ => rfl), ← sum_filter]
    have hfib := sum_prod_fiber_hetero
      (f := fun j (a : Fin bw → Bool) =>
        ‖((blockCirc j).eval (ket (inputState bw x))).ofLp a‖ ^ 2)
      (φ := fun a : Fin bw → Bool => a ⟨V.outStart n, by omega⟩)
      (bits ∘ flatEquiv.symm)
    rw [show (univ.filter fun u : Fin K → Fin bw → Bool =>
          (fun j : Fin K => u j ⟨V.outStart n, by omega⟩) = bits ∘ flatEquiv.symm) =
        @Finset.filter (Fin K → Fin bw → Bool)
          (fun u => (fun j : Fin K => u j ⟨V.outStart n, by omega⟩) = bits ∘ flatEquiv.symm)
          _ univ from by ext u; simp,
      hfib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact hblock_prob j (bits (flatEquiv.symm j))
  · have hrhs0 : (∑' a : Fin M × Fin Tn → Bool,
        @ite ENNReal (s = packBits a) (Classical.propDecidable _)
          ((Cslib.Probability.PMF.pi fun p : Fin M × Fin Tn =>
            bernoulliPMF (V.acceptProb O (indicatorBits (N n) (Slist[p.1.1]'p.1.2)) x)
              (V.acceptProb_nonneg O _ x) (V.acceptProb_le_one O _ x)) a) 0) = 0 := by
      rw [tsum_eq_zero_iff]
      intro a
      exact ite_eq_right fun heq => hs ⟨a, heq.symm⟩
    rw [hrhs0, hmp_s]
    have h0 : (∑ Y ∈ univ.filter (fun Y : Fin W → Bool =>
        AgreeOff blks Y X ∧
          (List.finRange K).map (fun j => (Y ∘ blk j) ⟨V.outStart n, by omega⟩) = s),
        ‖ψ₂.ofLp Y‖ ^ 2) = 0 := by
      refine sum_eq_zero fun Y hY => ?_
      have heq := (mem_filter.mp hY).2.2
      rw [hpack_eq] at heq
      exact absurd ⟨_, heq⟩ hs
    rw [h0, ENNReal.ofReal_zero]

end Papers.arxiv_2411_00946
