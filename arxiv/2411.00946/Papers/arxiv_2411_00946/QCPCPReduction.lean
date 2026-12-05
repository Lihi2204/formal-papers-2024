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

public import Papers.arxiv_2411_00946.BQOracleContainment
public import Papers.arxiv_2411_00946.ClassicalToQuantumQuery
public import Papers.arxiv_2411_00946.QCPCPPolynomial
public import Papers.arxiv_2411_00946.QCPCPSampler

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Reduction from `QCPCP_Q[O(1)]` to `MLPTP`, `BQ · NP`, and `BQP^{NP^O}`

Formalizes `alg:reduction`, `thm:reduction`, `cor:containment_BQNP`, and `lem:contwithA` of
`arXiv:2411.00946`:

* Given a `q`-query `QCPCP_Q` verifier `V` (constant `q`, gap `c - s ≥ 1 / poly(n)`, optional
  external oracle `O`), `sparseProofSampler` draws `T |x|` independent Bernoulli samples of `V`'s
  acceptance bit on every sparse indicator proof `1_S` (`|S| ≤ 2q`).
* `buildMLPTP` computes exact integer Möbius numerators from the empirical counts, producing an
  `MLPTPInstance` of degree at most `2q` and polynomial bit-precision (`log₂ gridDenom = poly(n)`).
* Hoeffding's inequality (`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`) and a union
  bound over the `monomialCount (p |x|) (2q)` subsets guarantee uniform polynomial accuracy
  `< gap / 4` with probability at least `1 - 2 ^ (-r |x|)` for any polynomial `r`.
* This yields `QCPCP_Q[q] ⊆ BQ · NP` (`cor:containment_BQNP`) and the relativizing chain
  `QCPCP[q]^O ⊆ QCPCP_Q[q]^O ⊆ (BQ · NP)^O ⊆ BQP^{NP^O}` (`lem:contwithA`).

## Main definitions

* `listSubsetBool`: decidable subset test on lists of natural numbers.
* `buildMLPTP`: classical polynomial-time post-processor implementing `alg:reduction` via exact
  integer Möbius inversion of sparse-proof acceptance counts.

## Main results

* `computableInPolyTime_buildMLPTP`: polynomial-time computability of `buildMLPTP`.
* `thm_reduction`: `thm:reduction` (`main.tex:584`), relativized to an arbitrary oracle `O` with
  exponentially small failure probability `2 ^ (-r |x|)`.
* `QCPCPQWithOracle_subset_BQOpWithOracle_NP`: relativized containment in `(BQ · NP)^O` for
  arbitrary `1 / poly(n)` completeness-soundness gap with polynomial-time rational midpoint.
* `cor_containment_BQNP`: `QCPCP_Q[q] ⊆ BQ · NP` (`cor:containment_BQNP`, `main.tex:735`).
* `lem_contwithA`: `QCPCP[q]^O ⊆ QCPCP_Q[q]^O ⊆ (BQ · NP)^O ⊆ BQP^{NP^O}` (`lem:contwithA`,
  `main.tex:852`).
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### Exact Integer Möbius Post-Processor (`alg:reduction`) -/

/-- Decidable subset test `U ⊆ S` on lists of natural numbers. -/
@[expose] def listSubsetBool (U S : List ℕ) : Bool :=
  U.all fun a => S.any fun b => decide (a ≤ b) && decide (b ≤ a)

/-- Explicit formula for `listSubsetBool`. -/
theorem listSubsetBool_eq_all (U S : List ℕ) :
    listSubsetBool U S = U.all fun a => S.any fun b => decide (a ≤ b) && decide (b ≤ a) := rfl

theorem listSubsetBool_eq_true_iff (U S : List ℕ) :
    listSubsetBool U S = true ↔ ∀ a ∈ U, a ∈ S := by
  simp only [listSubsetBool, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h a ha
    obtain ⟨b, hb, h1, h2⟩ := h a ha
    exact (le_antisymm h1 h2) ▸ hb
  · intro h a ha
    exact ⟨a, h a ha, le_rfl, le_rfl⟩

/-- `listSubsetBool` is polynomial-time computable on unary lists. -/
private theorem computableInPolyTime_listSubsetBool :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => listSubsetBool p.1 p.2)
      (encPair (encList encUnary) (encList encUnary)) encBool := by
  unfold listSubsetBool
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.fst _ _) ?_
  refine ComputableInPolyTime.anyWithInput
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) ?_
  have ha : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × ℕ => q.1.2)
      (encPair (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) encUnary)
      encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × ℕ => q.2)
      (encPair (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) encUnary)
      encUnary :=
    ComputableInPolyTime.snd _ _
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_le' ha hb).prod (ComputableInPolyTime.unary_le' hb ha))

/-- **Classical post-processor for `alg:reduction`**: given fixed degree `d`, variable count `N`,
repetition count `T`, rational threshold `mNum / mDen`, and the flat sample bitstring `samples`
from `sparseProofSampler`, reconstructs the scaled integer Möbius coefficients and outputs an
`MLPTPInstance` on grid denominator `T * mDen` with threshold `T * mNum`. -/
def buildMLPTP (d N T mNum mDen : ℕ) (samples : List Bool) : MLPTPInstance :=
  let Slist := subsetsUpTo d N
  let counts : List (List ℕ × ℕ) := Slist.zipIdx.map fun p =>
    (p.1, ((samples.drop (p.2 * T)).take T).countP (fun b => b))
  let terms : List (List ℕ × ℤ) := Slist.map fun S =>
    let cHat : ℤ := (counts.map fun q =>
      if listSubsetBool q.1 S then (-1 : ℤ) ^ (S.length - q.1.length) * (q.2 : ℤ)
      else 0).sum
    (S, (mDen : ℤ) * cHat)
  { numVars := N
    gridDenom := T * mDen
    terms := terms
    thresholdNum := T * mNum }

/-- Every monomial in `buildMLPTP` has degree at most `d`. -/
theorem buildMLPTP_degree_le (d N T mNum mDen : ℕ) (samples : List Bool) :
    ∀ t ∈ (buildMLPTP d N T mNum mDen samples).terms, t.1.length ≤ d := by
  intro t ht
  dsimp only [buildMLPTP] at ht
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ht
  exact (mem_subsetsUpTo_iff.mp hS).1

/-- Variable count of `buildMLPTP`. -/
theorem buildMLPTP_numVars (d N T mNum mDen : ℕ) (samples : List Bool) :
    (buildMLPTP d N T mNum mDen samples).numVars = N := by rfl

/-- Grid denominator of `buildMLPTP`. -/
theorem buildMLPTP_gridDenom (d N T mNum mDen : ℕ) (samples : List Bool) :
    (buildMLPTP d N T mNum mDen samples).gridDenom = T * mDen := by rfl

/-- Threshold numerator of `buildMLPTP`. -/
theorem buildMLPTP_thresholdNum (d N T mNum mDen : ℕ) (samples : List Bool) :
    (buildMLPTP d N T mNum mDen samples).thresholdNum = T * mNum := by rfl

/-- Polynomial-time computability of `buildMLPTP` for any fixed degree `d`. -/
theorem computableInPolyTime_buildMLPTP {γ : Type} {encIn : γ ↪ List Bool} (d : ℕ)
    {N T mNum mDen : γ → ℕ} {samples : γ → List Bool}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hT : ComputableInPolyTime T encIn encUnary)
    (hmNum : ComputableInPolyTime mNum encIn encNat)
    (hmDen : ComputableInPolyTime mDen encIn encNat)
    (hsamp : ComputableInPolyTime samples encIn encBits) :
    ComputableInPolyTime
      (fun x => buildMLPTP d (N x) (T x) (mNum x) (mDen x) (samples x)) encIn encMLPTP := by
  have hSlist : ComputableInPolyTime (fun x => subsetsUpTo d (N x))
      encIn (encList (encList encUnary)) :=
    (computableInPolyTime_subsetsUpTo d).comp hN
  have hzip : ComputableInPolyTime (fun x => (subsetsUpTo d (N x)).zipIdx)
      encIn (encList (encPair (encList encUnary) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encList encUnary)).comp hSlist
  have hcounts : ComputableInPolyTime
      (fun x => (subsetsUpTo d (N x)).zipIdx.map fun p =>
        (p.1, (((samples x).drop (p.2 * T x)).take (T x)).countP (fun b => b)))
      encIn (encList (encPair (encList encUnary) encUnary)) := by
    refine ComputableInPolyTime.mapWithInput hzip ?_
    have hx : ComputableInPolyTime (fun q : γ × (List ℕ × ℕ) => q.1)
        (encPair encIn (encPair (encList encUnary) encUnary)) encIn :=
      ComputableInPolyTime.fst _ _
    have hS : ComputableInPolyTime (fun q : γ × (List ℕ × ℕ) => q.2.1)
        (encPair encIn (encPair (encList encUnary) encUnary)) (encList encUnary) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hidx : ComputableInPolyTime (fun q : γ × (List ℕ × ℕ) => q.2.2)
        (encPair encIn (encPair (encList encUnary) encUnary)) encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hslice : ComputableInPolyTime
        (fun q : γ × (List ℕ × ℕ) => ((samples q.1).drop (q.2.2 * T q.1)).take (T q.1))
        (encPair encIn (encPair (encList encUnary) encUnary)) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput (hsamp.comp hx)
          (ComputableInPolyTime.unary_mul' hidx (hT.comp hx)))
        (hT.comp hx)
    have hcnt : ComputableInPolyTime
        (fun q : γ × (List ℕ × ℕ) =>
          (((samples q.1).drop (q.2.2 * T q.1)).take (T q.1)).countP (fun b => b))
        (encPair encIn (encPair (encList encUnary) encUnary)) encUnary :=
      ComputableInPolyTime.bitsCountPWithInput hslice (ComputableInPolyTime.snd _ _)
    exact hS.prod hcnt
  have hterms : ComputableInPolyTime
      (fun x => (subsetsUpTo d (N x)).map fun S =>
        let counts := (subsetsUpTo d (N x)).zipIdx.map fun p =>
          (p.1, (((samples x).drop (p.2 * T x)).take (T x)).countP (fun b => b))
        let cHat : ℤ := (counts.map fun q =>
          if listSubsetBool q.1 S then (-1 : ℤ) ^ (S.length - q.1.length) * (q.2 : ℤ)
          else 0).sum
        (S, (mDen x : ℤ) * cHat))
      encIn (encList (encPair (encList encNat) encIntBin)) := by
    refine ComputableInPolyTime.mapWithInput hSlist ?_
    have hx : ComputableInPolyTime (fun q : γ × List ℕ => q.1)
        (encPair encIn (encList encUnary)) encIn :=
      ComputableInPolyTime.fst _ _
    have hSu : ComputableInPolyTime (fun q : γ × List ℕ => q.2)
        (encPair encIn (encList encUnary)) (encList encUnary) :=
      ComputableInPolyTime.snd _ _
    have hSb : ComputableInPolyTime (fun q : γ × List ℕ => q.2)
        (encPair encIn (encList encUnary)) (encList encNat) :=
      ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hSu).of_enc_eq fun q =>
        congrArg (encList encNat) (List.map_id q.2).symm
    have hsummands : ComputableInPolyTime
        (fun q : γ × List ℕ =>
          ((subsetsUpTo d (N q.1)).zipIdx.map fun p =>
            (p.1, (((samples q.1).drop (p.2 * T q.1)).take (T q.1)).countP (fun b => b))).map
            fun r => if listSubsetBool r.1 q.2 then (-1 : ℤ) ^ (q.2.length - r.1.length) * (r.2 : ℤ)
              else 0)
        (encPair encIn (encList encUnary)) (encList encIntBin) := by
      refine ComputableInPolyTime.mapWithInput (hcounts.comp hx) ?_
      have hS2 : ComputableInPolyTime (fun w : (γ × List ℕ) × (List ℕ × ℕ) => w.1.2)
          (encPair (encPair encIn (encList encUnary)) (encPair (encList encUnary) encUnary))
          (encList encUnary) :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hU2 : ComputableInPolyTime (fun w : (γ × List ℕ) × (List ℕ × ℕ) => w.2.1)
          (encPair (encPair encIn (encList encUnary)) (encPair (encList encUnary) encUnary))
          (encList encUnary) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have hcnt2 : ComputableInPolyTime (fun w : (γ × List ℕ) × (List ℕ × ℕ) => w.2.2)
          (encPair (encPair encIn (encList encUnary)) (encPair (encList encUnary) encUnary))
          encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hcond : ComputableInPolyTime
          (fun w : (γ × List ℕ) × (List ℕ × ℕ) => listSubsetBool w.2.1 w.1.2)
          (encPair (encPair encIn (encList encUnary)) (encPair (encList encUnary) encUnary))
          encBool :=
        computableInPolyTime_listSubsetBool.comp (hU2.prod hS2)
      have hdiff : ComputableInPolyTime
          (fun w : (γ × List ℕ) × (List ℕ × ℕ) => w.1.2.length - w.2.1.length)
          (encPair (encPair encIn (encList encUnary)) (encPair (encList encUnary) encUnary))
          encUnary :=
        ComputableInPolyTime.unary_sub'
          ((ComputableInPolyTime.length_list encUnary).comp hS2)
          ((ComputableInPolyTime.length_list encUnary).comp hU2)
      have hval : ComputableInPolyTime
          (fun w : (γ × List ℕ) × (List ℕ × ℕ) =>
            (-1 : ℤ) ^ (w.1.2.length - w.2.1.length) * (w.2.2 : ℤ))
          (encPair (encPair encIn (encList encUnary)) (encPair (encList encUnary) encUnary))
          encIntBin :=
        ComputableInPolyTime.intBin_mul'
          (ComputableInPolyTime.intBin_pow' (.const (-1 : ℤ)) hdiff)
          (ComputableInPolyTime.intBin_natCast.comp
            (ComputableInPolyTime.unary_to_binary.comp hcnt2))
      exact (hcond.ite' hval (.const 0)).of_enc_eq fun w => by
        cases listSubsetBool w.2.1 w.1.2 <;> rfl
    have hcHat : ComputableInPolyTime
        (fun q : γ × List ℕ =>
          (((subsetsUpTo d (N q.1)).zipIdx.map fun p =>
            (p.1, (((samples q.1).drop (p.2 * T q.1)).take (T q.1)).countP (fun b => b))).map
            fun r => if listSubsetBool r.1 q.2 then (-1 : ℤ) ^ (q.2.length - r.1.length) * (r.2 : ℤ)
              else 0).sum)
        (encPair encIn (encList encUnary)) encIntBin :=
      ComputableInPolyTime.intBin_sum.comp hsummands
    have hcoeff : ComputableInPolyTime
        (fun q : γ × List ℕ => (mDen q.1 : ℤ) *
          (((subsetsUpTo d (N q.1)).zipIdx.map fun p =>
            (p.1, (((samples q.1).drop (p.2 * T q.1)).take (T q.1)).countP (fun b => b))).map
            fun r => if listSubsetBool r.1 q.2 then (-1 : ℤ) ^ (q.2.length - r.1.length) * (r.2 : ℤ)
              else 0).sum)
        (encPair encIn (encList encUnary)) encIntBin :=
      ComputableInPolyTime.intBin_mul'
        (ComputableInPolyTime.intBin_natCast.comp (hmDen.comp hx)) hcHat
    exact hSb.prod hcoeff
  have hgrid : ComputableInPolyTime (fun x => T x * mDen x) encIn encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.unary_to_binary.comp hT) hmDen
  have hthresh : ComputableInPolyTime (fun x => T x * mNum x) encIn encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.unary_to_binary.comp hT) hmNum
  exact encMLPTP_mk_polyTime hN hgrid hterms hthresh

/-! ### Deterministic Accuracy Bound for `buildMLPTP` -/

/-- Pack a matrix of sample bits `(Fin M × Fin T) → Bool` into the flat bitstring layout emitted
by `sparseProofSampler`. -/
@[expose] def packSampleBits {M T : ℕ} (bits : Fin M × Fin T → Bool) : List Bool :=
  (List.finRange M).flatMap fun i => (List.finRange T).map fun r => bits (i, r)

/-- Flat-list expansion of `packSampleBits`. -/
theorem packSampleBits_eq_flatMap {M T : ℕ} (bits : Fin M × Fin T → Bool) :
    packSampleBits bits =
      (List.finRange M).flatMap fun i => (List.finRange T).map fun r => bits (i, r) := rfl

/-- Extracting slice `i` of `packSampleBits bits` recovers row `i`. -/
private theorem slice_packSampleBits {M T : ℕ} (bits : Fin M × Fin T → Bool) (i : Fin M) :
    ((packSampleBits bits).drop (i.1 * T)).take T =
      (List.finRange T).map fun r => bits (i, r) := by
  dsimp only [packSampleBits]
  have hsplit : List.finRange M =
      (List.finRange M).take i.1 ++ i :: (List.finRange M).drop (i.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop i.1 (List.finRange M)]
    congr 1; rw [List.drop_eq_getElem_cons (by simp [i.2])]; simp
  have hpre_len : (((List.finRange M).take i.1).flatMap fun j =>
      (List.finRange T).map fun r => bits (j, r)).length = i.1 * T := by
    rw [List.length_flatMap]
    have hmap : (((List.finRange M).take i.1).map fun j =>
        ((List.finRange T).map fun r => bits (j, r)).length) =
        ((List.finRange M).take i.1).map fun _ => T := List.map_congr_left fun _ _ => by simp
    rw [hmap, List.map_const', List.sum_replicate, List.length_take, List.length_finRange,
      Nat.min_eq_left i.2.le, smul_eq_mul]
  have hrow_len : ((List.finRange T).map fun r => bits (i, r)).length = T := by simp
  rw [hsplit, List.flatMap_append, List.flatMap_cons, List.drop_append,
    hpre_len, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le hpre_len.le, List.nil_append,
    List.take_append_of_le_length hrow_len.symm.le, List.take_of_length_le hrow_len.le]

/-- Real-valued count of `true` entries in row `i` of `packSampleBits bits`. -/
private theorem countP_slice_packSampleBits {M T : ℕ} (bits : Fin M × Fin T → Bool) (i : Fin M) :
    ((((packSampleBits bits).drop (i.1 * T)).take T).countP (fun b => b) : ℝ) =
      ∑ r : Fin T, if bits (i, r) then (1 : ℝ) else 0 := by
  rw [slice_packSampleBits]
  have haux : ∀ (l : List (Fin T)),
      ((l.map fun r => bits (i, r)).countP (fun b => b) : ℝ) =
        (l.map fun r => if bits (i, r) then (1 : ℝ) else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.countP_cons, List.sum_cons]
      cases bits (i, a)
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
      · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]; rw [ih, add_comm]
  rw [haux]
  have hsum : ∀ (K : ℕ) (f : Fin K → ℝ), ((List.finRange K).map f).sum = ∑ j : Fin K, f j := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro f
      rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.map_map,
        Function.comp_def, ih]
  exact hsum T _

/-- **Uniform accuracy of `buildMLPTP`**: if every empirical mean `cnt_i / T` is within `ε₀` of
`V.acceptProb O (indicatorBits N Slist[i]) x`, then `buildMLPTP` approximates `V.acceptProb O y x`
within `M * 2 ^ d * ε₀` uniformly over all `y : Fin N → Bool`. -/
theorem abs_evalReal_buildMLPTP_sub_le {V : UniformDualOracleCircuit} {q : ℕ}
    (hq : V.ProofQueryBound (fun _ => q)) (O : Set (List Bool)) (N T mNum mDen : ℕ)
    (hT : 0 < T) (hmDen : 0 < mDen) (x : List Bool)
    (bits : Fin (subsetsUpTo (2 * q) N).length × Fin T → Bool) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hgood : ∀ i : Fin (subsetsUpTo (2 * q) N).length,
      |(∑ r : Fin T, if bits (i, r) then (1 : ℝ) else 0) / (T : ℝ) -
        V.acceptProb O (indicatorBits N ((subsetsUpTo (2 * q) N)[i.1]'i.2)) x| ≤ ε₀)
    (y : Fin N → Bool) :
    |(buildMLPTP (2 * q) N T mNum mDen (packSampleBits bits)).evalReal (List.ofFn y) -
      V.acceptProb O (List.ofFn y) x| ≤
      ((subsetsUpTo (2 * q) N).length : ℝ) * (2 : ℝ) ^ (2 * q) * ε₀ := by
  classical
  let d := 2 * q
  let Slist := subsetsUpTo d N
  let M := Slist.length
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hmDen_pos : (0 : ℝ) < mDen := Nat.cast_pos.mpr hmDen
  let pTrue (U : Finset (Fin N)) : ℝ :=
    V.acceptProb O (List.ofFn fun j => decide (j ∈ U)) x
  let pHat (U : Finset (Fin N)) : ℝ :=
    if hU : #U ≤ d then
      let s := finsetToSortedList U
      have hs : s ∈ Slist := finsetToSortedList_mem_subsetsUpTo hU
      let idx : Fin M := ⟨Slist.idxOf s, List.idxOf_lt_length_iff.mpr hs⟩
      (∑ r : Fin T, if bits (idx, r) then (1 : ℝ) else 0) / (T : ℝ)
    else 0
  have hp_close (U : Finset (Fin N)) (hU : #U ≤ d) : |pHat U - pTrue U| ≤ ε₀ := by
    dsimp only [pHat, pTrue]
    rw [dite_eq_left hU]
    set s := finsetToSortedList U
    have hs : s ∈ Slist := finsetToSortedList_mem_subsetsUpTo hU
    let idx : Fin M := ⟨Slist.idxOf s, List.idxOf_lt_length_iff.mpr hs⟩
    have hget : Slist[idx.1]'idx.2 = s := List.getElem_idxOf idx.2
    have hind : indicatorBits N (Slist[idx.1]'idx.2) = List.ofFn fun j => decide (j ∈ U) := by
      rw [hget]
      exact indicatorBits_eq_ofFn (mem_finsetToSortedList_fin U)
    have hg := hgood idx
    rw [← hind]
    exact hg
  let β := subsetMobius pTrue
  let βHat := subsetMobius pHat
  have hV_eq := (acceptProb_eq_multilinearEval V hq O N x).1 y
  have hcard_listToFinset : ∀ (L : List ℕ), L.Nodup → (∀ a ∈ L, a < N) →
      #(listToFinset N L) = L.length := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons a l ih =>
      intro hnd hlt
      obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
      have haN : a < N := hlt a (List.mem_cons_self ..)
      have hlt' : ∀ b ∈ l, b < N := fun b hb => hlt b (List.mem_cons_of_mem _ hb)
      have hins : listToFinset N (a :: l) = insert ⟨a, haN⟩ (listToFinset N l) := by
        ext j; simp [Fin.ext_iff]
      have hnm : (⟨a, haN⟩ : Fin N) ∉ listToFinset N l := by
        simp [han]
      rw [hins, Finset.card_insert_of_notMem hnm, ih hnd' hlt', List.length_cons]
  -- Relate `buildMLPTP.evalReal` to `multilinearEval d βHat y`.
  have heval_eq :
      (buildMLPTP d N T mNum mDen (packSampleBits bits)).evalReal (List.ofFn y) =
        multilinearEval d βHat y := by
    let counts := Slist.zipIdx.map fun p =>
      (p.1, (((packSampleBits bits).drop (p.2 * T)).take T).countP (fun b => b))
    have hcHat_eq (S : List ℕ) (hS : S ∈ Slist) :
        ((counts.map fun q =>
          if listSubsetBool q.1 S then (-1 : ℤ) ^ (S.length - q.1.length) * (q.2 : ℤ)
          else 0).sum : ℝ) / (T : ℝ) =
        βHat (listToFinset N S) := by
      have hzip_eq : Slist.zipIdx = (List.finRange M).map fun i => (Slist[i.1]'i.2, i.1) := by
        apply List.ext_getElem (by simp [M])
        intro i hi₁ hi₂
        have hi : i < M := by simpa [M] using hi₁
        simp [List.getElem_zipIdx]
      have hsum_fin : ∀ (K : ℕ) (f : Fin K → ℝ),
          ((List.finRange K).map f).sum = ∑ j : Fin K, f j := by
        intro K; induction K with
        | zero => intro _; simp
        | succ K ih =>
          intro f
          rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.map_map,
            Function.comp_def, ih]
      have hcast_sum : ((counts.map fun q =>
            if listSubsetBool q.1 S then (-1 : ℤ) ^ (S.length - q.1.length) * (q.2 : ℤ)
            else 0).sum : ℝ) =
          ∑ i : Fin M,
            if listSubsetBool (Slist[i.1]'i.2) S then
              (-1 : ℝ) ^ (S.length - (Slist[i.1]'i.2).length) *
                (∑ r : Fin T, if bits (i, r) then (1 : ℝ) else 0)
            else 0 := by
        dsimp only [counts]
        rw [hzip_eq, List.map_map, List.map_map, Int.cast_list_sum, List.map_map, ← hsum_fin]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply]
        split_ifs
        · push_cast [countP_slice_packSampleBits]
          rfl
        · simp
      rw [hcast_sum, Finset.sum_div]
      obtain ⟨hSlen, hSpw, hSlt⟩ := mem_subsetsUpTo_iff.mp hS
      let TS := listToFinset N S
      have hTS_card : #TS = S.length := hcard_listToFinset S (hSpw.imp ne_of_lt) hSlt
      have hβHat_eq : βHat TS = ∑ U ∈ TS.powerset, (-1 : ℝ) ^ (#TS - #U) * pHat U := by
        simp [βHat, subsetMobius, zsmul_eq_mul]
      simp_rw [ite_div, zero_div]
      rw [hβHat_eq, ← sum_filter]
      refine Finset.sum_bij (fun i _ => listToFinset N (Slist[i.1]'i.2)) ?_ ?_ ?_ ?_
      · intro i hi
        have hsub : ∀ a ∈ Slist[i.1]'i.2, a ∈ S :=
          (listSubsetBool_eq_true_iff _ _).mp (mem_filter.mp hi).2
        rw [Finset.mem_powerset]
        intro j hj
        simp only [TS, mem_listToFinset] at hj ⊢
        exact hsub j.1 hj
      · intro i₁ _ i₂ _ heq
        obtain ⟨_, hpw₁, hlt₁⟩ := mem_subsetsUpTo_iff.mp (List.getElem_mem i₁.2)
        obtain ⟨_, hpw₂, hlt₂⟩ := mem_subsetsUpTo_iff.mp (List.getElem_mem i₂.2)
        have hs_eq : Slist[i₁.1]'i₁.2 = Slist[i₂.1]'i₂.2 := by
          rw [← finsetToSortedList_listToFinset hpw₁ hlt₁,
            ← finsetToSortedList_listToFinset hpw₂ hlt₂, heq]
        exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_subsetsUpTo d N)).mp hs_eq)
      · intro U hU
        have hUsub : U ⊆ TS := Finset.mem_powerset.mp hU
        have hUcard : #U ≤ d := (Finset.card_le_card hUsub).trans (by omega)
        have hmem : finsetToSortedList U ∈ Slist := finsetToSortedList_mem_subsetsUpTo hUcard
        let idx : Fin M := ⟨Slist.idxOf (finsetToSortedList U), List.idxOf_lt_length_iff.mpr hmem⟩
        have hget : Slist[idx.1]'idx.2 = finsetToSortedList U := List.getElem_idxOf idx.2
        refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [listSubsetBool_eq_true_iff, hget]
          intro a ha
          obtain ⟨haN, haU⟩ := (mem_finsetToSortedList U a).mp ha
          have haTS := hUsub haU
          simpa [TS] using haTS
        · rw [hget, listToFinset_finsetToSortedList]
      · intro i _
        obtain ⟨hUlen, hUpw, hUlt⟩ := mem_subsetsUpTo_iff.mp (List.getElem_mem i.2)
        let U := listToFinset N (Slist[i.1]'i.2)
        have hU_sort : finsetToSortedList U = Slist[i.1]'i.2 :=
          finsetToSortedList_listToFinset hUpw hUlt
        have hU_card : #U = (Slist[i.1]'i.2).length :=
          hcard_listToFinset (Slist[i.1]'i.2) (hUpw.imp ne_of_lt) hUlt
        have hU_le : #U ≤ d := by omega
        have hidx_eq : Slist.idxOf (finsetToSortedList U) = i.1 := by
          rw [hU_sort, List.Nodup.idxOf_getElem (nodup_subsetsUpTo d N) i.1 i.2]
        have hpHat_eq : pHat U = (∑ r : Fin T, if bits (i, r) then (1 : ℝ) else 0) / (T : ℝ) := by
          dsimp only [pHat]
          rw [dite_eq_left hU_le]
          have hfin : (⟨Slist.idxOf (finsetToSortedList U),
              List.idxOf_lt_length_iff.mpr (finsetToSortedList_mem_subsetsUpTo hU_le)⟩ : Fin M) =
              i := Fin.ext hidx_eq
          rw [hfin]
        rw [hTS_card, hU_card, hpHat_eq, mul_div_assoc]
    -- Now evaluate `MLPTPInstance.evalReal` by summing over `Slist`.
    rw [MLPTPInstance.evalReal_eq_div, MLPTPInstance.evalNum_eq_sum]
    dsimp only [buildMLPTP]
    have hzip_eq : subsetsUpTo d N = (List.finRange M).map fun i => Slist[i.1]'i.2 := by
      apply List.ext_getElem (by simp [M, Slist])
      intro i hi₁ hi₂; simp [Slist]
    have hsum_fin : ∀ (K : ℕ) (f : Fin K → ℝ),
        ((List.finRange K).map f).sum = ∑ j : Fin K, f j := by
      intro K; induction K with
      | zero => intro _; simp
      | succ K ih =>
        intro f
        rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.map_map,
          Function.comp_def, ih]
    have hmap_Slist : ∀ f : List ℕ → ℝ,
        ((subsetsUpTo d N).map f).sum = ∑ j : Fin M, f (Slist[j.1]'j.2) := fun f => by
      rw [hzip_eq, List.map_map, hsum_fin]; rfl
    rw [List.map_map, Int.cast_list_sum, List.map_map, hmap_Slist,
      Nat.cast_mul, Finset.sum_div, multilinearEval_eq_sum]
    refine Finset.sum_bij (fun i _ => listToFinset N (Slist[i.1]'i.2)) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, card_listToFinset_le (List.getElem_mem i.2)⟩
    · intro i₁ _ i₂ _ heq
      obtain ⟨_, hpw₁, hlt₁⟩ := mem_subsetsUpTo_iff.mp (List.getElem_mem i₁.2)
      obtain ⟨_, hpw₂, hlt₂⟩ := mem_subsetsUpTo_iff.mp (List.getElem_mem i₂.2)
      have hs_eq : Slist[i₁.1]'i₁.2 = Slist[i₂.1]'i₂.2 := by
        rw [← finsetToSortedList_listToFinset hpw₁ hlt₁,
          ← finsetToSortedList_listToFinset hpw₂ hlt₂, heq]
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_subsetsUpTo d N)).mp hs_eq)
    · intro U hU
      have hmem : finsetToSortedList U ∈ Slist :=
        finsetToSortedList_mem_subsetsUpTo (Finset.mem_filter.mp hU).2
      let idx : Fin M := ⟨Slist.idxOf (finsetToSortedList U), List.idxOf_lt_length_iff.mpr hmem⟩
      refine ⟨idx, Finset.mem_univ _, ?_⟩
      rw [List.getElem_idxOf idx.2, listToFinset_finsetToSortedList]
    · intro i _
      obtain ⟨_, hpw, hlt⟩ := mem_subsetsUpTo_iff.mp (List.getElem_mem i.2)
      simp only [Function.comp_apply]
      have hall_iff : (Slist[i.1]'i.2).all (fun k => (List.ofFn y).getD k false) = true ↔
          ∀ j ∈ listToFinset N (Slist[i.1]'i.2), y j = true := by
        simp only [List.all_eq_true, mem_listToFinset]
        constructor
        · intro h j hj
          have h1 := h j.1 hj
          simpa [List.getD_eq_getElem?_getD, j.2] using h1
        · intro h k hk
          have hkN := hlt k hk
          simpa [List.getD_eq_getElem?_getD, hkN] using h ⟨k, hkN⟩ hk
      rw [monomial_apply]
      by_cases hall : (Slist[i.1]'i.2).all (fun k => (List.ofFn y).getD k false) = true
      · rw [ite_eq_left hall, ite_eq_left (hall_iff.mp hall), mul_one]
        rw [Int.cast_mul, Int.cast_natCast, mul_comm (T : ℝ) (mDen : ℝ),
          mul_div_mul_left _ _ hmDen_pos.ne']
        exact hcHat_eq (Slist[i.1]'i.2) (List.getElem_mem i.2)
      · rw [ite_eq_right hall, ite_eq_right (fun h => hall (hall_iff.mpr h))]
        simp
  rw [heval_eq, hV_eq, multilinearEval_eq_sum, multilinearEval_eq_sum, ← Finset.sum_sub_distrib]
  calc |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => #S ≤ d),
          (βHat S * monomial ℝ S y - β S * monomial ℝ S y)|
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => #S ≤ d),
          |βHat S * monomial ℝ S y - β S * monomial ℝ S y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin N) => #S ≤ d), (2 : ℝ) ^ d * ε₀ := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hScard : #S ≤ d := (Finset.mem_filter.mp hS).2
        rw [← sub_mul, abs_mul]
        have hmon : |monomial ℝ S y| ≤ 1 := by
          rw [monomial_apply]; split_ifs <;> norm_num
        have hcoef : |βHat S - β S| ≤ (2 : ℝ) ^ d * ε₀ := by
          have h1 : βHat S = ∑ U ∈ S.powerset, (-1 : ℝ) ^ (#S - #U) * pHat U := by
            simp [βHat, subsetMobius, zsmul_eq_mul]
          have h2 : β S = ∑ U ∈ S.powerset, (-1 : ℝ) ^ (#S - #U) * pTrue U := by
            simp [β, subsetMobius, zsmul_eq_mul]
          rw [h1, h2, ← Finset.sum_sub_distrib]
          calc |∑ U ∈ S.powerset, ((-1 : ℝ) ^ (#S - #U) * pHat U - (-1 : ℝ) ^ (#S - #U) * pTrue U)|
              ≤ ∑ U ∈ S.powerset, |(-1 : ℝ) ^ (#S - #U) * (pHat U - pTrue U)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                exact Finset.sum_congr rfl fun _ _ => by ring_nf
            _ ≤ ∑ _U ∈ S.powerset, ε₀ := by
                refine Finset.sum_le_sum fun U hU => ?_
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                exact hp_close U ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans hScard)
            _ = (2 : ℝ) ^ #S * ε₀ := by
                rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow,
                  Nat.cast_ofNat]
            _ ≤ (2 : ℝ) ^ d * ε₀ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hScard) hε₀
        calc |βHat S - β S| * |monomial ℝ S y| ≤ |βHat S - β S| * 1 :=
              mul_le_mul_of_nonneg_left hmon (abs_nonneg _)
          _ = |βHat S - β S| := mul_one _
          _ ≤ (2 : ℝ) ^ d * ε₀ := hcoef
    _ = (M : ℝ) * (2 : ℝ) ^ d * ε₀ := by
        rw [Finset.sum_const, card_filter_card_le_eq_monomialCount, ← length_subsetsUpTo d N,
          nsmul_eq_mul, mul_assoc]

/-! ### Hoeffding + Union Bound over `PMF.pi` -/

/-- Marginal projection of a product `PMF` over `Fin M × Fin T` onto row `i : Fin M`. -/
private theorem pi_map_row {M T : ℕ} (q : Fin M → PMF Bool) (i : Fin M) :
    (Cslib.Probability.PMF.pi fun p : Fin M × Fin T => q p.1).map
        (fun bits r => bits (i, r)) =
      Cslib.Probability.PMF.pi fun _ : Fin T => q i := by
  let nested : PMF (Fin M → Fin T → Bool) :=
    Cslib.Probability.PMF.pi fun j : Fin M => Cslib.Probability.PMF.pi fun _ : Fin T => q j
  have hfact : (Cslib.Probability.PMF.pi fun p : Fin M × Fin T => q p.1) =
      nested.map (fun g p => g p.1 p.2) := by
    refine PMF.ext fun bits => ?_
    rw [Cslib.Probability.PMF.pi_apply, PMF.map_apply,
      tsum_eq_single (fun j r => bits (j, r))]
    · rw [ite_eq_left rfl, Cslib.Probability.PMF.pi_apply]
      simp_rw [Cslib.Probability.PMF.pi_apply]
      exact Fintype.prod_prod_type _
    · intro g hg
      exact ite_eq_right fun heq => hg (by
        funext j r; exact (congrFun heq (j, r)).symm)
  rw [hfact, PMF.map_comp]
  exact Cslib.Probability.PMF.pi_map_eval _ i

/-- Union bound for a finite family of events under a `PMF`. -/
private theorem pmf_toOuterMeasure_iUnion_le {α ι : Type*} [Fintype ι] (μ : PMF α)
    (E : ι → Set α) :
    (μ.toOuterMeasure (⋃ i, E i)).toReal ≤ ∑ i : ι, (μ.toOuterMeasure (E i)).toReal := by
  have hle : μ.toOuterMeasure (⋃ i, E i) ≤ ∑ i : ι, μ.toOuterMeasure (E i) :=
    MeasureTheory.measure_iUnion_fintype_le μ.toOuterMeasure E
  have hfin : (∑ i : ι, μ.toOuterMeasure (E i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => pmf_toOuterMeasure_ne_top μ (E i)
  calc (μ.toOuterMeasure (⋃ i, E i)).toReal
      ≤ (∑ i : ι, μ.toOuterMeasure (E i)).toReal := ENNReal.toReal_mono hfin hle
    _ = ∑ i : ι, (μ.toOuterMeasure (E i)).toReal :=
        ENNReal.toReal_sum fun i _ => pmf_toOuterMeasure_ne_top μ (E i)

/-- Simultaneous Hoeffding + union bound over `M` independent rows of `T` Bernoulli draws. -/
theorem bernoulli_matrix_hoeffding_union {M T : ℕ} (hT : 0 < T) (pTrue : Fin M → ℝ)
    (hp0 : ∀ i, 0 ≤ pTrue i) (hp1 : ∀ i, pTrue i ≤ 1) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    let μ := Cslib.Probability.PMF.pi fun p : Fin M × Fin T =>
      bernoulliPMF (pTrue p.1) (hp0 p.1) (hp1 p.1)
    (μ.toOuterMeasure {bits | ∃ i : Fin M,
        ε₀ ≤ |(∑ r : Fin T, if bits (i, r) then (1 : ℝ) else 0) / (T : ℝ) - pTrue i|}).toReal ≤
      2 * (M : ℝ) * Real.exp (-2 * (T : ℝ) * ε₀ ^ 2) := by
  intro μ
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let E (i : Fin M) : Set (Fin M × Fin T → Bool) :=
    {bits | ε₀ ≤ |(∑ r : Fin T, if bits (i, r) then (1 : ℝ) else 0) / (T : ℝ) - pTrue i|}
  have hset : {bits | ∃ i : Fin M,
      ε₀ ≤ |(∑ r : Fin T, if bits (i, r) then (1 : ℝ) else 0) / (T : ℝ) - pTrue i|} =
      ⋃ i : Fin M, E i := by
    ext bits; simp [E]
  rw [hset]
  refine (pmf_toOuterMeasure_iUnion_le μ E).trans ?_
  calc ∑ i : Fin M, (μ.toOuterMeasure (E i)).toReal
      ≤ ∑ _i : Fin M, 2 * Real.exp (-2 * (T : ℝ) * ε₀ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        let q_i : PMF Bool := bernoulliPMF (pTrue i) (hp0 i) (hp1 i)
        have hproj : μ.toOuterMeasure (E i) =
            (Cslib.Probability.PMF.pi fun _ : Fin T => q_i).toOuterMeasure
              {v | (T : ℝ) * ε₀ ≤
                |(∑ r : Fin T, if v r then (1 : ℝ) else 0) -
                  ∑ _r : Fin T, ∑ b : Bool, (q_i b).toReal * if b then (1 : ℝ) else 0|} := by
          rw [← pi_map_row (fun j => bernoulliPMF (pTrue j) (hp0 j) (hp1 j)) i,
            PMF.toOuterMeasure_map_apply]
          congr 1; ext bits
          have hmean : (∑ _r : Fin T, ∑ b : Bool, (q_i b).toReal * if b then (1 : ℝ) else 0) =
              (T : ℝ) * pTrue i := by
            simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
              add_zero, q_i, bernoulliPMF_true, ENNReal.toReal_ofReal (hp0 i), Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hmean]
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
          have hmul : (∑ r : Fin T, if bits (i, r) then (1 : ℝ) else 0) - (T : ℝ) * pTrue i =
              (T : ℝ) *
                ((∑ r : Fin T, if bits (i, r) then (1 : ℝ) else 0) / (T : ℝ) - pTrue i) := by
            field_simp
          rw [hmul, abs_mul, abs_of_pos hT_pos]
          exact (mul_le_mul_iff_right₀ hT_pos).symm
        rw [hproj]
        have hhoef := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
          (fun _ : Fin T => q_i) (fun _ b => if b then (1 : ℝ) else 0)
          (fun _ b _ => by cases b <;> simp) hε₀
        simpa only [Fintype.card_fin] using hhoef
    _ = 2 * (M : ℝ) * Real.exp (-2 * (T : ℝ) * ε₀ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Elementary exponential tail dominance: if `r + M + 2 ≤ 2 * T * ε₀ ^ 2`, then
`2 * M * exp (-2 * T * ε₀ ^ 2) ≤ 2 ^ (-r)`. -/
theorem two_mul_exp_le_inv_two_pow (r M : ℕ) {x : ℝ} (hx : (r : ℝ) + M + 2 ≤ x) :
    2 * (M : ℝ) * Real.exp (-x) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2r : (2 : ℝ) ^ r ≤ Real.exp (r : ℝ) := by
    calc (2 : ℝ) ^ r ≤ (Real.exp 1) ^ r := pow_le_pow_left₀ (by norm_num) h2_le r
      _ = Real.exp ((r : ℝ) * 1) := (Real.exp_nat_mul 1 r).symm
      _ = Real.exp (r : ℝ) := by ring_nf
  have hM : (M : ℝ) ≤ Real.exp (M : ℝ) := by linarith [Real.add_one_le_exp (M : ℝ)]
  have h2 : (2 : ℝ) ≤ Real.exp (2 : ℝ) := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hprod : 2 * (M : ℝ) * (2 : ℝ) ^ r ≤ Real.exp x := by
    calc 2 * (M : ℝ) * (2 : ℝ) ^ r
        ≤ Real.exp 2 * Real.exp (M : ℝ) * Real.exp (r : ℝ) := by
          gcongr
      _ = Real.exp ((r : ℝ) + M + 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp x := Real.exp_le_exp.mpr hx
  rw [zpow_neg, zpow_natCast, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos x), inv_mul_eq_div,
    le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
  linarith

/-! ### Main Theorems: `thm:reduction`, `cor:containment_BQNP`, and `lem:contwithA` -/

/-- **`thm:reduction`** (`main.tex:584`, relativized to arbitrary `O`, preserving oracle-freeness):
for any constant `q`, polynomial proof length `p`, completeness/soundness parameters `c, s`
separated by `1 / (g n)` around a polynomial-time computable rational midpoint `mNum n / mDen n`,
and any unary polynomial-time exponent `r` (giving failure probability `δ n = 2 ^ (-r n)`), there
exists a proof-free uniform quantum sampler `F` (oracle-free if `V` is oracle-free) and a
polynomial-time deterministic post-processor `post : List Bool × List Bool → MLPTPInstance`
reducing `A` to the decision problem `MLPTP` of degree `≤ 2q` and polynomial bit-precision
`Nat.clog 2 (gridDenom + 1) = poly(|x|)` with success probability at least `1 - 2 ^ (-r |x|)`. -/
theorem thm_reduction {q : ℕ} {p : Polynomial ℕ} {c s : ℕ → ℝ} {O : Set (List Bool)}
    {A : PromiseProblem (List Bool)}
    {V : UniformDualOracleCircuit} (hVpq : V.ProofQueryBound (fun _ => q))
    (hVout : ∀ n, 0 < V.outLen n)
    (hyes : ∀ x ∈ A.yes, ∃ y : List Bool, y.length = p.eval x.length ∧
      c x.length ≤ V.acceptProb O y x)
    (hno : ∀ x ∈ A.no, ∀ y : List Bool, y.length = p.eval x.length →
      V.acceptProb O y x ≤ s x.length)
    {g mNum mDen r : ℕ → ℕ}
    (hg_pt : ComputableInPolyTime g encUnary encUnary) (hg_pos : ∀ n, 0 < g n)
    (hmNum_pt : ComputableInPolyTime mNum encUnary encNat)
    (hmDen_pt : ComputableInPolyTime mDen encUnary encNat) (hmDen_pos : ∀ n, 0 < mDen n)
    (hmid_lo : ∀ n, s n + 1 / (4 * (g n : ℝ)) ≤ (mNum n : ℝ) / (mDen n : ℝ))
    (hmid_hi : ∀ n, (mNum n : ℝ) / (mDen n : ℝ) ≤ c n - 1 / (4 * (g n : ℝ)))
    (hr_pt : ComputableInPolyTime r encUnary encUnary) :
    ∃ (F : UniformDualOracleCircuit) (post : List Bool × List Bool → MLPTPInstance)
      (C D : ℕ),
      F.IsProofFree ∧
      (V.IsOracleFree → F.IsOracleFree) ∧
      ComputableInPolyTime post (encPair encBits encBits) encMLPTP ∧
      (∀ x z, ∀ t ∈ (post (x, z)).terms, t.1.length ≤ 2 * q) ∧
      (∀ x z, 0 < (post (x, z)).gridDenom ∧
        Nat.clog 2 ((post (x, z)).gridDenom + 1) ≤ C * (x.length + 1) ^ D) ∧
      (∀ x ∈ A.yes, 1 - (2 : ℝ) ^ (-(r x.length : ℤ)) ≤
        (((F.outputDist O [] x).map fun z => post (x, z)).toOuterMeasure MLPTP).toReal) ∧
      (∀ x ∈ A.no, 1 - (2 : ℝ) ^ (-(r x.length : ℤ)) ≤
        (((F.outputDist O [] x).map fun z => post (x, z)).toOuterMeasure MLPTPᶜ).toReal) := by
  classical
  let d := 2 * q
  let N (n : ℕ) : ℕ := p.eval n
  have hN_pt : ComputableInPolyTime N encUnary encUnary := ComputableInPolyTime.unary_eval p
  let M (n : ℕ) : ℕ := (subsetsUpTo d (N n)).length
  have hM_pt : ComputableInPolyTime M encUnary encUnary :=
    (ComputableInPolyTime.length_list (encList encUnary)).comp
      ((computableInPolyTime_subsetsUpTo d).comp hN_pt)
  let T (n : ℕ) : ℕ := (r n + M n + 2) * (8 * M n * 2 ^ d * g n) ^ 2 + 1
  have hT_pt : ComputableInPolyTime T encUnary encUnary := by
    have h2d : ComputableInPolyTime (fun _ : ℕ => 2 ^ d) encUnary encUnary := .const (2 ^ d)
    have hfac : ComputableInPolyTime (fun n => 8 * M n * 2 ^ d * g n) encUnary encUnary :=
      ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' (.const 8) hM_pt) h2d) hg_pt
    have hsq : ComputableInPolyTime (fun n => (8 * M n * 2 ^ d * g n) ^ 2) encUnary encUnary :=
      (ComputableInPolyTime.unary_mul' hfac hfac).of_enc_eq fun n =>
        congrArg encUnary (by ring)
    have hlin : ComputableInPolyTime (fun n => r n + M n + 2) encUnary encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hr_pt hM_pt) (.const 2)
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hlin hsq) (.const 1)
  let F := sparseProofSampler V hVout d N hN_pt T hT_pt
  let post : List Bool × List Bool → MLPTPInstance := fun p =>
    buildMLPTP d (N p.1.length) (T p.1.length) (mNum p.1.length) (mDen p.1.length) p.2
  have hpost_pt : ComputableInPolyTime post (encPair encBits encBits) encMLPTP := by
    have hxlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst _ _)
    exact computableInPolyTime_buildMLPTP d (hN_pt.comp hxlen) (hT_pt.comp hxlen)
      (hmNum_pt.comp hxlen) (hmDen_pt.comp hxlen) (ComputableInPolyTime.snd _ _)
  -- Polynomial bit-length bound on `gridDenom = T n * mDen n`.
  have hgrid_pt : ComputableInPolyTime (fun n => T n * mDen n + 1) encUnary encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.unary_to_binary.comp hT_pt) hmDen_pt)
      (.const 1)
  obtain ⟨C, D, hgrid_bd⟩ := hgrid_pt.polyBounded_length.exists_le
  have hclog_bd (n : ℕ) : Nat.clog 2 (T n * mDen n + 1) ≤ C * (n + 1) ^ D + 1 := by
    have hlen := hgrid_bd n
    have henc_unary : (encUnary n).length = n := by simp [encUnary_apply]
    have hbits_len : (encNat (T n * mDen n + 1)).length = (T n * mDen n + 1).bits.length := by
      simp [encNat_apply]
    rw [henc_unary, hbits_len] at hlen
    have hlt_pow : T n * mDen n + 1 < 2 ^ (T n * mDen n + 1).bits.length := by
      rw [Nat.size_eq_bits_len]
      exact Nat.lt_size_self _
    have hclog_le : Nat.clog 2 (T n * mDen n + 1) ≤ (T n * mDen n + 1).bits.length :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr hlt_pow.le
    omega
  refine ⟨F, post, C + 1, D,
    isProofFree_sparseProofSampler V hVout d N hN_pt T hT_pt,
    fun hVo => isOracleFree_sparseProofSampler hVo hVout d N hN_pt T hT_pt,
    hpost_pt,
    fun x z => buildMLPTP_degree_le d _ _ _ _ z,
    fun x z => ⟨Nat.mul_pos (Nat.succ_pos _) (hmDen_pos x.length), by
      dsimp only [post, buildMLPTP]
      have h1 := hclog_bd x.length
      have hpow : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D _ (Nat.succ_pos _)
      have : (C + 1) * (x.length + 1) ^ D = C * (x.length + 1) ^ D + (x.length + 1) ^ D := by ring
      omega⟩,
    ?_, ?_⟩
  · -- Completeness: `x ∈ A.yes`.
    intro x hx
    set n := x.length
    set Slist := subsetsUpTo d (N n)
    have hM_pos : 0 < M n := by
      dsimp only [M]; rw [length_subsetsUpTo]; exact monomialCount_pos _ _
    have hT_pos : 0 < T n := Nat.succ_pos _
    have hg_pos_n : (0 : ℝ) < g n := Nat.cast_pos.mpr (hg_pos n)
    have hM_pos_r : (0 : ℝ) < M n := Nat.cast_pos.mpr hM_pos
    let ε₀ : ℝ := 1 / (8 * (M n : ℝ) * (2 : ℝ) ^ d * (g n : ℝ))
    have hε₀_pos : 0 < ε₀ := by positivity
    let pTrue (i : Fin (M n)) : ℝ :=
      V.acceptProb O (indicatorBits (N n) (Slist[i.1]'i.2)) x
    let μ := Cslib.Probability.PMF.pi fun p : Fin (M n) × Fin (T n) =>
      bernoulliPMF (pTrue p.1) (V.acceptProb_nonneg O _ x) (V.acceptProb_le_one O _ x)
    let Bad : Set (Fin (M n) × Fin (T n) → Bool) :=
      {bits | ∃ i : Fin (M n),
        ε₀ ≤ |(∑ r : Fin (T n), if bits (i, r) then (1 : ℝ) else 0) / (T n : ℝ) - pTrue i|}
    have hbad_le : (μ.toOuterMeasure Bad).toReal ≤ (2 : ℝ) ^ (-(r n : ℤ)) := by
      refine (bernoulli_matrix_hoeffding_union hT_pos pTrue
        (fun i => V.acceptProb_nonneg O _ x) (fun i => V.acceptProb_le_one O _ x)
        hε₀_pos.le).trans ?_
      rw [show -2 * (T n : ℝ) * ε₀ ^ 2 = -(2 * (T n : ℝ) * ε₀ ^ 2) by ring]
      refine two_mul_exp_le_inv_two_pow (r n) (M n) ?_
      have hTeq : ((r n + M n + 2 : ℕ) : ℝ) * (8 * (M n : ℝ) * (2 : ℝ) ^ d * (g n : ℝ)) ^ 2 ≤
          (T n : ℝ) := by
        dsimp only [T]
        push_cast
        linarith
      have hmul : 2 * (T n : ℝ) * ε₀ ^ 2 ≥ 2 * ((r n : ℝ) + M n + 2) := by
        dsimp only [ε₀]
        have hden_pos : 0 < (8 * (M n : ℝ) * (2 : ℝ) ^ d * (g n : ℝ)) ^ 2 := by positivity
        rw [div_pow, one_pow, mul_div_assoc', mul_one, ge_iff_le, le_div_iff₀ hden_pos]
        push_cast at hTeq
        linarith
      linarith
    have hsub : Badᶜ ⊆ (fun bits => post (x, packSampleBits bits)) ⁻¹' MLPTP := by
      intro bits hgood
      simp only [Set.mem_preimage, mem_MLPTP_iff]
      have hgood' : ∀ i : Fin (M n),
          |(∑ r : Fin (T n), if bits (i, r) then (1 : ℝ) else 0) / (T n : ℝ) - pTrue i| ≤ ε₀ := by
        intro i
        have hnot : ¬ ε₀ ≤
            |(∑ r : Fin (T n), if bits (i, r) then (1 : ℝ) else 0) / (T n : ℝ) - pTrue i| :=
          fun h => hgood ⟨i, h⟩
        linarith
      obtain ⟨y, hylen, hVacc⟩ := hyes x hx
      have hylen' : y.length = N n := by simpa [N, n] using hylen
      let yFn : Fin (N n) → Bool := fun i => y[i.1]'(by omega)
      have hy_eq : List.ofFn yFn = y :=
        List.ext_getElem (by simp [hylen']) fun i _ _ => by simp [yFn]
      have herr := abs_evalReal_buildMLPTP_sub_le hVpq O (N n) (T n) (mNum n) (mDen n)
        hT_pos (hmDen_pos n) x bits hε₀_pos.le hgood' yFn
      have herr_val : ((M n : ℝ) * (2 : ℝ) ^ d * ε₀) = 1 / (8 * (g n : ℝ)) := by
        dsimp only [ε₀]; field_simp
      rw [herr_val, hy_eq] at herr
      have hlo := (abs_le.mp herr).1
      have hthresh_eq : ((post (x, packSampleBits bits)).thresholdNum : ℝ) /
          ((post (x, packSampleBits bits)).gridDenom : ℝ) = (mNum n : ℝ) / (mDen n : ℝ) := by
        dsimp only [post, buildMLPTP]
        push_cast
        have hT_ne : (T n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT_pos).ne'
        exact mul_div_mul_left _ _ hT_ne
      refine ⟨Nat.mul_pos hT_pos (hmDen_pos n), y,
        by simpa [post, buildMLPTP, N, n] using hylen, ?_⟩
      rw [hthresh_eq]
      have hmid := hmid_hi n
      have h8 : 1 / (8 * (g n : ℝ)) ≤ 1 / (4 * (g n : ℝ)) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
      dsimp only [post]
      linarith
    have hFdist : (F.outputDist O [] x).map (fun z => post (x, z)) =
        μ.map (fun bits => post (x, packSampleBits bits)) := by
      dsimp only [F]
      rw [outputDist_sparseProofSampler, PMF.map_comp]
      rfl
    rw [hFdist, PMF.toOuterMeasure_map_apply]
    have hcompl := pmf_toOuterMeasure_compl_toReal μ Bad
    have hmono : (μ.toOuterMeasure Badᶜ).toReal ≤
        (μ.toOuterMeasure ((fun bits => post (x, packSampleBits bits)) ⁻¹' MLPTP)).toReal :=
      ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
    linarith
  · -- Soundness: `x ∈ A.no`.
    intro x hx
    set n := x.length
    set Slist := subsetsUpTo d (N n)
    have hM_pos : 0 < M n := by
      dsimp only [M]; rw [length_subsetsUpTo]; exact monomialCount_pos _ _
    have hT_pos : 0 < T n := Nat.succ_pos _
    have hg_pos_n : (0 : ℝ) < g n := Nat.cast_pos.mpr (hg_pos n)
    have hM_pos_r : (0 : ℝ) < M n := Nat.cast_pos.mpr hM_pos
    let ε₀ : ℝ := 1 / (8 * (M n : ℝ) * (2 : ℝ) ^ d * (g n : ℝ))
    have hε₀_pos : 0 < ε₀ := by positivity
    let pTrue (i : Fin (M n)) : ℝ :=
      V.acceptProb O (indicatorBits (N n) (Slist[i.1]'i.2)) x
    let μ := Cslib.Probability.PMF.pi fun p : Fin (M n) × Fin (T n) =>
      bernoulliPMF (pTrue p.1) (V.acceptProb_nonneg O _ x) (V.acceptProb_le_one O _ x)
    let Bad : Set (Fin (M n) × Fin (T n) → Bool) :=
      {bits | ∃ i : Fin (M n),
        ε₀ ≤ |(∑ r : Fin (T n), if bits (i, r) then (1 : ℝ) else 0) / (T n : ℝ) - pTrue i|}
    have hbad_le : (μ.toOuterMeasure Bad).toReal ≤ (2 : ℝ) ^ (-(r n : ℤ)) := by
      refine (bernoulli_matrix_hoeffding_union hT_pos pTrue
        (fun i => V.acceptProb_nonneg O _ x) (fun i => V.acceptProb_le_one O _ x)
        hε₀_pos.le).trans ?_
      rw [show -2 * (T n : ℝ) * ε₀ ^ 2 = -(2 * (T n : ℝ) * ε₀ ^ 2) by ring]
      refine two_mul_exp_le_inv_two_pow (r n) (M n) ?_
      have hTeq : ((r n + M n + 2 : ℕ) : ℝ) * (8 * (M n : ℝ) * (2 : ℝ) ^ d * (g n : ℝ)) ^ 2 ≤
          (T n : ℝ) := by
        dsimp only [T]
        push_cast
        linarith
      have hmul : 2 * (T n : ℝ) * ε₀ ^ 2 ≥ 2 * ((r n : ℝ) + M n + 2) := by
        dsimp only [ε₀]
        have hden_pos : 0 < (8 * (M n : ℝ) * (2 : ℝ) ^ d * (g n : ℝ)) ^ 2 := by positivity
        rw [div_pow, one_pow, mul_div_assoc', mul_one, ge_iff_le, le_div_iff₀ hden_pos]
        push_cast at hTeq
        linarith
      linarith
    have hsub : Badᶜ ⊆ (fun bits => post (x, packSampleBits bits)) ⁻¹' MLPTPᶜ := by
      intro bits hgood
      simp only [Set.mem_preimage, Set.mem_compl_iff, mem_MLPTP_iff, not_and, not_exists]
      intro _ y hylen hge
      have hgood' : ∀ i : Fin (M n),
          |(∑ r : Fin (T n), if bits (i, r) then (1 : ℝ) else 0) / (T n : ℝ) - pTrue i| ≤ ε₀ := by
        intro i
        have hnot : ¬ ε₀ ≤
            |(∑ r : Fin (T n), if bits (i, r) then (1 : ℝ) else 0) / (T n : ℝ) - pTrue i| :=
          fun h => hgood ⟨i, h⟩
        linarith
      have hylen' : y.length = N n := by simpa [post, buildMLPTP, N, n] using hylen
      let yFn : Fin (N n) → Bool := fun i => y[i.1]'(by omega)
      have hy_eq : List.ofFn yFn = y :=
        List.ext_getElem (by simp [hylen']) fun i _ _ => by simp [yFn]
      have herr := abs_evalReal_buildMLPTP_sub_le hVpq O (N n) (T n) (mNum n) (mDen n)
        hT_pos (hmDen_pos n) x bits hε₀_pos.le hgood' yFn
      have herr_val : ((M n : ℝ) * (2 : ℝ) ^ d * ε₀) = 1 / (8 * (g n : ℝ)) := by
        dsimp only [ε₀]; field_simp
      rw [herr_val, hy_eq] at herr
      have hhi := (abs_le.mp herr).2
      have hVacc := hno x hx y (by simpa [N, n] using hylen')
      have hthresh_eq : ((post (x, packSampleBits bits)).thresholdNum : ℝ) /
          ((post (x, packSampleBits bits)).gridDenom : ℝ) = (mNum n : ℝ) / (mDen n : ℝ) := by
        dsimp only [post, buildMLPTP]
        push_cast
        have hT_ne : (T n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT_pos).ne'
        exact mul_div_mul_left _ _ hT_ne
      rw [hthresh_eq] at hge
      have hmid := hmid_lo n
      have h8 : 1 / (8 * (g n : ℝ)) < 1 / (4 * (g n : ℝ)) := by
        rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
      dsimp only [post] at hge
      linarith
    have hFdist : (F.outputDist O [] x).map (fun z => post (x, z)) =
        μ.map (fun bits => post (x, packSampleBits bits)) := by
      dsimp only [F]
      rw [outputDist_sparseProofSampler, PMF.map_comp]
      rfl
    rw [hFdist, PMF.toOuterMeasure_map_apply]
    have hcompl := pmf_toOuterMeasure_compl_toReal μ Bad
    have hmono : (μ.toOuterMeasure Badᶜ).toReal ≤
        (μ.toOuterMeasure ((fun bits => post (x, packSampleBits bits)) ⁻¹' MLPTPᶜ)).toReal :=
      ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
    linarith

/-- Pullback of `MLPTP` under any polynomial-time function `post : List Bool → MLPTPInstance` lies
in `NP encBits`. -/
theorem preimage_MLPTP_mem_NP {post : List Bool → MLPTPInstance}
    (hpost : ComputableInPolyTime post encBits encMLPTP) :
    (post ⁻¹' MLPTP) ∈ NP encBits :=
  Cslib.Complexity.PolyTimeReducible.mem_NP ⟨post, hpost, fun _ => Iff.rfl⟩ mlptp_mem_NP

/-- **Relativized containment `QCPCP_{Q, c, s}[p, q]^O ⊆ (BQ · NP)^O`** for any constant `q` and
completeness/soundness parameters separated by `1 / poly(n)` around a polynomial-time rational
midpoint. -/
theorem QCPCPQWithOracle_subset_BQOpWithOracle_NP {q : ℕ} {p : Polynomial ℕ} {c s : ℕ → ℝ}
    {g mNum mDen : ℕ → ℕ}
    (hg_pt : ComputableInPolyTime g encUnary encUnary) (hg_pos : ∀ n, 0 < g n)
    (hmNum_pt : ComputableInPolyTime mNum encUnary encNat)
    (hmDen_pt : ComputableInPolyTime mDen encUnary encNat) (hmDen_pos : ∀ n, 0 < mDen n)
    (hmid_lo : ∀ n, s n + 1 / (4 * (g n : ℝ)) ≤ (mNum n : ℝ) / (mDen n : ℝ))
    (hmid_hi : ∀ n, (mNum n : ℝ) / (mDen n : ℝ) ≤ c n - 1 / (4 * (g n : ℝ)))
    (O : Set (List Bool)) :
    QCPCPQWithOracle (fun n => p.eval n) (fun _ => q) c s O ⊆
      BQOpWithOracle O (promiseClass (NP encBits)) := by
  rintro A ⟨V, hVpq, hVout, hyes, hno⟩
  obtain ⟨F, post, _, _, hFpf, _, hpost_pt, _, _, hFyes, hFno⟩ :=
    thm_reduction hVpq hVout hyes hno hg_pt hg_pos hmNum_pt hmDen_pt hmDen_pos
      hmid_lo hmid_hi (r := fun _ => 2) (.const 2)
  let postDec : List Bool → MLPTPInstance := fun w =>
    post ((Decoder.pair Decoder.bits Decoder.bits).decode w)
  have hpostDec_pt : ComputableInPolyTime postDec encBits encMLPTP :=
    hpost_pt.comp (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  let L : Set (List Bool) := postDec ⁻¹' MLPTP
  have hL_NP : L ∈ NP encBits := preimage_MLPTP_mem_NP hpostDec_pt
  refine ⟨PromiseProblem.ofSet L, ⟨L, hL_NP, subset_rfl, disjoint_compl_right⟩, F, hFpf,
    fun x hx => ?_, fun x hx => ?_⟩
  · have h23 : (2 / 3 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(2 : ℤ)) := by norm_num
    refine h23.trans ((hFyes x hx).trans_eq ?_)
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    congr 2; ext z
    change post (x, z) ∈ MLPTP ↔ post ((Decoder.pair Decoder.bits Decoder.bits).decode
      (encPair encBits encBits (x, z))) ∈ MLPTP
    rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  · have h23 : (2 / 3 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(2 : ℤ)) := by norm_num
    refine h23.trans ((hFno x hx).trans_eq ?_)
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    congr 2; ext z
    change post (x, z) ∉ MLPTP ↔ post ((Decoder.pair Decoder.bits Decoder.bits).decode
      (encPair encBits encBits (x, z))) ∉ MLPTP
    rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]

/-- **`cor:containment_BQNP`** (`main.tex:735`, general constant `s < c`):
for every constant `q` and constant completeness/soundness `s < c`,
`QCPCP_{Q, c, s}[q] ⊆ BQ · NP`. -/
theorem cor_containment_BQNP_of_lt (q : ℕ) {c s : ℝ} (hsc : s < c) :
    QCPCP_Q (fun _ => q) (fun _ => c) (fun _ => s) ⊆ BQOp (promiseClass (NP encBits)) := by
  obtain ⟨m, hsm, hmc⟩ := exists_rat_btwn hsc
  have hgap : 0 < min (c - m) (m - s) := lt_min (sub_pos.mpr hmc) (sub_pos.mpr hsm)
  obtain ⟨g₀, hg₀⟩ := exists_nat_gt (1 / (4 * min (c - m) (m - s)))
  have hg₀_pos : 0 < g₀ + 1 := Nat.succ_pos g₀
  by_cases hs0 : 0 ≤ s
  · have hm_nonneg : 0 ≤ (m : ℝ) := hs0.trans hsm.le
    have hm_num_nonneg : 0 ≤ m.num := Rat.num_nonneg.mpr (by exact_mod_cast hm_nonneg)
    let mNum := m.num.toNat
    let mDen := m.den
    have hm_eq : (mNum : ℝ) / (mDen : ℝ) = (m : ℝ) := by
      rw [Rat.cast_def]
      have : (mNum : ℤ) = m.num := Int.toNat_of_nonneg hm_num_nonneg
      rw [← this, Int.cast_natCast]
    have h4g : 1 / (4 * ((g₀ + 1 : ℕ) : ℝ)) ≤ min (c - m) (m - s) := by
      have h1 : (1 : ℝ) / (4 * min (c - m) (m - s)) < ((g₀ + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      rw [div_lt_iff₀ (by positivity)] at h1
      rw [div_le_iff₀ (by positivity)]
      linarith
    rintro A hA
    obtain ⟨_, ⟨p, rfl⟩, V, hVo, hVpq, hVout, hyes, hno⟩ := hA
    obtain ⟨F, post, _, _, hFpf, hFof, hpost_pt, _, _, hFyes, hFno⟩ :=
      thm_reduction (c := fun _ => c) (s := fun _ => s) hVpq hVout hyes hno
        (g := fun _ => g₀ + 1) (.const _) (fun _ => hg₀_pos)
        (mNum := fun _ => mNum) (.const _) (mDen := fun _ => mDen) (.const _)
        (fun _ => m.den_pos)
        (fun _ => by rw [hm_eq]; linarith [h4g.trans (min_le_right _ _)])
        (fun _ => by rw [hm_eq]; linarith [h4g.trans (min_le_left _ _)])
        (r := fun _ => 2) (.const 2)
    let postDec : List Bool → MLPTPInstance := fun w =>
      post ((Decoder.pair Decoder.bits Decoder.bits).decode w)
    let L : Set (List Bool) := postDec ⁻¹' MLPTP
    have hL_NP : L ∈ NP encBits := preimage_MLPTP_mem_NP
      (hpost_pt.comp (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime)
    refine ⟨PromiseProblem.ofSet L, ⟨L, hL_NP, subset_rfl, disjoint_compl_right⟩, F, hFof hVo,
      hFpf, fun x hx => ?_, fun x hx => ?_⟩
    · have h23 : (2 / 3 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(2 : ℤ)) := by norm_num
      refine h23.trans ((hFyes x hx).trans_eq ?_)
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
      congr 2; ext z
      change post (x, z) ∈ MLPTP ↔ post ((Decoder.pair Decoder.bits Decoder.bits).decode
        (encPair encBits encBits (x, z))) ∈ MLPTP
      rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    · have h23 : (2 / 3 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(2 : ℤ)) := by norm_num
      refine h23.trans ((hFno x hx).trans_eq ?_)
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
      congr 2; ext z
      change post (x, z) ∉ MLPTP ↔ post ((Decoder.pair Decoder.bits Decoder.bits).decode
        (encPair encBits encBits (x, z))) ∉ MLPTP
      rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  · -- Degenerate case `s < 0`: `A.no = ∅`, so `Set.univ ∈ NP` decides `A`.
    rintro A hA
    obtain ⟨_, ⟨p, rfl⟩, V, _, _, _, _, hno⟩ := hA
    have hno_empty : ∀ x ∈ A.no, False := fun x hx => by
      have := hno x hx (List.replicate (p.eval x.length) false) List.length_replicate
      linarith [V.acceptProb_nonneg ∅ (List.replicate (p.eval x.length) false) x]
    have huniv_NP : (Set.univ : Set (List Bool)) ∈ NP encBits :=
      ⟨0, fun _ => true, .const true, fun _ => ⟨fun _ => ⟨[], by simp, rfl⟩, fun _ => trivial⟩⟩
    obtain ⟨F, hFo, hFp, _, hFdist⟩ :=
      UniformDualOracleCircuit.exists_ofPolyTimeList (f := fun _ => []) (.const []) (.const 0)
        (fun _ => rfl)
    refine ⟨PromiseProblem.ofSet Set.univ, ⟨Set.univ, huniv_NP, subset_rfl, disjoint_compl_right⟩,
      F, hFo, hFp, fun x _ => ?_, fun x hx => (hno_empty x hx).elim⟩
    rw [hFdist, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
    norm_num

/-- **`cor:containment_BQNP`** (`main.tex:735`): `QCPCP_Q[q] ⊆ BQ · NP` for every constant `q`. -/
theorem cor_containment_BQNP (q : ℕ) :
    QCPCP_Q (fun _ => q) (fun _ => 2 / 3) (fun _ => 1 / 3) ⊆
      BQOp (promiseClass (NP encBits)) :=
  cor_containment_BQNP_of_lt q (by norm_num)

/-- **`lem:contwithA`** (`main.tex:852`): for every constant `q : ℕ` and every external oracle
`O : Set (List Bool)`,
`QCPCP[q]^O ⊆ QCPCP_Q[q]^O ⊆ (BQ · NP)^O ⊆ (BQ · NP^O)^O ⊆ BQP^{NP^O}`. -/
theorem lem_contwithA (q : ℕ) (O : Set (List Bool)) :
    QCPCP_O (fun _ => q) O ⊆ QCPCP_Q_O (fun _ => q) O ∧
    QCPCP_Q_O (fun _ => q) O ⊆ BQOpWithOracle O (promiseClass (NP encBits)) ∧
    BQOpWithOracle O (promiseClass (NP encBits)) ⊆
      BQOpWithOracle O (promiseClass (NPWithOracle O encBits)) ∧
    BQOpWithOracle O (promiseClass (NPWithOracle O encBits)) ⊆ BQPWithNPOracle O := by
  refine ⟨QCPCP_O_subset_QCPCP_Q_O (.const q) O, ?_, ?_,
    BQOpWithOracle_NP_subset_BQPWithNPOracle O⟩
  · rintro A hA
    obtain ⟨_, ⟨p, rfl⟩, hmem⟩ := hA
    exact QCPCPQWithOracle_subset_BQOpWithOracle_NP (q := q) (p := p)
      (g := fun _ => 2) (.const 2) (fun _ => by omega)
      (mNum := fun _ => 1) (.const 1)
      (mDen := fun _ => 2) (.const 2) (fun _ => by omega)
      (fun _ => by norm_num) (fun _ => by norm_num) O hmem
  · exact BQOpWithOracle_mono O fun B ⟨L, hL, h1, h2⟩ =>
      ⟨L, NP_subset_NPWithOracle O encBits hL, h1, h2⟩

end Papers.arxiv_2411_00946
