module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13324.Defs
public import Papers.arxiv_2402_13324.ShortPRSToPDOWFHelpers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2402_13324.Combinators
import Papers.arxiv_2402_13324.PDOWFLanguage

/-!
# Pseudodeterminism of the BS23 Short-PRS OWF (Theorem `thm:OWF`, Part 2)

Proves the pseudodeterminism property and inverse-polynomial error bound `μ(λ) = O(λ^{-c/12 + 1})`
for the candidate PD-OWF `bs23OWF` built in `ShortPRSToPDOWFHelpers.lean`.

## Main results

* `bs23_pseudodet`: establishes the `O(λ^{-c/12 + 1})` good-key density and `1 - negl(λ)`
  output concentration of `bs23OWF` via Haar single-coordinate anti-concentration and PRS
  indistinguishability.
-/

open Cslib Cslib.Crypto Cslib.Quantum Turing.MultiTapeTM MeasureTheory
open scoped NNReal ENNReal

public section

namespace Papers.arxiv_2402_13324

private def bs23CheckClear (n : ℕ → ℕ) (t : Polynomial ℕ) (u : List Bool) : List Bool :=
  let p := decBitsPairS.decode u
  let lam := p.1.length
  let rows := Cslib.BitString.listRows (t.eval lam) (n lam) p.2
  let targets := (Cslib.BitString.enumList (n lam)).take (bs23Len n lam)
  let M := t.eval lam
  let lsq := bs23Len n lam * bs23Len n lam
  [targets.all fun w =>
    let cnt := rows.count w
    decide (100 * bs23Dim n lam * lsq * cnt ≤ (70 * lsq - 2) * M) ||
      decide ((70 * lsq + 2) * M ≤ 100 * bs23Dim n lam * lsq * cnt)]

private theorem computableInPolyTime_bs23CheckClear {n : ℕ → ℕ} (t : Polynomial ℕ)
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n)) :
    ComputableInPolyTime (bs23CheckClear n t) encBits encBits := by
  have henum := computableInPolyTime_bs23Enum hn_poly hd_pb
  have hd_poly := computableInPolyTime_bs23Dim hn_poly hd_pb
  have hℓ_poly := computableInPolyTime_bs23Len hn_poly hd_pb
  have ht_poly : ComputableInPolyTime t.eval encUnary encUnary := ComputableInPolyTime.unary_eval t
  have hlam : ComputableInPolyTime (fun u : List Bool => (decBitsPairS.decode u).1.length)
      encBits encUnary := by fun_prop
  have hraw : ComputableInPolyTime (fun u : List Bool => (decBitsPairS.decode u).2)
      encBits encBits := by fun_prop
  have htarg : ComputableInPolyTime
      (fun u : List Bool =>
        (Cslib.BitString.enumList (n (decBitsPairS.decode u).1.length)).take
          (bs23Len n (decBitsPairS.decode u).1.length))
      encBits (encList encBits) :=
    ComputableInPolyTime.listTakeWithInput (henum.comp hlam) (hℓ_poly.comp hlam)
  have hbody : ComputableInPolyTime
      (fun q : List Bool × List Bool =>
        let lam := (decBitsPairS.decode q.1).1.length
        let rows := Cslib.BitString.listRows (t.eval lam) (n lam) (decBitsPairS.decode q.1).2
        let M := t.eval lam
        let lsq := bs23Len n lam * bs23Len n lam
        let cnt := rows.count q.2
        decide (100 * bs23Dim n lam * lsq * cnt ≤ (70 * lsq - 2) * M) ||
          decide ((70 * lsq + 2) * M ≤ 100 * bs23Dim n lam * lsq * cnt))
      (encPair encBits encBits) encBool := by
    have hqlam : ComputableInPolyTime
        (fun q : List Bool × List Bool => (decBitsPairS.decode q.1).1.length)
        (encPair encBits encBits) encUnary := hlam.comp (ComputableInPolyTime.fst _ _)
    have hqraw : ComputableInPolyTime
        (fun q : List Bool × List Bool => (decBitsPairS.decode q.1).2)
        (encPair encBits encBits) encBits := hraw.comp (ComputableInPolyTime.fst _ _)
    have hqt : ComputableInPolyTime
        (fun q : List Bool × List Bool => t.eval (decBitsPairS.decode q.1).1.length)
        (encPair encBits encBits) encUnary := ht_poly.comp hqlam
    have hqn : ComputableInPolyTime
        (fun q : List Bool × List Bool => n (decBitsPairS.decode q.1).1.length)
        (encPair encBits encBits) encUnary := hn_poly.comp hqlam
    have hqd : ComputableInPolyTime
        (fun q : List Bool × List Bool => bs23Dim n (decBitsPairS.decode q.1).1.length)
        (encPair encBits encBits) encUnary := hd_poly.comp hqlam
    have hqℓ : ComputableInPolyTime
        (fun q : List Bool × List Bool => bs23Len n (decBitsPairS.decode q.1).1.length)
        (encPair encBits encBits) encUnary := hℓ_poly.comp hqlam
    have hqrows : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          Cslib.BitString.listRows (t.eval (decBitsPairS.decode q.1).1.length)
            (n (decBitsPairS.decode q.1).1.length) (decBitsPairS.decode q.1).2)
        (encPair encBits encBits) (encList encBits) :=
      ComputableInPolyTime.bitsRowsWithInput hqt hqn hqraw
    have hqcnt : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          (Cslib.BitString.listRows (t.eval (decBitsPairS.decode q.1).1.length)
            (n (decBitsPairS.decode q.1).1.length) (decBitsPairS.decode q.1).2).count q.2)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.countWithInput hqrows (ComputableInPolyTime.snd _ _)
    have h1 : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          100 * bs23Dim n (decBitsPairS.decode q.1).1.length *
            (bs23Len n (decBitsPairS.decode q.1).1.length *
              bs23Len n (decBitsPairS.decode q.1).1.length) *
            (Cslib.BitString.listRows (t.eval (decBitsPairS.decode q.1).1.length)
              (n (decBitsPairS.decode q.1).1.length) (decBitsPairS.decode q.1).2).count q.2)
        (encPair encBits encBits) encUnary := by fun_prop
    have h2 : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          (70 * (bs23Len n (decBitsPairS.decode q.1).1.length *
            bs23Len n (decBitsPairS.decode q.1).1.length) - 2) *
            t.eval (decBitsPairS.decode q.1).1.length)
        (encPair encBits encBits) encUnary := by fun_prop
    have h3 : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          (70 * (bs23Len n (decBitsPairS.decode q.1).1.length *
            bs23Len n (decBitsPairS.decode q.1).1.length) + 2) *
            t.eval (decBitsPairS.decode q.1).1.length)
        (encPair encBits encBits) encUnary := by fun_prop
    exact ComputableInPolyTime.decide_or
      (ComputableInPolyTime.unary_le.comp (h1.prod h2))
      (ComputableInPolyTime.unary_le.comp (h3.prod h1))
  have hall := ComputableInPolyTime.allWithInput
    (test := fun u w =>
      let lam := (decBitsPairS.decode u).1.length
      let rows := Cslib.BitString.listRows (t.eval lam) (n lam) (decBitsPairS.decode u).2
      let M := t.eval lam
      let lsq := bs23Len n lam * bs23Len n lam
      let cnt := rows.count w
      decide (100 * bs23Dim n lam * lsq * cnt ≤ (70 * lsq - 2) * M) ||
        decide ((70 * lsq + 2) * M ≤ 100 * bs23Dim n lam * lsq * cnt))
    htarg hbody
  exact (ComputableInPolyTime.of_finite fun b : Bool => [b]).comp hall

private def bs23PDChecker (n : ℕ → ℕ) (t : Polynomial ℕ)
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n)) : QPTAlgorithm :=
  measureInputThenRun (fun lam => t.eval lam * n lam)
    (by
      have ht_poly : ComputableInPolyTime t.eval encUnary encUnary :=
        ComputableInPolyTime.unary_eval t
      fun_prop)
    (classicalZeroStepQPT (bs23CheckClear n t)
      (computableInPolyTime_bs23CheckClear t hn_poly hd_pb))

private theorem bs23PDChecker_qWidth (n : ℕ → ℕ) (t : Polynomial ℕ)
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n)) (lam : ℕ) :
    (bs23PDChecker n t hn_poly hd_pb).qWidth (encUnary lam).length = t.eval lam * n lam := by
  simp [bs23PDChecker, measureInputThenRun_qWidth]

private def bs23ClearPred (n : ℕ → ℕ) (t : Polynomial ℕ) (lam : ℕ)
    (zs : Fin (t.eval lam) → Fin (n lam) → Bool) : Prop :=
  ∀ j : Fin (bs23Len n lam),
    let cnt := (Finset.univ.filter fun r : Fin (t.eval lam) => zs r = bs23Idx n lam j).card
    100 * bs23Dim n lam * (bs23Len n lam * bs23Len n lam) * cnt ≤
        (70 * (bs23Len n lam * bs23Len n lam) - 2) * t.eval lam ∨
      (70 * (bs23Len n lam * bs23Len n lam) + 2) * t.eval lam ≤
        100 * bs23Dim n lam * (bs23Len n lam * bs23Len n lam) * cnt

private instance instDecidableBs23ClearPred (n : ℕ → ℕ) (t : Polynomial ℕ) (lam : ℕ)
    (zs : Fin (t.eval lam) → Fin (n lam) → Bool) : Decidable (bs23ClearPred n t lam zs) := by
  unfold bs23ClearPred
  infer_instance

private theorem listOfFn_comp_finCast {a b : ℕ} (h : a = b) (f : Fin b → Bool) :
    List.ofFn (f ∘ Fin.cast h) = List.ofFn f := by
  subst h; rfl

private theorem bs23PDChecker_acceptProb (n : ℕ → ℕ) (t : Polynomial ℕ)
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n))
    (O : QuantumOracle) (lam : ℕ) (ν : Qubits (n lam)) :
    (bs23PDChecker n t hn_poly hd_pb).acceptProb O (encUnary lam)
        (castQubits (bs23PDChecker_qWidth n t hn_poly hd_pb lam).symm
          (stateTensorPow (t.eval lam) ν)) =
      ∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
        if bs23ClearPred n t lam zs then ∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2 else 0 := by
  have hqM : (measureInputThenRun (fun k => t.eval k * n k)
      (by
        have ht_poly : ComputableInPolyTime t.eval encUnary encUnary :=
          ComputableInPolyTime.unary_eval t
        fun_prop)
      (classicalZeroStepQPT (bs23CheckClear n t)
        (computableInPolyTime_bs23CheckClear t hn_poly hd_pb))).qWidth (encUnary lam).length =
      t.eval lam * n lam := by
    simp [measureInputThenRun_qWidth]
  change (measureInputThenRun (fun k => t.eval k * n k) _ _).acceptProb O (encUnary lam)
      (castQubits hqM.symm (stateTensorPow (t.eval lam) ν)) = _
  rw [acceptProb_measureInputThenRun_tensorPow (fun k => t.eval k * n k) _ _ O
    (encUnary lam) hqM ν]
  refine Finset.sum_congr rfl fun zs _ => ?_
  rw [classicalAcceptProb_classicalZeroStepQPT, listOfFn_comp_finCast]
  have hlen1 : (encUnary lam).length = lam := List.length_replicate
  have hdec : decBitsPairS.decode
      (encPair encBits encBits
        (encUnary lam, List.ofFn ((blockSplitEquiv (t.eval lam) (n lam)).symm zs))) =
      (encUnary lam, List.ofFn ((blockSplitEquiv (t.eval lam) (n lam)).symm zs)) :=
    decBitsPairS.decode_enc _
  have hrows : Cslib.BitString.listRows (t.eval lam) (n lam)
      (List.ofFn ((blockSplitEquiv (t.eval lam) (n lam)).symm zs)) =
      List.ofFn fun r : Fin (t.eval lam) => List.ofFn (zs r) :=
    listRows_blockSplitEquiv_symm zs
  have hcond : ((bs23CheckClear n t (encPair encBits encBits
        (encUnary lam, List.ofFn ((blockSplitEquiv (t.eval lam) (n lam)).symm zs)))).headD
          false = true) ↔ bs23ClearPred n t lam zs := by
    dsimp only [bs23CheckClear]
    rw [hdec]
    dsimp only
    rw [hlen1, hrows, take_enumList_eq_bs23Idx]
    simp only [List.headD_cons, List.all_eq_true, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, listCount_ofFn_ofFn, Bool.or_eq_true, decide_eq_true_eq,
      bs23ClearPred]
  by_cases hC : bs23ClearPred n t lam zs
  · rw [ite_eq_left (hcond.mpr hC), ite_eq_left hC, mul_one]
  · have hf : ¬ ((bs23CheckClear n t (encPair encBits encBits (encUnary lam,
        List.ofFn ((blockSplitEquiv (t.eval lam) (n lam)).symm zs)))).headD false = true) :=
      fun h => hC (hcond.mp h)
    rw [ite_eq_right hf, ite_eq_right hC, mul_zero]

private theorem bs23_clear_ineq_lo {d ℓ M cnt : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ)
    (h1 : 100 * d * (ℓ * ℓ) * cnt ≤ (70 * (ℓ * ℓ) - 2) * M) :
    (cnt : ℝ) ≤ (M : ℝ) * (7 / (10 * (d : ℝ)) - 2 * (1 / (100 * (d : ℝ) * (ℓ : ℝ) ^ 2))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h70 : 2 ≤ 70 * (ℓ * ℓ) := by nlinarith
  have hcast : ((100 * d * (ℓ * ℓ) * cnt : ℕ) : ℝ) ≤ (((70 * (ℓ * ℓ) - 2) * M : ℕ) : ℝ) := by
    exact_mod_cast h1
  have hcast_rhs : (((70 * (ℓ * ℓ) - 2) * M : ℕ) : ℝ) =
      (70 * ((ℓ : ℝ) * (ℓ : ℝ)) - 2) * (M : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub h70]
    push_cast
    rfl
  rw [hcast_rhs] at hcast
  push_cast at hcast
  have hscale : (70 * ((ℓ : ℝ) * (ℓ : ℝ)) - 2) * (M : ℝ) =
      (100 * (d : ℝ) * (ℓ : ℝ) ^ 2) *
        ((M : ℝ) * (7 / (10 * (d : ℝ)) - 2 * (1 / (100 * (d : ℝ) * (ℓ : ℝ) ^ 2)))) := by
    field_simp [hdR.ne', hℓR.ne']; ring
  have hposK : (0 : ℝ) < 100 * (d : ℝ) * (ℓ : ℝ) ^ 2 := by positivity
  nlinarith

private theorem bs23_clear_ineq_hi {d ℓ M cnt : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ)
    (h2 : (70 * (ℓ * ℓ) + 2) * M ≤ 100 * d * (ℓ * ℓ) * cnt) :
    (M : ℝ) * (7 / (10 * (d : ℝ)) + 2 * (1 / (100 * (d : ℝ) * (ℓ : ℝ) ^ 2))) ≤ (cnt : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hcast : (((70 * (ℓ * ℓ) + 2) * M : ℕ) : ℝ) ≤ ((100 * d * (ℓ * ℓ) * cnt : ℕ) : ℝ) := by
    exact_mod_cast h2
  push_cast at hcast
  have hscale : (70 * ((ℓ : ℝ) * (ℓ : ℝ)) + 2) * (M : ℝ) =
      (100 * (d : ℝ) * (ℓ : ℝ) ^ 2) *
        ((M : ℝ) * (7 / (10 * (d : ℝ)) + 2 * (1 / (100 * (d : ℝ) * (ℓ : ℝ) ^ 2)))) := by
    field_simp [hdR.ne', hℓR.ne']; ring
  have hposK : (0 : ℝ) < 100 * (d : ℝ) * (ℓ : ℝ) ^ 2 := by positivity
  nlinarith

private theorem bs23_not_clear_ineqs {d ℓ M cnt : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ)
    (hlo : (70 * (ℓ * ℓ) - 2) * M < 100 * d * (ℓ * ℓ) * cnt)
    (hhi : 100 * d * (ℓ * ℓ) * cnt < (70 * (ℓ * ℓ) + 2) * M) :
    (M : ℝ) * (7 / (10 * (d : ℝ)) - 2 * (1 / (100 * (d : ℝ) * (ℓ : ℝ) ^ 2))) < (cnt : ℝ) ∧
    (cnt : ℝ) < (M : ℝ) * (7 / (10 * (d : ℝ)) + 2 * (1 / (100 * (d : ℝ) * (ℓ : ℝ) ^ 2))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h70 : 2 ≤ 70 * (ℓ * ℓ) := by nlinarith
  have hcast1 : (((70 * (ℓ * ℓ) - 2) * M : ℕ) : ℝ) < ((100 * d * (ℓ * ℓ) * cnt : ℕ) : ℝ) := by
    exact_mod_cast hlo
  rw [Nat.cast_mul, Nat.cast_sub h70] at hcast1
  push_cast at hcast1
  have hcast2 : ((100 * d * (ℓ * ℓ) * cnt : ℕ) : ℝ) < (((70 * (ℓ * ℓ) + 2) * M : ℕ) : ℝ) := by
    exact_mod_cast hhi
  push_cast at hcast2
  have hscale1 : (70 * ((ℓ : ℝ) * (ℓ : ℝ)) - 2) * (M : ℝ) =
      (100 * (d : ℝ) * (ℓ : ℝ) ^ 2) *
        ((M : ℝ) * (7 / (10 * (d : ℝ)) - 2 * (1 / (100 * (d : ℝ) * (ℓ : ℝ) ^ 2)))) := by
    field_simp [hdR.ne', hℓR.ne']; ring
  have hscale2 : (70 * ((ℓ : ℝ) * (ℓ : ℝ)) + 2) * (M : ℝ) =
      (100 * (d : ℝ) * (ℓ : ℝ) ^ 2) *
        ((M : ℝ) * (7 / (10 * (d : ℝ)) + 2 * (1 / (100 * (d : ℝ) * (ℓ : ℝ) ^ 2)))) := by
    field_simp [hdR.ne', hℓR.ne']; ring
  have hposK : (0 : ℝ) < 100 * (d : ℝ) * (ℓ : ℝ) ^ 2 := by positivity
  constructor <;> nlinarith

/-- **Pseudodeterminism of `bs23OWF`**: given a `(c log λ)`-short PRS `φ` (`c > 12`) cleanly
sampled by `S`, there exists `μ(λ) = O(λ^{-c/12 + 1})` such that `bs23OWF` concentrates with
probability `1 - negl(λ)` on a good key set `K_λ ⊆ {0,1}^{ℓ(λ)}` of density `≥ 1 - μ(λ)`. -/
theorem bs23_pseudodet (O : QuantumOracle) {c : ℝ} (hc : 12 < c)
    {n : ℕ → ℕ} {φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (n lam)}
    (hn_log : IsLogOutput c n) (hPRS : IsPRS O n φ)
    (hφ_norm : ∀ lam k, ‖φ lam k‖ = 1)
    {S : QPTAlgorithm}
    (hS : ∀ (lam : ℕ) (k : Fin lam → Bool) (g : List Bool → ENNReal),
      ∑' y, S.classicalOutputPMF O (List.ofFn k) y * g y =
        ∑ z : Fin (n lam) → Bool, ENNReal.ofReal (‖(φ lam k).ofLp z‖ ^ 2) * g (List.ofFn z))
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    {Cpow Kdeg : ℕ} {t : Polynomial ℕ}
    (hd_le_poly : ∀ lam, bs23Dim n lam ≤ Cpow * (lam + 1) ^ Kdeg)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n))
    (ht_mono : Monotone t.eval)
    (ht_ge : ∀ lam, 10000 * (lam + 1) * (bs23Dim n lam) ^ 2 * (bs23Len n lam) ^ 4 ≤ t.eval lam)
    (hℓ_asymp : ∀ᶠ lam : ℕ in Filter.atTop,
      (lam : ℝ) ^ (c / 6) / 2 ≤ (bs23Len n lam : ℝ) ∧
        (bs23Len n lam : ℝ) ≤ (lam : ℝ) ^ (c / 6)) :
    ∃ μ : ℕ → ℝ,
      (∃ C > (0 : ℝ), ∀ᶠ lam : ℕ in Filter.atTop,
        0 ≤ μ lam ∧ μ lam ≤ C * (lam : ℝ) ^ (-(c / 12 - 1))) ∧
      (∃ ε : ℕ → ℝ≥0, Negligible ε ∧
        ∀ lam, ∃ K : Finset (Fin (bs23Len n lam) → Bool),
          (1 - μ lam) * (2 : ℝ) ^ (bs23Len n lam) ≤ (K.card : ℝ) ∧
          ∀ x ∈ K, ∃ y : Fin (bs23Len n lam) → Bool,
            1 - (ε lam : ℝ) ≤
              owfOutputProb O (bs23OWF n t S hn_poly hd_pb) lam (List.ofFn x) (List.ofFn y)) := by
  let d := bs23Dim n
  let ℓ := bs23Len n
  let idx := bs23Idx n
  let F := bs23OWF n t S hn_poly hd_pb
  let D_pd := bs23PDChecker n t hn_poly hd_pb
  let hq_pd := bs23PDChecker_qWidth n t hn_poly hd_pb
  have hd_pos : ∀ lam, 1 ≤ d lam := one_le_bs23Dim n
  have hℓ_pos : ∀ lam, 1 ≤ ℓ lam := one_le_bs23Len n
  have hℓ_le_d : ∀ lam, ℓ lam ≤ d lam := bs23Len_le_bs23Dim n
  let δ : ℕ → ℝ := fun lam => 1 / (100 * (d lam : ℝ) * (ℓ lam : ℝ) ^ 2)
  let τ : ℕ → ℝ := fun lam => 7 / (10 * (d lam : ℝ))
  have hδ_pos : ∀ lam, 0 < δ lam := fun lam => by
    have : (0 : ℝ) < d lam := by exact_mod_cast hd_pos lam
    have : (0 : ℝ) < ℓ lam := by exact_mod_cast hℓ_pos lam
    dsimp only [δ]; positivity
  have hhoeff_exp : ∀ lam : ℕ,
      Real.exp (-2 * ((t.eval lam : ℕ) : ℝ) * (δ lam) ^ 2) ≤
        Real.exp (-2 * (lam + 1 : ℝ)) := fun lam => by
    apply Real.exp_le_exp.mpr
    have hdR : (0 : ℝ) < d lam := by exact_mod_cast hd_pos lam
    have hℓR : (0 : ℝ) < ℓ lam := by exact_mod_cast hℓ_pos lam
    have htR : 10000 * ((lam : ℝ) + 1) * (d lam : ℝ) ^ 2 * (ℓ lam : ℝ) ^ 4 ≤
        ((t.eval lam : ℕ) : ℝ) := by
      exact_mod_cast ht_ge lam
    have hsimp : -2 * ((t.eval lam : ℕ) : ℝ) * (δ lam) ^ 2 =
        -2 * ((t.eval lam : ℕ) : ℝ) / (10000 * (d lam : ℝ) ^ 2 * (ℓ lam : ℝ) ^ 4) := by
      dsimp only [δ]; field_simp [hdR.ne', hℓR.ne']; ring
    rw [hsimp, div_le_iff₀ (by positivity : (0 : ℝ) < 10000 * (d lam : ℝ) ^ 2 * (ℓ lam : ℝ) ^ 4)]
    linarith
  let badEvent (lam : ℕ) (ν : Qubits (n lam)) (j : Fin (ℓ lam))
      (zs : Fin (t.eval lam) → Fin (n lam) → Bool) : Prop :=
    ((t.eval lam : ℕ) : ℝ) * (‖ν.ofLp (idx lam j)‖ ^ 2 + δ lam) ≤
        ((Finset.univ.filter fun r : Fin (t.eval lam) => zs r = idx lam j).card : ℝ) ∨
      ((Finset.univ.filter fun r : Fin (t.eval lam) => zs r = idx lam j).card : ℝ) ≤
        ((t.eval lam : ℕ) : ℝ) * (‖ν.ofLp (idx lam j)‖ ^ 2 - δ lam)
  let badWeight (lam : ℕ) (ν : Qubits (n lam)) (j : Fin (ℓ lam))
      (zs : Fin (t.eval lam) → Fin (n lam) → Bool) : ℝ :=
    if badEvent lam ν j zs then ∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2 else 0
  have hbadWeight_nonneg : ∀ lam ν j zs, 0 ≤ badWeight lam ν j zs := fun lam ν j zs => by
    dsimp only [badWeight]
    split_ifs
    · exact Finset.prod_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  have hcoord_conc : ∀ (lam : ℕ) {ν : Qubits (n lam)}, ‖ν‖ = 1 →
      ∀ j : Fin (ℓ lam),
        (∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool, badWeight lam ν j zs) ≤
        2 * Real.exp (-2 * (lam + 1 : ℝ)) := fun lam {ν} hν j =>
    (tensorPow_coord_hoeffding_le hν (idx lam j) (hδ_pos lam).le).trans (by
      linarith [hhoeff_exp lam])
  -- Lower bound on `prsIdealProb O n t D_pd hq_pd lam` for `2 ≤ d lam`.
  have hD_pd_ideal : ∀ lam : ℕ, 2 ≤ d lam →
      1 - 1 / (4 * (ℓ lam : ℝ)) - 2 * (ℓ lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ)) ≤
        prsIdealProb O n t D_pd hq_pd lam := fun lam hd2 => by
    let BadZone : Set (Qubits (n lam)) :=
      {ν | ∃ j : Fin (ℓ lam),
        τ lam - 3 * δ lam ≤ ‖ν.ofLp (idx lam j)‖ ^ 2 ∧
          ‖ν.ofLp (idx lam j)‖ ^ 2 ≤ τ lam + 3 * δ lam}
    have hcoord_meas : ∀ j : Fin (ℓ lam),
        Measurable fun ν : Qubits (n lam) => ‖ν.ofLp (idx lam j)‖ ^ 2 := fun j =>
      (((continuous_apply (idx lam j)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin (n lam) → Bool => ℂ))).norm.pow 2).measurable
    have hBad_eq : BadZone = ⋃ j : Fin (ℓ lam),
        {ν | τ lam - 3 * δ lam ≤ ‖ν.ofLp (idx lam j)‖ ^ 2 ∧
          ‖ν.ofLp (idx lam j)‖ ^ 2 ≤ τ lam + 3 * δ lam} := by
      ext ν; simp [BadZone]
    have hBad_meas : MeasurableSet BadZone := by
      rw [hBad_eq]
      exact MeasurableSet.iUnion fun j =>
        (measurableSet_le measurable_const (hcoord_meas j)).inter
          (measurableSet_le (hcoord_meas j) measurable_const)
    have hBad_prob : (haarStateMeasure (n lam)).real BadZone ≤ 1 / (4 * (ℓ lam : ℝ)) := by
      have hdR : (0 : ℝ) < d lam := by exact_mod_cast hd_pos lam
      have hd2R : (2 : ℝ) ≤ d lam := by exact_mod_cast hd2
      have hℓR : (1 : ℝ) ≤ ℓ lam := by exact_mod_cast hℓ_pos lam
      have h3d : 3 * δ lam ≤ 3 / (100 * (d lam : ℝ)) := by
        dsimp only [δ]
        rw [mul_one_div]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith [sq_nonneg ((ℓ lam : ℝ) - 1)]
      have ha : 0 ≤ τ lam - 3 * δ lam := by
        dsimp only [τ]
        have h2 : 3 / (100 * (d lam : ℝ)) ≤ 7 / (10 * (d lam : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith
      have hab : τ lam - 3 * δ lam ≤ τ lam + 3 * δ lam := by linarith [hδ_pos lam]
      have hb : τ lam + 3 * δ lam ≤ 1 / 2 := by
        dsimp only [τ]
        have h2 : 7 / (10 * (d lam : ℝ)) + 3 / (100 * (d lam : ℝ)) = 73 / (100 * (d lam : ℝ)) := by
          field_simp [hdR.ne']; ring
        have h3 : 73 / (100 * (d lam : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      calc (haarStateMeasure (n lam)).real BadZone
          ≤ ∑ j : Fin (ℓ lam),
              (haarStateMeasure (n lam)).real
                {ν | τ lam - 3 * δ lam ≤ ‖ν.ofLp (idx lam j)‖ ^ 2 ∧
                  ‖ν.ofLp (idx lam j)‖ ^ 2 ≤ τ lam + 3 * δ lam} := by
            rw [hBad_eq]; exact measureReal_iUnion_fintype_le _
        _ ≤ ∑ _j : Fin (ℓ lam),
              4 * ((2 : ℝ) ^ n lam) * ((τ lam + 3 * δ lam) - (τ lam - 3 * δ lam)) :=
            Finset.sum_le_sum fun j _ => haar_coord_interval_prob_le (idx lam j) ha hab hb
        _ = (ℓ lam : ℝ) * (4 * (d lam : ℝ) * (6 * δ lam)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [d]; rw [bs23Dim_eq]; push_cast; ring
        _ = 24 / (100 * (ℓ lam : ℝ)) := by
            dsimp only [δ]; field_simp [hdR.ne', (show (0 : ℝ) < ℓ lam by linarith).ne']; ring
        _ ≤ 1 / (4 * (ℓ lam : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hgood_ν : ∀ ν : Qubits (n lam), ‖ν‖ = 1 → ν ∉ BadZone →
        1 - 2 * (ℓ lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ)) ≤
          D_pd.acceptProb O (encUnary lam)
            (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) ν)) := fun ν hν hnotBad => by
      rw [bs23PDChecker_acceptProb]
      have hcomp : (∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
            if bs23ClearPred n t lam zs then ∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2 else 0) +
          (∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
            if ¬ bs23ClearPred n t lam zs then ∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2 else 0) =
          1 := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ zs, (if bs23ClearPred n t lam zs then ∏ r, ‖ν.ofLp (zs r)‖ ^ 2 else 0) +
            (if ¬ bs23ClearPred n t lam zs then ∏ r, ‖ν.ofLp (zs r)‖ ^ 2 else 0) =
            ∏ r, ‖ν.ofLp (zs r)‖ ^ 2 := fun zs => by split_ifs <;> ring
        simp_rw [h1]
        exact sum_all_tensor_norm_sq hν
      have hfail_le : (∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
            if ¬ bs23ClearPred n t lam zs then ∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2 else 0) ≤
          2 * (ℓ lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ)) := by
        have hpt : ∀ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
            (if ¬ bs23ClearPred n t lam zs then ∏ r, ‖ν.ofLp (zs r)‖ ^ 2 else 0) ≤
            ∑ j : Fin (ℓ lam), badWeight lam ν j zs := fun zs => by
          by_cases hC : bs23ClearPred n t lam zs
          · rw [ite_eq_right (not_not.mpr hC)]
            exact Finset.sum_nonneg fun j _ => hbadWeight_nonneg lam ν j zs
          · rw [ite_eq_left hC]
            dsimp only [bs23ClearPred] at hC
            push Not at hC
            rcases hC with ⟨j, hjlo, hjhi⟩
            have hfar : ‖ν.ofLp (idx lam j)‖ ^ 2 < τ lam - 3 * δ lam ∨
                τ lam + 3 * δ lam < ‖ν.ofLp (idx lam j)‖ ^ 2 := by
              by_contra hmid
              push Not at hmid
              exact hnotBad ⟨j, hmid.1, hmid.2⟩
            have ⟨hcnt_lo, hcnt_hi⟩ := bs23_not_clear_ineqs (hd_pos lam) (hℓ_pos lam) hjlo hjhi
            have hM_nn : (0 : ℝ) ≤ (t.eval lam : ℕ) := Nat.cast_nonneg _
            have hdev : badEvent lam ν j zs := by
              dsimp only [badEvent]
              rcases hfar with hlow | hhigh
              · left; dsimp only [τ, δ] at hlow; nlinarith
              · right; dsimp only [τ, δ] at hhigh; nlinarith
            have hterm_j : badWeight lam ν j zs ≤ ∑ i : Fin (ℓ lam), badWeight lam ν i zs :=
              Finset.single_le_sum (fun i _ => hbadWeight_nonneg lam ν i zs) (Finset.mem_univ j)
            simpa only [badWeight, ite_eq_left hdev] using hterm_j
        calc (∑ zs, if ¬ bs23ClearPred n t lam zs then ∏ r, ‖ν.ofLp (zs r)‖ ^ 2 else 0)
            ≤ ∑ zs, ∑ j : Fin (ℓ lam), badWeight lam ν j zs := Finset.sum_le_sum fun zs _ => hpt zs
          _ = ∑ j : Fin (ℓ lam), ∑ zs, badWeight lam ν j zs := Finset.sum_comm
          _ ≤ ∑ _j : Fin (ℓ lam), 2 * Real.exp (-2 * (lam + 1 : ℝ)) :=
              Finset.sum_le_sum fun j _ => hcoord_conc lam hν j
          _ = 2 * (ℓ lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      linarith
    rw [prsIdealProb_eq]
    let g_pd : Qubits (n lam) → ℝ := fun ν =>
      D_pd.acceptProb O (encUnary lam)
        (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) ν))
    have hg_cont : Continuous g_pd := by
      have hrew : g_pd = fun ν =>
          ∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
            if bs23ClearPred n t lam zs then ∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2 else 0 :=
        funext fun ν => bs23PDChecker_acceptProb n t hn_poly hd_pb O lam ν
      rw [hrew]
      refine continuous_finsetSum _ fun zs _ => ?_
      split_ifs
      · refine continuous_finsetProd _ fun r _ => ?_
        exact ((continuous_apply (zs r)).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin (n lam) → Bool => ℂ))).norm.pow 2
      · exact continuous_const
    have hg_int : Integrable g_pd (haarStateMeasure (n lam)) := by
      refine Integrable.of_bound hg_cont.aestronglyMeasurable 1 ?_
      filter_upwards [ae_norm_eq_one_haarStateMeasure (n lam)] with ν hν
      rw [Real.norm_of_nonneg (D_pd.acceptProb_nonneg O _ _)]
      exact D_pd.acceptProb_le_one O _ (by
        rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, hν, one_pow])
    let c₀ : ℝ := max 0 (1 - 2 * (ℓ lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ)))
    let low : Qubits (n lam) → ℝ := BadZoneᶜ.indicator (fun _ => c₀)
    have hlow_int : Integrable low (haarStateMeasure (n lam)) :=
      (integrable_const c₀).indicator hBad_meas.compl
    have hae_le : low ≤ᵐ[haarStateMeasure (n lam)] g_pd := by
      filter_upwards [ae_norm_eq_one_haarStateMeasure (n lam)] with ν hν
      by_cases hB : ν ∈ BadZone
      · simp only [low, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hB)]
        exact D_pd.acceptProb_nonneg O _ _
      · simp only [low, Set.indicator_of_mem (Set.mem_compl hB), c₀]
        exact max_le (D_pd.acceptProb_nonneg O _ _) (hgood_ν ν hν hB)
    have hint_low : ∫ ν, low ν ∂haarStateMeasure (n lam) =
        c₀ * (1 - (haarStateMeasure (n lam)).real BadZone) := by
      simp only [low, integral_indicator_const _ hBad_meas.compl, smul_eq_mul, mul_comm c₀]
      congr 1
      rw [probReal_compl_eq_one_sub hBad_meas]
    have hmono := integral_mono_ae hlow_int hg_int hae_le
    rw [hint_low] at hmono
    have hprob_nn : 0 ≤ (haarStateMeasure (n lam)).real BadZone := measureReal_nonneg
    have hprob_le1 : (haarStateMeasure (n lam)).real BadZone ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
    have hc₀_le1 : c₀ ≤ 1 :=
      max_le zero_le_one
        (by linarith [show 0 ≤ 2 * (ℓ lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ)) by positivity])
    have hc₀_ge : 1 - 2 * (ℓ lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ)) ≤ c₀ := le_max_right _ _
    have hlower_alg : 1 - 1 / (4 * (ℓ lam : ℝ)) - 2 * (ℓ lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ)) ≤
        c₀ * (1 - (haarStateMeasure (n lam)).real BadZone) := by nlinarith
    exact hlower_alg.trans hmono
  -- Define `μ` and prove both `μ = O(λ^{-c/12 + 1})` and the key-space concentration.
  let μ : ℕ → ℝ := fun lam =>
    if lam ≤ ℓ lam ∧ 2 ≤ d lam ∧ 2 * Real.exp (-2 * (lam + 1 : ℝ)) < 1 / 2 then
      2 * (1 - prsRealProb O n φ t D_pd hq_pd lam)
    else 1
  have hprsReal_le_one : ∀ lam, prsRealProb O n φ t D_pd hq_pd lam ≤ 1 := fun lam => by
    rw [prsRealProb_eq]
    have hle : ∑ k : Fin lam → Bool,
          D_pd.acceptProb O (encUnary lam)
            (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) (φ lam k))) ≤
        (2 : ℝ) ^ lam := by
      calc ∑ k : Fin lam → Bool,
              D_pd.acceptProb O (encUnary lam)
                (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) (φ lam k)))
          ≤ ∑ _k : Fin lam → Bool, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => D_pd.acceptProb_le_one O _ (by
              rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, hφ_norm lam k, one_pow])
        _ = (2 : ℝ) ^ lam := by simp [Fintype.card_bool]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ lam := by positivity
    calc ((2 : ℝ) ^ lam)⁻¹ * _ ≤ ((2 : ℝ) ^ lam)⁻¹ * (2 : ℝ) ^ lam :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hμ_nonneg : ∀ lam, 0 ≤ μ lam := fun lam => by
    dsimp only [μ]
    split_ifs
    · linarith [hprsReal_le_one lam]
    · norm_num
  refine ⟨μ, ?_, ?_⟩
  · have hadv_pd : Negligible (prsAdvantage O n φ t D_pd hq_pd) := hPRS.pseudorandom t D_pd hq_pd
    have hkc : c / 6 ≤ (Nat.ceil (c / 6) : ℝ) := Nat.le_ceil (c / 6)
    have hadv_ev := negligible_eventually_le_inv_pow hadv_pd (Nat.ceil (c / 6))
    have hexp_neg := negligible_poly_mul_exp_neg_two
      (fun lam => (hℓ_le_d lam).trans (hd_le_poly lam))
    have hexp_ev := negligible_eventually_le_inv_pow hexp_neg (Nat.ceil (c / 6))
    have hlam_le_ℓ : ∀ᶠ lam : ℕ in Filter.atTop, lam ≤ ℓ lam := by
      have hten : Filter.Tendsto (fun lam : ℕ => (lam : ℝ) ^ (c / 6 - 1))
          Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < c / 6 - 1)).comp tendsto_natCast_atTop_atTop
      filter_upwards [hℓ_asymp, hten.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
        Filter.eventually_ge_atTop 1] with lam hℓa hbig h1
      have hlam_pos : (0 : ℝ) < lam := by exact_mod_cast h1
      have hmul : (lam : ℝ) ≤ (lam : ℝ) ^ (c / 6) / 2 := by
        have hsplit : (lam : ℝ) ^ (c / 6) = (lam : ℝ) * (lam : ℝ) ^ (c / 6 - 1) := by
          rw [← Real.rpow_one_add' hlam_pos.le (by linarith)]; congr 1; ring
        rw [hsplit]; nlinarith
      exact_mod_cast hmul.trans hℓa.1
    have hd2_ev : ∀ᶠ lam : ℕ in Filter.atTop, 2 ≤ d lam := by
      rw [isLogOutput_iff] at hn_log
      have hten : Filter.Tendsto (fun lam : ℕ => (lam : ℝ) ^ c) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < c)).comp tendsto_natCast_atTop_atTop
      filter_upwards [hn_log, hten.eventually (Filter.eventually_ge_atTop (4 : ℝ))] with lam hlog h4
      have h2R : (2 : ℝ) ≤ (2 : ℝ) ^ n lam := by linarith [hlog.1]
      rw [show d lam = 2 ^ n lam from bs23Dim_eq n lam]
      exact_mod_cast h2R
    have hexp_half : ∀ᶠ lam : ℕ in Filter.atTop, 2 * Real.exp (-2 * (lam + 1 : ℝ)) < 1 / 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with lam h1
      have h2 : (4 : ℝ) < Real.exp (2 * (lam + 1 : ℝ)) := by
        have hge4 : (4 : ℝ) ≤ 2 * (lam + 1 : ℝ) := by
          have h1R : (1 : ℝ) ≤ lam := by exact_mod_cast h1
          linarith
        calc (4 : ℝ) < 1 + 4 := by norm_num
          _ ≤ 1 + 2 * (lam + 1 : ℝ) := by linarith
          _ ≤ Real.exp (2 * (lam + 1 : ℝ)) := by linarith [Real.add_one_le_exp (2 * (lam + 1 : ℝ))]
      rw [show -2 * (lam + 1 : ℝ) = -(2 * (lam + 1 : ℝ)) by ring, Real.exp_neg,
        show (2 : ℝ) * (Real.exp (2 * (lam + 1 : ℝ)))⁻¹ = 2 / Real.exp (2 * (lam + 1 : ℝ)) by
          rw [div_eq_mul_inv], div_lt_iff₀ (Real.exp_pos _)]
      linarith
    refine ⟨5, by norm_num, ?_⟩
    filter_upwards [hℓ_asymp, hlam_le_ℓ, hd2_ev, hexp_half, hadv_ev, hexp_ev,
      Filter.eventually_ge_atTop 2] with lam hℓa hleℓ hd2 hhalf hadv hexp h2
    have hlam1 : (1 : ℝ) ≤ lam := by exact_mod_cast (show 1 ≤ lam by omega)
    have hlam_pos : (0 : ℝ) < lam := by linarith
    refine ⟨hμ_nonneg lam, ?_⟩
    have hμ_eq : μ lam = 2 * (1 - prsRealProb O n φ t D_pd hq_pd lam) := by
      simp only [μ, hleℓ, hd2, hhalf, and_self, ↓reduceIte]
    rw [hμ_eq]
    have hideal := hD_pd_ideal lam hd2
    have hdiff : prsIdealProb O n t D_pd hq_pd lam - prsRealProb O n φ t D_pd hq_pd lam ≤
        (prsAdvantage O n φ t D_pd hq_pd lam : ℝ) := by
      rw [prsAdvantage_eq, Real.coe_toNNReal _ (abs_nonneg _)]
      linarith [(abs_le.mp (le_refl |prsRealProb O n φ t D_pd hq_pd lam -
        prsIdealProb O n t D_pd hq_pd lam|)).1]
    have hinv_rpow : 1 / (lam : ℝ) ^ (Nat.ceil (c / 6)) ≤ (lam : ℝ) ^ (-(c / 6)) := by
      rw [Real.rpow_neg hlam_pos.le, one_div]
      refine inv_anti₀ (Real.rpow_pos_of_pos hlam_pos _) ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlam1 hkc
    have h1_4ℓ : 1 / (4 * (ℓ lam : ℝ)) ≤ (1 / 2 : ℝ) * (lam : ℝ) ^ (-(c / 6)) := by
      have hℓ_posR : (0 : ℝ) < ℓ lam := by exact_mod_cast hℓ_pos lam
      rw [Real.rpow_neg hlam_pos.le, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (ℓ lam : ℝ))]
      have hrp_pos : 0 < (lam : ℝ) ^ (c / 6) := Real.rpow_pos_of_pos hlam_pos _
      calc (1 : ℝ) = ((lam : ℝ) ^ (c / 6))⁻¹ * (lam : ℝ) ^ (c / 6) :=
            (inv_mul_cancel₀ hrp_pos.ne').symm
        _ ≤ ((lam : ℝ) ^ (c / 6))⁻¹ * (2 * (ℓ lam : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith [hℓa.1]) (inv_nonneg.mpr hrp_pos.le)
        _ = (1 / 2 : ℝ) * ((lam : ℝ) ^ (c / 6))⁻¹ * (4 * (ℓ lam : ℝ)) := by ring
    have hexp_real : 2 * (ℓ lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ)) ≤ (lam : ℝ) ^ (-(c / 6)) := by
      have hcoe : (Real.toNNReal (2 * (ℓ lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ))) : ℝ) =
          2 * (ℓ lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ)) :=
        Real.coe_toNNReal _ (by positivity)
      exact (hcoe ▸ hexp).trans hinv_rpow
    have hadv_real : (prsAdvantage O n φ t D_pd hq_pd lam : ℝ) ≤ (lam : ℝ) ^ (-(c / 6)) :=
      hadv.trans hinv_rpow
    have hrpow_mono : (lam : ℝ) ^ (-(c / 6)) ≤ (lam : ℝ) ^ (-(c / 12 - 1)) :=
      Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith)
    linarith
  · let ε : ℕ → ℝ≥0 := fun lam =>
      Real.toNNReal (2 * (ℓ lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ)))
    refine ⟨ε, negligible_poly_mul_exp_neg_two
      (fun lam => (hℓ_le_d lam).trans (hd_le_poly lam)), fun lam => ?_⟩
    by_cases hcond : lam ≤ ℓ lam ∧ 2 ≤ d lam ∧ 2 * Real.exp (-2 * (lam + 1 : ℝ)) < 1 / 2
    · rcases hcond with ⟨hleℓ, hd2, hhalf⟩
      let K_key : Finset (Fin lam → Bool) := Finset.univ.filter fun k =>
        (1 / 2 : ℝ) < D_pd.acceptProb O (encUnary lam)
          (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) (φ lam k)))
      let proj : (Fin (ℓ lam) → Bool) → (Fin lam → Bool) := fun x i =>
        x ⟨i.val, lt_of_lt_of_le i.isLt hleℓ⟩
      let K : Finset (Fin (ℓ lam) → Bool) := Finset.univ.filter fun x => proj x ∈ K_key
      have hcard_key : (1 - μ lam) * (2 : ℝ) ^ lam ≤ (K_key.card : ℝ) := by
        have hμ_eq : μ lam = 2 * (1 - prsRealProb O n φ t D_pd hq_pd lam) := by
          simp only [μ, hleℓ, hd2, hhalf, and_self, ↓reduceIte]
        rw [hμ_eq, prsRealProb_eq]
        have hbad_sum : ((Finset.univ.filter fun k => k ∉ K_key).card : ℝ) * (1 / 2 : ℝ) ≤
            ∑ k : Fin lam → Bool,
              (1 - D_pd.acceptProb O (encUnary lam)
                (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) (φ lam k)))) := by
          calc ((Finset.univ.filter fun k => k ∉ K_key).card : ℝ) * (1 / 2 : ℝ)
              = ∑ _k ∈ Finset.univ.filter fun k => k ∉ K_key, (1 / 2 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ k ∈ Finset.univ.filter fun k => k ∉ K_key,
                  (1 - D_pd.acceptProb O (encUnary lam)
                    (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) (φ lam k)))) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hnot : k ∉ K_key := (Finset.mem_filter.mp hk).2
                simp only [K_key, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
                linarith
            _ ≤ ∑ k : Fin lam → Bool,
                  (1 - D_pd.acceptProb O (encUnary lam)
                    (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) (φ lam k)))) :=
                Finset.sum_le_univ_sum_of_nonneg fun k => by
                  have hle1 := D_pd.acceptProb_le_one O (encUnary lam)
                    (ψ := castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) (φ lam k)))
                    (by rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, hφ_norm lam k,
                      one_pow])
                  linarith
        have hsum_sub : ∑ k : Fin lam → Bool,
              (1 - D_pd.acceptProb O (encUnary lam)
                (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) (φ lam k)))) =
            (2 : ℝ) ^ lam - ∑ k : Fin lam → Bool,
              D_pd.acceptProb O (encUnary lam)
                (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) (φ lam k))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
          push_cast; rfl
        have hcard_compl : (K_key.card : ℝ) + ((Finset.univ.filter fun k => k ∉ K_key).card : ℝ) =
            (2 : ℝ) ^ lam := by
          have h1 : K_key.card + (Finset.univ.filter fun k => k ∉ K_key).card =
              Fintype.card (Fin lam → Bool) := by
            have hdisj : Disjoint K_key (Finset.univ.filter fun k => k ∉ K_key) :=
              Finset.disjoint_right.mpr fun k hk => (Finset.mem_filter.mp hk).2
            rw [← Finset.card_union_of_disjoint hdisj]
            have hun : K_key ∪ Finset.univ.filter (fun k => k ∉ K_key) = Finset.univ := by
              ext k; by_cases h : k ∈ K_key <;> simp [h]
            rw [hun, Finset.card_univ]
          have h2 : (Fintype.card (Fin lam → Bool) : ℝ) = (2 : ℝ) ^ lam := by
            simp [Fintype.card_bool]
          have h3 : (K_key.card : ℝ) + ((Finset.univ.filter fun k => k ∉ K_key).card : ℝ) =
              (Fintype.card (Fin lam → Bool) : ℝ) := by exact_mod_cast h1
          linarith
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ lam := by positivity
        have hmul_eq : (1 - 2 * (1 - ((2 : ℝ) ^ lam)⁻¹ *
              ∑ k : Fin lam → Bool,
                D_pd.acceptProb O (encUnary lam)
                  (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) (φ lam k))))) *
              (2 : ℝ) ^ lam =
            (2 : ℝ) ^ lam - 2 * ((2 : ℝ) ^ lam -
              ∑ k : Fin lam → Bool,
                D_pd.acceptProb O (encUnary lam)
                  (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) (φ lam k)))) := by
          field_simp [h2pos.ne']
        rw [hmul_eq]
        linarith
      have hcard_K : (K.card : ℝ) = (K_key.card : ℝ) * (2 : ℝ) ^ (ℓ lam - lam) := by
        let e : (Fin (ℓ lam) → Bool) ≃ (Fin lam → Bool) × (Fin (ℓ lam - lam) → Bool) :=
          { toFun := fun x => (proj x, fun j => x ⟨lam + j.val, by omega⟩)
            invFun := fun p i =>
              if hi : i.val < lam then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - lam, by omega⟩
            left_inv := fun x => by
              funext i
              by_cases hi : i.val < lam
              · simp [proj, hi]
              · simp only [hi, ↓reduceDIte]; congr 1; ext; dsimp; omega
            right_inv := fun p => by
              ext i
              · simp [proj, i.isLt]
              · have hnot : ¬ (lam + i.val < lam) := by omega
                simp [hnot] }
        have hnat : K.card = K_key.card * 2 ^ (ℓ lam - lam) := by
          have h1 : K.card = (Finset.univ.filter fun p : (Fin lam → Bool) ×
              (Fin (ℓ lam - lam) → Bool) => p.1 ∈ K_key).card := by
            refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_)
              (fun x₁ _ x₂ _ h => e.injective h)
              (fun p hp => ⟨e.symm p, ?_, e.apply_symm_apply p⟩)
            · simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, e] at hx ⊢
              exact hx
            · simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, e] at hp ⊢
              simpa [proj] using hp
          rw [h1]
          have hprod : (Finset.univ.filter fun p : (Fin lam → Bool) ×
              (Fin (ℓ lam - lam) → Bool) => p.1 ∈ K_key) =
              K_key ×ˢ (Finset.univ : Finset (Fin (ℓ lam - lam) → Bool)) := by ext p; simp
          rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
        exact_mod_cast hnat
      refine ⟨K, ?_, fun x hxK => ?_⟩
      · rw [hcard_K, show (2 : ℝ) ^ ℓ lam = (2 : ℝ) ^ lam * (2 : ℝ) ^ (ℓ lam - lam) by
          rw [← pow_add, Nat.add_sub_of_le hleℓ]]
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (ℓ lam - lam) := by positivity
        nlinarith
      · let k := proj x
        have hkK : k ∈ K_key := (Finset.mem_filter.mp hxK).2
        have hk_acc : (1 / 2 : ℝ) < D_pd.acceptProb O (encUnary lam)
            (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) (φ lam k))) :=
          (Finset.mem_filter.mp hkK).2
        have hgap_all : ∀ j : Fin (ℓ lam),
            ‖(φ lam k).ofLp (idx lam j)‖ ^ 2 ≤ τ lam - δ lam ∨
              τ lam + δ lam ≤ ‖(φ lam k).ofLp (idx lam j)‖ ^ 2 := fun j => by
          by_contra hmid
          push Not at hmid
          rcases hmid with ⟨hlo, hhi⟩
          have hsub_clear : ∀ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
              bs23ClearPred n t lam zs → badEvent lam (φ lam k) j zs := fun zs hC => by
            have hM_nn : (0 : ℝ) ≤ (t.eval lam : ℕ) := Nat.cast_nonneg _
            dsimp only [badEvent]
            rcases hC j with h1 | h2
            · right
              have hcnt_le := bs23_clear_ineq_lo (hd_pos lam) (hℓ_pos lam) h1
              dsimp only [τ, δ] at hlo
              nlinarith
            · left
              have hcnt_ge := bs23_clear_ineq_hi (hd_pos lam) (hℓ_pos lam) h2
              dsimp only [τ, δ] at hhi
              nlinarith
          have hacc_le : D_pd.acceptProb O (encUnary lam)
                (castQubits (hq_pd lam).symm (stateTensorPow (t.eval lam) (φ lam k))) ≤
              2 * Real.exp (-2 * (lam + 1 : ℝ)) := by
            rw [bs23PDChecker_acceptProb]
            refine (Finset.sum_le_sum fun zs _ => ?_).trans (hcoord_conc lam (hφ_norm lam k) j)
            by_cases hC : bs23ClearPred n t lam zs
            · rw [ite_eq_left hC]
              simp only [badWeight, ite_eq_left (hsub_clear zs hC), le_refl]
            · rw [ite_eq_right hC]
              exact hbadWeight_nonneg lam (φ lam k) j zs
          linarith
        let y : Fin (ℓ lam) → Bool := fun j => decide (τ lam ≤ ‖(φ lam k).ofLp (idx lam j)‖ ^ 2)
        refine ⟨y, ?_⟩
        have hmk_eq : bs23MkQuery (encPair encUnary encBits (lam, List.ofFn x)) = List.ofFn k := by
          rw [bs23MkQuery_of_le_length lam (List.ofFn x)
            (by simpa [List.length_ofFn, ℓ] using hleℓ)]
          apply List.ext_getElem
          · rw [List.length_take, List.length_ofFn, List.length_ofFn]
            exact Nat.min_eq_left hleℓ
          · intro i hi₁ hi₂
            simp only [List.length_ofFn] at hi₂
            simp [k, proj]
        have hprob_eq : owfOutputProb O F lam (List.ofFn x) (List.ofFn y) =
            ∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
              if bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) = List.ofFn y then
                ∏ r : Fin (t.eval lam), ‖(φ lam k).ofLp (zs r)‖ ^ 2
              else 0 := by
          rw [owfOutputProb_eq, evalOWF_bs23OWF n t S hn_poly hd_pb ht_mono, hmk_eq, PMF.map_apply]
          rw [show (∑' a, _) =
              ∑' outs, iidListPMF (S.classicalOutputPMF O (List.ofFn k)) (t.eval lam) outs *
                (if bs23ExtractBits n t (lam, outs) = List.ofFn y then 1 else 0) from
              tsum_congr fun outs => by
                by_cases he : bs23ExtractBits n t (lam, outs) = List.ofFn y <;> simp [he, eq_comm],
            tsum_iidListPMF_singleSampleGen hS lam k (t.eval lam),
            ENNReal.toReal_sum (fun zs _ => by split_ifs <;> simp [ENNReal.ofReal_ne_top])]
          refine Finset.sum_congr rfl fun zs _ => ?_
          by_cases he : bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) = List.ofFn y
          · rw [ite_eq_left he, ite_eq_left he, mul_one,
              ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ => sq_nonneg _)]
          · rw [ite_eq_right he, ite_eq_right he, mul_zero, ENNReal.toReal_zero]
        rw [hprob_eq]
        have hcomp : (∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
              if bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) = List.ofFn y then
                ∏ r, ‖(φ lam k).ofLp (zs r)‖ ^ 2 else 0) +
            (∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
              if bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) ≠ List.ofFn y then
                ∏ r, ‖(φ lam k).ofLp (zs r)‖ ^ 2 else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
              (if bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) = List.ofFn y
                then ∏ r, ‖(φ lam k).ofLp (zs r)‖ ^ 2 else 0) +
              (if bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) ≠ List.ofFn y
                then ∏ r, ‖(φ lam k).ofLp (zs r)‖ ^ 2 else 0) =
              ∏ r, ‖(φ lam k).ofLp (zs r)‖ ^ 2 := fun zs => by
                by_cases h : bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) =
                    List.ofFn y <;> simp [h]
          simp_rw [h1]
          exact sum_all_tensor_norm_sq (hφ_norm lam k)
        have hfail_le : (∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
              if bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) ≠ List.ofFn y then
                ∏ r, ‖(φ lam k).ofLp (zs r)‖ ^ 2 else 0) ≤
            (ε lam : ℝ) := by
          have hpt : ∀ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
              (if bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) ≠ List.ofFn y then
                ∏ r, ‖(φ lam k).ofLp (zs r)‖ ^ 2 else 0) ≤
              ∑ j : Fin (ℓ lam), badWeight lam (φ lam k) j zs := fun zs => by
            by_cases he : bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) =
                List.ofFn y
            · rw [ite_eq_right (not_not.mpr he)]
              exact Finset.sum_nonneg fun j _ => hbadWeight_nonneg lam (φ lam k) j zs
            · rw [ite_eq_left he]
              rw [bs23ExtractBits_ofFn, List.ofFn_inj] at he
              have hex : ∃ j : Fin (ℓ lam),
                  decide (7 * t.eval lam ≤
                    10 * d lam * (Finset.univ.filter fun r => zs r = idx lam j).card) ≠ y j := by
                by_contra hall
                push Not at hall
                exact he (funext hall)
              rcases hex with ⟨j, hjne⟩
              let cnt := (Finset.univ.filter fun r : Fin (t.eval lam) => zs r = idx lam j).card
              have hdR : (0 : ℝ) < d lam := by exact_mod_cast hd_pos lam
              have hM_nn : (0 : ℝ) ≤ (t.eval lam : ℕ) := Nat.cast_nonneg _
              have hdev : badEvent lam (φ lam k) j zs := by
                dsimp only [badEvent]
                rcases hgap_all j with hlow | hhigh
                · have hyf : y j = false := by
                    dsimp only [y]
                    rw [decide_eq_false_iff_not, not_le]
                    linarith [hδ_pos lam]
                  rw [hyf, ne_eq, Bool.not_eq_false, decide_eq_true_eq] at hjne
                  left
                  have h1 : (7 * (t.eval lam : ℕ) : ℝ) ≤ 10 * (d lam : ℝ) * (cnt : ℝ) := by
                    exact_mod_cast hjne
                  have hτ : ((t.eval lam : ℕ) : ℝ) * τ lam ≤ (cnt : ℝ) := by
                    dsimp only [τ]
                    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                    linarith
                  nlinarith
                · have hyt : y j = true := by
                    dsimp only [y]
                    rw [decide_eq_true_eq]
                    linarith [hδ_pos lam]
                  rw [hyt, ne_eq, Bool.not_eq_true, decide_eq_false_iff_not, not_le] at hjne
                  right
                  have h1 : 10 * (d lam : ℝ) * (cnt : ℝ) < (7 * (t.eval lam : ℕ) : ℝ) := by
                    exact_mod_cast hjne
                  have hτ : (cnt : ℝ) < ((t.eval lam : ℕ) : ℝ) * τ lam := by
                    dsimp only [τ]
                    rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
                    linarith
                  nlinarith
              have hterm_j : badWeight lam (φ lam k) j zs ≤
                  ∑ i : Fin (ℓ lam), badWeight lam (φ lam k) i zs :=
                Finset.single_le_sum (fun i _ => hbadWeight_nonneg lam (φ lam k) i zs)
                  (Finset.mem_univ j)
              simpa only [badWeight, ite_eq_left hdev] using hterm_j
          calc _ ≤ ∑ zs, ∑ j : Fin (ℓ lam), badWeight lam (φ lam k) j zs :=
                Finset.sum_le_sum fun zs _ => hpt zs
            _ = ∑ j : Fin (ℓ lam), ∑ zs, badWeight lam (φ lam k) j zs := Finset.sum_comm
            _ ≤ ∑ _j : Fin (ℓ lam), 2 * Real.exp (-2 * (lam + 1 : ℝ)) :=
                Finset.sum_le_sum fun j _ => hcoord_conc lam (hφ_norm lam k) j
            _ = 2 * (ℓ lam : ℝ) * Real.exp (-2 * (lam + 1 : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ = (ε lam : ℝ) := (Real.coe_toNNReal _ (by positivity)).symm
        linarith
    · refine ⟨∅, ?_, fun _ hx => (Finset.notMem_empty _ hx).elim⟩
      have hμ1 : μ lam = 1 := ite_eq_right hcond
      simp [hμ1]

end Papers.arxiv_2402_13324
