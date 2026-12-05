module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Zimand, "On one-way functions and
   the average time complexity of almost-optimal compression", arXiv:2412.03392,
   https://arxiv.org/abs/2412.03392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03392.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.OneWay.Amplification
import CslibFrontier.Crypto.Computational.OneWay.Weak
import CslibFrontier.Languages.Probabilistic.LinearHash
import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Density Estimation from the Absence of One-Way Functions

Formalizes Theorem 2 (`t:impag-levin`, `main.tex:173-179`; [IL89, IL90, IRS21]) of Marius Zimand,
*On one-way functions and the average time complexity of almost-optimal compression*
(`arXiv:2412.03392`), proved unconditionally under standard Lean axioms from Yao's weak-to-strong
one-way function amplification (`Cslib.Crypto.exists_oneWay_iff_exists_weakOneWay`), the leftover
hash lemma (`Cslib.BitString.LinearHash.extract_dist_bind_le`), and Hoeffding's inequality
(`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`).

## Main results

* `Papers.arxiv_2412_03392.impagliazzo_levin_approx`: if no uniform one-way function exists,
  then for every P-samplable ensemble `D` and every `q : ℕ`, there exist a uniform strict PPT
  algorithm `A : List Bool → ProbComp ℕ` (outputting a dyadic exponent `s` representing the
  probability estimate `2^(-s)`) and a constant `c > 1` (`c = 1024`) such that for infinitely
  many `n`, `Prob_{x ← D_n, s ← A x}[D_n(x) / c ≤ 2^(-s) ≤ D_n(x)] ≥ 1 - 1 / n^q`.
-/

public section

namespace Papers.arxiv_2412_03392

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open scoped ENNReal NNReal Polynomial Cslib.Probability.PMF

/-! ### Auxiliary construction: hash-and-sample one-way family -/

/-- Number of bits needed to index `k ∈ {0, ..., m n}` uniformly up to a factor of `2`. -/
private def kBitsLen (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.clog 2 (m n + 1)

/-- Input length for the parameter-indexed one-way family `hashSampleCore`. -/
private def coreInLen (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  kBitsLen m n + m n + m n * m n + (n + 1)

private theorem succ_le_coreInLen (m : ℕ → ℕ) (n : ℕ) : n + 1 ≤ coreInLen m n := by
  unfold coreInLen; omega

/-- Decode `k ∈ {0, ..., m n}` from the `kBitsLen m n`-bit prefix of `z`. -/
private def extractK (m : ℕ → ℕ) (n : ℕ) (z : List Bool) : ℕ :=
  min (m n) (BitString.binaryValue (z.take (kBitsLen m n)))

/-- Extract the coin tape `r` from `z`, right-padded with `true` (`encUnary`) to length `m n`. -/
private def extractR (m : ℕ → ℕ) (n : ℕ) (z : List Bool) : List Bool :=
  let raw := (z.drop (kBitsLen m n)).take (m n)
  raw ++ List.replicate (m n - raw.length) true

private theorem length_extractR (m : ℕ → ℕ) (n : ℕ) (z : List Bool) :
    (extractR m n z).length = m n := by
  unfold extractR
  simp only [List.length_append, List.length_replicate, List.length_take]
  omega

private theorem extractR_of_length {m : ℕ → ℕ} {n : ℕ} {z : List Bool}
    (hz : kBitsLen m n + m n ≤ z.length) :
    extractR m n z = (z.drop (kBitsLen m n)).take (m n) := by
  unfold extractR
  have hlen : ((z.drop (kBitsLen m n)).take (m n)).length = m n := by
    rw [List.length_take, List.length_drop]; omega
  simp [hlen]

/-- Extract the `k * m n`-bit hash matrix prefix from `z`. -/
private def extractH (m : ℕ → ℕ) (n : ℕ) (z : List Bool) : List Bool :=
  let k := extractK m n z
  ((z.drop (kBitsLen m n + m n)).take (m n * m n)).take (k * m n)

/-- Canonical framing of the 4-tuple `(k, x, H, y)` produced by `hashSampleCore`. -/
private def wrapTuple (k : ℕ) (x H y : List Bool) : List Bool :=
  encPair encUnary (encPair encBits (encPair encBits encBits)) (k, x, H, y)

private theorem wrapTuple_inj {k₁ k₂ : ℕ} {x₁ x₂ H₁ H₂ y₁ y₂ : List Bool} :
    wrapTuple k₁ x₁ H₁ y₁ = wrapTuple k₂ x₂ H₂ y₂ ↔
      k₁ = k₂ ∧ x₁ = x₂ ∧ H₁ = H₂ ∧ y₁ = y₂ := by
  unfold wrapTuple
  rw [(encPair encUnary (encPair encBits (encPair encBits encBits))).injective.eq_iff]
  simp [Prod.mk.injEq]

/-- Parameter-indexed function `(kBits, r, H, pad) ↦ (k, eval n r, H_k, wordHash k H_k r)`. -/
private def hashSampleCore (m : ℕ → ℕ) (eval : ℕ → List Bool → List Bool)
    (n : ℕ) (z : List Bool) : List Bool :=
  let k := extractK m n z
  let r := extractR m n z
  let H := extractH m n z
  wrapTuple k (eval n r) H (BitString.LinearHash.wordHash k H r)

private theorem isPolyTime_kBitsLen {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (kBitsLen m) encUnary encUnary :=
  (ComputableInPolyTime.unary_clog_const 2).comp (by fun_prop)

private theorem isPolyTime_coreInLen {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (coreInLen m) encUnary encUnary := by
  unfold coreInLen
  have hB := isPolyTime_kBitsLen hm
  fun_prop

private theorem isPolyTime_extractK {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => extractK m p.1 p.2)
      (encPair encUnary encBits) encUnary := by
  unfold extractK
  have hB := isPolyTime_kBitsLen hm
  have htake : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.take (kBitsLen m p.1))
      (encPair encUnary encBits) encBits := by fun_prop
  exact ComputableInPolyTime.binary_min_unary'
    (hm.comp (ComputableInPolyTime.fst encUnary encBits))
    (ComputableInPolyTime.bitsBinaryValue.comp htake)

private theorem isPolyTime_extractR {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => extractR m p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold extractR
  have hB := isPolyTime_kBitsLen hm
  have hraw : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.2.drop (kBitsLen m p.1)).take (m p.1))
      (encPair encUnary encBits) encBits := by fun_prop
  have hrep : ComputableInPolyTime (fun k : ℕ => List.replicate k true) encUnary encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun k => by
      simp [encBits_apply, encUnary_apply]
  have hcnt : ComputableInPolyTime
      (fun p : ℕ × List Bool => m p.1 - ((p.2.drop (kBitsLen m p.1)).take (m p.1)).length)
      (encPair encUnary encBits) encUnary := by fun_prop
  exact ComputableInPolyTime.bitsAppend hraw (hrep.comp hcnt)

private theorem isPolyTime_extractH {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => extractH m p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold extractH
  have hB := isPolyTime_kBitsLen hm
  have hK := isPolyTime_extractK hm
  fun_prop

private theorem isPolyTime_hashSampleCore {m : ℕ → ℕ} {eval : ℕ → List Bool → List Bool}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => eval p.1 p.2)
      (encPair encUnary encBits) encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool => hashSampleCore m eval p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold hashSampleCore wrapTuple
  have hK := isPolyTime_extractK hm
  have hR := isPolyTime_extractR hm
  have hH := isPolyTime_extractH hm
  have hE : ComputableInPolyTime (fun p : ℕ × List Bool => eval p.1 (extractR m p.1 p.2))
      (encPair encUnary encBits) encBits :=
    heval.comp ((ComputableInPolyTime.fst encUnary encBits).prod hR)
  have hW := BitString.LinearHash.computableInPolyTime_wordHash hK hH hR
  exact (hK.prod (hE.prod (hH.prod hW))).of_enc_eq fun _ => rfl

/-! ### Empirical density estimator from an inverter for `hashSampleCore` -/

/-- Number of independent inversion trials per hash length `k`. -/
private def estTrials (m : ℕ → ℕ) (q n : ℕ) : ℕ :=
  16 * ((q + 1) * (Nat.log 2 (n + 2) + 1) + (Nat.log 2 (m n + 2) + 1) + 4)

/-- Deterministic check whether candidate `cand` yields a valid preimage of `(x, H, y)`. -/
private def checkCand (m : ℕ → ℕ) (eval : ℕ → List Bool → List Bool)
    (n k : ℕ) (x H y cand : List Bool) : Bool :=
  let r' := extractR m n (cand.take (coreInLen m n))
  decide (eval n r' = x ∧ BitString.LinearHash.wordHash k H r' = y)

/-- Single inversion trial on `(x, k)` with fresh uniform `(H, y)`. -/
private noncomputable def invTrial (m : ℕ → ℕ) (eval : ℕ → List Bool → List Bool)
    (inv : Inverter) (x : List Bool) (k : ℕ) : ProbComp Bool := do
  let hy ← BitString.sampleList (k * m x.length + k)
  let H := hy.take (k * m x.length)
  let y := hy.drop (k * m x.length)
  checkCand m eval x.length k x H y <$> inv x.length (wrapTuple k x H y)

/-- Test whether `invTrial` accepts with empirical frequency at least `1 / 2`. -/
private noncomputable def testLevel (m : ℕ → ℕ) (eval : ℕ → List Bool → List Bool)
    (inv : Inverter) (q : ℕ) (x : List Bool) (k : ℕ) : ProbComp Bool :=
  (fun c => decide (estTrials m q x.length ≤ 2 * c)) <$>
    OracleComp.countTrue (estTrials m q x.length) (invTrial m eval inv x k)

/-- Dyadic exponent estimator `A(x) = m(|x|) + 3 - k*`, where `k*` is the largest level
`k ∈ {0, ..., m(|x|)}` passing the empirical threshold test. -/
private noncomputable def densityEstimator (m : ℕ → ℕ) (eval : ℕ → List Bool → List Bool)
    (inv : Inverter) (q : ℕ) (x : List Bool) : ProbComp ℕ :=
  (fun flags =>
    m x.length + 3 - Nat.findGreatest (fun k => flags.getD k false = true) (m x.length)) <$>
    (List.range (m x.length + 1)).mapM (testLevel m eval inv q x)

private theorem isPPTOn_invTrial {m : ℕ → ℕ} {eval : ℕ → List Bool → List Bool}
    {inv : Inverter} (hm : ComputableInPolyTime m encUnary encUnary)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => eval p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hinv : IsPPT encBits inv) :
    IsPPTOn (encPair encBits encUnary) encBool
      (fun p : List Bool × ℕ => invTrial m eval inv p.1 p.2) := by
  have hR := isPolyTime_extractR hm
  have hIn := isPolyTime_coreInLen hm
  unfold invTrial
  have hhyLen : ComputableInPolyTime (fun p : List Bool × ℕ => p.2 * m p.1.length + p.2)
      (encPair encBits encUnary) encUnary := by fun_prop
  refine hhyLen.sampleList.bind_with ?_
  let E := encPair (encPair encBits encUnary) encBits
  have harg : ComputableInPolyTime
      (fun a : (List Bool × ℕ) × List Bool =>
        (a.1.1.length, wrapTuple a.1.2 a.1.1 (a.2.take (a.1.2 * m a.1.1.length))
          (a.2.drop (a.1.2 * m a.1.1.length))))
      E (encPair encUnary encBits) := by
    unfold wrapTuple
    have hlen : ComputableInPolyTime (fun a : (List Bool × ℕ) × List Bool => a.1.1.length)
        E encUnary := by fun_prop
    have hk : ComputableInPolyTime (fun a : (List Bool × ℕ) × List Bool => a.1.2)
        E encUnary := by fun_prop
    have hx : ComputableInPolyTime (fun a : (List Bool × ℕ) × List Bool => a.1.1)
        E encBits := by fun_prop
    have hH : ComputableInPolyTime
        (fun a : (List Bool × ℕ) × List Bool => a.2.take (a.1.2 * m a.1.1.length))
        E encBits := by fun_prop
    have hY : ComputableInPolyTime
        (fun a : (List Bool × ℕ) × List Bool => a.2.drop (a.1.2 * m a.1.1.length))
        E encBits := by fun_prop
    exact hlen.prod ((hk.prod (hx.prod (hH.prod hY))).of_enc_eq fun _ => rfl)
  have hcand := hinv.on.preprocess harg
  refine hcand.map_with (f := fun a cand =>
    checkCand m eval a.1.1.length a.1.2 a.1.1
      (a.2.take (a.1.2 * m a.1.1.length)) (a.2.drop (a.1.2 * m a.1.1.length)) cand) ?_
  unfold checkCand
  let E2 := encPair E encBits
  have hlen : ComputableInPolyTime (fun b : ((List Bool × ℕ) × List Bool) × List Bool =>
      b.1.1.1.length) E2 encUnary := by fun_prop
  have hr' : ComputableInPolyTime (fun b : ((List Bool × ℕ) × List Bool) × List Bool =>
      extractR m b.1.1.1.length (b.2.take (coreInLen m b.1.1.1.length))) E2 encBits :=
    hR.comp (hlen.prod (by fun_prop))
  have hev : ComputableInPolyTime (fun b : ((List Bool × ℕ) × List Bool) × List Bool =>
      eval b.1.1.1.length (extractR m b.1.1.1.length (b.2.take (coreInLen m b.1.1.1.length))))
      E2 encBits := heval.comp (hlen.prod hr')
  have hwh := BitString.LinearHash.computableInPolyTime_wordHash
    (count := fun b : ((List Bool × ℕ) × List Bool) × List Bool => b.1.1.2)
    (seed := fun b => b.1.2.take (b.1.1.2 * m b.1.1.1.length))
    (by fun_prop) (by fun_prop) hr'
  fun_prop

private theorem isPolyTime_estTrials {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary)
    (q : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ => estTrials m q p.1.length)
      (encPair encBits encUnary) encUnary := by
  unfold estTrials
  have hlog := ComputableInPolyTime.unary_log_two
  have hl1 : ComputableInPolyTime (fun p : List Bool × ℕ => Nat.log 2 (p.1.length + 2))
      (encPair encBits encUnary) encUnary := hlog.comp (by fun_prop)
  have hl2 : ComputableInPolyTime (fun p : List Bool × ℕ => Nat.log 2 (m p.1.length + 2))
      (encPair encBits encUnary) encUnary := hlog.comp (by fun_prop)
  fun_prop

private theorem isPPTOn_testLevel {m : ℕ → ℕ} {eval : ℕ → List Bool → List Bool}
    {inv : Inverter} (hm : ComputableInPolyTime m encUnary encUnary)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => eval p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hinv : IsPPT encBits inv) (q : ℕ) :
    IsPPTOn (encPair encBits encUnary) encBool
      (fun p : List Bool × ℕ => testLevel m eval inv q p.1 p.2) := by
  have hTrial := isPPTOn_invTrial hm heval hinv
  have hEstT := isPolyTime_estTrials hm q
  have hlt := hTrial.testProbabilityLT hEstT
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have hnot : ComputableInPolyTime Bool.not encBool encBool := by fun_prop
  refine (hlt.map hnot).congr fun p => ?_
  simp only [testLevel, OracleComp.testProbabilityLT, ProbComp.eval_map, PMF.map_comp]
  congr 1
  funext c
  change (!decide (c * 2 < estTrials m q p.1.length * 1)) =
    decide (estTrials m q p.1.length ≤ 2 * c)
  cases h : decide (estTrials m q p.1.length ≤ 2 * c)
  · simp only [decide_eq_false_iff_not] at h
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    omega
  · simp only [decide_eq_true_eq] at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega

private theorem isPPTOn_densityEstimator {m : ℕ → ℕ} {eval : ℕ → List Bool → List Bool}
    {inv : Inverter} (hm : ComputableInPolyTime m encUnary encUnary)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => eval p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hinv : IsPPT encBits inv) (q : ℕ) :
    IsPPTOn encBits encUnary (densityEstimator m eval inv q) := by
  have hLevel := isPPTOn_testLevel hm heval hinv q
  have hrange : ComputableInPolyTime (fun x : List Bool => List.range (m x.length + 1))
      encBits (encList encUnary) := ComputableInPolyTime.unary_range' (by fun_prop)
  have hflags : IsPPTOn encBits encBits
      (fun x => (List.range (m x.length + 1)).mapM (testLevel m eval inv q x)) := by
    simpa only [id_map'] using (hLevel.mapMWith hrange).map ComputableInPolyTime.listToBits
  unfold densityEstimator
  refine hflags.map_with (f := fun x flags =>
      m x.length + 3 - Nat.findGreatest (fun k => flags.getD k false = true) (m x.length)) ?_
  have hfind : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        Nat.findGreatest (fun k => p.2.getD k false = true) (m p.1.length))
      (encPair encBits encBits) encUnary := by
    refine ComputableInPolyTime.findGreatest (by fun_prop) ?_
    have hget := ComputableInPolyTime.bitsGetDWithInput
      ((ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.fst (encPair encBits encBits) encUnary))
      (ComputableInPolyTime.snd _ _) false
    fun_prop
  fun_prop

/-! ### Probabilistic analysis: upper tail, leftover hash lower tail, and Hoeffding union bound -/

/-- Exact preimage set `M_x = {r ∈ {0, 1}^{m n} | eval n r = x}`. -/
private def preimageFinset (m : ℕ) (eval : List Bool → List Bool) (x : List Bool) :
    Finset (BitString m) :=
  Finset.univ.filter fun r : BitString m => eval (List.ofFn r) = x

private theorem map_uniformList_toReal_eq_card (m : ℕ) (eval : List Bool → List Bool)
    (x : List Bool) :
    (((BitString.uniformList m).map eval) x).toReal =
      ((preimageFinset m eval x).card : ℝ) / (2 : ℝ) ^ m := by
  rw [BitString.uniformList_map_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rfl

/-- **Upper tail**: for every `x` and `k`, `Prob[invTrial m eval inv x k = true] ≤ M_x / 2^k`. -/
private theorem invTrial_true_le_card_div (m : ℕ → ℕ) (eval : ℕ → List Bool → List Bool)
    (inv : Inverter) (x : List Bool) (k : ℕ) :
    (ProbComp.eval (invTrial m eval inv x k) true).toReal ≤
      ((preimageFinset (m x.length) (eval x.length) x).card : ℝ) / (2 : ℝ) ^ k := by
  let n := x.length
  have hsplit : ProbComp.eval (invTrial m eval inv x k) true =
      ∑' H : List Bool, BitString.uniformList (k * m n) H *
        ∑' y : List Bool, BitString.uniformList k y *
          (ProbComp.eval (inv n (wrapTuple k x H y))).toOuterMeasure
            {cand | checkCand m eval n k x H y cand = true} := by
    simp only [invTrial, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_map]
    have h := BitString.uniformList_bind_split (k * m n) k (fun H y =>
      (ProbComp.eval (inv n (wrapTuple k x H y))).map (checkCand m eval n k x H y))
    have h_eq := congrArg (fun p => p true) h
    rw [h_eq]
    simp only [PMF.bind_apply, PMF.map_apply,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_congr fun H => congrArg _ (tsum_congr fun y => congrArg _
      (tsum_congr fun cand => ?_))
    by_cases hc : checkCand m eval n k x H y cand = true
    · simp [hc, Set.indicator_of_mem]
    · simp [hc, Set.indicator_of_notMem]
  have hle_enn : ProbComp.eval (invTrial m eval inv x k) true ≤
      ((preimageFinset (m n) (eval n) x).card : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ k) := by
    rw [hsplit]
    calc ∑' H : List Bool, BitString.uniformList (k * m n) H *
          ∑' y : List Bool, BitString.uniformList k y *
            (ProbComp.eval (inv n (wrapTuple k x H y))).toOuterMeasure
              {cand | checkCand m eval n k x H y cand = true}
        ≤ ∑' H : List Bool, BitString.uniformList (k * m n) H *
            (((preimageFinset (m n) (eval n) x).card : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ k)) := by
          refine tsum_le_tsum fun H => ?_
          gcongr
          let img : Finset (List Bool) := (preimageFinset (m n) (eval n) x).image fun r =>
            BitString.LinearHash.wordHash k H (List.ofFn r)
          have hy_le : ∀ y : List Bool,
              BitString.uniformList k y *
                (ProbComp.eval (inv n (wrapTuple k x H y))).toOuterMeasure
                  {cand | checkCand m eval n k x H y cand = true} ≤
              BitString.uniformList k y * (img : Set (List Bool)).indicator 1 y := by
            intro y
            by_cases hy : y ∈ img
            · rw [Set.indicator_of_mem (by exact hy), Pi.one_apply, mul_one]
              simpa only [mul_one] using mul_le_mul_right (PMF.toOuterMeasure_le_one _ _) _
            · rw [Set.indicator_of_notMem (by exact hy), mul_zero]
              have hempty : {cand | checkCand m eval n k x H y cand = true} = ∅ := by
                ext cand
                simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, checkCand,
                  decide_eq_true_eq]
                rintro ⟨hev, hwh⟩
                apply hy
                refine Finset.mem_image.mpr
                  ⟨BitString.ofList (m n) (extractR m n (cand.take (coreInLen m n))), ?_, ?_⟩
                · simp only [preimageFinset, Finset.mem_filter, Finset.mem_univ, true_and]
                  rwa [BitString.ofFn_ofList (length_extractR m n _)]
                · rwa [BitString.ofFn_ofList (length_extractR m n _)]
              rw [hempty, MeasureTheory.measure_empty, mul_zero]
          calc ∑' y : List Bool, BitString.uniformList k y * _
              ≤ ∑' y : List Bool, BitString.uniformList k y *
                  (img : Set (List Bool)).indicator 1 y :=
                tsum_le_tsum hy_le
            _ = (BitString.uniformList k).toOuterMeasure img :=
                  (Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator _ _).symm
            _ ≤ (img.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ k) :=
                  BitString.toOuterMeasure_uniformList_finset_le k img
            _ ≤ ((preimageFinset (m n) (eval n) x).card : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ k) := by
                  gcongr; exact Finset.card_image_le
      _ = ((preimageFinset (m n) (eval n) x).card : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ k) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hfin : ((preimageFinset (m n) (eval n) x).card : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ k) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.div_ne_top ENNReal.one_ne_top (by positivity))
  have hreal := ENNReal.toReal_mono hfin hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, mul_one_div] at hreal
  exact hreal

/-- Real-hash trial for explicit parameter `n`, level `k`, and image `x`: sample `r` uniformly from
`preimageFinset (m n) (eval n) x`, hash `r` with a fresh `k × m n` matrix, and run `inv n`. -/
private noncomputable def realHashTrial (m : ℕ → ℕ) (eval : ℕ → List Bool → List Bool)
    (inv : Inverter) (n k : ℕ) (x : List Bool)
    (hne : (preimageFinset (m n) (eval n) x).Nonempty) : PMF Bool :=
  let U_x : PMF (BitString (m n)) := PMF.uniformOfFinset _ hne
  ((U_x.map List.ofFn).bind fun r => ProbComp.eval (BitString.LinearHash.extract k r)).bind
    fun hy =>
      let H := hy.take (k * m n)
      let y := hy.drop (k * m n)
      (ProbComp.eval (inv n (wrapTuple k x H y))).map (checkCand m eval n k x H y)

private theorem pmf_bool_sum_toReal (p : PMF Bool) :
    (p true).toReal + (p false).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at h
  have h' := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'

/-- **Leftover-hash lower tail**: for any `x` of length `n` with `64 * 2^k ≤ M_x`, the acceptance
probability of `invTrial` is within `1 / 16` of `realHashTrial`. -/
private theorem invTrial_ge_realHashTrial_sub (m : ℕ → ℕ) (eval : ℕ → List Bool → List Bool)
    (inv : Inverter) {n : ℕ} (x : List Bool) (hxlen : x.length = n) (k : ℕ)
    (hne : (preimageFinset (m n) (eval n) x).Nonempty)
    (hcard : 64 * 2 ^ k ≤ (preimageFinset (m n) (eval n) x).card) :
    (realHashTrial m eval inv n k x hne true).toReal - 1 / 16 ≤
      (ProbComp.eval (invTrial m eval inv x k) true).toReal := by
  let U_x : PMF (BitString (m n)) := PMF.uniformOfFinset _ hne
  let test : List Bool → PMF Bool := fun hy =>
    let H := hy.take (k * m n)
    let y := hy.drop (k * m n)
    (ProbComp.eval (inv n (wrapTuple k x H y))).map (checkCand m eval n k x H y)
  have hdist := BitString.LinearHash.extract_dist_bind_le (m := k) U_x test
  have hcp : Cslib.Probability.PMF.collisionProbability U_x ≤
      1 / ((preimageFinset (m n) (eval n) x).card : ℝ) := by
    have h1 := Cslib.Probability.PMF.collisionProbability_le_rpow_neg_minEntropy U_x
    rw [Cslib.Probability.PMF.minEntropy_uniformOfFinset _ hne, Real.rpow_neg zero_le_two,
      Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast hne.card_pos)] at h1
    rwa [one_div]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ k * Cslib.Probability.PMF.collisionProbability U_x) / 2 ≤
      1 / 16 := by
    have hprod :
        (2 : ℝ) ^ k * Cslib.Probability.PMF.collisionProbability U_x ≤ (1 / 8 : ℝ) ^ 2 := by
      have hcR : (64 : ℝ) * (2 : ℝ) ^ k ≤ ((preimageFinset (m n) (eval n) x).card : ℝ) := by
        exact_mod_cast hcard
      have hcpos : (0 : ℝ) < ((preimageFinset (m n) (eval n) x).card : ℝ) := by
        exact_mod_cast hne.card_pos
      calc (2 : ℝ) ^ k * Cslib.Probability.PMF.collisionProbability U_x
          ≤ (2 : ℝ) ^ k * (1 / ((preimageFinset (m n) (eval n) x).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hcp (by positivity)
        _ = (2 : ℝ) ^ k / ((preimageFinset (m n) (eval n) x).card : ℝ) := by ring
        _ ≤ (1 / 8 : ℝ) ^ 2 := by rw [div_le_iff₀ hcpos]; linarith
    have hsq := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_sq (by norm_num)] at hsq
    linarith
  have hinv_eq : ProbComp.eval (invTrial m eval inv x k) =
      (BitString.uniformList (k * m n + k)).bind test := by
    simp only [invTrial, hxlen, test, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_map]
  have hreal_eq : realHashTrial m eval inv n k x hne =
      ((U_x.map List.ofFn).bind fun r =>
        ProbComp.eval (BitString.LinearHash.extract k r)).bind test := rfl
  have habs : |(realHashTrial m eval inv n k x hne true).toReal -
      (ProbComp.eval (invTrial m eval inv x k) true).toReal| ≤
      dist (realHashTrial m eval inv n k x hne) (ProbComp.eval (invTrial m eval inv x k)) := by
    rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_bool]
    have h1 := pmf_bool_sum_toReal (realHashTrial m eval inv n k x hne)
    have h2 := pmf_bool_sum_toReal (ProbComp.eval (invTrial m eval inv x k))
    have hfalse : |(realHashTrial m eval inv n k x hne false).toReal -
        (ProbComp.eval (invTrial m eval inv x k) false).toReal| =
        |(realHashTrial m eval inv n k x hne true).toReal -
          (ProbComp.eval (invTrial m eval inv x k) true).toReal| := by
      rw [show (realHashTrial m eval inv n k x hne false).toReal -
          (ProbComp.eval (invTrial m eval inv x k) false).toReal =
          -((realHashTrial m eval inv n k x hne true).toReal -
            (ProbComp.eval (invTrial m eval inv x k) true).toReal) by linarith, abs_neg]
    linarith
  rw [← hreal_eq, ← hinv_eq] at hdist
  linarith [(abs_sub_le_iff.mp (habs.trans (hdist.trans hsqrt))).1]

private theorem pmf_bind_congr_on_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(p.apply_eq_zero_iff a).mpr ha, zero_mul, zero_mul]

/-- Failure probability in `familyInversionGame` lower-bounds the `D_n`-weighted average failure of
`realHashTrial` at any fixed level `k ≤ m n`, scaled by `1 / (2 * (m n + 1))`. -/
private theorem weighted_realHash_fail_le {m : ℕ → ℕ} {eval : ℕ → List Bool → List Bool}
    {inv : Inverter} {n k : ℕ} (hk : k ≤ m n) :
    (∑' x : List Bool, (((BitString.uniformList (m n)).map (eval n)) x).toReal *
      if hne : (preimageFinset (m n) (eval n) x).Nonempty then
        (realHashTrial m eval inv n k x hne false).toReal
      else 0) ≤
    (2 * (m n + 1 : ℝ)) *
      (1 - (Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame (coreInLen m) (hashSampleCore m eval) inv n)) : ℝ)) := by
  let D_n := (BitString.uniformList (m n)).map (eval n)
  let B := kBitsLen m n
  have hk_lt : k < 2 ^ B := by
    have hle : m n + 1 ≤ 2 ^ B := Nat.le_pow_clog one_lt_two (m n + 1)
    omega
  have h2B_le : 2 ^ B ≤ 2 * (m n + 1) := by
    have hB_def : B = Nat.clog 2 (m n + 1) := rfl
    rcases Nat.eq_zero_or_pos B with hB0 | hBpos
    · rw [hB0]; omega
    · have hlt : 2 ^ (B - 1) < m n + 1 :=
        (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
      have hpow : 2 ^ B = 2 * 2 ^ (B - 1) := by
        conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  obtain ⟨uK, huK⟩ := BitString.exists_binaryValue_eq hk_lt
  let kWord : List Bool := List.ofFn uK
  have hkWord_len : kWord.length = B := List.length_ofFn
  have hgame_fail : 1 - (Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame (coreInLen m) (hashSampleCore m eval) inv n)) : ℝ) =
      (ProbComp.eval (OneWayReindex.familyInversionGame (coreInLen m)
        (hashSampleCore m eval) inv n) false).toReal := by
    have hsum := pmf_bool_sum_toReal (ProbComp.eval (OneWayReindex.familyInversionGame
      (coreInLen m) (hashSampleCore m eval) inv n))
    have hsucc := Game.coe_succProbability (ProbComp.eval (OneWayReindex.familyInversionGame
      (coreInLen m) (hashSampleCore m eval) inv n))
    linarith
  rw [hgame_fail]
  -- Define the per-`(r, H)` check trial.
  let trialRH (r : BitString (m n)) (H : BitString (k * m n)) : PMF Bool :=
    let x := eval n (List.ofFn r)
    let Hlist := List.ofFn H
    let y := BitString.LinearHash.wordHash k Hlist (List.ofFn r)
    (ProbComp.eval (inv n (wrapTuple k x Hlist y))).map (checkCand m eval n k x Hlist y)
  have hgame_ge : ((1 : ℝ≥0∞) / 2 ^ B) *
      ((PMF.uniformOfFintype (BitString (m n))).bind fun r =>
        (PMF.uniformOfFintype (BitString (k * m n))).bind fun H => trialRH r H) false ≤
      ProbComp.eval (OneWayReindex.familyInversionGame (coreInLen m)
        (hashSampleCore m eval) inv n) false := by
    unfold OneWayReindex.familyInversionGame
    simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
    have hlen_eq : coreInLen m n = B + (m n + m n * m n + (n + 1)) := by
      unfold coreInLen B; omega
    have hsplit1 := BitString.uniformList_bind_split B (m n + m n * m n + (n + 1)) (fun kb rest =>
      (ProbComp.eval (inv n (hashSampleCore m eval n (kb ++ rest)))).bind fun cand =>
        PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
          hashSampleCore m eval n (kb ++ rest)))
    have hgame_rw : ((BitString.uniformList (coreInLen m n)).bind fun input =>
        (ProbComp.eval (inv n (hashSampleCore m eval n input))).bind fun cand =>
          PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
            hashSampleCore m eval n input)) false =
        ((BitString.uniformList B).bind fun kb =>
          (BitString.uniformList (m n + m n * m n + (n + 1))).bind fun rest =>
            (ProbComp.eval (inv n (hashSampleCore m eval n (kb ++ rest)))).bind fun cand =>
              PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
                hashSampleCore m eval n (kb ++ rest))) false := by
      have hcongr : (BitString.uniformList (B + (m n + m n * m n + (n + 1)))).bind
          (fun input => (ProbComp.eval (inv n (hashSampleCore m eval n input))).bind fun cand =>
            PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
              hashSampleCore m eval n input)) =
          (BitString.uniformList (B + (m n + m n * m n + (n + 1)))).bind
          (fun input => (ProbComp.eval (inv n (hashSampleCore m eval n
            (input.take B ++ input.drop B)))).bind fun cand =>
              PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
                hashSampleCore m eval n (input.take B ++ input.drop B))) := by
        refine congrArg _ (funext fun input => ?_)
        rw [List.take_append_drop]
      have hpmf : ((BitString.uniformList (coreInLen m n)).bind fun input =>
          (ProbComp.eval (inv n (hashSampleCore m eval n input))).bind fun cand =>
            PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
              hashSampleCore m eval n input)) =
          ((BitString.uniformList B).bind fun kb =>
            (BitString.uniformList (m n + m n * m n + (n + 1))).bind fun rest =>
              (ProbComp.eval (inv n (hashSampleCore m eval n (kb ++ rest)))).bind fun cand =>
                PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
                  hashSampleCore m eval n (kb ++ rest))) := by
        calc _ = (BitString.uniformList (B + (m n + m n * m n + (n + 1)))).bind fun input =>
              (ProbComp.eval (inv n (hashSampleCore m eval n input))).bind fun cand =>
                PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
                  hashSampleCore m eval n input) := by rw [← hlen_eq]
          _ = _ := hcongr.trans hsplit1
      exact congrArg (fun p => p false) hpmf
    rw [hgame_rw, PMF.bind_apply]
    refine (le_tsum _ kWord).trans' ?_
    have hkWord_mass : BitString.uniformList B kWord = (1 : ℝ≥0∞) / 2 ^ B := by
      have h1 := BitString.uniformList_map_apply id B kWord
      simp only [PMF.map_id, id_eq] at h1
      rw [h1]
      have hcard : (Finset.univ.filter fun r : Fin B → Bool => List.ofFn r = kWord).card = 1 := by
        rw [Finset.card_eq_one]
        exact ⟨uK, by ext r; simp [kWord, List.ofFn_injective.eq_iff]⟩
      rw [hcard, Nat.cast_one]
    rw [hkWord_mass]
    gcongr
    have hkm_le : k * m n ≤ m n * m n := Nat.mul_le_mul_right (m n) hk
    have hrest_len : m n + m n * m n + (n + 1) =
        m n + (k * m n + (m n * m n - k * m n + (n + 1))) := by omega
    rw [hrest_len]
    have hsp2 := BitString.uniformList_bind_split (m n)
      (k * m n + (m n * m n - k * m n + (n + 1))) (fun r rest2 =>
        (ProbComp.eval (inv n (hashSampleCore m eval n (kWord ++ (r ++ rest2))))).bind fun cand =>
          PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
            hashSampleCore m eval n (kWord ++ (r ++ rest2))))
    have hcongr2 : (BitString.uniformList (m n + (k * m n + (m n * m n - k * m n + (n + 1))))).bind
        (fun rest => (ProbComp.eval (inv n (hashSampleCore m eval n (kWord ++ rest)))).bind
          fun cand => PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
            hashSampleCore m eval n (kWord ++ rest))) =
        (BitString.uniformList (m n)).bind fun r =>
          (BitString.uniformList (k * m n + (m n * m n - k * m n + (n + 1)))).bind fun rest2 =>
            (ProbComp.eval (inv n (hashSampleCore m eval n (kWord ++ (r ++ rest2))))).bind
              fun cand => PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
                hashSampleCore m eval n (kWord ++ (r ++ rest2))) := by
      rw [← hsp2]; refine congrArg _ (funext fun rest => by rw [List.take_append_drop])
    dsimp only
    rw [hcongr2]
    have hcongr3 : ∀ r : List Bool, r.length = m n →
        ((BitString.uniformList (k * m n + (m n * m n - k * m n + (n + 1)))).bind fun rest2 =>
          (ProbComp.eval (inv n (hashSampleCore m eval n (kWord ++ (r ++ rest2))))).bind
            fun cand => PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
              hashSampleCore m eval n (kWord ++ (r ++ rest2)))) =
        (BitString.uniformList (k * m n)).bind fun H =>
          (ProbComp.eval (inv n (wrapTuple k (eval n r) H
            (BitString.LinearHash.wordHash k H r)))).bind fun cand =>
            PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
              wrapTuple k (eval n r) H (BitString.LinearHash.wordHash k H r)) := by
      intro r hr
      have hsp3 := BitString.uniformList_bind_split (k * m n)
        (m n * m n - k * m n + (n + 1)) (fun H tail =>
          (ProbComp.eval (inv n (hashSampleCore m eval n (kWord ++ (r ++ (H ++ tail)))))).bind
            fun cand => PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
              hashSampleCore m eval n (kWord ++ (r ++ (H ++ tail)))))
      have h1 : (BitString.uniformList (k * m n + (m n * m n - k * m n + (n + 1)))).bind
          (fun rest2 =>
            (ProbComp.eval (inv n (hashSampleCore m eval n (kWord ++ (r ++ rest2))))).bind
            fun cand => PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
              hashSampleCore m eval n (kWord ++ (r ++ rest2)))) =
          (BitString.uniformList (k * m n)).bind fun H =>
            (BitString.uniformList (m n * m n - k * m n + (n + 1))).bind fun tail =>
              (ProbComp.eval (inv n (hashSampleCore m eval n (kWord ++ (r ++ (H ++ tail)))))).bind
                fun cand => PMF.pure (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
                  hashSampleCore m eval n (kWord ++ (r ++ (H ++ tail)))) := by
        rw [← hsp3]; refine congrArg _ (funext fun rest2 => by rw [List.take_append_drop])
      rw [h1]
      refine pmf_bind_congr_on_support _ _ _ fun H hH => ?_
      have hHlen : H.length = k * m n := BitString.length_of_mem_support_uniformList hH
      have hcore_eq : ∀ tail ∈ (BitString.uniformList (m n * m n - k * m n + (n + 1))).support,
          hashSampleCore m eval n (kWord ++ (r ++ (H ++ tail))) =
            wrapTuple k (eval n r) H (BitString.LinearHash.wordHash k H r) := by
        intro tail _
        unfold hashSampleCore
        have hKeq : extractK m n (kWord ++ (r ++ (H ++ tail))) = k := by
          unfold extractK
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
            huK, Nat.min_eq_right hk]
        have hReq : extractR m n (kWord ++ (r ++ (H ++ tail))) = r := by
          rw [extractR_of_length (by simp [hkWord_len, hr]; omega),
            List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
            List.nil_append, List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega)]
        have hHeq : extractH m n (kWord ++ (r ++ (H ++ tail))) = H := by
          unfold extractH
          rw [hKeq, ← List.append_assoc,
            List.drop_append_of_le_length (by simp [hkWord_len, hr, B]),
            List.drop_of_length_le (by simp [hkWord_len, hr, B]), List.nil_append,
            List.take_take, Nat.min_eq_left hkm_le, List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega)]
        rw [hKeq, hReq, hHeq]
      rw [pmf_bind_congr_on_support _ _ _ fun tail htail => by rw [hcore_eq tail htail]]
      exact PMF.bind_const _ _
    rw [pmf_bind_congr_on_support _ _ _ fun r hr =>
      hcongr3 r (BitString.length_of_mem_support_uniformList hr)]
    simp only [trialRH, BitString.uniformList, PMF.bind_map, Function.comp_def]
    simp only [PMF.bind_apply, PMF.map]
    refine tsum_le_tsum fun r => mul_le_mul_right ?_ _
    refine tsum_le_tsum fun H => mul_le_mul_right ?_ _
    refine tsum_le_tsum fun cand => mul_le_mul_right ?_ _
    simp only [PMF.pure_apply]
    unfold checkCand
    by_cases hcond : eval n (extractR m n (cand.take (coreInLen m n))) = eval n (List.ofFn r) ∧
        BitString.LinearHash.wordHash k (List.ofFn H)
          (extractR m n (cand.take (coreInLen m n))) =
        BitString.LinearHash.wordHash k (List.ofFn H) (List.ofFn r)
    · simp [hcond]
    · have hneq : (hashSampleCore m eval n (cand.take (coreInLen m n)) ==
          wrapTuple k (eval n (List.ofFn r)) (List.ofFn H)
            (BitString.LinearHash.wordHash k (List.ofFn H) (List.ofFn r))) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        unfold hashSampleCore at heq
        rw [wrapTuple_inj] at heq
        obtain ⟨hk', hev', hH', hwh'⟩ := heq
        rw [hk', hH'] at hwh'
        exact hcond ⟨hev', hwh'⟩
      simp only [hneq, ↓reduceIte]
      exact PMF.coe_le_one _ _
  -- Express the LHS sum over `x` as the exact same expectation over `(r, H)`.
  have hlhs_eq :
      (∑' x : List Bool, (D_n x).toReal *
        if hne : (preimageFinset (m n) (eval n) x).Nonempty then
          (realHashTrial m eval inv n k x hne false).toReal
        else 0) =
      (((PMF.uniformOfFintype (BitString (m n))).bind fun r =>
        (PMF.uniformOfFintype (BitString (k * m n))).bind fun H => trialRH r H) false).toReal := by
    let P (r : BitString (m n)) : ℝ :=
      (((PMF.uniformOfFintype (BitString (k * m n))).bind fun H => trialRH r H) false).toReal
    have hrhs_sum : (((PMF.uniformOfFintype (BitString (m n))).bind fun r =>
          (PMF.uniformOfFintype (BitString (k * m n))).bind fun H => trialRH r H) false).toReal =
        ∑ r : BitString (m n), ((1 : ℝ) / (2 : ℝ) ^ m n) * P r := by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, one_div]
    rw [hrhs_sum]
    let imgX : Finset (List Bool) :=
      Finset.univ.image fun r : BitString (m n) => eval n (List.ofFn r)
    rw [tsum_eq_sum (s := imgX) (fun x hx => by
      have hnot : ¬ (preimageFinset (m n) (eval n) x).Nonempty := by
        rintro ⟨r, hr⟩
        simp only [preimageFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact hx (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
      simp [hnot])]
    have hfib : (∑ r : BitString (m n), ((1 : ℝ) / (2 : ℝ) ^ m n) * P r) =
        ∑ x ∈ imgX, ∑ r ∈ preimageFinset (m n) (eval n) x, ((1 : ℝ) / (2 : ℝ) ^ m n) * P r := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => eval n (List.ofFn r))
        (fun r _ => Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)]
      rfl
    rw [hfib]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp hx
    have hne : (preimageFinset (m n) (eval n) x).Nonempty :=
      ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
    simp only [hne, ↓reduceDIte]
    have hDx : (D_n x).toReal = ((preimageFinset (m n) (eval n) x).card : ℝ) / (2 : ℝ) ^ m n :=
      map_uniformList_toReal_eq_card (m n) (eval n) x
    have htrial_eq : (realHashTrial m eval inv n k x hne false).toReal =
        (∑ r ∈ preimageFinset (m n) (eval n) x, P r) /
          ((preimageFinset (m n) (eval n) x).card : ℝ) := by
      unfold realHashTrial
      simp only [PMF.bind_map, Function.comp_def, PMF.bind_bind]
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      have hterm : ∀ r : BitString (m n),
          ((PMF.uniformOfFinset (preimageFinset (m n) (eval n) x) hne r) *
            ((ProbComp.eval (BitString.LinearHash.extract k (List.ofFn r))).bind fun hy =>
              (ProbComp.eval (inv n (wrapTuple k x (hy.take (k * m n)) (hy.drop (k * m n))))).map
                (checkCand m eval n k x (hy.take (k * m n)) (hy.drop (k * m n)))) false).toReal =
          if r ∈ preimageFinset (m n) (eval n) x then
            P r / ((preimageFinset (m n) (eval n) x).card : ℝ)
          else 0 := by
        intro r
        by_cases hr : r ∈ preimageFinset (m n) (eval n) x
        · have hevr : eval n (List.ofFn r) = x := (Finset.mem_filter.mp hr).2
          rw [ENNReal.toReal_mul, PMF.uniformOfFinset_apply, ite_eq_left hr, ite_eq_left hr,
            ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
          congr 1
          rw [BitString.LinearHash.eval_extract_ofFn, PMF.bind_map]
          have hlaw_eq : ((PMF.uniformOfFintype (BitString (k * m n))).bind
              ((fun hy => (ProbComp.eval (inv n (wrapTuple k x (hy.take (k * m n))
                  (hy.drop (k * m n))))).map
                (checkCand m eval n k x (hy.take (k * m n)) (hy.drop (k * m n)))) ∘
              fun seed => List.ofFn seed ++ List.ofFn (BitString.LinearHash.hash
                (BitString.blocksEquiv (m := k) (k := m n) seed) r))) =
              (PMF.uniformOfFintype (BitString (k * m n))).bind fun H => trialRH r H := by
            refine congrArg _ (funext fun seed => ?_)
            dsimp only [Function.comp_def, trialRH]
            have htk : (List.ofFn seed ++ List.ofFn (BitString.LinearHash.hash
                (BitString.blocksEquiv (m := k) (k := m n) seed) r)).take (k * m n) =
                List.ofFn seed := by
              rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
            have hdr : (List.ofFn seed ++ List.ofFn (BitString.LinearHash.hash
                (BitString.blocksEquiv (m := k) (k := m n) seed) r)).drop (k * m n) =
                BitString.LinearHash.wordHash k (List.ofFn seed) (List.ofFn r) := by
              rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
                List.nil_append, BitString.LinearHash.wordHash_eq_ofFn, BitString.ofList_ofFn]
              rfl
            rw [htk, hdr, hevr]
          rw [hlaw_eq]
        · rw [ENNReal.toReal_mul, PMF.uniformOfFinset_apply, ite_eq_right hr, ite_eq_right hr,
            ENNReal.toReal_zero, zero_mul]
      rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
    rw [hDx, htrial_eq, ← Finset.mul_sum]
    have hcard_ne : ((preimageFinset (m n) (eval n) x).card : ℝ) ≠ 0 := by
      exact_mod_cast hne.card_pos.ne'
    field_simp
  change (∑' x : List Bool, (D_n x).toReal * _) ≤ _
  rw [hlhs_eq]
  have hreal_ge := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hgame_ge
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat] at hreal_ge
  have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2B_leR : (2 : ℝ) ^ B ≤ 2 * (m n + 1 : ℝ) := by exact_mod_cast h2B_le
  rw [one_div, inv_mul_le_iff₀ h2B_pos] at hreal_ge
  exact hreal_ge.trans (mul_le_mul_of_nonneg_right h2B_leR ENNReal.toReal_nonneg)

/-- Elementary Hoeffding decay for `estTrials`:
`exp (-estTrials m q n / 8) ≤ 1 / (4 * (m n + 2) * (n + 2)^(q + 1))`. -/
private theorem exp_neg_estTrials_le (m : ℕ → ℕ) (q n : ℕ) :
    Real.exp (-(estTrials m q n : ℝ) / 8) ≤
      1 / (4 * ((m n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (q + 1)) := by
  have hpow_ge : ∀ a : ℕ, (a : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 a + 1) := fun a => by
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two a).le
  have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  let E : ℕ := (q + 1) * (Nat.log 2 (n + 2) + 1) + (Nat.log 2 (m n + 2) + 1) + 4
  have hT : (estTrials m q n : ℝ) / 8 = 2 * (E : ℝ) := by
    dsimp only [estTrials, E]; push_cast; ring
  rw [neg_div, hT, Real.exp_neg]
  have hdenom : 4 * ((m n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (q + 1) ≤ Real.exp (2 * (E : ℝ)) := by
    have h1 : ((n + 2 : ℕ) : ℝ) ^ (q + 1) ≤ (2 : ℝ) ^ ((q + 1) * (Nat.log 2 (n + 2) + 1)) := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (hpow_ge (n + 2)) (q + 1)
    have h2 : ((m n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (m n + 2) + 1) := hpow_ge (m n + 2)
    have hprod : 4 * ((m n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (q + 1) ≤ (2 : ℝ) ^ E := by
      have hE : (2 : ℝ) ^ E = (2 : ℝ) ^ 4 * (2 : ℝ) ^ (Nat.log 2 (m n + 2) + 1) *
          (2 : ℝ) ^ ((q + 1) * (Nat.log 2 (n + 2) + 1)) := by
        dsimp only [E]; rw [pow_add, pow_add]; ring
      rw [hE]
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
      exact mul_le_mul (mul_le_mul h4 h2 (by positivity) (by positivity)) h1
        (by positivity) (by positivity)
    have h2E : (2 : ℝ) ^ E ≤ Real.exp (2 * (E : ℝ)) := by
      calc (2 : ℝ) ^ E
          ≤ (Real.exp 1) ^ E := pow_le_pow_left₀ (by norm_num) h2_le_exp E
        _ = Real.exp (E : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ Real.exp (2 * (E : ℝ)) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) E])
    exact hprod.trans h2E
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) hdenom

/-- One-sided Hoeffding bound for `testLevel`: if `p ≤ 1 / 8`,
`Pr[testLevel = true] ≤ exp (-T / 8)`. -/
private theorem testLevel_true_le (m : ℕ → ℕ) (eval : ℕ → List Bool → List Bool)
    (inv : Inverter) (q : ℕ) (x : List Bool) (k : ℕ)
    (hp : (ProbComp.eval (invTrial m eval inv x k) true).toReal ≤ 1 / 8) :
    (ProbComp.eval (testLevel m eval inv q x k) true).toReal ≤
      Real.exp (-(estTrials m q x.length : ℝ) / 8) := by
  let T := estTrials m q x.length
  let prog := invTrial m eval inv x k
  have heq : ProbComp.eval (testLevel m eval inv q x k) true =
      (ProbComp.eval (OracleComp.countTrue T prog)).toOuterMeasure {c | T ≤ 2 * c} := by
    simp only [testLevel, T, prog, ProbComp.eval_map, PMF.map_apply,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_congr fun c => ?_
    by_cases h : T ≤ 2 * c
    · rw [Set.indicator_of_mem (s := {c | T ≤ 2 * c}) h, Pi.one_apply, mul_one,
        ite_eq_left (by simpa [T] using h)]
    · rw [Set.indicator_of_notMem (s := {c | T ≤ 2 * c}) h, mul_zero,
        ite_eq_right (by simpa [T] using h)]
  rw [heq, ProbComp.eval_countTrue, PMF.toOuterMeasure_map_apply]
  let score : Fin T → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ (i : Fin T) (b : Bool), b ∈ (ProbComp.eval prog).support →
      score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _; cases b <;> simp [score]
  have hmean : (∑ _i : Fin T, ∑ b : Bool, (ProbComp.eval prog b).toReal * score _i b) =
      (T : ℝ) * (ProbComp.eval prog true).toReal := by
    simp only [score, Fintype.sum_bool, ite_true, mul_one, Bool.false_eq_true, ite_false, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub : (fun bits : Fin T → Bool => ∑ i : Fin T, (bits i).toNat) ⁻¹' {c | T ≤ 2 * c} ⊆
      {bits : Fin T → Bool |
        (∑ i : Fin T, ∑ b : Bool, (ProbComp.eval prog b).toReal * score i b) +
          (Fintype.card (Fin T) : ℝ) * (1 / 4) ≤ ∑ i : Fin T, score i (bits i)} := by
    intro bits hbits
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbits ⊢
    rw [hmean, Fintype.card_fin]
    have hsum_eq : (∑ i : Fin T, score i (bits i)) = ((∑ i : Fin T, (bits i).toNat : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases bits i <;> simp [score]
    rw [hsum_eq]
    have hbitsR : (T : ℝ) ≤ 2 * ((∑ i : Fin T, (bits i).toNat : ℕ) : ℝ) := by exact_mod_cast hbits
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    nlinarith
  have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul
    (fun _ : Fin T => ProbComp.eval prog) score hscore (γ := 1 / 4) (by norm_num)
  have hexp : -2 * (Fintype.card (Fin T) : ℝ) * (1 / 4 : ℝ) ^ 2 = -(T : ℝ) / 8 := by
    rw [Fintype.card_fin]; ring
  rw [hexp] at hhoeff
  exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans hhoeff

/-- One-sided Hoeffding bound for `testLevel`: if `3 / 4 ≤ p`,
`Pr[testLevel = false] ≤ exp (-T / 8)`. -/
private theorem testLevel_false_le (m : ℕ → ℕ) (eval : ℕ → List Bool → List Bool)
    (inv : Inverter) (q : ℕ) (x : List Bool) (k : ℕ)
    (hp : (3 / 4 : ℝ) ≤ (ProbComp.eval (invTrial m eval inv x k) true).toReal) :
    (ProbComp.eval (testLevel m eval inv q x k) false).toReal ≤
      Real.exp (-(estTrials m q x.length : ℝ) / 8) := by
  let T := estTrials m q x.length
  let prog := invTrial m eval inv x k
  have heq : ProbComp.eval (testLevel m eval inv q x k) false =
      (ProbComp.eval (OracleComp.countTrue T prog)).toOuterMeasure {c | 2 * c < T} := by
    simp only [testLevel, T, prog, ProbComp.eval_map, PMF.map_apply,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_congr fun c => ?_
    by_cases h : 2 * c < T
    · rw [Set.indicator_of_mem (s := {c | 2 * c < T}) h, Pi.one_apply, mul_one,
        ite_eq_left (by simpa [T] using h)]
    · rw [Set.indicator_of_notMem (s := {c | 2 * c < T}) h, mul_zero,
        ite_eq_right (by simpa [T] using h)]
  rw [heq, ProbComp.eval_countTrue, PMF.toOuterMeasure_map_apply]
  let score : Fin T → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ (i : Fin T) (b : Bool), b ∈ (ProbComp.eval prog).support →
      score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _; cases b <;> simp [score]
  have hmean : (∑ _i : Fin T, ∑ b : Bool, (ProbComp.eval prog b).toReal * score _i b) =
      (T : ℝ) * (ProbComp.eval prog true).toReal := by
    simp only [score, Fintype.sum_bool, ite_true, mul_one, Bool.false_eq_true, ite_false, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub : (fun bits : Fin T → Bool => ∑ i : Fin T, (bits i).toNat) ⁻¹' {c | 2 * c < T} ⊆
      {bits : Fin T → Bool |
        ∑ i : Fin T, score i (bits i) ≤
          (∑ i : Fin T, ∑ b : Bool, (ProbComp.eval prog b).toReal * score i b) -
            (Fintype.card (Fin T) : ℝ) * (1 / 4)} := by
    intro bits hbits
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbits ⊢
    rw [hmean, Fintype.card_fin]
    have hsum_eq : (∑ i : Fin T, score i (bits i)) = ((∑ i : Fin T, (bits i).toNat : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases bits i <;> simp [score]
    rw [hsum_eq]
    have hbitsR : 2 * ((∑ i : Fin T, (bits i).toNat : ℕ) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast hbits.le
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    nlinarith
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (fun _ : Fin T => ProbComp.eval prog) score hscore (γ := 1 / 4) (by norm_num)
  have hexp : -2 * (Fintype.card (Fin T) : ℝ) * (1 / 4 : ℝ) ^ 2 = -(T : ℝ) / 8 := by
    rw [Fintype.card_fin]; ring
  rw [hexp] at hhoeff
  exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans hhoeff

/-- **Theorem 2** (`t:impag-levin`, `main.tex:173-179`; [IL89, IL90, IRS21]): assuming no uniform
one-way function exists, for every P-samplable ensemble `D` and every `q : ℕ`, there exist a
uniform strict PPT algorithm `A : List Bool → ProbComp ℕ` (outputting a dyadic exponent `s`
representing the probability estimate `2^(-s)`) and a constant `c > 1` (`c = 1024`) such that for
infinitely many `n`,
`Prob_{x ← D_n, s ← A(x)}[D_n(x) / c ≤ 2^(-s) ≤ D_n(x)] ≥ 1 - 1 / n^q`. -/
theorem impagliazzo_levin_approx (hNoOWF : ¬ ExistsOWF)
    {D : ℕ → PMF (List Bool)} (hD : IsPSamplable D) (q : ℕ) :
    ∃ (A : List Bool → ProbComp ℕ) (c : ℝ),
      IsPPTOn encBits encUnary A ∧ 1 < c ∧
        ∃ᶠ n : ℕ in atTop,
          1 - (1 : ℝ) / (n : ℝ) ^ q ≤
            (((D n).bind fun x => (ProbComp.eval (A x)).map fun s => (x, s)).toOuterMeasure
              {p | (D n p.1).toReal / c ≤ (2 : ℝ)⁻¹ ^ p.2 ∧
                (2 : ℝ)⁻¹ ^ p.2 ≤ (D n p.1).toReal}).toReal := by
  obtain ⟨hens, samp, hppt, hsamp⟩ := hD
  obtain ⟨c_s, d_s, evalRaw, hevalRaw, hlawRaw⟩ := hppt.exists_seeded_evaluator
  let m : ℕ → ℕ := fun n => c_s * (n + 1) ^ d_s + 1
  let eval : ℕ → List Bool → List Bool := fun n r => evalRaw n (r.take (c_s * (n + 1) ^ d_s))
  have hm_poly : ComputableInPolyTime m encUnary encUnary := by dsimp only [m]; fun_prop
  have heval_poly : ComputableInPolyTime (fun p : ℕ × List Bool => eval p.1 p.2)
      (encPair encUnary encBits) encBits := by
    dsimp only [eval]
    exact hevalRaw.comp ((ComputableInPolyTime.fst encUnary encBits).prod (by fun_prop))
  have hlaw : ∀ n, D n = (BitString.uniformList (m n)).map (eval n) := by
    intro n
    rw [← hsamp n, hlawRaw n]
    simp only [encUnary_apply, List.length_replicate, eval, m]
    rw [← BitString.uniformList_take (Nat.le_succ (c_s * (n + 1) ^ d_s)), PMF.map_comp]
    rfl
  let P : Polynomial ℕ :=
    Polynomial.C (32 * (c_s + 2) ^ 2) * (Polynomial.X + 1) ^ (2 * d_s + q)
  have hP_pos : ∀ n, 0 < P.eval n := fun n => by
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]; positivity
  have hP_ge : ∀ n, 32 * (m n + 1) ^ 2 * (n + 1) ^ q ≤ P.eval n := fun n => by
    simp only [P, m, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have h1 : c_s * (n + 1) ^ d_s + 2 ≤ (c_s + 2) * (n + 1) ^ d_s := by
      have hpow1 : 1 ≤ (n + 1) ^ d_s := Nat.one_le_pow d_s (n + 1) (Nat.succ_pos n)
      nlinarith
    have h2 : (c_s * (n + 1) ^ d_s + 1 + 1) ^ 2 ≤ ((c_s + 2) * (n + 1) ^ d_s) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    calc 32 * (c_s * (n + 1) ^ d_s + 1 + 1) ^ 2 * (n + 1) ^ q
        ≤ 32 * ((c_s + 2) * (n + 1) ^ d_s) ^ 2 * (n + 1) ^ q := by gcongr
      _ = 32 * (c_s + 2) ^ 2 * (n + 1) ^ (2 * d_s + q) := by
          rw [mul_pow, ← pow_mul, mul_comm d_s 2, pow_add]; ring
  have hNoWeak : ¬ WeakOneWay (OneWayReindex.reindex (coreInLen m) (hashSampleCore m eval)) :=
    fun hw => hNoOWF (exists_oneWay_iff_exists_weakOneWay.mpr ⟨_, hw⟩)
  have hInvEx : ∃ inv : Inverter, IsPPT encBits inv ∧
      ∃ᶠ n : ℕ in atTop,
        1 - 1 / ((P.eval n : ℕ) : ℝ) <
          (Game.succProbability (ProbComp.eval (OneWayReindex.familyInversionGame
            (coreInLen m) (hashSampleCore m eval) inv n)) : ℝ) := by
    by_contra hall
    push Not at hall
    exact hNoWeak (OneWayReindex.weakOneWay (isPolyTime_coreInLen hm_poly) (succ_le_coreInLen m)
      (isPolyTime_hashSampleCore hm_poly heval_poly) hP_pos hall)
  obtain ⟨inv, hinv_ppt, hfreq⟩ := hInvEx
  refine ⟨densityEstimator m eval inv q, 1024,
    isPPTOn_densityEstimator hm_poly heval_poly hinv_ppt q, by norm_num, ?_⟩
  refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hinv_n, hn1⟩ => ?_
  let GoodPair : Set (List Bool × ℕ) :=
    {p | (D n p.1).toReal / 1024 ≤ (2 : ℝ)⁻¹ ^ p.2 ∧ (2 : ℝ)⁻¹ ^ p.2 ≤ (D n p.1).toReal}
  let Joint := (D n).bind fun x => (ProbComp.eval (densityEstimator m eval inv q x)).map fun s =>
    (x, s)
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl Joint GoodPair
  change 1 - (1 : ℝ) / (n : ℝ) ^ q ≤ (Joint.toOuterMeasure GoodPair).toReal
  suffices hfail : (Joint.toOuterMeasure GoodPairᶜ).toReal ≤ (1 : ℝ) / (n : ℝ) ^ q by linarith
  let imgX : Finset (List Bool) :=
    Finset.univ.image fun r : BitString (m n) => eval n (List.ofFn r)
  have hD_fin : ∀ x ∉ imgX, D n x = 0 := by
    intro x hx
    rw [hlaw n, (PMF.apply_eq_zero_iff _ _).mpr]
    intro hs
    rw [PMF.mem_support_map_iff] at hs
    obtain ⟨r, hr, rfl⟩ := hs
    apply hx
    refine Finset.mem_image.mpr ⟨BitString.ofList (m n) r, Finset.mem_univ _, ?_⟩
    rw [BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hr)]
  let BadX : Set (List Bool) :=
    {x | ∃ (hne : (preimageFinset (m n) (eval n) x).Nonempty) (k : ℕ), k ≤ m n ∧
      (1 / 8 : ℝ) ≤ (realHashTrial m eval inv n k x hne false).toReal}
  -- Step 1: Markov + union bound gives `D n (BadX) ≤ 1 / (2 * (n + 1)^q)`.
  have hBadX_le : ((D n).toOuterMeasure BadX).toReal ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ q) := by
    let BadAt (k : ℕ) : Set (List Bool) :=
      {x | ∃ hne : (preimageFinset (m n) (eval n) x).Nonempty,
        (1 / 8 : ℝ) ≤ (realHashTrial m eval inv n k x hne false).toReal}
    have hsub : BadX ⊆ ⋃ k ∈ Finset.range (m n + 1), BadAt k := by
      rintro x ⟨hne, k, hk, hge⟩
      exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) ⟨hne, hge⟩
    have hBadAt_le : ∀ k ≤ m n, ((D n).toOuterMeasure (BadAt k)).toReal ≤
        16 * ((m n + 1 : ℕ) : ℝ) / ((P.eval n : ℕ) : ℝ) := by
      intro k hk
      have hw := weighted_realHash_fail_le (eval := eval) (inv := inv) hk
      have hfail_lt : 1 - (Game.succProbability (ProbComp.eval
          (OneWayReindex.familyInversionGame (coreInLen m) (hashSampleCore m eval) inv n)) : ℝ) ≤
          1 / ((P.eval n : ℕ) : ℝ) := by linarith
      have hw_le : (∑' x : List Bool, (D n x).toReal *
          if hne : (preimageFinset (m n) (eval n) x).Nonempty then
            (realHashTrial m eval inv n k x hne false).toReal
          else 0) ≤ 2 * ((m n + 1 : ℕ) : ℝ) / ((P.eval n : ℕ) : ℝ) := by
        rw [hlaw n]
        calc _ ≤ (2 * (m n + 1 : ℝ)) * (1 / ((P.eval n : ℕ) : ℝ)) :=
              hw.trans (mul_le_mul_of_nonneg_left hfail_lt (by positivity))
          _ = 2 * ((m n + 1 : ℕ) : ℝ) / ((P.eval n : ℕ) : ℝ) := by push_cast; ring
      have hmeas : ((D n).toOuterMeasure (BadAt k)).toReal =
          ∑ x ∈ imgX, if x ∈ BadAt k then (D n x).toReal else 0 := by
        rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
          tsum_eq_sum (s := imgX) (fun x hx => by simp [hD_fin x hx]),
          ENNReal.toReal_sum (fun x _ => by
            by_cases hx : x ∈ BadAt k
            · simp [Set.indicator_of_mem hx, PMF.apply_ne_top]
            · simp [Set.indicator_of_notMem hx])]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ BadAt k
        · simp [hx]
        · simp [hx]
      have hw_fin : (∑' x : List Bool, (D n x).toReal *
          if hne : (preimageFinset (m n) (eval n) x).Nonempty then
            (realHashTrial m eval inv n k x hne false).toReal
          else 0) =
          ∑ x ∈ imgX, (D n x).toReal *
            if hne : (preimageFinset (m n) (eval n) x).Nonempty then
              (realHashTrial m eval inv n k x hne false).toReal
            else 0 := by
        refine tsum_eq_sum fun x hx => ?_
        have hnot : ¬ (preimageFinset (m n) (eval n) x).Nonempty := by
          rintro ⟨r, hr⟩
          simp only [preimageFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact hx (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
        simp [hnot]
      rw [hmeas]
      have hmarkov : (1 / 8 : ℝ) * (∑ x ∈ imgX, if x ∈ BadAt k then (D n x).toReal else 0) ≤
          ∑ x ∈ imgX, (D n x).toReal *
            if hne : (preimageFinset (m n) (eval n) x).Nonempty then
              (realHashTrial m eval inv n k x hne false).toReal
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ BadAt k
        · obtain ⟨hne, hge⟩ := hx
          rw [ite_eq_left ⟨hne, hge⟩, dite_eq_left hne]
          nlinarith [ENNReal.toReal_nonneg (a := D n x)]
        · rw [ite_eq_right hx, mul_zero]
          split_ifs
          · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          · simp
      rw [hw_fin] at hw_le
      have hmul : 8 * (2 * ((m n + 1 : ℕ) : ℝ) / ((P.eval n : ℕ) : ℝ)) =
          16 * ((m n + 1 : ℕ) : ℝ) / ((P.eval n : ℕ) : ℝ) := by ring
      linarith
    have hunion : ((D n).toOuterMeasure BadX).toReal ≤
        ∑ k ∈ Finset.range (m n + 1), ((D n).toOuterMeasure (BadAt k)).toReal := by
      have h1 := MeasureTheory.measure_biUnion_finset_le (μ := (D n).toOuterMeasure)
        (Finset.range (m n + 1)) BadAt
      have hfin : (∑ k ∈ Finset.range (m n + 1), (D n).toOuterMeasure (BadAt k)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ => PMF.toOuterMeasure_ne_top _ _
      rw [← ENNReal.toReal_sum (fun _ _ => PMF.toOuterMeasure_ne_top _ _)]
      exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (D n) hsub).trans
        (ENNReal.toReal_mono hfin h1)
    calc ((D n).toOuterMeasure BadX).toReal
        ≤ ∑ k ∈ Finset.range (m n + 1), (16 * ((m n + 1 : ℕ) : ℝ) / ((P.eval n : ℕ) : ℝ)) :=
          hunion.trans (Finset.sum_le_sum fun k hk =>
            hBadAt_le k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      _ = 16 * ((m n + 1 : ℕ) : ℝ) ^ 2 / ((P.eval n : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ q) := by
          have hPposR : (0 : ℝ) < (P.eval n : ℕ) := by exact_mod_cast hP_pos n
          have hPgeR : (32 : ℝ) * ((m n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ q ≤
              ((P.eval n : ℕ) : ℝ) := by exact_mod_cast hP_ge n
          rw [div_le_div_iff₀ hPposR (by positivity)]; linarith
  -- Step 2: For `x ∈ (D n).support \ BadX`, Hoeffding union bound gives error ≤ `1 / (2*(n+1)^q)`.
  have hGoodX_err : ∀ x ∈ (D n).support, x ∉ BadX →
      ((ProbComp.eval (densityEstimator m eval inv q x)).toOuterMeasure
        {s | (x, s) ∉ GoodPair}).toReal ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ q) := by
    intro x hx hnotBad
    have hxlen : x.length = n := hens n x hx
    have hne : (preimageFinset (m n) (eval n) x).Nonempty := by
      rw [hlaw n, PMF.mem_support_map_iff] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      refine ⟨BitString.ofList (m n) r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hr)]
    let Mx := (preimageFinset (m n) (eval n) x).card
    have hMx_pos : 1 ≤ Mx := hne.card_pos
    have hDx : (D n x).toReal = (Mx : ℝ) / (2 : ℝ) ^ m n := by
      rw [hlaw n]; exact map_uniformList_toReal_eq_card (m n) (eval n) x
    let Pflags := Cslib.Probability.PMF.piFin fun j : Fin (m n + 1) =>
      ProbComp.eval (testLevel m eval inv q x j.val)
    have hdest : ProbComp.eval (densityEstimator m eval inv q x) =
        Pflags.map (fun v =>
          m n + 3 - Nat.findGreatest (fun k => (List.ofFn v).getD k false = true) (m n)) := by
      simp only [densityEstimator, hxlen, ProbComp.eval_map, ProbComp.eval_mapM_range, PMF.map_comp]
      rfl
    rw [hdest, PMF.toOuterMeasure_map_apply]
    let EvHi (j : Fin (m n + 1)) : Set (Fin (m n + 1) → Bool) :=
      {v | 8 * Mx ≤ 2 ^ j.val ∧ v j = true}
    let EvLo (j : Fin (m n + 1)) : Set (Fin (m n + 1) → Bool) :=
      {v | 64 * 2 ^ j.val ≤ Mx ∧ v j = false}
    have hsub : (fun v =>
        m n + 3 - Nat.findGreatest (fun k => (List.ofFn v).getD k false = true) (m n)) ⁻¹'
        {s | (x, s) ∉ GoodPair} ⊆
        (⋃ j : Fin (m n + 1), EvHi j) ∪ (⋃ j : Fin (m n + 1), EvLo j) := by
      intro v hv
      by_contra hnotU
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnotU
      obtain ⟨hnoHi, hnoLo⟩ := hnotU
      let kStar := Nat.findGreatest (fun k => (List.ofFn v).getD k false = true) (m n)
      have hkStar_le : kStar ≤ m n := Nat.findGreatest_le _
      have h2k_lt : 2 ^ kStar < 8 * Mx := by
        by_cases hex : ∃ k ≤ m n, 1 ≤ k ∧ (List.ofFn v).getD k false = true
        · obtain ⟨k₁, hk₁_le, _, hk₁_p⟩ := hex
          have hspec : (List.ofFn v).getD kStar false = true :=
            Nat.findGreatest_spec (P := fun k => (List.ofFn v).getD k false = true) hk₁_le hk₁_p
          have hv_true : v ⟨kStar, Nat.lt_succ_of_le hkStar_le⟩ = true := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
              dite_eq_left (Nat.lt_succ_of_le hkStar_le), Option.getD_some] at hspec
            exact hspec
          by_contra hge
          push Not at hge
          exact hnoHi ⟨kStar, Nat.lt_succ_of_le hkStar_le⟩ ⟨hge, hv_true⟩
        · have hk0 : kStar = 0 := by
            by_contra hpos
            have hspec : (List.ofFn v).getD kStar false = true :=
              Nat.findGreatest_eq_iff.mp rfl |>.2.1 (by omega)
            exact hex ⟨kStar, hkStar_le, by omega, hspec⟩
          rw [hk0]; omega
      have hMx_lt : Mx < 128 * 2 ^ kStar := by
        by_cases h64 : Mx < 64
        · have h1 : 1 ≤ 2 ^ kStar := Nat.one_le_two_pow
          omega
        · push Not at h64
          let k₀ := Nat.log 2 (Mx / 64)
          have h2k₀_le : 2 ^ k₀ ≤ Mx / 64 := Nat.pow_log_le_self 2 (by omega)
          have h64k₀ : 64 * 2 ^ k₀ ≤ Mx := by omega
          have hMx_le_2m : Mx ≤ 2 ^ m n := by
            have hc := Finset.card_le_univ (preimageFinset (m n) (eval n) x)
            simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hc
          have hk₀_le : k₀ ≤ m n :=
            (Nat.pow_le_pow_iff_right one_lt_two).mp (by omega)
          have hv_k₀ : v ⟨k₀, Nat.lt_succ_of_le hk₀_le⟩ = true := by
            by_contra hf
            exact hnoLo ⟨k₀, Nat.lt_succ_of_le hk₀_le⟩ ⟨h64k₀, Bool.eq_false_iff.mpr hf⟩
          have hget_k₀ : (List.ofFn v).getD k₀ false = true := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
              dite_eq_left (Nat.lt_succ_of_le hk₀_le), Option.getD_some]
            exact hv_k₀
          have hk₀_le_star : k₀ ≤ kStar := Nat.le_findGreatest hk₀_le hget_k₀
          have hlt_succ : Mx / 64 < 2 ^ (k₀ + 1) := Nat.lt_pow_succ_log_self one_lt_two (Mx / 64)
          have hpow_le : 2 ^ k₀ ≤ 2 ^ kStar := Nat.pow_le_pow_right (by omega) hk₀_le_star
          rw [pow_succ] at hlt_succ
          omega
      apply hv
      change (D n x).toReal / 1024 ≤ (2 : ℝ)⁻¹ ^ (m n + 3 - kStar) ∧
        (2 : ℝ)⁻¹ ^ (m n + 3 - kStar) ≤ (D n x).toReal
      have hpow_eq : (2 : ℝ)⁻¹ ^ (m n + 3 - kStar) = (2 : ℝ) ^ kStar / (8 * (2 : ℝ) ^ m n) := by
        rw [inv_pow, eq_div_iff (by positivity)]
        have hexp : (2 : ℝ) ^ kStar * (2 : ℝ) ^ (m n + 3 - kStar) = 8 * (2 : ℝ) ^ m n := by
          rw [← pow_add, show kStar + (m n + 3 - kStar) = m n + 3 by omega, pow_add]
          norm_num; ring
        rw [inv_mul_eq_iff_eq_mul₀ (by positivity)]
        linarith
      rw [hDx, hpow_eq]
      have h2k_ltR : (2 : ℝ) ^ kStar ≤ 8 * (Mx : ℝ) := by exact_mod_cast h2k_lt.le
      have hMx_ltR : (Mx : ℝ) ≤ 128 * (2 : ℝ) ^ kStar := by exact_mod_cast hMx_lt.le
      have hpos2m : (0 : ℝ) < (2 : ℝ) ^ m n := by positivity
      constructor
      · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    have hEvHi : ∀ j : Fin (m n + 1),
        (Pflags.toOuterMeasure (EvHi j)).toReal ≤ Real.exp (-(estTrials m q n : ℝ) / 8) := by
      intro j
      by_cases h8 : 8 * Mx ≤ 2 ^ j.val
      · have hmarg : Pflags.toOuterMeasure (EvHi j) =
            ProbComp.eval (testLevel m eval inv q x j.val) true := by
          have hmap := Cslib.Probability.PMF.piFin_map_eval
            (fun r : Fin (m n + 1) => ProbComp.eval (testLevel m eval inv q x r.val)) j
          have h1 : (Pflags.map fun v => v j).toOuterMeasure {true} =
              ProbComp.eval (testLevel m eval inv q x j.val) true := by
            rw [hmap, PMF.toOuterMeasure_apply_singleton]
          rw [← h1, PMF.toOuterMeasure_map_apply]
          congr 1; ext v; simp [EvHi, h8]
        have hest_eq : estTrials m q n = estTrials m q x.length := by rw [hxlen]
        rw [hmarg, hest_eq]
        refine testLevel_true_le m eval inv q x j.val ?_
        have hup := invTrial_true_le_card_div m eval inv x j.val
        rw [hxlen] at hup
        have h8R : (8 : ℝ) * (Mx : ℝ) ≤ (2 : ℝ) ^ j.val := by exact_mod_cast h8
        have hle18 : (Mx : ℝ) / (2 : ℝ) ^ j.val ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact hup.trans hle18
      · have hempty : EvHi j = ∅ := by ext v; simp [EvHi, h8]
        rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]; positivity
    have hEvLo : ∀ j : Fin (m n + 1),
        (Pflags.toOuterMeasure (EvLo j)).toReal ≤ Real.exp (-(estTrials m q n : ℝ) / 8) := by
      intro j
      by_cases h64 : 64 * 2 ^ j.val ≤ Mx
      · have hmarg : Pflags.toOuterMeasure (EvLo j) =
            ProbComp.eval (testLevel m eval inv q x j.val) false := by
          have hmap := Cslib.Probability.PMF.piFin_map_eval
            (fun r : Fin (m n + 1) => ProbComp.eval (testLevel m eval inv q x r.val)) j
          have h1 : (Pflags.map fun v => v j).toOuterMeasure {false} =
              ProbComp.eval (testLevel m eval inv q x j.val) false := by
            rw [hmap, PMF.toOuterMeasure_apply_singleton]
          rw [← h1, PMF.toOuterMeasure_map_apply]
          congr 1; ext v; simp [EvLo, h64]
        have hest_eq : estTrials m q n = estTrials m q x.length := by rw [hxlen]
        rw [hmarg, hest_eq]
        refine testLevel_false_le m eval inv q x j.val ?_
        have hlow := invTrial_ge_realHashTrial_sub m eval inv x hxlen j.val hne h64
        have hreal_fail_lt : (realHashTrial m eval inv n j.val x hne false).toReal < 1 / 8 := by
          by_contra hge
          push Not at hge
          exact hnotBad ⟨hne, j.val, Nat.lt_succ_iff.mp j.isLt, hge⟩
        have hsum1 := pmf_bool_sum_toReal (realHashTrial m eval inv n j.val x hne)
        linarith
      · have hempty : EvLo j = ∅ := by ext v; simp [EvLo, h64]
        rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]; positivity
    have hunion_enn : Pflags.toOuterMeasure
        ((⋃ j : Fin (m n + 1), EvHi j) ∪ (⋃ j : Fin (m n + 1), EvLo j)) ≤
        (∑ j : Fin (m n + 1), Pflags.toOuterMeasure (EvHi j)) +
          (∑ j : Fin (m n + 1), Pflags.toOuterMeasure (EvLo j)) := by
      refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ ?_)
      · have h1 : (⋃ j : Fin (m n + 1), EvHi j) = ⋃ j ∈ Finset.univ, EvHi j := by simp
        rw [h1]; exact MeasureTheory.measure_biUnion_finset_le _ _
      · have h1 : (⋃ j : Fin (m n + 1), EvLo j) = ⋃ j ∈ Finset.univ, EvLo j := by simp
        rw [h1]; exact MeasureTheory.measure_biUnion_finset_le _ _
    have hfin1 : (∑ j : Fin (m n + 1), Pflags.toOuterMeasure (EvHi j)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => PMF.toOuterMeasure_ne_top _ _
    have hfin2 : (∑ j : Fin (m n + 1), Pflags.toOuterMeasure (EvLo j)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => PMF.toOuterMeasure_ne_top _ _
    have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono Pflags hsub
    have hunion_real : (Pflags.toOuterMeasure
        ((⋃ j : Fin (m n + 1), EvHi j) ∪ (⋃ j : Fin (m n + 1), EvLo j))).toReal ≤
        (∑ j : Fin (m n + 1), (Pflags.toOuterMeasure (EvHi j)).toReal) +
          (∑ j : Fin (m n + 1), (Pflags.toOuterMeasure (EvLo j)).toReal) := by
      rw [← ENNReal.toReal_sum (fun _ _ => PMF.toOuterMeasure_ne_top _ _),
        ← ENNReal.toReal_sum (fun _ _ => PMF.toOuterMeasure_ne_top _ _),
        ← ENNReal.toReal_add hfin1 hfin2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hunion_enn
    calc (Pflags.toOuterMeasure _).toReal
        ≤ (∑ _j : Fin (m n + 1), Real.exp (-(estTrials m q n : ℝ) / 8)) +
            (∑ _j : Fin (m n + 1), Real.exp (-(estTrials m q n : ℝ) / 8)) :=
          hmono.trans (hunion_real.trans (add_le_add
            (Finset.sum_le_sum fun j _ => hEvHi j) (Finset.sum_le_sum fun j _ => hEvLo j)))
      _ = 2 * ((m n + 1 : ℕ) : ℝ) * Real.exp (-(estTrials m q n : ℝ) / 8) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * ((m n + 1 : ℕ) : ℝ) *
            (1 / (4 * ((m n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (q + 1))) := by
          gcongr; exact exp_neg_estTrials_le m q n
      _ ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ q) := by
          have hm1_le : ((m n + 1 : ℕ) : ℝ) ≤ ((m n + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_succ _
          have hn_le : ((n + 1 : ℕ) : ℝ) ^ q ≤ ((n + 2 : ℕ) : ℝ) ^ (q + 1) := by
            have h1 : ((n + 1 : ℕ) : ℝ) ^ q ≤ ((n + 2 : ℕ) : ℝ) ^ q :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ _) q
            have h2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
            calc ((n + 1 : ℕ) : ℝ) ^ q
                ≤ ((n + 2 : ℕ) : ℝ) ^ q := h1
              _ ≤ ((n + 2 : ℕ) : ℝ) ^ q * ((n + 2 : ℕ) : ℝ) :=
                le_mul_of_one_le_right (by positivity) h2
              _ = ((n + 2 : ℕ) : ℝ) ^ (q + 1) := (pow_succ _ _).symm
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul hm1_le hn_le (by positivity) (by positivity)
          linarith
  -- Step 3: Combine Step 1 and Step 2 on `Joint`.
  have hjoint_le : (Joint.toOuterMeasure GoodPairᶜ).toReal ≤
      ((D n).toOuterMeasure BadX).toReal + 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ q) := by
    have hJ_sum : (Joint.toOuterMeasure GoodPairᶜ).toReal =
        ∑ x ∈ imgX, (D n x).toReal *
          ((ProbComp.eval (densityEstimator m eval inv q x)).toOuterMeasure
            {s | (x, s) ∉ GoodPair}).toReal := by
      simp only [Joint, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
      rw [tsum_eq_sum (s := imgX) (fun x hx => by simp [hD_fin x hx]),
        ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.toOuterMeasure_ne_top _ _))]
      refine Finset.sum_congr rfl fun x _ => by rw [ENNReal.toReal_mul]; rfl
    have hBad_sum : ((D n).toOuterMeasure BadX).toReal =
        ∑ x ∈ imgX, if x ∈ BadX then (D n x).toReal else 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
        tsum_eq_sum (s := imgX) (fun x hx => by simp [hD_fin x hx]),
        ENNReal.toReal_sum (fun x _ => by
          by_cases hbx : x ∈ BadX
          · simp [Set.indicator_of_mem hbx, PMF.apply_ne_top]
          · simp [Set.indicator_of_notMem hbx])]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hbx : x ∈ BadX
      · simp [hbx]
      · simp [hbx]
    have hD_sum1 : ∑ x ∈ imgX, (D n x).toReal = 1 := by
      have h := (D n).tsum_coe
      rw [tsum_eq_sum (s := imgX) hD_fin] at h
      have h' := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
    rw [hJ_sum, hBad_sum]
    calc ∑ x ∈ imgX, (D n x).toReal *
          ((ProbComp.eval (densityEstimator m eval inv q x)).toOuterMeasure
            {s | (x, s) ∉ GoodPair}).toReal
        ≤ ∑ x ∈ imgX, ((if x ∈ BadX then (D n x).toReal else 0) +
            (D n x).toReal * (1 / (2 * ((n + 1 : ℕ) : ℝ) ^ q))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hsupp : x ∈ (D n).support
          · by_cases hbx : x ∈ BadX
            · rw [ite_eq_left hbx]
              have h1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one
                (ProbComp.eval (densityEstimator m eval inv q x)) {s | (x, s) ∉ GoodPair}
              have h0 : (0 : ℝ) ≤ (D n x).toReal * (1 / (2 * ((n + 1 : ℕ) : ℝ) ^ q)) :=
                mul_nonneg ENNReal.toReal_nonneg (by positivity)
              nlinarith [ENNReal.toReal_nonneg (a := D n x)]
            · rw [ite_eq_right hbx, zero_add]
              exact mul_le_mul_of_nonneg_left (hGoodX_err x hsupp hbx) ENNReal.toReal_nonneg
          · have hzero := ((D n).apply_eq_zero_iff x).mpr hsupp
            simp [hzero]
      _ = (∑ x ∈ imgX, if x ∈ BadX then (D n x).toReal else 0) +
            1 / (2 * ((n + 1 : ℕ) : ℝ) ^ q) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hD_sum1, one_mul]
  have hinv_le : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ q ≤ (1 : ℝ) / (n : ℝ) ^ q := by
    refine one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n ^ q by positivity)) ?_
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) q
  have hhalf : 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ q) + 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ q) =
      1 / ((n + 1 : ℕ) : ℝ) ^ q := by ring
  linarith

end Papers.arxiv_2412_03392
