module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.LogRank
public import Papers.lipics_stacs_2024_39.LowerBounds
public import Papers.lipics_stacs_2024_39.QuantumAmpEst
public import Papers.lipics_stacs_2024_39.QuantumBinSearch
public import Papers.lipics_stacs_2024_39.QuantumMux
public import Papers.lipics_stacs_2024_39.QuantumWeightMux
public import Papers.lipics_stacs_2024_39.SetIncUpper
public import Papers.lipics_stacs_2024_39.SliceRuns

import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds and Main Equivalences (Theorems 5, 7, and 14)

This module completes the main results of `lipics-stacs-2024-39`:

* **Theorem 14 (Quantum Upper Bound)** (`theorem14_quantum_upper`,
  `theorem14_quantum_upper_of_isNonTrivial`):
  `Q(f) = O((max 1 m(f)) · log²(max 2 n) · log log(max 4 n))`, complementing
  `theorem14_randomized_upper` from `SliceRuns`.
* **Theorem 5** (`theorem5_quantum_classical_equiv`,
  `theorem5_quantum_classical_equiv_of_isNonTrivial`): combined chain
  `Ω(m(f)) ≤ R(f) ≤ Õ(m(f)²) ≤ Õ(Q*(f)²)` and `Ω(m(f)) ≤ Q*(f) ≤ Q(f) ≤ Õ(m(f))`.
* **Theorem 7** (`theorem7_randomized_upper`, `theorem7_quantum_upper`, `theorem7_log_approxRank`,
  `theorem7_log_approxRank_of_two_le`):
  `R(f) = Õ((max 1 (log₂ approxRank(f)))²)` and `Q(f) = Õ(max 1 (log₂ approxRank(f)))`
  (plus `approxRank ≥ 2` corollaries without `max 1`).
* **Non-vacuity witnesses** (`witnessDisj2_isPermInvariant`, `witnessDisj2_isNonTrivial`,
  `witnessDisj2_two_le_approxRankFun`): explicit `0`-axiom witness on `n = 2` jointly inhabiting all
  Theorem 5, 6, 7, and 14 hypotheses.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability Cslib.Quantum Finset Real

/-! ### Part 1: Quantum Weight Exchange & Binary Search (`theorem14_quantum_upper`) -/

private theorem tsum_toReal_altCond_bind {X Y : Type*}
    (μS μL μR : PMF (AltQuantumProto X Y)) {m recLen failLen : ℕ}
    (_hS : ∀ PS ∈ μS.support, PS.rounds.length = m)
    (hL : ∀ PL ∈ μL.support, PL.rounds.length = recLen)
    (hR : ∀ PR ∈ μR.support, PR.rounds.length = recLen)
    (x : X) (y : Y) :
    let ν := μS.bind fun PS ↦ μL.bind fun PL ↦ μR.bind fun PR ↦
      if heq : PL.rounds.length = PR.rounds.length then
        PMF.pure (AltQuantumProto.altCond PS PL PR heq)
      else PMF.pure ((AltQuantumProto.altLeaf false).pad failLen)
    PublicCoinQuantum.acceptProb (ν.map AltQuantumProto.toQuantumProtocol) x y =
      PublicCoinQuantum.acceptProb (μS.map AltQuantumProto.toQuantumProtocol) x y *
          PublicCoinQuantum.acceptProb (μL.map AltQuantumProto.toQuantumProtocol) x y +
        (1 - PublicCoinQuantum.acceptProb (μS.map AltQuantumProto.toQuantumProtocol) x y) *
          PublicCoinQuantum.acceptProb (μR.map AltQuantumProto.toQuantumProtocol) x y := by
  classical
  intro ν
  let pA (A : AltQuantumProto X Y) : ℝ := A.toQuantumProtocol.acceptProb x y
  have hpA0 : ∀ A, 0 ≤ pA A := fun A ↦ A.toQuantumProtocol.acceptProb_nonneg x y
  have hpA1 : ∀ A, pA A ≤ 1 := fun A ↦ A.toQuantumProtocol.acceptProb_le_one x y
  have h_sum1 (μ : PMF (AltQuantumProto X Y)) : ∑' A, (μ A).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun A ↦ μ.apply_ne_top A), μ.tsum_coe, ENNReal.toReal_one]
  have hs_all (μ : PMF (AltQuantumProto X Y)) : Summable fun A ↦ (μ A).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hs_pA (μ : PMF (AltQuantumProto X Y)) : Summable fun A ↦ (μ A).toReal * pA A :=
    Summable.of_nonneg_of_le (fun A ↦ mul_nonneg ENNReal.toReal_nonneg (hpA0 A))
      (fun A ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hpA1 A)) (hs_all μ)
  have hmap (μ : PMF (AltQuantumProto X Y)) :
      PublicCoinQuantum.acceptProb (μ.map AltQuantumProto.toQuantumProtocol) x y =
        ∑' A, (μ A).toReal * pA A := by
    rw [PublicCoinQuantum.acceptProb_def]
    exact tsum_toReal_map_mul μ AltQuantumProto.toQuantumProtocol
      (fun Q ↦ Q.acceptProb x y) (fun Q ↦ Q.acceptProb_nonneg x y)
      (fun Q ↦ Q.acceptProb_le_one x y)
  have hν_eq :
      PublicCoinQuantum.acceptProb (ν.map AltQuantumProto.toQuantumProtocol) x y =
        ∑' A, (ν A).toReal * pA A := hmap ν
  rw [hν_eq, hmap μS, hmap μL, hmap μR]
  dsimp only [ν]
  rw [tsum_toReal_bind_mul μS _ pA hpA0 hpA1]
  have hS_step : ∀ PS,
      (μS PS).toReal * ∑' A, ((μL.bind fun PL ↦ μR.bind fun PR ↦
        if heq : PL.rounds.length = PR.rounds.length then
          PMF.pure (AltQuantumProto.altCond PS PL PR heq)
        else PMF.pure ((AltQuantumProto.altLeaf false).pad failLen)) A).toReal * pA A =
      (μS PS).toReal * (pA PS * (∑' PL, (μL PL).toReal * pA PL) +
        (1 - pA PS) * (∑' PR, (μR PR).toReal * pA PR)) := by
    intro PS
    by_cases hpS : PS ∈ μS.support
    · congr 1
      rw [tsum_toReal_bind_mul μL _ pA hpA0 hpA1]
      have hL_step : ∀ PL,
          (μL PL).toReal * ∑' A, ((μR.bind fun PR ↦
            if heq : PL.rounds.length = PR.rounds.length then
              PMF.pure (AltQuantumProto.altCond PS PL PR heq)
            else PMF.pure ((AltQuantumProto.altLeaf false).pad failLen)) A).toReal * pA A =
          (μL PL).toReal * (pA PS * pA PL + (1 - pA PS) * (∑' PR, (μR PR).toReal * pA PR)) := by
        intro PL
        by_cases hpL : PL ∈ μL.support
        · congr 1
          rw [tsum_toReal_bind_mul μR _ pA hpA0 hpA1]
          have hR_step : ∀ PR,
              (μR PR).toReal * ∑' A, ((if heq : PL.rounds.length = PR.rounds.length then
                  PMF.pure (AltQuantumProto.altCond PS PL PR heq)
                else PMF.pure ((AltQuantumProto.altLeaf false).pad failLen)) A).toReal * pA A =
              (μR PR).toReal * (pA PS * pA PL + (1 - pA PS) * pA PR) := by
            intro PR
            by_cases hpR : PR ∈ μR.support
            · have heq : PL.rounds.length = PR.rounds.length := (hL PL hpL).trans (hR PR hpR).symm
              simp only [heq, ↓reduceDIte]
              rw [tsum_eq_single (AltQuantumProto.altCond PS PL PR heq)]
              · simp [pA, AltQuantumProto.acceptProb_altCond]
              · intro A hA; simp [PMF.pure_apply, hA]
            · rw [PMF.mem_support_iff, not_not] at hpR
              simp [hpR]
          simp_rw [hR_step, mul_add]
          have hsR1 : Summable fun PR ↦ (μR PR).toReal * (pA PS * pA PL) :=
            (hs_all μR).mul_right _
          have hsR2 : Summable fun PR ↦ (μR PR).toReal * ((1 - pA PS) * pA PR) := by
            have : (fun PR ↦ (μR PR).toReal * ((1 - pA PS) * pA PR)) =
                fun PR ↦ (1 - pA PS) * ((μR PR).toReal * pA PR) := funext fun _ ↦ by ring
            rw [this]
            exact (hs_pA μR).mul_left _
          rw [hsR1.tsum_add hsR2, tsum_mul_right,
            show (∑' PR, (μR PR).toReal * ((1 - pA PS) * pA PR)) =
                (1 - pA PS) * ∑' PR, (μR PR).toReal * pA PR from by
              simp_rw [show ∀ PR, (μR PR).toReal * ((1 - pA PS) * pA PR) =
                (1 - pA PS) * ((μR PR).toReal * pA PR) from fun _ ↦ by ring, tsum_mul_left],
            h_sum1 μR, one_mul]
        · rw [PMF.mem_support_iff, not_not] at hpL
          simp [hpL]
      simp_rw [hL_step, mul_add]
      have hs1 : Summable fun PL ↦ (μL PL).toReal * (pA PS * pA PL) := by
        have : (fun PL ↦ (μL PL).toReal * (pA PS * pA PL)) =
            fun PL ↦ pA PS * ((μL PL).toReal * pA PL) := funext fun _ ↦ by ring
        rw [this]
        exact (hs_pA μL).mul_left _
      have hs2 : Summable fun PL ↦
          (μL PL).toReal * ((1 - pA PS) * ∑' PR, (μR PR).toReal * pA PR) :=
        (hs_all μL).mul_right _
      rw [hs1.tsum_add hs2]
      have h1 : (∑' PL, (μL PL).toReal * (pA PS * pA PL)) =
          pA PS * ∑' PL, (μL PL).toReal * pA PL := by
        simp_rw [show ∀ PL, (μL PL).toReal * (pA PS * pA PL) = pA PS * ((μL PL).toReal * pA PL)
          from fun _ ↦ by ring, tsum_mul_left]
      have h2 : (∑' PL, (μL PL).toReal * ((1 - pA PS) * ∑' PR, (μR PR).toReal * pA PR)) =
          (1 - pA PS) * ∑' PR, (μR PR).toReal * pA PR := by
        rw [tsum_mul_right, h_sum1 μL, one_mul]
      rw [h1, h2]
    · rw [PMF.mem_support_iff, not_not] at hpS
      simp [hpS]
  simp_rw [hS_step, mul_add]
  have hsA : Summable fun PS ↦ (μS PS).toReal * (pA PS * ∑' PL, (μL PL).toReal * pA PL) := by
    have : (fun PS ↦ (μS PS).toReal * (pA PS * ∑' PL, (μL PL).toReal * pA PL)) =
        fun PS ↦ ((μS PS).toReal * pA PS) * ∑' PL, (μL PL).toReal * pA PL :=
      funext fun _ ↦ by ring
    rw [this]
    exact (hs_pA μS).mul_right _
  have hsB : Summable fun PS ↦
      (μS PS).toReal * ((1 - pA PS) * ∑' PR, (μR PR).toReal * pA PR) := by
    have : (fun PS ↦ (μS PS).toReal * ((1 - pA PS) * ∑' PR, (μR PR).toReal * pA PR)) =
        fun PS ↦ ((μS PS).toReal - (μS PS).toReal * pA PS) * ∑' PR, (μR PR).toReal * pA PR :=
      funext fun _ ↦ by ring
    rw [this]
    exact ((hs_all μS).sub (hs_pA μS)).mul_right _
  rw [hsA.tsum_add hsB]
  have hA : (∑' PS, (μS PS).toReal * (pA PS * ∑' PL, (μL PL).toReal * pA PL)) =
      (∑' PS, (μS PS).toReal * pA PS) * ∑' PL, (μL PL).toReal * pA PL := by
    simp_rw [show ∀ PS, (μS PS).toReal * (pA PS * ∑' PL, (μL PL).toReal * pA PL) =
        ((μS PS).toReal * pA PS) * ∑' PL, (μL PL).toReal * pA PL from fun _ ↦ by ring,
      tsum_mul_right]
  have hB : (∑' PS, (μS PS).toReal * ((1 - pA PS) * ∑' PR, (μR PR).toReal * pA PR)) =
      (1 - ∑' PS, (μS PS).toReal * pA PS) * ∑' PR, (μR PR).toReal * pA PR := by
    simp_rw [show ∀ PS, (μS PS).toReal * ((1 - pA PS) * ∑' PR, (μR PR).toReal * pA PR) =
        ((μS PS).toReal - (μS PS).toReal * pA PS) * ∑' PR, (μR PR).toReal * pA PR
      from fun _ ↦ by ring, tsum_mul_right, (hs_all μS).tsum_sub (hs_pA μS), h_sum1 μS]
  rw [hA, hB]

private noncomputable def stepProtoQ {n : ℕ} (f : PartialBoolFun n) (a b : ℕ)
    (step : ∀ mid, mid + 1 < (sliceRuns f a b).length →
      PMF (AltQuantumProto (BitString n) (BitString n)))
    (C_step : ℕ) :
    (d : ℕ) → ℕ → ℕ → PMF (AltQuantumProto (BitString n) (BitString n))
  | 0, lo, _hi =>
    let v := if h : lo < (sliceRuns f a b).length then (sliceRuns f a b)[lo].val else false
    PMF.pure (AltQuantumProto.altLeaf v)
  | d + 1, lo, hi =>
    if hlt : lo < hi then
      if hhi : hi < (sliceRuns f a b).length then
        let mid := (lo + hi) / 2
        (step mid (by omega)).bind fun PS ↦
          (stepProtoQ f a b step C_step d lo mid).bind fun PL ↦
            (stepProtoQ f a b step C_step d (mid + 1) hi).bind fun PR ↦
              if heq : PL.rounds.length = PR.rounds.length then
                PMF.pure (AltQuantumProto.altCond PS PL PR heq)
              else PMF.pure ((AltQuantumProto.altLeaf false).pad ((d + 1) * (C_step + 2)))
      else PMF.pure ((AltQuantumProto.altLeaf false).pad ((d + 1) * (C_step + 2)))
    else
      let v := if h : lo < (sliceRuns f a b).length then (sliceRuns f a b)[lo].val else false
      PMF.pure ((AltQuantumProto.altLeaf v).pad ((d + 1) * (C_step + 2)))

private theorem rounds_length_stepProtoQ {n : ℕ} (f : PartialBoolFun n) (a b : ℕ)
    (step : ∀ mid, mid + 1 < (sliceRuns f a b).length →
      PMF (AltQuantumProto (BitString n) (BitString n)))
    (C_step : ℕ)
    (hlen : ∀ mid hm A, A ∈ (step mid hm).support → A.rounds.length = C_step) :
    ∀ d lo hi A, A ∈ (stepProtoQ f a b step C_step d lo hi).support →
      A.rounds.length = d * (C_step + 2) := by
  intro d
  induction d with
  | zero =>
    intro lo hi A hA
    simp only [stepProtoQ, PMF.support_pure, Set.mem_singleton_iff] at hA
    subst hA
    simp [AltQuantumProto.rounds_length_altLeaf]
  | succ d ih =>
    intro lo hi A hA
    dsimp only [stepProtoQ] at hA
    by_cases hlt : lo < hi
    · by_cases hhi : hi < (sliceRuns f a b).length
      · simp only [hlt, hhi, ↓reduceDIte, PMF.support_bind, Set.mem_iUnion] at hA
        obtain ⟨PS, hPS, PL, hPL, PR, hPR, hA'⟩ := hA
        have hL := ih _ _ PL hPL
        have hR := ih _ _ PR hPR
        have heq : PL.rounds.length = PR.rounds.length := hL.trans hR.symm
        simp only [heq, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hA'
        subst hA'
        rw [AltQuantumProto.rounds_length_altCond, hlen _ _ PS hPS, hL]
        ring
      · simp only [hlt, hhi, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hA
        subst hA
        rw [AltQuantumProto.rounds_length_pad, AltQuantumProto.rounds_length_altLeaf]
        exact max_eq_left (Nat.zero_le _)
    · simp only [hlt, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hA
      subst hA
      rw [AltQuantumProto.rounds_length_pad, AltQuantumProto.rounds_length_altLeaf]
      exact max_eq_left (Nat.zero_le _)

private theorem error_stepProtoQ {n : ℕ} (f : PartialBoolFun n) (a b : ℕ)
    (step : ∀ mid, mid + 1 < (sliceRuns f a b).length →
      PMF (AltQuantumProto (BitString n) (BitString n)))
    (C_step : ℕ)
    (hlen : ∀ mid hm A, A ∈ (step mid hm).support → A.rounds.length = C_step)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsol : ∀ mid (hm : mid + 1 < (sliceRuns f a b).length),
      let runs := sliceRuns f a b
      let c := ((runs[mid].hi : ℝ) + runs[mid + 1].lo) / 2
      let g := ((runs[mid + 1].lo : ℝ) - runs[mid].hi) / 2
      PublicCoinQuantum.Solves ((step mid hm).map AltQuantumProto.toQuantumProtocol)
        ε (setInc n a b c g))
    {x y : BitString n} (hx : weight x = a) (hy : weight y = b) {v : Bool} :
    ∀ d lo hi k, lo ≤ k → k ≤ hi → hi < (sliceRuns f a b).length →
      ∀ (hk : k < (sliceRuns f a b).length), hi - lo + 1 ≤ 2 ^ d →
      (sliceRuns f a b)[k].lo ≤ weight (bitAnd x y) →
      weight (bitAnd x y) ≤ (sliceRuns f a b)[k].hi →
      (sliceRuns f a b)[k].val = v →
      (let p := PublicCoinQuantum.acceptProb
          ((stepProtoQ f a b step C_step d lo hi).map AltQuantumProto.toQuantumProtocol) x y
       if v then 1 - p else p) ≤ (d : ℝ) * ε := by
  intro d
  induction d with
  | zero =>
    intro lo hi k hlk hkh hhi hk hpow _ _ hval
    simp only [pow_zero] at hpow
    have hkl : lo = k := by omega
    subst hkl
    simp only [stepProtoQ, hk, ↓reduceDIte, hval, pmf_map_pure, PublicCoinQuantum.acceptProb_pure,
      AltQuantumProto.acceptProb_altLeaf, Nat.cast_zero, zero_mul]
    cases v <;> norm_num
  | succ d ih =>
    intro lo hi k hlk hkh hhi hk hpow hz_lo hz_hi hval
    dsimp only [stepProtoQ]
    by_cases hlt : lo < hi
    · simp only [hlt, hhi, ↓reduceDIte]
      set mid := (lo + hi) / 2
      have hmid_lt : mid + 1 < (sliceRuns f a b).length := by omega
      have hpowL : mid - lo + 1 ≤ 2 ^ d := by
        have : 2 * (mid - lo + 1) ≤ hi - lo + 2 := by dsimp [mid]; omega
        rw [pow_succ] at hpow; omega
      have hpowR : hi - (mid + 1) + 1 ≤ 2 ^ d := by
        have : 2 * (hi - (mid + 1) + 1) ≤ hi - lo + 1 := by dsimp [mid]; omega
        rw [pow_succ] at hpow; omega
      let runs := sliceRuns f a b
      let c := ((runs[mid].hi : ℝ) + runs[mid + 1].lo) / 2
      let g := ((runs[mid + 1].lo : ℝ) - runs[mid].hi) / 2
      have hcomb := tsum_toReal_altCond_bind (step mid hmid_lt)
        (stepProtoQ f a b step C_step d lo mid)
        (stepProtoQ f a b step C_step d (mid + 1) hi)
        (failLen := (d + 1) * (C_step + 2))
        (hlen mid hmid_lt)
        (rounds_length_stepProtoQ f a b step C_step hlen d lo mid)
        (rounds_length_stepProtoQ f a b step C_step hlen d (mid + 1) hi)
        x y
      set μS := (step mid hmid_lt).map AltQuantumProto.toQuantumProtocol
      set μL := (stepProtoQ f a b step C_step d lo mid).map AltQuantumProto.toQuantumProtocol
      set μR := (stepProtoQ f a b step C_step d (mid + 1) hi).map AltQuantumProto.toQuantumProtocol
      set pS := PublicCoinQuantum.acceptProb μS x y
      set pL := PublicCoinQuantum.acceptProb μL x y
      set pR := PublicCoinQuantum.acceptProb μR x y
      have hpS0 : 0 ≤ pS := PublicCoinQuantum.acceptProb_nonneg μS x y
      have hpS1 : pS ≤ 1 := PublicCoinQuantum.acceptProb_le_one μS x y
      have hpL0 : 0 ≤ pL := PublicCoinQuantum.acceptProb_nonneg μL x y
      have hpL1 : pL ≤ 1 := PublicCoinQuantum.acceptProb_le_one μL x y
      have hpR0 : 0 ≤ pR := PublicCoinQuantum.acceptProb_nonneg μR x y
      have hpR1 : pR ≤ 1 := PublicCoinQuantum.acceptProb_le_one μR x y
      rw [hcomb]
      by_cases hkm : k ≤ mid
      · have hinc : setInc n a b c g x y = some true :=
          setInc_true_of_sliceRuns hx hy hmid_lt hkm hz_hi
        have herrS : 1 - pS ≤ ε := by
          have h1 := hsol mid hmid_lt x y
          rw [PublicCoinQuantum.errorProb_def] at h1
          dsimp only [runs, c, g] at hinc h1
          rw [hinc] at h1
          exact h1
        have herrL := ih lo mid k hlk hkm (by omega) hk hpowL hz_lo hz_hi hval
        dsimp only at herrL
        change (if v then 1 - pL else pL) ≤ (d : ℝ) * ε at herrL
        push_cast
        cases v
        · simp only [Bool.false_eq_true, ↓reduceIte] at herrL ⊢
          nlinarith
        · simp only [↓reduceIte] at herrL ⊢
          nlinarith
      · have hk_ge : mid + 1 ≤ k := by omega
        have hinc : setInc n a b c g x y = some false :=
          setInc_false_of_sliceRuns hx hy hk hk_ge hz_lo
        have herrS : pS ≤ ε := by
          have h1 := hsol mid hmid_lt x y
          rw [PublicCoinQuantum.errorProb_def] at h1
          dsimp only [runs, c, g] at hinc h1
          rw [hinc] at h1
          exact h1
        have herrR := ih (mid + 1) hi k hk_ge hkh hhi hk hpowR hz_lo hz_hi hval
        dsimp only at herrR
        change (if v then 1 - pR else pR) ≤ (d : ℝ) * ε at herrR
        push_cast
        cases v
        · simp only [Bool.false_eq_true, ↓reduceIte] at herrR ⊢
          nlinarith
        · simp only [↓reduceIte] at herrR ⊢
          nlinarith
    · have hkl : lo = k := by omega
      subst hkl
      simp only [hlt, ↓reduceDIte, hk, hval, pmf_map_pure, PublicCoinQuantum.acceptProb_pure,
        AltQuantumProto.acceptProb_pad, AltQuantumProto.acceptProb_altLeaf]
      cases v <;>
        simp only [Bool.false_eq_true, ↓reduceIte, sub_self, Nat.cast_add, Nat.cast_one] <;>
        positivity

/-- **Theorem 14 (Quantum Upper Bound)**: for any permutation-invariant partial Boolean function `f`
on `n` bits,
`Q(f) ≤ O((max 1 m(f)) · log²(max 2 n) · log log(max 4 n))`. -/
theorem theorem14_quantum_upper {n : ℕ} {f : PartialBoolFun n} (hf : IsPermInvariant f) :
    ∃ c : ℕ, PublicCoinQuantum.Q f ≤ (c : ℕ∞) ∧
      (c : ℝ) ≤ 12000000000 * max 1 (measureM f) * (Real.logb 2 (max 2 n)) ^ 2 *
        Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) := by
  classical
  let D := Nat.clog 2 (n + 1)
  let L_nat := Nat.clog 2 (max 2 n)
  let LL_nat := Nat.clog 2 (max 4 L_nat)
  let M₁ := max 1 (measureM f)
  let C_step := 360000200 * Nat.ceil M₁ * L_nat * LL_nat
  let ε_step := 1 / (6 * Real.logb 2 (max 2 n))
  have hlog2_ge1 : 1 ≤ Real.logb 2 (max 2 n) := one_le_logb_max2 n
  have hloglog_ge2 : 2 ≤ Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) := two_le_logb_max4_logb n
  have hε_pos : 0 ≤ ε_step := by positivity
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
  have hbuild : ∀ (k : Fin (n + 1) × Fin (n + 1)) (mid : ℕ)
      (hmid : mid + 1 < (sliceRuns f k.1.val k.2.val).length),
      ∃ μS : PublicCoinQuantum (BitString n) (BitString n),
        let runs := sliceRuns f k.1.val k.2.val
        let c := ((runs[mid].hi : ℝ) + runs[mid + 1].lo) / 2
        let g := ((runs[mid + 1].lo : ℝ) - runs[mid].hi) / 2
        μS.IsUnentangled ∧ μS.Solves ε_step (setInc n k.1.val k.2.val c g) ∧
          μS.cost ≤ (C_step : ℕ∞) := by
    intro k mid hmid
    set runs := sliceRuns f k.1.val k.2.val
    set c := ((runs[mid].hi : ℝ) + runs[mid + 1].lo) / 2
    set g := ((runs[mid + 1].lo : ℝ) - runs[mid].hi) / 2
    have hjump : IsJump f k.1.val k.2.val c g := isJump_of_sliceRuns_adj hmid
    have hfeas : ESetIncFeasible n k.1.val k.2.val c g := esetIncFeasible_of_isJump' hjump
    have h21 := lemma21_setInc_quantum hfeas
    have hjm_le : jumpMeasure n k.1.val k.2.val c g ≤ M₁ :=
      (jumpMeasure_le_measureM (Nat.lt_succ_iff.mp k.1.isLt)
        (Nat.lt_succ_iff.mp k.2.isLt) hjump).trans (le_max_right _ _)
    have hceil_le :
        Nat.ceil (Real.sqrt (n1Val n k.1.val k.2.val c * n2Val n k.1.val k.2.val c) / g) ≤
        Nat.ceil M₁ := Nat.ceil_mono hjm_le
    have hC_le : 360000200 * Nat.ceil (Real.sqrt (n1Val n k.1.val k.2.val c *
        n2Val n k.1.val k.2.val c) / g) * L_nat * LL_nat ≤ C_step := by
      dsimp [C_step]; gcongr
    have hcomp : PublicCoinQuantum.complexity ε_step (setInc n k.1.val k.2.val c g) ≤
        (C_step : ℕ∞) := h21.trans (by exact_mod_cast hC_le)
    obtain ⟨μS, ⟨hu, hsol⟩, hcost⟩ := ENat.iInf_subtype_le_natCast_iff.mp hcomp
    exact ⟨μS, hu, hsol, hcost⟩
  let toAlt (μS : PublicCoinQuantum (BitString n) (BitString n)) :
      PMF (AltQuantumProto (BitString n) (BitString n)) :=
    μS.map fun P ↦
      if hU : P.IsUnentangled then (AltQuantumProto.ofQuantumProtocol P hU).pad C_step
      else (AltQuantumProto.altLeaf false).pad C_step
  have htoAlt_len : ∀ (μS : PublicCoinQuantum (BitString n) (BitString n)),
      μS.IsUnentangled → μS.cost ≤ (C_step : ℕ∞) →
      ∀ A ∈ (toAlt μS).support, A.rounds.length = C_step := by
    intro μS hu hcost A hA
    dsimp only [toAlt] at hA
    rw [PMF.mem_support_map_iff] at hA
    obtain ⟨P, hP, rfl⟩ := hA
    have hPU := hu P hP
    have hPc : P.cost ≤ C_step := Nat.cast_le.mp ((PMF.le_maxCost hP).trans hcost)
    rw [dite_eq_left hPU, AltQuantumProto.rounds_length_pad,
      AltQuantumProto.rounds_length_ofQuantumProtocol]
    exact max_eq_left hPc
  have htoAlt_acc : ∀ (μS : PublicCoinQuantum (BitString n) (BitString n)),
      μS.IsUnentangled → ∀ x y,
      PublicCoinQuantum.acceptProb ((toAlt μS).map AltQuantumProto.toQuantumProtocol) x y =
        μS.acceptProb x y := by
    intro μS hu x y
    dsimp only [toAlt]
    rw [PublicCoinQuantum.acceptProb_def, PublicCoinQuantum.acceptProb_def]
    rw [tsum_toReal_map_mul _ AltQuantumProto.toQuantumProtocol
      (fun Q ↦ Q.acceptProb x y) (fun Q ↦ Q.acceptProb_nonneg x y)
      (fun Q ↦ Q.acceptProb_le_one x y)]
    rw [tsum_toReal_map_mul μS _ _ (fun Q ↦ Q.toQuantumProtocol.acceptProb_nonneg x y)
      (fun Q ↦ Q.toQuantumProtocol.acceptProb_le_one x y)]
    refine tsum_congr fun P ↦ ?_
    by_cases hP : P ∈ μS.support
    · have hPU := hu P hP
      simp only [hPU, ↓reduceDIte, AltQuantumProto.acceptProb_pad,
        AltQuantumProto.acceptProb_ofQuantumProtocol]
    · rw [PMF.mem_support_iff, not_not] at hP
      simp [hP]
  let stepQ (k : Fin (n + 1) × Fin (n + 1)) (mid : ℕ)
      (hmid : mid + 1 < (sliceRuns f k.1.val k.2.val).length) :
      PMF (AltQuantumProto (BitString n) (BitString n)) :=
    toAlt (hbuild k mid hmid).choose
  let νQ (k : Fin (n + 1) × Fin (n + 1)) : PMF (AltQuantumProto (BitString n) (BitString n)) :=
    stepProtoQ f k.1.val k.2.val (stepQ k) C_step D 0 ((sliceRuns f k.1.val k.2.val).length - 1)
  let recLen := D * (C_step + 2)
  have hνQ_len : ∀ k A, A ∈ (νQ k).support → A.rounds.length = recLen := by
    intro k A hA
    refine rounds_length_stepProtoQ f k.1.val k.2.val (stepQ k) C_step (fun mid hm ↦ ?_) _ _ _ A hA
    exact htoAlt_len _ (hbuild k mid hm).choose_spec.1 (hbuild k mid hm).choose_spec.2.2
  let L_idx : List (Fin (n + 1) × Fin (n + 1)) :=
    (List.finRange (n + 1)).product (List.finRange (n + 1))
  have hL_nodup : L_idx.Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  have hL_mem : ∀ k : Fin (n + 1) × Fin (n + 1), k ∈ L_idx := fun k ↦
    List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
  let defaultA : AltQuantumProto (BitString n) (BitString n) :=
    (AltQuantumProto.altLeaf false).pad recLen
  have hdefault_len : defaultA.rounds.length = recLen := by
    rw [AltQuantumProto.rounds_length_pad, AltQuantumProto.rounds_length_altLeaf]
    exact max_eq_left (Nat.zero_le _)
  let μG := pmfFunFromList νQ defaultA L_idx
  let wrap (g : Fin (n + 1) × Fin (n + 1) → AltQuantumProto (BitString n) (BitString n)) :
      QuantumProtocol (BitString n) (BitString n) :=
    if hm : ∀ k, (g k).rounds.length = recLen then
      (altWeightExchange g recLen hm).toQuantumProtocol
    else
      (altWeightExchange (fun _ ↦ defaultA) recLen (fun _ ↦ hdefault_len)).toQuantumProtocol
  let μ : PublicCoinQuantum (BitString n) (BitString n) := μG.map wrap
  have hμ_unent : μ.IsUnentangled := by
    intro P hP
    rw [PMF.mem_support_map_iff] at hP
    obtain ⟨g, _, rfl⟩ := hP
    dsimp only [wrap]
    split_ifs <;> exact AltQuantumProto.isUnentangled _
  let cTot := 2 * (3 * D + 1 + recLen)
  have hμ_cost : μ.cost ≤ (cTot : ℕ∞) := by
    refine PMF.maxCost_le_iff.mpr fun P hP ↦ ?_
    rw [PMF.mem_support_map_iff] at hP
    obtain ⟨g, _, rfl⟩ := hP
    dsimp only [wrap]
    split_ifs <;> simp [cTot, D]
  have hD_err : (D : ℝ) * ε_step ≤ 1 / 3 := by
    have hD_le := nat_clog_add_one_le_two_mul_logb n
    have hdenom : 0 < 6 * Real.logb 2 (max 2 n) := by positivity
    rw [show (D : ℝ) * ε_step = (D : ℝ) / (6 * Real.logb 2 (max 2 n)) by dsimp [ε_step]; ring]
    rw [div_le_div_iff₀ hdenom (by norm_num)]
    linarith
  have hμ_acc : ∀ x y,
      μ.acceptProb x y =
        PublicCoinQuantum.acceptProb
          ((νQ (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩,
            ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)).map
            AltQuantumProto.toQuantumProtocol) x y := by
    intro x y
    let kStar : Fin (n + 1) × Fin (n + 1) :=
      (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩,
       ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)
    dsimp only [μ]
    rw [PublicCoinQuantum.acceptProb_def, PublicCoinQuantum.acceptProb_def]
    rw [tsum_toReal_map_mul μG wrap (fun Q ↦ Q.acceptProb x y)
      (fun Q ↦ Q.acceptProb_nonneg x y) (fun Q ↦ Q.acceptProb_le_one x y)]
    rw [tsum_toReal_map_mul (νQ kStar) AltQuantumProto.toQuantumProtocol
      (fun Q ↦ Q.acceptProb x y) (fun Q ↦ Q.acceptProb_nonneg x y)
      (fun Q ↦ Q.acceptProb_le_one x y)]
    rw [← map_pmfFunFromList νQ defaultA L_idx hL_nodup kStar (hL_mem kStar)]
    rw [tsum_toReal_map_mul μG (fun g ↦ g kStar)
      (fun A ↦ A.toQuantumProtocol.acceptProb x y)
      (fun A ↦ A.toQuantumProtocol.acceptProb_nonneg x y)
      (fun A ↦ A.toQuantumProtocol.acceptProb_le_one x y)]
    refine tsum_congr fun g ↦ ?_
    by_cases hg : g ∈ μG.support
    · have hm : ∀ k, (g k).rounds.length = recLen := fun k ↦
        hνQ_len k (g k) (mem_support_pmfFunFromList νQ defaultA L_idx g hg k (hL_mem k))
      have hwr : (wrap g).acceptProb x y = (g kStar).toQuantumProtocol.acceptProb x y := by
        dsimp only [wrap]
        split_ifs
        exact acceptProb_altWeightExchange g recLen hm x y
      rw [hwr]
    · rw [PMF.mem_support_iff, not_not] at hg
      simp [hg]
  have hμ_solves : μ.Solves (1 / 3) f := by
    intro x y
    cases hfx : f x y with
    | none => simp [PublicCoinQuantum.errorProb_def, hfx]
    | some v =>
      let kStar : Fin (n + 1) × Fin (n + 1) :=
        (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩,
         ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)
      obtain ⟨k, hk_lt, hlo, hhi, hval⟩ := sliceRuns_find_of_eq_some hf rfl rfl hfx
      have hk_star : k < (sliceRuns f kStar.1.val kStar.2.val).length := hk_lt
      have hlen_pow : ((sliceRuns f kStar.1.val kStar.2.val).length - 1) - 0 + 1 ≤ 2 ^ D := by
        have hlen_n : (sliceRuns f kStar.1.val kStar.2.val).length ≤ n + 1 :=
          sliceRuns_length_le f _ _
        have hnp : n + 1 ≤ 2 ^ D := Nat.le_pow_clog one_lt_two (n + 1)
        omega
      have herr := error_stepProtoQ f kStar.1.val kStar.2.val (stepQ kStar) C_step
        (fun mid hm ↦ htoAlt_len _ (hbuild kStar mid hm).choose_spec.1
          (hbuild kStar mid hm).choose_spec.2.2)
        hε_pos
        (fun mid hm x' y' ↦ by
          have h1 := (hbuild kStar mid hm).choose_spec.2.1 x' y'
          have hacc := htoAlt_acc (hbuild kStar mid hm).choose
            (hbuild kStar mid hm).choose_spec.1 x' y'
          rw [PublicCoinQuantum.errorProb_def] at h1 ⊢
          dsimp only [stepQ] at h1 ⊢
          rwa [hacc])
        rfl rfl D 0 ((sliceRuns f kStar.1.val kStar.2.val).length - 1) k
        (Nat.zero_le k) (Nat.le_sub_one_of_lt hk_star)
        (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k) hk_star) Nat.one_pos)
        hk_star hlen_pow hlo hhi hval
      dsimp only at herr
      have hacc_eq : μ.acceptProb x y =
          PublicCoinQuantum.acceptProb
            ((νQ kStar).map AltQuantumProto.toQuantumProtocol) x y := hμ_acc x y
      simp only [PublicCoinQuantum.errorProb_def, hfx, hacc_eq]
      exact (by cases v <;> simpa using herr : _ ≤ (D : ℝ) * ε_step).trans hD_err
  rw [PublicCoinQuantum.Q_eq_complexity]
  refine ⟨cTot, (PublicCoinQuantum.complexity_le_cost hμ_unent hμ_solves).trans hμ_cost, ?_⟩
  set L := Real.logb 2 (max 2 n)
  set LL := Real.logb 2 (max 4 L)
  have hD_le : (D : ℝ) ≤ 2 * L := nat_clog_add_one_le_two_mul_logb n
  have hLn_le : (L_nat : ℝ) ≤ 2 * L := nat_clog_max2_le_two_mul_logb n
  have hLLn_le : (LL_nat : ℝ) ≤ 2 * LL := nat_clog_max4_clog_le_two_mul_loglog n
  have hceil_le : (Nat.ceil M₁ : ℝ) ≤ 2 * M₁ := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ M₁)
    linarith
  have hC_real : (C_step : ℝ) ≤ 2880001600 * M₁ * L * LL := by
    have hcast : (C_step : ℝ) = 360000200 * (Nat.ceil M₁ : ℝ) * (L_nat : ℝ) * (LL_nat : ℝ) := by
      dsimp [C_step]; push_cast; ring
    rw [hcast]
    calc 360000200 * (Nat.ceil M₁ : ℝ) * (L_nat : ℝ) * (LL_nat : ℝ)
        ≤ 360000200 * (2 * M₁) * (2 * L) * (2 * LL) := by gcongr
      _ = 2880001600 * M₁ * L * LL := by ring
  have h1_le_prod : 1 ≤ M₁ * L * LL := by
    have h1 := one_le_mul_of_one_le_of_one_le hM₁_ge1 hlog2_ge1
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hrec_real : 2 * (recLen : ℝ) ≤ 11520006408 * M₁ * L ^ 2 * LL := by
    have hcast : (recLen : ℝ) = (D : ℝ) * ((C_step : ℝ) + 2) := by
      dsimp [recLen]; push_cast; ring
    rw [hcast]
    have hC2 : (C_step : ℝ) + 2 ≤ 2880001600 * M₁ * L * LL + 2 * (M₁ * L * LL) := by linarith
    calc 2 * ((D : ℝ) * ((C_step : ℝ) + 2))
        ≤ 2 * ((2 * L) * (2880001600 * M₁ * L * LL + 2 * (M₁ * L * LL))) := by gcongr
      _ = 11520006408 * M₁ * L ^ 2 * LL := by ring
  have hL_le_main : L ≤ M₁ * L ^ 2 * LL := by
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * (M₁ * L * LL) := mul_le_mul_of_nonneg_left h1_le_prod (by linarith)
      _ = M₁ * L ^ 2 * LL := by ring
  have h1_le_main : 1 ≤ M₁ * L ^ 2 * LL := hlog2_ge1.trans hL_le_main
  have hpref_real : 2 * (3 * (D : ℝ) + 1) ≤ 14 * M₁ * L ^ 2 * LL := by linarith
  have htot : (cTot : ℝ) = 2 * (3 * (D : ℝ) + 1) + 2 * (recLen : ℝ) := by
    dsimp [cTot]; push_cast; ring
  rw [htot]
  linarith

/-- **Theorem 14 (Quantum Upper Bound, non-trivial functions)**: whenever `IsNonTrivial f`,
`Q(f) ≤ O(m(f) · log²(max 2 n) · log log(max 4 n))`. -/
theorem theorem14_quantum_upper_of_isNonTrivial {n : ℕ} {f : PartialBoolFun n}
    (hf : IsPermInvariant f) (hnt : IsNonTrivial f) :
    ∃ c : ℕ, PublicCoinQuantum.Q f ≤ (c : ℕ∞) ∧
      (c : ℝ) ≤ 12000000000 * measureM f * (Real.logb 2 (max 2 n)) ^ 2 *
        Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) := by
  have hm := one_le_measureM_of_isNonTrivial hnt
  simpa [max_eq_right hm] using theorem14_quantum_upper hf

/-! ### Part 2: Main Equivalences (Theorems 5 and 7) -/

/-- **Theorem 5 (Quantum-Classical Communication Complexity Equivalence)**: for any
permutation-invariant partial Boolean function `f` on `n` bits:
1. `m(f) / 1440000 ≤ Q*(f) ≤ Q(f) ≤ 3 · R(f)` (and hence `m(f) = O(Q*(f)) = O(Q(f)) = O(R(f))`),
2. `Q(f) ≤ O((max 1 m(f)) · log²(max 2 n) · log log(max 4 n))`,
3. `R(f) ≤ O((max 1 m(f))² · log²(max 2 n) · log log(max 4 n))`. -/
theorem theorem5_quantum_classical_equiv {n : ℕ} {f : PartialBoolFun n} (hf : IsPermInvariant f) :
    (∀ c : ℕ, PublicCoinQuantum.QStar f ≤ (c : ℕ∞) → measureM f / 1440000 ≤ (c : ℝ)) ∧
    PublicCoinQuantum.QStar f ≤ PublicCoinQuantum.Q f ∧
    PublicCoinQuantum.Q f ≤ 3 * randComplexity f ∧
    (∃ cQ : ℕ, PublicCoinQuantum.Q f ≤ (cQ : ℕ∞) ∧
      (cQ : ℝ) ≤ 12000000000 * max 1 (measureM f) * (Real.logb 2 (max 2 n)) ^ 2 *
        Real.logb 2 (max 4 (Real.logb 2 (max 2 n)))) ∧
    (∃ cR : ℕ, randComplexity f ≤ (cR : ℕ∞) ∧
      (cR : ℝ) ≤ 1400000000 * (max 1 (measureM f)) ^ 2 * (Real.logb 2 (max 2 n)) ^ 2 *
        Real.logb 2 (max 4 (Real.logb 2 (max 2 n)))) :=
  ⟨theorem13_quantum_lower hf,
   PublicCoinQuantum.QStar_le_Q f,
   publicCoinQuantum_Q_le_three_mul_randComplexity f,
   theorem14_quantum_upper hf,
   theorem14_randomized_upper hf⟩

/-- **Theorem 5 (Non-trivial version with explicit `Q*` polynomial upper bounds)**:
when `IsNonTrivial f`, `1 ≤ m(f)` so `max 1 m(f) = m(f)`, giving directly
`Q(f) = Õ(Q*(f))` and `R(f) = Õ(Q*(f)²)`. -/
theorem theorem5_quantum_classical_equiv_of_isNonTrivial {n : ℕ} {f : PartialBoolFun n}
    (hf : IsPermInvariant f) (hnt : IsNonTrivial f) :
    (∀ c : ℕ, PublicCoinQuantum.QStar f ≤ (c : ℕ∞) → measureM f / 1440000 ≤ (c : ℝ)) ∧
    PublicCoinQuantum.QStar f ≤ PublicCoinQuantum.Q f ∧
    PublicCoinQuantum.Q f ≤ 3 * randComplexity f ∧
    (∀ c : ℕ, PublicCoinQuantum.QStar f ≤ (c : ℕ∞) →
      (∃ cQ : ℕ, PublicCoinQuantum.Q f ≤ (cQ : ℕ∞) ∧
        (cQ : ℝ) ≤ 2 * 10 ^ 16 * (c : ℝ) * (Real.logb 2 (max 2 n)) ^ 2 *
          Real.logb 2 (max 4 (Real.logb 2 (max 2 n)))) ∧
      (∃ cR : ℕ, randComplexity f ≤ (cR : ℕ∞) ∧
        (cR : ℝ) ≤ 3 * 10 ^ 21 * (c : ℝ) ^ 2 * (Real.logb 2 (max 2 n)) ^ 2 *
          Real.logb 2 (max 4 (Real.logb 2 (max 2 n))))) := by
  refine ⟨theorem13_quantum_lower hf, PublicCoinQuantum.QStar_le_Q f,
    publicCoinQuantum_Q_le_three_mul_randComplexity f, fun c hc ↦ ?_⟩
  have hmc : measureM f ≤ 1440000 * (c : ℝ) := by
    linarith [theorem13_quantum_lower hf c hc]
  have hL1 : 0 ≤ Real.logb 2 (max 2 n) := by linarith [one_le_logb_max2 n]
  have hL2 : 0 ≤ Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) := by
    linarith [two_le_logb_max4_logb n]
  obtain ⟨cQ, hcQ1, hcQ2⟩ := theorem14_quantum_upper_of_isNonTrivial hf hnt
  obtain ⟨cR, hcR1, hcR2⟩ := theorem14_randomized_upper_of_isNonTrivial hf hnt
  refine ⟨⟨cQ, hcQ1, hcQ2.trans ?_⟩, ⟨cR, hcR1, hcR2.trans ?_⟩⟩
  · have h1 : 12000000000 * measureM f ≤ 2 * 10 ^ 16 * (c : ℝ) := by linarith
    gcongr
  · have hm_sq : (measureM f) ^ 2 ≤ (1440000 * (c : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (measureM_nonneg f) hmc 2
    have h2 : 1400000000 * (measureM f) ^ 2 ≤ 3 * 10 ^ 21 * (c : ℝ) ^ 2 := by nlinarith
    gcongr

/-- **Theorem 7 (Randomized Approximate-Rank Upper Bound)**: for any permutation-invariant partial
Boolean function `f`,
`R(f) ≤ O((max 1 (log₂ approxRank(f)))² · log²(max 2 n) · log log(max 4 n))`. -/
theorem theorem7_randomized_upper {n : ℕ} {f : PartialBoolFun n} (hf : IsPermInvariant f) :
    ∃ c : ℕ, randComplexity f ≤ (c : ℕ∞) ∧
      (c : ℝ) ≤ 3 * 10 ^ 21 * (max 1 (Real.logb 2 (approxRankFun f))) ^ 2 *
        (Real.logb 2 (max 2 n)) ^ 2 * Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) := by
  obtain ⟨c, hc1, hc2⟩ := theorem14_randomized_upper hf
  have hlow := theorem7_log_approxRank_lower hf
  have hM₁ : max 1 (measureM f) ≤ 1440000 * max 1 (Real.logb 2 (approxRankFun f)) := by
    refine max_le ?_ (by linarith)
    have : 1 ≤ max 1 (Real.logb 2 (approxRankFun f)) := le_max_left _ _
    linarith
  have hsq : (max 1 (measureM f)) ^ 2 ≤ (1440000 * max 1 (Real.logb 2 (approxRankFun f))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hM₁ 2
  have hL2 : 0 ≤ Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) := by
    linarith [two_le_logb_max4_logb n]
  refine ⟨c, hc1, hc2.trans ?_⟩
  have h1 : 1400000000 * (max 1 (measureM f)) ^ 2 ≤
      3 * 10 ^ 21 * (max 1 (Real.logb 2 (approxRankFun f))) ^ 2 := by nlinarith
  gcongr

/-- **Theorem 7 (Quantum Approximate-Rank Upper Bound)**: for any permutation-invariant partial
Boolean function `f`,
`Q(f) ≤ O(max 1 (log₂ approxRank(f)) · log²(max 2 n) · log log(max 4 n))`. -/
theorem theorem7_quantum_upper {n : ℕ} {f : PartialBoolFun n} (hf : IsPermInvariant f) :
    ∃ c : ℕ, PublicCoinQuantum.Q f ≤ (c : ℕ∞) ∧
      (c : ℝ) ≤ 2 * 10 ^ 16 * max 1 (Real.logb 2 (approxRankFun f)) *
        (Real.logb 2 (max 2 n)) ^ 2 * Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) := by
  obtain ⟨c, hc1, hc2⟩ := theorem14_quantum_upper hf
  have hlow := theorem7_log_approxRank_lower hf
  have hM₁ : max 1 (measureM f) ≤ 1440000 * max 1 (Real.logb 2 (approxRankFun f)) := by
    refine max_le ?_ (by linarith)
    have : 1 ≤ max 1 (Real.logb 2 (approxRankFun f)) := le_max_left _ _
    linarith
  have hY_nn : 0 ≤ max 1 (Real.logb 2 (approxRankFun f)) := by positivity
  have hL2 : 0 ≤ Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) := by
    linarith [two_le_logb_max4_logb n]
  refine ⟨c, hc1, hc2.trans ?_⟩
  have h1 : 12000000000 * max 1 (measureM f) ≤
      2 * 10 ^ 16 * max 1 (Real.logb 2 (approxRankFun f)) := by
    calc 12000000000 * max 1 (measureM f)
        ≤ 12000000000 * (1440000 * max 1 (Real.logb 2 (approxRankFun f))) := by gcongr
      _ ≤ 2 * 10 ^ 16 * max 1 (Real.logb 2 (approxRankFun f)) := by nlinarith
  gcongr

/-- **Theorem 7 (Combined Log-Approximate-Rank Equivalence)**: combines
`theorem7_log_approxRank_lower`, `theorem7_randomized_upper`, and `theorem7_quantum_upper`. -/
theorem theorem7_log_approxRank {n : ℕ} {f : PartialBoolFun n} (hf : IsPermInvariant f) :
    measureM f / 1440000 ≤ max 1 (Real.logb 2 (approxRankFun f)) ∧
    (∃ cR : ℕ, randComplexity f ≤ (cR : ℕ∞) ∧
      (cR : ℝ) ≤ 3 * 10 ^ 21 * (max 1 (Real.logb 2 (approxRankFun f))) ^ 2 *
        (Real.logb 2 (max 2 n)) ^ 2 * Real.logb 2 (max 4 (Real.logb 2 (max 2 n)))) ∧
    (∃ cQ : ℕ, PublicCoinQuantum.Q f ≤ (cQ : ℕ∞) ∧
      (cQ : ℝ) ≤ 2 * 10 ^ 16 * max 1 (Real.logb 2 (approxRankFun f)) *
        (Real.logb 2 (max 2 n)) ^ 2 * Real.logb 2 (max 4 (Real.logb 2 (max 2 n)))) :=
  ⟨theorem7_log_approxRank_lower hf,
   theorem7_randomized_upper hf,
   theorem7_quantum_upper hf⟩

/-- **Theorem 7 (Clean `approxRank ≥ 2` form)**: when `2 ≤ approxRankFun f`, `max 1` drops
leaving pure `log₂ (approxRankFun f)` factors. -/
theorem theorem7_log_approxRank_of_two_le {n : ℕ} {f : PartialBoolFun n}
    (hf : IsPermInvariant f) (hr : 2 ≤ approxRankFun f) :
    measureM f / 1440000 ≤ Real.logb 2 (approxRankFun f) ∧
    (∃ cR : ℕ, randComplexity f ≤ (cR : ℕ∞) ∧
      (cR : ℝ) ≤ 3 * 10 ^ 21 * (Real.logb 2 (approxRankFun f)) ^ 2 *
        (Real.logb 2 (max 2 n)) ^ 2 * Real.logb 2 (max 4 (Real.logb 2 (max 2 n)))) ∧
    (∃ cQ : ℕ, PublicCoinQuantum.Q f ≤ (cQ : ℕ∞) ∧
      (cQ : ℝ) ≤ 2 * 10 ^ 16 * Real.logb 2 (approxRankFun f) *
        (Real.logb 2 (max 2 n)) ^ 2 * Real.logb 2 (max 4 (Real.logb 2 (max 2 n)))) := by
  have h1 : 1 ≤ Real.logb 2 (approxRankFun f) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hr)
  simpa [max_eq_right h1] using theorem7_log_approxRank hf

/-! ### Part 3: Concrete Non-Vacuity Witnesses (`n = 2`) -/

/-- Two-bit set-intersection non-disjointness (`|x ∧ y| ≥ 1`), used as a concrete non-trivial
witness for Theorems 5, 6, 7, and 14. -/
@[expose] def witnessDisj2 : PartialBoolFun 2 :=
  ofTotal fun x y ↦ decide (0 < weight (bitAnd x y))

theorem witnessDisj2_isPermInvariant : IsPermInvariant witnessDisj2 := by
  intro x y σ
  have heq : bitAnd (permBitString σ x) (permBitString σ y) = (bitAnd x y) ∘ σ := rfl
  simp only [witnessDisj2, ofTotal_apply, heq, BitString.weight_comp_equiv]

theorem witnessDisj2_isPermInvariantTotal :
    IsPermInvariantTotal (fun x y : BitString 2 ↦ decide (0 < weight (bitAnd x y))) :=
  witnessDisj2_isPermInvariant

theorem witnessDisj2_isNonTrivial : IsNonTrivial witnessDisj2 := by
  refine ⟨1, by omega, 1, by omega, 0, 1, false, true, ?_, ?_, by decide⟩
  · have hcp : weight (bitAnd (canonicalPair 2 1 1 0).1 (canonicalPair 2 1 1 0).2) = 0 :=
      weight_bitAnd_canonicalPair (by omega) (by omega) (by omega)
    rw [sliceFun_eq_ite]
    simp [witnessDisj2, ofTotal_apply, hcp]
  · have hcp : weight (bitAnd (canonicalPair 2 1 1 1).1 (canonicalPair 2 1 1 1).2) = 1 :=
      weight_bitAnd_canonicalPair (by omega) (by omega) (by omega)
    rw [sliceFun_eq_ite]
    simp [witnessDisj2, ofTotal_apply, hcp]

theorem witnessDisj2_two_le_approxRankFun : 2 ≤ approxRankFun witnessDisj2 := by
  change 2 ≤ approxRank (2 / 3) witnessDisj2
  rw [le_approxRank_iff (by norm_num)]
  intro A hA
  let x₀ : BitString 2 := ![false, false]
  let x₁ : BitString 2 := ![true, false]
  let M : Matrix (Fin 2) (Fin 2) ℝ := A.submatrix ![x₀, x₁] ![x₀, x₁]
  have hf00 : witnessDisj2 x₀ x₀ = some false := by decide
  have hf01 : witnessDisj2 x₀ x₁ = some false := by decide
  have hf10 : witnessDisj2 x₁ x₀ = some false := by decide
  have hf11 : witnessDisj2 x₁ x₁ = some true := by decide
  have h00 : (1 / 3 : ℝ) ≤ M 0 0 := by
    have := (abs_sub_le_iff.mp (hA.1 x₀ x₀ false hf00)).2
    rw [optSignVal_some_false] at this
    change (1 / 3 : ℝ) ≤ A x₀ x₀
    linarith
  have h01 : (1 / 3 : ℝ) ≤ M 0 1 := by
    have := (abs_sub_le_iff.mp (hA.1 x₀ x₁ false hf01)).2
    rw [optSignVal_some_false] at this
    change (1 / 3 : ℝ) ≤ A x₀ x₁
    linarith
  have h10 : (1 / 3 : ℝ) ≤ M 1 0 := by
    have := (abs_sub_le_iff.mp (hA.1 x₁ x₀ false hf10)).2
    rw [optSignVal_some_false] at this
    change (1 / 3 : ℝ) ≤ A x₁ x₀
    linarith
  have h11 : M 1 1 ≤ -(1 / 3 : ℝ) := by
    have := (abs_sub_le_iff.mp (hA.1 x₁ x₁ true hf11)).1
    rw [optSignVal_some_true] at this
    change A x₁ x₁ ≤ -(1 / 3 : ℝ)
    linarith
  have hdet_lt : M.det < 0 := by
    rw [Matrix.det_fin_two]
    nlinarith
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet_lt.ne.isUnit
  obtain ⟨N, hMN⟩ := hunit.exists_right_inv
  have hrankM : 2 ≤ M.rank := by
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp [Matrix.rank_one]
      _ = (M * N).rank := by rw [hMN]
      _ ≤ M.rank := Matrix.rank_mul_le_left M N
  exact hrankM.trans (Matrix.rank_submatrix_le A ![x₀, x₁] ![x₀, x₁])

end Papers.lipics_stacs_2024_39
