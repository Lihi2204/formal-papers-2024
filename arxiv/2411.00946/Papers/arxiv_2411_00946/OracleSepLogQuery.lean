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

public import Papers.arxiv_2411_00946.BernsteinVazirani

import CslibFrontier.Foundations.Data.BitString.Enumeration
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle Separation Between Classical and Quantum Proof Queries at Polylogarithmic Queries

Completes Section 5.2 of Buhrman–Le Gall–Weggemans (`arXiv:2411.00946`) by combining the
`QCPCP_Q[log^c n]^O` upper bound from `BernsteinVazirani` with a BBBV hybrid diagonalization
defeating every non-adaptive classical-query `QCPCP[log^c n]^O` verifier:

* **`thm:3_ext`** (`thm_3_ext`, `main.tex:916-948`): for every `c > 0`, there exists an oracle `O`
  such that `QCPCP[⌈log₂(n+1)⌉^c]^O ⊊ QCPCP_Q[⌈log₂(n+1)⌉^c]^O`.

## Main results

* `Papers.arxiv_2411_00946.thm_3_ext` (`thm:3_ext`)
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### Countability of `NonAdaptiveQCPCPVerifier` and `Polynomial ℕ` -/

/-- Non-adaptive `QCPCP` verifiers form a countable type. -/
private theorem countable_nonAdaptiveQCPCPVerifier (p q : ℕ → ℕ) :
    Countable (NonAdaptiveQCPCPVerifier p q) := by
  let emb : NonAdaptiveQCPCPVerifier p q →
      UniformDualOracleCircuit ×
      {f : List Bool × List Bool → List ℕ //
        ComputableInPolyTime f (encPair encBits encBits) (encList encNat)} ×
      UniformDualOracleCircuit :=
    fun V => (V.sampler, ⟨V.decodeIndices, V.computableInPolyTime_decodeIndices⟩, V.verifier)
  have := countable_computableInPolyTime (encPair encBits encBits) (encList encNat)
  refine Function.Injective.countable (f := emb) fun V₁ V₂ h => ?_
  rcases V₁ with ⟨s₁, hs₁, d₁, hd₁, hl₁, v₁, hv₁, ho₁⟩
  rcases V₂ with ⟨s₂, hs₂, d₂, hd₂, hl₂, v₂, hv₂, ho₂⟩
  simp only [emb, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- Polynomials over `ℕ` form a countable type (via finite lists of coefficients). -/
private theorem countable_polynomial_nat : Countable (Polynomial ℕ) := by
  let emb : Polynomial ℕ → List ℕ := fun p =>
    (List.range (p.natDegree + 1)).map fun i => p.coeff i
  refine Function.Injective.countable (f := emb) fun p q h => ?_
  have hlen : p.natDegree + 1 = q.natDegree + 1 := by
    simpa [emb] using congrArg List.length h
  ext i
  by_cases hi : i < p.natDegree + 1
  · have hgi := congrArg (fun l => l[i]?) h
    simp only [emb, List.getElem?_map, List.getElem?_range hi,
      List.getElem?_range (by omega : i < q.natDegree + 1), Option.map_some, Option.some.injEq]
      at hgi
    exact hgi
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-! ### Super-Polynomial Gap and Single-Stage BBBV Defeat -/

/-- Super-polynomial growth: for `c > 0` and any `B C D : ℕ`, eventually
`4 * (C * (n + 1)^D) / √(2^L) + 4 * (C * (n + 1)^D) * √(2^(q + 1) / 2^L) < 1 / 6`
where `q = (Nat.clog 2 (n + 1))^c` and `L = (Nat.clog 2 (n + 1))^(c + 1)`. -/
private theorem exists_large_n_log_gap {c : ℕ} (hc : 0 < c) (B C D : ℕ) :
    ∃ n : ℕ,
      let q := (Nat.clog 2 (n + 1)) ^ c
      let L := (Nat.clog 2 (n + 1)) ^ (c + 1)
      B < L ∧ q + 1 ≤ L ∧
      (4 * (C * (n + 1) ^ D : ℝ) / Real.sqrt ((2 : ℝ) ^ L) +
        4 * (C * (n + 1) ^ D : ℝ) * Real.sqrt ((2 : ℝ) ^ (q + 1) / (2 : ℝ) ^ L) < 1 / 6) := by
  obtain ⟨m, hm6, hm_big⟩ : ∃ m : ℕ, 6 ≤ m ∧ B + 4 * C + 4 * D + 40 ≤ m :=
    ⟨max 6 (B + 4 * C + 4 * D + 40), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨n, hn_succ⟩ : ∃ n : ℕ, n + 1 = 2 ^ m :=
    ⟨2 ^ m - 1, Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have hclog : Nat.clog 2 (n + 1) = m := by
    rw [hn_succ, Nat.clog_pow 2 m (by omega)]
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [hclog]
    have h1 : m ≤ m ^ (c + 1) := Nat.le_self_pow (by omega) m
    omega
  · rw [hclog]
    have h1 : m ^ c * 2 ≤ m ^ c * m := Nat.mul_le_mul_left _ (by omega)
    have h2 : 1 ≤ m ^ c := Nat.one_le_pow c m (by omega)
    rw [pow_succ]; omega
  · have hn_succR : (n : ℝ) + 1 = (2 : ℝ) ^ m := by exact_mod_cast hn_succ
    rw [hclog, hn_succR]
    set q := m ^ c
    set L := m ^ (c + 1)
    have hdiff : L - (q + 1) ≥ 2 * (D * m + m) + 12 := by
      have hmc : m ≤ m ^ c := Nat.le_self_pow (by omega) m
      have hL_eq : L = q * m := pow_succ m c
      have h1 : m * (m - 1) ≤ q * (m - 1) := Nat.mul_le_mul_right (m - 1) hmc
      have h2 : q * (m - 1) = L - q := by
        rw [hL_eq, Nat.mul_sub_left_distrib, mul_one]
      have hm1 : 2 * D + 3 ≤ m - 1 := by omega
      have h4 : (2 * D + 3) * m ≤ (m - 1) * m := Nat.mul_le_mul_right m hm1
      have h5 : (2 * D + 3) * m = 2 * (D * m + m) + m := by ring
      have h6 : (m - 1) * m = m * (m - 1) := mul_comm _ _
      omega
    have h2C : (C : ℝ) ≤ (2 : ℝ) ^ m := by
      have h1 : C ≤ 2 ^ m := (by omega : C ≤ m).trans Nat.lt_two_pow_self.le
      exact_mod_cast h1
    have hCD : (C : ℝ) * ((2 : ℝ) ^ m) ^ D ≤ (2 : ℝ) ^ (D * m + m) := by
      rw [← pow_mul, mul_comm m D, pow_add]
      exact (mul_le_mul_of_nonneg_right h2C (by positivity)).trans_eq (mul_comm _ _)
    have hE_ge : (2 : ℝ) ^ (D * m + m + 6) ≤ Real.sqrt ((2 : ℝ) ^ (L - (q + 1))) := by
      rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hL_ge : (2 : ℝ) ^ (D * m + m + 6) ≤ Real.sqrt ((2 : ℝ) ^ L) :=
      hE_ge.trans (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (Nat.sub_le L (q + 1))))
    have hdiv_eq : (2 : ℝ) ^ (q + 1) / (2 : ℝ) ^ L = 1 / (2 : ℝ) ^ (L - (q + 1)) := by
      have hqL : q + 1 ≤ L := by omega
      have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ (q + 1) * (2 : ℝ) ^ (L - (q + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hqL]
      rw [hpow]
      have hne : (2 : ℝ) ^ (q + 1) ≠ 0 := by positivity
      field_simp [hne]
    have hsqrt_div : Real.sqrt ((2 : ℝ) ^ (q + 1) / (2 : ℝ) ^ L) =
        1 / Real.sqrt ((2 : ℝ) ^ (L - (q + 1))) := by
      rw [hdiv_eq, Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hterm1 : 4 * ((C : ℝ) * ((2 : ℝ) ^ m) ^ D) / Real.sqrt ((2 : ℝ) ^ L) ≤ 1 / 16 := by
      calc _ ≤ 4 * (2 : ℝ) ^ (D * m + m) / (2 : ℝ) ^ (D * m + m + 6) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hCD (by norm_num))
              (by positivity) hL_ge
        _ = 1 / 16 := by
            rw [pow_add (2 : ℝ) (D * m + m) 6]
            have hne : (2 : ℝ) ^ (D * m + m) ≠ 0 := by positivity
            field_simp [hne]; norm_num
    have hterm2 : 4 * ((C : ℝ) * ((2 : ℝ) ^ m) ^ D) *
        Real.sqrt ((2 : ℝ) ^ (q + 1) / (2 : ℝ) ^ L) ≤ 1 / 16 := by
      rw [hsqrt_div, mul_one_div]
      calc _ ≤ 4 * (2 : ℝ) ^ (D * m + m) / (2 : ℝ) ^ (D * m + m + 6) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hCD (by norm_num))
              (by positivity) hE_ge
        _ = 1 / 16 := by
            rw [pow_add (2 : ℝ) (D * m + m) 6]
            have hne : (2 : ℝ) ^ (D * m + m) ≠ 0 := by positivity
            field_simp [hne]; norm_num
    linarith

/-- BBBV defeat step for a single `NonAdaptiveQCPCPVerifier`: for sufficiently large `n` (with
`L = (Nat.clog 2 (n + 1)) ^ (c + 1) > prevBound`), either `V` fails soundness on `O_prev` or
there exists a hidden string `x*` of length `L` such that `V` fails completeness on
`insert x* O_prev`. -/
private theorem exists_defeat_nonAdaptive {c : ℕ} (hc : 0 < c)
    (p : Polynomial ℕ) (V : NonAdaptiveQCPCPVerifier (fun n => p.eval n)
      (fun n => (Nat.clog 2 (n + 1)) ^ c))
    (O_prev : Set (List Bool)) (prevBound : ℕ)
    (hO_prev : ∀ w ∈ O_prev, w.length ≤ prevBound) :
    ∃ (O_next : Set (List Bool)) (nextBound : ℕ),
      prevBound < nextBound ∧
      (∀ w : List Bool, w.length ≤ prevBound → (w ∈ O_next ↔ w ∈ O_prev)) ∧
      (∀ w ∈ O_next, w.length ≤ nextBound) ∧
      (∀ O : Set (List Bool), (∀ w, w.length ≤ nextBound → (w ∈ O ↔ w ∈ O_next)) →
        ¬ ((∀ x ∈ (logQueryProblem c O).yes, ∃ y, y.length = p.eval x.length ∧
              2 / 3 ≤ V.acceptProb O y x) ∧
           (∀ x ∈ (logQueryProblem c O).no, ∀ y, y.length = p.eval x.length →
              V.acceptProb O y x ≤ 1 / 3))) := by
  classical
  let q (n : ℕ) : ℕ := (Nat.clog 2 (n + 1)) ^ c
  let L (n : ℕ) : ℕ := (Nat.clog 2 (n + 1)) ^ (c + 1)
  obtain ⟨Cs, Ds, hCs⟩ := V.sampler.exists_poly_query_and_len_bound
  obtain ⟨Cv, Dv, hCv⟩ := V.verifier.exists_poly_query_and_len_bound
  obtain ⟨Co, Do, hCo⟩ := V.sampler.computableInPolyTime_outLen.polyBounded_length.exists_le
  let vInLen (n : ℕ) : ℕ := 2 * (2 * n + 1 + Co * (n + 1) ^ Do) + 1 + (n + 1) ^ c
  have hvIn_bound (n : ℕ) (x r ans : List Bool) (hx : x.length = n)
      (hr : r.length = V.sampler.outLen n) (ha : ans.length ≤ q n) :
      (encPair (encPair encBits encBits) encBits ((x, r), ans)).length ≤ vInLen n := by
    have hr_le : V.sampler.outLen n ≤ Co * (n + 1) ^ Do := by
      simpa [encUnary_apply] using hCo n
    have hq_le : q n ≤ (n + 1) ^ c := by
      have hl : Nat.clog 2 (n + 1) ≤ n := by
        rw [clog_two_succ_eq_length_encNat]; exact length_encNat_le_self n
      exact Nat.pow_le_pow_left (by omega) c
    simp only [length_encPair, encBits_apply, hx, hr]
    dsimp only [vInLen]; omega
  let C_vIn : ℕ := 4 + 2 * Co + 3
  let D_vIn : ℕ := max 1 (max Do c)
  have hvIn_le (n : ℕ) : vInLen n + 1 ≤ C_vIn * (n + 1) ^ D_vIn := by
    have h1 : n + 1 ≤ (n + 1) ^ D_vIn := Nat.le_self_pow (by dsimp [D_vIn]; omega) (n + 1)
    have h2 : (n + 1) ^ Do ≤ (n + 1) ^ D_vIn :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp [D_vIn]; omega)
    have h3 : (n + 1) ^ c ≤ (n + 1) ^ D_vIn :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp [D_vIn]; omega)
    dsimp only [vInLen, C_vIn]
    nlinarith
  let C_all : ℕ := max Cs (Cv * C_vIn ^ Dv)
  let D_all : ℕ := max Ds (D_vIn * Dv)
  have hTs_le (n : ℕ) : DualOracleGateCode.extQueryCount (V.sampler.gates n) ≤
      C_all * (n + 1) ^ D_all := by
    have h1 := (hCs n).1
    have h2 : (n + 1) ^ Ds ≤ (n + 1) ^ D_all :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
    exact h1.trans (Nat.mul_le_mul (le_max_left _ _) h2)
  have hTv_le (n m : ℕ) (hm : m ≤ vInLen n) :
      DualOracleGateCode.extQueryCount (V.verifier.gates m) ≤ C_all * (n + 1) ^ D_all := by
    have h1 := (hCv m).1
    have h2 : (m + 1) ^ Dv ≤ (C_vIn * (n + 1) ^ D_vIn) ^ Dv :=
      Nat.pow_le_pow_left ((by omega : m + 1 ≤ vInLen n + 1).trans (hvIn_le n)) Dv
    rw [mul_pow, ← pow_mul] at h2
    have h3 : (n + 1) ^ (D_vIn * Dv) ≤ (n + 1) ^ D_all :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
    calc DualOracleGateCode.extQueryCount (V.verifier.gates m)
        ≤ Cv * (m + 1) ^ Dv := h1
      _ ≤ Cv * (C_vIn ^ Dv * (n + 1) ^ (D_vIn * Dv)) := Nat.mul_le_mul_left Cv h2
      _ = (Cv * C_vIn ^ Dv) * (n + 1) ^ (D_vIn * Dv) := by ring
      _ ≤ C_all * (n + 1) ^ D_all := Nat.mul_le_mul (le_max_right _ _) h3
  -- Pass `2 * C_all` to absorb the factor `8` from `errSamp` (`4 * 2 * T`).
  obtain ⟨n, hLn_gt, _hqL, hgap_lt⟩ := exists_large_n_log_gap hc prevBound (2 * C_all) D_all
  let x₀ : List Bool := List.replicate n false
  have hx₀_len : x₀.length = n := List.length_replicate
  have hx₀_all : ∀ b ∈ x₀, b = false := fun b hb => List.eq_of_mem_replicate hb
  let nextBound : ℕ := max (L n) (max (maxExtAddrLen (V.sampler.gates n))
    (Cv * (vInLen n + 1) ^ Dv))
  have hnext_ge_L : L n ≤ nextBound := le_max_left _ _
  have hnext_gt_prev : prevBound < nextBound := lt_of_lt_of_le hLn_gt hnext_ge_L
  have hagree_acc (O₁ O₂ : Set (List Bool))
      (hag : ∀ w, w.length ≤ nextBound → (w ∈ O₁ ↔ w ∈ O₂)) (y : List Bool) :
      V.acceptProb O₁ y x₀ = V.acceptProb O₂ y x₀ := by
    have hsamp_eq : V.sampler.outputDist O₁ [] x₀ = V.sampler.outputDist O₂ [] x₀ := by
      rw [UniformDualOracleCircuit.outputDist_eq_measureOut]
      congr 1
      exact V.sampler.runState_congr_le_maxExtAddrLen fun w hw =>
        hag w (hw.trans (by rw [hx₀_len]; exact (le_max_left _ _).trans (le_max_right _ _)))
    rw [NonAdaptiveQCPCPVerifier.acceptProb_eq_tsum]
    rw [hsamp_eq]
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ (V.sampler.outputDist O₂ [] x₀).support
    · congr 1
      have hrlen := V.sampler.length_of_mem_support_outputDist O₂ [] x₀ hr
      rw [hx₀_len] at hrlen
      have hvin := hvIn_bound n x₀ r ((V.decodeIndices (x₀, r)).map fun i => y.getD i false)
        hx₀_len hrlen (by rw [List.length_map, ← hx₀_len]; exact V.indices_length_le x₀ r)
      rw [UniformDualOracleCircuit.acceptProb_eq_measureProb]
      congr 1
      exact V.verifier.runState_congr_le_maxExtAddrLen fun w hw => hag w (by
        have hlen_le := (hCv (encPair (encPair encBits encBits) encBits
          ((x₀, r), (V.decodeIndices (x₀, r)).map fun i => y.getD i false)).length).2
        have hmono : (encPair (encPair encBits encBits) encBits
            ((x₀, r), (V.decodeIndices (x₀, r)).map fun i => y.getD i false)).length + 1 ≤
            vInLen n + 1 := Nat.add_le_add_right hvin 1
        have hpow := Nat.mul_le_mul_left Cv (Nat.pow_le_pow_left hmono Dv)
        exact (hw.trans (hlen_le.trans hpow)).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · have h0 : V.sampler.outputDist O₂ [] x₀ r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hr
      simp [h0]
  -- Case 1: `V` already violates soundness on `O_prev` at `x₀`.
  by_cases hfail_no : ∃ y : List Bool, y.length = p.eval n ∧ 1 / 3 < V.acceptProb O_prev y x₀
  · obtain ⟨y, hylen, hyacc⟩ := hfail_no
    refine ⟨O_prev, nextBound, hnext_gt_prev, fun _ _ => Iff.rfl,
      fun w hw => (hO_prev w hw).trans hnext_gt_prev.le, fun O hO hV => ?_⟩
    have hx_no : x₀ ∈ (logQueryProblem c O).no := by
      refine ⟨hx₀_all, fun w hw hwl => ?_⟩
      have hwl' : w.length = L n := by simpa [hx₀_len, L] using hwl
      have hw_prev : w ∈ O_prev := (hO w (hwl'.le.trans hnext_ge_L)).mp hw
      have := hO_prev w hw_prev
      dsimp only [L] at hwl'
      omega
    have hsnd := hV.2 x₀ hx_no y (by rw [hx₀_len]; exact hylen)
    rw [hagree_acc O O_prev hO y] at hsnd
    linarith
  · -- Case 2: `V` accepts `x₀` with prob `≤ 1/3` on `O_prev`; average BBBV over `x*`.
    push Not at hfail_no
    let rImg : Finset (List Bool) :=
      Finset.univ.image (fun f : Fin (V.sampler.outLen n) → Bool => List.ofFn f)
    have hrImg_len (r : List Bool) (hr : r ∈ rImg) : r.length = V.sampler.outLen n := by
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hr
      exact List.length_ofFn
    have hrImg_zero (O : Set (List Bool)) (r : List Bool) (hr : r ∉ rImg) :
        V.sampler.outputDist O [] x₀ r = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun hs => by
        have hl := V.sampler.length_of_mem_support_outputDist O [] x₀ hs
        rw [hx₀_len] at hl
        exact hr (Finset.mem_image.mpr ⟨fun i => r[i.1]'(by omega), Finset.mem_univ _,
          List.ext_getElem (by simp [hl]) fun _ _ _ => by simp⟩)
    have hacc_fin (O : Set (List Bool)) (y : List Bool) :
        V.acceptProb O y x₀ = ∑ r ∈ rImg,
          (V.sampler.outputDist O [] x₀ r).toReal *
            V.verifier.acceptProb O [] (encPair (encPair encBits encBits) encBits
              ((x₀, r), (V.decodeIndices (x₀, r)).map fun i => y.getD i false)) := by
      rw [NonAdaptiveQCPCPVerifier.acceptProb_eq_tsum]
      rw [tsum_eq_sum (s := rImg)]
      intro r hr; simp [hrImg_zero O r hr]
    have hrImg_sum_one : ∑ r ∈ rImg, (V.sampler.outputDist O_prev [] x₀ r).toReal = 1 := by
      have h1 := (V.sampler.outputDist O_prev [] x₀).tsum_coe
      rw [tsum_eq_sum (s := rImg) (fun r hr => hrImg_zero O_prev r hr)] at h1
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h2
    let A_set : Finset (List Bool) :=
      (Finset.range (q n + 1)).biUnion fun k => (enumList k).toFinset
    have hA_len (a : List Bool) (ha : a ∈ A_set) : a.length ≤ q n := by
      obtain ⟨k, hk, hak⟩ := Finset.mem_biUnion.mp ha
      have hkl : k < q n + 1 := Finset.mem_range.mp hk
      have hal : a.length = k := mem_enumList.mp (List.mem_toFinset.mp hak)
      omega
    have hA_card : A_set.card ≤ 2 ^ (q n + 1) := by
      have h1 : A_set.card ≤ ∑ k ∈ Finset.range (q n + 1), (enumList k).toFinset.card :=
        Finset.card_biUnion_le
      have h2 : ∀ k ∈ Finset.range (q n + 1), (enumList k).toFinset.card ≤ 2 ^ k := fun k _ =>
        (List.toFinset_card_le _).trans_eq (length_enumList k)
      have h3 : ∑ k ∈ Finset.range (q n + 1), 2 ^ k = 2 ^ (q n + 1) - 1 := by
        induction q n + 1 with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
      have hpos : 1 ≤ 2 ^ (q n + 1) := Nat.one_le_two_pow
      exact (h1.trans (Finset.sum_le_sum h2)).trans (by omega)
    have hA_mem (r y : List Bool) :
        ((V.decodeIndices (x₀, r)).map fun i => y.getD i false) ∈ A_set := by
      refine Finset.mem_biUnion.mpr ⟨((V.decodeIndices (x₀, r)).map fun i => y.getD i false).length,
        Finset.mem_range.mpr ?_, List.mem_toFinset.mpr (mem_enumList.mpr rfl)⟩
      rw [List.length_map, ← hx₀_len]
      exact Nat.lt_succ_of_le (V.indices_length_le x₀ r)
    let errSamp (x : Fin (L n) → Bool) : ℝ :=
      4 * ‖V.sampler.runState (insert (List.ofFn x) O_prev) [] x₀ -
        V.sampler.runState O_prev [] x₀‖
    let errVer (x : Fin (L n) → Bool) (r : List Bool) : ℝ :=
      Real.sqrt (∑ a ∈ A_set,
        4 * ‖V.verifier.runState (insert (List.ofFn x) O_prev) []
              (encPair (encPair encBits encBits) encBits ((x₀, r), a)) -
            V.verifier.runState O_prev []
              (encPair (encPair encBits encBits) encBits ((x₀, r), a))‖ ^ 2)
    have hdiff_pt (x : Fin (L n) → Bool) (y : List Bool) :
        |V.acceptProb (insert (List.ofFn x) O_prev) y x₀ - V.acceptProb O_prev y x₀| ≤
          errSamp x + ∑ r ∈ rImg, (V.sampler.outputDist O_prev [] x₀ r).toReal * errVer x r := by
      rw [hacc_fin, hacc_fin, ← Finset.sum_sub_distrib]
      let Ox := insert (List.ofFn x) O_prev
      have hsplit (r : List Bool) :
          (V.sampler.outputDist Ox [] x₀ r).toReal *
            V.verifier.acceptProb Ox [] (encPair (encPair encBits encBits) encBits
              ((x₀, r), (V.decodeIndices (x₀, r)).map fun i => y.getD i false)) -
          (V.sampler.outputDist O_prev [] x₀ r).toReal *
            V.verifier.acceptProb O_prev [] (encPair (encPair encBits encBits) encBits
              ((x₀, r), (V.decodeIndices (x₀, r)).map fun i => y.getD i false)) =
          ((V.sampler.outputDist Ox [] x₀ r).toReal -
              (V.sampler.outputDist O_prev [] x₀ r).toReal) *
            V.verifier.acceptProb Ox [] (encPair (encPair encBits encBits) encBits
              ((x₀, r), (V.decodeIndices (x₀, r)).map fun i => y.getD i false)) +
          (V.sampler.outputDist O_prev [] x₀ r).toReal *
            (V.verifier.acceptProb Ox [] (encPair (encPair encBits encBits) encBits
              ((x₀, r), (V.decodeIndices (x₀, r)).map fun i => y.getD i false)) -
             V.verifier.acceptProb O_prev [] (encPair (encPair encBits encBits) encBits
              ((x₀, r), (V.decodeIndices (x₀, r)).map fun i => y.getD i false))) := by ring
      rw [Finset.sum_congr rfl (fun r _ => hsplit r), Finset.sum_add_distrib]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · calc |∑ r ∈ rImg, _ * _|
            ≤ ∑ r ∈ rImg, |(V.sampler.outputDist Ox [] x₀ r).toReal -
                (V.sampler.outputDist O_prev [] x₀ r).toReal| * 1 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
              rw [abs_mul, abs_of_nonneg (V.verifier.acceptProb_nonneg _ _ _)]
              exact mul_le_mul_of_nonneg_left (V.verifier.acceptProb_le_one _ _ _) (abs_nonneg _)
          _ ≤ errSamp x := by
              simpa only [mul_one, errSamp] using
                sum_abs_outputDist_sub_le V.sampler O_prev Ox [] x₀ rImg
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        set a := (V.decodeIndices (x₀, r)).map fun i => y.getD i false
        have h1 := abs_acceptProb_sub_le V.verifier O_prev Ox []
          (encPair (encPair encBits encBits) encBits ((x₀, r), a))
        have h2 : (2 * ‖V.verifier.runState Ox [] (encPair (encPair encBits encBits) encBits
              ((x₀, r), a)) -
            V.verifier.runState O_prev [] (encPair (encPair encBits encBits) encBits
              ((x₀, r), a))‖) ^ 2 ≤
          ∑ a' ∈ A_set, 4 * ‖V.verifier.runState Ox []
              (encPair (encPair encBits encBits) encBits ((x₀, r), a')) -
            V.verifier.runState O_prev []
              (encPair (encPair encBits encBits) encBits ((x₀, r), a'))‖ ^ 2 := by
          rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
          exact Finset.single_le_sum
            (f := fun a' => 4 * ‖V.verifier.runState Ox []
                (encPair (encPair encBits encBits) encBits ((x₀, r), a')) -
              V.verifier.runState O_prev []
                (encPair (encPair encBits encBits) encBits ((x₀, r), a'))‖ ^ 2)
            (fun _ _ => by positivity) (hA_mem r y)
        exact h1.trans (Real.le_sqrt_of_sq_le h2)
    -- Average `errSamp` and `errVer · r` over `x : Fin (L n) → Bool` via Cauchy–Schwarz + BBBV.
    let T_bd : ℝ := ((C_all : ℝ) * ((n + 1 : ℝ)) ^ D_all)
    have hcardX : ((Finset.univ : Finset (Fin (L n) → Bool)).card : ℝ) = (2 : ℝ) ^ L n := by
      simp [Fintype.card_fin, Fintype.card_bool]
    have havg_samp : Finset.univ.expect errSamp ≤ 8 * T_bd / Real.sqrt ((2 : ℝ) ^ L n) := by
      have hsum_sq : ∑ x : Fin (L n) → Bool, errSamp x ^ 2 ≤ 64 * T_bd ^ 2 := by
        have hbb := sum_norm_sq_runState_sub_insert_le V.sampler O_prev [] x₀ (L n)
        have hT : (DualOracleGateCode.extQueryCount (V.sampler.gates x₀.length) : ℝ) ≤ T_bd := by
          rw [hx₀_len]; dsimp only [T_bd]; exact_mod_cast hTs_le n
        have h1 : ∑ x : Fin (L n) → Bool, errSamp x ^ 2 =
            16 * ∑ x : Fin (L n) → Bool,
              ‖V.sampler.runState (insert (List.ofFn x) O_prev) [] x₀ -
                V.sampler.runState O_prev [] x₀‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by dsimp [errSamp]; ring
        rw [h1]
        have hTsq :
            (DualOracleGateCode.extQueryCount (V.sampler.gates x₀.length) : ℝ) ^ 2 ≤ T_bd ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hT 2
        nlinarith
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (L n) → Bool)))
        (f := errSamp)
      rw [hcardX] at hcs
      have hsq : (Finset.univ.expect errSamp) ^ 2 ≤ (8 * T_bd / Real.sqrt ((2 : ℝ) ^ L n)) ^ 2 := by
        rw [Finset.expect_eq_sum_div_card, hcardX, div_pow, div_pow, Real.sq_sqrt (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (∑ x : Fin (L n) → Bool, errSamp x) ^ 2 ≤ (2 : ℝ) ^ L n * (64 * T_bd ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
        nlinarith [show (8 * T_bd) ^ 2 = 64 * T_bd ^ 2 by ring,
          show ((2 : ℝ) ^ L n) ^ 2 = (2 : ℝ) ^ L n * (2 : ℝ) ^ L n by ring]
      have hnn1 : 0 ≤ Finset.univ.expect errSamp :=
        Finset.expect_nonneg fun _ _ => mul_nonneg (by norm_num) (norm_nonneg _)
      exact (sq_le_sq₀ hnn1 (by positivity)).mp hsq
    have havg_ver (r : List Bool) (hr : r ∈ rImg) :
        Finset.univ.expect (fun x => errVer x r) ≤
          8 * T_bd * Real.sqrt ((2 : ℝ) ^ (q n + 1) / (2 : ℝ) ^ L n) := by
      have hsum_sq : ∑ x : Fin (L n) → Bool, errVer x r ^ 2 ≤
          16 * T_bd ^ 2 * (2 : ℝ) ^ (q n + 1) := by
        have hsq_pt (x : Fin (L n) → Bool) :
            errVer x r ^ 2 = ∑ a ∈ A_set,
              4 * ‖V.verifier.runState (insert (List.ofFn x) O_prev) []
                    (encPair (encPair encBits encBits) encBits ((x₀, r), a)) -
                  V.verifier.runState O_prev []
                    (encPair (encPair encBits encBits) encBits ((x₀, r), a))‖ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
        simp_rw [hsq_pt]
        rw [Finset.sum_comm]
        calc ∑ a ∈ A_set, ∑ x : Fin (L n) → Bool,
              4 * ‖V.verifier.runState (insert (List.ofFn x) O_prev) []
                    (encPair (encPair encBits encBits) encBits ((x₀, r), a)) -
                  V.verifier.runState O_prev []
                    (encPair (encPair encBits encBits) encBits ((x₀, r), a))‖ ^ 2
            ≤ ∑ _a ∈ A_set, (16 * T_bd ^ 2) := by
              refine Finset.sum_le_sum fun a ha => ?_
              rw [← Finset.mul_sum]
              have hbb := sum_norm_sq_runState_sub_insert_le V.verifier O_prev []
                (encPair (encPair encBits encBits) encBits ((x₀, r), a)) (L n)
              have hlen_le := hvIn_bound n x₀ r a hx₀_len (hrImg_len r hr) (hA_len a ha)
              have hTv : (DualOracleGateCode.extQueryCount (V.verifier.gates
                  (encPair (encPair encBits encBits) encBits ((x₀, r), a)).length) : ℝ) ≤ T_bd := by
                dsimp only [T_bd]; exact_mod_cast hTv_le n _ hlen_le
              have hTvsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hTv 2
              nlinarith
          _ = (A_set.card : ℝ) * (16 * T_bd ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (q n + 1) * (16 * T_bd ^ 2) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hA_card) (by positivity)
          _ = 16 * T_bd ^ 2 * (2 : ℝ) ^ (q n + 1) := by ring
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (L n) → Bool)))
        (f := fun x => errVer x r)
      rw [hcardX] at hcs
      have hsq : (Finset.univ.expect (fun x => errVer x r)) ^ 2 ≤
          (4 * T_bd * Real.sqrt ((2 : ℝ) ^ (q n + 1) / (2 : ℝ) ^ L n)) ^ 2 := by
        rw [Finset.expect_eq_sum_div_card, hcardX, div_pow, mul_pow,
          Real.sq_sqrt (by positivity), mul_div_assoc',
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (∑ x : Fin (L n) → Bool, errVer x r) ^ 2 ≤
            (2 : ℝ) ^ L n * (16 * T_bd ^ 2 * (2 : ℝ) ^ (q n + 1)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
        nlinarith [show (4 * T_bd) ^ 2 = 16 * T_bd ^ 2 by ring,
          show ((2 : ℝ) ^ L n) ^ 2 = (2 : ℝ) ^ L n * (2 : ℝ) ^ L n by ring]
      have hnn1 : 0 ≤ Finset.univ.expect (fun x => errVer x r) :=
        Finset.expect_nonneg fun _ _ => Real.sqrt_nonneg _
      have h4 := (sq_le_sq₀ hnn1 (by positivity)).mp hsq
      have h4le8 : 4 * T_bd * Real.sqrt ((2 : ℝ) ^ (q n + 1) / (2 : ℝ) ^ L n) ≤
          8 * T_bd * Real.sqrt ((2 : ℝ) ^ (q n + 1) / (2 : ℝ) ^ L n) := by
        have hpos : 0 ≤ T_bd * Real.sqrt ((2 : ℝ) ^ (q n + 1) / (2 : ℝ) ^ L n) := by
          dsimp only [T_bd]; positivity
        linarith
      exact h4.trans h4le8
    -- Total average perturbation is `< 1 / 6`, so some `x*` satisfies perturbation `< 1 / 6`.
    let totalErr (x : Fin (L n) → Bool) : ℝ :=
      errSamp x + ∑ r ∈ rImg, (V.sampler.outputDist O_prev [] x₀ r).toReal * errVer x r
    have havg_tot : Finset.univ.expect totalErr < 1 / 6 := by
      have hlin : Finset.univ.expect totalErr =
          Finset.univ.expect errSamp +
            ∑ r ∈ rImg, (V.sampler.outputDist O_prev [] x₀ r).toReal *
              Finset.univ.expect (fun x => errVer x r) := by
        dsimp only [totalErr]
        rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ => (Finset.mul_expect ..).symm
      have hsum_ver :
          ∑ r ∈ rImg, (V.sampler.outputDist O_prev [] x₀ r).toReal *
            Finset.univ.expect (fun x => errVer x r) ≤
          8 * T_bd * Real.sqrt ((2 : ℝ) ^ (q n + 1) / (2 : ℝ) ^ L n) := by
        calc _ ≤ ∑ r ∈ rImg, (V.sampler.outputDist O_prev [] x₀ r).toReal *
                (8 * T_bd * Real.sqrt ((2 : ℝ) ^ (q n + 1) / (2 : ℝ) ^ L n)) :=
              Finset.sum_le_sum fun r hr =>
                mul_le_mul_of_nonneg_left (havg_ver r hr) ENNReal.toReal_nonneg
          _ = (∑ r ∈ rImg, (V.sampler.outputDist O_prev [] x₀ r).toReal) *
                (8 * T_bd * Real.sqrt ((2 : ℝ) ^ (q n + 1) / (2 : ℝ) ^ L n)) :=
              (Finset.sum_mul ..).symm
          _ = 8 * T_bd * Real.sqrt ((2 : ℝ) ^ (q n + 1) / (2 : ℝ) ^ L n) := by
              rw [hrImg_sum_one, one_mul]
      have hgap' : 8 * T_bd / Real.sqrt ((2 : ℝ) ^ L n) +
          8 * T_bd * Real.sqrt ((2 : ℝ) ^ (q n + 1) / (2 : ℝ) ^ L n) < 1 / 6 := by
        dsimp only [T_bd, q, L]
        convert hgap_lt using 1
        push_cast; ring
      linarith
    have hex_x : ∃ x : Fin (L n) → Bool, totalErr x < 1 / 6 := by
      by_contra hall
      push Not at hall
      have hge : 1 / 6 ≤ Finset.univ.expect totalErr := by
        calc (1 / 6 : ℝ) = Finset.univ.expect (fun _ : Fin (L n) → Bool => (1 / 6 : ℝ)) :=
              (Finset.expect_const Finset.univ_nonempty (1 / 6 : ℝ)).symm
          _ ≤ Finset.univ.expect totalErr := Finset.expect_le_expect fun x _ => hall x
      linarith
    obtain ⟨x_star, hx_star⟩ := hex_x
    let O_next : Set (List Bool) := insert (List.ofFn x_star) O_prev
    refine ⟨O_next, nextBound, hnext_gt_prev, ?_, ?_, ?_⟩
    · intro w hw
      have hne : w ≠ List.ofFn x_star := fun h => by
        have hlen := congrArg List.length h
        rw [List.length_ofFn] at hlen; dsimp only [L] at hlen; omega
      simp [O_next, hne]
    · intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · rw [List.length_ofFn]; exact hnext_ge_L
      · exact (hO_prev w hw).trans hnext_gt_prev.le
    · intro O hO hV
      have hx_yes : x₀ ∈ (logQueryProblem c O).yes := by
        refine ⟨hx₀_all, List.ofFn x_star, ?_, by rw [List.length_ofFn, hx₀_len]⟩
        exact (hO _ (by rw [List.length_ofFn]; exact hnext_ge_L)).mpr (Set.mem_insert _ _)
      obtain ⟨y, hylen, hy_ge⟩ := hV.1 x₀ hx_yes
      rw [hagree_acc O O_next hO y] at hy_ge
      have hno_y : V.acceptProb O_prev y x₀ ≤ 1 / 3 := hfail_no y (by rw [← hx₀_len]; exact hylen)
      have hdiff_y : |V.acceptProb O_next y x₀ - V.acceptProb O_prev y x₀| ≤ totalErr x_star :=
        hdiff_pt x_star y
      have hup := (abs_le.mp hdiff_y).2
      linarith

/-! ### Stage-by-Stage Diagonalization and Theorem `thm:3_ext` -/

/-- **Theorem `thm:3_ext`** (`main.tex:916-948`): for every constant `c > 0`, there exists an
oracle `O` such that `QCPCP[⌈log₂(n+1)⌉^c]^O ⊊ QCPCP_Q[⌈log₂(n+1)⌉^c]^O`. -/
theorem thm_3_ext {c : ℕ} (hc : 0 < c) :
    ∃ O : Set (List Bool),
      QCPCP_O (fun n => (Nat.clog 2 (n + 1)) ^ c) O ⊂
        QCPCP_Q_O (fun n => (Nat.clog 2 (n + 1)) ^ c) O := by
  classical
  let q (n : ℕ) : ℕ := (Nat.clog 2 (n + 1)) ^ c
  let Cand := Σ p : Polynomial ℕ, NonAdaptiveQCPCPVerifier (fun n => p.eval n) q
  have : Countable (Polynomial ℕ) := countable_polynomial_nat
  have (p : Polynomial ℕ) : Countable (NonAdaptiveQCPCPVerifier (fun n => p.eval n) q) :=
    countable_nonAdaptiveQCPCPVerifier (fun n => p.eval n) q
  have : Countable Cand := inferInstance
  let encCand : Encodable Cand := Encodable.ofCountable Cand
  -- Build a monotone chain of finite-length-bounded oracles defeating every `(p, V) : Cand`.
  let State := {st : Set (List Bool) × ℕ // ∀ w ∈ st.1, w.length ≤ st.2}
  let step : ℕ → State → State := fun k st =>
    match encCand.decode k with
    | none => st
    | some ⟨p, V⟩ =>
      let hex := exists_defeat_nonAdaptive hc p V st.1.1 st.1.2 st.2
      let O' := Classical.choose hex
      let B' := Classical.choose (Classical.choose_spec hex)
      let hspec := Classical.choose_spec (Classical.choose_spec hex)
      ⟨(O', B'), hspec.2.2.1⟩
  let seq : ℕ → State := fun k => Nat.rec ⟨(∅, 0), fun _ h => False.elim h⟩ step k
  have hstep_le (k : ℕ) : (seq k).1.2 ≤ (seq (k + 1)).1.2 := by
    change (seq k).1.2 ≤ (step k (seq k)).1.2
    dsimp only [step]
    cases h : encCand.decode k with
    | none => exact le_rfl
    | some cnd =>
      rcases cnd with ⟨p, V⟩
      exact (Classical.choose_spec (Classical.choose_spec
        (exists_defeat_nonAdaptive hc p V (seq k).1.1 (seq k).1.2 (seq k).2))).1.le
  have hstep_agree (k : ℕ) (w : List Bool) (hw : w.length ≤ (seq k).1.2) :
      w ∈ (seq (k + 1)).1.1 ↔ w ∈ (seq k).1.1 := by
    change w ∈ (step k (seq k)).1.1 ↔ w ∈ (seq k).1.1
    dsimp only [step]
    cases h : encCand.decode k with
    | none => exact Iff.rfl
    | some cnd =>
      rcases cnd with ⟨p, V⟩
      exact (Classical.choose_spec (Classical.choose_spec
        (exists_defeat_nonAdaptive hc p V (seq k).1.1 (seq k).1.2 (seq k).2))).2.1 w hw
  have hmono_bound : ∀ {k m : ℕ}, k ≤ m → (seq k).1.2 ≤ (seq m).1.2 := by
    intro k m hkm
    induction hkm with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hstep_le _)
  have hmono_agree : ∀ {k m : ℕ}, k ≤ m → ∀ w : List Bool, w.length ≤ (seq k).1.2 →
      (w ∈ (seq m).1.1 ↔ w ∈ (seq k).1.1) := by
    intro k m hkm
    induction hkm with
    | refl => intro _ _; exact Iff.rfl
    | @step m hkm ih =>
      intro w hw
      exact (hstep_agree m w (hw.trans (hmono_bound hkm))).trans (ih w hw)
  let O_star : Set (List Bool) := ⋃ k : ℕ, (seq k).1.1
  have hO_star_agree (k : ℕ) (w : List Bool) (hw : w.length ≤ (seq k).1.2) :
      w ∈ O_star ↔ w ∈ (seq k).1.1 := by
    constructor
    · intro hmem
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hmem
      rcases le_total k m with hkm | hmk
      · exact (hmono_agree hkm w hw).mp hm
      · exact (hmono_agree hmk w ((seq m).2 w hm)).mpr hm
    · intro hmem
      exact Set.mem_iUnion.mpr ⟨k, hmem⟩
  refine ⟨O_star, QCPCP_O_subset_QCPCP_Q_O (computableInPolyTime_clog_pow c) O_star, fun hsub => ?_⟩
  have hmem_Q : logQueryProblem c O_star ∈ QCPCP_Q_O q O_star :=
    logQueryProblem_mem_QCPCP_Q_O hc O_star
  have hmem_C : logQueryProblem c O_star ∈ QCPCP_O q O_star := hsub hmem_Q
  obtain ⟨p, V, hV_yes, hV_no⟩ := Set.mem_iUnion.mp hmem_C
  let k := encCand.encode ⟨p, V⟩
  have hdec : encCand.decode k = some ⟨p, V⟩ := encCand.encodek ⟨p, V⟩
  have hdefeat :
      ∀ O : Set (List Bool), (∀ w, w.length ≤ (seq (k + 1)).1.2 → (w ∈ O ↔ w ∈ (seq (k + 1)).1.1)) →
        ¬ ((∀ x ∈ (logQueryProblem c O).yes, ∃ y, y.length = p.eval x.length ∧
              2 / 3 ≤ V.acceptProb O y x) ∧
           (∀ x ∈ (logQueryProblem c O).no, ∀ y, y.length = p.eval x.length →
              V.acceptProb O y x ≤ 1 / 3)) := by
    have hspec := Classical.choose_spec (Classical.choose_spec
      (exists_defeat_nonAdaptive hc p V (seq k).1.1 (seq k).1.2 (seq k).2))
    have hseq_eq : seq (k + 1) =
        ⟨(Classical.choose (exists_defeat_nonAdaptive hc p V (seq k).1.1 (seq k).1.2 (seq k).2),
          Classical.choose (Classical.choose_spec
            (exists_defeat_nonAdaptive hc p V (seq k).1.1 (seq k).1.2 (seq k).2))),
          hspec.2.2.1⟩ := by
      change step k (seq k) = _
      simp only [step, hdec]
    rw [hseq_eq]
    exact hspec.2.2.2
  exact hdefeat O_star (hO_star_agree (k + 1)) ⟨hV_yes, hV_no⟩

end Papers.arxiv_2411_00946
