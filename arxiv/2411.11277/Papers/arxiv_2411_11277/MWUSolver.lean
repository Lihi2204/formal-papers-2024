module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11277.Defs
public import Papers.arxiv_2411_11277.PrefixCoverage
public import Papers.arxiv_2411_11277.Oracle
public import Papers.arxiv_2411_11277.MWU
public import Papers.arxiv_2411_11277.MWUMPC
public import Papers.arxiv_2411_11277.ParMPC
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Maximum-Coverage LP Solver (Theorem 2 and Wide-Memory Variant)

This module formalizes Theorem 2 (`thm:solving-mkc-lp`, `main.tex:186-198, 325-327`) and the
wide-memory LP-solver variant (`main.tex:129`) of Bui and Vu (`arXiv:2411.11277`) by running
Algorithm 2 (`mwuProtocol`) across a geometric grid of objective-value guesses in parallel batches
via `parSteps`.

## Main definitions

- `lpGuess`, `lpNumGuesses`, `lpBatchSize`, `lpNumBatches`, `lpSolverEval`: Geometric grid search
  over objective values `L` using Algorithm 2 (`main.tex:325-327`).
- `lpSolverProtocol`, `lpSolverWideProtocol`: Constructive batched (`O(1/ε³ · log N · log m)`
  rounds, `O~(N)` bits) and wide-memory (`O(1/ε² · log N · log m)` rounds, `O~(N/ε)` bits)
  bitstring MPC protocols for Theorem 2 and Remark L129.

## Main results

- `exists_lpGuess_approx`, `lpSolverEval_spec`: Exact `(1 - ε) OPT` objective guarantee and
  `(1 + ε)`-approximate `Π₁` feasibility for all `OPT ≥ 0` and `0 < ε ≤ 1 / 4`.
- `thm_solving_mkc_lp`: Theorem 2 (`main.tex:186-198, 325-327`) in `O(1/ε³ · log N · log m)`
  rounds and `O~(N)` strict symmetric bandwidth.
- `thm_solving_mkc_lp_wide_memory`: Wide-memory LP solver (`main.tex:129`) in
  `O(1/ε² · log N · log m)` rounds and `O~(N / ε)` strict symmetric bandwidth.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators
open Cslib.Probability.PMF

/-! ### Geometric Guess Grid and Pure LP Solver (`main.tex:325-327`) -/

/-- The `q`-th objective-value guess in the geometric grid (`main.tex:325`):
`q = 0` yields `0`, and `q + 1` yields `min n ⌊(1 + ε / 2)^q⌋`. -/
@[expose] noncomputable def lpGuess (n : ℕ) (ε : ℝ) (q : ℕ) : ℕ :=
  if q = 0 then 0 else min n (Nat.floor ((1 + ε / 2) ^ (q - 1)))

/-- Total number of geometric guesses `Q = ⌈4 ln(n + 2) / ε⌉ + 2 = O(1/ε · log n)`
(`main.tex:325`). -/
@[expose] noncomputable def lpNumGuesses (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (4 * Real.log ((n : ℝ) + 2) / ε) + 2

/-- Parallel batch width `G = Nat.clog 2 (n + 2) + 1 = Θ(log n)` (`main.tex:327`). -/
@[expose] def lpBatchSize (n : ℕ) : ℕ :=
  Nat.clog 2 (n + 2) + 1

/-- Number of sequential batches `⌈Q / G⌉ = O(1 / ε)` (`main.tex:327`). -/
@[expose] noncomputable def lpNumBatches (n : ℕ) (ε : ℝ) : ℕ :=
  (lpNumGuesses n ε + lpBatchSize n - 1) / lpBatchSize n

/-- Every guess lies in `[0, n]`. -/
theorem lpGuess_le_n (n : ℕ) (ε : ℝ) (q : ℕ) : lpGuess n ε q ≤ n := by
  unfold lpGuess
  split_ifs
  · exact Nat.zero_le n
  · exact Nat.min_le_left _ _

/-- Key geometric-grid density lemma: for any `opt ≤ n` and `0 < ε ≤ 1 / 4`, there exists
`q < lpNumGuesses n ε` such that `lpGuess n ε q ≤ opt` and `(1 - ε) * opt ≤ lpGuess n ε q`. -/
theorem exists_lpGuess_approx {n : ℕ} {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    {opt : ℕ} (hopt : opt ≤ n) :
    ∃ q < lpNumGuesses n ε, lpGuess n ε q ≤ opt ∧ (1 - ε) * (opt : ℝ) ≤ (lpGuess n ε q : ℝ) := by
  by_cases hopt0 : opt = 0
  · subst hopt0
    refine ⟨0, ?_, by simp [lpGuess], by simp [lpGuess]⟩
    unfold lpNumGuesses; omega
  · have hopt1 : 1 ≤ opt := Nat.pos_of_ne_zero hopt0
    let Q := lpNumGuesses n ε - 1
    have hQ_ge : 1 ≤ Q := by unfold Q lpNumGuesses; omega
    have hlog_step : ε / 4 ≤ Real.log (1 + ε / 2) := by
      have hpos : (0 : ℝ) < 1 + ε / 2 := by linarith
      have h1 := Real.one_sub_inv_le_log_of_pos hpos
      have h2 : ε / 4 ≤ 1 - (1 + ε / 2)⁻¹ := by
        have hne : (1 + ε / 2 : ℝ) ≠ 0 := hpos.ne'
        rw [show (1 : ℝ) - (1 + ε / 2)⁻¹ = (ε / 2) / (1 + ε / 2) by field_simp [hne]; ring]
        rw [le_div_iff₀ hpos]
        nlinarith
      linarith
    have hpow_top : (n : ℝ) + 2 ≤ (1 + ε / 2) ^ (Q - 1) := by
      have hQ1 : 4 * Real.log ((n : ℝ) + 2) / ε ≤ ((Q - 1 : ℕ) : ℝ) := by
        have hEq : Q - 1 = Nat.ceil (4 * Real.log ((n : ℝ) + 2) / ε) := by
          unfold Q lpNumGuesses; omega
        rw [hEq]
        exact Nat.le_ceil _
      have hlog_le : Real.log ((n : ℝ) + 2) ≤ ((Q - 1 : ℕ) : ℝ) * Real.log (1 + ε / 2) := by
        calc
          Real.log ((n : ℝ) + 2) = (4 * Real.log ((n : ℝ) + 2) / ε) * (ε / 4) := by
            field_simp [hε_pos.ne']
          _ ≤ ((Q - 1 : ℕ) : ℝ) * Real.log (1 + ε / 2) :=
            mul_le_mul hQ1 hlog_step (by positivity) (Nat.cast_nonneg _)
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) + 2), Real.exp_nat_mul,
        Real.exp_log (by linarith : (0 : ℝ) < 1 + ε / 2)] at hexp
      exact hexp
    let S : Finset ℕ := (Finset.range Q).filter (fun j ↦ Nat.floor ((1 + ε / 2) ^ j) ≤ opt)
    have h0S : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simp; omega⟩
    have hSne : S.Nonempty := ⟨0, h0S⟩
    let jStar := S.max' hSne
    have hjStar_mem : jStar ∈ S := Finset.max'_mem S hSne
    have hjStar_lt : jStar < Q := Finset.mem_range.mp (Finset.mem_filter.mp hjStar_mem).1
    have hjStar_le : Nat.floor ((1 + ε / 2) ^ jStar) ≤ opt := (Finset.mem_filter.mp hjStar_mem).2
    have hnext_gt : opt < Nat.floor ((1 + ε / 2) ^ (jStar + 1)) := by
      by_cases hlt : jStar + 1 < Q
      · by_contra hle
        push Not at hle
        have hmem : jStar + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩
        have hmax := Finset.le_max' S (jStar + 1) hmem
        omega
      · have heq : jStar + 1 = Q := by omega
        have hle_Q : (n : ℝ) + 2 ≤ (1 + ε / 2) ^ (jStar + 1) := by
          have h1 : (1 + ε / 2) ^ (Q - 1) ≤ (1 + ε / 2) ^ Q :=
            pow_le_pow_right₀ (by linarith) (Nat.sub_le Q 1)
          rw [heq]; linarith
        have hfl : n + 2 ≤ Nat.floor ((1 + ε / 2) ^ (jStar + 1)) :=
          (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hle_Q)
        omega
    have hreal_next : (opt : ℝ) + 1 ≤ (1 + ε / 2) ^ (jStar + 1) := by
      have h1 : (opt + 1 : ℕ) ≤ Nat.floor ((1 + ε / 2) ^ (jStar + 1)) := hnext_gt
      have h2 : ((opt + 1 : ℕ) : ℝ) ≤ (Nat.floor ((1 + ε / 2) ^ (jStar + 1)) : ℝ) := by
        exact_mod_cast h1
      have h3 := Nat.floor_le (by positivity : (0 : ℝ) ≤ (1 + ε / 2) ^ (jStar + 1))
      push_cast at h2
      linarith
    have hreal_j : ((opt : ℝ) + 1) / (1 + ε / 2) ≤ (1 + ε / 2) ^ jStar := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε / 2)]
      rw [pow_succ] at hreal_next
      linarith
    have hfl_gt : (1 + ε / 2) ^ jStar - 1 < (Nat.floor ((1 + ε / 2) ^ jStar) : ℝ) := by
      have := Nat.lt_floor_add_one ((1 + ε / 2) ^ jStar)
      linarith
    have hopt_ge1 : (1 : ℝ) ≤ (opt : ℝ) := by exact_mod_cast hopt1
    have happrox : (1 - ε) * (opt : ℝ) ≤ ((opt : ℝ) + 1) / (1 + ε / 2) - 1 := by
      have hpos : (0 : ℝ) < 1 + ε / 2 := by linarith
      rw [le_sub_iff_add_le, le_div_iff₀ hpos]
      have h1 : 0 ≤ ε * ((opt : ℝ) - 1) := mul_nonneg hε_pos.le (by linarith)
      have h2 : 0 ≤ ε * ε * (opt : ℝ) := by positivity
      linarith
    refine ⟨jStar + 1, by unfold Q at hjStar_lt; omega, ?_, ?_⟩
    · simp only [lpGuess, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact (Nat.min_le_right _ _).trans hjStar_le
    · simp only [lpGuess, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hmin : min n (Nat.floor ((1 + ε / 2) ^ jStar)) = Nat.floor ((1 + ε / 2) ^ jStar) :=
        Nat.min_eq_right (hjStar_le.trans hopt)
      rw [hmin]
      linarith

/-- Pure functional LP solver: run Algorithm 2 on every guess `L_q` (`q < lpNumGuesses n ε`) and
select the feasible `(x, z)` maximizing `L_q` (defaulting to the zero solution at `L = 0`). -/
@[expose] noncomputable def lpSolverBest {n m : ℕ} (S : Fin m → Finset (Fin n)) (k N : ℕ) (ε : ℝ) :
    ℕ → ℕ × (Fin n → ℝ) × (Fin m → ℝ)
  | 0 => (0, fun _ ↦ 0, fun j ↦ if j.val < m - k then 1 else 0)
  | q + 1 =>
    let prev := lpSolverBest S k N ε q
    let L := lpGuess n ε q
    match mwuOutput S k L N ε (mwuT N ε) with
    | some (x, z) => if prev.1 ≤ L then (L, x, z) else prev
    | none => prev

/-- Final output `(x, z)` of the geometric-grid LP solver (`main.tex:325-327`). -/
@[expose] noncomputable def lpSolverEval {n m : ℕ} (S : Fin m → Finset (Fin n)) (k N : ℕ) (ε : ℝ) :
    (Fin n → ℝ) × (Fin m → ℝ) :=
  let res := lpSolverBest S k N ε (lpNumGuesses n ε)
  (res.2.1, res.2.2)

/-- Specification of `lpSolverEval` (pure correctness part of Theorem 2, `main.tex:186-198`):
output `(x, z)` satisfies `InUnitBox`, `∑ x_i ≥ (1 - ε) OPT`, `∑ z_j = m - k`, and
`ApproxPi1 S k ε x z`. -/
theorem lpSolverEval_spec {n m N k : ℕ} (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hε_inv : 1 / ε < (N : ℝ) / 10) :
    let (x, z) := lpSolverEval S k N ε
    InUnitBox x z ∧
    (1 - ε) * (optCoverage S k : ℝ) ≤ ∑ i : Fin n, x i ∧
    ∑ j : Fin m, z j = (m : ℝ) - (k : ℝ) ∧
    ApproxPi1 S k ε x z := by
  have hbase :
      let p := lpSolverBest S k N ε 0
      ConvexRegionP n m k (p.1 : ℝ) p.2.1 p.2.2 ∧ ApproxPi1 S k ε p.2.1 p.2.2 := by
    simp only [lpSolverBest]
    have hbox :
        InUnitBox (fun _ : Fin n ↦ (0 : ℝ)) (fun j : Fin m ↦ if j.val < m - k then 1 else 0) :=
      ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun j ↦ by dsimp only; split_ifs <;> norm_num⟩
    have hsumz : ∑ j : Fin m, (if j.val < m - k then (1 : ℝ) else 0) = (m : ℝ) - (k : ℝ) := by
      have hcard : (Finset.univ.filter (fun j : Fin m ↦ j.val < m - k)).card = m - k := by
        have hbij : (Finset.univ.filter (fun j : Fin m ↦ j.val < m - k)).card =
            (Finset.univ : Finset (Fin (m - k))).card :=
          Finset.card_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (m - k)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le m k)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        simpa using hbij
      rw [Finset.sum_boole, hcard, Nat.cast_sub hk]
    refine ⟨⟨hbox, by simp, hsumz⟩, hbox, fun i ↦ ?_, hsumz⟩
    have hfi : (0 : ℝ) < (freq S i : ℝ) := Nat.cast_pos.mpr (hcov i)
    have hsum_le : ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j),
        (if j.val < m - k then (1 : ℝ) else 0) ≤ (freq S i : ℝ) := by
      calc
        ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), (if j.val < m - k then (1 : ℝ) else 0)
            ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
        _ = (freq S i : ℝ) := by rw [freq_eq_card_filter]; simp
    have h1 : (0 : ℝ) / (freq S i : ℝ) + (1 / (freq S i : ℝ)) *
        ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), (if j.val < m - k then (1 : ℝ) else 0) ≤ 1 := by
      rw [zero_div, zero_add, one_div_mul_eq_div, div_le_one hfi]
      exact hsum_le
    linarith
  have hinv : ∀ Q : ℕ,
      let p := lpSolverBest S k N ε Q
      ConvexRegionP n m k (p.1 : ℝ) p.2.1 p.2.2 ∧
      ApproxPi1 S k ε p.2.1 p.2.2 ∧
      (∀ q < Q, (mwuOutput S k (lpGuess n ε q) N ε (mwuT N ε)).isSome = true →
        lpGuess n ε q ≤ p.1) := by
    intro Q
    induction Q with
    | zero => exact ⟨hbase.1, hbase.2, fun q hq _ ↦ by omega⟩
    | succ q ih =>
      rcases ih with ⟨hP_prev, hA_prev, hmax_prev⟩
      simp only [lpSolverBest]
      cases hor : mwuOutput S k (lpGuess n ε q) N ε (mwuT N ε) with
      | none =>
        refine ⟨hP_prev, hA_prev, fun q' hq' hsome ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq' with hlt | rfl
        · exact hmax_prev q' hlt hsome
        · simp [hor] at hsome
      | some sol =>
        rcases sol with ⟨x, z⟩
        have hL_le : lpGuess n ε q ≤ n := lpGuess_le_n n ε q
        obtain ⟨hP, hA⟩ := (lem_mwu_correctness S hcov hN hn hmN hk hL_le hε_pos hε_le hε_inv).2.1
          x z hor
        by_cases hle : (lpSolverBest S k N ε q).1 ≤ lpGuess n ε q
        · simp only [hle, ↓reduceIte]
          refine ⟨hP, hA, fun q' hq' hsome ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq' with hlt | rfl
          · exact (hmax_prev q' hlt hsome).trans hle
          · exact le_rfl
        · simp only [hle, ↓reduceIte]
          refine ⟨hP_prev, hA_prev, fun q' hq' hsome ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq' with hlt | rfl
          · exact hmax_prev q' hlt hsome
          · omega
  obtain ⟨hP, hA, hmax⟩ := hinv (lpNumGuesses n ε)
  obtain ⟨qStar, hqStar_lt, hL_le_opt, hL_ge⟩ :=
    exists_lpGuess_approx hε_pos hε_le (optCoverage_le_n S k)
  have hfeas : ∃ x₀ z₀, Pi1Feasible S k x₀ z₀ ∧ ∑ i : Fin n, x₀ i = (lpGuess n ε qStar : ℝ) := by
    obtain ⟨x₀, z₀, hP₀, hF₀⟩ := exists_pi1Feasible_of_le_opt S hcov hk hL_le_opt
    exact ⟨x₀, z₀, hF₀, hP₀.2.1⟩
  have hsome : (mwuOutput S k (lpGuess n ε qStar) N ε (mwuT N ε)).isSome = true :=
    (lem_mwu_correctness S hcov hN hn hmN hk (lpGuess_le_n n ε qStar) hε_pos hε_le hε_inv).1 hfeas
  have hbest_ge : lpGuess n ε qStar ≤ (lpSolverBest S k N ε (lpNumGuesses n ε)).1 :=
    hmax qStar hqStar_lt hsome
  have hcast : (lpGuess n ε qStar : ℝ) ≤ ((lpSolverBest S k N ε (lpNumGuesses n ε)).1 : ℝ) := by
    exact_mod_cast hbest_ge
  exact ⟨hP.1, by linarith [hP.2.1], hP.2.2, hA⟩

/-! ### Constructive Batched and Wide-Memory MPC LP Solvers (`main.tex:129, 186-198, 327`) -/

/-- Exact integer representation of a running best solution across sequential LP batches:
stores `(bestL, bestAlive, bestXSum, bestZSum)` (where `bestAlive = false` means the initial
`L = 0` solution, and `bestAlive = true` means `(bestXSum / T, bestZSum / T)`). -/
@[ext] structure LPBestState (n m : ℕ) where
  /-- Current best feasible guess `L`. -/
  bestL : ℕ
  /-- `true` once updated by a feasible MWU run (`x = xSum / T`, `z = zSum / T`). -/
  fromMWU : Bool
  /-- Numerator `xSum` of best MWU solution (`x_i = xSum i / T`). -/
  xSum : Fin n → ℕ
  /-- Numerator `zSum` of best MWU solution (`z_j = zSum j / T`). -/
  zSum : Fin m → ℕ

/-- Initial best state corresponding to `L = 0`. -/
@[expose] def lpBestInit (n m : ℕ) : LPBestState n m where
  bestL := 0
  fromMWU := false
  xSum := fun _ ↦ 0
  zSum := fun _ ↦ 0

/-- Decode an `LPBestState` into the real-valued LP vector pair `(x, z)`. -/
@[expose] noncomputable def lpBestDecode {n m : ℕ} (k T : ℕ) (st : LPBestState n m) :
    (Fin n → ℝ) × (Fin m → ℝ) :=
  if st.fromMWU then
    (fun i ↦ (st.xSum i : ℝ) / (T : ℝ), fun j ↦ (st.zSum j : ℝ) / (T : ℝ))
  else
    (fun _ ↦ 0, fun j ↦ if j.val < m - k then 1 else 0)

/-- Fold a list of `(L, MWUState)` candidates into an `LPBestState` (matching `lpSolverBest`). -/
@[expose] def lpBestUpdate {n m : ℕ} (cur : LPBestState n m) (L : ℕ) (st : MWUState n m) :
    LPBestState n m :=
  if st.alive && cur.bestL ≤ L then
    { bestL := L, fromMWU := true, xSum := st.xSum, zSum := st.zSum }
  else cur

/-- Fixed bit length for storing `(setJ, freqs, LPBestState)` across batches. -/
@[expose] def lpCarrierLen (n m : ℕ) (bs : MWUBits) (lB : ℕ) : ℕ :=
  n + n * bs.fB + lB + 1 + n * bs.tB + m * bs.tB

/-- Encode `(setJ, freqs, best)` into `lpCarrierLen n m bs lB` bits. -/
@[expose] def encodeLPCarrier {n m : ℕ} (bs : MWUBits) (lB : ℕ) (setJ : Finset (Fin n))
    (freqs : Fin n → ℕ) (best : LPBestState n m) : List Bool :=
  encodeFinset setJ ++ encodeNatVec bs.fB freqs ++ encodeNat lB best.bestL ++ [best.fromMWU] ++
    encodeNatVec bs.tB best.xSum ++ encodeNatVec bs.tB best.zSum

/-- Exact length of `encodeLPCarrier`. -/
@[simp] theorem length_encodeLPCarrier {n m : ℕ} (bs : MWUBits) (lB : ℕ)
    (setJ : Finset (Fin n)) (freqs : Fin n → ℕ) (best : LPBestState n m) :
    (encodeLPCarrier bs lB setJ freqs best).length = lpCarrierLen n m bs lB := by
  simp only [encodeLPCarrier, lpCarrierLen, List.length_append, length_encodeFinset,
    length_encodeNatVec, length_encodeNat, List.length_singleton]

/-- Decode `(setJ, freqs, best)` from `encodeLPCarrier`. -/
@[expose] def decodeLPCarrier (n m : ℕ) (bs : MWUBits) (lB : ℕ) (bits : List Bool) :
    Finset (Fin n) × (Fin n → ℕ) × LPBestState n m :=
  let sBits := bits.take n
  let r1 := bits.drop n
  let fBits := r1.take (n * bs.fB)
  let r2 := r1.drop (n * bs.fB)
  let lBits := r2.take lB
  let r3 := r2.drop lB
  let fromMWU := r3.headD false
  let r4 := r3.drop 1
  let xBits := r4.take (n * bs.tB)
  let zBits := r4.drop (n * bs.tB)
  (decodeFinset n sBits, decodeNatVec n bs.fB fBits,
    { bestL := decodeNat lBits
      fromMWU := fromMWU
      xSum := decodeNatVec n bs.tB xBits
      zSum := decodeNatVec m bs.tB zBits })

/-- Exact round-trip decoding of `encodeLPCarrier`. -/
theorem decodeLPCarrier_encodeLPCarrier {n m : ℕ} {bs : MWUBits} {lB : ℕ}
    {setJ : Finset (Fin n)} {freqs : Fin n → ℕ} {best : LPBestState n m}
    (hf : ∀ i, freqs i < 2 ^ bs.fB) (hl : best.bestL < 2 ^ lB)
    (hx : ∀ i, best.xSum i < 2 ^ bs.tB) (hz : ∀ j, best.zSum j < 2 ^ bs.tB) :
    decodeLPCarrier n m bs lB (encodeLPCarrier bs lB setJ freqs best) = (setJ, freqs, best) := by
  unfold decodeLPCarrier encodeLPCarrier
  have h1 := length_encodeFinset setJ
  have h2 := length_encodeNatVec bs.fB freqs
  have h3 := length_encodeNat lB best.bestL
  have h4 := length_encodeNatVec bs.tB best.xSum
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [List.take_left' h1, List.drop_left' h1,
    List.take_left' h2, List.drop_left' h2,
    List.take_left' h3, List.drop_left' h3,
    List.headD_cons, List.drop_succ_cons, List.drop_zero,
    List.take_left' h4, List.drop_left' h4,
    decodeFinset_encodeFinset, decodeNatVec_encodeNatVec hf, decodeNat_encodeNat hl,
    decodeNatVec_encodeNatVec hx, decodeNatVec_encodeNatVec hz]

/-- Execute one parallel batch of `G` MWU copies (for guesses `L_fn : Fin G → ℕ`) while carrying
the persistent `(setJ, freqs, best)` state:
1. Local init round packs `G` fresh `MWUState` slots into the scratch register.
2. `parSteps` executes all `G` copies of `repeatSteps (mwuIterSteps ...) T` simultaneously.
3. Local merge round folds the `G` finished `MWUState`s into `best` (in order `g = 0..G-1`). -/
@[expose] noncomputable def lpBatchSteps (n m k N T G : ℕ) (ε : ℝ) (L_fn : Fin G → ℕ)
    (active : Fin G → Bool) : List (MPCRound m) :=
  let bs := mwuBits m N T
  let lB := Nat.clog 2 (n + 1) + 1
  let carLen := lpCarrierLen n m bs lB
  let slotB := mwuBandwidth n m N T
  let wG := Nat.clog 2 (G + 1) + 1
  let wLen := Nat.clog 2 (slotB + 1) + 1
  let hpos : 1 ≤ wG + wLen := by omega
  let R := T * (3 * Nat.clog 2 m + 4)
  let initRound := localComputeRound m fun _ mem ↦
    let dec := decodeLPCarrier n m bs lB mem
    let slot0 := encodeMWUMem bs dec.1 dec.2.1 (mwuInitState n m)
    mem ++ packSlots G wLen slotB (fun _ ↦ slot0)
  let parRun := carryStateSteps carLen
    (parSteps G wG wLen slotB hpos R (fun g ↦ repeatSteps (mwuIterSteps n m k (L_fn g) N ε bs) T))
  let mergeRound := localComputeRound m fun _ mem ↦
    let carBits := mem.take carLen
    let scrBits := mem.drop carLen
    let dec := decodeLPCarrier n m bs lB carBits
    let best' := (List.finRange G).foldl (fun cur g ↦
      if active g then
        let st := (decodeMWUMem n m bs (unpackSlots G wLen slotB scrBits g)).2.2
        lpBestUpdate cur (L_fn g) st
      else cur) dec.2.2
    encodeLPCarrier bs lB dec.1 dec.2.1 best'
  [initRound] ++ parRun ++ [mergeRound]

/-- Exact round count of one parallel LP batch. -/
@[simp] theorem length_lpBatchSteps (n m k N T G : ℕ) (ε : ℝ) (L_fn : Fin G → ℕ)
    (active : Fin G → Bool) :
    (lpBatchSteps n m k N T G ε L_fn active).length = T * (3 * Nat.clog 2 m + 4) + 2 := by
  simp only [lpBatchSteps, List.length_append, List.length_singleton, length_carryStateSteps,
    length_parSteps]
  omega

/-- Strict symmetric bandwidth budget for a parallel LP batch of width `G`. -/
@[expose] def lpBatchBandwidth (n m N T G : ℕ) : ℕ :=
  let bs := mwuBits m N T
  let lB := Nat.clog 2 (n + 1) + 1
  let carLen := lpCarrierLen n m bs lB
  let slotB := mwuBandwidth n m N T
  let wG := Nat.clog 2 (G + 1) + 1
  let wLen := Nat.clog 2 (slotB + 1) + 1
  carLen + max (G * (wLen + slotB)) ((wG + wLen + 1) * G * slotB)

/-- Bit-width bounds for encoding `(freq S, bestL, xSum, zSum)` inside an LP carrier. -/
private theorem lp_carrier_bit_bounds {n m N T : ℕ} (S : Fin m → Finset (Fin n)) :
    let bs := mwuBits m N T
    let lB := Nat.clog 2 (n + 1) + 1
    (∀ i, freq S i < 2 ^ bs.fB) ∧
    (∀ L ≤ n, L < 2 ^ lB) ∧
    (∀ x ≤ T, x < 2 ^ bs.tB) := by
  intro bs lB
  refine ⟨fun i ↦ ?_, fun L hL ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : freq S i ≤ m := freq_le_m S i
    have h2 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
    have h3 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ bs.fB :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  · have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    have h2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ lB :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  · have h1 : T + 1 ≤ 2 ^ Nat.clog 2 (T + 1) := Nat.le_pow_clog (by decide) (T + 1)
    have h2 : 2 ^ Nat.clog 2 (T + 1) ≤ 2 ^ bs.tB :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega

/-- Correctness and strict symmetric bandwidth specification for a single parallel LP batch. -/
theorem lpBatchSteps_spec {n m N k G : ℕ} (hm : 0 < m)
    (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hε_inv : 1 / ε < (N : ℝ) / 10)
    (L_fn : Fin G → ℕ) (hL_le : ∀ g, L_fn g ≤ n) (active : Fin G → Bool)
    (best : LPBestState n m) (hbest_L : best.bestL ≤ n)
    (hbest_x : ∀ i, best.xSum i ≤ mwuT N ε) (hbest_z : ∀ j, best.zSum j ≤ mwuT N ε) :
    let T := mwuT N ε
    let bs := mwuBits m N T
    let lB := Nat.clog 2 (n + 1) + 1
    let best' := (List.finRange G).foldl (fun cur g ↦
      if active g then lpBestUpdate cur (L_fn g) (mwuIter S k (L_fn g) N ε T) else cur) best
    let mem0 : Fin m → List Bool := fun u ↦ encodeLPCarrier bs lB (S u) (freq S) best
    let memF : Fin m → List Bool := fun u ↦ encodeLPCarrier bs lB (S u) (freq S) best'
    runSteps (lpBatchSteps n m k N T G ε L_fn active) mem0 = PMF.pure memF ∧
    WithinStrictBandwidth (lpBatchBandwidth n m N T G)
      (lpBatchSteps n m k N T G ε L_fn active) mem0 ∧
    best'.bestL ≤ n ∧ (∀ i, best'.xSum i ≤ T) ∧ (∀ j, best'.zSum j ≤ T) := by
  intro T bs lB best' mem0 memF
  let carLen := lpCarrierLen n m bs lB
  let slotB := mwuBandwidth n m N T
  let wG := Nat.clog 2 (G + 1) + 1
  let wLen := Nat.clog 2 (slotB + 1) + 1
  let hpos : 1 ≤ wG + wLen := by omega
  let R := T * (3 * Nat.clog 2 m + 4)
  let B := lpBatchBandwidth n m N T G
  have hB_def : B = carLen + max (G * (wLen + slotB)) ((wG + wLen + 1) * G * slotB) := rfl
  obtain ⟨hf_lt, hl_lt, ht_lt⟩ := lp_carrier_bit_bounds (N := N) (T := T) S
  have hG_le : G ≤ 2 ^ wG := by
    have h1 : G + 1 ≤ 2 ^ Nat.clog 2 (G + 1) := Nat.le_pow_clog (by decide) (G + 1)
    have h2 : 2 ^ Nat.clog 2 (G + 1) ≤ 2 ^ wG :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hslot_lt : slotB < 2 ^ wLen := by
    have h1 : slotB + 1 ≤ 2 ^ Nat.clog 2 (slotB + 1) := Nat.le_pow_clog (by decide) (slotB + 1)
    have h2 : 2 ^ Nat.clog 2 (slotB + 1) ≤ 2 ^ wLen :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hdec0 : ∀ u, decodeLPCarrier n m bs lB (mem0 u) = (S u, freq S, best) := fun u ↦
    decodeLPCarrier_encodeLPCarrier hf_lt (hl_lt _ hbest_L)
      (fun i ↦ ht_lt _ (hbest_x i)) (fun j ↦ ht_lt _ (hbest_z j))
  have hlen0 : ∀ u, (mem0 u).length = carLen :=
    fun u ↦ length_encodeLPCarrier bs lB (S u) (freq S) best
  -- Properties of each copy g : Fin G from lem_mwu_mpc
  have hmwu : ∀ g : Fin G,
      runSteps (repeatSteps (mwuIterSteps n m k (L_fn g) N ε bs) T)
        (fun u ↦ encodeMWUMem bs (S u) (freq S) (mwuInitState n m)) =
        PMF.pure (fun u ↦ encodeMWUMem bs (S u) (freq S) (mwuIter S k (L_fn g) N ε T)) ∧
      WithinStrictBandwidth slotB
        (repeatSteps (mwuIterSteps n m k (L_fn g) N ε bs) T)
        (fun u ↦ encodeMWUMem bs (S u) (freq S) (mwuInitState n m)) := by
    intro g
    have hspec := lem_mwu_mpc hm S hcov hN hn hmN hk (hL_le g) hε_pos hε_le hε_inv
    refine ⟨?_, hspec.2.1⟩
    -- Extract exact runSteps equality from mwuIterSteps_spec / lem_mwu_mpc proof via induction
    have hrun_eq : ∀ t ≤ T,
        runSteps (repeatSteps (mwuIterSteps n m k (L_fn g) N ε bs) t)
          (fun u ↦ encodeMWUMem bs (S u) (freq S) (mwuInitState n m)) =
          PMF.pure (fun u ↦ encodeMWUMem bs (S u) (freq S) (mwuIter S k (L_fn g) N ε t)) := by
      intro t ht
      exact mwuProtocol_runSteps hm S hcov hN hn hmN hk (hL_le g) hε_pos hε_le hε_inv ht
    exact hrun_eq T le_rfl
  have hst_len : ∀ u, (encodeMWUMem bs (S u) (freq S) (mwuInitState n m)).length ≤ slotB :=
    fun u ↦ by
    exact length_encodeMWUMem_le_mwuBandwidth _ _ _
  have hstF_len : ∀ g u, (encodeMWUMem bs (S u) (freq S) (mwuIter S k (L_fn g) N ε T)).length ≤
    slotB :=
    fun g u ↦ by exact length_encodeMWUMem_le_mwuBandwidth _ _ _
  -- Step 1: initRound
  let scr0 : Fin m → List Bool := fun u ↦
    packSlots G wLen slotB (fun _ ↦ encodeMWUMem bs (S u) (freq S) (mwuInitState n m))
  let mem1 : Fin m → List Bool := fun u ↦ mem0 u ++ scr0 u
  have hscr0_len : ∀ u, (scr0 u).length = G * (wLen + slotB) := fun u ↦
    length_packSlots (fun _ ↦ hst_len u)
  -- Step 2: parSteps
  have hpar_len : ∀ g, (repeatSteps (mwuIterSteps n m k (L_fn g) N ε bs) T).length = R := fun g ↦ by
    simp [R]
  let scrF : Fin m → List Bool := fun u ↦
    packSlots G wLen slotB (fun g ↦ encodeMWUMem bs (S u) (freq S) (mwuIter S k (L_fn g) N ε T))
  let mem2 : Fin m → List Bool := fun u ↦ mem0 u ++ scrF u
  obtain ⟨hpar_run', hpar_bw⟩ := parSteps_spec_pure hpos hG_le le_rfl hslot_lt
    (fun g ↦ repeatSteps (mwuIterSteps n m k (L_fn g) N ε bs) T) hpar_len
    (fun _ u ↦ encodeMWUMem bs (S u) (freq S) (mwuInitState n m))
    (fun g u ↦ encodeMWUMem bs (S u) (freq S) (mwuIter S k (L_fn g) N ε T))
    (fun g ↦ (hmwu g).1) (fun g ↦ (hmwu g).2)
  have hrun2 : runSteps (carryStateSteps carLen
      (parSteps G wG wLen slotB hpos R
        (fun g ↦ repeatSteps (mwuIterSteps n m k (L_fn g) N ε bs) T))) mem1 = PMF.pure mem2 := by
    change runSteps (carryStateSteps carLen _) (fun u ↦ mem0 u ++ scr0 u) = _
    rw [runSteps_carryStateSteps _ mem0 scr0 hlen0, hpar_run']
    simp [PMF.map, PMF.pure_bind, Function.comp_apply, mem2, scrF]
  have hbw2 : WithinStrictBandwidth B (carryStateSteps carLen
      (parSteps G wG wLen slotB hpos R
        (fun g ↦ repeatSteps (mwuIterSteps n m k (L_fn g) N ε bs) T))) mem1 :=
    withinStrictBandwidth_carryStateSteps _ mem0 scr0 hlen0 hpar_bw
  -- Bounds on best'
  have hbest'_bounds : best'.bestL ≤ n ∧ (∀ i, best'.xSum i ≤ T) ∧ (∀ j, best'.zSum j ≤ T) := by
    have hfold : ∀ (l : List (Fin G)) (cur : LPBestState n m),
        cur.bestL ≤ n → (∀ i, cur.xSum i ≤ T) → (∀ j, cur.zSum j ≤ T) →
        let res := l.foldl (fun c g ↦
          if active g then lpBestUpdate c (L_fn g) (mwuIter S k (L_fn g) N ε T) else c) cur
        res.bestL ≤ n ∧ (∀ i, res.xSum i ≤ T) ∧ (∀ j, res.zSum j ≤ T) := by
      intro l
      induction l with
      | nil => intro cur hL hx hz; exact ⟨hL, hx, hz⟩
      | cons g rest ih =>
        intro cur hL hx hz
        simp only [List.foldl_cons]
        apply ih
        · split_ifs
          · unfold lpBestUpdate; split_ifs
            · exact hL_le g
            · exact hL
          · exact hL
        · split_ifs
          · unfold lpBestUpdate; split_ifs
            · exact (mwuIter_sums_spec S hN hn hmN hk (hL_le g) ε T).1
            · exact hx
          · exact hx
        · split_ifs
          · unfold lpBestUpdate; split_ifs
            · exact (mwuIter_sums_spec S hN hn hmN hk (hL_le g) ε T).2.1
            · exact hz
          · exact hz
    exact hfold (List.finRange G) best hbest_L hbest_x hbest_z
  -- Step 1 & Step 3 run + bandwidth
  have hdecF : ∀ g u, decodeMWUMem n m bs (unpackSlots G wLen slotB (scrF u) g) =
      (S u, freq S, mwuIter S k (L_fn g) N ε T) := by
    intro g u
    rw [unpackSlots_packSlots (fun g' ↦ hstF_len g' u) hslot_lt g]
    have he_lt : ∀ i, ((mwuIter S k (L_fn g) N ε T).eCum i).natAbs < 2 ^ bs.eB := by
      intro i
      have habs := mwuIter_eCum_abs_le S k (L_fn g) N ε T i
      have h1 : (((mwuIter S k (L_fn g) N ε T).eCum i).natAbs : ℤ) =
          |(mwuIter S k (L_fn g) N ε T).eCum i| := (Int.abs_eq_natAbs _).symm
      have hnat : ((mwuIter S k (L_fn g) N ε T).eCum i).natAbs ≤ (m + 1) * T := by
        exact_mod_cast (show (((mwuIter S k (L_fn g) N ε T).eCum i).natAbs : ℤ) ≤
          (((m + 1) * T : ℕ) : ℤ) by linarith)
      have h2 : (m + 1) * T + 1 ≤ 2 ^ Nat.clog 2 ((m + 1) * T + 1) :=
        Nat.le_pow_clog (by decide) ((m + 1) * T + 1)
      have h3 : 2 ^ Nat.clog 2 ((m + 1) * T + 1) ≤ 2 ^ bs.eB :=
        Nat.pow_le_pow_right (by decide) (mwuBits_eB_ge m N T)
      omega
    obtain ⟨hx_le, hz_le, _⟩ := mwuIter_sums_spec S hN hn hmN hk (hL_le g) ε T
    exact decodeMWUMem_encodeMWUMem hf_lt he_lt (fun i ↦ ht_lt _ (hx_le i))
      (fun j ↦ ht_lt _ (hz_le j))
  let step1 : List (MPCRound m) :=
    [localComputeRound m fun _ mem ↦
        let dec := decodeLPCarrier n m bs lB mem
        mem ++ packSlots G wLen slotB
          (fun _ ↦ encodeMWUMem bs dec.1 dec.2.1 (mwuInitState n m))]
  let step2 : List (MPCRound m) :=
    carryStateSteps carLen
      (parSteps G wG wLen slotB hpos R
        (fun g ↦ repeatSteps (mwuIterSteps n m k (L_fn g) N ε bs) T))
  let step3 : List (MPCRound m) :=
    [localComputeRound m fun _ mem ↦
        let carBits := mem.take carLen
        let scrBits := mem.drop carLen
        let dec := decodeLPCarrier n m bs lB carBits
        let b' := (List.finRange G).foldl (fun cur g ↦
          if active g then
            let st := (decodeMWUMem n m bs (unpackSlots G wLen slotB scrBits g)).2.2
            lpBestUpdate cur (L_fn g) st
          else cur) dec.2.2
        encodeLPCarrier bs lB dec.1 dec.2.1 b']
  have hsteps_eq : lpBatchSteps n m k N T G ε L_fn active = step1 ++ step2 ++ step3 := rfl
  have hrun1 : runSteps step1 mem0 = PMF.pure mem1 := by
    rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
    congr 1; funext u; simp [hdec0 u, mem1, scr0]
  have hbw1 : WithinStrictBandwidth B step1 mem0 := by
    refine withinStrictBandwidth_localComputeRound _ mem0
      (fun u ↦ by rw [hlen0 u]; omega) fun u ↦ ?_
    simp only [hdec0 u]
    have hlen1 : (mem0 u ++ scr0 u).length = carLen + G * (wLen + slotB) := by
      rw [List.length_append, hlen0 u, hscr0_len u]
    have hmax : G * (wLen + slotB) ≤ max (G * (wLen + slotB)) ((wG + wLen + 1) * G * slotB) :=
      le_max_left _ _
    change (mem0 u ++ scr0 u).length ≤ B
    omega
  have hrun3 : runSteps step3 mem2 = PMF.pure memF := by
    rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
    congr 1; funext u
    simp only [mem2, List.take_left' (hlen0 u), List.drop_left' (hlen0 u), hdec0 u, memF]
    congr 1
    have hfold_eq : ∀ (l : List (Fin G)) (cur : LPBestState n m),
        l.foldl (fun c g ↦ if active g then
          lpBestUpdate c (L_fn g) (decodeMWUMem n m bs (unpackSlots G wLen slotB (scrF u) g)).2.2
          else c) cur =
        l.foldl (fun c g ↦ if active g then
          lpBestUpdate c (L_fn g) (mwuIter S k (L_fn g) N ε T) else c) cur := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons g rest ih =>
        intro cur
        simp only [List.foldl_cons, hdecF g u]
        exact ih _
    exact hfold_eq (List.finRange G) best
  have hbw3 : WithinStrictBandwidth B step3 mem2 := by
    refine withinStrictBandwidth_localComputeRound _ mem2 ?_ ?_
    · intro u
      have hlen2 : (mem2 u).length = carLen + G * (wLen + slotB) := by
        rw [List.length_append, hlen0 u, length_packSlots (fun g ↦ hstF_len g u)]
      have hmax : G * (wLen + slotB) ≤ max (G * (wLen + slotB)) ((wG + wLen + 1) * G * slotB) :=
        le_max_left _ _
      omega
    · intro u
      simp only [length_encodeLPCarrier]
      omega
  have hsupp_eq : ∀ {x y : Fin m → List Bool}, y ∈ (PMF.pure x).support → y = x := by
    intro x y hy; rwa [PMF.support_pure, Set.mem_singleton_iff] at hy
  rw [hsteps_eq]
  refine ⟨?_, ?_, hbest'_bounds⟩
  · rw [runSteps_append, runSteps_append, hrun1, PMF.pure_bind, hrun2, PMF.pure_bind, hrun3]
  · refine withinStrictBandwidth_append (withinStrictBandwidth_append hbw1 ?_) ?_
    · intro m1 hm1
      have hm1' : m1 = mem1 := hsupp_eq (hrun1 ▸ hm1)
      subst hm1'
      exact hbw2
    · intro m2 hm2
      rw [runSteps_append, hrun1, PMF.pure_bind, hrun2] at hm2
      have hm2' : m2 = mem2 := hsupp_eq hm2
      subst hm2'
      exact hbw3

/-- Helper connecting `lpBestUpdate` folding over `0..Q-1` to `lpSolverBest`. -/
private theorem lpBest_eq_lpSolverBest {n m : ℕ} (S : Fin m → Finset (Fin n)) (k N : ℕ) (ε : ℝ)
    (Q : ℕ) :
    let T := mwuT N ε
    let st := (List.range Q).foldl (fun cur q ↦
      lpBestUpdate cur (lpGuess n ε q) (mwuIter S k (lpGuess n ε q) N ε T)) (lpBestInit n m)
    st.bestL = (lpSolverBest S k N ε Q).1 ∧
    lpBestDecode k T st = ((lpSolverBest S k N ε Q).2.1, (lpSolverBest S k N ε Q).2.2) := by
  dsimp only
  induction Q with
  | zero =>
    simp [lpBestInit, lpBestDecode, lpSolverBest]
  | succ q ih =>
    rcases ih with ⟨hL, hdec⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range q).foldl
      (fun cur r ↦ lpBestUpdate cur (lpGuess n ε r)
        (mwuIter S k (lpGuess n ε r) N ε (mwuT N ε))) (lpBestInit n m) = cur at hL hdec ⊢
    simp only [lpSolverBest, mwuOutput_eq_ite, lpBestUpdate]
    by_cases hal : (mwuIter S k (lpGuess n ε q) N ε (mwuT N ε)).alive = true
    · simp only [hal, ↓reduceIte, Bool.true_and, decide_eq_true_eq]
      by_cases hle : (lpSolverBest S k N ε q).1 ≤ lpGuess n ε q
      · have hle' : cur.bestL ≤ lpGuess n ε q := hL ▸ hle
        simp [hle, hle', lpBestDecode]
      · simp [hle, hL, hdec]
    · simp only [hal, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      exact ⟨hL, hdec⟩

/-- Constructive batched MPC protocol for Theorem 2 (`thm:solving-mkc-lp`, `main.tex:186-198, 327`):
runs `lpNumBatches n ε = O(1/ε)` sequential batches, each running `lpBatchSize n = O(log n)`
parallel copies of Algorithm 2. -/
@[expose] noncomputable def lpSolverProtocol (n m k N : ℕ) (ε : ℝ) :
    MPCProtocol m (fun _ ↦ MWUInput n) (fun _ ↦ (Fin n → ℝ) × (Fin m → ℝ)) :=
  let T := mwuT N ε
  let bs := mwuBits m N T
  let lB := Nat.clog 2 (n + 1) + 1
  let G := lpBatchSize n
  let B_cnt := lpNumBatches n ε
  let Q := lpNumGuesses n ε
  let batch : ℕ → List (MPCRound m) := fun b ↦
    lpBatchSteps n m k N T G ε
      (fun g ↦ lpGuess n ε (b * G + g.val))
      (fun g ↦ decide (b * G + g.val < Q))
  { init := fun _ inp ↦ encodeLPCarrier bs lB inp.setJ inp.freqs (lpBestInit n m)
    steps := (List.range B_cnt).flatMap batch
    output := fun _ mem ↦ lpBestDecode k T (decodeLPCarrier n m bs lB mem).2.2 }

/-- Raw bitstring carrier execution and strict bandwidth specification for
`lpSolverProtocol.steps`, used to compose the LP solver directly with rounding and value output
in Theorem 1 and the deterministic value approximation remark. -/
theorem lpSolverProtocol_runSteps {n m N k : ℕ} (hm : 0 < m)
    (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hε_inv : 1 / ε < (N : ℝ) / 10) :
    let T := mwuT N ε
    let bs := mwuBits m N T
    let lB := Nat.clog 2 (n + 1) + 1
    let G := lpBatchSize n
    let proto := lpSolverProtocol n m k N ε
    ∃ st : LPBestState n m,
      runSteps proto.steps (fun u ↦ encodeLPCarrier bs lB (S u) (freq S) (lpBestInit n m)) =
        PMF.pure (fun u ↦ encodeLPCarrier bs lB (S u) (freq S) st) ∧
      WithinStrictBandwidth (lpBatchBandwidth n m N T G) proto.steps
        (fun u ↦ encodeLPCarrier bs lB (S u) (freq S) (lpBestInit n m)) ∧
      st.bestL ≤ n ∧ (∀ i, st.xSum i ≤ T) ∧ (∀ j, st.zSum j ≤ T) ∧
      lpBestDecode k T st = lpSolverEval S k N ε := by
  intro T bs lB G proto
  let B_cnt := lpNumBatches n ε
  let Q := lpNumGuesses n ε
  let batch : ℕ → List (MPCRound m) := fun b ↦
    lpBatchSteps n m k N T G ε
      (fun g ↦ lpGuess n ε (b * G + g.val))
      (fun g ↦ decide (b * G + g.val < Q))
  let stepFn : LPBestState n m → ℕ → LPBestState n m := fun cur q ↦
    if q < Q then lpBestUpdate cur (lpGuess n ε q) (mwuIter S k (lpGuess n ε q) N ε T) else cur
  have hfold_batch : ∀ b (cur : LPBestState n m),
      (List.finRange G).foldl (fun c g ↦
        if decide (b * G + g.val < Q) then
          lpBestUpdate c (lpGuess n ε (b * G + g.val))
            (mwuIter S k (lpGuess n ε (b * G + g.val)) N ε T)
        else c) cur =
      (List.range G).foldl (fun c j ↦ stepFn c (b * G + j)) cur := by
    intro b cur
    have haux : ∀ (r : ℕ) (hr : r ≤ G) (c : LPBestState n m),
        ((List.finRange G).take r).foldl (fun acc g ↦
          if decide (b * G + g.val < Q) then
            lpBestUpdate acc (lpGuess n ε (b * G + g.val))
              (mwuIter S k (lpGuess n ε (b * G + g.val)) N ε T)
          else acc) c =
        (List.range r).foldl (fun acc j ↦ stepFn acc (b * G + j)) c := by
      intro r
      induction r with
      | zero => intro _ _; simp
      | succ r ih =>
        intro hr c
        have htake : (List.finRange G).take (r + 1) = (List.finRange G).take r ++ [⟨r, hr⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_succ_le hr) c]
        simp [stepFn]
    have htakeG : (List.finRange G).take G = List.finRange G := List.take_of_length_le (by simp)
    rw [← htakeG]
    exact haux G le_rfl cur
  have hbatches : ∀ b,
      let st_b := (List.range (b * G)).foldl stepFn (lpBestInit n m)
      runSteps ((List.range b).flatMap batch)
        (fun u ↦ encodeLPCarrier bs lB (S u) (freq S) (lpBestInit n m)) =
        PMF.pure (fun u ↦ encodeLPCarrier bs lB (S u) (freq S) st_b) ∧
      WithinStrictBandwidth (lpBatchBandwidth n m N T G) ((List.range b).flatMap batch)
        (fun u ↦ encodeLPCarrier bs lB (S u) (freq S) (lpBestInit n m)) ∧
      st_b.bestL ≤ n ∧ (∀ i, st_b.xSum i ≤ T) ∧ (∀ j, st_b.zSum j ≤ T) := by
    intro b
    induction b with
    | zero =>
      simp only [zero_mul, List.range_zero, List.foldl_nil, List.flatMap_nil]
      refine ⟨runSteps_nil _, fun u ↦ ?_, Nat.zero_le n, fun _ ↦ Nat.zero_le _,
        fun _ ↦ Nat.zero_le _⟩
      simp only [length_encodeLPCarrier, lpBatchBandwidth, bs, lB]; omega
    | succ b ih =>
      obtain ⟨hrun_b, hbw_b, hL_b, hx_b, hz_b⟩ := ih
      let st_b := (List.range (b * G)).foldl stepFn (lpBestInit n m)
      obtain ⟨hrun_step, hbw_step, hL_s, hx_s, hz_s⟩ :=
        lpBatchSteps_spec hm S hcov hN hn hmN hk hε_pos hε_le hε_inv
          (fun g ↦ lpGuess n ε (b * G + g.val))
          (fun g ↦ lpGuess_le_n n ε _)
          (fun g ↦ decide (b * G + g.val < Q))
          st_b hL_b hx_b hz_b
      have hst_eq :
          (List.finRange G).foldl (fun cur g ↦
            if decide (b * G + g.val < Q) then
              lpBestUpdate cur (lpGuess n ε (b * G + g.val))
                (mwuIter S k (lpGuess n ε (b * G + g.val)) N ε T)
            else cur) st_b =
          (List.range ((b + 1) * G)).foldl stepFn (lpBestInit n m) := by
        rw [hfold_batch b st_b]
        have hrange : List.range ((b + 1) * G) =
            List.range (b * G) ++ (List.range G).map (fun j ↦ b * G + j) := by
          rw [Nat.succ_mul, List.range_add]
        rw [hrange, List.foldl_append, List.foldl_map]
      rw [hst_eq] at hrun_step hL_s hx_s hz_s
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine ⟨?_, ?_, hL_s, hx_s, hz_s⟩
      · rw [runSteps_append, hrun_b, PMF.pure_bind]
        exact hrun_step
      · refine withinStrictBandwidth_append hbw_b fun m' hm' ↦ ?_
        rw [hrun_b, PMF.support_pure, Set.mem_singleton_iff] at hm'
        subst hm'
        exact hbw_step
  obtain ⟨hrun_all, hbw_all, hL_all, hx_all, hz_all⟩ := hbatches B_cnt
  have hQ_le : Q ≤ B_cnt * G := by
    have hGpos : 0 < G := by simp [G, lpBatchSize]
    have hrem : (Q + G - 1) % G < G := Nat.mod_lt _ hGpos
    have hdiv := Nat.div_add_mod (Q + G - 1) G
    have hB : B_cnt = (Q + G - 1) / G := rfl
    rw [hB, mul_comm]
    omega
  have hfold_trim :
      (List.range (B_cnt * G)).foldl stepFn (lpBestInit n m) =
        (List.range Q).foldl (fun cur q ↦
          lpBestUpdate cur (lpGuess n ε q) (mwuIter S k (lpGuess n ε q) N ε T))
          (lpBestInit n m) := by
    have hsplit : List.range (B_cnt * G) =
        List.range Q ++ (List.range (B_cnt * G - Q)).map (fun j ↦ Q + j) := by
      have h1 : B_cnt * G = Q + (B_cnt * G - Q) := (Nat.add_sub_of_le hQ_le).symm
      conv_lhs => rw [h1, List.range_add]
    rw [hsplit, List.foldl_append, List.foldl_map]
    have hnoop : ∀ (l : List ℕ) (cur : LPBestState n m),
        (∀ x ∈ l, Q ≤ x) → l.foldl stepFn cur = cur := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons x rest ih =>
        intro cur hge
        simp only [List.foldl_cons, stepFn,
          show ¬ x < Q by have := hge x (List.mem_cons_self ..); omega, ↓reduceIte]
        exact ih cur (fun y hy ↦ hge y (List.mem_cons_of_mem _ hy))
    rw [List.foldl_map.symm]
    rw [hnoop _ _ (fun x hx ↦ by
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨j, _, rfl⟩; omega)]
    have hagree : ∀ (r : ℕ) (hr : r ≤ Q) (cur : LPBestState n m),
        (List.range r).foldl stepFn cur =
          (List.range r).foldl (fun c q ↦
            lpBestUpdate c (lpGuess n ε q) (mwuIter S k (lpGuess n ε q) N ε T)) cur := by
      intro r
      induction r with
      | zero => intro _ _; simp
      | succ r ih =>
        intro hr cur
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_succ_le hr) cur]
        simp only [stepFn, show r < Q by omega, ↓reduceIte]
    exact hagree Q le_rfl (lpBestInit n m)
  refine ⟨(List.range (B_cnt * G)).foldl stepFn (lpBestInit n m),
    hrun_all, hbw_all, hL_all, hx_all, hz_all, ?_⟩
  rw [hfold_trim]
  exact (lpBest_eq_lpSolverBest S k N ε Q).2

/-- Theorem 2 (`thm:solving-mkc-lp`, `main.tex:186-198 & 325-327`):
`lpSolverProtocol` deterministically computes `(x, z) ∈ [0, 1]^n × [0, 1]^m` with
`∑ x_i ≥ (1 - ε) OPT`, `∑ z_j = m - k`, and `ApproxPi1 S k ε x z`, in
`lpNumBatches n ε * (mwuT N ε * (3 * Nat.clog 2 m + 4) + 2) = O(1/ε³ · log N · log m)` rounds
under `WithinStrictBandwidth` with `lpBatchBandwidth n m N (mwuT N ε) (lpBatchSize n) = O~(N)`
bits per machine per round. -/
theorem thm_solving_mkc_lp {n m N k : ℕ} (hm : 0 < m)
    (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hε_inv : 1 / ε < (N : ℝ) / 10) :
    let T := mwuT N ε
    let G := lpBatchSize n
    let B_cnt := lpNumBatches n ε
    let proto := lpSolverProtocol n m k N ε
    let inp : Fin m → MWUInput n := fun j ↦ ⟨S j, freq S⟩
    proto.rounds = B_cnt * (T * (3 * Nat.clog 2 m + 4) + 2) ∧
    proto.WithinStrictBandwidth (lpBatchBandwidth n m N T G) inp ∧
    proto.run inp = PMF.pure (fun _ ↦ lpSolverEval S k N ε) ∧
    (let (x, z) := lpSolverEval S k N ε;
      InUnitBox x z ∧
      (1 - ε) * (optCoverage S k : ℝ) ≤ ∑ i : Fin n, x i ∧
      ∑ j : Fin m, z j = (m : ℝ) - (k : ℝ) ∧
      ApproxPi1 S k ε x z) := by
  intro T G B_cnt proto inp
  let bs := mwuBits m N T
  let lB := Nat.clog 2 (n + 1) + 1
  let Q := lpNumGuesses n ε
  let batch : ℕ → List (MPCRound m) := fun b ↦
    lpBatchSteps n m k N T G ε
      (fun g ↦ lpGuess n ε (b * G + g.val))
      (fun g ↦ decide (b * G + g.val < Q))
  obtain ⟨st, hrun_all, hbw_all, hL_all, hx_all, hz_all, hdec_st⟩ :=
    lpSolverProtocol_runSteps hm S hcov hN hn hmN hk hε_pos hε_le hε_inv
  obtain ⟨hf_lt, hl_lt_all, ht_lt⟩ := lp_carrier_bit_bounds (N := N) (T := T) S
  have hl_lt : st.bestL < 2 ^ lB := hl_lt_all st.bestL hL_all
  refine ⟨?_, hbw_all, ?_, lpSolverEval_spec S hcov hN hn hmN hk hε_pos hε_le hε_inv⟩
  · rw [MPCProtocol.rounds_eq_length]; dsimp only [proto, lpSolverProtocol]
    simp only [List.length_flatMap]
    have hmap : ((List.range B_cnt).map (fun b ↦ (batch b).length)) =
        List.replicate B_cnt (T * (3 * Nat.clog 2 m + 4) + 2) := by
      apply List.ext_getElem
      · simp
      · intro i hi _; simp [batch]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  · rw [MPCProtocol.run_eq_map]
    rw [show (fun u ↦ proto.init u (inp u)) =
        fun u ↦ encodeLPCarrier bs lB (S u) (freq S) (lpBestInit n m) from rfl, hrun_all]
    simp only [PMF.map, PMF.pure_bind, Function.comp_apply, proto, lpSolverProtocol]
    congr 1
    funext u
    rw [decodeLPCarrier_encodeLPCarrier hf_lt hl_lt
      (fun i ↦ ht_lt _ (hx_all i)) (fun j ↦ ht_lt _ (hz_all j))]
    exact hdec_st

/-- Wide-memory single-batch MPC LP solver (`main.tex:129`): runs all
`lpNumGuesses n ε = O(1/ε · log n)` guesses in a single parallel batch, cutting the round
complexity by a `1 / ε` factor to `O(1/ε² · log N · log m)` at `O~(N / ε)` strict bandwidth. -/
@[expose] noncomputable def lpSolverWideProtocol (n m k N : ℕ) (ε : ℝ) :
    MPCProtocol m (fun _ ↦ MWUInput n) (fun _ ↦ (Fin n → ℝ) × (Fin m → ℝ)) :=
  let T := mwuT N ε
  let bs := mwuBits m N T
  let lB := Nat.clog 2 (n + 1) + 1
  let Q := lpNumGuesses n ε
  { init := fun _ inp ↦ encodeLPCarrier bs lB inp.setJ inp.freqs (lpBestInit n m)
    steps := lpBatchSteps n m k N T Q ε (fun g ↦ lpGuess n ε g.val) (fun _ ↦ true)
    output := fun _ mem ↦ lpBestDecode k T (decodeLPCarrier n m bs lB mem).2.2 }

/-- Raw bitstring carrier execution and strict bandwidth specification for
`lpSolverWideProtocol.steps`, used in the space-round tradeoff remark (`main.tex:129`). -/
theorem lpSolverWideProtocol_runSteps {n m N k : ℕ} (hm : 0 < m)
    (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hε_inv : 1 / ε < (N : ℝ) / 10) :
    let T := mwuT N ε
    let bs := mwuBits m N T
    let lB := Nat.clog 2 (n + 1) + 1
    let Q := lpNumGuesses n ε
    let proto := lpSolverWideProtocol n m k N ε
    ∃ st : LPBestState n m,
      runSteps proto.steps (fun u ↦ encodeLPCarrier bs lB (S u) (freq S) (lpBestInit n m)) =
        PMF.pure (fun u ↦ encodeLPCarrier bs lB (S u) (freq S) st) ∧
      WithinStrictBandwidth (lpBatchBandwidth n m N T Q) proto.steps
        (fun u ↦ encodeLPCarrier bs lB (S u) (freq S) (lpBestInit n m)) ∧
      st.bestL ≤ n ∧ (∀ i, st.xSum i ≤ T) ∧ (∀ j, st.zSum j ≤ T) ∧
      lpBestDecode k T st = lpSolverEval S k N ε := by
  intro T bs lB Q proto
  obtain ⟨hrun, hbw, hL, hx, hz⟩ :=
    lpBatchSteps_spec hm S hcov hN hn hmN hk hε_pos hε_le hε_inv
      (fun g : Fin Q ↦ lpGuess n ε g.val) (fun g ↦ lpGuess_le_n n ε g.val) (fun _ ↦ true)
      (lpBestInit n m) (Nat.zero_le n) (fun _ ↦ Nat.zero_le _) (fun _ ↦ Nat.zero_le _)
  simp only [↓reduceIte] at hrun hL hx hz
  have hfold_eq :
      (List.finRange Q).foldl (fun cur g ↦
        lpBestUpdate cur (lpGuess n ε g.val) (mwuIter S k (lpGuess n ε g.val) N ε T))
        (lpBestInit n m) =
      (List.range Q).foldl (fun cur q ↦
        lpBestUpdate cur (lpGuess n ε q) (mwuIter S k (lpGuess n ε q) N ε T))
        (lpBestInit n m) := by
    have haux : ∀ (r : ℕ) (hr : r ≤ Q) (c : LPBestState n m),
        ((List.finRange Q).take r).foldl (fun acc g ↦
          lpBestUpdate acc (lpGuess n ε g.val) (mwuIter S k (lpGuess n ε g.val) N ε T)) c =
        (List.range r).foldl (fun acc q ↦
          lpBestUpdate acc (lpGuess n ε q) (mwuIter S k (lpGuess n ε q) N ε T)) c := by
      intro r
      induction r with
      | zero => intro _ _; simp
      | succ r ih =>
        intro hr c
        have htake : (List.finRange Q).take (r + 1) = (List.finRange Q).take r ++ [⟨r, hr⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_succ_le hr) c]
    have htakeQ : (List.finRange Q).take Q = List.finRange Q :=
      List.take_of_length_le (by simp)
    rw [← htakeQ]
    exact haux Q le_rfl (lpBestInit n m)
  exact ⟨_, hrun, hbw, hL, hx, hz, hfold_eq ▸ (lpBest_eq_lpSolverBest S k N ε Q).2⟩

/-- Space-round tradeoff for LP solving (`main.tex:129`): with `O~(N / ε)` memory per machine,
`lpSolverWideProtocol` computes `lpSolverEval S k N ε` in `mwuT N ε * (3 * Nat.clog 2 m + 4) + 2`
`= O(1/ε² · log N · log m)` rounds. -/
theorem thm_solving_mkc_lp_wide_memory {n m N k : ℕ} (hm : 0 < m)
    (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hε_inv : 1 / ε < (N : ℝ) / 10) :
    let T := mwuT N ε
    let Q := lpNumGuesses n ε
    let proto := lpSolverWideProtocol n m k N ε
    let inp : Fin m → MWUInput n := fun j ↦ ⟨S j, freq S⟩
    proto.rounds = T * (3 * Nat.clog 2 m + 4) + 2 ∧
    proto.WithinStrictBandwidth (lpBatchBandwidth n m N T Q) inp ∧
    proto.run inp = PMF.pure (fun _ ↦ lpSolverEval S k N ε) := by
  intro T Q proto inp
  let bs := mwuBits m N T
  let lB := Nat.clog 2 (n + 1) + 1
  obtain ⟨st, hrun, hbw, hL, hx, hz, hdec_st⟩ :=
    lpSolverWideProtocol_runSteps hm S hcov hN hn hmN hk hε_pos hε_le hε_inv
  obtain ⟨hf_lt, hl_lt_all, ht_lt⟩ := lp_carrier_bit_bounds (N := N) (T := T) S
  have hl_lt : st.bestL < 2 ^ lB := hl_lt_all st.bestL hL
  refine ⟨?_, hbw, ?_⟩
  · rw [MPCProtocol.rounds_eq_length]; simp [proto, lpSolverWideProtocol, T]
  · rw [MPCProtocol.run_eq_map]
    rw [show (fun u ↦ proto.init u (inp u)) =
        fun u ↦ encodeLPCarrier bs lB (S u) (freq S) (lpBestInit n m) from rfl, hrun]
    simp only [PMF.map, PMF.pure_bind, Function.comp_apply, proto, lpSolverWideProtocol]
    congr 1
    funext u
    rw [decodeLPCarrier_encodeLPCarrier hf_lt hl_lt
      (fun i ↦ ht_lt _ (hx i)) (fun j ↦ ht_lt _ (hz j))]
    exact hdec_st


/-! ### Semantic API, Determinism, and Monotonicity Lemmas for LP Solvers -/

/-- `lpBatchSize n` is always positive. -/
theorem lpBatchSize_pos (n : ℕ) : 0 < lpBatchSize n := by
  simp [lpBatchSize]

/-- `lpBatchSize n` is at least `2` for all `n`. -/
theorem lpBatchSize_ge_two (n : ℕ) : 2 ≤ lpBatchSize n := by
  have hcl : 1 ≤ Nat.clog 2 (n + 2) := by
    by_contra h
    have h0 : Nat.clog 2 (n + 2) = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h0] at hle
    omega
  simp only [lpBatchSize]; omega

/-- `lpBatchSize` is monotone in `n`. -/
theorem lpBatchSize_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : lpBatchSize n₁ ≤ lpBatchSize n₂ := by
  unfold lpBatchSize
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1

/-- `lpNumGuesses` is monotone in `n` for `0 < ε`. -/
theorem lpNumGuesses_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) {ε : ℝ} (hε : 0 < ε) :
    lpNumGuesses n₁ ε ≤ lpNumGuesses n₂ ε := by
  unfold lpNumGuesses
  have hlog_le : Real.log ((n₁ : ℝ) + 2) ≤ Real.log ((n₂ : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n₁ + 2 ≤ n₂ + 2))
  have hdiv_le : 4 * Real.log ((n₁ : ℝ) + 2) / ε ≤ 4 * Real.log ((n₂ : ℝ) + 2) / ε :=
    div_le_div_of_nonneg_right (by linarith) hε.le
  exact Nat.add_le_add_right (Nat.ceil_mono hdiv_le) 2

/-- Upper bound on `lpNumBatches` via `lpBatchSize` and `lpNumGuesses`. -/
theorem lpNumBatches_eq_div (n : ℕ) (ε : ℝ) :
    lpNumBatches n ε = (lpNumGuesses n ε + lpBatchSize n - 1) / lpBatchSize n := rfl

/-- Exact step length of `lpSolverProtocol`. -/
theorem length_lpSolverProtocol_steps (n m k N : ℕ) (ε : ℝ) :
    (lpSolverProtocol n m k N ε).steps.length =
      lpNumBatches n ε * (mwuT N ε * (3 * Nat.clog 2 m + 4) + 2) := by
  simp only [lpSolverProtocol, List.length_flatMap]
  have hmap : ((List.range (lpNumBatches n ε)).map fun b ↦
      (lpBatchSteps n m k N (mwuT N ε) (lpBatchSize n) ε
        (fun g ↦ lpGuess n ε (b * lpBatchSize n + g.val))
        (fun g ↦ decide (b * lpBatchSize n + g.val < lpNumGuesses n ε))).length) =
      List.replicate (lpNumBatches n ε) (mwuT N ε * (3 * Nat.clog 2 m + 4) + 2) := by
    apply List.ext_getElem
    · simp
    · intro i hi _; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Exact step length of `lpSolverWideProtocol`. -/
theorem length_lpSolverWideProtocol_steps (n m k N : ℕ) (ε : ℝ) :
    (lpSolverWideProtocol n m k N ε).steps.length = mwuT N ε * (3 * Nat.clog 2 m + 4) + 2 := by
  simp [lpSolverWideProtocol]

/-- `lpCarrierLen` is bounded above by `lpBatchBandwidth`. -/
theorem lpCarrierLen_le_lpBatchBandwidth (n m N T G : ℕ) :
    lpCarrierLen n m (mwuBits m N T) (Nat.clog 2 (n + 1) + 1) ≤ lpBatchBandwidth n m N T G := by
  unfold lpBatchBandwidth
  exact Nat.le_add_right _ _

/-- `lpBatchBandwidth` is monotone in `n` and `G`. -/
theorem lpBatchBandwidth_mono_n_G {n₁ n₂ m N T G₁ G₂ : ℕ} (hn : n₁ ≤ n₂) (hG : G₁ ≤ G₂) :
    lpBatchBandwidth n₁ m N T G₁ ≤ lpBatchBandwidth n₂ m N T G₂ := by
  have hslot : mwuBandwidth n₁ m N T ≤ mwuBandwidth n₂ m N T := mwuBandwidth_mono_n hn
  have hcar : lpCarrierLen n₁ m (mwuBits m N T) (Nat.clog 2 (n₁ + 1) + 1) ≤
      lpCarrierLen n₂ m (mwuBits m N T) (Nat.clog 2 (n₂ + 1) + 1) := by
    unfold lpCarrierLen
    have hcl := Nat.clog_mono_right 2 (show n₁ + 1 ≤ n₂ + 1 by omega)
    have h1 := Nat.mul_le_mul_right (mwuBits m N T).fB hn
    have h2 := Nat.mul_le_mul_right (mwuBits m N T).tB hn
    omega
  unfold lpBatchBandwidth
  have hcl_G : Nat.clog 2 (G₁ + 1) ≤ Nat.clog 2 (G₂ + 1) := Nat.clog_mono_right 2 (by omega)
  have hcl_slot : Nat.clog 2 (mwuBandwidth n₁ m N T + 1) ≤
      Nat.clog 2 (mwuBandwidth n₂ m N T + 1) := Nat.clog_mono_right 2 (by omega)
  refine Nat.add_le_add hcar (max_le_max ?_ ?_)
  · exact Nat.mul_le_mul hG (by omega)
  · exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hG) hslot

/-- `lpBestDecode` when `st.fromMWU = true`. -/
theorem lpBestDecode_of_true {n m : ℕ} (k T : ℕ) (st : LPBestState n m) (h : st.fromMWU = true) :
    lpBestDecode k T st =
      (fun i ↦ (st.xSum i : ℝ) / (T : ℝ), fun j ↦ (st.zSum j : ℝ) / (T : ℝ)) := by
  simp [lpBestDecode, h]

/-- `lpBestDecode` when `st.fromMWU = false`. -/
theorem lpBestDecode_of_false {n m : ℕ} (k T : ℕ) (st : LPBestState n m) (h : st.fromMWU = false) :
    lpBestDecode k T st = (fun _ ↦ 0, fun j ↦ if j.val < m - k then 1 else 0) := by
  simp [lpBestDecode, h]

/-- Every round of `lpSolverProtocol` is structurally deterministic (`Subsingleton` coin type). -/
theorem lpSolverProtocol_det (n m k N : ℕ) (ε : ℝ) :
    ∀ r ∈ (lpSolverProtocol n m k N ε).steps, ∀ u, Subsingleton (r.Coin u) := by
  intro r hr u
  simp only [lpSolverProtocol, List.mem_flatMap, List.mem_range] at hr
  rcases hr with ⟨b, _, hrb⟩
  unfold lpBatchSteps at hrb
  simp only [List.mem_append, List.mem_singleton] at hrb
  rcases hrb with (rfl | hpar) | rfl
  · exact localComputeRound_det _ u
  · exact carryStateSteps_det _
      (parSteps_det _ _ _ (fun g ↦ repeatSteps_det (mwuIterSteps_det n m k _ N ε _) _)) r hpar u
  · exact localComputeRound_det _ u

end Papers.arxiv_2411_11277

end
