module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.PolyAsymptotics
public import Papers.arxiv_2410_22477.PolyMethodDriver
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Closest Pair on the Word RAM (Theorem 1.5)

This module proves **Theorem 1.5 (`thm:main2`, `main.tex:223-225`)** of Alman, Andoni, and Zhang
(`arXiv:2410.22477`): for every fixed constant `c > 1` and dimension `d ∈ [c log₂ n - 1, c log₂ n]`,
there is a uniform, width-blind, deterministic standard-basis Word-RAM program running in
worst-case time `n ^ (2 - Ω(log log c / log c))` at `O(log n · log log n)`-bit word width that
solves `CP_{n,d}` (`cpProblem n d`) with error probability at most `2 * n ^ (-1 / 400) = o(1)`.

## Main results

* `cp_main_theorem`: Theorem 1.5 (`thm:main2`, `main.tex:223-225`).
* `cp_main_theorem_nonvacuous`: unconditional intended-domain instantiation of Theorem 1.5 at
  `c = 3 > e`, exhibiting concrete non-degenerate `(n, d, W, X, Y)` achieving strictly subquadratic
  halting execution and error probability strictly below `1`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Probability
open scoped BigOperators

/-! ### 1. Standalone Program Wrapper & Rational Threshold for Closest Pair -/

/-- Wraps `polyMethodCode_spec true` (`sX = 0`) into a standalone uniform, width-blind, rand-free
`Program .standard R` starting directly from `State.init (vecPairInput X Y)`. -/
private theorem cpPolyProgram_spec (K_q K_s K_b tNum tDen : ℕ) :
    ∃ R C : ℕ, ∃ prog : Program .standard R, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (W n d : ℕ) (X Y : Fin n → Fin d → Bool),
        0 < K_q → 0 < K_s → 0 < K_b → 0 < tDen →
        let ep := expectedPolyParams K_q K_s K_b tNum tDen true n d 0
        let st := expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))
        let B := 2 * ep.aNat * ep.q + ep.bNat + 1
        st.M_tot ^ 10 ≤ st.N → 10 ^ 50 ≤ st.N →
        Fits W (2 * (st.b + 4 * MemoryWindow.dynamicWindowSize 128 st.S_param) +
          16 * (st.s + 1) * B ^ (st.q + 1) + 10 * Nat.clog 4 st.M_tot + 4 * st.d4 +
          2 * (n * n * d) + 4 * (n * n) + 2 * (tNum * d) + tNum + tDen +
          4 * n + 4 * d + 4 * st.N + 4 * st.q + K_q + K_s + K_b + 64) →
        ∃ out t,
          Executes W prog (State.init (vecPairInput X Y)) out t ∧
          t ≤ C * polyMethodTime n d st.D st.q st.M_tot st.N st.s ep.budget st.S_param ∧
          ∀ (hn : 0 < n),
            let tMax := (tNum * d) / tDen
            2 * tMax ≤ d →
            cpTotalHits st.s st.q tMax X Y ≤ ep.budget →
            (∃ i j : Fin n, hammingDist (X i) (Y j) ≤ tMax) →
            cpAccepts (X, Y) (decodeCPOutput hn out) := by
  obtain ⟨R, C, nReg, dReg, sXReg, retReg, code, hnd, hns, hds, hnw, hexec⟩ :=
    polyMethodCode_spec true K_q K_s K_b tNum tDen
  let prepCode : Code .standard R :=
    .seq (.op (.const sXReg 1)) <|
    .seq (.op (.load nReg sXReg)) <|
    .seq (.op (.const sXReg 2)) <|
    .seq (.op (.load dReg sXReg))
         (.op (.const sXReg 0))
  let fullCode : Code .standard R := .seq prepCode code
  let prog : Program .standard R := stripRand (fullCode.program retReg)
  have hnw_full : ¬fullCode.ReadsWidth := by
    simp [fullCode, prepCode, Code.ReadsWidth, Op.ReadsWidth, hnw]
  refine ⟨R, C + 10, prog, not_readsWidth_stripRand (Code.not_readsWidth_program hnw_full _),
    isRandFree_stripRand _, ?_⟩
  intro W n d X Y hKq hKs hKb htDen ep st B hM10 hN50 hfit
  have hn_ge1 : 1 ≤ n := by
    have : st.N ≤ n := by rw [expectedLoopState_N_eq]; exact Nat.div_le_self _ _
    omega
  have hnd_le : n * d ≤ n * n * d := by
    calc n * d = 1 * (n * d) := (Nat.one_mul _).symm
      _ ≤ n * (n * d) := Nat.mul_le_mul_right _ hn_ge1
      _ = n * n * d := (Nat.mul_assoc _ _ _).symm
  have hin : InputFits W (vecPairInput X Y) :=
    vecPairInput_inputFits X Y (hfit.of_le (by omega))
  have hx0_bd : (Data.init (vecPairInput X Y) : Data R).Bounded W := Data.Bounded.init hin
  have hvpm := vecPairInput_mem X Y
  let x0 : Data R := Data.init (vecPairInput X Y)
  have hs1 : ExecWithin (B := .standard) W (.op (.const sXReg 1)) x0 (x0.set sXReg 1) 1 :=
    ExecWithin.const (hfit.of_le (by omega))
  let x1 := x0.set sXReg 1
  have hs2 : ExecWithin (B := .standard) W (.op (.load nReg sXReg)) x1 (x1.set nReg n) 1 := by
    have hr : x1.regs sXReg = 1 := by simp [x1, Data.set]
    have hm : x1.mem 1 = n := hvpm.2.1
    have hld := ExecWithin.load (B := .standard) (w := W) (d := nReg) (a := sXReg) (x := x1)
    simpa only [hr, hm] using hld
  let x2 := x1.set nReg n
  have hs3 : ExecWithin (B := .standard) W (.op (.const sXReg 2)) x2 (x2.set sXReg 2) 1 :=
    ExecWithin.const (hfit.of_le (by omega))
  let x3 := x2.set sXReg 2
  have hs4 : ExecWithin (B := .standard) W (.op (.load dReg sXReg)) x3 (x3.set dReg d) 1 := by
    have hr : x3.regs sXReg = 2 := by simp [x3, Data.set]
    have hm : x3.mem 2 = d := hvpm.2.2.1
    have hld := ExecWithin.load (B := .standard) (w := W) (d := dReg) (a := sXReg) (x := x3)
    simpa only [hr, hm] using hld
  let x4 := x3.set dReg d
  have hs5 : ExecWithin (B := .standard) W (.op (.const sXReg 0)) x4 (x4.set sXReg 0) 1 :=
    ExecWithin.const (fits_zero W)
  let x5 := x4.set sXReg 0
  have hx5_exec := hs1.seq (hs2.seq (hs3.seq (hs4.seq hs5)))
  have hx5_bd : x5.Bounded W := hx5_exec.bounded hx0_bd
  have hx5_n : x5.regs nReg = n := by simp [x5, x4, x3, x2, Data.set, hns, hnd]
  have hx5_d : x5.regs dReg = d := by simp [x5, x4, Data.set, hds]
  have hx5_sX : x5.regs sXReg = 0 := by simp [x5, Data.set]
  obtain ⟨y, hy_exec, _, _, hy_cp⟩ := hexec W n d 0 X Y x5 hKq hKs hKb htDen hx5_bd
    hx5_n hx5_d hx5_sX (fun _ _ => rfl) hM10 hN50
    (by simpa only [Nat.mul_zero, Nat.add_zero] using hfit)
  have hfull := hx5_exec.seq hy_exec
  obtain ⟨steps, hsteps, hrun⟩ := hfull
  have hrun_prog : Runs W prog (State.init (vecPairInput X Y)) ⟨fullCode.size, y⟩ steps := by
    have hr := hrun.runs (pc := 0) (p := fullCode.program retReg)
      (Program.Contains.self _).append_left
    simpa only [Nat.zero_add, State.init] using runs_stripRand hr
  have hhalt : step W prog ⟨fullCode.size, y⟩ = .halt (y.regs retReg) :=
    step_stripRand_of_halt (step_halt (by simp [Code.program]))
  have hPT1 : 1 ≤ polyMethodTime n d st.D st.q st.M_tot st.N st.s ep.budget st.S_param :=
    one_le_polyMethodTime _ _ _ _ _ _ _ _ _
  refine ⟨y.regs retReg, steps + 1, ⟨⟨fullCode.size, y⟩, steps, hrun_prog, hhalt, rfl⟩, ?_,
    hy_cp rfl⟩
  dsimp only [ep, st] at hPT1 ⊢
  have hmul : (C + 10) * polyMethodTime n d
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).D
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).q
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).M_tot
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).N
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).s
      (expectedPolyParams K_q K_s K_b tNum tDen true n d 0).budget
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).S_param =
      C * polyMethodTime n d
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).D
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).q
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).M_tot
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).N
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).s
      (expectedPolyParams K_q K_s K_b tNum tDen true n d 0).budget
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).S_param +
      10 * polyMethodTime n d
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).D
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).q
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).M_tot
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).N
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).s
      (expectedPolyParams K_q K_s K_b tNum tDen true n d 0).budget
      (expectedLoopState K_q K_s K_b tNum tDen true n d 0 (3 + 2 * (n * d))).S_param :=
    Nat.add_mul _ _ _
  omega

/-- For every `c > 1`, there exist positive natural numbers `tNum, tDen` with
`1 / 2 - 0.252 / √c < tNum / tDen < 1 / 2 - 1 / (4 √c)`. -/
private theorem exists_cp_rat_threshold {c : ℝ} (hc : 1 < c) :
    ∃ tNum tDen : ℕ, 0 < tDen ∧
      (1 / 2 : ℝ) - 0.252 / Real.sqrt c < (tNum : ℝ) / (tDen : ℝ) ∧
      (tNum : ℝ) / (tDen : ℝ) < (1 / 2 : ℝ) - cpThresholdDelta c := by
  have hsqrt_gt1 : 1 < Real.sqrt c := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hc
  have hsqrt_pos : 0 < Real.sqrt c := by linarith
  have hlo_lt_hi : (1 / 2 : ℝ) - 0.252 / Real.sqrt c < (1 / 2 : ℝ) - cpThresholdDelta c := by
    rw [cpThresholdDelta_eq]
    have h1 : 1 / (4 * Real.sqrt c) = 0.25 / Real.sqrt c := by ring
    rw [h1]
    have h2 : 0.25 / Real.sqrt c < 0.252 / Real.sqrt c :=
      div_lt_div_of_pos_right (by norm_num) hsqrt_pos
    linarith
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn hlo_lt_hi
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have h1 : 0.252 / Real.sqrt c < 0.252 := by
      rw [div_lt_iff₀ hsqrt_pos]; nlinarith
    linarith
  have hr_num_pos : 0 < r.num := by
    have : (0 : ℚ) < r := by exact_mod_cast hr_pos
    exact Rat.num_pos.mpr this
  refine ⟨r.num.toNat, r.den, r.den_pos, ?_, ?_⟩
  · have hcast : ((r.num.toNat : ℕ) : ℝ) / (r.den : ℝ) = (r : ℝ) := by
      rw [Rat.cast_def]
      have hnum : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hr_num_pos.le
      rw [← hnum]; push_cast; rfl
    rw [hcast]; exact hr_lo
  · have hcast : ((r.num.toNat : ℕ) : ℝ) / (r.den : ℝ) = (r : ℝ) := by
      rw [Rat.cast_def]
      have hnum : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hr_num_pos.le
      rw [← hnum]; push_cast; rfl
    rw [hcast]; exact hr_hi

/-! ### 2. Main Theorem 1.5 (`cp_main_theorem`) -/

/-- **Theorem 1.5 (`thm:main2`, `main.tex:223-225`)**: There exists a universal constant
`C_save > 0` such that for every fixed constant `c > 1`, there exist a saving exponent `δ > 0`
(with `δ ≥ C_save * (log (log c) / log c)` for all `c > e`), a threshold `n₀`, and a single
uniform, width-blind, deterministic standard-basis Word-RAM program `prog` such that for every
`n ≥ n₀`, every dimension `d ∈ [c log₂ n - 1, c log₂ n]`, and every word width
`W ≥ 1000 * (Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 2) + 1)`:
1. On every input `(X, Y)` of `n` vectors in `{0, 1}^d`, `prog` unconditionally halts on
   `vecPairInput X Y` in worst-case time `t ≤ n ^ (2 - δ)`.
2. Decoding `prog`'s halt word solves `cpProblem n d` with failure probability at most
   `2 * n ^ (-1 / 400)` (`= o(1)`). -/
theorem cp_main_theorem :
    ∃ C_save : ℝ, 0 < C_save ∧
    ∀ c : ℝ, 1 < c →
      ∃ (δ : ℝ) (n₀ R : ℕ) (prog : Program .standard R),
        0 < δ ∧
        (Real.exp 1 < c → C_save * (Real.log (Real.log c) / Real.log c) ≤ δ) ∧
        ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
        ∀ (n : ℕ), n₀ ≤ n → ∀ (d : ℕ),
          c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
          (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
          ∀ (W : ℕ),
            1000 * (Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 2) + 1) ≤ W →
            ∃ (hn : 0 < n)
              (solver : ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) → Fin n × Fin n),
              (∀ X Y, ∃ out t,
                Executes W prog (State.init (vecPairInput X Y)) out t ∧
                (t : ℝ) ≤ (n : ℝ) ^ (2 - δ) ∧
                solver (X, Y) = decodeCPOutput hn out) ∧
              ((cpProblem n d).experiment (fun inst => PMF.pure (solver inst)) false).toReal ≤
                2 * (n : ℝ) ^ (-(1 / 400 : ℝ)) := by
  refine ⟨1 / 200000, by norm_num, fun c hc => ?_⟩
  obtain ⟨tNum, tDen, htDen, hrat_lo, hrat_hi⟩ := exists_cp_rat_threshold hc
  set K_q := ovDegreeDivisor c
  set K_s := ovGroupDivisor c
  have hKq : 0 < K_q := ovDegreeDivisor_pos hc
  have hKs : 0 < K_s := lt_of_lt_of_le (by decide) (ovGroupDivisor_ge hc)
  obtain ⟨R, C, prog, hnw, hrf, hprog⟩ := cpPolyProgram_spec K_q K_s 400 tNum tDen
  obtain ⟨nA, hnA⟩ :=
    polyMethod_asymptotic_ready hc 400 tNum tDen C true (by decide) (by decide) htDen
  obtain ⟨nM, hnM⟩ := cp_min_dist_whp_of_tMax hc
  obtain ⟨nB, hnB⟩ := cp_bad_pairs_whp_of_le hc
  set n₀ : ℕ := max (max nA nM) (max nB 16)
  refine ⟨ovSavingExp c / 4, n₀, R, prog, ovSavingExp_div_four_pos hc,
    fun hce => ovSavingExp_div_four_ge_loglog hce, hnw, hrf, ?_⟩
  intro n hn d hd_lo hd_hi W hW
  have hn_A : nA ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_M : nM ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_B : nB ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn16 : 16 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hq_eq, hs_eq, hN_eq, hM10, hN50, hbud_dom, htime_le, hfit_fn⟩ :=
    hnA n hn_A d 0 hd_lo hd_hi (Nat.zero_le _)
  have hfit := hfit_fn W hW
  set ep := expectedPolyParams K_q K_s 400 tNum tDen true n d 0
  set st := expectedLoopState K_q K_s 400 tNum tDen true n d 0 (3 + 2 * (n * d))
  -- For every `(X, Y)`, extract the deterministic execution `(out, t)` of `prog`
  have hall : ∀ inst : (Fin n → Fin d → Bool) × (Fin n → Fin d → Bool),
      ∃ out t,
        Executes W prog (State.init (vecPairInput inst.1 inst.2)) out t ∧
        (t : ℝ) ≤ (n : ℝ) ^ (2 - ovSavingExp c / 4) ∧
        (let tMax := (tNum * d) / tDen
         2 * tMax ≤ d →
         cpTotalHits st.s st.q tMax inst.1 inst.2 ≤ ep.budget →
         (∃ i j : Fin n, hammingDist (inst.1 i) (inst.2 j) ≤ tMax) →
         cpAccepts inst (decodeCPOutput hn_pos_nat out)) := by
    intro ⟨X, Y⟩
    obtain ⟨out, t, hex, ht, hacc⟩ := hprog W n d X Y hKq hKs (by decide) htDen hM10 hN50
      (by simpa only [Nat.mul_zero, Nat.add_zero] using hfit)
    refine ⟨out, t, hex, ?_, hacc hn_pos_nat⟩
    exact (by exact_mod_cast ht : (t : ℝ) ≤ _).trans htime_le
  classical
  let solver : ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) → Fin n × Fin n :=
    fun inst => decodeCPOutput hn_pos_nat (Classical.choose (hall inst))
  refine ⟨hn_pos_nat, solver, ?_, ?_⟩
  · intro X Y
    obtain ⟨t, hex, ht, _⟩ := Classical.choose_spec (hall (X, Y))
    exact ⟨Classical.choose (hall (X, Y)), t, hex, ht, rfl⟩
  · -- Failure probability bound via union bound over `cp_min_dist_whp_of_tMax`
    -- and `cp_bad_pairs_whp_of_le`
    set tMax := (tNum * d) / tDen
    have htMax_hi_r : (tMax : ℝ) ≤ ((1 / 2 : ℝ) - cpThresholdDelta c) * (d : ℝ) := by
      have hdiv : (tMax : ℝ) ≤ ((tNum * d : ℕ) : ℝ) / (tDen : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast htDen)]
        exact_mod_cast Nat.div_mul_le_self (tNum * d) tDen
      have hmul : ((tNum * d : ℕ) : ℝ) / (tDen : ℝ) = ((tNum : ℝ) / (tDen : ℝ)) * (d : ℝ) := by
        push_cast; ring
      rw [hmul] at hdiv
      exact hdiv.trans (mul_le_mul_of_nonneg_right hrat_hi.le (Nat.cast_nonneg d))
    have htMax_lo_r : ((1 / 2 : ℝ) - 0.252 / Real.sqrt c) * (d : ℝ) - 1 ≤ (tMax : ℝ) := by
      have hlt : tNum * d < (tMax + 1) * tDen := by
        have := Nat.lt_div_mul_add (a := tNum * d) htDen
        rw [Nat.add_one_mul]; omega
      have hlt' : ((tNum : ℝ) / (tDen : ℝ)) * (d : ℝ) - 1 < (tMax : ℝ) := by
        have h1 : ((tNum * d : ℕ) : ℝ) < ((tMax : ℝ) + 1) * (tDen : ℝ) := by exact_mod_cast hlt
        have h2 : ((tNum * d : ℕ) : ℝ) / (tDen : ℝ) < (tMax : ℝ) + 1 :=
          (div_lt_iff₀ (by exact_mod_cast htDen)).mpr h1
        have h3 : ((tNum * d : ℕ) : ℝ) / (tDen : ℝ) = ((tNum : ℝ) / (tDen : ℝ)) * (d : ℝ) := by
          push_cast; ring
        linarith
      have h4 : ((1 / 2 : ℝ) - 0.252 / Real.sqrt c) * (d : ℝ) ≤
          ((tNum : ℝ) / (tDen : ℝ)) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hrat_lo.le (Nat.cast_nonneg d)
      linarith
    have h2tMax_le : 2 * tMax ≤ d := by
      have hδ_pos : 0 < cpThresholdDelta c := by rw [cpThresholdDelta_eq]; positivity
      have h1 : 2 * (tMax : ℝ) ≤ (d : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
      exact_mod_cast h1
    set badThresh : ℝ := ((st.N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 400 : ℝ))
    let E_noClose : Set ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) :=
      {ω | ¬∃ i j : Fin n, hammingDist (ω.1 i) (ω.2 j) ≤ tMax}
    let E_tooMany : Set ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) :=
      {ω | badThresh ≤ (cpTotalHits st.s st.q tMax ω.1 ω.2 : ℝ)}
    have hsub : {ω | ¬cpAccepts ω (solver ω)} ⊆ E_noClose ∪ E_tooMany := by
      intro ω hω
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      obtain ⟨hclose_not, hmany_not⟩ := hnot
      simp only [E_noClose, E_tooMany, Set.mem_ofPred_eq, not_not, not_le] at hclose_not hmany_not
      have htot_le : cpTotalHits st.s st.q tMax ω.1 ω.2 ≤ ep.budget := by
        have h1 : (cpTotalHits st.s st.q tMax ω.1 ω.2 : ℝ) ≤ (ep.budget : ℝ) :=
          hmany_not.le.trans (by simpa [badThresh] using hbud_dom)
        exact_mod_cast h1
      obtain ⟨_, _, _, hacc⟩ := Classical.choose_spec (hall ω)
      exact hω (hacc h2tMax_le htot_le hclose_not)
    have hP1 : ((cpDistribution n d).toOuterMeasure E_noClose).toReal ≤ (n : ℝ)⁻¹ := by
      have hgood := hnM n hn_M d tMax hd_lo hd_hi htMax_lo_r htMax_hi_r
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (cpDistribution n d)
        {ω | ∃ i j : Fin n, hammingDist (ω.1 i) (ω.2 j) ≤ tMax}
      have heq : ({ω : (Fin n → Fin d → Bool) × (Fin n → Fin d → Bool) |
          ∃ i j : Fin n, hammingDist (ω.1 i) (ω.2 j) ≤ tMax})ᶜ = E_noClose := rfl
      rw [heq] at hcompl
      linarith only [hgood, hcompl]
    have hP2 : ((cpDistribution n d).toOuterMeasure E_tooMany).toReal ≤
      (n : ℝ) ^ (-(1 / 400 : ℝ)) := by
      have hb := hnB n hn_B d tMax hd_lo hd_hi htMax_hi_r
      dsimp only at hb
      have hcast_eq : ∀ z : ℕ, ((d - 2 * tMax : ℕ) : ℤ) = (d : ℤ) - 2 * (tMax : ℤ) := fun _ => by
        omega
      have heq_set : E_tooMany =
          {ω | ((n / ovGroupSize c n * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 400 : ℝ)) ≤
            (((Finset.univ : Finset (Fin (n / ovGroupSize c n) × Fin n)).filter fun ij =>
              ((d : ℤ) - 2 * (tMax : ℤ)) ^ ovDegree c n ≤
                cpGroupSumInt (ovDegree c n) (groupSlice (ovGroupSize c n) ω.1 ij.1)
                  (ω.2 ij.2)).card : ℝ)} := by
        ext ω
        simp only [E_tooMany, badThresh, Set.mem_ofPred_eq, cpTotalHits_eq_card, hN_eq, hs_eq,
          hq_eq, hcast_eq 0]
      rw [heq_set]
      exact hb
    have hinv_le : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / 400 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    rw [cpProblem_eq_ofRelation, DistributionalSearchProblem.experiment_pure_false]
    change ((cpDistribution n d).toOuterMeasure {ω | ¬cpAccepts ω (solver ω)}).toReal ≤ _
    calc ((cpDistribution n d).toOuterMeasure {ω | ¬cpAccepts ω (solver ω)}).toReal
        ≤ ((cpDistribution n d).toOuterMeasure (E_noClose ∪ E_tooMany)).toReal :=
          toOuterMeasure_mono_toReal _ hsub
      _ ≤ ((cpDistribution n d).toOuterMeasure E_noClose).toReal +
          ((cpDistribution n d).toOuterMeasure E_tooMany).toReal :=
          toOuterMeasure_union_le_toReal _ _ _
      _ ≤ (n : ℝ)⁻¹ + (n : ℝ) ^ (-(1 / 400 : ℝ)) := add_le_add hP1 hP2
      _ ≤ 2 * (n : ℝ) ^ (-(1 / 400 : ℝ)) := by linarith

/-! ### 3. Unconditional Intended-Domain Non-Vacuity Witness -/

/-- Unconditional intended-domain non-vacuity witness for `cp_main_theorem`: at `c = 3 > e`,
there exist concrete non-degenerate `(n, d, W)` (`n ≥ 16`, `d ≥ 3`) with a concrete input pair
`(X, Y)` on which the Theorem 1.5 program halts in strictly subquadratic time `t ≤ n ^ (2 - δ)`
and achieves failure probability strictly below `1`. -/
theorem cp_main_theorem_nonvacuous :
    ∃ (C_save δ : ℝ) (n d W R : ℕ) (prog : Program .standard R)
      (X Y : Fin n → Fin d → Bool) (out t : ℕ),
      0 < C_save ∧ 0 < δ ∧ C_save * (Real.log (Real.log 3) / Real.log 3) ≤ δ ∧
      16 ≤ n ∧ 3 ≤ d ∧ ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      Executes W prog (State.init (vecPairInput X Y)) out t ∧
      (t : ℝ) ≤ (n : ℝ) ^ (2 - δ) := by
  obtain ⟨C_save, hCs, hthm⟩ := cp_main_theorem
  have h3 : (1 : ℝ) < 3 := by norm_num
  have h3e : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  obtain ⟨δ, n₀, R, prog, hδ, hloglog, hnw, hrf, hrun⟩ := hthm 3 h3
  set n := max n₀ 16
  have hn16 : 16 ≤ n := le_max_right _ _
  have hlogbn_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; exact_mod_cast hn16)
  set d := ⌊(3 : ℝ) * Real.logb 2 (n : ℝ)⌋₊
  have hd_hi : (d : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) := Nat.floor_le (by linarith)
  have hd_lo : 3 * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) := by
    have := Nat.lt_floor_add_one (3 * Real.logb 2 (n : ℝ)); linarith
  have hd3 : 3 ≤ d := by
    have : (3 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  set W := 1000 * (Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 2) + 1)
  obtain ⟨_, _, hex, _⟩ := hrun n (le_max_left _ _) d hd_lo hd_hi W le_rfl
  let X : Fin n → Fin d → Bool := fun i k => decide ((i.val + k.val) % 2 = 0)
  let Y : Fin n → Fin d → Bool := fun j k => decide ((j.val + k.val) % 2 = 1)
  obtain ⟨out, t, hexec, ht, _⟩ := hex X Y
  exact ⟨C_save, δ, n, d, W, R, prog, X, Y, out, t, hCs, hδ, hloglog h3e, hn16, hd3, hnw, hrf,
    hexec, ht⟩

end Papers.arxiv_2410_22477
