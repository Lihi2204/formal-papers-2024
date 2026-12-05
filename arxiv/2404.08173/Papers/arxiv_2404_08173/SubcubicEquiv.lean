module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "Anarchy in the APSP:
   Algorithm and Hardness for Incorrect Implementation of Floyd-Warshall", arXiv:2404.08173,
   https://arxiv.org/abs/2404.08173, DOI: https://doi.org/10.4230/LIPIcs.FUN.2024.19. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.MinPlus
public import Papers.arxiv_2404_08173.Hardness
public import Papers.arxiv_2404_08173.LowerPrefix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subcubic Equivalence Between `APSP` and `Incorrect-APSP` (Theorems 5.2 and 1.3)

This module completes Section 5.2 and Theorem 1.3 of Jaehyun Koo, *Anarchy in the APSP: Algorithm
and Hardness for Incorrect Implementation of Floyd-Warshall* (`arXiv:2404.08173`), formalizing the
repaired subcubic Turing reduction `Incorrect-APSP ≤₃ APSP` (Theorem 5.2, `thm:easy`) and combining
it with Theorem 5.1 (`thm:hard` in `Hardness.lean`) to prove subcubic equivalence (Theorem 1.3,
`thm:complete`).

Because the paper's original Algorithm 4 (`alg:complete`, `main.tex:736-767`) is refuted by
`paperAlg4_counterexample` in `ValleyReduction.lean`, we implement the repaired Schur-complement
divide-and-conquer reduction (`lowerPrefixRec` → `incorrectApspUpperViaApsp` →
`incorrectApspViaApsp`), reusing `Cslib.Query.minPlusViaAPSP` for every `(min,+)` matrix product
and charging all elementary matrix-entry operations explicitly via `chargeMatrixTicks`.

## Main definitions

* `mpViaApsp`: `(min,+)` matrix product via one `3m × 3m` APSP oracle call (`minPlusViaAPSP`) plus
  `10 m²` elementary ticks.
* `lowerPrefixRec`: recursive Schur-complement divide-and-conquer program computing
  `IsLowerPrefixDist` on `2^k × 2^k` matrices.
* `incorrectApspUpperViaApsp`, `incorrectApspViaApsp`: repaired subcubic reduction from
  `Incorrect-APSP` to `APSP`.

## Main results

* `eval_incorrectApspViaApsp_eq_ijkMatrix`, `cost_incorrectApspViaApsp_le_rpow`: **Theorem 5.2**
  (`thm:easy`, `Incorrect-APSP ≤₃ APSP` with `O(n^(3-δ))` cost and no extra `log n` factor).
* `thm_complete_subcubic_equiv`: **Theorem 1.3** (`thm:complete`), subcubic equivalence between
  `APSP` and `Incorrect-APSP`.
* `witness_apspViaIncorrectApsp_introExample`, `witness_incorrectApspViaApsp_alg4Counterexample`:
  concrete non-degenerate `n = 4` witnesses instantiating both reductions.
-/

public section

open MinTropical Cslib Cslib.Algorithms.ShortestPaths

namespace Papers.arxiv_2404_08173

/-! ### `(min,+)` matrix multiplication via APSP oracle (reusing `Cslib.Query.minPlusViaAPSP`) -/

/-- `(min,+)` product of two `m × m` matrices via a single `3m × 3m` APSP oracle call on the
tripartite graph (`Cslib.Query.minPlusViaAPSP`), charging `9 m²` ticks to construct the tripartite
matrix and `m²` ticks to extract the output block (`10 m²` ticks total). -/
@[expose] def mpViaApsp {R : Type} [LinearOrderedAddCommMonoidWithTop R] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) (MinTropical R)) :
    FreeM (MatrixOracleQuery R) (Matrix (Fin m) (Fin m) (MinTropical R)) := do
  let _ ← chargeMatrixTicks (9 * m ^ 2)
  let C ← Cslib.Query.minPlusViaAPSP (fun M => FreeM.lift (.call (3 * m) M)) A B
  let _ ← chargeMatrixTicks (m ^ 2)
  return C

/-- Under any honest APSP oracle, `mpViaApsp A B` evaluates to the exact `(min,+)` product `A * B`.
-/
theorem eval_mpViaApsp {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) (hO : IsApspOracle oracle)
    {m : ℕ} (A B : Matrix (Fin m) (Fin m) (MinTropical R)) :
    (mpViaApsp A B).eval oracle = A * B := by
  simp only [mpViaApsp, FreeM.eval_bind, FreeM.eval_pure]
  exact Cslib.Query.eval_minPlusViaAPSP oracle
    (apsp := fun M => FreeM.lift (.call (3 * m) M))
    (fun W hW => by simpa [FreeM.eval_lift] using hO (3 * m) W hW) A B

/-- Exact cost of `mpViaApsp A B`: one `3m × 3m` oracle call plus `10 m²` elementary ticks. -/
theorem cost_mpViaApsp {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) (τ : ℕ → ℝ) (c_ov : ℝ)
    {m : ℕ} (A B : Matrix (Fin m) (Fin m) (MinTropical R)) :
    (mpViaApsp A B).cost oracle (MatrixOracleQuery.weight τ c_ov) =
      τ (3 * m) + ((10 * m ^ 2 : ℕ) : ℝ) * c_ov := by
  simp only [mpViaApsp, FreeM.cost_bind, FreeM.cost_pure, cost_chargeMatrixTicks,
    Cslib.Query.cost_minPlusViaAPSP, FreeM.cost_lift, MatrixOracleQuery.weight_call]
  push_cast
  ring

/-! ### Recursive Schur-complement divide-and-conquer algorithm for `IsLowerPrefixDist` -/

/-- Recursive Schur-complement divide-and-conquer program computing `IsLowerPrefixDist` on a
`2^k × 2^k` matrix using an APSP oracle and charging every block extraction, matrix addition,
tripartite construction, and assembly operation explicitly. -/
@[expose] def lowerPrefixRec {R : Type} [LinearOrderedAddCommMonoidWithTop R] :
    (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R) →
      FreeM (MatrixOracleQuery R) (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R))
  | 0, _ => do
    let _ ← chargeMatrixTicks 1
    return 1
  | k + 1, H => do
    let m := 2 ^ k
    let _ ← chargeMatrixTicks (4 * m ^ 2)
    let A_LL ← FreeM.lift (.call m (blockLL H))
    let P ← mpViaApsp (blockRL H) A_LL
    let Q ← mpViaApsp P (blockLR H)
    let _ ← chargeMatrixTicks (m ^ 2)
    let D_LL ← lowerPrefixRec k (blockLL H)
    let D_RR ← lowerPrefixRec k (blockRR H + Q)
    let D_RL ← mpViaApsp D_RR P
    let _ ← chargeMatrixTicks (4 * m ^ 2)
    return assembleBlocks D_LL 0 D_RL D_RR

/-- Exactness of `lowerPrefixRec`: under any honest APSP oracle and `NoNegCycle H`,
`(lowerPrefixRec k H).eval oracle` satisfies `IsLowerPrefixDist H`. -/
theorem isLowerPrefixDist_eval_lowerPrefixRec {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) (hO : IsApspOracle oracle) :
    ∀ (k : ℕ) (H : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R)),
      NoNegCycle H → IsLowerPrefixDist H ((lowerPrefixRec k H).eval oracle)
  | 0, H, hH => by
    simp only [lowerPrefixRec, FreeM.eval_bind, FreeM.eval_pure]
    exact isLowerPrefixDist_one hH
  | k + 1, H, hH => by
    have hLL_nc : NoNegCycle (blockLL H) := noNegCycle_blockLL hH
    have hA : IsShortestDistances (blockLL H) (oracle (.call (2 ^ k) (blockLL H))) :=
      hO (2 ^ k) (blockLL H) hLL_nc
    set A_LL := oracle (.call (2 ^ k) (blockLL H))
    have hP : (mpViaApsp (blockRL H) A_LL).eval oracle = blockRL H * A_LL :=
      eval_mpViaApsp oracle hO _ _
    have hQ : (mpViaApsp (blockRL H * A_LL) (blockLR H)).eval oracle =
        (blockRL H * A_LL) * blockLR H := eval_mpViaApsp oracle hO _ _
    have hSchur_nc : NoNegCycle (blockRR H + (blockRL H * A_LL) * blockLR H) :=
      noNegCycle_schur hH hA
    have hDLL : IsLowerPrefixDist (blockLL H) ((lowerPrefixRec k (blockLL H)).eval oracle) :=
      isLowerPrefixDist_eval_lowerPrefixRec oracle hO k (blockLL H) hLL_nc
    have hDRR : IsLowerPrefixDist (blockRR H + (blockRL H * A_LL) * blockLR H)
        ((lowerPrefixRec k (blockRR H + (blockRL H * A_LL) * blockLR H)).eval oracle) :=
      isLowerPrefixDist_eval_lowerPrefixRec oracle hO k _ hSchur_nc
    set D_LL := (lowerPrefixRec k (blockLL H)).eval oracle
    set D_RR := (lowerPrefixRec k (blockRR H + (blockRL H * A_LL) * blockLR H)).eval oracle
    have hDRL : (mpViaApsp D_RR (blockRL H * A_LL)).eval oracle = D_RR * (blockRL H * A_LL) :=
      eval_mpViaApsp oracle hO _ _
    simp only [lowerPrefixRec, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure]
    change IsLowerPrefixDist H
      (assembleBlocks
        ((lowerPrefixRec k (blockLL H)).eval oracle) 0
        ((mpViaApsp ((lowerPrefixRec k (blockRR H +
            ((mpViaApsp ((mpViaApsp (blockRL H) A_LL).eval oracle) (blockLR H)).eval oracle))).eval
            oracle)
          ((mpViaApsp (blockRL H) A_LL).eval oracle)).eval oracle)
        ((lowerPrefixRec k (blockRR H +
            ((mpViaApsp ((mpViaApsp (blockRL H) A_LL).eval oracle) (blockLR H)).eval oracle))).eval
            oracle))
    rw [hP, hQ, hDRL]
    exact isLowerPrefixDist_block hH hA hDLL hDRR

/-- Helper: for `0 ≤ δ ≤ 1` and `m ≥ 1`, `((m : ℝ)) ^ 2 ≤ (m : ℝ) ^ (3 - δ)`. -/
private theorem sq_le_rpow_three_sub {δ : ℝ} (hδ1 : δ ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    ((m ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ (3 - δ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hm1 (by push_cast; linarith)

/-- Helper: for `0 ≤ δ ≤ 1` and `m ≥ 1`, `(3 * m : ℝ) ^ (3 - δ) ≤ 27 * (m : ℝ) ^ (3 - δ)`. -/
private theorem mul_three_rpow_le {δ : ℝ} (hδ0 : 0 ≤ δ) {m : ℕ} :
    ((3 * m : ℕ) : ℝ) ^ (3 - δ) ≤ 27 * (m : ℝ) ^ (3 - δ) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have h3 : (3 : ℝ) ^ (3 - δ) ≤ 27 := by
    calc (3 : ℝ) ^ (3 - δ) ≤ (3 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 27 := by norm_num
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) ^ (3 - δ) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  nlinarith

/-- Subcubic cost bound for `lowerPrefixRec`: for any oracle with cost
`τ m ≤ c * m ^ (3 - δ)` (`0 ≤ c`, `0 ≤ c_ov`, `0 ≤ δ ≤ 1`), the total cost of `lowerPrefixRec k H`
(oracle calls plus all elementary ticks) is at most `(82 * c + 40 * c_ov) * (2 ^ k) ^ (3 - δ)`
with no extra logarithmic factor. -/
theorem cost_lowerPrefixRec_le_rpow {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) {τ : ℕ → ℝ} {c c_ov δ : ℝ}
    (hc : 0 ≤ c) (hc_ov : 0 ≤ c_ov) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hτ : ∀ m, 1 ≤ m → τ m ≤ c * (m : ℝ) ^ (3 - δ)) :
    ∀ (k : ℕ) (H : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R)),
      (lowerPrefixRec k H).cost oracle (MatrixOracleQuery.weight τ c_ov) ≤
        (82 * c + 40 * c_ov) * ((2 ^ k : ℕ) : ℝ) ^ (3 - δ)
  | 0, H => by
    simp only [lowerPrefixRec, FreeM.cost_bind, FreeM.cost_pure, cost_chargeMatrixTicks,
      pow_zero, Nat.cast_one, Real.one_rpow, mul_one, add_zero]
    linarith
  | k + 1, H => by
    set m : ℕ := 2 ^ k
    have hm_pos : 1 ≤ m := Nat.one_le_two_pow
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) ^ (3 - δ) := Real.rpow_nonneg (Nat.cast_nonneg m) _
    set B : ℝ := 82 * c + 40 * c_ov
    have hB_nn : 0 ≤ B := by positivity
    have hrec1 := cost_lowerPrefixRec_le_rpow oracle hc hc_ov hδ0 hδ1 hτ k (blockLL H)
    have hrec2 := cost_lowerPrefixRec_le_rpow oracle hc hc_ov hδ0 hδ1 hτ k
      (blockRR H +
        ((mpViaApsp ((mpViaApsp (blockRL H) (oracle (.call m (blockLL H)))).eval oracle)
          (blockLR H)).eval oracle))
    have hτm : τ m ≤ c * (m : ℝ) ^ (3 - δ) := hτ m hm_pos
    have hτ3m : τ (3 * m) ≤ 27 * c * (m : ℝ) ^ (3 - δ) := by
      have h1 := hτ (3 * m) (by omega)
      have h2 := mul_three_rpow_le (m := m) hδ0
      nlinarith
    have hsq : ((m ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ (3 - δ) := sq_le_rpow_three_sub hδ1 hm_pos
    have hcost_eq : (lowerPrefixRec (k + 1) H).cost oracle (MatrixOracleQuery.weight τ c_ov) =
        τ m + 3 * τ (3 * m) + 39 * ((m ^ 2 : ℕ) : ℝ) * c_ov +
        (lowerPrefixRec k (blockLL H)).cost oracle (MatrixOracleQuery.weight τ c_ov) +
        (lowerPrefixRec k (blockRR H +
          ((mpViaApsp ((mpViaApsp (blockRL H) (oracle (.call m (blockLL H)))).eval oracle)
            (blockLR H)).eval oracle))).cost oracle (MatrixOracleQuery.weight τ c_ov) := by
      simp only [lowerPrefixRec, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure,
        FreeM.eval_lift, cost_chargeMatrixTicks, cost_mpViaApsp, MatrixOracleQuery.weight_call, m]
      push_cast
      ring
    have hstep : (lowerPrefixRec (k + 1) H).cost oracle (MatrixOracleQuery.weight τ c_ov) ≤
        3 * B * (m : ℝ) ^ (3 - δ) := by
      rw [hcost_eq]
      have h39 : 39 * ((m ^ 2 : ℕ) : ℝ) * c_ov ≤ 39 * c_ov * (m : ℝ) ^ (3 - δ) := by
        nlinarith
      nlinarith
    have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (3 - δ) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (3 - δ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hmul_pow : ((2 ^ (k + 1) : ℕ) : ℝ) ^ (3 - δ) = (2 : ℝ) ^ (3 - δ) * (m : ℝ) ^ (3 - δ) := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
    rw [hmul_pow]
    have hBm : 0 ≤ B * (m : ℝ) ^ (3 - δ) := mul_nonneg hB_nn hm_nn
    have h32 : 3 * (B * (m : ℝ) ^ (3 - δ)) ≤ (2 : ℝ) ^ (3 - δ) * (B * (m : ℝ) ^ (3 - δ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hBm
    linarith

/-! ### Repaired Theorem 5.2 (`thm:easy`): `Incorrect-APSP ≤₃ APSP` -/

/-- Upper-triangle reduction: computes the exact upper triangle (`i ≤ j`) of `ijkMatrix W` using
the APSP oracle and charging every quadratic step (`withOneDiag`, padding, unpadding, masking,
`upperStrict`, and tripartite matrix products). -/
@[expose] def incorrectApspUpperViaApsp {R : Type} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    FreeM (MatrixOracleQuery R) (Matrix (Fin n) (Fin n) (MinTropical R)) := do
  let k := Nat.clog 2 n
  let N := 2 ^ k
  let hn : n ≤ N := Nat.le_pow_clog (by decide) n
  let _ ← chargeMatrixTicks (n ^ 2)
  let H ← mpViaApsp (withOneDiag W) (withOneDiag W)
  let _ ← chargeMatrixTicks (N ^ 2)
  let D_pad ← lowerPrefixRec k (padMatrix N H)
  let _ ← chargeMatrixTicks (n ^ 2)
  let D := unpadMatrix hn D_pad
  let DH ← mpViaApsp D H
  let _ ← chargeMatrixTicks (n ^ 2)
  let V := maskUpper DH
  let _ ← chargeMatrixTicks (n ^ 2)
  let Inc ← FreeM.lift (.call n (upperStrict W))
  mpViaApsp V Inc

/-- Upper-triangle correctness of `incorrectApspUpperViaApsp`: under any honest APSP oracle and
`NoNegCycle W`, the returned matrix agrees with `ijkMatrix W` for all `i ≤ j`. -/
theorem eval_incorrectApspUpperViaApsp_eq {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) (hO : IsApspOracle oracle)
    {n : ℕ} {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    {i j : Fin n} (hij : i ≤ j) :
    (incorrectApspUpperViaApsp W).eval oracle i j = ijkMatrix W i j := by
  set k := Nat.clog 2 n
  set N := 2 ^ k
  have hn : n ≤ N := Nat.le_pow_clog (by decide) n
  have hH : (mpViaApsp (withOneDiag W) (withOneDiag W)).eval oracle = sqGraph W :=
    eval_mpViaApsp oracle hO _ _
  have hH_nc : NoNegCycle (sqGraph W) := noNegCycle_sqGraph hW
  have hDpad : IsLowerPrefixDist (padMatrix N (sqGraph W))
      ((lowerPrefixRec k (padMatrix N (sqGraph W))).eval oracle) :=
    isLowerPrefixDist_eval_lowerPrefixRec oracle hO k _ (noNegCycle_padMatrix hn hH_nc)
  have hD : IsLowerPrefixDist (sqGraph W)
      (unpadMatrix hn ((lowerPrefixRec k (padMatrix N (sqGraph W))).eval oracle)) :=
    isLowerPrefixDist_unpad hn hDpad
  set D := unpadMatrix hn ((lowerPrefixRec k (padMatrix N (sqGraph W))).eval oracle)
  have hDH : (mpViaApsp D (sqGraph W)).eval oracle = D * sqGraph W :=
    eval_mpViaApsp oracle hO _ _
  have hInc : IsShortestDistances (upperStrict W) (oracle (.call n (upperStrict W))) :=
    hO n (upperStrict W) (noNegCycle_upperStrict W)
  have hAns : (mpViaApsp (maskUpper (D * sqGraph W))
      (oracle (.call n (upperStrict W)))).eval oracle =
      maskUpper (D * sqGraph W) * oracle (.call n (upperStrict W)) :=
    eval_mpViaApsp oracle hO _ _
  have heval : (incorrectApspUpperViaApsp W).eval oracle =
      maskUpper (D * sqGraph W) * oracle (.call n (upperStrict W)) := by
    simp only [incorrectApspUpperViaApsp, FreeM.eval_bind, FreeM.eval_lift]
    change (mpViaApsp (maskUpper ((mpViaApsp (unpadMatrix hn ((lowerPrefixRec k
        (padMatrix N ((mpViaApsp (withOneDiag W) (withOneDiag W)).eval oracle))).eval oracle))
        ((mpViaApsp (withOneDiag W) (withOneDiag W)).eval oracle)).eval oracle))
        (oracle (.call n (upperStrict W)))).eval oracle = _
    rw [hH, hDH, hAns]
  rw [heval]
  exact upperAnswer_eq_ijkMatrix hW hD hInc hij

/-- Helper: `2 ^ Nat.clog 2 n ≤ 2 * n` for every `n ≥ 1`. -/
private theorem pow_clog_two_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases h1 : n = 1
  · subst h1; decide
  · have h2 : 2 ≤ n := by omega
    have hk_pos : 1 ≤ Nat.clog 2 n := by
      by_contra h0
      have hk0 : Nat.clog 2 n = 0 := by omega
      have hle := Nat.le_pow_clog (by decide : 1 < 2) n
      rw [hk0, pow_zero] at hle
      omega
    set k := Nat.clog 2 n - 1
    have hk_eq : Nat.clog 2 n = k + 1 := by omega
    have hlt : 2 ^ k < n := by
      by_contra hge
      have hle : n ≤ 2 ^ k := by omega
      have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
      omega
    rw [hk_eq, pow_succ']
    omega

/-- Cost bound for `incorrectApspUpperViaApsp`: `≤ (738 * c + 362 * c_ov) * n ^ (3 - δ)` for all
`n ≥ 1` and `0 ≤ δ ≤ 1`. -/
theorem cost_incorrectApspUpperViaApsp_le_rpow {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) {τ : ℕ → ℝ} {c c_ov δ : ℝ}
    (hc : 0 ≤ c) (hc_ov : 0 ≤ c_ov) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hτ : ∀ m, 1 ≤ m → τ m ≤ c * (m : ℝ) ^ (3 - δ))
    {n : ℕ} (hn : 1 ≤ n) (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    (incorrectApspUpperViaApsp W).cost oracle (MatrixOracleQuery.weight τ c_ov) ≤
      (738 * c + 362 * c_ov) * (n : ℝ) ^ (3 - δ) := by
  set k := Nat.clog 2 n
  set N := 2 ^ k
  have hN_pos : 1 ≤ N := Nat.one_le_two_pow
  have hN_le : N ≤ 2 * n := pow_clog_two_le_two_mul hn
  have hN_rpow : (N : ℝ) ^ (3 - δ) ≤ 8 * (n : ℝ) ^ (3 - δ) := by
    have h1 : (N : ℝ) ^ (3 - δ) ≤ ((2 * n : ℕ) : ℝ) ^ (3 - δ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast hN_le) (by linarith)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)] at h1
    have h2 : (2 : ℝ) ^ (3 - δ) ≤ 8 := by
      calc (2 : ℝ) ^ (3 - δ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 8 := by norm_num
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) ^ (3 - δ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    nlinarith
  have hN_sq : ((N ^ 2 : ℕ) : ℝ) ≤ 8 * (n : ℝ) ^ (3 - δ) :=
    (sq_le_rpow_three_sub hδ1 hN_pos).trans hN_rpow
  have hn_sq : ((n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 - δ) := sq_le_rpow_three_sub hδ1 hn
  have hτn : τ n ≤ c * (n : ℝ) ^ (3 - δ) := hτ n hn
  have hτ3n : τ (3 * n) ≤ 27 * c * (n : ℝ) ^ (3 - δ) := by
    have h1 := hτ (3 * n) (by omega)
    have h2 := mul_three_rpow_le (m := n) hδ0
    nlinarith
  have hrec := cost_lowerPrefixRec_le_rpow oracle hc hc_ov hδ0 hδ1 hτ k
    (padMatrix N ((mpViaApsp (withOneDiag W) (withOneDiag W)).eval oracle))
  have hrec' : (lowerPrefixRec k
      (padMatrix N ((mpViaApsp (withOneDiag W) (withOneDiag W)).eval oracle))).cost oracle
      (MatrixOracleQuery.weight τ c_ov) ≤
      (656 * c + 320 * c_ov) * (n : ℝ) ^ (3 - δ) := by
    have hB : 0 ≤ 82 * c + 40 * c_ov := by positivity
    nlinarith
  have hcost_eq : (incorrectApspUpperViaApsp W).cost oracle (MatrixOracleQuery.weight τ c_ov) =
      3 * τ (3 * n) + τ n + 34 * ((n ^ 2 : ℕ) : ℝ) * c_ov + ((N ^ 2 : ℕ) : ℝ) * c_ov +
      (lowerPrefixRec k
        (padMatrix N ((mpViaApsp (withOneDiag W) (withOneDiag W)).eval oracle))).cost oracle
        (MatrixOracleQuery.weight τ c_ov) := by
    simp only [incorrectApspUpperViaApsp, FreeM.cost_bind, FreeM.cost_lift,
      cost_chargeMatrixTicks, cost_mpViaApsp, MatrixOracleQuery.weight_call, k, N]
    push_cast
    ring
  rw [hcost_eq]
  nlinarith

/-- **Repaired subcubic reduction `Incorrect-APSP ≤₃ APSP`** (Theorem 5.2, `thm:easy`): run
`incorrectApspUpperViaApsp` on `W` (for `i ≤ j`) and on `Wᵀ` (for `i > j`, using
Observation 4.1) and combine the two triangles, charging all `O(n²)` ticks explicitly. -/
@[expose] def incorrectApspViaApsp {R : Type} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    FreeM (MatrixOracleQuery R) (Matrix (Fin n) (Fin n) (MinTropical R)) := do
  let U ← incorrectApspUpperViaApsp W
  let _ ← chargeMatrixTicks (n ^ 2)
  let L ← incorrectApspUpperViaApsp W.transpose
  let _ ← chargeMatrixTicks (n ^ 2)
  return Matrix.of fun i j => if i ≤ j then U i j else L j i

/-- **Theorem 5.2 (correctness, `thm:easy`)**: under any honest APSP oracle and `NoNegCycle W`,
`incorrectApspViaApsp W` computes the exact output `ijkMatrix W` of Algorithm 2
(`IsIncorrectApsp W`). -/
theorem eval_incorrectApspViaApsp_eq_ijkMatrix {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) (hO : IsApspOracle oracle)
    {n : ℕ} {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) :
    IsIncorrectApsp W ((incorrectApspViaApsp W).eval oracle) := by
  rw [isIncorrectApsp_iff]
  simp only [incorrectApspViaApsp, FreeM.eval_bind, FreeM.eval_pure]
  ext i j
  simp only [Matrix.of_apply]
  split_ifs with hij
  · exact eval_incorrectApspUpperViaApsp_eq oracle hO hW hij
  · have hji : j ≤ i := le_of_not_ge hij
    have hL := eval_incorrectApspUpperViaApsp_eq oracle hO (noNegCycle_transpose hW) hji
    rw [hL, ijkMatrix_transpose hW]
    rfl

/-- **Theorem 5.2 (subcubic transfer, `thm:easy`)**: if `APSP` is solved in
`τ m ≤ c * m ^ (3 - δ)` time (for `0 ≤ c`, `0 ≤ c_ov`, `0 ≤ δ ≤ 1`), then
`incorrectApspViaApsp` solves `Incorrect-APSP` in `≤ (1476 * c + 726 * c_ov) * n ^ (3 - δ)`
total time (including all Schur-complement, padding, and matrix-entry overhead) for all `n ≥ 1`. -/
theorem cost_incorrectApspViaApsp_le_rpow {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) {τ : ℕ → ℝ} {c c_ov δ : ℝ}
    (hc : 0 ≤ c) (hc_ov : 0 ≤ c_ov) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hτ : ∀ m, 1 ≤ m → τ m ≤ c * (m : ℝ) ^ (3 - δ))
    {n : ℕ} (hn : 1 ≤ n) (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    (incorrectApspViaApsp W).cost oracle (MatrixOracleQuery.weight τ c_ov) ≤
      (1476 * c + 726 * c_ov) * (n : ℝ) ^ (3 - δ) := by
  have h1 := cost_incorrectApspUpperViaApsp_le_rpow oracle hc hc_ov hδ0 hδ1 hτ hn W
  have h2 := cost_incorrectApspUpperViaApsp_le_rpow oracle hc hc_ov hδ0 hδ1 hτ hn W.transpose
  have hsq : ((n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 - δ) := sq_le_rpow_three_sub hδ1 hn
  have hcost_eq : (incorrectApspViaApsp W).cost oracle (MatrixOracleQuery.weight τ c_ov) =
      (incorrectApspUpperViaApsp W).cost oracle (MatrixOracleQuery.weight τ c_ov) +
      (incorrectApspUpperViaApsp W.transpose).cost oracle (MatrixOracleQuery.weight τ c_ov) +
      2 * ((n ^ 2 : ℕ) : ℝ) * c_ov := by
    simp only [incorrectApspViaApsp, FreeM.cost_bind, FreeM.cost_pure, cost_chargeMatrixTicks]
    ring
  rw [hcost_eq]
  nlinarith

/-! ### Theorem 1.3 (`thm:complete`): Subcubic equivalence of `APSP` and `Incorrect-APSP` -/

/-- **Theorem 1.3** (`thm:complete`, `main.tex:467-470`): `Incorrect-APSP` and `APSP` are subcubic
equivalent with exact exponent preservation for every `δ ∈ [0, 1]`:

1. (`APSP ≤₃ Incorrect-APSP`, Theorem 5.1) Any honest `Incorrect-APSP` oracle of cost
   `τ m ≤ c * m ^ (3 - δ)` yields, via `apspViaIncorrectApsp`, an exact `APSP` algorithm of total
   cost `≤ (3 * c + c_ov) * n ^ (3 - δ)` (including quadratic overhead `c_ov`).
2. (`Incorrect-APSP ≤₃ APSP`, Theorem 5.2) Any honest `APSP` oracle of cost
   `τ m ≤ c * m ^ (3 - δ)` yields, via `incorrectApspViaApsp`, an exact `Incorrect-APSP` algorithm
   of total cost `≤ (1476 * c + 726 * c_ov) * n ^ (3 - δ)` (including all overhead `c_ov`). -/
theorem thm_complete_subcubic_equiv {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    {τ : ℕ → ℝ} {c c_ov δ : ℝ}
    (hc : 0 ≤ c) (hc_ov : 0 ≤ c_ov) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hτ : ∀ m, 1 ≤ m → τ m ≤ c * (m : ℝ) ^ (3 - δ)) :
    (∀ (oracle : {ι : Type} → MatrixOracleQuery R ι → ι), IsIncorrectApspOracle oracle →
      ∀ {n : ℕ} (_ : 1 ≤ n) {W : Matrix (Fin n) (Fin n) (MinTropical R)}, NoNegCycle W →
        IsShortestDistances W ((apspViaIncorrectApsp W).eval oracle) ∧
        (apspViaIncorrectApsp W).cost oracle (MatrixOracleQuery.weight τ c_ov) ≤
          (3 * c + c_ov) * (n : ℝ) ^ (3 - δ)) ∧
    (∀ (oracle : {ι : Type} → MatrixOracleQuery R ι → ι), IsApspOracle oracle →
      ∀ {n : ℕ} (_ : 1 ≤ n) {W : Matrix (Fin n) (Fin n) (MinTropical R)}, NoNegCycle W →
        IsIncorrectApsp W ((incorrectApspViaApsp W).eval oracle) ∧
        (incorrectApspViaApsp W).cost oracle (MatrixOracleQuery.weight τ c_ov) ≤
          (1476 * c + 726 * c_ov) * (n : ℝ) ^ (3 - δ)) :=
  ⟨fun oracle hO _ hn _ hW =>
      ⟨isShortestDistances_apspViaIncorrectApsp oracle hO hW,
        cost_apspViaIncorrectApsp_le_rpow oracle hc_ov hδ1 hτ hn _⟩,
    fun oracle hO _ hn _ hW =>
      ⟨eval_incorrectApspViaApsp_eq_ijkMatrix oracle hO hW,
        cost_incorrectApspViaApsp_le_rpow oracle hc hc_ov hδ0 hδ1 hτ hn _⟩⟩

/-! ### Non-degenerate concrete `n = 4` witnesses for Theorems 5.1, 5.2, and 1.3 -/

/-- Non-degenerate witness for Theorem 5.1 (`apspViaIncorrectApsp`): on the 4-vertex separating
graph `introExampleMatrix` (where `ijkMatrix ≠ kijMatrix`), running `apspViaIncorrectApsp` with
`incorrectApspOracleOfIjk` recovers the exact shortest distance `(1, 0) = 3` (while a single pass
of `ijkMatrix` returns `∞`). -/
theorem witness_apspViaIncorrectApsp_introExample :
    IsShortestDistances introExampleMatrix
      ((apspViaIncorrectApsp introExampleMatrix).eval incorrectApspOracleOfIjk) ∧
    (apspViaIncorrectApsp introExampleMatrix).eval incorrectApspOracleOfIjk 1 0 =
      trop (3 : WithTop ℤ) ∧
    ijkMatrix introExampleMatrix 1 0 = 0 := by
  have hSD := isShortestDistances_apspViaIncorrectApsp incorrectApspOracleOfIjk
    isIncorrectApspOracle_incorrectApspOracleOfIjk noNegCycle_introExampleMatrix
  have heq : (apspViaIncorrectApsp introExampleMatrix).eval incorrectApspOracleOfIjk =
      kijMatrix introExampleMatrix :=
    hSD.unique (isShortestDistances_kijMatrix noNegCycle_introExampleMatrix)
  exact ⟨hSD, heq ▸ kijMatrix_introExample_1_0, ijkMatrix_introExample_1_0⟩

/-- Non-degenerate witness for Theorem 5.2 (`incorrectApspViaApsp`): on the 4-vertex DAG
`alg4CounterexampleMatrix` (where the paper's original `paperAlg4` falsely returned `3`), running
our repaired `incorrectApspViaApsp` with `apspOracleOfKij` returns the exact `ijkMatrix` entry
`(0, 2) = ∞`, strictly separating the repaired reduction from `paperAlg4`. -/
theorem witness_incorrectApspViaApsp_alg4Counterexample :
    IsIncorrectApsp alg4CounterexampleMatrix
      ((incorrectApspViaApsp alg4CounterexampleMatrix).eval apspOracleOfKij) ∧
    (incorrectApspViaApsp alg4CounterexampleMatrix).eval apspOracleOfKij 0 2 = 0 ∧
    paperAlg4 alg4CounterexampleMatrix 0 2 = trop (3 : WithTop ℤ) := by
  have hInc := eval_incorrectApspViaApsp_eq_ijkMatrix apspOracleOfKij
    isApspOracle_apspOracleOfKij noNegCycle_alg4CounterexampleMatrix
  obtain ⟨_, hijk, halg4⟩ := paperAlg4_counterexample
  exact ⟨hInc, hInc.symm ▸ hijk, halg4⟩

end Papers.arxiv_2404_08173
