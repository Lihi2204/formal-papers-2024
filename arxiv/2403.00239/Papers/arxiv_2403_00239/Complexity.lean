module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Feng, Zhihua Xia, Zhifeng Xu, Jiasi
   Weng, Jian Weng, "OPAF: Optimized Secure Two-Party Computation Protocols for Nonlinear
   Activation Functions in Recurrent Neural Network", arXiv:2403.00239,
   https://arxiv.org/abs/2403.00239. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00239.SigmoidTanhProtocols
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Building-Block Complexity, Communication Cost, Ring Bounds, and Intended-Domain Witnesses
(OPAF §3.5, §6.1, §6.2, Table 6)

This module formalizes the analytical complexity and parameter claims of Feng, Xia, Xu, Weng,
and Weng, *OPAF: Optimized Secure Two-Party Computation Protocols for Nonlinear Activation
Functions in Recurrent Neural Network* (`arXiv:2403.00239`), together with unconditional
non-degenerate intended-domain joint-hypothesis witnesses for the main theorems:

1. **Table 6 building-block counts (`tab:BuildingBlocks`, `main.tex:912-953`)**: counted
   directly on the formal schedules `expSchedule`, `expnSchedule`, `sigmoidSchedule`, and
   `tanhSchedule`, and compared against SIRNN's counts.
2. **Communication bit formulas (§3.5, §6.2, `main.tex:334-351, 955`)**: exact bit-complexity
   expressions for all 2PC primitives (`F_msb`, `F_msbTOwrap`, `F_Mux`, `F_AND`, `F_CrossTerm`,
   `F_Mult`, `F_B2A`, `F_TR`, `F_DigDec`, `F_LUT`), operand bitwidth bounds for Algorithm 2
   (`expLocalB_val_lt_pow`, `expLocalC_val_lt_pow`), and strict communication savings of OPAF over
   SIRNN for `F_sigmoid` / `F_Tanh` and `F_expn`.
3. **64-bit ring constraints (§6.1, `main.tex:854-856`)**: signed input range `[-8, 8)` for
   `l = s + 4` and exact maximal internal scales `s' = s + 9` (for `F_exp`, `bw_o = s + 13`) and
   `s' = s + 15` (for `F_expn`/`F_sigmoid`/`F_Tanh`, `bw_o = s + 2`) at `s = 16`.
4. **Non-degenerate intended-domain witnesses**: concrete `s = 16, l = 20` instances verifying
   joint satisfiability of the hypotheses of our main ULP, protocol-to-ULP bridge, range,
   security, disproof, and repair theorems.

## Main definitions

* `countOracleRounds`: counts oracle rounds matching a predicate in a 2-party `Schedule`.
* `ceilDiv`, `sirnnExpnBlockCount`, `sirnnSigmoidBlockCount`: SIRNN Table 6 building-block
  counts.
* `commMsb`, `commMsbToWrap`, `commMux`, `commMuxCryptflow`, `commAnd`, `commCrossTerm`,
  `commMult`, `commB2A`, `commTR`, `commDigDec`, `commLUT`: §3.5 and §6.2 communication bit
  formulas.

## Main results

* `expSchedule_counts`, `expnSchedule_counts`, `sigmoidSchedule_counts`, `tanhSchedule_counts`:
  exact Table 6 building-block counts directly on the formal schedules.
* `expn_blocks_opaf_lt_sirnn`, `sigmoid_blocks_opaf_lt_sirnn`: strict building-block reductions
  over SIRNN.
* `expLocalB_val_lt_pow`, `expLocalC_val_lt_pow`: exact operand bitwidth bounds (`s' + 12` for
  `a_i`, `s'` for `b_i`) in Algorithm 2 (`F_expn`) for `l = s + 4`.
* `commSigmoidWrapper_opaf_lt_sirnn`, `commExpn_opaf_lt_sirnn_s16`,
  `commExpn_opaf_worstCase_lt_sirnn_s16`: strict communication reductions over SIRNN.
* `rev_mem_Ico_neg_eight_eight`, `ring64_bound_exp_iff`, `ring64_bound_expn_iff`: §6.1 signed
  range and 64-bit ring overflow bounds.
* `nonvacuity_exp_ulp`, `nonvacuity_expn_ulp`, `nonvacuity_exp_protocol_ulp`,
  `nonvacuity_expn_protocol_ulp`, `nonvacuity_sigmoid_and_rec`,
  `nonvacuity_tanh_disproof_and_repair`: unconditional non-degenerate intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2403_00239

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### Table 6: Building-Block Counts Directly on Formal Schedules (`main.tex:912-953`) -/

/-- Count the number of oracle rounds in a 2-party schedule whose operation satisfies `p`. -/
def countOracleRounds {spec : MultiOracleSpec} (p : spec.Op → Bool)
    (sc : Schedule 2 spec) : ℕ :=
  sc.countP fun
    | .oracle op _ => p op
    | _ => false

/-- Exact Table 6 (`tab:BuildingBlocks`, `main.tex:926`) building-block counts for Algorithm 1
(`F_exp`): 3 `F_CrossTerm`, 1 `F_msb`, 1 `F_msbTOwrap`, 1 `F_AND`, 2 `F_Mux`, 1 `F_TR` (9 total).
-/
theorem expSchedule_counts (l n s s' : ℕ) :
    countOracleRounds (fun op : ExpOp => match op with | .crossTerm => true | _ => false)
      (expSchedule l n s s') = 3 ∧
    countOracleRounds (fun op : ExpOp => match op with | .msb => true | _ => false)
      (expSchedule l n s s') = 1 ∧
    countOracleRounds (fun op : ExpOp => match op with | .msbToWrap => true | _ => false)
      (expSchedule l n s s') = 1 ∧
    countOracleRounds (fun op : ExpOp => match op with | .andBit => true | _ => false)
      (expSchedule l n s s') = 1 ∧
    countOracleRounds (fun op : ExpOp => match op with | .mux => true | _ => false)
      (expSchedule l n s s') = 2 ∧
    countOracleRounds (fun op : ExpOp => match op with | .tr => true | _ => false)
      (expSchedule l n s s') = 1 ∧
    (expSchedule l n s s').length = 9 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact Table 6 (`tab:BuildingBlocks`, `main.tex:934`) building-block counts for Algorithm 2
(`F_expn`): 2 `F_CrossTerm`, 1 `F_msbTOwrap`, 1 `F_Mux`, 1 `F_TR` (5 total). -/
theorem expnSchedule_counts (l n s s' : ℕ) :
    countOracleRounds (fun op : ExpnOp => match op with | .crossTerm => true | _ => false)
      (expnSchedule l n s s') = 2 ∧
    countOracleRounds (fun op : ExpnOp => match op with | .msbToWrap => true | _ => false)
      (expnSchedule l n s s') = 1 ∧
    countOracleRounds (fun op : ExpnOp => match op with | .mux => true | _ => false)
      (expnSchedule l n s s') = 1 ∧
    countOracleRounds (fun op : ExpnOp => match op with | .tr => true | _ => false)
      (expnSchedule l n s s') = 1 ∧
    (expnSchedule l n s s').length = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact Table 6 (`tab:BuildingBlocks`, `main.tex:942`) building-block counts for Algorithm 3
(`F_sigmoid`): 1 `F_msb`, 2 `F_Mux`, 1 `F_expn`, 1 `F_Rec` (5 total). -/
theorem sigmoidSchedule_counts (l bw : ℕ) :
    countOracleRounds (fun op : SigmoidOp => match op with | .msb => true | _ => false)
      (sigmoidSchedule l bw) = 1 ∧
    countOracleRounds (fun op : SigmoidOp => match op with | .mux _ => true | _ => false)
      (sigmoidSchedule l bw) = 2 ∧
    countOracleRounds (fun op : SigmoidOp => match op with | .expn => true | _ => false)
      (sigmoidSchedule l bw) = 1 ∧
    countOracleRounds (fun op : SigmoidOp => match op with | .recip => true | _ => false)
      (sigmoidSchedule l bw) = 1 ∧
    (sigmoidSchedule l bw).length = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact Table 6 (`tab:BuildingBlocks`, `main.tex:949`) building-block counts for Algorithm 4
(`F_Tanh`): 1 call to `F_sigmoid` (which expands to 1 `F_msb`, 2 `F_Mux`, 1 `F_expn`, 1 `F_Rec`),
and `tanhRefreshedSchedule` adds 1 zero-share refresh call. -/
theorem tanhSchedule_counts (l bw : ℕ) :
    countOracleRounds (fun op : TanhOp => match op with | .sigmoid => true)
      (tanhSchedule l bw) = 1 ∧
    (tanhSchedule l bw).length = 1 ∧
    (tanhRefreshedSchedule l bw).length = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Ceiling integer division `⌈l / d⌉` for positive `d`. -/
def ceilDiv (l d : ℕ) : ℕ := (l + d - 1) / d

/-- Total building-block count for SIRNN's `F_expn` from Table 6 (`main.tex:931`):
1 `F_DigDec`, `⌈l/d⌉` `F_LUT`, `⌈l/d⌉ - 1` `F_Mult`, and `⌈l/d⌉ - 1` `F_TR`. -/
def sirnnExpnBlockCount (l d : ℕ) : ℕ :=
  1 + ceilDiv l d + (ceilDiv l d - 1) + (ceilDiv l d - 1)

/-- Total building-block count for SIRNN's `F_sigmoid` and `F_Tanh` from Table 6
(`main.tex:939, 946`): 2 `F_msb`, 2 `F_Mux`, 1 `F_Rec`, 1 `F_expn`, 1 `F_B2A`, 1 `F_Mult`,
1 `F_TR` (9 total). -/
def sirnnSigmoidBlockCount : ℕ := 2 + 2 + 1 + 1 + 1 + 1 + 1

/-- OPAF's `F_expn` uses strictly fewer building blocks than SIRNN's `F_expn` (5 vs
`3 ⌈l / d⌉ - 1`) if and only if `2 * d < l` (in particular at the benchmark `s = 16, l = 20,
d = 8`, OPAF uses 5 blocks vs SIRNN's 8). -/
theorem expn_blocks_opaf_lt_sirnn {l d : ℕ} (hd : 1 ≤ d) (n s s' : ℕ) :
    (expnSchedule l n s s').length < sirnnExpnBlockCount l d ↔ 2 * d < l := by
  have hlen : (expnSchedule l n s s').length = 5 := (expnSchedule_counts l n s s').2.2.2.2
  rw [hlen]
  unfold sirnnExpnBlockCount ceilDiv
  constructor
  · intro h
    by_contra hle
    have hle' : l ≤ 2 * d := Nat.le_of_not_lt hle
    have hq : (l + d - 1) / d ≤ 2 := by
      have h1 : l + d - 1 < 3 * d := by omega
      have h2 : (l + d - 1) / d < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega
    omega
  · intro hlt
    have hge : 3 * d ≤ l + d - 1 := by omega
    have hq : 3 ≤ (l + d - 1) / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega

/-- OPAF's `F_sigmoid` (and expanded `F_Tanh`) uses 5 building blocks vs SIRNN's 9 (saving
1 `F_msb`, 1 `F_B2A`, 1 `F_Mult`, and 1 `F_TR`). -/
theorem sigmoid_blocks_opaf_lt_sirnn (l bw : ℕ) :
    (sigmoidSchedule l bw).length + 4 = sirnnSigmoidBlockCount := by
  have hlen : (sigmoidSchedule l bw).length = 5 := (sigmoidSchedule_counts l bw).2.2.2.2
  rw [hlen]
  rfl

/-! ### Section 3.5 & 6.2: Building-Block Communication Bit Formulas (`main.tex:334-351, 955`) -/

/-- Communication upper bound for `F_msb` (`main.tex:335`): `λ l + 14 l` bits. -/
def commMsb (lam l : ℕ) : ℕ := lam * l + 14 * l

/-- Communication cost for `F_msbTOwrap` (`main.tex:337`): `λ + 2` bits. -/
def commMsbToWrap (lam : ℕ) : ℕ := lam + 2

/-- Communication cost for SIRNN's optimized `F_Mux` (`main.tex:339`): `2 (λ + l)` bits. -/
def commMux (lam l : ℕ) : ℕ := 2 * (lam + l)

/-- Communication cost for CrypTFlow2's unoptimized `F_Mux` (`main.tex:339`): `2 (λ + 2 l)` bits. -/
def commMuxCryptflow (lam l : ℕ) : ℕ := 2 * (lam + 2 * l)

/-- Communication cost for `F_AND` via Beaver bit-triples (`main.tex:342`): `λ + 20` bits. -/
def commAnd (lam : ℕ) : ℕ := lam + 20

/-- Communication cost for `F_CrossTerm` (`main.tex:344`):
`μ (λ + (μ + 1) / 2) + m n` bits where `μ = min m n`. -/
def commCrossTerm (lam m n : ℕ) : ℕ :=
  let mu := min m n
  mu * lam + mu * (mu + 1) / 2 + m * n

/-- Exact equality between the natural-number `commCrossTerm` formula and the paper's rational
expression `μ (λ + μ / 2 + 1 / 2) + m n` (`main.tex:344`). -/
theorem commCrossTerm_eq_rat (lam m n : ℕ) :
    (commCrossTerm lam m n : ℚ) =
      (min m n : ℚ) * ((lam : ℚ) + (min m n : ℚ) / 2 + 1 / 2) + (m : ℚ) * (n : ℚ) := by
  unfold commCrossTerm
  dsimp only
  set mu := min m n
  have heven : 2 ∣ mu * (mu + 1) := (Nat.even_mul_succ_self mu).two_dvd
  have hcast : ((mu * (mu + 1) / 2 : ℕ) : ℚ) = (mu : ℚ) * ((mu : ℚ) + 1) / 2 := by
    rw [Nat.cast_div heven (by norm_num)]
    push_cast
    ring
  have hmu : (mu : ℚ) = min (m : ℚ) (n : ℚ) := by simp [mu]
  push_cast
  rw [hcast, hmu]
  ring

/-- Communication cost for `F_Mult` (`main.tex:346`):
`λ (2 μ + 6) + 2 μ ν + μ² + 3 μ + 2 ν + 4` bits where `μ = min m n, ν = max m n`. -/
def commMult (lam m n : ℕ) : ℕ :=
  let mu := min m n
  let nu := max m n
  lam * (2 * mu + 6) + 2 * mu * nu + mu ^ 2 + 3 * mu + 2 * nu + 4

/-- Communication cost for `F_B2A` (`main.tex:348`): `λ + l` bits. -/
def commB2A (lam l : ℕ) : ℕ := lam + l

/-- Communication cost for `F_TR` (`main.tex:350`): `λ (s + 1) + l + 13 s` bits. -/
def commTR (lam l s : ℕ) : ℕ := lam * (s + 1) + l + 13 * s

/-- Communication cost for SIRNN's `F_DigDec` (`main.tex:955`):
`(⌈l / d⌉ - 1) (λ (d + 2) + 15 d + 20)` bits. -/
def commDigDec (lam l d : ℕ) : ℕ :=
  (ceilDiv l d - 1) * (lam * (d + 2) + 15 * d + 20)

/-- Communication cost for SIRNN's `F_LUT` (`main.tex:955`): `2 λ + 2^d n` bits. -/
def commLUT (lam d n : ℕ) : ℕ := 2 * lam + 2 ^ d * n

/-- Total communication of the wrapper blocks around `F_expn` and `F_Rec` in OPAF's `F_sigmoid`
(1 `F_msb`, 1 `F_Mux` at width `l`, 1 `F_Mux` at width `bw`). -/
def commSigmoidWrapperOpaf (lam l bw : ℕ) : ℕ :=
  commMsb lam l + commMux lam l + commMux lam bw

/-- Total communication of the wrapper blocks around `F_expn` and `F_Rec` in SIRNN's `F_sigmoid`
(2 `F_msb`, 2 `F_Mux`, 1 `F_B2A`, 1 `F_Mult`, 1 `F_TR`; Table 6 `main.tex:939`). -/
def commSigmoidWrapperSirnn (lam l bw s : ℕ) : ℕ :=
  2 * commMsb lam l + commMux lam l + commMux lam bw +
    commB2A lam bw + commMult lam bw bw + commTR lam (2 * bw) s

/-- SIRNN's optimized `F_Mux` strictly saves `2 l` bits over CrypTFlow2's `F_Mux` (`main.tex:339`).
-/
theorem commMux_lt_cryptflow {lam l : ℕ} (hl : 1 ≤ l) :
    commMux lam l < commMuxCryptflow lam l := by
  unfold commMux commMuxCryptflow
  omega

/-- OPAF's Sigmoid/Tanh wrapper strictly reduces communication over SIRNN's wrapper by exactly
`commMsb + commB2A + commMult + commTR` bits (strictly positive for all parameters). -/
theorem commSigmoidWrapper_opaf_lt_sirnn (lam l bw s : ℕ) :
    commSigmoidWrapperOpaf lam l bw +
      (commMsb lam l + commB2A lam bw + commMult lam bw bw + commTR lam (2 * bw) s) =
      commSigmoidWrapperSirnn lam l bw s ∧
    commSigmoidWrapperOpaf lam l bw < commSigmoidWrapperSirnn lam l bw s := by
  unfold commSigmoidWrapperOpaf commSigmoidWrapperSirnn commMsb commB2A commMult commTR
  dsimp only
  constructor
  · ring
  · omega

/-- Exact operand bitwidth bound for `a_i = Fix(e^{([x]_i - L/2)/2^s}, s')` in Algorithm 2
(`F_expn`, `main.tex:549`) when `l = s + 4` and `s' + 12 ≤ n`: since `([x]_i - L/2)/2^s < 8`
and `e^8 < 4096 = 2^12`, `a_i` fits strictly within `s' + 12` bits. -/
theorem expLocalB_val_lt_pow {s s' n : ℕ} (hn : s' + 12 ≤ n) (xi : ZMod (2 ^ (s + 4))) :
    (expLocalB (s + 4) n (s : ℤ) (s' : ℤ) xi).val < 2 ^ (s' + 12) := by
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hpow : (2 : ℝ) ^ (s : ℤ) = (2 : ℝ) ^ s := zpow_natCast 2 s
  have hL : (2 ^ (s + 4) : ℝ) = 16 * (2 : ℝ) ^ s := by
    rw [pow_add]; norm_num; ring
  have hxi : (xi.val : ℝ) < 16 * (2 : ℝ) ^ s := by
    have h : (xi.val : ℝ) < (2 ^ (s + 4) : ℝ) := by exact_mod_cast xi.val_lt
    linarith
  have hexp_arg : ((xi.val : ℝ) - (2 ^ (s + 4) : ℝ) / 2) / (2 : ℝ) ^ (s : ℤ) < 8 := by
    rw [hpow, hL, div_lt_iff₀ h2s]
    linarith
  have hexp8 : Real.exp 8 < 4096 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    calc (Real.exp 1) ^ 8 < (2.7182818286 : ℝ) ^ 8 := by gcongr
      _ < 4096 := by norm_num
  have hexp : Real.exp (((xi.val : ℝ) - (2 ^ (s + 4) : ℝ) / 2) / (2 : ℝ) ^ (s : ℤ)) < 4096 :=
    lt_trans (Real.exp_lt_exp.mpr hexp_arg) hexp8
  have hfl_nn : 0 ≤ ⌊Real.exp (((xi.val : ℝ) - (2 ^ (s + 4) : ℝ) / 2) / (2 : ℝ) ^ (s : ℤ)) *
      (2 : ℝ) ^ (s' : ℤ)⌋ := Int.floor_nonneg.mpr (by positivity)
  have hfl_lt_real : (⌊Real.exp (((xi.val : ℝ) - (2 ^ (s + 4) : ℝ) / 2) / (2 : ℝ) ^ (s : ℤ)) *
      (2 : ℝ) ^ (s' : ℤ)⌋ : ℝ) < (2 ^ (s' + 12) : ℝ) := by
    have hle := Int.floor_le (Real.exp (((xi.val : ℝ) - (2 ^ (s + 4) : ℝ) / 2) /
      (2 : ℝ) ^ (s : ℤ)) * (2 : ℝ) ^ (s' : ℤ))
    have h2sp : (0 : ℝ) < (2 : ℝ) ^ s' := by positivity
    have hpow' : (2 : ℝ) ^ (s' : ℤ) = (2 : ℝ) ^ s' := zpow_natCast 2 s'
    have hpow12 : (2 : ℝ) ^ (s' + 12) = 4096 * (2 : ℝ) ^ s' := by
      rw [pow_add]; norm_num; ring
    rw [hpow']
    rw [hpow'] at hle
    have hmul := mul_lt_mul_of_pos_right hexp h2sp
    linarith
  have hfl_lt : ⌊Real.exp (((xi.val : ℝ) - (2 ^ (s + 4) : ℝ) / 2) / (2 : ℝ) ^ (s : ℤ)) *
      (2 : ℝ) ^ (s' : ℤ)⌋.toNat < 2 ^ (s' + 12) := by
    have hlt_int : ⌊Real.exp (((xi.val : ℝ) - (2 ^ (s + 4) : ℝ) / 2) / (2 : ℝ) ^ (s : ℤ)) *
        (2 : ℝ) ^ (s' : ℤ)⌋ < ((2 ^ (s' + 12) : ℕ) : ℤ) := by
      exact_mod_cast hfl_lt_real
    omega
  have hfl_lt_n : ⌊Real.exp (((xi.val : ℝ) - (2 ^ (s + 4) : ℝ) / 2) / (2 : ℝ) ^ (s : ℤ)) *
      (2 : ℝ) ^ (s' : ℤ)⌋.toNat < 2 ^ n :=
    lt_of_lt_of_le hfl_lt (Nat.pow_le_pow_right (by norm_num) hn)
  rw [expLocalB_eq, fix_eq_intCast, ← Int.toNat_of_nonneg hfl_nn, Int.cast_natCast,
    ZMod.val_natCast, Nat.mod_eq_of_lt hfl_lt_n]
  exact hfl_lt

/-- Exact operand bitwidth bound for `b_i = Fix(e^{([x]_i - L)/2^s}, s')` in Algorithm 2
(`F_expn`, `main.tex:550`) when `s' ≤ n`: since `[x]_i < L`, `e^{([x]_i - L)/2^s} < 1` so `b_i`
fits strictly within `s'` bits. -/
theorem expLocalC_val_lt_pow {l n s s' : ℕ} (hn : s' ≤ n) (xi : ZMod (2 ^ l)) :
    (expLocalC l n (s : ℤ) (s' : ℤ) xi).val < 2 ^ s' := by
  have h2s : (0 : ℝ) < (2 : ℝ) ^ (s : ℤ) := by positivity
  have hxi : (xi.val : ℝ) < (2 ^ l : ℝ) := by exact_mod_cast xi.val_lt
  have hexp_arg : ((xi.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ (s : ℤ) < 0 :=
    div_neg_of_neg_of_pos (by linarith) h2s
  have hexp : Real.exp (((xi.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ (s : ℤ)) < 1 :=
    Real.exp_lt_one_iff.mpr hexp_arg
  have hfl_nn : 0 ≤ ⌊Real.exp (((xi.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ (s : ℤ)) *
      (2 : ℝ) ^ (s' : ℤ)⌋ := Int.floor_nonneg.mpr (by positivity)
  have hfl_lt_real : (⌊Real.exp (((xi.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ (s : ℤ)) *
      (2 : ℝ) ^ (s' : ℤ)⌋ : ℝ) < (2 ^ s' : ℝ) := by
    have hle := Int.floor_le (Real.exp (((xi.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ (s : ℤ)) *
      (2 : ℝ) ^ (s' : ℤ))
    have h2sp : (0 : ℝ) < (2 : ℝ) ^ s' := by positivity
    have hpow' : (2 : ℝ) ^ (s' : ℤ) = (2 : ℝ) ^ s' := zpow_natCast 2 s'
    rw [hpow']
    rw [hpow'] at hle
    have hmul := mul_lt_mul_of_pos_right hexp h2sp
    linarith
  have hfl_lt : ⌊Real.exp (((xi.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ (s : ℤ)) *
      (2 : ℝ) ^ (s' : ℤ)⌋.toNat < 2 ^ s' := by
    have hlt_int : ⌊Real.exp (((xi.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ (s : ℤ)) *
        (2 : ℝ) ^ (s' : ℤ)⌋ < ((2 ^ s' : ℕ) : ℤ) := by
      exact_mod_cast hfl_lt_real
    omega
  have hfl_lt_n : ⌊Real.exp (((xi.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ (s : ℤ)) *
      (2 : ℝ) ^ (s' : ℤ)⌋.toNat < 2 ^ n :=
    lt_of_lt_of_le hfl_lt (Nat.pow_le_pow_right (by norm_num) hn)
  rw [expLocalC_eq, fix_eq_intCast, ← Int.toNat_of_nonneg hfl_nn, Int.cast_natCast,
    ZMod.val_natCast, Nat.mod_eq_of_lt hfl_lt_n]
  exact hfl_lt

/-- Total communication of OPAF's `F_expn` at internal scale `s'` for 4-bit integer input width
`l = s + 4` (Table 6 `main.tex:934` and Algorithm 2 `main.tex:548-558`):
1 `F_CrossTerm` on `(s' + 12, s' + 12)` for `a_i = Fix(e^{([x]_i - L/2)/2^s}, s') < 2^(s' + 12)`,
1 `F_CrossTerm` on `(s', s')` for `b_i = Fix(e^{([x]_i - L)/2^s}, s') < 2^s'`,
1 `F_msbTOwrap`, 1 `F_Mux` on `bw + 2 s' - s`, and 1 `F_TR` from `bw + 2 s' - s` by `2 s' - s`.
-/
def commExpnOpaf (lam bw s s' : ℕ) : ℕ :=
  commCrossTerm lam (s' + 12) (s' + 12) + commCrossTerm lam s' s' +
    commMsbToWrap lam +
    commMux lam (bw + 2 * s' - s) + commTR lam (bw + 2 * s' - s) (2 * s' - s)

/-- Total communication of SIRNN's `F_expn` (Table 6 `main.tex:931`, `main.tex:955`):
1 `F_DigDec`, `c` calls to `F_LUT`, `c - 1` calls to `F_Mult`, and `c - 1` calls to `F_TR`
where `c = ceilDiv l d`. -/
def commExpnSirnn (lam l d bw s : ℕ) : ℕ :=
  let c := ceilDiv l d
  commDigDec lam l d + c * commLUT lam d bw +
    (c - 1) * commMult lam bw bw + (c - 1) * commTR lam (2 * bw) s

/-- At the paper's benchmark settings (`λ = 128`, `d = 8`, `s = 16`, `l = 20`, `bw = 18`,
`s' = 28`), OPAF's `F_expn` communication is strictly smaller than SIRNN's `F_expn`. -/
theorem commExpn_opaf_lt_sirnn_s16 :
    commExpnOpaf 128 18 16 28 < commExpnSirnn 128 20 8 18 16 := by
  decide

/-- Even under the conservative upper bound charging both `F_CrossTerm` calls at `(s' + 12,
s' + 12)`, OPAF's `F_expn` communication at `s = 16, s' = 28` remains strictly smaller than
SIRNN's `F_expn`. -/
theorem commExpn_opaf_worstCase_lt_sirnn_s16 :
    2 * commCrossTerm 128 (28 + 12) (28 + 12) + commMsbToWrap 128 +
        commMux 128 (18 + 2 * 28 - 16) + commTR 128 (18 + 2 * 28 - 16) (2 * 28 - 16) <
      commExpnSirnn 128 20 8 18 16 := by
  decide

/-! ### Section 6.1: Signed Input Range and 64-Bit Ring Constraints (`main.tex:854-856`) -/

/-- With input bitwidth `l = s + 4` (`main.tex:854`), every fixed-point input `x : ZMod (2^(s+4))`
represents a real number `rev x s ∈ [-8, 8)`. -/
theorem rev_mem_Ico_neg_eight_eight (s : ℕ) (x : ZMod (2 ^ (s + 4))) :
    (-8 : ℝ) ≤ rev x (s : ℤ) ∧ rev x (s : ℤ) < 8 := by
  have hb := sfp_bounds (l := s + 4) (by omega) x
  have hsub : s + 4 - 1 = s + 3 := by omega
  rw [hsub] at hb
  have hlo : -((2 : ℝ) ^ (s + 3)) ≤ (sfp x : ℝ) := by exact_mod_cast hb.1
  have hhi : (sfp x : ℝ) < (2 : ℝ) ^ (s + 3) := by exact_mod_cast hb.2
  rw [rev_eq_sfp_div]
  have h2s : (2 : ℝ) ^ (s : ℤ) = (2 : ℝ) ^ s := zpow_natCast 2 s
  have hpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  rw [h2s]
  have hpow : (2 : ℝ) ^ (s + 3) = 8 * (2 : ℝ) ^ s := by rw [pow_add]; ring
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_lt_iff₀ hpos]
    linarith

/-- Exact 64-bit ring overflow constraint for `F_exp` at `s = 16, bw_o = s + 13` (`main.tex:856`):
`bw_o - s + 2 * s' ≤ 64` holds if and only if `s' ≤ s + 9` (`s' ≤ 25`). -/
theorem ring64_bound_exp_iff (s' : ℕ) :
    (16 + 13) - 16 + 2 * s' ≤ 64 ↔ s' ≤ 16 + 9 := by
  omega

/-- Exact 64-bit ring overflow constraint for `F_expn`, `F_sigmoid`, and `F_Tanh` at
`s = 16, bw_o = s + 2` (`main.tex:856`): `bw_o - s + 2 * s' ≤ 64` holds if and only if
`s' ≤ s + 15` (`s' ≤ 31`). -/
theorem ring64_bound_expn_iff (s' : ℕ) :
    (16 + 2) - 16 + 2 * s' ≤ 64 ↔ s' ≤ 16 + 15 := by
  omega

/-! ### Unconditional Non-Degenerate Intended-Domain Joint-Hypothesis Witnesses -/

private theorem zmod_natCast_val_of_lt {n a : ℕ} (ha : a < n) :
    ((a : ZMod n).val) = a := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]

private theorem zmod_natCast_ne_zero_of_pos_lt {n a : ℕ} (hpos : 0 < a) (ha : a < n) :
    (a : ZMod n) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [zmod_natCast_val_of_lt ha, ZMod.val_zero] at hv
  omega

/-- Intended-domain witness for Algorithm 1 (`F_exp`) ULP bound (`exp_ulp_le_six`) at the paper's
benchmark parameters `s = 16, l = 20, s' = 25`: concrete nonzero shares `x₀ = 700000`,
`x₁ = 600000` trigger `wrap = 1`, `msb = 0`, and satisfy all standing hypotheses jointly with
integer ULP error `≤ 6`. -/
theorem nonvacuity_exp_ulp :
    ∃ (x₀ x₁ : ZMod (2 ^ (16 + 4))),
      x₀ ≠ 0 ∧ x₁ ≠ 0 ∧
      wrap x₀ x₁ = 1 ∧ msb (reconstAdd x₀ x₁) = 0 ∧
      Int.natAbs (⌊Real.exp (rev (reconstAdd x₀ x₁) (16 : ℤ)) * (2 : ℝ) ^ 16⌋ -
        (expTruncApprox 16 25 x₀ x₁ : ℤ)) ≤ 6 := by
  have hv0 : ((700000 : ZMod (2 ^ (16 + 4))).val) = 700000 :=
    zmod_natCast_val_of_lt (by norm_num)
  have hv1 : ((600000 : ZMod (2 ^ (16 + 4))).val) = 600000 :=
    zmod_natCast_val_of_lt (by norm_num)
  have hw : wrap (700000 : ZMod (2 ^ (16 + 4))) 600000 = 1 := by
    rw [wrap_eq_one_iff, hv0, hv1]; norm_num
  have hsum : (reconstAdd (700000 : ZMod (2 ^ (16 + 4))) 600000).val = 251424 := by
    rw [reconstAdd_eq_add, ZMod.val_add, hv0, hv1]; norm_num
  have hm : msb (reconstAdd (700000 : ZMod (2 ^ (16 + 4))) 600000) = 0 := by
    rw [msb_eq_zero_iff, hsum]; norm_num
  refine ⟨700000, 600000,
    zmod_natCast_ne_zero_of_pos_lt (by norm_num) (by norm_num),
    zmod_natCast_ne_zero_of_pos_lt (by norm_num) (by norm_num),
    hw, hm, exp_ulp_le_six 16 25 (by omega) 700000 600000⟩

/-- Intended-domain witness for Algorithm 2 (`F_expn`) ULP bound (`expn_ulp_le_one`) and
negative-input protocol equivalence (`expnProtocolTarget_eq_expProtocolTarget`) at the paper's
benchmark parameters `s = 16, l = 20, bw_o = 18, s' = 28, n = 58`: concrete nonzero shares
`x₀ = 450000`, `x₁ = 350000` yield `msb = 1`, `wrap = 0`, `rev ∈ [-8, 0)`, and integer ULP
error `≤ 1`. -/
theorem nonvacuity_expn_ulp :
    ∃ (x : Fin 2 → ZMod (2 ^ (16 + 4))),
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧
      wrap (x 0) (x 1) = 0 ∧ msb (reconstAdd (x 0) (x 1)) = 1 ∧
      Int.natAbs (⌊Real.exp (rev (reconstAdd (x 0) (x 1)) (16 : ℤ)) * (2 : ℝ) ^ 16⌋ -
        (expnTruncApprox 16 28 (x 0) (x 1) : ℤ)) ≤ 1 ∧
      expnProtocolTarget (16 + 4) 58 16 28 x = expProtocolTarget (16 + 4) 58 16 28 x := by
  let x : Fin 2 → ZMod (2 ^ (16 + 4)) := fun i => if i = 0 then 450000 else 350000
  have hx0 : x 0 = 450000 := rfl
  have hx1 : x 1 = 350000 := rfl
  have hv0 : (x 0).val = 450000 := by rw [hx0]; exact zmod_natCast_val_of_lt (by norm_num)
  have hv1 : (x 1).val = 350000 := by rw [hx1]; exact zmod_natCast_val_of_lt (by norm_num)
  have hw : wrap (x 0) (x 1) = 0 := by rw [wrap_eq_zero_iff, hv0, hv1]; norm_num
  have hsum : (reconstAdd (x 0) (x 1)).val = 800000 := by
    rw [reconstAdd_eq_add, ZMod.val_add, hv0, hv1]; norm_num
  have hmsb : msb (reconstAdd (x 0) (x 1)) = 1 := by
    rw [msb_eq_one_iff, hsum]; norm_num
  refine ⟨x,
    by rw [hx0]; exact zmod_natCast_ne_zero_of_pos_lt (by norm_num) (by norm_num),
    by rw [hx1]; exact zmod_natCast_ne_zero_of_pos_lt (by norm_num) (by norm_num),
    hw, hmsb, expn_ulp_le_one 16 28 (by omega) (x 0) (x 1) hmsb,
    expnProtocolTarget_eq_expProtocolTarget hmsb⟩

/-- Intended-domain witness for Algorithm 3 (`F_sigmoid`): at `s = 16, l = 20, bw = 18`, a
concrete nonzero positive fixed-point input `x = 131072` (`rev x 16 = 2`) satisfies
`msb (negx x) = 1`, `rev (1 + Fix(e^{rev(negx x)}, 16)) ∈ [1, 2)` (so `F_Rec`'s domain
precondition holds), `0 ≤ sigmoidApprox 16 (rev x 16) - Real.sigmoid (rev x 16) ≤ 2^(-16)/4`,
and exact hybrid-model privacy `PerfectSemiHonestPrivateProper` for `sigmoidProtocol`. -/
theorem nonvacuity_sigmoid_and_rec :
    ∃ (x : ZMod (2 ^ 20)),
      x ≠ 0 ∧ msb x = 0 ∧ msb (negx x) = 1 ∧
      let e := fix 18 (Real.exp (rev (negx x) 16)) 16
      (1 : ℝ) ≤ rev (fix 18 1 16 + e) 16 ∧ rev (fix 18 1 16 + e) 16 < 2 ∧
      0 ≤ sigmoidApprox 16 (rev x 16) - Real.sigmoid (rev x 16) ∧
      sigmoidApprox 16 (rev x 16) - Real.sigmoid (rev x 16) ≤ (2 : ℝ) ^ (-(16 : ℤ)) / 4 ∧
      PerfectSemiHonestPrivateProper (sigmoidProtocol 20 18 16) (sigmoidWorld 20 18 16)
        (sigmoidFunctionality 20 18 16) (sigmoidSim 20 18) := by
  let x : ZMod (2 ^ 20) := 131072
  have hvx : x.val = 131072 := zmod_natCast_val_of_lt (by norm_num)
  have hm0 : msb x = 0 := by rw [msb_eq_zero_iff, hvx]; norm_num
  have hmn : msb (negx x) = 1 := msb_negx_eq_one (by omega) x
  have hneg : rev (negx x) (16 : ℤ) < 0 := rev_negx_neg (by omega : 1 ≤ 20) x 16
  have he : (fix 18 (Real.exp (rev (negx x) (16 : ℤ))) (16 : ℤ)).val < 2 ^ 16 :=
    fix_exp_neg_val_lt (by omega : 16 < 18) hneg
  have hrec := rec_input_in_range (bw := 18) (s := 16) (by omega) he
  have herr := sigmoidApprox_error_bounds 16 (rev x (16 : ℤ))
  refine ⟨x, zmod_natCast_ne_zero_of_pos_lt (by norm_num) (by norm_num),
    hm0, hmn, hrec.1, hrec.2, herr.1, herr.2,
    perfectSemiHonestPrivateProper_sigmoidProtocol 20 18 16⟩

/-- Intended-domain witness for Algorithm 4 (`F_Tanh`) disproof & sharp repair: at `s = 16,
l = 20, bw = 18` with nonzero shares `x₀ = 100000`, `x₁ = 31072`, party 2's output share in
Algorithm 4 is non-uniform, `tanhParityDistinguisher` has exact advantage `1 / 2` against
`tanhUniformFunctionality` for every simulator `S`, Algorithm 4 is perfectly private against
`tanhDoubledFunctionality`, and `tanhProtocolRefreshed` restores exact uniform-share privacy. -/
theorem nonvacuity_tanh_disproof_and_repair :
    ∃ (x : Fin 2 → ZMod (2 ^ 20)),
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧
      (((tanhProtocol 20 18 16).evalWith (tanhWorld 20 18 16) x).map (fun r => r.2 1) ≠
        PMF.uniformOfFintype (ZMod (2 ^ 18))) ∧
      (∀ S,
        semiHonestAdvantage (tanhProtocol 20 18 16) (tanhWorld 20 18 16)
          (tanhUniformFunctionality 20 18 16) ({0} : Finset (Fin 2)) S x
          (tanhParityDistinguisher ({0} : Finset (Fin 2))) = 1 / 2) ∧
      PerfectSemiHonestPrivateProper (tanhProtocol 20 18 16) (tanhWorld 20 18 16)
        (tanhDoubledFunctionality 20 18 16) (tanhDoubledSim 20 18 16) ∧
      PerfectSemiHonestPrivateProper (tanhProtocolRefreshed 20 18 16)
        (tanhRefreshedWorld 20 18 16)
        (tanhUniformFunctionality 20 18 16) (tanhRefreshedSim 20 18 16) := by
  let x : Fin 2 → ZMod (2 ^ 20) := fun i => if i = 0 then 100000 else 31072
  have hx0 : x 0 = 100000 := rfl
  have hx1 : x 1 = 31072 := rfl
  refine ⟨x,
    by rw [hx0]; exact zmod_natCast_ne_zero_of_pos_lt (by norm_num) (by norm_num),
    by rw [hx1]; exact zmod_natCast_ne_zero_of_pos_lt (by norm_num) (by norm_num),
    tanhProtocol_output_not_uniform (by omega : 1 ≤ 18) 16 x,
    fun S => tanhProtocol_parity_advantage (by omega : 1 ≤ 18) 16 ({0} : Finset (Fin 2)) S x,
    perfectSemiHonestPrivateProper_tanhDoubled 20 18 (by omega : 1 ≤ 18) 16,
    perfectSemiHonestPrivateProper_tanhProtocolRefreshed 20 18 16⟩

/-- Intended-domain witness for the end-to-end Algorithm 1 (`F_exp`) protocol-to-ULP bridge at
`s = 16, l = 20, s' = 25, n = 63` (`bw_o = 29 = s + 13`): nonzero shares `x₀ = 700000`,
`x₁ = 600000` give `sfp (expProtocolTarget ...) = expTruncApprox ...` and a concrete execution in
the support of `expWorld` whose reconstructed output has `ulpIntError ≤ 6`. -/
theorem nonvacuity_exp_protocol_ulp :
    ∃ (x : Fin 2 → ZMod (2 ^ (16 + 4))),
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧
      sfp (expProtocolTarget (16 + 4) 63 16 25 x) =
        (expTruncApprox 16 25 (x 0) (x 1) : ℤ) ∧
      ∃ res ∈ ((expProtocol (16 + 4) 63 16 25).evalWith
          (expWorld (16 + 4) 63 16 25) x).support,
        ulpIntError (Real.exp (rev (reconstAdd (x 0) (x 1)) (16 : ℤ)))
          (reconstAdd (res.2 0) (res.2 1)) (16 : ℤ) ≤ 6 := by
  let x : Fin 2 → ZMod (2 ^ (16 + 4)) := fun i => if i = 0 then 700000 else 600000
  have hx0 : x 0 = 700000 := rfl
  have hx1 : x 1 = 600000 := rfl
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((expProtocol (16 + 4) 63 16 25).evalWith
      (expWorld (16 + 4) 63 16 25) x)
  refine ⟨x,
    by rw [hx0]; exact zmod_natCast_ne_zero_of_pos_lt (by norm_num) (by norm_num),
    by rw [hx1]; exact zmod_natCast_ne_zero_of_pos_lt (by norm_num) (by norm_num),
    sfp_expProtocolTarget_eq_expTruncApprox (by omega) (by omega) x,
    res, hres, expProtocol_ulp_le_six (by omega) (by omega) x hres⟩

/-- Intended-domain witness for the end-to-end Algorithm 2 (`F_expn`) protocol-to-ULP bridge and
operand bitwidth bounds at `s = 16, l = 20, s' = 28, n = 58` (`bw_o = 18 = s + 2`): nonzero shares
`x₀ = 450000`, `x₁ = 350000` give `a_i < 2^(28 + 12)`, `b_i < 2^28`,
`sfp (expnProtocolTarget ...) = expnTruncApprox ...`, and a concrete execution in the support of
`expnWorld` whose reconstructed output has `ulpIntError ≤ 1`. -/
theorem nonvacuity_expn_protocol_ulp :
    ∃ (x : Fin 2 → ZMod (2 ^ (16 + 4))),
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧
      msb (reconstAdd (x 0) (x 1)) = 1 ∧
      (expLocalB (16 + 4) 58 (16 : ℤ) (28 : ℤ) (x 0)).val < 2 ^ (28 + 12) ∧
      (expLocalC (16 + 4) 58 (16 : ℤ) (28 : ℤ) (x 0)).val < 2 ^ 28 ∧
      sfp (expnProtocolTarget (16 + 4) 58 16 28 x) =
        (expnTruncApprox 16 28 (x 0) (x 1) : ℤ) ∧
      ∃ res ∈ ((expnProtocol (16 + 4) 58 16 28).evalWith
          (expnWorld (16 + 4) 58 16 28) x).support,
        ulpIntError (Real.exp (rev (reconstAdd (x 0) (x 1)) (16 : ℤ)))
          (reconstAdd (res.2 0) (res.2 1)) (16 : ℤ) ≤ 1 := by
  let x : Fin 2 → ZMod (2 ^ (16 + 4)) := fun i => if i = 0 then 450000 else 350000
  have hx0 : x 0 = 450000 := rfl
  have hx1 : x 1 = 350000 := rfl
  have hv0 : (x 0).val = 450000 := by rw [hx0]; exact zmod_natCast_val_of_lt (by norm_num)
  have hv1 : (x 1).val = 350000 := by rw [hx1]; exact zmod_natCast_val_of_lt (by norm_num)
  have hsum : (reconstAdd (x 0) (x 1)).val = 800000 := by
    rw [reconstAdd_eq_add, ZMod.val_add, hv0, hv1]; norm_num
  have hmsb : msb (reconstAdd (x 0) (x 1)) = 1 := by
    rw [msb_eq_one_iff, hsum]; norm_num
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((expnProtocol (16 + 4) 58 16 28).evalWith
      (expnWorld (16 + 4) 58 16 28) x)
  refine ⟨x,
    by rw [hx0]; exact zmod_natCast_ne_zero_of_pos_lt (by norm_num) (by norm_num),
    by rw [hx1]; exact zmod_natCast_ne_zero_of_pos_lt (by norm_num) (by norm_num),
    hmsb,
    expLocalB_val_lt_pow (s := 16) (s' := 28) (n := 58) (by omega) (x 0),
    expLocalC_val_lt_pow (l := 16 + 4) (n := 58) (s := 16) (s' := 28) (by omega) (x 0),
    sfp_expnProtocolTarget_eq_expnTruncApprox (by omega) (by omega) x hmsb,
    res, hres, expnProtocol_ulp_le_one (by omega) (by omega) x hmsb hres⟩

end Papers.arxiv_2403_00239
