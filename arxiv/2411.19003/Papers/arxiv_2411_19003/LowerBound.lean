module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mackenzie, Abdallah Saffidine,
   "Refuting the Direct Sum Conjecture for Total Functions in Deterministic Communication
   Complexity", arXiv:2411.19003, https://arxiv.org/abs/2411.19003. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19003.Partition
import CslibFrontier.Computability.Communication.DistinctRows
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for the Alternating Communicating Game Family

This module formalizes the specialization of the inductive lower-bound machinery to the fixed
parameters `k = 10000`, `a = 10`, `Q = 255 * 2^(k - 8)`, and `φ_i = altGame Q i` from Section 4.2
of `arXiv:2411.19003`:

- `phiSeq_dims_dvd` (Lemma `lem:phi-row-divisibility`): divisibility of rows and columns of `φ_i`
  by `2^{a+2}`.
- `shifted_rung_arithmetic` (Lemma `lem:shifted-rung-arithmetic`): numerical estimates for the
  shifted rungs `j ∈ {0, 1, 2}`.
- `phiSeq_growth_step` (Proposition `prop:phi-growth-step`): inductive growth of `Λ_{φ_i}` by `k`
  per round.
- `phiZero_bracket_lower_bound` (Lemma `lem:rankclaim`): rank-based lower bound
  `D(φ_0[p, x, y]) ≥ ⌈log₂(p + log₂ y)⌉` via `Cslib.Communication.card_image_le_two_pow_rank` and
  `Cslib.Communication.clog_rank_le_ecomplexity`.
- `phiZero_seed_lower_bound` (Lemma `lem:phi-zero-seed`).
- `phiSeq_one_weak_side` (Lemma `lem:phi-one-weak-side-condition`), `phiSeq_weak_side_step`
  (Lemma `lem:phi-weak-side-propagates`), and `phiSeq_one_lambda` (Lemma `lem:phi-one-lambda`).
- `phiSeq_bundled_lower_bound` (Corollary `cor:phi-bundled`) and
  `phiSeq_commComplexity_lower_bound` (Corollary `cor:lower-bound-phi`): `D(φ_i) ≥ k * i` for all
  `i ≥ 1`.
-/

public section

namespace Papers.arxiv_2411_19003

open Cslib.Communication Finset

/-! ### Fixed Parameter Specialization (`k = 10000`, `a = 10`, `Q = 255 * 2^{k-8}`) -/

/-- Fixed round-gain parameter `k = 10000`. -/
@[expose] def paramK : ℕ := 10000

/-- Fixed row-divisibility exponent `a = 10`. -/
@[expose] def paramA : ℕ := 10

/-- Fixed interlacing factor `Q = 255 * 2^{k - 8}`. -/
@[expose] def paramQ : ℕ := 255 * 2 ^ (paramK - 8)

/-- Specialized alternating communicating game family `φ_i = altGame Q i`. -/
@[expose] def phiSeq (i : ℕ) : BoolGame := altGame paramQ i

/-- Value of `paramK`. -/
theorem paramK_eq : paramK = 10000 := rfl

/-- Value of `paramA`. -/
theorem paramA_eq : paramA = 10 := rfl

/-- Base case `phiSeq 0 = phiZero`. -/
theorem phiSeq_zero : phiSeq 0 = phiZero := rfl

/-- Step identity `phiSeq (i + 1) = ((phiSeq i).interlace paramQ).transpose`. -/
theorem phiSeq_succ (i : ℕ) : phiSeq (i + 1) = ((phiSeq i).interlace paramQ).transpose := rfl

/-- Positivity of `paramQ` without expanding `2 ^ 9992`. -/
theorem paramQ_pos : 1 ≤ paramQ := by
  change 1 ≤ 255 * 2 ^ (paramK - 8)
  exact Nat.mul_pos (by norm_num) (pow_pos (by norm_num) _)

/-- Real cast identity `paramQ = (255 / 256) * 2 ^ paramK` without expanding `2 ^ 9992`. -/
theorem paramQ_cast : (paramQ : ℝ) = (255 : ℝ) / 256 * (2 : ℝ) ^ paramK := by
  change ((255 * 2 ^ (paramK - 8) : ℕ) : ℝ) = _
  push_cast
  have h : (2 : ℝ) ^ paramK = (2 : ℝ) ^ (paramK - 8) * (2 : ℝ) ^ (8 : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel (by rw [paramK_eq]; omega)]
  rw [h]
  norm_num
  ring

/-- Auxiliary bound `2^{3/8} < 13/10`. -/
private theorem two_rpow_three_eighths_lt : (2 : ℝ) ^ ((3 : ℝ) / 8) < 13 / 10 := by
  have h8 : ((2 : ℝ) ^ ((3 : ℝ) / 8)) ^ (8 : ℕ) < (13 / 10 : ℝ) ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 8) := Real.rpow_nonneg (by norm_num) _
  by_contra hle
  push Not at hle
  have hpow : (13 / 10 : ℝ) ^ (8 : ℕ) ≤ ((2 : ℝ) ^ ((3 : ℝ) / 8)) ^ (8 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hle 8
  linarith

/-- Auxiliary bound `10 / 13 < 2^{-3/8}`. -/
private theorem ten_div_thirteen_lt_two_rpow_neg : (10 : ℝ) / 13 < (2 : ℝ) ^ (-(3 : ℝ) / 8) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 8) := Real.rpow_pos_of_pos (by norm_num) _
  have hinv : (2 : ℝ) ^ (-(3 : ℝ) / 8) = ((2 : ℝ) ^ ((3 : ℝ) / 8))⁻¹ := by
    rw [show -(3 : ℝ) / 8 = -((3 : ℝ) / 8) by ring, Real.rpow_neg (by norm_num)]
  rw [hinv, ← mul_lt_mul_iff_right₀ hpos, mul_inv_cancel₀ hpos.ne']
  linarith [two_rpow_three_eighths_lt]

/-- General dimension divisibility for `altGame Q i` (kept parametric in `Q` so kernel reduction
never attempts to evaluate `2 ^ paramQ`). -/
private theorem altGame_dims_dvd {Q d : ℕ} (hQ : 1 ≤ Q) (hd : 2 ^ d ∣ Q) {i : ℕ} (hi : 1 ≤ i) :
    2 ^ d ∣ (altGame Q i).rows ∧ 2 ^ d ∣ (altGame Q i).cols := by
  have hQ_ge : d ≤ Q := (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_dvd hQ hd)
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [altGame_succ_rows, altGame_succ_cols, altGame_zero, phiZero_rows, phiZero_cols,
        one_mul]
      exact ⟨Nat.pow_dvd_pow 2 hQ_ge, hd⟩
    · rcases ih hipos with ⟨_, hc⟩
      simp only [altGame_succ_rows, altGame_succ_cols]
      exact ⟨dvd_pow hc (Nat.pos_iff_ne_zero.mp hQ), dvd_mul_of_dvd_right hd _⟩

/-- Lemma `lem:phi-row-divisibility` (`main.tex:3340-3371`):
for `k = 10000`, `a = 10`, and any `i ≥ 1`, both the number of rows and the number of columns of
`φ_i` are divisible by `2^{a + 2}`. -/
theorem phiSeq_dims_dvd {i : ℕ} (hi : 1 ≤ i) :
    2 ^ (paramA + 2) ∣ (phiSeq i).rows ∧ 2 ^ (paramA + 2) ∣ (phiSeq i).cols := by
  have hQdvd : 2 ^ (paramA + 2) ∣ paramQ := by
    change 2 ^ (paramA + 2) ∣ 255 * 2 ^ (paramK - 8)
    have hsplit : 2 ^ (paramK - 8) = 2 ^ (paramA + 2) * 2 ^ (paramK - 8 - (paramA + 2)) := by
      rw [← pow_add, Nat.add_sub_cancel' (by rw [paramK_eq, paramA_eq]; omega)]
    rw [hsplit]
    exact ⟨255 * 2 ^ (paramK - 8 - (paramA + 2)), by ring⟩
  exact altGame_dims_dvd paramQ_pos hQdvd hi

/-- Lemma `lem:shifted-rung-arithmetic` (`main.tex:3376-3466`):
numerical bounds for `k = 10000`, `a = 10`, and `j ∈ {0, 1, 2}`. -/
theorem shifted_rung_arithmetic {j : ℕ} (hj : j ≤ 2) :
    let ρ : ℝ := Real.sqrt ((paramK : ℝ) + (paramA : ℝ))
    let β : ℝ := (ρ - 1) / (ρ - 2)
    let k_j : ℕ := paramK - j
    let a_j : ℕ := paramA + j
    let P_j : ℕ :=
      ⌊(paramQ : ℝ) * (((2 : ℝ) ^ ((paramA : ℝ) - 3 / 8) - 1) / ((2 : ℝ) ^ a_j - 1))⌋₊
    (ρ - 1) ^ (k_j - 3) ≤ ρ ^ (k_j - 5) ∧
    ⌊6 * (2 : ℝ) ^ (k_j - 3) * β ^ 2⌋₊ ≤ P_j := by
  set ρ : ℝ := Real.sqrt ((paramK : ℝ) + (paramA : ℝ))
  set β : ℝ := (ρ - 1) / (ρ - 2)
  set k_j : ℕ := paramK - j
  set a_j : ℕ := paramA + j
  have h100_lt : (100 : ℝ) < ρ := by
    dsimp [ρ, paramK, paramA]
    rw [show (100 : ℝ) = Real.sqrt 10000 by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt_101 : ρ < 101 := by
    dsimp [ρ, paramK, paramA]
    rw [show (101 : ℝ) = Real.sqrt 10201 by
      rw [show (10201 : ℝ) = 101 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hρpos : 0 < ρ := by linarith
  have hkj_ge : 9995 ≤ k_j - 3 := by dsimp [k_j, paramK]; omega
  constructor
  · -- First bound: (ρ - 1)^(k_j - 3) ≤ ρ^(k_j - 5)
    have h1 : 1 - 1 / ρ ≤ Real.exp (-(1 / ρ)) := by
      have := Real.add_one_le_exp (-(1 / ρ))
      linarith
    have hpow : (1 - 1 / ρ) ^ (k_j - 3) ≤ Real.exp (-((k_j - 3 : ℕ) : ℝ) / ρ) := by
      have hnonneg : 0 ≤ 1 - 1 / ρ := by
        rw [sub_nonneg, div_le_one hρpos]; linarith
      calc (1 - 1 / ρ) ^ (k_j - 3)
          ≤ (Real.exp (-(1 / ρ))) ^ (k_j - 3) := pow_le_pow_left₀ hnonneg h1 _
        _ = Real.exp (((k_j - 3 : ℕ) : ℝ) * -(1 / ρ)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-((k_j - 3 : ℕ) : ℝ) / ρ) := by ring_nf
    have hexp_le : Real.exp (-((k_j - 3 : ℕ) : ℝ) / ρ) ≤ ρ⁻¹ ^ 2 := by
      have harg : -((k_j - 3 : ℕ) : ℝ) / ρ ≤ -14 := by
        have hkjR : (9995 : ℝ) ≤ ((k_j - 3 : ℕ) : ℝ) := by exact_mod_cast hkj_ge
        rw [div_le_iff₀ hρpos]
        nlinarith
      have h14 : Real.exp (-14) ≤ ρ⁻¹ ^ 2 := by
        rw [Real.exp_neg, inv_pow, inv_le_inv₀ (Real.exp_pos 14) (pow_pos hρpos 2)]
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
        have h214 : (2 : ℝ) ^ (14 : ℕ) ≤ Real.exp 14 := by
          calc (2 : ℝ) ^ (14 : ℕ) ≤ (Real.exp 1) ^ (14 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 14
            _ = Real.exp ((14 : ℕ) * (1 : ℝ)) := by rw [← Real.exp_nat_mul]
            _ = Real.exp 14 := by norm_num
        have hρ2 : ρ ^ 2 < (2 : ℝ) ^ (14 : ℕ) := by nlinarith
        linarith
      exact (Real.exp_le_exp.mpr harg).trans h14
    have hsplit : (ρ - 1) ^ (k_j - 3) = ρ ^ (k_j - 3) * (1 - 1 / ρ) ^ (k_j - 3) := by
      rw [← mul_pow]; congr 1; field_simp [hρpos.ne']
    rw [hsplit]
    have hpow2 : ρ ^ (k_j - 3) = ρ ^ (k_j - 5) * ρ ^ 2 := by
      rw [← pow_add]; congr 1; dsimp [k_j, paramK]; omega
    calc ρ ^ (k_j - 3) * (1 - 1 / ρ) ^ (k_j - 3)
        ≤ ρ ^ (k_j - 3) * (ρ⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left (hpow.trans hexp_le) (pow_nonneg hρpos.le _)
      _ = ρ ^ (k_j - 5) := by
          rw [hpow2, inv_pow]; field_simp [hρpos.ne']
  · -- Second bound: ⌊6 * 2^(k_j - 3) * β^2⌋₊ ≤ P_j
    apply Nat.floor_mono
    have hβ_lt : β < 99 / 98 := by
      dsimp [β]
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hnum_gt : (10227 : ℝ) / 13 < (2 : ℝ) ^ ((paramA : ℝ) - 3 / 8) - 1 := by
      have hpow_eq : (2 : ℝ) ^ ((paramA : ℝ) - 3 / 8) = 1024 * (2 : ℝ) ^ (-(3 : ℝ) / 8) := by
        dsimp [paramA]
        rw [show (10 : ℝ) - 3 / 8 = (10 : ℝ) + (-(3 : ℝ) / 8) by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [hpow_eq]
      linarith [ten_div_thirteen_lt_two_rpow_neg]
    have hQ_cast : (paramQ : ℝ) = (255 : ℝ) / 256 * (2 : ℝ) ^ paramK := paramQ_cast
    have h2kj : (2 : ℝ) ^ (k_j - 3) = (2 : ℝ) ^ paramK / (8 * (2 : ℝ) ^ j) := by
      have hsplit : (2 : ℝ) ^ paramK = (2 : ℝ) ^ (k_j - 3) * (8 * (2 : ℝ) ^ j) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_add, ← pow_add]
        congr 1; dsimp [k_j]; rw [paramK_eq]; omega
      rw [hsplit]; field_simp [pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ a_j - 1 := by
      dsimp [a_j, paramA]
      have : (2 : ℝ) ^ (10 + j) ≥ (2 : ℝ) ^ (10 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; linarith
    have hrat : (6 : ℝ) / (8 * (2 : ℝ) ^ j) * ((2 : ℝ) ^ a_j - 1) * (99 / 98 : ℝ) ^ 2 /
        (10227 / 13 : ℝ) ≤ 255 / 256 := by
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl | rfl <;> dsimp [a_j, paramA] <;> norm_num
    have hstep1 : 6 * (2 : ℝ) ^ (k_j - 3) * β ^ 2 * ((2 : ℝ) ^ a_j - 1) ≤
        (paramQ : ℝ) * ((2 : ℝ) ^ ((paramA : ℝ) - 3 / 8) - 1) := by
      rw [hQ_cast, h2kj]
      have hβ2 : β ^ 2 ≤ (99 / 98 : ℝ) ^ 2 := by
        have hβpos : 0 ≤ β := div_nonneg (by linarith) (by linarith)
        exact pow_le_pow_left₀ hβpos hβ_lt.le 2
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ paramK := by positivity
      have h2j_pos : (0 : ℝ) < 8 * (2 : ℝ) ^ j := by positivity
      calc 6 * ((2 : ℝ) ^ paramK / (8 * (2 : ℝ) ^ j)) * β ^ 2 * ((2 : ℝ) ^ a_j - 1)
          ≤ 6 * ((2 : ℝ) ^ paramK / (8 * (2 : ℝ) ^ j)) *
              (99 / 98 : ℝ) ^ 2 * ((2 : ℝ) ^ a_j - 1) := by
            gcongr
        _ = (2 : ℝ) ^ paramK * ((6 : ℝ) / (8 * (2 : ℝ) ^ j) * ((2 : ℝ) ^ a_j - 1) *
              (99 / 98 : ℝ) ^ 2 / (10227 / 13 : ℝ)) * (10227 / 13 : ℝ) := by ring
        _ ≤ (2 : ℝ) ^ paramK * (255 / 256 : ℝ) * (10227 / 13 : ℝ) := by gcongr
        _ ≤ (2 : ℝ) ^ paramK * (255 / 256 : ℝ) * ((2 : ℝ) ^ ((paramA : ℝ) - 3 / 8) - 1) := by
            gcongr
        _ = 255 / 256 * (2 : ℝ) ^ paramK * ((2 : ℝ) ^ ((paramA : ℝ) - 3 / 8) - 1) := by ring
    rw [← mul_div_assoc, le_div_iff₀ hden_pos]
    exact hstep1

/-- Proposition `prop:phi-growth-step` (`main.tex:3468-3586`):
for `k = 10000`, `a = 10`, and any `i ≥ 1`, if `D(φ_i[1, 2^{-k-a}, 2^{-3}]) ≥ 1`, then
each shifted rung grows by `k - j` and `Λ_{φ_{i+1}}(1, 2^{-k-a}, 2^{-3/8}) ≥ k + Λ_{φ_i}(...)`. -/
theorem phiSeq_growth_step {i : ℕ}
    (hside : 1 ≤ bracketComplexity (phiSeq i) 1
      ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))) ((2 : ℝ) ^ (-3 : ℝ))) :
    (∀ j : ℕ, j ≤ 2 →
      (paramK - j) + lambdaVal (phiSeq i) 1 ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ)))
        ((2 : ℝ) ^ (-(3 : ℝ) / 8)) ≤
      bracketComplexity (phiSeq (i + 1)) 1 ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ)))
        ((2 : ℝ) ^ (-(3 : ℝ) / 8 - (j : ℝ)))) ∧
    paramK + lambdaVal (phiSeq i) 1 ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ)))
      ((2 : ℝ) ^ (-(3 : ℝ) / 8)) ≤
    lambdaVal (phiSeq (i + 1)) 1 ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ)))
      ((2 : ℝ) ^ (-(3 : ℝ) / 8)) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  set x0 : ℝ := (2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))
  set ρ : ℝ := Real.sqrt ((paramK : ℝ) + (paramA : ℝ))
  set β : ℝ := (ρ - 1) / (ρ - 2)
  have hx0_pos : 0 < x0 := Real.rpow_pos_of_pos h2pos _
  have hx0_le1 : x0 ≤ 1 := by
    dsimp [x0, paramK, paramA]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hρ_gt2 : 2 < ρ := by
    dsimp [ρ, paramK, paramA]
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hρ_sq : ρ ^ 2 = (paramK : ℝ) + (paramA : ℝ) := Real.sq_sqrt (by positivity)
  have hrung : ∀ j : ℕ, j ≤ 2 →
      (paramK - j) + lambdaVal (phiSeq i) 1 x0 ((2 : ℝ) ^ (-(3 : ℝ) / 8)) ≤
      bracketComplexity (phiSeq (i + 1)) 1 x0 ((2 : ℝ) ^ (-(3 : ℝ) / 8 - (j : ℝ))) := by
    intro j hj
    set k_j : ℕ := paramK - j
    set a_j : ℕ := paramA + j
    set η_j : ℝ := (2 : ℝ) ^ (-(3 : ℝ) / 8 - (j : ℝ))
    set x_j : ℝ := (2 : ℝ) ^ (-(a_j : ℝ))
    set α : ℝ := (2 : ℝ) ^ ((paramA : ℝ) - 3 / 8)
    have hη_pos : 0 < η_j := Real.rpow_pos_of_pos h2pos _
    have hη_le1 : η_j ≤ 1 := by
      dsimp [η_j]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have htr : bracketComplexity (phiSeq (i + 1)) 1 x0 η_j =
        bracketComplexity ((phiSeq i).interlace paramQ) 1 η_j x0 := by
      simpa [phiSeq, altGame_succ, BoolGame.transpose_transpose] using
        bracketComplexity_transpose (phiSeq (i + 1)) hx0_pos hx0_le1 hη_pos hη_le1
    rw [htr]
    have hα_gt1 : 1 < α := by
      dsimp [α, paramA]
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 10 - 3 / 8)
    have hxj_pos : 0 < x_j := Real.rpow_pos_of_pos h2pos _
    have hxj_lt1 : x_j < 1 := by
      dsimp [x_j, a_j]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (by rw [paramA_eq]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
    have hα_xj : α * x_j = η_j := by
      dsimp [α, x_j, η_j, a_j]
      rw [← Real.rpow_add h2pos]
      congr 1; push_cast; ring
    have hfrac_eq : (paramQ : ℝ) * (α - 1) * x_j / (1 - x_j) =
        (paramQ : ℝ) * (((2 : ℝ) ^ ((paramA : ℝ) - 3 / 8) - 1) / ((2 : ℝ) ^ a_j - 1)) := by
      have hxj_inv : x_j = ((2 : ℝ) ^ a_j)⁻¹ := by
        dsimp [x_j]; rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have h2aj_ne : (2 : ℝ) ^ a_j ≠ 0 := pow_ne_zero a_j (by norm_num)
      have hden1 : 1 - ((2 : ℝ) ^ a_j)⁻¹ ≠ 0 := by
        rw [← hxj_inv]; linarith
      have hden2 : (2 : ℝ) ^ a_j - 1 ≠ 0 := by
        have : (1 : ℝ) < (2 : ℝ) ^ a_j := by
          have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ a_j :=
            pow_le_pow_right₀ (by norm_num) (by dsimp [a_j]; rw [paramA_eq]; omega)
          norm_num at this; linarith
        linarith
      dsimp [α]
      rw [mul_assoc, mul_div_assoc]
      congr 1
      rw [hxj_inv]
      field_simp [h2aj_ne, hden1, hden2]
    obtain ⟨hnum_j, hP_j⟩ := shifted_rung_arithmetic hj
    set target : ℕ := ⌊6 * (2 : ℝ) ^ (k_j - 3) * β ^ 2⌋₊
    have htarget_ge1 : 1 ≤ target := by
      apply Nat.le_floor
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k_j - 3) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hβ1 : 1 ≤ β := by dsimp [β]; rw [one_le_div (by linarith)]; linarith
      have h2 : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ hβ1
      have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (k_j - 3) * β ^ 2 := by nlinarith
      push_cast; linarith
    have hPj_ge : target ≤ ⌊(paramQ : ℝ) * (α - 1) * x_j / (1 - x_j)⌋₊ := by
      rw [hfrac_eq]; exact hP_j
    have hbal := bracketComplexity_balancing (phiSeq i) (p := paramQ) (y := x0)
      hα_gt1 hxj_pos hxj_lt1 (hα_xj ▸ hη_le1) hx0_pos hx0_le1 (htarget_ge1.trans hPj_ge)
    rw [hα_xj] at hbal
    have hmo := bracketComplexity_mono (phiSeq i) htarget_ge1 hPj_ge hxj_pos le_rfl hxj_lt1.le
      hx0_pos le_rfl hx0_le1
    -- Apply Iterated Partition Lemma with k' = k_j - 3, s = 2, p = 6, x = 2^{3 - k - a}, y = 2^{-1}
    have hkj_ge5 : 5 ≤ k_j := by dsimp [k_j, paramK]; omega
    have hka_sum : (k_j : ℝ) + (a_j : ℝ) = (paramK : ℝ) + (paramA : ℝ) := by
      dsimp [k_j, a_j, paramK, paramA]
      rw [Nat.cast_sub (by omega : j ≤ 10000), Nat.cast_add]
      ring
    have hx_seed_le : (2 : ℝ) ^ (3 - (paramK : ℝ) - (paramA : ℝ)) ≤
        (2 : ℝ) ^ (-((k_j - 3 : ℕ) : ℤ)) := by
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast, Nat.cast_sub (by omega : 3 ≤ k_j)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        dsimp [k_j, paramK, paramA]; rw [Nat.cast_sub (by omega)]; push_cast; linarith)
    have hside6 : 1 ≤ bracketComplexity (phiSeq i) 6
        ((2 : ℝ) ^ (3 - (paramK : ℝ) - (paramA : ℝ))) ((2 : ℝ) ^ (-1 : ℝ) / 4) := by
      have hdiv4 : (2 : ℝ) ^ (-1 : ℝ) / 4 = (2 : ℝ) ^ (-3 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_sub h2pos]
        congr 1; norm_num
      have hx0_eq : x0 = (2 : ℝ) ^ (-(paramK : ℝ) - (paramA : ℝ)) := by
        dsimp [x0]; push_cast; congr 1; ring
      rw [hdiv4]
      exact hside.trans (bracketComplexity_mono (phiSeq i) le_rfl (by omega)
        hx0_pos (by rw [hx0_eq]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by dsimp [paramK, paramA]; norm_num))
        (Real.rpow_pos_of_pos h2pos _) le_rfl
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)))
    have hiter := iterated_partition (phiSeq i) (s := 2) (k := k_j - 3) (p := 6) hρ_gt2
      (by omega) (by omega) (Real.rpow_pos_of_pos h2pos _) hx_seed_le
      (Real.rpow_pos_of_pos h2pos _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)) hside6
      (by simpa [show k_j - 3 - 2 = k_j - 5 by omega] using hnum_j)
    dsimp only at hiter
    have hx_end : (2 : ℝ) ^ (k_j - 3) * (2 : ℝ) ^ (3 - (paramK : ℝ) - (paramA : ℝ)) = x_j := by
      rw [← Real.rpow_natCast, ← Real.rpow_add h2pos]
      dsimp [x_j]
      congr 1
      rw [Nat.cast_sub (by omega : 3 ≤ k_j)]
      push_cast
      linarith
    have hy_end : ((2 : ℝ) ^ (-1 : ℝ)) ^ (ρ ^ 2) = x0 := by
      rw [hρ_sq, ← Real.rpow_mul h2pos.le]
      dsimp [x0]; push_cast; congr 1; ring
    have hp_end : (2 : ℝ) ^ (k_j - 3) * ((ρ - 1) / (ρ - 2)) ^ 2 * ((6 : ℕ) : ℝ) =
        6 * (2 : ℝ) ^ (k_j - 3) * β ^ 2 := by
      dsimp [β]; ring
    rw [hx_end, hy_end, hp_end] at hiter
    change k_j - 3 + _ ≤ bracketComplexity (phiSeq i) target x_j x0 at hiter
    have hseed := seed_collapse (phiSeq i) (a := (paramA : ℝ)) (k := paramK)
      (by dsimp [paramA]; norm_num) (by dsimp [paramK]; omega)
      (by
        have hx0_eq : (2 : ℝ) ^ (-(paramK : ℝ) - (paramA : ℝ)) = x0 := by
          dsimp [x0]; push_cast; congr 1; ring
        rw [hx0_eq]; exact hside)
    have hx0_eq : (2 : ℝ) ^ (-(paramK : ℝ) - (paramA : ℝ)) = x0 := by
      dsimp [x0]; push_cast; congr 1; ring
    rw [hx0_eq] at hseed
    omega
  refine ⟨hrung, ?_⟩
  rw [le_lambdaVal_iff]
  have h0 := hrung 0 (by omega)
  have h1 := hrung 1 (by omega)
  have h2 := hrung 2 (by omega)
  have heq0 : (2 : ℝ) ^ (-(3 : ℝ) / 8 - ((0 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(3 : ℝ) / 8) := by
    simp
  have heq1 : (2 : ℝ) ^ (-(3 : ℝ) / 8 - ((1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(3 : ℝ) / 8) / 2 := by
    rw [Nat.cast_one, Real.rpow_sub h2pos, Real.rpow_one]
  have heq2 : (2 : ℝ) ^ (-(3 : ℝ) / 8 - ((2 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(3 : ℝ) / 8) / 4 := by
    rw [Nat.cast_ofNat, Real.rpow_sub h2pos]; norm_num
  rw [heq0] at h0
  rw [heq1] at h1
  rw [heq2] at h2
  dsimp [paramK] at h0 h1 h2 ⊢
  omega

/-! ### Base-Case Rank Bound and Bootstrap for `φ₁` (`lem:rankclaim` – `lem:phi-one-lambda`) -/

/-- Lemma `lem:rankclaim` (`main.tex:3593-3636`):
for `1 ≤ p`, `0 < x, y ≤ 1` with `p + log₂ y > 0`, we have
`D(φ_0[p, x, y]) ≥ ⌈log₂(p + log₂ y)⌉₊`. -/
theorem phiZero_bracket_lower_bound {p : ℕ} {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hpos : 0 < (p : ℝ) + Real.logb 2 y) :
    ⌈Real.logb 2 ((p : ℝ) + Real.logb 2 y)⌉₊ ≤ bracketComplexity phiZero p x y := by
  classical
  rw [le_bracketComplexity_iff phiZero p hx0 hx1 hy0 hy1]
  rintro g ⟨R, C, hR, hC, rfl⟩
  -- Every matrix in φ_0[p, x, y] has all p rows and |C| = ⌈2^p y⌉ distinct columns
  have hR_univ : R = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hcard := hR.card
    have hceil1 : ⌈(phiZero.rows : ℝ) * x⌉₊ = 1 := by
      have : (phiZero.rows : ℝ) * x = x := by rw [phiZero_rows]; simp
      rw [this]
      exact le_antisymm (Nat.ceil_le.mpr (by simpa using hx1))
        (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne')
    rw [hceil1, mul_one] at hcard
    simpa [phiZero_rows] using hcard
  -- Distinct columns of (phiZero.interlace p).extract R C
  have hcol_inj : Function.Injective (fun j : Fin C.card ↦
      fun i : Fin R.card ↦ ((phiZero.interlace p).extract R C).val i j) := by
    intro j₁ j₂ hcol
    apply (C.orderEmbOfFin rfl).injective
    apply (baseNEquiv phiZero.cols p).injective
    funext γ
    have hγ_mem : (rowBlockEquiv phiZero.rows p).symm (γ, ⟨0, by decide⟩) ∈ R := by
      rw [hR_univ]; exact mem_univ _
    let i := (R.orderIsoOfFin rfl).symm ⟨(rowBlockEquiv phiZero.rows p).symm (γ, ⟨0, by decide⟩),
      hγ_mem⟩
    have hi_eq : R.orderEmbOfFin rfl i =
        (rowBlockEquiv phiZero.rows p).symm (γ, ⟨0, by decide⟩) := by
      change ((R.orderIsoOfFin rfl) i).1 = _; simp [i]
    have hval := congrFun hcol i
    change (phiZero.interlace p).val (R.orderEmbOfFin rfl i) (C.orderEmbOfFin rfl j₁) =
      (phiZero.interlace p).val (R.orderEmbOfFin rfl i) (C.orderEmbOfFin rfl j₂) at hval
    rw [hi_eq, BoolGame.interlace_eq_funcInterlace, BoolGame.interlace_eq_funcInterlace] at hval
    simp only [funcInterlace_apply, Equiv.apply_symm_apply] at hval
    set a₁ : Fin phiZero.cols := baseNEquiv phiZero.cols p (C.orderEmbOfFin rfl j₁) γ
    set a₂ : Fin phiZero.cols := baseNEquiv phiZero.cols p (C.orderEmbOfFin rfl j₂) γ
    have hlt1 : a₁.val < 2 := a₁.isLt
    have hlt2 : a₂.val < 2 := a₂.isLt
    have h12 : a₁.val = 0 ↔ a₂.val = 0 := by
      simpa only [phiZero_val, beq_iff_eq] using iff_of_eq (congrArg (· = true) hval)
    ext
    omega
  -- Apply card_image_le_two_pow_rank to the transpose of g
  set M := (phiZero.interlace p).extract R C
  have hcol_inj' : Function.Injective M.transpose.val := hcol_inj
  have hcard_le : C.card ≤ 2 ^ (communicationMatrix ℝ M.val).rank := by
    have h := card_image_le_two_pow_rank ℝ M.transpose.val
    rw [Finset.card_image_of_injective _ hcol_inj', Finset.card_univ, Fintype.card_fin,
      BoolGame.rank_transpose] at h
    exact h
  -- Rank lower bound: p + log₂ y ≤ rank(M)
  set d : ℕ := (communicationMatrix ℝ M.val).rank
  have h2py_le : (2 : ℝ) ^ p * y ≤ (2 : ℝ) ^ d := by
    have hC_ge : (2 : ℝ) ^ p * y ≤ (C.card : ℝ) := by
      rw [hC, phiZero_cols]; simpa using Nat.le_ceil ((2 : ℝ) ^ p * y)
    exact hC_ge.trans (by exact_mod_cast hcard_le)
  have hd_ge : (p : ℝ) + Real.logb 2 y ≤ (d : ℝ) := by
    have hlog := (Real.logb_le_logb (b := 2) (by norm_num) (mul_pos (by positivity) hy0)
      (by positivity)).mpr h2py_le
    rw [Real.logb_mul (by positivity) hy0.ne', Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, mul_one] at hlog
    exact hlog
  -- Rank bound on communication complexity: Nat.clog 2 d ≤ M.commComplexity
  have hrank_cc : Nat.clog 2 d ≤ M.commComplexity := by
    rw [BoolGame.le_commComplexity_iff]
    intro p hp
    have h1 : (Nat.clog 2 d : ℕ∞) ≤ Protocol.ecomplexityFun M.val :=
      clog_rank_le_ecomplexity ℝ M.val
    have h2 : Protocol.ecomplexityFun M.val ≤ (p.depth : ℕ∞) :=
      Protocol.ecomplexityFun_le_depth hp
    exact_mod_cast h1.trans h2
  -- Finally ⌈log₂(p + log₂ y)⌉₊ ≤ Nat.clog 2 d
  have hceil_le : ⌈Real.logb 2 ((p : ℝ) + Real.logb 2 y)⌉₊ ≤ Nat.clog 2 d := by
    apply Nat.ceil_le.mpr
    have hd_pow : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by norm_num) d
    have hle_pow : (p : ℝ) + Real.logb 2 y ≤ (2 : ℝ) ^ Nat.clog 2 d :=
      hd_ge.trans (by exact_mod_cast hd_pow)
    have hlog := (Real.logb_le_logb (b := 2) (by norm_num) hpos (by positivity)).mpr hle_pow
    simpa [Real.logb_pow] using hlog
  exact hceil_le.trans hrank_cc

/-- Lemma `lem:phi-zero-seed` (`main.tex:3639-3695`):
for positive `Q`, `0 < θ, y, x ≤ 1`, and `q = ⌊Q θ⌋₊ ≥ 1`,
`D(φ_0[q, x, y]) ≤ D(φ_0⟨Q⟩[1, θ, y])`. -/
theorem phiZero_seed_lower_bound {Q : ℕ} {θ x y : ℝ}
    (hQ : 1 ≤ Q) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1) (hq : 1 ≤ ⌊(Q : ℝ) * θ⌋₊) :
    bracketComplexity phiZero ⌊(Q : ℝ) * θ⌋₊ x y ≤
      bracketComplexity (phiZero.interlace Q) 1 θ y := by
  set q : ℕ := ⌊(Q : ℝ) * θ⌋₊
  have hne := bracketSet_nonempty (phiZero.interlace Q) 1 hθ0 hθ1 hy0 hy1
  refine setCommComplexity_le_of_setSubgame hne ?_
  rintro g ⟨R₁, C₁, hR₁, hC₁, rfl⟩
  have hr1 : (phiZero.interlace Q).rows * 1 = Q := by simp [phiZero_rows]
  have hc1 : (phiZero.interlace Q).cols ^ 1 = phiZero.cols ^ Q := by simp
  let eR : Fin ((phiZero.interlace Q).rows * 1) ≃ Fin Q := finCongr hr1
  let eC : Fin ((phiZero.interlace Q).cols ^ 1) ≃ Fin (phiZero.cols ^ Q) := finCongr hc1
  set R : Finset (Fin Q) := R₁.map eR.toEmbedding
  set C : Finset (Fin (phiZero.cols ^ Q)) := C₁.map eC.toEmbedding
  have hR_card : #R = ⌈(Q : ℝ) * θ⌉₊ := by
    have hc := hR₁.card
    rw [card_map, hc]
    simp [phiZero_rows]
  have hq_le_R : q ≤ #R := by
    rw [hR_card]; exact Nat.floor_le_ceil _
  obtain ⟨Q', hQ'_sub, hQ'_card⟩ := Finset.exists_subset_card_eq hq_le_R
  have hQ'_ne : Q'.Nonempty := Finset.card_pos.mp (hQ'_card ▸ hq)
  set D_Q := qProjCols phiZero.cols Q Q' C
  have hq_le_Q : q ≤ Q := by
    calc q ≤ #R := hq_le_R
      _ ≤ Q := (card_le_univ R).trans_eq (by simp)
  have hD_ge : ⌈((phiZero.cols : ℝ) ^ q) * y⌉₊ ≤ #D_Q := by
    apply Nat.ceil_le.mpr
    have hcol := card_le_card_qProjCols_mul phiZero.cols Q Q' C
    have hsubQ : Q - Q'.card = Q - q := by rw [hQ'_card]
    rw [hsubQ] at hcol
    have hC_ge : (phiZero.cols : ℝ) ^ Q * y ≤ (#C : ℝ) := by
      rw [card_map, hC₁]
      simpa only [BoolGame.interlace_cols, pow_one, Nat.cast_pow] using
        Nat.le_ceil ((phiZero.cols : ℝ) ^ Q * y)
    have hcolR : (#C : ℝ) ≤ (#D_Q : ℝ) * (phiZero.cols : ℝ) ^ (Q - q) := by exact_mod_cast hcol
    have hpow_split : (phiZero.cols : ℝ) ^ Q =
        (phiZero.cols : ℝ) ^ q * (phiZero.cols : ℝ) ^ (Q - q) := by
      rw [← pow_add, Nat.add_sub_cancel' hq_le_Q]
    rw [hpow_split] at hC_ge
    have hpos : (0 : ℝ) < (phiZero.cols : ℝ) ^ (Q - q) := by rw [phiZero_cols]; positivity
    nlinarith
  obtain ⟨D', hD'_sub, hD'_card⟩ := Finset.exists_subset_card_eq hD_ge
  -- Lift R to Fin (1 * Q) and build the projected subgame
  have hrtot : (phiZero.interlace Q).rows * 1 = phiZero.rows * Q := by simp [phiZero_rows]
  let eRtot : Fin ((phiZero.interlace Q).rows * 1) ≃ Fin (phiZero.rows * Q) := finCongr hrtot
  set R_phi : Finset (Fin (phiZero.rows * Q)) := R₁.map eRtot.toEmbedding
  have hS_univ : qProjRows phiZero.rows Q Q' R_phi = Finset.univ := by
    ext i
    simp only [mem_qProjRows_iff, mem_univ, iff_true]
    have hq_mem : Q'.orderEmbOfFin rfl (rowBlockEquiv phiZero.rows Q'.card i).1 ∈ R :=
      hQ'_sub (Finset.orderEmbOfFin_mem Q' rfl _)
    rcases mem_map.mp hq_mem with ⟨a, ha, haeq⟩
    refine mem_map.mpr ⟨a, ha, ?_⟩
    ext
    have h0 : (rowBlockEquiv phiZero.rows Q'.card i).2.val = 0 := by
      have hlt : (rowBlockEquiv phiZero.rows Q'.card i).2.val < 1 :=
        (rowBlockEquiv phiZero.rows Q'.card i).2.isLt
      omega
    have ha_val : a.val = (Q'.orderEmbOfFin rfl (rowBlockEquiv phiZero.rows Q'.card i).1).val :=
      congrArg Fin.val haeq
    change a.val = ((rowBlockEquiv phiZero.rows Q).symm _).val
    rw [rowBlockEquiv_symm_apply_val, h0, add_zero]
    change a.val = 1 * _
    rw [one_mul, ha_val]
  have hsub_proj : ((phiZero.interlace Q'.card).extract Finset.univ D').Subgame
      ((phiZero.interlace Q).extract R_phi C) := by
    have h1 : ((phiZero.interlace Q'.card).extract (qProjRows phiZero.rows Q Q' R_phi) D').Subgame
        ((phiZero.interlace Q).extract R_phi C) :=
      (BoolGame.extract_subgame_of_subset (phiZero.interlace Q'.card)
        (R' := qProjRows phiZero.rows Q Q' R_phi) (R := qProjRows phiZero.rows Q Q' R_phi)
        (C' := D') (C := D_Q) Subset.rfl hD'_sub).trans
        (extract_qProj_subgame phiZero R_phi C hQ'_ne)
    exact hS_univ ▸ h1
  -- Relate extract (phiZero.interlace Q) R_phi C to ((phiZero.interlace Q).interlace 1).extract
  have hsub_one : ((phiZero.interlace Q).extract R_phi C).Subgame
      (((phiZero.interlace Q).interlace 1).extract R₁ C₁) := by
    have hcardR : R_phi.card = R₁.card := card_map _
    have hcardC : C.card = C₁.card := card_map _
    refine ⟨(finCongr hcardR).toEmbedding, (finCongr hcardC).toEmbedding, fun i j ↦ ?_⟩
    change (phiZero.interlace Q).val (R_phi.orderEmbOfFin rfl i) (C.orderEmbOfFin rfl j) =
      ((phiZero.interlace Q).interlace 1).val (R₁.orderEmbOfFin rfl (finCongr hcardR i))
        (C₁.orderEmbOfFin rfl (finCongr hcardC j))
    have hR_emb : R_phi.orderEmbOfFin rfl i =
        eRtot (R₁.orderEmbOfFin rfl (finCongr hcardR i)) :=
      orderEmbOfFin_map_finCongr hrtot R₁ i
    have hC_emb : C.orderEmbOfFin rfl j = eC (C₁.orderEmbOfFin rfl (finCongr hcardC j)) :=
      orderEmbOfFin_map_finCongr hc1 C₁ j
    rw [hR_emb, hC_emb]
    have hm1 : 0 < (phiZero.interlace Q).rows := by simp [phiZero_rows]; omega
    have hn1 : 0 < (phiZero.interlace Q).cols := by simp [phiZero_cols]
    have hval := BoolGame.interlace_val hm1 hn1 1
      (R₁.orderEmbOfFin rfl (finCongr hcardR i)) (C₁.orderEmbOfFin rfl (finCongr hcardC j))
    rw [hval]
    have hi_lt : (R₁.orderEmbOfFin rfl (finCongr hcardR i)).val < (phiZero.interlace Q).rows := by
      simpa [Nat.mul_one] using (R₁.orderEmbOfFin rfl (finCongr hcardR i)).isLt
    have hj_lt : (C₁.orderEmbOfFin rfl (finCongr hcardC j)).val < (phiZero.interlace Q).cols := by
      simpa [pow_one] using (C₁.orderEmbOfFin rfl (finCongr hcardC j)).isLt
    have hdiv : (R₁.orderEmbOfFin rfl (finCongr hcardR i)).val / (phiZero.interlace Q).rows = 0 :=
      Nat.div_eq_of_lt hi_lt
    simp only [hdiv, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt]
    rfl
  -- Cast Q'.card = q
  let eRq : Fin (phiZero.rows * Q'.card) ≃ Fin (phiZero.rows * q) := finCongr (by rw [hQ'_card])
  let eCq : Fin (phiZero.cols ^ Q'.card) ≃ Fin (phiZero.cols ^ q) := finCongr (by rw [hQ'_card])
  have huniv_map : (Finset.univ : Finset (Fin (phiZero.rows * Q'.card))).map eRq.toEmbedding =
      Finset.univ := by
    ext a
    simp only [mem_map, mem_univ, true_and, iff_true]
    exact ⟨eRq.symm a, by simp⟩
  refine ⟨(phiZero.interlace q).extract Finset.univ (D'.map eCq.toEmbedding),
    ⟨Finset.univ, D'.map eCq.toEmbedding, ?_, ?_, rfl⟩, ?_⟩
  · intro γ
    rw [univ_inter, card_rowBlock]
    have hceil1 : ⌈(phiZero.rows : ℝ) * x⌉₊ = 1 := by
      have : (phiZero.rows : ℝ) * x = x := by rw [phiZero_rows]; simp
      rw [this]
      exact le_antisymm (Nat.ceil_le.mpr (by simpa using hx1))
        (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne')
    rw [hceil1]
    rfl
  · rw [card_map, hD'_card]
  · have hsub_cast : ((phiZero.interlace q).extract Finset.univ (D'.map eCq.toEmbedding)).Subgame
        ((phiZero.interlace Q'.card).extract Finset.univ D') :=
      huniv_map ▸ extract_interlace_congr phiZero hQ'_card Finset.univ D'
    exact (hsub_cast.trans hsub_proj).trans hsub_one

/-- Shared bounds and logarithm for the canonical density `x₀ = 2^{-(k + a)}`. -/
private theorem canonical_x0_bounds :
    0 < (2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ)) ∧
    (2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ)) ≤ 1 ∧
    Real.logb 2 ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))) = -((paramK + paramA : ℕ) : ℝ) := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_, Real.logb_rpow (by norm_num) (by norm_num)⟩
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by rw [paramK_eq, paramA_eq]; norm_num)

/-- Lemma `lem:phi-one-weak-side-condition` (`main.tex:3697-3735`):
`D(φ₁[1, 2^{-k-a}, 2^{-3}]) ≥ 1`. -/
theorem phiSeq_one_weak_side :
    1 ≤ bracketComplexity (phiSeq 1) 1
      ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))) ((2 : ℝ) ^ (-3 : ℝ)) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  set x0 : ℝ := (2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))
  obtain ⟨hx0_pos, hx0_le1, hlog_x0⟩ := canonical_x0_bounds
  have htr : bracketComplexity (phiSeq 1) 1 x0 ((2 : ℝ) ^ (-3 : ℝ)) =
      bracketComplexity (phiZero.interlace paramQ) 1 ((2 : ℝ) ^ (-3 : ℝ)) x0 := by
    simpa only [phiSeq, altGame_succ, altGame_zero, BoolGame.transpose_transpose] using
      bracketComplexity_transpose (phiSeq 1) (x := x0) (y := (2 : ℝ) ^ (-3 : ℝ)) hx0_pos hx0_le1
        (Real.rpow_pos_of_pos h2pos _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
  rw [htr]
  set q : ℕ := ⌊(paramQ : ℝ) * (2 : ℝ) ^ (-3 : ℝ)⌋₊
  have hq_gt : (2 : ℝ) ^ (paramK - 4 : ℕ) < (q : ℝ) := by
    have hval : (paramQ : ℝ) * (2 : ℝ) ^ (-3 : ℝ) =
        (255 : ℝ) / 128 * (2 : ℝ) ^ (paramK - 4 : ℕ) := by
      rw [paramQ_cast]
      have hpow : (2 : ℝ) ^ paramK = (2 : ℝ) ^ (paramK - 4 : ℕ) * (2 : ℝ) ^ (4 : ℕ) := by
        rw [← pow_add, Nat.sub_add_cancel (by rw [paramK_eq]; omega)]
      have hneg : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
        rw [Real.rpow_neg (by norm_num)]; norm_num
      rw [hpow, hneg]; norm_num; ring
    have hfl : (255 : ℝ) / 128 * (2 : ℝ) ^ (paramK - 4 : ℕ) < (q : ℝ) + 1 := by
      rw [← hval]
      exact Nat.lt_floor_add_one _
    have h2ge : (1024 : ℝ) ≤ (2 : ℝ) ^ (paramK - 4 : ℕ) := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by rw [paramK_eq]; omega)
    linarith
  have hq_ge1 : 1 ≤ q := by
    have : (1 : ℝ) < (q : ℝ) := lt_of_le_of_lt (one_le_pow₀ (by norm_num)) hq_gt
    exact_mod_cast this.le
  have hxa_le1 : (2 : ℝ) ^ (-(paramA : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by rw [paramA_eq]; norm_num)
  have hseed := phiZero_seed_lower_bound (Q := paramQ) (x := (2 : ℝ) ^ (-(paramA : ℝ)))
    paramQ_pos (Real.rpow_pos_of_pos h2pos _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
    (Real.rpow_pos_of_pos h2pos _) hxa_le1 hx0_pos hx0_le1 hq_ge1
  have harg_gt : 2 < (q : ℝ) + Real.logb 2 x0 := by
    rw [hlog_x0]
    have h2ge : (16384 : ℝ) ≤ (2 : ℝ) ^ (paramK - 4 : ℕ) := by
      rw [show (16384 : ℝ) = (2 : ℝ) ^ (14 : ℕ) by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by rw [paramK_eq]; omega)
    have hka : ((paramK + paramA : ℕ) : ℝ) = 10010 := by rw [paramK_eq, paramA_eq]; norm_num
    rw [hka]
    linarith
  have hrank := phiZero_bracket_lower_bound (p := q) (x := (2 : ℝ) ^ (-(paramA : ℝ)))
    (Real.rpow_pos_of_pos h2pos _) hxa_le1 hx0_pos hx0_le1 (by linarith)
  have hceil1 : 1 ≤ ⌈Real.logb 2 ((q : ℝ) + Real.logb 2 x0)⌉₊ := by
    have hlog1 : 1 < Real.logb 2 ((q : ℝ) + Real.logb 2 x0) := by
      have h := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) harg_gt
      rwa [Real.logb_self_eq_one (by norm_num)] at h
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  exact (hceil1.trans hrank).trans hseed

/-- Lemma `lem:phi-weak-side-propagates` (`main.tex:3737-3786`):
for `i ≥ 0`, `D(φ_i[1, 2^{-k-a}, 2^{-3}]) ≥ 1` implies `D(φ_{i+1}[1, 2^{-k-a}, 2^{-3}]) ≥ 1`. -/
theorem phiSeq_weak_side_step {i : ℕ}
    (hside : 1 ≤ bracketComplexity (phiSeq i) 1
      ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))) ((2 : ℝ) ^ (-3 : ℝ))) :
    1 ≤ bracketComplexity (phiSeq (i + 1)) 1
      ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))) ((2 : ℝ) ^ (-3 : ℝ)) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  set x0 : ℝ := (2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))
  obtain ⟨hx0_pos, hx0_le1, -⟩ := canonical_x0_bounds
  have htr : bracketComplexity (phiSeq (i + 1)) 1 x0 ((2 : ℝ) ^ (-3 : ℝ)) =
      bracketComplexity ((phiSeq i).interlace paramQ) 1 ((2 : ℝ) ^ (-3 : ℝ)) x0 := by
    simpa only [phiSeq, altGame_succ, BoolGame.transpose_transpose] using
      bracketComplexity_transpose (phiSeq (i + 1)) (x := x0) (y := (2 : ℝ) ^ (-3 : ℝ))
        hx0_pos hx0_le1 (Real.rpow_pos_of_pos h2pos _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
  rw [htr]
  set α : ℝ := (2 : ℝ) ^ ((paramA : ℝ) - 3)
  set xa : ℝ := (2 : ℝ) ^ (-(paramA : ℝ))
  have hα_gt1 : 1 < α := by
    dsimp [α, paramA]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 10 - 3)
  have hxa_pos : 0 < xa := Real.rpow_pos_of_pos h2pos _
  have hxa_lt1 : xa < 1 := by
    dsimp [xa, paramA]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hα_xa : α * xa = (2 : ℝ) ^ (-3 : ℝ) := by
    dsimp [α, xa]; rw [← Real.rpow_add h2pos]; congr 1; ring
  set P : ℕ := ⌊(paramQ : ℝ) * (α - 1) * xa / (1 - xa)⌋₊
  have hP_gt : (2 : ℝ) ^ (paramK - 4 : ℕ) < (P : ℝ) := by
    have hcoeff : (α - 1) * xa / (1 - xa) = (127 : ℝ) / 1023 := by
      dsimp [α, xa, paramA]
      rw [show (10 : ℝ) - 3 = (7 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
      norm_num
    have hval : (paramQ : ℝ) * (α - 1) * xa / (1 - xa) =
        (255 : ℝ) / 16 * (127 / 1023) * (2 : ℝ) ^ (paramK - 4 : ℕ) := by
      rw [mul_div_assoc, mul_assoc, ← mul_div_assoc, hcoeff, paramQ_cast]
      have hpow : (2 : ℝ) ^ paramK = (2 : ℝ) ^ (paramK - 4 : ℕ) * (2 : ℝ) ^ (4 : ℕ) := by
        rw [← pow_add, Nat.sub_add_cancel (by rw [paramK_eq]; omega)]
      rw [hpow]; norm_num; ring
    have hfl := Nat.lt_floor_add_one ((paramQ : ℝ) * (α - 1) * xa / (1 - xa))
    have h2ge : (1024 : ℝ) ≤ (2 : ℝ) ^ (paramK - 4 : ℕ) := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by rw [paramK_eq]; omega)
    dsimp [P]
    linarith
  have hP_ge1 : 1 ≤ P := by
    have : (1 : ℝ) < (P : ℝ) := lt_of_le_of_lt (one_le_pow₀ (by norm_num)) hP_gt
    exact_mod_cast this.le
  have hbal := bracketComplexity_balancing (phiSeq i) (p := paramQ) (y := x0)
    hα_gt1 hxa_pos hxa_lt1
    (by rw [hα_xa]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
    hx0_pos hx0_le1 hP_ge1
  rw [hα_xa] at hbal
  have hmp := bracketComplexity_max_projection (phiSeq i) (l := 1) (p := P) le_rfl hP_ge1
    hxa_pos hxa_lt1.le hx0_pos hx0_le1
  have hx0_pow : x0 ^ ((1 : ℝ) / (P : ℝ)) ≥ (2 : ℝ) ^ (-3 : ℝ) := by
    dsimp [x0]
    rw [← Real.rpow_mul h2pos.le]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_ge1
    have h2ge : (16384 : ℝ) ≤ (2 : ℝ) ^ (paramK - 4 : ℕ) := by
      rw [show (16384 : ℝ) = (2 : ℝ) ^ (14 : ℕ) by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by rw [paramK_eq]; omega)
    have hPlarge : ((paramK + paramA : ℕ) : ℝ) ≤ 3 * (P : ℝ) := by
      have hka : ((paramK + paramA : ℕ) : ℝ) = 10010 := by rw [paramK_eq, paramA_eq]; norm_num
      rw [hka]
      linarith
    have hdiv : ((paramK + paramA : ℕ) : ℝ) / (P : ℝ) ≤ 3 := (div_le_iff₀ hPpos).mpr hPlarge
    have hmul : -((paramK + paramA : ℕ) : ℝ) * (1 / (P : ℝ)) =
        -(((paramK + paramA : ℕ) : ℝ) / (P : ℝ)) := by ring
    rw [hmul]
    linarith
  have hx0_le_xa : x0 ≤ xa := by
    dsimp [x0, xa, paramK, paramA]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hmo := bracketComplexity_mono (phiSeq i) le_rfl le_rfl hx0_pos hx0_le_xa hxa_lt1.le
    (Real.rpow_pos_of_pos h2pos _) hx0_pow
    (Real.rpow_le_one hx0_pos.le hx0_le1 (by positivity))
  have h1 : bracketComplexity (phiSeq i) 1 x0 ((2 : ℝ) ^ (-3 : ℝ)) ≤
      bracketComplexity (phiSeq i) 1 xa (x0 ^ ((1 : ℝ) / (P : ℝ))) := hmo
  have h1' : ((1 : ℕ) : ℝ) / (P : ℝ) = (1 : ℝ) / (P : ℝ) := by simp
  rw [h1'] at hmp
  exact hside.trans ((h1.trans hmp).trans hbal)

/-- Lemma `lem:phi-one-lambda` (`main.tex:3788-3850`):
`Λ_{φ₁}(1, 2^{-k-a}, 2^{-3/8}) ≥ k`. -/
theorem phiSeq_one_lambda :
    paramK ≤ lambdaVal (phiSeq 1) 1
      ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))) ((2 : ℝ) ^ (-(3 : ℝ) / 8)) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  set x0 : ℝ := (2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))
  obtain ⟨hx0_pos, hx0_le1, hlog_x0⟩ := canonical_x0_bounds
  have hxa_le1 : (2 : ℝ) ^ (-(paramA : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by rw [paramA_eq]; norm_num)
  -- Unified rung helper for j ∈ {0, 1, 2}
  have hrung : ∀ j : ℕ, j ≤ 2 →
      paramK - j ≤ bracketComplexity (phiSeq 1) 1 x0 ((2 : ℝ) ^ (-(3 : ℝ) / 8 - (j : ℝ))) := by
    intro j hj
    set η : ℝ := (2 : ℝ) ^ (-(3 : ℝ) / 8 - (j : ℝ))
    have hη_pos : 0 < η := Real.rpow_pos_of_pos h2pos _
    have hη_le1 : η ≤ 1 := by
      dsimp [η]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have htr : bracketComplexity (phiSeq 1) 1 x0 η =
        bracketComplexity (phiZero.interlace paramQ) 1 η x0 := by
      simpa only [phiSeq, altGame_succ, altGame_zero, BoolGame.transpose_transpose] using
        bracketComplexity_transpose (phiSeq 1) (x := x0) hx0_pos hx0_le1 hη_pos hη_le1
    rw [htr]
    set q : ℕ := ⌊(paramQ : ℝ) * η⌋₊
    -- Bound Q * η > (3/4) * 2^(k - j)
    have hQη_gt : (3 : ℝ) / 4 * (2 : ℝ) ^ (paramK - j) < (paramQ : ℝ) * η := by
      have hη_split : η = (2 : ℝ) ^ (-(3 : ℝ) / 8) / (2 : ℝ) ^ j := by
        dsimp [η]
        rw [Real.rpow_sub h2pos, Real.rpow_natCast]
      have h2k_split : (2 : ℝ) ^ paramK / (2 : ℝ) ^ j = (2 : ℝ) ^ (paramK - j) := by
        have h : (2 : ℝ) ^ paramK = (2 : ℝ) ^ (paramK - j) * (2 : ℝ) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel (by rw [paramK_eq]; omega)]
        rw [h]; field_simp [pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]
      rw [paramQ_cast, hη_split]
      have hrew : 255 / 256 * (2 : ℝ) ^ paramK * ((2 : ℝ) ^ (-(3 : ℝ) / 8) / (2 : ℝ) ^ j) =
          (255 / 256 * (2 : ℝ) ^ (-(3 : ℝ) / 8)) * (2 : ℝ) ^ (paramK - j) := by
        rw [← h2k_split]; ring
      rw [hrew]
      have hconst : (3 : ℝ) / 4 < 255 / 256 * (2 : ℝ) ^ (-(3 : ℝ) / 8) := by
        linarith [ten_div_thirteen_lt_two_rpow_neg]
      exact mul_lt_mul_of_pos_right hconst (by positivity)
    have hq_arg_gt : (2 : ℝ) ^ (paramK - j - 1) < (q : ℝ) + Real.logb 2 x0 := by
      rw [hlog_x0]
      have hfl := Nat.lt_floor_add_one ((paramQ : ℝ) * η)
      have hpow_half : (2 : ℝ) ^ (paramK - j) = 2 * (2 : ℝ) ^ (paramK - j - 1) := by
        conv_lhs => rw [show paramK - j = (paramK - j - 1) + 1 by rw [paramK_eq]; omega, pow_succ']
      have h2ge : (32768 : ℝ) ≤ (2 : ℝ) ^ (paramK - j - 1) := by
        rw [show (32768 : ℝ) = (2 : ℝ) ^ (15 : ℕ) by norm_num]
        exact pow_le_pow_right₀ (by norm_num) (by rw [paramK_eq]; omega)
      have hka : ((paramK + paramA : ℕ) : ℝ) = 10010 := by rw [paramK_eq, paramA_eq]; norm_num
      rw [hka]
      dsimp [q]
      linarith
    have hq_ge1 : 1 ≤ q := by
      have h1 : (1 : ℝ) < (q : ℝ) := by
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (paramK - j - 1) := by positivity
        have hka : ((paramK + paramA : ℕ) : ℝ) = 10010 := by rw [paramK_eq, paramA_eq]; norm_num
        rw [hlog_x0, hka] at hq_arg_gt
        linarith
      exact_mod_cast h1.le
    have hseed := phiZero_seed_lower_bound (Q := paramQ) (x := (2 : ℝ) ^ (-(paramA : ℝ)))
      paramQ_pos hη_pos hη_le1 (Real.rpow_pos_of_pos h2pos _) hxa_le1 hx0_pos hx0_le1 hq_ge1
    have hrank := phiZero_bracket_lower_bound (p := q) (x := (2 : ℝ) ^ (-(paramA : ℝ)))
      (Real.rpow_pos_of_pos h2pos _) hxa_le1 hx0_pos hx0_le1
      (lt_trans (by positivity) hq_arg_gt)
    have hceil_ge : paramK - j ≤ ⌈Real.logb 2 ((q : ℝ) + Real.logb 2 x0)⌉₊ := by
      have hlog_gt : ((paramK - j - 1 : ℕ) : ℝ) < Real.logb 2 ((q : ℝ) + Real.logb 2 x0) := by
        have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hq_arg_gt
        simpa [Real.logb_pow] using h
      have hlt_nat : paramK - j - 1 < ⌈Real.logb 2 ((q : ℝ) + Real.logb 2 x0)⌉₊ := by
        exact_mod_cast (lt_of_lt_of_le hlog_gt (Nat.le_ceil _))
      dsimp [paramK] at hlt_nat ⊢
      omega
    exact (hceil_ge.trans hrank).trans hseed
  rw [le_lambdaVal_iff]
  have h0 := hrung 0 (by omega)
  have h1 := hrung 1 (by omega)
  have h2 := hrung 2 (by omega)
  have heq0 : (2 : ℝ) ^ (-(3 : ℝ) / 8 - ((0 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(3 : ℝ) / 8) := by simp
  have heq1 : (2 : ℝ) ^ (-(3 : ℝ) / 8 - ((1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(3 : ℝ) / 8) / 2 := by
    rw [Nat.cast_one, Real.rpow_sub h2pos, Real.rpow_one]
  have heq2 : (2 : ℝ) ^ (-(3 : ℝ) / 8 - ((2 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(3 : ℝ) / 8) / 4 := by
    rw [Nat.cast_ofNat, Real.rpow_sub h2pos]; norm_num
  rw [heq0] at h0; rw [heq1] at h1; rw [heq2] at h2
  dsimp [paramK] at h0 h1 h2 ⊢
  omega

/-- Corollary `cor:phi-bundled` (`main.tex:3852-3886`):
for `k = 10000`, `a = 10`, and any `i ≥ 1`, both the weak side condition and the three-rung lower
bound `Λ_{φ_i}(1, 2^{-k-a}, 2^{-3/8}) ≥ k * i` hold. -/
theorem phiSeq_bundled_lower_bound {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ bracketComplexity (phiSeq i) 1
      ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))) ((2 : ℝ) ^ (-3 : ℝ)) ∧
    paramK * i ≤ lambdaVal (phiSeq i) 1
      ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))) ((2 : ℝ) ^ (-(3 : ℝ) / 8)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simpa using And.intro phiSeq_one_weak_side phiSeq_one_lambda
    · rcases ih hipos with ⟨hside, hlam⟩
      refine ⟨phiSeq_weak_side_step hside, ?_⟩
      have hstep := (phiSeq_growth_step hside).2
      calc paramK * (i + 1) = paramK + paramK * i := by ring
        _ ≤ paramK + lambdaVal (phiSeq i) 1 ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ)))
              ((2 : ℝ) ^ (-(3 : ℝ) / 8)) := Nat.add_le_add_left hlam _
        _ ≤ _ := hstep

/-- Corollary `cor:lower-bound-phi` (`main.tex:3888-3916`):
for `k = 10000`, `a = 10`, and any `i ≥ 1`, we have `D(φ_i) ≥ k * i`. -/
theorem phiSeq_commComplexity_lower_bound {i : ℕ} (hi : 1 ≤ i) :
    paramK * i ≤ (phiSeq i).commComplexity := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlam := (phiSeq_bundled_lower_bound hi).2
  have h1 : lambdaVal (phiSeq i) 1
      ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))) ((2 : ℝ) ^ (-(3 : ℝ) / 8)) ≤
      bracketComplexity (phiSeq i) 1
      ((2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ))) ((2 : ℝ) ^ (-(3 : ℝ) / 8)) :=
    lambdaVal_le_zero _ _ _ _
  have hmo := bracketComplexity_mono (phiSeq i) (x' := (2 : ℝ) ^ (-((paramK + paramA : ℕ) : ℝ)))
    (y' := (2 : ℝ) ^ (-(3 : ℝ) / 8)) le_rfl le_rfl
    (Real.rpow_pos_of_pos h2pos _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by rw [paramK_eq, paramA_eq]; norm_num))
    le_rfl
    (Real.rpow_pos_of_pos h2pos _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
    le_rfl
  rw [bracketComplexity_one_one_one] at hmo
  exact (hlam.trans h1).trans hmo

end Papers.arxiv_2411_19003
