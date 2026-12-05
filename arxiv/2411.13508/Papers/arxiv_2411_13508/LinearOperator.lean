module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan P. Creedon, "Existence of All Wilton
   Ripples of the Kawahara Equation", arXiv:2411.13508 (arXiv:2411.13508v2),
   https://arxiv.org/abs/2411.13508, DOI: https://doi.org/10.1007/s00021-026-01014-9. Original
   paper copyright (c) 2026 Ryan P. Creedon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.CircleReal

/-!
# Kawahara Equation: Linear Operator, Fourier Spectrum, Projections, and Pseudoinverse

Linear differential operator $\mathcal{L} = \partial_x^2 + \beta \partial_x^4$, shifted linear
operator $c_0 + \mathcal{L}$ at resonant $1 : K$ Wilton-ripple parameters, spectral symbol,
self-adjointness, spectral projections $\mathcal{P}$ and $\mathcal{Q}$, bounded pseudoinverse
$(c_0 + \mathcal{L})^+$, and kernel/range characterizations on real even periodic Sobolev spaces.
All results are proved under standard Lean axioms.

## Main declarations

- **Parameters and linear operator**: `Papers.arxiv_2411_13508.betaParam`,
  `Papers.arxiv_2411_13508.baseSpeed`, `Papers.arxiv_2411_13508.kawaharaLin`,
  `Papers.arxiv_2411_13508.shiftedLin`, `Papers.arxiv_2411_13508.shiftedLinSymbol`,
  `Papers.arxiv_2411_13508.shiftedLinSymbol_eq_zero_iff`,
  `Papers.arxiv_2411_13508.shiftedLinSymbol_neg`,
  `Papers.arxiv_2411_13508.shiftedLinSymbol_pos_of_gt`,
  `Papers.arxiv_2411_13508.shiftedLinSymbol_zero_pos`,
  `Papers.arxiv_2411_13508.inner_shiftedLin_symm`,
  `Papers.arxiv_2411_13508.integral_shiftedLin_symm`.
- **Projections, pseudoinverse, kernel, and range**: `Papers.arxiv_2411_13508.projP`,
  `Papers.arxiv_2411_13508.projQ`, `Papers.arxiv_2411_13508.shiftedLinPseudoInv`,
  `Papers.arxiv_2411_13508.shiftedLin_comp_shiftedLinPseudoInv`,
  `Papers.arxiv_2411_13508.shiftedLinPseudoInv_comp_shiftedLin`,
  `Papers.arxiv_2411_13508.ker_shiftedLin`,
  `Papers.arxiv_2411_13508.mem_ker_shiftedLin_iff`,
  `Papers.arxiv_2411_13508.finrank_ker_shiftedLin`,
  `Papers.arxiv_2411_13508.range_shiftedLin`,
  `Papers.arxiv_2411_13508.mem_range_shiftedLin_iff`,
  `Papers.arxiv_2411_13508.isClosed_range_shiftedLin`.

## Source correspondence

In `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`,
Section 2.1):
- `\label{lin_stokes}`: `Papers.arxiv_2411_13508.betaParam`,
  `Papers.arxiv_2411_13508.baseSpeed`, `Papers.arxiv_2411_13508.shiftedLinSymbol`,
  `Papers.arxiv_2411_13508.shiftedLin_cosMode`, `Papers.arxiv_2411_13508.ker_shiftedLin`.
- `\label{H4}`--`\label{opEqn}`, `\label{innerProd}`: `AddCircle.EvenCircleSobolev`,
  `Papers.arxiv_2411_13508.kawaharaLin`, `Papers.arxiv_2411_13508.inner_shiftedLin_symm`,
  `Papers.arxiv_2411_13508.integral_shiftedLin_symm`.
- `\label{Aeqn}`--`\label{Beqn}`: `Papers.arxiv_2411_13508.projP`,
  `Papers.arxiv_2411_13508.projQ`, `Papers.arxiv_2411_13508.shiftedLinPseudoInv`,
  `Papers.arxiv_2411_13508.range_shiftedLin`.

## Formalization Notes

None affecting the formalized statements; minor typographical slips in the motivating prose
(`\sigma(\sigma^2)_x` for `\sigma(u^2)_x` in `\eqref{kEqn_trav}`, `k` for `\kappa` in the
rescaling formulas above `\eqref{kEqn_final}`, and `\mathcal{L}_0` for `\mathcal{L}` in
Section 2.1) are normalized directly.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open TauCeti (CircleSobolev)
open AddCircle (EvenCircleSobolev)
open scoped ContDiff InnerProductSpace Real Nat

namespace Papers.arxiv_2411_13508

local instance instFactTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local instance instFactHalfLtFour : Fact ((1 / 2 : ℝ) < 4) := ⟨by norm_num⟩

/-! ### 1. Parameters, Linear Operator, Spectrum, and Self-Adjointness -/

section LinearOperator

/-- The resonant Bond-number proxy $\beta = 1 / (1 + K^2)$. -/
@[expose] def betaParam (K : ℕ) : ℝ := 1 / (1 + (K : ℝ) ^ 2)

/-- Definitional unfolding of `betaParam`. -/
theorem betaParam_def (K : ℕ) : betaParam K = 1 / (1 + (K : ℝ) ^ 2) := rfl

/-- Positivity of `betaParam K` for every `K : ℕ`. -/
theorem betaParam_pos (K : ℕ) : 0 < betaParam K := by rw [betaParam_def]; positivity

/-- Nonvanishing of `betaParam K` for every `K : ℕ`. -/
theorem betaParam_ne_zero (K : ℕ) : betaParam K ≠ 0 := (betaParam_pos K).ne'

/-- Upper bound `betaParam K < 1` when `1 ≤ K`. -/
theorem betaParam_lt_one {K : ℕ} (hK : 1 ≤ K) : betaParam K < 1 := by
  rw [betaParam_def, div_lt_one (by positivity)]
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  nlinarith

/-- Base traveling-wave speed $c_0 = 1 - \beta = K^2 / (1 + K^2)$. -/
@[expose] def baseSpeed (K : ℕ) : ℝ := 1 - betaParam K

/-- Definitional unfolding of `baseSpeed`. -/
theorem baseSpeed_def (K : ℕ) : baseSpeed K = 1 - betaParam K := rfl

/-- Rational expression `baseSpeed K = K^2 / (1 + K^2)`. -/
theorem baseSpeed_eq (K : ℕ) : baseSpeed K = (K : ℝ) ^ 2 / (1 + (K : ℝ) ^ 2) := by
  rw [baseSpeed_def, betaParam_def]
  have hden : (1 + (K : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp; ring

/-- Positivity of `baseSpeed K` when `1 ≤ K`. -/
theorem baseSpeed_pos {K : ℕ} (hK : 1 ≤ K) : 0 < baseSpeed K := by
  rw [baseSpeed_def]; linarith [betaParam_lt_one hK]

/-- The linear differential operator $\mathcal{L} = \partial_x^2 + \beta \partial_x^4$ from
$H^4_{\mathrm{even}}$ to $L^2_{\mathrm{even}}$. -/
@[expose] def kawaharaLin (K : ℕ) : EvenCircleSobolev 4 →L[ℝ] EvenCircleSobolev 0 :=
  EvenCircleSobolev.secondDeriv (2 * π) (by norm_num) +
    betaParam K • EvenCircleSobolev.fourthDeriv (2 * π) (by norm_num)

/-- Definitional unfolding of `kawaharaLin`. -/
theorem kawaharaLin_def (K : ℕ) :
    kawaharaLin K = EvenCircleSobolev.secondDeriv (2 * π) (by norm_num) +
      betaParam K • EvenCircleSobolev.fourthDeriv (2 * π) (by norm_num) := rfl

theorem kawaharaLin_apply (K : ℕ) (u : EvenCircleSobolev 4) :
    kawaharaLin K u = EvenCircleSobolev.secondDeriv (2 * π) (by norm_num) u +
      betaParam K • EvenCircleSobolev.fourthDeriv (2 * π) (by norm_num) u := rfl

private lemma two_pi_mul_div_two_pi (r : ℝ) : 2 * π * r / (2 * π) = r := by
  have hpi : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  field_simp

@[simp] theorem realCoeff_kawaharaLin (K : ℕ) (u : EvenCircleSobolev 4) (n : ℤ) :
    (kawaharaLin K u).realCoeff n =
      (-(n : ℝ) ^ 2 + betaParam K * (n : ℝ) ^ 4) * u.realCoeff n := by
  simp only [kawaharaLin_apply, EvenCircleSobolev.realCoeff_add, EvenCircleSobolev.realCoeff_smul,
    EvenCircleSobolev.realCoeff_secondDeriv, EvenCircleSobolev.realCoeff_fourthDeriv,
    two_pi_mul_div_two_pi]
  ring

@[simp] theorem cosCoeffCLM_kawaharaLin (K : ℕ) (u : EvenCircleSobolev 4) (k : ℕ) :
    EvenCircleSobolev.cosCoeffCLM 0 k (kawaharaLin K u) =
      (-(k : ℝ) ^ 2 + betaParam K * (k : ℝ) ^ 4) * EvenCircleSobolev.cosCoeffCLM 4 k u := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [EvenCircleSobolev.cosCoeffCLM_of_pos, Nat.pos_of_ne_zero hk]; ring

@[simp] theorem kawaharaLin_cosMode (K k : ℕ) :
    kawaharaLin K (EvenCircleSobolev.cosMode 4 k) =
      (-(k : ℝ) ^ 2 + betaParam K * (k : ℝ) ^ 4) • EvenCircleSobolev.cosMode 0 k := by
  simp [kawaharaLin_apply, add_smul, smul_smul]

/-- The shifted linear operator $c_0 + \mathcal{L}$ from $H^4_{\mathrm{even}}$ to
$L^2_{\mathrm{even}}$. -/
@[expose] def shiftedLin (K : ℕ) : EvenCircleSobolev 4 →L[ℝ] EvenCircleSobolev 0 :=
  baseSpeed K • EvenCircleSobolev.inclusion (by norm_num) + kawaharaLin K

/-- Definitional unfolding of `shiftedLin`. -/
theorem shiftedLin_def (K : ℕ) :
    shiftedLin K = baseSpeed K • EvenCircleSobolev.inclusion (by norm_num) + kawaharaLin K := rfl

theorem shiftedLin_apply (K : ℕ) (u : EvenCircleSobolev 4) :
    shiftedLin K u =
      baseSpeed K • EvenCircleSobolev.inclusion (by norm_num) u + kawaharaLin K u := rfl

/-- Fourier symbol $(1 - n^2)(K^2 - n^2)/(1 + K^2)$ of $c_0 + \mathcal{L}$ at frequency `n`. -/
@[expose] def shiftedLinSymbol (K : ℕ) (n : ℤ) : ℝ :=
  (1 - (n : ℝ) ^ 2) * ((K : ℝ) ^ 2 - (n : ℝ) ^ 2) / (1 + (K : ℝ) ^ 2)

/-- Definitional unfolding of `shiftedLinSymbol`. -/
theorem shiftedLinSymbol_def (K : ℕ) (n : ℤ) :
    shiftedLinSymbol K n =
      (1 - (n : ℝ) ^ 2) * ((K : ℝ) ^ 2 - (n : ℝ) ^ 2) / (1 + (K : ℝ) ^ 2) := rfl

private lemma baseSpeed_add_symbol_eq (K : ℕ) (n : ℤ) :
    baseSpeed K + (-(n : ℝ) ^ 2 + betaParam K * (n : ℝ) ^ 4) = shiftedLinSymbol K n := by
  rw [baseSpeed_eq, betaParam_def, shiftedLinSymbol_def]
  have hden : (1 + (K : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp; ring

@[simp] theorem shiftedLinSymbol_neg_arg (K : ℕ) (n : ℤ) :
    shiftedLinSymbol K (-n) = shiftedLinSymbol K n := by
  simp [shiftedLinSymbol_def]

@[simp] theorem shiftedLinSymbol_one (K : ℕ) : shiftedLinSymbol K 1 = 0 := by
  simp [shiftedLinSymbol_def]

@[simp] theorem shiftedLinSymbol_self (K : ℕ) : shiftedLinSymbol K K = 0 := by
  simp [shiftedLinSymbol_def]

/-- Vanishing of `shiftedLinSymbol K` at the cast integer `((1 : ℕ) : ℤ)`. -/
theorem shiftedLinSymbol_natCast_one (K : ℕ) :
    shiftedLinSymbol K ((1 : ℕ) : ℤ) = 0 := by
  simp [shiftedLinSymbol_def]

@[simp] theorem realCoeff_shiftedLin (K : ℕ) (u : EvenCircleSobolev 4) (n : ℤ) :
    (shiftedLin K u).realCoeff n = shiftedLinSymbol K n * u.realCoeff n := by
  simp only [shiftedLin_apply, EvenCircleSobolev.realCoeff_add, EvenCircleSobolev.realCoeff_smul,
    EvenCircleSobolev.realCoeff_inclusion, realCoeff_kawaharaLin, ← baseSpeed_add_symbol_eq]
  ring

@[simp] theorem cosCoeffCLM_shiftedLin (K : ℕ) (u : EvenCircleSobolev 4) (k : ℕ) :
    EvenCircleSobolev.cosCoeffCLM 0 k (shiftedLin K u) =
      shiftedLinSymbol K k * EvenCircleSobolev.cosCoeffCLM 4 k u := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [EvenCircleSobolev.cosCoeffCLM_zero, realCoeff_shiftedLin, Nat.cast_zero]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    rw [EvenCircleSobolev.cosCoeffCLM_of_pos _ hkpos,
      EvenCircleSobolev.cosCoeffCLM_of_pos _ hkpos, realCoeff_shiftedLin]
    ring

/-- Action of `shiftedLin K` on the `k`-th cosine mode `cosMode 4 k`. -/
@[simp] theorem shiftedLin_cosMode (K k : ℕ) :
    shiftedLin K (EvenCircleSobolev.cosMode 4 k) =
      shiftedLinSymbol K k • EvenCircleSobolev.cosMode 0 k := by
  refine EvenCircleSobolev.ext_realCoeff fun n ↦ ?_
  rw [realCoeff_shiftedLin, EvenCircleSobolev.realCoeff_smul]
  simp only [EvenCircleSobolev.realCoeff_cosMode]
  by_cases h1 : n = k <;> by_cases h2 : n = -k <;> simp [h1, h2]

/-- Characterization of vanishing of `shiftedLinSymbol K n` (`n : ℤ`). -/
theorem shiftedLinSymbol_eq_zero_iff (K : ℕ) (n : ℤ) :
    shiftedLinSymbol K n = 0 ↔ n.natAbs = 1 ∨ n.natAbs = K := by
  rw [shiftedLinSymbol_def, div_eq_zero_iff]
  have hden : (1 + (K : ℝ) ^ 2) ≠ 0 := by positivity
  rw [or_iff_left hden, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have h1 : (1 : ℝ) = (n : ℝ) ^ 2 ↔ n.natAbs = 1 := by
    rw [eq_comm, sq_eq_one_iff]
    constructor
    · rintro (h | h)
      · have : n = 1 := by exact_mod_cast h
        simp [this]
      · have : n = -1 := by exact_mod_cast h
        simp [this]
    · intro hn
      rcases Int.natAbs_eq n with h | h
      · left; exact_mod_cast (by omega : n = 1)
      · right; exact_mod_cast (by omega : n = -1)
  have hK : (K : ℝ) ^ 2 = (n : ℝ) ^ 2 ↔ n.natAbs = K := by
    rw [eq_comm, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K),
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, Nat.cast_inj]
  rw [h1, hK]

/-- Nonzero symbol condition away from modes `1` and `K`. -/
theorem shiftedLinSymbol_ne_zero {K : ℕ} {n : ℤ} (hn1 : n.natAbs ≠ 1) (hnK : n.natAbs ≠ K) :
    shiftedLinSymbol K n ≠ 0 := by
  rw [ne_eq, shiftedLinSymbol_eq_zero_iff]; exact not_or.mpr ⟨hn1, hnK⟩

/-- For intermediate frequencies `2 ≤ k < K`, the symbol `shiftedLinSymbol K k` is negative. -/
theorem shiftedLinSymbol_neg {K k : ℕ} (hk2 : 2 ≤ k) (hkK : k < K) :
    shiftedLinSymbol K k < 0 := by
  rw [shiftedLinSymbol_def, Int.cast_natCast]
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hK_r : (k : ℝ) < K := by exact_mod_cast hkK
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith)) (by positivity)

/-- For high frequencies `K < k` (`1 ≤ K`), the symbol `shiftedLinSymbol K k` is positive. -/
theorem shiftedLinSymbol_pos_of_gt {K k : ℕ} (hK : 1 ≤ K) (hKk : K < k) :
    0 < shiftedLinSymbol K k := by
  rw [shiftedLinSymbol_def, Int.cast_natCast]
  have hK_r : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hk_r : (K : ℝ) < k := by exact_mod_cast hKk
  exact div_pos (mul_pos_of_neg_of_neg (by nlinarith) (by nlinarith)) (by positivity)

/-- At the zero mode `n = 0` (`1 ≤ K`), the symbol `shiftedLinSymbol K 0` is positive. -/
theorem shiftedLinSymbol_zero_pos {K : ℕ} (hK : 1 ≤ K) : 0 < shiftedLinSymbol K 0 := by
  have hK_r : (0 : ℝ) < K := by exact_mod_cast hK
  rw [shiftedLinSymbol_def]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    one_mul]
  positivity

/-- Self-adjointness of `shiftedLin K` in the `L²` inner product on `EvenCircleSobolev 0`. -/
theorem inner_shiftedLin_symm (K : ℕ) (u v : EvenCircleSobolev 4) :
    ⟪shiftedLin K u, EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) v⟫_ℝ =
      ⟪EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) u, shiftedLin K v⟫_ℝ := by
  have h1 := EvenCircleSobolev.hasSum_inner (shiftedLin K u)
    (EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) v)
  have h2 := EvenCircleSobolev.hasSum_inner
    (EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) u) (shiftedLin K v)
  have heq : (fun n : ℤ ↦ CircleSobolev.weight (2 * (0 : ℝ)) n *
        ((shiftedLin K u).realCoeff n *
          (EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) v).realCoeff n)) =
      fun n : ℤ ↦ CircleSobolev.weight (2 * (0 : ℝ)) n *
        ((EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) u).realCoeff n *
          (shiftedLin K v).realCoeff n) := by
    ext n; simp only [mul_zero, CircleSobolev.weight_zero_left, one_mul, realCoeff_shiftedLin,
      EvenCircleSobolev.realCoeff_inclusion]; ring
  rw [heq] at h1
  exact h1.unique h2

/-- Self-adjointness of `shiftedLin K` written as a classical `[-π, π]` integral for `H^s`
functions with `s > 9 / 2`. -/
theorem integral_shiftedLin_symm (K : ℕ) {s : ℝ} (hs : 9 / 2 < s) (u v : EvenCircleSobolev s) :
    ∫ x in (-π)..π,
        (baseSpeed K * EvenCircleSobolev.toRealContinuousMap (2 * π) (by linarith) u x +
          iteratedDeriv 2
            (fun y : ℝ ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by linarith) u y) x +
          betaParam K * iteratedDeriv 4
            (fun y : ℝ ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by linarith) u y) x) *
          EvenCircleSobolev.toRealContinuousMap (2 * π) (by linarith) v x =
      ∫ x in (-π)..π,
        EvenCircleSobolev.toRealContinuousMap (2 * π) (by linarith) u x *
          (baseSpeed K * EvenCircleSobolev.toRealContinuousMap (2 * π) (by linarith) v x +
            iteratedDeriv 2
              (fun y : ℝ ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by linarith) v y) x +
            betaParam K * iteratedDeriv 4
              (fun y : ℝ ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by linarith) v y) x) := by
  have hs' : 1 / 2 < s - 4 := by linarith
  let L (w : EvenCircleSobolev s) : EvenCircleSobolev (s - 4) :=
    baseSpeed K • EvenCircleSobolev.inclusion (by linarith) w +
      EvenCircleSobolev.secondDeriv (2 * π) (by linarith) w +
      betaParam K • EvenCircleSobolev.fourthDeriv (2 * π) (by linarith) w
  have hLw_rep (w : EvenCircleSobolev s) (x : ℝ) :
      EvenCircleSobolev.toRealContinuousMap (2 * π) hs' (L w) x =
        baseSpeed K * EvenCircleSobolev.toRealContinuousMap (2 * π) (by linarith) w x +
          iteratedDeriv 2
            (fun y : ℝ ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by linarith) w y) x +
          betaParam K * iteratedDeriv 4
            (fun y : ℝ ↦ EvenCircleSobolev.toRealContinuousMap (2 * π) (by linarith) w y) x := by
    simp only [L, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      EvenCircleSobolev.toRealContinuousMap_inclusion,
      EvenCircleSobolev.iteratedDeriv_two_toRealContinuousMap (2 * π) hs' (by linarith),
      EvenCircleSobolev.iteratedDeriv_four_toRealContinuousMap (2 * π) hs' (by linarith)]
  have hinc (w : EvenCircleSobolev s) :
      EvenCircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s - 4) (L w) =
        shiftedLin K (EvenCircleSobolev.inclusion (by linarith : (4 : ℝ) ≤ s) w) := by
    refine EvenCircleSobolev.ext_realCoeff fun n ↦ ?_
    simp only [L, shiftedLin_apply, kawaharaLin_apply, EvenCircleSobolev.realCoeff_inclusion,
      EvenCircleSobolev.realCoeff_add, EvenCircleSobolev.realCoeff_smul,
      EvenCircleSobolev.realCoeff_secondDeriv, EvenCircleSobolev.realCoeff_fourthDeriv]
    ring
  have hL_symm := inner_shiftedLin_symm K
    (EvenCircleSobolev.inclusion (by linarith : (4 : ℝ) ≤ s) u)
    (EvenCircleSobolev.inclusion (by linarith : (4 : ℝ) ≤ s) v)
  simp only [EvenCircleSobolev.inclusion_inclusion, ← hinc] at hL_symm
  have hlhs := EvenCircleSobolev.inner_inclusion_eq_integral hs' (L u)
    (EvenCircleSobolev.inclusion (by linarith : s - 4 ≤ s) v)
  have hrhs := EvenCircleSobolev.inner_inclusion_eq_integral hs'
    (EvenCircleSobolev.inclusion (by linarith : s - 4 ≤ s) u) (L v)
  simp only [EvenCircleSobolev.inclusion_inclusion] at hlhs hrhs
  have hint := (hlhs.symm.trans (congrArg (2 * π * ·) hL_symm)).trans hrhs
  simp only [EvenCircleSobolev.toRealContinuousMap_inclusion] at hint
  refine (intervalIntegral.integral_congr fun x _ ↦ ?_).symm.trans
    (hint.trans (intervalIntegral.integral_congr fun x _ ↦ ?_))
  · simp only [hLw_rep u x]
  · simp only [hLw_rep v x]

end LinearOperator

/-! ### 2. Projections, Pseudoinverse, Kernel, and Range -/

section ProjectionsAndPseudoInv

/-- Projection $\mathcal{P}$ onto the two-mode subspace spanned by $\cos(x)$ and $\cos(Kx)$. -/
@[expose] def projP (s : ℝ) (K : ℕ) : EvenCircleSobolev s →L[ℝ] EvenCircleSobolev s :=
  (EvenCircleSobolev.cosCoeffCLM s 1).smulRight (EvenCircleSobolev.cosMode s 1) +
    (EvenCircleSobolev.cosCoeffCLM s K).smulRight (EvenCircleSobolev.cosMode s K)

/-- Complementary projection $\mathcal{Q} = I - \mathcal{P}$ orthogonal to modes `1` and `K`. -/
@[expose] def projQ (s : ℝ) (K : ℕ) : EvenCircleSobolev s →L[ℝ] EvenCircleSobolev s :=
  ContinuousLinearMap.id ℝ _ - projP s K

/-- Definitional unfolding of `projP`. -/
theorem projP_def (s : ℝ) (K : ℕ) :
    projP s K = (EvenCircleSobolev.cosCoeffCLM s 1).smulRight (EvenCircleSobolev.cosMode s 1) +
      (EvenCircleSobolev.cosCoeffCLM s K).smulRight (EvenCircleSobolev.cosMode s K) := rfl

/-- Definitional unfolding of `projQ`. -/
theorem projQ_def (s : ℝ) (K : ℕ) :
    projQ s K = ContinuousLinearMap.id ℝ (EvenCircleSobolev s) - projP s K := rfl

theorem projP_apply (s : ℝ) (K : ℕ) (a : EvenCircleSobolev s) :
    projP s K a = EvenCircleSobolev.cosCoeffCLM s 1 a • EvenCircleSobolev.cosMode s 1 +
      EvenCircleSobolev.cosCoeffCLM s K a • EvenCircleSobolev.cosMode s K := rfl

theorem projQ_apply (s : ℝ) (K : ℕ) (a : EvenCircleSobolev s) :
    projQ s K a = a - projP s K a := rfl

/-- Partition of the identity `projP s K a + projQ s K a = a`. -/
theorem projP_add_projQ (s : ℝ) (K : ℕ) (a : EvenCircleSobolev s) :
    projP s K a + projQ s K a = a := by simp [projQ_apply]

@[simp] theorem realCoeff_projP (s : ℝ) (K : ℕ) (a : EvenCircleSobolev s) (n : ℤ) :
    (projP s K a).realCoeff n =
      EvenCircleSobolev.cosCoeffCLM s 1 a * (EvenCircleSobolev.cosMode s 1).realCoeff n +
        EvenCircleSobolev.cosCoeffCLM s K a * (EvenCircleSobolev.cosMode s K).realCoeff n := by
  simp [projP_apply]

@[simp] theorem realCoeff_projQ (s : ℝ) (K : ℕ) (a : EvenCircleSobolev s) (n : ℤ) :
    (projQ s K a).realCoeff n = a.realCoeff n - (projP s K a).realCoeff n := by
  simp [projQ_apply]

@[simp] theorem cosCoeffCLM_projP (s : ℝ) (K j : ℕ) (a : EvenCircleSobolev s) :
    EvenCircleSobolev.cosCoeffCLM s j (projP s K a) =
      (if j = 1 then EvenCircleSobolev.cosCoeffCLM s 1 a else 0) +
        (if j = K then EvenCircleSobolev.cosCoeffCLM s K a else 0) := by
  simp only [projP_apply, map_add, map_smul, smul_eq_mul, EvenCircleSobolev.cosCoeffCLM_cosMode,
    mul_ite, mul_one, mul_zero]

@[simp] theorem cosCoeffCLM_projQ (s : ℝ) (K j : ℕ) (a : EvenCircleSobolev s) :
    EvenCircleSobolev.cosCoeffCLM s j (projQ s K a) =
      EvenCircleSobolev.cosCoeffCLM s j a -
        ((if j = 1 then EvenCircleSobolev.cosCoeffCLM s 1 a else 0) +
          (if j = K then EvenCircleSobolev.cosCoeffCLM s K a else 0)) := by
  simp [projQ_apply]

/-- First cosine coefficient of `projP s K a` for `2 ≤ K`. -/
theorem cosCoeffCLM_projP_one (s : ℝ) {K : ℕ} (hK : 2 ≤ K) (a : EvenCircleSobolev s) :
    EvenCircleSobolev.cosCoeffCLM s 1 (projP s K a) = EvenCircleSobolev.cosCoeffCLM s 1 a := by
  have h1K : (1 : ℕ) ≠ K := by omega
  simp [h1K]

/-- `K`-th cosine coefficient of `projP s K a` for `2 ≤ K`. -/
theorem cosCoeffCLM_projP_K (s : ℝ) {K : ℕ} (hK : 2 ≤ K) (a : EvenCircleSobolev s) :
    EvenCircleSobolev.cosCoeffCLM s K (projP s K a) = EvenCircleSobolev.cosCoeffCLM s K a := by
  have hK1 : K ≠ 1 := by omega
  simp [hK1]

/-- Vanishing of non-resonant cosine coefficients of `projP s K a`. -/
theorem cosCoeffCLM_projP_of_ne (s : ℝ) (K : ℕ) {j : ℕ} (hj1 : j ≠ 1) (hjK : j ≠ K)
    (a : EvenCircleSobolev s) : EvenCircleSobolev.cosCoeffCLM s j (projP s K a) = 0 := by
  simp [hj1, hjK]

/-- Vanishing of the first cosine coefficient of `projQ s K a` for `2 ≤ K`. -/
theorem cosCoeffCLM_projQ_one (s : ℝ) {K : ℕ} (hK : 2 ≤ K) (a : EvenCircleSobolev s) :
    EvenCircleSobolev.cosCoeffCLM s 1 (projQ s K a) = 0 := by
  have h1K : (1 : ℕ) ≠ K := by omega
  simp [h1K]

/-- Vanishing of the `K`-th cosine coefficient of `projQ s K a` for `2 ≤ K`. -/
theorem cosCoeffCLM_projQ_K (s : ℝ) {K : ℕ} (hK : 2 ≤ K) (a : EvenCircleSobolev s) :
    EvenCircleSobolev.cosCoeffCLM s K (projQ s K a) = 0 := by
  have hK1 : K ≠ 1 := by omega
  simp [hK1]

/-- Preservation of non-resonant cosine coefficients under `projQ s K`. -/
theorem cosCoeffCLM_projQ_of_ne (s : ℝ) (K : ℕ) {j : ℕ} (hj1 : j ≠ 1) (hjK : j ≠ K)
    (a : EvenCircleSobolev s) :
    EvenCircleSobolev.cosCoeffCLM s j (projQ s K a) = EvenCircleSobolev.cosCoeffCLM s j a := by
  simp [hj1, hjK]

/-- Fixed-point property `projP s K (cosMode s 1) = cosMode s 1` for `2 ≤ K`. -/
theorem projP_cosMode_one (s : ℝ) {K : ℕ} (hK : 2 ≤ K) :
    projP s K (EvenCircleSobolev.cosMode s 1) = EvenCircleSobolev.cosMode s 1 := by
  have h1K : K ≠ 1 := by omega
  simp [projP_apply, h1K]

/-- Fixed-point property `projP s K (cosMode s K) = cosMode s K` for `2 ≤ K`. -/
theorem projP_cosMode_K (s : ℝ) {K : ℕ} (hK : 2 ≤ K) :
    projP s K (EvenCircleSobolev.cosMode s K) = EvenCircleSobolev.cosMode s K := by
  have hK1 : (1 : ℕ) ≠ K := by omega
  simp [projP_apply, hK1]

/-- Annihilation of `cosMode s j` (`j ≠ 1`, `j ≠ K`) by `projP s K`. -/
theorem projP_cosMode_of_ne (s : ℝ) (K : ℕ) {j : ℕ} (hj1 : j ≠ 1) (hjK : j ≠ K) :
    projP s K (EvenCircleSobolev.cosMode s j) = 0 := by
  simp [projP_apply, hj1.symm, hjK.symm]

/-- Annihilation of `cosMode s 1` by `projQ s K` for `2 ≤ K`. -/
theorem projQ_cosMode_one (s : ℝ) {K : ℕ} (hK : 2 ≤ K) :
    projQ s K (EvenCircleSobolev.cosMode s 1) = 0 := by
  simp [projQ_apply, projP_cosMode_one s hK]

/-- Annihilation of `cosMode s K` by `projQ s K` for `2 ≤ K`. -/
theorem projQ_cosMode_K (s : ℝ) {K : ℕ} (hK : 2 ≤ K) :
    projQ s K (EvenCircleSobolev.cosMode s K) = 0 := by
  simp [projQ_apply, projP_cosMode_K s hK]

/-- Fixed-point property `projQ s K (cosMode s j) = cosMode s j` (`j ≠ 1`, `j ≠ K`). -/
theorem projQ_cosMode_of_ne (s : ℝ) (K : ℕ) {j : ℕ} (hj1 : j ≠ 1) (hjK : j ≠ K) :
    projQ s K (EvenCircleSobolev.cosMode s j) = EvenCircleSobolev.cosMode s j := by
  simp [projQ_apply, projP_cosMode_of_ne s K hj1 hjK]

@[simp] theorem projP_projP (s : ℝ) {K : ℕ} (hK : 2 ≤ K) (a : EvenCircleSobolev s) :
    projP s K (projP s K a) = projP s K a := by
  have h1K : (1 : ℕ) ≠ K := by omega
  conv_lhs => rw [projP_apply]
  simp only [h1K, h1K.symm, cosCoeffCLM_projP, ↓reduceIte, add_zero, zero_add]
  rw [projP_apply]

@[simp] theorem projQ_projP (s : ℝ) {K : ℕ} (hK : 2 ≤ K) (a : EvenCircleSobolev s) :
    projQ s K (projP s K a) = 0 := by
  rw [projQ_apply, projP_projP s hK a, sub_self]

@[simp] theorem projP_projQ (s : ℝ) {K : ℕ} (hK : 2 ≤ K) (a : EvenCircleSobolev s) :
    projP s K (projQ s K a) = 0 := by
  have h1K : (1 : ℕ) ≠ K := by omega
  rw [projP_apply]
  simp [h1K, h1K.symm]

@[simp] theorem projQ_projQ (s : ℝ) {K : ℕ} (hK : 2 ≤ K) (a : EvenCircleSobolev s) :
    projQ s K (projQ s K a) = projQ s K a := by
  rw [projQ_apply, projP_projQ s hK a, sub_zero]

@[simp] theorem projP_inclusion {s t : ℝ} (h : t ≤ s) (K : ℕ) (a : EvenCircleSobolev s) :
    projP t K (EvenCircleSobolev.inclusion h a) = EvenCircleSobolev.inclusion h (projP s K a) := by
  simp [projP_apply]

@[simp] theorem projQ_inclusion {s t : ℝ} (h : t ≤ s) (K : ℕ) (a : EvenCircleSobolev s) :
    projQ t K (EvenCircleSobolev.inclusion h a) = EvenCircleSobolev.inclusion h (projQ s K a) := by
  simp [projQ_apply]

@[simp] theorem projP_shiftedLin (K : ℕ) (u : EvenCircleSobolev 4) :
    projP 0 K (shiftedLin K u) = 0 := by
  rw [projP_apply, cosCoeffCLM_shiftedLin, cosCoeffCLM_shiftedLin, shiftedLinSymbol_natCast_one,
    shiftedLinSymbol_self]
  simp

@[simp] theorem projQ_shiftedLin (K : ℕ) (u : EvenCircleSobolev 4) :
    projQ 0 K (shiftedLin K u) = shiftedLin K u := by simp [projQ_apply]

@[simp] theorem shiftedLin_projQ (K : ℕ) (u : EvenCircleSobolev 4) :
    shiftedLin K (projQ 4 K u) = shiftedLin K u := by
  rw [projQ_apply, map_sub, projP_apply, map_add, map_smul, map_smul, shiftedLin_cosMode,
    shiftedLin_cosMode, shiftedLinSymbol_natCast_one, shiftedLinSymbol_self]
  simp

/-- Reciprocal symbol of $(c_0 + \mathcal{L})^+$ away from kernel modes `1` and `K`. -/
@[expose] def pseudoInvSymbol (K : ℕ) (n : ℤ) : ℝ :=
  if n.natAbs = 1 ∨ n.natAbs = K then 0 else (shiftedLinSymbol K n)⁻¹

/-- Evenness of `pseudoInvSymbol K`. -/
theorem pseudoInvSymbol_even (K : ℕ) (n : ℤ) :
    pseudoInvSymbol K (-n) = pseudoInvSymbol K n := by
  simp [pseudoInvSymbol, Int.natAbs_neg]

/-- Sobolev weight multiplier bound for `pseudoInvSymbol K` when `2 ≤ K`. -/
theorem pseudoInvSymbol_bound {K : ℕ} (hK : 2 ≤ K) (n : ℤ) :
    CircleSobolev.weight 4 n * |pseudoInvSymbol K n| ≤
      (1 + 2 * (K : ℝ)) ^ 4 * (1 + (K : ℝ) ^ 2) * CircleSobolev.weight 0 n := by
  rw [CircleSobolev.weight_zero_left, mul_one]
  set m : ℕ := n.natAbs
  have hK_r : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hC_pos : 0 ≤ (1 + 2 * (K : ℝ)) ^ 4 * (1 + (K : ℝ) ^ 2) := by positivity
  by_cases hker : m = 1 ∨ m = K
  · simp [pseudoInvSymbol, m, hker, hC_pos]
  · have hm1 : m ≠ 1 := fun h ↦ hker (Or.inl h)
    have hmK : m ≠ K := fun h ↦ hker (Or.inr h)
    have hm_abs : |(n : ℝ)| = m := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    have hw4 : CircleSobolev.weight 4 n = (1 + (m : ℝ)) ^ 4 := by
      rw [CircleSobolev.weight_def, hm_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hsym : |shiftedLinSymbol K n| =
        |(1 - (m : ℝ) ^ 2) * ((K : ℝ) ^ 2 - (m : ℝ) ^ 2)| / (1 + (K : ℝ) ^ 2) := by
      rw [shiftedLinSymbol_def, abs_div, abs_of_pos (by positivity : 0 < 1 + (K : ℝ) ^ 2),
        show (n : ℝ) ^ 2 = (m : ℝ) ^ 2 by rw [← sq_abs, hm_abs]]
    have hnum_ge : (1 + (m : ℝ)) ^ 4 ≤
        (1 + 2 * (K : ℝ)) ^ 4 * |(1 - (m : ℝ) ^ 2) * ((K : ℝ) ^ 2 - (m : ℝ) ^ 2)| := by
      rcases eq_or_ne m 0 with hm0 | hm_pos
      · rw [hm0, Nat.cast_zero, add_zero, one_pow, zero_pow two_ne_zero, sub_zero, sub_zero,
          one_mul, abs_of_nonneg (sq_nonneg _)]
        have hK1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
        have hK2 : (1 : ℝ) ≤ (1 + 2 * (K : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
        nlinarith
      · have hm2_r : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
        rcases lt_or_gt_of_ne hmK with hm_lt | hm_gt
        · have h1m : (1 : ℝ) + m ≤ 1 + 2 * K := by
            have : (m : ℝ) ≤ K := by exact_mod_cast hm_lt.le
            linarith
          have hpow : (1 + (m : ℝ)) ^ 4 ≤ (1 + 2 * (K : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) h1m 4
          have hKm_ge : (1 : ℝ) ≤ (K : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
            have : (m : ℝ) + 1 ≤ K := by exact_mod_cast hm_lt
            nlinarith
          have hm1_ge : (1 : ℝ) ≤ (m : ℝ) ^ 2 - 1 := by nlinarith
          have hprod_ge : (1 : ℝ) ≤ |(1 - (m : ℝ) ^ 2) * ((K : ℝ) ^ 2 - (m : ℝ) ^ 2)| := by
            rw [abs_mul, abs_sub_comm 1, abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith)]
            nlinarith
          nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + 2 * (K : ℝ)) 4]
        · have hm3_r : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
          have hmK_ge : (1 : ℝ) ≤ (m : ℝ) - K := by
            have : (K : ℝ) + 1 ≤ m := by exact_mod_cast hm_gt
            linarith
          have hsq1 : (1 + (m : ℝ)) ^ 2 ≤ (1 + 2 * (K : ℝ)) * ((m : ℝ) ^ 2 - (K : ℝ) ^ 2) := by
            have hA : 1 + (m : ℝ) ≤ (1 + 2 * (K : ℝ)) * ((m : ℝ) - K) := by nlinarith
            have hB : 1 + (m : ℝ) ≤ (m : ℝ) + K := by linarith
            calc (1 + (m : ℝ)) ^ 2 = (1 + (m : ℝ)) * (1 + (m : ℝ)) := sq _
              _ ≤ ((1 + 2 * (K : ℝ)) * ((m : ℝ) - K)) * ((m : ℝ) + K) :=
                  mul_le_mul hA hB (by positivity) (by positivity)
              _ = (1 + 2 * (K : ℝ)) * ((m : ℝ) ^ 2 - (K : ℝ) ^ 2) := by ring
          have hsq2 : (1 + (m : ℝ)) ^ 2 ≤ 2 * ((m : ℝ) ^ 2 - 1) := by nlinarith
          have hpos_m1 : 0 ≤ (m : ℝ) ^ 2 - 1 := by nlinarith
          have hpos_mK : 0 ≤ (m : ℝ) ^ 2 - (K : ℝ) ^ 2 := by nlinarith
          have hprod : (1 + (m : ℝ)) ^ 4 ≤
              2 * (1 + 2 * (K : ℝ)) * (((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 - (K : ℝ) ^ 2)) := by
            calc (1 + (m : ℝ)) ^ 4 = (1 + (m : ℝ)) ^ 2 * (1 + (m : ℝ)) ^ 2 := by ring
              _ ≤ (2 * ((m : ℝ) ^ 2 - 1)) *
                    ((1 + 2 * (K : ℝ)) * ((m : ℝ) ^ 2 - (K : ℝ) ^ 2)) :=
                  mul_le_mul hsq2 hsq1 (by positivity) (by positivity)
              _ = 2 * (1 + 2 * (K : ℝ)) * (((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 - (K : ℝ) ^ 2)) :=
                  by ring
          have hC4 : 2 * (1 + 2 * (K : ℝ)) ≤ (1 + 2 * (K : ℝ)) ^ 4 := by
            nlinarith [sq_nonneg (1 + 2 * (K : ℝ))]
          have habs_eq : |(1 - (m : ℝ) ^ 2) * ((K : ℝ) ^ 2 - (m : ℝ) ^ 2)| =
              ((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 - (K : ℝ) ^ 2) := by
            rw [show (1 - (m : ℝ) ^ 2) * ((K : ℝ) ^ 2 - (m : ℝ) ^ 2) =
              ((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 - (K : ℝ) ^ 2) by ring,
              abs_of_nonneg (mul_nonneg hpos_m1 hpos_mK)]
          rw [habs_eq]
          exact hprod.trans (mul_le_mul_of_nonneg_right hC4 (mul_nonneg hpos_m1 hpos_mK))
    have hsym_pos : 0 < |shiftedLinSymbol K n| := abs_pos.mpr (shiftedLinSymbol_ne_zero hm1 hmK)
    rw [hw4, pseudoInvSymbol, ite_eq_right_iff.mpr fun h ↦ absurd h hker, abs_inv, ← div_eq_mul_inv,
      div_le_iff₀ hsym_pos, hsym, mul_div_assoc', le_div_iff₀ (by positivity : 0 < 1 + (K : ℝ) ^ 2)]
    nlinarith [hnum_ge]

/-- Bounded pseudoinverse of $c_0 + \mathcal{L}$ from $L^2_{\mathrm{even}}$ to
$H^4_{\mathrm{even}}$, inverting nonzero symbols away from modes `1` and `K`. -/
@[expose] def shiftedLinPseudoInv (K : ℕ) (hK : 2 ≤ K) :
    EvenCircleSobolev 0 →L[ℝ] EvenCircleSobolev 4 :=
  EvenCircleSobolev.multiplierCLM (pseudoInvSymbol K) (pseudoInvSymbol_even K)
    (C := (1 + 2 * (K : ℝ)) ^ 4 * (1 + (K : ℝ) ^ 2)) (pseudoInvSymbol_bound hK)

/-- Definitional unfolding of `shiftedLinPseudoInv`. -/
theorem shiftedLinPseudoInv_def (K : ℕ) (hK : 2 ≤ K) :
    shiftedLinPseudoInv K hK =
      EvenCircleSobolev.multiplierCLM (pseudoInvSymbol K) (pseudoInvSymbol_even K)
        (C := (1 + 2 * (K : ℝ)) ^ 4 * (1 + (K : ℝ) ^ 2)) (pseudoInvSymbol_bound hK) := rfl

@[simp] theorem realCoeff_shiftedLinPseudoInv (K : ℕ) (hK : 2 ≤ K)
    (f : EvenCircleSobolev 0) (n : ℤ) :
    (shiftedLinPseudoInv K hK f).realCoeff n =
      (if n.natAbs = 1 ∨ n.natAbs = K then 0 else (shiftedLinSymbol K n)⁻¹) * f.realCoeff n := by
  rw [shiftedLinPseudoInv_def, EvenCircleSobolev.realCoeff_multiplierCLM]; rfl

@[simp] theorem cosCoeffCLM_shiftedLinPseudoInv (K : ℕ) (hK : 2 ≤ K)
    (f : EvenCircleSobolev 0) (k : ℕ) :
    EvenCircleSobolev.cosCoeffCLM 4 k (shiftedLinPseudoInv K hK f) =
      (if k = 1 ∨ k = K then 0 else (shiftedLinSymbol K k)⁻¹) *
        EvenCircleSobolev.cosCoeffCLM 0 k f := by
  rw [shiftedLinPseudoInv_def, EvenCircleSobolev.cosCoeffCLM_multiplierCLM]; rfl

@[simp] theorem shiftedLinPseudoInv_cosMode (K : ℕ) (hK : 2 ≤ K) (k : ℕ) :
    shiftedLinPseudoInv K hK (EvenCircleSobolev.cosMode 0 k) =
      if k = 1 ∨ k = K then 0 else (shiftedLinSymbol K k)⁻¹ • EvenCircleSobolev.cosMode 4 k := by
  refine EvenCircleSobolev.ext_realCoeff fun n ↦ ?_
  have hmem : ∀ s : ℝ, (EvenCircleSobolev.cosMode s k).realCoeff n ≠ 0 → n.natAbs = k := by
    intro s hs; simp only [EvenCircleSobolev.realCoeff_cosMode] at hs
    by_cases h1 : n = k <;> by_cases h2 : n = -k <;> simp_all
  split_ifs with h
  · by_cases h0 : (EvenCircleSobolev.cosMode 0 k).realCoeff n = 0
    · simp [h0]
    · simp [hmem 0 h0 ▸ h]
  · simp only [realCoeff_shiftedLinPseudoInv, EvenCircleSobolev.realCoeff_smul]
    by_cases h0 : (EvenCircleSobolev.cosMode 0 k).realCoeff n = 0
    · have h0' : (EvenCircleSobolev.cosMode 4 k).realCoeff n = 0 := by
        simpa only [EvenCircleSobolev.realCoeff_cosMode] using h0
      rw [h0, h0', mul_zero, mul_zero]
    · have hnat : n.natAbs = k := hmem 0 h0
      have hsym : shiftedLinSymbol K n = shiftedLinSymbol K k := by
        rcases Int.natAbs_eq n with hn | hn
        · rw [hn, hnat]
        · rw [show n = -(k : ℤ) by omega, shiftedLinSymbol_neg_arg]
      simp [hnat, h, hsym]

/-- Annihilation of `cosMode 0 1` by `shiftedLinPseudoInv K hK`. -/
theorem shiftedLinPseudoInv_cosMode_one (K : ℕ) (hK : 2 ≤ K) :
    shiftedLinPseudoInv K hK (EvenCircleSobolev.cosMode 0 1) = 0 := by simp

/-- Annihilation of `cosMode 0 K` by `shiftedLinPseudoInv K hK`. -/
theorem shiftedLinPseudoInv_cosMode_K (K : ℕ) (hK : 2 ≤ K) :
    shiftedLinPseudoInv K hK (EvenCircleSobolev.cosMode 0 K) = 0 := by simp

/-- Action of `shiftedLinPseudoInv K hK` on non-resonant cosine modes (`k ≠ 1`, `k ≠ K`). -/
theorem shiftedLinPseudoInv_cosMode_of_ne (K : ℕ) (hK : 2 ≤ K) {k : ℕ}
    (hk1 : k ≠ 1) (hkK : k ≠ K) :
    shiftedLinPseudoInv K hK (EvenCircleSobolev.cosMode 0 k) =
      (shiftedLinSymbol K k)⁻¹ • EvenCircleSobolev.cosMode 4 k := by simp [hk1, hkK]

/-- Right inverse identity $(c_0 + \mathcal{L}) \circ (c_0 + \mathcal{L})^+ = \mathcal{Q}$. -/
theorem shiftedLin_comp_shiftedLinPseudoInv (K : ℕ) (hK : 2 ≤ K) :
    (shiftedLin K).comp (shiftedLinPseudoInv K hK) = projQ 0 K := by
  refine ContinuousLinearMap.ext fun f ↦ EvenCircleSobolev.ext_realCoeff fun n ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, realCoeff_shiftedLin,
    realCoeff_shiftedLinPseudoInv, realCoeff_projQ, realCoeff_projP]
  by_cases hker : n.natAbs = 1 ∨ n.natAbs = K
  · rcases hker with h1 | hK_eq
    · have h1K : (1 : ℤ) ≠ K := by omega
      have h1nK : (1 : ℤ) ≠ -(K : ℤ) := by omega
      have hK0 : K ≠ 0 := by omega
      have hsym : shiftedLinSymbol K n = 0 := (shiftedLinSymbol_eq_zero_iff K n).mpr (Or.inl h1)
      rcases (by omega : n = 1 ∨ n = -1) with rfl | rfl <;>
        · simp [hsym, EvenCircleSobolev.cosCoeffCLM_of_pos, h1K, h1nK]; ring
    · have hK1 : (K : ℤ) ≠ 1 := by omega
      have hKn1 : (K : ℤ) ≠ -1 := by omega
      have hK0 : K ≠ 0 := by omega
      have hsym : shiftedLinSymbol K n = 0 := (shiftedLinSymbol_eq_zero_iff K n).mpr (Or.inr hK_eq)
      rcases (by omega : n = (K : ℤ) ∨ n = -(K : ℤ)) with rfl | rfl <;>
        · simp [hsym, EvenCircleSobolev.cosCoeffCLM_of_pos, show 0 < K by omega, hK1, hKn1, hK0]
          ring
  · have hne : n.natAbs ≠ 1 ∧ n.natAbs ≠ K := not_or.mp hker
    have hsym : shiftedLinSymbol K n ≠ 0 := shiftedLinSymbol_ne_zero hne.1 hne.2
    have h1 : n ≠ 1 ∧ n ≠ -1 := by omega
    have hK' : n ≠ (K : ℤ) ∧ n ≠ -(K : ℤ) := by omega
    simp [hker, hsym, h1.1, h1.2, hK'.1, hK'.2]

@[simp] theorem shiftedLin_shiftedLinPseudoInv_apply (K : ℕ) (hK : 2 ≤ K)
    (f : EvenCircleSobolev 0) :
    shiftedLin K (shiftedLinPseudoInv K hK f) = projQ 0 K f :=
  DFunLike.congr_fun (shiftedLin_comp_shiftedLinPseudoInv K hK) f

/-- Left inverse identity $(c_0 + \mathcal{L})^+ \circ (c_0 + \mathcal{L}) = \mathcal{Q}$. -/
theorem shiftedLinPseudoInv_comp_shiftedLin (K : ℕ) (hK : 2 ≤ K) :
    (shiftedLinPseudoInv K hK).comp (shiftedLin K) = projQ 4 K := by
  refine ContinuousLinearMap.ext fun u ↦ EvenCircleSobolev.ext_realCoeff fun n ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, realCoeff_shiftedLinPseudoInv,
    realCoeff_shiftedLin, realCoeff_projQ, realCoeff_projP]
  by_cases hker : n.natAbs = 1 ∨ n.natAbs = K
  · rcases hker with h1 | hK_eq
    · have h1K : (1 : ℤ) ≠ K := by omega
      have h1nK : (1 : ℤ) ≠ -(K : ℤ) := by omega
      have hK0 : K ≠ 0 := by omega
      rcases (by omega : n = 1 ∨ n = -1) with rfl | rfl <;>
        · simp [EvenCircleSobolev.cosCoeffCLM_of_pos, h1K, h1nK]; ring
    · have hK1 : (K : ℤ) ≠ 1 := by omega
      have hKn1 : (K : ℤ) ≠ -1 := by omega
      have hK0 : K ≠ 0 := by omega
      rcases (by omega : n = (K : ℤ) ∨ n = -(K : ℤ)) with rfl | rfl <;>
        · simp [EvenCircleSobolev.cosCoeffCLM_of_pos, show 0 < K by omega, hK1, hKn1, hK0]; ring
  · have hne : n.natAbs ≠ 1 ∧ n.natAbs ≠ K := not_or.mp hker
    have hsym : shiftedLinSymbol K n ≠ 0 := shiftedLinSymbol_ne_zero hne.1 hne.2
    have h1 : n ≠ 1 ∧ n ≠ -1 := by omega
    have hK' : n ≠ (K : ℤ) ∧ n ≠ -(K : ℤ) := by omega
    simp [hker, hsym, h1.1, h1.2, hK'.1, hK'.2]

@[simp] theorem shiftedLinPseudoInv_shiftedLin_apply (K : ℕ) (hK : 2 ≤ K)
    (u : EvenCircleSobolev 4) :
    shiftedLinPseudoInv K hK (shiftedLin K u) = projQ 4 K u :=
  DFunLike.congr_fun (shiftedLinPseudoInv_comp_shiftedLin K hK) u

@[simp] theorem projP_shiftedLinPseudoInv (K : ℕ) (hK : 2 ≤ K) (f : EvenCircleSobolev 0) :
    projP 4 K (shiftedLinPseudoInv K hK f) = 0 := by simp [projP_apply]

@[simp] theorem projQ_shiftedLinPseudoInv (K : ℕ) (hK : 2 ≤ K) (f : EvenCircleSobolev 0) :
    projQ 4 K (shiftedLinPseudoInv K hK f) = shiftedLinPseudoInv K hK f := by simp [projQ_apply]

@[simp] theorem shiftedLinPseudoInv_projQ (K : ℕ) (hK : 2 ≤ K) (f : EvenCircleSobolev 0) :
    shiftedLinPseudoInv K hK (projQ 0 K f) = shiftedLinPseudoInv K hK f := by
  refine EvenCircleSobolev.ext_realCoeff fun n ↦ ?_
  by_cases hker : n.natAbs = 1 ∨ n.natAbs = K
  · simp [hker]
  · have hne : n ≠ 1 ∧ n ≠ -1 ∧ n ≠ (K : ℤ) ∧ n ≠ -(K : ℤ) := by omega
    simp [hker, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]

@[simp] theorem shiftedLinPseudoInv_projP (K : ℕ) (hK : 2 ≤ K) (f : EvenCircleSobolev 0) :
    shiftedLinPseudoInv K hK (projP 0 K f) = 0 := by simp [projP_apply]

/-- Kernel of `shiftedLin K` (`2 ≤ K`) is spanned by `cosMode 4 1` and `cosMode 4 K`. -/
theorem ker_shiftedLin {K : ℕ} (hK : 2 ≤ K) :
    (shiftedLin K).ker = Submodule.span ℝ
      {EvenCircleSobolev.cosMode 4 1, EvenCircleSobolev.cosMode 4 K} := by
  refine le_antisymm ?_ ?_
  · intro u hu
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
    have hq : projQ 4 K u = 0 := by
      rw [← shiftedLinPseudoInv_shiftedLin_apply K hK u, hu, map_zero]
    have hu_eq : u = EvenCircleSobolev.cosCoeffCLM 4 1 u • EvenCircleSobolev.cosMode 4 1 +
        EvenCircleSobolev.cosCoeffCLM 4 K u • EvenCircleSobolev.cosMode 4 K := by
      have := projP_add_projQ 4 K u
      rw [hq, add_zero, projP_apply] at this
      exact this.symm
    rw [hu_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    intro u hu
    rcases hu with rfl | rfl <;> simp [LinearMap.mem_ker]

/-- Explicit linear-combination characterization of `(shiftedLin K).ker` (`2 ≤ K`). -/
theorem mem_ker_shiftedLin_iff {K : ℕ} (hK : 2 ≤ K) (u : EvenCircleSobolev 4) :
    u ∈ (shiftedLin K).ker ↔ ∃ a b : ℝ,
      u = a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K := by
  rw [ker_shiftedLin hK, Submodule.mem_span_pair]
  constructor <;> rintro ⟨a, b, h⟩ <;> exact ⟨a, b, h.symm⟩

/-- Coefficient characterization of `(shiftedLin K).ker` (`2 ≤ K`). -/
theorem mem_ker_shiftedLin_iff_cosCoeff {K : ℕ} (hK : 2 ≤ K) (u : EvenCircleSobolev 4) :
    u ∈ (shiftedLin K).ker ↔
      ∀ k : ℕ, k ≠ 1 → k ≠ K → EvenCircleSobolev.cosCoeffCLM 4 k u = 0 := by
  constructor
  · intro hu k hk1 hkK
    obtain ⟨a, b, rfl⟩ := (mem_ker_shiftedLin_iff hK u).mp hu
    simp [hk1, hkK]
  · intro hzero
    rw [mem_ker_shiftedLin_iff hK]
    refine ⟨EvenCircleSobolev.cosCoeffCLM 4 1 u, EvenCircleSobolev.cosCoeffCLM 4 K u, ?_⟩
    have hq : projQ 4 K u = 0 := by
      refine EvenCircleSobolev.ext_realCoeff fun n ↦ ?_
      rw [EvenCircleSobolev.realCoeff_eq_cosCoeffCLM (projQ 4 K u) n,
        EvenCircleSobolev.realCoeff_zero]
      have hqm (m : ℕ) : EvenCircleSobolev.cosCoeffCLM 4 m (projQ 4 K u) = 0 := by
        by_cases h1 : m = 1
        · subst h1; exact cosCoeffCLM_projQ_one 4 hK u
        · by_cases hK' : m = K
          · subst hK'; exact cosCoeffCLM_projQ_K 4 hK u
          · rw [cosCoeffCLM_projQ_of_ne 4 K h1 hK', hzero m h1 hK']
      split_ifs
      · exact hqm 0
      · simp only [hqm n.natAbs, zero_div]
    have := projP_add_projQ 4 K u
    rw [hq, add_zero, projP_apply] at this
    exact this.symm

/-- Linear independence of the two cosine modes `cosMode s 1` and `cosMode s K` for `2 ≤ K`. -/
theorem linearIndependent_cosMode_pair (s : ℝ) {K : ℕ} (hK : 2 ≤ K) :
    LinearIndependent ℝ (fun i : Fin 2 ↦
      if i = 0 then EvenCircleSobolev.cosMode s 1 else EvenCircleSobolev.cosMode s K) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 := congrArg (EvenCircleSobolev.cosCoeffCLM s 1) hc
  have hK' := congrArg (EvenCircleSobolev.cosCoeffCLM s K) hc
  have h1K : (1 : ℕ) ≠ K := by omega
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    map_add, map_smul, smul_eq_mul, EvenCircleSobolev.cosCoeffCLM_cosMode,
    h1K.symm, mul_one, mul_zero, zero_add, map_zero] at h1 hK'
  have h1' : c 0 = 0 := by simpa [h1K] using h1
  have hK'' : c 1 = 0 := by simpa using hK'
  fin_cases i
  · exact h1'
  · exact hK''

/-- The kernel of `shiftedLin K` (`2 ≤ K`) has dimension `2`. -/
theorem finrank_ker_shiftedLin {K : ℕ} (hK : 2 ≤ K) :
    Module.finrank ℝ (shiftedLin K).ker = 2 := by
  have hli := linearIndependent_cosMode_pair 4 hK
  have hsp : Submodule.span ℝ (Set.range fun i : Fin 2 ↦
      if i = 0 then EvenCircleSobolev.cosMode 4 1 else EvenCircleSobolev.cosMode 4 K) =
      (shiftedLin K).ker := by
    rw [ker_shiftedLin hK]; congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]
  rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]

/-- The range of `shiftedLin K` (`2 ≤ K`) equals `(projP 0 K).ker`. -/
theorem range_shiftedLin {K : ℕ} (hK : 2 ≤ K) :
    (shiftedLin K).range = (projP 0 K).ker := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact projP_shiftedLin K u
  · intro y hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
    refine ⟨shiftedLinPseudoInv K hK y, ?_⟩
    change shiftedLin K (shiftedLinPseudoInv K hK y) = y
    rw [shiftedLin_shiftedLinPseudoInv_apply, projQ_apply, hy, sub_zero]

/-- Coefficient characterization of `(shiftedLin K).range` (`2 ≤ K`). -/
theorem mem_range_shiftedLin_iff {K : ℕ} (hK : 2 ≤ K) (y : EvenCircleSobolev 0) :
    y ∈ (shiftedLin K).range ↔
      EvenCircleSobolev.cosCoeffCLM 0 1 y = 0 ∧ EvenCircleSobolev.cosCoeffCLM 0 K y = 0 := by
  rw [range_shiftedLin hK, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hp ↦ ?_, fun ⟨h1, hK'⟩ ↦ ?_⟩
  · have ha := congrArg (EvenCircleSobolev.cosCoeffCLM 0 1) hp
    have hb := congrArg (EvenCircleSobolev.cosCoeffCLM 0 K) hp
    rw [cosCoeffCLM_projP_one 0 hK, map_zero] at ha
    rw [cosCoeffCLM_projP_K 0 hK, map_zero] at hb
    exact ⟨ha, hb⟩
  · simp [projP_apply, h1, hK']

/-- The range of `shiftedLin K` (`2 ≤ K`) is closed in `EvenCircleSobolev 0`. -/
theorem isClosed_range_shiftedLin {K : ℕ} (hK : 2 ≤ K) :
    IsClosed ((shiftedLin K).range : Set (EvenCircleSobolev 0)) := by
  rw [range_shiftedLin hK]; exact (projP 0 K).isClosed_ker

end ProjectionsAndPseudoInv

end Papers.arxiv_2411_13508

end
