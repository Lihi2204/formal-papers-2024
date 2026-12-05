module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshi Xu, Meng Li, Runsheng Wang,
   "HEQuant: Marrying Homomorphic Encryption and Quantization for Communication-Efficient
   Private Inference", arXiv:2401.15970, https://arxiv.org/abs/2401.15970. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2401_15970.Defs
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HEQuant: Output Coefficient Optimization, Variance, Concentration, and LSB Error Analysis

Formalizes Section 4.2 (`main.tex:726-746`) and Appendix B (`main.tex:999-1006`) of
`arXiv:2401.15970`:
- **LWE ciphertext decomposition & truncation** (`main.tex:1000-1003`):
  `b = b_H 2^{l_b} + b_L`, `a = a_H 2^{l_a} + a_L`, exact phase decomposition
  `m_e = m_e^{\mathrm{trunc}} + e_L`, and exact truncated decryption
  `⌊(m_e - e_L) P / Q⌉ = m + ⌊(e - e_L) P / Q⌉`, together with a concrete counterexample
  (`decrypt_truncate_rounding_nonadditive_counterexample`) showing why the paper's literal
  intermediate expansion `m - ⌊e_L P / Q⌉ + ⌊e P / Q⌉` (`main.tex:1003`) can differ by `1`
  due to non-additivity of rounding when `e ≠ 0`.
- **Exact variance & finite-`N` concentration of `a_Lᵀ s`** (`main.tex:1003`):
  - Exact discrete uniform variance
    `Var[a_Lᵀ s] = N (2^{l_a} - 1)(2 · 2^{l_a} - 1) / 9 ≤ (2N / 9)(2^{l_a})²`
    under `ProbabilityTheory.variance` on `(truncDotDist N la).toMeasure`.
  - Exact continuous uniform second-moment identity
    `(1 / (3 · 2^{l_a})) ∑_{s ∈ {-1,0,1}} ∫_0^{2^{l_a}} (a · s)² da = (2 / 9)(2^{l_a})²`
    giving `N · (2 / 9)(2^{l_a})² = (2N / 9)(2^{l_a})²`.
  - Unconditional finite-`N` Hoeffding tail bound on `|a_Lᵀ s|` via
    `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`.
- **Appendix B truncation-parameter bound (`main.tex:1003`)**:
  - Proves `cheetahTailFactor_ne_two_pow`: `7 √(2N / 9)` is never a power of `2` for `N ≥ 1`.
  - Disproves the literal floor-`σ` parameter choice `l_b = l' + p/2 - 1`,
    `l_a = l' + p/2 - 1 - ⌊log₂(7 √(2N / 9))⌋` against the strict constraint
    `(7 √(2N / 9) 2^{l_a} + 2^{l_b}) P / Q < 2^{p/2}` whenever `Q / P ≤ 2^{l'}`
    (`appendixB_floor_params_violate_strict_bound`, with concrete `N = 4096` witness).
  - Proves the sharp ceiling-`σ` repair (`appendixB_ceil_params_satisfy_strict_bound`) using
    `σ_ceil = ⌈log₂(7 √(2N / 9))⌉` and `2^{l'} ≤ Q / P`.
- **Exact 1-bit LSB truncation error & uniform error probability** (`main.tex:737-743`,
  `main.tex:1003-1005`):
  - Universal 1-bit bound `|(m - δ) / 2^s - m / 2^s| ≤ 1` for `|δ| < 2^s`.
  - Exact uniform probability `Pr_{m_L ~ Unif(Fin (2^s))}(LSB error) = |δ| / 2^s`, matching
    `1 / 2^{q - p/2 - log₂ e_L}` when `P = 2^p`, `Q = 2^q`, `p = 2s`, and `δ = e_L P / Q`.
-/

public section

namespace Papers.arxiv_2401_15970

open Cslib.Probability MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### LWE Ciphertext Model and Low-End Bit Truncation (Appendix B, `main.tex:1000-1003`) -/

/-- An LWE output ciphertext `(b, a)` of dimension `N` encrypting a scalar output `m`
(`main.tex:379`, `main.tex:1000-1003`). -/
@[ext]
structure LWECiphertext (N : ℕ) where
  /-- Scalar ciphertext component `b`. -/
  b : ℤ
  /-- Vector/polynomial ciphertext component `a` of dimension `N`. -/
  a : Fin N → ℤ

/-- Integer inner product `aᵀ s = ∑ i, a i * s i`. -/
def intDot {N : ℕ} (a s : Fin N → ℤ) : ℤ :=
  ∑ i : Fin N, a i * s i

/-- Pre-scaling LWE decryption phase `m_e = b + aᵀ s` (`main.tex:1001`). -/
def LWECiphertext.phase {N : ℕ} (ct : LWECiphertext N) (s : Fin N → ℤ) : ℤ :=
  ct.b + intDot ct.a s

/-- LWE decryption `⌊(b + aᵀ s) P / Q⌉` (`main.tex:1001`, `main.tex:1003`). -/
noncomputable def LWECiphertext.decrypt {N : ℕ} (ct : LWECiphertext N)
    (s : Fin N → ℤ) (P Q : ℝ) : ℤ :=
  round ((ct.phase s : ℝ) * P / Q)

/-- High-end part `⌊x / 2^l⌋` of an integer after discarding `l` low-end bits (`main.tex:1003`). -/
def highBits (l : ℕ) (x : ℤ) : ℤ :=
  x / ((2 : ℤ) ^ l)

/-- Low-end `l` bits `x mod 2^l ∈ [0, 2^l)` of an integer (`main.tex:1003`). -/
def lowBits (l : ℕ) (x : ℤ) : ℤ :=
  x % ((2 : ℤ) ^ l)

/-- Truncated LWE ciphertext retaining `b_H 2^{l_b}` and `a_H 2^{l_a}` (`main.tex:1003`). -/
def LWECiphertext.truncate {N : ℕ} (ct : LWECiphertext N) (lb la : ℕ) :
    LWECiphertext N where
  b := highBits lb ct.b * (2 : ℤ) ^ lb
  a := fun i ↦ highBits la (ct.a i) * (2 : ℤ) ^ la

/-- Discarded low-end phase error `e_L = b_L + a_Lᵀ s` (`main.tex:1003`). -/
def LWECiphertext.truncError {N : ℕ} (ct : LWECiphertext N)
    (s : Fin N → ℤ) (lb la : ℕ) : ℤ :=
  lowBits lb ct.b + intDot (fun i ↦ lowBits la (ct.a i)) s

/-- Ternary secret-key predicate `s ∈ {0, ±1}^N` (`main.tex:1003`). -/
def IsTernarySecret {N : ℕ} (s : Fin N → ℤ) : Prop :=
  ∀ i : Fin N, s i = -1 ∨ s i = 0 ∨ s i = 1

/-- Characterization of `IsTernarySecret`. -/
theorem isTernarySecret_iff {N : ℕ} (s : Fin N → ℤ) :
    IsTernarySecret s ↔ ∀ i : Fin N, s i = -1 ∨ s i = 0 ∨ s i = 1 :=
  Iff.rfl

/-- Standard deviation factor `α(N) = 7 √(2N / 9)` (`main.tex:1003`). -/
noncomputable def cheetahTailFactor (N : ℕ) : ℝ :=
  7 * Real.sqrt (2 * (N : ℝ) / 9)

/-- Floor bit-width offset `σ = ⌊log₂(7 √(2N / 9))⌋` (`main.tex:1003`, `main.tex:1005`). -/
noncomputable def sigmaFloor (N : ℕ) : ℕ :=
  ⌊Real.logb 2 (cheetahTailFactor N)⌋₊

/-- Ceiling bit-width offset `σ_ceil = ⌈log₂(7 √(2N / 9))⌉` giving a strict upper bound on
`7 √(2N / 9)` for all `N ≥ 1`. -/
noncomputable def sigmaCeil (N : ℕ) : ℕ :=
  ⌈Real.logb 2 (cheetahTailFactor N)⌉₊

/-- Exact bit-splitting decomposition `x = highBits l x * 2^l + lowBits l x` (`main.tex:1003`). -/
theorem highBits_mul_add_lowBits (l : ℕ) (x : ℤ) :
    highBits l x * (2 : ℤ) ^ l + lowBits l x = x := by
  simpa only [highBits, lowBits, mul_comm] using Int.mul_ediv_add_emod x ((2 : ℤ) ^ l)

/-- Nonnegativity of low-end bits: `0 ≤ lowBits l x` (`main.tex:1003`). -/
theorem lowBits_nonneg (l : ℕ) (x : ℤ) : 0 ≤ lowBits l x :=
  Int.emod_nonneg x (by positivity)

/-- Upper bound on low-end bits: `lowBits l x < 2^l` (`main.tex:1003`). -/
theorem lowBits_lt (l : ℕ) (x : ℤ) : lowBits l x < (2 : ℤ) ^ l :=
  Int.emod_lt_of_pos x (by positivity)

/-- Exact phase decomposition under low-end bit truncation (`main.tex:1003`):
`m_e = (b_H 2^{l_b} + a_Hᵀ s 2^{l_a}) + (b_L + a_Lᵀ s) = (ct.truncate lb la).phase s + e_L`. -/
theorem phase_eq_phase_truncate_add_truncError {N : ℕ} (ct : LWECiphertext N)
    (s : Fin N → ℤ) (lb la : ℕ) :
    ct.phase s = (ct.truncate lb la).phase s + ct.truncError s lb la := by
  simp only [LWECiphertext.phase, LWECiphertext.truncate, LWECiphertext.truncError, intDot]
  have hdot :
      ∑ i : Fin N, ct.a i * s i =
        (∑ i : Fin N, highBits la (ct.a i) * (2 : ℤ) ^ la * s i) +
          ∑ i : Fin N, lowBits la (ct.a i) * s i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_mul, highBits_mul_add_lowBits]
  have hb : ct.b = highBits lb ct.b * (2 : ℤ) ^ lb + lowBits lb ct.b :=
    (highBits_mul_add_lowBits lb ct.b).symm
  linarith

/-- Soundness of untruncated LWE decryption (`main.tex:1001`): if `m_e = (Q / P) * m + e` with
`0 < P, Q` and `|e * P / Q| < 1 / 2`, then `ct.decrypt s P Q = m`. -/
theorem decrypt_eq_of_small_noise {N : ℕ} (ct : LWECiphertext N) (s : Fin N → ℤ)
    (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) (m : ℤ) (e : ℝ)
    (hphase : (ct.phase s : ℝ) = Q / P * (m : ℝ) + e)
    (hnoise : |e * P / Q| < 1 / 2) :
    ct.decrypt s P Q = m := by
  have hmul : (ct.phase s : ℝ) * P / Q = e * P / Q + (m : ℝ) := by
    rw [hphase]
    field_simp [ne_of_gt hP, ne_of_gt hQ]
    ring
  rw [LWECiphertext.decrypt, hmul, round_add_intCast]
  have hr0 : round (e * P / Q) = 0 := by
    rw [round_eq_zero_iff]
    exact ⟨by linarith [(abs_lt.mp hnoise).1], (abs_lt.mp hnoise).2⟩
  rw [hr0, zero_add]

/-- Exact truncated decryption identity (repaired form of `main.tex:1003`):
if `m_e = (Q / P) * m + e`, then
`(ct.truncate lb la).decrypt s P Q = m + round ((e - e_L) * P / Q)`. -/
theorem decrypt_truncate_eq {N : ℕ} (ct : LWECiphertext N) (s : Fin N → ℤ)
    (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) (m : ℤ) (e : ℝ) (lb la : ℕ)
    (hphase : (ct.phase s : ℝ) = Q / P * (m : ℝ) + e) :
    (ct.truncate lb la).decrypt s P Q =
      m + round ((e - (ct.truncError s lb la : ℝ)) * P / Q) := by
  have hdiff : ((ct.truncate lb la).phase s : ℝ) =
      (ct.phase s : ℝ) - (ct.truncError s lb la : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ))
      (phase_eq_phase_truncate_add_truncError ct s lb la)
    push_cast at h
    linarith
  have hmul : ((ct.truncate lb la).phase s : ℝ) * P / Q =
      (e - (ct.truncError s lb la : ℝ)) * P / Q + (m : ℝ) := by
    rw [hdiff, hphase]
    field_simp [ne_of_gt hP, ne_of_gt hQ]
    ring
  rw [LWECiphertext.decrypt, hmul, round_add_intCast, add_comm]

/-- Formalization Note counterexample (`main.tex:1003`): the literal intermediate rounding
splitting `round ((m_e - e_L) * P / Q) = m - round (e_L * P / Q) + round (e * P / Q)` fails
even when `|e * P / Q| < 1 / 2` (so `round (e * P / Q) = 0`), because rounding is not additive.
Witness: `N = 1`, `P = 1`, `Q = 8`, `m = 0`, `e = 3`, `e_L = -3` (via `b = 0`, `a = ![3]`,
`s = ![-1]`, `lb = 0`, `la = 2`, wait: `b_L = 0`, `a_L = 3`, `s = -1`, `m_e = 3`, `e_L = -3`). -/
theorem decrypt_truncate_rounding_nonadditive_counterexample :
    ∃ (ct : LWECiphertext 1) (s : Fin 1 → ℤ) (P Q e : ℝ) (m : ℤ) (lb la : ℕ),
      0 < P ∧ 0 < Q ∧ IsTernarySecret s ∧
        (ct.phase s : ℝ) = Q / P * (m : ℝ) + e ∧
        round (e * P / Q) = 0 ∧
        (ct.truncate lb la).decrypt s P Q ≠
          m - round ((ct.truncError s lb la : ℝ) * P / Q) + round (e * P / Q) := by
  refine ⟨⟨6, fun _ ↦ 3⟩, fun _ ↦ -1, 1, 8, 3, 0, 0, 2,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i; left; rfl
  · simp only [LWECiphertext.phase, intDot, Fin.sum_univ_one]
    norm_num
  · rw [round_eq_zero_iff]
    norm_num
  · have htr : (⟨6, fun _ ↦ 3⟩ : LWECiphertext 1).truncError (fun _ ↦ -1) 0 2 = -3 := by
      simp only [LWECiphertext.truncError, lowBits, intDot, Fin.sum_univ_one]
      norm_num
    have hdec : ((⟨6, fun _ ↦ 3⟩ : LWECiphertext 1).truncate 0 2).decrypt (fun _ ↦ -1) 1 8 = 1 := by
      simp only [LWECiphertext.decrypt, LWECiphertext.truncate, LWECiphertext.phase,
        highBits, intDot, Fin.sum_univ_one]
      rw [round_eq_iff]
      norm_num
    have hr1 : round ((-3 : ℝ) * 1 / 8) = 0 := by rw [round_eq_zero_iff]; norm_num
    have hr2 : round ((3 : ℝ) * 1 / 8) = 0 := by rw [round_eq_zero_iff]; norm_num
    rw [hdec, htr, Int.cast_neg, Int.cast_ofNat, hr1, hr2]
    norm_num

/-! ### Exact Variance and Hoeffding Concentration of `a_Lᵀ s` (`main.tex:1003`) -/

/-- Single-coordinate uniform distribution on `(a_L, s) ∈ {0, ..., 2^{la}-1} × {-1, 0, 1}`,
encoding `{-1, 0, 1}` via `Fin 3` (`0 ↦ -1`, `1 ↦ 0`, `2 ↦ 1`). -/
noncomputable def coordDist (la : ℕ) : PMF (Fin (2 ^ la) × Fin 3) :=
  PMF.uniformOfFintype (Fin (2 ^ la) × Fin 3)

/-- Product distribution of `N` independent uniform coordinates `(a_{L,i}, s_i)`
(`main.tex:1003`). -/
noncomputable def truncDotDist (N la : ℕ) : PMF (Fin N → Fin (2 ^ la) × Fin 3) :=
  Cslib.Probability.PMF.pi (fun _ : Fin N ↦ coordDist la)

/-- Single coordinate product `a_{L,i} * s_i` as a real number. -/
def coordTerm (la : ℕ) (p : Fin (2 ^ la) × Fin 3) : ℝ :=
  (p.1.1 : ℝ) * ((p.2.1 : ℝ) - 1)

/-- Truncation inner product `a_Lᵀ s = ∑ i, a_{L,i} * s_i` over `Fin N` (`main.tex:1003`). -/
def truncInnerProd (N la : ℕ) (ω : Fin N → Fin (2 ^ la) × Fin 3) : ℝ :=
  ∑ i : Fin N, coordTerm la (ω i)

private theorem sum_range_sq_real (M : ℕ) :
    6 * ∑ k ∈ Finset.range M, (k : ℝ) ^ 2 = (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) := by
  induction M with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem sum_fin_sq_real (M : ℕ) :
    6 * ∑ k : Fin M, (k.1 : ℝ) ^ 2 = (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℝ) ^ 2) M]
  exact sum_range_sq_real M

private theorem coordDist_toReal_apply (la : ℕ) (p : Fin (2 ^ la) × Fin 3) :
    ((coordDist la) p).toReal = (1 : ℝ) / ((2 : ℝ) ^ la * 3) := by
  simp only [coordDist, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  push_cast
  rfl

private theorem sum_coordTerm_zero (la : ℕ) :
    ∑ p : Fin (2 ^ la) × Fin 3, ((coordDist la) p).toReal * coordTerm la p = 0 := by
  simp only [coordDist_toReal_apply, ← Finset.mul_sum, Fintype.sum_prod_type, coordTerm,
    ← Finset.mul_sum, Fin.sum_univ_three]
  norm_num

private theorem integral_coordTerm_zero (la : ℕ) :
    ∫ p, coordTerm la p ∂(coordDist la).toMeasure = 0 := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  have hreal : ∀ p : Fin (2 ^ la) × Fin 3,
      (coordDist la).toMeasure.real {p} = ((coordDist la) p).toReal := fun p ↦ by
    simp only [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton p)]
  simp only [smul_eq_mul, hreal]
  exact sum_coordTerm_zero la

private theorem integral_coordTerm_sq (la : ℕ) :
    ∫ p, (coordTerm la p) ^ 2 ∂(coordDist la).toMeasure =
      (((2 : ℝ) ^ la - 1) * (2 * (2 : ℝ) ^ la - 1)) / 9 := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  have hreal : ∀ p : Fin (2 ^ la) × Fin 3,
      (coordDist la).toMeasure.real {p} = ((coordDist la) p).toReal := fun p ↦ by
    simp only [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton p)]
  simp only [smul_eq_mul, hreal, coordDist_toReal_apply, ← Finset.mul_sum, Fintype.sum_prod_type,
    coordTerm, mul_pow, ← Finset.mul_sum, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have hsum := sum_fin_sq_real (2 ^ la)
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ la := by positivity
  have hsum' : ∑ k : Fin (2 ^ la), (k.1 : ℝ) ^ 2 =
      ((2 : ℝ) ^ la * ((2 : ℝ) ^ la - 1) * (2 * (2 : ℝ) ^ la - 1)) / 6 := by
    have hcast : ((2 ^ la : ℕ) : ℝ) = (2 : ℝ) ^ la := by push_cast; rfl
    rw [hcast] at hsum
    linarith
  have h3 : ((0 : ℝ) - 1) ^ 2 + ((1 : ℝ) - 1) ^ 2 + ((2 : ℝ) - 1) ^ 2 = 2 := by norm_num
  simp only [h3, ← Finset.sum_mul, hsum']
  field_simp [ne_of_gt hMpos]
  ring

/-- Exact discrete uniform variance of `a_Lᵀ s` (`main.tex:1003`):
when `s_i ~ Unif({-1, 0, 1})` and `a_{L,i} ~ Unif({0, ..., 2^{la}-1})` are i.i.d. across
`i ∈ Fin N`,
`Var[a_Lᵀ s] = N * (2^{la} - 1) * (2 * 2^{la} - 1) / 9`. -/
theorem variance_truncInnerProd_discrete_eq (N la : ℕ) :
    Var[truncInnerProd N la; (truncDotDist N la).toMeasure] =
      (N : ℝ) * (((2 : ℝ) ^ la - 1) * (2 * (2 : ℝ) ^ la - 1)) / 9 := by
  have hmeas : (truncDotDist N la).toMeasure =
      Measure.pi (fun _ : Fin N ↦ (coordDist la).toMeasure) :=
    Cslib.Probability.PMF.toMeasure_pi (fun _ : Fin N ↦ coordDist la)
  rw [hmeas]
  have hfn : truncInnerProd N la = ∑ i : Fin N, fun ω ↦ coordTerm la (ω i) := by
    funext ω
    simp only [truncInnerProd, Finset.sum_apply]
  rw [hfn, ProbabilityTheory.variance_sum_pi (fun _ ↦ MemLp.of_discrete)]
  have hvar1 : Var[coordTerm la; (coordDist la).toMeasure] =
      (((2 : ℝ) ^ la - 1) * (2 * (2 : ℝ) ^ la - 1)) / 9 := by
    rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete, integral_coordTerm_zero,
      zero_pow (by norm_num), sub_zero]
    exact integral_coordTerm_sq la
  simp only [hvar1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The discrete uniform variance of `a_Lᵀ s` is bounded above by Appendix B's formula
`(2N / 9) * (2^{la})²` (`main.tex:1003`), with strict inequality for `N ≥ 1`. -/
theorem variance_truncInnerProd_le_paper (N la : ℕ) :
    Var[truncInnerProd N la; (truncDotDist N la).toMeasure] ≤
      2 * (N : ℝ) / 9 * ((2 : ℝ) ^ la) ^ 2 := by
  rw [variance_truncInnerProd_discrete_eq]
  have hM : (1 : ℝ) ≤ (2 : ℝ) ^ la := one_le_pow₀ (by norm_num)
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1 : ((2 : ℝ) ^ la - 1) * (2 * (2 : ℝ) ^ la - 1) ≤ 2 * ((2 : ℝ) ^ la) ^ 2 := by nlinarith
  nlinarith

/-- Continuous uniform variance identity matching `main.tex:1003` verbatim
(`a_L ~ Unif([0, 2^{la}))` and `s ~ Unif({-1, 0, 1})`): across `N` independent coordinates, the
variance equals `(2N / 9) * (2^{la})²` identically. -/
theorem continuous_uniform_truncDot_variance_eq (N la : ℕ) :
    (N : ℝ) * (((1 : ℝ) / (3 * (2 : ℝ) ^ la)) *
      ∑ s ∈ ({(-1 : ℝ), 0, 1} : Finset ℝ), ∫ a in (0 : ℝ)..((2 : ℝ) ^ la), (a * s) ^ 2) =
      2 * (N : ℝ) / 9 * ((2 : ℝ) ^ la) ^ 2 := by
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ la := by positivity
  have hsum :
      ∑ s ∈ ({(-1 : ℝ), 0, 1} : Finset ℝ), ∫ a in (0 : ℝ)..((2 : ℝ) ^ la), (a * s) ^ 2 =
        2 * ∫ a in (0 : ℝ)..((2 : ℝ) ^ la), a ^ 2 := by
    have h01 : (-1 : ℝ) ∉ ({(0 : ℝ), 1} : Finset ℝ) := by norm_num
    have h1 : (0 : ℝ) ∉ ({(1 : ℝ)} : Finset ℝ) := by norm_num
    rw [Finset.sum_insert h01, Finset.sum_insert h1, Finset.sum_singleton]
    have hm1 : ∀ a : ℝ, (a * (-1 : ℝ)) ^ 2 = a ^ 2 := fun a ↦ by ring
    have hm0 : ∀ a : ℝ, (a * (0 : ℝ)) ^ 2 = 0 := fun a ↦ by ring
    have hp1 : ∀ a : ℝ, (a * (1 : ℝ)) ^ 2 = a ^ 2 := fun a ↦ by ring
    simp only [hm1, hm0, hp1, intervalIntegral.integral_zero]
    ring
  rw [hsum, integral_pow]
  field_simp [ne_of_gt hMpos]
  ring

/-- Unconditional finite-`N` Hoeffding concentration bound on `|a_Lᵀ s|` (reusing
`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge` from `CslibFrontier.Probability.Concentration`):
for every `N, la ≥ 1` and `t ≥ 0`,
`Pr(|a_Lᵀ s| ≥ t) ≤ 2 * exp (-t² / (2 * N * (2^{la} - 1)²))`. -/
theorem truncInnerProd_hoeffding_bound (N la : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((truncDotDist N la).toOuterMeasure {ω | t ≤ |truncInnerProd N la ω|}).toReal ≤
      2 * Real.exp (-t ^ 2 / (2 * (N : ℝ) * ((2 : ℝ) ^ la - 1) ^ 2)) := by
  set shift : ℝ := (2 : ℝ) ^ la - 1
  have hshift_nn : 0 ≤ shift := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ la := one_le_pow₀ (by norm_num)
    linarith
  let score : Fin N → Fin (2 ^ la) × Fin 3 → ℝ := fun _ p ↦ coordTerm la p + shift
  have hscore_range : ∀ (i : Fin N) (p : Fin (2 ^ la) × Fin 3),
      p ∈ (coordDist la).support → score i p ∈ Set.Icc (0 : ℝ) (2 * shift) := by
    intro _ p _
    simp only [score, Set.mem_Icc, coordTerm]
    have hp1 : (p.1.1 : ℝ) ≤ shift := by
      have hlt : p.1.1 + 1 ≤ 2 ^ la := p.1.2
      have hcast : (p.1.1 : ℝ) + 1 ≤ (2 : ℝ) ^ la := by exact_mod_cast hlt
      linarith
    have hp1_nn : (0 : ℝ) ≤ (p.1.1 : ℝ) := Nat.cast_nonneg _
    have hp2 : p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.1 = 2 := by omega
    rcases hp2 with h | h | h <;> rw [h] <;> constructor <;> norm_num <;> linarith
  have hmean : ∀ i : Fin N,
      ∑ p : Fin (2 ^ la) × Fin 3, ((coordDist la) p).toReal * score i p = shift := by
    intro _
    simp only [score, mul_add, Finset.sum_add_distrib, sum_coordTerm_zero, zero_add,
      ← Finset.sum_mul]
    have hsum1 : ∑ p : Fin (2 ^ la) × Fin 3, ((coordDist la) p).toReal = 1 := by
      simp only [coordDist_toReal_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ la * 3 := by positivity
      push_cast
      field_simp [ne_of_gt hpos]
    rw [hsum1, one_mul]
  have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge
    (p := fun _ : Fin N ↦ coordDist la) score (bound := 2 * shift) (ε := t)
    (by linarith) hscore_range ht
  have hevent :
      {ω : Fin N → Fin (2 ^ la) × Fin 3 | t ≤ |truncInnerProd N la ω|} =
      {ω | t ≤ |(∑ i : Fin N, score i (ω i)) -
        ∑ i : Fin N, ∑ p, ((coordDist la) p).toReal * score i p|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    simp_rw [hmean]
    simp only [score, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, add_sub_cancel_right, truncInnerProd]
  have hexp :
      -2 * t ^ 2 / ((Fintype.card (Fin N) : ℝ) * (2 * shift) ^ 2) =
        -t ^ 2 / (2 * (N : ℝ) * shift ^ 2) := by
    simp only [Fintype.card_fin]
    by_cases hN0 : (N : ℝ) = 0
    · simp only [hN0, zero_mul, mul_zero, div_zero]
    · by_cases hs0 : shift = 0
      · simp only [hs0, mul_zero, zero_pow (by norm_num : 2 ≠ 0), div_zero]
      · field_simp [hN0, hs0]
  rw [hevent, truncDotDist]
  simpa only [hexp] using hhoeff

/-! ### Appendix B Parameter Bound: Floor Disproof & Ceiling Repair (`main.tex:1003`) -/

/-- For every `N ≥ 1` and `k : ℤ`, `7 √(2N / 9) ≠ 2^k` because `7` cannot divide `9 * 4^k`. -/
theorem cheetahTailFactor_ne_two_pow {N : ℕ} (hN : 0 < N) (k : ℤ) :
    cheetahTailFactor N ≠ (2 : ℝ) ^ k := by
  intro heq
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hgt1 : (1 : ℝ) < cheetahTailFactor N := by
    unfold cheetahTailFactor
    have hsq : (1 / 7 : ℝ) < Real.sqrt (2 * (N : ℝ) / 9) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 7)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith
  have hk_nn : 0 ≤ k := by
    by_contra hlt
    have hk_le : k ≤ 0 := by omega
    have hpow_le : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hk_le
    linarith
  lift k to ℕ using hk_nn
  rw [zpow_natCast] at heq
  have hsq : (cheetahTailFactor N) ^ 2 = ((2 : ℝ) ^ k) ^ 2 := by rw [heq]
  have hlhs : (cheetahTailFactor N) ^ 2 = 49 * (2 * (N : ℝ) / 9) := by
    unfold cheetahTailFactor
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hlhs] at hsq
  have hnat_real : ((98 * N : ℕ) : ℝ) = ((9 * 4 ^ k : ℕ) : ℝ) := by
    push_cast
    have h4 : ((4 : ℝ) ^ k) = ((2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4]
    linarith
  have hnat : 98 * N = 9 * 4 ^ k := by exact_mod_cast hnat_real
  have hdvd : 7 ∣ 9 * 4 ^ k := ⟨14 * N, by omega⟩
  have h7p : Nat.Prime 7 := by decide
  rcases h7p.dvd_mul.mp hdvd with h9 | h4k
  · omega
  · have h7dvd4 : 7 ∣ 4 := h7p.dvd_of_dvd_pow h4k
    omega

/-- Formalization Note disproof (`main.tex:1003`):
setting `l_b = l' + s - 1` and `l_a = l' + s - 1 - ⌊log₂(7 √(2N / 9))⌋` (the literal floor-`σ`
formula in Appendix B) violates the strict constraint
`(7 √(2N / 9) * 2^{l_a} + 2^{l_b}) * (P / Q) < 2^s` whenever `N ≥ 1` and `Q / P ≤ 2^{l'}`
(in particular for every power-of-two modulus ratio `Q / P = 2^{l'}`). -/
theorem appendixB_floor_params_violate_strict_bound {N s : ℕ} (hN : 0 < N)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) {l' : ℤ} (hl' : Q / P ≤ (2 : ℝ) ^ l') :
    let lb : ℤ := l' + (s : ℤ) - 1
    let la : ℤ := l' + (s : ℤ) - 1 - (sigmaFloor N : ℤ)
    (2 : ℝ) ^ s ≤ (cheetahTailFactor N * (2 : ℝ) ^ la + (2 : ℝ) ^ lb) * (P / Q) := by
  dsimp only
  have hα_pos : 0 < cheetahTailFactor N := by
    unfold cheetahTailFactor
    positivity
  have hα_gt1 : 1 ≤ cheetahTailFactor N := by
    unfold cheetahTailFactor
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsq : (1 / 7 : ℝ) ≤ Real.sqrt (2 * (N : ℝ) / 9) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 7)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hlog_nn : 0 ≤ Real.logb 2 (cheetahTailFactor N) :=
    Real.logb_nonneg (by norm_num) hα_gt1
  have hfloor_le : (sigmaFloor N : ℝ) ≤ Real.logb 2 (cheetahTailFactor N) :=
    Nat.floor_le hlog_nn
  have htwo_le : (2 : ℝ) ^ (sigmaFloor N : ℤ) ≤ cheetahTailFactor N := by
    rw [zpow_natCast]
    calc (2 : ℝ) ^ (sigmaFloor N)
        = (2 : ℝ) ^ (sigmaFloor N : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (cheetahTailFactor N)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor_le
      _ = cheetahTailFactor N := Real.rpow_logb (by norm_num) (by norm_num) hα_pos
  have hterm1 : (2 : ℝ) ^ (l' + (s : ℤ) - 1) ≤
      cheetahTailFactor N * (2 : ℝ) ^ (l' + (s : ℤ) - 1 - (sigmaFloor N : ℤ)) := by
    have hsplit : (2 : ℝ) ^ (l' + (s : ℤ) - 1) =
        (2 : ℝ) ^ (sigmaFloor N : ℤ) * (2 : ℝ) ^ (l' + (s : ℤ) - 1 - (sigmaFloor N : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right htwo_le (by positivity)
  have hsum : (2 : ℝ) ^ (l' + (s : ℤ)) ≤
      cheetahTailFactor N * (2 : ℝ) ^ (l' + (s : ℤ) - 1 - (sigmaFloor N : ℤ)) +
        (2 : ℝ) ^ (l' + (s : ℤ) - 1) := by
    have h2 : (2 : ℝ) ^ (l' + (s : ℤ)) =
        (2 : ℝ) ^ (l' + (s : ℤ) - 1) + (2 : ℝ) ^ (l' + (s : ℤ) - 1) := by
      have h1 : (2 : ℝ) ^ (l' + (s : ℤ)) = (2 : ℝ) ^ (l' + (s : ℤ) - 1) * (2 : ℝ) ^ (1 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      rw [h1, zpow_one]
      ring
    linarith
  have hPQ : (2 : ℝ) ^ (-l') ≤ P / Q := by
    rw [zpow_neg]
    have h1 : ((2 : ℝ) ^ l')⁻¹ ≤ (Q / P)⁻¹ := inv_anti₀ (div_pos hQ hP) hl'
    simpa only [inv_div] using h1
  calc (2 : ℝ) ^ s
      = (2 : ℝ) ^ (s : ℤ) := (zpow_natCast 2 s).symm
    _ = (2 : ℝ) ^ (l' + (s : ℤ)) * (2 : ℝ) ^ (-l') := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
    _ ≤ (cheetahTailFactor N * (2 : ℝ) ^ (l' + (s : ℤ) - 1 - (sigmaFloor N : ℤ)) +
          (2 : ℝ) ^ (l' + (s : ℤ) - 1)) * (P / Q) :=
        mul_le_mul hsum hPQ (by positivity) (by positivity)

/-- Concrete witness at the paper's experimental setting `N = 4096` (`main.tex:831`) with
`P = 2^16`, `Q = 2^48` (`p = 16`, `s = 8`, `l' = 32`), showing strict violation
`2^8 < (7 √(2·4096/9) · 2^{l_a} + 2^{l_b}) · (P / Q)`. -/
theorem appendixB_floor_params_counterexample_N4096 :
    let P : ℝ := (2 : ℝ) ^ (16 : ℕ)
    let Q : ℝ := (2 : ℝ) ^ (48 : ℕ)
    let l' : ℤ := 32
    let lb : ℤ := l' + 8 - 1
    let la : ℤ := l' + 8 - 1 - (sigmaFloor 4096 : ℤ)
    (2 : ℝ) ^ (8 : ℕ) < (cheetahTailFactor 4096 * (2 : ℝ) ^ la + (2 : ℝ) ^ lb) * (P / Q) := by
  dsimp only
  have hle := appendixB_floor_params_violate_strict_bound (N := 4096) (s := 8) (by norm_num)
    (P := (2 : ℝ) ^ (16 : ℕ)) (Q := (2 : ℝ) ^ (48 : ℕ)) (by positivity) (by positivity)
    (l' := 32) (by norm_num)
  have hne : (2 : ℝ) ^ (8 : ℕ) ≠
      (cheetahTailFactor 4096 * (2 : ℝ) ^ (32 + 8 - 1 - (sigmaFloor 4096 : ℤ)) +
        (2 : ℝ) ^ (32 + 8 - 1 : ℤ)) * ((2 : ℝ) ^ (16 : ℕ) / (2 : ℝ) ^ (48 : ℕ)) := by
    intro heq
    have hα : cheetahTailFactor 4096 = (2 : ℝ) ^ (sigmaFloor 4096 : ℤ) := by
      have hPQ : ((2 : ℝ) ^ (16 : ℕ) / (2 : ℝ) ^ (48 : ℕ)) = (2 : ℝ) ^ (-32 : ℤ) := by norm_num
      rw [hPQ] at heq
      have h1 : (2 : ℝ) ^ (39 : ℤ) * (2 : ℝ) ^ (-32 : ℤ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
      have h2 : (2 : ℝ) ^ (32 + 8 - 1 - (sigmaFloor 4096 : ℤ)) * (2 : ℝ) ^ (-32 : ℤ) =
          (2 : ℝ) ^ (7 - (sigmaFloor 4096 : ℤ)) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      have h3 : cheetahTailFactor 4096 * (2 : ℝ) ^ (7 - (sigmaFloor 4096 : ℤ)) =
          (2 : ℝ) ^ (7 : ℕ) := by
        have h4 : (2 : ℝ) ^ (8 : ℕ) = (2 : ℝ) ^ (7 : ℕ) + (2 : ℝ) ^ (7 : ℕ) := by norm_num
        rw [add_mul, mul_assoc, h2] at heq
        norm_num at heq ⊢
        linarith
      have hinv : (2 : ℝ) ^ (7 - (sigmaFloor 4096 : ℤ)) * (2 : ℝ) ^ (sigmaFloor 4096 : ℤ) =
          (2 : ℝ) ^ (7 : ℕ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
        norm_num
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (7 - (sigmaFloor 4096 : ℤ)) := by positivity
      have hmul : cheetahTailFactor 4096 * (2 : ℝ) ^ (7 - (sigmaFloor 4096 : ℤ)) =
          (2 : ℝ) ^ (sigmaFloor 4096 : ℤ) * (2 : ℝ) ^ (7 - (sigmaFloor 4096 : ℤ)) := by
        rw [h3, mul_comm, hinv]
      exact mul_right_cancel₀ (ne_of_gt hpos) hmul
    exact cheetahTailFactor_ne_two_pow (by norm_num) (sigmaFloor 4096 : ℤ) hα
  exact lt_of_le_of_ne hle hne

/-- Sharp repair of Appendix B (`main.tex:1003`):
using `σ_ceil = ⌈log₂(7 √(2N / 9))⌉` and `2^{l'} ≤ Q / P` (i.e. `l' = ⌊log₂(Q / P)⌋`),
setting `l_b = l' + s - 1` and `l_a = l' + s - 1 - σ_ceil` strictly satisfies
`(7 √(2N / 9) * 2^{l_a} + 2^{l_b}) * (P / Q) < 2^s` for ALL `N ≥ 1` and ALL `P, Q > 0`. -/
theorem appendixB_ceil_params_satisfy_strict_bound {N s : ℕ} (hN : 0 < N)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) {l' : ℤ} (hl' : (2 : ℝ) ^ l' ≤ Q / P) :
    let lb : ℤ := l' + (s : ℤ) - 1
    let la : ℤ := l' + (s : ℤ) - 1 - (sigmaCeil N : ℤ)
    (cheetahTailFactor N * (2 : ℝ) ^ la + (2 : ℝ) ^ lb) * (P / Q) < (2 : ℝ) ^ s := by
  dsimp only
  have hα_pos : 0 < cheetahTailFactor N := by
    unfold cheetahTailFactor
    positivity
  have hceil_le : Real.logb 2 (cheetahTailFactor N) ≤ (sigmaCeil N : ℝ) :=
    Nat.le_ceil _
  have hα_le : cheetahTailFactor N ≤ (2 : ℝ) ^ (sigmaCeil N : ℤ) := by
    rw [zpow_natCast]
    calc cheetahTailFactor N
        = (2 : ℝ) ^ (Real.logb 2 (cheetahTailFactor N)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hα_pos).symm
      _ ≤ (2 : ℝ) ^ (sigmaCeil N : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil_le
      _ = (2 : ℝ) ^ (sigmaCeil N) := Real.rpow_natCast 2 _
  have hα_lt : cheetahTailFactor N < (2 : ℝ) ^ (sigmaCeil N : ℤ) :=
    lt_of_le_of_ne hα_le (cheetahTailFactor_ne_two_pow hN (sigmaCeil N : ℤ))
  have hterm1 : cheetahTailFactor N * (2 : ℝ) ^ (l' + (s : ℤ) - 1 - (sigmaCeil N : ℤ)) <
      (2 : ℝ) ^ (l' + (s : ℤ) - 1) := by
    have hsplit : (2 : ℝ) ^ (l' + (s : ℤ) - 1) =
        (2 : ℝ) ^ (sigmaCeil N : ℤ) * (2 : ℝ) ^ (l' + (s : ℤ) - 1 - (sigmaCeil N : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    rw [hsplit]
    exact mul_lt_mul_of_pos_right hα_lt (by positivity)
  have hsum :
      cheetahTailFactor N * (2 : ℝ) ^ (l' + (s : ℤ) - 1 - (sigmaCeil N : ℤ)) +
        (2 : ℝ) ^ (l' + (s : ℤ) - 1) < (2 : ℝ) ^ (l' + (s : ℤ)) := by
    have h2 : (2 : ℝ) ^ (l' + (s : ℤ)) =
        (2 : ℝ) ^ (l' + (s : ℤ) - 1) + (2 : ℝ) ^ (l' + (s : ℤ) - 1) := by
      have h1 : (2 : ℝ) ^ (l' + (s : ℤ)) = (2 : ℝ) ^ (l' + (s : ℤ) - 1) * (2 : ℝ) ^ (1 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      rw [h1, zpow_one]
      ring
    linarith
  have hPQ : P / Q ≤ (2 : ℝ) ^ (-l') := by
    rw [zpow_neg]
    have h1 : (Q / P)⁻¹ ≤ ((2 : ℝ) ^ l')⁻¹ := inv_anti₀ (by positivity) hl'
    simpa only [inv_div] using h1
  calc (cheetahTailFactor N * (2 : ℝ) ^ (l' + (s : ℤ) - 1 - (sigmaCeil N : ℤ)) +
        (2 : ℝ) ^ (l' + (s : ℤ) - 1)) * (P / Q)
      < (2 : ℝ) ^ (l' + (s : ℤ)) * (P / Q) :=
          mul_lt_mul_of_pos_right hsum (div_pos hP hQ)
    _ ≤ (2 : ℝ) ^ (l' + (s : ℤ)) * (2 : ℝ) ^ (-l') :=
          mul_le_mul_of_nonneg_left hPQ (by positivity)
    _ = (2 : ℝ) ^ (s : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
    _ = (2 : ℝ) ^ s := zpow_natCast 2 s

/-! ### Exact 1-Bit LSB Truncation Error & Uniform Probability (`main.tex:1003-1005`) -/

/-- Exact 1-bit LSB borrow/carry characterization when subtracting an error `δ` with `|δ| < 2^s`
prior to right-shifting by `s` (`main.tex:1003-1005`). -/
theorem rshift_sub_exact_nonneg (s : ℕ) (m δ : ℤ) (hδ0 : 0 ≤ δ) (hδlt : δ < (2 : ℤ) ^ s) :
    (m - δ) / ((2 : ℤ) ^ s) =
      if δ ≤ m % ((2 : ℤ) ^ s) then m / ((2 : ℤ) ^ s) else m / ((2 : ℤ) ^ s) - 1 := by
  have hB : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
  have hmod_nn : 0 ≤ m % ((2 : ℤ) ^ s) := Int.emod_nonneg m (ne_of_gt hB)
  have hmod_lt : m % ((2 : ℤ) ^ s) < (2 : ℤ) ^ s := Int.emod_lt_of_pos m hB
  have hdecomp : m = (m / ((2 : ℤ) ^ s)) * ((2 : ℤ) ^ s) + m % ((2 : ℤ) ^ s) := by
    simpa only [mul_comm] using (Int.mul_ediv_add_emod m ((2 : ℤ) ^ s)).symm
  split_ifs with hle
  · have h1 : m - δ = (m % ((2 : ℤ) ^ s) - δ) + (m / ((2 : ℤ) ^ s)) * ((2 : ℤ) ^ s) := by
      linarith
    rw [h1, Int.add_mul_ediv_right _ _ (ne_of_gt hB),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  · have h1 : m - δ =
        (m % ((2 : ℤ) ^ s) + ((2 : ℤ) ^ s) - δ) +
          (m / ((2 : ℤ) ^ s) - 1) * ((2 : ℤ) ^ s) := by linarith
    rw [h1, Int.add_mul_ediv_right _ _ (ne_of_gt hB),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

/-- Exact 1-bit LSB carry characterization for negative `δ ∈ (-2^s, 0]`. -/
theorem rshift_sub_exact_neg (s : ℕ) (m δ : ℤ) (hδ0 : δ < 0) (hδgt : -((2 : ℤ) ^ s) < δ) :
    (m - δ) / ((2 : ℤ) ^ s) =
      if m % ((2 : ℤ) ^ s) < (2 : ℤ) ^ s + δ then m / ((2 : ℤ) ^ s)
      else m / ((2 : ℤ) ^ s) + 1 := by
  have hB : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
  have hmod_nn : 0 ≤ m % ((2 : ℤ) ^ s) := Int.emod_nonneg m (ne_of_gt hB)
  have hmod_lt : m % ((2 : ℤ) ^ s) < (2 : ℤ) ^ s := Int.emod_lt_of_pos m hB
  have hdecomp : m = (m / ((2 : ℤ) ^ s)) * ((2 : ℤ) ^ s) + m % ((2 : ℤ) ^ s) := by
    simpa only [mul_comm] using (Int.mul_ediv_add_emod m ((2 : ℤ) ^ s)).symm
  split_ifs with hlt
  · have h1 : m - δ = (m % ((2 : ℤ) ^ s) - δ) + (m / ((2 : ℤ) ^ s)) * ((2 : ℤ) ^ s) := by
      linarith
    rw [h1, Int.add_mul_ediv_right _ _ (ne_of_gt hB),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  · have h1 : m - δ =
        (m % ((2 : ℤ) ^ s) - δ - (2 : ℤ) ^ s) +
          (m / ((2 : ℤ) ^ s) + 1) * ((2 : ℤ) ^ s) := by linarith
    rw [h1, Int.add_mul_ediv_right _ _ (ne_of_gt hB),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

/-- Universal 1-bit LSB error bound (`main.tex:738`, `main.tex:1005`):
for EVERY `m : ℤ` and EVERY truncation rounding error `δ : ℤ` satisfying `|δ| < 2^s`,
right-shifting `m - δ` by `s` differs from right-shifting `m` by `s` by at most `1`. -/
theorem rshift_sub_error_le_one (s : ℕ) (m δ : ℤ) (hδ : |δ| < (2 : ℤ) ^ s) :
    |(m - δ) / ((2 : ℤ) ^ s) - m / ((2 : ℤ) ^ s)| ≤ 1 := by
  rcases abs_lt.mp hδ with ⟨hgt, hlt⟩
  by_cases h0 : 0 ≤ δ
  · rw [rshift_sub_exact_nonneg s m δ h0 hlt]
    split_ifs <;> norm_num
  · rw [rshift_sub_exact_neg s m δ (by omega) hgt]
    split_ifs <;> norm_num

/-- Exact uniform 1-bit LSB error probability (`main.tex:1005`):
for any fixed upper bits `mH : ℤ` and truncation error `δ : ℤ` with `|δ| < 2^s`, when the lower
`s` bits `mL` are uniformly distributed in `Fin (2^s)`, the probability that right-shifting
`(mH * 2^s + mL) - δ` by `s` differs from `mH` equals `|δ| / 2^s` identically. -/
theorem lsb_error_prob_uniform_eq (s : ℕ) (mH δ : ℤ) (hδ : |δ| < (2 : ℤ) ^ s) :
    ((PMF.uniformOfFintype (Fin (2 ^ s))).toOuterMeasure
      {mL : Fin (2 ^ s) |
        (mH * (2 : ℤ) ^ s + (mL.1 : ℤ) - δ) / ((2 : ℤ) ^ s) ≠ mH}).toReal =
      (|δ| : ℝ) / ((2 : ℝ) ^ s) := by
  classical
  have hcard_eq :=
    Cslib.Probability.PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
      (α := Fin (2 ^ s))
      (fun mL : Fin (2 ^ s) ↦ (mH * (2 : ℤ) ^ s + (mL.1 : ℤ) - δ) / ((2 : ℤ) ^ s) ≠ mH)
  have hB : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
  have hmod_div : ∀ mL : Fin (2 ^ s),
      (mH * (2 : ℤ) ^ s + (mL.1 : ℤ)) / ((2 : ℤ) ^ s) = mH ∧
        (mH * (2 : ℤ) ^ s + (mL.1 : ℤ)) % ((2 : ℤ) ^ s) = (mL.1 : ℤ) := by
    intro mL
    have hmL_lt : (mL.1 : ℤ) < (2 : ℤ) ^ s := by exact_mod_cast mL.2
    have hmL_nn : (0 : ℤ) ≤ (mL.1 : ℤ) := Int.natCast_nonneg _
    constructor
    · rw [add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hB),
        Int.ediv_eq_zero_of_lt hmL_nn hmL_lt, zero_add]
    · rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hmL_nn hmL_lt]
  have hδlt_nat : δ.natAbs < 2 ^ s := by
    have h1 : (δ.natAbs : ℤ) < ((2 ^ s : ℕ) : ℤ) := by
      rw [← Int.abs_eq_natAbs]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hδ
    exact_mod_cast h1
  have hfilter_card :
      (Finset.univ.filter fun mL : Fin (2 ^ s) ↦
          (mH * (2 : ℤ) ^ s + (mL.1 : ℤ) - δ) / ((2 : ℤ) ^ s) ≠ mH).card = δ.natAbs := by
    rcases abs_lt.mp hδ with ⟨hgt, hlt⟩
    by_cases h0 : 0 ≤ δ
    · have hpred : ∀ mL : Fin (2 ^ s),
          ((mH * (2 : ℤ) ^ s + (mL.1 : ℤ) - δ) / ((2 : ℤ) ^ s) ≠ mH) ↔ mL.1 < δ.natAbs := by
        intro mL
        rw [rshift_sub_exact_nonneg s _ δ h0 hlt, (hmod_div mL).1, (hmod_div mL).2]
        have hδeq : (δ.natAbs : ℤ) = δ := Int.natAbs_of_nonneg h0
        split_ifs with hle
        · exact ⟨fun hne ↦ (hne rfl).elim, fun hlt' ↦ by omega⟩
        · exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
      let f : Fin δ.natAbs → Fin (2 ^ s) := fun i ↦ ⟨i.1, by omega⟩
      have hset :
          Finset.univ.filter (fun mL : Fin (2 ^ s) ↦
            (mH * (2 : ℤ) ^ s + (mL.1 : ℤ) - δ) / ((2 : ℤ) ^ s) ≠ mH) =
          Finset.univ.image f := by
        ext mL
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred, Finset.mem_image]
        constructor
        · intro hlt'
          exact ⟨⟨mL.1, hlt'⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩
          exact i.2
      rw [hset, Finset.card_image_of_injective _ (f := f) (fun _ _ h ↦ by
        have hv := congrArg Fin.val h
        dsimp only [f] at hv
        exact Fin.ext hv), Finset.card_univ, Fintype.card_fin]
    · have hneg : δ < 0 := by omega
      have hpred : ∀ mL : Fin (2 ^ s),
          ((mH * (2 : ℤ) ^ s + (mL.1 : ℤ) - δ) / ((2 : ℤ) ^ s) ≠ mH) ↔
            2 ^ s - δ.natAbs ≤ mL.1 := by
        intro mL
        rw [rshift_sub_exact_neg s _ δ hneg hgt, (hmod_div mL).1, (hmod_div mL).2]
        have hδeq : -(δ.natAbs : ℤ) = δ := by omega
        have hsub_cast : ((2 ^ s - δ.natAbs : ℕ) : ℤ) = (2 : ℤ) ^ s + δ := by
          rw [Nat.cast_sub (le_of_lt hδlt_nat), Nat.cast_pow, Nat.cast_ofNat]
          linarith
        split_ifs with hlt2
        · exact ⟨fun hne ↦ (hne rfl).elim, fun hge ↦ by omega⟩
        · exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
      let g : Fin δ.natAbs → Fin (2 ^ s) := fun i ↦ ⟨2 ^ s - δ.natAbs + i.1, by omega⟩
      have hset :
          Finset.univ.filter (fun mL : Fin (2 ^ s) ↦
            (mH * (2 : ℤ) ^ s + (mL.1 : ℤ) - δ) / ((2 : ℤ) ^ s) ≠ mH) =
          Finset.univ.image g := by
        ext mL
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred, Finset.mem_image]
        constructor
        · intro hge
          have hmL2 := mL.2
          refine ⟨⟨mL.1 - (2 ^ s - δ.natAbs), by omega⟩, Fin.ext ?_⟩
          dsimp only [g]
          omega
        · rintro ⟨i, rfl⟩
          dsimp only [g]
          omega
      rw [hset, Finset.card_image_of_injective _ (fun a b h ↦ by
        have hv := congrArg Fin.val h
        dsimp only [g] at hv
        exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
  rw [hfilter_card, Fintype.card_fin] at hcard_eq
  have hpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have habs_cast : ((δ.natAbs : ℕ) : ℝ) = (|δ| : ℝ) := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  have hpow_cast : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ s := by push_cast; rfl
  rw [habs_cast, hpow_cast] at hcard_eq
  exact eq_div_of_mul_eq (ne_of_gt hpos) (by linarith)

/-- Exact closed-form match to Appendix B's LSB error-probability formula (`main.tex:1005`):
for `P = 2^p`, `Q = 2^q` (`p = 2s`) and `e_L > 0`,
`(e_L * (2^p / 2^q)) / 2^{p/2} = 1 / 2^{q - p/2 - log₂ e_L}`. -/
theorem lsb_error_prob_log2_formula (p q : ℕ) {eL : ℝ} (heL : 0 < eL) :
    (eL * ((2 : ℝ) ^ p / (2 : ℝ) ^ q)) / (2 : ℝ) ^ ((p : ℝ) / 2) =
      1 / (2 : ℝ) ^ ((q : ℝ) - (p : ℝ) / 2 - Real.logb 2 eL) := by
  have h2p : (2 : ℝ) ^ p = (2 : ℝ) ^ (p : ℝ) := (Real.rpow_natCast 2 p).symm
  have h2q : (2 : ℝ) ^ q = (2 : ℝ) ^ (q : ℝ) := (Real.rpow_natCast 2 q).symm
  have heL_eq : eL = (2 : ℝ) ^ (Real.logb 2 eL) :=
    (Real.rpow_logb (by norm_num) (by norm_num) heL).symm
  rw [h2p, h2q]
  conv_lhs => rw [heL_eq]
  rw [mul_div_assoc', ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

end Papers.arxiv_2401_15970
