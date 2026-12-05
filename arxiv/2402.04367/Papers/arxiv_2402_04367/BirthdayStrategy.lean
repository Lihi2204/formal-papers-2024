module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Alex Rusnak, Anton
   Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, Oleksandr Domin, "Merkle Trees in Blockchain: A
   Study of Collision Probability and Security Implications", arXiv:2402.04367,
   https://arxiv.org/abs/2402.04367, DOI: https://doi.org/10.1016/j.iot.2024.101193. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2402_04367.AnalysisAndApproximations
public import Papers.arxiv_2402_04367.Defs
public import Papers.arxiv_2402_04367.RandomOracleModel
import CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.IID.Birthday
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Birthday Paradox Strategy for Merkle Trees (`arXiv:2402.04367`)

This module formalizes the "Birthday Paradox Strategy" analysis in Section 4.1 (lines 243–358) of
Kuznetsov et al., *Merkle Trees in Blockchain: A Study of Collision Probability and Security
Implications* (`arXiv:2402.04367`), connecting the paper's derivations directly to `CslibFrontier`'s
birthday collision library (`CslibFrontier.Probability.IID.Birthday` and
`CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp`).

## Main results

- `Papers.arxiv_2402_04367.iid_bitString_injective_eq_birthdayNoCollisionProb`,
  `Papers.arxiv_2402_04367.iid_bitString_collision_eq_birthdayCollisionProb`: Exact Formula (3)
  characterization via `Cslib.Probability.PMF.iid` (lines 272–278).
- `Papers.arxiv_2402_04367.classical_birthday_paradox_23`: Classical 365-day birthday threshold
  (`s = 23` exceeds `1 / 2`, `s = 22` is below `1 / 2`; line 265).
- `Papers.arxiv_2402_04367.second_remarkable_limit`,
  `Papers.arxiv_2402_04367.birthday_exponent_sum`,
  `Papers.arxiv_2402_04367.birthdayNoCollisionProb_le_exp`,
  `Papers.arxiv_2402_04367.birthdayCollisionApproxExact_le_birthdayCollisionProb`,
  `Papers.arxiv_2402_04367.birthdayCollisionProb_le_exp_upper`,
  `Papers.arxiv_2402_04367.birthdayCollisionApprox_sub_exact_bounds`: Exponential approximation
  bounds connecting Formula (3) and Formula (4) (lines 283–307).
- `Papers.arxiv_2402_04367.birthday_bound_inversion_iff`,
  `Papers.arxiv_2402_04367.birthday_bound_sqrt_eq`,
  `Papers.arxiv_2402_04367.birthday_bound_half_eq`,
  `Papers.arxiv_2402_04367.sqrt_two_mul_log_two_bounds`,
  `Papers.arxiv_2402_04367.birthdayCollisionProb_ge_half_ceil`: Birthday bound inversion and
  `p = 0.5` threshold `≈ 1.1774 · 2^{m/2}` (lines 311–340).
- `Papers.arxiv_2402_04367.merkleCollisionApproxBirthday_eq_sub`,
  `Papers.arxiv_2402_04367.abs_merkleCollisionApproxBirthday_sub_prob_le`,
  `Papers.arxiv_2402_04367.merkleCollisionProbStandard_lt_birthday`,
  `Papers.arxiv_2402_04367.merkleCollisionProbBirthday_even_eq_standard`,
  `Papers.arxiv_2402_04367.tendsto_merkleCollisionProbBirthday_two_pow`,
  `Papers.arxiv_2402_04367.merkleCollisionProbBirthday_four_four`: Formula (5) properties,
  Figure 3 strict dominance, halving of effective hash length, and `m = 4, k = 4` analysis
  (lines 343–358).
- `Papers.arxiv_2402_04367.merklePathRootLevel_multi_collision_eq_merkleCollisionProb`,
  `Papers.arxiv_2402_04367.merklePathRootLevel_multi_collision_prob_lower_bound`: Exact
  multi-sample Merkle path birthday identity and exponential lower bound.
-/

public section

namespace Papers.arxiv_2402_04367

open Cslib Cslib.Probability.PMF Filter Topology

/-! ### Formula (3) and Classical Birthday Paradox (Lines 265–279) -/

/-- Exact Formula (3) non-collision probability for `s` i.i.d. uniform `m`-bit hashes
(Section 4.1, line 272), matching `Cslib.Probability.PMF.iid_uniformOfFintype_injective`. -/
theorem iid_bitString_injective_eq_birthdayNoCollisionProb (m s : ℕ) :
    ((iid (uniformOfFintype (BitString m)) s).toOuterMeasure {x | Function.Injective x}).toReal =
      birthdayNoCollisionProb m s := by
  rw [iid_uniformOfFintype_injective, BitString.card, birthdayNoCollisionProb_eq_descFactorial]
  push_cast
  rfl

/-- Exact birthday collision probability for `s` i.i.d. uniform `m`-bit hashes
(Section 4.1, line 278): `1 - ∏_{i=0}^{s-1} (1 - i / 2ᵐ)`. -/
theorem iid_bitString_collision_eq_birthdayCollisionProb (m s : ℕ) :
    ((iid (uniformOfFintype (BitString m)) s).toOuterMeasure
      {x | ¬ Function.Injective x}).toReal =
      birthdayCollisionProb m s := by
  have hcompl := toOuterMeasure_toReal_add_compl (iid (uniformOfFintype (BitString m)) s)
    {x : Fin s → BitString m | Function.Injective x}
  change _ + ((iid (uniformOfFintype (BitString m)) s).toOuterMeasure
      {x | ¬ Function.Injective x}).toReal = 1 at hcompl
  rw [iid_bitString_injective_eq_birthdayNoCollisionProb] at hcompl
  rw [birthdayCollisionProb_eq_one_sub]
  linarith

/-- Classical birthday paradox threshold (Section 4.1, line 265): in a year of `365` days, the
collision probability strictly exceeds `50%` at `23` people and stays strictly below `50%` at
`22` people. -/
theorem classical_birthday_paradox_23 :
    (1 / 2 : ℝ) < 1 - ((365 : ℕ).descFactorial 23 : ℝ) / (365 : ℝ) ^ 23 ∧
      1 - ((365 : ℕ).descFactorial 22 : ℝ) / (365 : ℝ) ^ 22 < (1 / 2 : ℝ) := by
  have h23 : 2 * (365 : ℕ).descFactorial 23 < 365 ^ 23 := by decide
  have h22 : 365 ^ 22 < 2 * (365 : ℕ).descFactorial 22 := by decide
  have h23R : 2 * ((365 : ℕ).descFactorial 23 : ℝ) < (365 : ℝ) ^ 23 := by exact_mod_cast h23
  have h22R : (365 : ℝ) ^ 22 < 2 * ((365 : ℕ).descFactorial 22 : ℝ) := by exact_mod_cast h22
  constructor
  · have hdiv : ((365 : ℕ).descFactorial 23 : ℝ) / (365 : ℝ) ^ 23 < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  · have hdiv : (1 / 2 : ℝ) < ((365 : ℕ).descFactorial 22 : ℝ) / (365 : ℝ) ^ 22 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith

/-! ### Second Remarkable Limit, Arithmetic Sum, and Formula (4) Bounds (Lines 281–309) -/

/-- The second remarkable limit `lim_{n → ∞} (1 + 1 / n)^n = e` cited in Section 4.1 (line 283). -/
theorem second_remarkable_limit :
    Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp 1)) :=
  Real.tendsto_one_add_div_pow_exp 1

/-- Arithmetic progression sum in the birthday exponent (Section 4.1, lines 293–300):
`∑_{i=0}^{s-1} i / 2ᵐ = s (s - 1) / (2 · 2ᵐ)`. -/
theorem birthday_exponent_sum (m s : ℕ) :
    ∑ i ∈ Finset.range s, (i : ℝ) / (2 : ℝ) ^ m =
      (s : ℝ) * ((s : ℝ) - 1) / (2 * (2 : ℝ) ^ m) := by
  rw [← Finset.sum_div, ← Nat.cast_sum, Finset.sum_range_id, ← Nat.choose_two_right,
    Nat.cast_choose_two]
  ring

/-- Upper bound on Formula (3) via `1 - x ≤ exp (-x)` (Section 4.1, lines 288–302, with the
double-minus sign typo in line 302 corrected):
`birthdayNoCollisionProb m s ≤ exp (-s (s - 1) / (2 · 2ᵐ))`. -/
theorem birthdayNoCollisionProb_le_exp (m s : ℕ) :
    birthdayNoCollisionProb m s ≤
      Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (2 : ℝ) ^ m))) := by
  rw [birthdayNoCollisionProb_eq_descFactorial]
  have h := Nat.descFactorial_div_pow_le_exp (2 ^ m) s
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Exact lower bound on the birthday collision probability (Section 4.1, lines 302–316):
`1 - exp (-s (s - 1) / (2 · 2ᵐ)) ≤ birthdayCollisionProb m s`. -/
theorem birthdayCollisionApproxExact_le_birthdayCollisionProb (m s : ℕ) :
    birthdayCollisionApproxExact m s ≤ birthdayCollisionProb m s := by
  rw [birthdayCollisionApproxExact_eq, birthdayCollisionProb_eq_one_sub]
  linarith [birthdayNoCollisionProb_le_exp m s]

/-- Upper bound on the birthday collision probability in the sub-half regime `2 * s ≤ 2^m + 2`,
via `CslibFrontier`'s `Nat.exp_le_descFactorial_div_pow`. -/
theorem birthdayCollisionProb_le_exp_upper (m : ℕ) {s : ℕ} (hs : 2 * s ≤ 2 ^ m + 2) :
    birthdayCollisionProb m s ≤ 1 - Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 : ℝ) ^ m)) := by
  rw [birthdayCollisionProb_eq_one_sub, birthdayNoCollisionProb_eq_descFactorial]
  have h := Nat.exp_le_descFactorial_div_pow (n := 2 ^ m) (k := s) (by positivity) hs
  have h' : Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 : ℝ) ^ m)) ≤
      ((2 ^ m).descFactorial s : ℝ) / ((2 : ℝ) ^ m) ^ s := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  linarith

/-- Quantitative comparison between the `s²` Formula (4) approximation (line 307) and the exact
`s (s - 1)` exponent (line 316):
`0 ≤ birthdayCollisionApprox m s - birthdayCollisionApproxExact m s ≤ s / (2 · 2ᵐ)`. -/
theorem birthdayCollisionApprox_sub_exact_bounds (m s : ℕ) :
    0 ≤ birthdayCollisionApprox m s - birthdayCollisionApproxExact m s ∧
      birthdayCollisionApprox m s - birthdayCollisionApproxExact m s ≤
        (s : ℝ) / (2 * (2 : ℝ) ^ m) := by
  rw [birthdayCollisionApprox_eq, birthdayCollisionApproxExact_eq]
  set a : ℝ := (s : ℝ) * ((s : ℝ) - 1) / (2 * (2 : ℝ) ^ m)
  set b : ℝ := (s : ℝ) ^ 2 / (2 * (2 : ℝ) ^ m)
  have hba : b - a = (s : ℝ) / (2 * (2 : ℝ) ^ m) := by
    simp only [a, b]
    ring
  have ha0 : 0 ≤ a := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [a]
    · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg s) (by linarith)) (by positivity)
  have hab : a ≤ b := by
    have hnonneg : (0 : ℝ) ≤ (s : ℝ) / (2 * (2 : ℝ) ^ m) := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · have hexp : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    linarith
  · have hdiff : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    have hexp_le : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1sub : 1 - Real.exp (-(b - a)) ≤ b - a := by
      linarith [Real.add_one_le_exp (-(b - a))]
    have h1sub_nonneg : 0 ≤ 1 - Real.exp (-(b - a)) := by
      have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hmul : Real.exp (-a) * (1 - Real.exp (-(b - a))) ≤ 1 * (b - a) :=
      mul_le_mul hexp_le h1sub h1sub_nonneg zero_le_one
    linarith

/-! ### Birthday Bound Inversion and `p = 0.5` Threshold (Lines 311–341) -/

/-- Exact algebraic inversion of the birthday exponential equation (Section 4.1, lines 316–319):
for `p ∈ (0, 1)`, `1 - exp (-x / (2 · 2ᵐ)) = p ↔ x = -2 · 2ᵐ · ln (1 - p)`. -/
theorem birthday_bound_inversion_iff (m : ℕ) {p : ℝ} (hp1 : p < 1) (x : ℝ) :
    1 - Real.exp (-(x / (2 * (2 : ℝ) ^ m))) = p ↔
      x = -2 * (2 : ℝ) ^ m * Real.log (1 - p) := by
  have hden : (0 : ℝ) < 2 * (2 : ℝ) ^ m := by positivity
  have h1p : 0 < 1 - p := by linarith
  constructor
  · intro h
    have hexp : Real.exp (-(x / (2 * (2 : ℝ) ^ m))) = 1 - p := by linarith
    have hlog : -(x / (2 * (2 : ℝ) ^ m)) = Real.log (1 - p) := by
      rw [← hexp, Real.log_exp]
    have hdiv : x / (2 * (2 : ℝ) ^ m) = -Real.log (1 - p) := by linarith
    have hx := (div_eq_iff hden.ne').mp hdiv
    linarith
  · intro hx
    have harg : -(x / (2 * (2 : ℝ) ^ m)) = Real.log (1 - p) := by
      rw [hx]
      field_simp [hden.ne']
    rw [harg, Real.exp_log h1p]
    ring

/-- Square-root birthday sample size formula (Section 4.1, lines 325–329):
for `0 ≤ p < 1`, `k = √(-2 · 2ᵐ · ln (1 - p))` satisfies `k² = -2 · 2ᵐ · ln (1 - p)` and
`1 - exp (-k² / (2 · 2ᵐ)) = p`. -/
theorem birthday_bound_sqrt_eq (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let k := Real.sqrt (-2 * (2 : ℝ) ^ m * Real.log (1 - p))
    k ^ 2 = -2 * (2 : ℝ) ^ m * Real.log (1 - p) ∧
      1 - Real.exp (-(k ^ 2 / (2 * (2 : ℝ) ^ m))) = p := by
  have h1p_pos : 0 < 1 - p := by linarith
  have hlog_nonpos : Real.log (1 - p) ≤ 0 := Real.log_nonpos h1p_pos.le (by linarith)
  have hrad_nonneg : 0 ≤ -2 * (2 : ℝ) ^ m * Real.log (1 - p) := by
    have h2m : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ m := by positivity
    nlinarith
  have hsq : Real.sqrt (-2 * (2 : ℝ) ^ m * Real.log (1 - p)) ^ 2 =
      -2 * (2 : ℝ) ^ m * Real.log (1 - p) :=
    Real.sq_sqrt hrad_nonneg
  exact ⟨hsq, (birthday_bound_inversion_iff m hp1 _).mpr hsq⟩

/-- Specialization of the birthday sample size formula to `p = 1 / 2` (Section 4.1, lines 333–338):
`√(-2 · 2ᵐ · ln (1 / 2)) = √(2 ln 2) · 2^{m/2}`. -/
theorem birthday_bound_half_eq (m : ℕ) :
    Real.sqrt (-2 * (2 : ℝ) ^ m * Real.log (1 - 1 / 2)) =
      Real.sqrt (2 * Real.log 2) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
  have hhalf : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf, Real.log_inv]
  have hrew : -2 * (2 : ℝ) ^ m * -Real.log 2 = (2 * Real.log 2) * (2 : ℝ) ^ m := by ring
  rw [hrew, Real.sqrt_mul (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- Numerical enclosure of the birthday constant `√(2 ln 2) ≈ 1.1774` (Section 4.1, line 338):
`1.1774 < √(2 ln 2) < 1.1775`. -/
theorem sqrt_two_mul_log_two_bounds :
    (11774 : ℝ) / 10000 < Real.sqrt (2 * Real.log 2) ∧
      Real.sqrt (2 * Real.log 2) < (11775 : ℝ) / 10000 := by
  have hlo : (11774 / 10000 : ℝ) ^ 2 < 2 * Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hhi : 2 * Real.log 2 < (11775 / 10000 : ℝ) ^ 2 := by
    linarith [Real.log_two_lt_d9]
  have hsq : Real.sqrt (2 * Real.log 2) ^ 2 = 2 * Real.log 2 :=
    Real.sq_sqrt (by positivity)
  have hpos : 0 ≤ Real.sqrt (2 * Real.log 2) := Real.sqrt_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Concrete `50%` birthday collision guarantee: whenever `s (s - 1) ≥ 2 · 2ᵐ · ln 2`, the exact
birthday collision probability is at least `1 / 2`. -/
theorem birthdayCollisionProb_ge_half_of_mul_sub_ge (m s : ℕ)
    (hs : 2 * (2 : ℝ) ^ m * Real.log 2 ≤ (s : ℝ) * ((s : ℝ) - 1)) :
    (1 / 2 : ℝ) ≤ birthdayCollisionProb m s := by
  have hlo := birthdayCollisionApproxExact_le_birthdayCollisionProb m s
  rw [birthdayCollisionApproxExact_eq] at hlo
  have hden : (0 : ℝ) < 2 * (2 : ℝ) ^ m := by positivity
  have hfrac : Real.log 2 ≤ (s : ℝ) * ((s : ℝ) - 1) / (2 * (2 : ℝ) ^ m) := by
    rw [le_div_iff₀ hden]
    linarith
  have hexp : Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (2 : ℝ) ^ m))) ≤ 1 / 2 := by
    calc Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (2 : ℝ) ^ m)))
        ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  linarith

/-- Explicit integer sample size achieving `≥ 50%` collision probability:
`s = ⌈√(2 · 2ᵐ · ln 2)⌉₊ + 1` guarantees `birthdayCollisionProb m s ≥ 1 / 2`. -/
theorem birthdayCollisionProb_ge_half_ceil (m : ℕ) :
    (1 / 2 : ℝ) ≤
      birthdayCollisionProb m (⌈Real.sqrt (2 * (2 : ℝ) ^ m * Real.log 2)⌉₊ + 1) := by
  set r : ℝ := Real.sqrt (2 * (2 : ℝ) ^ m * Real.log 2)
  set n : ℕ := ⌈r⌉₊
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr_le : r ≤ (n : ℝ) := Nat.le_ceil r
  have hr_sq : r ^ 2 = 2 * (2 : ℝ) ^ m * Real.log 2 := Real.sq_sqrt (by positivity)
  refine birthdayCollisionProb_ge_half_of_mul_sub_ge m (n + 1) ?_
  have hcast : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) = ((n : ℝ) + 1) * (n : ℝ) := by
    push_cast
    ring
  rw [hcast]
  nlinarith

/-! ### Formula (5): Effective Hash-Length Halving Strategy (Lines 343–358) -/

/-- Helper bounds on the effective birthday collision rate `2^{-m/2}`. -/
private theorem two_rpow_neg_half_pos_le_one (m : ℕ) :
    0 < (2 : ℝ) ^ (-(m : ℝ) / 2) ∧ (2 : ℝ) ^ (-(m : ℝ) / 2) ≤ 1 := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) (by norm_num))

/-- Expanded form of Formula (5) RHS (Section 4.1, line 347):
`2^{-m/2} + exp (-2^{-m/2}) - exp (-(k + 1) * 2^{-m/2})`. -/
theorem merkleCollisionApproxBirthday_eq_sub (m k : ℕ) :
    merkleCollisionApproxBirthday m k =
      (2 : ℝ) ^ (-(m : ℝ) / 2) + Real.exp (-((2 : ℝ) ^ (-(m : ℝ) / 2))) -
        Real.exp (-((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 2)) := by
  rw [merkleCollisionApproxBirthday_eq_merkleCollisionApprox, merkleCollisionApprox_eq_sub]

/-- Uniform-in-`k` error bound between Formula (5) LHS and RHS: for all `m ≥ 2` and all `k : ℕ`,
`|merkleCollisionApproxBirthday m k - merkleCollisionProbBirthday m k| ≤ 2^{-m/2} / 2`. -/
theorem abs_merkleCollisionApproxBirthday_sub_prob_le {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    |merkleCollisionApproxBirthday m k - merkleCollisionProbBirthday m k| ≤
      (2 : ℝ) ^ (-(m : ℝ) / 2) / 2 := by
  have hle : -(m : ℝ) / 2 ≤ -1 := by
    have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hqhalf : (2 : ℝ) ^ (-(m : ℝ) / 2) ≤ 1 / 2 := by
    calc (2 : ℝ) ^ (-(m : ℝ) / 2) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = 1 / 2 := by norm_num
  rw [merkleCollisionApproxBirthday_eq_merkleCollisionApprox,
    merkleCollisionProbBirthday_eq_merkleCollisionProb]
  exact abs_merkleCollisionApprox_sub_prob_le_half
    (two_rpow_neg_half_pos_le_one m).1.le hqhalf k

/-- Strict dominance of Formula (5) over Formula (1) for every `m ≥ 1` and every `k : ℕ`
(Figure 3, Section 4.1, lines 351–357: upper surface strictly above lower surface). -/
theorem merkleCollisionProbStandard_lt_birthday {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    merkleCollisionProbStandard m k < merkleCollisionProbBirthday m k := by
  rw [merkleCollisionProbStandard_eq_merkleCollisionProb,
    merkleCollisionProbBirthday_eq_merkleCollisionProb]
  have hstd_eq : (2 : ℝ)⁻¹ ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_neg (by norm_num)]
  have hlt_exp : -(m : ℝ) < -(m : ℝ) / 2 := by
    have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    linarith
  have hq_lt : (2 : ℝ)⁻¹ ^ m < (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [hstd_eq]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_exp
  exact merkleCollisionProb_lt_of_lt_q (two_rpow_neg_half_pos_le_one m).2 hq_lt k

/-- Formula (5) is strictly increasing in path length `k` for every `m ≥ 1`. -/
theorem merkleCollisionProbBirthday_strictMono_k {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (fun k : ℕ ↦ merkleCollisionProbBirthday m k) := by
  have hq0 : 0 < (2 : ℝ) ^ (-(m : ℝ) / 2) := (two_rpow_neg_half_pos_le_one m).1
  have hq1 : (2 : ℝ) ^ (-(m : ℝ) / 2) < 1 := by
    have hneg : -(m : ℝ) / 2 < 0 := by
      have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
      linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
  simpa only [merkleCollisionProbBirthday_eq_merkleCollisionProb] using
    merkleCollisionProb_strictMono_k hq0 hq1

/-- Formula (5) is strictly decreasing in hash length `m` for every path length `k`. -/
theorem merkleCollisionProbBirthday_strictAnti_m (k : ℕ) :
    StrictAnti (fun m : ℕ ↦ merkleCollisionProbBirthday m k) := by
  intro m₁ m₂ hlt
  simp only [merkleCollisionProbBirthday_eq_merkleCollisionProb]
  have hlt_exp : -(m₂ : ℝ) / 2 < -(m₁ : ℝ) / 2 := by
    have hm : (m₁ : ℝ) < (m₂ : ℝ) := by exact_mod_cast hlt
    linarith
  exact merkleCollisionProb_lt_of_lt_q (two_rpow_neg_half_pos_le_one m₁).2
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_exp) k

/-- Exact effective-length halving identity (Section 4.1, line 351): for even hash length
`m = 2 * r`, Formula (5) equals Formula (1) for half the bit length `r`. -/
theorem merkleCollisionProbBirthday_even_eq_standard (r k : ℕ) :
    merkleCollisionProbBirthday (2 * r) k = merkleCollisionProbStandard r k := by
  rw [merkleCollisionProbBirthday_eq_merkleCollisionProb,
    merkleCollisionProbStandard_eq_merkleCollisionProb]
  congr 1
  have hexp : -((2 * r : ℕ) : ℝ) / 2 = -(r : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

/-- Asymptotic `1 - 1 / e ≈ 0.63` limit of Formula (5) at `k = 2^{m/2}` (for even `m = 2 * r`)
as `r → ∞` (Section 4.1, line 351). -/
theorem tendsto_merkleCollisionProbBirthday_two_pow :
    Tendsto (fun r : ℕ ↦ merkleCollisionProbBirthday (2 * r) (2 ^ r)) atTop
      (𝓝 (1 - (Real.exp 1)⁻¹)) := by
  simpa only [merkleCollisionProbBirthday_even_eq_standard] using
    tendsto_merkleCollisionProbStandard_two_pow

/-- Exact rational evaluation of Formula (5) at `m = 4, k = 2^{4/2} = 4` (Section 4.1, line 351):
`merkleCollisionProbBirthday 4 4 = 781 / 1024 > 0.63`. -/
theorem merkleCollisionProbBirthday_four_four :
    merkleCollisionProbBirthday 4 4 = 781 / 1024 ∧
      (63 : ℝ) / 100 < merkleCollisionProbBirthday 4 4 := by
  have h4 : merkleCollisionProbBirthday 4 4 = merkleCollisionProbStandard 2 4 :=
    merkleCollisionProbBirthday_even_eq_standard 2 4
  rw [h4, merkleCollisionProbStandard_eq_one_sub_pow]
  norm_num

/-! ### Exact Multi-Sample Merkle Path Birthday Identity and Lower Bound -/

/-- Exact connection between the multi-sample level-separated Merkle path collision probability
and `merkleCollisionProb`: for `s` distinct leaves along a path of length `k`, the collision
probability equals `merkleCollisionProb (birthdayCollisionProb m s) k` (i.e., substituting the
exact per-level birthday collision probability `q = birthdayCollisionProb m s` into Formula (1)). -/
theorem merklePathRootLevel_multi_collision_eq_merkleCollisionProb {D : Type*} [Fintype D]
    [DecidableEq D] (m k s : ℕ) (d : Fin s ↪ D) (path : Fin k → BitString m) :
    ((uniformOfFintype
      ((D → BitString m) × (Fin k → BitString m × BitString m → BitString m))).toOuterMeasure
        {H | ¬ Function.Injective (fun i ↦ merklePathRootLevel H.1 H.2 (d i) path)}).toReal =
      merkleCollisionProb (birthdayCollisionProb m s) k := by
  rw [merklePathRootLevel_multi_collision_prob m k s d path,
    merkleCollisionProb_eq_one_sub_pow, birthdayCollisionProb_eq_one_sub]
  ring

/-- Exponential lower bound on the multi-sample Merkle path collision probability: evaluating `s`
distinct leaves along a shared Merkle path of length `k` yields a root collision with probability
at least `1 - exp (-(k + 1) * s * (s - 1) / (2 · 2ᵐ))`. -/
theorem merklePathRootLevel_multi_collision_prob_lower_bound {D : Type*} [Fintype D]
    [DecidableEq D] (m k s : ℕ) (d : Fin s ↪ D) (path : Fin k → BitString m) :
    1 - Real.exp (-(((k + 1 : ℕ) : ℝ) * ((s : ℝ) * ((s : ℝ) - 1)) / (2 * (2 : ℝ) ^ m))) ≤
      ((uniformOfFintype
        ((D → BitString m) × (Fin k → BitString m × BitString m → BitString m))).toOuterMeasure
          {H | ¬ Function.Injective (fun i ↦ merklePathRootLevel H.1 H.2 (d i) path)}).toReal := by
  rw [merklePathRootLevel_multi_collision_prob m k s d path]
  have hnonneg : 0 ≤ birthdayNoCollisionProb m s := by
    rw [birthdayNoCollisionProb_eq_descFactorial]
    positivity
  have hpow : birthdayNoCollisionProb m s ^ (k + 1) ≤
      Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (2 : ℝ) ^ m))) ^ (k + 1) :=
    pow_le_pow_left₀ hnonneg (birthdayNoCollisionProb_le_exp m s) (k + 1)
  have hexp :
      Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (2 : ℝ) ^ m))) ^ (k + 1) =
        Real.exp (-(((k + 1 : ℕ) : ℝ) * ((s : ℝ) * ((s : ℝ) - 1)) / (2 * (2 : ℝ) ^ m))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linarith

end Papers.arxiv_2402_04367
