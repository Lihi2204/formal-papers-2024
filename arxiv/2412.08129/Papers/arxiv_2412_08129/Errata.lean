module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, V. Lalitha, "An
   Analysis of RPA Decoding of Reed-Muller Codes Over the BSC", arXiv:2412.08129 (v2),
   https://arxiv.org/abs/2412.08129v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_08129.HigherDimSubspaces

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2412_08129.SecondOrderAggregation

/-!
# Minimum-Weight Lower Bounds, Statement Discrepancy Counterexamples, and Repaired Bounds

This module formalizes exact singleton lower bounds on the Recursive Projection-Aggregation (RPA)
block-error probability over the binary symmetric channel, concrete real-carrier counterexamples
documenting statement discrepancies in the $k = r - 1$ specialization, and the sharp repaired
finite-length and asymptotic vanishing-error bounds for V. Arvind Rameshwar and V. Lalitha,
*An Analysis of RPA Decoding of Reed-Muller Codes Over the BSC* (`arXiv:2412.08129v2`), proved
under standard Lean axioms.

## Mathematical summary

In `higher-subspaces.tex` lines 175–206
of `arXiv:2412.08129v2`, specializing the higher-dimensional error bound (`thm_rpa_error_high`,
`main-result.tex` lines 68–75) to subspace dimension $k = r - 1$ has an omitted exponential
prefactor $2^{-r - 1 - k} = 2^{-2r}$ inside the exponential, and the accompanying proof step
(`higher-subspaces.tex` lines 189–192) asserts that
$\theta(k) = -\ln((1 - p^{(r - k - 1)}) / p^{(r - k - 1)}) \cdot 2^{-r - 1 - k}$ decreases with
$k \in [1, r - 1]$. Restoring the factor $2^{-2r}$ yields the sharp repaired finite-length bounds
(`cor_error_high_repaired`, `cor_error_high_rhoBar_repaired`), which continue to establish the
logarithmic-order vanishing-error conclusion (`cor_error_high_tendsto_zero`,
`higher-subspaces.tex` line 228 and `main-result.tex` line 76).

## Main declarations

* `rpaCodeErrorProb_ge_codeword_singleton`, `exists_codeword_hammingNorm_eq_minDist`,
  `rpaCodeErrorProb_ge_minDist_singleton`: exact nonzero-codeword and minimum-distance singleton
  lower bounds on `rpaCodeErrorProb`.
* `corErrorHighClaimedBound`, `rhoBarClaimed`, `counterexample_cor_error_high_first_display`,
  `counterexample_cor_error_high_second_display`, `counterexample_cor_error_high_minDist_eight`:
  printed expressions from `\label{cor:error-high}` and concrete counterexamples on `rmCode 4 3`,
  `rmCode 6 5`, and `rmCode 8 5` (minimum distance $8$).
* `thetaExp`, `thetaExp_not_antitone`: exponent coefficient $\theta(k)$ and strict increase from
  $k = 1$ to $k = 2$ at $r = 3$, $p = 1 / 100$.
* `cor_error_high_repaired`, `rhoBarRepaired`, `cor_error_high_rhoBar_repaired`,
  `cor_error_high_tendsto_zero`, `cor_error_high_repaired_lt_one_witness`: sharp repaired
  $k = r - 1$ bounds, asymptotic vanishing block-error probability for $r(m) \le \log_2(\bar{c}m)$
  ($0 < \bar{c} < c(p)$), and concrete non-vacuity witness.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators unitInterval

namespace Papers.arxiv_2412_08129

private lemma zmodTwo_eq_zero_or_one' (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]

/-! ### 1. Exact minimum-weight codeword error probability lower bound -/

private lemma bernoulliMeasure_singleton_toReal (p : unitInterval) (b : ZMod 2) :
    ((bernoulliMeasure (1 : ZMod 2) 0 p) {b}).toReal =
      if b ≠ 0 then (p : ℝ) else 1 - (p : ℝ) := by
  have hp : (unitInterval.toNNReal p : ENNReal) = ENNReal.ofReal (p : ℝ) :=
    ENNReal.ofReal_coe_nnreal.symm
  have hsp : (unitInterval.toNNReal (σ p) : ENNReal) = ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [← unitInterval.coe_symm_eq]; exact ENNReal.ofReal_coe_nnreal.symm
  rw [bernoulliMeasure_def]
  rcases zmodTwo_eq_zero_or_one' b with rfl | rfl
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _), hsp,
      ENNReal.toReal_ofReal (by linarith [p.2.2] : 0 ≤ 1 - (p : ℝ))]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [h10, Measure.dirac_apply' _ (measurableSet_singleton _), hp,
      ENNReal.toReal_ofReal p.2.1]

private lemma bscMeasure_real_singleton {m : ℕ} (p : unitInterval)
    (c : (Fin m → ZMod 2) → ZMod 2) :
    (bscMeasure m p).real {c} =
      (p : ℝ) ^ hammingNorm c * (1 - (p : ℝ)) ^ (2 ^ m - hammingNorm c) := by
  rw [Measure.real_def, bscMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [bernoulliMeasure_singleton_toReal, Finset.prod_ite, Finset.prod_const]
  have hpos_card : (Finset.univ.filter fun x : Fin m → ZMod 2 ↦ c x ≠ 0).card = hammingNorm c :=
    rfl
  have htot :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ) fun x : Fin m → ZMod 2 ↦ c x ≠ 0
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, hpos_card] at htot
  have hneg_card :
      (Finset.univ.filter fun x : Fin m → ZMod 2 ↦ ¬c x ≠ 0).card = 2 ^ m - hammingNorm c := by
    omega
  rw [hpos_card, hneg_card]

/-- Any nonzero codeword `c ∈ rmCode m r` contributes at least its exact BSC singleton probability
$p^{\mathrm{wt}(c)} (1 - p)^{2^m - \mathrm{wt}(c)}$ to the uniform-codeword RPA decoding error
probability `rpaCodeErrorProb m r k M_iter p`. -/
theorem rpaCodeErrorProb_ge_codeword_singleton {m r k : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hdvd : k ∣ r - 1) (M_iter : ℕ) (p : unitInterval)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ rmCode m r) (hc0 : c ≠ 0) :
    (p : ℝ) ^ hammingNorm c * (1 - (p : ℝ)) ^ (2 ^ m - hammingNorm c) ≤
      rpaCodeErrorProb m r k M_iter p := by
  rw [rpaCodeErrorProb_eq_zero hk hr hdvd p, rpaErrorProb_def, ← bscMeasure_real_singleton p c]
  refine measureReal_mono fun ν hν ↦ ?_
  rw [Set.mem_singleton_iff.mp hν]
  change rpaDecode m r k M_iter (0 + c) ≠ 0
  rw [rpaDecode_add_mem hk hr hdvd 0 hc, rpaDecode_zero, zero_add]
  exact hc0

/-- For every $r \le m$, the binary Reed–Muller code `rmCode m r` contains a nonzero codeword of
minimum Hamming weight $2^{m - r}$. -/
theorem exists_codeword_hammingNorm_eq_minDist {m r : ℕ} (hrm : r ≤ m) :
    ∃ c ∈ rmCode m r, c ≠ 0 ∧ hammingNorm c = 2 ^ (m - r) := by
  let E := (rmCode m r).toAddSubgroup
  have hdist : Set.hammingMinDist (E : Set ((Fin m → ZMod 2) → ZMod 2)) = 2 ^ (m - r) :=
    hammingMinDist_rmCode hrm
  have hE_ne : E ≠ ⊥ := fun hbot ↦ by
    have h0 : Set.hammingMinDist (E : Set ((Fin m → ZMod 2) → ZMod 2)) = 0 := by
      rw [hbot, AddSubgroup.coe_bot, Set.hammingMinDist_singleton]
    have hpos : 0 < 2 ^ (m - r) := Nat.pos_of_ne_zero (by positivity)
    omega
  obtain ⟨c, hc, hc0, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hE_ne
  exact ⟨c, hc, hc0, hwt.trans hdist⟩

/-- Minimum-distance singleton lower bound on `rpaCodeErrorProb m r k M_iter p`: for $1 \le k$,
$1 \le r \le m$, and $k \mid r - 1$, a noise vector equal to a minimum-weight codeword of
`rmCode m r` causes decoding failure with probability $p^{2^{m - r}} (1 - p)^{2^m - 2^{m - r}}$. -/
theorem rpaCodeErrorProb_ge_minDist_singleton {m r k : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hrm : r ≤ m) (hdvd : k ∣ r - 1) (M_iter : ℕ) (p : unitInterval) :
    (p : ℝ) ^ (2 ^ (m - r)) * (1 - (p : ℝ)) ^ (2 ^ m - 2 ^ (m - r)) ≤
      rpaCodeErrorProb m r k M_iter p := by
  obtain ⟨c, hc, hc0, hwt⟩ := exists_codeword_hammingNorm_eq_minDist hrm
  simpa only [hwt] using rpaCodeErrorProb_ge_codeword_singleton hk hr hdvd M_iter p hc hc0

/-! ### 2. Real-carrier counterexamples to the unprefactored $k = r - 1$ specialization -/

/-- The printed exponential upper-bound expression
$(2^m)^3 \cdot 2^{(m - r + 2)(r - 1) + 6} \exp(-\ln((1 - p) / p) \cdot 2^m \varepsilon^2)$ for the
$k = r - 1$ specialization without the $2^{-2r}$ exponential prefactor. -/
def corErrorHighClaimedBound (p : ℝ) (m r : ℕ) (ε : ℝ) : ℝ :=
  ((2 ^ m : ℝ) ^ 3) * ((2 : ℝ) ^ ((m - r + 2) * (r - 1) + 6)) *
    Real.exp (-Real.log ((1 - p) / p) * (2 ^ m : ℝ) * ε ^ 2)

/-- Definitional expansion of `corErrorHighClaimedBound`. -/
theorem corErrorHighClaimedBound_def (p : ℝ) (m r : ℕ) (ε : ℝ) :
    corErrorHighClaimedBound p m r ε =
      ((2 ^ m : ℝ) ^ 3) * ((2 : ℝ) ^ ((m - r + 2) * (r - 1) + 6)) *
        Real.exp (-Real.log ((1 - p) / p) * (2 ^ m : ℝ) * ε ^ 2) := by
  rfl

/-- The printed binary exponent expression
$(m - r + 2)(r - 1) - \frac{\delta \log_2 e}{16} \ln\left(\frac{1 - p}{p}\right) 2^m
(1 - 2p)^{2^{r + 1}} + 3m + 6$ for the $k = r - 1$ specialization. -/
def rhoBarClaimed (p : ℝ) (m r : ℕ) (δ : ℝ) : ℝ :=
  (((m - r + 2) * (r - 1) : ℕ) : ℝ) -
    (δ * Real.logb 2 (Real.exp 1) / 16) * Real.log ((1 - p) / p) * (2 ^ m : ℝ) *
      (1 - 2 * p) ^ (2 ^ (r + 1)) +
    3 * (m : ℝ) + 6

/-- Definitional expansion of `rhoBarClaimed`. -/
theorem rhoBarClaimed_def (p : ℝ) (m r : ℕ) (δ : ℝ) :
    rhoBarClaimed p m r δ =
      (((m - r + 2) * (r - 1) : ℕ) : ℝ) -
        (δ * Real.logb 2 (Real.exp 1) / 16) * Real.log ((1 - p) / p) * (2 ^ m : ℝ) *
          (1 - 2 * p) ^ (2 ^ (r + 1)) +
        3 * (m : ℝ) + 6 := by
  rfl

private lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : (1 - (d : ℝ) * x) * (1 - x) ≤ (1 - x) ^ d * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (d : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg d) (sq_nonneg x)
    rw [pow_succ, Nat.cast_succ]
    linarith [show (1 - (d : ℝ) * x) * (1 - x) = 1 - ((d : ℝ) + 1) * x + (d : ℝ) * x ^ 2 by ring]

/-- Concrete counterexample on `rmCode 4 3` ($m = 4$, $r = 3$, $k = r - 1 = 2$) showing that there
exist $p \in (0, 1 / 2)$ and $0 < \varepsilon < \eta(p^{(3 - 2)})$ for which the RPA block-error
probability `rpaCodeErrorProb 4 3 2 M_iter p` strictly exceeds `corErrorHighClaimedBound p 4 3 ε`
for every $M_{\mathrm{iter}} \ge 1$. -/
theorem counterexample_cor_error_high_first_display :
    ∃ (p : unitInterval) (ε : ℝ),
      (p : ℝ) ∈ Set.Ioo 0 (1 / 2) ∧
      0 < ε ∧ ε < eta (pIter (p : ℝ) (3 - 2)) ∧
      ∀ M_iter : ℕ, 1 ≤ M_iter →
        corErrorHighClaimedBound (p : ℝ) 4 3 ε < rpaCodeErrorProb 4 3 2 M_iter p := by
  have hp_lt_half : (1 / 2 : ℝ) ^ 30 < 1 / 2 := by
    simpa using pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (by decide : 1 < 30)
  obtain ⟨p, hp_val⟩ : ∃ p : unitInterval, (p : ℝ) = (1 / 2 : ℝ) ^ 30 :=
    ⟨⟨(1 / 2 : ℝ) ^ 30, ⟨by positivity, by linarith⟩⟩, rfl⟩
  let ε : ℝ := 7 / 16
  have hp0 : 0 < (p : ℝ) := by rw [hp_val]; positivity
  have hp2 : (p : ℝ) < 1 / 2 := by rwa [hp_val]
  have hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2) := ⟨hp0, hp2⟩
  have hε0 : 0 < ε := by norm_num
  have hp_le8 : (p : ℝ) ≤ 1 / 256 := by
    rw [hp_val]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide : 8 ≤ 30)).trans_eq
      (by norm_num)
  have hε1 : ε < eta (pIter (p : ℝ) (3 - 2)) := by
    rw [eta_pIter_eq]; dsimp [ε]
    have hbern := one_sub_mul_le_pow_real (x := 2 * (p : ℝ)) (by linarith) (2 ^ (3 - 2 + 1))
    norm_num at hbern ⊢; linarith
  refine ⟨p, ε, hp, hε0, hε1, fun M_iter _ ↦ ?_⟩
  have hlog_pos : 0 < Real.log ((1 - (p : ℝ)) / (p : ℝ)) :=
    Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  have hexp_le : Real.exp (-Real.log ((1 - (p : ℝ)) / (p : ℝ)) * (2 ^ 4 : ℝ) * ε ^ 2) ≤
      ((p : ℝ) / (1 - (p : ℝ))) ^ 3 := by
    have harg : -Real.log ((1 - (p : ℝ)) / (p : ℝ)) * (2 ^ 4 : ℝ) * ε ^ 2 ≤
        -(3 * Real.log ((1 - (p : ℝ)) / (p : ℝ))) := by
      dsimp [ε]; nlinarith
    refine (Real.exp_le_exp.mpr harg).trans_eq ?_
    rw [Real.exp_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_log (div_pos (by linarith) hp0), ← inv_pow, inv_div]
  have hdiv_le : (p : ℝ) / (1 - (p : ℝ)) ≤ (1 / 2 : ℝ) ^ 29 := by
    rw [div_le_iff₀ (by linarith)]
    have hsplit : (p : ℝ) = (1 / 2 : ℝ) ^ 29 * (1 / 2 : ℝ) := by rw [hp_val, pow_succ]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ 1 - (p : ℝ))
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 29)]
  have hub : corErrorHighClaimedBound (p : ℝ) 4 3 ε ≤ (1 / 2 : ℝ) ^ 63 := by
    rw [corErrorHighClaimedBound_def]
    have hpow3 : ((p : ℝ) / (1 - (p : ℝ))) ^ 3 ≤ ((1 / 2 : ℝ) ^ 29) ^ 3 :=
      pow_le_pow_left₀ (div_nonneg hp0.le (by linarith)) hdiv_le 3
    have h24 : ((2 ^ 4 : ℝ) ^ 3) * ((2 : ℝ) ^ ((4 - 3 + 2) * (3 - 1) + 6)) *
        (((1 / 2 : ℝ) ^ 29) ^ 3) = (1 / 2 : ℝ) ^ 63 := by
      rw [← pow_mul (1 / 2 : ℝ) 29 3,
        show (29 * 3 : ℕ) = 24 + 63 by decide, pow_add (1 / 2 : ℝ) 24 63,
        show ((2 ^ 4 : ℝ) ^ 3) * ((2 : ℝ) ^ ((4 - 3 + 2) * (3 - 1) + 6)) = (2 : ℝ) ^ 24 by
          rw [← pow_mul, ← pow_add],
        ← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul]
    exact (mul_le_mul_of_nonneg_left (hexp_le.trans hpow3) (by positivity)).trans_eq h24
  have hlb := rpaCodeErrorProb_ge_minDist_singleton (m := 4) (r := 3) (k := 2)
    (by decide) (by decide) (by decide) (dvd_refl _) M_iter p
  have h1p : (1 / 2 : ℝ) ≤ (1 - (p : ℝ)) ^ (2 ^ 4 - 2 ^ (4 - 3)) := by
    have hbern := one_sub_mul_le_pow_real (x := (p : ℝ)) (by linarith) (2 ^ 4 - 2 ^ (4 - 3))
    norm_num at hbern; linarith
  have hlb_num : (1 / 2 : ℝ) ^ 61 ≤ (p : ℝ) ^ (2 ^ (4 - 3)) *
      (1 - (p : ℝ)) ^ (2 ^ 4 - 2 ^ (4 - 3)) := by
    have h61 : (1 / 2 : ℝ) ^ 61 = (p : ℝ) ^ (2 ^ (4 - 3)) * (1 / 2 : ℝ) := by
      rw [hp_val, ← pow_mul, ← pow_succ]; exact congrArg _ rfl
    rw [h61]
    exact mul_le_mul_of_nonneg_left h1p (by positivity)
  have h63_61 : (1 / 2 : ℝ) ^ 63 < (1 / 2 : ℝ) ^ 61 :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by decide)
  exact (hub.trans_lt h63_61).trans_le (hlb_num.trans hlb)

private lemma logb_two_exp_one_mul_log_ge_at_two_pow_200 {p : ℝ}
    (hp_val : p = (1 / 2 : ℝ) ^ 200) :
    (199 : ℝ) ≤ Real.logb 2 (Real.exp 1) * Real.log ((1 - p) / p) ∧
      (15 / 16 : ℝ) ≤ (1 - 2 * p) ^ (2 ^ (5 + 1)) := by
  have hp_pos : 0 < p := by rw [hp_val]; positivity
  have hp_le11 : p ≤ 1 / 2048 := by
    rw [hp_val]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide : 11 ≤ 200)).trans_eq
      (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hratio : (2 : ℝ) ^ 199 ≤ (1 - p) / p := by
    rw [le_div_iff₀ hp_pos]
    have hmul : (2 : ℝ) ^ 199 * p = 1 / 2 := by
      rw [hp_val, show (200 : ℕ) = 199 + 1 by decide, pow_add (1 / 2 : ℝ) 199 1, pow_one,
        ← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul]
    linarith
  have hlog_ge : (199 : ℝ) * Real.log 2 ≤ Real.log ((1 - p) / p) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hratio
  refine ⟨?_, ?_⟩
  · rw [← Real.log_div_log, Real.log_exp]
    exact (le_div_iff₀ hlog2).mpr hlog_ge |>.trans_eq (by ring)
  · have hbern := one_sub_mul_le_pow_real (x := 2 * p) (by linarith) (2 ^ (5 + 1))
    norm_num at hbern ⊢; linarith

/-- Concrete counterexample on `rmCode 6 5` ($m = 6$, $r = 5$, $k = r - 1 = 4$) showing that there
exist $p \in (0, 1 / 2)$ and $\delta \in (0, 1)$ for which the RPA block-error probability
`rpaCodeErrorProb 6 5 4 M_iter p` strictly exceeds $2^{\overline{\rho}_6(5, \delta)}$ (`2 ^
rhoBarClaimed p 6 5 δ`) for every $M_{\mathrm{iter}} \ge 1$. -/
theorem counterexample_cor_error_high_second_display :
    ∃ (p : unitInterval) (δ : ℝ),
      (p : ℝ) ∈ Set.Ioo 0 (1 / 2) ∧
      δ ∈ Set.Ioo 0 1 ∧
      ∀ M_iter : ℕ, 1 ≤ M_iter →
        (2 : ℝ) ^ rhoBarClaimed (p : ℝ) 6 5 δ < rpaCodeErrorProb 6 5 4 M_iter p := by
  have hp_lt_half : (1 / 2 : ℝ) ^ 200 < 1 / 2 := by
    simpa using pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (by decide : 1 < 200)
  obtain ⟨p, hp_val⟩ : ∃ p : unitInterval, (p : ℝ) = (1 / 2 : ℝ) ^ 200 :=
    ⟨⟨(1 / 2 : ℝ) ^ 200, ⟨by positivity, by linarith⟩⟩, rfl⟩
  let δ : ℝ := 3 / 4
  have hp0 : 0 < (p : ℝ) := by rw [hp_val]; positivity
  have hp2 : (p : ℝ) < 1 / 2 := by rwa [hp_val]
  have hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2) := ⟨hp0, hp2⟩
  obtain ⟨hlog, hpow64⟩ := logb_two_exp_one_mul_log_ge_at_two_pow_200 hp_val
  refine ⟨p, δ, hp, by dsimp [δ]; constructor <;> norm_num, fun M_iter _ ↦ ?_⟩
  have hrho_lt : rhoBarClaimed (p : ℝ) 6 5 δ < -462 := by
    rw [rhoBarClaimed_def]; dsimp [δ]
    have hprod : (199 : ℝ) * (15 / 16) ≤
        (Real.logb 2 (Real.exp 1) * Real.log ((1 - (p : ℝ)) / (p : ℝ))) *
          (1 - 2 * (p : ℝ)) ^ (2 ^ (5 + 1)) :=
      mul_le_mul hlog hpow64 (by norm_num) (by linarith)
    norm_num at hprod ⊢; linarith
  have hrpow_lt : (2 : ℝ) ^ rhoBarClaimed (p : ℝ) 6 5 δ < (1 / 2 : ℝ) ^ 462 :=
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hrho_lt).trans_eq (by
      rw [show (-462 : ℝ) = -((462 : ℕ) : ℝ) by norm_num, Real.rpow_neg two_pos.le,
        Real.rpow_natCast, ← inv_pow, one_div])
  have hlb := rpaCodeErrorProb_ge_minDist_singleton (m := 6) (r := 5) (k := 4)
    (by decide) (by decide) (by decide) (dvd_refl _) M_iter p
  have h1p : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) := by linarith
  have hlb_num : (1 / 2 : ℝ) ^ 462 ≤
      (p : ℝ) ^ (2 ^ (6 - 5)) * (1 - (p : ℝ)) ^ (2 ^ 6 - 2 ^ (6 - 5)) := by
    calc (1 / 2 : ℝ) ^ 462
        = ((1 / 2 : ℝ) ^ 200) ^ (2 ^ (6 - 5)) * (1 / 2 : ℝ) ^ (2 ^ 6 - 2 ^ (6 - 5)) := by
          rw [← pow_mul, ← pow_add]; exact congrArg _ rfl
      _ ≤ (p : ℝ) ^ (2 ^ (6 - 5)) * (1 - (p : ℝ)) ^ (2 ^ 6 - 2 ^ (6 - 5)) := by
          rw [← hp_val]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1p _) (by positivity)
  exact hrpow_lt.trans_le (hlb_num.trans hlb)

/-- Concrete higher-distance counterexample on `rmCode 8 5` ($m = 8$, $r = 5$, $k = r - 1 = 4$),
which has minimum Hamming distance $8$, showing that `rpaCodeErrorProb 8 5 4 M_iter p` strictly
exceeds `2 ^ rhoBarClaimed p 8 5 δ` for suitable $p \in (0, 1 / 2)$ and $\delta \in (0, 1)$ across
all $M_{\mathrm{iter}} \ge 1$. -/
theorem counterexample_cor_error_high_minDist_eight :
    Set.hammingMinDist (rmCode 8 5 : Set ((Fin 8 → ZMod 2) → ZMod 2)) = 8 ∧
      ∃ (p : unitInterval) (δ : ℝ),
        (p : ℝ) ∈ Set.Ioo 0 (1 / 2) ∧
        δ ∈ Set.Ioo 0 1 ∧
        ∀ M_iter : ℕ, 1 ≤ M_iter →
          (2 : ℝ) ^ rhoBarClaimed (p : ℝ) 8 5 δ < rpaCodeErrorProb 8 5 4 M_iter p := by
  refine ⟨hammingMinDist_rmCode (m := 8) (r := 5) (by decide), ?_⟩
  have hp_lt_half : (1 / 2 : ℝ) ^ 200 < 1 / 2 := by
    simpa using pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (by decide : 1 < 200)
  obtain ⟨p, hp_val⟩ : ∃ p : unitInterval, (p : ℝ) = (1 / 2 : ℝ) ^ 200 :=
    ⟨⟨(1 / 2 : ℝ) ^ 200, ⟨by positivity, by linarith⟩⟩, rfl⟩
  let δ : ℝ := 3 / 4
  have hp0 : 0 < (p : ℝ) := by rw [hp_val]; positivity
  have hp2 : (p : ℝ) < 1 / 2 := by rwa [hp_val]
  have hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2) := ⟨hp0, hp2⟩
  obtain ⟨hlog, hpow64⟩ := logb_two_exp_one_mul_log_ge_at_two_pow_200 hp_val
  refine ⟨p, δ, hp, by dsimp [δ]; constructor <;> norm_num, fun M_iter _ ↦ ?_⟩
  have hrho_lt : rhoBarClaimed (p : ℝ) 8 5 δ < -1848 := by
    rw [rhoBarClaimed_def]; dsimp [δ]
    have hprod : (199 : ℝ) * (15 / 16) ≤
        (Real.logb 2 (Real.exp 1) * Real.log ((1 - (p : ℝ)) / (p : ℝ))) *
          (1 - 2 * (p : ℝ)) ^ (2 ^ (5 + 1)) :=
      mul_le_mul hlog hpow64 (by norm_num) (by linarith)
    norm_num at hprod ⊢; linarith
  have hrpow_lt : (2 : ℝ) ^ rhoBarClaimed (p : ℝ) 8 5 δ < (1 / 2 : ℝ) ^ 1848 :=
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hrho_lt).trans_eq (by
      rw [show (-1848 : ℝ) = -((1848 : ℕ) : ℝ) by norm_num, Real.rpow_neg two_pos.le,
        Real.rpow_natCast, ← inv_pow, one_div])
  have hlb := rpaCodeErrorProb_ge_minDist_singleton (m := 8) (r := 5) (k := 4)
    (by decide) (by decide) (by decide) (dvd_refl _) M_iter p
  have h1p : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) := by linarith
  have hlb_num : (1 / 2 : ℝ) ^ 1848 ≤
      (p : ℝ) ^ (2 ^ (8 - 5)) * (1 - (p : ℝ)) ^ (2 ^ 8 - 2 ^ (8 - 5)) := by
    calc (1 / 2 : ℝ) ^ 1848
        = ((1 / 2 : ℝ) ^ 200) ^ (2 ^ (8 - 5)) * (1 / 2 : ℝ) ^ (2 ^ 8 - 2 ^ (8 - 5)) := by
          rw [← pow_mul, ← pow_add]; exact congrArg _ rfl
      _ ≤ (p : ℝ) ^ (2 ^ (8 - 5)) * (1 - (p : ℝ)) ^ (2 ^ 8 - 2 ^ (8 - 5)) := by
          rw [← hp_val]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1p _) (by positivity)
  exact hrpow_lt.trans_le (hlb_num.trans hlb)

/-- Subspace-dimension exponent coefficient
$\theta(k) = -\ln\left(\frac{1 - p^{(r - k - 1)}}{p^{(r - k - 1)}}\right) \cdot 2^{-r - 1 - k}$
governing the exponential decay rate in `thm_rpa_error_high`. -/
def thetaExp (p : ℝ) (r k : ℕ) : ℝ :=
  -Real.log ((1 - pIter p (r - k - 1)) / pIter p (r - k - 1)) *
    (2 : ℝ) ^ (-(r : ℤ) - 1 - (k : ℤ))

/-- Definitional expansion of `thetaExp`. -/
theorem thetaExp_def (p : ℝ) (r k : ℕ) :
    thetaExp p r k =
      -Real.log ((1 - pIter p (r - k - 1)) / pIter p (r - k - 1)) *
        (2 : ℝ) ^ (-(r : ℤ) - 1 - (k : ℤ)) := by
  rfl

/-- At $r = 3$ and $p = 1 / 100 \in (0, 1 / 2)$, the coefficient `thetaExp p 3 k` strictly
increases from $k = 1$ to $k = 2$, and hence is not antitone on $[1, r - 1]$. -/
theorem thetaExp_not_antitone :
    (1 / 100 : ℝ) ∈ Set.Ioo 0 (1 / 2) ∧
      thetaExp (1 / 100) 3 1 < thetaExp (1 / 100) 3 2 ∧
      ¬AntitoneOn (thetaExp (1 / 100) 3) (Set.Icc 1 (3 - 1)) := by
  have hp : (1 / 100 : ℝ) ∈ Set.Ioo 0 (1 / 2) := by constructor <;> norm_num
  have hlt : thetaExp (1 / 100) 3 1 < thetaExp (1 / 100) 3 2 := by
    rw [thetaExp_def, thetaExp_def]
    have hp1 : (1 - pIter (1 / 100 : ℝ) (3 - 1 - 1)) / pIter (1 / 100 : ℝ) (3 - 1 - 1) =
        4901 / 99 := by
      rw [show 3 - 1 - 1 = 1 by rfl, pIter_one]; norm_num
    have hp2 : (1 - pIter (1 / 100 : ℝ) (3 - 2 - 1)) / pIter (1 / 100 : ℝ) (3 - 2 - 1) = 99 := by
      rw [show 3 - 2 - 1 = 0 by rfl, pIter_zero]; norm_num
    rw [hp1, hp2]
    push_cast
    have hz1 : (2 : ℝ) ^ (-5 : ℤ) = 1 / 32 := by norm_num
    have hz2 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
    rw [hz1, hz2]
    have hlog : Real.log 99 < 2 * Real.log (4901 / 99) := by
      have h2 : 2 * Real.log (4901 / 99 : ℝ) = Real.log ((4901 / 99 : ℝ) ^ 2) := by
        rw [Real.log_pow]; norm_num
      rw [h2]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  refine ⟨hp, hlt, fun hant ↦ ?_⟩
  have hle := hant (by simp : 1 ∈ Set.Icc 1 (3 - 1)) (by simp : 2 ∈ Set.Icc 1 (3 - 1)) (by decide)
  linarith

/-! ### 3. Sharp repaired $k = r - 1$ bounds and logarithmic-order vanishing error -/

/-- Repaired finite-length block-error upper bound for $(r - 1)$-dimensional subspace RPA decoding
of `rmCode m r` ($2 \le r \le m$, $1 \le M_{\mathrm{iter}}$) over $\mathrm{BSC}(p)$ ($p \in (0, 1 /
2)$) with $0 < \varepsilon < \eta(p^{(r - 2)})$, retaining the $2^{-2r}$ factor inside the
exponential. -/
theorem cor_error_high_repaired {m r M_iter : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) (hM : 1 ≤ M_iter)
    (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < eta (pIter (p : ℝ) (r - 2))) :
    rpaCodeErrorProb m r (r - 1) M_iter p ≤
      ((2 ^ m : ℝ) ^ 3) * ((2 : ℝ) ^ ((m - r + 2) * (r - 1) + 6)) *
        Real.exp (-Real.log ((1 - (p : ℝ)) / (p : ℝ)) *
          (2 : ℝ) ^ (-2 * (r : ℤ)) * (2 ^ m : ℝ) * ε ^ 2) := by
  have hmain := thm_rpa_error_high (k := r - 1) (by omega) hr hrm (dvd_refl _) hM p hp hε0 hε1
  rw [Nat.div_self (by omega), pow_one, show r - (r - 1) - 1 = 0 by omega, pIter_zero,
    show -(r : ℤ) - 1 - ((r - 1 : ℕ) : ℤ) = -2 * (r : ℤ) by omega] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have hnsub : (nSubspaces (r - 1) m : ℝ) ≤ (2 : ℝ) ^ ((m - r + 2) * (r - 1)) := by
    rw [show m - r + 2 = m - (r - 1) + 1 by omega]
    exact_mod_cast nSubspaces_le_pow (k := r - 1) (m := m) (by omega)
  calc 64 * ((2 ^ m : ℝ) ^ 3) * (nSubspaces (r - 1) m : ℝ)
      ≤ 64 * ((2 ^ m : ℝ) ^ 3) * ((2 : ℝ) ^ ((m - r + 2) * (r - 1))) :=
        mul_le_mul_of_nonneg_left hnsub (by positivity)
    _ = ((2 ^ m : ℝ) ^ 3) * ((2 : ℝ) ^ ((m - r + 2) * (r - 1) + 6)) := by
        rw [pow_add]; norm_num; ring

/-- Repaired binary exponent $\overline{\rho}_m^{\mathrm{rep}}(r, \delta)$ obtained by setting
$\varepsilon = \sqrt{\delta}\,\eta(p^{(r - 2)})$ in `cor_error_high_repaired`. -/
def rhoBarRepaired (p : ℝ) (m r : ℕ) (δ : ℝ) : ℝ :=
  (((m - r + 2) * (r - 1) : ℕ) : ℝ) -
    δ * Real.logb 2 (Real.exp 1) * Real.log ((1 - p) / p) *
      (2 : ℝ) ^ ((m : ℤ) - 2 * (r : ℤ) - 2) * (1 - 2 * p) ^ (2 ^ r) +
    3 * (m : ℝ) + 6

/-- Definitional expansion of `rhoBarRepaired`. -/
theorem rhoBarRepaired_def (p : ℝ) (m r : ℕ) (δ : ℝ) :
    rhoBarRepaired p m r δ =
      (((m - r + 2) * (r - 1) : ℕ) : ℝ) -
        δ * Real.logb 2 (Real.exp 1) * Real.log ((1 - p) / p) *
          (2 : ℝ) ^ ((m : ℤ) - 2 * (r : ℤ) - 2) * (1 - 2 * p) ^ (2 ^ r) +
        3 * (m : ℝ) + 6 := by
  rfl

/-- Repaired base-$2$ exponential block-error bound
$P_{\mathrm{err}}(\mathrm{RM}(m, r)) \le 2^{\overline{\rho}_m^{\mathrm{rep}}(r, \delta)}$ for
$(r - 1)$-dimensional subspace RPA decoding across all $2 \le r \le m$, $1 \le M_{\mathrm{iter}}$,
$p \in (0, 1 / 2)$, and $\delta \in (0, 1)$. -/
theorem cor_error_high_rhoBar_repaired {m r M_iter : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m)
    (hM : 1 ≤ M_iter) (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) :
    rpaCodeErrorProb m r (r - 1) M_iter p ≤ (2 : ℝ) ^ rhoBarRepaired (p : ℝ) m r δ := by
  let η₀ := eta (pIter (p : ℝ) (r - 2))
  have hη_eq : η₀ = (1 - 2 * (p : ℝ)) ^ (2 ^ (r - 1)) / 2 := by
    dsimp [η₀]; rw [eta_pIter_eq, show r - 2 + 1 = r - 1 by omega]
  have hη_pos : 0 < η₀ := by
    rw [hη_eq]; exact div_pos (pow_pos (by linarith [hp.2]) _) two_pos
  let ε := Real.sqrt δ * η₀
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ.1
  have hsqrt_lt : Real.sqrt δ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hδ.1.le hδ.2
  have hε0 : 0 < ε := mul_pos hsqrt_pos hη_pos
  have hε1 : ε < eta (pIter (p : ℝ) (r - 2)) := by
    dsimp [ε, η₀]; nlinarith
  refine (cor_error_high_repaired hr hrm hM p hp hε0 hε1).trans_eq ?_
  have hε_sq : ε ^ 2 = (δ / 4) * (1 - 2 * (p : ℝ)) ^ (2 ^ r) := by
    dsimp [ε]
    rw [mul_pow, Real.sq_sqrt hδ.1.le, hη_eq, div_pow, ← pow_mul,
      show 2 ^ (r - 1) * 2 = 2 ^ r by rw [← pow_succ, show r - 1 + 1 = r by omega]]
    ring
  have hzpow : (2 : ℝ) ^ (-2 * (r : ℤ)) * (2 ^ m : ℝ) * (1 / 4 : ℝ) =
      (2 : ℝ) ^ ((m : ℤ) - 2 * (r : ℤ) - 2) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, ← zpow_natCast (2 : ℝ) m,
      ← zpow_add₀ two_pos.ne', ← zpow_add₀ two_pos.ne']
    congr 1; omega
  have hexp_rpow (X : ℝ) : Real.exp X = (2 : ℝ) ^ (Real.logb 2 (Real.exp 1) * X) := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.log_div_log, Real.log_exp]
    congr 1; field_simp [(Real.log_pos one_lt_two).ne']
  have hp1 : ((2 ^ m : ℝ) ^ 3) = (2 : ℝ) ^ (3 * (m : ℝ)) := by
    rw [← pow_mul', ← Real.rpow_natCast]; push_cast; rfl
  have hp2 : ((2 : ℝ) ^ ((m - r + 2) * (r - 1) + 6)) =
      (2 : ℝ) ^ ((((m - r + 2) * (r - 1) : ℕ) : ℝ) + 6) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [hp1, hp2, hexp_rpow, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, hε_sq]
  congr 1
  rw [rhoBarRepaired_def, ← hzpow]
  ring

/-- Concrete non-vacuity witness on `rmCode 20 3` with $(r - 1)$-dimensional ($2$-dimensional)
subspaces, $M_{\mathrm{iter}} = 1$, $p = 1 / 10$, and $\delta = 1 / 2$, confirming that the
repaired bound `2 ^ rhoBarRepaired p 20 3 (1 / 2)` is strictly less than $1$. -/
theorem cor_error_high_repaired_lt_one_witness :
    ∃ p : unitInterval,
      (p : ℝ) = 1 / 10 ∧ (p : ℝ) ∈ Set.Ioo 0 (1 / 2) ∧
      rpaCodeErrorProb 20 3 2 1 p ≤ (2 : ℝ) ^ rhoBarRepaired (p : ℝ) 20 3 (1 / 2) ∧
      (2 : ℝ) ^ rhoBarRepaired (p : ℝ) 20 3 (1 / 2) < 1 := by
  let p : unitInterval := ⟨1 / 10, by constructor <;> norm_num⟩
  have hp_val : (p : ℝ) = 1 / 10 := rfl
  have hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2) := by rw [hp_val]; constructor <;> norm_num
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  refine ⟨p, hp_val, hp,
    cor_error_high_rhoBar_repaired (by decide) (by decide) le_rfl p hp hδ, ?_⟩
  have hlog9 : (3 : ℝ) ≤ Real.logb 2 (Real.exp 1) * Real.log ((1 - (p : ℝ)) / (p : ℝ)) := by
    rw [hp_val, ← Real.log_div_log, Real.log_exp]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hle : (3 : ℝ) * Real.log 2 ≤ Real.log ((1 - (1 / 10 : ℝ)) / (1 / 10 : ℝ)) := by
      have h89 : (2 : ℝ) ^ 3 ≤ (1 - (1 / 10 : ℝ)) / (1 / 10 : ℝ) := by norm_num
      simpa [Real.log_pow] using Real.log_le_log (by positivity) h89
    exact ((le_div_iff₀ hlog2).mpr hle).trans_eq (by ring)
  have hrho_neg : rhoBarRepaired (p : ℝ) 20 3 (1 / 2) < 0 := by
    have hcoeff : (340 : ℝ) <
        (1 / 2 : ℝ) * (2 : ℝ) ^ (((20 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ) - 2) *
          (1 - 2 * (p : ℝ)) ^ (2 ^ 3) := by
      rw [hp_val]; norm_num
    rw [rhoBarRepaired_def]
    have hrew : (1 / 2 : ℝ) * Real.logb 2 (Real.exp 1) *
        Real.log ((1 - (p : ℝ)) / (p : ℝ)) *
        (2 : ℝ) ^ (((20 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ) - 2) *
        (1 - 2 * (p : ℝ)) ^ (2 ^ 3) =
        (Real.logb 2 (Real.exp 1) * Real.log ((1 - (p : ℝ)) / (p : ℝ))) *
          ((1 / 2 : ℝ) * (2 : ℝ) ^ (((20 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ) - 2) *
            (1 - 2 * (p : ℝ)) ^ (2 ^ 3)) := by ring
    rw [hrew]
    have h1 : (((20 - 3 + 2) * (3 - 1) : ℕ) : ℝ) + 3 * ((20 : ℕ) : ℝ) + 6 = 104 := by norm_num
    nlinarith
  exact (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hrho_neg).trans_eq (Real.rpow_zero 2)

/-- Asymptotic vanishing block-error probability of $(r(m) - 1)$-dimensional subspace RPA decoding
along any order sequence $r : \mathbb{N} \to \mathbb{N}$ eventually satisfying $2 \le r(m)$ and
$r(m) \le \log_2(\bar{c} m)$ for some $0 < \bar{c} < c(p)$. -/
theorem cor_error_high_tendsto_zero {M_iter : ℕ} (hM : 1 ≤ M_iter) (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {cBar : ℝ} (hc0 : 0 < cBar)
    (hc1 : cBar < cParam (p : ℝ)) (r : ℕ → ℕ)
    (hr2 : ∀ᶠ m in Filter.atTop, 2 ≤ r m)
    (hr_log : ∀ᶠ m in Filter.atTop, (r m : ℝ) ≤ Real.logb 2 (cBar * (m : ℝ))) :
    Filter.Tendsto (fun m ↦ rpaCodeErrorProb m (r m) (r m - 1) M_iter p)
      Filter.atTop (nhds 0) := by
  let u := 1 - 2 * (p : ℝ)
  have hu0 : 0 < u := by dsimp [u]; linarith [hp.2]
  have hu1 : u < 1 := by dsimp [u]; linarith [hp.1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog1u : 0 < Real.log (1 / u) := Real.log_pos ((one_lt_div hu0).mpr hu1)
  have hcP : 0 < cParam (p : ℝ) := cParam_pos hp
  let α := cBar / cParam (p : ℝ)
  have hα1 : α < 1 := (div_lt_one hcP).mpr hc1
  let b := (1 - α) * Real.log 2
  have hb : 0 < b := mul_pos (by linarith) hlog2
  let R := Real.exp b
  have hR1 : 1 < R := Real.one_lt_exp_iff.mpr hb
  let Lp := (1 / 2 : ℝ) * Real.logb 2 (Real.exp 1) * Real.log ((1 - (p : ℝ)) / (p : ℝ))
  have hLp : 0 < Lp := by
    dsimp [Lp]; rw [← Real.log_div_log, Real.log_exp]
    have hlog_odds : 0 < Real.log ((1 - (p : ℝ)) / (p : ℝ)) :=
      Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))
    positivity
  have h_exp4 : ∀ᶠ m : ℕ in Filter.atTop,
      44 * cBar ^ 2 * (m : ℝ) ^ 4 ≤ Lp * Real.exp (b * (m : ℝ)) := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 4 hR1
    filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < Lp / (44 * cBar ^ 2)))] with
      m hm
    have hRm : (0 : ℝ) < R ^ m := pow_pos (Real.exp_pos b) m
    have hm' := (div_lt_iff₀ hRm).mp hm
    have hRm_eq : R ^ m = Real.exp (b * (m : ℝ)) := by
      dsimp [R]; rw [← Real.exp_nat_mul, mul_comm]
    rw [hRm_eq] at hm'
    have hpos44 : (0 : ℝ) < 44 * cBar ^ 2 := by positivity
    calc 44 * cBar ^ 2 * (m : ℝ) ^ 4
        ≤ 44 * cBar ^ 2 * (Lp / (44 * cBar ^ 2) * Real.exp (b * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hm'.le hpos44.le
      _ = Lp * Real.exp (b * (m : ℝ)) := by field_simp [hpos44.ne']
  have h_exp1 : ∀ᶠ m : ℕ in Filter.atTop, cBar * (m : ℝ) ≤ (2 : ℝ) ^ m := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)
    filter_upwards [ht.eventually (gt_mem_nhds (inv_pos.mpr hc0))] with m hm
    simp only [pow_one] at hm
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
    calc cBar * (m : ℝ)
        ≤ cBar * (cBar⁻¹ * (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left ((div_lt_iff₀ h2m).mp hm).le hc0.le
      _ = (2 : ℝ) ^ m := by rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  have h_cm : ∀ᶠ m : ℕ in Filter.atTop, 1 ≤ cBar * (m : ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc0).eventually (eventually_ge_atTop 1)
  have hev : ∀ᶠ m in Filter.atTop,
      0 ≤ rpaCodeErrorProb m (r m) (r m - 1) M_iter p ∧
        rpaCodeErrorProb m (r m) (r m - 1) M_iter p ≤ (1 / 2 : ℝ) ^ m := by
    filter_upwards [Filter.eventually_ge_atTop 1, hr2, hr_log, h_cm, h_exp1, h_exp4] with
      m hm1 hr2m hrlogm hcm hcm_le_2m hexp4
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hnonneg : 0 ≤ rpaCodeErrorProb m (r m) (r m - 1) M_iter p := by
      rw [rpaCodeErrorProb_eq_zero (by omega) (by omega) (dvd_refl _) p, rpaErrorProb_def]
      exact measureReal_nonneg
    refine ⟨hnonneg, ?_⟩
    have hcm_pos : 0 < cBar * (m : ℝ) := by linarith
    have h2r_le : (2 : ℝ) ^ (r m) ≤ cBar * (m : ℝ) := by
      rw [← Real.rpow_natCast]
      exact ((Real.rpow_le_rpow_left_iff one_lt_two).mpr hrlogm).trans_eq
        (Real.rpow_logb two_pos (by norm_num) hcm_pos)
    have h2m_exp : Real.exp (Real.log 2 * (m : ℝ)) = (2 : ℝ) ^ m := by
      rw [← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
    have hrm_le_m : r m ≤ m := (pow_le_pow_iff_right₀ one_lt_two).mp (h2r_le.trans hcm_le_2m)
    have hu_pow_ge : Real.exp (-α * Real.log 2 * (m : ℝ)) ≤ u ^ (2 ^ (r m)) := by
      have hexp_le : (((2 ^ (r m) : ℕ) : ℝ)) ≤ cBar * (m : ℝ) := by simpa using h2r_le
      have hlog_u : Real.log u * (cBar * (m : ℝ)) = -α * Real.log 2 * (m : ℝ) := by
        have h1u_eq : Real.log u = -Real.log (1 / u) := by
          rw [Real.log_div one_ne_zero hu0.ne', Real.log_one, zero_sub, neg_neg]
        dsimp [α]; rw [cParam_def, show 1 - 2 * (p : ℝ) = u from rfl, h1u_eq]
        field_simp [hlog2.ne', hlog1u.ne']
      calc Real.exp (-α * Real.log 2 * (m : ℝ))
          = u ^ (cBar * (m : ℝ)) := by rw [Real.rpow_def_of_pos hu0, hlog_u]
        _ ≤ u ^ (((2 ^ (r m) : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hu0 hu1.le hexp_le
        _ = u ^ (2 ^ (r m)) := Real.rpow_natCast u _
    have hzpow_eq : (2 : ℝ) ^ ((m : ℤ) - 2 * (r m : ℤ) - 2) =
        (2 : ℝ) ^ m / (4 * ((2 : ℝ) ^ (r m)) ^ 2) := by
      have hden : (4 * ((2 : ℝ) ^ (r m)) ^ 2 : ℝ) = (2 : ℝ) ^ ((2 * (r m : ℤ) + 2 : ℤ)) := by
        rw [show (2 * (r m : ℤ) + 2 : ℤ) = (((2 * r m + 2 : ℕ) : ℤ)) by omega, zpow_natCast,
          pow_add, pow_mul']; ring
      rw [hden, ← zpow_natCast (2 : ℝ) m, ← zpow_sub₀ two_pos.ne']
      congr 1; omega
    have hneg_term_ge : 11 * (m : ℝ) ^ 2 ≤
        Lp * (2 : ℝ) ^ ((m : ℤ) - 2 * (r m : ℤ) - 2) * u ^ (2 ^ (r m)) := by
      have hden_le : 4 * ((2 : ℝ) ^ (r m)) ^ 2 ≤ 4 * cBar ^ 2 * (m : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) h2r_le 2
        nlinarith
      have hnum_eq : (2 : ℝ) ^ m * Real.exp (-α * Real.log 2 * (m : ℝ)) =
          Real.exp (b * (m : ℝ)) := by
        rw [← h2m_exp, ← Real.exp_add]; congr 1; dsimp [b]; ring
      have hprod_ge : Real.exp (b * (m : ℝ)) / (4 * cBar ^ 2 * (m : ℝ) ^ 2) ≤
          (2 : ℝ) ^ ((m : ℤ) - 2 * (r m : ℤ) - 2) * u ^ (2 ^ (r m)) := by
        rw [hzpow_eq, div_mul_eq_mul_div, ← hnum_eq]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu_pow_ge (by positivity)) (by positivity))
      have h11 : 11 * (m : ℝ) ^ 2 ≤
          Lp * (Real.exp (b * (m : ℝ)) / (4 * cBar ^ 2 * (m : ℝ) ^ 2)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith [show 11 * (m : ℝ) ^ 2 * (4 * cBar ^ 2 * (m : ℝ) ^ 2) =
          44 * cBar ^ 2 * (m : ℝ) ^ 4 by ring]
      exact h11.trans ((mul_le_mul_of_nonneg_left hprod_ge hLp.le).trans_eq (by ring))
    have hpoly_le : (((m - r m + 2) * (r m - 1) : ℕ) : ℝ) + 3 * (m : ℝ) + 6 ≤
        10 * (m : ℝ) ^ 2 := by
      have hnat : (m - r m + 2) * (r m - 1) ≤ m * m :=
        Nat.mul_le_mul (by omega) (by omega)
      have hcast : (((m - r m + 2) * (r m - 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
        simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hnat
      nlinarith
    have hrho_le : rhoBarRepaired (p : ℝ) m (r m) (1 / 2) ≤ -(m : ℝ) := by
      rw [rhoBarRepaired_def]
      change (((m - r m + 2) * (r m - 1) : ℕ) : ℝ) -
        Lp * (2 : ℝ) ^ ((m : ℤ) - 2 * (r m : ℤ) - 2) * u ^ (2 ^ (r m)) + 3 * (m : ℝ) + 6 ≤
        -(m : ℝ)
      nlinarith
    have hδ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
    refine (cor_error_high_rhoBar_repaired hr2m hrm_le_m hM p hp hδ).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le one_lt_two.le hrho_le).trans_eq ?_
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← inv_pow, one_div]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

end Papers.arxiv_2412_08129

end
