module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13368.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2409_13368.CesaroDecomposition
import Papers.arxiv_2409_13368.CesaroPerron
import Papers.arxiv_2409_13368.ShortIntervalMean

/-!
# Granville's Unconditional Formula for `S_k(X)` (`§4`, Step 1)

This module formalizes Granville's unconditional explicit asymptotic formula `\eqref{S-B}` in
Section 4 (Step 1) of Thi Thu Nguyen, *Goldbach representations with several primes*
(`arXiv:2409.13368v1`, §4), without assuming the Riemann Hypothesis:

* `zetaZeroCoeff_term_eq_goldbachZeroTerm`, `summable_zetaZeroCoeff_term`, and
  `tsum_zetaZeroCoeff_term_eq_ofReal_goldbachZeroSum`: termwise equivalence between Granville's
  residue terms `r_k(ρ) X^{ρ + k - 1} / (ρ + k - 1)` and `goldbachZeroTerm k X i`, absolute
  summability for `k ≥ 2` and `X > 0`, and identification of the complex series with
  `(goldbachZeroSum k X : ℂ)`.
* `exists_abs_goldbachAverage_sub_granville_le`: unconditional bound
  `|S_k(X) - (X^k / k! + H_k(X))| ≤ C * X^{k - 2 + (4B + 2) / 3 + η}` for all `k ≥ 2`, `η > 0`,
  and `X ≥ 1`, where `B = zetaZeroSup`, proved by strong induction on `k` combining the dyadic
  average of the inclusion-exclusion identity `\eqref{tong S_k}`, the general-`B` circle-integral
  bound `exists_norm_intervalMean_circle_integral_le_general`, and a continuous-exponent Cesàro
  integration step on iterated Goldbach sums `T_j(X, m)`.
* `goldbachAverage_eq_granville_ofReal` and `exists_norm_goldbachAverage_sub_granville_le`:
  complex-valued decomposition and norm bound written directly in terms of
  `∑' i, zetaZeroCoeff k (Complex.zetaZeroVal i) * X^{ρ_i + k - 1} / (ρ_i + k - 1)`.

* **Source correspondence** (`arXiv:2409.13368v1`): Section 4 (Step 1) unconditional Granville
  asymptotic formula `\eqref{S-B}` and residue terms `r_k(ρ)`.
* **Source discrepancies**: None.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2409_13368

open Complex Filter Finset MeasureTheory Real Set Topology
open scoped BigOperators

/-! ### 1. Granville's residue coefficient `r_k(ρ)` and `goldbachZeroSum` -/

/-- Relation between Granville's residue term `r_k(ρ) X^{ρ + k - 1} / (ρ + k - 1)` and
`goldbachZeroTerm k X i` for `k ≥ 1`. -/
theorem zetaZeroCoeff_term_eq_goldbachZeroTerm {k : ℕ} (hk : 1 ≤ k) (X : ℝ)
    (i : Complex.ZetaZeroIdx) :
    zetaZeroCoeff k (Complex.zetaZeroVal i) *
        (X : ℂ) ^ (Complex.zetaZeroVal i + (k : ℂ) - 1) /
        (Complex.zetaZeroVal i + (k : ℂ) - 1) =
      goldbachZeroTerm k X i := by
  set ρ : ℂ := Complex.zetaZeroVal i
  have hcast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hprod : ∏ j ∈ Finset.range k, (ρ + (j : ℂ)) =
      (∏ j ∈ Finset.range (k - 1), (ρ + (j : ℂ))) * (ρ + (k : ℂ) - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.prod_range_succ, hcast]
    ring
  rw [zetaZeroCoeff_def, goldbachZeroTerm_def, hprod, div_mul_eq_mul_div, div_div]

/-- Absolute summability of Granville's zero series `∑_ρ r_k(ρ) X^{ρ + k - 1} / (ρ + k - 1)`
for `k ≥ 2` and `X > 0`. -/
theorem summable_zetaZeroCoeff_term {k : ℕ} (hk : 2 ≤ k) {X : ℝ} (hX : 0 < X) :
    Summable fun i : Complex.ZetaZeroIdx ↦
      zetaZeroCoeff k (Complex.zetaZeroVal i) *
        (X : ℂ) ^ (Complex.zetaZeroVal i + (k : ℂ) - 1) /
        (Complex.zetaZeroVal i + (k : ℂ) - 1) :=
  (summable_goldbachZeroTerm hk hX).congr fun i ↦
    (zetaZeroCoeff_term_eq_goldbachZeroTerm (by omega) X i).symm

/-- Equivalence between Granville's complex zero sum and `(goldbachZeroSum k X : ℂ)` for
`k ≥ 1` and `X > 0`. -/
theorem tsum_zetaZeroCoeff_term_eq_ofReal_goldbachZeroSum {k : ℕ} (hk : 1 ≤ k) {X : ℝ}
    (hX : 0 < X) :
    (∑' i : Complex.ZetaZeroIdx,
      zetaZeroCoeff k (Complex.zetaZeroVal i) *
        (X : ℂ) ^ (Complex.zetaZeroVal i + (k : ℂ) - 1) /
        (Complex.zetaZeroVal i + (k : ℂ) - 1)) = (goldbachZeroSum k X : ℂ) := by
  rw [ofReal_goldbachZeroSum k hX]
  exact tsum_congr fun i ↦ zetaZeroCoeff_term_eq_goldbachZeroTerm hk X i

/-! ### 2. Cesàro zero sum integrability and termwise integration -/

private noncomputable def cesaroZeroTerm (m : ℕ) (X : ℝ) (i : Complex.ZetaZeroIdx) : ℂ :=
  (X : ℂ) ^ (Complex.zetaZeroVal i + (m : ℂ) - 1) /
    (∏ r ∈ Finset.range m, (Complex.zetaZeroVal i + (r : ℂ)))

private noncomputable def cesaroZeroSum (m : ℕ) (X : ℝ) : ℂ :=
  ∑' i : Complex.ZetaZeroIdx, cesaroZeroTerm m X i

private lemma goldbachZeroTerm_eq_neg_mul_cesaroZeroTerm (m : ℕ) (X : ℝ)
    (i : Complex.ZetaZeroIdx) :
    goldbachZeroTerm m X i = -(m : ℂ) * cesaroZeroTerm m X i := by
  rw [goldbachZeroTerm_def, cesaroZeroTerm]; ring

private lemma summable_cesaroZeroTerm {m : ℕ} (hm : 2 ≤ m) {X : ℝ} (hX : 0 < X) :
    Summable (cesaroZeroTerm m X) := by
  refine ((summable_goldbachZeroTerm hm hX).mul_left (-(m : ℂ))⁻¹).congr fun i ↦ ?_
  rw [goldbachZeroTerm_eq_neg_mul_cesaroZeroTerm,
    inv_mul_cancel_left₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))]

private lemma goldbachZeroSum_eq_neg_mul_re (m : ℕ) (X : ℝ) :
    goldbachZeroSum m X = -(m : ℝ) * (cesaroZeroSum m X).re := by
  rw [goldbachZeroSum_def, cesaroZeroSum]
  simp_rw [goldbachZeroTerm_eq_neg_mul_cesaroZeroTerm]
  rw [tsum_mul_left]; simp

private lemma norm_cesaroZeroTerm_le_rpow_mul_one (m : ℕ) {t : ℝ} (ht : 1 ≤ t)
    (i : Complex.ZetaZeroIdx) :
    ‖cesaroZeroTerm m t i‖ ≤ t ^ m * ‖cesaroZeroTerm m 1 i‖ := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hfac : cesaroZeroTerm m t i =
      (t : ℂ) ^ (Complex.zetaZeroVal i + (m : ℂ) - 1) * cesaroZeroTerm m 1 i := by
    simp only [cesaroZeroTerm, Complex.ofReal_one, Complex.one_cpow, div_eq_mul_inv, one_mul]
  rw [hfac, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  simp only [add_re, sub_re, natCast_re, one_re]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (Real.rpow_le_rpow_of_exponent_le ht (by linarith [hstrip.2.1])).trans_eq
    (Real.rpow_natCast t m)

private lemma exists_norm_cesaroZeroSum_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X → ‖cesaroZeroSum m X‖ ≤ C * X ^ m := by
  have hsum1 := (summable_cesaroZeroTerm hm one_pos).norm
  let C : ℝ := (∑' i : Complex.ZetaZeroIdx, ‖cesaroZeroTerm m 1 i‖) + 1
  have hCnn : 0 ≤ ∑' i : Complex.ZetaZeroIdx, ‖cesaroZeroTerm m 1 i‖ :=
    tsum_nonneg fun _ ↦ norm_nonneg _
  refine ⟨C, by dsimp only [C]; linarith, fun {X} hX1 ↦ ?_⟩
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  have hsumX := summable_cesaroZeroTerm hm hX0
  refine (norm_tsum_le_tsum_norm hsumX.norm).trans ?_
  refine (hsumX.norm.tsum_le_tsum (norm_cesaroZeroTerm_le_rpow_mul_one m hX1)
    (hsum1.mul_left (X ^ m))).trans ?_
  rw [tsum_mul_left]; dsimp only [C]
  nlinarith [pow_nonneg hX0.le m]

private lemma countable_zetaZeroIdx : Countable Complex.ZetaZeroIdx :=
  Set.countable_univ_iff.mp <|
    (Set.countable_iUnion fun n : ℕ ↦ (Complex.finite_zetaZeroIdx_norm_le n).countable).mono
      fun i _ ↦ Set.mem_iUnion.mpr
        ⟨⌈‖Complex.zetaZeroVal i‖⌉₊, Nat.le_ceil ‖Complex.zetaZeroVal i‖⟩

private lemma continuousOn_cesaroZeroTerm (m : ℕ) {a b : ℝ} (ha : 0 < a)
    (i : Complex.ZetaZeroIdx) :
    ContinuousOn (fun t : ℝ ↦ cesaroZeroTerm m t i) (Set.Icc a b) := fun t ht ↦
  ((Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
    (Or.inl (by simp [ha.trans_le ht.1]))).div_const _).continuousWithinAt

private lemma hasDerivAt_cesaroZeroTerm {m : ℕ} {t : ℝ} (ht : 0 < t)
    (i : Complex.ZetaZeroIdx) :
    HasDerivAt (fun u : ℝ ↦ cesaroZeroTerm (m + 1) u i) (cesaroZeroTerm m t i) t := by
  set ρ : ℂ := Complex.zetaZeroVal i
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hρm : ρ + (m : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m, hstrip.1]
  have hd : HasDerivAt (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (ρ + (m : ℂ)))
      ((ρ + (m : ℂ)) * (t : ℂ) ^ (ρ + (m : ℂ) - 1) * (1 : ℂ)) t :=
    ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [ht]))).comp_ofReal
  rw [show (fun u : ℝ ↦ cesaroZeroTerm (m + 1) u i) =
      fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (ρ + (m : ℂ)) / ∏ r ∈ Finset.range (m + 1), (ρ + (r : ℂ)) by
    ext u; dsimp only [cesaroZeroTerm]; congr 2; push_cast; ring]
  refine (hd.div_const _).congr_deriv ?_
  rw [cesaroZeroTerm, Finset.prod_range_succ, mul_one, mul_comm (∏ _ ∈ Finset.range m, _) _,
    mul_div_mul_left _ _ hρm]

private lemma lintegral_cesaroZeroTerm_ne_top {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : 1 ≤ a)
    (hab : a ≤ b) :
    (∑' i : Complex.ZetaZeroIdx, ∫⁻ t in Set.Ioc a b, ‖cesaroZeroTerm m t i‖ₑ) ≠ ⊤ := by
  have hsum1 : Summable fun i : Complex.ZetaZeroIdx ↦ ‖cesaroZeroTerm m 1 i‖ :=
    (summable_cesaroZeroTerm hm one_pos).norm
  have hb0 : 0 ≤ b := (zero_le_one.trans ha).trans hab
  rw [ne_eq, ← top_le_iff, not_le]
  refine lt_of_le_of_lt (tsum_le_tsum (g := fun i : Complex.ZetaZeroIdx ↦
    ENNReal.ofReal (b ^ m * ‖cesaroZeroTerm m 1 i‖) * ENNReal.ofReal (b - a)) fun i ↦ ?_) ?_
  · refine (lintegral_mono_ae ?_).trans_eq ((setLIntegral_const (s := Set.Ioc a b) _).trans
      (by rw [Real.volume_Ioc]))
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_cesaroZeroTerm_le_rpow_mul_one m (ha.trans ht.1.le)
      i).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_le_one.trans (ha.trans ht.1.le)) ht.2 m) (norm_nonneg _)))
  · simp_rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hb0 m) (norm_nonneg _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (mul_nonneg (pow_nonneg hb0 m)
      (norm_nonneg _)) (sub_nonneg.mpr hab)) ((hsum1.mul_left (b ^ m)).mul_right (b - a))]
    exact ENNReal.ofReal_lt_top

private lemma intervalIntegrable_cesaroZeroSum {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : 1 ≤ a)
    (hab : a ≤ b) : IntervalIntegrable (cesaroZeroSum m) volume a b := by
  have hsum1 := (summable_cesaroZeroTerm hm one_pos).norm
  refine (continuousOn_tsum (continuousOn_cesaroZeroTerm m (zero_lt_one.trans_le ha))
    (hsum1.mul_left (b ^ m)) fun i t ht ↦ ?_).intervalIntegrable_of_Icc hab
  exact (norm_cesaroZeroTerm_le_rpow_mul_one m (ha.trans ht.1) i).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (ha.trans ht.1)) ht.2 m)
      (norm_nonneg _))

private lemma integral_re_cesaroZeroSum {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : 1 ≤ a)
    (hab : a ≤ b) :
    (∫ t in a..b, (cesaroZeroSum m t).re) =
      (cesaroZeroSum (m + 1) b).re - (cesaroZeroSum (m + 1) a).re := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hcount : Countable Complex.ZetaZeroIdx := countable_zetaZeroIdx
  have hint_c : (∫ t in a..b, cesaroZeroSum m t) =
      cesaroZeroSum (m + 1) b - cesaroZeroSum (m + 1) a := by
    rw [intervalIntegral.integral_of_le hab, show (∫ t in Set.Ioc a b, cesaroZeroSum m t) =
        ∫ t in Set.Ioc a b, ∑' i, cesaroZeroTerm m t i from rfl,
      integral_tsum (fun i ↦ ((continuousOn_cesaroZeroTerm m ha0 i).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (lintegral_cesaroZeroTerm_ne_top hm ha hab)]
    simp_rw [(fun i : Complex.ZetaZeroIdx ↦ (intervalIntegral.integral_of_le hab).symm.trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
        rw [Set.uIcc_of_le hab] at ht
        exact hasDerivAt_cesaroZeroTerm (ha0.trans_le ht.1) i)
        ((continuousOn_cesaroZeroTerm m ha0 i).intervalIntegrable_of_Icc hab)) :
      ∀ i : Complex.ZetaZeroIdx, ∫ t in Set.Ioc a b, cesaroZeroTerm m t i =
        cesaroZeroTerm (m + 1) b i - cesaroZeroTerm (m + 1) a i)]
    exact (summable_cesaroZeroTerm (by omega) (ha0.trans_le hab)).tsum_sub
      (summable_cesaroZeroTerm (by omega) ha0)
  have hre := congrArg Complex.re hint_c
  rwa [← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_cesaroZeroSum hm ha hab)] at hre

/-! ### 3. Cesàro integration step for `rpow` error terms -/

private lemma intervalIntegrable_goldbachIterated (r m : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : IntervalIntegrable (goldbachIterated r m) volume a b := by
  refine (intervalIntegrable_iteratedSum (fun n ↦ goldbachWeight m n) r ha hab).congr
    fun t _ ↦ ?_
  rw [goldbachIterated_def]
  exact congrArg (((r.factorial : ℝ))⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

private lemma integral_rpow_one_le {p X : ℝ} (hp : 0 < p) (hX : 1 ≤ X) :
    ∫ t in (1 : ℝ)..X, t ^ p ≤ X ^ (p + 1) / (p + 1) := by
  have hp1 : p + 1 ≠ 0 := by linarith
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ p) volume 1 X :=
    (Real.continuous_rpow_const hp.le).intervalIntegrable 1 X
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) X,
      HasDerivAt (fun u : ℝ ↦ u ^ (p + 1) / (p + 1)) (t ^ p) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hX] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hd := (Real.hasDerivAt_rpow_const (x := t) (p := p + 1) (Or.inl ht0)).div_const (p + 1)
    refine hd.congr_deriv ?_
    rw [add_sub_cancel_right]; field_simp [hp1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  linarith [show (0 : ℝ) ≤ (1 : ℝ) ^ (p + 1) / (p + 1) by positivity]

private lemma goldbachIterated_step_rpow {m r : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α)
    {C_r : ℝ} (hCr : 0 < C_r)
    (hIH : ∀ {t : ℝ}, 1 ≤ t →
      |goldbachIterated r m t -
          (t ^ (m + r) / ((m + r).factorial : ℝ) -
            (m : ℝ) * (cesaroZeroSum (m + r) t).re)| ≤
        C_r * t ^ ((m + r : ℝ) - 2 + α)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X →
      |goldbachIterated (r + 1) m X -
          (X ^ (m + r + 1) / ((m + r + 1).factorial : ℝ) -
            (m : ℝ) * (cesaroZeroSum (m + r + 1) X).re)| ≤
        C * X ^ ((m + r + 1 : ℝ) - 2 + α) := by
  set M : ℕ := m + r
  have hM : 2 ≤ M := by omega
  set p : ℝ := (M : ℝ) - 2 + α
  have hp_pos : 0 < p := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    dsimp only [p]; linarith
  have hp1_pos : 0 < p + 1 := by linarith
  have hp1_eq : p + 1 = (m : ℝ) + (r : ℝ) + 1 - 2 + α := by dsimp only [p, M]; push_cast; ring
  set base₀ : ℝ := goldbachIterated (r + 1) m 1 -
    (1 ^ (M + 1) / ((M + 1).factorial : ℝ) - (m : ℝ) * (cesaroZeroSum (M + 1) 1).re)
  refine ⟨|base₀| + C_r / (p + 1) + 1, by positivity, fun {X} hX1 ↦ ?_⟩
  have hi1 : IntervalIntegrable (goldbachIterated r m) volume 1 X :=
    intervalIntegrable_goldbachIterated r m zero_le_one hX1
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ M / (M.factorial : ℝ)) volume 1 X :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ M / (M.factorial : ℝ)).intervalIntegrable 1 X
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ (m : ℝ) * (cesaroZeroSum M t).re) volume 1 X :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX1).mpr (Complex.reCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX1).mp
        (intervalIntegrable_cesaroZeroSum hM le_rfl hX1)))).const_mul (m : ℝ)
  set diff : ℝ → ℝ := fun t ↦ goldbachIterated r m t -
    (t ^ M / (M.factorial : ℝ) - (m : ℝ) * (cesaroZeroSum M t).re)
  have hint_bd : |∫ t in (1 : ℝ)..X, diff t| ≤ (C_r / (p + 1)) * X ^ (p + 1) := by
    rw [← Real.norm_eq_abs]
    have hpt : ∀ t ∈ Set.Ioc (1 : ℝ) X, ‖diff t‖ ≤ C_r * t ^ p := fun t ht ↦ by
      rw [Real.norm_eq_abs]
      simpa only [diff, M, p, Nat.cast_add] using hIH ht.1.le
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hX1 (ae_of_all _ hpt)
      (((Real.continuous_rpow_const hp_pos.le).const_mul C_r).intervalIntegrable 1 X)
    rw [intervalIntegral.integral_const_mul] at hle
    calc ‖∫ t in (1 : ℝ)..X, diff t‖
        ≤ C_r * ∫ t in (1 : ℝ)..X, t ^ p := hle
      _ ≤ C_r * (X ^ (p + 1) / (p + 1)) :=
          mul_le_mul_of_nonneg_left (integral_rpow_one_le hp_pos hX1) hCr.le
      _ = (C_r / (p + 1)) * X ^ (p + 1) := by ring
  have hrec := goldbachIterated_succ_eq_integral r m (zero_le_one.trans hX1)
  have hrec1 := goldbachIterated_succ_eq_integral r m zero_le_one
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_goldbachIterated r m le_rfl zero_le_one) hi1
  have hpow_int : ∫ t in (1 : ℝ)..X, t ^ M / (M.factorial : ℝ) =
      X ^ (M + 1) / ((M + 1).factorial : ℝ) - (1 : ℝ) ^ (M + 1) / ((M + 1).factorial : ℝ) := by
    have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [intervalIntegral.integral_div, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (((hasDerivAt_id u).pow (M + 1)).div_const ((M + 1 : ℕ) : ℝ)).congr_deriv
        (by simp only [id_eq, Nat.add_sub_cancel, mul_one]; field_simp [hM1]))
      ((continuous_pow M : Continuous fun t : ℝ ↦ t ^ M).intervalIntegrable 1 X)]
    simp only [Pi.pow_apply, id_eq, Nat.factorial_succ, Nat.cast_mul, sub_div, div_div]
  have hces_int : (m : ℝ) * (cesaroZeroSum (M + 1) X).re =
      (m : ℝ) * (cesaroZeroSum (M + 1) 1).re +
        ∫ t in (1 : ℝ)..X, (m : ℝ) * (cesaroZeroSum M t).re := by
    rw [intervalIntegral.integral_const_mul, integral_re_cesaroZeroSum hM le_rfl hX1]; ring
  have hdiff_eq : goldbachIterated (r + 1) m X -
      (X ^ (m + r + 1) / ((m + r + 1).factorial : ℝ) -
        (m : ℝ) * (cesaroZeroSum (m + r + 1) X).re) =
      base₀ + ∫ t in (1 : ℝ)..X, diff t := by
    change goldbachIterated (r + 1) m X -
      (X ^ (M + 1) / ((M + 1).factorial : ℝ) - (m : ℝ) * (cesaroZeroSum (M + 1) X).re) =
      base₀ + ∫ t in (1 : ℝ)..X, diff t
    rw [intervalIntegral.integral_sub hi1 (hi2.sub hi3), intervalIntegral.integral_sub hi2 hi3,
      hpow_int]
    dsimp only [base₀]; linarith [hrec, hrec1, hadj, hces_int]
  have hXp1 : 1 ≤ X ^ (p + 1) := Real.one_le_rpow hX1 hp1_pos.le
  rw [hdiff_eq, ← hp1_eq]
  calc |base₀ + ∫ t in (1 : ℝ)..X, diff t|
      ≤ |base₀| + |∫ t in (1 : ℝ)..X, diff t| := abs_add_le _ _
    _ ≤ |base₀| * X ^ (p + 1) + (C_r / (p + 1)) * X ^ (p + 1) := by
          gcongr; exact le_mul_of_one_le_right (abs_nonneg _) hXp1
    _ ≤ (|base₀| + C_r / (p + 1) + 1) * X ^ (p + 1) := by
          nlinarith [show 0 ≤ X ^ (p + 1) by positivity]

private lemma goldbachIterated_rpow_of_average {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α)
    (hAvg : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {x : ℝ}, 1 ≤ x →
      |goldbachAverage m x - (x ^ m / (m.factorial : ℝ) + goldbachZeroSum m x)| ≤
        C₀ * x ^ ((m : ℝ) - 2 + α))
    (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X →
      |goldbachIterated j m X -
          (X ^ (m + j) / ((m + j).factorial : ℝ) - (m : ℝ) * (cesaroZeroSum (m + j) X).re)| ≤
        C * X ^ ((m + j : ℝ) - 2 + α) := by
  induction j with
  | zero =>
    obtain ⟨C₀, hC₀, h0⟩ := hAvg
    refine ⟨C₀, hC₀, fun {X} hX ↦ ?_⟩
    have h := h0 hX
    rw [goldbachZeroSum_eq_neg_mul_re] at h
    simpa only [Nat.add_zero, goldbachIterated_zero_eq, sub_eq_add_neg, neg_mul,
      Nat.cast_zero, add_zero] using h
  | succ r ih =>
    obtain ⟨C_r, hCr, hr⟩ := ih
    obtain ⟨C, hC, hstep⟩ := goldbachIterated_step_rpow hm hα hCr hr
    refine ⟨C, hC, fun {X} hX ↦ ?_⟩
    rw [← Nat.add_assoc, show (m : ℝ) + ((r + 1 : ℕ) : ℝ) - 2 + α =
      (m : ℝ) + (r : ℝ) + 1 - 2 + α by push_cast; ring]
    exact hstep hX

/-! ### 4. Granville's unconditional formula `\eqref{S-B}` -/

private lemma goldbachAverage_mono (k : ℕ) {X Y : ℝ} (hXY : X ≤ Y) :
    goldbachAverage k X ≤ goldbachAverage k Y := by
  rw [goldbachAverage_def, goldbachAverage_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun n hn ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hXY)⟩)
    fun n _ _ ↦ goldbachWeight_nonneg k n

private lemma intervalMean_circle_decomp_re {k : ℕ} (hk : 2 ≤ k) {X : ℝ} (hX : 0 < X) :
    goldbachAverage k X =
      (intervalMean X (fun x ↦
          ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α))).re +
        ∑ i ∈ Finset.Icc 1 (k - 2),
          (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) * subGoldbachSum k i X +
        (-1 : ℝ) ^ k * (k : ℝ) * subGoldbachSum k (k - 1) X +
        (-1 : ℝ) ^ (k + 1) * subGoldbachSum k k X := by
  let rest : ℝ :=
    (∑ i ∈ Finset.Icc 1 (k - 2),
        (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) * subGoldbachSum k i X) +
      (-1 : ℝ) ^ k * (k : ℝ) * subGoldbachSum k (k - 1) X +
      (-1 : ℝ) ^ (k + 1) * subGoldbachSum k k X
  let R_val : ℂ := ((goldbachAverage k X - rest : ℝ) : ℂ)
  have hcongr : Set.EqOn
      (fun x ↦ ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α))
      (fun _ ↦ R_val) (Set.uIcc X (2 * X)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hd := goldbachAverage_eq_circle_decomp hk hx.1
    dsimp only [R_val, rest]
    push_cast
    linear_combination -hd
  have hmean : intervalMean X
      (fun x ↦ ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α)) = R_val := by
    rw [intervalMean_def, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
      show 2 * X - X = X by ring, real_smul, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hX.ne'), one_mul]
  have hre : (intervalMean X (fun x ↦
      ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α))).re =
      goldbachAverage k X - rest := by
    simpa only [R_val, Complex.ofReal_re] using congrArg Complex.re hmean
  dsimp only [rest] at hre
  linarith

private lemma granville_main_term_binom_recomb {k : ℕ} (hk : 2 ≤ k) (X : ℝ) :
    X ^ k / (k.factorial : ℝ) + goldbachZeroSum k X =
      (∑ i ∈ Finset.Icc 1 (k - 2), (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) *
          (X ^ k / (k.factorial : ℝ) - ((k - i : ℕ) : ℝ) * (cesaroZeroSum k X).re)) +
        (-1 : ℝ) ^ k * (k : ℝ) * (X ^ k / (k.factorial : ℝ) - (cesaroZeroSum k X).re) +
        (-1 : ℝ) ^ (k + 1) * (X ^ k / (k.factorial : ℝ)) := by
  have hchoose_pred : (k.choose (k - 1) : ℝ) = (k : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [Nat.choose_succ_self_right]
  have hsplit : (∑ i ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) *
      (X ^ k / (k.factorial : ℝ) - ((k - i : ℕ) : ℝ) * (cesaroZeroSum k X).re)) =
      (∑ i ∈ Finset.Icc 1 (k - 2), (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) *
          (X ^ k / (k.factorial : ℝ) - ((k - i : ℕ) : ℝ) * (cesaroZeroSum k X).re)) +
        (-1 : ℝ) ^ k * (k : ℝ) * (X ^ k / (k.factorial : ℝ) - (cesaroZeroSum k X).re) +
        (-1 : ℝ) ^ (k + 1) * (X ^ k / (k.factorial : ℝ)) := by
    rw [show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega),
      show Finset.Icc 1 (k - 1) = insert (k - 1) (Finset.Icc 1 (k - 2)) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega)]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, Nat.cast_zero, zero_mul,
      sub_zero, hchoose_pred, show k - 1 + 1 = k by omega, show k - (k - 1) = 1 by omega, one_mul]
    ring
  rw [← hsplit]
  have halg : (∑ i ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) *
      (X ^ k / (k.factorial : ℝ) - ((k - i : ℕ) : ℝ) * (cesaroZeroSum k X).re)) =
      (∑ i ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ)) *
        (X ^ k / (k.factorial : ℝ)) -
      (∑ i ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) * ((k - i : ℕ) : ℝ)) *
        (cesaroZeroSum k X).re := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [halg, sum_Icc_neg_one_pow_mul_choose (by omega : 1 ≤ k),
    sum_Icc_neg_one_pow_mul_choose_mul_sub hk, one_mul, goldbachZeroSum_eq_neg_mul_re]
  ring

private lemma subGoldbachSum_rpow_of_average {k i : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i)
    (hik : i ≤ k - 2) {η : ℝ} (hη : 0 < η)
    (hIH : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {x : ℝ}, 1 ≤ x →
      |goldbachAverage (k - i) x -
          (x ^ (k - i) / ((k - i).factorial : ℝ) + goldbachZeroSum (k - i) x)| ≤
        C₀ * x ^ (((k - i : ℕ) : ℝ) - 2 + ((4 * zetaZeroSup + 2) / 3 + η))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (k : ℝ) ≤ X →
      |subGoldbachSum k i X -
          (X ^ k / (k.factorial : ℝ) - ((k - i : ℕ) : ℝ) * (cesaroZeroSum k X).re)| ≤
        C * X ^ ((k : ℝ) - 2 + (4 * zetaZeroSup + 2) / 3 + η) := by
  let α : ℝ := (4 * zetaZeroSup + 2) / 3 + η
  have hα_gt : 1 < α := by dsimp only [α]; linarith [half_le_zetaZeroSup]
  obtain ⟨C₁, hC₁, h1⟩ := subGoldbachSum_eq_goldbachIterated_add_error hk hi1 hik
  obtain ⟨C₂, hC₂, h2⟩ := goldbachIterated_rpow_of_average (by omega : 2 ≤ k - i)
    (zero_lt_one.trans hα_gt) hIH i
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun {X} hXk ↦ ?_⟩
  have hX1 : 1 ≤ X := le_trans (by exact_mod_cast (by omega : 1 ≤ k)) hXk
  have hki : k - i + i = k := Nat.sub_add_cancel (by omega)
  have hk_cast : ((k - i : ℕ) : ℝ) + (i : ℝ) = (k : ℝ) := by exact_mod_cast hki
  have h2' := h2 hX1
  rw [hki, hk_cast] at h2'
  have hexp_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) - 2 + α := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith
  have hpow1 : X ^ (k - 1) ≤ X ^ ((k : ℝ) - 2 + α) := by
    rw [← Real.rpow_natCast X (k - 1)]; exact Real.rpow_le_rpow_of_exponent_le hX1 hexp_le
  have htri := abs_sub_le (subGoldbachSum k i X) (goldbachIterated i (k - i) X)
    (X ^ k / (k.factorial : ℝ) - ((k - i : ℕ) : ℝ) * (cesaroZeroSum k X).re)
  have h1' := (h1 hXk).trans (mul_le_mul_of_nonneg_left hpow1 hC₁.le)
  have hexp_eq : (k : ℝ) - 2 + (4 * zetaZeroSup + 2) / 3 + η = (k : ℝ) - 2 + α := by
    dsimp only [α]; ring
  rw [hexp_eq]; linarith

private lemma abs_add_four_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma sum_choose_subGoldbachSum_rpow_le {m : ℕ} {e : ℝ}
    (h_each : ∀ i ∈ Finset.Icc 1 (m - 2), ∃ C_i : ℝ, 0 < C_i ∧ ∀ {X : ℝ}, (m : ℝ) ≤ X →
      |subGoldbachSum m i X -
          (X ^ m / (m.factorial : ℝ) - ((m - i : ℕ) : ℝ) * (cesaroZeroSum m X).re)| ≤
        C_i * X ^ e) :
    ∃ C_mid : ℝ, 0 ≤ C_mid ∧ ∀ {X : ℝ}, (m : ℝ) ≤ X →
      ∑ i ∈ Finset.Icc 1 (m - 2), (m.choose i : ℝ) *
        |subGoldbachSum m i X -
          (X ^ m / (m.factorial : ℝ) - ((m - i : ℕ) : ℝ) * (cesaroZeroSum m X).re)| ≤
        C_mid * X ^ e := by
  have hsub : ∀ s : Finset ℕ, (∀ i ∈ s, i ∈ Finset.Icc 1 (m - 2)) →
      ∃ C_s : ℝ, 0 ≤ C_s ∧ ∀ {X : ℝ}, (m : ℝ) ≤ X →
        ∑ i ∈ s, (m.choose i : ℝ) *
          |subGoldbachSum m i X -
            (X ^ m / (m.factorial : ℝ) - ((m - i : ℕ) : ℝ) * (cesaroZeroSum m X).re)| ≤
          C_s * X ^ e := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨0, le_rfl, fun _ ↦ by simp⟩
    | insert a t ha ih =>
      obtain ⟨C_t, hCt, ht⟩ := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      obtain ⟨C_a, _, ha_bd⟩ := h_each a (hs a (Finset.mem_insert_self a t))
      refine ⟨(m.choose a : ℝ) * C_a + C_t, by positivity, fun {X} hXm ↦ ?_⟩
      rw [Finset.sum_insert ha]
      linarith [mul_le_mul_of_nonneg_left (ha_bd hXm) (Nat.cast_nonneg (m.choose a)), ht hXm]
  exact hsub _ fun _ h ↦ h

/-- Granville's unconditional asymptotic formula: for every `k ≥ 2`, `η > 0`, and `X ≥ 1`,
without assuming the Riemann Hypothesis,
`|S_k(X) - (X^k / k! + H_k(X))| ≤ C * X^{k - 2 + (4 B + 2) / 3 + η}`, where `B = zetaZeroSup`. -/
theorem exists_abs_goldbachAverage_sub_granville_le {k : ℕ} (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X →
      |goldbachAverage k X - (X ^ k / (k.factorial : ℝ) + goldbachZeroSum k X)| ≤
        C * X ^ ((k : ℝ) - 2 + (4 * zetaZeroSup + 2) / 3 + η) := by
  suffices hstrong : ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X →
      |goldbachAverage m X - (X ^ m / (m.factorial : ℝ) + goldbachZeroSum m X)| ≤
        C * X ^ ((m : ℝ) - 2 + (4 * zetaZeroSup + 2) / 3 + η) from hstrong k hk
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m hIH =>
    set e : ℝ := (m : ℝ) - 2 + (4 * zetaZeroSup + 2) / 3 + η
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hexp_ge_pred : ((m - 1 : ℕ) : ℝ) ≤ e := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      dsimp only [e]; linarith [half_le_zetaZeroSup]
    have he_nn : 0 ≤ e := by dsimp only [e]; linarith [half_le_zetaZeroSup, hmR]
    obtain ⟨C₀, hC₀, hcirc⟩ := exists_norm_intervalMean_circle_integral_le_general hm hη
    obtain ⟨C_pred, hCpred, hpred⟩ := exists_abs_subGoldbachSum_pred_sub_le hm
    obtain ⟨C_self, hCself, hself⟩ := exists_abs_subGoldbachSum_self_sub_le hm
    obtain ⟨C_mid, hCmid, hmid⟩ := sum_choose_subGoldbachSum_rpow_le (m := m) (e := e)
      fun i hi ↦ by
        have hi_mem := Finset.mem_Icc.mp hi
        refine subGoldbachSum_rpow_of_average hm hi_mem.1 hi_mem.2 hη ?_
        simpa only [add_assoc] using hIH (m - i) (by omega) (by omega)
    let C_large : ℝ := C₀ + C_mid + (m : ℝ) * C_pred + C_self
    obtain ⟨C_z, hCz, hcz⟩ := exists_norm_cesaroZeroSum_le hm
    let M₀ : ℝ := max (m : ℝ) 4
    let C_small : ℝ :=
      goldbachAverage m M₀ + M₀ ^ m / (m.factorial : ℝ) + (m : ℝ) * C_z * M₀ ^ m + 1
    have hCsmall_pos : 0 < C_small := by
      have havg_nn : 0 ≤ goldbachAverage m M₀ := goldbachAverage_nonneg m M₀
      have hM₀_nn : 0 ≤ M₀ := le_trans zero_le_four (le_max_right (m : ℝ) 4)
      dsimp only [C_small]; positivity
    refine ⟨max C_large C_small, lt_of_lt_of_le hCsmall_pos (le_max_right C_large C_small),
      fun {X} hX1 ↦ ?_⟩
    rcases le_or_gt M₀ X with hXM₀ | hXM₀
    · have hXm : (m : ℝ) ≤ X := (le_max_left (m : ℝ) 4).trans hXM₀
      have hX4 : 4 ≤ X := (le_max_right (m : ℝ) 4).trans hXM₀
      have hpow_pred : X ^ (m - 1) ≤ X ^ e := by
        rw [← Real.rpow_natCast X (m - 1)]
        exact Real.rpow_le_rpow_of_exponent_le hX1 hexp_ge_pred
      have hI₀ : |(intervalMean X (fun x ↦
          ∫ α in (0 : ℝ)..1, expSumCentered α x ^ m * dirichletKernel X (-α))).re| ≤
          C₀ * X ^ e := (Complex.abs_re_le_norm _).trans (hcirc hX4)
      have hIpred : |subGoldbachSum m (m - 1) X -
          (X ^ m / (m.factorial : ℝ) - (cesaroZeroSum m X).re)| ≤ C_pred * X ^ e :=
        (hpred hXm).trans (mul_le_mul_of_nonneg_left hpow_pred hCpred.le)
      have hIself : |subGoldbachSum m m X - X ^ m / (m.factorial : ℝ)| ≤ C_self * X ^ e :=
        (hself hX1).trans (mul_le_mul_of_nonneg_left hpow_pred hCself.le)
      have hdiff_eq : goldbachAverage m X - (X ^ m / (m.factorial : ℝ) + goldbachZeroSum m X) =
          (intervalMean X (fun x ↦
            ∫ α in (0 : ℝ)..1, expSumCentered α x ^ m * dirichletKernel X (-α))).re +
          (∑ i ∈ Finset.Icc 1 (m - 2), (-1 : ℝ) ^ (i + 1) * (m.choose i : ℝ) *
            (subGoldbachSum m i X -
              (X ^ m / (m.factorial : ℝ) - ((m - i : ℕ) : ℝ) * (cesaroZeroSum m X).re))) +
          (-1 : ℝ) ^ m * (m : ℝ) * (subGoldbachSum m (m - 1) X -
            (X ^ m / (m.factorial : ℝ) - (cesaroZeroSum m X).re)) +
          (-1 : ℝ) ^ (m + 1) * (subGoldbachSum m m X - X ^ m / (m.factorial : ℝ)) := by
        rw [intervalMean_circle_decomp_re hm (zero_lt_one.trans_le hX1),
          granville_main_term_binom_recomb hm X]
        simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      have hsum_abs : |∑ i ∈ Finset.Icc 1 (m - 2), (-1 : ℝ) ^ (i + 1) * (m.choose i : ℝ) *
          (subGoldbachSum m i X -
            (X ^ m / (m.factorial : ℝ) - ((m - i : ℕ) : ℝ) * (cesaroZeroSum m X).re))| ≤
          C_mid * X ^ e := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
          (hmid hXm))
        rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg (m.choose i))]
      have hterm_pred : |(-1 : ℝ) ^ m * (m : ℝ) * (subGoldbachSum m (m - 1) X -
          (X ^ m / (m.factorial : ℝ) - (cesaroZeroSum m X).re))| ≤ (m : ℝ) * C_pred * X ^ e := by
        rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        exact (mul_le_mul_of_nonneg_left hIpred (Nat.cast_nonneg m)).trans_eq (by ring)
      have hterm_self : |(-1 : ℝ) ^ (m + 1) * (subGoldbachSum m m X - X ^ m / (m.factorial : ℝ))| ≤
          C_self * X ^ e := by rwa [abs_mul, abs_neg_one_pow, one_mul]
      have htri := hdiff_eq ▸ abs_add_four_le _ _ _ _
      have hbound : |goldbachAverage m X - (X ^ m / (m.factorial : ℝ) + goldbachZeroSum m X)| ≤
          C_large * X ^ e := by dsimp only [C_large]; linarith
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C_large C_small) (by positivity))
    · have havg := goldbachAverage_mono m hXM₀.le
      have hpow_le : X ^ m / (m.factorial : ℝ) ≤ M₀ ^ m / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hX1) hXM₀.le m)
          (Nat.cast_nonneg _)
      have hzero : |goldbachZeroSum m X| ≤ (m : ℝ) * C_z * M₀ ^ m := by
        rw [goldbachZeroSum_eq_neg_mul_re, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
        have h1 := (Complex.abs_re_le_norm _).trans (hcz hX1)
        have h2 : C_z * X ^ m ≤ C_z * M₀ ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hX1) hXM₀.le m) hCz.le
        exact (mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg m)).trans_eq (by ring)
      have htri : |goldbachAverage m X - (X ^ m / (m.factorial : ℝ) + goldbachZeroSum m X)| ≤
          C_small := by
        have habs_avg : |goldbachAverage m X| = goldbachAverage m X :=
          abs_of_nonneg (goldbachAverage_nonneg m X)
        have habs_pow : |X ^ m / (m.factorial : ℝ)| = X ^ m / (m.factorial : ℝ) :=
          abs_of_nonneg (by positivity)
        have h1 := abs_sub (goldbachAverage m X) (X ^ m / (m.factorial : ℝ) + goldbachZeroSum m X)
        have h2 := abs_add_le (X ^ m / (m.factorial : ℝ)) (goldbachZeroSum m X)
        dsimp only [C_small]; linarith
      have hbound : |goldbachAverage m X - (X ^ m / (m.factorial : ℝ) + goldbachZeroSum m X)| ≤
          C_small * X ^ e := by nlinarith [Real.one_le_rpow hX1 he_nn]
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right C_large C_small)
        (by positivity))

/-- Complex-valued Granville decomposition of `S_k(X)` for `k ≥ 1` and `X > 0`, expressing
`(S_k(X) : ℂ)` as `X^k / k! + ∑_ρ r_k(ρ) X^{ρ + k - 1} / (ρ + k - 1)` plus the coerced real
remainder. -/
theorem goldbachAverage_eq_granville_ofReal {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 0 < X) :
    (goldbachAverage k X : ℂ) =
      (X : ℂ) ^ k / (k.factorial : ℂ) +
        (∑' i : Complex.ZetaZeroIdx,
          zetaZeroCoeff k (Complex.zetaZeroVal i) *
            (X : ℂ) ^ (Complex.zetaZeroVal i + (k : ℂ) - 1) /
            (Complex.zetaZeroVal i + (k : ℂ) - 1)) +
        ((goldbachAverage k X - (X ^ k / (k.factorial : ℝ) + goldbachZeroSum k X) : ℝ) :
          ℂ) := by
  rw [tsum_zetaZeroCoeff_term_eq_ofReal_goldbachZeroSum hk hX]; push_cast; ring

/-- Complex-norm formulation of Granville's unconditional formula: for every `k ≥ 2`, `η > 0`, and
`X ≥ 1`, `‖(S_k(X) : ℂ) - (X^k / k! + ∑_ρ r_k(ρ) X^{ρ + k - 1} / (ρ + k - 1))‖` is bounded by
`C * X^{k - 2 + (4 B + 2) / 3 + η}`. -/
theorem exists_norm_goldbachAverage_sub_granville_le {k : ℕ} (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X →
      ‖(goldbachAverage k X : ℂ) -
          ((X : ℂ) ^ k / (k.factorial : ℂ) +
            ∑' i : Complex.ZetaZeroIdx,
              zetaZeroCoeff k (Complex.zetaZeroVal i) *
                (X : ℂ) ^ (Complex.zetaZeroVal i + (k : ℂ) - 1) /
                (Complex.zetaZeroVal i + (k : ℂ) - 1))‖ ≤
        C * X ^ ((k : ℝ) - 2 + (4 * zetaZeroSup + 2) / 3 + η) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_goldbachAverage_sub_granville_le hk hη
  refine ⟨C, hC, fun {X} hX1 ↦ ?_⟩
  rw [tsum_zetaZeroCoeff_term_eq_ofReal_goldbachZeroSum (by omega) (zero_lt_one.trans_le hX1)]
  have heq : (goldbachAverage k X : ℂ) -
        ((X : ℂ) ^ k / (k.factorial : ℂ) + (goldbachZeroSum k X : ℂ)) =
      ((goldbachAverage k X - (X ^ k / (k.factorial : ℝ) + goldbachZeroSum k X) : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs]; exact hbd hX1

end Papers.arxiv_2409_13368
