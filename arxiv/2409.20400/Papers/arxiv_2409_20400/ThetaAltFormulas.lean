module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Roberto Tauraso, "Further study on MacMahon-type sums of divisors", arXiv:2409.20400v1,
   https://arxiv.org/abs/2409.20400, DOI: https://doi.org/10.1007/s40993-024-00611-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20400.ThetaIdentities

import TauCeti.Algebra.Module.ZLattice.Level
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cubic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import TauCeti.NumberTheory.ModularForms.ThetaSeries.SqrtTwoCubic

/-!
# Section 7 Alternate Formulas, Line 551 Erratum, $\Gamma_1(4)$ Modularity, and $A_2$ Parity Split

Formalizes `lines 543–558`, `lines 569–576`, and `line 578` of
`main.tex` (Section 7) together with the weight-$1$ mixed
quasimodularity of $U_1(0, e^{2\pi i \tau})$ on $\Gamma_1(4)$.

## Main declarations

- `macMahonSeries_neg_one_one_sub_alt_eq`: lines 544–548, odd/even cancellation identity
  $U_1(-1, q) - \sum_{n \ge 1} q^n / (1 + (-q)^n + q^{2n}) = 2 U_1(1, q^4)$.
- `tsum_int_alt_eq_one_third_cubic_theta`: exact bilateral value of the line 551 sum,
  $\sum_{n \in \mathbb{Z}} q^n / (1 + (-q)^n + q^{2n}) = \frac{1}{3}\,\theta_3(q)^3 /
  \theta_3(q^3)$, deduced from the bilateral Jordan–Kronecker difference corollary.
- `tsum_nat_alt_eq_one_sixth_sub_one`: repaired unilateral line 551 identity,
  $\sum_{n \ge 1} q^n / (1 + (-q)^n + q^{2n}) = \frac{1}{6}(\theta_3(q)^3 / \theta_3(q^3) - 1)$.
- `not_forall_line551_bilateral_verbatim`: counterexample at $q = 1 / 2$ refuting the printed
  bilateral sum on line 551 of `main.tex`.
- `macMahonSeries_one_one_pow_four`: line 558,
  $U_1(1, q^4) = \frac{1}{4}\theta_3(-q^3)^3 / \theta_3(-q) -
  \frac{1}{12}\theta_3(q)^3 / \theta_3(q^3) - \frac{1}{6}$.
- `macMahonUpper_zero_one_mem_mixedQuasiModularSubmodule`: weight-$1$ modularity of
  $U_1(0, e^{2\pi i \tau})$ on $\Gamma_1(4)$ via the even lattice $\sqrt{2}\,\mathbb{Z}^2$.
- `a2ThetaSeries`, `a2ThetaSeries_def`, `summable_a2ThetaSeries_term`,
  `a2ThetaSeries_eq_thetaTwoProd_add_thetaThree`, `a2ThetaSeries_qParam_eq`: $A_2$ lattice theta
  series $\sum_{a, b \in \mathbb{Z}} q^{a^2 + ab + b^2}$ and its parity split (`lines 569–576`).
- `macMahonSeries_neg_one_one_sub_one_one`: line 578,
  $U_1(-1, q) - U_1(1, q) = 2 U_1(1, q^2)$.

## Source correspondence

- `main.tex` (`arXiv:2409.20400v1`), Section 7 (lines 543–558,
  569–578).

## Formalization Notes

- **Line 551**: `main.tex` prints the bilateral index $\sum_{n \in \mathbb{Z}} q^n / (1 + (-q)^n +
  q^{2n}) = \frac{1}{6}(\theta_3(q)^3 / \theta_3(q^3) - 1)$, whereas the bilateral sum equals
  $\frac{1}{3}\theta_3(q)^3 / \theta_3(q^3)$ (`tsum_int_alt_eq_one_third_cubic_theta`) and the
  right-hand side equals the unilateral sum $\sum_{n \ge 1}$ (`tsum_nat_alt_eq_one_sixth_sub_one`).
  Refuted verbatim at $q = 1 / 2$ in `not_forall_line551_bilateral_verbatim`; line 558
  (`macMahonSeries_one_one_pow_four`) holds as printed.
-/

public noncomputable section

open UpperHalfPlane hiding I
open Complex Real Filter ModularForm Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise Topology MatrixGroups ModularForm

namespace Papers.arxiv_2409_20400

/-! ### Lines 543–558: Alternate Formula for $U_1(1, q^4)$ and Line 551 Erratum -/

private lemma summable_alt_nat {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (n + 1) / (1 + (-q) ^ (n + 1) + q ^ (2 * (n + 1))) := by
  refine ((summable_norm_macMahonTerm (-1) hq).add
    (summable_norm_macMahonTerm 1 hq)).of_norm_bounded fun n ↦ ?_
  by_cases hodd : Odd (n + 1)
  · rw [show q ^ (n + 1) / (1 + (-q) ^ (n + 1) + q ^ (2 * (n + 1))) =
      macMahonTerm (-1) q (n + 1) by rw [macMahonTerm_def, hodd.neg_pow]; ring]
    linarith [norm_nonneg (macMahonTerm 1 q (n + 1))]
  · rw [show q ^ (n + 1) / (1 + (-q) ^ (n + 1) + q ^ (2 * (n + 1))) =
      macMahonTerm 1 q (n + 1) by
        rw [macMahonTerm_def, (Nat.not_odd_iff_even.mp hodd).neg_pow]; ring]
    linarith [norm_nonneg (macMahonTerm (-1) q (n + 1))]

/-- **Lines 544–548**: elementary odd/even cancellation identity on $\|q\| < 1$:
$$U_1(-1, q) - \sum_{n = 0}^\infty \frac{q^{n+1}}{1 + (-q)^{n+1} + q^{2(n+1)}} =
  2 U_1(1, q^4).$$ -/
theorem macMahonSeries_neg_one_one_sub_alt_eq {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries (-1) 1 q -
        ∑' n : ℕ, q ^ (n + 1) / (1 + (-q) ^ (n + 1) + q ^ (2 * (n + 1))) =
      2 * macMahonSeries 1 1 (q ^ 4) := by
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [macMahonSeries_one, macMahonSeries_one,
    ← (summable_macMahonTerm (-1) hq).tsum_sub (summable_alt_nat hq), ← tsum_mul_left]
  let g : ℕ → ℂ := fun n ↦
    macMahonTerm (-1) q (n + 1) - q ^ (n + 1) / (1 + (-q) ^ (n + 1) + q ^ (2 * (n + 1)))
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by dsimp only at h; omega
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1), g n = 0 := fun n hn ↦ by
    have hodd : Odd (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k, by omega⟩
      · exact absurd ⟨k, rfl⟩ hn
    dsimp only [g]
    rw [macMahonTerm_def, hodd.neg_pow, show 1 + (-1 : ℂ) * q ^ (n + 1) + q ^ (2 * (n + 1)) =
      1 + -q ^ (n + 1) + q ^ (2 * (n + 1)) by ring, sub_self]
  have hterm : ∀ k : ℕ, g (2 * k + 1) = 2 * macMahonTerm 1 (q ^ 4) (k + 1) := fun k ↦ by
    dsimp only [g]
    have heven : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
    rw [heven.neg_pow, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      macMahonTerm_def, macMahonTerm_def]
    set x : ℂ := q ^ (2 * (k + 1))
    have hx : ‖x‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hx2 : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
    have hd1 : 1 - x + x ^ 2 ≠ 0 := by
      convert one_add_mul_add_sq_ne_zero_of_mem_macMahonParamSet (a := -1) (by simp) hx using 1
      push_cast; ring
    have hd2 : 1 + x + x ^ 2 ≠ 0 := by
      simpa using one_add_mul_add_sq_ne_zero_of_mem_macMahonParamSet (a := 1) (by simp) hx
    have hd3 : 1 + x ^ 2 + x ^ 4 ≠ 0 := by
      simpa [← pow_mul] using one_add_mul_add_sq_ne_zero_of_mem_macMahonParamSet
        (a := 1) (by simp) hx2
    have hp2 : q ^ (2 * (2 * (k + 1))) = x ^ 2 := by dsimp [x]; rw [← pow_mul]; congr 1; ring
    have hp4 : (q ^ 4) ^ (k + 1) = x ^ 2 := by dsimp [x]; rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hp8 : (q ^ 4) ^ (2 * (k + 1)) = x ^ 4 := by
      dsimp [x]; rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hp2, hp4, hp8, show 1 + (-1 : ℂ) * x + x ^ 2 = 1 - x + x ^ 2 by ring, one_mul]
    field_simp [hd1, hd2, hd3]; ring
  have hs_rhs : Summable fun k : ℕ ↦ 2 * macMahonTerm 1 (q ^ 4) (k + 1) :=
    (summable_macMahonTerm 1 hq4).mul_left 2
  exact ((hinj.hasSum_iff hsupp).mp (hs_rhs.hasSum.congr_fun hterm)).tsum_eq

private lemma qTheta_mul_neg {Q w : ℂ} (hQ : ‖Q‖ < 1) :
    TauCeti.qTheta Q w * TauCeti.qTheta Q (-w) = TauCeti.qTheta (Q ^ 2) (w ^ 2) := by
  rw [TauCeti.qTheta_def, TauCeti.qTheta_def, TauCeti.qTheta_def]
  have h1 := TauCeti.multipliable_qTheta hQ w
  have h2 := TauCeti.multipliable_qTheta hQ (-w)
  calc (1 - w) * (∏' n : ℕ, (1 - Q ^ (n + 1) * w) * (1 - Q ^ (n + 1) * w⁻¹)) *
        ((1 - -w) * ∏' n : ℕ, (1 - Q ^ (n + 1) * -w) * (1 - Q ^ (n + 1) * (-w)⁻¹))
      = ((1 - w) * (1 - -w)) *
          ((∏' n : ℕ, (1 - Q ^ (n + 1) * w) * (1 - Q ^ (n + 1) * w⁻¹)) *
            ∏' n : ℕ, (1 - Q ^ (n + 1) * -w) * (1 - Q ^ (n + 1) * (-w)⁻¹)) := by ring
    _ = (1 - w ^ 2) * ∏' n : ℕ, (1 - (Q ^ 2) ^ (n + 1) * w ^ 2) *
          (1 - (Q ^ 2) ^ (n + 1) * (w ^ 2)⁻¹) := by
        rw [← h1.tprod_mul h2]; congr 1
        · ring
        · refine tprod_congr fun n ↦ ?_
          rw [inv_neg, ← inv_pow, ← pow_mul, mul_comm 2 (n + 1), pow_mul]; ring

/-- **Line 551 (exact bilateral value)**: for $0 < \|q\| < 1$,
$$\sum_{n \in \mathbb{Z}} \frac{q^n}{1 + (-q)^n + q^{2n}} =
  \frac{1}{3}\,\frac{\theta_3(q)^3}{\theta_3(q^3)}.$$ -/
theorem tsum_int_alt_eq_one_third_cubic_theta {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (∑' n : ℤ, q ^ n / (1 + (-q) ^ n + q ^ (2 * n))) =
      (1 / 3 : ℂ) * (thetaThreeSeries q ^ 3 / thetaThreeSeries (q ^ 3)) := by
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℂ, Q = -q := ⟨-q, rfl⟩
  have hQ0 : 0 < ‖Q‖ := by rw [hQ_def, norm_neg]; exact hq0
  have hQ1 : ‖Q‖ < 1 := by rw [hQ_def, norm_neg]; exact hq1
  have hQ2_1 : ‖Q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hQ0.le hQ1 two_ne_zero
  have hQ3_1 : ‖Q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hQ0.le hQ1 (by norm_num)
  obtain ⟨ω, hω_def⟩ : ∃ ω : ℂ, ω = (-1 / 2 : ℂ) + ((Real.sqrt 3 : ℝ) : ℂ) / 2 * I := ⟨_, rfl⟩
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hω_sq : ω ^ 2 + ω + 1 = 0 := by
    rw [hω_def]
    have hI2 : I ^ 2 = -1 := I_sq
    linear_combination (hsq3 * I ^ 2 + 3 * hI2) / 4
  have hω2_sq : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by linear_combination (ω ^ 2 - ω + 1) * hω_sq
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω_sq
  have hω_re : ω.re = -1 / 2 := by rw [hω_def]; simp
  have hω_im : ω.im = Real.sqrt 3 / 2 := by rw [hω_def]; simp
  have hω_norm : ‖ω‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg ω) two_ne_zero).mp ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hω_re, hω_im]
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3) / 4
  have hω_ne : ω ≠ 0 := norm_pos_iff.mp (by linarith)
  have hω2_ne : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω_ne
  have hω_ne1 : ω ≠ 1 := fun h ↦ by rw [h] at hω_sq; norm_num at hω_sq
  have hω2_ne1 : ω ^ 2 ≠ 1 := fun h ↦ by rw [h] at hω2_sq; norm_num at hω2_sq
  have hdiff_ne : ω - ω ^ 2 ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    have h1 : (ω ^ 2).im = -(Real.sqrt 3 / 2) := by
      rw [show ω ^ 2 = -ω - 1 by linear_combination hω_sq]; simp [hω_im]
    rw [sub_im, hω_im, h1, zero_im] at him
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hunit_ne : ∀ {c : ℂ}, ‖c‖ = 1 → c ≠ 1 → ∀ n : ℤ, 1 - c * Q ^ n ≠ 0 :=
    fun {c} hc hc1 n h0 ↦ by
      have heq : c * Q ^ n = 1 := (sub_eq_zero.mp h0).symm
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · have hnorm := congrArg norm heq
        rw [norm_mul, hc, one_mul, norm_zpow, norm_one] at hnorm
        have hgt : 1 < ‖Q‖ ^ n := by
          rw [show n = -((-n).toNat : ℤ) by omega, zpow_neg, zpow_natCast,
            one_lt_inv₀ (pow_pos hQ0 _)]
          exact pow_lt_one₀ hQ0.le hQ1 (by omega)
        linarith
      · rw [zpow_zero, mul_one] at heq; exact hc1 heq
      · have hnorm := congrArg norm heq
        rw [norm_mul, hc, one_mul, norm_zpow, norm_one] at hnorm
        have hlt : ‖Q‖ ^ n < 1 := by
          rw [show n = (n.toNat : ℤ) by omega, zpow_natCast]
          exact pow_lt_one₀ hQ0.le hQ1 (by omega)
        linarith
  have hjk := Complex.tsum_jordan_kronecker_sub hQ0 hQ1 (t := -1) (by simpa using hQ1)
    (by rw [norm_neg, norm_one]; exact (one_lt_inv₀ hQ0).mpr hQ1) (by norm_num) hω_ne hω2_ne
    (hunit_ne hω_norm hω_ne1) (hunit_ne (by rw [norm_pow, hω_norm, one_pow]) hω2_ne1)
  have hterm (n : ℤ) : (-1 : ℂ) ^ n * ((1 - ω * Q ^ n)⁻¹ - (1 - ω ^ 2 * Q ^ n)⁻¹) =
      (ω - ω ^ 2) * (q ^ n / (1 + (-q) ^ n + q ^ (2 * n))) := by
    have hd1 := hunit_ne hω_norm hω_ne1 n
    have hd2 := hunit_ne (by rw [norm_pow, hω_norm, one_pow]) hω2_ne1 n
    have hQ2n : (Q ^ n) ^ 2 = q ^ (2 * n) := by
      have hsqQ : Q ^ (2 : ℤ) = q ^ (2 : ℤ) := by
        rw [hQ_def, zpow_two, zpow_two, neg_mul_neg]
      rw [← zpow_natCast (Q ^ n) 2, ← zpow_mul, show ((2 : ℕ) : ℤ) = 2 from rfl, mul_comm n 2,
        zpow_mul, hsqQ, ← zpow_mul]
    have hprod : (1 - ω * Q ^ n) * (1 - ω ^ 2 * Q ^ n) = 1 + Q ^ n + q ^ (2 * n) := by
      calc (1 - ω * Q ^ n) * (1 - ω ^ 2 * Q ^ n)
          = 1 - (ω + ω ^ 2) * Q ^ n + ω ^ 3 * (Q ^ n) ^ 2 := by ring
        _ = 1 + Q ^ n + q ^ (2 * n) := by rw [hQ2n, hω3]; linear_combination -Q ^ n * hω_sq
    have hd3 : 1 + Q ^ n + q ^ (2 * n) ≠ 0 := hprod ▸ mul_ne_zero hd1 hd2
    have hnum : (-1 : ℂ) ^ n * Q ^ n = q ^ n := by rw [← mul_zpow, hQ_def]; simp
    rw [← hQ_def]
    rw [← hprod] at hd3 ⊢
    field_simp [hd1, hd2, hd3]
    linear_combination (ω - ω ^ 2) * hnum
  simp_rw [hterm, tsum_mul_left] at hjk
  have hP1 := TauCeti.tprod_one_sub_pow_ne_zero hQ1
  have hP2 := TauCeti.tprod_one_sub_pow_ne_zero hQ2_1
  have hP3 := TauCeti.tprod_one_sub_pow_ne_zero hQ3_1
  have hP1p : (∏' n : ℕ, (1 + Q ^ (n + 1))) ≠ 0 := fun h0 ↦ by
    have h := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hQ1
    rw [h0, zero_mul] at h; exact zero_ne_one h
  have hP3p : (∏' n : ℕ, (1 + (Q ^ 3) ^ (n + 1))) ≠ 0 := fun h0 ↦ by
    have h := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hQ3_1
    rw [h0, zero_mul] at h; exact zero_ne_one h
  have h1ω_ne : 1 - ω ≠ 0 := sub_ne_zero.mpr hω_ne1.symm
  have h1ω2_ne : 1 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hω2_ne1.symm
  have hθω := eq_div_of_mul_eq hP1 (TauCeti.qTheta_mul_tprod_of_sq_add_add_one_eq_zero hQ1 hω_sq)
  have hθω2 := eq_div_of_mul_eq hP1 (TauCeti.qTheta_mul_tprod_of_sq_add_add_one_eq_zero hQ1 hω2_sq)
  have hθω_ne : TauCeti.qTheta Q ω ≠ 0 := by
    rw [hθω]; exact div_ne_zero (mul_ne_zero h1ω_ne hP3) hP1
  have hθω2_ne : TauCeti.qTheta Q (ω ^ 2) ≠ 0 := by
    rw [hθω2]; exact div_ne_zero (mul_ne_zero h1ω2_ne hP3) hP1
  have hθ_nω : TauCeti.qTheta Q (ω * -1) =
      TauCeti.qTheta (Q ^ 2) (ω ^ 2) / TauCeti.qTheta Q ω := by
    rw [mul_neg_one]
    exact eq_div_of_mul_eq hθω_ne (by rw [mul_comm]; exact qTheta_mul_neg hQ1)
  have hθ_nω2 : TauCeti.qTheta Q (ω ^ 2 * -1) =
      TauCeti.qTheta (Q ^ 2) ω / TauCeti.qTheta Q (ω ^ 2) := by
    rw [mul_neg_one]; refine eq_div_of_mul_eq hθω2_ne ?_
    rw [mul_comm, qTheta_mul_neg hQ1, show (ω ^ 2) ^ 2 = ω by linear_combination ω * hω3]
  have hθQ2_ω :=
    eq_div_of_mul_eq hP2 (TauCeti.qTheta_mul_tprod_of_sq_add_add_one_eq_zero hQ2_1 hω_sq)
  have hθQ2_ω2 :=
    eq_div_of_mul_eq hP2 (TauCeti.qTheta_mul_tprod_of_sq_add_add_one_eq_zero hQ2_1 hω2_sq)
  have hQ6 : (∏' n : ℕ, (1 - ((Q ^ 2) ^ 3) ^ (n + 1))) =
      (∏' n : ℕ, (1 + (Q ^ 3) ^ (n + 1))) * ∏' n : ℕ, (1 - (Q ^ 3) ^ (n + 1)) := by
    rw [TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow hQ3_1]
    exact tprod_congr fun n ↦ by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; congr 2; ring
  have hconst : (1 - ω ^ 2) / (1 - ω) ^ 2 - (1 - ω) / (1 - ω ^ 2) ^ 2 =
      (2 / 3 : ℂ) * (ω - ω ^ 2) := by
    have ha : (1 - ω) ^ 2 = -3 * ω := by linear_combination hω_sq
    have hb : (1 - ω ^ 2) ^ 2 = -3 * ω ^ 2 := by linear_combination hω2_sq
    have h1 : -3 * ω ≠ 0 := mul_ne_zero (by norm_num) hω_ne
    have h2 : -3 * ω ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hω2_ne
    rw [ha, hb]
    calc (1 - ω ^ 2) / (-3 * ω) - (1 - ω) / (-3 * ω ^ 2)
        = ((1 - ω ^ 2) * ω - (1 - ω)) / (-3 * ω ^ 2) := by field_simp [h1, h2]; ring
      _ = (-2 * (ω - ω ^ 2) * ω ^ 2) / (-3 * ω ^ 2) := by
            congr 1; linear_combination (1 - 2 * ω) * hω3
      _ = (2 / 3 : ℂ) * (ω - ω ^ 2) := by field_simp [hω2_ne]
  have hθq : thetaThreeSeries q = (∏' n : ℕ, (1 - Q ^ (n + 1))) / ∏' n : ℕ, (1 + Q ^ (n + 1)) := by
    simpa [hQ_def] using thetaThreeSeries_neg_eq_tprod_div hQ1
  have hθq3 : thetaThreeSeries (q ^ 3) =
      (∏' n : ℕ, (1 - (Q ^ 3) ^ (n + 1))) / ∏' n : ℕ, (1 + (Q ^ 3) ^ (n + 1)) := by
    simpa [show -(Q ^ 3) = q ^ 3 by rw [hQ_def]; ring] using
      thetaThreeSeries_neg_eq_tprod_div hQ3_1
  rw [hθ_nω, hθ_nω2, hθω, hθω2, hθQ2_ω, hθQ2_ω2, hQ6,
    (TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow hQ1).symm, TauCeti.qTheta_neg_one hQ1] at hjk
  have hfactor : ∀ (A B C D : ℂ), A ≠ 0 → B ≠ 0 → C ≠ 0 → D ≠ 0 →
      A ^ 2 / (2 * B ^ 2) *
        ((1 - ω ^ 2) * (D * C) / (B * A) / ((1 - ω) * C / A) / ((1 - ω) * C / A) -
          (1 - ω) * (D * C) / (B * A) / ((1 - ω ^ 2) * C / A) / ((1 - ω ^ 2) * C / A)) =
        ((1 - ω ^ 2) / (1 - ω) ^ 2 - (1 - ω) / (1 - ω ^ 2) ^ 2) *
          ((1 / 2 : ℂ) * ((A / B) ^ 3 / (C / D))) := fun A B C D hA hB hC hD ↦ by
    field_simp [hA, hB, hC, hD, h1ω_ne, h1ω2_ne]
  rw [hfactor _ _ _ _ hP1 hP1p hP3 hP3p, hconst, ← hθq, ← hθq3] at hjk
  exact mul_left_cancel₀ hdiff_ne (by linear_combination hjk)

/-- **Line 551 (repaired unilateral identity)**: for $\|q\| < 1$,
$$\sum_{n = 0}^\infty \frac{q^{n+1}}{1 + (-q)^{n+1} + q^{2(n+1)}} =
  \frac{1}{6}\left(\frac{\theta_3(q)^3}{\theta_3(q^3)} - 1\right).$$ -/
theorem tsum_nat_alt_eq_one_sixth_sub_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n + 1) / (1 + (-q) ^ (n + 1) + q ^ (2 * (n + 1)))) =
      (thetaThreeSeries q ^ 3 / thetaThreeSeries (q ^ 3) - 1) / 6 := by
  rcases eq_or_ne q 0 with rfl | hqne
  · simp
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hqne
  have hbilat := tsum_int_alt_eq_one_third_cubic_theta hq0 hq
  have hsum_nat := summable_alt_nat hq
  have hneg_eq (m : ℕ) : q ^ (-(m + 1 : ℕ) : ℤ) /
      (1 + (-q) ^ (-(m + 1 : ℕ) : ℤ) + q ^ (2 * (-(m + 1 : ℕ) : ℤ))) =
      q ^ (m + 1) / (1 + (-q) ^ (m + 1) + q ^ (2 * (m + 1))) := by
    have hqm : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hqne
    have hnqm : (-q) ^ (m + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hqne)
    have hsq : ((-q) ^ (m + 1)) ^ 2 = (q ^ (m + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm (m + 1) 2, pow_mul, pow_mul, neg_sq]
    have hq2m : q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 := by rw [mul_comm, pow_mul]
    have hden : 1 + (-q) ^ (m + 1) + (q ^ (m + 1)) ^ 2 ≠ 0 := by
      have hqm1 : ‖(-q) ^ (m + 1)‖ < 1 := by
        rw [norm_pow, norm_neg]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
      have h := one_add_mul_add_sq_ne_zero_of_mem_macMahonParamSet (a := 1) (by simp) hqm1
      simpa only [Int.cast_one, one_mul, hsq] using h
    simp only [mul_neg, zpow_neg, zpow_natCast, show (2 : ℤ) * ((m + 1 : ℕ) : ℤ) =
      ((2 * (m + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hq2m]
    obtain ⟨x, hx_def⟩ : ∃ x : ℂ, x = q ^ (m + 1) := ⟨_, rfl⟩
    obtain ⟨y, hy_def⟩ : ∃ y : ℂ, y = (-q) ^ (m + 1) := ⟨_, rfl⟩
    rw [← hx_def] at hqm hsq hden ⊢
    rw [← hy_def] at hnqm hsq hden ⊢
    have hinv_eq : y⁻¹ * x ^ 2 = y := by rw [← hsq, sq, ← mul_assoc, inv_mul_cancel₀ hnqm, one_mul]
    have hden' : 1 + y⁻¹ + (x ^ 2)⁻¹ ≠ 0 := fun h0 ↦ hden <| by
      have hmul := congrArg (· * x ^ 2) h0
      simp only [zero_mul, add_mul, one_mul, hinv_eq, inv_mul_cancel₀ (pow_ne_zero 2 hqm)] at hmul
      linear_combination hmul
    rw [div_eq_div_iff hden' hden]
    calc x⁻¹ * (1 + y + x ^ 2)
        = x * ((x ^ 2)⁻¹ * (1 + y + x ^ 2)) := by field_simp [hqm]
      _ = x * (1 + y⁻¹ + (x ^ 2)⁻¹) := by
          congr 1; field_simp [hqm, hnqm]; linear_combination hsq
  have hsum_int : Summable fun n : ℤ ↦ q ^ n / (1 + (-q) ^ n + q ^ (2 * n)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨(summable_nat_add_iff 1).mp (hsum_nat.congr fun n ↦ by
      simp only [zpow_natCast, show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by
        push_cast; ring]), (summable_nat_add_iff 1).mp (hsum_nat.congr fun n ↦ (hneg_eq n).symm)⟩
  have hneg : Summable fun m : ℕ ↦ q ^ (-(m + 1 : ℕ) : ℤ) /
      (1 + (-q) ^ (-(m + 1 : ℕ) : ℤ) + q ^ (2 * (-(m + 1 : ℕ) : ℤ))) :=
    hsum_int.comp_injective (i := fun m : ℕ ↦ (-(m + 1 : ℕ) : ℤ)) fun _ _ h ↦ by
      dsimp only at h; omega
  have hsplit : (∑' n : ℤ, q ^ n / (1 + (-q) ^ n + q ^ (2 * n))) =
      1 / 3 + 2 * ∑' m : ℕ, q ^ (m + 1) / (1 + (-q) ^ (m + 1) + q ^ (2 * (m + 1))) := by
    have h1 := hsum_int.hasSum.nat_add_neg_add_one.tsum_eq
    have hnat : Summable fun m : ℕ ↦ q ^ (m : ℤ) / (1 + (-q) ^ (m : ℤ) + q ^ (2 * (m : ℤ))) :=
      hsum_int.comp_injective fun _ _ h ↦ Int.ofNat_inj.mp h
    rw [show (fun m : ℕ ↦ q ^ (m : ℤ) / (1 + (-q) ^ (m : ℤ) + q ^ (2 * (m : ℤ))) +
        q ^ (-((m : ℤ) + 1)) / (1 + (-q) ^ (-((m : ℤ) + 1)) + q ^ (2 * -((m : ℤ) + 1)))) =
        fun m : ℕ ↦ q ^ (m : ℤ) / (1 + (-q) ^ (m : ℤ) + q ^ (2 * (m : ℤ))) +
          q ^ (-(m + 1 : ℕ) : ℤ) / (1 + (-q) ^ (-(m + 1 : ℕ) : ℤ) + q ^ (2 * (-(m + 1 : ℕ) : ℤ)))
        by ext m; simp, hnat.tsum_add hneg, hnat.tsum_eq_zero_add] at h1
    rw [← h1, show q ^ ((0 : ℕ) : ℤ) / (1 + (-q) ^ ((0 : ℕ) : ℤ) + q ^ (2 * ((0 : ℕ) : ℤ))) =
      1 / 3 by norm_num, tsum_congr hneg_eq,
      tsum_congr (f := fun m : ℕ ↦ q ^ (((m + 1 : ℕ) : ℤ)) /
        (1 + (-q) ^ (((m + 1 : ℕ) : ℤ)) + q ^ (2 * (((m + 1 : ℕ) : ℤ)))))
        (g := fun m : ℕ ↦ q ^ (m + 1) / (1 + (-q) ^ (m + 1) + q ^ (2 * (m + 1)))) fun m ↦ by
        simp only [zpow_natCast, show (2 : ℤ) * ((m + 1 : ℕ) : ℤ) = ((2 * (m + 1) : ℕ) : ℤ) by
          push_cast; ring]]
    ring
  rw [hsplit] at hbilat
  linear_combination hbilat / 2

/-- **Line 551 erratum witness**: the printed bilateral sum on line 551 of
`main.tex` does not hold verbatim on $0 < \|q\| < 1$; it fails at
$q = 1 / 2$ because the bilateral sum equals $\frac{1}{3} R$ while the printed right-hand side
equals $\frac{1}{6}(R - 1)$ with $R = \theta_3(1/2)^3 / \theta_3(1/8) > 0$. -/
theorem not_forall_line551_bilateral_verbatim :
    ¬ ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 →
      (∑' n : ℤ, q ^ n / (1 + (-q) ^ n + q ^ (2 * n))) =
        (1 / 6 : ℂ) * (thetaThreeSeries q ^ 3 / thetaThreeSeries (q ^ 3) - 1) := by
  intro h
  have hhalf := h (1 / 2 : ℂ) (by norm_num) (by norm_num)
  rw [tsum_int_alt_eq_one_third_cubic_theta (by norm_num) (by norm_num)] at hhalf
  set R : ℂ := thetaThreeSeries (1 / 2 : ℂ) ^ 3 / thetaThreeSeries ((1 / 2 : ℂ) ^ 3)
  have hR_eq : R = -1 := by linear_combination 6 * hhalf
  have hreal_pos : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ∃ x : ℝ, 0 < x ∧ thetaThreeSeries (r : ℂ) = (x : ℂ) := fun {r} hr0 hr1 ↦ by
    have hsum_r : Summable fun n : ℤ ↦ r ^ (n ^ 2).toNat := by
      have hC := (Complex.hasSum_pow_sq_int (q := (r : ℂ)) (by
        rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1)).summable
      exact (Complex.reCLM.summable hC).congr fun n ↦ by
        simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re]
    refine ⟨∑' n : ℤ, r ^ (n ^ 2).toNat, ?_, ?_⟩
    · linarith [show (1 : ℝ) ≤ ∑' n : ℤ, r ^ (n ^ 2).toNat by
        simpa using hsum_r.le_tsum (0 : ℤ) fun n _ ↦ pow_nonneg hr0 _]
    · rw [thetaThreeSeries_def, Complex.ofReal_tsum]
      exact tsum_congr fun n ↦ by rw [Complex.ofReal_pow]
  obtain ⟨x, hx, hθx⟩ := hreal_pos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨y, hy, hθy⟩ := hreal_pos (by norm_num : (0 : ℝ) ≤ (1 / 2) ^ 3) (by norm_num)
  have hR_real : R = ((x ^ 3 / y : ℝ) : ℂ) := by
    have h1 : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
    have h2 : (1 / 2 : ℂ) ^ 3 = ((((1 / 2 : ℝ) ^ 3 : ℝ) : ℂ)) := by norm_num
    dsimp [R]; rw [h1, hθx, ← h1, h2, hθy]; push_cast; rfl
  have hre := congrArg Complex.re (hR_real.symm.trans hR_eq)
  simp only [ofReal_re, neg_re, one_re] at hre
  linarith [div_pos (pow_pos hx 3) hy]

/-- **Line 558**: alternate theta-quotient formula for $U_1(1, q^4)$ on $\|q\| < 1$:
$$U_1(1, q^4) = \frac{1}{4}\,\frac{\theta_3(-q^3)^3}{\theta_3(-q)} -
  \frac{1}{12}\,\frac{\theta_3(q)^3}{\theta_3(q^3)} - \frac{1}{6}.$$ -/
theorem macMahonSeries_one_one_pow_four {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 1 1 (q ^ 4) =
      (1 / 4 : ℂ) * (thetaThreeSeries (-q ^ 3) ^ 3 / thetaThreeSeries (-q)) -
        (1 / 12 : ℂ) * (thetaThreeSeries q ^ 3 / thetaThreeSeries (q ^ 3)) - 1 / 6 := by
  have h1 := macMahonSeries_neg_one_one_sub_alt_eq hq
  rw [macMahonSeries_neg_one_one_eq_cubic_theta hq, tsum_nat_alt_eq_one_sixth_sub_one hq] at h1
  linear_combination -h1 / 2

/-! ### Weight-$1$ Modularity of $U_1(0, q)$ on $\Gamma_1(4)$ -/

/-- Weight-$1$ mixed quasimodularity of $U_1(0, e^{2\pi i \tau})$ on $\Gamma_1(4)$, obtained from
the even rank-$2$ lattice $\sqrt{2}\,\mathbb{Z}^2$ of level $4$ and Lemma 7.1(1). -/
theorem macMahonUpper_zero_one_mem_mixedQuasiModularSubmodule :
    macMahonUpper 0 1 ∈ mixedQuasiModularSubmodule (Gamma1 4) 1 := by
  have : NeZero √(2 : ℝ) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := √(2 : ℝ) • Submodule.span ℤ (Set.range b)
  have hEven : ZLattice.IsEven L := ZLattice.isEven_sqrt_two_smul_span_orthonormalBasis b
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 * 1 := by simp
  have hlev : ZLattice.level L = 4 := by
    simpa [L] using ZLattice.level_sqrt_smul_span_orthonormalBasis b (m := 2)
  have hΓ : (Gamma1 4).map (mapGL ℝ) = (Gamma1 (ZLattice.level L)).map (mapGL ℝ) := by rw [hlev]
  let θ4 : ModularForm ((Gamma1 4).map (mapGL ℝ)) 1 :=
    ModularForm.mcast rfl (ZLattice.thetaFormOfLevel hEven hdim) hΓ
  have hθ4_val : (⇑θ4 : ℍ → ℂ) = fun τ ↦ thetaThreeUpper τ ^ 2 := by
    ext τ
    rw [show θ4 τ = ZLattice.thetaFormOfLevel hEven hdim τ from
        ModularForm.mcast_apply rfl _ hΓ τ,
      ZLattice.coe_thetaFormOfLevel,
      ZLattice.thetaSeries_smul_span_orthonormalBasis b (Real.sqrt_ne_zero'.mpr two_pos),
      Real.sq_sqrt two_pos.le, Fintype.card_fin, thetaThreeUpper_eq_jacobiTheta_two_mul]
    simp
  have hθ4_mem : (fun τ : ℍ ↦ thetaThreeUpper τ ^ 2) ∈ mixedQuasiModularSubmodule (Gamma1 4) 1 :=
    mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule le_rfl (p := 0)
      (mem_quasiModularSubmodule_zero_iff.mpr ⟨θ4, hθ4_val⟩)
  have hEq : macMahonUpper 0 1 =
      (1 / 4 : ℂ) • ((fun τ : ℍ ↦ thetaThreeUpper τ ^ 2) - Function.const ℍ 1) := by
    ext τ; simp only [Pi.smul_apply, Pi.sub_apply, Function.const_apply, smul_eq_mul,
      macMahonUpper_zero_one]; ring
  rw [hEq]
  exact Submodule.smul_mem _ _ (sub_mem hθ4_mem (const_mem_mixedQuasiModularSubmodule _ _ _))

/-! ### Binary Quadratic Form $a^2 + ab + b^2$ and Parity Split (`lines 569–576`) -/

private lemma tsum_sum_eq {α β : Type*} {f : α ⊕ β → ℂ} (h : Summable f) :
    (∑' x, f x) = (∑' a, f (Sum.inl a)) + ∑' b, f (Sum.inr b) := by
  let isL : α ⊕ β → Bool := Sum.isLeft
  have hfib := h.hasSum.tsum_fiberwise isL
  rw [← hfib.tsum_eq, tsum_fintype, Fintype.sum_bool]
  let eT : α ≃ isL ⁻¹' {true} :=
    { toFun := fun a ↦ ⟨Sum.inl a, rfl⟩
      invFun := fun p ↦ match h : p.1 with
        | Sum.inl a => a
        | Sum.inr _ => False.elim (by have hp := p.2; simp [isL, h] at hp)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl _ => rfl
        | inr _ => simp [isL] at hx }
  let eF : β ≃ isL ⁻¹' {false} :=
    { toFun := fun b ↦ ⟨Sum.inr b, rfl⟩
      invFun := fun p ↦ match h : p.1 with
        | Sum.inl _ => False.elim (by have hp := p.2; simp [isL, h] at hp)
        | Sum.inr b => b
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl _ => simp [isL] at hx
        | inr _ => rfl }
  rw [← eT.tsum_eq, ← eF.tsum_eq]; rfl

/-- The $A_2$ lattice theta series
$\sum_{a, b \in \mathbb{Z}} q^{a^2 + ab + b^2}$ on the open unit disk $\|q\| < 1$. -/
def a2ThetaSeries (q : ℂ) : ℂ := ∑' p : ℤ × ℤ, q ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).toNat

/-- Explicit definition of `a2ThetaSeries`. -/
theorem a2ThetaSeries_def (q : ℂ) :
    a2ThetaSeries q = ∑' p : ℤ × ℤ, q ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).toNat := (rfl)

/-- Summability of the $A_2$ lattice theta series $\sum_{a, b \in \mathbb{Z}} q^{a^2 + ab + b^2}$
on the open unit disk $\|q\| < 1$. -/
theorem summable_a2ThetaSeries_term {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℤ × ℤ ↦ q ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).toNat := by
  set r : ℝ := Real.sqrt ‖q‖
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (norm_nonneg q) hq
  have h1 : Summable fun a : ℤ ↦ r ^ a.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_geometric_of_lt_one hr0 hr1,
      by simpa using summable_geometric_of_lt_one hr0 hr1⟩
  have hprod : Summable fun p : ℤ × ℤ ↦ r ^ p.1.natAbs * r ^ p.2.natAbs :=
    h1.mul_of_nonneg h1 (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨a, b⟩ ↦ ?_) hprod).of_norm
  rw [norm_pow, ← pow_add, show ‖q‖ = r ^ 2 from (Real.sq_sqrt (norm_nonneg q)).symm, ← pow_mul]
  refine pow_le_pow_of_le_one hr0 hr1.le ?_
  have h2 : (a.natAbs : ℤ) + (b.natAbs : ℤ) ≤ 2 * (a ^ 2 + a * b + b ^ 2) := by
    have ha : (a.natAbs : ℤ) ≤ a ^ 2 := by
      rcases le_or_gt 0 a with h | h
      · rw [Int.natAbs_of_nonneg h]; nlinarith
      · rw [show (a.natAbs : ℤ) = -a by omega]; nlinarith
    have hb : (b.natAbs : ℤ) ≤ b ^ 2 := by
      rcases le_or_gt 0 b with h | h
      · rw [Int.natAbs_of_nonneg h]; nlinarith
      · rw [show (b.natAbs : ℤ) = -b by omega]; nlinarith
    nlinarith [sq_nonneg (a + b)]
  have hnn : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  have hc : ((a ^ 2 + a * b + b ^ 2).toNat : ℤ) = a ^ 2 + a * b + b ^ 2 := Int.toNat_of_nonneg hnn
  dsimp only; omega

private def parityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (n, m) => (n - m, 2 * m)
    | Sum.inr (n, m) => (n - m, 2 * m + 1)
  invFun p :=
    if p.2 % 2 = 0 then Sum.inl (p.1 + p.2 / 2, p.2 / 2)
    else Sum.inr (p.1 + (p.2 - 1) / 2, (p.2 - 1) / 2)
  left_inv
    | Sum.inl (n, m) => by simp only [Int.mul_emod_right, ↓reduceIte, Int.mul_ediv_cancel_left _
        (by decide : (2 : ℤ) ≠ 0), sub_add_cancel]
    | Sum.inr (n, m) => by
      have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
      simp only [hmod, ↓reduceIte, hdiv, sub_add_cancel]
  right_inv p := by
    by_cases h : p.2 % 2 = 0
    · simp only [h, ↓reduceIte, add_sub_cancel_right]; exact Prod.ext rfl (by omega)
    · simp only [h, ↓reduceIte, add_sub_cancel_right]; exact Prod.ext rfl (by omega)

/-- **Lines 569–576**: parity split of the $A_2$ binary quadratic form on $\|q\| < 1$:
$$\sum_{a, b \in \mathbb{Z}} q^{a^2 + ab + b^2} =
  \theta_2(q)\theta_2(q^3) + \theta_3(q)\theta_3(q^3).$$ -/
theorem a2ThetaSeries_eq_thetaTwoProd_add_thetaThree {q : ℂ} (hq : ‖q‖ < 1) :
    a2ThetaSeries q = thetaTwoProdSeries q + thetaThreeSeries q * thetaThreeSeries (q ^ 3) := by
  let a2Q : ℤ × ℤ → ℕ := fun p ↦ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).toNat
  have ha2Q_coe (p : ℤ × ℤ) : (a2Q p : ℤ) = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 :=
    Int.toNat_of_nonneg (by nlinarith [sq_nonneg (2 * p.1 + p.2), sq_nonneg p.2])
  have hinl (n m : ℤ) :
      a2Q (parityEquiv (Sum.inl (n, m))) = (n ^ 2).toNat + 3 * (m ^ 2).toNat := by
    have h1 : (a2Q (parityEquiv (Sum.inl (n, m))) : ℤ) = n ^ 2 + 3 * m ^ 2 := by
      rw [ha2Q_coe]; dsimp [parityEquiv]; ring
    have hn := Int.toNat_of_nonneg (sq_nonneg n)
    have hm := Int.toNat_of_nonneg (sq_nonneg m)
    omega
  have hinr (n m : ℤ) :
      a2Q (parityEquiv (Sum.inr (n, m))) =
        1 + (n * (n + 1)).toNat + 3 * (m * (m + 1)).toNat := by
    have h1 : (a2Q (parityEquiv (Sum.inr (n, m))) : ℤ) =
        1 + n * (n + 1) + 3 * (m * (m + 1)) := by
      rw [ha2Q_coe]; dsimp [parityEquiv]; ring
    have hn := Int.toNat_of_nonneg (Int.mul_add_one_nonneg_and_dvd n).1
    have hm := Int.toNat_of_nonneg (Int.mul_add_one_nonneg_and_dvd m).1
    omega
  have hs : Summable fun p : ℤ × ℤ ↦ q ^ a2Q p := summable_a2ThetaSeries_term hq
  have hsum_sum : Summable (fun x : (ℤ × ℤ) ⊕ (ℤ × ℤ) ↦ q ^ a2Q (parityEquiv x)) :=
    parityEquiv.summable_iff.mpr hs
  have hL : Summable fun p : ℤ × ℤ ↦ q ^ ((p.1 ^ 2).toNat + 3 * (p.2 ^ 2).toNat) :=
    (hsum_sum.comp_injective Sum.inl_injective).congr fun ⟨n, m⟩ ↦ by
      dsimp only [Function.comp_apply]; rw [hinl]
  have hR : Summable fun p : ℤ × ℤ ↦
      q ^ (1 + (p.1 * (p.1 + 1)).toNat + 3 * (p.2 * (p.2 + 1)).toNat) :=
    (hsum_sum.comp_injective Sum.inr_injective).congr fun ⟨n, m⟩ ↦ by
      dsimp only [Function.comp_apply]; rw [hinr]
  have hsplit : a2ThetaSeries q =
      (∑' p : ℤ × ℤ, q ^ ((p.1 ^ 2).toNat + 3 * (p.2 ^ 2).toNat)) +
        ∑' p : ℤ × ℤ, q ^ (1 + (p.1 * (p.1 + 1)).toNat + 3 * (p.2 * (p.2 + 1)).toNat) := by
    change (∑' p : ℤ × ℤ, q ^ a2Q p) = _
    rw [← parityEquiv.tsum_eq, tsum_sum_eq hsum_sum]
    congr 1
    · exact tsum_congr fun ⟨n, m⟩ ↦ by rw [hinl]
    · exact tsum_congr fun ⟨n, m⟩ ↦ by rw [hinr]
  have hθ3 : (∑' p : ℤ × ℤ, q ^ ((p.1 ^ 2).toNat + 3 * (p.2 ^ 2).toNat)) =
      thetaThreeSeries q * thetaThreeSeries (q ^ 3) := by
    rw [hL.tsum_prod]
    simp_rw [pow_add, tsum_mul_left, tsum_mul_right, pow_mul, thetaThreeSeries_def]
  have hθ2 : (∑' p : ℤ × ℤ, q ^ (1 + (p.1 * (p.1 + 1)).toNat + 3 * (p.2 * (p.2 + 1)).toNat)) =
      thetaTwoProdSeries q := by
    rw [hR.tsum_prod]
    simp_rw [pow_add, pow_one, tsum_mul_left, tsum_mul_right, thetaTwoProdSeries_def]
    rw [tsum_mul_left]
  rw [hsplit, hθ3, hθ2, add_comm]

/-- Upper half-plane form of the $A_2$ binary quadratic form parity split (`lines 573–575`). -/
theorem a2ThetaSeries_qParam_eq (τ : ℍ) :
    a2ThetaSeries (Function.Periodic.qParam 1 τ) =
      thetaTwoUpper τ * thetaTwoUpper ⟨3 * (τ : ℂ), by
        simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) τ.im_pos⟩ +
      thetaThreeUpper τ * thetaThreeUpper ⟨3 * (τ : ℂ), by
        simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) τ.im_pos⟩ := by
  have hq3 : Function.Periodic.qParam 1 τ ^ 3 =
      Function.Periodic.qParam 1 (⟨3 * (τ : ℂ), by
        simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) τ.im_pos⟩ : ℍ) := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [a2ThetaSeries_eq_thetaTwoProd_add_thetaThree
    (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos),
    thetaTwoProdSeries_qParam_eq, thetaThreeUpper_def, thetaThreeUpper_def, hq3]

/-- **Line 578**: elementary difference identity $U_1(-1, q) - U_1(1, q) = 2 U_1(1, q^2)$ on
$\|q\| < 1$. -/
theorem macMahonSeries_neg_one_one_sub_one_one {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries (-1) 1 q - macMahonSeries 1 1 q = 2 * macMahonSeries 1 1 (q ^ 2) := by
  rw [macMahonSeries_one, macMahonSeries_one, macMahonSeries_one,
    ← (summable_macMahonTerm (-1) hq).tsum_sub (summable_macMahonTerm 1 hq), ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [macMahonTerm_def, macMahonTerm_def, macMahonTerm_def]
  set x : ℂ := q ^ (n + 1)
  have hx : ‖x‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  have hx2 : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
  have hd1 : 1 - x + x ^ 2 ≠ 0 := by
    convert one_add_mul_add_sq_ne_zero_of_mem_macMahonParamSet (a := -1) (by simp) hx using 1
    push_cast; ring
  have hd2 : 1 + x + x ^ 2 ≠ 0 := by
    simpa using one_add_mul_add_sq_ne_zero_of_mem_macMahonParamSet (a := 1) (by simp) hx
  have hd3 : 1 + x ^ 2 + x ^ 4 ≠ 0 := by
    simpa [← pow_mul] using
      one_add_mul_add_sq_ne_zero_of_mem_macMahonParamSet (a := 1) (by simp) hx2
  have hp2 : q ^ (2 * (n + 1)) = x ^ 2 := by dsimp [x]; rw [mul_comm, pow_mul]
  have hq2p : (q ^ 2) ^ (n + 1) = x ^ 2 := by dsimp [x]; rw [← pow_mul, mul_comm, pow_mul]
  have hq4p : (q ^ 2) ^ (2 * (n + 1)) = x ^ 4 := by
    dsimp [x]; rw [← pow_mul, ← pow_mul]; congr 1; ring
  rw [hp2, hq2p, hq4p, show 1 + (-1 : ℂ) * x + x ^ 2 = 1 - x + x ^ 2 by ring, one_mul, one_mul]
  field_simp [hd1, hd2, hd3]; ring

end Papers.arxiv_2409_20400

end
