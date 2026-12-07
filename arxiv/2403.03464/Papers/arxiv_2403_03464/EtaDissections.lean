module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v2),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03464.QSeriesPrereqs

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Appendix A Eta-Quotient 2-Dissections and Cubic Identities

This module formalizes Lemmas 4 and 5 from Appendix A of Bouwknegt, Chern, and Han,
*"q-Identities for parafermion theories"* (`arXiv:2403.03464v2`), over $\mathbb{C}$ on the open
unit disk $\lVert q \rVert < 1$, using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_03464.two_dissection_inv_eulerE_sq`: Lemma 4, `\eqref{eq:2-dis-1/E1^2}`.
* `Papers.arxiv_2403_03464.two_dissection_eulerE_sq`: Lemma 4, `\eqref{eq:2-dis-E1^2}`.
* `Papers.arxiv_2403_03464.two_dissection_inv_eulerE_mul_cube`:
  Lemma 4, `\eqref{eq:2-dis-1/E1E3}`.
* `Papers.arxiv_2403_03464.two_dissection_eulerE_mul_cube`: Lemma 4, `\eqref{eq:2-dis-E1E3}`.
* `Papers.arxiv_2403_03464.two_dissection_eulerE_cube_div_cube`:
  Lemma 4, `\eqref{eq:2-dis-E1^3/E3}`.
* `Papers.arxiv_2403_03464.two_dissection_eulerE_cube_div_cube_inv`:
  Lemma 4, `\eqref{eq:2-dis-E3/E1^3}`.
* `Papers.arxiv_2403_03464.two_dissection_eulerE_cube_pow_three_div`:
  Lemma 4, `\eqref{eq:2-dis-E3^3/E1}`.
* `Papers.arxiv_2403_03464.cubic_eta_identity_add`: Lemma 5, `\eqref{eq:13-1}`.
* `Papers.arxiv_2403_03464.cubic_eta_identity_sub`: Lemma 5, `\eqref{eq:13-2}`.

## Source correspondence

* Appendix A, Lemma 4 (`\eqref{eq:2-dis-1/E1^2}`--`\eqref{eq:2-dis-E3^3/E1}`):
  `two_dissection_inv_eulerE_sq`, `two_dissection_eulerE_sq`,
  `two_dissection_inv_eulerE_mul_cube`, `two_dissection_eulerE_mul_cube`,
  `two_dissection_eulerE_cube_div_cube`, `two_dissection_eulerE_cube_div_cube_inv`,
  `two_dissection_eulerE_cube_pow_three_div`.
* Appendix A, Lemma 5 (`\eqref{eq:13-1}`, `\eqref{eq:13-2}`):
  `cubic_eta_identity_add`, `cubic_eta_identity_sub`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03464

/-! ### Private analytic and product helpers -/

section Helpers

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma eulerE_zero : eulerE 0 = 1 := by
  simp [eulerE_def]

private lemma two_mul_int_mul_pred_div_two (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd

private lemma two_mul_int_mul_succ_div_two (n : ℤ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_succ_self n).two_dvd

private lemma qPochhammerInf_neg_self_eq {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q = eulerE (q ^ 2) / eulerE q := by
  have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  simp only [eulerE_def] at hE1 ⊢
  exact eq_div_of_mul_eq hE1 (by rw [mul_comm]; exact hsq.symm)

private lemma qPochhammerInf_neg_odd_eq {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) = eulerE (q ^ 2) ^ 2 / (eulerE q * eulerE (q ^ 4)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h2 := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h2
  have h3 := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [← sq] at h3
  have h4 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 2) hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at h4
  have hq_odd_ne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_ne_zero hq2
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_ne_zero hq4
  simp only [eulerE_def] at hE1 hE2 hE4 ⊢
  have hA : TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) :=
    eq_div_of_mul_eq hE4 h4.symm
  have hB : TauCeti.qPochhammerInf q (q ^ 2) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
    eq_div_of_mul_eq hE2 h3.symm
  have hC : TauCeti.qPochhammerInf (-q) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) / TauCeti.qPochhammerInf q (q ^ 2) :=
    eq_div_of_mul_eq hq_odd_ne (by rw [mul_comm]; exact h2.symm)
  rw [hC, hA, hB]
  field_simp [hE1, hE2, hE4]

private lemma qPochhammer_cube_roots {ω a q : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (N : ℕ) :
    TauCeti.qPochhammer a q N * TauCeti.qPochhammer (ω * a) q N *
        TauCeti.qPochhammer (ω ^ 2 * a) q N =
      TauCeti.qPochhammer (a ^ 3) (q ^ 3) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [TauCeti.qPochhammer_succ]
    have hstep : (1 - a * q ^ N) * (1 - ω * a * q ^ N) * (1 - ω ^ 2 * a * q ^ N) =
        1 - a ^ 3 * (q ^ 3) ^ N := by
      have hq3 : (q ^ 3) ^ N = (q ^ N) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hq3]
      linear_combination (a ^ 3 * (q ^ N) ^ 3 * (1 - ω) + a ^ 2 * (q ^ N) ^ 2 * ω - a * q ^ N) * hω
    calc
      TauCeti.qPochhammer a q N * (1 - a * q ^ N) *
          (TauCeti.qPochhammer (ω * a) q N * (1 - ω * a * q ^ N)) *
          (TauCeti.qPochhammer (ω ^ 2 * a) q N * (1 - ω ^ 2 * a * q ^ N))
        = (TauCeti.qPochhammer a q N * TauCeti.qPochhammer (ω * a) q N *
            TauCeti.qPochhammer (ω ^ 2 * a) q N) *
          ((1 - a * q ^ N) * (1 - ω * a * q ^ N) * (1 - ω ^ 2 * a * q ^ N)) := by ring
      _ = TauCeti.qPochhammer (a ^ 3) (q ^ 3) N * (1 - a ^ 3 * (q ^ 3) ^ N) := by rw [ih, hstep]

private lemma qPochhammerInf_cube_roots {ω a q : ℂ} (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0) :
    TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (ω * a) q *
        TauCeti.qPochhammerInf (ω ^ 2 * a) q =
      TauCeti.qPochhammerInf (a ^ 3) (q ^ 3) := by
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hlim1 : Filter.Tendsto
      (fun N ↦ TauCeti.qPochhammer a q N * TauCeti.qPochhammer (ω * a) q N *
        TauCeti.qPochhammer (ω ^ 2 * a) q N)
      Filter.atTop
      (nhds (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (ω * a) q *
        TauCeti.qPochhammerInf (ω ^ 2 * a) q)) :=
    ((TauCeti.tendsto_qPochhammer hq a).mul (TauCeti.tendsto_qPochhammer hq (ω * a))).mul
      (TauCeti.tendsto_qPochhammer hq (ω ^ 2 * a))
  have hlim2 : Filter.Tendsto (fun N ↦ TauCeti.qPochhammer (a ^ 3) (q ^ 3) N) Filter.atTop
      (nhds (TauCeti.qPochhammerInf (a ^ 3) (q ^ 3))) :=
    TauCeti.tendsto_qPochhammer hq3 (a ^ 3)
  exact tendsto_nhds_unique (by simpa only [qPochhammer_cube_roots hω] using hlim1) hlim2

end Helpers

/-! ### Lemma 4, Parts 1--2: 2-Dissections of $1 / E(q)^2$ and $E(q)^2$ -/

section DissectionSq

private def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv := by
    rintro (k | k)
    · dsimp only; split_ifs with h
      · exact congrArg Sum.inl (by omega)
      · omega
    · dsimp only; split_ifs with h
      · omega
      · exact congrArg Sum.inr (by omega)
  right_inv := by
    intro n; dsimp only; split_ifs with h <;> dsimp only <;> omega

private lemma ramanujanPhi_two_dissection {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi q = ramanujanPhi (q ^ 4) + 2 * q * ramanujanPsi (q ^ 8) := by
  have hs := summable_ramanujanPhi hq
  rw [ramanujanPhi_def, ← intEvenOddEquiv.tsum_eq]
  have hs_even : Summable fun k : ℤ ↦ q ^ ((2 * k).natAbs ^ 2) :=
    hs.comp_injective fun a b h ↦ by omega
  have hs_odd : Summable fun k : ℤ ↦ q ^ ((2 * k + 1).natAbs ^ 2) :=
    hs.comp_injective fun a b h ↦ by omega
  rw [(HasSum.sum (f := fun c : ℤ ⊕ ℤ ↦ q ^ ((intEvenOddEquiv c).natAbs ^ 2))
    hs_even.hasSum hs_odd.hasSum).tsum_eq]
  have heven : (∑' k : ℤ, q ^ ((2 * k).natAbs ^ 2)) = ramanujanPhi (q ^ 4) := by
    rw [ramanujanPhi_def]
    refine tsum_congr fun k ↦ ?_
    rw [← pow_mul]
    congr 1
    have hnat : (2 * k).natAbs = 2 * k.natAbs := by
      rw [Int.natAbs_mul]; rfl
    rw [hnat]; ring
  have hodd : (∑' k : ℤ, q ^ ((2 * k + 1).natAbs ^ 2)) = 2 * q * ramanujanPsi (q ^ 8) := by
    rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ ↦ q ^ ((2 * k + 1).natAbs ^ 2))
      (hs_odd.comp_injective Int.ofNat_injective)
      (hs_odd.comp_injective fun a b h ↦ by omega)]
    have hpos : (∑' m : ℕ, q ^ ((2 * (m : ℤ) + 1).natAbs ^ 2)) = q * ramanujanPsi (q ^ 8) := by
      rw [ramanujanPsi_def, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hnat : (2 * (m : ℤ) + 1).natAbs = 2 * m + 1 := by omega
      have h2m : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
      have hexp : (2 * m + 1) ^ 2 = 1 + 8 * (m * (m + 1) / 2) := by
        have : 8 * (m * (m + 1) / 2) = 4 * (m * (m + 1)) := by omega
        rw [this]; ring
      rw [hnat, hexp, pow_add, pow_one, pow_mul]
    have hneg : (∑' m : ℕ, q ^ ((2 * (-((m : ℤ) + 1)) + 1).natAbs ^ 2)) =
        q * ramanujanPsi (q ^ 8) := by
      rw [← hpos]
      refine tsum_congr fun m ↦ ?_
      have hnat : (2 * (-((m : ℤ) + 1)) + 1).natAbs = (2 * (m : ℤ) + 1).natAbs := by omega
      rw [hnat]
    rw [hpos, hneg]; ring
  rw [heven, hodd]

/-- Lemma 4, Part 1 (`\eqref{eq:2-dis-1/E1^2}`): 2-dissection of $1 / E(q)^2$ for
$\lVert q \rVert < 1$. -/
theorem two_dissection_inv_eulerE_sq {q : ℂ} (hq : ‖q‖ < 1) :
    1 / eulerE q ^ 2 =
      eulerE (q ^ 8) ^ 5 / (eulerE (q ^ 2) ^ 5 * eulerE (q ^ 16) ^ 2) +
        2 * q * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 16) ^ 2 /
          (eulerE (q ^ 2) ^ 5 * eulerE (q ^ 8)) := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hq8 : ‖q ^ 8‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h := ramanujanPhi_two_dissection hq
  rw [ramanujanPhi_eq_prod hq, ramanujanPhi_eq_prod hq4, ramanujanPsi_eq_prod hq8] at h
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show (q ^ 4) ^ 4 = q ^ 16 by ring,
    show (q ^ 8) ^ 2 = q ^ 16 by ring] at h
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE8 : eulerE (q ^ 8) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE16 : eulerE (q ^ 16) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hmul := congrArg (· * (eulerE (q ^ 4) ^ 2 / eulerE (q ^ 2) ^ 5)) h
  calc
    1 / eulerE q ^ 2
      = eulerE (q ^ 2) ^ 5 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) *
          (eulerE (q ^ 4) ^ 2 / eulerE (q ^ 2) ^ 5) := by field_simp [hE1, hE2, hE4]
    _ = (eulerE (q ^ 8) ^ 5 / (eulerE (q ^ 4) ^ 2 * eulerE (q ^ 16) ^ 2) +
          2 * q * (eulerE (q ^ 16) ^ 2 / eulerE (q ^ 8))) *
          (eulerE (q ^ 4) ^ 2 / eulerE (q ^ 2) ^ 5) := hmul
    _ = eulerE (q ^ 8) ^ 5 / (eulerE (q ^ 2) ^ 5 * eulerE (q ^ 16) ^ 2) +
          2 * q * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 16) ^ 2 /
            (eulerE (q ^ 2) ^ 5 * eulerE (q ^ 8)) := by field_simp [hE2, hE4, hE8, hE16]

/-- Lemma 4, Part 2 (`\eqref{eq:2-dis-E1^2}`): 2-dissection of $E(q)^2$ for
$\lVert q \rVert < 1$. -/
theorem two_dissection_eulerE_sq {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE q ^ 2 =
      eulerE (q ^ 2) * eulerE (q ^ 8) ^ 5 / (eulerE (q ^ 4) ^ 2 * eulerE (q ^ 16) ^ 2) -
        2 * q * eulerE (q ^ 2) * eulerE (q ^ 16) ^ 2 / eulerE (q ^ 8) := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have h := two_dissection_inv_eulerE_sq hnq
  rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 4 = q ^ 4 by ring,
    show (-q) ^ 8 = q ^ 8 by ring, show (-q) ^ 16 = q ^ 16 by ring, eulerE_neg_eq hq] at h
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE8 : eulerE (q ^ 8) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE16 : eulerE (q ^ 16) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hmul := congrArg (· * (eulerE (q ^ 2) ^ 6 / eulerE (q ^ 4) ^ 2)) h
  calc
    eulerE q ^ 2
      = 1 / (eulerE (q ^ 2) ^ 3 / (eulerE q * eulerE (q ^ 4))) ^ 2 *
          (eulerE (q ^ 2) ^ 6 / eulerE (q ^ 4) ^ 2) := by field_simp [hE1, hE2, hE4]
    _ = (eulerE (q ^ 8) ^ 5 / (eulerE (q ^ 2) ^ 5 * eulerE (q ^ 16) ^ 2) +
          2 * (-q) * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 16) ^ 2 /
            (eulerE (q ^ 2) ^ 5 * eulerE (q ^ 8))) *
          (eulerE (q ^ 2) ^ 6 / eulerE (q ^ 4) ^ 2) := hmul
    _ = eulerE (q ^ 2) * eulerE (q ^ 8) ^ 5 / (eulerE (q ^ 4) ^ 2 * eulerE (q ^ 16) ^ 2) -
          2 * q * eulerE (q ^ 2) * eulerE (q ^ 16) ^ 2 / eulerE (q ^ 8) := by
        field_simp [hE2, hE4, hE8, hE16]; ring

end DissectionSq

/-! ### Lemma 4, Parts 3--4: 2-Dissections of $1 / (E(q) E(q^3))$ and $E(q) E(q^3)$ -/

section DissectionE1E3

private lemma ramanujanPhi_zero : ramanujanPhi 0 = 1 := by
  rw [ramanujanPhi_def, tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn; exact zero_pow (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn))

private lemma ramanujanPsi_zero : ramanujanPsi 0 = 1 := by
  rw [ramanujanPsi_def, tsum_eq_single 0]
  · simp
  · intro n hn
    have hpos : n * (n + 1) / 2 ≠ 0 := by
      cases n with
      | zero => exact absurd rfl hn
      | succ m =>
        have : 2 ≤ (m + 1) * (m + 1 + 1) := by nlinarith
        omega
    exact zero_pow hpos

private lemma summable_norm_psi_succ {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ ‖q ^ (n * (n + 1) / 2)‖ := by
  have h1 : Summable fun n : ℤ ↦ ‖q ^ (n * (n - 1) / 2)‖ := by
    refine (QCalculus.summable_norm_jacobi_triple_product hq one_ne_zero).congr fun n ↦ ?_
    simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, mul_one]
  refine ((Equiv.neg ℤ).summable_iff.mpr h1).congr fun n ↦ ?_
  have hmul : (-n) * (-n - 1) = n * (n + 1) := by ring
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [hmul]

private lemma two_mul_ramanujanPsi_succ {q : ℂ} (hq : ‖q‖ < 1) :
    2 * ramanujanPsi q = ∑' n : ℤ, q ^ (n * (n + 1) / 2) := by
  have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq one_ne_zero
  simp only [one_zpow, mul_one, div_one] at hjtp
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (-1 : ℂ)
  rw [show (1 : ℂ) - -1 = 2 by ring, neg_one_mul] at hshift
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hneg := qPochhammerInf_neg_self_eq hq
  have hpred : 2 * ramanujanPsi q = ∑' n : ℤ, q ^ (n * (n - 1) / 2) := by
    rw [hjtp, hshift, hneg, ramanujanPsi_eq_prod hq]
    simp only [eulerE_def] at hE1 ⊢
    field_simp [hE1]
  rw [hpred, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hmul : (-n) * (-n - 1) = n * (n + 1) := by ring
  simp only [Equiv.neg_apply]
  rw [hmul]

private lemma summable_norm_phi_zpow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ ‖q ^ (n ^ 2)‖ := by
  have hgeom : Summable fun n : ℤ ↦ ‖q‖ ^ n.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa only [Int.natAbs_natCast] using summable_geometric_of_lt_one (norm_nonneg q) hq,
      by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        summable_geometric_of_lt_one (norm_nonneg q) hq⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [← Int.natAbs_sq, ← Nat.cast_pow, zpow_natCast, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_self_pow two_ne_zero n.natAbs)

private def psiCubeEquiv : Fin 4 × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | (⟨0, _⟩, j, k) => (j + 3 * k, j - k)
    | (⟨1, _⟩, j, k) => (j + 3 * k + 1, j - k - 1)
    | (⟨2, _⟩, j, k) => (-1 - j - 3 * k, j - k)
    | (⟨3, _⟩, j, k) => (-2 - j - 3 * k, j - k - 1)
  invFun p :=
    if (p.1 - p.2) % 2 = 0 then
      if (p.1 - p.2) % 4 = 0 then (0, p.2 + (p.1 - p.2) / 4, (p.1 - p.2) / 4)
      else (1, p.2 + (p.1 - p.2 - 2) / 4 + 1, (p.1 - p.2 - 2) / 4)
    else
      if (p.1 + p.2) % 4 = 3 then (2, p.2 + (-1 - p.1 - p.2) / 4, (-1 - p.1 - p.2) / 4)
      else (3, p.2 + (-3 - p.1 - p.2) / 4 + 1, (-3 - p.1 - p.2) / 4)
  left_inv := by
    rintro ⟨⟨r, hr⟩, j, k⟩
    interval_cases r <;> dsimp only <;>
      split_ifs <;>
        first | omega | exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  right_inv := by
    rintro ⟨m, n⟩
    dsimp only
    split_ifs <;> dsimp only <;> exact Prod.ext (by omega) (by omega)

private lemma ramanujanPsi_mul_cube_two_dissection {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPsi q * ramanujanPsi (q ^ 3) =
      ramanujanPsi (q ^ 4) * ramanujanPhi (q ^ 6) +
        q * ramanujanPhi (q ^ 2) * ramanujanPsi (q ^ 12) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [ramanujanPsi_zero, ramanujanPhi_zero]
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hq12 : ‖q ^ 12‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hA := summable_norm_psi_succ hq
    have hB := summable_norm_psi_succ hq3
    set F : ℤ × ℤ → ℂ := fun p ↦ q ^ (p.1 * (p.1 + 1) / 2 + 3 * (p.2 * (p.2 + 1) / 2))
    have hF_term : ∀ p : ℤ × ℤ,
        q ^ (p.1 * (p.1 + 1) / 2) * (q ^ 3) ^ (p.2 * (p.2 + 1) / 2) = F p := fun p ↦ by
      dsimp only [F]; rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0]; rfl
    have hsum_all : Summable F := (summable_mul_of_summable_norm hA hB).congr hF_term
    have h4lhs : 4 * (ramanujanPsi q * ramanujanPsi (q ^ 3)) = ∑' p : ℤ × ℤ, F p := by
      calc
        4 * (ramanujanPsi q * ramanujanPsi (q ^ 3))
          = (2 * ramanujanPsi q) * (2 * ramanujanPsi (q ^ 3)) := by ring
        _ = (∑' m : ℤ, q ^ (m * (m + 1) / 2)) * (∑' n : ℤ, (q ^ 3) ^ (n * (n + 1) / 2)) := by
            rw [two_mul_ramanujanPsi_succ hq, two_mul_ramanujanPsi_succ hq3]
        _ = ∑' p : ℤ × ℤ, q ^ (p.1 * (p.1 + 1) / 2) * (q ^ 3) ^ (p.2 * (p.2 + 1) / 2) :=
            tsum_mul_tsum_of_summable_norm hA hB
        _ = ∑' p : ℤ × ℤ, F p := tsum_congr hF_term
    have hsum_comp : Summable fun c : Fin 4 × (ℤ × ℤ) ↦ F (psiCubeEquiv c) :=
      psiCubeEquiv.summable_iff.mpr hsum_all
    set T : Fin 4 → ℂ := fun r ↦ ∑' p : ℤ × ℤ, F (psiCubeEquiv (r, p))
    have hsplit : (∑' p : ℤ × ℤ, F p) = T 0 + T 1 + T 2 + T 3 := by
      rw [← psiCubeEquiv.tsum_eq,
        hsum_comp.tsum_prod' (fun r ↦ hsum_comp.comp_injective (fun a b h ↦ by simpa using h)),
        tsum_fintype, Fin.sum_univ_four]
    have hT0 : T 0 = 2 * (ramanujanPsi (q ^ 4) * ramanujanPhi (q ^ 6)) := by
      have hcongr : ∀ p : ℤ × ℤ, F (psiCubeEquiv (0, p)) =
          (q ^ 4) ^ (p.1 * (p.1 + 1) / 2) * (q ^ 6) ^ (p.2 ^ 2) := fun ⟨j, k⟩ ↦ by
        dsimp only [F, psiCubeEquiv, Equiv.coe_fn_mk]
        rw [← zpow_natCast q 4, ← zpow_natCast q 6, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0]
        congr 1
        have h1 := two_mul_int_mul_succ_div_two (j + 3 * k)
        have h2 := two_mul_int_mul_succ_div_two (j - k)
        have h3 := two_mul_int_mul_succ_div_two j
        have halg : (j + 3 * k) * (j + 3 * k + 1) + 3 * ((j - k) * (j - k + 1)) =
            4 * (j * (j + 1)) + 12 * k ^ 2 := by ring
        push_cast; omega
      simp only [T, hcongr]
      rw [← tsum_mul_tsum_of_summable_norm (summable_norm_psi_succ hq4)
        (summable_norm_phi_zpow hq6), ← two_mul_ramanujanPsi_succ hq4,
        ← ramanujanPhi_eq_tsum_zpow]
      ring
    have hT2 : T 2 = T 0 := by
      refine tsum_congr fun ⟨j, k⟩ ↦ ?_
      dsimp only [F, psiCubeEquiv, Equiv.coe_fn_mk]
      have hmul : (-1 - j - 3 * k) * (-1 - j - 3 * k + 1) = (j + 3 * k) * (j + 3 * k + 1) := by ring
      rw [hmul]
    have hT1 : T 1 = 2 * (q * ramanujanPhi (q ^ 2) * ramanujanPsi (q ^ 12)) := by
      have hcongr : ∀ p : ℤ × ℤ, F (psiCubeEquiv (1, p)) =
          q * ((q ^ 2) ^ (p.1 ^ 2) * (q ^ 12) ^ (p.2 * (p.2 + 1) / 2)) := fun ⟨j, k⟩ ↦ by
        dsimp only [F, psiCubeEquiv, Equiv.coe_fn_mk]
        rw [← zpow_natCast q 2, ← zpow_natCast q 12, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0,
          show q * q ^ ((2 : ℕ) * j ^ 2 + (12 : ℕ) * (k * (k + 1) / 2)) =
            q ^ (1 + ((2 : ℕ) * j ^ 2 + (12 : ℕ) * (k * (k + 1) / 2))) by
              rw [zpow_add₀ hq0 1, zpow_one]]
        congr 1
        have h1 := two_mul_int_mul_succ_div_two (j + 3 * k + 1)
        have h2 := two_mul_int_mul_succ_div_two (j - k - 1)
        have h3 := two_mul_int_mul_succ_div_two k
        have halg : (j + 3 * k + 1) * (j + 3 * k + 1 + 1) + 3 * ((j - k - 1) * (j - k - 1 + 1)) =
            2 + 4 * j ^ 2 + 12 * (k * (k + 1)) := by ring
        push_cast; omega
      simp only [T, hcongr]
      rw [tsum_mul_left,
        ← tsum_mul_tsum_of_summable_norm (summable_norm_phi_zpow hq2)
          (summable_norm_psi_succ hq12),
        ← ramanujanPhi_eq_tsum_zpow, ← two_mul_ramanujanPsi_succ hq12]
      ring
    have hT3 : T 3 = T 1 := by
      refine tsum_congr fun ⟨j, k⟩ ↦ ?_
      dsimp only [F, psiCubeEquiv, Equiv.coe_fn_mk]
      have hmul : (-2 - j - 3 * k) * (-2 - j - 3 * k + 1) =
          (j + 3 * k + 1) * (j + 3 * k + 1 + 1) := by ring
      rw [hmul]
    rw [hsplit, hT2, hT3, hT0, hT1] at h4lhs
    linear_combination h4lhs / 4

private lemma eulerE_ne_zero_set {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE q ≠ 0 ∧ eulerE (q ^ 2) ≠ 0 ∧ eulerE (q ^ 3) ≠ 0 ∧ eulerE (q ^ 4) ≠ 0 ∧
      eulerE (q ^ 6) ≠ 0 ∧ eulerE (q ^ 8) ≠ 0 ∧ eulerE (q ^ 12) ≠ 0 ∧ eulerE (q ^ 24) ≠ 0 :=
  ⟨eulerE_ne_zero hq, eulerE_pow_ne_zero hq (by norm_num), eulerE_pow_ne_zero hq (by norm_num),
    eulerE_pow_ne_zero hq (by norm_num), eulerE_pow_ne_zero hq (by norm_num),
    eulerE_pow_ne_zero hq (by norm_num), eulerE_pow_ne_zero hq (by norm_num),
    eulerE_pow_ne_zero hq (by norm_num)⟩

/-- Lemma 4, Part 3 (`\eqref{eq:2-dis-1/E1E3}`): 2-dissection of $1 / (E(q) E(q^3))$ for
$\lVert q \rVert < 1$. -/
theorem two_dissection_inv_eulerE_mul_cube {q : ℂ} (hq : ‖q‖ < 1) :
    1 / (eulerE q * eulerE (q ^ 3)) =
      eulerE (q ^ 8) ^ 2 * eulerE (q ^ 12) ^ 5 /
          (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 4) * eulerE (q ^ 6) ^ 4 * eulerE (q ^ 24) ^ 2) +
        q * eulerE (q ^ 4) ^ 5 * eulerE (q ^ 24) ^ 2 /
          (eulerE (q ^ 2) ^ 4 * eulerE (q ^ 6) ^ 2 * eulerE (q ^ 8) ^ 2 * eulerE (q ^ 12)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hq12 : ‖q ^ 12‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h := ramanujanPsi_mul_cube_two_dissection hq
  rw [ramanujanPsi_eq_prod hq, ramanujanPsi_eq_prod hq3, ramanujanPsi_eq_prod hq4,
    ramanujanPhi_eq_prod hq6, ramanujanPhi_eq_prod hq2, ramanujanPsi_eq_prod hq12] at h
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 4) ^ 2 = q ^ 8 by ring,
    show (q ^ 6) ^ 2 = q ^ 12 by ring, show (q ^ 6) ^ 4 = q ^ 24 by ring,
    show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 2) ^ 4 = q ^ 8 by ring,
    show (q ^ 12) ^ 2 = q ^ 24 by ring] at h
  obtain ⟨hE1, hE2, hE3, hE4, hE6, hE8, hE12, hE24⟩ := eulerE_ne_zero_set hq
  have hmul := congrArg (· / (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 6) ^ 2)) h
  calc
    1 / (eulerE q * eulerE (q ^ 3))
      = eulerE (q ^ 2) ^ 2 / eulerE q * (eulerE (q ^ 6) ^ 2 / eulerE (q ^ 3)) /
          (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 6) ^ 2) := by field_simp [hE1, hE2, hE3, hE6]
    _ = (eulerE (q ^ 8) ^ 2 / eulerE (q ^ 4) *
            (eulerE (q ^ 12) ^ 5 / (eulerE (q ^ 6) ^ 2 * eulerE (q ^ 24) ^ 2)) +
          q * (eulerE (q ^ 4) ^ 5 / (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 8) ^ 2)) *
            (eulerE (q ^ 24) ^ 2 / eulerE (q ^ 12))) /
          (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 6) ^ 2) := hmul
    _ = eulerE (q ^ 8) ^ 2 * eulerE (q ^ 12) ^ 5 /
            (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 4) * eulerE (q ^ 6) ^ 4 * eulerE (q ^ 24) ^ 2) +
          q * eulerE (q ^ 4) ^ 5 * eulerE (q ^ 24) ^ 2 /
            (eulerE (q ^ 2) ^ 4 * eulerE (q ^ 6) ^ 2 * eulerE (q ^ 8) ^ 2 * eulerE (q ^ 12)) := by
        field_simp [hE2, hE4, hE6, hE8, hE12, hE24]

/-- Lemma 4, Part 4 (`\eqref{eq:2-dis-E1E3}`): 2-dissection of $E(q) E(q^3)$ for
$\lVert q \rVert < 1$. -/
theorem two_dissection_eulerE_mul_cube {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE q * eulerE (q ^ 3) =
      eulerE (q ^ 2) * eulerE (q ^ 8) ^ 2 * eulerE (q ^ 12) ^ 4 /
          (eulerE (q ^ 4) ^ 2 * eulerE (q ^ 6) * eulerE (q ^ 24) ^ 2) -
        q * eulerE (q ^ 4) ^ 4 * eulerE (q ^ 6) * eulerE (q ^ 24) ^ 2 /
          (eulerE (q ^ 2) * eulerE (q ^ 8) ^ 2 * eulerE (q ^ 12) ^ 2) := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h := two_dissection_inv_eulerE_mul_cube hnq
  rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 3 = -(q ^ 3) by ring,
    show (-q) ^ 4 = q ^ 4 by ring, show (-q) ^ 6 = q ^ 6 by ring,
    show (-q) ^ 8 = q ^ 8 by ring, show (-q) ^ 12 = q ^ 12 by ring,
    show (-q) ^ 24 = q ^ 24 by ring, eulerE_neg_eq hq, eulerE_neg_eq hq3,
    show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at h
  obtain ⟨hE1, hE2, hE3, hE4, hE6, hE8, hE12, hE24⟩ := eulerE_ne_zero_set hq
  have hmul := congrArg (· * (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6) ^ 3 /
      (eulerE (q ^ 4) * eulerE (q ^ 12)))) h
  calc
    eulerE q * eulerE (q ^ 3)
      = 1 / (eulerE (q ^ 2) ^ 3 / (eulerE q * eulerE (q ^ 4)) *
            (eulerE (q ^ 6) ^ 3 / (eulerE (q ^ 3) * eulerE (q ^ 12)))) *
          (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6) ^ 3 / (eulerE (q ^ 4) * eulerE (q ^ 12))) := by
        field_simp [hE1, hE2, hE3, hE4, hE6, hE12]
    _ = (eulerE (q ^ 8) ^ 2 * eulerE (q ^ 12) ^ 5 /
            (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 4) * eulerE (q ^ 6) ^ 4 * eulerE (q ^ 24) ^ 2) +
          (-q) * eulerE (q ^ 4) ^ 5 * eulerE (q ^ 24) ^ 2 /
            (eulerE (q ^ 2) ^ 4 * eulerE (q ^ 6) ^ 2 * eulerE (q ^ 8) ^ 2 * eulerE (q ^ 12))) *
          (eulerE (q ^ 2) ^ 3 * eulerE (q ^ 6) ^ 3 / (eulerE (q ^ 4) * eulerE (q ^ 12))) := hmul
    _ = eulerE (q ^ 2) * eulerE (q ^ 8) ^ 2 * eulerE (q ^ 12) ^ 4 /
            (eulerE (q ^ 4) ^ 2 * eulerE (q ^ 6) * eulerE (q ^ 24) ^ 2) -
          q * eulerE (q ^ 4) ^ 4 * eulerE (q ^ 6) * eulerE (q ^ 24) ^ 2 /
            (eulerE (q ^ 2) * eulerE (q ^ 8) ^ 2 * eulerE (q ^ 12) ^ 2) := by
        field_simp [hE2, hE4, hE6, hE8, hE12, hE24]; ring

end DissectionE1E3

/-! ### Lemma 4, Parts 5--7: Cubic Theta 2-Dissections -/

section DissectionCubic

private noncomputable def omega3 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma omega3_ne_zero : omega3 ≠ 0 := Complex.exp_ne_zero _

private lemma norm_omega3 : ‖omega3‖ = 1 := by
  rw [omega3, show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I
    by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma omega3_pow_three : omega3 ^ 3 = 1 := by
  rw [omega3, ← Complex.exp_nat_mul]
  rw [show (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

private lemma omega3_ne_one : omega3 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [omega3, show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private lemma omega3_sq_add_add_one : omega3 ^ 2 + omega3 + 1 = 0 := by
  have hfac : (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) = 0 := by
    linear_combination omega3_pow_three
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega3_ne_one)

private lemma omega3_inv : omega3⁻¹ = omega3 ^ 2 := by
  apply mul_left_cancel₀ omega3_ne_zero
  rw [mul_inv_cancel₀ omega3_ne_zero, ← pow_succ', omega3_pow_three]

private lemma omega3_zpow_add_mul_three (a k : ℤ) : omega3 ^ (a + 3 * k) = omega3 ^ a := by
  have h3 : omega3 ^ (3 : ℤ) = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, omega3_pow_three]
  rw [zpow_add₀ omega3_ne_zero, zpow_mul, h3, one_zpow, mul_one]

private lemma integral_exp_I_int_mul (k : ℤ) :
    (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  · simp only [hk, ↓reduceIte]
    have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hper : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hper, sub_self, zero_div]

private lemma integral_tsum_exp_I_mul {ι : Type*} [Countable ι] (f : ι → ℂ) (k : ι → ℤ)
    (hf : Summable fun i ↦ ‖f i‖) :
    (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∑' i, f i * Complex.exp (Complex.I * (k i : ℂ) * (θ : ℂ))) =
      (2 * Real.pi : ℂ) * ∑' i, if k i = 0 then f i else 0 := by
  have hnorm_exp : ∀ (m : ℤ) (θ : ℝ),
      ‖Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := fun m θ ↦ by
    rw [show Complex.I * (m : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hint : ∀ i, MeasureTheory.Integrable
      (fun θ : ℝ ↦ f i * Complex.exp (Complex.I * (k i : ℂ) * (θ : ℂ)))
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun i ↦ by
    have hcont : Continuous fun θ : ℝ ↦ f i * Complex.exp (Complex.I * (k i : ℂ) * (θ : ℂ)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsum_int : Summable fun i ↦ ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ‖f i * Complex.exp (Complex.I * (k i : ℂ) * (θ : ℂ))‖ := by
    refine (hf.mul_left (2 * Real.pi)).congr fun i ↦ ?_
    simp_rw [norm_mul, hnorm_exp, mul_one]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum_int]
  rw [← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_exp_I_int_mul]
  split_ifs <;> ring

private def tripleSumZeroEquiv : (ℤ × ℤ) × ℤ ≃ ℤ × ℤ × ℤ where
  toFun p := (p.1.1, -p.1.2, p.2 - p.1.1 + p.1.2)
  invFun t := ((t.1, -t.2.1), t.1 + t.2.1 + t.2.2)
  left_inv := by
    rintro ⟨⟨u, v⟩, s⟩
    exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) (by dsimp only; omega)
  right_inv := by
    rintro ⟨a, b, c⟩
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

private lemma eulerE_cube_div_cube_eq_bSum {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    eulerE q ^ 3 / eulerE (q ^ 3) =
      ∑' p : ℤ × ℤ, omega3 ^ (p.1 + p.2) * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2) := by
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hE3 : eulerE (q ^ 3) ≠ 0 := eulerE_ne_zero hq3
  have hcoeff_a : Summable fun a : ℤ ↦ ‖(-1 : ℂ) ^ a * q ^ (a * (a - 1) / 2)‖ := by
    simpa only [one_zpow, mul_one] using
      QCalculus.summable_norm_jacobi_triple_product hq one_ne_zero
  have hcoeff_b : Summable fun b : ℤ ↦ ‖(-1 : ℂ) ^ b * omega3 ^ b * q ^ (b * (b - 1) / 2)‖ := by
    refine hcoeff_a.congr fun b ↦ ?_
    simp only [norm_mul, norm_zpow, norm_omega3, one_zpow, mul_one]
  have hcoeff_c : Summable fun c : ℤ ↦
      ‖(-1 : ℂ) ^ c * (omega3 ^ 2) ^ c * q ^ (c * (c - 1) / 2)‖ := by
    refine hcoeff_a.congr fun c ↦ ?_
    simp only [norm_mul, norm_zpow, norm_pow, norm_omega3, one_pow, one_zpow, mul_one]
  have hcoeff_bc : Summable fun p : ℤ × ℤ ↦
      ‖((-1 : ℂ) ^ p.1 * omega3 ^ p.1 * q ^ (p.1 * (p.1 - 1) / 2)) *
        ((-1 : ℂ) ^ p.2 * (omega3 ^ 2) ^ p.2 * q ^ (p.2 * (p.2 - 1) / 2))‖ :=
    (summable_mul_of_summable_norm
      (hcoeff_b.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
      (hcoeff_c.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)).congr fun p ↦
      (norm_mul _ _).symm
  have hcoeff_abc : Summable fun t : ℤ × ℤ × ℤ ↦
      ‖((-1 : ℂ) ^ t.1 * q ^ (t.1 * (t.1 - 1) / 2)) *
        (((-1 : ℂ) ^ t.2.1 * omega3 ^ t.2.1 * q ^ (t.2.1 * (t.2.1 - 1) / 2)) *
          ((-1 : ℂ) ^ t.2.2 * (omega3 ^ 2) ^ t.2.2 * q ^ (t.2.2 * (t.2.2 - 1) / 2)))‖ :=
    (summable_mul_of_summable_norm
      (hcoeff_a.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
      (hcoeff_bc.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)).congr fun t ↦
      (norm_mul _ _).symm
  have hcoeff_rhs : Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n - 1) / 2)‖ := by
    simpa only [one_zpow, mul_one] using
      QCalculus.summable_norm_jacobi_triple_product hq3 one_ne_zero
  have hpointwise : ∀ θ : ℝ,
      (∑' t : ℤ × ℤ × ℤ,
          (((-1 : ℂ) ^ t.1 * q ^ (t.1 * (t.1 - 1) / 2)) *
            (((-1 : ℂ) ^ t.2.1 * omega3 ^ t.2.1 * q ^ (t.2.1 * (t.2.1 - 1) / 2)) *
              ((-1 : ℂ) ^ t.2.2 * (omega3 ^ 2) ^ t.2.2 * q ^ (t.2.2 * (t.2.2 - 1) / 2)))) *
          Complex.exp (Complex.I * ((t.1 + t.2.1 + t.2.2 : ℤ) : ℂ) * (θ : ℂ))) =
        (eulerE q ^ 3 / eulerE (q ^ 3)) *
          ∑' n : ℤ, ((-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n - 1) / 2)) *
            Complex.exp (Complex.I * ((3 * n : ℤ) : ℂ) * (θ : ℂ)) := fun θ ↦ by
    set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have hnorm_z : ‖z‖ = 1 := by
      dsimp only [z]
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
      exact Complex.norm_exp_ofReal_mul_I θ
    have hzpow : ∀ m : ℤ, z ^ m = Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := fun m ↦ by
      rw [← Complex.exp_int_mul]; congr 1; ring
    have hprod_id :
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf z q *
            TauCeti.qPochhammerInf (q / z) q) *
          ((TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (omega3 * z) q *
              TauCeti.qPochhammerInf (q / (omega3 * z)) q) *
            (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (omega3 ^ 2 * z) q *
              TauCeti.qPochhammerInf (q / (omega3 ^ 2 * z)) q)) =
          (eulerE q ^ 3 / eulerE (q ^ 3)) *
            (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) * TauCeti.qPochhammerInf (z ^ 3) (q ^ 3) *
              TauCeti.qPochhammerInf (q ^ 3 / z ^ 3) (q ^ 3)) := by
      have h1 := qPochhammerInf_cube_roots (a := z) hq omega3_sq_add_add_one
      have h2 := qPochhammerInf_cube_roots (a := q / z) hq omega3_sq_add_add_one
      have hqoz : q / (omega3 * z) = omega3 ^ 2 * (q / z) := by
        rw [div_mul_eq_div_div_swap, div_eq_mul_inv (q / z), omega3_inv, mul_comm]
      have hqo2z : q / (omega3 ^ 2 * z) = omega3 * (q / z) := by
        have h3 : (omega3 ^ 2)⁻¹ = omega3 := by
          apply mul_left_cancel₀ (pow_ne_zero 2 omega3_ne_zero)
          rw [mul_inv_cancel₀ (pow_ne_zero 2 omega3_ne_zero), ← pow_succ, omega3_pow_three]
        rw [div_mul_eq_div_div_swap, div_eq_mul_inv (q / z), h3, mul_comm]
      rw [hqoz, hqo2z]
      rw [show (q / z) ^ 3 = q ^ 3 / z ^ 3 by rw [div_pow]] at h2
      simp only [eulerE_def] at hE3 ⊢
      have hrearr :
          (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf z q *
              TauCeti.qPochhammerInf (q / z) q) *
            ((TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (omega3 * z) q *
                TauCeti.qPochhammerInf (omega3 ^ 2 * (q / z)) q) *
              (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (omega3 ^ 2 * z) q *
                TauCeti.qPochhammerInf (omega3 * (q / z)) q)) =
            TauCeti.qPochhammerInf q q ^ 3 *
              (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (omega3 * z) q *
                TauCeti.qPochhammerInf (omega3 ^ 2 * z) q) *
              (TauCeti.qPochhammerInf (q / z) q * TauCeti.qPochhammerInf (omega3 * (q / z)) q *
                TauCeti.qPochhammerInf (omega3 ^ 2 * (q / z)) q) := by ring
      rw [hrearr, h1, h2]
      field_simp [hE3]
    rw [jacobi_triple_product hq hz0,
      jacobi_triple_product hq (mul_ne_zero omega3_ne_zero hz0),
      jacobi_triple_product hq (mul_ne_zero (pow_ne_zero 2 omega3_ne_zero) hz0),
      jacobi_triple_product hq3 (pow_ne_zero 3 hz0)] at hprod_id
    have hA' : Summable fun a : ℤ ↦ ‖(-1 : ℂ) ^ a * z ^ a * q ^ (a * (a - 1) / 2)‖ := by
      refine hcoeff_a.congr fun a ↦ ?_
      simp only [norm_mul, norm_zpow, hnorm_z, one_zpow, mul_one]
    have hB' : Summable fun b : ℤ ↦
        ‖(-1 : ℂ) ^ b * (omega3 * z) ^ b * q ^ (b * (b - 1) / 2)‖ := by
      refine hcoeff_b.congr fun b ↦ ?_
      rw [mul_zpow]
      simp only [norm_mul, norm_zpow, hnorm_z, one_zpow, mul_one]
    have hC' : Summable fun c : ℤ ↦
        ‖(-1 : ℂ) ^ c * (omega3 ^ 2 * z) ^ c * q ^ (c * (c - 1) / 2)‖ := by
      refine hcoeff_c.congr fun c ↦ ?_
      rw [mul_zpow]
      simp only [norm_mul, norm_zpow, hnorm_z, one_zpow, mul_one]
    have hBC' : Summable fun p : ℤ × ℤ ↦
        ‖((-1 : ℂ) ^ p.1 * (omega3 * z) ^ p.1 * q ^ (p.1 * (p.1 - 1) / 2)) *
          ((-1 : ℂ) ^ p.2 * (omega3 ^ 2 * z) ^ p.2 * q ^ (p.2 * (p.2 - 1) / 2))‖ :=
      (summable_mul_of_summable_norm
        (hB'.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
        (hC'.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)).congr fun p ↦
        (norm_mul _ _).symm
    rw [tsum_mul_tsum_of_summable_norm hB' hC', tsum_mul_tsum_of_summable_norm hA' hBC'] at hprod_id
    calc
      (∑' t : ℤ × ℤ × ℤ,
          (((-1 : ℂ) ^ t.1 * q ^ (t.1 * (t.1 - 1) / 2)) *
            (((-1 : ℂ) ^ t.2.1 * omega3 ^ t.2.1 * q ^ (t.2.1 * (t.2.1 - 1) / 2)) *
              ((-1 : ℂ) ^ t.2.2 * (omega3 ^ 2) ^ t.2.2 * q ^ (t.2.2 * (t.2.2 - 1) / 2)))) *
          Complex.exp (Complex.I * ((t.1 + t.2.1 + t.2.2 : ℤ) : ℂ) * (θ : ℂ)))
        = ∑' t : ℤ × ℤ × ℤ,
            ((-1 : ℂ) ^ t.1 * z ^ t.1 * q ^ (t.1 * (t.1 - 1) / 2)) *
              (((-1 : ℂ) ^ t.2.1 * (omega3 * z) ^ t.2.1 * q ^ (t.2.1 * (t.2.1 - 1) / 2)) *
                ((-1 : ℂ) ^ t.2.2 * (omega3 ^ 2 * z) ^ t.2.2 * q ^ (t.2.2 * (t.2.2 - 1) / 2))) :=
          tsum_congr fun ⟨a, b, c⟩ ↦ by
            rw [mul_zpow, mul_zpow, ← hzpow, zpow_add₀ hz0, zpow_add₀ hz0]; ring
      _ = (eulerE q ^ 3 / eulerE (q ^ 3)) *
            ∑' n : ℤ, (-1 : ℂ) ^ n * (z ^ 3) ^ n * (q ^ 3) ^ (n * (n - 1) / 2) := hprod_id
      _ = (eulerE q ^ 3 / eulerE (q ^ 3)) *
            ∑' n : ℤ, ((-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n - 1) / 2)) *
              Complex.exp (Complex.I * ((3 * n : ℤ) : ℂ) * (θ : ℂ)) := by
          congr 1
          refine tsum_congr fun n ↦ ?_
          rw [← zpow_natCast z 3, ← zpow_mul, hzpow]
          rw [show (((3 : ℕ) : ℤ) * n : ℤ) = 3 * n by norm_num]
          ring
  have hint_eq :
      (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ∑' t : ℤ × ℤ × ℤ,
            (((-1 : ℂ) ^ t.1 * q ^ (t.1 * (t.1 - 1) / 2)) *
              (((-1 : ℂ) ^ t.2.1 * omega3 ^ t.2.1 * q ^ (t.2.1 * (t.2.1 - 1) / 2)) *
                ((-1 : ℂ) ^ t.2.2 * (omega3 ^ 2) ^ t.2.2 * q ^ (t.2.2 * (t.2.2 - 1) / 2)))) *
            Complex.exp (Complex.I * ((t.1 + t.2.1 + t.2.2 : ℤ) : ℂ) * (θ : ℂ))) =
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          (eulerE q ^ 3 / eulerE (q ^ 3)) *
            ∑' n : ℤ, ((-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n - 1) / 2)) *
              Complex.exp (Complex.I * ((3 * n : ℤ) : ℂ) * (θ : ℂ)) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ hpointwise θ
  rw [MeasureTheory.integral_const_mul, integral_tsum_exp_I_mul _ _ hcoeff_abc,
    integral_tsum_exp_I_mul _ _ hcoeff_rhs] at hint_eq
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos zero_lt_two Real.pi_pos).ne'
  rw [mul_left_comm (eulerE q ^ 3 / eulerE (q ^ 3)) (2 * Real.pi : ℂ)] at hint_eq
  have heq := mul_left_cancel₀ h2pi hint_eq
  have hrhs_eval : (∑' n : ℤ, if (3 * n : ℤ) = 0 then
      (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n - 1) / 2) else 0) = 1 := by
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro n hn; simp [hn]
  rw [hrhs_eval, mul_one] at heq
  rw [← heq, ← tripleSumZeroEquiv.tsum_eq]
  let F0 : ℤ × ℤ × ℤ → ℂ := fun t ↦
    if t.1 + t.2.1 + t.2.2 = 0 then
      ((-1 : ℂ) ^ t.1 * q ^ (t.1 * (t.1 - 1) / 2)) *
        (((-1 : ℂ) ^ t.2.1 * omega3 ^ t.2.1 * q ^ (t.2.1 * (t.2.1 - 1) / 2)) *
          ((-1 : ℂ) ^ t.2.2 * (omega3 ^ 2) ^ t.2.2 * q ^ (t.2.2 * (t.2.2 - 1) / 2)))
    else 0
  have hsum_F0 : Summable F0 := by
    refine Summable.of_norm_bounded hcoeff_abc fun t ↦ ?_
    dsimp only [F0]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hsum_zero : Summable fun p : (ℤ × ℤ) × ℤ ↦ F0 (tripleSumZeroEquiv p) :=
    tripleSumZeroEquiv.summable_iff.mpr hsum_F0
  change (∑' p : (ℤ × ℤ) × ℤ, F0 (tripleSumZeroEquiv p)) = _
  rw [hsum_zero.tsum_prod' (fun p ↦ hsum_zero.comp_injective fun a b h ↦ by simpa using h)]
  refine tsum_congr fun ⟨u, v⟩ ↦ ?_
  rw [tsum_eq_single (0 : ℤ)]
  · dsimp only [F0]
    rw [ite_eq_left_iff.mpr fun h ↦
      absurd (by dsimp only [tripleSumZeroEquiv, Equiv.coe_fn_mk]; omega) h]
    dsimp only [tripleSumZeroEquiv, Equiv.coe_fn_mk]
    have hsign : (-1 : ℂ) ^ u * (-1 : ℂ) ^ (-v) * (-1 : ℂ) ^ (0 - u + v) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        show u + -v + (0 - u + v) = 0 by ring, zpow_zero]
    have hom : omega3 ^ (-v) * (omega3 ^ 2) ^ (0 - u + v) = omega3 ^ (u + v) := by
      rw [← zpow_natCast omega3 2, ← zpow_mul, ← zpow_add₀ omega3_ne_zero]
      have h3 : -v + (2 : ℕ) * (0 - u + v) = (u + v) + 3 * (-u) := by push_cast; ring
      rw [h3, omega3_zpow_add_mul_three]
    have hqexp : q ^ (u * (u - 1) / 2) * q ^ ((-v) * (-v - 1) / 2) *
        q ^ ((0 - u + v) * (0 - u + v - 1) / 2) = q ^ (u ^ 2 + v ^ 2 - u * v) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      have h1 := two_mul_int_mul_pred_div_two u
      have h2 := two_mul_int_mul_pred_div_two (-v)
      have h3 := two_mul_int_mul_pred_div_two (0 - u + v)
      have halg : u * (u - 1) + (-v) * (-v - 1) + (0 - u + v) * (0 - u + v - 1) =
          2 * (u ^ 2 + v ^ 2 - u * v) := by ring
      omega
    calc
      (-1 : ℂ) ^ u * q ^ (u * (u - 1) / 2) *
          ((-1 : ℂ) ^ (-v) * omega3 ^ (-v) * q ^ ((-v) * (-v - 1) / 2) *
            ((-1 : ℂ) ^ (0 - u + v) * (omega3 ^ 2) ^ (0 - u + v) *
              q ^ ((0 - u + v) * (0 - u + v - 1) / 2)))
        = ((-1 : ℂ) ^ u * (-1 : ℂ) ^ (-v) * (-1 : ℂ) ^ (0 - u + v)) *
            (omega3 ^ (-v) * (omega3 ^ 2) ^ (0 - u + v)) *
            (q ^ (u * (u - 1) / 2) * q ^ ((-v) * (-v - 1) / 2) *
              q ^ ((0 - u + v) * (0 - u + v - 1) / 2)) := by ring
      _ = omega3 ^ (u + v) * q ^ (u ^ 2 + v ^ 2 - u * v) := by rw [hsign, hom, hqexp, one_mul]
  · intro s hs
    dsimp only [F0]
    exact ite_eq_right_iff.mpr fun h ↦
      absurd (by dsimp only [tripleSumZeroEquiv, Equiv.coe_fn_mk] at h; omega) hs

private def parityFourEquiv : Fin 4 × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | (⟨0, _⟩, u, v) => (2 * u, 2 * v)
    | (⟨1, _⟩, u, v) => (2 * u, 2 * v + 1)
    | (⟨2, _⟩, u, v) => (2 * u + 1, 2 * v)
    | (⟨3, _⟩, u, v) => (2 * u + 1, 2 * v + 1)
  invFun p :=
    if p.1 % 2 = 0 then
      if p.2 % 2 = 0 then (0, p.1 / 2, p.2 / 2) else (1, p.1 / 2, p.2 / 2)
    else
      if p.2 % 2 = 0 then (2, p.1 / 2, p.2 / 2) else (3, p.1 / 2, p.2 / 2)
  left_inv := by
    rintro ⟨⟨r, hr⟩, u, v⟩
    interval_cases r <;> dsimp only <;>
      split_ifs <;>
        first | omega | exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  right_inv := by
    rintro ⟨m, n⟩
    dsimp only
    split_ifs <;> dsimp only <;> exact Prod.ext (by omega) (by omega)

private lemma cubic_double_sum_eval {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' p : ℤ × ℤ, omega3 ^ (p.1 + p.2) * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2)) =
      eulerE q * eulerE (q ^ 4) * eulerE (q ^ 6) ^ 7 /
          (eulerE (q ^ 2) * eulerE (q ^ 3) ^ 3 * eulerE (q ^ 12) ^ 3) -
        2 * q * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12) ^ 3 /
          (eulerE (q ^ 4) * eulerE (q ^ 6) ^ 2) ∧
    (∑' p : ℤ × ℤ, (-omega3) ^ p.1 * omega3 ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2)) =
      eulerE q * eulerE (q ^ 4) * eulerE (q ^ 6) ^ 7 /
          (eulerE (q ^ 2) * eulerE (q ^ 3) ^ 3 * eulerE (q ^ 12) ^ 3) +
        2 * q * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12) ^ 3 /
          (eulerE (q ^ 4) * eulerE (q ^ 6) ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_ne_zero hq2
  have hE3 : eulerE (q ^ 3) ≠ 0 := eulerE_ne_zero hq3
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE6 : eulerE (q ^ 6) ≠ 0 := eulerE_ne_zero hq6
  have hE12 : eulerE (q ^ 12) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hom3 : omega3 ^ 2 * omega3 = 1 := by rw [← pow_succ, omega3_pow_three]
  have hom_inv : omega3⁻¹ ^ 2 * omega3⁻¹ = 1 := by
    rw [omega3_inv]; linear_combination (omega3 ^ 3 + 1) * (omega3_pow_three)
  -- Product identities for the first (even) and second (odd) terms
  have hcube1 : TauCeti.qPochhammerInf (-q) (q ^ 2) *
      TauCeti.qPochhammerInf (-omega3 * q) (q ^ 2) *
      TauCeti.qPochhammerInf (-omega3⁻¹ * q) (q ^ 2) =
      TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 6) := by
    have h := qPochhammerInf_cube_roots (ω := omega3) (a := -q) hq2 omega3_sq_add_add_one
    rw [show omega3 * (-q) = -omega3 * q by ring,
      show omega3 ^ 2 * (-q) = -omega3⁻¹ * q by rw [omega3_inv]; ring,
      show (-q) ^ 3 = -(q ^ 3) by ring, show (q ^ 2) ^ 3 = q ^ 6 by ring] at h
    exact h
  have hneg_odd1 : TauCeti.qPochhammerInf (-q) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa only [norm_neg] using hq)
  have hprod1 :
      (TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 6) *
          TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 6) *
          TauCeti.qPochhammerInf (q ^ 6) (q ^ 6)) *
        (TauCeti.qPochhammerInf (-omega3 * q) (q ^ 2) *
          TauCeti.qPochhammerInf (-omega3⁻¹ * q) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) =
        eulerE q * eulerE (q ^ 4) * eulerE (q ^ 6) ^ 7 /
          (eulerE (q ^ 2) * eulerE (q ^ 3) ^ 3 * eulerE (q ^ 12) ^ 3) := by
    have hquot : TauCeti.qPochhammerInf (-omega3 * q) (q ^ 2) *
        TauCeti.qPochhammerInf (-omega3⁻¹ * q) (q ^ 2) =
        TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 6) / TauCeti.qPochhammerInf (-q) (q ^ 2) :=
      eq_div_of_mul_eq hneg_odd1 (by rw [mul_comm, ← mul_assoc]; exact hcube1)
    rw [hquot, qPochhammerInf_neg_odd_eq hq,
      show (q ^ 6 : ℂ) = (q ^ 3) ^ 2 by ring, qPochhammerInf_neg_odd_eq hq3,
      show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring,
      ← eulerE_def (q ^ 6), ← eulerE_def (q ^ 2)]
    field_simp [hE1, hE2, hE3, hE4, hE6, hE12]
  have hcube2 : TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) *
      TauCeti.qPochhammerInf (-omega3 * q ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf (-omega3⁻¹ * q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 6) := by
    have h := qPochhammerInf_cube_roots (ω := omega3) (a := -(q ^ 2)) hq2 omega3_sq_add_add_one
    rw [show omega3 * -(q ^ 2) = -omega3 * q ^ 2 by ring,
      show omega3 ^ 2 * -(q ^ 2) = -omega3⁻¹ * q ^ 2 by rw [omega3_inv]; ring,
      show (-(q ^ 2)) ^ 3 = -(q ^ 6) by ring, show (q ^ 2) ^ 3 = q ^ 6 by ring] at h
    exact h
  have hneg_self2 : TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa only [norm_neg] using hq2)
  have hshift6 : TauCeti.qPochhammerInf (-1 : ℂ) (q ^ 6) =
      2 * TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 6) := by
    have hs := TauCeti.qPochhammerInf_eq_mul_shift hq6 (-1 : ℂ)
    rw [show (1 : ℂ) - -1 = 2 by ring, neg_one_mul] at hs
    exact hs
  have hshift2 : TauCeti.qPochhammerInf (-omega3) (q ^ 2) =
      (1 + omega3) * TauCeti.qPochhammerInf (-omega3 * q ^ 2) (q ^ 2) := by
    have hs := TauCeti.qPochhammerInf_eq_mul_shift hq2 (-omega3)
    rw [sub_neg_eq_add] at hs
    exact hs
  have hom_prod : omega3 * (1 + omega3) = -1 := by
    linear_combination omega3_sq_add_add_one
  have hprod2 :
      omega3 * q *
        (TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 6) *
          TauCeti.qPochhammerInf (-1 : ℂ) (q ^ 6) *
          TauCeti.qPochhammerInf (q ^ 6) (q ^ 6)) *
        (TauCeti.qPochhammerInf (-omega3) (q ^ 2) *
          TauCeti.qPochhammerInf (-omega3⁻¹ * q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) =
        -(2 * q * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12) ^ 3 /
          (eulerE (q ^ 4) * eulerE (q ^ 6) ^ 2)) := by
    have hquot : TauCeti.qPochhammerInf (-omega3 * q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (-omega3⁻¹ * q ^ 2) (q ^ 2) =
        TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 6) / TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) :=
      eq_div_of_mul_eq hneg_self2 (by rw [mul_comm, ← mul_assoc]; exact hcube2)
    rw [hshift6, hshift2]
    calc
      omega3 * q *
          (TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 6) *
            (2 * TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 6)) *
            TauCeti.qPochhammerInf (q ^ 6) (q ^ 6)) *
          ((1 + omega3) * TauCeti.qPochhammerInf (-omega3 * q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (-omega3⁻¹ * q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))
        = (omega3 * (1 + omega3)) * (2 * q) *
            TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 6) ^ 2 *
            TauCeti.qPochhammerInf (q ^ 6) (q ^ 6) *
            (TauCeti.qPochhammerInf (-omega3 * q ^ 2) (q ^ 2) *
              TauCeti.qPochhammerInf (-omega3⁻¹ * q ^ 2) (q ^ 2)) *
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by ring
      _ = (-1) * (2 * q) * TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 6) ^ 2 *
            TauCeti.qPochhammerInf (q ^ 6) (q ^ 6) *
            (TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 6) /
              TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2)) *
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by rw [hom_prod, hquot]
      _ = -(2 * q * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12) ^ 3 /
            (eulerE (q ^ 4) * eulerE (q ^ 6) ^ 2)) := by
          rw [qPochhammerInf_neg_self_eq hq6, qPochhammerInf_neg_self_eq hq2,
            show (q ^ 6) ^ 2 = q ^ 12 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring,
            ← eulerE_def (q ^ 6), ← eulerE_def (q ^ 2)]
          field_simp [hE2, hE4, hE6, hE12]
  constructor
  · have hd := double_sum_rep hq0 hq omega3_ne_zero omega3_ne_zero
    have hlhs : (∑' p : ℤ × ℤ, omega3 ^ (p.1 + p.2) * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2)) =
        ∑' p : ℤ × ℤ, omega3 ^ p.1 * omega3 ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2) :=
      tsum_congr fun p ↦ by rw [zpow_add₀ omega3_ne_zero]
    rw [hlhs, hd]
    rw [show -omega3 ^ 2 * omega3 * q ^ 3 = -(q ^ 3) by linear_combination -q ^ 3 * hom3,
      show -omega3⁻¹ ^ 2 * omega3⁻¹ * q ^ 3 = -(q ^ 3) by linear_combination -q ^ 3 * hom_inv,
      show -omega3 ^ 2 * omega3 * q ^ 6 = -(q ^ 6) by linear_combination -q ^ 6 * hom3,
      show -omega3⁻¹ ^ 2 * omega3⁻¹ = (-1 : ℂ) by linear_combination -hom_inv,
      hprod1, hprod2, sub_eq_add_neg]
  · have hd := double_sum_rep hq0 hq (neg_ne_zero.mpr omega3_ne_zero) omega3_ne_zero
    rw [hd]
    have hsq_neg : (-omega3) ^ 2 = omega3 ^ 2 := neg_sq omega3
    have hinv_neg : (-omega3)⁻¹ ^ 2 = omega3⁻¹ ^ 2 := by rw [inv_neg, neg_sq]
    rw [show -(-omega3) ^ 2 * omega3 * q ^ 3 = -(q ^ 3) by
        rw [hsq_neg]; linear_combination -q ^ 3 * hom3,
      show -(-omega3)⁻¹ ^ 2 * omega3⁻¹ * q ^ 3 = -(q ^ 3) by
        rw [hinv_neg]; linear_combination -q ^ 3 * hom_inv,
      show -(-omega3) ^ 2 * omega3 * q ^ 6 = -(q ^ 6) by
        rw [hsq_neg]; linear_combination -q ^ 6 * hom3,
      show -(-omega3)⁻¹ ^ 2 * omega3⁻¹ = (-1 : ℂ) by
        rw [hinv_neg]; linear_combination -hom_inv,
      hprod1]
    have hneg_term :
        -omega3 * q *
            (TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 6) *
              TauCeti.qPochhammerInf (-1 : ℂ) (q ^ 6) *
              TauCeti.qPochhammerInf (q ^ 6) (q ^ 6)) *
            (TauCeti.qPochhammerInf (-omega3) (q ^ 2) *
              TauCeti.qPochhammerInf (-omega3⁻¹ * q ^ 2) (q ^ 2) *
              TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) =
          2 * q * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12) ^ 3 /
            (eulerE (q ^ 4) * eulerE (q ^ 6) ^ 2) := by
      linear_combination -hprod2
    rw [hneg_term]

private lemma cubic_dissection_pair {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    eulerE q ^ 3 / eulerE (q ^ 3) =
      eulerE (q ^ 4) ^ 3 / eulerE (q ^ 12) -
        3 * q * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12) ^ 3 / (eulerE (q ^ 4) * eulerE (q ^ 6) ^ 2) ∧
    eulerE q * eulerE (q ^ 4) * eulerE (q ^ 6) ^ 7 /
        (eulerE (q ^ 2) * eulerE (q ^ 3) ^ 3 * eulerE (q ^ 12) ^ 3) =
      eulerE (q ^ 4) ^ 3 / eulerE (q ^ 12) -
        q * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12) ^ 3 /
          (eulerE (q ^ 4) * eulerE (q ^ 6) ^ 2) := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hq4_0 : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
  set f : ℤ × ℤ → ℂ := fun p ↦ omega3 ^ (p.1 + p.2) * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2)
  set g : ℤ × ℤ → ℂ := fun p ↦ (-omega3) ^ p.1 * omega3 ^ p.2 * q ^ (p.1 ^ 2 + p.2 ^ 2 - p.1 * p.2)
  have hsf : Summable f :=
    (summable_double_sum_rep hq0 hq omega3_ne_zero omega3_ne_zero).congr fun p ↦ by
      dsimp only [f]; rw [zpow_add₀ omega3_ne_zero]
  have hsg : Summable g :=
    summable_double_sum_rep hq0 hq (neg_ne_zero.mpr omega3_ne_zero) omega3_ne_zero
  have hsf4 : Summable fun c : Fin 4 × (ℤ × ℤ) ↦ f (parityFourEquiv c) :=
    parityFourEquiv.summable_iff.mpr hsf
  have hsg4 : Summable fun c : Fin 4 × (ℤ × ℤ) ↦ g (parityFourEquiv c) :=
    parityFourEquiv.summable_iff.mpr hsg
  set S : Fin 4 → ℂ := fun r ↦ ∑' p : ℤ × ℤ, f (parityFourEquiv (r, p))
  have hf_split : (∑' p, f p) = S 0 + S 1 + S 2 + S 3 := by
    rw [← parityFourEquiv.tsum_eq,
      hsf4.tsum_prod' (fun r ↦ hsf4.comp_injective (fun a b h ↦ by simpa using h)),
      tsum_fintype, Fin.sum_univ_four]
  have hg_split : (∑' p, g p) = S 0 + S 1 - S 2 - S 3 := by
    rw [← parityFourEquiv.tsum_eq,
      hsg4.tsum_prod' (fun r ↦ hsg4.comp_injective (fun a b h ↦ by simpa using h)),
      tsum_fintype, Fin.sum_univ_four]
    have hg0 : (∑' p, g (parityFourEquiv (0, p))) = S 0 := tsum_congr fun ⟨u, v⟩ ↦ by
      dsimp only [g, f, parityFourEquiv, Equiv.coe_fn_mk]
      rw [neg_eq_neg_one_mul omega3, mul_zpow, (even_two_mul u).neg_one_zpow, one_mul,
        ← zpow_add₀ omega3_ne_zero]
    have hg1 : (∑' p, g (parityFourEquiv (1, p))) = S 1 := tsum_congr fun ⟨u, v⟩ ↦ by
      dsimp only [g, f, parityFourEquiv, Equiv.coe_fn_mk]
      rw [neg_eq_neg_one_mul omega3, mul_zpow, (even_two_mul u).neg_one_zpow, one_mul,
        ← zpow_add₀ omega3_ne_zero]
    have hg2 : (∑' p, g (parityFourEquiv (2, p))) = -S 2 := by
      rw [← tsum_neg]
      refine tsum_congr fun ⟨u, v⟩ ↦ ?_
      dsimp only [g, f, parityFourEquiv, Equiv.coe_fn_mk]
      rw [neg_eq_neg_one_mul omega3, mul_zpow, (odd_two_mul_add_one u).neg_one_zpow,
        show (-1 : ℂ) * omega3 ^ (2 * u + 1) * omega3 ^ (2 * v) =
          -(omega3 ^ (2 * u + 1) * omega3 ^ (2 * v)) by ring,
        ← zpow_add₀ omega3_ne_zero]; ring
    have hg3 : (∑' p, g (parityFourEquiv (3, p))) = -S 3 := by
      rw [← tsum_neg]
      refine tsum_congr fun ⟨u, v⟩ ↦ ?_
      dsimp only [g, f, parityFourEquiv, Equiv.coe_fn_mk]
      rw [neg_eq_neg_one_mul omega3, mul_zpow, (odd_two_mul_add_one u).neg_one_zpow,
        show (-1 : ℂ) * omega3 ^ (2 * u + 1) * omega3 ^ (2 * v + 1) =
          -(omega3 ^ (2 * u + 1) * omega3 ^ (2 * v + 1)) by ring,
        ← zpow_add₀ omega3_ne_zero]; ring
    rw [hg0, hg1, hg2, hg3]; ring
  have hS0 : S 0 = eulerE (q ^ 4) ^ 3 / eulerE (q ^ 12) := by
    rw [show q ^ 12 = (q ^ 4) ^ 3 by ring, eulerE_cube_div_cube_eq_bSum hq4_0 hq4]
    let negEquiv : ℤ × ℤ ≃ ℤ × ℤ :=
      ⟨fun p ↦ (-p.1, -p.2), fun p ↦ (-p.1, -p.2), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
    rw [← negEquiv.tsum_eq]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    dsimp only [S, f, parityFourEquiv, negEquiv, Equiv.coe_fn_mk]
    have hom : omega3 ^ (2 * u + 2 * v) = omega3 ^ (-u + -v) := by
      rw [show 2 * u + 2 * v = (-u + -v) + 3 * (u + v) by ring, omega3_zpow_add_mul_three]
    have hq4e : q ^ ((2 * u) ^ 2 + (2 * v) ^ 2 - 2 * u * (2 * v)) =
        (q ^ 4) ^ ((-u) ^ 2 + (-v) ^ 2 - (-u) * (-v)) := by
      rw [← zpow_natCast q 4, ← zpow_mul]; congr 1; push_cast; ring
    rw [hom, hq4e]
  have hS12 : S 1 = S 2 := by
    let swapEquiv : ℤ × ℤ ≃ ℤ × ℤ :=
      ⟨fun p ↦ (p.2, p.1), fun p ↦ (p.2, p.1), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [show S 1 = ∑' p, f (parityFourEquiv (1, p)) from rfl, ← swapEquiv.tsum_eq]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    dsimp only [S, f, parityFourEquiv, swapEquiv, Equiv.coe_fn_mk]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hS23 : S 2 = S 3 := by
    let shearEquiv : ℤ × ℤ ≃ ℤ × ℤ :=
      ⟨fun p ↦ (-p.1 - 1, p.2 - p.1 - 1), fun p ↦ (-p.1 - 1, p.2 - p.1),
        fun ⟨u, v⟩ ↦ by dsimp only; exact Prod.ext (by omega) (by omega),
        fun ⟨u, v⟩ ↦ by dsimp only; exact Prod.ext (by omega) (by omega)⟩
    rw [show S 3 = ∑' p, f (parityFourEquiv (3, p)) from rfl, ← shearEquiv.tsum_eq]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    dsimp only [S, f, parityFourEquiv, shearEquiv, Equiv.coe_fn_mk]
    congr 1
    · rw [show 2 * (-u - 1) + 1 + (2 * (v - u - 1) + 1) =
          (2 * u + 1 + 2 * v) + 3 * (-(2 * u + 1)) by ring, omega3_zpow_add_mul_three]
    · congr 1; ring
  obtain ⟨hpos, hneg⟩ := cubic_double_sum_eval hq0 hq
  have hb := eulerE_cube_div_cube_eq_bSum hq0 hq
  rw [hf_split] at hpos hb
  rw [hg_split] at hneg
  have hS1 : S 1 = -(q * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12) ^ 3 /
      (eulerE (q ^ 4) * eulerE (q ^ 6) ^ 2)) := by
    linear_combination (hpos - hneg + 4 * hS12 + 2 * hS23) / 4
  refine ⟨?_, ?_⟩
  · linear_combination hb + hS0 + 3 * hS1 - 2 * hS12 - hS23
  · linear_combination -(hpos + hneg) / 2 + hS0 + hS1

/-- Lemma 4, Part 5 (`\eqref{eq:2-dis-E1^3/E3}`): 2-dissection of $E(q)^3 / E(q^3)$ for
$\lVert q \rVert < 1$. -/
theorem two_dissection_eulerE_cube_div_cube {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE q ^ 3 / eulerE (q ^ 3) =
      eulerE (q ^ 4) ^ 3 / eulerE (q ^ 12) -
        3 * q * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12) ^ 3 /
          (eulerE (q ^ 4) * eulerE (q ^ 6) ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [eulerE_zero]
  · exact (cubic_dissection_pair hq0 hq).1

/-- Lemma 4, Part 6 (`\eqref{eq:2-dis-E3/E1^3}`): 2-dissection of $E(q^3) / E(q)^3$ for
$\lVert q \rVert < 1$. -/
theorem two_dissection_eulerE_cube_div_cube_inv {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE (q ^ 3) / eulerE q ^ 3 =
      eulerE (q ^ 4) ^ 6 * eulerE (q ^ 6) ^ 3 / (eulerE (q ^ 2) ^ 9 * eulerE (q ^ 12) ^ 2) +
        3 * q * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 6) * eulerE (q ^ 12) ^ 2 / eulerE (q ^ 2) ^ 7 := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h := two_dissection_eulerE_cube_div_cube hnq
  rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 3 = -(q ^ 3) by ring,
    show (-q) ^ 4 = q ^ 4 by ring, show (-q) ^ 6 = q ^ 6 by ring,
    show (-q) ^ 12 = q ^ 12 by ring, eulerE_neg_eq hq, eulerE_neg_eq hq3,
    show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at h
  obtain ⟨hE1, hE2, hE3, hE4, hE6, _, hE12, _⟩ := eulerE_ne_zero_set hq
  have hmul := congrArg (· * (eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6) ^ 3 /
      (eulerE (q ^ 2) ^ 9 * eulerE (q ^ 12)))) h
  calc
    eulerE (q ^ 3) / eulerE q ^ 3
      = (eulerE (q ^ 2) ^ 3 / (eulerE q * eulerE (q ^ 4))) ^ 3 /
          (eulerE (q ^ 6) ^ 3 / (eulerE (q ^ 3) * eulerE (q ^ 12))) *
          (eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6) ^ 3 / (eulerE (q ^ 2) ^ 9 * eulerE (q ^ 12))) := by
        field_simp [hE1, hE2, hE3, hE4, hE6, hE12]
    _ = (eulerE (q ^ 4) ^ 3 / eulerE (q ^ 12) -
          3 * (-q) * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12) ^ 3 /
            (eulerE (q ^ 4) * eulerE (q ^ 6) ^ 2)) *
          (eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6) ^ 3 / (eulerE (q ^ 2) ^ 9 * eulerE (q ^ 12))) := hmul
    _ = eulerE (q ^ 4) ^ 6 * eulerE (q ^ 6) ^ 3 / (eulerE (q ^ 2) ^ 9 * eulerE (q ^ 12) ^ 2) +
          3 * q * eulerE (q ^ 4) ^ 2 * eulerE (q ^ 6) * eulerE (q ^ 12) ^ 2 /
            eulerE (q ^ 2) ^ 7 := by
        field_simp [hE2, hE4, hE6, hE12]; ring

/-- Lemma 4, Part 7 (`\eqref{eq:2-dis-E3^3/E1}`): 2-dissection of $E(q^3)^3 / E(q)$ for
$\lVert q \rVert < 1$. -/
theorem two_dissection_eulerE_cube_pow_three_div {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE (q ^ 3) ^ 3 / eulerE q =
      eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6) ^ 2 / (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12)) +
        q * eulerE (q ^ 12) ^ 3 / eulerE (q ^ 4) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [eulerE_zero]
  · have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
    have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have h := (cubic_dissection_pair (neg_ne_zero.mpr hq0) hnq).2
    rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 3 = -(q ^ 3) by ring,
      show (-q) ^ 4 = q ^ 4 by ring, show (-q) ^ 6 = q ^ 6 by ring,
      show (-q) ^ 12 = q ^ 12 by ring, eulerE_neg_eq hq, eulerE_neg_eq hq3,
      show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at h
    obtain ⟨hE1, hE2, hE3, hE4, hE6, _, hE12, _⟩ := eulerE_ne_zero_set hq
    have hmul := congrArg (· * (eulerE (q ^ 6) ^ 2 / eulerE (q ^ 2) ^ 2)) h
    calc
      eulerE (q ^ 3) ^ 3 / eulerE q
        = eulerE (q ^ 2) ^ 3 / (eulerE q * eulerE (q ^ 4)) * eulerE (q ^ 4) * eulerE (q ^ 6) ^ 7 /
            (eulerE (q ^ 2) * (eulerE (q ^ 6) ^ 3 / (eulerE (q ^ 3) * eulerE (q ^ 12))) ^ 3 *
              eulerE (q ^ 12) ^ 3) *
            (eulerE (q ^ 6) ^ 2 / eulerE (q ^ 2) ^ 2) := by
          field_simp [hE1, hE2, hE3, hE4, hE6, hE12]
      _ = (eulerE (q ^ 4) ^ 3 / eulerE (q ^ 12) -
            (-q) * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12) ^ 3 /
              (eulerE (q ^ 4) * eulerE (q ^ 6) ^ 2)) *
            (eulerE (q ^ 6) ^ 2 / eulerE (q ^ 2) ^ 2) := hmul
      _ = eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6) ^ 2 / (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12)) +
            q * eulerE (q ^ 12) ^ 3 / eulerE (q ^ 4) := by
          field_simp [hE2, hE4, hE6, hE12]; ring

end DissectionCubic

/-! ### Lemma 5: Cubic Eta-Quotient Sum and Difference Identities -/

section CubicEtaIdentities

/-- Lemma 5, Part 1 (`\eqref{eq:13-1}`): cubic eta-quotient sum identity for
$\lVert q \rVert < 1$. -/
theorem cubic_eta_identity_add {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE (q ^ 2) ^ 7 * eulerE (q ^ 3) * eulerE (q ^ 12) /
        (eulerE q ^ 3 * eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6)) +
      2 * eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6) ^ 2 / (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12)) =
      3 * eulerE (q ^ 3) ^ 3 / eulerE q := by
  have h1 := two_dissection_eulerE_cube_div_cube_inv hq
  have h2 := two_dissection_eulerE_cube_pow_three_div hq
  obtain ⟨hE1, hE2, _, hE4, hE6, _, hE12, _⟩ := eulerE_ne_zero_set hq
  have hlhs : eulerE (q ^ 2) ^ 7 * eulerE (q ^ 3) * eulerE (q ^ 12) /
      (eulerE q ^ 3 * eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6)) =
      eulerE (q ^ 3) / eulerE q ^ 3 *
        (eulerE (q ^ 2) ^ 7 * eulerE (q ^ 12) / (eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6))) := by
    field_simp [hE1, hE4, hE6]
  have hrhs : 3 * eulerE (q ^ 3) ^ 3 / eulerE q = 3 * (eulerE (q ^ 3) ^ 3 / eulerE q) := by ring
  rw [hlhs, hrhs, h1, h2]
  field_simp [hE2, hE4, hE6, hE12]; ring

/-- Lemma 5, Part 2 (`\eqref{eq:13-2}`): cubic eta-quotient difference identity for
$\lVert q \rVert < 1$. -/
theorem cubic_eta_identity_sub {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE (q ^ 2) ^ 7 * eulerE (q ^ 3) * eulerE (q ^ 12) /
        (eulerE q ^ 3 * eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6)) -
      2 * eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6) ^ 2 / (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 12)) =
      -(eulerE q ^ 3 * eulerE (q ^ 6) ^ 2 / (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 3))) := by
  have h1 := two_dissection_eulerE_cube_div_cube_inv hq
  have h2 := two_dissection_eulerE_cube_div_cube hq
  obtain ⟨hE1, hE2, hE3, hE4, hE6, _, hE12, _⟩ := eulerE_ne_zero_set hq
  have hlhs : eulerE (q ^ 2) ^ 7 * eulerE (q ^ 3) * eulerE (q ^ 12) /
      (eulerE q ^ 3 * eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6)) =
      eulerE (q ^ 3) / eulerE q ^ 3 *
        (eulerE (q ^ 2) ^ 7 * eulerE (q ^ 12) / (eulerE (q ^ 4) ^ 3 * eulerE (q ^ 6))) := by
    field_simp [hE1, hE4, hE6]
  have hrhs : -(eulerE q ^ 3 * eulerE (q ^ 6) ^ 2 / (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 3))) =
      -(eulerE q ^ 3 / eulerE (q ^ 3) * (eulerE (q ^ 6) ^ 2 / eulerE (q ^ 2) ^ 2)) := by
    field_simp [hE2, hE3]
  rw [hlhs, hrhs, h1, h2]
  field_simp [hE2, hE4, hE6, hE12]; ring

end CubicEtaIdentities

end Papers.arxiv_2403_03464
