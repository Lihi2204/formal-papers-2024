module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Andrea Delgado, Shuzhou
   Wang, Zhenhua Wang, "Error estimates and higher order Trotter product formulas in
   Jordan-Banach algebras", arXiv:2412.20604, https://arxiv.org/abs/2412.20604, DOI:
   https://doi.org/10.1016/j.laa.2025.10.032. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20604.TaylorSeries

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Higher-Order Jordan–Trotter Product Formulas: Third Order and Beyond

Formalization of Section 4 of Chehade, Delgado, S. Wang, and Z. Wang
(`arXiv:2412.20604`), under standard Lean axioms:

* **Theorem 4.1 & Corollary 4.2** (`norm_exp_add_sub_trotterQ3_le`,
  `exp_add_sub_trotterQ3_isBigO`, `assocQ3`, `norm_exp_add_sub_assocQ3_le`,
  `exp_add_sub_assocQ3_isBigO`): third-order norm bounds and `O(t^4)` estimates.
* **Theorem 4.3** (`nonsymmTrotterStep_isBigO`, `nonsymmTrotter_isBigO`, `suzukiRealParam`,
  `suzukiRealCoeff`): recursive non-symmetric higher-order formulas and Suzuki solutions.
* **Theorem 4.4 & Remark 4.5** (`symmTrotterStep_isBigO`, `symmTrotter_isBigO`,
  `isJordanInverse_symmTrotter_trotterS2_neg`): recursive symmetric higher-order formulas.
* **Theorem 4.6** (`isBigO_odd_of_isJordanInverse_neg`, `symmTrotter_odd_isBigO`,
  `exists_symmTrotter_three_ne_four`, `not_symmTrotter_odd_eq_even`): time-reversal parity boost
  and counterexample refuting `\widetilde{Q}_{2l-1} = \widetilde{Q}_{2l}` at `l = 2`
  on `2 × 2` Pauli matrices (`README.md#formalization-notes`).
* **Remark 4.7** (`assocNonsymmTrotter_isBigO`, `assocSymmTrotter_isBigO`,
  `assocSymmTrotter_odd_isBigO`): associative Banach-algebra higher-order specializations.
-/

public section
noncomputable section

open Finset Filter Topology PaperLib PaperLib.JordanBanach PaperLib.CommJordan
open JordanBanach CommJordan
open scoped Nat

namespace Papers.arxiv_2412_20604

/-- Restrict a big-O estimate `f =O[𝓝 0] (· ^ N)` over `𝕜` to the real line `ℝ → 𝕜`. -/
theorem isBigO_real_of_field {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    {f : 𝕜 → E} {N : ℕ} (hf : f =O[𝓝 (0 : 𝕜)] fun z : 𝕜 ↦ z ^ N) :
    (fun t : ℝ ↦ f (t : 𝕜)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ N :=
  (hf.comp_tendsto <| by simpa only [RCLike.ofReal_zero] using
    ((RCLike.continuous_ofReal (K := 𝕜)).continuousAt (x := (0 : ℝ))).tendsto).trans
    (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun _ ↦ by simp⟩)
private lemma isBigO_ofNormSym_iff {𝕜 B α E' : Type*} [NormedAddCommGroup B] [Norm E']
    {f : α → NormSymAlg 𝕜 B} {g : α → E'} {l : Filter α} :
    ((fun z ↦ NormSymAlg.ofNormSym (f z)) =O[l] g) ↔ (f =O[l] g) := by
  simp only [Asymptotics.isBigO_iff, NormSymAlg.norm_ofNormSym]
private lemma analyticAt_toNormSym {𝕜 B : Type*} [RCLike 𝕜] [NormedRing B] [NormedAlgebra 𝕜 B]
    {Q : 𝕜 → B} {z : 𝕜} (hQ : AnalyticAt 𝕜 Q z) :
    AnalyticAt 𝕜 (fun s ↦ NormSymAlg.toNormSym 𝕜 (Q s)) z :=
  ((((NormSymAlg.linearEquiv 𝕜 : B ≃ₗ[𝕜] NormSymAlg 𝕜 B) : B →ₗ[𝕜] NormSymAlg 𝕜 B).mkContinuous
    1 fun x ↦ by rw [one_mul]; exact (NormSymAlg.norm_toNormSym x).le).analyticAt (Q z)).comp hQ
private lemma coeff_eq_of_sub_isBigO_real {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f g : 𝕜 → E} {a b : ℕ → E}
    (hf : HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0)
    (hg : HasFPowerSeriesAt g (oneDimSeries 𝕜 b) 0) {N : ℕ}
    (hO : (fun t : ℝ ↦ f (t : 𝕜) - g (t : 𝕜)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ N) :
    ∀ k < N, a k = b k :=
  hasFPowerSeriesAt_oneDimSeries_eq_of_isBigO_real hf <| by
    simpa only [sub_add_sub_cancel] using
      hO.add (isBigO_real_of_field (hasFPowerSeriesAt_oneDimSeries_isBigO_sub_sum hg N))
private lemma coeff_eq_of_fn_eq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f g : 𝕜 → E} {a b : ℕ → E} (hfg : f = g)
    (hf : HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0)
    (hg : HasFPowerSeriesAt g (oneDimSeries 𝕜 b) 0) (k : ℕ) : a k = b k :=
  coeff_eq_of_sub_isBigO_real hf hg (N := k + 1)
    (by simp only [hfg, sub_self, Asymptotics.isBigO_zero]) k (Nat.lt_succ_self k)
private lemma isBigO_sub_of_hasFPowerSeriesAt_eq {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f g : 𝕜 → E} {a b : ℕ → E}
    (hf : HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0)
    (hg : HasFPowerSeriesAt g (oneDimSeries 𝕜 b) 0) {N : ℕ} (heq : ∀ k < N, a k = b k) :
    (fun z : 𝕜 ↦ f z - g z) =O[𝓝 (0 : 𝕜)] fun z : 𝕜 ↦ z ^ N := by
  have hsum (z : 𝕜) : ∑ k ∈ range N, z ^ k • a k = ∑ k ∈ range N, z ^ k • b k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [heq k (Finset.mem_range.mp hk)]
  simpa only [hsum, sub_sub_sub_cancel_right] using (hasFPowerSeriesAt_oneDimSeries_isBigO_sub_sum
    hf N).sub (hasFPowerSeriesAt_oneDimSeries_isBigO_sub_sum hg N)

/-! ### 1. Third-Order Linear-Combination Formulas (Theorem 4.1 and Corollary 4.2) -/

section ThirdOrder
variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

private lemma expTerm_three (x : A) : JordanBanach.expTerm 𝕜 x 3 = (6⁻¹ : 𝕜) • (x * (x * x)) := by
  rw [JordanBanach.expTerm_def, unitalMulPow_succ, rightMulPow_succ, rightMulPow_succ,
    rightMulPow_zero]; norm_num
private lemma cauchyMulCoeff_zero {J : Type*} [Mul J] [AddCommMonoid J] (u v : ℕ → J) :
    cauchyMulCoeff u v 0 = u 0 * v 0 := by simp [cauchyMulCoeff_def]
private lemma cauchyMulCoeff_one {J : Type*} [Mul J] [AddCommMonoid J] (u v : ℕ → J) :
    cauchyMulCoeff u v 1 = u 0 * v 1 + u 1 * v 0 := by simp [cauchyMulCoeff_def, sum_range_succ]
private lemma cauchyMulCoeff_two {J : Type*} [Mul J] [AddCommMonoid J] (u v : ℕ → J) :
    cauchyMulCoeff u v 2 = u 0 * v 2 + u 1 * v 1 + u 2 * v 0 := by
  simp [cauchyMulCoeff_def, sum_range_succ, add_assoc]
private lemma cauchyMulCoeff_three {J : Type*} [Mul J] [AddCommMonoid J] (u v : ℕ → J) :
    cauchyMulCoeff u v 3 = u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0 := by
  simp [cauchyMulCoeff_def, sum_range_succ, add_assoc]
private lemma trotterJ2PairCoeff_eq (a b : A) : trotterJ2PairCoeff 𝕜 a b =
    cauchyMulCoeff (JordanBanach.expTerm 𝕜 a) (JordanBanach.expTerm 𝕜 b) := rfl
private lemma trotterS2PairCoeff_eq (a b : A) : trotterS2PairCoeff 𝕜 a b =
    quadOpCoeff 𝕜 (JordanBanach.expTerm 𝕜 ((2⁻¹ : 𝕜) • a)) (JordanBanach.expTerm 𝕜 b) := rfl

/-- Degree-3 Taylor polynomial of `trotterTargetCoeff 𝕜 ![a, b]` equals `trotterT3O 𝕜 a b z`. -/
theorem sum_range_four_trotterTargetCoeff (a b : A) (z : 𝕜) :
    ∑ k ∈ range 4, z ^ k • trotterTargetCoeff 𝕜 ![a, b] k = trotterT3O 𝕜 a b z := by
  simp only [sum_range_succ, sum_range_zero, zero_add, trotterTargetCoeff_def, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, JordanBanach.expTerm_zero,
    JordanBanach.expTerm_one, JordanBanach.expTerm_two, expTerm_three, trotterT3O_def, pow_zero,
    one_smul, pow_one, smul_smul, mul_comm (z ^ 2), mul_comm (z ^ 3)]
/-- Degree-3 Taylor polynomial of `trotterJ2PairCoeff 𝕜 a b` equals `trotterT3J 𝕜 a b z`. -/
theorem sum_range_four_trotterJ2PairCoeff (a b : A) (z : 𝕜) :
    ∑ k ∈ range 4, z ^ k • trotterJ2PairCoeff 𝕜 a b k = trotterT3J 𝕜 a b z := by
  have h2 : trotterJ2PairCoeff 𝕜 a b 2 = (2⁻¹ : 𝕜) • ((a + b) * (a + b)) := by
    simpa only [trotterJ2PairCoeff_eq, cauchyMulCoeff_def, JordanBanach.expTerm_two,
      JordanBanach.cauchyMul_eq_sum_range] using JordanBanach.expTerm_cauchyMul_deg_two 𝕜 a b
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, h2, trotterJ2PairCoeff_eq,
    cauchyMulCoeff_three, cauchyMulCoeff_one, cauchyMulCoeff_zero, trotterT3J_def]
  simp only [JordanBanach.expTerm_zero, JordanBanach.expTerm_one, JordanBanach.expTerm_two,
    expTerm_three, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_add, add_comm b a,
    pow_zero, one_smul, pow_one, smul_smul, mul_comm (z ^ 2)]; module
/-- Degree-3 Taylor polynomial of `trotterS2PairCoeff 𝕜 a b` equals `trotterT3S 𝕜 a b z`. -/
theorem sum_range_four_trotterS2PairCoeff (a b : A) (z : 𝕜) :
    ∑ k ∈ range 4, z ^ k • trotterS2PairCoeff 𝕜 a b k = trotterT3S 𝕜 a b z := by
  have h2 : trotterS2PairCoeff 𝕜 a b 2 = (2⁻¹ : 𝕜) • ((a + b) * (a + b)) := by
    have hq2 := JordanBanach.expTerm_quadCauchy_deg_two 𝕜 ((2⁻¹ : 𝕜) • a) b
    rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul] at hq2
    simpa only [trotterS2PairCoeff_eq, quadOpCoeff_def, cauchyMulCoeff_def,
      JordanBanach.expTerm_two, JordanBanach.quadCauchy_def,
      JordanBanach.cauchyMul_eq_sum_range] using hq2
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, h2, trotterT3S_def]
  simp only [trotterS2PairCoeff_eq, quadOpCoeff_def, cauchyMulCoeff_three, cauchyMulCoeff_two,
    cauchyMulCoeff_one, cauchyMulCoeff_zero, JordanBanach.expTerm_zero,
    JordanBanach.expTerm_one, JordanBanach.expTerm_two, expTerm_three,
    smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, mul_add, add_mul, smul_add,
    mul_comm (a * a) a, mul_comm a (a * b), mul_comm (a * a) b, pow_zero, one_smul,
    pow_one, mul_comm (z ^ 2)]; norm_num; module
/-- Degree-3 Taylor polynomial of `trotterS2TildeCoeff` equals `trotterT3STilde`. -/
theorem sum_range_four_trotterS2TildeCoeff (a b : A) (z : 𝕜) :
    ∑ k ∈ range 4, z ^ k • trotterS2TildeCoeff 𝕜 a b k = trotterT3STilde 𝕜 a b z := by
  change ∑ k ∈ range 4, z ^ k • trotterS2PairCoeff 𝕜 b a k = _
  rw [sum_range_four_trotterS2PairCoeff, trotterT3STilde_eq_swap]
/-- Remainder estimate `\label{inqt:T3o}` for `exp (z • (a + b)) - trotterT3O 𝕜 a b z`. -/
theorem norm_exp_add_sub_trotterT3O_le (a b : A) (z : 𝕜) :
    ‖JordanBanach.exp 𝕜 (z • (a + b)) - trotterT3O 𝕜 a b z‖ ≤
      (‖z‖ ^ 4 * (‖a‖ + ‖b‖) ^ 4 / 24) * Real.exp (‖z‖ * (‖a‖ + ‖b‖)) := by
  have hrem := (isNormalizedExpMajorized_trotterTarget 𝕜 ![a, b]).norm_sub_sum_le
    (hasEntireCoeffSeries_trotterTarget 𝕜 ![a, b]) (N := 4) (by omega) z
  simp only [trotterTarget_def, sum_range_four_trotterTargetCoeff, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, show (4 ! : ℝ) = 24 by norm_num, mul_pow,
    one_mul] at hrem; exact hrem.trans (by gcongr <;> exact norm_add_le a b)
/-- Remainder estimate `\label{inqt:T3j}` for `trotterJ2Pair 𝕜 a b z - trotterT3J 𝕜 a b z`. -/
theorem norm_trotterJ2Pair_sub_trotterT3J_le (a b : A) (z : 𝕜) :
    ‖trotterJ2Pair 𝕜 a b z - trotterT3J 𝕜 a b z‖ ≤
      (‖z‖ ^ 4 * (‖a‖ + ‖b‖) ^ 4 / 24) * Real.exp (‖z‖ * (‖a‖ + ‖b‖)) := by
  simpa only [sum_range_four_trotterJ2PairCoeff, one_mul, mul_pow, show (4 ! : ℝ) = 24 by
    norm_num] using (isNormalizedExpMajorized_trotterJ2Pair 𝕜 a b).norm_sub_sum_le
    (hasEntireCoeffSeries_trotterJ2Pair 𝕜 a b) (N := 4) (by omega) z
/-- Remainder estimate `\label{inqt:T3s}` for `trotterS2Pair 𝕜 a b z - trotterT3S 𝕜 a b z`. -/
theorem norm_trotterS2Pair_sub_trotterT3S_le (a b : A) (z : 𝕜) :
    ‖trotterS2Pair 𝕜 a b z - trotterT3S 𝕜 a b z‖ ≤
      3 * (‖z‖ ^ 4 * (‖a‖ + ‖b‖) ^ 4 / 24) * Real.exp (‖z‖ * (‖a‖ + ‖b‖)) := by
  simpa only [sum_range_four_trotterS2PairCoeff, mul_pow, show (4 ! : ℝ) = 24 by norm_num] using
    (isNormalizedExpMajorized_trotterS2Pair 𝕜 a b).norm_sub_sum_le
      (hasEntireCoeffSeries_trotterS2Pair 𝕜 a b) (N := 4) (by omega) z
/-- Remainder estimate `\label{inqt:tT3s}` for `trotterS2Tilde - trotterT3STilde`. -/
theorem norm_trotterS2Tilde_sub_trotterT3STilde_le (a b : A) (z : 𝕜) :
    ‖trotterS2Tilde 𝕜 a b z - trotterT3STilde 𝕜 a b z‖ ≤
      3 * (‖z‖ ^ 4 * (‖a‖ + ‖b‖) ^ 4 / 24) * Real.exp (‖z‖ * (‖a‖ + ‖b‖)) := by
  simpa only [trotterS2Tilde_eq_swap, trotterT3STilde_eq_swap, add_comm ‖b‖ ‖a‖] using
    norm_trotterS2Pair_sub_trotterT3S_le 𝕜 b a z
/-- Theorem 4.1:
third-order Jordan–Trotter norm error bound in any unital Jordan–Banach algebra. -/
theorem norm_exp_add_sub_trotterQ3_le (a b : A) (z : 𝕜) :
    ‖JordanBanach.exp 𝕜 (z • (a + b)) - trotterQ3 𝕜 a b z‖ ≤
      (2 / 9 : ℝ) * ‖z‖ ^ 4 * (‖a‖ + ‖b‖) ^ 4 * Real.exp (‖z‖ * (‖a‖ + ‖b‖)) := by
  let R : ℝ := (‖z‖ ^ 4 * (‖a‖ + ‖b‖) ^ 4 / 24) * Real.exp (‖z‖ * (‖a‖ + ‖b‖))
  have h1 : ‖trotterQ3 𝕜 a b z - trotterT3O 𝕜 a b z‖ ≤
      (2 / 3 : ℝ) * (3 * R) + (2 / 3 : ℝ) * (3 * R) + (1 / 3 : ℝ) * R := by
    rw [show trotterQ3 𝕜 a b z - trotterT3O 𝕜 a b z =
      (2 / 3 : 𝕜) • (trotterS2Pair 𝕜 a b z - trotterT3S 𝕜 a b z) +
        (2 / 3 : 𝕜) • (trotterS2Tilde 𝕜 a b z - trotterT3STilde 𝕜 a b z) -
        (1 / 3 : 𝕜) • (trotterJ2Pair 𝕜 a b z - trotterT3J 𝕜 a b z) by
      rw [trotterQ3_def, trotterT3O_eq]; simp only [smul_sub]; abel]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    simp only [norm_smul, norm_div, norm_one, RCLike.norm_ofNat]
    gcongr <;> [exact (norm_trotterS2Pair_sub_trotterT3S_le 𝕜 a b z).trans_eq (mul_assoc _ _ _);
      exact (norm_trotterS2Tilde_sub_trotterT3STilde_le 𝕜 a b z).trans_eq (mul_assoc _ _ _);
      exact norm_trotterJ2Pair_sub_trotterT3J_le 𝕜 a b z]
  rw [← sub_sub_sub_cancel_right _ (trotterQ3 𝕜 a b z) (trotterT3O 𝕜 a b z)]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_exp_add_sub_trotterT3O_le 𝕜 a b z)
    h1)).trans_eq (by dsimp only [R]; ring)
/-- Theorem 4.1 (`\label{eqt:3order:lc}` over `𝕜`): `exp (z • (a + b)) - trotterQ3 𝕜 a b z` is
`O(z ^ 4)` as `z → 0` in `𝕜`. -/
theorem exp_add_sub_trotterQ3_isBigO (a b : A) :
    (fun z : 𝕜 ↦ JordanBanach.exp 𝕜 (z • (a + b)) - trotterQ3 𝕜 a b z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ 4 := by
  refine Asymptotics.isBigO_iff.mpr ⟨(2 / 9 : ℝ) * (‖a‖ + ‖b‖) ^ 4 * Real.exp (‖a‖ + ‖b‖),
    Eventually.mono (Metric.ball_mem_nhds (0 : 𝕜) zero_lt_one) fun z hz ↦ ?_⟩
  refine (norm_exp_add_sub_trotterQ3_le 𝕜 a b z).trans ?_; rw [norm_pow]
  have hexp : Real.exp (‖z‖ * (‖a‖ + ‖b‖)) ≤ Real.exp (‖a‖ + ‖b‖) := Real.exp_le_exp.mpr <|
    mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.mp hz).le
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)
/-- Theorem 4.1 (`\label{eqt:3order:lc}` along `ℝ → 𝕜`). -/
theorem exp_add_sub_trotterQ3_isBigO_real (a b : A) :
    (fun t : ℝ ↦ JordanBanach.exp 𝕜 ((t : 𝕜) • (a + b)) - trotterQ3 𝕜 a b (t : 𝕜)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 4 := isBigO_real_of_field (exp_add_sub_trotterQ3_isBigO 𝕜 a b)

section AssociativeThirdOrder
variable {B : Type*} [NormedRing B] [NormedAlgebra 𝕜 B]

/-- Associative third-order linear combination. -/
@[expose] def assocQ3 (a b : B) (z : 𝕜) : B :=
  (2 / 3 : 𝕜) • (NormedSpace.exp ((z / 2) • a) * NormedSpace.exp (z • b) *
      NormedSpace.exp ((z / 2) • a)) +
    (2 / 3 : 𝕜) • (NormedSpace.exp ((z / 2) • b) * NormedSpace.exp (z • a) *
      NormedSpace.exp ((z / 2) • b)) -
    (1 / 6 : 𝕜) • (NormedSpace.exp (z • a) * NormedSpace.exp (z • b)) -
    (1 / 6 : 𝕜) • (NormedSpace.exp (z • b) * NormedSpace.exp (z • a))
/-- Definitional formula for `assocQ3`. -/
theorem assocQ3_def (a b : B) (z : 𝕜) : assocQ3 𝕜 a b z =
    (2 / 3 : 𝕜) • (NormedSpace.exp ((z / 2) • a) * NormedSpace.exp (z • b) *
        NormedSpace.exp ((z / 2) • a)) +
      (2 / 3 : 𝕜) • (NormedSpace.exp ((z / 2) • b) * NormedSpace.exp (z • a) *
        NormedSpace.exp ((z / 2) • b)) -
      (1 / 6 : 𝕜) • (NormedSpace.exp (z • a) * NormedSpace.exp (z • b)) -
      (1 / 6 : 𝕜) • (NormedSpace.exp (z • b) * NormedSpace.exp (z • a)) := rfl
@[simp] theorem assocQ3_at_zero (a b : B) : assocQ3 𝕜 a b 0 = 1 := by
  simp only [assocQ3_def, zero_div, zero_smul, NormedSpace.exp_zero, mul_one, ← add_smul,
    ← sub_smul]; norm_num

variable [CompleteSpace B]
/-- Bridge identifying `assocQ3 𝕜 a b z` with `NormSymAlg.ofNormSym (trotterQ3 𝕜 ...)`. -/
theorem assocQ3_eq_ofNormSym_trotterQ3 (a b : B) (z : 𝕜) : assocQ3 𝕜 a b z = NormSymAlg.ofNormSym
    (trotterQ3 𝕜 (NormSymAlg.toNormSym 𝕜 a) (NormSymAlg.toNormSym 𝕜 b) z) := by
  let _inv2 : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  simp only [trotterQ3_def, trotterS2Pair_def, trotterS2Tilde_eq_swap, trotterJ2Pair_def,
    NormSymAlg.ofNormSym_sub, NormSymAlg.ofNormSym_add, NormSymAlg.ofNormSym_smul,
    NormSymAlg.ofNormSym_quadOp, NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_exp,
    NormSymAlg.ofNormSym_toNormSym, invOf_eq_inv, smul_add, smul_smul,
    show (1 / 3 : 𝕜) * 2⁻¹ = 1 / 6 by norm_num, assocQ3_def]; abel
private lemma exp_sub_assocQ3_eq (a b : B) (z : 𝕜) :
    NormedSpace.exp (z • (a + b)) - assocQ3 𝕜 a b z = NormSymAlg.ofNormSym
      (JordanBanach.exp 𝕜 (z • (NormSymAlg.toNormSym 𝕜 a + NormSymAlg.toNormSym 𝕜 b)) -
        trotterQ3 𝕜 (NormSymAlg.toNormSym 𝕜 a) (NormSymAlg.toNormSym 𝕜 b) z) := by
  simp only [NormSymAlg.ofNormSym_sub, NormSymAlg.ofNormSym_exp, NormSymAlg.ofNormSym_smul,
    NormSymAlg.ofNormSym_add, NormSymAlg.ofNormSym_toNormSym, assocQ3_eq_ofNormSym_trotterQ3]
/-- Corollary 4.2 norm error bound in any unital associative Banach `𝕜`-algebra. -/
theorem norm_exp_add_sub_assocQ3_le (a b : B) (z : 𝕜) :
    ‖NormedSpace.exp (z • (a + b)) - assocQ3 𝕜 a b z‖ ≤
      (2 / 9 : ℝ) * ‖z‖ ^ 4 * (‖a‖ + ‖b‖) ^ 4 * Real.exp (‖z‖ * (‖a‖ + ‖b‖)) := by
  rw [exp_sub_assocQ3_eq, NormSymAlg.norm_ofNormSym]; simpa only [NormSymAlg.norm_toNormSym] using
    norm_exp_add_sub_trotterQ3_le 𝕜 (NormSymAlg.toNormSym 𝕜 a) (NormSymAlg.toNormSym 𝕜 b) z
/-- Corollary 4.2. -/
theorem exp_add_sub_assocQ3_isBigO (a b : B) :
    (fun z : 𝕜 ↦ NormedSpace.exp (z • (a + b)) - assocQ3 𝕜 a b z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ 4 := by
  simp_rw [exp_sub_assocQ3_eq, isBigO_ofNormSym_iff]
  exact exp_add_sub_trotterQ3_isBigO 𝕜 (NormSymAlg.toNormSym 𝕜 a) (NormSymAlg.toNormSym 𝕜 b)
/-- Corollary 4.2 along `ℝ → 𝕜`: `exp ((t : 𝕜) • (a + b)) - assocQ3 𝕜 a b (t : 𝕜) = O(t ^ 4)`. -/
theorem exp_add_sub_assocQ3_isBigO_real (a b : B) :
    (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • (a + b)) - assocQ3 𝕜 a b (t : 𝕜)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 4 := isBigO_real_of_field (exp_add_sub_assocQ3_isBigO 𝕜 a b)

end AssociativeThirdOrder
end ThirdOrder

/-! ### 2. Second-Order `O(t³)` Base Estimates for Recursive Higher-Order Steps -/

section SecondOrderBase
variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

private lemma cauchyMulCoeff_deg_lt_three_expTerm {u v : ℕ → A} {x y : A}
    (hu : ∀ k < 3, u k = JordanBanach.expTerm 𝕜 x k)
    (hv : ∀ k < 3, v k = JordanBanach.expTerm 𝕜 y k) :
    ∀ k < 3, cauchyMulCoeff u v k = JordanBanach.expTerm 𝕜 (x + y) k := fun k hk ↦ by
  interval_cases k
  · simp [cauchyMulCoeff_zero, hu 0 (by omega), hv 0 (by omega)]
  · simp [cauchyMulCoeff_one, hu 0 (by omega), hv 0 (by omega), hu 1 (by omega), hv 1 (by omega),
      JordanBanach.expTerm_zero, JordanBanach.expTerm_one, add_comm]
  · have he := JordanBanach.expTerm_cauchyMul_deg_two 𝕜 x y
    rw [JordanBanach.cauchyMul_eq_sum_range, sum_range_succ, sum_range_succ, sum_range_one] at he
    simpa [cauchyMulCoeff_two, hu 0 (by omega), hu 1 (by omega), hu 2 (by omega), hv 0 (by omega),
      hv 1 (by omega), hv 2 (by omega), JordanBanach.expTerm_zero, JordanBanach.expTerm_one,
      JordanBanach.expTerm_two] using he
private lemma jordanTripleCoeff_deg_lt_three_expTerm {u v w : ℕ → A} {x y z : A}
    (hu : ∀ k < 3, u k = JordanBanach.expTerm 𝕜 x k)
    (hv : ∀ k < 3, v k = JordanBanach.expTerm 𝕜 y k)
    (hw : ∀ k < 3, w k = JordanBanach.expTerm 𝕜 z k) :
    ∀ k < 3, jordanTripleCoeff u v w k = JordanBanach.expTerm 𝕜 (x + y + z) k := fun k hk ↦ by
  rw [jordanTripleCoeff_def, cauchyMulCoeff_deg_lt_three_expTerm 𝕜
      (cauchyMulCoeff_deg_lt_three_expTerm 𝕜 hu hv) hw k hk,
    cauchyMulCoeff_deg_lt_three_expTerm 𝕜 (cauchyMulCoeff_deg_lt_three_expTerm 𝕜 hv hw) hu k hk,
    cauchyMulCoeff_deg_lt_three_expTerm 𝕜 (cauchyMulCoeff_deg_lt_three_expTerm 𝕜 hu hw) hv k hk,
    show y + z + x = x + y + z by abel, show x + z + y = x + y + z by abel,
    add_sub_cancel_right]
private lemma quadOpCoeff_deg_lt_three_expTerm {u v : ℕ → A} {x y : A}
    (hu : ∀ k < 3, u k = JordanBanach.expTerm 𝕜 ((2⁻¹ : 𝕜) • x) k)
    (hv : ∀ k < 3, v k = JordanBanach.expTerm 𝕜 y k) :
    ∀ k < 3, quadOpCoeff 𝕜 u v k = JordanBanach.expTerm 𝕜 (x + y) k := fun k hk ↦ by
  rw [quadOpCoeff_eq_jordanTripleCoeff, show x + y = (2⁻¹ : 𝕜) • x + y + (2⁻¹ : 𝕜) • x by
    rw [add_right_comm, ← two_smul 𝕜, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]]
  exact jordanTripleCoeff_deg_lt_three_expTerm 𝕜 hu hv hu k hk

/-- Degree-`< 3` agreement of `trotterJ2Coeff` and `trotterTargetCoeff`. -/
theorem trotterJ2Coeff_eq_expTerm_of_lt_three {m : ℕ} (a : Fin m → A) :
    ∀ k < 3, trotterJ2Coeff 𝕜 a k = trotterTargetCoeff 𝕜 a k := by
  induction m with
  | zero => intro k hk; interval_cases k <;> simp [trotterJ2Coeff_def, trotterTargetCoeff_def,
      JordanBanach.expTerm_one, JordanBanach.expTerm_two]
  | succ j ih => cases j with
    | zero => intro k _; rw [trotterJ2Coeff_def, trotterTargetCoeff_def, Fin.sum_univ_one]
    | succ n =>
      intro k hk; change cauchyMulCoeff (JordanBanach.expTerm 𝕜 (a (Fin.last (n + 1))))
        (trotterJ2Coeff 𝕜 (fun i : Fin (n + 1) ↦ a i.castSucc)) k = _
      rw [trotterTargetCoeff_def, Fin.sum_univ_castSucc a, add_comm _ (a (Fin.last (n + 1)))]
      exact cauchyMulCoeff_deg_lt_three_expTerm 𝕜 (fun _ _ ↦ rfl) (ih fun i ↦ a i.castSucc) k hk
/-- Degree-`< 3` agreement of `trotterQS2Coeff` and `trotterTargetCoeff`. -/
theorem trotterQS2Coeff_eq_expTerm_of_lt_three {p : ℕ} (a : Fin (2 * p + 1) → A) :
    ∀ k < 3, trotterQS2Coeff 𝕜 a k = trotterTargetCoeff 𝕜 a k := by
  have hpre : ∀ (j : ℕ) (hj : j ≤ p) (k : ℕ), k < 3 → trotterQS2PrefixCoeff 𝕜 a j hj k =
      JordanBanach.expTerm 𝕜 (∑ i : Fin (2 * j + 1), a ⟨i.1, by omega⟩) k := by
    intro j; induction j with
    | zero => intro hj k _; rw [trotterQS2PrefixCoeff_def, Fin.sum_univ_one]; rfl
    | succ m ih =>
      intro hj k hk; rw [trotterQS2PrefixCoeff_def]
      have hsum : (∑ i : Fin (2 * (m + 1) + 1), a ⟨i.1, by omega⟩) = a ⟨2 * m + 1, by omega⟩ +
          (∑ i : Fin (2 * m + 1), a ⟨i.1, by omega⟩) + a ⟨2 * m + 2, by omega⟩ := by
        rw [Fin.sum_univ_castSucc (n := 2 * (m + 1))]
        change (∑ i : Fin (2 * m + 1 + 1), a ⟨i.1, by omega⟩) + a ⟨2 * (m + 1), by omega⟩ = _
        rw [Fin.sum_univ_castSucc (n := 2 * m + 1)]; simp only [Fin.val_castSucc, Fin.val_last,
          show 2 * (m + 1) = 2 * m + 2 by omega]; abel
      rw [hsum]; exact jordanTripleCoeff_deg_lt_three_expTerm 𝕜 (fun _ _ ↦ rfl)
        (ih (Nat.le_of_succ_le hj)) (fun _ _ ↦ rfl) k hk
  exact fun k hk ↦ hpre p le_rfl k hk
/-- Degree-`< 3` agreement of `trotterS2Coeff` and `trotterTargetCoeff`. -/
theorem trotterS2Coeff_eq_expTerm_of_lt_three {m : ℕ} (a : Fin m → A) :
    ∀ k < 3, trotterS2Coeff 𝕜 a k = trotterTargetCoeff 𝕜 a k := by
  induction m with
  | zero => intro k hk; interval_cases k <;> simp [trotterS2Coeff_def, trotterTargetCoeff_def,
      JordanBanach.expTerm_one, JordanBanach.expTerm_two]
  | succ j ih => cases j with
    | zero => intro k _; rw [trotterS2Coeff_def, trotterTargetCoeff_def, Fin.sum_univ_one]
    | succ n =>
      intro k hk; change quadOpCoeff 𝕜 (JordanBanach.expTerm 𝕜 ((2⁻¹ : 𝕜) • a (Fin.last (n + 1))))
        (trotterS2Coeff 𝕜 (fun i : Fin (n + 1) ↦ a i.castSucc)) k = _
      rw [trotterTargetCoeff_def, Fin.sum_univ_castSucc a, add_comm _ (a (Fin.last (n + 1)))]
      exact quadOpCoeff_deg_lt_three_expTerm 𝕜 (fun _ _ ↦ rfl) (ih fun i ↦ a i.castSucc) k hk
/-- Second-order error estimate `trotterTarget 𝕜 a z - trotterJ2 𝕜 a z = O(z ^ 3)`. -/
theorem trotterTarget_sub_trotterJ2_isBigO_field {m : ℕ} (a : Fin m → A) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - trotterJ2 𝕜 a z) =O[𝓝 (0 : 𝕜)] fun z : 𝕜 ↦ z ^ 3 :=
  isBigO_sub_of_hasFPowerSeriesAt_eq (hasEntireCoeffSeries_trotterTarget 𝕜 a).hasFPowerSeriesAt
    (hasEntireCoeffSeries_trotterJ2 𝕜 a).hasFPowerSeriesAt
    fun k hk ↦ (trotterJ2Coeff_eq_expTerm_of_lt_three 𝕜 a k hk).symm
/-- Second-order error estimate `trotterTarget 𝕜 a z - trotterS2 𝕜 a z = O(z ^ 3)`. -/
theorem trotterTarget_sub_trotterS2_isBigO_field {m : ℕ} (a : Fin m → A) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - trotterS2 𝕜 a z) =O[𝓝 (0 : 𝕜)] fun z : 𝕜 ↦ z ^ 3 :=
  isBigO_sub_of_hasFPowerSeriesAt_eq (hasEntireCoeffSeries_trotterTarget 𝕜 a).hasFPowerSeriesAt
    (hasEntireCoeffSeries_trotterS2 𝕜 a).hasFPowerSeriesAt
    fun k hk ↦ (trotterS2Coeff_eq_expTerm_of_lt_three 𝕜 a k hk).symm
/-- Second-order error estimate `trotterTarget 𝕜 a z - trotterQS2 𝕜 a z = O(z ^ 3)`. -/
theorem trotterTarget_sub_trotterQS2_isBigO_field {p : ℕ} (a : Fin (2 * p + 1) → A) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - trotterQS2 𝕜 a z) =O[𝓝 (0 : 𝕜)] fun z : 𝕜 ↦ z ^ 3 :=
  isBigO_sub_of_hasFPowerSeriesAt_eq (hasEntireCoeffSeries_trotterTarget 𝕜 a).hasFPowerSeriesAt
    (hasEntireCoeffSeries_trotterQS2 𝕜 a).hasFPowerSeriesAt
    fun k hk ↦ (trotterQS2Coeff_eq_expTerm_of_lt_three 𝕜 a k hk).symm
end SecondOrderBase

/-! ### 3. Non-Symmetric Higher-Order Formula (Theorem 4.3) and Suzuki Real Solutions -/

section NonSymmHigherOrder

private lemma hasFPowerSeriesAt_oneDimSeries_const_one (𝕜 : Type*) {A : Type*}
    [RCLike 𝕜] [NormedAddCommGroup A] [NormedSpace 𝕜 A] [One A] :
    HasFPowerSeriesAt (fun _ : 𝕜 ↦ (1 : A))
      (oneDimSeries 𝕜 fun n ↦ if n = 0 then (1 : A) else 0) 0 :=
  hasFPowerSeriesAt_iff.mpr <| Eventually.of_forall fun z ↦ by
    simpa only [zero_add, oneDimSeries_coeff, ↓reduceIte, pow_zero, one_smul] using
      hasSum_single (0 : ℕ) (f := fun n ↦ z ^ n • if n = 0 then (1 : A) else (0 : A))
        fun b hb ↦ by simp [hb]

/-- Left-nested Cauchy product of coefficient sequences `u : Fin r → ℕ → A`. -/
@[expose] def leftMulFoldCoeff {A : Type*} [Mul A] [One A] [AddCommMonoid A] :
    {r : ℕ} → (Fin r → ℕ → A) → ℕ → A
  | 0, _, n => if n = 0 then 1 else 0
  | 1, u, n => u 0 n
  | k + 2, u, n => cauchyMulCoeff (leftMulFoldCoeff (fun i : Fin (k + 1) ↦ u i.castSucc))
      (u (Fin.last (k + 1))) n
@[simp] theorem leftMulFoldCoeff_zero {A : Type*} [Mul A] [One A] [AddCommMonoid A]
    (u : Fin 0 → ℕ → A) (n : ℕ) : leftMulFoldCoeff u n = if n = 0 then 1 else 0 := rfl
@[simp] theorem leftMulFoldCoeff_one {A : Type*} [Mul A] [One A] [AddCommMonoid A]
    (u : Fin 1 → ℕ → A) (n : ℕ) : leftMulFoldCoeff u n = u 0 n := rfl
/-- Step equation for `leftMulFoldCoeff` on `k + 2` sequences. -/
theorem leftMulFoldCoeff_add_two {A : Type*} [Mul A] [One A] [AddCommMonoid A] {k : ℕ}
    (u : Fin (k + 2) → ℕ → A) (n : ℕ) : leftMulFoldCoeff u n =
    cauchyMulCoeff (leftMulFoldCoeff (fun i : Fin (k + 1) ↦ u i.castSucc))
      (u (Fin.last (k + 1))) n := rfl

private lemma cauchyMulCoeff_eq_of_le {A : Type*} [Mul A] [AddCommMonoid A] {u u' v v' : ℕ → A}
    {n : ℕ} (hu : ∀ k ≤ n, u k = u' k) (hv : ∀ k ≤ n, v k = v' k) :
    cauchyMulCoeff u v n = cauchyMulCoeff u' v' n := sum_congr rfl fun k hk ↦ by
  rw [hu k (Nat.lt_succ_iff.mp (mem_range.mp hk)), hv (n - k) (Nat.sub_le n k)]
private lemma cauchyMulCoeff_sub_eq {A : Type*} [NonAssocRing A] {u u' v v' : ℕ → A} {n : ℕ}
    (hn : 1 ≤ n) (hu0 : u 0 = 1) (hu0' : u' 0 = 1) (hv0 : v 0 = 1) (hv0' : v' 0 = 1)
    (hu : ∀ k < n, u k = u' k) (hv : ∀ k < n, v k = v' k) :
    cauchyMulCoeff u v n - cauchyMulCoeff u' v' n = (u n - u' n) + (v n - v' n) := by
  rw [cauchyMulCoeff_def, cauchyMulCoeff_def, ← sum_sub_distrib, sum_range_succ, Nat.sub_self,
    hv0, hv0', mul_one, mul_one, sum_eq_single (0 : ℕ) (fun k hk hk0 ↦ by
      rw [hu k (mem_range.mp hk), hv (n - k) (Nat.sub_lt hn (Nat.pos_of_ne_zero hk0)), sub_self])
    (fun hm ↦ absurd (mem_range.mpr hn) hm), Nat.sub_zero, hu0, hu0', one_mul, one_mul, add_comm]
private lemma leftMulFoldCoeff_at_zero {A : Type*} [MulOneClass A] [AddCommMonoid A] {r : ℕ}
    {u : Fin r → ℕ → A} (hu0 : ∀ j, u j 0 = 1) : leftMulFoldCoeff u 0 = 1 := by
  induction r with | zero => simp | succ k ih => cases k with | zero => simp [hu0 0] | succ _ =>
    rw [leftMulFoldCoeff_add_two, cauchyMulCoeff_def, sum_range_one, Nat.sub_zero,
      ih fun i ↦ hu0 i.castSucc, hu0, one_mul]
private lemma leftMulFoldCoeff_eq_of_le {A : Type*} [Mul A] [One A] [AddCommMonoid A] {r : ℕ}
    {u u' : Fin r → ℕ → A} {n : ℕ} (h : ∀ j, ∀ k ≤ n, u j k = u' j k) :
    ∀ k ≤ n, leftMulFoldCoeff u k = leftMulFoldCoeff u' k := by
  induction r with | zero => intro _ _; rfl | succ m ih => cases m with
    | zero => exact h 0
    | succ p => intro k hk; rw [leftMulFoldCoeff_add_two, leftMulFoldCoeff_add_two]
                exact cauchyMulCoeff_eq_of_le (fun i hi ↦ ih (fun j l hl ↦ h j.castSucc l hl)
                  i (hi.trans hk)) fun i hi ↦ h (Fin.last (p + 1)) i (hi.trans hk)
private lemma leftMulFoldCoeff_sub_eq {A : Type*} [NonAssocRing A] {r n : ℕ} (hn : 1 ≤ n)
    {u u' : Fin r → ℕ → A} (hu0 : ∀ j, u j 0 = 1) (hu0' : ∀ j, u' j 0 = 1)
    (hlt : ∀ j, ∀ k < n, u j k = u' j k) :
    leftMulFoldCoeff u n - leftMulFoldCoeff u' n = ∑ j : Fin r, (u j n - u' j n) := by
  induction r with | zero => simp | succ m ih => cases m with | zero => simp | succ p =>
    rw [leftMulFoldCoeff_add_two, leftMulFoldCoeff_add_two, cauchyMulCoeff_sub_eq hn
        (leftMulFoldCoeff_at_zero fun i ↦ hu0 i.castSucc)
        (leftMulFoldCoeff_at_zero fun i ↦ hu0' i.castSucc) (hu0 _) (hu0' _)
        (fun k hk ↦ leftMulFoldCoeff_eq_of_le (fun i l hl ↦ hlt i.castSucc l (hl.trans_lt hk))
          k le_rfl) (hlt _),
      ih (fun i ↦ hu0 i.castSucc) (fun i ↦ hu0' i.castSucc) (fun i ↦ hlt i.castSucc)]
    nth_rw 2 [Fin.sum_univ_castSucc]

section
variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- 1D formal power series at `0` of `nonsymmTrotterStep 𝕜 c Q`. -/
theorem hasFPowerSeriesAt_nonsymmTrotterStep {r : ℕ} (c : Fin r → 𝕜) {Q : 𝕜 → A} {q : ℕ → A}
    (hQ : HasFPowerSeriesAt Q (oneDimSeries 𝕜 q) 0) :
    HasFPowerSeriesAt (nonsymmTrotterStep 𝕜 c Q)
      (oneDimSeries 𝕜 (leftMulFoldCoeff fun j n ↦ c j ^ n • q n)) 0 := by
  induction r with
  | zero => exact (hasFPowerSeriesAt_oneDimSeries_const_one 𝕜).congr <|
      Eventually.of_forall fun _ ↦ by rw [nonsymmTrotterStep_def, leftMulFold_zero]
  | succ k ih =>
    cases k with
    | zero => exact (hasFPowerSeriesAt_oneDimSeries_comp_mul hQ (c 0)).congr <|
        Eventually.of_forall fun _ ↦ by rw [nonsymmTrotterStep_def, leftMulFold_one]
    | succ p =>
      exact (hasFPowerSeriesAt_oneDimSeries_mul (ih fun i ↦ c i.castSucc)
          (hasFPowerSeriesAt_oneDimSeries_comp_mul hQ (c (Fin.last _)))).congr <|
        Eventually.of_forall fun _ ↦ by simp only [nonsymmTrotterStep_def, leftMulFold_add_two]
/-- Reduction of `leftMulFold` of single-generator exponentials via `exp_smul_add`. -/
theorem leftMulFold_exp_smul {r : ℕ} (hr : 0 < r) (c : Fin r → 𝕜) (B : A) (z : 𝕜) :
    leftMulFold (fun j ↦ JordanBanach.exp 𝕜 ((c j * z) • B)) =
      JordanBanach.exp 𝕜 (((∑ j, c j) * z) • B) := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ p =>
      rw [leftMulFold_add_two, ih (Nat.succ_pos p) (fun i ↦ c i.castSucc),
        ← JordanBanach.exp_smul_add]
      congr 2; rw [Fin.sum_univ_castSucc c, add_mul]
/-- Single recursive step of Theorem 4.3. -/
theorem nonsymmTrotterStep_isBigO {m r n : ℕ} (hn : 1 ≤ n) (a : Fin m → A) {Q : 𝕜 → A}
    (hQ_an : AnalyticAt 𝕜 Q 0) (hO : (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - Q (t : 𝕜))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ n) {c : Fin r → 𝕜} (hc1 : ∑ j, c j = 1)
    (hcn : ∑ j, c j ^ n = 0) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - nonsymmTrotterStep 𝕜 c Q z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ (n + 1) := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by subst hr0; simp at hc1
  obtain ⟨q, hq⟩ := analyticAt_exists_oneDimSeries hQ_an
  let e : ℕ → A := trotterTargetCoeff 𝕜 a
  have he := (hasEntireCoeffSeries_trotterTarget 𝕜 a).hasFPowerSeriesAt
  have hlt : ∀ k < n, q k = e k := fun k hk ↦ (coeff_eq_of_sub_isBigO_real he hq hO k hk).symm
  have he0 : e 0 = 1 := by simp [e, trotterTargetCoeff_def]
  have hsub : leftMulFoldCoeff (fun j k ↦ c j ^ k • q k) n =
      leftMulFoldCoeff (fun j k ↦ c j ^ k • e k) n := sub_eq_zero.mp <| by
    rw [leftMulFoldCoeff_sub_eq hn (fun _ ↦ by simp [hlt 0 hn, he0]) (fun _ ↦ by simp [he0])
      fun _ k hk ↦ by rw [hlt k hk]]; simp only [← smul_sub, ← sum_smul, hcn, zero_smul]
  refine isBigO_sub_of_hasFPowerSeriesAt_eq ((hasFPowerSeriesAt_nonsymmTrotterStep 𝕜 c he).congr
      (Eventually.of_forall fun z ↦ by simp_rw [nonsymmTrotterStep_def, trotterTarget_def,
        leftMulFold_exp_smul 𝕜 hr c (∑ k, a k) z, hc1, one_mul]))
    (hasFPowerSeriesAt_nonsymmTrotterStep 𝕜 c hq) fun k hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun h ↦ (leftMulFoldCoeff_eq_of_le (fun _ l hl ↦ by rw [hlt l (hl.trans_lt h)]) k
        le_rfl).symm) fun h' ↦ h' ▸ hsub.symm
/-- Local analyticity at `0` of `nonsymmTrotter Q₂ r c n` when `Q₂` is analytic at `0`. -/
theorem analyticAt_nonsymmTrotter_zero {Q₂ : 𝕜 → A} (hQ₂ : AnalyticAt 𝕜 Q₂ 0)
    (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜) (n : ℕ) : AnalyticAt 𝕜 (nonsymmTrotter Q₂ r c n) 0 := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | _ | k <;> try exact hQ₂
    rw [nonsymmTrotter_add_three]
    exact analyticAt_nonsymmTrotterStep 𝕜 (c (k + 3)) fun _ ↦ by
      rw [mul_zero]; exact ih _ (by omega)
/-- Theorem 4.3: recursive non-symmetric higher-order
Jordan–Trotter product approximation for any analytic second-order base `Q₂` and `n ≥ 2`. -/
theorem nonsymmTrotter_isBigO {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → A) {Q₂ : 𝕜 → A}
    (hQ₂_an : AnalyticAt 𝕜 Q₂ 0) (hO₂ : (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - Q₂ (t : 𝕜))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜)
    (hc : ∀ k, 3 ≤ k → k ≤ n → (∑ j, c k j = 1 ∧ ∑ j, c k j ^ k = 0)) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - nonsymmTrotter Q₂ r c n z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨q₂, hq₂⟩ := analyticAt_exists_oneDimSeries hQ₂_an
    have he := (hasEntireCoeffSeries_trotterTarget 𝕜 a).hasFPowerSeriesAt; rw [nonsymmTrotter_two]
    exact isBigO_sub_of_hasFPowerSeriesAt_eq he hq₂ (coeff_eq_of_sub_isBigO_real he hq₂ hO₂)
  | succ k hk ih =>
    obtain ⟨hc1, hck⟩ := hc (k + 1) (by omega) le_rfl
    rw [show nonsymmTrotter Q₂ r c (k + 1) = nonsymmTrotterStep 𝕜 (c (k + 1))
        (nonsymmTrotter Q₂ r c k) by rw [show k + 1 = (k - 2) + 3 by omega,
        nonsymmTrotter_add_three, show k - 2 + 2 = k by omega]]
    exact nonsymmTrotterStep_isBigO 𝕜 (by omega) a (analyticAt_nonsymmTrotter_zero 𝕜 hQ₂_an r c k)
      (isBigO_real_of_field (ih fun j hj1 hj2 ↦ hc j hj1 (by omega))) hc1 hck
/-- Real specialization of Theorem 4.3. -/
theorem nonsymmTrotter_isBigO_real {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → A) {Q₂ : 𝕜 → A}
    (hQ₂_an : AnalyticAt 𝕜 Q₂ 0) (hO₂ : (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - Q₂ (t : 𝕜))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜)
    (hc : ∀ k, 3 ≤ k → k ≤ n → (∑ j, c k j = 1 ∧ ∑ j, c k j ^ k = 0)) :
    (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - nonsymmTrotter Q₂ r c n (t : 𝕜)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (n + 1) :=
  isBigO_real_of_field (nonsymmTrotter_isBigO 𝕜 hn a hQ₂_an hO₂ r c hc)
/-- Specialization of Theorem 4.3 to base `Q₂ = trotterJ2 𝕜 a`. -/
theorem nonsymmTrotter_trotterJ2_isBigO {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → A) (r : ℕ → ℕ)
    (c : ∀ k, Fin (r k) → 𝕜) (hc : ∀ k, 3 ≤ k → k ≤ n → (∑ j, c k j = 1 ∧ ∑ j, c k j ^ k = 0)) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - nonsymmTrotter (trotterJ2 𝕜 a) r c n z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ (n + 1) :=
  nonsymmTrotter_isBigO 𝕜 hn a (analyticAt_trotterJ2 𝕜 a 0)
    (isBigO_real_of_field (trotterTarget_sub_trotterJ2_isBigO_field 𝕜 a)) r c hc
/-- Specialization of Theorem 4.3 to base `Q₂ = trotterS2 𝕜 a`. -/
theorem nonsymmTrotter_trotterS2_isBigO {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → A) (r : ℕ → ℕ)
    (c : ∀ k, Fin (r k) → 𝕜) (hc : ∀ k, 3 ≤ k → k ≤ n → (∑ j, c k j = 1 ∧ ∑ j, c k j ^ k = 0)) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - nonsymmTrotter (trotterS2 𝕜 a) r c n z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ (n + 1) :=
  nonsymmTrotter_isBigO 𝕜 hn a (analyticAt_trotterS2 𝕜 a 0)
    (isBigO_real_of_field (trotterTarget_sub_trotterS2_isBigO_field 𝕜 a)) r c hc
/-- Specialization of Theorem 4.3 to base `Q₂ = trotterQS2 𝕜 a` for odd `2 * p + 1` factors. -/
theorem nonsymmTrotter_trotterQS2_isBigO {p n : ℕ} (hn : 2 ≤ n) (a : Fin (2 * p + 1) → A)
    (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜)
    (hc : ∀ k, 3 ≤ k → k ≤ n → (∑ j, c k j = 1 ∧ ∑ j, c k j ^ k = 0)) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - nonsymmTrotter (trotterQS2 𝕜 a) r c n z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ (n + 1) :=
  nonsymmTrotter_isBigO 𝕜 hn a (analyticAt_trotterQS2 𝕜 a 0)
    (isBigO_real_of_field (trotterTarget_sub_trotterQS2_isBigO_field 𝕜 a)) r c hc
end

/-- The Suzuki equations `\sum c_j = 1` and `\sum c_j^n = 0` force `2 ≤ r`. -/
theorem two_le_of_suzuki_eq {R : Type*} [CommRing R] [Nontrivial R] {r n : ℕ} {c : Fin r → R}
    (hc1 : ∑ j, c j = 1) (hcn : ∑ j, c j ^ n = 0) : 2 ≤ r := by
  by_contra hlt; rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp_all
/-- For even `n > 0`, the Suzuki equations have no real solution for any `r`. -/
theorem not_exists_real_suzuki_even {r n : ℕ} (_hn : 0 < n) (heven : Even n) (c : Fin r → ℝ) :
    ¬ (∑ j, c j = 1 ∧ ∑ j, c j ^ n = 0) := by
  rintro ⟨hc1, hcn⟩; obtain ⟨k, rfl⟩ := heven
  have hnn (j : Fin r) : 0 ≤ c j ^ (k + k) := by rw [← two_mul, pow_mul']; exact sq_nonneg _
  have hz := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hcn
  simp [fun j ↦ by_contra fun hne ↦ pow_ne_zero _ hne (hz j (mem_univ j))] at hc1
/-- For `n ≥ 1`, any real solution to the Suzuki equations forces `3 ≤ r`. -/
theorem three_le_of_real_suzuki_eq {r n : ℕ} (hn : 1 ≤ n) {c : Fin r → ℝ}
    (hc1 : ∑ j, c j = 1) (hcn : ∑ j, c j ^ n = 0) : 3 ≤ r := by
  have hr2 := two_le_of_suzuki_eq hc1 hcn; by_contra hlt; obtain rfl : r = 2 := by omega
  rcases Nat.even_or_odd n with heven | hodd
  · exact not_exists_real_suzuki_even hn heven c ⟨hc1, hcn⟩
  · rw [Fin.sum_univ_two] at hc1 hcn; linarith [hodd.strictMono_pow.injective
      (by rw [hodd.neg_pow]; linarith : c 0 ^ n = (-c 1) ^ n)]

/-- Suzuki's real parameter `p_n = (2 - 2^(1/n))⁻¹` (`[Suzuki 1990, Eq. (16)]`). -/
@[expose] def suzukiRealParam (n : ℕ) : ℝ := (2 - (2 : ℝ) ^ ((n : ℝ)⁻¹))⁻¹
/-- Definitional formula for `suzukiRealParam`. -/
theorem suzukiRealParam_def (n : ℕ) : suzukiRealParam n = (2 - (2 : ℝ) ^ ((n : ℝ)⁻¹))⁻¹ := rfl
/-- For `n ≥ 2`, `1 < suzukiRealParam n`. -/
theorem one_lt_suzukiRealParam {n : ℕ} (hn : 2 ≤ n) : 1 < suzukiRealParam n := by
  have h1 : 1 < (2 : ℝ) ^ ((n : ℝ)⁻¹) := Real.one_lt_rpow (by norm_num) (by positivity)
  have h2 : (2 : ℝ) ^ ((n : ℝ)⁻¹) < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n))
  exact one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩
/-- Suzuki's 3-factor real coefficient triple `![p_n, 1 - 2 p_n, p_n]`. -/
@[expose] def suzukiRealCoeff (n : ℕ) : Fin 3 → ℝ :=
  ![suzukiRealParam n, 1 - 2 * suzukiRealParam n, suzukiRealParam n]
/-- Definitional formula for `suzukiRealCoeff`. -/
theorem suzukiRealCoeff_def (n : ℕ) :
    suzukiRealCoeff n = ![suzukiRealParam n, 1 - 2 * suzukiRealParam n, suzukiRealParam n] := rfl
/-- The entries of `suzukiRealCoeff n` always sum to `1`. -/
theorem suzukiRealCoeff_sum_eq_one (n : ℕ) : ∑ j, suzukiRealCoeff n j = 1 := by
  simp only [suzukiRealCoeff, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring
/-- For odd `n ≥ 2`, `suzukiRealCoeff n` solves `\sum c_j^n = 0`. -/
theorem suzukiRealCoeff_pow_sum_eq_zero {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    ∑ j, suzukiRealCoeff n j ^ n = 0 := by
  let α : ℝ := (2 : ℝ) ^ ((n : ℝ)⁻¹); let p : ℝ := suzukiRealParam n
  have hαn : α ^ n = 2 := by dsimp only [α]; rw [← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have hmid : 1 - 2 * p = -(α * p) := by
    have h2α : 2 - α ≠ 0 := by simpa only [p, suzukiRealParam, α, ne_eq, inv_eq_zero] using
      (zero_lt_one.trans (one_lt_suzukiRealParam hn)).ne'
    dsimp only [p, suzukiRealParam, α] at h2α ⊢; field_simp [h2α]; ring
  simp only [suzukiRealCoeff, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; change p ^ n + (1 - 2 * p) ^ n + p ^ n = 0
  rw [hmid, hodd.neg_pow, mul_pow, hαn]; ring

end NonSymmHigherOrder

/-! ### 4. Symmetric Higher-Order Formula (Theorem 4.4 and Remark 4.5) -/

section SymmHigherOrder

/-- Right-nested quadratic Cauchy product of coefficient sequences `u : Fin l → ℕ → J`. -/
@[expose] def quadChainFoldCoeff (𝕜 : Type*) {J : Type*} [CommRing 𝕜]
    [NonAssocRing J] [Module 𝕜 J] : {l : ℕ} → (Fin l → ℕ → J) → ℕ → J
  | 0, _, n => if n = 0 then 1 else 0
  | 1, u, n => u 0 n
  | k + 2, u, n => quadOpCoeff 𝕜 (u (Fin.last (k + 1)))
      (quadChainFoldCoeff 𝕜 (fun i : Fin (k + 1) ↦ u i.castSucc)) n
@[simp] theorem quadChainFoldCoeff_zero (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocRing J]
    [Module 𝕜 J] (u : Fin 0 → ℕ → J) (n : ℕ) :
    quadChainFoldCoeff 𝕜 u n = if n = 0 then 1 else 0 := rfl
@[simp] theorem quadChainFoldCoeff_one (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocRing J]
    [Module 𝕜 J] (u : Fin 1 → ℕ → J) (n : ℕ) : quadChainFoldCoeff 𝕜 u n = u 0 n := rfl
/-- Step equation for `quadChainFoldCoeff` on `k + 2` sequences. -/
theorem quadChainFoldCoeff_add_two (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocRing J]
    [Module 𝕜 J] {k : ℕ} (u : Fin (k + 2) → ℕ → J) (n : ℕ) :
    quadChainFoldCoeff 𝕜 u n = quadOpCoeff 𝕜 (u (Fin.last (k + 1)))
      (quadChainFoldCoeff 𝕜 (fun i : Fin (k + 1) ↦ u i.castSucc)) n := rfl

private lemma quadOpCoeff_eq_of_le (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocRing J]
    [Module 𝕜 J] {u u' v v' : ℕ → J} {n : ℕ} (hu : ∀ k ≤ n, u k = u' k)
    (hv : ∀ k ≤ n, v k = v' k) : quadOpCoeff 𝕜 u v n = quadOpCoeff 𝕜 u' v' n := by
  rw [quadOpCoeff_def, quadOpCoeff_def, cauchyMulCoeff_eq_of_le hu fun k hk ↦
      cauchyMulCoeff_eq_of_le (fun i hi ↦ hu i (hi.trans hk)) fun i hi ↦ hv i (hi.trans hk),
    cauchyMulCoeff_eq_of_le (fun k hk ↦ cauchyMulCoeff_eq_of_le (fun i hi ↦ hu i (hi.trans hk))
      fun i hi ↦ hu i (hi.trans hk)) hv]
private lemma quadOpCoeff_sub_eq (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocRing J]
    [Module 𝕜 J] {u u' v v' : ℕ → J} {n : ℕ} (hn : 1 ≤ n) (hu0 : u 0 = 1) (hu0' : u' 0 = 1)
    (hv0 : v 0 = 1) (hv0' : v' 0 = 1) (hu : ∀ k < n, u k = u' k) (hv : ∀ k < n, v k = v' k) :
    quadOpCoeff 𝕜 u v n - quadOpCoeff 𝕜 u' v' n = (2 : 𝕜) • (u n - u' n) + (v n - v' n) := by
  have hlt (a a' b b' : ℕ → J) (ha : ∀ k < n, a k = a' k) (hb : ∀ k < n, b k = b' k) :
      ∀ k < n, cauchyMulCoeff a b k = cauchyMulCoeff a' b' k := fun k hk ↦
    cauchyMulCoeff_eq_of_le (fun i hi ↦ ha i (hi.trans_lt hk)) fun i hi ↦ hb i (hi.trans_lt hk)
  rw [quadOpCoeff_def, quadOpCoeff_def, sub_sub_sub_comm, ← smul_sub,
    cauchyMulCoeff_sub_eq hn hu0 hu0' (by simp [cauchyMulCoeff_zero, hu0, hv0])
      (by simp [cauchyMulCoeff_zero, hu0', hv0']) hu (hlt u u' v v' hu hv),
    cauchyMulCoeff_sub_eq hn hu0 hu0' hv0 hv0' hu hv,
    cauchyMulCoeff_sub_eq hn (by simp [cauchyMulCoeff_zero, hu0])
      (by simp [cauchyMulCoeff_zero, hu0']) hv0 hv0' (hlt u u' u u' hu hu) hv,
    cauchyMulCoeff_sub_eq hn hu0 hu0' hu0 hu0' hu hu]; simp only [two_smul]; abel
private lemma quadChainFoldCoeff_at_zero (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocRing J]
    [Module 𝕜 J] {l : ℕ} {u : Fin l → ℕ → J} (hu0 : ∀ j, u j 0 = 1) :
    quadChainFoldCoeff 𝕜 u 0 = 1 := by
  induction l with | zero => simp | succ k ih => cases k with | zero => simp [hu0 0] | succ _ =>
    rw [quadChainFoldCoeff_add_two]; simp [quadOpCoeff_def, cauchyMulCoeff_zero, hu0,
      ih fun i ↦ hu0 i.castSucc, two_smul]
private lemma quadChainFoldCoeff_eq_of_le (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocRing J]
    [Module 𝕜 J] {l : ℕ} {u u' : Fin l → ℕ → J} {n : ℕ} (h : ∀ j, ∀ k ≤ n, u j k = u' j k) :
    ∀ k ≤ n, quadChainFoldCoeff 𝕜 u k = quadChainFoldCoeff 𝕜 u' k := by
  induction l with
  | zero => intro _ _; rfl
  | succ m ih =>
    cases m with
    | zero => exact h 0
    | succ p =>
      intro k hk; rw [quadChainFoldCoeff_add_two, quadChainFoldCoeff_add_two]
      exact quadOpCoeff_eq_of_le 𝕜 (fun i hi ↦ h (Fin.last (p + 1)) i (hi.trans hk))
        fun i hi ↦ ih (fun j l hl ↦ h j.castSucc l hl) i (hi.trans hk)
private lemma quadChainFoldCoeff_sub_eq (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocRing J]
    [Module 𝕜 J] {l n : ℕ} (hl : 0 < l) (hn : 1 ≤ n) {u u' : Fin l → ℕ → J}
    (hu0 : ∀ j, u j 0 = 1) (hu0' : ∀ j, u' j 0 = 1) (hlt : ∀ j, ∀ k < n, u j k = u' j k) :
    quadChainFoldCoeff 𝕜 u n - quadChainFoldCoeff 𝕜 u' n =
      (2 : 𝕜) • (∑ j : Fin l, (u j n - u' j n)) - (u ⟨0, hl⟩ n - u' ⟨0, hl⟩ n) := by
  induction l with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [two_smul]
    | succ p =>
      rw [quadChainFoldCoeff_add_two, quadChainFoldCoeff_add_two, quadOpCoeff_sub_eq 𝕜 hn (hu0 _)
          (hu0' _) (quadChainFoldCoeff_at_zero 𝕜 fun i ↦ hu0 i.castSucc)
          (quadChainFoldCoeff_at_zero 𝕜 fun i ↦ hu0' i.castSucc) (hlt _)
          (fun k hk ↦ quadChainFoldCoeff_eq_of_le 𝕜 (fun i l hl ↦ hlt i.castSucc l
            (hl.trans_lt hk)) k le_rfl), ih (Nat.succ_pos p) (fun i ↦ hu0 i.castSucc)
          (fun i ↦ hu0' i.castSucc) (fun i ↦ hlt i.castSucc)]
      nth_rw 2 [Fin.sum_univ_castSucc]
      rw [smul_add, show (⟨0, hl⟩ : Fin (p + 2)) = Fin.castSucc ⟨0, Nat.succ_pos p⟩ from rfl]
      abel

section
variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- 1D formal power series at `0` of `symmTrotterStep 𝕜 d Q`. -/
theorem hasFPowerSeriesAt_symmTrotterStep {l : ℕ} (d : Fin l → 𝕜) {Q : 𝕜 → A} {q : ℕ → A}
    (hQ : HasFPowerSeriesAt Q (oneDimSeries 𝕜 q) 0) :
    HasFPowerSeriesAt (symmTrotterStep 𝕜 d Q)
      (oneDimSeries 𝕜 (quadChainFoldCoeff 𝕜 fun j n ↦ d j ^ n • q n)) 0 := by
  induction l with
  | zero => exact (hasFPowerSeriesAt_oneDimSeries_const_one 𝕜).congr <|
      Eventually.of_forall fun _ ↦ by rw [symmTrotterStep_def, quadChainFold_zero]
  | succ k ih =>
    cases k with
    | zero => exact (hasFPowerSeriesAt_oneDimSeries_comp_mul hQ (d 0)).congr <|
        Eventually.of_forall fun _ ↦ by rw [symmTrotterStep_def, quadChainFold_one]
    | succ p =>
      exact (hasFPowerSeriesAt_oneDimSeries_quadOp
          (hasFPowerSeriesAt_oneDimSeries_comp_mul hQ (d (Fin.last (p + 1))))
          (ih fun i ↦ d i.castSucc)).congr <|
        Eventually.of_forall fun _ ↦ by simp only [symmTrotterStep_def, quadChainFold_add_two]
/-- Reduction of `quadChainFold` of single-generator exponentials. -/
theorem quadChainFold_exp_smul {l : ℕ} (hl : 0 < l) (d : Fin l → 𝕜) (B : A) (z : 𝕜) :
    quadChainFold 𝕜 (fun j ↦ JordanBanach.exp 𝕜 ((d j * z) • B)) =
      JordanBanach.exp 𝕜 (((2 * ∑ j, d j - d ⟨0, hl⟩) * z) • B) := by
  induction l with | zero => omega | succ k ih => cases k with
    | zero => rw [quadChainFold_one, Fin.sum_univ_one, show (⟨0, hl⟩ : Fin 1) = 0 from rfl]
              congr 2; ring
    | succ p =>
      rw [quadChainFold_add_two, ih (Nat.succ_pos p) fun i ↦ d i.castSucc,
        CommJordan.quadOp_apply, ← JordanBanach.exp_smul_add, ← JordanBanach.exp_smul_add,
        ← JordanBanach.exp_smul_add, ← JordanBanach.exp_smul_add, add_assoc, two_smul,
        add_sub_cancel_right]
      congr 2; rw [Fin.sum_univ_castSucc d, show (⟨0, hl⟩ : Fin (p + 2)) = 0 from rfl]
      change d (Fin.last (p + 1)) * z + (d (Fin.last (p + 1)) * z +
        (2 * ∑ i : Fin (p + 1), d i.castSucc - d 0) * z) = _; ring
/-- Single recursive step of Theorem 4.4. -/
theorem symmTrotterStep_isBigO {m l n : ℕ} (hl : 0 < l) (hn : 1 ≤ n) (a : Fin m → A)
    {Q : 𝕜 → A} (hQ_an : AnalyticAt 𝕜 Q 0)
    (hO : (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - Q (t : 𝕜)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ n)
    {d : Fin l → 𝕜} (hd1 : 2 * ∑ j, d j - d ⟨0, hl⟩ = 1)
    (hdn : 2 * ∑ j, d j ^ n - d ⟨0, hl⟩ ^ n = 0) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - symmTrotterStep 𝕜 d Q z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ (n + 1) := by
  obtain ⟨q, hq⟩ := analyticAt_exists_oneDimSeries hQ_an
  let e : ℕ → A := trotterTargetCoeff 𝕜 a
  have he := (hasEntireCoeffSeries_trotterTarget 𝕜 a).hasFPowerSeriesAt
  have hlt : ∀ k < n, q k = e k := fun k hk ↦ (coeff_eq_of_sub_isBigO_real he hq hO k hk).symm
  have he0 : e 0 = 1 := by simp [e, trotterTargetCoeff_def]
  have hsub : quadChainFoldCoeff 𝕜 (fun j k ↦ d j ^ k • q k) n =
      quadChainFoldCoeff 𝕜 (fun j k ↦ d j ^ k • e k) n := sub_eq_zero.mp <| by
    rw [quadChainFoldCoeff_sub_eq 𝕜 hl hn (fun _ ↦ by simp [hlt 0 hn, he0])
      (fun _ ↦ by simp [he0]) fun _ k hk ↦ by rw [hlt k hk]]
    simp only [← smul_sub, ← sum_smul, smul_smul, ← sub_smul, hdn, zero_smul]
  refine isBigO_sub_of_hasFPowerSeriesAt_eq ((hasFPowerSeriesAt_symmTrotterStep 𝕜 d he).congr
      (Eventually.of_forall fun z ↦ by simp_rw [symmTrotterStep_def, trotterTarget_def,
        quadChainFold_exp_smul 𝕜 hl d (∑ k, a k) z, hd1, one_mul]))
    (hasFPowerSeriesAt_symmTrotterStep 𝕜 d hq) fun k hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun h ↦ (quadChainFoldCoeff_eq_of_le 𝕜 (fun _ l hl ↦ by rw [hlt l (hl.trans_lt h)]) k
        le_rfl).symm) fun h' ↦ h' ▸ hsub.symm
/-- Local analyticity at `0` of `symmTrotter 𝕜 Q₂ l d n` when `Q₂` is analytic at `0`. -/
theorem analyticAt_symmTrotter_zero {Q₂ : 𝕜 → A} (hQ₂ : AnalyticAt 𝕜 Q₂ 0)
    (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜) (n : ℕ) :
    AnalyticAt 𝕜 (symmTrotter 𝕜 Q₂ l d n) 0 := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | _ | k <;> try exact hQ₂
    rw [symmTrotter_add_three]
    exact analyticAt_symmTrotterStep 𝕜 (d (k + 3)) fun _ ↦ by rw [mul_zero]; exact ih _ (by omega)
/-- Theorem 4.4. -/
theorem symmTrotter_isBigO {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → A) {Q₂ : 𝕜 → A}
    (hQ₂_an : AnalyticAt 𝕜 Q₂ 0) (hO₂ : (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - Q₂ (t : 𝕜))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜)
    (hd : ∀ k, 3 ≤ k → k ≤ n → ∃ hk : 0 < l k, 2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧
      2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - symmTrotter 𝕜 Q₂ l d n z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨q₂, hq₂⟩ := analyticAt_exists_oneDimSeries hQ₂_an
    have he := (hasEntireCoeffSeries_trotterTarget 𝕜 a).hasFPowerSeriesAt; rw [symmTrotter_two]
    exact isBigO_sub_of_hasFPowerSeriesAt_eq he hq₂ (coeff_eq_of_sub_isBigO_real he hq₂ hO₂)
  | succ k hk ih =>
    obtain ⟨hk_pos, hd1, hdn⟩ := hd (k + 1) (by omega) le_rfl
    rw [show symmTrotter 𝕜 Q₂ l d (k + 1) = symmTrotterStep 𝕜 (d (k + 1))
        (symmTrotter 𝕜 Q₂ l d k) by rw [show k + 1 = (k - 2) + 3 by omega,
        symmTrotter_add_three, show k - 2 + 2 = k by omega]]
    exact symmTrotterStep_isBigO 𝕜 hk_pos (by omega) a (analyticAt_symmTrotter_zero 𝕜 hQ₂_an l d
      k) (isBigO_real_of_field (ih fun j hj1 hj2 ↦ hd j hj1 (by omega))) hd1 hdn
/-- Real specialization of Theorem 4.4. -/
theorem symmTrotter_isBigO_real {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → A) {Q₂ : 𝕜 → A}
    (hQ₂_an : AnalyticAt 𝕜 Q₂ 0) (hO₂ : (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - Q₂ (t : 𝕜))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜)
    (hd : ∀ k, 3 ≤ k → k ≤ n → ∃ hk : 0 < l k, 2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧
      2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - symmTrotter 𝕜 Q₂ l d n (t : 𝕜)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (n + 1) :=
  isBigO_real_of_field (symmTrotter_isBigO 𝕜 hn a hQ₂_an hO₂ l d hd)
/-- Specialization of Theorem 4.4 to `Q₂ = trotterS2 𝕜 a`. -/
theorem symmTrotter_trotterS2_isBigO {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → A) (l : ℕ → ℕ)
    (d : ∀ k, Fin (l k) → 𝕜) (hd : ∀ k, 3 ≤ k → k ≤ n → ∃ hk : 0 < l k,
      2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧ 2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - symmTrotter 𝕜 (trotterS2 𝕜 a) l d n z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ (n + 1) :=
  symmTrotter_isBigO 𝕜 hn a (analyticAt_trotterS2 𝕜 a 0)
    (isBigO_real_of_field (trotterTarget_sub_trotterS2_isBigO_field 𝕜 a)) l d hd
/-- Remark 4.5(2): specialization of Theorem 4.4 to `Q₂ = trotterJ2 𝕜 a`. -/
theorem symmTrotter_trotterJ2_isBigO {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → A) (l : ℕ → ℕ)
    (d : ∀ k, Fin (l k) → 𝕜) (hd : ∀ k, 3 ≤ k → k ≤ n → ∃ hk : 0 < l k,
      2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧ 2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - symmTrotter 𝕜 (trotterJ2 𝕜 a) l d n z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ (n + 1) :=
  symmTrotter_isBigO 𝕜 hn a (analyticAt_trotterJ2 𝕜 a 0)
    (isBigO_real_of_field (trotterTarget_sub_trotterJ2_isBigO_field 𝕜 a)) l d hd
/-- Remark 4.5(2): specialization of Theorem 4.4 to `Q₂ = trotterQS2 𝕜 a`. -/
theorem symmTrotter_trotterQS2_isBigO {p n : ℕ} (hn : 2 ≤ n) (a : Fin (2 * p + 1) → A)
    (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜) (hd : ∀ k, 3 ≤ k → k ≤ n → ∃ hk : 0 < l k,
      2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧ 2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - symmTrotter 𝕜 (trotterQS2 𝕜 a) l d n z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ (n + 1) :=
  symmTrotter_isBigO 𝕜 hn a (analyticAt_trotterQS2 𝕜 a 0)
    (isBigO_real_of_field (trotterTarget_sub_trotterQS2_isBigO_field 𝕜 a)) l d hd
/-- Remark 4.5(1): `symmTrotter 𝕜 (trotterS2 𝕜 a) l d n`
is Jordan-invertible with Jordan inverse at `-t`. -/
theorem isJordanInverse_symmTrotter_trotterS2_neg {m : ℕ} (a : Fin m → A)
    (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜) (n : ℕ) (t : 𝕜) :
    CommJordan.IsJordanInverse 𝕜 (symmTrotter 𝕜 (trotterS2 𝕜 a) l d n t)
      (symmTrotter 𝕜 (trotterS2 𝕜 a) l d n (-t)) := by
  let _inv2 : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  exact isJordanInverse_symmTrotter_neg 𝕜 (isJordanInverse_trotterS2_neg 𝕜 a) l d n t
end

/-- The symmetric Suzuki equations force `2 ≤ l` in any nontrivial commutative ring. -/
theorem two_le_of_symm_suzuki_eq {R : Type*} [CommRing R] [Nontrivial R] {l n : ℕ} (hl : 0 < l)
    {d : Fin l → R} (hd1 : 2 * ∑ j, d j - d ⟨0, hl⟩ = 1)
    (hdn : 2 * ∑ j, d j ^ n - d ⟨0, hl⟩ ^ n = 0) : 2 ≤ l := by
  by_contra hlt; obtain rfl : l = 1 := by omega
  simp only [show (⟨0, hl⟩ : Fin 1) = 0 from rfl, Fin.sum_univ_one, two_mul,
    add_sub_cancel_right] at hd1 hdn; rw [hd1, one_pow] at hdn; exact one_ne_zero hdn
/-- For even `n > 0`, the symmetric Suzuki equations have no real solution. -/
theorem not_exists_real_symm_suzuki_even {l n : ℕ} (_hn : 0 < n) (heven : Even n) (hl : 0 < l)
    (d : Fin l → ℝ) :
    ¬ (2 * ∑ j, d j - d ⟨0, hl⟩ = 1 ∧ 2 * ∑ j, d j ^ n - d ⟨0, hl⟩ ^ n = 0) := by
  rintro ⟨hd1, hdn⟩; obtain ⟨k, rfl⟩ := heven
  have hnn (j : Fin l) : 0 ≤ d j ^ (k + k) := by rw [← two_mul, pow_mul']; exact sq_nonneg _
  have hz := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp
    (by linarith [single_le_sum (fun j _ ↦ hnn j) (mem_univ ⟨0, hl⟩), hnn ⟨0, hl⟩])
  simp [fun j ↦ by_contra fun hne ↦ pow_ne_zero _ hne (hz j (mem_univ j))] at hd1
/-- Suzuki's symmetric real pair `![1 - 2 * p_n, p_n]` (`(1 - 2 p_n) + 2 p_n = 1`). -/
@[expose] def suzukiSymmRealCoeff (n : ℕ) : Fin 2 → ℝ :=
  ![1 - 2 * suzukiRealParam n, suzukiRealParam n]
/-- Definitional formula for `suzukiSymmRealCoeff`. -/
theorem suzukiSymmRealCoeff_def (n : ℕ) :
    suzukiSymmRealCoeff n = ![1 - 2 * suzukiRealParam n, suzukiRealParam n] := rfl
/-- The symmetric Suzuki weights of `suzukiSymmRealCoeff n` sum to `1`. -/
theorem suzukiSymmRealCoeff_sum_eq_one (n : ℕ) :
    2 * ∑ j, suzukiSymmRealCoeff n j - suzukiSymmRealCoeff n 0 = 1 := by
  simp only [suzukiSymmRealCoeff, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring
/-- For odd `n ≥ 2`, `suzukiSymmRealCoeff n` satisfies the degree-`n` symmetric cancellation. -/
theorem suzukiSymmRealCoeff_pow_sum_eq_zero {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    2 * ∑ j, suzukiSymmRealCoeff n j ^ n - suzukiSymmRealCoeff n 0 ^ n = 0 := by
  have h := suzukiRealCoeff_pow_sum_eq_zero hn hodd
  simp only [suzukiRealCoeff, Fin.sum_univ_three, suzukiSymmRealCoeff, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢; linarith
/-- Cubic equation `6 p₃^3 - 12 p₃^2 + 6 p₃ - 1 = 0` satisfied by `suzukiRealParam 3`. -/
theorem suzukiRealParam_three_poly :
    6 * suzukiRealParam 3 ^ 3 - 12 * suzukiRealParam 3 ^ 2 + 6 * suzukiRealParam 3 - 1 = 0 := by
  have h := suzukiSymmRealCoeff_pow_sum_eq_zero (n := 3) (by omega) ⟨1, rfl⟩
  simp only [suzukiSymmRealCoeff, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h; linarith

end SymmHigherOrder

/-! ### 4B. Time-Reversal Parity Boost and Theorem 4.6 Counterexample -/

section SymmetryBoost
section
variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- Parity boost (true core of Theorem 4.6 `\label{thm:Trotter:higher:symmetry:JordanBanach}`). -/
theorem isBigO_odd_of_isJordanInverse_neg {m l : ℕ} (hl : 1 ≤ l) (a : Fin m → A)
    {Q : 𝕜 → A} (hQ_an : AnalyticAt 𝕜 Q 0)
    (hinv : ∀ t : 𝕜, CommJordan.IsJordanInverse 𝕜 (Q t) (Q (-t)))
    (hO : (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - Q (t : 𝕜)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (2 * l)) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - Q z) =O[𝓝 (0 : 𝕜)] fun z : 𝕜 ↦ z ^ (2 * l + 1) := by
  obtain ⟨q, hq⟩ := analyticAt_exists_oneDimSeries hQ_an
  let e : ℕ → A := trotterTargetCoeff 𝕜 a
  have he := (hasEntireCoeffSeries_trotterTarget 𝕜 a).hasFPowerSeriesAt
  have he0 : e 0 = 1 := by simp [e, trotterTargetCoeff_def]
  have hlt : ∀ k < 2 * l, q k = e k := fun k hk ↦ (coeff_eq_of_sub_isBigO_real he hq hO k hk).symm
  let _inv2 : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  have hpt : (fun z ↦ trotterTarget 𝕜 a z * trotterTarget 𝕜 a (-z)) = fun z ↦ Q z * Q (-z) :=
    funext fun z ↦ by rw [trotterTarget_def, trotterTarget_def, neg_smul,
      (JordanBanach.isJordanInverse_exp_neg 𝕜 (z • ∑ k, a k)).mul_eq_one, (hinv z).mul_eq_one]
  have hneg {f : 𝕜 → A} {c : ℕ → A} (hf : HasFPowerSeriesAt f (oneDimSeries 𝕜 c) 0) :=
    by simpa only [neg_one_mul] using hasFPowerSeriesAt_oneDimSeries_comp_mul hf (-1)
  have hsub := cauchyMulCoeff_sub_eq (u := q) (u' := e) (v := fun n ↦ (-1 : 𝕜) ^ n • q n)
    (v' := fun n ↦ (-1 : 𝕜) ^ n • e n) (by omega : 1 ≤ 2 * l) ((hlt 0 (by omega)).trans he0)
    he0 (by simp [hlt 0 (by omega), he0]) (by simp [he0]) hlt fun k hk ↦ by rw [hlt k hk]
  rw [← coeff_eq_of_fn_eq hpt (hasFPowerSeriesAt_oneDimSeries_mul he (hneg he))
    (hasFPowerSeriesAt_oneDimSeries_mul hq (hneg hq)) (2 * l), sub_self, pow_mul, neg_one_sq,
    one_pow, one_smul, one_smul, ← two_smul 𝕜] at hsub
  have h2l : q (2 * l) = e (2 * l) := sub_eq_zero.mp <| (smul_eq_zero.mp <| by
    simpa only [smul_zero] using hsub.symm).resolve_left (by norm_num)
  exact isBigO_sub_of_hasFPowerSeriesAt_eq he hq fun k hk ↦
    (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (fun h ↦ (hlt k h).symm) fun e' ↦ e' ▸ h2l.symm
/-- Parity boost for `symmTrotter 𝕜 Q₂ s d (2 * l - 1)` (`1 ≤ l`). -/
theorem symmTrotter_odd_isBigO {m l : ℕ} (hl : 1 ≤ l) (a : Fin m → A)
    {Q₂ : 𝕜 → A} (hQ₂_an : AnalyticAt 𝕜 Q₂ 0)
    (hinv₂ : ∀ t : 𝕜, CommJordan.IsJordanInverse 𝕜 (Q₂ t) (Q₂ (-t)))
    (hO₂ : (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - Q₂ (t : 𝕜)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3)
    (s : ℕ → ℕ) (d : ∀ k, Fin (s k) → 𝕜) (hd : ∀ k, 3 ≤ k → k ≤ 2 * l - 1 → ∃ hk : 0 < s k,
      2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧ 2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - symmTrotter 𝕜 Q₂ s d (2 * l - 1) z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ (2 * l + 1) := by
  let _inv2 : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  refine isBigO_odd_of_isJordanInverse_neg 𝕜 hl a (analyticAt_symmTrotter_zero 𝕜 hQ₂_an s d _)
    (isJordanInverse_symmTrotter_neg 𝕜 hinv₂ s d _) ?_
  rcases eq_or_lt_of_le hl with rfl | hl2
  · rw [show 2 * 1 - 1 = 1 by rfl, symmTrotter_one, show 2 * 1 = 2 by rfl]
    exact hO₂.trans <| Asymptotics.isBigO_iff.mpr ⟨1, Eventually.mono
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun t ht ↦ by
        simpa [Real.norm_eq_abs, pow_succ] using mul_le_of_le_one_right (sq_nonneg t)
          (by simpa [Real.norm_eq_abs] using (mem_ball_zero_iff.mp ht).le)⟩
  · simpa only [show (2 * l - 1) + 1 = 2 * l by omega] using
      symmTrotter_isBigO_real 𝕜 (by omega) a hQ₂_an hO₂ s d hd
/-- Real specialization of `symmTrotter_odd_isBigO`. -/
theorem symmTrotter_odd_isBigO_real {m l : ℕ} (hl : 1 ≤ l) (a : Fin m → A)
    {Q₂ : 𝕜 → A} (hQ₂_an : AnalyticAt 𝕜 Q₂ 0)
    (hinv₂ : ∀ t : 𝕜, CommJordan.IsJordanInverse 𝕜 (Q₂ t) (Q₂ (-t)))
    (hO₂ : (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - Q₂ (t : 𝕜)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3)
    (s : ℕ → ℕ) (d : ∀ k, Fin (s k) → 𝕜) (hd : ∀ k, 3 ≤ k → k ≤ 2 * l - 1 → ∃ hk : 0 < s k,
      2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧ 2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun t : ℝ ↦ trotterTarget 𝕜 a (t : 𝕜) - symmTrotter 𝕜 Q₂ s d (2 * l - 1) (t : 𝕜))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (2 * l + 1) :=
  isBigO_real_of_field (symmTrotter_odd_isBigO 𝕜 hl a hQ₂_an hinv₂ hO₂ s d hd)
/-- Specialization of `symmTrotter_odd_isBigO` to `Q₂ = trotterS2 𝕜 a`. -/
theorem symmTrotter_trotterS2_odd_isBigO {m l : ℕ} (hl : 1 ≤ l) (a : Fin m → A)
    (s : ℕ → ℕ) (d : ∀ k, Fin (s k) → 𝕜) (hd : ∀ k, 3 ≤ k → k ≤ 2 * l - 1 → ∃ hk : 0 < s k,
      2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧ 2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun z : 𝕜 ↦ trotterTarget 𝕜 a z - symmTrotter 𝕜 (trotterS2 𝕜 a) s d (2 * l - 1) z)
      =O[𝓝 (0 : 𝕜)] fun z : 𝕜 ↦ z ^ (2 * l + 1) :=
  symmTrotter_odd_isBigO 𝕜 hl a (analyticAt_trotterS2 𝕜 a 0) (isJordanInverse_trotterS2_neg 𝕜 a)
    (isBigO_real_of_field (trotterTarget_sub_trotterS2_isBigO_field 𝕜 a)) s d hd
end

private def pauliSpan {A : Type*} [NonAssocCommRing A] [Module ℂ A] (x z : A) :
    ℂ × ℂ × ℂ →ₗ[ℂ] A where
  toFun c := c.1 • (1 : A) + c.2.1 • x + c.2.2 • z
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' _ _ := by simp [smul_add, smul_smul]
private def spMul (u v : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2,
    u.1 * v.2.1 + u.2.1 * v.1, u.1 * v.2.2 + u.2.2 * v.1)
private def spCauchy (u v : ℕ → ℂ × ℂ × ℂ) (n : ℕ) : ℂ × ℂ × ℂ :=
  ∑ k ∈ range (n + 1), spMul (u k) (v (n - k))
private def spQuadOp (u v : ℕ → ℂ × ℂ × ℂ) (n : ℕ) : ℂ × ℂ × ℂ :=
  (2 : ℂ) • spCauchy u (spCauchy u v) n - spCauchy (spCauchy u u) v n
private lemma pauliSpan_mul {A : Type*} [NonAssocCommRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {x z : A} (hx : x * x = 1) (hz : z * z = 1) (hxz : x * z = 0)
    (u v : ℂ × ℂ × ℂ) : pauliSpan x z u * pauliSpan x z v = pauliSpan x z (spMul u v) := by
  simp only [pauliSpan, spMul, LinearMap.coe_mk, AddHom.coe_mk, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, hx, hz, hxz, mul_comm z x ▸ hxz, smul_zero, add_zero,
    add_smul, smul_add, smul_smul, mul_comm v.1, mul_comm v.2.1, mul_comm v.2.2]; abel
private lemma pauliSpan_quadOp {A : Type*} [NonAssocCommRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {x z : A} (hx : x * x = 1) (hz : z * z = 1) (hxz : x * z = 0)
    (u v : ℕ → ℂ × ℂ × ℂ) (n : ℕ) : quadOpCoeff ℂ (fun k ↦ pauliSpan x z (u k))
      (fun k ↦ pauliSpan x z (v k)) n = pauliSpan x z (spQuadOp u v n) := by
  have hc (a b : ℕ → ℂ × ℂ × ℂ) : cauchyMulCoeff (fun k ↦ pauliSpan x z (a k))
      (fun k ↦ pauliSpan x z (b k)) = fun k ↦ pauliSpan x z (spCauchy a b k) := funext fun k ↦
    by simp only [cauchyMulCoeff_def, spCauchy, map_sum, pauliSpan_mul hx hz hxz]
  rw [quadOpCoeff_def, spQuadOp, map_sub, map_smul, hc, hc, hc, hc]
private lemma unitalMulPow_eq_of_sq_eq_one {A : Type*} [JordanBanachAlgebra ℂ A] {w : A}
    (hw : w * w = 1) (k : ℕ) : unitalMulPow w k = if Even k then 1 else w := by
  induction k with | zero => simp | succ m ih =>
    rw [JordanBanach.unitalMulPow_add, unitalMulPow_one, ih]
    by_cases hm : Even m <;> simp [hm, Nat.even_add_one, hw]
private lemma unitalMulPow_smul_pauli {A : Type*} [JordanBanachAlgebra ℂ A] (c : ℂ) (w : A)
    (k : ℕ) : unitalMulPow (c • w) k = c ^ k • unitalMulPow w k := by
  induction k with | zero => simp | succ m ih =>
    rw [Nat.add_comm m 1, JordanBanach.unitalMulPow_add, JordanBanach.unitalMulPow_add,
      unitalMulPow_one, unitalMulPow_one, ih, smul_mul_smul_comm, pow_add, pow_one]
private def spUZ : ℕ → ℂ × ℂ × ℂ
  | 0 => (1, 0, 0) | 1 => (0, 0, 2⁻¹) | 2 => (8⁻¹, 0, 0) | 3 => (0, 0, 48⁻¹)
  | 4 => (384⁻¹, 0, 0) | 5 => (0, 0, 3840⁻¹) | _ => 0
private def spUX : ℕ → ℂ × ℂ × ℂ
  | 0 => (1, 0, 0) | 1 => (0, 1, 0) | 2 => (2⁻¹, 0, 0) | 3 => (0, 6⁻¹, 0)
  | 4 => (24⁻¹, 0, 0) | 5 => (0, 120⁻¹, 0) | _ => 0
private def spSVec : ℕ → ℂ × ℂ × ℂ
  | 0 => (1, 0, 0) | 1 => (0, 1, 1) | 2 => (1, 0, 0) | 3 => (0, 6⁻¹, 2 / 3)
  | 4 => (3⁻¹, 0, 0) | 5 => (0, 120⁻¹, 2 / 15) | _ => 0
private lemma spQuadOp_uz_ux {k : ℕ} (hk : k ≤ 5) : spQuadOp spUZ spUX k = spSVec k := by
  rw [spQuadOp]; interval_cases k <;>
    simp [spCauchy, sum_range_succ, spUZ, spUX, spSVec, spMul, Prod.ext_iff] <;> norm_num
private lemma spQuadOp_sVec_five (p : ℂ) :
    let c := spQuadOp (fun k ↦ p ^ k • spSVec k) (fun k ↦ (1 - 2 * p) ^ k • spSVec k) 5
    120 * (c.1 + c.2.2) = 40 * p ^ 4 - 160 * p ^ 3 + 200 * p ^ 2 - 80 * p + 16 := by
  simp [spQuadOp, spCauchy, sum_range_succ, spMul, spSVec]; ring
private def counterW (k : ℕ) : ℂ :=
  (((2 : ℝ) ^ (-(k : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / k : ℝ) : ℂ))
private def counterD0 (k : ℕ) : ℂ := (1 + 2 * counterW k)⁻¹
private def counterD (k : ℕ) : Fin 2 → ℂ := if k = 3 then
  fun j ↦ (suzukiSymmRealCoeff 3 j : ℂ) else ![counterD0 k, counterW k * counterD0 k]
private lemma counterW_ne {k : ℕ} (hk : 4 ≤ k) : 1 + 2 * counterW k ≠ 0 := fun h0 ↦ by
  have him : 0 < (1 + 2 * counterW k).im := by
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, add_zero, counterW, Complex.ofReal_re, Complex.ofReal_im,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    exact mul_pos (by positivity) (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
        (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < k)))))
  simp [h0] at him
private lemma counterW_pow {k : ℕ} (hk : 4 ≤ k) : counterW k ^ k = -(2⁻¹ : ℂ) := by
  have hkn : (k : ℝ) ≠ 0 := by positivity
  dsimp only [counterW]; rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), neg_mul, inv_mul_cancel₀ hkn, Real.rpow_neg_one,
    ← Complex.exp_nat_mul, show (k : ℂ) * (Complex.I * ((Real.pi / k : ℝ) : ℂ)) =
      (Real.pi : ℂ) * Complex.I by push_cast; field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast hkn],
    Complex.exp_pi_mul_I]; norm_num
private lemma counterD4_pow_five_ne : counterD 4 0 ^ 5 + 2 * counterD 4 1 ^ 5 ≠ 1 := fun h1 ↦ by
  have heq5 : 1 - counterW 4 = (1 + 2 * counterW 4) ^ 5 := by
    rw [show counterD 4 0 ^ 5 + 2 * counterD 4 1 ^ 5 = (1 - counterW 4) *
      ((1 + 2 * counterW 4) ^ 5)⁻¹ by
        simp only [counterD, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, counterD0, inv_pow, mul_pow]
        rw [pow_succ (counterW 4) 4, counterW_pow le_rfl]; ring] at h1
    exact ((mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 5 (counterW_ne le_rfl))).mp h1).trans (one_mul _)
  have hw_lt : ‖counterW 4‖ < 1 := lt_of_pow_lt_pow_left₀ 4 (by positivity) <| by
    rw [← norm_pow, counterW_pow le_rfl, norm_neg, norm_inv]; norm_num
  have h1lt : (1 : ℝ) < (2 : ℝ) ^ (-(4 : ℝ)⁻¹) * √2 :=
    lt_of_pow_lt_pow_left₀ 4 (by positivity) <| by
      rw [one_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  have h2lt : (2 : ℝ) < (1 + 2 * counterW 4).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, counterW, Complex.ofReal_re, Complex.ofReal_im, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]; norm_num [Real.cos_pi_div_four]; linarith
  have hlt2 : ‖1 + 2 * counterW 4‖ ^ 5 < 2 := by
    rw [← norm_pow, ← heq5]; exact (norm_sub_le (1 : ℂ) _).trans_lt (by rw [norm_one]; linarith)
  linarith [pow_lt_pow_left₀ (h2lt.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
    (by norm_num) (by omega : 5 ≠ 0)]

/-- Counterexample to the literal equality `\widetilde{Q}_{2l-1} = \widetilde{Q}_{2l}` in
Theorem 4.6. -/
theorem exists_symmTrotter_three_ne_four :
    ∃ (A : Type) (_ : JordanBanachAlgebra ℂ A) (m : ℕ) (a : Fin m → A)
      (s : ℕ → ℕ) (d : ∀ k, Fin (s k) → ℂ),
      (∀ k, 3 ≤ k → ∃ hk : 0 < s k,
        2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧ 2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) ∧
      symmTrotter ℂ (trotterS2 ℂ a) s d 3 ≠ symmTrotter ℂ (trotterS2 ℂ a) s d 4 := by
  let _inst1 := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℂ)
  let _inst2 := Matrix.frobeniusNormedRing (m := Fin 2) (α := ℂ)
  let _inst3 := Matrix.frobeniusNormedAlgebra (R := ℂ) (m := Fin 2) (α := ℂ)
  let _inv2 : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  let A := NormSymAlg ℂ (Matrix (Fin 2) (Fin 2) ℂ)
  let X := TauCeti.pauli ![1, 0, 0]; let Z := TauCeti.pauli ![0, 0, 1]
  let x := NormSymAlg.toNormSym ℂ X; let z := NormSymAlg.toNormSym ℂ Z
  let a : Fin 2 → A := ![x, z]
  have hd_ok : ∀ k, 3 ≤ k → ∃ hk : 0 < 2, 2 * ∑ j, counterD k j - counterD k ⟨0, hk⟩ = 1 ∧
      2 * ∑ j, counterD k j ^ k - counterD k ⟨0, hk⟩ ^ k = 0 := fun k hk ↦ ⟨by omega, by
    rcases eq_or_lt_of_le hk with rfl | hk4
    · simp only [counterD, ↓reduceIte, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl]
      exact ⟨by exact_mod_cast suzukiSymmRealCoeff_sum_eq_one 3,
        by exact_mod_cast suzukiSymmRealCoeff_pow_sum_eq_zero (n := 3) (by omega) ⟨1, rfl⟩⟩
    · have hne := counterW_ne (by omega : 4 ≤ k); have hwk := counterW_pow (by omega : 4 ≤ k)
      simp only [counterD, show k ≠ 3 by omega, ↓reduceIte, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl]
      refine ⟨by dsimp only [counterD0]; field_simp [hne]; ring, ?_⟩
      rw [show 2 * (counterD0 k ^ k + (counterW k * counterD0 k) ^ k) - counterD0 k ^ k =
        (1 + 2 * counterW k ^ k) * counterD0 k ^ k by rw [mul_pow]; ring, hwk]; norm_num⟩
  refine ⟨A, inferInstance, 2, a, fun _ ↦ 2, counterD, hd_ok, fun heq ↦ ?_⟩
  obtain ⟨q₃, hq₃⟩ := analyticAt_exists_oneDimSeries
    (analyticAt_symmTrotter_zero ℂ (analyticAt_trotterS2 ℂ a 0) _ _ 3)
  let e : ℕ → A := trotterTargetCoeff ℂ a
  have he := (hasEntireCoeffSeries_trotterTarget ℂ a).hasFPowerSeriesAt
  have hlt5 : ∀ k < 5, q₃ k = e k := fun k hk ↦ (coeff_eq_of_sub_isBigO_real he hq₃
    (isBigO_real_of_field (symmTrotter_trotterS2_odd_isBigO (𝕜 := ℂ)
      (by omega : 1 ≤ 2) a _ counterD fun k hk1 _ ↦ hd_ok k hk1)) k hk).symm
  have he0 : e 0 = 1 := by simp [e, trotterTargetCoeff_def]
  have hq5_eq_e5 : q₃ 5 = e 5 := by
    have hsub5 := quadChainFoldCoeff_sub_eq ℂ (by omega : 0 < 2) (by omega : 1 ≤ 5)
      (u := fun j k ↦ counterD 4 j ^ k • q₃ k) (u' := fun j k ↦ counterD 4 j ^ k • e k)
      (fun _ ↦ by simp [hlt5 0 (by omega), he0]) (fun _ ↦ by simp [he0])
      fun _ k hk ↦ by simp [hlt5 k hk]
    have he5 := coeff_eq_of_fn_eq (funext fun s ↦ by simp_rw [symmTrotterStep_def,
      trotterTarget_def, quadChainFold_exp_smul ℂ (by omega : 0 < 2) (counterD 4) (∑ k, a k) s,
      (hd_ok 4 (by omega)).2.1, one_mul]) (hasFPowerSeriesAt_symmTrotterStep ℂ (counterD 4) he)
      he 5
    have hq4_5 := coeff_eq_of_fn_eq (by nth_rw 1 [heq]; rfl) hq₃
      (hasFPowerSeriesAt_symmTrotterStep ℂ (counterD 4) hq₃) 5
    rw [he5, ← hq4_5, Fin.sum_univ_two, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl] at hsub5
    simp only [← smul_sub, two_smul] at hsub5
    have hzero : (counterD 4 0 ^ 5 + 2 * counterD 4 1 ^ 5 - 1) • (q₃ 5 - e 5) = 0 := by
      rw [sub_smul, one_smul, add_smul, two_mul, add_smul]; nth_rw 4 [hsub5]; abel
    exact sub_eq_zero.mp <| (smul_eq_zero.mp hzero).resolve_left
      (sub_ne_zero.mpr counterD4_pow_five_ne)
  have hsq (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M * M = 1) :
      NormSymAlg.toNormSym ℂ M * NormSymAlg.toNormSym ℂ M = 1 :=
    NormSymAlg.ofNormSym.injective <| by rw [NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_one,
      NormSymAlg.ofNormSym_toNormSym, hM, ← two_smul ℂ, invOf_smul_smul]
  have hx2 : x * x = 1 := hsq X <| by
    simpa [dotProduct, Fin.sum_univ_three] using TauCeti.pauli_mul_self ![1, 0, 0]
  have hz2 : z * z = 1 := hsq Z <| by
    simpa [dotProduct, Fin.sum_univ_three] using TauCeti.pauli_mul_self ![0, 0, 1]
  have hxz : x * z = 0 := NormSymAlg.ofNormSym.injective <| by
    rw [NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_zero, NormSymAlg.ofNormSym_toNormSym,
      NormSymAlg.ofNormSym_toNormSym, show X * Z + Z * X = 0 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [X, Z, TauCeti.pauli_apply], smul_zero]
  have hS2_coeff : ∀ k ≤ 5, trotterS2Coeff ℂ a k = pauliSpan x z (spSVec k) := fun k hk ↦ by
    change quadOpCoeff ℂ (JordanBanach.expTerm ℂ ((2⁻¹ : ℂ) • z))
      (JordanBanach.expTerm ℂ x) k = _
    rw [quadOpCoeff_eq_of_le ℂ (u' := fun i ↦ pauliSpan x z (spUZ i))
      (v' := fun i ↦ pauliSpan x z (spUX i))
      (fun i hi ↦ by have := hi.trans hk; rw [JordanBanach.expTerm_def, unitalMulPow_smul_pauli,
        unitalMulPow_eq_of_sq_eq_one hz2, smul_smul]; interval_cases i <;>
        simp [spUZ, pauliSpan, Nat.factorial_succ, Nat.even_iff] <;> norm_num)
      (fun i hi ↦ by have := hi.trans hk; rw [JordanBanach.expTerm_def,
        unitalMulPow_eq_of_sq_eq_one hx2]; interval_cases i <;>
        simp [spUX, pauliSpan, Nat.factorial_succ, Nat.even_iff]),
      pauliSpan_quadOp hx2 hz2 hxz, spQuadOp_uz_ux hk]
  let pR : ℝ := suzukiRealParam 3; let pC : ℂ := (pR : ℂ)
  have hq5_span : q₃ 5 = pauliSpan x z
      (spQuadOp (fun k ↦ pC ^ k • spSVec k) (fun k ↦ (1 - 2 * pC) ^ k • spSVec k) 5) := by
    rw [coeff_eq_of_fn_eq (rfl : symmTrotter ℂ (trotterS2 ℂ a) (fun _ ↦ 2) counterD 3 =
        symmTrotterStep ℂ (counterD 3) (trotterS2 ℂ a)) hq₃
      (hasFPowerSeriesAt_symmTrotterStep ℂ (counterD 3)
        (hasEntireCoeffSeries_trotterS2 ℂ a).hasFPowerSeriesAt) 5,
      quadChainFoldCoeff_add_two, show (quadChainFoldCoeff ℂ fun i n ↦
        counterD 3 i.castSucc ^ n • trotterS2Coeff ℂ a n) = fun n ↦
        counterD 3 0 ^ n • trotterS2Coeff ℂ a n from funext fun _ ↦ rfl,
      ← pauliSpan_quadOp hx2 hz2 hxz]
    refine quadOpCoeff_eq_of_le ℂ ?_ ?_ <;> exact fun k hk ↦ by
      simp [counterD, suzukiSymmRealCoeff, pC, pR, hS2_coeff k hk]
  have he5_span : e 5 = pauliSpan x z (0, 30⁻¹, 30⁻¹) := by
    have hxz2 : (x + z) * (x + z) = (2 : ℂ) • (1 : A) := by
      rw [add_mul, mul_add, mul_add, hx2, hz2, hxz, mul_comm z x, hxz]; simp [two_smul]
    have hxz5 : unitalMulPow (x + z) 5 = (4 : ℂ) • (x + z) := by
      rw [unitalMulPow_succ, rightMulPow_succ, rightMulPow_succ, rightMulPow_succ,
        rightMulPow_succ, rightMulPow_zero, hxz2, mul_smul_comm, mul_one, mul_smul_comm, hxz2,
        smul_smul, mul_smul_comm, mul_one]; norm_num
    simp only [e, trotterTargetCoeff_def, Fin.sum_univ_two, JordanBanach.expTerm_def,
      show a 0 + a 1 = x + z from rfl, hxz5, smul_smul, pauliSpan, LinearMap.coe_mk,
      AddHom.coe_mk, zero_smul, zero_add, smul_add,
      show ((5 ! : ℂ)⁻¹ * 4) = (30⁻¹ : ℂ) by simp [Nat.factorial_succ]; norm_num]
  have h00 (c : ℂ × ℂ × ℂ) : (NormSymAlg.ofNormSym (pauliSpan x z c)) 0 0 = c.1 + c.2.2 := by
    simp only [pauliSpan, LinearMap.coe_mk, AddHom.coe_mk, x, z, NormSymAlg.ofNormSym_add,
      NormSymAlg.ofNormSym_smul, NormSymAlg.ofNormSym_one, NormSymAlg.ofNormSym_toNormSym,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, X, Z,
      TauCeti.pauli_apply]; norm_num
  have hC := congrArg (fun y : A ↦ 120 * (NormSymAlg.ofNormSym y) 0 0) hq5_eq_e5
  rw [hq5_span, he5_span, h00, h00, spQuadOp_sVec_five pC] at hC
  have hpoly : (40 * pR ^ 4 - 160 * pR ^ 3 + 200 * pR ^ 2 - 80 * pR + 12 : ℝ) = 0 :=
    Complex.ofReal_eq_zero.mp (by push_cast; norm_num at hC; linear_combination hC)
  linarith [show (20 * pR - 4) / 3 = 0 by
    linear_combination hpoly - (20 / 3 * pR - 40 / 3) * suzukiRealParam_three_poly,
    one_lt_suzukiRealParam (n := 3) (by omega)]

/-- Refutation of the literal equality `\widetilde{Q}_{2l-1} = \widetilde{Q}_{2l}` in
Theorem 4.6. -/
theorem not_symmTrotter_odd_eq_even :
    ¬ ∀ {A : Type} [JordanBanachAlgebra ℂ A] {m : ℕ} (a : Fin m → A) (s : ℕ → ℕ)
      (d : ∀ k, Fin (s k) → ℂ), (∀ k, 3 ≤ k → ∃ hk : 0 < s k,
        2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧ 2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) →
      ∀ l : ℕ, 2 ≤ l →
        symmTrotter ℂ (trotterS2 ℂ a) s d (2 * l - 1) =
          symmTrotter ℂ (trotterS2 ℂ a) s d (2 * l) := by
  intro hall; obtain ⟨A, hA, m, a, s, d, hd, hne⟩ := exists_symmTrotter_three_ne_four
  exact hne (@hall A hA m a s d hd 2 (by omega))

end SymmetryBoost

/-! ### 5. Associative Banach-Algebra Higher-Order Formulas (Remark 4.7) -/

section AssociativeHigherOrder
section
variable (𝕜 : Type*) {B : Type*} [RCLike 𝕜] [NormedRing B] [NormedAlgebra 𝕜 B]

/-- Associative non-symmetric second-order Trotter product formula (`J_2` via symmetrization). -/
@[expose] def assocJ2 : {m : ℕ} → (Fin m → B) → 𝕜 → B
  | 0, _, _ => 1 | 1, a, z => NormedSpace.exp (z • a 0)
  | k + 2, a, z => (2⁻¹ : 𝕜) • (NormedSpace.exp (z • a (Fin.last (k + 1))) *
      assocJ2 (fun i : Fin (k + 1) ↦ a i.castSucc) z +
      assocJ2 (fun i : Fin (k + 1) ↦ a i.castSucc) z * NormedSpace.exp (z • a (Fin.last (k + 1))))
@[simp] theorem assocJ2_zero (a : Fin 0 → B) (z : 𝕜) : assocJ2 𝕜 a z = 1 := rfl
@[simp] theorem assocJ2_one (a : Fin 1 → B) (z : 𝕜) :
    assocJ2 𝕜 a z = NormedSpace.exp (z • a 0) := rfl
/-- Step equation for `assocJ2` on `k + 2` elements. -/
theorem assocJ2_add_two {k : ℕ} (a : Fin (k + 2) → B) (z : 𝕜) :
    assocJ2 𝕜 a z = (2⁻¹ : 𝕜) • (NormedSpace.exp (z • a (Fin.last (k + 1))) *
      assocJ2 𝕜 (fun i : Fin (k + 1) ↦ a i.castSucc) z +
      assocJ2 𝕜 (fun i : Fin (k + 1) ↦ a i.castSucc) z *
        NormedSpace.exp (z • a (Fin.last (k + 1)))) := rfl
/-- Associative symmetric second-order Trotter product formula `S_2(z)`. -/
@[expose] def assocS2 : {m : ℕ} → (Fin m → B) → 𝕜 → B
  | 0, _, _ => 1 | 1, a, z => NormedSpace.exp (z • a 0)
  | k + 2, a, z => NormedSpace.exp ((z / 2) • a (Fin.last (k + 1))) *
      assocS2 (fun i : Fin (k + 1) ↦ a i.castSucc) z *
      NormedSpace.exp ((z / 2) • a (Fin.last (k + 1)))
@[simp] theorem assocS2_zero (a : Fin 0 → B) (z : 𝕜) : assocS2 𝕜 a z = 1 := rfl
@[simp] theorem assocS2_one (a : Fin 1 → B) (z : 𝕜) :
    assocS2 𝕜 a z = NormedSpace.exp (z • a 0) := rfl
/-- Step equation for `assocS2` on `k + 2` elements. -/
theorem assocS2_add_two {k : ℕ} (a : Fin (k + 2) → B) (z : 𝕜) :
    assocS2 𝕜 a z = NormedSpace.exp ((z / 2) • a (Fin.last (k + 1))) *
      assocS2 𝕜 (fun i : Fin (k + 1) ↦ a i.castSucc) z *
      NormedSpace.exp ((z / 2) • a (Fin.last (k + 1))) := rfl
/-- Left-nested symmetrized product fold `assocNonsymmFold` in an associative Banach algebra. -/
@[expose] def assocNonsymmFold : {r : ℕ} → (Fin r → B) → B
  | 0, _ => 1 | 1, f => f 0
  | k + 2, f => (2⁻¹ : 𝕜) • (assocNonsymmFold (fun i : Fin (k + 1) ↦ f i.castSucc) *
      f (Fin.last (k + 1)) +
      f (Fin.last (k + 1)) * assocNonsymmFold (fun i : Fin (k + 1) ↦ f i.castSucc))
@[simp] theorem assocNonsymmFold_zero (f : Fin 0 → B) : assocNonsymmFold 𝕜 f = 1 := rfl
@[simp] theorem assocNonsymmFold_one (f : Fin 1 → B) : assocNonsymmFold 𝕜 f = f 0 := rfl
/-- Step equation for `assocNonsymmFold` on `k + 2` factors. -/
theorem assocNonsymmFold_add_two {k : ℕ} (f : Fin (k + 2) → B) : assocNonsymmFold 𝕜 f =
    (2⁻¹ : 𝕜) • (assocNonsymmFold 𝕜 (fun i : Fin (k + 1) ↦ f i.castSucc) * f (Fin.last (k + 1)) +
      f (Fin.last (k + 1)) * assocNonsymmFold 𝕜 (fun i : Fin (k + 1) ↦ f i.castSucc)) := rfl
/-- Single recursive non-symmetric higher-order step in an associative Banach algebra. -/
@[expose] def assocNonsymmTrotterStep {r : ℕ} (c : Fin r → 𝕜) (Q : 𝕜 → B) (t : 𝕜) : B :=
  assocNonsymmFold 𝕜 (fun j ↦ Q (c j * t))
/-- Definitional formula for `assocNonsymmTrotterStep`. -/
theorem assocNonsymmTrotterStep_def {r : ℕ} (c : Fin r → 𝕜) (Q : 𝕜 → B) (t : 𝕜) :
    assocNonsymmTrotterStep 𝕜 c Q t = assocNonsymmFold 𝕜 (fun j ↦ Q (c j * t)) := rfl
/-- Associative non-symmetric higher-order Trotter product formula. -/
@[expose] def assocNonsymmTrotter (Q₂ : 𝕜 → B) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜) :
    ℕ → 𝕜 → B
  | 0 => Q₂ | 1 => Q₂ | 2 => Q₂
  | k + 3 => assocNonsymmTrotterStep 𝕜 (c (k + 3)) (assocNonsymmTrotter Q₂ r c (k + 2))
/-- Base-case collapse `assocNonsymmTrotter 𝕜 Q₂ r c n = Q₂` for `n ≤ 2`. -/
theorem assocNonsymmTrotter_of_le_two (Q₂ : 𝕜 → B) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜)
    {n : ℕ} (hn : n ≤ 2) : assocNonsymmTrotter 𝕜 Q₂ r c n = Q₂ := by interval_cases n <;> rfl
/-- Step equation for `assocNonsymmTrotter` at `k + 3`. -/
theorem assocNonsymmTrotter_add_three (Q₂ : 𝕜 → B) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜) (k : ℕ) :
    assocNonsymmTrotter 𝕜 Q₂ r c (k + 3) =
      assocNonsymmTrotterStep 𝕜 (c (k + 3)) (assocNonsymmTrotter 𝕜 Q₂ r c (k + 2)) := rfl
end

/-- Right-nested palindromic monoid product `f (l - 1) * ⋯ * f 1 * f 0 * f 1 * ⋯ * f (l - 1)`. -/
@[expose] def assocQuadChainFold {B : Type*} [Monoid B] : {l : ℕ} → (Fin l → B) → B
  | 0, _ => 1 | 1, f => f 0
  | k + 2, f => f (Fin.last (k + 1)) *
      assocQuadChainFold (fun i : Fin (k + 1) ↦ f i.castSucc) * f (Fin.last (k + 1))
@[simp] theorem assocQuadChainFold_zero {B : Type*} [Monoid B] (f : Fin 0 → B) :
    assocQuadChainFold f = 1 := rfl
@[simp] theorem assocQuadChainFold_one {B : Type*} [Monoid B] (f : Fin 1 → B) :
    assocQuadChainFold f = f 0 := rfl
/-- Step equation for `assocQuadChainFold` on `k + 2` factors. -/
theorem assocQuadChainFold_add_two {B : Type*} [Monoid B] {k : ℕ} (f : Fin (k + 2) → B) :
    assocQuadChainFold f = f (Fin.last (k + 1)) *
      assocQuadChainFold (fun i : Fin (k + 1) ↦ f i.castSucc) * f (Fin.last (k + 1)) := rfl
/-- Single recursive symmetric higher-order step in an associative monoid/algebra. -/
@[expose] def assocSymmTrotterStep (𝕜 : Type*) {B : Type*} [Mul 𝕜] [Monoid B] {l : ℕ}
    (d : Fin l → 𝕜) (Q : 𝕜 → B) (t : 𝕜) : B := assocQuadChainFold (fun j ↦ Q (d j * t))
/-- Definitional formula for `assocSymmTrotterStep`. -/
theorem assocSymmTrotterStep_def (𝕜 : Type*) {B : Type*} [Mul 𝕜] [Monoid B] {l : ℕ}
    (d : Fin l → 𝕜) (Q : 𝕜 → B) (t : 𝕜) :
    assocSymmTrotterStep 𝕜 d Q t = assocQuadChainFold (fun j ↦ Q (d j * t)) := rfl
/-- Associative symmetric higher-order Trotter product formula. -/
@[expose] def assocSymmTrotter (𝕜 : Type*) {B : Type*} [Mul 𝕜] [Monoid B]
    (Q₂ : 𝕜 → B) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜) : ℕ → 𝕜 → B
  | 0 => Q₂ | 1 => Q₂ | 2 => Q₂
  | k + 3 => assocSymmTrotterStep 𝕜 (d (k + 3)) (assocSymmTrotter 𝕜 Q₂ l d (k + 2))
/-- Base-case collapse `assocSymmTrotter 𝕜 Q₂ l d n = Q₂` for `n ≤ 2`. -/
theorem assocSymmTrotter_of_le_two (𝕜 : Type*) {B : Type*} [Mul 𝕜] [Monoid B]
    (Q₂ : 𝕜 → B) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜) {n : ℕ} (hn : n ≤ 2) :
    assocSymmTrotter 𝕜 Q₂ l d n = Q₂ := by interval_cases n <;> rfl
/-- Step equation for `assocSymmTrotter` at `k + 3`. -/
theorem assocSymmTrotter_add_three (𝕜 : Type*) {B : Type*} [Mul 𝕜] [Monoid B]
    (Q₂ : 𝕜 → B) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜) (k : ℕ) :
    assocSymmTrotter 𝕜 Q₂ l d (k + 3) =
      assocSymmTrotterStep 𝕜 (d (k + 3)) (assocSymmTrotter 𝕜 Q₂ l d (k + 2)) := rfl

section
variable (𝕜 : Type*) {B : Type*} [RCLike 𝕜] [NormedRing B] [NormedAlgebra 𝕜 B]

private lemma assocNonsymmFold_eq_ofNormSym {r : ℕ} (f : Fin r → B) : assocNonsymmFold 𝕜 f =
    NormSymAlg.ofNormSym (leftMulFold fun j ↦ NormSymAlg.toNormSym 𝕜 (f j)) := by
  let _inv2 : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  induction r with | zero => simp | succ k ih => cases k with | zero => simp | succ _ =>
    rw [assocNonsymmFold_add_two, leftMulFold_add_two, NormSymAlg.ofNormSym_mul, ih,
      NormSymAlg.ofNormSym_toNormSym, invOf_eq_inv]
private lemma assocQuadChainFold_eq_ofNormSym {l : ℕ} (f : Fin l → B) : assocQuadChainFold f =
    NormSymAlg.ofNormSym (quadChainFold 𝕜 fun j ↦ NormSymAlg.toNormSym 𝕜 (f j)) := by
  induction l with | zero => simp | succ k ih => cases k with | zero => simp | succ _ =>
    rw [assocQuadChainFold_add_two, quadChainFold_add_two, NormSymAlg.ofNormSym_quadOp, ih,
      NormSymAlg.ofNormSym_toNormSym]
private lemma isJordanInverse_toNormSym {x y : B} (h1 : x * y = 1) (h2 : y * x = 1) :
    CommJordan.IsJordanInverse 𝕜 (NormSymAlg.toNormSym 𝕜 x) (NormSymAlg.toNormSym 𝕜 y) := by
  let _inv2 : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  rw [CommJordan.isJordanInverse_iff_mul_eq_one_and_sq_mul]
  refine ⟨NormSymAlg.ofNormSym.injective ?_, NormSymAlg.ofNormSym.injective ?_⟩ <;> simp only
    [NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_one]
  · rw [h1, h2, ← two_smul 𝕜 (1 : B), invOf_smul_smul]
  · rw [← two_smul 𝕜 (x * x), invOf_smul_smul, mul_assoc, h1, mul_one, ← mul_assoc y x x, h2,
      one_mul, ← two_smul 𝕜 x, invOf_smul_smul]
/-- Bridge identifying `assocNonsymmTrotter` with `NormSymAlg.ofNormSym ∘ nonsymmTrotter`. -/
theorem assocNonsymmTrotter_eq_ofNormSym (Q₂ : 𝕜 → B) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜)
    (n : ℕ) (z : 𝕜) : assocNonsymmTrotter 𝕜 Q₂ r c n z =
    NormSymAlg.ofNormSym (nonsymmTrotter (fun s ↦ NormSymAlg.toNormSym 𝕜 (Q₂ s)) r c n z) := by
  induction n using Nat.strong_induction_on generalizing z with | ind n ih =>
    rcases n with _ | _ | _ | k <;> try exact (by rw [assocNonsymmTrotter_of_le_two 𝕜 Q₂ r c
      (by omega), nonsymmTrotter_of_le_two _ r c (by omega), NormSymAlg.ofNormSym_toNormSym])
    rw [assocNonsymmTrotter_add_three, nonsymmTrotter_add_three, assocNonsymmTrotterStep_def,
      nonsymmTrotterStep_def, assocNonsymmFold_eq_ofNormSym]
    congr 2; ext j; rw [ih (k + 2) (by omega), NormSymAlg.toNormSym_ofNormSym]
/-- Bridge identifying `assocSymmTrotter` with `NormSymAlg.ofNormSym ∘ symmTrotter`. -/
theorem assocSymmTrotter_eq_ofNormSym (Q₂ : 𝕜 → B) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜)
    (n : ℕ) (z : 𝕜) : assocSymmTrotter 𝕜 Q₂ l d n z =
    NormSymAlg.ofNormSym (symmTrotter 𝕜 (fun s ↦ NormSymAlg.toNormSym 𝕜 (Q₂ s)) l d n z) := by
  induction n using Nat.strong_induction_on generalizing z with | ind n ih =>
    rcases n with _ | _ | _ | k <;> try exact (by rw [assocSymmTrotter_of_le_two 𝕜 Q₂ l d
      (by omega), symmTrotter_of_le_two 𝕜 _ l d (by omega), NormSymAlg.ofNormSym_toNormSym])
    rw [assocSymmTrotter_add_three, symmTrotter_add_three, assocSymmTrotterStep_def,
      symmTrotterStep_def, assocQuadChainFold_eq_ofNormSym 𝕜]
    congr 2; ext j; rw [ih (k + 2) (by omega), NormSymAlg.toNormSym_ofNormSym]

variable [CompleteSpace B]
/-- Bridge identifying `assocJ2` with `NormSymAlg.ofNormSym ∘ trotterJ2`. -/
theorem assocJ2_eq_ofNormSym_trotterJ2 {m : ℕ} (a : Fin m → B) (z : 𝕜) : assocJ2 𝕜 a z =
    NormSymAlg.ofNormSym (trotterJ2 𝕜 (fun j ↦ NormSymAlg.toNormSym 𝕜 (a j)) z) := by
  let _inv2 : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  induction m with | zero => simp | succ k ih => cases k with
    | zero => simp [NormSymAlg.ofNormSym_exp]
    | succ _ => rw [assocJ2_add_two, trotterJ2_add_two, NormSymAlg.ofNormSym_mul, ih,
        NormSymAlg.ofNormSym_exp, NormSymAlg.ofNormSym_smul, NormSymAlg.ofNormSym_toNormSym,
        invOf_eq_inv]
/-- Bridge identifying `assocS2` with `NormSymAlg.ofNormSym ∘ trotterS2`. -/
theorem assocS2_eq_ofNormSym_trotterS2 {m : ℕ} (a : Fin m → B) (z : 𝕜) : assocS2 𝕜 a z =
    NormSymAlg.ofNormSym (trotterS2 𝕜 (fun j ↦ NormSymAlg.toNormSym 𝕜 (a j)) z) := by
  induction m with | zero => simp | succ k ih => cases k with
    | zero => simp [NormSymAlg.ofNormSym_exp]
    | succ _ => rw [assocS2_add_two, trotterS2_add_two, NormSymAlg.ofNormSym_quadOp, ih,
        NormSymAlg.ofNormSym_exp, NormSymAlg.ofNormSym_smul, NormSymAlg.ofNormSym_toNormSym]
private lemma isBigO_exp_sub_iff {α E' : Type*} {l : Filter α} [Norm E'] {m : ℕ}
    (a : Fin m → B) (u : α → 𝕜) (f : 𝕜 → B) (g : α → E') :
    ((fun t ↦ NormedSpace.exp (u t • ∑ k, a k) - f (u t)) =O[l] g) ↔
      ((fun t ↦ trotterTarget 𝕜 (fun j ↦ NormSymAlg.toNormSym 𝕜 (a j)) (u t) -
        NormSymAlg.toNormSym 𝕜 (f (u t))) =O[l] g) := by
  have hs : NormSymAlg.toNormSym 𝕜 (∑ k, a k) = ∑ j, NormSymAlg.toNormSym 𝕜 (a j) :=
    map_sum (NormSymAlg.linearEquiv 𝕜) a univ
  rw [← isBigO_ofNormSym_iff]; simp only [NormSymAlg.ofNormSym_sub, trotterTarget_def, ← hs,
    NormSymAlg.ofNormSym_exp, NormSymAlg.ofNormSym_smul, NormSymAlg.ofNormSym_toNormSym]
/-- Remark 4.7, non-symmetric higher-order associative formula. -/
theorem assocNonsymmTrotter_isBigO {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → B) {Q₂ : 𝕜 → B}
    (hQ₂_an : AnalyticAt 𝕜 Q₂ 0) (hO₂ : (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • ∑ k, a k) -
      Q₂ (t : 𝕜)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜)
    (hc : ∀ k, 3 ≤ k → k ≤ n → (∑ j, c k j = 1 ∧ ∑ j, c k j ^ k = 0)) :
    (fun z : 𝕜 ↦ NormedSpace.exp (z • ∑ k, a k) - assocNonsymmTrotter 𝕜 Q₂ r c n z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ (n + 1) :=
  (isBigO_exp_sub_iff 𝕜 a id _ _).mpr <| by
    simp only [id_eq, assocNonsymmTrotter_eq_ofNormSym, NormSymAlg.toNormSym_ofNormSym]
    exact nonsymmTrotter_isBigO 𝕜 hn (fun j ↦ NormSymAlg.toNormSym 𝕜 (a j))
      (analyticAt_toNormSym hQ₂_an) ((isBigO_exp_sub_iff 𝕜 a ((↑) : ℝ → 𝕜) Q₂ _).mp hO₂) r c hc
/-- Real specialization of `assocNonsymmTrotter_isBigO`. -/
theorem assocNonsymmTrotter_isBigO_real {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → B) {Q₂ : 𝕜 → B}
    (hQ₂_an : AnalyticAt 𝕜 Q₂ 0) (hO₂ : (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • ∑ k, a k) -
      Q₂ (t : 𝕜)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜)
    (hc : ∀ k, 3 ≤ k → k ≤ n → (∑ j, c k j = 1 ∧ ∑ j, c k j ^ k = 0)) :
    (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • ∑ k, a k) - assocNonsymmTrotter 𝕜 Q₂ r c n (t : 𝕜))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (n + 1) :=
  isBigO_real_of_field (assocNonsymmTrotter_isBigO 𝕜 hn a hQ₂_an hO₂ r c hc)
/-- Specialization of `assocNonsymmTrotter_isBigO` to `Q₂ = assocJ2 𝕜 a`. -/
theorem assocNonsymmTrotter_assocJ2_isBigO {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → B) (r : ℕ → ℕ)
    (c : ∀ k, Fin (r k) → 𝕜) (hc : ∀ k, 3 ≤ k → k ≤ n → (∑ j, c k j = 1 ∧ ∑ j, c k j ^ k = 0)) :
    (fun z : 𝕜 ↦ NormedSpace.exp (z • ∑ k, a k) - assocNonsymmTrotter 𝕜 (assocJ2 𝕜 a) r c n z)
      =O[𝓝 (0 : 𝕜)] fun z : 𝕜 ↦ z ^ (n + 1) :=
  (isBigO_exp_sub_iff 𝕜 a id _ _).mpr <| by
    simp only [id_eq, assocNonsymmTrotter_eq_ofNormSym, assocJ2_eq_ofNormSym_trotterJ2,
      NormSymAlg.toNormSym_ofNormSym]; exact nonsymmTrotter_trotterJ2_isBigO 𝕜 hn _ r c hc
/-- Specialization of `assocNonsymmTrotter_isBigO` to `Q₂ = assocS2 𝕜 a`. -/
theorem assocNonsymmTrotter_assocS2_isBigO {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → B) (r : ℕ → ℕ)
    (c : ∀ k, Fin (r k) → 𝕜) (hc : ∀ k, 3 ≤ k → k ≤ n → (∑ j, c k j = 1 ∧ ∑ j, c k j ^ k = 0)) :
    (fun z : 𝕜 ↦ NormedSpace.exp (z • ∑ k, a k) - assocNonsymmTrotter 𝕜 (assocS2 𝕜 a) r c n z)
      =O[𝓝 (0 : 𝕜)] fun z : 𝕜 ↦ z ^ (n + 1) :=
  (isBigO_exp_sub_iff 𝕜 a id _ _).mpr <| by
    simp only [id_eq, assocNonsymmTrotter_eq_ofNormSym, assocS2_eq_ofNormSym_trotterS2,
      NormSymAlg.toNormSym_ofNormSym]; exact nonsymmTrotter_trotterS2_isBigO 𝕜 hn _ r c hc
/-- Remark 4.7, symmetric higher-order associative formula. -/
theorem assocSymmTrotter_isBigO {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → B) {Q₂ : 𝕜 → B}
    (hQ₂_an : AnalyticAt 𝕜 Q₂ 0) (hO₂ : (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • ∑ k, a k) -
      Q₂ (t : 𝕜)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜)
    (hd : ∀ k, 3 ≤ k → k ≤ n → ∃ hk : 0 < l k, 2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧
      2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun z : 𝕜 ↦ NormedSpace.exp (z • ∑ k, a k) - assocSymmTrotter 𝕜 Q₂ l d n z) =O[𝓝 (0 : 𝕜)]
      fun z : 𝕜 ↦ z ^ (n + 1) :=
  (isBigO_exp_sub_iff 𝕜 a id _ _).mpr <| by
    simp only [id_eq, assocSymmTrotter_eq_ofNormSym, NormSymAlg.toNormSym_ofNormSym]
    exact symmTrotter_isBigO 𝕜 hn (fun j ↦ NormSymAlg.toNormSym 𝕜 (a j))
      (analyticAt_toNormSym hQ₂_an) ((isBigO_exp_sub_iff 𝕜 a ((↑) : ℝ → 𝕜) Q₂ _).mp hO₂) l d hd
/-- Real specialization of `assocSymmTrotter_isBigO`. -/
theorem assocSymmTrotter_isBigO_real {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → B) {Q₂ : 𝕜 → B}
    (hQ₂_an : AnalyticAt 𝕜 Q₂ 0) (hO₂ : (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • ∑ k, a k) -
      Q₂ (t : 𝕜)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜)
    (hd : ∀ k, 3 ≤ k → k ≤ n → ∃ hk : 0 < l k, 2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧
      2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • ∑ k, a k) - assocSymmTrotter 𝕜 Q₂ l d n (t : 𝕜))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (n + 1) :=
  isBigO_real_of_field (assocSymmTrotter_isBigO 𝕜 hn a hQ₂_an hO₂ l d hd)
/-- Specialization of `assocSymmTrotter_isBigO` to `Q₂ = assocS2 𝕜 a`. -/
theorem assocSymmTrotter_assocS2_isBigO {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → B) (l : ℕ → ℕ)
    (d : ∀ k, Fin (l k) → 𝕜) (hd : ∀ k, 3 ≤ k → k ≤ n → ∃ hk : 0 < l k,
      2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧ 2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun z : 𝕜 ↦ NormedSpace.exp (z • ∑ k, a k) - assocSymmTrotter 𝕜 (assocS2 𝕜 a) l d n z)
      =O[𝓝 (0 : 𝕜)] fun z : 𝕜 ↦ z ^ (n + 1) :=
  (isBigO_exp_sub_iff 𝕜 a id _ _).mpr <| by
    simp only [id_eq, assocSymmTrotter_eq_ofNormSym, assocS2_eq_ofNormSym_trotterS2,
      NormSymAlg.toNormSym_ofNormSym]; exact symmTrotter_trotterS2_isBigO 𝕜 hn _ l d hd
/-- Specialization of `assocSymmTrotter_isBigO` to `Q₂ = assocJ2 𝕜 a`. -/
theorem assocSymmTrotter_assocJ2_isBigO {m n : ℕ} (hn : 2 ≤ n) (a : Fin m → B) (l : ℕ → ℕ)
    (d : ∀ k, Fin (l k) → 𝕜) (hd : ∀ k, 3 ≤ k → k ≤ n → ∃ hk : 0 < l k,
      2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧ 2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun z : 𝕜 ↦ NormedSpace.exp (z • ∑ k, a k) - assocSymmTrotter 𝕜 (assocJ2 𝕜 a) l d n z)
      =O[𝓝 (0 : 𝕜)] fun z : 𝕜 ↦ z ^ (n + 1) :=
  (isBigO_exp_sub_iff 𝕜 a id _ _).mpr <| by
    simp only [id_eq, assocSymmTrotter_eq_ofNormSym, assocJ2_eq_ofNormSym_trotterJ2,
      NormSymAlg.toNormSym_ofNormSym]; exact symmTrotter_trotterJ2_isBigO 𝕜 hn _ l d hd
/-- Associative parity boost for `assocSymmTrotter 𝕜 Q₂ s d (2 * l - 1)` (`1 ≤ l`). -/
theorem assocSymmTrotter_odd_isBigO {m l : ℕ} (hl : 1 ≤ l) (a : Fin m → B) {Q₂ : 𝕜 → B}
    (hQ₂_an : AnalyticAt 𝕜 Q₂ 0) (hinv₂ : ∀ t : 𝕜, Q₂ t * Q₂ (-t) = 1 ∧ Q₂ (-t) * Q₂ t = 1)
    (hO₂ : (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • ∑ k, a k) - Q₂ (t : 𝕜)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 3) (s : ℕ → ℕ) (d : ∀ k, Fin (s k) → 𝕜)
    (hd : ∀ k, 3 ≤ k → k ≤ 2 * l - 1 → ∃ hk : 0 < s k,
      2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧ 2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun z : 𝕜 ↦ NormedSpace.exp (z • ∑ k, a k) - assocSymmTrotter 𝕜 Q₂ s d (2 * l - 1) z)
      =O[𝓝 (0 : 𝕜)] fun z : 𝕜 ↦ z ^ (2 * l + 1) :=
  (isBigO_exp_sub_iff 𝕜 a id _ _).mpr <| by
    simp only [id_eq, assocSymmTrotter_eq_ofNormSym, NormSymAlg.toNormSym_ofNormSym]
    exact symmTrotter_odd_isBigO 𝕜 hl (fun j ↦ NormSymAlg.toNormSym 𝕜 (a j))
      (analyticAt_toNormSym hQ₂_an) (fun t ↦ isJordanInverse_toNormSym 𝕜 (hinv₂ t).1 (hinv₂ t).2)
      ((isBigO_exp_sub_iff 𝕜 a ((↑) : ℝ → 𝕜) Q₂ _).mp hO₂) s d hd
/-- Real specialization of `assocSymmTrotter_odd_isBigO`. -/
theorem assocSymmTrotter_odd_isBigO_real {m l : ℕ} (hl : 1 ≤ l) (a : Fin m → B) {Q₂ : 𝕜 → B}
    (hQ₂_an : AnalyticAt 𝕜 Q₂ 0) (hinv₂ : ∀ t : 𝕜, Q₂ t * Q₂ (-t) = 1 ∧ Q₂ (-t) * Q₂ t = 1)
    (hO₂ : (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • ∑ k, a k) - Q₂ (t : 𝕜)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 3) (s : ℕ → ℕ) (d : ∀ k, Fin (s k) → 𝕜)
    (hd : ∀ k, 3 ≤ k → k ≤ 2 * l - 1 → ∃ hk : 0 < s k,
      2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧ 2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • ∑ k, a k) - assocSymmTrotter 𝕜 Q₂ s d (2 * l - 1)
        (t : 𝕜)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (2 * l + 1) :=
  isBigO_real_of_field (assocSymmTrotter_odd_isBigO 𝕜 hl a hQ₂_an hinv₂ hO₂ s d hd)
/-- Specialization of `assocSymmTrotter_odd_isBigO` to `Q₂ = assocS2 𝕜 a`. -/
theorem assocSymmTrotter_assocS2_odd_isBigO {m l : ℕ} (hl : 1 ≤ l) (a : Fin m → B) (s : ℕ → ℕ)
    (d : ∀ k, Fin (s k) → 𝕜) (hd : ∀ k, 3 ≤ k → k ≤ 2 * l - 1 → ∃ hk : 0 < s k,
      2 * ∑ j, d k j - d k ⟨0, hk⟩ = 1 ∧ 2 * ∑ j, d k j ^ k - d k ⟨0, hk⟩ ^ k = 0) :
    (fun z : 𝕜 ↦ NormedSpace.exp (z • ∑ k, a k) - assocSymmTrotter 𝕜 (assocS2 𝕜 a) s d
        (2 * l - 1) z) =O[𝓝 (0 : 𝕜)] fun z : 𝕜 ↦ z ^ (2 * l + 1) :=
  (isBigO_exp_sub_iff 𝕜 a id _ _).mpr <| by
    simp only [id_eq, assocSymmTrotter_eq_ofNormSym, assocS2_eq_ofNormSym_trotterS2,
      NormSymAlg.toNormSym_ofNormSym]; exact symmTrotter_trotterS2_odd_isBigO 𝕜 hl _ s d hd

end
end AssociativeHigherOrder
end Papers.arxiv_2412_20604
end
