module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.BorelHardy

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Section 4.3 (Part III): Euler-to-Borel Inclusion (Theorem 4.18)

Formalization of Theorem 4.18 of Section 4.3 of Rongbiao Wang, JungHo Lee, and Lek-Heng Lim,
*Summing divergent matrix series* (`arXiv:2405.19713v2`, Numerische Mathematik, 2025), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_19713.weakBorel_and_strongBorel_of_eulerSummable`: `(E, P)` summability
  with `P ≻ 0` implies both weak and strong Borel summability (Theorem 4.18).

## Source correspondence

Corresponds to Section 4.3 (Theorem 4.18, lines 979–1003) of
`arXiv.tex`.
-/

public section

namespace Papers.arxiv_2405_19713

open Filter Topology Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private theorem exists_pos_norm_le_of_tendsto'' {E : Type*} [NormedAddCommGroup E]
    {B : ℕ → E} {L : E} (hB : Tendsto B atTop (𝓝 L)) : ∃ β > 0, ∀ k, ‖B k‖ ≤ β := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB 1 one_pos
  refine ⟨1 + ‖L‖ + ∑ k ∈ Finset.range N, ‖B k‖, by positivity, fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · have hdist : ‖B k - L‖ < 1 := by simpa [dist_eq_norm] using hN k hk
    calc ‖B k‖ = ‖(B k - L) + L‖ := by simp
      _ ≤ ‖B k - L‖ + ‖L‖ := norm_add_le _ _
      _ ≤ 1 + ‖L‖ := by linarith
      _ ≤ 1 + ‖L‖ + ∑ j ∈ Finset.range N, ‖B j‖ :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  · have hklt : k ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hk)
    calc ‖B k‖ ≤ ∑ j ∈ Finset.range N, ‖B j‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hklt
      _ ≤ 1 + ‖L‖ + ∑ j ∈ Finset.range N, ‖B j‖ := le_add_of_nonneg_left (by positivity)

private theorem norm_coeff_smul_eq'' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (v : E) : ‖((r : ℝ) : ℂ) • v‖ = |r| * ‖v‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

private theorem norm_matrix_pow_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    ‖B ^ k‖ ≤ ‖B‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Matrix.l2_opNorm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private theorem matrix_mul_tsum_left {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    {f : ℕ → Matrix (Fin d) (Fin d) ℂ} (hf : Summable f) :
    C * ∑' n : ℕ, f n = ∑' n : ℕ, C * f n := by
  have h := (ContinuousLinearMap.mul ℂ (Matrix (Fin d) (Fin d) ℂ) C).map_tsum hf
  simpa only [ContinuousLinearMap.mul_apply'] using h

private theorem matrix_tsum_mul_right {d : ℕ} {f : ℕ → Matrix (Fin d) (Fin d) ℂ}
    (hf : Summable f) (C : Matrix (Fin d) (Fin d) ℂ) :
    (∑' n : ℕ, f n) * C = ∑' n : ℕ, f n * C := by
  have h := ((ContinuousLinearMap.mul ℂ (Matrix (Fin d) (Fin d) ℂ)).flip C).map_tsum hf
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] using h

private theorem matrix_exp_smul_eq_tsum {d : ℕ} (x : ℝ) (B : Matrix (Fin d) (Fin d) ℂ) :
    NormedSpace.exp ((x : ℂ) • B) =
      ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • B ^ k := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine tsum_congr fun k ↦ ?_
  rw [smul_pow, smul_smul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    div_eq_mul_inv, mul_comm]

private theorem matrix_exp_diagonal {d : ℕ} (v : Fin d → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun i ↦ Complex.exp (v i)) := by
  have htri : (Matrix.diagonal v).IsUpperTriangular := fun _ _ hab ↦
    Matrix.diagonal_apply_ne v (ne_of_gt hab)
  rw [Matrix.exp_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    have h1 : NormedSpace.exp (Matrix.diagonal v) i i = Complex.exp (v i) := by
      have hdiag := Matrix.IsUpperTriangular.exp_apply_diag htri i
      simpa only [Matrix.diagonal_apply_eq, Complex.exp_eq_exp_ℂ] using hdiag
    have h2 : NormedSpace.exp (Matrix.diagonal v) i i = NormedSpace.exp v i := by
      rw [Matrix.exp_diagonal, Matrix.diagonal_apply_eq]
    exact h2.symm.trans h1
  · rfl

private theorem matrix_exp_ofReal_smul_one {d : ℕ} (x : ℝ) :
    NormedSpace.exp ((-(x : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ((Real.exp (-x) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hsmul : (-(x : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.diagonal (fun _ : Fin d ↦ (-(x : ℂ))) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    simp
  rw [hsmul, matrix_exp_diagonal]
  have hdiag : Matrix.diagonal (fun _ : Fin d ↦ Complex.exp (-(x : ℂ))) =
      ((Real.exp (-x) : ℝ) : ℂ) • Matrix.diagonal (fun _ : Fin d ↦ (1 : ℂ)) := by
    rw [← Matrix.diagonal_smul]
    congr 1
    ext _
    simp [Complex.ofReal_exp]
  simpa only [Matrix.diagonal_one] using hdiag

private theorem hasDerivAt_powerSeries_expBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (c : ℕ → E) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ M * C ^ k) :
    (∀ x : ℝ, Summable (fun k : ℕ ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k)) ∧
    (∀ t : ℝ, HasDerivAt
      (fun x : ℝ ↦ ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k)
      (∑' k : ℕ, ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c (k + 1)) t) := by
  have hsumm : ∀ x : ℝ, Summable (fun k : ℕ ↦
      ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k) := fun x ↦ by
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|x| * C)).mul_left M)
      fun k ↦ ?_
    rw [norm_coeff_smul_eq'', abs_div, abs_pow, Nat.abs_cast,
      mul_comm (|x| ^ k / (k.factorial : ℝ))]
    calc ‖c k‖ * (|x| ^ k / (k.factorial : ℝ))
        ≤ (M * C ^ k) * (|x| ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (hc k) (by positivity)
      _ = M * ((|x| * C) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
  refine ⟨hsumm, fun t ↦ ?_⟩
  let R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  let M' : ℝ := M * C * Real.exp (2 * R * C)
  let g : ℕ → ℝ → E := fun k x ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k
  let g' : ℕ → ℝ → E := fun k x ↦
    if k = 0 then 0 else ((x ^ (k - 1) / ((k - 1).factorial : ℝ) : ℝ) : ℂ) • c k
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 0 else M' * (1 / 2 : ℝ) ^ (k - 1)
  have hu_summ : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hshift : (fun k : ℕ ↦ u (k + 1)) = fun k ↦ M' * (1 / 2 : ℝ) ^ k := by
      ext k; simp [u]
    rw [hshift]
    exact summable_geometric_two.mul_left M'
  have hg_deriv : ∀ k x, x ∈ Set.Ioo (-R) R → HasDerivAt (g k) (g' k x) x := fun k x _ ↦ by
    cases k with
    | zero =>
      simp only [g, g', ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        Complex.ofReal_one, one_smul]
      exact hasDerivAt_const x (c 0)
    | succ k =>
      simp only [g, g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hreal : HasDerivAt (fun y : ℝ ↦ y ^ (k + 1) / ((k + 1).factorial : ℝ))
          (x ^ k / (k.factorial : ℝ)) x := by
        have hp := (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)
        refine hp.congr_deriv ?_
        have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [Nat.add_sub_cancel, hfac]
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal).smul_const (c (k + 1))
  have hg'_bound : ∀ k x, x ∈ Set.Ioo (-R) R → ‖g' k x‖ ≤ u k := fun k x hx ↦ by
    cases k with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [norm_coeff_smul_eq'', abs_div, abs_pow, Nat.abs_cast, mul_comm]
      have hx_lt : |x| ≤ R := (abs_lt.mpr hx).le
      have hpow : R ^ k = (2 * R) ^ k * (1 / 2 : ℝ) ^ k := by
        calc R ^ k = R ^ k * ((2 : ℝ) * (1 / 2 : ℝ)) ^ k := by norm_num
          _ = (2 * R) ^ k * (1 / 2 : ℝ) ^ k := by rw [mul_pow, mul_pow]; ring
      have hexp : (2 * R * C) ^ k / (k.factorial : ℝ) ≤ Real.exp (2 * R * C) :=
        Real.pow_div_factorial_le_exp (2 * R * C) (by positivity) k
      calc ‖c (k + 1)‖ * (|x| ^ k / (k.factorial : ℝ))
          ≤ (M * C ^ (k + 1)) * (R ^ k / (k.factorial : ℝ)) :=
            mul_le_mul (hc (k + 1)) (by gcongr) (by positivity) (by positivity)
        _ = (M * C) * ((2 * R * C) ^ k / (k.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
            rw [hpow, pow_succ]
            simp only [mul_pow]
            ring
        _ ≤ M' * (1 / 2 : ℝ) ^ k := by
            dsimp only [M']
            gcongr
  have ht_mem : t ∈ Set.Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith [abs_nonneg t])
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := by simp [hR]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu_summ isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bound h0_mem (hsumm 0) ht_mem
  have hval : (∑' k : ℕ, g' k t) =
      ∑' k : ℕ, ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c (k + 1) := by
    have hsumm_g' : Summable (fun k : ℕ ↦ g' k t) :=
      Summable.of_norm_bounded hu_summ fun k ↦ hg'_bound k t ht_mem
    rw [hsumm_g'.tsum_eq_zero_add]
    simp [g']
  rwa [hval] at hderiv

/-! ### Theorem 4.18: Euler-to-Borel inclusion -/

private theorem one_add_posDef_isUnit {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) :
    (1 + P).PosDef ∧ IsUnit (1 + P) := by
  have h1P : (1 + P).PosDef := Matrix.PosDef.one.add hP
  exact ⟨h1P, h1P.isUnit⟩

private theorem one_add_pow_mul_eulerTransform {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℂ} (h1P : IsUnit (1 + P))
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    (1 + P) ^ (n + 1) * eulerTransform P A n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) • (P ^ (n - k) * A k) := by
  rw [eulerTransform_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul]
  congr 1
  have hdet : IsUnit (1 + P).det := (Matrix.isUnit_iff_isUnit_det _).mp h1P
  have hmul : (1 + P) * (1 + P)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + P) hdet
  have hmul' : (1 + P)⁻¹ * (1 + P) = 1 := Matrix.nonsing_inv_mul (1 + P) hdet
  have hcomm : Commute (1 + P) (1 + P)⁻¹ := by simp [Commute, SemiconjBy, hmul, hmul']
  have hpow : (1 + P) ^ (n + 1) * (1 + P)⁻¹ ^ (n + 1) = 1 := by
    rw [← hcomm.mul_pow, hmul, one_pow]
  calc (1 + P) ^ (n + 1) * ((1 + P)⁻¹ ^ (n + 1) * P ^ (n - k) * A k)
      = ((1 + P) ^ (n + 1) * (1 + P)⁻¹ ^ (n + 1)) * (P ^ (n - k) * A k) := by
        simp only [mul_assoc]
    _ = P ^ (n - k) * A k := by rw [hpow, one_mul]

private theorem eulerTransform_binomial_inversion {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℂ} (h1P : IsUnit (1 + P))
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    A n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) • ((-P) ^ (n - k) * ((1 + P) ^ (k + 1) * eulerTransform P A k)) := by
  have hinner : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) • ((-P) ^ (n - k) * ((1 + P) ^ (k + 1) * eulerTransform P A k)) =
      ∑ j ∈ Finset.range (n + 1),
        if j ≤ k then ((n.choose k * k.choose j : ℕ) : ℂ) •
          ((-P) ^ (n - k) * (P ^ (k - j) * A j)) else 0 := fun k hk ↦ by
    rw [one_add_pow_mul_eulerTransform h1P, Finset.mul_sum, Finset.smul_sum]
    have hsub : Finset.range (k + 1) = (Finset.range (n + 1)).filter (· ≤ k) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_filter]
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact ⟨fun hj ↦ ⟨lt_of_lt_of_le hj (Nat.succ_le_succ hk_le), Nat.lt_succ_iff.mp hj⟩,
        fun hj ↦ Nat.lt_succ_iff.mpr hj.2⟩
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hjk
    · rw [Matrix.mul_smul, smul_smul, ← Nat.cast_mul]
    · simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hterm_j : ∀ j ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.range (n + 1),
        if j ≤ k then ((n.choose k * k.choose j : ℕ) : ℂ) •
          ((-P) ^ (n - k) * (P ^ (k - j) * A j)) else 0) =
      if j = n then A n else 0 := fun j hj ↦ by
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfilt : (∑ k ∈ Finset.range (n + 1),
        if j ≤ k then ((n.choose k * k.choose j : ℕ) : ℂ) •
          ((-P) ^ (n - k) * (P ^ (k - j) * A j)) else 0) =
        ∑ k ∈ Finset.Ico j (n + 1),
          ((n.choose k * k.choose j : ℕ) : ℂ) • ((-P) ^ (n - k) * (P ^ (k - j) * A j)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      tauto
    rw [hfilt, Finset.sum_Ico_eq_sum_range]
    have hlen : n + 1 - j = n - j + 1 := by omega
    rw [hlen]
    have hsum_m :
        (∑ m ∈ Finset.range (n - j + 1),
          ((n.choose (j + m) * (j + m).choose j : ℕ) : ℂ) •
            ((-P) ^ (n - (j + m)) * (P ^ ((j + m) - j) * A j))) =
        (∑ m ∈ Finset.range (n - j + 1),
          ((n - j).choose m : ℂ) * (-1 : ℂ) ^ ((n - j) - m)) •
          ((n.choose j : ℂ) • (P ^ (n - j) * A j)) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hch : n.choose (j + m) * (j + m).choose j =
          n.choose j * (n - j).choose m := by
        have h1 := Nat.choose_mul (n := n) (k := j + m) (s := j) (Nat.le_add_right j m)
        rwa [Nat.add_sub_cancel_left] at h1
      have hneg : (-P) ^ (n - (j + m)) = (-1 : ℂ) ^ ((n - j) - m) • P ^ ((n - j) - m) := by
        rw [show n - (j + m) = (n - j) - m by omega, ← neg_one_smul ℂ P, smul_pow]
      rw [hch, Nat.add_sub_cancel_left, hneg, smul_mul_assoc, ← mul_assoc (P ^ ((n - j) - m)),
        ← pow_add, Nat.sub_add_cancel hm_le, smul_smul, smul_smul, Nat.cast_mul]
      congr 1
      ring
    rw [hsum_m]
    have hbin : (∑ m ∈ Finset.range (n - j + 1),
        ((n - j).choose m : ℂ) * (-1 : ℂ) ^ ((n - j) - m)) =
        (1 + (-1 : ℂ)) ^ (n - j) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [one_pow, one_mul, mul_comm]
    rw [hbin, add_neg_cancel]
    by_cases hjn : j = n
    · subst hjn
      simp
    · have hnz : n - j ≠ 0 := by omega
      simp [hjn, zero_pow hnz]
  rw [Finset.sum_congr rfl hterm_j, Finset.sum_ite_eq']
  simp

private theorem posDef_one_add_spectral {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) :
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (μ : Fin d → ℝ),
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ‖U‖ ≤ 1 ∧ ‖Uᴴ‖ ≤ 1 ∧ (∀ i, 1 < μ i) ∧
      (∀ m : ℕ, (1 + P) ^ m = U * Matrix.diagonal (fun i ↦ ((μ i : ℝ) : ℂ) ^ m) * Uᴴ) ∧
      (∀ x : ℝ, NormedSpace.exp ((-(x : ℂ)) • (1 + P)) =
        U * Matrix.diagonal (fun i ↦ ((Real.exp (-(x * μ i)) : ℝ) : ℂ)) * Uᴴ) := by
  let hH := hP.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU_mem : U ∈ unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.2
  have hU_mul_star : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hstar_mul_U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hU_norm : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      calc ‖U‖ * ‖U‖ = ‖Uᴴ * U‖ := (Matrix.l2_opNorm_conjTranspose_mul_self U).symm
        _ = ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ := by rw [hstar_mul_U]
        _ ≤ 1 := Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hUstar_norm : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hU_mul_star, hstar_mul_U⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU_mul_star
  let μ : Fin d → ℝ := fun i ↦ 1 + hH.eigenvalues i
  have hμ_gt : ∀ i, 1 < μ i := fun i ↦ by
    have hi := hP.eigenvalues_pos i
    dsimp only [μ]
    linarith
  have h1P_diag : 1 + P = U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by
    have hP_spec : P = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
      have hs := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
    have h1_diag : (1 : Matrix (Fin d) (Fin d) ℂ) =
        U * Matrix.diagonal (fun _ : Fin d ↦ (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU_mul_star]
    calc 1 + P
        = U * Matrix.diagonal (fun _ : Fin d ↦ (1 : ℂ)) * Uᴴ +
            U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ :=
          congrArg₂ (· + ·) h1_diag hP_spec
      _ = U * (Matrix.diagonal (fun _ : Fin d ↦ (1 : ℂ)) +
            Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by
          congr 2
          ext i j
          simp only [Matrix.add_apply, Matrix.diagonal_apply, μ, Complex.ofReal_add,
            Complex.ofReal_one]
          split_ifs <;> simp
  have h1P_pow : ∀ m : ℕ,
      (1 + P) ^ m = U * Matrix.diagonal (fun i ↦ ((μ i : ℝ) : ℂ) ^ m) * Uᴴ := fun m ↦ by
    induction m with
    | zero => simp [pow_zero, Matrix.diagonal_one, hU_mul_star]
    | succ m ih =>
      rw [pow_succ, ih, h1P_diag]
      have h1 : (U * Matrix.diagonal (fun i ↦ (μ i : ℂ) ^ m) * Uᴴ) *
          (U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) =
          U * (Matrix.diagonal (fun i ↦ (μ i : ℂ) ^ m) * (Uᴴ * U) *
            Matrix.diagonal (fun i ↦ (μ i : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      rw [h1, hstar_mul_U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      simp only [pow_succ]
  have hexp_diag : ∀ x : ℝ, NormedSpace.exp ((-(x : ℂ)) • (1 + P)) =
      U * Matrix.diagonal (fun i ↦ ((Real.exp (-(x * μ i)) : ℝ) : ℂ)) * Uᴴ := fun x ↦ by
    have hconj_arg : (-(x : ℂ)) • (1 + P) =
        U * Matrix.diagonal (fun i ↦ (-(x * μ i : ℝ) : ℂ)) * U⁻¹ := by
      rw [h1P_diag, hU_inv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      congr 2
      congr 1
      ext i
      simp [Complex.ofReal_mul]
    rw [hconj_arg, Matrix.exp_conj U _ hU_unit, matrix_exp_diagonal, hU_inv]
    congr 2
    congr 1
    ext i
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
  exact ⟨U, μ, hU_mul_star, hstar_mul_U, hU_norm, hUstar_norm, hμ_gt, h1P_pow, hexp_diag⟩

private theorem matrix_norm_exp_neg_one_add_posDef_tendsto {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) :
    Tendsto (fun x : ℝ ↦ NormedSpace.exp ((-(x : ℂ)) • (1 + P))) atTop (𝓝 0) := by
  obtain ⟨U, μ, _, _, hU_norm, hUstar_norm, hμ_gt, _, hexp_eq⟩ := posDef_one_add_spectral hP
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    Real.tendsto_exp_neg_atTop_nhds_zero (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [hexp_eq x]
  have hdiag : ‖Matrix.diagonal (fun i ↦ ((Real.exp (-(x * μ i)) : ℝ) : ℂ))‖ ≤
      Real.exp (-x) := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hle : x ≤ x * μ i := le_mul_of_one_le_right hx (hμ_gt i).le
    linarith
  calc ‖U * Matrix.diagonal (fun i ↦ ((Real.exp (-(x * μ i)) : ℝ) : ℂ)) * Uᴴ‖
      ≤ ‖U * Matrix.diagonal (fun i ↦ ((Real.exp (-(x * μ i)) : ℝ) : ℂ))‖ * ‖Uᴴ‖ :=
        norm_mul_le _ _
    _ ≤ (‖U‖ * ‖Matrix.diagonal (fun i ↦ ((Real.exp (-(x * μ i)) : ℝ) : ℂ))‖) * ‖Uᴴ‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * Real.exp (-x)) * 1 :=
        mul_le_mul (mul_le_mul hU_norm hdiag (norm_nonneg _) zero_le_one) hUstar_norm
          (norm_nonneg _) (by positivity)
    _ = Real.exp (-x) := by ring

private theorem weighted_posDef_series_tendsto_zero {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) (k_shift : ℕ)
    {B : ℕ → Matrix (Fin d) (Fin d) ℂ} (hB : Tendsto B atTop (𝓝 0)) :
    (∀ x : ℝ, Summable (fun n : ℕ ↦
      NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
        (((x ^ (n + k_shift) / ((n + k_shift).factorial : ℝ) : ℝ) : ℂ) •
          ((1 + P) ^ (n + k_shift) * B n)))) ∧
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ,
      NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
        (((x ^ (n + k_shift) / ((n + k_shift).factorial : ℝ) : ℝ) : ℂ) •
          ((1 + P) ^ (n + k_shift) * B n))) atTop (𝓝 0) := by
  obtain ⟨M_B, _, hM_B⟩ := exists_pos_norm_le_of_tendsto'' hB
  obtain ⟨U, μ, _, hstar_mul_U, hU_norm, hUstar_norm, hμ_gt, h1P_pow, hexp_diag⟩ :=
    posDef_one_add_spectral hP
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ zero_lt_one.trans (hμ_gt i)
  let w : Fin d → ℕ → ℝ → ℝ := fun i n x ↦
    Real.exp (-(x * μ i)) * (x * μ i) ^ (n + k_shift) / ((n + k_shift).factorial : ℝ)
  let W : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ := fun n x ↦
    NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
      (((x ^ (n + k_shift) / ((n + k_shift).factorial : ℝ) : ℝ) : ℂ) • (1 + P) ^ (n + k_shift))
  have hW_diag : ∀ n x, W n x = U * Matrix.diagonal (fun i ↦ ((w i n x : ℝ) : ℂ)) * Uᴴ :=
    fun n x ↦ by
      dsimp only [W]
      calc NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
            (((x ^ (n + k_shift) / ((n + k_shift).factorial : ℝ) : ℝ) : ℂ) •
              (1 + P) ^ (n + k_shift))
          = (((x ^ (n + k_shift) / ((n + k_shift).factorial : ℝ) : ℝ) : ℂ) •
              (U * (Matrix.diagonal (fun i ↦ ((Real.exp (-(x * μ i)) : ℝ) : ℂ)) *
                ((Uᴴ * U) * Matrix.diagonal (fun i ↦ ((μ i : ℝ) : ℂ) ^ (n + k_shift)))))) *
              Uᴴ := by
            rw [hexp_diag x, h1P_pow (n + k_shift)]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ ((w i n x : ℝ) : ℂ)) * Uᴴ := by
            rw [hstar_mul_U, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
              ← Matrix.mul_smul, ← Matrix.diagonal_smul]
            congr 2
            congr 1
            ext i
            simp only [Pi.smul_apply, smul_eq_mul, w, Complex.ofReal_div, Complex.ofReal_mul,
              Complex.ofReal_pow, Complex.ofReal_natCast]
            rw [mul_pow]
            ring
  have hterm_rew : ∀ (n : ℕ) (x : ℝ), NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
      (((x ^ (n + k_shift) / ((n + k_shift).factorial : ℝ) : ℝ) : ℂ) •
        ((1 + P) ^ (n + k_shift) * B n)) = W n x * B n := fun n x ↦ by
    dsimp only [W]
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hW_norm_le : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → ‖W n x‖ ≤ ∑ i : Fin d, w i n x := fun n x hx ↦ by
    rw [hW_diag n x]
    have hw_nn : ∀ i : Fin d, 0 ≤ w i n x := fun i ↦ by
      dsimp only [w]
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (mul_nonneg hx (hμ_pos i).le) _)) (Nat.cast_nonneg _)
    have hdiag_le : ‖Matrix.diagonal (fun i ↦ ((w i n x : ℝ) : ℂ))‖ ≤ ∑ i : Fin d, w i n x := by
      rw [Matrix.l2_opNorm_diagonal,
        pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ hw_nn i)]
      intro i
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn i)]
      exact Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_univ i)
    calc ‖U * Matrix.diagonal (fun i ↦ ((w i n x : ℝ) : ℂ)) * Uᴴ‖
        ≤ (‖U‖ * ‖Matrix.diagonal (fun i ↦ ((w i n x : ℝ) : ℂ))‖) * ‖Uᴴ‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1 * ∑ i : Fin d, w i n x) * 1 :=
          mul_le_mul (mul_le_mul hU_norm hdiag_le (norm_nonneg _) zero_le_one) hUstar_norm
            (norm_nonneg _) (mul_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hw_nn i))
      _ = ∑ i : Fin d, w i n x := by ring
  have hsumm : ∀ x : ℝ, Summable (fun n : ℕ ↦ W n x * B n) := fun x ↦ by
    have hbase : Summable (fun n : ℕ ↦
        (‖NormedSpace.exp ((-(x : ℂ)) • (1 + P))‖ * M_B) *
          ((|x| * ‖1 + P‖) ^ (n + k_shift) / ((n + k_shift).factorial : ℝ))) := by
      have hpow_s : Summable (fun n : ℕ ↦
          (‖NormedSpace.exp ((-(x : ℂ)) • (1 + P))‖ * M_B) *
            ((|x| * ‖1 + P‖) ^ n / (n.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial (|x| * ‖1 + P‖)).mul_left _
      exact (summable_nat_add_iff k_shift).mpr hpow_s
    refine Summable.of_norm_bounded hbase fun n ↦ ?_
    dsimp only [W]
    calc ‖NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
          (((x ^ (n + k_shift) / ((n + k_shift).factorial : ℝ) : ℝ) : ℂ) •
            (1 + P) ^ (n + k_shift)) * B n‖
        ≤ ‖NormedSpace.exp ((-(x : ℂ)) • (1 + P))‖ *
            ‖((x ^ (n + k_shift) / ((n + k_shift).factorial : ℝ) : ℝ) : ℂ) •
              (1 + P) ^ (n + k_shift)‖ * ‖B n‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖NormedSpace.exp ((-(x : ℂ)) • (1 + P))‖ *
            ((|x| ^ (n + k_shift) / ((n + k_shift).factorial : ℝ)) *
              ‖1 + P‖ ^ (n + k_shift)) * M_B := by
          rw [norm_coeff_smul_eq'', abs_div, abs_pow, Nat.abs_cast]
          refine mul_le_mul ?_ (hM_B n) (norm_nonneg _) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (norm_matrix_pow_le (1 + P) (n + k_shift))
            (by positivity)
      _ = (‖NormedSpace.exp ((-(x : ℂ)) • (1 + P))‖ * M_B) *
            ((|x| * ‖1 + P‖) ^ (n + k_shift) / ((n + k_shift).factorial : ℝ)) := by
          rw [mul_pow]; ring
  simp_rw [hterm_rew]
  refine ⟨hsumm, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB (ε / (2 * ((d : ℝ) + 1))) (by positivity)
  have hhead_lim : Tendsto (fun x : ℝ ↦
      ∑ n ∈ Finset.range N, (∑ i : Fin d, w i n x) * ‖B n‖) atTop (𝓝 0) := by
    have hw_lim : ∀ (i : Fin d) (n : ℕ), Tendsto (fun x : ℝ ↦ w i n x) atTop (𝓝 0) := fun i n ↦ by
      have hm_lim : Tendsto (fun x : ℝ ↦ x * μ i) atTop atTop :=
        tendsto_id.atTop_mul_const (hμ_pos i)
      have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + k_shift)).comp
        hm_lim).div_const ((n + k_shift).factorial : ℝ)
      rw [zero_div] at ht
      refine ht.congr fun x ↦ ?_
      dsimp only [Function.comp_def, w]
      ring
    simpa using tendsto_finsetSum (Finset.range N) fun n _ ↦
      (tendsto_finsetSum Finset.univ fun i _ ↦ hw_lim i n).mul_const ‖B n‖
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hhead_lim (ε / 2) (half_pos hε)
  refine ⟨max X₀ 0, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X₀ ≤ x := le_trans (le_max_left _ _) hx
  rw [dist_zero_right]
  have hnorm_summ : Summable (fun n : ℕ ↦ ‖W n x * B n‖) := (hsumm x).norm
  have htsum_split : ∑' n : ℕ, ‖W n x * B n‖ =
      (∑ n ∈ Finset.range N, ‖W n x * B n‖) + ∑' n : ℕ, ‖W (n + N) x * B (n + N)‖ :=
    (hnorm_summ.sum_add_tsum_nat_add N).symm
  have hhead_lt : ∑ n ∈ Finset.range N, ‖W n x * B n‖ < ε / 2 := by
    have hle : ∑ n ∈ Finset.range N, ‖W n x * B n‖ ≤
        ∑ n ∈ Finset.range N, (∑ i : Fin d, w i n x) * ‖B n‖ :=
      Finset.sum_le_sum fun n _ ↦
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hW_norm_le n x hx0) (norm_nonneg _))
    have hnn : 0 ≤ ∑ n ∈ Finset.range N, (∑ i : Fin d, w i n x) * ‖B n‖ := by
      refine Finset.sum_nonneg fun n _ ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦ ?_)
        (norm_nonneg _)
      dsimp only [w]
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (mul_nonneg hx0 (hμ_pos i).le) _)) (Nat.cast_nonneg _)
    have hd := hX₀ x hxX
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    linarith
  have hw_summ : ∀ i : Fin d, Summable (fun n : ℕ ↦ w i n x) := fun i ↦ by
    have hbase : Summable (fun n : ℕ ↦
        Real.exp (-(x * μ i)) * ((x * μ i) ^ (n + k_shift) / ((n + k_shift).factorial : ℝ))) :=
      ((summable_nat_add_iff k_shift).mpr (Real.summable_pow_div_factorial (x * μ i))).mul_left _
    refine hbase.congr fun n ↦ ?_
    dsimp only [w]
    ring
  have hw_tsum_le : ∀ i : Fin d, ∑' n : ℕ, w i n x ≤ 1 := fun i ↦ by
    have hpow_summ := Real.summable_pow_div_factorial (x * μ i)
    have hshift : (∑' n : ℕ, (x * μ i) ^ (n + k_shift) / ((n + k_shift).factorial : ℝ)) ≤
        Real.exp (x * μ i) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      dsimp only
      rw [← hpow_summ.sum_add_tsum_nat_add k_shift]
      refine le_add_of_nonneg_left (Finset.sum_nonneg fun m _ ↦ ?_)
      exact div_nonneg (pow_nonneg (mul_nonneg hx0 (hμ_pos i).le) _) (Nat.cast_nonneg _)
    have hrew : (∑' n : ℕ, w i n x) =
        Real.exp (-(x * μ i)) *
          ∑' n : ℕ, (x * μ i) ^ (n + k_shift) / ((n + k_shift).factorial : ℝ) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [w]
      ring
    rw [hrew]
    calc Real.exp (-(x * μ i)) *
          ∑' n : ℕ, (x * μ i) ^ (n + k_shift) / ((n + k_shift).factorial : ℝ)
        ≤ Real.exp (-(x * μ i)) * Real.exp (x * μ i) :=
          mul_le_mul_of_nonneg_left hshift (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have htail_le : ∑' n : ℕ, ‖W (n + N) x * B (n + N)‖ ≤ (d : ℝ) * (ε / (2 * ((d : ℝ) + 1))) := by
    have hw_sum_summ : Summable (fun n : ℕ ↦ ∑ i : Fin d, w i n x) :=
      summable_sum fun i _ ↦ hw_summ i
    have hshift_summ : Summable (fun n : ℕ ↦
        (∑ i : Fin d, w i (n + N) x) * (ε / (2 * ((d : ℝ) + 1)))) :=
      ((summable_nat_add_iff N).mpr hw_sum_summ).mul_right _
    have hterm_bd : ∀ n : ℕ, ‖W (n + N) x * B (n + N)‖ ≤
        (∑ i : Fin d, w i (n + N) x) * (ε / (2 * ((d : ℝ) + 1))) := fun n ↦ by
      have hdist := hN (n + N) (Nat.le_add_left N n)
      rw [dist_zero_right] at hdist
      refine (norm_mul_le _ _).trans (mul_le_mul (hW_norm_le (n + N) x hx0) hdist.le
        (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ ?_))
      dsimp only [w]
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (mul_nonneg hx0 (hμ_pos i).le) _)) (Nat.cast_nonneg _)
    have h1 := ((summable_nat_add_iff N).mpr hnorm_summ).tsum_le_tsum hterm_bd hshift_summ
    rw [tsum_mul_right] at h1
    have htail_w : (∑' n : ℕ, ∑ i : Fin d, w i (n + N) x) ≤ (d : ℝ) := by
      have hle_all : (∑' n : ℕ, ∑ i : Fin d, w i (n + N) x) ≤
          ∑' n : ℕ, ∑ i : Fin d, w i n x := by
        have hpos : ∀ n : ℕ, 0 ≤ ∑ i : Fin d, w i n x := fun n ↦
          Finset.sum_nonneg fun i _ ↦ by
            dsimp only [w]
            exact div_nonneg (mul_nonneg (Real.exp_pos _).le
              (pow_nonneg (mul_nonneg hx0 (hμ_pos i).le) _)) (Nat.cast_nonneg _)
        have hsplit := hw_sum_summ.sum_add_tsum_nat_add N
        linarith [Finset.sum_nonneg (s := Finset.range N) fun n _ ↦ hpos n]
      calc (∑' n : ℕ, ∑ i : Fin d, w i (n + N) x)
          ≤ ∑' n : ℕ, ∑ i : Fin d, w i n x := hle_all
        _ = ∑ i : Fin d, ∑' n : ℕ, w i n x := Summable.tsum_finsetSum fun i _ ↦ hw_summ i
        _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hw_tsum_le i
        _ = (d : ℝ) := by simp
    exact h1.trans (mul_le_mul_of_nonneg_right htail_w (by positivity))
  have htail_lt : (d : ℝ) * (ε / (2 * ((d : ℝ) + 1))) < ε / 2 := by
    have hfrac : (d : ℝ) / ((d : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    calc (d : ℝ) * (ε / (2 * ((d : ℝ) + 1)))
        = ((d : ℝ) / ((d : ℝ) + 1)) * (ε / 2) := by
          have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hd1]
      _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right hfrac (half_pos hε)
      _ = ε / 2 := one_mul _
  calc ‖∑' n : ℕ, W n x * B n‖
      ≤ ∑' n : ℕ, ‖W n x * B n‖ := norm_tsum_le_tsum_norm hnorm_summ
    _ = (∑ n ∈ Finset.range N, ‖W n x * B n‖) + ∑' n : ℕ, ‖W (n + N) x * B (n + N)‖ := htsum_split
    _ < ε / 2 + ε / 2 := add_lt_add hhead_lt (lt_of_le_of_lt htail_le htail_lt)
    _ = ε := add_halves ε

/-- **Theorem 4.18 (Euler summability implies weak and strong Borel summability)**:
if `P ≻ 0` and `∑ A_k` is `(E, P)`-summable to `S`, then `∑ A_k` is both weakly Borel summable
and strongly Borel summable to `S`. -/
theorem weakBorel_and_strongBorel_of_eulerSummable {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef)
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : EulerSummable P A S) :
    WeakBorelSummable A S ∧ StrongBorelSummable A S := by
  have hconv : ConvSummable (eulerTransform P A) S := eulerSummable_iff.mp hA
  let E : ℕ → Matrix (Fin d) (Fin d) ℂ := eulerTransform P A
  let Z : ℕ → Matrix (Fin d) (Fin d) ℂ := partialSum E
  have hZ_lim : Tendsto Z atTop (𝓝 S) := convSummable_iff.mp hconv
  have hE_lim : Tendsto E atTop (𝓝 0) := hconv.tendsto_zero
  obtain ⟨M_E, hM_E_pos, hM_E⟩ := exists_pos_norm_le_of_tendsto'' hE_lim
  obtain ⟨M_Z, hM_Z_pos, hM_Z⟩ := exists_pos_norm_le_of_tendsto'' hZ_lim
  obtain ⟨_, h1P_unit⟩ := one_add_posDef_isUnit hP
  have hA_bound : ∀ n : ℕ, ‖A n‖ ≤ (M_E * ‖1 + P‖) * (‖1 + P‖ + ‖P‖) ^ n := fun n ↦ by
    rw [eulerTransform_binomial_inversion h1P_unit A n]
    calc ‖∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) • ((-P) ^ (n - k) * ((1 + P) ^ (k + 1) * E k))‖
        ≤ ∑ k ∈ Finset.range (n + 1),
            ‖(n.choose k : ℂ) • ((-P) ^ (n - k) * ((1 + P) ^ (k + 1) * E k))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (‖P‖ ^ (n - k) * (‖1 + P‖ ^ (k + 1) * M_E)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc ‖(-P) ^ (n - k) * ((1 + P) ^ (k + 1) * E k)‖
              ≤ ‖(-P) ^ (n - k)‖ * (‖(1 + P) ^ (k + 1)‖ * ‖E k‖) :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ ‖P‖ ^ (n - k) * (‖1 + P‖ ^ (k + 1) * M_E) := by
                refine mul_le_mul ?_ (mul_le_mul (norm_matrix_pow_le _ _) (hM_E k)
                  (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
                simpa [norm_neg] using norm_matrix_pow_le (-P) (n - k)
      _ = (M_E * ‖1 + P‖) * (‖1 + P‖ + ‖P‖) ^ n := by
          rw [add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ]
          ring
  obtain ⟨hsumm_A, hderiv_A⟩ := hasDerivAt_powerSeries_expBound A (by positivity) (by positivity)
    hA_bound
  have hsb_eq : ∀ x : ℝ, strongBorelTransform A x =
      ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k := fun x ↦ by
    rw [strongBorelTransform_def]
    exact ConvSummable.hasSum_eq_convSum (hsumm_A x).hasSum
  have hsb_cont : Continuous (strongBorelTransform A) := by
    rw [show strongBorelTransform A = fun x ↦
        ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k from funext hsb_eq]
    exact Differentiable.continuous fun x ↦ (hderiv_A x).differentiableAt
  have hE_weighted := weighted_posDef_series_tendsto_zero hP 0 hE_lim
  have hZ_weighted := weighted_posDef_series_tendsto_zero hP 1 (by simpa using hZ_lim.sub_const S)
  have hsumm_BE : ∀ x : ℝ, Summable (fun n : ℕ ↦
      ((x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) • ((1 + P) ^ (n + 1) * E n)) := fun x ↦ by
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (|x| * ‖1 + P‖)).mul_left (M_E * ‖1 + P‖)) fun n ↦ ?_
    rw [norm_coeff_smul_eq'', abs_div, abs_pow, Nat.abs_cast,
      mul_comm (|x| ^ n / (n.factorial : ℝ))]
    calc ‖(1 + P) ^ (n + 1) * E n‖ * (|x| ^ n / (n.factorial : ℝ))
        ≤ (‖1 + P‖ ^ (n + 1) * M_E) * (|x| ^ n / (n.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (norm_mul_le _ _).trans (mul_le_mul (norm_matrix_pow_le _ _) (hM_E n)
            (norm_nonneg _) (by positivity))
      _ = (M_E * ‖1 + P‖) * ((|x| * ‖1 + P‖) ^ n / (n.factorial : ℝ)) := by
          rw [pow_succ, mul_pow]; ring
  have hcauchy : ∀ x : ℝ, NormedSpace.exp ((x : ℂ) • P) * strongBorelTransform A x =
      ∑' n : ℕ, ((x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) • ((1 + P) ^ (n + 1) * E n) := fun x ↦ by
    have hsumm_exp_norm : Summable (fun m : ℕ ↦
        ‖((x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) • P ^ m‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (Real.summable_pow_div_factorial (|x| * ‖P‖))
      rw [norm_coeff_smul_eq'', abs_div, abs_pow, Nat.abs_cast,
        mul_comm (|x| ^ m / (m.factorial : ℝ))]
      calc ‖P ^ m‖ * (|x| ^ m / (m.factorial : ℝ))
          ≤ ‖P‖ ^ m * (|x| ^ m / (m.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right (norm_matrix_pow_le _ _) (by positivity)
        _ = (|x| * ‖P‖) ^ m / (m.factorial : ℝ) := by rw [mul_pow]; ring
    have hsumm_A_norm : Summable (fun k : ℕ ↦ ‖((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((Real.summable_pow_div_factorial (|x| * (‖1 + P‖ + ‖P‖))).mul_left (M_E * ‖1 + P‖))
      rw [norm_coeff_smul_eq'', abs_div, abs_pow, Nat.abs_cast,
        mul_comm (|x| ^ k / (k.factorial : ℝ))]
      calc ‖A k‖ * (|x| ^ k / (k.factorial : ℝ))
          ≤ ((M_E * ‖1 + P‖) * (‖1 + P‖ + ‖P‖) ^ k) * (|x| ^ k / (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right (hA_bound k) (by positivity)
        _ = (M_E * ‖1 + P‖) * ((|x| * (‖1 + P‖ + ‖P‖)) ^ k / (k.factorial : ℝ)) := by
            rw [mul_pow]; ring
    rw [matrix_exp_smul_eq_tsum x P, hsb_eq x,
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsumm_exp_norm hsumm_A_norm]
    refine tsum_congr fun n ↦ ?_
    have hsum_ref : (∑ j ∈ Finset.range (n + 1),
        (((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ) • P ^ j) *
          (((x ^ (n - j) / ((n - j).factorial : ℝ) : ℝ) : ℂ) • A (n - j))) =
        ∑ k ∈ Finset.range (n + 1),
          (((x ^ (n - k) / ((n - k).factorial : ℝ) : ℝ) : ℂ) • P ^ (n - k)) *
            (((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k) := by
      rw [← Finset.sum_range_reflect (fun k ↦
        (((x ^ (n - k) / ((n - k).factorial : ℝ) : ℝ) : ℂ) • P ^ (n - k)) *
          (((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k)) (n + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjle]
    rw [hsum_ref, one_add_pow_mul_eulerTransform h1P_unit A n, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfac' : (x ^ (n - k) / ((n - k).factorial : ℝ)) * (x ^ k / (k.factorial : ℝ)) =
        (n.choose k : ℝ) * (x ^ n / (n.factorial : ℝ)) := by
      have h1 : (n.factorial : ℝ) =
          (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
      have hx_pow : x ^ n = x ^ (n - k) * x ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
      rw [hx_pow, h1]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)),
        Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne']
    have hpow_c :
        ((x ^ (n - k) / ((n - k).factorial : ℝ) : ℝ) : ℂ) *
          ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) =
        (n.choose k : ℂ) * ((x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hfac', Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [smul_mul_assoc, Matrix.mul_smul, smul_smul, hpow_c, mul_comm (n.choose k : ℂ),
      ← smul_smul]
  have hdecay_mid : ∀ x : ℝ, NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
        ∑' n : ℕ, ((x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) • ((1 + P) ^ (n + 1) * E n) =
      (1 + P) * ∑' n : ℕ, NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
        (((x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) • ((1 + P) ^ n * E n)) := fun x ↦ by
    have hcomm_1P : Commute (1 + P) (NormedSpace.exp ((-(x : ℂ)) • (1 + P))) :=
      ((Commute.refl (1 + P)).smul_right _).exp_right
    have hE0 : Summable (fun n : ℕ ↦ NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
        (((x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) • ((1 + P) ^ n * E n))) := by
      simpa only [add_zero] using hE_weighted.1 x
    rw [matrix_mul_tsum_left _ (hsumm_BE x), matrix_mul_tsum_left _ hE0]
    refine tsum_congr fun n ↦ ?_
    simp only [pow_succ', Matrix.mul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (NormedSpace.exp _), ← hcomm_1P.eq, Matrix.mul_assoc]
  have hsb_decay_eq : ∀ x : ℝ, ((Real.exp (-x) : ℝ) : ℂ) • strongBorelTransform A x =
      (1 + P) * ∑' n : ℕ, NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
        (((x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) • ((1 + P) ^ n * E n)) := fun x ↦ by
    have hcomm_exp : Commute ((-(x : ℂ)) • (1 + P)) ((x : ℂ) • P) :=
      ((Commute.add_left (Commute.one_left P) (Commute.refl P)).smul_left _).smul_right _
    have hadd_exp : (-(x : ℂ)) • (1 + P) + (x : ℂ) • P =
        (-(x : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [smul_add, neg_smul, neg_smul]
      abel
    have hprod_exp : NormedSpace.exp ((-(x : ℂ)) • (1 + P)) * NormedSpace.exp ((x : ℂ) • P) =
        ((Real.exp (-x) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [← Matrix.exp_add_of_commute _ _ hcomm_exp, hadd_exp, matrix_exp_ofReal_smul_one]
    have hmul_lhs : NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
        (NormedSpace.exp ((x : ℂ) • P) * strongBorelTransform A x) =
        ((Real.exp (-x) : ℝ) : ℂ) • strongBorelTransform A x := by
      rw [← mul_assoc, hprod_exp, smul_mul_assoc, one_mul]
    rw [← hmul_lhs, hcauchy x, hdecay_mid x]
  have hsb_tendsto_zero :
      Tendsto (fun x : ℝ ↦ ((Real.exp (-x) : ℝ) : ℂ) • strongBorelTransform A x) atTop (𝓝 0) := by
    simp_rw [hsb_decay_eq]
    simpa [add_zero] using tendsto_const_nhds.mul hE_weighted.2
  let c : ℕ → Matrix (Fin d) (Fin d) ℂ := fun k ↦
    if k = 0 then 0 else (1 + P) ^ k * Z (k - 1)
  have hc_bound : ∀ k : ℕ, ‖c k‖ ≤ M_Z * ‖1 + P‖ ^ k := fun k ↦ by
    cases k with
    | zero => simp only [c, ↓reduceIte, norm_zero, pow_zero, mul_one]; exact hM_Z_pos.le
    | succ k =>
      simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [mul_comm M_Z]
      exact (norm_mul_le _ _).trans (mul_le_mul (norm_matrix_pow_le _ _) (hM_Z k)
        (norm_nonneg _) (by positivity))
  obtain ⟨hsumm_c, hderiv_c⟩ := hasDerivAt_powerSeries_expBound c hM_Z_pos.le (norm_nonneg _)
    hc_bound
  let G : ℝ → Matrix (Fin d) (Fin d) ℂ := fun x ↦
    ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k
  let F : ℝ → Matrix (Fin d) (Fin d) ℂ := fun x ↦
    NormedSpace.exp ((-(x : ℂ)) • (1 + P)) * G x
  have hexp_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ NormedSpace.exp ((-(y : ℂ)) • (1 + P)))
      (-(1 + P) * NormedSpace.exp ((-(x : ℂ)) • (1 + P))) x := fun x ↦ by
    have hsmul_eq : ∀ y : ℝ, (-(y : ℂ)) • (1 + P) = y • (-(1 + P)) := fun y ↦ by
      ext a b
      simp [Matrix.smul_apply, Complex.real_smul]
      ring
    have heq : (fun y : ℝ ↦ NormedSpace.exp ((-(y : ℂ)) • (1 + P))) =
        fun y : ℝ ↦ NormedSpace.exp (y • (-(1 + P))) := funext fun y ↦ by rw [hsmul_eq y]
    rw [heq]
    have hd := hasDerivAt_exp_smul_const' (-(1 + P)) x
    refine hd.congr_deriv ?_
    rw [hsmul_eq x]
  have hF_deriv : ∀ x : ℝ,
      HasDerivAt F (((Real.exp (-x) : ℝ) : ℂ) • strongBorelTransform A x) x := fun x ↦ by
    have hd := (hexp_deriv x).mul (hderiv_c x)
    refine hd.congr_deriv ?_
    have hcomm_1P : Commute (1 + P) (NormedSpace.exp ((-(x : ℂ)) • (1 + P))) :=
      ((Commute.refl (1 + P)).smul_right _).exp_right
    have hc_shift : (∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c (k + 1)) -
        (1 + P) * G x =
        ∑' n : ℕ, ((x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) • ((1 + P) ^ (n + 1) * E n) := by
      have hsumm_c1 : Summable (fun k : ℕ ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c (k + 1)) :=
        by
          have hb : ∀ k : ℕ, ‖c (k + 1)‖ ≤ (M_Z * ‖1 + P‖) * ‖1 + P‖ ^ k := fun k ↦ by
            have h := hc_bound (k + 1)
            rw [pow_succ'] at h
            linarith [h]
          exact (hasDerivAt_powerSeries_expBound (fun k ↦ c (k + 1))
            (by positivity) (norm_nonneg _) hb).1 x
      have hsumm_1Pc : Summable (fun k : ℕ ↦
          ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • ((1 + P) * c k)) := by
        have hb : ∀ k : ℕ, ‖(1 + P) * c k‖ ≤ (‖1 + P‖ * M_Z) * ‖1 + P‖ ^ k := fun k ↦
          (norm_mul_le _ _).trans (by
            calc ‖1 + P‖ * ‖c k‖ ≤ ‖1 + P‖ * (M_Z * ‖1 + P‖ ^ k) :=
                  mul_le_mul_of_nonneg_left (hc_bound k) (norm_nonneg _)
              _ = (‖1 + P‖ * M_Z) * ‖1 + P‖ ^ k := by ring)
        exact (hasDerivAt_powerSeries_expBound (fun k ↦ (1 + P) * c k)
          (by positivity) (norm_nonneg _) hb).1 x
      have h1PG : (1 + P) * G x =
          ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • ((1 + P) * c k) := by
        dsimp only [G]
        rw [matrix_mul_tsum_left (1 + P) (hsumm_c x)]
        refine tsum_congr fun k ↦ ?_
        rw [Matrix.mul_smul]
      have h1PG_shift : (1 + P) * G x =
          ∑' k : ℕ, ((x ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) •
            ((1 + P) ^ (k + 2) * Z k) := by
        rw [h1PG, hsumm_1Pc.tsum_eq_zero_add]
        simp only [c, ↓reduceIte, mul_zero, smul_zero, zero_add]
        refine tsum_congr fun k ↦ ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          pow_succ', mul_assoc]
      have hc1_split : (∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c (k + 1)) =
          (1 + P) * Z 0 +
            ∑' k : ℕ, ((x ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) •
              ((1 + P) ^ (k + 2) * Z (k + 1)) := by
        rw [hsumm_c1.tsum_eq_zero_add]
        simp [c]
      have hsumm_Z1 : Summable (fun k : ℕ ↦
          ((x ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) •
            ((1 + P) ^ (k + 2) * Z (k + 1))) := by
        rw [← summable_nat_add_iff 1] at hsumm_c1
        refine hsumm_c1.congr fun k ↦ ?_
        simp [c]
      have hsumm_Z0 : Summable (fun k : ℕ ↦
          ((x ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) • ((1 + P) ^ (k + 2) * Z k)) := by
        rw [← summable_nat_add_iff 1] at hsumm_1Pc
        refine hsumm_1Pc.congr fun k ↦ ?_
        simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, pow_succ', mul_assoc]
      rw [hc1_split, h1PG_shift, add_sub_assoc, ← hsumm_Z1.tsum_sub hsumm_Z0,
        (hsumm_BE x).tsum_eq_zero_add]
      congr 1
      · simp [Z, partialSum_zero, E]
      · refine tsum_congr fun k ↦ ?_
        have hsub_eq : Z (k + 1) - Z k = E (k + 1) := by
          dsimp only [Z]
          rw [partialSum_succ, add_sub_cancel_left]
        rw [← smul_sub, ← mul_sub, hsub_eq]
    have hprod_deriv : (-(1 + P) * NormedSpace.exp ((-(x : ℂ)) • (1 + P))) * G x +
        NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
          ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c (k + 1) =
        NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
          ((∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c (k + 1)) - (1 + P) * G x) := by
      rw [neg_mul, neg_mul, hcomm_1P.eq, Matrix.mul_assoc, neg_add_eq_sub, mul_sub]
    rw [hprod_deriv, hc_shift, hdecay_mid x, ← hsb_decay_eq x]
  have hF0 : F 0 = 0 := by
    have hG0 : G 0 = 0 := by
      dsimp only [G]
      rw [(hsumm_c 0).tsum_eq_zero_add]
      have h0 : (((0 : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) : ℝ) : ℂ) • c 0 = 0 := by simp [c]
      have htail : (∑' k : ℕ, (((0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) •
          c (k + 1)) = 0 := by
        simp [zero_pow (Nat.succ_ne_zero _)]
      rw [h0, htail, add_zero]
    dsimp only [F]
    rw [hG0, mul_zero]
  have hint_eq : ∀ x : ℝ,
      ∫ t in (0 : ℝ)..x, ((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform A t = F x := fun x ↦ by
    have hcont_int : Continuous (fun t : ℝ ↦
        ((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform A t) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).smul hsb_cont
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      (hcont_int.intervalIntegrable 0 x), hF0, sub_zero]
  have hF_tendsto : Tendsto F atTop (𝓝 S) := by
    have hF_decomp : ∀ x : ℝ, F x - S =
        (∑' n : ℕ, NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
          (((x ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) •
            ((1 + P) ^ (n + 1) * (Z n - S)))) -
        NormedSpace.exp ((-(x : ℂ)) • (1 + P)) * S := fun x ↦ by
      have hpow_summ := (hasDerivAt_powerSeries_expBound (fun k ↦ (1 + P) ^ k)
        zero_le_one (norm_nonneg _) fun k ↦ by
          simpa using norm_matrix_pow_le (1 + P) k).1 x
      have hexp_1P : NormedSpace.exp ((x : ℂ) • (1 + P)) =
          ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (1 + P) ^ k :=
        matrix_exp_smul_eq_tsum x (1 + P)
      have hexp_S_sub : NormedSpace.exp ((x : ℂ) • (1 + P)) * S - S =
          ∑' n : ℕ, ((x ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) •
            ((1 + P) ^ (n + 1) * S) := by
        have h1 : NormedSpace.exp ((x : ℂ) • (1 + P)) - 1 =
            ∑' n : ℕ, ((x ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) • (1 + P) ^ (n + 1) := by
          rw [hexp_1P, hpow_summ.tsum_eq_zero_add]
          simp
        have hsumm_shift : Summable (fun n : ℕ ↦
            ((x ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) • (1 + P) ^ (n + 1)) :=
          (summable_nat_add_iff 1).mpr hpow_summ
        rw [← sub_one_mul, h1, matrix_tsum_mul_right hsumm_shift S]
        refine tsum_congr fun n ↦ ?_
        rw [smul_mul_assoc]
      have hG_shift : G x =
          ∑' n : ℕ, ((x ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) •
            ((1 + P) ^ (n + 1) * Z n) := by
        dsimp only [G]
        rw [(hsumm_c x).tsum_eq_zero_add]
        simp [c]
      have hsumm_GZ : Summable (fun n : ℕ ↦
          ((x ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) • ((1 + P) ^ (n + 1) * Z n)) := by
        have h := (summable_nat_add_iff 1).mpr (hsumm_c x)
        refine h.congr fun n ↦ ?_
        simp [c]
      have hsumm_GS : Summable (fun n : ℕ ↦
          ((x ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) • ((1 + P) ^ (n + 1) * S)) := by
        have h := (summable_nat_add_iff 1).mpr hpow_summ
        exact ((ContinuousLinearMap.mul ℂ (Matrix (Fin d) (Fin d) ℂ)).flip S).summable h |>.congr
          fun n ↦ by simp
      have hsumm_diff : Summable (fun n : ℕ ↦
          ((x ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) •
            ((1 + P) ^ (n + 1) * (Z n - S))) := by
        have h := hsumm_GZ.sub hsumm_GS
        refine h.congr fun n ↦ ?_
        rw [← smul_sub, ← mul_sub]
      have hmul_exp : NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
          (NormedSpace.exp ((x : ℂ) • (1 + P)) * S - S) =
          S - NormedSpace.exp ((-(x : ℂ)) • (1 + P)) * S := by
        have hneg : (-(x : ℂ)) • (1 + P) = -((x : ℂ) • (1 + P)) := neg_smul _ _
        rw [mul_sub, ← mul_assoc, hneg, Matrix.exp_neg_mul_exp, one_mul]
      calc F x - S
          = (F x - (S - NormedSpace.exp ((-(x : ℂ)) • (1 + P)) * S)) -
              NormedSpace.exp ((-(x : ℂ)) • (1 + P)) * S := by abel
        _ = (NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
              (G x - (NormedSpace.exp ((x : ℂ) • (1 + P)) * S - S))) -
              NormedSpace.exp ((-(x : ℂ)) • (1 + P)) * S := by
            dsimp only [F]
            rw [mul_sub, hmul_exp]
        _ = (NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
              ∑' n : ℕ, ((x ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) •
                ((1 + P) ^ (n + 1) * (Z n - S))) -
              NormedSpace.exp ((-(x : ℂ)) • (1 + P)) * S := by
            rw [hG_shift, hexp_S_sub, ← hsumm_GZ.tsum_sub hsumm_GS]
            congr 2
            refine tsum_congr fun n ↦ ?_
            rw [← smul_sub, ← mul_sub]
        _ = (∑' n : ℕ, NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
              (((x ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) •
                ((1 + P) ^ (n + 1) * (Z n - S)))) -
              NormedSpace.exp ((-(x : ℂ)) • (1 + P)) * S := by
            rw [matrix_mul_tsum_left _ hsumm_diff]
    have hdiff_lim : Tendsto (fun x : ℝ ↦ F x - S) atTop (𝓝 0) := by
      have heq : (fun x : ℝ ↦ F x - S) = fun x : ℝ ↦
          (∑' n : ℕ, NormedSpace.exp ((-(x : ℂ)) • (1 + P)) *
            (((x ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) •
              ((1 + P) ^ (n + 1) * (Z n - S)))) -
          NormedSpace.exp ((-(x : ℂ)) • (1 + P)) * S := funext hF_decomp
      rw [heq]
      simpa using hZ_weighted.2.sub
        ((matrix_norm_exp_neg_one_add_posDef_tendsto hP).mul_const S)
    simpa using hdiff_lim.add_const S
  have hSB : StrongBorelSummable A S := by
    rw [strongBorelSummable_iff]
    refine ⟨fun t _ ↦ ⟨_, ConvSummable.of_hasSum (hsumm_A t).hasSum⟩, ?_⟩
    exact hF_tendsto.congr fun x ↦ (hint_eq x).symm
  exact ⟨(weakBorelSummable_iff_of_strongBorelSummable hSB).mpr hsb_tendsto_zero, hSB⟩

end Papers.arxiv_2405_19713
