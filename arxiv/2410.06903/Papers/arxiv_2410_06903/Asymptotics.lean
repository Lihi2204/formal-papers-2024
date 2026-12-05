module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "On the restriction to
   unitarity for rational approximations to the exponential function", arXiv:2410.06903v1,
   https://arxiv.org/abs/2410.06903v1. Original paper copyright (c) 2024 Tobias Jawecki, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2410_06903.AsymptoticsUpper

import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Alternation
import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Basic
import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Remez
import PaperLib.NumericalAnalysis.Approximation.ExpRationalOrder
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Small-Frequency Asymptotic Error of Chebyshev and Unitary Best Rational Approximations

Small-frequency $\omega \to 0^+$ asymptotics of the Chebyshev best rational approximation error
$E_{n,\omega}^c$ and unitary best rational approximation error $E_{n,\omega}^u$ to
$z \mapsto \mathrm{e}^{\omega z}$ on $\mathrm{i}[-1, 1]$, showing that both errors share the
leading term
$$
\frac{2^{-2n} (n!)^2}{(2n)!\,(2n+1)!}\,\omega^{2n+1} + \mathcal{O}(\omega^{2n+2}),
$$
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_06903.asympErrorCoeff` (from `AsymptoticsUpper`),
  `Papers.arxiv_2410_06903.exists_unitaryError_le_asymp` (from `AsymptoticsUpper`),
  `Papers.arxiv_2410_06903.exists_asymp_le_chebyshevError`: quantitative small-frequency upper
  bound on $E_{n,\omega}^u$ and matching lower bound on $E_{n,\omega}^c$ via monic Chebyshev
  minimax optimality.
* `Papers.arxiv_2410_06903.chebyshevError_sub_asymp_isBigO`,
  `Papers.arxiv_2410_06903.unitaryError_sub_asymp_isBigO`,
  `Papers.arxiv_2410_06903.tendsto_chebyshevError_div_pow`,
  `Papers.arxiv_2410_06903.tendsto_unitaryError_div_pow`: $\mathcal{O}(\omega^{2n+2})$ asymptotic
  error formulas and normalized $\omega \to 0^+$ limits for $E_{n,\omega}^c$ and $E_{n,\omega}^u$.

## Source correspondence

`unitarityrestriction.tex`:
* Section 2 (`\label{prop:asymerr}`, `\label{eq:asymerr}`, lines 104–127): `asympErrorCoeff`,
  `exists_unitaryError_le_asymp`, `exists_asymp_le_chebyshevError`,
  `chebyshevError_sub_asymp_isBigO`, `unitaryError_sub_asymp_isBigO`,
  `tendsto_chebyshevError_div_pow`, `tendsto_unitaryError_div_pow`.
-/

public section

open scoped Nat Polynomial Topology

namespace Papers.arxiv_2410_06903

private noncomputable def realPartPoly (P : ℂ[X]) : ℝ[X] :=
  ∑ m ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff m).re * Polynomial.X ^ m

private lemma eval_realPartPoly (P : ℂ[X]) (x : ℝ) :
    (realPartPoly P).eval x = (P.eval (x : ℂ)).re := by
  rw [realPartPoly, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]

private noncomputable def truncExpComplex (M : ℕ) (a : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range M, Polynomial.C (a ^ j / (j ! : ℂ)) * Polynomial.X ^ j

private lemma coeff_truncExpComplex_of_lt {M j : ℕ} (hj : j < M) (a : ℂ) :
    (truncExpComplex M a).coeff j = a ^ j / (j ! : ℂ) := by
  rw [truncExpComplex, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hj)]

private lemma coeff_truncExpComplex_ge {M j : ℕ} (hj : M ≤ j) (a : ℂ) :
    (truncExpComplex M a).coeff j = 0 := by
  rw [truncExpComplex, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, ite_eq_right (by simpa [Finset.mem_range] using hj)]

private lemma natDegree_truncExpComplex_le (M : ℕ) (a : ℂ) :
    (truncExpComplex (M + 1) a).natDegree ≤ M := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le M, fun j hj ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ j).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩

private lemma eval_truncExpComplex (M : ℕ) (a w : ℂ) :
    (truncExpComplex M a).eval w = ∑ j ∈ Finset.range M, (a * w) ^ j / (j ! : ℂ) := by
  rw [truncExpComplex, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    mul_pow, div_mul_eq_mul_div]

private lemma coeff_mul_truncExpComplex_eq_exp {n : ℕ} (P : ℂ[X]) (a : ℂ) {m : ℕ}
    (hm : m ≤ 2 * n + 1) :
    (P * truncExpComplex (2 * n + 2) a).coeff m =
      PowerSeries.coeff m
        ((P : PowerSeries ℂ) * PowerSeries.rescale a (PowerSeries.exp ℂ)) := by
  rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hj : ij.2 < 2 * n + 2 :=
    lt_of_le_of_lt ((Nat.le_add_left ij.2 ij.1).trans (Finset.mem_antidiagonal.mp hij).le)
      (Nat.lt_succ_iff.mpr hm)
  rw [Polynomial.coeff_coe, coeff_truncExpComplex_of_lt hj, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

private lemma coeff_truncExpComplex_norm_le (M : ℕ) {a : ℂ} (ha : ‖a‖ ≤ 1) (k : ℕ) :
    ‖(truncExpComplex M a).coeff k‖ ≤ 1 := by
  by_cases hk : k < M
  · rw [coeff_truncExpComplex_of_lt hk, norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_one_of_le₀
      ((pow_le_one₀ (norm_nonneg a) ha).trans
        (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)))
      (by positivity)
  · rw [coeff_truncExpComplex_ge (Nat.le_of_not_lt hk), norm_zero]; exact zero_le_one

private lemma norm_coeff_mul_truncExpComplex_le {M : ℕ} {P : ℂ[X]} {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ j, ‖P.coeff j‖ ≤ B) {a : ℂ} (ha : ‖a‖ ≤ 1) (m : ℕ) :
    ‖(P * truncExpComplex M a).coeff m‖ ≤ (m + 1 : ℝ) * B := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ P.coeff i * (truncExpComplex M a).coeff j)]
  calc ‖∑ i ∈ Finset.range (m + 1), P.coeff i * (truncExpComplex M a).coeff (m - i)‖
      ≤ ∑ i ∈ Finset.range (m + 1), ‖P.coeff i * (truncExpComplex M a).coeff (m - i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (m + 1), B := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul]
        calc ‖P.coeff i‖ * ‖(truncExpComplex M a).coeff (m - i)‖
            ≤ B * 1 := mul_le_mul (hP i) (coeff_truncExpComplex_norm_le M ha (m - i))
              (norm_nonneg _) hB
          _ = B := mul_one B
    _ = (m + 1 : ℝ) * B := by simp

private lemma coeff_pade_antisym_le (n m : ℕ) (hm : m ≤ 2 * n) :
    PowerSeries.coeff m
      ((((Polynomial.padeExpNum n n).map (algebraMap ℚ ℂ) : ℂ[X]) : PowerSeries ℂ) *
          PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ) -
        (((Polynomial.padeExpDenom n n).map (algebraMap ℚ ℂ) : ℂ[X]) : PowerSeries ℂ) *
          PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ)) = 0 := by
  set p_n : ℂ[X] := (Polynomial.padeExpNum n n).map (algebraMap ℚ ℂ)
  set q_n : ℂ[X] := (Polynomial.padeExpDenom n n).map (algebraMap ℚ ℂ)
  have hid : (p_n : PowerSeries ℂ) * PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ) -
      (q_n : PowerSeries ℂ) * PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) =
      -((q_n : PowerSeries ℂ) * PowerSeries.exp ℂ - (p_n : PowerSeries ℂ)) *
        PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ) := by
    have hexp1 : PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) =
        PowerSeries.exp ℂ * PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ) := by
      have h0 : PowerSeries.rescale (1 : ℂ) (PowerSeries.exp ℂ) *
          PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ) =
          PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) := by
        rw [PowerSeries.exp_mul_exp_eq_exp_add]; congr 1; norm_num
      rw [PowerSeries.rescale_one, RingHom.id_apply] at h0
      exact h0.symm
    rw [hexp1]; ring
  rw [hid, neg_mul, map_neg, neg_eq_zero, PowerSeries.coeff_mul]
  exact Finset.sum_eq_zero fun ij hij ↦ by
    have hij_le : ij.1 ≤ 2 * n :=
      (Nat.le_add_right ij.1 ij.2).trans ((Finset.mem_antidiagonal.mp hij).le.trans hm)
    rw [coeff_padeExp_diag_field_le n ij.1 hij_le, zero_mul]

private lemma coeff_two_mul_add_one_pade_antisym (n : ℕ) :
    PowerSeries.coeff (2 * n + 1)
      ((((Polynomial.padeExpNum n n).map (algebraMap ℚ ℂ) : ℂ[X]) : PowerSeries ℂ) *
          PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ) -
        (((Polynomial.padeExpDenom n n).map (algebraMap ℚ ℂ) : ℂ[X]) : PowerSeries ℂ) *
          PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ)) =
      -((-1 : ℂ) ^ n * (padeDiagRemCoeff n : ℂ)) := by
  set p_n : ℂ[X] := (Polynomial.padeExpNum n n).map (algebraMap ℚ ℂ)
  set q_n : ℂ[X] := (Polynomial.padeExpDenom n n).map (algebraMap ℚ ℂ)
  have hid : (p_n : PowerSeries ℂ) * PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ) -
      (q_n : PowerSeries ℂ) * PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) =
      -((q_n : PowerSeries ℂ) * PowerSeries.exp ℂ - (p_n : PowerSeries ℂ)) *
        PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ) := by
    have hexp1 : PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) =
        PowerSeries.exp ℂ * PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ) := by
      have h0 : PowerSeries.rescale (1 : ℂ) (PowerSeries.exp ℂ) *
          PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ) =
          PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) := by
        rw [PowerSeries.exp_mul_exp_eq_exp_add]; congr 1; norm_num
      rw [PowerSeries.rescale_one, RingHom.id_apply] at h0
      exact h0.symm
    rw [hexp1]; ring
  rw [hid, neg_mul, map_neg, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i ((q_n : PowerSeries ℂ) * PowerSeries.exp ℂ - (p_n : PowerSeries ℂ)) *
        PowerSeries.coeff j (PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ))),
    Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
      have hi_le : i ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_padeExp_diag_field_le n i hi_le, zero_mul]]
  rw [zero_add, Nat.sub_self, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, mul_one,
    coeff_two_mul_add_one_padeExp_diag_field, padeDiagRemCoeff_def]
  push_cast; ring

/-- Quantitative small-frequency lower bound on the Chebyshev best rational approximation error:
$\text{asympErrorCoeff } n \cdot \omega^{2n+1} - C \omega^{2n+2} \le E_{n,\omega}^c$ for small
$\omega \ge 0$. -/
theorem exists_asymp_le_chebyshevError (n : ℕ) :
    ∃ C > 0, ∃ δ > 0, ∀ ω ∈ Set.Icc 0 δ,
      asympErrorCoeff n * ω ^ (2 * n + 1) - C * ω ^ (2 * n + 2) ≤ chebyshevError n ω := by
  obtain ⟨K_poly, hK_poly_pos, hK_poly⟩ := poly_coeff_bound_of_Icc (3 * n + 1)
  obtain ⟨K_pade, hK_pade_pos, hK_pade⟩ := pade_decomp_coeff_bound n
  obtain ⟨C_exp, hC_exp_pos, r_exp, hr_exp_pos, h_exp_rem⟩ :=
    asymp_exists_exp_sub_sum_le (2 * n + 2)
  set p_n : ℂ[X] := (Polynomial.padeExpNum n n).map (algebraMap ℚ ℂ)
  set q_n : ℂ[X] := (Polynomial.padeExpDenom n n).map (algebraMap ℚ ℂ)
  have hp_deg : p_n.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
      Polynomial.natDegree_padeExpNum]
  have hq_deg : q_n.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
      Polynomial.natDegree_padeExpDenom]
  set B_pq : ℝ := 1 +
    (∑ j ∈ Finset.range (n + 1), ‖p_n.coeff j‖) +
    (∑ j ∈ Finset.range (n + 1), ‖q_n.coeff j‖)
  have hB_pq_pos : 0 < B_pq := by positivity
  have hpn_coeff_le : ∀ j : ℕ, ‖p_n.coeff j‖ ≤ B_pq := fun j ↦ by
    by_cases hj : j ≤ n
    · have hle := Finset.single_le_sum (fun i _ ↦ norm_nonneg (p_n.coeff i))
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
      have hqnn : 0 ≤ ∑ i ∈ Finset.range (n + 1), ‖q_n.coeff i‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp [B_pq]; linarith
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; positivity
  have hqn_coeff_le : ∀ j : ℕ, ‖q_n.coeff j‖ ≤ B_pq := fun j ↦ by
    by_cases hj : j ≤ n
    · have hle := Finset.single_le_sum (fun i _ ↦ norm_nonneg (q_n.coeff i))
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
      have hpnn : 0 ≤ ∑ i ∈ Finset.range (n + 1), ‖p_n.coeff i‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp [B_pq]; linarith
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; positivity
  set M_H : ℝ := ((n : ℝ) + 1) * (asympErrorCoeff n + C_exp)
  have hM_H_pos : 0 < M_H := by have := asympErrorCoeff_pos n; positivity
  set C_0 : ℝ := K_pade * (K_poly * M_H)
  have hC_0_pos : 0 < C_0 := by positivity
  set C_coeff : ℝ := 2 * B_pq * C_0
  have hC_coeff_pos : 0 < C_coeff := by positivity
  set B_rat : ℝ := B_pq + 1
  have hB_rat_pos : 0 < B_rat := by positivity
  set C_lin : ℝ := (n : ℝ) * B_rat
  have hC_lin_nn : 0 ≤ C_lin := by positivity
  set C_Fδ : ℝ := 2 * ((2 * n + 2 : ℕ) : ℝ) * C_coeff
  have hC_Fδ_pos : 0 < C_Fδ := by positivity
  set C_tail_exp : ℝ := 2 * (((n : ℝ) + 1) * B_rat) * C_exp
  set C_tail_poly : ℝ := ((n : ℝ) + 1) * (2 * ((3 * n + 2 : ℕ) : ℝ) * B_rat)
  set C_tot : ℝ := C_lin * asympErrorCoeff n +
    (2 : ℝ)⁻¹ ^ (2 * n) * C_Fδ + C_tail_exp + C_tail_poly + 1
  have hC_tail_exp_nn : 0 ≤ C_tail_exp := by positivity
  have hC_tail_poly_nn : 0 ≤ C_tail_poly := by positivity
  have hC_tot_pos : 0 < C_tot := by
    have := asympErrorCoeff_pos n; dsimp [C_tot]; positivity
  set δ : ℝ := min 1 (min (r_exp / 2) (min ((2 * C_0 + 1)⁻¹)
    (min ((C_coeff + 1)⁻¹) ((2 * C_Fδ / padeDiagRemCoeff n + 1)⁻¹))))
  have hδ_pos : 0 < δ := by
    have hγ := padeDiagRemCoeff_pos n
    exact lt_min one_pos (lt_min (half_pos hr_exp_pos) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  refine ⟨C_tot, hC_tot_pos, δ, hδ_pos, fun ω hω ↦ ?_⟩
  have hω0 : 0 ≤ ω := hω.1
  have hω1 : ω ≤ 1 := hω.2.trans (min_le_left _ _)
  have hω_rexp : ω < r_exp :=
    (hω.2.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hr_exp_pos)
  have hω_C0 : ω ≤ (2 * C_0 + 1)⁻¹ :=
    hω.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hω_Ccoeff : ω ≤ (C_coeff + 1)⁻¹ :=
    hω.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hω_CFδ : ω ≤ (2 * C_Fδ / padeDiagRemCoeff n + 1)⁻¹ :=
    hω.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hC0_le : C_0 * ω ≤ 1 / 2 := by
    have hpos : (0 : ℝ) < 2 * C_0 + 1 := by positivity
    have h1 : (2 * C_0 + 1) * ω ≤ 1 := by
      calc (2 * C_0 + 1) * ω ≤ (2 * C_0 + 1) * (2 * C_0 + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hω_C0 hpos.le
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    linarith
  have hCcoeff_le : C_coeff * ω ≤ 1 := by
    have hpos : (0 : ℝ) < C_coeff + 1 := by positivity
    have h1 : (C_coeff + 1) * ω ≤ 1 := by
      calc (C_coeff + 1) * ω ≤ (C_coeff + 1) * (C_coeff + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hω_Ccoeff hpos.le
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    linarith
  have hCFδ_le : C_Fδ * ω ≤ padeDiagRemCoeff n / 2 := by
    have hγ := padeDiagRemCoeff_pos n
    have hpos : (0 : ℝ) < 2 * C_Fδ / padeDiagRemCoeff n + 1 := by positivity
    have h1 : (2 * C_Fδ / padeDiagRemCoeff n + 1) * ω ≤ 1 := by
      calc (2 * C_Fδ / padeDiagRemCoeff n + 1) * ω ≤
            (2 * C_Fδ / padeDiagRemCoeff n + 1) * (2 * C_Fδ / padeDiagRemCoeff n + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hω_CFδ hpos.le
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    have h2 : 2 * C_Fδ / padeDiagRemCoeff n * ω ≤ 1 := by linarith
    calc C_Fδ * ω = (padeDiagRemCoeff n / 2) * ((2 * C_Fδ / padeDiagRemCoeff n) * ω) := by
          field_simp [hγ.ne']
      _ ≤ (padeDiagRemCoeff n / 2) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = padeDiagRemCoeff n / 2 := mul_one _
  rcases eq_or_lt_of_le hω0 with rfl | hω_pos
  · simp
  · rw [le_chebyshevError_iff]; intro r hr_mem hp
    by_contra hlt_err; push Not at hlt_err
    set E : ℝ := imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z)
    have hE_lt_asymp : E < asympErrorCoeff n * ω ^ (2 * n + 1) := by
      have : 0 ≤ C_tot * ω ^ (2 * n + 2) := mul_nonneg hC_tot_pos.le (pow_nonneg hω0 _)
      linarith
    have hcont_err : ContinuousOn
        (fun x : ℝ ↦ ratEval r (Complex.I * (x : ℂ)) - expScaled ω (Complex.I * (x : ℂ)))
        (Set.Icc (-1 : ℝ) 1) := by
      have hexp : ContinuousOn (expScaled ω) imagUnitIcc := by
        rw [show expScaled ω = fun z : ℂ ↦ Complex.exp ((ω : ℂ) * z) from
          funext (expScaled_apply ω)]
        exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      exact (hp.continuousOn_ratEval.sub hexp).comp
        (continuous_const.mul Complex.continuous_ofReal).continuousOn
        (fun x hx ↦ mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩)
    have h_err_pt : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖ratEval r (Complex.I * (x : ℂ)) - expScaled ω (Complex.I * (x : ℂ))‖ ≤ E :=
      (imagUniformNorm_le_iff (g := fun z ↦ ratEval r z - expScaled ω z) hcont_err).mp le_rfl
    have h_err_asymp : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖ratEval r (Complex.I * (x : ℂ)) - expScaled ω (Complex.I * (x : ℂ))‖ ≤
          asympErrorCoeff n * ω ^ (2 * n + 1) := fun x hx ↦
      (h_err_pt x hx).trans hE_lt_asymp.le
    obtain ⟨hr_num_deg, hr_den_deg⟩ := mem_ratApproxClass_iff.mp hr_mem
    set ω_inv_c : ℂ := ((ω⁻¹ : ℝ) : ℂ)
    set ω_c : ℂ := (ω : ℂ)
    have hωc_ne : ω_c ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
    have hωinvc_ne : ω_inv_c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hω_pos.ne')
    set a_w : ℂ[X] := r.num.comp (Polynomial.C ω_inv_c * Polynomial.X)
    set b_w : ℂ[X] := r.denom.comp (Polynomial.C ω_inv_c * Polynomial.X)
    have ha_w_deg : a_w.natDegree ≤ n := by
      have hlin : (Polynomial.C ω_inv_c * Polynomial.X).natDegree ≤ 1 := by
        simpa using Polynomial.natDegree_C_mul_le ω_inv_c Polynomial.X
      rw [Polynomial.natDegree_comp]
      exact (Nat.mul_le_mul_left _ hlin).trans (by omega)
    have hb_w_deg : b_w.natDegree ≤ n := by
      have hlin : (Polynomial.C ω_inv_c * Polynomial.X).natDegree ≤ 1 := by
        simpa using Polynomial.natDegree_C_mul_le ω_inv_c Polynomial.X
      rw [Polynomial.natDegree_comp]
      exact (Nat.mul_le_mul_left _ hlin).trans (by omega)
    have hb_w_ne : b_w ≠ 0 := fun h0 ↦ by
      have hev0 := congrArg (Polynomial.eval 0) h0
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero,
        Polynomial.eval_zero] at hev0
      exact (isPoleFreeOn_iff.mp hp) 0
        (mem_imagUnitIcc_iff.mpr ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩) hev0
    obtain ⟨m₀, hm₀_mem, hm₀_max⟩ :=
      Finset.exists_max_image (Finset.range (n + 1)) (fun j ↦ ‖b_w.coeff j‖)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    have hm₀_le : m₀ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₀_mem)
    set s : ℝ := ‖b_w.coeff m₀‖
    have hs_pos : 0 < s := by
      by_contra hs_le; push Not at hs_le
      have hle0 : ∀ j ∈ Finset.range (n + 1), ‖b_w.coeff j‖ = 0 := fun j hj ↦
        le_antisymm ((hm₀_max j hj).trans hs_le) (norm_nonneg _)
      have hb0 : b_w = 0 := by
        ext j
        by_cases hj : j ≤ n
        · exact norm_eq_zero.mp (hle0 j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)))
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hb_w_deg.trans_lt (by omega))
      exact hb_w_ne hb0
    set P_tilde : ℂ[X] := Polynomial.C ((s⁻¹ : ℝ) : ℂ) * a_w
    set Q_tilde : ℂ[X] := Polynomial.C ((s⁻¹ : ℝ) : ℂ) * b_w
    have hP_tilde_deg : P_tilde.natDegree ≤ n :=
      (Polynomial.natDegree_C_mul_le _ _).trans ha_w_deg
    have hQ_tilde_deg : Q_tilde.natDegree ≤ n :=
      (Polynomial.natDegree_C_mul_le _ _).trans hb_w_deg
    have hQ_tilde_coeff : ∀ j, ‖Q_tilde.coeff j‖ ≤ 1 := fun j ↦ by
      rw [Polynomial.coeff_C_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      by_cases hj : j ≤ n
      · calc s⁻¹ * ‖b_w.coeff j‖ ≤ s⁻¹ * s :=
              mul_le_mul_of_nonneg_left
                (hm₀_max j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)))
                (inv_nonneg.mpr hs_pos.le)
          _ = 1 := inv_mul_cancel₀ hs_pos.ne'
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hb_w_deg.trans_lt (by omega)), norm_zero,
          mul_zero]; exact zero_le_one
    have hQ_tilde_m0 : ‖Q_tilde.coeff m₀‖ = 1 := by
      rw [Polynomial.coeff_C_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      exact inv_mul_cancel₀ hs_pos.ne'
    have hQ_tilde_eval_le : ∀ w : ℂ, ‖w‖ ≤ ω → ‖Q_tilde.eval w‖ ≤ (n : ℝ) + 1 := fun w hw ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_tilde_deg)]
      calc ‖∑ j ∈ Finset.range (n + 1), Q_tilde.coeff j * w ^ j‖
          ≤ ∑ j ∈ Finset.range (n + 1), ‖Q_tilde.coeff j * w ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, norm_pow]
            calc ‖Q_tilde.coeff j‖ * ‖w‖ ^ j ≤ 1 * 1 :=
                  mul_le_mul (hQ_tilde_coeff j) (pow_le_one₀ (norm_nonneg w) (hw.trans hω1))
                    (pow_nonneg (norm_nonneg w) j) zero_le_one
              _ = 1 := mul_one 1
        _ = (n : ℝ) + 1 := by simp
    have hPQ_rat : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
        Q_tilde.eval (Complex.I * ω_c * (x : ℂ)) ≠ 0 ∧
        P_tilde.eval (Complex.I * ω_c * (x : ℂ)) / Q_tilde.eval (Complex.I * ω_c * (x : ℂ)) =
          ratEval r (Complex.I * (x : ℂ)) := fun x hx ↦ by
      have harg : ω_inv_c * (Complex.I * ω_c * (x : ℂ)) = Complex.I * (x : ℂ) := by
        dsimp [ω_inv_c, ω_c]; push_cast
        have : (ω⁻¹ : ℂ) * (ω : ℂ) = 1 := by
          norm_cast; exact inv_mul_cancel₀ hω_pos.ne'
        linear_combination (Complex.I * (x : ℂ)) * this
      have hb_eq : b_w.eval (Complex.I * ω_c * (x : ℂ)) = r.denom.eval (Complex.I * (x : ℂ)) := by
        simp only [b_w, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, harg]
      have ha_eq : a_w.eval (Complex.I * ω_c * (x : ℂ)) = r.num.eval (Complex.I * (x : ℂ)) := by
        simp only [a_w, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, harg]
      have hden_ne : r.denom.eval (Complex.I * (x : ℂ)) ≠ 0 :=
        (isPoleFreeOn_iff.mp hp) (Complex.I * (x : ℂ)) (mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩)
      have hs_ne : ((s⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hs_pos.ne')
      have hQ_ne : Q_tilde.eval (Complex.I * ω_c * (x : ℂ)) ≠ 0 := by
        rw [Polynomial.eval_mul, Polynomial.eval_C, hb_eq]
        exact mul_ne_zero hs_ne hden_ne
      refine ⟨hQ_ne, ?_⟩
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, ha_eq,
        hb_eq, mul_div_mul_left _ _ hs_ne, ratEval_eq_eval_div]
    set T_1 : ℂ[X] := truncExpComplex (2 * n + 2) 1
    set H_tilde : ℂ[X] :=
      (P_tilde - Q_tilde * T_1).comp (Polynomial.C (Complex.I * ω_c) * Polynomial.X)
    have hH_tilde_deg : H_tilde.natDegree ≤ 3 * n + 1 := by
      rw [Polynomial.natDegree_comp]
      have hT1_deg : T_1.natDegree ≤ 2 * n + 1 := natDegree_truncExpComplex_le (2 * n + 1) 1
      have hsub_deg : (P_tilde - Q_tilde * T_1).natDegree ≤ 3 * n + 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hP_tilde_deg.trans (by omega))
          (Polynomial.natDegree_mul_le.trans (by omega)))
      have hlin_deg : (Polynomial.C (Complex.I * ω_c) * Polynomial.X).natDegree ≤ 1 := by
        simpa using Polynomial.natDegree_C_mul_le (Complex.I * ω_c) Polynomial.X
      exact (Nat.mul_le_mul_left _ hlin_deg).trans (by omega)
    have hH_tilde_bound : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖H_tilde.eval (x : ℂ)‖ ≤ M_H * ω ^ (2 * n + 1) := fun x hx ↦ by
      set w : ℂ := Complex.I * ω_c * (x : ℂ)
      have hw_norm : ‖w‖ ≤ ω := by
        dsimp [w, ω_c]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hω0, Real.norm_eq_abs]
        exact mul_le_of_le_one_right hω0 (abs_le.mpr hx)
      have hH_eq : H_tilde.eval (x : ℂ) = P_tilde.eval w - Q_tilde.eval w * T_1.eval w := by
        simp [H_tilde, w, mul_assoc]
      have hPQ_diff : P_tilde.eval w - Q_tilde.eval w * Complex.exp w =
          Q_tilde.eval w *
            (ratEval r (Complex.I * (x : ℂ)) - expScaled ω (Complex.I * (x : ℂ))) := by
        have ⟨_, hr_eq⟩ := hPQ_rat x hx
        have hexp_eq : Complex.exp w = expScaled ω (Complex.I * (x : ℂ)) := by
          rw [expScaled_apply]; congr 1; dsimp [w, ω_c]; ring
        rw [mul_sub, ← hr_eq, mul_div_cancel₀ _ (hPQ_rat x hx).1, hexp_eq]
      have hT1_eval : T_1.eval w = ∑ j ∈ Finset.range (2 * n + 2), w ^ j / (j ! : ℂ) := by
        simp [T_1, eval_truncExpComplex]
      have hw_lt : ‖w‖ < r_exp := hw_norm.trans_lt hω_rexp
      have hexp_tail := (h_exp_rem w hw_lt).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_norm _) hC_exp_pos.le)
      have hsplit : H_tilde.eval (x : ℂ) =
          (P_tilde.eval w - Q_tilde.eval w * Complex.exp w) +
            Q_tilde.eval w * (Complex.exp w - T_1.eval w) := by rw [hH_eq]; ring
      rw [hsplit]
      calc ‖(P_tilde.eval w - Q_tilde.eval w * Complex.exp w) +
              Q_tilde.eval w * (Complex.exp w - T_1.eval w)‖
          ≤ ‖Q_tilde.eval w *
                (ratEval r (Complex.I * (x : ℂ)) - expScaled ω (Complex.I * (x : ℂ)))‖ +
              ‖Q_tilde.eval w * (Complex.exp w - T_1.eval w)‖ := by
            rw [← hPQ_diff]; exact norm_add_le _ _
        _ ≤ ((n : ℝ) + 1) * (asympErrorCoeff n * ω ^ (2 * n + 1)) +
              ((n : ℝ) + 1) * (C_exp * ω ^ (2 * n + 2)) := by
            rw [norm_mul, norm_mul, hT1_eval]
            exact add_le_add
              (mul_le_mul (hQ_tilde_eval_le w hw_norm) (h_err_asymp x hx) (norm_nonneg _)
                (by positivity))
              (mul_le_mul (hQ_tilde_eval_le w hw_norm) hexp_tail (norm_nonneg _) (by positivity))
        _ ≤ ((n : ℝ) + 1) * (asympErrorCoeff n * ω ^ (2 * n + 1)) +
              ((n : ℝ) + 1) * (C_exp * ω ^ (2 * n + 1)) := by
            have hpow : ω ^ (2 * n + 2) ≤ ω ^ (2 * n + 1) := by
              rw [pow_succ _ (2 * n + 1)]
              exact mul_le_of_le_one_right (pow_nonneg hω0 _) hω1
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow hC_exp_pos.le) (by positivity))
        _ = M_H * ω ^ (2 * n + 1) := by dsimp [M_H]; ring
    have hPQ_ser : ∀ m ≤ 2 * n,
        ‖PowerSeries.coeff m ((P_tilde : PowerSeries ℂ) -
          (Q_tilde : PowerSeries ℂ) * PowerSeries.exp ℂ)‖ ≤ K_poly * M_H * ω := fun m hm ↦ by
      have hc := hK_poly H_tilde (M_H * ω ^ (2 * n + 1)) (by positivity) hH_tilde_deg
        hH_tilde_bound m (by omega)
      have hH_coeff : H_tilde.coeff m =
          (Complex.I * ω_c) ^ m * (P_tilde - Q_tilde * T_1).coeff m := by
        dsimp only [H_tilde]; rw [Polynomial.comp_C_mul_X_coeff, mul_comm]
      have hIω_norm : ‖(Complex.I * ω_c) ^ m‖ = ω ^ m := by
        rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hω0]
      have hT1_eq : (P_tilde - Q_tilde * T_1).coeff m =
          PowerSeries.coeff m ((P_tilde : PowerSeries ℂ) -
            (Q_tilde : PowerSeries ℂ) * PowerSeries.exp ℂ) := by
        have h1 := coeff_mul_truncExpComplex_eq_exp Q_tilde 1 (by omega : m ≤ 2 * n + 1)
        rw [PowerSeries.rescale_one, RingHom.id_apply] at h1
        rw [Polynomial.coeff_sub, map_sub, Polynomial.coeff_coe, h1]
      rw [hH_coeff, norm_mul, hIω_norm, hT1_eq] at hc
      have hpow_le : ω ^ (2 * n + 1) = ω ^ m * ω ^ (2 * n + 1 - m) := by
        rw [← pow_add]; congr 1; omega
      have hdiv : ‖PowerSeries.coeff m ((P_tilde : PowerSeries ℂ) -
            (Q_tilde : PowerSeries ℂ) * PowerSeries.exp ℂ)‖ ≤
          K_poly * M_H * ω ^ (2 * n + 1 - m) := by
        have hpos_m : 0 < ω ^ m := pow_pos hω_pos m
        rw [← mul_le_mul_iff_left₀ hpos_m]
        calc ‖PowerSeries.coeff m ((P_tilde : PowerSeries ℂ) -
                (Q_tilde : PowerSeries ℂ) * PowerSeries.exp ℂ)‖ * ω ^ m
            = ω ^ m * ‖PowerSeries.coeff m ((P_tilde : PowerSeries ℂ) -
                (Q_tilde : PowerSeries ℂ) * PowerSeries.exp ℂ)‖ := mul_comm _ _
          _ ≤ K_poly * (M_H * ω ^ (2 * n + 1)) := hc
          _ = ω ^ m * (K_poly * M_H * ω ^ (2 * n + 1 - m)) := by rw [hpow_le]; ring
          _ = K_poly * M_H * ω ^ (2 * n + 1 - m) * ω ^ m := by ring
      have hrem_pow : ω ^ (2 * n + 1 - m) ≤ ω := by
        have h1 : 1 ≤ 2 * n + 1 - m := by omega
        calc ω ^ (2 * n + 1 - m) ≤ ω ^ 1 := pow_le_pow_of_le_one hω0 hω1 h1
          _ = ω := pow_one ω
      exact hdiv.trans (mul_le_mul_of_nonneg_left hrem_pow (by positivity))
    set q₀ : ℂ := Q_tilde.eval 0
    have hAB_prime := hK_pade (P_tilde - Polynomial.C q₀ * p_n) (Q_tilde - Polynomial.C q₀ * q_n)
      (K_poly * M_H * ω) (by positivity)
      ((Polynomial.natDegree_sub_le _ _).trans (max_le hP_tilde_deg
        ((Polynomial.natDegree_C_mul_le _ _).trans hp_deg.le)))
      ((Polynomial.natDegree_sub_le _ _).trans (max_le hQ_tilde_deg
        ((Polynomial.natDegree_C_mul_le _ _).trans hq_deg.le)))
      (by simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, q₀]
          have hq0 : q_n.eval 0 = 1 := by
            rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
              Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_zero_padeExpDenom, map_one]
          rw [hq0, mul_one, sub_self])
      (fun m hm ↦ by
        have hser : ((P_tilde - Polynomial.C q₀ * p_n : ℂ[X]) : PowerSeries ℂ) -
            ((Q_tilde - Polynomial.C q₀ * q_n : ℂ[X]) : PowerSeries ℂ) * PowerSeries.exp ℂ =
            ((P_tilde : PowerSeries ℂ) - (Q_tilde : PowerSeries ℂ) * PowerSeries.exp ℂ) +
              (Polynomial.C q₀ : PowerSeries ℂ) *
                ((q_n : PowerSeries ℂ) * PowerSeries.exp ℂ - (p_n : PowerSeries ℂ)) := by
          simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C]; ring
        rw [hser, map_add, Polynomial.coe_C, PowerSeries.coeff_C_mul,
          coeff_padeExp_diag_field_le n m hm, mul_zero, add_zero]
        exact hPQ_ser m hm)
    have hq0_lower : 1 / (2 * B_pq) ≤ ‖q₀‖ := by
      have hm0 := hAB_prime.2 m₀
      have hC0m : K_pade * (K_poly * M_H * ω) ≤ 1 / 2 := by
        calc K_pade * (K_poly * M_H * ω) = C_0 * ω := by dsimp [C_0]; ring
          _ ≤ 1 / 2 := hC0_le
      have hdiff_le : ‖Q_tilde.coeff m₀ - q₀ * q_n.coeff m₀‖ ≤ 1 / 2 := by
        simpa [Polynomial.coeff_sub, Polynomial.coeff_C_mul] using hm0.trans hC0m
      have htri : 1 ≤ ‖q₀‖ * ‖q_n.coeff m₀‖ + 1 / 2 := by
        calc 1 = ‖Q_tilde.coeff m₀‖ := hQ_tilde_m0.symm
          _ = ‖(Q_tilde.coeff m₀ - q₀ * q_n.coeff m₀) + q₀ * q_n.coeff m₀‖ := by ring_nf
          _ ≤ ‖Q_tilde.coeff m₀ - q₀ * q_n.coeff m₀‖ + ‖q₀ * q_n.coeff m₀‖ := norm_add_le _ _
          _ ≤ 1 / 2 + ‖q₀‖ * ‖q_n.coeff m₀‖ := by rw [norm_mul]; linarith only [hdiff_le]
          _ = ‖q₀‖ * ‖q_n.coeff m₀‖ + 1 / 2 := add_comm _ _
      have hbn : ‖q₀‖ * ‖q_n.coeff m₀‖ ≤ ‖q₀‖ * B_pq :=
        mul_le_mul_of_nonneg_left (hqn_coeff_le m₀) (norm_nonneg _)
      rw [div_le_iff₀ (by positivity)]
      linarith only [htri, hbn]
    have hq0_ne : q₀ ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) hq0_lower).ne'
    have hq0_inv_le : ‖q₀‖⁻¹ ≤ 2 * B_pq := by
      rw [inv_le_comm₀ (norm_pos_iff.mpr hq0_ne) (by positivity)]
      simpa [one_div] using hq0_lower
    set A : ℂ[X] := Polynomial.C q₀⁻¹ * P_tilde
    set B : ℂ[X] := Polynomial.C q₀⁻¹ * Q_tilde
    have hA_deg : A.natDegree ≤ n := (Polynomial.natDegree_C_mul_le _ _).trans hP_tilde_deg
    have hB_deg : B.natDegree ≤ n := (Polynomial.natDegree_C_mul_le _ _).trans hQ_tilde_deg
    have hB_zero : B.eval 0 = 1 := by
      rw [Polynomial.eval_mul, Polynomial.eval_C]; exact inv_mul_cancel₀ hq0_ne
    have hA_close : ∀ j, ‖A.coeff j - p_n.coeff j‖ ≤ C_coeff * ω := fun j ↦ by
      have hid : A.coeff j - p_n.coeff j = q₀⁻¹ * (P_tilde - Polynomial.C q₀ * p_n).coeff j := by
        have hA_j : A.coeff j = q₀⁻¹ * P_tilde.coeff j := Polynomial.coeff_C_mul P_tilde
        have hqp_j : (Polynomial.C q₀ * p_n).coeff j = q₀ * p_n.coeff j :=
          Polynomial.coeff_C_mul p_n
        rw [hA_j, Polynomial.coeff_sub, hqp_j, mul_sub, ← mul_assoc, inv_mul_cancel₀ hq0_ne,
          one_mul]
      rw [hid, norm_mul, norm_inv]
      have h1 : ‖(P_tilde - Polynomial.C q₀ * p_n).coeff j‖ ≤ C_0 * ω :=
        (hAB_prime.1 j).trans (by dsimp [C_0]; exact le_of_eq (by ring))
      calc ‖q₀‖⁻¹ * ‖(P_tilde - Polynomial.C q₀ * p_n).coeff j‖
          ≤ (2 * B_pq) * (C_0 * ω) := mul_le_mul hq0_inv_le h1 (norm_nonneg _) (by positivity)
        _ = C_coeff * ω := by dsimp [C_coeff]; ring
    have hB_close : ∀ j, ‖B.coeff j - q_n.coeff j‖ ≤ C_coeff * ω := fun j ↦ by
      have hid : B.coeff j - q_n.coeff j = q₀⁻¹ * (Q_tilde - Polynomial.C q₀ * q_n).coeff j := by
        have hB_j : B.coeff j = q₀⁻¹ * Q_tilde.coeff j := Polynomial.coeff_C_mul Q_tilde
        have hqq_j : (Polynomial.C q₀ * q_n).coeff j = q₀ * q_n.coeff j :=
          Polynomial.coeff_C_mul q_n
        rw [hB_j, Polynomial.coeff_sub, hqq_j, mul_sub, ← mul_assoc, inv_mul_cancel₀ hq0_ne,
          one_mul]
      rw [hid, norm_mul, norm_inv]
      have h1 : ‖(Q_tilde - Polynomial.C q₀ * q_n).coeff j‖ ≤ C_0 * ω :=
        (hAB_prime.2 j).trans (by dsimp [C_0]; exact le_of_eq (by ring))
      calc ‖q₀‖⁻¹ * ‖(Q_tilde - Polynomial.C q₀ * q_n).coeff j‖
          ≤ (2 * B_pq) * (C_0 * ω) := mul_le_mul hq0_inv_le h1 (norm_nonneg _) (by positivity)
        _ = C_coeff * ω := by dsimp [C_coeff]; ring
    have hA_coeff : ∀ j, ‖A.coeff j‖ ≤ B_rat := fun j ↦ by
      calc ‖A.coeff j‖ = ‖(A.coeff j - p_n.coeff j) + p_n.coeff j‖ := by ring_nf
        _ ≤ ‖A.coeff j - p_n.coeff j‖ + ‖p_n.coeff j‖ := norm_add_le _ _
        _ ≤ C_coeff * ω + B_pq := add_le_add (hA_close j) (hpn_coeff_le j)
        _ ≤ 1 + B_pq := by linarith only [hCcoeff_le]
        _ = B_rat := by dsimp [B_rat]; ring
    have hB_coeff : ∀ j, ‖B.coeff j‖ ≤ B_rat := fun j ↦ by
      calc ‖B.coeff j‖ = ‖(B.coeff j - q_n.coeff j) + q_n.coeff j‖ := by ring_nf
        _ ≤ ‖B.coeff j - q_n.coeff j‖ + ‖q_n.coeff j‖ := norm_add_le _ _
        _ ≤ C_coeff * ω + B_pq := add_le_add (hB_close j) (hqn_coeff_le j)
        _ ≤ 1 + B_pq := by linarith only [hCcoeff_le]
        _ = B_rat := by dsimp [B_rat]; ring
    set F_poly : ℂ[X] :=
      A * truncExpComplex (2 * n + 2) (-1 / 2) - B * truncExpComplex (2 * n + 2) (1 / 2)
    have hF_deg : F_poly.natDegree ≤ 3 * n + 1 := by
      have ht1 : (truncExpComplex (2 * n + 2) (-1 / 2)).natDegree ≤ 2 * n + 1 :=
        natDegree_truncExpComplex_le (2 * n + 1) (-1 / 2 : ℂ)
      have ht2 : (truncExpComplex (2 * n + 2) (1 / 2)).natDegree ≤ 2 * n + 1 :=
        natDegree_truncExpComplex_le (2 * n + 1) (1 / 2 : ℂ)
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by omega))
        (Polynomial.natDegree_mul_le.trans (by omega)))
    have hF_coeff_bound : ∀ m, ‖F_poly.coeff m‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) * B_rat := fun m ↦ by
      dsimp only [F_poly]; rw [Polynomial.coeff_sub]
      have h1 := norm_coeff_mul_truncExpComplex_le (M := 2 * n + 2) hB_rat_pos.le hA_coeff
        (by norm_num : ‖(-1 / 2 : ℂ)‖ ≤ 1) m
      have h2 := norm_coeff_mul_truncExpComplex_le (M := 2 * n + 2) hB_rat_pos.le hB_coeff
        (by norm_num : ‖(1 / 2 : ℂ)‖ ≤ 1) m
      have htri := norm_sub_le ((A * truncExpComplex (2 * n + 2) (-1 / 2)).coeff m)
        ((B * truncExpComplex (2 * n + 2) (1 / 2)).coeff m)
      calc ‖(A * truncExpComplex (2 * n + 2) (-1 / 2)).coeff m -
              (B * truncExpComplex (2 * n + 2) (1 / 2)).coeff m‖
          ≤ ‖(A * truncExpComplex (2 * n + 2) (-1 / 2)).coeff m‖ +
              ‖(B * truncExpComplex (2 * n + 2) (1 / 2)).coeff m‖ := htri
        _ ≤ (m + 1 : ℝ) * B_rat + (m + 1 : ℝ) * B_rat := add_le_add h1 h2
        _ = 2 * ((m + 1 : ℕ) : ℝ) * B_rat := by push_cast; ring
    set Fδ_poly : ℂ[X] :=
      (A - p_n) * truncExpComplex (2 * n + 2) (-1 / 2) -
        (B - q_n) * truncExpComplex (2 * n + 2) (1 / 2)
    have hF_split : ∀ m ≤ 2 * n + 1, F_poly.coeff m =
        PowerSeries.coeff m
          ((p_n : PowerSeries ℂ) * PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ) -
            (q_n : PowerSeries ℂ) * PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ)) +
          Fδ_poly.coeff m := fun m hm ↦ by
      have h_eq : F_poly = (p_n * truncExpComplex (2 * n + 2) (-1 / 2) -
          q_n * truncExpComplex (2 * n + 2) (1 / 2)) + Fδ_poly := by
        dsimp [F_poly, Fδ_poly]; ring
      rw [h_eq, Polynomial.coeff_add]; congr 1
      rw [Polynomial.coeff_sub, map_sub,
        coeff_mul_truncExpComplex_eq_exp p_n (-1 / 2) hm,
        coeff_mul_truncExpComplex_eq_exp q_n (1 / 2) hm]
    have hFδ_le : ∀ m ≤ 2 * n + 1, ‖Fδ_poly.coeff m‖ ≤ C_Fδ * ω := fun m hm ↦ by
      have hCω : 0 ≤ C_coeff * ω := mul_nonneg hC_coeff_pos.le hω0
      have h1 := norm_coeff_mul_truncExpComplex_le (M := 2 * n + 2) hCω
        (fun j ↦ by rw [Polynomial.coeff_sub]; exact hA_close j)
        (by norm_num : ‖(-1 / 2 : ℂ)‖ ≤ 1) m
      have h2 := norm_coeff_mul_truncExpComplex_le (M := 2 * n + 2) hCω
        (fun j ↦ by rw [Polynomial.coeff_sub]; exact hB_close j)
        (by norm_num : ‖(1 / 2 : ℂ)‖ ≤ 1) m
      have hm_le : (m : ℝ) + 1 ≤ ((2 * n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m + 1 ≤ 2 * n + 2)
      have htri := norm_sub_le
        (((A - p_n) * truncExpComplex (2 * n + 2) (-1 / 2)).coeff m)
        (((B - q_n) * truncExpComplex (2 * n + 2) (1 / 2)).coeff m)
      calc ‖Fδ_poly.coeff m‖
          = ‖((A - p_n) * truncExpComplex (2 * n + 2) (-1 / 2)).coeff m -
              ((B - q_n) * truncExpComplex (2 * n + 2) (1 / 2)).coeff m‖ := by
            dsimp only [Fδ_poly]; rw [Polynomial.coeff_sub]
        _ ≤ ‖((A - p_n) * truncExpComplex (2 * n + 2) (-1 / 2)).coeff m‖ +
              ‖((B - q_n) * truncExpComplex (2 * n + 2) (1 / 2)).coeff m‖ := htri
        _ ≤ (m + 1 : ℝ) * (C_coeff * ω) + (m + 1 : ℝ) * (C_coeff * ω) := add_le_add h1 h2
        _ = 2 * ((m : ℝ) + 1) * (C_coeff * ω) := by ring
        _ ≤ 2 * ((2 * n + 2 : ℕ) : ℝ) * (C_coeff * ω) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by norm_num)) hCω
        _ = C_Fδ * ω := by dsimp [C_Fδ]; ring
    set c_top : ℂ := F_poly.coeff (2 * n + 1)
    have hc_top_diff : ‖c_top - (-((-1 : ℂ) ^ n * (padeDiagRemCoeff n : ℂ)))‖ ≤ C_Fδ * ω := by
      dsimp only [c_top]; rw [hF_split (2 * n + 1) le_rfl, coeff_two_mul_add_one_pade_antisym n,
        add_sub_cancel_left]
      exact hFδ_le (2 * n + 1) le_rfl
    have hc_top_ge : padeDiagRemCoeff n - C_Fδ * ω ≤ ‖c_top‖ := by
      have hnorm_p : ‖-((-1 : ℂ) ^ n * (padeDiagRemCoeff n : ℂ))‖ = padeDiagRemCoeff n := by
        rw [norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (padeDiagRemCoeff_pos n).le]
      have htri := norm_sub_norm_le (-((-1 : ℂ) ^ n * (padeDiagRemCoeff n : ℂ))) c_top
      rw [hnorm_p, norm_sub_rev] at htri; linarith only [htri, hc_top_diff]
    have hc_top_pos : 0 < ‖c_top‖ := by linarith only [hc_top_ge, hCFδ_le, padeDiagRemCoeff_pos n]
    have hc_top_ne : c_top ≠ 0 := norm_ne_zero_iff.mp hc_top_pos.ne'
    set S_trunc : ℂ[X] :=
      ∑ m ∈ Finset.range (2 * n + 2), Polynomial.C (F_poly.coeff m) * Polynomial.X ^ m
    have hS_deg : S_trunc.natDegree ≤ 2 * n + 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun m hm ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ m).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩
    have hS_coeff_top : S_trunc.coeff (2 * n + 1) = c_top := by
      dsimp only [S_trunc]; rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]
    have hS_deg_eq : S_trunc.natDegree = 2 * n + 1 :=
      le_antisymm hS_deg
        (Polynomial.le_natDegree_of_ne_zero (by rw [hS_coeff_top]; exact hc_top_ne))
    set lead_scale : ℂ := c_top * (Complex.I * ω_c) ^ (2 * n + 1)
    have hlead_ne : lead_scale ≠ 0 :=
      mul_ne_zero hc_top_ne (pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero hωc_ne))
    set P_monic : ℂ[X] :=
      Polynomial.C lead_scale⁻¹ * S_trunc.comp (Polynomial.C (Complex.I * ω_c) * Polynomial.X)
    have hP_monic_deg : P_monic.natDegree = 2 * n + 1 := by
      have hlin_deg : (Polynomial.C (Complex.I * ω_c) * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul (mul_ne_zero Complex.I_ne_zero hωc_ne),
          Polynomial.natDegree_X]
      have hcomp_deg :
          (S_trunc.comp (Polynomial.C (Complex.I * ω_c) * Polynomial.X)).natDegree = 2 * n + 1 := by
        rw [Polynomial.natDegree_comp, hS_deg_eq, hlin_deg, mul_one]
      have hcomp_ne : S_trunc.comp (Polynomial.C (Complex.I * ω_c) * Polynomial.X) ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hcomp_deg; omega
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hlead_ne), hcomp_deg]
    have hP_monic_monic : P_monic.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_monic_deg, Polynomial.coeff_C_mul,
        Polynomial.comp_C_mul_X_coeff, hS_coeff_top]
      exact inv_mul_cancel₀ hlead_ne
    set P_real : ℝ[X] := realPartPoly P_monic
    have hP_real_deg_le : P_real.natDegree ≤ 2 * n + 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      dsimp only [P_real]; rw [realPartPoly, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, ite_eq_right (by simp only [Finset.mem_range, hP_monic_deg]; omega)]
    have hP_real_coeff_top : P_real.coeff (2 * n + 1) = 1 := by
      dsimp only [P_real]; rw [realPartPoly, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega)),
        ← hP_monic_deg, hP_monic_monic.coeff_natDegree, Complex.one_re]
    have hP_real_deg : P_real.natDegree = 2 * n + 1 :=
      le_antisymm hP_real_deg_le
        (Polynomial.le_natDegree_of_ne_zero (by rw [hP_real_coeff_top]; exact one_ne_zero))
    have hP_real_monic : P_real.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_real_deg, hP_real_coeff_top]
    have hcheb_min := Polynomial.norm_monicChebyshevT_le_of_monic (by omega : 1 ≤ 2 * n + 1)
      hP_real_monic hP_real_deg
    rw [Polynomial.norm_monicChebyshevT_Icc, show 2 * n + 1 - 1 = 2 * n by omega] at hcheb_min
    have hx₀_exists : ∃ x₀ ∈ Set.Icc (-1 : ℝ) 1, (2 : ℝ)⁻¹ ^ (2 * n) ≤ |P_real.eval x₀| := by
      have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
      obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
        P_real.continuous.abs.continuousOn
      have hnorm_le : ‖P_real.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤ |P_real.eval x₀| :=
        (ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun y ↦ by simpa using hmax y.2
      exact ⟨x₀, hx₀, hcheb_min.trans hnorm_le⟩
    obtain ⟨x₀, hx₀, hx₀_ge⟩ := hx₀_exists
    set w₀ : ℂ := Complex.I * ω_c * (x₀ : ℂ)
    have hw₀_norm : ‖w₀‖ ≤ ω := by
      dsimp [w₀, ω_c]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hω0, Real.norm_eq_abs]
      exact mul_le_of_le_one_right hω0 (abs_le.mpr hx₀)
    have hlead_norm : ‖lead_scale‖ = ‖c_top‖ * ω ^ (2 * n + 1) := by
      dsimp [lead_scale, ω_c]
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hω0]
    have hS_w₀_ge : ‖c_top‖ * (2 : ℝ)⁻¹ ^ (2 * n) * ω ^ (2 * n + 1) ≤ ‖S_trunc.eval w₀‖ := by
      have hre_le : |P_real.eval x₀| ≤ ‖P_monic.eval (x₀ : ℂ)‖ := by
        rw [eval_realPartPoly]; exact Complex.abs_re_le_norm _
      have hP_eval : P_monic.eval (x₀ : ℂ) = lead_scale⁻¹ * S_trunc.eval w₀ := by
        dsimp [P_monic, w₀]; simp [Polynomial.eval_mul, Polynomial.eval_comp, mul_assoc]
      have hle1 : (2 : ℝ)⁻¹ ^ (2 * n) ≤ ‖lead_scale‖⁻¹ * ‖S_trunc.eval w₀‖ := by
        have h := hx₀_ge.trans hre_le
        rwa [hP_eval, norm_mul, norm_inv] at h
      have hl_pos : 0 < ‖lead_scale‖ := norm_pos_iff.mpr hlead_ne
      calc ‖c_top‖ * (2 : ℝ)⁻¹ ^ (2 * n) * ω ^ (2 * n + 1)
          = ‖lead_scale‖ * (2 : ℝ)⁻¹ ^ (2 * n) := by rw [hlead_norm]; ring
        _ ≤ ‖lead_scale‖ * (‖lead_scale‖⁻¹ * ‖S_trunc.eval w₀‖) :=
            mul_le_mul_of_nonneg_left hle1 hl_pos.le
        _ = ‖S_trunc.eval w₀‖ := by rw [← mul_assoc, mul_inv_cancel₀ hl_pos.ne', one_mul]
    have hS_w₀_asymp : asympErrorCoeff n * ω ^ (2 * n + 1) -
        ((2 : ℝ)⁻¹ ^ (2 * n) * C_Fδ) * ω ^ (2 * n + 2) ≤ ‖S_trunc.eval w₀‖ := by
      have h1 : (padeDiagRemCoeff n - C_Fδ * ω) * (2 : ℝ)⁻¹ ^ (2 * n) * ω ^ (2 * n + 1) ≤
          ‖c_top‖ * (2 : ℝ)⁻¹ ^ (2 * n) * ω ^ (2 * n + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc_top_ge (by positivity)) (pow_nonneg hω0 _)
      refine le_trans ?_ (h1.trans hS_w₀_ge)
      rw [asympErrorCoeff_eq_mul_padeDiagRemCoeff, pow_succ _ (2 * n + 1)]
      exact le_of_eq (by ring)
    have hF_eval_sub_S : ‖F_poly.eval w₀ - S_trunc.eval w₀‖ ≤ C_tail_poly * ω ^ (2 * n + 2) := by
      have hF_sum : F_poly.eval w₀ - S_trunc.eval w₀ =
          ∑ m ∈ Finset.Ico (2 * n + 2) (3 * n + 2), F_poly.coeff m * w₀ ^ m := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hF_deg),
          ← Finset.sum_range_add_sum_Ico _ (by omega : 2 * n + 2 ≤ 3 * n + 2)]
        have hS_ev : S_trunc.eval w₀ = ∑ m ∈ Finset.range (2 * n + 2), F_poly.coeff m * w₀ ^ m := by
          dsimp only [S_trunc]; rw [Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl fun m _ ↦ by
            simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [hS_ev]; ring
      rw [hF_sum]
      calc ‖∑ m ∈ Finset.Ico (2 * n + 2) (3 * n + 2), F_poly.coeff m * w₀ ^ m‖
          ≤ ∑ m ∈ Finset.Ico (2 * n + 2) (3 * n + 2), ‖F_poly.coeff m * w₀ ^ m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.Ico (2 * n + 2) (3 * n + 2),
              (2 * ((3 * n + 2 : ℕ) : ℝ) * B_rat) * ω ^ (2 * n + 2) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm_mem := Finset.mem_Ico.mp hm
            rw [norm_mul, norm_pow]
            have hc_le : ‖F_poly.coeff m‖ ≤ 2 * ((3 * n + 2 : ℕ) : ℝ) * B_rat := by
              have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((3 * n + 2 : ℕ) : ℝ) := by
                exact_mod_cast hm_mem.2
              exact (hF_coeff_bound m).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm_le (by norm_num)) hB_rat_pos.le)
            have hw_pow : ‖w₀‖ ^ m ≤ ω ^ (2 * n + 2) :=
              (pow_le_pow_of_le_one (norm_nonneg w₀) (hw₀_norm.trans hω1) hm_mem.1).trans
                (pow_le_pow_left₀ (norm_nonneg w₀) hw₀_norm _)
            exact mul_le_mul hc_le hw_pow (by positivity) (by positivity)
        _ = ((3 * n + 2 - (2 * n + 2) : ℕ) : ℝ) *
              ((2 * ((3 * n + 2 : ℕ) : ℝ) * B_rat) * ω ^ (2 * n + 2)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ C_tail_poly * ω ^ (2 * n + 2) := by
            have hcard : ((3 * n + 2 - (2 * n + 2) : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
              have : 3 * n + 2 - (2 * n + 2) = n := by omega
              rw [this]; linarith
            dsimp [C_tail_poly]; rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity))
              (pow_nonneg hω0 _)
    set g_val : ℂ := A.eval w₀ * Complex.exp (-w₀ / 2) - B.eval w₀ * Complex.exp (w₀ / 2)
    have hg_sub_F : ‖g_val - F_poly.eval w₀‖ ≤ C_tail_exp * ω ^ (2 * n + 2) := by
      have hdiff : g_val - F_poly.eval w₀ =
          A.eval w₀ *
            (Complex.exp (-w₀ / 2) -
              ∑ j ∈ Finset.range (2 * n + 2), (-w₀ / 2) ^ j / (j ! : ℂ)) -
          B.eval w₀ *
            (Complex.exp (w₀ / 2) -
              ∑ j ∈ Finset.range (2 * n + 2), (w₀ / 2) ^ j / (j ! : ℂ)) := by
        have ht_neg : (truncExpComplex (2 * n + 2) (-1 / 2)).eval w₀ =
            ∑ j ∈ Finset.range (2 * n + 2), (-w₀ / 2) ^ j / (j ! : ℂ) := by
          rw [eval_truncExpComplex]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show (-1 / 2 : ℂ) * w₀ = -w₀ / 2 by ring]
        have ht_pos : (truncExpComplex (2 * n + 2) (1 / 2)).eval w₀ =
            ∑ j ∈ Finset.range (2 * n + 2), (w₀ / 2) ^ j / (j ! : ℂ) := by
          rw [eval_truncExpComplex]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show (1 / 2 : ℂ) * w₀ = w₀ / 2 by ring]
        have hF_ev : F_poly.eval w₀ =
            A.eval w₀ * (∑ j ∈ Finset.range (2 * n + 2), (-w₀ / 2) ^ j / (j ! : ℂ)) -
              B.eval w₀ * (∑ j ∈ Finset.range (2 * n + 2), (w₀ / 2) ^ j / (j ! : ℂ)) := by
          have h1 : (A * truncExpComplex (2 * n + 2) (-1 / 2)).eval w₀ =
              A.eval w₀ * (truncExpComplex (2 * n + 2) (-1 / 2)).eval w₀ := Polynomial.eval_mul
          have h2 : (B * truncExpComplex (2 * n + 2) (1 / 2)).eval w₀ =
              B.eval w₀ * (truncExpComplex (2 * n + 2) (1 / 2)).eval w₀ := Polynomial.eval_mul
          change (A * truncExpComplex (2 * n + 2) (-1 / 2) -
            B * truncExpComplex (2 * n + 2) (1 / 2)).eval w₀ = _
          rw [Polynomial.eval_sub, h1, h2, ht_neg, ht_pos]
        have hg_ev : g_val = A.eval w₀ * Complex.exp (-w₀ / 2) - B.eval w₀ * Complex.exp (w₀ / 2) :=
          rfl
        rw [hg_ev, hF_ev]; ring
      have hP_bd : ∀ P : ℂ[X], P.natDegree ≤ n → (∀ j, ‖P.coeff j‖ ≤ B_rat) →
          ‖P.eval w₀‖ ≤ ((n : ℝ) + 1) * B_rat := fun P hPdeg hPc ↦ by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg)]
        calc ‖∑ j ∈ Finset.range (n + 1), P.coeff j * w₀ ^ j‖
            ≤ ∑ j ∈ Finset.range (n + 1), ‖P.coeff j * w₀ ^ j‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range (n + 1), B_rat := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul, norm_pow]
              calc ‖P.coeff j‖ * ‖w₀‖ ^ j ≤ B_rat * 1 :=
                    mul_le_mul (hPc j) (pow_le_one₀ (norm_nonneg w₀) (hw₀_norm.trans hω1))
                      (pow_nonneg (norm_nonneg w₀) j) hB_rat_pos.le
                _ = B_rat := mul_one B_rat
          _ = ((n : ℝ) + 1) * B_rat := by simp
      have hw2_le : ‖w₀ / 2‖ ≤ ω := by
        rw [norm_div, Complex.norm_ofNat]
        calc ‖w₀‖ / 2 ≤ ω / 2 := div_le_div_of_nonneg_right hw₀_norm (by norm_num)
          _ ≤ ω := half_le_self hω0
      have hw2_lt : ‖w₀ / 2‖ < r_exp := by
        rw [norm_div, Complex.norm_ofNat]
        calc ‖w₀‖ / 2 ≤ ω / 2 := div_le_div_of_nonneg_right hw₀_norm (by norm_num)
          _ < r_exp := by linarith only [hω_rexp, hω0]
      have hnw2_lt : ‖-w₀ / 2‖ < r_exp := by rwa [neg_div, norm_neg]
      have hw2_pow : ‖w₀ / 2‖ ^ (2 * n + 2) ≤ ω ^ (2 * n + 2) :=
        pow_le_pow_left₀ (by positivity) hw2_le _
      have hnw2_pow : ‖-w₀ / 2‖ ^ (2 * n + 2) ≤ ω ^ (2 * n + 2) := by rwa [neg_div, norm_neg]
      have he1 := (h_exp_rem (-w₀ / 2) hnw2_lt).trans
        (mul_le_mul_of_nonneg_left hnw2_pow hC_exp_pos.le)
      have he2 := (h_exp_rem (w₀ / 2) hw2_lt).trans
        (mul_le_mul_of_nonneg_left hw2_pow hC_exp_pos.le)
      rw [hdiff]
      have htri := norm_sub_le
        (A.eval w₀ * (Complex.exp (-w₀ / 2) -
          ∑ j ∈ Finset.range (2 * n + 2), (-w₀ / 2) ^ j / (j ! : ℂ)))
        (B.eval w₀ * (Complex.exp (w₀ / 2) -
          ∑ j ∈ Finset.range (2 * n + 2), (w₀ / 2) ^ j / (j ! : ℂ)))
      rw [norm_mul, norm_mul] at htri
      calc ‖A.eval w₀ * (Complex.exp (-w₀ / 2) -
              ∑ j ∈ Finset.range (2 * n + 2), (-w₀ / 2) ^ j / (j ! : ℂ)) -
            B.eval w₀ * (Complex.exp (w₀ / 2) -
              ∑ j ∈ Finset.range (2 * n + 2), (w₀ / 2) ^ j / (j ! : ℂ))‖
          ≤ (((n : ℝ) + 1) * B_rat) * (C_exp * ω ^ (2 * n + 2)) +
              (((n : ℝ) + 1) * B_rat) * (C_exp * ω ^ (2 * n + 2)) :=
            htri.trans (add_le_add
              (mul_le_mul (hP_bd A hA_deg hA_coeff) he1 (norm_nonneg _) (by positivity))
              (mul_le_mul (hP_bd B hB_deg hB_coeff) he2 (norm_nonneg _) (by positivity)))
        _ = C_tail_exp * ω ^ (2 * n + 2) := by dsimp [C_tail_exp]; ring
    have hg_ge : asympErrorCoeff n * ω ^ (2 * n + 1) -
        ((2 : ℝ)⁻¹ ^ (2 * n) * C_Fδ + C_tail_exp + C_tail_poly) * ω ^ (2 * n + 2) ≤ ‖g_val‖ := by
      have h1 : ‖S_trunc.eval w₀‖ ≤ ‖g_val‖ + ‖g_val - F_poly.eval w₀‖ +
          ‖F_poly.eval w₀ - S_trunc.eval w₀‖ := by
        have hid : S_trunc.eval w₀ =
            g_val - (g_val - F_poly.eval w₀) - (F_poly.eval w₀ - S_trunc.eval w₀) := by ring
        calc ‖S_trunc.eval w₀‖
            = ‖g_val - (g_val - F_poly.eval w₀) -
                (F_poly.eval w₀ - S_trunc.eval w₀)‖ := congrArg norm hid
          _ ≤ ‖g_val - (g_val - F_poly.eval w₀)‖ + ‖F_poly.eval w₀ - S_trunc.eval w₀‖ :=
              norm_sub_le _ _
          _ ≤ (‖g_val‖ + ‖g_val - F_poly.eval w₀‖) + ‖F_poly.eval w₀ - S_trunc.eval w₀‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
      linarith only [hS_w₀_asymp, hF_eval_sub_S, hg_sub_F, h1]
    have hB_w₀_le : ‖B.eval w₀‖ ≤ 1 + C_lin * ω := by
      have hsum : B.eval w₀ = 1 + ∑ j ∈ Finset.range n, B.coeff (j + 1) * w₀ ^ (j + 1) := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hB_deg), Finset.sum_range_succ']
        have hc0 : B.coeff 0 = 1 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
        simp [hc0, add_comm]
      rw [hsum]
      calc ‖1 + ∑ j ∈ Finset.range n, B.coeff (j + 1) * w₀ ^ (j + 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖∑ j ∈ Finset.range n, B.coeff (j + 1) * w₀ ^ (j + 1)‖ := norm_add_le _ _
        _ ≤ 1 + ∑ j ∈ Finset.range n, ‖B.coeff (j + 1) * w₀ ^ (j + 1)‖ := by
            rw [norm_one]; exact add_le_add le_rfl (norm_sum_le _ _)
        _ ≤ 1 + ∑ _j ∈ Finset.range n, B_rat * ω :=
            add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul, norm_pow, pow_succ']
              calc ‖B.coeff (j + 1)‖ * (‖w₀‖ * ‖w₀‖ ^ j) ≤ B_rat * (ω * 1) :=
                    mul_le_mul (hB_coeff (j + 1)) (mul_le_mul hw₀_norm
                      (pow_le_one₀ (norm_nonneg w₀) (hw₀_norm.trans hω1)) (by positivity) hω0)
                      (by positivity) hB_rat_pos.le
                _ = B_rat * ω := by ring)
        _ = 1 + C_lin * ω := by simp [C_lin, mul_assoc]
    have hg_eq_prod : ‖g_val‖ = ‖B.eval w₀‖ *
        ‖ratEval r (Complex.I * (x₀ : ℂ)) - expScaled ω (Complex.I * (x₀ : ℂ))‖ := by
      have hB_ne : B.eval w₀ ≠ 0 := by
        dsimp [B]; rw [Polynomial.eval_mul, Polynomial.eval_C]
        exact mul_ne_zero (inv_ne_zero hq0_ne) (hPQ_rat x₀ hx₀).1
      have hA_ev : A.eval w₀ = q₀⁻¹ * P_tilde.eval w₀ := by simp [A]
      have hB_ev : B.eval w₀ = q₀⁻¹ * Q_tilde.eval w₀ := by simp [B]
      have hr_eq : A.eval w₀ / B.eval w₀ = ratEval r (Complex.I * (x₀ : ℂ)) := by
        rw [hA_ev, hB_ev, mul_div_mul_left _ _ (inv_ne_zero hq0_ne)]
        exact (hPQ_rat x₀ hx₀).2
      have hexp_half : ‖Complex.exp (-w₀ / 2)‖ = 1 := by
        rw [show -w₀ / 2 = (((-ω * x₀ / 2 : ℝ) : ℂ) * Complex.I) by
          dsimp [w₀, ω_c]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have hexp_id : Complex.exp (w₀ / 2) / Complex.exp (-w₀ / 2) =
          expScaled ω (Complex.I * (x₀ : ℂ)) := by
        rw [div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add, expScaled_apply]
        congr 1; dsimp [w₀, ω_c]; ring
      have hg_fac : g_val = B.eval w₀ * Complex.exp (-w₀ / 2) *
          (ratEval r (Complex.I * (x₀ : ℂ)) - expScaled ω (Complex.I * (x₀ : ℂ))) := by
        rw [← hr_eq, ← hexp_id]; dsimp [g_val]; field_simp [hB_ne, Complex.exp_ne_zero]
      rw [hg_fac, norm_mul, norm_mul, hexp_half, mul_one]
    have hg_le_err : ‖g_val‖ ≤ (1 + C_lin * ω) * E := by
      rw [hg_eq_prod]
      exact mul_le_mul hB_w₀_le (h_err_pt x₀ hx₀) (norm_nonneg _) (by positivity)
    have hE_ge_prod : asympErrorCoeff n * ω ^ (2 * n + 1) -
        ((2 : ℝ)⁻¹ ^ (2 * n) * C_Fδ + C_tail_exp + C_tail_poly) * ω ^ (2 * n + 2) ≤
        (1 + C_lin * ω) * E := hg_ge.trans hg_le_err
    have hE_contradict : asympErrorCoeff n * ω ^ (2 * n + 1) - C_tot * ω ^ (2 * n + 2) ≤ E := by
      have hlin_err : C_lin * ω * E ≤ C_lin * asympErrorCoeff n * ω ^ (2 * n + 2) := by
        calc C_lin * ω * E ≤ C_lin * ω * (asympErrorCoeff n * ω ^ (2 * n + 1)) :=
              mul_le_mul_of_nonneg_left hE_lt_asymp.le (by positivity)
          _ = C_lin * asympErrorCoeff n * ω ^ (2 * n + 2) := by rw [pow_succ _ (2 * n + 1)]; ring
      have h1 : (1 + C_lin * ω) * E ≤ E + C_lin * asympErrorCoeff n * ω ^ (2 * n + 2) := by
        calc (1 + C_lin * ω) * E = E + C_lin * ω * E := by ring
          _ ≤ E + C_lin * asympErrorCoeff n * ω ^ (2 * n + 2) := add_le_add le_rfl hlin_err
      have hpow_nn : 0 ≤ ω ^ (2 * n + 2) := pow_nonneg hω0 _
      have hexp1 : ((2 : ℝ)⁻¹ ^ (2 * n) * C_Fδ + C_tail_exp + C_tail_poly) * ω ^ (2 * n + 2) +
            C_lin * asympErrorCoeff n * ω ^ (2 * n + 2) ≤ C_tot * ω ^ (2 * n + 2) := by
        have hid : ((2 : ℝ)⁻¹ ^ (2 * n) * C_Fδ + C_tail_exp + C_tail_poly) * ω ^ (2 * n + 2) +
              C_lin * asympErrorCoeff n * ω ^ (2 * n + 2) =
            (C_lin * asympErrorCoeff n + (2 : ℝ)⁻¹ ^ (2 * n) * C_Fδ +
              C_tail_exp + C_tail_poly) * ω ^ (2 * n + 2) := by ring
        rw [hid]; dsimp [C_tot]
        exact mul_le_mul_of_nonneg_right (by linarith only [hpow_nn]) hpow_nn
      linarith only [hE_ge_prod, h1, hexp1]
    exact (not_le_of_gt hlt_err) hE_contradict

/-! ### $\mathcal{O}(\omega^{2n+2})$ asymptotic expansions and $\omega \to 0^+$ limits -/

/-- The Chebyshev best rational approximation error satisfies
$E_{n,\omega}^c - \text{asympErrorCoeff } n \cdot \omega^{2n+1} = \mathcal{O}(\omega^{2n+2})$ as
$\omega \to 0^+$. -/
theorem chebyshevError_sub_asymp_isBigO (n : ℕ) :
    (fun ω : ℝ ↦ chebyshevError n ω - asympErrorCoeff n * ω ^ (2 * n + 1))
      =O[𝓝[>] (0 : ℝ)] (fun ω : ℝ ↦ ω ^ (2 * n + 2)) := by
  obtain ⟨C_u, -, δ_u, hδ_u, h_u⟩ := exists_unitaryError_le_asymp n
  obtain ⟨C_l, -, δ_l, hδ_l, h_l⟩ := exists_asymp_le_chebyshevError n
  set C : ℝ := max C_u C_l
  set δ : ℝ := min δ_u δ_l
  have hδ : 0 < δ := lt_min hδ_u hδ_l
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.Eventually.mono (Ioo_mem_nhdsGT hδ) fun ω hω ↦ ?_⟩
  have hω0 : 0 ≤ ω := hω.1.le
  have hωu : ω ∈ Set.Icc 0 δ_u := ⟨hω0, hω.2.le.trans (min_le_left _ _)⟩
  have hωl : ω ∈ Set.Icc 0 δ_l := ⟨hω0, hω.2.le.trans (min_le_right _ _)⟩
  have hup : chebyshevError n ω ≤ asympErrorCoeff n * ω ^ (2 * n + 1) + C_u * ω ^ (2 * n + 2) :=
    (chebyshevError_le_unitaryError n ω).trans (h_u ω hωu)
  have hlo : asympErrorCoeff n * ω ^ (2 * n + 1) - C_l * ω ^ (2 * n + 2) ≤ chebyshevError n ω :=
    h_l ω hωl
  have hpow_nn : 0 ≤ ω ^ (2 * n + 2) := pow_nonneg hω0 _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hpow_nn, abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right (le_max_right C_u C_l) hpow_nn]
  · linarith [mul_le_mul_of_nonneg_right (le_max_left C_u C_l) hpow_nn]

/-- The unitary best rational approximation error satisfies
$E_{n,\omega}^u - \text{asympErrorCoeff } n \cdot \omega^{2n+1} = \mathcal{O}(\omega^{2n+2})$ as
$\omega \to 0^+$. -/
theorem unitaryError_sub_asymp_isBigO (n : ℕ) :
    (fun ω : ℝ ↦ unitaryError n ω - asympErrorCoeff n * ω ^ (2 * n + 1))
      =O[𝓝[>] (0 : ℝ)] (fun ω : ℝ ↦ ω ^ (2 * n + 2)) := by
  obtain ⟨C_u, -, δ_u, hδ_u, h_u⟩ := exists_unitaryError_le_asymp n
  obtain ⟨C_l, -, δ_l, hδ_l, h_l⟩ := exists_asymp_le_chebyshevError n
  set C : ℝ := max C_u C_l
  set δ : ℝ := min δ_u δ_l
  have hδ : 0 < δ := lt_min hδ_u hδ_l
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.Eventually.mono (Ioo_mem_nhdsGT hδ) fun ω hω ↦ ?_⟩
  have hω0 : 0 ≤ ω := hω.1.le
  have hωu : ω ∈ Set.Icc 0 δ_u := ⟨hω0, hω.2.le.trans (min_le_left _ _)⟩
  have hωl : ω ∈ Set.Icc 0 δ_l := ⟨hω0, hω.2.le.trans (min_le_right _ _)⟩
  have hup : unitaryError n ω ≤ asympErrorCoeff n * ω ^ (2 * n + 1) + C_u * ω ^ (2 * n + 2) :=
    h_u ω hωu
  have hlo : asympErrorCoeff n * ω ^ (2 * n + 1) - C_l * ω ^ (2 * n + 2) ≤ unitaryError n ω :=
    (h_l ω hωl).trans (chebyshevError_le_unitaryError n ω)
  have hpow_nn : 0 ≤ ω ^ (2 * n + 2) := pow_nonneg hω0 _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hpow_nn, abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right (le_max_right C_u C_l) hpow_nn]
  · linarith [mul_le_mul_of_nonneg_right (le_max_left C_u C_l) hpow_nn]

/-- Normalized small-frequency limit of the Chebyshev best rational approximation error:
$\lim_{\omega \to 0^+} E_{n,\omega}^c / \omega^{2n+1} = \text{asympErrorCoeff } n$. -/
theorem tendsto_chebyshevError_div_pow (n : ℕ) :
    Filter.Tendsto (fun ω : ℝ ↦ chebyshevError n ω / ω ^ (2 * n + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (asympErrorCoeff n)) := by
  obtain ⟨C₀, h_bound⟩ := (Asymptotics.isBigO_iff.mp (chebyshevError_sub_asymp_isBigO n))
  set C : ℝ := max C₀ 0
  have h_diff_to_zero :
      Filter.Tendsto (fun ω : ℝ ↦ chebyshevError n ω / ω ^ (2 * n + 1) - asympErrorCoeff n)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h_ev : ∀ᶠ ω in 𝓝[>] (0 : ℝ),
        ‖chebyshevError n ω / ω ^ (2 * n + 1) - asympErrorCoeff n‖ ≤ C * ω := by
      filter_upwards [h_bound, self_mem_nhdsWithin] with ω hω_le hω_pos
      have hω_gt : (0 : ℝ) < ω := hω_pos
      have hpow_pos : (0 : ℝ) < ω ^ (2 * n + 1) := pow_pos hω_gt _
      have hid : chebyshevError n ω / ω ^ (2 * n + 1) - asympErrorCoeff n =
          (chebyshevError n ω - asympErrorCoeff n * ω ^ (2 * n + 1)) / ω ^ (2 * n + 1) := by
        field_simp [hpow_pos.ne']
      rw [hid, norm_div, Real.norm_of_nonneg hpow_pos.le]
      rw [Real.norm_of_nonneg (pow_nonneg hω_gt.le _)] at hω_le
      have hle_C : ‖chebyshevError n ω - asympErrorCoeff n * ω ^ (2 * n + 1)‖ ≤
          C * ω ^ (2 * n + 2) :=
        hω_le.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (pow_nonneg hω_gt.le _))
      calc ‖chebyshevError n ω - asympErrorCoeff n * ω ^ (2 * n + 1)‖ / ω ^ (2 * n + 1)
          ≤ (C * ω ^ (2 * n + 2)) / ω ^ (2 * n + 1) :=
            div_le_div_of_nonneg_right hle_C hpow_pos.le
        _ = C * ω := by rw [pow_succ _ (2 * n + 1)]; field_simp [hpow_pos.ne']
    have hC0 : Filter.Tendsto (fun ω : ℝ ↦ C * ω) (𝓝[>] (0 : ℝ)) (𝓝 (C * 0)) :=
      (continuous_const.mul continuous_id).continuousWithinAt.tendsto
    rw [mul_zero] at hC0
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC0
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) h_ev)
  simpa using h_diff_to_zero.add_const (asympErrorCoeff n)

/-- Normalized small-frequency limit of the unitary best rational approximation error:
$\lim_{\omega \to 0^+} E_{n,\omega}^u / \omega^{2n+1} = \text{asympErrorCoeff } n$. -/
theorem tendsto_unitaryError_div_pow (n : ℕ) :
    Filter.Tendsto (fun ω : ℝ ↦ unitaryError n ω / ω ^ (2 * n + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (asympErrorCoeff n)) := by
  obtain ⟨C₀, h_bound⟩ := (Asymptotics.isBigO_iff.mp (unitaryError_sub_asymp_isBigO n))
  set C : ℝ := max C₀ 0
  have h_diff_to_zero :
      Filter.Tendsto (fun ω : ℝ ↦ unitaryError n ω / ω ^ (2 * n + 1) - asympErrorCoeff n)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h_ev : ∀ᶠ ω in 𝓝[>] (0 : ℝ),
        ‖unitaryError n ω / ω ^ (2 * n + 1) - asympErrorCoeff n‖ ≤ C * ω := by
      filter_upwards [h_bound, self_mem_nhdsWithin] with ω hω_le hω_pos
      have hω_gt : (0 : ℝ) < ω := hω_pos
      have hpow_pos : (0 : ℝ) < ω ^ (2 * n + 1) := pow_pos hω_gt _
      have hid : unitaryError n ω / ω ^ (2 * n + 1) - asympErrorCoeff n =
          (unitaryError n ω - asympErrorCoeff n * ω ^ (2 * n + 1)) / ω ^ (2 * n + 1) := by
        field_simp [hpow_pos.ne']
      rw [hid, norm_div, Real.norm_of_nonneg hpow_pos.le]
      rw [Real.norm_of_nonneg (pow_nonneg hω_gt.le _)] at hω_le
      have hle_C : ‖unitaryError n ω - asympErrorCoeff n * ω ^ (2 * n + 1)‖ ≤
          C * ω ^ (2 * n + 2) :=
        hω_le.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (pow_nonneg hω_gt.le _))
      calc ‖unitaryError n ω - asympErrorCoeff n * ω ^ (2 * n + 1)‖ / ω ^ (2 * n + 1)
          ≤ (C * ω ^ (2 * n + 2)) / ω ^ (2 * n + 1) :=
            div_le_div_of_nonneg_right hle_C hpow_pos.le
        _ = C * ω := by rw [pow_succ _ (2 * n + 1)]; field_simp [hpow_pos.ne']
    have hC0 : Filter.Tendsto (fun ω : ℝ ↦ C * ω) (𝓝[>] (0 : ℝ)) (𝓝 (C * 0)) :=
      (continuous_const.mul continuous_id).continuousWithinAt.tendsto
    rw [mul_zero] at hC0
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC0
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) h_ev)
  simpa using h_diff_to_zero.add_const (asympErrorCoeff n)

end Papers.arxiv_2410_06903
