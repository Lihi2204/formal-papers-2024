module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Campos, Daniil Rabinovich, Alexey
   Uvarov, "Depth scaling of unstructured search via quantum approximate optimization",
   arXiv:2403.15540, https://arxiv.org/abs/2403.15540, DOI:
   https://doi.org/10.1103/PhysRevA.110.012428. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2403_15540.CommutatorBounds
public import Papers.arxiv_2403_15540.CtqwOverlap
public import Papers.arxiv_2403_15540.QaoaRecovery
public import Papers.arxiv_2403_15540.TrotterError

import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Depth-Scaling Theorem and Complexity Comparison (`arXiv:2403.15540`)

This module proves the headline results of Section III of Campos–Rabinovich–Uvarov
(`arXiv:2403.15540`):

- Eqs. (23)–(26): analytic depth upper bound `pReal`, prefactor bound `p0Const < 1 / 2`, and
  Trotter approximation error `‖U(α*, t*) - S_{2k}(t*/r)^r‖₂ ≤ ε`.
- **Theorem 1 (`complexity_search_via_qaoa`)**: a QAOA circuit of depth
  `p = O(2^{n/2 + √n √(2 log₂ 5)})` with canonical angle ranges `γ_k ∈ [0, 2π)` and
  `β_k ∈ [0, π)` prepares a state with overlap `|⟨w | ψ_p(γ, β)⟩|² = 1 + O(1 / n)` for every
  target bitstring family `w`.
- **Remark 1 (`complexity_comparison`)**: strict asymptotic separation
  `O(N^{1/2}) < O(N^{1/2} 2^{√(log₂ N) √(2 log₂ 5)}) < O(N^{1/2 + c})` for every `c > 0`
  (in particular `< O(N)`), where `N = 2^n`.

## Main definitions

- `p0Const`: the prefactor `p_0` in Eq. (24).
- `pReal`: the analytic depth bound in Eq. (23).
- `depthScalingBound`: `2^{n / 2 + √n √(2 log₂ 5)}` (Eq. 13 / Theorem 1).

## Main results

- `p0Const_lt_half`: `p_0 < 1 / 2` for `n ≥ 40` and `q ≥ 1` (Section III, line 320).
- `ctqw_trotter_error_le_of_r_ge`: `‖U(α*, t*) - S_{2k}(t*/r)^r‖₂ ≤ ε` whenever
  `r ≥ pReal n (2k) ε / Υ_{2k}` (Eq. 23).
- `complexity_search_via_qaoa`: Theorem 1 (`main.tex:221-229`).
- `complexity_comparison`: Remark 1 (`main.tex:324-335`).
-/

public section

namespace Papers.arxiv_2403_15540

open Matrix Finset Filter Asymptotics

/-! ### Prefactor `p_0` (Eq. 24) and analytic depth bound (Eq. 23) -/

/-- The prefactor `p_0 = π (2 α*(n)(n + 1) + 1) / (2 · 5^{3/2} (q + 1)^{1/q})` (Eq. 24). -/
noncomputable def p0Const (n q : ℕ) : ℝ :=
  Real.pi * (2 * alphaStar n * ((n : ℝ) + 1) + 1) /
    (2 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (((q : ℝ) + 1) ^ ((1 : ℝ) / (q : ℝ))))

/-- Formula for `p0Const`. -/
lemma p0Const_eq (n q : ℕ) :
    p0Const n q =
      Real.pi * (2 * alphaStar n * ((n : ℝ) + 1) + 1) /
        (2 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (((q : ℝ) + 1) ^ ((1 : ℝ) / (q : ℝ)))) := by rfl

/-- Analytic depth bound `p_0 √(2^n) (2 π (n + 1) √(2^n) / (5 ε))^{1/q} 5^q` (Eq. 23). -/
noncomputable def pReal (n q : ℕ) (ε : ℝ) : ℝ :=
  p0Const n q * Real.sqrt ((2 : ℝ) ^ n) *
    (2 * Real.pi * ((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n) / (5 * ε)) ^ ((1 : ℝ) / (q : ℝ)) *
      (5 : ℝ) ^ q

/-- Formula for `pReal`. -/
lemma pReal_eq (n q : ℕ) (ε : ℝ) :
    pReal n q ε =
      p0Const n q * Real.sqrt ((2 : ℝ) ^ n) *
        (2 * Real.pi * ((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n) / (5 * ε)) ^ ((1 : ℝ) / (q : ℝ)) *
          (5 : ℝ) ^ q := by rfl

/-- Dominant QAOA depth scaling `2^{n/2 + √n √(2 log₂ 5)}` (Theorem 1, Eq. 13). -/
noncomputable def depthScalingBound (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) / 2 + Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5))

/-- Formula for `depthScalingBound`. -/
lemma depthScalingBound_eq (n : ℕ) :
    depthScalingBound n =
      (2 : ℝ) ^ ((n : ℝ) / 2 + Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5)) := by rfl

lemma p0Const_pos (n : ℕ) {q : ℕ} (hq : 1 ≤ q) : 0 < p0Const n q := by
  rw [p0Const_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : 0 ≤ alphaStar n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [alphaStar_eq]; simp
    · exact (alphaStar_pos hn).le
  have h5 : 0 < (5 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : 0 < ((q : ℝ) + 1) ^ ((1 : ℝ) / (q : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hnum : 0 < Real.pi * (2 * alphaStar n * ((n : ℝ) + 1) + 1) := by positivity
  have hden : 0 < 2 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (((q : ℝ) + 1) ^ ((1 : ℝ) / (q : ℝ))) := by
    positivity
  exact div_pos hnum hden

lemma pReal_pos (n : ℕ) {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) : 0 < pReal n q ε := by
  rw [pReal_eq]
  have hp0 := p0Const_pos n hq
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2n : 0 < Real.sqrt ((2 : ℝ) ^ n) := by positivity
  have hbase : 0 < 2 * Real.pi * ((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n) / (5 * ε) := by
    positivity
  have hrpow : 0 < (2 * Real.pi * ((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n) / (5 * ε)) ^
      ((1 : ℝ) / (q : ℝ)) := Real.rpow_pos_of_pos hbase _
  positivity

/-- Section III (line 320): `p_0 < 1 / 2` for `n ≥ 40` and all `q ≥ 1`. -/
theorem p0Const_lt_half {n q : ℕ} (hn : 40 ≤ n) (hq : 1 ≤ q) : p0Const n q < 1 / 2 := by
  rw [p0Const_eq]
  have hn1 : 1 ≤ n := by omega
  have hnr : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have ha_le : alphaStar n ≤ 1 / (n : ℝ) + 8 / (n : ℝ) ^ 2 := by
    have h := abs_alphaStar_sub_inv_le hn1
    rw [abs_le] at h
    linarith
  have hprod_le : 2 * alphaStar n * ((n : ℝ) + 1) + 1 ≤ 3.5 := by
    have h1 : alphaStar n * ((n : ℝ) + 1) ≤ (1 / (n : ℝ) + 8 / (n : ℝ) ^ 2) * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right ha_le (by positivity)
    have h2 : (1 / (n : ℝ) + 8 / (n : ℝ) ^ 2) * ((n : ℝ) + 1) =
        1 + 9 / (n : ℝ) + 8 / (n : ℝ) ^ 2 := by
      field_simp [hn_pos.ne']; ring
    have h9 : 9 / (n : ℝ) ≤ 9 / 40 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    have h8 : 8 / (n : ℝ) ^ 2 ≤ 8 / 1600 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hnum_lt : Real.pi * (2 * alphaStar n * ((n : ℝ) + 1) + 1) < 3.15 * 3.5 := by
    have ha_nn : 0 ≤ alphaStar n := (alphaStar_pos hn1).le
    have hpos_f : 0 < 2 * alphaStar n * ((n : ℝ) + 1) + 1 := by positivity
    calc
      Real.pi * (2 * alphaStar n * ((n : ℝ) + 1) + 1)
          < 3.15 * (2 * alphaStar n * ((n : ℝ) + 1) + 1) :=
            mul_lt_mul_of_pos_right hpi_lt hpos_f
      _ ≤ 3.15 * 3.5 := mul_le_mul_of_nonneg_left hprod_le (by norm_num)
  have h5_eq : (5 : ℝ) ^ ((3 : ℝ) / 2) = 5 * Real.sqrt 5 := by
    have h32 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add (by norm_num : (0 : ℝ) < 5), Real.rpow_one, Real.sqrt_eq_rpow]
  have hsqrt5 : (2.23 : ℝ) < Real.sqrt 5 := by
    have hsq : (2.23 : ℝ) ^ 2 < 5 := by norm_num
    exact Real.lt_sqrt_of_sq_lt hsq
  have hq1 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ ((1 : ℝ) / (q : ℝ)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hden_ge : 22.3 < 2 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (((q : ℝ) + 1) ^ ((1 : ℝ) / (q : ℝ))) := by
    have h5_gt : (22.3 : ℝ) < 2 * (5 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [h5_eq]; linarith
    have hmul := mul_le_mul_of_nonneg_left hq1 (show (0 : ℝ) ≤ 2 * (5 : ℝ) ^ ((3 : ℝ) / 2) by
      rw [h5_eq]; positivity)
    linarith
  rw [div_lt_iff₀ (by linarith)]
  linarith

private lemma pReal_div_stages_pow_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    (pReal n (2 * k) ε / (suzukiStages k : ℝ)) ^ (2 * k) =
      (4 * (suzukiStages k : ℝ) ^ (2 * k + 1) * ((n : ℝ) + 1) *
        (2 * alphaStar n * ((n : ℝ) + 1) + 1) ^ (2 * k) * (tStar n) ^ (2 * k + 1)) /
        (ε * ((2 * k + 1 : ℕ) : ℝ)) := by
  have hq_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  have hq_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := hq_pos.ne'
  have h5_pos : (0 : ℝ) < (5 : ℝ) := by norm_num
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2n_pos : 0 < Real.sqrt ((2 : ℝ) ^ n) := by positivity
  have hst_eq : (suzukiStages k : ℝ) = (5 : ℝ) ^ (k - 1) := by
    rw [suzukiStages_eq]; push_cast; rfl
  have hst_pos : (0 : ℝ) < (suzukiStages k : ℝ) := by rw [hst_eq]; positivity
  -- Simplify rpow^(2k) for the two 1/(2k)-th roots:
  have hq1_pow : ((((2 * k : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) ^ (2 * k) =
      ((2 * k + 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq_ne, Real.rpow_one]
    push_cast; ring
  have hbase_nn : 0 ≤ 2 * Real.pi * ((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n) / (5 * ε) := by
    positivity
  have hbase_pow :
      ((2 * Real.pi * ((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n) / (5 * ε)) ^
        ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) ^ (2 * k) =
      2 * Real.pi * ((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n) / (5 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, one_div_mul_cancel hq_ne, Real.rpow_one]
  have h5_32 : ((5 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 * k) = (5 : ℝ) ^ (3 * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h5_pos.le, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have h5_comb :
      ((5 : ℝ) ^ (2 * k)) ^ (2 * k) / ((5 : ℝ) ^ (3 * k) * 5 * ((5 : ℝ) ^ (k - 1)) ^ (2 * k)) =
        ((5 : ℝ) ^ (k - 1)) ^ (2 * k + 1) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    have hmul : (5 : ℝ) ^ (3 * k) * (5 : ℝ) * (5 : ℝ) ^ ((k - 1) * (2 * k)) =
        (5 : ℝ) ^ (3 * k + 1 + (k - 1) * (2 * k)) := by
      rw [pow_add, pow_add, pow_one]
    rw [hmul, div_eq_iff (by positivity)]
    rw [← pow_add]
    congr 1
    have h1 : 2 * k * (2 * k) = (k - 1) * (2 * k + 1) + (3 * k + 1 + (k - 1) * (2 * k)) := by
      zify [hk]; ring
    exact h1
  rw [pReal_eq, p0Const_eq, div_pow, mul_pow, mul_pow, mul_pow, div_pow, mul_pow, mul_pow,
    mul_pow, hq1_pow, hbase_pow, h5_32, hst_eq, tStar_eq, mul_pow, div_pow]
  have hdenom : (2 : ℝ) ^ (2 * k + 1) = (2 : ℝ) ^ (2 * k) * 2 := pow_succ _ _
  have hpi_pow : Real.pi ^ (2 * k + 1) = Real.pi ^ (2 * k) * Real.pi := pow_succ _ _
  have hsq_pow : Real.sqrt ((2 : ℝ) ^ n) ^ (2 * k + 1) =
      Real.sqrt ((2 : ℝ) ^ n) ^ (2 * k) * Real.sqrt ((2 : ℝ) ^ n) := pow_succ _ _
  rw [hdenom, hpi_pow, hsq_pow]
  have h5_ne1 : (5 : ℝ) ^ (3 * k) ≠ 0 := by positivity
  have h5_ne2 : ((5 : ℝ) ^ (k - 1)) ^ (2 * k) ≠ 0 := by positivity
  have h2_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have hq1_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h5_id : ((5 : ℝ) ^ (2 * k)) ^ (2 * k) =
      ((5 : ℝ) ^ (k - 1)) ^ (2 * k + 1) * ((5 : ℝ) ^ (3 * k) * 5 * ((5 : ℝ) ^ (k - 1)) ^ (2 * k)) :=
    (div_eq_iff (by positivity)).mp h5_comb
  field_simp [h5_ne1, h5_ne2, h2_ne, hq1_ne, hε.ne']
  rw [h5_id]
  ring

/-- Section III, Eq. (23): if `r ≥ pReal n (2k) ε / Υ_{2k}` (equivalently depth
`p = r Υ_{2k} ≥ pReal n (2k) ε`), then the `2k`-th order Suzuki-Trotter approximation of
`U(α*, t*)` has spectral-norm error at most `ε`. -/
theorem ctqw_trotter_error_le_of_r_ge (n : ℕ) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {ε : ℝ}
    (hε : 0 < ε) (hr_ge : pReal n (2 * k) ε / (suzukiStages k : ℝ) ≤ (r : ℝ)) :
    ‖Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
        (ctqwUnitary n (zeroBitString n) (alphaStar n) (tStar n) -
          (suzukiMatrix k ((-Complex.I) • zeroProjMatrix n)
            ((-Complex.I * (alphaStar n : ℂ)) • mixerMatrix n) (tStar n / r)) ^ r)‖ ≤ ε := by
  let H₁ : Matrix (BitString n) (BitString n) ℂ := (-Complex.I) • zeroProjMatrix n
  let H₂ : Matrix (BitString n) (BitString n) ℂ := (-Complex.I * (alphaStar n : ℂ)) • mixerMatrix n
  have hH₁ : H₁ᴴ = -H₁ := by
    rw [show H₁ = (-Complex.I) • zeroProjMatrix n from rfl, Matrix.conjTranspose_smul,
      Complex.star_def, map_neg, Complex.conj_I, neg_neg, zeroProjMatrix_eq,
      (targetProjMatrix_isHermitian n (zeroBitString n)).eq, neg_smul, neg_neg]
  have hH₂ : H₂ᴴ = -H₂ := by
    simp only [H₂, Matrix.conjTranspose_smul, Complex.star_def, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg, (mixerMatrix_isHermitian n).eq]
    rw [← neg_smul]; congr 1; ring
  have hctqw_eq : ctqwUnitary n (zeroBitString n) (alphaStar n) (tStar n) =
      NormedSpace.exp ((tStar n : ℂ) • (H₁ + H₂)) := by
    rw [ctqwUnitary_eq, ctqwHamiltonian_eq]
    congr 1
    simp only [H₁, H₂, zeroProjMatrix_eq, smul_add, smul_smul]
    rw [add_comm]
    congr 1
    · congr 1; ring
    · congr 1; ring
  rw [hctqw_eq]
  have htr := suzukiMatrix_trotter_error_le hk hr hH₁ hH₂ (tStar_pos n).le
  have ha_nn : 0 ≤ alphaStar n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [alphaStar_eq]; simp
    · exact (alphaStar_pos hn).le
  have hdelta := nestedCommNormSum_ctqw_le n (q := 2 * k) (by omega) ha_nn
  have hstep1 :
      (2 * (suzukiStages k : ℝ) ^ (2 * k + 1) * nestedCommNormSum (2 * k) H₁ H₂ *
        (tStar n) ^ (2 * k + 1)) / ((r : ℝ) ^ (2 * k) * ((2 * k + 1 : ℕ) : ℝ)) ≤
      (4 * (suzukiStages k : ℝ) ^ (2 * k + 1) * ((n : ℝ) + 1) *
        (2 * alphaStar n * ((n : ℝ) + 1) + 1) ^ (2 * k) * (tStar n) ^ (2 * k + 1)) /
        ((r : ℝ) ^ (2 * k) * ((2 * k + 1 : ℕ) : ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdelta (show (0 : ℝ) ≤ 2 * (suzukiStages k : ℝ) ^ (2 * k + 1) by
        positivity))
      (pow_nonneg (tStar_pos n).le (2 * k + 1))
    linarith [show 2 * (suzukiStages k : ℝ) ^ (2 * k + 1) *
        (2 * ((n : ℝ) + 1) * (2 * alphaStar n * ((n : ℝ) + 1) + 1) ^ (2 * k)) *
        (tStar n) ^ (2 * k + 1) =
        4 * (suzukiStages k : ℝ) ^ (2 * k + 1) * ((n : ℝ) + 1) *
        (2 * alphaStar n * ((n : ℝ) + 1) + 1) ^ (2 * k) * (tStar n) ^ (2 * k + 1) by ring]
  have hpow_le : (pReal n (2 * k) ε / (suzukiStages k : ℝ)) ^ (2 * k) ≤ (r : ℝ) ^ (2 * k) :=
    pow_le_pow_left₀ (div_nonneg (pReal_pos n (by omega) hε).le (by positivity)) hr_ge (2 * k)
  rw [pReal_div_stages_pow_eq n hk hε] at hpow_le
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hstep2 :
      (4 * (suzukiStages k : ℝ) ^ (2 * k + 1) * ((n : ℝ) + 1) *
        (2 * alphaStar n * ((n : ℝ) + 1) + 1) ^ (2 * k) * (tStar n) ^ (2 * k + 1)) /
        ((r : ℝ) ^ (2 * k) * ((2 * k + 1 : ℕ) : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)] at hpow_le ⊢
    linarith [show ε * ((2 * k + 1 : ℕ) : ℝ) * (r : ℝ) ^ (2 * k) =
      ε * ((r : ℝ) ^ (2 * k) * ((2 * k + 1 : ℕ) : ℝ)) by ring]
  exact htr.trans (hstep1.trans hstep2)

/-! ### Explicit optimal order `kOpt` and depth `pOpt` for Theorem 1 -/

private lemma two_lt_logb_two_five : (2 : ℝ) < Real.logb 2 5 := by
  rw [Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num))]
  have h4 : (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  rw [h4]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private lemma logb_two_five_lt_three : Real.logb 2 5 < 3 := by
  rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num))]
  have h8 : (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  rw [h8]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private noncomputable def qOptReal (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) / (2 * Real.logb 2 5))

private noncomputable def kOpt (n : ℕ) : ℕ :=
  max 1 (Nat.ceil (qOptReal n / 2))

private noncomputable def rOpt (n : ℕ) : ℕ :=
  if n = 0 then 1
  else max 1 (Nat.ceil (pReal n (2 * kOpt n) (1 / (n : ℝ)) / (suzukiStages (kOpt n) : ℝ)))

private noncomputable def pOpt (n : ℕ) : ℕ :=
  rOpt n * suzukiStages (kOpt n)

private lemma pReal_at_kOpt_le {n : ℕ} (hn : 40 ≤ n) :
    pReal n (2 * kOpt n) (1 / (n : ℝ)) ≤ (25 / 2 * Real.exp 21) * depthScalingBound n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnr : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL_lo : (4 : ℝ) < 2 * Real.logb 2 5 := by linarith [two_lt_logb_two_five]
  have hL_hi : 2 * Real.logb 2 5 < 6 := by linarith [logb_two_five_lt_three]
  have hL_pos : 0 < 2 * Real.logb 2 5 := by linarith
  have hq0_pos : 0 < qOptReal n := Real.sqrt_pos.mpr (div_pos hn_pos hL_pos)
  have hq0_gt2 : 2 < qOptReal n := by
    rw [qOptReal]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [lt_div_iff₀ hL_pos]
    linarith
  have hk_eq : kOpt n = Nat.ceil (qOptReal n / 2) := by
    rw [kOpt, max_eq_right]
    exact_mod_cast (show (1 : ℝ) ≤ (Nat.ceil (qOptReal n / 2) : ℝ) by
      linarith [Nat.le_ceil (qOptReal n / 2)])
  set q : ℕ := 2 * kOpt n
  have hq_ge1 : 1 ≤ q := by simp only [q, kOpt]; omega
  have hq_lo : qOptReal n ≤ (q : ℝ) := by
    have h1 : qOptReal n / 2 ≤ (Nat.ceil (qOptReal n / 2) : ℝ) := Nat.le_ceil _
    have hq_cast : (q : ℝ) = 2 * (Nat.ceil (qOptReal n / 2) : ℝ) := by
      simp only [q, hk_eq]; push_cast; ring
    linarith
  have hq_hi : (q : ℝ) ≤ qOptReal n + 2 := by
    have h1 : (Nat.ceil (qOptReal n / 2) : ℝ) < qOptReal n / 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hq_cast : (q : ℝ) = 2 * (Nat.ceil (qOptReal n / 2) : ℝ) := by
      simp only [q, hk_eq]; push_cast; ring
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hp0_lt : p0Const n q < 1 / 2 := p0Const_lt_half hn hq_ge1
  -- Factor `pReal` cleanly into `p0 * √(2^n) * polyFactor * mainFactor`:
  have hsplit_base :
      (2 * Real.pi * ((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n) / (5 * (1 / (n : ℝ)))) ^
          ((1 : ℝ) / (q : ℝ)) =
        (2 * Real.pi * ((n : ℝ) + 1) * (n : ℝ) / 5) ^ ((1 : ℝ) / (q : ℝ)) *
          (Real.sqrt ((2 : ℝ) ^ n)) ^ ((1 : ℝ) / (q : ℝ)) := by
    have heq : 2 * Real.pi * ((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n) / (5 * (1 / (n : ℝ))) =
        (2 * Real.pi * ((n : ℝ) + 1) * (n : ℝ) / 5) * Real.sqrt ((2 : ℝ) ^ n) := by
      field_simp [hn_pos.ne']
    rw [heq, Real.mul_rpow (by positivity) (by positivity)]
  -- Bound the polynomial factor `(2 π (n + 1) n / 5)^{1/q} ≤ exp 21`:
  have hpoly_le :
      (2 * Real.pi * ((n : ℝ) + 1) * (n : ℝ) / 5) ^ ((1 : ℝ) / (q : ℝ)) ≤ Real.exp 21 := by
    have hbase_le : 2 * Real.pi * ((n : ℝ) + 1) * (n : ℝ) / 5 ≤ 4 * (n : ℝ) ^ 2 := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have h1 : 2 * Real.pi / 5 < 2 := by linarith
      have h2 : ((n : ℝ) + 1) * (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
      nlinarith [show 2 * Real.pi * ((n : ℝ) + 1) * (n : ℝ) / 5 =
        (2 * Real.pi / 5) * (((n : ℝ) + 1) * (n : ℝ)) by ring]
    have hstep1 :
        (2 * Real.pi * ((n : ℝ) + 1) * (n : ℝ) / 5) ^ ((1 : ℝ) / (q : ℝ)) ≤
          (4 * (n : ℝ) ^ 2) ^ ((1 : ℝ) / (q : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
    have hlog_le : Real.log (4 * (n : ℝ) ^ 2) / (q : ℝ) ≤ 21 := by
      have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsqn_ge1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by linarith)
      have h4n : 4 * (n : ℝ) ^ 2 = 4 * (Real.sqrt (n : ℝ)) ^ 4 := by
        have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have : Real.sqrt (n : ℝ) ^ 4 = (Real.sqrt (n : ℝ) ^ 2) ^ 2 := by ring
        rw [this, hsq]
      have hlog4 : Real.log 4 ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hlogsq : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hsqn_pos]
      have hlog_num : Real.log (4 * (n : ℝ) ^ 2) ≤ 7 * Real.sqrt (n : ℝ) := by
        rw [h4n, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; linarith
      have hq_ge : Real.sqrt (n : ℝ) / 3 ≤ (q : ℝ) := by
        have hsqrtL : Real.sqrt (2 * Real.logb 2 5) ≤ 3 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
        have hq0_eq : qOptReal n = Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.logb 2 5) :=
          Real.sqrt_div hn_pos.le _
        have hdiv := div_le_div_of_nonneg_left hsqn_pos.le (Real.sqrt_pos.mpr hL_pos) hsqrtL
        linarith
      rw [div_le_iff₀ hq_pos]
      nlinarith
    have hstep2 : (4 * (n : ℝ) ^ 2) ^ ((1 : ℝ) / (q : ℝ)) ≤ Real.exp 21 := by
      rw [Real.rpow_def_of_pos (by positivity)]
      have hmul : Real.log (4 * (n : ℝ) ^ 2) * (1 / (q : ℝ)) =
          Real.log (4 * (n : ℝ) ^ 2) / (q : ℝ) := by ring
      exact Real.exp_le_exp.mpr (by linarith)
    exact hstep1.trans hstep2
  -- Bound `(√(2^n))^{1/q} * 5^q ≤ 25 * 2^{√n √(2 log_2 5)}`:
  have hmain_le :
      (Real.sqrt ((2 : ℝ) ^ n)) ^ ((1 : ℝ) / (q : ℝ)) * (5 : ℝ) ^ q ≤
        25 * (2 : ℝ) ^ (Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5)) := by
    have h1 : (Real.sqrt ((2 : ℝ) ^ n)) ^ ((1 : ℝ) / (q : ℝ)) =
        (2 : ℝ) ^ ((n : ℝ) / (2 * (q : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h2 : (5 : ℝ) ^ q = (2 : ℝ) ^ ((q : ℝ) * Real.logb 2 5) := by
      have h5 : (5 : ℝ) = (2 : ℝ) ^ (Real.logb 2 5) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
      conv_lhs => rw [h5]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [h1, h2, ← Real.rpow_add (by norm_num)]
    have hexp_le : (n : ℝ) / (2 * (q : ℝ)) + (q : ℝ) * Real.logb 2 5 ≤
        2 * Real.logb 2 5 + Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5) := by
      have hA : (n : ℝ) / (2 * (q : ℝ)) ≤ (n : ℝ) / (2 * qOptReal n) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith)
      have hB : (q : ℝ) * Real.logb 2 5 ≤ (qOptReal n + 2) * Real.logb 2 5 :=
        mul_le_mul_of_nonneg_right hq_hi (by linarith)
      have hopt_id : (n : ℝ) / (2 * qOptReal n) + qOptReal n * Real.logb 2 5 =
          Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5) := by
        have hq0_sq : qOptReal n ^ 2 = (n : ℝ) / (2 * Real.logb 2 5) :=
          Real.sq_sqrt (div_nonneg hn_pos.le hL_pos.le)
        have hq0_eq : qOptReal n = Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.logb 2 5) :=
          Real.sqrt_div hn_pos.le _
        have hsqn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have hsqL_sq : Real.sqrt (2 * Real.logb 2 5) ^ 2 = 2 * Real.logb 2 5 :=
          Real.sq_sqrt hL_pos.le
        have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hsqL_ne : Real.sqrt (2 * Real.logb 2 5) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
        rw [hq0_eq]
        field_simp [hsqn_ne, hsqL_ne]
        nlinarith [hsqn_sq, hsqL_sq]
      linarith
    have hpow25 : (2 : ℝ) ^ (2 * Real.logb 2 5) = 25 := by
      rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    calc
      (2 : ℝ) ^ ((n : ℝ) / (2 * (q : ℝ)) + (q : ℝ) * Real.logb 2 5)
          ≤ (2 : ℝ) ^ (2 * Real.logb 2 5 + Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (2 : ℝ) ^ (2 * Real.logb 2 5) *
            (2 : ℝ) ^ (Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5)) :=
            Real.rpow_add (by norm_num) _ _
      _ = 25 * (2 : ℝ) ^ (Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5)) := by rw [hpow25]
  -- Combine all factors:
  have hdepth_eq : depthScalingBound n =
      Real.sqrt ((2 : ℝ) ^ n) * (2 : ℝ) ^ (Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5)) := by
    have hsq2 : Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [depthScalingBound_eq, Real.rpow_add (by norm_num), hsq2]
  rw [pReal_eq, hsplit_base, hdepth_eq]
  have hrearr :
      p0Const n q * Real.sqrt ((2 : ℝ) ^ n) *
          ((2 * Real.pi * ((n : ℝ) + 1) * (n : ℝ) / 5) ^ ((1 : ℝ) / (q : ℝ)) *
            (Real.sqrt ((2 : ℝ) ^ n)) ^ ((1 : ℝ) / (q : ℝ))) * (5 : ℝ) ^ q =
        (p0Const n q * Real.sqrt ((2 : ℝ) ^ n)) *
          ((2 * Real.pi * ((n : ℝ) + 1) * (n : ℝ) / 5) ^ ((1 : ℝ) / (q : ℝ))) *
          ((Real.sqrt ((2 : ℝ) ^ n)) ^ ((1 : ℝ) / (q : ℝ)) * (5 : ℝ) ^ q) := by ring
  rw [hrearr]
  have h1 : p0Const n q * Real.sqrt ((2 : ℝ) ^ n) ≤ (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ n) :=
    mul_le_mul_of_nonneg_right hp0_lt.le (Real.sqrt_nonneg _)
  have h2 := mul_le_mul h1 hpoly_le (by positivity) (by positivity)
  have h3 := mul_le_mul h2 hmain_le (by positivity) (by positivity)
  linarith [show (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ n) * Real.exp 21 *
      (25 * (2 : ℝ) ^ (Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5))) =
      25 / 2 * Real.exp 21 *
        (Real.sqrt ((2 : ℝ) ^ n) *
          (2 : ℝ) ^ (Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5))) by ring]

private lemma pOpt_isBigO_depthScalingBound :
    (fun n : ℕ ↦ (pOpt n : ℝ)) =O[atTop] depthScalingBound := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨25 / 2 * Real.exp 21 + 25, Filter.eventually_atTop.mpr ⟨40, fun n hn ↦ ?_⟩⟩
  have hn0 : n ≠ 0 := by omega
  have hL_pos : 0 < 2 * Real.logb 2 5 := by linarith [two_lt_logb_two_five]
  have hL_hi : 2 * Real.logb 2 5 < 6 := by linarith [logb_two_five_lt_three]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnr : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq0_gt2 : 2 < qOptReal n := by
    rw [qOptReal]; refine Real.lt_sqrt_of_sq_lt ?_; rw [lt_div_iff₀ hL_pos]; linarith
  have hk_eq : kOpt n = Nat.ceil (qOptReal n / 2) := by
    rw [kOpt, max_eq_right]
    exact_mod_cast (show (1 : ℝ) ≤ (Nat.ceil (qOptReal n / 2) : ℝ) by
      linarith [Nat.le_ceil (qOptReal n / 2)])
  have hq_hi : ((2 * kOpt n : ℕ) : ℝ) ≤ qOptReal n + 2 := by
    have h1 : (Nat.ceil (qOptReal n / 2) : ℝ) < qOptReal n / 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [hk_eq]; push_cast; linarith
  have hst_pos : (0 : ℝ) < (suzukiStages (kOpt n) : ℝ) := by
    rw [suzukiStages_eq]; positivity
  have hr_le : (rOpt n : ℝ) ≤
      pReal n (2 * kOpt n) (1 / (n : ℝ)) / (suzukiStages (kOpt n) : ℝ) + 1 := by
    simp only [rOpt, hn0, ↓reduceIte]
    have hp_pos : 0 < pReal n (2 * kOpt n) (1 / (n : ℝ)) / (suzukiStages (kOpt n) : ℝ) :=
      div_pos (pReal_pos n (by simp only [kOpt]; omega) (by positivity)) hst_pos
    rcases le_total 1
      (Nat.ceil (pReal n (2 * kOpt n) (1 / (n : ℝ)) / (suzukiStages (kOpt n) : ℝ))) with h1 | h1
    · rw [max_eq_right h1]
      exact (Nat.ceil_lt_add_one hp_pos.le).le
    · rw [max_eq_left h1]
      push_cast; linarith
  have hp_le : (pOpt n : ℝ) ≤ pReal n (2 * kOpt n) (1 / (n : ℝ)) + (suzukiStages (kOpt n) : ℝ) := by
    rw [pOpt, Nat.cast_mul]
    have hmul := mul_le_mul_of_nonneg_right hr_le hst_pos.le
    rw [add_mul, div_mul_cancel₀ _ hst_pos.ne', one_mul] at hmul
    exact hmul
  have hst_le : (suzukiStages (kOpt n) : ℝ) ≤ 25 * depthScalingBound n := by
    have h1 : (suzukiStages (kOpt n) : ℝ) ≤ (5 : ℝ) ^ (2 * kOpt n) := by
      rw [suzukiStages_eq]; push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (5 : ℝ) ^ (2 * kOpt n) = (2 : ℝ) ^ (((2 * kOpt n : ℕ) : ℝ) * Real.logb 2 5) := by
      have h5 : (5 : ℝ) = (2 : ℝ) ^ (Real.logb 2 5) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
      conv_lhs => rw [h5]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hexp_le : ((2 * kOpt n : ℕ) : ℝ) * Real.logb 2 5 ≤
        2 * Real.logb 2 5 + ((n : ℝ) / 2 + Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5)) := by
      have hqL : qOptReal n * Real.logb 2 5 ≤
          Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5) := by
        have hq0_eq : qOptReal n = Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.logb 2 5) :=
          Real.sqrt_div hn_pos.le _
        have hsqL_sq : Real.sqrt (2 * Real.logb 2 5) ^ 2 = 2 * Real.logb 2 5 :=
          Real.sq_sqrt hL_pos.le
        have hsqL_pos : 0 < Real.sqrt (2 * Real.logb 2 5) := Real.sqrt_pos.mpr hL_pos
        rw [hq0_eq, div_mul_eq_mul_div, div_le_iff₀ hsqL_pos]
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have hmul := mul_le_mul_of_nonneg_right hq_hi (show 0 ≤ Real.logb 2 5 by linarith)
      linarith
    have hpow25 : (2 : ℝ) ^ (2 * Real.logb 2 5) = 25 := by
      rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    calc
      (suzukiStages (kOpt n) : ℝ) ≤ (5 : ℝ) ^ (2 * kOpt n) := h1
      _ = (2 : ℝ) ^ (((2 * kOpt n : ℕ) : ℝ) * Real.logb 2 5) := h2
      _ ≤ (2 : ℝ) ^ (2 * Real.logb 2 5 +
            ((n : ℝ) / 2 + Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = 25 * depthScalingBound n := by
          rw [Real.rpow_add (by norm_num), hpow25, depthScalingBound_eq]
  have hdepth_pos : 0 < depthScalingBound n := by
    rw [depthScalingBound_eq]; exact Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_pos hdepth_pos]
  linarith [pReal_at_kOpt_le hn]

/-! ### Theorem 1: Complexity of search via QAOA (`main.tex:221-229`) -/

/-- **Theorem 1 (Complexity of search via QAOA, `main.tex:221-229`)**:
There exists a QAOA circuit family of depth `p(n) = O(2^{n/2 + √n √(2 log₂ 5)})` with canonical
angles `γ_k ∈ [0, 2π)` and `β_k ∈ [0, π)` that prepares a state achieving overlap
`|⟨w | ψ_p(γ, β)⟩|² = 1 + O(1 / n)` for every target bitstring family `w : ∀ n, BitString n`. -/
theorem complexity_search_via_qaoa :
    ∃ (p : ℕ → ℕ) (γ β : ∀ n : ℕ, Fin (p n) → ℝ),
      (∀ n j, γ n j ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ n j, β n j ∈ Set.Ico 0 Real.pi) ∧
      ((fun n : ℕ ↦ (p n : ℝ)) =O[atTop] depthScalingBound) ∧
      (∀ w : ∀ n : ℕ, BitString n,
        (fun n : ℕ ↦ qaoaOverlap n (w n) (p n) (γ n) (β n) - 1) =O[atTop]
          (fun n : ℕ ↦ 1 / (n : ℝ))) := by
  have hk_ge1 : ∀ n : ℕ, 1 ≤ kOpt n := fun n ↦ le_max_left _ _
  have hr_ge1 : ∀ n : ℕ, 1 ≤ rOpt n := fun n ↦ by
    unfold rOpt
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hex : ∀ n : ℕ,
      ∃ γ β : Fin (pOpt n) → ℝ,
        (∀ j, γ j ∈ Set.Ico 0 (2 * Real.pi)) ∧
        (∀ j, β j ∈ Set.Ico 0 Real.pi) ∧
        ∃ (γ₀ β₀ : Fin (pOpt n) → ℝ) (φ : ℂ),
          ‖φ‖ = 1 ∧
          Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
            ((suzukiMatrix (kOpt n) ((-Complex.I) • zeroProjMatrix n)
              ((-Complex.I * (alphaStar n : ℂ)) • mixerMatrix n) (tStar n / rOpt n)) ^ rOpt n)
            (plusState n) = φ • qaoaState n (zeroBitString n) (pOpt n) γ₀ β₀ ∧
          qaoaOverlap n (zeroBitString n) (pOpt n) γ β =
            qaoaOverlap n (zeroBitString n) (pOpt n) γ₀ β₀ := by
    intro n
    rcases suzuki_pow_apply_plusState_eq_phase_qaoaState n (hk_ge1 n) (hr_ge1 n)
      (alphaStar n) (tStar n) with ⟨γ₀, β₀, φ, hφ, hstate⟩
    rcases exists_reduced_qaoa_angles n (zeroBitString n) (pOpt n) γ₀ β₀ with
      ⟨γ, β, hγ, hβ, hovl⟩
    exact ⟨γ, β, hγ, hβ, γ₀, β₀, φ, hφ, hstate, hovl⟩
  choose γ β hγ hβ hraw using hex
  refine ⟨pOpt, γ, β, hγ, hβ, pOpt_isBigO_depthScalingBound, ?_⟩
  intro w
  rw [Asymptotics.isBigO_iff]
  refine ⟨5001, Filter.eventually_atTop.mpr ⟨600, fun n hn ↦ ?_⟩⟩
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rcases hraw n with ⟨γ₀, β₀, φ, hφ, hstate, hovl_red⟩
  -- Step 1: Bound `|qaoaOverlap - ctqwOverlap| ≤ 1 / n` via `abs_measureProb_sub_le_norm_sub`.
  let ψ_ctqw : Cslib.Quantum.Qubits n := ctqwState n (zeroBitString n) (alphaStar n) (tStar n)
  let ψ_trot : Cslib.Quantum.Qubits n := φ • qaoaState n (zeroBitString n) (pOpt n) γ₀ β₀
  have hnorm_ctqw : ‖ψ_ctqw‖ = 1 := norm_ctqwState n (zeroBitString n) (alphaStar n) (tStar n)
  have hnorm_trot : ‖ψ_trot‖ = 1 := by
    simp only [ψ_trot, norm_smul, hφ, norm_qaoaState, mul_one]
  have hmeas_trot : Cslib.Quantum.measureProb ψ_trot {zeroBitString n} =
      qaoaOverlap n (zeroBitString n) (pOpt n) γ₀ β₀ := by
    rw [qaoaOverlap_eq_measureProb]
    simp only [ψ_trot, Cslib.Quantum.measureProb, Finset.sum_singleton, PiLp.smul_apply,
      smul_eq_mul, norm_mul, hφ, one_mul]
  have hmeas_ctqw : Cslib.Quantum.measureProb ψ_ctqw {zeroBitString n} =
      ctqwOverlap n (zeroBitString n) (alphaStar n) (tStar n) :=
    (ctqwOverlap_eq_measureProb n (zeroBitString n) (alphaStar n) (tStar n)).symm
  have hdiff_ovl :
      |qaoaOverlap n (zeroBitString n) (pOpt n) γ₀ β₀ -
          ctqwOverlap n (zeroBitString n) (alphaStar n) (tStar n)| ≤ 1 / (n : ℝ) := by
    rw [← hmeas_trot, ← hmeas_ctqw]
    have hcs := Cslib.Quantum.abs_measureProb_sub_le_norm_sub hnorm_trot hnorm_ctqw
      {zeroBitString n}
    have hvec_diff : ψ_trot - ψ_ctqw =
        -(Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
          (ctqwUnitary n (zeroBitString n) (alphaStar n) (tStar n) -
            (suzukiMatrix (kOpt n) ((-Complex.I) • zeroProjMatrix n)
              ((-Complex.I * (alphaStar n : ℂ)) • mixerMatrix n) (tStar n / rOpt n)) ^ rOpt n)
          (plusState n)) := by
      simp only [ψ_trot, ψ_ctqw, ← hstate, ctqwState_eq, map_sub, sub_apply]
      abel
    have hnorm_diff : ‖ψ_trot - ψ_ctqw‖ ≤ 1 / (n : ℝ) := by
      rw [hvec_diff, norm_neg]
      have hr_ge : pReal n (2 * kOpt n) (1 / (n : ℝ)) / (suzukiStages (kOpt n) : ℝ) ≤
          (rOpt n : ℝ) := by
        simp only [rOpt, hn0, ↓reduceIte]
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hop := ctqw_trotter_error_le_of_r_ge n (hk_ge1 n) (hr_ge1 n)
        (by positivity : (0 : ℝ) < 1 / (n : ℝ)) hr_ge
      calc
        ‖Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) _ (plusState n)‖
            ≤ ‖Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
                (ctqwUnitary n (zeroBitString n) (alphaStar n) (tStar n) -
                  (suzukiMatrix (kOpt n) ((-Complex.I) • zeroProjMatrix n)
                    ((-Complex.I * (alphaStar n : ℂ)) • mixerMatrix n) (tStar n / rOpt n)) ^
                      rOpt n)‖ * ‖plusState n‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = ‖Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
              (ctqwUnitary n (zeroBitString n) (alphaStar n) (tStar n) -
                (suzukiMatrix (kOpt n) ((-Complex.I) • zeroProjMatrix n)
                  ((-Complex.I * (alphaStar n : ℂ)) • mixerMatrix n) (tStar n / rOpt n)) ^
                    rOpt n)‖ := by rw [norm_plusState, mul_one]
        _ ≤ 1 / (n : ℝ) := hop
    exact hcs.trans hnorm_diff
  -- Step 2: Combine with `ctqwOverlap` bound `1 - ctqwOverlap ≤ 5000 / n` and target independence:
  have hctqw_le1 : ctqwOverlap n (zeroBitString n) (alphaStar n) (tStar n) ≤ 1 :=
    ctqwOverlap_le_one n (zeroBitString n) (alphaStar n) (tStar n)
  have hctqw_err :
      |ctqwOverlap n (zeroBitString n) (alphaStar n) (tStar n) - 1| ≤ 5000 / (n : ℝ) := by
    rw [abs_le]
    exact ⟨by linarith [one_sub_ctqwOverlap_opt_le hn],
      by linarith [hctqw_le1, show (0 : ℝ) ≤ 5000 / (n : ℝ) by positivity]⟩
  rw [qaoaOverlap_target_indep n (w n), hovl_red, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
  have htri :
      |qaoaOverlap n (zeroBitString n) (pOpt n) γ₀ β₀ - 1| ≤
        |qaoaOverlap n (zeroBitString n) (pOpt n) γ₀ β₀ -
            ctqwOverlap n (zeroBitString n) (alphaStar n) (tStar n)| +
          |ctqwOverlap n (zeroBitString n) (alphaStar n) (tStar n) - 1| := by
    have heq : qaoaOverlap n (zeroBitString n) (pOpt n) γ₀ β₀ - 1 =
        (qaoaOverlap n (zeroBitString n) (pOpt n) γ₀ β₀ -
            ctqwOverlap n (zeroBitString n) (alphaStar n) (tStar n)) +
          (ctqwOverlap n (zeroBitString n) (alphaStar n) (tStar n) - 1) := by ring
    rw [heq]; exact abs_add_le _ _
  linarith [show (5001 : ℝ) * (1 / (n : ℝ)) = 1 / (n : ℝ) + 5000 / (n : ℝ) by ring]

/-! ### Remark 1: Complexity comparison (`main.tex:324-335`) -/

/-- **Remark 1 (Complexity comparison, `main.tex:324-335`)**:
Setting `N = 2^n`, the QAOA depth scaling `2^{n/2 + √n √(2 log₂ 5)}` strictly exceeds Grover's
`O(N^{1/2})` yet is strictly smaller than `O(N^{1/2 + c})` for every `c > 0` (and in particular
strictly smaller than classical search `O(N)`). -/
theorem complexity_comparison :
    ((fun n : ℕ ↦ Real.sqrt ((2 : ℝ) ^ n)) =o[atTop] depthScalingBound) ∧
    (depthScalingBound =o[atTop] (fun n : ℕ ↦ (2 : ℝ) ^ n)) ∧
    (∀ c : ℝ, 0 < c →
      depthScalingBound =o[atTop] (fun n : ℕ ↦ ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 2 + c))) := by
  have hL_pos : 0 < 2 * Real.logb 2 5 := by linarith [two_lt_logb_two_five]
  have hsqL_pos : 0 < Real.sqrt (2 * Real.logb 2 5) := Real.sqrt_pos.mpr hL_pos
  have hpoly : ∀ c : ℝ, 0 < c →
      depthScalingBound =o[atTop] (fun n : ℕ ↦ ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 2 + c)) := by
    intro c hc
    rw [Asymptotics.isLittleO_iff_tendsto' (Filter.Eventually.of_forall fun n h ↦ by
      have : (0 : ℝ) < ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 2 + c) := Real.rpow_pos_of_pos (by positivity) _
      exact absurd h this.ne')]
    have hratio : ∀ n : ℕ,
        depthScalingBound n / ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 2 + c) =
          (2 : ℝ) ^ (Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5) - c * (n : ℝ)) := by
      intro n
      rw [depthScalingBound_eq, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_sub (by norm_num)]
      congr 1; ring
    simp_rw [hratio]
    let r : ℝ := (2 : ℝ) ^ (-(c / 2))
    have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos (by norm_num) _).le
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have htend : Tendsto (fun n : ℕ ↦ r ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
        (Real.rpow_pos_of_pos (by norm_num) _).le) ?_ htend
    let N0 : ℕ := Nat.ceil ((2 * Real.sqrt (2 * Real.logb 2 5) / c) ^ 2) + 1
    refine Filter.eventually_atTop.mpr ⟨N0, fun n hn ↦ ?_⟩
    have hsqn_ge : 2 * Real.sqrt (2 * Real.logb 2 5) / c ≤ Real.sqrt (n : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h1 : (Nat.ceil ((2 * Real.sqrt (2 * Real.logb 2 5) / c) ^ 2) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Nat.ceil _ ≤ n by omega)
      exact (Nat.le_ceil _).trans h1
    have hexp_le : Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5) - c * (n : ℝ) ≤
        -(c / 2) * (n : ℝ) := by
      have hsqn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hmul : 2 * Real.sqrt (2 * Real.logb 2 5) ≤ c * Real.sqrt (n : ℝ) := by
        rw [mul_comm c (Real.sqrt (n : ℝ))]
        exact (div_le_iff₀ hc).mp hsqn_ge
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (n : ℝ))
      nlinarith [hsqn_sq]
    have hr_pow : r ^ n = (2 : ℝ) ^ (-(c / 2) * (n : ℝ)) := by
      simp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [hr_pow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  refine ⟨?_, ?_, hpoly⟩
  · -- Part 1: `√(2^n) =o[atTop] depthScalingBound`
    rw [Asymptotics.isLittleO_iff_tendsto' (Filter.Eventually.of_forall fun n h ↦ by
      have : 0 < depthScalingBound n := by
        rw [depthScalingBound_eq]; exact Real.rpow_pos_of_pos (by norm_num) _
      exact absurd h this.ne')]
    have hratio : ∀ n : ℕ,
        Real.sqrt ((2 : ℝ) ^ n) / depthScalingBound n =
          (2 : ℝ) ^ (-(Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5))) := by
      intro n
      rw [depthScalingBound_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_sub (by norm_num)]
      congr 1; ring
    simp_rw [hratio]
    -- Show `2 ^ (-√n * √L) → 0` via `0 ≤ 2 ^ (-√n * √L) ≤ 1 / (√n * √L * log 2)` for `n ≥ 1`:
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have htend : Tendsto (fun n : ℕ ↦ 1 / (Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5) *
        Real.log 2)) atTop (nhds 0) := by
      have hsq_inf : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hmul_inf : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) *
          (Real.sqrt (2 * Real.logb 2 5) * Real.log 2)) atTop atTop :=
        hsq_inf.atTop_mul_const (mul_pos hsqL_pos hlog2)
      have hmul_inf' : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5) *
          Real.log 2) atTop atTop := by
        simpa only [mul_assoc] using hmul_inf
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hmul_inf'
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
        (Real.rpow_pos_of_pos (by norm_num) _).le) ?_ htend
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    set x : ℝ := Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5) * Real.log 2
    have hx_pos : 0 < x := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    have hrpow_eq : (2 : ℝ) ^ (-(Real.sqrt (n : ℝ) * Real.sqrt (2 * Real.logb 2 5))) =
        (Real.exp x)⁻¹ := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg]
      congr 1; simp only [x]; ring
    rw [hrpow_eq, one_div]
    exact inv_anti₀ hx_pos (by linarith [Real.add_one_le_exp x])
  · -- Part 2: `depthScalingBound =o[atTop] (2^n)` is the `c = 1 / 2` case of `hpoly`:
    have h := hpoly (1 / 2) (by norm_num)
    have heq : (fun n : ℕ ↦ ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 2 + 1 / 2)) =
        fun n : ℕ ↦ (2 : ℝ) ^ n := by
      funext n
      have h1 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
      rw [h1, Real.rpow_one]
    rwa [heq] at h

/-! ### Concrete non-vacuity witnesses (`n = 2`, nontrivial target `w ≠ 0^2`) -/

/-- Non-vacuity witness: the symmetric subspace on `n = 2` qubits has complex dimension `3`. -/
theorem symmetricSubspace_finrank_two : Module.finrank ℂ (symmetricSubspace 2) = 3 :=
  finrank_symmetricSubspace 2

/-- Non-vacuity witness: `α*(2) = 5 / 16`. -/
theorem alphaStar_two_eq : alphaStar 2 = 5 / 16 := by
  rw [alphaStar_eq]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc]
  simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), binomProb_eq]
  norm_num

/-- Non-vacuity witness: for `n = 2` and nontrivial target bitstring `w = 11 ≠ 00`, the QAOA
overlap lies in `[0, 1]` and matches the `00`-target overlap. -/
theorem nontrivial_target_qaoaOverlap_witness :
    (fun _ : Fin 2 ↦ true) ≠ zeroBitString 2 ∧
    0 ≤ qaoaOverlap 2 (fun _ ↦ true) 1 (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 4) ∧
    qaoaOverlap 2 (fun _ ↦ true) 1 (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 4) ≤ 1 ∧
    qaoaOverlap 2 (fun _ ↦ true) 1 (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 4) =
      qaoaOverlap 2 (zeroBitString 2) 1 (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 4) := by
  refine ⟨?_, qaoaOverlap_nonneg 2 _ 1 _ _, qaoaOverlap_le_one 2 _ 1 _ _,
    qaoaOverlap_target_indep 2 _ 1 _ _⟩
  intro h
  have := congrFun h 0
  simp [zeroBitString_apply] at this

/-- Non-vacuity witness: `p_0 < 1 / 2` holds concretely at `n = 40, q = 2`. -/
theorem p0Const_witness_40_2 : p0Const 40 2 < 1 / 2 :=
  p0Const_lt_half (n := 40) (q := 2) le_rfl (by omega)

end Papers.arxiv_2403_15540
