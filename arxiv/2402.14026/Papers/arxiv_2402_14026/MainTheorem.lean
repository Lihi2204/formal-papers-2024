module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Probability Tools for
   Sequential Random Projection", arXiv:2402.14026, https://arxiv.org/abs/2402.14026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14026.Defs
public import Papers.arxiv_2402_14026.SphereAndMixtures
public import Papers.arxiv_2402_14026.StoppedSupermartingale

/-!
# Main Sequential Random Projection Theorem

This module proves the stopped quadratic variation bounds, parameter configuration sufficiency,
main sequential Johnson–Lindenstrauss theorem, and matrix-vector
formulation for `arXiv:2402.14026` (*Probability Tools for
Sequential Random Projection*, Yingru Li).

## Main declarations

- `Papers.arxiv_2402_14026.stoppedVarSumSq_le_quad`,
  `Papers.arxiv_2402_14026.stoppedVarSumSq_ae_le_det`: pathwise and deterministic upper bounds
  on `(B_T^τ)^2`.
- `Papers.arxiv_2402_14026.config_L_M_suffices`: sufficiency of `L_T` and `M` for the stopped
  concentration inequality.
- `Papers.arxiv_2402_14026.sequential_random_projection`: main non-asymptotic sequential
  random projection theorem.
- `Papers.arxiv_2402_14026.sequential_random_projection_matrix_form`: matrix-vector formulation
  `(1 - ε) ‖x_t‖_2^2 ≤ ‖Π_t x_t‖_2^2 ≤ (1 + ε) ‖x_t‖_2^2`.

## Source correspondence

Corresponds to `arXiv:2402.14026`:
- `sections/tools.tex:60-89`:
  `sequential_random_projection`, `sequential_random_projection_matrix_form`.
- `sections/proofs.tex:125-223`: `stoppedVarSumSq_le_quad`, `stoppedVarSumSq_ae_le_det`,
  `config_L_M_suffices`, `sequential_random_projection`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2402_14026

/-! ### 1. Stopped Variance Bounds & Parameter Configuration -/

section ConfigAndVariance

private lemma sum_Icc_sq_eq_sqSum_sub {Ω : Type*} (x : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.Icc 1 N, (x i ω) ^ 2 = sqSum x N ω - (x 0 ω) ^ 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, sqSum_succ]
    ring

private lemma sum_Icc_pred_cast_le (T : ℕ) :
    ∑ i ∈ Finset.Icc 1 T, ((i - 1 : ℕ) : ℝ) ≤ (T : ℝ) ^ 2 / 2 := by
  have hnat : 2 * ∑ i ∈ Finset.Icc 1 T, (i - 1) ≤ T * T := by
    induction T with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Nat.add_sub_cancel]
      nlinarith
  have hcast : (2 : ℝ) * ∑ i ∈ Finset.Icc 1 T, ((i - 1 : ℕ) : ℝ) ≤ (T : ℝ) ^ 2 := by
    have h1 : ((2 * ∑ i ∈ Finset.Icc 1 T, (i - 1) : ℕ) : ℝ) ≤ ((T * T : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at h1
    linarith
  linarith

/-- Pathwise quadratic upper bound on `(B_T^τ)^2` (`\label{eq:B-upper-bound-1}`,
`sections/proofs.tex:176-181`):
`(B_T^τ)^2 ≤ (4 c_0 (1 + ε) / M) (S_{T ∧ τ} - x_0^2) S_{T ∧ τ}`. -/
theorem stoppedVarSumSq_le_quad {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {c₀ ε : ℝ} (hc₀ : 0 ≤ c₀) (hε : -1 ≤ ε) (M : ℕ)
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (T : ℕ) (ω : Ω) :
    stoppedVarSumSq c₀ M x z ε T T ω ≤
      (4 * c₀ * (1 + ε) / (M : ℝ)) *
        (sqSum x (min T (firstViolationNat (goodEvent x z ε) T ω)) ω - (x 0 ω) ^ 2) *
        sqSum x (min T (firstViolationNat (goodEvent x z ε) T ω)) ω := by
  set τ := firstViolationNat (goodEvent x z ε) T ω
  set N := min T τ
  have hN_le_T : N ≤ T := min_le_left T τ
  have hN_le_τ : N ≤ τ := min_le_right T τ
  have hpref : (0 : ℝ) ≤ 4 * c₀ * (1 + ε) / (M : ℝ) := by
    have h1 : (0 : ℝ) ≤ 4 * c₀ * (1 + ε) := by nlinarith
    exact div_nonneg h1 (Nat.cast_nonneg M)
  have hsplit : stoppedVarSumSq c₀ M x z ε T T ω =
      ∑ i ∈ Finset.Icc 1 N, (4 * c₀ * (1 + ε) / (M : ℝ)) * (x i ω) ^ 2 * sqSum x (i - 1) ω := by
    change ∑ i ∈ Finset.Icc 1 T, stoppedVarStepSq c₀ M x z ε T i ω = _
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hN_le_T)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [stoppedVarStepSq_succ, ite_eq_left_iff.mpr (fun h ↦ absurd (hiN.trans hN_le_τ) h),
        Nat.succ_sub_one]
      ring
    · intro i hi hnot
      obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hgt : ¬ (k + 1 ≤ τ) := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h1 | h2
        · omega
        · have : min T τ < k + 1 := h2
          omega
      rw [stoppedVarStepSq_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hgt), mul_zero]
  rw [hsplit]
  calc ∑ i ∈ Finset.Icc 1 N, (4 * c₀ * (1 + ε) / (M : ℝ)) * (x i ω) ^ 2 * sqSum x (i - 1) ω
      ≤ ∑ i ∈ Finset.Icc 1 N, (4 * c₀ * (1 + ε) / (M : ℝ)) * (x i ω) ^ 2 * sqSum x N ω := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiN : i - 1 ≤ N := (Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2
        exact mul_le_mul_of_nonneg_left (sqSum_mono x hiN ω)
          (mul_nonneg hpref (sq_nonneg (x i ω)))
    _ = (4 * c₀ * (1 + ε) / (M : ℝ)) *
          (∑ i ∈ Finset.Icc 1 N, (x i ω) ^ 2) * sqSum x N ω := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (4 * c₀ * (1 + ε) / (M : ℝ)) *
          (sqSum x N ω - (x 0 ω) ^ 2) * sqSum x N ω := by
        rw [sum_Icc_sq_eq_sqSum_sub]

/-- Almost-sure deterministic upper bound on `(B_T^τ)^2` (`sections/proofs.tex:183-186`):
when `(x_t)_{t ≥ 1}` is `c_x`-square-bounded (`0 ≤ c_x`),
`(B_T^τ)^2 ≤ (4 c_0 (1 + ε) / M) (c_x x_0^2 T + c_x^2 T^2 / 2)` almost surely. -/
theorem stoppedVarSumSq_ae_le_det {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [Module ℝ E] {P : Measure Ω}
    {c₀ c_x ε : ℝ} (hc₀ : 0 ≤ c₀) (hcx : 0 ≤ c_x) (hε : -1 ≤ ε) (M : ℕ)
    {x : ℕ → Ω → ℝ} (hx : IsSquareBoundedFrom 1 x c_x P) (z : ℕ → Ω → E) (T : ℕ) :
    ∀ᵐ ω ∂P, stoppedVarSumSq c₀ M x z ε T T ω ≤
      (4 * c₀ * (1 + ε) / (M : ℝ)) *
        (c_x * (x 0 ω) ^ 2 * (T : ℝ) + c_x ^ 2 * (T : ℝ) ^ 2 / 2) := by
  have hall : ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc 1 T, (x t ω) ^ 2 ≤ c_x :=
    eventually_all_finset (Finset.Icc 1 T) |>.mpr fun t ht ↦ hx t (Finset.mem_Icc.mp ht).1
  have hpref : (0 : ℝ) ≤ 4 * c₀ * (1 + ε) / (M : ℝ) := by
    have h1 : (0 : ℝ) ≤ 4 * c₀ * (1 + ε) := by nlinarith
    exact div_nonneg h1 (Nat.cast_nonneg M)
  filter_upwards [hall] with ω hω
  have hsq_le : ∀ i ∈ Finset.Icc 1 T,
      sqSum x (i - 1) ω ≤ (x 0 ω) ^ 2 + ((i - 1 : ℕ) : ℝ) * c_x := by
    intro i hi
    obtain ⟨hi1, hiT⟩ := Finset.mem_Icc.mp hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [Nat.succ_sub_one]
    clear hi hi1
    induction k with
    | zero => simp
    | succ m ih =>
      rw [sqSum_succ]
      have hm1 : m + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos m, by omega⟩
      calc sqSum x m ω + (x (m + 1) ω) ^ 2
          ≤ ((x 0 ω) ^ 2 + (m : ℝ) * c_x) + c_x := add_le_add (ih (by omega)) (hω (m + 1) hm1)
        _ = (x 0 ω) ^ 2 + (((m + 1 : ℕ) : ℝ)) * c_x := by push_cast; ring
  calc stoppedVarSumSq c₀ M x z ε T T ω
      = ∑ i ∈ Finset.Icc 1 T, stoppedVarStepSq c₀ M x z ε T i ω := rfl
    _ ≤ ∑ i ∈ Finset.Icc 1 T,
          (4 * c₀ * (1 + ε) / (M : ℝ)) * c_x * ((x 0 ω) ^ 2 + ((i - 1 : ℕ) : ℝ) * c_x) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [stoppedVarStepSq_succ, Nat.succ_sub_one]
        have hind :
            (if k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> norm_num
        have hsq_k : sqSum x k ω ≤ (x 0 ω) ^ 2 + (k : ℝ) * c_x := by
          simpa only [Nat.succ_sub_one] using hsq_le k.succ hi
        have hbase : (4 * c₀ / (M : ℝ)) * (x (k + 1) ω) ^ 2 * (1 + ε) * sqSum x k ω ≤
            (4 * c₀ * (1 + ε) / (M : ℝ)) * c_x * ((x 0 ω) ^ 2 + (k : ℝ) * c_x) := by
          have h1 : (4 * c₀ / (M : ℝ)) * (x (k + 1) ω) ^ 2 * (1 + ε) =
              (4 * c₀ * (1 + ε) / (M : ℝ)) * (x (k + 1) ω) ^ 2 := by ring
          rw [h1]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hω k.succ hi) hpref)
            hsq_k (sqSum_nonneg x k ω) (mul_nonneg hpref hcx)
        calc (4 * c₀ / (M : ℝ)) * (x (k + 1) ω) ^ 2 * (1 + ε) * sqSum x k ω *
              (if k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω then (1 : ℝ) else 0)
            ≤ (4 * c₀ / (M : ℝ)) * (x (k + 1) ω) ^ 2 * (1 + ε) * sqSum x k ω * 1 :=
              mul_le_mul_of_nonneg_left hind
                (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith))
                  (sqSum_nonneg x k ω))
          _ ≤ (4 * c₀ * (1 + ε) / (M : ℝ)) * c_x * ((x 0 ω) ^ 2 + (k : ℝ) * c_x) := by
              simpa only [mul_one] using hbase
    _ = (4 * c₀ * (1 + ε) / (M : ℝ)) *
          (c_x * (x 0 ω) ^ 2 * (T : ℝ) +
            c_x ^ 2 * ∑ i ∈ Finset.Icc 1 T, ((i - 1 : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum, mul_assoc]
        refine congrArg _ ?_
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.sum_mul]
        ring
    _ ≤ (4 * c₀ * (1 + ε) / (M : ℝ)) *
          (c_x * (x 0 ω) ^ 2 * (T : ℝ) + c_x ^ 2 * (T : ℝ) ^ 2 / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hpref
        have hsum := sum_Icc_pred_cast_le T
        nlinarith [sq_nonneg c_x]

/-- **Parameter configuration sufficiency (`\label{claim:config-L-M}`,
`sections/proofs.tex:162-222`)**:
for `L_T = 2 c_0 (1 + ε) x_0^4 / M` and
`M ≥ (16 c_0 (1 + ε) / ε^2) (log(1/δ) + log(1 + c_x T / x_0^2))`,
the self-normalized boundary at `(B_T^τ)^2` plus `(ε / 2) x_0^2` is at most `ε S_{T ∧ τ}`. -/
theorem config_L_M_suffices {ε c₀ c_x x₀ δ B2 S : ℝ} {M T : ℕ}
    (hε0 : 0 < ε) (hc₀ : 0 < c₀) (hcx : 0 ≤ c_x) (hx₀ : x₀ ≠ 0) (hδ : 0 < δ) (hM : 1 ≤ M)
    (hB2_nn : 0 ≤ B2) (hS_ge : x₀ ^ 2 ≤ S)
    (hB2_quad : B2 ≤ (4 * c₀ * (1 + ε) / (M : ℝ)) * ((S - x₀ ^ 2) * S))
    (hB2_det : B2 ≤ (4 * c₀ * (1 + ε) / (M : ℝ)) *
      (c_x * x₀ ^ 2 * (T : ℝ) + c_x ^ 2 * (T : ℝ) ^ 2 / 2))
    (hM_cond : (16 * c₀ * (1 + ε) / ε ^ 2) *
      (Real.log (1 / δ) + Real.log (1 + c_x * (T : ℝ) / x₀ ^ 2)) ≤ (M : ℝ)) :
    selfNormBoundary δ (2 * c₀ * (1 + ε) * x₀ ^ 4 / (M : ℝ)) (Real.sqrt B2) +
      (ε / 2) * x₀ ^ 2 ≤ ε * S := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₀_sq_pos : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀
  have hx₀_four_pos : 0 < x₀ ^ 4 := by positivity
  set L : ℝ := 2 * c₀ * (1 + ε) * x₀ ^ 4 / (M : ℝ) with hL_def
  have hL_pos : 0 < L := by rw [hL_def]; positivity
  set bnd := selfNormBoundary δ L (Real.sqrt B2) with hbnd_def
  have hbnd_nn : 0 ≤ bnd := Real.sqrt_nonneg _
  have hS_pos : 0 < S := hx₀_sq_pos.trans_le hS_ge
  have hrhs_nn : 0 ≤ ε * S := mul_nonneg hε0.le hS_pos.le
  have hlhs_nn : 0 ≤ bnd + (ε / 2) * x₀ ^ 2 := by positivity
  suffices hsq : (bnd + (ε / 2) * x₀ ^ 2) ^ 2 ≤ (ε * S) ^ 2 by nlinarith
  have hstep1 : (bnd + (ε / 2) * x₀ ^ 2) ^ 2 ≤ 2 * bnd ^ 2 + ε ^ 2 * x₀ ^ 4 / 2 := by
    have : 0 ≤ (bnd - (ε / 2) * x₀ ^ 2) ^ 2 := sq_nonneg _
    linarith
  have hL_half : L = (4 * c₀ * (1 + ε) / (M : ℝ)) * (x₀ ^ 4 / 2) := by
    rw [hL_def]; ring
  have hquad_add : B2 + L ≤
      (4 * c₀ * (1 + ε) / (M : ℝ)) * ((S - x₀ ^ 2) * S + x₀ ^ 4 / 2) := by
    rw [hL_half]; linarith
  have hquad_nn : 0 ≤ (S - x₀ ^ 2) * S + x₀ ^ 4 / 2 := by
    have : 0 ≤ (S - x₀ ^ 2) * S := mul_nonneg (sub_nonneg.mpr hS_ge) hS_pos.le
    positivity
  have hratio_le : (B2 + L) / L ≤ (1 + c_x * (T : ℝ) / x₀ ^ 2) ^ 2 := by
    have hnum : B2 + L ≤
        (4 * c₀ * (1 + ε) / (M : ℝ)) *
          (c_x * x₀ ^ 2 * (T : ℝ) + c_x ^ 2 * (T : ℝ) ^ 2 / 2 + x₀ ^ 4 / 2) := by
      rw [hL_half]; linarith
    rw [div_le_iff₀ hL_pos]
    calc B2 + L
        ≤ (4 * c₀ * (1 + ε) / (M : ℝ)) *
            (c_x * x₀ ^ 2 * (T : ℝ) + c_x ^ 2 * (T : ℝ) ^ 2 / 2 + x₀ ^ 4 / 2) := hnum
      _ = (1 + c_x * (T : ℝ) / x₀ ^ 2) ^ 2 * L := by
          rw [hL_def]
          field_simp [hM_pos.ne', hx₀_sq_pos.ne']
          ring
  set arg := (1 / δ) * Real.sqrt (B2 + L) / Real.sqrt L with harg_def
  have harg_pos : 0 < arg := by rw [harg_def]; positivity
  have harg_le : arg ≤ (1 / δ) * (1 + c_x * (T : ℝ) / x₀ ^ 2) := by
    have hsqrt_ratio : Real.sqrt (B2 + L) / Real.sqrt L ≤
        1 + c_x * (T : ℝ) / x₀ ^ 2 := by
      rw [← Real.sqrt_div (by positivity)]
      exact (Real.sqrt_le_sqrt hratio_le).trans_eq (Real.sqrt_sq (by positivity))
    calc arg
        = (1 / δ) * (Real.sqrt (B2 + L) / Real.sqrt L) := by rw [harg_def]; ring
      _ ≤ (1 / δ) * (1 + c_x * (T : ℝ) / x₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hsqrt_ratio (by positivity)
  have hbnd_eq : bnd = Real.sqrt (2 * (B2 + L) * Real.log arg) := by
    rw [hbnd_def, selfNormBoundary_def, Real.sq_sqrt hB2_nn, harg_def]
  have h2bnd_sq : 2 * bnd ^ 2 ≤ ε ^ 2 * ((S - x₀ ^ 2) * S + x₀ ^ 4 / 2) := by
    have hB2L_pos : 0 < B2 + L := add_pos_of_nonneg_of_pos hB2_nn hL_pos
    have h2B2L : 0 ≤ 2 * (B2 + L) := by linarith
    by_cases harg1 : arg ≤ 1
    · have hlog_np : Real.log arg ≤ 0 := Real.log_nonpos harg_pos.le harg1
      have hprod_np : 2 * (B2 + L) * Real.log arg ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h2B2L hlog_np
      have hbnd0 : bnd = 0 := hbnd_eq.trans (Real.sqrt_eq_zero_of_nonpos hprod_np)
      rw [hbnd0]; nlinarith [sq_nonneg ε, hquad_nn]
    · push Not at harg1
      have hlog_nn : 0 ≤ Real.log arg := (Real.log_pos harg1).le
      have hbnd_sq : bnd ^ 2 = 2 * (B2 + L) * Real.log arg := by
        rw [hbnd_eq, Real.sq_sqrt (mul_nonneg h2B2L hlog_nn)]
      have hlog_le : Real.log arg ≤
          Real.log (1 / δ) + Real.log (1 + c_x * (T : ℝ) / x₀ ^ 2) := by
        have h1 : Real.log arg ≤ Real.log ((1 / δ) * (1 + c_x * (T : ℝ) / x₀ ^ 2)) :=
          Real.log_le_log (zero_lt_one.trans harg1) harg_le
        rwa [Real.log_mul (by positivity) (by positivity)] at h1
      have hM_mul : (16 * c₀ * (1 + ε) / (M : ℝ)) *
          (Real.log (1 / δ) + Real.log (1 + c_x * (T : ℝ) / x₀ ^ 2)) ≤ ε ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
        have hmul := mul_le_mul_of_nonneg_left hM_cond (sq_nonneg ε)
        have hcancel : ε ^ 2 * ((16 * c₀ * (1 + ε) / ε ^ 2) *
            (Real.log (1 / δ) + Real.log (1 + c_x * (T : ℝ) / x₀ ^ 2))) =
            16 * c₀ * (1 + ε) *
              (Real.log (1 / δ) + Real.log (1 + c_x * (T : ℝ) / x₀ ^ 2)) := by
          field_simp [hε0.ne']
        linarith
      calc 2 * bnd ^ 2
          = 4 * (B2 + L) * Real.log arg := by rw [hbnd_sq]; ring
        _ ≤ 4 * ((4 * c₀ * (1 + ε) / (M : ℝ)) * ((S - x₀ ^ 2) * S + x₀ ^ 4 / 2)) *
              (Real.log (1 / δ) + Real.log (1 + c_x * (T : ℝ) / x₀ ^ 2)) := by
            have h1 := mul_le_mul_of_nonneg_left hquad_add zero_le_four
            exact mul_le_mul h1 hlog_le hlog_nn (by positivity)
        _ = ((16 * c₀ * (1 + ε) / (M : ℝ)) *
              (Real.log (1 / δ) + Real.log (1 + c_x * (T : ℝ) / x₀ ^ 2))) *
              ((S - x₀ ^ 2) * S + x₀ ^ 4 / 2) := by ring
        _ ≤ ε ^ 2 * ((S - x₀ ^ 2) * S + x₀ ^ 4 / 2) :=
            mul_le_mul_of_nonneg_right hM_mul hquad_nn
  have hfinal : ε ^ 2 * ((S - x₀ ^ 2) * S + x₀ ^ 4) ≤ (ε * S) ^ 2 := by
    have hdiff : (S - x₀ ^ 2) * S + x₀ ^ 4 ≤ S ^ 2 := by
      nlinarith [sub_nonneg.mpr hS_ge]
    calc ε ^ 2 * ((S - x₀ ^ 2) * S + x₀ ^ 4)
        ≤ ε ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_left hdiff (sq_nonneg ε)
      _ = (ε * S) ^ 2 := by ring
  linarith

end ConfigAndVariance

/-! ### 2. Main Sequential Random Projection Theorem -/

section MainTheorem

private lemma centeredProjSq_min_eq_add_stoppedSum {Ω E : Type*}
    [NormedAddCommGroup E] [Module ℝ E]
    (x : ℕ → Ω → ℝ) (z : ℕ → Ω → E) (ε : ℝ) (T : ℕ) (ω : Ω) :
    centeredProjSq x z (min T (firstViolationNat (goodEvent x z ε) T ω)) ω =
      centeredProjSq x z 0 ω + stoppedSum x z ε T T ω := by
  set τ := firstViolationNat (goodEvent x z ε) T ω
  set N := min T τ
  have hN_le_T : N ≤ T := min_le_left T τ
  have hN_le_τ : N ≤ τ := min_le_right T τ
  have hsplit : stoppedSum x z ε T T ω =
      ∑ i ∈ Finset.Icc 1 N, (centeredProjSq x z i ω - centeredProjSq x z (i - 1) ω) := by
    change ∑ i ∈ Finset.Icc 1 T, stoppedDiff x z ε T i ω = _
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hN_le_T)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [stoppedDiff_succ, ite_eq_left_iff.mpr (fun h ↦ absurd (hiN.trans hN_le_τ) h),
        Nat.succ_sub_one, mul_one]
    · intro i hi hnot
      obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hgt : ¬ (k + 1 ≤ τ) := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h1 | h2
        · omega
        · have : min T τ < k + 1 := h2
          omega
      rw [stoppedDiff_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hgt), mul_zero]
  rw [hsplit]
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Nat.succ_sub_one, ← add_assoc, ← ih]
    ring

private lemma projSum_stronglyMeasurable {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ℱ : Filtration ℕ m₀}
    {x : ℕ → Ω → ℝ} {z : ℕ → Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0)) (hz : IsAdaptedFrom ℱ 1 z) (j : ℕ) :
    StronglyMeasurable[ℱ j] (projSum x z j) := by
  induction j with
  | zero =>
    rw [show projSum x z 0 = fun ω ↦ x 0 ω • z 0 ω from funext (projSum_zero x z)]
    exact hx0.smul hz0
  | succ k ih =>
    rw [show projSum x z (k + 1) = fun ω ↦ projSum x z k ω + x (k + 1) ω • z (k + 1) ω from
      funext (projSum_succ x z k)]
    have hxk : StronglyMeasurable[ℱ k] (x (k + 1)) := by
      simpa only [Nat.add_sub_cancel] using hx (k + 1) (Nat.succ_pos k)
    exact (ih.mono (ℱ.mono (Nat.le_succ k))).add
      ((hxk.mono (ℱ.mono (Nat.le_succ k))).smul (hz (k + 1) (Nat.succ_pos k)))

private lemma sqSum_stronglyMeasurable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m₀} {x : ℕ → Ω → ℝ}
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (j : ℕ) :
    StronglyMeasurable[ℱ j] (sqSum x j) := by
  induction j with
  | zero =>
    rw [show sqSum x 0 = fun ω ↦ (x 0 ω) ^ 2 from funext (sqSum_zero x)]
    exact hx0.pow 2
  | succ k ih =>
    rw [show sqSum x (k + 1) = fun ω ↦ sqSum x k ω + (x (k + 1) ω) ^ 2 from
      funext (sqSum_succ x k)]
    have hxk : StronglyMeasurable[ℱ k] (x (k + 1)) := by
      simpa only [Nat.add_sub_cancel] using hx (k + 1) (Nat.succ_pos k)
    exact (ih.mono (ℱ.mono (Nat.le_succ k))).add ((hxk.mono (ℱ.mono (Nat.le_succ k))).pow 2)

private lemma goodEvent_measurableSet {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ℱ : Filtration ℕ m₀}
    {x : ℕ → Ω → ℝ} {z : ℕ → Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0)) (hz : IsAdaptedFrom ℱ 1 z) (ε : ℝ) (s : ℕ) :
    MeasurableSet[ℱ s] (goodEvent x z ε s) := by
  have hp := projSum_stronglyMeasurable hx0 hx hz0 hz s
  have hs := sqSum_stronglyMeasurable hx0 hx s
  exact (measurableSet_le (hs.const_mul (1 - ε)).measurable (hp.norm.pow 2).measurable).inter
    (measurableSet_le (hp.norm.pow 2).measurable (hs.const_mul (1 + ε)).measurable)

private lemma stoppedSum_adaptedFrom1 {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ℱ : Filtration ℕ m₀}
    {x : ℕ → Ω → ℝ} {z : ℕ → Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0)) (hz : IsAdaptedFrom ℱ 1 z) (ε : ℝ) (T : ℕ) :
    IsAdaptedFrom ℱ 1 (stoppedSum x z ε T) := by
  have hall : ∀ t, StronglyMeasurable[ℱ t] (stoppedSum x z ε T t) := by
    intro t
    induction t with
    | zero =>
      rw [show stoppedSum x z ε T 0 = fun _ ↦ (0 : ℝ) from funext (stoppedSum_zero x z ε T)]
      exact stronglyMeasurable_const
    | succ k ih =>
      rw [show stoppedSum x z ε T (k + 1) =
          fun ω ↦ stoppedSum x z ε T k ω + stoppedDiff x z ε T (k + 1) ω from
        funext (stoppedSum_succ x z ε T k)]
      have hY : ∀ j, StronglyMeasurable[ℱ j] (centeredProjSq x z j) := fun j ↦
        ((projSum_stronglyMeasurable hx0 hx hz0 hz j).norm.pow 2).sub
          (sqSum_stronglyMeasurable hx0 hx j)
      have hstop : MeasurableSet[ℱ k]
          {ω | k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω} := by
        have hst := isStoppingTime_firstViolation (E := goodEvent x z ε) (T := T)
          (fun s _ ↦ goodEvent_measurableSet hx0 hx hz0 hz ε s) k
        have hcompl : {ω | k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω} =
            {ω | firstViolation (goodEvent x z ε) T ω ≤ (k : WithTop ℕ)}ᶜ := by
          ext ω
          change k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω ↔
            ¬ (firstViolationNat (goodEvent x z ε) T ω : WithTop ℕ) ≤ (k : WithTop ℕ)
          simp
        rw [hcompl]
        exact hst.compl
      have hdiff : StronglyMeasurable[ℱ (k + 1)] (stoppedDiff x z ε T (k + 1)) := by
        rw [show stoppedDiff x z ε T (k + 1) =
            (fun ω ↦ centeredProjSq x z (k + 1) ω - centeredProjSq x z k ω) *
              (fun ω ↦ if k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω then (1 : ℝ) else 0) from
          funext (stoppedDiff_succ x z ε T k)]
        exact ((hY (k + 1)).sub ((hY k).mono (ℱ.mono (Nat.le_succ k)))).mul
          ((stronglyMeasurable_const.ite hstop stronglyMeasurable_const).mono
            (ℱ.mono (Nat.le_succ k)))
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).add hdiff
  exact fun t _ ↦ hall t

private lemma stoppedVarNorm_adaptedFrom1 {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ℱ : Filtration ℕ m₀}
    {x : ℕ → Ω → ℝ} {z : ℕ → Ω → E}
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hx : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hz0 : StronglyMeasurable[ℱ 0] (z 0)) (hz : IsAdaptedFrom ℱ 1 z)
    (c₀ : ℝ) (M : ℕ) (ε : ℝ) (T : ℕ) :
    IsAdaptedFrom ℱ 1 (stoppedVarNorm c₀ M x z ε T) := by
  have hall : ∀ t, StronglyMeasurable[ℱ t] (stoppedVarSumSq c₀ M x z ε T t) := by
    intro t
    induction t with
    | zero =>
      rw [show stoppedVarSumSq c₀ M x z ε T 0 = fun _ ↦ (0 : ℝ) from
        funext (stoppedVarSumSq_zero c₀ M x z ε T)]
      exact stronglyMeasurable_const
    | succ k ih =>
      rw [show stoppedVarSumSq c₀ M x z ε T (k + 1) =
          fun ω ↦ stoppedVarSumSq c₀ M x z ε T k ω + stoppedVarStepSq c₀ M x z ε T (k + 1) ω from
        funext (stoppedVarSumSq_succ c₀ M x z ε T k)]
      have hxk : StronglyMeasurable[ℱ k] (x (k + 1)) := by
        simpa only [Nat.add_sub_cancel] using hx (k + 1) (Nat.succ_pos k)
      have hstop : MeasurableSet[ℱ k]
          {ω | k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω} := by
        have hst := isStoppingTime_firstViolation (E := goodEvent x z ε) (T := T)
          (fun s _ ↦ goodEvent_measurableSet hx0 hx hz0 hz ε s) k
        have hcompl : {ω | k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω} =
            {ω | firstViolation (goodEvent x z ε) T ω ≤ (k : WithTop ℕ)}ᶜ := by
          ext ω
          change k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω ↔
            ¬ (firstViolationNat (goodEvent x z ε) T ω : WithTop ℕ) ≤ (k : WithTop ℕ)
          simp
        rw [hcompl]
        exact hst.compl
      have hstep : StronglyMeasurable[ℱ (k + 1)] (stoppedVarStepSq c₀ M x z ε T (k + 1)) := by
        rw [show stoppedVarStepSq c₀ M x z ε T (k + 1) =
            fun ω ↦ (4 * c₀ / (M : ℝ)) * (x (k + 1) ω) ^ 2 * (1 + ε) * sqSum x k ω *
              if k + 1 ≤ firstViolationNat (goodEvent x z ε) T ω then 1 else 0 from
          funext (stoppedVarStepSq_succ c₀ M x z ε T k)]
        exact (((((hxk.pow 2).const_mul _).mul_const _).mul
          (sqSum_stronglyMeasurable hx0 hx k)).mul
          (stronglyMeasurable_const.ite hstop stronglyMeasurable_const)).mono
            (ℱ.mono (Nat.le_succ k))
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).add hstep
  exact fun t _ ↦ Real.continuous_sqrt.comp_stronglyMeasurable (hall t)

/-- **Sequential random projection in adaptive process (`\label{thm:seq-jl}`,
`sections/tools.tex:60-78`)**:
for `ε ∈ (0, 1)`, an `ℱ_0`-measurable initial vector `z_0` with `𝔼[‖z_0‖^2] = 1` and
`|‖z_0‖^2 - 1| ≤ ε / 2`, a conditionally `√(c_0 / M)`-sub-Gaussian almost-sure unit-norm process
`(z_t)_{t ≥ 1}` in `ℝ^M`, and a `c_x`-square-bounded `(ℱ_{t-1})`-adapted process `(x_t)_{t ≥ 1}`
with `x_0 ≠ 0`, whenever
`M ≥ (16 c_0 (1 + ε) / ε^2) (log(1 / δ) + log(1 + c_x T / x_0^2))`,
with probability at least `1 - δ` we have for all `t ∈ {0, ..., T}`:
`(1 - ε) ∑_{i=0}^t x_i^2 ≤ ‖∑_{i=0}^t x_i z_i‖^2 ≤ (1 + ε) ∑_{i=0}^t x_i^2`. -/
theorem sequential_random_projection {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀}
    {ε c₀ c_x x₀ δ : ℝ} {M T : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc₀ : 0 < c₀) (hcx : 0 ≤ c_x)
    (hx₀ : x₀ ≠ 0) (hδ : 0 < δ) (hM : 1 ≤ M)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {x : ℕ → Ω → ℝ}
    (hz0_meas : StronglyMeasurable[ℱ 0] (z 0))
    (_hz0_exp : ∫ ω, ‖z 0 ω‖ ^ 2 ∂P = 1)
    (hz0_init : ∀ᵐ ω ∂P, |‖z 0 ω‖ ^ 2 - 1| ≤ ε / 2)
    (hz_subg : IsCondSubgaussianVector ℱ z (Real.sqrt (c₀ / (M : ℝ))) P)
    (hz_unit : ∀ t ≥ 1, IsAlmostSureUnitNorm (z t) P)
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hx_adapt : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hx_bdd : IsSquareBoundedFrom 1 x c_x P)
    (hM_cond : (16 * c₀ * (1 + ε) / ε ^ 2) *
      (Real.log (1 / δ) + Real.log (1 + c_x * (T : ℝ) / x₀ ^ 2)) ≤ (M : ℝ)) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T,
      (1 - ε) * sqSum x t ω ≤ ‖projSum x z t ω‖ ^ 2 ∧
      ‖projSum x z t ω‖ ^ 2 ≤ (1 + ε) * sqSum x t ω} := by
  let Good : Set Ω := {ω | ∀ t ≤ T,
    (1 - ε) * sqSum x t ω ≤ ‖projSum x z t ω‖ ^ 2 ∧
    ‖projSum x z t ω‖ ^ 2 ≤ (1 + ε) * sqSum x t ω}
  have hx0_meas : StronglyMeasurable[ℱ 0] (x 0) := by
    rw [show x 0 = fun _ ↦ x₀ from funext hx0]
    exact stronglyMeasurable_const
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hae_good : ∀ᵐ ω ∂P, ω ∈ Good := by
      filter_upwards [hz0_init] with ω hinit t ht
      obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
      rw [← mem_goodEvent_iff, mem_goodEvent_iff_abs_le, centeredProjSq_zero, sqSum_zero,
        hx0 ω, abs_mul, abs_sq]
      calc x₀ ^ 2 * |‖z 0 ω‖ ^ 2 - 1|
          ≤ x₀ ^ 2 * (ε / 2) := mul_le_mul_of_nonneg_left hinit (sq_nonneg x₀)
        _ ≤ ε * x₀ ^ 2 := by nlinarith [sq_nonneg x₀]
    have hprob1 : P.real Good = 1 := by
      have hcompl0 : P Goodᶜ = 0 := ae_iff.mp hae_good
      have hmeas : MeasurableSet Good := by
        have hgood0 : Good = goodEvent x z ε 0 := by
          ext ω; simp [Good]
        rw [hgood0]
        exact ℱ.le 0 _ (goodEvent_measurableSet hx0_meas hx_adapt hz0_meas hz_subg.2.1 ε 0)
      have hcompl_real : P.real Goodᶜ = 1 - P.real Good := probReal_compl_eq_one_sub hmeas
      rw [Measure.real, hcompl0, ENNReal.toReal_zero] at hcompl_real
      linarith
    linarith
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx₀_sq_pos : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀
    set L_T : ℝ := 2 * c₀ * (1 + ε) * x₀ ^ 4 / (M : ℝ)
    have hL_pos : 0 < L_T := by dsimp only [L_T]; positivity
    have hA_adapt := stoppedSum_adaptedFrom1 hx0_meas hx_adapt hz0_meas hz_subg.2.1 ε T
    have hB_adapt := stoppedVarNorm_adaptedFrom1 hx0_meas hx_adapt hz0_meas hz_subg.2.1 c₀ M ε T
    have hsm_raw := stoppedExpMartingale_supermartingale (T := T)
      hε0 hc₀ hM hx0_meas hx_adapt hz0_meas hz_subg hz_unit
    have hinit_raw := stoppedExpMartingale_integral_one_le_one (T := T)
      hε0 hc₀ hM hx0_meas hx_adapt hz0_meas hz_subg hz_unit
    have hε_ge : (-1 : ℝ) ≤ ε := by linarith
    have hsq_eq : ∀ t ω,
        (stoppedVarNorm c₀ M x z ε T t ω) ^ 2 = stoppedVarSumSq c₀ M x z ε T t ω :=
      fun t ω ↦ sq_stoppedVarNorm hc₀.le hε_ge M x z T t ω
    have hsm : ∀ lam : ℝ, Supermartingale
        (fun k ω ↦ Real.exp (lam * stoppedSum x z ε T (k + 1) ω -
          lam ^ 2 / 2 * (stoppedVarNorm c₀ M x z ε T (k + 1) ω) ^ 2))
        (ℱ.shift 1) P := by
      intro lam
      have hsm0 := hsm_raw lam
      change Supermartingale (fun k ω ↦ Real.exp (lam * stoppedSum x z ε T (k + 1) ω -
        lam ^ 2 / 2 * stoppedVarSumSq c₀ M x z ε T (k + 1) ω)) (ℱ.shift 1) P at hsm0
      simpa only [hsq_eq] using hsm0
    have hinit : ∀ lam : ℝ, ∫ ω, Real.exp (lam * stoppedSum x z ε T 1 ω -
        lam ^ 2 / 2 * (stoppedVarNorm c₀ M x z ε T 1 ω) ^ 2) ∂P ≤ 1 := by
      intro lam
      have hinit0 := hinit_raw lam
      change ∫ ω, Real.exp (lam * stoppedSum x z ε T 1 ω -
        lam ^ 2 / 2 * stoppedVarSumSq c₀ M x z ε T 1 ω) ∂P ≤ 1 at hinit0
      simpa only [hsq_eq] using hinit0
    have hany := anytime_self_normalized_bound hA_adapt hB_adapt hsm hinit hδ hL_pos
    let AnySet : Set Ω := {ω | ∀ t ≥ 1,
      |stoppedSum x z ε T t ω| ≤ selfNormBoundary δ L_T (stoppedVarNorm c₀ M x z ε T t ω)}
    let FullAE : Set Ω := {ω | |‖z 0 ω‖ ^ 2 - 1| ≤ ε / 2 ∧
      stoppedVarSumSq c₀ M x z ε T T ω ≤
        (4 * c₀ * (1 + ε) / (M : ℝ)) *
          (c_x * (x 0 ω) ^ 2 * (T : ℝ) + c_x ^ 2 * (T : ℝ) ^ 2 / 2)}
    have hfull_ae : ∀ᵐ ω ∂P, ω ∈ FullAE := by
      filter_upwards [hz0_init,
        stoppedVarSumSq_ae_le_det hc₀.le hcx hε_ge M hx_bdd z T] with ω h1 h2
      exact ⟨h1, h2⟩
    have hsub_ae : ∀ᵐ ω ∂P, ω ∈ AnySet → ω ∈ Good := by
      filter_upwards [hfull_ae] with ω ⟨hinit0, hdet⟩ hany_ω
      set τ := firstViolationNat (goodEvent x z ε) T ω
      set N := min T τ
      have hA_T := hany_ω T hT
      have hY0 : |centeredProjSq x z 0 ω| ≤ (ε / 2) * x₀ ^ 2 := by
        rw [centeredProjSq_zero, hx0 ω, abs_mul, abs_sq]
        exact (mul_le_mul_of_nonneg_left hinit0 (sq_nonneg x₀)).trans_eq (mul_comm _ _)
      have hYN_le : |centeredProjSq x z N ω| ≤
          selfNormBoundary δ L_T (stoppedVarNorm c₀ M x z ε T T ω) + (ε / 2) * x₀ ^ 2 := by
        rw [centeredProjSq_min_eq_add_stoppedSum]
        exact (abs_add_le _ _).trans ((add_le_add hY0 hA_T).trans_eq (add_comm _ _))
      have hB2_nn : 0 ≤ stoppedVarSumSq c₀ M x z ε T T ω :=
        stoppedVarSumSq_nonneg hc₀.le hε_ge M x z T T ω
      have hS_ge : x₀ ^ 2 ≤ sqSum x N ω := by
        simpa only [hx0 ω] using sqSum_zero_le x N ω
      have hquad : stoppedVarSumSq c₀ M x z ε T T ω ≤
          (4 * c₀ * (1 + ε) / (M : ℝ)) * ((sqSum x N ω - x₀ ^ 2) * sqSum x N ω) := by
        simpa only [hx0 ω, mul_assoc] using stoppedVarSumSq_le_quad hc₀.le hε_ge M x z T ω
      have hdet' : stoppedVarSumSq c₀ M x z ε T T ω ≤
          (4 * c₀ * (1 + ε) / (M : ℝ)) *
            (c_x * x₀ ^ 2 * (T : ℝ) + c_x ^ 2 * (T : ℝ) ^ 2 / 2) := by
        simpa only [hx0 ω] using hdet
      have hcfg := config_L_M_suffices hε0 hc₀ hcx hx₀ hδ hM hB2_nn hS_ge hquad hdet' hM_cond
      have hgoodN : ω ∈ goodEvent x z ε N :=
        (mem_goodEvent_iff_abs_le x z ε N ω).mpr (hYN_le.trans hcfg)
      have hnot_trig : ω ∉ {ω' | firstViolationNat (goodEvent x z ε) T ω' ≤ T} := by
        rw [trigger_lemma (goodEvent x z ε) T T le_rfl]
        simpa [N, τ] using hgoodN
      have hT_lt : T < τ := not_le.mp hnot_trig
      intro t ht
      exact mem_of_lt_firstViolationNat ht (ht.trans_lt hT_lt)
    have hle_meas : P AnySet ≤ P Good :=
      measure_mono_ae (hsub_ae.mono fun ω hω hmem ↦ hω hmem)
    have hle_real : P.real AnySet ≤ P.real Good :=
      ENNReal.toReal_mono (measure_ne_top P Good) hle_meas
    exact hany.trans hle_real

/-- **Matrix-vector sequential random projection bound (`\label{eq:seq-rand-proj-2}`,
`sections/tools.tex:79-89`)**: restatement of `sequential_random_projection` in terms of
`Π_t = (z_0, ..., z_t)` and `x_t = (x_0, ..., x_t)^⊤`. -/
theorem sequential_random_projection_matrix_form {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀}
    {ε c₀ c_x x₀ δ : ℝ} {M T : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc₀ : 0 < c₀) (hcx : 0 ≤ c_x)
    (hx₀ : x₀ ≠ 0) (hδ : 0 < δ) (hM : 1 ≤ M)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {x : ℕ → Ω → ℝ}
    (hz0_meas : StronglyMeasurable[ℱ 0] (z 0))
    (hz0_exp : ∫ ω, ‖z 0 ω‖ ^ 2 ∂P = 1)
    (hz0_init : ∀ᵐ ω ∂P, |‖z 0 ω‖ ^ 2 - 1| ≤ ε / 2)
    (hz_subg : IsCondSubgaussianVector ℱ z (Real.sqrt (c₀ / (M : ℝ))) P)
    (hz_unit : ∀ t ≥ 1, IsAlmostSureUnitNorm (z t) P)
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hx_adapt : ∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t))
    (hx_bdd : IsSquareBoundedFrom 1 x c_x P)
    (hM_cond : (16 * c₀ * (1 + ε) / ε ^ 2) *
      (Real.log (1 / δ) + Real.log (1 + c_x * (T : ℝ) / x₀ ^ 2)) ≤ (M : ℝ)) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T,
      (1 - ε) * ‖dataVec (fun i ↦ x i ω) t‖ ^ 2 ≤
        ‖WithLp.toLp 2 (projMatrix (fun i ↦ z i ω) t *ᵥ
          WithLp.ofLp (dataVec (fun i ↦ x i ω) t))‖ ^ 2 ∧
      ‖WithLp.toLp 2 (projMatrix (fun i ↦ z i ω) t *ᵥ
          WithLp.ofLp (dataVec (fun i ↦ x i ω) t))‖ ^ 2 ≤
        (1 + ε) * ‖dataVec (fun i ↦ x i ω) t‖ ^ 2} := by
  have hset : {ω | ∀ t ≤ T,
      (1 - ε) * ‖dataVec (fun i ↦ x i ω) t‖ ^ 2 ≤
        ‖WithLp.toLp 2 (projMatrix (fun i ↦ z i ω) t *ᵥ
          WithLp.ofLp (dataVec (fun i ↦ x i ω) t))‖ ^ 2 ∧
      ‖WithLp.toLp 2 (projMatrix (fun i ↦ z i ω) t *ᵥ
          WithLp.ofLp (dataVec (fun i ↦ x i ω) t))‖ ^ 2 ≤
        (1 + ε) * ‖dataVec (fun i ↦ x i ω) t‖ ^ 2} =
      {ω | ∀ t ≤ T,
        (1 - ε) * sqSum x t ω ≤ ‖projSum x z t ω‖ ^ 2 ∧
        ‖projSum x z t ω‖ ^ 2 ≤ (1 + ε) * sqSum x t ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    refine forall₂_congr fun t _ ↦ ?_
    simpa [projSum_def, sqSum_def] using
      matrix_vector_seq_proj_iff (fun i ↦ z i ω) (fun i ↦ x i ω) ε t
  rw [hset]
  exact sequential_random_projection hε0 hε1 hc₀ hcx hx₀ hδ hM
    hz0_meas hz0_exp hz0_init hz_subg hz_unit hx0 hx_adapt hx_bdd hM_cond

end MainTheorem

end Papers.arxiv_2402_14026
