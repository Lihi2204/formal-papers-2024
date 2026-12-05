module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Ion Necoara, "Moving
   higher-order Taylor approximations method for smooth constrained minimization problems",
   arXiv:2402.15022, https://arxiv.org/abs/2402.15022. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15022.NonconvexDescent

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Nonconvex Convergence Rate to KKT Points

Formalizes the single-step KKT optimality measure bound, fixed-point KKT stationarity, global
sublinear `O(k^{-min(q/(q+1), p/(p+1))})` convergence rate, subsequential KKT convergence, and
the `M = 0` rate `O(k^{-min(q/(p+1), p/(p+1))})` for the Moving Higher-Order Taylor Approximations
(MTA) method in Yassine Nabou and Ion Necoara, *Moving higher-order Taylor approximations method
for smooth constrained minimization problems* (`arXiv:2402.15022`,
`ex_article_rev2.tex`).

## Main declarations

- `Papers.arxiv_2402_15022.mtaConstC1`, `Papers.arxiv_2402_15022.mtaConstC2`,
  `Papers.arxiv_2402_15022.mtaConstC`, `Papers.arxiv_2402_15022.mtaConstCZeroM`
- `Papers.arxiv_2402_15022.kktOptimalityMeasure_le_step_norm`,
  `Papers.arxiv_2402_15022.isKKTPoint_of_fixed_point`
- `Papers.arxiv_2402_15022.min_kktOptimalityMeasure_le_of_step_bounds`,
  `Papers.arxiv_2402_15022.min_kktOptimalityMeasure_le_rate`,
  `Papers.arxiv_2402_15022.mta_convergence_to_kkt`
- `Papers.arxiv_2402_15022.exists_subseq_tendsto_isKKTPoint_of_tendsto_measure_zero`,
  `Papers.arxiv_2402_15022.exists_subseq_tendsto_isKKTPoint`,
  `Papers.arxiv_2402_15022.min_kktOptimalityMeasure_le_rate_zero_M`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Section 4.1 constants (lines 490–495): `mtaConstC1`, `mtaConstC2`, `mtaConstC`.
- Theorem 4.3 (`\label{th:2}`, lines 499–585): `kktOptimalityMeasure_le_step_norm`,
  `isKKTPoint_of_fixed_point`, `min_kktOptimalityMeasure_le_rate`, `mta_convergence_to_kkt`.
- Remark 4.4 (`\label{rem:1}`, lines 588–590): `exists_subseq_tendsto_isKKTPoint`,
  `mtaConstCZeroM`, `min_kktOptimalityMeasure_le_rate_zero_M`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2402_15022

/-! ### 1. Auxiliary Telescoping Rate Helpers -/

private lemma sum_range_sub_succ (f : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, (f t - f (t + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma min_rate_helper {E : Type*} [NormedAddCommGroup E]
    {F₀ h : E → ℝ} {x : ℕ → E} {F_inf mVal : ℝ} {k r s : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s)
    {K a_s : ℝ} (hmVal_nn : 0 ≤ mVal) (hK_nn : 0 ≤ K) (ha_pos : 0 < a_s)
    (hFinf : ∀ t, F_inf ≤ compositeObj F₀ h (x t))
    (hM_le : ∀ t ∈ Finset.range k, mVal ≤ K * ‖x (t + 1) - x t‖ ^ r)
    (hc_le : ∀ t ∈ Finset.range k,
      (a_s / (s.factorial : ℝ)) * ‖x (t + 1) - x t‖ ^ s ≤
        compositeObj F₀ h (x t) - compositeObj F₀ h (x (t + 1))) :
    mVal ≤ (((s.factorial : ℝ) ^ ((r : ℝ) / (s : ℝ)) * K *
        (compositeObj F₀ h (x 0) - F_inf) ^ ((r : ℝ) / (s : ℝ))) /
      a_s ^ ((r : ℝ) / (s : ℝ))) / (k : ℝ) ^ ((r : ℝ) / (s : ℝ)) := by
  set ΔF := compositeObj F₀ h (x 0) - F_inf
  have hΔF_nn : 0 ≤ ΔF := sub_nonneg.mpr (hFinf 0)
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by positivity
  let c_s : ℝ := a_s / (s.factorial : ℝ)
  have hc_pos : 0 < c_s := div_pos ha_pos hfac_pos
  suffices hmain : mVal ≤ (K * (ΔF / c_s) ^ ((r : ℝ) / (s : ℝ))) /
      (k : ℝ) ^ ((r : ℝ) / (s : ℝ)) by
    dsimp only [c_s] at hmain
    rw [div_div_eq_mul_div, Real.div_rpow (mul_nonneg hΔF_nn hfac_pos.le) ha_pos.le,
      Real.mul_rpow hΔF_nn hfac_pos.le] at hmain
    exact hmain.trans_eq (by ring)
  rcases eq_or_lt_of_le hK_nn with rfl | hK_pos
  · have hm0 : mVal = 0 := le_antisymm
      (by simpa using hM_le 0 (Finset.mem_range.mpr hk)) hmVal_nn
    rw [hm0, zero_mul, zero_div]
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hexp_pos : (0 : ℝ) < (s : ℝ) / (r : ℝ) := div_pos hs_pos hr_pos
    have hterm : ∀ t ∈ Finset.range k, mVal ^ ((s : ℝ) / (r : ℝ)) ≤
        (K ^ ((s : ℝ) / (r : ℝ)) / c_s) *
          (compositeObj F₀ h (x t) - compositeObj F₀ h (x (t + 1))) := fun t ht ↦ by
      have h1 := Real.rpow_le_rpow hmVal_nn (hM_le t ht) hexp_pos.le
      rw [Real.mul_rpow hK_pos.le (pow_nonneg (norm_nonneg _) _),
        ← Real.rpow_natCast ‖x (t + 1) - x t‖ r, ← Real.rpow_mul (norm_nonneg _),
        mul_div_cancel₀ _ hr_pos.ne', Real.rpow_natCast] at h1
      have h2 : ‖x (t + 1) - x t‖ ^ s ≤
          (compositeObj F₀ h (x t) - compositeObj F₀ h (x (t + 1))) / c_s :=
        (le_div_iff₀ hc_pos).mpr (by rw [mul_comm]; exact hc_le t ht)
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hK_pos.le _)).trans_eq
        (by ring))
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      sum_range_sub_succ (fun t ↦ compositeObj F₀ h (x t)) k] at hsum
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hpow_ub : mVal ^ ((s : ℝ) / (r : ℝ)) ≤
        (K ^ ((s : ℝ) / (r : ℝ)) * (ΔF / c_s)) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos, mul_comm]
      exact hsum.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_left (hFinf k) _)
        (div_nonneg (Real.rpow_nonneg hK_pos.le _) hc_pos.le)).trans_eq (by ring))
    have hfin := Real.rpow_le_rpow (Real.rpow_nonneg hmVal_nn _) hpow_ub (div_pos hr_pos hs_pos).le
    rw [← Real.rpow_mul hmVal_nn, div_mul_div_cancel₀ hr_pos.ne', div_self hs_pos.ne',
      Real.rpow_one, Real.div_rpow (mul_nonneg (Real.rpow_nonneg hK_pos.le _)
        (div_nonneg hΔF_nn hc_pos.le)) hk_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hK_pos.le _) (div_nonneg hΔF_nn hc_pos.le),
      ← Real.rpow_mul hK_pos.le, div_mul_div_cancel₀ hr_pos.ne', div_self hs_pos.ne',
      Real.rpow_one] at hfin
    exact hfin

/-! ### 2. Rate Constants -/

section Constants

/-- Objective-order residual constant `(L_p + M_p) / p!`. -/
noncomputable def mtaConstC1 (p : ℕ) (L_p M_p : ℝ) : ℝ := (L_p + M_p) / (p.factorial : ℝ)

theorem mtaConstC1_def (p : ℕ) (L_p M_p : ℝ) :
    mtaConstC1 p L_p M_p = (L_p + M_p) / (p.factorial : ℝ) := by rfl

@[simp, grind =]
theorem mtaConstC1_apply (p : ℕ) (L_p M_p : ℝ) :
    mtaConstC1 p L_p M_p = (L_p + M_p) / (p.factorial : ℝ) := by rfl

/-- Nonnegativity of `mtaConstC1` for `0 ≤ L_p` and `0 ≤ M_p`. -/
theorem mtaConstC1_nonneg {p : ℕ} {L_p M_p : ℝ} (hLp : 0 ≤ L_p) (hMp : 0 ≤ M_p) :
    0 ≤ mtaConstC1 p L_p M_p := div_nonneg (add_nonneg hLp hMp) (Nat.cast_nonneg _)

/-- Constraint-order residual and complementarity constant
`(C_u ∑_i (M_q i + L_q i) + M) / q! +`
`(C_u max_i ((M_q i + L_q i) / (q+1)!) + η₂ / (q+1)!)^(q/(q+1))`. -/
noncomputable def mtaConstC2 {m : ℕ} (q : ℕ) (M η₂ C_u : ℝ) (L_q M_q : Fin m → ℝ) : ℝ :=
  (C_u * (∑ i : Fin m, (M_q i + L_q i)) + M) / (q.factorial : ℝ) +
    (C_u * (Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
      (fun j : Option (Fin m) ↦ j.elim 0 fun i ↦ (M_q i + L_q i) / ((q + 1).factorial : ℝ))) +
      η₂ / ((q + 1).factorial : ℝ)) ^ ((q : ℝ) / ((q : ℝ) + 1))

theorem mtaConstC2_def {m : ℕ} (q : ℕ) (M η₂ C_u : ℝ) (L_q M_q : Fin m → ℝ) :
    mtaConstC2 q M η₂ C_u L_q M_q =
      (C_u * (∑ i : Fin m, (M_q i + L_q i)) + M) / (q.factorial : ℝ) +
        (C_u * (Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
          (fun j : Option (Fin m) ↦ j.elim 0 fun i ↦ (M_q i + L_q i) / ((q + 1).factorial : ℝ))) +
          η₂ / ((q + 1).factorial : ℝ)) ^ ((q : ℝ) / ((q : ℝ) + 1)) := by rfl

@[simp, grind =]
theorem mtaConstC2_apply {m : ℕ} (q : ℕ) (M η₂ C_u : ℝ) (L_q M_q : Fin m → ℝ) :
    mtaConstC2 q M η₂ C_u L_q M_q =
      (C_u * (∑ i : Fin m, (M_q i + L_q i)) + M) / (q.factorial : ℝ) +
        (C_u * (Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
          (fun j : Option (Fin m) ↦ j.elim 0 fun i ↦ (M_q i + L_q i) / ((q + 1).factorial : ℝ))) +
          η₂ / ((q + 1).factorial : ℝ)) ^ ((q : ℝ) / ((q : ℝ) + 1)) := by rfl

/-- Nonnegativity of `mtaConstC2` under nonnegative parameters. -/
theorem mtaConstC2_nonneg {m : ℕ} {q : ℕ} {M η₂ C_u : ℝ} {L_q M_q : Fin m → ℝ}
    (hM : 0 ≤ M) (hη₂ : 0 ≤ η₂) (hCu : 0 ≤ C_u)
    (hLq : ∀ i, 0 ≤ L_q i) (hMq : ∀ i, 0 ≤ M_q i) :
    0 ≤ mtaConstC2 q M η₂ C_u L_q M_q := by
  rw [mtaConstC2_def]
  have hsum : 0 ≤ ∑ i : Fin m, (M_q i + L_q i) :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg (hMq i) (hLq i)
  have hsup : 0 ≤ Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
      (fun j : Option (Fin m) ↦ j.elim 0 fun i ↦ (M_q i + L_q i) / ((q + 1).factorial : ℝ)) :=
    Finset.le_sup' (s := Finset.univ)
      (f := fun j : Option (Fin m) ↦ j.elim 0 fun i ↦ (M_q i + L_q i) / ((q + 1).factorial : ℝ))
      (Finset.mem_univ none)
  exact add_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _))
    (Real.rpow_nonneg (by positivity) _)

/-- Global sublinear KKT convergence constant with signed integer diameter powers
`(2 * D) ^ (p - q)` and `(2 * D) ^ (q - p)` (`zpow`) for `D > 0` and `M > 0`. -/
noncomputable def mtaConstC {m : ℕ} (p q : ℕ) (L_p M_p M η₁ η₂ C_u D ΔF : ℝ)
    (L_q M_q : Fin m → ℝ) : ℝ :=
  max ((((q + 1).factorial : ℝ) ^ ((q : ℝ) / ((q : ℝ) + 1)) *
      (mtaConstC1 p L_p M_p * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + η₁ +
        mtaConstC2 q M η₂ C_u L_q M_q) * ΔF ^ ((q : ℝ) / ((q : ℝ) + 1))) /
        M ^ ((q : ℝ) / ((q : ℝ) + 1)))
    ((((p + 1).factorial : ℝ) ^ ((p : ℝ) / ((p : ℝ) + 1)) *
      (mtaConstC1 p L_p M_p + η₁ +
        mtaConstC2 q M η₂ C_u L_q M_q * (2 * D) ^ ((q : ℤ) - (p : ℤ))) *
        ΔF ^ ((p : ℝ) / ((p : ℝ) + 1))) / (M_p - L_p) ^ ((p : ℝ) / ((p : ℝ) + 1)))

theorem mtaConstC_def {m : ℕ} (p q : ℕ) (L_p M_p M η₁ η₂ C_u D ΔF : ℝ) (L_q M_q : Fin m → ℝ) :
    mtaConstC p q L_p M_p M η₁ η₂ C_u D ΔF L_q M_q =
      max ((((q + 1).factorial : ℝ) ^ ((q : ℝ) / ((q : ℝ) + 1)) *
          (mtaConstC1 p L_p M_p * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + η₁ +
            mtaConstC2 q M η₂ C_u L_q M_q) * ΔF ^ ((q : ℝ) / ((q : ℝ) + 1))) /
            M ^ ((q : ℝ) / ((q : ℝ) + 1)))
        ((((p + 1).factorial : ℝ) ^ ((p : ℝ) / ((p : ℝ) + 1)) *
          (mtaConstC1 p L_p M_p + η₁ +
            mtaConstC2 q M η₂ C_u L_q M_q * (2 * D) ^ ((q : ℤ) - (p : ℤ))) *
            ΔF ^ ((p : ℝ) / ((p : ℝ) + 1))) / (M_p - L_p) ^ ((p : ℝ) / ((p : ℝ) + 1))) := by rfl

@[simp, grind =]
theorem mtaConstC_apply {m : ℕ} (p q : ℕ) (L_p M_p M η₁ η₂ C_u D ΔF : ℝ) (L_q M_q : Fin m → ℝ) :
    mtaConstC p q L_p M_p M η₁ η₂ C_u D ΔF L_q M_q =
      max ((((q + 1).factorial : ℝ) ^ ((q : ℝ) / ((q : ℝ) + 1)) *
          (mtaConstC1 p L_p M_p * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + η₁ +
            mtaConstC2 q M η₂ C_u L_q M_q) * ΔF ^ ((q : ℝ) / ((q : ℝ) + 1))) /
            M ^ ((q : ℝ) / ((q : ℝ) + 1)))
        ((((p + 1).factorial : ℝ) ^ ((p : ℝ) / ((p : ℝ) + 1)) *
          (mtaConstC1 p L_p M_p + η₁ +
            mtaConstC2 q M η₂ C_u L_q M_q * (2 * D) ^ ((q : ℤ) - (p : ℤ))) *
            ΔF ^ ((p : ℝ) / ((p : ℝ) + 1))) / (M_p - L_p) ^ ((p : ℝ) / ((p : ℝ) + 1))) := by rfl

/-- Global sublinear KKT convergence constant when `M = 0` and `L_p < M_p`, governing the
`O(k^{-min(q/(p+1), p/(p+1))})` rate. -/
noncomputable def mtaConstCZeroM {m : ℕ} (p q : ℕ) (L_p M_p η₁ η₂ C_u D ΔF : ℝ)
    (L_q M_q : Fin m → ℝ) : ℝ :=
  max ((((p + 1).factorial : ℝ) ^ ((q : ℝ) / ((p : ℝ) + 1)) *
      (mtaConstC1 p L_p M_p * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + η₁ +
        mtaConstC2 q 0 η₂ C_u L_q M_q) * ΔF ^ ((q : ℝ) / ((p : ℝ) + 1))) /
        (M_p - L_p) ^ ((q : ℝ) / ((p : ℝ) + 1)))
    ((((p + 1).factorial : ℝ) ^ ((p : ℝ) / ((p : ℝ) + 1)) *
      (mtaConstC1 p L_p M_p + η₁ +
        mtaConstC2 q 0 η₂ C_u L_q M_q * (2 * D) ^ ((q : ℤ) - (p : ℤ))) *
        ΔF ^ ((p : ℝ) / ((p : ℝ) + 1))) / (M_p - L_p) ^ ((p : ℝ) / ((p : ℝ) + 1)))

theorem mtaConstCZeroM_def {m : ℕ} (p q : ℕ) (L_p M_p η₁ η₂ C_u D ΔF : ℝ) (L_q M_q : Fin m → ℝ) :
    mtaConstCZeroM p q L_p M_p η₁ η₂ C_u D ΔF L_q M_q =
      max ((((p + 1).factorial : ℝ) ^ ((q : ℝ) / ((p : ℝ) + 1)) *
          (mtaConstC1 p L_p M_p * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + η₁ +
            mtaConstC2 q 0 η₂ C_u L_q M_q) * ΔF ^ ((q : ℝ) / ((p : ℝ) + 1))) /
            (M_p - L_p) ^ ((q : ℝ) / ((p : ℝ) + 1)))
        ((((p + 1).factorial : ℝ) ^ ((p : ℝ) / ((p : ℝ) + 1)) *
          (mtaConstC1 p L_p M_p + η₁ +
            mtaConstC2 q 0 η₂ C_u L_q M_q * (2 * D) ^ ((q : ℤ) - (p : ℤ))) *
            ΔF ^ ((p : ℝ) / ((p : ℝ) + 1))) / (M_p - L_p) ^ ((p : ℝ) / ((p : ℝ) + 1))) := by rfl

@[simp, grind =]
theorem mtaConstCZeroM_apply {m : ℕ} (p q : ℕ) (L_p M_p η₁ η₂ C_u D ΔF : ℝ)
    (L_q M_q : Fin m → ℝ) :
    mtaConstCZeroM p q L_p M_p η₁ η₂ C_u D ΔF L_q M_q =
      max ((((p + 1).factorial : ℝ) ^ ((q : ℝ) / ((p : ℝ) + 1)) *
          (mtaConstC1 p L_p M_p * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + η₁ +
            mtaConstC2 q 0 η₂ C_u L_q M_q) * ΔF ^ ((q : ℝ) / ((p : ℝ) + 1))) /
            (M_p - L_p) ^ ((q : ℝ) / ((p : ℝ) + 1)))
        ((((p + 1).factorial : ℝ) ^ ((p : ℝ) / ((p : ℝ) + 1)) *
          (mtaConstC1 p L_p M_p + η₁ +
            mtaConstC2 q 0 η₂ C_u L_q M_q * (2 * D) ^ ((q : ℤ) - (p : ℤ))) *
            ΔF ^ ((p : ℝ) / ((p : ℝ) + 1))) / (M_p - L_p) ^ ((p : ℝ) / ((p : ℝ) + 1))) := by rfl

end Constants

/-! ### 3. Optimality-Measure Bound, Sublinear Rate, and Limit-Point KKT Stationarity -/

section KKTRateAndLimitPoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Single-step upper bound on `kktOptimalityMeasure` at `x_next` in terms of step-norm powers:
`kktOptimalityMeasure F₀ F q x_next u Λ` is bounded above by
`mtaConstC1 p L_p M_p * ‖x_next - x_curr‖^p + η₁ * ‖x_next - x_curr‖^(min p q) +`
`mtaConstC2 q M η₂ C_u L_q M_q * ‖x_next - x_curr‖^q`. -/
theorem kktOptimalityMeasure_le_step_norm {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p M_p M η₁ η₂ η₃ C_u : ℝ} {L_q M_q : Fin m → ℝ}
    {x_curr x_next : E} {u : Fin m → ℝ} {Λ : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hMp : 0 ≤ M_p) (hM : 0 ≤ M) (hMq : ∀ i, 0 ≤ M_q i) (hη₂ : 0 ≤ η₂)
    (hCu : ∀ i, u i ≤ C_u) (hCu_nn : 0 ≤ C_u)
    (hfeas_next : x_next ∈ feasibleSet F)
    (hakkt : IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ x_curr x_next u Λ) :
    kktOptimalityMeasure F₀ F q x_next u Λ ≤
      mtaConstC1 p L_p M_p * ‖x_next - x_curr‖ ^ p +
        η₁ * ‖x_next - x_curr‖ ^ min p q +
        mtaConstC2 q M η₂ C_u L_q M_q * ‖x_next - x_curr‖ ^ q := by
  rcases hasSmoothData_iff.mp hsmooth with
    ⟨hp, hq, hLp_pos, hLq_pos, hF₀_cd, hF₀_lip, hF_cd, hF_lip, _, _⟩
  rcases isMTAApproxKKT_iff.mp hakkt with ⟨hu_nn, _, hakkt_grad, hakkt_comp, _⟩
  set C1 := mtaConstC1 p L_p M_p
  set C2 := mtaConstC2 q M η₂ C_u L_q M_q
  set d := ‖x_next - x_curr‖
  let v₁ : E := ∇ F₀ x_next - ∇ (fun y ↦ Optimization.highOrderTaylorPoly F₀ p x_curr y) x_next
  let v₂ : E := ∇ (fun y ↦ mtaObjModel F₀ p q M_p M y x_curr) x_next + Λ +
    ∑ i : Fin m, u i • ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y x_curr) x_next
  let v₃ : E := -(((M_p / (p.factorial : ℝ)) * d ^ (p - 1)) • (x_next - x_curr))
  let v₄ : E := -(((M / (q.factorial : ℝ)) * d ^ (q - 1)) • (x_next - x_curr))
  let v₅ : E := ∑ i : Fin m,
    -(u i • (((M_q i / (q.factorial : ℝ)) * d ^ (q - 1)) • (x_next - x_curr)))
  let v₆ : E := ∑ i : Fin m,
    u i • (∇ (F i) x_next - ∇ (fun y ↦ Optimization.highOrderTaylorPoly (F i) q x_curr y) x_next)
  have hv₁ : ‖v₁‖ ≤ (L_p / (p.factorial : ℝ)) * d ^ p := by
    have hfd := hF₀_lip.norm_fderiv_sub_fderiv_highOrderTaylorPoly_le hp hF₀_cd x_curr x_next
    have h1 := (InnerProductSpace.toDual ℝ E).norm_map v₁
    dsimp only [v₁] at h1 ⊢; rw [map_sub, toDual_gradient, toDual_gradient] at h1; rwa [← h1]
  have hgrad_con : ∀ i : Fin m, ‖∇ (F i) x_next -
      ∇ (fun y ↦ Optimization.highOrderTaylorPoly (F i) q x_curr y) x_next‖ ≤
        (L_q i / (q.factorial : ℝ)) * d ^ q := fun i ↦ by
    have hfd := (hF_lip i).norm_fderiv_sub_fderiv_highOrderTaylorPoly_le hq (hF_cd i) x_curr x_next
    have h1 := (InnerProductSpace.toDual ℝ E).norm_map
      (∇ (F i) x_next - ∇ (fun y ↦ Optimization.highOrderTaylorPoly (F i) q x_curr y) x_next)
    rw [map_sub, toDual_gradient, toDual_gradient] at h1; rwa [← h1]
  have hdecomp : ∇ F₀ x_next + Λ + ∑ i : Fin m, u i • ∇ (F i) x_next =
      v₁ + v₂ + (v₃ + v₄ + v₅) + v₆ := by
    dsimp only [v₁, v₂, v₃, v₄, v₅, v₆]
    rw [gradient_mtaObjModel hp hq hF₀_cd.contDiffAt M_p M x_next]
    have hsum1 : ∑ i : Fin m, u i • ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y x_curr) x_next =
        ∑ i : Fin m, u i • ∇ (fun y ↦ Optimization.highOrderTaylorPoly (F i) q x_curr y) x_next +
          ∑ i : Fin m, u i • (((M_q i / (q.factorial : ℝ)) * d ^ (q - 1)) • (x_next - x_curr)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [gradient_mtaConModel hq (hF_cd i).contDiffAt (M_q i) x_next, smul_add]
    have hsum2 : ∑ i : Fin m, u i • (∇ (F i) x_next -
          ∇ (fun y ↦ Optimization.highOrderTaylorPoly (F i) q x_curr y) x_next) =
        ∑ i : Fin m, u i • ∇ (F i) x_next - ∑ i : Fin m, u i •
          ∇ (fun y ↦ Optimization.highOrderTaylorPoly (F i) q x_curr y) x_next := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ smul_sub (u i) _ _
    rw [hsum1, hsum2, Finset.sum_neg_distrib]; abel
  have hpow_p : d ^ (p - 1) * d = d ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have hpow_q : d ^ (q - 1) * d = d ^ q := by rw [← pow_succ, Nat.sub_add_cancel hq]
  have hstat_bound : ‖∇ F₀ x_next + Λ + ∑ i : Fin m, u i • ∇ (F i) x_next‖ ≤
      C1 * d ^ p + η₁ * d ^ min p q +
        ((C_u * (∑ i : Fin m, (M_q i + L_q i)) + M) / (q.factorial : ℝ)) * d ^ q := by
    rw [hdecomp]
    have ht1 := norm_add_le (v₁ + v₂ + (v₃ + v₄ + v₅)) v₆
    have ht2 := norm_add_le (v₁ + v₂) (v₃ + v₄ + v₅); have ht3 := norm_add_le v₁ v₂
    have ha1 := norm_add_le (v₃ + v₄) v₅; have ha2 := norm_add_le v₃ v₄
    have hv₃ : ‖v₃‖ = (M_p / (p.factorial : ℝ)) * d ^ p := by
      dsimp only [v₃]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, hpow_p]
    have hv₄ : ‖v₄‖ = (M / (q.factorial : ℝ)) * d ^ q := by
      dsimp only [v₄]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, hpow_q]
    have hv₅ : ‖v₅‖ ≤ (∑ i : Fin m, C_u * (M_q i / (q.factorial : ℝ))) * d ^ q := by
      dsimp only [v₅]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (Finset.sum_mul _ _ _).symm)
      rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (hu_nn i),
        Real.norm_of_nonneg (mul_nonneg (div_nonneg (hMq i) (Nat.cast_nonneg _))
          (pow_nonneg (norm_nonneg _) _)), mul_assoc, mul_assoc, hpow_q]
      exact (mul_le_mul_of_nonneg_right (hCu i) (by have := hMq i; positivity)).trans_eq (by ring)
    have hv₆ : ‖v₆‖ ≤ (∑ i : Fin m, C_u * (L_q i / (q.factorial : ℝ))) * d ^ q := by
      dsimp only [v₆]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (Finset.sum_mul _ _ _).symm)
      rw [norm_smul, Real.norm_of_nonneg (hu_nn i)]
      exact (mul_le_mul_of_nonneg_left (hgrad_con i) (hu_nn i)).trans
        ((mul_le_mul_of_nonneg_right (hCu i) (by have := hLq_pos i; positivity)).trans_eq (by ring))
    have hcomb1 : (L_p / (p.factorial : ℝ)) * d ^ p + (M_p / (p.factorial : ℝ)) * d ^ p =
        C1 * d ^ p := by rw [← add_mul]; simp [C1, add_div]
    have hcomb2 : (M / (q.factorial : ℝ)) * d ^ q +
        (∑ i : Fin m, C_u * (M_q i / (q.factorial : ℝ))) * d ^ q +
        (∑ i : Fin m, C_u * (L_q i / (q.factorial : ℝ))) * d ^ q =
        ((C_u * (∑ i : Fin m, (M_q i + L_q i)) + M) / (q.factorial : ℝ)) * d ^ q := by
      rw [← add_mul, ← add_mul, add_assoc, ← Finset.sum_add_distrib]; congr 1
      have h1 : ∑ i : Fin m, (C_u * (M_q i / (q.factorial : ℝ)) +
          C_u * (L_q i / (q.factorial : ℝ))) =
          (C_u * ∑ i : Fin m, (M_q i + L_q i)) / (q.factorial : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1]; ring
    have hv₂ : ‖v₂‖ ≤ η₁ * d ^ min p q := hakkt_grad
    linarith
  let supM : ℝ := Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
    (fun j : Option (Fin m) ↦ j.elim 0 fun i ↦ (M_q i + L_q i) / ((q + 1).factorial : ℝ))
  have hsupM_nn : 0 ≤ supM := Finset.le_sup' (s := Finset.univ)
    (f := fun j : Option (Fin m) ↦ j.elim 0 fun i ↦ (M_q i + L_q i) / ((q + 1).factorial : ℝ))
    (Finset.mem_univ none)
  have hcomp_bound : ∀ i : Fin m, (-u i * F i x_next) ^ ((q : ℝ) / ((q : ℝ) + 1)) ≤
      (C_u * supM + η₂ / ((q + 1).factorial : ℝ)) ^ ((q : ℝ) / ((q : ℝ) + 1)) * d ^ q := fun i ↦ by
    have htay := (hF_lip i).hasLipschitzIteratedDeriv.abs_sub_highOrderTaylorPoly_le hq
      (hF_cd i) x_curr x_next
    have hlow : -(L_q i / ((q + 1).factorial : ℝ)) * d ^ (q + 1) ≤
        F i x_next - Optimization.highOrderTaylorPoly (F i) q x_curr x_next := by
      linarith [(abs_le.mp htay).1]
    have hcomp_akkt : -u i * mtaConModel (F i) q (M_q i) x_next x_curr ≤
        (η₂ / ((q + 1).factorial : ℝ)) * d ^ (q + 1) := by linarith [(abs_le.mp (hakkt_comp i)).1]
    have hprod_le : -u i * F i x_next ≤ (u i * ((M_q i + L_q i) / ((q + 1).factorial : ℝ)) +
        η₂ / ((q + 1).factorial : ℝ)) * d ^ (q + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hlow (hu_nn i)
      rw [mtaConModel_def] at hcomp_akkt; rw [add_div]; linarith
    have hle_sup : (M_q i + L_q i) / ((q + 1).factorial : ℝ) ≤ supM :=
      Finset.le_sup' (s := Finset.univ)
        (f := fun j : Option (Fin m) ↦ j.elim 0 fun k ↦ (M_q k + L_q k) / ((q + 1).factorial : ℝ))
        (Finset.mem_univ (some i))
    have hcoeff_le : u i * ((M_q i + L_q i) / ((q + 1).factorial : ℝ)) +
        η₂ / ((q + 1).factorial : ℝ) ≤ C_u * supM + η₂ / ((q + 1).factorial : ℝ) := by
      have hnn1 : 0 ≤ (M_q i + L_q i) / ((q + 1).factorial : ℝ) := by
        have := hMq i; have := hLq_pos i; positivity
      linarith [mul_le_mul (hCu i) hle_sup hnn1 hCu_nn]
    have hneg_le := hprod_le.trans
      (mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg (norm_nonneg _) _))
    have hnn_lhs : 0 ≤ -u i * F i x_next := by
      nlinarith [hu_nn i, mem_feasibleSet_iff.mp hfeas_next i]
    have hpow_le := Real.rpow_le_rpow hnn_lhs hneg_le (by positivity : 0 ≤ (q : ℝ) / ((q : ℝ) + 1))
    rw [Real.mul_rpow (by positivity) (pow_nonneg (norm_nonneg _) _), ← Real.rpow_natCast d (q + 1),
      ← Real.rpow_mul (norm_nonneg _),
      show ((q + 1 : ℕ) : ℝ) * ((q : ℝ) / ((q : ℝ) + 1)) = (q : ℝ) by push_cast; field_simp,
      Real.rpow_natCast] at hpow_le
    exact hpow_le
  have hC1_nn : 0 ≤ C1 := mtaConstC1_nonneg hLp_pos.le hMp
  have hC2_nn : 0 ≤ C2 := mtaConstC2_nonneg hM hη₂ hCu_nn (fun i ↦ (hLq_pos i).le) hMq
  have hη₁_term : 0 ≤ η₁ * d ^ min p q := (norm_nonneg _).trans hakkt_grad
  rw [kktOptimalityMeasure_le_iff (by positivity)]
  have hC2_eq : C2 = (C_u * (∑ i : Fin m, (M_q i + L_q i)) + M) / (q.factorial : ℝ) +
      (C_u * supM + η₂ / ((q + 1).factorial : ℝ)) ^ ((q : ℝ) / ((q : ℝ) + 1)) :=
    mtaConstC2_def q M η₂ C_u L_q M_q
  have hrpow_nn : 0 ≤ (C_u * supM + η₂ / ((q + 1).factorial : ℝ)) ^ ((q : ℝ) / ((q : ℝ) + 1)) :=
    by positivity
  refine ⟨by rw [hC2_eq]; nlinarith [hstat_bound, pow_nonneg (norm_nonneg (x_next - x_curr)) q],
    fun i ↦ ?_⟩
  rw [hC2_eq]
  have hgrad_nn : 0 ≤ (C_u * (∑ j : Fin m, (M_q j + L_q j)) + M) / (q.factorial : ℝ) :=
    div_nonneg (add_nonneg (mul_nonneg hCu_nn
      (Finset.sum_nonneg fun j _ ↦ by linarith [hMq j, hLq_pos j])) hM) (Nat.cast_nonneg _)
  nlinarith [hcomp_bound i, pow_nonneg (norm_nonneg (x_next - x_curr)) p,
    pow_nonneg (norm_nonneg (x_next - x_curr)) q]

/-- Any fixed point `x_k` (`x_{k+1} = x_k`) of the moving Taylor approximate KKT conditions that
belongs to `feasibleSet F` satisfies `IsKKTPoint F₀ h F x_k`. -/
theorem isKKTPoint_of_fixed_point {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p M_p M η₁ η₂ η₃ : ℝ} {L_q M_q : Fin m → ℝ}
    {x_k : E} {u : Fin m → ℝ} {Λ : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hMp : 0 ≤ M_p) (hM : 0 ≤ M) (hMq : ∀ i, 0 ≤ M_q i) (hη₂ : 0 ≤ η₂)
    (hfeas : x_k ∈ feasibleSet F)
    (hakkt : IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ x_k x_k u Λ) :
    IsKKTPoint F₀ h F x_k := by
  have hu_nn := (isMTAApproxKKT_iff.mp hakkt).1
  have hΛ := (isMTAApproxKKT_iff.mp hakkt).2.1
  have hle := kktOptimalityMeasure_le_step_norm hsmooth hMp hM hMq hη₂
    (fun i ↦ Finset.single_le_sum (fun j _ ↦ hu_nn j) (Finset.mem_univ i))
    (Finset.sum_nonneg fun i _ ↦ hu_nn i) hfeas hakkt
  have hp_ge : 1 ≤ p := (hasSmoothData_iff.mp hsmooth).1
  have hq_ge : 1 ≤ q := (hasSmoothData_iff.mp hsmooth).2.1
  simp only [sub_self, norm_zero, zero_pow (by omega : p ≠ 0), zero_pow (by omega : q ≠ 0),
    zero_pow (by omega : min p q ≠ 0), mul_zero, add_zero] at hle
  exact isKKTPoint_of_kktOptimalityMeasure_eq_zero hq_ge hfeas hu_nn hΛ
    (le_antisymm hle (kktOptimalityMeasure_nonneg F₀ F q x_k u Λ))

/-- Abstract global sublinear rate for `kktOptimalityMeasure` from step-wise residual constants
`(C1, η₁, C2)` and power-decrease margins `(R_q, s_q)` and `(R_p, s_p)`. -/
theorem min_kktOptimalityMeasure_le_of_step_bounds {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q s_q s_p : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hsq : 1 ≤ s_q) (hsp : 1 ≤ s_p)
    {C1 η₁ C2 R_q R_p D F_inf : ℝ} {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hC1_nn : 0 ≤ C1) (hη₁_nn : 0 ≤ η₁) (hC2_nn : 0 ≤ C2)
    (hRq : 0 < R_q) (hRp : 0 < R_p) (hD_pos : 0 < D) (hD : ∀ t, ‖x t‖ ≤ D)
    (hFinf : ∀ t, F_inf ≤ compositeObj F₀ h (x t))
    (hexp_qp : q ≤ p → (q : ℝ) / (s_q : ℝ) ≤ (p : ℝ) / (s_p : ℝ))
    (hexp_pq : p ≤ q → (p : ℝ) / (s_p : ℝ) ≤ (q : ℝ) / (s_q : ℝ))
    (hmeas : ∀ t, kktOptimalityMeasure F₀ F q (x (t + 1)) (u (t + 1)) (Λ (t + 1)) ≤
      C1 * ‖x (t + 1) - x t‖ ^ p + η₁ * ‖x (t + 1) - x t‖ ^ min p q +
        C2 * ‖x (t + 1) - x t‖ ^ q)
    (hdesc_q : ∀ t, (R_q / (s_q.factorial : ℝ)) * ‖x (t + 1) - x t‖ ^ s_q ≤
      compositeObj F₀ h (x t) - compositeObj F₀ h (x (t + 1)))
    (hdesc_p : ∀ t, (R_p / (s_p.factorial : ℝ)) * ‖x (t + 1) - x t‖ ^ s_p ≤
      compositeObj F₀ h (x t) - compositeObj F₀ h (x (t + 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ j ∈ Finset.Icc 1 k, kktOptimalityMeasure F₀ F q (x j) (u j) (Λ j) ≤
      (let ΔF := compositeObj F₀ h (x 0) - F_inf
      max (((s_q.factorial : ℝ) ^ ((q : ℝ) / (s_q : ℝ)) *
            (C1 * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + η₁ + C2) *
            ΔF ^ ((q : ℝ) / (s_q : ℝ))) / R_q ^ ((q : ℝ) / (s_q : ℝ)))
        (((s_p.factorial : ℝ) ^ ((p : ℝ) / (s_p : ℝ)) *
            (C1 + η₁ + C2 * (2 * D) ^ ((q : ℤ) - (p : ℤ))) *
            ΔF ^ ((p : ℝ) / (s_p : ℝ))) / R_p ^ ((p : ℝ) / (s_p : ℝ)))) /
        (k : ℝ) ^ min ((q : ℝ) / (s_q : ℝ)) ((p : ℝ) / (s_p : ℝ)) := by
  have hstep_D : ∀ t : ℕ, ‖x (t + 1) - x t‖ ≤ 2 * D := fun t ↦
    (norm_sub_le _ _).trans ((add_le_add (hD (t + 1)) (hD t)).trans_eq (by ring))
  obtain ⟨jStar, hjStar_mem, hjStar_min⟩ := Finset.exists_min_image (Finset.Icc 1 k)
    (fun j ↦ kktOptimalityMeasure F₀ F q (x j) (u j) (Λ j)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  refine ⟨jStar, hjStar_mem, ?_⟩
  set mVal := kktOptimalityMeasure F₀ F q (x jStar) (u jStar) (Λ jStar)
  have hmVal_nn : 0 ≤ mVal := kktOptimalityMeasure_nonneg _ _ _ _ _ _
  have hmVal_le : ∀ t ∈ Finset.range k,
      mVal ≤ kktOptimalityMeasure F₀ F q (x (t + 1)) (u (t + 1)) (Λ (t + 1)) := fun t ht ↦
    hjStar_min (t + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, Finset.mem_range.mp ht⟩)
  rcases le_total q p with hqp | hpq
  · rw [min_eq_left (hexp_qp hqp)]
    have hzpow_pq : (2 * D) ^ ((p : ℤ) - (q : ℤ)) = (2 * D) ^ (p - q) := by
      rw [← Nat.cast_sub hqp, zpow_natCast]
    have hK_bound : ∀ t ∈ Finset.range k,
        mVal ≤ (C1 * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + η₁ + C2) * ‖x (t + 1) - x t‖ ^ q :=
      fun t ht ↦ by
        rw [hzpow_pq]; have h1 := (hmVal_le t ht).trans (hmeas t); rw [min_eq_right hqp] at h1
        have hpow_p : ‖x (t + 1) - x t‖ ^ p ≤ (2 * D) ^ (p - q) * ‖x (t + 1) - x t‖ ^ q := by
          rw [show ‖x (t + 1) - x t‖ ^ p = ‖x (t + 1) - x t‖ ^ (p - q) * ‖x (t + 1) - x t‖ ^ q by
            rw [← pow_add, Nat.sub_add_cancel hqp]]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hstep_D t) _)
            (pow_nonneg (norm_nonneg _) _)
        nlinarith [mul_le_mul_of_nonneg_left hpow_p hC1_nn]
    exact (min_rate_helper hk hq hsq hmVal_nn (by positivity) hRq hFinf hK_bound
      fun t _ ↦ hdesc_q t).trans (div_le_div_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg k) _))
  · rw [min_eq_right (hexp_pq hpq)]
    have hzpow_qp : (2 * D) ^ ((q : ℤ) - (p : ℤ)) = (2 * D) ^ (q - p) := by
      rw [← Nat.cast_sub hpq, zpow_natCast]
    have hK_bound : ∀ t ∈ Finset.range k,
        mVal ≤ (C1 + η₁ + C2 * (2 * D) ^ ((q : ℤ) - (p : ℤ))) * ‖x (t + 1) - x t‖ ^ p :=
      fun t ht ↦ by
        rw [hzpow_qp]; have h1 := (hmVal_le t ht).trans (hmeas t); rw [min_eq_left hpq] at h1
        have hpow_q : ‖x (t + 1) - x t‖ ^ q ≤ (2 * D) ^ (q - p) * ‖x (t + 1) - x t‖ ^ p := by
          rw [show ‖x (t + 1) - x t‖ ^ q = ‖x (t + 1) - x t‖ ^ (q - p) * ‖x (t + 1) - x t‖ ^ p by
            rw [← pow_add, Nat.sub_add_cancel hpq]]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hstep_D t) _)
            (pow_nonneg (norm_nonneg _) _)
        nlinarith [mul_le_mul_of_nonneg_left hpow_q hC2_nn]
    exact (min_rate_helper hk hp hsp hmVal_nn (by positivity) hRp hFinf hK_bound
      fun t _ ↦ hdesc_p t).trans (div_le_div_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg k) _))

/-- Global sublinear convergence rate `O(k^{-min(q/(q+1), p/(p+1))})` for the best KKT optimality
measure over the first `k` moving Taylor steps when `L_p < M_p`, `0 < M`, and `0 < D`. -/
theorem min_kktOptimalityMeasure_le_rate {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p M_p M η₁ η₂ η₃ C_u D F_inf : ℝ} {L_q M_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hMp : L_p < M_p) (hM : 0 < M) (hMq : ∀ i, 0 ≤ M_q i) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (hCu : ∀ k i, u (k + 1) i ≤ C_u) (hCu_nn : 0 ≤ C_u) (hD_pos : 0 < D) (hD : ∀ k, ‖x k‖ ≤ D)
    (hfeas : ∀ k, x k ∈ feasibleSet F) (hFinf : ∀ k, F_inf ≤ compositeObj F₀ h (x k))
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ (x k) (x (k + 1)) (u (k + 1))
      (Λ (k + 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ j ∈ Finset.Icc 1 k, kktOptimalityMeasure F₀ F q (x j) (u j) (Λ j) ≤
      mtaConstC p q L_p M_p M η₁ η₂ C_u D (compositeObj F₀ h (x 0) - F_inf) L_q M_q /
        (k : ℝ) ^ min ((q : ℝ) / ((q : ℝ) + 1)) ((p : ℝ) / ((p : ℝ) + 1)) := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, hLp_pos, hLq_pos, hF₀_cd, hF₀_lip, _, _, _, _⟩
  have hstep := fun t ↦ mta_descent_step hp hF₀_cd hF₀_lip (hdesc t)
  obtain ⟨j, hj, hle⟩ := min_kktOptimalityMeasure_le_of_step_bounds (s_q := q + 1) (s_p := p + 1)
    hp hq (by omega) (by omega)
    (mtaConstC1_nonneg hLp_pos.le (by linarith)) hη₁
    (mtaConstC2_nonneg hM.le hη₂ hCu_nn (fun i ↦ (hLq_pos i).le) hMq)
    hM (sub_pos.mpr hMp) hD_pos hD hFinf
    (fun hqp ↦ by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith [show (q : ℝ) ≤ (p : ℝ) by exact_mod_cast hqp])
    (fun hpq ↦ by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith [show (p : ℝ) ≤ (q : ℝ) by exact_mod_cast hpq])
    (fun t ↦ kktOptimalityMeasure_le_step_norm hsmooth (by linarith) hM.le hMq hη₂ (hCu t) hCu_nn
      (hfeas (t + 1)) (hakkt t))
    (fun t ↦ by
      have : 0 ≤ ((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x (t + 1) - x t‖ ^ (p + 1) := by
        positivity
      linarith [hstep t])
    (fun t ↦ by
      have : 0 ≤ (M / ((q + 1).factorial : ℝ)) * ‖x (t + 1) - x t‖ ^ (q + 1) := by positivity
      linarith [hstep t]) hk
  exact ⟨j, hj, by rw [mtaConstC_def]; simpa [Nat.cast_add, Nat.cast_one] using hle⟩

/-- Subsequential KKT convergence on a finite-dimensional real inner product space from bounded
feasible iterates, bounded nonnegative multipliers, convex subgradients `Λ (k + 1)`, and vanishing
`kktOptimalityMeasure`. -/
theorem exists_subseq_tendsto_isKKTPoint_of_tendsto_measure_zero [FiniteDimensional ℝ E]
    {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {p q : ℕ} {L_p C_u D : ℝ} {L_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hu_nn : ∀ k i, 0 ≤ u (k + 1) i) (hCu : ∀ k i, u (k + 1) i ≤ C_u)
    (hΛ : ∀ k, Λ (k + 1) ∈ convexSubdiff h (x (k + 1)))
    (hD : ∀ k, ‖x k‖ ≤ D) (hfeas : ∀ k, x k ∈ feasibleSet F)
    (hmeas_zero : Tendsto
      (fun k ↦ kktOptimalityMeasure F₀ F q (x (k + 1)) (u (k + 1)) (Λ (k + 1))) atTop (𝓝 0)) :
    ∃ xStar : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 xStar) ∧ IsKKTPoint F₀ h F xStar := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, _, _, hF₀_cd, _, hF_cd, _, hh_conv, hh_cont⟩
  let K : Set (E × E × (Fin m → ℝ)) := Metric.closedBall (0 : E) D ×ˢ
    (TauCeti.subgradientImage (innerₗ E) (fun z ↦ (h z : EReal)) (Metric.closedBall (0 : E) D) ×ˢ
      Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) C_u))
  have hK_comp : IsCompact K := (isCompact_closedBall 0 D).prod
    ((isCompact_subgradientImage_closedBall hh_conv D).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  let seq : ℕ → E × E × (Fin m → ℝ) := fun k ↦ (x (k + 1), Λ (k + 1), u (k + 1))
  have hseq_mem : ∀ k, seq k ∈ K := fun k ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hD (k + 1),
      by rw [TauCeti.mem_subgradientImage_iff]; exact ⟨x (k + 1),
        by rw [Metric.mem_closedBall, dist_zero_right]; exact hD (k + 1),
        by rw [← convexSubdiff_def]; exact hΛ k⟩,
      fun i _ ↦ ⟨hu_nn k i, hCu k i⟩⟩
  obtain ⟨⟨xStar, ΛStar, uStar⟩, hmem, φ, hφ_mono, hlim⟩ := hK_comp.tendsto_subseq hseq_mem
  have hx_lim : Tendsto (fun n ↦ x (φ n + 1)) atTop (𝓝 xStar) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hΛ_lim : Tendsto (fun n ↦ Λ (φ n + 1)) atTop (𝓝 ΛStar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hu_lim : Tendsto (fun n ↦ u (φ n + 1)) atTop (𝓝 uStar) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hmeas_sub := hmeas_zero.comp hφ_mono.tendsto_atTop
  have hxStar_feas : xStar ∈ feasibleSet F := mem_feasibleSet_iff.mpr fun i ↦
    le_of_tendsto ((hF_cd i).continuous.continuousAt.tendsto.comp hx_lim)
      (Filter.Eventually.of_forall fun n ↦ mem_feasibleSet_iff.mp (hfeas (φ n + 1)) i)
  have huStar_nn : ∀ i, 0 ≤ uStar i := fun i ↦ (hmem.2.2 i (Set.mem_univ i)).1
  have hΛStar_mem : ΛStar ∈ convexSubdiff h xStar := mem_convexSubdiff_iff.mpr fun y ↦
    le_of_tendsto ((hh_cont.continuousAt.tendsto.comp hx_lim).add
        (hΛ_lim.inner (tendsto_const_nhds.sub hx_lim)))
      (Filter.Eventually.of_forall fun n ↦ mem_convexSubdiff_iff.mp (hΛ (φ n)) y)
  have hstat0 : ∇ F₀ xStar + ΛStar + ∑ i : Fin m, uStar i • ∇ (F i) xStar = 0 := by
    have hcont_g0 : Continuous (∇ F₀) := (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hF₀_cd.continuous_fderiv (by exact_mod_cast (by omega : p ≠ 0)))
    have hcont_gi : ∀ i, Continuous (∇ (F i)) := fun i ↦
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((hF_cd i).continuous_fderiv (by exact_mod_cast (by omega : q ≠ 0)))
    have hgrad_lim := (((hcont_g0.continuousAt.tendsto.comp hx_lim).add hΛ_lim).add
      (tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦
        ((continuous_apply i).continuousAt.tendsto.comp hu_lim).smul
          ((hcont_gi i).continuousAt.tendsto.comp hx_lim))).norm
    have hgrad_zero := squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_lagrangian_grad_le_kktOptimalityMeasure F₀ F q (x (φ n + 1)) (u (φ n + 1))
        (Λ (φ n + 1))) hmeas_sub
    exact norm_eq_zero.mp (tendsto_nhds_unique hgrad_lim hgrad_zero)
  have hcomp0 : ∀ i : Fin m, uStar i * F i xStar = 0 := fun i ↦ by
    have hlim_i : Tendsto
        (fun n ↦ (-u (φ n + 1) i * F i (x (φ n + 1))) ^ ((q : ℝ) / ((q : ℝ) + 1)))
        atTop (𝓝 ((-uStar i * F i xStar) ^ ((q : ℝ) / ((q : ℝ) + 1)))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity : 0 ≤ (q : ℝ) / ((q : ℝ) + 1)))
        ).tendsto.comp ((((continuous_apply i).continuousAt.tendsto.comp hu_lim).neg).mul
          ((hF_cd i).continuous.continuousAt.tendsto.comp hx_lim))
    have hzero_i := squeeze_zero
      (fun n ↦ Real.rpow_nonneg (by
        nlinarith [hu_nn (φ n) i, mem_feasibleSet_iff.mp (hfeas (φ n + 1)) i]) _)
      (fun n ↦ complementarity_rpow_le_kktOptimalityMeasure F₀ F q (x (φ n + 1)) (u (φ n + 1))
        (Λ (φ n + 1)) i) hmeas_sub
    have hrpow0 := tendsto_nhds_unique hlim_i hzero_i
    have hnn : 0 ≤ -uStar i * F i xStar := by
      nlinarith [huStar_nn i, mem_feasibleSet_iff.mp hxStar_feas i]
    have hneg0 : -uStar i * F i xStar = 0 := by
      by_contra hne
      linarith [Real.rpow_pos_of_pos (lt_of_le_of_ne hnn (Ne.symm hne)) ((q : ℝ) / ((q : ℝ) + 1))]
    linarith
  exact ⟨xStar, fun n ↦ φ n + 1, fun a b hab ↦ Nat.succ_lt_succ (hφ_mono hab), hx_lim,
    isKKTPoint_iff.mpr ⟨hxStar_feas, uStar, ΛStar, huStar_nn, hΛStar_mem, hstat0, hcomp0⟩⟩

/-- On a finite-dimensional real inner product space, any bounded feasible moving Taylor iterate
sequence with bounded multipliers and `‖x (k + 1) - x k‖ → 0` admits a convergent subsequence
`x ∘ φ` whose limit `xStar` satisfies `IsKKTPoint F₀ h F xStar`. -/
theorem exists_subseq_tendsto_isKKTPoint [FiniteDimensional ℝ E] {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ C_u D : ℝ} {L_q M_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hMp : 0 ≤ M_p) (hM : 0 ≤ M) (hMq : ∀ i, 0 ≤ M_q i) (hη₂ : 0 ≤ η₂)
    (hCu : ∀ k i, u (k + 1) i ≤ C_u) (hCu_nn : 0 ≤ C_u) (hD : ∀ k, ‖x k‖ ≤ D)
    (hfeas : ∀ k, x k ∈ feasibleSet F)
    (hstep_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ (x k) (x (k + 1)) (u (k + 1))
      (Λ (k + 1))) :
    ∃ xStar : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 xStar) ∧ IsKKTPoint F₀ h F xStar := by
  have hp : 1 ≤ p := (hasSmoothData_iff.mp hsmooth).1
  have hq : 1 ≤ q := (hasSmoothData_iff.mp hsmooth).2.1
  have hpow0 : ∀ r : ℕ, r ≠ 0 → Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ r) atTop (𝓝 0) :=
    fun r hr ↦ by simpa [zero_pow hr] using hstep_zero.pow r
  have hrhs_zero : Tendsto
      (fun k ↦ mtaConstC1 p L_p M_p * ‖x (k + 1) - x k‖ ^ p + η₁ * ‖x (k + 1) - x k‖ ^ min p q +
        mtaConstC2 q M η₂ C_u L_q M_q * ‖x (k + 1) - x k‖ ^ q) atTop (𝓝 0) := by
    simpa using (((hpow0 p (by omega)).const_mul _).add
      ((hpow0 (min p q) (by omega)).const_mul _)).add ((hpow0 q (by omega)).const_mul _)
  exact exists_subseq_tendsto_isKKTPoint_of_tendsto_measure_zero hsmooth
    (fun k ↦ (isMTAApproxKKT_iff.mp (hakkt k)).1) hCu
    (fun k ↦ (isMTAApproxKKT_iff.mp (hakkt k)).2.1) hD hfeas
    (squeeze_zero (fun _ ↦ kktOptimalityMeasure_nonneg _ _ _ _ _ _)
      (fun k ↦ kktOptimalityMeasure_le_step_norm hsmooth hMp hM hMq hη₂ (hCu k) hCu_nn
        (hfeas (k + 1)) (hakkt k)) hrhs_zero)

/-- End-to-end nonconvex KKT convergence under the standing smoothness, bounded-sublevel,
Mangasarian–Fromovitz, model-descent, and dynamic approximate KKT assumptions. -/
theorem mta_convergence_to_kkt [FiniteDimensional ℝ E] {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ : ℝ} {L_q M_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F) (hmfcq : HasMFCQ F) (hx0 : x 0 ∈ feasibleSet F)
    (hMp : L_p < M_p) (hM : 0 < M) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hη₃ : 0 ≤ η₃)
    (hMq : ∀ i, L_q i + η₃ ≤ M_q i)
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ (x k) (x (k + 1)) (u (k + 1))
      (Λ (k + 1))) :
    ∃ (D C_u F_inf : ℝ), 0 < D ∧ 0 < C_u ∧ (∀ k, ‖x k‖ ≤ D) ∧
      (∀ k, ∑ i : Fin m, u (k + 1) i ≤ C_u) ∧
      Tendsto (fun k ↦ compositeObj F₀ h (x k)) atTop (𝓝 F_inf) ∧
      (∀ k, kktOptimalityMeasure F₀ F q (x (k + 1)) (u (k + 1)) (Λ (k + 1)) ≤
        mtaConstC1 p L_p M_p * ‖x (k + 1) - x k‖ ^ p + η₁ * ‖x (k + 1) - x k‖ ^ min p q +
          mtaConstC2 q M η₂ C_u L_q M_q * ‖x (k + 1) - x k‖ ^ q) ∧
      (∀ k, 1 ≤ k → ∃ j ∈ Finset.Icc 1 k, kktOptimalityMeasure F₀ F q (x j) (u j) (Λ j) ≤
        mtaConstC p q L_p M_p M η₁ η₂ C_u D (compositeObj F₀ h (x 0) - F_inf) L_q M_q /
          (k : ℝ) ^ min ((q : ℝ) / ((q : ℝ) + 1)) ((p : ℝ) / ((p : ℝ) + 1))) ∧
      (∃ xStar : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (x ∘ φ) atTop (𝓝 xStar) ∧ IsKKTPoint F₀ h F xStar) := by
  obtain ⟨_, hfeas, _, _, hbdd_range, ⟨D, hD_pos, hD⟩, ⟨F_inf, htend, hFinf⟩, hsum⟩ :=
    mta_iterates_feasible_bounded_summable hsmooth hsub hx0 hMp hM hη₃ hMq hdesc hakkt
  have hstep_zero := tendsto_step_norm_zero_of_summable hsum
  obtain ⟨C_u, hCu_pos, hCu_sum, _⟩ :=
    mta_multipliers_bounded hsmooth hmfcq hfeas hstep_zero hbdd_range hakkt
  have hCu_i : ∀ k i, u (k + 1) i ≤ C_u := fun k i ↦
    (Finset.single_le_sum (fun j _ ↦ (isMTAApproxKKT_iff.mp (hakkt k)).1 j)
      (Finset.mem_univ i)).trans (hCu_sum k)
  have hLp_pos := (hasSmoothData_iff.mp hsmooth).2.2.1
  have hLq_pos := (hasSmoothData_iff.mp hsmooth).2.2.2.1
  have hMp_nn : 0 ≤ M_p := by linarith
  have hMq_nn : ∀ i, 0 ≤ M_q i := fun i ↦ by linarith [hLq_pos i, hMq i]
  exact ⟨D, C_u, F_inf, hD_pos, hCu_pos, hD, hCu_sum, htend,
    fun k ↦ kktOptimalityMeasure_le_step_norm hsmooth hMp_nn hM.le hMq_nn hη₂ (hCu_i k) hCu_pos.le
      (hfeas (k + 1)) (hakkt k),
    fun k hk ↦ min_kktOptimalityMeasure_le_rate hsmooth hMp hM hMq_nn hη₁ hη₂ hCu_i hCu_pos.le
      hD_pos hD hfeas hFinf hdesc hakkt hk,
    exists_subseq_tendsto_isKKTPoint hsmooth hMp_nn hM.le hMq_nn hη₂ hCu_i hCu_pos.le hD hfeas
      hstep_zero hakkt⟩

/-! ### 4. Unregularized `M = 0` Sublinear Convergence Rate -/

/-- Global sublinear convergence rate `O(k^{-min(q/(p+1), p/(p+1))})` for the best KKT optimality
measure over the first `k` moving Taylor steps when `M = 0`, `L_p < M_p`, and `0 < D`. -/
theorem min_kktOptimalityMeasure_le_rate_zero_M {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p M_p η₁ η₂ η₃ C_u D F_inf : ℝ} {L_q M_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q) (hMp : L_p < M_p) (hMq : ∀ i, 0 ≤ M_q i)
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hCu : ∀ k i, u (k + 1) i ≤ C_u) (hCu_nn : 0 ≤ C_u)
    (hD_pos : 0 < D) (hD : ∀ k, ‖x k‖ ≤ D) (hfeas : ∀ k, x k ∈ feasibleSet F)
    (hFinf : ∀ k, F_inf ≤ compositeObj F₀ h (x k))
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p 0 (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p 0 M_q η₁ η₂ η₃ (x k) (x (k + 1)) (u (k + 1))
      (Λ (k + 1))) {k : ℕ} (hk : 1 ≤ k) :
    ∃ j ∈ Finset.Icc 1 k, kktOptimalityMeasure F₀ F q (x j) (u j) (Λ j) ≤
      mtaConstCZeroM p q L_p M_p η₁ η₂ C_u D (compositeObj F₀ h (x 0) - F_inf) L_q M_q /
        (k : ℝ) ^ min ((q : ℝ) / ((p : ℝ) + 1)) ((p : ℝ) / ((p : ℝ) + 1)) := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, hLp_pos, hLq_pos, hF₀_cd, hF₀_lip, _, _, _, _⟩
  have hstep : ∀ t, ((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x (t + 1) - x t‖ ^ (p + 1) ≤
      compositeObj F₀ h (x t) - compositeObj F₀ h (x (t + 1)) :=
    fun t ↦ by simpa using mta_descent_step hp hF₀_cd hF₀_lip (hdesc t)
  obtain ⟨j, hj, hle⟩ := min_kktOptimalityMeasure_le_of_step_bounds (s_q := p + 1) (s_p := p + 1)
    hp hq (by omega) (by omega) (mtaConstC1_nonneg hLp_pos.le (by linarith)) hη₁
    (mtaConstC2_nonneg le_rfl hη₂ hCu_nn (fun i ↦ (hLq_pos i).le) hMq)
    (sub_pos.mpr hMp) (sub_pos.mpr hMp) hD_pos hD hFinf
    (fun hqp ↦ div_le_div_of_nonneg_right (by exact_mod_cast hqp) (by positivity))
    (fun hpq ↦ div_le_div_of_nonneg_right (by exact_mod_cast hpq) (by positivity))
    (fun t ↦ kktOptimalityMeasure_le_step_norm hsmooth (by linarith) le_rfl hMq hη₂ (hCu t) hCu_nn
      (hfeas (t + 1)) (hakkt t)) hstep hstep hk
  exact ⟨j, hj, by rw [mtaConstCZeroM_def]; simpa [Nat.cast_add, Nat.cast_one] using hle⟩

end KKTRateAndLimitPoints

end Papers.arxiv_2402_15022
