module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16954.WindowBounds

/-!
# Approximate Descent Property (`arXiv:2405.16954`)

This module formalizes the time-window approximate descent lemma (`lem:approx-desent`) from
Junwen Qiu, Bohao Ma, and Andre Milzarek, *Convergence of SGD with momentum in the nonconvex
setting: A time window-based analysis*, `arXiv:2405.16954` (2024).

For general parameters `λ ∈ [0, 1)` and `ν ≥ 0`, the unified version `approx_descent_unified`
evaluates the merit function `ℳ` and its gradient `∇ℳ` at `(meritFirst lam x (γ_k), auxZ lam x
(γ_k))`, avoiding the `λ = 0, ν > 0` obstruction in the literal statement. Restricting to
`(0 < lam ∧ lam < 1 ∧ 0 ≤ nu) ∨ (lam = 0 ∧ nu = 0)` recovers the exact literal inequality
(`ae_approx_descent`).

## Main declarations

* `Papers.arxiv_2405_16954.approx_descent_unified`: unified pathwise and uniform-in-`ω`
  approximate descent bound valid for all `lam ∈ Set.Ico 0 1` and `0 ≤ nu`.
* `Papers.arxiv_2405_16954.ae_approx_descent_unified`: almost-sure unified approximate descent.
* `Papers.arxiv_2405_16954.approx_descent_all`, `Papers.arxiv_2405_16954.ae_approx_descent`:
  exact `lem:approx-desent` under `(0 < lam ∧ lam < 1 ∧ 0 ≤ nu) ∨ (lam = 0 ∧ nu = 0)`.

## Source correspondence

* `\label{lem:approx-desent}` (`sgdm.tex`, lines 655–662,
  1290–1370): `approx_descent_unified`, `ae_approx_descent_unified`, `approx_descent_all`,
  `ae_approx_descent`.

## Formalization Notes

* At `λ = 0, ν > 0`, `merit (x^{γ_k}, z^{γ_k}) = f(x^{γ_k})` fails to capture `‖x^{γ_k} -
  x^{γ_k - 1}‖` and the literal `lem:approx-desent` admits counterexamples; repaired uniformly via
  `meritFirst`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2405_16954

section DescentHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma descent_inner_T1_le {L fLow lam nu : ℝ} {f : E → ℝ}
    (hf : IsSmoothLowerBounded L fLow f) (x : ℕ → E) (m : ℕ) {eps₁ : ℝ} (heps₁ : 0 < eps₁) :
    -⟪gradient f (auxZ lam x m), gradient f (x m)⟫ ≤
      -(1 - eps₁ / 2) * ‖gradient f (auxZ lam x m)‖ ^ 2 +
        (L ^ 2 / (2 * eps₁)) *
          (if lam = 0 ∧ nu = 0 then (0 : ℝ) else ‖auxZ lam x m - meritFirst lam x m‖ ^ 2) := by
  have hL : 0 < L := hf.pos
  by_cases hlam0 : lam = 0
  · rw [hlam0, auxZ_zero, real_inner_self_eq_norm_sq]
    have h1 : 0 ≤ (eps₁ / 2) * ‖gradient f (x m)‖ ^ 2 :=
      mul_nonneg (half_pos heps₁).le (sq_nonneg _)
    have h2 : 0 ≤ (L ^ 2 / (2 * eps₁)) *
        (if (0 : ℝ) = 0 ∧ nu = 0 then (0 : ℝ) else ‖x m - meritFirst 0 x m‖ ^ 2) := by
      split_ifs <;> positivity
    linarith only [h1, h2]
  · have hcond : ¬ (lam = 0 ∧ nu = 0) := fun h ↦ hlam0 h.1
    simp only [hcond, ↓reduceIte, meritFirst_of_ne hlam0]
    have hdecomp : -⟪gradient f (auxZ lam x m), gradient f (x m)⟫ =
        -‖gradient f (auxZ lam x m)‖ ^ 2 +
          ⟪gradient f (auxZ lam x m), gradient f (auxZ lam x m) - gradient f (x m)⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have hcs : ⟪gradient f (auxZ lam x m), gradient f (auxZ lam x m) - gradient f (x m)⟫ ≤
        ‖gradient f (auxZ lam x m)‖ * (L * ‖auxZ lam x m - x m‖) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hf.hasLipschitzGrad.2.2 _ _) (norm_nonneg _))
    have hsq : 0 ≤ (eps₁ * ‖gradient f (auxZ lam x m)‖ - L * ‖auxZ lam x m - x m‖) ^ 2 /
        (2 * eps₁) := div_nonneg (sq_nonneg _) (by positivity)
    have halg : (eps₁ * ‖gradient f (auxZ lam x m)‖ - L * ‖auxZ lam x m - x m‖) ^ 2 /
        (2 * eps₁) =
        (eps₁ / 2) * ‖gradient f (auxZ lam x m)‖ ^ 2 -
          ‖gradient f (auxZ lam x m)‖ * (L * ‖auxZ lam x m - x m‖) +
          (L ^ 2 / (2 * eps₁)) * ‖auxZ lam x m - x m‖ ^ 2 := by
      field_simp [heps₁.ne']; ring
    linarith only [hdecomp, hcs, hsq, halg]

private lemma descent_inner_T2_term_le {L fLow nu eps₂ : ℝ} {f : E → ℝ}
    (hf : IsSmoothLowerBounded L fLow f) (hnu : 0 ≤ nu) (heps₂ : 0 < eps₂)
    (g xm xi xim1 : E) :
    ⟪g, gradient f xm - gradient f (xi + nu • (xi - xim1))⟫ ≤
      eps₂ * ‖g‖ ^ 2 + (L ^ 2 * (1 + nu) ^ 2 / (2 * eps₂)) * ‖xi - xm‖ ^ 2 +
        (L ^ 2 * nu ^ 2 / (2 * eps₂)) * ‖xim1 - xm‖ ^ 2 := by
  have hL : 0 < L := hf.pos
  have hdiff : (xi + nu • (xi - xim1)) - xm = (1 + nu) • (xi - xm) - nu • (xim1 - xm) := by
    module
  have hnorm_tilde : ‖(xi + nu • (xi - xim1)) - xm‖ ≤
      (1 + nu) * ‖xi - xm‖ + nu * ‖xim1 - xm‖ := by
    rw [hdiff]
    calc ‖(1 + nu) • (xi - xm) - nu • (xim1 - xm)‖
        ≤ ‖(1 + nu) • (xi - xm)‖ + ‖nu • (xim1 - xm)‖ := norm_sub_le _ _
      _ = (1 + nu) * ‖xi - xm‖ + nu * ‖xim1 - xm‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hnu]
  have hlip : ‖gradient f xm - gradient f (xi + nu • (xi - xim1))‖ ≤
      L * ((1 + nu) * ‖xi - xm‖ + nu * ‖xim1 - xm‖) := by
    rw [norm_sub_rev]
    exact (hf.hasLipschitzGrad.2.2 _ _).trans (mul_le_mul_of_nonneg_left hnorm_tilde hL.le)
  have hcs : ⟪g, gradient f xm - gradient f (xi + nu • (xi - xim1))⟫ ≤
      ‖g‖ * (L * (1 + nu) * ‖xi - xm‖) + ‖g‖ * (L * nu * ‖xim1 - xm‖) := by
    have h1 := (real_inner_le_norm g (gradient f xm - gradient f (xi + nu • (xi - xim1)))).trans
      (mul_le_mul_of_nonneg_left hlip (norm_nonneg g))
    linarith only [h1]
  have hsq1 : 0 ≤ (eps₂ * ‖g‖ - L * (1 + nu) * ‖xi - xm‖) ^ 2 / (2 * eps₂) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have halg1 : (eps₂ * ‖g‖ - L * (1 + nu) * ‖xi - xm‖) ^ 2 / (2 * eps₂) =
      (eps₂ / 2) * ‖g‖ ^ 2 - ‖g‖ * (L * (1 + nu) * ‖xi - xm‖) +
        (L ^ 2 * (1 + nu) ^ 2 / (2 * eps₂)) * ‖xi - xm‖ ^ 2 := by
    field_simp [heps₂.ne']; ring
  have hsq2 : 0 ≤ (eps₂ * ‖g‖ - L * nu * ‖xim1 - xm‖) ^ 2 / (2 * eps₂) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have halg2 : (eps₂ * ‖g‖ - L * nu * ‖xim1 - xm‖) ^ 2 / (2 * eps₂) =
      (eps₂ / 2) * ‖g‖ ^ 2 - ‖g‖ * (L * nu * ‖xim1 - xm‖) +
        (L ^ 2 * nu ^ 2 / (2 * eps₂)) * ‖xim1 - xm‖ ^ 2 := by
    field_simp [heps₂.ne']; ring
  linarith only [hcs, hsq1, halg1, hsq2, halg2]

private lemma descent_inner_T2_le {L fLow lam nu T : ℝ} {f : E → ℝ} {α : ℕ → ℝ}
    (hf : IsSmoothLowerBounded L fLow f) (hnu : 0 ≤ nu) (hα_pos : ∀ k ≥ 1, 0 < α k)
    (x : ℕ → E) {k : ℕ} (hk : 1 ≤ k) {eps₂ : ℝ} (heps₂ : 0 < eps₂) :
    let m := windowIndex α T k
    let n := windowIndex α T (k + 1)
    ∑ i ∈ Finset.Ico m n, α i * ⟪gradient f (auxZ lam x m),
        gradient f (x m) - gradient f (sgdmTilde nu x i)⟫ ≤
      eps₂ * timeScale α m n * ‖gradient f (auxZ lam x m)‖ ^ 2 +
        ((1 + 2 * nu) ^ 2 * L ^ 2 / (2 * eps₂)) * timeScale α m n * windowDiam α T lam x k ^ 2 +
        (L ^ 2 * nu ^ 2 / (2 * eps₂)) * α m * ‖x m - x (m - 1)‖ ^ 2 := by
  intro m n
  have hm1 : 1 ≤ m := hk.trans (le_windowIndex α T k)
  have hmn : m < n := windowIndex_strictMono α T (Nat.lt_succ_self k)
  have hterm : ∑ i ∈ Finset.Ico m n, α i * ⟪gradient f (auxZ lam x m),
        gradient f (x m) - gradient f (sgdmTilde nu x i)⟫ ≤
      ∑ i ∈ Finset.Ico m n, α i * (eps₂ * ‖gradient f (auxZ lam x m)‖ ^ 2 +
        (L ^ 2 * (1 + nu) ^ 2 / (2 * eps₂)) * ‖x i - x m‖ ^ 2 +
        (L ^ 2 * nu ^ 2 / (2 * eps₂)) * ‖x (i - 1) - x m‖ ^ 2) := by
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_
      (hα_pos i (hm1.trans (Finset.mem_Ico.mp hi).1)).le
    rw [sgdmTilde_def]
    exact descent_inner_T2_term_le hf hnu heps₂ (gradient f (auxZ lam x m)) (x m) (x i) (x (i - 1))
  have hx_sum : ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ ^ 2 ≤
      timeScale α m n * windowDiam α T lam x k ^ 2 := by
    rw [timeScale_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_
      (hα_pos i (hm1.trans (Finset.mem_Ico.mp hi).1)).le
    rcases eq_or_lt_of_le (Finset.mem_Ico.mp hi).1 with rfl | hmi
    · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg _
    · exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_windowIndex_le_windowDiam α T lam x
          ((mem_windowSet_iff α T k i).mpr ⟨hmi, (Finset.mem_Ico.mp hi).2.le⟩)) 2
  have hx_prev_sum : ∑ i ∈ Finset.Ico m n, α i * ‖x (i - 1) - x m‖ ^ 2 ≤
      α m * ‖x m - x (m - 1)‖ ^ 2 + timeScale α m n * windowDiam α T lam x k ^ 2 := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hmn, norm_sub_rev (x (m - 1)) (x m)]
    refine add_le_add le_rfl ?_
    calc ∑ i ∈ Finset.Ico (m + 1) n, α i * ‖x (i - 1) - x m‖ ^ 2
        ≤ ∑ i ∈ Finset.Ico (m + 1) n, α i * windowDiam α T lam x k ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hmem := Finset.mem_Ico.mp hi
          refine mul_le_mul_of_nonneg_left ?_ (hα_pos i (hm1.trans (by omega : m ≤ i))).le
          rcases eq_or_lt_of_le (by omega : m ≤ i - 1) with heq | hlt
          · rw [← heq, sub_self, norm_zero, sq_eq_zero_iff.mpr rfl]
            exact sq_nonneg _
          · exact pow_le_pow_left₀ (norm_nonneg _)
              (norm_sub_windowIndex_le_windowDiam α T lam x
                ((mem_windowSet_iff α T k (i - 1)).mpr ⟨hlt, by omega⟩)) 2
      _ ≤ ∑ i ∈ Finset.Ico m n, α i * windowDiam α T lam x k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.le_succ m))
            fun i hi _ ↦ mul_nonneg (hα_pos i (hm1.trans (Finset.mem_Ico.mp hi).1)).le
              (sq_nonneg _)
      _ = timeScale α m n * windowDiam α T lam x k ^ 2 := by rw [timeScale_def, Finset.sum_mul]
  have hsum_split :
      ∑ i ∈ Finset.Ico m n, α i * (eps₂ * ‖gradient f (auxZ lam x m)‖ ^ 2 +
        (L ^ 2 * (1 + nu) ^ 2 / (2 * eps₂)) * ‖x i - x m‖ ^ 2 +
        (L ^ 2 * nu ^ 2 / (2 * eps₂)) * ‖x (i - 1) - x m‖ ^ 2) =
      eps₂ * timeScale α m n * ‖gradient f (auxZ lam x m)‖ ^ 2 +
        (L ^ 2 * (1 + nu) ^ 2 / (2 * eps₂)) * ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ ^ 2 +
        (L ^ 2 * nu ^ 2 / (2 * eps₂)) *
          ∑ i ∈ Finset.Ico m n, α i * ‖x (i - 1) - x m‖ ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib]
    have hA : ∑ i ∈ Finset.Ico m n, α i * (eps₂ * ‖gradient f (auxZ lam x m)‖ ^ 2) =
        eps₂ * timeScale α m n * ‖gradient f (auxZ lam x m)‖ ^ 2 := by
      rw [← Finset.sum_mul, timeScale_def]; ring
    have hB : ∑ i ∈ Finset.Ico m n, α i * (L ^ 2 * (1 + nu) ^ 2 / (2 * eps₂) * ‖x i - x m‖ ^ 2) =
        L ^ 2 * (1 + nu) ^ 2 / (2 * eps₂) * ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hC : ∑ i ∈ Finset.Ico m n, α i * (L ^ 2 * nu ^ 2 / (2 * eps₂) * ‖x (i - 1) - x m‖ ^ 2) =
        L ^ 2 * nu ^ 2 / (2 * eps₂) * ∑ i ∈ Finset.Ico m n, α i * ‖x (i - 1) - x m‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hA, hB, hC]
  have hnu_sq : (1 + nu) ^ 2 + nu ^ 2 ≤ (1 + 2 * nu) ^ 2 := by nlinarith only [hnu]
  have hL : 0 < L := hf.pos
  calc ∑ i ∈ Finset.Ico m n, α i * ⟪gradient f (auxZ lam x m),
          gradient f (x m) - gradient f (sgdmTilde nu x i)⟫
      ≤ _ := hterm
    _ = _ := hsum_split
    _ ≤ eps₂ * timeScale α m n * ‖gradient f (auxZ lam x m)‖ ^ 2 +
          (L ^ 2 * (1 + nu) ^ 2 / (2 * eps₂)) * (timeScale α m n * windowDiam α T lam x k ^ 2) +
          (L ^ 2 * nu ^ 2 / (2 * eps₂)) *
            (α m * ‖x m - x (m - 1)‖ ^ 2 + timeScale α m n * windowDiam α T lam x k ^ 2) := by
          refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx_sum (by positivity)))
            (mul_le_mul_of_nonneg_left hx_prev_sum (by positivity))
    _ = eps₂ * timeScale α m n * ‖gradient f (auxZ lam x m)‖ ^ 2 +
          (L ^ 2 * ((1 + nu) ^ 2 + nu ^ 2) / (2 * eps₂)) *
            (timeScale α m n * windowDiam α T lam x k ^ 2) +
          (L ^ 2 * nu ^ 2 / (2 * eps₂)) * α m * ‖x m - x (m - 1)‖ ^ 2 := by ring
    _ ≤ eps₂ * timeScale α m n * ‖gradient f (auxZ lam x m)‖ ^ 2 +
          ((1 + 2 * nu) ^ 2 * L ^ 2 / (2 * eps₂)) *
            (timeScale α m n * windowDiam α T lam x k ^ 2) +
          (L ^ 2 * nu ^ 2 / (2 * eps₂)) * α m * ‖x m - x (m - 1)‖ ^ 2 := by
          refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (timeScale_nonneg (fun i hi ↦ (hα_pos i (hm1.trans hi)).le) n)
              (sq_nonneg _)))) le_rfl
          rw [mul_comm ((1 + 2 * nu) ^ 2) (L ^ 2)]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnu_sq (sq_nonneg L)) (by positivity)
    _ = _ := by ring

omit [CompleteSpace E] in
private lemma descent_inner_T3_le (g err : E) {Δ s eps₃ : ℝ} (hΔ : 0 < Δ) (heps₃ : 0 < eps₃)
    (herr : ‖err‖ ≤ s) :
    ⟪g, err⟫ ≤ (eps₃ * Δ / 2) * ‖g‖ ^ 2 + s ^ 2 / (2 * eps₃ * Δ) := by
  have hs_nn : 0 ≤ s := (norm_nonneg err).trans herr
  have hcs : ⟪g, err⟫ ≤ ‖g‖ * s :=
    (real_inner_le_norm g err).trans (mul_le_mul_of_nonneg_left herr (norm_nonneg g))
  have hsq : 0 ≤ (eps₃ * Δ * ‖g‖ - s) ^ 2 / (2 * eps₃ * Δ) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have halg : (eps₃ * Δ * ‖g‖ - s) ^ 2 / (2 * eps₃ * Δ) =
      (eps₃ * Δ / 2) * ‖g‖ ^ 2 - ‖g‖ * s + s ^ 2 / (2 * eps₃ * Δ) := by
    field_simp [hΔ.ne', heps₃.ne']; ring
  linarith only [hcs, hsq, halg]

omit [CompleteSpace E] in
private lemma descent_nu_term_le {L lam nu : ℝ} (hL : 0 < L)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (x : ℕ → E) (m : ℕ) (αm : ℝ)
    (hstep_cond : (0 < lam → L * nu ^ 2 * αm ≤ lam ^ 2 / 80) ∧
      (lam = 0 → L * nu ^ 2 * αm ≤ 1 / 80)) :
    (L ^ 2 * nu ^ 2 / (2 * (1 / 8 : ℝ) * (1 - lam))) * αm * ‖x m - x (m - 1)‖ ^ 2 ≤
      (L / 20) * (if lam = 0 ∧ nu = 0 then (0 : ℝ) else
        ‖auxZ lam x m - meritFirst lam x m‖ ^ 2) := by
  have hlam0 : 0 ≤ lam := hlam.1
  have hlam1 : lam < 1 := hlam.2
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  by_cases h00 : lam = 0 ∧ nu = 0
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h00 hn, h00.2]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      zero_mul, le_refl]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h00]
    by_cases hlam_z : lam = 0
    · rw [hlam_z, auxZ_zero, meritFirst_zero, sub_zero, mul_one]
      have hcond := hstep_cond.2 hlam_z
      have hmul := mul_le_mul_of_nonneg_right hcond (sq_nonneg ‖x m - x (m - 1)‖)
      have h1 : (L ^ 2 * nu ^ 2 / (2 * (1 / 8 : ℝ))) * αm = 4 * L * (L * nu ^ 2 * αm) := by ring
      have h2 : 4 * L * (1 / 80 : ℝ) = L / 20 := by ring
      calc (L ^ 2 * nu ^ 2 / (2 * (1 / 8 : ℝ))) * αm * ‖x m - x (m - 1)‖ ^ 2
          = 4 * L * ((L * nu ^ 2 * αm) * ‖x m - x (m - 1)‖ ^ 2) := by rw [h1]; ring
        _ ≤ 4 * L * ((1 / 80 : ℝ) * ‖x m - x (m - 1)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (L / 20) * ‖x m - x (m - 1)‖ ^ 2 := by rw [← mul_assoc, h2]
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_z)
      rw [meritFirst_of_ne hlam_z]
      have hsc := congrArg (fun v : E ↦ ‖v‖ ^ 2) (one_sub_smul_auxZ_sub_self hlam1.ne x m)
      rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs] at hsc
      have hcond := hstep_cond.1 hlam_pos
      have hmul := mul_le_mul_of_nonneg_right hcond (sq_nonneg ‖x m - x (m - 1)‖)
      have heq1 : (L ^ 2 * nu ^ 2 / (2 * (1 / 8 : ℝ) * (1 - lam))) * αm * ‖x m - x (m - 1)‖ ^ 2 =
          (4 * L / (1 - lam)) * ((L * nu ^ 2 * αm) * ‖x m - x (m - 1)‖ ^ 2) := by
        field_simp [h1lam.ne']; ring
      have h1lam_le1 : 1 - lam ≤ 1 := by linarith only [hlam0]
      calc (L ^ 2 * nu ^ 2 / (2 * (1 / 8 : ℝ) * (1 - lam))) * αm * ‖x m - x (m - 1)‖ ^ 2
          = (4 * L / (1 - lam)) * ((L * nu ^ 2 * αm) * ‖x m - x (m - 1)‖ ^ 2) := heq1
        _ ≤ (4 * L / (1 - lam)) * ((lam ^ 2 / 80) * ‖x m - x (m - 1)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (L / 20) * (lam ^ 2 * ‖x m - x (m - 1)‖ ^ 2) / (1 - lam) := by ring
        _ = (L / 20) * ((1 - lam) ^ 2 * ‖auxZ lam x m - x m‖ ^ 2) / (1 - lam) := by rw [← hsc]
        _ = (L / 20) * ((1 - lam) * ‖auxZ lam x m - x m‖ ^ 2) := by
            field_simp [h1lam.ne']
        _ ≤ (L / 20) * (1 * ‖auxZ lam x m - x m‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1lam_le1 (sq_nonneg _))
              (by positivity)
        _ = (L / 20) * ‖auxZ lam x m - x m‖ ^ 2 := by ring

private lemma descent_fz_step_le {L fLow lam nu T : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hx : IsSGDMSeq f lam nu α x e) (hT0 : 0 < T)
    (hT : T ≤ (1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2)) {k : ℕ} (hk : 1 ≤ k)
    (hwin_lo : (99 / 100 : ℝ) * T ≤ timeScale α (windowIndex α T k) (windowIndex α T (k + 1)))
    (hwin_hi : timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ≤ T)
    (hstep_cond : (0 < lam → L * nu ^ 2 * α (windowIndex α T k) ≤ lam ^ 2 / 80) ∧
      (lam = 0 → L * nu ^ 2 * α (windowIndex α T k) ≤ 1 / 80))
    {s : ℝ} (hs : ‖∑ i ∈ Finset.Ico (windowIndex α T k) (windowIndex α T (k + 1)), α i • e i‖ ≤ s) :
    let m := windowIndex α T k
    let n := windowIndex α T (k + 1)
    f (auxZ lam x n) + (7 * T / (10 * (1 - lam))) * ‖gradient f (auxZ lam x m)‖ ^ 2 ≤
      f (auxZ lam x m) + (7 * L / 12) * windowDiam α T lam x k ^ 2 +
        (if lam = 0 ∧ nu = 0 then (0 : ℝ) else
          (L / 10) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2) +
        (5 / ((1 - lam) * T)) * s ^ 2 := by
  intro m n
  have hL : 0 < L := hf.pos
  have hlam0 : 0 ≤ lam := hlam.1
  have hlam1 : lam < 1 := hlam.2
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hm1 : 1 ≤ m := hk.trans (le_windowIndex α T k)
  have hmn : m < n := windowIndex_strictMono α T (Nat.lt_succ_self k)
  have hΔ_pos : 0 < timeScale α m n :=
    timeScale_pos_of_lt (fun i hi ↦ hα_pos i (hm1.trans hi)) hmn
  have hs_nn : 0 ≤ s := (norm_nonneg _).trans hs
  have hT_le_lam : T ≤ (1 - lam) / (50 * L * (1 + 2 * nu) ^ 2) := by
    refine hT.trans ?_
    have h1lam_le1 : 1 - lam ≤ 1 := by linarith only [hlam0]
    have hpow : (1 - lam) ^ 3 ≤ 1 - lam := by
      calc (1 - lam) ^ 3 = (1 - lam) * (1 - lam) ^ 2 := by ring
        _ ≤ (1 - lam) * 1 := mul_le_mul_of_nonneg_left
            (by nlinarith only [h1lam, h1lam_le1]) h1lam.le
        _ = 1 - lam := mul_one _
    exact div_le_div_of_nonneg_right hpow (by positivity)
  have hT_le_simple : T ≤ (1 - lam) / (50 * L) := by
    refine hT_le_lam.trans ?_
    have h1nu : 1 ≤ (1 + 2 * nu) ^ 2 := by nlinarith only [hnu]
    exact div_le_div_of_nonneg_left h1lam.le (by positivity) (by nlinarith only [hL, h1nu])
  have hsmooth :=
    hf.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq (auxZ lam x m) (auxZ lam x n)
  have hzn_zm_d : ‖auxZ lam x n - auxZ lam x m‖ ≤ windowDiam α T lam x k :=
    norm_auxZ_sub_windowIndex_le_windowDiam α T lam x
      ((mem_windowSet_iff α T k n).mpr ⟨hmn, le_rfl⟩)
  have hsmooth' : f (auxZ lam x n) ≤
      f (auxZ lam x m) + ⟪gradient f (auxZ lam x m), auxZ lam x n - auxZ lam x m⟫ +
        (L / 2) * windowDiam α T lam x k ^ 2 := by
    have hsq : ‖auxZ lam x n - auxZ lam x m‖ ^ 2 ≤ windowDiam α T lam x k ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hzn_zm_d 2
    linarith only [hsmooth, mul_le_mul_of_nonneg_left hsq (half_pos hL).le]
  have htel := hx.one_sub_smul_auxZ_sub hlam1.ne hm1 hmn.le
  have hg_split :
      (1 - lam) * ⟪gradient f (auxZ lam x m), auxZ lam x n - auxZ lam x m⟫ =
        timeScale α m n * (-⟪gradient f (auxZ lam x m), gradient f (x m)⟫) +
          (∑ i ∈ Finset.Ico m n, α i * ⟪gradient f (auxZ lam x m),
            gradient f (x m) - gradient f (sgdmTilde nu x i)⟫) +
          ⟪gradient f (auxZ lam x m), ∑ i ∈ Finset.Ico m n, α i • e i⟫ := by
    have h1 : (1 - lam) * ⟪gradient f (auxZ lam x m), auxZ lam x n - auxZ lam x m⟫ =
        ⟪gradient f (auxZ lam x m), (1 - lam) • (auxZ lam x n - auxZ lam x m)⟫ := by
      rw [inner_smul_right]
    have heq_vec : -∑ i ∈ Finset.Ico m n, α i • sgdmGrad f nu x i (e i) =
        ∑ i ∈ Finset.Ico m n, (-(α i • gradient f (x m)) +
          α i • (gradient f (x m) - gradient f (sgdmTilde nu x i)) + α i • e i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sgdmGrad_def]; module
    have hTerm1 :
        ∑ i ∈ Finset.Ico m n, ⟪gradient f (auxZ lam x m), -(α i • gradient f (x m))⟫ =
          timeScale α m n * (-⟪gradient f (auxZ lam x m), gradient f (x m)⟫) := by
      simp_rw [inner_neg_right, inner_smul_right, Finset.sum_neg_distrib, ← Finset.sum_mul,
        timeScale_def]
      ring
    have hTerm2 :
        ∑ i ∈ Finset.Ico m n,
            ⟪gradient f (auxZ lam x m),
              α i • (gradient f (x m) - gradient f (sgdmTilde nu x i))⟫ =
          ∑ i ∈ Finset.Ico m n, α i *
            ⟪gradient f (auxZ lam x m), gradient f (x m) - gradient f (sgdmTilde nu x i)⟫ := by
      simp_rw [inner_smul_right]
    rw [h1, htel, heq_vec, Finset.sum_add_distrib, Finset.sum_add_distrib, inner_add_right,
      inner_add_right, inner_sum, inner_sum, hTerm1, hTerm2]
  let errM : ℝ :=
    if lam = 0 ∧ nu = 0 then (0 : ℝ) else ‖auxZ lam x m - meritFirst lam x m‖ ^ 2
  have herrM_nn : 0 ≤ errM := by dsimp [errM]; split_ifs <;> positivity
  have hT1 := descent_inner_T1_le (lam := lam) (nu := nu) hf x m (eps₁ := 1 / 5) (by norm_num)
  have hT2 := descent_inner_T2_le (lam := lam) (T := T) hf hnu hα_pos x hk
    (eps₂ := 1 / 8) (by norm_num)
  have hT3 := descent_inner_T3_le (gradient f (auxZ lam x m))
    (∑ i ∈ Finset.Ico m n, α i • e i) hΔ_pos (eps₃ := 1 / 9) (by norm_num) hs
  have hcomb : (1 - lam) * ⟪gradient f (auxZ lam x m), auxZ lam x n - auxZ lam x m⟫ ≤
      (-(259 / 360 : ℝ) * timeScale α m n) * ‖gradient f (auxZ lam x m)‖ ^ 2 +
        (timeScale α m n * (L ^ 2 / (2 * (1 / 5 : ℝ)))) * errM +
        ((1 + 2 * nu) ^ 2 * L ^ 2 / (2 * (1 / 8 : ℝ))) * timeScale α m n *
          windowDiam α T lam x k ^ 2 +
        (L ^ 2 * nu ^ 2 / (2 * (1 / 8 : ℝ))) * α m * ‖x m - x (m - 1)‖ ^ 2 +
        s ^ 2 / (2 * (1 / 9 : ℝ) * timeScale α m n) := by
    have hT1' := mul_le_mul_of_nonneg_left hT1 hΔ_pos.le
    have halg_comb :
        timeScale α m n * (-(1 - (1 / 5 : ℝ) / 2) * ‖gradient f (auxZ lam x m)‖ ^ 2 +
            (L ^ 2 / (2 * (1 / 5 : ℝ))) * errM) +
          ((1 / 8 : ℝ) * timeScale α m n * ‖gradient f (auxZ lam x m)‖ ^ 2 +
            ((1 + 2 * nu) ^ 2 * L ^ 2 / (2 * (1 / 8 : ℝ))) * timeScale α m n *
              windowDiam α T lam x k ^ 2 +
            (L ^ 2 * nu ^ 2 / (2 * (1 / 8 : ℝ))) * α m * ‖x m - x (m - 1)‖ ^ 2) +
          (((1 / 9 : ℝ) * timeScale α m n / 2) * ‖gradient f (auxZ lam x m)‖ ^ 2 +
            s ^ 2 / (2 * (1 / 9 : ℝ) * timeScale α m n)) =
        (-(259 / 360 : ℝ) * timeScale α m n) * ‖gradient f (auxZ lam x m)‖ ^ 2 +
          (timeScale α m n * (L ^ 2 / (2 * (1 / 5 : ℝ)))) * errM +
          ((1 + 2 * nu) ^ 2 * L ^ 2 / (2 * (1 / 8 : ℝ))) * timeScale α m n *
            windowDiam α T lam x k ^ 2 +
          (L ^ 2 * nu ^ 2 / (2 * (1 / 8 : ℝ))) * α m * ‖x m - x (m - 1)‖ ^ 2 +
          s ^ 2 / (2 * (1 / 9 : ℝ) * timeScale α m n) := by
      ring
    dsimp only [errM] at hT1' halg_comb ⊢
    linarith only [hg_split, hT1', hT2, hT3, halg_comb]
  have hdiv := div_le_div_of_nonneg_right hcomb h1lam.le
  have hinner_div : ⟪gradient f (auxZ lam x m), auxZ lam x n - auxZ lam x m⟫ ≤
      (-(259 / 360 : ℝ) * timeScale α m n / (1 - lam)) * ‖gradient f (auxZ lam x m)‖ ^ 2 +
        (timeScale α m n * L ^ 2 / (2 * (1 / 5 : ℝ) * (1 - lam))) * errM +
        ((1 + 2 * nu) ^ 2 * L ^ 2 / (2 * (1 / 8 : ℝ) * (1 - lam))) * timeScale α m n *
          windowDiam α T lam x k ^ 2 +
        (L ^ 2 * nu ^ 2 / (2 * (1 / 8 : ℝ) * (1 - lam))) * α m * ‖x m - x (m - 1)‖ ^ 2 +
        s ^ 2 / (2 * (1 / 9 : ℝ) * (1 - lam) * timeScale α m n) := by
    have hlhs : (1 - lam) * ⟪gradient f (auxZ lam x m), auxZ lam x n - auxZ lam x m⟫ / (1 - lam) =
        ⟪gradient f (auxZ lam x m), auxZ lam x n - auxZ lam x m⟫ := by
      field_simp [h1lam.ne']
    have hrhs :
        ((-(259 / 360 : ℝ) * timeScale α m n) * ‖gradient f (auxZ lam x m)‖ ^ 2 +
          (timeScale α m n * (L ^ 2 / (2 * (1 / 5 : ℝ)))) * errM +
          ((1 + 2 * nu) ^ 2 * L ^ 2 / (2 * (1 / 8 : ℝ))) * timeScale α m n *
            windowDiam α T lam x k ^ 2 +
          (L ^ 2 * nu ^ 2 / (2 * (1 / 8 : ℝ))) * α m * ‖x m - x (m - 1)‖ ^ 2 +
          s ^ 2 / (2 * (1 / 9 : ℝ) * timeScale α m n)) / (1 - lam) =
        (-(259 / 360 : ℝ) * timeScale α m n / (1 - lam)) * ‖gradient f (auxZ lam x m)‖ ^ 2 +
          (timeScale α m n * L ^ 2 / (2 * (1 / 5 : ℝ) * (1 - lam))) * errM +
          ((1 + 2 * nu) ^ 2 * L ^ 2 / (2 * (1 / 8 : ℝ) * (1 - lam))) * timeScale α m n *
            windowDiam α T lam x k ^ 2 +
          (L ^ 2 * nu ^ 2 / (2 * (1 / 8 : ℝ) * (1 - lam))) * α m * ‖x m - x (m - 1)‖ ^ 2 +
          s ^ 2 / (2 * (1 / 9 : ℝ) * (1 - lam) * timeScale α m n) := by
      field_simp [h1lam.ne', hΔ_pos.ne']
    linarith only [hdiv, hlhs, hrhs]
  have hc_grad : 7 * T / (10 * (1 - lam)) ≤ (259 / 360 : ℝ) * timeScale α m n / (1 - lam) := by
    have hmul : (7 / 10 : ℝ) * T ≤ (259 / 360 : ℝ) * timeScale α m n := by
      have hm := mul_le_mul_of_nonneg_left hwin_lo (by norm_num : (0 : ℝ) ≤ 259 / 360)
      linarith only [hm, hT0]
    calc 7 * T / (10 * (1 - lam))
        = (7 * T / 10) / (1 - lam) := div_mul_eq_div_div (7 * T) 10 (1 - lam)
      _ = ((7 / 10 : ℝ) * T) / (1 - lam) := by ring
      _ ≤ (259 / 360 : ℝ) * timeScale α m n / (1 - lam) :=
          div_le_div_of_nonneg_right hmul h1lam.le
  have hc_errM : timeScale α m n * L ^ 2 / (2 * (1 / 5 : ℝ) * (1 - lam)) ≤ L / 20 := by
    calc timeScale α m n * L ^ 2 / (2 * (1 / 5 : ℝ) * (1 - lam))
        ≤ T * L ^ 2 / (2 * (1 / 5 : ℝ) * (1 - lam)) := by gcongr
      _ ≤ ((1 - lam) / (50 * L)) * L ^ 2 / (2 * (1 / 5 : ℝ) * (1 - lam)) := by gcongr
      _ = L / 20 := by field_simp [hL.ne', h1lam.ne']; ring
  have hc_nu := descent_nu_term_le hL hlam x m (α m) hstep_cond
  have hc_diam :
      ((1 + 2 * nu) ^ 2 * L ^ 2 / (2 * (1 / 8 : ℝ) * (1 - lam))) * timeScale α m n ≤
        (2 * L / 25 : ℝ) := by
    calc ((1 + 2 * nu) ^ 2 * L ^ 2 / (2 * (1 / 8 : ℝ) * (1 - lam))) * timeScale α m n
        ≤ ((1 + 2 * nu) ^ 2 * L ^ 2 / (2 * (1 / 8 : ℝ) * (1 - lam))) * T := by gcongr
      _ ≤ ((1 + 2 * nu) ^ 2 * L ^ 2 / (2 * (1 / 8 : ℝ) * (1 - lam))) *
            ((1 - lam) / (50 * L * (1 + 2 * nu) ^ 2)) := by gcongr
      _ = 2 * L / 25 := by
          field_simp [hL.ne', h1lam.ne', (show (0 : ℝ) < 1 + 2 * nu by linarith only [hnu]).ne']
          ring
  have hc_s : s ^ 2 / (2 * (1 / 9 : ℝ) * (1 - lam) * timeScale α m n) ≤
      (5 / ((1 - lam) * T)) * s ^ 2 := by
    have hden : (11 / 50 : ℝ) * ((1 - lam) * T) ≤
        2 * (1 / 9 : ℝ) * (1 - lam) * timeScale α m n := by
      have hmul := mul_le_mul_of_nonneg_left hwin_lo
        (by positivity : 0 ≤ 2 * (1 / 9 : ℝ) * (1 - lam))
      nlinarith only [hmul]
    calc s ^ 2 / (2 * (1 / 9 : ℝ) * (1 - lam) * timeScale α m n)
        ≤ s ^ 2 / ((11 / 50 : ℝ) * ((1 - lam) * T)) :=
          div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) hden
      _ = ((50 / 11 : ℝ) / ((1 - lam) * T)) * s ^ 2 := by
          field_simp [h1lam.ne', hT0.ne']
      _ ≤ (5 / ((1 - lam) * T)) * s ^ 2 :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (sq_nonneg s)
  have h1 : ((259 / 360 : ℝ) * timeScale α m n / (1 - lam)) * ‖gradient f (auxZ lam x m)‖ ^ 2 ≥
      (7 * T / (10 * (1 - lam))) * ‖gradient f (auxZ lam x m)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hc_grad (sq_nonneg _)
  have h1_eq : (-(259 / 360 : ℝ) * timeScale α m n / (1 - lam)) * ‖gradient f (auxZ lam x m)‖ ^ 2 =
      -(((259 / 360 : ℝ) * timeScale α m n / (1 - lam)) * ‖gradient f (auxZ lam x m)‖ ^ 2) := by
    ring
  have h2 : (timeScale α m n * L ^ 2 / (2 * (1 / 5 : ℝ) * (1 - lam))) * errM ≤ (L / 20) * errM :=
    mul_le_mul_of_nonneg_right hc_errM herrM_nn
  have h3 :
      ((1 + 2 * nu) ^ 2 * L ^ 2 / (2 * (1 / 8 : ℝ) * (1 - lam))) * timeScale α m n *
          windowDiam α T lam x k ^ 2 ≤
        (2 * L / 25) * windowDiam α T lam x k ^ 2 :=
    mul_le_mul_of_nonneg_right hc_diam (sq_nonneg _)
  have hdiam_eq : (L / 2) * windowDiam α T lam x k ^ 2 +
        (2 * L / 25) * windowDiam α T lam x k ^ 2 =
      (L / 2 + 2 * L / 25) * windowDiam α T lam x k ^ 2 := by ring
  have h4 : (L / 2 + 2 * L / 25) * windowDiam α T lam x k ^ 2 ≤
      (7 * L / 12) * windowDiam α T lam x k ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hL]) (sq_nonneg _)
  dsimp only [errM] at h2
  have h5 : (L / 20) * (if lam = 0 ∧ nu = 0 then (0 : ℝ) else
        ‖auxZ lam x m - meritFirst lam x m‖ ^ 2) +
      (L / 20) * (if lam = 0 ∧ nu = 0 then (0 : ℝ) else
        ‖auxZ lam x m - meritFirst lam x m‖ ^ 2) =
      (if lam = 0 ∧ nu = 0 then (0 : ℝ) else
        (L / 10) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2) := by
    split_ifs <;> ring
  linarith only [hsmooth', hinner_div, hc_nu, hc_s, h1, h1_eq, h2, h3, hdiam_eq, h4, h5]

private lemma approx_descent_step_unified {L fLow lam nu T : ℝ} {f : E → ℝ} {α : ℕ → ℝ}
    {x e : ℕ → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_anti : AntitoneOn α (Set.Ici 1))
    (hx : IsSGDMSeq f lam nu α x e) (hT0 : 0 < T)
    (hT : T ≤ (1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2)) {k : ℕ} (hk : 1 ≤ k)
    (hwin_lo : (99 / 100 : ℝ) * T ≤ timeScale α (windowIndex α T k) (windowIndex α T (k + 1)))
    (hwin_hi : timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ≤ T)
    (hstep_nu2 : (0 < lam → L * nu ^ 2 * α (windowIndex α T k) ≤ lam ^ 2 / 80) ∧
      (lam = 0 → L * nu ^ 2 * α (windowIndex α T k) ≤ 1 / 80))
    (hstep_iota : (0 < lam → L * nu * α (windowIndex α T k) ≤ lam * iterateBoundIota lam nu) ∧
      (lam = 0 → L * nu * α (windowIndex α T k) ≤ 1 / 100))
    {s : ℝ} (hs : ∀ ℓ ∈ windowSet α T k, ‖∑ i ∈ Finset.Ico (windowIndex α T k) ℓ, α i • e i‖ ≤ s) :
    let m := windowIndex α T k
    let n := windowIndex α T (k + 1)
    merit f L lam (meritFirst lam x n) (auxZ lam x n) +
        (L / 12) * windowDiam α T lam x k ^ 2 +
        (T / (100 * (1 - lam))) * ‖meritGrad f L lam (meritFirst lam x m) (auxZ lam x m)‖ ^ 2 ≤
      merit f L lam (meritFirst lam x m) (auxZ lam x m) + (8 / ((1 - lam) * T)) * s ^ 2 := by
  intro m n
  have hL : 0 < L := hf.pos
  have hlam0 : 0 ≤ lam := hlam.1
  have hlam1 : lam < 1 := hlam.2
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hmn : m < n := windowIndex_strictMono α T (Nat.lt_succ_self k)
  have hs_n : ‖∑ i ∈ Finset.Ico m n, α i • e i‖ ≤ s :=
    hs n ((mem_windowSet_iff α T k n).mpr ⟨hmn, le_rfl⟩)
  have hfz := descent_fz_step_le hf hlam hnu hα_pos hx hT0 hT hk hwin_lo hwin_hi hstep_nu2 hs_n
  have hT_iter : T ≤ (1 - lam) ^ 2 / (20 * L * (1 + 2 * nu)) :=
    descentWindow_le_iterateWindow hL hlam hnu hT
  obtain ⟨hd_sq, hdiff_sq⟩ :=
    iterate_bound_unified hf hlam hnu hα_pos hα_anti hx hT0 hT_iter hk hwin_hi hstep_iota hs
  change windowDiam α T lam x k ^ 2 ≤
      (3 / 2 : ℝ) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
        (15 / (1 - lam) ^ 2) * (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + s ^ 2) at hd_sq
  change ‖auxZ lam x n - meritFirst lam x n‖ ^ 2 ≤
      ((1 + lam) / 2) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
        (8 / (1 - lam) ^ 3) * (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + 4 * s ^ 2) at hdiff_sq
  have herr_le : (if lam = 0 ∧ nu = 0 then (0 : ℝ) else
        (L / 10) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2) ≤
      (L / 10) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 := by
    split_ifs
    · positivity
    · exact le_rfl
  have hfz' : f (auxZ lam x n) + (7 * T / (10 * (1 - lam))) * ‖gradient f (auxZ lam x m)‖ ^ 2 ≤
      f (auxZ lam x m) + (7 * L / 12) * windowDiam α T lam x k ^ 2 +
        (L / 10) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 + (5 / ((1 - lam) * T)) * s ^ 2 :=
    hfz.trans (by linarith only [herr_le])
  have hmerit_n : merit f L lam (meritFirst lam x n) (auxZ lam x n) =
      f (auxZ lam x n) + (3 * L / (1 - lam)) * ‖auxZ lam x n - meritFirst lam x n‖ ^ 2 := by
    rw [merit_def, meritZeta_def]
  have hmerit_m : merit f L lam (meritFirst lam x m) (auxZ lam x m) =
      f (auxZ lam x m) + (3 * L / (1 - lam)) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 := by
    rw [merit_def, meritZeta_def]
  have hadd_step :
      merit f L lam (meritFirst lam x n) (auxZ lam x n) +
          (L / 12) * windowDiam α T lam x k ^ 2 +
          (7 * T / (10 * (1 - lam))) * ‖gradient f (auxZ lam x m)‖ ^ 2 ≤
        f (auxZ lam x m) + (2 * L / 3) * windowDiam α T lam x k ^ 2 +
          (L / 10) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
          (3 * L / (1 - lam)) * ‖auxZ lam x n - meritFirst lam x n‖ ^ 2 +
          (5 / ((1 - lam) * T)) * s ^ 2 := by
    rw [hmerit_n]; linarith only [hfz']
  have hd_mul : (2 * L / 3) * windowDiam α T lam x k ^ 2 ≤
      L * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
        (10 * L / (1 - lam) ^ 2) * (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + s ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hd_sq (by positivity : 0 ≤ 2 * L / 3)
    have heq_hd : (2 * L / 3) * ((3 / 2 : ℝ) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
          (15 / (1 - lam) ^ 2) * (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + s ^ 2)) =
        L * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
          (10 * L / (1 - lam) ^ 2) * (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + s ^ 2) := by
      field_simp [h1lam.ne']; ring
    linarith only [hm, heq_hd]
  have hdiff_mul : (3 * L / (1 - lam)) * ‖auxZ lam x n - meritFirst lam x n‖ ^ 2 ≤
      (3 * L * (1 + lam) / (2 * (1 - lam))) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
        (24 * L / (1 - lam) ^ 4) * (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + 4 * s ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hdiff_sq (by positivity : 0 ≤ 3 * L / (1 - lam))
    have hcoeff1 : (3 * L / (1 - lam)) * ((1 + lam) / 2) = 3 * L * (1 + lam) / (2 * (1 - lam)) := by
      field_simp [h1lam.ne']
    have hcoeff2 : (3 * L / (1 - lam)) * (8 / (1 - lam) ^ 3) = 24 * L / (1 - lam) ^ 4 := by
      field_simp [h1lam.ne']; ring
    rw [mul_add, ← mul_assoc, hcoeff1, ← mul_assoc, hcoeff2] at hm
    exact hm
  have hc_diff : L / 10 + L + 3 * L * (1 + lam) / (2 * (1 - lam)) =
      L * (3 / (1 - lam) - 2 / 5) := by
    field_simp [h1lam.ne']; ring
  have hT_le_cub : T ≤ (1 - lam) ^ 3 / (50 * L) := by
    refine hT.trans ?_
    have h1nu : 1 ≤ (1 + 2 * nu) ^ 2 := by nlinarith only [hnu]
    exact div_le_div_of_nonneg_left (pow_nonneg h1lam.le 3) (by positivity)
      (by nlinarith only [hL, h1nu])
  have hLT3 : L * T / (1 - lam) ^ 3 ≤ 1 / 50 := by
    have h1 := mul_le_mul_of_nonneg_left hT_le_cub hL.le
    rw [show L * ((1 - lam) ^ 3 / (50 * L)) = (1 - lam) ^ 3 / 50 by field_simp [hL.ne']] at h1
    exact (div_le_div_of_nonneg_right h1 (pow_pos h1lam 3).le).trans_eq (by
      field_simp [(pow_pos h1lam 3).ne'])
  have h1lam_pow : (1 - lam) ^ 2 ≤ 1 := by
    have h1lam_le : 1 - lam ≤ 1 := by linarith only [hlam0]
    nlinarith only [hlam0, h1lam, h1lam_le]
  have hgrad_coeff : (10 * L / (1 - lam) ^ 2) * T ^ 2 + (24 * L / (1 - lam) ^ 4) * T ^ 2 ≤
      (17 * T / (25 * (1 - lam))) := by
    have hpow : 10 * L * T / (1 - lam) ≤ 10 * L * T / (1 - lam) ^ 3 := by
      have heq : 10 * L * T / (1 - lam) = (10 * L * T * (1 - lam) ^ 2) / (1 - lam) ^ 3 := by
        field_simp [h1lam.ne']
      rw [heq]
      refine div_le_div_of_nonneg_right ?_ (pow_pos h1lam 3).le
      exact (mul_le_mul_of_nonneg_left h1lam_pow (by positivity : 0 ≤ 10 * L * T)).trans_eq
        (mul_one _)
    have hnum : (10 * L * T / (1 - lam) + 24 * L * T / (1 - lam) ^ 3) ≤ 17 / 25 := by
      calc 10 * L * T / (1 - lam) + 24 * L * T / (1 - lam) ^ 3
          ≤ 10 * L * T / (1 - lam) ^ 3 + 24 * L * T / (1 - lam) ^ 3 := add_le_add hpow le_rfl
        _ = 34 * (L * T / (1 - lam) ^ 3) := by ring
        _ ≤ 34 * (1 / 50 : ℝ) := mul_le_mul_of_nonneg_left hLT3 (by norm_num)
        _ = 17 / 25 := by norm_num
    have heq1 : (10 * L / (1 - lam) ^ 2) * T ^ 2 + (24 * L / (1 - lam) ^ 4) * T ^ 2 =
        (T / (1 - lam)) * (10 * L * T / (1 - lam) + 24 * L * T / (1 - lam) ^ 3) := by
      field_simp [h1lam.ne']
    rw [heq1]
    calc (T / (1 - lam)) * (10 * L * T / (1 - lam) + 24 * L * T / (1 - lam) ^ 3)
        ≤ (T / (1 - lam)) * (17 / 25 : ℝ) := mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 17 * T / (25 * (1 - lam)) := by field_simp [h1lam.ne']
  have hs_coeff : 5 / ((1 - lam) * T) + 10 * L / (1 - lam) ^ 2 + 96 * L / (1 - lam) ^ 4 ≤
      8 / ((1 - lam) * T) := by
    have hpow : 10 * L / (1 - lam) ≤ 10 * L / (1 - lam) ^ 3 := by
      have heq : 10 * L / (1 - lam) = (10 * L * (1 - lam) ^ 2) / (1 - lam) ^ 3 := by
        field_simp [h1lam.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h1lam_pow (by positivity : 0 ≤ 10 * L)).trans_eq (mul_one _))
        (pow_pos h1lam 3).le
    have h106 : 10 * L / (1 - lam) + 96 * L / (1 - lam) ^ 3 ≤ 3 / T := by
      calc 10 * L / (1 - lam) + 96 * L / (1 - lam) ^ 3
          ≤ 10 * L / (1 - lam) ^ 3 + 96 * L / (1 - lam) ^ 3 := add_le_add hpow le_rfl
        _ = (106 * (L * T / (1 - lam) ^ 3)) / T := by field_simp [hT0.ne']; ring
        _ ≤ (106 * (1 / 50 : ℝ)) / T :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLT3 (by norm_num)) hT0.le
        _ ≤ 3 / T := div_le_div_of_nonneg_right (by norm_num) hT0.le
    have hdiv1 := div_le_div_of_nonneg_right h106 h1lam.le
    have heq2 : (10 * L / (1 - lam) + 96 * L / (1 - lam) ^ 3) / (1 - lam) =
        10 * L / (1 - lam) ^ 2 + 96 * L / (1 - lam) ^ 4 := by
      field_simp [h1lam.ne']
    have heq3 : (3 / T) / (1 - lam) = 3 / ((1 - lam) * T) := by field_simp [h1lam.ne', hT0.ne']
    have heq4 : 5 / ((1 - lam) * T) + 3 / ((1 - lam) * T) = 8 / ((1 - lam) * T) := by ring
    rw [heq2, heq3] at hdiv1
    linarith only [hdiv1, heq4]
  have hgrad_m := norm_meritGrad_sq_le f L lam (meritFirst lam x m) (auxZ lam x m)
  have hzeta_sq : (6 * T * meritZeta L lam ^ 2) / (50 * (1 - lam)) ≤ 2 * L / 5 := by
    rw [meritZeta_def]
    have heq : 6 * T * (3 * L / (1 - lam)) ^ 2 / (50 * (1 - lam)) =
        (27 / 25 : ℝ) * L * (L * T / (1 - lam) ^ 3) := by
      field_simp [h1lam.ne']; ring
    rw [heq]
    calc (27 / 25 : ℝ) * L * (L * T / (1 - lam) ^ 3)
        ≤ (27 / 25 : ℝ) * L * (1 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_left hLT3 (by positivity)
      _ ≤ 2 * L / 5 := by linarith only [hL]
  have h1 :
      merit f L lam (meritFirst lam x n) (auxZ lam x n) +
          (L / 12) * windowDiam α T lam x k ^ 2 +
          (7 * T / (10 * (1 - lam))) * ‖gradient f (auxZ lam x m)‖ ^ 2 ≤
        f (auxZ lam x m) +
          L * (3 / (1 - lam) - 2 / 5) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
          (17 * T / (25 * (1 - lam))) * ‖gradient f (auxZ lam x m)‖ ^ 2 +
          (8 / ((1 - lam) * T)) * s ^ 2 := by
    have hgrad_term := mul_le_mul_of_nonneg_right hgrad_coeff
      (sq_nonneg ‖gradient f (auxZ lam x m)‖)
    have hs_term := mul_le_mul_of_nonneg_right hs_coeff (sq_nonneg s)
    have hdist_d :
        (L / 10) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
          L * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
          (3 * L * (1 + lam) / (2 * (1 - lam))) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 =
        L * (3 / (1 - lam) - 2 / 5) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 := by
      rw [← hc_diff]; ring
    have hdist_g :
        (10 * L / (1 - lam) ^ 2) * (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + s ^ 2) +
          (24 * L / (1 - lam) ^ 4) * (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + 4 * s ^ 2) +
          (5 / ((1 - lam) * T)) * s ^ 2 =
        ((10 * L / (1 - lam) ^ 2) * T ^ 2 + (24 * L / (1 - lam) ^ 4) * T ^ 2) *
            ‖gradient f (auxZ lam x m)‖ ^ 2 +
          (5 / ((1 - lam) * T) + 10 * L / (1 - lam) ^ 2 + 96 * L / (1 - lam) ^ 4) * s ^ 2 := by
      ring
    linarith only [hadd_step, hd_mul, hdiff_mul, hdist_d, hdist_g, hgrad_term, hs_term]
  have hgrad_rearr : 7 * T / (10 * (1 - lam)) - 17 * T / (25 * (1 - lam)) =
      T / (50 * (1 - lam)) := by
    field_simp [h1lam.ne']; ring
  have h2 :
      (T / (100 * (1 - lam))) * ‖meritGrad f L lam (meritFirst lam x m) (auxZ lam x m)‖ ^ 2 ≤
        (T / (50 * (1 - lam))) * ‖gradient f (auxZ lam x m)‖ ^ 2 +
          (6 * T * meritZeta L lam ^ 2 / (50 * (1 - lam))) *
            ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hgrad_m (by positivity : 0 ≤ T / (100 * (1 - lam)))
    have heq_m : (T / (100 * (1 - lam))) *
          (12 * meritZeta L lam ^ 2 * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
            2 * ‖gradient f (auxZ lam x m)‖ ^ 2) =
        (T / (50 * (1 - lam))) * ‖gradient f (auxZ lam x m)‖ ^ 2 +
          (6 * T * meritZeta L lam ^ 2 / (50 * (1 - lam))) *
            ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 := by
      field_simp [h1lam.ne']; ring
    linarith only [hm, heq_m]
  have h3 : (6 * T * meritZeta L lam ^ 2 / (50 * (1 - lam))) *
        ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 ≤
      (2 * L / 5) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hzeta_sq (sq_nonneg _)
  have hdiff_d :
      L * (3 / (1 - lam) - 2 / 5) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
        (2 * L / 5) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 =
      (3 * L / (1 - lam)) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 := by
    ring
  have hgrad_diff :
      (7 * T / (10 * (1 - lam))) * ‖gradient f (auxZ lam x m)‖ ^ 2 -
        (17 * T / (25 * (1 - lam))) * ‖gradient f (auxZ lam x m)‖ ^ 2 =
      (T / (50 * (1 - lam))) * ‖gradient f (auxZ lam x m)‖ ^ 2 := by
    rw [← sub_mul, hgrad_rearr]
  rw [hmerit_m]
  linarith only [h1, h2, h3, hdiff_d, hgrad_diff]

private lemma windowDiam_zero_zero_sq_le {L fLow T : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hf : IsSmoothLowerBounded L fLow f)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hx : IsSGDMSeq f 0 0 α x e)
    (hT : T ≤ 1 / (50 * L)) {k : ℕ} (hk : 1 ≤ k)
    (hwin_hi : timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ≤ T)
    {s : ℝ} (hs : ∀ ℓ ∈ windowSet α T k, ‖∑ i ∈ Finset.Ico (windowIndex α T k) ℓ, α i • e i‖ ≤ s) :
    let m := windowIndex α T k
    windowDiam α T 0 x k ^ 2 ≤ 15 * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + s ^ 2) := by
  intro m
  let n := windowIndex α T (k + 1)
  have hL : 0 < L := hf.pos
  have hm1 : 1 ≤ m := hk.trans (le_windowIndex α T k)
  have hmn : m < n := windowIndex_strictMono α T (Nat.lt_succ_self k)
  let W : ℝ := blockMaxNorm x m n
  have hW_nn : 0 ≤ W := blockMaxNorm_nonneg x m n
  have hdiam_eq : windowDiam α T 0 x k = W := by
    rw [windowDiam_def]
    have haux_eq : blockMaxNorm (auxZ 0 x) m n = blockMaxNorm x m n := by
      congr 1; ext j; exact auxZ_zero x j
    rw [haux_eq, max_self]
  have hpt : ∀ ℓ ∈ Finset.Ioc m n, ‖x ℓ - x m‖ ≤ T * ‖gradient f (x m)‖ + s + (L * T) * W := by
    intro ℓ hℓ
    have hℓ_mem := Finset.mem_Ioc.mp hℓ
    have htel := hx.one_sub_smul_auxZ_sub (zero_ne_one' ℝ) hm1 hℓ_mem.1.le
    simp only [sub_zero, one_smul, auxZ_zero] at htel
    have hvec : x ℓ - x m =
        -(∑ i ∈ Finset.Ico m ℓ, α i • gradient f (x m) +
          ∑ i ∈ Finset.Ico m ℓ, α i • (gradient f (x i) - gradient f (x m)) -
          ∑ i ∈ Finset.Ico m ℓ, α i • e i) := by
      rw [htel, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sgdmGrad_def, sgdmTilde_zero]
      module
    have hts : timeScale α m ℓ ≤ T :=
      (timeScale_mono_right (fun i hi ↦ (hα_pos i (hm1.trans hi)).le) hℓ_mem.2).trans hwin_hi
    have hts_nn : 0 ≤ timeScale α m ℓ :=
      timeScale_nonneg (fun i hi ↦ (hα_pos i (hm1.trans hi)).le) ℓ
    have hsum1 : ‖∑ i ∈ Finset.Ico m ℓ, α i • gradient f (x m)‖ ≤ T * ‖gradient f (x m)‖ := by
      rw [← Finset.sum_smul, norm_smul, ← timeScale_def, Real.norm_of_nonneg hts_nn]
      exact mul_le_mul_of_nonneg_right hts (norm_nonneg _)
    have hsum2 : ‖∑ i ∈ Finset.Ico m ℓ, α i • (gradient f (x i) - gradient f (x m))‖ ≤
        (L * T) * W := by
      calc ‖∑ i ∈ Finset.Ico m ℓ, α i • (gradient f (x i) - gradient f (x m))‖
          ≤ ∑ i ∈ Finset.Ico m ℓ, ‖α i • (gradient f (x i) - gradient f (x m))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.Ico m ℓ, α i * (L * W) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have him := (Finset.mem_Ico.mp hi).1
            have hi1 : 1 ≤ i := hm1.trans him
            rw [norm_smul, Real.norm_of_nonneg (hα_pos i hi1).le]
            refine mul_le_mul_of_nonneg_left ?_ (hα_pos i hi1).le
            refine (hf.hasLipschitzGrad.2.2 (x i) (x m)).trans
              (mul_le_mul_of_nonneg_left ?_ hL.le)
            rcases eq_or_lt_of_le him with rfl | hmi
            · simpa using hW_nn
            · exact norm_sub_le_blockMaxNorm x
                (Finset.mem_Ioc.mpr ⟨hmi, (Finset.mem_Ico.mp hi).2.le.trans hℓ_mem.2⟩)
        _ = timeScale α m ℓ * (L * W) := by rw [← Finset.sum_mul, timeScale_def]
        _ ≤ T * (L * W) := mul_le_mul_of_nonneg_right hts (mul_nonneg hL.le hW_nn)
        _ = (L * T) * W := by ring
    have hsum3 : ‖∑ i ∈ Finset.Ico m ℓ, α i • e i‖ ≤ s :=
      hs ℓ ((mem_windowSet_iff α T k ℓ).mpr hℓ_mem)
    rw [hvec, norm_neg]
    calc ‖∑ i ∈ Finset.Ico m ℓ, α i • gradient f (x m) +
            ∑ i ∈ Finset.Ico m ℓ, α i • (gradient f (x i) - gradient f (x m)) -
            ∑ i ∈ Finset.Ico m ℓ, α i • e i‖
        ≤ ‖∑ i ∈ Finset.Ico m ℓ, α i • gradient f (x m) +
            ∑ i ∈ Finset.Ico m ℓ, α i • (gradient f (x i) - gradient f (x m))‖ +
          ‖∑ i ∈ Finset.Ico m ℓ, α i • e i‖ := norm_sub_le _ _
      _ ≤ ‖∑ i ∈ Finset.Ico m ℓ, α i • gradient f (x m)‖ +
            ‖∑ i ∈ Finset.Ico m ℓ, α i • (gradient f (x i) - gradient f (x m))‖ +
          ‖∑ i ∈ Finset.Ico m ℓ, α i • e i‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ T * ‖gradient f (x m)‖ + (L * T) * W + s := add_le_add (add_le_add hsum1 hsum2) hsum3
      _ = T * ‖gradient f (x m)‖ + s + (L * T) * W := by ring
  have hW_le : W ≤ (20 / 19 : ℝ) * (T * ‖gradient f (x m)‖ + s) := by
    have h1 := blockMaxNorm_le x hmn hpt
    have hLT : L * T ≤ 1 / 20 := by
      calc L * T ≤ L * (1 / (50 * L)) := mul_le_mul_of_nonneg_left hT hL.le
        _ = 1 / 50 := by field_simp [hL.ne']
        _ ≤ 1 / 20 := by norm_num
    have hLTW : (L * T) * W ≤ (1 / 20 : ℝ) * W := mul_le_mul_of_nonneg_right hLT hW_nn
    linarith only [h1, hLTW]
  have hs_nn : 0 ≤ s :=
    (norm_nonneg _).trans (hs n ((mem_windowSet_iff α T k n).mpr ⟨hmn, le_rfl⟩))
  have h2 : (T * ‖gradient f (x m)‖ + s) ^ 2 ≤ 2 * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + s ^ 2) := by
    nlinarith only [sq_nonneg (T * ‖gradient f (x m)‖ - s)]
  have hc : (400 / 361 : ℝ) * 2 ≤ 15 := by norm_num
  rw [hdiam_eq]
  calc W ^ 2 ≤ ((20 / 19 : ℝ) * (T * ‖gradient f (x m)‖ + s)) ^ 2 :=
        pow_le_pow_left₀ hW_nn hW_le 2
    _ = (400 / 361 : ℝ) * (T * ‖gradient f (x m)‖ + s) ^ 2 := by ring
    _ ≤ (400 / 361 : ℝ) * (2 * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + s ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((400 / 361 : ℝ) * 2) * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + s ^ 2) := by ring
    _ ≤ 15 * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + s ^ 2) :=
        mul_le_mul_of_nonneg_right hc (by positivity)

private lemma approx_descent_step_zero_zero {L fLow T : ℝ} {f : E → ℝ} {α : ℕ → ℝ}
    {x e : ℕ → E}
    (hf : IsSmoothLowerBounded L fLow f)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hx : IsSGDMSeq f 0 0 α x e) (hT0 : 0 < T)
    (hT : T ≤ 1 / (50 * L)) {k : ℕ} (hk : 1 ≤ k)
    (hwin_lo : (99 / 100 : ℝ) * T ≤ timeScale α (windowIndex α T k) (windowIndex α T (k + 1)))
    (hwin_hi : timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ≤ T)
    {s : ℝ} (hs : ∀ ℓ ∈ windowSet α T k, ‖∑ i ∈ Finset.Ico (windowIndex α T k) ℓ, α i • e i‖ ≤ s) :
    let m := windowIndex α T k
    let n := windowIndex α T (k + 1)
    merit f L 0 (x n) (auxZ 0 x n) + (L / 12) * windowDiam α T 0 x k ^ 2 +
        (T / (100 * (1 - (0 : ℝ)))) * ‖meritGrad f L 0 (x m) (auxZ 0 x m)‖ ^ 2 ≤
      merit f L 0 (x m) (auxZ 0 x m) + (8 / ((1 - (0 : ℝ)) * T)) * s ^ 2 := by
  intro m n
  have hL : 0 < L := hf.pos
  have hmn : m < n := windowIndex_strictMono α T (Nat.lt_succ_self k)
  have hs_n : ‖∑ i ∈ Finset.Ico m n, α i • e i‖ ≤ s :=
    hs n ((mem_windowSet_iff α T k n).mpr ⟨hmn, le_rfl⟩)
  have hT_fz : T ≤ (1 - (0 : ℝ)) ^ 3 / (50 * L * (1 + 2 * (0 : ℝ)) ^ 2) := by
    simpa using hT
  have hfz := descent_fz_step_le hf ⟨le_rfl, zero_lt_one⟩ le_rfl hα_pos hx hT0 hT_fz hk
    hwin_lo hwin_hi ⟨fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ by norm_num⟩ hs_n
  simp only [sub_zero, one_mul, auxZ_zero, and_self, ↓reduceIte] at hfz
  have hd_sq := windowDiam_zero_zero_sq_le hf hα_pos hx hT hk hwin_hi hs
  change windowDiam α T 0 x k ^ 2 ≤ 15 * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + s ^ 2) at hd_sq
  have hLT : L * T ≤ 1 / 50 := by
    calc L * T ≤ L * (1 / (50 * L)) := mul_le_mul_of_nonneg_left hT hL.le
      _ = 1 / 50 := by field_simp [hL.ne']
  have hd_mul : (2 * L / 3) * windowDiam α T 0 x k ^ 2 ≤
      (T / 5) * ‖gradient f (x m)‖ ^ 2 + (1 / (5 * T)) * s ^ 2 := by
    have h1 : (2 * L / 3) * windowDiam α T 0 x k ^ 2 ≤
        10 * (L * T) * T * ‖gradient f (x m)‖ ^ 2 + (10 * (L * T) / T) * s ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hd_sq (by positivity : 0 ≤ 2 * L / 3)
      have heq : (2 * L / 3) * (15 * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + s ^ 2)) =
          10 * (L * T) * T * ‖gradient f (x m)‖ ^ 2 + (10 * (L * T) / T) * s ^ 2 := by
        field_simp [hT0.ne']; ring
      linarith only [hm, heq]
    have h2 : 10 * (L * T) * T ≤ T / 5 := by nlinarith only [hLT, hT0]
    have h3 : 10 * (L * T) / T ≤ 1 / (5 * T) := by
      calc 10 * (L * T) / T ≤ 10 * (1 / 50 : ℝ) / T :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLT (by norm_num)) hT0.le
        _ = 1 / (5 * T) := by ring
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
      (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)))
  have hmg : ‖meritGrad f L 0 (x m) (x m)‖ ^ 2 = ‖gradient f (x m)‖ ^ 2 := by
    rw [norm_meritGrad_sq]
    simp
  simp only [auxZ_zero, merit_diag, sub_zero, one_mul, mul_one, hmg]
  have hs_le : 5 / T + 1 / (5 * T) ≤ 8 / T := by
    have h51 : (5 + 1 / 5 : ℝ) ≤ 8 := by norm_num
    calc 5 / T + 1 / (5 * T) = (5 + 1 / 5 : ℝ) / T := by ring
      _ ≤ 8 / T := div_le_div_of_nonneg_right h51 hT0.le
  have hs_term := mul_le_mul_of_nonneg_right hs_le (sq_nonneg s)
  have hgrad_term : (T / 100) * ‖gradient f (x m)‖ ^ 2 ≤
      (7 * T / 10 - T / 5) * ‖gradient f (x m)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hT0]) (sq_nonneg _)
  have hsplit : (7 * T / 10) * ‖gradient f (x m)‖ ^ 2 - (T / 5) * ‖gradient f (x m)‖ ^ 2 =
      (7 * T / 10 - T / 5) * ‖gradient f (x m)‖ ^ 2 := by ring
  have hsplit_s : (5 / T) * s ^ 2 + (1 / (5 * T)) * s ^ 2 = (5 / T + 1 / (5 * T)) * s ^ 2 := by
    ring
  have hsplit_d : (7 * L / 12) * windowDiam α T 0 x k ^ 2 + (L / 12) * windowDiam α T 0 x k ^ 2 =
      (2 * L / 3) * windowDiam α T 0 x k ^ 2 := by ring
  linarith only [hfz, hd_mul, hs_term, hgrad_term, hsplit, hsplit_s, hsplit_d]

end DescentHelpers

section ApproximateDescentTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Unified pathwise approximate descent (`lem:approx-desent`) valid for all `λ ∈ [0, 1)` and
`ν ≥ 0` via the lagged merit anchor `meritFirst lam x`, holding for every `ω` and `k ≥ K_T`. -/
theorem approx_descent_unified {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {L fLow lam nu T σ : ℝ} {f : E → ℝ}
    {α β : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hαβ : IsAdmissibleStepSize α β) (hx : IsSGDMProcess ℱ f lam nu α x e)
    (_he : IsSGDMNoise e ℱ P σ) (hT0 : 0 < T)
    (hT : T ≤ (1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2)) :
    ∃ K_T ≥ 1, ∀ (ω : Ω) (k : ℕ), K_T ≤ k →
      merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T (k + 1)))
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1))) +
        (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 +
        (T / (100 * (1 - lam))) *
          ‖meritGrad f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
            (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 ≤
      merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) +
        (8 / ((1 - lam) * T)) * aggError α T e k ω ^ 2 := by
  obtain ⟨K_win, hK_win1, hK_win⟩ := timeScale_windowIndex_mem_Icc
    (fun j hj ↦ hαβ.pos hj) hαβ.tendsto_zero hαβ.not_summable hT0
    (δ := 99 / 100) ⟨by norm_num, by norm_num⟩
  have hα_lim := hαβ.tendsto_zero
  have hL : 0 < L := hf.pos
  have hstep_nu2_ev : ∃ K_1 ≥ 1, ∀ k ≥ K_1,
      (0 < lam → L * nu ^ 2 * α (windowIndex α T k) ≤ lam ^ 2 / 80) ∧
      (lam = 0 → L * nu ^ 2 * α (windowIndex α T k) ≤ 1 / 80) := by
    by_cases hnu0 : nu = 0
    · refine ⟨1, le_rfl, fun k _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
      · rw [hnu0, zero_pow two_ne_zero, mul_zero, zero_mul]; positivity
      · rw [hnu0, zero_pow two_ne_zero, mul_zero, zero_mul]; norm_num
    · have hnu_pos : 0 < nu := lt_of_le_of_ne hnu (Ne.symm hnu0)
      by_cases hlam0 : lam = 0
      · have hlim : Tendsto (fun j ↦ L * nu ^ 2 * α j) atTop (𝓝 0) := by
          simpa using hα_lim.const_mul (L * nu ^ 2)
        obtain ⟨K, hK⟩ := eventually_atTop.mp
          (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 80)))
        refine ⟨max K 1, le_max_right _ _, fun k hk ↦ ⟨fun h ↦ absurd hlam0 h.ne', fun _ ↦ ?_⟩⟩
        exact (hK (windowIndex α T k)
          ((le_max_left K 1).trans (hk.trans (le_windowIndex α T k)))).le
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam.1 (Ne.symm hlam0)
        have hlim : Tendsto (fun j ↦ L * nu ^ 2 * α j) atTop (𝓝 0) := by
          simpa using hα_lim.const_mul (L * nu ^ 2)
        obtain ⟨K, hK⟩ := eventually_atTop.mp
          (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < lam ^ 2 / 80)))
        refine ⟨max K 1, le_max_right _ _, fun k hk ↦ ⟨fun _ ↦ ?_, fun h ↦ absurd h hlam0⟩⟩
        exact (hK (windowIndex α T k)
          ((le_max_left K 1).trans (hk.trans (le_windowIndex α T k)))).le
  have hstep_iota_ev : ∃ K_2 ≥ 1, ∀ k ≥ K_2,
      (0 < lam → L * nu * α (windowIndex α T k) ≤ lam * iterateBoundIota lam nu) ∧
      (lam = 0 → L * nu * α (windowIndex α T k) ≤ 1 / 100) := by
    by_cases hnu0 : nu = 0
    · refine ⟨1, le_rfl, fun k _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
      · rw [hnu0, mul_zero, zero_mul]
        exact mul_nonneg hlam.1 (iterateBoundIota_nonneg hlam.2.le (le_refl (0 : ℝ)))
      · rw [hnu0, mul_zero, zero_mul]; norm_num
    · have hnu_pos : 0 < nu := lt_of_le_of_ne hnu (Ne.symm hnu0)
      by_cases hlam0 : lam = 0
      · have hlim : Tendsto (fun j ↦ L * nu * α j) atTop (𝓝 0) := by
          simpa using hα_lim.const_mul (L * nu)
        obtain ⟨K, hK⟩ := eventually_atTop.mp
          (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
        refine ⟨max K 1, le_max_right _ _, fun k hk ↦ ⟨fun h ↦ absurd hlam0 h.ne', fun _ ↦ ?_⟩⟩
        exact (hK (windowIndex α T k)
          ((le_max_left K 1).trans (hk.trans (le_windowIndex α T k)))).le
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam.1 (Ne.symm hlam0)
        have hι_pos : 0 < iterateBoundIota lam nu := by
          rw [iterateBoundIota_def]
          have h1 : 0 < nu * (1 - lam) / (1 + 2 * nu) :=
            div_pos (mul_pos hnu_pos (sub_pos.mpr hlam.2)) (by linarith)
          exact mul_pos (by norm_num) (lt_min (by norm_num) h1)
        have hlim : Tendsto (fun j ↦ L * nu * α j) atTop (𝓝 0) := by
          simpa using hα_lim.const_mul (L * nu)
        obtain ⟨K, hK⟩ := eventually_atTop.mp
          (hlim.eventually (gt_mem_nhds (mul_pos hlam_pos hι_pos)))
        refine ⟨max K 1, le_max_right _ _, fun k hk ↦ ⟨fun _ ↦ ?_, fun h ↦ absurd h hlam0⟩⟩
        exact (hK (windowIndex α T k)
          ((le_max_left K 1).trans (hk.trans (le_windowIndex α T k)))).le
  obtain ⟨K_1, hK_1, h1⟩ := hstep_nu2_ev
  obtain ⟨K_2, hK_2, h2⟩ := hstep_iota_ev
  refine ⟨max K_win (max K_1 K_2), hK_win1.trans (le_max_left _ _), fun ω k hk ↦ ?_⟩
  have hk_win : K_win ≤ k := (le_max_left K_win _).trans hk
  have hk_1 : K_1 ≤ k := ((le_max_left K_1 K_2).trans (le_max_right K_win _)).trans hk
  have hk_2 : K_2 ≤ k := ((le_max_right K_1 K_2).trans (le_max_right K_win _)).trans hk
  exact approx_descent_step_unified hf hlam hnu (fun j hj ↦ hαβ.pos hj) hαβ.antitoneOn
    (hx.isSGDMSeq ω) hT0 hT (hK_win1.trans hk_win) (hK_win k hk_win).1 (hK_win k hk_win).2
    (h1 k hk_1) (h2 k hk_2) fun ℓ hℓ ↦ norm_sum_le_aggError α T e hℓ ω

/-- Almost-sure unified approximate descent (`lem:approx-desent`) valid for all `λ ∈ [0, 1)` and
`ν ≥ 0`. -/
theorem ae_approx_descent_unified {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {L fLow lam nu T σ : ℝ} {f : E → ℝ}
    {α β : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hαβ : IsAdmissibleStepSize α β) (hx : IsSGDMProcess ℱ f lam nu α x e)
    (he : IsSGDMNoise e ℱ P σ) (hT0 : 0 < T)
    (hT : T ≤ (1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2)) :
    ∃ K_T ≥ 1, ∀ᵐ ω ∂P, ∀ k ≥ K_T,
      merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T (k + 1)))
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1))) +
        (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 +
        (T / (100 * (1 - lam))) *
          ‖meritGrad f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
            (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 ≤
      merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) +
        (8 / ((1 - lam) * T)) * aggError α T e k ω ^ 2 := by
  obtain ⟨K_T, hK1, hK⟩ := approx_descent_unified hf hlam hnu hαβ hx he hT0 hT
  exact ⟨K_T, hK1, Eventually.of_forall fun ω k hk ↦ hK ω k hk⟩

/-- Exact **Approximate descent (`lem:approx-desent`)** uniform over `ω : Ω` under
`(0 < λ < 1, ν ≥ 0) ∨ (λ = 0, ν = 0)`. -/
theorem approx_descent_all {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {L fLow lam nu T σ : ℝ} {f : E → ℝ}
    {α β : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f)
    (hparam : (0 < lam ∧ lam < 1 ∧ 0 ≤ nu) ∨ (lam = 0 ∧ nu = 0))
    (hαβ : IsAdmissibleStepSize α β) (hx : IsSGDMProcess ℱ f lam nu α x e)
    (he : IsSGDMNoise e ℱ P σ) (hT0 : 0 < T)
    (hT : T ≤ (1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2)) :
    ∃ K_T ≥ 1, ∀ (ω : Ω) (k : ℕ), K_T ≤ k →
      merit f L lam (x (windowIndex α T (k + 1)) ω)
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1))) +
        (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 +
        (T / (100 * (1 - lam))) *
          ‖meritGrad f L lam (x (windowIndex α T k) ω)
            (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 ≤
      merit f L lam (x (windowIndex α T k) ω) (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) +
        (8 / ((1 - lam) * T)) * aggError α T e k ω ^ 2 := by
  rcases hparam with ⟨hlam_pos, hlam_lt, hnu⟩ | ⟨rfl, rfl⟩
  · obtain ⟨K_T, hK1, hK⟩ :=
      approx_descent_unified hf ⟨hlam_pos.le, hlam_lt⟩ hnu hαβ hx he hT0 hT
    refine ⟨K_T, hK1, fun ω k hk ↦ ?_⟩
    simpa only [meritFirst_of_ne hlam_pos.ne'] using hK ω k hk
  · obtain ⟨K_w, hKw1, hKw⟩ := timeScale_windowIndex_mem_Icc
      (fun j hj ↦ hαβ.pos hj) hαβ.tendsto_zero hαβ.not_summable hT0
      (δ := 99 / 100) ⟨by norm_num, by norm_num⟩
    refine ⟨K_w, hKw1, fun ω k hk ↦ ?_⟩
    have hT' : T ≤ 1 / (50 * L) := by simpa using hT
    exact approx_descent_step_zero_zero hf (fun j hj ↦ hαβ.pos hj) (hx.isSGDMSeq ω)
      hT0 hT' (hKw1.trans hk) (hKw k hk).1 (hKw k hk).2
      fun ℓ hℓ ↦ norm_sum_le_aggError α T e hℓ ω

/-- Exact **Approximate descent (`lem:approx-desent`)**: under `0 < λ < 1, ν ≥ 0` or `λ = 0, ν = 0`,
the literal approximate descent inequality holds almost surely for all `k ≥ K_T`. -/
theorem ae_approx_descent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {L fLow lam nu T σ : ℝ} {f : E → ℝ}
    {α β : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f)
    (hparam : (0 < lam ∧ lam < 1 ∧ 0 ≤ nu) ∨ (lam = 0 ∧ nu = 0))
    (hαβ : IsAdmissibleStepSize α β) (hx : IsSGDMProcess ℱ f lam nu α x e)
    (he : IsSGDMNoise e ℱ P σ) (hT0 : 0 < T)
    (hT : T ≤ (1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2)) :
    ∃ K_T ≥ 1, ∀ᵐ ω ∂P, ∀ k ≥ K_T,
      merit f L lam (x (windowIndex α T (k + 1)) ω)
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1))) +
        (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 +
        (T / (100 * (1 - lam))) *
          ‖meritGrad f L lam (x (windowIndex α T k) ω)
            (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 ≤
      merit f L lam (x (windowIndex α T k) ω) (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) +
        (8 / ((1 - lam) * T)) * aggError α T e k ω ^ 2 := by
  obtain ⟨K_T, hK1, hK⟩ := approx_descent_all hf hparam hαβ hx he hT0 hT
  exact ⟨K_T, hK1, Eventually.of_forall fun ω k hk ↦ hK ω k hk⟩

end ApproximateDescentTheorems

end Papers.arxiv_2405_16954
