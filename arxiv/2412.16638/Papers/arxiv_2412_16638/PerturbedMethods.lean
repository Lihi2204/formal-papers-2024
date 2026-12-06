module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivo Dravins, Marcel Koch, Victoria Griehl, and Katharina Kormann, "Performance evaluation of
mixed-precision Runge--Kutta methods for the solution of partial differential equations",
arXiv:2412.16638 (v1), https://arxiv.org/abs/2412.16638. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.SplitRungeKutta

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Perturbed 4-Stage 3rd-Order Runge--Kutta Methods and Mixed-Precision Stability

Formalization of Sections 2.2--2.3 of Dravins, Koch, Griehl, and Kormann (`arXiv:2412.16638v1`),
covering:
- Grant's smooth-perturbation $\mathcal{O}(\varepsilon |h|^3)$ one-step cancellation theorem under
  $\sum_{i,j} b_i a^{(\varepsilon)}_{ij} = 0$ even when entrywise decoupling
  $b_i a^{(\varepsilon)}_{ij} = 0$ fails
  (`norm_splitStep_sub_rkStep_cubic_of_sum_weights_lowMatrix_eq_zero`);
- **Method `4s3pA`** (`tableau4s3pA`): exact entrywise decoupling $b_i a^{(\varepsilon)}_{ij} = 0$
  (`tableau4s3pA_decoupled`, giving $\mathcal{O}(\varepsilon |\tau|^3)$ perturbation without
  smoothness of $f^\varepsilon - f$ in `norm_tableau4s3pA_splitStep_sub_rkStep_le`), order-1
  exactness and tight ($< 2 \cdot 10^{-15}$) order-2/3 and smooth Grant order-3 residuals
  (`tableau4s3pA_order_residuals`), stepwise equivalence with eqs. `(4)--(8)`
  (`tableau4s3pA_stepwise_equiv`, repairing the omitted $f$ in eq. `(8)`), counterexample for the
  literal printed eq. `(8)` (`tableau4s3pA_printed_step5_counterexample`), and failure of
  $A$-stability (`not_tableau4s3pA_isAStable`, $|R_A(-2000)| > 1$).

## Main declarations

- `norm_splitStep_sub_rkStep_cubic_of_sum_weights_lowMatrix_eq_zero`.
- `tableau4s3pA`, `tableau4s3pA_decoupled`, `norm_tableau4s3pA_splitStep_sub_rkStep_le`,
  `tableau4s3pA_order_residuals`, `printed4s3pAStep5`, `tableau4s3pA_stepwise_equiv`,
  `tableau4s3pA_printed_step5_counterexample`, `not_tableau4s3pA_isAStable`.

## Source correspondence

- `Sections/mixedRK.tex`: Subsections `2.2` (`sec:mixedp_RK`, `subsec:4s3pA`, `ButchertabA`, eqs.
  `(4)--(8)`) and `2.3` (`sec:stability`).

## Formalization Notes

- `Sections/mixedRK.tex:123`, eq. `(8)` (`mpAstep5`, `arXiv:2412.16638v1`): omits `f` in
  `u^{n+1} = u^n + (\tau/2)(y^{(2)} + y^{(4)})` (`tableau4s3pA_printed_step5_counterexample`).
-/

public section

namespace Papers.arxiv_2412_16638

open scoped Matrix Topology

/-! ### Smooth-Perturbation Cancellation Theorem (`∑ i j, b_i a^{low}_{ij} = 0`) -/

section SmoothPerturbationCancellation

private lemma opNorm_fderiv_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {f' : E → E →L[ℝ] E} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hf_deriv : ∀ x : E, HasFDerivAt f (f' x) x) (x : E) :
    ‖f' x‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hbound : ∀ t : ℝ, 0 < t → ‖t⁻¹ • (f (x + t • v) - f x)‖ ≤ L * ‖v‖ := fun t ht ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    have hfl := hf_lip (x + t • v) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hfl
    calc
      t⁻¹ * ‖f (x + t • v) - f x‖ ≤ t⁻¹ * (L * (t * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hfl (inv_pos.mpr ht).le
      _ = L * ‖v‖ := by
        rw [← mul_assoc, mul_comm t⁻¹ L, mul_assoc L, ← mul_assoc t⁻¹, inv_mul_cancel₀ ht.ne',
          one_mul]
  have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (f' x v) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (f' (x + (0 : ℝ) • v) v) 0 :=
      (hf_deriv (x + (0 : ℝ) • v)).comp_hasDerivAt 0 hline
    simpa [zero_smul, add_zero] using hcomp
  have htend : Filter.Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (f (x + t • v) - f x)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖f' x v‖) := by
    have ht0 := ((hasDerivAt_iff_tendsto_slope).mp hd).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
        Set.mem_compl_singleton_iff.mpr (ne_of_gt ht))
    simpa [slope_def_module] using ht0.norm
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ hbound t ht)

private lemma norm_sub_sub_fderiv_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {f' : E → E →L[ℝ] E} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x : E, HasFDerivAt f (f' x) x)
    (hf'_lip : ∀ x y : E, ‖f' x - f' y‖ ≤ M * ‖x - y‖) (x y z : E) :
    ‖(f x - f y) - f' z (x - y)‖ ≤ M * (‖x - z‖ + ‖y - z‖) * ‖x - y‖ := by
  let g : ℝ → E := fun t ↦ f (y + t • (x - y)) - t • f' z (x - y)
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((f' (y + t • (x - y)) - f' z) (x - y)) (Set.Icc 0 1) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    have hfline : HasDerivAt (fun s : ℝ ↦ f (y + s • (x - y)))
        (f' (y + t • (x - y)) (x - y)) t :=
      (hf (y + t • (x - y))).comp_hasDerivAt t hline
    have hlin2 : HasDerivAt (fun s : ℝ ↦ s • f' z (x - y)) (f' z (x - y)) t := by
      simpa using (hasDerivAt_id t).smul_const (f' z (x - y))
    exact (hfline.sub hlin2).hasDerivWithinAt.congr_deriv (by simp)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(f' (y + t • (x - y)) - f' z) (x - y)‖ ≤ M * (‖x - z‖ + ‖y - z‖) * ‖x - y‖ := by
    intro t ht
    have hpt : ‖y + t • (x - y) - z‖ ≤ ‖x - z‖ + ‖y - z‖ := by
      have hid : y + t • (x - y) - z = (1 - t) • (y - z) + t • (x - z) := by
        rw [smul_sub, sub_smul, one_smul, smul_sub, smul_sub]
        abel_nf
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      have h1 : (1 - t) * ‖y - z‖ ≤ ‖y - z‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
      have h2 : t * ‖x - z‖ ≤ ‖x - z‖ :=
        mul_le_of_le_one_left (norm_nonneg _) ht.2
      linarith
    calc
      ‖(f' (y + t • (x - y)) - f' z) (x - y)‖
          ≤ ‖f' (y + t • (x - y)) - f' z‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖y + t • (x - y) - z‖) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (hf'_lip _ _) (norm_nonneg _)
      _ ≤ (M * (‖x - z‖ + ‖y - z‖)) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpt hM) (norm_nonneg _)
      _ = M * (‖x - z‖ + ‖y - z‖) * ‖x - y‖ := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound (convex_Icc 0 1)
    (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
  simp only [g, one_smul, zero_smul, sub_zero, add_zero, add_sub_cancel, norm_one, mul_one] at hmv
  rw [sub_right_comm] at hmv
  exact hmv

private lemma norm_stages_sub_u0_le {s : ℕ} (T : ButcherTableau s) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {L θ h : ℝ}
    (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (u₀ : E) :
    ‖T.stages hf hL hθ hh u₀ - fun _ ↦ u₀‖ ≤ (1 - θ)⁻¹ * |h| * T.rowSumNorm * ‖f u₀‖ := by
  let Y := T.stages hf hL hθ hh u₀
  have hcomp : ∀ i : Fin s,
      ‖Y i - u₀‖ ≤ |h| * T.rowSumNorm * ‖f u₀‖ + θ * ‖Y - fun _ ↦ u₀‖ := fun i ↦ by
    have hYi := T.stages_apply_eq hf hL hθ hh u₀ i
    have hsub : Y i - u₀ = h • ∑ j : Fin s, T.matrix i j • (f (Y j) - f u₀) +
        h • ∑ j : Fin s, T.matrix i j • f u₀ := by
      dsimp only [Y]
      rw [hYi, add_sub_cancel_left, ← smul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_add, sub_add_cancel]
    have h1 : ‖h • ∑ j : Fin s, T.matrix i j • (f (Y j) - f u₀)‖ ≤
        θ * ‖Y - fun _ ↦ u₀‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |h| * ‖∑ j : Fin s, T.matrix i j • (f (Y j) - f u₀)‖
            ≤ |h| * ∑ j : Fin s, ‖T.matrix i j • (f (Y j) - f u₀)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
        _ = |h| * ∑ j : Fin s, |T.matrix i j| * ‖f (Y j) - f u₀‖ := by simp [norm_smul]
        _ ≤ |h| * ∑ j : Fin s, |T.matrix i j| * (L * ‖Y - fun _ ↦ u₀‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (abs_nonneg h)
            refine mul_le_mul_of_nonneg_left ((hf (Y j) u₀).trans ?_) (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - fun _ ↦ u₀) j) hL
        _ = |h| * (∑ j : Fin s, |T.matrix i j|) * (L * ‖Y - fun _ ↦ u₀‖) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ |h| * T.rowSumNorm * (L * ‖Y - fun _ ↦ u₀‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (T.sum_abs_matrix_le_rowSumNorm i) (abs_nonneg h))
              (mul_nonneg hL (norm_nonneg _))
        _ = (|h| * T.rowSumNorm * L) * ‖Y - fun _ ↦ u₀‖ := by ring
        _ ≤ θ * ‖Y - fun _ ↦ u₀‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    have h2 : ‖h • ∑ j : Fin s, T.matrix i j • f u₀‖ ≤
        |h| * T.rowSumNorm * ‖f u₀‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |h| * ‖∑ j : Fin s, T.matrix i j • f u₀‖
            ≤ |h| * ∑ j : Fin s, ‖T.matrix i j • f u₀‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
        _ = |h| * (∑ j : Fin s, |T.matrix i j|) * ‖f u₀‖ := by
            simp [norm_smul, ← Finset.sum_mul, mul_assoc]
        _ ≤ |h| * T.rowSumNorm * ‖f u₀‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (T.sum_abs_matrix_le_rowSumNorm i) (abs_nonneg h))
              (norm_nonneg _)
    exact (hsub ▸ norm_add_le _ _).trans (by linarith)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hsup : ‖Y - fun _ ↦ u₀‖ ≤ |h| * T.rowSumNorm * ‖f u₀‖ + θ * ‖Y - fun _ ↦ u₀‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg h)
      T.rowSumNorm_nonneg) (norm_nonneg (f u₀))) (mul_nonneg hθ.1 (norm_nonneg _)))).2 hcomp
  dsimp only [Y] at hsup
  rw [inv_mul_eq_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h1θ]
  linarith

/-- **Grant smooth-perturbation $\mathcal{O}(\varepsilon |h|^3)$ step theorem**:
Suppose `f` is $C^{1,1}$ (`HasFDerivAt f (f' x) x`, `‖f' x - f' y‖ ≤ M ‖x - y‖`),
`‖fPert y - f y‖ ≤ ε` with `(fPert - f)` Lipschitz with constant `ε * LT`, and the split tableau
satisfies the first-order cancellation condition $\sum_{i,j} b_i a^{(\varepsilon)}_{ij} = 0$.
Even when entrywise decoupling $b_i a^{(\varepsilon)}_{ij} = 0$ fails (as in `4s3pB` and `4s3pC`),
the one-step mixed-precision defect `‖T.splitStep ... u₀ - T.toButcherTableau.rkStep ... u₀‖`
is $\mathcal{O}(\varepsilon |h|^3)$. -/
theorem norm_splitStep_sub_rkStep_cubic_of_sum_weights_lowMatrix_eq_zero {s : ℕ}
    (T : SplitButcherTableau s) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f fPert : E → E} {f' : E → E →L[ℝ] E} {L M Lp LT θ θp ε h : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hLp : 0 ≤ Lp) (hLT : 0 ≤ LT) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.toButcherTableau.rowSumNorm * L ≤ θ)
    (hhp : |h| * (T.highRowSumNorm * L + T.lowRowSumNorm * Lp) ≤ θp)
    (hf_lip : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert_lip : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hf_deriv : ∀ x : E, HasFDerivAt f (f' x) x)
    (hf'_lip : ∀ x y : E, ‖f' x - f' y‖ ≤ M * ‖x - y‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε)
    (hpert_lip : ∀ u v : E, ‖(fPert u - f u) - (fPert v - f v)‖ ≤ ε * LT * ‖u - v‖)
    (hcancel : (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.lowMatrix i j) = 0)
    (u₀ : E) :
    let w1 := T.toButcherTableau.weightNorm
    let rA := T.toButcherTableau.rowSumNorm
    let rAl := T.lowRowSumNorm
    let Cθ := (1 - θ)⁻¹
    let Z := Cθ * rAl * (rA * L + LT * (rA * ‖f u₀‖ + rAl * ε))
    ‖T.splitStep hf_lip hfPert_lip hL hLp hθp hhp u₀ -
        T.toButcherTableau.rkStep hf_lip hL hθ hh u₀‖ ≤
      w1 * (L * Z + M * (2 * Cθ * rA * ‖f u₀‖ + Cθ * rAl * ε) * Cθ * rAl) * ε * |h| ^ 3 := by
  intro w1 rA rAl Cθ Z
  let Ys := T.splitStages hf_lip hfPert_lip hL hLp hθp hhp u₀
  let Ye := T.toButcherTableau.stages hf_lip hL hθ hh u₀
  let g : E → E := fun y ↦ fPert y - f y
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hCθ_nn : 0 ≤ Cθ := inv_nonneg.mpr h1θ_pos.le
  have hw1_nn : 0 ≤ w1 := T.toButcherTableau.weightNorm_nonneg
  have hrA_nn : 0 ≤ rA := T.toButcherTableau.rowSumNorm_nonneg
  have hrAl_nn : 0 ≤ rAl := T.lowRowSumNorm_nonneg
  have hL_f' : ‖f' u₀‖ ≤ L := opNorm_fderiv_le_of_lipschitz hL hf_lip hf_deriv u₀
  have hstage_diff : ‖Ys - Ye‖ ≤ Cθ * |h| * rAl * ε :=
    T.norm_splitStages_sub_stages_le hL hLp hε hθ hθp hh hhp hf_lip hfPert_lip hpert u₀
  have hYe_sub : ‖Ye - fun _ ↦ u₀‖ ≤ Cθ * |h| * rA * ‖f u₀‖ :=
    norm_stages_sub_u0_le T.toButcherTableau hL hθ hh hf_lip u₀
  have hYs_sub : ‖Ys - fun _ ↦ u₀‖ ≤ Cθ * |h| * (rA * ‖f u₀‖ + rAl * ε) := by
    have htri : ‖Ys - fun _ ↦ u₀‖ ≤ ‖Ys - Ye‖ + ‖Ye - fun _ ↦ u₀‖ :=
      (sub_add_sub_cancel Ys Ye (fun _ ↦ u₀)) ▸ norm_add_le (Ys - Ye) (Ye - fun _ ↦ u₀)
    exact htri.trans (by linarith)
  have hf_lin_j : ∀ j : Fin s, ‖(f (Ys j) - f (Ye j)) - f' u₀ (Ys j - Ye j)‖ ≤
      M * (2 * Cθ * rA * ‖f u₀‖ + Cθ * rAl * ε) * Cθ * rAl * ε * h ^ 2 := fun j ↦ by
    have hYsj : ‖Ys j - u₀‖ ≤ Cθ * |h| * (rA * ‖f u₀‖ + rAl * ε) :=
      (norm_le_pi_norm (Ys - fun _ ↦ u₀) j).trans hYs_sub
    have hYej : ‖Ye j - u₀‖ ≤ Cθ * |h| * rA * ‖f u₀‖ :=
      (norm_le_pi_norm (Ye - fun _ ↦ u₀) j).trans hYe_sub
    have hdj : ‖Ys j - Ye j‖ ≤ Cθ * |h| * rAl * ε :=
      (norm_le_pi_norm (Ys - Ye) j).trans hstage_diff
    have hraw := norm_sub_sub_fderiv_sub_le hM hf_deriv hf'_lip (Ys j) (Ye j) u₀
    have hsum_bd : ‖Ys j - u₀‖ + ‖Ye j - u₀‖ ≤
        |h| * (2 * Cθ * rA * ‖f u₀‖ + Cθ * rAl * ε) := by linarith
    refine (hraw.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsum_bd hM) hdj
      (norm_nonneg _) (mul_nonneg hM (by positivity)))).trans_eq ?_
    rw [← sq_abs]
    ring
  let L1 : Fin s → E := fun i ↦ h • ∑ j : Fin s, T.lowMatrix i j • g u₀
  let R : Fin s → E := fun i ↦
    h • ∑ j : Fin s, T.toButcherTableau.matrix i j • (f (Ys j) - f (Ye j)) +
      h • ∑ j : Fin s, T.lowMatrix i j • (g (Ys j) - g u₀)
  have hstage_decomp : ∀ i : Fin s, Ys i - Ye i = L1 i + R i := fun i ↦ by
    dsimp only [Ys, Ye, L1, R]
    have hYsi := T.splitStages_apply_eq hf_lip hfPert_lip hL hLp hθp hhp u₀ i
    have hYei := T.toButcherTableau.stages_apply_eq hf_lip hL hθ hh u₀ i
    rw [hYsi, hYei, add_sub_add_left_eq_sub, ← smul_sub h, ← smul_add h, ← smul_add h]
    congr 1
    rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g, SplitButcherTableau.toButcherTableau_matrix, Matrix.add_apply, add_smul,
      smul_sub]
    abel_nf
  have hR_bound : ∀ i : Fin s, ‖R i‖ ≤ Z * ε * h ^ 2 := fun i ↦ by
    have hR1 : ‖h • ∑ j : Fin s, T.toButcherTableau.matrix i j • (f (Ys j) - f (Ye j))‖ ≤
        Cθ * rAl * (rA * L) * ε * h ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |h| * ‖∑ j : Fin s, T.toButcherTableau.matrix i j • (f (Ys j) - f (Ye j))‖
            ≤ |h| * ∑ j : Fin s, ‖T.toButcherTableau.matrix i j • (f (Ys j) - f (Ye j))‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
        _ = |h| * ∑ j : Fin s, |T.toButcherTableau.matrix i j| * ‖f (Ys j) - f (Ye j)‖ := by
            simp [norm_smul]
        _ ≤ |h| * ∑ j : Fin s,
              |T.toButcherTableau.matrix i j| * (L * (Cθ * |h| * rAl * ε)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (abs_nonneg h)
            refine mul_le_mul_of_nonneg_left ((hf_lip (Ys j) (Ye j)).trans ?_) (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left
              ((norm_le_pi_norm (Ys - Ye) j).trans hstage_diff) hL
        _ = |h| * (∑ j : Fin s, |T.toButcherTableau.matrix i j|) *
              (L * (Cθ * |h| * rAl * ε)) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ |h| * rA * (L * (Cθ * |h| * rAl * ε)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (T.toButcherTableau.sum_abs_matrix_le_rowSumNorm i)
                (abs_nonneg h))
              (by positivity)
        _ = Cθ * rAl * (rA * L) * ε * h ^ 2 := by rw [← sq_abs]; ring
    have hR2 : ‖h • ∑ j : Fin s, T.lowMatrix i j • (g (Ys j) - g u₀)‖ ≤
        Cθ * rAl * (LT * (rA * ‖f u₀‖ + rAl * ε)) * ε * h ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |h| * ‖∑ j : Fin s, T.lowMatrix i j • (g (Ys j) - g u₀)‖
            ≤ |h| * ∑ j : Fin s, ‖T.lowMatrix i j • (g (Ys j) - g u₀)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
        _ = |h| * ∑ j : Fin s, |T.lowMatrix i j| * ‖g (Ys j) - g u₀‖ := by simp [norm_smul]
        _ ≤ |h| * ∑ j : Fin s,
              |T.lowMatrix i j| * (ε * LT * (Cθ * |h| * (rA * ‖f u₀‖ + rAl * ε))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (abs_nonneg h)
            refine mul_le_mul_of_nonneg_left ((hpert_lip (Ys j) u₀).trans ?_) (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left
              ((norm_le_pi_norm (Ys - fun _ ↦ u₀) j).trans hYs_sub) (mul_nonneg hε hLT)
        _ = |h| * (∑ j : Fin s, |T.lowMatrix i j|) *
              (ε * LT * (Cθ * |h| * (rA * ‖f u₀‖ + rAl * ε))) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ |h| * rAl * (ε * LT * (Cθ * |h| * (rA * ‖f u₀‖ + rAl * ε))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (T.sum_abs_lowMatrix_le_lowRowSumNorm i) (abs_nonneg h))
              (by positivity)
        _ = Cθ * rAl * (LT * (rA * ‖f u₀‖ + rAl * ε)) * ε * h ^ 2 := by rw [← sq_abs]; ring
    exact (norm_add_le _ _).trans ((add_le_add hR1 hR2).trans_eq (by dsimp [Z]; ring))
  have hL1_cancel : ∑ i : Fin s, T.weights i • f' u₀ (L1 i) = 0 := by
    have hL1_term : ∀ i : Fin s,
        T.weights i • f' u₀ (L1 i) =
          f' u₀ (h • (∑ j : Fin s, (T.weights i * T.lowMatrix i j) • g u₀)) := fun i ↦ by
      simp only [L1, map_smul, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_comm (T.weights i) h, smul_smul (T.weights i)]
    simp_rw [hL1_term, ← map_sum, ← Finset.smul_sum, ← Finset.sum_smul]
    rw [hcancel, zero_smul, smul_zero, map_zero]
  let D : Fin s → E := fun i ↦ ((f (Ys i) - f (Ye i)) - f' u₀ (Ys i - Ye i)) + f' u₀ (R i)
  have hf_decomp : ∀ i : Fin s, f (Ys i) - f (Ye i) = D i + f' u₀ (L1 i) := fun i ↦ by
    have hlin : f' u₀ (Ys i - Ye i) = f' u₀ (L1 i) + f' u₀ (R i) := by
      rw [hstage_decomp i, map_add]
    dsimp [D]
    rw [hlin]
    abel
  have hD_bound : ∀ i : Fin s,
      ‖D i‖ ≤ (L * Z + M * (2 * Cθ * rA * ‖f u₀‖ + Cθ * rAl * ε) * Cθ * rAl) * ε * h ^ 2 :=
    fun i ↦ by
      have hfR : ‖f' u₀ (R i)‖ ≤ L * (Z * ε * h ^ 2) :=
        ((f' u₀).le_opNorm (R i)).trans (mul_le_mul hL_f' (hR_bound i) (norm_nonneg _) hL)
      exact (norm_add_le _ _).trans ((add_le_add (hf_lin_j i) hfR).trans_eq (by ring))
  have hstep_diff :
      T.splitStep hf_lip hfPert_lip hL hLp hθp hhp u₀ -
        T.toButcherTableau.rkStep hf_lip hL hθ hh u₀ =
      h • ∑ i : Fin s, T.weights i • D i := by
    rw [SplitButcherTableau.splitStep_apply, ButcherTableau.rkStep_apply,
      add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (h • ·) ?_
    calc
      ∑ i : Fin s, (T.weights i • f (Ys i) - T.weights i • f (Ye i))
          = ∑ i : Fin s, T.weights i • (D i + f' u₀ (L1 i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← smul_sub, hf_decomp]
      _ = ∑ i : Fin s, (T.weights i • D i + T.weights i • f' u₀ (L1 i)) := by
            simp_rw [smul_add]
      _ = (∑ i : Fin s, T.weights i • D i) + ∑ i : Fin s, T.weights i • f' u₀ (L1 i) :=
            Finset.sum_add_distrib
      _ = ∑ i : Fin s, T.weights i • D i := by rw [hL1_cancel, add_zero]
  have hw1_eq : ∑ i : Fin s, |T.weights i| = w1 := by
    simp [w1, ButcherTableau.weightNorm_def]
  rw [hstep_diff, norm_smul, Real.norm_eq_abs]
  calc
    |h| * ‖∑ i : Fin s, T.weights i • D i‖
        ≤ |h| * ∑ i : Fin s, ‖T.weights i • D i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
    _ = |h| * ∑ i : Fin s, |T.weights i| * ‖D i‖ := by simp [norm_smul]
    _ ≤ |h| * ∑ i : Fin s,
          |T.weights i| *
            ((L * Z + M * (2 * Cθ * rA * ‖f u₀‖ + Cθ * rAl * ε) * Cθ * rAl) * ε * h ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (abs_nonneg h)
        exact mul_le_mul_of_nonneg_left (hD_bound i) (abs_nonneg _)
    _ = |h| * w1 *
          ((L * Z + M * (2 * Cθ * rA * ‖f u₀‖ + Cθ * rAl * ε) * Cθ * rAl) * ε * h ^ 2) := by
        rw [← Finset.sum_mul, hw1_eq]
        ring
    _ = w1 * (L * Z + M * (2 * Cθ * rA * ‖f u₀‖ + Cθ * rAl * ε) * Cθ * rAl) * ε * |h| ^ 3 := by
        rw [← sq_abs]
        ring

end SmoothPerturbationCancellation

/-! ### Method `4s3pA` (`Sections/mixedRK.tex`, Subsection `2.2.1` and Subsection `2.3`) -/

section Method4s3pA

/-- Split mixed-precision Butcher tableau for Method `4s3pA` (`Sections/mixedRK.tex`,
Subsection `2.2.1`, Table `ButchertabA`). -/
@[nolint defsWithUnderscore]
noncomputable def tableau4s3pA : SplitButcherTableau 4 where
  highMatrix := Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 1, 0 => 0.211324865405187
    | 2, 0 => 0.709495523817170
    | 2, 1 => -0.86531425061942
    | 3, 0 => 0.705123240545107
    | 3, 1 => 0.943370088535775
    | 3, 2 => -0.859818194486069
    | _, _ => 0
  lowMatrix := Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 0 => 0.788675134594813
    | 2, 0 => 0.051944240459852
    | 2, 2 => 0.788675134594813
    | _, _ => 0
  weights := fun i : Fin 4 ↦
    match i.1 with
    | 1 => 1 / 2
    | 3 => 1 / 2
    | _ => 0
  nodes := fun i : Fin 4 ↦
    match i.1 with
    | 0 => 0.788675134594813
    | 1 => 0.211324865405187
    | 2 => 0.684800648252415
    | _ => 0.788675134594813

/-- Definitional unfolding of `tableau4s3pA`. -/
lemma tableau4s3pA_def :
    tableau4s3pA =
      ⟨Matrix.of fun i j : Fin 4 ↦
          match i.1, j.1 with
          | 1, 0 => 0.211324865405187
          | 2, 0 => 0.709495523817170
          | 2, 1 => -0.86531425061942
          | 3, 0 => 0.705123240545107
          | 3, 1 => 0.943370088535775
          | 3, 2 => -0.859818194486069
          | _, _ => 0,
       Matrix.of fun i j : Fin 4 ↦
          match i.1, j.1 with
          | 0, 0 => 0.788675134594813
          | 2, 0 => 0.051944240459852
          | 2, 2 => 0.788675134594813
          | _, _ => 0,
       fun i : Fin 4 ↦
          match i.1 with
          | 1 => 1 / 2
          | 3 => 1 / 2
          | _ => 0,
       fun i : Fin 4 ↦
          match i.1 with
          | 0 => 0.788675134594813
          | 1 => 0.211324865405187
          | 2 => 0.684800648252415
          | _ => 0.788675134594813⟩ := by rfl

/-- Entrywise evaluation of `tableau4s3pA.highMatrix`. -/
@[simp, grind =] lemma tableau4s3pA_highMatrix_apply (i j : Fin 4) :
    tableau4s3pA.highMatrix i j =
      match i.1, j.1 with
      | 1, 0 => 0.211324865405187
      | 2, 0 => 0.709495523817170
      | 2, 1 => -0.86531425061942
      | 3, 0 => 0.705123240545107
      | 3, 1 => 0.943370088535775
      | 3, 2 => -0.859818194486069
      | _, _ => 0 := by rfl

/-- Entrywise evaluation of `tableau4s3pA.lowMatrix`. -/
@[simp, grind =] lemma tableau4s3pA_lowMatrix_apply (i j : Fin 4) :
    tableau4s3pA.lowMatrix i j =
      match i.1, j.1 with
      | 0, 0 => 0.788675134594813
      | 2, 0 => 0.051944240459852
      | 2, 2 => 0.788675134594813
      | _, _ => 0 := by rfl

/-- Componentwise evaluation of `tableau4s3pA.weights`. -/
@[simp, grind =] lemma tableau4s3pA_weights_apply (i : Fin 4) :
    tableau4s3pA.weights i =
      match i.1 with
      | 1 => 1 / 2
      | 3 => 1 / 2
      | _ => 0 := by rfl

/-- Componentwise evaluation of the row-sum nodes `tableau4s3pA.nodes`. -/
@[simp, grind =] lemma tableau4s3pA_nodes_apply (i : Fin 4) :
    tableau4s3pA.nodes i =
      match i.1 with
      | 0 => 0.788675134594813
      | 1 => 0.211324865405187
      | 2 => 0.684800648252415
      | _ => 0.788675134594813 := by rfl

/-- Node consistency `c_i = ∑_j (a_{ij} + a^{(\varepsilon)}_{ij})` for Method `4s3pA`. -/
theorem tableau4s3pA_toButcherTableau_isNodeConsistent :
    tableau4s3pA.toButcherTableau.IsNodeConsistent := by
  intro i
  fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num

/-- Diagonally implicit structure of Method `4s3pA`. -/
theorem tableau4s3pA_toButcherTableau_isDiagonallyImplicit :
    tableau4s3pA.toButcherTableau.IsDiagonallyImplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- **Quadrature-stage decoupling for Method `4s3pA`**: `b_i * a^{(\varepsilon)}_{ij} = 0` for all
stages `i, j : Fin 4`, because nonzero weights occur only at the explicit high-precision stages
`i ∈ {1, 3}` whose rows in `A^{(\varepsilon)}` vanish identically. -/
theorem tableau4s3pA_decoupled :
    ∀ i j : Fin 4, tableau4s3pA.weights i * tableau4s3pA.lowMatrix i j = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Cubic mixed-precision perturbation bound for Method `4s3pA`**: by entrywise decoupling
`tableau4s3pA_decoupled`, the one-step mixed-precision defect against exact `4s3pA` is
$\mathcal{O}(\varepsilon |\tau|^3)$ without requiring smoothness of `fPert - f`. -/
theorem norm_tableau4s3pA_splitStep_sub_rkStep_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f fPert : E → E} {L Lp θ θp ε τ : ℝ}
    (hL : 0 ≤ L) (hLp : 0 ≤ Lp) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hh : |τ| * tableau4s3pA.toButcherTableau.rowSumNorm * L ≤ θ)
    (hhp : |τ| * (tableau4s3pA.highRowSumNorm * L + tableau4s3pA.lowRowSumNorm * Lp) ≤ θp)
    (hf_lip : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert_lip : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (u₀ : E) :
    ‖tableau4s3pA.splitStep hf_lip hfPert_lip hL hLp hθp hhp u₀ -
        tableau4s3pA.toButcherTableau.rkStep hf_lip hL hθ hh u₀‖ ≤
      (1 - θ)⁻¹ * tableau4s3pA.toButcherTableau.weightNorm * tableau4s3pA.highRowSumNorm *
        tableau4s3pA.lowRowSumNorm * L ^ 2 * ε * |τ| ^ 3 :=
  tableau4s3pA.norm_splitStep_sub_rkStep_order_three_le hL hLp hε hθ hθp hh hhp
    hf_lip hfPert_lip hpert tableau4s3pA_decoupled u₀

/-- **Order-1 exactness and tight ($< 2 \cdot 10^{-15}$) order-2/3 and Grant order-3 residuals
for Method `4s3pA`** (`Sections/mixedRK.tex`, Subsection `2.2.1`, Table `ButchertabA`). -/
theorem tableau4s3pA_order_residuals :
    tableau4s3pA.toButcherTableau.IsOrderOne ∧
    |(∑ i : Fin 4, tableau4s3pA.weights i * tableau4s3pA.nodes i) - 1 / 2| < (2e-15 : ℝ) ∧
    |(∑ i : Fin 4, tableau4s3pA.weights i * tableau4s3pA.nodes i ^ 2) - 1 / 3| < (2e-15 : ℝ) ∧
    |(∑ i : Fin 4, ∑ j : Fin 4,
        tableau4s3pA.weights i * tableau4s3pA.toButcherTableau.matrix i j *
          tableau4s3pA.nodes j) - 1 / 6| < (2e-15 : ℝ) ∧
    |(∑ i : Fin 4, ∑ j : Fin 4, tableau4s3pA.weights i * tableau4s3pA.lowMatrix i j)| <
      (2e-15 : ℝ) ∧
    |(∑ i : Fin 4, ∑ j : Fin 4,
        tableau4s3pA.weights i * tableau4s3pA.lowMatrix i j * tableau4s3pA.nodes j)| <
      (2e-15 : ℝ) ∧
    |(∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        tableau4s3pA.weights i * tableau4s3pA.toButcherTableau.matrix i j *
          tableau4s3pA.lowMatrix j k)| < (2e-15 : ℝ) ∧
    |(∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        tableau4s3pA.weights i * tableau4s3pA.lowMatrix i j *
          tableau4s3pA.toButcherTableau.matrix j k)| < (2e-15 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]
    norm_num
  · simp [Fin.sum_univ_four]
    norm_num
  · simp [Fin.sum_univ_four]
    norm_num
  · simp [Fin.sum_univ_four]
    norm_num
  · simp [Fin.sum_univ_four]
    norm_num
  · simp [Fin.sum_univ_four]
    norm_num
  · simp [Fin.sum_univ_four]
    norm_num
  · simp [Fin.sum_univ_four]
    norm_num

/-- Literal printed update in eq. `(8)` (`mpAstep5`) of `Sections/mixedRK.tex`, which omits `f`
in `u^{n+1} = u^n + (\tau / 2) (y^{(2)} + y^{(4)})`. -/
@[nolint defsWithUnderscore]
noncomputable def printed4s3pAStep5 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (uₙ : E) (Y : Fin 4 → E) : E :=
  uₙ + (τ / 2) • (Y 1 + Y 3)

/-- Definitional unfolding of `printed4s3pAStep5`. -/
lemma printed4s3pAStep5_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (uₙ : E) (Y : Fin 4 → E) :
    printed4s3pAStep5 τ uₙ Y = uₙ + (τ / 2) • (Y 1 + Y 3) := by rfl

/-- Evaluation formula for `printed4s3pAStep5`. -/
@[grind =] lemma printed4s3pAStep5_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (uₙ : E) (Y : Fin 4 → E) :
    printed4s3pAStep5 τ uₙ Y = uₙ + (τ / 2) • (Y 1 + Y 3) := by rfl

/-- **Exact stepwise equivalence for Method `4s3pA`** (`Sections/mixedRK.tex`, eqs. `(4)--(8)`):
`tableau4s3pA.IsSplitStageSolution f fPert τ uₙ Y` is equivalent to the four stage equations
`mpAstep1`--`mpAstep4`, and the stage readout equals the repaired eq. `(8)`
`uₙ + (τ / 2) • (f (Y 1) + f (Y 3))`. -/
theorem tableau4s3pA_stepwise_equiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f fPert : E → E) (τ : ℝ) (uₙ : E) (Y : Fin 4 → E) :
    (tableau4s3pA.IsSplitStageSolution f fPert τ uₙ Y ↔
      Y 0 = uₙ + (τ * (0.788675134594813 : ℝ)) • fPert (Y 0) ∧
      Y 1 = uₙ + (τ * (0.211324865405187 : ℝ)) • f (Y 0) ∧
      Y 2 = uₙ + τ • ((0.709495523817170 : ℝ) • f (Y 0) +
            (-0.86531425061942 : ℝ) • f (Y 1)) +
          τ • ((0.051944240459852 : ℝ) • fPert (Y 0) +
            (0.788675134594813 : ℝ) • fPert (Y 2)) ∧
      Y 3 = uₙ + τ • ((0.705123240545107 : ℝ) • f (Y 0) +
            (0.943370088535775 : ℝ) • f (Y 1) +
            (-0.859818194486069 : ℝ) • f (Y 2))) ∧
    tableau4s3pA.toButcherTableau.stageOut f τ uₙ Y =
      uₙ + (τ / 2) • (f (Y 1) + f (Y 3)) := by
  refine ⟨?_, ?_⟩
  · rw [SplitButcherTableau.isSplitStageSolution_iff_forall, Fin.forall_iff_succ]
    simp only [Fin.forall_iff_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have heq2 : (uₙ + τ • ∑ j : Fin 4,
        (tableau4s3pA.highMatrix 2 j • f (Y j) + tableau4s3pA.lowMatrix 2 j • fPert (Y j)) = Y 2) ↔
        Y 2 = uₙ + τ • ((0.709495523817170 : ℝ) • f (Y 0) +
          (-0.86531425061942 : ℝ) • f (Y 1)) +
        τ • ((0.051944240459852 : ℝ) • fPert (Y 0) +
          (0.788675134594813 : ℝ) • fPert (Y 2)) := by
      have hsum2 : uₙ + τ • ∑ j : Fin 4,
          (tableau4s3pA.highMatrix 2 j • f (Y j) + tableau4s3pA.lowMatrix 2 j • fPert (Y j)) =
          uₙ + τ • ((0.709495523817170 : ℝ) • f (Y 0) +
            (-0.86531425061942 : ℝ) • f (Y 1)) +
          τ • ((0.051944240459852 : ℝ) • fPert (Y 0) +
            (0.788675134594813 : ℝ) • fPert (Y 2)) := by
        simp only [Fin.sum_univ_four, tableau4s3pA_highMatrix_apply, tableau4s3pA_lowMatrix_apply,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_smul, zero_add, add_zero]
        rw [add_assoc uₙ, ← smul_add τ]
        congr 2
        abel_nf
      rw [hsum2, eq_comm]
    constructor
    · rintro ⟨h0, h1, h2, h3, _⟩
      exact ⟨by simpa [Fin.sum_univ_four, smul_smul, eq_comm] using h0,
        by simpa [Fin.sum_univ_four, smul_smul, eq_comm] using h1,
        heq2.mp h2,
        by simpa [Fin.sum_univ_four, add_assoc, eq_comm] using h3⟩
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨by simpa [Fin.sum_univ_four, smul_smul, eq_comm] using h0,
        by simpa [Fin.sum_univ_four, smul_smul, eq_comm] using h1,
        heq2.mpr h2,
        by simpa [Fin.sum_univ_four, add_assoc, eq_comm] using h3,
        fun i ↦ Fin.elim0 i⟩
  · simp only [ButcherTableau.stageOut_apply, SplitButcherTableau.toButcherTableau_weights,
      Fin.sum_univ_four, tableau4s3pA_weights_apply, Fin.isValue, zero_smul, zero_add, add_zero]
    norm_num
    rw [← smul_add, ← smul_add, smul_smul, mul_one_div, smul_add]

/-- **Counterexample for the literal printed eq. `(8)` (`mpAstep5`)**:
On `E = ℝ`, `f = 0`, `fPert = 0`, `uₙ = 1`, `τ = 2`, the constant stage vector `Y = fun _ ↦ 1`
solves the `4s3pA` stage equations and gives exact readout `1`, whereas the literal printed
eq. `(8)` (`uₙ + (τ / 2) • (Y 1 + Y 3)` with omitted `f`) evaluates to `3 ≠ 1`. -/
theorem tableau4s3pA_printed_step5_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 0
    let fPert : ℝ → ℝ := fun _ ↦ 0
    let uₙ : ℝ := 1
    let τ : ℝ := 2
    let Y : Fin 4 → ℝ := fun _ ↦ 1
    tableau4s3pA.IsSplitStageSolution f fPert τ uₙ Y ∧
      tableau4s3pA.toButcherTableau.stageOut f τ uₙ Y = 1 ∧
      printed4s3pAStep5 τ uₙ Y = 3 ∧
      printed4s3pAStep5 τ uₙ Y ≠ tableau4s3pA.toButcherTableau.stageOut f τ uₙ Y := by
  intro f fPert uₙ τ Y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(tableau4s3pA_stepwise_equiv f fPert τ uₙ Y).1]
    simp [f, fPert, uₙ, τ, Y]
  · rw [(tableau4s3pA_stepwise_equiv f fPert τ uₙ Y).2]
    simp [f, uₙ, τ, Y]
  · simp [uₙ, τ, Y, printed4s3pAStep5_apply]
    norm_num
  · rw [(tableau4s3pA_stepwise_equiv f fPert τ uₙ Y).2]
    simp [f, uₙ, τ, Y, printed4s3pAStep5_apply]

/-- **Method `4s3pA` is not $A$-stable** (`Sections/mixedRK.tex`, Subsection `2.2.1` and
Subsection `2.3`): at `z = (-2000 : ℂ)` (`z.re ≤ 0`), `1 < ‖R_A(-2000)‖`. -/
theorem not_tableau4s3pA_isAStable : ¬ tableau4s3pA.toButcherTableau.IsAStable := by
  intro ha
  have h2000 := (ha (-2000) (by norm_num)).2
  let P := tableau4s3pA.toButcherTableau.stabilityPencil (-2000)
  have hlower : P.IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [P]
  have hdet : P.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular P hlower, Fin.prod_univ_four]
    simp [P]
    norm_num
  let d0 : ℂ := 1 + 2000 * (0.788675134594813 : ℂ)
  let v0 : ℂ := 1 / d0
  let v1 : ℂ := 1 - 2000 * (0.211324865405187 : ℂ) * v0
  let v2 : ℂ := (1 - 2000 * (0.709495523817170 + 0.051944240459852 : ℂ) * v0 -
    2000 * (-0.86531425061942 : ℂ) * v1) / d0
  let v3 : ℂ := 1 - 2000 * (0.705123240545107 : ℂ) * v0 -
    2000 * (0.943370088535775 : ℂ) * v1 - 2000 * (-0.859818194486069 : ℂ) * v2
  let v : Fin 4 → ℂ := ![v0, v1, v2, v3]
  have hPv : P *ᵥ v = 1 := by
    ext i
    fin_cases i <;>
      simp only [P, v, v3, v2, v1, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        ButcherTableau.stabilityPencil_apply, SplitButcherTableau.toButcherTableau_matrix,
        Matrix.add_apply, tableau4s3pA_highMatrix_apply, tableau4s3pA_lowMatrix_apply,
        Matrix.one_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Pi.one_apply] <;>
      dsimp [d0] <;>
      norm_num
  have hinv : P⁻¹ *ᵥ 1 = v := by
    calc
      P⁻¹ *ᵥ 1 = P⁻¹ *ᵥ (P *ᵥ v) := by rw [hPv]
      _ = (P⁻¹ * P) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = 1 *ᵥ v := by rw [Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hdet)]
      _ = v := Matrix.one_mulVec v
  have hR : tableau4s3pA.toButcherTableau.stabilityFunction (-2000) =
      1 + (-2000 : ℂ) * dotProduct tableau4s3pA.toButcherTableau.complexWeights v := by
    rw [ButcherTableau.stabilityFunction_of_det_ne_zero _ hdet]
    dsimp [P] at hinv
    rw [hinv]
  rw [hR] at h2000
  have hval : (1 + (-2000 : ℂ) * dotProduct tableau4s3pA.toButcherTableau.complexWeights v).re <
      -1 := by
    simp only [v, v3, v2, v1, v0, d0, dotProduct, Fin.sum_univ_four,
      ButcherTableau.complexWeights_apply, SplitButcherTableau.toButcherTableau_weights,
      tableau4s3pA_weights_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hre : ‖1 + (-2000 : ℂ) * dotProduct tableau4s3pA.toButcherTableau.complexWeights v‖ ≥
      |(1 + (-2000 : ℂ) * dotProduct tableau4s3pA.toButcherTableau.complexWeights v).re| :=
    Complex.abs_re_le_norm _
  have habs : 1 <
      |(1 + (-2000 : ℂ) * dotProduct tableau4s3pA.toButcherTableau.complexWeights v).re| := by
    rw [abs_of_neg (by linarith)]
    linarith
  linarith

end Method4s3pA

end Papers.arxiv_2412_16638
