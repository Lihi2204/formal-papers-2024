module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Zhonghua Qiao, Cheng Wang, Nan
   Zheng, "Global-in-time energy stability analysis for the exponential time differencing
   Runge-Kutta scheme for the phase field crystal equation", arXiv:2406.06272,
   https://arxiv.org/abs/2406.06272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06272.DiscreteSobolev
public import Papers.arxiv_2406_06272.ETDRK2Scheme

/-!
# Preliminary $H_h^2$ and $\ell^\infty$ Estimates for the Intermediate Stage $\tilde{u}^{n+1}$

Formalizes Section 3.1 (`\eqref{a priori-3}`–`\eqref{a priori-6}`, `\eqref{tilde u-H2-1-1}`–
`\eqref{tilde u-H2-17-2}`, `\eqref{condition-tau-1}`, `\eqref{a priori-6-2}`) of Xiao Li,
Zhonghua Qiao, Cheng Wang, and Nan Zheng, *Global-in-time energy stability analysis for the
exponential time differencing Runge--Kutta scheme for the phase field crystal equation*
(`arXiv:2406.06272`).

## Main declarations

* `Papers.arxiv_2406_06272.tildeC2`, `Papers.arxiv_2406_06272.tildeC3`,
  `Papers.arxiv_2406_06272.tildeC4`, `Papers.arxiv_2406_06272.tildeC5`,
  `Papers.arxiv_2406_06272.tildeC6`: $\kappa$-independent *a priori* bound constants
  $\tilde{C}_2, \tilde{C}_3, \tilde{C}_4, \tilde{C}_5, \tilde{C}_6$.
* `Papers.arxiv_2406_06272.prev_linf_le_tildeC2`,
  `Papers.arxiv_2406_06272.prev_cubic_grad_le_tildeC3`: previous-step bounds
  $\|u^n\|_\infty \le \tilde{C}_2$ and $\|\nabla_h((u^n)^3)\|_2 \le \tilde{C}_3$.
* `Papers.arxiv_2406_06272.stage1_substage1_identity`,
  `Papers.arxiv_2406_06272.stage1_lapH_ineq`,
  `Papers.arxiv_2406_06272.stage1_h2_dissipation`: Stage 1 $H_h^2$ dissipation inequality
  (`\eqref{tilde u-H2-15}`).
* `Papers.arxiv_2406_06272.stage1_lapH_bound`, `Papers.arxiv_2406_06272.stage1_linf_bound`,
  `Papers.arxiv_2406_06272.stage1_cubic_grad_bound`,
  `Papers.arxiv_2406_06272.stage1_diff_dissipation_bound`: rough bounds
  $\|\Delta_h \tilde{u}^{n+1}\|_2 \le \tilde{C}_4$, $\|\tilde{u}^{n+1}\|_\infty \le \tilde{C}_5$,
  $\|\nabla_h((\tilde{u}^{n+1})^3)\|_2 \le \tilde{C}_6$, and
  $(\kappa - 1)\tau \|G^{(0)}_h \nabla_h \Delta_h(\tilde{u}^{n+1} - u^n)\|_2^2 \le
  2\tilde{C}_1^2 + 1$.

## Source correspondence

* `draft1.tex` (Section 3, Section 3.1):
  * `\eqref{a priori-3}`, `\eqref{a priori-4}`: `tildeC2`, `tildeC3`, `prev_linf_le_tildeC2`,
    `prev_cubic_grad_le_tildeC3`.
  * `\eqref{tilde u-H2-5}`: `stage1_substage1_identity`.
  * `\eqref{tilde u-H2-10-2}`: `stage1_lapH_ineq`.
  * `\eqref{tilde u-H2-15}`: `stage1_h2_dissipation`.
  * `\eqref{condition-tau-1}`, `\eqref{tilde u-H2-17-2}`: `tildeC4`, `stage1_lapH_bound`.
  * `\eqref{a priori-5}`, `\eqref{a priori-6}`: `tildeC5`, `tildeC6`, `stage1_linf_bound`,
    `stage1_cubic_grad_bound`.
  * `\eqref{a priori-6-2}`: `stage1_diff_dissipation_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix ZMod

namespace Papers.arxiv_2406_06272

/-! ### 1. Operator Linearity, Commutation, and Spectral Contractions -/

section OperatorHelpers

variable {N : ℕ} [NeZero N]

lemma opGh0_lapH {L κ τ : ℝ} (hL : 0 < L) (f : GridFun N) :
    opGh0 L κ τ N (lapH (meshSize L N) f) = lapH (meshSize L N) (opGh0 L κ τ N f) := by
  have heven0 : ∀ k : GridIdx N,
      Real.sqrt (phi1 (τ * stabEig3D L κ N (-k))) =
        Real.sqrt (phi1 (τ * stabEig3D L κ N k)) := fun k ↦ by
    rw [stabEig3D_neg hL]
  rw [opGh0_def]
  exact (lapH_spectralOp3D hL heven0 f).symm

lemma opGh0_lapH2 {L κ τ : ℝ} (hL : 0 < L) (f : GridFun N) :
    opGh0 L κ τ N (lapH2 (meshSize L N) f) = lapH2 (meshSize L N) (opGh0 L κ τ N f) := by
  rw [lapH2_def, lapH2_def, opGh0_lapH hL, opGh0_lapH hL]

lemma opGh3_lapH {L κ τ : ℝ} (hL : 0 < L) (f : GridFun N) :
    opGh3 L κ τ N (lapH (meshSize L N) f) = lapH (meshSize L N) (opGh3 L κ τ N f) := by
  have heven3 : ∀ k : GridIdx N,
      Real.sqrt (phi2 (τ * stabEig3D L κ N (-k))) =
        Real.sqrt (phi2 (τ * stabEig3D L κ N k)) := fun k ↦ by
    rw [stabEig3D_neg hL]
  rw [opGh3_def]
  exact (lapH_spectralOp3D hL heven3 f).symm

lemma opGh4_lapH {L κ τ : ℝ} (hL : 0 < L) (f : GridFun N) :
    opGh4 L κ τ N (lapH (meshSize L N) f) = lapH (meshSize L N) (opGh4 L κ τ N f) := by
  have heven4 : ∀ k : GridIdx N,
      Real.sqrt (phiRatio21 (τ * stabEig3D L κ N (-k))) =
        Real.sqrt (phiRatio21 (τ * stabEig3D L κ N k)) := fun k ↦ by
    rw [stabEig3D_neg hL]
  rw [opGh4_def]
  exact (lapH_spectralOp3D hL heven4 f).symm

lemma gradNorm2H_opGh0_le {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (f : GridFun N) :
    gradNorm2H (meshSize L N) (opGh0 L κ τ N f) ≤ gradNorm2H (meshSize L N) f := by
  rw [← sq_le_sq₀ (gradNorm2H_nonneg _ _) (gradNorm2H_nonneg _ _),
    gradNorm2H_sq_eq_sum_dft3D hL, gradNorm2H_sq_eq_sum_dft3D hL]
  have heven0 : ∀ k : GridIdx N,
      Real.sqrt (phi1 (τ * stabEig3D L κ N (-k))) =
        Real.sqrt (phi1 (τ * stabEig3D L κ N k)) := fun k ↦ by
    rw [stabEig3D_neg hL]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (pow_nonneg hL.le 3)
  rw [opGh0_def, dft3D_spectralOp3D heven0, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]
  have hx : 0 ≤ τ * stabEig3D L κ N k := mul_nonneg hτ (stabEig3D_nonneg hκ k)
  rw [Real.sq_sqrt (phi1_pos hx).le]
  have h1 : phi1 (τ * stabEig3D L κ N k) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 ≤
      1 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (phi1_le_one hx) (sq_nonneg _)
  calc lapEig3D L N k * (phi1 (τ * stabEig3D L κ N k) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2)
      ≤ lapEig3D L N k * (1 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (lapEig3D_nonneg L k)
    _ = lapEig3D L N k * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by ring

lemma gradNorm2H_opGh3_opGh4_le {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (f : GridFun N) :
    gradNorm2H (meshSize L N) (opGh3 L κ τ N (opGh4 L κ τ N f)) ≤
      (1 / Real.sqrt 2) * gradNorm2H (meshSize L N) f := by
  rw [← sq_le_sq₀ (gradNorm2H_nonneg _ _) (mul_nonneg (by positivity) (gradNorm2H_nonneg _ _)),
    mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    gradNorm2H_sq_eq_sum_dft3D hL, gradNorm2H_sq_eq_sum_dft3D hL,
    mul_left_comm (1 / 2 : ℝ) (L ^ 3)]
  conv_rhs => rw [Finset.mul_sum]
  have heven3 : ∀ k : GridIdx N,
      Real.sqrt (phi2 (τ * stabEig3D L κ N (-k))) =
        Real.sqrt (phi2 (τ * stabEig3D L κ N k)) := fun k ↦ by
    rw [stabEig3D_neg hL]
  have heven4 : ∀ k : GridIdx N,
      Real.sqrt (phiRatio21 (τ * stabEig3D L κ N (-k))) =
        Real.sqrt (phiRatio21 (τ * stabEig3D L κ N k)) := fun k ↦ by
    rw [stabEig3D_neg hL]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (pow_nonneg hL.le 3)
  rw [opGh3_def, opGh4_def, dft3D_spectralOp3D heven3, dft3D_spectralOp3D heven4, norm_mul,
    norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs]
  have hx : 0 ≤ τ * stabEig3D L κ N k := mul_nonneg hτ (stabEig3D_nonneg hκ k)
  rw [Real.sq_sqrt (phi2_pos hx).le, Real.sq_sqrt (phiRatio21_pos hx).le]
  have h1 : phi2 (τ * stabEig3D L κ N k) *
      (phiRatio21 (τ * stabEig3D L κ N k) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2) ≤
      (1 / 2) * (1 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2) :=
    mul_le_mul (phi2_le_half hx)
      ((mul_le_of_le_one_left (sq_nonneg _) (phiRatio21_le_one hx)).trans_eq (one_mul _).symm)
      (mul_nonneg (phiRatio21_pos hx).le (sq_nonneg _)) (by norm_num)
  calc lapEig3D L N k * (phi2 (τ * stabEig3D L κ N k) *
          (phiRatio21 (τ * stabEig3D L κ N k) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2))
      ≤ lapEig3D L N k * ((1 / 2) * (1 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (lapEig3D_nonneg L k)
    _ = 1 / 2 * (lapEig3D L N k * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2) := by ring

lemma abs_vecInnerH_gradH_le {h : ℝ} (hh : 0 ≤ h) (f g : GridFun N) :
    |vecInnerH h (gradH h f) (gradH h g)| ≤ gradNorm2H h f * gradNorm2H h g := by
  rw [← sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (gradNorm2H_nonneg h f) (gradNorm2H_nonneg h g)),
    sq_abs, mul_pow, gradNorm2H_sq hh, gradNorm2H_sq hh, vecInnerH_eq_sum_innerH,
    gradH_def, gradH_def]
  dsimp only
  have hx := abs_innerH_le_norm2H_mul_norm2H hh (diffX h f) (diffX h g)
  have hy := abs_innerH_le_norm2H_mul_norm2H hh (diffY h f) (diffY h g)
  have hz := abs_innerH_le_norm2H_mul_norm2H hh (diffZ h f) (diffZ h g)
  set a := innerH h (diffX h f) (diffX h g)
  set b := innerH h (diffY h f) (diffY h g)
  set c := innerH h (diffZ h f) (diffZ h g)
  have htri : |a + b + c| ≤
      norm2H h (diffX h f) * norm2H h (diffX h g) +
        norm2H h (diffY h f) * norm2H h (diffY h g) +
        norm2H h (diffZ h f) * norm2H h (diffZ h g) :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz)
  have hsq_le : (a + b + c) ^ 2 ≤
      (norm2H h (diffX h f) * norm2H h (diffX h g) +
        norm2H h (diffY h f) * norm2H h (diffY h g) +
        norm2H h (diffZ h f) * norm2H h (diffZ h g)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  nlinarith [sq_nonneg (norm2H h (diffX h f) * norm2H h (diffY h g) -
      norm2H h (diffY h f) * norm2H h (diffX h g)),
    sq_nonneg (norm2H h (diffX h f) * norm2H h (diffZ h g) -
      norm2H h (diffZ h f) * norm2H h (diffX h g)),
    sq_nonneg (norm2H h (diffY h f) * norm2H h (diffZ h g) -
      norm2H h (diffZ h f) * norm2H h (diffY h g))]

lemma innerH_opGh_lapH_lapH2_eq {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (f g : GridFun N) :
    innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) f)) (lapH2 (meshSize L N) g) =
      -vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh0 L κ τ N f))
        (gradH (meshSize L N) (lapH2 (meshSize L N) (opGh0 L κ τ N g))) := by
  have hsymm : innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) f))
      (lapH2 (meshSize L N) g) =
      innerH (meshSize L N) (lapH (meshSize L N) f)
        (opGh L κ τ N (lapH2 (meshSize L N) g)) := by
    rw [innerH_comm (meshSize L N), innerH_opGh_eq hL hκ hτ,
      innerH_comm (meshSize L N), ← innerH_opGh_eq hL hκ hτ]
  rw [hsymm, innerH_opGh_eq hL hκ hτ, opGh0_lapH hL, opGh0_lapH2 hL, innerH_lapH_lapH2]

lemma innerH_opGh_lapH_lapH2_self_eq {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (f g : GridFun N) :
    innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) f)) (lapH2 (meshSize L N) g) =
      -vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) f)))
        (gradH (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) g))) := by
  have hsymm : innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) f))
      (lapH2 (meshSize L N) g) =
      innerH (meshSize L N) (lapH (meshSize L N) f)
        (opGh L κ τ N (lapH2 (meshSize L N) g)) := by
    rw [innerH_comm (meshSize L N), innerH_opGh_eq hL hκ hτ,
      innerH_comm (meshSize L N), ← innerH_opGh_eq hL hκ hτ]
  calc innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) f)) (lapH2 (meshSize L N) g)
      = innerH (meshSize L N) (lapH (meshSize L N) f)
          (opGh L κ τ N (lapH2 (meshSize L N) g)) := hsymm
    _ = innerH (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) f))
          (opGh0 L κ τ N (lapH2 (meshSize L N) g)) := innerH_opGh_eq hL hκ hτ _ _
    _ = innerH (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) f))
          (lapH2 (meshSize L N) (opGh0 L κ τ N g)) := by rw [opGh0_lapH2 hL]
    _ = -vecInnerH (meshSize L N)
          (gradH (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) f)))
          (gradH (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) g))) := by
        rw [lapH2_def, ← opGh0_lapH hL g, innerH_lapH]

lemma innerH_opGh1_lapH_lapH2_eq {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (f g : GridFun N) :
    innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) f)) (lapH2 (meshSize L N) g) =
      -vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh3 L κ τ N (opGh4 L κ τ N f)))
        (gradH (meshSize L N) (lapH2 (meshSize L N) (opGh0 L κ τ N g))) := by
  rw [innerH_comm (meshSize L N), innerH_opGh1_eq hL hκ hτ, opGh4_lapH hL, opGh3_lapH hL,
    opGh0_lapH2 hL, innerH_comm (meshSize L N), innerH_lapH_lapH2]

lemma innerH_opGh1_lapH_lapH2_gh3_eq {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (f g : GridFun N) :
    innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) f)) (lapH2 (meshSize L N) g) =
      -vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh3 L κ τ N (lapH (meshSize L N) f)))
        (gradH (meshSize L N) (opGh3 L κ τ N (lapH (meshSize L N) g))) := by
  have hop3_lap2 : opGh3 L κ τ N (lapH2 (meshSize L N) g) =
      lapH2 (meshSize L N) (opGh3 L κ τ N g) := by
    rw [lapH2_def, lapH2_def, opGh3_lapH hL, opGh3_lapH hL]
  calc innerH (meshSize L N) (opGh1 L κ τ N (lapH (meshSize L N) f)) (lapH2 (meshSize L N) g)
      = innerH (meshSize L N) (lapH2 (meshSize L N) g)
          (opGh1 L κ τ N (lapH (meshSize L N) f)) := innerH_comm _ _ _
    _ = innerH (meshSize L N) (opGh3 L κ τ N (lapH2 (meshSize L N) g))
          (opGh3 L κ τ N (lapH (meshSize L N) f)) := innerH_opGh1_eq_gh3 hL hκ hτ _ _
    _ = innerH (meshSize L N) (opGh3 L κ τ N (lapH (meshSize L N) f))
          (lapH2 (meshSize L N) (opGh3 L κ τ N g)) := by
        rw [hop3_lap2, innerH_comm]
    _ = -vecInnerH (meshSize L N)
          (gradH (meshSize L N) (opGh3 L κ τ N (lapH (meshSize L N) f)))
          (gradH (meshSize L N) (opGh3 L κ τ N (lapH (meshSize L N) g))) := by
        rw [lapH2_def, ← opGh3_lapH hL g, innerH_lapH]

end OperatorHelpers

/-! ### 2. A Priori Constants $\tilde{C}_2, \tilde{C}_3, \tilde{C}_4, \tilde{C}_5, \tilde{C}_6$ -/

section Stage1Constants

/-- $\tilde{C}_2 := C_2 (|\beta_0| + \tilde{C}_1)$ from Equation (3.3a) (`\eqref{a priori-3}`). -/
noncomputable def tildeC2 (L C1 β0 : ℝ) : ℝ :=
  sobolevConstC2 L * (|β0| + C1)

/-- $\tilde{C}_3 := 3 \tilde{C}_2^2 C_3 \tilde{C}_1$ from Equation (3.3b)
(`\eqref{a priori-4}`). -/
noncomputable def tildeC3 (L C1 β0 : ℝ) : ℝ :=
  3 * tildeC2 L C1 β0 ^ 2 * poincareConstC3 L * C1

/-- $\tilde{C}_4 := \sqrt{2 \tilde{C}_1^2 + 1}$ from Equation (3.18)
(`\eqref{tilde u-H2-17-2}`). -/
noncomputable def tildeC4 (C1 : ℝ) : ℝ :=
  Real.sqrt (2 * C1 ^ 2 + 1)

/-- $\tilde{C}_5 := C_2 (|\beta_0| + \tilde{C}_4)$ from Equation (3.19) (`\eqref{a priori-5}`). -/
noncomputable def tildeC5 (L C1 β0 : ℝ) : ℝ :=
  sobolevConstC2 L * (|β0| + tildeC4 C1)

/-- $\tilde{C}_6 := 3 \tilde{C}_5^2 C_3 \tilde{C}_4$ from Equation (3.20)
(`\eqref{a priori-6}`). -/
noncomputable def tildeC6 (L C1 β0 : ℝ) : ℝ :=
  3 * tildeC5 L C1 β0 ^ 2 * poincareConstC3 L * tildeC4 C1

lemma tildeC2_def (L C1 β0 : ℝ) : tildeC2 L C1 β0 = sobolevConstC2 L * (|β0| + C1) := rfl

lemma tildeC4_def (C1 : ℝ) : tildeC4 C1 = Real.sqrt (2 * C1 ^ 2 + 1) := rfl

lemma tildeC5_def (L C1 β0 : ℝ) : tildeC5 L C1 β0 = sobolevConstC2 L * (|β0| + tildeC4 C1) := rfl

lemma tildeC2_nonneg {L C1 : ℝ} (hC1 : 0 ≤ C1) (β0 : ℝ) : 0 ≤ tildeC2 L C1 β0 := by
  dsimp [tildeC2]
  have h1 : 0 ≤ sobolevConstC2 L := (zero_le_one).trans (one_le_sobolevConstC2 L)
  positivity

lemma tildeC3_nonneg {L C1 : ℝ} (hL : 0 < L) (hC1 : 0 ≤ C1) (β0 : ℝ) : 0 ≤ tildeC3 L C1 β0 := by
  dsimp [tildeC3]
  have hC3 : 0 < poincareConstC3 L := poincareConstC3_pos hL
  positivity

lemma tildeC4_nonneg (C1 : ℝ) : 0 ≤ tildeC4 C1 :=
  Real.sqrt_nonneg _

lemma le_tildeC4 {C1 : ℝ} (hC1 : 0 ≤ C1) : C1 ≤ tildeC4 C1 := by
  rw [← sq_le_sq₀ hC1 (tildeC4_nonneg C1)]
  dsimp [tildeC4]
  rw [Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg C1]

lemma tildeC2_le_tildeC5 {L C1 : ℝ} (hC1 : 0 ≤ C1) (β0 : ℝ) :
    tildeC2 L C1 β0 ≤ tildeC5 L C1 β0 := by
  dsimp [tildeC2, tildeC5]
  have h1 : 0 ≤ sobolevConstC2 L := (zero_le_one).trans (one_le_sobolevConstC2 L)
  exact mul_le_mul_of_nonneg_left (by linarith [le_tildeC4 hC1]) h1

lemma tildeC5_nonneg (L C1 β0 : ℝ) : 0 ≤ tildeC5 L C1 β0 := by
  dsimp [tildeC5]
  have h1 : 0 ≤ sobolevConstC2 L := (zero_le_one).trans (one_le_sobolevConstC2 L)
  have h2 := tildeC4_nonneg C1
  positivity

lemma tildeC6_nonneg {L : ℝ} (hL : 0 < L) (C1 β0 : ℝ) : 0 ≤ tildeC6 L C1 β0 := by
  dsimp [tildeC6]
  have hC3 : 0 < poincareConstC3 L := poincareConstC3_pos hL
  have h1 := tildeC4_nonneg C1
  positivity

end Stage1Constants

/-! ### 3. Rough $H_h^2$ and $\ell^\infty$ Estimates for $\tilde{u}^{n+1}$ (Section 3.1) -/

section Stage1Estimates

variable {N : ℕ} [NeZero N]

/-- **Equation (3.3a)** (`\eqref{a priori-3}`):
$\|u^n\|_\infty \le C_2 (|\overline{u^n}| + \|\Delta_h u^n\|_2) \le \tilde{C}_2$. -/
theorem prev_linf_le_tildeC2 {L C1 β0 : ℝ} (hL : 0 < L) {u : GridFun N}
    (hmean : |meanH N u| ≤ |β0|)
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1) :
    normInfH N u ≤ tildeC2 L C1 β0 := by
  have hC2 : 0 ≤ sobolevConstC2 L := (zero_le_one).trans (one_le_sobolevConstC2 L)
  calc normInfH N u
      ≤ sobolevConstC2 L * (|meanH N u| + norm2H (meshSize L N) (lapH (meshSize L N) u)) :=
        lem2_linf_bound hL u
    _ ≤ sobolevConstC2 L * (|β0| + C1) :=
        mul_le_mul_of_nonneg_left (add_le_add hmean hlap) hC2
    _ = tildeC2 L C1 β0 := rfl

/-- **Equation (3.3b)** (`\eqref{a priori-4}`):
$\|\nabla_h((u^n)^3)\|_2 \le 3 \|u^n\|_\infty^2 C_3 \|\Delta_h u^n\|_2 \le \tilde{C}_3$. -/
theorem prev_cubic_grad_le_tildeC3 {L C1 β0 : ℝ} (hL : 0 < L) {u : GridFun N}
    (hu_inf : normInfH N u ≤ tildeC2 L C1 β0)
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1) :
    gradNorm2H (meshSize L N) (fun p ↦ u p ^ 3) ≤ tildeC3 L C1 β0 := by
  have hC3 : 0 ≤ poincareConstC3 L := (poincareConstC3_pos hL).le
  have hgrad : gradNorm2H (meshSize L N) u ≤ poincareConstC3 L * C1 :=
    (lem2_grad_lap_bound hL u).trans (mul_le_mul_of_nonneg_left hlap hC3)
  have hsq : normInfH N u ^ 2 ≤ tildeC2 L C1 β0 ^ 2 :=
    pow_le_pow_left₀ (normInfH_nonneg u) hu_inf 2
  calc gradNorm2H (meshSize L N) (fun p ↦ u p ^ 3)
      ≤ 3 * normInfH N u ^ 2 * gradNorm2H (meshSize L N) u :=
        lem2_cubic_grad_bound (meshSize_nonneg N hL.le) u
    _ ≤ 3 * tildeC2 L C1 β0 ^ 2 * (poincareConstC3 L * C1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hgrad
          (gradNorm2H_nonneg _ _) (by positivity)
    _ = tildeC3 L C1 β0 := by dsimp [tildeC3]; ring

/-- **Equation (3.9)** (`\eqref{tilde u-H2-5}`):
$\|\Delta_h u^{n+1,*}\|_2^2 - \|\Delta_h u^n\|_2^2 +
\tau(\|G^{(5)}_h u^n\|_2^2 + \langle G_h L_\kappa u^n, \Delta_h^2 u^{n+1,*} \rangle) = 0$. -/
theorem stage1_substage1_identity {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (u : GridFun N) :
    let ustar := expNegTauLKappa L κ τ N u
    norm2H (meshSize L N) (lapH (meshSize L N) ustar) ^ 2 -
      norm2H (meshSize L N) (lapH (meshSize L N) u) ^ 2 +
      τ * (norm2H (meshSize L N) (opGh5 L κ τ N u) ^ 2 +
        innerH (meshSize L N) (opGh L κ τ N (opLKappa (meshSize L N) κ u))
          (lapH2 (meshSize L N) ustar)) = 0 := by
  intro ustar
  have hh : 0 ≤ meshSize L N := meshSize_nonneg N hL.le
  have hsub : ustar - u = (-τ) • opGh L κ τ N (opLKappa (meshSize L N) κ u) :=
    expNegTauLKappa_sub_self hL u
  have h1 : innerH (meshSize L N) (ustar - u) (lapH2 (meshSize L N) (ustar + u)) =
      norm2H (meshSize L N) (lapH (meshSize L N) ustar) ^ 2 -
        norm2H (meshSize L N) (lapH (meshSize L N) u) ^ 2 := by
    rw [innerH_lapH2, lapH_sub, lapH_add, innerH_sub_left, innerH_add_right, innerH_add_right,
      ← norm2H_sq hh, ← norm2H_sq hh, innerH_comm (meshSize L N) (lapH _ u)]
    ring
  have h2 : innerH (meshSize L N) (ustar - u) (lapH2 (meshSize L N) (ustar + u)) =
      -τ * (innerH (meshSize L N) (opGh L κ τ N (opLKappa (meshSize L N) κ u))
          (lapH2 (meshSize L N) ustar) +
        norm2H (meshSize L N) (opGh5 L κ τ N u) ^ 2) := by
    rw [hsub, innerH_smul_left, lapH2_add, innerH_add_right,
      prop1_gh_lkappa_lapH2_eq hL hκ hτ]
  linarith

/-- **Equation (3.13)** (`\eqref{tilde u-H2-10-2}`):
$\|\Delta_h \tilde{u}^{n+1}\|_2^2 - \|\Delta_h u^n\|_2^2 +
\tau(\|G^{(5)}_h u^n\|_2^2 + \|G^{(5)}_h \tilde{u}^{n+1}\|_2^2) \le
2\tau \langle G_h f_\kappa(u^n), \Delta_h^2 \tilde{u}^{n+1} \rangle$. -/
theorem stage1_lapH_ineq {L ε κ τ : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hτ : 0 < τ)
    (u : GridFun N) :
    let utilde := etdrk2Stage1 L ε κ τ N u
    norm2H (meshSize L N) (lapH (meshSize L N) utilde) ^ 2 -
      norm2H (meshSize L N) (lapH (meshSize L N) u) ^ 2 +
      τ * (norm2H (meshSize L N) (opGh5 L κ τ N u) ^ 2 +
        norm2H (meshSize L N) (opGh5 L κ τ N utilde) ^ 2) ≤
      2 * τ * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
        (lapH2 (meshSize L N) utilde) := by
  intro utilde
  have hh : 0 ≤ meshSize L N := meshSize_nonneg N hL.le
  set ustar := expNegTauLKappa L κ τ N u
  have hsub1 := stage1_substage1_identity (κ := κ) (τ := τ) hL hκ.le hτ u
  dsimp only at hsub1
  have hsub2 : utilde - ustar = τ • opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u) :=
    etdrk2Stage1_sub_expNeg L ε κ τ u
  have hinner2 : 2 * innerH (meshSize L N) (utilde - ustar) (lapH2 (meshSize L N) utilde) =
      norm2H (meshSize L N) (lapH (meshSize L N) utilde) ^ 2 -
        norm2H (meshSize L N) (lapH (meshSize L N) ustar) ^ 2 +
        norm2H (meshSize L N) (lapH (meshSize L N) (utilde - ustar)) ^ 2 := by
    rw [innerH_lapH2, lapH_sub, innerH_sub_left, norm2H_sub_sq hh, ← norm2H_sq hh,
      innerH_comm (meshSize L N) (lapH _ ustar)]
    ring
  have hrhs2 : 2 * innerH (meshSize L N) (utilde - ustar) (lapH2 (meshSize L N) utilde) =
      2 * τ * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
        (lapH2 (meshSize L N) utilde) := by
    rw [hsub2, innerH_smul_left]
    ring
  have hprop2 := prop2_two_state_bound (κ := κ) (τ := τ) hL hκ hτ u utilde
  linarith

/-- **Equation (3.17)** (`\eqref{tilde u-H2-15}`):
Stage 1 $H_h^2$ energy-dissipation estimate for $0 < \varepsilon \le 1$ and $\kappa \ge 1$. -/
theorem stage1_h2_dissipation {L ε κ τ C1 β0 : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hκ : 1 ≤ κ) (hτ : 0 < τ) {u : GridFun N}
    (hmean : |meanH N u| ≤ |β0|)
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1) :
    let utilde := etdrk2Stage1 L ε κ τ N u
    norm2H (meshSize L N) (lapH (meshSize L N) utilde) ^ 2 -
      norm2H (meshSize L N) (lapH (meshSize L N) u) ^ 2 +
      (τ / 2) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) u)) ^ 2 +
      (τ / 8) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) utilde)) ^ 2 +
      (κ - 1) * τ *
        gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (utilde - u))) ^ 2 ≤
      8 * τ * tildeC3 L C1 β0 ^ 2 + 16 * τ * poincareConstC3 L ^ 2 * C1 ^ 2 := by
  intro utilde
  have hh : 0 ≤ meshSize L N := meshSize_nonneg N hL.le
  have hκpos : 0 < κ := by linarith
  have h10 := stage1_lapH_ineq (ε := ε) hL hκpos hτ u
  dsimp only at h10
  have hcoerc_u := prop1_coercivity (τ := τ) hL hκ hτ u
  rw [prop1_gh_lkappa_lapH2_eq hL hκpos.le hτ] at hcoerc_u
  have hcoerc_ut := prop1_coercivity (τ := τ) hL hκ hτ utilde
  rw [prop1_gh_lkappa_lapH2_eq hL hκpos.le hτ] at hcoerc_ut
  have hf_decomp : nonlinFKappa (meshSize L N) ε κ u =
      lapH (meshSize L N) (fun p ↦ u p ^ 3) -
        ((1 + ε) • lapH (meshSize L N) u + (κ - 1) • lapH (meshSize L N) u) := by
    ext p
    simp only [nonlinFKappa_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hinner_split :
      2 * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
        (lapH2 (meshSize L N) utilde) =
      2 * innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) (fun p ↦ u p ^ 3)))
          (lapH2 (meshSize L N) utilde) -
        2 * (1 + ε) * innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) u))
          (lapH2 (meshSize L N) utilde) -
        2 * (κ - 1) * innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) u))
          (lapH2 (meshSize L N) utilde) := by
    rw [opGh_def, hf_decomp, spectralOp3D_sub, spectralOp3D_add, spectralOp3D_smul,
      spectralOp3D_smul, innerH_sub_left, innerH_add_left, innerH_smul_left, innerH_smul_left]
    ring
  have hu_inf : normInfH N u ≤ tildeC2 L C1 β0 := prev_linf_le_tildeC2 hL hmean hlap
  have hcub : gradNorm2H (meshSize L N) (fun p ↦ u p ^ 3) ≤ tildeC3 L C1 β0 :=
    prev_cubic_grad_le_tildeC3 hL hu_inf hlap
  have hb1 :
      2 * innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) (fun p ↦ u p ^ 3)))
        (lapH2 (meshSize L N) utilde) ≤
      8 * tildeC3 L C1 β0 ^ 2 +
        (1 / 8) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) utilde)) ^ 2 := by
    rw [innerH_opGh_lapH_lapH2_eq hL hκpos.le hτ.le, ← opGh0_lapH2 hL]
    set A := gradNorm2H (meshSize L N) (opGh0 L κ τ N (fun p ↦ u p ^ 3))
    set B := gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) utilde))
    have hA_le : A ≤ tildeC3 L C1 β0 :=
      (gradNorm2H_opGh0_le hL hκpos.le hτ.le _).trans hcub
    have hA_nonneg : 0 ≤ A := gradNorm2H_nonneg _ _
    have hB_nonneg : 0 ≤ B := gradNorm2H_nonneg _ _
    have hcs : -vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh0 L κ τ N (fun p ↦ u p ^ 3)))
        (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) utilde))) ≤ A * B :=
      (neg_le_abs _).trans (abs_vecInnerH_gradH_le hh _ _)
    have hA2 : A ^ 2 ≤ tildeC3 L C1 β0 ^ 2 := pow_le_pow_left₀ hA_nonneg hA_le 2
    nlinarith [sq_nonneg (4 * A - (1 / 2) * B)]
  have hb2 :
      -2 * (1 + ε) * innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) u))
        (lapH2 (meshSize L N) utilde) ≤
      16 * poincareConstC3 L ^ 2 * C1 ^ 2 +
        (1 / 4) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) utilde)) ^ 2 := by
    rw [innerH_opGh_lapH_lapH2_eq hL hκpos.le hτ.le, ← opGh0_lapH2 hL]
    set A := gradNorm2H (meshSize L N) (opGh0 L κ τ N u)
    set B := gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) utilde))
    have hC3 : 0 ≤ poincareConstC3 L := (poincareConstC3_pos hL).le
    have hA_le : A ≤ poincareConstC3 L * C1 :=
      (gradNorm2H_opGh0_le hL hκpos.le hτ.le u).trans
        ((lem2_grad_lap_bound hL u).trans (mul_le_mul_of_nonneg_left hlap hC3))
    have hA_nonneg : 0 ≤ A := gradNorm2H_nonneg _ _
    have hB_nonneg : 0 ≤ B := gradNorm2H_nonneg _ _
    have hcs : |vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh0 L κ τ N u))
        (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) utilde)))| ≤ A * B :=
      abs_vecInnerH_gradH_le hh _ _
    have hvec_le : vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh0 L κ τ N u))
        (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) utilde))) ≤ A * B :=
      (le_abs_self _).trans hcs
    have hA2 : A ^ 2 ≤ (poincareConstC3 L * C1) ^ 2 := pow_le_pow_left₀ hA_nonneg hA_le 2
    have heps_nonneg : 0 ≤ 1 + ε := by linarith
    have heps_le : 1 + ε ≤ 2 := by linarith
    have hvec_prod : (1 + ε) * vecInnerH (meshSize L N)
        (gradH (meshSize L N) (opGh0 L κ τ N u))
        (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) utilde))) ≤
        2 * (A * B) := by
      calc (1 + ε) * vecInnerH (meshSize L N)
            (gradH (meshSize L N) (opGh0 L κ τ N u))
            (gradH (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) utilde)))
          ≤ (1 + ε) * (A * B) := mul_le_mul_of_nonneg_left hvec_le heps_nonneg
        _ ≤ 2 * (A * B) := mul_le_mul_of_nonneg_right heps_le (mul_nonneg hA_nonneg hB_nonneg)
    nlinarith [sq_nonneg (4 * A - (1 / 2) * B)]
  have hb3 :
      -2 * (κ - 1) * innerH (meshSize L N) (opGh L κ τ N (lapH (meshSize L N) u))
        (lapH2 (meshSize L N) utilde) =
      (κ - 1) * (gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) u)) ^ 2 +
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) utilde)) ^ 2) -
        (κ - 1) *
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (utilde - u))) ^ 2 := by
    rw [innerH_opGh_lapH_lapH2_self_eq hL hκpos.le hτ.le]
    set U := opGh0 L κ τ N (lapH (meshSize L N) u)
    set Util := opGh0 L κ τ N (lapH (meshSize L N) utilde)
    have hdiff_op : opGh0 L κ τ N (lapH (meshSize L N) (utilde - u)) = Util - U := by
      dsimp [Util, U]
      rw [opGh0_def, lapH_sub, spectralOp3D_sub]
    rw [hdiff_op]
    have hpolar :
        2 * vecInnerH (meshSize L N) (gradH (meshSize L N) U) (gradH (meshSize L N) Util) =
          gradNorm2H (meshSize L N) U ^ 2 + gradNorm2H (meshSize L N) Util ^ 2 -
            gradNorm2H (meshSize L N) (Util - U) ^ 2 := by
      have h1 : gradNorm2H (meshSize L N) (Util - U) ^ 2 =
          -innerH (meshSize L N) (Util - U) (lapH (meshSize L N) (Util - U)) := by
        rw [innerH_lapH_self hh, neg_neg]
      have h2 : -innerH (meshSize L N) (Util - U) (lapH (meshSize L N) (Util - U)) =
          gradNorm2H (meshSize L N) Util ^ 2 -
            2 * vecInnerH (meshSize L N) (gradH (meshSize L N) U) (gradH (meshSize L N) Util) +
            gradNorm2H (meshSize L N) U ^ 2 := by
        rw [lapH_sub, innerH_sub_left, innerH_sub_right, innerH_sub_right,
          innerH_lapH_self hh, innerH_lapH_self hh,
          innerH_lapH_symm (meshSize L N) U Util,
          innerH_comm (meshSize L N) Util (lapH (meshSize L N) U),
          ← innerH_lapH_symm (meshSize L N) U Util,
          innerH_lapH (meshSize L N) U Util]
        ring
      linarith
    calc -2 * (κ - 1) *
            -vecInnerH (meshSize L N) (gradH (meshSize L N) U) (gradH (meshSize L N) Util)
        = (κ - 1) * (2 * vecInnerH (meshSize L N) (gradH (meshSize L N) U)
            (gradH (meshSize L N) Util)) := by ring
      _ = (κ - 1) * (gradNorm2H (meshSize L N) U ^ 2 + gradNorm2H (meshSize L N) Util ^ 2 -
            gradNorm2H (meshSize L N) (Util - U) ^ 2) := by rw [hpolar]
      _ = (κ - 1) * (gradNorm2H (meshSize L N) U ^ 2 + gradNorm2H (meshSize L N) Util ^ 2) -
            (κ - 1) * gradNorm2H (meshSize L N) (Util - U) ^ 2 := by ring
  have hcomb :
      2 * τ * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
        (lapH2 (meshSize L N) utilde) ≤
      τ * (8 * tildeC3 L C1 β0 ^ 2 + 16 * poincareConstC3 L ^ 2 * C1 ^ 2 +
        (3 / 8) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) utilde)) ^ 2 +
        (κ - 1) * (gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) u)) ^ 2 +
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) utilde)) ^ 2) -
        (κ - 1) *
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (utilde - u))) ^ 2) := by
    have hsum_le : 2 * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
        (lapH2 (meshSize L N) utilde) ≤
        8 * tildeC3 L C1 β0 ^ 2 + 16 * poincareConstC3 L ^ 2 * C1 ^ 2 +
        (3 / 8) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) utilde)) ^ 2 +
        (κ - 1) * (gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) u)) ^ 2 +
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) utilde)) ^ 2) -
        (κ - 1) *
          gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (utilde - u))) ^ 2 := by
      linarith [hinner_split, hb1, hb2, hb3]
    calc 2 * τ * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
            (lapH2 (meshSize L N) utilde)
        = τ * (2 * innerH (meshSize L N) (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))
            (lapH2 (meshSize L N) utilde)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le hτ.le
  have hcoerc_sum := mul_le_mul_of_nonneg_left (add_le_add hcoerc_u hcoerc_ut) hτ.le
  linarith

/-- **Equation (3.18)** (`\eqref{tilde u-H2-17-2}`):
under the $O(1)$ step-size condition (`\eqref{condition-tau-1}`)
$16 C_3^2 \tau \le 1$ and $8 \tilde{C}_3^2 \tau \le 1$,
$\|\Delta_h \tilde{u}^{n+1}\|_2 \le \tilde{C}_4 = \sqrt{2 \tilde{C}_1^2 + 1}$. -/
theorem stage1_lapH_bound {L ε κ τ C1 β0 : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hκ : 1 ≤ κ) (hτ : 0 < τ) (_hC1 : 0 ≤ C1)
    (hτ1a : 16 * poincareConstC3 L ^ 2 * τ ≤ 1)
    (hτ1b : 8 * tildeC3 L C1 β0 ^ 2 * τ ≤ 1)
    {u : GridFun N} (hmean : |meanH N u| ≤ |β0|)
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1) :
    norm2H (meshSize L N) (lapH (meshSize L N) (etdrk2Stage1 L ε κ τ N u)) ≤ tildeC4 C1 := by
  have hdiss := stage1_h2_dissipation hL hε0 hε hκ hτ hmean hlap
  dsimp only at hdiss
  set utilde := etdrk2Stage1 L ε κ τ N u
  have ht1 : 0 ≤ (τ / 2) * gradNorm2H (meshSize L N)
      (opGh0 L κ τ N (lapH2 (meshSize L N) u)) ^ 2 := by positivity
  have ht2 : 0 ≤ (τ / 8) * gradNorm2H (meshSize L N)
      (opGh0 L κ τ N (lapH2 (meshSize L N) utilde)) ^ 2 := by positivity
  have ht3 : 0 ≤ (κ - 1) * τ * gradNorm2H (meshSize L N)
      (opGh0 L κ τ N (lapH (meshSize L N) (utilde - u))) ^ 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hκ) hτ.le) (sq_nonneg _)
  have hlap_sq : norm2H (meshSize L N) (lapH (meshSize L N) u) ^ 2 ≤ C1 ^ 2 :=
    pow_le_pow_left₀ (norm2H_nonneg _ _) hlap 2
  have hc1_term : 16 * τ * poincareConstC3 L ^ 2 * C1 ^ 2 ≤ C1 ^ 2 := by
    have h1 : 16 * τ * poincareConstC3 L ^ 2 * C1 ^ 2 =
        (16 * poincareConstC3 L ^ 2 * τ) * C1 ^ 2 := by ring
    rw [h1]
    exact mul_le_of_le_one_left (sq_nonneg C1) hτ1a
  have hc3_term : 8 * τ * tildeC3 L C1 β0 ^ 2 ≤ 1 := by
    linarith [show 8 * τ * tildeC3 L C1 β0 ^ 2 = 8 * tildeC3 L C1 β0 ^ 2 * τ by ring]
  have hsq_le : norm2H (meshSize L N) (lapH (meshSize L N) utilde) ^ 2 ≤ 2 * C1 ^ 2 + 1 := by
    linarith
  rw [← sq_le_sq₀ (norm2H_nonneg _ _) (tildeC4_nonneg C1)]
  dsimp [tildeC4]
  rw [Real.sq_sqrt (by positivity)]
  exact hsq_le

/-- **Equation (3.19)** (`\eqref{a priori-5}`):
$\|\tilde{u}^{n+1}\|_\infty \le C_2 (|\overline{\tilde{u}^{n+1}}| + \|\Delta_h \tilde{u}^{n+1}\|_2)
\le \tilde{C}_5$. -/
theorem stage1_linf_bound {L ε κ τ C1 β0 : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hκ : 1 ≤ κ) (hτ : 0 < τ) (hC1 : 0 ≤ C1)
    (hτ1a : 16 * poincareConstC3 L ^ 2 * τ ≤ 1)
    (hτ1b : 8 * tildeC3 L C1 β0 ^ 2 * τ ≤ 1)
    {u : GridFun N} (hmean : |meanH N u| ≤ |β0|)
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1) :
    normInfH N (etdrk2Stage1 L ε κ τ N u) ≤ tildeC5 L C1 β0 := by
  have hC2 : 0 ≤ sobolevConstC2 L := (zero_le_one).trans (one_le_sobolevConstC2 L)
  have hmean_ut : |meanH N (etdrk2Stage1 L ε κ τ N u)| ≤ |β0| := by
    rw [meanH_etdrk2Stage1 hL]
    exact hmean
  have hlap_ut := stage1_lapH_bound hL hε0 hε hκ hτ hC1 hτ1a hτ1b hmean hlap
  calc normInfH N (etdrk2Stage1 L ε κ τ N u)
      ≤ sobolevConstC2 L * (|meanH N (etdrk2Stage1 L ε κ τ N u)| +
          norm2H (meshSize L N) (lapH (meshSize L N) (etdrk2Stage1 L ε κ τ N u))) :=
        lem2_linf_bound hL _
    _ ≤ sobolevConstC2 L * (|β0| + tildeC4 C1) :=
        mul_le_mul_of_nonneg_left (add_le_add hmean_ut hlap_ut) hC2
    _ = tildeC5 L C1 β0 := rfl

/-- **Equation (3.20)** (`\eqref{a priori-6}`):
$\|\nabla_h((\tilde{u}^{n+1})^3)\|_2 \le 3 \|\tilde{u}^{n+1}\|_\infty^2 C_3
\|\Delta_h \tilde{u}^{n+1}\|_2 \le \tilde{C}_6$. -/
theorem stage1_cubic_grad_bound {L ε κ τ C1 β0 : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hκ : 1 ≤ κ) (hτ : 0 < τ) (hC1 : 0 ≤ C1)
    (hτ1a : 16 * poincareConstC3 L ^ 2 * τ ≤ 1)
    (hτ1b : 8 * tildeC3 L C1 β0 ^ 2 * τ ≤ 1)
    {u : GridFun N} (hmean : |meanH N u| ≤ |β0|)
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1) :
    gradNorm2H (meshSize L N) (fun p ↦ (etdrk2Stage1 L ε κ τ N u p) ^ 3) ≤
      tildeC6 L C1 β0 := by
  have hC3 : 0 ≤ poincareConstC3 L := (poincareConstC3_pos hL).le
  have hinf_ut := stage1_linf_bound hL hε0 hε hκ hτ hC1 hτ1a hτ1b hmean hlap
  have hlap_ut := stage1_lapH_bound hL hε0 hε hκ hτ hC1 hτ1a hτ1b hmean hlap
  have hgrad_ut : gradNorm2H (meshSize L N) (etdrk2Stage1 L ε κ τ N u) ≤
      poincareConstC3 L * tildeC4 C1 :=
    (lem2_grad_lap_bound hL _).trans (mul_le_mul_of_nonneg_left hlap_ut hC3)
  have hsq_ut : normInfH N (etdrk2Stage1 L ε κ τ N u) ^ 2 ≤ tildeC5 L C1 β0 ^ 2 :=
    pow_le_pow_left₀ (normInfH_nonneg _) hinf_ut 2
  calc gradNorm2H (meshSize L N) (fun p ↦ (etdrk2Stage1 L ε κ τ N u p) ^ 3)
      ≤ 3 * normInfH N (etdrk2Stage1 L ε κ τ N u) ^ 2 *
          gradNorm2H (meshSize L N) (etdrk2Stage1 L ε κ τ N u) :=
        lem2_cubic_grad_bound (meshSize_nonneg N hL.le) _
    _ ≤ 3 * tildeC5 L C1 β0 ^ 2 * (poincareConstC3 L * tildeC4 C1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq_ut (by norm_num)) hgrad_ut
          (gradNorm2H_nonneg _ _) (by positivity)
    _ = tildeC6 L C1 β0 := by dsimp [tildeC6]; ring

/-- **Equation (3.22)** (`\eqref{a priori-6-2}`):
$(\kappa - 1)\tau \|G^{(0)}_h \nabla_h \Delta_h(\tilde{u}^{n+1} - u^n)\|_2^2
\le 2\tilde{C}_1^2 + 1$. -/
theorem stage1_diff_dissipation_bound {L ε κ τ C1 β0 : ℝ}
    (hL : 0 < L) (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hκ : 1 ≤ κ) (hτ : 0 < τ) (_hC1 : 0 ≤ C1)
    (hτ1a : 16 * poincareConstC3 L ^ 2 * τ ≤ 1)
    (hτ1b : 8 * tildeC3 L C1 β0 ^ 2 * τ ≤ 1)
    {u : GridFun N} (hmean : |meanH N u| ≤ |β0|)
    (hlap : norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ C1) :
    let utilde := etdrk2Stage1 L ε κ τ N u
    (κ - 1) * τ *
      gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) (utilde - u))) ^ 2 ≤
      2 * C1 ^ 2 + 1 := by
  intro utilde
  have hdiss := stage1_h2_dissipation hL hε0 hε hκ hτ hmean hlap
  dsimp only at hdiss
  have ht0 : 0 ≤ norm2H (meshSize L N) (lapH (meshSize L N) utilde) ^ 2 := sq_nonneg _
  have ht1 : 0 ≤ (τ / 2) * gradNorm2H (meshSize L N)
      (opGh0 L κ τ N (lapH2 (meshSize L N) u)) ^ 2 := by positivity
  have ht2 : 0 ≤ (τ / 8) * gradNorm2H (meshSize L N)
      (opGh0 L κ τ N (lapH2 (meshSize L N) utilde)) ^ 2 := by positivity
  have hlap_sq : norm2H (meshSize L N) (lapH (meshSize L N) u) ^ 2 ≤ C1 ^ 2 :=
    pow_le_pow_left₀ (norm2H_nonneg _ _) hlap 2
  have hc1_term : 16 * τ * poincareConstC3 L ^ 2 * C1 ^ 2 ≤ C1 ^ 2 := by
    have h1 : 16 * τ * poincareConstC3 L ^ 2 * C1 ^ 2 =
        (16 * poincareConstC3 L ^ 2 * τ) * C1 ^ 2 := by ring
    rw [h1]
    exact mul_le_of_le_one_left (sq_nonneg C1) hτ1a
  have hc3_term : 8 * τ * tildeC3 L C1 β0 ^ 2 ≤ 1 := by
    linarith [show 8 * τ * tildeC3 L C1 β0 ^ 2 = 8 * tildeC3 L C1 β0 ^ 2 * τ by ring]
  linarith

end Stage1Estimates

end Papers.arxiv_2406_06272
