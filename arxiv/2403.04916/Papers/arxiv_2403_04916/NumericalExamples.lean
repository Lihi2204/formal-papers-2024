module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "Numerical solution of FDE-IVPs by using Fractional HBVMs: the fhbvm code",
   arXiv:2403.04916 (v1), https://arxiv.org/abs/2403.04916, DOI:
   https://doi.org/10.1007/s11075-024-01884-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2403_04916.AdaptiveMesh

import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Benchmark Fractional Initial Value Problems and Work-Precision Accuracy Metric

Formalizes Section 4 (lines 810–956) of L. Brugnano, G. Gurioli, and F. Iavernaro,
*Numerical solution of FDE-IVPs by using Fractional HBVMs: the `fhbvm` code*
(`arXiv:2403.04916v1`, `fhbvm_code1.tex`):

1. **Work-precision accuracy metric (`mescd`, lines 848–850)**: `maxMeshMixedError`, `mescd`,
   nonnegativity, zero-error characterization, and strict antitonicity on positive mesh errors.
2. **Mittag-Leffler Caputo & Volterra eigenfunction identities**: Caputo derivative and
   Riemann–Liouville integral of $s \mapsto E_\alpha(w s^\alpha)$ via Prabhakar kernel operators.
3. **Example 1 (`\label{ex1}`, lines 852–863)**: nonlinear scalar Caputo FDE-IVP on $[0, 1]$,
   square factorization, nonnegativity, nonlinear cancellation, Caputo/Volterra solution proofs for
   $0 < \alpha < 1$, and $\alpha = 3 / 10$ specializations.
4. **Example 2 (`\label{ex2}`, lines 881–890)**: stiff linear $2 \times 2$ Mittag-Leffler system of
   order $1 / 2$ on $[0, 20]$ in autonomous Caputo and Volterra formulations.
5. **Example 3 (`\label{ex3}`, lines 912–921)**: nonlinear $2$-component system of order $1 / 3$ on
   $[0, 1]$ in Caputo and Volterra formulations.
6. **Example 4 (`\label{ex4}`, lines 935–942)**: fractional Brusselator model, unique equilibrium,
   `ContDiff ℝ ⊤` smoothness, explicit Jacobian, and closed-ball Lipschitz bounds.

## Main declarations

- `Papers.arxiv_2403_04916.maxMeshMixedError`,
  `Papers.arxiv_2403_04916.maxMeshMixedError_nonneg`,
  `Papers.arxiv_2403_04916.maxMeshMixedError_eq_zero_iff`, `Papers.arxiv_2403_04916.mescd`,
  `Papers.arxiv_2403_04916.mescd_lt_mescd_of_maxMeshMixedError_lt`,
  `Papers.arxiv_2403_04916.mescd_of_maxMeshMixedError_eq_rpow_neg`.
- `Papers.arxiv_2403_04916.caputoDeriv_mittagLefflerOne_mul_rpow`,
  `Papers.arxiv_2403_04916.riemannLiouvilleIntegral_mittagLefflerOne_mul_rpow`.
- `Papers.arxiv_2403_04916.example1RHS`, `Papers.arxiv_2403_04916.example1Sol`,
  `Papers.arxiv_2403_04916.example1Sol_eq_sq`,
  `Papers.arxiv_2403_04916.example1_factor_nonneg`,
  `Papers.arxiv_2403_04916.example1_nonlinear_cancel`,
  `Papers.arxiv_2403_04916.isCaputoIVPSolution_example1`,
  `Papers.arxiv_2403_04916.isVolterraIVPSolution_example1`,
  `Papers.arxiv_2403_04916.isCaputoIVPSolution_example1_three_tenths`,
  `Papers.arxiv_2403_04916.isVolterraIVPSolution_example1_three_tenths`.
- `Papers.arxiv_2403_04916.example2Matrix`, `Papers.arxiv_2403_04916.example2RHS`,
  `Papers.arxiv_2403_04916.example2Init`, `Papers.arxiv_2403_04916.example2Sol`,
  `Papers.arxiv_2403_04916.isAutoCaputoIVPSolution_example2`,
  `Papers.arxiv_2403_04916.isAutoVolterraIVPSolution_example2`.
- `Papers.arxiv_2403_04916.example3RHS`, `Papers.arxiv_2403_04916.example3Init`,
  `Papers.arxiv_2403_04916.example3Sol`, `Papers.arxiv_2403_04916.isCaputoIVPSolution_example3`,
  `Papers.arxiv_2403_04916.isVolterraIVPSolution_example3`.
- `Papers.arxiv_2403_04916.brusselatorRHS`, `Papers.arxiv_2403_04916.brusselatorInit`,
  `Papers.arxiv_2403_04916.brusselatorRHS_eq_zero_iff`,
  `Papers.arxiv_2403_04916.contDiff_brusselatorRHS`,
  `Papers.arxiv_2403_04916.brusselatorJacobian`,
  `Papers.arxiv_2403_04916.hasFDerivAt_brusselatorRHS`,
  `Papers.arxiv_2403_04916.fderiv_brusselatorRHS`,
  `Papers.arxiv_2403_04916.toMatrix_fderiv_brusselatorRHS`,
  `Papers.arxiv_2403_04916.lipschitzOnWith_brusselatorRHS_closedBall`,
  `Papers.arxiv_2403_04916.exists_lipschitzOnWith_brusselatorRHS_closedBall`.

## Source correspondence

* `fhbvm_code1.tex`: Section 4 (`\label{num}`, lines 848–850),
  Section 4.1 (`\label{ex1}`, lines 852–863), Section 4.2 (`\label{ex2}`, lines 881–890),
  Section 4.3 (`\label{ex3}`, lines 912–921), Section 4.4 (`\label{ex4}`, lines 935–942).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_04916

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

/-! ### 1. Work-Precision Accuracy Metric (`mescd`) -/

section Mescd

/-- Maximum mixed relative-absolute $L^\infty$ error over a mesh of $N + 1$ nodes:
$\max_{i = 0, \dots, N} \|(y(t_i) - \bar y_i) ./ (1 + |y(t_i)|)\|_\infty$.
`mixedRelErrorNorm (yApprox i) (yExact i)` divides $|\bar y_{i,j} - y(t_i)_j| =
|y(t_i)_j - \bar y_{i,j}|$ by $1 + |y(t_i)_j|$. -/
noncomputable def maxMeshMixedError {N m : ℕ}
    (yExact yApprox : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ mixedRelErrorNorm (yApprox i) (yExact i)
lemma maxMeshMixedError_def {N m : ℕ} (yExact yApprox : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    maxMeshMixedError yExact yApprox =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ mixedRelErrorNorm (yApprox i) (yExact i) := rfl

/-- Nodal bound `mixedRelErrorNorm (yApprox i) (yExact i) ≤ maxMeshMixedError yExact yApprox`. -/
theorem mixedRelErrorNorm_le_maxMeshMixedError {N m : ℕ}
    (yExact yApprox : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) (i : Fin (N + 1)) :
    mixedRelErrorNorm (yApprox i) (yExact i) ≤ maxMeshMixedError yExact yApprox :=
  Finset.le_sup' (fun k ↦ mixedRelErrorNorm (yApprox k) (yExact k)) (Finset.mem_univ i)

/-- Componentwise bound $|y(t_i)_j - \bar y_{i,j}| / (1 + |y(t_i)_j|) \le \mathrm{err}$. -/
theorem component_le_maxMeshMixedError {N m : ℕ}
    (yExact yApprox : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) (i : Fin (N + 1)) (j : Fin m) :
    |yExact i j - yApprox i j| / (1 + |yExact i j|) ≤ maxMeshMixedError yExact yApprox := by
  rw [abs_sub_comm]
  exact (component_le_mixedRelErrorNorm (yApprox i) (yExact i) j).trans
    (mixedRelErrorNorm_le_maxMeshMixedError yExact yApprox i)

/-- Upper-bound characterization of `maxMeshMixedError` across all nodes and components. -/
theorem maxMeshMixedError_le_iff {N m : ℕ}
    (yExact yApprox : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) {tol : ℝ} (htol : 0 ≤ tol) :
    maxMeshMixedError yExact yApprox ≤ tol ↔
      ∀ (i : Fin (N + 1)) (j : Fin m), |yExact i j - yApprox i j| / (1 + |yExact i j|) ≤ tol := by
  rw [maxMeshMixedError_def, Finset.sup'_le_iff]
  refine ⟨fun h i j ↦ ?_, fun h i _ ↦ (mixedRelErrorNorm_le_iff _ _ htol).mpr fun j ↦ ?_⟩ <;>
    rw [abs_sub_comm]
  · exact (mixedRelErrorNorm_le_iff _ _ htol).mp (h i (Finset.mem_univ i)) j
  · exact h i j

/-- Nonnegativity of `maxMeshMixedError`. -/
theorem maxMeshMixedError_nonneg {N m : ℕ}
    (yExact yApprox : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    0 ≤ maxMeshMixedError yExact yApprox :=
  (mixedRelErrorNorm_nonneg (yApprox 0) (yExact 0)).trans
    (mixedRelErrorNorm_le_maxMeshMixedError yExact yApprox 0)

/-- `maxMeshMixedError yExact yApprox = 0` if and only if `yExact = yApprox` at every mesh node. -/
@[simp, grind =] theorem maxMeshMixedError_eq_zero_iff {N m : ℕ}
    (yExact yApprox : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    maxMeshMixedError yExact yApprox = 0 ↔ yExact = yApprox := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, ?_⟩
  · exact ((mixedRelErrorNorm_eq_zero_iff _ _).mp (le_antisymm
      ((mixedRelErrorNorm_le_maxMeshMixedError yExact yApprox i).trans h.le)
      (mixedRelErrorNorm_nonneg _ _))).symm
  · rintro rfl
    exact le_antisymm ((maxMeshMixedError_le_iff yExact yExact le_rfl).mpr fun _ _ ↦ by simp)
      (maxMeshMixedError_nonneg yExact yExact)

/-- Strict positivity characterization of `maxMeshMixedError`. -/
theorem maxMeshMixedError_pos_iff {N m : ℕ}
    (yExact yApprox : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    0 < maxMeshMixedError yExact yApprox ↔ yExact ≠ yApprox :=
  ⟨fun h heq ↦ h.ne' ((maxMeshMixedError_eq_zero_iff _ _).mpr heq),
    fun h ↦ lt_of_le_of_ne (maxMeshMixedError_nonneg _ _)
      (Ne.symm ((maxMeshMixedError_eq_zero_iff _ _).not.mpr h))⟩

/-- Mixed error significant computed digits
$\mathrm{mescd} := -\log_{10} \max_{i} \|(y(t_i) - \bar y_i) ./ (1 + |y(t_i)|)\|_\infty$
(totalized at zero error via `Real.logb 10 0 = 0`; monotonicity theorems guard `0 < err`). -/
noncomputable def mescd {N m : ℕ} (yExact yApprox : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  -Real.logb 10 (maxMeshMixedError yExact yApprox)
lemma mescd_def {N m : ℕ} (yExact yApprox : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    mescd yExact yApprox = -Real.logb 10 (maxMeshMixedError yExact yApprox) := rfl

/-- Strict antitonicity of `mescd` with respect to positive `maxMeshMixedError`. -/
theorem mescd_lt_mescd_of_maxMeshMixedError_lt {N₁ m₁ N₂ m₂ : ℕ}
    {yExact₁ yApprox₁ : Fin (N₁ + 1) → EuclideanSpace ℝ (Fin m₁)}
    {yExact₂ yApprox₂ : Fin (N₂ + 1) → EuclideanSpace ℝ (Fin m₂)}
    (hpos : 0 < maxMeshMixedError yExact₁ yApprox₁)
    (hlt : maxMeshMixedError yExact₁ yApprox₁ < maxMeshMixedError yExact₂ yApprox₂) :
    mescd yExact₂ yApprox₂ < mescd yExact₁ yApprox₁ := by
  rw [mescd_def, mescd_def, neg_lt_neg_iff]; exact Real.logb_lt_logb (by norm_num) hpos hlt

/-- Weak antitonicity of `mescd` with respect to positive `maxMeshMixedError`. -/
theorem mescd_le_mescd_of_maxMeshMixedError_le {N₁ m₁ N₂ m₂ : ℕ}
    {yExact₁ yApprox₁ : Fin (N₁ + 1) → EuclideanSpace ℝ (Fin m₁)}
    {yExact₂ yApprox₂ : Fin (N₂ + 1) → EuclideanSpace ℝ (Fin m₂)}
    (hpos : 0 < maxMeshMixedError yExact₁ yApprox₁)
    (hle : maxMeshMixedError yExact₁ yApprox₁ ≤ maxMeshMixedError yExact₂ yApprox₂) :
    mescd yExact₂ yApprox₂ ≤ mescd yExact₁ yApprox₁ := by
  rw [mescd_def, mescd_def, neg_le_neg_iff]; exact Real.logb_le_logb_of_le (by norm_num) hpos hle

/-- Calibration of `mescd`: when `maxMeshMixedError yExact yApprox = 10 ^ (-d)`, `mescd = d`. -/
theorem mescd_of_maxMeshMixedError_eq_rpow_neg {N m : ℕ}
    {yExact yApprox : Fin (N + 1) → EuclideanSpace ℝ (Fin m)} {d : ℝ}
    (herr : maxMeshMixedError yExact yApprox = (10 : ℝ) ^ (-d)) :
    mescd yExact yApprox = d := by
  rw [mescd_def, herr, Real.logb_rpow (by norm_num) (by norm_num), neg_neg]

end Mescd

/-! ### 2. Mittag-Leffler Caputo and Volterra Eigenfunction Lemmas -/

section MittagLefflerCalculus

/-- Caputo eigenfunction identity for the one-parameter Mittag-Leffler function: for
$0 < \alpha < 1$, $w \in \mathbb{R}$, and $0 < t$,
$({}^C D_{0^+}^\alpha (s \mapsto E_\alpha(w s^\alpha)))(t) = w E_\alpha(w t^\alpha)$. -/
theorem caputoDeriv_mittagLefflerOne_mul_rpow {α w t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (fun s ↦ Real.mittagLefflerOne α (w * s ^ α)) t =
      w * Real.mittagLefflerOne α (w * t ^ α) := by
  rw [caputoDeriv_def]
  have hcongr : riemannLiouvilleIntegral (1 - α) 0
        (deriv fun s ↦ Real.mittagLefflerOne α (w * s ^ α)) t =
      riemannLiouvilleIntegral (1 - α) 0 (w • fun s ↦ Real.prabhakarKernel α α w 1 (s - 0)) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦ by
      rw [(Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 w hs.1).deriv, Pi.smul_apply,
        smul_eq_mul, Real.prabhakarKernel_def, sub_zero, Real.prabhakar_one_gamma, mul_assoc]
  rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    ← prabhakarIntegral_zero_gamma α (1 - α) w 0,
    prabhakarIntegral_prabhakarKernel_sub hα0 (sub_pos.mpr hα1) hα0 ht,
    sub_add_cancel, zero_add, sub_zero, Real.prabhakarKernel_def, sub_self, Real.rpow_zero,
    one_mul, Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]

/-- Riemann–Liouville fractional integral identity for the one-parameter Mittag-Leffler function:
for $0 < \alpha$, $w \in \mathbb{R}$, and $0 \le t$,
$(I_{0^+}^\alpha (s \mapsto w E_\alpha(w s^\alpha)))(t) = E_\alpha(w t^\alpha) - 1$. -/
theorem riemannLiouvilleIntegral_mittagLefflerOne_mul_rpow {α w t : ℝ} (hα0 : 0 < α) (ht : 0 ≤ t) :
    MeasureTheory.riemannLiouvilleIntegral α 0
        (fun s ↦ w * Real.mittagLefflerOne α (w * s ^ α)) t =
      Real.mittagLefflerOne α (w * t ^ α) - 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [riemannLiouvilleIntegral_same, Real.zero_rpow hα0.ne', mul_zero,
      Real.mittagLefflerOne_zero, sub_self]
  · have hcongr : riemannLiouvilleIntegral α 0
          (fun s ↦ w * Real.mittagLefflerOne α (w * s ^ α)) t =
        riemannLiouvilleIntegral α 0 (w • fun s ↦ Real.prabhakarKernel α 1 w 1 (s - 0)) t :=
      riemannLiouvilleIntegral_congr fun _ _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, Real.prabhakarKernel_def, sub_zero, sub_self,
          Real.rpow_zero, one_mul, Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]
    have hshift := Real.mul_mittagLeffler_add_left hα0 1 (w * t ^ α)
    rw [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def] at hshift
    rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      ← prabhakarIntegral_zero_gamma α α w 0,
      prabhakarIntegral_prabhakarKernel_sub hα0 hα0 zero_lt_one ht_pos,
      zero_add, sub_zero, Real.prabhakarKernel_def, add_sub_cancel_right,
      Real.prabhakar_one_gamma, ← mul_assoc, hshift]

private lemma aestronglyMeasurable_rl_rpow {γ δ a b t : ℝ} (ha : 0 ≤ a) (hb : b ≤ t) :
    AEStronglyMeasurable (fun s : ℝ ↦ ((t - s) ^ (γ - 1) / Real.Gamma γ) • s ^ δ)
      (volume.restrict (Ioo a b)) :=
  ContinuousOn.aestronglyMeasurable
    ((((continuousOn_const.sub (continuousOn_id' (Ioo a b))).rpow_const fun _ hs ↦
        Or.inl (sub_pos.mpr (hs.2.trans_le hb)).ne').div_const _).smul
      ((continuousOn_id' (Ioo a b)).rpow_const fun _ hs ↦ Or.inl (ha.trans_lt hs.1).ne'))
    measurableSet_Ioo

private lemma riemannLiouvilleIntegrable_rpow {γ δ t : ℝ}
    (hγ : 0 < γ) (hδ : -1 < δ) (ht : 0 ≤ t) :
    RiemannLiouvilleIntegrable γ 0 (fun s : ℝ ↦ s ^ δ) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact riemannLiouvilleIntegrable_of_le le_rfl _
  · rw [riemannLiouvilleIntegrable_iff]
    let m : ℝ := t / 2
    have ⟨hm0, hmt⟩ : 0 < m ∧ m < t := ⟨half_pos ht_pos, half_lt_self ht_pos⟩
    have hunion : Ioo 0 t = Ioo 0 m ∪ Ico m t := by
      ext s; simp only [mem_Ioo, mem_union, mem_Ico]
      exact ⟨fun h ↦ (lt_or_ge s m).imp (fun hsm ↦ ⟨h.1, hsm⟩) (fun hms ↦ ⟨hms, h.2⟩),
        fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans hmt⟩) (fun h2 ↦ ⟨hm0.trans_le h2.1, h2.2⟩)⟩
    rw [hunion]; refine IntegrableOn.union ?_ ?_
    · have hk : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (γ - 1) / Real.Gamma γ) (Icc 0 m) :=
        ((continuousOn_const.sub (continuousOn_id' (Icc 0 m))).rpow_const fun _ hs ↦
          Or.inl (sub_pos.mpr (hs.2.trans_lt hmt)).ne').div_const _
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
      have hf : IntegrableOn (fun s : ℝ ↦ s ^ δ) (Ioo 0 m) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hm0.le).mp
          (intervalIntegral.intervalIntegrable_rpow' hδ)
      refine (hf.norm.const_mul C).mono' (aestronglyMeasurable_rl_rpow le_rfl hmt.le) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC s (Ioo_subset_Icc_self hs)) (norm_nonneg _)
    · rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
      have hk : ContinuousOn (fun s : ℝ ↦ s ^ δ / Real.Gamma γ) (Icc m t) :=
        ((continuousOn_id' (Icc m t)).rpow_const fun _ hs ↦
          Or.inl (hm0.trans_le hs.1).ne').div_const _
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
      have hf0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume 0 (t - m) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hf : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (γ - 1)) (Ioo m t) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hmt.le).mp
          (by simpa [sub_self] using (hf0.comp_sub_left t).symm)
      refine (hf.norm.const_mul C).mono' (aestronglyMeasurable_rl_rpow hm0.le le_rfl) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hrew : ‖((t - s) ^ (γ - 1) / Real.Gamma γ) • s ^ δ‖ =
          ‖s ^ δ / Real.Gamma γ‖ * ‖(t - s) ^ (γ - 1)‖ := by
        simp only [smul_eq_mul, Real.norm_eq_abs, ← abs_mul]; congr 1; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right (hC s (Ioo_subset_Icc_self hs)) (by positivity)

private lemma riemannLiouvilleIntegral_zero_rpow {α β t : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (ht : 0 < t) :
    riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ s ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * t ^ (α + β) := by
  simpa only [sub_zero] using riemannLiouvilleIntegral_sub_rpow hα hβ ht
private lemma caputoDeriv_zero_rpow {α β t : ℝ} (hα1 : α < 1) (hβ : 0 < β) (ht : 0 < t) :
    caputoDeriv α 0 (fun s : ℝ ↦ s ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * t ^ (β - α) := by
  simpa only [sub_zero] using caputoDeriv_sub_rpow hα1 hβ ht
private lemma riemannLiouvilleIntegrable_deriv_rpow {α β t : ℝ}
    (hα1 : α < 1) (hβ : 0 < β) (ht : 0 ≤ t) :
    RiemannLiouvilleIntegrable (1 - α) 0 (deriv fun s : ℝ ↦ s ^ β) t := by
  have hbase :=
    (riemannLiouvilleIntegrable_rpow (δ := β - 1) (sub_pos.mpr hα1) (by linarith) ht).smul β
  rw [riemannLiouvilleIntegrable_iff] at hbase ⊢
  refine hbase.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  rw [(Real.hasDerivAt_rpow_const (p := β) (Or.inl hs.1.ne')).deriv]; simp [smul_eq_mul]
private lemma riemannLiouvilleIntegrable_deriv_mittagLefflerOne {α w t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    RiemannLiouvilleIntegrable (1 - α) 0
      (deriv fun s : ℝ ↦ Real.mittagLefflerOne α (w * s ^ α)) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact riemannLiouvilleIntegrable_of_le le_rfl _
  · rw [riemannLiouvilleIntegrable_iff]
    have hcont : ContinuousOn (fun s : ℝ ↦ w * Real.mittagLeffler α α (w * s ^ α)) (Icc 0 t) :=
      (continuous_const.mul ((Real.contDiff_mittagLeffler hα0 α).continuous.comp
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)))).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hdom : IntegrableOn
        (fun s : ℝ ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • s ^ (α - 1)) (Ioo 0 t) :=
      riemannLiouvilleIntegrable_rpow (δ := α - 1) (sub_pos.mpr hα1) (by linarith) ht_pos.le
    have hmeas : AEStronglyMeasurable
        (fun s : ℝ ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
          (w * Real.mittagLeffler α α (w * s ^ α) * s ^ (α - 1))) (volume.restrict (Ioo 0 t)) :=
      ContinuousOn.aestronglyMeasurable
        ((((continuousOn_const.sub (continuousOn_id' (Ioo 0 t))).rpow_const fun _ hs ↦
            Or.inl (sub_pos.mpr hs.2).ne').div_const _).smul ((hcont.mono Ioo_subset_Icc_self).mul
          ((continuousOn_id' (Ioo 0 t)).rpow_const fun _ hs ↦ Or.inl hs.1.ne'))) measurableSet_Ioo
    have hint : IntegrableOn
        (fun s : ℝ ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
          (w * Real.mittagLeffler α α (w * s ^ α) * s ^ (α - 1))) (Ioo 0 t) := by
      refine (hdom.norm.const_mul C).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hrew : ‖((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
            (w * Real.mittagLeffler α α (w * s ^ α) * s ^ (α - 1))‖ =
          ‖w * Real.mittagLeffler α α (w * s ^ α)‖ *
            ‖((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • s ^ (α - 1)‖ := by
        simp only [smul_eq_mul, Real.norm_eq_abs, ← abs_mul]; congr 1; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right (hC s (Ioo_subset_Icc_self hs)) (norm_nonneg _)
    refine hint.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    rw [(Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 w hs.1).deriv]; simp only [smul_eq_mul]; ring
private lemma caputoDeriv_add_of_differentiableOn {α t : ℝ} {f g : ℝ → ℝ}
    (hf_diff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ f s)
    (hg_diff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ g s)
    (hf_int : RiemannLiouvilleIntegrable (1 - α) 0 (deriv f) t)
    (hg_int : RiemannLiouvilleIntegrable (1 - α) 0 (deriv g) t) :
    caputoDeriv α 0 (fun s ↦ f s + g s) t = caputoDeriv α 0 f t + caputoDeriv α 0 g t := by
  rw [caputoDeriv_def, caputoDeriv_def, caputoDeriv_def,
    ← riemannLiouvilleIntegral_add hf_int hg_int]
  exact riemannLiouvilleIntegral_congr fun s hs ↦ deriv_fun_add (hf_diff s hs) (hg_diff s hs)
private lemma caputoDeriv_const_mul_eq {α c t : ℝ} {f : ℝ → ℝ} :
    caputoDeriv α 0 (fun s ↦ c * f s) t = c * caputoDeriv α 0 f t := by
  rw [caputoDeriv_def, caputoDeriv_def, ← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]
  exact riemannLiouvilleIntegral_congr fun _ _ ↦ deriv_const_mul_field c
private lemma riemannLiouvilleIntegrable_piLp {m : ℕ} {α a x : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ i : Fin m, RiemannLiouvilleIntegrable α a (fun s ↦ f s i) x) :
    RiemannLiouvilleIntegrable α a f x := by
  rw [riemannLiouvilleIntegrable_iff]
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    (riemannLiouvilleIntegrable_iff.mp (hf i)).smul_const
      (WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin m))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
  ext j; simp [PiLp.smul_apply, Pi.single_apply]
private lemma riemannLiouvilleIntegral_piLp_apply {m : ℕ} {α a x : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ i : Fin m, RiemannLiouvilleIntegrable α a (fun s ↦ f s i) x) (i : Fin m) :
    riemannLiouvilleIntegral α a f x i = riemannLiouvilleIntegral α a (fun s ↦ f s i) x := by
  let p : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i
  have hint := riemannLiouvilleIntegrable_iff.mp (riemannLiouvilleIntegrable_piLp hf)
  change p (riemannLiouvilleIntegral α a f x) = _
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← p.integral_comp_comm hint]; rfl
private lemma caputoDeriv_piLp_apply {m : ℕ} {α x : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin m)}
    (hdiff : ∀ s ∈ Ioo 0 x, ∀ i : Fin m, DifferentiableAt ℝ (fun u ↦ f u i) s)
    (hint : ∀ i : Fin m, RiemannLiouvilleIntegrable (1 - α) 0 (deriv fun u ↦ f u i) x)
    (i : Fin m) : caputoDeriv α 0 f x i = caputoDeriv α 0 (fun u ↦ f u i) x := by
  have hderiv_eq : ∀ j : Fin m, EqOn (fun s ↦ deriv f s j) (deriv fun u ↦ f u j) (Ioo 0 x) :=
    fun j s hs ↦ (((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt s
      ((differentiableAt_piLp 2).mpr (hdiff s hs)).hasDerivAt).deriv).symm
  have hint_f : ∀ j : Fin m, RiemannLiouvilleIntegrable (1 - α) 0 (fun s ↦ deriv f s j) x :=
    fun j ↦ (riemannLiouvilleIntegrable_iff.mp (hint j)).congr_fun
      (fun s hs ↦ by dsimp only; rw [← hderiv_eq j hs]) measurableSet_Ioo
  rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_piLp_apply hint_f i]
  exact riemannLiouvilleIntegral_congr (hderiv_eq i)
private lemma toEuclideanLin_apply_zero (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : Matrix.toEuclideanLin A v 0 = A 0 0 * v 0 + A 0 1 * v 1 := by
  change (WithLp.ofLp (Matrix.toLpLin 2 2 A v)) 0 = _
  rw [Matrix.ofLp_toLpLin]; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private lemma toEuclideanLin_apply_one (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : Matrix.toEuclideanLin A v 1 = A 1 0 * v 0 + A 1 1 * v 1 := by
  change (WithLp.ofLp (Matrix.toLpLin 2 2 A v)) 1 = _
  rw [Matrix.ofLp_toLpLin]; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private lemma gamma_two_eq_one : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    mul_one]
private lemma ext_fin2 {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; exact (Fin.forall_fin_two (p := fun j ↦ u j = v j)).mpr ⟨h0, h1⟩ i

end MittagLefflerCalculus

/-! ### 3. Example 1 — Nonlinear Scalar Caputo FDE-IVP -/

section Example1

/-- Right-hand side of the nonlinear scalar Caputo FDE-IVP. -/
noncomputable def example1RHS (α t y : ℝ) : ℝ :=
  -|y| ^ (3 / 2 : ℝ) + ((Nat.factorial 8 : ℝ) / Real.Gamma (9 - α)) * t ^ (8 - α) -
    3 * (Real.Gamma (5 + α / 2) / Real.Gamma (5 - α / 2)) * t ^ (4 - α / 2) +
    ((3 / 2 : ℝ) * t ^ (α / 2) - t ^ 4) ^ 3 + (9 / 4 : ℝ) * Real.Gamma (α + 1)

lemma example1RHS_def (α t y : ℝ) : example1RHS α t y =
    -|y| ^ (3 / 2 : ℝ) + ((Nat.factorial 8 : ℝ) / Real.Gamma (9 - α)) * t ^ (8 - α) -
      3 * (Real.Gamma (5 + α / 2) / Real.Gamma (5 - α / 2)) * t ^ (4 - α / 2) +
      ((3 / 2 : ℝ) * t ^ (α / 2) - t ^ 4) ^ 3 + (9 / 4 : ℝ) * Real.Gamma (α + 1) := rfl

/-- Exact analytical solution $y(t) = t^8 - 3 t^{4 + \alpha / 2} + \frac{9}{4} t^\alpha$. -/
noncomputable def example1Sol (α t : ℝ) : ℝ :=
  t ^ (8 : ℝ) - 3 * t ^ (4 + α / 2) + (9 / 4 : ℝ) * t ^ α

lemma example1Sol_def (α t : ℝ) :
    example1Sol α t = t ^ (8 : ℝ) - 3 * t ^ (4 + α / 2) + (9 / 4 : ℝ) * t ^ α := rfl

@[simp, grind =] theorem example1Sol_zero {α : ℝ} (hα0 : 0 < α) : example1Sol α 0 = 0 := by
  rw [example1Sol_def, Real.zero_rpow (by norm_num), Real.zero_rpow (by linarith),
    Real.zero_rpow hα0.ne']; ring

/-- Square factorization $t^8 - 3 t^{4 + \alpha/2} + \frac{9}{4} t^\alpha =
(\frac{3}{2} t^{\alpha/2} - t^4)^2$ for $0 \le \alpha$ and $0 \le t$. -/
theorem example1Sol_eq_sq {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) :
    example1Sol α t = ((3 / 2 : ℝ) * t ^ (α / 2) - t ^ 4) ^ 2 := by
  have ht8 : t ^ (8 : ℝ) = (t ^ 4) ^ 2 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have ht4 : t ^ (4 + α / 2) = t ^ 4 * t ^ (α / 2) := by
    rw [Real.rpow_add' ht (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have htα : t ^ α = (t ^ (α / 2)) ^ 2 := by
    rw [← Real.rpow_natCast (t ^ (α / 2)) 2, ← Real.rpow_mul ht]; congr 1; ring
  rw [example1Sol_def, ht8, ht4, htα]; ring

/-- Nonnegativity of `example1Sol α t` for $0 \le \alpha$ and $0 \le t$. -/
theorem example1Sol_nonneg {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) : 0 ≤ example1Sol α t := by
  rw [example1Sol_eq_sq hα ht]; exact sq_nonneg _

/-- Nonnegativity of $\frac{3}{2} t^{\alpha/2} - t^4$ on $[0, 1]$ for $0 < \alpha < 1$. -/
theorem example1_factor_nonneg {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (3 / 2 : ℝ) * t ^ (α / 2) - t ^ 4 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [Real.zero_rpow (by linarith)]; norm_num
  · have hpow_le : t ^ 4 ≤ t ^ (α / 2) := by
      rw [← Real.rpow_natCast t 4]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 (by linarith)
    linarith [Real.rpow_nonneg ht.1 (α / 2)]

/-- Exact cancellation $-|y(t)|^{3/2} + (\frac{3}{2} t^{\alpha/2} - t^4)^3 = 0$ along
`example1Sol α` on $[0, 1]$ for $0 < \alpha < 1$. -/
theorem example1_nonlinear_cancel {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    -|example1Sol α t| ^ (3 / 2 : ℝ) + ((3 / 2 : ℝ) * t ^ (α / 2) - t ^ 4) ^ 3 = 0 := by
  let u : ℝ := (3 / 2 : ℝ) * t ^ (α / 2) - t ^ 4
  have hu : 0 ≤ u := example1_factor_nonneg hα0 hα1 ht
  have hsol : |example1Sol α t| = u ^ (2 : ℝ) := by
    rw [example1Sol_eq_sq hα0.le ht.1, abs_of_nonneg (sq_nonneg u),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrpow : (u ^ (2 : ℝ)) ^ (3 / 2 : ℝ) = u ^ 3 := by
    rw [← Real.rpow_mul hu, show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  change -|example1Sol α t| ^ (3 / 2 : ℝ) + u ^ 3 = 0; rw [hsol, hrpow, neg_add_cancel]

/-- Along `example1Sol α` on $[0, 1]$, `example1RHS` reduces to three fractional power terms. -/
theorem example1RHS_comp_example1Sol {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : example1RHS α t (example1Sol α t) =
      ((Nat.factorial 8 : ℝ) / Real.Gamma (9 - α)) * t ^ (8 - α) -
        3 * (Real.Gamma (5 + α / 2) / Real.Gamma (5 - α / 2)) * t ^ (4 - α / 2) +
        (9 / 4 : ℝ) * Real.Gamma (α + 1) := by
  have hcancel := example1_nonlinear_cancel hα0 hα1 ht; rw [example1RHS_def]; linarith

/-- **Caputo IVP solution**: for $0 < \alpha < 1$, `example1Sol α` solves
the Caputo fractional initial value problem on $[0, 1]$ with right-hand side `example1RHS α`. -/
theorem isCaputoIVPSolution_example1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsCaputoIVPSolution α 1 (example1RHS α) 0 (example1Sol α) := by
  rw [isCaputoIVPSolution_iff]; refine ⟨example1Sol_zero hα0, fun t ht ↦ ?_⟩
  rw [example1RHS_comp_example1Sol hα0 hα1 (Ioc_subset_Icc_self ht), caputoDeriv_def]
  let d₁ : ℝ → ℝ := (8 : ℝ) • fun s ↦ s ^ (7 : ℝ)
  let d₂ : ℝ → ℝ := (3 * (4 + α / 2)) • fun s ↦ s ^ (3 + α / 2)
  let d₃ : ℝ → ℝ := ((9 / 4 : ℝ) * α) • fun s ↦ s ^ (α - 1)
  have hcongr : riemannLiouvilleIntegral (1 - α) 0 (deriv (example1Sol α)) t =
      riemannLiouvilleIntegral (1 - α) 0 (d₁ - d₂ + d₃) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦ by
      have hd : HasDerivAt (example1Sol α)
          (8 * s ^ ((8 : ℝ) - 1) - 3 * ((4 + α / 2) * s ^ (4 + α / 2 - 1)) +
            (9 / 4) * (α * s ^ (α - 1))) s := by
        rw [show example1Sol α = fun u ↦ u ^ (8 : ℝ) - 3 * u ^ (4 + α / 2) + (9 / 4) * u ^ α
          from funext (example1Sol_def α)]
        exact ((Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).sub
          ((Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).const_mul 3)).add
          ((Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).const_mul (9 / 4))
      rw [hd.deriv]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, d₁, d₂, d₃, smul_eq_mul,
        show (8 : ℝ) - 1 = 7 by ring, show 4 + α / 2 - 1 = 3 + α / 2 by ring]; ring
  have hi₁ := (riemannLiouvilleIntegrable_rpow (δ := 7) (sub_pos.mpr hα1) (by norm_num)
    ht.1.le).smul 8
  have hi₂ := (riemannLiouvilleIntegrable_rpow (δ := 3 + α / 2) (sub_pos.mpr hα1) (by linarith)
    ht.1.le).smul (3 * (4 + α / 2))
  have hi₃ := (riemannLiouvilleIntegrable_rpow (δ := α - 1) (sub_pos.mpr hα1) (by linarith)
    ht.1.le).smul ((9 / 4 : ℝ) * α)
  rw [hcongr, riemannLiouvilleIntegral_add (hi₁.sub hi₂) hi₃, riemannLiouvilleIntegral_sub hi₁ hi₂]
  simp only [riemannLiouvilleIntegral_const_smul, smul_eq_mul]
  rw [riemannLiouvilleIntegral_zero_rpow (β := 7) (sub_pos.mpr hα1) (by norm_num) ht.1,
    riemannLiouvilleIntegral_zero_rpow (β := 3 + α / 2) (sub_pos.mpr hα1) (by linarith) ht.1,
    riemannLiouvilleIntegral_zero_rpow (β := α - 1) (sub_pos.mpr hα1) (by linarith) ht.1]
  have hG8 : (8 : ℝ) * Real.Gamma ((7 : ℝ) + 1) = (Nat.factorial 8 : ℝ) := by
    rw [show (7 : ℝ) + 1 = 8 by ring, ← Real.Gamma_add_one (by norm_num : (8 : ℝ) ≠ 0)]
    exact_mod_cast Real.Gamma_nat_eq_factorial 8
  have hG5 : (4 + α / 2) * Real.Gamma (3 + α / 2 + 1) = Real.Gamma (5 + α / 2) := by
    rw [show 3 + α / 2 + 1 = 4 + α / 2 by ring,
      ← Real.Gamma_add_one (by linarith : 4 + α / 2 ≠ 0), show 4 + α / 2 + 1 = 5 + α / 2 by ring]
  have hGα : α * Real.Gamma (α - 1 + 1) = Real.Gamma (α + 1) := by
    rw [sub_add_cancel, ← Real.Gamma_add_one hα0.ne']
  rw [show 1 - α + 7 + 1 = 9 - α by ring, show 1 - α + 7 = 8 - α by ring,
    show 1 - α + (3 + α / 2) + 1 = 5 - α / 2 by ring, show 1 - α + (3 + α / 2) = 4 - α / 2 by ring,
    show 1 - α + (α - 1) + 1 = 1 by ring, show 1 - α + (α - 1) = 0 by ring,
    Real.Gamma_one, div_one, Real.rpow_zero, mul_one, ← hG8, ← hG5, ← hGα]; ring

/-- **Volterra IVP solution**: for $0 < \alpha < 1$, `example1Sol α`
solves the equivalent Volterra fractional integral equation on $[0, 1]$. -/
theorem isVolterraIVPSolution_example1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsVolterraIVPSolution α 1 (example1RHS α) 0 (example1Sol α) := by
  rw [isVolterraIVPSolution_iff]; intro t ht; rw [zero_add]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [example1Sol_zero hα0, riemannLiouvilleIntegral_same]
  · let c₁ : ℝ := (Nat.factorial 8 : ℝ) / Real.Gamma (9 - α)
    let c₂ : ℝ := 3 * (Real.Gamma (5 + α / 2) / Real.Gamma (5 - α / 2))
    let c₃ : ℝ := (9 / 4 : ℝ) * Real.Gamma (α + 1)
    have hcongr : riemannLiouvilleIntegral α 0 (fun s ↦ example1RHS α s (example1Sol α s)) t =
        riemannLiouvilleIntegral α 0
          ((c₁ • fun s : ℝ ↦ s ^ (8 - α)) - (c₂ • fun s : ℝ ↦ s ^ (4 - α / 2)) +
            fun _ : ℝ ↦ c₃) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ by
        rw [example1RHS_comp_example1Sol hα0 hα1 ⟨hs.1.le, hs.2.le.trans ht.2⟩]
        simp [c₁, c₂, c₃, smul_eq_mul]
    have hi1 := (riemannLiouvilleIntegrable_rpow (δ := 8 - α) hα0 (by linarith) ht.1).smul c₁
    have hi2 := (riemannLiouvilleIntegrable_rpow (δ := 4 - α / 2) hα0 (by linarith) ht.1).smul c₂
    have hi3 : RiemannLiouvilleIntegrable α 0 (fun _ : ℝ ↦ c₃) t :=
      ContinuousOn.riemannLiouvilleIntegrable hα0 continuousOn_const
    rw [hcongr, riemannLiouvilleIntegral_add (hi1.sub hi2) hi3,
      riemannLiouvilleIntegral_sub hi1 hi2, riemannLiouvilleIntegral_const_smul,
      riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_const hα0 ht.1 c₃,
      riemannLiouvilleIntegral_zero_rpow (β := 8 - α) hα0 (by linarith) ht_pos,
      riemannLiouvilleIntegral_zero_rpow (β := 4 - α / 2) hα0 (by linarith) ht_pos]
    simp only [smul_eq_mul, sub_zero, c₁, c₂, c₃]
    have hG9_eq : Real.Gamma (α + (8 - α) + 1) = (Nat.factorial 8 : ℝ) := by
      rw [show α + (8 - α) + 1 = (8 : ℝ) + 1 by ring]; exact_mod_cast Real.Gamma_nat_eq_factorial 8
    have hG9_ne : (Nat.factorial 8 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 8)
    have hG9α_ne : Real.Gamma (9 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG5p_ne : Real.Gamma (5 + α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG5m_ne : Real.Gamma (5 - α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGα1_ne : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hG9_eq, show 8 - α + 1 = 9 - α by ring, show α + (8 - α) = 8 by ring,
      show 4 - α / 2 + 1 = 5 - α / 2 by ring, show α + (4 - α / 2) + 1 = 5 + α / 2 by ring,
      show α + (4 - α / 2) = 4 + α / 2 by ring, example1Sol_def]
    have h1 : (Nat.factorial 8 : ℝ) / Real.Gamma (9 - α) *
        (Real.Gamma (9 - α) / (Nat.factorial 8 : ℝ)) = 1 := by
      rw [div_mul_div_cancel₀ hG9α_ne, div_self hG9_ne]
    have h2 : (Real.Gamma (5 + α / 2) / Real.Gamma (5 - α / 2)) *
        (Real.Gamma (5 - α / 2) / Real.Gamma (5 + α / 2)) = 1 := by
      rw [div_mul_div_cancel₀ hG5m_ne, div_self hG5p_ne]
    have h3 : (Real.Gamma (α + 1))⁻¹ * Real.Gamma (α + 1) = 1 := inv_mul_cancel₀ hGα1_ne
    linear_combination -t ^ (8 : ℝ) * h1 + 3 * t ^ (4 + α / 2) * h2 - (9 / 4 : ℝ) * t ^ α * h3

/-- Specialization of `isCaputoIVPSolution_example1` at $\alpha = 3 / 10$ ($0.3$). -/
theorem isCaputoIVPSolution_example1_three_tenths :
    IsCaputoIVPSolution (3 / 10) 1 (example1RHS (3 / 10)) 0 (example1Sol (3 / 10)) :=
  isCaputoIVPSolution_example1 (by norm_num) (by norm_num)

/-- Specialization of `isVolterraIVPSolution_example1` at $\alpha = 3 / 10$ ($0.3$). -/
theorem isVolterraIVPSolution_example1_three_tenths :
    IsVolterraIVPSolution (3 / 10) 1 (example1RHS (3 / 10)) 0 (example1Sol (3 / 10)) :=
  isVolterraIVPSolution_example1 (by norm_num) (by norm_num)

end Example1

/-! ### 4. Example 2 — Stiff Linear $2 \times 2$ Mittag-Leffler System -/

section Example2

/-- Stiff $2 \times 2$ coefficient matrix $\begin{pmatrix} -50 & 0 \\ -49 & -1 \end{pmatrix}$. -/
def example2Matrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-50 : ℝ), 0], ![-49, -1]]
lemma example2Matrix_def : example2Matrix = Matrix.of ![![(-50 : ℝ), 0], ![-49, -1]] := rfl
@[simp, grind =] theorem example2Matrix_zero_zero : example2Matrix 0 0 = -50 := rfl
@[simp, grind =] theorem example2Matrix_zero_one : example2Matrix 0 1 = 0 := rfl
@[simp, grind =] theorem example2Matrix_one_zero : example2Matrix 1 0 = -49 := rfl
@[simp, grind =] theorem example2Matrix_one_one : example2Matrix 1 1 = -1 := rfl

/-- Linear vector field $y \mapsto A y$ on `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def example2RHS (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin example2Matrix y
lemma example2RHS_def (y : EuclideanSpace ℝ (Fin 2)) :
    example2RHS y = Matrix.toEuclideanLin example2Matrix y := rfl
@[simp, grind =] theorem example2RHS_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    example2RHS y 0 = -50 * y 0 := by rw [example2RHS_def, toEuclideanLin_apply_zero]; simp
@[simp, grind =] theorem example2RHS_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    example2RHS y 1 = -49 * y 0 - y 1 := by
  rw [example2RHS_def, toEuclideanLin_apply_one]; simp; ring

/-- Initial state $y(0) = (2, 3)^\top$. -/
noncomputable def example2Init : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
lemma example2Init_def : example2Init = WithLp.toLp 2 ![2, 3] := rfl
@[simp, grind =] theorem example2Init_apply_zero : example2Init 0 = 2 := rfl
@[simp, grind =] theorem example2Init_apply_one : example2Init 1 = 3 := rfl

/-- Exact Mittag-Leffler solution:
$y(t) = (2 E_{1/2}(-50 t^{1/2}),\, 2 E_{1/2}(-50 t^{1/2}) + E_{1/2}(-t^{1/2}))^\top$. -/
noncomputable def example2Sol (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * Real.mittagLefflerOne (1 / 2) (-50 * t ^ (1 / 2 : ℝ)),
    2 * Real.mittagLefflerOne (1 / 2) (-50 * t ^ (1 / 2 : ℝ)) +
      Real.mittagLefflerOne (1 / 2) (-t ^ (1 / 2 : ℝ))]
lemma example2Sol_def (t : ℝ) :
    example2Sol t = WithLp.toLp 2 ![2 * Real.mittagLefflerOne (1 / 2) (-50 * t ^ (1 / 2 : ℝ)),
      2 * Real.mittagLefflerOne (1 / 2) (-50 * t ^ (1 / 2 : ℝ)) +
        Real.mittagLefflerOne (1 / 2) (-t ^ (1 / 2 : ℝ))] := rfl
@[simp, grind =] theorem example2Sol_apply_zero (t : ℝ) :
    example2Sol t 0 = 2 * Real.mittagLefflerOne (1 / 2) (-50 * t ^ (1 / 2 : ℝ)) := rfl
@[simp, grind =] theorem example2Sol_apply_one (t : ℝ) :
    example2Sol t 1 = 2 * Real.mittagLefflerOne (1 / 2) (-50 * t ^ (1 / 2 : ℝ)) +
      Real.mittagLefflerOne (1 / 2) (-t ^ (1 / 2 : ℝ)) := rfl
@[simp, grind =] theorem example2Sol_zero : example2Sol 0 = example2Init :=
  ext_fin2 (by simp) (by simp; norm_num)

/-- **Autonomous Caputo IVP solution**: `example2Sol` solves the stiff
linear autonomous Caputo FDE-IVP of order $1 / 2$ on $[0, 20]$. -/
theorem isAutoCaputoIVPSolution_example2 :
    IsAutoCaputoIVPSolution (1 / 2) 20 example2RHS example2Init example2Sol := by
  rw [isAutoCaputoIVPSolution_iff]; refine ⟨example2Sol_zero, fun t ht ↦ ?_⟩
  have hdiff_ml : ∀ (w s : ℝ), s ∈ Ioo 0 t →
      DifferentiableAt ℝ (fun u : ℝ ↦ Real.mittagLefflerOne (1 / 2) (w * u ^ (1 / 2 : ℝ))) s :=
    fun w s hs ↦ (Real.hasDerivAt_mittagLefflerOne_mul_rpow (by norm_num) w hs.1).differentiableAt
  have hsol1_eq : (fun u : ℝ ↦ example2Sol u 1) =
      fun u : ℝ ↦ 2 * Real.mittagLefflerOne (1 / 2) (-50 * u ^ (1 / 2 : ℝ)) +
        Real.mittagLefflerOne (1 / 2) ((-1) * u ^ (1 / 2 : ℝ)) := by ext u; simp
  have hdiff : ∀ s ∈ Ioo 0 t, ∀ i : Fin 2, DifferentiableAt ℝ (fun u ↦ example2Sol u i) s := by
    intro s hs; refine Fin.forall_fin_two.mpr ⟨(hdiff_ml (-50) s hs).const_mul 2, ?_⟩
    rw [hsol1_eq]; exact ((hdiff_ml (-50) s hs).const_mul 2).fun_add (hdiff_ml (-1) s hs)
  have hint0 : RiemannLiouvilleIntegrable (1 - 1 / 2) 0
      (deriv fun u ↦ 2 * Real.mittagLefflerOne (1 / 2) (-50 * u ^ (1 / 2 : ℝ))) t := by
    have hbase := (riemannLiouvilleIntegrable_deriv_mittagLefflerOne (w := -50)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) ht.1.le).smul 2
    rw [riemannLiouvilleIntegrable_iff] at hbase ⊢
    exact hbase.congr_fun (fun _ _ ↦ by simp [deriv_const_mul_field, smul_eq_mul]) measurableSet_Ioo
  have hint1_b := riemannLiouvilleIntegrable_deriv_mittagLefflerOne (α := 1 / 2) (w := -1)
    (by norm_num) (by norm_num) ht.1.le
  have hint : ∀ i : Fin 2, RiemannLiouvilleIntegrable (1 - 1 / 2) 0
      (deriv fun u ↦ example2Sol u i) t := by
    refine Fin.forall_fin_two.mpr ⟨hint0, ?_⟩; rw [hsol1_eq]
    have hbase := hint0.add hint1_b; rw [riemannLiouvilleIntegrable_iff] at hbase ⊢
    refine hbase.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo; dsimp only [Pi.add_apply]
    rw [deriv_fun_add ((hdiff_ml (-50) s hs).const_mul 2) (hdiff_ml (-1) s hs)]
  refine ext_fin2 ?_ ?_
  · rw [caputoDeriv_piLp_apply hdiff hint 0]
    simp only [example2Sol_apply_zero, example2RHS_apply_zero]
    rw [caputoDeriv_const_mul_eq,
      caputoDeriv_mittagLefflerOne_mul_rpow (by norm_num) (by norm_num) ht.1]; ring
  · rw [caputoDeriv_piLp_apply hdiff hint 1, hsol1_eq,
      caputoDeriv_add_of_differentiableOn (fun s hs ↦ (hdiff_ml (-50) s hs).const_mul 2)
        (hdiff_ml (-1)) hint0 hint1_b, caputoDeriv_const_mul_eq,
      caputoDeriv_mittagLefflerOne_mul_rpow (by norm_num) (by norm_num) ht.1,
      caputoDeriv_mittagLefflerOne_mul_rpow (by norm_num) (by norm_num) ht.1]
    simp only [example2RHS_apply_one, example2Sol_apply_zero, example2Sol_apply_one, neg_one_mul]
    ring

/-- **Autonomous Volterra IVP solution**: `example2Sol` solves the
equivalent autonomous Volterra integral equation of order $1 / 2$ on $[0, 20]$. -/
theorem isAutoVolterraIVPSolution_example2 :
    IsAutoVolterraIVPSolution (1 / 2) 20 example2RHS example2Init example2Sol := by
  rw [isAutoVolterraIVPSolution_iff]; intro t ht
  have hcont_ml : ∀ w : ℝ,
      Continuous (fun s : ℝ ↦ Real.mittagLefflerOne (1 / 2) (w * s ^ (1 / 2 : ℝ))) :=
    fun w ↦ (Real.contDiff_mittagLefflerOne (by norm_num)).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)))
  let g₁ : ℝ → ℝ := fun s ↦ -50 * Real.mittagLefflerOne (1 / 2) (-50 * s ^ (1 / 2 : ℝ))
  let g₂ : ℝ → ℝ := fun s ↦ (-1) * Real.mittagLefflerOne (1 / 2) ((-1) * s ^ (1 / 2 : ℝ))
  have hrhs0 : (fun s : ℝ ↦ example2RHS (example2Sol s) 0) = (2 : ℝ) • g₁ := by
    ext s; simp [g₁, smul_eq_mul]; ring
  have hrhs1 : (fun s : ℝ ↦ example2RHS (example2Sol s) 1) = (2 : ℝ) • g₁ + g₂ := by
    ext s; simp [g₁, g₂, smul_eq_mul]; ring
  have hi₁ : RiemannLiouvilleIntegrable (1 / 2) 0 ((2 : ℝ) • g₁) t :=
    (ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
      (continuous_const.mul (hcont_ml (-50))).continuousOn).smul 2
  have hi₂ : RiemannLiouvilleIntegrable (1 / 2) 0 g₂ t :=
    ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
      (continuous_const.mul (hcont_ml (-1))).continuousOn
  have hint : ∀ i : Fin 2, RiemannLiouvilleIntegrable (1 / 2) 0
      (fun s ↦ example2RHS (example2Sol s) i) t :=
    Fin.forall_fin_two.mpr ⟨by rw [hrhs0]; exact hi₁, by rw [hrhs1]; exact hi₁.add hi₂⟩
  refine ext_fin2 ?_ ?_
  · rw [PiLp.add_apply, riemannLiouvilleIntegral_piLp_apply hint 0, hrhs0,
      riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_mittagLefflerOne_mul_rpow (w := -50) (by norm_num) ht.1]
    simp only [example2Sol_apply_zero, example2Init_apply_zero]; ring
  · rw [PiLp.add_apply, riemannLiouvilleIntegral_piLp_apply hint 1, hrhs1,
      riemannLiouvilleIntegral_add hi₁ hi₂, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_mittagLefflerOne_mul_rpow (w := -50) (by norm_num) ht.1,
      riemannLiouvilleIntegral_mittagLefflerOne_mul_rpow (w := -1) (by norm_num) ht.1]
    simp only [example2Sol_apply_one, example2Init_apply_one, neg_one_mul]; ring

end Example2

/-! ### 5. Example 3 — Nonlinear $2$-Component System of Order $1 / 3$ -/

section Example3

/-- Right-hand side of the nonlinear $2$-component Caputo FDE-IVP of order $1 / 3$. -/
noncomputable def example3RHS (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(t / 10) * (y 0 ^ 3 - (Real.sqrt (y 1) + 1) ^ 3) +
      (Real.Gamma (5 / 3) / Real.Gamma (4 / 3)) * t ^ (1 / 3 : ℝ),
    (1 / 3) * (y 1 ^ 3 - (y 0 - 1) ^ 6) + Real.Gamma (7 / 3) * t]
lemma example3RHS_def (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    example3RHS t y = WithLp.toLp 2 ![(t / 10) * (y 0 ^ 3 - (Real.sqrt (y 1) + 1) ^ 3) +
        (Real.Gamma (5 / 3) / Real.Gamma (4 / 3)) * t ^ (1 / 3 : ℝ),
      (1 / 3) * (y 1 ^ 3 - (y 0 - 1) ^ 6) + Real.Gamma (7 / 3) * t] := rfl
@[simp, grind =] theorem example3RHS_apply_zero (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    example3RHS t y 0 = (t / 10) * (y 0 ^ 3 - (Real.sqrt (y 1) + 1) ^ 3) +
      (Real.Gamma (5 / 3) / Real.Gamma (4 / 3)) * t ^ (1 / 3 : ℝ) := rfl
@[simp, grind =] theorem example3RHS_apply_one (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    example3RHS t y 1 = (1 / 3) * (y 1 ^ 3 - (y 0 - 1) ^ 6) + Real.Gamma (7 / 3) * t := rfl

/-- Initial state $y(0) = (1, 0)^\top$. -/
noncomputable def example3Init : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
lemma example3Init_def : example3Init = WithLp.toLp 2 ![1, 0] := rfl
@[simp, grind =] theorem example3Init_apply_zero : example3Init 0 = 1 := rfl
@[simp, grind =] theorem example3Init_apply_one : example3Init 1 = 0 := rfl

/-- Exact analytical solution $y(t) = (t^{2/3} + 1,\, t^{4/3})^\top$.
-/
noncomputable def example3Sol (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t ^ (2 / 3 : ℝ) + 1, t ^ (4 / 3 : ℝ)]
lemma example3Sol_def (t : ℝ) :
    example3Sol t = WithLp.toLp 2 ![t ^ (2 / 3 : ℝ) + 1, t ^ (4 / 3 : ℝ)] := rfl
@[simp, grind =] theorem example3Sol_apply_zero (t : ℝ) : example3Sol t 0 = t ^ (2 / 3 : ℝ) + 1 :=
  rfl
@[simp, grind =] theorem example3Sol_apply_one (t : ℝ) : example3Sol t 1 = t ^ (4 / 3 : ℝ) := rfl
@[simp, grind =] theorem example3Sol_zero : example3Sol 0 = example3Init := by
  refine ext_fin2 ?_ ?_ <;>
    simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]

/-- Exact cancellation of the first nonlinear coupling term along `example3Sol` for $0 \le t$. -/
theorem example3_nonlinear_cancel_first {t : ℝ} (ht : 0 ≤ t) :
    (example3Sol t 0) ^ 3 - (Real.sqrt (example3Sol t 1) + 1) ^ 3 = 0 := by
  simp only [example3Sol_apply_zero, example3Sol_apply_one]
  have hsq : t ^ (4 / 3 : ℝ) = (t ^ (2 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast (t ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul ht]; congr 1; norm_num
  rw [hsq, Real.sqrt_sq (Real.rpow_nonneg ht _), sub_self]

/-- Exact cancellation of the second nonlinear coupling term along `example3Sol` for $0 \le t$. -/
theorem example3_nonlinear_cancel_second {t : ℝ} (ht : 0 ≤ t) :
    (example3Sol t 1) ^ 3 - (example3Sol t 0 - 1) ^ 6 = 0 := by
  simp only [example3Sol_apply_zero, example3Sol_apply_one, add_sub_cancel_right]
  rw [← Real.rpow_natCast (t ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul ht,
    ← Real.rpow_natCast (t ^ (2 / 3 : ℝ)) 6, ← Real.rpow_mul ht]; norm_num

/-- **Caputo IVP solution**: `example3Sol` solves the nonlinear
$2$-component Caputo FDE-IVP of order $1 / 3$ on $[0, 1]$. -/
theorem isCaputoIVPSolution_example3 :
    IsCaputoIVPSolution (1 / 3) 1 example3RHS example3Init example3Sol := by
  rw [isCaputoIVPSolution_iff]; refine ⟨example3Sol_zero, fun t ht ↦ ?_⟩
  have hdiff : ∀ s ∈ Ioo 0 t, ∀ i : Fin 2, DifferentiableAt ℝ (fun u ↦ example3Sol u i) s :=
    fun s hs ↦ Fin.forall_fin_two.mpr
      ⟨((Real.hasDerivAt_rpow_const (p := 2 / 3) (Or.inl hs.1.ne')).differentiableAt).add_const 1,
        (Real.hasDerivAt_rpow_const (p := 4 / 3) (Or.inl hs.1.ne')).differentiableAt⟩
  have hint0 : RiemannLiouvilleIntegrable (1 - 1 / 3) 0
      (deriv fun u : ℝ ↦ u ^ (2 / 3 : ℝ) + 1) t := by
    have hbase := riemannLiouvilleIntegrable_deriv_rpow
      (by norm_num : (1 / 3 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2 / 3) ht.1.le
    rw [riemannLiouvilleIntegrable_iff] at hbase ⊢
    exact hbase.congr_fun (fun _ _ ↦ by simp [deriv_add_const]) measurableSet_Ioo
  have hint : ∀ i : Fin 2, RiemannLiouvilleIntegrable (1 - 1 / 3) 0
      (deriv fun u ↦ example3Sol u i) t :=
    Fin.forall_fin_two.mpr ⟨hint0,
      riemannLiouvilleIntegrable_deriv_rpow (by norm_num) (by norm_num) ht.1.le⟩
  refine ext_fin2 ?_ ?_
  · rw [caputoDeriv_piLp_apply hdiff hint 0]; simp only [example3Sol_apply_zero]
    have hadd := caputoDeriv_add_of_differentiableOn (α := 1 / 3) (t := t)
      (f := fun s : ℝ ↦ s ^ (2 / 3 : ℝ)) (g := fun _ : ℝ ↦ (1 : ℝ))
      (fun s hs ↦ (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).differentiableAt)
      (fun _ _ ↦ differentiableAt_const 1)
      (riemannLiouvilleIntegrable_deriv_rpow (by norm_num) (by norm_num) ht.1.le)
      (by simp [riemannLiouvilleIntegrable_iff])
    have hc1 := example3_nonlinear_cancel_first ht.1.le
    simp only [example3Sol_apply_zero, example3Sol_apply_one] at hc1
    rw [hadd, caputoDeriv_const, add_zero, caputoDeriv_zero_rpow (by norm_num) (by norm_num) ht.1,
      example3RHS_apply_zero, example3Sol_apply_zero, example3Sol_apply_one, hc1]; norm_num
  · rw [caputoDeriv_piLp_apply hdiff hint 1]; simp only [example3Sol_apply_one]
    have hc2 := example3_nonlinear_cancel_second ht.1.le
    simp only [example3Sol_apply_zero, example3Sol_apply_one] at hc2
    rw [caputoDeriv_zero_rpow (by norm_num) (by norm_num) ht.1,
      example3RHS_apply_one, example3Sol_apply_zero, example3Sol_apply_one, hc2,
      show (4 / 3 : ℝ) + 1 - 1 / 3 = 2 by ring, show (4 / 3 : ℝ) + 1 = 7 / 3 by ring,
      show (4 / 3 : ℝ) - 1 / 3 = 1 by ring, gamma_two_eq_one, div_one, Real.rpow_one]; ring

/-- **Volterra IVP solution**: `example3Sol` solves the equivalent
Volterra integral equation of order $1 / 3$ on $[0, 1]$. -/
theorem isVolterraIVPSolution_example3 :
    IsVolterraIVPSolution (1 / 3) 1 example3RHS example3Init example3Sol := by
  rw [isVolterraIVPSolution_iff]; intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have hfun0 : ∀ s : ℝ, 0 ≤ s → example3RHS s (example3Sol s) 0 =
        (Real.Gamma (5 / 3) / Real.Gamma (4 / 3)) * s ^ (1 / 3 : ℝ) := fun s hs ↦ by
      have hc1 := example3_nonlinear_cancel_first hs
      simp only [example3Sol_apply_zero, example3Sol_apply_one] at hc1
      rw [example3RHS_apply_zero, example3Sol_apply_zero, example3Sol_apply_one, hc1]; ring
    have hfun1 : ∀ s : ℝ, 0 ≤ s → example3RHS s (example3Sol s) 1 = Real.Gamma (7 / 3) * s :=
      fun s hs ↦ by
        have hc2 := example3_nonlinear_cancel_second hs
        simp only [example3Sol_apply_zero, example3Sol_apply_one] at hc2
        rw [example3RHS_apply_one, example3Sol_apply_zero, example3Sol_apply_one, hc2]; ring
    have hint : ∀ i : Fin 2, RiemannLiouvilleIntegrable (1 / 3) 0
        (fun s ↦ example3RHS s (example3Sol s) i) t :=
      Fin.forall_fin_two.mpr
        ⟨ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
            ((continuous_const.mul (continuous_id.rpow_const fun _ ↦
              Or.inr (by norm_num))).continuousOn.congr fun s hs ↦ hfun0 s hs.1),
          ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
            ((continuous_const.mul continuous_id).continuousOn.congr fun s hs ↦ hfun1 s hs.1)⟩
    refine ext_fin2 ?_ ?_
    · rw [PiLp.add_apply, riemannLiouvilleIntegral_piLp_apply hint 0]
      simp only [example3Sol_apply_zero, example3Init_apply_zero]
      have hcongr : riemannLiouvilleIntegral (1 / 3) 0
            (fun s ↦ example3RHS s (example3Sol s) 0) t =
          (Real.Gamma (5 / 3) / Real.Gamma (4 / 3)) *
            riemannLiouvilleIntegral (1 / 3) 0 (fun s : ℝ ↦ s ^ (1 / 3 : ℝ)) t := by
        rw [← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]
        exact riemannLiouvilleIntegral_congr fun s hs ↦ hfun0 s hs.1.le
      have hG4 : Real.Gamma (4 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have hG5 : Real.Gamma (5 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      rw [hcongr, riemannLiouvilleIntegral_zero_rpow (by norm_num) (by norm_num) ht_pos,
        show (1 / 3 : ℝ) + 1 / 3 + 1 = 5 / 3 by ring, show (1 / 3 : ℝ) + 1 = 4 / 3 by ring,
        show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by ring]
      field_simp [hG4, hG5]; ring
    · rw [PiLp.add_apply, riemannLiouvilleIntegral_piLp_apply hint 1]
      simp only [example3Sol_apply_one, example3Init_apply_one, zero_add]
      have hcongr : riemannLiouvilleIntegral (1 / 3) 0
            (fun s ↦ example3RHS s (example3Sol s) 1) t =
          Real.Gamma (7 / 3) *
            riemannLiouvilleIntegral (1 / 3) 0 (fun s : ℝ ↦ s ^ (1 : ℝ)) t := by
        rw [← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]
        exact riemannLiouvilleIntegral_congr fun s hs ↦ by
          rw [hfun1 s hs.1.le, Pi.smul_apply, smul_eq_mul, Real.rpow_one]
      have hG7 : Real.Gamma (7 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      rw [hcongr, riemannLiouvilleIntegral_zero_rpow (by norm_num) (by norm_num) ht_pos,
        show (1 / 3 : ℝ) + 1 + 1 = 7 / 3 by ring, show (1 : ℝ) + 1 = 2 by ring,
        show (1 / 3 : ℝ) + 1 = 4 / 3 by ring, gamma_two_eq_one]
      field_simp [hG7]

end Example3

/-! ### 6. Example 4 — Fractional Brusselator Model -/

section Brusselator

/-- Autonomous polynomial vector field of the fractional Brusselator model:
$f(y_1, y_2) = (1 - 4 y_1 + y_1^2 y_2,\, 3 y_1 - y_1^2 y_2)^\top$. -/
noncomputable def brusselatorRHS (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 - 4 * y 0 + y 0 ^ 2 * y 1, 3 * y 0 - y 0 ^ 2 * y 1]
lemma brusselatorRHS_def (y : EuclideanSpace ℝ (Fin 2)) :
    brusselatorRHS y = WithLp.toLp 2 ![1 - 4 * y 0 + y 0 ^ 2 * y 1, 3 * y 0 - y 0 ^ 2 * y 1] := rfl
@[simp, grind =] theorem brusselatorRHS_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    brusselatorRHS y 0 = 1 - 4 * y 0 + y 0 ^ 2 * y 1 := rfl
@[simp, grind =] theorem brusselatorRHS_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    brusselatorRHS y 1 = 3 * y 0 - y 0 ^ 2 * y 1 := rfl

/-- Initial state $y(0) = (6 / 5,\, 14 / 5)^\top = (1.2, 2.8)^\top$.
-/
noncomputable def brusselatorInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6 / 5, 14 / 5]
lemma brusselatorInit_def : brusselatorInit = WithLp.toLp 2 ![6 / 5, 14 / 5] := rfl
@[simp, grind =] theorem brusselatorInit_apply_zero : brusselatorInit 0 = 6 / 5 := rfl
@[simp, grind =] theorem brusselatorInit_apply_one : brusselatorInit 1 = 14 / 5 := rfl

/-- Unique steady-state equilibrium: `brusselatorRHS y = 0` iff $y = (1, 3)^\top$. -/
theorem brusselatorRHS_eq_zero_iff (y : EuclideanSpace ℝ (Fin 2)) :
    brusselatorRHS y = 0 ↔ y = WithLp.toLp 2 ![1, 3] := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 : 1 - 4 * y 0 + y 0 ^ 2 * y 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 : 3 * y 0 - y 0 ^ 2 * y 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have hy0 : y 0 = 1 := by linarith
    have hy1 : y 1 = 3 := by rw [hy0] at h1; linarith
    exact ext_fin2 hy0 hy1
  · rintro rfl; exact ext_fin2 (by simp; norm_num) (by simp)

/-- Real-analytic regularity (`ContDiff ℝ ⊤`) of `brusselatorRHS` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_brusselatorRHS : ContDiff ℝ ⊤ brusselatorRHS :=
  contDiff_piLp' 2 (Fin.forall_fin_two.mpr ⟨by simp only [brusselatorRHS_apply_zero]; fun_prop,
    by simp only [brusselatorRHS_apply_one]; fun_prop⟩)

/-- Explicit $2 \times 2$ Jacobian matrix of `brusselatorRHS` at $y$:
$J(y) = \begin{pmatrix} -4 + 2 y_1 y_2 & y_1^2 \\ 3 - 2 y_1 y_2 & -y_1^2 \end{pmatrix}$. -/
def brusselatorJacobian (y : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-4 + 2 * y 0 * y 1, y 0 ^ 2], ![3 - 2 * y 0 * y 1, -(y 0 ^ 2)]]
lemma brusselatorJacobian_def (y : EuclideanSpace ℝ (Fin 2)) : brusselatorJacobian y =
    Matrix.of ![![-4 + 2 * y 0 * y 1, y 0 ^ 2], ![3 - 2 * y 0 * y 1, -(y 0 ^ 2)]] := rfl
@[simp, grind =] theorem brusselatorJacobian_zero_zero (y : EuclideanSpace ℝ (Fin 2)) :
    brusselatorJacobian y 0 0 = -4 + 2 * y 0 * y 1 := rfl
@[simp, grind =] theorem brusselatorJacobian_zero_one (y : EuclideanSpace ℝ (Fin 2)) :
    brusselatorJacobian y 0 1 = y 0 ^ 2 := rfl
@[simp, grind =] theorem brusselatorJacobian_one_zero (y : EuclideanSpace ℝ (Fin 2)) :
    brusselatorJacobian y 1 0 = 3 - 2 * y 0 * y 1 := rfl
@[simp, grind =] theorem brusselatorJacobian_one_one (y : EuclideanSpace ℝ (Fin 2)) :
    brusselatorJacobian y 1 1 = -(y 0 ^ 2) := rfl

/-- Fréchet derivative (`HasFDerivAt`) of `brusselatorRHS` represented by `brusselatorJacobian y`.
-/
theorem hasFDerivAt_brusselatorRHS (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt brusselatorRHS
      (Matrix.toEuclideanLin (brusselatorJacobian y)).toContinuousLinearMap y := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ y :=
    PiLp.hasFDerivAt_apply 2 y 0
  have hp₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p₁ y :=
    PiLp.hasFDerivAt_apply 2 y 1
  have hcubic : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 * x 1)
      ((y 0 * y 0) • p₁ + y 1 • (y 0 • p₀ + y 0 • p₀)) y :=
    ((hp₀.fun_mul hp₀).fun_mul hp₁).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp only; rw [sq])
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> rw [hasFDerivWithinAt_univ]
  · refine (((hasFDerivAt_const (1 : ℝ) y).fun_sub (hp₀.const_mul 4)).fun_add hcubic).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    change _ = Matrix.toEuclideanLin (brusselatorJacobian y) v 0
    rw [toEuclideanLin_apply_zero]; simp [p₀, p₁]; ring
  · refine ((hp₀.const_mul 3).fun_sub hcubic).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    change _ = Matrix.toEuclideanLin (brusselatorJacobian y) v 1
    rw [toEuclideanLin_apply_one]; simp [p₀, p₁]; ring

/-- Explicit Fréchet derivative formula `fderiv ℝ brusselatorRHS y` via `brusselatorJacobian y`. -/
theorem fderiv_brusselatorRHS (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ brusselatorRHS y =
      (Matrix.toEuclideanLin (brusselatorJacobian y)).toContinuousLinearMap :=
  (hasFDerivAt_brusselatorRHS y).fderiv

/-- Matrix representation of `fderiv ℝ brusselatorRHS y` equals `brusselatorJacobian y`. -/
theorem toMatrix_fderiv_brusselatorRHS (y : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin.symm (fderiv ℝ brusselatorRHS y).toLinearMap = brusselatorJacobian y := by
  rw [fderiv_brusselatorRHS]; exact Matrix.toEuclideanLin.symm_apply_apply (brusselatorJacobian y)

private lemma abs_mul_add_mul_le {a b v₀ v₁ A B N : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : |a| ≤ A) (hb : |b| ≤ B) (hv₀ : |v₀| ≤ N) (hv₁ : |v₁| ≤ N) :
    |a * v₀ + b * v₁| ≤ (A + B) * N := by
  have htri := abs_add_le (a * v₀) (b * v₁)
  rw [abs_mul, abs_mul] at htri
  calc |a * v₀ + b * v₁| ≤ |a| * |v₀| + |b| * |v₁| := htri
    _ ≤ A * N + B * N := add_le_add (mul_le_mul ha hv₀ (abs_nonneg _) hA)
        (mul_le_mul hb hv₁ (abs_nonneg _) hB)
    _ = (A + B) * N := by ring

/-- Quantitative Lipschitz bound for `brusselatorRHS` on every closed ball `Metric.closedBall 0 R`
with radius $0 \le R$, derived from the operator-norm bound of `brusselatorJacobian`. -/
theorem lipschitzOnWith_brusselatorRHS_closedBall {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨7 + 6 * R ^ 2, by positivity⟩ brusselatorRHS (Metric.closedBall 0 R) := by
  refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun y _ ↦ (hasFDerivAt_brusselatorRHS y).differentiableAt) (fun y hy ↦ ?_)
    (convex_closedBall 0 R); rw [fderiv_brusselatorRHS]
  have hy_norm : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hcoord : ∀ (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), |u i| ≤ ‖u‖ := fun u i ↦ by
    simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (PiLp.nnNorm_apply_le u i)
  have hy01 : |y 0 * y 1| ≤ R ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul ((hcoord y 0).trans hy_norm) ((hcoord y 1).trans hy_norm)
      (abs_nonneg _) hR
  have hy0_sq : |y 0 ^ 2| ≤ R ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hcoord y 0).trans hy_norm) 2
  refine ContinuousLinearMap.opNNNorm_le_bound _ ⟨7 + 6 * R ^ 2, by positivity⟩ fun v ↦ ?_
  rw [← NNReal.coe_le_coe]; simp only [coe_nnNorm]
  let w := (Matrix.toEuclideanLin (brusselatorJacobian y)).toContinuousLinearMap v
  have hw0 : |w 0| ≤ (4 + 3 * R ^ 2) * ‖v‖ := by
    change |Matrix.toEuclideanLin (brusselatorJacobian y) v 0| ≤ _
    rw [toEuclideanLin_apply_zero, brusselatorJacobian_zero_zero, brusselatorJacobian_zero_one]
    have h1 : |-4 + 2 * y 0 * y 1| ≤ 4 + 2 * R ^ 2 := by
      have htri := abs_add_le (-4 : ℝ) (2 * (y 0 * y 1))
      rw [abs_neg, show |(4 : ℝ)| = 4 by norm_num, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        ← mul_assoc] at htri; linarith
    exact (abs_mul_add_mul_le (by positivity) (sq_nonneg R) h1 hy0_sq (hcoord v 0)
      (hcoord v 1)).trans_eq (by ring)
  have hw1 : |w 1| ≤ (3 + 3 * R ^ 2) * ‖v‖ := by
    change |Matrix.toEuclideanLin (brusselatorJacobian y) v 1| ≤ _
    rw [toEuclideanLin_apply_one, brusselatorJacobian_one_zero, brusselatorJacobian_one_one]
    have h1 : |3 - 2 * y 0 * y 1| ≤ 3 + 2 * R ^ 2 := by
      have htri := abs_sub (3 : ℝ) (2 * (y 0 * y 1))
      rw [show |(3 : ℝ)| = 3 by norm_num, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        ← mul_assoc] at htri; linarith
    exact (abs_mul_add_mul_le (by positivity) (sq_nonneg R) h1 (by rwa [abs_neg]) (hcoord v 0)
      (hcoord v 1)).trans_eq (by ring)
  have hsq_norm : ‖w‖ ^ 2 ≤ ((7 + 6 * R ^ 2) * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
    exact (show |w 0| ^ 2 + |w 1| ^ 2 ≤ (|w 0| + |w 1|) ^ 2 by
      nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)]).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  exact le_of_sq_le_sq hsq_norm (by positivity)

/-- Local Lipschitzness of `brusselatorRHS` on `Metric.closedBall 0 R` for $0 \le R$. -/
theorem exists_lipschitzOnWith_brusselatorRHS_closedBall {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : NNReal, LipschitzOnWith L brusselatorRHS (Metric.closedBall 0 R) :=
  ⟨⟨7 + 6 * R ^ 2, by positivity⟩, lipschitzOnWith_brusselatorRHS_closedBall hR⟩

end Brusselator
end Papers.arxiv_2403_04916
