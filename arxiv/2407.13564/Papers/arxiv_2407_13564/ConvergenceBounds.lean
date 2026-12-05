module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13564.Case1Contraction
public import Papers.arxiv_2407_13564.DistanceEstimates
public import Papers.arxiv_2407_13564.FixedPoint
public import Papers.arxiv_2407_13564.FixedPointConvergence
public import Papers.arxiv_2407_13564.MainTheorem
public import Papers.arxiv_2407_13564.QuadraticCase

/-!
# Callback-Free Standalone Theorems for Fixed Points, Perturbed Rates, and Consensus Bias

Specializes the modular contraction, fixed-point, perturbation-decay, and consensus-bias bounds
directly to the two problem settings of `Gradient_push_v33.tex`
(`arXiv:2407.13564v1`), discharging all internal contraction and fixed-point-norm obligations:

- **Theorem 2.4**: unique fixed point $w^\alpha$ of $T_\alpha$ and uniform
  bound $\|w^\alpha\|_{\pi \otimes \mathbf{1}_d} \le
  \frac{1}{C} \|J(\nabla F(0))\|_{\pi \otimes \mathbf{1}_d}$ in Case 1
  (`existsUnique_fixedPoint_case1`) and Case 2 (`existsUnique_fixedPoint_case2`).
- **Theorem 2.5**: sharp finite-time perturbed linear convergence estimate
  $\|w_\alpha(t+1) - w^\alpha\|_{\pi \otimes \mathbf{1}_d} \le
  V_\alpha (1 - C \alpha)^{t+1} \|w(0) - w^\alpha\|_{\pi \otimes \mathbf{1}_d} + \mathcal{R}(t)$
  in Case 1 (`gpW_sub_fixedPoint_le_case1`, `gpW12_succ_sub_fixedPoint_le_case1`) and Case 2
  (`gpW_sub_fixedPoint_le_case2`, `gpW12_succ_sub_fixedPoint_le_case2`).
- **Proposition 5.5**: consensus residual bound with explicit uniform
  fixed-point bound $R = \frac{1}{C} \|J(\nabla F(0))\|_{\pi \otimes \mathbf{1}_d}$ in Case 1
  (`fixedPoint_consensus_error_le_case1`) and Case 2 (`fixedPoint_consensus_error_le_case2`).
- **Theorem 2.6**: fixed-point distance to $n\pi \otimes x_*$ with explicit
  $R = \frac{1}{C} \|J(\nabla F(0))\|_{\pi \otimes \mathbf{1}_d}$ in Case 1
  (`fixedPoint_sub_kronVec_opt_le_case1`) and Case 2 (`fixedPoint_sub_kronVec_opt_le_case2`).

## Main declarations

- `Papers.arxiv_2407_13564.existsUnique_fixedPoint_case1`,
  `Papers.arxiv_2407_13564.existsUnique_fixedPoint_case2` (Theorem `\label{thm-2-4}`)
- `Papers.arxiv_2407_13564.gpW_sub_fixedPoint_le_case1`,
  `Papers.arxiv_2407_13564.gpW12_succ_sub_fixedPoint_le_case1`,
  `Papers.arxiv_2407_13564.gpW_sub_fixedPoint_le_case2`,
  `Papers.arxiv_2407_13564.gpW12_succ_sub_fixedPoint_le_case2` (Theorem `\label{thm-2-5}`)
- `Papers.arxiv_2407_13564.fixedPoint_consensus_error_le_case1`,
  `Papers.arxiv_2407_13564.fixedPoint_consensus_error_le_case2` (Proposition `\label{pro-5-5}`)
- `Papers.arxiv_2407_13564.fixedPoint_sub_kronVec_opt_le_case1`,
  `Papers.arxiv_2407_13564.fixedPoint_sub_kronVec_opt_le_case2` (Theorem `\label{thm-2-6}`)

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 2 (`\label{thm-2-4}` at line 424, `\label{thm-2-5}` at line 434, `\label{thm-2-6}` at
  line 465).
- Section 3 (proof of Theorem `\label{thm-2-4}` at lines 800–836).
- Section 4 (proof of Theorem `\label{thm-2-5}` at lines 888–959).
- Section 5 (`\label{pro-5-5}` at line 1063 and proof of Theorem `\label{thm-2-6}` at lines
  1133–1151).

## Formalization Notes

In Theorem `\label{thm-2-6}` (line 468), the lower summation index in
$\sqrt{\sum_{k=1}^n 1/\pi_k}$ is printed as $k = 0$; `fixedPoint_sub_kronVec_opt_le_case1` and
`fixedPoint_sub_kronVec_opt_le_case2` sum over `k : Fin n`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section Case1StandaloneBounds

variable {n d : ℕ}

/-- Existence, uniqueness, and uniform norm bound for the fixed point $w^\alpha$ of $T_\alpha$
in the strongly convex smooth setting: for every $\alpha \in (0, \alpha_0]$ where
$\alpha_0 = \min_k \frac{2 n \pi_k}{L_k + \mu_k}$, $T_\alpha$ admits a unique fixed point $w^\alpha$
and $\|w^\alpha\|_{\pi \otimes \mathbf{1}_d} \le
\frac{1}{C} \|J(\nabla F(0))\|_{\pi \otimes \mathbf{1}_d}$. -/
theorem existsUnique_fixedPoint_case1 [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {α : ℝ} (hα : 0 < α) (hα_le : α ≤ case1StepBound hW.perronVec μ L) :
    let π := hW.perronVec
    let C := case1Rate π μ L
    let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
    ∃ wStar : Fin n → EuclideanSpace ℝ (Fin d),
      gradPushOp W π g α wStar = wStar ∧
      piVecNorm π wStar ≤ R ∧
      ∀ w' : Fin n → EuclideanSpace ℝ (Fin d),
        gradPushOp W π g α w' = w' → w' = wStar := by
  intro π C R
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hWπ : W *ᵥ π = π := hW.mulVec_perronVec
  have hC_pos : 0 < C := case1Rate_pos hπ hμ hL
  have hCα_le : C * α ≤ 1 := case1Rate_mul_le_one hπ hμ hL hα.le hα_le
  have hT : ∀ w v, piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - C * α) * piVecNorm π (w - v) :=
    fun w v ↦ gradPushOp_contraction_case1 hW.mem_colStochastic hπ hWπ hμ hL hf_sc hf_sm hα.le
      hα_le w v
  obtain ⟨wStar, ⟨hwStar_fp, hwStar_norm⟩, huniq⟩ :=
    existsUnique_fixedPoint_and_norm_le hπ hC_pos hα hCα_le hT
  refine ⟨wStar, hwStar_fp, hwStar_norm, fun w' hw'_fp ↦ ?_⟩
  have hw'_norm : piVecNorm π w' ≤ R := by
    rw [eq_fixedPointOp hπ hC_pos hα hCα_le hT hw'_fp]
    exact piVecNorm_fixedPointOp_le hπ hC_pos hα hCα_le hT
  exact huniq w' ⟨hw'_fp, hw'_norm⟩

private lemma fixedPoint_norm_le_case1 [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {α : ℝ} (hα : 0 < α) (hα_le : α ≤ case1StepBound hW.perronVec μ L)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W hW.perronVec g α wStar = wStar) :
    let π := hW.perronVec
    let C := case1Rate π μ L
    piVecNorm π wStar ≤ (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0)) := by
  intro π C
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hC_pos : 0 < C := case1Rate_pos hπ hμ hL
  have hCα_le : C * α ≤ 1 := case1Rate_mul_le_one hπ hμ hL hα.le hα_le
  have hT : ∀ w v, piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - C * α) * piVecNorm π (w - v) :=
    fun w v ↦ gradPushOp_contraction_case1 hW.mem_colStochastic hπ hW.mulVec_perronVec hμ hL
      hf_sc hf_sm hα.le hα_le w v
  rw [eq_fixedPointOp hπ hC_pos hα hCα_le hT hwStar_fp]
  exact piVecNorm_fixedPointOp_le hπ hC_pos hα hCα_le hT

/-- Sharp finite-time perturbed convergence bound for `gpW` to the unique fixed point $w^\alpha$
of $T_\alpha$ in the strongly convex smooth setting:
$\|w_\alpha(t+1) - w^\alpha\|_{\pi \otimes \mathbf{1}_d} \le
V_\alpha (1 - C \alpha)^{t+1} \|w_0 - w^\alpha\|_{\pi \otimes \mathbf{1}_d} + \mathcal{R}(t)$
for all $\alpha \in (0, \alpha_0]$ and $t \in \mathbb{N}$. -/
theorem gpW_sub_fixedPoint_le_case1 [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k)) :
    let π := hW.perronVec
    let α₀ := case1StepBound π μ L
    let C := case1Rate π μ L
    let Lmax := Finset.univ.sup' Finset.univ_nonempty L
    let ρ := piOpNorm π (W - wInfty π)
    let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
    ∃ a : ℝ, 0 < a ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∀ (w₀ wStar : Fin n → EuclideanSpace ℝ (Fin d)),
          gradPushOp W π g α wStar = wStar →
          ∀ t : ℕ,
            piVecNorm π (gpW W g α w₀ (t + 1) - wStar) ≤
              vAlpha C (a * Lmax) ρ α * (1 - C * α) ^ (t + 1) * piVecNorm π (w₀ - wStar) +
                gpRemainder C (a * Lmax) R ρ α t := by
  intro π α₀ C Lmax ρ R
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hLmax_pos : 0 < Lmax := (hL 0).trans_le (Finset.le_sup' L (Finset.mem_univ 0))
  have hg_lip : ∀ i x y, ‖g i x - g i y‖ ≤ Lmax * ‖x - y‖ := fun i x y ↦
    ((hf_sm i).lipschitz x y).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' L (Finset.mem_univ i)) (norm_nonneg _))
  obtain ⟨a, ha_pos, hP⟩ := pertOp_piVecNorm_le_of_isMixingMatrix hW hLmax_pos.le hg_lip
  refine ⟨a, ha_pos, fun α hα hα_le w₀ wStar hwStar_fp t ↦ ?_⟩
  have hα₀_pos : 0 < α₀ := case1StepBound_pos hπ hμ hL
  have hC_pos : 0 < C := case1Rate_pos hπ hμ hL
  have hCα₀ : C * α₀ < 1 :=
    (case1Rate_mul_le_half hπ hμ hL hα₀_pos.le le_rfl).trans_lt (by norm_num)
  have hT : ∀ w v, piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - C * α) * piVecNorm π (w - v) :=
    fun w v ↦ gradPushOp_contraction_case1 hW.mem_colStochastic hπ hW.mulVec_perronVec hμ hL
      hf_sc hf_sm hα.le hα_le w v
  have hwStar_norm : piVecNorm π wStar ≤ R :=
    fixedPoint_norm_le_case1 hW hμ hL hf_sc hf_sm hα hα_le hwStar_fp
  have hR_nn : 0 ≤ R := mul_nonneg (div_nonneg zero_le_one hC_pos.le) (piVecNorm_nonneg _ _)
  exact gpW_sub_fixedPoint_le hπ hC_pos hα.le hα_le hCα₀ (mul_nonneg ha_pos.le hLmax_pos.le) hR_nn
    (piOpNorm_nonneg _) (piOpNorm_sub_wInfty_lt_one hW) hwStar_fp hwStar_norm hT hP w₀ t

/-- Sharp finite-time perturbed convergence bound for literal gradient-push iterates `gpW12` to
the unique fixed point $w^\alpha$ of $T_\alpha$ in the strongly convex smooth setting. -/
theorem gpW12_succ_sub_fixedPoint_le_case1 [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k)) :
    let π := hW.perronVec
    let α₀ := case1StepBound π μ L
    let C := case1Rate π μ L
    let Lmax := Finset.univ.sup' Finset.univ_nonempty L
    let ρ := piOpNorm π (W - wInfty π)
    let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
    ∃ a : ℝ, 0 < a ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∀ (x₀ wStar : Fin n → EuclideanSpace ℝ (Fin d)),
          gradPushOp W π g α wStar = wStar →
          ∀ t : ℕ,
            piVecNorm π (gpW12 W g α x₀ (t + 2) - wStar) ≤
              vAlpha C (a * Lmax) ρ α * (1 - C * α) ^ (t + 1) *
                  piVecNorm π (gpW12 W g α x₀ 1 - wStar) +
                gpRemainder C (a * Lmax) R ρ α t := by
  intro π α₀ C Lmax ρ R
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hLmax_pos : 0 < Lmax := (hL 0).trans_le (Finset.le_sup' L (Finset.mem_univ 0))
  have hg_lip : ∀ i x y, ‖g i x - g i y‖ ≤ Lmax * ‖x - y‖ := fun i x y ↦
    ((hf_sm i).lipschitz x y).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' L (Finset.mem_univ i)) (norm_nonneg _))
  obtain ⟨a, ha_pos, hP⟩ := pertOp_piVecNorm_le_of_isMixingMatrix hW hLmax_pos.le hg_lip
  refine ⟨a, ha_pos, fun α hα hα_le x₀ wStar hwStar_fp t ↦ ?_⟩
  have hα₀_pos : 0 < α₀ := case1StepBound_pos hπ hμ hL
  have hC_pos : 0 < C := case1Rate_pos hπ hμ hL
  have hCα₀ : C * α₀ < 1 :=
    (case1Rate_mul_le_half hπ hμ hL hα₀_pos.le le_rfl).trans_lt (by norm_num)
  have hT : ∀ w v, piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - C * α) * piVecNorm π (w - v) :=
    fun w v ↦ gradPushOp_contraction_case1 hW.mem_colStochastic hπ hW.mulVec_perronVec hμ hL
      hf_sc hf_sm hα.le hα_le w v
  have hwStar_norm : piVecNorm π wStar ≤ R :=
    fixedPoint_norm_le_case1 hW hμ hL hf_sc hf_sm hα hα_le hwStar_fp
  have hR_nn : 0 ≤ R := mul_nonneg (div_nonneg zero_le_one hC_pos.le) (piVecNorm_nonneg _ _)
  exact gpW12_succ_sub_fixedPoint_le hπ hC_pos hα.le hα_le hCα₀ (mul_nonneg ha_pos.le hLmax_pos.le)
    hR_nn (piOpNorm_nonneg _) (piOpNorm_sub_wInfty_lt_one hW) hwStar_fp hwStar_norm hT hP x₀ t

/-- Consensus residual bound for the fixed point $w^\alpha$ of $T_\alpha$ in the strongly convex
smooth setting, using the uniform fixed-point bound
$R = \frac{1}{C} \|J(\nabla F(0))\|_{\pi \otimes \mathbf{1}_d}$. -/
theorem fixedPoint_consensus_error_le_case1 [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {α : ℝ} (hα : 0 < α) (hα_le : α ≤ case1StepBound hW.perronVec μ L)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W hW.perronVec g α wStar = wStar) :
    let π := hW.perronVec
    let C := case1Rate π μ L
    let ρ := piOpNorm π (W - wInfty π)
    let Lmax := Finset.univ.sup' Finset.univ_nonempty L
    let πmin := Finset.univ.inf' Finset.univ_nonempty π
    let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
    let Q := piVecNorm π (fun j ↦ g j 0)
    piVecNorm π (wStar - mixOp (wInfty π) wStar) ≤
      (α * ρ / (1 - ρ)) * (Lmax * R / ((n : ℝ) * πmin) + Q) := by
  intro π C ρ Lmax πmin R Q
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hwStar_norm : piVecNorm π wStar ≤ R :=
    fixedPoint_norm_le_case1 hW hμ hL hf_sc hf_sm hα hα_le hwStar_fp
  have hLmax_pos : 0 < Lmax := (hL 0).trans_le (Finset.le_sup' L (Finset.mem_univ 0))
  have hg_lip : ∀ i x y, ‖g i x - g i y‖ ≤ Lmax * ‖x - y‖ := fun i x y ↦
    ((hf_sm i).lipschitz x y).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' L (Finset.mem_univ i)) (norm_nonneg _))
  exact (fixedPoint_consensus_error_le hW.mem_colStochastic hπ hW.sum_perronVec hW.mulVec_perronVec
    hLmax_pos.le hα.le hg_lip hwStar_fp hwStar_norm
    (piOpNorm_sub_wInfty_lt_one hW)).trans_eq (by ring)

/-- Fixed-point optimality bias estimate
$\|w^\alpha - n \pi \otimes x_*\|_{\pi \otimes \mathbf{1}_d} = O(\alpha)$ in the strongly convex
smooth setting, using the uniform fixed-point bound
$R = \frac{1}{C} \|J(\nabla F(0))\|_{\pi \otimes \mathbf{1}_d}$. -/
theorem fixedPoint_sub_kronVec_opt_le_case1 [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {α : ℝ} (hα : 0 < α) (hα_le : α ≤ case1StepBound hW.perronVec μ L)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W hW.perronVec g α wStar = wStar)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin n, f k x) Set.univ xStar) :
    let π := hW.perronVec
    let C := case1Rate π μ L
    let ρ := piOpNorm π (W - wInfty π)
    let Lmax := Finset.univ.sup' Finset.univ_nonempty L
    let μbar := (n : ℝ)⁻¹ * ∑ k : Fin n, μ k
    let Lbar := (n : ℝ)⁻¹ * ∑ k : Fin n, L k
    let γ := μbar * Lbar / (μbar + Lbar)
    let πmin := Finset.univ.inf' Finset.univ_nonempty π
    let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
    let Q := piVecNorm π (fun j ↦ g j 0)
    piVecNorm π (wStar - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
      (α * ρ / (1 - ρ)) * (1 + (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k)) *
        (Lmax * R / ((n : ℝ) * πmin) + Q) := by
  intro π C ρ Lmax μbar Lbar γ πmin R Q
  have hwStar_norm : piVecNorm π wStar ≤ R :=
    fixedPoint_norm_le_case1 hW hμ hL hf_sc hf_sm hα hα_le hwStar_fp
  have hxStar_avg := (isMinOn_sum_iff_isMinOn_avg f xStar).mp hxStar_min
  exact (piVecNorm_fixedPoint_sub_kronVec_opt_le_case1 hW hμ hL hf_sc hf_sm hα hα_le
    hwStar_fp hwStar_norm hxStar_avg).trans_eq (by ring)

end Case1StandaloneBounds

section Case2StandaloneBounds

variable {n d : ℕ}

/-- Existence, uniqueness, and uniform norm bound for the fixed point $w^\alpha$ of $T_\alpha$
in the convex quadratic setting with strongly convex aggregate cost: there exists $\eta \in (0, 1)$
(independent of $\alpha$) such that for every $\alpha \in (0, \alpha_0]$ where
$\alpha_0 = \min_k \frac{2 n \pi_k}{\max \lambda(A_k) + \varepsilon}$, $T_\alpha$ admits a unique
fixed point $w^\alpha$ and
$\|w^\alpha\|_{\pi \otimes \mathbf{1}_d} \le
\frac{1}{C} \|J(\nabla F(0))\|_{\pi \otimes \mathbf{1}_d}$. -/
theorem existsUnique_fixedPoint_case2 [NeZero n] [NeZero d]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    (hε : 0 < ε) :
    let π := hW.perronVec
    let α₀ := quadStepBound π A hA ε
    let g := fun k x ↦ quadGrad (A k) (b k) x
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      let C := (1 - η) / α₀
      let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∃ wStar : Fin n → EuclideanSpace ℝ (Fin d),
          gradPushOp W π g α wStar = wStar ∧
          piVecNorm π wStar ≤ R ∧
          ∀ w' : Fin n → EuclideanSpace ℝ (Fin d),
            gradPushOp W π g α w' = w' → w' = wStar := by
  intro π α₀ g
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hα₀_pos : 0 < α₀ := quadStepBound_pos hπ A hA hε
  obtain ⟨η, hη0, hη1, hcontr⟩ := gradPushOp_contraction_case2 hW hA b hμ hf_sc hε
  refine ⟨η, hη0, hη1, fun α hα hα_le ↦ ?_⟩
  let C := (1 - η) / α₀
  have hC_pos : 0 < C := div_pos (sub_pos.mpr hη1) hα₀_pos
  have hCα₀ : C * α₀ < 1 := by
    have h1 : C * α₀ = 1 - η := div_mul_cancel₀ _ hα₀_pos.ne'
    linarith
  have hCα_le : C * α ≤ 1 := (mul_le_mul_of_nonneg_left hα_le hC_pos.le).trans hCα₀.le
  have hT : ∀ w v, piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - C * α) * piVecNorm π (w - v) :=
    fun w v ↦ hcontr α hα.le hα_le w v
  obtain ⟨wStar, ⟨hwStar_fp, hwStar_norm⟩, huniq⟩ :=
    existsUnique_fixedPoint_and_norm_le hπ hC_pos hα hCα_le hT
  refine ⟨wStar, hwStar_fp, hwStar_norm, fun w' hw'_fp ↦ ?_⟩
  have hw'_norm : piVecNorm π w' ≤ (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0)) := by
    rw [eq_fixedPointOp hπ hC_pos hα hCα_le hT hw'_fp]
    exact piVecNorm_fixedPointOp_le hπ hC_pos hα hCα_le hT
  exact huniq w' ⟨hw'_fp, hw'_norm⟩

private lemma fixedPoint_norm_le_of_contr [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α₀ η α : ℝ} (hα₀ : 0 < α₀) (hη0 : 0 < η) (hη1 : η < 1) (hα : 0 < α) (hα_le : α ≤ α₀)
    (hT : ∀ w v, piVecNorm hW.perronVec (gradPushOp W hW.perronVec g α w -
        gradPushOp W hW.perronVec g α v) ≤
      (1 - ((1 - η) / α₀) * α) * piVecNorm hW.perronVec (w - v))
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W hW.perronVec g α wStar = wStar) :
    let π := hW.perronVec
    let C := (1 - η) / α₀
    piVecNorm π wStar ≤ (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0)) := by
  intro π C
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hC_pos : 0 < C := div_pos (sub_pos.mpr hη1) hα₀
  have hCα₀ : C * α₀ < 1 := by
    have h1 : C * α₀ = 1 - η := div_mul_cancel₀ _ hα₀.ne'
    linarith
  have hCα_le : C * α ≤ 1 := (mul_le_mul_of_nonneg_left hα_le hC_pos.le).trans hCα₀.le
  rw [eq_fixedPointOp hπ hC_pos hα hCα_le hT hwStar_fp]
  exact piVecNorm_fixedPointOp_le hπ hC_pos hα hCα_le hT

private lemma quadGrad_lipschitz_sup [NeZero n]
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d)) :
    let Lmax := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ quadHessianMaxEig (A k) (hA k))
    0 ≤ Lmax ∧
      ∀ i x y, ‖quadGrad (A i) (b i) x - quadGrad (A i) (b i) y‖ ≤ Lmax * ‖x - y‖ := by
  intro Lmax
  refine ⟨(quadHessianMaxEig_nonneg (hA 0)).trans
      (Finset.le_sup' (fun k ↦ quadHessianMaxEig (A k) (hA k)) (Finset.mem_univ 0)),
    fun i x y ↦ ((convexOn_and_hasLipschitzGrad_quadCost (hA i) (b i)).2.lipschitz x y).trans
      (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun k ↦ quadHessianMaxEig (A k) (hA k)) (Finset.mem_univ i))
        (norm_nonneg _))⟩

/-- Sharp finite-time perturbed convergence bound for `gpW` to the unique fixed point $w^\alpha$
of $T_\alpha$ in the convex quadratic setting with strongly convex aggregate cost. -/
theorem gpW_sub_fixedPoint_le_case2 [NeZero n] [NeZero d]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    (hε : 0 < ε) :
    let π := hW.perronVec
    let α₀ := quadStepBound π A hA ε
    let g := fun k x ↦ quadGrad (A k) (b k) x
    let Lmax := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ quadHessianMaxEig (A k) (hA k))
    let ρ := piOpNorm π (W - wInfty π)
    ∃ a η : ℝ, 0 < a ∧ 0 < η ∧ η < 1 ∧
      let C := (1 - η) / α₀
      let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∀ (w₀ wStar : Fin n → EuclideanSpace ℝ (Fin d)),
          gradPushOp W π g α wStar = wStar →
          ∀ t : ℕ,
            piVecNorm π (gpW W g α w₀ (t + 1) - wStar) ≤
              vAlpha C (a * Lmax) ρ α * (1 - C * α) ^ (t + 1) * piVecNorm π (w₀ - wStar) +
                gpRemainder C (a * Lmax) R ρ α t := by
  intro π α₀ g Lmax ρ
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hα₀_pos : 0 < α₀ := quadStepBound_pos hπ A hA hε
  obtain ⟨hLmax_nn, hg_lip⟩ := quadGrad_lipschitz_sup hA b
  obtain ⟨a, ha_pos, hP⟩ := pertOp_piVecNorm_le_of_isMixingMatrix hW hLmax_nn hg_lip
  obtain ⟨η, hη0, hη1, hcontr⟩ := gradPushOp_contraction_case2 hW hA b hμ hf_sc hε
  refine ⟨a, η, ha_pos, hη0, hη1, fun α hα hα_le w₀ wStar hwStar_fp t ↦ ?_⟩
  let C := (1 - η) / α₀
  have hC_pos : 0 < C := div_pos (sub_pos.mpr hη1) hα₀_pos
  have hCα₀ : C * α₀ < 1 := by
    have h1 : C * α₀ = 1 - η := div_mul_cancel₀ _ hα₀_pos.ne'
    linarith
  have hT : ∀ w v, piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - C * α) * piVecNorm π (w - v) :=
    fun w v ↦ hcontr α hα.le hα_le w v
  have hwStar_norm := fixedPoint_norm_le_of_contr hW hα₀_pos hη0 hη1 hα hα_le hT hwStar_fp
  have hR_nn : 0 ≤ (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0)) :=
    mul_nonneg (div_nonneg zero_le_one hC_pos.le) (piVecNorm_nonneg _ _)
  exact gpW_sub_fixedPoint_le hπ hC_pos hα.le hα_le hCα₀ (mul_nonneg ha_pos.le hLmax_nn) hR_nn
    (piOpNorm_nonneg _) (piOpNorm_sub_wInfty_lt_one hW) hwStar_fp hwStar_norm hT hP w₀ t

/-- Sharp finite-time perturbed convergence bound for literal gradient-push iterates `gpW12` to
the unique fixed point $w^\alpha$ of $T_\alpha$ in the convex quadratic setting with strongly
convex aggregate cost. -/
theorem gpW12_succ_sub_fixedPoint_le_case2 [NeZero n] [NeZero d]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    (hε : 0 < ε) :
    let π := hW.perronVec
    let α₀ := quadStepBound π A hA ε
    let g := fun k x ↦ quadGrad (A k) (b k) x
    let Lmax := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ quadHessianMaxEig (A k) (hA k))
    let ρ := piOpNorm π (W - wInfty π)
    ∃ a η : ℝ, 0 < a ∧ 0 < η ∧ η < 1 ∧
      let C := (1 - η) / α₀
      let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∀ (x₀ wStar : Fin n → EuclideanSpace ℝ (Fin d)),
          gradPushOp W π g α wStar = wStar →
          ∀ t : ℕ,
            piVecNorm π (gpW12 W g α x₀ (t + 2) - wStar) ≤
              vAlpha C (a * Lmax) ρ α * (1 - C * α) ^ (t + 1) *
                  piVecNorm π (gpW12 W g α x₀ 1 - wStar) +
                gpRemainder C (a * Lmax) R ρ α t := by
  intro π α₀ g Lmax ρ
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hα₀_pos : 0 < α₀ := quadStepBound_pos hπ A hA hε
  obtain ⟨hLmax_nn, hg_lip⟩ := quadGrad_lipschitz_sup hA b
  obtain ⟨a, ha_pos, hP⟩ := pertOp_piVecNorm_le_of_isMixingMatrix hW hLmax_nn hg_lip
  obtain ⟨η, hη0, hη1, hcontr⟩ := gradPushOp_contraction_case2 hW hA b hμ hf_sc hε
  refine ⟨a, η, ha_pos, hη0, hη1, fun α hα hα_le x₀ wStar hwStar_fp t ↦ ?_⟩
  let C := (1 - η) / α₀
  have hC_pos : 0 < C := div_pos (sub_pos.mpr hη1) hα₀_pos
  have hCα₀ : C * α₀ < 1 := by
    have h1 : C * α₀ = 1 - η := div_mul_cancel₀ _ hα₀_pos.ne'
    linarith
  have hT : ∀ w v, piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - C * α) * piVecNorm π (w - v) :=
    fun w v ↦ hcontr α hα.le hα_le w v
  have hwStar_norm := fixedPoint_norm_le_of_contr hW hα₀_pos hη0 hη1 hα hα_le hT hwStar_fp
  have hR_nn : 0 ≤ (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0)) :=
    mul_nonneg (div_nonneg zero_le_one hC_pos.le) (piVecNorm_nonneg _ _)
  exact gpW12_succ_sub_fixedPoint_le hπ hC_pos hα.le hα_le hCα₀ (mul_nonneg ha_pos.le hLmax_nn)
    hR_nn (piOpNorm_nonneg _) (piOpNorm_sub_wInfty_lt_one hW) hwStar_fp hwStar_norm hT hP x₀ t

/-- Consensus residual bound for the fixed point $w^\alpha$ of $T_\alpha$ in the convex quadratic
setting with strongly convex aggregate cost, using the uniform fixed-point bound
$R = \frac{1}{C} \|J(\nabla F(0))\|_{\pi \otimes \mathbf{1}_d}$. -/
theorem fixedPoint_consensus_error_le_case2 [NeZero n] [NeZero d]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    (hε : 0 < ε) :
    let π := hW.perronVec
    let α₀ := quadStepBound π A hA ε
    let g := fun k x ↦ quadGrad (A k) (b k) x
    let ρ := piOpNorm π (W - wInfty π)
    let Lmax := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ quadHessianMaxEig (A k) (hA k))
    let πmin := Finset.univ.inf' Finset.univ_nonempty π
    let Q := piVecNorm π (fun j ↦ g j 0)
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      let C := (1 - η) / α₀
      let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∀ wStar : Fin n → EuclideanSpace ℝ (Fin d),
          gradPushOp W π g α wStar = wStar →
          piVecNorm π (wStar - mixOp (wInfty π) wStar) ≤
            (α * ρ / (1 - ρ)) * (Lmax * R / ((n : ℝ) * πmin) + Q) := by
  intro π α₀ g ρ Lmax πmin Q
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hα₀_pos : 0 < α₀ := quadStepBound_pos hπ A hA hε
  obtain ⟨η, hη0, hη1, hcontr⟩ := gradPushOp_contraction_case2 hW hA b hμ hf_sc hε
  refine ⟨η, hη0, hη1, fun α hα hα_le wStar hwStar_fp ↦ ?_⟩
  let C := (1 - η) / α₀
  have hT : ∀ w v, piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - C * α) * piVecNorm π (w - v) :=
    fun w v ↦ hcontr α hα.le hα_le w v
  have hwStar_norm := fixedPoint_norm_le_of_contr hW hα₀_pos hη0 hη1 hα hα_le hT hwStar_fp
  obtain ⟨hLmax_nn, hg_lip⟩ := quadGrad_lipschitz_sup hA b
  exact (fixedPoint_consensus_error_le hW.mem_colStochastic hπ hW.sum_perronVec hW.mulVec_perronVec
    hLmax_nn hα.le hg_lip hwStar_fp hwStar_norm
    (piOpNorm_sub_wInfty_lt_one hW)).trans_eq (by ring)

/-- Fixed-point optimality bias estimate
$\|w^\alpha - n \pi \otimes x_*\|_{\pi \otimes \mathbf{1}_d} = O(\alpha)$ in the convex
quadratic setting with strongly convex aggregate cost, using the uniform fixed-point bound
$R = \frac{1}{C} \|J(\nabla F(0))\|_{\pi \otimes \mathbf{1}_d}$. -/
theorem fixedPoint_sub_kronVec_opt_le_case2 [NeZero n] [NeZero d]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    (hε : 0 < ε)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ∑ k : Fin n, quadCost (A k) (b k) x) Set.univ xStar) :
    let π := hW.perronVec
    let α₀ := quadStepBound π A hA ε
    let g := fun k x ↦ quadGrad (A k) (b k) x
    let ρ := piOpNorm π (W - wInfty π)
    let Lbar := (n : ℝ)⁻¹ * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k)
    let Lmax := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ quadHessianMaxEig (A k) (hA k))
    let γ := μ * Lbar / (μ + Lbar)
    let πmin := Finset.univ.inf' Finset.univ_nonempty π
    let Q := piVecNorm π (fun j ↦ g j 0)
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      let C := (1 - η) / α₀
      let R := (1 / C) * piVecNorm π (mixOp W (fun j ↦ g j 0))
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∀ wStar : Fin n → EuclideanSpace ℝ (Fin d),
          gradPushOp W π g α wStar = wStar →
          piVecNorm π (wStar - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
            (α * ρ / (1 - ρ)) * (1 + (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k)) *
              (Lmax * R / ((n : ℝ) * πmin) + Q) := by
  intro π α₀ g ρ Lbar Lmax γ πmin Q
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hα₀_pos : 0 < α₀ := quadStepBound_pos hπ A hA hε
  obtain ⟨η, hη0, hη1, hcontr⟩ := gradPushOp_contraction_case2 hW hA b hμ hf_sc hε
  refine ⟨η, hη0, hη1, fun α hα hα_le wStar hwStar_fp ↦ ?_⟩
  let C := (1 - η) / α₀
  have hT : ∀ w v, piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - C * α) * piVecNorm π (w - v) :=
    fun w v ↦ hcontr α hα.le hα_le w v
  have hwStar_norm := fixedPoint_norm_le_of_contr hW hα₀_pos hη0 hη1 hα hα_le hT hwStar_fp
  have hxStar_avg := (isMinOn_sum_iff_isMinOn_avg (fun k x ↦ quadCost (A k) (b k) x) xStar).mp
    hxStar_min
  exact (piVecNorm_fixedPoint_sub_kronVec_opt_le_case2 hW hA b hμ hε hf_sc hα hα_le
    hwStar_fp hwStar_norm hxStar_avg).trans_eq (by ring)

end Case2StandaloneBounds

end Papers.arxiv_2407_13564
