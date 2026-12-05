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

public import Papers.arxiv_2407_13564.Algorithms
public import Papers.arxiv_2407_13564.PerronVec
public import Papers.arxiv_2407_13564.SpectralMixing

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Perturbation Operator Decay and Infinite Product Bounds

Formalizes Lemmas 4.1 and 4.2 of Section 4 of
`Gradient_push_v33.tex` (`arXiv:2407.13564v1`):

- **Lemma 4.1**: exponential decay of the perturbation operator
  $\|P_t(w)\|_{\pi \otimes \mathbf{1}_d} \le b \rho^t \|w\|_{\pi \otimes \mathbf{1}_d}$
  (`pertOp_piVecNorm_le`, `pertOp_piVecNorm_le_of_isMixingMatrix`), where $b = a L_{\max}$.
- Partial products `vAlphaPartProd` and the infinite product
  $V_\alpha = \prod_{j=0}^\infty \bigl(1 + \frac{\alpha b \rho^j}{1 - C \alpha}\bigr)$
  (`vAlpha`, Eq. `(1.9)`).
- **Lemma 4.2**: finiteness and uniform exponential upper bound
  $V_\alpha \le \exp\bigl(\frac{\alpha_0 b}{(1 - C \alpha_0)(1 - \rho)}\bigr)$
  (`vAlpha_le_exp`), together with `one_le_vAlpha` and the tail product bound
  `prod_Icc_contraction_add_pert_le`.

## Main declarations

- `Papers.arxiv_2407_13564.pertOp_piVecNorm_le`,
  `Papers.arxiv_2407_13564.pertOp_piVecNorm_le_of_isMixingMatrix` (Lemma `\label{lem-4-1}`)
- `Papers.arxiv_2407_13564.vAlphaPartProd`, `Papers.arxiv_2407_13564.vAlphaPartProd_def`,
  `Papers.arxiv_2407_13564.vAlphaPartProd_mono`,
  `Papers.arxiv_2407_13564.vAlphaPartProd_le_exp`
- `Papers.arxiv_2407_13564.vAlpha`, `Papers.arxiv_2407_13564.vAlpha_def`,
  `Papers.arxiv_2407_13564.vAlpha_le_exp` (Lemma `\label{lem-4-2}`)
- `Papers.arxiv_2407_13564.vAlphaPartProd_le_vAlpha`, `Papers.arxiv_2407_13564.one_le_vAlpha`,
  `Papers.arxiv_2407_13564.prod_Icc_contraction_add_pert_le`

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 2 (Equation `\label{eq-1-9}` for $V_\alpha$).
- Section 4.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section PerturbationDecay

variable {n d : ℕ}

/-- Exponential decay of the perturbation operator: if `W` is column-stochastic with positive
stationary vector `π`, each local gradient `g j` is `Lmax`-Lipschitz, and
`|(gpY W t j)⁻¹ - (n * π j)⁻¹| ≤ a * ρ ^ t`, then for `b = a * Lmax`,
$\|P_t(w)\|_{\pi \otimes \mathbf{1}_d} \le b \rho^t \|w\|_{\pi \otimes \mathbf{1}_d}$
for all $w \in (\mathbb{R}^d)^n$ and $t \in \mathbb{N}$. -/
theorem pertOp_piVecNorm_le {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.colStochastic ℝ (Fin n))
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k) (hWπ : W *ᵥ π = π)
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hg_lip : ∀ j x y, ‖g j x - g j y‖ ≤ Lmax * ‖x - y‖)
    {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hy_err : ∀ t : ℕ, ∀ j : Fin n, |(gpY W t j)⁻¹ - ((n : ℝ) * π j)⁻¹| ≤ a * ρ ^ t)
    (t : ℕ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    piVecNorm π (pertOp W π g t w) ≤ a * Lmax * ρ ^ t * piVecNorm π w := by
  have h1 : piVecNorm π (pertOp W π g t w) ≤
      piVecNorm π (fun j ↦ g j (((n : ℝ) * π j)⁻¹ • w j) - g j ((gpY W t j)⁻¹ • w j)) := by
    rw [pertOp_def]
    exact piVecNorm_mixOp_le hW hπ hWπ _
  refine h1.trans ?_
  have hrhs_nn : 0 ≤ a * Lmax * ρ ^ t * piVecNorm π w :=
    mul_nonneg (mul_nonneg (mul_nonneg ha hLmax) (pow_nonneg hρ t)) (piVecNorm_nonneg _ _)
  rw [← sq_le_sq₀ (piVecNorm_nonneg _ _) hrhs_nn, mul_pow, piVecNorm_sq hπ, piVecNorm_sq hπ,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdiff : ‖g j (((n : ℝ) * π j)⁻¹ • w j) - g j ((gpY W t j)⁻¹ • w j)‖ ≤
      a * Lmax * ρ ^ t * ‖w j‖ := by
    calc ‖g j (((n : ℝ) * π j)⁻¹ • w j) - g j ((gpY W t j)⁻¹ • w j)‖
        ≤ Lmax * ‖((n : ℝ) * π j)⁻¹ • w j - (gpY W t j)⁻¹ • w j‖ := hg_lip j _ _
      _ = Lmax * (|((n : ℝ) * π j)⁻¹ - (gpY W t j)⁻¹| * ‖w j‖) := by
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ Lmax * ((a * ρ ^ t) * ‖w j‖) := by
          gcongr
          rw [abs_sub_comm]
          exact hy_err t j
      _ = a * Lmax * ρ ^ t * ‖w j‖ := by ring
  have hsq : ‖g j (((n : ℝ) * π j)⁻¹ • w j) - g j ((gpY W t j)⁻¹ • w j)‖ ^ 2 ≤
      (a * Lmax * ρ ^ t) ^ 2 * ‖w j‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    simpa [mul_pow] using this
  have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg zero_le_one (hπ j).le)
  refine hmul.trans_eq ?_
  ring

/-- Exponential decay of the perturbation operator for any mixing matrix `W` on `Fin n` (`0 < n`)
and `Lmax`-Lipschitz local gradients, discharging the push-sum weight convergence rate directly:
there exists `a > 0` such that
$\|P_t(w)\|_{\pi \otimes \mathbf{1}_d} \le a L_{\max} \rho^t \|w\|_{\pi \otimes \mathbf{1}_d}$
for all $t \in \mathbb{N}$ and $w \in (\mathbb{R}^d)^n$. -/
theorem pertOp_piVecNorm_le_of_isMixingMatrix [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hg_lip : ∀ j x y, ‖g j x - g j y‖ ≤ Lmax * ‖x - y‖) :
    let π := hW.perronVec
    let ρ := piOpNorm π (W - wInfty π)
    ∃ a : ℝ, 0 < a ∧ ∀ (t : ℕ) (w : Fin n → EuclideanSpace ℝ (Fin d)),
      piVecNorm π (pertOp W π g t w) ≤ a * Lmax * ρ ^ t * piVecNorm π w := by
  intro π ρ
  obtain ⟨a, ha_pos, hy_err⟩ := exists_inv_gpY_sub_le_mul_pow hW
  exact ⟨a, ha_pos, fun t w ↦
    pertOp_piVecNorm_le hW.mem_colStochastic hW.perronVec_pos hW.mulVec_perronVec hLmax hg_lip
      ha_pos.le (piOpNorm_nonneg _) hy_err t w⟩

end PerturbationDecay

section InfiniteProduct

/-- Helper: if `s ⊆ t` and `1 ≤ f k` for all `k ∈ t`, then `∏ k ∈ s, f k ≤ ∏ k ∈ t, f k`. -/
private lemma prod_le_prod_of_subset_of_one_le' {ι : Type*}
    {s t : Finset ι} (hst : s ⊆ t) {f : ι → ℝ} (hf : ∀ k ∈ t, 1 ≤ f k) :
    ∏ k ∈ s, f k ≤ ∏ k ∈ t, f k := by
  classical
  have h1 : ∏ _k ∈ t \ s, (1 : ℝ) ≤ ∏ k ∈ t \ s, f k := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro _ _
      exact zero_le_one
    · intro k hk
      exact hf k (Finset.mem_sdiff.mp hk).1
  have hsplit : ∏ k ∈ t, f k = (∏ k ∈ s, f k) * (∏ k ∈ t \ s, f k) := by
    rw [← Finset.prod_sdiff hst, mul_comm]
  have hs_nn : 0 ≤ ∏ k ∈ s, f k :=
    Finset.prod_nonneg fun k hk ↦ zero_le_one.trans (hf k (hst hk))
  have hm := mul_le_mul_of_nonneg_left h1 hs_nn
  simp only [Finset.prod_const_one, mul_one] at hm
  exact hm.trans_eq hsplit.symm

/-- Partial product
$P_N(\alpha) = \prod_{j=0}^{N-1} \bigl(1 + \frac{\alpha b \rho^j}{1 - C \alpha}\bigr)$
used for $V_\alpha$. -/
noncomputable def vAlphaPartProd (C b ρ α : ℝ) (N : ℕ) : ℝ :=
  ∏ j ∈ Finset.range N, (1 + α * b * ρ ^ j / (1 - C * α))

/-- Definitional unfolding of `vAlphaPartProd`. -/
theorem vAlphaPartProd_def (C b ρ α : ℝ) (N : ℕ) :
    vAlphaPartProd C b ρ α N = ∏ j ∈ Finset.range N, (1 + α * b * ρ ^ j / (1 - C * α)) := rfl

/-- Monotonicity of partial products `vAlphaPartProd` when terms are `≥ 1`. -/
theorem vAlphaPartProd_mono {C b ρ α : ℝ}
    (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hα : 0 ≤ α) (hCα : C * α < 1) :
    Monotone (vAlphaPartProd C b ρ α) := by
  intro m n hmn
  rw [vAlphaPartProd_def, vAlphaPartProd_def]
  refine prod_le_prod_of_subset_of_one_le' (Finset.range_mono hmn) fun j _ ↦ ?_
  have h1 : 0 ≤ α * b * ρ ^ j / (1 - C * α) :=
    div_nonneg (mul_nonneg (mul_nonneg hα hb) (pow_nonneg hρ j)) (sub_pos.mpr hCα).le
  linarith

/-- Uniform exponential upper bound on every partial product `vAlphaPartProd`:
for `0 ≤ α ≤ α₀`, `0 ≤ b`, `0 ≤ ρ < 1`, `0 ≤ C`, `C * α₀ < 1`,
`vAlphaPartProd C b ρ α N ≤ exp (α₀ * b / ((1 - C * α₀) * (1 - ρ)))`. -/
theorem vAlphaPartProd_le_exp {C b ρ α α₀ : ℝ}
    (hb : 0 ≤ b) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1) (N : ℕ) :
    vAlphaPartProd C b ρ α N ≤ Real.exp (α₀ * b / ((1 - C * α₀) * (1 - ρ))) := by
  have h1Cα₀ : 0 < 1 - C * α₀ := sub_pos.mpr hCα₀
  have hCα : C * α < 1 := (mul_le_mul_of_nonneg_left hαα₀ hC).trans_lt hCα₀
  have h1Cα : 0 < 1 - C * α := sub_pos.mpr hCα
  have hterm_ge_one : ∀ j : ℕ, 1 ≤ 1 + α * b * ρ ^ j / (1 - C * α) := fun j ↦ by
    have : 0 ≤ α * b * ρ ^ j / (1 - C * α) :=
      div_nonneg (mul_nonneg (mul_nonneg hα0 hb) (pow_nonneg hρ0 j)) h1Cα.le
    linarith
  have hterm_le_exp : ∀ j : ℕ,
      1 + α * b * ρ ^ j / (1 - C * α) ≤ Real.exp (α₀ * b * ρ ^ j / (1 - C * α₀)) := by
    intro j
    have hmono_coef : α * b * ρ ^ j / (1 - C * α) ≤ α₀ * b * ρ ^ j / (1 - C * α₀) := by
      have hnum : α * b * ρ ^ j ≤ α₀ * b * ρ ^ j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hαα₀ hb) (pow_nonneg hρ0 j)
      have hden : 1 - C * α₀ ≤ 1 - C * α := by linarith [mul_le_mul_of_nonneg_left hαα₀ hC]
      exact div_le_div₀ (mul_nonneg (mul_nonneg (hα0.trans hαα₀) hb) (pow_nonneg hρ0 j))
        hnum h1Cα₀ hden
    exact (Real.add_one_le_exp _).trans' (by linarith) |>.trans (Real.exp_le_exp.mpr hmono_coef)
  have hprod_le : vAlphaPartProd C b ρ α N ≤
      ∏ j ∈ Finset.range N, Real.exp (α₀ * b * ρ ^ j / (1 - C * α₀)) := by
    rw [vAlphaPartProd_def]
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro j _
      exact zero_le_one.trans (hterm_ge_one j)
    · intro j _
      exact hterm_le_exp j
  calc vAlphaPartProd C b ρ α N
      ≤ ∏ j ∈ Finset.range N, Real.exp (α₀ * b * ρ ^ j / (1 - C * α₀)) := hprod_le
    _ = Real.exp (∑ j ∈ Finset.range N, α₀ * b * ρ ^ j / (1 - C * α₀)) := by
        rw [Real.exp_sum]
    _ ≤ Real.exp (α₀ * b / ((1 - C * α₀) * (1 - ρ))) := by
        refine Real.exp_le_exp.mpr ?_
        have hsum_eq : ∑ j ∈ Finset.range N, α₀ * b * ρ ^ j / (1 - C * α₀) =
            (α₀ * b / (1 - C * α₀)) * ∑ j ∈ Finset.range N, ρ ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hgeom : ∑ j ∈ Finset.range N, ρ ^ j ≤ 1 / (1 - ρ) := by
          rw [geom_sum_eq hρ1.ne]
          have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
          have hrew : (ρ ^ N - 1) / (ρ - 1) = (1 - ρ ^ N) / (1 - ρ) := by
            have hne : 1 - ρ ≠ 0 := h1ρ.ne'
            have hne' : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1.ne
            field_simp
            ring
          rw [hrew, div_le_div_iff_of_pos_right h1ρ]
          linarith [pow_nonneg hρ0 N]
        rw [hsum_eq]
        have hcoef_nn : 0 ≤ α₀ * b / (1 - C * α₀) :=
          div_nonneg (mul_nonneg (hα0.trans hαα₀) hb) h1Cα₀.le
        calc (α₀ * b / (1 - C * α₀)) * ∑ j ∈ Finset.range N, ρ ^ j
            ≤ (α₀ * b / (1 - C * α₀)) * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hgeom hcoef_nn
          _ = α₀ * b / ((1 - C * α₀) * (1 - ρ)) := by
                have hne1 : 1 - C * α₀ ≠ 0 := h1Cα₀.ne'
                have hne2 : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
                field_simp

/-- The infinite-product amplification constant
$V_\alpha = \sup_N \prod_{j=0}^{N-1} \bigl(1 + \frac{\alpha b \rho^j}{1 - C \alpha}\bigr)$.
Under `0 ≤ b`, `0 ≤ ρ < 1`, `0 ≤ α`, `C * α < 1`, the partial products are monotone and bounded
above, so this supremum equals the infinite product. -/
noncomputable def vAlpha (C b ρ α : ℝ) : ℝ :=
  ⨆ N : ℕ, vAlphaPartProd C b ρ α N

/-- Definitional unfolding of `vAlpha`. -/
theorem vAlpha_def (C b ρ α : ℝ) :
    vAlpha C b ρ α = ⨆ N : ℕ, vAlphaPartProd C b ρ α N := rfl

/-- Exponential upper bound on $V_\alpha$: for $0 \le \alpha \le \alpha_0$, $0 \le b$,
$0 \le \rho < 1$, $0 \le C$, and $C \alpha_0 < 1$,
$V_\alpha \le \exp\bigl(\frac{\alpha_0 b}{(1 - C \alpha_0)(1 - \rho)}\bigr)$. -/
theorem vAlpha_le_exp {C b ρ α α₀ : ℝ}
    (hb : 0 ≤ b) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1) :
    vAlpha C b ρ α ≤ Real.exp (α₀ * b / ((1 - C * α₀) * (1 - ρ))) := by
  rw [vAlpha_def]
  refine ciSup_le fun N ↦ vAlphaPartProd_le_exp hb hρ0 hρ1 hC hα0 hαα₀ hCα₀ N

/-- Every partial product is bounded above by `vAlpha` when `C * α₀ < 1`. -/
theorem vAlphaPartProd_le_vAlpha {C b ρ α α₀ : ℝ}
    (hb : 0 ≤ b) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1) (N : ℕ) :
    vAlphaPartProd C b ρ α N ≤ vAlpha C b ρ α := by
  rw [vAlpha_def]
  refine le_ciSup ⟨Real.exp (α₀ * b / ((1 - C * α₀) * (1 - ρ))), ?_⟩ N
  rintro _ ⟨M, rfl⟩
  exact vAlphaPartProd_le_exp hb hρ0 hρ1 hC hα0 hαα₀ hCα₀ M

/-- Lower bound `1 ≤ vAlpha` (since the `N = 0` partial product is `1`). -/
theorem one_le_vAlpha {C b ρ α α₀ : ℝ}
    (hb : 0 ≤ b) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1) :
    1 ≤ vAlpha C b ρ α := by
  have h0 : vAlphaPartProd C b ρ α 0 = 1 := by simp [vAlphaPartProd_def]
  exact h0 ▸ vAlphaPartProd_le_vAlpha hb hρ0 hρ1 hC hα0 hαα₀ hCα₀ 0

/-- Tail product bound: for any indices `a ≤ bIdx`,
$\prod_{k=a}^{bIdx} \bigl(1 - C \alpha + \alpha b \rho^k\bigr)
\le (1 - C \alpha)^{|(a..bIdx)|} V_\alpha$. -/
theorem prod_Icc_contraction_add_pert_le {C b ρ α α₀ : ℝ}
    (hb : 0 ≤ b) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hαα₀ : α ≤ α₀) (hCα₀ : C * α₀ < 1)
    (a bIdx : ℕ) :
    ∏ k ∈ Finset.Icc a bIdx, (1 - C * α + α * b * ρ ^ k) ≤
      (1 - C * α) ^ (Finset.Icc a bIdx).card * vAlpha C b ρ α := by
  have hCα : C * α < 1 := (mul_le_mul_of_nonneg_left hαα₀ hC).trans_lt hCα₀
  have h1Cα : 0 < 1 - C * α := sub_pos.mpr hCα
  have hfac : ∀ k ∈ Finset.Icc a bIdx,
      1 - C * α + α * b * ρ ^ k = (1 - C * α) * (1 + α * b * ρ ^ k / (1 - C * α)) := by
    intro k _
    field_simp [h1Cα.ne']
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1Cα.le _)
  have hsub : Finset.Icc a bIdx ⊆ Finset.range (bIdx + 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  have hle_part : ∏ k ∈ Finset.Icc a bIdx, (1 + α * b * ρ ^ k / (1 - C * α)) ≤
      vAlphaPartProd C b ρ α (bIdx + 1) := by
    rw [vAlphaPartProd_def]
    refine prod_le_prod_of_subset_of_one_le' hsub fun k _ ↦ ?_
    have hnn : 0 ≤ α * b * ρ ^ k / (1 - C * α) :=
      div_nonneg (mul_nonneg (mul_nonneg hα0 hb) (pow_nonneg hρ0 k)) h1Cα.le
    linarith
  exact hle_part.trans (vAlphaPartProd_le_vAlpha hb hρ0 hρ1 hC hα0 hαα₀ hCα₀ (bIdx + 1))

end InfiniteProduct

end Papers.arxiv_2407_13564
