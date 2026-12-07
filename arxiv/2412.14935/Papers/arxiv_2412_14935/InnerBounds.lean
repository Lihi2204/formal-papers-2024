module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Daniil Medyakov, Gleb Molodtsov, Aleksandr Beznosikov, "Effective Method with
Compression for Distributed and Federated Cocoercive Variational Inequalities",
arXiv:2412.14935 (arXiv:2412.14935v1), https://arxiv.org/abs/2412.14935v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_14935.Setup

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.Holder

/-!
# MARINA for Cocoercive Variational Inequalities: Inner Epoch Bounds

Formalization of the inner-loop contraction and variance-error bounds for Algorithm 1 (`MARINA`
for cocoercive variational inequalities) on a canonical epoch product probability space.

## Main declarations

- **Gradient-estimator norm contraction**:
  `Papers.arxiv_2412_14935.inner_grad_norm_sq_step_le`,
  `Papers.arxiv_2412_14935.lemma_1_step`,
  `Papers.arxiv_2412_14935.lemma_1`,
  `Papers.arxiv_2412_14935.lemma_1_const`.
- **Gradient-estimator error bound (repaired stepsize condition)**:
  `Papers.arxiv_2412_14935.inner_error_step_le`,
  `Papers.arxiv_2412_14935.inner_grad_diff_sq_le`,
  `Papers.arxiv_2412_14935.inner_grad_diff_sq_le_telescoping`,
  `Papers.arxiv_2412_14935.lemma_2`,
  `Papers.arxiv_2412_14935.lemma_2_const`,
  `Papers.arxiv_2412_14935.exists_counterexample_lemma_2_of_ge`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2412.14935v1`):

- Lemma 1 (`arxiv.tex:336-387`, inner gradient-estimator second-moment contraction):
  `Papers.arxiv_2412_14935.inner_grad_norm_sq_step_le`,
  `Papers.arxiv_2412_14935.lemma_1_step`,
  `Papers.arxiv_2412_14935.lemma_1`,
  `Papers.arxiv_2412_14935.lemma_1_const`.
- Lemma 2 (`arxiv.tex:391-469`, inner gradient-estimator error bound under the repaired
  stepsize condition $\gamma < \frac{1}{\ell (1 + \alpha / n)}$):
  `Papers.arxiv_2412_14935.inner_error_step_le`,
  `Papers.arxiv_2412_14935.inner_grad_diff_sq_le`,
  `Papers.arxiv_2412_14935.inner_grad_diff_sq_le_telescoping`,
  `Papers.arxiv_2412_14935.lemma_2`,
  `Papers.arxiv_2412_14935.lemma_2_const`,
  `Papers.arxiv_2412_14935.exists_counterexample_lemma_2_of_ge`.

## Formalization Notes

Anchored to `arxiv.tex` (`arXiv:2412.14935v1`):

- **Missing stepsize bound in Lemma 2 (`arxiv.tex:391-395`)**: the statement omits the
  stepsize restriction $\gamma < \frac{1}{\ell (1 + \alpha / n)}$ required by lines 456–462 of
  its proof (where $1 - \gamma \ell (1 + \alpha / n) > 0$ is needed to divide and preserve the
  inequality). Whenever $F(z^0) \neq 0$ and $\gamma > \frac{1}{\ell(1 + \alpha/n)}$ (with
  $\ell > 0$, $\alpha \ge 0$), the right-hand side is strictly negative while the left-hand side is
  nonnegative, so the stated inequality fails; at the boundary
  $\gamma_0 = \frac{1}{\ell(1 + \alpha/n)}$ the denominator $1 - \gamma_0 \ell (1 + \alpha / n)$
  vanishes, and for non-degenerate compressors (e.g., Rademacher compression with $\alpha > 0$
  and $F(z^0) \neq 0$) the left-hand side is strictly positive at $K = 1$—as witnessed by
  `Papers.arxiv_2412_14935.exists_counterexample_lemma_2_of_ge`.
- **Minor proof notation discrepancies**: line 373 writes $\mu \|F(z^k) - F(z^{k-1})\|^2$ for
  $\mu \|z^k - z^{k-1}\|^2$ (line 377 uses the correct term); lines 361–377 and 446–456 omit
  $\mathbb{E}$ around some intermediate norm terms; and line 461 writes
  $\mathbb{E}\|g^{k-1}\|^2 - \mathbb{E}\|g^{k-1}\|^2$ for
  $\mathbb{E}\|g^{k-1}\|^2 - \mathbb{E}\|g^k\|^2$ (corrected in line 462).
-/

public section

open MeasureTheory ProbabilityTheory Optimization
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2412_14935

/-! ### Private Measure, $L^2$, and Prefix-Splitting Helpers -/

section PrivateHelpers

private lemma lipschitzWith_of_isCocoercive_inv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ℓ : ℝ} (hℓ : 0 < ℓ) {T : H → H} (hT : IsCocoercive (1 / ℓ) T) :
    LipschitzWith (Real.toNNReal ℓ) T := by
  simpa only [one_div, inv_inv] using hT.lipschitzWith (one_div_pos.mpr hℓ)

private lemma memLp_sub_comp_lipschitz {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {P : Measure α} {T : H → H} {L : ℝ≥0}
    (hT : LipschitzWith L T) {u v : α → H} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    MemLp (fun a ↦ T (u a) - T (v a)) 2 P := by
  have hae : AEStronglyMeasurable (fun a ↦ T (u a) - T (v a)) P :=
    (hT.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).sub
      (hT.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
  refine ((hu.sub hv).const_smul (L : ℝ)).mono hae (ae_of_all _ fun a ↦ ?_)
  rw [Pi.smul_apply, Pi.sub_apply, norm_smul, Real.norm_of_nonneg L.coe_nonneg]
  simpa [dist_eq_norm] using hT.dist_le_mul (u a) (v a)

private lemma integrable_sq_norm_of_memLp {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] {ν : Measure Ω} {f : Ω → H} (hf : MemLp f 2 ν) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integrable_inner_of_memLp {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν : Measure Ω} {f g : Ω → H}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) ν :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)

private lemma integral_comp_measurePreserving {α β G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure α}
    {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν) {f : β → G}
    (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hφ.map_eq]
  exact (integral_map hφ.measurable.aemeasurable (hφ.map_eq ▸ hf)).symm

private lemma integral_norm_sq_comp_measurePreserving {α β H : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup H] {μ : Measure α} {ν : Measure β}
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {f : β → H} (hf : MemLp f 2 ν) :
    ∫ y, ‖f y‖ ^ 2 ∂ν = ∫ x, ‖f (φ x)‖ ^ 2 ∂μ := by
  have hae : AEStronglyMeasurable (fun y ↦ ‖f y‖ ^ 2) ν := (hf.aestronglyMeasurable.norm).pow 2
  exact (integral_comp_measurePreserving hφ hae).symm

private lemma integral_prod_pi_norm_add_avg_sub_sq_eq
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀} {α : ℝ}
    [IsProbabilityMeasure μ] [SFinite P₀] {n : ℕ}
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {u : Ω₀ → H} {v : Fin n → Ω₀ → H} (hu : MemLp u 2 P₀) (hv : ∀ i : Fin n, MemLp (v i) 2 P₀) :
    ∫ p : Ω₀ × (Fin n → Ξ),
        ‖u p.fst + (n : ℝ)⁻¹ • ∑ i : Fin n, (C (p.snd i) (v i p.fst) - v i p.fst)‖ ^ 2
      ∂(P₀.prod (Measure.pi fun _ : Fin n ↦ μ)) =
      ∫ ω, ‖u ω‖ ^ 2 ∂P₀ +
        ∫ p : Ω₀ × (Fin n → Ξ),
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (C (p.snd i) (v i p.fst) - v i p.fst)‖ ^ 2
          ∂(P₀.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  let P_workers : Measure (Fin n → Ξ) := Measure.pi fun _ : Fin n ↦ μ
  let Δ : Ω₀ × (Fin n → Ξ) → H :=
    fun p ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (C (p.snd i) (v i p.fst) - v i p.fst)
  have hu_fst_mem : MemLp (fun p : Ω₀ × (Fin n → Ξ) ↦ u p.fst) 2 (P₀.prod P_workers) :=
    hu.comp_fst P_workers
  have hΔ_mem : MemLp Δ 2 (P₀.prod P_workers) := hC.memLp_prod_pi_avg_sub hC_meas hv
  have hint1 : Integrable (fun p : Ω₀ × (Fin n → Ξ) ↦ ‖u p.fst‖ ^ 2) (P₀.prod P_workers) :=
    integrable_sq_norm_of_memLp hu_fst_mem
  have hint2 : Integrable (fun p : Ω₀ × (Fin n → Ξ) ↦ 2 * ⟪u p.fst, Δ p⟫_ℝ) (P₀.prod P_workers) :=
    (integrable_inner_of_memLp hu_fst_mem hΔ_mem).const_mul 2
  have hint3 : Integrable (fun p : Ω₀ × (Fin n → Ξ) ↦ ‖Δ p‖ ^ 2) (P₀.prod P_workers) :=
    integrable_sq_norm_of_memLp hΔ_mem
  have hu_eq : ∫ p : Ω₀ × (Fin n → Ξ), ‖u p.fst‖ ^ 2 ∂(P₀.prod P_workers) = ∫ ω, ‖u ω‖ ^ 2 ∂P₀ := by
    rw [integral_fun_fst (fun ω ↦ ‖u ω‖ ^ 2), probReal_univ, one_smul]
  have hcross_eq : ∫ p : Ω₀ × (Fin n → Ξ), 2 * ⟪u p.fst, Δ p⟫_ℝ ∂(P₀.prod P_workers) = 0 := by
    rw [integral_const_mul, hC.integral_prod_pi_inner_avg_sub_eq_zero hC_meas hu hv, mul_zero]
  change ∫ p, ‖u p.fst + Δ p‖ ^ 2 ∂(P₀.prod P_workers) = _
  simp_rw [norm_add_sq_real]
  rw [integral_add (f := fun p ↦ ‖u p.fst‖ ^ 2 + 2 * ⟪u p.fst, Δ p⟫_ℝ)
      (g := fun p ↦ ‖Δ p‖ ^ 2) (hint1.add hint2) hint3,
    integral_add hint1 hint2, hu_eq, hcross_eq, add_zero]

private lemma integral_prod_pi_norm_sub_avg_sub_sq_eq
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀} {α : ℝ}
    [IsProbabilityMeasure μ] [SFinite P₀] {n : ℕ}
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {u : Ω₀ → H} {v : Fin n → Ω₀ → H} (hu : MemLp u 2 P₀) (hv : ∀ i : Fin n, MemLp (v i) 2 P₀) :
    ∫ p : Ω₀ × (Fin n → Ξ),
        ‖u p.fst - (n : ℝ)⁻¹ • ∑ i : Fin n, (C (p.snd i) (v i p.fst) - v i p.fst)‖ ^ 2
      ∂(P₀.prod (Measure.pi fun _ : Fin n ↦ μ)) =
      ∫ ω, ‖u ω‖ ^ 2 ∂P₀ +
        ∫ p : Ω₀ × (Fin n → Ξ),
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (C (p.snd i) (v i p.fst) - v i p.fst)‖ ^ 2
          ∂(P₀.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  have heq := integral_prod_pi_norm_add_avg_sub_sq_eq hC hC_meas hu.neg hv
  have hlhs : ∀ p : Ω₀ × (Fin n → Ξ),
      ‖(-u) p.fst + (n : ℝ)⁻¹ • ∑ i : Fin n, (C (p.snd i) (v i p.fst) - v i p.fst)‖ ^ 2 =
        ‖u p.fst - (n : ℝ)⁻¹ • ∑ i : Fin n, (C (p.snd i) (v i p.fst) - v i p.fst)‖ ^ 2 := by
    intro p
    rw [Pi.neg_apply, ← norm_neg (u p.fst - _), neg_sub, sub_eq_neg_add]
  have hrhs : ∀ ω : Ω₀, ‖(-u) ω‖ ^ 2 = ‖u ω‖ ^ 2 := fun ω ↦ by rw [Pi.neg_apply, norm_neg]
  simp_rw [hlhs, hrhs] at heq
  exact heq

private lemma measurePreserving_prodMap_epochPrefixProj
    {Ξ Ω₀ : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [SFinite P₀] (μ : Measure Ξ) [IsProbabilityMeasure μ] (k n : ℕ) :
    MeasurePreserving (Prod.map (id : Ω₀ → Ω₀) (epochPrefixProj (Ξ := Ξ) k n))
      (P₀.prod (marinaEpochMeasure μ n))
      (P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))) :=
  (MeasurePreserving.id P₀).prod ⟨measurable_epochPrefixProj k n, rfl⟩

private lemma avg_add_avg_sub_eq {H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (u v : Fin n → H) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, v i + (n : ℝ)⁻¹ • ∑ i : Fin n, (u i - v i) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, u i := by
  rw [← smul_add, ← Finset.sum_add_distrib]
  simp_rw [add_sub_cancel]

private noncomputable def prefZ {Ξ Ω₀ H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : Ω₀ → H) (k : ℕ)
    (q : Ω₀ × (Fin k × Fin n → Ξ)) : H :=
  (marinaEpochPrefix F C γ (z₀ q.fst) k q.snd).fst

private noncomputable def prefG {Ξ Ω₀ H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : Ω₀ → H) (k : ℕ)
    (q : Ω₀ × (Fin k × Fin n → Ξ)) : H :=
  (marinaEpochPrefix F C γ (z₀ q.fst) k q.snd).snd

private noncomputable def prefZNext {Ξ Ω₀ H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : Ω₀ → H) (k : ℕ)
    (q : Ω₀ × (Fin k × Fin n → Ξ)) : H :=
  prefZ F C γ z₀ k q - γ • prefG F C γ z₀ k q

private noncomputable def prefV {Ξ Ω₀ H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : Ω₀ → H) (k : ℕ) (i : Fin n)
    (q : Ω₀ × (Fin k × Fin n → Ξ)) : H :=
  F i (prefZNext F C γ z₀ k q) - F i (prefZ F C γ z₀ k q)

private noncomputable def prefDF {Ξ Ω₀ H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : Ω₀ → H) (k : ℕ)
    (q : Ω₀ × (Fin k × Fin n → Ξ)) : H :=
  finiteSumOp F (prefZNext F C γ z₀ k q) - finiteSumOp F (prefZ F C γ z₀ k q)

private noncomputable def prefErr {Ξ Ω₀ H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : Ω₀ → H) (k : ℕ)
    (q : Ω₀ × (Fin k × Fin n → Ξ)) : H :=
  finiteSumOp F (prefZ F C γ z₀ k q) - prefG F C γ z₀ k q

private lemma pref_comp_prodMap_eq {Ξ Ω₀ H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : Ω₀ → H) (k : ℕ)
    (p : Ω₀ × ((ℕ × Fin n) → Ξ)) :
    let q := Prod.map (id : Ω₀ → Ω₀) (epochPrefixProj k n) p
    prefZ F C γ z₀ k q = (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst ∧
      prefG F C γ z₀ k q = (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd ∧
      prefZNext F C γ z₀ k q = (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst ∧
      (∀ i : Fin n, prefV F C γ z₀ k i q =
        F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
          F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst) ∧
      prefDF F C γ z₀ k q =
        finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
          finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst ∧
      prefErr F C γ z₀ k q =
        finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst -
          (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd := by
  intro q
  have hk : marinaEpochPrefix F C γ (z₀ p.fst) k (epochPrefixProj k n p.snd) =
      marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k :=
    (marinaEpoch_eq_marinaEpochPrefix F C γ (z₀ p.fst) p.snd k).symm
  have hz : prefZ F C γ z₀ k q = (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst :=
    congrArg Prod.fst hk
  have hg : prefG F C γ z₀ k q = (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd :=
    congrArg Prod.snd hk
  have hzNext : prefZNext F C γ z₀ k q =
      (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst := by
    rw [prefZNext, hz, hg, ← marinaEpoch_fst_succ]
  refine ⟨hz, hg, hzNext, fun i ↦ ?_, ?_, ?_⟩
  · rw [prefV, hzNext, hz]
  · rw [prefDF, hzNext, hz]
  · rw [prefErr, hz, hg]

private lemma epochStepSplit_decomp {Ξ Ω₀ H : Type*} [AddCommGroup H] [Module ℝ H]
    {n : ℕ} (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : Ω₀ → H) (k : ℕ)
    (p : Ω₀ × ((ℕ × Fin n) → Ξ)) :
    let r := epochStepSplit Ω₀ k n p
    let Δ := (n : ℝ)⁻¹ •
      ∑ i : Fin n, (C (r.snd i) (prefV F C γ z₀ k i r.fst) - prefV F C γ z₀ k i r.fst)
    (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd =
        (prefG F C γ z₀ k r.fst + prefDF F C γ z₀ k r.fst) + Δ ∧
      (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd -
          (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd =
        prefDF F C γ z₀ k r.fst + Δ ∧
      finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
          (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd =
        prefErr F C γ z₀ k r.fst - Δ := by
  intro r Δ
  have hr1 : r.fst = Prod.map (id : Ω₀ → Ω₀) (epochPrefixProj k n) p := rfl
  obtain ⟨hz, hg, hzNext, hv, hdF, herr⟩ := pref_comp_prodMap_eq F C γ z₀ k p
  rw [← hr1] at hz hg hzNext hv hdF herr
  have hcurry : ∀ i : Fin n, Function.curry p.snd k i = r.snd i := fun _ ↦ rfl
  have hdF_sum : prefDF F C γ z₀ k r.fst = (n : ℝ)⁻¹ • ∑ i : Fin n, prefV F C γ z₀ k i r.fst :=
    finiteSumOp_sub F (prefZNext F C γ z₀ k r.fst) (prefZ F C γ z₀ k r.fst)
  have hsnd :
      (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd =
        (prefG F C γ z₀ k r.fst + prefDF F C γ z₀ k r.fst) + Δ := by
    rw [marinaEpoch_snd_succ, ← hg]
    simp_rw [hcurry, ← hv]
    rw [add_assoc, hdF_sum]
    dsimp only [Δ]
    rw [avg_add_avg_sub_eq]
  refine ⟨hsnd, ?_, ?_⟩
  · rw [hsnd, ← hg]
    abel
  · rw [hsnd, ← hzNext]
    dsimp only [prefDF, prefErr]
    abel

private lemma epoch_step_pref_memLp
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {ℓ α : ℝ}
    (hℓ : 0 < ℓ) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (γ : ℝ) {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) :
    let P_pref := P₀.prod ((marinaEpochMeasure μC n).map (epochPrefixProj k n))
    MemLp (prefZ F C γ z₀ k) 2 P_pref ∧
      MemLp (prefG F C γ z₀ k) 2 P_pref ∧
      MemLp (prefZNext F C γ z₀ k) 2 P_pref ∧
      (∀ i : Fin n, MemLp (prefV F C γ z₀ k i) 2 P_pref) ∧
      MemLp (prefDF F C γ z₀ k) 2 P_pref ∧
      MemLp (prefErr F C γ z₀ k) 2 P_pref := by
  have hz : MemLp (prefZ F C γ z₀ k) 2 _ := memLp_marinaEpochPrefix_fst hℓ hF hC hC_meas γ hz₀ k
  have hg : MemLp (prefG F C γ z₀ k) 2 _ := memLp_marinaEpochPrefix_snd hℓ hF hC hC_meas γ hz₀ k
  have hzNext : MemLp (prefZNext F C γ z₀ k) 2 _ := hz.sub (hg.const_smul γ)
  have hFinv := lipschitzWith_of_isCocoercive_inv hℓ
    (IsCocoercive.finiteSumOp (one_div_nonneg.mpr hℓ.le) hF)
  exact ⟨hz, hg, hzNext,
    fun i ↦ memLp_sub_comp_lipschitz (lipschitzWith_of_isCocoercive_inv hℓ (hF i)) hzNext hz,
    memLp_sub_comp_lipschitz hFinv hzNext hz,
    (memLp_marinaEpochPrefix_finiteSumOp hℓ hF hC hC_meas γ hz₀ k).sub hg⟩

private lemma integral_marinaEpoch_zero_snd_sq
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} (F : Fin n → H → H)
    (C : Ξ → H → H) (μC : Measure Ξ) [IsProbabilityMeasure μC] (P₀ : Measure Ω₀)
    [SFinite P₀] (γ : ℝ) (z₀ : Ω₀ → H) :
    ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
        ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) 0).snd‖ ^ 2
      ∂(P₀.prod (marinaEpochMeasure μC n)) =
      ∫ ω, ‖finiteSumOp F (z₀ ω)‖ ^ 2 ∂P₀ := by
  simp_rw [marinaEpoch_snd_zero]
  rw [integral_fun_fst (fun ω ↦ ‖finiteSumOp F (z₀ ω)‖ ^ 2), probReal_univ, one_smul]

private lemma integral_norm_sq_eq_zero_of_not_nontrivial
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    (hnt : ¬ Nontrivial H) (ν : Measure Ω) (f : Ω → H) :
    ∫ ω, ‖f ω‖ ^ 2 ∂ν = 0 := by
  have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
  have hzero : ∀ ω, ‖f ω‖ ^ 2 = 0 := fun ω ↦ by
    rw [Subsingleton.elim (f ω) 0, norm_zero, zero_pow two_ne_zero]
  simp_rw [hzero, integral_zero]

private lemma two_mul_eq_neg_two_div_mul_neg {γ x : ℝ} (hγ : γ ≠ 0) :
    2 * x = -(2 / γ) * (-γ * x) := by
  field_simp [hγ]

private lemma avg_var_coef_add {n : ℝ} {α S : ℝ} (hn : n ≠ 0) :
    n⁻¹ * S + (α / n ^ 2) * S = ((1 + α / n) / n) * S := by
  field_simp [hn]

private lemma weight_combo_le {w₁ w₂ w₃ γ ℓ μ n S I_F I_g I_in : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 2)
    (hγ : 0 < γ) (hℓ : 0 < ℓ) (hn : n ≠ 0)
    (hb1 : n⁻¹ * ℓ⁻¹ * S ≤ I_in)
    (hb2 : ℓ⁻¹ * I_F ≤ I_in)
    (hb3 : (μ * γ ^ 2) * I_g ≤ I_in) :
    (w₁ / (γ * ℓ)) * (n⁻¹ * S) + (w₂ / (γ * ℓ)) * I_F + (w₃ * γ * μ) * I_g ≤
      (2 / γ) * I_in := by
  have hw1_mul := mul_le_mul_of_nonneg_left hb1 (div_nonneg hw₁ hγ.le)
  have hw2_mul := mul_le_mul_of_nonneg_left hb2 (div_nonneg hw₂ hγ.le)
  have hw3_mul := mul_le_mul_of_nonneg_left hb3 (div_nonneg hw₃ hγ.le)
  have h1 : (w₁ / γ) * (n⁻¹ * ℓ⁻¹ * S) = (w₁ / (γ * ℓ)) * (n⁻¹ * S) := by
    field_simp [hγ.ne', hℓ.ne', hn]
  have h2 : (w₂ / γ) * (ℓ⁻¹ * I_F) = (w₂ / (γ * ℓ)) * I_F := by
    field_simp [hγ.ne', hℓ.ne']
  have h3 : (w₃ / γ) * ((μ * γ ^ 2) * I_g) = (w₃ * γ * μ) * I_g := by
    field_simp [hγ.ne']
  have h4 : (w₁ / γ) * I_in + (w₂ / γ) * I_in + (w₃ / γ) * I_in = (2 / γ) * I_in := by
    rw [← add_mul, ← add_mul, ← add_div, ← add_div, hsum]
  linarith

private lemma alpha_div_sq_eq {α n S : ℝ} (hn : n ≠ 0) :
    (α / n ^ 2) * S = (α / n) * (n⁻¹ * S) := by
  field_simp [hn]

private lemma telescoping_algebra {γ ℓ α n S G_k G_next : ℝ}
    (hγ : 0 < γ) (hℓ : 0 < ℓ) (hn : 0 < n) (hα : 0 ≤ α)
    (hγ_lt : γ < 1 / (ℓ * (1 + α / n)))
    (hstep : G_next ≤ G_k + n⁻¹ * S + (α / n - 1 / (γ * ℓ)) * (n⁻¹ * S)) :
    ((1 + α / n) / n) * S ≤
      ((γ * ℓ * (1 + α / n)) / (1 - γ * ℓ * (1 + α / n))) * (G_k - G_next) := by
  set B := ((1 + α / n) / n) * S
  have hn_ne : n ≠ 0 := hn.ne'
  have hc_pos : 0 < 1 + α / n := by positivity
  have hden_pos : 0 < ℓ * (1 + α / n) := mul_pos hℓ hc_pos
  have hθ_pos : 0 < γ * ℓ * (1 + α / n) := mul_pos (mul_pos hγ hℓ) hc_pos
  have hθ_lt : γ * ℓ * (1 + α / n) < 1 := by
    have h := (lt_div_iff₀ hden_pos).mp hγ_lt
    linarith
  have h1_sub_pos : 0 < 1 - γ * ℓ * (1 + α / n) := sub_pos.mpr hθ_lt
  have hident :
      n⁻¹ * S + (α / n - 1 / (γ * ℓ)) * (n⁻¹ * S) =
        (1 - 1 / (γ * ℓ * (1 + α / n))) * B := by
    dsimp only [B]
    field_simp [hn_ne, hγ.ne', hℓ.ne', hc_pos.ne']
    ring
  have hstep_B : G_next ≤ G_k + (1 - 1 / (γ * ℓ * (1 + α / n))) * B := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep_B hθ_pos.le
  have hprod_B :
      (γ * ℓ * (1 + α / n)) * ((1 - 1 / (γ * ℓ * (1 + α / n))) * B) =
        -(1 - γ * ℓ * (1 + α / n)) * B := by
    field_simp [hθ_pos.ne']
    ring
  have hrearr :
      B * (1 - γ * ℓ * (1 + α / n)) ≤ (γ * ℓ * (1 + α / n)) * (G_k - G_next) := by
    linarith [hmul, hprod_B]
  have hrhs_eq :
      ((γ * ℓ * (1 + α / n)) / (1 - γ * ℓ * (1 + α / n))) * (G_k - G_next) =
        ((γ * ℓ * (1 + α / n)) * (G_k - G_next)) / (1 - γ * ℓ * (1 + α / n)) :=
    div_mul_eq_mul_div (γ * ℓ * (1 + α / n)) (1 - γ * ℓ * (1 + α / n)) (G_k - G_next)
  rw [hrhs_eq, le_div_iff₀ h1_sub_pos]
  exact hrearr

private lemma integral_norm_add_sq_sub_smul
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ν : Measure Ω} {u v w : Ω → H} {γ : ℝ} (hγ : γ ≠ 0)
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν)
    (hw : ∀ ω, w ω = (-γ) • u ω) :
    ∫ ω, ‖u ω + v ω‖ ^ 2 ∂ν =
      ∫ ω, ‖u ω‖ ^ 2 ∂ν + ∫ ω, ‖v ω‖ ^ 2 ∂ν - (2 / γ) * ∫ ω, ⟪w ω, v ω⟫_ℝ ∂ν := by
  have hint1 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) ν := integrable_sq_norm_of_memLp hu
  have hint2 : Integrable (fun ω ↦ 2 * ⟪u ω, v ω⟫_ℝ) ν :=
    (integrable_inner_of_memLp hu hv).const_mul 2
  have hint3 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) ν := integrable_sq_norm_of_memLp hv
  simp_rw [norm_add_sq_real]
  rw [integral_add (f := fun ω ↦ ‖u ω‖ ^ 2 + 2 * ⟪u ω, v ω⟫_ℝ)
      (g := fun ω ↦ ‖v ω‖ ^ 2) (hint1.add hint2) hint3,
    integral_add hint1 hint2]
  have hcross :
      ∫ ω, 2 * ⟪u ω, v ω⟫_ℝ ∂ν = -(2 / γ) * ∫ ω, ⟪w ω, v ω⟫_ℝ ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [hw ω, real_inner_smul_left]
    exact two_mul_eq_neg_two_div_mul_neg hγ
  rw [hcross]
  ring

end PrivateHelpers

/-! ### Step Bounds and Contraction for Lemma 1 -/

section Lemma1Section

/-- **Shared one-step variance-expanded bound** for `marinaEpoch`: expands the second moment of
`g^{k+1}` by splitting step `k` from the prefix, applying independent $n$-worker unbiased
compression variance reduction, and substituting `g^k = -γ⁻¹ • (z^{k+1} - z^k)` when `γ ≠ 0`. -/
theorem inner_grad_norm_sq_step_le
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {ℓ α γ : ℝ}
    (hℓ : 0 < ℓ) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (hγ_ne : γ ≠ 0) {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) :
    ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
        ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd‖ ^ 2
      ∂(P₀.prod (marinaEpochMeasure μC n)) ≤
      ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
          ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd‖ ^ 2
        ∂(P₀.prod (marinaEpochMeasure μC n)) +
      ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
          ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
            finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst‖ ^ 2
        ∂(P₀.prod (marinaEpochMeasure μC n)) +
      (α / (n : ℝ) ^ 2) * ∑ i : Fin n,
        ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
            ‖F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
              F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst‖ ^ 2
          ∂(P₀.prod (marinaEpochMeasure μC n)) -
      (2 / γ) *
        ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
            ⟪(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
                (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst,
              finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
                finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst⟫_ℝ
          ∂(P₀.prod (marinaEpochMeasure μC n)) := by
  let P_prod := P₀.prod (marinaEpochMeasure μC n)
  let P_pref := P₀.prod ((marinaEpochMeasure μC n).map (epochPrefixProj k n))
  let P_workers : Measure (Fin n → Ξ) := Measure.pi fun _ : Fin n ↦ μC
  obtain ⟨-, hg_pref, -, hv_pref, hdF_pref, -⟩ :=
    epoch_step_pref_memLp hℓ hF hC hC_meas γ hz₀ k
  have hu_pref : MemLp (fun q ↦ prefG F C γ z₀ k q + prefDF F C γ z₀ k q) 2 P_pref :=
    hg_pref.add hdF_pref
  have hvar := hC.integral_prod_pi_norm_add_avg_sub_sq_le hC_meas hu_pref hv_pref
  have hmp_split := measurePreserving_epochStepSplit Ω₀ P₀ μC k n
  have hmp_pref := measurePreserving_prodMap_epochPrefixProj P₀ μC k n
  have hlhs :
      ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
          ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd‖ ^ 2 ∂P_prod =
        ∫ r : (Ω₀ × (Fin k × Fin n → Ξ)) × (Fin n → Ξ),
            ‖(prefG F C γ z₀ k r.fst + prefDF F C γ z₀ k r.fst) +
              (n : ℝ)⁻¹ • ∑ i : Fin n,
                (C (r.snd i) (prefV F C γ z₀ k i r.fst) - prefV F C γ z₀ k i r.fst)‖ ^ 2
          ∂(P_pref.prod P_workers) := by
    rw [integral_norm_sq_comp_measurePreserving hmp_split
      (hC.memLp_prod_pi_add_avg_sub hC_meas hu_pref hv_pref)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [(epochStepSplit_decomp F C γ z₀ k p).left]
  have hu_eq :
      ∫ q, ‖prefG F C γ z₀ k q + prefDF F C γ z₀ k q‖ ^ 2 ∂P_pref =
        ∫ p, ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd +
            (finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
              finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst)‖ ^ 2
          ∂P_prod := by
    rw [integral_norm_sq_comp_measurePreserving hmp_pref hu_pref]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    obtain ⟨-, hg, -, -, hdF, -⟩ := pref_comp_prodMap_eq F C γ z₀ k p
    rw [hg, hdF]
  have hv_eq : ∀ i : Fin n,
      ∫ q, ‖prefV F C γ z₀ k i q‖ ^ 2 ∂P_pref =
        ∫ p, ‖F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
            F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst‖ ^ 2 ∂P_prod := by
    intro i
    rw [integral_norm_sq_comp_measurePreserving hmp_pref (hv_pref i)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    obtain ⟨-, -, -, hv, -, -⟩ := pref_comp_prodMap_eq F C γ z₀ k p
    rw [hv i]
  have hg_mem := memLp_marinaEpoch_snd hℓ hF hC hC_meas γ hz₀ k
  have hdF_mem :
      MemLp (fun p : Ω₀ × ((ℕ × Fin n) → Ξ) ↦
          finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
            finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst)
        2 P_prod :=
    (memLp_marinaEpoch_finiteSumOp hℓ hF hC hC_meas γ hz₀ (k + 1)).sub
      (memLp_marinaEpoch_finiteSumOp hℓ hF hC hC_meas γ hz₀ k)
  have hexpand :=
    integral_norm_add_sq_sub_smul (ν := P_prod)
      (w := fun p : Ω₀ × ((ℕ × Fin n) → Ξ) ↦
        (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
          (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst)
      hγ_ne hg_mem hdF_mem fun p ↦ by
        rw [marinaEpoch_fst_succ, neg_smul]
        abel
  rw [hlhs]
  refine hvar.trans_eq ?_
  rw [hu_eq, hexpand]
  have hs :
      ∑ i : Fin n, ∫ q, ‖prefV F C γ z₀ k i q‖ ^ 2 ∂P_pref =
        ∑ i : Fin n,
          ∫ p, ‖F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
              F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst‖ ^ 2 ∂P_prod :=
    Finset.sum_congr rfl fun i _ ↦ hv_eq i
  rw [hs]
  abel

private lemma one_step_split_bound
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {ℓ μ α γ : ℝ}
    (hℓ : 0 < ℓ) (hn : 0 < n)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (hγ_pos : 0 < γ) {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ)
    (w₁ w₂ w₃ : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 2) :
    let P_prod := P₀.prod (marinaEpochMeasure μC n)
    let z := fun j (p : Ω₀ × ((ℕ × Fin n) → Ξ)) ↦
      (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) j).fst
    let g := fun j (p : Ω₀ × ((ℕ × Fin n) → Ξ)) ↦
      (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) j).snd
    ∫ p, ‖g (k + 1) p‖ ^ 2 ∂P_prod ≤
      (1 - w₃ * γ * μ) * ∫ p, ‖g k p‖ ^ 2 ∂P_prod +
        (1 - w₂ / (γ * ℓ)) * ∫ p, ‖finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)‖ ^ 2
          ∂P_prod +
        (α / (n : ℝ) - w₁ / (γ * ℓ)) * ((n : ℝ)⁻¹ *
          ∑ i : Fin n, ∫ p, ‖F i (z (k + 1) p) - F i (z k p)‖ ^ 2 ∂P_prod) := by
  intro P_prod z g
  have hFcoc : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i) :=
    fun i ↦ (isCocoercive_inv_iff hℓ).mpr (hF i)
  have hFsum_coc : IsCocoercive (1 / ℓ) (finiteSumOp F) :=
    IsCocoercive.finiteSumOp (one_div_nonneg.mpr hℓ.le) hFcoc
  have hstep := inner_grad_norm_sq_step_le hℓ hFcoc hC hC_meas hγ_pos.ne' hz₀ k
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmem_z_diff : MemLp (fun p ↦ z (k + 1) p - z k p) 2 P_prod :=
    (memLp_marinaEpoch_fst hℓ hFcoc hC hC_meas γ hz₀ (k + 1)).sub
      (memLp_marinaEpoch_fst hℓ hFcoc hC hC_meas γ hz₀ k)
  have hmem_F_diff : MemLp (fun p ↦ finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)) 2
      P_prod :=
    (memLp_marinaEpoch_finiteSumOp hℓ hFcoc hC hC_meas γ hz₀ (k + 1)).sub
      (memLp_marinaEpoch_finiteSumOp hℓ hFcoc hC hC_meas γ hz₀ k)
  have hmem_Fi_diff : ∀ i : Fin n,
      MemLp (fun p ↦ F i (z (k + 1) p) - F i (z k p)) 2 P_prod := fun i ↦
    (memLp_marinaEpoch_apply hℓ hFcoc hC hC_meas γ hz₀ (k + 1) i).sub
      (memLp_marinaEpoch_apply hℓ hFcoc hC hC_meas γ hz₀ k i)
  have hmem_g : MemLp (g k) 2 P_prod := memLp_marinaEpoch_snd hℓ hFcoc hC hC_meas γ hz₀ k
  have hint_inner :
      Integrable (fun p ↦ ⟪z (k + 1) p - z k p,
        finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)⟫_ℝ) P_prod :=
    integrable_inner_of_memLp hmem_z_diff hmem_F_diff
  have hint_inner_i : ∀ i : Fin n,
      Integrable (fun p ↦ ⟪z (k + 1) p - z k p, F i (z (k + 1) p) - F i (z k p)⟫_ℝ) P_prod :=
    fun i ↦ integrable_inner_of_memLp hmem_z_diff (hmem_Fi_diff i)
  have hint_Fi_sq : ∀ i : Fin n,
      Integrable (fun p ↦ ‖F i (z (k + 1) p) - F i (z k p)‖ ^ 2) P_prod :=
    fun i ↦ integrable_sq_norm_of_memLp (hmem_Fi_diff i)
  have hint_F_sq :
      Integrable (fun p ↦ ‖finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)‖ ^ 2) P_prod :=
    integrable_sq_norm_of_memLp hmem_F_diff
  have hint_g_sq : Integrable (fun p ↦ ‖g k p‖ ^ 2) P_prod := integrable_sq_norm_of_memLp hmem_g
  have hinner_split_eq :
      ∫ p, ⟪z (k + 1) p - z k p,
          finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)⟫_ℝ ∂P_prod =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ p, ⟪z (k + 1) p - z k p, F i (z (k + 1) p) - F i (z k p)⟫_ℝ ∂P_prod := by
    have hpt : ∀ p,
        ⟪z (k + 1) p - z k p, finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)⟫_ℝ =
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            ⟪z (k + 1) p - z k p, F i (z (k + 1) p) - F i (z k p)⟫_ℝ := by
      intro p
      rw [finiteSumOp_sub, inner_smul_right, inner_sum]
    simp_rw [hpt]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_inner_i i]
  have hbound1 :
      (n : ℝ)⁻¹ * ℓ⁻¹ * ∑ i : Fin n, ∫ p, ‖F i (z (k + 1) p) - F i (z k p)‖ ^ 2 ∂P_prod ≤
        ∫ p, ⟪z (k + 1) p - z k p,
          finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)⟫_ℝ ∂P_prod := by
    rw [hinner_split_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono ((hint_Fi_sq i).const_mul ℓ⁻¹) (hint_inner_i i) fun p ↦ ?_
    dsimp only
    rw [real_inner_comm]
    exact (inv_mul_le_iff₀ hℓ).mpr (hF i (z (k + 1) p) (z k p))
  have hbound2 :
      ℓ⁻¹ * ∫ p, ‖finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)‖ ^ 2 ∂P_prod ≤
        ∫ p, ⟪z (k + 1) p - z k p,
          finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)⟫_ℝ ∂P_prod := by
    rw [← integral_const_mul]
    refine integral_mono (hint_F_sq.const_mul ℓ⁻¹) hint_inner fun p ↦ ?_
    dsimp only
    rw [real_inner_comm]
    simpa only [one_div] using (isCocoercive_iff.mp hFsum_coc) (z (k + 1) p) (z k p)
  have hbound3 :
      (μ * γ ^ 2) * ∫ p, ‖g k p‖ ^ 2 ∂P_prod ≤
        ∫ p, ⟪z (k + 1) p - z k p,
          finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)⟫_ℝ ∂P_prod := by
    rw [← integral_const_mul]
    refine integral_mono (hint_g_sq.const_mul (μ * γ ^ 2)) hint_inner fun p ↦ ?_
    dsimp only
    have hzd : z (k + 1) p - z k p = (-γ) • g k p := by
      dsimp only [z, g]
      rw [marinaEpoch_fst_succ, neg_smul]
      abel
    have hsm := (isStronglyMonotoneOperator_iff.mp hstrong) (z (k + 1) p) (z k p)
    have hnorm : ‖z (k + 1) p - z k p‖ ^ 2 = γ ^ 2 * ‖g k p‖ ^ 2 := by
      rw [hzd, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hγ_pos, mul_pow]
    rw [real_inner_comm]
    calc (μ * γ ^ 2) * ‖g k p‖ ^ 2
        = μ * ‖z (k + 1) p - z k p‖ ^ 2 := by rw [hnorm]; ring
      _ ≤ ⟪finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p), z (k + 1) p - z k p⟫_ℝ := hsm
  have hcomb := weight_combo_le hw₁ hw₂ hw₃ hsum hγ_pos hℓ hn_ne hbound1 hbound2 hbound3
  have hα_rewrite := alpha_div_sq_eq (α := α)
    (S := ∑ i : Fin n, ∫ p, ‖F i (z (k + 1) p) - F i (z k p)‖ ^ 2 ∂P_prod) hn_ne
  change ∫ p, ‖g (k + 1) p‖ ^ 2 ∂P_prod ≤ _
  have hstep' : ∫ p, ‖g (k + 1) p‖ ^ 2 ∂P_prod ≤
      ∫ p, ‖g k p‖ ^ 2 ∂P_prod +
        ∫ p, ‖finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)‖ ^ 2 ∂P_prod +
        (α / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ p, ‖F i (z (k + 1) p) - F i (z k p)‖ ^ 2 ∂P_prod -
        (2 / γ) * ∫ p, ⟪z (k + 1) p - z k p,
          finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)⟫_ℝ ∂P_prod := hstep
  linarith

/-- **One-step inner estimator contraction**: under $\ell$-cocoercivity of each $F_i$, $\mu$-strong
monotonicity of `finiteSumOp F` ($\mu > 0$), an unbiased $\alpha$-compressor, and
$0 < \gamma \le \frac{1}{2 \ell (1 + \alpha / n)}$, the inner estimator satisfies
$\mathbb{E}\|g^{k+1}\|^2 \le (1 - \frac{2 \gamma \mu}{3}) \mathbb{E}\|g^k\|^2$. -/
theorem lemma_1_step
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {ℓ μ α γ : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (2 * ℓ * (1 + α / (n : ℝ))))
    {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) :
    ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
        ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd‖ ^ 2
      ∂(P₀.prod (marinaEpochMeasure μC n)) ≤
      (1 - 2 * γ * μ / 3) *
        ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
            ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd‖ ^ 2
          ∂(P₀.prod (marinaEpochMeasure μC n)) := by
  by_cases hnt : Nontrivial H
  · obtain ⟨hℓ, _⟩ := pos_and_le_of_isStronglyMonotone_finiteSumOp hμ hstrong hF
    have hn : 0 < n := pos_of_isStronglyMonotone_finiteSumOp hμ hstrong
    have hα : 0 ≤ α := hC.nonneg
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hstep := one_step_split_bound hℓ hn hF hstrong hC hC_meas hγ_pos hz₀ k
      (2 / 3) (2 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hden_pos : 0 < 2 * ℓ * (1 + α / (n : ℝ)) := by positivity
    have hprod_le : γ * (2 * ℓ * (1 + α / (n : ℝ))) ≤ 1 :=
      (le_div_iff₀ hden_pos).mp hγ_le
    have hγℓ_pos : 0 < γ * ℓ := mul_pos hγ_pos hℓ
    have hc₂ : 1 - (2 / 3 : ℝ) / (γ * ℓ) ≤ 0 := by
      have hγℓ_le : γ * ℓ ≤ 1 / 2 := by
        have hαn : 0 ≤ α / (n : ℝ) := div_nonneg hα hn_pos.le
        nlinarith
      have hdiv_ge : (4 / 3 : ℝ) ≤ (2 / 3 : ℝ) / (γ * ℓ) := by
        rw [le_div_iff₀ hγℓ_pos]
        linarith
      linarith
    have hc₁ : α / (n : ℝ) - (2 / 3 : ℝ) / (γ * ℓ) ≤ 0 := by
      have hle : γ * ℓ * (α / (n : ℝ)) ≤ 1 / 2 := by
        nlinarith [mul_nonneg hγ_pos.le hℓ.le]
      have hle' : (α / (n : ℝ)) * (γ * ℓ) ≤ 2 / 3 := by linarith
      have hdiv : α / (n : ℝ) ≤ (2 / 3 : ℝ) / (γ * ℓ) :=
        (le_div_iff₀ hγℓ_pos).mpr hle'
      linarith
    have hnonneg_F :
        0 ≤ ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
            ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
              finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst‖ ^ 2
          ∂(P₀.prod (marinaEpochMeasure μC n)) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnonneg_Fi :
        0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
              ‖F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
                F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst‖ ^ 2
            ∂(P₀.prod (marinaEpochMeasure μC n)) :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have ht₂ :
        (1 - (2 / 3 : ℝ) / (γ * ℓ)) *
          ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
              ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
                finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst‖ ^ 2
            ∂(P₀.prod (marinaEpochMeasure μC n)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc₂ hnonneg_F
    have ht₁ :
        (α / (n : ℝ) - (2 / 3 : ℝ) / (γ * ℓ)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
                ‖F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
                  F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst‖ ^ 2
              ∂(P₀.prod (marinaEpochMeasure μC n))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc₁ hnonneg_Fi
    have hcoef : (1 - (2 / 3 : ℝ) * γ * μ) = 1 - 2 * γ * μ / 3 := by ring
    dsimp only at hstep
    rw [hcoef] at hstep
    linarith
  · rw [integral_norm_sq_eq_zero_of_not_nontrivial hnt,
      integral_norm_sq_eq_zero_of_not_nontrivial hnt, mul_zero]

/-- **Geometric decay of the inner compressed estimator second moment** across `K` inner steps of
`MARINA`: $\mathbb{E}\|g^K\|^2 \le (1 - \frac{2 \gamma \mu}{3})^K \mathbb{E}\|F(z^0)\|^2$, under
$\ell$-cocoercivity of each $F_i$, $\mu$-strong monotonicity of `finiteSumOp F` ($\mu > 0$), an
unbiased $\alpha$-compressor, and $0 < \gamma \le \frac{1}{2 \ell (1 + \alpha / n)}$. -/
theorem lemma_1
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {ℓ μ α γ : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (2 * ℓ * (1 + α / (n : ℝ))))
    {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (K : ℕ) :
    ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
        ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).snd‖ ^ 2
      ∂(P₀.prod (marinaEpochMeasure μC n)) ≤
      (1 - 2 * γ * μ / 3) ^ K * ∫ ω, ‖finiteSumOp F (z₀ ω)‖ ^ 2 ∂P₀ := by
  by_cases hnt : Nontrivial H
  · obtain ⟨hℓ, hμℓ⟩ := pos_and_le_of_isStronglyMonotone_finiteSumOp hμ hstrong hF
    have hn : 0 < n := pos_of_isStronglyMonotone_finiteSumOp hμ hstrong
    have hα : 0 ≤ α := hC.nonneg
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hfac_nonneg : 0 ≤ 1 - 2 * γ * μ / 3 := by
      have hden_pos : 0 < 2 * ℓ * (1 + α / (n : ℝ)) := by positivity
      have hprod_le : γ * (2 * ℓ * (1 + α / (n : ℝ))) ≤ 1 :=
        (le_div_iff₀ hden_pos).mp hγ_le
      have hαn : 0 ≤ α / (n : ℝ) := div_nonneg hα hn_pos.le
      have hγℓ_le : γ * ℓ ≤ 1 / 2 := by nlinarith
      have hγμ_le : γ * μ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hμℓ hγ_pos.le).trans hγℓ_le
      linarith
    induction K with
    | zero =>
        rw [pow_zero, one_mul, integral_marinaEpoch_zero_snd_sq]
    | succ k ih =>
        calc
          ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
              ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd‖ ^ 2
            ∂(P₀.prod (marinaEpochMeasure μC n))
            ≤ (1 - 2 * γ * μ / 3) *
                ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
                    ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd‖ ^ 2
                  ∂(P₀.prod (marinaEpochMeasure μC n)) :=
              lemma_1_step hμ hF hstrong hC hC_meas hγ_pos hγ_le hz₀ k
          _ ≤ (1 - 2 * γ * μ / 3) *
                ((1 - 2 * γ * μ / 3) ^ k * ∫ ω, ‖finiteSumOp F (z₀ ω)‖ ^ 2 ∂P₀) :=
              mul_le_mul_of_nonneg_left ih hfac_nonneg
          _ = (1 - 2 * γ * μ / 3) ^ (k + 1) * ∫ ω, ‖finiteSumOp F (z₀ ω)‖ ^ 2 ∂P₀ := by
              rw [pow_succ']
              ring
  · rw [integral_norm_sq_eq_zero_of_not_nontrivial hnt,
      integral_norm_sq_eq_zero_of_not_nontrivial hnt, mul_zero]

/-- Deterministic initial-point specialization of `Papers.arxiv_2412_14935.lemma_1` directly on
`marinaEpochMeasure μC n`. -/
theorem lemma_1_const
    {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {ℓ μ α γ : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (2 * ℓ * (1 + α / (n : ℝ))))
    (z₀ : H) (K : ℕ) :
    ∫ ξ : (ℕ × Fin n) → Ξ,
        ‖(marinaEpoch F C γ z₀ (Function.curry ξ) K).snd‖ ^ 2
      ∂(marinaEpochMeasure μC n) ≤
      (1 - 2 * γ * μ / 3) ^ K * ‖finiteSumOp F z₀‖ ^ 2 := by
  have h := lemma_1 (Ω₀ := Unit) (P₀ := Measure.dirac ()) hμ hF hstrong hC hC_meas hγ_pos hγ_le
    (memLp_const z₀) K
  rw [integral_fun_snd (fun ξ ↦ ‖(marinaEpoch F C γ z₀ (Function.curry ξ) K).snd‖ ^ 2),
    probReal_univ, one_smul, integral_const, probReal_univ, one_smul] at h
  exact h

end Lemma1Section

/-! ### Step Bounds, Repaired Lemma 2, and Counterexample Witness -/

section Lemma2Section

/-- **One-step estimator-error orthogonality bound**: for any stepsize $\gamma$,
$\mathbb{E}\|F(z^{k+1}) - g^{k+1}\|^2 \le
\mathbb{E}\|F(z^k) - g^k\|^2 + \mathbb{E}\|g^{k+1} - g^k\|^2$. -/
theorem inner_error_step_le
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {ℓ α γ : ℝ}
    (hℓ : 0 < ℓ) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) :
    ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
        ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
          (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd‖ ^ 2
      ∂(P₀.prod (marinaEpochMeasure μC n)) ≤
      ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
          ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst -
            (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd‖ ^ 2
        ∂(P₀.prod (marinaEpochMeasure μC n)) +
      ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
          ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd -
            (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd‖ ^ 2
        ∂(P₀.prod (marinaEpochMeasure μC n)) := by
  let P_prod := P₀.prod (marinaEpochMeasure μC n)
  let P_pref := P₀.prod ((marinaEpochMeasure μC n).map (epochPrefixProj k n))
  let P_workers : Measure (Fin n → Ξ) := Measure.pi fun _ : Fin n ↦ μC
  obtain ⟨-, -, -, hv_pref, hdF_pref, herr_pref⟩ :=
    epoch_step_pref_memLp hℓ hF hC hC_meas γ hz₀ k
  have hmp_split := measurePreserving_epochStepSplit Ω₀ P₀ μC k n
  have hmp_pref := measurePreserving_prodMap_epochPrefixProj P₀ μC k n
  have hsub_mem :
      MemLp
        (fun r : (Ω₀ × (Fin k × Fin n → Ξ)) × (Fin n → Ξ) ↦
          prefErr F C γ z₀ k r.fst -
            (n : ℝ)⁻¹ •
              ∑ i : Fin n, (C (r.snd i) (prefV F C γ z₀ k i r.fst) - prefV F C γ z₀ k i r.fst))
        2 (P_pref.prod P_workers) :=
    (herr_pref.comp_fst P_workers).sub (hC.memLp_prod_pi_avg_sub hC_meas hv_pref)
  have hlhs :
      ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
          ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
            (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd‖ ^ 2 ∂P_prod =
        ∫ r : (Ω₀ × (Fin k × Fin n → Ξ)) × (Fin n → Ξ),
            ‖prefErr F C γ z₀ k r.fst -
              (n : ℝ)⁻¹ • ∑ i : Fin n,
                (C (r.snd i) (prefV F C γ z₀ k i r.fst) - prefV F C γ z₀ k i r.fst)‖ ^ 2
          ∂(P_pref.prod P_workers) := by
    rw [integral_norm_sq_comp_measurePreserving hmp_split hsub_mem]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    obtain ⟨-, -, h3⟩ := epochStepSplit_decomp F C γ z₀ k p
    rw [h3]
  have hdiff_eq :
      ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
          ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd -
            (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd‖ ^ 2 ∂P_prod =
        ∫ r : (Ω₀ × (Fin k × Fin n → Ξ)) × (Fin n → Ξ),
            ‖prefDF F C γ z₀ k r.fst +
              (n : ℝ)⁻¹ • ∑ i : Fin n,
                (C (r.snd i) (prefV F C γ z₀ k i r.fst) - prefV F C γ z₀ k i r.fst)‖ ^ 2
          ∂(P_pref.prod P_workers) := by
    rw [integral_norm_sq_comp_measurePreserving hmp_split
      (hC.memLp_prod_pi_add_avg_sub hC_meas hdF_pref hv_pref)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    obtain ⟨-, h2, -⟩ := epochStepSplit_decomp F C γ z₀ k p
    rw [h2]
  have herr_eq :
      ∫ q, ‖prefErr F C γ z₀ k q‖ ^ 2 ∂P_pref =
        ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
            ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst -
              (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd‖ ^ 2 ∂P_prod := by
    rw [integral_norm_sq_comp_measurePreserving hmp_pref herr_pref]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    obtain ⟨-, -, -, -, -, herr⟩ := pref_comp_prodMap_eq F C γ z₀ k p
    rw [herr]
  have heq1 := integral_prod_pi_norm_sub_avg_sub_sq_eq hC hC_meas herr_pref hv_pref
  have heq2 := integral_prod_pi_norm_add_avg_sub_sq_eq hC hC_meas hdF_pref hv_pref
  have hdF_nonneg : 0 ≤ ∫ q, ‖prefDF F C γ z₀ k q‖ ^ 2 ∂P_pref :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [hlhs, hdiff_eq, ← herr_eq]
  linarith

/-- **One-step compressed increment bound**:
$\mathbb{E}\|g^{k+1} - g^k\|^2 \le \frac{1 + \alpha / n}{n} \sum_{i=1}^n
\mathbb{E}\|F_i(z^{k+1}) - F_i(z^k)\|^2$. -/
theorem inner_grad_diff_sq_le
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {ℓ α γ : ℝ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) :
    ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
        ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd -
          (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd‖ ^ 2
      ∂(P₀.prod (marinaEpochMeasure μC n)) ≤
      ((1 + α / (n : ℝ)) / (n : ℝ)) * ∑ i : Fin n,
        ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
            ‖F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
              F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst‖ ^ 2
          ∂(P₀.prod (marinaEpochMeasure μC n)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let P_prod := P₀.prod (marinaEpochMeasure μC n)
  let P_pref := P₀.prod ((marinaEpochMeasure μC n).map (epochPrefixProj k n))
  let P_workers : Measure (Fin n → Ξ) := Measure.pi fun _ : Fin n ↦ μC
  obtain ⟨-, -, -, hv_pref, hdF_pref, -⟩ :=
    epoch_step_pref_memLp hℓ hF hC hC_meas γ hz₀ k
  have hmp_split := measurePreserving_epochStepSplit Ω₀ P₀ μC k n
  have hmp_pref := measurePreserving_prodMap_epochPrefixProj P₀ μC k n
  have hlhs :
      ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
          ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd -
            (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd‖ ^ 2 ∂P_prod =
        ∫ r : (Ω₀ × (Fin k × Fin n → Ξ)) × (Fin n → Ξ),
            ‖prefDF F C γ z₀ k r.fst +
              (n : ℝ)⁻¹ • ∑ i : Fin n,
                (C (r.snd i) (prefV F C γ z₀ k i r.fst) - prefV F C γ z₀ k i r.fst)‖ ^ 2
          ∂(P_pref.prod P_workers) := by
    rw [integral_norm_sq_comp_measurePreserving hmp_split
      (hC.memLp_prod_pi_add_avg_sub hC_meas hdF_pref hv_pref)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    obtain ⟨-, h2, -⟩ := epochStepSplit_decomp F C γ z₀ k p
    rw [h2]
  have hvar := hC.integral_prod_pi_norm_add_avg_sub_sq_le hC_meas hdF_pref hv_pref
  have hdF_le :
      ∫ q, ‖prefDF F C γ z₀ k q‖ ^ 2 ∂P_pref ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ q, ‖prefV F C γ z₀ k i q‖ ^ 2 ∂P_pref := by
    have hv_sq : ∀ i : Fin n, Integrable (fun q ↦ ‖prefV F C γ z₀ k i q‖ ^ 2) P_pref :=
      fun i ↦ integrable_sq_norm_of_memLp (hv_pref i)
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hv_sq i, ← integral_const_mul]
    refine integral_mono (integrable_sq_norm_of_memLp hdF_pref)
      ((integrable_finsetSum Finset.univ fun i _ ↦ hv_sq i).const_mul (n : ℝ)⁻¹) fun q ↦ ?_
    dsimp only [prefDF, prefV]
    rw [finiteSumOp_sub]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      norm_finset_avg_sq_le (Finset.univ : Finset (Fin n))
        (fun i ↦ F i (prefZNext F C γ z₀ k q) - F i (prefZ F C γ z₀ k q))
  have hv_eq : ∀ i : Fin n,
      ∫ q, ‖prefV F C γ z₀ k i q‖ ^ 2 ∂P_pref =
        ∫ p, ‖F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
            F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst‖ ^ 2 ∂P_prod := by
    intro i
    rw [integral_norm_sq_comp_measurePreserving hmp_pref (hv_pref i)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    obtain ⟨-, -, -, hv, -, -⟩ := pref_comp_prodMap_eq F C γ z₀ k p
    rw [hv i]
  have hs :
      ∑ i : Fin n, ∫ q, ‖prefV F C γ z₀ k i q‖ ^ 2 ∂P_pref =
        ∑ i : Fin n,
          ∫ p, ‖F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
              F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst‖ ^ 2 ∂P_prod :=
    Finset.sum_congr rfl fun i _ ↦ hv_eq i
  have hcoef := avg_var_coef_add (α := α)
    (S := ∑ i : Fin n,
      ∫ p, ‖F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
          F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst‖ ^ 2 ∂P_prod) hn_ne
  rw [hlhs]
  refine (hvar.trans (add_le_add_left hdF_le _)).trans_eq ?_
  rw [hs, hcoef]

/-- **Telescoping local-operator difference bound**: when
$0 < \gamma < \frac{1}{\ell (1 + \alpha / n)}$, the weighted local operator variation is
controlled by the telescoping decrease $\mathbb{E}\|g^k\|^2 - \mathbb{E}\|g^{k+1}\|^2$. -/
theorem inner_grad_diff_sq_le_telescoping
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {ℓ μ α γ : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / (ℓ * (1 + α / (n : ℝ))))
    {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) :
    ((1 + α / (n : ℝ)) / (n : ℝ)) * ∑ i : Fin n,
        ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
            ‖F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).fst -
              F i (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).fst‖ ^ 2
          ∂(P₀.prod (marinaEpochMeasure μC n)) ≤
      ((γ * ℓ * (1 + α / (n : ℝ))) / (1 - γ * ℓ * (1 + α / (n : ℝ)))) *
        (∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
            ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) k).snd‖ ^ 2
          ∂(P₀.prod (marinaEpochMeasure μC n)) -
        ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
            ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) (k + 1)).snd‖ ^ 2
          ∂(P₀.prod (marinaEpochMeasure μC n))) := by
  by_cases hnt : Nontrivial H
  · obtain ⟨hℓ, _⟩ := pos_and_le_of_isStronglyMonotone_finiteSumOp hμ hstrong hF
    have hn : 0 < n := pos_of_isStronglyMonotone_finiteSumOp hμ hstrong
    have hα : 0 ≤ α := hC.nonneg
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hFcoc : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i) :=
      fun i ↦ (isCocoercive_inv_iff hℓ).mpr (hF i)
    let P_prod := P₀.prod (marinaEpochMeasure μC n)
    let z := fun j (p : Ω₀ × ((ℕ × Fin n) → Ξ)) ↦
      (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) j).fst
    let g := fun j (p : Ω₀ × ((ℕ × Fin n) → Ξ)) ↦
      (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) j).snd
    have hstep := one_step_split_bound hℓ hn hF hstrong hC hC_meas hγ_pos hz₀ k
      1 0 1 zero_le_one le_rfl zero_le_one (by norm_num)
    dsimp only at hstep
    have hdF_jensen :
        ∫ p, ‖finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)‖ ^ 2 ∂P_prod ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ p, ‖F i (z (k + 1) p) - F i (z k p)‖ ^ 2 ∂P_prod := by
      have hmem_F_diff :
          MemLp (fun p ↦ finiteSumOp F (z (k + 1) p) - finiteSumOp F (z k p)) 2 P_prod :=
        (memLp_marinaEpoch_finiteSumOp hℓ hFcoc hC hC_meas γ hz₀ (k + 1)).sub
          (memLp_marinaEpoch_finiteSumOp hℓ hFcoc hC hC_meas γ hz₀ k)
      have hint_Fi_sq : ∀ i : Fin n,
          Integrable (fun p ↦ ‖F i (z (k + 1) p) - F i (z k p)‖ ^ 2) P_prod := fun i ↦
        integrable_sq_norm_of_memLp
          ((memLp_marinaEpoch_apply hℓ hFcoc hC hC_meas γ hz₀ (k + 1) i).sub
            (memLp_marinaEpoch_apply hℓ hFcoc hC hC_meas γ hz₀ k i))
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_Fi_sq i, ← integral_const_mul]
      refine integral_mono (integrable_sq_norm_of_memLp hmem_F_diff)
        ((integrable_finsetSum Finset.univ fun i _ ↦ hint_Fi_sq i).const_mul (n : ℝ)⁻¹) fun p ↦ ?_
      dsimp only
      rw [finiteSumOp_sub]
      simpa only [Finset.card_univ, Fintype.card_fin] using
        norm_finset_avg_sq_le (Finset.univ : Finset (Fin n))
          (fun i ↦ F i (z (k + 1) p) - F i (z k p))
    have hG_nonneg : 0 ≤ ∫ p, ‖g k p‖ ^ 2 ∂P_prod := integral_nonneg fun _ ↦ sq_nonneg _
    have hdrop_μ :
        (1 - 1 * γ * μ) * ∫ p, ‖g k p‖ ^ 2 ∂P_prod ≤ ∫ p, ‖g k p‖ ^ 2 ∂P_prod := by
      have hγμ_nonneg : 0 ≤ γ * μ * ∫ p, ‖g k p‖ ^ 2 ∂P_prod := by positivity
      linarith
    have h0 : (1 - 0 / (γ * ℓ)) = (1 : ℝ) := by ring
    rw [h0, one_mul] at hstep
    exact telescoping_algebra hγ_pos hℓ hn_pos hα hγ_lt (by linarith)
  · simp_rw [integral_norm_sq_eq_zero_of_not_nontrivial hnt]
    simp

/-- **Inner estimator approximation-error bound**: under $\ell$-cocoercivity of each $F_i$,
$\mu$-strong monotonicity of `finiteSumOp F` ($\mu > 0$), an unbiased $\alpha$-compressor, and the
stepsize condition $0 < \gamma < \frac{1}{\ell (1 + \alpha / n)}$, the inner estimator error after
$K$ steps satisfies $\mathbb{E}\|F(z^K) - g^K\|^2 \le
\frac{\gamma \ell (1 + \alpha / n)}{1 - \gamma \ell (1 + \alpha / n)} \mathbb{E}\|F(z^0)\|^2$. -/
theorem lemma_2
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {ℓ μ α γ : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / (ℓ * (1 + α / (n : ℝ))))
    {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (K : ℕ) :
    ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
        ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).fst -
          (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).snd‖ ^ 2
      ∂(P₀.prod (marinaEpochMeasure μC n)) ≤
      ((γ * ℓ * (1 + α / (n : ℝ))) / (1 - γ * ℓ * (1 + α / (n : ℝ)))) *
        ∫ ω, ‖finiteSumOp F (z₀ ω)‖ ^ 2 ∂P₀ := by
  by_cases hnt : Nontrivial H
  · obtain ⟨hℓ, _⟩ := pos_and_le_of_isStronglyMonotone_finiteSumOp hμ hstrong hF
    have hn : 0 < n := pos_of_isStronglyMonotone_finiteSumOp hμ hstrong
    have hα : 0 ≤ α := hC.nonneg
    have hFcoc : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i) :=
      fun i ↦ (isCocoercive_inv_iff hℓ).mpr (hF i)
    let P_prod := P₀.prod (marinaEpochMeasure μC n)
    let coeff := (γ * ℓ * (1 + α / (n : ℝ))) / (1 - γ * ℓ * (1 + α / (n : ℝ)))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hc_pos : 0 < 1 + α / (n : ℝ) := by positivity
    have hden_pos : 0 < ℓ * (1 + α / (n : ℝ)) := mul_pos hℓ hc_pos
    have hθ_pos : 0 < γ * ℓ * (1 + α / (n : ℝ)) := mul_pos (mul_pos hγ_pos hℓ) hc_pos
    have hθ_lt : γ * ℓ * (1 + α / (n : ℝ)) < 1 := by
      have h := (lt_div_iff₀ hden_pos).mp hγ_lt
      linarith
    have hcoeff_nonneg : 0 ≤ coeff := div_nonneg hθ_pos.le (sub_pos.mpr hθ_lt).le
    have htele : ∀ K' : ℕ,
        ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
            ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K').fst -
              (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K').snd‖ ^ 2 ∂P_prod ≤
          coeff *
            (∫ ω, ‖finiteSumOp F (z₀ ω)‖ ^ 2 ∂P₀ -
              ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
                  ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K').snd‖ ^ 2 ∂P_prod) := by
      intro K'
      induction K' with
      | zero =>
          have h0 :
              ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
                  ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) 0).fst -
                    (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) 0).snd‖ ^ 2
                      ∂P_prod = 0 := by
            simp
          rw [h0, integral_marinaEpoch_zero_snd_sq, sub_self, mul_zero]
      | succ k ih =>
          have herr := inner_error_step_le hℓ hFcoc hC hC_meas hz₀ k (γ := γ)
          have hdiff := inner_grad_diff_sq_le hℓ hn hFcoc hC hC_meas hz₀ k (γ := γ)
          have htel :=
            inner_grad_diff_sq_le_telescoping hμ hF hstrong hC hC_meas hγ_pos hγ_lt hz₀ k
          dsimp only [P_prod, coeff] at ih ⊢
          linarith
    have hGK_nonneg :
        0 ≤ ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
            ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).snd‖ ^ 2 ∂P_prod :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdrop :
        coeff *
          (∫ ω, ‖finiteSumOp F (z₀ ω)‖ ^ 2 ∂P₀ -
            ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
                ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).snd‖ ^ 2 ∂P_prod) ≤
          coeff * ∫ ω, ‖finiteSumOp F (z₀ ω)‖ ^ 2 ∂P₀ := by
      nlinarith
    exact (htele K).trans hdrop
  · rw [integral_norm_sq_eq_zero_of_not_nontrivial hnt,
      integral_norm_sq_eq_zero_of_not_nontrivial hnt, mul_zero]

/-- Deterministic initial-point specialization of `Papers.arxiv_2412_14935.lemma_2` directly on
`marinaEpochMeasure μC n`. -/
theorem lemma_2_const
    {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {ℓ μ α γ : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / (ℓ * (1 + α / (n : ℝ))))
    (z₀ : H) (K : ℕ) :
    ∫ ξ : (ℕ × Fin n) → Ξ,
        ‖finiteSumOp F (marinaEpoch F C γ z₀ (Function.curry ξ) K).fst -
          (marinaEpoch F C γ z₀ (Function.curry ξ) K).snd‖ ^ 2
      ∂(marinaEpochMeasure μC n) ≤
      ((γ * ℓ * (1 + α / (n : ℝ))) / (1 - γ * ℓ * (1 + α / (n : ℝ)))) *
        ‖finiteSumOp F z₀‖ ^ 2 := by
  have h := lemma_2 (Ω₀ := Unit) (P₀ := Measure.dirac ()) hμ hF hstrong hC hC_meas hγ_pos hγ_lt
    (memLp_const z₀) K
  rw [integral_fun_snd (fun ξ ↦
      ‖finiteSumOp F (marinaEpoch F C γ z₀ (Function.curry ξ) K).fst -
        (marinaEpoch F C γ z₀ (Function.curry ξ) K).snd‖ ^ 2),
    probReal_univ, one_smul, integral_const, probReal_univ, one_smul] at h
  exact h

/-- **Sharpness counterexample for the stepsize threshold $\gamma < \frac{1}{\ell(1 + \alpha/n)}$
in `Papers.arxiv_2412_14935.lemma_2`**: on `EuclideanSpace ℝ (Fin 2)` with `n = 2` clients,
`F i = id` (`ℓ = 1`, `μ = 1`), and `Optimization.rademacherCompressor` under
`Optimization.fairCoinMeasure` (`α = 1`), all standing operator and compressor assumptions hold,
while at `K = 1` and nonzero initial iterate `z₀ ≠ 0`, the denominator
`1 - γ₀ * ℓ * (1 + α / n)` vanishes with `0 < LHS` at the boundary
`γ₀ = 1 / (ℓ * (1 + α / n))`, and the upper bound of `Papers.arxiv_2412_14935.lemma_2` fails for
every strict stepsize `γ > 1 / (ℓ * (1 + α / n))`. -/
theorem exists_counterexample_lemma_2_of_ge :
    ∃ (Ξ H : Type) (_ : MeasurableSpace Ξ) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (_ : CompleteSpace H) (n : ℕ) (F : Fin n → H → H) (C : Ξ → H → H)
      (μC : Measure Ξ) (_ : IsProbabilityMeasure μC) (ℓ μ α : ℝ) (z₀ : H),
      Nontrivial H ∧ 2 ≤ n ∧ 0 < μ ∧ 0 < ℓ ∧ 0 < α ∧ z₀ ≠ 0 ∧
        (∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ) ∧
        IsStronglyMonotoneOperator μ (finiteSumOp F) ∧
        IsUnbiasedCompressor C μC α ∧
        StronglyMeasurable (Function.uncurry C) ∧
        (let γ₀ := 1 / (ℓ * (1 + α / (n : ℝ)))
         1 - γ₀ * ℓ * (1 + α / (n : ℝ)) = 0 ∧
         0 < ∫ ξ : (ℕ × Fin n) → Ξ,
           ‖finiteSumOp F (marinaEpoch F C γ₀ z₀ (Function.curry ξ) 1).fst -
             (marinaEpoch F C γ₀ z₀ (Function.curry ξ) 1).snd‖ ^ 2
           ∂(marinaEpochMeasure μC n)) ∧
        ∀ γ : ℝ, 1 / (ℓ * (1 + α / (n : ℝ))) < γ →
          ¬ (∫ ξ : (ℕ × Fin n) → Ξ,
              ‖finiteSumOp F (marinaEpoch F C γ z₀ (Function.curry ξ) 1).fst -
                (marinaEpoch F C γ z₀ (Function.curry ξ) 1).snd‖ ^ 2
            ∂(marinaEpochMeasure μC n) ≤
            ((γ * ℓ * (1 + α / (n : ℝ))) / (1 - γ * ℓ * (1 + α / (n : ℝ)))) *
              ‖finiteSumOp F z₀‖ ^ 2) := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ u ↦ u
  let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hz₀_norm : ‖z₀‖ = 1 := by simp [z₀]
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    have hnorm0 : ‖z₀‖ = 0 := by rw [h0, norm_zero]
    linarith [hz₀_norm, hnorm0]
  have hF_eq : ∀ u : EuclideanSpace ℝ (Fin 2), finiteSumOp F u = u := by
    intro u
    rw [finiteSumOp_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_smul,
      ← two_smul ℝ u, smul_smul]
    norm_num
  have hF_coc : ∀ i : Fin 2, ∀ u v : EuclideanSpace ℝ (Fin 2),
      ‖F i u - F i v‖ ^ 2 ≤ 1 * ⟪F i u - F i v, u - v⟫_ℝ := by
    intro _ u v
    dsimp only [F]
    rw [one_mul, real_inner_self_eq_norm_sq]
  have hstrong : IsStronglyMonotoneOperator 1 (finiteSumOp F) := by
    rw [isStronglyMonotoneOperator_iff]
    intro u v
    simp_rw [hF_eq]
    rw [one_mul, real_inner_self_eq_norm_sq]
  have hC : IsUnbiasedCompressor (rademacherCompressor (H := EuclideanSpace ℝ (Fin 2)))
      fairCoinMeasure 1 :=
    isUnbiasedCompressor_rademacherCompressor
  have hC_meas :
      StronglyMeasurable
        (Function.uncurry (rademacherCompressor (H := EuclideanSpace ℝ (Fin 2)))) :=
    stronglyMeasurable_uncurry_rademacherCompressor
  have herr_exact : ∀ γ : ℝ, 0 < γ →
      ∫ ξ : (ℕ × Fin 2) → Bool,
          ‖finiteSumOp F (marinaEpoch F rademacherCompressor γ z₀ (Function.curry ξ) 1).fst -
            (marinaEpoch F rademacherCompressor γ z₀ (Function.curry ξ) 1).snd‖ ^ 2
        ∂(marinaEpochMeasure fairCoinMeasure 2) =
        (2⁻¹ : ℝ) * γ ^ 2 := by
    intro γ hγ_pos
    let P_pref := (Measure.dirac ()).prod
      ((marinaEpochMeasure fairCoinMeasure 2).map (epochPrefixProj 0 2))
    let P_workers : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure
    let v_det : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (-γ) • z₀
    have hmp_split := measurePreserving_epochStepSplit Unit (Measure.dirac ()) fairCoinMeasure 0 2
    have hv_mem : ∀ i : Fin 2, MemLp (fun _ : Unit × (Fin 0 × Fin 2 → Bool) ↦ v_det i) 2 P_pref :=
      fun i ↦ memLp_const (v_det i)
    have hΔ_mem := hC.memLp_prod_pi_avg_sub hC_meas hv_mem
    have hprod_eq :
        ∫ ξ : (ℕ × Fin 2) → Bool,
            ‖finiteSumOp F (marinaEpoch F rademacherCompressor γ z₀ (Function.curry ξ) 1).fst -
              (marinaEpoch F rademacherCompressor γ z₀ (Function.curry ξ) 1).snd‖ ^ 2
          ∂(marinaEpochMeasure fairCoinMeasure 2) =
          ∫ p : Unit × ((ℕ × Fin 2) → Bool),
            ‖finiteSumOp F (marinaEpoch F rademacherCompressor γ z₀ (Function.curry p.snd) 1).fst -
              (marinaEpoch F rademacherCompressor γ z₀ (Function.curry p.snd) 1).snd‖ ^ 2
          ∂((Measure.dirac ()).prod (marinaEpochMeasure fairCoinMeasure 2)) := by
      rw [integral_fun_snd (fun ξ ↦
          ‖finiteSumOp F (marinaEpoch F rademacherCompressor γ z₀ (Function.curry ξ) 1).fst -
            (marinaEpoch F rademacherCompressor γ z₀ (Function.curry ξ) 1).snd‖ ^ 2),
        probReal_univ, one_smul]
    have hsplit_eq :
        ∫ p : Unit × ((ℕ × Fin 2) → Bool),
            ‖finiteSumOp F (marinaEpoch F rademacherCompressor γ z₀ (Function.curry p.snd) 1).fst -
              (marinaEpoch F rademacherCompressor γ z₀ (Function.curry p.snd) 1).snd‖ ^ 2
          ∂((Measure.dirac ()).prod (marinaEpochMeasure fairCoinMeasure 2)) =
          ∫ r : (Unit × (Fin 0 × Fin 2 → Bool)) × (Fin 2 → Bool),
            ‖(((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2,
                (rademacherCompressor (r.snd i) (v_det i) - v_det i))‖ ^ 2
          ∂(P_pref.prod P_workers) := by
      rw [integral_norm_sq_comp_measurePreserving hmp_split hΔ_mem]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only
      obtain ⟨-, -, hdec⟩ :=
        epochStepSplit_decomp F rademacherCompressor γ (fun _ : Unit ↦ z₀) 0 p
      have herr0 : prefErr F rademacherCompressor γ (fun _ : Unit ↦ z₀) 0
          (epochStepSplit Unit 0 2 p).fst = 0 := by
        simp [prefErr, prefZ, prefG]
      have hv0 : ∀ i : Fin 2,
          prefV F rademacherCompressor γ (fun _ : Unit ↦ z₀) 0 i
            (epochStepSplit Unit 0 2 p).fst = v_det i := by
        intro i
        dsimp only [prefV, prefZNext, prefZ, prefG]
        rw [marinaEpochPrefix_zero, hF_eq]
        dsimp only [F, v_det]
        rw [neg_smul]
        abel
      rw [hdec, herr0, zero_sub, norm_neg]
      simp_rw [hv0]
    have hworkers_eq :
        ∫ r : (Unit × (Fin 0 × Fin 2 → Bool)) × (Fin 2 → Bool),
            ‖(((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2,
                (rademacherCompressor (r.snd i) (v_det i) - v_det i))‖ ^ 2
          ∂(P_pref.prod P_workers) =
          ∫ ξ : Fin 2 → Bool,
            ‖(((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2,
                (rademacherCompressor (ξ i) (v_det i) - v_det i))‖ ^ 2 ∂P_workers := by
      rw [integral_fun_snd (μ := P_pref) (ν := P_workers)
          (fun ξ : Fin 2 → Bool ↦
            ‖(((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2,
                (rademacherCompressor (ξ i) (v_det i) - v_det i))‖ ^ 2),
        probReal_univ, one_smul]
    rw [hprod_eq, hsplit_eq, hworkers_eq, hC.integral_pi_norm_avg_sub_sq_eq v_det]
    simp_rw [integral_norm_rademacherCompressor_sub_sq, v_det, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos hγ_pos, hz₀_norm, mul_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  refine ⟨Bool, EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, 2, F, rademacherCompressor, fairCoinMeasure,
    inferInstance, 1, 1, 1, z₀, inferInstance, le_rfl, one_pos, one_pos, one_pos, hz₀_ne, hF_coc,
    hstrong, hC, hC_meas, ?_, ?_⟩
  · dsimp only
    let γ₀ : ℝ := 1 / ((1 : ℝ) * (1 + 1 / ((2 : ℕ) : ℝ)))
    have hγ₀_pos : 0 < γ₀ := by norm_num [γ₀]
    refine ⟨by norm_num [γ₀], ?_⟩
    rw [herr_exact γ₀ hγ₀_pos]
    positivity
  · intro γ hγ hbound
    have hγ_pos : 0 < γ := by
      have hlo : (0 : ℝ) < 1 / (1 * (1 + 1 / ((2 : ℕ) : ℝ))) := by norm_num
      exact hlo.trans hγ
    rw [herr_exact γ hγ_pos, hF_eq, hz₀_norm] at hbound
    have hpos_lhs : 0 < (2⁻¹ : ℝ) * γ ^ 2 := by positivity
    have h1_sub_neg : 1 - γ * 1 * (1 + 1 / ((2 : ℕ) : ℝ)) < 0 := by
      have hγ_gt : (2 / 3 : ℝ) < γ := by linarith
      linarith
    have hrhs_neg :
        ((γ * 1 * (1 + 1 / ((2 : ℕ) : ℝ))) /
          (1 - γ * 1 * (1 + 1 / ((2 : ℕ) : ℝ)))) * 1 ^ 2 < 0 := by
      rw [one_pow, mul_one]
      exact div_neg_of_pos_of_neg (by positivity) h1_sub_neg
    linarith

end Lemma2Section

end Papers.arxiv_2412_14935
