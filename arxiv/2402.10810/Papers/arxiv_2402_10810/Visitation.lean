/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Boyi Liu, Zhuoran Yang, Zhaoran
   Wang, Mengdi Wang, "Double Duality: Variational Primal-Dual Policy Optimization for
   Constrained Reinforcement Learning", arXiv:2402.10810 (v1), https://arxiv.org/abs/2402.10810v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_10810/README.md.
-/

public import Papers.arxiv_2402_10810.MDP
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Kernel Embeddings, Constrained Convex MDPs, and Optimism

Kernel embeddings of state-action visitation measures (`def:visitation`, `eq:define-visit`),
mixed-policy convexity (`prop:convexity`), the Constrained Convex MDP problem (`eq:convex-prob`)
and regret/violation metrics (`eq:perf-metric`), reductions for Multi-objective MDPs and
Feasibility/Apprenticeship Learning (Examples 1–2), and the Optimism Lemma (`lem:value-difference`).

## Main declarations

* `Papers.arxiv_2402_10810.kernelEmbedding`, `Papers.arxiv_2402_10810.mixedKernelEmbedding`,
  `Papers.arxiv_2402_10810.visitationSet`: kernel embeddings and convex reachable set
  (`def:visitation`, `prop:convexity`).
* `Papers.arxiv_2402_10810.c2mdpRegret`, `Papers.arxiv_2402_10810.c2mdpViolation`:
  performance metrics (`eq:perf-metric`).
* `Papers.arxiv_2402_10810.multiObjectiveValueMap`,
  `Papers.arxiv_2402_10810.feasibilityObj`: Examples 1–2 (`main.tex:529-553`).
* `Papers.arxiv_2402_10810.inner_kernelEmbedding_eq_valueFun`,
  `Papers.arxiv_2402_10810.optimism_value_diff_le_zero`: linear-cost value identity and optimism
  (`lem:value-difference`, `main.tex:768-774`).

## Source correspondence

Read against `main.tex` (`arXiv:2402.10810v1`, Sections 2.2, 3.1,
4, and Appendix C):
* Section 2.2 (`def:visitation`, `eq:define-visit`, `eq:convex-prob`, `eq:perf-metric`,
  Examples 1–2): `kernelEmbedding`, `visitationSet`, `c2mdpRegret`, `c2mdpViolation`,
  `multiObjectiveValueMap`, `feasibilityObj`.
* Section 3.1 / Appendix C (`prop:convexity`): `nonempty_visitationSet`, `convex_visitationSet`,
  `convex_c2mdpFeasibleSet`.
* Section 4 (`lem:value-difference`, `main.tex:768-774`): `inner_kernelEmbedding_eq_valueFun`,
  `optimism_value_diff_le_zero`.

## Formalization Notes

None for the declarations in this file (see `README.md#formalization-notes`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory BigOperators InnerProductSpace

namespace Papers.arxiv_2402_10810

section KernelEmbeddingsAndC2MDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Kernel embedding `Ψ^π = (𝔼_{π, P}[ψ_h(s_h, a_h)])_{h < H}` (`def:visitation`,
`eq:define-visit`). -/
def kernelEmbedding {H d : ℕ} (P : EpisodicKernel S A H)
    (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (π : MarkovPolicy S A H)
    (sBar : S) : EuclideanSpace ℝ (Fin H × Fin d) :=
  blockVec (fun h ↦ ∫ p, ψ h p ∂stageVisitation P π sBar h)

/-- Kernel embedding `Ψ^m = 𝔼_q[Ψ^π]` of a mixed policy `m` (`prop:convexity`,
`main.tex:1565`). -/
def mixedKernelEmbedding {H d : ℕ} (P : EpisodicKernel S A H)
    (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (m : MixedPolicy S A H)
    (sBar : S) : EuclideanSpace ℝ (Fin H × Fin d) :=
  ∑ i, m.weights i • kernelEmbedding P ψ (m.policies i) sBar

theorem kernelEmbedding_def {H d : ℕ} (P : EpisodicKernel S A H)
    (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (π : MarkovPolicy S A H)
    (sBar : S) :
    kernelEmbedding P ψ π sBar =
      blockVec (fun h ↦ ∫ p, ψ h p ∂stageVisitation P π sBar h) := by
  unfold kernelEmbedding; rfl

theorem mixedKernelEmbedding_def {H d : ℕ} (P : EpisodicKernel S A H)
    (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (m : MixedPolicy S A H)
    (sBar : S) :
    mixedKernelEmbedding P ψ m sBar =
      ∑ i, m.weights i • kernelEmbedding P ψ (m.policies i) sBar := by
  unfold mixedKernelEmbedding; rfl

@[simp] theorem mixedKernelEmbedding_toMixed {H d : ℕ} (P : EpisodicKernel S A H)
    (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (π : MarkovPolicy S A H) (sBar : S) :
    mixedKernelEmbedding P ψ π.toMixed sBar = kernelEmbedding P ψ π sBar := by
  let e : Fin 1 ≃ Fin (π.toMixed.sizePred + 1) :=
    finCongr (by simp)
  rw [mixedKernelEmbedding, ← Fintype.sum_equiv e (fun _ ↦ kernelEmbedding P ψ π sBar) _
    (fun _ ↦ by simp), Fin.sum_univ_one]

@[simp] theorem mixedKernelEmbedding_mix {H d : ℕ} (P : EpisodicKernel S A H)
    (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (m₁ m₂ : MixedPolicy S A H) (sBar : S) :
    mixedKernelEmbedding P ψ (m₁.mix a ha₀ ha₁ m₂) sBar =
      a • mixedKernelEmbedding P ψ m₁ sBar + (1 - a) • mixedKernelEmbedding P ψ m₂ sBar := by
  let e : Fin (m₁.sizePred + 1 + (m₂.sizePred + 1)) ≃
      Fin ((m₁.mix a ha₀ ha₁ m₂).sizePred + 1) :=
    finCongr (by rw [MixedPolicy.mix_sizePred]; omega)
  let g : Fin (m₁.sizePred + 1 + (m₂.sizePred + 1)) → EuclideanSpace ℝ (Fin H × Fin d) :=
    fun k ↦ if hk : k.1 < m₁.sizePred + 1 then
      (a * m₁.weights ⟨k.1, hk⟩) • kernelEmbedding P ψ (m₁.policies ⟨k.1, hk⟩) sBar
    else
      ((1 - a) * m₂.weights ⟨k.1 - (m₁.sizePred + 1), by omega⟩) •
        kernelEmbedding P ψ (m₂.policies ⟨k.1 - (m₁.sizePred + 1), by omega⟩) sBar
  have hterm : ∀ k, g k = (m₁.mix a ha₀ ha₁ m₂).weights (e k) •
      kernelEmbedding P ψ ((m₁.mix a ha₀ ha₁ m₂).policies (e k)) sBar := fun k ↦ by
    rw [MixedPolicy.mix_weights_apply, MixedPolicy.mix_policies_apply]
    dsimp only [g, e]
    change (if hk : k.1 < m₁.sizePred + 1 then _ else _) =
      (if hk : (finCongr _ k).1 < m₁.sizePred + 1 then _ else _) • _
    by_cases hk : k.1 < m₁.sizePred + 1
    · simp [hk]
    · simp [hk]
  have hsum : mixedKernelEmbedding P ψ (m₁.mix a ha₀ ha₁ m₂) sBar = ∑ k, g k := by
    rw [mixedKernelEmbedding]
    exact (Fintype.sum_equiv e g _ hterm).symm
  rw [hsum, Fin.sum_univ_add]
  have hL : (∑ i : Fin (m₁.sizePred + 1), g (Fin.castAdd (m₂.sizePred + 1) i)) =
      a • mixedKernelEmbedding P ψ m₁ sBar := by
    rw [mixedKernelEmbedding, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]
    rw [dite_eq_left_of_eq_true (eq_true (by simp [i.isLt])), mul_smul]
    rfl
  have hR : (∑ j : Fin (m₂.sizePred + 1), g (Fin.natAdd (m₁.sizePred + 1) j)) =
      (1 - a) • mixedKernelEmbedding P ψ m₂ sBar := by
    rw [mixedKernelEmbedding, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]
    rw [dite_eq_right_of_eq_false (eq_false (by simp only [Fin.val_natAdd]; omega)), mul_smul]
    simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]
  rw [hL, hR]

@[simp] theorem mixedKernelEmbedding_uniformMix {H d T : ℕ} (hT : 0 < T)
    (P : EpisodicKernel S A H) (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d))
    (πs : Fin T → MarkovPolicy S A H) (sBar : S) :
    mixedKernelEmbedding P ψ (uniformMixPolicy hT πs) sBar =
      (T : ℝ)⁻¹ • ∑ t : Fin T, kernelEmbedding P ψ (πs t) sBar := by
  rw [mixedKernelEmbedding, Finset.smul_sum]
  let e : Fin ((uniformMixPolicy hT πs).sizePred + 1) ≃ Fin T :=
    finCongr (by rw [uniformMixPolicy_sizePred]; omega)
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  rw [uniformMixPolicy_weights, uniformMixPolicy_policies]
  rfl

/-- Bounded feature norm `‖ψ_h(s, a)‖ ≤ B` (`ass:bound-feature`(3), `main.tex:583`) implies
`‖Ψ^π‖ ≤ B * √H` for all Markov policies `π`. -/
theorem norm_kernelEmbedding_le {H d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (P : EpisodicKernel S A H) {ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)}
    (_hψ_sm : ∀ h, StronglyMeasurable (ψ h)) (hψ_bd : ∀ h p, ‖ψ h p‖ ≤ B)
    (π : MarkovPolicy S A H) (sBar : S) :
    ‖kernelEmbedding P ψ π sBar‖ ≤ B * Real.sqrt H := by
  refine norm_blockVec_le hB _ fun h ↦ ?_
  have : IsProbabilityMeasure (stageVisitation P π sBar h) := inferInstance
  have hnorm := norm_integral_le_of_norm_le_const (μ := stageVisitation P π sBar h)
    (ae_of_all _ fun p ↦ hψ_bd h p)
  simpa using hnorm

/-- Bounded feature norm implies `‖Ψ^m‖ ≤ B * √H` for all mixed policies `m`. -/
theorem norm_mixedKernelEmbedding_le {H d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (P : EpisodicKernel S A H) {ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)}
    (hψ_sm : ∀ h, StronglyMeasurable (ψ h)) (hψ_bd : ∀ h p, ‖ψ h p‖ ≤ B)
    (m : MixedPolicy S A H) (sBar : S) :
    ‖mixedKernelEmbedding P ψ m sBar‖ ≤ B * Real.sqrt H := by
  calc ‖mixedKernelEmbedding P ψ m sBar‖
      ≤ ∑ i, ‖m.weights i • kernelEmbedding P ψ (m.policies i) sBar‖ := norm_sum_le _ _
    _ = ∑ i, m.weights i * ‖kernelEmbedding P ψ (m.policies i) sBar‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (m.weights_nonneg i)]
    _ ≤ ∑ i, m.weights i * (B * Real.sqrt H) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (norm_kernelEmbedding_le hB P hψ_sm hψ_bd (m.policies i) sBar) (m.weights_nonneg i)
    _ = B * Real.sqrt H := by rw [← Finset.sum_mul, m.sum_weights, one_mul]

/-- The set `𝒱` of all kernel embeddings achievable by mixed policies (`main.tex:590, 598`). -/
def visitationSet {H d : ℕ} (P : EpisodicKernel S A H)
    (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (sBar : S) :
    Set (EuclideanSpace ℝ (Fin H × Fin d)) :=
  {v | ∃ m : MixedPolicy S A H, v = mixedKernelEmbedding P ψ m sBar}

@[simp] theorem mem_visitationSet_iff {H d : ℕ} (P : EpisodicKernel S A H)
    (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (sBar : S)
    (v : EuclideanSpace ℝ (Fin H × Fin d)) :
    v ∈ visitationSet P ψ sBar ↔
      ∃ m : MixedPolicy S A H, v = mixedKernelEmbedding P ψ m sBar := by
  unfold visitationSet; rfl

/-- Every Markov policy kernel embedding belongs to `visitationSet`. -/
theorem mem_visitationSet_of_markov {H d : ℕ} (P : EpisodicKernel S A H)
    (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (π : MarkovPolicy S A H) (sBar : S) :
    kernelEmbedding P ψ π sBar ∈ visitationSet P ψ sBar :=
  ⟨π.toMixed, (mixedKernelEmbedding_toMixed P ψ π sBar).symm⟩

/-- **Proposition `prop:convexity` (`main.tex:601`)**: `𝒱` is nonempty. -/
theorem nonempty_visitationSet {H d : ℕ} [Nonempty A] (P : EpisodicKernel S A H)
    (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (sBar : S) :
    (visitationSet P ψ sBar).Nonempty :=
  let a₀ : A := Classical.arbitrary A
  ⟨kernelEmbedding P ψ ⟨fun _ ↦ Kernel.const S (Measure.dirac a₀), fun _ ↦ inferInstance⟩ sBar,
    mem_visitationSet_of_markov P ψ _ sBar⟩

/-- **Proposition `prop:convexity` (`main.tex:601`)**: the reachable kernel-embedding set `𝒱`
is convex. -/
theorem convex_visitationSet {H d : ℕ} (P : EpisodicKernel S A H)
    (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (sBar : S) :
    Convex ℝ (visitationSet P ψ sBar) := by
  rintro x ⟨m₁, rfl⟩ y ⟨m₂, rfl⟩ a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  refine ⟨m₁.mix a ha ha1 m₂, ?_⟩
  rw [mixedKernelEmbedding_mix, show 1 - a = b by linarith]

/-- **Proposition `prop:convexity` (`main.tex:601`)**: the feasible embedding set
`{x ∈ 𝒱 | g x ≤ 0}` is convex whenever `g` is convex on `𝒱`. -/
theorem convex_c2mdpFeasibleSet {H d : ℕ} (P : EpisodicKernel S A H)
    (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (sBar : S)
    {g : EuclideanSpace ℝ (Fin H × Fin d) → ℝ}
    (hg : ConvexOn ℝ (visitationSet P ψ sBar) g) :
    Convex ℝ {x ∈ visitationSet P ψ sBar | g x ≤ 0} := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_visitationSet P ψ sBar hx.1 hy.1 ha hb hab, ?_⟩
  have hgconv := hg.2 hx.1 hy.1 ha hb hab
  simp only [smul_eq_mul] at hgconv
  nlinarith [hx.2, hy.2]

/-- Inner product `⟪θ, Ψ^π⟫` equals the initial-state value `V_0^{π,P}(s̄)` under linear stage cost
`c_h(s, a) = ⟪θ_h, ψ_h(s, a)⟫` (`main.tex:682`). -/
theorem inner_kernelEmbedding_eq_valueFun {H d : ℕ} (P : EpisodicKernel S A H)
    {ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} (hψ_sm : ∀ h, StronglyMeasurable (ψ h))
    {B : ℝ} (hψ_bd : ∀ h p, ‖ψ h p‖ ≤ B)
    (θ : EuclideanSpace ℝ (Fin H × Fin d)) (π : MarkovPolicy S A H) (sBar : S) :
    ⟪θ, kernelEmbedding P ψ π sBar⟫_ℝ =
      valueFun P π (fun h p ↦ ⟪blockSlice θ h, ψ h p⟫_ℝ) 0 sBar := by
  have hc_sm : ∀ h, StronglyMeasurable (fun p ↦ ⟪blockSlice θ h, ψ h p⟫_ℝ) := fun h ↦
    (continuous_inner.comp
      (continuous_const.prodMk continuous_id')).comp_stronglyMeasurable (hψ_sm h)
  have hbd : ∀ h p, |⟪blockSlice θ h, ψ h p⟫_ℝ| ≤ ‖θ‖ * max B 0 := fun h p ↦ by
    have h1 : |⟪blockSlice θ h, ψ h p⟫_ℝ| ≤ ‖blockSlice θ h‖ * ‖ψ h p‖ := abs_real_inner_le_norm _ _
    have h2 : ‖blockSlice θ h‖ ≤ ‖θ‖ := by
      have hsq : ‖blockSlice θ h‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp only [blockSlice_apply]
        exact Finset.single_le_sum (f := fun h' : Fin H ↦ ∑ j : Fin d, ‖θ (h', j)‖ ^ 2)
          (fun h' _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖θ (h', j)‖) (Finset.mem_univ h)
      nlinarith [norm_nonneg (blockSlice θ h), norm_nonneg θ, sq_nonneg (‖blockSlice θ h‖ - ‖θ‖)]
    exact h1.trans
      (mul_le_mul h2 ((hψ_bd h p).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _))
  rw [valueFun_zero_eq_sum_integral P π hc_sm hbd sBar, inner_blockVec_eq_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [kernelEmbedding, blockSlice_blockVec]
  have : IsProbabilityMeasure (stageVisitation P π sBar h) := inferInstance
  have hint : Integrable (ψ h) (stageVisitation P π sBar h) :=
    Integrable.of_bound (hψ_sm h).aestronglyMeasurable (max B 0)
      (ae_of_all _ fun p ↦ (hψ_bd h p).trans (le_max_left _ _))
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (blockSlice θ h)
  simpa [L, innerSL_apply_apply] using (L.integral_comp_comm hint).symm

/-- **Optimism Lemma (`lem:value-difference`, `main.tex:768-774`)**: if `P* ∈ C_t` for every `t`
and `(π_t, P_t)` minimizes `V_0^{π,P}(s̄)` with cost `c_h^t(s,a) = ⟪θ_h^t, ψ_h(s,a)⟫` over all
Markov policies `π` and `P ∈ C_t`, then `∑_t ⟪θ^t, Ψ^t - Ψ^*⟫ ≤ 0`. -/
theorem optimism_value_diff_le_zero {H d T : ℕ}
    (PStar : EpisodicKernel S A H) {ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)}
    (hψ_sm : ∀ h, StronglyMeasurable (ψ h)) {B : ℝ} (hψ_bd : ∀ h p, ‖ψ h p‖ ≤ B)
    (sBar : S) (C : Fin T → Set (EpisodicKernel S A H))
    (PAlg : Fin T → EpisodicKernel S A H) (πAlg : Fin T → MarkovPolicy S A H)
    (θ : Fin T → EuclideanSpace ℝ (Fin H × Fin d)) (πStar : MarkovPolicy S A H)
    (hmem : ∀ t, PStar ∈ C t)
    (hopt : ∀ t (π : MarkovPolicy S A H) (P : EpisodicKernel S A H), P ∈ C t →
      valueFun (PAlg t) (πAlg t) (fun h p ↦ ⟪blockSlice (θ t) h, ψ h p⟫_ℝ) 0 sBar ≤
      valueFun P π (fun h p ↦ ⟪blockSlice (θ t) h, ψ h p⟫_ℝ) 0 sBar) :
    ∑ t : Fin T,
      ⟪θ t, kernelEmbedding (PAlg t) ψ (πAlg t) sBar -
        kernelEmbedding PStar ψ πStar sBar⟫_ℝ ≤ 0 := by
  refine Finset.sum_nonpos fun t _ ↦ ?_
  rw [inner_sub_right, inner_kernelEmbedding_eq_valueFun (PAlg t) hψ_sm hψ_bd,
    inner_kernelEmbedding_eq_valueFun PStar hψ_sm hψ_bd]
  exact sub_nonpos.2 (hopt t πStar PStar (hmem t))

/-- C²MDP cumulative regret `T * (f(Ψ^{π̂}) - f(Ψ^*))` (`eq:perf-metric`, `main.tex:505`). -/
def c2mdpRegret {H d : ℕ} (T : ℕ) (f : EuclideanSpace ℝ (Fin H × Fin d) → ℝ)
    (psiHat psiStar : EuclideanSpace ℝ (Fin H × Fin d)) : ℝ :=
  (T : ℝ) * (f psiHat - f psiStar)

/-- C²MDP cumulative constraint violation `T * g(Ψ^{π̂})` (`eq:perf-metric`, `main.tex:507`). -/
def c2mdpViolation {H d : ℕ} (T : ℕ) (g : EuclideanSpace ℝ (Fin H × Fin d) → ℝ)
    (psiHat : EuclideanSpace ℝ (Fin H × Fin d)) : ℝ :=
  (T : ℝ) * g psiHat

theorem c2mdpRegret_def {H d : ℕ} (T : ℕ)
    (f : EuclideanSpace ℝ (Fin H × Fin d) → ℝ)
    (psiHat psiStar : EuclideanSpace ℝ (Fin H × Fin d)) :
    c2mdpRegret T f psiHat psiStar = (T : ℝ) * (f psiHat - f psiStar) := by
  unfold c2mdpRegret; rfl

theorem c2mdpViolation_def {H d : ℕ} (T : ℕ)
    (g : EuclideanSpace ℝ (Fin H × Fin d) → ℝ) (psiHat : EuclideanSpace ℝ (Fin H × Fin d)) :
    c2mdpViolation T g psiHat = (T : ℝ) * g psiHat := by
  unfold c2mdpViolation; rfl

/-- Multi-objective MDP (`Example 1`, `main.tex:529-546`): linear map `Ψ ↦ (∑_h ⟪θ_h^i, Ψ_h⟫)_{i<I}`
mapping a kernel embedding to the `I`-vector of expected cumulative costs. -/
def multiObjectiveValueMap {H d I : ℕ}
    (θ : Fin I → Fin H → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin H × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin I) where
  toFun Ψ := WithLp.toLp 2 (fun i ↦ ∑ h : Fin H, ⟪θ i h, blockSlice Ψ h⟫_ℝ)
  map_add' x y := by
    ext i
    change (∑ h : Fin H, ⟪θ i h, blockSlice (x + y) h⟫_ℝ) =
      (∑ h : Fin H, ⟪θ i h, blockSlice x h⟫_ℝ) + ∑ h : Fin H, ⟪θ i h, blockSlice y h⟫_ℝ
    simp only [blockSlice_add, inner_add_right, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    change (∑ h : Fin H, ⟪θ i h, blockSlice (c • x) h⟫_ℝ) =
      c * ∑ h : Fin H, ⟪θ i h, blockSlice x h⟫_ℝ
    simp only [blockSlice_smul, real_inner_smul_right, Finset.mul_sum]

@[simp] theorem multiObjectiveValueMap_apply {H d I : ℕ}
    (θ : Fin I → Fin H → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin H × Fin d)) (i : Fin I) :
    multiObjectiveValueMap θ Ψ i = ∑ h : Fin H, ⟪θ i h, blockSlice Ψ h⟫_ℝ := by
  unfold multiObjectiveValueMap; rfl

/-- Operator norm bound on `multiObjectiveValueMap` when `‖θ i h‖ ≤ Rθ`. -/
theorem norm_multiObjectiveValueMap_le {H d I : ℕ}
    (θ : Fin I → Fin H → EuclideanSpace ℝ (Fin d)) {Rθ : ℝ} (hRθ : 0 ≤ Rθ)
    (hθ : ∀ i h, ‖θ i h‖ ≤ Rθ) (Ψ : EuclideanSpace ℝ (Fin H × Fin d)) :
    ‖multiObjectiveValueMap θ Ψ‖ ≤ Rθ * Real.sqrt ((H * I : ℕ) : ℝ) * ‖Ψ‖ := by
  have hcoord : ∀ i : Fin I, (∑ h : Fin H, ⟪θ i h, blockSlice Ψ h⟫_ℝ) ^ 2 ≤
      (H : ℝ) * Rθ ^ 2 * ‖Ψ‖ ^ 2 := fun i ↦ by
    have hcs1 : (∑ h : Fin H, ⟪θ i h, blockSlice Ψ h⟫_ℝ) ^ 2 ≤
        (H : ℝ) * ∑ h : Fin H, (⟪θ i h, blockSlice Ψ h⟫_ℝ) ^ 2 := by
      simpa [Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun h : Fin H ↦ ⟪θ i h, blockSlice Ψ h⟫_ℝ)
    have h2 : ∑ h : Fin H, (⟪θ i h, blockSlice Ψ h⟫_ℝ) ^ 2 ≤
        Rθ ^ 2 * ‖Ψ‖ ^ 2 := by
      have hsq : ‖Ψ‖ ^ 2 = ∑ h : Fin H, ‖blockSlice Ψ h‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        simp only [blockSlice_apply]
      rw [hsq, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      have hinner : |⟪θ i h, blockSlice Ψ h⟫_ℝ| ≤ Rθ * ‖blockSlice Ψ h‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hθ i h) (norm_nonneg _))
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hinner 2
    exact hcs1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg H))
  have hsq : ‖multiObjectiveValueMap θ Ψ‖ ^ 2 ≤
      (Rθ * Real.sqrt ((H * I : ℕ) : ℝ) * ‖Ψ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin I, ‖multiObjectiveValueMap θ Ψ i‖ ^ 2
        ≤ ∑ _i : Fin I, ((H : ℝ) * Rθ ^ 2 * ‖Ψ‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ by
          simpa [multiObjectiveValueMap_apply, Real.norm_eq_abs, sq_abs] using hcoord i
      _ = (I : ℝ) * ((H : ℝ) * Rθ ^ 2 * ‖Ψ‖ ^ 2) := by simp
      _ = (Rθ * Real.sqrt ((H * I : ℕ) : ℝ) * ‖Ψ‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul]; ring
  nlinarith [norm_nonneg (multiObjectiveValueMap θ Ψ),
    mul_nonneg (mul_nonneg hRθ (Real.sqrt_nonneg ((H * I : ℕ) : ℝ))) (norm_nonneg Ψ),
    sq_nonneg (‖multiObjectiveValueMap θ Ψ‖ - Rθ * Real.sqrt ((H * I : ℕ) : ℝ) * ‖Ψ‖)]

/-- Feasibility/Apprenticeship learning objective `dist(Ψ, W)` (`Example 2`, `main.tex:547-553`). -/
def feasibilityObj {E : Type*} [NormedAddCommGroup E] (W : Set E) (x : E) : ℝ :=
  Metric.infDist x W

theorem feasibilityObj_def {E : Type*} [NormedAddCommGroup E] (W : Set E) (x : E) :
    feasibilityObj W x = Metric.infDist x W := by
  unfold feasibilityObj; rfl

/-- `feasibilityObj W` is convex when `W` is nonempty and convex. -/
theorem convexOn_feasibilityObj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hne : W.Nonempty) (hW : Convex ℝ W) :
    ConvexOn ℝ Set.univ (feasibilityObj W) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [feasibilityObj, Metric.infDist_eq_iInf, smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hbbd : ∀ z, BddBelow (Set.range fun w : W ↦ dist z w.1) := fun z ↦
    ⟨0, Set.forall_mem_range.2 fun _ ↦ dist_nonneg⟩
  have hrne : (Set.range fun w : W ↦ dist x w.1).Nonempty :=
    ⟨dist x hne.some, ⟨hne.some, hne.some_mem⟩, rfl⟩
  have hrney : (Set.range fun w : W ↦ dist y w.1).Nonempty :=
    ⟨dist y hne.some, ⟨hne.some, hne.some_mem⟩, rfl⟩
  obtain ⟨_, ⟨⟨wx, hwx⟩, rfl⟩, hdx⟩ := (csInf_lt_iff (hbbd x) hrne).1
    (lt_add_of_pos_right (sInf (Set.range fun w : W ↦ dist x w.1)) (half_pos hε))
  obtain ⟨_, ⟨⟨wy, hwy⟩, rfl⟩, hdy⟩ := (csInf_lt_iff (hbbd y) hrney).1
    (lt_add_of_pos_right (sInf (Set.range fun w : W ↦ dist y w.1)) (half_pos hε))
  have hw_mem : a • wx + b • wy ∈ W := hW hwx hwy ha hb hab
  have hle : (⨅ w : W, dist (a • x + b • y) w.1) ≤ dist (a • x + b • y) (a • wx + b • wy) :=
    ciInf_le (hbbd _) ⟨a • wx + b • wy, hw_mem⟩
  have hdist : dist (a • x + b • y) (a • wx + b • wy) ≤ a * dist x wx + b * dist y wy := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show (a • x + b • y) - (a • wx + b • wy) = a • (x - wx) + b • (y - wy) by module]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg ha]
    · rw [norm_smul, Real.norm_of_nonneg hb]
  calc (⨅ w : W, dist (a • x + b • y) w.1)
      ≤ a * dist x wx + b * dist y wy := hle.trans hdist
    _ ≤ a * ((⨅ w : W, dist x w.1) + ε / 2) + b * ((⨅ w : W, dist y w.1) + ε / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hdx.le ha)
          (mul_le_mul_of_nonneg_left hdy.le hb)
    _ = a * (⨅ w : W, dist x w.1) + b * (⨅ w : W, dist y w.1) + ε / 2 := by
        linear_combination (ε / 2) * hab
    _ ≤ a * (⨅ w : W, dist x w.1) + b * (⨅ w : W, dist y w.1) + ε := by linarith

/-- `feasibilityObj W` is globally `1`-Lipschitz. -/
theorem lipschitzWith_feasibilityObj {E : Type*} [NormedAddCommGroup E] (W : Set E) :
    LipschitzWith 1 (feasibilityObj W) :=
  Metric.lipschitz_infDist_pt W

end KernelEmbeddingsAndC2MDP

end Papers.arxiv_2402_10810
