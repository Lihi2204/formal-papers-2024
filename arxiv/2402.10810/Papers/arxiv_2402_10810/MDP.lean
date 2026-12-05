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

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Episodic Markov Decision Processes and Value Difference

General measurable-space episodic finite-horizon Markov decision processes, Markov and mixed
policies, Bellman value recursion, visitation linearity, and the Value Difference Lemmas.

## Main declarations

* `Papers.arxiv_2402_10810.EpisodicKernel`: stage-indexed Markov transition kernels on measurable
  state and action spaces.
* `Papers.arxiv_2402_10810.MarkovPolicy`, `Papers.arxiv_2402_10810.MixedPolicy`,
  `Papers.arxiv_2402_10810.uniformMixPolicy`: non-stationary Markov policies and finitely
  supported mixed policies.
* `Papers.arxiv_2402_10810.stageStateMeasure`, `Papers.arxiv_2402_10810.stageVisitation`,
  `Papers.arxiv_2402_10810.valueFun`, `Papers.arxiv_2402_10810.qFun`: Bellman recursion and
  state-action visitation distributions.
* `Papers.arxiv_2402_10810.valueFun_sub_eq_of_same_policy`,
  `Papers.arxiv_2402_10810.valueFun_sub_eq_of_same_cost`: Value Difference Lemmas
  (`lem:value-difference` corrected, `lem:value-diff-same-r`).

## Source correspondence

Read against `main.tex` (`arXiv:2402.10810v1`, Sections 2.1, 4,
and Appendix E):
* Section 2.1 (`eq:v`): `stageStateMeasure`, `stageVisitation`, `valueFun`, `qFun`.
* Section 4 (`lem:value-diff-same-r`) and Appendix E (`lem:value-difference` corrected):
  `valueFun_sub_eq_of_same_policy`, `valueFun_sub_eq_of_same_cost`.

## Formalization Notes

* `lem:value-difference` (Appendix E, `main.tex:1717-1719`): the first expectation on the RHS was
  written under `P^1` instead of `P^2`; the repaired statement uses `P^2` in both expectations
  (see `README.md#formalization-notes`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory BigOperators InnerProductSpace

namespace Papers.arxiv_2402_10810

section BlockVectors

/-- Concatenates `H` vectors in `ℝ^d` into a single block vector in
`EuclideanSpace ℝ (Fin H × Fin d)`. -/
def blockVec {H d : ℕ} (x : Fin H → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin H × Fin d) :=
  WithLp.toLp 2 (fun p : Fin H × Fin d ↦ x p.1 p.2)

/-- Extracts the `h`-th `ℝ^d` block from a concatenated vector in
`EuclideanSpace ℝ (Fin H × Fin d)`. -/
def blockSlice {H d : ℕ} (v : EuclideanSpace ℝ (Fin H × Fin d)) (h : Fin H) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ v (h, j))

@[simp] theorem blockVec_apply {H d : ℕ} (x : Fin H → EuclideanSpace ℝ (Fin d))
    (p : Fin H × Fin d) : blockVec x p = x p.1 p.2 := by
  unfold blockVec; rfl

@[simp] theorem blockSlice_apply {H d : ℕ} (v : EuclideanSpace ℝ (Fin H × Fin d))
    (h : Fin H) (j : Fin d) : blockSlice v h j = v (h, j) := by
  unfold blockSlice; rfl

@[simp] theorem blockSlice_blockVec {H d : ℕ} (x : Fin H → EuclideanSpace ℝ (Fin d))
    (h : Fin H) : blockSlice (blockVec x) h = x h := by
  ext j; simp

@[simp] theorem blockVec_blockSlice {H d : ℕ} (v : EuclideanSpace ℝ (Fin H × Fin d)) :
    blockVec (blockSlice v) = v := by
  ext ⟨h, j⟩; simp

@[simp] theorem blockVec_add {H d : ℕ} (x y : Fin H → EuclideanSpace ℝ (Fin d)) :
    blockVec (fun h ↦ x h + y h) = blockVec x + blockVec y := by
  ext ⟨h, j⟩; simp

@[simp] theorem blockVec_smul {H d : ℕ} (c : ℝ) (x : Fin H → EuclideanSpace ℝ (Fin d)) :
    blockVec (fun h ↦ c • x h) = c • blockVec x := by
  ext ⟨h, j⟩; simp

@[simp] theorem blockSlice_add {H d : ℕ} (u v : EuclideanSpace ℝ (Fin H × Fin d)) (h : Fin H) :
    blockSlice (u + v) h = blockSlice u h + blockSlice v h := by
  ext j; simp

@[simp] theorem blockSlice_smul {H d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin H × Fin d))
    (h : Fin H) : blockSlice (c • v) h = c • blockSlice v h := by
  ext j; simp

/-- Inner product of two block-concatenated vectors decomposes as the sum of stagewise inner
products. -/
theorem inner_blockVec_eq_sum {H d : ℕ} (u v : EuclideanSpace ℝ (Fin H × Fin d)) :
    ⟪u, v⟫_ℝ = ∑ h : Fin H, ⟪blockSlice u h, blockSlice v h⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, blockSlice_apply, mul_comm]
  rw [← Fintype.sum_prod_type']

/-- Norm bound for a block vector whose blocks each have norm at most `B`. -/
theorem norm_blockVec_le {H d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (x : Fin H → EuclideanSpace ℝ (Fin d)) (hx : ∀ h : Fin H, ‖x h‖ ≤ B) :
    ‖blockVec x‖ ≤ B * Real.sqrt H := by
  have hsq : ‖blockVec x‖ ^ 2 ≤ (B * Real.sqrt H) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have h1 : ∀ h : Fin H, (∑ j : Fin d, ‖blockVec x (h, j)‖ ^ 2) ≤ B ^ 2 := fun h ↦ by
      have hxh : ‖x h‖ ^ 2 = ∑ j : Fin d, ‖x h j‖ ^ 2 := EuclideanSpace.norm_sq_eq (x h)
      simpa only [blockVec_apply, ← hxh] using
        sq_le_sq' (by linarith [norm_nonneg (x h), hB]) (hx h)
    calc ∑ h : Fin H, ∑ j : Fin d, ‖blockVec x (h, j)‖ ^ 2
        ≤ ∑ _h : Fin H, B ^ 2 := Finset.sum_le_sum fun h _ ↦ h1 h
      _ = (H : ℝ) * B ^ 2 := by simp
      _ = (B * Real.sqrt H) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg H)]; ring
  nlinarith [norm_nonneg (blockVec x), mul_nonneg hB (Real.sqrt_nonneg H),
    sq_nonneg (‖blockVec x‖ - B * Real.sqrt H)]

end BlockVectors

section EpisodicMDP

/-- Stage-indexed transition kernels `{P_h : S × A → Δ(S)}_{h < H}` for an episodic MDP. -/
structure EpisodicKernel (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] (H : ℕ) where
  /-- Transition kernel at stage `h : Fin H`. -/
  kernel : Fin H → Kernel (S × A) S
  /-- Each stage kernel is Markov. -/
  isMarkov : ∀ h : Fin H, IsMarkovKernel (kernel h)

attribute [instance] EpisodicKernel.isMarkov

/-- A non-stationary Markov policy `{π_h : S → Δ(A)}_{h < H}` for an episodic MDP. -/
structure MarkovPolicy (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] (H : ℕ) where
  /-- Action distribution kernel at stage `h : Fin H`. -/
  policy : Fin H → Kernel S A
  /-- Each stage action kernel is Markov. -/
  isMarkov : ∀ h : Fin H, IsMarkovKernel (policy h)

attribute [instance] MarkovPolicy.isMarkov

/-- A finitely supported mixed policy (`Altman 1999`, `prop:convexity`) choosing a Markov policy
`policies i` with probability `weights i` at the start of the episode. -/
structure MixedPolicy (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] (H : ℕ) where
  /-- One less than the support size. -/
  sizePred : ℕ
  /-- Nonnegative mixture weights summing to `1`. -/
  weights : Fin (sizePred + 1) → ℝ
  /-- Component Markov policies. -/
  policies : Fin (sizePred + 1) → MarkovPolicy S A H
  /-- Nonnegativity of mixture weights. -/
  weights_nonneg : ∀ i, 0 ≤ weights i
  /-- Normalization of mixture weights. -/
  sum_weights : ∑ i, weights i = 1

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Embeds a Markov policy as a degenerate mixed policy. -/
def MarkovPolicy.toMixed {H : ℕ} (π : MarkovPolicy S A H) : MixedPolicy S A H where
  sizePred := 0
  weights := fun _ ↦ 1
  policies := fun _ ↦ π
  weights_nonneg _ := zero_le_one
  sum_weights := by simp

@[simp] theorem MarkovPolicy.toMixed_sizePred {H : ℕ} (π : MarkovPolicy S A H) :
    π.toMixed.sizePred = 0 := by
  unfold MarkovPolicy.toMixed; rfl

@[simp] theorem MarkovPolicy.toMixed_weights {H : ℕ} (π : MarkovPolicy S A H)
    (i : Fin (π.toMixed.sizePred + 1)) : π.toMixed.weights i = 1 := by
  unfold MarkovPolicy.toMixed; rfl

@[simp] theorem MarkovPolicy.toMixed_policies {H : ℕ} (π : MarkovPolicy S A H)
    (i : Fin (π.toMixed.sizePred + 1)) : π.toMixed.policies i = π := by
  unfold MarkovPolicy.toMixed; rfl

/-- Forms the convex combination `a • m₁ + (1 - a) • m₂` of two mixed policies. -/
def MixedPolicy.mix {H : ℕ} (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (m₁ m₂ : MixedPolicy S A H) : MixedPolicy S A H where
  sizePred := m₁.sizePred + m₂.sizePred + 1
  weights := fun k ↦
    if hk : k.1 < m₁.sizePred + 1 then a * m₁.weights ⟨k.1, hk⟩
    else (1 - a) * m₂.weights ⟨k.1 - (m₁.sizePred + 1), by omega⟩
  policies := fun k ↦
    if hk : k.1 < m₁.sizePred + 1 then m₁.policies ⟨k.1, hk⟩
    else m₂.policies ⟨k.1 - (m₁.sizePred + 1), by omega⟩
  weights_nonneg k := by
    split_ifs
    · exact mul_nonneg ha₀ (m₁.weights_nonneg _)
    · exact mul_nonneg (sub_nonneg.2 ha₁) (m₂.weights_nonneg _)
  sum_weights := by
    let e : Fin (m₁.sizePred + 1 + (m₂.sizePred + 1)) ≃
        Fin (m₁.sizePred + m₂.sizePred + 1 + 1) := finCongr (by omega)
    let f : Fin (m₁.sizePred + 1 + (m₂.sizePred + 1)) → ℝ := fun k ↦
      if hk : k.1 < m₁.sizePred + 1 then a * m₁.weights ⟨k.1, hk⟩
      else (1 - a) * m₂.weights ⟨k.1 - (m₁.sizePred + 1), by omega⟩
    rw [← Fintype.sum_equiv e f _ fun k ↦ by rfl, Fin.sum_univ_add]
    have hL : (∑ i : Fin (m₁.sizePred + 1), f (Fin.castAdd (m₂.sizePred + 1) i)) =
        a * ∑ i, m₁.weights i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true (by simp [i.isLt]))]
      rfl
    have hR : (∑ j : Fin (m₂.sizePred + 1), f (Fin.natAdd (m₁.sizePred + 1) j)) =
        (1 - a) * ∑ j, m₂.weights j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f]
      rw [dite_eq_right_of_eq_false (eq_false (by simp only [Fin.val_natAdd]; omega))]
      simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]
    rw [hL, hR, m₁.sum_weights, m₂.sum_weights]
    ring

@[simp] theorem MixedPolicy.mix_sizePred {H : ℕ} (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (m₁ m₂ : MixedPolicy S A H) :
    (m₁.mix a ha₀ ha₁ m₂).sizePred = m₁.sizePred + m₂.sizePred + 1 := by
  unfold MixedPolicy.mix; rfl

theorem MixedPolicy.mix_weights_apply {H : ℕ} (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (m₁ m₂ : MixedPolicy S A H) (k : Fin ((m₁.mix a ha₀ ha₁ m₂).sizePred + 1)) :
    (m₁.mix a ha₀ ha₁ m₂).weights k =
      if hk : k.1 < m₁.sizePred + 1 then a * m₁.weights ⟨k.1, hk⟩
      else (1 - a) * m₂.weights ⟨k.1 - (m₁.sizePred + 1), by
        have hlt := Nat.lt_of_lt_of_eq k.isLt
          (congrArg (· + 1) (MixedPolicy.mix_sizePred a ha₀ ha₁ m₁ m₂))
        omega⟩ := by
  unfold MixedPolicy.mix; rfl

theorem MixedPolicy.mix_policies_apply {H : ℕ} (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (m₁ m₂ : MixedPolicy S A H) (k : Fin ((m₁.mix a ha₀ ha₁ m₂).sizePred + 1)) :
    (m₁.mix a ha₀ ha₁ m₂).policies k =
      if hk : k.1 < m₁.sizePred + 1 then m₁.policies ⟨k.1, hk⟩
      else m₂.policies ⟨k.1 - (m₁.sizePred + 1), by
        have hlt := Nat.lt_of_lt_of_eq k.isLt
          (congrArg (· + 1) (MixedPolicy.mix_sizePred a ha₀ ha₁ m₁ m₂))
        omega⟩ := by
  unfold MixedPolicy.mix; rfl

/-- The uniform mixed policy `1/T ∑_{t=1}^T π_t` (`eq:perf-metric`, `main.tex:509`). -/
def uniformMixPolicy {H T : ℕ} (hT : 0 < T) (πs : Fin T → MarkovPolicy S A H) :
    MixedPolicy S A H where
  sizePred := T - 1
  weights := fun _ ↦ (T : ℝ)⁻¹
  policies := fun i ↦ πs (Fin.cast (by omega) i)
  weights_nonneg _ := inv_nonneg.2 (Nat.cast_nonneg T)
  sum_weights := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
    have hcard : ((T - 1 + 1 : ℕ) : ℝ) = T := by exact_mod_cast (by omega : T - 1 + 1 = T)
    rw [hcard, mul_inv_cancel₀ hT0]

@[simp] theorem uniformMixPolicy_sizePred {H T : ℕ} (hT : 0 < T)
    (πs : Fin T → MarkovPolicy S A H) : (uniformMixPolicy hT πs).sizePred = T - 1 := by
  unfold uniformMixPolicy; rfl

@[simp] theorem uniformMixPolicy_weights {H T : ℕ} (hT : 0 < T)
    (πs : Fin T → MarkovPolicy S A H) (i : Fin ((uniformMixPolicy hT πs).sizePred + 1)) :
    (uniformMixPolicy hT πs).weights i = (T : ℝ)⁻¹ := by
  unfold uniformMixPolicy; rfl

@[simp] theorem uniformMixPolicy_policies {H T : ℕ} (hT : 0 < T)
    (πs : Fin T → MarkovPolicy S A H) (i : Fin ((uniformMixPolicy hT πs).sizePred + 1)) :
    (uniformMixPolicy hT πs).policies i = πs ⟨i.1, by
      have hlt := Nat.lt_of_lt_of_eq i.isLt
        (congrArg (· + 1) (uniformMixPolicy_sizePred hT πs))
      omega⟩ := by
  unfold uniformMixPolicy; rfl

/-- State occupancy measure at stage `h : ℕ` induced by transition `P`, policy `π`, and initial
state `sBar`. -/
def stageStateMeasure {H : ℕ} (P : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    (sBar : S) : ℕ → Measure S
  | 0 => Measure.dirac sBar
  | h + 1 =>
    if hh : h < H then
      (P.kernel ⟨h, hh⟩) ∘ₘ (stageStateMeasure P π sBar h ⊗ₘ π.policy ⟨h, hh⟩)
    else 0

@[simp] theorem stageStateMeasure_zero {H : ℕ} (P : EpisodicKernel S A H)
    (π : MarkovPolicy S A H) (sBar : S) :
    stageStateMeasure P π sBar 0 = Measure.dirac sBar := by
  unfold stageStateMeasure; rfl

theorem stageStateMeasure_succ_of_lt {H : ℕ} (P : EpisodicKernel S A H)
    (π : MarkovPolicy S A H) (sBar : S) {h : ℕ} (hh : h < H) :
    stageStateMeasure P π sBar (h + 1) =
      (P.kernel ⟨h, hh⟩) ∘ₘ (stageStateMeasure P π sBar h ⊗ₘ π.policy ⟨h, hh⟩) := by
  simp [stageStateMeasure, hh]

/-- State-action visitation measure `d_{π,h,P}` at stage `h : Fin H`. -/
def stageVisitation {H : ℕ} (P : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    (sBar : S) (h : Fin H) : Measure (S × A) :=
  stageStateMeasure P π sBar h.1 ⊗ₘ π.policy h

theorem stageVisitation_def {H : ℕ} (P : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    (sBar : S) (h : Fin H) :
    stageVisitation P π sBar h = stageStateMeasure P π sBar h.1 ⊗ₘ π.policy h := by
  unfold stageVisitation; rfl

theorem isProbabilityMeasure_stageStateMeasure {H : ℕ} (P : EpisodicKernel S A H)
    (π : MarkovPolicy S A H) (sBar : S) :
    ∀ {h : ℕ}, h ≤ H → IsProbabilityMeasure (stageStateMeasure P π sBar h)
  | 0, _ => by simp only [stageStateMeasure_zero]; infer_instance
  | h + 1, hh => by
    have hhlt : h < H := Nat.lt_of_succ_le hh
    have : IsProbabilityMeasure (stageStateMeasure P π sBar h) :=
      isProbabilityMeasure_stageStateMeasure P π sBar hhlt.le
    have : IsProbabilityMeasure (stageStateMeasure P π sBar h ⊗ₘ π.policy ⟨h, hhlt⟩) :=
      ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
    rw [stageStateMeasure_succ_of_lt P π sBar hhlt]
    infer_instance

instance instIsProbabilityMeasure_stageVisitation {H : ℕ} (P : EpisodicKernel S A H)
    (π : MarkovPolicy S A H) (sBar : S) (h : Fin H) :
    IsProbabilityMeasure (stageVisitation P π sBar h) := by
  have := isProbabilityMeasure_stageStateMeasure P π sBar h.isLt.le
  exact ⟨by rw [stageVisitation_def, Measure.compProd_apply_univ, measure_univ]⟩

/-- Conditional expectation operator `(ℙ_h f)(s, a) = ∫ s', f s' ∂P_h(s, a)` (`main.tex:469`). -/
def kernelEval (P : Kernel (S × A) S) (f : S → ℝ) (sa : S × A) : ℝ :=
  ∫ s', f s' ∂P sa

theorem kernelEval_def (P : Kernel (S × A) S) (f : S → ℝ) (sa : S × A) :
    kernelEval P f sa = ∫ s', f s' ∂P sa := by
  unfold kernelEval; rfl

private def valueFunRem {H : ℕ} (P : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    (c : Fin H → S × A → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s =>
    if hk : H - (k + 1) < H then
      let h : Fin H := ⟨H - (k + 1), hk⟩
      ∫ a, (c h (s, a) + kernelEval (P.kernel h) (valueFunRem P π c k) (s, a)) ∂π.policy h s
    else 0

/-- State value function `V_h^{π,P}(s)` (`eq:v`, `main.tex:465`), indexed by `h : ℕ` (`h = H` is
terminal `0`). -/
def valueFun {H : ℕ} (P : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    (c : Fin H → S × A → ℝ) (h : ℕ) (s : S) : ℝ :=
  valueFunRem P π c (H - h) s

/-- State-action value function `Q_h^{π,P}(s, a)` (`main.tex:461`) at stage `h : Fin H`. -/
def qFun {H : ℕ} (P : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    (c : Fin H → S × A → ℝ) (h : Fin H) (sa : S × A) : ℝ :=
  c h sa + kernelEval (P.kernel h) (valueFun P π c (h.1 + 1)) sa

theorem qFun_def {H : ℕ} (P : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    (c : Fin H → S × A → ℝ) (h : Fin H) (sa : S × A) :
    qFun P π c h sa = c h sa + kernelEval (P.kernel h) (valueFun P π c (h.1 + 1)) sa := by
  unfold qFun; rfl

@[simp] theorem valueFun_terminal {H : ℕ} (P : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    (c : Fin H → S × A → ℝ) {h : ℕ} (hh : H ≤ h) (s : S) :
    valueFun P π c h s = 0 := by
  simp [valueFun, Nat.sub_eq_zero_of_le hh, valueFunRem]

theorem valueFun_step {H : ℕ} (P : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    (c : Fin H → S × A → ℝ) {h : ℕ} (hh : h < H) (s : S) :
    valueFun P π c h s = ∫ a, qFun P π c ⟨h, hh⟩ (s, a) ∂π.policy ⟨h, hh⟩ s := by
  have hk : H - h = (H - (h + 1)) + 1 := by omega
  have hsub : H - (H - (h + 1) + 1) = h := by omega
  simp only [valueFun, hk, valueFunRem, hsub, hh, ↓reduceDIte]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  change c ⟨h, hh⟩ (s, a) + ∫ s', valueFunRem P π c (H - (h + 1)) s' ∂P.kernel ⟨h, hh⟩ (s, a) =
    c ⟨h, hh⟩ (s, a) + ∫ s', valueFunRem P π c (H - (h + 1)) s' ∂P.kernel ⟨h, hh⟩ (s, a)
  rfl

private lemma valueFunRem_stronglyMeasurable {H : ℕ} (P : EpisodicKernel S A H)
    (π : MarkovPolicy S A H) {c : Fin H → S × A → ℝ}
    (hc : ∀ h : Fin H, StronglyMeasurable (c h)) :
    ∀ k : ℕ, StronglyMeasurable (valueFunRem P π c k)
  | 0 => stronglyMeasurable_const
  | k + 1 => by
    by_cases hk : H - (k + 1) < H
    · have ih := valueFunRem_stronglyMeasurable P π hc k
      have hk1 : StronglyMeasurable fun p : S × A ↦
          c ⟨H - (k + 1), hk⟩ p + kernelEval (P.kernel ⟨H - (k + 1), hk⟩)
            (valueFunRem P π c k) p :=
        (hc _).add ih.integral_kernel
      simpa only [valueFunRem, hk, ↓reduceDIte] using hk1.integral_kernel_prod_right'
    · simpa only [valueFunRem, hk, ↓reduceDIte] using stronglyMeasurable_const

/-- Strong measurability of `valueFun P π c h` when all stage costs are strongly measurable. -/
theorem valueFun_stronglyMeasurable {H : ℕ} (P : EpisodicKernel S A H)
    (π : MarkovPolicy S A H) {c : Fin H → S × A → ℝ}
    (hc : ∀ h : Fin H, StronglyMeasurable (c h)) (h : ℕ) :
    StronglyMeasurable (valueFun P π c h) :=
  valueFunRem_stronglyMeasurable P π hc (H - h)

private lemma valueFunRem_bound {H : ℕ} (P : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    {c : Fin H → S × A → ℝ} (hc : ∀ h : Fin H, StronglyMeasurable (c h))
    {M : Fin H → ℝ} (hM : ∀ h sa, |c h sa| ≤ M h) :
    ∀ (k : ℕ) (s : S), k ≤ H → |valueFunRem P π c k s| ≤
      ∑ j ∈ Finset.Ico (H - k) H, if hj : j < H then M ⟨j, hj⟩ else 0
  | 0, s, _ => by simp [valueFunRem]
  | k + 1, s, hk => by
    have hlt : H - (k + 1) < H := by omega
    let h : Fin H := ⟨H - (k + 1), hlt⟩
    have ih : ∀ s', |valueFunRem P π c k s'| ≤
        ∑ j ∈ Finset.Ico (H - k) H, if hj : j < H then M ⟨j, hj⟩ else 0 :=
      fun s' ↦ valueFunRem_bound P π hc hM k s' (by omega)
    let B₀ := ∑ j ∈ Finset.Ico (H - k) H, if hj : j < H then M ⟨j, hj⟩ else 0
    have hk_eq : H - k = H - (k + 1) + 1 := by omega
    have hIco : Finset.Ico (H - (k + 1)) H = insert (H - (k + 1)) (Finset.Ico (H - k) H) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : H - (k + 1) ∉ Finset.Ico (H - k) H := by simp [hk_eq]
    have h_ker_bd : ∀ s' a', |kernelEval (P.kernel h) (valueFunRem P π c k) (s', a')| ≤ B₀ :=
      fun s' a' ↦ by
        have hint : ‖∫ y, valueFunRem P π c k y ∂P.kernel h (s', a')‖ ≤
            B₀ * (P.kernel h (s', a')).real Set.univ :=
          norm_integral_le_of_norm_le_const
            (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using ih y)
        rw [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at hint
        simpa [kernelEval_def] using hint
    have hq_bd : ∀ a', |c h (s, a') + kernelEval (P.kernel h) (valueFunRem P π c k) (s, a')| ≤
        M h + B₀ := fun a' ↦
      (abs_add_le _ _).trans (add_le_add (hM h (s, a')) (h_ker_bd s a'))
    have h_int : ‖∫ a', (c h (s, a') + kernelEval (P.kernel h) (valueFunRem P π c k) (s, a'))
        ∂π.policy h s‖ ≤ (M h + B₀) * (π.policy h s).real Set.univ :=
      norm_integral_le_of_norm_le_const
        (ae_of_all _ fun a' ↦ by simpa [Real.norm_eq_abs] using hq_bd a')
    rw [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at h_int
    have hval : valueFunRem P π c (k + 1) s =
        ∫ a', c h (s, a') + kernelEval (P.kernel h) (valueFunRem P π c k) (s, a')
          ∂π.policy h s := by
      simp [valueFunRem, hlt, h]
    rw [hval, hIco, Finset.sum_insert hnot]
    have hterm : (if hj : H - (k + 1) < H then M ⟨H - (k + 1), hj⟩ else 0) = M h := by
      simp [hlt, h]
    rw [hterm]
    exact h_int

/-- Total cost bound `|V_h^{π,P}(s)| ≤ ∑_{j ≥ h} M_j` for `h ≤ H`. -/
theorem abs_valueFun_le {H : ℕ} (P : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    {c : Fin H → S × A → ℝ} (hc : ∀ h : Fin H, StronglyMeasurable (c h))
    {M : Fin H → ℝ} (hM : ∀ h sa, |c h sa| ≤ M h) {h : ℕ} (hh : h ≤ H) (s : S) :
    |valueFun P π c h s| ≤ ∑ j ∈ Finset.Ico h H, if hj : j < H then M ⟨j, hj⟩ else 0 := by
  have hb := valueFunRem_bound P π hc hM (H - h) s (Nat.sub_le H h)
  have heq : H - (H - h) = h := Nat.sub_sub_self hh
  simpa [valueFun, heq] using hb

/-- Uniform `ℓ₂` bound `|V_h^{π,P}(s)| ≤ B * √H` when `|c_h(s,a)| ≤ B * |θ_h|` with
`‖θ‖₂ ≤ 1` (`main.tex:1313`). -/
theorem abs_valueFun_le_sqrt {H : ℕ} (P : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    {c : Fin H → S × A → ℝ} (hc : ∀ h : Fin H, StronglyMeasurable (c h))
    {B : ℝ} (hB : 0 ≤ B) {θ : Fin H → ℝ} (hθ : ∑ h : Fin H, (θ h) ^ 2 ≤ 1)
    (hbd : ∀ h sa, |c h sa| ≤ B * |θ h|) {h : ℕ} (hh : h ≤ H) (s : S) :
    |valueFun P π c h s| ≤ B * Real.sqrt H := by
  have hb := abs_valueFun_le P π hc hbd hh s
  refine hb.trans ?_
  have hsub : Finset.Ico h H ⊆ Finset.range H := fun j hj ↦
    Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
  have hsum_le : (∑ j ∈ Finset.Ico h H, if hj : j < H then B * |θ ⟨j, hj⟩| else 0) ≤
      B * ∑ j : Fin H, |θ j| := by
    calc (∑ j ∈ Finset.Ico h H, if hj : j < H then B * |θ ⟨j, hj⟩| else 0)
        ≤ ∑ j ∈ Finset.range H, if hj : j < H then B * |θ ⟨j, hj⟩| else 0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ ?_
          split_ifs
          · exact mul_nonneg hB (abs_nonneg _)
          · exact le_rfl
      _ = ∑ j : Fin H, B * |θ j| := by
          rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < H then B * |θ ⟨j, hj⟩| else 0)]
          simp
      _ = B * ∑ j : Fin H, |θ j| := (Finset.mul_sum _ _ _).symm
  have hcs : (∑ j : Fin H, |θ j|) ^ 2 ≤ (H : ℝ) * ∑ j : Fin H, (θ j) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin H ↦ |θ j|)
    simpa [Fintype.card_fin, sq_abs] using this
  have hsqrt : ∑ j : Fin H, |θ j| ≤ Real.sqrt H := by
    have h2 : (∑ j : Fin H, |θ j|) ^ 2 ≤ (Real.sqrt H) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg H)]
      exact hcs.trans (mul_le_of_le_one_right (Nat.cast_nonneg H) hθ)
    nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (θ j)),
      Real.sqrt_nonneg H, sq_nonneg (∑ j : Fin H, |θ j| - Real.sqrt H)]
  exact hsum_le.trans (mul_le_mul_of_nonneg_left hsqrt hB)

private lemma valueFunRem_eq_sum_stageVisitation {H : ℕ} (P : EpisodicKernel S A H)
    (π : MarkovPolicy S A H) {c : Fin H → S × A → ℝ}
    (hc : ∀ h : Fin H, StronglyMeasurable (c h))
    {M : ℝ} (hbd : ∀ h sa, |c h sa| ≤ M) (sBar : S) :
    ∀ k : ℕ, k ≤ H →
      ∫ s, valueFunRem P π c k s ∂stageStateMeasure P π sBar (H - k) =
        ∑ j ∈ Finset.Ico (H - k) H,
          if hj : j < H then ∫ p, c ⟨j, hj⟩ p ∂stageVisitation P π sBar ⟨j, hj⟩ else 0
  | 0, _ => by simp [valueFunRem]
  | k + 1, hk => by
    have hlt : H - (k + 1) < H := by omega
    have hk1 : H - k = (H - (k + 1)) + 1 := by omega
    let h : Fin H := ⟨H - (k + 1), hlt⟩
    let μ := stageStateMeasure P π sBar (H - (k + 1))
    let Vnext := valueFunRem P π c k
    have : IsProbabilityMeasure μ :=
      isProbabilityMeasure_stageStateMeasure P π sBar (by omega)
    have : IsProbabilityMeasure (μ ⊗ₘ π.policy h) :=
      ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
    have hVnext_sm : StronglyMeasurable Vnext := valueFunRem_stronglyMeasurable P π hc k
    have hVnext_bd : ∀ s', |Vnext s'| ≤ (k : ℝ) * max M 0 := fun s' ↦ by
      refine (valueFunRem_bound P π hc (M := fun _ ↦ max M 0)
        (fun _ _ ↦ le_trans (hbd _ _) (le_max_left _ _)) k s' (by omega)).trans ?_
      have hcard : (∑ j ∈ Finset.Ico (H - k) H, if hj : j < H then max M 0 else 0) ≤
          ∑ _j ∈ Finset.Ico (H - k) H, max M 0 :=
        Finset.sum_le_sum fun j hj ↦ by simp only [(Finset.mem_Ico.1 hj).2, ↓reduceDIte, le_rfl]
      simpa [Nat.card_Ico, show H - (H - k) = k by omega] using hcard
    let B₁ := (k : ℝ) * max M 0
    have hker_sm : StronglyMeasurable (kernelEval (P.kernel h) Vnext) :=
      hVnext_sm.integral_kernel
    have hker_bd : ∀ sa, |kernelEval (P.kernel h) Vnext sa| ≤ B₁ := fun sa ↦ by
      have hint : ‖∫ y, Vnext y ∂P.kernel h sa‖ ≤ B₁ * (P.kernel h sa).real Set.univ :=
        norm_integral_le_of_norm_le_const
          (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hVnext_bd y)
      rw [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at hint
      simpa [kernelEval_def] using hint
    have hsum_int : Integrable (fun p : S × A ↦ c h p + kernelEval (P.kernel h) Vnext p)
        (μ ⊗ₘ π.policy h) :=
      Integrable.of_bound ((hc h).add hker_sm).aestronglyMeasurable (max M 0 + B₁)
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_add_le _ _).trans (add_le_add ((hbd h p).trans (le_max_left _ _))
            (hker_bd p)))
    have hc_int : Integrable (c h) (μ ⊗ₘ π.policy h) :=
      Integrable.of_bound (hc h).aestronglyMeasurable (max M 0)
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact (hbd h p).trans (le_max_left _ _))
    have hker_int : Integrable (kernelEval (P.kernel h) Vnext) (μ ⊗ₘ π.policy h) :=
      Integrable.of_bound hker_sm.aestronglyMeasurable B₁
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hker_bd p)
    have hV_eq : ∫ s, valueFunRem P π c (k + 1) s ∂μ =
        ∫ p : S × A, c h p + kernelEval (P.kernel h) Vnext p ∂(μ ⊗ₘ π.policy h) := by
      rw [Measure.integral_compProd hsum_int]
      simp only [valueFunRem, hlt, ↓reduceDIte]
      rfl
    have hbind_eq : ∫ p : S × A, kernelEval (P.kernel h) Vnext p ∂(μ ⊗ₘ π.policy h) =
        ∫ s', Vnext s' ∂stageStateMeasure P π sBar (H - k) := by
      rw [hk1, stageStateMeasure_succ_of_lt P π sBar hlt]
      have hV_bind : Integrable Vnext ((P.kernel h) ∘ₘ (μ ⊗ₘ π.policy h)) :=
        Integrable.of_bound hVnext_sm.aestronglyMeasurable B₁
          (ae_of_all _ fun s' ↦ by rw [Real.norm_eq_abs]; exact hVnext_bd s')
      symm
      exact Measure.integral_bind (P.kernel h).measurable.aemeasurable hV_bind
    have ih := valueFunRem_eq_sum_stageVisitation P π hc hbd sBar k (by omega)
    have hIco : Finset.Ico (H - (k + 1)) H = insert (H - (k + 1)) (Finset.Ico (H - k) H) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : H - (k + 1) ∉ Finset.Ico (H - k) H := by simp [hk1]
    rw [hV_eq, integral_add hc_int hker_int, hbind_eq, ih, hIco, Finset.sum_insert hnot]
    have hterm : (if hj : H - (k + 1) < H then
        ∫ p, c ⟨H - (k + 1), hj⟩ p ∂stageVisitation P π sBar ⟨H - (k + 1), hj⟩ else 0) =
        ∫ p, c h p ∂(μ ⊗ₘ π.policy h) := by
      simp [hlt, h, stageVisitation, μ]
    rw [hterm]

/-- **Visitation linearity**: the initial-state value `V_0^{π,P}(s̄)` equals the sum of expected
stagewise costs under the state-action visitation measures `d_{π,h,P}`. -/
theorem valueFun_zero_eq_sum_integral {H : ℕ} (P : EpisodicKernel S A H) (π : MarkovPolicy S A H)
    {c : Fin H → S × A → ℝ} (hc : ∀ h : Fin H, StronglyMeasurable (c h))
    {M : ℝ} (hbd : ∀ h sa, |c h sa| ≤ M) (sBar : S) :
    valueFun P π c 0 sBar = ∑ h : Fin H, ∫ p, c h p ∂stageVisitation P π sBar h := by
  have h1 := valueFunRem_eq_sum_stageVisitation P π hc hbd sBar H le_rfl
  simp only [Nat.sub_self, stageStateMeasure_zero] at h1
  rw [integral_dirac' _ sBar (valueFunRem_stronglyMeasurable P π hc H)] at h1
  have h0 : valueFun P π c 0 sBar = valueFunRem P π c H sBar := by simp [valueFun]
  rw [h0, h1, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range (fun j ↦
    if hj : j < H then ∫ p, c ⟨j, hj⟩ p ∂stageVisitation P π sBar ⟨j, hj⟩ else 0)]
  simp

/-- **Value Difference Lemma (`lem:value-difference`, repaired from Dann et al. Lemma E.15)**:
For any two episodic MDPs `(P₁, c₁)` and `(P₂, c₂)` sharing a Markov policy `π`, the initial-state
value difference equals the sum under `P₂` of the immediate cost difference plus the transition
difference acting on `V₁_{h+1}`. -/
theorem valueFun_sub_eq_of_same_policy {H : ℕ} (P₁ P₂ : EpisodicKernel S A H)
    (π : MarkovPolicy S A H) {c₁ c₂ : Fin H → S × A → ℝ}
    (hc₁ : ∀ h : Fin H, StronglyMeasurable (c₁ h))
    (hc₂ : ∀ h : Fin H, StronglyMeasurable (c₂ h))
    {M : ℝ} (hbd₁ : ∀ h sa, |c₁ h sa| ≤ M) (hbd₂ : ∀ h sa, |c₂ h sa| ≤ M) (sBar : S) :
    valueFun P₁ π c₁ 0 sBar - valueFun P₂ π c₂ 0 sBar =
      ∑ h : Fin H, ∫ p : S × A, (c₁ h p - c₂ h p +
        (kernelEval (P₁.kernel h) (valueFun P₁ π c₁ (h.1 + 1)) p -
         kernelEval (P₂.kernel h) (valueFun P₁ π c₁ (h.1 + 1)) p))
        ∂stageVisitation P₂ π sBar h := by
  let V₁ := valueFun P₁ π c₁
  let δ : Fin H → S × A → ℝ := fun h p ↦
    c₁ h p - c₂ h p + (kernelEval (P₁.kernel h) (V₁ (h.1 + 1)) p -
      kernelEval (P₂.kernel h) (V₁ (h.1 + 1)) p)
  have hV₁_sm : ∀ k, StronglyMeasurable (V₁ k) := fun k ↦
    valueFun_stronglyMeasurable P₁ π hc₁ k
  have hV₁_bd : ∀ k s, k ≤ H → |V₁ k s| ≤ (H : ℝ) * max M 0 := fun k s hk ↦ by
    refine (abs_valueFun_le P₁ π hc₁ (M := fun _ ↦ max M 0)
      (fun _ _ ↦ le_trans (hbd₁ _ _) (le_max_left _ _)) hk s).trans ?_
    calc (∑ j ∈ Finset.Ico k H, if _ : j < H then max M 0 else 0)
        ≤ ∑ _j ∈ Finset.Ico k H, max M 0 :=
          Finset.sum_le_sum fun j hj ↦ by simp only [(Finset.mem_Ico.1 hj).2, ↓reduceDIte, le_rfl]
      _ = ((H - k : ℕ) : ℝ) * max M 0 := by simp [Nat.card_Ico]
      _ ≤ (H : ℝ) * max M 0 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le H k)) (le_max_right _ _)
  let K := 2 * max M 0 + 2 * ((H : ℝ) * max M 0)
  have hK_nonneg : 0 ≤ K := by positivity
  have hδ_sm : ∀ h : Fin H, StronglyMeasurable (δ h) := fun h ↦
    ((hc₁ h).sub (hc₂ h)).add ((hV₁_sm (h.1 + 1)).integral_kernel.sub
      (hV₁_sm (h.1 + 1)).integral_kernel)
  have hδ_bd : ∀ h p, |δ h p| ≤ K := fun h p ↦ by
    have hc_bd : |c₁ h p - c₂ h p| ≤ 2 * max M 0 :=
      (abs_sub _ _).trans (by linarith [hbd₁ h p, hbd₂ h p, le_max_left M 0])
    have hk_bd : ∀ (P : EpisodicKernel S A H),
        |kernelEval (P.kernel h) (V₁ (h.1 + 1)) p| ≤ (H : ℝ) * max M 0 := fun P ↦ by
      have hint : ‖∫ s', V₁ (h.1 + 1) s' ∂P.kernel h p‖ ≤
          ((H : ℝ) * max M 0) * (P.kernel h p).real Set.univ :=
        norm_integral_le_of_norm_le_const
          (ae_of_all _ fun s' ↦ by simpa [Real.norm_eq_abs] using hV₁_bd (h.1 + 1) s' h.isLt)
      rw [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at hint
      simpa [kernelEval_def] using hint
    exact (abs_add_le _ _).trans (add_le_add hc_bd ((abs_sub _ _).trans
      (by linarith [hk_bd P₁, hk_bd P₂])))
  have h_diff_rem : ∀ k : ℕ, k ≤ H → ∀ s : S,
      V₁ (H - k) s - valueFun P₂ π c₂ (H - k) s = valueFun P₂ π δ (H - k) s := by
    intro k
    induction k with
    | zero => intro _ s; simp [V₁]
    | succ k ih =>
      intro hk s
      have hk' : k ≤ H := by omega
      have hlt : H - (k + 1) < H := by omega
      have hsucc : H - (k + 1) + 1 = H - k := by omega
      let h : Fin H := ⟨H - (k + 1), hlt⟩
      have : IsProbabilityMeasure (π.policy h s) := inferInstance
      have hmax_nonneg : 0 ≤ max M K := hK_nonneg.trans (le_max_right M K)
      have hint_V : ∀ (P : EpisodicKernel S A H) (c' : Fin H → S × A → ℝ),
          (∀ h', StronglyMeasurable (c' h')) → (∀ h' p, |c' h' p| ≤ max M K) →
          Integrable (fun a ↦ qFun P π c' h (s, a)) (π.policy h s) := by
        intro P c' hc' hbd'
        have hVsm := valueFun_stronglyMeasurable P π hc' (h.1 + 1)
        have hVbd : ∀ s', |valueFun P π c' (h.1 + 1) s'| ≤ (H : ℝ) * max M K := fun s' ↦ by
          refine (abs_valueFun_le P π hc' (M := fun _ ↦ max M K)
            (fun _ _ ↦ hbd' _ _) h.isLt s').trans ?_
          calc (∑ j ∈ Finset.Ico (h.1 + 1) H, if _ : j < H then max M K else 0)
              ≤ ∑ _j ∈ Finset.Ico (h.1 + 1) H, max M K :=
                Finset.sum_le_sum fun j hj ↦ by
                  simp only [(Finset.mem_Ico.1 hj).2, ↓reduceDIte, le_rfl]
            _ ≤ (H : ℝ) * max M K := by
                simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le H _)) hmax_nonneg
        exact Integrable.of_bound
          (((hc' h).add hVsm.integral_kernel).comp_measurable
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (max M K + (H : ℝ) * max M K) (ae_of_all _ fun a ↦ by
            have hk_a : |kernelEval (P.kernel h) (valueFun P π c' (h.1 + 1)) (s, a)| ≤
                (H : ℝ) * max M K := by
              have hint : ‖∫ s', valueFun P π c' (h.1 + 1) s' ∂P.kernel h (s, a)‖ ≤
                  ((H : ℝ) * max M K) * (P.kernel h (s, a)).real Set.univ :=
                norm_integral_le_of_norm_le_const
                  (ae_of_all _ fun s' ↦ by simpa [Real.norm_eq_abs] using hVbd s')
              rw [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one,
                mul_one] at hint
              simpa [kernelEval_def] using hint
            rw [Real.norm_eq_abs]
            exact (abs_add_le _ _).trans (add_le_add (hbd' h (s, a)) hk_a))
      have hK_le : K ≤ max M K := le_max_right _ _
      have hM_le : ∀ x, |x| ≤ M → |x| ≤ max M K := fun x hx ↦ hx.trans (le_max_left _ _)
      have hq1 := hint_V P₁ c₁ hc₁ (fun h' p ↦ hM_le _ (hbd₁ h' p))
      have hq2 := hint_V P₂ c₂ hc₂ (fun h' p ↦ hM_le _ (hbd₂ h' p))
      have hqd := hint_V P₂ δ hδ_sm (fun h' p ↦ (hδ_bd h' p).trans hK_le)
      dsimp only [V₁]
      rw [valueFun_step P₁ π c₁ hlt, valueFun_step P₂ π c₂ hlt, valueFun_step P₂ π δ hlt,
        ← integral_sub hq1 hq2]
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      have hV₁_int : Integrable (V₁ (h.1 + 1)) (P₂.kernel h (s, a)) :=
        Integrable.of_bound (hV₁_sm (h.1 + 1)).aestronglyMeasurable ((H : ℝ) * max M 0)
          (ae_of_all _ fun s' ↦ by rw [Real.norm_eq_abs]; exact hV₁_bd (h.1 + 1) s' h.isLt)
      have hV₂_int : Integrable (valueFun P₂ π c₂ (h.1 + 1)) (P₂.kernel h (s, a)) :=
        Integrable.of_bound (valueFun_stronglyMeasurable P₂ π hc₂ (h.1 + 1)).aestronglyMeasurable
          ((H : ℝ) * max M 0) (ae_of_all _ fun s' ↦ by
            have hle := abs_valueFun_le P₂ π hc₂ (M := fun _ ↦ max M 0)
              (fun _ _ ↦ le_trans (hbd₂ _ _) (le_max_left _ _)) h.isLt s'
            rw [Real.norm_eq_abs]
            refine hle.trans ?_; calc
              (∑ j ∈ Finset.Ico (h.1 + 1) H, if _ : j < H then max M 0 else 0)
                  ≤ ∑ _j ∈ Finset.Ico (h.1 + 1) H, max M 0 :=
                    Finset.sum_le_sum fun j hj ↦ by
                      simp only [(Finset.mem_Ico.1 hj).2, ↓reduceDIte, le_rfl]
              _ ≤ (H : ℝ) * max M 0 := by
                    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right
                      (Nat.cast_le.2 (Nat.sub_le H _)) (le_max_right _ _))
      have hVδ_eq : kernelEval (P₂.kernel h) (valueFun P₂ π δ (h.1 + 1)) (s, a) =
          kernelEval (P₂.kernel h) (V₁ (h.1 + 1)) (s, a) -
            kernelEval (P₂.kernel h) (valueFun P₂ π c₂ (h.1 + 1)) (s, a) := by
        simp only [kernelEval]
        rw [← integral_sub hV₁_int hV₂_int]
        refine integral_congr_ae (ae_of_all _ fun s' ↦ ?_)
        have ihs := ih hk' s'
        have heq_idx : h.1 + 1 = H - k := by simp [h, hsucc]
        rw [heq_idx]; exact ihs.symm
      change qFun P₁ π c₁ h (s, a) - qFun P₂ π c₂ h (s, a) = qFun P₂ π δ h (s, a)
      simp only [qFun, δ]
      rw [hVδ_eq]
      ring
  have hmain := h_diff_rem H le_rfl sBar
  rw [Nat.sub_self] at hmain
  rw [hmain]
  exact valueFun_zero_eq_sum_integral P₂ π hδ_sm hδ_bd sBar

/-- **Value Difference Lemma with shared costs (`lem:value-diff-same-r`)**. -/
theorem valueFun_sub_eq_of_same_cost {H : ℕ} (P₁ P₂ : EpisodicKernel S A H)
    (π : MarkovPolicy S A H) {c : Fin H → S × A → ℝ}
    (hc : ∀ h : Fin H, StronglyMeasurable (c h))
    {M : ℝ} (hbd : ∀ h sa, |c h sa| ≤ M) (sBar : S) :
    valueFun P₁ π c 0 sBar - valueFun P₂ π c 0 sBar =
      ∑ h : Fin H, ∫ p : S × A,
        (kernelEval (P₁.kernel h) (valueFun P₁ π c (h.1 + 1)) p -
         kernelEval (P₂.kernel h) (valueFun P₁ π c (h.1 + 1)) p)
        ∂stageVisitation P₂ π sBar h := by
  simpa only [sub_self, zero_add] using
    valueFun_sub_eq_of_same_policy P₁ P₂ π hc hc hbd hbd sBar

end EpisodicMDP

end Papers.arxiv_2402_10810
