/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuanghua Liu, Bryan Kian Hsiang Low,
   "Decentralized Sum-of-Nonconvex Optimization", arXiv:2402.02356v1,
   https://arxiv.org/abs/2402.02356v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02356.InnerSVRG

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# PMGT-KatyushaX Outer Loop, Mean Dynamics, and Consensus Bounds (`arXiv:2402.02356v1`)

Formalizes the multi-epoch product probability measure `katyushaXMeasure` via `Measure.pi`,
Algorithm 1 (`PMGT-KatyushaX`, `main.tex:525`), the `q_recur` optimality and equivalence lemmas
(`appendix.tex:560-568`, `main.tex:555`), `x_recur_lemma` (`appendix.tex:570`), and the repaired
outer consensus bounds (`consensus_error_outer_loop`, `appendix.tex:605-645`) together with the
contractive `kxZOut` consensus potential step bound.

## Main declarations

* `katyushaXMeasure`, `isProbabilityMeasure_katyushaXMeasure`,
  `integrable_katyushaXMeasure_snoc`, `integral_katyushaXMeasure_succ`:
  multi-epoch product probability measure `Measure.pi (fun _ : Fin K ↦ epochMeasure m b n p)`
  with `Fin.snoc` disintegration via `MeasurableEquiv.piFinSuccAbove`.
* `KatyushaXState`, `katyushaXInitState`, `katyushaXXNext`, `katyushaXSHatNext`, `katyushaXQArg`,
  `katyushaXStep`, `katyushaXTrace`: Algorithm 1 (`PMGT-KatyushaX`).
* `KatyushaXMeanInvariant`, `katyushaXTrace_invariant`, `katyushaXQArg_eq_main`,
  `katyushaX_qBar_isMin`, `katyushaX_qBar_inner_le`, `x_recur_lemma`:
  mean conservation, `q_recur` optimality & `main.tex:555` specialization, and `x_recur_lemma`.
* `kxXCons`, `kxYCons`, `kxQCons`, `kxSCons`, `kxZOut`, `katyushaXXNext_consensus_sq_le`,
  `katyushaXSHatNext_consensus_sq_le`, `katyushaXYNext_consensus_sq_le`,
  `katyushaXQNext_consensus_sq_le`, `katyushaXZOut_step_le`:
  repaired outer-loop consensus bounds and single-step contraction of `kxZOut`.

## Source correspondence

* `main.tex:525-558`: `KatyushaXState`, `katyushaXInitState`,
  `katyushaXStep`, `katyushaXTrace`, `katyushaXQArg_eq_main`.
* `appendix.tex:560-568`: `katyushaXQArg`, `katyushaX_qBar_isMin`.
* `appendix.tex:570-602`: `x_recur_lemma`.
* `appendix.tex:605-727`:
  `katyushaXXNext_consensus_sq_le`, `katyushaXSHatNext_consensus_sq_le`,
  `katyushaXYNext_consensus_sq_le`, `katyushaXQNext_consensus_sq_le`, `katyushaXZOut_step_le`.

## Formalization Notes

* `main.tex:533`: Algorithm 1 initializes `\hat{s}_i^0 = \nabla F(x_0)`, which is undefined when
  `\psi` is nonsmooth; `katyushaXInitState` initializes `\hat{s}_i^0 = \nabla f(x_0)` (`globalGrad`
  at `x0`, matching `m⁻¹ ∑ i, localGrad P i x0` and preserving `kxZOut = 0` at `k = 0`).
* `appendix.tex:638-643, 668`: replaces invalid off-consensus `\ell_1 \ell_2` in the gradient
  difference bound by `P.ℓ₂ ^ 2`, retaining `P.ℓ₁ * P.ℓ₂` on the mean difference `x̄^{k+1} - x̄^k`.
* `appendix.tex:625, 690-706`: applies `lemma_inner_exit_consensus` (`11 * ρ^2`, `8 * ρ^4`,
  `384 * ρ^4`) directly instead of `(1 + 16 ρ^2 η^2 ℓ₁ ℓ₂ t₀)`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section KatyushaXMeasures

private lemma measurableSingletonClass_epochSample (m b n : ℕ) :
    MeasurableSingletonClass (EpochSample m b n) :=
  ⟨fun ⟨t, ξ⟩ ↦ by
    change MeasurableSet[⨅ a, MeasurableSpace.map (Sigma.mk a) inferInstance] _
    rw [MeasurableSpace.measurableSet_iInf]
    intro s
    change MeasurableSet (Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (EpochSample m b n)))
    by_cases h : s = t
    · subst h
      rw [show Sigma.mk s ⁻¹' ({⟨s, ξ⟩} : Set (EpochSample m b n)) = {ξ} by ext; simp]
      exact measurableSet_singleton ξ
    · rw [show Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (EpochSample m b n)) = ∅ by ext; simp [h]]
      exact MeasurableSet.empty⟩

private lemma aesm_of_countable {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) (φ : α → ℝ) : AEStronglyMeasurable φ μ :=
  Measurable.aestronglyMeasurable fun _ _ ↦ (Set.to_countable _).measurableSet

/-- Multi-epoch product probability measure over `K` independent SVRG inner epochs on
`Fin K → EpochSample m b n`. -/
def katyushaXMeasure (K m b n : ℕ) (p : unitInterval) : Measure (Fin K → EpochSample m b n) :=
  Measure.pi fun _ : Fin K ↦ epochMeasure m b n p

/-- Defining formula for `katyushaXMeasure`. -/
theorem katyushaXMeasure_def (K m b n : ℕ) (p : unitInterval) :
    katyushaXMeasure K m b n p = Measure.pi fun _ : Fin K ↦ epochMeasure m b n p := by rfl

/-- Whenever `0 < n`, `katyushaXMeasure K m b n p` is a probability measure. -/
theorem isProbabilityMeasure_katyushaXMeasure (K m b : ℕ) {n : ℕ} (hn : 0 < n)
    (p : unitInterval) : IsProbabilityMeasure (katyushaXMeasure K m b n p) := by
  have := isProbabilityMeasure_epochMeasure m b hn p
  rw [katyushaXMeasure_def]
  infer_instance

private lemma piFinSuccAbove_last_symm_eq_snoc {α : Type*} [MeasurableSpace α] (k : ℕ)
    (p : α × (Fin k → α)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) (Fin.last k)).symm p =
      Fin.snoc (α := fun _ ↦ α) p.2 p.1 := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

private lemma measurePreserving_snoc_katyushaX {K m b n : ℕ} (hn : 0 < n) (p : unitInterval) :
    MeasurePreserving
      (fun q : EpochSample m b n × (Fin K → EpochSample m b n) ↦
        Fin.snoc (α := fun _ ↦ EpochSample m b n) q.2 q.1)
      ((epochMeasure m b n p).prod (katyushaXMeasure K m b n p))
      (katyushaXMeasure (K + 1) m b n p) := by
  have := isProbabilityMeasure_epochMeasure m b hn p
  let μ : Fin (K + 1) → Measure (EpochSample m b n) := fun _ ↦ epochMeasure m b n p
  have hmp := (measurePreserving_piFinSuccAbove μ (Fin.last K)).symm
  have heq : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ EpochSample m b n)
      (Fin.last K)).symm =
      fun q : EpochSample m b n × (Fin K → EpochSample m b n) ↦
        Fin.snoc (α := fun _ ↦ EpochSample m b n) q.2 q.1 :=
    funext fun q ↦ piFinSuccAbove_last_symm_eq_snoc K q
  rw [heq] at hmp
  exact hmp

/-- Inductive `Fin.snoc` integrability criterion under `katyushaXMeasure`: if each fiber
`e ↦ φ (Fin.snoc ξ₀ e)` is integrable under `epochMeasure` and the fiber norm-expectation is
integrable under `katyushaXMeasure K`, then `φ` is integrable under `katyushaXMeasure (K + 1)`. -/
theorem integrable_katyushaXMeasure_snoc {K m b n : ℕ} (hn : 0 < n) (p : unitInterval)
    {φ : (Fin (K + 1) → EpochSample m b n) → ℝ}
    (hfiber : ∀ ξ₀, Integrable (fun e ↦ φ (Fin.snoc ξ₀ e)) (epochMeasure m b n p))
    (hbase : Integrable (fun ξ₀ ↦ ∫ e, ‖φ (Fin.snoc ξ₀ e)‖ ∂epochMeasure m b n p)
      (katyushaXMeasure K m b n p)) :
    Integrable φ (katyushaXMeasure (K + 1) m b n p) := by
  have := isProbabilityMeasure_epochMeasure m b hn p
  have := isProbabilityMeasure_katyushaXMeasure K m b hn p
  have := measurableSingletonClass_epochSample m b n
  have hmp := measurePreserving_snoc_katyushaX (K := K) (m := m) (b := b) hn p
  have heq : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ EpochSample m b n)
      (Fin.last K)).symm : EpochSample m b n × (Fin K → EpochSample m b n) →
        Fin (K + 1) → EpochSample m b n) =
      fun q ↦ Fin.snoc (α := fun _ ↦ EpochSample m b n) q.2 q.1 :=
    funext fun q ↦ piFinSuccAbove_last_symm_eq_snoc K q
  have hprod : Integrable (fun q : EpochSample m b n × (Fin K → EpochSample m b n) ↦
      φ (Fin.snoc q.2 q.1)) ((epochMeasure m b n p).prod (katyushaXMeasure K m b n p)) := by
    rw [integrable_prod_iff' (aesm_of_countable _ _)]
    exact ⟨ae_of_all _ fun ξ₀ ↦ hfiber ξ₀, hbase⟩
  have hemb := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ EpochSample m b n)
    (Fin.last K)).symm.measurableEmbedding
  have hmp' : MeasurePreserving (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (K + 1) ↦ EpochSample m b n) (Fin.last K)).symm
      ((epochMeasure m b n p).prod (katyushaXMeasure K m b n p))
      (katyushaXMeasure (K + 1) m b n p) := by
    rwa [heq]
  have hcomp := (hmp'.integrable_comp_emb hemb (g := φ)).mp
  rw [heq] at hcomp
  exact hcomp hprod

/-- Tower disintegration identity for `katyushaXMeasure (K + 1) m b n p` via `Fin.snoc`. -/
theorem integral_katyushaXMeasure_succ {K m b n : ℕ} (hn : 0 < n) (p : unitInterval)
    {φ : (Fin (K + 1) → EpochSample m b n) → ℝ}
    (hφ : Integrable φ (katyushaXMeasure (K + 1) m b n p)) :
    Integrable (fun ξ₀ ↦ ∫ e, φ (Fin.snoc ξ₀ e) ∂epochMeasure m b n p)
        (katyushaXMeasure K m b n p) ∧
      ∫ ξ, φ ξ ∂katyushaXMeasure (K + 1) m b n p =
        ∫ ξ₀, (∫ e, φ (Fin.snoc ξ₀ e) ∂epochMeasure m b n p)
          ∂katyushaXMeasure K m b n p := by
  have := isProbabilityMeasure_epochMeasure m b hn p
  have := isProbabilityMeasure_katyushaXMeasure K m b hn p
  have := measurableSingletonClass_epochSample m b n
  let μ : Fin (K + 1) → Measure (EpochSample m b n) := fun _ ↦ epochMeasure m b n p
  let eqv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ EpochSample m b n)
    (Fin.last K)).symm
  have heq : ⇑eqv = fun q : EpochSample m b n × (Fin K → EpochSample m b n) ↦
      Fin.snoc (α := fun _ ↦ EpochSample m b n) q.2 q.1 :=
    funext fun q ↦ piFinSuccAbove_last_symm_eq_snoc K q
  have hmp_eqv : MeasurePreserving eqv
      ((epochMeasure m b n p).prod (katyushaXMeasure K m b n p))
      (katyushaXMeasure (K + 1) m b n p) :=
    (measurePreserving_piFinSuccAbove μ (Fin.last K)).symm
  have hmp := measurePreserving_snoc_katyushaX (K := K) (m := m) (b := b) hn p
  have hprod : Integrable (fun q : EpochSample m b n × (Fin K → EpochSample m b n) ↦
      φ (Fin.snoc q.2 q.1)) ((epochMeasure m b n p).prod (katyushaXMeasure K m b n p)) :=
    hmp.integrable_comp_of_integrable hφ
  have hint_prod := (integrable_prod_iff' (aesm_of_countable _ _)).mp hprod
  have hbase : Integrable (fun ξ₀ ↦ ∫ e, φ (Fin.snoc ξ₀ e) ∂epochMeasure m b n p)
      (katyushaXMeasure K m b n p) :=
    hint_prod.2.mono' (aesm_of_countable _ _)
      (ae_of_all _ fun ξ₀ ↦ norm_integral_le_integral_norm _)
  refine ⟨hbase, ?_⟩
  have hcomp := hmp_eqv.integral_comp' φ
  rw [heq] at hcomp
  rw [← hcomp, integral_prod_symm _ hprod]

/-- Expectation under `katyushaXMeasure 0` evaluates at the empty trace `Fin.elim0`. -/
theorem integral_katyushaXMeasure_zero (m b : ℕ) {n : ℕ} (hn : 0 < n) (p : unitInterval)
    (φ : (Fin 0 → EpochSample m b n) → ℝ) :
    ∫ ξ, φ ξ ∂katyushaXMeasure 0 m b n p = φ Fin.elim0 := by
  have := isProbabilityMeasure_katyushaXMeasure 0 m b hn p
  have hcongr : ∀ ξ : Fin 0 → EpochSample m b n, φ ξ = φ Fin.elim0 := fun ξ ↦ by
    congr 1; exact Subsingleton.elim _ _
  simp_rw [hcongr]
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

end KatyushaXMeasures

section KatyushaXAlgorithm

/-- State of PMGT-KatyushaX (`main.tex:528-555`) at outer epoch `k`, storing `x^k`, `y^k`,
`y^{k-1}`, `q^k`, `q^{k-1}`, and the gradient tracker `sHat^k`. -/
structure KatyushaXState (H : Type*) [NormedAddCommGroup H] (m : ℕ) where
  /-- Current linear-coupling point `x^k`. -/
  xCurr : PiLp 2 fun _ : Fin m ↦ H
  /-- Current inner-epoch exit iterate `y^k`. -/
  yCurr : PiLp 2 fun _ : Fin m ↦ H
  /-- Previous inner-epoch exit iterate `y^{k-1}`. -/
  yPrev : PiLp 2 fun _ : Fin m ↦ H
  /-- Current mirror-descent iterate `q^k`. -/
  qCurr : PiLp 2 fun _ : Fin m ↦ H
  /-- Previous mirror-descent iterate `q^{k-1}`. -/
  qPrev : PiLp 2 fun _ : Fin m ↦ H
  /-- Current outer gradient-tracking estimate `sHat^k`. -/
  sHat : PiLp 2 fun _ : Fin m ↦ H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

/-- Initial state of PMGT-KatyushaX (`main.tex:533`, repaired with `sHat^0 = 1 ⊗ globalGrad P x0`
so `finiteMean sHat^0 = globalGrad P x0` and initial consensus error vanishes even when `ψ` is
nonsmooth). -/
def katyushaXInitState (P : ProblemSpec H m n) (x0 : H) : KatyushaXState H m where
  xCurr := WithLp.toLp 2 fun _ ↦ x0
  yCurr := WithLp.toLp 2 fun _ ↦ x0
  yPrev := WithLp.toLp 2 fun _ ↦ x0
  qCurr := WithLp.toLp 2 fun _ ↦ x0
  qPrev := WithLp.toLp 2 fun _ ↦ x0
  sHat := WithLp.toLp 2 fun _ ↦ globalGrad P x0

@[simp] theorem katyushaXInitState_xCurr (P : ProblemSpec H m n) (x0 : H) :
    (katyushaXInitState P x0).xCurr = WithLp.toLp 2 fun _ ↦ x0 := by rfl

@[simp] theorem katyushaXInitState_yCurr (P : ProblemSpec H m n) (x0 : H) :
    (katyushaXInitState P x0).yCurr = WithLp.toLp 2 fun _ ↦ x0 := by rfl

@[simp] theorem katyushaXInitState_yPrev (P : ProblemSpec H m n) (x0 : H) :
    (katyushaXInitState P x0).yPrev = WithLp.toLp 2 fun _ ↦ x0 := by rfl

@[simp] theorem katyushaXInitState_qCurr (P : ProblemSpec H m n) (x0 : H) :
    (katyushaXInitState P x0).qCurr = WithLp.toLp 2 fun _ ↦ x0 := by rfl

@[simp] theorem katyushaXInitState_qPrev (P : ProblemSpec H m n) (x0 : H) :
    (katyushaXInitState P x0).qPrev = WithLp.toLp 2 fun _ ↦ x0 := by rfl

@[simp] theorem katyushaXInitState_sHat (P : ProblemSpec H m n) (x0 : H) :
    (katyushaXInitState P x0).sHat = WithLp.toLp 2 fun _ ↦ globalGrad P x0 := by rfl

/-- Coupling update `x^{k+1} = FastMix(τ • q^k + (1 - τ) • y^k, M)` (`main.tex:536`). -/
def katyushaXXNext (P : ProblemSpec H m n) (τ : ℝ) (M : ℕ) (st : KatyushaXState H m) :
    PiLp 2 fun _ : Fin m ↦ H :=
  fastMix P.W P.hW_gm.isHermitian (τ • st.qCurr + (1 - τ) • st.yCurr) M

theorem katyushaXXNext_def (P : ProblemSpec H m n) (τ : ℝ) (M : ℕ) (st : KatyushaXState H m) :
    katyushaXXNext P τ M st =
      fastMix P.W P.hW_gm.isHermitian (τ • st.qCurr + (1 - τ) • st.yCurr) M := by rfl

/-- Outer gradient-tracking update
`sHat^{k+1} = FastMix(sHat^k + ∇f_•(x^{k+1}) - ∇f_•(x^k), M)` (`main.tex:538-540`). -/
def katyushaXSHatNext (P : ProblemSpec H m n) (τ : ℝ) (M : ℕ) (st : KatyushaXState H m) :
    PiLp 2 fun _ : Fin m ↦ H :=
  let xNext := katyushaXXNext P τ M st
  fastMix P.W P.hW_gm.isHermitian
    (WithLp.toLp 2 fun i ↦ st.sHat i + localGrad P i (xNext i) - localGrad P i (st.xCurr i)) M

theorem katyushaXSHatNext_def (P : ProblemSpec H m n) (τ : ℝ) (M : ℕ)
    (st : KatyushaXState H m) :
    katyushaXSHatNext P τ M st =
      fastMix P.W P.hW_gm.isHermitian
        (WithLp.toLp 2 fun i ↦
          st.sHat i + localGrad P i (katyushaXXNext P τ M st i) - localGrad P i (st.xCurr i))
        M := by rfl

/-- Mirror-descent input argument before `FastMix` (`appendix.tex:566`, `q_recur`):
`(α⁻¹ + σ / 4)⁻¹ • (α⁻¹ • q^k + ((t₀ η)⁻¹ + σ / 4) • y^{k+1} - (t₀ η)⁻¹ • x^{k+1})`. -/
def katyushaXQArg (P : ProblemSpec H m n) (η α : ℝ) (t₀ : ℕ)
    (qCurr xNext yNext : PiLp 2 fun _ : Fin m ↦ H) : PiLp 2 fun _ : Fin m ↦ H :=
  (α⁻¹ + totalStrong P / 4)⁻¹ •
    (α⁻¹ • qCurr + (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) • yNext -
      ((t₀ : ℝ) * η)⁻¹ • xNext)

/-- Defining formula for `katyushaXQArg`. -/
theorem katyushaXQArg_def (P : ProblemSpec H m n) (η α : ℝ) (t₀ : ℕ)
    (qCurr xNext yNext : PiLp 2 fun _ : Fin m ↦ H) :
    katyushaXQArg P η α t₀ qCurr xNext yNext =
      (α⁻¹ + totalStrong P / 4)⁻¹ •
        (α⁻¹ • qCurr + (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) • yNext -
          ((t₀ : ℝ) * η)⁻¹ • xNext) := by rfl

/-- Exact equivalence between `katyushaXQArg` (`appendix.tex:566`, `q_recur`) and Algorithm 1
(`main.tex:555`) when `α = t₀ η / (2 τ) = 2 τ / σ`. -/
theorem katyushaXQArg_eq_main (P : ProblemSpec H m n) {η τ α : ℝ} {t₀ : ℕ}
    (hτ : 0 < τ) (ht₀ : 1 ≤ t₀)
    (hα1 : α = (t₀ : ℝ) * η / (2 * τ)) (hα2 : α = 2 * τ / totalStrong P)
    (qCurr xNext yNext : PiLp 2 fun _ : Fin m ↦ H) :
    katyushaXQArg P η α t₀ qCurr xNext yNext =
      (1 + τ / 2)⁻¹ • (qCurr + (τ / 2) • yNext - (1 / (2 * τ)) • (xNext - yNext)) := by
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hα_pos : 0 < α := by rw [hα2]; positivity
  have htη : (t₀ : ℝ) * η = 4 * τ ^ 2 / totalStrong P := by
    have h := hα1.symm.trans hα2
    field_simp [hτ.ne', hσ_pos.ne'] at h ⊢
    linarith
  have hden : 1 + τ / 2 ≠ 0 := by positivity
  have hden_a : α⁻¹ + totalStrong P / 4 ≠ 0 := by positivity
  rw [katyushaXQArg_def]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_sub, smul_add, smul_smul]
  have c1 : (α⁻¹ + totalStrong P / 4)⁻¹ * α⁻¹ = (1 + τ / 2)⁻¹ := by
    rw [hα2]; field_simp [hτ.ne', hσ_pos.ne']; ring
  have c2 : (α⁻¹ + totalStrong P / 4)⁻¹ * (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) =
      (1 + τ / 2)⁻¹ * (τ / 2) + (1 + τ / 2)⁻¹ * (1 / (2 * τ)) := by
    rw [hα2, htη]; field_simp [hτ.ne', hσ_pos.ne']; ring
  have c3 : (α⁻¹ + totalStrong P / 4)⁻¹ * ((t₀ : ℝ) * η)⁻¹ =
      (1 + τ / 2)⁻¹ * (1 / (2 * τ)) := by
    rw [hα2, htη]; field_simp [hτ.ne', hσ_pos.ne']; ring
  rw [c1, c2, c3]
  simp only [add_smul]
  abel

/-- One outer epoch step of PMGT-KatyushaX (`main.tex:536-555`, `appendix.tex:566`) driven by
inner epoch sample `e : EpochSample m b n`. -/
def katyushaXStep (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (τ α : ℝ)
    (M b t₀ : ℕ) (st : KatyushaXState H m) (e : EpochSample m b n) : KatyushaXState H m :=
  let xNext := katyushaXXNext P τ M st
  let sNext := katyushaXSHatNext P τ M st
  let yNext := innerWExit P η hη M b xNext sNext sNext e
  let qNext := fastMix P.W P.hW_gm.isHermitian (katyushaXQArg P η α t₀ st.qCurr xNext yNext) M
  { xCurr := xNext
    yCurr := yNext
    yPrev := st.yCurr
    qCurr := qNext
    qPrev := st.qCurr
    sHat := sNext }

@[simp] theorem katyushaXStep_xCurr (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (τ α : ℝ) (M b t₀ : ℕ) (st : KatyushaXState H m) (e : EpochSample m b n) :
    (katyushaXStep P η hη τ α M b t₀ st e).xCurr = katyushaXXNext P τ M st := by rfl

@[simp] theorem katyushaXStep_yCurr (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (τ α : ℝ) (M b t₀ : ℕ) (st : KatyushaXState H m) (e : EpochSample m b n) :
    (katyushaXStep P η hη τ α M b t₀ st e).yCurr =
      innerWExit P η hη M b (katyushaXXNext P τ M st) (katyushaXSHatNext P τ M st)
        (katyushaXSHatNext P τ M st) e := by rfl

@[simp] theorem katyushaXStep_yPrev (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (τ α : ℝ) (M b t₀ : ℕ) (st : KatyushaXState H m) (e : EpochSample m b n) :
    (katyushaXStep P η hη τ α M b t₀ st e).yPrev = st.yCurr := by rfl

@[simp] theorem katyushaXStep_qCurr (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (τ α : ℝ) (M b t₀ : ℕ) (st : KatyushaXState H m) (e : EpochSample m b n) :
    (katyushaXStep P η hη τ α M b t₀ st e).qCurr =
      fastMix P.W P.hW_gm.isHermitian
        (katyushaXQArg P η α t₀ st.qCurr (katyushaXXNext P τ M st)
          (innerWExit P η hη M b (katyushaXXNext P τ M st) (katyushaXSHatNext P τ M st)
            (katyushaXSHatNext P τ M st) e)) M := by rfl

@[simp] theorem katyushaXStep_qPrev (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (τ α : ℝ) (M b t₀ : ℕ) (st : KatyushaXState H m) (e : EpochSample m b n) :
    (katyushaXStep P η hη τ α M b t₀ st e).qPrev = st.qCurr := by rfl

@[simp] theorem katyushaXStep_sHat (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (τ α : ℝ) (M b t₀ : ℕ) (st : KatyushaXState H m) (e : EpochSample m b n) :
    (katyushaXStep P η hη τ α M b t₀ st e).sHat = katyushaXSHatNext P τ M st := by rfl

/-- Outer-loop trajectory `st^K` of PMGT-KatyushaX after `K` outer epochs from `x0`. -/
def katyushaXTrace (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (τ α : ℝ)
    (M b t₀ : ℕ) (x0 : H) : (K : ℕ) → (Fin K → EpochSample m b n) → KatyushaXState H m
  | 0, _ => katyushaXInitState P x0
  | K + 1, ξ => katyushaXStep P η hη τ α M b t₀
      (katyushaXTrace P η hη τ α M b t₀ x0 K (fun j ↦ ξ j.castSucc)) (ξ (Fin.last K))

@[simp] theorem katyushaXTrace_zero (P : ProblemSpec H m n) (η : ℝ)
    (hη : 0 ≤ η) (τ α : ℝ) (M b t₀ : ℕ) (x0 : H) (ξ : Fin 0 → EpochSample m b n) :
    katyushaXTrace P η hη τ α M b t₀ x0 0 ξ = katyushaXInitState P x0 := by rfl

@[simp] theorem katyushaXTrace_snoc (P : ProblemSpec H m n) (η : ℝ)
    (hη : 0 ≤ η) (τ α : ℝ) (M b t₀ : ℕ) (x0 : H) (K : ℕ)
    (ξ₀ : Fin K → EpochSample m b n) (e : EpochSample m b n) :
    katyushaXTrace P η hη τ α M b t₀ x0 (K + 1)
        (Fin.snoc (α := fun _ ↦ EpochSample m b n) ξ₀ e) =
      katyushaXStep P η hη τ α M b t₀ (katyushaXTrace P η hη τ α M b t₀ x0 K ξ₀) e := by
  simp only [katyushaXTrace, Fin.snoc_last]
  congr 2
  exact funext fun j ↦ by simp [Fin.snoc_castSucc]

end KatyushaXAlgorithm

section KatyushaXMeansAndRecurrences

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

private lemma finiteMean_const_lp (hm : 0 < m) (z : H) :
    TauCeti.finiteMean ℝ (WithLp.toLp 2 (fun _ : Fin m ↦ z)) = z := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [TauCeti.finiteMean_eq_inv_smul_sum]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hm_pos.ne']

/-- Evaluating `finiteMean` on the vector of local gradients `(localGrad P i x0)` equals
`globalGrad P x0`, confirming why `sHat^0 = 1 ⊗ globalGrad P x0` matches the decentralized
average gradient at initialization. -/
theorem finiteMean_localGrad_eq_globalGrad (P : ProblemSpec H m n) (x0 : H) :
    TauCeti.finiteMean ℝ (WithLp.toLp 2 fun i : Fin m ↦ localGrad P i x0) = globalGrad P x0 := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum, globalGrad_def, Fintype.card_fin]
  simp_rw [← localGrad_def]

/-- Mean invariant maintained along the PMGT-KatyushaX outer trajectory:
`s̄Hat^k = m⁻¹ • ∑ i, localGrad P i (x_i^k)` and `x̄^k = τ • q̄^{k-1} + (1 - τ) • ȳ^{k-1}`. -/
def KatyushaXMeanInvariant (P : ProblemSpec H m n) (τ : ℝ) (st : KatyushaXState H m) : Prop :=
  TauCeti.finiteMean ℝ st.sHat = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.xCurr i) ∧
    TauCeti.finiteMean ℝ st.xCurr =
      τ • TauCeti.finiteMean ℝ st.qPrev + (1 - τ) • TauCeti.finiteMean ℝ st.yPrev

/-- Mean identity for `katyushaXXNext`: `x̄^{k+1} = τ • q̄^k + (1 - τ) • ȳ^k`. -/
theorem finiteMean_katyushaXXNext (P : ProblemSpec H m n) (τ : ℝ) (M : ℕ)
    (st : KatyushaXState H m) :
    TauCeti.finiteMean ℝ (katyushaXXNext P τ M st) =
      τ • TauCeti.finiteMean ℝ st.qCurr + (1 - τ) • TauCeti.finiteMean ℝ st.yCurr := by
  have := P.hW_gm
  rw [katyushaXXNext, finiteMean_fastMix, TauCeti.finiteMean_eq_inv_smul_sum,
    TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum]
  simp only [PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
    smul_add, smul_comm (Fintype.card (Fin m) : ℝ)⁻¹]

/-- Mean identity for `katyushaXSHatNext`:
`s̄Hat^{k+1} = m⁻¹ • ∑ i, localGrad P i ((katyushaXXNext P τ M st) i)`. -/
theorem finiteMean_katyushaXSHatNext (P : ProblemSpec H m n) (τ : ℝ) (M : ℕ)
    (st : KatyushaXState H m)
    (hs : TauCeti.finiteMean ℝ st.sHat = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.xCurr i)) :
    TauCeti.finiteMean ℝ (katyushaXSHatNext P τ M st) =
      (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (katyushaXXNext P τ M st i) := by
  have := P.hW_gm
  rw [katyushaXSHatNext, finiteMean_fastMix]
  have h1 : TauCeti.finiteMean ℝ (WithLp.toLp 2 fun i ↦ st.sHat i +
        localGrad P i (katyushaXXNext P τ M st i) - localGrad P i (st.xCurr i)) =
      TauCeti.finiteMean ℝ st.sHat +
        (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (katyushaXXNext P τ M st i) -
        (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.xCurr i) := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_add, smul_sub]
  rw [h1, hs]
  abel

/-- Mean identity for `q^{k+1}` (`appendix.tex:566`). -/
theorem finiteMean_katyushaXQNext (P : ProblemSpec H m n) (η α : ℝ) (M t₀ : ℕ)
    (qCurr xNext yNext : PiLp 2 fun _ : Fin m ↦ H) :
    TauCeti.finiteMean ℝ (fastMix P.W P.hW_gm.isHermitian
        (katyushaXQArg P η α t₀ qCurr xNext yNext) M) =
      (α⁻¹ + totalStrong P / 4)⁻¹ •
        (α⁻¹ • TauCeti.finiteMean ℝ qCurr +
          (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) • TauCeti.finiteMean ℝ yNext -
          ((t₀ : ℝ) * η)⁻¹ • TauCeti.finiteMean ℝ xNext) := by
  have := P.hW_gm
  rw [finiteMean_fastMix, katyushaXQArg_def, TauCeti.finiteMean_eq_inv_smul_sum,
    TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum,
    TauCeti.finiteMean_eq_inv_smul_sum]
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.smul_sum, smul_sub, smul_add,
    smul_comm (Fintype.card (Fin m) : ℝ)⁻¹]

/-- `KatyushaXMeanInvariant` holds at every epoch `K : ℕ` and sample tape `ξ`. -/
theorem katyushaXTrace_invariant (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (τ α : ℝ) (M b t₀ : ℕ) (x0 : H) (K : ℕ) (ξ : Fin K → EpochSample m b n) :
    KatyushaXMeanInvariant P τ (katyushaXTrace P η hη τ α M b t₀ x0 K ξ) := by
  induction K with
  | zero =>
    refine ⟨?_, ?_⟩
    · change TauCeti.finiteMean ℝ (WithLp.toLp 2 fun _ : Fin m ↦ globalGrad P x0) =
        (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i x0
      rw [finiteMean_const_lp P.hm, globalGrad_def]
      simp_rw [← localGrad_def]
    · change TauCeti.finiteMean ℝ (WithLp.toLp 2 fun _ : Fin m ↦ x0) =
        τ • TauCeti.finiteMean ℝ (WithLp.toLp 2 fun _ : Fin m ↦ x0) +
          (1 - τ) • TauCeti.finiteMean ℝ (WithLp.toLp 2 fun _ : Fin m ↦ x0)
      rw [finiteMean_const_lp P.hm, ← add_smul, add_sub_cancel, one_smul]
  | succ K ih =>
    have ih' := ih (fun j ↦ ξ j.castSucc)
    exact ⟨finiteMean_katyushaXSHatNext P τ M _ ih'.1, finiteMean_katyushaXXNext P τ M _⟩

/-- Mirror-descent optimality (`appendix.tex:561-563`): `q̄^{k+1}` globally minimizes
`q ↦ (2 α)⁻¹ ‖q - q̄^k‖² + ⟪Ḡ, q⟫ + (σ / 8) ‖q - ȳ^{k+1}‖²`, where
`Ḡ = (t₀ η)⁻¹ • (x̄^{k+1} - ȳ^{k+1})`. -/
theorem katyushaX_qBar_isMin (P : ProblemSpec H m n) {η α : ℝ} (hα : 0 < α)
    {M t₀ : ℕ} (ht₀ : 1 ≤ t₀) (qCurr xNext yNext : PiLp 2 fun _ : Fin m ↦ H) :
    let qBar := TauCeti.finiteMean ℝ qCurr
    let xBarNext := TauCeti.finiteMean ℝ xNext
    let yBarNext := TauCeti.finiteMean ℝ yNext
    let GBar := ((t₀ : ℝ) * η)⁻¹ • (xBarNext - yBarNext)
    let qBarNext := TauCeti.finiteMean ℝ (fastMix P.W P.hW_gm.isHermitian
      (katyushaXQArg P η α t₀ qCurr xNext yNext) M)
    let obj : H → ℝ := fun q ↦ (2 * α)⁻¹ * ‖q - qBar‖ ^ 2 + ⟪GBar, q⟫ +
      (totalStrong P / 8) * ‖q - yBarNext‖ ^ 2
    IsMinOn obj univ qBarNext := by
  intro qBar xBarNext yBarNext GBar qBarNext obj
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hD_pos : 0 < α⁻¹ + totalStrong P / 4 := by positivity
  have hqBarNext : qBarNext = (α⁻¹ + totalStrong P / 4)⁻¹ •
      (α⁻¹ • qBar + (totalStrong P / 4) • yBarNext - GBar) := by
    dsimp only [qBarNext, qBar, xBarNext, yBarNext, GBar]
    rw [finiteMean_katyushaXQNext P η α M t₀ qCurr xNext yNext]
    congr 1
    simp only [add_smul, smul_sub]
    abel
  have hlin : α⁻¹ • (qBarNext - qBar) + (totalStrong P / 4) • (qBarNext - yBarNext) + GBar = 0 := by
    have hsm := congrArg ((α⁻¹ + totalStrong P / 4) • ·) hqBarNext
    rw [smul_smul, mul_inv_cancel₀ hD_pos.ne', one_smul, add_smul] at hsm
    rw [smul_sub, smul_sub,
      show α⁻¹ • qBarNext - α⁻¹ • qBar +
          ((totalStrong P / 4) • qBarNext - (totalStrong P / 4) • yBarNext) + GBar =
        (α⁻¹ • qBarNext + (totalStrong P / 4) • qBarNext) -
          (α⁻¹ • qBar + (totalStrong P / 4) • yBarNext - GBar) by abel,
      hsm, sub_self]
  intro q _
  change obj qBarNext ≤ obj q
  dsimp only [obj]
  have hid1 : ‖q - qBar‖ ^ 2 - ‖qBarNext - qBar‖ ^ 2 =
      ‖q - qBarNext‖ ^ 2 + 2 * ⟪qBarNext - qBar, q - qBarNext⟫ := by
    rw [show q - qBar = (qBarNext - qBar) + (q - qBarNext) by abel, norm_add_sq_real]; ring
  have hid2 : ‖q - yBarNext‖ ^ 2 - ‖qBarNext - yBarNext‖ ^ 2 =
      ‖q - qBarNext‖ ^ 2 + 2 * ⟪qBarNext - yBarNext, q - qBarNext⟫ := by
    rw [show q - yBarNext = (qBarNext - yBarNext) + (q - qBarNext) by abel, norm_add_sq_real]
    ring
  have hzero : ⟪α⁻¹ • (qBarNext - qBar) + (totalStrong P / 4) • (qBarNext - yBarNext) + GBar,
      q - qBarNext⟫ = 0 := by
    rw [hlin, inner_zero_left]
  simp only [inner_add_left, real_inner_smul_left] at hzero
  have hd1 : (2 * α)⁻¹ * ‖q - qBar‖ ^ 2 - (2 * α)⁻¹ * ‖qBarNext - qBar‖ ^ 2 =
      (2 * α)⁻¹ * ‖q - qBarNext‖ ^ 2 + α⁻¹ * ⟪qBarNext - qBar, q - qBarNext⟫ := by
    rw [← mul_sub, hid1, mul_add, ← mul_assoc,
      show (2 * α)⁻¹ * 2 = α⁻¹ by field_simp [hα.ne']]
  have hd2 : (totalStrong P / 8) * ‖q - yBarNext‖ ^ 2 -
        (totalStrong P / 8) * ‖qBarNext - yBarNext‖ ^ 2 =
      (totalStrong P / 8) * ‖q - qBarNext‖ ^ 2 +
        (totalStrong P / 4) * ⟪qBarNext - yBarNext, q - qBarNext⟫ := by
    rw [← mul_sub, hid2, mul_add, ← mul_assoc,
      show (totalStrong P / 8) * 2 = totalStrong P / 4 by ring]
  have h3 : ⟪GBar, q⟫ - ⟪GBar, qBarNext⟫ = ⟪GBar, q - qBarNext⟫ := (inner_sub_right _ _ _).symm
  have hnn : 0 ≤ (2 * α)⁻¹ * ‖q - qBarNext‖ ^ 2 + (totalStrong P / 8) * ‖q - qBarNext‖ ^ 2 := by
    positivity
  linarith

/-- Pointwise mirror-descent polarization inequality (`appendix.tex:907-912`): for any `u : H`,
`α * ⟪q̄^k - u, Ḡ⟫ - (α σ / 8) ‖u - ȳ^{k+1}‖² ≤ (α² / 2) ‖Ḡ‖² + (1 / 2) ‖u - q̄^k‖² -`
`((1 + α σ / 4) / 2) ‖u - q̄^{k+1}‖²`. -/
theorem katyushaX_qBar_inner_le (P : ProblemSpec H m n) {η α : ℝ} (hα : 0 < α)
    {M t₀ : ℕ} (ht₀ : 1 ≤ t₀) (qCurr xNext yNext : PiLp 2 fun _ : Fin m ↦ H) (u : H) :
    let qBar := TauCeti.finiteMean ℝ qCurr
    let xBarNext := TauCeti.finiteMean ℝ xNext
    let yBarNext := TauCeti.finiteMean ℝ yNext
    let GBar := ((t₀ : ℝ) * η)⁻¹ • (xBarNext - yBarNext)
    let qBarNext := TauCeti.finiteMean ℝ (fastMix P.W P.hW_gm.isHermitian
      (katyushaXQArg P η α t₀ qCurr xNext yNext) M)
    α * ⟪qBar - u, GBar⟫ - (α * totalStrong P / 8) * ‖u - yBarNext‖ ^ 2 ≤
      (α ^ 2 / 2) * ‖GBar‖ ^ 2 + (1 / 2 : ℝ) * ‖u - qBar‖ ^ 2 -
        ((1 + α * totalStrong P / 4) / 2) * ‖u - qBarNext‖ ^ 2 := by
  intro qBar xBarNext yBarNext GBar qBarNext
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hD_pos : 0 < α⁻¹ + totalStrong P / 4 := by positivity
  have hqBarNext : qBarNext = (α⁻¹ + totalStrong P / 4)⁻¹ •
      (α⁻¹ • qBar + (totalStrong P / 4) • yBarNext - GBar) := by
    dsimp only [qBarNext, qBar, xBarNext, yBarNext, GBar]
    rw [finiteMean_katyushaXQNext P η α M t₀ qCurr xNext yNext]
    congr 1
    simp only [add_smul, smul_sub]
    abel
  have hGBar : GBar = α⁻¹ • (qBar - qBarNext) + (totalStrong P / 4) • (yBarNext - qBarNext) := by
    have hsm := congrArg ((α⁻¹ + totalStrong P / 4) • ·) hqBarNext
    rw [smul_smul, mul_inv_cancel₀ hD_pos.ne', one_smul] at hsm
    rw [add_smul] at hsm
    rw [smul_sub, smul_sub]
    have heq : GBar = α⁻¹ • qBar + (totalStrong P / 4) • yBarNext -
        (α⁻¹ • qBarNext + (totalStrong P / 4) • qBarNext) := by rw [hsm]; abel
    rw [heq]
    abel
  have hsplit : α * ⟪qBar - u, GBar⟫ =
      α * ⟪qBar - qBarNext, GBar⟫ + α * ⟪qBarNext - u, GBar⟫ := by
    rw [show qBar - u = (qBar - qBarNext) + (qBarNext - u) by abel, inner_add_left, mul_add]
  have hqnext : α * ⟪qBarNext - u, GBar⟫ =
      ⟪qBarNext - u, qBar - qBarNext⟫ +
        (α * totalStrong P / 4) * ⟪qBarNext - u, yBarNext - qBarNext⟫ := by
    conv_lhs => rw [hGBar]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, mul_add, ← mul_assoc,
      mul_inv_cancel₀ hα.ne', one_mul]
    ring
  have hp1 : ⟪qBarNext - u, qBar - qBarNext⟫ =
      (1 / 2 : ℝ) * ‖u - qBar‖ ^ 2 - (1 / 2 : ℝ) * ‖u - qBarNext‖ ^ 2 -
        (1 / 2 : ℝ) * ‖qBar - qBarNext‖ ^ 2 := by
    rw [show u - qBar = (u - qBarNext) - (qBar - qBarNext) by abel,
      norm_sub_sq_real, show u - qBarNext = -(qBarNext - u) by abel, inner_neg_left]
    ring
  have hp2 : (α * totalStrong P / 4) * ⟪qBarNext - u, yBarNext - qBarNext⟫ =
      (α * totalStrong P / 8) * ‖u - yBarNext‖ ^ 2 -
        (α * totalStrong P / 8) * ‖u - qBarNext‖ ^ 2 -
        (α * totalStrong P / 8) * ‖yBarNext - qBarNext‖ ^ 2 := by
    have hp : 2 * ⟪qBarNext - u, yBarNext - qBarNext⟫ =
        ‖u - yBarNext‖ ^ 2 - ‖u - qBarNext‖ ^ 2 - ‖yBarNext - qBarNext‖ ^ 2 := by
      rw [show u - yBarNext = (u - qBarNext) - (yBarNext - qBarNext) by abel,
        norm_sub_sq_real, show u - qBarNext = -(qBarNext - u) by abel, inner_neg_left]
      ring
    rw [show (α * totalStrong P / 4) * ⟪qBarNext - u, yBarNext - qBarNext⟫ =
      (α * totalStrong P / 8) * (2 * ⟪qBarNext - u, yBarNext - qBarNext⟫) by ring, hp]
    ring
  have hyoung : α * ⟪qBar - qBarNext, GBar⟫ - (1 / 2 : ℝ) * ‖qBar - qBarNext‖ ^ 2 ≤
      (α ^ 2 / 2) * ‖GBar‖ ^ 2 := by
    have hcs := real_inner_le_norm (qBar - qBarNext) GBar
    have hsq : 0 ≤ (‖qBar - qBarNext‖ - α * ‖GBar‖) ^ 2 := sq_nonneg _
    nlinarith
  have hdrop : 0 ≤ (α * totalStrong P / 8) * ‖yBarNext - qBarNext‖ ^ 2 := by positivity
  have hcomb : ((1 + α * totalStrong P / 4) / 2) * ‖u - qBarNext‖ ^ 2 =
      (1 / 2 : ℝ) * ‖u - qBarNext‖ ^ 2 + (α * totalStrong P / 8) * ‖u - qBarNext‖ ^ 2 := by ring
  linarith

/-- **Lemma (`appendix.tex:570`, `x_recur_lemma`)**: bounds `‖x^{k+1} - x^k‖²` via consensus
errors, `‖q̄^k - x*‖²`, `‖q̄^{k-1} - x*‖²`, `F(ȳ^k) - F(x*)`, and `F(ȳ^{k-1}) - F(x*)`. -/
theorem x_recur_lemma (P : ProblemSpec H m n) {τ : ℝ} (M : ℕ) (st : KatyushaXState H m)
    (hxMean : TauCeti.finiteMean ℝ st.xCurr =
      τ • TauCeti.finiteMean ℝ st.qPrev + (1 - τ) • TauCeti.finiteMean ℝ st.yPrev)
    {xStar : H} (hxStar : IsMinOn (compObj P) univ xStar) :
    let xNext := katyushaXXNext P τ M st
    let xBar := TauCeti.finiteMean ℝ st.xCurr
    let xBarNext := TauCeti.finiteMean ℝ xNext
    let yBar := TauCeti.finiteMean ℝ st.yCurr
    let yBarPrev := TauCeti.finiteMean ℝ st.yPrev
    let qBar := TauCeti.finiteMean ℝ st.qCurr
    let qBarPrev := TauCeti.finiteMean ℝ st.qPrev
    ‖xNext - st.xCurr‖ ^ 2 ≤
      3 * ‖xNext - WithLp.toLp 2 (fun _ : Fin m ↦ xBarNext)‖ ^ 2 +
        3 * ‖st.xCurr - WithLp.toLp 2 (fun _ : Fin m ↦ xBar)‖ ^ 2 +
        12 * m * τ ^ 2 * ‖qBar - xStar‖ ^ 2 +
        24 * m * (1 - τ) ^ 2 / totalStrong P * (compObj P yBar - compObj P xStar) +
        12 * m * τ ^ 2 * ‖qBarPrev - xStar‖ ^ 2 +
        24 * m * (1 - τ) ^ 2 / totalStrong P * (compObj P yBarPrev - compObj P xStar) := by
  intro xNext xBar xBarNext yBar yBarPrev qBar qBarPrev
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have hadd3 : ∀ a b c : PiLp 2 (fun _ : Fin m ↦ H),
      ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := fun a b c ↦ by
    have h := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
  have hadd2 : ∀ a b : H, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b ↦ by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hsplit : xNext - st.xCurr =
      (xNext - WithLp.toLp 2 (fun _ : Fin m ↦ xBarNext)) +
        (WithLp.toLp 2 (fun _ : Fin m ↦ xBar) - st.xCurr) +
        (WithLp.toLp 2 (fun _ : Fin m ↦ xBarNext) - WithLp.toLp 2 (fun _ : Fin m ↦ xBar)) := by
    abel
  have h3 := hadd3 (xNext - WithLp.toLp 2 (fun _ : Fin m ↦ xBarNext))
    (WithLp.toLp 2 (fun _ : Fin m ↦ xBar) - st.xCurr)
    (WithLp.toLp 2 (fun _ : Fin m ↦ xBarNext) - WithLp.toLp 2 (fun _ : Fin m ↦ xBar))
  rw [← hsplit, norm_sub_rev (WithLp.toLp 2 (fun _ : Fin m ↦ xBar)) st.xCurr] at h3
  have hm_norm : ‖WithLp.toLp 2 (fun _ : Fin m ↦ xBarNext) -
        WithLp.toLp 2 (fun _ : Fin m ↦ xBar)‖ ^ 2 =
      (m : ℝ) * ‖xBarNext - xBar‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiff_bar : ‖xBarNext - xBar‖ ^ 2 ≤
      2 * ‖xBarNext - xStar‖ ^ 2 + 2 * ‖xBar - xStar‖ ^ 2 := by
    rw [show xBarNext - xBar = (xBarNext - xStar) + (xStar - xBar) by abel]
    simpa only [norm_sub_rev xStar xBar] using hadd2 (xBarNext - xStar) (xStar - xBar)
  have hF_strong := compObj_strongConvex P
  have hy_bound : ∀ y : H,
      ‖y - xStar‖ ^ 2 ≤ (2 / totalStrong P) * (compObj P y - compObj P xStar) := fun y ↦ by
    have hs := hF_strong.half_mul_norm_sub_sq_le_of_isMin hxStar y
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 / totalStrong P)
    rwa [← mul_assoc, div_mul_div_comm, mul_comm 2 (totalStrong P),
      div_self (by positivity), one_mul] at hm
  have hxNext_bound : ‖xBarNext - xStar‖ ^ 2 ≤
      2 * τ ^ 2 * ‖qBar - xStar‖ ^ 2 +
        4 * (1 - τ) ^ 2 / totalStrong P * (compObj P yBar - compObj P xStar) := by
    have hx_eq : xBarNext = τ • qBar + (1 - τ) • yBar := finiteMean_katyushaXXNext P τ M st
    have hsub : xBarNext - xStar = τ • (qBar - xStar) + (1 - τ) • (yBar - xStar) := by
      rw [hx_eq, smul_sub, smul_sub]
      have h1 : xStar = τ • xStar + (1 - τ) • xStar := by
        rw [← add_smul, add_sub_cancel, one_smul]
      conv_lhs => rhs; rw [h1]
      abel
    have h2 := hadd2 (τ • (qBar - xStar)) ((1 - τ) • (yBar - xStar))
    rw [← hsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs] at h2
    have hy := mul_le_mul_of_nonneg_left (hy_bound yBar)
      (by positivity : 0 ≤ 2 * (1 - τ) ^ 2)
    linarith [h2, hy, show 2 * (1 - τ) ^ 2 * ((2 / totalStrong P) *
      (compObj P yBar - compObj P xStar)) =
      4 * (1 - τ) ^ 2 / totalStrong P * (compObj P yBar - compObj P xStar) by ring]
  have hxCurr_bound : ‖xBar - xStar‖ ^ 2 ≤
      2 * τ ^ 2 * ‖qBarPrev - xStar‖ ^ 2 +
        4 * (1 - τ) ^ 2 / totalStrong P * (compObj P yBarPrev - compObj P xStar) := by
    have hsub : xBar - xStar = τ • (qBarPrev - xStar) + (1 - τ) • (yBarPrev - xStar) := by
      dsimp only [xBar, qBarPrev, yBarPrev]
      rw [hxMean, smul_sub, smul_sub]
      have h1 : xStar = τ • xStar + (1 - τ) • xStar := by
        rw [← add_smul, add_sub_cancel, one_smul]
      conv_lhs => rhs; rw [h1]
      abel
    have h2 := hadd2 (τ • (qBarPrev - xStar)) ((1 - τ) • (yBarPrev - xStar))
    rw [← hsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs] at h2
    have hy := mul_le_mul_of_nonneg_left (hy_bound yBarPrev)
      (by positivity : 0 ≤ 2 * (1 - τ) ^ 2)
    linarith [h2, hy, show 2 * (1 - τ) ^ 2 * ((2 / totalStrong P) *
      (compObj P yBarPrev - compObj P xStar)) =
      4 * (1 - τ) ^ 2 / totalStrong P * (compObj P yBarPrev - compObj P xStar) by ring]
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 := mul_le_mul_of_nonneg_left hdiff_bar (by positivity : 0 ≤ 3 * (m : ℝ))
  have h2 := mul_le_mul_of_nonneg_left hxNext_bound (by positivity : 0 ≤ 6 * (m : ℝ))
  have h3' := mul_le_mul_of_nonneg_left hxCurr_bound (by positivity : 0 ≤ 6 * (m : ℝ))
  rw [hm_norm] at h3
  rw [mul_add, ← mul_assoc] at h1
  rw [mul_add, show 6 * (m : ℝ) * (2 * τ ^ 2 * ‖qBar - xStar‖ ^ 2) =
      12 * m * τ ^ 2 * ‖qBar - xStar‖ ^ 2 by ring,
    show 6 * (m : ℝ) * (4 * (1 - τ) ^ 2 / totalStrong P * (compObj P yBar - compObj P xStar)) =
      24 * m * (1 - τ) ^ 2 / totalStrong P * (compObj P yBar - compObj P xStar) by ring] at h2
  rw [mul_add, show 6 * (m : ℝ) * (2 * τ ^ 2 * ‖qBarPrev - xStar‖ ^ 2) =
      12 * m * τ ^ 2 * ‖qBarPrev - xStar‖ ^ 2 by ring,
    show 6 * (m : ℝ) * (4 * (1 - τ) ^ 2 / totalStrong P *
        (compObj P yBarPrev - compObj P xStar)) =
      24 * m * (1 - τ) ^ 2 / totalStrong P * (compObj P yBarPrev - compObj P xStar) by ring] at h3'
  linarith [h3, h1, h2, h3',
    show (3 * (m : ℝ)) * ‖xBarNext - xBar‖ ^ 2 = 3 * ((m : ℝ) * ‖xBarNext - xBar‖ ^ 2) by ring,
    show 3 * (m : ℝ) * (2 * ‖xBarNext - xStar‖ ^ 2) = 6 * m * ‖xBarNext - xStar‖ ^ 2 by ring,
    show 3 * (m : ℝ) * (2 * ‖xBar - xStar‖ ^ 2) = 6 * m * ‖xBar - xStar‖ ^ 2 by ring]

end KatyushaXMeansAndRecurrences

section KatyushaXConsensus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

/-- Consensus error `‖x^k - 1 x̄^k‖²`. -/
def kxXCons (st : KatyushaXState H m) : ℝ :=
  ‖st.xCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.xCurr)‖ ^ 2

theorem kxXCons_def (st : KatyushaXState H m) :
    kxXCons st =
      ‖st.xCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.xCurr)‖ ^ 2 := by rfl

/-- Consensus error `‖y^k - 1 ȳ^k‖²`. -/
def kxYCons (st : KatyushaXState H m) : ℝ :=
  ‖st.yCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.yCurr)‖ ^ 2

theorem kxYCons_def (st : KatyushaXState H m) :
    kxYCons st =
      ‖st.yCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.yCurr)‖ ^ 2 := by rfl

/-- Consensus error `‖q^k - 1 q̄^k‖²`. -/
def kxQCons (st : KatyushaXState H m) : ℝ :=
  ‖st.qCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.qCurr)‖ ^ 2

theorem kxQCons_def (st : KatyushaXState H m) :
    kxQCons st =
      ‖st.qCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.qCurr)‖ ^ 2 := by rfl

/-- Gradient-tracking consensus error `‖sHat^k - 1 s̄Hat^k‖²`. -/
def kxSCons (st : KatyushaXState H m) : ℝ :=
  ‖st.sHat - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.sHat)‖ ^ 2

theorem kxSCons_def (st : KatyushaXState H m) :
    kxSCons st =
      ‖st.sHat - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.sHat)‖ ^ 2 := by rfl

/-- Scalar `ℓ₁` norm of the outer consensus vector `z_{out}^k`:
`‖x^k - 1 x̄^k‖² + ‖y^k - 1 ȳ^k‖² + ‖q^k - 1 q̄^k‖² + η² ‖sHat^k - 1 s̄Hat^k‖²`. -/
def kxZOut (η : ℝ) (st : KatyushaXState H m) : ℝ :=
  kxXCons st + kxYCons st + kxQCons st + η ^ 2 * kxSCons st

theorem kxZOut_def (η : ℝ) (st : KatyushaXState H m) :
    kxZOut η st = kxXCons st + kxYCons st + kxQCons st + η ^ 2 * kxSCons st := by rfl

theorem kxXCons_nonneg (st : KatyushaXState H m) : 0 ≤ kxXCons st := sq_nonneg _
theorem kxYCons_nonneg (st : KatyushaXState H m) : 0 ≤ kxYCons st := sq_nonneg _
theorem kxQCons_nonneg (st : KatyushaXState H m) : 0 ≤ kxQCons st := sq_nonneg _
theorem kxSCons_nonneg (st : KatyushaXState H m) : 0 ≤ kxSCons st := sq_nonneg _

theorem kxZOut_nonneg (η : ℝ) (st : KatyushaXState H m) : 0 ≤ kxZOut η st := by
  have := kxXCons_nonneg st; have := kxYCons_nonneg st; have := kxQCons_nonneg st
  have := kxSCons_nonneg st; have := sq_nonneg η
  dsimp only [kxZOut]; positivity

/-- At `k = 0`, all consensus errors vanish (`kxZOut η (katyushaXInitState P x0) = 0`). -/
theorem kxZOut_init (P : ProblemSpec H m n) (η : ℝ) (x0 : H) :
    kxZOut η (katyushaXInitState P x0) = 0 := by
  have hzero : ∀ z : H, ‖WithLp.toLp 2 (fun _ : Fin m ↦ z) -
      WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (WithLp.toLp 2 fun _ : Fin m ↦ z))‖ ^ 2
      = 0 := fun z ↦ by
    rw [finiteMean_const_lp P.hm, sub_self, norm_zero, sq, mul_zero]
  simp [kxZOut, kxXCons, kxYCons, kxQCons, kxSCons, katyushaXInitState, hzero]

private lemma norm_sub_mean_sq_le (y : PiLp 2 fun _ : Fin m ↦ H) :
    ‖y - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ y)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set yBar := TauCeti.finiteMean ℝ y
  have horth : ⟪y - WithLp.toLp 2 (fun _ : Fin m ↦ yBar),
      WithLp.toLp 2 (fun _ : Fin m ↦ yBar)⟫ = 0 := by
    rw [PiLp.inner_apply]; simp only [PiLp.sub_apply]
    rw [← sum_inner, TauCeti.sum_sub_finiteMean y, inner_zero_left]
  conv_rhs => rw [show y = (y - WithLp.toLp 2 (fun _ : Fin m ↦ yBar)) +
    WithLp.toLp 2 (fun _ : Fin m ↦ yBar) by abel]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖WithLp.toLp 2 (fun _ : Fin m ↦ yBar)‖]

private lemma norm_add_two_sq {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_add_three_sq {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

private lemma norm_inv_card_sum_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 0 < k) (f : Fin k → E) :
    ‖(k : ℝ)⁻¹ • ∑ i : Fin k, f i‖ ^ 2 ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, ‖f i‖ ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), mul_pow]
  have h1 := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ f) 2).trans
    (by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin k ↦ ‖f i‖))
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg ((k : ℝ)⁻¹))).trans_eq
    (by field_simp [hk_pos.ne'])

/-- **Consensus bound for `x^{k+1}` (`appendix.tex:608`, `consensus_error_outer_loop`)**. -/
theorem katyushaXXNext_consensus_sq_le (P : ProblemSpec H m n) (τ : ℝ) (M : ℕ)
    (st : KatyushaXState H m) :
    let ρ := fastMixRate P.hW_gm M
    let xNext := katyushaXXNext P τ M st
    ‖xNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ xNext)‖ ^ 2 ≤
      2 * ρ ^ 2 * τ ^ 2 * kxQCons st + 2 * ρ ^ 2 * (1 - τ) ^ 2 * kxYCons st := by
  intro ρ xNext
  have := P.hW_gm
  set arg := τ • st.qCurr + (1 - τ) • st.yCurr
  have hmean : TauCeti.finiteMean ℝ xNext = TauCeti.finiteMean ℝ arg :=
    finiteMean_fastMix P.hW_gm.isHermitian arg M
  have hmix : ‖xNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ xNext)‖ ^ 2 ≤
      ρ ^ 2 * ‖arg - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ arg)‖ ^ 2 := by
    rw [hmean]
    exact norm_fastMix_sub_mean_sq_le P.hW_gm P.hm arg M
  have harg_mean : TauCeti.finiteMean ℝ arg =
      τ • TauCeti.finiteMean ℝ st.qCurr + (1 - τ) • TauCeti.finiteMean ℝ st.yCurr := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum,
      TauCeti.finiteMean_eq_inv_smul_sum]
    simp only [arg, PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
      smul_add, smul_comm (Fintype.card (Fin m) : ℝ)⁻¹]
  have hdiff : arg - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ arg) =
      τ • (st.qCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.qCurr)) +
        (1 - τ) • (st.yCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.yCurr)) := by
    rw [harg_mean]
    ext i
    simp [arg, smul_sub]
    abel
  have h2 := norm_add_two_sq
    (τ • (st.qCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.qCurr)))
    ((1 - τ) • (st.yCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.yCurr)))
  rw [← hdiff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs] at h2
  have h2' : ‖arg - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ arg)‖ ^ 2 ≤
      2 * τ ^ 2 * kxQCons st + 2 * (1 - τ) ^ 2 * kxYCons st :=
    h2.trans_eq (by dsimp only [kxQCons, kxYCons]; ring)
  calc ‖xNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ xNext)‖ ^ 2
      ≤ ρ ^ 2 * ‖arg - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ arg)‖ ^ 2 := hmix
    _ ≤ ρ ^ 2 * (2 * τ ^ 2 * kxQCons st + 2 * (1 - τ) ^ 2 * kxYCons st) :=
        mul_le_mul_of_nonneg_left h2' (sq_nonneg ρ)
    _ = 2 * ρ ^ 2 * τ ^ 2 * kxQCons st + 2 * ρ ^ 2 * (1 - τ) ^ 2 * kxYCons st := by ring

/-- **Consensus bound for `sHat^{k+1}` (`appendix.tex:638`, repaired with `P.ℓ₂ ^ 2` off
consensus and `P.ℓ₁ * P.ℓ₂` on the mean displacement `x̄^{k+1} - x̄^k`)**. -/
theorem katyushaXSHatNext_consensus_sq_le (P : ProblemSpec H m n) (τ : ℝ) (M : ℕ)
    (st : KatyushaXState H m) :
    let ρ := fastMixRate P.hW_gm M
    let xNext := katyushaXXNext P τ M st
    let sNext := katyushaXSHatNext P τ M st
    let xConsNext := ‖xNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ xNext)‖ ^ 2
    let xDisp := ‖TauCeti.finiteMean ℝ xNext - TauCeti.finiteMean ℝ st.xCurr‖ ^ 2
    ‖sNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sNext)‖ ^ 2 ≤
      2 * ρ ^ 2 * kxSCons st + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * xConsNext +
        6 * ρ ^ 2 * P.ℓ₂ ^ 2 * kxXCons st + 6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * xDisp := by
  intro ρ xNext sNext xConsNext xDisp
  have := P.hW_gm
  have : Nonempty (Fin m) := ⟨⟨0, P.hm⟩⟩
  set ν : PiLp 2 fun _ : Fin m ↦ H :=
    WithLp.toLp 2 fun i ↦ st.sHat i + localGrad P i (xNext i) - localGrad P i (st.xCurr i)
  have hmix : ‖sNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sNext)‖ ^ 2 ≤
      ρ ^ 2 * ‖ν - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ ν)‖ ^ 2 := by
    rw [show TauCeti.finiteMean ℝ sNext = TauCeti.finiteMean ℝ ν from
      finiteMean_fastMix P.hW_gm.isHermitian ν M]
    exact norm_fastMix_sub_mean_sq_le P.hW_gm P.hm ν M
  set sBar := TauCeti.finiteMean ℝ st.sHat
  set d : PiLp 2 fun _ : Fin m ↦ H :=
    WithLp.toLp 2 fun i ↦ localGrad P i (xNext i) - localGrad P i (st.xCurr i)
  set y : PiLp 2 fun _ : Fin m ↦ H :=
    (st.sHat - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)) + d
  have hy_sub : y - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ y) =
      ν - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ ν) := by
    have hmy : TauCeti.finiteMean ℝ y = TauCeti.finiteMean ℝ ν - sBar := by
      rw [show y = WithLp.toLp 2 (fun i ↦ ν i - sBar) by
        ext i; simp only [y, ν, d, PiLp.add_apply, PiLp.sub_apply]; abel]
      exact TauCeti.finiteMean_sub_const ν sBar
    ext i
    rw [PiLp.sub_apply, PiLp.sub_apply, hmy]
    change (st.sHat i - sBar + d i) - (TauCeti.finiteMean ℝ ν - sBar) =
      ν i - TauCeti.finiteMean ℝ ν
    simp only [ν, d]
    abel
  have hν_le : ‖ν - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ ν)‖ ^ 2 ≤
      2 * kxSCons st + 2 * ‖d‖ ^ 2 := by
    rw [← hy_sub]
    exact (norm_sub_mean_sq_le y).trans (norm_add_two_sq _ _)
  set xNextBar := TauCeti.finiteMean ℝ xNext
  set xBar := TauCeti.finiteMean ℝ st.xCurr
  have hd_le : ‖d‖ ^ 2 ≤ 3 * P.ℓ₂ ^ 2 * xConsNext + 3 * P.ℓ₂ ^ 2 * kxXCons st +
      3 * m * P.ℓ₁ * P.ℓ₂ * xDisp := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsplit : ∀ i : Fin m, ‖d i‖ ^ 2 ≤
        3 * (P.ℓ₂ ^ 2 * ‖xNext i - xNextBar‖ ^ 2) +
          3 * ‖localGrad P i xNextBar - localGrad P i xBar‖ ^ 2 +
          3 * (P.ℓ₂ ^ 2 * ‖st.xCurr i - xBar‖ ^ 2) := fun i ↦ by
      rw [show d i = (localGrad P i (xNext i) - localGrad P i xNextBar) +
          (localGrad P i xNextBar - localGrad P i xBar) +
          (localGrad P i xBar - localGrad P i (st.xCurr i)) by dsimp [d]; abel]
      have h3 := norm_add_three_sq (localGrad P i (xNext i) - localGrad P i xNextBar)
        (localGrad P i xNextBar - localGrad P i xBar)
        (localGrad P i xBar - localGrad P i (st.xCurr i))
      have h1 : ‖localGrad P i (xNext i) - localGrad P i xNextBar‖ ^ 2 ≤
          P.ℓ₂ ^ 2 * ‖xNext i - xNextBar‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          (localGrad_norm_sub_le P i (xNext i) xNextBar) 2
      have h2 : ‖localGrad P i xBar - localGrad P i (st.xCurr i)‖ ^ 2 ≤
          P.ℓ₂ ^ 2 * ‖st.xCurr i - xBar‖ ^ 2 := by
        rw [norm_sub_rev (st.xCurr i) xBar]
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          (localGrad_norm_sub_le P i xBar (st.xCurr i)) 2
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsplit i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hmean_grad : ∑ i : Fin m, ‖localGrad P i xNextBar - localGrad P i xBar‖ ^ 2 ≤
        m * P.ℓ₁ * P.ℓ₂ * xDisp := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
      have hpt : ∀ i : Fin m, ‖localGrad P i xNextBar - localGrad P i xBar‖ ^ 2 ≤
          (n : ℝ)⁻¹ * ∑ j : Fin n, ‖P.gComp i j xNextBar - P.gComp i j xBar‖ ^ 2 := fun i ↦ by
        rw [localGrad_def, localGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]
        exact norm_inv_card_sum_sq_le P.hn _
      have havg := mul_le_mul_of_nonneg_left (avg_sq_norm_compGrad_sub_le P xNextBar xBar) hm_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at havg
      linarith [Finset.sum_le_sum (s := Finset.univ) fun (i : Fin m) _ ↦ hpt i, havg,
        show (m : ℝ) * (P.ℓ₁ * P.ℓ₂ * ‖xNextBar - xBar‖ ^ 2) = m * P.ℓ₁ * P.ℓ₂ * xDisp by
          dsimp [xDisp]; ring]
    have hw1 : ∑ i : Fin m, ‖xNext i - xNextBar‖ ^ 2 = xConsNext := by
      simp only [xConsNext, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]; rfl
    have hw2 : ∑ i : Fin m, ‖st.xCurr i - xBar‖ ^ 2 = kxXCons st := by
      simp only [kxXCons, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]; rfl
    rw [hw1, hw2] at hsum
    nlinarith
  have h1 : 2 * kxSCons st + 2 * ‖d‖ ^ 2 ≤ 2 * kxSCons st +
      6 * P.ℓ₂ ^ 2 * xConsNext + 6 * P.ℓ₂ ^ 2 * kxXCons st +
      6 * m * P.ℓ₁ * P.ℓ₂ * xDisp := by linarith [hd_le]
  exact hmix.trans ((mul_le_mul_of_nonneg_left (hν_le.trans h1) (sq_nonneg ρ)).trans_eq (by ring))

/-- **Expected exit consensus bound for `y^{k+1}` (`appendix.tex:625`)** under `epochMeasure`. -/
theorem katyushaXYNext_consensus_sq_le [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ}
    (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (τ α : ℝ) (M : ℕ) {b t₀ : ℕ} (hb : 0 < b)
    (ht₀ : 1 ≤ t₀) {p : unitInterval} (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (st : KatyushaXState H m)
    (hs : TauCeti.finiteMean ℝ st.sHat = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.xCurr i)) :
    let ρ := fastMixRate P.hW_gm M
    let xNext := katyushaXXNext P τ M st
    let sNext := katyushaXSHatNext P τ M st
    let stNext := katyushaXStep P η hη.le τ α M b t₀ st
    let xConsNext := ‖xNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ xNext)‖ ^ 2
    let sConsNext := ‖sNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sNext)‖ ^ 2
    let xBarNext := TauCeti.finiteMean ℝ xNext
    Integrable (fun e ↦ kxYCons (stNext e)) (epochMeasure m b n p) ∧
      Integrable (fun e ↦ ‖TauCeti.finiteMean ℝ (stNext e).yCurr - xBarNext‖ ^ 2)
        (epochMeasure m b n p) ∧
      ∫ e, kxYCons (stNext e) ∂epochMeasure m b n p ≤
        11 * ρ ^ 2 * xConsNext + 8 * ρ ^ 4 * η ^ 2 * sConsNext +
          384 * ρ ^ 4 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m *
            ∫ e, ‖TauCeti.finiteMean ℝ (stNext e).yCurr - xBarNext‖ ^ 2
              ∂epochMeasure m b n p := by
  intro ρ xNext sNext stNext xConsNext sConsNext xBarNext
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hp_pos : 0 < (p : ℝ) := by rw [hp_eq]; positivity
  have hp : p ≠ 0 := fun h ↦ hp_pos.ne' (by simp [h])
  have hp_bound' : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ) := by
    rw [hp_eq]
    exact (mul_le_mul_of_nonneg_right hp_bound (inv_nonneg.mpr ht₀_pos.le)).trans_eq'
      (by field_simp [ht₀_pos.ne'])
  have hmean_mu := finiteMean_katyushaXSHatNext P τ M st hs
  have hint := lemma_inner_integrable P hη hηL M hb xNext sNext sNext rfl hmean_mu hp hp_bound'
    hρ hJρ xBarNext
  have hY_int : Integrable (fun e ↦ kxYCons (stNext e)) (epochMeasure m b n p) := by
    simpa only [kxYCons, stNext, katyushaXStep, ← innerWMean_def] using hint.2.2.2.1
  have hD_int : Integrable (fun e ↦ ‖TauCeti.finiteMean ℝ (stNext e).yCurr - xBarNext‖ ^ 2)
      (epochMeasure m b n p) := by
    simpa only [stNext, katyushaXStep, ← innerWMean_def] using hint.2.2.1
  refine ⟨hY_int, hD_int, ?_⟩
  have hexit := lemma_inner_exit_consensus P hη hηL M hb xNext sNext sNext rfl hmean_mu
    hp hp_bound' hρ hJρ
  simpa only [kxYCons, stNext, katyushaXStep, ← innerWMean_def, xConsNext, sConsNext, xBarNext]
    using hexit

/-- **Consensus bound for `q^{k+1}` (`appendix.tex:612`)** pointwise for any epoch sample `e`. -/
theorem katyushaXQNext_consensus_sq_le (P : ProblemSpec H m n) {η : ℝ}
    (hη : 0 < η) (τ α : ℝ) {M b t₀ : ℕ} (hα : 0 < α) (ht₀ : 1 ≤ t₀) (st : KatyushaXState H m)
    (e : EpochSample m b n) :
    let ρ := fastMixRate P.hW_gm M
    let Dq := α⁻¹ + totalStrong P / 4
    let stNext := katyushaXStep P η hη.le τ α M b t₀ st e
    let xNext := katyushaXXNext P τ M st
    let xConsNext := ‖xNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ xNext)‖ ^ 2
    kxQCons stNext ≤
      (3 * ρ ^ 2 / Dq ^ 2) *
        (α⁻¹ ^ 2 * kxQCons st +
          (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) ^ 2 * kxYCons stNext +
          ((t₀ : ℝ) * η)⁻¹ ^ 2 * xConsNext) := by
  intro ρ Dq stNext xNext xConsNext
  have := P.hW_gm
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hDq_pos : 0 < Dq := by dsimp only [Dq]; positivity
  set yNext := innerWExit P η hη.le M b xNext (katyushaXSHatNext P τ M st)
    (katyushaXSHatNext P τ M st) e
  set arg := katyushaXQArg P η α t₀ st.qCurr xNext yNext
  have hmean : TauCeti.finiteMean ℝ stNext.qCurr = TauCeti.finiteMean ℝ arg :=
    finiteMean_fastMix P.hW_gm.isHermitian arg M
  have hmix : kxQCons stNext ≤
      ρ ^ 2 * ‖arg - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ arg)‖ ^ 2 := by
    dsimp only [kxQCons, stNext, katyushaXStep]
    change ‖fastMix P.W P.hW_gm.isHermitian arg M -
      WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ
        (fastMix P.W P.hW_gm.isHermitian arg M))‖ ^ 2 ≤ _
    rw [show TauCeti.finiteMean ℝ (fastMix P.W P.hW_gm.isHermitian arg M) =
      TauCeti.finiteMean ℝ arg from finiteMean_fastMix P.hW_gm.isHermitian arg M]
    exact norm_fastMix_sub_mean_sq_le P.hW_gm P.hm arg M
  have harg_mean : TauCeti.finiteMean ℝ arg =
      Dq⁻¹ • (α⁻¹ • TauCeti.finiteMean ℝ st.qCurr +
        (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) • TauCeti.finiteMean ℝ yNext -
        ((t₀ : ℝ) * η)⁻¹ • TauCeti.finiteMean ℝ xNext) := by
    dsimp only [arg, katyushaXQArg, Dq]
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum,
      TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum]
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.smul_sum, smul_sub, smul_add,
      smul_comm (Fintype.card (Fin m) : ℝ)⁻¹]
  have hdiff : arg - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ arg) =
      Dq⁻¹ • (α⁻¹ • (st.qCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.qCurr)) +
        (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) •
          (yNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ yNext)) +
        (-((t₀ : ℝ) * η)⁻¹) •
          (xNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ xNext))) := by
    rw [harg_mean]
    ext i
    simp [arg, katyushaXQArg, Dq, smul_sub, smul_add, neg_smul]
    abel
  have h3 := norm_add_three_sq
    (α⁻¹ • (st.qCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.qCurr)))
    ((((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) •
      (yNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ yNext)))
    ((-((t₀ : ℝ) * η)⁻¹) •
      (xNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ xNext)))
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hDq_pos.le), mul_pow,
    ← mul_assoc] at hmix
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), norm_neg, Real.norm_of_nonneg (by positivity),
    mul_pow, mul_pow, mul_pow] at h3
  have hm := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg ρ) (sq_nonneg Dq⁻¹))
  have hc : ρ ^ 2 * Dq⁻¹ ^ 2 *
      (3 * (α⁻¹ ^ 2 *
          ‖st.qCurr - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ st.qCurr)‖ ^ 2) +
        3 * ((((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) ^ 2 *
          ‖yNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ yNext)‖ ^ 2) +
        3 * (((t₀ : ℝ) * η)⁻¹ ^ 2 *
          ‖xNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ xNext)‖ ^ 2)) =
      (3 * ρ ^ 2 / Dq ^ 2) *
        (α⁻¹ ^ 2 * kxQCons st +
          (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) ^ 2 * kxYCons stNext +
          ((t₀ : ℝ) * η)⁻¹ ^ 2 * xConsNext) := by
    dsimp only [kxQCons, kxYCons, stNext, katyushaXStep, yNext, xConsNext, xNext]
    ring_nf
  exact hmix.trans (hm.trans_eq hc)

/-- **One-Step `kxZOut` Contraction Bound** (`appendix.tex:839-852`, repaired):
under `α = t₀ η / (2 τ) = 2 τ / σ`, `0 < τ ≤ 1 / 2`, `40 ρ² ≤ 1`, `128 ρ² η² ℓ₂² ≤ 1`,
`64 ρ² (1 + b + τ⁻⁴) ≤ 1`, and `64 ℓ₁ ℓ₂ t₀ η² ≤ b`,
`𝔼_e[kxZOut η (step e)]` contracts by `1 / 3` up to `(1 / 3) * ρ² * m * b` times the
squared mean displacements. -/
theorem katyushaXZOut_step_le [CompleteSpace H] (P : ProblemSpec H m n) {η τ α : ℝ}
    (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 2)
    (M : ℕ) {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀)
    (hα1 : α = (t₀ : ℝ) * η / (2 * τ)) (hα2 : α = 2 * τ / totalStrong P)
    {p : unitInterval} (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (hρ_tau : 64 * fastMixRate P.hW_gm M ^ 2 * (1 + (b : ℝ) + τ⁻¹ ^ 4) ≤ 1)
    (st : KatyushaXState H m)
    (hs : TauCeti.finiteMean ℝ st.sHat = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.xCurr i)) :
    let ρ := fastMixRate P.hW_gm M
    let stNext := katyushaXStep P η hη.le τ α M b t₀ st
    let xNext := katyushaXXNext P τ M st
    let xBarNext := TauCeti.finiteMean ℝ xNext
    let xBar := TauCeti.finiteMean ℝ st.xCurr
    Integrable (fun e ↦ kxZOut η (stNext e)) (epochMeasure m b n p) ∧
      ∫ e, kxZOut η (stNext e) ∂epochMeasure m b n p ≤
        (1 / 3 : ℝ) * kxZOut η st +
          (1 / 3 : ℝ) * ρ ^ 2 * m * b *
            ((∫ e, ‖TauCeti.finiteMean ℝ (stNext e).yCurr - xBarNext‖ ^ 2
              ∂epochMeasure m b n p) + ‖xBarNext - xBar‖ ^ 2) := by
  intro ρ stNext xNext xBarNext xBar
  have := isProbabilityMeasure_epochMeasure m b P.hn p
  have := measurableSingletonClass_epochSample m b n
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hα_pos : 0 < α := by rw [hα2]; positivity
  have hρ40 : 40 * ρ ^ 2 ≤ 1 := by
    have : 0 ≤ 128 * η ^ 2 * P.ℓ₂ ^ 2 := by positivity
    nlinarith [sq_nonneg ρ]
  have h128 : 128 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 ≤ 1 := by
    have : 0 ≤ 40 * ρ ^ 2 := by positivity
    nlinarith [sq_nonneg ρ]
  have hρ_tau_le : ρ ^ 2 / τ ^ 2 ≤ 1 / 256 := by
    have hτ2 : 4 * τ ^ 2 ≤ 1 := by nlinarith
    have h1 : 64 * ρ ^ 2 * τ⁻¹ ^ 4 ≤ 1 := by
      have : 0 ≤ 1 + (b : ℝ) := by positivity
      nlinarith [sq_nonneg ρ]
    have h2 : ρ ^ 2 / τ ^ 2 = (ρ ^ 2 * τ⁻¹ ^ 4) * τ ^ 2 := by
      field_simp [hτ_pos.ne']
    have h_prod : (ρ ^ 2 * τ⁻¹ ^ 4) * τ ^ 2 ≤ (1 / 64 : ℝ) * (1 / 4 : ℝ) :=
      mul_le_mul (by linarith) (by linarith) (sq_nonneg τ) (by norm_num)
    linarith [h2, h_prod]
  have hxCons := katyushaXXNext_consensus_sq_le P τ M st
  have hsCons := katyushaXSHatNext_consensus_sq_le P τ M st
  have hyCons := katyushaXYNext_consensus_sq_le P hη hηL τ α M hb ht₀ hp_eq hp_bound hρ hJρ st hs
  have hqCons_pt : ∀ e : EpochSample m b n,
      kxQCons (stNext e) ≤
        (3 * ρ ^ 2 / (α⁻¹ + totalStrong P / 4) ^ 2) *
          (α⁻¹ ^ 2 * kxQCons st +
            (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) ^ 2 * kxYCons (stNext e) +
            ((t₀ : ℝ) * η)⁻¹ ^ 2 *
              ‖xNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ xNext)‖ ^ 2) :=
    fun e ↦ katyushaXQNext_consensus_sq_le P hη τ α hα_pos ht₀ (M := M) (b := b) st e
  set xConsNext := ‖xNext - WithLp.toLp 2 (fun _ : Fin m ↦ xBarNext)‖ ^ 2
  set sNext := katyushaXSHatNext P τ M st
  set sConsNext := ‖sNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sNext)‖ ^ 2
  have hq_coeffs : (3 * ρ ^ 2 / (α⁻¹ + totalStrong P / 4) ^ 2) * α⁻¹ ^ 2 ≤ 3 / 40 ∧
      (3 * ρ ^ 2 / (α⁻¹ + totalStrong P / 4) ^ 2) *
          (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) ^ 2 ≤ 3 / 256 ∧
      (3 * ρ ^ 2 / (α⁻¹ + totalStrong P / 4) ^ 2) * ((t₀ : ℝ) * η)⁻¹ ^ 2 ≤ 3 / 1024 := by
    have htη : (t₀ : ℝ) * η = 4 * τ ^ 2 / totalStrong P := by
      have h := hα1.symm.trans hα2
      field_simp [hτ_pos.ne', hσ_pos.ne'] at h ⊢
      linarith
    have hD_pos : 0 < α⁻¹ + totalStrong P / 4 := by positivity
    have hc1 : α⁻¹ / (α⁻¹ + totalStrong P / 4) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) hD_pos.le
    have hc1_sq : (α⁻¹ / (α⁻¹ + totalStrong P / 4)) ^ 2 ≤ 1 :=
      pow_le_one₀ (div_nonneg (inv_nonneg.mpr hα_pos.le) hD_pos.le) hc1
    have hq1 : (3 * ρ ^ 2 / (α⁻¹ + totalStrong P / 4) ^ 2) * α⁻¹ ^ 2 ≤ 3 / 40 := by
      calc (3 * ρ ^ 2 / (α⁻¹ + totalStrong P / 4) ^ 2) * α⁻¹ ^ 2
          = 3 * ρ ^ 2 * (α⁻¹ / (α⁻¹ + totalStrong P / 4)) ^ 2 := by rw [div_pow]; ring
        _ ≤ (3 * (1 / 40 : ℝ)) * 1 :=
            mul_le_mul (by linarith only [hρ40]) hc1_sq (sq_nonneg _) (by norm_num)
        _ = 3 / 40 := by norm_num
    have hc2_eq : (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) / (α⁻¹ + totalStrong P / 4) =
        (1 + τ ^ 2) / (τ * (2 + τ)) := by
      rw [hα2, htη]
      field_simp [hτ_pos.ne', hσ_pos.ne']
      ring
    have hc2 : (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) / (α⁻¹ + totalStrong P / 4) ≤ 1 / τ := by
      rw [hc2_eq, div_le_div_iff₀ (by positivity) hτ_pos]
      nlinarith only [hτ_pos, hτ_le]
    have hc2_sq : ((((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) /
          (α⁻¹ + totalStrong P / 4)) ^ 2 ≤ 1 / τ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hc2 2
      exact h1.trans_eq (by rw [div_pow, one_pow])
    have hq2 : (3 * ρ ^ 2 / (α⁻¹ + totalStrong P / 4) ^ 2) *
          (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) ^ 2 ≤ 3 / 256 := by
      calc (3 * ρ ^ 2 / (α⁻¹ + totalStrong P / 4) ^ 2) *
            (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) ^ 2
          = 3 * ρ ^ 2 * ((((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) /
              (α⁻¹ + totalStrong P / 4)) ^ 2 := by rw [div_pow]; ring
        _ ≤ 3 * ρ ^ 2 * (1 / τ ^ 2) := mul_le_mul_of_nonneg_left hc2_sq (by positivity)
        _ = 3 * (ρ ^ 2 / τ ^ 2) := by ring
        _ ≤ 3 / 256 := by linarith only [hρ_tau_le]
    have hc3_eq : ((t₀ : ℝ) * η)⁻¹ / (α⁻¹ + totalStrong P / 4) = 1 / (τ * (2 + τ)) := by
      rw [hα2, htη]
      field_simp [hτ_pos.ne', hσ_pos.ne']
      ring
    have hc3 : ((t₀ : ℝ) * η)⁻¹ / (α⁻¹ + totalStrong P / 4) ≤ 1 / (2 * τ) := by
      rw [hc3_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hτ_pos]
    have hc3_sq : (((t₀ : ℝ) * η)⁻¹ / (α⁻¹ + totalStrong P / 4)) ^ 2 ≤ 1 / (4 * τ ^ 2) := by
      have h1 := pow_le_pow_left₀ (by positivity) hc3 2
      exact h1.trans_eq (by rw [div_pow, one_pow, mul_pow]; norm_num)
    have hq3 : (3 * ρ ^ 2 / (α⁻¹ + totalStrong P / 4) ^ 2) * ((t₀ : ℝ) * η)⁻¹ ^ 2 ≤ 3 / 1024 := by
      calc (3 * ρ ^ 2 / (α⁻¹ + totalStrong P / 4) ^ 2) * ((t₀ : ℝ) * η)⁻¹ ^ 2
          = 3 * ρ ^ 2 * (((t₀ : ℝ) * η)⁻¹ / (α⁻¹ + totalStrong P / 4)) ^ 2 := by
            rw [div_pow]; ring
        _ ≤ 3 * ρ ^ 2 * (1 / (4 * τ ^ 2)) := mul_le_mul_of_nonneg_left hc3_sq (by positivity)
        _ = (3 / 4 : ℝ) * (ρ ^ 2 / τ ^ 2) := by ring
        _ ≤ 3 / 1024 := by linarith only [hρ_tau_le]
    exact ⟨hq1, hq2, hq3⟩
  have hq_pt_simple : ∀ e : EpochSample m b n,
      kxQCons (stNext e) ≤
        (3 / 40 : ℝ) * kxQCons st + (3 / 256 : ℝ) * kxYCons (stNext e) +
          (3 / 1024 : ℝ) * xConsNext := fun e ↦ by
    have h1 := hqCons_pt e
    change kxQCons (stNext e) ≤
      (3 * ρ ^ 2 / (α⁻¹ + totalStrong P / 4) ^ 2) *
        (α⁻¹ ^ 2 * kxQCons st +
          (((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4) ^ 2 * kxYCons (stNext e) +
          ((t₀ : ℝ) * η)⁻¹ ^ 2 * xConsNext) at h1
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc] at h1
    have ha := mul_le_mul_of_nonneg_right hq_coeffs.1 (kxQCons_nonneg st)
    have hb' := mul_le_mul_of_nonneg_right hq_coeffs.2.1 (kxYCons_nonneg (stNext e))
    have hc' := mul_le_mul_of_nonneg_right hq_coeffs.2.2 (sq_nonneg _ : 0 ≤ xConsNext)
    linarith only [h1, ha, hb', hc']
  have hQ_int : Integrable (fun e ↦ kxQCons (stNext e)) (epochMeasure m b n p) := by
    have hbound_int : Integrable (fun e ↦ (3 / 40 : ℝ) * kxQCons st +
        (3 / 256 : ℝ) * kxYCons (stNext e) + (3 / 1024 : ℝ) * xConsNext)
        (epochMeasure m b n p) :=
      ((integrable_const _).add (hyCons.1.const_mul _)).add (integrable_const _)
    refine hbound_int.mono' (aesm_of_countable _ _) (ae_of_all _ fun e ↦ ?_)
    rw [Real.norm_of_nonneg (kxQCons_nonneg _)]
    exact hq_pt_simple e
  have hZ_int : Integrable (fun e ↦ kxZOut η (stNext e)) (epochMeasure m b n p) := by
    have ha := (((integrable_const xConsNext).add hyCons.1).add hQ_int).add
      (integrable_const (η ^ 2 * sConsNext))
    exact ha.congr (ae_of_all _ fun _ ↦ rfl)
  refine ⟨hZ_int, ?_⟩
  have hZ_eq : ∫ e, kxZOut η (stNext e) ∂epochMeasure m b n p =
      xConsNext + (∫ e, kxYCons (stNext e) ∂epochMeasure m b n p) +
        (∫ e, kxQCons (stNext e) ∂epochMeasure m b n p) + η ^ 2 * sConsNext := by
    have hI1 : Integrable (fun e ↦ xConsNext + kxYCons (stNext e)) (epochMeasure m b n p) :=
      (integrable_const xConsNext).add hyCons.1
    have hI2 : Integrable (fun e ↦ xConsNext + kxYCons (stNext e) + kxQCons (stNext e))
        (epochMeasure m b n p) := hI1.add hQ_int
    have heq_fn : (fun e ↦ kxZOut η (stNext e)) =
        fun e ↦ xConsNext + kxYCons (stNext e) + kxQCons (stNext e) + η ^ 2 * sConsNext := rfl
    rw [heq_fn, integral_add hI2 (integrable_const _), integral_add hI1 hQ_int,
      integral_add (integrable_const _) hyCons.1, integral_const, integral_const, probReal_univ,
      smul_eq_mul, one_mul, smul_eq_mul, one_mul]
  have hQ_int_le : ∫ e, kxQCons (stNext e) ∂epochMeasure m b n p ≤
      (3 / 40 : ℝ) * kxQCons st + (3 / 256 : ℝ) * (∫ e, kxYCons (stNext e) ∂epochMeasure m b n p) +
        (3 / 1024 : ℝ) * xConsNext := by
    have hI1 : Integrable (fun e ↦ (3 / 40 : ℝ) * kxQCons st +
        (3 / 256 : ℝ) * kxYCons (stNext e)) (epochMeasure m b n p) :=
      (integrable_const _).add (hyCons.1.const_mul _)
    have hbound_int : Integrable (fun e ↦ (3 / 40 : ℝ) * kxQCons st +
        (3 / 256 : ℝ) * kxYCons (stNext e) + (3 / 1024 : ℝ) * xConsNext)
        (epochMeasure m b n p) := hI1.add (integrable_const _)
    have hm := integral_mono hQ_int hbound_int hq_pt_simple
    rw [integral_add hI1 (integrable_const _),
      integral_add (integrable_const _) (hyCons.1.const_mul _),
      integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul, smul_eq_mul, one_mul]
      at hm
    have hc : (∫ x, (3 / 256 : ℝ) * kxYCons (stNext x) ∂epochMeasure m b n p) =
        (3 / 256 : ℝ) * ∫ e, kxYCons (stNext e) ∂epochMeasure m b n p :=
      integral_const_mul _ _
    exact hm.trans_eq (by dsimp only [stNext, katyushaXStep] at hc ⊢; rw [hc])
  have hY_le := hyCons.2.2
  dsimp only at hxCons hsCons hY_le
  have hb_bnd : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) := by
    have h1 : 1 ≤ (t₀ : ℝ) := by exact_mod_cast ht₀
    have hnn : 0 ≤ P.ℓ₁ * P.ℓ₂ * η ^ 2 :=
      mul_nonneg (mul_nonneg P.hℓ₁_nonneg P.hℓ₂_pos.le) (sq_nonneg η)
    nlinarith only [hp_bound, h1, hnn]
  have h8ρ4 : 8 * ρ ^ 4 ≤ 1 / 200 := by
    have hsq : ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
    nlinarith only [hρ40, hsq, sq_nonneg ρ]
  have hτ_01 : τ ^ 2 ≤ 1 ∧ (1 - τ) ^ 2 ≤ 1 := by
    constructor <;> nlinarith only [hτ_pos, hτ_le]
  have hxCons_le : xConsNext ≤ 2 * ρ ^ 2 * kxQCons st + 2 * ρ ^ 2 * kxYCons st := by
    have hQ0 := kxQCons_nonneg st
    have hY0 := kxYCons_nonneg st
    have h1 := mul_le_mul_of_nonneg_left hτ_01.1 (by positivity : 0 ≤ 2 * ρ ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hτ_01.2 (by positivity : 0 ≤ 2 * ρ ^ 2)
    have hm1 := mul_le_mul_of_nonneg_right h1 hQ0
    have hm2 := mul_le_mul_of_nonneg_right h2 hY0
    linarith only [hxCons, hm1, hm2,
      show 2 * ρ ^ 2 * τ ^ 2 * kxQCons st = 2 * ρ ^ 2 * τ ^ 2 * kxQCons st by ring,
      show (2 * ρ ^ 2 * 1) * kxQCons st = 2 * ρ ^ 2 * kxQCons st by ring,
      show (2 * ρ ^ 2 * 1) * kxYCons st = 2 * ρ ^ 2 * kxYCons st by ring]
  have hsCons_le : η ^ 2 * sConsNext ≤
      2 * ρ ^ 2 * (η ^ 2 * kxSCons st) + 6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * xConsNext +
        6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * kxXCons st +
        6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * η ^ 2 * ‖xBarNext - xBar‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsCons (sq_nonneg η)
    linarith only [hm, show η ^ 2 * (2 * ρ ^ 2 * kxSCons st + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * xConsNext +
        6 * ρ ^ 2 * P.ℓ₂ ^ 2 * kxXCons st + 6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * ‖xBarNext - xBar‖ ^ 2) =
      2 * ρ ^ 2 * (η ^ 2 * kxSCons st) + 6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * xConsNext +
        6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * kxXCons st +
        6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * η ^ 2 * ‖xBarNext - xBar‖ ^ 2 by ring]
  have hcomb1 : xConsNext + (∫ e, kxYCons (stNext e) ∂epochMeasure m b n p) +
        (∫ e, kxQCons (stNext e) ∂epochMeasure m b n p) + η ^ 2 * sConsNext ≤
      (3 / 40 : ℝ) * kxQCons st + 2 * xConsNext +
        2 * (∫ e, kxYCons (stNext e) ∂epochMeasure m b n p) + η ^ 2 * sConsNext := by
    have hY_nn : 0 ≤ ∫ e, kxYCons (stNext e) ∂epochMeasure m b n p :=
      integral_nonneg fun _ ↦ kxYCons_nonneg _
    have hX_nn : 0 ≤ xConsNext := sq_nonneg _
    linarith only [hQ_int_le, hY_nn, hX_nn]
  have hcomb2 : (3 / 40 : ℝ) * kxQCons st + 2 * xConsNext +
        2 * (∫ e, kxYCons (stNext e) ∂epochMeasure m b n p) + η ^ 2 * sConsNext ≤
      (3 / 40 : ℝ) * kxQCons st + 3 * xConsNext + 2 * (η ^ 2 * sConsNext) +
        768 * ρ ^ 4 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m *
          ∫ e, ‖TauCeti.finiteMean ℝ (stNext e).yCurr - xBarNext‖ ^ 2
            ∂epochMeasure m b n p := by
    have hX_nn : 0 ≤ xConsNext := sq_nonneg _
    have hS_nn : 0 ≤ η ^ 2 * sConsNext := mul_nonneg (sq_nonneg η) (sq_nonneg _)
    have h22 : 22 * ρ ^ 2 ≤ 1 := by linarith only [hρ40]
    have h16 : 2 * (8 * ρ ^ 4) ≤ 1 := by linarith only [h8ρ4]
    have ha := mul_le_mul_of_nonneg_right h22 hX_nn
    have hb'' := mul_le_mul_of_nonneg_right h16 hS_nn
    have hc := mul_le_mul_of_nonneg_left hY_le (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [ha, hb'', hc, show 2 * (11 * ρ ^ 2 * xConsNext +
        8 * ρ ^ 4 * η ^ 2 * sConsNext + 384 * ρ ^ 4 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m *
          ∫ e, ‖TauCeti.finiteMean ℝ (stNext e).yCurr - xBarNext‖ ^ 2 ∂epochMeasure m b n p) =
      (22 * ρ ^ 2) * xConsNext + (2 * (8 * ρ ^ 4)) * (η ^ 2 * sConsNext) +
        768 * ρ ^ 4 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m *
          ∫ e, ‖TauCeti.finiteMean ℝ (stNext e).yCurr - xBarNext‖ ^ 2 ∂epochMeasure m b n p by ring]
  have h6ρ : 6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 ≤ 3 / 64 := by linarith only [h128]
  have hc_d1 : 768 * ρ ^ 4 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m ≤ (1 / 3 : ℝ) * ρ ^ 2 * m * b := by
    have hnn : 0 ≤ ρ ^ 2 * m * (P.ℓ₁ * P.ℓ₂ * η ^ 2) := by
      have hℓ₁ := P.hℓ₁_nonneg; have hℓ₂ := P.hℓ₂_pos.le; positivity
    have h1 : 12 * ρ ^ 2 ≤ 12 / 40 := by linarith only [hρ40]
    have h2 : 12 * ρ ^ 2 * (64 * (ρ ^ 2 * m * (P.ℓ₁ * P.ℓ₂ * η ^ 2))) ≤
        (12 / 40 : ℝ) * (ρ ^ 2 * m * (b : ℝ)) := by
      have ha : 12 * ρ ^ 2 * (64 * (ρ ^ 2 * m * (P.ℓ₁ * P.ℓ₂ * η ^ 2))) ≤
          (12 / 40 : ℝ) * (64 * (ρ ^ 2 * m * (P.ℓ₁ * P.ℓ₂ * η ^ 2))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have hb' : 64 * (ρ ^ 2 * m * (P.ℓ₁ * P.ℓ₂ * η ^ 2)) ≤ ρ ^ 2 * m * (b : ℝ) := by
        calc 64 * (ρ ^ 2 * m * (P.ℓ₁ * P.ℓ₂ * η ^ 2))
            = ρ ^ 2 * m * (64 * P.ℓ₁ * P.ℓ₂ * η ^ 2) := by ring
          _ ≤ ρ ^ 2 * m * (b : ℝ) := mul_le_mul_of_nonneg_left hb_bnd (by positivity)
      exact ha.trans (mul_le_mul_of_nonneg_left hb' (by norm_num))
    have hmb_nn : 0 ≤ ρ ^ 2 * (m : ℝ) * (b : ℝ) := by positivity
    linarith only [h2, hmb_nn, show 768 * ρ ^ 4 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m =
      12 * ρ ^ 2 * (64 * (ρ ^ 2 * m * (P.ℓ₁ * P.ℓ₂ * η ^ 2))) by ring,
      show (1 / 3 : ℝ) * ρ ^ 2 * (m : ℝ) * (b : ℝ) = (1 / 3 : ℝ) * (ρ ^ 2 * m * b) by ring]
  have hc_d2 : 12 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (1 / 3 : ℝ) * ρ ^ 2 * m * b := by
    have h64 : 12 * (P.ℓ₁ * P.ℓ₂ * η ^ 2) ≤ (1 / 3 : ℝ) * (b : ℝ) := by linarith only [hb_bnd]
    have hm' := mul_le_mul_of_nonneg_left h64 (by positivity : 0 ≤ ρ ^ 2 * (m : ℝ))
    linarith only [hm', show ρ ^ 2 * m * (12 * (P.ℓ₁ * P.ℓ₂ * η ^ 2)) =
      12 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * η ^ 2 by ring,
      show ρ ^ 2 * m * ((1 / 3 : ℝ) * b) = (1 / 3 : ℝ) * ρ ^ 2 * m * b by ring]
  have hX_nn : 0 ≤ xConsNext := sq_nonneg _
  have hXk_nn : 0 ≤ kxXCons st := kxXCons_nonneg st
  have hYk_nn : 0 ≤ kxYCons st := kxYCons_nonneg st
  have hQk_nn : 0 ≤ kxQCons st := kxQCons_nonneg st
  have hSk_nn : 0 ≤ η ^ 2 * kxSCons st := mul_nonneg (sq_nonneg η) (kxSCons_nonneg st)
  have hD_nn : 0 ≤ ∫ e, ‖TauCeti.finiteMean ℝ (stNext e).yCurr - xBarNext‖ ^ 2
      ∂epochMeasure m b n p := integral_nonneg fun _ ↦ sq_nonneg _
  have hDx_nn : 0 ≤ ‖xBarNext - xBar‖ ^ 2 := sq_nonneg _
  have hcomb3 : 3 * xConsNext + 2 * (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * xConsNext) ≤ 4 * xConsNext := by
    have ha := mul_le_mul_of_nonneg_right h6ρ hX_nn
    linarith only [ha, hX_nn, show 2 * (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * xConsNext) =
      2 * ((6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) * xConsNext) by ring]
  have hcomb4 : 4 * xConsNext ≤ (1 / 5 : ℝ) * kxQCons st + (1 / 5 : ℝ) * kxYCons st := by
    have ha := mul_le_mul_of_nonneg_right hρ40 hQk_nn
    have hb' := mul_le_mul_of_nonneg_right hρ40 hYk_nn
    linarith only [hxCons_le, ha, hb']
  have hcomb5 : 2 * (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * kxXCons st) ≤ (1 / 3 : ℝ) * kxXCons st := by
    have ha := mul_le_mul_of_nonneg_right h6ρ hXk_nn
    linarith only [ha, hXk_nn, show 2 * (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * kxXCons st) =
      2 * ((6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) * kxXCons st) by ring]
  have hcomb6 : 2 * (2 * ρ ^ 2 * (η ^ 2 * kxSCons st)) ≤ (1 / 3 : ℝ) * (η ^ 2 * kxSCons st) := by
    have ha := mul_le_mul_of_nonneg_right hρ40 hSk_nn
    linarith only [ha, hSk_nn]
  have h2s : 2 * (η ^ 2 * sConsNext) ≤
      2 * (2 * ρ ^ 2 * (η ^ 2 * kxSCons st)) +
        2 * (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * xConsNext) +
        2 * (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * kxXCons st) +
        12 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * η ^ 2 * ‖xBarNext - xBar‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsCons_le (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [hm, show 2 * (2 * ρ ^ 2 * (η ^ 2 * kxSCons st) +
        6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * xConsNext + 6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * kxXCons st +
        6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * η ^ 2 * ‖xBarNext - xBar‖ ^ 2) =
      2 * (2 * ρ ^ 2 * (η ^ 2 * kxSCons st)) +
        2 * (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * xConsNext) +
        2 * (6 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * kxXCons st) +
        12 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * η ^ 2 * ‖xBarNext - xBar‖ ^ 2 by ring]
  have hd1 := mul_le_mul_of_nonneg_right hc_d1 hD_nn
  have hd2 := mul_le_mul_of_nonneg_right hc_d2 hDx_nn
  have hrhs_eq : (1 / 3 : ℝ) * kxZOut η st +
        (1 / 3 : ℝ) * ρ ^ 2 * m * b *
          ((∫ e, ‖TauCeti.finiteMean ℝ (stNext e).yCurr - xBarNext‖ ^ 2
              ∂epochMeasure m b n p) + ‖xBarNext - xBar‖ ^ 2) =
      (1 / 3 : ℝ) * kxXCons st + (1 / 3 : ℝ) * kxYCons st + (1 / 3 : ℝ) * kxQCons st +
        (1 / 3 : ℝ) * (η ^ 2 * kxSCons st) +
        ((1 / 3 : ℝ) * ρ ^ 2 * m * b) *
          (∫ e, ‖TauCeti.finiteMean ℝ (stNext e).yCurr - xBarNext‖ ^ 2 ∂epochMeasure m b n p) +
        ((1 / 3 : ℝ) * ρ ^ 2 * m * b) * ‖xBarNext - xBar‖ ^ 2 := by
    dsimp only [kxZOut]
    ring
  rw [hZ_eq, hrhs_eq]
  linarith only [hcomb1, hcomb2, h2s, hcomb3, hcomb4, hcomb5, hcomb6, hd1, hd2,
    hXk_nn, hYk_nn, hQk_nn, hSk_nn]

end KatyushaXConsensus

end Papers.arxiv_2402_02356

end
