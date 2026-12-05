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

public import Papers.arxiv_2402_02356.Defs
public import Papers.arxiv_2402_02356.FastMix
public import Papers.arxiv_2402_02356.InnerSVRGMeasures

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# SVRG Inner-Loop Trajectory, Gradient Bias, and One-Step Consensus Bounds

Formalizes the deterministic decentralized SVRG inner-loop trajectory (`innerW`, `innerS`,
`innerV`), mean preservation, unbiasedness, decentralized gradient bias (`decentral_grad`), and
one-step consensus inequalities (`innerW_consensus_sq_le`, `innerS_consensus_sq_le`) for
`arXiv:2402.02356v1`.

## Main declarations

* `padTape`, `innerGradEst`, `innerStep`, `innerState`, `innerW`, `innerS`, `innerV`,
  `innerWExit`, `innerWMean`: SVRG inner-loop recursion and exit iterates.
* `innerState_congr`, `innerState_padTape_snoc`, `finiteMean_innerS_eq`,
  `unbiased_innerGradEst`, `unbiased_innerS_step`: prefix invariance, mean conservation,
  and conditional unbiasedness.
* `decentral_grad_sq`, `decentral_grad`: decentralized local-gradient bias bound using `P.ℓ₂`.
* `fastMixRate`, `norm_fastMix_sub_mean_sq_le`, `innerW_consensus_sq_le`,
  `innerS_consensus_sq_le`: `FastMix` contraction rate and one-step consensus bounds.

## Source correspondence

* `main.tex:542-554`: `innerGradEst`, `innerW`, `innerS`, `innerV`.
* `appendix.tex:70-79`: `decentral_grad`, `decentral_grad_sq`.
* `appendix.tex:140-168`:
  `innerW_consensus_sq_le`, `innerS_consensus_sq_le`.

## Formalization Notes

* `appendix.tex:407-409` (plus `205-209, 444-451, 638-643, 668, 1238`): the source applies
  `smooth_bound` off consensus to claim `‖∇f_i(x) - ∇f_i(y)‖² ≤ ℓ₁ ℓ₂ ‖x - y‖²`, which fails
  when `ℓ₁ < ℓ₂`. Off-consensus terms are bounded cleanly via `P.ℓ₂²` (`localGrad_norm_sub_le`),
  while consensus average-point terms retain `P.ℓ₁ * P.ℓ₂` via `avg_sq_norm_compGrad_sub_le`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section InnerDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

/-- Canonical zero-padded infinite tape extending a finite tape `ξ : Fin k → Fin m → Fin b → Fin n`
to `ℕ → Fin m → Fin b → Fin n`. -/
def padTape {b : ℕ} (hn : 0 < n) {k : ℕ} (ξ : Fin k → Fin m → Fin b → Fin n) :
    ℕ → Fin m → Fin b → Fin n :=
  fun t i r ↦ if h : t < k then ξ ⟨t, h⟩ i r else ⟨0, hn⟩

/-- Evaluating `padTape` at an index `t < k` recovers `ξ ⟨t, ht⟩`. -/
@[simp]
theorem padTape_of_lt {b : ℕ} (hn : 0 < n) {k : ℕ} (ξ : Fin k → Fin m → Fin b → Fin n)
    {t : ℕ} (ht : t < k) :
    padTape hn ξ t = ξ ⟨t, ht⟩ := by
  ext i r; simp [padTape, ht]

/-- Evaluating `padTape hn (Fin.snoc ξ B)` at index `k` recovers `B`. -/
theorem padTape_snoc_last {b : ℕ} (hn : 0 < n) {k : ℕ}
    (ξ : Fin k → Fin m → Fin b → Fin n) (B : Fin m → Fin b → Fin n) :
    padTape hn (Fin.snoc ξ B) k = B := by
  rw [padTape_of_lt hn (Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) ξ B)
    (Nat.lt_succ_self k)]
  exact Fin.snoc_last (α := fun _ ↦ Fin m → Fin b → Fin n) B ξ

/-- SVRG variance-reduced local gradient estimator at agent `i`:
`v_i = μ_i + b⁻¹ • ∑ r, (g_{i, B i r}(w_i) - g_{i, B i r}(w0_i))`. -/
def innerGradEst (P : ProblemSpec H m n) (b : ℕ) (muVec w0 w : PiLp 2 fun _ : Fin m ↦ H)
    (B : Fin m → Fin b → Fin n) : PiLp 2 fun _ : Fin m ↦ H :=
  WithLp.toLp 2 fun i ↦
    muVec i + (b : ℝ)⁻¹ • ∑ r : Fin b, (P.gComp i (B i r) (w i) - P.gComp i (B i r) (w0 i))

/-- Coordinate evaluation of `innerGradEst`. -/
@[simp]
theorem innerGradEst_apply (P : ProblemSpec H m n) (b : ℕ) (muVec w0 w : PiLp 2 fun _ : Fin m ↦ H)
    (B : Fin m → Fin b → Fin n) (i : Fin m) :
    innerGradEst P b muVec w0 w B i =
      muVec i + (b : ℝ)⁻¹ • ∑ r : Fin b, (P.gComp i (B i r) (w i) - P.gComp i (B i r) (w0 i)) :=
  by rfl

/-- At `w = w0`, `innerGradEst` reduces to `muVec` regardless of minibatch `B`. -/
@[simp]
theorem innerGradEst_self (P : ProblemSpec H m n) (b : ℕ) (muVec w0 : PiLp 2 fun _ : Fin m ↦ H)
    (B : Fin m → Fin b → Fin n) :
    innerGradEst P b muVec w0 w0 B = muVec := by
  ext i
  rw [innerGradEst_apply]
  simp

/-- One synchronous step of the SVRG inner loop (`main.tex:546-553`), updating `(w, s, v)` at
step `t + 1` using minibatch `B`. -/
def innerStep (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 muVec : PiLp 2 fun _ : Fin m ↦ H) (B : Fin m → Fin b → Fin n)
    (st : (PiLp 2 fun _ : Fin m ↦ H) × (PiLp 2 fun _ : Fin m ↦ H) ×
      (PiLp 2 fun _ : Fin m ↦ H)) :
    (PiLp 2 fun _ : Fin m ↦ H) × (PiLp 2 fun _ : Fin m ↦ H) × (PiLp 2 fun _ : Fin m ↦ H) :=
  let wNext := fastMix P.W P.hW_gm.isHermitian (aggProx P.ψ η hη (st.1 - η • st.2.1)) M
  let vNext := innerGradEst P b muVec w0 wNext B
  let sNext := fastMix P.W P.hW_gm.isHermitian (st.2.1 + vNext - st.2.2) M
  (wNext, sNext, vNext)

/-- Synchronous SVRG inner-loop state `(w^t, s^t, v^t)` at inner iteration `t : ℕ`. -/
def innerState (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ξ : ℕ → Fin m → Fin b → Fin n) :
    ℕ → (PiLp 2 fun _ : Fin m ↦ H) × (PiLp 2 fun _ : Fin m ↦ H) × (PiLp 2 fun _ : Fin m ↦ H)
  | 0 => (w0, fastMix P.W P.hW_gm.isHermitian sInit M, muVec)
  | t + 1 => innerStep P η hη M b w0 muVec (ξ (t + 1))
      (innerState P η hη M b w0 sInit muVec ξ t)

/-- Inner-loop local iterate vector `w^t` at step `t`. -/
def innerW (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ξ : ℕ → Fin m → Fin b → Fin n) (t : ℕ) :
    PiLp 2 fun _ : Fin m ↦ H :=
  (innerState P η hη M b w0 sInit muVec ξ t).1

/-- Inner-loop gradient-tracking vector `s^t` at step `t`. -/
def innerS (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ξ : ℕ → Fin m → Fin b → Fin n) (t : ℕ) :
    PiLp 2 fun _ : Fin m ↦ H :=
  (innerState P η hη M b w0 sInit muVec ξ t).2.1

/-- Inner-loop variance-reduced gradient estimator `v^t` at step `t`. -/
def innerV (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ξ : ℕ → Fin m → Fin b → Fin n) (t : ℕ) :
    PiLp 2 fun _ : Fin m ↦ H :=
  (innerState P η hη M b w0 sInit muVec ξ t).2.2

/-- Initial inner iterate `w^0 = w0`. -/
@[simp]
theorem innerW_zero (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ξ : ℕ → Fin m → Fin b → Fin n) :
    innerW P η hη M b w0 sInit muVec ξ 0 = w0 := by rfl

/-- Inner iterate update `w^{t+1} = FastMix(aggProx(w^t - η • s^t), M)`. -/
@[simp]
theorem innerW_succ (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ξ : ℕ → Fin m → Fin b → Fin n) (t : ℕ) :
    innerW P η hη M b w0 sInit muVec ξ (t + 1) =
      fastMix P.W P.hW_gm.isHermitian
        (aggProx P.ψ η hη (innerW P η hη M b w0 sInit muVec ξ t -
          η • innerS P η hη M b w0 sInit muVec ξ t)) M := by rfl

/-- Initial inner gradient tracker `s^0 = FastMix(sInit, M)`. -/
@[simp]
theorem innerS_zero (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ξ : ℕ → Fin m → Fin b → Fin n) :
    innerS P η hη M b w0 sInit muVec ξ 0 = fastMix P.W P.hW_gm.isHermitian sInit M := by rfl

/-- Inner gradient-tracker update `s^{t+1} = FastMix(s^t + v^{t+1} - v^t, M)`. -/
@[simp]
theorem innerS_succ (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ξ : ℕ → Fin m → Fin b → Fin n) (t : ℕ) :
    innerS P η hη M b w0 sInit muVec ξ (t + 1) =
      fastMix P.W P.hW_gm.isHermitian
        (innerS P η hη M b w0 sInit muVec ξ t +
          innerV P η hη M b w0 sInit muVec ξ (t + 1) -
          innerV P η hη M b w0 sInit muVec ξ t) M := by rfl

/-- Initial variance-reduced estimator `v^0 = muVec`. -/
@[simp]
theorem innerV_zero (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ξ : ℕ → Fin m → Fin b → Fin n) :
    innerV P η hη M b w0 sInit muVec ξ 0 = muVec := by rfl

/-- Variance-reduced estimator update `v^{t+1} = innerGradEst P b muVec w0 w^{t+1} (ξ (t + 1))`. -/
@[simp]
theorem innerV_succ (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ξ : ℕ → Fin m → Fin b → Fin n) (t : ℕ) :
    innerV P η hη M b w0 sInit muVec ξ (t + 1) =
      innerGradEst P b muVec w0 (innerW P η hη M b w0 sInit muVec ξ (t + 1)) (ξ (t + 1)) := by
  rfl

/-- Exit iterate `w^{T+1}` of an inner epoch sampled from `EpochSample m b n`. -/
def innerWExit (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ω : EpochSample m b n) :
    PiLp 2 fun _ : Fin m ↦ H :=
  innerW P η hη M b w0 sInit muVec (padTape P.hn ω.2) (ω.1 + 1)

/-- Defining formula for `innerWExit`. -/
theorem innerWExit_def (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ω : EpochSample m b n) :
    innerWExit P η hη M b w0 sInit muVec ω =
      innerW P η hη M b w0 sInit muVec (padTape P.hn ω.2) (ω.1 + 1) := by rfl

/-- Agent-average exit iterate `w̄^{T+1}` of an inner epoch sampled from `EpochSample m b n`. -/
def innerWMean (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ω : EpochSample m b n) : H :=
  TauCeti.finiteMean ℝ (innerWExit P η hη M b w0 sInit muVec ω)

/-- Defining formula for `innerWMean`. -/
theorem innerWMean_def (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ω : EpochSample m b n) :
    innerWMean P η hη M b w0 sInit muVec ω =
      TauCeti.finiteMean ℝ (innerWExit P η hη M b w0 sInit muVec ω) := by rfl

/-- Prefix invariance: `innerW ... t`, `innerS ... t`, `innerV ... t` depend only on tape indices
`< t` (for `w^t`) and `≤ t` (for `s^t, v^t`). -/
theorem innerState_congr (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) {ξ₁ ξ₂ : ℕ → Fin m → Fin b → Fin n} :
    ∀ t : ℕ, (∀ s < t, ξ₁ s = ξ₂ s) →
      innerW P η hη M b w0 sInit muVec ξ₁ t = innerW P η hη M b w0 sInit muVec ξ₂ t ∧
      ((∀ s ≤ t, ξ₁ s = ξ₂ s) →
        innerS P η hη M b w0 sInit muVec ξ₁ t = innerS P η hη M b w0 sInit muVec ξ₂ t ∧
        innerV P η hη M b w0 sInit muVec ξ₁ t = innerV P η hη M b w0 sInit muVec ξ₂ t) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
  | succ t ih =>
    intro hlt
    have ih_t := ih (fun s hs ↦ hlt s (Nat.lt_succ_of_lt hs))
    have hst := ih_t.2 (fun s hs ↦ hlt s (Nat.lt_succ_of_le hs))
    have hw_eq : innerW P η hη M b w0 sInit muVec ξ₁ (t + 1) =
        innerW P η hη M b w0 sInit muVec ξ₂ (t + 1) := by
      simp only [innerW_succ, ih_t.1, hst.1]
    refine ⟨hw_eq, fun hle ↦ ?_⟩
    have hξ : ξ₁ (t + 1) = ξ₂ (t + 1) := hle (t + 1) le_rfl
    have hv_eq : innerV P η hη M b w0 sInit muVec ξ₁ (t + 1) =
        innerV P η hη M b w0 sInit muVec ξ₂ (t + 1) := by
      simp only [innerV_succ, hw_eq, hξ]
    refine ⟨?_, hv_eq⟩
    simp only [innerS_succ, hst.1, hv_eq, hst.2]

/-- Specialization of `innerState_congr` to `Fin.snoc ξ B`: prefix iterates `w^{t+1}`, `s^t`, and
`v^t` do not depend on the appended minibatch `B`. -/
theorem innerState_padTape_snoc (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) {t : ℕ}
    (ξ : Fin (t + 1) → Fin m → Fin b → Fin n) (B : Fin m → Fin b → Fin n) :
    innerW P η hη M b w0 sInit muVec (padTape P.hn (Fin.snoc ξ B)) (t + 1) =
        innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) (t + 1) ∧
      innerS P η hη M b w0 sInit muVec (padTape P.hn (Fin.snoc ξ B)) t =
        innerS P η hη M b w0 sInit muVec (padTape P.hn ξ) t ∧
      innerV P η hη M b w0 sInit muVec (padTape P.hn (Fin.snoc ξ B)) t =
        innerV P η hη M b w0 sInit muVec (padTape P.hn ξ) t := by
  have heq : ∀ s < t + 1,
      padTape P.hn (Fin.snoc ξ B) s = padTape P.hn ξ s := fun s hs ↦ by
    rw [padTape_of_lt P.hn (Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) ξ B)
      (Nat.lt_succ_of_lt hs), padTape_of_lt P.hn ξ hs]
    exact Fin.snoc_castSucc (α := fun _ ↦ Fin m → Fin b → Fin n) B ξ ⟨s, hs⟩
  have h1 := innerState_congr P η hη M b w0 sInit muVec (t + 1) heq
  have h0 := innerState_congr P η hη M b w0 sInit muVec t (fun s hs ↦ heq s (Nat.lt_succ_of_lt hs))
  have h0' := h0.2 (fun s hs ↦ heq s (Nat.lt_succ_of_le hs))
  exact ⟨h1.1, h0'.1, h0'.2⟩

/-- Gradient-tracking mean conservation: whenever `finiteMean sInit = finiteMean muVec`,
`finiteMean (innerS ... t) = finiteMean (innerV ... t)` for all `t : ℕ`. -/
theorem finiteMean_innerS_eq (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (ξ : ℕ → Fin m → Fin b → Fin n) (t : ℕ) :
    TauCeti.finiteMean ℝ (innerS P η hη M b w0 sInit muVec ξ t) =
      TauCeti.finiteMean ℝ (innerV P η hη M b w0 sInit muVec ξ t) := by
  have := P.hW_gm
  induction t with
  | zero =>
    rw [innerS_zero, innerV_zero, finiteMean_fastMix, hmean]
  | succ t ih =>
    rw [innerS_succ, finiteMean_fastMix, TauCeti.finiteMean_eq_inv_smul_sum,
      TauCeti.finiteMean_eq_inv_smul_sum]
    simp only [PiLp.sub_apply, PiLp.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      smul_sub, smul_add, ← TauCeti.finiteMean_eq_inv_smul_sum]
    rw [ih]
    abel

/-- One-step unbiasedness of `innerGradEst`: for any fixed `(muVec, w0, w)`, averaging over
`B ~ unifBatchMeasure m b n` yields `muVec + (localGrad w - localGrad w0)`. -/
theorem unbiased_innerGradEst [CompleteSpace H] (P : ProblemSpec H m n) {b : ℕ} (hb : 0 < b)
    (muVec w0 w : PiLp 2 fun _ : Fin m ↦ H) :
    ∫ B, TauCeti.finiteMean ℝ (innerGradEst P b muVec w0 w B) ∂unifBatchMeasure m b n =
      TauCeti.finiteMean ℝ muVec +
        ((m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w i) -
          (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i)) := by
  have := isProbabilityMeasure_unifBatchMeasure m b P.hn
  simp_rw [TauCeti.finiteMean_eq_inv_smul_sum, innerGradEst_apply, Finset.sum_add_distrib, smul_add]
  rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
    one_smul, integral_smul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp only [Fintype.card_fin]
  congr 1
  have hint : ∀ i : Fin m,
      ∫ B, (b : ℝ)⁻¹ • ∑ r : Fin b, (P.gComp i (B i r) (w i) - P.gComp i (B i r) (w0 i))
          ∂unifBatchMeasure m b n =
        localGrad P i (w i) - localGrad P i (w0 i) := fun i ↦ by
    rw [integral_unifBatchMeasure_agent_avg hb P.hn
      (fun a j ↦ P.gComp a j (w a) - P.gComp a j (w0 a)) i,
      Finset.sum_sub_distrib, smul_sub, localGrad_def, localGrad_def]
  simp_rw [hint, Finset.sum_sub_distrib, smul_sub]

/-- Conditional unbiasedness of `innerV` and `innerS` at step `t + 1` under `unifBatchMeasure`:
when `finiteMean sInit = finiteMean muVec = m⁻¹ • ∑ i, localGrad P i (w0 i)`,
`∫ B, s̄^{t+1}(Fin.snoc ξ B) = m⁻¹ • ∑ i, localGrad P i (w_i^{t+1}(ξ))`. -/
theorem unbiased_innerS_step [CompleteSpace H] (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (M : ℕ) {b : ℕ} (hb : 0 < b) (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    {t : ℕ} (ξ : Fin (t + 1) → Fin m → Fin b → Fin n) :
    ∫ B, TauCeti.finiteMean ℝ
        (innerS P η hη M b w0 sInit muVec (padTape P.hn (Fin.snoc ξ B)) (t + 1))
        ∂unifBatchMeasure m b n =
      (m : ℝ)⁻¹ • ∑ i : Fin m,
        localGrad P i (innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) (t + 1) i) := by
  have heq : ∀ B : Fin m → Fin b → Fin n,
      TauCeti.finiteMean ℝ
          (innerS P η hη M b w0 sInit muVec (padTape P.hn (Fin.snoc ξ B)) (t + 1)) =
        TauCeti.finiteMean ℝ
          (innerGradEst P b muVec w0
            (innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) (t + 1)) B) := fun B ↦ by
    rw [finiteMean_innerS_eq P η hη M b w0 sInit muVec hmean_s _ (t + 1), innerV_succ,
      padTape_snoc_last, (innerState_padTape_snoc P η hη M b w0 sInit muVec ξ B).1]
  simp_rw [heq]
  rw [unbiased_innerGradEst P hb, hmean_mu]
  abel

end InnerDynamics

section DecentralGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

/-- **Decentralized Gradient Bias (`appendix.tex:70`, `decentral_grad`)**, squared form with
repaired off-consensus constant `P.ℓ₂ ^ 2`:
`‖globalGrad P w̄ - m⁻¹ • ∑ i, localGrad P i (w i)‖² ≤ (P.ℓ₂² / m) * ‖w - 1 w̄‖²`. -/
theorem decentral_grad_sq (P : ProblemSpec H m n) (w : PiLp 2 fun _ : Fin m ↦ H) :
    let wBar : H := TauCeti.finiteMean ℝ w
    ‖globalGrad P wBar - (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w i)‖ ^ 2 ≤
      (P.ℓ₂ ^ 2 / m) *
        ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 := by
  intro wBar
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
  have hdiff : globalGrad P wBar - (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w i) =
      (m : ℝ)⁻¹ • ∑ i : Fin m, (localGrad P i wBar - localGrad P i (w i)) := by
    rw [globalGrad_def]
    simp_rw [← localGrad_def]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hnorm_le : ‖globalGrad P wBar - (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w i)‖ ≤
      (m : ℝ)⁻¹ * ∑ i : Fin m, (P.ℓ₂ * ‖w i - wBar‖) := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      (inv_nonneg.mpr hm_pos.le)
    rw [norm_sub_rev (w i) wBar]
    exact localGrad_norm_sub_le P i wBar (w i)
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i : Fin m ↦ P.ℓ₂ * ‖w i - wBar‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hsq2 : ((m : ℝ)⁻¹ * ∑ i : Fin m, (P.ℓ₂ * ‖w i - wBar‖)) ^ 2 ≤
      (P.ℓ₂ ^ 2 / m) * ∑ i : Fin m, ‖w i - wBar‖ ^ 2 := by
    rw [mul_pow]
    have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg ((m : ℝ)⁻¹))
    refine hmul.trans_eq ?_
    simp_rw [mul_pow, ← Finset.mul_sum]
    field_simp [hm_pos.ne']
  have hvec : ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 = ∑ i : Fin m, ‖w i - wBar‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  rw [hvec]
  exact hsq1.trans hsq2

/-- **Decentralized Gradient Bias (`appendix.tex:70`, `decentral_grad`)**, norm form:
`‖globalGrad P w̄ - m⁻¹ • ∑ i, localGrad P i (w i)‖ ≤ (P.ℓ₂ / √m) * ‖w - 1 w̄‖`. -/
theorem decentral_grad (P : ProblemSpec H m n) (w : PiLp 2 fun _ : Fin m ↦ H) :
    let wBar : H := TauCeti.finiteMean ℝ w
    ‖globalGrad P wBar - (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w i)‖ ≤
      (P.ℓ₂ / Real.sqrt m) * ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ := by
  intro wBar
  have hsq := decentral_grad_sq P w
  dsimp only at hsq ⊢
  have hrhs : (P.ℓ₂ ^ 2 / m) * ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 =
      ((P.ℓ₂ / Real.sqrt m) * ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  rw [hrhs] at hsq
  exact le_of_sq_le_sq hsq
    (mul_nonneg (div_nonneg P.hℓ₂_pos.le (Real.sqrt_nonneg m)) (norm_nonneg _))

end DecentralGrad

section ConsensusStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

/-- Accelerated `FastMix` contraction factor
`ρ = √14 * (1 - (1 - 1 / √2) * √(hermitianSpectralGap hW)) ^ M` (`main.tex:694`). -/
def fastMixRate {W : Matrix (Fin m) (Fin m) ℝ} (hgm : Matrix.IsGossipMixing W) (M : ℕ) : ℝ :=
  Real.sqrt 14 * (1 - (1 - 1 / Real.sqrt 2) *
    Real.sqrt (Matrix.hermitianSpectralGap hgm.isHermitian)) ^ M

/-- Defining formula for `fastMixRate`. -/
theorem fastMixRate_def {W : Matrix (Fin m) (Fin m) ℝ} (hgm : Matrix.IsGossipMixing W) (M : ℕ) :
    fastMixRate hgm M = Real.sqrt 14 * (1 - (1 - 1 / Real.sqrt 2) *
      Real.sqrt (Matrix.hermitianSpectralGap hgm.isHermitian)) ^ M := by rfl

/-- Nonnegativity of `fastMixRate`. -/
theorem fastMixRate_nonneg {W : Matrix (Fin m) (Fin m) ℝ} (hgm : Matrix.IsGossipMixing W) (M : ℕ) :
    0 ≤ fastMixRate hgm M := by
  have hW := hgm.isHermitian
  have hgap_nn : 0 ≤ Matrix.hermitianSpectralGap hW :=
    (Matrix.hermitianSpectralGap_pos hW).le
  have hgap_le : Matrix.hermitianSpectralGap hW ≤ 1 := Matrix.hermitianSpectralGap_le_one hW
  have hsqrt_le : Real.sqrt (Matrix.hermitianSpectralGap hW) ≤ 1 :=
    (Real.sqrt_le_sqrt hgap_le).trans_eq Real.sqrt_one
  have hc_nn : 0 ≤ 1 - 1 / Real.sqrt 2 := by
    have h1 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith [div_le_one_of_le₀ h1 (Real.sqrt_nonneg 2)]
  have hc_le : 1 - 1 / Real.sqrt 2 ≤ 1 := by
    have : 0 ≤ 1 / Real.sqrt 2 := by positivity
    linarith
  have hbase : 0 ≤ 1 - (1 - 1 / Real.sqrt 2) * Real.sqrt (Matrix.hermitianSpectralGap hW) := by
    nlinarith [Real.sqrt_nonneg (Matrix.hermitianSpectralGap hW)]
  rw [fastMixRate_def]
  exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hbase M)

private lemma norm_add_sq_le {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma norm_sub_sq_le {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le x (-y)

private lemma norm_sub_mean_sq_le_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (y : PiLp 2 fun _ : Fin m ↦ E) :
    ‖y - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ y)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set yBar := TauCeti.finiteMean ℝ y
  have hsum : ∑ i : Fin m, (y i - yBar) = 0 := TauCeti.sum_sub_finiteMean y
  have horth : ⟪y - WithLp.toLp 2 (fun _ : Fin m ↦ yBar),
      WithLp.toLp 2 (fun _ : Fin m ↦ yBar)⟫ = 0 := by
    rw [PiLp.inner_apply]
    simp only [PiLp.sub_apply]
    have heq : ∑ i : Fin m, ⟪y i - yBar, yBar⟫ = ⟪∑ i : Fin m, (y i - yBar), yBar⟫ := by
      rw [sum_inner]
    rw [heq, hsum, inner_zero_left]
  have hid : y = (y - WithLp.toLp 2 (fun _ : Fin m ↦ yBar)) +
      WithLp.toLp 2 (fun _ : Fin m ↦ yBar) := by abel
  conv_rhs => rw [hid]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖WithLp.toLp 2 (fun _ : Fin m ↦ yBar)‖]

/-- Squared `fastmix_lemma` bound in terms of `fastMixRate`. -/
theorem norm_fastMix_sub_mean_sq_le {W : Matrix (Fin m) (Fin m) ℝ} (hgm : Matrix.IsGossipMixing W)
    (hm : 0 < m) (w₀ : PiLp 2 fun _ : Fin m ↦ H) (M : ℕ) :
    let wMean : PiLp 2 fun _ : Fin m ↦ H := WithLp.toLp 2 fun _ ↦ TauCeti.finiteMean ℝ w₀
    ‖fastMix W hgm.isHermitian w₀ M - wMean‖ ^ 2 ≤
      fastMixRate hgm M ^ 2 * ‖w₀ - wMean‖ ^ 2 := by
  intro wMean
  have := hgm
  have h := fastmix_lemma hm hgm.isHermitian w₀ M
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, ← fastMixRate_def] at hsq
  exact hsq

/-- **Inner iterate consensus recurrence (`appendix.tex:143`)**:
`‖w^{t+1} - 1 w̄^{t+1}‖² ≤ 8 ρ² ‖w^t - 1 w̄^t‖² + 8 ρ² η² ‖s^t - 1 s̄^t‖²`. -/
theorem innerW_consensus_sq_le [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (M b : ℕ) (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ξ : ℕ → Fin m → Fin b → Fin n)
    (t : ℕ) :
    let ρ := fastMixRate P.hW_gm M
    let w := innerW P η hη.le M b w0 sInit muVec ξ
    let s := innerS P η hη.le M b w0 sInit muVec ξ
    let wBar := fun k ↦ TauCeti.finiteMean ℝ (w k)
    let sBar := TauCeti.finiteMean ℝ (s t)
    ‖w (t + 1) - WithLp.toLp 2 (fun _ : Fin m ↦ wBar (t + 1))‖ ^ 2 ≤
      8 * ρ ^ 2 * ‖w t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t)‖ ^ 2 +
        8 * ρ ^ 2 * η ^ 2 * ‖s t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)‖ ^ 2 := by
  intro ρ w s wBar sBar
  have := P.hW_gm
  set u : PiLp 2 fun _ : Fin m ↦ H := w t - η • s t
  set p : PiLp 2 fun _ : Fin m ↦ H := aggProx P.ψ η hη.le u
  have hw_eq : w (t + 1) = fastMix P.W P.hW_gm.isHermitian p M := innerW_succ ..
  have hmean_p : wBar (t + 1) = TauCeti.finiteMean ℝ p := by
    dsimp only [wBar]
    rw [hw_eq, finiteMean_fastMix]
  have hmix : ‖w (t + 1) - WithLp.toLp 2 (fun _ : Fin m ↦ wBar (t + 1))‖ ^ 2 ≤
      ρ ^ 2 * ‖p - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ p)‖ ^ 2 := by
    rw [hw_eq, hmean_p]
    exact norm_fastMix_sub_mean_sq_le P.hW_gm P.hm p M
  set uBar : H := TauCeti.finiteMean ℝ u
  set pu : H := TauCeti.proximalMap (fun z ↦ (P.ψ z : EReal)) ⟨η, hη.le⟩ uBar
  have hprox_lip : ‖p - WithLp.toLp 2 (fun _ : Fin m ↦ pu)‖ ^ 2 ≤
      ‖u - WithLp.toLp 2 (fun _ : Fin m ↦ uBar)‖ ^ 2 := by
    have φ_prop : TauCeti.IsProper (fun z : H ↦ (P.ψ z : EReal)) := TauCeti.isProper_coe P.ψ
    have φ_conv : Convex ℝ {q : H × ℝ | (P.ψ q.1 : EReal) ≤ q.2} := by
      have heq : {q : H × ℝ | (P.ψ q.1 : EReal) ≤ q.2} =
          {q | (if q.1 ∈ univ then (P.ψ q.1 : EReal) else ⊤) ≤ q.2} := by ext q; simp
      rw [heq]
      exact TauCeti.convexOn_iff_convex_epigraph_ite.mp (ψ_convex P)
    have φ_lsc : LowerSemicontinuous (fun z : H ↦ (P.ψ z : EReal)) :=
      Continuous.lowerSemicontinuous (continuous_coe_real_ereal.comp P.hψ_cont)
    have hγ_pos : (0 : ℝ≥0) < ⟨η, hη.le⟩ := hη
    have hlip := TauCeti.lipschitzWith_proximalMap φ_prop φ_conv φ_lsc hγ_pos
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd := hlip.dist_le_mul (u i) uBar
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hd
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hprox_avg : ‖WithLp.toLp 2 (fun _ : Fin m ↦ pu) -
        WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ p)‖ ^ 2 ≤
      ‖u - WithLp.toLp 2 (fun _ : Fin m ↦ uBar)‖ ^ 2 := by
    have hL2 : ‖WithLp.toLp 2 (fun _ : Fin m ↦ pu) -
        WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ p)‖ ^ 2 =
        (m : ℝ) * ‖pu - TauCeti.finiteMean ℝ p‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL2u : ‖u - WithLp.toLp 2 (fun _ : Fin m ↦ uBar)‖ ^ 2 = ∑ i : Fin m, ‖u i - uBar‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; rfl
    rw [hL2, hL2u]
    exact prox_lemma P.hm (ψ_convex P) P.hψ_cont hη u
  have hp_split : ‖p - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ p)‖ ^ 2 ≤
      4 * ‖u - WithLp.toLp 2 (fun _ : Fin m ↦ uBar)‖ ^ 2 := by
    have hsplit : p - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ p) =
        (p - WithLp.toLp 2 (fun _ : Fin m ↦ pu)) +
          (WithLp.toLp 2 (fun _ : Fin m ↦ pu) -
            WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ p)) := by abel
    rw [hsplit]
    have h2 := norm_add_sq_le (p - WithLp.toLp 2 (fun _ : Fin m ↦ pu))
      (WithLp.toLp 2 (fun _ : Fin m ↦ pu) -
        WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ p))
    linarith
  have hu_mean : uBar = wBar t - η • sBar := by
    dsimp only [uBar, u, wBar, sBar]
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum,
      TauCeti.finiteMean_eq_inv_smul_sum]
    simp only [PiLp.sub_apply, PiLp.smul_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
      smul_sub, smul_comm (Fintype.card (Fin m) : ℝ)⁻¹ η]
  have hu_diff : u - WithLp.toLp 2 (fun _ : Fin m ↦ uBar) =
      (w t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t)) -
        η • (s t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)) := by
    ext i
    simp [u, hu_mean, smul_sub]
    abel
  have hu_sq : ‖u - WithLp.toLp 2 (fun _ : Fin m ↦ uBar)‖ ^ 2 ≤
      2 * ‖w t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t)‖ ^ 2 +
        2 * η ^ 2 * ‖s t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)‖ ^ 2 := by
    rw [hu_diff]
    have h2 := norm_sub_sq_le (w t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t))
      (η • (s t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)))
    rw [norm_smul, Real.norm_of_nonneg hη.le, mul_pow] at h2
    linarith
  calc ‖w (t + 1) - WithLp.toLp 2 (fun _ : Fin m ↦ wBar (t + 1))‖ ^ 2
      ≤ ρ ^ 2 * ‖p - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ p)‖ ^ 2 := hmix
    _ ≤ ρ ^ 2 * (4 * ‖u - WithLp.toLp 2 (fun _ : Fin m ↦ uBar)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hp_split (sq_nonneg ρ)
    _ ≤ ρ ^ 2 * (4 * (2 * ‖w t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t)‖ ^ 2 +
          2 * η ^ 2 * ‖s t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_sq (by norm_num)) (sq_nonneg ρ)
    _ = 8 * ρ ^ 2 * ‖w t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t)‖ ^ 2 +
          8 * ρ ^ 2 * η ^ 2 * ‖s t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)‖ ^ 2 := by ring

/-- **Inner gradient-tracking consensus recurrence (`appendix.tex:147`, `eq:grad_track_inner`)**:
`‖s^{t+1} - 1 s̄^{t+1}‖² ≤ 2 ρ² ‖s^t - 1 s̄^t‖² + 2 ρ² ‖v^{t+1} - v^t‖²`. -/
theorem innerS_consensus_sq_le (P : ProblemSpec H m n) {η : ℝ} (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (ξ : ℕ → Fin m → Fin b → Fin n) (t : ℕ) :
    let ρ := fastMixRate P.hW_gm M
    let s := innerS P η hη M b w0 sInit muVec ξ
    let v := innerV P η hη M b w0 sInit muVec ξ
    let sBar := fun k ↦ TauCeti.finiteMean ℝ (s k)
    ‖s (t + 1) - WithLp.toLp 2 (fun _ : Fin m ↦ sBar (t + 1))‖ ^ 2 ≤
      2 * ρ ^ 2 * ‖s t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar t)‖ ^ 2 +
        2 * ρ ^ 2 * ‖v (t + 1) - v t‖ ^ 2 := by
  intro ρ s v sBar
  have := P.hW_gm
  have : Nonempty (Fin m) := ⟨⟨0, P.hm⟩⟩
  set d : PiLp 2 fun _ : Fin m ↦ H := s t + v (t + 1) - v t
  have hs_eq : s (t + 1) = fastMix P.W P.hW_gm.isHermitian d M := innerS_succ ..
  have hmean_d : sBar (t + 1) = TauCeti.finiteMean ℝ d := by
    dsimp only [sBar]
    rw [hs_eq, finiteMean_fastMix]
  have hmix : ‖s (t + 1) - WithLp.toLp 2 (fun _ : Fin m ↦ sBar (t + 1))‖ ^ 2 ≤
      ρ ^ 2 * ‖d - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ d)‖ ^ 2 := by
    rw [hs_eq, hmean_d]
    exact norm_fastMix_sub_mean_sq_le P.hW_gm P.hm d M
  set y : PiLp 2 fun _ : Fin m ↦ H :=
    (s t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar t)) + (v (t + 1) - v t)
  have hy_sub : y - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ y) =
      d - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ d) := by
    have hmy : TauCeti.finiteMean ℝ y = TauCeti.finiteMean ℝ d - sBar t := by
      have hd_eq : (fun i ↦ d i - sBar t) = y := by
        ext i; simp only [y, d, PiLp.sub_apply, PiLp.add_apply]; abel
      rw [← hd_eq]
      exact TauCeti.finiteMean_sub_const d (sBar t)
    ext i
    rw [PiLp.sub_apply, PiLp.sub_apply, hmy]
    change (s t i - sBar t + (v (t + 1) i - v t i)) - (TauCeti.finiteMean ℝ d - sBar t) =
      d i - TauCeti.finiteMean ℝ d
    dsimp only [d]
    rw [PiLp.sub_apply, PiLp.add_apply]
    abel
  have hd_sq : ‖d - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ d)‖ ^ 2 ≤
      2 * ‖s t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar t)‖ ^ 2 + 2 * ‖v (t + 1) - v t‖ ^ 2 := by
    rw [← hy_sub]
    refine (norm_sub_mean_sq_le_norm_sq y).trans ?_
    exact norm_add_sq_le (s t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar t)) (v (t + 1) - v t)
  calc ‖s (t + 1) - WithLp.toLp 2 (fun _ : Fin m ↦ sBar (t + 1))‖ ^ 2
      ≤ ρ ^ 2 * ‖d - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ d)‖ ^ 2 := hmix
    _ ≤ ρ ^ 2 * (2 * ‖s t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar t)‖ ^ 2 +
          2 * ‖v (t + 1) - v t‖ ^ 2) := mul_le_mul_of_nonneg_left hd_sq (sq_nonneg ρ)
    _ = 2 * ρ ^ 2 * ‖s t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar t)‖ ^ 2 +
          2 * ρ ^ 2 * ‖v (t + 1) - v t‖ ^ 2 := by ring

end ConsensusStep

end Papers.arxiv_2402_02356

end
