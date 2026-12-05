module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstić,
"Robust Control Barrier Function Design for High Relative Degree Systems:
Application to Unknown Moving Obstacle Collision Avoidance", arXiv:2412.03678
(2024-12-04), https://arxiv.org/abs/2412.03678. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_03678.Backstepping
public import Papers.arxiv_2412_03678.Comparison

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth Robust CBF Backstepping Safety Theorem (`arXiv:2412.03678`)

Formalization of the closed-loop safety theorem (`\label{thrm_1}`, lines 303–343) in Section 5 of
Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstić, *Robust Control Barrier Function Design for
High Relative Degree Systems: Application to Unknown Moving Obstacle Collision Avoidance*
(`arXiv:2412.03678`), together with its nominal specialization, global ODE solution and forward
invariance bridges, Cauchy–Lipschitz global existence/uniqueness theorem, and an active
`EuclideanSpace ℝ (Fin 2)` closed-loop trajectory witness where `etaTerm < 0` on `[0, ∞)`.

## Main declarations

* **Chain differential inequalities**: `ODE.hasDerivWithinAt_robustBackstepChain_lt`,
  `ODE.hasDerivWithinAt_robustBackstepChain_last`.
* **Variation-of-constants chain bounds & main safety theorem**:
  `ODE.srcbf_backstepping_variation_of_constants`, `ODE.srcbf_backstepping_safety`,
  `ODE.srcbf_backstepping_safeSet`.
* **Nominal specialization & ODE/invariance bridges**: `ODE.nominal_backstepping_safety`,
  `ODE.srcbf_backstepping_of_isGlobalODESolutionIci`, `ODE.srcbf_backstepping_isForwardInvariantOn`,
  `ODE.srcbf_backstepping_isForwardInvariantOn_initialGain`,
  `ODE.srcbf_backstepping_safeSet_of_isGlobalForwardODESol`,
  `ODE.existsUnique_srcbf_closedLoop_safety`.
* **Active `EuclideanSpace ℝ (Fin 2)` closed-loop trajectory witness**:
  `ODE.exists_srcbf_active_trajectory_witness_fin_two`.

## Source correspondence

* Specification file: `root.tex` (`arXiv:2412.03678`),
  Section 5 (`\label{thrm_1}`, lines 303–343) and Section 4 (`\label{qp-backstep}`).
* Chain differential inequalities (lines 316–322): `ODE.hasDerivWithinAt_robustBackstepChain_lt`,
  `ODE.hasDerivWithinAt_robustBackstepChain_last`.
* Variation-of-constants lower bounds (`\eqref{h_j}`, `\eqref{h_n}`, lines 323–329):
  `ODE.srcbf_backstepping_variation_of_constants`.
* Backward strong induction & safety theorem (`\label{thrm_1}`, `\eqref{h_n_1}`, lines 303–343):
  `ODE.srcbf_backstepping_safety`, `ODE.srcbf_backstepping_safeSet`.
* Nominal (`M = 0`) specialization (Section 4, `\label{qp-backstep}`):
  `ODE.nominal_backstepping_safety`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ODE
open scoped intervalIntegral RealInnerProductSpace

namespace Papers.arxiv_2412_03678

/-! ## 1. Chain Differential Inequalities Along Closed-Loop Trajectories -/

section ChainInequalitiesLt

variable {E U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Right-derivative identity and differential inequality along a disturbed trajectory `x` for
an intermediate barrier `h_r k` (`k < n - 1`) in `ODE.robustBackstepChain` when the control input
decouples at `x t` (`L_g h_k(x t) = 0`) and `‖d t‖ ≤ M`. -/
theorem hasDerivWithinAt_robustBackstepChain_lt
    {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M : ℝ} {c ε : ℕ → ℝ} {h₁ : E → ℝ} {n k : ℕ} {t₀ t : ℝ}
    {u : ℝ → U} {d : ℝ → W} {x : ℝ → E}
    (hk : k < n - 1) (hM : 0 ≤ M) (hε : ∀ j < n - 1, 0 < ε j)
    (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p)
    (hx : ∀ s ∈ Ici t₀,
      HasDerivWithinAt x (disturbedControlAffineRHS f g p (u s) (d s) (x s)) (Ici t₀) s)
    (ht : t ∈ Ici t₀) (hd : ‖d t‖ ≤ M)
    (hg : lieDerivMap g (robustBackstepChain f p M c ε h₁ k) (x t) = 0) :
    HasDerivWithinAt (fun s ↦ robustBackstepChain f p M c ε h₁ k (x s))
        (lieDeriv f (robustBackstepChain f p M c ε h₁ k) (x t) +
          lieDerivMap p (robustBackstepChain f p M c ε h₁ k) (x t) (d t))
        (Ici t) t ∧
      -c k * robustBackstepChain f p M c ε h₁ k (x t) +
          robustBackstepChain f p M c ε h₁ (k + 1) (x t) ≤
        lieDeriv f (robustBackstepChain f p M c ε h₁ k) (x t) +
          lieDerivMap p (robustBackstepChain f p M c ε h₁ k) (x t) (d t) := by
  have hdiff : Differentiable ℝ (robustBackstepChain f p M c ε h₁ k) :=
    differentiable_robustBackstepChain hε hh₁ hf hp (by omega)
  have hchain := hasDerivWithinAt_comp_lieDeriv
    ((hx t ht).mono (Ici_subset_Ici.mpr ht)) (hdiff (x t))
  rw [lieDeriv_disturbedControlAffineRHS, hg, zero_apply, add_zero] at hchain
  refine ⟨hchain, ?_⟩
  rw [robustBackstepChain_succ, robustBackstepStep_apply]
  have hreg : ‖lieDerivMap p (robustBackstepChain f p M c ε h₁ k) (x t)‖ * M ≤
      M * smoothRegNorm p (robustBackstepChain f p M c ε h₁ k) (ε k) (x t) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (norm_lieDerivMap_le_smoothRegNorm p _ (hε k hk).le (x t)) hM
  have hdist := neg_norm_lieDerivMap_mul_le (p := p)
    (h := robustBackstepChain f p M c ε h₁ k) hd (x t)
  linarith

end ChainInequalitiesLt

section ChainInequalitiesLast

variable {E U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Right-derivative identity and closed-loop sRCBF-QP differential inequality along a disturbed
trajectory `x` for the terminal barrier `h_r (n - 1)` (`1 ≤ n`) under `ODE.sRCBFControlLaw`,
provided `L_g h_{n-1}(x t) ≠ 0` and `‖d t‖ ≤ M`. -/
theorem hasDerivWithinAt_robustBackstepChain_last
    {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M : ℝ} {c ε : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ} {t₀ t : ℝ}
    {u₀ : ℝ → U} {d : ℝ → W} {x : ℝ → E}
    (hn : 1 ≤ n) (hM : 0 ≤ M) (hε : ∀ j < n, 0 < ε j)
    (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p)
    (hx : ∀ s ∈ Ici t₀,
      HasDerivWithinAt x
        (disturbedControlAffineRHS f g p
          (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
            (robustBackstepChain f p M c ε h₁ (n - 1)) (x s) (u₀ s))
          (d s) (x s))
        (Ici t₀) s)
    (ht : t ∈ Ici t₀) (hd : ‖d t‖ ≤ M)
    (hg_ne : lieDerivMap g (robustBackstepChain f p M c ε h₁ (n - 1)) (x t) ≠ 0) :
    HasDerivWithinAt (fun s ↦ robustBackstepChain f p M c ε h₁ (n - 1) (x s))
        (lieDeriv
          (disturbedControlAffineRHS f g p
            (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
              (robustBackstepChain f p M c ε h₁ (n - 1)) (x t) (u₀ t))
            (d t))
          (robustBackstepChain f p M c ε h₁ (n - 1)) (x t))
        (Ici t) t ∧
      -c (n - 1) * robustBackstepChain f p M c ε h₁ (n - 1) (x t) ≤
        lieDeriv
          (disturbedControlAffineRHS f g p
            (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
              (robustBackstepChain f p M c ε h₁ (n - 1)) (x t) (u₀ t))
            (d t))
          (robustBackstepChain f p M c ε h₁ (n - 1)) (x t) := by
  have hε' : ∀ j < n - 1, 0 < ε j := fun j hj ↦ hε j (by omega)
  have hdiff : Differentiable ℝ (robustBackstepChain f p M c ε h₁ (n - 1)) :=
    differentiable_robustBackstepChain hε' hh₁ hf hp (by omega)
  refine ⟨hasDerivWithinAt_comp_lieDeriv
    ((hx t ht).mono (Ici_subset_Ici.mpr ht)) (hdiff (x t)), ?_⟩
  exact lieDeriv_disturbed_sRCBFControlLaw_ge hg_ne (hε (n - 1) (by omega)).le hM hd

end ChainInequalitiesLast

/-! ## 2. Variation-of-Constants Chain Bounds and Main Safety Theorem -/

section SafetyTheorems

variable {E U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Variation-of-constants lower bounds along a closed-loop trajectory `x` under
`ODE.sRCBFControlLaw` on `[t₀, ∞)`: exponential lower comparison for the terminal barrier
`h_r (n - 1)` and integral variation-of-constants lower comparisons for every intermediate barrier
`h_r k` (`k < n - 1`). -/
theorem srcbf_backstepping_variation_of_constants
    {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M : ℝ} {c ε : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ} {t₀ : ℝ} {x₀ : E}
    {u₀ : ℝ → U} {d : ℝ → W} {x : ℝ → E}
    (hn : 1 ≤ n) (hM : 0 ≤ M) (hε : ∀ j < n, 0 < ε j)
    (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p)
    (hx₀ : x t₀ = x₀)
    (hx : ∀ t ∈ Ici t₀,
      HasDerivWithinAt x
        (disturbedControlAffineRHS f g p
          (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
            (robustBackstepChain f p M c ε h₁ (n - 1)) (x t) (u₀ t))
          (d t) (x t))
        (Ici t₀) t)
    (hd : ∀ t ∈ Ici t₀, ‖d t‖ ≤ M)
    (hg_zero : ∀ k < n - 1, ∀ t ∈ Ici t₀,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ k) (x t) = 0)
    (hg_ne : ∀ t ∈ Ici t₀,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ (n - 1)) (x t) ≠ 0) :
    (∀ t ∈ Ici t₀,
      robustBackstepChain f p M c ε h₁ (n - 1) x₀ * Real.exp (-c (n - 1) * (t - t₀)) ≤
        robustBackstepChain f p M c ε h₁ (n - 1) (x t)) ∧
    (∀ k < n - 1, ∀ t ∈ Ici t₀,
      robustBackstepChain f p M c ε h₁ k x₀ * Real.exp (-c k * (t - t₀)) +
        ∫ τ in t₀..t,
          robustBackstepChain f p M c ε h₁ (k + 1) (x τ) * Real.exp (-c k * (t - τ)) ≤
        robustBackstepChain f p M c ε h₁ k (x t)) := by
  have hε' : ∀ j < n - 1, 0 < ε j := fun j hj ↦ hε j (by omega)
  have hx_cont : ContinuousOn x (Ici t₀) := fun t ht ↦ (hx t ht).continuousWithinAt
  have hcont_chain : ∀ j < n,
      ContinuousOn (fun t ↦ robustBackstepChain f p M c ε h₁ j (x t)) (Ici t₀) :=
    fun j hj ↦
      (differentiable_robustBackstepChain hε' hh₁ hf hp hj).continuous.comp_continuousOn hx_cont
  refine ⟨fun t ht ↦ ?_, fun k hk t ht ↦ ?_⟩
  · have hlast : ∀ s ∈ Ici t₀,
        HasDerivWithinAt (fun τ ↦ robustBackstepChain f p M c ε h₁ (n - 1) (x τ))
            (lieDeriv
              (disturbedControlAffineRHS f g p
                (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
                  (robustBackstepChain f p M c ε h₁ (n - 1)) (x s) (u₀ s))
                (d s))
              (robustBackstepChain f p M c ε h₁ (n - 1)) (x s))
            (Ici s) s ∧
          -c (n - 1) * robustBackstepChain f p M c ε h₁ (n - 1) (x s) ≤
            lieDeriv
              (disturbedControlAffineRHS f g p
                (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
                  (robustBackstepChain f p M c ε h₁ (n - 1)) (x s) (u₀ s))
                (d s))
              (robustBackstepChain f p M c ε h₁ (n - 1)) (x s) := fun s hs ↦
      hasDerivWithinAt_robustBackstepChain_last hn hM hε hh₁ hf hp hx hs (hd s hs) (hg_ne s hs)
    have hcomp := mul_exp_le_of_hasDerivWithinAt_ge_neg_mul
      (hcont_chain (n - 1) (by omega)) (fun s hs ↦ (hlast s hs).1)
      (fun s hs ↦ (hlast s hs).2) (mem_Ici.mp ht)
    rwa [hx₀] at hcomp
  · have hstep : ∀ s ∈ Ici t₀,
        HasDerivWithinAt (fun τ ↦ robustBackstepChain f p M c ε h₁ k (x τ))
            (lieDeriv f (robustBackstepChain f p M c ε h₁ k) (x s) +
              lieDerivMap p (robustBackstepChain f p M c ε h₁ k) (x s) (d s))
            (Ici s) s ∧
          -c k * robustBackstepChain f p M c ε h₁ k (x s) +
              robustBackstepChain f p M c ε h₁ (k + 1) (x s) ≤
            lieDeriv f (robustBackstepChain f p M c ε h₁ k) (x s) +
              lieDerivMap p (robustBackstepChain f p M c ε h₁ k) (x s) (d s) := fun s hs ↦
      hasDerivWithinAt_robustBackstepChain_lt hk hM hε' hh₁ hf hp hx hs (hd s hs)
        (hg_zero k hk s hs)
    have hvoc := variation_of_constants_le_of_hasDerivWithinAt
      (hcont_chain k (by omega)) (hcont_chain (k + 1) (by omega))
      (fun s hs ↦ (hstep s hs).1) (fun s hs ↦ (hstep s hs).2) (mem_Ici.mp ht)
    rwa [hx₀] at hvoc

/-- **Main sRCBF backstepping safety theorem**: under `1 ≤ n`, `0 ≤ M`, `0 < ε j` for `j < n`,
`ContDiff ℝ n h₁`, `ContDiff ℝ (n - 1) f`, `ContDiff ℝ (n - 1) p`, `ODE.IsRobustInitialGain` at
`x₀`, disturbance bound `‖d t‖ ≤ M`, decoupling `L_g h_k(x t) = 0` for `k < n - 1`, and
non-degeneracy `L_g h_{n-1}(x t) ≠ 0`, any closed-loop trajectory `x` driven by
`ODE.sRCBFControlLaw` from `x t₀ = x₀` maintains `h_k x₀ * exp (-c k * (t - t₀)) ≤ h_k (x t)`
and `0 < h_k (x t)` for every `k < n`, hence `0 ≤ h₁ (x t)` for all `t ∈ [t₀, ∞)`. -/
theorem srcbf_backstepping_safety
    {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M : ℝ} {c ε : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ} {t₀ : ℝ} {x₀ : E}
    {u₀ : ℝ → U} {d : ℝ → W} {x : ℝ → E}
    (hn : 1 ≤ n) (hM : 0 ≤ M) (hε : ∀ j < n, 0 < ε j)
    (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p)
    (hinit : IsRobustInitialGain f p M c ε h₁ n x₀) (hx₀ : x t₀ = x₀)
    (hx : ∀ t ∈ Ici t₀,
      HasDerivWithinAt x
        (disturbedControlAffineRHS f g p
          (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
            (robustBackstepChain f p M c ε h₁ (n - 1)) (x t) (u₀ t))
          (d t) (x t))
        (Ici t₀) t)
    (hd : ∀ t ∈ Ici t₀, ‖d t‖ ≤ M)
    (hg_zero : ∀ k < n - 1, ∀ t ∈ Ici t₀,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ k) (x t) = 0)
    (hg_ne : ∀ t ∈ Ici t₀,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ (n - 1)) (x t) ≠ 0) :
    (∀ k < n, ∀ t ∈ Ici t₀,
      robustBackstepChain f p M c ε h₁ k x₀ * Real.exp (-c k * (t - t₀)) ≤
        robustBackstepChain f p M c ε h₁ k (x t) ∧
      0 < robustBackstepChain f p M c ε h₁ k (x t)) ∧
    (∀ t ∈ Ici t₀, 0 ≤ h₁ (x t)) := by
  obtain ⟨hlast, hvoc⟩ :=
    srcbf_backstepping_variation_of_constants hn hM hε hh₁ hf hp hx₀ hx hd hg_zero hg_ne
  have hback : ∀ m : ℕ, m ≤ n - 1 → ∀ t ∈ Ici t₀,
      robustBackstepChain f p M c ε h₁ (n - 1 - m) x₀ *
          Real.exp (-c (n - 1 - m) * (t - t₀)) ≤
        robustBackstepChain f p M c ε h₁ (n - 1 - m) (x t) ∧
      0 < robustBackstepChain f p M c ε h₁ (n - 1 - m) (x t) := by
    intro m
    induction m with
    | zero =>
      intro _ t ht
      have hle := hlast t ht
      have hpos₀ : 0 < robustBackstepChain f p M c ε h₁ (n - 1) x₀ :=
        hinit.pos_of_lt (by omega)
      exact ⟨hle, (mul_pos hpos₀ (Real.exp_pos _)).trans_le hle⟩
    | succ m ih =>
      intro hm t ht
      have hk_lt : n - 1 - (m + 1) < n - 1 := by omega
      have hsucc_eq : n - 1 - (m + 1) + 1 = n - 1 - m := by omega
      have ih' := ih (by omega)
      have hint_nn : 0 ≤ ∫ τ in t₀..t,
          robustBackstepChain f p M c ε h₁ (n - 1 - (m + 1) + 1) (x τ) *
            Real.exp (-c (n - 1 - (m + 1)) * (t - τ)) := by
        refine intervalIntegral.integral_nonneg (mem_Ici.mp ht) fun τ hτ ↦ ?_
        have hτ_mem : τ ∈ Ici t₀ := hτ.1
        have hpos_next := (ih' τ hτ_mem).2
        rw [← hsucc_eq] at hpos_next
        exact mul_nonneg hpos_next.le (Real.exp_pos _).le
      have hvoc_k := hvoc (n - 1 - (m + 1)) hk_lt t ht
      have hle : robustBackstepChain f p M c ε h₁ (n - 1 - (m + 1)) x₀ *
            Real.exp (-c (n - 1 - (m + 1)) * (t - t₀)) ≤
          robustBackstepChain f p M c ε h₁ (n - 1 - (m + 1)) (x t) := by
        linarith
      have hpos₀ : 0 < robustBackstepChain f p M c ε h₁ (n - 1 - (m + 1)) x₀ :=
        hinit.pos_of_lt (by omega)
      exact ⟨hle, (mul_pos hpos₀ (Real.exp_pos _)).trans_le hle⟩
  have hchain : ∀ k < n, ∀ t ∈ Ici t₀,
      robustBackstepChain f p M c ε h₁ k x₀ * Real.exp (-c k * (t - t₀)) ≤
        robustBackstepChain f p M c ε h₁ k (x t) ∧
      0 < robustBackstepChain f p M c ε h₁ k (x t) := by
    intro k hk t ht
    have hk_eq : n - 1 - (n - 1 - k) = k := by omega
    simpa only [hk_eq] using hback (n - 1 - k) (by omega) t ht
  refine ⟨hchain, fun t ht ↦ ?_⟩
  have h0 := (hchain 0 hn t ht).2
  rw [robustBackstepChain_zero] at h0
  exact h0.le

/-- Safe-set invariance corollary of `ODE.srcbf_backstepping_safety`: under the same hypotheses,
`x t ∈ ODE.safeSet h₁` for all `t ∈ [t₀, ∞)`. -/
theorem srcbf_backstepping_safeSet
    {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M : ℝ} {c ε : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ} {t₀ : ℝ} {x₀ : E}
    {u₀ : ℝ → U} {d : ℝ → W} {x : ℝ → E}
    (hn : 1 ≤ n) (hM : 0 ≤ M) (hε : ∀ j < n, 0 < ε j)
    (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p)
    (hinit : IsRobustInitialGain f p M c ε h₁ n x₀) (hx₀ : x t₀ = x₀)
    (hx : ∀ t ∈ Ici t₀,
      HasDerivWithinAt x
        (disturbedControlAffineRHS f g p
          (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
            (robustBackstepChain f p M c ε h₁ (n - 1)) (x t) (u₀ t))
          (d t) (x t))
        (Ici t₀) t)
    (hd : ∀ t ∈ Ici t₀, ‖d t‖ ≤ M)
    (hg_zero : ∀ k < n - 1, ∀ t ∈ Ici t₀,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ k) (x t) = 0)
    (hg_ne : ∀ t ∈ Ici t₀,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ (n - 1)) (x t) ≠ 0) :
    ∀ t ∈ Ici t₀, x t ∈ safeSet h₁ :=
  fun t ht ↦ mem_safeSet_iff.mpr <|
    (srcbf_backstepping_safety hn hM hε hh₁ hf hp hinit hx₀ hx hd hg_zero hg_ne).2 t ht

end SafetyTheorems

/-! ## 3. Nominal Specialization, Global Ray, Forward Invariance, and Uniqueness -/

section NominalSafety

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Nominal (`M = 0`) CBF backstepping safety theorem under `ODE.nominalCBFControlLaw`:
specialization of `ODE.srcbf_backstepping_safety` at zero disturbance bound. -/
theorem nominal_backstepping_safety
    {f : E → E} {g : E → U →L[ℝ] E}
    {c : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ} {t₀ : ℝ} {x₀ : E}
    {u₀ : ℝ → U} {x : ℝ → E}
    (hn : 1 ≤ n) (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f)
    (hinit : IsNominalInitialGain f c h₁ n x₀) (hx₀ : x t₀ = x₀)
    (hx : ∀ t ∈ Ici t₀,
      HasDerivWithinAt x
        (controlAffineRHS f g
          (nominalCBFControlLaw f g (c (n - 1))
            (nominalBackstepChain f c h₁ (n - 1)) (x t) (u₀ t))
          (x t))
        (Ici t₀) t)
    (hg_zero : ∀ k < n - 1, ∀ t ∈ Ici t₀,
      lieDerivMap g (nominalBackstepChain f c h₁ k) (x t) = 0)
    (hg_ne : ∀ t ∈ Ici t₀,
      lieDerivMap g (nominalBackstepChain f c h₁ (n - 1)) (x t) ≠ 0) :
    (∀ k < n, ∀ t ∈ Ici t₀,
      nominalBackstepChain f c h₁ k x₀ * Real.exp (-c k * (t - t₀)) ≤
        nominalBackstepChain f c h₁ k (x t) ∧
      0 < nominalBackstepChain f c h₁ k (x t)) ∧
    (∀ t ∈ Ici t₀, 0 ≤ h₁ (x t)) := by
  let p0 : E → ℝ →L[ℝ] E := 0
  let ε1 : ℕ → ℝ := fun _ ↦ 1
  have hinit' : IsRobustInitialGain f p0 0 c ε1 h₁ n x₀ :=
    isRobustInitialGain_zero_dist_iff.mpr hinit
  have hx' : ∀ t ∈ Ici t₀,
      HasDerivWithinAt x
        (disturbedControlAffineRHS f g p0
          (sRCBFControlLaw f g p0 0 (c (n - 1)) (ε1 (n - 1))
            (robustBackstepChain f p0 0 c ε1 h₁ (n - 1)) (x t) (u₀ t))
          (0 : ℝ) (x t))
        (Ici t₀) t := by
    intro t ht
    simpa only [robustBackstepChain_zero_dist, sRCBFControlLaw_zero_dist,
      disturbedControlAffineRHS_zero_dist] using hx t ht
  have hg_zero' : ∀ k < n - 1, ∀ t ∈ Ici t₀,
      lieDerivMap g (robustBackstepChain f p0 0 c ε1 h₁ k) (x t) = 0 := by
    intro k hk t ht
    simpa only [robustBackstepChain_zero_dist] using hg_zero k hk t ht
  have hg_ne' : ∀ t ∈ Ici t₀,
      lieDerivMap g (robustBackstepChain f p0 0 c ε1 h₁ (n - 1)) (x t) ≠ 0 := by
    intro t ht
    simpa only [robustBackstepChain_zero_dist] using hg_ne t ht
  have hs := srcbf_backstepping_safety (p := p0) (M := 0) (ε := ε1) (d := fun _ ↦ (0 : ℝ))
    hn le_rfl (fun _ _ ↦ zero_lt_one) hh₁ hf contDiff_const hinit' hx₀ hx'
    (fun _ _ ↦ by simp) hg_zero' hg_ne'
  simpa only [robustBackstepChain_zero_dist] using hs

end NominalSafety

section GlobalAndInvariance

variable {E U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Safety and exponential lower bounds along any `ODE.IsGlobalODESolutionIci` on `[0, ∞)` of
the closed-loop sRCBF-QP system. -/
theorem srcbf_backstepping_of_isGlobalODESolutionIci
    {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M : ℝ} {c ε : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ} {x₀ : E}
    {u₀ : ℝ → U} {d : ℝ → W} {x : ℝ → E}
    (hn : 1 ≤ n) (hM : 0 ≤ M) (hε : ∀ j < n, 0 < ε j)
    (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p)
    (hinit : IsRobustInitialGain f p M c ε h₁ n x₀)
    (hx : IsGlobalODESolutionIci
      (fun t z ↦ disturbedControlAffineRHS f g p
        (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
          (robustBackstepChain f p M c ε h₁ (n - 1)) z (u₀ t))
        (d t) z)
      x₀ x)
    (hd : ∀ t ∈ Ici (0 : ℝ), ‖d t‖ ≤ M)
    (hg_zero : ∀ k < n - 1, ∀ t ∈ Ici (0 : ℝ),
      lieDerivMap g (robustBackstepChain f p M c ε h₁ k) (x t) = 0)
    (hg_ne : ∀ t ∈ Ici (0 : ℝ),
      lieDerivMap g (robustBackstepChain f p M c ε h₁ (n - 1)) (x t) ≠ 0) :
    (∀ k < n, ∀ t ∈ Ici (0 : ℝ),
      robustBackstepChain f p M c ε h₁ k x₀ * Real.exp (-c k * t) ≤
        robustBackstepChain f p M c ε h₁ k (x t) ∧
      0 < robustBackstepChain f p M c ε h₁ k (x t)) ∧
    (∀ t ∈ Ici (0 : ℝ), 0 ≤ h₁ (x t)) := by
  have hs := srcbf_backstepping_safety hn hM hε hh₁ hf hp hinit hx.apply_zero
    (fun t ht ↦ hx.hasDerivWithinAt ht) hd hg_zero hg_ne
  simpa only [sub_zero] using hs

private lemma isRobustInitialGain_along_autonomous
    {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M : ℝ} {c ε : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ}
    {u₀_stat : E → U} {d_stat : W} {v : E → E} {X : Set E} {x₀ : E} {x : ℝ → E}
    (hn : 1 ≤ n) (hM : 0 ≤ M) (hε : ∀ j < n, 0 < ε j)
    (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p)
    (hv : ∀ z ∈ X, v z =
      disturbedControlAffineRHS f g p
        (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
          (robustBackstepChain f p M c ε h₁ (n - 1)) z (u₀_stat z))
        d_stat z)
    (hd : ‖d_stat‖ ≤ M)
    (hg_zero : ∀ k < n - 1, ∀ z ∈ X,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ k) z = 0)
    (hg_ne : ∀ z ∈ X,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ (n - 1)) z ≠ 0)
    (hinit : IsRobustInitialGain f p M c ε h₁ n x₀)
    (hx : IsGlobalForwardODESol v X x₀ x) :
    ∀ t : ℝ, 0 ≤ t →
      (∀ k < n, 0 < robustBackstepChain f p M c ε h₁ k (x t)) ∧
      IsRobustInitialGain f p M c ε h₁ n (x t) := by
  have hx_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x
        (disturbedControlAffineRHS f g p
          (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
            (robustBackstepChain f p M c ε h₁ (n - 1)) (x t) (u₀_stat (x t)))
          d_stat (x t))
        (Ici (0 : ℝ)) t := fun t ht ↦ by
    have ht_deriv := hx.hasDerivWithinAt ht
    rwa [hv (x t) (hx.mem_domain ht)] at ht_deriv
  have hs := srcbf_backstepping_safety (u₀ := fun t ↦ u₀_stat (x t)) (d := fun _ ↦ d_stat)
    hn hM hε hh₁ hf hp hinit hx.apply_zero hx_deriv (fun _ _ ↦ hd)
    (fun k hk t ht ↦ hg_zero k hk (x t) (hx.mem_domain ht))
    (fun t ht ↦ hg_ne (x t) (hx.mem_domain ht))
  intro t ht
  have hpos : ∀ k < n, 0 < robustBackstepChain f p M c ε h₁ k (x t) :=
    fun k hk ↦ (hs.1 k hk t ht).2
  refine ⟨hpos, ?_⟩
  rw [isRobustInitialGain_iff]
  refine ⟨by simpa only [robustBackstepChain_zero] using hpos 0 hn, fun k hk ↦ ?_⟩
  have hck : 0 < c k := hinit.gain_pos hk
  have hpk : 0 < robustBackstepChain f p M c ε h₁ k (x t) := hpos k (by omega)
  have hpnext : 0 < robustBackstepChain f p M c ε h₁ (k + 1) (x t) := hpos (k + 1) (by omega)
  rw [robustBackstepChain_succ, robustBackstepStep_apply] at hpnext
  have hlt : (-lieDeriv f (robustBackstepChain f p M c ε h₁ k) (x t) +
      M * smoothRegNorm p (robustBackstepChain f p M c ε h₁ k) (ε k) (x t)) /
      robustBackstepChain f p M c ε h₁ k (x t) < c k :=
    (div_lt_iff₀ hpk).mpr (by linarith)
  exact max_lt hck hlt

/-- Forward invariance (`ODE.IsForwardInvariantOn v X S`) for an autonomous closed-loop vector
field `v` agreeing on `X` with `ODE.sRCBFControlLaw` for static `u₀_stat : E → U` and constant
disturbance `d_stat : W` (`‖d_stat‖ ≤ M`), whenever `S` is contained in the initial-gain set and
contains every `z ∈ X` satisfying `ODE.IsRobustInitialGain`. -/
theorem srcbf_backstepping_isForwardInvariantOn
    {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M : ℝ} {c ε : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ}
    {u₀_stat : E → U} {d_stat : W} {v : E → E} {X S : Set E}
    (hn : 1 ≤ n) (hM : 0 ≤ M) (hε : ∀ j < n, 0 < ε j)
    (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p)
    (hv : ∀ z ∈ X, v z =
      disturbedControlAffineRHS f g p
        (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
          (robustBackstepChain f p M c ε h₁ (n - 1)) z (u₀_stat z))
        d_stat z)
    (hd : ‖d_stat‖ ≤ M)
    (hg_zero : ∀ k < n - 1, ∀ z ∈ X,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ k) z = 0)
    (hg_ne : ∀ z ∈ X,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ (n - 1)) z ≠ 0)
    (hS_sub : ∀ x₀ ∈ S, IsRobustInitialGain f p M c ε h₁ n x₀)
    (hS_sup : ∀ z ∈ X, IsRobustInitialGain f p M c ε h₁ n z → z ∈ S) :
    IsForwardInvariantOn v X S := fun x₀ hx₀ x hx t ht ↦
  hS_sup (x t) (hx.mem_domain ht)
    (isRobustInitialGain_along_autonomous hn hM hε hh₁ hf hp hv hd hg_zero hg_ne
      (hS_sub x₀ hx₀) hx t ht).2

/-- Autonomous forward invariance of the initial-gain set
`{z | ODE.IsRobustInitialGain f p M c ε h₁ n z}` on `X`. -/
theorem srcbf_backstepping_isForwardInvariantOn_initialGain
    {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M : ℝ} {c ε : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ}
    {u₀_stat : E → U} {d_stat : W} {v : E → E} {X : Set E}
    (hn : 1 ≤ n) (hM : 0 ≤ M) (hε : ∀ j < n, 0 < ε j)
    (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p)
    (hv : ∀ z ∈ X, v z =
      disturbedControlAffineRHS f g p
        (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
          (robustBackstepChain f p M c ε h₁ (n - 1)) z (u₀_stat z))
        d_stat z)
    (hd : ‖d_stat‖ ≤ M)
    (hg_zero : ∀ k < n - 1, ∀ z ∈ X,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ k) z = 0)
    (hg_ne : ∀ z ∈ X,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ (n - 1)) z ≠ 0) :
    IsForwardInvariantOn v X {z : E | IsRobustInitialGain f p M c ε h₁ n z} :=
  srcbf_backstepping_isForwardInvariantOn hn hM hε hh₁ hf hp hv hd hg_zero hg_ne
    (fun _ h ↦ h) (fun _ _ h ↦ h)

/-- Safe-set membership along any `ODE.IsGlobalForwardODESol v X x₀ x` starting from an
initial-gain state `x₀`. -/
theorem srcbf_backstepping_safeSet_of_isGlobalForwardODESol
    {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M : ℝ} {c ε : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ}
    {u₀_stat : E → U} {d_stat : W} {v : E → E} {X : Set E} {x₀ : E} {x : ℝ → E}
    (hn : 1 ≤ n) (hM : 0 ≤ M) (hε : ∀ j < n, 0 < ε j)
    (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p)
    (hv : ∀ z ∈ X, v z =
      disturbedControlAffineRHS f g p
        (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
          (robustBackstepChain f p M c ε h₁ (n - 1)) z (u₀_stat z))
        d_stat z)
    (hd : ‖d_stat‖ ≤ M)
    (hg_zero : ∀ k < n - 1, ∀ z ∈ X,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ k) z = 0)
    (hg_ne : ∀ z ∈ X,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ (n - 1)) z ≠ 0)
    (hinit : IsRobustInitialGain f p M c ε h₁ n x₀)
    (hx : IsGlobalForwardODESol v X x₀ x) :
    ∀ t : ℝ, 0 ≤ t → x t ∈ safeSet h₁ := fun t ht ↦ by
  have hpos := (isRobustInitialGain_along_autonomous hn hM hε hh₁ hf hp hv hd hg_zero hg_ne
    hinit hx t ht).1 0 hn
  rw [robustBackstepChain_zero] at hpos
  exact mem_safeSet_iff.mpr hpos.le

end GlobalAndInvariance

section GlobalExistenceUniqueness

variable {E U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Global existence, forward uniqueness, exponential chain lower bounds, and safe-set invariance
on `[t₀, ∞)` for the closed-loop sRCBF-QP system on a Banach space `E`, assuming time-continuity
and a continuous spatial Lipschitz envelope for the `[0, ∞)`-shifted closed-loop vector field. -/
theorem existsUnique_srcbf_closedLoop_safety
    {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M : ℝ} {c ε : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ} {t₀ : ℝ} {x₀ : E}
    {u₀ : ℝ → U} {d : ℝ → W} {L : ℝ → ℝ}
    (hn : 1 ≤ n) (hM : 0 ≤ M) (hε : ∀ j < n, 0 < ε j)
    (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p)
    (hinit : IsRobustInitialGain f p M c ε h₁ n x₀)
    (hd : ∀ t ∈ Ici t₀, ‖d t‖ ≤ M)
    (hg_zero : ∀ k < n - 1, ∀ z : E,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ k) z = 0)
    (hg_ne : ∀ z : E,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ (n - 1)) z ≠ 0)
    (hL : ContinuousOn L (Ici (0 : ℝ)))
    (hF_cont : ∀ z : E, ContinuousOn (fun s ↦
      disturbedControlAffineRHS f g p
        (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
          (robustBackstepChain f p M c ε h₁ (n - 1)) z (u₀ (t₀ + s)))
        (d (t₀ + s)) z) (Ici (0 : ℝ)))
    (hF_lip : ∀ s ∈ Ici (0 : ℝ), ∀ u v : E,
      ‖disturbedControlAffineRHS f g p
          (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
            (robustBackstepChain f p M c ε h₁ (n - 1)) u (u₀ (t₀ + s)))
          (d (t₀ + s)) u -
        disturbedControlAffineRHS f g p
          (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
            (robustBackstepChain f p M c ε h₁ (n - 1)) v (u₀ (t₀ + s)))
          (d (t₀ + s)) v‖ ≤ L s * ‖u - v‖) :
    ∃ x : ℝ → E,
      x t₀ = x₀ ∧
      ContinuousOn x (Ici t₀) ∧
      (∀ t ∈ Ici t₀,
        HasDerivWithinAt x
          (disturbedControlAffineRHS f g p
            (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
              (robustBackstepChain f p M c ε h₁ (n - 1)) (x t) (u₀ t))
            (d t) (x t))
          (Ici t₀) t) ∧
      (∀ y : ℝ → E, y t₀ = x₀ →
        (∀ t ∈ Ici t₀,
          HasDerivWithinAt y
            (disturbedControlAffineRHS f g p
              (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
                (robustBackstepChain f p M c ε h₁ (n - 1)) (y t) (u₀ t))
              (d t) (y t))
            (Ici t₀) t) →
        EqOn y x (Ici t₀)) ∧
      (∀ k < n, ∀ t ∈ Ici t₀,
        robustBackstepChain f p M c ε h₁ k x₀ * Real.exp (-c k * (t - t₀)) ≤
          robustBackstepChain f p M c ε h₁ k (x t) ∧
        0 < robustBackstepChain f p M c ε h₁ k (x t)) ∧
      (∀ t ∈ Ici t₀, 0 ≤ h₁ (x t)) := by
  let F : ℝ → E → E := fun t z ↦
    disturbedControlAffineRHS f g p
      (sRCBFControlLaw f g p M (c (n - 1)) (ε (n - 1))
        (robustBackstepChain f p M c ε h₁ (n - 1)) z (u₀ t))
      (d t) z
  obtain ⟨y₀, hy₀, huniq⟩ := existsUnique_isGlobalODESolutionIci (f := fun s z ↦ F (t₀ + s) z)
    hL hF_cont hF_lip x₀
  obtain ⟨hx₀, hx_cont, hx_deriv⟩ := isGlobalODESolutionIci_unshift hy₀
  let x : ℝ → E := fun t ↦ y₀ (t - t₀)
  have hs := srcbf_backstepping_safety (t₀ := t₀) (x := x)
    hn hM hε hh₁ hf hp hinit hx₀ hx_deriv hd
    (fun k hk t _ ↦ hg_zero k hk (x t)) (fun t _ ↦ hg_ne (x t))
  refine ⟨x, hx₀, hx_cont, hx_deriv, fun y hy₀' hy_deriv t ht ↦ ?_, hs.1, hs.2⟩
  have hshift := isGlobalODESolutionIci_shift (F := F) hy₀' hy_deriv
  have heq := huniq (fun s ↦ y (t₀ + s)) hshift (sub_nonneg.mpr (mem_Ici.mp ht))
  simpa only [x, add_sub_cancel] using heq

end GlobalExistenceUniqueness

/-! ## 4. Active `η < 0` Closed-Loop Trajectory Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private def e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private def e1 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
private def proj0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
private def proj1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

private lemma proj0_e0 : proj0 e0 = 1 := by simp [proj0, e0]
private lemma proj0_e1 : proj0 e1 = 0 := by simp [proj0, e1]
private lemma proj1_e0 : proj1 e0 = 0 := by simp [proj1, e0]
private lemma proj1_e1 : proj1 e1 = 1 := by simp [proj1, e1]

private lemma norm_e0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
private lemma norm_e1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]

private lemma inner_e0_e1 : ⟪e0, e1⟫ = 0 := by
  simp [e0, e1, EuclideanSpace.inner_single_left]

private lemma toDual_e0 : InnerProductSpace.toDual ℝ E2 e0 = proj0 := by
  ext v
  change ⟪e0, v⟫ = v.ofLp 0
  simp [e0, EuclideanSpace.inner_single_left]

private lemma toDual_e1 : InnerProductSpace.toDual ℝ E2 e1 = proj1 := by
  ext v
  change ⟪e1, v⟫ = v.ofLp 1
  simp [e1, EuclideanSpace.inner_single_left]

private lemma norm_proj0_eq_one : ‖proj0‖ = 1 := by
  rw [← toDual_e0, (InnerProductSpace.toDual ℝ E2).norm_map, norm_e0]

private def witnessCurve (t : ℝ) : E2 :=
  (5 / 2 - Real.exp (-t) + (1 / 2) * Real.exp (-2 * t)) • e0 +
    (Real.exp (-t) - Real.exp (-2 * t)) • e1

private lemma proj0_witnessCurve (t : ℝ) :
    proj0 (witnessCurve t) = 5 / 2 - Real.exp (-t) + (1 / 2) * Real.exp (-2 * t) := by
  simp [witnessCurve, proj0_e0, proj0_e1]

private lemma proj1_witnessCurve (t : ℝ) :
    proj1 (witnessCurve t) = Real.exp (-t) - Real.exp (-2 * t) := by
  simp [witnessCurve, proj1_e0, proj1_e1]

private lemma hasDerivAt_witnessCurve (t : ℝ) :
    HasDerivAt witnessCurve
      ((Real.exp (-t) - Real.exp (-2 * t)) • e0 +
        (-Real.exp (-t) + 2 * Real.exp (-2 * t)) • e1) t := by
  have hexp1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have h1 : HasDerivAt (fun s : ℝ ↦ 5 / 2 - Real.exp (-s) + (1 / 2) * Real.exp (-2 * s))
      (Real.exp (-t) - Real.exp (-2 * t)) t :=
    (((hexp1.const_sub (5 / 2 : ℝ)).add (hexp2.const_mul (1 / 2 : ℝ))).congr_deriv (by ring))
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - Real.exp (-2 * s))
      (-Real.exp (-t) + 2 * Real.exp (-2 * t)) t :=
    (hexp1.sub hexp2).congr_deriv (by ring)
  exact (h1.smul_const e0).add (h2.smul_const e1)

/-- **Active `η < 0` closed-loop trajectory witness on `EuclideanSpace ℝ (Fin 2)`**:
for `h₁ z = z 0`, `f z = (z 1) • e₀`, `g z u = (u 1) • e₁`, `p = id`, `M = 1`, `ε = (3, 4)`,
`c = (2, 1)`, `x₀ = 2 • e₀`, `u₀ _ = (-10) • e₁`, `d _ = 0`, the explicit curve
`x t = (5 / 2 - exp (-t) + (1 / 2) * exp (-2 * t)) • e₀ + (exp (-t) - exp (-2 * t)) • e₁`
satisfies every hypothesis of `ODE.srcbf_backstepping_safety` on `[0, ∞)`, triggers the KKT
safety override `ODE.etaTerm ... (x t) (u₀ t) < 0` for every `t ≥ 0`, obeys all exponential chain
bounds, and stays strictly inside the safe set with `2 ≤ h₁ (x t)` for all `t ≥ 0`. -/
theorem exists_srcbf_active_trajectory_witness_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (p : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (c ε : ℕ → ℝ) (h₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2))
      (u₀ d x : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ j < (2 : ℕ), 0 < ε j) ∧
      ContDiff ℝ 2 h₁ ∧
      ContDiff ℝ 1 f ∧
      ContDiff ℝ 1 p ∧
      IsRobustInitialGain f p 1 c ε h₁ 2 x₀ ∧
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt x
          (disturbedControlAffineRHS f g p
            (sRCBFControlLaw f g p 1 (c 1) (ε 1)
              (robustBackstepChain f p 1 c ε h₁ 1) (x t) (u₀ t))
            (d t) (x t))
          (Ici (0 : ℝ)) t) ∧
      (∀ t ∈ Ici (0 : ℝ), ‖d t‖ ≤ 1) ∧
      (∀ k < (1 : ℕ), ∀ t ∈ Ici (0 : ℝ),
        lieDerivMap g (robustBackstepChain f p 1 c ε h₁ k) (x t) = 0) ∧
      (∀ t ∈ Ici (0 : ℝ),
        lieDerivMap g (robustBackstepChain f p 1 c ε h₁ 1) (x t) ≠ 0) ∧
      (∀ t ∈ Ici (0 : ℝ),
        etaTerm f g p 1 (c 1) (ε 1) (robustBackstepChain f p 1 c ε h₁ 1) (x t) (u₀ t) < 0) ∧
      (∀ t ∈ Ici (0 : ℝ),
        sRCBFControlLaw f g p 1 (c 1) (ε 1)
          (robustBackstepChain f p 1 c ε h₁ 1) (x t) (u₀ t) ≠ u₀ t) ∧
      (∀ k < (2 : ℕ), ∀ t ∈ Ici (0 : ℝ),
        robustBackstepChain f p 1 c ε h₁ k x₀ * Real.exp (-c k * t) ≤
          robustBackstepChain f p 1 c ε h₁ k (x t) ∧
        0 < robustBackstepChain f p 1 c ε h₁ k (x t)) ∧
      (∀ t ∈ Ici (0 : ℝ), 2 ≤ h₁ (x t) ∧ 0 < h₁ (x t) ∧ x t ∈ safeSet h₁) := by
  let f : E2 → E2 := fun z ↦ proj1 z • e0
  let g : E2 → E2 →L[ℝ] E2 := fun _ ↦ proj1.smulRight e1
  let p : E2 → E2 →L[ℝ] E2 := fun _ ↦ ContinuousLinearMap.id ℝ E2
  let c : ℕ → ℝ := fun | 0 => 2 | _ => 1
  let ε : ℕ → ℝ := fun | 0 => 3 | _ => 4
  let h₁ : E2 → ℝ := fun z ↦ proj0 z
  let x₀ : E2 := (2 : ℝ) • e0
  let u₀ : ℝ → E2 := fun _ ↦ (-10 : ℝ) • e1
  let d : ℝ → E2 := fun _ ↦ 0
  have hε : ∀ j < (2 : ℕ), 0 < ε j := fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> norm_num [ε]
  have hh₁_cd : ContDiff ℝ 2 h₁ := proj0.contDiff
  have hf_cd : ContDiff ℝ 1 f := proj1.contDiff.smul contDiff_const
  have hp_cd : ContDiff ℝ 1 p := contDiff_const
  have hfderiv₁ : ∀ z : E2, fderiv ℝ h₁ z = proj0 := fun z ↦ proj0.hasFDerivAt.fderiv
  have hlie_g1 : ∀ z : E2, lieDerivMap g h₁ z = 0 := fun z ↦ by
    ext v; simp [lieDerivMap_apply, hfderiv₁, g, proj0_e1]
  have hlie_f1 : ∀ z : E2, lieDeriv f h₁ z = proj1 z := fun z ↦ by
    simp [lieDeriv_apply, hfderiv₁, f, proj0_e0]
  have hnorm_p1 : ∀ z : E2, ‖lieDerivMap p h₁ z‖ = 1 := fun z ↦ by
    have heq : lieDerivMap p h₁ z = proj0 := by
      ext v; simp [lieDerivMap_apply, hfderiv₁, p]
    rw [heq, norm_proj0_eq_one]
  have hreg1 : ∀ z : E2, smoothRegNorm p h₁ (ε 0) z = 2 := fun z ↦ by
    rw [smoothRegNorm_apply, hnorm_p1]
    have h4 : ε 0 + 1 ^ 2 = (2 : ℝ) ^ 2 := by norm_num [ε]
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hinit : IsRobustInitialGain f p 1 c ε h₁ 2 x₀ := by
    rw [isRobustInitialGain_iff]
    refine ⟨by simp [h₁, x₀, proj0_e0], fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := by omega
    simp only [robustBackstepChain_zero, hlie_f1, hreg1]
    have hx₀0 : h₁ x₀ = 2 := by simp [h₁, x₀, proj0_e0]
    have hx₀1 : proj1 x₀ = 0 := by simp [x₀, proj1_e0]
    rw [hx₀0, hx₀1]
    norm_num [c]
  have hh₂_eq : robustBackstepChain f p 1 c ε h₁ 1 = fun z ↦ 2 * proj0 z + proj1 z - 2 := by
    ext z
    simp only [robustBackstepChain_succ, robustBackstepChain_zero, robustBackstepStep_apply,
      hlie_f1, hreg1, c, h₁]
    ring
  have hfderiv₂ : ∀ z : E2,
      fderiv ℝ (robustBackstepChain f p 1 c ε h₁ 1) z = (2 : ℝ) • proj0 + proj1 := fun z ↦ by
    rw [hh₂_eq]
    exact ((((2 : ℝ) • proj0) + proj1).hasFDerivAt.sub_const 2).fderiv
  have hlie_g2 : ∀ z : E2, lieDerivMap g (robustBackstepChain f p 1 c ε h₁ 1) z = proj1 :=
    fun z ↦ by
      ext v
      rw [lieDerivMap_apply, hfderiv₂]
      simp [g, proj0_e1, proj1_e1]
  have hdual_g2 : ∀ z : E2, lieDerivDual g (robustBackstepChain f p 1 c ε h₁ 1) z = e1 :=
    fun z ↦ by
      rw [lieDerivDual_def, hlie_g2, ← toDual_e1, (InnerProductSpace.toDual ℝ E2).symm_apply_apply]
  have hnorm_g2 : ∀ z : E2, ‖lieDerivMap g (robustBackstepChain f p 1 c ε h₁ 1) z‖ = 1 :=
    fun z ↦ by rw [← norm_lieDerivDual, hdual_g2, norm_e1]
  have hlie_f2 : ∀ z : E2,
      lieDeriv f (robustBackstepChain f p 1 c ε h₁ 1) z = 2 * proj1 z := fun z ↦ by
    rw [lieDeriv_apply, hfderiv₂]
    simp only [f, add_apply, smul_apply, smul_eq_mul, map_smul, proj0_e0, proj1_e0,
      add_zero, mul_one]
    ring
  have hnorm_p2 : ∀ z : E2, ‖lieDerivMap p (robustBackstepChain f p 1 c ε h₁ 1) z‖ ^ 2 = 5 :=
    fun z ↦ by
      have heq : lieDerivMap p (robustBackstepChain f p 1 c ε h₁ 1) z =
          InnerProductSpace.toDual ℝ E2 ((2 : ℝ) • e0 + e1) := by
        ext v
        rw [lieDerivMap_apply, hfderiv₂]
        simp only [p, ContinuousLinearMap.id_apply, add_apply, smul_apply, smul_eq_mul]
        rw [← toDual_e0, ← toDual_e1]
        simp
      rw [heq, (InnerProductSpace.toDual ℝ E2).norm_map, norm_add_sq_real, norm_smul,
        Real.norm_of_nonneg (by norm_num), norm_e0, norm_e1, inner_smul_left, inner_e0_e1]
      norm_num
  have hreg2 : ∀ z : E2, smoothRegNorm p (robustBackstepChain f p 1 c ε h₁ 1) (ε 1) z = 3 :=
    fun z ↦ by
      rw [smoothRegNorm_apply, hnorm_p2]
      have h9 : ε 1 + 5 = (3 : ℝ) ^ 2 := by norm_num [ε]
      rw [h9, Real.sqrt_sq (by norm_num)]
  have hx₀ : witnessCurve 0 = x₀ := by
    simp only [witnessCurve, x₀, neg_zero, Real.exp_zero, mul_zero, sub_self, zero_smul, add_zero]
    congr 1
    norm_num
  have hg_zero : ∀ k < (1 : ℕ), ∀ t ∈ Ici (0 : ℝ),
      lieDerivMap g (robustBackstepChain f p 1 c ε h₁ k) (witnessCurve t) = 0 := by
    intro k hk t _
    obtain rfl : k = 0 := by omega
    exact hlie_g1 (witnessCurve t)
  have hg_ne : ∀ t ∈ Ici (0 : ℝ),
      lieDerivMap g (robustBackstepChain f p 1 c ε h₁ 1) (witnessCurve t) ≠ 0 := by
    intro t _ hzero
    have hev : proj1 e1 = 0 := by rw [← hlie_g2 (witnessCurve t), hzero]; rfl
    rw [proj1_e1] at hev
    norm_num at hev
  have heta_eq : ∀ t : ℝ,
      etaTerm f g p 1 (c 1) (ε 1) (robustBackstepChain f p 1 c ε h₁ 1)
          (witnessCurve t) (u₀ t) =
        Real.exp (-t) - 2 * Real.exp (-2 * t) - 10 := fun t ↦ by
    have hh₂_t : robustBackstepChain f p 1 c ε h₁ 1 (witnessCurve t) = 3 - Real.exp (-t) := by
      rw [hh₂_eq]
      dsimp only
      rw [proj0_witnessCurve, proj1_witnessCurve]
      ring
    rw [etaTerm_apply, hlie_f2, hlie_g2, hreg2, hh₂_t, proj1_witnessCurve]
    simp only [u₀, map_smul, smul_eq_mul, proj1_e1, mul_one, c]
    ring
  have heta : ∀ t ∈ Ici (0 : ℝ),
      etaTerm f g p 1 (c 1) (ε 1) (robustBackstepChain f p 1 c ε h₁ 1)
        (witnessCurve t) (u₀ t) < 0 := fun t ht ↦ by
    rw [heta_eq]
    have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht])
    have hexp2 : 0 < Real.exp (-2 * t) := Real.exp_pos _
    linarith
  have hlaw_eq : ∀ t ∈ Ici (0 : ℝ),
      sRCBFControlLaw f g p 1 (c 1) (ε 1) (robustBackstepChain f p 1 c ε h₁ 1)
          (witnessCurve t) (u₀ t) =
        (-Real.exp (-t) + 2 * Real.exp (-2 * t)) • e1 := fun t ht ↦ by
    rw [sRCBFControlLaw_of_neg (heta t ht), heta_eq, hnorm_g2, hdual_g2]
    simp only [u₀, one_pow, div_one]
    rw [← sub_smul]
    congr 1
    ring
  have hlaw_ne : ∀ t ∈ Ici (0 : ℝ),
      sRCBFControlLaw f g p 1 (c 1) (ε 1) (robustBackstepChain f p 1 c ε h₁ 1)
        (witnessCurve t) (u₀ t) ≠ u₀ t := fun t ht heq ↦ by
    rw [hlaw_eq t ht] at heq
    have hp1 := congrArg proj1 heq
    simp only [u₀, map_smul, smul_eq_mul, proj1_e1, mul_one] at hp1
    have hlt := heta t ht
    rw [heta_eq] at hlt
    linarith
  have hx_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt witnessCurve
        (disturbedControlAffineRHS f g p
          (sRCBFControlLaw f g p 1 (c 1) (ε 1)
            (robustBackstepChain f p 1 c ε h₁ 1) (witnessCurve t) (u₀ t))
          (d t) (witnessCurve t))
        (Ici (0 : ℝ)) t := fun t ht ↦ by
    have hrhs : disturbedControlAffineRHS f g p
          (sRCBFControlLaw f g p 1 (c 1) (ε 1)
            (robustBackstepChain f p 1 c ε h₁ 1) (witnessCurve t) (u₀ t))
          (d t) (witnessCurve t) =
        (Real.exp (-t) - Real.exp (-2 * t)) • e0 +
          (-Real.exp (-t) + 2 * Real.exp (-2 * t)) • e1 := by
      rw [hlaw_eq t ht, disturbedControlAffineRHS_apply]
      simp [f, g, p, d, proj1_witnessCurve, proj1_e1]
    rw [hrhs]
    exact (hasDerivAt_witnessCurve t).hasDerivWithinAt
  have hd_bd : ∀ t ∈ Ici (0 : ℝ), ‖d t‖ ≤ 1 := fun _ _ ↦ by simp [d]
  have hs := srcbf_backstepping_safety (n := 2) (M := 1) (t₀ := 0) (u₀ := u₀) (d := d)
    (by omega) zero_le_one hε hh₁_cd hf_cd hp_cd hinit hx₀ hx_deriv hd_bd hg_zero hg_ne
  refine ⟨f, g, p, c, ε, h₁, x₀, u₀, d, witnessCurve, hε, hh₁_cd, hf_cd, hp_cd, hinit, hx₀,
    hx_deriv, hd_bd, hg_zero, hg_ne, heta, hlaw_ne, ?_, fun t _ ↦ ?_⟩
  · simpa only [sub_zero] using hs.1
  · have hge2 : 2 ≤ h₁ (witnessCurve t) := by
      have hexp_sq : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hsq : h₁ (witnessCurve t) = 2 + (1 / 2 : ℝ) * (1 - Real.exp (-t)) ^ 2 := by
        change proj0 (witnessCurve t) = _
        rw [proj0_witnessCurve, hexp_sq]
        ring
      linarith [sq_nonneg (1 - Real.exp (-t))]
    exact ⟨hge2, by linarith, mem_safeSet_iff.mpr (by linarith)⟩

end Witnesses

end Papers.arxiv_2412_03678
