module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Marchi, Jonathan Bunton,
   João Pedro Silvestre, and Paulo Tabuada, "A Framework for Time-Varying Optimization via
   Derivative Estimation", arXiv:2403.19088, https://arxiv.org/abs/2403.19088. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19088.DirtyDerivative
public import Papers.arxiv_2403_19088.LyapunovRedesign

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# Closed-Loop Dirty-Derivative Time-Varying Optimization and Simulation Witnesses

Formalization of Sections 5 and 6 of Marchi–Bunton–Silvestre–Tabuada
(`main.tex`, `arXiv:2403.19088`):

1. **Section 5 (`\label{cor:final}`, Eq. `(16)`–`(17)`)**: interconnection of ISS Lyapunov redesign
   (`lyapunov_redesign`) with the dirty-derivative estimator via
   `cascade_iss_exp_ios`, in vector (`timeVaryingOpt_dirtyDeriv_ios`),
   `ContDiff` (`timeVaryingOpt_dirtyDeriv_ios_of_contDiff`), and scalar
   (`timeVaryingOpt_dirtyDeriv_ios_scalar`) forms with universal gain `κ'`.
2. **Section 6.1 (Derivative tracking & bounded noise)**: smoothness and derivative bounds for
   `expSinSignal` ($w(t) = \sin(5t - 2)$), Theorem 1 instantiations for `σ > 0` and
   `σ ∈ {5, 20}`, and the first-order bounded-noise sensitivity bound
   `dirtyDeriv_orderOne_noisy_bound` (`O(1 / σ)` truncation vs. `2 * σ * η` noise).
3. **Section 6.2 ($\mathbb{R}^3$ quadratic optimization & coupled witness)**: strong convexity,
   Hessian invertibility, and Newton identities on `expQuadCost`, the bounded-gradient
   Lyapunov family `expNormalizedLyap`, smoothness/derivative bounds for
   `expTheta`, coupled global solutions `(ζ, x)` from arbitrary `(x₀, ζ₀)` and
   `σ > 0`, and direct instantiation of Theorem 2 with quadratic suboptimality bounds.

## Main declarations

* `timeVaryingOpt_dirtyDeriv_ios`,
  `timeVaryingOpt_dirtyDeriv_ios_of_contDiff`,
  `timeVaryingOpt_dirtyDeriv_ios_scalar`.
* `expSinSignal`, `contDiff_expSinSignal`,
  `iteratedDeriv_expSinSignal`, `abs_iteratedDeriv_expSinSignal_le`,
  `essSupNormIci_iteratedDeriv_expSinSignal_le`,
  `existsUnique_isDirtyDerivSol_expSinSignal`,
  `dirtyDeriv_expSinSignal_limsup_le`,
  `dirtyDeriv_expSinSignal_orderOne_gain_5_and_20`,
  `dirtyDeriv_orderOne_noisy_bound`.
* `expQuadCost`, `expNewtonField`, `expTheta`,
  `expNormalizedLyap`, `expAlpha1`, `expAlpha3`,
  `strongConvexOn_expQuadCost`, `existsUnique_minimizer_expQuadCost`,
  `newton_identities_expQuadCost`,
  `isISSLyapunovFamily_expNormalizedLyap`,
  `norm_fderiv_expNormalizedLyap_right_le`, `contDiff_expTheta`,
  `norm_iteratedDeriv_expTheta_le`, `existsUnique_expClosedLoopSol`,
  `expClosedLoop_dirtyDeriv_ios`.

## Source correspondence

* `main.tex`:
  - Section 5 (`\label{cor:final}`, Eq. `(16)`–`(17)`):
    `timeVaryingOpt_dirtyDeriv_ios`,
    `timeVaryingOpt_dirtyDeriv_ios_of_contDiff`,
    `timeVaryingOpt_dirtyDeriv_ios_scalar`.
  - Section 6.1 (lines 569–588): `expSinSignal`,
    `existsUnique_isDirtyDerivSol_expSinSignal`,
    `dirtyDeriv_expSinSignal_limsup_le`,
    `dirtyDeriv_expSinSignal_orderOne_gain_5_and_20`,
    `dirtyDeriv_orderOne_noisy_bound`.
  - Section 6.2 (lines 590–615): `expQuadCost`, `expNewtonField`,
    `expTheta`, `expNormalizedLyap`,
    `strongConvexOn_expQuadCost`, `isISSLyapunovFamily_expNormalizedLyap`,
    `existsUnique_expClosedLoopSol`, `expClosedLoop_dirtyDeriv_ios`.

## Formalization Notes

* Section 5 writes $\widehat{\theta}_1 : \mathbb{T} \to \Theta$ for the
  parameter derivative estimate (an element of $\mathbb{R}^p$ rather than $\Theta$) and requires
  `essSupNormIci (iteratedDeriv (k + 1) θ) 0 ≠ ⊤` alongside the Lemma 1 hypotheses.
* Section 6.2's $V_N(x, \theta) = \frac{1}{2}\|x - \theta\|^2$ has unbounded $\nabla_\theta V_N$
  in $x$; `expNormalizedLyap` ($V(x,\theta) = \sqrt{1 + \|x - \theta\|^2} - 1$)
  preserves the Newton drift and `(16)` while satisfying $\|\nabla_\theta V(x, \theta)\| \le 1$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2403_19088

/-! ## 1. Section 5 — Theorem 2 (`\label{cor:final}`, Eq. (16)–(17)) -/

section SectionFive

private lemma continuousOn_ddEstimate_zero {k : ℕ} (hk : 1 ≤ k) {σ : ℝ}
    {w : ℝ → ℝ} {ζ : ℝ → DirtyDerivState k}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hζ : IsDirtyDerivSol k σ w ζ) :
    ContinuousOn (fun t ↦ ddEstimate k σ (ζ t) (w t) ⟨0, hk⟩) (Set.Ici 0) := by
  have hζc : ContinuousOn (fun t ↦ ζ t ⟨0, hk⟩ ⟨0, Nat.succ_pos 0⟩) (Set.Ici 0) :=
    fun t ht ↦ ((hζ t ht ⟨0, hk⟩ ⟨0, Nat.succ_pos 0⟩).continuousAt).continuousWithinAt
  rw [show (fun t ↦ ddEstimate k σ (ζ t) (w t) ⟨0, hk⟩) =
      fun t ↦ ζ t ⟨0, hk⟩ ⟨0, Nat.succ_pos 0⟩ + σ ^ (0 + 1) * w t by ext t; simp]
  exact hζc.add (continuousOn_const.mul hw_cont)

private lemma continuousOn_vecDdEstimate_zero {p k : ℕ} (hk : 1 ≤ k) {σ : ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin p)} {ζ : ℝ → VecDirtyDerivState p k}
    (hθ_cont : ContinuousOn θ (Set.Ici 0)) (hζ : IsVecDirtyDerivSol p k σ θ ζ) :
    ContinuousOn (fun t ↦ vecDdEstimate p k σ (ζ t) (θ t) ⟨0, hk⟩) (Set.Ici 0) := by
  rw [show (fun t ↦ vecDdEstimate p k σ (ζ t) (θ t) ⟨0, hk⟩) =
      fun t ↦ WithLp.toLp 2 (fun ℓ ↦ ddEstimate k σ (ζ t ℓ) (θ t ℓ) ⟨0, hk⟩) by
        ext t ℓ; simp]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp_continuousOn <|
    continuousOn_pi.mpr fun ℓ ↦ continuousOn_ddEstimate_zero hk
      ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) ℓ).comp_continuousOn hθ_cont) (hζ ℓ)

private lemma continuousOn_iteratedDeriv_zero_and_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (hk : 1 ≤ k) {θ : ℝ → F}
    (hθ : ∀ m ≤ k, ∀ t ≥ (0 : ℝ),
      HasDerivAt (iteratedDeriv m θ) (iteratedDeriv (m + 1) θ t) t) :
    ContinuousOn θ (Set.Ici 0) ∧ ContinuousOn (deriv θ) (Set.Ici 0) :=
  ⟨fun t ht ↦ by have hd := hθ 0 (Nat.zero_le k) t ht; rw [iteratedDeriv_zero] at hd
                 exact hd.continuousAt.continuousWithinAt,
   fun t ht ↦ by have hd := hθ 1 hk t ht; rw [iteratedDeriv_one] at hd
                 exact hd.continuousAt.continuousWithinAt⟩

private lemma timeVaryingOpt_cascade_aux
    {E P S Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z]
    {k : ℕ} (hk : 1 ≤ k)
    {g : E → P → E} {Θ : Set P} {xStar : P → E} {V : E → P → ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} {M : ℝ}
    (hV : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄)
    (hV_diff : Differentiable ℝ (Function.uncurry V))
    (hM_nn : 0 ≤ M)
    (hM : ∀ x : E, ∀ θ ∈ Θ, ‖fderiv ℝ (fun τ ↦ V x τ) θ‖ ≤ M)
    (γ₀ α₀ : ℝ) (hγ₀ : 0 < γ₀) (hα₀ : 0 < α₀)
    (est : ℝ → (ℝ → P) → (ℝ → S) → ℝ → P)
    (isSol : ℝ → (ℝ → P) → (ℝ → S) → Prop)
    (err₀ : ℝ → (ℝ → P) → (ℝ → S) → Z)
    (hest_cont : ∀ {σ : ℝ} (θ : ℝ → P) (ζ : ℝ → S), ContinuousOn θ (Set.Ici 0) →
      isSol σ θ ζ → ContinuousOn (fun t ↦ est σ θ ζ t) (Set.Ici 0))
    (hlin : ∀ {σ : ℝ}, 0 < σ → ∃ C > (0 : ℝ), ∀ (θ : ℝ → P) (ζ : ℝ → S),
      (∀ m ≤ k, ∀ t ≥ (0 : ℝ), HasDerivAt (iteratedDeriv m θ) (iteratedDeriv (m + 1) θ t) t) →
      isSol σ θ ζ → ∀ t ≥ (0 : ℝ),
        eLpNormEssSup (iteratedDeriv (k + 1) θ) (volume.restrict (Icc 0 t)) ≠ ⊤ →
        ‖est σ θ ζ t - deriv θ t‖ ≤
          C * ‖err₀ σ θ ζ‖ * Real.exp (-γ₀ * σ * t) + (α₀ / σ ^ k) *
            (eLpNormEssSup (iteratedDeriv (k + 1) θ) (volume.restrict (Icc 0 t))).toReal) :
    ∃ κ' : ℝ → ℝ, ODE.IsClassK κ' ∧
      ∀ {σ : ℝ}, 0 < σ → ∀ (θ : ℝ → P) (u : ℝ → E) (x : ℝ → E) (ζ : ℝ → S),
        (∀ t ≥ (0 : ℝ), θ t ∈ Θ) →
        (∀ m ≤ k, ∀ t ≥ (0 : ℝ),
          HasDerivAt (iteratedDeriv m θ) (iteratedDeriv (m + 1) θ t) t) →
        essSupNormIci (iteratedDeriv (k + 1) θ) 0 ≠ ⊤ →
        ContinuousOn u (Set.Ici 0) →
        IsOptODESolFrom g θ u 0 x →
        isSol σ θ ζ →
        (∀ t ≥ (0 : ℝ), fderiv ℝ (fun z ↦ V z (θ t)) (x t) (u t) +
          fderiv ℝ (fun τ ↦ V (x t) τ) (θ t) (est σ θ ζ t) ≤ 0) →
        ∃ β' : ℝ → ℝ → ℝ, ODE.IsClassKL β' ∧
          ∀ t ≥ (0 : ℝ), ‖WithLp.toLp 2 (x t - xStar (θ t), est σ θ ζ t - deriv θ t)‖ ≤
            β' ‖WithLp.toLp 2 (x 0 - xStar (θ 0), err₀ σ θ ζ)‖ t +
              κ' ((essSupNormIci (iteratedDeriv (k + 1) θ) 0).toReal / σ ^ k) := by
  obtain ⟨β, κ, hβ, hκ, hred⟩ := lyapunov_redesign hV hV_diff hM_nn hM
  obtain ⟨κ_cas, hκ_cas, hcas⟩ := cascade_iss_exp_ios (E₁ := E) (E₂ := P) (E₃ := Z) hβ hκ
  refine ⟨fun r ↦ κ_cas (α₀ * r), hκ_cas.comp (ODE.isClassK_mul_left hα₀), ?_⟩
  intro σ hσ θ u x ζ hθ_mem hθ_deriv hθ_top hu_cont hx hζ hinput
  obtain ⟨C, hC_pos, hbd⟩ := hlin hσ
  let e₁ : ℝ → P := fun t ↦ est σ θ ζ t - deriv θ t
  obtain ⟨hθ_cont, hdθ_cont⟩ := continuousOn_iteratedDeriv_zero_and_deriv hk hθ_deriv
  have he₁_cont : ContinuousOn e₁ (Set.Ici 0) := (hest_cont θ ζ hθ_cont hζ).sub hdθ_cont
  have hx_iss : ∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t → essSupNormOn e₁ t₀ t ≠ ⊤ →
      ‖x t - xStar (θ t)‖ ≤
        β ‖x t₀ - xStar (θ t₀)‖ (t - t₀) + κ (essSupNormOn e₁ t₀ t).toReal := by
    intro t₀ t ht₀ ht₀t hfin
    refine hred θ (deriv θ) u e₁ x t₀ ht₀ (fun s hs ↦ hθ_mem s (ht₀.trans hs))
      (fun s hs ↦ ?_) (hu_cont.mono (Set.Ici_subset_Ici.mpr ht₀))
      (he₁_cont.mono (Set.Ici_subset_Ici.mpr ht₀)) (hx.shift ht₀)
      (fun s hs ↦ by simpa only [e₁, add_sub_cancel] using hinput s (ht₀.trans hs)) t ht₀t hfin
    simpa only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] using
      hθ_deriv 0 (Nat.zero_le k) s (ht₀.trans hs)
  let D : ℝ := α₀ * ((essSupNormIci (iteratedDeriv (k + 1) θ) 0).toReal / σ ^ k)
  have hD_nn : 0 ≤ D := mul_nonneg hα₀.le (div_nonneg ENNReal.toReal_nonneg (pow_nonneg hσ.le k))
  refine hcas hC_pos hγ₀ hσ hD_nn hx_iss fun t ht ↦ ?_
  have hess_le := essSupNormOn_le_essSupNormIci (iteratedDeriv (k + 1) θ) 0 t
  have h1 := hbd θ ζ hθ_deriv hζ t ht (ne_top_of_le_ne_top hθ_top hess_le)
  have hle := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hθ_top hess_le)
    (div_nonneg hα₀.le (pow_nonneg hσ.le k))
  rw [show (α₀ / σ ^ k) * (essSupNormIci (iteratedDeriv (k + 1) θ) 0).toReal = D by
    dsimp [D]; ring, essSupNormOn_def] at hle
  exact h1.trans (add_le_add le_rfl hle)

/-- **Theorem 2 (`\label{cor:final}`, Eq. `(16)`–`(17)`)**: interconnecting an ISS
Lyapunov-redesigned optimization ODE with the `p`-channel `k`-th order vector dirty-derivative
estimator yields an input-to-output stable (IOS) composite system in
`WithLp.toLp 2 (x - xStar ∘ θ, e₁)` with respect to `‖θ^{(k+1)}‖_{L^\infty([0, ∞))} / σ ^ k`. The
asymptotic gain `κ'` belongs to `ODE.IsClassK` and depends solely on `(α₁, α₃, M, p, k)`
(independent of `σ, θ, u, x, ζ`). -/
theorem timeVaryingOpt_dirtyDeriv_ios {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p k : ℕ} (hk : 1 ≤ k)
    {g : E → EuclideanSpace ℝ (Fin p) → E}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {xStar : EuclideanSpace ℝ (Fin p) → E}
    {V : E → EuclideanSpace ℝ (Fin p) → ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} {M : ℝ}
    (hV : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄)
    (hV_diff : Differentiable ℝ (Function.uncurry V))
    (hM_nn : 0 ≤ M)
    (hM : ∀ x : E, ∀ θ ∈ Θ, ‖fderiv ℝ (fun τ ↦ V x τ) θ‖ ≤ M) :
    ∃ κ' : ℝ → ℝ, ODE.IsClassK κ' ∧
      ∀ {σ : ℝ}, 0 < σ →
      ∀ (θ : ℝ → EuclideanSpace ℝ (Fin p)) (u : ℝ → E) (x : ℝ → E)
        (ζ : ℝ → VecDirtyDerivState p k),
        (∀ t ≥ (0 : ℝ), θ t ∈ Θ) →
        (∀ m ≤ k, ∀ t ≥ (0 : ℝ),
          HasDerivAt (iteratedDeriv m θ) (iteratedDeriv (m + 1) θ t) t) →
        essSupNormIci (iteratedDeriv (k + 1) θ) 0 ≠ ⊤ →
        ContinuousOn u (Set.Ici 0) →
        IsOptODESolFrom g θ u 0 x →
        IsVecDirtyDerivSol p k σ θ ζ →
        (∀ t ≥ (0 : ℝ), fderiv ℝ (fun z ↦ V z (θ t)) (x t) (u t) +
          fderiv ℝ (fun τ ↦ V (x t) τ) (θ t)
            (vecDdEstimate p k σ (ζ t) (θ t) ⟨0, hk⟩) ≤ 0) →
        ∃ β' : ℝ → ℝ → ℝ, ODE.IsClassKL β' ∧
          let e₁ : ℝ → EuclideanSpace ℝ (Fin p) :=
            fun t ↦ vecDdEstimate p k σ (ζ t) (θ t) ⟨0, hk⟩ - deriv θ t
          let xTilde : ℝ → E := fun t ↦ x t - xStar (θ t)
          let xₑ₀ := vecDirtyDerivStateToLp p k (vecDdErrorState p k σ θ ζ 0)
          ∀ t ≥ (0 : ℝ), ‖WithLp.toLp 2 (xTilde t, e₁ t)‖ ≤
            β' ‖WithLp.toLp 2 (xTilde 0, xₑ₀)‖ t +
              κ' ((essSupNormIci (iteratedDeriv (k + 1) θ) 0).toReal / σ ^ k) := by
  obtain ⟨γ, α, hγα_pos, hvec⟩ := vecDirtyDeriv_error_bound_linear p
  let i₀ : Fin k := ⟨0, hk⟩
  refine timeVaryingOpt_cascade_aux hk hV hV_diff hM_nn hM (γ i₀) (α i₀)
    (hγα_pos i₀).1 (hγα_pos i₀).2 (fun σ θ ζ t ↦ vecDdEstimate p k σ (ζ t) (θ t) i₀)
    (IsVecDirtyDerivSol p k)
    (fun σ θ ζ ↦ vecDirtyDerivStateToLp p k (vecDdErrorState p k σ θ ζ 0))
    (fun _ _ hθ hζ ↦ continuousOn_vecDdEstimate_zero hk hθ hζ)
    fun {σ} hσ ↦ ?_
  obtain ⟨C_σ, hC_pos, hbd⟩ := hvec hσ
  refine ⟨C_σ i₀, hC_pos i₀, fun θ ζ hθ hζ t ht htop ↦ ?_⟩
  simpa only [i₀, Nat.sub_zero, zero_add, iteratedDeriv_one] using hbd θ ζ hθ hζ t ht htop i₀

/-- **`ContDiff` corollary of Theorem 2**: replacing the pointwise
iterated-derivative hypotheses on `θ` with `ContDiff ℝ (k + 1 : ℕ) θ`. -/
theorem timeVaryingOpt_dirtyDeriv_ios_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p k : ℕ} (hk : 1 ≤ k)
    {g : E → EuclideanSpace ℝ (Fin p) → E}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {xStar : EuclideanSpace ℝ (Fin p) → E}
    {V : E → EuclideanSpace ℝ (Fin p) → ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} {M : ℝ}
    (hV : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄)
    (hV_diff : Differentiable ℝ (Function.uncurry V))
    (hM_nn : 0 ≤ M)
    (hM : ∀ x : E, ∀ θ ∈ Θ, ‖fderiv ℝ (fun τ ↦ V x τ) θ‖ ≤ M) :
    ∃ κ' : ℝ → ℝ, ODE.IsClassK κ' ∧
      ∀ {σ : ℝ}, 0 < σ →
      ∀ (θ : ℝ → EuclideanSpace ℝ (Fin p)) (u : ℝ → E) (x : ℝ → E)
        (ζ : ℝ → VecDirtyDerivState p k),
        (∀ t ≥ (0 : ℝ), θ t ∈ Θ) →
        ContDiff ℝ (k + 1 : ℕ) θ →
        essSupNormIci (iteratedDeriv (k + 1) θ) 0 ≠ ⊤ →
        ContinuousOn u (Set.Ici 0) →
        IsOptODESolFrom g θ u 0 x →
        IsVecDirtyDerivSol p k σ θ ζ →
        (∀ t ≥ (0 : ℝ), fderiv ℝ (fun z ↦ V z (θ t)) (x t) (u t) +
          fderiv ℝ (fun τ ↦ V (x t) τ) (θ t)
            (vecDdEstimate p k σ (ζ t) (θ t) ⟨0, hk⟩) ≤ 0) →
        ∃ β' : ℝ → ℝ → ℝ, ODE.IsClassKL β' ∧
          let e₁ : ℝ → EuclideanSpace ℝ (Fin p) :=
            fun t ↦ vecDdEstimate p k σ (ζ t) (θ t) ⟨0, hk⟩ - deriv θ t
          let xTilde : ℝ → E := fun t ↦ x t - xStar (θ t)
          let xₑ₀ := vecDirtyDerivStateToLp p k (vecDdErrorState p k σ θ ζ 0)
          ∀ t ≥ (0 : ℝ), ‖WithLp.toLp 2 (xTilde t, e₁ t)‖ ≤
            β' ‖WithLp.toLp 2 (xTilde 0, xₑ₀)‖ t +
              κ' ((essSupNormIci (iteratedDeriv (k + 1) θ) 0).toReal / σ ^ k) := by
  obtain ⟨κ', hκ', hmain⟩ := timeVaryingOpt_dirtyDeriv_ios hk hV hV_diff hM_nn hM
  exact ⟨κ', hκ', fun hσ θ u x ζ hθ_mem hθ_cd ↦
    hmain hσ θ u x ζ hθ_mem (fun m hm t _ ↦ hasDerivAt_iteratedDeriv_of_contDiff hθ_cd m hm t)⟩

/-- **Scalar-parameter Theorem 2 (`\label{cor:final}`, `P = ℝ`)**: interconnecting an ISS
Lyapunov-redesigned optimization ODE with the scalar `k`-th order dirty-derivative estimator
`IsDirtyDerivSol` yields an IOS composite bound with universal gain `κ'` depending only on
`(α₁, α₃, M, k)`. -/
theorem timeVaryingOpt_dirtyDeriv_ios_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 1 ≤ k)
    {g : E → ℝ → E} {Θ : Set ℝ} {xStar : ℝ → E} {V : E → ℝ → ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} {M : ℝ}
    (hV : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄)
    (hV_diff : Differentiable ℝ (Function.uncurry V))
    (hM_nn : 0 ≤ M)
    (hM : ∀ x : E, ∀ w ∈ Θ, ‖fderiv ℝ (fun τ ↦ V x τ) w‖ ≤ M) :
    ∃ κ' : ℝ → ℝ, ODE.IsClassK κ' ∧
      ∀ {σ : ℝ}, 0 < σ →
      ∀ (w : ℝ → ℝ) (u : ℝ → E) (x : ℝ → E) (ζ : ℝ → DirtyDerivState k),
        (∀ t ≥ (0 : ℝ), w t ∈ Θ) →
        (∀ m ≤ k, ∀ t ≥ (0 : ℝ),
          HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w t) t) →
        essSupNormIci (iteratedDeriv (k + 1) w) 0 ≠ ⊤ →
        ContinuousOn u (Set.Ici 0) →
        IsOptODESolFrom g w u 0 x →
        IsDirtyDerivSol k σ w ζ →
        (∀ t ≥ (0 : ℝ), fderiv ℝ (fun z ↦ V z (w t)) (x t) (u t) +
          fderiv ℝ (fun τ ↦ V (x t) τ) (w t)
            (ddEstimate k σ (ζ t) (w t) ⟨0, hk⟩) ≤ 0) →
        ∃ β' : ℝ → ℝ → ℝ, ODE.IsClassKL β' ∧
          let e₁ : ℝ → ℝ := fun t ↦ ddEstimate k σ (ζ t) (w t) ⟨0, hk⟩ - deriv w t
          let xTilde : ℝ → E := fun t ↦ x t - xStar (w t)
          let xₑ₀ := dirtyDerivStateToLp k (ddErrorState k σ w ζ 0)
          ∀ t ≥ (0 : ℝ), ‖WithLp.toLp 2 (xTilde t, e₁ t)‖ ≤
            β' ‖WithLp.toLp 2 (xTilde 0, xₑ₀)‖ t +
              κ' ((essSupNormIci (iteratedDeriv (k + 1) w) 0).toReal / σ ^ k) := by
  obtain ⟨γ, α, hγα_pos, hscal⟩ := dirtyDeriv_error_bound_linear
  let i₀ : Fin k := ⟨0, hk⟩
  refine timeVaryingOpt_cascade_aux hk hV hV_diff hM_nn hM (γ i₀) (α i₀)
    (hγα_pos i₀).1 (hγα_pos i₀).2 (fun σ w ζ t ↦ ddEstimate k σ (ζ t) (w t) i₀)
    (IsDirtyDerivSol k) (fun σ w ζ ↦ dirtyDerivStateToLp k (ddErrorState k σ w ζ 0))
    (fun _ _ hw hζ ↦ continuousOn_ddEstimate_zero hk hw hζ) fun {σ} hσ ↦ ?_
  obtain ⟨C_σ, hC_pos, hbd⟩ := hscal hσ
  refine ⟨C_σ i₀, hC_pos i₀, fun w ζ hw hζ t ht htop ↦ ?_⟩
  simpa only [Real.norm_eq_abs, i₀, Nat.sub_zero, zero_add, iteratedDeriv_one] using
    hbd w ζ hw hζ t ht htop i₀

end SectionFive

/-! ## 2. Section 6.1 — Derivative Tracking of $w(t) = \sin(5t - 2)$ and Bounded Noise -/

section SectionSixDerivTracking

/-- Experimental sinusoidal test signal $w(t) = \sin(5t - 2)$ from Section 6.1. -/
noncomputable def expSinSignal (t : ℝ) : ℝ := Real.sin (5 * t - 2)

/-- Definitional unfolding of `expSinSignal`. -/
theorem expSinSignal_def (t : ℝ) : expSinSignal t = Real.sin (5 * t - 2) := rfl

/-- Evaluation formula for `expSinSignal`. -/
@[simp, grind =]
theorem expSinSignal_apply (t : ℝ) : expSinSignal t = Real.sin (5 * t - 2) := rfl

private lemma iteratedDeriv_sin_affine (a b : ℝ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ Real.sin (a * s - b)) t =
      a ^ m * iteratedDeriv m Real.sin (a * t - b) := by
  have hs : ContDiff ℝ m (fun z : ℝ ↦ Real.sin (z - b)) :=
    Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)
  rw [show (fun s : ℝ ↦ Real.sin (a * s - b)) = fun s ↦ (fun z ↦ Real.sin (z - b)) (a * s) from rfl,
    iteratedDeriv_comp_const_mul hs a, iteratedDeriv_comp_sub_const]

private lemma iteratedDeriv_cos_affine (a b : ℝ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ Real.cos (a * s - b)) t =
      a ^ m * iteratedDeriv m Real.cos (a * t - b) := by
  have hs : ContDiff ℝ m (fun z : ℝ ↦ Real.cos (z - b)) :=
    Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)
  rw [show (fun s : ℝ ↦ Real.cos (a * s - b)) = fun s ↦ (fun z ↦ Real.cos (z - b)) (a * s) from rfl,
    iteratedDeriv_comp_const_mul hs a, iteratedDeriv_comp_sub_const]

/-- Smoothness (`C^∞`) of `expSinSignal`. -/
theorem contDiff_expSinSignal (n : WithTop ℕ∞) : ContDiff ℝ n expSinSignal :=
  Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- Exact `m`-th derivative formula for `expSinSignal`. -/
theorem iteratedDeriv_expSinSignal (m : ℕ) (t : ℝ) :
    iteratedDeriv m expSinSignal t = 5 ^ m * iteratedDeriv m Real.sin (5 * t - 2) :=
  iteratedDeriv_sin_affine 5 2 m t

/-- First derivative `deriv expSinSignal t = 5 * Real.cos (5 * t - 2)`. -/
theorem deriv_expSinSignal (t : ℝ) : deriv expSinSignal t = 5 * Real.cos (5 * t - 2) := by
  rw [← iteratedDeriv_one, iteratedDeriv_expSinSignal 1 t]
  simp

/-- Uniform bound `|iteratedDeriv m expSinSignal t| ≤ 5 ^ m` for all `m : ℕ` and `t : ℝ`. -/
theorem abs_iteratedDeriv_expSinSignal_le (m : ℕ) (t : ℝ) :
    |iteratedDeriv m expSinSignal t| ≤ 5 ^ m := by
  rw [iteratedDeriv_expSinSignal, abs_mul, abs_of_nonneg (by positivity)]
  calc 5 ^ m * |iteratedDeriv m Real.sin (5 * t - 2)|
    _ ≤ 5 ^ m * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_sin_le_one m _) (by positivity)
    _ = 5 ^ m := mul_one _

/-- Global `L^∞([0, ∞))` bound for the `(k + 1)`-th derivative of `expSinSignal`. -/
theorem essSupNormIci_iteratedDeriv_expSinSignal_le (k : ℕ) :
    essSupNormIci (iteratedDeriv (k + 1) expSinSignal) 0 ≤ ENNReal.ofReal (5 ^ (k + 1)) :=
  essSupNormIci_le_of_ae_bound (ae_restrict_of_forall_mem measurableSet_Ici fun t _ ↦ by
    simpa only [Real.norm_eq_abs] using abs_iteratedDeriv_expSinSignal_le (k + 1) t)

/-- Finiteness of `essSupNormIci (iteratedDeriv (k + 1) expSinSignal) 0`. -/
theorem essSupNormIci_iteratedDeriv_expSinSignal_ne_top (k : ℕ) :
    essSupNormIci (iteratedDeriv (k + 1) expSinSignal) 0 ≠ ⊤ :=
  ((essSupNormIci_iteratedDeriv_expSinSignal_le k).trans_lt ENNReal.ofReal_lt_top).ne

/-- Real-valued `L^∞([0, ∞))` bound `(essSupNormIci ...).toReal ≤ 5 ^ (k + 1)`. -/
theorem toReal_essSupNormIci_iteratedDeriv_expSinSignal_le (k : ℕ) :
    (essSupNormIci (iteratedDeriv (k + 1) expSinSignal) 0).toReal ≤ 5 ^ (k + 1) :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (essSupNormIci_iteratedDeriv_expSinSignal_le k)

/-- Global existence and uniqueness of the `k`-th order dirty-derivative estimator driven by
`expSinSignal` for every `σ : ℝ` and initial filter state `ζ₀`. -/
theorem existsUnique_isDirtyDerivSol_expSinSignal (k : ℕ) (σ : ℝ) (ζ₀ : DirtyDerivState k) :
    ∃ ζ : ℝ → DirtyDerivState k, ζ 0 = ζ₀ ∧ IsDirtyDerivSol k σ expSinSignal ζ ∧
      ∀ ζ' : ℝ → DirtyDerivState k, ζ' 0 = ζ₀ → IsDirtyDerivSol k σ expSinSignal ζ' →
        Set.EqOn ζ' ζ (Set.Ici 0) :=
  existsUnique_isDirtyDerivSol k σ (contDiff_expSinSignal ⊤).continuous ζ₀

/-- Instantiation of Theorem 1 (`dirtyDeriv_limsup_le`) on `expSinSignal`:
for `1 ≤ k`, there exist positive constants `α : Fin k → ℝ` independent of `(σ, ζ)` such that
`limsup_{t → ∞} |ddEstimate k σ (ζ t) (expSinSignal t) i - expSinSignal^{(i+1)}(t)| ≤
(α i / σ ^ (k - i)) * 5 ^ (k + 1)` for every `σ > 0`. -/
theorem dirtyDeriv_expSinSignal_limsup_le {k : ℕ} :
    ∃ α : Fin k → ℝ, (∀ i, 0 < α i) ∧
      ∀ {σ : ℝ}, 0 < σ → ∀ ζ : ℝ → DirtyDerivState k,
        IsDirtyDerivSol k σ expSinSignal ζ →
        ∀ i : Fin k,
          atTop.IsBoundedUnder (· ≤ ·)
            (fun t ↦ |ddEstimate k σ (ζ t) (expSinSignal t) i -
              iteratedDeriv (i.1 + 1) expSinSignal t|) ∧
          atTop.IsCoboundedUnder (· ≤ ·)
            (fun t ↦ |ddEstimate k σ (ζ t) (expSinSignal t) i -
              iteratedDeriv (i.1 + 1) expSinSignal t|) ∧
          Filter.limsup
            (fun t ↦ |ddEstimate k σ (ζ t) (expSinSignal t) i -
              iteratedDeriv (i.1 + 1) expSinSignal t|) atTop ≤
            (α i / σ ^ (k - i.1)) * 5 ^ (k + 1) := by
  obtain ⟨α, hα_pos, hlim⟩ := dirtyDeriv_limsup_le
  refine ⟨α, hα_pos, fun {σ} hσ ζ hζ i ↦ ?_⟩
  obtain ⟨hbdd, hcobdd, hle⟩ := hlim hσ expSinSignal ζ
    (fun m hm t _ ↦ hasDerivAt_iteratedDeriv_of_contDiff
      (contDiff_expSinSignal (k + 1 : ℕ)) m hm t)
    hζ (essSupNormIci_iteratedDeriv_expSinSignal_ne_top k) i
  exact ⟨hbdd, hcobdd, hle.trans (mul_le_mul_of_nonneg_left
    (toReal_essSupNormIci_iteratedDeriv_expSinSignal_le k)
    (div_nonneg (hα_pos i).le (pow_nonneg hσ.le _)))⟩

/-- Section 6.1 concrete first-order instantiation (`k = 1`, `ζ₀ = 0`) at gains `σ = 5` and
`σ = 20` on `w(t) = sin(5t - 2)`: unique solutions `ζ₅`, `ζ₂₀` exist and satisfy the Theorem 1
asymptotic bounds `5 * α₀` and `(5 / 4) * α₀` (`(5 / 4) * α₀ < 5 * α₀`), with exact target
derivative `5 * Real.cos (5 * t - 2)`. -/
theorem dirtyDeriv_expSinSignal_orderOne_gain_5_and_20 :
    ∃ γ₀ α₀ : ℝ, 0 < γ₀ ∧ 0 < α₀ ∧
      ∃ ζ₅ ζ₂₀ : ℝ → DirtyDerivState 1,
        ζ₅ 0 = 0 ∧ ζ₂₀ 0 = 0 ∧
        IsDirtyDerivSol 1 5 expSinSignal ζ₅ ∧
        IsDirtyDerivSol 1 20 expSinSignal ζ₂₀ ∧
        (∃ C₅ > (0 : ℝ), ∀ t ≥ (0 : ℝ),
          |ddEstimate 1 5 (ζ₅ t) (expSinSignal t) 0 - 5 * Real.cos (5 * t - 2)| ≤
            C₅ * ‖dirtyDerivStateToLp 1 (ddErrorState 1 5 expSinSignal ζ₅ 0)‖ *
              Real.exp (-γ₀ * 5 * t) + 5 * α₀) ∧
        (∃ C₂₀ > (0 : ℝ), ∀ t ≥ (0 : ℝ),
          |ddEstimate 1 20 (ζ₂₀ t) (expSinSignal t) 0 - 5 * Real.cos (5 * t - 2)| ≤
            C₂₀ * ‖dirtyDerivStateToLp 1 (ddErrorState 1 20 expSinSignal ζ₂₀ 0)‖ *
              Real.exp (-γ₀ * 20 * t) + (5 / 4 : ℝ) * α₀) ∧
        Filter.limsup
          (fun t ↦ |ddEstimate 1 5 (ζ₅ t) (expSinSignal t) 0 - 5 * Real.cos (5 * t - 2)|)
          atTop ≤ 5 * α₀ ∧
        Filter.limsup
          (fun t ↦ |ddEstimate 1 20 (ζ₂₀ t) (expSinSignal t) 0 - 5 * Real.cos (5 * t - 2)|)
          atTop ≤ (5 / 4 : ℝ) * α₀ ∧
        (5 / 4 : ℝ) * α₀ < 5 * α₀ := by
  obtain ⟨γ, α, hγα_pos, hlin⟩ := dirtyDeriv_error_bound_linear (k := 1)
  obtain ⟨αL, _, hlim⟩ := dirtyDeriv_expSinSignal_limsup_le (k := 1)
  let γ₀ : ℝ := γ 0; let α₀ : ℝ := max (α 0) (αL 0)
  obtain ⟨ζ₅, hζ₅₀, hζ₅_sol, _⟩ := existsUnique_isDirtyDerivSol_expSinSignal 1 5 0
  obtain ⟨ζ₂₀, hζ₂₀₀, hζ₂₀_sol, _⟩ := existsUnique_isDirtyDerivSol_expSinSignal 1 20 0
  have hpt : ∀ {σ : ℝ} (hσ : 0 < σ) (ζ : ℝ → DirtyDerivState 1),
      IsDirtyDerivSol 1 σ expSinSignal ζ → ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ),
        |ddEstimate 1 σ (ζ t) (expSinSignal t) 0 - 5 * Real.cos (5 * t - 2)| ≤
          C * ‖dirtyDerivStateToLp 1 (ddErrorState 1 σ expSinSignal ζ 0)‖ *
            Real.exp (-γ₀ * σ * t) + (25 / σ) * α₀ := by
    intro σ hσ ζ hζ
    obtain ⟨C_vec, hC_pos, hbd⟩ := hlin hσ
    refine ⟨C_vec 0, hC_pos 0, fun t ht ↦ ?_⟩
    have hess := essSupNormOn_le_essSupNormIci (iteratedDeriv 2 expSinSignal) 0 t
    have h1 := hbd expSinSignal ζ (fun m hm s _ ↦ hasDerivAt_iteratedDeriv_of_contDiff
      (contDiff_expSinSignal (2 : ℕ)) m hm s) hζ t ht
      (ne_top_of_le_ne_top (essSupNormIci_iteratedDeriv_expSinSignal_ne_top 1) hess) 0
    rw [Fin.val_zero, zero_add, iteratedDeriv_one, deriv_expSinSignal, Nat.sub_zero, pow_one] at h1
    have h3 := toReal_essSupNormIci_iteratedDeriv_expSinSignal_le 1
    norm_num at h3
    have hto :=
      (ENNReal.toReal_mono (essSupNormIci_iteratedDeriv_expSinSignal_ne_top 1) hess).trans h3
    have h2 : (α 0 / σ) * (eLpNormEssSup (iteratedDeriv 2 expSinSignal)
        (volume.restrict (Icc 0 t))).toReal ≤ (25 / σ) * α₀ :=
      (mul_le_mul_of_nonneg_left hto (div_nonneg (hγα_pos 0).2.le hσ.le)).trans
        (by rw [show (α 0 / σ) * 25 = (25 / σ) * α 0 by ring]
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg (by norm_num) hσ.le))
    exact h1.trans (add_le_add le_rfl h2)
  obtain ⟨C₅, hC₅, hpt₅⟩ := hpt (by norm_num : (0 : ℝ) < 5) ζ₅ hζ₅_sol
  obtain ⟨C₂₀, hC₂₀, hpt₂₀⟩ := hpt (by norm_num : (0 : ℝ) < 20) ζ₂₀ hζ₂₀_sol
  have hlim₅ := (hlim (by norm_num : (0 : ℝ) < 5) ζ₅ hζ₅_sol 0).2.2
  have hlim₂₀ := (hlim (by norm_num : (0 : ℝ) < 20) ζ₂₀ hζ₂₀_sol 0).2.2
  simp only [Fin.val_zero, zero_add, iteratedDeriv_one, deriv_expSinSignal, Nat.sub_zero,
    pow_one] at hlim₅ hlim₂₀
  have hαL_le : αL 0 ≤ α₀ := le_max_right _ _
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le (hγα_pos 0).2 (le_max_left _ _)
  refine ⟨γ₀, α₀, (hγα_pos 0).1, hα₀_pos, ζ₅, ζ₂₀, hζ₅₀, hζ₂₀₀, hζ₅_sol, hζ₂₀_sol,
    ⟨C₅, hC₅, fun t ht ↦ by simpa only [show (25 / 5 : ℝ) = 5 by norm_num] using hpt₅ t ht⟩,
    ⟨C₂₀, hC₂₀, fun t ht ↦ by
      simpa only [show (25 / 20 : ℝ) = 5 / 4 by norm_num] using hpt₂₀ t ht⟩,
    hlim₅.trans (by nlinarith), hlim₂₀.trans (by nlinarith), by linarith⟩

private lemma ddFilterInputVec_one_zero (σ : ℝ) :
    ddFilterInputVec 1 σ (0 : Fin 1) = -(σ ^ 2) := by
  rw [ddFilterInputVec_def, Matrix.neg_mulVec, Pi.neg_apply, pow_two, ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, ddCompanionMatrix_apply, ddInputVec_apply, sq]

private lemma integral_exp_neg_sub_mul_le {σ η t : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) :
    ∫ s in (0 : ℝ)..t, η * Real.exp (-σ * (t - s)) ≤ η / σ := by
  let F : ℝ → ℝ := fun s ↦ (η / σ) * Real.exp (-σ * (t - s))
  have hFd : ∀ s ∈ uIcc 0 t, HasDerivAt F (η * Real.exp (-σ * (t - s))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -σ * (t - r)) σ s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-σ)
    exact (hlin.exp.const_mul (η / σ)).congr_deriv (by field_simp [hσ.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd ((continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    ).intervalIntegrable 0 t)]
  dsimp only [F]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  linarith [show (0 : ℝ) ≤ (η / σ) * Real.exp (-σ * (t - 0)) by positivity]

/-- **Section 6.1 bounded-noise perturbation sensitivity (`k = 1`)**: if `ζ_clean` solves the
first-order dirty-derivative filter for `w` and `ζ_noisy` solves it for `w + n` with `n` continuous
on `[0, ∞)` and bounded by `|n t| ≤ η`, then the noisy derivative estimate satisfies
`|ddEstimate 1 σ (ζ_noisy t) (w t + n t) 0 - deriv w t| ≤
|ddEstimate 1 σ (ζ_clean t) (w t) 0 - deriv w t| + |ζ_noisy 0 0 0 - ζ_clean 0 0 0| * exp (-σ * t) +
2 * σ * η`. This makes the Section 6 tradeoff explicit: increasing `σ` shrinks the clean
truncation error `O(1 / σ)` while amplifying bounded measurement noise linearly as `2 * σ * η`. -/
theorem dirtyDeriv_orderOne_noisy_bound {σ η : ℝ} (hσ : 0 < σ)
    {w n : ℝ → ℝ} {ζ_clean ζ_noisy : ℝ → DirtyDerivState 1}
    (hζ_clean : IsDirtyDerivSol 1 σ w ζ_clean)
    (hζ_noisy : IsDirtyDerivSol 1 σ (w + n) ζ_noisy)
    (hn_cont : ContinuousOn n (Set.Ici 0))
    (hn_bd : ∀ t ≥ (0 : ℝ), |n t| ≤ η) :
    ∀ t ≥ (0 : ℝ),
      |ddEstimate 1 σ (ζ_noisy t) (w t + n t) 0 - deriv w t| ≤
        |ddEstimate 1 σ (ζ_clean t) (w t) 0 - deriv w t| +
          |ζ_noisy 0 0 0 - ζ_clean 0 0 0| * Real.exp (-σ * t) + 2 * σ * η := by
  intro t ht
  have hη : 0 ≤ η := (abs_nonneg (n 0)).trans (hn_bd 0 le_rfl)
  let δ : ℝ → ℝ := fun s ↦ ζ_noisy s 0 0 - ζ_clean s 0 0
  have hδ_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt δ (-σ * δ s - σ ^ 2 * n s) s := fun s hs ↦ by
    have hc := hζ_clean s hs 0 0; have hn := hζ_noisy s hs 0 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_zero,
      ddNextEstimate_of_not_lt (k := 1) σ _ _ (i := (0 : Fin 1)) (Nat.lt_irrefl 1),
      zero_mul, add_zero] at hc hn
    have hm : ∀ z : DirtyDerivState 1,
        (ddCompanionMatrix 1 σ *ᵥ z 0) 0 = -σ * z 0 0 := fun z ↦ by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, ddCompanionMatrix_apply]; simp
    rw [hm, ddFilterInputVec_one_zero] at hc hn
    exact (hn.sub hc).congr_deriv (by dsimp [δ]; ring)
  let G : ℝ → ℝ := fun s ↦ Real.exp (σ * s) * δ s
  have hG_deriv : ∀ s ∈ uIcc 0 t, HasDerivAt G (-(σ ^ 2) * (Real.exp (σ * s) * n s)) s :=
    fun s hs ↦ (((((hasDerivAt_id' s).const_mul σ).exp).mul
      (hδ_deriv s (uIcc_of_le ht ▸ hs).1)).congr_deriv (by simp only [mul_one]; ring))
  have hG_int : IntervalIntegrable (fun s ↦ -(σ ^ 2) * (Real.exp (σ * s) * n s)) volume 0 t :=
    (continuousOn_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.mul
      (hn_cont.mono Set.Icc_subset_Ici_self))).intervalIntegrable_of_Icc ht
  have hδ_eq : δ t = δ 0 * Real.exp (-σ * t) -
      σ ^ 2 * ∫ s in (0 : ℝ)..t, Real.exp (-σ * (t - s)) * n s := by
    have hexp_t : Real.exp (-σ * t) * (G t - G 0) = δ t - δ 0 * Real.exp (-σ * t) := by
      dsimp [G]; rw [mul_sub, ← mul_assoc, ← Real.exp_add, show -σ * t + σ * t = 0 by ring,
        Real.exp_zero, one_mul, mul_zero, Real.exp_zero, one_mul]; ring
    have hint_mul : Real.exp (-σ * t) * ∫ s in (0 : ℝ)..t, -(σ ^ 2) * (Real.exp (σ * s) * n s) =
        -(σ ^ 2) * ∫ s in (0 : ℝ)..t, Real.exp (-σ * (t - s)) * n s := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [show Real.exp (-σ * t) * (-(σ ^ 2) * (Real.exp (σ * s) * n s)) =
          -(σ ^ 2) * ((Real.exp (-σ * t) * Real.exp (σ * s)) * n s) by ring, ← Real.exp_add]
      congr 3; ring
    have hmul := congrArg (Real.exp (-σ * t) * ·)
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_int)
    rw [hint_mul, hexp_t] at hmul; linarith
  have hint_abs : |∫ s in (0 : ℝ)..t, Real.exp (-σ * (t - s)) * n s| ≤ η / σ := by
    have hi1 : IntervalIntegrable (fun s ↦ ‖Real.exp (-σ * (t - s)) * n s‖) volume 0 t :=
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
        ).continuousOn.mul
        (hn_cont.mono Set.Icc_subset_Ici_self)).norm).intervalIntegrable_of_Icc ht
    have hi2 : IntervalIntegrable (fun s ↦ η * Real.exp (-σ * (t - s))) volume 0 t :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
    have h2 := intervalIntegral.integral_mono_on ht hi1 hi2 fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hn_bd s hs.1) (Real.exp_nonneg _)
    exact (intervalIntegral.abs_integral_le_integral_abs ht).trans
      (h2.trans (integral_exp_neg_sub_mul_le hσ hη))
  have hδ_abs : |δ t| ≤ |δ 0| * Real.exp (-σ * t) + σ * η := by
    rw [hδ_eq]
    have hsub := abs_sub (δ 0 * Real.exp (-σ * t))
      (σ ^ 2 * ∫ s in (0 : ℝ)..t, Real.exp (-σ * (t - s)) * n s)
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg σ)] at hsub
    have hmul : σ ^ 2 * |∫ s in (0 : ℝ)..t, Real.exp (-σ * (t - s)) * n s| ≤ σ * η :=
      (mul_le_mul_of_nonneg_left hint_abs (sq_nonneg σ)).trans_eq (by field_simp [hσ.ne'])
    linarith
  have hdiff_est : ddEstimate 1 σ (ζ_noisy t) (w t + n t) 0 -
      ddEstimate 1 σ (ζ_clean t) (w t) 0 = δ t + σ * n t := by
    simp only [ddEstimate_apply, Fin.val_zero, zero_add, pow_one, δ]
    rw [show (⟨0, Nat.succ_pos 0⟩ : Fin 1) = 0 from rfl]; ring
  have herr_diff : |ddEstimate 1 σ (ζ_noisy t) (w t + n t) 0 -
      ddEstimate 1 σ (ζ_clean t) (w t) 0| ≤ |δ 0| * Real.exp (-σ * t) + 2 * σ * η := by
    rw [hdiff_est]
    have htri := abs_add_le (δ t) (σ * n t); rw [abs_mul, abs_of_pos hσ] at htri
    linarith [mul_le_mul_of_nonneg_left (hn_bd t ht) hσ.le]
  rw [show ddEstimate 1 σ (ζ_noisy t) (w t + n t) 0 - deriv w t =
      (ddEstimate 1 σ (ζ_clean t) (w t) 0 - deriv w t) +
        (ddEstimate 1 σ (ζ_noisy t) (w t + n t) 0 - ddEstimate 1 σ (ζ_clean t) (w t) 0)
      by ring]
  exact (abs_add_le _ _).trans (by linarith)

end SectionSixDerivTracking

/-! ## 3. Section 6.2 — Concrete $\mathbb{R}^3$ Quadratic Optimization & Closed-Loop Witness -/

section SectionSixTimeVaryingOpt

/-- Section 6.2 time-varying quadratic cost $f(x, \theta) = \frac{1}{2}\|x - \theta\|^2$ on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def expQuadCost (x θ : EuclideanSpace ℝ (Fin 3)) : ℝ := (1 / 2 : ℝ) * ‖x - θ‖ ^ 2
/-- Definitional unfolding of `expQuadCost`. -/
theorem expQuadCost_def (x θ : EuclideanSpace ℝ (Fin 3)) :
    expQuadCost x θ = (1 / 2 : ℝ) * ‖x - θ‖ ^ 2 := rfl
@[simp, grind =] theorem expQuadCost_apply (x θ : EuclideanSpace ℝ (Fin 3)) :
    expQuadCost x θ = (1 / 2 : ℝ) * ‖x - θ‖ ^ 2 := rfl

/-- Continuous-time Newton drift field $g(x, \theta) = -(x - \theta)$ for
`expQuadCost`. -/
def expNewtonField (x θ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := -(x - θ)
/-- Definitional unfolding of `expNewtonField`. -/
theorem expNewtonField_def (x θ : EuclideanSpace ℝ (Fin 3)) :
    expNewtonField x θ = -(x - θ) := rfl
@[simp, grind =] theorem expNewtonField_apply (x θ : EuclideanSpace ℝ (Fin 3)) :
    expNewtonField x θ = -(x - θ) := rfl

/-- Section 6.2 time-varying parameter trajectory
$\theta(t) = (\cos(5t - 2), \sin(5t - 2), \cos^2(5t - 2))$ in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def expTheta (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos (5 * t - 2), Real.sin (5 * t - 2), (Real.cos (5 * t - 2)) ^ 2]
/-- Definitional unfolding of `expTheta`. -/
theorem expTheta_def (t : ℝ) : expTheta t =
    WithLp.toLp 2 ![Real.cos (5 * t - 2), Real.sin (5 * t - 2), (Real.cos (5 * t - 2)) ^ 2] :=
  rfl
@[simp, grind =] theorem expTheta_apply_zero (t : ℝ) : expTheta t 0 = Real.cos (5 * t - 2) := rfl
@[simp, grind =] theorem expTheta_apply_one (t : ℝ) : expTheta t 1 = Real.sin (5 * t - 2) := rfl
@[simp, grind =] theorem expTheta_apply_two (t : ℝ) :
    expTheta t 2 = (Real.cos (5 * t - 2)) ^ 2 := rfl

/-- Normalized radially unbounded Lyapunov family
$V(x, \theta) = \sqrt{1 + \|x - \theta\|^2} - 1$ for `expNewtonField` on
`EuclideanSpace ℝ (Fin 3)`, with bounded parameter gradient $\|\nabla_\theta V(x, \theta)\| \le 1$.
-/
noncomputable def expNormalizedLyap (x θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (1 + ‖x - θ‖ ^ 2) - 1
/-- Definitional unfolding of `expNormalizedLyap`. -/
theorem expNormalizedLyap_def (x θ : EuclideanSpace ℝ (Fin 3)) :
    expNormalizedLyap x θ = Real.sqrt (1 + ‖x - θ‖ ^ 2) - 1 := rfl
@[simp, grind =] theorem expNormalizedLyap_apply (x θ : EuclideanSpace ℝ (Fin 3)) :
    expNormalizedLyap x θ = Real.sqrt (1 + ‖x - θ‖ ^ 2) - 1 := rfl

/-- Lower/upper comparison function $\alpha_1(r) = \sqrt{1 + r^2} - 1 \in \mathcal{K}_\infty$ for
`expNormalizedLyap`. -/
noncomputable def expAlpha1 (r : ℝ) : ℝ := Real.sqrt (1 + r ^ 2) - 1
/-- Definitional unfolding of `expAlpha1`. -/
theorem expAlpha1_def (r : ℝ) : expAlpha1 r = Real.sqrt (1 + r ^ 2) - 1 := rfl
@[simp, grind =] theorem expAlpha1_apply (r : ℝ) : expAlpha1 r = Real.sqrt (1 + r ^ 2) - 1 := rfl

/-- Dissipation rate $\alpha_3(v) = v + 1 - 1 / (v + 1) \in \mathcal{K}_\infty$ for
`expNormalizedLyap`. -/
noncomputable def expAlpha3 (v : ℝ) : ℝ := v + 1 - 1 / (v + 1)
/-- Definitional unfolding of `expAlpha3`. -/
theorem expAlpha3_def (v : ℝ) : expAlpha3 v = v + 1 - 1 / (v + 1) := rfl
@[simp, grind =] theorem expAlpha3_apply (v : ℝ) : expAlpha3 v = v + 1 - 1 / (v + 1) := rfl

/-- Spatial Fréchet derivative of `expQuadCost` is `innerSL ℝ (x - θ)`. -/
theorem hasFDerivAt_expQuadCost_left (x θ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun z ↦ expQuadCost z θ) (innerSL ℝ (x - θ)) x := by
  have hnorm := ((hasStrictFDerivAt_norm_sq (x - θ)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const θ)).const_mul (1 / 2 : ℝ)
  refine hnorm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Parameter Fréchet derivative of `expQuadCost` is `-innerSL ℝ (x - θ)`. -/
theorem hasFDerivAt_expQuadCost_right (x θ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun τ ↦ expQuadCost x τ) (-innerSL ℝ (x - θ)) θ := by
  have heq : (fun τ ↦ expQuadCost x τ) = fun τ ↦ expQuadCost τ x := by
    ext τ; simp only [expQuadCost_apply, norm_sub_rev]
  rw [heq]
  refine (hasFDerivAt_expQuadCost_left θ x).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [neg_sub]

/-- Assumption 1: for every `θ₀`, `expQuadCost · θ₀` is
`1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_expQuadCost (θ₀ : EuclideanSpace ℝ (Fin 3)) :
    StrongConvexOn Set.univ 1 (fun z ↦ expQuadCost z θ₀) := by
  refine strongConvexOn_of_tangent_le (f' := fun x ↦ innerSL ℝ (x - θ₀)) convex_univ
    fun x _ y _ ↦ ?_
  simp only [expQuadCost_apply, innerSL_apply_apply]
  have hsq : ‖y - θ₀‖ ^ 2 = ‖x - θ₀‖ ^ 2 + 2 * ⟪x - θ₀, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    rw [show y - θ₀ = (x - θ₀) + (y - x) by abel, norm_add_sq_real]
  linarith

/-- Unique unconstrained global minimizer of `expQuadCost · θ₀` is `xStar = θ₀`. -/
theorem existsUnique_minimizer_expQuadCost (θ₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃! xStar ∈ Set.univ, IsMinOn (fun z ↦ expQuadCost z θ₀) Set.univ xStar :=
  existsUnique_minimizer_of_strongConvexOn_of_hasFDerivWithinAt Set.univ_nonempty isClosed_univ
    one_pos (strongConvexOn_expQuadCost θ₀)
    fun x _ ↦ (hasFDerivAt_expQuadCost_left x θ₀).hasFDerivWithinAt

/-- Canonical `timeVaryingMinimizer` of `expQuadCost` is `θ₀ ↦ θ₀`. -/
theorem timeVaryingMinimizer_expQuadCost (θ₀ : EuclideanSpace ℝ (Fin 3))
    (h : ∀ θ ∈ Set.univ, ∃! xStar ∈ Set.univ, IsMinOn (fun z ↦ expQuadCost z θ) Set.univ xStar) :
    timeVaryingMinimizer Set.univ Set.univ expQuadCost h θ₀ = θ₀ := by
  refine timeVaryingMinimizer_eq h (Set.mem_univ θ₀) (Set.mem_univ θ₀) fun y _ ↦ ?_
  change expQuadCost θ₀ θ₀ ≤ expQuadCost y θ₀
  rw [expQuadCost_apply, expQuadCost_apply, sub_self, norm_zero]; norm_num

/-- Spatial Hessian of `expQuadCost` is the identity operator. -/
theorem fderiv_expQuadCost_gradX_left (x θ : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z - θ) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ((hasFDerivAt_id x).sub_const θ).fderiv

/-- Cross derivative `D_θ (∇_x expQuadCost)` is minus the identity operator. -/
theorem fderiv_expQuadCost_gradX_right (x θ : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun τ : EuclideanSpace ℝ (Fin 3) ↦ x - τ) θ =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (((hasFDerivAt_const x θ).sub (hasFDerivAt_id θ)).congr_fderiv (zero_sub _)).fderiv

/-- Remark 1 continuous-time Newton identities (`\eqref{eq:newton_ode}`,
`\eqref{eq:newton_correction}`) instantiated on `expQuadCost`. -/
theorem newton_identities_expQuadCost (x θ θ' : EuclideanSpace ℝ (Fin 3)) :
    -((fderiv ℝ (fun z ↦ z - θ) x).inverse (x - θ)) = expNewtonField x θ ∧
    -((fderiv ℝ (fun z ↦ z - θ) x).inverse (fderiv ℝ (fun τ ↦ x - τ) θ θ')) = θ' ∧
    fderiv ℝ (fun z ↦ expQuadCost z θ) x (expNewtonField x θ) = -2 * expQuadCost x θ ∧
    fderiv ℝ (fun z ↦ expQuadCost z θ) x θ' + fderiv ℝ (fun τ ↦ expQuadCost x τ) θ θ' = 0 := by
  have h1 : -((fderiv ℝ (fun z ↦ z - θ) x).inverse (x - θ)) = expNewtonField x θ := by
    rw [fderiv_expQuadCost_gradX_left]; simp
  have h2 : -((fderiv ℝ (fun z ↦ z - θ) x).inverse (fderiv ℝ (fun τ ↦ x - τ) θ θ')) = θ' := by
    rw [fderiv_expQuadCost_gradX_left, fderiv_expQuadCost_gradX_right]; simp
  have h3 := fderiv_newtonLyapunov_left_newtonField (x := x) (θ := θ) one_pos
    (strongConvexOn_expQuadCost θ) (fun z ↦ hasFDerivAt_expQuadCost_left z θ)
    ((hasFDerivAt_id x).sub_const θ).differentiableAt
  have h4 := fderiv_newtonLyapunov_newtonCorrection (x := x) (θ := θ) θ' one_pos
    (strongConvexOn_expQuadCost θ) (fun z ↦ hasFDerivAt_expQuadCost_left z θ)
    ((hasFDerivAt_id x).sub_const θ).differentiableAt
    ((hasFDerivAt_const x θ).sub (hasFDerivAt_id θ)).differentiableAt
  rw [h1] at h3; rw [h2] at h4
  exact ⟨h1, h2, by simpa only [expQuadCost_def] using h3,
    by simpa only [expQuadCost_def] using h4⟩

/-- `expAlpha1` belongs to `ODE.IsClassKInf`. -/
theorem isClassKInf_expAlpha1 : ODE.IsClassKInf expAlpha1 := by
  refine ⟨⟨((continuousOn_const.add (continuousOn_id.pow 2)).sqrt).sub continuousOn_const,
      by simp [expAlpha1], fun a ha b _ hab ↦ by
        have hlt := Real.sqrt_lt_sqrt (by positivity)
          (by linarith [pow_lt_pow_left₀ hab ha two_ne_zero] : 1 + a ^ 2 < 1 + b ^ 2)
        dsimp [expAlpha1]; linarith⟩,
    Filter.tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ by
      have hsq : r ≤ Real.sqrt (1 + r ^ 2) := by
        simpa only [Real.sqrt_sq hr] using
          Real.sqrt_le_sqrt (by linarith [sq_nonneg r] : r ^ 2 ≤ 1 + r ^ 2)
      change r + (-1) ≤ Real.sqrt (1 + r ^ 2) - 1; linarith)
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))⟩

/-- `expAlpha3` belongs to `ODE.IsClassKInf`. -/
theorem isClassKInf_expAlpha3 : ODE.IsClassKInf expAlpha3 := by
  refine ⟨⟨(continuousOn_id.add continuousOn_const).sub
      (continuousOn_const.div (continuousOn_id.add continuousOn_const) fun v hv ↦ by
        have hv0 : 0 ≤ v := hv; linarith), by norm_num [expAlpha3], fun a ha b _ hab ↦ by
        have hdiv : 1 / (b + 1) < 1 / (a + 1) :=
          one_div_lt_one_div_of_lt (by linarith [Set.mem_Ici.mp ha]) (by linarith)
        dsimp [expAlpha3]; linarith⟩,
    Filter.tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun v hv ↦ by
      have hdiv : 1 / (v + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      dsimp [expAlpha3]; linarith) tendsto_id⟩

/-- Global differentiability of `Function.uncurry expNormalizedLyap`. -/
theorem differentiable_expNormalizedLyap :
    Differentiable ℝ (Function.uncurry expNormalizedLyap) :=
  ((((differentiable_fst.sub differentiable_snd).norm_sq ℝ).const_add 1).sqrt
    fun p ↦ (by positivity : (0 : ℝ) < 1 + ‖p.1 - p.2‖ ^ 2).ne').sub_const 1

/-- Spatial Fréchet derivative of `expNormalizedLyap`. -/
theorem hasFDerivAt_expNormalizedLyap_left (x θ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun z ↦ expNormalizedLyap z θ)
      ((Real.sqrt (1 + ‖x - θ‖ ^ 2))⁻¹ • innerSL ℝ (x - θ)) x := by
  have hpos : 0 < 1 + ‖x - θ‖ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖z - θ‖ ^ 2)
      (2 • innerSL ℝ (x - θ)) x :=
    (((hasStrictFDerivAt_norm_sq (x - θ)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const θ)).const_add 1).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  refine ((h1.sqrt hpos.ne').sub_const 1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

/-- Parameter Fréchet derivative of `expNormalizedLyap`. -/
theorem hasFDerivAt_expNormalizedLyap_right (x θ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun τ ↦ expNormalizedLyap x τ)
      (-((Real.sqrt (1 + ‖x - θ‖ ^ 2))⁻¹ • innerSL ℝ (x - θ))) θ := by
  rw [show (fun τ ↦ expNormalizedLyap x τ) = fun τ ↦ expNormalizedLyap τ x by
    ext τ; simp only [expNormalizedLyap_apply, norm_sub_rev]]
  refine (hasFDerivAt_expNormalizedLyap_left θ x).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, neg_apply, innerSL_apply_apply, norm_sub_rev, inner_sub_left, smul_eq_mul]
  ring

private lemma norm_le_sqrt_one_add_norm_sq (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ ≤ Real.sqrt (1 + ‖z‖ ^ 2) :=
  (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rw [Real.sq_sqrt (by positivity)]; linarith)

/-- `expNormalizedLyap` is an `IsISSLyapunovFamily` for
`expNewtonField` on `Θ = Set.univ` with `xStar = id` and gains
`(expAlpha1, expAlpha1, expAlpha3, id)`. -/
theorem isISSLyapunovFamily_expNormalizedLyap :
    IsISSLyapunovFamily expNewtonField Set.univ id expNormalizedLyap
      expAlpha1 expAlpha1 expAlpha3 id := by
  refine ⟨isClassKInf_expAlpha1, isClassKInf_expAlpha1.isClassK, isClassKInf_expAlpha3,
    ODE.isClassK_id, fun x θ _ ↦ ?_⟩
  have hnonneg : 0 ≤ expNormalizedLyap x θ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + ‖x - θ‖ ^ 2) := by
      simpa only [Real.sqrt_one] using
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x - θ‖] : (1 : ℝ) ≤ 1 + ‖x - θ‖ ^ 2)
    simp only [expNormalizedLyap_apply]; linarith
  refine ⟨hnonneg, by simp [expNormalizedLyap_apply],
    by simp [expNormalizedLyap_apply, expAlpha1_apply],
    by simp [expNormalizedLyap_apply, expAlpha1_apply], fun v ↦ ?_⟩
  rw [(hasFDerivAt_expNormalizedLyap_left x θ).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, expNewtonField_apply, inner_add_right,
    inner_neg_right, real_inner_self_eq_norm_sq, id_eq]
  let s : ℝ := Real.sqrt (1 + ‖x - θ‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hdrift : s⁻¹ * (-‖x - θ‖ ^ 2) = -expAlpha3 (expNormalizedLyap x θ) := by
    have hs_sq : s ^ 2 = 1 + ‖x - θ‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [expAlpha3_apply, show expNormalizedLyap x θ + 1 = s by simp [expNormalizedLyap_apply, s],
      show ‖x - θ‖ ^ 2 = s ^ 2 - 1 by linarith]
    field_simp [hs_pos.ne']
  have h2 : s⁻¹ * ‖x - θ‖ ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one hs_pos]; exact norm_le_sqrt_one_add_norm_sq (x - θ)
  have hpert : s⁻¹ * ⟪x - θ, v⟫_ℝ ≤ ‖v‖ := by
    calc s⁻¹ * ⟪x - θ, v⟫_ℝ ≤ s⁻¹ * (‖x - θ‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_nonneg.mpr hs_pos.le)
      _ = (s⁻¹ * ‖x - θ‖) * ‖v‖ := by ring
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  linarith [mul_add s⁻¹ (-‖x - θ‖ ^ 2) ⟪x - θ, v⟫_ℝ]

/-- Uniform global parameter-gradient bound `‖D_θ expNormalizedLyap(x, θ)‖ ≤ 1` (`M = 1`) for
all `x, θ : EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_fderiv_expNormalizedLyap_right_le (x θ : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (fun τ ↦ expNormalizedLyap x τ) θ‖ ≤ 1 := by
  rw [(hasFDerivAt_expNormalizedLyap_right x θ).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, norm_neg, Real.norm_eq_abs,
    abs_mul, one_mul]
  let s : ℝ := Real.sqrt (1 + ‖x - θ‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  calc |s⁻¹| * |⟪x - θ, w⟫_ℝ| = s⁻¹ * |⟪x - θ, w⟫_ℝ| := by rw [abs_of_pos (inv_pos.mpr hs_pos)]
    _ ≤ s⁻¹ * (‖x - θ‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr hs_pos.le)
    _ = (‖x - θ‖ / s) * ‖w‖ := by rw [div_eq_inv_mul]; ring
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right
        ((div_le_one hs_pos).mpr (norm_le_sqrt_one_add_norm_sq (x - θ))) (norm_nonneg _)
    _ = ‖w‖ := one_mul _

/-- Exact Eq. `(16)` cancellation on `expNormalizedLyap`: selecting `u = v` gives
`D_x V(x, θ) v + D_θ V(x, θ) v = 0`. -/
theorem expNormalizedLyap_input_eq_zero (x θ v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun z ↦ expNormalizedLyap z θ) x v +
      fderiv ℝ (fun τ ↦ expNormalizedLyap x τ) θ v = 0 := by
  rw [(hasFDerivAt_expNormalizedLyap_left x θ).fderiv,
    (hasFDerivAt_expNormalizedLyap_right x θ).fderiv]
  simp

/-- Smoothness (`C^∞`) of the Section 6.2 parameter trajectory `expTheta`. -/
theorem contDiff_expTheta (n : WithTop ℕ∞) : ContDiff ℝ n expTheta := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  have hlin : ContDiff ℝ n (fun t : ℝ ↦ 5 * t - 2) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  fin_cases i
  · exact Real.contDiff_cos.comp hlin
  · exact Real.contDiff_sin.comp hlin
  · exact (Real.contDiff_cos.comp hlin).pow 2

private lemma iteratedDeriv_comp_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E}
    (hf : ContDiff ℝ ⊤ f) (m : ℕ) (t : ℝ) :
    L (iteratedDeriv m f t) = iteratedDeriv m (fun s ↦ L (f s)) t := by
  induction m generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv m (fun s ↦ L (f s)) =
      fun s ↦ L (iteratedDeriv m f s) from funext fun s ↦ (ih s).symm]
    have hd := hasDerivAt_iteratedDeriv_of_contDiff (hf.of_le le_top) m le_rfl t
    rw [hd.deriv]; exact (L.hasFDerivAt.comp_hasDerivAt t hd).deriv.symm

private lemma abs_iteratedDeriv_cos_sq_affine (m : ℕ) (t : ℝ) :
    |iteratedDeriv m (fun s : ℝ ↦ (Real.cos (5 * s - 2)) ^ 2) t| ≤ 10 ^ m := by
  have heq : (fun s : ℝ ↦ (Real.cos (5 * s - 2)) ^ 2) =
      fun s ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (10 * s - 4) := by
    ext s
    have h := Real.cos_two_mul (5 * s - 2)
    rw [show 2 * (5 * s - 2) = 10 * s - 4 by ring] at h; linarith
  rw [heq]
  cases m with
  | zero =>
    rw [iteratedDeriv_zero, show (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (10 * t - 4) =
      (Real.cos (5 * t - 2)) ^ 2 from (congrFun heq t).symm, abs_of_nonneg (sq_nonneg _), pow_zero]
    simpa only [sq_abs, one_pow] using
      (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (Real.abs_cos_le_one (5 * t - 2))
  | succ m =>
    rw [iteratedDeriv_const_add (Nat.succ_pos m), iteratedDeriv_const_mul_field,
      iteratedDeriv_cos_affine 10 4 (m + 1) t, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 10 ^ (m + 1))]
    nlinarith [Real.abs_iteratedDeriv_cos_le_one (m + 1) (10 * t - 4),
      pow_pos (by norm_num : (0 : ℝ) < 10) (m + 1)]

/-- Explicit norm bound `‖iteratedDeriv m expTheta t‖ ≤ 2 * 10 ^ m` for all `m : ℕ` and `t : ℝ`. -/
theorem norm_iteratedDeriv_expTheta_le (m : ℕ) (t : ℝ) :
    ‖iteratedDeriv m expTheta t‖ ≤ 2 * 10 ^ m := by
  have hcoord : ∀ ℓ : Fin 3,
      iteratedDeriv m expTheta t ℓ = iteratedDeriv m (fun s ↦ expTheta s ℓ) t := fun ℓ ↦
    iteratedDeriv_comp_linear (EuclideanSpace.proj ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (contDiff_expTheta ⊤) m t
  have h0 : |iteratedDeriv m expTheta t 0| ≤ 5 ^ m := by
    rw [hcoord 0, show (fun s ↦ expTheta s 0) = fun s ↦ Real.cos (5 * s - 2) from rfl,
      iteratedDeriv_cos_affine 5 2 m t, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      (Real.abs_iteratedDeriv_cos_le_one m _) (by positivity)).trans_eq (mul_one _)
  have h1 : |iteratedDeriv m expTheta t 1| ≤ 5 ^ m := by
    rw [hcoord 1, show (fun s ↦ expTheta s 1) = fun s ↦ Real.sin (5 * s - 2) from rfl,
      iteratedDeriv_sin_affine 5 2 m t, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      (Real.abs_iteratedDeriv_sin_le_one m _) (by positivity)).trans_eq (mul_one _)
  have h2 : |iteratedDeriv m expTheta t 2| ≤ 10 ^ m := by
    rw [hcoord 2]; simpa only [expTheta_apply_two] using abs_iteratedDeriv_cos_sq_affine m t
  have h5_10 : (5 : ℝ) ^ m ≤ 10 ^ m := pow_le_pow_left₀ (by positivity) (by norm_num) m
  have hsq_le : ∀ a : ℝ, |a| ≤ 10 ^ m → a ^ 2 ≤ (10 ^ m) ^ 2 := fun a ha ↦ by
    rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ha
  have hsq : ‖iteratedDeriv m expTheta t‖ ^ 2 ≤ (2 * 10 ^ m) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [hsq_le _ (h0.trans h5_10), hsq_le _ (h1.trans h5_10), hsq_le _ h2,
      sq_nonneg ((10 : ℝ) ^ m)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Global `L^∞([0, ∞))` bound for `iteratedDeriv (k + 1) expTheta`. -/
theorem essSupNormIci_iteratedDeriv_expTheta_le (k : ℕ) :
    essSupNormIci (iteratedDeriv (k + 1) expTheta) 0 ≤ ENNReal.ofReal (2 * 10 ^ (k + 1)) :=
  essSupNormIci_le_of_ae_bound (ae_restrict_of_forall_mem measurableSet_Ici fun t _ ↦
    norm_iteratedDeriv_expTheta_le (k + 1) t)

/-- Finiteness of `essSupNormIci (iteratedDeriv (k + 1) expTheta) 0`. -/
theorem essSupNormIci_iteratedDeriv_expTheta_ne_top (k : ℕ) :
    essSupNormIci (iteratedDeriv (k + 1) expTheta) 0 ≠ ⊤ :=
  ((essSupNormIci_iteratedDeriv_expTheta_le k).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Coupled closed-loop existence and forward uniqueness** for Section 6.2: for every `1 ≤ k`,
`σ > 0`, initial state `x₀ : EuclideanSpace ℝ (Fin 3)`, and initial estimator state
`ζ₀ : VecDirtyDerivState 3 k`, there exist unique coupled trajectories `(ζ, x)` on `[0, ∞)`
solving the parallel `3`-channel dirty-derivative filter driven by `expTheta` and the
continuous-time Newton optimization ODE
`x'(t) = -(x t - expTheta t) + vecDdEstimate 3 k σ (ζ t) (expTheta t) 0`. -/
theorem existsUnique_expClosedLoopSol {k : ℕ} (hk : 1 ≤ k) {σ : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin 3)) (ζ₀ : VecDirtyDerivState 3 k) :
    ∃ (ζ : ℝ → VecDirtyDerivState 3 k) (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      ζ 0 = ζ₀ ∧ x 0 = x₀ ∧
      IsVecDirtyDerivSol 3 k σ expTheta ζ ∧
      (∀ ζ' : ℝ → VecDirtyDerivState 3 k, ζ' 0 = ζ₀ →
        IsVecDirtyDerivSol 3 k σ expTheta ζ' → Set.EqOn ζ' ζ (Set.Ici 0)) ∧
      let u : ℝ → EuclideanSpace ℝ (Fin 3) :=
        fun t ↦ vecDdEstimate 3 k σ (ζ t) (expTheta t) ⟨0, hk⟩
      ContinuousOn u (Set.Ici 0) ∧
      IsOptODESolFrom expNewtonField expTheta u 0 x ∧
      (∀ x' : ℝ → EuclideanSpace ℝ (Fin 3), x' 0 = x₀ →
        IsOptODESolFrom expNewtonField expTheta u 0 x' → Set.EqOn x' x (Set.Ici 0)) := by
  obtain ⟨ζ, hζ₀, hζ_sol, hζ_uniq⟩ :=
    existsUnique_isVecDirtyDerivSol 3 k σ (contDiff_expTheta ⊤).continuous ζ₀
  let u : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ vecDdEstimate 3 k σ (ζ t) (expTheta t) ⟨0, hk⟩
  have hu_cont : ContinuousOn u (Set.Ici 0) :=
    continuousOn_vecDdEstimate_zero hk (contDiff_expTheta ⊤).continuous.continuousOn hζ_sol
  have hf_ext_cont : Continuous (fun t ↦ expTheta (max t 0) + u (max t 0)) :=
    ((contDiff_expTheta ⊤).continuous.continuousOn.add hu_cont).comp_continuous
      (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  obtain ⟨x, ⟨hx₀, hx_ode⟩, _⟩ :=
    (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).existsUnique_hasDerivAt_add
      hf_ext_cont x₀ 0
  have hx_sol : IsOptODESolFrom expNewtonField expTheta u 0 x := fun t ht ↦
    (hx_ode t).congr_deriv (by
      simp only [neg_apply, ContinuousLinearMap.id_apply, max_eq_left ht, expNewtonField_apply]
      abel)
  refine ⟨ζ, x, hζ₀, hx₀, hζ_sol, hζ_uniq, hu_cont, hx_sol, fun x' hx'₀ hx'_sol t ht ↦ ?_⟩
  have hv_lip : ∀ s : ℝ, LipschitzWith 1 (fun z ↦ expNewtonField z (expTheta s) + u s) :=
    fun s ↦ LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp only [dist_eq_norm, expNewtonField_apply, NNReal.coe_one, one_mul]
      rw [show -(a - expTheta s) + u s - (-(b - expTheta s) + u s) = -(a - b) by abel, norm_neg]
  have hdist := dist_le_of_trajectories_ODE hv_lip (hx'_sol.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hx'_sol s hs.1).hasDerivWithinAt) (hx_sol.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hx_sol s hs.1).hasDerivWithinAt) (by rw [hx'₀, hx₀, dist_self]) t ⟨ht, le_rfl⟩
  rw [zero_mul] at hdist; exact dist_le_zero.mp hdist

/-- **Section 6.2 Theorem 2 closed-loop tracking & suboptimality witness**: for every `1 ≤ k`,
there exists a universal class-$\mathcal{K}$ gain `κ'` (independent of `σ, x₀, ζ₀`) such that for
every `σ > 0` and initial condition `(x₀, ζ₀)`, the unique coupled closed-loop trajectories `(ζ, x)`
from `existsUnique_expClosedLoopSol` satisfy the Theorem 2 IOS tracking bound and the quadratic
suboptimality bound `expQuadCost (x t) (expTheta t) ≤ (1 / 2) * ... ^ 2`. -/
theorem expClosedLoop_dirtyDeriv_ios {k : ℕ} (hk : 1 ≤ k) :
    ∃ κ' : ℝ → ℝ, ODE.IsClassK κ' ∧
      ∀ {σ : ℝ}, 0 < σ → ∀ (x₀ : EuclideanSpace ℝ (Fin 3)) (ζ₀ : VecDirtyDerivState 3 k),
        ∃ (ζ : ℝ → VecDirtyDerivState 3 k) (x : ℝ → EuclideanSpace ℝ (Fin 3))
          (β' : ℝ → ℝ → ℝ),
          ζ 0 = ζ₀ ∧ x 0 = x₀ ∧
          IsVecDirtyDerivSol 3 k σ expTheta ζ ∧
          IsOptODESolFrom expNewtonField expTheta
            (fun t ↦ vecDdEstimate 3 k σ (ζ t) (expTheta t) ⟨0, hk⟩) 0 x ∧
          ODE.IsClassKL β' ∧
          let e₁ : ℝ → EuclideanSpace ℝ (Fin 3) :=
            fun t ↦ vecDdEstimate 3 k σ (ζ t) (expTheta t) ⟨0, hk⟩ - deriv expTheta t
          let xTilde : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ x t - expTheta t
          let xₑ₀ := vecDirtyDerivStateToLp 3 k (vecDdErrorState 3 k σ expTheta ζ 0)
          ∀ t ≥ (0 : ℝ),
            ‖WithLp.toLp 2 (xTilde t, e₁ t)‖ ≤
              β' ‖WithLp.toLp 2 (xTilde 0, xₑ₀)‖ t +
                κ' (2 * 10 ^ (k + 1) / σ ^ k) ∧
            expQuadCost (x t) (expTheta t) ≤
              (1 / 2 : ℝ) * (β' ‖WithLp.toLp 2 (xTilde 0, xₑ₀)‖ t +
                κ' (2 * 10 ^ (k + 1) / σ ^ k)) ^ 2 := by
  obtain ⟨κ', hκ', hmain⟩ := timeVaryingOpt_dirtyDeriv_ios hk isISSLyapunovFamily_expNormalizedLyap
    differentiable_expNormalizedLyap zero_le_one
    fun x θ _ ↦ norm_fderiv_expNormalizedLyap_right_le x θ
  refine ⟨κ', hκ', fun {σ} hσ x₀ ζ₀ ↦ ?_⟩
  obtain ⟨ζ, x, hζ₀, hx₀, hζ_sol, _, hu_cont, hx_sol, _⟩ :=
    existsUnique_expClosedLoopSol hk x₀ ζ₀
  let u : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ vecDdEstimate 3 k σ (ζ t) (expTheta t) ⟨0, hk⟩
  obtain ⟨β', hβ', hios⟩ := hmain hσ expTheta u x ζ (fun _ _ ↦ Set.mem_univ _)
    (fun m hm t _ ↦ hasDerivAt_iteratedDeriv_of_contDiff (contDiff_expTheta (k + 1 : ℕ)) m hm t)
    (essSupNormIci_iteratedDeriv_expTheta_ne_top k) hu_cont hx_sol hζ_sol
    (fun t _ ↦ (expNormalizedLyap_input_eq_zero (x t) (expTheta t) (u t)).le)
  have hκ'_le : κ' ((essSupNormIci (iteratedDeriv (k + 1) expTheta) 0).toReal / σ ^ k) ≤
      κ' (2 * 10 ^ (k + 1) / σ ^ k) :=
    hκ'.monotoneOn (div_nonneg ENNReal.toReal_nonneg (pow_nonneg hσ.le k))
      (div_nonneg (by positivity) (pow_nonneg hσ.le k)) <| div_le_div_of_nonneg_right
        (ENNReal.toReal_le_of_le_ofReal (by positivity) (essSupNormIci_iteratedDeriv_expTheta_le k))
        (pow_nonneg hσ.le k)
  refine ⟨ζ, x, β', hζ₀, hx₀, hζ_sol, hx_sol, hβ', fun t ht ↦ ?_⟩
  have hios_t : ‖WithLp.toLp 2 (x t - expTheta t,
      vecDdEstimate 3 k σ (ζ t) (expTheta t) ⟨0, hk⟩ - deriv expTheta t)‖ ≤
      β' ‖WithLp.toLp 2 (x 0 - expTheta 0,
        vecDirtyDerivStateToLp 3 k (vecDdErrorState 3 k σ expTheta ζ 0))‖ t +
      κ' (2 * 10 ^ (k + 1) / σ ^ k) :=
    (hios t ht).trans (add_le_add le_rfl hκ'_le)
  have hxt_le : ‖x t - expTheta t‖ ≤
      β' ‖WithLp.toLp 2 (x 0 - expTheta 0,
        vecDirtyDerivStateToLp 3 k (vecDdErrorState 3 k σ expTheta ζ 0))‖ t +
      κ' (2 * 10 ^ (k + 1) / σ ^ k) :=
    (WithLp.norm_fst_le _ _).trans hios_t
  refine ⟨hios_t, ?_⟩
  rw [expQuadCost_apply]
  simpa only [hx₀, id_eq] using mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hxt_le)).mpr hxt_le) (by positivity)

end SectionSixTimeVaryingOpt

end Papers.arxiv_2403_19088
