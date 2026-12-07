module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zander W. Blasingame, Chen Liu,
   "AdjointDEIS: Efficient Gradients for Diffusion Models", arXiv:2405.15020 (v3),
   https://arxiv.org/abs/2405.15020v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15020.ExactAdjoint
public import Papers.arxiv_2405_15020.StochasticFlows

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# Adjoint Diffusion SDEs, Cycle-SDE, and Wiener Benchmark

This module formalizes the reduction of the additive-noise adjoint Stratonovich SDE to a unique
backwards-in-time ODE, the exact variation-of-constants solution of the adjoint diffusion SDE
system in the half log-SNR domain, exact trajectory reconstruction via Cycle-SDE, and a genuine
2-dimensional Wiener-space benchmark.

## Main declarations

* `Papers.arxiv_2405_15020.sdeAdjointFlow`, `Papers.arxiv_2405_15020.sdeBackwardAdjointFlow`,
  `Papers.arxiv_2405_15020.sdeAdjointProcess`: backward adjoint integral equation and unique
  $C^1$ backwards-in-time ODE reduction on general Banach spaces and Euclidean Wiener processes.
* `Papers.arxiv_2405_15020.sdeDriftField`, `Papers.arxiv_2405_15020.adjoint_sde_exact_logSNR`,
  `Papers.arxiv_2405_15020.empiricalAdjoint_sde_exact_logSNR`,
  `Papers.arxiv_2405_15020.sdeDPMSolver1Step`, `Papers.arxiv_2405_15020.cycleSDENoise`,
  `Papers.arxiv_2405_15020.cycleSDE_reconstruct_trajectory`, and
  `Papers.arxiv_2405_15020.benchmark_adjoint_sde_wiener`.

## Source correspondence

* Section 3, Eq. (3.1), Theorem 3.1, Proposition 3.1 (lines 545–552).
* Section 3.1, Eq. (3.5) and Eq. (3.6) (lines 560–574).
* Appendix E (`\label{app:detailed_sdes}`, lines 1395–1505): Appendices E.3–E.5, including
  Eq. (E.9).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15020

open Set Filter MeasureTheory intervalIntegral
open scoped NNReal ENNReal Topology ContDiff

/-! ### 3. Continuous Adjoint Flow and Reduction of Adjoint SDE to an ODE -/

section AdjointFlow

variable {Ω W X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The forward adjoint flow $A_{s,t}(\omega_0, x_s) = D_{x_s}[\mathcal{L}(\Phi_{s,t}(\omega_0,
\cdot))](x_s)$ associated with a scalar loss $\mathcal{L} : X \to \mathbb{R}$. -/
def sdeAdjointFlow (f : X → ℝ → X) (g g' : ℝ → (W →L[ℝ] X)) (w : ℝ → Ω → W)
    (T : ℝ) (L : X → ℝ) (s t : ℝ) (ω₀ : Ω) (x_s : X) : X →L[ℝ] ℝ :=
  fderiv ℝ (fun x ↦ L (sdeStochasticFlow f g g' w T s t ω₀ x)) x_s

/-- Definitional unfolding of `sdeAdjointFlow`. -/
theorem sdeAdjointFlow_def (f : X → ℝ → X) (g g' : ℝ → (W →L[ℝ] X)) (w : ℝ → Ω → W)
    (T : ℝ) (L : X → ℝ) (s t : ℝ) (ω₀ : Ω) (x_s : X) :
    sdeAdjointFlow f g g' w T L s t ω₀ x_s =
      fderiv ℝ (fun x ↦ L (sdeStochasticFlow f g g' w T s t ω₀ x)) x_s := by rfl

/-- The backward adjoint flow $\widecheck{A}_{s,t}(\omega_0, x_t) =
A_{s,t}(\omega_0, \widecheck{\Psi}_{s,t}(\omega_0, x_t))$ parameterized by the terminal state
$x_t$. -/
def sdeBackwardAdjointFlow (f : X → ℝ → X) (g g' : ℝ → (W →L[ℝ] X)) (w : ℝ → Ω → W)
    (T : ℝ) (L : X → ℝ) (s t : ℝ) (ω₀ : Ω) (x_t : X) : X →L[ℝ] ℝ :=
  sdeAdjointFlow f g g' w T L s t ω₀ (sdeBackwardFlow f g g' w T s t ω₀ x_t)

/-- Definitional unfolding of `sdeBackwardAdjointFlow`. -/
theorem sdeBackwardAdjointFlow_def (f : X → ℝ → X) (g g' : ℝ → (W →L[ℝ] X)) (w : ℝ → Ω → W)
    (T : ℝ) (L : X → ℝ) (s t : ℝ) (ω₀ : Ω) (x_t : X) :
    sdeBackwardAdjointFlow f g g' w T L s t ω₀ x_t =
      sdeAdjointFlow f g g' w T L s t ω₀ (sdeBackwardFlow f g g' w T s t ω₀ x_t) := by rfl

/-- The continuous adjoint process $a_x(t, \omega_0) = A_{t,T}(\omega_0, \Phi_{0,t}(\omega_0,
x_0)) = \partial \mathcal{L}(x_T) / \partial x_t$ along the forward SDE trajectory from $x_0$. -/
def sdeAdjointProcess (f : X → ℝ → X) (g g' : ℝ → (W →L[ℝ] X)) (w : ℝ → Ω → W)
    (T : ℝ) (L : X → ℝ) (x₀ : X) (t : ℝ) (ω₀ : Ω) : X →L[ℝ] ℝ :=
  sdeAdjointFlow f g g' w T L t T ω₀ (sdeStochasticFlow f g g' w T 0 t ω₀ x₀)

/-- Definitional unfolding of `sdeAdjointProcess`. -/
theorem sdeAdjointProcess_def (f : X → ℝ → X) (g g' : ℝ → (W →L[ℝ] X)) (w : ℝ → Ω → W)
    (T : ℝ) (L : X → ℝ) (x₀ : X) (t : ℝ) (ω₀ : Ω) :
    sdeAdjointProcess f g g' w T L x₀ t ω₀ =
      sdeAdjointFlow f g g' w T L t T ω₀ (sdeStochasticFlow f g g' w T 0 t ω₀ x₀) := by rfl

private lemma continuousOn_fderiv_of_iteratedFDeriv_one {a b : ℝ} {F : ℝ → X → X}
    (h1 : ContinuousOn (fun p : ℝ × X ↦ iteratedFDeriv ℝ 1 (F p.1) p.2) (Icc a b ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × X ↦ fderiv ℝ (F p.1) p.2) (Icc a b ×ˢ univ) := by
  have hfun : (fun p : ℝ × X ↦ fderiv ℝ (F p.1) p.2) =
      (continuousMultilinearCurryFin1 ℝ X X) ∘
        (fun p : ℝ × X ↦ iteratedFDeriv ℝ 1 (F p.1) p.2) := by
    ext p v; simp [continuousMultilinearCurryFin1_apply]
  rw [hfun]; exact (continuousMultilinearCurryFin1 ℝ X X).continuous.comp_continuousOn h1

private lemma hasFDerivAt_nemytskii_Icc {a b : ℝ} (G : Icc a b → X → X)
    (hG_c : Continuous (Function.uncurry G)) (hG_d : ∀ t : Icc a b, Differentiable ℝ (G t))
    (hG_fd : Continuous (fun p : Icc a b × X ↦ fderiv ℝ (G p.1) p.2)) (γ : C(Icc a b, X)) :
    HasFDerivAt (fun η : C(Icc a b, X) ↦
        (⟨fun t ↦ G t (η t), hG_c.comp (continuous_id.prodMk η.continuous)⟩ : C(Icc a b, X)))
      (ContinuousMap.applyContinuousLinearMap
        ⟨fun t ↦ fderiv ℝ (G t) (γ t), hG_fd.comp (continuous_id.prodMk γ.continuous)⟩) γ := by
  let _ : MetricSpace (Icc a b) := Subtype.metricSpace
  let Df : Icc a b × X → X →L[ℝ] X := fun p ↦ fderiv ℝ (G p.1) p.2
  have hcomp : IsCompact (range fun t : Icc a b ↦ (t, γ t)) :=
    isCompact_range (continuous_id.prodMk γ.continuous)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt Df
      (fun _ _ ↦ hG_fd.continuousAt) (Metric.dist_mem_uniformity hc)
  filter_upwards [Metric.ball_mem_nhds γ hδ] with h hh
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2 fun t ↦ ?_
  have hpoint : dist (h t) (γ t) < δ := (ContinuousMap.dist_apply_le_dist t).trans_lt hh
  have hbd : ∀ z ∈ segment ℝ (γ t) (h t), ‖fderiv ℝ (G t) z - fderiv ℝ (G t) (γ t)‖ ≤ c := by
    intro z hz
    have hseg : dist z (γ t) < δ := by
      simpa only [dist_eq_norm] using (norm_sub_le_of_mem_segment hz).trans_lt
        (by simpa only [dist_eq_norm] using hpoint)
    have hlt : dist (Df (t, γ t)) (Df (t, z)) < c :=
      hd (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]; exact hseg)
        (mem_range_self t)
    rw [dist_comm, dist_eq_norm] at hlt; exact hlt.le
  simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk,
    ContinuousMap.applyContinuousLinearMap_apply]
  exact ((convex_segment (𝕜 := ℝ) (γ t) (h t)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ hG_d t z) hbd (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (h - γ) t) hc.le)

/-- Variational integral equation and forward tangent ODE for the spatial Fréchet derivative
$\delta x(u) = D_{x_s}\Phi_{s,u}(\omega_0, x_s)(v)$ of `sdeStochasticFlow`. -/
theorem variational_integral_sdeStochasticFlow [CompleteSpace X]
    {f : X → ℝ → X} {g g' : ℝ → (W →L[ℝ] X)} {w : ℝ → Ω → W} {T K s : ℝ} {ω₀ : Ω}
    (hs : s ∈ Icc 0 T)
    (hf_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (fun x ↦ f x τ))
    (hf_iter : ∀ k : ℕ, k ≤ 1 →
      ContinuousOn (fun p : ℝ × X ↦ iteratedFDeriv ℝ k (fun y ↦ f y p.1) p.2) (Icc 0 T ×ˢ univ))
    (hf_deriv_le : ∀ τ ∈ Icc 0 T, ∀ x : X, ‖fderiv ℝ (fun y ↦ f y τ) x‖ ≤ K)
    (hg_cont : ContinuousOn g (Icc 0 T)) (hg'_cont : ContinuousOn g' (Icc 0 T))
    (hw_cont : ContinuousOn (fun τ ↦ w τ ω₀) (Icc 0 T)) (x_s v : X) :
    let δx : ℝ → X := fun u ↦ fderiv ℝ (fun y ↦ sdeStochasticFlow f g g' w T s u ω₀ y) x_s v
    ContinuousOn δx (Icc 0 T) ∧
    δx s = v ∧
    (∀ u ∈ Icc 0 T, δx u = v +
      ∫ τ in s..u, fderiv ℝ (fun y ↦ f y τ) (sdeStochasticFlow f g g' w T s τ ω₀ x_s) (δx τ)) ∧
    (∀ u ∈ Ioo 0 T, HasDerivAt δx
      (fderiv ℝ (fun y ↦ f y u) (sdeStochasticFlow f g g' w T s u ω₀ x_s) (δx u)) u) := by
  intro δx
  have hT := hs.1.trans hs.2
  have hf_cont := continuousOn_of_iteratedFDeriv_zero (hf_iter 0 (Nat.zero_le 1))
  have hf_lip := lip_of_norm_fderiv_le hf_smooth hf_deriv_le
  let G₀ : ℝ → X := fun τ ↦ additiveStratonovichIntegral g g' (fun r ↦ w r ω₀) 0 τ
  let F : ℝ → X → X := sdeShiftedField f g g' (fun r ↦ w r ω₀)
  obtain ⟨hF_cont, hF_lip⟩ := shiftedField_cont_and_lip hT ⟨le_rfl, hT⟩ hf_cont hf_lip
    hg_cont hg'_cont hw_cont
  have hF_sm : ∀ τ ∈ Icc 0 T, ContDiff ℝ ((0 : ℕ∞) + 1) (F τ) := fun τ hτ ↦
    shiftedField_contDiff ((hf_smooth τ hτ).of_le (by simp))
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × X ↦ iteratedFDeriv ℝ k (F p.1) p.2) (Icc 0 T ×ˢ univ) :=
    fun k hk ↦ shiftedField_iter hT hg_cont hg'_cont hw_cont (hf_iter k (by exact_mod_cast hk))
  have hF_fd (τ : ℝ) (hτ : τ ∈ Icc 0 T) (y : X) :
      fderiv ℝ (F τ) y = fderiv ℝ (fun z ↦ f z τ) (y + G₀ τ) :=
    shiftedField_fderiv (hf_smooth τ hτ)
  let y₀ : X := x_s - G₀ s
  let Φ_path : X → C(Icc 0 T, X) := fun y ↦
    ⟨fun t : Icc 0 T ↦ ODE.nonautFlow F 0 T s y t,
      (ODE.continuousOn_nonautFlow hs hF_cont hF_lip y).comp_continuous continuous_subtype_val
        fun t ↦ t.2⟩
  have hΦ_diff : Differentiable ℝ Φ_path :=
    (ODE.contDiff_nonautFlow_path (n := 0) hs hF_cont hF_sm hF_iter hF_lip).differentiable
      (by simp)
  let ξ : C(Icc 0 T, X) := fderiv ℝ Φ_path y₀ v
  have hδx_eq_ξ (u : ℝ) (hu : u ∈ Icc 0 T) : δx u = ξ ⟨u, hu⟩ := by
    have heval := (ContinuousMap.evalCLM (R := ℝ) (⟨u, hu⟩ : Icc 0 T) :
      C(Icc 0 T, X) →L[ℝ] X).hasFDerivAt.comp y₀ (hΦ_diff y₀).hasFDerivAt
    have hcomp : HasFDerivAt (fun x ↦ sdeStochasticFlow f g g' w T s u ω₀ x)
        ((ContinuousMap.evalCLM (R := ℝ) (⟨u, hu⟩ : Icc 0 T)).comp (fderiv ℝ Φ_path y₀)) x_s := by
      have h1 : HasFDerivAt (fun x ↦ sdeStochasticFlow f g g' w T s u ω₀ x)
          (((ContinuousMap.evalCLM (R := ℝ) (⟨u, hu⟩ : Icc 0 T)).comp (fderiv ℝ Φ_path y₀)).comp
            (ContinuousLinearMap.id ℝ X)) x_s :=
        ((heval.comp x_s ((hasFDerivAt_id x_s).sub_const (G₀ s))).add_const
          (G₀ u)).congr_of_eventuallyEq (.of_forall fun x ↦ by
            dsimp only
            rw [sdeStochasticFlow_def]
            rfl)
      rwa [ContinuousLinearMap.comp_id] at h1
    change (fderiv ℝ (fun x ↦ sdeStochasticFlow f g g' w T s u ω₀ x) x_s) v = _
    rw [hcomp.fderiv]; rfl
  have hδx_cont : ContinuousOn δx (Icc 0 T) :=
    ((ξ.continuous.comp (continuous_projIcc (h := hT))).continuousOn).congr fun u hu ↦ by
      rw [hδx_eq_ξ u hu]; simp [projIcc_of_mem hT hu]
  let G_sub : Icc 0 T → X → X := fun t y ↦ F t y
  have hG_c : Continuous (Function.uncurry G_sub) :=
    hF_cont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.2, mem_univ _⟩
  have hG_fd : Continuous (fun p : Icc 0 T × X ↦ fderiv ℝ (G_sub p.1) p.2) :=
    (continuousOn_fderiv_of_iteratedFDeriv_one (hF_iter 1 (by simp))).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.2, mem_univ _⟩
  let Nem : C(Icc 0 T, X) → C(Icc 0 T, X) := fun η ↦
    ⟨fun t : Icc 0 T ↦ G_sub t (η t), hG_c.comp (continuous_id.prodMk η.continuous)⟩
  let VOp : C(Icc 0 T, X) →L[ℝ] C(Icc 0 T, X) :=
    ContinuousMap.intervalIntegralOperator 0 T hT -
      (ContinuousLinearMap.const ℝ (Icc 0 T)).comp
        ((ContinuousMap.evalCLM (R := ℝ) (⟨s, hs⟩ : Icc 0 T)).comp
          (ContinuousMap.intervalIntegralOperator 0 T hT))
  have hVOp_apply (η : C(Icc 0 T, X)) (u : Icc 0 T) :
      VOp η u = ∫ τ in s..(u : ℝ), η (projIcc 0 T hT τ) := by
    have hc := η.continuous.comp (continuous_projIcc (h := hT))
    simp only [VOp, FunLike.coe_sub, Pi.sub_apply, ContinuousMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.const_apply_apply,
      ContinuousMap.evalCLM_apply, ContinuousMap.intervalIntegralOperator_apply]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 s) (hc.intervalIntegrable (μ := volume) s (u : ℝ))
    dsimp only [Function.comp_apply] at hadd
    change (∫ τ in 0..(u : ℝ), η (projIcc 0 T hT τ)) -
        ∫ τ in 0..s, η (projIcc 0 T hT τ) = _
    rw [← hadd, add_sub_cancel_left]
  have hfp (y : X) :
      Φ_path y = ContinuousLinearMap.const ℝ (Icc 0 T) y + VOp (Nem (Φ_path y)) := by
    ext u; simp only [Φ_path, ContinuousMap.add_apply, ContinuousLinearMap.const_apply_apply,
      hVOp_apply, ContinuousMap.coe_mk]
    rw [ODE.nonautFlow_eq_integral hs hF_cont hF_lip y u.2]
    exact congrArg (y + ·) (intervalIntegral.integral_congr fun τ hτ ↦ by
      simp only [Nem, G_sub, projIcc_of_mem hT (uIcc_subset_Icc hs u.2 hτ)]; rfl)
  have hNem_fd := hasFDerivAt_nemytskii_Icc G_sub hG_c
    (fun t ↦ (hF_sm t t.2).differentiable (by simp)) hG_fd (Φ_path y₀)
  have hξ_eq := ((hΦ_diff y₀).hasFDerivAt.congr_of_eventuallyEq
    (.of_forall fun y ↦ (hfp y).symm)).unique
      ((ContinuousLinearMap.const ℝ (Icc 0 T)).hasFDerivAt.add
        ((VOp.hasFDerivAt.comp (Φ_path y₀) hNem_fd).comp y₀ (hΦ_diff y₀).hasFDerivAt))
  have hδx_int : ∀ u ∈ Icc 0 T, δx u = v +
      ∫ τ in s..u, fderiv ℝ (fun y ↦ f y τ) (sdeStochasticFlow f g g' w T s τ ω₀ x_s) (δx τ) := by
    intro u hu
    have hv_apply := congrArg (fun L : X →L[ℝ] C(Icc 0 T, X) ↦ L v ⟨u, hu⟩) hξ_eq
    simp only [add_apply, ContinuousMap.add_apply, ContinuousLinearMap.const_apply_apply,
      ContinuousLinearMap.comp_apply, hVOp_apply] at hv_apply
    rw [hδx_eq_ξ u hu, hv_apply]
    refine congrArg (v + ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
    have hτ_mem := uIcc_subset_Icc hs hu hτ
    simp only [projIcc_of_mem hT hτ_mem, ContinuousMap.applyContinuousLinearMap_apply,
      ContinuousMap.coe_mk, G_sub, hF_fd τ hτ_mem, Φ_path, y₀, F, G₀]
    rw [← sdeStochasticFlow_def, hδx_eq_ξ τ hτ_mem]
  have hδx_deriv : ∀ u ∈ Ioo 0 T, HasDerivAt δx
      (fderiv ℝ (fun y ↦ f y u) (sdeStochasticFlow f g g' w T s u ω₀ x_s) (δx u)) u := by
    intro u hu
    let q : ℝ → X := fun τ ↦
      fderiv ℝ (G_sub (projIcc 0 T hT τ)) (Φ_path y₀ (projIcc 0 T hT τ)) (ξ (projIcc 0 T hT τ))
    have hq_cont : Continuous q :=
      ((hG_fd.comp (continuous_id.prodMk (Φ_path y₀).continuous)).clm_apply ξ.continuous).comp
        (continuous_projIcc (h := hT))
    have hqu : q u = fderiv ℝ (fun y ↦ f y u)
        (sdeStochasticFlow f g g' w T s u ω₀ x_s) (δx u) := by
      have hu_Icc := Ioo_subset_Icc_self hu
      simp only [q, projIcc_of_mem hT hu_Icc, G_sub, hF_fd u hu_Icc, Φ_path, y₀, F, G₀,
        ContinuousMap.coe_mk]
      rw [← sdeStochasticFlow_def, ← hδx_eq_ξ u hu_Icc]
    refine (((hq_cont.integral_hasStrictDerivAt s u).hasDerivAt.const_add v).congr_of_eventuallyEq
      ?_).congr_deriv hqu
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with r hr
    rw [hδx_int r hr]
    refine congrArg (v + ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
    have hτ_mem := uIcc_subset_Icc hs hr hτ
    simp only [q, projIcc_of_mem hT hτ_mem, G_sub, hF_fd τ hτ_mem, Φ_path, y₀, F, G₀,
      ContinuousMap.coe_mk]
    rw [← sdeStochasticFlow_def, ← hδx_eq_ξ τ hτ_mem]
  exact ⟨hδx_cont, by simpa using hδx_int s hs, hδx_int, hδx_deriv⟩

private lemma backwardLinearAdjoint_eq [CompleteSpace X]
    {f : X → ℝ → X} {g g' : ℝ → (W →L[ℝ] X)} {w : ℝ → Ω → W} {T K s t : ℝ} {ω₀ : Ω}
    {L : X → ℝ} {x_t : X} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hf_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (fun x ↦ f x τ))
    (hf_iter : ∀ k : ℕ, k ≤ 1 →
      ContinuousOn (fun p : ℝ × X ↦ iteratedFDeriv ℝ k (fun y ↦ f y p.1) p.2) (Icc 0 T ×ˢ univ))
    (hf_deriv_le : ∀ τ ∈ Icc 0 T, ∀ x : X, ‖fderiv ℝ (fun y ↦ f y τ) x‖ ≤ K)
    (hg_cont : ContinuousOn g (Icc 0 T)) (hg'_cont : ContinuousOn g' (Icc 0 T))
    (hw_cont : ContinuousOn (fun τ ↦ w τ ω₀) (Icc 0 T)) (hL : DifferentiableAt ℝ L x_t) :
    let Ψ : ℝ → X := fun u ↦ sdeBackwardFlow f g g' w T u t ω₀ x_t
    let Flin : ℝ → (X →L[ℝ] ℝ) → (X →L[ℝ] ℝ) :=
      fun τ b ↦ -b.comp (fderiv ℝ (fun y ↦ f y τ) (Ψ τ))
    ContinuousOn (Function.uncurry Flin) (Icc 0 T ×ˢ univ) ∧
    (∀ τ ∈ Icc 0 T, ∀ b₁ b₂ : X →L[ℝ] ℝ, ‖Flin τ b₁ - Flin τ b₂‖ ≤ max K 0 * ‖b₁ - b₂‖) ∧
    sdeBackwardAdjointFlow f g g' w T L s t ω₀ x_t =
      ODE.nonautFlow Flin 0 T t (fderiv ℝ L x_t) s := by
  intro Ψ Flin
  have hf_cont := continuousOn_of_iteratedFDeriv_zero (hf_iter 0 (Nat.zero_le 1))
  have hf_lip := lip_of_norm_fderiv_le hf_smooth hf_deriv_le
  have hΨ_cont :=
    continuousOn_sdeStochasticFlow_time ht hf_cont hf_lip hg_cont hg'_cont hw_cont x_t
  have hΨ_cont' : ContinuousOn Ψ (Icc 0 T) := by
    simpa only [Ψ, sdeBackwardFlow_def] using hΨ_cont
  have hA_cont : ContinuousOn (fun τ ↦ fderiv ℝ (fun y ↦ f y τ) (Ψ τ)) (Icc 0 T) :=
    (continuousOn_fderiv_of_iteratedFDeriv_one (F := fun τ y ↦ f y τ) (hf_iter 1 le_rfl)).comp
      (continuousOn_id.prodMk hΨ_cont') fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hFlin_cont : ContinuousOn (Function.uncurry Flin) (Icc 0 T ×ˢ univ) :=
    ((continuousOn_snd.clm_comp (hA_cont.comp continuousOn_fst
      fun p (hp : p ∈ Icc 0 T ×ˢ univ) ↦ hp.1)).neg)
  have hFlin_lip : ∀ τ ∈ Icc 0 T, ∀ b₁ b₂ : X →L[ℝ] ℝ,
      ‖Flin τ b₁ - Flin τ b₂‖ ≤ max K 0 * ‖b₁ - b₂‖ := fun τ hτ b₁ b₂ ↦ by
    have heq : Flin τ b₁ - Flin τ b₂ = -(b₁ - b₂).comp (fderiv ℝ (fun y ↦ f y τ) (Ψ τ)) := by
      ext v; simp [Flin]; ring
    rw [heq, norm_neg]
    exact ((b₁ - b₂).opNorm_comp_le _).trans <| (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right ((hf_deriv_le τ hτ (Ψ τ)).trans (le_max_left K 0))
        (norm_nonneg _))
  refine ⟨hFlin_cont, hFlin_lip, ?_⟩
  let B := ODE.nonautFlow Flin 0 T t (fderiv ℝ L x_t)
  have hB_cont := ODE.continuousOn_nonautFlow ht hFlin_cont hFlin_lip (fderiv ℝ L x_t)
  ext v
  let x_s : X := Ψ s
  have hΦ_x_s (u : ℝ) (hu : u ∈ Icc 0 T) : sdeStochasticFlow f g g' w T s u ω₀ x_s = Ψ u := by
    simpa only [Ψ, x_s, sdeBackwardFlow_def] using
      sdeStochasticFlow_comp ht hs hu hf_cont hf_lip hg_cont hg'_cont hw_cont x_t
  obtain ⟨hδ_cont, _, _, hδ_deriv⟩ := variational_integral_sdeStochasticFlow hs
    hf_smooth hf_iter hf_deriv_le hg_cont hg'_cont hw_cont x_s v
  have hpair_zero : ∀ u ∈ Ioo (min s t) (max s t), HasDerivWithinAt
      (fun τ ↦ B τ (fderiv ℝ (fun y ↦ sdeStochasticFlow f g g' w T s τ ω₀ y) x_s v))
      0 (Ioi u) u := fun u hu ↦ by
    have hu_Ioo : u ∈ Ioo 0 T :=
      ⟨lt_of_le_of_lt (le_min hs.1 ht.1) hu.1, lt_of_lt_of_le hu.2 (max_le hs.2 ht.2)⟩
    have hδu := hδ_deriv u hu_Ioo
    rw [hΦ_x_s u (Ioo_subset_Icc_self hu_Ioo)] at hδu
    have hprod := (ODE.hasDerivAt_nonautFlow ht hFlin_cont hFlin_lip (fderiv ℝ L x_t)
      hu_Ioo).clm_apply hδu
    simp only [Flin, neg_apply, ContinuousLinearMap.comp_apply, neg_add_cancel] at hprod
    exact hprod.hasDerivWithinAt
  have hpair_eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    ((hB_cont.clm_apply hδ_cont).mono (uIcc_subset_Icc hs ht)) hpair_zero intervalIntegrable_const
  rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at hpair_eq
  have hBt : B t = fderiv ℝ L x_t := ODE.nonautFlow_init Flin ht (fderiv ℝ L x_t)
  have hΦ_diff_t : DifferentiableAt ℝ (fun y ↦ sdeStochasticFlow f g g' w T s t ω₀ y) x_s := by
    obtain ⟨_, hFl⟩ := shiftedField_cont_and_lip (hs.1.trans hs.2) ⟨le_rfl, hs.1.trans hs.2⟩
      hf_cont hf_lip hg_cont hg'_cont hw_cont
    have hfl_sm : ∀ τ ∈ Icc 0 T, ContDiff ℝ ((0 : ℕ∞) + 1)
        (sdeShiftedField f g g' (fun u ↦ w u ω₀) τ) := fun τ hτ ↦
      shiftedField_contDiff ((hf_smooth τ hτ).of_le (by simp))
    have hflow_diff : ContDiff ℝ ((0 : ℕ∞) + 1)
        (fun y ↦ ODE.nonautFlow (sdeShiftedField f g g' (fun u ↦ w u ω₀)) 0 T s
          (y - additiveStratonovichIntegral g g' (fun u ↦ w u ω₀) 0 s) t +
          additiveStratonovichIntegral g g' (fun u ↦ w u ω₀) 0 t) :=
      ((ODE.contDiff_nonautFlow (n := 0) hs ht hfl_sm
        (fun k hk ↦ shiftedField_iter (hs.1.trans hs.2) hg_cont hg'_cont hw_cont
          (hf_iter k (by exact_mod_cast hk))) hFl).comp
        (contDiff_id.sub (contDiff_const (c :=
          additiveStratonovichIntegral g g' (fun u ↦ w u ω₀) 0 s)))).add
        (contDiff_const (c := additiveStratonovichIntegral g g' (fun u ↦ w u ω₀) 0 t))
    have hflow_eq : (fun y ↦ ODE.nonautFlow (sdeShiftedField f g g' (fun u ↦ w u ω₀)) 0 T s
        (y - additiveStratonovichIntegral g g' (fun u ↦ w u ω₀) 0 s) t +
        additiveStratonovichIntegral g g' (fun u ↦ w u ω₀) 0 t) =
        (fun y ↦ sdeStochasticFlow f g g' w T s t ω₀ y) := by
      ext y; rw [sdeStochasticFlow_def]
    rw [hflow_eq] at hflow_diff
    exact hflow_diff.differentiable (by simp) x_s
  have hchain : sdeBackwardAdjointFlow f g g' w T L s t ω₀ x_t v =
      (fderiv ℝ L x_t) (fderiv ℝ (fun y ↦ sdeStochasticFlow f g g' w T s t ω₀ y) x_s v) := by
    have hst_id : sdeStochasticFlow f g g' w T s t ω₀ x_s = x_t := by
      simpa only [x_s, hΦ_x_s t ht] using sdeBackwardFlow_self f g g' w ht ω₀ x_t
    have hL_at : HasFDerivAt L (fderiv ℝ L x_t) (sdeStochasticFlow f g g' w T s t ω₀ x_s) := by
      rw [hst_id]; exact hL.hasFDerivAt
    have hc : HasFDerivAt (fun x ↦ L (sdeStochasticFlow f g g' w T s t ω₀ x))
        ((fderiv ℝ L x_t).comp (fderiv ℝ (fun y ↦ sdeStochasticFlow f g g' w T s t ω₀ y) x_s))
        x_s :=
      hL_at.comp x_s hΦ_diff_t.hasFDerivAt
    change (fderiv ℝ (fun x ↦ L (sdeStochasticFlow f g g' w T s t ω₀ x)) x_s) v = _
    rw [hc.fderiv]; rfl
  have h0_eq : fderiv ℝ (fun y ↦ sdeStochasticFlow f g g' w T s s ω₀ y) x_s v = v := by
    have hself : (fun y ↦ sdeStochasticFlow f g g' w T s s ω₀ y) = id :=
      funext (sdeStochasticFlow_self f g g' w hs ω₀)
    simp [hself]
  change (fderiv ℝ (fun x ↦ L (sdeStochasticFlow f g g' w T s t ω₀ x)) (Ψ s)) v = B s v
  rw [← show sdeBackwardAdjointFlow f g g' w T L s t ω₀ x_t v =
      (fderiv ℝ (fun x ↦ L (sdeStochasticFlow f g g' w T s t ω₀ x)) (Ψ s)) v from rfl,
    hchain, ← hBt, hpair_eq, h0_eq]

/-- Backward adjoint integral equation for `sdeBackwardAdjointFlow`: when the diffusion operator
$g(t)$ is independent of the state, $\partial g / \partial x = 0$ so the stochastic Stratonovich
term vanishes and $\widecheck{A}_{s,t}(\omega_0, x_t)$ solves the deterministic integral equation
$$\widecheck{A}_{s,t}(\omega_0, x_t) = D\mathcal{L}(x_t) +
\int_s^t \widecheck{A}_{u,t}(\omega_0, x_t) \circ_L D_x f(\widecheck{\Psi}_{u,t}(\omega_0, x_t),
u)\,\mathrm{d}u.$$ -/
theorem sdeBackwardAdjointFlow_eq_integral [CompleteSpace X]
    {f : X → ℝ → X} {g g' : ℝ → (W →L[ℝ] X)} {w : ℝ → Ω → W} {T K s t : ℝ} {ω₀ : Ω}
    {L : X → ℝ} {x_t : X}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hf_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (fun x ↦ f x τ))
    (hf_iter : ∀ k : ℕ, k ≤ 1 →
      ContinuousOn (fun p : ℝ × X ↦ iteratedFDeriv ℝ k (fun y ↦ f y p.1) p.2) (Icc 0 T ×ˢ univ))
    (hf_deriv_le : ∀ τ ∈ Icc 0 T, ∀ x : X, ‖fderiv ℝ (fun y ↦ f y τ) x‖ ≤ K)
    (hg_cont : ContinuousOn g (Icc 0 T)) (hg'_cont : ContinuousOn g' (Icc 0 T))
    (hw_cont : ContinuousOn (fun τ ↦ w τ ω₀) (Icc 0 T))
    (hL : DifferentiableAt ℝ L x_t) :
    sdeBackwardAdjointFlow f g g' w T L s t ω₀ x_t =
      fderiv ℝ L x_t + ∫ u in s..t,
        (sdeBackwardAdjointFlow f g g' w T L u t ω₀ x_t).comp
          (fderiv ℝ (fun y ↦ f y u) (sdeBackwardFlow f g g' w T u t ω₀ x_t)) := by
  obtain ⟨hFlin_c, hFlin_l, hB_eq⟩ := backwardLinearAdjoint_eq hs ht
    hf_smooth hf_iter hf_deriv_le hg_cont hg'_cont hw_cont hL
  rw [hB_eq, ODE.nonautFlow_eq_integral ht hFlin_c hFlin_l (fderiv ℝ L x_t) hs,
    intervalIntegral.integral_symm s t]
  have hcongr : (∫ u in s..t,
      -(ODE.nonautFlow
          (fun τ (b : X →L[ℝ] ℝ) ↦
            -b.comp (fderiv ℝ (fun y ↦ f y τ) (sdeBackwardFlow f g g' w T τ t ω₀ x_t)))
          0 T t (fderiv ℝ L x_t) u).comp
        (fderiv ℝ (fun y ↦ f y u) (sdeBackwardFlow f g g' w T u t ω₀ x_t))) =
      -(∫ u in s..t,
        (sdeBackwardAdjointFlow f g g' w T L u t ω₀ x_t).comp
          (fderiv ℝ (fun y ↦ f y u) (sdeBackwardFlow f g g' w T u t ω₀ x_t))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [(backwardLinearAdjoint_eq (uIcc_subset_Icc hs ht hu) ht hf_smooth hf_iter hf_deriv_le
      hg_cont hg'_cont hw_cont hL).2.2]
  rw [hcongr, neg_neg]

/-- Reduction of the adjoint Stratonovich SDE to a backwards-in-time ODE on any complete real
normed space $X$: for state-independent $C^1$ diffusion $g(t)$, the adjoint process
$a_x(t, \omega_0) = \partial \mathcal{L}(x_T) / \partial x_t$ has terminal value
$D\mathcal{L}(x_T(\omega_0))$, is pathwise $C^1$ on $[0, T]$, solves
$\mathrm{d}a_x(t)/\mathrm{d}t = -a_x(t) \circ_L D_x f(x_t, t)$, and is the unique continuous
solution on $[0, T]$. -/
theorem sdeAdjointProcess_is_ode [CompleteSpace X]
    {f : X → ℝ → X} {g g' : ℝ → (W →L[ℝ] X)} {w : ℝ → Ω → W} {T K : ℝ} {ω₀ : Ω}
    {L : X → ℝ} {x₀ : X} (hT : 0 ≤ T)
    (hf_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (fun x ↦ f x τ))
    (hf_iter : ∀ k : ℕ, k ≤ 1 →
      ContinuousOn (fun p : ℝ × X ↦ iteratedFDeriv ℝ k (fun y ↦ f y p.1) p.2) (Icc 0 T ×ˢ univ))
    (hf_deriv_le : ∀ τ ∈ Icc 0 T, ∀ x : X, ‖fderiv ℝ (fun y ↦ f y τ) x‖ ≤ K)
    (hg_cont : ContinuousOn g (Icc 0 T)) (hg'_cont : ContinuousOn g' (Icc 0 T))
    (hw_cont : ContinuousOn (fun τ ↦ w τ ω₀) (Icc 0 T))
    (hL : DifferentiableAt ℝ L (sdeStochasticFlow f g g' w T 0 T ω₀ x₀)) :
    let x : ℝ → X := fun t ↦ sdeStochasticFlow f g g' w T 0 t ω₀ x₀
    let a_x : ℝ → (X →L[ℝ] ℝ) := fun t ↦ sdeAdjointProcess f g g' w T L x₀ t ω₀
    a_x T = fderiv ℝ L (x T) ∧
    ContDiffOn ℝ 1 a_x (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt a_x
      (-(a_x t).comp (fderiv ℝ (fun y ↦ f y t) (x t))) (Icc 0 T) t) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt a_x
      (-(a_x t).comp (fderiv ℝ (fun y ↦ f y t) (x t))) t) ∧
    (∀ b : ℝ → (X →L[ℝ] ℝ), ContinuousOn b (Icc 0 T) → b T = fderiv ℝ L (x T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt b (-(b t).comp (fderiv ℝ (fun y ↦ f y t) (x t))) t) →
      EqOn b a_x (Icc 0 T)) := by
  intro x a_x
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hf_cont := continuousOn_of_iteratedFDeriv_zero (hf_iter 0 (Nat.zero_le 1))
  have hf_lip := lip_of_norm_fderiv_le hf_smooth hf_deriv_le
  have hΨ_eq_x (t : ℝ) (ht : t ∈ Icc 0 T) : sdeBackwardFlow f g g' w T t T ω₀ (x T) = x t := by
    dsimp only [x]
    rw [← sdeStochasticFlow_comp h0T ht hTT hf_cont hf_lip hg_cont hg'_cont hw_cont x₀]
    exact sdeBackwardFlow_sdeStochasticFlow ht hTT hf_cont hf_lip hg_cont hg'_cont hw_cont (x t)
  let Flin : ℝ → (X →L[ℝ] ℝ) → (X →L[ℝ] ℝ) :=
    fun τ b ↦ -b.comp (fderiv ℝ (fun y ↦ f y τ) (sdeBackwardFlow f g g' w T τ T ω₀ (x T)))
  obtain ⟨hFlin_c, hFlin_l, _⟩ := backwardLinearAdjoint_eq hTT hTT
    hf_smooth hf_iter hf_deriv_le hg_cont hg'_cont hw_cont hL
  have ha_eq_B (t : ℝ) (ht : t ∈ Icc 0 T) :
      a_x t = ODE.nonautFlow Flin 0 T T (fderiv ℝ L (x T)) t := by
    change sdeAdjointFlow f g g' w T L t T ω₀ (x t) = _
    rw [← hΨ_eq_x t ht, ← sdeBackwardAdjointFlow_def]
    exact (backwardLinearAdjoint_eq ht hTT hf_smooth hf_iter hf_deriv_le
      hg_cont hg'_cont hw_cont hL).2.2
  have ha_T : a_x T = fderiv ℝ L (x T) := by rw [ha_eq_B T hTT, ODE.nonautFlow_init Flin hTT]
  have ha_dw : ∀ t ∈ Icc 0 T, HasDerivWithinAt a_x
      (-(a_x t).comp (fderiv ℝ (fun y ↦ f y t) (x t))) (Icc 0 T) t := fun t ht ↦ by
    have hd := (ODE.hasDerivWithinAt_nonautFlow hTT hFlin_c hFlin_l (fderiv ℝ L (x T)) ht).congr
      (fun u hu ↦ ha_eq_B u hu) (ha_eq_B t ht)
    refine hd.congr_deriv ?_
    change -ODE.nonautFlow Flin 0 T T (fderiv ℝ L (x T)) t ∘SL
        fderiv ℝ (fun y ↦ f y t) (sdeBackwardFlow f g g' w T t T ω₀ (x T)) = _
    rw [← ha_eq_B t ht, hΨ_eq_x t ht]
  have ha_d : ∀ t ∈ Ioo 0 T, HasDerivAt a_x
      (-(a_x t).comp (fderiv ℝ (fun y ↦ f y t) (x t))) t := fun t ht ↦
    (ha_dw t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have ha_c1 : ContDiffOn ℝ 1 a_x (Icc 0 T) := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · rw [Icc_self]; exact contDiffOn_const.congr fun t ht ↦ by rw [mem_singleton_iff.mp ht]
    · have hud := uniqueDiffOn_Icc hT_pos
      rw [contDiffOn_one_iff_derivWithin hud]
      refine ⟨fun t ht ↦ (ha_dw t ht).differentiableWithinAt, ?_⟩
      have hx_cont :=
        continuousOn_sdeStochasticFlow_time h0T hf_cont hf_lip hg_cont hg'_cont hw_cont x₀
      have hJx_cont : ContinuousOn (fun t ↦ fderiv ℝ (fun y ↦ f y t) (x t)) (Icc 0 T) :=
        (continuousOn_fderiv_of_iteratedFDeriv_one (F := fun τ y ↦ f y τ)
          (hf_iter 1 le_rfl)).comp (continuousOn_id.prodMk hx_cont) fun t ht ↦ ⟨ht, mem_univ _⟩
      have hax_cont : ContinuousOn a_x (Icc 0 T) := fun t ht ↦ (ha_dw t ht).continuousWithinAt
      exact (hax_cont.clm_comp hJx_cont).neg.congr
        fun t ht ↦ (ha_dw t ht).derivWithin (hud t ht)
  refine ⟨ha_T, ha_c1, ha_dw, ha_d, fun b hb_c hb_T hb_d t ht ↦ ?_⟩
  have hb_eq := ODE.eq_nonautFlow_of_hasDerivAt hTT hFlin_c hFlin_l hb_c hb_T
    (fun u hu ↦ by
      have h := hb_d u hu
      have hrhs : -(b u).comp (fderiv ℝ (fun y ↦ f y u) (x u)) = Flin u (b u) := by
        dsimp only [Flin]; rw [hΨ_eq_x u (Ioo_subset_Icc_self hu)]
      rwa [hrhs] at h) ht
  exact hb_eq.trans (ha_eq_B t ht).symm

/-- Euclidean Wiener-process formulation of the adjoint SDE-to-ODE reduction: for
$f : \mathbb{R}^d \to \mathbb{R} \to \mathbb{R}^d$ in $\mathcal{C}_b^{\infty,1}$,
$g : \mathbb{R} \to (\mathbb{R}^{d_w} \to_L \mathbb{R}^d)$ in $\mathcal{C}^1$, differentiable
loss $\mathcal{L} : \mathbb{R}^d \to \mathbb{R}$, and a genuine $d_w$-dimensional filtered Wiener
process `IsFilteredIndepPreBrownian ℱ B P` with almost surely continuous paths, `P` is a
probability measure, `twoSidedFiltration w 0 t ≤ ℱ t.toNNReal` for $t \ge 0$, each coordinate
$B_i$ is `IsPreBrownianReal`, and almost surely $x_t(\omega_0)$ solves the forward Stratonovich
SDE while $a_x(t, \omega_0)$ is the unique $C^1$ solution to the backwards-in-time adjoint ODE on
$[0, T]$. -/
theorem sdeAdjointProcess_euclidean_wiener_is_ode {d d_w : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d_w → ℝ≥0 → Ω → ℝ}
    (hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ i : Fin d_w, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ B i t ω₀))
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {g g' : ℝ → (EuclideanSpace ℝ (Fin d_w) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {T : ℝ≥0} {K : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf_smooth : ∀ τ ∈ Icc (0 : ℝ) T, ContDiff ℝ ∞ (fun x ↦ f x τ))
    (hf_iter : ∀ k : ℕ,
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ k (fun y ↦ f y p.1) p.2) (Icc (0 : ℝ) T ×ˢ univ))
    (hf_deriv_le : ∀ τ ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fun y ↦ f y τ) x‖ ≤ K)
    (hg_deriv : ∀ τ ∈ Icc (0 : ℝ) T, HasDerivWithinAt g (g' τ) (Icc (0 : ℝ) T) τ)
    (hg'_cont : ContinuousOn g' (Icc (0 : ℝ) T))
    (hL : Differentiable ℝ L) :
    let w : ℝ → Ω → EuclideanSpace ℝ (Fin d_w) :=
      fun t ω₀ ↦ WithLp.toLp 2 (fun i : Fin d_w ↦ B i t.toNNReal ω₀)
    MeasureTheory.IsProbabilityMeasure P ∧
    (∀ t : ℝ, 0 ≤ t → twoSidedFiltration w 0 t ≤ ℱ t.toNNReal) ∧
    (∀ i : Fin d_w, ProbabilityTheory.IsPreBrownianReal (B i) P) ∧
    (∀ᵐ ω₀ ∂P,
      let x : ℝ → EuclideanSpace ℝ (Fin d) :=
        fun t ↦ sdeStochasticFlow f g g' w T 0 t ω₀ x₀
      let a_x : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
        fun t ↦ sdeAdjointProcess f g g' w T L x₀ t ω₀
      (∀ t ∈ Icc (0 : ℝ) T, x t = x₀ + (∫ u in (0 : ℝ)..t, f (x u) u) +
        additiveStratonovichIntegral g g' (fun u ↦ w u ω₀) 0 t) ∧
      a_x T = fderiv ℝ L (x T) ∧
      ContDiffOn ℝ 1 a_x (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt a_x
        (-(a_x t).comp (fderiv ℝ (fun y ↦ f y t) (x t))) (Icc (0 : ℝ) T) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt a_x
        (-(a_x t).comp (fderiv ℝ (fun y ↦ f y t) (x t))) t) ∧
      (∀ b : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        ContinuousOn b (Icc (0 : ℝ) T) → b T = fderiv ℝ L (x T) →
        (∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt b (-(b t).comp (fderiv ℝ (fun y ↦ f y t) (x t))) t) →
        EqOn b a_x (Icc (0 : ℝ) T))) := by
  intro w
  have hfil : ∀ t : ℝ, 0 ≤ t → twoSidedFiltration w 0 t ≤ ℱ t.toNNReal := by
    intro t _
    have hw_meas : ∀ r : ℝ, r ≤ t → Measurable[ℱ t.toNNReal] (w r) := fun r hr ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin d_w ↦ ℝ)).measurable.comp
        (@Measurable.of_eval Ω (Fin d_w) (fun _ ↦ ℝ) (ℱ t.toNNReal) _ _ fun i ↦
          (hB.2.2.1 i r.toNNReal).mono (ℱ.mono (Real.toNNReal_le_toNNReal hr)) le_rfl)
    rw [twoSidedFiltration_def]
    exact iSup₂_le fun u _ ↦ iSup₂_le fun v huv ↦ iSup_le fun hvt ↦
      (continuous_sub.measurable.comp
        ((hw_meas v hvt).prodMk (hw_meas u (huv.trans hvt)))).comap_le
  refine ⟨hB.1, hfil, hB.2.1, ?_⟩
  have hf_sm1 : ∀ τ ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x ↦ f x τ) :=
    fun τ hτ ↦ (hf_smooth τ hτ).of_le (by simp)
  have hf_cont := continuousOn_of_iteratedFDeriv_zero (hf_iter 0)
  have hf_lip := lip_of_norm_fderiv_le hf_sm1 hf_deriv_le
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) T) := fun τ hτ ↦ (hg_deriv τ hτ).continuousWithinAt
  filter_upwards [eventually_all.mpr hB_cont] with ω₀ hω
  have hw_cont : ContinuousOn (fun τ ↦ w τ ω₀) (Icc (0 : ℝ) T) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d_w ↦ ℝ)).comp
      (continuous_pi fun i ↦ (hω i).comp continuous_real_toNNReal)).continuousOn
  have hsde : ∀ t ∈ Icc (0 : ℝ) T, sdeStochasticFlow f g g' w T 0 t ω₀ x₀ =
      x₀ + (∫ u in (0 : ℝ)..t, f (sdeStochasticFlow f g g' w T 0 u ω₀ x₀) u) +
        additiveStratonovichIntegral g g' (fun u ↦ w u ω₀) 0 t := fun t ht ↦
    sdeStochasticFlow_eq_integral ⟨le_rfl, T.coe_nonneg⟩ ht hf_cont hf_lip hg_cont hg'_cont
      hw_cont x₀
  have hadj := sdeAdjointProcess_is_ode T.coe_nonneg hf_sm1 (fun k _ ↦ hf_iter k) hf_deriv_le
    hg_cont hg'_cont hw_cont (hL (sdeStochasticFlow f g g' w (T : ℝ) 0 (T : ℝ) ω₀ x₀))
  exact ⟨hsde, hadj.1, hadj.2.1, hadj.2.2.1, hadj.2.2.2.1, hadj.2.2.2.2⟩

end AdjointFlow

/-! ### 4. Exact Solution of Adjoint Diffusion SDEs, Cycle-SDE, and Wiener Benchmark -/

section AdjointDiffusionSDE

variable {X Z Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Drift vector field $f_{\mathrm{SDE}}(\theta, x, z, t) =
f(t) x + \frac{g(t)^2}{\sigma_t}\epsilon_\theta(x, z, t)$ of the empirical reverse-time diffusion
SDE, differing from `pfVectorField` by the factor of $2$ multiplying the noise network. -/
def sdeDriftField (f g σ : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (t : ℝ) : X :=
  f t • x + (g t ^ 2 / σ t) • ε θ x z t

/-- Definitional unfolding of `sdeDriftField`. -/
theorem sdeDriftField_def (f g σ : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (t : ℝ) :
    sdeDriftField f g σ ε θ x z t = f t • x + (g t ^ 2 / σ t) • ε θ x z t := by rfl

/-- Algebraic correspondence between `sdeDriftField` and `pfVectorField`: replacing $\epsilon$ by
$2\epsilon$ in `pfVectorField` recovers `sdeDriftField` identically. -/
theorem sdeDriftField_eq_pfVectorField_two_smul (f g σ : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (t : ℝ) :
    sdeDriftField f g σ ε θ x z t =
      pfVectorField f g σ (fun θ' x' z' t' ↦ (2 : ℝ) • ε θ' x' z' t') θ x z t := by
  rw [sdeDriftField_def, pfVectorField_def, smul_smul]; congr 1; congr 1; ring

private lemma integral_smul_comp_two {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : ℝ → ℝ) (a_x : ℝ → X →L[ℝ] ℝ) (J : ℝ → Y →L[ℝ] X) (a b : ℝ) :
    (∫ l in a..b, w l • (a_x l).comp ((2 : ℝ) • J l)) =
      (2 : ℝ) • ∫ l in a..b, w l • (a_x l).comp (J l) := by
  rw [← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun l _ ↦ by
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]; ring

/-- Exact variation-of-constants solution of the adjoint diffusion SDE system
$(a_x, a_z, a_\theta)$ in the half log-SNR domain, exhibiting the factor of $2$ on all three
exponential integrals relative to the probability flow ODE adjoint solution. -/
theorem adjoint_sde_exact_logSNR
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {α σ t_lam : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_z : ℝ → Z →L[ℝ] ℝ} {a_θ : ℝ → Θ →L[ℝ] ℝ}
    {Jx : ℝ → X →L[ℝ] X} {Jz : ℝ → Z →L[ℝ] X} {Jθ : ℝ → Θ →L[ℝ] X} {t s : ℝ}
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u)
    (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ uIcc t s, 0 < α u)
    (hσ_pos : ∀ u ∈ uIcc t s, 0 < σ u)
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (uIcc t s))
    (ht_inv : ∀ u ∈ uIcc t s, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (halfLogSNR α σ '' uIcc t s))
    (hJx_cont : ContinuousOn Jx (uIcc t s))
    (hJz_cont : ContinuousOn Jz (uIcc t s))
    (hJθ_cont : ContinuousOn Jθ (uIcc t s))
    (ha_x : ∀ u ∈ uIcc t s, HasDerivAt a_x
      (-(vpDrift α u • a_x u) - (vpDiffusionSq α σ u / σ u) • (a_x u).comp (Jx u)) u)
    (ha_z : ∀ u ∈ uIcc t s, HasDerivAt a_z
      (-((vpDiffusionSq α σ u / σ u) • (a_x u).comp (Jz u))) u)
    (ha_θ : ∀ u ∈ uIcc t s, HasDerivAt a_θ
      (-((vpDiffusionSq α σ u / σ u) • (a_x u).comp (Jθ u))) u) :
    (a_x s = (α t / α s) • a_x t +
      (2 / α s) • ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) ^ 2 * Real.exp (-l)) • (a_x (t_lam l)).comp (Jx (t_lam l))) ∧
    (a_z s = a_z t +
      (2 : ℝ) • ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) * Real.exp (-l)) • (a_x (t_lam l)).comp (Jz (t_lam l))) ∧
    (a_θ s = a_θ t +
      (2 : ℝ) • ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) * Real.exp (-l)) • (a_x (t_lam l)).comp (Jθ (t_lam l))) := by
  have hode := adjoint_ode_exact_logSNR
    (Jx := fun u ↦ (2 : ℝ) • Jx u) (Jz := fun u ↦ (2 : ℝ) • Jz u) (Jθ := fun u ↦ (2 : ℝ) • Jθ u)
    hα hσ hα_pos hσ_pos hlam'_cont ht_inv ht_cont
    ((continuousOn_const (c := (2 : ℝ))).smul hJx_cont)
    ((continuousOn_const (c := (2 : ℝ))).smul hJz_cont)
    ((continuousOn_const (c := (2 : ℝ))).smul hJθ_cont)
    (fun u hu ↦ (ha_x u hu).congr_deriv (by
      ext v; simp only [sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        map_smul, smul_eq_mul]; ring))
    (fun u hu ↦ (ha_z u hu).congr_deriv (by
      ext v; simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        map_smul, smul_eq_mul]; ring))
    (fun u hu ↦ (ha_θ u hu).congr_deriv (by
      ext v; simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        map_smul, smul_eq_mul]; ring))
  rcases hode with ⟨hx, hz, hθ⟩
  rw [integral_smul_comp_two _ (fun l ↦ a_x (t_lam l)) (fun l ↦ Jx (t_lam l)), smul_smul,
    show (1 / α s) * 2 = 2 / α s by ring] at hx
  rw [integral_smul_comp_two _ (fun l ↦ a_x (t_lam l)) (fun l ↦ Jz (t_lam l))] at hz
  rw [integral_smul_comp_two _ (fun l ↦ a_x (t_lam l)) (fun l ↦ Jθ (t_lam l))] at hθ
  exact ⟨hx, hz, hθ⟩

/-- Exact solution of the continuous adjoint ODE system of the empirical diffusion SDE drift
`sdeDriftField (vpDrift α) g σ ε` in the half log-SNR domain, stated directly in terms of the
Fréchet derivatives of $\epsilon_\theta$ with respect to $x_t$, $z$, and $\theta$. -/
theorem empiricalAdjoint_sde_exact_logSNR
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {α σ g t_lam : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X}
    {x : ℝ → X} {z : Z} {θ : Θ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_z : ℝ → Z →L[ℝ] ℝ} {a_θ : ℝ → Θ →L[ℝ] ℝ} {t s : ℝ}
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u)
    (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ uIcc t s, 0 < α u)
    (hσ_pos : ∀ u ∈ uIcc t s, 0 < σ u)
    (hg_sq : ∀ u ∈ uIcc t s, g u ^ 2 = vpDiffusionSq α σ u)
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (uIcc t s))
    (ht_inv : ∀ u ∈ uIcc t s, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (halfLogSNR α σ '' uIcc t s))
    (hε_x : ∀ u ∈ uIcc t s, DifferentiableAt ℝ (fun x' ↦ ε θ x' z u) (x u))
    (hε_z : ∀ u ∈ uIcc t s, DifferentiableAt ℝ (fun z' ↦ ε θ (x u) z' u) z)
    (hε_θ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ (fun θ' ↦ ε θ' (x u) z u) θ)
    (hJx_cont : ContinuousOn (fun u ↦ fderiv ℝ (fun x' ↦ ε θ x' z u) (x u)) (uIcc t s))
    (hJz_cont : ContinuousOn (fun u ↦ fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z) (uIcc t s))
    (hJθ_cont : ContinuousOn (fun u ↦ fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ) (uIcc t s))
    (ha_x : ∀ u ∈ uIcc t s, HasDerivAt a_x
      (-(a_x u).comp
        (fderiv ℝ (fun x' ↦ sdeDriftField (vpDrift α) g σ ε θ x' z u) (x u))) u)
    (ha_z : ∀ u ∈ uIcc t s, HasDerivAt a_z
      (-(a_x u).comp
        (fderiv ℝ (fun z' ↦ sdeDriftField (vpDrift α) g σ ε θ (x u) z' u) z)) u)
    (ha_θ : ∀ u ∈ uIcc t s, HasDerivAt a_θ
      (-(a_x u).comp
        (fderiv ℝ (fun θ' ↦ sdeDriftField (vpDrift α) g σ ε θ' (x u) z u) θ)) u) :
    (a_x s = (α t / α s) • a_x t +
      (2 / α s) • ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) ^ 2 * Real.exp (-l)) •
          (a_x (t_lam l)).comp (fderiv ℝ (fun x' ↦ ε θ x' z (t_lam l)) (x (t_lam l)))) ∧
    (a_z s = a_z t +
      (2 : ℝ) • ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) * Real.exp (-l)) •
          (a_x (t_lam l)).comp (fderiv ℝ (fun z' ↦ ε θ (x (t_lam l)) z' (t_lam l)) z)) ∧
    (a_θ s = a_θ t +
      (2 : ℝ) • ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) * Real.exp (-l)) •
          (a_x (t_lam l)).comp (fderiv ℝ (fun θ' ↦ ε θ' (x (t_lam l)) z (t_lam l)) θ)) := by
  refine adjoint_sde_exact_logSNR
    (Jx := fun u ↦ fderiv ℝ (fun x' ↦ ε θ x' z u) (x u))
    (Jz := fun u ↦ fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z)
    (Jθ := fun u ↦ fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ)
    hα hσ hα_pos hσ_pos hlam'_cont ht_inv ht_cont hJx_cont hJz_cont hJθ_cont
    (fun u hu ↦ ?_) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · have hfd : fderiv ℝ (fun x' ↦ sdeDriftField (vpDrift α) g σ ε θ x' z u) (x u) =
        vpDrift α u • ContinuousLinearMap.id ℝ X +
          (g u ^ 2 / σ u) • fderiv ℝ (fun x' ↦ ε θ x' z u) (x u) :=
      (((hasFDerivAt_id (x u)).const_smul (vpDrift α u)).add
        ((hε_x u hu).hasFDerivAt.const_smul (g u ^ 2 / σ u))).fderiv
    refine (ha_x u hu).congr_deriv ?_
    rw [hfd, hg_sq u hu]; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, neg_apply,
      add_apply, sub_apply, smul_apply, map_add, map_smul, smul_eq_mul]; ring
  · have hfd : fderiv ℝ (fun z' ↦ sdeDriftField (vpDrift α) g σ ε θ (x u) z' u) z =
        (g u ^ 2 / σ u) • fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z :=
      (((hε_z u hu).hasFDerivAt.const_smul (g u ^ 2 / σ u)).const_add
        (vpDrift α u • x u)).fderiv
    refine (ha_z u hu).congr_deriv ?_
    rw [hfd, hg_sq u hu]; ext v; simp
  · have hfd : fderiv ℝ (fun θ' ↦ sdeDriftField (vpDrift α) g σ ε θ' (x u) z u) θ =
        (g u ^ 2 / σ u) • fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ :=
      (((hε_θ u hu).hasFDerivAt.const_smul (g u ^ 2 / σ u)).const_add
        (vpDrift α u • x u)).fderiv
    refine (ha_θ u hu).congr_deriv ?_
    rw [hfd, hg_sq u hu]; ext v; simp

/-- First-order SDE DPM-Solver-1 step:
$$x_t = \frac{\alpha_t}{\alpha_s}x_s - 2\sigma_t(e^h - 1)\epsilon_\theta(x_s, z, s) +
\sigma_t\sqrt{e^{2h} - 1}\,\epsilon_s.$$ -/
def sdeDPMSolver1Step (α σ : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (z : Z) (s t h : ℝ) (x_s ε_s : X) : X :=
  (α t / α s) • x_s - (2 * σ t * (Real.exp h - 1)) • ε θ x_s z s +
    (σ t * Real.sqrt (Real.exp (2 * h) - 1)) • ε_s

/-- Definitional unfolding of `sdeDPMSolver1Step`. -/
theorem sdeDPMSolver1Step_def (α σ : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (z : Z) (s t h : ℝ) (x_s ε_s : X) :
    sdeDPMSolver1Step α σ ε θ z s t h x_s ε_s =
      (α t / α s) • x_s - (2 * σ t * (Real.exp h - 1)) • ε θ x_s z s +
        (σ t * Real.sqrt (Real.exp (2 * h) - 1)) • ε_s := by rfl

/-- Cycle-SDE inferred noise $\epsilon_s$ from consecutive trajectory states $(x_s, x_t)$:
$$\epsilon_s = \frac{1}{\sigma_t\sqrt{e^{2h} - 1}}\left(x_t - \frac{\alpha_t}{\alpha_s}x_s +
2\sigma_t(e^h - 1)\epsilon_\theta(x_s, z, s)\right).$$ -/
def cycleSDENoise (α σ : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (z : Z) (s t h : ℝ) (x_s x_t : X) : X :=
  (1 / (σ t * Real.sqrt (Real.exp (2 * h) - 1))) •
    (x_t - (α t / α s) • x_s + (2 * σ t * (Real.exp h - 1)) • ε θ x_s z s)

/-- Definitional unfolding of `cycleSDENoise`. -/
theorem cycleSDENoise_def (α σ : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (z : Z) (s t h : ℝ) (x_s x_t : X) :
    cycleSDENoise α σ ε θ z s t h x_s x_t =
      (1 / (σ t * Real.sqrt (Real.exp (2 * h) - 1))) •
        (x_t - (α t / α s) • x_s + (2 * σ t * (Real.exp h - 1)) • ε θ x_s z s) := by rfl

/-- Single-step exact Cycle-SDE inversion: whenever $\sigma_t > 0$ and step size $h > 0$,
`sdeDPMSolver1Step` driven by `cycleSDENoise` reconstructs $x_t$ identically, and conversely
`cycleSDENoise` recovers the driving noise $\epsilon_s$ from `sdeDPMSolver1Step`. -/
theorem sdeDPMSolver1Step_cycleSDENoise {α σ : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X}
    {θ : Θ} {z : Z} {s t h : ℝ} (hσt : 0 < σ t) (hh : 0 < h)
    (x_s x_t ε_s : X) :
    sdeDPMSolver1Step α σ ε θ z s t h x_s (cycleSDENoise α σ ε θ z s t h x_s x_t) = x_t ∧
    cycleSDENoise α σ ε θ z s t h x_s (sdeDPMSolver1Step α σ ε θ z s t h x_s ε_s) = ε_s := by
  have hexp : 0 < Real.exp (2 * h) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hc_ne : σ t * Real.sqrt (Real.exp (2 * h) - 1) ≠ 0 :=
    mul_ne_zero hσt.ne' (Real.sqrt_pos.mpr hexp).ne'
  refine ⟨?_, ?_⟩
  · rw [sdeDPMSolver1Step_def, cycleSDENoise_def, smul_smul, mul_one_div_cancel hc_ne, one_smul]
    abel
  · rw [cycleSDENoise_def, sdeDPMSolver1Step_def,
      show (α t / α s) • x_s - (2 * σ t * (Real.exp h - 1)) • ε θ x_s z s +
          (σ t * Real.sqrt (Real.exp (2 * h) - 1)) • ε_s - (α t / α s) • x_s +
          (2 * σ t * (Real.exp h - 1)) • ε θ x_s z s =
        (σ t * Real.sqrt (Real.exp (2 * h) - 1)) • ε_s by abel,
      smul_smul, one_div_mul_cancel hc_ne, one_smul]

/-- Multi-step trajectory rollout of `sdeDPMSolver1Step` along a time schedule
$\tau : \mathrm{Fin}(N + 1) \to \mathbb{R}$ and step-size sequence
$h : \mathrm{Fin}\,N \to \mathbb{R}$ driven by injected noises $\eta : \mathrm{Fin}\,N \to X$. -/
def cycleSDETrajectory (α σ : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    {N : ℕ} (τ : Fin (N + 1) → ℝ) (h : Fin N → ℝ) (x₀ : X) (η : Fin N → X) :
    Fin (N + 1) → X :=
  @Fin.induction N (fun _ ↦ X) x₀ fun i x_cur ↦
    sdeDPMSolver1Step α σ ε θ z (τ i.castSucc) (τ i.succ) (h i) x_cur (η i)

/-- Exact $N$-step Cycle-SDE trajectory reconstruction: for any reference trajectory
$x : \mathrm{Fin}(N + 1) \to X$ and schedule with $\alpha(\tau_j) > 0$, $\sigma(\tau_j) > 0$, and
$h_i = \lambda_{\tau_{i+1}} - \lambda_{\tau_i} > 0$, rolling out `cycleSDETrajectory` from $x_0$
with the Cycle-SDE noises
`fun i ↦ cycleSDENoise α σ ε θ z (τ i.castSucc) (τ i.succ) (h i) (x i.castSucc) (x i.succ)`
reconstructs $x_j$ at every step $j \in \mathrm{Fin}(N + 1)$, and satisfies the exact SNR ratio
identity $e^{h_i} = (\alpha_{\tau_{i+1}} \sigma_{\tau_i}) / (\alpha_{\tau_i} \sigma_{\tau_{i+1}})$.
-/
theorem cycleSDE_reconstruct_trajectory {α σ : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X}
    {θ : Θ} {z : Z} {N : ℕ} {τ : Fin (N + 1) → ℝ} {h : Fin N → ℝ}
    (hα : ∀ j : Fin (N + 1), 0 < α (τ j)) (hσ : ∀ j : Fin (N + 1), 0 < σ (τ j))
    (hh_eq : ∀ i : Fin N, h i = halfLogSNR α σ (τ i.succ) - halfLogSNR α σ (τ i.castSucc))
    (hlam : ∀ i : Fin N, halfLogSNR α σ (τ i.castSucc) < halfLogSNR α σ (τ i.succ))
    (x : Fin (N + 1) → X) (j : Fin (N + 1)) :
    cycleSDETrajectory α σ ε θ z τ h (x 0)
      (fun i ↦ cycleSDENoise α σ ε θ z (τ i.castSucc) (τ i.succ) (h i) (x i.castSucc) (x i.succ))
      j = x j ∧
    ∀ i : Fin N, Real.exp (h i) =
      (α (τ i.succ) * σ (τ i.castSucc)) / (α (τ i.castSucc) * σ (τ i.succ)) := by
  refine ⟨?_, ?_⟩
  · induction j using Fin.induction with
    | zero => simp [cycleSDETrajectory]
    | succ i ih =>
      simp only [cycleSDETrajectory, Fin.induction_succ] at ih ⊢
      rw [ih]
      have hi : 0 < h i := (hh_eq i) ▸ sub_pos.mpr (hlam i)
      exact (sdeDPMSolver1Step_cycleSDENoise (hσ i.succ) hi (x i.castSucc) (x i.succ) 0).1
  · intro i
    rw [hh_eq i, Real.exp_sub, exp_halfLogSNR (hα i.succ) (hσ i.succ),
      exp_halfLogSNR (hα i.castSucc) (hσ i.castSucc), div_div_div_eq, mul_comm (σ (τ i.succ))]

private lemma halfLogSNR_linearVP_strictAntiOn_aux {β₀ β₁ : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ < β₁) :
    StrictAntiOn (halfLogSNR (linearVPAlpha β₀ β₁) (linearVPSigma β₀ β₁)) (Ioi 0) := by
  intro u hu v hv huv
  have hdiff : 0 < β₁ - β₀ := sub_pos.mpr hβ
  have huv_log : linearVPLogAlpha β₀ β₁ v < linearVPLogAlpha β₀ β₁ u := by
    rw [linearVPLogAlpha_def, linearVPLogAlpha_def]
    have hsq : u ^ 2 < v ^ 2 := sq_lt_sq' (by linarith [hu.out]) huv
    have hp1 : ((β₁ - β₀) / 4) * u ^ 2 < ((β₁ - β₀) / 4) * v ^ 2 :=
      mul_lt_mul_of_pos_left hsq (div_pos hdiff (by norm_num))
    have hp2 : (β₀ / 2) * u < (β₀ / 2) * v := mul_lt_mul_of_pos_left huv (by positivity)
    linarith
  have hα_lt : linearVPAlpha β₀ β₁ v < linearVPAlpha β₀ β₁ u := by
    rw [linearVPAlpha_def, linearVPAlpha_def]
    exact Real.exp_lt_exp.mpr huv_log
  have hαv_pos := linearVPAlpha_pos β₀ β₁ v
  have hαu_pos := linearVPAlpha_pos β₀ β₁ u
  have hσu_pos := linearVPSigma_pos hβ₀ hβ.le hu
  have hσv_pos := linearVPSigma_pos hβ₀ hβ.le hv
  have hσ_lt : linearVPSigma β₀ β₁ u < linearVPSigma β₀ β₁ v := by
    refine Real.sqrt_lt_sqrt (linearVPSigmaSq_pos hβ₀ hβ.le hu).le ?_
    rw [linearVPSigmaSq_def, linearVPSigmaSq_def]
    nlinarith
  have hdiv_lt : linearVPAlpha β₀ β₁ v / linearVPSigma β₀ β₁ v <
      linearVPAlpha β₀ β₁ u / linearVPSigma β₀ β₁ u :=
    (div_lt_div_iff₀ hσv_pos hσu_pos).mpr (by nlinarith [hα_lt, hσ_lt, hαv_pos, hσu_pos])
  rw [halfLogSNR_def, halfLogSNR_def]
  exact Real.log_lt_log (div_pos hαv_pos hσv_pos) hdiv_lt

/-- Genuine Wiener-space non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` driven by the
canonical 2-dimensional filtered Brownian motion `piGluedWienerProcess (Fin 2)` under
`piGluedWienerMeasure (Fin 2)`: jointly instantiates the Euclidean Wiener SDE-to-ODE adjoint
reduction, the factor-of-2 half log-SNR exact adjoint SDE solution on the linear VP schedule
$(\beta_0 = 1/10, \beta_1 = 20)$, and exact 2-step `Cycle-SDE` trajectory reconstruction. -/
theorem benchmark_adjoint_sde_wiener :
    let Ω₂ := Fin 2 → ℕ → C(unitInterval, ℝ)
    let P₂ := ProbabilityTheory.piGluedWienerMeasure (Fin 2)
    let B₂ := ProbabilityTheory.piGluedWienerProcess (Fin 2)
    let w₂ : ℝ → Ω₂ → EuclideanSpace ℝ (Fin 2) :=
      fun t ω₀ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ B₂ i t.toNNReal ω₀)
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x _ ↦ benchmarkShiftOp x
    let g₂ : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let g₂' : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun _ ↦ 0
    let L₂ : EuclideanSpace ℝ (Fin 2) → ℝ := benchmarkCovector1
    let α := linearVPAlpha (1 / 10) 20
    let σ := linearVPSigma (1 / 10) 20
    let t_lam := linearVPInvHalfLogSNR (1 / 10) 20
    let a_x_sde : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun u ↦
      (1 / α u) • (benchmarkCovector1 - ((2 : ℝ) * (σ u / α u)) • benchmarkCovector0)
    let a_z_sde : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun u ↦
      -((2 : ℝ) * (σ u / α u)) • benchmarkCovector1 +
        ((2 : ℝ) * (σ u / α u) ^ 2) • benchmarkCovector0
    let τ₂ : Fin 3 → ℝ := ![3 / 4, 1 / 2, 1 / 4]
    let h₂ : Fin 2 → ℝ := fun i ↦ halfLogSNR α σ (τ₂ i.succ) - halfLogSNR α σ (τ₂ i.castSucc)
    (∃ ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₂),
      ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B₂ P₂) ∧
    (∀ᵐ ω₀ ∂P₂,
      let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ sdeStochasticFlow f₂ g₂ g₂' w₂ 1 0 t ω₀ 0
      let a_x : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
        fun t ↦ sdeAdjointProcess f₂ g₂ g₂' w₂ 1 L₂ 0 t ω₀
      a_x 1 = benchmarkCovector1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a_x
        (-(a_x t).comp (fderiv ℝ (fun y ↦ f₂ y t) (x t))) (Icc (0 : ℝ) 1) t)) ∧
    (a_x_sde (3 / 4) =
      (α (1 / 4) / α (3 / 4)) • a_x_sde (1 / 4) +
      (2 / α (3 / 4)) • ∫ l in halfLogSNR α σ (1 / 4)..halfLogSNR α σ (3 / 4),
        (α (t_lam l) ^ 2 * Real.exp (-l)) •
          (a_x_sde (t_lam l)).comp ((1 / α (t_lam l)) • benchmarkShiftOp)) ∧
    (a_z_sde (3 / 4) =
      a_z_sde (1 / 4) +
      (2 : ℝ) • ∫ l in halfLogSNR α σ (1 / 4)..halfLogSNR α σ (3 / 4),
        (α (t_lam l) * Real.exp (-l)) •
          (a_x_sde (t_lam l)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
    (∀ x_ref : Fin 3 → EuclideanSpace ℝ (Fin 2), ∀ j : Fin 3,
      cycleSDETrajectory α σ benchmarkNoiseNet 0 0 τ₂ h₂ (x_ref 0)
        (fun i ↦ cycleSDENoise α σ benchmarkNoiseNet 0 0
          (τ₂ i.castSucc) (τ₂ i.succ) (h₂ i) (x_ref i.castSucc) (x_ref i.succ)) j = x_ref j) := by
  intro Ω₂ P₂ B₂ w₂ f₂ g₂ g₂' L₂ α σ t_lam a_x_sde a_z_sde τ₂ h₂
  have hBM := ProbabilityTheory.isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hBM_cont := (ProbabilityTheory.isIndepBrownian_piGluedWienerProcess (Fin 2)).2
  have hf₂_iter : ∀ k : ℕ, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      iteratedFDeriv ℝ k (fun y ↦ f₂ y p.1) p.2) (Icc (0 : ℝ) (1 : ℝ≥0) ×ˢ univ) := fun k ↦
    ((benchmarkShiftOp.contDiff (n := (k : ℕ∞ω))).continuous_iteratedFDeriv
      le_rfl).comp_continuousOn continuousOn_snd
  have heucl := sdeAdjointProcess_euclidean_wiener_is_ode hBM hBM_cont (g := g₂) (g' := g₂')
    (T := 1) (K := ‖benchmarkShiftOp‖) (L := L₂) (x₀ := 0)
    (fun _ _ ↦ benchmarkShiftOp.contDiff) hf₂_iter
    (fun _ _ x ↦ by rw [benchmarkShiftOp.fderiv])
    (fun u _ ↦ hasDerivWithinAt_const u _ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))
    continuousOn_const benchmarkCovector1.differentiable
  have hβ₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hβ : (1 / 10 : ℝ) < 20 := by norm_num
  have hu_pos : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), 0 < u := fun u hu ↦ by
    rw [uIcc_of_le (by norm_num)] at hu; linarith [hu.1]
  have hα_pos : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), 0 < α u := fun u _ ↦ linearVPAlpha_pos _ _ u
  have hσSq_pos : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), 0 < linearVPSigmaSq (1 / 10) 20 u :=
    fun u hu ↦ linearVPSigmaSq_pos hβ₀ hβ.le (hu_pos u hu)
  have hσ_pos : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), 0 < σ u :=
    fun u hu ↦ linearVPSigma_pos hβ₀ hβ.le (hu_pos u hu)
  have hα_diff : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), DifferentiableAt ℝ α u :=
    fun u _ ↦ (hasDerivAt_linearVPAlpha (1 / 10) 20 u).differentiableAt
  have hσ_diff : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), DifferentiableAt ℝ σ u :=
    fun u hu ↦ (hasDerivAt_linearVPSigma (hσSq_pos u hu)).differentiableAt
  have hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (uIcc (1 / 4 : ℝ) (3 / 4)) := by
    have hcongr : EqOn (deriv (halfLogSNR α σ))
        (fun u ↦ (-((20 - 1 / 10) / 2) * u - (1 / 10) / 2) -
          (((20 - 1 / 10) * u + 1 / 10) *
            Real.exp (-((20 - 1 / 10) / 2) * u ^ 2 - (1 / 10) * u)) /
            (2 * linearVPSigmaSq (1 / 10) 20 u)) (uIcc (1 / 4 : ℝ) (3 / 4)) := fun u hu ↦ by
      have h2 : deriv σ u / σ u = (((20 - 1 / 10) * u + 1 / 10) *
          Real.exp (-((20 - 1 / 10) / 2) * u ^ 2 - (1 / 10) * u)) /
          (2 * linearVPSigmaSq (1 / 10) 20 u) := by
        dsimp only [σ]
        rw [(hasDerivAt_linearVPSigma (hσSq_pos u hu)).deriv, div_div, mul_assoc, ← sq,
          linearVPSigma_def, Real.sq_sqrt (hσSq_pos u hu).le]
      rw [deriv_halfLogSNR (hα_diff u hu) (hσ_diff u hu) (hα_pos u hu).ne' (hσ_pos u hu).ne',
        ← vpDrift_eq_deriv_div (hα_diff u hu) (hα_pos u hu).ne', vpDrift_linearVPAlpha, h2]
    refine ContinuousOn.congr ?_ hcongr
    have hden : ContinuousOn (fun u : ℝ ↦ 2 * linearVPSigmaSq (1 / 10) 20 u)
        (uIcc (1 / 4 : ℝ) (3 / 4)) := continuous_const.continuousOn.mul
      (fun u _ ↦ (hasDerivAt_linearVPSigmaSq (1 / 10) 20 u).continuousAt.continuousWithinAt)
    exact (((continuous_const.mul continuous_id).sub continuous_const).continuousOn).sub
      (((((continuous_const.mul continuous_id).add continuous_const).mul
        (Real.continuous_exp.comp (((continuous_const.mul (continuous_id.pow 2)).sub
          (continuous_const.mul continuous_id))))).continuousOn).div hden
        fun u hu ↦ by linarith [hσSq_pos u hu])
  have hJx_cont : ContinuousOn (fun u : ℝ ↦ (1 / α u) • benchmarkShiftOp)
      (uIcc (1 / 4 : ℝ) (3 / 4)) :=
    (continuousOn_const.div (fun u hu ↦ (hα_diff u hu).continuousAt.continuousWithinAt)
      fun u hu ↦ (hα_pos u hu).ne').smul continuousOn_const
  have ha_x_deriv : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), HasDerivAt a_x_sde
      (-(vpDrift α u • a_x_sde u) -
        (vpDiffusionSq α σ u / σ u) • (a_x_sde u).comp ((1 / α u) • benchmarkShiftOp)) u := by
    intro u hu
    have hαu := hα_diff u hu; have hσu := hσ_diff u hu
    have hα0 := (hα_pos u hu).ne'; have hσ0 := (hσ_pos u hu).ne'
    have hratio := hasDerivAt_sigma_div_alpha hαu hσu hα0 hσ0
    have hinv_α : HasDerivAt (fun s ↦ 1 / α s) (-(vpDrift α u) * (1 / α u)) u := by
      rw [vpDrift_eq_deriv_div hαu hα0]
      convert (hasDerivAt_const u (1 : ℝ)).div hαu.hasDerivAt hα0 using 1; field_simp; ring
    have hinter : HasDerivAt (fun s ↦ benchmarkCovector1 - (2 * (σ s / α s)) • benchmarkCovector0)
        ((-(2 * (-(σ u / α u) * deriv (halfLogSNR α σ) u))) • benchmarkCovector0) u := by
      convert (hasDerivAt_const u benchmarkCovector1).sub
        ((hratio.const_mul (2 : ℝ)).smul_const benchmarkCovector0) using 1; ext v; simp
    convert hinv_α.smul hinter using 1
    have hcomp : (a_x_sde u).comp ((1 / α u) • benchmarkShiftOp) =
        (1 / α u ^ 2) • benchmarkCovector0 := by ext v; simp [a_x_sde, α, sq]; ring
    have hvp := neg_vpDiffusionSq_div_two_sigma hαu hσu hα0 hσ0
    rw [hcomp]; ext v
    simp only [a_x_sde, sub_apply, neg_apply, smul_apply, add_apply, smul_eq_mul]
    have hvp' : -(vpDiffusionSq α σ u / σ u) * (1 / α u ^ 2) =
        2 * (1 / α u) * (σ u / α u * deriv (halfLogSNR α σ) u) := by
      have : -(vpDiffusionSq α σ u / σ u) = 2 * (-(vpDiffusionSq α σ u / (2 * σ u))) := by ring
      rw [this, hvp]; field_simp
    linarith [congrArg (· * benchmarkCovector0 v) hvp']
  have ha_z_deriv : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), HasDerivAt a_z_sde
      (-((vpDiffusionSq α σ u / σ u) •
        (a_x_sde u).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))) u := by
    intro u hu
    have hαu := hα_diff u hu; have hσu := hσ_diff u hu
    have hα0 := (hα_pos u hu).ne'; have hσ0 := (hσ_pos u hu).ne'
    have hratio := hasDerivAt_sigma_div_alpha hαu hσu hα0 hσ0
    have h1 := ((hratio.const_mul (2 : ℝ)).neg.smul_const benchmarkCovector1)
    have h2 := ((hratio.pow 2).const_mul (2 : ℝ)).smul_const benchmarkCovector0
    have hsum : HasDerivAt a_z_sde
        ((-((2 : ℝ) * (-(σ u / α u) * deriv (halfLogSNR α σ) u))) • benchmarkCovector1 +
          (2 * ((2 : ℕ) * (σ u / α u) ^ (2 - 1) * (-(σ u / α u) * deriv (halfLogSNR α σ) u))) •
            benchmarkCovector0) u := by
      convert h1.add h2 using 1
    convert hsum using 1
    have hvp := neg_vpDiffusionSq_div_two_sigma hαu hσu hα0 hσ0
    have hvp2 : -(vpDiffusionSq α σ u / σ u) = 2 * (σ u * deriv (halfLogSNR α σ) u) := by
      have : -(vpDiffusionSq α σ u / σ u) = 2 * (-(vpDiffusionSq α σ u / (2 * σ u))) := by ring
      rw [this, hvp]
    ext v
    simp only [a_x_sde, ContinuousLinearMap.comp_id, sub_apply, neg_apply, smul_apply, add_apply,
      smul_eq_mul, Nat.reduceSub, pow_one]
    have halg : -(vpDiffusionSq α σ u / σ u *
          (1 / α u * (benchmarkCovector1 v - 2 * (σ u / α u) * benchmarkCovector0 v))) =
        (-(vpDiffusionSq α σ u / σ u)) *
          (1 / α u * (benchmarkCovector1 v - 2 * (σ u / α u) * benchmarkCovector0 v)) := by ring
    rw [halg, hvp2]; field_simp [hα0]; ring
  have hsde_sol := adjoint_sde_exact_logSNR hα_diff hσ_diff hα_pos hσ_pos hlam'_cont
    (fun u hu ↦ linearVPInvHalfLogSNR_halfLogSNR hβ₀ hβ (hu_pos u hu))
    (continuous_linearVPInvHalfLogSNR (1 / 10) 20).continuousOn
    hJx_cont continuousOn_const continuousOn_const ha_x_deriv ha_z_deriv ha_z_deriv
  refine ⟨⟨_, hBM⟩, heucl.2.2.2.mono fun ω₀ hω ↦ ?_, hsde_sol.1, hsde_sol.2.1, fun x_ref j ↦ ?_⟩
  · refine ⟨?_, fun t ht ↦ ?_⟩
    · have h1 := hω.2.1; rw [benchmarkCovector1.fderiv] at h1
      simpa only [f₂, g₂', w₂, NNReal.coe_one] using h1
    · simpa only [f₂, g₂', w₂, NNReal.coe_one, benchmarkShiftOp.fderiv] using hω.2.2.2.1 t ht
  · refine (cycleSDE_reconstruct_trajectory (fun j ↦ linearVPAlpha_pos _ _ (τ₂ j))
      (fun j ↦ linearVPSigma_pos hβ₀ hβ.le (by fin_cases j <;> norm_num [τ₂]))
      (fun _ ↦ rfl) (fun i ↦ by
        fin_cases i <;> exact halfLogSNR_linearVP_strictAntiOn_aux hβ₀ hβ
          (by norm_num [τ₂]) (by norm_num [τ₂]) (by norm_num [τ₂]))
      x_ref j).1

end AdjointDiffusionSDE

end Papers.arxiv_2405_15020
