module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import Papers.arxiv_2405_08623.CellProjection
public import Papers.arxiv_2405_08623.MeanFieldFlow

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Spike-Smooth Taylor Remainder Bounds for Graphon Mean-Field Flows (Lemma 6)

First- and second-order variational spike-smooth estimates along single-particle state jumps
`h_k := stateStepL2 (basisStepState k s' - basisStepState k s)` for `graphonODE`, yielding an
`O(N^(-3/2))` norm bound and `O(N^(-2))` complementary-cell norm bound on the single-jump
first-order Taylor remainder, and establishing the `O(1 / N)` summed remainder estimate of
Lemma 6 of Allmeier and Gast (`arXiv:2405.08623v1`) via
orthogonal cell decomposition (`cellProjCLM` + `cellComplCLM`).

## Main declarations

- **First and second variational spike-smooth bounds**: `norm_fderiv_graphonODE_jump_le`,
  `norm_cellComplCLM_fderiv_graphonODE_jump_le`, `norm_iteratedFDeriv_two_graphonODE_jump_le`,
  `norm_cellComplCLM_iteratedFDeriv_two_graphonODE_jump_le`.
- **Single-jump Taylor remainder bounds**:
  `norm_taylorFirstOrderRemainder_graphonODE_jump_le`,
  `norm_cellComplCLM_taylorFirstOrderRemainder_graphonODE_jump_le`.
- **Discrete jump-intensity bound and Lemma 6**: `abs_discreteJumpIntensity_config_le`,
  `remainderBoundConst`, `norm_summedTaylorRemainder_graphonODE_le`,
  `sum_integral_abs_summedTaylorRemainder_graphonODE_le`.

## Source correspondence

- `arXiv:2405.08623v1`, Appendix A.2: `norm_summedTaylorRemainder_graphonODE_le`,
  `sum_integral_abs_summedTaylorRemainder_graphonODE_le`.

## Formalization Notes

- None; see `TaylorRemainder.lean` for the `1 - δ` integrand note in Appendix A.1–A.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Filter Finset Function MeasureTheory Set
open scoped ContDiff NNReal Topology

/-! ### 1. Variational Path Regularity and Elementary Helpers -/

private lemma norm_jump_vec_le {S : Type*} [Fintype S] [DecidableEq S] (N : ℕ) (k : Fin N)
    (s s' : S) :
    ‖stateStepL2 (basisStepState k s' - basisStepState k s)‖ ≤
      Real.sqrt 2 * Real.sqrt ((N : ℝ)⁻¹) := by
  have hsq : ‖stateStepL2 (basisStepState k s' - basisStepState k s)‖ ^ 2 ≤ 2 * (N : ℝ)⁻¹ := by
    simpa only [div_eq_mul_inv] using norm_sq_stateStepL2_basisStepState_sub_le k s s'
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg N))]
  exact hsq

private lemma norm_jump_vec_le_div {S : Type*} [Fintype S] [DecidableEq S] (N : ℕ) (k : Fin N)
    (s s' : S) :
    ‖stateStepL2 (basisStepState k s' - basisStepState k s)‖ ≤
      Real.sqrt 2 / Real.sqrt (N : ℝ) := by
  simpa only [div_eq_mul_inv, Real.sqrt_inv] using norm_jump_vec_le N k s s'

private lemma continuousOn_graphonODE_and_derivs {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (y h : GraphonStateL2 S) {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun r ↦ graphonODE rUni rPair G r y) (Set.Icc 0 τ) ∧
      ContinuousOn (fun r ↦ fderiv ℝ (graphonODE rUni rPair G r) y h) (Set.Icc 0 τ) ∧
      ContinuousOn (fun r ↦ iteratedFDeriv ℝ 2 (graphonODE rUni rPair G r) y (fun _ ↦ h))
        (Set.Icc 0 τ) := by
  let E := GraphonStateL2 S
  obtain ⟨K, _, hK⟩ := exists_lipschitz_smoothCutoffDrift rUni rPair G
  have hsmooth := contDiff_smoothCutoffDrift rUni rPair G
  have hF_cont : ContinuousOn (Function.uncurry fun _ : ℝ ↦ smoothCutoffDrift rUni rPair G)
      (Set.Icc 0 τ ×ˢ Set.univ) :=
    ((hsmooth.continuous).comp continuous_snd).continuousOn
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = (∞ : ℕ∞ω) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  let Φ : E → C(Set.Icc 0 τ, E) := fun z ↦
    ⟨fun s : Set.Icc 0 τ ↦ ODE.nonautFlow (fun _ ↦ smoothCutoffDrift rUni rPair G) 0 τ 0 z s,
      (ODE.continuousOn_nonautFlow ⟨le_rfl, hτ⟩ hF_cont (fun _ _ ↦ hK) z).comp_continuous
        continuous_subtype_val fun s ↦ s.2⟩
  have hΦ_smooth : ContDiff ℝ (∞ : ℕ∞ω) Φ := by
    simpa [htop] using ODE.contDiff_nonautFlow_path (n := (⊤ : ℕ∞)) (a := 0) (b := τ) (t₀ := 0)
      ⟨le_rfl, hτ⟩ hF_cont (fun _ _ ↦ by simpa [htop] using hsmooth)
      (fun k _ ↦ ((hsmooth.continuous_iteratedFDeriv (by simp)).comp continuous_snd).continuousOn)
      (fun _ _ ↦ hK)
  have hΦ_eval : ∀ (z : E) (s : Set.Icc 0 τ), Φ z s = graphonODE rUni rPair G s z := fun z s ↦ by
    rw [graphonODE_def]
    exact (ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hτ⟩ s.2 hF_cont (fun _ _ ↦ hK) z).symm
  have h0_cont : ContinuousOn (fun r ↦ graphonODE rUni rPair G r y) (Set.Icc 0 τ) :=
    ((Φ y).continuous.comp (continuous_projIcc (h := hτ))).continuousOn.congr fun r hr ↦ by
      simp only [Function.comp_apply, Set.projIcc_of_mem hτ hr, hΦ_eval y ⟨r, hr⟩]
  have h1_eval : ∀ s : Set.Icc 0 τ,
      (fderiv ℝ Φ y h) s = fderiv ℝ (graphonODE rUni rPair G s) y h := fun s ↦ by
    have hev : (ContinuousMap.evalCLM (R := ℝ) s : C(Set.Icc 0 τ, E) →L[ℝ] E) ∘ Φ =
        graphonODE rUni rPair G s := funext fun z ↦ hΦ_eval z s
    rw [← hev, fderiv_comp y (ContinuousMap.evalCLM (R := ℝ) s).differentiableAt
      (hΦ_smooth.differentiable (by simp) y), ContinuousLinearMap.fderiv]; rfl
  have h1_cont : ContinuousOn (fun r ↦ fderiv ℝ (graphonODE rUni rPair G r) y h) (Set.Icc 0 τ) :=
    ((fderiv ℝ Φ y h).continuous.comp (continuous_projIcc (h := hτ))).continuousOn.congr
      fun r hr ↦ by simp only [Function.comp_apply, Set.projIcc_of_mem hτ hr, h1_eval ⟨r, hr⟩]
  have h2_eval : ∀ s : Set.Icc 0 τ,
      (iteratedFDeriv ℝ 2 Φ y (fun _ ↦ h)) s =
        iteratedFDeriv ℝ 2 (graphonODE rUni rPair G s) y (fun _ ↦ h) := fun s ↦ by
    have hev : (ContinuousMap.evalCLM (R := ℝ) s : C(Set.Icc 0 τ, E) →L[ℝ] E) ∘ Φ =
        graphonODE rUni rPair G s := funext fun z ↦ hΦ_eval z s
    have hcomp := (ContinuousMap.evalCLM (R := ℝ) s :
        C(Set.Icc 0 τ, E) →L[ℝ] E).iteratedFDeriv_comp_left
      (f := Φ) (i := 2) (x := y) (hΦ_smooth.contDiffAt) (by simp)
    rw [hev] at hcomp
    exact (congrArg (fun M ↦ M (fun _ ↦ h)) hcomp).symm
  have h2_cont : ContinuousOn
      (fun r ↦ iteratedFDeriv ℝ 2 (graphonODE rUni rPair G r) y (fun _ ↦ h)) (Set.Icc 0 τ) :=
    ((iteratedFDeriv ℝ 2 Φ y (fun _ ↦ h)).continuous.comp
      (continuous_projIcc (h := hτ))).continuousOn.congr fun r hr ↦ by
        simp only [Function.comp_apply, Set.projIcc_of_mem hτ hr, h2_eval ⟨r, hr⟩]
  exact ⟨h0_cont, h1_cont, h2_cont⟩

/-! ### 2. First Variational Spike-Smooth Estimates -/

/-- First variational norm bound along a single-particle state jump
`h_k := stateStepL2 (basisStepState k s' - basisStepState k s)`:
`‖D_x Φ(r, y)(h_k)‖ ≤ √2 * exp (3 * C_R * |S|^2 * τ) / √N` for `0 ≤ r ≤ τ`. -/
theorem norm_fderiv_graphonODE_jump_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {y : GraphonStateL2 S} (hy : IsStateDensityProfile y)
    {N : ℕ} (k : Fin N) (s s' : S) {τ r : ℝ} (_hτ : 0 ≤ τ) (hr : r ∈ Set.Icc 0 τ) :
    ‖fderiv ℝ (graphonODE rUni rPair G r) y
        (stateStepL2 (basisStepState k s' - basisStepState k s))‖ ≤
      Real.sqrt 2 * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) / Real.sqrt (N : ℝ) := by
  have hC : 0 ≤ C_R := ((isBoundedRates_iff C_R rUni rPair).mp hR).1
  let h_k := stateStepL2 (basisStepState k s' - basisStepState k s)
  have h_fd := norm_fderiv_graphonODE_apply_le_of_isStateDensityProfile hR hNN hG hy hr.1 h_k
  have hexp : Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * r) ≤
      Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hr.2 (by positivity)
  calc ‖fderiv ℝ (graphonODE rUni rPair G r) y h_k‖
      ≤ Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * r) * ‖h_k‖ := h_fd
    _ ≤ Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) *
          (Real.sqrt 2 / Real.sqrt (N : ℝ)) :=
        mul_le_mul hexp (norm_jump_vec_le_div N k s s') (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.sqrt 2 * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) / Real.sqrt (N : ℝ) := by
        ring

/-- Closed-form constant `C_ξ` bounding `N * ‖cellComplCLM N k (D_x Φ(r, y)(h_k))‖`
uniformly for `r ∈ [0, τ]` and `N ≥ 1`. -/
def firstVarComplConst (S : Type*) [Fintype S] (C_R τ : ℝ) : ℝ :=
  Real.sqrt 2 * C_R * (Fintype.card S : ℝ) ^ 3 * τ *
    Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ +
      3 * C_R * (Fintype.card S : ℝ) ^ 3 * τ)

/-- Definitional unfolding of `firstVarComplConst`. -/
lemma firstVarComplConst_def (S : Type*) [Fintype S] (C_R τ : ℝ) :
    firstVarComplConst S C_R τ =
      Real.sqrt 2 * C_R * (Fintype.card S : ℝ) ^ 3 * τ *
        Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ +
          3 * C_R * (Fintype.card S : ℝ) ^ 3 * τ) := by rfl

/-- Nonnegativity of `firstVarComplConst`. -/
lemma firstVarComplConst_nonneg (S : Type*) [Fintype S] {C_R τ : ℝ} (hC : 0 ≤ C_R)
    (hτ : 0 ≤ τ) : 0 ≤ firstVarComplConst S C_R τ := by
  rw [firstVarComplConst_def]; positivity

private lemma norm_graphonODE_le_three_halves {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {y : GraphonStateL2 S} (hy : IsStateDensityProfile y) {τ : ℝ} :
    ∀ u ∈ Set.Icc 0 τ, ‖graphonODE rUni rPair G u y‖ ≤ 3 / 2 := fun u hu ↦
  (norm_graphonODE_le_one hR hNN hG hy hu.1).trans (by norm_num)

private lemma continuous_graphonDriftDerivCLM {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) :
    Continuous (fun z : GraphonStateL2 S ↦ graphonDriftDerivCLM rUni rPair G z) := by
  rw [← funext (fderiv_graphonDrift rUni rPair G)]
  exact (contDiff_graphonDrift rUni rPair G (n := (∞ : ℕ∞ω))).continuous_fderiv (by simp)

private lemma gronwallBound_zero_le_mul_exp_at {K E τ r : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hr : r ∈ Set.Icc 0 τ) :
    gronwallBound 0 K E |r - 0| ≤ E * τ * Real.exp (K * τ) := by
  refine (TauCeti.gronwallBound_zero_le_mul_exp hK hE).trans ?_
  rw [sub_zero, abs_of_nonneg hr.1]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hr.2 hE)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hK))
    (Real.exp_pos _).le (mul_nonneg hE hτ_nonneg)
  where hτ_nonneg : 0 ≤ τ := hr.1.trans hr.2

/-- Complementary-cell first variational spike-smooth bound:
`‖cellComplCLM N k (D_x Φ(r, y)(h_k))‖ ≤ firstVarComplConst S C_R τ / N` for `r ∈ [0, τ]`. -/
theorem norm_cellComplCLM_fderiv_graphonODE_jump_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {y : GraphonStateL2 S} (hy : IsStateDensityProfile y)
    {N : ℕ} (k : Fin N) (s s' : S) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Set.Icc 0 τ) :
    ‖cellComplCLM N k (fderiv ℝ (graphonODE rUni rPair G r) y
        (stateStepL2 (basisStepState k s' - basisStepState k s)))‖ ≤
      firstVarComplConst S C_R τ / (N : ℝ) := by
  have hC : 0 ≤ C_R := ((isBoundedRates_iff C_R rUni rPair).mp hR).1
  let E := GraphonStateL2 S
  let h_k : E := stateStepL2 (basisStepState k s' - basisStepState k s)
  let ξ : ℝ → E := fun u ↦ fderiv ℝ (graphonODE rUni rPair G u) y h_k
  let q : ℝ → E := fun u ↦ cellComplCLM N k (ξ u)
  have hcont_all := continuousOn_graphonODE_and_derivs rUni rPair G y h_k hτ
  have hξ_cont : ContinuousOn ξ (Set.Icc 0 τ) := hcont_all.2.1
  have hq_cont : ContinuousOn q (Set.Icc 0 τ) :=
    (cellComplCLM N k).continuous.comp_continuousOn hξ_cont
  have hy_32 := norm_graphonODE_le_three_halves hR hNN hG hy (τ := τ)
  have hA_cont := continuous_graphonDriftDerivCLM rUni rPair G
  let g_int : ℝ → E := fun u ↦
    cellComplCLM N k (graphonDriftDerivCLM rUni rPair G
      (graphonODE rUni rPair G (Set.projIcc 0 τ hτ u) y) (ξ (Set.projIcc 0 τ hτ u)))
  have hg_cont : Continuous g_int := by
    have htraj : Continuous (fun u : ℝ ↦ graphonODE rUni rPair G (Set.projIcc 0 τ hτ u) y) :=
      hcont_all.1.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hτ)))
        fun u ↦ (Set.projIcc 0 τ hτ u).2
    have hξ_p : Continuous (fun u : ℝ ↦ ξ (Set.projIcc 0 τ hτ u)) :=
      hξ_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hτ)))
        fun u ↦ (Set.projIcc 0 τ hτ u).2
    exact (cellComplCLM N k).continuous.comp ((hA_cont.comp htraj).clm_apply hξ_p)
  have hq_int : ∀ u ∈ Set.Icc 0 τ,
      q u = ∫ v in (0 : ℝ)..u, cellComplCLM N k (graphonDriftDerivCLM rUni rPair G
        (graphonODE rUni rPair G v y) (ξ v)) := fun u hu ↦ by
    dsimp only [q]
    have hfeq := fderiv_graphonODE_eq_integral rUni rPair G hτ hy_32 hu h_k
    have hint_f : IntervalIntegrable (fun v ↦ graphonDriftDerivCLM rUni rPair G
        (graphonODE rUni rPair G v y) (ξ v)) MeasureTheory.volume 0 u := by
      have hcont_seg : ContinuousOn (fun v ↦ graphonDriftDerivCLM rUni rPair G
          (graphonODE rUni rPair G v y) (ξ v)) (Set.Icc 0 u) :=
        (hA_cont.comp_continuousOn (hcont_all.1.mono (Set.Icc_subset_Icc_right hu.2))).clm_apply
          (hξ_cont.mono (Set.Icc_subset_Icc_right hu.2))
      rw [← Set.uIcc_of_le hu.1] at hcont_seg
      exact hcont_seg.intervalIntegrable
    change (cellComplCLM N k) (fderiv ℝ (graphonODE rUni rPair G u) y h_k) = _
    rw [hfeq, map_add, cellComplCLM_stateStepL2_basisStepState_sub, zero_add,
      ← (cellComplCLM N k).intervalIntegral_comp_comm hint_f]
  have hq_deriv : ∀ u ∈ Set.Ioo 0 τ,
      HasDerivAt q (cellComplCLM N k (graphonDriftDerivCLM rUni rPair G
        (graphonODE rUni rPair G u y) (ξ u))) u := fun u hu ↦ by
    have hprim : HasDerivAt (fun t ↦ ∫ v in (0 : ℝ)..t, g_int v) (g_int u) u :=
      (hg_cont.integral_hasStrictDerivAt 0 u).hasDerivAt
    simp only [g_int, Set.projIcc_of_mem hτ (Set.Ioo_subset_Icc_self hu)] at hprim
    refine hprim.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hu.1 hu.2) fun t ht ↦ ?_)
    rw [hq_int t ht]
    exact intervalIntegral.integral_congr fun v hv ↦ by
      rw [Set.uIcc_of_le ht.1] at hv
      simp only [Set.projIcc_of_mem hτ ⟨hv.1, hv.2.trans ht.2⟩]
  let K₁ : ℝ := 3 * C_R * (Fintype.card S : ℝ) ^ 3
  let E₁ : ℝ := Real.sqrt 2 * C_R * (Fintype.card S : ℝ) ^ 3 *
    Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) / (N : ℝ)
  have hK₁ : 0 ≤ K₁ := by positivity
  have hE₁ : 0 ≤ E₁ := by positivity
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := q)
    (f' := fun u ↦ cellComplCLM N k (graphonDriftDerivCLM rUni rPair G
      (graphonODE rUni rPair G u y) (ξ u)))
    (a := 0) (b := τ) (t₀ := 0) (δ := 0) (K := K₁) (ε := E₁)
    ⟨le_rfl, hτ⟩ hq_cont hq_deriv
    (by
      have h0 := hq_int 0 ⟨le_rfl, hτ⟩
      simp only [intervalIntegral.integral_same] at h0
      simp [h0])
    (fun u hu ↦ by
      have hu_cc : u ∈ Set.Icc 0 τ := Set.Ioo_subset_Icc_self hu
      have hdrift := norm_cellComplCLM_graphonDriftDerivCLM_le hR hG N k
        (norm_graphonODE_le_one hR hNN hG hy hu_cc.1) (ξ u)
      have hξ_u := norm_fderiv_graphonODE_jump_le hR hNN hG hy k s s' hτ hu_cc
      have hN_inv : Real.sqrt ((N : ℝ)⁻¹) * (Real.sqrt 2 *
          Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) / Real.sqrt (N : ℝ)) =
          Real.sqrt 2 * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) / (N : ℝ) := by
        rw [Real.sqrt_inv]
        by_cases hN0 : (N : ℝ) = 0
        · simp [hN0]
        · calc (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt 2 *
                  Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) / Real.sqrt (N : ℝ))
              = Real.sqrt 2 * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) /
                  (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
            _ = Real.sqrt 2 * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) / (N : ℝ) := by
                rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
      have hsrc : C_R * (Fintype.card S : ℝ) ^ 3 * Real.sqrt ((N : ℝ)⁻¹) * ‖ξ u‖ ≤ E₁ := by
        calc C_R * (Fintype.card S : ℝ) ^ 3 * Real.sqrt ((N : ℝ)⁻¹) * ‖ξ u‖
            ≤ C_R * (Fintype.card S : ℝ) ^ 3 * (Real.sqrt ((N : ℝ)⁻¹) *
                (Real.sqrt 2 * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) /
                  Real.sqrt (N : ℝ))) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hξ_u (Real.sqrt_nonneg _)) (by positivity)
          _ = E₁ := by rw [hN_inv]; dsimp only [E₁]; ring
      exact hdrift.trans (add_le_add_right hsrc _))
    r hr
  refine hgr.trans ((gronwallBound_zero_le_mul_exp_at hK₁ hE₁ hr).trans_eq ?_)
  dsimp only [K₁, E₁, firstVarComplConst]
  have hexp_mul : Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) *
      Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 3 * τ) =
      Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ +
        3 * C_R * (Fintype.card S : ℝ) ^ 3 * τ) := (Real.exp_add _ _).symm
  calc Real.sqrt 2 * C_R * (Fintype.card S : ℝ) ^ 3 *
        Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) / (N : ℝ) * τ *
        Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 3 * τ)
      = Real.sqrt 2 * C_R * (Fintype.card S : ℝ) ^ 3 * τ *
          (Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) *
            Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 3 * τ)) / (N : ℝ) := by ring
    _ = Real.sqrt 2 * C_R * (Fintype.card S : ℝ) ^ 3 * τ *
          Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ +
            3 * C_R * (Fintype.card S : ℝ) ^ 3 * τ) / (N : ℝ) := by rw [hexp_mul]

/-! ### 3. Second Variational Spike-Smooth Estimates -/

/-- Closed-form constant `C_w` bounding `(N * √N) * ‖D²_x Φ(r, y)(h_k, h_k)‖`
uniformly for `r ∈ [0, τ]`. -/
def secondVarNormConst (S : Type*) [Fintype S] (C_R τ : ℝ) : ℝ :=
  2 * C_R * (Fintype.card S : ℝ) ^ 3 * Real.sqrt 2 *
    Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) *
    (Real.sqrt 2 * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) +
      firstVarComplConst S C_R τ) * τ * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ)

/-- Definitional unfolding of `secondVarNormConst`. -/
lemma secondVarNormConst_def (S : Type*) [Fintype S] (C_R τ : ℝ) :
    secondVarNormConst S C_R τ =
      2 * C_R * (Fintype.card S : ℝ) ^ 3 * Real.sqrt 2 *
        Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) *
        (Real.sqrt 2 * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) +
          firstVarComplConst S C_R τ) * τ * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) := by
  rw [secondVarNormConst]

/-- Nonnegativity of `secondVarNormConst`. -/
lemma secondVarNormConst_nonneg (S : Type*) [Fintype S] {C_R τ : ℝ} (hC : 0 ≤ C_R)
    (hτ : 0 ≤ τ) : 0 ≤ secondVarNormConst S C_R τ := by
  have h1 := firstVarComplConst_nonneg S hC hτ
  rw [secondVarNormConst_def]; positivity

private lemma inv_sqrt_mul_div_le_self {N : ℕ} (a b : ℝ) :
    (a / Real.sqrt (N : ℝ)) * (Real.sqrt ((N : ℝ)⁻¹) * (a / Real.sqrt (N : ℝ)) + b / (N : ℝ)) =
      a * (a + b) / ((N : ℝ) * Real.sqrt (N : ℝ)) := by
  by_cases hN0 : (N : ℝ) = 0
  · simp [hN0]
  · have hNpos : 0 < (N : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg N) (Ne.symm hN0)
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    rw [Real.sqrt_inv]
    have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    calc (a / Real.sqrt (N : ℝ)) *
          ((Real.sqrt (N : ℝ))⁻¹ * (a / Real.sqrt (N : ℝ)) + b / (N : ℝ))
        = (a * (a / (Real.sqrt (N : ℝ) ^ 2) + b / (N : ℝ))) / Real.sqrt (N : ℝ) := by ring
      _ = (a * (a / (N : ℝ) + b / (N : ℝ))) / Real.sqrt (N : ℝ) := by rw [hsq]
      _ = a * (a + b) / ((N : ℝ) * Real.sqrt (N : ℝ)) := by field_simp [hNpos.ne', hsq_pos.ne']

/-- Second variational norm bound along a single-particle state jump:
`‖D²_x Φ(r, y)(h_k, h_k)‖ ≤ secondVarNormConst S C_R τ / (N * √N)` for `r ∈ [0, τ]`. -/
theorem norm_iteratedFDeriv_two_graphonODE_jump_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {y : GraphonStateL2 S} (hy : IsStateDensityProfile y)
    {N : ℕ} (k : Fin N) (s s' : S) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Set.Icc 0 τ) :
    ‖iteratedFDeriv ℝ 2 (graphonODE rUni rPair G r) y
        (fun _ ↦ stateStepL2 (basisStepState k s' - basisStepState k s))‖ ≤
      secondVarNormConst S C_R τ / ((N : ℝ) * Real.sqrt (N : ℝ)) := by
  have hC : 0 ≤ C_R := ((isBoundedRates_iff C_R rUni rPair).mp hR).1
  let E := GraphonStateL2 S
  let h_k : E := stateStepL2 (basisStepState k s' - basisStepState k s)
  let ξ : ℝ → E := fun u ↦ fderiv ℝ (graphonODE rUni rPair G u) y h_k
  let w : ℝ → E := fun u ↦ iteratedFDeriv ℝ 2 (graphonODE rUni rPair G u) y (fun _ ↦ h_k)
  have hcont_all := continuousOn_graphonODE_and_derivs rUni rPair G y h_k hτ
  have hw_cont : ContinuousOn w (Set.Icc 0 τ) := hcont_all.2.2
  have hy_32 := norm_graphonODE_le_three_halves hR hNN hG hy (τ := τ)
  have hA_cont := continuous_graphonDriftDerivCLM rUni rPair G
  let rhs : ℝ → E := fun u ↦
    graphonDriftDerivCLM rUni rPair G (graphonODE rUni rPair G (Set.projIcc 0 τ hτ u) y)
        (w (Set.projIcc 0 τ hτ u)) +
      (2 : ℝ) • graphonPairBilin rPair G (ξ (Set.projIcc 0 τ hτ u)) (ξ (Set.projIcc 0 τ hτ u))
  have hrhs_cont : Continuous rhs := by
    have htraj : Continuous (fun u : ℝ ↦ graphonODE rUni rPair G (Set.projIcc 0 τ hτ u) y) :=
      hcont_all.1.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hτ)))
        fun u ↦ (Set.projIcc 0 τ hτ u).2
    have hξ_p : Continuous (fun u : ℝ ↦ ξ (Set.projIcc 0 τ hτ u)) :=
      hcont_all.2.1.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hτ)))
        fun u ↦ (Set.projIcc 0 τ hτ u).2
    have hw_p : Continuous (fun u : ℝ ↦ w (Set.projIcc 0 τ hτ u)) :=
      hw_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hτ)))
        fun u ↦ (Set.projIcc 0 τ hτ u).2
    have hB_cont := (graphonPairBilin rPair G).isBoundedBilinearMap.continuous
    exact ((hA_cont.comp htraj).clm_apply hw_p).add
      ((continuous_const : Continuous (fun _ : ℝ ↦ (2 : ℝ))).smul
        (hB_cont.comp (hξ_p.prodMk hξ_p)))
  have hw_deriv : ∀ u ∈ Set.Ioo 0 τ,
      HasDerivAt w (graphonDriftDerivCLM rUni rPair G (graphonODE rUni rPair G u y) (w u) +
        (2 : ℝ) • graphonPairBilin rPair G (ξ u) (ξ u)) u := fun u hu ↦ by
    have hprim : HasDerivAt (fun t ↦ ∫ v in (0 : ℝ)..t, rhs v)
        (graphonDriftDerivCLM rUni rPair G (graphonODE rUni rPair G u y) (w u) +
          (2 : ℝ) • graphonPairBilin rPair G (ξ u) (ξ u)) u := by
      simpa only [rhs, Set.projIcc_of_mem hτ (Set.Ioo_subset_Icc_self hu)] using
        (hrhs_cont.integral_hasStrictDerivAt 0 u).hasDerivAt
    refine hprim.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hu.1 hu.2) fun t ht ↦ ?_)
    dsimp only [w]
    rw [iteratedFDeriv_two_graphonODE_eq_integral rUni rPair G hτ hy_32 ht h_k]
    exact intervalIntegral.integral_congr fun v hv ↦ by
      rw [Set.uIcc_of_le ht.1] at hv
      simp only [rhs, ξ, w, Set.projIcc_of_mem hτ ⟨hv.1, hv.2.trans ht.2⟩]
  let A_ξ : ℝ := Real.sqrt 2 * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ)
  let B_ξ : ℝ := firstVarComplConst S C_R τ
  let K₂ : ℝ := 3 * C_R * (Fintype.card S : ℝ) ^ 2
  let E₂ : ℝ := 2 * C_R * (Fintype.card S : ℝ) ^ 3 * A_ξ * (A_ξ + B_ξ) /
    ((N : ℝ) * Real.sqrt (N : ℝ))
  have hB_nn : 0 ≤ B_ξ := firstVarComplConst_nonneg S hC hτ
  have hK₂ : 0 ≤ K₂ := by positivity
  have hE₂ : 0 ≤ E₂ := by positivity
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := w)
    (f' := fun u ↦ graphonDriftDerivCLM rUni rPair G (graphonODE rUni rPair G u y) (w u) +
      (2 : ℝ) • graphonPairBilin rPair G (ξ u) (ξ u))
    (a := 0) (b := τ) (t₀ := 0) (δ := 0) (K := K₂) (ε := E₂)
    ⟨le_rfl, hτ⟩ hw_cont hw_deriv
    (by
      have h0 := iteratedFDeriv_two_graphonODE_eq_integral rUni rPair G hτ hy_32 ⟨le_rfl, hτ⟩ h_k
      simp only [intervalIntegral.integral_same] at h0
      simp [w, h0])
    (fun u hu ↦ by
      have hu_cc : u ∈ Set.Icc 0 τ := Set.Ioo_subset_Icc_self hu
      have hlin := norm_graphonDriftDerivCLM_apply_le hR hG
        (norm_graphonODE_le_one hR hNN hG hy hu_cc.1) (w u)
      have hbil := norm_graphonPairBilin_le_localized hR hG N k (ξ u) (ξ u)
      have hξ_u := norm_fderiv_graphonODE_jump_le hR hNN hG hy k s s' hτ hu_cc
      have hq_u := norm_cellComplCLM_fderiv_graphonODE_jump_le hR hNN hG hy k s s' hτ hu_cc
      have hbil_bound : ‖(2 : ℝ) • graphonPairBilin rPair G (ξ u) (ξ u)‖ ≤ E₂ := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        calc 2 * ‖graphonPairBilin rPair G (ξ u) (ξ u)‖
            ≤ 2 * (C_R * (Fintype.card S : ℝ) ^ 3 * ‖ξ u‖ *
                (Real.sqrt ((N : ℝ)⁻¹) * ‖ξ u‖ + ‖cellComplCLM N k (ξ u)‖)) :=
              mul_le_mul_of_nonneg_left hbil zero_le_two
          _ ≤ 2 * (C_R * (Fintype.card S : ℝ) ^ 3 * (A_ξ / Real.sqrt (N : ℝ)) *
                (Real.sqrt ((N : ℝ)⁻¹) * (A_ξ / Real.sqrt (N : ℝ)) + B_ξ / (N : ℝ))) := by
              have hC3 : 0 ≤ C_R * (Fintype.card S : ℝ) ^ 3 := by positivity
              gcongr
          _ = E₂ := by
              calc 2 * (C_R * (Fintype.card S : ℝ) ^ 3 * (A_ξ / Real.sqrt (N : ℝ)) *
                      (Real.sqrt ((N : ℝ)⁻¹) * (A_ξ / Real.sqrt (N : ℝ)) + B_ξ / (N : ℝ)))
                  = 2 * (C_R * (Fintype.card S : ℝ) ^ 3) * ((A_ξ / Real.sqrt (N : ℝ)) *
                      (Real.sqrt ((N : ℝ)⁻¹) * (A_ξ / Real.sqrt (N : ℝ)) + B_ξ / (N : ℝ))) := by
                      ring
                _ = 2 * (C_R * (Fintype.card S : ℝ) ^ 3) *
                      (A_ξ * (A_ξ + B_ξ) / ((N : ℝ) * Real.sqrt (N : ℝ))) := by
                      rw [inv_sqrt_mul_div_le_self A_ξ B_ξ]
                _ = E₂ := by dsimp only [E₂]; ring
      exact (norm_add_le _ _).trans (add_le_add hlin hbil_bound))
    r hr
  refine hgr.trans ((gronwallBound_zero_le_mul_exp_at hK₂ hE₂ hr).trans_eq ?_)
  dsimp only [K₂, E₂, A_ξ, B_ξ, secondVarNormConst]
  ring

/-- Closed-form constant `C_{w,c}` bounding `N^2 * ‖cellComplCLM N k (D²_x Φ(r, y)(h_k, h_k))‖`
uniformly for `r ∈ [0, τ]`. -/
def secondVarComplConst (S : Type*) [Fintype S] (C_R τ : ℝ) : ℝ :=
  (C_R * (Fintype.card S : ℝ) ^ 3 * secondVarNormConst S C_R τ +
    2 * C_R * (Fintype.card S : ℝ) ^ 3 * firstVarComplConst S C_R τ *
      (Real.sqrt 2 * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) +
        firstVarComplConst S C_R τ)) * τ * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 3 * τ)

/-- Definitional unfolding of `secondVarComplConst`. -/
lemma secondVarComplConst_def (S : Type*) [Fintype S] (C_R τ : ℝ) :
    secondVarComplConst S C_R τ =
      (C_R * (Fintype.card S : ℝ) ^ 3 * secondVarNormConst S C_R τ +
        2 * C_R * (Fintype.card S : ℝ) ^ 3 * firstVarComplConst S C_R τ *
          (Real.sqrt 2 * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ) +
            firstVarComplConst S C_R τ)) * τ *
        Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 3 * τ) := by
  rw [secondVarComplConst]

/-- Nonnegativity of `secondVarComplConst`. -/
lemma secondVarComplConst_nonneg (S : Type*) [Fintype S] {C_R τ : ℝ} (hC : 0 ≤ C_R)
    (hτ : 0 ≤ τ) : 0 ≤ secondVarComplConst S C_R τ := by
  have h1 := firstVarComplConst_nonneg S hC hτ
  have h2 := secondVarNormConst_nonneg S hC hτ
  rw [secondVarComplConst_def]; positivity

private lemma inv_sqrt_div_nsqrt_le {N : ℕ} (c : ℝ) :
    Real.sqrt ((N : ℝ)⁻¹) * (c / ((N : ℝ) * Real.sqrt (N : ℝ))) ≤ c / (N : ℝ) ^ 2 := by
  by_cases hN0 : (N : ℝ) = 0
  · simp [hN0]
  · have hNpos : 0 < (N : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg N) (Ne.symm hN0)
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    rw [Real.sqrt_inv]
    refine le_of_eq ?_
    field_simp [hNpos.ne', hsq_pos.ne']
    rw [show (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) by exact Real.sq_sqrt hNpos.le]; ring

private lemma div_n_mul_add_div_n_le {N : ℕ} (a b : ℝ) :
    (b / (N : ℝ)) * (Real.sqrt ((N : ℝ)⁻¹) * (a / Real.sqrt (N : ℝ)) + b / (N : ℝ)) =
      b * (a + b) / (N : ℝ) ^ 2 := by
  by_cases hN0 : (N : ℝ) = 0
  · simp [hN0]
  · have hNpos : 0 < (N : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg N) (Ne.symm hN0)
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    rw [Real.sqrt_inv]
    have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    calc (b / (N : ℝ)) * ((Real.sqrt (N : ℝ))⁻¹ * (a / Real.sqrt (N : ℝ)) + b / (N : ℝ))
        = (b / (N : ℝ)) * (a / (Real.sqrt (N : ℝ) ^ 2) + b / (N : ℝ)) := by ring
      _ = (b / (N : ℝ)) * (a / (N : ℝ) + b / (N : ℝ)) := by rw [hsq]
      _ = b * (a + b) / (N : ℝ) ^ 2 := by ring

/-- Complementary-cell second variational spike-smooth bound:
`‖cellComplCLM N k (D²_x Φ(r, y)(h_k, h_k))‖ ≤ secondVarComplConst S C_R τ / N^2` for
`r ∈ [0, τ]`. -/
theorem norm_cellComplCLM_iteratedFDeriv_two_graphonODE_jump_le {S : Type*} [Fintype S]
    [DecidableEq S] {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {y : GraphonStateL2 S} (hy : IsStateDensityProfile y)
    {N : ℕ} (k : Fin N) (s s' : S) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Set.Icc 0 τ) :
    ‖cellComplCLM N k (iteratedFDeriv ℝ 2 (graphonODE rUni rPair G r) y
        (fun _ ↦ stateStepL2 (basisStepState k s' - basisStepState k s)))‖ ≤
      secondVarComplConst S C_R τ / (N : ℝ) ^ 2 := by
  have hC : 0 ≤ C_R := ((isBoundedRates_iff C_R rUni rPair).mp hR).1
  let E := GraphonStateL2 S
  let h_k : E := stateStepL2 (basisStepState k s' - basisStepState k s)
  let ξ : ℝ → E := fun u ↦ fderiv ℝ (graphonODE rUni rPair G u) y h_k
  let w : ℝ → E := fun u ↦ iteratedFDeriv ℝ 2 (graphonODE rUni rPair G u) y (fun _ ↦ h_k)
  let q₂ : ℝ → E := fun u ↦ cellComplCLM N k (w u)
  have hcont_all := continuousOn_graphonODE_and_derivs rUni rPair G y h_k hτ
  have hw_cont : ContinuousOn w (Set.Icc 0 τ) := hcont_all.2.2
  have hq₂_cont : ContinuousOn q₂ (Set.Icc 0 τ) :=
    (cellComplCLM N k).continuous.comp_continuousOn hw_cont
  have hy_32 := norm_graphonODE_le_three_halves hR hNN hG hy (τ := τ)
  have hA_cont := continuous_graphonDriftDerivCLM rUni rPair G
  have hB_cont := (graphonPairBilin rPair G).isBoundedBilinearMap.continuous
  let g_int : ℝ → E := fun u ↦
    cellComplCLM N k (graphonDriftDerivCLM rUni rPair G
        (graphonODE rUni rPair G (Set.projIcc 0 τ hτ u) y) (w (Set.projIcc 0 τ hτ u)) +
      (2 : ℝ) • graphonPairBilin rPair G (ξ (Set.projIcc 0 τ hτ u)) (ξ (Set.projIcc 0 τ hτ u)))
  have hg_cont : Continuous g_int := by
    have htraj : Continuous (fun u : ℝ ↦ graphonODE rUni rPair G (Set.projIcc 0 τ hτ u) y) :=
      hcont_all.1.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hτ)))
        fun u ↦ (Set.projIcc 0 τ hτ u).2
    have hξ_p : Continuous (fun u : ℝ ↦ ξ (Set.projIcc 0 τ hτ u)) :=
      hcont_all.2.1.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hτ)))
        fun u ↦ (Set.projIcc 0 τ hτ u).2
    have hw_p : Continuous (fun u : ℝ ↦ w (Set.projIcc 0 τ hτ u)) :=
      hw_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hτ)))
        fun u ↦ (Set.projIcc 0 τ hτ u).2
    exact (cellComplCLM N k).continuous.comp (((hA_cont.comp htraj).clm_apply hw_p).add
      ((continuous_const : Continuous (fun _ : ℝ ↦ (2 : ℝ))).smul
        (hB_cont.comp (hξ_p.prodMk hξ_p))))
  have hq₂_int : ∀ u ∈ Set.Icc 0 τ,
      q₂ u = ∫ v in (0 : ℝ)..u, cellComplCLM N k (graphonDriftDerivCLM rUni rPair G
        (graphonODE rUni rPair G v y) (w v) +
        (2 : ℝ) • graphonPairBilin rPair G (ξ v) (ξ v)) := fun u hu ↦ by
    dsimp only [q₂]
    have hweq := iteratedFDeriv_two_graphonODE_eq_integral rUni rPair G hτ hy_32 hu h_k
    have hint_w : IntervalIntegrable (fun v ↦ graphonDriftDerivCLM rUni rPair G
        (graphonODE rUni rPair G v y) (w v) +
        (2 : ℝ) • graphonPairBilin rPair G (ξ v) (ξ v)) MeasureTheory.volume 0 u := by
      have hcont_seg : ContinuousOn (fun v ↦ graphonDriftDerivCLM rUni rPair G
          (graphonODE rUni rPair G v y) (w v) +
          (2 : ℝ) • graphonPairBilin rPair G (ξ v) (ξ v)) (Set.Icc 0 u) :=
        ((hA_cont.comp_continuousOn (hcont_all.1.mono (Set.Icc_subset_Icc_right hu.2))).clm_apply
          (hw_cont.mono (Set.Icc_subset_Icc_right hu.2))).add
          ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Icc 0 u)).smul
            (hB_cont.comp_continuousOn
              ((hcont_all.2.1.mono (Set.Icc_subset_Icc_right hu.2)).prodMk
                (hcont_all.2.1.mono (Set.Icc_subset_Icc_right hu.2)))))
      rw [← Set.uIcc_of_le hu.1] at hcont_seg
      exact hcont_seg.intervalIntegrable
    change (cellComplCLM N k)
        (iteratedFDeriv ℝ 2 (graphonODE rUni rPair G u) y (fun _ ↦ h_k)) = _
    rw [hweq, ← (cellComplCLM N k).intervalIntegral_comp_comm hint_w]
  have hq₂_deriv : ∀ u ∈ Set.Ioo 0 τ,
      HasDerivAt q₂ (cellComplCLM N k (graphonDriftDerivCLM rUni rPair G
        (graphonODE rUni rPair G u y) (w u) +
        (2 : ℝ) • graphonPairBilin rPair G (ξ u) (ξ u))) u := fun u hu ↦ by
    have hprim : HasDerivAt (fun t ↦ ∫ v in (0 : ℝ)..t, g_int v) (g_int u) u :=
      (hg_cont.integral_hasStrictDerivAt 0 u).hasDerivAt
    simp only [g_int, Set.projIcc_of_mem hτ (Set.Ioo_subset_Icc_self hu)] at hprim
    refine hprim.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hu.1 hu.2) fun t ht ↦ ?_)
    rw [hq₂_int t ht]
    exact intervalIntegral.integral_congr fun v hv ↦ by
      rw [Set.uIcc_of_le ht.1] at hv
      simp only [Set.projIcc_of_mem hτ ⟨hv.1, hv.2.trans ht.2⟩]
  let A_ξ : ℝ := Real.sqrt 2 * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * τ)
  let B_ξ : ℝ := firstVarComplConst S C_R τ
  let C_w : ℝ := secondVarNormConst S C_R τ
  let K₃ : ℝ := 3 * C_R * (Fintype.card S : ℝ) ^ 3
  let E₃ : ℝ := (C_R * (Fintype.card S : ℝ) ^ 3 * C_w +
    2 * C_R * (Fintype.card S : ℝ) ^ 3 * B_ξ * (A_ξ + B_ξ)) / (N : ℝ) ^ 2
  have hB_nn : 0 ≤ B_ξ := firstVarComplConst_nonneg S hC hτ
  have hCw_nn : 0 ≤ C_w := secondVarNormConst_nonneg S hC hτ
  have hK₃ : 0 ≤ K₃ := by positivity
  have hE₃ : 0 ≤ E₃ := by positivity
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := q₂)
    (f' := fun u ↦ cellComplCLM N k (graphonDriftDerivCLM rUni rPair G
      (graphonODE rUni rPair G u y) (w u) +
      (2 : ℝ) • graphonPairBilin rPair G (ξ u) (ξ u)))
    (a := 0) (b := τ) (t₀ := 0) (δ := 0) (K := K₃) (ε := E₃)
    ⟨le_rfl, hτ⟩ hq₂_cont hq₂_deriv
    (by
      have h0 := hq₂_int 0 ⟨le_rfl, hτ⟩
      simp only [intervalIntegral.integral_same] at h0
      simp [h0])
    (fun u hu ↦ by
      have hu_cc : u ∈ Set.Icc 0 τ := Set.Ioo_subset_Icc_self hu
      rw [map_add, map_smul]
      have hlin := norm_cellComplCLM_graphonDriftDerivCLM_le hR hG N k
        (norm_graphonODE_le_one hR hNN hG hy hu_cc.1) (w u)
      have hw_u := norm_iteratedFDeriv_two_graphonODE_jump_le hR hNN hG hy k s s' hτ hu_cc
      have hlin_src : C_R * (Fintype.card S : ℝ) ^ 3 * Real.sqrt ((N : ℝ)⁻¹) * ‖w u‖ ≤
          C_R * (Fintype.card S : ℝ) ^ 3 * C_w / (N : ℝ) ^ 2 := by
        calc C_R * (Fintype.card S : ℝ) ^ 3 * Real.sqrt ((N : ℝ)⁻¹) * ‖w u‖
            ≤ C_R * (Fintype.card S : ℝ) ^ 3 * (Real.sqrt ((N : ℝ)⁻¹) *
                (C_w / ((N : ℝ) * Real.sqrt (N : ℝ)))) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hw_u (Real.sqrt_nonneg _)) (by positivity)
          _ ≤ C_R * (Fintype.card S : ℝ) ^ 3 * (C_w / (N : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (inv_sqrt_div_nsqrt_le C_w) (by positivity)
          _ = C_R * (Fintype.card S : ℝ) ^ 3 * C_w / (N : ℝ) ^ 2 := by ring
      have hbil_self := norm_cellComplCLM_graphonPairBilin_self_le hR hG N k (ξ u)
      have hξ_u := norm_fderiv_graphonODE_jump_le hR hNN hG hy k s s' hτ hu_cc
      have hq_u := norm_cellComplCLM_fderiv_graphonODE_jump_le hR hNN hG hy k s s' hτ hu_cc
      have hbil_src : ‖(2 : ℝ) • cellComplCLM N k (graphonPairBilin rPair G (ξ u) (ξ u))‖ ≤
          2 * C_R * (Fintype.card S : ℝ) ^ 3 * B_ξ * (A_ξ + B_ξ) / (N : ℝ) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        calc 2 * ‖cellComplCLM N k (graphonPairBilin rPair G (ξ u) (ξ u))‖
            ≤ 2 * (C_R * (Fintype.card S : ℝ) ^ 3 * ‖cellComplCLM N k (ξ u)‖ *
                (Real.sqrt ((N : ℝ)⁻¹) * ‖ξ u‖ + ‖cellComplCLM N k (ξ u)‖)) :=
              mul_le_mul_of_nonneg_left hbil_self zero_le_two
          _ ≤ 2 * (C_R * (Fintype.card S : ℝ) ^ 3 * (B_ξ / (N : ℝ)) *
                (Real.sqrt ((N : ℝ)⁻¹) * (A_ξ / Real.sqrt (N : ℝ)) + B_ξ / (N : ℝ))) := by
              have hC3 : 0 ≤ C_R * (Fintype.card S : ℝ) ^ 3 := by positivity
              gcongr
          _ = 2 * C_R * (Fintype.card S : ℝ) ^ 3 * B_ξ * (A_ξ + B_ξ) / (N : ℝ) ^ 2 := by
              calc 2 * (C_R * (Fintype.card S : ℝ) ^ 3 * (B_ξ / (N : ℝ)) *
                      (Real.sqrt ((N : ℝ)⁻¹) * (A_ξ / Real.sqrt (N : ℝ)) + B_ξ / (N : ℝ)))
                  = 2 * (C_R * (Fintype.card S : ℝ) ^ 3) * ((B_ξ / (N : ℝ)) *
                      (Real.sqrt ((N : ℝ)⁻¹) * (A_ξ / Real.sqrt (N : ℝ)) + B_ξ / (N : ℝ))) := by
                      ring
                _ = 2 * (C_R * (Fintype.card S : ℝ) ^ 3) * (B_ξ * (A_ξ + B_ξ) / (N : ℝ) ^ 2) := by
                      rw [div_n_mul_add_div_n_le A_ξ B_ξ]
                _ = 2 * C_R * (Fintype.card S : ℝ) ^ 3 * B_ξ * (A_ξ + B_ξ) / (N : ℝ) ^ 2 := by
                      ring
      calc ‖cellComplCLM N k (graphonDriftDerivCLM rUni rPair G
              (graphonODE rUni rPair G u y) (w u)) +
              (2 : ℝ) • cellComplCLM N k (graphonPairBilin rPair G (ξ u) (ξ u))‖
          ≤ ‖cellComplCLM N k (graphonDriftDerivCLM rUni rPair G
              (graphonODE rUni rPair G u y) (w u))‖ +
            ‖(2 : ℝ) • cellComplCLM N k (graphonPairBilin rPair G (ξ u) (ξ u))‖ :=
            norm_add_le _ _
        _ ≤ (K₃ * ‖q₂ u‖ + C_R * (Fintype.card S : ℝ) ^ 3 * Real.sqrt ((N : ℝ)⁻¹) * ‖w u‖) +
            2 * C_R * (Fintype.card S : ℝ) ^ 3 * B_ξ * (A_ξ + B_ξ) / (N : ℝ) ^ 2 :=
            add_le_add hlin hbil_src
        _ ≤ K₃ * ‖q₂ u‖ + E₃ := by
            dsimp only [E₃]; rw [add_div]; linarith)
    r hr
  refine hgr.trans ((gronwallBound_zero_le_mul_exp_at hK₃ hE₃ hr).trans_eq ?_)
  dsimp only [K₃, E₃, A_ξ, B_ξ, C_w, secondVarComplConst]
  ring

/-! ### 4. Single-Jump Taylor Remainder Bounds and Lemma 6 -/

/-- `L²` bound `‖taylorFirstOrderRemainder (graphonODE ... τ) (configStepL2 σ) h_k‖ ≤
(secondVarNormConst S C_R τ / 2) / (N * √N)` for single-particle jumps. -/
theorem norm_taylorFirstOrderRemainder_graphonODE_jump_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {N : ℕ} (hN : 0 < N) (σ : Fin N → S) (k : Fin N) (s' : S) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖taylorFirstOrderRemainder (graphonODE rUni rPair G τ) (configStepL2 σ)
        (stateStepL2 (basisStepState k s' - basisStepState k (σ k)))‖ ≤
      (secondVarNormConst S C_R τ / 2) / ((N : ℝ) * Real.sqrt (N : ℝ)) := by
  let h_k := stateStepL2 (basisStepState k s' - basisStepState k (σ k))
  have hC2 : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (graphonODE rUni rPair G τ) (configStepL2 σ + θ • h_k) := fun _ _ ↦
    ((contDiff_graphonODE rUni rPair G τ).of_le (by simp)).contDiffAt
  have hM : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 (graphonODE rUni rPair G τ) (configStepL2 σ + θ • h_k) (fun _ ↦ h_k)‖ ≤
        secondVarNormConst S C_R τ / ((N : ℝ) * Real.sqrt (N : ℝ)) := fun θ hθ ↦
    norm_iteratedFDeriv_two_graphonODE_jump_le hR hNN hG
      (isStateDensityProfile_configStepL2_jump_segment hN σ k s' hθ) k (σ k) s' hτ
      ⟨hτ, le_rfl⟩
  exact (norm_taylorFirstOrderRemainder_le_of_iteratedFDeriv_two_le hC2 hM).trans_eq
    (div_right_comm _ _ _)

/-- Complementary-cell `O(N⁻²)` bound on the single-jump Taylor remainder:
`‖cellComplCLM N k (taylorFirstOrderRemainder (graphonODE ... τ) (configStepL2 σ) h_k)‖ ≤
(secondVarComplConst S C_R τ / 2) / N^2`. -/
theorem norm_cellComplCLM_taylorFirstOrderRemainder_graphonODE_jump_le {S : Type*} [Fintype S]
    [DecidableEq S] {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {N : ℕ} (hN : 0 < N) (σ : Fin N → S) (k : Fin N) (s' : S) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖cellComplCLM N k (taylorFirstOrderRemainder (graphonODE rUni rPair G τ) (configStepL2 σ)
        (stateStepL2 (basisStepState k s' - basisStepState k (σ k))))‖ ≤
      (secondVarComplConst S C_R τ / 2) / (N : ℝ) ^ 2 := by
  let h_k := stateStepL2 (basisStepState k s' - basisStepState k (σ k))
  have hC2 : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (graphonODE rUni rPair G τ) (configStepL2 σ + θ • h_k) := fun _ _ ↦
    ((contDiff_graphonODE rUni rPair G τ).of_le (by simp)).contDiffAt
  have hC1 : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (graphonODE rUni rPair G τ) (configStepL2 σ + θ • h_k) := fun θ hθ ↦
    (hC2 θ hθ).of_le one_le_two
  rw [map_taylorFirstOrderRemainder (cellComplCLM N k) hC1,
    taylorFirstOrderRemainder_eq_integral_iteratedFDeriv_two fun θ hθ ↦
      (cellComplCLM N k).contDiff.contDiffAt.comp _ (hC2 θ hθ)]
  have hint_const : IntervalIntegrable
      (fun θ : ℝ ↦ (1 - θ) * (secondVarComplConst S C_R τ / (N : ℝ) ^ 2))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      (1 - θ) * (secondVarComplConst S C_R τ / (N : ℝ) ^ 2)).intervalIntegrable 0 1
  have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - θ) • iteratedFDeriv ℝ 2 ((cellComplCLM N k) ∘ graphonODE rUni rPair G τ)
        (configStepL2 σ + θ • h_k) (fun _ ↦ h_k)‖ ≤
      (1 - θ) * (secondVarComplConst S C_R τ / (N : ℝ) ^ 2) := fun θ hθ ↦ by
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
    have hθ_cc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
    have hcomp := (cellComplCLM N k).iteratedFDeriv_comp_left (hC2 θ hθ_cc) le_rfl
    have heval : iteratedFDeriv ℝ 2 ((cellComplCLM N k) ∘ graphonODE rUni rPair G τ)
        (configStepL2 σ + θ • h_k) (fun _ ↦ h_k) =
        cellComplCLM N k (iteratedFDeriv ℝ 2 (graphonODE rUni rPair G τ)
          (configStepL2 σ + θ • h_k) (fun _ ↦ h_k)) :=
      congrArg (fun M ↦ M (fun _ ↦ h_k)) hcomp
    rw [heval, norm_smul, Real.norm_of_nonneg h1θ]
    exact mul_le_mul_of_nonneg_left
      (norm_cellComplCLM_iteratedFDeriv_two_graphonODE_jump_le hR hNN hG
        (isStateDensityProfile_configStepL2_jump_segment hN σ k s' hθ_cc) k (σ k) s' hτ
        ⟨hτ, le_rfl⟩)
      h1θ
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hle) hint_const
  refine hnorm.trans_eq ?_
  have hint1 : ∫ θ in (0 : ℝ)..1, (1 - θ) = 1 / 2 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ 2 / 2) (1 - θ) θ := fun θ _ ↦ by
      have hs : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ := by
        simpa using (hasDerivAt_id θ).const_sub 1
      convert ((hs.fun_pow 2).neg).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun θ : ℝ ↦ 1 - θ).intervalIntegrable 0 1)]
    norm_num
  rw [intervalIntegral.integral_mul_const, hint1]
  ring

/-- Uniform upper bound `2 * C_R` on the discrete jump intensity at any configuration `σ` when
rates are bounded by `C_R` on `(0, 1]` and `∀ k l, |GN k l| ≤ 1`. -/
theorem abs_discreteJumpIntensity_config_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {N : ℕ} {GN : Matrix (Fin N) (Fin N) ℝ}
    (hGN : ∀ k l, |GN k l| ≤ 1) (σ : Fin N → S) (k : Fin N) (s s' : S) :
    |discreteJumpIntensity (sampleUniRates rUni N) (samplePairRates rPair N) GN
        (configIndicator σ) k s s'| ≤ 2 * C_R := by
  rcases (isBoundedRates_iff C_R rUni rPair).mp hR with ⟨hC, _, _, hbUni, hbPair⟩
  rw [discreteJumpIntensity_def]
  have h1 : |sampleUniRates rUni N k s s'| ≤ C_R := by
    rw [sampleUniRates_apply]
    exact hbUni s s' (gridPoint N k) (gridPoint_mem_Ioc k)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  have hN_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have h2 : |∑ l : Fin N, ∑ sl : S, samplePairRates rPair N k l s s' sl * (GN k l / (N : ℝ)) *
      configIndicator σ l sl| ≤ C_R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrow : ∀ l : Fin N,
        |∑ sl : S, samplePairRates rPair N k l s s' sl * (GN k l / (N : ℝ)) *
          configIndicator σ l sl| ≤ C_R / (N : ℝ) := fun l ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ sl : S,
          |samplePairRates rPair N k l s s' sl * (GN k l / (N : ℝ)) *
            configIndicator σ l sl| ≤ (C_R / (N : ℝ)) * configIndicator σ l sl := fun sl ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (configIndicator_nonneg σ l sl)]
        refine mul_le_mul_of_nonneg_right ?_ (configIndicator_nonneg σ l sl)
        have hp : |samplePairRates rPair N k l s s' sl| ≤ C_R := by
          rw [samplePairRates_apply]
          exact hbPair s s' sl (gridPoint N k) (gridPoint_mem_Ioc k)
            (gridPoint N l) (gridPoint_mem_Ioc l)
        have hGdiv : |GN k l / (N : ℝ)| ≤ (N : ℝ)⁻¹ := by
          rw [abs_div, abs_of_nonneg hN_nonneg, div_eq_mul_inv]
          calc |GN k l| * (N : ℝ)⁻¹ ≤ 1 * (N : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right (hGN k l) (inv_nonneg.mpr hN_nonneg)
            _ = (N : ℝ)⁻¹ := one_mul _
        calc |samplePairRates rPair N k l s s' sl| * |GN k l / (N : ℝ)|
            ≤ C_R * (N : ℝ)⁻¹ := mul_le_mul hp hGdiv (abs_nonneg _) hC
          _ = C_R / (N : ℝ) := (div_eq_mul_inv C_R (N : ℝ)).symm
      calc ∑ sl : S, |samplePairRates rPair N k l s s' sl * (GN k l / (N : ℝ)) *
              configIndicator σ l sl|
          ≤ ∑ sl : S, (C_R / (N : ℝ)) * configIndicator σ l sl :=
            Finset.sum_le_sum fun sl _ ↦ hterm sl
        _ = C_R / (N : ℝ) := by rw [← Finset.mul_sum, sum_configIndicator_eq_one, mul_one]
    calc ∑ l : Fin N, |∑ sl : S, samplePairRates rPair N k l s s' sl * (GN k l / (N : ℝ)) *
            configIndicator σ l sl|
        ≤ ∑ _l : Fin N, (C_R / (N : ℝ)) := Finset.sum_le_sum fun l _ ↦ hrow l
      _ = C_R := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hN0]
  exact (abs_add_le _ _).trans (by linarith)

/-- Closed-form `O(1 / N)` constant for the summed first-order remainder bound, depending only
on `|S|`, `C_R`, and `τ` (and completely independent of `N`, `σ`, and `G^N`). -/
def remainderBoundConst (S : Type*) [Fintype S] (C_R τ : ℝ) : ℝ :=
  (Fintype.card S : ℝ) * C_R *
    (secondVarNormConst S C_R τ + secondVarComplConst S C_R τ)

/-- Definitional unfolding of `remainderBoundConst`. -/
lemma remainderBoundConst_def (S : Type*) [Fintype S] (C_R τ : ℝ) :
    remainderBoundConst S C_R τ =
      (Fintype.card S : ℝ) * C_R *
        (secondVarNormConst S C_R τ + secondVarComplConst S C_R τ) := by rfl

/-- Nonnegativity of `remainderBoundConst`. -/
lemma remainderBoundConst_nonneg (S : Type*) [Fintype S] {C_R τ : ℝ} (hC : 0 ≤ C_R)
    (hτ : 0 ≤ τ) : 0 ≤ remainderBoundConst S C_R τ := by
  have h1 := secondVarNormConst_nonneg S hC hτ
  have h2 := secondVarComplConst_nonneg S hC hτ
  rw [remainderBoundConst_def]; positivity

/-- **Summed first-order Taylor remainder bound**: for every particle configuration `σ : Fin N → S`
(`0 < N`), bounded nonnegative rates `rUni`, `rPair`, weight graphon `G`, entrywise-bounded
interaction matrix `|GN k l| ≤ 1`, and `τ ≥ 0`, the summed first-order Taylor remainder of
`graphonODE rUni rPair G τ` at `configIndicator σ` satisfies
`‖summedTaylorRemainder ... (graphonODE rUni rPair G τ) (configIndicator σ)‖ ≤
  remainderBoundConst S C_R τ / N`. -/
theorem norm_summedTaylorRemainder_graphonODE_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {N : ℕ} (hN : 0 < N) {GN : Matrix (Fin N) (Fin N) ℝ} (hGN : ∀ k l, |GN k l| ≤ 1)
    (σ : Fin N → S) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖summedTaylorRemainder (sampleUniRates rUni N) (samplePairRates rPair N) GN
        (graphonODE rUni rPair G τ) (configIndicator σ)‖ ≤
      remainderBoundConst S C_R τ / (N : ℝ) := by
  have hC : 0 ≤ C_R := ((isBoundedRates_iff C_R rUni rPair).mp hR).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let V : Fin N → GraphonStateL2 S := fun k ↦
    ∑ s' ∈ Finset.univ.erase (σ k),
      discreteJumpIntensity (sampleUniRates rUni N) (samplePairRates rPair N) GN
          (configIndicator σ) k (σ k) s' •
        taylorFirstOrderRemainder (graphonODE rUni rPair G τ) (configStepL2 σ)
          (stateStepL2 (basisStepState k s' - basisStepState k (σ k)))
  have hsplit : summedTaylorRemainder (sampleUniRates rUni N) (samplePairRates rPair N) GN
      (graphonODE rUni rPair G τ) (configIndicator σ) =
      ∑ k : Fin N, cellProjCLM N k (V k) + ∑ k : Fin N, cellComplCLM N k (V k) := by
    rw [summedTaylorRemainder_configIndicator, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (cellProjCLM_add_cellComplCLM N k (V k)).symm
  have hcard_er : ∀ k : Fin N, ((Finset.univ.erase (σ k)).card : ℝ) ≤ (Fintype.card S : ℝ) :=
    fun k ↦ by exact_mod_cast Finset.card_le_univ _
  let C_w : ℝ := secondVarNormConst S C_R τ
  let C_wc : ℝ := secondVarComplConst S C_R τ
  have hCw_nn : 0 ≤ C_w := secondVarNormConst_nonneg S hC hτ
  have hCwc_nn : 0 ≤ C_wc := secondVarComplConst_nonneg S hC hτ
  have hV_norm : ∀ k : Fin N,
      ‖V k‖ ≤ (Fintype.card S : ℝ) * C_R * C_w / ((N : ℝ) * Real.sqrt (N : ℝ)) := fun k ↦ by
    dsimp only [V]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s' ∈ Finset.univ.erase (σ k),
            ‖discreteJumpIntensity (sampleUniRates rUni N) (samplePairRates rPair N) GN
                (configIndicator σ) k (σ k) s' •
              taylorFirstOrderRemainder (graphonODE rUni rPair G τ) (configStepL2 σ)
                (stateStepL2 (basisStepState k s' - basisStepState k (σ k)))‖
        ≤ ∑ _s' ∈ Finset.univ.erase (σ k),
            ((2 * C_R) * ((C_w / 2) / ((N : ℝ) * Real.sqrt (N : ℝ)))) := by
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (abs_discreteJumpIntensity_config_le hR hGN σ k (σ k) s')
            (norm_taylorFirstOrderRemainder_graphonODE_jump_le hR hNN hG hN σ k s' hτ)
            (norm_nonneg _) (by positivity)
      _ = ((Finset.univ.erase (σ k)).card : ℝ) *
            (C_R * C_w / ((N : ℝ) * Real.sqrt (N : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (Fintype.card S : ℝ) * C_R * C_w / ((N : ℝ) * Real.sqrt (N : ℝ)) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_right (hcard_er k) (by positivity)).trans_eq (by ring))
            (by positivity)
  have hV_compl : ∀ k : Fin N,
      ‖cellComplCLM N k (V k)‖ ≤ (Fintype.card S : ℝ) * C_R * C_wc / (N : ℝ) ^ 2 := fun k ↦ by
    dsimp only [V]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s' ∈ Finset.univ.erase (σ k),
            ‖cellComplCLM N k (discreteJumpIntensity (sampleUniRates rUni N)
                (samplePairRates rPair N) GN (configIndicator σ) k (σ k) s' •
              taylorFirstOrderRemainder (graphonODE rUni rPair G τ) (configStepL2 σ)
                (stateStepL2 (basisStepState k s' - basisStepState k (σ k))))‖
        ≤ ∑ _s' ∈ Finset.univ.erase (σ k), ((2 * C_R) * ((C_wc / 2) / (N : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          rw [map_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (abs_discreteJumpIntensity_config_le hR hGN σ k (σ k) s')
            (norm_cellComplCLM_taylorFirstOrderRemainder_graphonODE_jump_le
              hR hNN hG hN σ k s' hτ)
            (norm_nonneg _) (by positivity)
      _ = ((Finset.univ.erase (σ k)).card : ℝ) * (C_R * C_wc / (N : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (Fintype.card S : ℝ) * C_R * C_wc / (N : ℝ) ^ 2 := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_right (hcard_er k) (by positivity)).trans_eq (by ring))
            (by positivity)
  have hproj : ‖∑ k : Fin N, cellProjCLM N k (V k)‖ ≤
      (Fintype.card S : ℝ) * C_R * C_w / (N : ℝ) := by
    refine (norm_sum_cellProjCLM_le N V (by positivity) hV_norm).trans_eq ?_
    field_simp [hN_pos.ne', hsq_pos.ne']
  have hcompl : ‖∑ k : Fin N, cellComplCLM N k (V k)‖ ≤
      (Fintype.card S : ℝ) * C_R * C_wc / (N : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin N, ‖cellComplCLM N k (V k)‖
        ≤ ∑ _k : Fin N, ((Fintype.card S : ℝ) * C_R * C_wc / (N : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hV_compl k
      _ = (N : ℝ) * ((Fintype.card S : ℝ) * C_R * C_wc / (N : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Fintype.card S : ℝ) * C_R * C_wc / (N : ℝ) := by
          field_simp [hN_pos.ne']
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hproj hcompl).trans_eq ?_)
  rw [remainderBoundConst_def]
  ring

/-- State-summed `L¹((0, 1])` integral corollary of the summed Taylor remainder bound:
`∑ s : S, ∫ v, |summedTaylorRemainder ... (graphonODE ... τ) (configIndicator σ) s v| ≤
  √|S| * remainderBoundConst S C_R τ / N`. -/
theorem sum_integral_abs_summedTaylorRemainder_graphonODE_le {S : Type*} [Fintype S]
    [DecidableEq S] {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {N : ℕ} (hN : 0 < N) {GN : Matrix (Fin N) (Fin N) ℝ} (hGN : ∀ k l, |GN k l| ≤ 1)
    (σ : Fin N → S) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ s : S, ∫ v, |(summedTaylorRemainder (sampleUniRates rUni N) (samplePairRates rPair N) GN
        (graphonODE rUni rPair G τ) (configIndicator σ) s v : ℝ)| ∂unitIocMeasure ≤
      Real.sqrt (Fintype.card S : ℝ) * remainderBoundConst S C_R τ / (N : ℝ) := by
  let R := summedTaylorRemainder (sampleUniRates rUni N) (samplePairRates rPair N) GN
    (graphonODE rUni rPair G τ) (configIndicator σ)
  have h1 : ∑ s : S, ∫ v, |R s v| ∂unitIocMeasure ≤ ∑ s : S, ‖R s‖ :=
    Finset.sum_le_sum fun s _ ↦ integral_abs_le_norm_unitIocL2 (R s)
  have hsq : (∑ s : S, ‖R s‖) ^ 2 ≤ (Real.sqrt (Fintype.card S : ℝ) * ‖R‖) ^ 2 := by
    calc (∑ s : S, ‖R s‖) ^ 2 = (∑ s : S, ‖R s‖ * 1) ^ 2 := by simp_rw [mul_one]
      _ ≤ (∑ s : S, ‖R s‖ ^ 2) * (∑ _s : S, (1 : ℝ) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s ↦ ‖R s‖) (fun _ ↦ 1)
      _ = (Real.sqrt (Fintype.card S : ℝ) * ‖R‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2]; simp [mul_comm]
  have h2 : ∑ s : S, ‖R s‖ ≤ Real.sqrt (Fintype.card S : ℝ) * ‖R‖ :=
    le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  calc ∑ s : S, ∫ v, |R s v| ∂unitIocMeasure
      ≤ Real.sqrt (Fintype.card S : ℝ) * ‖R‖ := h1.trans h2
    _ ≤ Real.sqrt (Fintype.card S : ℝ) * (remainderBoundConst S C_R τ / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (norm_summedTaylorRemainder_graphonODE_le hR hNN hG hN hGN σ hτ)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (Fintype.card S : ℝ) * remainderBoundConst S C_R τ / (N : ℝ) := by ring

end Papers.arxiv_2405_08623
