module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09941.KoopmanAdvection
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Dynamics.Flow.Variational

/-!
# Local Error Analysis of Lie and Strang Exponential Splitting (`arXiv:2406.09941`)

Establishes first- and second-order time-derivative matching and local truncation error bounds for
autonomous Lie and Strang operator splitting on Lipschitz smooth vector fields via
`TauCeti.flowOfLipschitz`, proving the exact Lie commutator defect `[D₁, D₂] g` and local
$O(h^2)$ (Lie) and $O(|h|^3)$ (Strang) accuracy bounds.

## Main declarations

- `lieSplitting_deriv_at_zero`, `lieSplitting_second_deriv_defect_at_zero`,
  `lieSplitting_local_error_le`, `lieSplitting_commutator_error_le`.
- `strangSplitting_deriv_at_zero`, `strangSplitting_second_deriv_at_zero`,
  `strangSplitting_local_error_le`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 3.1
  (`\label{num:equ:LieSplittingExponentialIntegrator}`, `\label{num:equ:TwoStepExpIntegrator}`,
  lines 532–558).

-/

@[expose] public section

noncomputable section
open scoped ContDiff NNReal RealInnerProductSpace

namespace Papers.arxiv_2406_09941

section SplittingLocalError

open scoped NNReal

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private lemma contDiff_flowOfLipschitz_top {v : Y → Y} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p : ℝ × Y ↦ TauCeti.flowOfLipschitz v hv p.1 p.2) := by
  rw [contDiff_infty]; intro n
  exact ((TauCeti.contDiff_flowOfLipschitz n v hv
    (by exact_mod_cast hvs.of_le (by simp))).of_le (by simp))

private lemma contDiff_flowOfLipschitz_orbit {v : Y → Y} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ ∞ v) (y₀ : Y) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ TauCeti.flowOfLipschitz v hv s y₀) :=
  (contDiff_flowOfLipschitz_top hv hvs).comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_flowOfLipschitz_comp_curve {v : Y → Y} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ ∞ v) {α β : ℝ → ℝ} {γ : ℝ → Y}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ TauCeti.flowOfLipschitz v hv (α s) (γ (β s))) :=
  (contDiff_flowOfLipschitz_top hv hvs).comp (hα.prodMk (hγ.comp hβ))

private lemma hasDerivAt_flowOfLipschitz_comp {A : Y → Y} {K : ℝ≥0}
    (hA : LipschitzWith K A) (hAs : ContDiff ℝ ∞ A)
    {α : ℝ → ℝ} {α' t : ℝ} (hα : HasDerivAt α α' t) {γ : ℝ → Y} {γ' : Y} (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ TauCeti.flowOfLipschitz A hA (α s) (γ s))
      (α' • A (TauCeti.flowOfLipschitz A hA (α t) (γ t)) +
        fderiv ℝ (TauCeti.flowOfLipschitz A hA (α t)) (γ t) γ') t := by
  let G : ℝ × Y → Y := fun p ↦ TauCeti.flowOfLipschitz A hA p.1 p.2
  have hG_cd : ContDiff ℝ ∞ G := contDiff_flowOfLipschitz_top hA hAs
  have hG_diff : DifferentiableAt ℝ G (α t, γ t) :=
    (hG_cd.differentiable (by simp)) (α t, γ t)
  have hcomp := hG_diff.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk hα hγ)
  have hG1 : fderiv ℝ G (α t, γ t) (α', 0) = α' • A (G (α t, γ t)) := by
    have hraw := TauCeti.hasDerivAt_flowOfLipschitz hA (γ t) (α t)
    have hsm : HasDerivAt (fun s ↦ TauCeti.flowOfLipschitz A hA (α t + α' * s) (γ t))
        (α' • A (G (α t, γ t))) 0 := by
      have hsc : HasDerivAt (fun s : ℝ ↦ α t + α' * s) α' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul α').const_add (α t)
      simpa only [Function.comp_def, mul_zero, add_zero] using hraw.scomp_of_eq 0 hsc (by simp)
    have hchain : HasDerivAt (fun s ↦ G (α t + α' * s, γ t)) (fderiv ℝ G (α t, γ t) (α', 0)) 0 :=
      hG_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (HasDerivAt.prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul α').const_add (α t))
        (hasDerivAt_const (0 : ℝ) (γ t))) (by simp)
    exact hchain.unique hsm
  have hG2 : fderiv ℝ G (α t, γ t) (0, γ') =
      fderiv ℝ (TauCeti.flowOfLipschitz A hA (α t)) (γ t) γ' := by
    have h2_cd : ContDiff ℝ ∞ (fun z ↦ TauCeti.flowOfLipschitz A hA (α t) z) :=
      (contDiff_flowOfLipschitz_top hA hAs).comp (contDiff_const.prodMk contDiff_id)
    have h2 := (((h2_cd.differentiable (by simp)) (γ t)).hasFDerivAt).comp_hasDerivAt t hγ
    have hchain : HasDerivAt (fun s ↦ G (α t, γ s)) (fderiv ℝ G (α t, γ t) (0, γ')) t :=
      hG_diff.hasFDerivAt.comp_hasDerivAt_of_eq t
        (HasDerivAt.prodMk (hasDerivAt_const t (α t)) hγ) rfl
    exact hchain.unique h2
  have hsum : (α', γ') = (α', (0 : Y)) + ((0 : ℝ), γ') := by ext <;> simp
  rw [hsum, map_add, hG1, hG2] at hcomp; exact hcomp

private lemma hasDerivAt_flowPullback_eval {v : Y → Y} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ ∞ v) {γ : ℝ → Y} {γ' : ℝ → Y}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) {g : Y → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    HasDerivAt (fun s ↦ g (TauCeti.flowOfLipschitz v hv s (γ s)))
      (advectionOp v g (TauCeti.flowOfLipschitz v hv t (γ t)) +
        fderiv ℝ g (TauCeti.flowOfLipschitz v hv t (γ t))
          (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) (γ t) (γ' t))) t := by
  have hflow := hasDerivAt_flowOfLipschitz_comp hv hvs (hasDerivAt_id t) (hγ t)
  simp only [id_eq, one_smul] at hflow
  have hg_diff := (hg.differentiable (by simp)) (TauCeti.flowOfLipschitz v hv t (γ t))
  simpa only [Function.comp_def, map_add, advectionOp_apply] using
    hg_diff.hasFDerivAt.comp_hasDerivAt t hflow

private lemma hasDerivAt_liePullback_split {A₁ A₂ : Y → Y} {K₁ K₂ : ℝ≥0}
    (hA₁ : LipschitzWith K₁ A₁) (hA₂ : LipschitzWith K₂ A₂) (hA₂s : ContDiff ℝ ∞ A₂)
    {g : Y → ℝ} (hg : ContDiff ℝ ∞ g) (y₀ : Y) (h : ℝ) :
    HasDerivAt
      (fun s ↦ flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z) s
        (flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) s g) y₀)
      (advectionOp A₂ g
          (TauCeti.flowOfLipschitz A₂ hA₂ h (TauCeti.flowOfLipschitz A₁ hA₁ h y₀)) +
        fderiv ℝ g (TauCeti.flowOfLipschitz A₂ hA₂ h (TauCeti.flowOfLipschitz A₁ hA₁ h y₀))
          (fderiv ℝ (TauCeti.flowOfLipschitz A₂ hA₂ h) (TauCeti.flowOfLipschitz A₁ hA₁ h y₀)
            (A₁ (TauCeti.flowOfLipschitz A₁ hA₁ h y₀)))) h := by
  change HasDerivAt
    (fun s ↦ g (TauCeti.flowOfLipschitz A₂ hA₂ s (TauCeti.flowOfLipschitz A₁ hA₁ s y₀))) _ h
  exact hasDerivAt_flowPullback_eval hA₂ hA₂s
    (fun s ↦ TauCeti.hasDerivAt_flowOfLipschitz hA₁ y₀ s) hg h

/-- First-order time derivatives at `h = 0` of the Lie splitting pullback and exact flow
pullback agree and equal `advectionOp (A₁ + A₂) g y₀`. -/
theorem lieSplitting_deriv_at_zero {A₁ A₂ : Y → Y} {K₁ K₂ K₁₂ : ℝ≥0}
    (hA₁ : LipschitzWith K₁ A₁) (hA₂ : LipschitzWith K₂ A₂) (hA₂s : ContDiff ℝ ∞ A₂)
    (hA₁₂ : LipschitzWith K₁₂ (A₁ + A₂))
    {g : Y → ℝ} (hg : ContDiff ℝ ∞ g) (y₀ : Y) :
    deriv (fun h ↦ flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z) h
        (flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h g) y₀) 0 =
      advectionOp (A₁ + A₂) g y₀ ∧
    deriv (fun h ↦ flowPullback (fun t z ↦ TauCeti.flowOfLipschitz (A₁ + A₂) hA₁₂ t z) h g y₀) 0 =
      advectionOp (A₁ + A₂) g y₀ := by
  constructor
  · have hd := hasDerivAt_liePullback_split hA₁ hA₂ hA₂s hg y₀ 0
    rw [Flow.map_zero_apply, Flow.map_zero_apply, Flow.map_zero, fderiv_id,
      ContinuousLinearMap.id_apply, ← advectionOp_apply A₁ g y₀,
      add_comm (advectionOp A₂ g y₀), ← advectionOp_add_left A₁ A₂ g y₀] at hd
    exact hd.deriv
  · have hd := hasDerivAt_comp_integralCurve
      (φ := fun t z ↦ TauCeti.flowOfLipschitz (A₁ + A₂) hA₁₂ t z)
      (TauCeti.hasDerivAt_flowOfLipschitz hA₁₂ y₀ 0) ((hg.differentiable (by simp)) _)
    rw [Flow.map_zero_apply] at hd; exact hd.deriv

private lemma hasDerivAt_fderiv_flowOfLipschitz_comp {B : Y → Y} {KB : ℝ≥0}
    (hB : LipschitzWith KB B) (hBs : ContDiff ℝ ∞ B) (y₀ : Y)
    {α : ℝ → ℝ} {α' : ℝ} (hα : HasDerivAt α α' 0) (hα0 : α 0 = 0)
    {β : ℝ → Y} {β' : Y} (hβ : HasDerivAt β β' 0) (hβ0 : β 0 = y₀)
    {w : ℝ → Y} {w' : Y} (hw : HasDerivAt w w' 0) :
    HasDerivAt (fun s ↦ fderiv ℝ (TauCeti.flowOfLipschitz B hB (α s)) (β s) (w s))
      (α' • fderiv ℝ B y₀ (w 0) + w') 0 := by
  let Φ : ℝ × Y → Y →L[ℝ] Y := fun p ↦ fderiv ℝ (TauCeti.flowOfLipschitz B hB p.1) p.2
  have hG_cd := contDiff_flowOfLipschitz_top hB hBs
  have hΦ_eq : Φ = fun p ↦
      (fderiv ℝ (fun q : ℝ × Y ↦ TauCeti.flowOfLipschitz B hB q.1 q.2) p).comp
        (ContinuousLinearMap.inr ℝ ℝ Y) := by
    ext p u
    have hcomp := (hG_cd.differentiable (by simp) p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    change fderiv ℝ (TauCeti.flowOfLipschitz B hB p.1) p.2 u = _
    rw [show fderiv ℝ (TauCeti.flowOfLipschitz B hB p.1) p.2 = _ from hcomp.fderiv]
  have hΦ_cd : ContDiff ℝ ∞ Φ := by
    rw [hΦ_eq]; exact (hG_cd.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  have hΦ_0 : Φ (0, y₀) = ContinuousLinearMap.id ℝ Y := by
    change fderiv ℝ (TauCeti.flowOfLipschitz B hB 0) y₀ = ContinuousLinearMap.id ℝ Y
    rw [Flow.map_zero, fderiv_id]
  have hΦ_d1 : fderiv ℝ Φ (0, y₀) (1, 0) = fderiv ℝ B y₀ := by
    have h1 := ((hΦ_cd.differentiable (by simp)) (0, y₀)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) y₀)) rfl
    have h2 : HasDerivAt (fun s : ℝ ↦ Φ (s, y₀))
        ((fderiv ℝ B y₀).comp (ContinuousLinearMap.id ℝ Y)) 0 := by
      simpa [Φ, Flow.map_zero_apply, Flow.map_zero, fderiv_id] using
        TauCeti.hasDerivAt_fderiv_flowOfLipschitz hB (hBs.of_le (by simp)) y₀ 0
    simpa using h1.unique h2
  have hΦ_d2 : fderiv ℝ Φ (0, y₀) (0, β') = 0 := by
    have hconst : (fun z : Y ↦ Φ (0, z)) = fun _ ↦ ContinuousLinearMap.id ℝ Y := by
      ext z u; change fderiv ℝ (TauCeti.flowOfLipschitz B hB 0) z u = u
      rw [Flow.map_zero, fderiv_id]; rfl
    have h1 : HasDerivAt (fun s : ℝ ↦ Φ (0, y₀ + s • β')) (fderiv ℝ Φ (0, y₀) (0, β')) 0 :=
      ((hΦ_cd.differentiable (by simp)) (0, y₀)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const β').const_add y₀)) (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ Φ (0, y₀ + s • β')) 0 0 := by
      change HasDerivAt (fun s : ℝ ↦ (fun z ↦ Φ (0, z)) (y₀ + s • β')) 0 0
      rw [hconst]; exact hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ Y)
    exact h1.unique h2
  have hΦ_d : fderiv ℝ Φ (0, y₀) (α', β') = α' • fderiv ℝ B y₀ := by
    rw [show (α', β') = α' • (1, (0 : Y)) + ((0 : ℝ), β') by ext <;> simp,
      map_add, map_smul, hΦ_d1, hΦ_d2, add_zero]
  have hΦ_s : HasDerivAt (fun s ↦ Φ (α s, β s)) (α' • fderiv ℝ B y₀) 0 := by
    have hd := ((hΦ_cd.differentiable (by simp)) (0, y₀)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (HasDerivAt.prodMk hα hβ) (by simp [hα0, hβ0])
    rwa [hΦ_d] at hd
  simpa [Φ, hα0, hβ0, hΦ_0] using hΦ_s.clm_apply hw

/-- Exact second-order commutator defect of Lie splitting at `h = 0`:
`d²/dh²|_{h=0} [exp(h D₁) exp(h D₂) g(y₀) - exp(h (D₁ + D₂)) g(y₀)] =`
`D₁(D₂ g)(y₀) - D₂(D₁ g)(y₀)`. -/
theorem lieSplitting_second_deriv_defect_at_zero {A₁ A₂ : Y → Y} {K₁ K₂ K₁₂ : ℝ≥0}
    (hA₁ : LipschitzWith K₁ A₁) (hA₁s : ContDiff ℝ ∞ A₁)
    (hA₂ : LipschitzWith K₂ A₂) (hA₂s : ContDiff ℝ ∞ A₂)
    (hA₁₂ : LipschitzWith K₁₂ (A₁ + A₂))
    {g : Y → ℝ} (hg : ContDiff ℝ ∞ g) (y₀ : Y) :
    iteratedDeriv 2 (fun h ↦ flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z) h
        (flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h g) y₀) 0 -
      iteratedDeriv 2 (fun h ↦
        flowPullback (fun t z ↦ TauCeti.flowOfLipschitz (A₁ + A₂) hA₁₂ t z) h g y₀) 0 =
        advectionOp A₁ (advectionOp A₂ g) y₀ - advectionOp A₂ (advectionOp A₁ g) y₀ := by
  let ψ : ℝ → Y := fun s ↦ TauCeti.flowOfLipschitz A₂ hA₂ s (TauCeti.flowOfLipschitz A₁ hA₁ s y₀)
  have hψ0 : ψ 0 = y₀ := by simp [ψ]
  have hψ_d0 : HasDerivAt ψ (A₁ y₀ + A₂ y₀) 0 := by
    simpa [ψ, Flow.map_zero_apply, Flow.map_zero, fderiv_id, add_comm] using
      hasDerivAt_flowOfLipschitz_comp hA₂ hA₂s (hasDerivAt_id (0 : ℝ))
        (TauCeti.hasDerivAt_flowOfLipschitz hA₁ y₀ 0)
  have hd_split : deriv (fun s ↦ g (ψ s)) = fun s ↦ advectionOp A₂ g (ψ s) +
      fderiv ℝ g (ψ s) (fderiv ℝ (TauCeti.flowOfLipschitz A₂ hA₂ s)
        (TauCeti.flowOfLipschitz A₁ hA₁ s y₀) (A₁ (TauCeti.flowOfLipschitz A₁ hA₁ s y₀))) := by
    ext s; exact (hasDerivAt_liePullback_split hA₁ hA₂ hA₂s hg y₀ s).deriv
  have hF1 : HasDerivAt (fun s ↦ advectionOp A₂ g (ψ s))
      (advectionOp A₁ (advectionOp A₂ g) y₀ + advectionOp A₂ (advectionOp A₂ g) y₀) 0 := by
    have hdD2 := (((contDiff_iterAdvectionOp hA₂s hg 1).differentiable (by simp)) y₀).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hψ_d0 hψ0.symm
    simpa [Function.comp_def, map_add, advectionOp_apply] using hdD2
  have hF2 : HasDerivAt
      (fun s ↦ fderiv ℝ g (ψ s)
        (fderiv ℝ (TauCeti.flowOfLipschitz A₂ hA₂ s) (TauCeti.flowOfLipschitz A₁ hA₁ s y₀)
          (A₁ (TauCeti.flowOfLipschitz A₁ hA₁ s y₀))))
      (fderiv ℝ (fderiv ℝ g) y₀ (A₁ y₀ + A₂ y₀) (A₁ y₀) +
        fderiv ℝ g y₀ (fderiv ℝ A₂ y₀ (A₁ y₀) + fderiv ℝ A₁ y₀ (A₁ y₀))) 0 := by
    have hdg_comp : HasDerivAt (fun s ↦ fderiv ℝ g (ψ s))
        (fderiv ℝ (fderiv ℝ g) y₀ (A₁ y₀ + A₂ y₀)) 0 :=
      (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y₀).hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hψ_d0 hψ0.symm
    have hA₁_comp : HasDerivAt (fun s ↦ A₁ (TauCeti.flowOfLipschitz A₁ hA₁ s y₀))
        (fderiv ℝ A₁ y₀ (A₁ y₀)) 0 :=
      ((hA₁s.differentiable (by simp)) y₀).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (by simpa [Flow.map_zero_apply] using TauCeti.hasDerivAt_flowOfLipschitz hA₁ y₀ 0)
        (Flow.map_zero_apply _ y₀).symm
    have hη := hasDerivAt_fderiv_flowOfLipschitz_comp hA₂ hA₂s y₀ (hasDerivAt_id (0 : ℝ)) rfl
      (TauCeti.hasDerivAt_flowOfLipschitz hA₁ y₀ 0 |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)) (Flow.map_zero_apply _ y₀) hA₁_comp
    simp only [one_smul, Flow.map_zero_apply] at hη
    simpa [hψ0, Flow.map_zero_apply, Flow.map_zero, fderiv_id, add_comm] using
      hdg_comp.clm_apply hη
  have hsplit_2 : iteratedDeriv 2 (fun h ↦
        flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z) h
          (flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h g) y₀) 0 =
      (advectionOp A₁ (advectionOp A₂ g) y₀ + advectionOp A₂ (advectionOp A₂ g) y₀) +
        (fderiv ℝ (fderiv ℝ g) y₀ (A₁ y₀ + A₂ y₀) (A₁ y₀) +
          fderiv ℝ g y₀ (fderiv ℝ A₂ y₀ (A₁ y₀) + fderiv ℝ A₁ y₀ (A₁ y₀))) := by
    change iteratedDeriv 2 (fun s ↦ g (ψ s)) 0 = _
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_split]; exact (hF1.add hF2).deriv
  have hexact_2 : iteratedDeriv 2
      (fun h ↦ flowPullback (fun t z ↦ TauCeti.flowOfLipschitz (A₁ + A₂) hA₁₂ t z) h g y₀) 0 =
      iterAdvectionOp (A₁ + A₂) 2 g y₀ := by
    simpa only [flowPullback_apply, Flow.map_zero_apply, Pi.add_def] using
      iteratedDeriv_comp_integralCurve (hA₁s.add hA₂s) hg
        (fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hA₁₂ y₀ t) 2 0
  have h2eq : iterAdvectionOp (A₁ + A₂) 2 g y₀ =
      fderiv ℝ g y₀ (fderiv ℝ A₁ y₀ (A₁ y₀ + A₂ y₀) + fderiv ℝ A₂ y₀ (A₁ y₀ + A₂ y₀)) +
        fderiv ℝ (fderiv ℝ g) y₀ (A₁ y₀ + A₂ y₀) (A₁ y₀ + A₂ y₀) := by
    have h2 := iterAdvectionOp_two_eq ((hA₁s.add hA₂s).of_le (by simp)) (hg.of_le (by simp)) y₀
    have hfd : fderiv ℝ (fun x ↦ A₁ x + A₂ x) y₀ = fderiv ℝ A₁ y₀ + fderiv ℝ A₂ y₀ :=
      fderiv_fun_add ((hA₁s.differentiable (by simp)) y₀) ((hA₂s.differentiable (by simp)) y₀)
    change iterAdvectionOp (fun x ↦ A₁ x + A₂ x) 2 g y₀ = _
    rw [h2, hfd]; rfl
  have hsymm : fderiv ℝ (fderiv ℝ g) y₀ (A₁ y₀) (A₂ y₀) =
      fderiv ℝ (fderiv ℝ g) y₀ (A₂ y₀) (A₁ y₀) :=
    second_derivative_symmetric (fun z ↦ ((hg.differentiable (by simp)) z).hasFDerivAt)
      (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y₀).hasFDerivAt
      (A₁ y₀) (A₂ y₀)
  have hD12 : advectionOp A₁ (advectionOp A₂ g) y₀ =
      fderiv ℝ g y₀ (fderiv ℝ A₂ y₀ (A₁ y₀)) + fderiv ℝ (fderiv ℝ g) y₀ (A₁ y₀) (A₂ y₀) := by
    have hdg := ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y₀
    rw [advectionOp_apply, advectionOp_def,
      (hdg.hasFDerivAt.clm_apply ((hA₂s.differentiable (by simp)) y₀).hasFDerivAt).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have hD21 : advectionOp A₂ (advectionOp A₁ g) y₀ =
      fderiv ℝ g y₀ (fderiv ℝ A₁ y₀ (A₂ y₀)) + fderiv ℝ (fderiv ℝ g) y₀ (A₂ y₀) (A₁ y₀) := by
    have hdg := ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y₀
    rw [advectionOp_apply, advectionOp_def,
      (hdg.hasFDerivAt.clm_apply ((hA₁s.differentiable (by simp)) y₀).hasFDerivAt).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have hD22 : advectionOp A₂ (advectionOp A₂ g) y₀ =
      fderiv ℝ g y₀ (fderiv ℝ A₂ y₀ (A₂ y₀)) + fderiv ℝ (fderiv ℝ g) y₀ (A₂ y₀) (A₂ y₀) := by
    simpa [iterAdvectionOp_succ, iterAdvectionOp_one] using
      iterAdvectionOp_two_eq (hA₂s.of_le (by simp)) (hg.of_le (by simp)) y₀
  rw [hsplit_2, hexact_2, h2eq, hD12, hD21, hD22]
  simp only [map_add, add_apply] at *; rw [hsymm]; abel

private lemma abs_taylor_zero_remainder_le {e : ℝ → ℝ} {n : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (he : ContDiff ℝ ∞ e) (hvan : ∀ k ≤ n, iteratedDeriv k e 0 = 0) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ H → |e h| ≤ C * |h| ^ (n + 1) := by
  have hcd_n1 : ContDiff ℝ (n + 1 : ℕ) e := he.of_le (by simp)
  have hcont : Continuous (iteratedDeriv (n + 1) e) :=
    hcd_n1.continuous_iteratedDeriv (n + 1) (le_refl _)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -H) (b := H)).bddAbove_image
    (continuous_abs.comp hcont).continuousOn
  refine ⟨max (M / ((n + 1).factorial : ℝ)) 0, le_max_right _ _, fun h hh ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | hh0
  · have h0 := hvan 0 (Nat.zero_le n); simp only [iteratedDeriv_zero] at h0; simp [h0]
  · obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := e) (x₀ := 0)
      (x := h) (n := n) hh0.symm (he.of_le (by simp)).contDiffOn
    have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) h) := uniqueDiffOn_uIcc hh0.symm
    have htay : taylorWithinEval e n (Set.uIcc (0 : ℝ) h) 0 h = 0 := by
      rw [taylor_within_apply]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hcd_k : ContDiffAt ℝ k e 0 := (he.contDiffAt (x := 0)).of_le (by simp)
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hcd_k Set.left_mem_uIcc,
        hvan k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_zero]
    rw [htay, sub_zero] at hrem
    have hξ_mem : ξ ∈ Set.Icc (-H) H := by
      have hξu := Set.uIoo_subset_uIcc_self hξ; rw [Set.mem_uIcc] at hξu; rw [abs_le] at hh
      rcases hξu with ⟨h0ξ, hξh⟩ | ⟨hhξ, hξ0⟩
      · exact ⟨by linarith, hξh.trans hh.2⟩
      · exact ⟨hh.1.trans hhξ, hξ0.trans hH⟩
    have hbd : |iteratedDeriv (n + 1) e ξ| ≤ M := hM ⟨ξ, hξ_mem, rfl⟩
    rw [hrem, sub_zero, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hMdiv : |iteratedDeriv (n + 1) e ξ| / ((n + 1).factorial : ℝ) ≤
        max (M / ((n + 1).factorial : ℝ)) 0 :=
      (div_le_div_of_nonneg_right hbd (Nat.cast_nonneg _)).trans (le_max_left _ _)
    calc |iteratedDeriv (n + 1) e ξ| * |h| ^ (n + 1) / ((n + 1).factorial : ℝ)
        = (|iteratedDeriv (n + 1) e ξ| / ((n + 1).factorial : ℝ)) * |h| ^ (n + 1) := by ring
      _ ≤ max (M / ((n + 1).factorial : ℝ)) 0 * |h| ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hMdiv (pow_nonneg (abs_nonneg h) (n + 1))

/-- **Lie splitting local $O(h^2)$ error bound**: on `|h| ≤ H` (`0 ≤ H`),
`|exp(h D₁) exp(h D₂) g(y₀) - exp(h (D₁ + D₂)) g(y₀)| ≤ C * h^2`. -/
theorem lieSplitting_local_error_le {A₁ A₂ : Y → Y} {K₁ K₂ K₁₂ : ℝ≥0}
    (hA₁ : LipschitzWith K₁ A₁) (hA₁s : ContDiff ℝ ∞ A₁)
    (hA₂ : LipschitzWith K₂ A₂) (hA₂s : ContDiff ℝ ∞ A₂)
    (hA₁₂ : LipschitzWith K₁₂ (A₁ + A₂))
    {g : Y → ℝ} (hg : ContDiff ℝ ∞ g) (y₀ : Y) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ H →
      |flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z) h
          (flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h g) y₀ -
        flowPullback (fun t z ↦ TauCeti.flowOfLipschitz (A₁ + A₂) hA₁₂ t z) h g y₀| ≤
          C * h ^ 2 := by
  let f1 : ℝ → ℝ := fun h ↦ flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z) h
    (flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h g) y₀
  let f2 : ℝ → ℝ := fun h ↦
    flowPullback (fun t z ↦ TauCeti.flowOfLipschitz (A₁ + A₂) hA₁₂ t z) h g y₀
  let e : ℝ → ℝ := fun h ↦ f1 h - f2 h
  have hcd1 : ContDiff ℝ ∞ f1 := hg.comp (contDiff_flowOfLipschitz_comp_curve hA₂ hA₂s contDiff_id
    contDiff_id (contDiff_flowOfLipschitz_orbit hA₁ hA₁s y₀))
  have hcd2 : ContDiff ℝ ∞ f2 := hg.comp (contDiff_flowOfLipschitz_orbit hA₁₂ (hA₁s.add hA₂s) y₀)
  have hvan : ∀ k ≤ 1, iteratedDeriv k e 0 = 0 := by
    intro k hk
    have hsub := iteratedDeriv_sub (n := k) (hcd1.contDiffAt (x := 0) |>.of_le (by simp))
      (hcd2.contDiffAt (x := 0) |>.of_le (by simp))
    change iteratedDeriv k e 0 = _ at hsub; rw [hsub]; interval_cases k
    · simp [f1, f2, flowPullback_apply]
    · simp only [iteratedDeriv_one]
      have hd := lieSplitting_deriv_at_zero hA₁ hA₂ hA₂s hA₁₂ hg y₀; rw [hd.1, hd.2, sub_self]
  obtain ⟨C, hC, hbd⟩ := abs_taylor_zero_remainder_le hH (hcd1.sub hcd2) hvan
  refine ⟨C, hC, fun h hh ↦ ?_⟩
  simpa only [e, f1, f2, flowPullback_apply, show (1 + 1 : ℕ) = 2 from rfl, sq_abs] using hbd h hh

/-- **Lie splitting commutator remainder bound**: on `|h| ≤ H` (`0 ≤ H`), subtracting the
leading `(h^2 / 2) * [D₁, D₂] g(y₀)` term leaves an $O(|h|^3)$ remainder. -/
theorem lieSplitting_commutator_error_le {A₁ A₂ : Y → Y} {K₁ K₂ K₁₂ : ℝ≥0}
    (hA₁ : LipschitzWith K₁ A₁) (hA₁s : ContDiff ℝ ∞ A₁)
    (hA₂ : LipschitzWith K₂ A₂) (hA₂s : ContDiff ℝ ∞ A₂)
    (hA₁₂ : LipschitzWith K₁₂ (A₁ + A₂))
    {g : Y → ℝ} (hg : ContDiff ℝ ∞ g) (y₀ : Y) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ H →
      |flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z) h
          (flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h g) y₀ -
        flowPullback (fun t z ↦ TauCeti.flowOfLipschitz (A₁ + A₂) hA₁₂ t z) h g y₀ -
        (h ^ 2 / 2) * (advectionOp A₁ (advectionOp A₂ g) y₀ -
          advectionOp A₂ (advectionOp A₁ g) y₀)| ≤ C * |h| ^ 3 := by
  let d : ℝ := advectionOp A₁ (advectionOp A₂ g) y₀ - advectionOp A₂ (advectionOp A₁ g) y₀
  let f1 : ℝ → ℝ := fun h ↦ flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z) h
    (flowPullback (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h g) y₀
  let f2 : ℝ → ℝ := fun h ↦
    flowPullback (fun t z ↦ TauCeti.flowOfLipschitz (A₁ + A₂) hA₁₂ t z) h g y₀
  let e : ℝ → ℝ := fun h ↦ f1 h - f2 h - (h ^ 2 / 2) * d
  have hcd1 : ContDiff ℝ ∞ f1 := hg.comp (contDiff_flowOfLipschitz_comp_curve hA₂ hA₂s contDiff_id
    contDiff_id (contDiff_flowOfLipschitz_orbit hA₁ hA₁s y₀))
  have hcd2 : ContDiff ℝ ∞ f2 := hg.comp (contDiff_flowOfLipschitz_orbit hA₁₂ (hA₁s.add hA₂s) y₀)
  have hcd3 : ContDiff ℝ ∞ (fun h : ℝ ↦ (h ^ 2 / 2) * d) :=
    (((contDiff_id.pow 2).div_const 2).mul contDiff_const)
  have hvan : ∀ k ≤ 2, iteratedDeriv k e 0 = 0 := by
    intro k hk
    have hsub1 := iteratedDeriv_sub (n := k)
      ((hcd1.sub hcd2).contDiffAt (x := 0) |>.of_le (by simp))
      (hcd3.contDiffAt (x := 0) |>.of_le (by simp))
    have hsub2 := iteratedDeriv_sub (n := k) (hcd1.contDiffAt (x := 0) |>.of_le (by simp))
      (hcd2.contDiffAt (x := 0) |>.of_le (by simp))
    change iteratedDeriv k e 0 = _ at hsub1
    change iteratedDeriv k (fun x ↦ f1 x - f2 x) 0 = _ at hsub2
    have hq : ∀ r : ℕ, iteratedDeriv r (fun h : ℝ ↦ (h ^ 2 / 2) * d) 0 =
        if r = 2 then d else 0 := fun r ↦ by
      rw [show (fun h : ℝ ↦ (h ^ 2 / 2) * d) = fun h : ℝ ↦ (d / 2) * h ^ 2 by ext h; ring,
        iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      split_ifs <;> simp
    rw [hsub1, hsub2, hq]; interval_cases k
    · simp [f1, f2, flowPullback_apply]
    · simp only [iteratedDeriv_one, OfNat.one_ne_ofNat, ↓reduceIte, sub_zero]
      have hd := lieSplitting_deriv_at_zero hA₁ hA₂ hA₂s hA₁₂ hg y₀; rw [hd.1, hd.2, sub_self]
    · simp only [↓reduceIte]
      have hd2 := lieSplitting_second_deriv_defect_at_zero hA₁ hA₁s hA₂ hA₂s hA₁₂ hg y₀
      rw [hd2, sub_self]
  exact abs_taylor_zero_remainder_le hH ((hcd1.sub hcd2).sub hcd3) hvan

private lemma hasDerivAt_strangPullback {A₁ A₂ : Y → Y} {K₁ K₂ : ℝ≥0}
    (hA₁ : LipschitzWith K₁ A₁) (hA₁s : ContDiff ℝ ∞ A₁)
    (hA₂ : LipschitzWith K₂ A₂) (hA₂s : ContDiff ℝ ∞ A₂)
    {g : Y → ℝ} (hg : ContDiff ℝ ∞ g) (y₀ : Y) (h : ℝ) :
    HasDerivAt
      (fun s ↦ strangPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z)
        (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) s g y₀)
      (fderiv ℝ g (strangSplitStep (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z)
          (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h y₀)
        ((1 / 2 : ℝ) • A₁ (strangSplitStep (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z)
            (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h y₀) +
          fderiv ℝ (TauCeti.flowOfLipschitz A₁ hA₁ (h / 2))
            (TauCeti.flowOfLipschitz A₂ hA₂ h (TauCeti.flowOfLipschitz A₁ hA₁ (h / 2) y₀))
            (A₂ (TauCeti.flowOfLipschitz A₂ hA₂ h (TauCeti.flowOfLipschitz A₁ hA₁ (h / 2) y₀)) +
              fderiv ℝ (TauCeti.flowOfLipschitz A₂ hA₂ h)
                (TauCeti.flowOfLipschitz A₁ hA₁ (h / 2) y₀)
                ((1 / 2 : ℝ) • A₁ (TauCeti.flowOfLipschitz A₁ hA₁ (h / 2) y₀))))) h := by
  have hs_half : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) h := by
    simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_id h).div_const (2 : ℝ)
  have h1 : HasDerivAt (fun s ↦ TauCeti.flowOfLipschitz A₁ hA₁ (s / 2) y₀)
      ((1 / 2 : ℝ) • A₁ (TauCeti.flowOfLipschitz A₁ hA₁ (h / 2) y₀)) h := by
    simpa [Function.comp_def, smul_eq_mul] using
      (TauCeti.hasDerivAt_flowOfLipschitz hA₁ y₀ (h / 2)).scomp_of_eq h hs_half rfl
  have h2 := hasDerivAt_flowOfLipschitz_comp hA₂ hA₂s (hasDerivAt_id h) h1
  simp only [id_eq, one_smul] at h2
  have h3 := hasDerivAt_flowOfLipschitz_comp hA₁ hA₁s hs_half h2
  have hg_diff := (hg.differentiable (by simp))
    (strangSplitStep (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z)
      (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h y₀)
  simpa only [Function.comp_def, strangPullback_apply, strangSplitStep_apply] using
    hg_diff.hasFDerivAt.comp_hasDerivAt h h3

/-- First-order time derivatives at `h = 0` of `strangPullback` and exact flow pullback agree. -/
theorem strangSplitting_deriv_at_zero {A₁ A₂ : Y → Y} {K₁ K₂ K₁₂ : ℝ≥0}
    (hA₁ : LipschitzWith K₁ A₁) (hA₁s : ContDiff ℝ ∞ A₁)
    (hA₂ : LipschitzWith K₂ A₂) (hA₂s : ContDiff ℝ ∞ A₂)
    (hA₁₂ : LipschitzWith K₁₂ (A₁ + A₂))
    {g : Y → ℝ} (hg : ContDiff ℝ ∞ g) (y₀ : Y) :
    deriv (fun h ↦ strangPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z)
        (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h g y₀) 0 =
      advectionOp (A₁ + A₂) g y₀ ∧
    deriv (fun h ↦ flowPullback (fun t z ↦ TauCeti.flowOfLipschitz (A₁ + A₂) hA₁₂ t z) h g y₀) 0 =
      advectionOp (A₁ + A₂) g y₀ := by
  constructor
  · have hd := hasDerivAt_strangPullback hA₁ hA₁s hA₂ hA₂s hg y₀ 0
    simp only [zero_div, strangSplitStep_apply, Flow.map_zero_apply, Flow.map_zero, fderiv_id,
      ContinuousLinearMap.id_apply] at hd
    have hsum : (1 / 2 : ℝ) • A₁ y₀ + (A₂ y₀ + (1 / 2 : ℝ) • A₁ y₀) = (A₁ + A₂) y₀ := by
      rw [Pi.add_apply, add_comm (A₂ y₀), ← add_assoc, ← add_smul]; norm_num
    rw [hsum] at hd; exact hd.deriv
  · exact (lieSplitting_deriv_at_zero hA₁ hA₂ hA₂s hA₁₂ hg y₀).2

/-- Second-order time derivatives at `h = 0` of `strangPullback` and exact flow pullback agree. -/
theorem strangSplitting_second_deriv_at_zero {A₁ A₂ : Y → Y} {K₁ K₂ K₁₂ : ℝ≥0}
    (hA₁ : LipschitzWith K₁ A₁) (hA₁s : ContDiff ℝ ∞ A₁)
    (hA₂ : LipschitzWith K₂ A₂) (hA₂s : ContDiff ℝ ∞ A₂)
    (hA₁₂ : LipschitzWith K₁₂ (A₁ + A₂))
    {g : Y → ℝ} (hg : ContDiff ℝ ∞ g) (y₀ : Y) :
    iteratedDeriv 2 (fun h ↦ strangPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z)
        (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h g y₀) 0 =
      iterAdvectionOp (A₁ + A₂) 2 g y₀ ∧
    iteratedDeriv 2 (fun h ↦
        flowPullback (fun t z ↦ TauCeti.flowOfLipschitz (A₁ + A₂) hA₁₂ t z) h g y₀) 0 =
      iterAdvectionOp (A₁ + A₂) 2 g y₀ := by
  have hexact : iteratedDeriv 2
      (fun h ↦ flowPullback (fun t z ↦ TauCeti.flowOfLipschitz (A₁ + A₂) hA₁₂ t z) h g y₀) 0 =
      iterAdvectionOp (A₁ + A₂) 2 g y₀ := by
    simpa only [flowPullback_apply, Flow.map_zero_apply, Pi.add_def] using
      iteratedDeriv_comp_integralCurve (hA₁s.add hA₂s) hg
        (fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hA₁₂ y₀ t) 2 0
  refine ⟨?_, hexact⟩
  let γ₁ : ℝ → Y := fun s ↦ TauCeti.flowOfLipschitz A₁ hA₁ (s / 2) y₀
  let γ₂ : ℝ → Y := fun s ↦ TauCeti.flowOfLipschitz A₂ hA₂ s (γ₁ s)
  let σ : ℝ → Y := fun s ↦ TauCeti.flowOfLipschitz A₁ hA₁ (s / 2) (γ₂ s)
  have hγ₁_0 : γ₁ 0 = y₀ := by simp [γ₁]
  have hγ₂_0 : γ₂ 0 = y₀ := by simp [γ₂, hγ₁_0]
  have hσ_0 : σ 0 = y₀ := by simp [σ, hγ₂_0]
  have hγ₁_d : ∀ s, HasDerivAt γ₁ ((1 / 2 : ℝ) • A₁ (γ₁ s)) s := fun s ↦ by
    have hs : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) s := by
      simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_id s).div_const (2 : ℝ)
    simpa [γ₁, Function.comp_def, smul_eq_mul] using
      (TauCeti.hasDerivAt_flowOfLipschitz hA₁ y₀ (s / 2)).scomp_of_eq s hs rfl
  have hγ₂_d : ∀ s, HasDerivAt γ₂ (A₂ (γ₂ s) + fderiv ℝ (TauCeti.flowOfLipschitz A₂ hA₂ s) (γ₁ s)
      ((1 / 2 : ℝ) • A₁ (γ₁ s))) s := fun s ↦ by
    simpa [γ₂] using hasDerivAt_flowOfLipschitz_comp hA₂ hA₂s (hasDerivAt_id s) (hγ₁_d s)
  have hγ₂_d0 : HasDerivAt γ₂ (A₂ y₀ + (1 / 2 : ℝ) • A₁ y₀) 0 := by
    simpa [γ₂, hγ₁_0, hγ₂_0, Flow.map_zero, fderiv_id] using hγ₂_d 0
  have hσ_d0 : HasDerivAt σ ((A₁ + A₂) y₀) 0 := by
    have h3 := hasDerivAt_flowOfLipschitz_comp hA₁ hA₁s
      (by simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ))
      hγ₂_d0
    rw [show (0 * (2 : ℝ)⁻¹ : ℝ) = 0 by ring, Flow.map_zero_apply, Flow.map_zero, fderiv_id,
      ContinuousLinearMap.id_apply, hγ₂_0] at h3
    have hsum : (2⁻¹ : ℝ) • A₁ y₀ + (A₂ y₀ + (1 / 2 : ℝ) • A₁ y₀) = (A₁ + A₂) y₀ := by
      rw [Pi.add_apply, add_comm (A₂ y₀), ← add_assoc, ← add_smul]; norm_num
    rw [hsum] at h3; simpa [σ, div_eq_mul_inv] using h3
  have hd_eq : deriv (fun h ↦ strangPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z)
        (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h g y₀) =
      fun h ↦ fderiv ℝ g (σ h)
        ((1 / 2 : ℝ) • A₁ (σ h) + fderiv ℝ (TauCeti.flowOfLipschitz A₁ hA₁ (h / 2)) (γ₂ h)
          (A₂ (γ₂ h) + fderiv ℝ (TauCeti.flowOfLipschitz A₂ hA₂ h) (γ₁ h)
            ((1 / 2 : ℝ) • A₁ (γ₁ h)))) := by
    ext h; exact (hasDerivAt_strangPullback hA₁ hA₁s hA₂ hA₂s hg y₀ h).deriv
  let v : ℝ → Y := fun h ↦
    (1 / 2 : ℝ) • A₁ (σ h) + fderiv ℝ (TauCeti.flowOfLipschitz A₁ hA₁ (h / 2)) (γ₂ h)
      (A₂ (γ₂ h) + fderiv ℝ (TauCeti.flowOfLipschitz A₂ hA₂ h) (γ₁ h) ((1 / 2 : ℝ) • A₁ (γ₁ h)))
  have hv_0 : v 0 = (A₁ + A₂) y₀ := by
    simp only [v, zero_div, Flow.map_zero, fderiv_id, ContinuousLinearMap.id_apply, hσ_0, hγ₂_0,
      hγ₁_0, Pi.add_apply]
    rw [add_comm (A₂ y₀), ← add_assoc, ← add_smul]; norm_num
  have hdg_d : HasDerivAt (fun h ↦ fderiv ℝ g (σ h))
      (fderiv ℝ (fderiv ℝ g) y₀ ((A₁ + A₂) y₀)) 0 :=
    (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y₀).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hσ_d0 hσ_0.symm
  have hw1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) • A₁ (γ₁ s))
      ((1 / 4 : ℝ) • fderiv ℝ A₁ y₀ (A₁ y₀)) 0 := by
    have hdA₁ : HasDerivAt (fun s ↦ A₁ (γ₁ s)) (fderiv ℝ A₁ y₀ ((1 / 2 : ℝ) • A₁ y₀)) 0 :=
      ((hA₁s.differentiable (by simp)) y₀).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (by simpa [hγ₁_0] using hγ₁_d 0) hγ₁_0.symm
    have hs : HasDerivAt (fun s ↦ (1 / 2 : ℝ) • A₁ (γ₁ s))
        ((1 / 2 : ℝ) • fderiv ℝ A₁ y₀ ((1 / 2 : ℝ) • A₁ y₀)) 0 := hdA₁.const_smul (1 / 2 : ℝ)
    simpa only [map_smul, smul_smul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] using hs
  have hw2 : HasDerivAt
      (fun s ↦ A₂ (γ₂ s) + fderiv ℝ (TauCeti.flowOfLipschitz A₂ hA₂ s) (γ₁ s)
        ((1 / 2 : ℝ) • A₁ (γ₁ s)))
      (fderiv ℝ A₂ y₀ (A₂ y₀ + (1 / 2 : ℝ) • A₁ y₀) +
        (fderiv ℝ A₂ y₀ ((1 / 2 : ℝ) • A₁ y₀) + (1 / 4 : ℝ) • fderiv ℝ A₁ y₀ (A₁ y₀))) 0 := by
    have hA₂_d : HasDerivAt (fun s ↦ A₂ (γ₂ s))
        (fderiv ℝ A₂ y₀ (A₂ y₀ + (1 / 2 : ℝ) • A₁ y₀)) 0 :=
      ((hA₂s.differentiable (by simp)) y₀).hasFDerivAt.comp_hasDerivAt_of_eq 0
        hγ₂_d0 hγ₂_0.symm
    have hmid := hasDerivAt_fderiv_flowOfLipschitz_comp hA₂ hA₂s y₀
      (hasDerivAt_id (0 : ℝ)) rfl (by simpa [hγ₁_0] using hγ₁_d 0) hγ₁_0 hw1
    simp only [one_smul, hγ₁_0] at hmid; exact hA₂_d.fun_add hmid
  have hhalf_d : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) 0 := by
    simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
  have hterm2 := hasDerivAt_fderiv_flowOfLipschitz_comp hA₁ hA₁s y₀ hhalf_d (by simp)
    hγ₂_d0 hγ₂_0 hw2
  simp only [Flow.map_zero, fderiv_id, ContinuousLinearMap.id_apply, hγ₂_0, hγ₁_0] at hterm2
  have hterm1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) • A₁ (σ s))
      ((1 / 2 : ℝ) • fderiv ℝ A₁ y₀ ((A₁ + A₂) y₀)) 0 :=
    (((hA₁s.differentiable (by simp)) y₀).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hσ_d0 hσ_0.symm).const_smul (1 / 2 : ℝ)
  have hv_d : HasDerivAt v (fderiv ℝ (A₁ + A₂) y₀ ((A₁ + A₂) y₀)) 0 := by
    have hsum := hterm1.fun_add hterm2
    have hfd : fderiv ℝ (A₁ + A₂) y₀ = fderiv ℝ A₁ y₀ + fderiv ℝ A₂ y₀ :=
      fderiv_fun_add ((hA₁s.differentiable (by simp)) y₀) ((hA₂s.differentiable (by simp)) y₀)
    have hvec : (1 / 2 : ℝ) • fderiv ℝ A₁ y₀ ((A₁ + A₂) y₀) +
        ((1 / 2 : ℝ) • fderiv ℝ A₁ y₀ (A₂ y₀ + (1 / 2 : ℝ) • A₁ y₀) +
          (fderiv ℝ A₂ y₀ (A₂ y₀ + (1 / 2 : ℝ) • A₁ y₀) +
            (fderiv ℝ A₂ y₀ ((1 / 2 : ℝ) • A₁ y₀) + (1 / 4 : ℝ) • fderiv ℝ A₁ y₀ (A₁ y₀)))) =
        fderiv ℝ (A₁ + A₂) y₀ ((A₁ + A₂) y₀) := by
      rw [hfd, add_apply, Pi.add_apply]; simp only [map_add, map_smul]; module
    rwa [hvec] at hsum
  have hfull := hdg_d.clm_apply hv_d; rw [hv_0, hσ_0] at hfull
  have h2eq : iterAdvectionOp (A₁ + A₂) 2 g y₀ =
      fderiv ℝ g y₀ (fderiv ℝ (A₁ + A₂) y₀ ((A₁ + A₂) y₀)) +
        fderiv ℝ (fderiv ℝ g) y₀ ((A₁ + A₂) y₀) ((A₁ + A₂) y₀) :=
    iterAdvectionOp_two_eq ((hA₁s.add hA₂s).of_le (by simp)) (hg.of_le (by simp)) y₀
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd_eq, h2eq, add_comm]
  exact hfull.deriv

/-- **Strang splitting local $O(|h|^3)$ error bound**: on `|h| ≤ H` (`0 ≤ H`),
`|strangPullback φ₁ φ₂ h g y₀ - flowPullback φ₁₂ h g y₀| ≤ C * |h|^3`. -/
theorem strangSplitting_local_error_le {A₁ A₂ : Y → Y} {K₁ K₂ K₁₂ : ℝ≥0}
    (hA₁ : LipschitzWith K₁ A₁) (hA₁s : ContDiff ℝ ∞ A₁)
    (hA₂ : LipschitzWith K₂ A₂) (hA₂s : ContDiff ℝ ∞ A₂)
    (hA₁₂ : LipschitzWith K₁₂ (A₁ + A₂))
    {g : Y → ℝ} (hg : ContDiff ℝ ∞ g) (y₀ : Y) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ H →
      |strangPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z)
          (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h g y₀ -
        flowPullback (fun t z ↦ TauCeti.flowOfLipschitz (A₁ + A₂) hA₁₂ t z) h g y₀| ≤
          C * |h| ^ 3 := by
  let f1 : ℝ → ℝ := fun h ↦ strangPullback (fun t z ↦ TauCeti.flowOfLipschitz A₁ hA₁ t z)
    (fun t z ↦ TauCeti.flowOfLipschitz A₂ hA₂ t z) h g y₀
  let f2 : ℝ → ℝ := fun h ↦
    flowPullback (fun t z ↦ TauCeti.flowOfLipschitz (A₁ + A₂) hA₁₂ t z) h g y₀
  let e : ℝ → ℝ := fun h ↦ f1 h - f2 h
  have hhalf : ContDiff ℝ ∞ (fun h : ℝ ↦ h / 2) := contDiff_id.div_const 2
  have h1_cd : ContDiff ℝ ∞ f1 := by
    have hc1 := contDiff_flowOfLipschitz_comp_curve hA₁ hA₁s hhalf contDiff_id
      (contDiff_const (c := y₀))
    exact hg.comp (contDiff_flowOfLipschitz_comp_curve hA₁ hA₁s hhalf contDiff_id
      (contDiff_flowOfLipschitz_comp_curve hA₂ hA₂s contDiff_id contDiff_id hc1))
  have h2_cd : ContDiff ℝ ∞ f2 := hg.comp (contDiff_flowOfLipschitz_orbit hA₁₂ (hA₁s.add hA₂s) y₀)
  have hvan : ∀ k ≤ 2, iteratedDeriv k e 0 = 0 := by
    intro k hk
    have hsub := iteratedDeriv_sub (n := k) (h1_cd.contDiffAt (x := 0) |>.of_le (by simp))
      (h2_cd.contDiffAt (x := 0) |>.of_le (by simp))
    change iteratedDeriv k e 0 = _ at hsub; rw [hsub]; interval_cases k
    · simp [f1, f2, strangPullback_apply, strangSplitStep_apply, flowPullback_apply]
    · simp only [iteratedDeriv_one]
      have hd := strangSplitting_deriv_at_zero hA₁ hA₁s hA₂ hA₂s hA₁₂ hg y₀
      rw [hd.1, hd.2, sub_self]
    · have hd2 := strangSplitting_second_deriv_at_zero hA₁ hA₁s hA₂ hA₂s hA₁₂ hg y₀
      rw [hd2.1, hd2.2, sub_self]
  exact abs_taylor_zero_remainder_le hH (h1_cd.sub h2_cd) hvan

end SplittingLocalError

end Papers.arxiv_2406_09941
