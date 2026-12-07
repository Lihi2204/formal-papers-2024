module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v2), https://arxiv.org/abs/2408.11171v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2408_11171.WaveDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Delay PDE: Unconditional Energy Uniqueness (`arXiv:2408.11171v2`)

This module establishes unconditional bounded-interval energy-method uniqueness for classical
solutions of the homogeneous delay wave equation and the inhomogeneous full-domain delay wave
model problem from Section 3 of `arXiv:2408.11171v2` in Lean with standard axioms.

## Main declarations

* `hyperbolic_dirichlet_right_unique`, `hyperbolic_neumann_right_unique`
* `hyperbolic_dirichlet_left_unique`, `hyperbolic_neumann_left_unique`
* `hyperbolic_delay_model_unique`

## Source correspondence

* `templateArxiv.tex`: Section 3 (`\label{eq_9}`–`\label{eq_14}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_11171

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Unconditional Bounded-Interval Wave Energy Uniqueness -/
private lemma contDiffWithinAt_of_uncurry_mem {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} {n : ℕ∞ω}
    (hu : ContDiffOn ℝ n (Function.uncurry u) S) {x t : ℝ} (hx : (x, t) ∈ S) :
    ContDiffWithinAt ℝ n (Function.uncurry u) S (x, t) :=
  hu (x, t) hx

private lemma fderivWithin_prod_right_zero_of_const {u : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hab : a < b) (ht : t₁ < t₂)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Icc a b ×ˢ Ico t₁ t₂))
    (hconst : ∀ x ∈ Icc a b, u x t₁ = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    (fderivWithin ℝ (Function.uncurry u) (Icc a b ×ˢ Ico t₁ t₂) (x, t₁)) (1, 0) = 0 := by
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ Ico t₁ t₂
  have hmem : (x, t₁) ∈ S := ⟨hx, left_mem_Ico.mpr ht⟩
  have hf : HasFDerivWithinAt (Function.uncurry u)
      (fderivWithin ℝ (Function.uncurry u) S (x, t₁)) S (x, t₁) :=
    ((hu (x, t₁) hmem).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun y : ℝ ↦ (y, t₁)) ((1 : ℝ), (0 : ℝ)) (Icc a b) x :=
    HasDerivWithinAt.prodMk (hasDerivWithinAt_id x (Icc a b))
      (hasDerivWithinAt_const x (Icc a b) t₁)
  have hmaps : MapsTo (fun y : ℝ ↦ (y, t₁)) (Icc a b) S :=
    fun y hy ↦ ⟨hy, left_mem_Ico.mpr ht⟩
  have hline : HasDerivWithinAt (fun y : ℝ ↦ u y t₁)
      ((fderivWithin ℝ (Function.uncurry u) S (x, t₁)) (1, 0)) (Icc a b) x :=
    HasDerivWithinAt.congr (hf.comp_hasDerivWithinAt x hcurve hmaps) (fun _ _ ↦ rfl) rfl
  have hzero : HasDerivWithinAt (fun y : ℝ ↦ u y t₁) 0 (Icc a b) x :=
    (hasDerivWithinAt_const x (Icc a b) (0 : ℝ)).congr (fun y hy ↦ hconst y hy) (hconst x hx)
  have hu := uniqueDiffOn_Icc hab x hx
  rw [← hline.derivWithin hu, hzero.derivWithin hu]

private lemma fderivWithin_prod_left_zero_of_const {u : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Icc a b ×ˢ Ico t₁ t₂))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b)
    (hconst : ∀ t ∈ Ioo 0 t₂, u x₀ t = 0) (ht₁ : t₁ ≤ 0) {t : ℝ} (ht_mem : t ∈ Ioo 0 t₂) :
    (fderivWithin ℝ (Function.uncurry u) (Icc a b ×ˢ Ico t₁ t₂) (x₀, t)) (0, 1) = 0 := by
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ Ico t₁ t₂
  have hmem : (x₀, t) ∈ S := ⟨hx₀, ht₁.trans ht_mem.1.le, ht_mem.2⟩
  have hf : HasFDerivWithinAt (Function.uncurry u)
      (fderivWithin ℝ (Function.uncurry u) S (x₀, t)) S (x₀, t) :=
    ((hu (x₀, t) hmem).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hIoo : Ioo 0 t₂ ⊆ Ico t₁ t₂ := fun _ hs ↦ ⟨ht₁.trans hs.1.le, hs.2⟩
  have hcurve : HasDerivWithinAt (fun s : ℝ ↦ (x₀, s)) ((0 : ℝ), (1 : ℝ)) (Ioo 0 t₂) t :=
    HasDerivWithinAt.prodMk (hasDerivWithinAt_const t (Ioo 0 t₂) x₀)
      (hasDerivWithinAt_id t (Ioo 0 t₂))
  have hmaps : MapsTo (fun s : ℝ ↦ (x₀, s)) (Ioo 0 t₂) S :=
    fun s hs ↦ ⟨hx₀, hIoo hs⟩
  have hdw : HasDerivWithinAt (fun s : ℝ ↦ u x₀ s)
      ((fderivWithin ℝ (Function.uncurry u) S (x₀, t)) (0, 1)) (Ioo 0 t₂) t :=
    HasDerivWithinAt.congr (hf.comp_hasDerivWithinAt t hcurve hmaps) (fun _ _ ↦ rfl) rfl
  have hline : HasDerivAt (fun s : ℝ ↦ u x₀ s)
      ((fderivWithin ℝ (Function.uncurry u) S (x₀, t)) (0, 1)) t :=
    hdw.hasDerivAt (Ioo_mem_nhds ht_mem.1 ht_mem.2)
  have hzero : HasDerivAt (fun s : ℝ ↦ u x₀ s) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs using hconst s hs
  exact hline.unique hzero

private lemma fderivWithin_prod_eq_derivWithin_time {u : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Icc a b ×ˢ Ico t₁ t₂))
    {x : ℝ} (hx : x ∈ Icc a b) {t : ℝ} (ht_mem : t ∈ Ico t₁ t₂) :
    (fderivWithin ℝ (Function.uncurry u) (Icc a b ×ˢ Ico t₁ t₂) (x, t)) (0, 1) =
      derivWithin (fun s ↦ u x s) (Ico t₁ t₂) t := by
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ Ico t₁ t₂
  have hf : HasFDerivWithinAt (Function.uncurry u)
      (fderivWithin ℝ (Function.uncurry u) S (x, t)) S (x, t) :=
    ((hu (x, t) ⟨hx, ht_mem⟩).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) (Ico t₁ t₂) t :=
    HasDerivWithinAt.prodMk (hasDerivWithinAt_const t (Ico t₁ t₂) x)
      (hasDerivWithinAt_id t (Ico t₁ t₂))
  have hmaps : MapsTo (fun s : ℝ ↦ (x, s)) (Ico t₁ t₂) S := fun s hs ↦ ⟨hx, hs⟩
  have hline : HasDerivWithinAt (fun s : ℝ ↦ u x s)
      ((fderivWithin ℝ (Function.uncurry u) S (x, t)) (0, 1)) (Ico t₁ t₂) t :=
    HasDerivWithinAt.congr (hf.comp_hasDerivWithinAt t hcurve hmaps) (fun _ _ ↦ rfl) rfl
  exact (hline.derivWithin (uniqueDiffOn_Ico t₁ t₂ t ht_mem)).symm

private lemma fderivWithin_prod_eq_boundarySpatialDeriv {u : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hab : a < b)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Icc a b ×ˢ Ico t₁ t₂))
    {x : ℝ} (hx : x ∈ Icc a b) {t : ℝ} (ht_mem : t ∈ Ico t₁ t₂) :
    (fderivWithin ℝ (Function.uncurry u) (Icc a b ×ˢ Ico t₁ t₂) (x, t)) (1, 0) =
      boundarySpatialDeriv u (Icc a b) x t := by
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ Ico t₁ t₂
  have hf : HasFDerivWithinAt (Function.uncurry u)
      (fderivWithin ℝ (Function.uncurry u) S (x, t)) S (x, t) :=
    ((hu (x, t) ⟨hx, ht_mem⟩).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) (Icc a b) x :=
    HasDerivWithinAt.prodMk (hasDerivWithinAt_id x (Icc a b))
      (hasDerivWithinAt_const x (Icc a b) t)
  have hmaps : MapsTo (fun y : ℝ ↦ (y, t)) (Icc a b) S := fun y hy ↦ ⟨hy, ht_mem⟩
  have hline : HasDerivWithinAt (fun y : ℝ ↦ u y t)
      ((fderivWithin ℝ (Function.uncurry u) S (x, t)) (1, 0)) (Icc a b) x :=
    HasDerivWithinAt.congr (hf.comp_hasDerivWithinAt x hcurve hmaps) (fun _ _ ↦ rfl) rfl
  rw [boundarySpatialDeriv_apply]
  exact (hline.derivWithin (uniqueDiffOn_Icc hab x hx)).symm

private lemma wave_interior_identities {w : ℝ → ℝ → ℝ} {b τ T : ℝ}
    (hτ : 0 < τ)
    (hw2 : ContDiffOn ℝ 2 (Function.uncurry w) (Icc 0 b ×ˢ Ioo 0 T))
    {x t : ℝ} (hx : x ∈ Ioo 0 b) (ht : t ∈ Ioo 0 T) :
    let Wt : ℝ → ℝ → ℝ := fun y s ↦
      (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (y, s)) (0, 1)
    let Wx : ℝ → ℝ → ℝ := fun y s ↦
      (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (y, s)) (1, 0)
    Wt x t = timeDeriv w x t ∧
    Wx x t = spatialDeriv w x t ∧
    HasDerivAt (fun s ↦ Wt x s) (timeDeriv2 w x t) t ∧
    HasDerivAt (fun y ↦ Wx y t) (spatialDeriv2 w x t) x ∧
    HasDerivAt (fun s ↦ Wx x s) ((fderiv ℝ (fun y ↦ Wt y t) x) 1) t ∧
    HasDerivAt (fun y ↦ Wt y t) ((fderiv ℝ (fun y ↦ Wt y t) x) 1) x := by
  intro Wt Wx
  let S : Set (ℝ × ℝ) := Icc 0 b ×ˢ Ico (-τ) T
  have hmem2 : Icc 0 b ×ˢ Ioo 0 T ∈ 𝓝 (x, t) :=
    prod_mem_nhds (Icc_mem_nhds hx.1 hx.2) (Ioo_mem_nhds ht.1 ht.2)
  have hhat2 : ContDiffAt ℝ 2 (Function.uncurry w) (x, t) := hw2.contDiffAt hmem2
  have hfd_eq : ∀ᶠ p in 𝓝 (x, t),
      fderivWithin ℝ (Function.uncurry w) S p = fderiv ℝ (Function.uncurry w) p := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩] with p hp
    exact fderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2)
      (Ico_mem_nhds (by linarith [hp.2.1, hτ]) hp.2.2))
  have hWt_ev : (fun p : ℝ × ℝ ↦ Wt p.1 p.2) =ᶠ[𝓝 (x, t)]
      fun p : ℝ × ℝ ↦ (fderiv ℝ (Function.uncurry w) p) (0, 1) :=
    hfd_eq.mono fun p hp ↦ by simp [Wt, S, hp]
  have hWx_ev : (fun p : ℝ × ℝ ↦ Wx p.1 p.2) =ᶠ[𝓝 (x, t)]
      fun p : ℝ × ℝ ↦ (fderiv ℝ (Function.uncurry w) p) (1, 0) :=
    hfd_eq.mono fun p hp ↦ by simp [Wx, S, hp]
  have hw_diff : ∀ᶠ p in 𝓝 (x, t), DifferentiableAt ℝ (Function.uncurry w) p :=
    (hhat2.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  have h_time_cd : ContDiffAt ℝ 2 (fun s ↦ w x s) t :=
    hhat2.comp t (contDiffAt_const.prodMk contDiffAt_id)
  have h_space_cd : ContDiffAt ℝ 2 (fun y ↦ w y t) x :=
    hhat2.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hWt_time_ev : (fun s ↦ Wt x s) =ᶠ[𝓝 t] fun s ↦ timeDeriv w x s := by
    have hcomp_t : Tendsto (fun s ↦ (x, s)) (𝓝 t) (𝓝 (x, t)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hcomp_t.eventually (hWt_ev.and hw_diff)] with s ⟨hWts, hds⟩
    have hcurve : HasDerivAt (fun r : ℝ ↦ (x, r)) ((0 : ℝ), (1 : ℝ)) s :=
      HasDerivAt.prodMk (hasDerivAt_const s x) (hasDerivAt_id s)
    have hcomp : HasDerivAt (fun r : ℝ ↦ w x r) ((fderiv ℝ (Function.uncurry w) (x, s)) (0, 1)) s :=
      HasDerivAt.congr_of_eventuallyEq (hds.hasFDerivAt.comp_hasDerivAt s hcurve)
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hWts, timeDeriv_apply]
    exact hcomp.deriv.symm
  have hWx_space_ev : (fun y ↦ Wx y t) =ᶠ[𝓝 x] fun y ↦ spatialDeriv w y t := by
    have hcomp_x : Tendsto (fun y ↦ (y, t)) (𝓝 x) (𝓝 (x, t)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hcomp_x.eventually (hWx_ev.and hw_diff)] with y ⟨hWxy, hdy⟩
    have hcurve : HasDerivAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) y :=
      HasDerivAt.prodMk (hasDerivAt_id y) (hasDerivAt_const y t)
    have hcomp : HasDerivAt (fun z : ℝ ↦ w z t) ((fderiv ℝ (Function.uncurry w) (y, t)) (1, 0)) y :=
      HasDerivAt.congr_of_eventuallyEq (hdy.hasFDerivAt.comp_hasDerivAt y hcurve)
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hWxy, spatialDeriv_apply]
    exact hcomp.deriv.symm
  have hWt_eq : Wt x t = timeDeriv w x t := hWt_time_ev.eq_of_nhds
  have hWx_eq : Wx x t = spatialDeriv w x t := hWx_space_ev.eq_of_nhds
  have ht2 : HasDerivAt (fun s ↦ Wt x s) (timeDeriv2 w x t) t := by
    have hderiv_at : DifferentiableAt ℝ (deriv fun r ↦ w x r) t :=
      (h_time_cd.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
    have htd_eq : (fun s ↦ Wt x s) =ᶠ[𝓝 t] deriv fun r ↦ w x r := by
      filter_upwards [hWt_time_ev] with s hs; simpa [timeDeriv_apply] using hs
    simpa [timeDeriv2_apply] using (hderiv_at.hasDerivAt).congr_of_eventuallyEq htd_eq
  have hx2 : HasDerivAt (fun y ↦ Wx y t) (spatialDeriv2 w x t) x := by
    have hderiv_at : DifferentiableAt ℝ (deriv fun z ↦ w z t) x :=
      (h_space_cd.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
    have hsd_eq : (fun y ↦ Wx y t) =ᶠ[𝓝 x] deriv fun z ↦ w z t := by
      filter_upwards [hWx_space_ev] with y hy; simpa [spatialDeriv_apply] using hy
    simpa [spatialDeriv2_apply] using (hderiv_at.hasDerivAt).congr_of_eventuallyEq hsd_eq
  have hfd1_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry w) p) (x, t) :=
    hhat2.fderiv_right (m := 1) (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry w)) (x, t) :=
    hfd1_cd.differentiableAt one_ne_zero
  have hsymm := hhat2.isSymmSndFDerivAt (by norm_num)
  have hWt_space : HasDerivAt (fun y ↦ Wt y t)
      (((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, t)) (1, 0)) (0, 1)) x := by
    have hcomp_x : Tendsto (fun y ↦ (y, t)) (𝓝 x) (𝓝 (x, t)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hclm := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
      (x, t) hfd_diff.hasFDerivAt)
    have hcurve : HasDerivAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
      HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x t)
    have hcomp := hclm.comp_hasDerivAt x hcurve
    have hfun : HasDerivAt (fun y : ℝ ↦ (fderiv ℝ (Function.uncurry w) (y, t)) (0, 1))
        (((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, t)) (1, 0)) (0, 1)) x := by
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hfun.congr_of_eventuallyEq (hcomp_x.eventually hWt_ev)
  have hWx_time : HasDerivAt (fun s ↦ Wx x s)
      (((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, t)) (0, 1)) (1, 0)) t := by
    have hcomp_t : Tendsto (fun s ↦ (x, s)) (𝓝 t) (𝓝 (x, t)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hclm := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
      (x, t) hfd_diff.hasFDerivAt)
    have hcurve : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
      HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t)
    have hcomp := hclm.comp_hasDerivAt t hcurve
    have hfun : HasDerivAt (fun s ↦ (fderiv ℝ (Function.uncurry w) (x, s)) (1, 0))
        (((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, t)) (0, 1)) (1, 0)) t := by
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hfun.congr_of_eventuallyEq (hcomp_t.eventually hWx_ev)
  have hmixed_eq :
      ((fderiv ℝ (fun y ↦ Wt y t) x) 1) =
        ((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, t)) (1, 0)) (0, 1) := by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hWt_space.hasFDerivAt.fderiv
  have hWx_time' : HasDerivAt (fun s ↦ Wx x s) ((fderiv ℝ (fun y ↦ Wt y t) x) 1) t := by
    rw [hmixed_eq, hsymm.eq (1, 0) (0, 1)]
    exact hWx_time
  have hWt_space' : HasDerivAt (fun y ↦ Wt y t) ((fderiv ℝ (fun y ↦ Wt y t) x) 1) x := by
    rw [hmixed_eq]
    exact hWt_space
  exact ⟨hWt_eq, hWx_eq, ht2, hx2, hWx_time', hWt_space'⟩

private lemma continuousOn_intervalIntegral_right {e : ℝ → ℝ → ℝ} {a b t₀ t₁ : ℝ}
    (hab : a ≤ b)
    (he : ContinuousOn (fun p : ℝ × ℝ ↦ e p.1 p.2) (Icc a b ×ˢ Icc t₀ t₁)) :
    ContinuousOn (fun t ↦ ∫ x in a..b, e x t) (Icc t₀ t₁) := by
  have h_unif : ∀ t ∈ Icc t₀ t₁, ContinuousWithinAt (fun s ↦ ∫ x in a..b, e x s) (Icc t₀ t₁) t := by
    intro t ht_mem
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hε' : 0 < ε / (b - a + 1) := by positivity
    have hcomp : IsCompact (Icc a b ×ˢ Icc t₀ t₁) := isCompact_Icc.prod isCompact_Icc
    have hunif := hcomp.uniformContinuousOn_of_continuous he
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / (b - a + 1)) hε'
    refine ⟨δ, hδ_pos, fun s hs_mem hs_dist ↦ ?_⟩
    have hint_s : IntervalIntegrable (fun x ↦ e x s) volume a b := by
      have hc : ContinuousOn (fun x ↦ e x s) (uIcc a b) := by
        rw [uIcc_of_le hab]
        exact he.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs_mem⟩
      exact hc.intervalIntegrable
    have hint_t : IntervalIntegrable (fun x ↦ e x t) volume a b := by
      have hc : ContinuousOn (fun x ↦ e x t) (uIcc a b) := by
        rw [uIcc_of_le hab]
        exact he.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht_mem⟩
      exact hc.intervalIntegrable
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_s hint_t]
    have hle : ‖∫ x in a..b, (e x s - e x t)‖ ≤ (ε / (b - a + 1)) * |b - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le hab] at hx
      have hx_mem : x ∈ Icc a b := Ioc_subset_Icc_self hx
      have hdist_prod : dist (x, s) (x, t) < δ := by
        simpa [Prod.dist_eq, Real.dist_eq] using hs_dist
      exact (hδ (x, s) ⟨hx_mem, hs_mem⟩ (x, t) ⟨hx_mem, ht_mem⟩ hdist_prod).le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hle
    calc |∫ x in a..b, (e x s - e x t)|
        ≤ (ε / (b - a + 1)) * (b - a) := hle
      _ < (ε / (b - a + 1)) * (b - a + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ ε (by positivity)
  exact h_unif

private lemma right_energy_step {b c τ T : ℝ} (hb : 0 < b) (hτ : 0 < τ)
    {w : ℝ → ℝ → ℝ}
    (hw1 : ContDiffOn ℝ 1 (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T))
    (hw2 : ContDiffOn ℝ 2 (Function.uncurry w) (Icc 0 b ×ˢ Ioo 0 T))
    (hbd_zero : ∀ t ∈ Ioo 0 T,
      (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (0, t)) (0, 1) *
        (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (0, t)) (1, 0) = 0)
    (hbd_b : ∀ t ∈ Ioo 0 T,
      (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (b, t)) (0, 1) *
        (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (b, t)) (1, 0) = 0)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀t₁ : t₀ < t₁) (ht₁T : t₁ < T)
    (hw_wave : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo t₀ t₁, timeDeriv2 w x t = c ^ 2 * spatialDeriv2 w x t)
    (hw_init : ∀ x ∈ Icc 0 b, w x t₀ = 0)
    (hWt_init : ∀ x ∈ Icc 0 b,
      (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (x, t₀)) (0, 1) = 0)
    (hWx_init : ∀ x ∈ Icc 0 b,
      (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (x, t₀)) (1, 0) = 0) :
    ∀ x ∈ Icc 0 b, w x t₁ = 0 := by
  let S : Set (ℝ × ℝ) := Icc 0 b ×ˢ Ico (-τ) T
  let Wt : ℝ → ℝ → ℝ := fun x t ↦ (fderivWithin ℝ (Function.uncurry w) S (x, t)) (0, 1)
  let Wx : ℝ → ℝ → ℝ := fun x t ↦ (fderivWithin ℝ (Function.uncurry w) S (x, t)) (1, 0)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hb).prod (uniqueDiffOn_Ico (-τ) T)
  have hfd_cont : ContinuousOn (fderivWithin ℝ (Function.uncurry w) S) S :=
    hw1.continuousOn_fderivWithin hS le_rfl
  have hWt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Wt p.1 p.2) S :=
    hfd_cont.clm_apply continuousOn_const
  have hWx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Wx p.1 p.2) S :=
    hfd_cont.clm_apply continuousOn_const
  let e : ℝ → ℝ → ℝ := fun x t ↦ Wt x t ^ 2 + c ^ 2 * Wx x t ^ 2
  have he_cont : ContinuousOn (fun p : ℝ × ℝ ↦ e p.1 p.2) S :=
    (hWt_cont.pow 2).add (continuousOn_const.mul (hWx_cont.pow 2))
  let E : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..b, e x t
  have hE_const : ∀ s₁ s₂, t₀ < s₁ → s₁ < s₂ → s₂ < t₁ → E s₂ = E s₁ := by
    intro s₁ s₂ hs₁ hs₁₂ hs₂
    have hE_diff : ∀ δ ∈ Ioo 0 (b / 2), ∀ t ∈ Icc s₁ s₂,
        HasDerivAt (fun s ↦ ∫ x in δ..(b - δ), e x s)
          (2 * c ^ 2 * (Wt (b - δ) t * Wx (b - δ) t - Wt δ t * Wx δ t)) t := by
      intro δ hδ t ht
      have hδ_lt : δ < b - δ := by linarith [hδ.1, hδ.2]
      have hsub_uIcc : uIcc δ (b - δ) ⊆ Ioo 0 b := by
        rw [uIcc_of_le hδ_lt.le]
        intro x hx
        exact ⟨hδ.1.trans_le hx.1, by linarith [hx.2, hδ.1]⟩
      let U : Set ℝ := Ioo t₀ t₁
      have hsub_U : U ⊆ Ioo 0 T := fun s hs ↦ ⟨ht₀.trans_lt hs.1, hs.2.trans ht₁T⟩
      have he_cont_loc : ContinuousOn (fun p : ℝ × ℝ ↦ e p.2 p.1) (U ×ˢ uIcc δ (b - δ)) :=
        he_cont.comp (continuousOn_snd.prodMk continuousOn_fst) fun p hp ↦
          ⟨Ioo_subset_Icc_self (hsub_uIcc hp.2), by linarith [hp.1.1, ht₀, hτ], hp.1.2.trans ht₁T⟩
      let de_dt : ℝ → ℝ → ℝ := fun s x ↦
        2 * Wt x s * timeDeriv2 w x s + 2 * c ^ 2 * Wx x s * ((fderiv ℝ (fun y ↦ Wt y s) x) 1)
      have h_mixed_eq : ∀ s ∈ U, ∀ x ∈ uIcc δ (b - δ),
          HasDerivAt (fun r ↦ e x r) (de_dt s x) s ∧
          HasDerivAt (fun y ↦ 2 * c ^ 2 * (Wt y s * Wx y s)) (de_dt s x) x := by
        intro s hs x hx
        obtain ⟨_, _, ht2, hx2, hWx_time, hWt_space⟩ :=
          wave_interior_identities hτ hw2 (hsub_uIcc hx) (hsub_U hs)
        have h1 : HasDerivAt (fun r ↦ Wt x r ^ 2) (2 * Wt x s * timeDeriv2 w x s) s := by
          have hpow := ht2.pow 2
          refine hpow.congr_deriv ?_
          change 2 * Wt x s ^ (2 - 1) * timeDeriv2 w x s = _
          ring
        have h2 : HasDerivAt (fun r ↦ c ^ 2 * Wx x r ^ 2)
            (2 * c ^ 2 * Wx x s * ((fderiv ℝ (fun y ↦ Wt y s) x) 1)) s := by
          have hpow := (hWx_time.pow 2).const_mul (c ^ 2)
          refine hpow.congr_deriv ?_
          ring
        have h3 : HasDerivAt (fun y ↦ 2 * c ^ 2 * (Wt y s * Wx y s)) (de_dt s x) x := by
          have hprod := (hWt_space.mul hx2).const_mul (2 * c ^ 2)
          refine hprod.congr_deriv ?_
          dsimp [de_dt]
          rw [hw_wave x (hsub_uIcc hx) s hs]
          ring
        exact ⟨h1.add h2, h3⟩
      let OpenRect : Set (ℝ × ℝ) := Ioo 0 b ×ˢ Ioo 0 T
      have hOR_open : IsOpen OpenRect := isOpen_Ioo.prod isOpen_Ioo
      have hOR_sub : OpenRect ⊆ Icc 0 b ×ˢ Ioo 0 T := fun p hp ↦ ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
      have hw2_open : ContDiffOn ℝ 2 (Function.uncurry w) OpenRect := hw2.mono hOR_sub
      have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry w)) OpenRect :=
        hw2_open.fderiv_of_isOpen hOR_open (by norm_num)
      have hsnd_cont : ContinuousOn (fderiv ℝ (fderiv ℝ (Function.uncurry w))) OpenRect :=
        hfd_c1.continuousOn_fderiv_of_isOpen hOR_open le_rfl
      have hde_eq_open : ∀ s ∈ U, ∀ x ∈ uIcc δ (b - δ),
          de_dt s x =
            2 * Wt x s * ((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, s)) (0, 1) (0, 1)) +
            2 * c ^ 2 * Wx x s *
              ((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, s)) (1, 0) (0, 1)) := by
        intro s hs x hx
        have hx_in : x ∈ Ioo 0 b := hsub_uIcc hx
        have hs_in : s ∈ Ioo 0 T := hsub_U hs
        have hmem_OR : (x, s) ∈ OpenRect := ⟨hx_in, hs_in⟩
        have hhat2 : ContDiffAt ℝ 2 (Function.uncurry w) (x, s) :=
          hw2_open.contDiffAt (hOR_open.mem_nhds hmem_OR)
        have hfd1_cd : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry w)) (x, s) :=
          hhat2.fderiv_right (m := 1) (by norm_num)
        have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry w)) (x, s) :=
          hfd1_cd.differentiableAt one_ne_zero
        have hfd_eq : ∀ᶠ p in 𝓝 (x, s),
            fderivWithin ℝ (Function.uncurry w) S p = fderiv ℝ (Function.uncurry w) p := by
          filter_upwards [hOR_open.mem_nhds hmem_OR] with p hp
          exact fderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2)
            (Ico_mem_nhds (by linarith [hp.2.1, hτ]) hp.2.2))
        have hWt_ev : (fun p : ℝ × ℝ ↦ Wt p.1 p.2) =ᶠ[𝓝 (x, s)]
            fun p : ℝ × ℝ ↦ (fderiv ℝ (Function.uncurry w) p) (0, 1) :=
          hfd_eq.mono fun p hp ↦ by simp [Wt, S, hp]
        have hWt_time : HasDerivAt (fun r ↦ Wt x r)
            (((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, s)) (0, 1)) (0, 1)) s := by
          have hcomp_t : Tendsto (fun r ↦ (x, r)) (𝓝 s) (𝓝 (x, s)) :=
            tendsto_const_nhds.prodMk_nhds tendsto_id
          have hclm := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
            (x, s) hfd_diff.hasFDerivAt
          have hcurve : HasDerivAt (fun r : ℝ ↦ (x, r)) ((0 : ℝ), (1 : ℝ)) s :=
            HasDerivAt.prodMk (hasDerivAt_const s x) (hasDerivAt_id s)
          have hcomp := hclm.comp_hasDerivAt s hcurve
          have hfun : HasDerivAt (fun r : ℝ ↦ (fderiv ℝ (Function.uncurry w) (x, r)) (0, 1))
              (((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, s)) (0, 1)) (0, 1)) s := by
            refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
          exact hfun.congr_of_eventuallyEq (hcomp_t.eventually hWt_ev)
        have hWt_space : HasDerivAt (fun y ↦ Wt y s)
            (((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, s)) (1, 0)) (0, 1)) x := by
          have hcomp_x : Tendsto (fun y ↦ (y, s)) (𝓝 x) (𝓝 (x, s)) :=
            tendsto_id.prodMk_nhds tendsto_const_nhds
          have hclm := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
            (x, s) hfd_diff.hasFDerivAt
          have hcurve : HasDerivAt (fun y : ℝ ↦ (y, s)) ((1 : ℝ), (0 : ℝ)) x :=
            HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x s)
          have hcomp := hclm.comp_hasDerivAt x hcurve
          have hfun : HasDerivAt (fun y : ℝ ↦ (fderiv ℝ (Function.uncurry w) (y, s)) (0, 1))
              (((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, s)) (1, 0)) (0, 1)) x := by
            refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
          exact hfun.congr_of_eventuallyEq (hcomp_x.eventually hWt_ev)
        obtain ⟨_, _, ht2, _, _, _⟩ := wave_interior_identities hτ hw2 hx_in hs_in
        have ht_eq : timeDeriv2 w x s =
            ((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, s)) (0, 1)) (0, 1) :=
          ht2.unique hWt_time
        have hx_eq : (fderiv ℝ (fun y ↦ Wt y s) x) 1 =
            ((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, s)) (1, 0)) (0, 1) := by
          simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hWt_space.hasFDerivAt.fderiv
        dsimp [de_dt]
        rw [ht_eq, hx_eq]
      let G : ℝ × ℝ → ℝ := fun p ↦
        2 * Wt p.2 p.1 * ((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (p.2, p.1)) (0, 1) (0, 1)) +
        2 * c ^ 2 * Wx p.2 p.1 *
          ((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (p.2, p.1)) (1, 0) (0, 1))
      have hG_cont : ContinuousOn G (U ×ˢ uIcc δ (b - δ)) := by
        have hswap : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1)) (U ×ˢ uIcc δ (b - δ)) OpenRect :=
          fun p hp ↦ ⟨hsub_uIcc hp.2, hsub_U hp.1⟩
        have hsub_S : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1)) (U ×ˢ uIcc δ (b - δ)) S :=
          fun p hp ↦ hOR_sub (hswap hp) |> fun h ↦ ⟨h.1, by linarith [h.2.1, hτ], h.2.2⟩
        have hsnd' : ContinuousOn
            (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry w)) (p.2, p.1))
            (U ×ˢ uIcc δ (b - δ)) :=
          hsnd_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hswap
        have h1 : ContinuousOn (fun p : ℝ × ℝ ↦
            2 * Wt p.2 p.1 * ((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (p.2, p.1)) (0, 1) (0, 1)))
            (U ×ˢ uIcc δ (b - δ)) :=
          (continuousOn_const.mul
            (hWt_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hsub_S)).mul
            ((hsnd'.clm_apply continuousOn_const).clm_apply continuousOn_const)
        have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
            2 * c ^ 2 * Wx p.2 p.1 *
              ((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (p.2, p.1)) (1, 0) (0, 1)))
            (U ×ˢ uIcc δ (b - δ)) :=
          (continuousOn_const.mul
            (hWx_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hsub_S)).mul
            ((hsnd'.clm_apply continuousOn_const).clm_apply continuousOn_const)
        exact h1.add h2
      have h_rad : 0 < min (t - t₀) (t₁ - t) :=
        lt_min (by linarith [ht.1, hs₁]) (by linarith [ht.2, hs₂])
      let r0 : ℝ := min (t - t₀) (t₁ - t) / 2
      have hr0_pos : 0 < r0 := half_pos h_rad
      have hbox_sub : Icc (t - r0) (t + r0) ⊆ U := fun s hs ↦
        ⟨by dsimp [r0] at hs; linarith [hs.1, min_le_left (t - t₀) (t₁ - t)],
         by dsimp [r0] at hs; linarith [hs.2, min_le_right (t - t₀) (t₁ - t)]⟩
      have hcomp_box : IsCompact (Icc (t - r0) (t + r0) ×ˢ uIcc δ (b - δ)) :=
        isCompact_Icc.prod isCompact_uIcc
      have hG_box : ContinuousOn G (Icc (t - r0) (t + r0) ×ˢ uIcc δ (b - δ)) :=
        hG_cont.mono (prod_mono hbox_sub subset_rfl)
      obtain ⟨M, hM⟩ := hcomp_box.bddAbove_image hG_box.norm
      let B : ℝ := max M 0
      have hB_bound : ∀ x ∈ uIcc δ (b - δ), ∀ s ∈ Ioo (t - r0) (t + r0), ‖de_dt s x‖ ≤ B := by
        intro x hx s hs
        have hs_U : s ∈ U := hbox_sub (Ioo_subset_Icc_self hs)
        rw [hde_eq_open s hs_U x hx]
        have hmem_im : ‖G (s, x)‖ ∈ (fun p ↦ ‖G p‖) '' (Icc (t - r0) (t + r0) ×ˢ uIcc δ (b - δ)) :=
          mem_image_of_mem _ ⟨Ioo_subset_Icc_self hs, hx⟩
        exact (hM hmem_im).trans (le_max_left M 0)
      have hF_meas : ∀ᶠ s in 𝓝 t,
          AEStronglyMeasurable (fun x ↦ e x s) (volume.restrict (uIoc δ (b - δ))) := by
        filter_upwards [Ioo_mem_nhds (sub_lt_self t hr0_pos) (lt_add_of_pos_right t hr0_pos)]
          with s hs
        have hc : ContinuousOn (fun x ↦ e x s) (uIcc δ (b - δ)) :=
          he_cont_loc.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx ↦ ⟨hbox_sub (Ioo_subset_Icc_self hs), hx⟩
        exact (hc.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      have hF_int : IntervalIntegrable (fun x ↦ e x t) volume δ (b - δ) :=
        (he_cont_loc.comp (continuousOn_const.prodMk continuousOn_id)
          fun x hx ↦ ⟨⟨hs₁.trans_le ht.1, ht.2.trans_lt hs₂⟩, hx⟩).intervalIntegrable
      have hF'_meas : AEStronglyMeasurable (fun x ↦ de_dt t x)
          (volume.restrict (uIoc δ (b - δ))) := by
        have hcG : ContinuousOn (fun x ↦ G (t, x)) (uIcc δ (b - δ)) :=
          hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx ↦ ⟨⟨hs₁.trans_le ht.1, ht.2.trans_lt hs₂⟩, hx⟩
        have heq_t : EqOn (fun x ↦ G (t, x)) (fun x ↦ de_dt t x) (uIcc δ (b - δ)) := by
          intro x hx; exact (hde_eq_open t ⟨hs₁.trans_le ht.1, ht.2.trans_lt hs₂⟩ x hx).symm
        exact ((hcG.congr heq_t.symm).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun s x ↦ e x s) (F' := de_dt) (bound := fun _ ↦ B)
        (Ioo_mem_nhds (sub_lt_self t hr0_pos) (lt_add_of_pos_right t hr0_pos))
        hF_meas hF_int hF'_meas
        (Eventually.of_forall fun x hx s hs ↦ hB_bound x (uIoc_subset_uIcc hx) s hs)
        intervalIntegrable_const
        (Eventually.of_forall fun x hx s hs ↦
          (h_mixed_eq s (hbox_sub (Ioo_subset_Icc_self hs)) x (uIoc_subset_uIcc hx)).1)
      have hftc : (∫ x in δ..(b - δ), de_dt t x) =
          2 * c ^ 2 * (Wt (b - δ) t * Wx (b - δ) t - Wt δ t * Wx δ t) := by
        have hderiv_x : ∀ x ∈ uIcc δ (b - δ),
            HasDerivAt (fun y ↦ 2 * c ^ 2 * (Wt y t * Wx y t)) (de_dt t x) x :=
          fun x hx ↦ (h_mixed_eq t ⟨hs₁.trans_le ht.1, ht.2.trans_lt hs₂⟩ x hx).2
        have hint_x : IntervalIntegrable (de_dt t) volume δ (b - δ) := hdiff_int.1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_x hint_x]
        ring
      simpa only [hftc] using hdiff_int.2
    have hEδ_diff : ∀ δ ∈ Ioo 0 (b / 2),
        (∫ x in δ..(b - δ), e x s₂) - (∫ x in δ..(b - δ), e x s₁) =
          ∫ t in s₁..s₂, 2 * c ^ 2 * (Wt (b - δ) t * Wx (b - δ) t - Wt δ t * Wx δ t) := by
      intro δ hδ
      have h_cont_g : ContinuousOn
          (fun t ↦ 2 * c ^ 2 * (Wt (b - δ) t * Wx (b - δ) t - Wt δ t * Wx δ t)) (uIcc s₁ s₂) := by
        rw [uIcc_of_le hs₁₂.le]
        have hm1 : MapsTo (fun t ↦ (b - δ, t)) (Icc s₁ s₂) S := fun t ht ↦
          ⟨⟨by linarith [hδ.2], by linarith [hδ.1]⟩,
           by linarith [ht.1, hs₁, ht₀, hτ], ht.2.trans_lt (hs₂.trans ht₁T)⟩
        have hm2 : MapsTo (fun t ↦ (δ, t)) (Icc s₁ s₂) S := fun t ht ↦
          ⟨⟨hδ.1.le, by linarith [hδ.2]⟩,
           by linarith [ht.1, hs₁, ht₀, hτ], ht.2.trans_lt (hs₂.trans ht₁T)⟩
        exact continuousOn_const.mul
          (((hWt_cont.comp (continuousOn_const.prodMk continuousOn_id) hm1).mul
            (hWx_cont.comp (continuousOn_const.prodMk continuousOn_id) hm1)).sub
           ((hWt_cont.comp (continuousOn_const.prodMk continuousOn_id) hm2).mul
            (hWx_cont.comp (continuousOn_const.prodMk continuousOn_id) hm2)))
      have h_deriv : ∀ t ∈ uIcc s₁ s₂,
          HasDerivAt (fun s ↦ ∫ x in δ..(b - δ), e x s)
            (2 * c ^ 2 * (Wt (b - δ) t * Wx (b - δ) t - Wt δ t * Wx δ t)) t := by
        rw [uIcc_of_le hs₁₂.le]
        exact hE_diff δ hδ
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
        h_cont_g.intervalIntegrable).symm
    have h_lhs_tend : Tendsto
        (fun δ : ℝ ↦ (∫ x in δ..(b - δ), e x s₂) - (∫ x in δ..(b - δ), e x s₁))
        (𝓝[>] 0) (𝓝 (E s₂ - E s₁)) := by
      have h_slice_tend : ∀ s ∈ Icc t₀ t₁,
          Tendsto (fun δ : ℝ ↦ ∫ x in δ..(b - δ), e x s) (𝓝[>] 0) (𝓝 (E s)) := by
        intro s hs
        have hc_s : ContinuousOn (fun x ↦ e x s) (Icc 0 b) :=
          he_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
            ⟨hx, by linarith [hs.1, ht₀, hτ], hs.2.trans_lt ht₁T⟩
        obtain ⟨M_s, hM_s⟩ := isCompact_Icc.bddAbove_image hc_s.norm
        let B_s : ℝ := max M_s 0
        have hB_s : ∀ x ∈ Icc 0 b, |e x s| ≤ B_s := fun x hx ↦
          (hM_s (mem_image_of_mem _ hx)).trans (le_max_left M_s 0)
        have hdiff_bound : ∀ δ ∈ Ioo 0 (b / 2),
            |(∫ x in δ..(b - δ), e x s) - E s| ≤ 2 * B_s * δ := by
          intro δ hδ
          have hδ_lt : δ < b - δ := by linarith [hδ.1, hδ.2]
          have hint_0δ : IntervalIntegrable (fun x ↦ e x s) volume 0 δ := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le hδ.1.le]
            exact (hc_s.mono (Icc_subset_Icc le_rfl (by linarith [hδ.2]))).integrableOn_Icc
          have hint_δbδ : IntervalIntegrable (fun x ↦ e x s) volume δ (b - δ) := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le hδ_lt.le]
            exact (hc_s.mono (Icc_subset_Icc hδ.1.le (by linarith [hδ.1]))).integrableOn_Icc
          have hint_bδb : IntervalIntegrable (fun x ↦ e x s) volume (b - δ) b := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hδ.1])]
            exact (hc_s.mono (Icc_subset_Icc (by linarith [hδ.2]) le_rfl)).integrableOn_Icc
          have hint_0bδ : IntervalIntegrable (fun x ↦ e x s) volume 0 (b - δ) :=
            hint_0δ.trans hint_δbδ
          have hsplit : ((∫ x in (0 : ℝ)..δ, e x s) + (∫ x in δ..(b - δ), e x s)) +
              (∫ x in (b - δ)..b, e x s) = E s := by
            dsimp [E]
            rw [intervalIntegral.integral_add_adjacent_intervals hint_0δ hint_δbδ,
              intervalIntegral.integral_add_adjacent_intervals hint_0bδ hint_bδb]
          have hsub_eq : (∫ x in δ..(b - δ), e x s) - E s =
              -((∫ x in (0 : ℝ)..δ, e x s) + (∫ x in (b - δ)..b, e x s)) := by linarith
          rw [hsub_eq, abs_neg]
          have h1 : ‖∫ x in (0 : ℝ)..δ, e x s‖ ≤ B_s * |δ - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
            rw [uIoc_of_le hδ.1.le] at hx
            exact hB_s x ⟨hx.1.le, hx.2.trans (by linarith [hδ.2])⟩
          have h2 : ‖∫ x in (b - δ)..b, e x s‖ ≤ B_s * |b - (b - δ)| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
            rw [uIoc_of_le (by linarith [hδ.1] : b - δ ≤ b)] at hx
            exact hB_s x ⟨(by linarith [hδ.2, hx.1] : 0 ≤ x), hx.2⟩
          rw [Real.norm_eq_abs, sub_zero, abs_of_pos hδ.1] at h1
          rw [Real.norm_eq_abs, show b - (b - δ) = δ by ring, abs_of_pos hδ.1] at h2
          calc |(∫ x in (0 : ℝ)..δ, e x s) + (∫ x in (b - δ)..b, e x s)|
              ≤ |∫ x in (0 : ℝ)..δ, e x s| + |∫ x in (b - δ)..b, e x s| := abs_add_le _ _
            _ ≤ B_s * δ + B_s * δ := add_le_add h1 h2
            _ = 2 * B_s * δ := by ring
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        refine ⟨min (b / 2) (ε / (2 * B_s + 1)), lt_min (half_pos hb) (by positivity),
          fun δ hδ_gt hδ_dist ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_gt] at hδ_dist
        have hδ_mem : δ ∈ Ioo 0 (b / 2) := ⟨hδ_gt, hδ_dist.trans_le (min_le_left _ _)⟩
        have hbd := hdiff_bound δ hδ_mem
        have hB0 : 0 ≤ B_s := le_max_right M_s 0
        have hlt : δ < ε / (2 * B_s + 1) := hδ_dist.trans_le (min_le_right _ _)
        calc dist (∫ x in δ..(b - δ), e x s) (E s)
            = |(∫ x in δ..(b - δ), e x s) - E s| := Real.dist_eq _ _
          _ ≤ 2 * B_s * δ := hbd
          _ ≤ (2 * B_s + 1) * δ := by
              have hle1 : 2 * B_s ≤ 2 * B_s + 1 := by linarith
              exact mul_le_mul_of_nonneg_right hle1 hδ_gt.le
          _ < (2 * B_s + 1) * (ε / (2 * B_s + 1)) := by
              exact mul_lt_mul_of_pos_left hlt (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      exact (h_slice_tend s₂ ⟨(hs₁.trans hs₁₂).le, hs₂.le⟩).sub
        (h_slice_tend s₁ ⟨hs₁.le, (hs₁₂.trans hs₂).le⟩)
    have h_rhs_tend : Tendsto
        (fun δ : ℝ ↦ ∫ t in s₁..s₂, 2 * c ^ 2 * (Wt (b - δ) t * Wx (b - δ) t - Wt δ t * Wx δ t))
        (𝓝[>] 0) (𝓝 0) := by
      let Φ : ℝ → ℝ → ℝ := fun δ t ↦ 2 * c ^ 2 * (Wt (b - δ) t * Wx (b - δ) t - Wt δ t * Wx δ t)
      have hK_t : Icc s₁ s₂ ⊆ Ioo 0 T := fun t ht ↦
        ⟨ht₀.trans_lt (hs₁.trans_le ht.1), ht.2.trans_lt (hs₂.trans ht₁T)⟩
      have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Icc 0 (b / 2) ×ˢ Icc s₁ s₂) := by
        have hm1 : MapsTo (fun p : ℝ × ℝ ↦ (b - p.1, p.2)) (Icc 0 (b / 2) ×ˢ Icc s₁ s₂) S :=
          fun p hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
            by linarith [(hK_t hp.2).1, hτ], (hK_t hp.2).2⟩
        have hm2 : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2)) (Icc 0 (b / 2) ×ˢ Icc s₁ s₂) S :=
          fun p hp ↦ ⟨⟨hp.1.1, by linarith [hp.1.2]⟩,
            by linarith [(hK_t hp.2).1, hτ], (hK_t hp.2).2⟩
        have hWtb :=
          hWt_cont.comp ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd) hm1
        have hWxb :=
          hWx_cont.comp ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd) hm1
        have hWt0 := hWt_cont.comp (continuousOn_fst.prodMk continuousOn_snd) hm2
        have hWx0 := hWx_cont.comp (continuousOn_fst.prodMk continuousOn_snd) hm2
        exact continuousOn_const.mul ((hWtb.mul hWxb).sub (hWt0.mul hWx0))
      have hΦ_zero : ∀ t ∈ Icc s₁ s₂, Φ 0 t = 0 := fun t ht ↦ by
        dsimp [Φ]
        rw [sub_zero, hbd_b t (hK_t ht), hbd_zero t (hK_t ht), sub_self, mul_zero]
      have hI_cont : ContinuousOn (fun δ : ℝ ↦ ∫ t in s₁..s₂, Φ δ t) (Icc 0 (b / 2)) :=
        continuousOn_intervalIntegral_right hs₁₂.le
          (hΦ_cont.comp (continuousOn_snd.prodMk continuousOn_fst)
            fun p hp ↦ ⟨hp.2, hp.1⟩)
      have h_lim_Icc : Tendsto (fun δ : ℝ ↦ ∫ t in s₁..s₂, Φ δ t) (𝓝[Icc 0 (b / 2)] 0)
          (𝓝 (∫ t in s₁..s₂, Φ 0 t)) :=
        hI_cont 0 ⟨le_rfl, (half_pos hb).le⟩
      have h_int_zero : (∫ t in s₁..s₂, Φ 0 t) = 0 := by
        rw [intervalIntegral.integral_of_le hs₁₂.le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hΦ_zero t (Ioc_subset_Icc_self ht)
      rw [h_int_zero] at h_lim_Icc
      have h_nhds_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (b / 2)] 0 := by
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsGT (half_pos hb)] with δ hδ
        exact ⟨hδ.1.le, hδ.2.le⟩
      exact h_lim_Icc.mono_left h_nhds_le
    have hE_ev_eq :
        (fun δ : ℝ ↦ (∫ x in δ..(b - δ), e x s₂) - (∫ x in δ..(b - δ), e x s₁)) =ᶠ[𝓝[>] 0]
        fun δ : ℝ ↦ ∫ t in s₁..s₂, 2 * c ^ 2 * (Wt (b - δ) t * Wx (b - δ) t - Wt δ t * Wx δ t) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hb)] with δ hδ using hEδ_diff δ hδ
    have hlim_eq := tendsto_nhds_unique (h_lhs_tend.congr' hE_ev_eq) h_rhs_tend
    linarith
  have hE_cont : ContinuousOn E (Icc t₀ t₁) :=
    continuousOn_intervalIntegral_right hb.le
      (he_cont.mono fun p hp ↦ ⟨hp.1, by linarith [hp.2.1, ht₀, hτ], hp.2.2.trans_lt ht₁T⟩)
  have hE_eq_zero : ∀ t ∈ Icc t₀ t₁, E t = 0 := by
    have hE_t0 : E t₀ = 0 := by
      dsimp [E]
      rw [intervalIntegral.integral_of_le hb.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx_mem : x ∈ Icc 0 b := Ioc_subset_Icc_self hx
      simp [e, Wt, Wx, S, hWt_init x hx_mem, hWx_init x hx_mem]
    have hE_const_Ioo : ∀ s ∈ Ioo t₀ t₁, E s = E ((t₀ + t₁) / 2) := by
      intro s hs
      let m : ℝ := (t₀ + t₁) / 2
      have hm : m ∈ Ioo t₀ t₁ := by
        dsimp [m]
        constructor <;> linarith [ht₀t₁]
      rcases lt_trichotomy s m with hlt | rfl | hgt
      · exact (hE_const s m hs.1 hlt hm.2).symm
      · rfl
      · exact hE_const m s hm.1 hgt hs.2
    have hE_Icc : ∀ t ∈ Icc t₀ t₁, E t = E ((t₀ + t₁) / 2) := by
      intro t ht
      have ht_cl : t ∈ closure (Ioo t₀ t₁) := by
        rw [closure_Ioo ht₀t₁.ne]
        exact ht
      have h_lim_m : Tendsto E (𝓝[Ioo t₀ t₁] t) (𝓝 (E ((t₀ + t₁) / 2))) :=
        tendsto_const_nhds.congr'
          (eventually_mem_nhdsWithin.mono fun s hs ↦ (hE_const_Ioo s hs).symm)
      have h_lim_t : Tendsto E (𝓝[Ioo t₀ t₁] t) (𝓝 (E t)) :=
        (hE_cont t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)
      have hne_t : (𝓝[Ioo t₀ t₁] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht_cl
      exact tendsto_nhds_unique h_lim_t h_lim_m
    intro t ht
    rw [hE_Icc t ht, ← hE_Icc t₀ (left_mem_Icc.mpr ht₀t₁.le), hE_t0]
  have hWt_zero : ∀ x ∈ Icc 0 b, ∀ t ∈ Icc t₀ t₁, Wt x t = 0 := by
    intro x hx t ht
    have hmaps_t : MapsTo (fun y : ℝ ↦ (y, t)) (Icc 0 b) S :=
      fun y hy ↦ ⟨hy, by linarith [ht.1, ht₀, hτ], ht.2.trans_lt ht₁T⟩
    have hWt_slice : ContinuousOn (fun y ↦ Wt y t) (Icc 0 b) :=
      hWt_cont.comp (continuousOn_id.prodMk continuousOn_const) hmaps_t
    have hWx_slice : ContinuousOn (fun y ↦ Wx y t) (Icc 0 b) :=
      hWx_cont.comp (continuousOn_id.prodMk continuousOn_const) hmaps_t
    have he_slice : ContinuousOn (fun y ↦ e y t) (Icc 0 b) :=
      (hWt_slice.pow 2).add (continuousOn_const.mul (hWx_slice.pow 2))
    have he_nonneg : ∀ y ∈ Icc 0 b, 0 ≤ e y t := fun y _ ↦ by dsimp [e]; positivity
    have he_int : IntervalIntegrable (fun y ↦ e y t) volume 0 b :=
      (uIcc_of_le hb.le ▸ he_slice).intervalIntegrable
    have hae : (fun y ↦ e y t) =ᵐ[volume.restrict (Ioc 0 b)] 0 := by
      have h0 : ∫ y in (0 : ℝ)..b, e y t = 0 := hE_eq_zero t ht
      have hnn : ∀ᵐ y ∂volume.restrict (Ioc 0 b), 0 ≤ e y t := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun y hy ↦ he_nonneg y (Ioc_subset_Icc_self hy)
      exact (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hb.le hnn he_int).mp h0
    have h_eqOn : EqOn (fun y ↦ e y t) 0 (Icc 0 b) := by
      intro y hy
      have h_cl : y ∈ closure (Ioo 0 b) := by rw [closure_Ioo hb.ne]; exact hy
      have hIoo_ae : ∀ᶠ z in ae (volume.restrict (Ioo 0 b)), e z t = 0 := by
        have h_res : volume.restrict (Ioo 0 b) ≤ volume.restrict (Ioc 0 b) :=
          Measure.restrict_mono Ioo_subset_Ioc_self le_rfl
        exact ae_mono h_res hae
      by_contra hne
      have hpos : 0 < e y t := lt_of_le_of_ne (he_nonneg y hy) (Ne.symm hne)
      have hc_at : ContinuousWithinAt (fun z ↦ e z t) (Icc 0 b) y := he_slice y hy
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp hc_at (e y t / 2) (half_pos hpos)
      have h_open_inter : (Ioo 0 b ∩ Metric.ball y r).Nonempty :=
        (Metric.mem_closure_iff.mp h_cl r hr_pos).imp fun z hz ↦
          ⟨hz.1, by simpa [Metric.mem_ball, dist_comm] using hz.2⟩
      have hmeas_pos : 0 < volume (Ioo 0 b ∩ Metric.ball y r) :=
        (isOpen_Ioo.inter Metric.isOpen_ball).measure_pos volume h_open_inter
      have h_exists : ∃ z ∈ Ioo 0 b ∩ Metric.ball y r, e z t = 0 := by
        have h_ae_mem : ∀ᵐ z ∂volume, z ∈ Ioo 0 b → e z t = 0 :=
          (ae_restrict_iff' measurableSet_Ioo).mp hIoo_ae
        by_contra h_none
        push Not at h_none
        have h_null : volume (Ioo 0 b ∩ Metric.ball y r) = 0 := by
          refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp h_ae_mem)
          exact fun h_imp ↦ h_none z hz (h_imp hz.1)
        exact hmeas_pos.ne' h_null
      obtain ⟨z, hz_mem, hz_eq⟩ := h_exists
      have hdist := hr (Ioo_subset_Icc_self hz_mem.1) hz_mem.2
      rw [hz_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos] at hdist
      linarith
    have he_zero : e x t = 0 := h_eqOn hx
    dsimp [e] at he_zero
    have hsq : Wt x t ^ 2 = 0 := by nlinarith [sq_nonneg (Wx x t), sq_nonneg c]
    exact sq_eq_zero_iff.mp hsq
  intro x hx
  have hfd_zero : ∀ t ∈ Icc t₀ t₁, fderivWithin ℝ (fun s ↦ w x s) (Icc t₀ t₁) t = 0 := by
    intro t ht
    have htS : t ∈ Ico (-τ) T := ⟨by linarith [ht.1, ht₀, hτ], ht.2.trans_lt ht₁T⟩
    have hf : HasFDerivWithinAt (Function.uncurry w)
        (fderivWithin ℝ (Function.uncurry w) S (x, t)) S (x, t) :=
      ((hw1 (x, t) ⟨hx, htS⟩).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hcurve : HasDerivWithinAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) (Icc t₀ t₁) t :=
      (hasDerivWithinAt_const t (Icc t₀ t₁) x).prodMk (hasDerivWithinAt_id t (Icc t₀ t₁))
    have hmaps_S : MapsTo (fun s : ℝ ↦ (x, s)) (Icc t₀ t₁) S :=
      fun s hs ↦ ⟨hx, by linarith [hs.1, ht₀, hτ], hs.2.trans_lt ht₁T⟩
    have hline : HasDerivWithinAt (fun s ↦ w x s) (Wt x t) (Icc t₀ t₁) t :=
      HasDerivWithinAt.congr (hf.comp_hasDerivWithinAt t hcurve hmaps_S) (fun _ _ ↦ rfl) rfl
    rw [hWt_zero x hx t ht] at hline
    rw [hline.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ht₀t₁ t ht)]
    ext; simp
  have hdiff_on : DifferentiableOn ℝ (fun s ↦ w x s) (Icc t₀ t₁) := by
    intro t ht
    have htS : t ∈ Ico (-τ) T := ⟨by linarith [ht.1, ht₀, hτ], ht.2.trans_lt ht₁T⟩
    have hf : HasFDerivWithinAt (Function.uncurry w)
        (fderivWithin ℝ (Function.uncurry w) S (x, t)) S (x, t) :=
      ((hw1 (x, t) ⟨hx, htS⟩).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hcurve : HasDerivWithinAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) (Icc t₀ t₁) t :=
      (hasDerivWithinAt_const t (Icc t₀ t₁) x).prodMk (hasDerivWithinAt_id t (Icc t₀ t₁))
    have hmaps_S : MapsTo (fun s : ℝ ↦ (x, s)) (Icc t₀ t₁) S :=
      fun s hs ↦ ⟨hx, by linarith [hs.1, ht₀, hτ], hs.2.trans_lt ht₁T⟩
    exact (HasDerivWithinAt.congr (hf.comp_hasDerivWithinAt t hcurve hmaps_S)
      (fun _ _ ↦ rfl) rfl).differentiableWithinAt
  have hconst := (convex_Icc t₀ t₁).is_const_of_fderivWithin_eq_zero hdiff_on hfd_zero
    (right_mem_Icc.mpr ht₀t₁.le) (left_mem_Icc.mpr ht₀t₁.le)
  exact hconst.trans (hw_init x hx)

private lemma right_uniqueness_core {b c lam τ T : ℝ} (hb : 0 < b) (hτ : 0 < τ)
    {w : ℝ → ℝ → ℝ}
    (hw1 : ContDiffOn ℝ 1 (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T))
    (hw2 : ContDiffOn ℝ 2 (Function.uncurry w) (Icc 0 b ×ˢ Ioo 0 T))
    (hw_pde : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ w x t = 0)
    (hw_hist : ∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, w x t = 0)
    (hw_vel : ∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ w x s) (Ico (-τ) T) t = 0)
    (hw_b : ∀ t ∈ Ioo 0 T, w b t = 0)
    (hbd_zero : ∀ t ∈ Ioo 0 T,
      (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (0, t)) (0, 1) *
        (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (0, t)) (1, 0) = 0) :
    ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, w x t = 0 := by
  by_cases hT : T ≤ 0
  · intro x hx t ht
    exact hw_hist x hx t ⟨ht.1, ht.2.le.trans hT⟩
  push Not at hT
  let S : Set (ℝ × ℝ) := Icc 0 b ×ˢ Ico (-τ) T
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hb).prod (uniqueDiffOn_Ico (-τ) T)
  have hfd_cont : ContinuousOn (fderivWithin ℝ (Function.uncurry w) S) S :=
    hw1.continuousOn_fderivWithin hS le_rfl
  have hbd_b : ∀ t ∈ Ioo 0 T,
      (fderivWithin ℝ (Function.uncurry w) S (b, t)) (0, 1) *
        (fderivWithin ℝ (Function.uncurry w) S (b, t)) (1, 0) = 0 := by
    intro t ht
    have h0 : (fderivWithin ℝ (Function.uncurry w) S (b, t)) (0, 1) = 0 :=
      fderivWithin_prod_left_zero_of_const hw1 (right_mem_Icc.mpr hb.le) hw_b (by linarith [hτ]) ht
    rw [h0, zero_mul]
  have hind : ∀ n : ℕ, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, t ≤ (n : ℝ) * τ → w x t = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx t ht htle
      rw [Nat.cast_zero, zero_mul] at htle
      exact hw_hist x hx t ⟨ht.1, htle⟩
    | succ n ih =>
      intro x hx t ht htle
      let t₀ : ℝ := (n : ℝ) * τ
      rcases le_or_gt t t₀ with hle | hgt
      · exact ih x hx t ht hle
      have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg n) hτ.le
      have h_wave : ∀ y ∈ Ioo 0 b, ∀ s ∈ Ioo t₀ t,
          timeDeriv2 w y s = c ^ 2 * spatialDeriv2 w y s := by
        intro y hy s hs
        have hsT : s ∈ Ioo 0 T := ⟨ht₀_nn.trans_lt hs.1, hs.2.trans ht.2⟩
        have hsd_mem : s - τ ∈ Ico (-τ) T :=
          ⟨by linarith [hsT.1], by linarith [hsT.2]⟩
        have hsd_le : s - τ ≤ (n : ℝ) * τ := by
          have hcast : ((n + 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ + τ := by push_cast; ring
          linarith [hs.2, htle, hcast]
        have hdelay : w y (s - τ) = 0 := ih y (Ioo_subset_Icc_self hy) (s - τ) hsd_mem hsd_le
        have hpde := hw_pde y hy s hsT
        rw [hyperbolicDelayOp_apply, hdelay, mul_zero, sub_zero] at hpde
        linarith
      have h_init : ∀ y ∈ Icc 0 b, w y t₀ = 0 := fun y hy ↦
        ih y hy t₀ ⟨by linarith [hτ, ht₀_nn], hgt.trans ht.2⟩ le_rfl
      have hWt_init : ∀ y ∈ Icc 0 b,
          (fderivWithin ℝ (Function.uncurry w) S (y, t₀)) (0, 1) = 0 := by
        intro y hy
        rcases eq_or_lt_of_le ht₀_nn with h0 | hpos
        · have ht₀_eq : t₀ = 0 := h0.symm
          rw [ht₀_eq]
          rw [fderivWithin_prod_eq_derivWithin_time hw1 hy ⟨by linarith [hτ], hT⟩]
          exact hw_vel y hy 0 ⟨by linarith [hτ], le_rfl⟩
        · have h_cont_y : ContinuousWithinAt
              (fun s ↦ (fderivWithin ℝ (Function.uncurry w) S (y, s)) (0, 1)) (Ioo (-τ) t₀) t₀ := by
            have ht₀S : t₀ ∈ Ico (-τ) T := ⟨by linarith [hτ, hpos], hgt.trans ht.2⟩
            have hc0 : ContinuousWithinAt
                (fun p : ℝ × ℝ ↦ (fderivWithin ℝ (Function.uncurry w) S p) (0, 1)) S (y, t₀) :=
              (hfd_cont.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))) (y, t₀) ⟨hy, ht₀S⟩
            refine hc0.comp
              (ContinuousWithinAt.prodMk continuousWithinAt_const continuousWithinAt_id) ?_
            intro s hs
            exact ⟨hy, hs.1.le, hs.2.trans (hgt.trans ht.2)⟩
          have h_zero_below : ∀ s ∈ Ioo (-τ) t₀,
              (fderivWithin ℝ (Function.uncurry w) S (y, s)) (0, 1) = 0 := by
            intro s hs
            have hsS : s ∈ Ico (-τ) T := ⟨hs.1.le, hs.2.trans (hgt.trans ht.2)⟩
            rw [fderivWithin_prod_eq_derivWithin_time hw1 hy hsS]
            have h_eq : EqOn (fun r ↦ w y r) 0 (Ioo (-τ) t₀) := fun r hr ↦
              ih y hy r ⟨hr.1.le, hr.2.trans (hgt.trans ht.2)⟩ hr.2.le
            have hdw : HasDerivAt (fun r ↦ w y r) 0 s := by
              refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
              filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using h_eq hr
            exact (hdw.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ico (-τ) T s hsS)
          have hne_Ioo : (𝓝[Ioo (-τ) t₀] t₀).NeBot := by
            refine mem_closure_iff_nhdsWithin_neBot.mp ?_
            rw [closure_Ioo (by linarith [hτ, hpos] : -τ ≠ t₀)]
            exact right_mem_Icc.mpr (by linarith [hτ, hpos])
          have hlim_zero : Tendsto
              (fun s ↦ (fderivWithin ℝ (Function.uncurry w) S (y, s)) (0, 1))
              (𝓝[Ioo (-τ) t₀] t₀) (𝓝 0) :=
            tendsto_const_nhds.congr'
              (eventually_mem_nhdsWithin.mono fun s hs ↦ (h_zero_below s hs).symm)
          exact tendsto_nhds_unique h_cont_y hlim_zero
      have hWx_init : ∀ y ∈ Icc 0 b,
          (fderivWithin ℝ (Function.uncurry w) S (y, t₀)) (1, 0) = 0 := by
        intro y hy
        have h_eq : EqOn (fun z ↦ w z t₀) 0 (Icc 0 b) := fun z hz ↦ h_init z hz
        have hzero : HasDerivWithinAt (fun z ↦ w z t₀) 0 (Icc 0 b) y :=
          (hasDerivWithinAt_const y (Icc 0 b) (0 : ℝ)).congr h_eq (h_init y hy)
        rw [fderivWithin_prod_eq_boundarySpatialDeriv hb hw1 hy
          ⟨by linarith [hτ, ht₀_nn], hgt.trans ht.2⟩, boundarySpatialDeriv_apply]
        exact hzero.derivWithin (uniqueDiffOn_Icc hb y hy)
      exact right_energy_step hb hτ hw1 hw2 hbd_zero hbd_b ht₀_nn hgt ht.2
        h_wave h_init hWt_init hWx_init x hx
  intro x hx t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
  exact hind n x hx t ht (by linarith [(div_lt_iff₀ hτ).mp hn])

private theorem hyperbolic_dirichlet_right_zero {b c lam τ T : ℝ}
    (hb : 0 < b) (hτ : 0 < τ) {w : ℝ → ℝ → ℝ}
    (hw : IsHyperbolicDirichletRightSol b c lam τ T 0 w) :
    ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, w x t = 0 := by
  rcases (isHyperbolicDirichletRightSol_iff b c lam τ T 0 w).mp hw with
    ⟨hw1, hw2, hpde, hhist, hvel, hout, hzero⟩
  have hbd_zero : ∀ t ∈ Ioo 0 T,
      (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (0, t)) (0, 1) *
        (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (0, t)) (1, 0) = 0 := by
    intro t ht
    have h0 : (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (0, t)) (0, 1) = 0 :=
      fderivWithin_prod_left_zero_of_const hw1 (left_mem_Icc.mpr hb.le)
        (fun s hs ↦ by simp [hzero s hs]) (by linarith [hτ]) ht
    rw [h0, zero_mul]
  exact right_uniqueness_core hb hτ hw1 hw2 hpde hhist hvel hout hbd_zero

private theorem hyperbolic_neumann_right_zero {b c lam τ T : ℝ}
    (hb : 0 < b) (hτ : 0 < τ) {w : ℝ → ℝ → ℝ}
    (hw : IsHyperbolicNeumannRightSol b c lam τ T 0 w) :
    ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, w x t = 0 := by
  rcases (isHyperbolicNeumannRightSol_iff b c lam τ T 0 w).mp hw with
    ⟨hw1, hw2, hpde, hhist, hvel, houter, hflux⟩
  have hbd_zero : ∀ t ∈ Ioo 0 T,
      (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (0, t)) (0, 1) *
        (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (0, t)) (1, 0) = 0 := by
    intro t ht
    have htS : t ∈ Ico (-τ) T := ⟨by linarith [ht.1, hτ], ht.2⟩
    have h1 : (fderivWithin ℝ (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T) (0, t)) (1, 0) = 0 := by
      rw [fderivWithin_prod_eq_boundarySpatialDeriv hb hw1 (left_mem_Icc.mpr hb.le) htS,
        hflux t ht, Pi.zero_apply]
    rw [h1, mul_zero]
  exact right_uniqueness_core hb hτ hw1 hw2 hpde hhist hvel houter hbd_zero

private lemma isHyperbolicDirichletRightSol_sub {b c lam τ T : ℝ} {h_int : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsHyperbolicDirichletRightSol b c lam τ T h_int u₁)
    (hu₂ : IsHyperbolicDirichletRightSol b c lam τ T h_int u₂) :
    IsHyperbolicDirichletRightSol b c lam τ T 0 (fun x t ↦ u₁ x t - u₂ x t) := by
  rcases (isHyperbolicDirichletRightSol_iff b c lam τ T h_int u₁).mp hu₁ with
    ⟨hc1₁, hc2₁, hpde₁, hhist₁, hvel₁, hout₁, hint₁⟩
  rcases (isHyperbolicDirichletRightSol_iff b c lam τ T h_int u₂).mp hu₂ with
    ⟨hc1₂, hc2₂, hpde₂, hhist₂, hvel₂, hout₂, hint₂⟩
  refine (isHyperbolicDirichletRightSol_iff b c lam τ T 0 _).mpr
    ⟨hc1₁.sub hc1₂, hc2₁.sub hc2₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    have hmem : Icc 0 b ×ˢ Ioo 0 T ∈ 𝓝 (x, t) :=
      prod_mem_nhds (Icc_mem_nhds hx.1 hx.2) (Ioo_mem_nhds ht.1 ht.2)
    have h1 := hc2₁.contDiffAt hmem
    have h2 := hc2₂.contDiffAt hmem
    have hs₁ := h1.comp x (contDiffAt_id.prodMk contDiffAt_const)
    have ht₁ := h1.comp t (contDiffAt_const.prodMk contDiffAt_id)
    have hs₂ := h2.comp x (contDiffAt_id.prodMk contDiffAt_const)
    have ht₂ := h2.comp t (contDiffAt_const.prodMk contDiffAt_id)
    rw [hyperbolicDelayOp_sub
      ((ht₁.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by simp))
      ((ht₂.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by simp))
      ((ht₁.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))
      ((ht₂.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))
      ((hs₁.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp))
      ((hs₂.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp))
      ((hs₁.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))
      ((hs₂.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)),
      hpde₁ x hx t ht, hpde₂ x hx t ht, sub_self]
  · intro x hx t ht; simp [hhist₁ x hx t ht, hhist₂ x hx t ht]
  · intro x hx t ht
    rcases lt_trichotomy t T with htT | rfl | htT
    · have htS : t ∈ Ico (-τ) T := ⟨ht.1, htT⟩
      have hd₁ : DifferentiableWithinAt ℝ (fun s ↦ u₁ x s) (Ico (-τ) T) t :=
        ((hc1₁ (x, t) ⟨hx, htS⟩).comp t (contDiffWithinAt_const.prodMk contDiffWithinAt_id)
          fun s hs ↦ ⟨hx, hs⟩).differentiableWithinAt (by simp)
      have hd₂ : DifferentiableWithinAt ℝ (fun s ↦ u₂ x s) (Ico (-τ) T) t :=
        ((hc1₂ (x, t) ⟨hx, htS⟩).comp t (contDiffWithinAt_const.prodMk contDiffWithinAt_id)
          fun s hs ↦ ⟨hx, hs⟩).differentiableWithinAt (by simp)
      change derivWithin ((fun s ↦ u₁ x s) - fun s ↦ u₂ x s) (Ico (-τ) T) t = 0
      rw [(hd₁.hasDerivWithinAt.sub hd₂.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Ico (-τ) T t htS), hvel₁ x hx t ht, hvel₂ x hx t ht, sub_self]
    · have h_eq : EqOn (fun s ↦ u₁ x s - u₂ x s) 0 (Ico (-τ) t) := fun s hs ↦ by
        simp [hhist₁ x hx s ⟨hs.1, hs.2.le.trans ht.2⟩,
          hhist₂ x hx s ⟨hs.1, hs.2.le.trans ht.2⟩]
      rw [derivWithin_congr h_eq (by simp [hhist₁ x hx t ht, hhist₂ x hx t ht])]
      simp
    · have hnot : ¬UniqueDiffWithinAt ℝ (Ico (-τ) T) t := by
        intro hu
        have hcl := hu.mem_closure
        have hsub : closure (Ico (-τ) T) ⊆ Iic T :=
          closure_minimal (fun _ h ↦ h.2.le) isClosed_Iic
        exact absurd (hsub hcl) (not_le.mpr htT)
      exact derivWithin_zero_of_not_uniqueDiffWithinAt hnot
  · intro t ht; simp [hout₁ t ht, hout₂ t ht]
  · intro t ht; simp [hint₁ t ht, hint₂ t ht]

private lemma isHyperbolicNeumannRightSol_sub {b c lam τ T : ℝ} {flux : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ} (hb : 0 < b) (hτ : 0 < τ)
    (hu₁ : IsHyperbolicNeumannRightSol b c lam τ T flux u₁)
    (hu₂ : IsHyperbolicNeumannRightSol b c lam τ T flux u₂) :
    IsHyperbolicNeumannRightSol b c lam τ T 0 (fun x t ↦ u₁ x t - u₂ x t) := by
  rcases (isHyperbolicNeumannRightSol_iff b c lam τ T flux u₁).mp hu₁ with
    ⟨h1₁, h2₁, hpde₁, hhist₁, hvel₁, hout₁, hflux₁⟩
  rcases (isHyperbolicNeumannRightSol_iff b c lam τ T flux u₂).mp hu₂ with
    ⟨h1₂, h2₂, hpde₂, hhist₂, hvel₂, hout₂, hflux₂⟩
  refine (isHyperbolicNeumannRightSol_iff b c lam τ T 0 _).mpr
    ⟨h1₁.sub h1₂, h2₁.sub h2₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    have hmem : Icc 0 b ×ˢ Ioo 0 T ∈ 𝓝 (x, t) :=
      prod_mem_nhds (Icc_mem_nhds hx.1 hx.2) (Ioo_mem_nhds ht.1 ht.2)
    have h1 := h2₁.contDiffAt hmem
    have h2 := h2₂.contDiffAt hmem
    have hs₁ := h1.comp x (contDiffAt_id.prodMk contDiffAt_const)
    have ht₁ := h1.comp t (contDiffAt_const.prodMk contDiffAt_id)
    have hs₂ := h2.comp x (contDiffAt_id.prodMk contDiffAt_const)
    have ht₂ := h2.comp t (contDiffAt_const.prodMk contDiffAt_id)
    rw [hyperbolicDelayOp_sub
      ((ht₁.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by simp))
      ((ht₂.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by simp))
      ((ht₁.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))
      ((ht₂.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))
      ((hs₁.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp))
      ((hs₂.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp))
      ((hs₁.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))
      ((hs₂.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)),
      hpde₁ x hx t ht, hpde₂ x hx t ht, sub_self]
  · intro x hx t ht; simp [hhist₁ x hx t ht, hhist₂ x hx t ht]
  · intro x hx t ht
    rcases lt_trichotomy t T with htT | rfl | htT
    · have htS : t ∈ Ico (-τ) T := ⟨ht.1, htT⟩
      have hd₁ : DifferentiableWithinAt ℝ (fun s ↦ u₁ x s) (Ico (-τ) T) t :=
        ((h1₁ (x, t) ⟨hx, htS⟩).comp t (contDiffWithinAt_const.prodMk contDiffWithinAt_id)
          fun s hs ↦ ⟨hx, hs⟩).differentiableWithinAt (by simp)
      have hd₂ : DifferentiableWithinAt ℝ (fun s ↦ u₂ x s) (Ico (-τ) T) t :=
        ((h1₂ (x, t) ⟨hx, htS⟩).comp t (contDiffWithinAt_const.prodMk contDiffWithinAt_id)
          fun s hs ↦ ⟨hx, hs⟩).differentiableWithinAt (by simp)
      change derivWithin ((fun s ↦ u₁ x s) - fun s ↦ u₂ x s) (Ico (-τ) T) t = 0
      rw [(hd₁.hasDerivWithinAt.sub hd₂.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Ico (-τ) T t htS), hvel₁ x hx t ht, hvel₂ x hx t ht, sub_self]
    · have h_eq : EqOn (fun s ↦ u₁ x s - u₂ x s) 0 (Ico (-τ) t) := fun s hs ↦ by
        simp [hhist₁ x hx s ⟨hs.1, hs.2.le.trans ht.2⟩,
          hhist₂ x hx s ⟨hs.1, hs.2.le.trans ht.2⟩]
      rw [derivWithin_congr h_eq (by simp [hhist₁ x hx t ht, hhist₂ x hx t ht])]
      simp
    · have hnot : ¬UniqueDiffWithinAt ℝ (Ico (-τ) T) t := by
        intro hu
        have hcl := hu.mem_closure
        have hsub : closure (Ico (-τ) T) ⊆ Iic T :=
          closure_minimal (fun _ h ↦ h.2.le) isClosed_Iic
        exact absurd (hsub hcl) (not_le.mpr htT)
      exact derivWithin_zero_of_not_uniqueDiffWithinAt hnot
  · intro t ht; simp [hout₁ t ht, hout₂ t ht]
  · intro t ht
    have htS : t ∈ Ico (-τ) T := ⟨by linarith [ht.1, hτ], ht.2⟩
    have hmaps : MapsTo (fun y : ℝ ↦ (y, t)) (Icc 0 b) (Icc 0 b ×ˢ Ico (-τ) T) :=
      fun y hy ↦ ⟨hy, htS⟩
    have hd₁ : DifferentiableWithinAt ℝ (fun y ↦ u₁ y t) (Icc 0 b) 0 :=
      ((h1₁ (0, t) ⟨left_mem_Icc.mpr hb.le, htS⟩).comp 0
        (contDiffWithinAt_id.prodMk contDiffWithinAt_const) hmaps).differentiableWithinAt (by simp)
    have hd₂ : DifferentiableWithinAt ℝ (fun y ↦ u₂ y t) (Icc 0 b) 0 :=
      ((h1₂ (0, t) ⟨left_mem_Icc.mpr hb.le, htS⟩).comp 0
        (contDiffWithinAt_id.prodMk contDiffWithinAt_const) hmaps).differentiableWithinAt (by simp)
    rw [boundarySpatialDeriv_sub (uniqueDiffOn_Icc hb 0 (left_mem_Icc.mpr hb.le)) hd₁ hd₂,
      hflux₁ t ht, hflux₂ t ht, sub_self, Pi.zero_apply]

/-- Unconditional uniqueness for classical solutions of the homogeneous hyperbolic delay PDE on
`[0, b]` with Dirichlet interface data at `x = 0`. -/
theorem hyperbolic_dirichlet_right_unique {b c lam τ T : ℝ} {h_int : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ} (hb : 0 < b) (hτ : 0 < τ)
    (hu₁ : IsHyperbolicDirichletRightSol b c lam τ T h_int u₁)
    (hu₂ : IsHyperbolicDirichletRightSol b c lam τ T h_int u₂) :
    ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := by
  intro x hx t ht
  exact sub_eq_zero.mp (hyperbolic_dirichlet_right_zero hb hτ
    (isHyperbolicDirichletRightSol_sub hu₁ hu₂) x hx t ht)

/-- Unconditional uniqueness for classical solutions of the homogeneous hyperbolic delay PDE on
`[0, b]` with Neumann interface flux at `x = 0`. -/
theorem hyperbolic_neumann_right_unique {b c lam τ T : ℝ} {flux : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ} (hb : 0 < b) (hτ : 0 < τ)
    (hu₁ : IsHyperbolicNeumannRightSol b c lam τ T flux u₁)
    (hu₂ : IsHyperbolicNeumannRightSol b c lam τ T flux u₂) :
    ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := by
  intro x hx t ht
  exact sub_eq_zero.mp (hyperbolic_neumann_right_zero hb hτ
    (isHyperbolicNeumannRightSol_sub hb hτ hu₁ hu₂) x hx t ht)

/-- Unconditional uniqueness for classical solutions of the homogeneous hyperbolic delay PDE on
`[-a, 0]` with Dirichlet interface data at `x = 0`. -/
theorem hyperbolic_dirichlet_left_unique {a c lam τ T : ℝ} {h_int : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ} (ha : 0 < a) (hτ : 0 < τ)
    (hu₁ : IsHyperbolicDirichletLeftSol a c lam τ T h_int u₁)
    (hu₂ : IsHyperbolicDirichletLeftSol a c lam τ T h_int u₂) :
    ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := by
  intro x hx t ht
  have heq := hyperbolic_dirichlet_right_unique ha hτ
    (isHyperbolicDirichletRightSol_reflectOrigin hu₁)
    (isHyperbolicDirichletRightSol_reflectOrigin hu₂) (-x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ t ht
  simpa [reflectOrigin_apply] using heq

/-- Unconditional uniqueness for classical solutions of the homogeneous hyperbolic delay PDE on
`[-a, 0]` with Neumann interface flux at `x = 0`. -/
theorem hyperbolic_neumann_left_unique {a c lam τ T : ℝ} {flux : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ} (ha : 0 < a) (hτ : 0 < τ)
    (hu₁ : IsHyperbolicNeumannLeftSol a c lam τ T flux u₁)
    (hu₂ : IsHyperbolicNeumannLeftSol a c lam τ T flux u₂) :
    ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := by
  intro x hx t ht
  have heq := hyperbolic_neumann_right_unique ha hτ
    (isHyperbolicNeumannRightSol_reflectOrigin hu₁)
    (isHyperbolicNeumannRightSol_reflectOrigin hu₂) (-x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ t ht
  simpa [reflectOrigin_apply] using heq

/-- Unconditional global uniqueness on `[-a, b] × [-τ, T)` (`0 < a`, `0 < b`, `0 < τ`) for
classical solutions of the inhomogeneous hyperbolic delay model problem
`IsHyperbolicDelayModelSol`. -/
theorem hyperbolic_delay_model_unique {a b c lam τ T : ℝ} {f φ φ_t : ℝ → ℝ → ℝ}
    {g_left h_right : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ)
    (hu₁ : IsHyperbolicDelayModelSol a b c lam τ T f φ φ_t g_left h_right u₁)
    (hu₂ : IsHyperbolicDelayModelSol a b c lam τ T f φ φ_t g_left h_right u₂) :
    ∀ x ∈ Icc (-a) b, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := by
  rcases le_or_gt T 0 with hT | hT
  · intro x hx t ht
    have ht0 : t ∈ Icc (-τ) 0 := ⟨ht.1, ht.2.le.trans hT⟩
    rw [((isHyperbolicDelayModelSol_iff a b c lam τ T f φ φ_t g_left h_right u₁).mp hu₁).2.2.2.1
        x hx t ht0,
      ((isHyperbolicDelayModelSol_iff a b c lam τ T f φ φ_t g_left h_right u₂).mp hu₂).2.2.2.1
        x hx t ht0]
  · have herr := isHyperbolicDelayModelSol_sub hT hu₁ hu₂
    rcases (isHyperbolicDelayModelSol_iff a b c lam τ T 0 0 0 0 0 _).mp herr with
      ⟨hc1, hc2, hpde, hhist, hvel, hleft, hright⟩
    let w : ℝ → ℝ → ℝ := fun x t ↦ u₁ (x - a) t - u₂ (x - a) t
    have hmap : ∀ s : Set ℝ, MapsTo (fun p : ℝ × ℝ ↦ (p.1 - a, p.2))
        (Icc 0 (a + b) ×ˢ s) (Icc (-a) b ×ˢ s) :=
      fun s p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
    have hsm : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (p.1 - a, p.2)) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    have hw : IsHyperbolicDirichletRightSol (a + b) c lam τ T 0 w := by
      refine (isHyperbolicDirichletRightSol_iff (a + b) c lam τ T 0 w).mpr
        ⟨hc1.comp (hsm.contDiffOn.of_le le_top) (hmap _),
         hc2.comp (hsm.contDiffOn.of_le le_top) (hmap _), ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx t ht
        have hx' : x - a ∈ Ioo (-a) b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hsp : spatialDeriv2 w x t =
            spatialDeriv2 (fun y s ↦ u₁ y s - u₂ y s) (x - a) t := by
          rw [spatialDeriv2_apply, spatialDeriv2_apply]
          have h1 : (fun y ↦ deriv (fun z ↦ w z t) y) =
              fun y ↦ deriv (fun z ↦ u₁ z t - u₂ z t) (y - a) := by
            ext y
            exact deriv_comp_sub_const (fun z ↦ u₁ z t - u₂ z t) a y
          rw [h1]
          exact deriv_comp_sub_const (fun z ↦ deriv (fun r ↦ u₁ r t - u₂ r t) z) a x
        have htm : timeDeriv2 w x t =
            timeDeriv2 (fun y s ↦ u₁ y s - u₂ y s) (x - a) t := by
          rw [timeDeriv2_apply, timeDeriv2_apply]
        have hdel : w x (t - τ) = u₁ (x - a) (t - τ) - u₂ (x - a) (t - τ) := rfl
        have hp := hpde (x - a) hx' t ht
        rw [hyperbolicDelayOp_apply, htm, hsp, hdel]
        rw [hyperbolicDelayOp_apply, Pi.zero_apply] at hp
        exact hp
      · intro x hx t ht
        exact hhist (x - a) ⟨by linarith [hx.1], by linarith [hx.2]⟩ t ht
      · intro x hx t ht
        exact hvel (x - a) ⟨by linarith [hx.1], by linarith [hx.2]⟩ t ht
      · intro t ht
        simpa [w, add_sub_cancel_left] using hright t ht
      · intro t ht
        simpa [w, zero_sub] using hleft t ht
    have hw0 := hyperbolic_dirichlet_right_zero (add_pos ha hb) hτ hw
    intro x hx t ht
    have hval := hw0 (x + a) ⟨by linarith [hx.1], by linarith [hx.2]⟩ t ht
    dsimp [w] at hval
    rw [add_sub_cancel_right] at hval
    exact sub_eq_zero.mp hval

end Papers.arxiv_2408_11171
