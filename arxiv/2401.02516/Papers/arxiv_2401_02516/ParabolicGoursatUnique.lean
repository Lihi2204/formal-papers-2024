/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Yuanyuan Shi, Iasson Karafyllis,
   Miroslav Krstic, James B. Rawlings, "Moving-Horizon Estimators for Hyperbolic and Parabolic
   PDEs in 1-D", arXiv:2401.02516 (v1), https://arxiv.org/abs/2401.02516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Triangular
public import Papers.arxiv_2401_02516.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniqueness of the Parabolic Backstepping Kernel Goursat PDE (`arXiv:2401.02516`)

Uniqueness on $\mathcal{T} = \{(x, y) : 0 \le y \le x \le 1\}$ for $C^2(\mathcal{T})$ solutions
to the parabolic kernel Goursat PDE `IsParabolicKernelPDE lam0 k` via integration along
characteristic rays in `(x + y, x - y)` and Picard/Gronwall iteration, supporting Theorem 4 in
`Papers.arxiv_2401_02516.ParabolicKernel`.

## Main declarations

* `Papers.arxiv_2401_02516.isParabolicKernelPDE_unique`.

## Source correspondence

* `IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v2`, Section III):
  * Uniqueness in Theorem 4 (L389-395) for `\label{eq:parabolicKernelCond1}`--
    `\label{eq:parabolicKernelCond3}` (L378-382).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_02516

open Filter MeasureTheory Set Topology intervalIntegral
open scoped ContDiff Interval Real

private def charTriangleU : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 + p.2 ≤ 2}

private def openTriInterior : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1}

private lemma isOpen_openTriInterior : IsOpen openTriInterior :=
  (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))

private lemma openTriInterior_subset_tri : openTriInterior ⊆ triangleIcc (0 : ℝ) 1 :=
  fun _ hp ↦ mem_triangleIcc.2 ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

/-- Uniqueness of `C^2(triangleIcc 0 1)` solutions to `IsParabolicKernelPDE lam0` for any
continuous potential `lam0 : [0, 1] → ℝ`. -/
theorem isParabolicKernelPDE_unique (lam0 : ℝ → ℝ)
    (hlam : ContinuousOn lam0 (Icc (0 : ℝ) 1)) {k₁ k₂ : ℝ → ℝ → ℝ}
    (hk₁ : IsParabolicKernelPDE lam0 k₁) (hk₂ : IsParabolicKernelPDE lam0 k₂) :
    ∀ p ∈ triangleIcc (0 : ℝ) 1, k₁ p.1 p.2 = k₂ p.1 p.2 := by
  let d : ℝ → ℝ → ℝ := fun x y ↦ k₁ x y - k₂ x y
  let T := triangleIcc (0 : ℝ) 1
  have hu : UniqueDiffOn ℝ T := uniqueDiffOn_triangleIcc zero_lt_one
  have hd_c2 : ContDiffOn ℝ 2 d.uncurry T := hk₁.c2.sub hk₂.c2
  have hd_c1 : ContDiffOn ℝ 1 d.uncurry T := hd_c2.of_le one_le_two
  let L₁ := fderivWithin ℝ d.uncurry T
  let L₁₁ := fderivWithin ℝ k₁.uncurry T
  let L₁₂ := fderivWithin ℝ k₂.uncurry T
  have hL₁_eq : ∀ q ∈ T, L₁ q = L₁₁ q - L₁₂ q := fun q hq ↦
    fderivWithin_sub (hu q hq) ((hk₁.c2.of_le one_le_two).differentiableOn one_ne_zero q hq)
      ((hk₂.c2.of_le one_le_two).differentiableOn one_ne_zero q hq)
  let dx : ℝ × ℝ → ℝ := fun q ↦ L₁ q (1, 0)
  let dy : ℝ × ℝ → ℝ := fun q ↦ L₁ q (0, 1)
  have hdx_c1 : ContDiffOn ℝ 1 dx T :=
    (hd_c2.fderivWithin hu (by norm_num)).clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have hdy_c1 : ContDiffOn ℝ 1 dy T :=
    (hd_c2.fderivWithin hu (by norm_num)).clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))
  have hdx_eq : EqOn dx (fun q ↦ L₁₁ q (1, 0) - L₁₂ q (1, 0)) T := fun q hq ↦ by
    simp [dx, hL₁_eq q hq]
  have hdy_eq : EqOn dy (fun q ↦ L₁₁ q (0, 1) - L₁₂ q (0, 1)) T := fun q hq ↦ by
    simp [dy, hL₁_eq q hq]
  have hd_pde : ∀ p ∈ T,
      fderivWithin ℝ dx T p (1, 0) - fderivWithin ℝ dy T p (0, 1) = lam0 p.2 * d p.1 p.2 := by
    intro p hp
    have hx1 := ((hk₁.c2.fderivWithin hu (by norm_num)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).differentiableOn one_ne_zero p hp
    have hx2 := ((hk₂.c2.fderivWithin hu (by norm_num)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).differentiableOn one_ne_zero p hp
    have hy1 := ((hk₁.c2.fderivWithin hu (by norm_num)).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).differentiableOn one_ne_zero p hp
    have hy2 := ((hk₂.c2.fderivWithin hu (by norm_num)).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).differentiableOn one_ne_zero p hp
    rw [fderivWithin_congr hdx_eq (hdx_eq hp), fderivWithin_congr hdy_eq (hdy_eq hp)]
    change (fderivWithin ℝ ((fun q ↦ L₁₁ q (1, 0)) - (fun q ↦ L₁₂ q (1, 0))) T p) (1, 0) -
      (fderivWithin ℝ ((fun q ↦ L₁₁ q (0, 1)) - (fun q ↦ L₁₂ q (0, 1))) T p) (0, 1) = _
    rw [fderivWithin_sub (hu p hp) hx1 hx2, fderivWithin_sub (hu p hp) hy1 hy2]
    simp only [sub_apply]
    have hp1 := hk₁.pde p hp; have hp2 := hk₂.pde p hp
    dsimp only [d]; linarith
  have hd_zero : ∀ x ∈ Icc (0 : ℝ) 1, d x 0 = 0 := fun x hx ↦ by
    dsimp only [d]; rw [hk₁.bc_zero x hx, hk₂.bc_zero x hx, sub_self]
  have hd_diag : ∀ x ∈ Icc (0 : ℝ) 1, d x x = 0 := fun x hx ↦ by
    dsimp only [d]; rw [hk₁.bc_diag x hx, hk₂.bc_diag x hx, sub_self]
  have hdiag_deriv : ∀ s ∈ Icc (0 : ℝ) 1, dx (s, s) + dy (s, s) = 0 := fun s hs ↦ by
    have hss : (s, s) ∈ T := mem_triangleIcc.2 ⟨hs.1, le_rfl, hs.2⟩
    have hid : HasDerivWithinAt (fun t : ℝ ↦ (t, t)) (1, 1) (Icc 0 1) s :=
      (hasDerivWithinAt_id s (Icc 0 1)).prodMk (hasDerivWithinAt_id s (Icc 0 1))
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ d t t) (L₁ (s, s) (1, 1)) (Icc 0 1) s :=
      (hd_c1.differentiableOn one_ne_zero (s, s) hss).hasFDerivWithinAt.comp_hasDerivWithinAt
        (f := fun t : ℝ ↦ (t, t)) s hid fun t ht ↦ mem_triangleIcc.2 ⟨ht.1, le_rfl, ht.2⟩
    have heq := h1.congr (fun t ht ↦ (hd_diag t ht).symm) (hd_diag s hs).symm
    have hsum : L₁ (s, s) (1, 1) = 0 := by
      rw [← heq.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]; simp
    have hlin : L₁ (s, s) (1, 1) = dx (s, s) + dy (s, s) := by
      rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp, map_add]
    linarith
  let H : ℝ → ℝ → ℝ := fun α β ↦ d ((α + β) / 2) ((α - β) / 2)
  have hChar_mem : ∀ α β, (α, β) ∈ charTriangleU → ((α + β) / 2, (α - β) / 2) ∈ T :=
    fun α β ⟨h0, hβα, hsum⟩ ↦ mem_triangleIcc.2 ⟨by linarith, by linarith, by linarith⟩
  have hPhi_eq : ∀ {α η : ℝ}, 0 < α → α < 2 → η ∈ Icc 0 (min α (2 - α)) →
      dx ((α + η) / 2, (α - η) / 2) + dy ((α + η) / 2, (α - η) / 2) =
        (1 / 2 : ℝ) * ∫ β in (0 : ℝ)..η, lam0 ((α - β) / 2) * H α β := by
    intro α η hα0 hα2 hη
    let γ : ℝ → ℝ × ℝ := fun β ↦ ((α + β) / 2, (α - β) / 2)
    let Φ : ℝ → ℝ := fun β ↦ dx (γ β) + dy (γ β)
    have hγ_mem : ∀ β ∈ Icc 0 (min α (2 - α)), γ β ∈ T := fun β hβ ↦
      hChar_mem α β
        ⟨hβ.1, hβ.2.trans (min_le_left _ _), by linarith [hβ.2.trans (min_le_right _ _)]⟩
    have hγ_int : ∀ β ∈ Ioo 0 (min α (2 - α)), γ β ∈ openTriInterior := fun β hβ ↦ by
      dsimp only [γ]
      exact ⟨by linarith [hβ.2.trans_le (min_le_left _ _)], by linarith [hβ.1],
        by linarith [hβ.2.trans_le (min_le_right _ _)]⟩
    have hΦ_cont : ContinuousOn Φ (Icc 0 (min α (2 - α))) :=
      (hdx_c1.continuousOn.add hdy_c1.continuousOn).comp
        (((continuous_const.add continuous_id).div_const 2).prodMk
          ((continuous_const.sub continuous_id).div_const 2)).continuousOn hγ_mem
    have hΦ_deriv : ∀ β ∈ Ioo 0 (min α (2 - α)),
        HasDerivAt Φ ((1 / 2 : ℝ) * lam0 ((α - β) / 2) * H α β) β := by
      intro β hβ
      have hInt : γ β ∈ openTriInterior := hγ_int β hβ
      have hNhds : T ∈ 𝓝 (γ β) := mem_nhds_iff.2
        ⟨openTriInterior, openTriInterior_subset_tri, isOpen_openTriInterior, hInt⟩
      have hsymm : IsSymmSndFDerivAt ℝ d.uncurry (γ β) :=
        (hd_c2.contDiffAt hNhds).isSymmSndFDerivAt (by simp)
      have hdx_at : HasFDerivAt dx (fderivWithin ℝ dx T (γ β)) (γ β) :=
        ((hdx_c1.contDiffAt hNhds).differentiableAt one_ne_zero).hasFDerivAt.congr_fderiv
          (fderivWithin_of_mem_nhds hNhds).symm
      have hdy_at : HasFDerivAt dy (fderivWithin ℝ dy T (γ β)) (γ β) :=
        ((hdy_c1.contDiffAt hNhds).differentiableAt one_ne_zero).hasFDerivAt.congr_fderiv
          (fderivWithin_of_mem_nhds hNhds).symm
      have hγ_d1 : HasDerivAt (fun t : ℝ ↦ (α + t) / 2) (1 / 2) β := by
        simpa using ((hasDerivAt_id β).const_add α).div_const 2
      have hγ_d2 : HasDerivAt (fun t : ℝ ↦ (α - t) / 2) (-(1 / 2)) β := by
        simpa [neg_div] using ((hasDerivAt_id β).const_sub α).div_const 2
      have hγ_d : HasDerivAt γ (1 / 2, -(1 / 2)) β := hγ_d1.prodMk hγ_d2
      have hsum_d := (hdx_at.comp_hasDerivAt β hγ_d).add (hdy_at.comp_hasDerivAt β hγ_d)
      have hsym_eq : fderivWithin ℝ dx T (γ β) (0, 1) = fderivWithin ℝ dy T (γ β) (1, 0) := by
        have hL1_cd : ContDiffAt ℝ 1 L₁ (γ β) :=
          (hd_c2.fderivWithin hu (by norm_num)).contDiffAt hNhds
        have hL1_eq' : L₁ =ᶠ[𝓝 (γ β)] fderiv ℝ d.uncurry := by
          filter_upwards [isOpen_openTriInterior.mem_nhds hInt] with q hq
          exact fderivWithin_of_mem_nhds (mem_nhds_iff.2
            ⟨openTriInterior, openTriInterior_subset_tri, isOpen_openTriInterior, hq⟩)
        have hL1_d : HasFDerivAt L₁ (fderiv ℝ (fderiv ℝ d.uncurry) (γ β)) (γ β) :=
          ((hL1_cd.differentiableAt one_ne_zero).hasFDerivAt).congr_fderiv hL1_eq'.fderiv_eq
        have hx_v : ∀ v, fderivWithin ℝ dx T (γ β) v =
            (fderiv ℝ (fderiv ℝ d.uncurry) (γ β) v) (1, 0) := fun v ↦ by
          have hf1 := hdx_at.unique (hL1_d.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (γ β)))
          simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L v) hf1
        have hy_v : ∀ v, fderivWithin ℝ dy T (γ β) v =
            (fderiv ℝ (fderiv ℝ d.uncurry) (γ β) v) (0, 1) := fun v ↦ by
          have hf1 := hdy_at.unique (hL1_d.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (γ β)))
          simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L v) hf1
        rw [hx_v (0, 1), hy_v (1, 0)]
        exact hsymm.eq (0, 1) (1, 0)
      refine hsum_d.congr_deriv ?_
      have hdecomp : ((1 / 2 : ℝ), -(1 / 2 : ℝ)) =
          (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (-(1 / 2 : ℝ)) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hsym_eq]
      simp only [smul_eq_mul]
      have hp := hd_pde (γ β) (openTriInterior_subset_tri hInt)
      dsimp only [γ] at hp ⊢
      linarith
    have h_int : IntervalIntegrable (fun β ↦ (1 / 2 : ℝ) * lam0 ((α - β) / 2) * H α β)
        volume 0 η := by
      have hmap_lam : ContinuousOn (fun β : ℝ ↦ (α - β) / 2) (Icc 0 η) :=
        ((continuous_const.sub continuous_id).div_const 2).continuousOn
      refine ContinuousOn.intervalIntegrable_of_Icc hη.1 ((continuousOn_const.mul
        (hlam.comp hmap_lam fun β hβ ↦ ?_)).mul
        (hd_c1.continuousOn.comp (((continuous_const.add continuous_id).div_const 2).prodMk
          ((continuous_const.sub continuous_id).div_const 2)).continuousOn
          fun β hβ ↦ hγ_mem β ⟨hβ.1, hβ.2.trans hη.2⟩))
      exact ⟨by linarith [hβ.2, hη.2.trans (min_le_left _ _)], by linarith [hβ.1, hα2]⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hη.1
      (hΦ_cont.mono (Icc_subset_Icc_right hη.2))
      (fun β hβ ↦ hΦ_deriv β ⟨hβ.1, hβ.2.trans_le hη.2⟩) h_int
    have hΦ0 : Φ 0 = 0 := by
      dsimp only [Φ, γ]; simpa using hdiag_deriv (α / 2) ⟨by linarith, by linarith⟩
    rw [hΦ0, sub_zero, intervalIntegral.integral_congr (fun β _ ↦ mul_assoc _ _ _ :
      ∀ β ∈ uIcc 0 η, (1 / 2 : ℝ) * lam0 ((α - β) / 2) * H α β =
        (1 / 2 : ℝ) * (lam0 ((α - β) / 2) * H α β)),
      intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm
  have hH_int_eq : ∀ p ∈ charTriangleU,
      H p.1 p.2 = (1 / 4 : ℝ) * ∫ α in p.2..p.1, ∫ β in (0 : ℝ)..p.2,
        lam0 ((α - β) / 2) * H α β := by
    rintro ⟨ξ, η⟩ ⟨h0, hηξ, hsum⟩
    rcases eq_or_lt_of_le h0 with h0eq | hη0
    · rw [← h0eq]
      simp only [H, add_zero, sub_zero, intervalIntegral.integral_same, mul_zero,
        intervalIntegral.integral_zero]
      exact hd_diag (ξ / 2) ⟨by linarith, by linarith⟩
    · rcases eq_or_lt_of_le hηξ with hηeq | hηξ_lt
      · rw [← hηeq]
        simp only [H, sub_self, intervalIntegral.integral_same, mul_zero]
        rw [show (η + η) / 2 = η by ring, show (0 : ℝ) / 2 = 0 by ring]
        exact hd_zero η ⟨h0, by linarith⟩
      · have h_cont_H : ContinuousOn (fun α ↦ H α η) (Icc η ξ) :=
          hd_c1.continuousOn.comp (((continuous_id.add continuous_const).div_const 2).prodMk
            ((continuous_id.sub continuous_const).div_const 2)).continuousOn
            fun α hα ↦ hChar_mem α η ⟨h0, hα.1, by linarith [hα.2, hsum]⟩
        have h_deriv_H : ∀ α ∈ Ioo η ξ, HasDerivAt (fun t ↦ H t η)
            ((1 / 4 : ℝ) * ∫ β in (0 : ℝ)..η, lam0 ((α - β) / 2) * H α β) α := by
          intro α hα
          have hInt : ((α + η) / 2, (α - η) / 2) ∈ openTriInterior :=
            ⟨by linarith [hα.1], by linarith [hη0], by linarith [hα.2, hsum]⟩
          have hNhds : T ∈ 𝓝 (((α + η) / 2, (α - η) / 2)) := mem_nhds_iff.2
            ⟨openTriInterior, openTriInterior_subset_tri, isOpen_openTriInterior, hInt⟩
          have hd_at : HasFDerivAt d.uncurry (L₁ ((α + η) / 2, (α - η) / 2))
              ((α + η) / 2, (α - η) / 2) :=
            ((hd_c1.contDiffAt hNhds).differentiableAt one_ne_zero).hasFDerivAt.congr_fderiv
              (fderivWithin_of_mem_nhds hNhds).symm
          have ha : HasDerivAt (fun t : ℝ ↦ (t + η) / 2) (1 / 2) α := by
            simpa using ((hasDerivAt_id α).add_const η).div_const 2
          have hb : HasDerivAt (fun t : ℝ ↦ (t - η) / 2) (1 / 2) α := by
            simpa using ((hasDerivAt_id α).sub_const η).div_const 2
          have hc := hd_at.comp_hasDerivAt (f := fun t : ℝ ↦ ((t + η) / 2, (t - η) / 2)) α
            (ha.prodMk hb)
          have hval : L₁ ((α + η) / 2, (α - η) / 2) (1 / 2, 1 / 2) =
              (1 / 2 : ℝ) * (dx ((α + η) / 2, (α - η) / 2) + dy ((α + η) / 2, (α - η) / 2)) := by
            rw [show ((1 / 2 : ℝ), (1 / 2 : ℝ)) =
                (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) by
              ext <;> simp, map_add, map_smul, map_smul]
            simp [dx, dy]; ring
          rw [hval, hPhi_eq (hη0.trans hα.1) (by linarith [hα.2, hsum, hη0])
            ⟨h0, le_min hα.1.le (by linarith [hα.2, hsum])⟩] at hc
          exact hc.congr_deriv (by ring)
        have h_int_outer : IntervalIntegrable
            (fun α ↦ (1 / 4 : ℝ) * ∫ β in (0 : ℝ)..η, lam0 ((α - β) / 2) * H α β)
            volume η ξ := by
          have hmap_lam : ContinuousOn (fun q : ℝ × ℝ ↦ (q.2 - q.1) / 2)
              (Icc 0 η ×ˢ Icc η ξ) :=
            ((continuous_snd.sub continuous_fst).div_const 2).continuousOn
          have hK_c : ContinuousOn (fun p : ℝ × ℝ ↦ lam0 ((p.2 - p.1) / 2) * H p.2 p.1)
              (Icc 0 η ×ˢ Icc η ξ) := by
            refine (hlam.comp hmap_lam fun ⟨β, α⟩ ⟨hβ, hα⟩ ↦ ?_).mul
              (hd_c1.continuousOn.comp (((continuous_snd.add continuous_fst).div_const 2).prodMk
                ((continuous_snd.sub continuous_fst).div_const 2)).continuousOn
                fun ⟨β, α⟩ ⟨hβ, hα⟩ ↦ hChar_mem α β
                  ⟨hβ.1, hβ.2.trans hα.1, by linarith [hα.2, hsum, hβ.2]⟩)
            exact ⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hsum, hβ.1]⟩
          have hJ_c := intervalIntegral.continuousOn_integral_of_continuousOn
            (F := fun β α ↦ lam0 ((α - β) / 2) * H α β) hK_c continuousOn_const continuousOn_const
            (fun _ _ ↦ left_mem_Icc.2 h0) (fun _ _ ↦ right_mem_Icc.2 h0)
          exact (continuousOn_const.mul hJ_c).intervalIntegrable_of_Icc hηξ_lt.le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hηξ_lt.le h_cont_H
          h_deriv_H h_int_outer
        have hH_diag : H η η = 0 := by
          dsimp only [H]; rw [show (η + η) / 2 = η by ring, show (η - η) / 2 = 0 by ring]
          exact hd_zero η ⟨h0, by linarith⟩
        rw [hH_diag, sub_zero, intervalIntegral.integral_const_mul] at hftc
        exact hftc.symm
  let Lbar := lamBar lam0
  have hL0 : 0 ≤ Lbar := lamBar_nonneg hlam
  obtain ⟨MH0, hMH0⟩ := (isCompact_triangleIcc 0 1).exists_bound_of_continuousOn hd_c1.continuousOn
  let MH : ℝ := max MH0 0
  have hMH_nonneg : 0 ≤ MH := le_max_right _ 0
  have hH_iter : ∀ n : ℕ, ∀ p ∈ charTriangleU,
      |H p.1 p.2| ≤ MH * (Lbar * p.2) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      rintro ⟨ξ, η⟩ hp
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact (hMH0 _ (hChar_mem ξ η hp)).trans (le_max_left _ 0)
    | succ n ih =>
      rintro ⟨ξ, η⟩ ⟨h0, hηξ, hsum⟩
      rw [hH_int_eq (ξ, η) ⟨h0, hηξ, hsum⟩]
      have hInner : ∀ α ∈ Icc η ξ,
          |∫ β in (0 : ℝ)..η, lam0 ((α - β) / 2) * H α β| ≤
            MH * Lbar ^ (n + 1) * η ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        intro α hα
        have h_int : IntervalIntegrable (fun β ↦ lam0 ((α - β) / 2) * H α β) volume 0 η := by
          have h1 : ContinuousOn (fun β ↦ lam0 ((α - β) / 2)) (Icc 0 η) :=
            hlam.comp ((continuous_const.sub continuous_id).div_const 2).continuousOn
              fun β hβ ↦ ⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hsum, hβ.1]⟩
          have h2 : ContinuousOn (fun β ↦ H α β) (Icc 0 η) :=
            hd_c1.continuousOn.comp (((continuous_const.add continuous_id).div_const 2).prodMk
              ((continuous_const.sub continuous_id).div_const 2)).continuousOn
              fun β hβ ↦ hChar_mem α β ⟨hβ.1, hβ.2.trans hα.1, by linarith [hα.2, hsum, hβ.2]⟩
          exact (h1.mul h2).intervalIntegrable_of_Icc h0
        have hn := intervalIntegral.norm_integral_le_integral_norm h0
          (μ := volume) (f := fun β ↦ lam0 ((α - β) / 2) * H α β)
        rw [Real.norm_eq_abs] at hn
        let g : ℝ → ℝ := fun β ↦ (MH * Lbar ^ (n + 1) / (n.factorial : ℝ)) * β ^ n
        have h_mono : (∫ β in (0 : ℝ)..η, ‖lam0 ((α - β) / 2) * H α β‖) ≤
            ∫ β in (0 : ℝ)..η, g β := by
          refine intervalIntegral.integral_mono_on h0 h_int.norm
            ((continuous_const.mul (continuous_pow n)).intervalIntegrable _ _) fun β hβ ↦ ?_
          have hq : (α, β) ∈ charTriangleU := ⟨hβ.1, hβ.2.trans hα.1, by linarith [hα.2, hβ.2]⟩
          have hmem : (α - β) / 2 ∈ Icc (0 : ℝ) 1 :=
            ⟨by linarith [hq.2.1], by linarith [hq.1, hq.2.2]⟩
          rw [Real.norm_eq_abs, abs_mul]
          calc |lam0 ((α - β) / 2)| * |H α β|
              ≤ Lbar * (MH * (Lbar * β) ^ n / (n.factorial : ℝ)) :=
                mul_le_mul (abs_le_lamBar hlam hmem) (ih (α, β) hq) (abs_nonneg _) hL0
            _ = g β := by dsimp only [g]; rw [mul_pow]; ring
        have hg_val : (∫ β in (0 : ℝ)..η, g β) =
            MH * Lbar ^ (n + 1) * η ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          dsimp only [g]
          rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
            sub_zero, Nat.factorial_succ, Nat.cast_mul]
          push_cast
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
          field_simp [hn1, hnf]
        exact hn.trans (h_mono.trans_eq hg_val)
      let B0 : ℝ := MH * Lbar ^ (n + 1) * η ^ (n + 1) / ((n + 1).factorial : ℝ)
      have hn2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := η) (b := ξ)
        (f := fun α ↦ ∫ β in (0 : ℝ)..η, lam0 ((α - β) / 2) * H α β) (C := B0) fun α hα ↦ by
          rw [uIoc_of_le hηξ] at hα; simpa [Real.norm_eq_abs] using hInner α ⟨hα.1.le, hα.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hηξ)] at hn2
      have hB0 : 0 ≤ B0 := by positivity
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      calc (1 / 4 : ℝ) * |∫ α in η..ξ, ∫ β in (0 : ℝ)..η, lam0 ((α - β) / 2) * H α β|
          ≤ (1 / 4 : ℝ) * (B0 * (ξ - η)) := by gcongr
        _ ≤ (1 / 4 : ℝ) * (B0 * 4) := by gcongr; linarith
        _ = MH * (Lbar * η) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            dsimp only [B0]; rw [mul_pow]; ring
  rintro ⟨x, y⟩ hxy
  have hmem := mem_triangleIcc.1 hxy
  have hq : (x + y, x - y) ∈ charTriangleU := ⟨by linarith, by linarith, by linarith⟩
  have hLim : Tendsto (fun n : ℕ ↦ MH * (Lbar * (x - y)) ^ n / (n.factorial : ℝ))
      atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      ((Real.summable_pow_div_factorial (Lbar * (x - y))).mul_left MH).tendsto_atTop_zero
  have hzero : |H (x + y) (x - y)| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hLim (Eventually.of_forall fun n ↦ hH_iter n _ hq)
  have hHeq : d x y = H (x + y) (x - y) := by dsimp only [H]; ring_nf
  have hdz : |d x y| ≤ 0 := by rw [hHeq]; exact hzero
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hdz)

end Papers.arxiv_2401_02516

end
