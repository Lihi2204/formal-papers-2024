module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Alberto Reyes Peña, Olimpio Hiroshi
   Miyagaki, Rodrigo da Silva Rodrigues, "Nonexistence results for a degenerate Goursat type
   Problem", arXiv:2411.03970 (v1), https://arxiv.org/abs/2411.03970. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03970.Theorem6Disproof
public import Papers.arxiv_2411_03970.Theorems45

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Papers.arxiv_2411_03970.DomainStarShaped
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Green.Jordan
import TauCeti.Topology.JordanCurve.Interval

/-!
# Theorem 6 (`Ω₄`) and Joint Non-Vacuity Witnesses (`arXiv:2411.03970v1`)

Formalizes the supercritical nonexistence result Theorem 6 (`\label{T6}`, `L1064–1074`) on `Ω₄`
via a `y u_y - (1/2) u` Pohožaev multiplier, together with joint hypothesis non-vacuity witnesses
for Theorems 4, B, 5, and 6, while re-exporting `Theorems45` and `Theorem6Disproof`.

## Main declarations

* `Papers.arxiv_2411_03970.theorem6`: Theorem 6 (`\label{T6}`, `L1064–1074`), nonexistence on
  `Ω₄` for every `Odd m₁`, `y₀ < 0`, and `0 < α` via the `y u_y - (1/2) u` flux identity.
* `Papers.arxiv_2411_03970.nonvacuity_theorem4`,
  `Papers.arxiv_2411_03970.nonvacuity_theorem5`,
  `Papers.arxiv_2411_03970.nonvacuity_theorem6`: joint hypothesis witnesses on concrete domains.

## Source correspondence

* Section 4 (`\label{Sec4}`, `L1064–1102`): Theorem 6 on `Ω₄`.

## Formalization notes

* Theorem 6 Steps 4–5 (`L1095–1102`) reverse the sign of the `BC''` boundary integral because
  `x > 0` reverses the orientation of `BC''` (`theorem6_step4_disproof` in
  `Theorem6Disproof.lean`). `theorem6` rescues the conclusion via a valid `W`-flux multiplier
  (and also drops the unnecessary `AC` vs `AC''` typo, `Even m₂`, and critical-exponent
  restriction).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03970

open Complex Filter MeasureTheory Metric MixedTypePDE Set TauCeti TauCeti.Contour TauCeti.Green
open PaperLib.Green
open scoped Topology

private def wFluxWeight (u : ℂ → ℝ) (w : ℂ) : ℝ :=
  w.im * fderiv ℝ u w Complex.I - (1 / 2 : ℝ) * u w

private def wFluxX (m₁ m₂ : ℕ) (u : ℂ → ℝ) (w : ℂ) : ℝ :=
  wFluxWeight u w * (gellerstedtFlux m₁ m₂ u w).re

private def wFluxY (m₁ m₂ : ℕ) (u : ℂ → ℝ) (F : ℝ → ℝ) (w : ℂ) : ℝ :=
  wFluxWeight u w * (gellerstedtFlux m₁ m₂ u w).im +
    (1 / 2 : ℝ) * w.im * gellerstedtQuadraticForm m₁ m₂ u w - w.im * F (u w)

private lemma fluxFun_wflux_split {m₁ m₂ : ℕ} {u : ℂ → ℝ} {F : ℝ → ℝ} {γ : ℝ → ℂ} {t : ℝ} :
    fluxFun (wFluxX m₁ m₂ u) (wFluxY m₁ m₂ u F) γ t =
      (γ t).im * F (u (γ t)) * (deriv γ t).re +
        ((γ t).im * fderiv ℝ u (γ t) Complex.I *
            fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
              (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) γ t -
          (1 / 2 : ℝ) * (γ t).im * gellerstedtQuadraticForm m₁ m₂ u (γ t) * (deriv γ t).re) -
        (1 / 2 : ℝ) * u (γ t) *
          fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
            (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) γ t := by
  simp only [fluxFun_apply, wFluxX, wFluxY, wFluxWeight]
  ring

private lemma wflux_contDiffOn {m₁ m₂ : ℕ} {U : Set ℂ} {u : ℂ → ℝ} {F : ℝ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hF : ContDiff ℝ 1 F) :
    ContDiffOn ℝ 1 (wFluxX m₁ m₂ u) U ∧ ContDiffOn ℝ 1 (wFluxY m₁ m₂ u F) U := by
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) U :=
    hu.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hux : ContDiffOn ℝ 1 (fun w ↦ fderiv ℝ u w 1) U :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd
  have huy : ContDiffOn ℝ 1 (fun w ↦ fderiv ℝ u w Complex.I) U :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd
  have hre : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.re) U := (Complex.reCLM.contDiff.of_le le_top).contDiffOn
  have him : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.im) U := (Complex.imCLM.contDiff.of_le le_top).contDiffOn
  have hw₀ : ContDiffOn ℝ 1 (wFluxWeight u) U :=
    (him.mul huy).sub (contDiffOn_const.mul hu1)
  have hFx : ContDiffOn ℝ 1 (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re) U :=
    (funext (gellerstedtFlux_re m₁ m₂ u)).symm ▸ ((him.pow m₁).neg).mul hux
  have hFy : ContDiffOn ℝ 1 (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) U :=
    (funext (gellerstedtFlux_im m₁ m₂ u)).symm ▸ ((hre.pow m₂).neg).mul huy
  have hQ : ContDiffOn ℝ 1 (gellerstedtQuadraticForm m₁ m₂ u) U :=
    (funext (gellerstedtQuadraticForm_apply m₁ m₂ u)).symm ▸
      ((him.pow m₁).mul (hux.pow 2)).add ((hre.pow m₂).mul (huy.pow 2))
  have hFu : ContDiffOn ℝ 1 (fun w ↦ F (u w)) U :=
    hF.contDiffOn.comp hu1 (mapsTo_univ _ _)
  refine ⟨hw₀.mul hFx, ?_⟩
  exact ((hw₀.mul hFy).add ((contDiffOn_const.mul him).mul hQ)).sub (him.mul hFu)

private lemma planarDiv_wflux_eq {m₁ m₂ : ℕ} {U : Set ℂ} {u : ℂ → ℝ} {F f : ℝ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hF : ContDiff ℝ 1 F)
    (hF' : ∀ r, deriv F r = f r) {z : ℂ} (hz : z ∈ U) :
    planarDiv (wFluxX m₁ m₂ u) (wFluxY m₁ m₂ u F) z =
      ((m₁ : ℝ) + 2) / 2 * z.im ^ m₁ * (fderiv ℝ u z 1) ^ 2 +
        (z.im * fderiv ℝ u z Complex.I - (1 / 2 : ℝ) * u z) * gellerstedtOp m₁ m₂ u z -
        z.im * f (u z) * fderiv ℝ u z Complex.I - F (u z) := by
  have hu_at : ContDiffAt ℝ 2 u z := (hu z hz).contDiffAt (hU.mem_nhds hz)
  have hu1_at : DifferentiableAt ℝ u z := hu_at.differentiableAt (by norm_num)
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) U :=
    hu.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hfd_at : DifferentiableAt ℝ (fderiv ℝ u) z :=
    ((hfd z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  let ux : ℂ → ℝ := fun w ↦ fderiv ℝ u w 1
  let uy : ℂ → ℝ := fun w ↦ fderiv ℝ u w Complex.I
  have hux :
      HasFDerivAt ux ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp z hfd_at.hasFDerivAt
  have huy :
      HasFDerivAt uy
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp z hfd_at.hasFDerivAt
  have hsymm : fderiv ℝ uy z 1 = fderiv ℝ ux z Complex.I := by
    rw [hux.fderiv, huy.fderiv]
    exact (hu_at.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  have hw₀_at : HasFDerivAt (fun w ↦ w.im * uy w - (1 / 2 : ℝ) * u w)
      ((z.im • fderiv ℝ uy z + uy z • Complex.imCLM) -
        (1 / 2 : ℝ) • fderiv ℝ u z) z := by
    have h := (Complex.imCLM.hasFDerivAt.mul huy).sub (hu1_at.hasFDerivAt.const_mul (1 / 2))
    rw [← huy.fderiv] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hFx_at : HasFDerivAt (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
      (fderiv ℝ (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re) z) z := by
    have hcd : ContDiffAt ℝ 1 (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re) z := by
      have him_cd : ContDiffAt ℝ 1 (fun w : ℂ ↦ w.im) z := Complex.imCLM.contDiff.contDiffAt
      have hux_cd : ContDiffAt ℝ 1 ux z :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z
          ((hfd z hz).contDiffAt (hU.mem_nhds hz))
      exact (funext (gellerstedtFlux_re m₁ m₂ u)).symm ▸ ((him_cd.pow m₁).neg).mul hux_cd
    exact (hcd.differentiableAt one_ne_zero).hasFDerivAt
  have hFy_at : HasFDerivAt (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im)
      (fderiv ℝ (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) z) z := by
    have hcd : ContDiffAt ℝ 1 (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) z := by
      have hre_cd : ContDiffAt ℝ 1 (fun w : ℂ ↦ w.re) z := Complex.reCLM.contDiff.contDiffAt
      have huy_cd : ContDiffAt ℝ 1 uy z :=
        (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z
          ((hfd z hz).contDiffAt (hU.mem_nhds hz))
      exact (funext (gellerstedtFlux_im m₁ m₂ u)).symm ▸ ((hre_cd.pow m₂).neg).mul huy_cd
    exact (hcd.differentiableAt one_ne_zero).hasFDerivAt
  have hX_at := hw₀_at.mul hFx_at
  have hQ_at : HasFDerivAt (gellerstedtQuadraticForm m₁ m₂ u)
      ((ux z ^ 2 : ℝ) • (((m₁ : ℝ) * z.im ^ (m₁ - 1)) • Complex.imCLM) +
        z.im ^ m₁ • ((2 * ux z) • fderiv ℝ ux z) +
        (uy z ^ 2 : ℝ) • (((m₂ : ℝ) * z.re ^ (m₂ - 1)) • Complex.reCLM) +
        z.re ^ m₂ • ((2 * uy z) • fderiv ℝ uy z)) z := by
    have h1 := ((Complex.imCLM.hasFDerivAt.pow m₁).mul (hux.pow 2)).add
      ((Complex.reCLM.hasFDerivAt.pow m₂).mul (huy.pow 2))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
      (gellerstedtQuadraticForm_apply m₁ m₂ u w))).congr_fderiv ?_
    ext v
    simp [hux.fderiv, huy.fderiv]
    ring
  have hyQ_at := (Complex.imCLM.hasFDerivAt.const_mul (1 / 2)).mul hQ_at
  have hFu_at : HasFDerivAt (fun w ↦ w.im * F (u w))
      (z.im • (f (u z) • fderiv ℝ u z) + F (u z) • Complex.imCLM) z := by
    have hF_der : HasDerivAt F (f (u z)) (u z) := by
      rw [← hF' (u z)]; exact (hF.differentiable one_ne_zero (u z)).hasDerivAt
    exact Complex.imCLM.hasFDerivAt.mul (hF_der.comp_hasFDerivAt z hu1_at.hasFDerivAt)
  have hY_at := ((hw₀_at.mul hFy_at).add hyQ_at).sub hFu_at
  have hdiv := planarDiv_gellerstedtFlux_eq_gellerstedtOp (m₁ := m₁) (m₂ := m₂) hu_at
  rw [planarDiv_apply] at hdiv ⊢
  have hX_eq : wFluxX m₁ m₂ u =
      ((fun w ↦ w.im * uy w - (1 / 2 : ℝ) * u w) *
        fun w ↦ (gellerstedtFlux m₁ m₂ u w).re) := rfl
  have hY_eq : wFluxY m₁ m₂ u F =
      (((fun w ↦ w.im * uy w - (1 / 2 : ℝ) * u w) *
          fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) +
        ((fun y : ℂ ↦ (1 / 2 : ℝ) * Complex.imCLM y) * gellerstedtQuadraticForm m₁ m₂ u) -
        fun w ↦ w.im * F (u w)) := rfl
  rw [hX_eq, hY_eq, hX_at.fderiv, hY_at.fderiv]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Complex.imCLM_apply,
    Complex.reCLM_apply, Complex.one_im, Complex.I_re, Complex.I_im, gellerstedtFlux_re,
    gellerstedtFlux_im, gellerstedtQuadraticForm_apply]
  have hpow : z.im * ((m₁ : ℝ) * z.im ^ (m₁ - 1)) = (m₁ : ℝ) * z.im ^ m₁ := by
    rcases m₁ with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ']; ring
  have hdiv' : fderiv ℝ (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re) z 1 +
      fderiv ℝ (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) z Complex.I =
      gellerstedtOp m₁ m₂ u z := hdiv
  simp only [gellerstedtFlux_re, gellerstedtFlux_im] at hdiv'
  dsimp [ux, uy] at hsymm ⊢
  linear_combination (z.im * fderiv ℝ u z Complex.I - 1 / 2 * u z) * hdiv' -
    z.im ^ (m₁ + 1) * fderiv ℝ u z 1 * hsymm +
    (1 / 2 : ℝ) * (fderiv ℝ u z 1) ^ 2 * hpow

private def wFluxRem (m₁ m₂ : ℕ) (u : ℂ → ℝ) (F : ℝ → ℝ) (Γ : ℝ → ℂ) (τ : ℝ) : ℝ :=
  (Γ τ).im * F (u (Γ τ)) * (deriv Γ τ).re +
    ((Γ τ).im * fderiv ℝ u (Γ τ) Complex.I *
        fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
          (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) Γ τ -
      (1 / 2 : ℝ) * (Γ τ).im * gellerstedtQuadraticForm m₁ m₂ u (Γ τ) * (deriv Γ τ).re)

private lemma theorem6_I01 {m₁ m₂ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0) {U : Set ℂ} {u : ℂ → ℝ}
    {F : ℝ → ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hfill_sub : filledHull ((tricomiDomain4 m₁ m₂ hy₀).boundaryLoop '' uIcc 0 3) ⊆ U)
    (hu_sigma : ∀ t ∈ Icc (0 : ℝ) 1, u ((tricomiDomain4 m₁ m₂ hy₀).boundaryLoop t) = 0) :
    ∫ t in (0 : ℝ)..1,
      fluxFun (wFluxX m₁ m₂ u) (wFluxY m₁ m₂ u F)
        (tricomiDomain4 m₁ m₂ hy₀).boundaryLoop t = 0 := by
  let D := tricomiDomain4 m₁ m₂ hy₀
  have hae : EqOn (fluxFun (wFluxX m₁ m₂ u) (wFluxY m₁ m₂ u F) D.boundaryLoop) 0 (Ioo 0 1) :=
    fun t ht ↦ by
      have hleft : EqOn D.boundaryLoop (fun s : ℝ ↦ (⟨0, 2 * y₀ * s⟩ : ℂ)) (Ioo 0 1) :=
        fun s hs ↦ by
          simp only [D.boundaryLoop_def, hs.2.le, ↓reduceIte]
          dsimp only [D]
          rw [tricomiDomain4_leftArc]
      have hgd : HasDerivAt D.boundaryLoop ⟨0, 2 * y₀⟩ t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ (⟨0, 2 * y₀ * s⟩ : ℂ)) ⟨0, 2 * y₀⟩ t := by
          have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const
            (⟨0, 2 * y₀⟩ : ℂ)
          refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ Complex.ext
            (by simp) (by simp [mul_comm]))).congr_deriv (Complex.ext (by simp) (by simp))
        exact hlin.congr_of_eventuallyEq (eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo 0 1, isOpen_Ioo.mem_nhds ht, fun s hs ↦ hleft hs⟩)
      have hmem : D.boundaryLoop t ∈ U :=
        hfill_sub (subset_filledHull ⟨t, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸
          ⟨ht.1.le, by linarith [ht.2]⟩, rfl⟩)
      have hud : DifferentiableAt ℝ u (D.boundaryLoop t) :=
        ((hu _ hmem).contDiffAt (hU.mem_nhds hmem)).differentiableAt (by norm_num)
      have hcomp : deriv (u ∘ D.boundaryLoop) t = 0 := by
        have hev : u ∘ D.boundaryLoop =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo 0 1, isOpen_Ioo.mem_nhds ht, fun s hs ↦ hu_sigma s (Ioo_subset_Icc_self hs)⟩
        rw [hev.deriv_eq, deriv_const']
      have huI : fderiv ℝ u (D.boundaryLoop t) Complex.I = 0 := by
        have h0 := (hud.hasFDerivAt.comp_hasDerivAt t hgd).deriv
        have hsm : (⟨0, 2 * y₀⟩ : ℂ) = (2 * y₀) • Complex.I :=
          Complex.ext (by simp [Complex.real_smul]) (by simp [Complex.real_smul])
        rw [hcomp, hsm, map_smul, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left (by linarith)
      have hre0 : (deriv D.boundaryLoop t).re = 0 := by rw [hgd.deriv]
      have hu0 : u (D.boundaryLoop t) = 0 := hu_sigma t (Ioo_subset_Icc_self ht)
      rw [fluxFun_apply, Pi.zero_apply]
      dsimp [wFluxX, wFluxWeight]
      rw [huI, hu0, hre0]
      ring
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hae ht

private lemma theorem6_I12 {m₁ m₂ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0) (hm₁ : Odd m₁)
    {U : Set ℂ} {u : ℂ → ℝ} {F : ℝ → ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hF0 : F 0 = 0)
    (hfill_sub : filledHull ((tricomiDomain4 m₁ m₂ hy₀).boundaryLoop '' uIcc 0 3) ⊆ U)
    (hu_AC : ∀ t ∈ Icc (1 : ℝ) 2, u ((tricomiDomain4 m₁ m₂ hy₀).boundaryLoop t) = 0) :
    ∫ t in (1 : ℝ)..2,
      fluxFun (wFluxX m₁ m₂ u) (wFluxY m₁ m₂ u F)
        (tricomiDomain4 m₁ m₂ hy₀).boundaryLoop t = 0 := by
  let D := tricomiDomain4 m₁ m₂ hy₀
  let X := wFluxX m₁ m₂ u
  let Y := wFluxY m₁ m₂ u F
  let Γ₁ := paramAC3 m₁ m₂ y₀
  have hΓ₁_cd := contDiff_paramAC3 m₁ m₂ y₀
  have heq : EqOn D.boundaryLoop (fun t ↦ Γ₁ (t - 1)) (Ioo 1 2) := fun t ht ↦ by
    simp only [D.boundaryLoop_def, show ¬(t ≤ 1) by linarith [ht.1],
      show t ≤ 2 by linarith [ht.2], ↓reduceIte, Γ₁]
  have hsub : ∫ t in (1 : ℝ)..2, fluxFun X Y D.boundaryLoop t =
      ∫ s in (0 : ℝ)..1, fluxFun X Y Γ₁ s := by
    have heq_on : EqOn (fluxFun X Y D.boundaryLoop) (fun t ↦ fluxFun X Y Γ₁ (t - 1))
        (Ioo 1 2) := fun t ht ↦ by
      have hs : t - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hΓd : DifferentiableAt ℝ Γ₁ (t - 1) :=
        (hΓ₁_cd.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hs.1 hs.2)
      have hd : deriv D.boundaryLoop t = deriv Γ₁ (t - 1) := by
        have h1 : HasDerivAt D.boundaryLoop (deriv Γ₁ (t - 1)) t :=
          ((hΓd.hasDerivAt.scomp t ((hasDerivAt_id t).sub_const 1)).congr_deriv
            (one_smul ℝ _)).congr_of_eventuallyEq (eventuallyEq_iff_exists_mem.mpr
            ⟨Ioo 1 2, isOpen_Ioo.mem_nhds ht, fun r hr ↦ heq hr⟩)
        exact h1.deriv
      dsimp only
      rw [fluxFun_apply, fluxFun_apply, heq ht, hd]
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo heq_on, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num)]
    simpa only [sub_self, show (2 : ℝ) - 1 = 1 by norm_num] using
      intervalIntegral.integral_comp_sub_right (fun s ↦ fluxFun X Y Γ₁ s) 1 (a := 1) (b := 2)
  have hae : EqOn (fluxFun X Y Γ₁) 0 (Ioo 0 1) := fun s hs ↦ by
    have hchar := isGellerstedtCharacteristic_paramAC3 (m₁ := m₁) (m₂ := m₂) hm₁ hy₀ hs
    have hre_deriv : deriv (fun r ↦ (Γ₁ r).re) s = 2 * vertexC3X m₁ m₂ y₀ * s := by
      have hd : HasDerivAt (fun r ↦ (Γ₁ r).re) (2 * vertexC3X m₁ m₂ y₀ * s) s :=
        ((((hasDerivAt_pow 2 s).const_mul (vertexC3X m₁ m₂ y₀)).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ by dsimp only [Γ₁]; rw [paramAC3_apply])).congr_deriv
          (by push_cast; ring))
      exact hd.deriv
    have hnz : deriv (fun r ↦ (Γ₁ r).re) s ≠ 0 ∨ deriv (fun r ↦ (Γ₁ r).im) s ≠ 0 :=
      Or.inl (by rw [hre_deriv]; exact mul_ne_zero (mul_ne_zero two_ne_zero
        (vertexC3X_pos hy₀).ne') hs.1.ne')
    have hmem : Γ₁ s ∈ U :=
      hfill_sub (subset_filledHull ⟨s + 1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸
        ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
        simp only [TricomiDomain3.boundaryLoop_def, show ¬(s + 1 ≤ 1) by linarith [hs.1],
          show s + 1 ≤ 2 by linarith [hs.2], ↓reduceIte, add_sub_cancel_right, Γ₁]⟩)
    have hud : DifferentiableAt ℝ u (Γ₁ s) :=
      ((hu _ hmem).contDiffAt (hU.mem_nhds hmem)).differentiableAt (by norm_num)
    have hΓ₁d : DifferentiableAt ℝ Γ₁ s :=
      (hΓ₁_cd.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hs.1 hs.2)
    have hu0 : u (Γ₁ s) = 0 := by
      have heq_b : D.boundaryLoop (s + 1) = Γ₁ s := by
        simp only [D.boundaryLoop_def, show ¬(s + 1 ≤ 1) by linarith [hs.1],
          show s + 1 ≤ 2 by linarith [hs.2], ↓reduceIte, add_sub_cancel_right, Γ₁]
      rw [← heq_b]
      exact hu_AC (s + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdir : deriv (u ∘ Γ₁) s = 0 := by
      have hev : u ∘ Γ₁ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hs, fun r hr ↦ by
          have heq_r : D.boundaryLoop (r + 1) = Γ₁ r := by
            simp only [D.boundaryLoop_def, show ¬(r + 1 ≤ 1) by linarith [hr.1],
              show r + 1 ≤ 2 by linarith [hr.2], ↓reduceIte, add_sub_cancel_right, Γ₁]
          dsimp only [Function.comp_apply]
          rw [← heq_r]
          exact hu_AC (r + 1) ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
      rw [hev.deriv_eq, deriv_const']
    obtain ⟨hQ0, hF0'⟩ := gellerstedtQuadraticForm_and_flux_eq_zero_of_characteristic_zero
      hchar hnz hud hΓ₁d hdir
    rw [Pi.zero_apply, fluxFun_wflux_split, hu0, hF0, hQ0, hF0']
    ring
  rw [hsub, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hae hs

private lemma theorem6_I23_rem_nonneg {m₁ m₂ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0) (hm₁ : Odd m₁)
    {u : ℂ → ℝ} {F : ℝ → ℝ} (hF_nn : ∀ r, 0 ≤ F r) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    0 ≤ wFluxRem m₁ m₂ u F (paramBC3 m₁ m₂ y₀) τ := by
  let Γ := paramBC3 m₁ m₂ y₀
  have hΓ_cd := contDiff_paramBC3 m₁ m₂ y₀
  let A := vertexC3X m₁ m₂ y₀
  let B := vertexC3Y m₁ y₀
  have hA_pos : 0 < A := vertexC3X_pos hy₀
  have hB_neg : B < 0 := vertexC3Y_neg hy₀
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hdx_eq : (deriv Γ τ).re = -(((m₁ : ℝ) + 2) * A * (1 - τ) ^ (m₁ + 1)) := by
    have hrx : HasDerivAt (fun s : ℝ ↦ (Γ s).re)
        (-(((m₁ : ℝ) + 2) * A * (1 - τ) ^ (m₁ + 1))) τ := by
      have hd1 := ((hasDerivAt_pow (m₁ + 2) (1 - τ)).comp τ
        ((hasDerivAt_id τ).const_sub 1)).const_mul A
      refine (hd1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only [Γ, A]; rw [paramBC3_apply]; rfl)).congr_deriv ?_
      push_cast; ring
    have hdΓ := hΓ_cd.differentiable one_ne_zero τ
    have hre_deriv : (deriv Γ τ).re = deriv (fun s : ℝ ↦ (Γ s).re) τ :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hdΓ.hasDerivAt).deriv.symm
    rw [hre_deriv, hrx.deriv]
  have hdx_neg : (deriv Γ τ).re < 0 := by
    rw [hdx_eq]
    have hpos : 0 < ((m₁ : ℝ) + 2) * A * (1 - τ) ^ (m₁ + 1) := by positivity
    linarith
  have hdy_eq : (deriv Γ τ).im = -(((m₂ : ℝ) + 2) * B * (1 - τ) ^ (m₂ + 1)) := by
    have hry : HasDerivAt (fun s : ℝ ↦ (Γ s).im)
        (-(((m₂ : ℝ) + 2) * B * (1 - τ) ^ (m₂ + 1))) τ := by
      have hd1 := ((hasDerivAt_pow (m₂ + 2) (1 - τ)).comp τ
        ((hasDerivAt_id τ).const_sub 1)).const_mul B
      refine (hd1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only [Γ, B]; rw [paramBC3_apply]; rfl)).congr_deriv ?_
      push_cast; ring
    have hdΓ := hΓ_cd.differentiable one_ne_zero τ
    have him_deriv : (deriv Γ τ).im = deriv (fun s : ℝ ↦ (Γ s).im) τ :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hdΓ.hasDerivAt).deriv.symm
    rw [him_deriv, hry.deriv]
  have hy_neg : (Γ τ).im < 0 := by
    dsimp only [Γ]
    rw [paramBC3_apply]
    exact mul_neg_of_neg_of_pos hB_neg (pow_pos h1τ _)
  have hterm1 : 0 ≤ (Γ τ).im * F (u (Γ τ)) * (deriv Γ τ).re :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hy_neg.le (hF_nn _)) hdx_neg.le
  have hchar_eq : (Γ τ).im ^ m₁ * (deriv Γ τ).im ^ 2 +
      (Γ τ).re ^ m₂ * (deriv Γ τ).re ^ 2 = 0 := by
    dsimp only [Γ]
    rw [paramBC3_apply, hdx_eq, hdy_eq]
    dsimp only
    have hbal := domain3_BC_balance (m₁ := m₁) (m₂ := m₂) hm₁ hy₀
    have he1 : (1 - τ) ^ ((m₂ + 2) * m₁) * (1 - τ) ^ (2 * (m₂ + 1)) =
        (1 - τ) ^ (2 * m₁ + 2 * m₂ + m₁ * m₂ + 2) := by
      rw [← pow_add]; congr 1; ring
    have he2 : (1 - τ) ^ ((m₁ + 2) * m₂) * (1 - τ) ^ (2 * (m₁ + 1)) =
        (1 - τ) ^ (2 * m₁ + 2 * m₂ + m₁ * m₂ + 2) := by
      rw [← pow_add]; congr 1; ring
    calc (B * (1 - τ) ^ (m₂ + 2)) ^ m₁ * (-(((m₂ : ℝ) + 2) * B * (1 - τ) ^ (m₂ + 1))) ^ 2 +
          (A * (1 - τ) ^ (m₁ + 2)) ^ m₂ * (-(((m₁ : ℝ) + 2) * A * (1 - τ) ^ (m₁ + 1))) ^ 2
        = ((m₂ : ℝ) + 2) ^ 2 * (B ^ m₁ * B ^ 2) *
              ((1 - τ) ^ ((m₂ + 2) * m₁) * (1 - τ) ^ (2 * (m₂ + 1))) +
            ((m₁ : ℝ) + 2) ^ 2 * (A ^ m₂ * A ^ 2) *
              ((1 - τ) ^ ((m₁ + 2) * m₂) * (1 - τ) ^ (2 * (m₁ + 1))) := by
          simp only [mul_pow, ← pow_mul]; ring
      _ = (((m₂ : ℝ) + 2) ^ 2 * B ^ (m₁ + 2) + ((m₁ : ℝ) + 2) ^ 2 * A ^ (m₂ + 2)) *
            (1 - τ) ^ (2 * m₁ + 2 * m₂ + m₁ * m₂ + 2) := by
          rw [← pow_add B m₁ 2, ← pow_add A m₂ 2, he1, he2]; ring
      _ = 0 := by
          dsimp only [A, B]
          have hzero : ((m₂ : ℝ) + 2) ^ 2 * vertexC3Y m₁ y₀ ^ (m₁ + 2) +
              ((m₁ : ℝ) + 2) ^ 2 * vertexC3X m₁ m₂ y₀ ^ (m₂ + 2) = 0 := by linarith [hbal]
          rw [hzero, zero_mul]
  have hmul_quad : 2 * (deriv Γ τ).re *
      ((Γ τ).im * fderiv ℝ u (Γ τ) Complex.I *
          fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
            (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) Γ τ -
        (1 / 2 : ℝ) * (Γ τ).im * gellerstedtQuadraticForm m₁ m₂ u (Γ τ) * (deriv Γ τ).re) ≤ 0 := by
    have hident : 2 * (deriv Γ τ).re *
        ((Γ τ).im * fderiv ℝ u (Γ τ) Complex.I *
            fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
              (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) Γ τ -
          (1 / 2 : ℝ) * (Γ τ).im * gellerstedtQuadraticForm m₁ m₂ u (Γ τ) * (deriv Γ τ).re) =
        -(Γ τ).im * (Γ τ).im ^ m₁ *
          ((deriv Γ τ).re * fderiv ℝ u (Γ τ) 1 +
            (deriv Γ τ).im * fderiv ℝ u (Γ τ) Complex.I) ^ 2 +
        (Γ τ).im * (fderiv ℝ u (Γ τ) Complex.I) ^ 2 *
          ((Γ τ).im ^ m₁ * (deriv Γ τ).im ^ 2 + (Γ τ).re ^ m₂ * (deriv Γ τ).re ^ 2) := by
      rw [fluxFun_apply, gellerstedtFlux_re, gellerstedtFlux_im, gellerstedtQuadraticForm_apply]
      ring
    rw [hident, hchar_eq, mul_zero, add_zero]
    have hym1 : (Γ τ).im ^ m₁ < 0 := hm₁.pow_neg hy_neg
    have hpos_coef : -(Γ τ).im * (Γ τ).im ^ m₁ < 0 := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg hpos_coef.le (sq_nonneg _)
  have hterm2 : 0 ≤ (Γ τ).im * fderiv ℝ u (Γ τ) Complex.I *
      fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
        (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) Γ τ -
      (1 / 2 : ℝ) * (Γ τ).im * gellerstedtQuadraticForm m₁ m₂ u (Γ τ) * (deriv Γ τ).re :=
    nonneg_of_mul_nonpos_right hmul_quad (by linarith)
  exact add_nonneg hterm1 hterm2

private lemma theorem6_I23 {m₁ m₂ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0) (hm₁ : Odd m₁)
    {U : Set ℂ} {u : ℂ → ℝ} {F : ℝ → ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hF_cd : ContDiff ℝ 1 F) (hF_nn : ∀ r, 0 ≤ F r)
    (hfill_sub : filledHull ((tricomiDomain4 m₁ m₂ hy₀).boundaryLoop '' uIcc 0 3) ⊆ U)
    (hu_AC : ∀ t ∈ Icc (1 : ℝ) 2, u ((tricomiDomain4 m₁ m₂ hy₀).boundaryLoop t) = 0) :
    0 ≤ ∫ t in (2 : ℝ)..3,
      fluxFun (wFluxX m₁ m₂ u) (wFluxY m₁ m₂ u F)
        (tricomiDomain4 m₁ m₂ hy₀).boundaryLoop t := by
  let D := tricomiDomain4 m₁ m₂ hy₀
  let X := wFluxX m₁ m₂ u
  let Y := wFluxY m₁ m₂ u F
  let Γ := paramBC3 m₁ m₂ y₀
  have hΓ_cd := contDiff_paramBC3 m₁ m₂ y₀
  obtain ⟨hX_cd, hY_cd⟩ := wflux_contDiffOn (m₁ := m₁) (m₂ := m₂) hU hu hF_cd
  have heq : EqOn D.boundaryLoop (fun t ↦ Γ (t - 2)) (Ioo 2 3) := fun t ht ↦ by
    simp only [D.boundaryLoop_def, show ¬(t ≤ 1) by linarith [ht.1],
      show ¬(t ≤ 2) by linarith [ht.1], ↓reduceIte, Γ]
  have hsub : ∫ t in (2 : ℝ)..3, fluxFun X Y D.boundaryLoop t =
      ∫ τ in (0 : ℝ)..1, fluxFun X Y Γ τ := by
    have heq_on : EqOn (fluxFun X Y D.boundaryLoop) (fun t ↦ fluxFun X Y Γ (t - 2))
        (Ioo 2 3) := fun t ht ↦ by
      have hΓd : DifferentiableAt ℝ Γ (t - 2) := hΓ_cd.differentiable one_ne_zero (t - 2)
      have hd : deriv D.boundaryLoop t = deriv Γ (t - 2) := by
        have h1 : HasDerivAt D.boundaryLoop (deriv Γ (t - 2)) t :=
          ((hΓd.hasDerivAt.scomp t ((hasDerivAt_id t).sub_const 2)).congr_deriv
            (one_smul ℝ _)).congr_of_eventuallyEq (eventuallyEq_iff_exists_mem.mpr
            ⟨Ioo 2 3, isOpen_Ioo.mem_nhds ht, fun s hs ↦ heq hs⟩)
        exact h1.deriv
      dsimp only
      rw [fluxFun_apply, fluxFun_apply, heq ht, hd]
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo heq_on, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num)]
    simpa only [sub_self, show (3 : ℝ) - 2 = 1 by norm_num] using
      intervalIntegral.integral_comp_sub_right (fun τ ↦ fluxFun X Y Γ τ) 2 (a := 2) (b := 3)
  have hmaps : MapsTo Γ (Icc 0 1) U := fun τ hτ ↦ by
    refine hfill_sub (subset_filledHull ⟨τ + 2,
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩)
    rcases hτ.1.eq_or_lt with rfl | hpos
    · simp only [zero_add, TricomiDomain3.boundaryLoop_def, show ¬((2 : ℝ) ≤ 1) by norm_num,
        le_rfl, ↓reduceIte, show (2 : ℝ) - 1 = 1 by norm_num, paramAC3_one, paramBC3_zero, Γ]
    · simp only [TricomiDomain3.boundaryLoop_def, show ¬(τ + 2 ≤ 1) by linarith,
        show ¬(τ + 2 ≤ 2) by linarith, ↓reduceIte, add_sub_cancel_right, Γ]
  let n : ℕ := m₁ + m₂ + m₁ * m₂
  let c : ℝ := (n : ℝ)
  have hc : 1 ≤ c := by
    have hm1_pos : 1 ≤ m₁ := hm₁.pos
    dsimp only [c]
    exact_mod_cast (by dsimp [n]; omega : 1 ≤ n)
  let κ : ℝ := (((m₂ : ℝ) + 2) * vertexC3Y m₁ y₀ ^ (m₁ + 1)) /
    (((m₁ : ℝ) + 2) * vertexC3X m₁ m₂ y₀)
  have hκ_pos : 0 ≤ κ := by
    have hx_pos := vertexC3X_pos (m₁ := m₁) (m₂ := m₂) hy₀
    have hy_neg := vertexC3Y_neg (m₁ := m₁) hy₀
    have hpow : 0 < vertexC3Y m₁ y₀ ^ (m₁ + 1) := (hm₁.add_odd odd_one).pow_pos hy_neg.ne
    exact div_nonneg (by positivity) (by positivity)
  let V : Set ℝ := Γ ⁻¹' U
  have hV : IsOpen V := hU.preimage hΓ_cd.continuous
  have hφ : ContDiffOn ℝ 1 (u ∘ Γ) V :=
    (hu.of_le (by norm_num)).comp hΓ_cd.contDiffOn fun _ h ↦ h
  have hφ0 : (u ∘ Γ) 0 = 0 := by
    have hC' : Γ 0 = D.boundaryLoop 2 := by
      simp only [Γ, paramBC3_zero, D.boundaryLoop_def, show ¬((2 : ℝ) ≤ 1) by norm_num, le_rfl,
        ↓reduceIte, show (2 : ℝ) - 1 = 1 by norm_num, paramAC3_one]
    change u (Γ 0) = 0
    rw [hC']
    exact hu_AC 2 (by norm_num)
  obtain ⟨hint_lin, _, hibp⟩ := ibp_oneSub_pow_mul_deriv hc hV hmaps hφ hφ0
  let rem : ℝ → ℝ := wFluxRem m₁ m₂ u F Γ
  let lin : ℝ → ℝ := fun τ ↦ (κ / 2) * ((1 - τ) ^ c * (u ∘ Γ) τ * deriv (u ∘ Γ) τ)
  have hsplit_Γ : EqOn (fluxFun X Y Γ) (fun τ ↦ rem τ + lin τ) (Ioo 0 1) := fun τ hτ ↦ by
    have hmem : Γ τ ∈ U := hmaps (Ioo_subset_Icc_self hτ)
    have hud : DifferentiableAt ℝ u (Γ τ) :=
      ((hu _ hmem).contDiffAt (hU.mem_nhds hmem)).differentiableAt (by norm_num)
    have hr : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) τ := (hasDerivAt_id τ).const_sub 1
    have hflux := fluxFun_gellerstedtFlux_poly_arc (paramBC3_apply m₁ m₂ y₀) hr hud
      (domain3_BC_balance hm₁ hy₀)
    have hflux_div : fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
        (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) Γ τ =
        -κ * (1 - τ) ^ n * deriv (u ∘ Γ) τ := by
      dsimp only [κ, n, Γ] at hflux ⊢
      have hX_ne : vertexC3X m₁ m₂ y₀ ≠ 0 := (vertexC3X_pos hy₀).ne'
      field_simp [hX_ne]
      linarith [hflux]
    rw [fluxFun_wflux_split]
    dsimp only [rem, wFluxRem, lin]
    rw [hflux_div, show c = (n : ℝ) from rfl, Real.rpow_natCast]
    change _ = _ + (κ / 2) * ((1 - τ) ^ n * u (Γ τ) * deriv (u ∘ Γ) τ)
    ring
  have hrem_int : IntervalIntegrable rem volume 0 1 := by
    have hΓ_cont : IntervalIntegrable (fluxFun X Y Γ) volume 0 1 := by
      have hX_cont : ContinuousOn X U := hX_cd.continuousOn
      have hY_cont : ContinuousOn Y U := hY_cd.continuousOn
      have hd : Continuous (deriv Γ) := (contDiff_one_iff_deriv.mp hΓ_cd).2
      have hfc : ContinuousOn (fluxFun X Y Γ) (Icc 0 1) := by
        rw [show fluxFun X Y Γ = fun τ ↦
            X (Γ τ) * (deriv Γ τ).im - Y (Γ τ) * (deriv Γ τ).re from
          funext (fluxFun_apply X Y Γ)]
        exact ((hX_cont.comp hΓ_cd.continuous.continuousOn hmaps).mul
            (Complex.continuous_im.comp hd).continuousOn).sub
          ((hY_cont.comp hΓ_cd.continuous.continuousOn hmaps).mul
            (Complex.continuous_re.comp hd).continuousOn)
      exact hfc.intervalIntegrable_of_Icc zero_le_one
    have hlin_int : IntervalIntegrable lin volume 0 1 := hint_lin.const_mul (κ / 2)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (hΓ_cont.sub hlin_int)).congr_fun
        (fun τ hτ ↦ sub_eq_iff_eq_add.mpr (hsplit_Γ hτ)) measurableSet_Ioo)
  have hlin_nn : 0 ≤ ∫ τ in (0 : ℝ)..1, lin τ := by
    dsimp only [lin]
    rw [intervalIntegral.integral_const_mul]
    change 0 ≤ (κ / 2) * ∫ τ in (0 : ℝ)..1, (1 - τ) ^ c * (u ∘ Γ) τ * deriv (u ∘ Γ) τ
    rw [hibp]
    have hsq_nn : 0 ≤ ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (c - 1) * ((u ∘ Γ) τ) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [hτ.2]) _) (sq_nonneg _)
    positivity
  have hrem_int_nn : 0 ≤ ∫ τ in (0 : ℝ)..1, rem τ := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦ theorem6_I23_rem_nonneg hy₀ hm₁ hF_nn hτ
  have heq_int : ∫ τ in (0 : ℝ)..1, fluxFun X Y Γ τ =
      (∫ τ in (0 : ℝ)..1, rem τ) + ∫ τ in (0 : ℝ)..1, lin τ := by
    rw [← intervalIntegral.integral_add hrem_int (hint_lin.const_mul (κ / 2)),
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hsplit_Γ
  rw [hsub, heq_int]
  exact add_nonneg hrem_int_nn hlin_nn

private lemma theorem6_dom_le {m₁ m₂ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0) (hm₁ : Odd m₁)
    {U : Set ℂ} {u : ℂ → ℝ} (hU : IsOpen U)
    (hregion : closure (tricomiDomain4 m₁ m₂ hy₀).domain ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) {α : ℝ} (hα_pos : 0 < α)
    (hpde : ∀ z ∈ (tricomiDomain4 m₁ m₂ hy₀).domain,
      gellerstedtOp m₁ m₂ u z = u z * |u z| ^ (α - 1)) :
    ∀ z ∈ (tricomiDomain4 m₁ m₂ hy₀).domain,
      planarDiv (wFluxX m₁ m₂ u) (wFluxY m₁ m₂ u (powPrim α)) z ≤
        -(1 / 2 + 1 / (α + 1)) * |u z| ^ (α + 1) := fun z hz ↦ by
  have hzU : z ∈ U := subset_closure.trans hregion hz
  have hF_cd : ContDiff ℝ 1 (powPrim α) := contDiff_powPrim hα_pos
  have hF' : ∀ r, deriv (powPrim α) r = powNonlin α r := fun r ↦ (hasDerivAt_powPrim hα_pos r).deriv
  rw [planarDiv_wflux_eq hU hu hF_cd hF' hzU, hpde z hz]
  have hz_im : z.im < 0 := ((mem_tricomiDomain4_domain_iff m₁ m₂ hy₀ z).mp hz).2.1
  have hpow_neg : z.im ^ m₁ < 0 := hm₁.pow_neg hz_im
  have h1 : ((m₁ : ℝ) + 2) / 2 * z.im ^ m₁ * (fderiv ℝ u z 1) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hpow_neg.le)
      (sq_nonneg _)
  have heq_uf : (z.im * fderiv ℝ u z Complex.I - 1 / 2 * u z) * (u z * |u z| ^ (α - 1)) -
      z.im * powNonlin α (u z) * fderiv ℝ u z Complex.I - powPrim α (u z) =
      -(1 / 2 + 1 / (α + 1)) * |u z| ^ (α + 1) := by
    have hf_eq : powNonlin α (u z) = u z * |u z| ^ (α - 1) := powNonlin_apply α (u z)
    have hF_eq : powPrim α (u z) = |u z| ^ (α + 1) / (α + 1) := powPrim_apply α (u z)
    have hm := mul_powNonlin hα_pos (u z)
    rw [powNonlin_apply] at hm
    rw [hf_eq, hF_eq]
    calc (z.im * fderiv ℝ u z Complex.I - 1 / 2 * u z) * (u z * |u z| ^ (α - 1)) -
          z.im * (u z * |u z| ^ (α - 1)) * fderiv ℝ u z Complex.I -
          |u z| ^ (α + 1) / (α + 1)
        = -(1 / 2 : ℝ) * (u z * (u z * |u z| ^ (α - 1))) - |u z| ^ (α + 1) / (α + 1) := by ring
      _ = -(1 / 2 : ℝ) * |u z| ^ (α + 1) - |u z| ^ (α + 1) / (α + 1) := by rw [hm]
      _ = _ := by ring
  linarith [h1, heq_uf]

/-- **Theorem 6 (`\label{T6}`, `L1064–1074`)**: on `Ω₄ = tricomiDomain4 m₁ m₂ hy₀` (`Odd m₁`,
`y₀ < 0`), for every `0 < α`, every regular solution `u ∈ C²(U)` of
`gellerstedtOp m₁ m₂ u = u |u|^{α - 1}` in `Ω₄` vanishing on `σ₃ ∪ AC''` satisfies `u = 0` on `Ω₄`.

This formalization corrects the boundary sign reversal in Steps 4–5 of `arXiv:2411.03970v1`
(`L1095–1102`) using the valid `W = y u_y - (1/2) u` Pohožaev multiplier, and removes the
redundant `Even m₂`, `AC` vs `AC''` typo, and `criticalPower m₁ m₂ < α` hypotheses. -/
theorem theorem6 {m₁ m₂ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0) (hm₁ : Odd m₁)
    {U : Set ℂ} {u : ℂ → ℝ} (hU : IsOpen U)
    (hregion : closure (tricomiDomain4 m₁ m₂ hy₀).domain ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) {α : ℝ} (hα_pos : 0 < α)
    (hpde : ∀ z ∈ (tricomiDomain4 m₁ m₂ hy₀).domain,
      gellerstedtOp m₁ m₂ u z = u z * |u z| ^ (α - 1))
    (hu_sigma : ∀ t ∈ Icc (0 : ℝ) 1, u ((tricomiDomain4 m₁ m₂ hy₀).boundaryLoop t) = 0)
    (hu_AC : ∀ t ∈ Icc (1 : ℝ) 2, u ((tricomiDomain4 m₁ m₂ hy₀).boundaryLoop t) = 0) :
    ∀ z ∈ (tricomiDomain4 m₁ m₂ hy₀).domain, u z = 0 := by
  let D := tricomiDomain4 m₁ m₂ hy₀
  let F := powPrim α
  let f := powNonlin α
  have hF_cd : ContDiff ℝ 1 F := contDiff_powPrim hα_pos
  have hF' : ∀ r, deriv F r = f r := fun r ↦ (hasDerivAt_powPrim hα_pos r).deriv
  have hF0 : F 0 = 0 := powPrim_zero hα_pos
  have hF_nn : ∀ r, 0 ≤ F r := fun r ↦ by
    dsimp [F]; rw [powPrim_apply]
    exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
  obtain ⟨_, huf_int, _, _, _⟩ := theorem3 D hy₀ hm₁ hU hregion hu hF_cd hF' hF0
    (fun z hz ↦ (hpde z hz).trans (powNonlin_apply α (u z)).symm) hu_sigma hu_AC
  let X : ℂ → ℝ := wFluxX m₁ m₂ u
  let Y : ℂ → ℝ := wFluxY m₁ m₂ u F
  obtain ⟨hX_cd, hY_cd⟩ := wflux_contDiffOn (m₁ := m₁) (m₂ := m₂) hU hu hF_cd
  have hC : IsJordanCurve (D.boundaryLoop '' uIcc 0 3) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    exact isJordanCurve_image_Icc (by norm_num)
      (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ D.boundaryLoop_isPiecewiseC1On.continuousOn)
      (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) (D.boundaryLoop_injOn hy₀)
  have hcl : filledHull (D.boundaryLoop '' uIcc 0 3) = closure D.domain := by
    rw [D.domain_def, hC.closure_filledHull_sdiff]
  have hfill_sub : filledHull (D.boundaryLoop '' uIcc 0 3) ⊆ U := hcl ▸ hregion
  have hAC := D.boundaryLoop_isPiecewiseC1On.absolutelyContinuousOnInterval
  obtain ⟨hint_bdry, hint_dom, hgreen⟩ := green_ac_flux_jordan (by norm_num : (0 : ℝ) < 3) hAC
    (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) (D.boundaryLoop_injOn hy₀)
    hU hfill_sub hX_cd hY_cd
  have hflux_eq := funext (fluxFun_apply X Y D.boundaryLoop)
  have hdiv_eq : (fun z ↦ fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I) = planarDiv X Y :=
    (funext (planarDiv_apply X Y)).symm
  rw [← hflux_eq, hdiv_eq, ← D.domain_def, D.jordanSign_boundaryLoop_eq_one hy₀,
    Int.cast_one, one_mul] at hgreen
  rw [← hflux_eq] at hint_bdry
  rw [hdiv_eq, ← D.domain_def] at hint_dom
  have hint01 : IntervalIntegrable (fluxFun X Y D.boundaryLoop) volume 0 1 :=
    hint_bdry.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hint12 : IntervalIntegrable (fluxFun X Y D.boundaryLoop) volume 1 2 :=
    hint_bdry.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hint23 : IntervalIntegrable (fluxFun X Y D.boundaryLoop) volume 2 3 :=
    hint_bdry.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hsplit : ∫ t in (0 : ℝ)..3, fluxFun X Y D.boundaryLoop t =
      (∫ t in (0 : ℝ)..1, fluxFun X Y D.boundaryLoop t) +
        (∫ t in (1 : ℝ)..2, fluxFun X Y D.boundaryLoop t) +
        ∫ t in (2 : ℝ)..3, fluxFun X Y D.boundaryLoop t := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint01 hint12,
      intervalIntegral.integral_add_adjacent_intervals (hint01.trans hint12) hint23]
  have hflux_nn : 0 ≤ ∫ z in D.domain, planarDiv X Y z := by
    rw [← hgreen, hsplit, theorem6_I01 hy₀ hU hu hfill_sub hu_sigma,
      theorem6_I12 hy₀ hm₁ hU hu hF0 hfill_sub hu_AC, zero_add, zero_add]
    exact theorem6_I23 hy₀ hm₁ hU hu hF_cd hF_nn hfill_sub hu_AC
  have huf_eq : (fun z ↦ u z * f (u z)) = fun z ↦ |u z| ^ (α + 1) :=
    funext fun z ↦ mul_powNonlin hα_pos (u z)
  have hint_u : IntegrableOn (fun z ↦ |u z| ^ (α + 1)) D.domain := by
    rwa [← huf_eq]
  have hint_rhs : IntegrableOn (fun z ↦ -(1 / 2 + 1 / (α + 1)) * |u z| ^ (α + 1)) D.domain :=
    hint_u.const_mul _
  have hmono := setIntegral_mono_on hint_dom hint_rhs (by
    rw [D.domain_def]
    exact (isOpen_filledHull_sdiff_image (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸
      D.boundaryLoop_isPiecewiseC1On.continuousOn)).measurableSet)
    (theorem6_dom_le hy₀ hm₁ hU hregion hu hα_pos hpde)
  rw [integral_const_mul] at hmono
  have hneg_coeff : -(1 / 2 + 1 / (α + 1)) < 0 := neg_neg_of_pos (by positivity)
  have hle : ∫ z in D.domain, |u z| ^ (α + 1) ≤ 0 := by
    by_contra hgt
    push Not at hgt
    linarith [mul_neg_of_neg_of_pos hneg_coeff hgt, hflux_nn, hmono]
  have hΩ : IsOpen D.domain := by
    rw [D.domain_def]
    exact isOpen_filledHull_sdiff_image
      (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ D.boundaryLoop_isPiecewiseC1On.continuousOn)
  exact eq_zero_of_integral_abs_rpow_le_zero hΩ
    (hu.continuousOn.mono ((subset_closure).trans hregion)) hint_u hle

private lemma jordan_domain_nonempty {γ : ℝ → ℂ} {dom : Set ℂ}
    (hdom : dom = filledHull (γ '' uIcc 0 3) \ (γ '' uIcc 0 3))
    (hpw : IsPiecewiseC1On γ 0 3) (h03 : γ 0 = γ 3) (hinj : InjOn γ (Ico 0 3)) :
    dom.Nonempty := by
  have hC : IsJordanCurve (γ '' uIcc 0 3) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    exact isJordanCurve_image_Icc (by norm_num)
      (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ hpw.continuousOn) h03 hinj
  rw [hdom]
  exact hC.nonempty_filledHull_sdiff

/-- Joint hypothesis non-vacuity witness for `theorem4` and `theoremB` on
`modelTricomiDomain1 1 4`. -/
theorem nonvacuity_theorem4 :
    let hx₀ : (-1 : ℝ) < 0 := by norm_num
    let D := modelTricomiDomain1 1 4 hx₀
    D.domain.Nonempty ∧ Odd (1 : ℕ) ∧ (4 ∣ 4) ∧ Even (4 : ℕ) ∧
      IsDStarShaped (1 + 2 : ℝ) (4 + 2 : ℝ) D.domain ∧
      IsOpen (univ : Set ℂ) ∧ closure D.domain ⊆ univ ∧
      ContDiffOn ℝ 2 (fun _ : ℂ ↦ (0 : ℝ)) univ ∧
      (0 : ℝ) < 2 ∧ criticalPower 1 4 < (2 : ℝ) ∧
      (∀ z ∈ D.domain, gellerstedtOp 1 4 (fun _ : ℂ ↦ 0) z = (0 : ℝ) * |0| ^ (2 - 1 : ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℂ ↦ (0 : ℝ)) (D.boundaryLoop t) = 0) ∧
      (∀ t ∈ Icc (1 : ℝ) 2, (fun _ : ℂ ↦ (0 : ℝ)) (D.boundaryLoop t) = 0) ∧
      (∀ z ∈ D.upperArc '' Icc 0 1 ∪ arcAC1 1 4 (-1), (fun _ : ℂ ↦ (0 : ℝ)) z = 0) := by
  intro hx₀ D
  refine ⟨jordan_domain_nonempty D.domain_def D.boundaryLoop_isPiecewiseC1On
      (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) (D.boundaryLoop_injOn hx₀),
    by norm_num, dvd_refl 4, ⟨2, rfl⟩, ?_, isOpen_univ, subset_univ _, contDiffOn_const,
    by norm_num, by rw [criticalPower_eq (by omega)]; norm_num, fun z _ ↦ ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using modelTricomiDomain1_isDStarShaped 1 4 hx₀
  · simp [gellerstedtOp_apply]

/-- Joint hypothesis non-vacuity witness for `theorem5` on `modelTricomiDomain2 1 2`. -/
theorem nonvacuity_theorem5 :
    let hx₀ : (0 : ℝ) < 1 := by norm_num
    let D := modelTricomiDomain2 1 2 hx₀
    D.domain.Nonempty ∧ Odd (1 : ℕ) ∧ Even (2 : ℕ) ∧
      IsDStarShaped (1 + 2 : ℝ) (2 + 2 : ℝ) D.domain ∧
      IsOpen (univ : Set ℂ) ∧ closure D.domain ⊆ univ ∧
      ContDiffOn ℝ 2 (fun _ : ℂ ↦ (0 : ℝ)) univ ∧
      (0 : ℝ) < 2 ∧ criticalPower 1 2 < (2 : ℝ) ∧
      (∀ z ∈ D.domain, gellerstedtOp 1 2 (fun _ : ℂ ↦ 0) z = (0 : ℝ) * |0| ^ (2 - 1 : ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℂ ↦ (0 : ℝ)) (D.boundaryLoop t) = 0) ∧
      (∀ t ∈ Icc (2 : ℝ) 3, (fun _ : ℂ ↦ (0 : ℝ)) (D.boundaryLoop t) = 0) := by
  intro hx₀ D
  refine ⟨jordan_domain_nonempty D.domain_def D.boundaryLoop_isPiecewiseC1On
      (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) (D.boundaryLoop_injOn hx₀),
    by norm_num, by norm_num, ?_, isOpen_univ, subset_univ _, contDiffOn_const, by norm_num,
    by rw [criticalPower_eq (by omega)]; norm_num, fun z _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using modelTricomiDomain2_isDStarShaped 1 2 hx₀
  · simp [gellerstedtOp_apply]

/-- Joint hypothesis non-vacuity witness for `theorem6` on `tricomiDomain4 1 2`. -/
theorem nonvacuity_theorem6 :
    let hy₀ : (-1 : ℝ) < 0 := by norm_num
    let D := tricomiDomain4 1 2 hy₀
    D.domain.Nonempty ∧ Odd (1 : ℕ) ∧ (0 : ℝ) < 2 ∧
      IsDStarShaped (1 + 2 : ℝ) (2 + 2 : ℝ) D.domain ∧
      IsOpen (univ : Set ℂ) ∧ closure D.domain ⊆ univ ∧
      ContDiffOn ℝ 2 (fun _ : ℂ ↦ (0 : ℝ)) univ ∧
      (∀ z ∈ D.domain, gellerstedtOp 1 2 (fun _ : ℂ ↦ 0) z = (0 : ℝ) * |0| ^ (2 - 1 : ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℂ ↦ (0 : ℝ)) (D.boundaryLoop t) = 0) ∧
      (∀ t ∈ Icc (1 : ℝ) 2, (fun _ : ℂ ↦ (0 : ℝ)) (D.boundaryLoop t) = 0) := by
  intro hy₀ D
  refine ⟨jordan_domain_nonempty D.domain_def D.boundaryLoop_isPiecewiseC1On
      (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) (D.boundaryLoop_injOn hy₀),
    by norm_num, by norm_num, ?_, isOpen_univ, subset_univ _, contDiffOn_const, fun z _ ↦ ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using tricomiDomain4_isDStarShaped 1 2 hy₀
  · simp [gellerstedtOp_apply]

end Papers.arxiv_2411_03970
