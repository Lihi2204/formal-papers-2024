module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, "Berwald m-Kropina spaces of
   arbitrary signature: Metrizability and Ricci-flatness", arXiv:2407.00094,
   https://arxiv.org/abs/2407.00094, DOI: https://doi.org/10.1063/5.0227285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.BerwaldRicci
public import PaperLib.Geometry.Finsler.MKropinaBerwald
public import PaperLib.Geometry.PseudoRiemannian.Brinkmann
public import PaperLib.Geometry.PseudoRiemannian.ConformalMetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2407_00094.Metrizability
import Papers.arxiv_2407_00094.NullMetrization
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Closed-Null Metrizability Classification for Berwald $m$-Kropina Spaces

This module formalizes Proposition 11 of Sjors Heefer, *Berwald $m$-Kropina spaces of arbitrary
signature: Metrizability and Ricci-flatness* (`arXiv:2407.00094v3`), under standard Lean axioms,
deriving it from Proposition 12 (`Papers.arxiv_2407_00094.NullMetrization`).

## Formalized Results

1. **Proposition 11** (`prop:main_previous`, `prop11_closed_null_metrization`,
   `prop11_closed_null_metrization_explicit`): characterization of local metrizability when $b$ is
   both null and closed in terms of coordinates where $b = \mathrm{d}u$ and $g$ takes the
   linear-in-$v$ Brinkmann form (Eq. (29)), together with the explicit conformal metrization
   $\tilde a = e^{\frac{m}{1-m}\int^u \rho(\tilde u)\,\mathrm{d}\tilde u} a$ (Eq. (30)),
   proved from Proposition 12 via the paper's coordinate transformation.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00094

open Bundle CovariantDerivative FiberBundle FinslerGeometry Manifold Module Set TopologicalSpace
open PseudoRiemannian (brinkmannBilinForm brinkmannBilinForm_apply
  restrictCovariantDerivative restrictCovariantDerivative_torsion_eq_zero)
open TauCeti.Manifold (ContMDiffNondegenerateMetric tangentSpaceOpenEquiv)
open scoped ContDiff Manifold Topology

/-! ### 1. Calculus and Coordinate-Transformation Helpers -/

section CalculusAndCoordTransform

private lemma contDiffOn_intervalIntegral_of_contDiffOn {s : Set ℝ} (hs : IsOpen s)
    (hconv : Convex ℝ s) {u₀ : ℝ} (hu₀ : u₀ ∈ s) {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g s) :
    (∀ u ∈ s, HasDerivAt (fun t ↦ ∫ x in u₀..t, g x) (g u) u) ∧
      ContDiffOn ℝ ∞ (fun t ↦ ∫ x in u₀..t, g x) s := by
  have hderiv : ∀ u ∈ s, HasDerivAt (fun t ↦ ∫ x in u₀..t, g x) (g u) u := fun u hu ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hg.continuousOn.mono (hconv.ordConnected.uIcc_subset hu₀ hu)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter hs hg.continuousOn u hu)
      (hg.continuousOn.continuousAt (hs.mem_nhds hu))
  have hcd : ContDiffOn ℝ ∞ (fun t ↦ ∫ x in u₀..t, g x) s :=
    (contDiffOn_infty_iff_deriv_of_isOpen hs).mpr
      ⟨fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt,
        hg.congr fun u hu ↦ (hderiv u hu).deriv⟩
  exact ⟨hderiv, hcd⟩

/-- Smooth local coordinate transformation `(u, v, x) ↦ (∫_{u₀}^u e^{α(s)} ds, e^{β(u)} v, x)`
around `z₀` inside `Metric.ball z₀ δ`. -/
private lemma brinkmannCoordTransform {k : ℕ} (z₀ : ℝ × ℝ × (Fin k → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    {α β : ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α (Set.Ioo (z₀.1 - δ) (z₀.1 + δ)))
    (hβ : ContDiffOn ℝ ∞ β (Set.Ioo (z₀.1 - δ) (z₀.1 + δ))) :
    let F := ℝ × ℝ × (Fin k → ℝ)
    ∃ (uHomeo : OpenPartialHomeomorph ℝ ℝ) (Φ : OpenPartialHomeomorph F F),
      z₀.1 ∈ uHomeo.source ∧
      uHomeo.source ⊆ Set.Ioo (z₀.1 - δ) (z₀.1 + δ) ∧
      (∀ u : ℝ, uHomeo u = ∫ s in z₀.1..u, Real.exp (α s)) ∧
      ContDiffOn ℝ ∞ uHomeo uHomeo.source ∧
      ContDiffOn ℝ ∞ uHomeo.symm uHomeo.target ∧
      z₀ ∈ Φ.source ∧
      Φ.source ⊆ Metric.ball z₀ δ ∧
      (∀ z : F, Φ z = (uHomeo z.1, Real.exp (β z.1) * z.2.1, z.2.2)) ∧
      (∀ w : F, Φ.symm w = (uHomeo.symm w.1, Real.exp (-β (uHomeo.symm w.1)) * w.2.1, w.2.2)) ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧
      ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      Prod.fst '' Φ.target = uHomeo.target ∧
      (fun w : F ↦ (w.1, w.2.2)) '' Φ.target = uHomeo.target ×ˢ Metric.ball z₀.2.2 δ ∧
      (∀ z ∈ Φ.source, ∀ ξ : F,
        fderiv ℝ Φ z ξ =
          (Real.exp (α z.1) * ξ.1,
            deriv β z.1 * Real.exp (β z.1) * z.2.1 * ξ.1 + Real.exp (β z.1) * ξ.2.1,
            ξ.2.2)) := by
  intro F
  let Iu : Set ℝ := Set.Ioo (z₀.1 - δ) (z₀.1 + δ)
  have hu₀ : z₀.1 ∈ Iu := ⟨by linarith, by linarith⟩
  have hexpα : ContDiffOn ℝ ∞ (fun s ↦ Real.exp (α s)) Iu :=
    Real.contDiff_exp.comp_contDiffOn hα
  obtain ⟨huMap_deriv, huMap_cd⟩ :=
    contDiffOn_intervalIntegral_of_contDiffOn isOpen_Ioo (convex_Ioo _ _) hu₀ hexpα
  let uMap : ℝ → ℝ := fun u ↦ ∫ s in z₀.1..u, Real.exp (α s)
  let c₀ : ℝ := Real.exp (α z₀.1)
  have hc₀ : c₀ ≠ 0 := (Real.exp_pos _).ne'
  let e₀ : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ c₀ hc₀).toContinuousLinearEquiv
  have he₀ : (e₀ : ℝ →L[ℝ] ℝ) = fderiv ℝ uMap z₀.1 := by
    refine ContinuousLinearMap.ext_ring ?_
    rw [(huMap_deriv z₀.1 hu₀).hasFDerivAt.fderiv]
    simp [e₀, c₀]
  obtain ⟨uHomeo, huHomeo_eq, hu₀_src, huHomeo_sub, huHomeo_symm_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph huMap_cd isOpen_Ioo hu₀ (by simp) he₀
  have huHomeo_cd : ContDiffOn ℝ ∞ uHomeo uHomeo.source := by
    rw [huHomeo_eq]; exact huMap_cd.mono huHomeo_sub
  let Iv : Set ℝ := Set.Ioo (z₀.2.1 - δ) (z₀.2.1 + δ)
  let Bx : Set (Fin k → ℝ) := Metric.ball z₀.2.2 δ
  let toF : F → F := fun z ↦ (uHomeo z.1, Real.exp (β z.1) * z.2.1, z.2.2)
  let invF : F → F := fun w ↦ (uHomeo.symm w.1, Real.exp (-β (uHomeo.symm w.1)) * w.2.1, w.2.2)
  let src : Set F := uHomeo.source ×ˢ (Iv ×ˢ Bx)
  let tgt : Set F :=
    {w : F | w.1 ∈ uHomeo.target ∧ Real.exp (-β (uHomeo.symm w.1)) * w.2.1 ∈ Iv ∧ w.2.2 ∈ Bx}
  have hsrc_open : IsOpen src := uHomeo.open_source.prod (isOpen_Ioo.prod Metric.isOpen_ball)
  have hinv_cont : ContinuousOn invF (uHomeo.target ×ˢ Set.univ) := by
    have h1 : ContinuousOn (fun w : F ↦ uHomeo.symm w.1) (uHomeo.target ×ˢ Set.univ) :=
      uHomeo.continuousOn_invFun.comp continuous_fst.continuousOn (fun w hw ↦ hw.1)
    have hβ_u : ContinuousOn (fun w : F ↦ Real.exp (-β (uHomeo.symm w.1)))
        (uHomeo.target ×ˢ Set.univ) :=
      (Real.continuous_exp.comp_continuousOn (hβ.continuousOn.neg)).comp h1
        (fun w hw ↦ huHomeo_sub (uHomeo.map_target hw.1))
    exact h1.prodMk ((hβ_u.mul (continuous_fst.comp continuous_snd).continuousOn).prodMk
      (continuous_snd.comp continuous_snd).continuousOn)
  have htgt_eq : tgt = (uHomeo.target ×ˢ Set.univ) ∩ invF ⁻¹' (Set.univ ×ˢ (Iv ×ˢ Bx)) := by
    ext w
    exact ⟨fun h ↦ ⟨⟨h.1, trivial⟩, ⟨trivial, h.2.1, h.2.2⟩⟩,
      fun h ↦ ⟨h.1.1, h.2.2.1, h.2.2.2⟩⟩
  have htgt_open : IsOpen tgt := by
    rw [htgt_eq]
    exact hinv_cont.isOpen_inter_preimage (uHomeo.open_target.prod isOpen_univ)
      (isOpen_univ.prod (isOpen_Ioo.prod Metric.isOpen_ball))
  have hΦ_cd : ContDiffOn ℝ ∞ toF src := by
    have h1 : ContDiffOn ℝ ∞ (fun z : F ↦ uHomeo z.1) src :=
      huHomeo_cd.comp contDiff_fst.contDiffOn (fun z hz ↦ hz.1)
    have h2 : ContDiffOn ℝ ∞ (fun z : F ↦ Real.exp (β z.1) * z.2.1) src :=
      (Real.contDiff_exp.comp_contDiffOn
        (hβ.comp contDiff_fst.contDiffOn (fun (z : F) (hz : z ∈ src) ↦ huHomeo_sub hz.1))).mul
        (contDiff_fst.comp contDiff_snd).contDiffOn
    exact h1.prodMk (h2.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)
  have hΦ_symm_cd : ContDiffOn ℝ ∞ invF tgt := by
    have h1 : ContDiffOn ℝ ∞ (fun w : F ↦ uHomeo.symm w.1) tgt :=
      huHomeo_symm_cd.comp contDiff_fst.contDiffOn (fun w hw ↦ hw.1)
    have h2 : ContDiffOn ℝ ∞ (fun w : F ↦ Real.exp (-β (uHomeo.symm w.1)) * w.2.1) tgt :=
      (Real.contDiff_exp.comp_contDiffOn
        ((hβ.neg).comp h1 (fun w hw ↦ huHomeo_sub (uHomeo.map_target hw.1)))).mul
        (contDiff_fst.comp contDiff_snd).contDiffOn
    exact h1.prodMk (h2.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)
  let Φ : OpenPartialHomeomorph F F :=
    { toFun := toF
      invFun := invF
      source := src
      target := tgt
      map_source' := fun z hz ↦ by
        refine ⟨uHomeo.map_source hz.1, ?_, hz.2.2⟩
        simp only [toF, uHomeo.left_inv hz.1, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, one_mul]
        exact hz.2.1
      map_target' := fun w hw ↦ ⟨uHomeo.map_target hw.1, hw.2.1, hw.2.2⟩
      left_inv' := fun z hz ↦ by
        refine Prod.ext (uHomeo.left_inv hz.1) (Prod.ext ?_ rfl)
        simp only [toF, invF, uHomeo.left_inv hz.1, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, one_mul]
      right_inv' := fun w hw ↦ by
        refine Prod.ext (uHomeo.right_inv hw.1) (Prod.ext ?_ rfl)
        simp only [toF, invF, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      open_source := hsrc_open
      open_target := htgt_open
      continuousOn_toFun := hΦ_cd.continuousOn
      continuousOn_invFun := hΦ_symm_cd.continuousOn }
  have hfst_img : Prod.fst '' Φ.target = uHomeo.target := by
    ext u; constructor
    · rintro ⟨w, hw, rfl⟩; exact hw.1
    · intro hu
      refine ⟨(u, Real.exp (β (uHomeo.symm u)) * z₀.2.1, z₀.2.2), ?_, rfl⟩
      refine ⟨hu, ?_, Metric.mem_ball_self hδ⟩
      simp only [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      exact ⟨by linarith, by linarith⟩
  have hux_img : (fun w : F ↦ (w.1, w.2.2)) '' Φ.target = uHomeo.target ×ˢ Bx := by
    ext p; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨hw.1, hw.2.2⟩
    · rintro ⟨hu, hx⟩
      refine ⟨(p.1, Real.exp (β (uHomeo.symm p.1)) * z₀.2.1, p.2), ?_, rfl⟩
      refine ⟨hu, ?_, hx⟩
      simp only [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      exact ⟨by linarith, by linarith⟩
  have hfderiv_Φ : ∀ z ∈ Φ.source, ∀ ξ : F,
      fderiv ℝ Φ z ξ =
        (Real.exp (α z.1) * ξ.1,
          deriv β z.1 * Real.exp (β z.1) * z.2.1 * ξ.1 + Real.exp (β z.1) * ξ.2.1,
          ξ.2.2) := fun z hz ξ ↦ by
    have hz1 : z.1 ∈ Iu := huHomeo_sub hz.1
    have hd1 : HasFDerivAt (fun w : F ↦ uHomeo w.1)
        ((Real.exp (α z.1)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin k → ℝ))) z := by
      have hu := (huMap_deriv z.1 hz1).hasFDerivAt.comp z (hasFDerivAt_fst (p := z))
      have heq : (fun w : F ↦ uHomeo w.1) = uMap ∘ Prod.fst := funext fun w ↦ by
        rw [huHomeo_eq]; rfl
      rw [heq]
      refine hu.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [mul_comm]
    have hβ_diff : HasDerivAt β (deriv β z.1) z.1 :=
      ((hβ.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hz1)).hasDerivAt
    have hexpβ : HasFDerivAt (fun w : F ↦ Real.exp (β w.1))
        ((deriv β z.1 * Real.exp (β z.1)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin k → ℝ))) z := by
      have hd := (hβ_diff.exp).hasFDerivAt.comp z (hasFDerivAt_fst (p := z))
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp; ring
    have hv_diff : HasFDerivAt (fun w : F ↦ w.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin k → ℝ)))) z :=
      (hasFDerivAt_fst (p := z.2)).comp z (hasFDerivAt_snd (p := z))
    have hd2 := hexpβ.mul hv_diff
    have hd3 : HasFDerivAt (fun w : F ↦ w.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin k → ℝ)))) z :=
      (hasFDerivAt_snd (p := z.2)).comp z (hasFDerivAt_snd (p := z))
    have htot := hd1.prodMk (hd2.prodMk hd3)
    have htoF_fd : fderiv ℝ (Φ : F → F) z = _ := htot.fderiv
    rw [htoF_fd]
    change (Real.exp (α z.1) * ξ.1,
        Real.exp (β z.1) * ξ.2.1 + z.2.1 * (deriv β z.1 * Real.exp (β z.1) * ξ.1), ξ.2.2) = _
    exact Prod.ext rfl (Prod.ext (by ring) rfl)
  refine ⟨uHomeo, Φ, hu₀_src, huHomeo_sub, fun u ↦ by rw [huHomeo_eq], huHomeo_cd,
    huHomeo_symm_cd, ⟨hu₀_src, ⟨by linarith, by linarith⟩, Metric.mem_ball_self hδ⟩,
    fun z hz ↦ (mem_ball_prod_iff z₀ z δ).2 ⟨huHomeo_sub hz.1, hz.2.1, hz.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, hΦ_cd, hΦ_symm_cd, hfst_img, hux_img, hfderiv_Φ⟩

/-- Algebraic transformation of `brinkmannBilinForm` under the forward Prop 12 → Prop 11
coordinate change `(u, v, x) ↦ (∫ e^{(1+m)ψ}, e^{(m-1)ψ} v, x)`. -/
private lemma brinkmannBilinForm_forward_change {k : ℕ} (m ψ₀ ψ' v : ℝ)
    (H : ℝ) (W : (Fin k → ℝ) →L[ℝ] ℝ) (h : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ)
    (ξ η : ℝ × ℝ × (Fin k → ℝ)) :
    let ζ : ℝ × ℝ × (Fin k → ℝ) :=
      (Real.exp ((1 + m) * ψ₀) * ξ.1,
        (m - 1) * ψ' * Real.exp ((m - 1) * ψ₀) * v * ξ.1 + Real.exp ((m - 1) * ψ₀) * ξ.2.1,
        ξ.2.2)
    let ωVec : ℝ × ℝ × (Fin k → ℝ) :=
      (Real.exp ((1 + m) * ψ₀) * η.1,
        (m - 1) * ψ' * Real.exp ((m - 1) * ψ₀) * v * η.1 + Real.exp ((m - 1) * ψ₀) * η.2.1,
        η.2.2)
    let Htilde : ℝ := Real.exp (-2 * ψ₀) * H
    let ρ : ℝ := 2 * Real.exp (-(1 + m) * ψ₀) * (m - 1) * ψ'
    let vbar : ℝ := Real.exp ((m - 1) * ψ₀) * v
    Real.exp (2 * m * ψ₀) * brinkmannBilinForm H W h ξ η =
      brinkmannBilinForm (Htilde + ρ * vbar)
        (Real.exp ((m - 1) * ψ₀) • W) (Real.exp (2 * m * ψ₀) • h) ζ ωVec := by
  intro ζ ωVec Htilde ρ vbar
  simp only [brinkmannBilinForm_apply, smul_apply, smul_eq_mul,
    ζ, ωVec, Htilde, ρ, vbar]
  have he1 : Real.exp ((1 + m) * ψ₀) * Real.exp ((m - 1) * ψ₀) = Real.exp (2 * m * ψ₀) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-2 * ψ₀) * (Real.exp ((1 + m) * ψ₀) * Real.exp ((1 + m) * ψ₀)) =
      Real.exp (2 * m * ψ₀) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he3 : Real.exp (-(1 + m) * ψ₀) * Real.exp ((m - 1) * ψ₀) *
      (Real.exp ((1 + m) * ψ₀) * Real.exp ((1 + m) * ψ₀)) =
      Real.exp (2 * m * ψ₀) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he4 : Real.exp ((1 + m) * ψ₀) * Real.exp ((m - 1) * ψ₀) = Real.exp (2 * m * ψ₀) := he1
  linear_combination
    (ξ.1 * η.2.1 + η.1 * ξ.2.1) * he1 +
    (H * ξ.1 * η.1) * (-he2) +
    (2 * (m - 1) * ψ' * v * ξ.1 * η.1) * (he1 - he3) +
    (ξ.1 * W η.2.2 + η.1 * W ξ.2.2) * (-he4)

/-- Algebraic transformation of `brinkmannBilinForm` under the backward Prop 11 → Prop 12
coordinate change `(ū, v̄, x) ↦ (∫ e^{-(1+m)ψ}, e^{-(m-1)ψ} v̄, x)`. -/
private lemma brinkmannBilinForm_backward_change {k : ℕ} (m ψ₀ ψ' vbar : ℝ)
    (Htilde : ℝ) (Wbar : (Fin k → ℝ) →L[ℝ] ℝ) (hbar : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ)
    (ξ η : ℝ × ℝ × (Fin k → ℝ)) :
    let ζ : ℝ × ℝ × (Fin k → ℝ) :=
      (Real.exp (-(1 + m) * ψ₀) * ξ.1,
        -(m - 1) * ψ' * Real.exp (-(m - 1) * ψ₀) * vbar * ξ.1 + Real.exp (-(m - 1) * ψ₀) * ξ.2.1,
        ξ.2.2)
    let ωVec : ℝ × ℝ × (Fin k → ℝ) :=
      (Real.exp (-(1 + m) * ψ₀) * η.1,
        -(m - 1) * ψ' * Real.exp (-(m - 1) * ψ₀) * vbar * η.1 + Real.exp (-(m - 1) * ψ₀) * η.2.1,
        η.2.2)
    brinkmannBilinForm (Htilde + 2 * (m - 1) * ψ' * vbar) Wbar hbar ξ η =
      Real.exp (2 * m * ψ₀) *
        brinkmannBilinForm (Real.exp (2 * ψ₀) * Htilde)
          (Real.exp (-(m - 1) * ψ₀) • Wbar) (Real.exp (-2 * m * ψ₀) • hbar) ζ ωVec := by
  intro ζ ωVec
  simp only [brinkmannBilinForm_apply, smul_apply, smul_eq_mul, ζ, ωVec]
  have he1 : Real.exp (2 * m * ψ₀) * (Real.exp (-(1 + m) * ψ₀) * Real.exp (-(m - 1) * ψ₀)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : 2 * m * ψ₀ + (-(1 + m) * ψ₀ + -(m - 1) * ψ₀) = 0 := by ring
    rw [h0, Real.exp_zero]
  have he2 : Real.exp (2 * m * ψ₀) *
      (Real.exp (2 * ψ₀) * (Real.exp (-(1 + m) * ψ₀) * Real.exp (-(1 + m) * ψ₀))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have h0 : 2 * m * ψ₀ + (2 * ψ₀ + (-(1 + m) * ψ₀ + -(1 + m) * ψ₀)) = 0 := by ring
    rw [h0, Real.exp_zero]
  have he3 : Real.exp (2 * m * ψ₀) * Real.exp (-2 * m * ψ₀) = 1 := by
    rw [← Real.exp_add]
    have h0 : 2 * m * ψ₀ + -2 * m * ψ₀ = 0 := by ring
    rw [h0, Real.exp_zero]
  linear_combination
    (ξ.1 * η.2.1 + η.1 * ξ.2.1 - 2 * (m - 1) * ψ' * vbar * (ξ.1 * η.1)) * he1 -
    (Htilde * (ξ.1 * η.1)) * he2 -
    (ξ.1 * Wbar η.2.2 + η.1 * Wbar ξ.2.2) * he1 -
    hbar ξ.2.2 η.2.2 * he3

/-- If `b = e^{(1+m)ψ} du` on a chart `φ`, `db = 0`, and `m ≠ -1`, then on any ball
`Metric.ball z₀ δ ⊆ φ.target`, `ψ ∘ φ.symm` depends only on the `u`-coordinate. -/
private lemma psi_depends_only_on_u_of_closed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {k : ℕ} {m : ℝ} (hm_neg1 : m ≠ -1)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hclosed : ∀ x : M, TauCeti.mextDeriv (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (b y)) x = 0)
    {φ : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ))}
    (hφ_src : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) ∞ φ φ.source)
    (hφ_tgt : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I ∞ φ.symm φ.target)
    {ψ : M → ℝ} (hψ : ContMDiffOn I 𝓘(ℝ) ∞ ψ φ.source)
    (hb_chart : ∀ x ∈ φ.source, ∀ u : TangentSpace I x,
      b x u = Real.exp ((1 + m) * ψ x) *
        (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u).1)
    {z₀ : ℝ × ℝ × (Fin k → ℝ)} {δ : ℝ} (hball : Metric.ball z₀ δ ⊆ φ.target) :
    ∀ z ∈ Metric.ball z₀ δ, ψ (φ.symm z) = ψ (φ.symm (z.1, z₀.2.1, z₀.2.2)) := by
  let F := ℝ × ℝ × (Fin k → ℝ)
  let ωForm : TauCeti.RoughForm I M ℝ 1 :=
    fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (b y)
  have hωForm_sm : TauCeti.IsSmoothForm I ∞ ωForm :=
    TauCeti.isSmoothForm_ofSubsingleton_iff.2 hb
  let ψc : F → ℝ := fun z ↦ ψ (φ.symm z)
  have hψc : ContDiffOn ℝ ∞ ψc φ.target :=
    (hψ.comp hφ_tgt (fun z hz ↦ φ.map_target hz)).contDiffOn
  let lamC : F → ℝ := fun z ↦ Real.exp ((1 + m) * ψc z)
  have hlamC : ContDiffOn ℝ ∞ lamC φ.target :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hψc)
  let ωFormC : F → F [⋀^Fin 1]→L[ℝ] ℝ :=
    fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)
      (lamC z • ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin k → ℝ)))
  have hpb_eq : ∀ z ∈ φ.target, TauCeti.mpullback 𝓘(ℝ, F) I φ.symm ωForm z = ωFormC z :=
    fun z hz ↦ by
      ext v
      have hinv := (isInvertible_mfderiv_chart_and_symm hφ_src hφ_tgt (φ.map_target hz)).2
      rw [φ.right_inv hz] at hinv
      have hcomp : mfderiv I 𝓘(ℝ, F) φ (φ.symm z) (mfderiv 𝓘(ℝ, F) I φ.symm z (v 0)) = v 0 :=
        DFunLike.congr_fun hinv (v 0)
      simp only [TauCeti.mpullback_apply, ωForm, ωFormC,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, lamC, ψc]
      rw [hb_chart (φ.symm z) (φ.map_target hz), hcomp]
      rfl
  have hderiv_zero : ∀ z ∈ Metric.ball z₀ δ, ∀ (dv : ℝ) (dx : Fin k → ℝ),
      fderiv ℝ ψc z (0, dv, dx) = 0 := fun z hz dv dx ↦ by
    have hz_t : z ∈ φ.target := hball hz
    have hφs2 : ContMDiffAt 𝓘(ℝ, F) I 2 φ.symm z :=
      (hφ_tgt.contMDiffAt (φ.open_target.mem_nhds hz_t)).of_le (by simp)
    have hωForm1 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (ωForm y)) (φ.symm z) :=
      ((TauCeti.isSmoothForm_def ∞ ωForm).mp hωForm_sm (φ.symm z)).of_le (by simp)
    have hnat := TauCeti.mpullback_mextDeriv_at hφs2 hωForm1
    have h0 : TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, F) I φ.symm ωForm) z = 0 := by
      rw [← hnat]
      ext v
      rw [TauCeti.mpullback_apply]
      have hc : TauCeti.mextDeriv ωForm (φ.symm z) = 0 := hclosed (φ.symm z)
      rw [hc]
      rfl
    rw [TauCeti.mextDeriv_eq_extDeriv] at h0
    have hev : TauCeti.mpullback 𝓘(ℝ, F) I φ.symm ωForm =ᶠ[𝓝 z] ωFormC := by
      filter_upwards [φ.open_target.mem_nhds hz_t] with w hw
      exact hpb_eq w hw
    have hext0 : extDeriv ωFormC z = 0 := by
      rw [← hev.extDeriv_eq]; exact h0
    have hωFormC_diff : DifferentiableAt ℝ ωFormC z := by
      let hL : ℝ →L[ℝ] (F [⋀^Fin 1]→L[ℝ] ℝ) :=
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin k → ℝ))))
      have heq : ωFormC = hL ∘ lamC := funext fun w ↦ by
        ext v
        simp [ωFormC, hL, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rw [heq]
      exact hL.differentiableAt.comp z
        ((hlamC.differentiableOn (by simp)).differentiableAt (φ.open_target.mem_nhds hz_t))
    have hpair := congrArg (fun α : F [⋀^Fin 2]→L[ℝ] ℝ ↦ α ![(0, dv, dx), (1, 0, 0)]) hext0
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hωFormC_diff] at hpair
    have hf1 : (fun y : F ↦ ωFormC y (fun _ ↦ (1, 0, 0))) = lamC := funext fun y ↦ by
      simp only [ωFormC, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        smul_apply, smul_eq_mul]
      change lamC y * (1 : ℝ) = lamC y
      exact mul_one _
    have hf2 : (fun y : F ↦ ωFormC y (fun _ ↦ (0, dv, dx))) = fun _ ↦ 0 := funext fun y ↦ by
      simp only [ωFormC, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        smul_apply, smul_eq_mul]
      change lamC y * (0 : ℝ) = 0
      exact mul_zero _
    rw [hf1, hf2, (hasFDerivAt_const (0 : ℝ) z).fderiv, zero_apply, sub_zero]
      at hpair
    change fderiv ℝ lamC z (0, dv, dx) = 0 at hpair
    have hψc_d : DifferentiableAt ℝ ψc z :=
      (hψc.differentiableOn (by simp)).differentiableAt (φ.open_target.mem_nhds hz_t)
    have hchain : HasFDerivAt lamC
        (((1 + m) * Real.exp ((1 + m) * ψc z)) • fderiv ℝ ψc z) z := by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp ((1 + m) * t))
          (Real.exp ((1 + m) * ψc z) * (1 + m)) (ψc z) := by
        simpa using ((hasDerivAt_id (ψc z)).const_mul (1 + m)).exp
      refine (hd.hasFDerivAt.comp z hψc_d.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp; ring
    rw [hchain.fderiv, smul_apply, smul_eq_mul] at hpair
    have h1m : 1 + m ≠ 0 := by intro h0; exact hm_neg1 (by linarith)
    exact (mul_eq_zero.mp hpair).resolve_left (mul_ne_zero h1m (Real.exp_pos _).ne')
  intro z hz
  have hδ : 0 < δ := by
    have := Metric.mem_ball.1 hz; exact lt_of_le_of_lt dist_nonneg this
  let z' : F := (z.1, z₀.2.1, z₀.2.2)
  have hz' : z' ∈ Metric.ball z₀ δ := by
    rw [mem_ball_prod_iff] at hz ⊢
    exact ⟨hz.1, ⟨by linarith, by linarith⟩, Metric.mem_ball_self hδ⟩
  let γ : ℝ → F := fun t ↦ (z.1, z₀.2.1 + t * (z.2.1 - z₀.2.1), z₀.2.2 + t • (z.2.2 - z₀.2.2))
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball z₀ δ := fun t ht ↦ by
    have hconv := convex_ball z₀ δ
    have hmem := hconv hz' hz (sub_nonneg.2 ht.2) ht.1 (by ring)
    have heq : (1 - t) • z' + t • z = γ t := by
      dsimp only [F, z', γ] at *
      refine Prod.ext ?_ (Prod.ext ?_ (funext fun i ↦ ?_))
      · change (1 - t) * z.1 + t * z.1 = z.1; ring
      · change (1 - t) * z₀.2.1 + t * z.2.1 = z₀.2.1 + t * (z.2.1 - z₀.2.1); ring
      · change (1 - t) * z₀.2.2 i + t * z.2.2 i = z₀.2.2 i + t * (z.2.2 i - z₀.2.2 i); ring
    rwa [heq] at hmem
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (0, z.2.1 - z₀.2.1, z.2.2 - z₀.2.2) t := fun t ↦ by
    have h1 : HasDerivAt (fun _ : ℝ ↦ z.1) 0 t := hasDerivAt_const t z.1
    have h2 : HasDerivAt (fun s : ℝ ↦ z₀.2.1 + s * (z.2.1 - z₀.2.1)) (z.2.1 - z₀.2.1) t := by
      simpa using ((hasDerivAt_id t).mul_const (z.2.1 - z₀.2.1)).const_add z₀.2.1
    have h3 : HasDerivAt (fun s : ℝ ↦ z₀.2.2 + s • (z.2.2 - z₀.2.2)) (z.2.2 - z₀.2.2) t := by
      simpa using ((hasDerivAt_id t).smul_const (z.2.2 - z₀.2.2)).const_add z₀.2.2
    exact h1.prodMk (h2.prodMk h3)
  have hcomp_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (ψc ∘ γ) 0 t := fun t ht ↦ by
    have hψd : DifferentiableAt ℝ ψc (γ t) :=
      (hψc.differentiableOn (by simp)).differentiableAt
        (φ.open_target.mem_nhds (hball (hγ_mem t ht)))
    have hd := hψd.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    rwa [hderiv_zero (γ t) (hγ_mem t ht) (z.2.1 - z₀.2.1) (z.2.2 - z₀.2.2)] at hd
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hcomp_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [fderivWithin_eq_fderiv ((uniqueDiffOn_Icc zero_lt_one).uniqueDiffWithinAt ht)
        (hcomp_deriv t ht).differentiableAt, (hcomp_deriv t ht).hasFDerivAt.fderiv]
      simp)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  have hγ1 : γ 1 = z := by
    refine Prod.ext rfl (Prod.ext (by simp [γ]) ?_)
    ext i; simp [γ]
  have hγ0 : γ 0 = z' := by
    refine Prod.ext rfl (Prod.ext (by simp [γ, z']) ?_)
    ext i; simp [γ, z']
  simpa only [Function.comp_apply, hγ1, hγ0, ψc, z'] using hconst

end CalculusAndCoordTransform

/-! ### 2. Proposition 11: Closed Null `1`-Form Metrization Classification -/

section Proposition11

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Proposition 11 (`prop:main_previous`, explicit local metrization)**: on any coordinate chart
`φ` around `p₀` whose `u`-coordinate range `Prod.fst '' φ.target` is convex (an open interval),
in which `b = du` and `g = -2 du dv + (Htilde(u, x) + ρ(u) v) du² + 2 W(u, x) du dx + h(u, x) dx²`,
the conformally rescaled metric `ã = exp ((m / (1 - m)) * ∫ s in (φ p₀).1..(φ x).1, ρ s) * g|_U`
(Eq. (30)) metrizes the affine connection `cov'` on `U := ⟨φ.source, φ.open_source⟩`. -/
theorem prop11_closed_null_metrization_explicit [I.Boundaryless]
    {k : ℕ} (hdim : Module.finrank ℝ E = k + 2) (hk : 0 < k) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hnull : ∀ x : M, covectorNormSqManifold g b x = 0)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : IsBerwaldConnection I A (mKropinaMetric g b m) cov')
    {p₀ : M} {φ : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ))} (hp₀ : p₀ ∈ φ.source)
    (hφ_src : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) ∞ φ φ.source)
    (hφ_tgt : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I ∞ φ.symm φ.target)
    (hconv : Convex ℝ (Prod.fst '' φ.target))
    {Htilde : ℝ × (Fin k → ℝ) → ℝ} {ρ : ℝ → ℝ}
    {W : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ}
    {h : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ (Prod.fst '' φ.target))
    (hb_chart : ∀ x ∈ φ.source, ∀ u : TangentSpace I x,
      b x u = (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u).1)
    (hg_chart : ∀ x ∈ φ.source, ∀ u₁ u₂ : TangentSpace I x,
      g x u₁ u₂ =
        brinkmannBilinForm
          (Htilde ((φ x).1, (φ x).2.2) + ρ (φ x).1 * (φ x).2.1)
          (W ((φ x).1, (φ x).2.2)) (h ((φ x).1, (φ x).2.2))
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₁)
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₂)) :
    let U : Opens M := ⟨φ.source, φ.open_source⟩
    ∃ (hscale : ContMDiff I 𝓘(ℝ) ∞
        (fun x : U ↦ Real.exp ((m / (1 - m)) * ∫ s in (φ p₀).1..(φ (x : M)).1, ρ s))),
      let gT := (g.restrictOpenTangentSpace U).rescale
        (fun x : U ↦ Real.exp ((m / (1 - m)) * ∫ s in (φ p₀).1..(φ (x : M)).1, ρ s))
        hscale (fun _ ↦ (Real.exp_pos _).ne')
      gT.IsLeviCivitaConnection (restrictCovariantDerivative cov' U) ∧
      (∀ (Y : Π y : U, TangentSpace I y) (x : U), MDiffAt (T% Y) x →
        gT.leviCivitaConnection Y x = restrictCovariantDerivative cov' U Y x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro U
  obtain ⟨v₀, hv₀⟩ := hA.isConicSubbundle.exists_mem_fiber p₀
  have hm1 : m ≠ 1 := hA.mKropinaMetric_ne_one_of_null (by omega) hv₀
    (hdom _ hv₀).1 (hdom _ hv₀).2 (hnull p₀)
  obtain ⟨f, hmkb, -, -, -, hcov'_eq⟩ :=
    existsUnique_isMKropinaBerwaldOneForm_of_isBerwaldConnection (by omega) hm hcov hb hb₀ hA hdom
      hcov'
  let S_u : Set ℝ := Prod.fst '' φ.target
  have hSu_open : IsOpen S_u := isOpenMap_fst _ φ.open_target
  have hu₀_mem : (φ p₀).1 ∈ S_u := ⟨φ p₀, φ.map_source hp₀, rfl⟩
  obtain ⟨hI_deriv, hI_cd⟩ :=
    contDiffOn_intervalIntegral_of_contDiffOn hSu_open hconv hu₀_mem hρ
  let ψbar : ℝ → ℝ := fun u ↦ (1 / (2 * (m - 1))) * ∫ s in (φ p₀).1..u, ρ s
  have hψbar_cd : ContDiffOn ℝ ∞ ψbar S_u := contDiffOn_const.mul hI_cd
  have hψbar_deriv : ∀ u ∈ S_u, HasDerivAt ψbar ((1 / (2 * (m - 1))) * ρ u) u := fun u hu ↦
    (hI_deriv u hu).const_mul (1 / (2 * (m - 1)))
  let ψM : M → ℝ := fun x ↦ ψbar (φ x).1
  have hψM_on : ContMDiffOn I 𝓘(ℝ) ∞ ψM φ.source :=
    hψbar_cd.contMDiffOn.comp
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin k → ℝ))).contDiff.contMDiff.comp_contMDiffOn hφ_src)
      (fun x hx ↦ ⟨φ x, φ.map_source hx, rfl⟩)
  let ψU : U → ℝ := fun x ↦ ψM (x : M)
  have hψU : ContMDiff I 𝓘(ℝ) ∞ ψU := hψM_on.comp_contMDiff contMDiff_subtype_val fun x ↦ x.2
  have hexp_eq : ∀ x : U,
      Real.exp ((m / (1 - m)) * ∫ s in (φ p₀).1..(φ (x : M)).1, ρ s) =
        Real.exp (-2 * m * ψU x) := fun x ↦ by
    congr 1
    dsimp only [ψU, ψM, ψbar]
    have hm1' : m - 1 ≠ 0 := sub_ne_zero.2 hm1
    have h1m : 1 - m ≠ 0 := sub_ne_zero.2 hm1.symm
    field_simp
    ring
  have hscale : ContMDiff I 𝓘(ℝ) ∞
      (fun x : U ↦ Real.exp ((m / (1 - m)) * ∫ s in (φ p₀).1..(φ (x : M)).1, ρ s)) :=
    (Real.contDiff_exp.comp_contMDiff ((contMDiff_const (c := (-2 * m))).mul hψU)).congr
      (fun x ↦ by
        change Real.exp ((m / (1 - m)) * ∫ s in (φ p₀).1..(φ (x : M)).1, ρ s) =
          Real.exp ((-2 * m) * ψU x)
        rw [hexp_eq x])
  -- Verify `mvfderiv I ψM x₁ = f x₁` at every `x₁ ∈ φ.source` by applying the backward
  -- coordinate transformation around `φ x₁`.
  have hdψ_M : ∀ x₁ ∈ φ.source, mvfderiv I ψM x₁ = f x₁ := fun x₁ hx₁ ↦ by
    let z₁ := φ x₁
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 φ.open_target z₁ (φ.map_source hx₁)
    have hIu_sub : Set.Ioo (z₁.1 - δ) (z₁.1 + δ) ⊆ S_u := fun u hu ↦
      ⟨(u, z₁.2.1, z₁.2.2), hball ((mem_ball_prod_iff z₁ _ δ).2
        ⟨hu, ⟨by linarith, by linarith⟩, Metric.mem_ball_self hδ⟩), rfl⟩
    let α : ℝ → ℝ := fun u ↦ -(1 + m) * ψbar u
    let β : ℝ → ℝ := fun u ↦ -(m - 1) * ψbar u
    have hα : ContDiffOn ℝ ∞ α (Set.Ioo (z₁.1 - δ) (z₁.1 + δ)) :=
      contDiffOn_const.mul (hψbar_cd.mono hIu_sub)
    have hβ : ContDiffOn ℝ ∞ β (Set.Ioo (z₁.1 - δ) (z₁.1 + δ)) :=
      contDiffOn_const.mul (hψbar_cd.mono hIu_sub)
    obtain ⟨uHomeo, Φ, -, huHomeo_sub, -, -, -, hz₁Φ, hΦ_sub, hΦ_app, hΦ_symm_app, hΦ_cd,
      hΦ_symm_cd, hfst_img, -, hΦ_fderiv⟩ := brinkmannCoordTransform z₁ hδ hα hβ
    let φ₁ : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ)) := φ.trans Φ
    have hx₁_φ₁ : x₁ ∈ φ₁.source := ⟨hx₁, hz₁Φ⟩
    have hφ₁_src_sub : φ₁.source ⊆ φ.source := fun _ hx ↦ hx.1
    have hφ₁_tgt_eq : φ₁.target = Φ.target := by
      ext w; simp only [φ₁, OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun hw ↦ hw.1, fun hw ↦ ⟨hw, hball (hΦ_sub (Φ.map_target hw))⟩⟩
    have hφ₁_src : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) ∞ φ₁ φ₁.source :=
      hΦ_cd.contMDiffOn.comp (hφ_src.mono hφ₁_src_sub) (fun _ hx ↦ hx.2)
    have hφ₁_tgt : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I ∞ φ₁.symm φ₁.target := by
      rw [hφ₁_tgt_eq]
      exact (hφ_tgt.comp hΦ_symm_cd.contMDiffOn
        (fun w hw ↦ hball (hΦ_sub (Φ.map_target hw)))).congr fun _ _ ↦ rfl
    let H₁ : ℝ × (Fin k → ℝ) → ℝ :=
      fun p ↦ Real.exp (2 * ψbar (uHomeo.symm p.1)) * Htilde (uHomeo.symm p.1, p.2)
    let W₁ : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ :=
      fun p ↦ Real.exp (-(m - 1) * ψbar (uHomeo.symm p.1)) • W (uHomeo.symm p.1, p.2)
    let h₁ : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ :=
      fun p ↦ Real.exp (-2 * m * ψbar (uHomeo.symm p.1)) • h (uHomeo.symm p.1, p.2)
    have hmf_φ₁ : ∀ x ∈ φ₁.source, ∀ u : TangentSpace I x,
        mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ₁ x u =
          fderiv ℝ Φ (φ x) (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u) := fun x hx u ↦ by
      have hφd := (hφ_src.contMDiffAt (φ.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
      have hΦd := (hΦ_cd.differentiableOn (by simp)).differentiableAt (Φ.open_source.mem_nhds hx.2)
      have hcomp := hΦd.hasFDerivAt.hasMFDerivAt.comp x hφd.hasMFDerivAt
      exact DFunLike.congr_fun hcomp.mfderiv u
    have hderiv_β : ∀ x ∈ φ₁.source, deriv β (φ x).1 = -(m - 1) * deriv ψbar (φ x).1 := by
      intro x hx
      have hu_src : (φ x).1 ∈ uHomeo.source := by
        have hw : (Φ (φ x)).1 ∈ uHomeo.target := by
          rw [← hfst_img]; exact ⟨Φ (φ x), Φ.map_source hx.2, rfl⟩
        have h1 : uHomeo.symm (uHomeo (φ x).1) = (φ x).1 := by
          have hL := congrArg Prod.fst (Φ.left_inv hx.2)
          simpa [hΦ_symm_app, hΦ_app] using hL
        have h2 := uHomeo.map_target hw
        simpa [hΦ_app, h1] using h2
      have hmem : (φ x).1 ∈ S_u := hIu_sub (huHomeo_sub hu_src)
      dsimp only [β]
      rw [((hψbar_deriv (φ x).1 hmem).const_mul (-(m - 1))).deriv,
        (hψbar_deriv (φ x).1 hmem).deriv]
    have hg₁ : ∀ x ∈ φ₁.source, ∀ u₁ u₂ : TangentSpace I x,
        g x u₁ u₂ = Real.exp (2 * m * ψM x) *
          brinkmannBilinForm (H₁ ((φ₁ x).1, (φ₁ x).2.2))
            (W₁ ((φ₁ x).1, (φ₁ x).2.2)) (h₁ ((φ₁ x).1, (φ₁ x).2.2))
            (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ₁ x u₁)
            (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ₁ x u₂) := fun x hx u₁ u₂ ↦ by
      have hu_src : (φ x).1 ∈ uHomeo.source := by
        have hw : (Φ (φ x)).1 ∈ uHomeo.target := by
          rw [← hfst_img]; exact ⟨Φ (φ x), Φ.map_source hx.2, rfl⟩
        have h1 : uHomeo.symm (uHomeo (φ x).1) = (φ x).1 := by
          have hL := congrArg Prod.fst (Φ.left_inv hx.2)
          simpa [hΦ_symm_app, hΦ_app] using hL
        have h2 := uHomeo.map_target hw
        simpa [hΦ_app, h1] using h2
      have hu_Su : (φ x).1 ∈ S_u := hIu_sub (huHomeo_sub hu_src)
      have hρ_eq : ρ (φ x).1 = 2 * (m - 1) * deriv ψbar (φ x).1 := by
        rw [(hψbar_deriv (φ x).1 hu_Su).deriv]
        have hm1' : m - 1 ≠ 0 := sub_ne_zero.2 hm1
        field_simp
      have hu_inv : uHomeo.symm (φ₁ x).1 = (φ x).1 := by
        change uHomeo.symm (Φ (φ x)).1 = (φ x).1
        rw [hΦ_app]; exact uHomeo.left_inv hu_src
      have hx_inv : (φ₁ x).2.2 = (φ x).2.2 := by
        change (Φ (φ x)).2.2 = (φ x).2.2; rw [hΦ_app]
      have hfd1 := hΦ_fderiv (φ x) hx.2 (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₁)
      have hfd2 := hΦ_fderiv (φ x) hx.2 (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₂)
      rw [hg_chart x hx.1 u₁ u₂, hρ_eq, hmf_φ₁ x hx u₁, hmf_φ₁ x hx u₂,
        hfd1, hfd2, hderiv_β x hx]
      simp only [H₁, W₁, h₁, hu_inv, hx_inv, α, β, ψM]
      exact brinkmannBilinForm_backward_change m (ψbar (φ x).1) (deriv ψbar (φ x).1) (φ x).2.1
        (Htilde ((φ x).1, (φ x).2.2)) (W ((φ x).1, (φ x).2.2)) (h ((φ x).1, (φ x).2.2))
        (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₁)
        (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₂)
    have hb₁ : ∀ x ∈ φ₁.source, ∀ u : TangentSpace I x,
        b x u = Real.exp ((1 + m) * ψM x) *
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ₁ x u).1 := fun x hx u ↦ by
      have hfd := hΦ_fderiv (φ x) hx.2 (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u)
      rw [hb_chart x hx.1 u, hmf_φ₁ x hx u, hfd]
      simp only [α, ψM, ← mul_assoc, ← Real.exp_add]
      have h0 : (1 + m) * ψbar (φ x).1 + -(1 + m) * ψbar (φ x).1 = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    exact mvfderiv_eq_of_conformalBrinkmannChart hdim hk hm hcov hb hb₀ hmkb hA hdom
      hφ₁_src hφ₁_tgt (hψM_on.mono hφ₁_src_sub) hg₁ hb₁ x₁ hx₁_φ₁
  let gU := g.restrictOpenTangentSpace U
  let covU := restrictCovariantDerivative cov U
  let fU : (y : U) → TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (f (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap
  have hdψU : ∀ x : U, mvfderiv I ψU x = fU x := fun x ↦ by
    ext v
    have h1 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ)) (f := ψM) (x := x) v
    simp only [fU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply, ← hdψ_M (x : M) x.2]
    exact h1
  let hφ_exp : ContMDiff I 𝓘(ℝ) ∞ (fun x : U ↦ Real.exp (-2 * m * ψU x)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψU)
  let gT_psi := gU.rescale (fun x : U ↦ Real.exp (-2 * m * ψU x)) hφ_exp
    (fun _ ↦ (Real.exp_pos _).ne')
  let gT := gU.rescale
    (fun x : U ↦ Real.exp ((m / (1 - m)) * ∫ s in (φ p₀).1..(φ (x : M)).1, ρ s))
    hscale (fun _ ↦ (Real.exp_pos _).ne')
  have hgT_eq : gT = gT_psi := by
    ext x u₁ u₂
    simp only [gT, gT_psi, ContMDiffNondegenerateMetric.rescale_apply, hexp_eq x]
  let covTU := covU.addOneForm ((-m) • gU.conformalTwistForm fU)
  have hlcTU : gT.IsLeviCivitaConnection covTU := by
    rw [hgT_eq]
    exact isLeviCivitaConnection_rescale_neg_two_mul (isLeviCivitaConnection_restrict hcov U) m
      hψU hdψU
  have hcov'U_eq : ∀ (Y : Π y : U, TangentSpace I y) (x : U), MDiffAt (T% Y) x →
      restrictCovariantDerivative cov' U Y x = covTU Y x :=
    restrictCovariantDerivative_conformalTwist_eq hcov'_eq U
  have hlc_cov'U : gT.IsLeviCivitaConnection (restrictCovariantDerivative cov' U) :=
    isLeviCivitaConnection_of_covariantDerivative_eq hlcTU
      (restrictCovariantDerivative_torsion_eq_zero ((isBerwaldConnection_iff I).1 hcov').1 U)
      (fun Y x hY ↦ (hcov'U_eq Y x hY).symm)
  refine ⟨hscale, hlc_cov'U, fun Y x hY ↦ ContinuousLinearMap.ext fun v ↦
    gT.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc_cov'U hY v⟩

/-- **Proposition 11 (`prop:main_previous`, equivalence)**: for a Berwald `m`-Kropina space
(`dim M = k + 2 > 2`, `m ≠ 0`, nowhere-vanishing closed null `1`-form `b`), `F` is locally
metrizable if and only if around every point `p₀ : M` there exist smooth coordinates
`φ : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ))` and smooth functions `Htilde, ρ, W, h` (with
`h` symmetric and nondegenerate) such that `b = du` and
`g = -2 du dv + (Htilde(u, x) + ρ(u) v) du² + 2 W(u, x) du dx + h(u, x) dx²` on `φ.source`
(Eq. (29)). -/
theorem prop11_closed_null_metrization [I.Boundaryless]
    {k : ℕ} (hdim : Module.finrank ℝ E = k + 2) (hk : 0 < k) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hnull : ∀ x : M, covectorNormSqManifold g b x = 0)
    (hclosed : ∀ x : M, TauCeti.mextDeriv (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (b y)) x = 0)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    (hB : IsBerwaldMetric I A (mKropinaMetric g b m)) :
    IsLocallyMetrizableBerwald I A (mKropinaMetric g b m) ↔
      ∀ p₀ : M,
        ∃ (φ : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ)))
          (Htilde : ℝ × (Fin k → ℝ) → ℝ)
          (ρ : ℝ → ℝ)
          (W : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ)
          (h : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ),
          p₀ ∈ φ.source ∧
          ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) ∞ φ φ.source ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I ∞ φ.symm φ.target ∧
          ContDiffOn ℝ ∞ Htilde ((fun z : ℝ × ℝ × (Fin k → ℝ) ↦ (z.1, z.2.2)) '' φ.target) ∧
          ContDiffOn ℝ ∞ ρ (Prod.fst '' φ.target) ∧
          ContDiffOn ℝ ∞ W ((fun z : ℝ × ℝ × (Fin k → ℝ) ↦ (z.1, z.2.2)) '' φ.target) ∧
          ContDiffOn ℝ ∞ h ((fun z : ℝ × ℝ × (Fin k → ℝ) ↦ (z.1, z.2.2)) '' φ.target) ∧
          (∀ p ∈ (fun z : ℝ × ℝ × (Fin k → ℝ) ↦ (z.1, z.2.2)) '' φ.target,
            (h p).toBilinForm.IsSymm ∧ (h p).toBilinForm.Nondegenerate) ∧
          (∀ x ∈ φ.source, ∀ u : TangentSpace I x,
            b x u = (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u).1) ∧
          (∀ x ∈ φ.source, ∀ u₁ u₂ : TangentSpace I x,
            g x u₁ u₂ =
              brinkmannBilinForm
                (Htilde ((φ x).1, (φ x).2.2) + ρ (φ x).1 * (φ x).2.1)
                (W ((φ x).1, (φ x).2.2)) (h ((φ x).1, (φ x).2.2))
                (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₁)
                (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₂)) := by
  constructor
  · intro hloc p₀
    obtain ⟨φ₀, ψ, H, W, h, hp₀, hφ₀_src, hφ₀_tgt, hψ, hH_cd, hW_cd, hh_cd, hh_symm_nd,
      hg₀_chart, hb₀_chart⟩ :=
      (prop12_null_metrization_classification hdim hk hm hcov hb hb₀ hnull hA hdom hB).1 hloc p₀
    obtain ⟨v₀, hv₀⟩ := hA.isConicSubbundle.exists_mem_fiber p₀
    have hm_neg1 : m ≠ -1 :=
      (hA.mKropinaMetric_ne_neg_one (by omega) hv₀ (hdom _ hv₀).1 (hdom _ hv₀).2).1
    let z₀ := φ₀ p₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 φ₀.open_target z₀ (φ₀.map_source hp₀)
    have hψ_only_u := psi_depends_only_on_u_of_closed hm_neg1 hb hclosed hφ₀_src hφ₀_tgt hψ
      hb₀_chart hball
    let Iu : Set ℝ := Set.Ioo (z₀.1 - δ) (z₀.1 + δ)
    let ψ₁ : ℝ → ℝ := fun u ↦ ψ (φ₀.symm (u, z₀.2.1, z₀.2.2))
    have hψc : ContDiffOn ℝ ∞ (fun z ↦ ψ (φ₀.symm z)) φ₀.target :=
      (hψ.comp hφ₀_tgt (fun z hz ↦ φ₀.map_target hz)).contDiffOn
    have hline_maps : Set.MapsTo (fun u : ℝ ↦ (u, z₀.2.1, z₀.2.2)) Iu φ₀.target := fun u hu ↦
      hball ((mem_ball_prod_iff z₀ _ δ).2
        ⟨hu, ⟨by linarith, by linarith⟩, Metric.mem_ball_self hδ⟩)
    have hψ₁_cd : ContDiffOn ℝ ∞ ψ₁ Iu :=
      hψc.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)).contDiffOn hline_maps
    let α : ℝ → ℝ := fun u ↦ (1 + m) * ψ₁ u
    let β : ℝ → ℝ := fun u ↦ (m - 1) * ψ₁ u
    have hα : ContDiffOn ℝ ∞ α Iu := contDiffOn_const.mul hψ₁_cd
    have hβ : ContDiffOn ℝ ∞ β Iu := contDiffOn_const.mul hψ₁_cd
    obtain ⟨uHomeo, Φ, -, huHomeo_sub, -, -, huHomeo_symm_cd, hz₀Φ, hΦ_sub, hΦ_app, hΦ_symm_app,
      hΦ_cd, hΦ_symm_cd, hfst_img, hux_img, hΦ_fderiv⟩ := brinkmannCoordTransform z₀ hδ hα hβ
    let φ : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ)) := φ₀.trans Φ
    have hp₀_φ : p₀ ∈ φ.source := ⟨hp₀, hz₀Φ⟩
    have hφ_src_sub : φ.source ⊆ φ₀.source := fun _ hx ↦ hx.1
    have hφ_tgt_eq : φ.target = Φ.target := by
      ext w; simp only [φ, OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun hw ↦ hw.1, fun hw ↦ ⟨hw, hball (hΦ_sub (Φ.map_target hw))⟩⟩
    have hφ_src : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) ∞ φ φ.source :=
      hΦ_cd.contMDiffOn.comp (hφ₀_src.mono hφ_src_sub) (fun _ hx ↦ hx.2)
    have hφ_tgt : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I ∞ φ.symm φ.target := by
      rw [hφ_tgt_eq]
      exact (hφ₀_tgt.comp hΦ_symm_cd.contMDiffOn
        (fun w hw ↦ hball (hΦ_sub (Φ.map_target hw)))).congr fun _ _ ↦ rfl
    let S_ux : Set (ℝ × (Fin k → ℝ)) := uHomeo.target ×ˢ Metric.ball z₀.2.2 δ
    have hux_maps : Set.MapsTo (fun p : ℝ × (Fin k → ℝ) ↦ (uHomeo.symm p.1, p.2)) S_ux
        ((fun z : ℝ × ℝ × (Fin k → ℝ) ↦ (z.1, z.2.2)) '' φ₀.target) := fun p hp ↦
      ⟨(uHomeo.symm p.1, z₀.2.1, p.2), hball ((mem_ball_prod_iff z₀ _ δ).2
        ⟨huHomeo_sub (uHomeo.map_target (Set.mem_prod.1 hp).1),
          ⟨by linarith, by linarith⟩, (Set.mem_prod.1 hp).2⟩), rfl⟩
    have hux_cd : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin k → ℝ) ↦ (uHomeo.symm p.1, p.2)) S_ux :=
      (huHomeo_symm_cd.comp contDiff_fst.contDiffOn (fun _ hp ↦ (Set.mem_prod.1 hp).1)).prodMk
        contDiff_snd.contDiffOn
    have hψ₁_symm_cd : ContDiffOn ℝ ∞ (fun u ↦ ψ₁ (uHomeo.symm u)) uHomeo.target :=
      hψ₁_cd.comp huHomeo_symm_cd (fun _ hu ↦ huHomeo_sub (uHomeo.map_target hu))
    let Htilde : ℝ × (Fin k → ℝ) → ℝ :=
      fun p ↦ Real.exp (-2 * ψ₁ (uHomeo.symm p.1)) * H (uHomeo.symm p.1, p.2)
    let ρ : ℝ → ℝ :=
      fun u ↦ 2 * Real.exp (-(1 + m) * ψ₁ (uHomeo.symm u)) * (m - 1) * deriv ψ₁ (uHomeo.symm u)
    let Wbar : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ :=
      fun p ↦ Real.exp ((m - 1) * ψ₁ (uHomeo.symm p.1)) • W (uHomeo.symm p.1, p.2)
    let hbar : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ :=
      fun p ↦ Real.exp (2 * m * ψ₁ (uHomeo.symm p.1)) • h (uHomeo.symm p.1, p.2)
    have hHtilde_cd : ContDiffOn ℝ ∞ Htilde S_ux :=
      (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul
        (hψ₁_symm_cd.comp contDiff_fst.contDiffOn (fun _ hp ↦ (Set.mem_prod.1 hp).1)))).mul
        (hH_cd.comp hux_cd hux_maps)
    have hρ_cd : ContDiffOn ℝ ∞ ρ uHomeo.target := by
      have hdψ₁_cd : ContDiffOn ℝ ∞ (deriv ψ₁) Iu :=
        (hψ₁_cd.deriv_of_isOpen isOpen_Ioo (by simp))
      exact ((contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn
        (contDiffOn_const.mul hψ₁_symm_cd))).mul contDiffOn_const).mul
        (hdψ₁_cd.comp huHomeo_symm_cd (fun _ hu ↦ huHomeo_sub (uHomeo.map_target hu)))
    have hWbar_cd : ContDiffOn ℝ ∞ Wbar S_ux :=
      (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul
        (hψ₁_symm_cd.comp contDiff_fst.contDiffOn (fun _ hp ↦ (Set.mem_prod.1 hp).1)))).smul
        (hW_cd.comp hux_cd hux_maps)
    have hhbar_cd : ContDiffOn ℝ ∞ hbar S_ux :=
      (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul
        (hψ₁_symm_cd.comp contDiff_fst.contDiffOn (fun _ hp ↦ (Set.mem_prod.1 hp).1)))).smul
        (hh_cd.comp hux_cd hux_maps)
    have hhbar_symm_nd : ∀ p ∈ S_ux,
        (hbar p).toBilinForm.IsSymm ∧ (hbar p).toBilinForm.Nondegenerate := fun p hp ↦ by
      obtain ⟨hsym, hnd⟩ := hh_symm_nd _ (hux_maps hp)
      have hpos : Real.exp (2 * m * ψ₁ (uHomeo.symm p.1)) ≠ 0 := (Real.exp_pos _).ne'
      refine ⟨⟨fun a c ↦ by
        simp only [hbar, ContinuousLinearMap.toBilinForm_apply, smul_apply,
          smul_eq_mul, show h (uHomeo.symm p.1, p.2) a c = h (uHomeo.symm p.1, p.2) c a from
            hsym.eq a c]⟩,
        ⟨fun a ha ↦ hnd.1 a fun c ↦ (mul_eq_zero.mp (by
          simpa [hbar, ContinuousLinearMap.toBilinForm_apply] using ha c)).resolve_left hpos,
         fun c hc ↦ hnd.2 c fun a ↦ (mul_eq_zero.mp (by
          simpa [hbar, ContinuousLinearMap.toBilinForm_apply] using hc a)).resolve_left hpos⟩⟩
    have hmf_φ : ∀ x ∈ φ.source, ∀ u : TangentSpace I x,
        mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u =
          fderiv ℝ Φ (φ₀ x) (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ₀ x u) := fun x hx u ↦ by
      have hφd := (hφ₀_src.contMDiffAt (φ₀.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
      have hΦd := (hΦ_cd.differentiableOn (by simp)).differentiableAt (Φ.open_source.mem_nhds hx.2)
      exact DFunLike.congr_fun (hΦd.hasFDerivAt.hasMFDerivAt.comp x hφd.hasMFDerivAt).mfderiv u
    refine ⟨φ, Htilde, ρ, Wbar, hbar, hp₀_φ, hφ_src, hφ_tgt,
      by rwa [hφ_tgt_eq, hux_img], by rwa [hφ_tgt_eq, hfst_img],
      by rwa [hφ_tgt_eq, hux_img], by rwa [hφ_tgt_eq, hux_img],
      by rwa [hφ_tgt_eq, hux_img], fun x hx u ↦ ?_, fun x hx u₁ u₂ ↦ ?_⟩
    · have hψx : ψ x = ψ₁ (φ₀ x).1 := by
        have h1 := hψ_only_u (φ₀ x) (hΦ_sub hx.2)
        rwa [φ₀.left_inv hx.1] at h1
      have hfd := hΦ_fderiv (φ₀ x) hx.2 (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ₀ x u)
      rw [hb₀_chart x hx.1 u, hmf_φ x hx u, hfd, hψx]
    · have hu_src : (φ₀ x).1 ∈ uHomeo.source := by
        have hw : (Φ (φ₀ x)).1 ∈ uHomeo.target := by
          rw [← hfst_img]; exact ⟨Φ (φ₀ x), Φ.map_source hx.2, rfl⟩
        have h1 : uHomeo.symm (uHomeo (φ₀ x).1) = (φ₀ x).1 := by
          have hL := congrArg Prod.fst (Φ.left_inv hx.2)
          simpa [hΦ_symm_app, hΦ_app] using hL
        have h2 := uHomeo.map_target hw
        simpa [hΦ_app, h1] using h2
      have hψx : ψ x = ψ₁ (φ₀ x).1 := by
        have h1 := hψ_only_u (φ₀ x) (hΦ_sub hx.2)
        rwa [φ₀.left_inv hx.1] at h1
      have hderiv_β : deriv β (φ₀ x).1 = (m - 1) * deriv ψ₁ (φ₀ x).1 :=
        ((((hψ₁_cd.differentiableOn (by simp)).differentiableAt
          (isOpen_Ioo.mem_nhds (huHomeo_sub hu_src))).hasDerivAt).const_mul (m - 1)).deriv
      have hu_inv : uHomeo.symm (φ x).1 = (φ₀ x).1 := by
        change uHomeo.symm (Φ (φ₀ x)).1 = (φ₀ x).1
        rw [hΦ_app]; exact uHomeo.left_inv hu_src
      have hv_val : (φ x).2.1 = Real.exp ((m - 1) * ψ₁ (φ₀ x).1) * (φ₀ x).2.1 := by
        change (Φ (φ₀ x)).2.1 = _; rw [hΦ_app]
      have hx_val : (φ x).2.2 = (φ₀ x).2.2 := by
        change (Φ (φ₀ x)).2.2 = _; rw [hΦ_app]
      have hfd1 := hΦ_fderiv (φ₀ x) hx.2 (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ₀ x u₁)
      have hfd2 := hΦ_fderiv (φ₀ x) hx.2 (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ₀ x u₂)
      rw [hg₀_chart x hx.1 u₁ u₂, hψx, hmf_φ x hx u₁, hmf_φ x hx u₂,
        hfd1, hfd2, hderiv_β]
      simp only [Htilde, ρ, Wbar, hbar, hu_inv, hv_val, hx_val, α, β]
      exact brinkmannBilinForm_forward_change m (ψ₁ (φ₀ x).1) (deriv ψ₁ (φ₀ x).1) (φ₀ x).2.1
        (H ((φ₀ x).1, (φ₀ x).2.2)) (W ((φ₀ x).1, (φ₀ x).2.2)) (h ((φ₀ x).1, (φ₀ x).2.2))
        (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ₀ x u₁)
        (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ₀ x u₂)
  · intro hcharts
    obtain ⟨cov', hcov'_sm, hcov'⟩ := (isBerwaldMetric_iff I).1 hB
    let _ := hcov'_sm
    refine (isLocallyMetrizableBerwald_iff_of_isBerwaldConnection hA hcov').2
      (isLocallyMetrizableConnection_iff.2 fun p₀ ↦ ?_)
    obtain ⟨φ, Htilde, ρ, W, h, hp₀, hφ_src, hφ_tgt, -, hρ, -, -, -, hb_chart, hg_chart⟩ :=
      hcharts p₀
    let z₀ := φ p₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 φ.open_target z₀ (φ.map_source hp₀)
    let φB : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ)) :=
      φ.trans (OpenPartialHomeomorph.ofSet (Metric.ball z₀ δ) Metric.isOpen_ball)
    have hp₀B : p₀ ∈ φB.source := ⟨hp₀, Metric.mem_ball_self hδ⟩
    have hφB_src_sub : φB.source ⊆ φ.source := fun _ hx ↦ hx.1
    have hφB_tgt_eq : φB.target = Metric.ball z₀ δ := by
      ext w
      simp only [φB, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
        OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply, Set.mem_inter_iff,
        Set.mem_preimage]
      exact ⟨fun hw ↦ hw.1, fun hw ↦ ⟨hw, hball hw⟩⟩
    have hφB_src : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) ∞ φB φB.source :=
      (hφ_src.mono hφB_src_sub).congr fun _ _ ↦ rfl
    have hφB_tgt : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I ∞ φB.symm φB.target :=
      (hφ_tgt.mono (hφB_tgt_eq.symm ▸ hball)).congr fun _ _ ↦ rfl
    have hfstB : Prod.fst '' φB.target = Set.Ioo (z₀.1 - δ) (z₀.1 + δ) := by
      rw [hφB_tgt_eq]; ext u; constructor
      · rintro ⟨w, hw, rfl⟩; exact ((mem_ball_prod_iff z₀ w δ).1 hw).1
      · intro hu
        exact ⟨(u, z₀.2.1, z₀.2.2), (mem_ball_prod_iff z₀ _ δ).2
          ⟨hu, ⟨by linarith, by linarith⟩, Metric.mem_ball_self hδ⟩, rfl⟩
    have hconvB : Convex ℝ (Prod.fst '' φB.target) := by
      rw [hfstB]; exact convex_Ioo _ _
    have hρB : ContDiffOn ℝ ∞ ρ (Prod.fst '' φB.target) :=
      hρ.mono (Set.image_mono (hφB_tgt_eq.symm ▸ hball))
    have hmfB : ∀ x ∈ φB.source, mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φB x =
        mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x := fun _ _ ↦ rfl
    obtain ⟨hscale, hlc, -⟩ := prop11_closed_null_metrization_explicit hdim hk hm hcov hb hb₀ hnull
      hA hdom hcov' hp₀B hφB_src hφB_tgt hconvB hρB
      (fun x hx u ↦ by rw [hmfB x hx]; exact hb_chart x hx.1 u)
      (fun x hx u₁ u₂ ↦ by rw [hmfB x hx]; exact hg_chart x hx.1 u₁ u₂)
    exact ⟨⟨φB.source, φB.open_source⟩, hp₀B, _, hlc⟩

end Proposition11

end Papers.arxiv_2407_00094

end
