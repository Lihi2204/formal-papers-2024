module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred S. Carasso, "Data assimilation in 2D
   incompressible Navier-Stokes equations, using a stabilized explicit $O(\Delta t)^2$ leapfrog
   finite difference scheme run backward in time", arXiv:2411.14617,
   https://arxiv.org/abs/2411.14617, DOI: https://doi.org/10.6028/NIST.TN.2299. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14617.KnopsPayneODE

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.Gradient

/-!
# Knops–Payne PDE Backward Stability for 2D Incompressible Navier–Stokes

Derives the Knops–Payne second-order differential inequality, backward
logarithmic-convexity estimate, and a priori uncertainty bound
from classical 2D incompressible Navier–Stokes solutions (`TauCeti.PDE.IsClassicalNavierStokesOn`)
on `unitSquareDomain`, under standard Lean axioms.

## Main declarations

* `SatisfiesKnopsPayneBdy`: unified no-slip / matching-Dirichlet and free-slip boundary predicate.
* `knopsPayne_diff_ineq_general`, `knopsPayne_logConvexity_general`,
  `knopsPayne_aPriori_bound_general`: general Knops–Payne backward stability bounds.
* `knopsPayne_diff_ineq`, `knopsPayne_logConvexity`, `knopsPayne_aPriori_bound`: no-slip
  corollaries.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace Real ContDiff Gradient
open InnerProductSpace Laplacian MeasureTheory Set Metric Filter Topology
open TauCeti.PDE (directionalConvection IsClassicalNavierStokesOn IsClassicalDivergenceFreeOn)

namespace Papers.arxiv_2411_14617

section KnopsPaynePDE

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private lemma deriv_uncurry_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E2 → E} {Ut : Set ℝ} {Ux : Set E2} (hUt : IsOpen Ut) (hUx : IsOpen Ux)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ut ×ˢ Ux)) {t : ℝ} (ht : t ∈ Ut)
    {x : E2} (hx : x ∈ Ux) :
    HasDerivAt (fun s ↦ f s x) (fderiv ℝ (Function.uncurry f) (t, x) (1, 0)) t := by
  have hda : DifferentiableAt ℝ (Function.uncurry f) (t, x) :=
    (hf.contDiffAt ((hUt.prod hUx).mem_nhds ⟨ht, hx⟩)).differentiableAt one_ne_zero
  have hpair : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : E2)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact hda.hasFDerivAt.comp_hasDerivAt t hpair

private lemma hasDerivAt_coord {f : ℝ → E2 → E2} {Ut : Set ℝ} {Ux : Set E2} (hUt : IsOpen Ut)
    (hUx : IsOpen Ux) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ut ×ˢ Ux)) {t : ℝ} (ht : t ∈ Ut)
    {x : E2} (hx : x ∈ Ux) (i : Fin 2) :
    HasDerivAt (fun s ↦ f s x i) (deriv (fun s ↦ f s x) t i) t := by
  have hd := deriv_uncurry_eq_fderiv hUt hUx hf ht hx
  have hd' := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
  rw [← hd.deriv] at hd'; exact hd'

private lemma contDiffOn_deriv_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E2 → E} {Ut : Set ℝ} {Ux : Set E2} (hUt : IsOpen Ut) (hUx : IsOpen Ux)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ut ×ˢ Ux)) :
    ContDiffOn ℝ 1 (fun p : ℝ × E2 ↦ deriv (fun s ↦ f s p.2) p.1) (Ut ×ˢ Ux) :=
  ((hf.fderiv_of_isOpen (hUt.prod hUx) (by norm_num)).clm_apply contDiffOn_const).congr
    fun p hp ↦ (deriv_uncurry_eq_fderiv hUt hUx (hf.of_le (by norm_num)) hp.1 hp.2).deriv

private lemma contDiffOn_partialDeriv_uncurry {f : ℝ → E2 → ℝ} {Ut : Set ℝ} {Ux : Set E2}
    (hUt : IsOpen Ut) (hUx : IsOpen Ux) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ut ×ˢ Ux))
    (j : Fin 2) :
    ContDiffOn ℝ 1 (fun p : ℝ × E2 ↦ partialDeriv j (f p.1) p.2) (Ut ×ˢ Ux) := by
  refine ((hf.fderiv_of_isOpen (hUt.prod hUx) (by norm_num)).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))))).congr fun p hp ↦ ?_
  have hda := (hf.contDiffAt ((hUt.prod hUx).mem_nhds hp)).differentiableAt (by norm_num)
  have hin : HasFDerivAt (fun y : E2 ↦ (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ E2) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  rw [partialDeriv_apply]
  change (fderiv ℝ (Function.uncurry f ∘ (p.1, ·)) p.2) (EuclideanSpace.single j 1) = _
  rw [(hda.hasFDerivAt.comp p.2 hin).fderiv]; rfl

private lemma contDiffOn_slice_x {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : ℝ → E2 → E} {Ut : Set ℝ} {Ux : Set E2}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Ut ×ˢ Ux)) {t : ℝ} (ht : t ∈ Ut) :
    ContDiffOn ℝ n (f t) Ux :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx ↦ ⟨ht, hx⟩

private lemma contDiffOn_deriv_slice_x {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E2 → E} {Ut : Set ℝ} {Ux : Set E2} (hUt : IsOpen Ut) (hUx : IsOpen Ux)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ut ×ˢ Ux)) {t : ℝ} (ht : t ∈ Ut) :
    ContDiffOn ℝ 1 (fun x ↦ deriv (fun s ↦ f s x) t) Ux :=
  (contDiffOn_deriv_uncurry hUt hUx hf).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hx ↦ ⟨ht, hx⟩

private lemma deriv_partialDeriv_eq_partialDeriv_deriv {f : ℝ → E2 → ℝ} {Ut : Set ℝ} {Ux : Set E2}
    (hUt : IsOpen Ut) (hUx : IsOpen Ux) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ut ×ˢ Ux))
    (j : Fin 2) {t : ℝ} (ht : t ∈ Ut) {x : E2} (hx : x ∈ Ux) :
    deriv (fun s ↦ partialDeriv j (f s) x) t =
      partialDeriv j (fun y ↦ deriv (fun s ↦ f s y) t) x := by
  let U := Function.uncurry f
  let vt : ℝ × E2 := (1, 0); let vx : ℝ × E2 := (0, EuclideanSpace.single j 1)
  have hU_at : ContDiffAt ℝ 2 U (t, x) := hf.contDiffAt ((hUt.prod hUx).mem_nhds ⟨ht, hx⟩)
  have hU_fd : DifferentiableAt ℝ (fderiv ℝ U) (t, x) :=
    (hU_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev_t : (fun s ↦ partialDeriv j (f s) x) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ U (s, x) vx :=
    Filter.eventually_of_mem (hUt.mem_nhds ht) fun s hs ↦ by
      have hda : DifferentiableAt ℝ U (s, x) :=
        (hf.contDiffAt ((hUt.prod hUx).mem_nhds ⟨hs, hx⟩)).differentiableAt (by norm_num)
      have hin : HasFDerivAt (fun y : E2 ↦ (s, y)) (ContinuousLinearMap.inr ℝ ℝ E2) x :=
        (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
      dsimp only
      rw [partialDeriv_apply]
      change (fderiv ℝ (U ∘ (s, ·)) x) (EuclideanSpace.single j 1) = _
      rw [(hda.hasFDerivAt.comp x hin).fderiv]; rfl
  have hev_x : (fun y ↦ deriv (fun s ↦ f s y) t) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ U (t, y) vt :=
    Filter.eventually_of_mem (hUx.mem_nhds hx) fun y hy ↦
      (deriv_uncurry_eq_fderiv hUt hUx (hf.of_le (by norm_num)) ht hy).deriv
  have hd_left : HasDerivAt (fun s ↦ fderiv ℝ U (s, x) vx)
      (fderiv ℝ (fderiv ℝ U) (t, x) vt vx) t := by
    have h1 : HasDerivAt (fun s ↦ (s, x)) vt t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    simpa using (hU_fd.hasFDerivAt.comp_hasDerivAt t h1).clm_apply (hasDerivAt_const t vx)
  have hd_right : HasFDerivAt (fun y ↦ fderiv ℝ U (t, y) vt)
      ((fderiv ℝ (fderiv ℝ U) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _) |>.flip vt) x := by
    have h1 : HasFDerivAt (fun y : E2 ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E2) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    exact ((hU_fd.hasFDerivAt.comp x h1).clm_apply (hasFDerivAt_const vt x)).congr_fderiv (by simp)
  rw [hev_t.deriv_eq, hd_left.deriv, partialDeriv_apply, hev_x.fderiv_eq, hd_right.fderiv]
  exact (ContDiffAt.isSymmSndFDerivAt hU_at (by norm_num)).eq vt vx

private lemma hasDerivAt_partialDeriv_coord {f : ℝ → E2 → E2} {Ut : Set ℝ} {Ux : Set E2}
    (hUt : IsOpen Ut) (hUx : IsOpen Ux) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ut ×ˢ Ux))
    {t : ℝ} (ht : t ∈ Ut) {x : E2} (hx : x ∈ Ux) (i j : Fin 2) :
    HasDerivAt (fun s ↦ partialDeriv j (fun y ↦ f s y i) x)
      (partialDeriv j (fun y ↦ deriv (fun s ↦ f s y) t i) x) t := by
  have hfi : ContDiffOn ℝ 2 (Function.uncurry (fun s y ↦ f s y i)) (Ut ×ˢ Ux) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hf (mapsTo_univ _ _)
  have hda := (((contDiffOn_partialDeriv_uncurry hUt hUx hfi j).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hs ↦ ⟨hs, hx⟩).differentiableOn
    one_ne_zero).differentiableAt (hUt.mem_nhds ht)
  have hcomm : deriv (fun s ↦ partialDeriv j (fun y ↦ f s y i) x) t =
      partialDeriv j (fun y ↦ deriv (fun s ↦ f s y) t i) x := by
    rw [deriv_partialDeriv_eq_partialDeriv_deriv hUt hUx hfi j ht hx]
    exact partialDeriv_congr_nhds j (Filter.eventually_of_mem (hUx.mem_nhds hx) fun y hy ↦
      (hasDerivAt_coord hUt hUx (hf.of_le (by norm_num)) ht hy i).deriv)
  exact hcomm ▸ hda.hasDerivAt

private lemma spatialDiv_deriv_eq_zero {u : ℝ → E2 → E2} {Ut : Set ℝ} {Ω : Set E2}
    (hUt : IsOpen Ut) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ut ×ˢ Ω))
    (hdiv : ∀ t ∈ Ut, IsClassicalDivergenceFreeOn Ω (u t)) {t : ℝ} (ht : t ∈ Ut) {x : E2}
    (hx : x ∈ Ω) : spatialDiv (fun y ↦ deriv (fun s ↦ u s y) t) x = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_two]
  have hev_sum : (fun s ↦ partialDeriv 0 (fun y ↦ u s y 0) x +
      partialDeriv 1 (fun y ↦ u s y 1) x) =ᶠ[𝓝 t] fun _ ↦ 0 :=
    Filter.eventually_of_mem (hUt.mem_nhds ht) fun s hs ↦ by
      have hds := (contDiffOn_slice_x hu hs).differentiableOn (by norm_num)
      have hpt := (hdiv s hs).pointwiseDiv_eq_zero hx
      rw [← spatialDiv_eq_pointwiseDiv (hds.differentiableAt (hΩ.mem_nhds hx)),
        spatialDiv_apply, Fin.sum_univ_two] at hpt
      exact hpt
  rw [← ((hasDerivAt_partialDeriv_coord hUt hΩ hu ht hx 0 0).fun_add
    (hasDerivAt_partialDeriv_coord hUt hΩ hu ht hx 1 1)).deriv]
  exact hev_sum.deriv_eq.trans (deriv_const t 0)

private lemma eq_zero_on_unitSquareBox_of_eq_zero_on_unitSquareDomain {E : Type*}
    [TopologicalSpace E] [T2Space E] [Zero E] {f : E2 → E}
    (hf : ContinuousOn f unitSquareBox) (h0 : ∀ x ∈ unitSquareDomain, f x = 0) :
    ∀ x ∈ unitSquareBox, f x = 0 :=
  Set.EqOn.of_subset_closure h0 hf continuousOn_const
    (interior_unitSquareBox ▸ interior_subset) closure_unitSquareDomain.symm.subset

private lemma box_add {f g : E2 → ℝ} (hf : IntegrableOn f unitSquareBox volume)
    (hg : IntegrableOn g unitSquareBox volume) :
    IntegrableOn (fun x ↦ f x + g x) unitSquareBox volume := hf.add hg

private lemma box_sub {f g : E2 → ℝ} (hf : IntegrableOn f unitSquareBox volume)
    (hg : IntegrableOn g unitSquareBox volume) :
    IntegrableOn (fun x ↦ f x - g x) unitSquareBox volume := hf.sub hg

private lemma continuousOn_spatialDiv {u : E2 → E2} {Ux : Set E2} (hUx : IsOpen Ux)
    (hu : ContDiffOn ℝ 1 u Ux) : ContinuousOn (spatialDiv u) Ux := by
  have h : ∀ i : Fin 2, ContinuousOn (partialDeriv i (fun y ↦ u y i)) Ux := fun i ↦
    (contDiffOn_partialDeriv hUx
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hu (mapsTo_univ _ _))
      (m := 0) (by norm_num) i).continuousOn
  rw [show spatialDiv u = fun x ↦ partialDeriv 0 (fun y ↦ u y 0) x +
      partialDeriv 1 (fun y ↦ u y 1) x by ext x; rw [spatialDiv_apply, Fin.sum_univ_two]]
  exact (h 0).add (h 1)

private lemma hasDerivAt_integral_unitSquareBox {g : ℝ → E2 → ℝ} {Ut : Set ℝ} {Ux : Set E2}
    (hUt : IsOpen Ut) (hUx_open : IsOpen Ux) (hUx_sub : unitSquareBox ⊆ Ux)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Ut ×ˢ Ux)) {t : ℝ} (ht : t ∈ Ut) :
    HasDerivAt (fun s ↦ ∫ x in unitSquareBox, g s x)
      (∫ x in unitSquareBox, deriv (fun s ↦ g s x) t) t := by
  have hfd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (hUt.mem_nhds ht)
    isCompact_unitSquareBox isCompact_unitSquareBox.measure_lt_top.ne Subset.rfl
    (hg.mono (Set.prod_mono_right hUx_sub))
  have hint_deriv : IntegrableOn (fun x ↦ fderiv ℝ (fun s ↦ g s x) t) unitSquareBox volume := by
    have hfd_u : ContinuousOn (fderiv ℝ (Function.uncurry g)) (Ut ×ˢ Ux) :=
      (hg.fderiv_of_isOpen (hUt.prod hUx_open)
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    have heq : Set.EqOn (fun x ↦ fderiv ℝ (fun s ↦ g s x) t)
        (fun x ↦ (fderiv ℝ (Function.uncurry g) (t, x)).comp (ContinuousLinearMap.inl ℝ ℝ E2))
        unitSquareBox := fun x hx ↦ by
      have hda : DifferentiableAt ℝ (Function.uncurry g) (t, x) :=
        (hg.contDiffAt ((hUt.prod hUx_open).mem_nhds ⟨ht, hUx_sub hx⟩)).differentiableAt one_ne_zero
      have hinl : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ E2) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
      change fderiv ℝ (Function.uncurry g ∘ (·, x)) t = _
      rw [(hda.hasFDerivAt.comp t hinl).fderiv]
    exact ((((ContinuousLinearMap.compL ℝ ℝ (ℝ × E2) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ E2)).continuous.comp_continuousOn
      (hfd_u.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨ht, hUx_sub hx⟩)).congr heq).integrableOn_compact isCompact_unitSquareBox
  have h1 := hfd.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hint_deriv 1] at h1
  exact h1.congr_deriv (integral_congr_ae (Eventually.of_forall fun _ ↦ rfl))

private lemma directionalConvection_apply_coord {a b : E2 → E2} {x : E2}
    (hb : DifferentiableAt ℝ b x) (i : Fin 2) :
    directionalConvection a b x i = ∑ j : Fin 2, a x j * partialDeriv j (fun y ↦ b y i) x := by
  rw [TauCeti.PDE.directionalConvection_apply]
  have hrepr : a x = ∑ j : Fin 2, (a x j) • EuclideanSpace.single j (1 : ℝ) := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_two]
  conv_lhs => rw [hrepr, map_sum]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← partialDeriv_apply, ← partialDeriv_apply,
    ← partialDeriv_proj 0 i hb, ← partialDeriv_proj 1 i hb]

private lemma deriv_eq_zero_on_frontier {f : ℝ → E2 → E2} {Ut : Set ℝ} (hUt : IsOpen Ut)
    (hbdy : ∀ s ∈ Ut, ∀ x ∈ frontier unitSquareBox, f s x = 0) {t : ℝ} (ht : t ∈ Ut)
    {x : E2} (hx : x ∈ frontier unitSquareBox) : deriv (fun s ↦ f s x) t = 0 :=
  (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hUt.mem_nhds ht) fun s hs ↦
    hbdy s hs x hx)).trans (deriv_const t 0)

private lemma deriv_coord_eq_zero_on_face {f : ℝ → E2 → E2} {Ut : Set ℝ} {Ux : Set E2}
    (hUt : IsOpen Ut) (hUx : IsOpen Ux) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ut ×ˢ Ux))
    {i : Fin 2} {x : E2} (hx : x ∈ Ux) {t : ℝ} (ht : t ∈ Ut) (h0 : ∀ s ∈ Ut, f s x i = 0) :
    deriv (fun s ↦ f s x) t i = 0 := by
  rw [← (hasDerivAt_coord hUt hUx hf ht hx i).deriv,
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hUt.mem_nhds ht) h0), deriv_const]

private lemma mem_frontier_unitSquareBox_of_coord {x : E2} (hx : x ∈ unitSquareBox) {i : Fin 2}
    (hi : x i = 0 ∨ x i = 1) : x ∈ frontier unitSquareBox := by
  rw [frontier, isClosed_unitSquareBox.closure_eq, interior_unitSquareBox]
  refine ⟨hx, fun hmem ↦ ?_⟩
  have hlt := (mem_unitSquareDomain_iff x).mp hmem i
  rcases hi with h0 | h1 <;> linarith

private lemma integral_unitSquareBox_partialDeriv_eq_zero {g : E2 → ℝ} {Ux : Set E2}
    (hUx : IsOpen Ux) (hUx_sub : unitSquareBox ⊆ Ux) (hg : ContDiffOn ℝ 1 g Ux) (i : Fin 2)
    (hbdy : ∀ x ∈ unitSquareBox, (x i = 0 ∨ x i = 1) → g x = 0) :
    ∫ x in unitSquareBox, partialDeriv i g x = 0 := by
  let e0 : E2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  let e : E2 ≃ᵐ ℝ × ℝ := if i = 0 then e0.trans MeasurableEquiv.prodComm else e0
  have he : MeasurePreserving e volume (volume.prod volume) := by
    have he0 : MeasurePreserving e0 volume (volume.prod volume) :=
      (volume_preserving_finTwoArrow ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
    dsimp only [e]; split_ifs
    · exact Measure.measurePreserving_swap.comp he0
    · exact he0
  have he_apply : ∀ x, e x = if i = 0 then (x 1, x 0) else (x 0, x 1) := fun x ↦ by
    fin_cases i <;> rfl
  have he_symm_eq : ∀ s r : ℝ, e.symm (s, r) =
      s • EuclideanSpace.single (1 - i) 1 + r • EuclideanSpace.single i 1 := fun s r ↦ by
    ext j; fin_cases i <;> fin_cases j <;> simp [e, e0] <;> rfl
  have hpre : e ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = unitSquareBox := by
    ext x
    simp only [mem_preimage, mem_prod, mem_Icc, mem_unitSquareBox_iff, Fin.forall_fin_two, he_apply]
    fin_cases i <;> tauto
  have he_symm_cont : Continuous e.symm := by
    rw [show (e.symm : ℝ × ℝ → E2) = fun p ↦
      p.1 • EuclideanSpace.single (1 - i) 1 + p.2 • EuclideanSpace.single i 1 from
      funext fun p ↦ he_symm_eq p.1 p.2]
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hsymm_box : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, e.symm p ∈ unitSquareBox := fun p hp ↦ by
    rw [← hpre, mem_preimage, MeasurableEquiv.apply_symm_apply]; exact hp
  have hpd_cont : ContinuousOn (partialDeriv i g) Ux :=
    (contDiffOn_partialDeriv hUx hg (m := 0) (by norm_num) i).continuousOn
  have hchange : ∫ x in unitSquareBox, partialDeriv i g x =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, partialDeriv i g (e.symm p) ∂(volume.prod volume) := by
    have h := he.setIntegral_preimage_emb e.measurableEmbedding
      (fun p ↦ partialDeriv i g (e.symm p)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    rw [hpre] at h; simpa only [MeasurableEquiv.symm_apply_apply] using h
  rw [hchange, setIntegral_prod (f := fun p ↦ partialDeriv i g (e.symm p))
    ((hpd_cont.comp he_symm_cont.continuousOn
      fun p hp ↦ hUx_sub (hsymm_box p hp)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h01]
  have hd : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r ↦ g (e.symm (s, r)))
      (partialDeriv i g (e.symm (s, y))) y := fun y hy ↦ by
    have hγ : HasDerivAt (fun r : ℝ ↦ e.symm (s, r)) (EuclideanSpace.single i 1) y := by
      rw [show (fun r : ℝ ↦ e.symm (s, r)) = fun r ↦
        s • EuclideanSpace.single (1 - i) 1 + r • EuclideanSpace.single i 1 from
        funext fun r ↦ he_symm_eq s r]
      have hsm := (hasDerivAt_id y).smul_const (EuclideanSpace.single i (1 : ℝ))
      rw [one_smul] at hsm; exact hsm.const_add _
    exact ((hg.differentiableOn one_ne_zero).differentiableAt
      (hUx.mem_nhds (hUx_sub (hsymm_box (s, y) ⟨hs, hy⟩)))).hasFDerivAt.comp_hasDerivAt y hγ
  have hcongr : EqOn (fun y ↦ partialDeriv i g (e.symm (s, y)))
      (deriv fun r ↦ g (e.symm (s, r))) (uIcc 0 1) := fun y hy ↦
    (hd y (uIcc_of_le h01 ▸ hy)).deriv.symm
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_deriv_eq_sub
      (fun y hy ↦ (hd y (uIcc_of_le h01 ▸ hy)).differentiableAt)
      ((hpd_cont.comp (he_symm_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun y hy ↦ hUx_sub (hsymm_box (s, y) ⟨hs, uIcc_of_le h01 ▸ hy⟩))).congr
        hcongr.symm).intervalIntegrable]
  have hcoord : ∀ r : ℝ, e.symm (s, r) i = r := fun r ↦ by rw [he_symm_eq]; fin_cases i <;> simp
  rw [hbdy _ (hsymm_box (s, 1) ⟨hs, right_mem_Icc.mpr h01⟩) (Or.inr (hcoord 1)),
    hbdy _ (hsymm_box (s, 0) ⟨hs, left_mem_Icc.mpr h01⟩) (Or.inl (hcoord 0)), sub_self]

private lemma integral_unitSquareBox_spatialDiv_eq_zero {φ : E2 → E2} {Ux : Set E2}
    (hUx : IsOpen Ux) (hUx_sub : unitSquareBox ⊆ Ux) (hφ : ContDiffOn ℝ 1 φ Ux)
    (hbdy0 : ∀ x ∈ unitSquareBox, (x 0 = 0 ∨ x 0 = 1) → φ x 0 = 0)
    (hbdy1 : ∀ x ∈ unitSquareBox, (x 1 = 0 ∨ x 1 = 1) → φ x 1 = 0) :
    ∫ x in unitSquareBox, spatialDiv φ x = 0 := by
  have hφi : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun y ↦ φ y i) Ux := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hφ (mapsTo_univ _ _)
  have hint : ∀ i : Fin 2, IntegrableOn (partialDeriv i (fun y ↦ φ y i)) unitSquareBox volume :=
    fun i ↦ ((contDiffOn_partialDeriv hUx (hφi i) (m := 0) (by norm_num) i).continuousOn.mono
      hUx_sub).integrableOn_compact isCompact_unitSquareBox
  have hsum : (fun x ↦ spatialDiv φ x) =
      fun x ↦ partialDeriv 0 (fun y ↦ φ y 0) x + partialDeriv 1 (fun y ↦ φ y 1) x := by
    ext x; rw [spatialDiv_apply, Fin.sum_univ_two]
  rw [hsum, integral_add (hint 0) (hint 1),
    integral_unitSquareBox_partialDeriv_eq_zero hUx hUx_sub (hφi 0) 0 hbdy0,
    integral_unitSquareBox_partialDeriv_eq_zero hUx hUx_sub (hφi 1) 1 hbdy1, add_zero]

private lemma continuousOn_directionalConvection {a b : E2 → E2} {Ux : Set E2} (hUx : IsOpen Ux)
    (ha : ContDiffOn ℝ 1 a Ux) (hb : ContDiffOn ℝ 1 b Ux) :
    ContinuousOn (fun x ↦ directionalConvection a b x) Ux :=
  (hb.fderiv_of_isOpen hUx (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.clm_apply
    ha.continuousOn

private lemma continuousOn_gradient {q : E2 → ℝ} {Ux : Set E2} (hUx : IsOpen Ux)
    (hq : ContDiffOn ℝ 1 q Ux) : ContinuousOn (∇ q) Ux := by
  have heq : ∇ q = fun x ↦ partialDeriv 0 q x • EuclideanSpace.single (0 : Fin 2) 1 +
      partialDeriv 1 q x • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext x i; rw [← spatialGrad_eq_gradient, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, spatialGrad_apply]; fin_cases i <;> simp
  rw [heq]
  exact ((contDiffOn_partialDeriv hUx hq (m := 0) (by norm_num) 0).continuousOn.smul
    continuousOn_const).add
    ((contDiffOn_partialDeriv hUx hq (m := 0) (by norm_num) 1).continuousOn.smul continuousOn_const)

private lemma continuousOn_vorticity {v : E2 → E2} {Ux : Set E2} (hUx : IsOpen Ux)
    (hv : ContDiffOn ℝ 1 v Ux) : ContinuousOn (vorticity v) Ux :=
  (contDiffOn_partialDeriv hUx ((EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.contDiffOn.comp hv
    (mapsTo_univ _ _)) (m := 0) (by norm_num) 0).continuousOn.sub
    (contDiffOn_partialDeriv hUx ((EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.contDiffOn.comp hv
      (mapsTo_univ _ _)) (m := 0) (by norm_num) 1).continuousOn

private lemma continuousOn_perpVec {w : E2 → E2} {Ux : Set E2} (hw : ContinuousOn w Ux) :
    ContinuousOn (fun x ↦ !₂[-w x 1, w x 0]) Ux := by
  have heq : (fun x ↦ !₂[-w x 1, w x 0]) = fun x ↦ (-w x 1) • EuclideanSpace.single (0 : Fin 2) 1 +
      (w x 0) • EuclideanSpace.single (1 : Fin 2) 1 := by ext x i; fin_cases i <;> simp
  rw [heq]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hw).neg.smul
    continuousOn_const).add
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hw).smul continuousOn_const)

private lemma integral_inner_laplacian_eq_neg_dirichlet {η w : E2 → E2} {Ux : Set E2}
    (hUx : IsOpen Ux) (hUx_sub : unitSquareBox ⊆ Ux) (hη : ContDiffOn ℝ 1 η Ux)
    (hw : ContDiffOn ℝ 2 w Ux)
    (hbdy0 : ∀ x ∈ unitSquareBox, (x 0 = 0 ∨ x 0 = 1) →
      η x 0 * partialDeriv 0 (fun y ↦ w y 0) x + η x 1 * partialDeriv 0 (fun y ↦ w y 1) x = 0)
    (hbdy1 : ∀ x ∈ unitSquareBox, (x 1 = 0 ∨ x 1 = 1) →
      η x 0 * partialDeriv 1 (fun y ↦ w y 0) x + η x 1 * partialDeriv 1 (fun y ↦ w y 1) x = 0) :
    ∫ x in unitSquareBox, ⟪η x, Δ w x⟫_ℝ =
      -∫ x in unitSquareBox, ∑ i : Fin 2, ∑ j : Fin 2,
        partialDeriv j (fun y ↦ η y i) x * partialDeriv j (fun y ↦ w y i) x := by
  let φ : E2 → E2 := fun x ↦ ∑ i : Fin 2, (η x i) • spatialGrad (fun y ↦ w y i) x
  have hηi_cd : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun y ↦ η y i) Ux := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hη (mapsTo_univ _ _)
  have hwi_cd : ∀ i : Fin 2, ContDiffOn ℝ 2 (fun y ↦ w y i) Ux := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hw (mapsTo_univ _ _)
  have hφ_cd : ContDiffOn ℝ 1 φ Ux := ContDiffOn.sum fun i _ ↦ by
    have hgrad : ContDiffOn ℝ 1 (spatialGrad (fun y ↦ w y i)) Ux := by
      have heq : spatialGrad (fun y ↦ w y i) = fun x ↦
          partialDeriv 0 (fun y ↦ w y i) x • EuclideanSpace.single (0 : Fin 2) 1 +
            partialDeriv 1 (fun y ↦ w y i) x • EuclideanSpace.single (1 : Fin 2) 1 := by
        ext y k; fin_cases k <;> simp
      rw [heq]
      exact ((contDiffOn_partialDeriv hUx (hwi_cd i) (m := 1) (by norm_num) 0).smul
        contDiffOn_const).add
        ((contDiffOn_partialDeriv hUx (hwi_cd i) (m := 1) (by norm_num) 1).smul contDiffOn_const)
    exact (hηi_cd i).smul hgrad
  have hdiv_zero := integral_unitSquareBox_spatialDiv_eq_zero hUx hUx_sub hφ_cd
    (fun x hx h0 ↦ by simp only [φ, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      spatialGrad_apply]; exact hbdy0 x hx h0)
    (fun x hx h1 ↦ by simp only [φ, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      spatialGrad_apply]; exact hbdy1 x hx h1)
  have hpt : ∀ x ∈ unitSquareBox, spatialDiv φ x =
      (∑ i : Fin 2, ∑ j : Fin 2,
        partialDeriv j (fun y ↦ η y i) x * partialDeriv j (fun y ↦ w y i) x) + ⟪η x, Δ w x⟫_ℝ := by
    intro x hx
    have hxU := hUx_sub hx
    have hηx := (hη.differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds hxU)
    have hwx_cd := hw.contDiffAt (hUx.mem_nhds hxU)
    have hwi_at : ∀ i : Fin 2, ContDiffAt ℝ 2 (fun y ↦ w y i) x := fun i ↦
      (hwi_cd i).contDiffAt (hUx.mem_nhds hxU)
    have hgi_da : ∀ i : Fin 2, DifferentiableAt ℝ (spatialGrad (fun z ↦ w z i)) x := fun i ↦ by
      have heq : spatialGrad (fun z ↦ w z i) =
          ((InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearMap) ∘
            fderiv ℝ (fun z ↦ w z i) := funext fun y ↦ spatialGrad_eq_gradient _ y
      rw [heq]
      exact (((InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearMap.contDiff).contDiffAt.comp x
        ((hwi_at i).fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    have hdiv_sum : spatialDiv φ x = ∑ i : Fin 2,
        spatialDiv (fun y ↦ η y i • spatialGrad (fun z ↦ w z i) y) x := by
      rw [spatialDiv_apply]
      have hφ_comp : ∀ j : Fin 2, partialDeriv j (fun y ↦ φ y j) x =
          ∑ i : Fin 2, partialDeriv j (fun y ↦ (η y i • spatialGrad (fun z ↦ w z i) y) j) x :=
        fun j ↦ by
          rw [show (fun y ↦ φ y j) = fun y ↦ ∑ i : Fin 2,
            (η y i • spatialGrad (fun z ↦ w z i) y) j by ext y; simp [φ, Fin.sum_univ_two]]
          refine partialDeriv_sum j Finset.univ fun i _ ↦
            (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x
              (((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hηx).smul (hgi_da i))
      simp_rw [hφ_comp]; rw [Finset.sum_comm]; rfl
    rw [hdiv_sum]
    have hterm : ∀ i : Fin 2, spatialDiv (fun y ↦ η y i • spatialGrad (fun z ↦ w z i) y) x =
        (∑ j : Fin 2, partialDeriv j (fun y ↦ η y i) x * partialDeriv j (fun y ↦ w y i) x) +
          η x i * Δ w x i := fun i ↦ by
      have hηi : DifferentiableAt ℝ (fun y ↦ η y i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hηx
      rw [spatialDiv_smul hηi (hgi_da i), spatialDiv_spatialGrad (hwi_at i),
        laplacian_vec_apply hwx_cd i, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, spatialGrad_apply, Fin.sum_univ_two]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1; rw [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hint1 : IntegrableOn (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ η y i) x * partialDeriv j (fun y ↦ w y i) x) unitSquareBox volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (((contDiffOn_partialDeriv hUx (hηi_cd i) (m := 0) (by norm_num) j).continuousOn.mul
        (contDiffOn_partialDeriv hUx (hwi_cd i) (m := 1) (by norm_num) j).continuousOn).mono
        hUx_sub).integrableOn_compact isCompact_unitSquareBox
  have hint2 : IntegrableOn (fun x ↦ ⟪η x, Δ w x⟫_ℝ) unitSquareBox volume :=
    ((hη.continuousOn.inner (hw.continuousOn_laplacian hUx)).mono hUx_sub).integrableOn_compact
      isCompact_unitSquareBox
  linarith [hdiv_zero, (setIntegral_congr_fun isClosed_unitSquareBox.measurableSet hpt).trans
    (integral_add hint1 hint2)]

private lemma integral_inner_directionalConvection_add_eq_zero {a b c : E2 → E2} {Ux : Set E2}
    (hUx : IsOpen Ux) (hUx_sub : unitSquareBox ⊆ Ux) (ha : ContDiffOn ℝ 1 a Ux)
    (hb : ContDiffOn ℝ 1 b Ux) (hc : ContDiffOn ℝ 1 c Ux)
    (hdiv : ∀ x ∈ unitSquareBox, spatialDiv a x = 0)
    (ha0 : ∀ x ∈ unitSquareBox, (x 0 = 0 ∨ x 0 = 1) → a x 0 = 0)
    (ha1 : ∀ x ∈ unitSquareBox, (x 1 = 0 ∨ x 1 = 1) → a x 1 = 0) :
    (∫ x in unitSquareBox, ⟪directionalConvection a b x, c x⟫_ℝ) +
      (∫ x in unitSquareBox, ⟪b x, directionalConvection a c x⟫_ℝ) = 0 := by
  let φ : E2 → E2 := fun x ↦ ⟪b x, c x⟫_ℝ • a x
  have hφ_cd : ContDiffOn ℝ 1 φ Ux := (hb.inner ℝ hc).smul ha
  have hdiv_zero := integral_unitSquareBox_spatialDiv_eq_zero hUx hUx_sub hφ_cd
    (fun x hx h0 ↦ by simp [φ, ha0 x hx h0]) (fun x hx h1 ↦ by simp [φ, ha1 x hx h1])
  have hpt : ∀ x ∈ unitSquareBox, spatialDiv φ x =
      ⟪directionalConvection a b x, c x⟫_ℝ + ⟪b x, directionalConvection a c x⟫_ℝ := fun x hx ↦ by
    have hxU := hUx_sub hx
    have hax := (ha.differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds hxU)
    have hbx := (hb.differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds hxU)
    have hcx := (hc.differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds hxU)
    rw [spatialDiv_smul (hbx.inner ℝ hcx) hax, hdiv x hx, mul_zero, add_zero,
      spatialGrad_eq_gradient, inner_gradient_left,
      (hbx.hasFDerivAt.inner ℝ hcx.hasFDerivAt).fderiv]
    simp [TauCeti.PDE.directionalConvection_apply, real_inner_comm, add_comm]
  have hint1 : IntegrableOn (fun x ↦ ⟪directionalConvection a b x, c x⟫_ℝ) unitSquareBox volume :=
    (((continuousOn_directionalConvection hUx ha hb).inner hc.continuousOn).mono
      hUx_sub).integrableOn_compact isCompact_unitSquareBox
  have hint2 : IntegrableOn (fun x ↦ ⟪b x, directionalConvection a c x⟫_ℝ) unitSquareBox volume :=
    ((hb.continuousOn.inner (continuousOn_directionalConvection hUx ha hc)).mono
      hUx_sub).integrableOn_compact isCompact_unitSquareBox
  linarith [hdiv_zero, (setIntegral_congr_fun isClosed_unitSquareBox.measurableSet hpt).trans
    (integral_add hint1 hint2)]

private lemma integral_inner_gradient_eq_zero {η : E2 → E2} {q : E2 → ℝ} {Ux : Set E2}
    (hUx : IsOpen Ux) (hUx_sub : unitSquareBox ⊆ Ux) (hη : ContDiffOn ℝ 1 η Ux)
    (hq : ContDiffOn ℝ 1 q Ux) (hdiv : ∀ x ∈ unitSquareBox, spatialDiv η x = 0)
    (hη0 : ∀ x ∈ unitSquareBox, (x 0 = 0 ∨ x 0 = 1) → η x 0 = 0)
    (hη1 : ∀ x ∈ unitSquareBox, (x 1 = 0 ∨ x 1 = 1) → η x 1 = 0) :
    ∫ x in unitSquareBox, ⟪η x, ∇ q x⟫_ℝ = 0 := by
  let φ : E2 → E2 := fun x ↦ q x • η x
  have hφ_cd : ContDiffOn ℝ 1 φ Ux := hq.smul hη
  have hdiv_zero := integral_unitSquareBox_spatialDiv_eq_zero hUx hUx_sub hφ_cd
    (fun x hx h0 ↦ by simp [φ, hη0 x hx h0]) (fun x hx h1 ↦ by simp [φ, hη1 x hx h1])
  refine (setIntegral_congr_fun isClosed_unitSquareBox.measurableSet fun x hx ↦ ?_).symm.trans
    hdiv_zero
  have hxU := hUx_sub hx
  rw [spatialDiv_smul ((hq.differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds hxU))
      ((hη.differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds hxU)),
    hdiv x hx, mul_zero, add_zero, spatialGrad_eq_gradient, inner_gradient_left,
    real_inner_comm, inner_gradient_left]

private lemma inner_skew_vorticity_identity {a b : E2} {c : E2 → E2} {x : E2}
    (hc : DifferentiableAt ℝ c x) :
    ⟪a, directionalConvection (fun _ ↦ b) c x⟫_ℝ - ⟪b, directionalConvection (fun _ ↦ a) c x⟫_ℝ =
      ⟪a, vorticity c x • !₂[-b 1, b 0]⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, vorticity_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    directionalConvection_apply_coord hc,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma sq_integral_inner_le_unitSquareBox {f g : E2 → E2} (hf : ContinuousOn f unitSquareBox)
    (hg : ContinuousOn g unitSquareBox) :
    (∫ x in unitSquareBox, ⟪f x, g x⟫_ℝ) ^ 2 ≤
      (∫ x in unitSquareBox, ‖f x‖ ^ 2) * (∫ x in unitSquareBox, ‖g x‖ ^ 2) := by
  set A := ∫ x in unitSquareBox, ‖f x‖ ^ 2; set B := ∫ x in unitSquareBox, ⟪f x, g x⟫_ℝ
  set C := ∫ x in unitSquareBox, ‖g x‖ ^ 2
  have hint_f : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) unitSquareBox volume :=
    (hf.norm.fun_pow 2).integrableOn_compact isCompact_unitSquareBox
  have hint_fg : IntegrableOn (fun x ↦ ⟪f x, g x⟫_ℝ) unitSquareBox volume :=
    (ContinuousOn.inner (𝕜 := ℝ) hf hg).integrableOn_compact isCompact_unitSquareBox
  have hint_g : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) unitSquareBox volume :=
    (hg.norm.fun_pow 2).integrableOn_compact isCompact_unitSquareBox
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A + 2 * s * B + C := fun s ↦ by
    have hnn : 0 ≤ ∫ x in unitSquareBox, ‖s • f x + g x‖ ^ 2 :=
      setIntegral_nonneg isClosed_unitSquareBox.measurableSet fun _ _ ↦ sq_nonneg _
    simp_rw [fun x ↦ show ‖s • f x + g x‖ ^ 2 = s ^ 2 * ‖f x‖ ^ 2 + 2 * s * ⟪f x, g x⟫_ℝ +
        ‖g x‖ ^ 2 by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
      ring] at hnn
    rw [integral_add (box_add (hint_f.const_mul (s ^ 2)) (hint_fg.const_mul (2 * s))) hint_g,
      integral_add (hint_f.const_mul (s ^ 2)) (hint_fg.const_mul (2 * s)),
      integral_const_mul, integral_const_mul] at hnn; linarith
  have hA_nn : 0 ≤ A :=
    setIntegral_nonneg isClosed_unitSquareBox.measurableSet fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, zero_mul]; by_contra hB
    have hB_ne : B ≠ 0 := fun h ↦ by simp [h] at hB
    have hlin := hquad (-(C + 1) / (2 * B)); rw [← hA0, mul_zero, zero_add] at hlin
    have : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by field_simp [hB_ne]; ring
    linarith
  · have hq := hquad (-B / A)
    rw [show (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A by
      field_simp [hA_pos.ne']; ring, div_nonneg_iff] at hq
    rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma norm_directionalConvection_sq_le {u w : E2 → E2} {x : E2}
    (hw : DifferentiableAt ℝ w x) :
    ‖directionalConvection u w x‖ ^ 2 ≤ ‖u x‖ ^ 2 * ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ w y i) x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, ← real_inner_self_eq_norm_sq (u x),
    PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    directionalConvection_apply_coord hw]
  have hsq : ∀ i : Fin 2, (u x 0 * partialDeriv 0 (fun y ↦ w y i) x +
      u x 1 * partialDeriv 1 (fun y ↦ w y i) x) ^ 2 ≤
      (u x 0 * u x 0 + u x 1 * u x 1) *
        (partialDeriv 0 (fun y ↦ w y i) x ^ 2 + partialDeriv 1 (fun y ↦ w y i) x ^ 2) := fun i ↦ by
    nlinarith [sq_nonneg (u x 0 * partialDeriv 1 (fun y ↦ w y i) x -
      u x 1 * partialDeriv 0 (fun y ↦ w y i) x)]
  linarith [hsq 0, hsq 1]

private lemma two_mul_abs_inner_directionalConvection_le {w f : E2 → E2} {x : E2}
    (hw : DifferentiableAt ℝ w x) {α : ℝ} (hα : 0 < α) :
    2 * |⟪directionalConvection w w x, f x⟫_ℝ| ≤
      α * (∑ i : Fin 2, ∑ j : Fin 2, partialDeriv j (fun y ↦ w y i) x ^ 2) +
        α⁻¹ * (‖f x‖ ^ 2 * ‖w x‖ ^ 2) := by
  have hnorm : ∀ v : E2, ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hinner : ⟪directionalConvection w w x, f x⟫_ℝ =
      ∑ i : Fin 2, ∑ j : Fin 2, (f x i * w x j) * partialDeriv j (fun y ↦ w y i) x := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, directionalConvection_apply_coord hw,
      Fin.sum_univ_two]; ring
  have hamgm : ∀ a b : ℝ, 2 * |a * b| ≤ α * b ^ 2 + α⁻¹ * a ^ 2 := fun a b ↦ by
    have h1 : α * (α * b ^ 2 + α⁻¹ * a ^ 2 - 2 * (a * b)) = (α * b - a) ^ 2 := by
      field_simp [hα.ne']; ring
    have h2 : α * (α * b ^ 2 + α⁻¹ * a ^ 2 + 2 * (a * b)) = (α * b + a) ^ 2 := by
      field_simp [hα.ne']; ring
    rcases abs_choice (a * b) with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg (α * b - a), sq_nonneg (α * b + a)]
  have hsum_abs : |⟪directionalConvection w w x, f x⟫_ℝ| ≤ ∑ i : Fin 2, ∑ j : Fin 2,
      |(f x i * w x j) * partialDeriv j (fun y ↦ w y i) x| :=
    hinner ▸ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
  calc 2 * |⟪directionalConvection w w x, f x⟫_ℝ|
      ≤ ∑ i : Fin 2, ∑ j : Fin 2, 2 * |(f x i * w x j) * partialDeriv j (fun y ↦ w y i) x| := by
        simp_rw [← Finset.mul_sum]; linarith
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2,
          (α * partialDeriv j (fun y ↦ w y i) x ^ 2 + α⁻¹ * (f x i * w x j) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          hamgm (f x i * w x j) (partialDeriv j (fun y ↦ w y i) x)
    _ = α * (∑ i : Fin 2, ∑ j : Fin 2, partialDeriv j (fun y ↦ w y i) x ^ 2) +
          α⁻¹ * (‖f x‖ ^ 2 * ‖w x‖ ^ 2) := by
        rw [hnorm (f x), hnorm (w x)]; simp only [Fin.sum_univ_two]; ring

private lemma integrableOn_inner_unitSquareBox {f g : E2 → E2} {Ux : Set E2}
    (hUx_sub : unitSquareBox ⊆ Ux) (hf : ContinuousOn f Ux) (hg : ContinuousOn g Ux) :
    IntegrableOn (fun x ↦ ⟪f x, g x⟫_ℝ) unitSquareBox volume :=
  ((ContinuousOn.inner (𝕜 := ℝ) hf hg).mono hUx_sub).integrableOn_compact isCompact_unitSquareBox

private lemma integrableOn_norm_sq_unitSquareBox {f : E2 → E2} {Ux : Set E2}
    (hUx_sub : unitSquareBox ⊆ Ux) (hf : ContinuousOn f Ux) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) unitSquareBox volume :=
  ((hf.norm.fun_pow 2).mono hUx_sub).integrableOn_compact isCompact_unitSquareBox

private lemma laplacian_sub_eq {f g : E2 → E2} {Ω : Set E2} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) (hg : ContDiffOn ℝ 2 g Ω) {x : E2} (hx : x ∈ Ω) :
    Δ (fun y ↦ f y - g y) x = Δ f x - Δ g x := by
  have hf2 := hf.contDiffAt (hΩ.mem_nhds hx); have hg2 := hg.contDiffAt (hΩ.mem_nhds hx)
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hf2.sub hg2),
    laplacian_eq_sum_partialDeriv_of_contDiffAt hf2,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hg2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hev_j : partialDeriv j (fun y ↦ f y - g y) =ᶠ[𝓝 x]
      fun y ↦ partialDeriv j f y - partialDeriv j g y := by
    filter_upwards [(hf2.sub hg2).eventually (by simp), hf2.eventually (by simp),
      hg2.eventually (by simp)] with y _ hfy hgy
    exact partialDeriv_sub j (hfy.differentiableAt (by norm_num))
      (hgy.differentiableAt (by norm_num))
  rw [partialDeriv_congr_nhds j hev_j]
  exact partialDeriv_sub j (((contDiffOn_partialDeriv hΩ hf (m := 1) (by norm_num)
    j).differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx))
    (((contDiffOn_partialDeriv hΩ hg (m := 1) (by norm_num) j).differentiableOn
      one_ne_zero).differentiableAt (hΩ.mem_nhds hx))

private lemma gradient_sub_eq {p q : E2 → ℝ} {Ω : Set E2} (hΩ : IsOpen Ω)
    (hp : DifferentiableOn ℝ p Ω) (hq : DifferentiableOn ℝ q Ω) {x : E2} (hx : x ∈ Ω) :
    ∇ (fun y ↦ p y - q y) x = ∇ p x - ∇ q x := by
  ext i
  rw [PiLp.sub_apply, ← spatialGrad_eq_gradient, ← spatialGrad_eq_gradient,
    ← spatialGrad_eq_gradient, spatialGrad_apply, spatialGrad_apply, spatialGrad_apply]
  exact partialDeriv_sub i (hp.differentiableAt (hΩ.mem_nhds hx))
    (hq.differentiableAt (hΩ.mem_nhds hx))

private lemma pointwise_kp_bound {ν E Q : ℝ} (hν : 0 < ν) {u v w v_t z : E2 → E2}
    (hz_eq : ∀ x, z x = directionalConvection u w x +
      (1 / 2 : ℝ) • (vorticity v x • !₂[-w x 1, w x 0]))
    {x : E2} (hwx : DifferentiableAt ℝ w x)
    (hE : ‖u x‖ ^ 2 ≤ E ^ 2) (hQ : ‖v x‖ ^ 2 + vorticity v x ^ 2 + ‖v_t x‖ ^ 2 ≤ Q ^ 2) :
    let a := kpA E ν; let b := kpB Q a ν
    ‖z x‖ ^ 2 + 2 * |⟪directionalConvection w w x, v_t x⟫_ℝ| +
        2 * a * |⟪directionalConvection w w x, v x⟫_ℝ| ≤
      2 * a * ν * (∑ i : Fin 2, ∑ j : Fin 2, partialDeriv j (fun y ↦ w y i) x ^ 2) +
        b * ‖w x‖ ^ 2 := by
  intro a b
  have ha_pos : 0 < a := kpA_pos E hν
  have hz_le : ‖z x‖ ^ 2 ≤
      2 * ‖directionalConvection u w x‖ ^ 2 + (1 / 2 : ℝ) * (vorticity v x ^ 2 * ‖w x‖ ^ 2) := by
    let A := directionalConvection u w x; let B := vorticity v x • !₂[-w x 1, w x 0]
    have hB_sq : ‖B‖ ^ 2 = vorticity v x ^ 2 * ‖w x‖ ^ 2 := by
      have hperp : ‖!₂[-w x 1, w x 0]‖ ^ 2 = ‖w x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
          PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hperp]
    have hsq_minus : 0 ≤ ‖A - (1 / 2 : ℝ) • B‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), real_inner_smul_right]
      at hsq_minus
    have h_z_sq : ‖z x‖ ^ 2 = ‖A‖ ^ 2 + ⟪A, B⟫_ℝ + (1 / 4 : ℝ) * ‖B‖ ^ 2 := by
      rw [hz_eq x]; change ‖A + (1 / 2 : ℝ) • B‖ ^ 2 = _
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), real_inner_smul_right]
      ring
    nlinarith [hB_sq, h_z_sq, hsq_minus]
  have hconv_u_le := (norm_directionalConvection_sq_le (u := u) hwx).trans
    (mul_le_mul_of_nonneg_right hE
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hvt_le := two_mul_abs_inner_directionalConvection_le (f :=
    v_t) hwx (by norm_num : (0 : ℝ) < 2)
  have hv_le := mul_le_mul_of_nonneg_left
    (two_mul_abs_inner_directionalConvection_le (f := v) hwx hν) ha_pos.le
  have hD_coef : 2 * E ^ 2 + 2 + a * ν = 2 * a * ν := by
    dsimp only [a]; rw [kpA_def]; field_simp [hν.ne']; ring
  have hF_coef : (1 / 2 : ℝ) * (vorticity v x ^ 2 + ‖v_t x‖ ^ 2) + a * ν⁻¹ * ‖v x‖ ^ 2 ≤ b := by
    dsimp only [b]; rw [kpB_def, ← div_eq_mul_inv]
    have hQ_v : ‖v x‖ ^ 2 ≤ Q ^ 2 := by linarith [sq_nonneg (vorticity v x), sq_nonneg ‖v_t x‖]
    have h1 : (1 / 2 : ℝ) * (vorticity v x ^ 2 + ‖v_t x‖ ^ 2) ≤ Q ^ 2 := by
      nlinarith [sq_nonneg ‖v x‖, sq_nonneg (vorticity v x), sq_nonneg ‖v_t x‖]
    have h2 : (a / ν) * ‖v x‖ ^ 2 ≤ (a / ν) * Q ^ 2 :=
      mul_le_mul_of_nonneg_left hQ_v (div_nonneg ha_pos.le hν.le)
    linarith
  have hsum1 : ‖z x‖ ^ 2 + 2 * |⟪directionalConvection w w x, v_t x⟫_ℝ| +
      2 * a * |⟪directionalConvection w w x, v x⟫_ℝ| ≤
      (2 * E ^ 2 + 2 + a * ν) * (∑ i : Fin 2, ∑ j : Fin 2, partialDeriv j (fun y ↦ w y i) x ^ 2) +
        ((1 / 2 : ℝ) * (vorticity v x ^ 2 + ‖v_t x‖ ^ 2) + a * ν⁻¹ * ‖v x‖ ^ 2) * ‖w x‖ ^ 2 := by
    linarith [hz_le, hconv_u_le, hvt_le, hv_le]
  rw [hD_coef] at hsum1; linarith [hsum1, mul_le_mul_of_nonneg_right hF_coef (sq_nonneg ‖w x‖)]

/-- Unified boundary-condition predicate for Knops–Payne backward stability on the unit square:
normal velocity components of $u$ and $v$ vanish on the four faces, and either $u = v$ on
$\partial [0, 1]^2$ (matching Dirichlet / no-slip) or the normal derivative of the tangential
component of $u - v$ vanishes on each face (free-slip). -/
@[expose] def SatisfiesKnopsPayneBdy (Ut : Set ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ t ∈ Ut, ∀ x ∈ unitSquareBox, (x 0 = 0 ∨ x 0 = 1) → u t x 0 = 0 ∧ v t x 0 = 0) ∧
  (∀ t ∈ Ut, ∀ x ∈ unitSquareBox, (x 1 = 0 ∨ x 1 = 1) → u t x 1 = 0 ∧ v t x 1 = 0) ∧
  ((∀ t ∈ Ut, ∀ x ∈ frontier unitSquareBox, u t x = v t x) ∨
    ((∀ t ∈ Ut, ∀ x ∈ unitSquareBox, (x 0 = 0 ∨ x 0 = 1) →
        partialDeriv 0 (fun y ↦ u t y 1 - v t y 1) x = 0) ∧
     (∀ t ∈ Ut, ∀ x ∈ unitSquareBox, (x 1 = 0 ∨ x 1 = 1) →
        partialDeriv 1 (fun y ↦ u t y 0 - v t y 0) x = 0)))

/-- Characterization of `SatisfiesKnopsPayneBdy`. -/
@[grind =]
theorem satisfiesKnopsPayneBdy_iff {Ut : Set ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    SatisfiesKnopsPayneBdy Ut u v ↔
      (∀ t ∈ Ut, ∀ x ∈ unitSquareBox, (x 0 = 0 ∨ x 0 = 1) → u t x 0 = 0 ∧ v t x 0 = 0) ∧
      (∀ t ∈ Ut, ∀ x ∈ unitSquareBox, (x 1 = 0 ∨ x 1 = 1) → u t x 1 = 0 ∧ v t x 1 = 0) ∧
      ((∀ t ∈ Ut, ∀ x ∈ frontier unitSquareBox, u t x = v t x) ∨
        ((∀ t ∈ Ut, ∀ x ∈ unitSquareBox, (x 0 = 0 ∨ x 0 = 1) →
            partialDeriv 0 (fun y ↦ u t y 1 - v t y 1) x = 0) ∧
         (∀ t ∈ Ut, ∀ x ∈ unitSquareBox, (x 1 = 0 ∨ x 1 = 1) →
            partialDeriv 1 (fun y ↦ u t y 0 - v t y 0) x = 0))) := Iff.rfl

private lemma kp_div_zero_on_box {ν : ℝ} {u : ℝ → E2 → E2} {p : ℝ → E2 → ℝ} {Ut : Set ℝ}
    {Ux : Set E2} (hUx : IsOpen Ux) (hUx_sub : unitSquareBox ⊆ Ux)
    (hu_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry u) (Function.uncurry p))
    (hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Ut ×ˢ Ux)) {t : ℝ} (ht : t ∈ Ut) :
    ∀ x ∈ unitSquareBox, spatialDiv (u t) x = 0 :=
  eq_zero_on_unitSquareBox_of_eq_zero_on_unitSquareDomain
    ((continuousOn_spatialDiv hUx ((contDiffOn_slice_x hu_cd ht).of_le (by norm_num))).mono hUx_sub)
    fun x hx ↦ by
      change spatialDiv (fun y ↦ Function.uncurry u (t, y)) x = 0
      rw [spatialDiv_eq_pointwiseDiv (((hu_ns t ht).2.1.differentiableOn).differentiableAt
        (unitSquareDomain.isOpen.mem_nhds hx))]
      exact (hu_ns t ht).2.1.pointwiseDiv_eq_zero hx

private lemma kp_pde_diff_on_box {ν : ℝ} {u v : ℝ → E2 → E2} {p₁ p₂ : ℝ → E2 → ℝ} {Ut : Set ℝ}
    {Ux : Set E2} (hUt : IsOpen Ut) (hUx : IsOpen Ux) (hUx_sub : unitSquareBox ⊆ Ux)
    (hu_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry u) (Function.uncurry p₁))
    (hv_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry v) (Function.uncurry p₂))
    (hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Ut ×ˢ Ux))
    (hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (Ut ×ˢ Ux))
    (hp₁_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₁ t) Ux) (hp₂_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₂ t) Ux)
    {t : ℝ} (ht : t ∈ Ut) :
    ∀ x ∈ unitSquareBox,
      deriv (fun s ↦ u s x - v s x) t =
        ν • Δ (fun y ↦ u t y - v t y) x -
          directionalConvection (u t) (fun y ↦ u t y - v t y) x -
          directionalConvection (fun y ↦ u t y - v t y) (v t) x -
          ∇ (fun y ↦ p₁ t y - p₂ t y) x := by
  have hw_cd : ContDiffOn ℝ 2 (Function.uncurry fun s y ↦ u s y - v s y) (Ut ×ˢ Ux) :=
    hu_cd.sub hv_cd
  have h1 : ContinuousOn (fun x ↦ deriv (fun s ↦ u s x - v s x) t) Ux :=
    (contDiffOn_deriv_slice_x hUt hUx hw_cd ht).continuousOn
  have h2 : ContinuousOn (fun x ↦ ν • Δ (fun y ↦ u t y - v t y) x) Ux :=
    (continuousOn_const (c :=
      ν)).fun_smul ((contDiffOn_slice_x hw_cd ht).continuousOn_laplacian hUx)
  have h3 := continuousOn_directionalConvection hUx
    ((contDiffOn_slice_x hu_cd ht).of_le (by norm_num))
    ((contDiffOn_slice_x hw_cd ht).of_le (by norm_num))
  have h4 := continuousOn_directionalConvection hUx
    ((contDiffOn_slice_x hw_cd ht).of_le (by norm_num))
    ((contDiffOn_slice_x hv_cd ht).of_le (by norm_num))
  have h5 := continuousOn_gradient hUx ((hp₁_cd t ht).sub (hp₂_cd t ht))
  have hcont : ContinuousOn (fun x ↦ deriv (fun s ↦ u s x - v s x) t -
      (ν • Δ (fun y ↦ u t y - v t y) x - directionalConvection (u t) (fun y ↦ u t y - v t y) x -
        directionalConvection (fun y ↦ u t y - v t y) (v t) x -
        ∇ (fun y ↦ p₁ t y - p₂ t y) x)) unitSquareBox :=
    (h1.sub (((h2.sub h3).sub h4).sub h5)).mono hUx_sub
  refine fun x hx ↦ sub_eq_zero.mp
    (eq_zero_on_unitSquareBox_of_eq_zero_on_unitSquareDomain hcont (fun x hx ↦ ?_) x hx)
  have hux := (hu_ns t ht).2.2.2 x hx
  have hvx := (hv_ns t ht).2.2.2 x hx
  have hu_da := ((hu_ns t ht).1.differentiableOn (by norm_num)).differentiableAt
    (unitSquareDomain.isOpen.mem_nhds hx)
  have hv_da := ((hv_ns t ht).1.differentiableOn (by norm_num)).differentiableAt
    (unitSquareDomain.isOpen.mem_nhds hx)
  have hconv : directionalConvection (u t) (u t) x - directionalConvection (v t) (v t) x =
      directionalConvection (u t) (fun y ↦ u t y - v t y) x +
        directionalConvection (fun y ↦ u t y - v t y) (v t) x := by
    ext i
    rw [PiLp.sub_apply, PiLp.add_apply,
      directionalConvection_apply_coord (a := u t) (b := u t) hu_da i,
      directionalConvection_apply_coord (a := v t) (b := v t) hv_da i,
      directionalConvection_apply_coord (a := u t) (b := fun y ↦ u t y - v t y) (hu_da.sub hv_da) i,
      directionalConvection_apply_coord (a := fun y ↦ u t y - v t y) (b := v t) hv_da i]
    have hpd : ∀ j : Fin 2, partialDeriv j (fun y ↦ u t y i - v t y i) x =
        partialDeriv j (fun y ↦ u t y i) x - partialDeriv j (fun y ↦ v t y i) x := fun j ↦
      partialDeriv_sub j ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu_da)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv_da)
    simp only [Fin.sum_univ_two, PiLp.sub_apply, hpd 0, hpd 1]; ring
  have hsolve : ∀ (a b c d : E2), a + b - c + d = 0 → a = c - b - d := fun a b c d h ↦ by
    have h' : a + (b - c + d) = 0 := by simpa [add_sub_assoc, add_assoc] using h
    rw [eq_neg_of_add_eq_zero_left h']; abel
  have heq1 : deriv (fun s ↦ u s x) t =
      ν • Δ (u t) x - directionalConvection (u t) (u t) x - ∇ (p₁ t) x :=
    hsolve _ _ _ _ (by simpa only [Pi.zero_apply, Function.uncurry_apply_pair] using hux.2)
  have heq2 : deriv (fun s ↦ v s x) t =
      ν • Δ (v t) x - directionalConvection (v t) (v t) x - ∇ (p₂ t) x :=
    hsolve _ _ _ _ (by simpa only [Pi.zero_apply, Function.uncurry_apply_pair] using hvx.2)
  have hΔ : Δ (fun y ↦ u t y - v t y) x = Δ (u t) x - Δ (v t) x :=
    laplacian_sub_eq unitSquareDomain.isOpen (hu_ns t ht).1 (hv_ns t ht).1 hx
  have hgr : ∇ (fun y ↦ p₁ t y - p₂ t y) x = ∇ (p₁ t) x - ∇ (p₂ t) x :=
    gradient_sub_eq unitSquareDomain.isOpen (hu_ns t ht).2.2.1 (hv_ns t ht).2.2.1 hx
  rw [show deriv (fun s ↦ u s x - v s x) t = deriv (fun s ↦ u s x) t - deriv (fun s ↦ v s x) t
      from deriv_sub hux.1 hvx.1, hΔ, hgr, smul_sub, heq1, heq2,
    show (ν • Δ (u t) x - directionalConvection (u t) (u t) x - ∇ (p₁ t) x) -
      (ν • Δ (v t) x - directionalConvection (v t) (v t) x - ∇ (p₂ t) x) =
      (ν • Δ (u t) x - ν • Δ (v t) x) - (directionalConvection (u t) (u t) x -
        directionalConvection (v t) (v t) x) - (∇ (p₁ t) x - ∇ (p₂ t) x) by abel, hconv]
  abel

private lemma kp_div_sub_on_box {u v : E2 → E2} {Ux : Set E2} (hUx : IsOpen Ux)
    (hUx_sub : unitSquareBox ⊆ Ux) (hu : ContDiffOn ℝ 1 u Ux) (hv : ContDiffOn ℝ 1 v Ux)
    (hdu : ∀ x ∈ unitSquareBox, spatialDiv u x = 0)
    (hdv : ∀ x ∈ unitSquareBox, spatialDiv v x = 0) :
    ∀ x ∈ unitSquareBox, spatialDiv (fun y ↦ u y - v y) x = 0 := fun x hx ↦ by
  have hux := (hu.differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds (hUx_sub hx))
  have hvx := (hv.differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds (hUx_sub hx))
  rw [show (fun y ↦ u y - v y) = u - v from rfl, spatialDiv_eq_trace_fderiv (hux.sub hvx),
    fderiv_sub hux hvx, ContinuousLinearMap.toLinearMap_sub, map_sub,
    ← spatialDiv_eq_trace_fderiv hux, ← spatialDiv_eq_trace_fderiv hvx, hdu x hx, hdv x hx,
    sub_self]

private lemma kp_lap_bdy_of_bdy {Ut : Set ℝ} {u v η : ℝ → E2 → E2}
    (hbdy : SatisfiesKnopsPayneBdy Ut u v)
    (hη0 : ∀ t ∈ Ut, ∀ x ∈ unitSquareBox, (x 0 = 0 ∨ x 0 = 1) → η t x 0 = 0)
    (hη1 : ∀ t ∈ Ut, ∀ x ∈ unitSquareBox, (x 1 = 0 ∨ x 1 = 1) → η t x 1 = 0)
    (hηf : (∀ t ∈ Ut, ∀ x ∈ frontier unitSquareBox, u t x = v t x) →
      ∀ t ∈ Ut, ∀ x ∈ frontier unitSquareBox, η t x = 0) {t : ℝ} (ht : t ∈ Ut) :
    (∀ x ∈ unitSquareBox, (x 0 = 0 ∨ x 0 = 1) →
      η t x 0 * partialDeriv 0 (fun y ↦ u t y 0 - v t y 0) x +
        η t x 1 * partialDeriv 0 (fun y ↦ u t y 1 - v t y 1) x = 0) ∧
    (∀ x ∈ unitSquareBox, (x 1 = 0 ∨ x 1 = 1) →
      η t x 0 * partialDeriv 1 (fun y ↦ u t y 0 - v t y 0) x +
        η t x 1 * partialDeriv 1 (fun y ↦ u t y 1 - v t y 1) x = 0) := by
  refine ⟨fun x hx h0 ↦ ?_, fun x hx h1 ↦ ?_⟩
  · rw [hη0 t ht x hx h0, zero_mul, zero_add]
    rcases hbdy.2.2 with hdir | hfree
    · rw [hηf hdir t ht x (mem_frontier_unitSquareBox_of_coord hx h0)]; simp
    · rw [hfree.1 t ht x hx h0, mul_zero]
  · rw [hη1 t ht x hx h1, zero_mul, add_zero]
    rcases hbdy.2.2 with hdir | hfree
    · rw [hηf hdir t ht x (mem_frontier_unitSquareBox_of_coord hx h1)]; simp
    · rw [hfree.2 t ht x hx h1, mul_zero]

private lemma kp_hasDerivAt_energy {u v : ℝ → E2 → E2} {Ut : Set ℝ} {Ux : Set E2}
    (hUt : IsOpen Ut) (hUx : IsOpen Ux) (hUx_sub : unitSquareBox ⊆ Ux)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry fun s y ↦ u s y - v s y) (Ut ×ˢ Ux))
    {t : ℝ} (ht : t ∈ Ut) :
    HasDerivAt (nsDiffEnergy u v)
      (2 * ∫ x in unitSquareBox, ⟪u t x - v t x, deriv (fun s ↦ u s x - v s x) t⟫_ℝ) t := by
  have hnorm_cd : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ ‖u s x - v s x‖ ^ 2) (Ut ×ˢ Ux) :=
    (hw_cd.norm_sq ℝ).of_le (by norm_num)
  rw [show nsDiffEnergy u v = fun s ↦ ∫ x in unitSquareBox, ‖u s x - v s x‖ ^ 2 from
    funext (nsDiffEnergy_eq_integral_unitSquareBox u v)]
  refine (hasDerivAt_integral_unitSquareBox hUt hUx hUx_sub hnorm_cd ht).congr_deriv ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun isClosed_unitSquareBox.measurableSet fun x hx ↦ ?_
  have hda := (deriv_uncurry_eq_fderiv hUt hUx (hw_cd.of_le (by norm_num)) ht
    (hUx_sub hx)).differentiableAt
  have hdin := hda.hasDerivAt.inner ℝ hda.hasDerivAt
  simp_rw [real_inner_self_eq_norm_sq] at hdin
  rw [hdin.deriv, real_inner_comm]; ring

private lemma kp_deriv_energy_alt {ν : ℝ} {u v : ℝ → E2 → E2} {p₁ p₂ : ℝ → E2 → ℝ} {Ut : Set ℝ}
    {Ux : Set E2} (hUt : IsOpen Ut) (hUx : IsOpen Ux) (hUx_sub : unitSquareBox ⊆ Ux)
    (hu_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry u) (Function.uncurry p₁))
    (hv_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry v) (Function.uncurry p₂))
    (hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Ut ×ˢ Ux))
    (hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (Ut ×ˢ Ux))
    (hp₁_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₁ t) Ux) (hp₂_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₂ t) Ux)
    (hbdy : SatisfiesKnopsPayneBdy Ut u v) {t : ℝ} (ht : t ∈ Ut) :
    deriv (nsDiffEnergy u v) t =
      -2 * ν * (∫ x in unitSquareBox, ∑ i : Fin 2, ∑ j : Fin 2,
          partialDeriv j (fun y ↦ u t y i - v t y i) x ^ 2) +
        2 * ∫ x in unitSquareBox,
          ⟪directionalConvection (fun y ↦ u t y - v t y) (fun y ↦ u t y - v t y) x, v t x⟫_ℝ := by
  let w : ℝ → E2 → E2 := fun s y ↦ u s y - v s y
  have hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) (Ut ×ˢ Ux) := hu_cd.sub hv_cd
  rw [(kp_hasDerivAt_energy hUt hUx hUx_sub hw_cd ht).deriv]
  have hu1 := (contDiffOn_slice_x hu_cd ht).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hv1 := (contDiffOn_slice_x hv_cd ht).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hw1 := (contDiffOn_slice_x hw_cd ht).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hw2 := contDiffOn_slice_x hw_cd ht
  have hq1 : ContDiffOn ℝ 1 (fun y ↦ p₁ t y - p₂ t y) Ux := (hp₁_cd t ht).sub (hp₂_cd t ht)
  have hdiv_u := kp_div_zero_on_box hUx hUx_sub hu_ns hu_cd ht
  have hdiv_w : ∀ x ∈ unitSquareBox, spatialDiv (w t) x = 0 :=
    kp_div_sub_on_box hUx hUx_sub hu1 hv1 hdiv_u (kp_div_zero_on_box hUx hUx_sub hv_ns hv_cd ht)
  have hw0 : ∀ s ∈ Ut, ∀ x ∈ unitSquareBox, (x 0 = 0 ∨ x 0 = 1) → w s x 0 = 0 :=
    fun s hs x hx h0 ↦ by simp [w, (hbdy.1 s hs x hx h0).1, (hbdy.1 s hs x hx h0).2]
  have hw1_b : ∀ s ∈ Ut, ∀ x ∈ unitSquareBox, (x 1 = 0 ∨ x 1 = 1) → w s x 1 = 0 :=
    fun s hs x hx h1 ↦ by simp [w, (hbdy.2.1 s hs x hx h1).1, (hbdy.2.1 s hs x hx h1).2]
  have hlb := kp_lap_bdy_of_bdy hbdy hw0 hw1_b
    (fun hdir s hs x hx ↦ sub_eq_zero.mpr (hdir s hs x hx)) ht
  have h_lap := integral_inner_laplacian_eq_neg_dirichlet hUx hUx_sub hw1 hw2 hlb.1 hlb.2
  have h_uw := integral_inner_directionalConvection_add_eq_zero hUx hUx_sub hu1 hw1 hw1 hdiv_u
    (fun x hx h0 ↦ (hbdy.1 t ht x hx h0).1) (fun x hx h1 ↦ (hbdy.2.1 t ht x hx h1).1)
  have h_wv := integral_inner_directionalConvection_add_eq_zero hUx hUx_sub hw1 hw1 hv1 hdiv_w
    (hw0 t ht) (hw1_b t ht)
  have h_grad := integral_inner_gradient_eq_zero hUx hUx_sub hw1 hq1 hdiv_w (hw0 t ht) (hw1_b t ht)
  have hint_lap := integrableOn_inner_unitSquareBox hUx_sub hw1.continuousOn
    (hw2.continuousOn_laplacian hUx)
  have hint_uw := integrableOn_inner_unitSquareBox hUx_sub hw1.continuousOn
    (continuousOn_directionalConvection hUx hu1 hw1)
  have hint_wv := integrableOn_inner_unitSquareBox hUx_sub hw1.continuousOn
    (continuousOn_directionalConvection hUx hw1 hv1)
  have hint_grad := integrableOn_inner_unitSquareBox hUx_sub hw1.continuousOn
    (continuousOn_gradient hUx hq1)
  have hpde := kp_pde_diff_on_box hUt hUx hUx_sub hu_ns hv_ns hu_cd hv_cd hp₁_cd hp₂_cd ht
  change ∀ x ∈ unitSquareBox, deriv (fun s ↦ w s x) t = ν • Δ (w t) x -
    directionalConvection (u t) (w t) x - directionalConvection (w t) (v t) x -
    ∇ (fun y ↦ p₁ t y - p₂ t y) x at hpde
  have hsplit : ∫ x in unitSquareBox, ⟪w t x, deriv (fun s ↦ w s x) t⟫_ℝ =
      ν * (∫ x in unitSquareBox, ⟪w t x, Δ (w t) x⟫_ℝ) -
        (∫ x in unitSquareBox, ⟪w t x, directionalConvection (u t) (w t) x⟫_ℝ) -
        (∫ x in unitSquareBox, ⟪w t x, directionalConvection (w t) (v t) x⟫_ℝ) -
        (∫ x in unitSquareBox, ⟪w t x, ∇ (fun y ↦ p₁ t y - p₂ t y) x⟫_ℝ) := by
    have h12 := box_sub (hint_lap.const_mul ν) hint_uw
    rw [setIntegral_congr_fun isClosed_unitSquareBox.measurableSet fun x hx ↦ by
        rw [hpde x hx, inner_sub_right, inner_sub_right, inner_sub_right, real_inner_smul_right],
      integral_sub (box_sub h12 hint_wv) hint_grad, integral_sub h12 hint_wv,
      integral_sub (hint_lap.const_mul ν) hint_uw, integral_const_mul]
  have h_uw0 : ∫ x in unitSquareBox, ⟪w t x, directionalConvection (u t) (w t) x⟫_ℝ = 0 := by
    have h' : (∫ x in unitSquareBox, ⟪w t x, directionalConvection (u t) (w t) x⟫_ℝ) +
        (∫ x in unitSquareBox, ⟪w t x, directionalConvection (u t) (w t) x⟫_ℝ) = 0 := by
      simpa [real_inner_comm] using h_uw
    linarith
  have hD_sq : (∫ x in unitSquareBox, ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ u t y i - v t y i) x ^ 2) =
      ∫ x in unitSquareBox, ∑ i : Fin 2, ∑ j : Fin 2,
        partialDeriv j (fun y ↦ w t y i) x * partialDeriv j (fun y ↦ w t y i) x := by
    simp_rw [sq]; rfl
  change 2 * ∫ x in unitSquareBox, ⟪w t x, deriv (fun s ↦ w s x) t⟫_ℝ = _
  rw [hsplit, h_lap, h_grad, h_uw0, hD_sq]; linarith

private lemma kp_second_deriv_energy {ν : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {Ut : Set ℝ} {Ux : Set (EuclideanSpace ℝ (Fin 2))}
    (hUt : IsOpen Ut) (hUx : IsOpen Ux) (hUx_sub : unitSquareBox ⊆ Ux)
    (hu_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry u) (Function.uncurry p₁))
    (hv_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry v) (Function.uncurry p₂))
    (hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Ut ×ˢ Ux))
    (hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (Ut ×ˢ Ux))
    (hp₁_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₁ t) Ux) (hp₂_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₂ t) Ux)
    (hbdy : SatisfiesKnopsPayneBdy Ut u v) {t : ℝ} (ht : t ∈ Ut) :
    let w := fun s x ↦ u s x - v s x
    let w_t := fun s x ↦ deriv (fun r ↦ w r x) s
    let z := fun s x ↦ directionalConvection (u s) (w s) x +
      (1 / 2 : ℝ) • (vorticity (v s) x • !₂[-w s x 1, w s x 0])
    HasDerivAt (deriv (nsDiffEnergy u v))
      (4 * (∫ x in unitSquareBox, ‖w_t t x + (1 / 2 : ℝ) • z t x‖ ^ 2) -
        (∫ x in unitSquareBox, ‖z t x‖ ^ 2) +
        2 * (∫ x in unitSquareBox,
          ⟪directionalConvection (w t) (w t) x, deriv (fun s ↦ v s x) t⟫_ℝ)) t := by
  intro w w_t z
  have hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) (Ut ×ˢ Ux) := hu_cd.sub hv_cd
  have hdom_sub_Ux : (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ux :=
    (interior_unitSquareBox ▸ interior_subset).trans hUx_sub
  have hw0 : ∀ s ∈ Ut, ∀ x ∈ unitSquareBox, (x 0 = 0 ∨ x 0 = 1) → w s x 0 = 0 :=
    fun s hs x hx h0 ↦ by simp [w, (hbdy.1 s hs x hx h0).1, (hbdy.1 s hs x hx h0).2]
  have hw1_b : ∀ s ∈ Ut, ∀ x ∈ unitSquareBox, (x 1 = 0 ∨ x 1 = 1) → w s x 1 = 0 :=
    fun s hs x hx h1 ↦ by simp [w, (hbdy.2.1 s hs x hx h1).1, (hbdy.2.1 s hs x hx h1).2]
  have hwt0 : ∀ s ∈ Ut, ∀ x ∈ unitSquareBox, (x 0 = 0 ∨ x 0 = 1) → w_t s x 0 = 0 :=
    fun s hs x hx h0 ↦ deriv_coord_eq_zero_on_face hUt hUx (hw_cd.of_le (by norm_num))
      (hUx_sub hx) hs fun r hr ↦ hw0 r hr x hx h0
  have hwt1 : ∀ s ∈ Ut, ∀ x ∈ unitSquareBox, (x 1 = 0 ∨ x 1 = 1) → w_t s x 1 = 0 :=
    fun s hs x hx h1 ↦ deriv_coord_eq_zero_on_face hUt hUx (hw_cd.of_le (by norm_num))
      (hUx_sub hx) hs fun r hr ↦ hw1_b r hr x hx h1
  have hwt_cd := contDiffOn_deriv_slice_x hUt hUx hw_cd ht
  have hvt_cd := contDiffOn_deriv_slice_x hUt hUx hv_cd ht
  have hu1 := (contDiffOn_slice_x hu_cd ht).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hv1 := (contDiffOn_slice_x hv_cd ht).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hw1 := (contDiffOn_slice_x hw_cd ht).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hq1 : ContDiffOn ℝ 1 (fun y ↦ p₁ t y - p₂ t y) Ux := (hp₁_cd t ht).sub (hp₂_cd t ht)
  have hz_cont : ContinuousOn (z t) Ux :=
    (continuousOn_directionalConvection hUx hu1 hw1).add
      ((continuousOn_const (c := (1 / 2 : ℝ))).smul ((continuousOn_vorticity hUx hv1).smul
        (continuousOn_perpVec hw1.continuousOn)))
  let D : ℝ → ℝ := fun s ↦ ∫ x in unitSquareBox, ∑ i : Fin 2, ∑ j : Fin 2,
    partialDeriv j (fun y ↦ w s y i) x ^ 2
  have hwi_cd : ∀ i : Fin 2, ContDiffOn ℝ 2 (Function.uncurry fun s y ↦ w s y i) (Ut ×ˢ Ux) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hw_cd (mapsTo_univ _ _)
  have hD_cd : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ w s y i) x ^ 2) (Ut ×ˢ Ux) :=
    ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
      (contDiffOn_partialDeriv_uncurry hUt hUx (hwi_cd i) j).pow 2
  have hD_d : HasDerivAt D (-2 * ∫ x in unitSquareBox, ⟪w_t t x, Δ (w t) x⟫_ℝ) t := by
    have hlb := kp_lap_bdy_of_bdy hbdy hwt0 hwt1
      (fun hdir s hs x hx ↦ deriv_eq_zero_on_frontier hUt
        (fun r hr y hy ↦ sub_eq_zero.mpr (hdir r hr y hy)) hs hx) ht
    have hlap := integral_inner_laplacian_eq_neg_dirichlet hUx hUx_sub hwt_cd
      (contDiffOn_slice_x hw_cd ht) hlb.1 hlb.2
    refine (hasDerivAt_integral_unitSquareBox hUt hUx hUx_sub hD_cd ht).congr_deriv ?_
    have hD_pt : ∀ x ∈ unitSquareBox,
        deriv (fun s ↦ ∑ i : Fin 2, ∑ j : Fin 2, partialDeriv j (fun y ↦ w s y i) x ^ 2) t =
        2 * ∑ i : Fin 2, ∑ j : Fin 2,
          partialDeriv j (fun y ↦ w_t t y i) x * partialDeriv j (fun y ↦ w t y i) x := fun x hx ↦ by
      have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
          (hasDerivAt_partialDeriv_coord hUt hUx hw_cd ht (hUx_sub hx) i j).fun_pow 2
      rw [hsum_d.deriv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [w_t]; ring
    rw [setIntegral_congr_fun isClosed_unitSquareBox.measurableSet hD_pt, integral_const_mul, hlap]
    ring
  have hconv_cd : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦
      ⟪directionalConvection (w s) (w s) x, v s x⟫_ℝ) (Ut ×ˢ Ux) := by
    have hdc : ContDiffOn ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (Function.uncurry w) p (0, w p.1 p.2)) (Ut ×ˢ Ux) :=
      (hw_cd.fderiv_of_isOpen (hUt.prod hUx) (by norm_num)).clm_apply
        (contDiffOn_const.prodMk (hw_cd.of_le (by norm_num)))
    refine (hdc.congr fun p hp ↦ ?_).inner ℝ (hv_cd.of_le (by norm_num))
    have hda := (hw_cd.contDiffAt ((hUt.prod hUx).mem_nhds hp)).differentiableAt (by norm_num)
    have hin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (p.1, y))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    change directionalConvection (w p.1) (w p.1) p.2 = _
    rw [TauCeti.PDE.directionalConvection_apply]
    change (fderiv ℝ (Function.uncurry w ∘ (p.1, ·)) p.2) (w p.1 p.2) = _
    rw [(hda.hasFDerivAt.comp p.2 hin).fderiv]; rfl
  have hC_pt : ∀ x ∈ unitSquareBox,
      deriv (fun s ↦ ⟪directionalConvection (w s) (w s) x, v s x⟫_ℝ) t =
      ⟪directionalConvection (w_t t) (w t) x, v t x⟫_ℝ +
        ⟪directionalConvection (w t) (w_t t) x, v t x⟫_ℝ +
        ⟪directionalConvection (w t) (w t) x, deriv (fun s ↦ v s x) t⟫_ℝ := fun x hx ↦ by
    have hxU := hUx_sub hx
    have hwt_da := (hwt_cd.differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds hxU)
    have hwx_da := (hw1.differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds hxU)
    have heq_fun : (fun s ↦ ⟪directionalConvection (w s) (w s) x, v s x⟫_ℝ) =ᶠ[𝓝 t]
        fun s ↦ ∑ i : Fin 2, ∑ j : Fin 2,
          v s x i * w s x j * partialDeriv j (fun y ↦ w s y i) x := by
      filter_upwards [hUt.mem_nhds ht] with s hs
      have hws := (((contDiffOn_slice_x hw_cd hs).of_le (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (hUx.mem_nhds hxU)
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, directionalConvection_apply_coord hws,
        Fin.sum_univ_two]; ring
    have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        ((hasDerivAt_coord hUt hUx (hv_cd.of_le (by norm_num)) ht hxU i).fun_mul
          (hasDerivAt_coord hUt hUx (hw_cd.of_le (by norm_num)) ht hxU j)).fun_mul
          (hasDerivAt_partialDeriv_coord hUt hUx hw_cd ht hxU i j)
    rw [heq_fun.deriv_eq, hsum_d.deriv, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    dsimp only [w_t]
    simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      directionalConvection_apply_coord hwx_da, directionalConvection_apply_coord hwt_da]; ring
  have hdiv_w : ∀ x ∈ unitSquareBox, spatialDiv (w t) x = 0 :=
    kp_div_sub_on_box hUx hUx_sub hu1 hv1 (kp_div_zero_on_box hUx hUx_sub hu_ns hu_cd ht)
      (kp_div_zero_on_box hUx hUx_sub hv_ns hv_cd ht)
  have hdiv_wt : ∀ x ∈ unitSquareBox, spatialDiv (w_t t) x = 0 :=
    eq_zero_on_unitSquareBox_of_eq_zero_on_unitSquareDomain
      ((continuousOn_spatialDiv hUx hwt_cd).mono hUx_sub) fun x hx ↦ by
      have hcomm : (fun y ↦ w_t t y) =ᶠ[𝓝 x]
          (fun y ↦ deriv (fun s ↦ u s y) t) - (fun y ↦ deriv (fun s ↦ v s y) t) :=
        Filter.eventually_of_mem (hUx.mem_nhds (hdom_sub_Ux hx)) fun y hy ↦ deriv_sub
          (deriv_uncurry_eq_fderiv hUt hUx (hu_cd.of_le (by norm_num)) ht hy).differentiableAt
          (deriv_uncurry_eq_fderiv hUt hUx (hv_cd.of_le (by norm_num)) ht hy).differentiableAt
      have hda_u := ((contDiffOn_deriv_slice_x hUt hUx hu_cd ht).differentiableOn
        one_ne_zero).differentiableAt (hUx.mem_nhds (hdom_sub_Ux hx))
      have hda_v := ((contDiffOn_deriv_slice_x hUt hUx hv_cd ht).differentiableOn
        one_ne_zero).differentiableAt (hUx.mem_nhds (hdom_sub_Ux hx))
      rw [spatialDiv_eq_trace_fderiv ((hwt_cd.differentiableOn one_ne_zero).differentiableAt
          (hUx.mem_nhds (hdom_sub_Ux hx))), hcomm.fderiv_eq, fderiv_sub hda_u hda_v,
        ContinuousLinearMap.toLinearMap_sub, map_sub, ← spatialDiv_eq_trace_fderiv hda_u,
        ← spatialDiv_eq_trace_fderiv hda_v,
        spatialDiv_deriv_eq_zero hUt unitSquareDomain.isOpen
          (hu_cd.mono (Set.prod_mono_right hdom_sub_Ux)) (fun s hs ↦ (hu_ns s hs).2.1) ht hx,
        spatialDiv_deriv_eq_zero hUt unitSquareDomain.isOpen
          (hv_cd.mono (Set.prod_mono_right hdom_sub_Ux)) (fun s hs ↦ (hv_ns s hs).2.1) ht hx,
        sub_zero]
  have hint_wt_self := integrableOn_norm_sq_unitSquareBox hUx_sub hwt_cd.continuousOn
  have hint_wt_uw := integrableOn_inner_unitSquareBox hUx_sub hwt_cd.continuousOn
    (continuousOn_directionalConvection hUx hu1 hw1)
  have hint_wt_wv := integrableOn_inner_unitSquareBox hUx_sub hwt_cd.continuousOn
    (continuousOn_directionalConvection hUx hw1 hv1)
  have h_t1 : ∫ x in unitSquareBox, ⟪directionalConvection (w_t t) (w t) x, v t x⟫_ℝ =
      -∫ x in unitSquareBox, ⟪w t x, directionalConvection (w_t t) (v t) x⟫_ℝ := by
    linarith [integral_inner_directionalConvection_add_eq_zero hUx hUx_sub hwt_cd hw1 hv1 hdiv_wt
      (hwt0 t ht) (hwt1 t ht)]
  have h_t2 : ∫ x in unitSquareBox, ⟪directionalConvection (w t) (w_t t) x, v t x⟫_ℝ =
      -∫ x in unitSquareBox, ⟪w_t t x, directionalConvection (w t) (v t) x⟫_ℝ := by
    linarith [integral_inner_directionalConvection_add_eq_zero hUx hUx_sub hw1 hwt_cd hv1 hdiv_w
      (hw0 t ht) (hw1_b t ht)]
  have hpde := kp_pde_diff_on_box hUt hUx hUx_sub hu_ns hv_ns hu_cd hv_cd hp₁_cd hp₂_cd ht
  change ∀ x ∈ unitSquareBox, w_t t x = ν • Δ (w t) x - directionalConvection (u t) (w t) x -
    directionalConvection (w t) (v t) x - ∇ (fun y ↦ p₁ t y - p₂ t y) x at hpde
  have h_lap_split : ν * ∫ x in unitSquareBox, ⟪w_t t x, Δ (w t) x⟫_ℝ =
      (∫ x in unitSquareBox, ‖w_t t x‖ ^ 2) +
        (∫ x in unitSquareBox, ⟪w_t t x, directionalConvection (u t) (w t) x⟫_ℝ) +
        (∫ x in unitSquareBox, ⟪w_t t x, directionalConvection (w t) (v t) x⟫_ℝ) := by
    have h12 := box_add hint_wt_self hint_wt_uw
    have hpt : ∀ x ∈ unitSquareBox, ν * ⟪w_t t x, Δ (w t) x⟫_ℝ = ‖w_t t x‖ ^ 2 +
        ⟪w_t t x, directionalConvection (u t) (w t) x⟫_ℝ +
        ⟪w_t t x, directionalConvection (w t) (v t) x⟫_ℝ +
        ⟪w_t t x, ∇ (fun y ↦ p₁ t y - p₂ t y) x⟫_ℝ := fun x hx ↦ by
      have hp' : ν • Δ (w t) x = w_t t x + directionalConvection (u t) (w t) x +
          directionalConvection (w t) (v t) x + ∇ (fun y ↦ p₁ t y - p₂ t y) x := by
        rw [hpde x hx]; abel
      rw [← real_inner_smul_right, hp', inner_add_right, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq]
    rw [← integral_const_mul, setIntegral_congr_fun isClosed_unitSquareBox.measurableSet hpt,
      integral_add (box_add h12 hint_wt_wv) (integrableOn_inner_unitSquareBox hUx_sub
        hwt_cd.continuousOn (continuousOn_gradient hUx hq1)),
      integral_add h12 hint_wt_wv, integral_add hint_wt_self hint_wt_uw,
      integral_inner_gradient_eq_zero hUx hUx_sub hwt_cd hq1 hdiv_wt (hwt0 t ht) (hwt1 t ht),
      add_zero]
  have h_skew : (∫ x in unitSquareBox, ⟪w_t t x, directionalConvection (w t) (v t) x⟫_ℝ) -
        (∫ x in unitSquareBox, ⟪w t x, directionalConvection (w_t t) (v t) x⟫_ℝ) =
      ∫ x in unitSquareBox, ⟪w_t t x, vorticity (v t) x • !₂[-w t x 1, w t x 0]⟫_ℝ := by
    rw [← integral_sub hint_wt_wv (integrableOn_inner_unitSquareBox hUx_sub hw1.continuousOn
      (continuousOn_directionalConvection hUx hwt_cd hv1))]
    exact setIntegral_congr_fun isClosed_unitSquareBox.measurableSet fun x hx ↦
      inner_skew_vorticity_identity ((hv1.differentiableOn one_ne_zero).differentiableAt
        (hUx.mem_nhds (hUx_sub hx)))
  have h_complete_sq : 4 * (∫ x in unitSquareBox, ‖w_t t x + (1 / 2 : ℝ) • z t x‖ ^ 2) -
        (∫ x in unitSquareBox, ‖z t x‖ ^ 2) =
      4 * (∫ x in unitSquareBox, ‖w_t t x‖ ^ 2) +
        4 * (∫ x in unitSquareBox, ⟪w_t t x, z t x⟫_ℝ) := by
    have hpt : ∀ x ∈ unitSquareBox, 4 * ‖w_t t x + (1 / 2 : ℝ) • z t x‖ ^ 2 - ‖z t x‖ ^ 2 =
        4 * ‖w_t t x‖ ^ 2 + 4 * ⟪w_t t x, z t x⟫_ℝ := fun x _ ↦ by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), real_inner_smul_right]
      ring
    rw [← integral_const_mul, ← integral_sub ((integrableOn_norm_sq_unitSquareBox hUx_sub
        (hwt_cd.continuousOn.fun_add ((continuousOn_const (c := (1 / 2 : ℝ))).fun_smul
          hz_cont))).const_mul 4) (integrableOn_norm_sq_unitSquareBox hUx_sub hz_cont),
      setIntegral_congr_fun isClosed_unitSquareBox.measurableSet hpt,
      integral_add (hint_wt_self.const_mul 4)
        ((integrableOn_inner_unitSquareBox hUx_sub hwt_cd.continuousOn hz_cont).const_mul 4),
      integral_const_mul, integral_const_mul]
  have h_split_z : ∫ x in unitSquareBox, ⟪w_t t x, z t x⟫_ℝ =
      (∫ x in unitSquareBox, ⟪w_t t x, directionalConvection (u t) (w t) x⟫_ℝ) +
        (1 / 2 : ℝ) * ∫ x in unitSquareBox,
          ⟪w_t t x, vorticity (v t) x • !₂[-w t x 1, w t x 0]⟫_ℝ := by
    have hpt : ∀ x ∈ unitSquareBox, ⟪w_t t x, z t x⟫_ℝ =
        ⟪w_t t x, directionalConvection (u t) (w t) x⟫_ℝ +
          (1 / 2 : ℝ) * ⟪w_t t x, vorticity (v t) x • !₂[-w t x 1, w t x 0]⟫_ℝ := fun x _ ↦ by
      simp only [z, inner_add_right, real_inner_smul_right]
    rw [setIntegral_congr_fun isClosed_unitSquareBox.measurableSet hpt,
      integral_add hint_wt_uw ((integrableOn_inner_unitSquareBox hUx_sub hwt_cd.continuousOn
        ((continuousOn_vorticity hUx hv1).fun_smul (continuousOn_perpVec
          hw1.continuousOn))).const_mul (1 / 2)), integral_const_mul]
  have hC_d : HasDerivAt (fun s ↦ 2 * ∫ x in unitSquareBox,
      ⟪directionalConvection (w s) (w s) x, v s x⟫_ℝ)
      (2 * (∫ x in unitSquareBox, ⟪directionalConvection (w_t t) (w t) x, v t x⟫_ℝ) +
        2 * (∫ x in unitSquareBox, ⟪directionalConvection (w t) (w_t t) x, v t x⟫_ℝ) +
        2 * (∫ x in unitSquareBox,
          ⟪directionalConvection (w t) (w t) x, deriv (fun s ↦ v s x) t⟫_ℝ)) t := by
    have ht1 := integrableOn_inner_unitSquareBox hUx_sub
      (continuousOn_directionalConvection hUx hwt_cd hw1) hv1.continuousOn
    have ht2 := integrableOn_inner_unitSquareBox hUx_sub
      (continuousOn_directionalConvection hUx hw1 hwt_cd) hv1.continuousOn
    have ht3 := integrableOn_inner_unitSquareBox hUx_sub
      (continuousOn_directionalConvection hUx hw1 hw1) hvt_cd.continuousOn
    refine ((hasDerivAt_integral_unitSquareBox hUt hUx hUx_sub hconv_cd ht).const_mul 2).congr_deriv
      ?_
    rw [setIntegral_congr_fun isClosed_unitSquareBox.measurableSet hC_pt,
      integral_add (box_add ht1 ht2) ht3, integral_add ht1 ht2]; ring
  have hev_F' : deriv (nsDiffEnergy u v) =ᶠ[𝓝 t] fun s ↦ -2 * ν * D s +
      2 * ∫ x in unitSquareBox, ⟪directionalConvection (w s) (w s) x, v s x⟫_ℝ :=
    Filter.eventually_of_mem (hUt.mem_nhds ht) fun s hs ↦
      kp_deriv_energy_alt hUt hUx hUx_sub hu_ns hv_ns hu_cd hv_cd hp₁_cd hp₂_cd hbdy hs
  refine (((hD_d.const_mul (-2 * ν)).add hC_d).congr_of_eventuallyEq hev_F').congr_deriv ?_
  linarith [h_t1, h_t2, h_lap_split, h_skew, h_complete_sq, h_split_z]

/-- **General Knops–Payne second-order differential inequality.** For two classical 2D
incompressible Navier–Stokes solutions $(u, p_1)$ and $(v, p_2)$ on `Ut ×ˢ unitSquareDomain`,
smooth on `Ut ×ˢ Ux`, satisfying `SatisfiesKnopsPayneBdy Ut u v`, $u \in \mathcal{E}(E)$, and
$v \in \mathcal{Q}(Q)$ ($\nu > 0$), $F(t) = \mathrm{nsDiffEnergy}\; u\; v\; t$ satisfies
$F(t) F''(t) - (F'(t))^2 \ge a F(t) F'(t) - b (F(t))^2$ for all $t \in [0, T]$. -/
theorem knopsPayne_diff_ineq_general {ν T E Q : ℝ} (hν : 0 < ν)
    {u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {Ut : Set ℝ} {Ux : Set (EuclideanSpace ℝ (Fin 2))}
    (hUt_open : IsOpen Ut) (hUt_sub : Icc 0 T ⊆ Ut) (hUx_open : IsOpen Ux)
    (hUx_sub : unitSquareBox ⊆ Ux)
    (hu_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry u) (Function.uncurry p₁))
    (hv_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry v) (Function.uncurry p₂))
    (hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Ut ×ˢ Ux))
    (hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (Ut ×ˢ Ux))
    (hp₁_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₁ t) Ux) (hp₂_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₂ t) Ux)
    (hbdy : SatisfiesKnopsPayneBdy Ut u v) (hu_E : InClassE E T u) (hv_Q : InClassQ Q T v) :
    let F := nsDiffEnergy u v
    ContinuousOn F (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 ≤ F t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ F t) ∧ (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv F) t) ∧
      (∀ t ∈ Icc 0 T, F t * deriv (deriv F) t - deriv F t ^ 2 ≥
        kpA E ν * F t * deriv F t - kpB Q (kpA E ν) ν * F t ^ 2) := by
  let w := fun t x ↦ u t x - v t x
  let w_t := fun t x ↦ deriv (fun s ↦ w s x) t
  let v_t := fun t x ↦ deriv (fun s ↦ v s x) t
  let F := nsDiffEnergy u v
  let z := fun t x ↦ directionalConvection (u t) (w t) x +
    (1 / 2 : ℝ) • (vorticity (v t) x • !₂[-w t x 1, w t x 0])
  have hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) (Ut ×ˢ Ux) := hu_cd.sub hv_cd
  have hF_d1 : ∀ t ∈ Ut, HasDerivAt F (2 * ∫ x in unitSquareBox, ⟪w t x, w_t t x⟫_ℝ) t :=
    fun t ht ↦ kp_hasDerivAt_energy hUt_open hUx_open hUx_sub hw_cd ht
  have hF''_eq : ∀ t ∈ Ut, HasDerivAt (deriv F)
      (4 * (∫ x in unitSquareBox, ‖w_t t x + (1 / 2 : ℝ) • z t x‖ ^ 2) -
        (∫ x in unitSquareBox, ‖z t x‖ ^ 2) +
        2 * (∫ x in unitSquareBox, ⟪directionalConvection (w t) (w t) x, v_t t x⟫_ℝ)) t :=
    fun t ht ↦ kp_second_deriv_energy hUt_open hUx_open hUx_sub hu_ns hv_ns hu_cd hv_cd
      hp₁_cd hp₂_cd hbdy ht
  refine ⟨fun t ht ↦ (hF_d1 t (hUt_sub ht)).continuousAt.continuousWithinAt,
    fun t _ ↦ nsDiffEnergy_nonneg u v t,
    fun t ht ↦ (hF_d1 t (hUt_sub (Ioo_subset_Icc_self ht))).differentiableAt,
    fun t ht ↦ (hF''_eq t (hUt_sub (Ioo_subset_Icc_self ht))).differentiableAt, fun t ht ↦ ?_⟩
  have htUt : t ∈ Ut := hUt_sub ht
  have hu1 := (contDiffOn_slice_x hu_cd htUt).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hv1 := (contDiffOn_slice_x hv_cd htUt).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hw1 := (contDiffOn_slice_x hw_cd htUt).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hwt_cd := contDiffOn_deriv_slice_x hUt_open hUx_open hw_cd htUt
  have hvt_cd := contDiffOn_deriv_slice_x hUt_open hUx_open hv_cd htUt
  have hz_cont : ContinuousOn (z t) Ux :=
    (continuousOn_directionalConvection hUx_open hu1 hw1).add
      ((continuousOn_const (c := (1 / 2 : ℝ))).smul ((continuousOn_vorticity hUx_open hv1).smul
        (continuousOn_perpVec hw1.continuousOn)))
  have hz_orth : ∫ x in unitSquareBox, ⟪w t x, z t x⟫_ℝ = 0 := by
    have h_uw := integral_inner_directionalConvection_add_eq_zero hUx_open hUx_sub hu1 hw1 hw1
      (kp_div_zero_on_box hUx_open hUx_sub hu_ns hu_cd htUt)
      (fun x hx h0 ↦ (hbdy.1 t htUt x hx h0).1) (fun x hx h1 ↦ (hbdy.2.1 t htUt x hx h1).1)
    have h_uw0 : ∫ x in unitSquareBox, ⟪w t x, directionalConvection (u t) (w t) x⟫_ℝ = 0 := by
      have h' : (∫ x in unitSquareBox, ⟪w t x, directionalConvection (u t) (w t) x⟫_ℝ) +
          (∫ x in unitSquareBox, ⟪w t x, directionalConvection (u t) (w t) x⟫_ℝ) = 0 := by
        simpa [real_inner_comm] using h_uw
      linarith
    refine (setIntegral_congr_fun isClosed_unitSquareBox.measurableSet fun x _ ↦ ?_).trans h_uw0
    have hperp : ⟪w t x, vorticity (v t) x • !₂[-w t x 1, w t x 0]⟫_ℝ = 0 := by
      rw [real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    simp only [z, inner_add_right, real_inner_smul_right, hperp, mul_zero, add_zero]
  have hF'_orth :
      deriv F t = 2 * ∫ x in unitSquareBox, ⟪w t x, w_t t x + (1 / 2 : ℝ) • z t x⟫_ℝ := by
    have hpt : ∀ x ∈ unitSquareBox, ⟪w t x, w_t t x + (1 / 2 : ℝ) • z t x⟫_ℝ =
        ⟪w t x, w_t t x⟫_ℝ + (1 / 2 : ℝ) * ⟪w t x, z t x⟫_ℝ := fun x _ ↦ by
      rw [inner_add_right, real_inner_smul_right]
    rw [setIntegral_congr_fun isClosed_unitSquareBox.measurableSet hpt,
      integral_add (integrableOn_inner_unitSquareBox hUx_sub hw1.continuousOn hwt_cd.continuousOn)
        ((integrableOn_inner_unitSquareBox hUx_sub hw1.continuousOn hz_cont).const_mul (1 / 2)),
      integral_const_mul, hz_orth, mul_zero, add_zero, (hF_d1 t htUt).deriv]
  have hCS : deriv F t ^ 2 ≤
      4 * F t * ∫ x in unitSquareBox, ‖w_t t x + (1 / 2 : ℝ) • z t x‖ ^ 2 := by
    have hsq := sq_integral_inner_le_unitSquareBox (hw1.continuousOn.mono hUx_sub)
      ((hwt_cd.continuousOn.fun_add ((continuousOn_const (c := (1 / 2 : ℝ))).fun_smul
        hz_cont)).mono hUx_sub)
    rw [← nsDiffEnergy_eq_integral_unitSquareBox u v t] at hsq
    rw [hF'_orth, mul_pow]; linarith
  let a := kpA E ν; let b := kpB Q a ν
  have ha_pos : 0 < a := kpA_pos E hν
  let D_t : ℝ := ∫ x in unitSquareBox, ∑ i : Fin 2, ∑ j : Fin 2,
    partialDeriv j (fun y ↦ w t y i) x ^ 2
  have h_int_bd : (∫ x in unitSquareBox, ‖z t x‖ ^ 2) +
        2 * |∫ x in unitSquareBox, ⟪directionalConvection (w t) (w t) x, v_t t x⟫_ℝ| +
        2 * a * |∫ x in unitSquareBox, ⟪directionalConvection (w t) (w t) x, v t x⟫_ℝ| ≤
      2 * a * ν * D_t + b * F t := by
    have hint_z := integrableOn_norm_sq_unitSquareBox hUx_sub hz_cont
    have hint_vt := integrableOn_inner_unitSquareBox hUx_sub
      (continuousOn_directionalConvection hUx_open hw1 hw1) hvt_cd.continuousOn
    have hint_v := integrableOn_inner_unitSquareBox hUx_sub
      (continuousOn_directionalConvection hUx_open hw1 hw1) hv1.continuousOn
    have hint_D : IntegrableOn (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        partialDeriv j (fun y ↦ w t y i) x ^ 2) unitSquareBox volume :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        (((contDiffOn_partialDeriv hUx_open
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp
            (contDiffOn_slice_x hw_cd htUt) (mapsTo_univ _ _))
          (m := 1) (by norm_num) j).continuousOn.fun_pow 2).mono hUx_sub).integrableOn_compact
          isCompact_unitSquareBox
    have hint_F := integrableOn_norm_sq_unitSquareBox hUx_sub hw1.continuousOn
    have h_ae_le : ∀ᵐ x ∂volume.restrict unitSquareBox,
        ‖z t x‖ ^ 2 + 2 * |⟪directionalConvection (w t) (w t) x, v_t t x⟫_ℝ| +
          2 * a * |⟪directionalConvection (w t) (w t) x, v t x⟫_ℝ| ≤
        2 * a * ν * (∑ i : Fin 2, ∑ j : Fin 2, partialDeriv j (fun y ↦ w t y i) x ^ 2) +
          b * ‖w t x‖ ^ 2 := by
      rw [restrict_unitSquareBox_eq_unitSquareDomain]
      filter_upwards [ae_restrict_mem unitSquareDomain.isOpen.measurableSet] with x hx
      have hwx := (hw1.differentiableOn one_ne_zero).differentiableAt
        (hUx_open.mem_nhds (hUx_sub ((interior_unitSquareBox ▸ interior_subset) hx)))
      exact pointwise_kp_bound hν (fun _ ↦ rfl) hwx (hu_E t ht x hx) (hv_Q t ht x hx)
    have h12_lhs := box_add hint_z (hint_vt.abs.const_mul 2)
    have h_mono := integral_mono_ae (box_add h12_lhs (hint_v.abs.const_mul (2 * a)))
      (box_add (hint_D.const_mul (2 * a * ν)) (hint_F.const_mul b)) h_ae_le
    rw [integral_add h12_lhs (hint_v.abs.const_mul (2 * a)),
      integral_add hint_z (hint_vt.abs.const_mul 2), integral_const_mul, integral_const_mul,
      integral_add (hint_D.const_mul (2 * a * ν)) (hint_F.const_mul b),
      integral_const_mul, integral_const_mul] at h_mono
    dsimp only [F, D_t]; rw [nsDiffEnergy_eq_integral_unitSquareBox u v t]
    nlinarith [abs_integral_le_integral_abs (μ := volume.restrict unitSquareBox)
        (f := fun x ↦ ⟪directionalConvection (w t) (w t) x, v_t t x⟫_ℝ),
      abs_integral_le_integral_abs (μ := volume.restrict unitSquareBox)
        (f := fun x ↦ ⟪directionalConvection (w t) (w t) x, v t x⟫_ℝ), ha_pos]
  have h_core : -(∫ x in unitSquareBox, ‖z t x‖ ^ 2) +
      2 * (∫ x in unitSquareBox, ⟪directionalConvection (w t) (w t) x, v_t t x⟫_ℝ) ≥
      a * deriv F t - b * F t := by
    have hF'_t : deriv F t = -2 * ν * D_t +
        2 * ∫ x in unitSquareBox, ⟪directionalConvection (w t) (w t) x, v t x⟫_ℝ :=
      kp_deriv_energy_alt hUt_open hUx_open hUx_sub hu_ns hv_ns hu_cd hv_cd hp₁_cd hp₂_cd hbdy htUt
    rw [hF'_t]
    have h1 := neg_le_abs (∫ x in unitSquareBox, ⟪directionalConvection (w t) (w t) x, v_t t x⟫_ℝ)
    have h2 := le_abs_self (∫ x in unitSquareBox, ⟪directionalConvection (w t) (w t) x, v t x⟫_ℝ)
    nlinarith [h_int_bd, ha_pos]
  have hmul := mul_le_mul_of_nonneg_left h_core (nsDiffEnergy_nonneg u v t)
  change F t * deriv (deriv F) t - deriv F t ^ 2 ≥ a * F t * deriv F t - b * F t ^ 2
  rw [(hF''_eq t htUt).deriv]
  set I1 := ∫ x in unitSquareBox, ‖w_t t x + (1 / 2 : ℝ) • z t x‖ ^ 2
  set I2 := ∫ x in unitSquareBox, ‖z t x‖ ^ 2
  set I3 := ∫ x in unitSquareBox, ⟪directionalConvection (w t) (w t) x, v_t t x⟫_ℝ
  rw [show F t * (4 * I1 - I2 + 2 * I3) - deriv F t ^ 2 =
    (4 * F t * I1 - deriv F t ^ 2) + F t * (-I2 + 2 * I3) by ring]
  linarith [hCS, hmul]

/-- **General Knops–Payne backward log-convexity estimate for 2D Navier–Stokes.** -/
theorem knopsPayne_logConvexity_general {ν T E Q : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {Ut : Set ℝ} {Ux : Set (EuclideanSpace ℝ (Fin 2))}
    (hUt_open : IsOpen Ut) (hUt_sub : Icc 0 T ⊆ Ut) (hUx_open : IsOpen Ux)
    (hUx_sub : unitSquareBox ⊆ Ux)
    (hu_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry u) (Function.uncurry p₁))
    (hv_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry v) (Function.uncurry p₂))
    (hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Ut ×ˢ Ux))
    (hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (Ut ×ˢ Ux))
    (hp₁_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₁ t) Ux) (hp₂_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₂ t) Ux)
    (hbdy : SatisfiesKnopsPayneBdy Ut u v) (hu_E : InClassE E T u) (hv_Q : InClassQ Q T v)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    nsDiffEnergy u v t ≤ kpGamma E Q ν t T * nsDiffEnergy u v 0 ^ (1 - kpMu (kpA E ν) T t) *
      nsDiffEnergy u v T ^ kpMu (kpA E ν) T t := by
  obtain ⟨hcont, hnn, hd1, hd2, hineq⟩ := knopsPayne_diff_ineq_general hν hUt_open hUt_sub
    hUx_open hUx_sub hu_ns hv_ns hu_cd hv_cd hp₁_cd hp₂_cd hbdy hu_E hv_Q
  exact knopsPayne_bound_of_diff_ineq (kpA_pos E hν) hT hcont hnn hd1 hd2
    (fun s hs ↦ hineq s (Ioo_subset_Icc_self hs)) ht

/-- **General Knops–Payne a priori backward uncertainty bound.** -/
theorem knopsPayne_aPriori_bound_general {ν T E Q M δ : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {Ut : Set ℝ} {Ux : Set (EuclideanSpace ℝ (Fin 2))}
    (hUt_open : IsOpen Ut) (hUt_sub : Icc 0 T ⊆ Ut) (hUx_open : IsOpen Ux)
    (hUx_sub : unitSquareBox ⊆ Ux)
    (hu_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry u) (Function.uncurry p₁))
    (hv_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry v) (Function.uncurry p₂))
    (hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Ut ×ˢ Ux))
    (hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (Ut ×ˢ Ux))
    (hp₁_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₁ t) Ux) (hp₂_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₂ t) Ux)
    (hbdy : SatisfiesKnopsPayneBdy Ut u v) (hu_E : InClassE E T u) (hv_Q : InClassQ Q T v)
    (hM : nsDiffEnergy u v 0 ≤ M) (hδ : nsDiffEnergy u v T ≤ δ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    nsDiffEnergy u v t ≤ kpGamma E Q ν t T *
      M ^ (1 - kpMu (kpA E ν) T t) * δ ^ kpMu (kpA E ν) T t := by
  have hlog := knopsPayne_logConvexity_general hν hT hUt_open hUt_sub hUx_open hUx_sub hu_ns hv_ns
    hu_cd hv_cd hp₁_cd hp₂_cd hbdy hu_E hv_Q ht
  have hmu := kpMu_mem_Icc (kpA_pos E hν) hT ht
  have h0_nn := nsDiffEnergy_nonneg u v 0
  have hT_nn := nsDiffEnergy_nonneg u v T
  have hM_pow := Real.rpow_le_rpow h0_nn hM (sub_nonneg.mpr hmu.2)
  have hδ_pow := Real.rpow_le_rpow hT_nn hδ hmu.1
  have hΓ_pos := kpGamma_pos E Q ν t T
  have hM_nn : 0 ≤ M ^ (1 - kpMu (kpA E ν) T t) := Real.rpow_nonneg (h0_nn.trans hM) _
  exact hlog.trans (by gcongr)

private lemma satisfiesKnopsPayneBdy_of_zero_frontier {Ut : Set ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_bdy : ∀ t ∈ Ut, ∀ x ∈ frontier unitSquareBox, u t x = 0)
    (hv_bdy : ∀ t ∈ Ut, ∀ x ∈ frontier unitSquareBox, v t x = 0) :
    SatisfiesKnopsPayneBdy Ut u v :=
  ⟨fun t ht x hx h0 ↦ by
      simp [hu_bdy t ht x (mem_frontier_unitSquareBox_of_coord hx h0),
        hv_bdy t ht x (mem_frontier_unitSquareBox_of_coord hx h0)],
   fun t ht x hx h1 ↦ by
      simp [hu_bdy t ht x (mem_frontier_unitSquareBox_of_coord hx h1),
        hv_bdy t ht x (mem_frontier_unitSquareBox_of_coord hx h1)],
   Or.inl fun t ht x hx ↦ by rw [hu_bdy t ht x hx, hv_bdy t ht x hx]⟩

/-- **Knops–Payne second-order differential inequality (no-slip boundary conditions).** -/
theorem knopsPayne_diff_ineq {ν T E Q : ℝ} (hν : 0 < ν)
    {u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {Ut : Set ℝ} {Ux : Set (EuclideanSpace ℝ (Fin 2))}
    (hUt_open : IsOpen Ut) (hUt_sub : Icc 0 T ⊆ Ut) (hUx_open : IsOpen Ux)
    (hUx_sub : unitSquareBox ⊆ Ux)
    (hu_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry u) (Function.uncurry p₁))
    (hv_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry v) (Function.uncurry p₂))
    (hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Ut ×ˢ Ux))
    (hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (Ut ×ˢ Ux))
    (hp₁_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₁ t) Ux) (hp₂_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₂ t) Ux)
    (hu_bdy : ∀ t ∈ Ut, ∀ x ∈ frontier unitSquareBox, u t x = 0)
    (hv_bdy : ∀ t ∈ Ut, ∀ x ∈ frontier unitSquareBox, v t x = 0)
    (hu_E : InClassE E T u) (hv_Q : InClassQ Q T v) :
    let F := nsDiffEnergy u v
    ContinuousOn F (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 ≤ F t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ F t) ∧ (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv F) t) ∧
      (∀ t ∈ Icc 0 T, F t * deriv (deriv F) t - deriv F t ^ 2 ≥
        kpA E ν * F t * deriv F t - kpB Q (kpA E ν) ν * F t ^ 2) :=
  knopsPayne_diff_ineq_general hν hUt_open hUt_sub hUx_open hUx_sub hu_ns hv_ns hu_cd hv_cd
    hp₁_cd hp₂_cd (satisfiesKnopsPayneBdy_of_zero_frontier hu_bdy hv_bdy) hu_E hv_Q

/-- **Knops–Payne backward log-convexity estimate (no-slip boundary conditions).** -/
theorem knopsPayne_logConvexity {ν T E Q : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {Ut : Set ℝ} {Ux : Set (EuclideanSpace ℝ (Fin 2))}
    (hUt_open : IsOpen Ut) (hUt_sub : Icc 0 T ⊆ Ut) (hUx_open : IsOpen Ux)
    (hUx_sub : unitSquareBox ⊆ Ux)
    (hu_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry u) (Function.uncurry p₁))
    (hv_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry v) (Function.uncurry p₂))
    (hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Ut ×ˢ Ux))
    (hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (Ut ×ˢ Ux))
    (hp₁_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₁ t) Ux) (hp₂_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₂ t) Ux)
    (hu_bdy : ∀ t ∈ Ut, ∀ x ∈ frontier unitSquareBox, u t x = 0)
    (hv_bdy : ∀ t ∈ Ut, ∀ x ∈ frontier unitSquareBox, v t x = 0)
    (hu_E : InClassE E T u) (hv_Q : InClassQ Q T v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    nsDiffEnergy u v t ≤ kpGamma E Q ν t T * nsDiffEnergy u v 0 ^ (1 - kpMu (kpA E ν) T t) *
      nsDiffEnergy u v T ^ kpMu (kpA E ν) T t :=
  knopsPayne_logConvexity_general hν hT hUt_open hUt_sub hUx_open hUx_sub hu_ns hv_ns hu_cd hv_cd
    hp₁_cd hp₂_cd (satisfiesKnopsPayneBdy_of_zero_frontier hu_bdy hv_bdy) hu_E hv_Q ht

/-- **Knops–Payne a priori backward uncertainty bound (no-slip boundary conditions).** -/
theorem knopsPayne_aPriori_bound {ν T E Q M δ : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {Ut : Set ℝ} {Ux : Set (EuclideanSpace ℝ (Fin 2))}
    (hUt_open : IsOpen Ut) (hUt_sub : Icc 0 T ⊆ Ut) (hUx_open : IsOpen Ux)
    (hUx_sub : unitSquareBox ⊆ Ux)
    (hu_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry u) (Function.uncurry p₁))
    (hv_ns : IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
      (Function.uncurry v) (Function.uncurry p₂))
    (hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Ut ×ˢ Ux))
    (hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (Ut ×ˢ Ux))
    (hp₁_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₁ t) Ux) (hp₂_cd : ∀ t ∈ Ut, ContDiffOn ℝ 1 (p₂ t) Ux)
    (hu_bdy : ∀ t ∈ Ut, ∀ x ∈ frontier unitSquareBox, u t x = 0)
    (hv_bdy : ∀ t ∈ Ut, ∀ x ∈ frontier unitSquareBox, v t x = 0)
    (hu_E : InClassE E T u) (hv_Q : InClassQ Q T v)
    (hM : nsDiffEnergy u v 0 ≤ M) (hδ : nsDiffEnergy u v T ≤ δ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    nsDiffEnergy u v t ≤ kpGamma E Q ν t T *
      M ^ (1 - kpMu (kpA E ν) T t) * δ ^ kpMu (kpA E ν) T t :=
  knopsPayne_aPriori_bound_general hν hT hUt_open hUt_sub hUx_open hUx_sub hu_ns hv_ns hu_cd hv_cd
    hp₁_cd hp₂_cd (satisfiesKnopsPayneBdy_of_zero_frontier hu_bdy hv_bdy) hu_E hv_Q hM hδ ht

end KnopsPaynePDE

end Papers.arxiv_2411_14617

end
