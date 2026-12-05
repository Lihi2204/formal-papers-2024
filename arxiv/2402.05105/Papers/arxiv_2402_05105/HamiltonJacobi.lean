module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Philip K.
   Schwartz, "On gauge transformations in twistless-torsional Newton--Cartan geometry",
   arXiv:2402.05105 (v1), https://arxiv.org/abs/2402.05105v1, DOI:
   https://doi.org/10.1088/1361-6382/ae1801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Local Method-of-Characteristics Solver for Hamilton--Jacobi PDEs

This module proves local existence and `C^r` regularity (`1 ≤ r`, covering both finite `C^{r+1}`
Hamiltonians and smooth `r = ∞` Hamiltonians) for first-order time-dependent Hamilton--Jacobi
partial differential equations via the method of characteristics:

1. **Contact Hamilton--Jacobi equation (`exists_contDiffAt_contactHamiltonJacobi`)**:
   Given a `C^{r+1}` Hamiltonian `H(t, x, z, p)` near `(t₀, x₀, 0, 0)` on
   `ℝ × EuclideanSpace ℝ (Fin n)`, there exists a `C^r` solution `χ` (with `C^r` spatial
   gradient) near `(t₀, x₀)` solving
   `∂_t χ(t, x) + H(t, x, χ(t, x), ∂_x χ(t, x)) = 0` with `χ(t₀, x) = 0`.
2. **Standard Hamilton--Jacobi equation (`exists_contDiffAt_hamiltonJacobi`)**:
   Specialization to `z`-independent Hamiltonians `H(t, x, p)` solving
   `∂_t χ(t, x) + H(t, x, ∂_x χ(t, x)) = 0` with `χ(t₀, x) = 0`.

The proof integrates the autonomous extended characteristic vector field on `ℝ × E × E × ℝ`,
inverts `(t, y) ↦ (t, q(t, y))` locally via the inverse function theorem, and shows by the
variational equation and Grönwall's inequality that `∂_y z - ⟨p, ∂_y q⟩` vanishes identically.

## Main declarations

- `Papers.arxiv_2402_05105.exists_contDiffAt_contactHamiltonJacobi`
- `Papers.arxiv_2402_05105.exists_contDiffAt_hamiltonJacobi`

## Source correspondence

- `Gauge_trafo_Newton--Cartan.tex` (Section 3.1, Eq. 3.4).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_05105

open Filter Metric Set Topology
open scoped ContDiff RealInnerProductSpace

section PartialDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reorder coordinates `(s, q, p, z) ↦ (s, q, z, p)` between characteristic phase space
`ℝ × E × E × ℝ` and Hamiltonian argument order `ℝ × E × ℝ × E`. -/
private def permH (w : ℝ × E × E × ℝ) : ℝ × E × ℝ × E :=
  (w.1, w.2.1, w.2.2.2, w.2.2.1)

private theorem contDiff_permH : ContDiff ℝ ⊤ (permH (E := E)) := by
  unfold permH
  fun_prop

/-- Continuous linear injection into the `q`-slot of `ℝ × F × F × ℝ`. -/
private def inlQ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] ℝ × F × F × ℝ :=
  (0 : F →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ F).prod
    ((0 : F →L[ℝ] F).prod (0 : F →L[ℝ] ℝ)))

/-- Continuous linear injection into the `p`-slot of `ℝ × F × F × ℝ`. -/
private def inlP (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] ℝ × F × F × ℝ :=
  (0 : F →L[ℝ] ℝ).prod ((0 : F →L[ℝ] F).prod
    ((ContinuousLinearMap.id ℝ F).prod (0 : F →L[ℝ] ℝ)))

@[simp]
private theorem inlQ_apply (dq : E) : inlQ E dq = (0, dq, 0, 0) := rfl

@[simp]
private theorem inlP_apply (dp : E) : inlP E dp = (0, 0, dp, 0) := rfl

private def projQ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ℝ × F × F × ℝ) →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ F (F × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (F × F × ℝ))

private def projP (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ℝ × F × F × ℝ) →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ F ℝ).comp
    ((ContinuousLinearMap.snd ℝ F (F × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (F × F × ℝ)))

private def projZ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ℝ × F × F × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ F ℝ).comp
    ((ContinuousLinearMap.snd ℝ F (F × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (F × F × ℝ)))

@[simp]
private theorem projQ_apply (w : ℝ × E × E × ℝ) : projQ E w = w.2.1 := rfl

@[simp]
private theorem projP_apply (w : ℝ × E × E × ℝ) : projP E w = w.2.2.1 := rfl

@[simp]
private theorem projZ_apply (w : ℝ × E × E × ℝ) : projZ E w = w.2.2.2 := rfl

/-- Time `s`-partial derivative of `H'` at `w = (s, q, p, z)`. -/
private def partS (H' : ℝ × E × E × ℝ → ℝ) (w : ℝ × E × E × ℝ) : ℝ :=
  fderiv ℝ H' w (1, 0, 0, 0)

/-- Value `z`-partial derivative of `H'` at `w = (s, q, p, z)`. -/
private def partZ (H' : ℝ × E × E × ℝ → ℝ) (w : ℝ × E × E × ℝ) : ℝ :=
  fderiv ℝ H' w (0, 0, 0, 1)

private theorem contDiffOn_partZ {r : ℕ∞} {H' : ℝ × E × E × ℝ → ℝ} {U' : Set (ℝ × E × E × ℝ)}
    (hU' : IsOpen U') (hH' : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) H' U') :
    ContDiffOn ℝ r (partZ H') U' := by
  have hdf : ContDiffOn ℝ r (fderiv ℝ H') U' := hH'.fderiv_of_isOpen hU' le_rfl
  let ev : ((ℝ × E × E × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (0 : E), (0 : E), (1 : ℝ))
  exact ev.contDiff.comp_contDiffOn hdf

variable [FiniteDimensional ℝ E]

/-- Spatial `q`-gradient of `H' : ℝ × E × E × ℝ → ℝ` at `w = (s, q, p, z)`. -/
private def gradQ (H' : ℝ × E × E × ℝ → ℝ) (w : ℝ × E × E × ℝ) : E :=
  (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ H' w).comp (inlQ E))

/-- Momentum `p`-gradient of `H' : ℝ × E × E × ℝ → ℝ` at `w = (s, q, p, z)`. -/
private def gradP (H' : ℝ × E × E × ℝ → ℝ) (w : ℝ × E × E × ℝ) : E :=
  (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ H' w).comp (inlP E))

private theorem contDiffOn_gradQ {r : ℕ∞} {H' : ℝ × E × E × ℝ → ℝ} {U' : Set (ℝ × E × E × ℝ)}
    (hU' : IsOpen U') (hH' : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) H' U') :
    ContDiffOn ℝ r (gradQ H') U' := by
  have hdf : ContDiffOn ℝ r (fderiv ℝ H') U' := hH'.fderiv_of_isOpen hU' le_rfl
  have hcomp : ContDiffOn ℝ r (fun w ↦ (fderiv ℝ H' w).comp (inlQ E)) U' :=
    ((ContinuousLinearMap.compL ℝ E (ℝ × E × E × ℝ) ℝ).flip (inlQ E)).contDiff.comp_contDiffOn
      hdf
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hcomp

private theorem contDiffOn_gradP {r : ℕ∞} {H' : ℝ × E × E × ℝ → ℝ} {U' : Set (ℝ × E × E × ℝ)}
    (hU' : IsOpen U') (hH' : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) H' U') :
    ContDiffOn ℝ r (gradP H') U' := by
  have hdf : ContDiffOn ℝ r (fderiv ℝ H') U' := hH'.fderiv_of_isOpen hU' le_rfl
  have hcomp : ContDiffOn ℝ r (fun w ↦ (fderiv ℝ H' w).comp (inlP E)) U' :=
    ((ContinuousLinearMap.compL ℝ E (ℝ × E × E × ℝ) ℝ).flip (inlP E)).contDiff.comp_contDiffOn
      hdf
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hcomp

private theorem fderiv_H'_apply (H' : ℝ × E × E × ℝ → ℝ) (w : ℝ × E × E × ℝ)
    (ds : ℝ) (dq dp : E) (dz : ℝ) :
    fderiv ℝ H' w (ds, dq, dp, dz) =
      ds * partS H' w + ⟪gradQ H' w, dq⟫ + ⟪gradP H' w, dp⟫ + dz * partZ H' w := by
  have hsplit : (ds, dq, dp, dz) =
      ds • ((1 : ℝ), (0 : E), (0 : E), (0 : ℝ)) + inlQ E dq + inlP E dp +
        dz • ((0 : ℝ), (0 : E), (0 : E), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hq : ⟪gradQ H' w, dq⟫ = ((fderiv ℝ H' w).comp (inlQ E)) dq :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
  have hp : ⟪gradP H' w, dp⟫ = ((fderiv ℝ H' w).comp (inlP E)) dp :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
  rw [hq, hp]
  rfl

/-- Autonomous extended contact characteristic vector field on `ℝ × E × E × ℝ`:
`V(s, q, p, z) = (1, ∂_p H, -∂_x H - (∂_z H) • p, ⟨p, ∂_p H⟩ - H)`. -/
private def charVecField (H' : ℝ × E × E × ℝ → ℝ) (w : ℝ × E × E × ℝ) : ℝ × E × E × ℝ :=
  (1,
   gradP H' w,
   -gradQ H' w - partZ H' w • w.2.2.1,
   ⟪w.2.2.1, gradP H' w⟫ - H' w)

private theorem contDiffOn_charVecField {r : ℕ∞} {H' : ℝ × E × E × ℝ → ℝ}
    {U' : Set (ℝ × E × E × ℝ)} (hU' : IsOpen U')
    (hH' : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) H' U') :
    ContDiffOn ℝ r (charVecField H') U' := by
  have hP := contDiffOn_gradP hU' hH'
  have hQ := contDiffOn_gradQ hU' hH'
  have hZ := contDiffOn_partZ hU' hH'
  have hH'r : ContDiffOn ℝ r H' U' := hH'.of_le (by exact_mod_cast le_self_add)
  have hp : ContDiffOn ℝ r (fun w : ℝ × E × E × ℝ ↦ w.2.2.1) U' :=
    contDiff_snd.snd.fst.contDiffOn
  refine contDiffOn_const.prodMk (hP.prodMk ((hQ.neg.sub (hZ.smul hp)).prodMk ?_))
  exact (hp.inner (𝕜 := ℝ) hP).sub hH'r

end PartialDerivatives

section VariationalCalculus

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Differentiation under the integral sign for a `C^1` family `Ψ(t, y)` solving `∂_t Ψ = G`:
the spatial derivative `t ↦ fderiv ℝ (fun y' ↦ Ψ (t, y')) y` is differentiable in `t` with
derivative `fderiv ℝ (fun y' ↦ G (t, y')) y`. -/
private theorem hasDerivAt_fderiv_param [CompleteSpace Z] {U₀ : Set (ℝ × Y)} (hU₀ : IsOpen U₀)
    {Ψ G : ℝ × Y → Z} (hΨ : ContDiffOn ℝ 1 Ψ U₀) (hG : ContDiffOn ℝ 1 G U₀)
    (hODE : ∀ p ∈ U₀, HasDerivAt (fun t ↦ Ψ (t, p.2)) (G p) p.1)
    {t : ℝ} {y : Y} (hty : (t, y) ∈ U₀) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun y' ↦ Ψ (s, y')) y)
      (fderiv ℝ (fun y' ↦ G (t, y')) y) t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU₀ (t, y) hty
  have hsub : Metric.ball t δ ×ˢ Metric.ball y δ ⊆ U₀ := by
    intro p hp
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hp.1, hp.2⟩
  have hG_cont : ContinuousOn G U₀ := hG.continuousOn
  have hint_eq : ∀ s ∈ Metric.ball t δ, ∀ y' ∈ Metric.ball y δ,
      Ψ (s, y') - Ψ (t, y') = ∫ σ in t..s, G (σ, y') := by
    intro s hs y' hy'
    have huIcc : uIcc t s ⊆ Metric.ball t δ :=
      (convex_ball t δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) hs
    have hd : ∀ σ ∈ uIcc t s, HasDerivAt (fun r ↦ Ψ (r, y')) (G (σ, y')) σ :=
      fun σ hσ ↦ hODE (σ, y') (hsub ⟨huIcc hσ, hy'⟩)
    have hc : ContinuousOn (fun σ ↦ G (σ, y')) (uIcc t s) :=
      hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun σ hσ ↦ hsub ⟨huIcc hσ, hy'⟩)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable).symm
  have hfderiv_eq : ∀ s ∈ Metric.ball t δ,
      fderiv ℝ (fun y' ↦ Ψ (s, y')) y - fderiv ℝ (fun y' ↦ Ψ (t, y')) y =
        ∫ σ in t..s, fderiv ℝ (fun y' ↦ G (σ, y')) y := by
    intro s hs
    have huIcc : uIcc t s ⊆ Metric.ball t δ :=
      (convex_ball t δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) hs
    have hG_curried : ContDiffOn ℝ 1 (fun p : Y × ℝ ↦ G (p.2, p.1))
        (Metric.ball y δ ×ˢ uIcc t s) :=
      hG.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
        (fun p hp ↦ hsub ⟨huIcc hp.2, hp.1⟩)
    have h1 : HasFDerivAt (fun y' ↦ ∫ σ in t..s, G (σ, y'))
        (∫ σ in t..s, fderiv ℝ (fun y' ↦ G (σ, y')) y) y :=
      intervalIntegral.hasFDerivAt_integral_of_contDiffOn
        (Metric.ball_mem_nhds y hδ) hG_curried
    have hdΨs : DifferentiableAt ℝ (fun y' ↦ Ψ (s, y')) y :=
      ((hΨ.differentiableOn one_ne_zero (s, y)
        (hsub ⟨hs, Metric.mem_ball_self hδ⟩)).differentiableAt
        (hU₀.mem_nhds (hsub ⟨hs, Metric.mem_ball_self hδ⟩))).comp y
        ((differentiableAt_const s).prodMk differentiableAt_id)
    have hdΨt : DifferentiableAt ℝ (fun y' ↦ Ψ (t, y')) y :=
      ((hΨ.differentiableOn one_ne_zero (t, y) hty).differentiableAt
        (hU₀.mem_nhds hty)).comp y
        ((differentiableAt_const t).prodMk differentiableAt_id)
    have h2 : HasFDerivAt (fun y' ↦ Ψ (s, y') - Ψ (t, y'))
        (fderiv ℝ (fun y' ↦ Ψ (s, y')) y - fderiv ℝ (fun y' ↦ Ψ (t, y')) y) y :=
      hdΨs.hasFDerivAt.sub hdΨt.hasFDerivAt
    have hev : (fun y' ↦ Ψ (s, y') - Ψ (t, y')) =ᶠ[𝓝 y] (fun y' ↦ ∫ σ in t..s, G (σ, y')) :=
      eventually_of_mem (Metric.ball_mem_nhds y hδ) (fun y' hy' ↦ hint_eq s hs y' hy')
    exact (h2.congr_of_eventuallyEq hev.symm).unique h1
  have hG_fderiv_cont :
      ContinuousOn (fun σ ↦ fderiv ℝ (fun y' ↦ G (σ, y')) y) (Metric.ball t δ) := by
    have hdf : ContinuousOn (fderiv ℝ G) U₀ := hG.continuousOn_fderiv_of_isOpen hU₀ le_rfl
    have heq : EqOn (fun σ ↦ fderiv ℝ (fun y' ↦ G (σ, y')) y)
        (fun σ ↦ (fderiv ℝ G (σ, y)).comp (ContinuousLinearMap.inr ℝ ℝ Y)) (Metric.ball t δ) := by
      intro σ hσ
      have hdG : DifferentiableAt ℝ G (σ, y) :=
        (hG.differentiableOn one_ne_zero (σ, y)
          (hsub ⟨hσ, Metric.mem_ball_self hδ⟩)).differentiableAt
          (hU₀.mem_nhds (hsub ⟨hσ, Metric.mem_ball_self hδ⟩))
      exact (hdG.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) σ y)).fderiv
    refine ContinuousOn.congr ?_ heq
    exact (((ContinuousLinearMap.compL ℝ Y (ℝ × Y) Z).flip
      (ContinuousLinearMap.inr ℝ ℝ Y)).continuous.comp_continuousOn
      (hdf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun σ hσ ↦ hsub ⟨hσ, Metric.mem_ball_self hδ⟩)))
  have hFTC : HasDerivAt (fun s ↦ ∫ σ in t..s, fderiv ℝ (fun y' ↦ G (σ, y')) y)
      (fderiv ℝ (fun y' ↦ G (t, y')) y) t := by
    have hnb : Metric.ball t δ ∈ 𝓝 t := Metric.ball_mem_nhds t hδ
    have hmeas : StronglyMeasurableAtFilter
        (fun σ ↦ fderiv ℝ (fun y' ↦ G (σ, y')) y) (𝓝 t) MeasureTheory.volume :=
      (hG_fderiv_cont.stronglyMeasurableAtFilter_nhdsWithin
        Metric.isOpen_ball.measurableSet t).filter_mono (nhdsWithin_eq_nhds.mpr hnb).ge
    exact intervalIntegral.integral_hasDerivAt_right
      ((hG_fderiv_cont.mono (by simpa using hδ)).intervalIntegrable)
      hmeas (hG_fderiv_cont.continuousAt hnb)
  have hshift := hFTC.const_add (fderiv ℝ (fun y' ↦ Ψ (t, y')) y)
  refine hshift.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  rw [← hfderiv_eq s hs]
  abel

end VariationalCalculus

section ContactIdentityAndGronwall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Contact differential `1`-form defect `Δ(t, y) = ∂_y z(t, y) - ⟨p(t, y), ∂_y q(t, y)(·)⟩`
along the characteristic family `Ψ(t, y) = (s(t, y), q(t, y), p(t, y), z(t, y))`. -/
private def contactDefect (Ψ : ℝ × E → ℝ × E × E × ℝ) (t : ℝ) (y : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun y' ↦ (Ψ (t, y')).2.2.2) y -
    ((InnerProductSpace.toDual ℝ E) (Ψ (t, y)).2.2.1).comp
      (fderiv ℝ (fun y' ↦ (Ψ (t, y')).2.1) y)

private theorem contactDefect_apply (Ψ : ℝ × E → ℝ × E × E × ℝ) (t : ℝ) (y v : E) :
    contactDefect Ψ t y v =
      fderiv ℝ (fun y' ↦ (Ψ (t, y')).2.2.2) y v -
        ⟪(Ψ (t, y)).2.2.1, fderiv ℝ (fun y' ↦ (Ψ (t, y')).2.1) y v⟫ := by
  simp [contactDefect, InnerProductSpace.toDual_apply_apply]

/-- Along characteristics of `charVecField H'`, the defect `Δ(t, y)` satisfies the homogeneous
linear ODE `∂_t Δ(t, y) = -(∂_z H'(Ψ(t, y))) • Δ(t, y)`. -/
private theorem hasDerivAt_contactDefect {r : ℕ∞} (hr : 1 ≤ r)
    {H' : ℝ × E × E × ℝ → ℝ} {U' : Set (ℝ × E × E × ℝ)} (hU' : IsOpen U')
    (hH' : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) H' U')
    {Ψ : ℝ × E → ℝ × E × E × ℝ} {B : Set (ℝ × E)} (hB : IsOpen B)
    (hΨ : ContDiffOn ℝ r Ψ B) (hΨU' : MapsTo Ψ B U')
    (hsChar : ∀ p ∈ B, (Ψ p).1 = p.1)
    (hODE : ∀ p ∈ B, HasDerivAt (fun t ↦ Ψ (t, p.2)) (charVecField H' (Ψ p)) p.1)
    {t : ℝ} {y : E} (hty : (t, y) ∈ B) :
    HasDerivAt (fun s ↦ contactDefect Ψ s y)
      (-(partZ H' (Ψ (t, y))) • contactDefect Ψ t y) t := by
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast hr
  have hΨ1 : ContDiffOn ℝ 1 Ψ B := hΨ.of_le hr1
  have hV : ContDiffOn ℝ 1 (charVecField H') U' := (contDiffOn_charVecField hU' hH').of_le hr1
  have hG : ContDiffOn ℝ 1 (fun p ↦ charVecField H' (Ψ p)) B := hV.comp hΨ1 hΨU'
  have hvar := hasDerivAt_fderiv_param hB hΨ1 hG hODE hty
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hB (t, y) hty
  have hsub : Metric.ball t δ ×ˢ Metric.ball y δ ⊆ B := by
    intro p hp
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hp.1, hp.2⟩
  have hΨ_diff : DifferentiableAt ℝ (fun y' ↦ Ψ (t, y')) y :=
    ((hΨ1.differentiableOn one_ne_zero (t, y) hty).differentiableAt (hB.mem_nhds hty)).comp y
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hH'_diff : DifferentiableAt ℝ H' (Ψ (t, y)) :=
    ((hH'.of_le (hr1.trans (by exact_mod_cast le_self_add))).differentiableOn one_ne_zero
      (Ψ (t, y)) (hΨU' hty)).differentiableAt (hU'.mem_nhds (hΨU' hty))
  have hP_diff : DifferentiableAt ℝ (gradP H') (Ψ (t, y)) :=
    ((contDiffOn_gradP hU' hH').of_le hr1 |>.differentiableOn one_ne_zero
      (Ψ (t, y)) (hΨU' hty)).differentiableAt (hU'.mem_nhds (hΨU' hty))
  have hp_diff : DifferentiableAt ℝ (fun y' ↦ (Ψ (t, y')).2.2.1) y :=
    (projP E).differentiableAt.comp y hΨ_diff
  have hp_t : HasDerivAt (fun s ↦ (Ψ (s, y)).2.2.1)
      (-gradQ H' (Ψ (t, y)) - partZ H' (Ψ (t, y)) • (Ψ (t, y)).2.2.1) t :=
    (projP E).hasFDerivAt.comp_hasDerivAt t (hODE (t, y) hty)
  have hpt (v : E) :
      HasDerivAt (fun s ↦ contactDefect Ψ s y v)
        (-(partZ H' (Ψ (t, y))) * contactDefect Ψ t y v) t := by
    have hvar_v :=
      (ContinuousLinearMap.apply ℝ (ℝ × E × E × ℝ) v).hasFDerivAt.comp_hasDerivAt t hvar
    have hdz_aux : HasDerivAt (fun s ↦ fderiv ℝ (fun y' ↦ (Ψ (s, y')).2.2.2) y v)
        (projZ E (fderiv ℝ (fun y' ↦ charVecField H' (Ψ (t, y'))) y v)) t := by
      have h1 := (projZ E).hasFDerivAt.comp_hasDerivAt t hvar_v
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
      have hds : DifferentiableAt ℝ (fun y' ↦ Ψ (s, y')) y :=
        ((hΨ1.differentiableOn one_ne_zero (s, y)
          (hsub ⟨hs, Metric.mem_ball_self hδ⟩)).differentiableAt
          (hB.mem_nhds (hsub ⟨hs, Metric.mem_ball_self hδ⟩))).comp y
          ((differentiableAt_const s).prodMk differentiableAt_id)
      have heq := ((projZ E).hasFDerivAt.comp y hds.hasFDerivAt).fderiv
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) heq
    have hdq_aux : HasDerivAt (fun s ↦ fderiv ℝ (fun y' ↦ (Ψ (s, y')).2.1) y v)
        (projQ E (fderiv ℝ (fun y' ↦ charVecField H' (Ψ (t, y'))) y v)) t := by
      have h1 := (projQ E).hasFDerivAt.comp_hasDerivAt t hvar_v
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
      have hds : DifferentiableAt ℝ (fun y' ↦ Ψ (s, y')) y :=
        ((hΨ1.differentiableOn one_ne_zero (s, y)
          (hsub ⟨hs, Metric.mem_ball_self hδ⟩)).differentiableAt
          (hB.mem_nhds (hsub ⟨hs, Metric.mem_ball_self hδ⟩))).comp y
          ((differentiableAt_const s).prodMk differentiableAt_id)
      have heq := ((projQ E).hasFDerivAt.comp y hds.hasFDerivAt).fderiv
      exact congrArg (fun L : E →L[ℝ] E ↦ L v) heq
    set dw := fderiv ℝ (fun y' ↦ Ψ (t, y')) y v
    have hdw1 : dw.1 = 0 := by
      have hev : (fun y' ↦ (Ψ (t, y')).1) =ᶠ[𝓝 y] fun _ ↦ t :=
        eventually_of_mem (Metric.ball_mem_nhds y hδ) fun y' hy' ↦
          hsChar (t, y') (hsub ⟨Metric.mem_ball_self hδ, hy'⟩)
      have hfst := (ContinuousLinearMap.fst ℝ ℝ (E × E × ℝ)).hasFDerivAt.comp y hΨ_diff.hasFDerivAt
      have heq := (hfst.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const (𝕜 := ℝ) t y)
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) heq
    have hG_diff : HasFDerivAt (fun y' ↦ charVecField H' (Ψ (t, y')))
        ((fderiv ℝ (charVecField H') (Ψ (t, y))).comp (fderiv ℝ (fun y' ↦ Ψ (t, y')) y)) y := by
      have hV' := (hV.differentiableOn one_ne_zero (Ψ (t, y)) (hΨU' hty)).differentiableAt
        (hU'.mem_nhds (hΨU' hty))
      exact hV'.hasFDerivAt.comp y hΨ_diff.hasFDerivAt
    have hGq : projQ E (fderiv ℝ (fun y' ↦ charVecField H' (Ψ (t, y'))) y v) =
        fderiv ℝ (gradP H') (Ψ (t, y)) dw := by
      have h1 : HasFDerivAt (fun y' ↦ (charVecField H' (Ψ (t, y'))).2.1)
          ((fderiv ℝ (gradP H') (Ψ (t, y))).comp (fderiv ℝ (fun y' ↦ Ψ (t, y')) y)) y := by
        simpa [Function.comp_def, charVecField] using hP_diff.hasFDerivAt.comp y hΨ_diff.hasFDerivAt
      have h2 : HasFDerivAt (fun y' ↦ (charVecField H' (Ψ (t, y'))).2.1)
          ((projQ E).comp (fderiv ℝ (fun y' ↦ charVecField H' (Ψ (t, y'))) y)) y := by
        rw [hG_diff.fderiv]
        simpa [Function.comp_def] using (projQ E).hasFDerivAt.comp y hG_diff
      exact congrArg (fun L : E →L[ℝ] E ↦ L v) (h2.unique h1)
    have hGz : projZ E (fderiv ℝ (fun y' ↦ charVecField H' (Ψ (t, y'))) y v) =
        ⟪fderiv ℝ (fun y' ↦ (Ψ (t, y')).2.2.1) y v, gradP H' (Ψ (t, y))⟫ +
          ⟪(Ψ (t, y)).2.2.1, fderiv ℝ (gradP H') (Ψ (t, y)) dw⟫ -
          fderiv ℝ H' (Ψ (t, y)) dw := by
      have hcompP : HasFDerivAt (fun y' ↦ gradP H' (Ψ (t, y')))
          ((fderiv ℝ (gradP H') (Ψ (t, y))).comp (fderiv ℝ (fun y' ↦ Ψ (t, y')) y)) y := by
        simpa [Function.comp_def] using hP_diff.hasFDerivAt.comp y hΨ_diff.hasFDerivAt
      have hcompH : HasFDerivAt (fun y' ↦ H' (Ψ (t, y')))
          ((fderiv ℝ H' (Ψ (t, y))).comp (fderiv ℝ (fun y' ↦ Ψ (t, y')) y)) y := by
        simpa [Function.comp_def] using hH'_diff.hasFDerivAt.comp y hΨ_diff.hasFDerivAt
      have h1 : HasFDerivAt (fun y' ↦ (charVecField H' (Ψ (t, y'))).2.2.2)
          ((fderivInnerCLM ℝ ((Ψ (t, y)).2.2.1, gradP H' (Ψ (t, y)))).comp
              ((fderiv ℝ (fun y' ↦ (Ψ (t, y')).2.2.1) y).prod
                ((fderiv ℝ (gradP H') (Ψ (t, y))).comp (fderiv ℝ (fun y' ↦ Ψ (t, y')) y))) -
            (fderiv ℝ H' (Ψ (t, y))).comp (fderiv ℝ (fun y' ↦ Ψ (t, y')) y)) y :=
        (hp_diff.hasFDerivAt.inner (𝕜 := ℝ) hcompP).sub hcompH
      have h2 : HasFDerivAt (fun y' ↦ (charVecField H' (Ψ (t, y'))).2.2.2)
          ((projZ E).comp (fderiv ℝ (fun y' ↦ charVecField H' (Ψ (t, y'))) y)) y := by
        rw [hG_diff.fderiv]
        simpa [Function.comp_def] using (projZ E).hasFDerivAt.comp y hG_diff
      have heq := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (h2.unique h1)
      simp only [ContinuousLinearMap.comp_apply, projZ_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, sub_apply] at heq
      change ((fderiv ℝ (fun y' ↦ charVecField H' (Ψ (t, y'))) y) v).2.2.2 = _
      rw [heq, real_inner_comm (gradP H' (Ψ (t, y)))]
      ring
    have hinner_t : HasDerivAt
        (fun s ↦ ⟪(Ψ (s, y)).2.2.1, fderiv ℝ (fun y' ↦ (Ψ (s, y')).2.1) y v⟫)
        (⟪-gradQ H' (Ψ (t, y)) - partZ H' (Ψ (t, y)) • (Ψ (t, y)).2.2.1,
            fderiv ℝ (fun y' ↦ (Ψ (t, y')).2.1) y v⟫ +
          ⟪(Ψ (t, y)).2.2.1, fderiv ℝ (gradP H') (Ψ (t, y)) dw⟫) t := by
      rw [← hGq, add_comm]
      exact hp_t.inner (𝕜 := ℝ) hdq_aux
    have hcomb := hdz_aux.sub hinner_t
    have hev_def : (fun s ↦ contactDefect Ψ s y v) =
        fun s ↦ fderiv ℝ (fun y' ↦ (Ψ (s, y')).2.2.2) y v -
          ⟪(Ψ (s, y)).2.2.1, fderiv ℝ (fun y' ↦ (Ψ (s, y')).2.1) y v⟫ :=
      funext fun s ↦ contactDefect_apply Ψ s y v
    rw [hev_def]
    refine hcomb.congr_deriv ?_
    rw [hGz]
    have hdw_eq : dw = (0, dw.2.1, dw.2.2.1, dw.2.2.2) := by
      ext <;> simp [hdw1]
    have hHdw : fderiv ℝ H' (Ψ (t, y)) dw =
        ⟪gradQ H' (Ψ (t, y)), dw.2.1⟫ + ⟪gradP H' (Ψ (t, y)), dw.2.2.1⟫ +
          dw.2.2.2 * partZ H' (Ψ (t, y)) := by
      conv_lhs => rw [hdw_eq]
      rw [fderiv_H'_apply]
      ring
    have hdw_q : dw.2.1 = fderiv ℝ (fun y' ↦ (Ψ (t, y')).2.1) y v :=
      congrArg (fun L : E →L[ℝ] E ↦ L v)
        (((projQ E).hasFDerivAt.comp y hΨ_diff.hasFDerivAt).fderiv).symm
    have hdw_p : dw.2.2.1 = fderiv ℝ (fun y' ↦ (Ψ (t, y')).2.2.1) y v :=
      congrArg (fun L : E →L[ℝ] E ↦ L v)
        (((projP E).hasFDerivAt.comp y hΨ_diff.hasFDerivAt).fderiv).symm
    have hdw_z : dw.2.2.2 = fderiv ℝ (fun y' ↦ (Ψ (t, y')).2.2.2) y v :=
      congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
        (((projZ E).hasFDerivAt.comp y hΨ_diff.hasFDerivAt).fderiv).symm
    rw [hHdw, hdw_q, hdw_p, hdw_z, contactDefect_apply, inner_sub_left, inner_neg_left,
      inner_smul_left, conj_trivial, real_inner_comm (gradP H' (Ψ (t, y)))]
    ring
  -- Lift pointwise `HasDerivAt` on basis vectors to operator-valued `HasDerivAt`.
  let b := Module.finBasis ℝ E
  let basisAtom (i : Fin (Module.finrank ℝ E)) : ℝ →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.smulRightL ℝ E ℝ) (b.coord i).toContinuousLinearMap
  have hbasisAtom_apply (i : Fin (Module.finrank ℝ E)) (c : ℝ) (v : E) :
      basisAtom i c v = b.coord i v * c := by
    change ((b.coord i).toContinuousLinearMap.smulRight c) v = _
    simp [smul_eq_mul]
  have hrecon (L : E →L[ℝ] ℝ) : L = ∑ i, basisAtom i (L (b i)) := by
    ext v
    rw [sum_apply]
    simp_rw [hbasisAtom_apply]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, b.coord_apply, smul_eq_mul, mul_comm]
  have hsum : HasDerivAt
      (fun s ↦ ∑ i, basisAtom i (contactDefect Ψ s y (b i)))
      (∑ i, basisAtom i (-(partZ H' (Ψ (t, y))) * contactDefect Ψ t y (b i))) t := by
    have h0 := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (basisAtom i).hasFDerivAt.comp_hasDerivAt t (hpt (b i))
    have hfun : (∑ i, ⇑(basisAtom i) ∘ fun s ↦ contactDefect Ψ s y (b i)) =
        fun s ↦ ∑ i, basisAtom i (contactDefect Ψ s y (b i)) := by
      ext s
      simp
    rwa [hfun] at h0
  have hleft : (fun s ↦ ∑ i, basisAtom i (contactDefect Ψ s y (b i))) =
      fun s ↦ contactDefect Ψ s y :=
    funext fun s ↦ (hrecon (contactDefect Ψ s y)).symm
  have hright : (∑ i, basisAtom i (-(partZ H' (Ψ (t, y))) * contactDefect Ψ t y (b i))) =
      -(partZ H' (Ψ (t, y))) • contactDefect Ψ t y := by
    simp_rw [← smul_eq_mul, map_smul, ← Finset.smul_sum, ← hrecon]
  rwa [hleft, hright] at hsum

/-- By Grönwall's inequality, `contactDefect Ψ t y = 0` on any product of balls around `(t₀, x₀)`
where `contactDefect Ψ t₀ y = 0` and `partZ H' ∘ Ψ` is bounded. -/
private theorem contactDefect_eq_zero {r : ℕ∞} (hr : 1 ≤ r)
    {H' : ℝ × E × E × ℝ → ℝ} {U' : Set (ℝ × E × E × ℝ)} (hU' : IsOpen U')
    (hH' : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) H' U')
    {Ψ : ℝ × E → ℝ × E × E × ℝ} {t₀ : ℝ} {x₀ : E} {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (_hδ₂ : 0 < δ₂)
    (hΨ : ContDiffOn ℝ r Ψ (Metric.ball t₀ δ₁ ×ˢ Metric.ball x₀ δ₂))
    (hΨU' : MapsTo Ψ (Metric.ball t₀ δ₁ ×ˢ Metric.ball x₀ δ₂) U')
    (hsChar : ∀ p ∈ Metric.ball t₀ δ₁ ×ˢ Metric.ball x₀ δ₂, (Ψ p).1 = p.1)
    (hODE : ∀ p ∈ Metric.ball t₀ δ₁ ×ˢ Metric.ball x₀ δ₂,
      HasDerivAt (fun t ↦ Ψ (t, p.2)) (charVecField H' (Ψ p)) p.1)
    (hinit : ∀ y ∈ Metric.ball x₀ δ₂, contactDefect Ψ t₀ y = 0)
    {K : ℝ} (hK : ∀ p ∈ Metric.ball t₀ δ₁ ×ˢ Metric.ball x₀ δ₂, ‖partZ H' (Ψ p)‖ ≤ K)
    {t : ℝ} {y : E} (ht : t ∈ Metric.ball t₀ δ₁) (hy : y ∈ Metric.ball x₀ δ₂) :
    contactDefect Ψ t y = 0 := by
  let B := Metric.ball t₀ δ₁ ×ˢ Metric.ball x₀ δ₂
  have hB : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hIcc : Icc (min t₀ t) (max t₀ t) ⊆ Metric.ball t₀ δ₁ :=
    (convex_ball t₀ δ₁).ordConnected.uIcc_subset (Metric.mem_ball_self hδ₁) ht
  refine TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (f := fun s ↦ contactDefect Ψ s y)
    (f' := fun s ↦ -(partZ H' (Ψ (s, y))) • contactDefect Ψ s y) (K := K)
    (fun s hs ↦ (hasDerivAt_contactDefect hr hU' hH' hB hΨ hΨU' hsChar hODE
      ⟨hIcc hs, hy⟩).hasDerivWithinAt)
    (fun s hs ↦ ?_)
    ⟨min_le_left t₀ t, le_max_left t₀ t⟩ (hinit y hy)
    t ⟨min_le_right t₀ t, le_max_right t₀ t⟩
  rw [norm_smul, norm_neg]
  exact mul_le_mul_of_nonneg_right (hK (s, y) ⟨hIcc hs, hy⟩) (norm_nonneg _)

end ContactIdentityAndGronwall

section LocalInverseAndSolver

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Shear continuous linear equivalence `(dt, dy) ↦ (dt, dt • v₀ + dy)` on `ℝ × E`. -/
private def shearEquiv (v₀ : E) : (ℝ × E) ≃L[ℝ] (ℝ × E) where
  toFun p := (p.1, p.1 • v₀ + p.2)
  invFun p := (p.1, p.2 - p.1 • v₀)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by
    apply Prod.ext <;> simp [add_smul]
    abel
  map_smul' c p := by
    apply Prod.ext <;> simp [smul_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
private theorem shearEquiv_apply (v₀ : E) (p : ℝ × E) :
    shearEquiv v₀ p = (p.1, p.1 • v₀ + p.2) := rfl

variable [FiniteDimensional ℝ E]

/-- Local method-of-characteristics solver for contact Hamilton--Jacobi equations on a
finite-dimensional real inner product space `E`. -/
private theorem exists_contDiffAt_contactHamiltonJacobi_inner {r : ℕ∞} (hr : 1 ≤ r)
    {H : ℝ × E × ℝ × E → ℝ} {U : Set (ℝ × E × ℝ × E)} {t₀ : ℝ} {x₀ : E}
    (hU : IsOpen U) (h0 : (t₀, x₀, 0, 0) ∈ U)
    (hH : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) H U) :
    ∃ (W : Set (ℝ × E)) (χ : ℝ × E → ℝ),
      IsOpen W ∧ (t₀, x₀) ∈ W ∧
      ContDiffOn ℝ r χ W ∧
      ContDiffOn ℝ r (fun p ↦ fderiv ℝ (fun x ↦ χ (p.1, x)) p.2) W ∧
      (∀ t x, (t, x) ∈ W →
        (t, x, χ (t, x), (InnerProductSpace.toDual ℝ E).symm
          (fderiv ℝ (fun y ↦ χ (t, y)) x)) ∈ U ∧
        deriv (fun s ↦ χ (s, x)) t +
          H (t, x, χ (t, x), (InnerProductSpace.toDual ℝ E).symm
            (fderiv ℝ (fun y ↦ χ (t, y)) x)) = 0) ∧
      ∀ x, (t₀, x) ∈ W → χ (t₀, x) = 0 := by
  let U' : Set (ℝ × E × E × ℝ) := permH ⁻¹' U
  have hU' : IsOpen U' := hU.preimage contDiff_permH.continuous
  let w₀ : ℝ × E × E × ℝ := (t₀, x₀, 0, 0)
  have hw₀ : w₀ ∈ U' := h0
  let H' : ℝ × E × E × ℝ → ℝ := H ∘ permH
  have hH' : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) H' U' :=
    hH.comp (contDiff_permH.of_le le_top).contDiffOn (fun _ hw ↦ hw)
  have hr0 : (r : WithTop ℕ∞) ≠ 0 := by
    have : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast hr
    exact (lt_of_lt_of_le zero_lt_one this).ne'
  obtain ⟨m, hm⟩ : ∃ m : ℕ∞, r = m + 1 := ⟨r - 1, (tsub_add_cancel_of_le hr).symm⟩
  have hV : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) (charVecField H') U' := by
    have h := contDiffOn_charVecField hU' hH'
    rw [hm] at h
    exact_mod_cast h
  obtain ⟨g, K_lip, hg_smooth, hg_lip, hgw⟩ :=
    hV.exists_lipschitzWith_contDiff_eventuallyEq_of_finiteDimensional (hU'.mem_nhds hw₀)
  obtain ⟨S, hSg, hSo, hw₀S⟩ := _root_.mem_nhds_iff.mp hgw
  let Φ := ODE.globalSolution g hg_lip
  have hΦ_glob : ContDiff ℝ r (fun p : (ℝ × E × E × ℝ) × ℝ ↦ Φ p.1 p.2) := by
    rw [hm]
    exact_mod_cast ODE.contDiff_globalSolution g hg_lip hg_smooth
  let Ψ : ℝ × E → ℝ × E × E × ℝ := fun p ↦ Φ (t₀, p.2, 0, 0) (p.1 - t₀)
  have hΨ_glob : ContDiff ℝ r Ψ := by
    have harg : ContDiff ℝ r (fun p : ℝ × E ↦ ((t₀, p.2, (0 : E), (0 : ℝ)), p.1 - t₀)) := by
      fun_prop
    exact hΦ_glob.comp harg
  have hψ0 : Ψ (t₀, x₀) = w₀ := by simp [Ψ, w₀, Φ, ODE.globalSolution_zero]
  have hpartZ_cont : ContinuousAt (fun p ↦ partZ H' (Ψ p)) (t₀, x₀) := by
    have hz : ContDiffAt ℝ r (partZ H') (Ψ (t₀, x₀)) := by
      rw [hψ0]
      exact (contDiffOn_partZ hU' hH').contDiffAt (hU'.mem_nhds hw₀)
    exact hz.continuousAt.comp hΨ_glob.continuous.continuousAt
  have hev_all : ∀ᶠ p in 𝓝 (t₀, x₀),
      Ψ p ∈ U' ∧ Ψ p ∈ S ∧
        ‖partZ H' (Ψ p)‖ ≤ ‖partZ H' (Ψ (t₀, x₀))‖ + 1 := by
    refine (hΨ_glob.continuous.continuousAt.eventually (hU'.mem_nhds (by rwa [hψ0]))).and ?_
    refine (hΨ_glob.continuous.continuousAt.eventually (hSo.mem_nhds (by rwa [hψ0]))).and ?_
    exact hpartZ_cont.eventually (Metric.closedBall_mem_nhds _ zero_lt_one) |>.mono fun p hp ↦ by
      dsimp only at hp
      rw [dist_eq_norm] at hp
      linarith [norm_sub_norm_le (partZ H' (Ψ p)) (partZ H' (Ψ (t₀, x₀)))]
  obtain ⟨⟨δ₁, δ₂⟩, ⟨hδ₁, hδ₂⟩, hB_prop⟩ :=
    (Metric.nhds_basis_ball.prod_nhds Metric.nhds_basis_ball).eventually_iff.mp hev_all
  let B := Metric.ball t₀ δ₁ ×ˢ Metric.ball x₀ δ₂
  have hB_open : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have h0B : (t₀, x₀) ∈ B := ⟨Metric.mem_ball_self hδ₁, Metric.mem_ball_self hδ₂⟩
  have hΨ_on : ContDiffOn ℝ r Ψ B := hΨ_glob.contDiffOn
  have hΨU' : MapsTo Ψ B U' := fun p hp ↦ (hB_prop hp).1
  have hΨ_ode : ∀ p ∈ B, HasDerivAt (fun s ↦ Ψ (s, p.2)) (charVecField H' (Ψ p)) p.1 := by
    intro p hp
    have hsub_t : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 p.1 := by
      simpa using (hasDerivAt_id p.1).sub_const t₀
    have hd0 :=
      (ODE.hasDerivAt_globalSolution g hg_lip (t₀, p.2, 0, 0)
        (p.1 - t₀)).hasFDerivAt.comp_hasDerivAt p.1 hsub_t
    have hd : HasDerivAt (fun s ↦ Φ (t₀, p.2, 0, 0) (s - t₀))
        (g (Φ (t₀, p.2, 0, 0) (p.1 - t₀))) p.1 := by
      simpa [Function.comp_def] using hd0
    have hgp : g (Ψ p) = charVecField H' (Ψ p) := hSg (hB_prop hp).2.1
    simpa [Ψ, hgp] using hd
  have hsChar : ∀ p ∈ B, (Ψ p).1 = p.1 := by
    intro p hp
    have huIcc : Icc (min t₀ p.1) (max t₀ p.1) ⊆ Metric.ball t₀ δ₁ :=
      (convex_ball t₀ δ₁).ordConnected.uIcc_subset (Metric.mem_ball_self hδ₁) hp.1
    have hconst : ∀ s ∈ Icc (min t₀ p.1) (max t₀ p.1),
        HasDerivAt (fun r ↦ (Ψ (r, p.2)).1 - r) 0 s := by
      intro s hs
      have h1 : HasDerivAt (fun r ↦ (Ψ (r, p.2)).1) 1 s :=
        (ContinuousLinearMap.fst ℝ ℝ (E × E × ℝ)).hasFDerivAt.comp_hasDerivAt s
          (hΨ_ode (s, p.2) ⟨huIcc hs, hp.2⟩)
      have h2 : HasDerivAt (fun r ↦ (Ψ (r, p.2)).1 - r) (1 - 1) s :=
        h1.sub (hasDerivAt_id s)
      simpa using h2
    have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      (f := fun s ↦ (Ψ (s, p.2)).1 - s) (f' := fun _ ↦ (0 : ℝ)) (K := 0)
      (fun s hs ↦ (hconst s hs).hasDerivWithinAt)
      (fun _ _ ↦ by simp)
      ⟨min_le_left t₀ p.1, le_max_left t₀ p.1⟩
      (by simp [Ψ, Φ, ODE.globalSolution_zero])
      p.1 ⟨min_le_right t₀ p.1, le_max_right t₀ p.1⟩
    linarith
  have hinit : ∀ y ∈ Metric.ball x₀ δ₂, contactDefect Ψ t₀ y = 0 := by
    intro y _
    ext v
    have hq : (fun y' ↦ (Ψ (t₀, y')).2.1) = id :=
      funext fun y' ↦ by simp [Ψ, Φ, ODE.globalSolution_zero]
    have hz : (fun y' ↦ (Ψ (t₀, y')).2.2.2) = fun _ ↦ (0 : ℝ) :=
      funext fun y' ↦ by simp [Ψ, Φ, ODE.globalSolution_zero]
    have hp0 : (Ψ (t₀, y)).2.2.1 = 0 := by simp [Ψ, Φ, ODE.globalSolution_zero]
    rw [contactDefect_apply, hz, hp0, inner_zero_left, sub_zero]
    simp
  have hΔ_zero : ∀ p ∈ B, contactDefect Ψ p.1 p.2 = 0 := fun p hp ↦
    contactDefect_eq_zero hr hU' hH' hδ₁ hδ₂ hΨ_on hΨU' hsChar hΨ_ode hinit
      (fun q hq ↦ (hB_prop hq).2.2) hp.1 hp.2
  -- Invert `F(t, y) = (t, (Ψ (t, y)).2.1)` near `(t₀, x₀)`.
  let F : ℝ × E → ℝ × E := fun p ↦ (p.1, (Ψ p).2.1)
  have hF_on : ContDiffOn ℝ r F B :=
    contDiff_fst.contDiffOn.prodMk ((projQ E).contDiff.comp_contDiffOn hΨ_on)
  have hF0 : F (t₀, x₀) = (t₀, x₀) := by simp [F, Ψ, Φ, ODE.globalSolution_zero]
  let v₀ : E := gradP H' w₀
  have hF_deriv : HasFDerivAt F (shearEquiv v₀ : (ℝ × E) →L[ℝ] (ℝ × E)) (t₀, x₀) := by
    have hΨ_diff0 : DifferentiableAt ℝ Ψ (t₀, x₀) := hΨ_glob.differentiable hr0 (t₀, x₀)
    have hq_diff0 : DifferentiableAt ℝ (fun p : ℝ × E ↦ (Ψ p).2.1) (t₀, x₀) :=
      (projQ E).differentiableAt.comp (t₀, x₀) hΨ_diff0
    have hqt : HasDerivAt (fun s ↦ (Ψ (s, x₀)).2.1) v₀ t₀ := by
      have h0 := (projQ E).hasFDerivAt.comp_hasDerivAt t₀ (hΨ_ode (t₀, x₀) h0B)
      simpa [Function.comp_def, charVecField, v₀, hψ0] using h0
    have hqy : HasFDerivAt (fun y ↦ (Ψ (t₀, y)).2.1) (ContinuousLinearMap.id ℝ E) x₀ := by
      have heq : (fun y ↦ (Ψ (t₀, y)).2.1) = id :=
        funext fun y ↦ by simp [Ψ, Φ, ODE.globalSolution_zero]
      rw [heq]
      exact hasFDerivAt_id x₀
    have hq_fderiv : fderiv ℝ (fun p : ℝ × E ↦ (Ψ p).2.1) (t₀, x₀) =
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight v₀ + ContinuousLinearMap.snd ℝ ℝ E := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rcases x with ⟨dt, dy⟩
      have hsplit : (dt, dy) = dt • ((1 : ℝ), (0 : E)) + ((0 : ℝ), dy) := by ext <;> simp
      rw [hsplit, map_add, map_smul]
      have h1_deriv := hq_diff0.hasFDerivAt.comp_hasDerivAt t₀
        (((hasDerivAt_id t₀).hasFDerivAt.prodMk
          (hasDerivAt_const t₀ x₀).hasFDerivAt).hasDerivAt)
      have h1 : fderiv ℝ (fun p : ℝ × E ↦ (Ψ p).2.1) (t₀, x₀) (1, 0) = v₀ := by
        simpa using h1_deriv.unique (by simpa [Function.comp_def] using hqt)
      have h2 : fderiv ℝ (fun p : ℝ × E ↦ (Ψ p).2.1) (t₀, x₀) (0, dy) = dy :=
        congrArg (fun L : E →L[ℝ] E ↦ L dy)
          ((hq_diff0.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) t₀ x₀)).unique hqy)
      rw [h1, h2]
      simp
    refine (hasFDerivAt_fst.prodMk (hq_fderiv ▸ hq_diff0.hasFDerivAt)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rcases x with ⟨dt, dy⟩
    simp [shearEquiv]
  obtain ⟨Θ, hΘ_coe, h0Θ, hΘ_sub, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hF_on hB_open h0B
      (by exact_mod_cast hr) hF_deriv.fderiv.symm
  let W : Set (ℝ × E) := Θ.target
  have hW_open : IsOpen W := Θ.open_target
  have h0W : (t₀, x₀) ∈ W := by
    rw [← hF0, ← hΘ_coe]
    exact Θ.map_source h0Θ
  let Y : ℝ → E → E := fun t x ↦ (Θ.symm (t, x)).2
  have hΘ_symm_fst : ∀ p ∈ W, (Θ.symm p).1 = p.1 := by
    intro p hp
    have h := Θ.right_inv hp
    rw [hΘ_coe] at h
    change (F (Θ.symm p)).1 = p.1
    rw [h]
  have hqY : ∀ p ∈ W, (Ψ (p.1, Y p.1 p.2)).2.1 = p.2 := by
    intro p hp
    have h := Θ.right_inv hp
    rw [hΘ_coe] at h
    have hsymm : Θ.symm p = (p.1, Y p.1 p.2) := Prod.ext (hΘ_symm_fst p hp) rfl
    rw [hsymm] at h
    exact congrArg Prod.snd h
  have hY_mem : ∀ p ∈ W, (p.1, Y p.1 p.2) ∈ B := by
    intro p hp
    have hsymm : Θ.symm p = (p.1, Y p.1 p.2) := Prod.ext (hΘ_symm_fst p hp) rfl
    rw [← hsymm]
    exact hΘ_sub (Θ.map_target hp)
  let χ : ℝ × E → ℝ := fun p ↦ (Ψ (p.1, Y p.1 p.2)).2.2.2
  have hχ_eq_comp : EqOn χ ((fun q : ℝ × E × E × ℝ ↦ q.2.2.2) ∘ Ψ ∘ Θ.symm) W := by
    intro p hp
    have hsymm : Θ.symm p = (p.1, Y p.1 p.2) := Prod.ext (hΘ_symm_fst p hp) rfl
    simp [χ, hsymm]
  have hχ_on : ContDiffOn ℝ r χ W := by
    have hcomp : ContDiffOn ℝ r ((fun q : ℝ × E × E × ℝ ↦ q.2.2.2) ∘ Ψ ∘ Θ.symm) W :=
      (projZ E).contDiff.comp_contDiffOn
        (hΨ_on.comp hΘ_symm (fun p hp ↦ hΘ_sub (Θ.map_target hp)))
    exact hcomp.congr hχ_eq_comp
  have hgrad_eq : ∀ p ∈ W,
      fderiv ℝ (fun x ↦ χ (p.1, x)) p.2 =
        (InnerProductSpace.toDual ℝ E) (Ψ (p.1, Y p.1 p.2)).2.2.1 := by
    intro p hp
    have hpB := hY_mem p hp
    have hΔ := hΔ_zero (p.1, Y p.1 p.2) hpB
    have hY_at : ContDiffAt ℝ r (fun x ↦ Y p.1 x) p.2 := by
      have hsymm_at : ContDiffAt ℝ r Θ.symm (p.1, p.2) := hΘ_symm.contDiffAt (hW_open.mem_nhds hp)
      exact contDiffAt_snd.comp p.2 (hsymm_at.comp p.2 (contDiffAt_const.prodMk contDiffAt_id))
    have hY_diff : DifferentiableAt ℝ (fun x ↦ Y p.1 x) p.2 := hY_at.differentiableAt hr0
    have hq_diff : DifferentiableAt ℝ (fun y ↦ (Ψ (p.1, y)).2.1) (Y p.1 p.2) :=
      (projQ E).differentiableAt.comp (Y p.1 p.2)
        (((hΨ_on.differentiableOn hr0 _ hpB).differentiableAt
          (hB_open.mem_nhds hpB)).comp (Y p.1 p.2)
          ((differentiableAt_const p.1).prodMk differentiableAt_id))
    have hz_diff : DifferentiableAt ℝ (fun y ↦ (Ψ (p.1, y)).2.2.2) (Y p.1 p.2) :=
      (projZ E).differentiableAt.comp (Y p.1 p.2)
        (((hΨ_on.differentiableOn hr0 _ hpB).differentiableAt
          (hB_open.mem_nhds hpB)).comp (Y p.1 p.2)
          ((differentiableAt_const p.1).prodMk differentiableAt_id))
    have hqY_id : (fun x ↦ (Ψ (p.1, Y p.1 x)).2.1) =ᶠ[𝓝 p.2] id := by
      have hslice : {x | (p.1, x) ∈ W} ∈ 𝓝 p.2 :=
        (hW_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp
      exact eventually_of_mem hslice fun x hx ↦ hqY (p.1, x) hx
    have hcomp_id : (fderiv ℝ (fun y ↦ (Ψ (p.1, y)).2.1) (Y p.1 p.2)).comp
        (fderiv ℝ (fun x ↦ Y p.1 x) p.2) = ContinuousLinearMap.id ℝ E :=
      ((hq_diff.hasFDerivAt.comp p.2 hY_diff.hasFDerivAt).congr_of_eventuallyEq hqY_id.symm).unique
        (hasFDerivAt_id p.2)
    have hχ_fderiv : fderiv ℝ (fun x ↦ χ (p.1, x)) p.2 =
        (fderiv ℝ (fun y ↦ (Ψ (p.1, y)).2.2.2) (Y p.1 p.2)).comp
          (fderiv ℝ (fun x ↦ Y p.1 x) p.2) :=
      (hz_diff.hasFDerivAt.comp p.2 hY_diff.hasFDerivAt).fderiv
    have hΔ_eq : fderiv ℝ (fun y ↦ (Ψ (p.1, y)).2.2.2) (Y p.1 p.2) =
        ((InnerProductSpace.toDual ℝ E) (Ψ (p.1, Y p.1 p.2)).2.2.1).comp
          (fderiv ℝ (fun y ↦ (Ψ (p.1, y)).2.1) (Y p.1 p.2)) :=
      sub_eq_zero.mp hΔ
    rw [hχ_fderiv, hΔ_eq, ContinuousLinearMap.comp_assoc, hcomp_id,
      ContinuousLinearMap.comp_id]
  have hgrad_on : ContDiffOn ℝ r (fun p ↦ fderiv ℝ (fun x ↦ χ (p.1, x)) p.2) W := by
    have hcomp : ContDiffOn ℝ r
        ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv ∘ (projP E) ∘ Ψ ∘ Θ.symm) W :=
      (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.contDiff.comp_contDiffOn
        ((projP E).contDiff.comp_contDiffOn
          (hΨ_on.comp hΘ_symm (fun p hp ↦ hΘ_sub (Θ.map_target hp))))
    refine hcomp.congr fun p hp ↦ ?_
    have hsymm : Θ.symm p = (p.1, Y p.1 p.2) := Prod.ext (hΘ_symm_fst p hp) rfl
    rw [hgrad_eq p hp]
    simp [hsymm]
  refine ⟨W, χ, hW_open, h0W, hχ_on, hgrad_on, fun t x htx ↦ ?_, fun x hx ↦ ?_⟩
  · have htxB := hY_mem (t, x) htx
    have hdual : (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ χ (t, y)) x) =
        (Ψ (t, Y t x)).2.2.1 := by
      rw [hgrad_eq (t, x) htx, LinearIsometryEquiv.symm_apply_apply]
    have hΨ_tuple : Ψ (t, Y t x) = (t, x, (Ψ (t, Y t x)).2.2.1, χ (t, x)) := by
      ext
      · exact hsChar (t, Y t x) htxB
      · exact hqY (t, x) htx
      · rfl
      · rfl
    refine ⟨?_, ?_⟩
    · have hmem := hΨU' htxB
      change permH (Ψ (t, Y t x)) ∈ U at hmem
      rw [hΨ_tuple] at hmem
      dsimp only [permH] at hmem
      rw [← hdual] at hmem
      exact hmem
    · have hY_s_at : ContDiffAt ℝ r (fun s ↦ Y s x) t := by
        have hsymm_at : ContDiffAt ℝ r Θ.symm (t, x) := hΘ_symm.contDiffAt (hW_open.mem_nhds htx)
        exact contDiffAt_snd.comp t (hsymm_at.comp t (contDiffAt_id.prodMk contDiffAt_const))
      have hY_s_diff : DifferentiableAt ℝ (fun s ↦ Y s x) t := hY_s_at.differentiableAt hr0
      have hΨ_diff : DifferentiableAt ℝ Ψ (t, Y t x) :=
        (hΨ_on.differentiableOn hr0 _ htxB).differentiableAt (hB_open.mem_nhds htxB)
      have hq_diff_ty : DifferentiableAt ℝ (fun q : ℝ × E ↦ (Ψ q).2.1) (t, Y t x) :=
        (projQ E).differentiableAt.comp (t, Y t x) hΨ_diff
      have hz_diff_ty : DifferentiableAt ℝ (fun q : ℝ × E ↦ (Ψ q).2.2.2) (t, Y t x) :=
        (projZ E).differentiableAt.comp (t, Y t x) hΨ_diff
      have hqY_s : (fun s ↦ (Ψ (s, Y s x)).2.1) =ᶠ[𝓝 t] fun _ ↦ x := by
        have hslice : {s | (s, x) ∈ W} ∈ 𝓝 t :=
          (hW_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds htx
        exact eventually_of_mem hslice fun s hs ↦ hqY (s, x) hs
      have hpair_deriv : HasDerivAt (fun s ↦ (s, Y s x)) (1, deriv (fun s ↦ Y s x) t) t := by
        simpa using
          ((hasDerivAt_id t).hasFDerivAt.prodMk hY_s_diff.hasDerivAt.hasFDerivAt).hasDerivAt
      have hconst_pair_deriv : HasDerivAt (fun s ↦ (s, Y t x)) (1, (0 : E)) t := by
        simpa using
          ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t (Y t x)).hasFDerivAt).hasDerivAt
      have hq_chain : HasDerivAt (fun s ↦ (Ψ (s, Y s x)).2.1)
          (fderiv ℝ (fun q : ℝ × E ↦ (Ψ q).2.1) (t, Y t x) (1, deriv (fun s ↦ Y s x) t)) t := by
        simpa [Function.comp_def] using hq_diff_ty.hasFDerivAt.comp_hasDerivAt t hpair_deriv
      have hq_zero : fderiv ℝ (fun q : ℝ × E ↦ (Ψ q).2.1) (t, Y t x)
          (1, deriv (fun s ↦ Y s x) t) = 0 :=
        (hq_chain.congr_of_eventuallyEq hqY_s.symm).unique (hasDerivAt_const t x)
      have hq_split : fderiv ℝ (fun q : ℝ × E ↦ (Ψ q).2.1) (t, Y t x)
          (1, deriv (fun s ↦ Y s x) t) =
          gradP H' (Ψ (t, Y t x)) +
            fderiv ℝ (fun y ↦ (Ψ (t, y)).2.1) (Y t x) (deriv (fun s ↦ Y s x) t) := by
        have hsp : ((1 : ℝ), deriv (fun s ↦ Y s x) t) =
            ((1 : ℝ), (0 : E)) + ((0 : ℝ), deriv (fun s ↦ Y s x) t) := by ext <;> simp
        rw [hsp, map_add]
        have h1 : fderiv ℝ (fun q : ℝ × E ↦ (Ψ q).2.1) (t, Y t x) (1, 0) =
            gradP H' (Ψ (t, Y t x)) := by
          have h0 := (projQ E).hasFDerivAt.comp_hasDerivAt t (hΨ_ode (t, Y t x) htxB)
          have h0' : HasDerivAt (fun s ↦ (Ψ (s, Y t x)).2.1) (gradP H' (Ψ (t, Y t x))) t := by
            simpa [Function.comp_def, charVecField] using h0
          have hc : HasDerivAt (fun s ↦ (Ψ (s, Y t x)).2.1)
              (fderiv ℝ (fun q : ℝ × E ↦ (Ψ q).2.1) (t, Y t x) (1, 0)) t := by
            simpa [Function.comp_def] using
              hq_diff_ty.hasFDerivAt.comp_hasDerivAt t hconst_pair_deriv
          exact hc.unique h0'
        have h2 : fderiv ℝ (fun q : ℝ × E ↦ (Ψ q).2.1) (t, Y t x) (0, deriv (fun s ↦ Y s x) t) =
            fderiv ℝ (fun y ↦ (Ψ (t, y)).2.1) (Y t x) (deriv (fun s ↦ Y s x) t) := by
          have heq := (hq_diff_ty.hasFDerivAt.comp (Y t x)
            (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (Y t x))).fderiv
          exact congrArg (fun L : E →L[ℝ] E ↦ L (deriv (fun s ↦ Y s x) t)) heq.symm
        rw [h1, h2]
      have hq_y_dY : fderiv ℝ (fun y ↦ (Ψ (t, y)).2.1) (Y t x) (deriv (fun s ↦ Y s x) t) =
          -gradP H' (Ψ (t, Y t x)) :=
        eq_neg_of_add_eq_zero_right (hq_split ▸ hq_zero)
      have hχ_deriv : HasDerivAt (fun s ↦ χ (s, x))
          (fderiv ℝ (fun q : ℝ × E ↦ (Ψ q).2.2.2) (t, Y t x) (1, deriv (fun s ↦ Y s x) t)) t := by
        simpa [χ, Function.comp_def] using hz_diff_ty.hasFDerivAt.comp_hasDerivAt t hpair_deriv
      have hz_split : fderiv ℝ (fun q : ℝ × E ↦ (Ψ q).2.2.2) (t, Y t x)
          (1, deriv (fun s ↦ Y s x) t) =
          (⟪(Ψ (t, Y t x)).2.2.1, gradP H' (Ψ (t, Y t x))⟫ - H' (Ψ (t, Y t x))) +
            fderiv ℝ (fun y ↦ (Ψ (t, y)).2.2.2) (Y t x) (deriv (fun s ↦ Y s x) t) := by
        have hsp : ((1 : ℝ), deriv (fun s ↦ Y s x) t) =
            ((1 : ℝ), (0 : E)) + ((0 : ℝ), deriv (fun s ↦ Y s x) t) := by ext <;> simp
        rw [hsp, map_add]
        have h1 : fderiv ℝ (fun q : ℝ × E ↦ (Ψ q).2.2.2) (t, Y t x) (1, 0) =
            ⟪(Ψ (t, Y t x)).2.2.1, gradP H' (Ψ (t, Y t x))⟫ - H' (Ψ (t, Y t x)) := by
          have h0 := (projZ E).hasFDerivAt.comp_hasDerivAt t (hΨ_ode (t, Y t x) htxB)
          have h0' : HasDerivAt (fun s ↦ (Ψ (s, Y t x)).2.2.2)
              (⟪(Ψ (t, Y t x)).2.2.1, gradP H' (Ψ (t, Y t x))⟫ - H' (Ψ (t, Y t x))) t := by
            simpa [Function.comp_def, charVecField] using h0
          have hc : HasDerivAt (fun s ↦ (Ψ (s, Y t x)).2.2.2)
              (fderiv ℝ (fun q : ℝ × E ↦ (Ψ q).2.2.2) (t, Y t x) (1, 0)) t := by
            simpa [Function.comp_def] using
              hz_diff_ty.hasFDerivAt.comp_hasDerivAt t hconst_pair_deriv
          exact hc.unique h0'
        have h2 : fderiv ℝ (fun q : ℝ × E ↦ (Ψ q).2.2.2) (t, Y t x) (0, deriv (fun s ↦ Y s x) t) =
            fderiv ℝ (fun y ↦ (Ψ (t, y)).2.2.2) (Y t x) (deriv (fun s ↦ Y s x) t) := by
          have heq := (hz_diff_ty.hasFDerivAt.comp (Y t x)
            (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (Y t x))).fderiv
          exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (deriv (fun s ↦ Y s x) t)) heq.symm
        rw [h1, h2]
      have hΔ_dY : fderiv ℝ (fun y ↦ (Ψ (t, y)).2.2.2) (Y t x) (deriv (fun s ↦ Y s x) t) =
          ⟪(Ψ (t, Y t x)).2.2.1,
            fderiv ℝ (fun y ↦ (Ψ (t, y)).2.1) (Y t x) (deriv (fun s ↦ Y s x) t)⟫ :=
        sub_eq_zero.mp (by rw [← contactDefect_apply, hΔ_zero (t, Y t x) htxB]; simp)
      rw [hχ_deriv.deriv, hz_split, hΔ_dY, hq_y_dY, inner_neg_right]
      have hHeval : H' (Ψ (t, Y t x)) =
          H (t, x, χ (t, x), (InnerProductSpace.toDual ℝ E).symm
            (fderiv ℝ (fun y ↦ χ (t, y)) x)) := by
        change H (permH (Ψ (t, Y t x))) = _
        rw [hΨ_tuple, hdual]
        rfl
      rw [hHeval]
      ring
  · have hYx : Y t₀ x = x := by
      have h := hqY (t₀, x) hx
      simpa [Ψ, Φ, ODE.globalSolution_zero] using h
    simp [χ, hYx, Ψ, Φ, ODE.globalSolution_zero]

end LocalInverseAndSolver

section EuclideanSpecialization

/-- On `EuclideanSpace ℝ (Fin n)`, the Riesz representation `(InnerProductSpace.toDual ℝ _).symm g`
has standard-basis coordinates `a ↦ g (EuclideanSpace.single a 1)`. -/
private theorem toDual_symm_euclideanSpace {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm g =
      WithLp.toLp 2 (fun a ↦ g (EuclideanSpace.single a 1)) := by
  ext a
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
    (x := EuclideanSpace.single a (1 : ℝ)) (y := g)
  rw [real_inner_comm, EuclideanSpace.inner_single_left] at h
  simpa using h

/-- **Local method-of-characteristics solver for contact Hamilton--Jacobi PDEs.**
Given a `C^{r+1}` Hamiltonian `H(t, x, z, p)` (`1 ≤ r`, finite or `r = ∞`) on an open
neighborhood `U` of `(t₀, x₀, 0, 0)`, there exist an open neighborhood `W` of `(t₀, x₀)` and a
`C^r` solution `χ` (with `C^r` spatial gradient) solving
`∂_t χ(t, x) + H(t, x, χ(t, x), ∂_x χ(t, x)) = 0` on `W` with `χ(t₀, x) = 0`. -/
theorem exists_contDiffAt_contactHamiltonJacobi {n : ℕ} {r : ℕ∞} (hr : 1 ≤ r)
    {H : ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n))}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (h0 : (t₀, x₀, 0, 0) ∈ U)
    (hH : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) H U) :
    ∃ (W : Set (ℝ × EuclideanSpace ℝ (Fin n)))
      (χ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen W ∧ (t₀, x₀) ∈ W ∧
      ContDiffOn ℝ r χ W ∧
      ContDiffOn ℝ r (fun p ↦ fderiv ℝ (fun x ↦ χ (p.1, x)) p.2) W ∧
      (∀ t x, (t, x) ∈ W →
        (t, x, χ (t, x),
          WithLp.toLp 2
            (fun a ↦ fderiv ℝ (fun y ↦ χ (t, y)) x (EuclideanSpace.single a 1))) ∈ U ∧
        deriv (fun s ↦ χ (s, x)) t +
          H (t, x, χ (t, x),
            WithLp.toLp 2
              (fun a ↦ fderiv ℝ (fun y ↦ χ (t, y)) x (EuclideanSpace.single a 1))) = 0) ∧
      ∀ x, (t₀, x) ∈ W → χ (t₀, x) = 0 := by
  obtain ⟨W, χ, hW, h0W, hχ, hgrad, hPDE, hinit⟩ :=
    exists_contDiffAt_contactHamiltonJacobi_inner hr hU h0 hH
  refine ⟨W, χ, hW, h0W, hχ, hgrad, fun t x htx ↦ ?_, hinit⟩
  obtain ⟨hmem, heq⟩ := hPDE t x htx
  rw [toDual_symm_euclideanSpace] at hmem heq
  exact ⟨hmem, heq⟩

/-- **Local method-of-characteristics solver for first-order time-dependent Hamilton--Jacobi PDEs**
(Eq. 3.4 of `arXiv:2402.05105v1`). Given a `C^{r+1}` Hamiltonian `H(t, x, p)` (`1 ≤ r`, finite or
`r = ∞`) on an open neighborhood `U` of `(t₀, x₀, 0)`, there exist an open neighborhood `W` of
`(t₀, x₀)` and a `C^r` solution `χ` (with `C^r` spatial gradient) solving
`∂_t χ(t, x) + H(t, x, ∂_x χ(t, x)) = 0` on `W` with `χ(t₀, x) = 0`. -/
theorem exists_contDiffAt_hamiltonJacobi {n : ℕ} {r : ℕ∞} (hr : 1 ≤ r)
    {H : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (h0 : (t₀, x₀, 0) ∈ U)
    (hH : ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) H U) :
    ∃ (W : Set (ℝ × EuclideanSpace ℝ (Fin n)))
      (χ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen W ∧ (t₀, x₀) ∈ W ∧
      ContDiffOn ℝ r χ W ∧
      ContDiffOn ℝ r (fun p ↦ fderiv ℝ (fun x ↦ χ (p.1, x)) p.2) W ∧
      (∀ t x, (t, x) ∈ W →
        (t, x,
          WithLp.toLp 2
            (fun a ↦ fderiv ℝ (fun y ↦ χ (t, y)) x (EuclideanSpace.single a 1))) ∈ U ∧
        deriv (fun s ↦ χ (s, x)) t +
          H (t, x,
            WithLp.toLp 2
              (fun a ↦ fderiv ℝ (fun y ↦ χ (t, y)) x (EuclideanSpace.single a 1))) = 0) ∧
      ∀ x, (t₀, x) ∈ W → χ (t₀, x) = 0 := by
  let proj : ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) →
      ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun w ↦ (w.1, w.2.1, w.2.2.2)
  have hproj : ContDiff ℝ ⊤ proj := by
    unfold proj
    fun_prop
  obtain ⟨W, χ, hW, h0W, hχ, hgrad, hPDE, hinit⟩ :=
    exists_contDiffAt_contactHamiltonJacobi hr (hU.preimage hproj.continuous) h0
      (hH.comp (hproj.of_le le_top).contDiffOn (fun _ hw ↦ hw))
  exact ⟨W, χ, hW, h0W, hχ, hgrad, hPDE, hinit⟩

end EuclideanSpecialization

end Papers.arxiv_2402_05105
