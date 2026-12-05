module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Boolakee, Martin Geier, Laura De
   Lorenzis, "Lattice Boltzmann for linear elastodynamics: periodic problems and Dirichlet
   boundary conditions", arXiv:2408.01081, https://arxiv.org/abs/2408.01081, DOI:
   https://doi.org/10.1016/j.cma.2024.117469. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01081.ContinuumElastodynamics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuum Elastodynamics: Converse Equivalence and Energy Uniqueness

standard Lean axioms formalization of the converse equivalence between the five-component
first-order hyperbolic system and second-order linear elastodynamics, together with pointwise
energy conservation and continuum uniqueness for periodic and rectangular Dirichlet boundary
value problems, following Section 2 of Oliver Boolakee, Martin Geier, and Laura De Lorenzis,
*Lattice Boltzmann for linear elastodynamics: periodic problems and Dirichlet boundary conditions*
(`arXiv:2408.01081`).

## Main declarations

- Converse equivalence (`Elastodynamics`): `dispFromHyperbolic`, `dispFromHyperbolic_def`,
  `dispFromHyperbolic_zero`, `exists_isElastodynamicsSol_of_isFirstOrderSol_Ico`, and
  `exists_isElastodynamicsSol_of_isFirstOrderSol`.
- Energy conservation and uniqueness (`Elastodynamics`): `energy_balance_pointwise`,
  `inner_fluxX_eq_zero_of_vel_eq_zero`, `inner_fluxY_eq_zero_of_vel_eq_zero`,
  `inner_fluxX_eq_zero_of_bcOperator_eq_zero`, `inner_fluxY_eq_zero_of_bcOperator_eq_zero`,
  `rectOpen`, `rectClosed`, `planeVec`, `eq_zero_of_isFirstOrderSol_periodic`,
  `eq_zero_of_isFirstOrderSol_dirichlet_box`, and `eq_zero_of_isFirstOrderSol_dirichlet_box_faces`.

## Source correspondence

- `main.tex`, Section `\label{sec:equation}`:
  - `\label{eq:teq}`, `\label{eq:init_u}`, `\label{eq:init_v}`, `\label{eq:system}`,
    `\label{eq:ic_vector}`: `dispFromHyperbolic`,
    `exists_isElastodynamicsSol_of_isFirstOrderSol_Ico`,
    `exists_isElastodynamicsSol_of_isFirstOrderSol`.
  - `\label{eq:periodic}`, `\label{eq:bc}`, `\label{eq:bc_vector}`: `energy_balance_pointwise`,
    `inner_fluxX_eq_zero_of_bcOperator_eq_zero`, `inner_fluxY_eq_zero_of_bcOperator_eq_zero`,
    `eq_zero_of_isFirstOrderSol_periodic`, `eq_zero_of_isFirstOrderSol_dirichlet_box`,
    `eq_zero_of_isFirstOrderSol_dirichlet_box_faces`.

## Formalization notes

- Initial-time regularity: recovering two-sided `partialT u (x, 0) = v₀ x` assumes `U` is `C²` on
  `Ω ×ˢ Set.Ioo (-δ) tf` (`0 < δ`); we also provide the `Set.Ico 0 tf` variant
  `exists_isElastodynamicsSol_of_isFirstOrderSol_Ico` using the right-hand time derivative
  `HasDerivWithinAt` at `0`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2408_01081.Elastodynamics
open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Matrix Topology

private def dispVelCLM : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  dispVelMat.toEuclideanLin.toContinuousLinearMap
private def fluxXCLM (cK cMu : ℝ) : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  ((fluxMatX cK cMu).toEuclideanLin).toContinuousLinearMap
private def fluxYCLM (cK cMu : ℝ) : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  ((fluxMatY cK cMu).toEuclideanLin).toContinuousLinearMap
private lemma dispVel_eq_clm (U : EuclideanSpace ℝ (Fin 5)) : dispVel U = dispVelCLM U := by
  rw [dispVel_eq_toEuclideanLin]; rfl
private lemma fluxX_eq_clm (cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5)) :
    fluxX cK cMu U = fluxXCLM cK cMu U := by rw [fluxX_eq_toEuclideanLin]; rfl
private lemma fluxY_eq_clm (cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5)) :
    fluxY cK cMu U = fluxYCLM cK cMu U := by rw [fluxY_eq_toEuclideanLin]; rfl

private lemma hasDerivAt_time_slice {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hf : DifferentiableAt ℝ f (x, s)) :
    HasDerivAt (fun r ↦ f (x, r)) (partialT f (x, s)) s := by
  simpa only [partialT_apply, dirT_def, Function.comp_def] using
    hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))

/-! ### 1. Converse Equivalence Theorem -/

section ConverseEquivalence

/-- Displacement field reconstructed via `u(x, t) = u₀(x) + ∫₀ᵗ v(x, s) ds`. -/
def dispFromHyperbolic (u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  u₀ p.1 + ∫ s in (0 : ℝ)..p.2, dispVel (U (p.1, s))
theorem dispFromHyperbolic_def (u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    dispFromHyperbolic u₀ U p = u₀ p.1 + ∫ s in (0 : ℝ)..p.2, dispVel (U (p.1, s)) := rfl
@[simp, grind =] theorem dispFromHyperbolic_zero
    (u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (x : EuclideanSpace ℝ (Fin 2)) : dispFromHyperbolic u₀ U (x, 0) = u₀ x := by
  simp [dispFromHyperbolic_def]

private lemma differentiableAt_hyperbolicOfDisp (cK cMu : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hu : ContDiffAt ℝ 2 u p) :
    DifferentiableAt ℝ (hyperbolicOfDisp cK cMu u) p := by
  have hcomp : ∀ i : Fin 2, ContDiffAt ℝ 2 (fun q ↦ u q i) p := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p hu
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.differentiableAt.comp p
    (differentiableAt_pi.mpr fun k ↦ ?_)
  have hdx : ∀ i : Fin 2, DifferentiableAt ℝ (partialX (fun q ↦ u q i)) p := fun i ↦
    (ContDiffAt.partialX (hcomp i) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdy : ∀ i : Fin 2, DifferentiableAt ℝ (partialY (fun q ↦ u q i)) p := fun i ↦
    (ContDiffAt.partialY (hcomp i) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  fin_cases k
  · exact (ContDiffAt.partialT (hcomp 0) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  · exact (ContDiffAt.partialT (hcomp 1) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  · exact ((hdx 0).add (hdy 1)).const_mul (-cK)
  · exact ((hdx 0).sub (hdy 1)).const_mul (-cMu)
  · exact ((hdx 1).add (hdy 0)).const_mul (-cMu)

private lemma hyperbolic_flux_vel_eq (cK cMu : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {tf : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffOn ℝ 2 u (Ω ×ˢ Set.Ioo (0 : ℝ) tf))
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf) (i : Fin 2) :
    partialT (hyperbolicOfDisp cK cMu u) p ⟨i.1, by omega⟩ +
        partialX (fun q ↦ fluxX cK cMu (hyperbolicOfDisp cK cMu u q)) p ⟨i.1, by omega⟩ +
        partialY (fun q ↦ fluxY cK cMu (hyperbolicOfDisp cK cMu u q)) p ⟨i.1, by omega⟩ =
      partialT (partialT u) p i - stressDiv cK cMu u p i := by
  have hopen := hΩ.prod (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) tf))
  have hup := hu.contDiffAt (hopen.mem_nhds hp)
  have hU_diff := differentiableAt_hyperbolicOfDisp cK cMu hup
  have hdt_diff := (ContDiffAt.partialT hup (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfx_diff : DifferentiableAt ℝ (fun q ↦ fluxX cK cMu (hyperbolicOfDisp cK cMu u q)) p := by
    simp_rw [fluxX_eq_clm]; exact (fluxXCLM cK cMu).differentiableAt.comp p hU_diff
  have hfy_diff : DifferentiableAt ℝ (fun q ↦ fluxY cK cMu (hyperbolicOfDisp cK cMu u q)) p := by
    simp_rw [fluxY_eq_clm]; exact (fluxYCLM cK cMu).differentiableAt.comp p hU_diff
  have h_pt_proj : ∀ j : Fin 2,
      partialT (fun q ↦ partialT (fun r ↦ u r j) q) p = partialT (partialT u) p j := fun j ↦ by
    rw [← partialT_proj j hdt_diff]
    refine partialT_congr_nhds (Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq ↦ ?_)
    dsimp only
    exact partialT_proj j ((hu.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by norm_num))
  rw [← partialT_proj ⟨i.1, by omega⟩ hU_diff, ← partialX_proj ⟨i.1, by omega⟩ hfx_diff,
    ← partialY_proj ⟨i.1, by omega⟩ hfy_diff]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · have h1 : (fun q ↦ cK * hyperbolicOfDisp cK cMu u q 2 + cMu * hyperbolicOfDisp cK cMu u q 3) =
        fun q ↦ -(cauchyStress cK cMu u q 0 0) := by funext q; simp; ring
    have h2 : (fun q ↦ cMu * hyperbolicOfDisp cK cMu u q 4) =
        fun q ↦ -(cauchyStress cK cMu u q 0 1) := by funext q; simp; ring
    have h0 : (⟨(0 : Fin 2).1, by omega⟩ : Fin 5) = 0 := rfl
    rw [h0]; simp_rw [hyperbolicOfDisp_apply, fluxX_apply, fluxY_apply, stressDiv_apply]
    rw [h_pt_proj 0, h1, partialX_neg, h2, partialY_neg]; ring
  · have h1 : (fun q ↦ cMu * hyperbolicOfDisp cK cMu u q 4) =
        fun q ↦ -(cauchyStress cK cMu u q 1 0) := by funext q; simp; ring
    have h2 : (fun q ↦ cK * hyperbolicOfDisp cK cMu u q 2 -
        cMu * hyperbolicOfDisp cK cMu u q 3) = fun q ↦ -(cauchyStress cK cMu u q 1 1) := by
      funext q; simp; ring
    have h0 : (⟨(1 : Fin 2).1, by omega⟩ : Fin 5) = 1 := rfl
    rw [h0]; simp_rw [hyperbolicOfDisp_apply, fluxX_apply, fluxY_apply, stressDiv_apply]
    rw [h_pt_proj 1, h1, partialX_neg, h2, partialY_neg]; ring

private lemma contDiffOn_integral_time_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {I J : Set ℝ}
    (hI : IsOpen I) (hIJ : I ⊆ J) (h0 : (0 : ℝ) ∈ J) (hJc : Convex ℝ J)
    {g : EuclideanSpace ℝ (Fin 2) × ℝ → F} {n : ℕ∞} (hg : ContDiffOn ℝ n g (Ω ×ˢ J)) :
    ContDiffOn ℝ n (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ∫ s in (0 : ℝ)..p.2, g (p.1, s))
      (Ω ×ˢ I) := by
  have h_eq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ∫ s in (0 : ℝ)..p.2, g (p.1, s)) =
      fun p ↦ p.2 • ∫ τ in (0 : ℝ)..1, g (p.1, p.2 * τ) := by
    funext p
    have h := intervalIntegral.smul_integral_comp_mul_left
      (fun s ↦ g (p.1, s)) p.2 (a := 0) (b := 1)
    rw [mul_zero, mul_one] at h; exact h.symm
  rw [h_eq]
  have hmap : ContDiff ℝ n (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ ↦ (q.1.1, q.1.2 * q.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).mul contDiff_snd)
  have hcomp : ContDiffOn ℝ n (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ ↦
      g (q.1.1, q.1.2 * q.2)) ((Ω ×ˢ I) ×ˢ [[(0 : ℝ), 1]]) := by
    refine hg.comp hmap.contDiffOn ?_
    rintro ⟨⟨x, t⟩, τ⟩ ⟨⟨hx, ht⟩, hτ⟩
    rw [Set.uIcc_of_le zero_le_one] at hτ
    refine ⟨hx, hJc.ordConnected.uIcc_subset h0 (hIJ ht) ?_⟩
    rcases le_total 0 t with ht0 | ht0
    · rw [Set.uIcc_of_le ht0]; exact ⟨mul_nonneg ht0 hτ.1, mul_le_of_le_one_right ht0 hτ.2⟩
    · rw [Set.uIcc_comm, Set.uIcc_of_le ht0]
      exact ⟨by nlinarith [hτ.1, hτ.2], mul_nonpos_of_nonpos_of_nonneg ht0 hτ.1⟩
  exact contDiff_snd.contDiffOn.smul
    (hcomp.parametric_intervalIntegral (f := fun p τ ↦ g (p.1, p.2 * τ)) (hΩ.prod hI))

private lemma hasDerivAt_dispFromHyperbolic_time {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {I J : Set ℝ} (hI : IsOpen I) (hIJ : I ⊆ J) (h0 : (0 : ℝ) ∈ J) (hJc : Convex ℝ J)
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)}
    (hU : ContinuousOn U (Ω ×ˢ J)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ dispFromHyperbolic u₀ U (x, s)) (dispVel (U (x, t))) t := by
  have hcont : ContinuousOn (fun s ↦ dispVel (U (x, s))) J := by
    simp_rw [dispVel_eq_clm]; exact dispVelCLM.continuous.comp_continuousOn
      (hU.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hx, hs⟩)
  exact (intervalIntegral.integral_hasDerivAt_right
    (hcont.mono (hJc.ordConnected.uIcc_subset h0 (hIJ ht))).intervalIntegrable
    ⟨I, hI.mem_nhds ht, (hcont.mono hIJ).aestronglyMeasurable hI.measurableSet⟩
    (((hcont.mono hIJ).continuousWithinAt ht).continuousAt (hI.mem_nhds ht))).const_add (u₀ x)

private lemma hasDerivWithinAt_dispFromHyperbolic_zero {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {tf : ℝ} (htf : 0 < tf) {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)}
    (hU : ContinuousOn U (Ω ×ˢ Set.Ico (0 : ℝ) tf)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    HasDerivWithinAt (fun s ↦ dispFromHyperbolic u₀ U (x, s)) (dispVel (U (x, 0)))
      (Set.Ico (0 : ℝ) tf) 0 := by
  have hcont : ContinuousOn (fun s ↦ dispVel (U (x, s))) (Set.Ico (0 : ℝ) tf) := by
    simp_rw [dispVel_eq_clm]; exact dispVelCLM.continuous.comp_continuousOn
      (hU.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hx, hs⟩)
  have hint := intervalIntegral.integral_hasDerivWithinAt_right (a := (0 : ℝ)) (b := (0 : ℝ))
    (IntervalIntegrable.refl) (s := Set.Ici 0) (t := Set.Ioi 0)
    ⟨Set.Ioo 0 tf, Ioo_mem_nhdsGT htf,
      (hcont.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo⟩
    ((hcont.continuousWithinAt ⟨le_rfl, htf⟩).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT htf) Set.Ioo_subset_Ico_self)))
  exact (hint.const_add (u₀ x)).mono Set.Ico_subset_Ici_self

private lemma continuousOn_spatial_dispFromHyperbolic_Ico
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {tf : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu₀ : ContDiffOn ℝ 2 u₀ Ω)
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)}
    (hU : ContDiffOn ℝ 1 U (Ω ×ˢ Set.Ico (0 : ℝ) tf))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn
      (fun t ↦ fderiv ℝ (fun y ↦ dispFromHyperbolic u₀ U (y, t) i) x v) (Set.Ico (0 : ℝ) tf) := by
  by_cases h0tf : 0 < tf
  · set g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ dispVel (U p)
    have hg_cd : ContDiffOn ℝ 1 g (Ω ×ˢ Set.Ico (0 : ℝ) tf) := by
      simp_rw [g, dispVel_eq_clm]; exact dispVelCLM.contDiff.comp_contDiffOn hU
    set D₁ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) := fun p ↦ (fderivWithin ℝ g (Ω ×ˢ Set.Ico 0 tf) p).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    have hD₁_cont : ContinuousOn D₁ (Ω ×ˢ Set.Ico (0 : ℝ) tf) :=
      (ContinuousLinearMap.precomp (EuclideanSpace ℝ (Fin 2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).continuous.comp_continuousOn
        (hg_cd.continuousOn_fderivWithin (hΩ.uniqueDiffOn.prod (uniqueDiffOn_Ico 0 tf)) le_rfl)
    have hD₁_eq : ∀ s ∈ Set.Ico (0 : ℝ) tf, fderiv ℝ (fun y ↦ g (y, s)) x = D₁ (x, s) :=
      fun s hs ↦ by
        have hg_fd : HasFDerivWithinAt g (fderivWithin ℝ g (Ω ×ˢ Set.Ico 0 tf) (x, s))
            (Ω ×ˢ Set.Ico (0 : ℝ) tf) (x, s) :=
          (hg_cd.differentiableOn one_ne_zero (x, s) ⟨hx, hs⟩).hasFDerivWithinAt
        have hf_fd : HasFDerivWithinAt (fun y ↦ (y, s))
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) Ω x :=
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s).hasFDerivWithinAt
        have hmap : MapsTo (fun y ↦ (y, s)) Ω (Ω ×ˢ Set.Ico (0 : ℝ) tf) := fun _ hy ↦ ⟨hy, hs⟩
        exact ((HasFDerivWithinAt.comp x hg_fd hf_fd hmap).hasFDerivAt (hΩ.mem_nhds hx)).fderiv
    have hF_cont : ContinuousOn (fun s ↦ D₁ (x, s) v i) (Set.Ico (0 : ℝ) tf) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v).continuous).comp_continuousOn
        (hD₁_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hx, hs⟩)
    have h_formula : ∀ t ∈ Set.Ico (0 : ℝ) tf,
        fderiv ℝ (fun y ↦ dispFromHyperbolic u₀ U (y, t) i) x v =
          fderiv ℝ u₀ x v i + ∫ s in (0 : ℝ)..t, D₁ (x, s) v i := fun t ht ↦ by
      obtain ⟨rx, hrx, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
      have hint_fd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
        (μ := volume) (a := 0) (b := t) (f := fun y s ↦ g (y, s)) (Metric.ball_mem_nhds x hrx)
        (hg_cd.mono (Set.prod_mono hball (by rw [Set.uIcc_of_le ht.1]; exact fun s hs ↦
          ⟨hs.1, hs.2.trans_lt ht.2⟩)))
      have h_sum := (((hu₀.contDiffAt (hΩ.mem_nhds hx)).differentiableAt
        (by norm_num)).hasFDerivAt.add hint_fd)
      have h_all : HasFDerivAt (fun y ↦ dispFromHyperbolic u₀ U (y, t) i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘L (fderiv ℝ u₀ x +
            ∫ s in (0 : ℝ)..t, fderiv ℝ (fun y ↦ g (y, s)) x)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h_sum
      have hproj : ∀ w : EuclideanSpace ℝ (Fin 2), (EuclideanSpace.proj (𝕜 := ℝ) i) w = w i :=
        fun _ ↦ rfl
      have h_int : IntervalIntegrable (fun s ↦ fderiv ℝ (fun y ↦ g (y, s)) x) volume 0 t :=
        ((hD₁_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
          ⟨hx, by rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans_lt ht.2⟩⟩).congr
          fun s hs ↦ hD₁_eq s (by rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1,
            hs.2.trans_lt ht.2⟩)).intervalIntegrable
      have h_int_v : IntervalIntegrable (fun s ↦ fderiv ℝ (fun y ↦ g (y, s)) x v) volume 0 t :=
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v).continuous.comp_continuousOn
          ((hD₁_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
            ⟨hx, by rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans_lt ht.2⟩⟩).congr
            fun s hs ↦ hD₁_eq s (by rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1,
              hs.2.trans_lt ht.2⟩))).intervalIntegrable
      rw [h_all.fderiv, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.intervalIntegral_apply h_int v, map_add, hproj ((fderiv ℝ u₀ x) v),
        ((EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm h_int_v).symm]
      refine congrArg (fderiv ℝ u₀ x v i + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [hD₁_eq s (by rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans_lt ht.2⟩),
        hproj _]
    have hint_cont :
        ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, D₁ (x, s) v i) (Set.Ico (0 : ℝ) tf) := by
      intro t ht; obtain ⟨b, htb, hbtf⟩ := exists_between ht.2; have h0b := ht.1.trans htb.le
      have h_prim := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := (0 : ℝ))
        ((hF_cont.mono (by rw [Set.uIcc_of_le h0b]; exact fun s hs ↦
          ⟨hs.1, hs.2.trans_lt hbtf⟩)).intervalIntegrable)
        (by rw [Set.uIcc_of_le h0b]; exact ⟨le_rfl, h0b⟩)
      have h_cw := (h_prim t (by rw [Set.uIcc_of_le h0b]; exact ⟨ht.1, htb.le⟩)).mono
        (fun r (hr : r ∈ Set.Ico 0 tf ∩ Set.Iio b) ↦ by
          rw [Set.uIcc_of_le h0b]; exact ⟨hr.1.1, hr.2.le⟩)
      rwa [continuousWithinAt_inter (Iio_mem_nhds htb)] at h_cw
    exact (continuousOn_const.add hint_cont).congr h_formula
  · rw [Set.Ico_eq_empty h0tf]; exact continuousOn_empty _

private lemma eq_zero_of_Ioo_deriv_zero_Ico {tf : ℝ} (htf : 0 < tf) {r : ℝ → ℝ}
    (hc : ContinuousOn r (Set.Ico (0 : ℝ) tf)) (hr0 : r 0 = 0)
    (hd : ∀ s ∈ Set.Ioo (0 : ℝ) tf, HasDerivAt r 0 s) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) tf) :
    r t = 0 := by
  have hconst : ∀ s ∈ Set.Ioo (0 : ℝ) tf, r s = r t := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy ↦ (hd y hy).deriv)
      hs ht
  have h_mem : Set.Ioo (0 : ℝ) tf ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT htf
  exact (tendsto_nhds_unique (tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem h_mem
    fun s hs ↦ (hconst s hs).symm)) ((hc 0 ⟨le_rfl, htf⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset h_mem Set.Ioo_subset_Ico_self)))).trans hr0

private lemma converse_u_eq_hyperbolic {cK cMu : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {tf : ℝ} (htf : 0 < tf) {u₀ v₀ : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)} (hu₀ : ContDiffOn ℝ 2 u₀ Ω)
    {b : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)}
    (hU : ContDiffOn ℝ 2 U (Ω ×ˢ Set.Ico (0 : ℝ) tf))
    (hsol : IsFirstOrderSol cK cMu Ω tf (fun p ↦ forcingVec (b p)) U)
    (hic : ∀ x ∈ Ω, U (x, 0) = hyperbolicInit cK cMu u₀ v₀ x)
    (hu_cd : ContDiffOn ℝ 2 (dispFromHyperbolic u₀ U) (Ω ×ˢ Set.Ioo (0 : ℝ) tf))
    (hpt : ∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf, partialT (dispFromHyperbolic u₀ U) p = dispVel (U p))
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf) :
    hyperbolicOfDisp cK cMu (dispFromHyperbolic u₀ U) p = U p := by
  rcases p with ⟨x, t⟩; rcases hp with ⟨hx, ht⟩
  set u := dispFromHyperbolic u₀ U
  have hopen := hΩ.prod (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) tf))
  have hdx := (hu_cd.contDiffAt (hopen.mem_nhds ⟨hx, ht⟩)).differentiableAt (by norm_num)
  have hu_ds : ∀ (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      v = dirSpaceX ∨ v = dirSpaceY → ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      HasDerivAt (fun r ↦ fderiv ℝ (fun y ↦ u (y, r) i) x v)
        (fderiv ℝ (fun q ↦ U q ⟨i.1, by omega⟩) (x, s) (v, 0)) s := by
    intro i v hv s hs
    have hcd_i : ContDiffAt ℝ 2 (fun q ↦ u q i) (x, s) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (x, s)
        (hu_cd.contDiffAt (hopen.mem_nhds ⟨hx, hs⟩))
    have hU_near : ∀ q ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf,
        partialT (fun r ↦ u r i) q = U q ⟨i.1, by omega⟩ := fun q hq ↦ by
      rw [partialT_proj i ((hu_cd.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by norm_num)),
        hpt q hq]; fin_cases i <;> rfl
    have hc_deriv := hasDerivAt_time_slice
      (((ContinuousLinearMap.apply ℝ ℝ ((v, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) :
        ((EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffAt (x, s)
        (hcd_i.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero)
    have h_eq : (fun r ↦ fderiv ℝ (fun y ↦ u (y, r) i) x v) =ᶠ[𝓝 s]
        (fun r ↦ fderiv ℝ (fun q ↦ u q i) (x, r) (v, 0)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      have hc_i : DifferentiableAt ℝ (fun q ↦ u q i) (x, r) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, r)
          ((hu_cd.contDiffAt (hopen.mem_nhds (x := (x, r)) ⟨hx, hr⟩)).differentiableAt
            (by norm_num))
      rcases hv with rfl | rfl
      · simpa only [partialX_apply, spatialX_apply, dirX_def, dirSpaceX_def] using
          (partialX_eq_spatialX hc_i).symm
      · simpa only [partialY_apply, spatialY_apply, dirY_def, dirSpaceY_def] using
          (partialY_eq_spatialY hc_i).symm
    have h_rhs : partialT (fun q ↦ fderiv ℝ (fun r ↦ u r i) q (v, 0)) (x, s) =
        fderiv ℝ (fun q ↦ U q ⟨i.1, by omega⟩) (x, s) (v, 0) := by
      rcases hv with rfl | rfl
      · change partialT (partialX (fun r ↦ u r i)) (x, s) =
          partialX (fun q ↦ U q ⟨i.1, by omega⟩) (x, s)
        rw [← partialX_partialT_eq hcd_i]
        exact partialX_congr_nhds (Filter.eventually_of_mem (hopen.mem_nhds ⟨hx, hs⟩) hU_near)
      · change partialT (partialY (fun r ↦ u r i)) (x, s) =
          partialY (fun q ↦ U q ⟨i.1, by omega⟩) (x, s)
        rw [← partialY_partialT_eq hcd_i]
        exact partialY_congr_nhds (Filter.eventually_of_mem (hopen.mem_nhds ⟨hx, hs⟩) hU_near)
    exact (h_rhs ▸ hc_deriv).congr_of_eventuallyEq h_eq
  have hU_k_cont : ∀ k : Fin 5, ContinuousOn (fun s ↦ U (x, s) k) (Set.Ico 0 tf) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn
      (hU.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hs ↦ ⟨hx, hs⟩)
  have h_diff_U : ∀ s ∈ Set.Ioo (0 : ℝ) tf, DifferentiableAt ℝ U (x, s) := fun s hs ↦
    ((hU.mono (Set.prod_mono subset_rfl Set.Ioo_subset_Ico_self)).contDiffAt
      ((hΩ.prod (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) tf))).mem_nhds
        (x := (x, s)) ⟨hx, hs⟩)).differentiableAt (by norm_num)
  have h_lin_zero : ∀ (k : Fin 5) (a b1 b2 : ℝ) (i1 i2 : Fin 2),
      a * (b1 * fderiv ℝ (fun y ↦ u₀ y i1) x dirSpaceX +
        b2 * fderiv ℝ (fun y ↦ u₀ y i2) x dirSpaceY) - U (x, 0) k = 0 →
      (∀ s ∈ Set.Ioo (0 : ℝ) tf, partialT (fun q ↦ U q k) (x, s) +
        partialX (fun q ↦ b1 * U q ⟨i1.1, by omega⟩) (x, s) +
        partialY (fun q ↦ b2 * U q ⟨i2.1, by omega⟩) (x, s) = 0) →
      a = -1 →
      a * (b1 * fderiv ℝ (fun y ↦ u (y, t) i1) x dirSpaceX +
        b2 * fderiv ℝ (fun y ↦ u (y, t) i2) x dirSpaceY) - U (x, t) k = 0 := by
    intro k a b1 b2 i1 i2 h0 h_pde rfl
    refine eq_zero_of_Ioo_deriv_zero_Ico htf
      ((((((continuousOn_spatial_dispFromHyperbolic_Ico hΩ hu₀ (hU.of_le (by norm_num))
        hx i1 dirSpaceX).const_smul b1).add ((continuousOn_spatial_dispFromHyperbolic_Ico hΩ hu₀
          (hU.of_le (by norm_num)) hx i2 dirSpaceY).const_smul b2)).const_smul (-1 : ℝ)).sub
        (hU_k_cont k)))
      (by simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
            dispFromHyperbolic_zero]; exact h0)
      (fun s hs ↦ ?_) ht
    have hUs := h_diff_U s hs
    have hUk : DifferentiableAt ℝ (fun q ↦ U q k) (x, s) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (x, s) hUs.hasFDerivAt).differentiableAt
    let j1 : Fin 5 := ⟨i1.1, by omega⟩; let j2 : Fin 5 := ⟨i2.1, by omega⟩
    have hUi1 : DifferentiableAt ℝ (fun q ↦ U q j1) (x, s) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j1).hasFDerivAt.comp (x, s) hUs.hasFDerivAt).differentiableAt
    have hUi2 : DifferentiableAt ℝ (fun q ↦ U q j2) (x, s) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j2).hasFDerivAt.comp (x, s) hUs.hasFDerivAt).differentiableAt
    have h_Ut := hasDerivAt_time_slice hUk
    have h_pde_s := h_pde s hs
    simp_rw [← smul_eq_mul (a := b1), ← smul_eq_mul (a := b2)] at h_pde_s
    rw [partialX_const_smul b1 hUi1, partialY_const_smul b2 hUi2] at h_pde_s
    simp only [smul_eq_mul, partialX_apply, partialY_apply, dirX_def, dirY_def] at h_pde_s
    convert ((((hu_ds i1 dirSpaceX (Or.inl rfl) s hs).const_mul b1).add
      ((hu_ds i2 dirSpaceY (Or.inr rfl) s hs).const_mul b2)).const_mul (-1 : ℝ)).sub
      h_Ut using 1
    simp only [dirSpaceX_def, dirSpaceY_def] at h_pde_s ⊢; linarith
  have h_sol_k : ∀ s ∈ Set.Ioo (0 : ℝ) tf, ∀ k : Fin 5,
      partialT (fun q ↦ U q k) (x, s) + partialX (fun q ↦ fluxX cK cMu (U q) k) (x, s) +
        partialY (fun q ↦ fluxY cK cMu (U q) k) (x, s) = forcingVec (b (x, s)) k := fun s hs k ↦ by
    have hUs := h_diff_U s hs
    have hfx : DifferentiableAt ℝ (fun q ↦ fluxX cK cMu (U q)) (x, s) := by
      simp_rw [fluxX_eq_clm]; exact (fluxXCLM cK cMu).differentiableAt.comp (x, s) hUs
    have hfy : DifferentiableAt ℝ (fun q ↦ fluxY cK cMu (U q)) (x, s) := by
      simp_rw [fluxY_eq_clm]; exact (fluxYCLM cK cMu).differentiableAt.comp (x, s) hUs
    simpa only [PiLp.add_apply, ← partialT_proj k hUs, ← partialX_proj k hfx,
      ← partialY_proj k hfy] using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k)
      (hsol (x, s) ⟨hx, hs⟩)
  have hr2 := h_lin_zero 2 (-1) cK cK 0 1 (by simp [hic x hx, spatialX_apply, spatialY_apply]; ring)
    (fun s hs ↦ by simpa [fluxX_apply, fluxY_apply, forcingVec_apply] using h_sol_k s hs 2) rfl
  have hr3 := h_lin_zero 3 (-1) cMu (-cMu) 0 1
    (by simp [hic x hx, spatialX_apply, spatialY_apply]; ring)
    (fun s hs ↦ by simpa [fluxX_apply, fluxY_apply, forcingVec_apply] using h_sol_k s hs 3) rfl
  have hr4 := h_lin_zero 4 (-1) cMu cMu 1 0
    (by simp [hic x hx, spatialX_apply, spatialY_apply]; ring)
    (fun s hs ↦ by simpa [fluxX_apply, fluxY_apply, forcingVec_apply] using h_sol_k s hs 4) rfl
  have hsx : ∀ i : Fin 2, fderiv ℝ (fun y ↦ u (y, t) i) x dirSpaceX =
      partialX (fun q ↦ u q i) (x, t) := fun i ↦ (partialX_eq_spatialX
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, t) hdx)).symm
  have hsy : ∀ i : Fin 2, fderiv ℝ (fun y ↦ u (y, t) i) x dirSpaceY =
      partialY (fun q ↦ u q i) (x, t) := fun i ↦ (partialY_eq_spatialY
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, t) hdx)).symm
  ext k; fin_cases k
  · rw [hyperbolicOfDisp_apply, partialT_proj 0 hdx, hpt (x, t) ⟨hx, ht⟩]; rfl
  · rw [hyperbolicOfDisp_apply, partialT_proj 1 hdx, hpt (x, t) ⟨hx, ht⟩]; rfl
  · rw [hyperbolicOfDisp_apply, ← hsx 0, ← hsy 1]; dsimp only
    rw [show (⟨2, by omega⟩ : Fin 5) = 2 from rfl]; linear_combination hr2
  · rw [hyperbolicOfDisp_apply, ← hsx 0, ← hsy 1]; dsimp only
    rw [show (⟨3, by omega⟩ : Fin 5) = 3 from rfl]; linear_combination hr3
  · rw [hyperbolicOfDisp_apply, ← hsx 1, ← hsy 0]; dsimp only
    rw [show (⟨4, by omega⟩ : Fin 5) = 4 from rfl]; linear_combination hr4

private lemma converse_core_Ico {cK cMu : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {tf : ℝ} (htf : 0 < tf) {u₀ v₀ : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)} (hu₀ : ContDiffOn ℝ 2 u₀ Ω)
    {b : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)}
    (hU : ContDiffOn ℝ 2 U (Ω ×ˢ Set.Ico (0 : ℝ) tf))
    (hsol : IsFirstOrderSol cK cMu Ω tf (fun p ↦ forcingVec (b p)) U)
    (hic : ∀ x ∈ Ω, U (x, 0) = hyperbolicInit cK cMu u₀ v₀ x) :
    let u := dispFromHyperbolic u₀ U
    ContDiffOn ℝ 2 u (Ω ×ˢ Set.Ioo (0 : ℝ) tf) ∧
      (∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf, hyperbolicOfDisp cK cMu u p = U p) ∧
      IsElastodynamicsSol cK cMu Ω tf b u := by
  intro u
  have hg_cd : ContDiffOn ℝ 2 (fun p ↦ dispVel (U p)) (Ω ×ˢ Set.Ico (0 : ℝ) tf) := by
    simp_rw [dispVel_eq_clm]; exact dispVelCLM.contDiff.comp_contDiffOn hU
  have hu_cd : ContDiffOn ℝ 2 u (Ω ×ˢ Set.Ioo (0 : ℝ) tf) :=
    (hu₀.comp (contDiff_fst.contDiffOn (s := Ω ×ˢ Set.Ioo (0 : ℝ) tf)) (fun _ hp ↦ hp.1)).add
      (contDiffOn_integral_time_zero hΩ isOpen_Ioo Set.Ioo_subset_Ico_self ⟨le_rfl, htf⟩
        (convex_Ico 0 tf) hg_cd)
  have hopen := hΩ.prod (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) tf))
  have hpt : ∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf, partialT u p = dispVel (U p) := fun ⟨x, t⟩ hp ↦ by
    have hdu := (hu_cd.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
    have hdt := hasDerivAt_dispFromHyperbolic_time (u₀ := u₀) isOpen_Ioo Set.Ioo_subset_Ico_self
      ⟨le_rfl, htf⟩ (convex_Ico 0 tf) hU.continuousOn hp.1 hp.2
    rw [partialT_eq_deriv hdu, hdt.deriv]
  have hU_eq : ∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf, hyperbolicOfDisp cK cMu u p = U p := fun p hp ↦
    converse_u_eq_hyperbolic hΩ htf hu₀ hU hsol hic hu_cd hpt hp
  have hsol_u : IsElastodynamicsSol cK cMu Ω tf b u := by
    intro p hp
    have h_eq_nhds : hyperbolicOfDisp cK cMu u =ᶠ[𝓝 p] U :=
      Filter.eventually_of_mem (hopen.mem_nhds hp) hU_eq
    have h_pde : partialT (hyperbolicOfDisp cK cMu u) p +
        partialX (fun q ↦ fluxX cK cMu (hyperbolicOfDisp cK cMu u q)) p +
        partialY (fun q ↦ fluxY cK cMu (hyperbolicOfDisp cK cMu u q)) p = forcingVec (b p) := by
      rw [partialT_congr_nhds h_eq_nhds,
        partialX_congr_nhds (h_eq_nhds.mono fun q hq ↦ congrArg (fluxX cK cMu) hq),
        partialY_congr_nhds (h_eq_nhds.mono fun q hq ↦ congrArg (fluxY cK cMu) hq)]
      exact hsol p hp
    ext i; rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl
    · have h := hyperbolic_flux_vel_eq cK cMu hΩ hu_cd hp 0
      rw [show (⟨(0 : Fin 2).1, by omega⟩ : Fin 5) = 0 from rfl] at h
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) h_pde
      simp only [PiLp.add_apply, forcingVec_apply] at hk ⊢; linarith
    · have h := hyperbolic_flux_vel_eq cK cMu hΩ hu_cd hp 1
      rw [show (⟨(1 : Fin 2).1, by omega⟩ : Fin 5) = 1 from rfl] at h
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 1) h_pde
      simp only [PiLp.add_apply, forcingVec_apply] at hk ⊢; linarith
  exact ⟨hu_cd, hU_eq, hsol_u⟩

/-- **Converse Equivalence Theorem (`Set.Ico 0 tf` variant)**: Reconstructs a `C²` solution `u`
to `IsElastodynamicsSol` from a `C²` solution `U` to `IsFirstOrderSol` on `Ω ×ˢ Set.Ico 0 tf`. -/
theorem exists_isElastodynamicsSol_of_isFirstOrderSol_Ico {cK cMu : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {tf : ℝ} (htf : 0 < tf)
    {u₀ v₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu₀ : ContDiffOn ℝ 2 u₀ Ω)
    {b : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)}
    (hU : ContDiffOn ℝ 2 U (Ω ×ˢ Set.Ico (0 : ℝ) tf))
    (hsol : IsFirstOrderSol cK cMu Ω tf (fun p ↦ forcingVec (b p)) U)
    (hic : ∀ x ∈ Ω, U (x, 0) = hyperbolicInit cK cMu u₀ v₀ x) :
    ∃ u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2),
      ContDiffOn ℝ 2 u (Ω ×ˢ Set.Ioo (0 : ℝ) tf) ∧ IsElastodynamicsSol cK cMu Ω tf b u ∧
        (∀ x ∈ Ω, u (x, 0) = u₀ x) ∧
        (∀ x ∈ Ω, HasDerivWithinAt (fun s ↦ u (x, s)) (v₀ x) (Set.Ico (0 : ℝ) tf) 0) ∧
        (∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf, hyperbolicOfDisp cK cMu u p = U p) := by
  have hcore := converse_core_Ico hΩ htf hu₀ hU hsol hic
  refine ⟨dispFromHyperbolic u₀ U, hcore.1, hcore.2.2, fun x _ ↦ dispFromHyperbolic_zero u₀ U x,
    fun x hx ↦ ?_, hcore.2.1⟩
  have hv₀ : dispVel (U (x, 0)) = v₀ x := by ext i; rw [hic x hx]; fin_cases i <;> simp
  exact hv₀ ▸ hasDerivWithinAt_dispFromHyperbolic_zero htf hU.continuousOn hx

/-- **Converse Equivalence Theorem (open-interval extension)**: Reconstructs a `C²` solution `u`
on `Ω ×ˢ Set.Ioo (-δ) tf` matching `u₀` and two-sided `partialT u (x, 0) = v₀ x`. -/
theorem exists_isElastodynamicsSol_of_isFirstOrderSol {cK cMu : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {tf δ : ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    {u₀ v₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu₀ : ContDiffOn ℝ 2 u₀ Ω)
    {b : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)}
    (hU : ContDiffOn ℝ 2 U (Ω ×ˢ Set.Ioo (-δ) tf))
    (hsol : IsFirstOrderSol cK cMu Ω tf (fun p ↦ forcingVec (b p)) U)
    (hic : ∀ x ∈ Ω, U (x, 0) = hyperbolicInit cK cMu u₀ v₀ x) :
    ∃ u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2),
      ContDiffOn ℝ 2 u (Ω ×ˢ Set.Ioo (-δ) tf) ∧ IsElastodynamicsSol cK cMu Ω tf b u ∧
        (∀ x ∈ Ω, u (x, 0) = u₀ x) ∧ (∀ x ∈ Ω, partialT u (x, 0) = v₀ x) ∧
        (∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) tf, hyperbolicOfDisp cK cMu u p = U p) := by
  have hcore := converse_core_Ico hΩ htf hu₀ (hU.mono (Set.prod_mono subset_rfl
    fun _ ht ↦ ⟨(neg_lt_zero.mpr hδ).trans_le ht.1, ht.2⟩)) hsol hic
  have hg_cd : ContDiffOn ℝ 2 (fun p ↦ dispVel (U p)) (Ω ×ˢ Set.Ioo (-δ) tf) := by
    simp_rw [dispVel_eq_clm]; exact dispVelCLM.contDiff.comp_contDiffOn hU
  have hu_cd_open : ContDiffOn ℝ 2 (dispFromHyperbolic u₀ U) (Ω ×ˢ Set.Ioo (-δ) tf) :=
    (hu₀.comp (contDiff_fst.contDiffOn (s := Ω ×ˢ Set.Ioo (-δ) tf)) (fun _ hp ↦ hp.1)).add
      (contDiffOn_integral_time_zero hΩ isOpen_Ioo subset_rfl ⟨neg_lt_zero.mpr hδ, htf⟩
        (convex_Ioo (-δ) tf) hg_cd)
  refine ⟨dispFromHyperbolic u₀ U, hu_cd_open, hcore.2.2,
    fun x _ ↦ dispFromHyperbolic_zero u₀ U x, fun x hx ↦ ?_, hcore.2.1⟩
  have hdu := (hu_cd_open.contDiffAt ((hΩ.prod (isOpen_Ioo : IsOpen (Set.Ioo (-δ) tf))).mem_nhds
    (x := (x, (0 : ℝ))) ⟨hx, ⟨neg_lt_zero.mpr hδ, htf⟩⟩)).differentiableAt (by norm_num)
  have hdt := hasDerivAt_dispFromHyperbolic_time (u₀ := u₀) isOpen_Ioo subset_rfl
    ⟨neg_lt_zero.mpr hδ, htf⟩ (convex_Ioo (-δ) tf) hU.continuousOn hx ⟨neg_lt_zero.mpr hδ, htf⟩
  rw [partialT_eq_deriv hdu, hdt.deriv, hic x hx]; ext i; fin_cases i <;> simp
end ConverseEquivalence
/-! ### 2. Energy Conservation and Uniqueness Theorems -/
section EnergyAndUniqueness

private lemma partial_half_inner_symm (A : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5))
    (hsym : ∀ U V, ⟪U, A V⟫_ℝ = ⟪A U, V⟫_ℝ)
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hU : DifferentiableAt ℝ U p)
    (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    fderiv ℝ (fun q ↦ (1 / 2 : ℝ) * ⟪U q, A (U q)⟫_ℝ) p v =
      ⟪U p, fderiv ℝ (fun q ↦ A (U q)) p v⟫_ℝ := by
  have hAU : DifferentiableAt ℝ (fun q ↦ A (U q)) p := by
    simpa only [Function.comp_def] using A.differentiableAt.comp p hU
  rw [((hU.inner ℝ hAU).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv, smul_apply,
    fderiv_inner_apply ℝ hU hAU v, smul_eq_mul]
  have hA_fd : fderiv ℝ (fun q ↦ A (U q)) p = A ∘L fderiv ℝ U p :=
    (A.hasFDerivAt.comp p hU.hasFDerivAt).fderiv
  have hcomm : ⟪fderiv ℝ U p v, A (U p)⟫_ℝ = ⟪U p, fderiv ℝ (fun q ↦ A (U q)) p v⟫_ℝ := by
    rw [hsym, real_inner_comm, hA_fd, ContinuousLinearMap.comp_apply]
  rw [hcomm]; ring

/-- Pointwise hyperbolic energy balance:
`∂_t (1/2 ‖U‖²) + ∂_x (1/2 ⟪U, Φ_x U⟫) + ∂_y (1/2 ⟪U, Φ_y U⟫) =
⟪U, ∂_t U + ∂_x Φ_x(U) + ∂_y Φ_y(U)⟫`. -/
theorem energy_balance_pointwise (cK cMu : ℝ)
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hU : DifferentiableAt ℝ U p) :
    partialT (fun q ↦ (1 / 2 : ℝ) * ‖U q‖ ^ 2) p +
      partialX (fun q ↦ (1 / 2 : ℝ) * ⟪U q, fluxX cK cMu (U q)⟫_ℝ) p +
      partialY (fun q ↦ (1 / 2 : ℝ) * ⟪U q, fluxY cK cMu (U q)⟫_ℝ) p =
      ⟪U p, partialT U p + partialX (fun q ↦ fluxX cK cMu (U q)) p +
        partialY (fun q ↦ fluxY cK cMu (U q)) p⟫_ℝ := by
  have h_norm : partialT (fun q ↦ (1 / 2 : ℝ) * ‖U q‖ ^ 2) p = ⟪U p, partialT U p⟫_ℝ := by
    have heq : (fun q ↦ (1 / 2 : ℝ) * ‖U q‖ ^ 2) =
        fun q ↦ (1 / 2 : ℝ) * ⟪U q, (ContinuousLinearMap.id ℝ _) (U q)⟫_ℝ := by funext q; simp
    rw [heq, partialT_apply, partial_half_inner_symm (ContinuousLinearMap.id ℝ _)
      (fun A B ↦ by simp only [ContinuousLinearMap.id_apply]) hU dirT, partialT_apply]
    simp only [ContinuousLinearMap.id_apply]
  have hx : partialX (fun q ↦ (1 / 2 : ℝ) * ⟪U q, fluxX cK cMu (U q)⟫_ℝ) p =
      ⟪U p, partialX (fun q ↦ fluxX cK cMu (U q)) p⟫_ℝ := by
    simp_rw [fluxX_eq_clm]; exact partial_half_inner_symm (fluxXCLM cK cMu)
      (fun U V ↦ by simp only [← fluxX_eq_clm]; exact inner_fluxX_symm cK cMu U V) hU dirX
  have hy : partialY (fun q ↦ (1 / 2 : ℝ) * ⟪U q, fluxY cK cMu (U q)⟫_ℝ) p =
      ⟪U p, partialY (fun q ↦ fluxY cK cMu (U q)) p⟫_ℝ := by
    simp_rw [fluxY_eq_clm]; exact partial_half_inner_symm (fluxYCLM cK cMu)
      (fun U V ↦ by simp only [← fluxY_eq_clm]; exact inner_fluxY_symm cK cMu U V) hU dirY
  rw [h_norm, hx, hy, inner_add_right, inner_add_right]

/-- Vanishing velocity `(U 0, U 1) = (0, 0)` forces `⟪U, Φ_x(U)⟫ = 0`. -/
theorem inner_fluxX_eq_zero_of_vel_eq_zero (cK cMu : ℝ) {U : EuclideanSpace ℝ (Fin 5)}
    (h0 : U 0 = 0) (h1 : U 1 = 0) : ⟪U, fluxX cK cMu U⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_five, h0, h1]
/-- Vanishing velocity `(U 0, U 1) = (0, 0)` forces `⟪U, Φ_y(U)⟫ = 0`. -/
theorem inner_fluxY_eq_zero_of_vel_eq_zero (cK cMu : ℝ) {U : EuclideanSpace ℝ (Fin 5)}
    (h0 : U 0 = 0) (h1 : U 1 = 0) : ⟪U, fluxY cK cMu U⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_five, h0, h1]
/-- Homogeneous mixed boundary condition on an `x`-face (`ny = 0`) kills `⟪U, Φ_x(U)⟫`. -/
theorem inner_fluxX_eq_zero_of_bcOperator_eq_zero (cK cMu : ℝ) {nx : ℝ}
    {U : EuclideanSpace ℝ (Fin 5)} (hbc : bcOperator cK cMu nx 0 U = 0) :
    ⟪U, fluxX cK cMu U⟫_ℝ = 0 := inner_fluxX_eq_zero_of_vel_eq_zero cK cMu
  (by simpa [bcOperator_apply] using congrArg (fun w ↦ w 0) hbc)
  (by simpa [bcOperator_apply] using congrArg (fun w ↦ w 1) hbc)
/-- Homogeneous mixed boundary condition on a `y`-face (`nx = 0`) kills `⟪U, Φ_y(U)⟫`. -/
theorem inner_fluxY_eq_zero_of_bcOperator_eq_zero (cK cMu : ℝ) {ny : ℝ}
    {U : EuclideanSpace ℝ (Fin 5)} (hbc : bcOperator cK cMu 0 ny U = 0) :
    ⟪U, fluxY cK cMu U⟫_ℝ = 0 := inner_fluxY_eq_zero_of_vel_eq_zero cK cMu
  (by simpa [bcOperator_apply] using congrArg (fun w ↦ w 0) hbc)
  (by simpa [bcOperator_apply] using congrArg (fun w ↦ w 1) hbc)
/-- Open 2D coordinate rectangle `(ax, bx) × (ay, by_)`. -/
def rectOpen (ax bx ay by_ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo ax bx ∧ x 1 ∈ Set.Ioo ay by_}
theorem rectOpen_def (ax bx ay by_ : ℝ) :
    rectOpen ax bx ay by_ = {x | x 0 ∈ Set.Ioo ax bx ∧ x 1 ∈ Set.Ioo ay by_} := rfl
@[simp, grind =] theorem mem_rectOpen_iff (ax bx ay by_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rectOpen ax bx ay by_ ↔ x 0 ∈ Set.Ioo ax bx ∧ x 1 ∈ Set.Ioo ay by_ := Iff.rfl
/-- Closed 2D coordinate rectangle `[ax, bx] × [ay, by_]`. -/
def rectClosed (ax bx ay by_ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc ax bx ∧ x 1 ∈ Set.Icc ay by_}
theorem rectClosed_def (ax bx ay by_ : ℝ) :
    rectClosed ax bx ay by_ = {x | x 0 ∈ Set.Icc ax bx ∧ x 1 ∈ Set.Icc ay by_} := rfl
@[simp, grind =] theorem mem_rectClosed_iff (ax bx ay by_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rectClosed ax bx ay by_ ↔ x 0 ∈ Set.Icc ax bx ∧ x 1 ∈ Set.Icc ay by_ := Iff.rfl
/-- Embedding `ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)` sending `(x, y)` to `x e_x + y e_y`. -/
def planeVec : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight dirSpaceX +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight dirSpaceY
@[simp, grind =] theorem planeVec_apply (z : ℝ × ℝ) (i : Fin 2) :
    planeVec z i = match i with | 0 => z.1 | 1 => z.2 := by fin_cases i <;> simp [planeVec]

private lemma eq_zero_of_intervalIntegral_eq_zero_nonneg {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hc : ContinuousOn g (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    (hint : ∫ x in a..b, g x = 0) {x : ℝ} (hx : x ∈ Set.Icc a b) : g x = 0 := by
  by_contra hne
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    continuousOn_const hc (fun y hy ↦ hnn y (Set.Ioc_subset_Icc_self hy))
    ⟨x, hx, lt_of_le_of_ne (hnn x hx) (Ne.symm hne)⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, hint] at hlt
  exact lt_irrefl 0 hlt

private lemma planeVec_fderiv_dir {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hW : IsOpen W)
    {φ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ W) {s : ℝ}
    {z : ℝ × ℝ} (hz : (planeVec z, s) ∈ W) (v : ℝ × ℝ) :
    HasFDerivAt (fun w ↦ φ (planeVec w, s)) (fderiv ℝ (fun w ↦ φ (planeVec w, s)) z) z ∧
      fderiv ℝ (fun w ↦ φ (planeVec w, s)) z v = fderiv ℝ φ (planeVec z, s) (planeVec v, 0) := by
  have hd := (hφ.contDiffAt (hW.mem_nhds hz)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun w ↦ φ (planeVec w, s))
      (fderiv ℝ φ (planeVec z, s) ∘L (planeVec.toContinuousLinearMap.prod 0)) z :=
    hd.hasFDerivAt.comp z (planeVec.hasFDerivAt.prodMk (hasFDerivAt_const s z))
  refine ⟨hcomp.differentiableAt.hasFDerivAt, ?_⟩
  rw [hcomp.fderiv]; simp

private lemma rect_div_energy_zero {cK cMu ax bx ay by_ tf : ℝ} (hx : ax < bx) (hy : ay < by_)
    {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hW_open : IsOpen W)
    (hW_sub : rectClosed ax bx ay by_ ×ˢ Set.Icc (0 : ℝ) tf ⊆ W)
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)} (hU_cd : ContDiffOn ℝ 1 U W)
    (hsol : IsFirstOrderSol cK cMu (rectOpen ax bx ay by_) tf 0 U)
    (hfx_cancel : ∀ y ∈ Set.Icc ay by_, ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      ⟪U (planeVec (bx, y), s), fluxX cK cMu (U (planeVec (bx, y), s))⟫_ℝ -
        ⟪U (planeVec (ax, y), s), fluxX cK cMu (U (planeVec (ax, y), s))⟫_ℝ = 0)
    (hfy_cancel : ∀ x ∈ Set.Icc ax bx, ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      ⟪U (planeVec (x, by_), s), fluxY cK cMu (U (planeVec (x, by_), s))⟫_ℝ -
        ⟪U (planeVec (x, ay), s), fluxY cK cMu (U (planeVec (x, ay), s))⟫_ℝ = 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) tf) :
    ∫ z in Set.Icc ax bx ×ˢ Set.Icc ay by_,
      partialT (fun q ↦ (1 / 2 : ℝ) * ‖U q‖ ^ 2) (planeVec z, s) = 0 := by
  let e : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * ‖U q‖ ^ 2
  let fx : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * ⟪U q, fluxX cK cMu (U q)⟫_ℝ
  let fy : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * ⟪U q, fluxY cK cMu (U q)⟫_ℝ
  have hfx_cd : ContDiffOn ℝ 1 fx W := by
    simp_rw [fx, fluxX_eq_clm]
    exact contDiffOn_const.mul (hU_cd.inner ℝ ((fluxXCLM cK cMu).contDiff.comp_contDiffOn hU_cd))
  have hfy_cd : ContDiffOn ℝ 1 fy W := by
    simp_rw [fy, fluxY_eq_clm]
    exact contDiffOn_const.mul (hU_cd.inner ℝ ((fluxYCLM cK cMu).contDiff.comp_contDiffOn hU_cd))
  let f_x : ℝ × ℝ → ℝ := fun z ↦ fx (planeVec z, s)
  let f_y : ℝ × ℝ → ℝ := fun z ↦ fy (planeVec z, s)
  have hmap : ∀ z ∈ Set.Icc ax bx ×ˢ Set.Icc ay by_, (planeVec z, s) ∈ W := fun z hz ↦
    hW_sub ⟨⟨by simpa using hz.1, by simpa using hz.2⟩, ⟨hs.1.le, hs.2.le⟩⟩
  have hpx : ∀ z ∈ Set.Icc ax bx ×ˢ Set.Icc ay by_,
      HasFDerivAt f_x (fderiv ℝ f_x z) z ∧ fderiv ℝ f_x z (1, 0) = partialX fx (planeVec z, s) :=
    fun z hz ↦ by
      have h := planeVec_fderiv_dir hW_open hfx_cd (hmap z hz) (1, 0)
      refine ⟨h.1, h.2.trans ?_⟩
      rw [show planeVec (1, 0) = dirSpaceX by ext i; fin_cases i <;> simp]; rfl
  have hpy : ∀ z ∈ Set.Icc ax bx ×ˢ Set.Icc ay by_,
      HasFDerivAt f_y (fderiv ℝ f_y z) z ∧ fderiv ℝ f_y z (0, 1) = partialY fy (planeVec z, s) :=
    fun z hz ↦ by
      have h := planeVec_fderiv_dir hW_open hfy_cd (hmap z hz) (0, 1)
      refine ⟨h.1, h.2.trans ?_⟩
      rw [show planeVec (0, 1) = dirSpaceY by ext i; fin_cases i <;> simp]; rfl
  have hcont_div : ContinuousOn (fun z ↦ fderiv ℝ f_x z (1, 0) + fderiv ℝ f_y z (0, 1))
      (Set.Icc ax bx ×ˢ Set.Icc ay by_) :=
    (((ContDiffOn.partialX hfx_cd hW_open (m := 0) le_rfl).continuousOn.comp
      (planeVec.continuous.prodMk continuous_const).continuousOn hmap).congr
      fun z hz ↦ (hpx z hz).2).add
      (((ContDiffOn.partialY hfy_cd hW_open (m := 0) le_rfl).continuousOn.comp
        (planeVec.continuous.prodMk continuous_const).continuousOn hmap).congr
        fun z hz ↦ (hpy z hz).2)
  have hfx_sub : ContinuousOn f_x (Set.Icc (ax, ay) (bx, by_)) := by
    rw [← Set.Icc_prod_Icc]
    exact hfx_cd.continuousOn.comp (planeVec.continuous.prodMk continuous_const).continuousOn hmap
  have hfy_sub : ContinuousOn f_y (Set.Icc (ax, ay) (bx, by_)) := by
    rw [← Set.Icc_prod_Icc]
    exact hfy_cd.continuousOn.comp (planeVec.continuous.prodMk continuous_const).continuousOn hmap
  have hdiv := MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le f_x f_y
    (fderiv ℝ f_x) (fderiv ℝ f_y) (ax, ay) (bx, by_) ⟨hx.le, hy.le⟩ hfx_sub hfy_sub
    (fun z hz ↦ (hpx z ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩).1)
    (fun z hz ↦ (hpy z ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩).1)
    (by rw [Set.Icc_prod_Icc] at hcont_div; exact hcont_div.integrableOn_Icc)
  have h_bdy : (((∫ x1 in ax..bx, f_y (x1, by_)) - ∫ x1 in ax..bx, f_y (x1, ay)) +
      ∫ y1 in ay..by_, f_x (bx, y1)) - ∫ y1 in ay..by_, f_x (ax, y1) = 0 := by
    have h1 : ∫ x1 in ax..bx, f_y (x1, by_) = ∫ x1 in ax..bx, f_y (x1, ay) :=
      intervalIntegral.integral_congr fun x1 hx1 ↦ sub_eq_zero.mp <| by
        rw [Set.uIcc_of_le hx.le] at hx1
        simpa [f_y, fy, ← mul_sub] using congrArg ((1 / 2 : ℝ) * ·) (hfy_cancel x1 hx1 s hs)
    have h2 : ∫ y1 in ay..by_, f_x (bx, y1) = ∫ y1 in ay..by_, f_x (ax, y1) :=
      intervalIntegral.integral_congr fun y1 hy1 ↦ sub_eq_zero.mp <| by
        rw [Set.uIcc_of_le hy.le] at hy1
        simpa [f_x, fx, ← mul_sub] using congrArg ((1 / 2 : ℝ) * ·) (hfx_cancel y1 hy1 s hs)
    rw [h1, h2]; ring
  rw [h_bdy, ← Set.Icc_prod_Icc] at hdiv
  have h_ae :
      (fun z ↦ partialT e (planeVec z, s)) =ᵐ[volume.restrict (Set.Icc ax bx ×ˢ Set.Icc ay by_)]
        fun z ↦ -(fderiv ℝ f_x z (1, 0) + fderiv ℝ f_y z (0, 1)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := ax) (b := bx)),
      ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := ay) (b := by_)),
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    have hz' : z ∈ Set.Icc ax bx ×ˢ Set.Icc ay by_ :=
      ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
    have hUq := (hU_cd.contDiffAt (hW_open.mem_nhds (hmap z hz'))).differentiableAt one_ne_zero
    have hbal := energy_balance_pointwise cK cMu hUq
    rw [hsol (planeVec z, s) ⟨⟨by simpa using hz.1, by simpa using hz.2⟩, hs⟩,
      Pi.zero_apply, inner_zero_right] at hbal
    rw [(hpx z hz').2, (hpy z hz').2]; change partialT e (planeVec z, s) = _; linarith
  rw [MeasureTheory.integral_congr_ae h_ae, MeasureTheory.integral_neg, hdiv, neg_zero]

private lemma box_energy_eq_zero_of_flux_cancel {cK cMu ax bx ay by_ tf : ℝ} (hx : ax < bx)
    (hy : ay < by_) (_ : 0 < tf) {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hW_open : IsOpen W)
    (hW_sub : rectClosed ax bx ay by_ ×ˢ Set.Icc (0 : ℝ) tf ⊆ W)
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)} (hU_cd : ContDiffOn ℝ 1 U W)
    (hsol : IsFirstOrderSol cK cMu (rectOpen ax bx ay by_) tf 0 U)
    (hic : ∀ x ∈ rectClosed ax bx ay by_, U (x, 0) = 0)
    (hfx_cancel : ∀ y ∈ Set.Icc ay by_, ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      ⟪U (planeVec (bx, y), s), fluxX cK cMu (U (planeVec (bx, y), s))⟫_ℝ -
        ⟪U (planeVec (ax, y), s), fluxX cK cMu (U (planeVec (ax, y), s))⟫_ℝ = 0)
    (hfy_cancel : ∀ x ∈ Set.Icc ax bx, ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      ⟪U (planeVec (x, by_), s), fluxY cK cMu (U (planeVec (x, by_), s))⟫_ℝ -
        ⟪U (planeVec (x, ay), s), fluxY cK cMu (U (planeVec (x, ay), s))⟫_ℝ = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx_mem : x ∈ rectClosed ax bx ay by_)
    {t : ℝ} (ht_mem : t ∈ Set.Icc (0 : ℝ) tf) : U (x, t) = 0 := by
  rcases eq_or_lt_of_le ht_mem.1 with rfl | ht0
  · exact hic x hx_mem
  · let e : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * ‖U q‖ ^ 2
    have he_cont_val : ContinuousOn e W := continuousOn_const.mul (hU_cd.continuousOn.norm.pow 2)
    have he_diff : ∀ q ∈ W, DifferentiableAt ℝ e q := fun q hq ↦ by
      have hUq := (hU_cd.contDiffAt (hW_open.mem_nhds hq)).differentiableAt one_ne_zero
      rw [show e = fun r ↦ (1 / 2 : ℝ) * ⟪U r, U r⟫_ℝ by funext r; simp [e] ]
      exact (hUq.inner ℝ hUq).const_mul (1 / 2 : ℝ)
    have he_pt : ∀ q ∈ W, partialT e q = ⟪U q, partialT U q⟫_ℝ := fun q hq ↦ by
      have hUq := (hU_cd.contDiffAt (hW_open.mem_nhds hq)).differentiableAt one_ne_zero
      have heq : e = fun r ↦ (1 / 2 : ℝ) * ⟪U r, (ContinuousLinearMap.id ℝ _) (U r)⟫_ℝ := by
        funext r; simp [e]
      rw [heq, partialT_apply, partial_half_inner_symm (ContinuousLinearMap.id ℝ _)
        (fun A B ↦ by simp only [ContinuousLinearMap.id_apply]) hUq dirT, partialT_apply]
      simp only [ContinuousLinearMap.id_apply]
    have hU_pt_cont : ContinuousOn (fun q ↦ ⟪U q, partialT U q⟫_ℝ) W :=
      hU_cd.continuousOn.inner ((ContDiffOn.partialT hU_cd hW_open (m := 0) le_rfl).continuousOn)
    have he_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ partialT e (planeVec p.1, p.2))
        ((Set.Icc ax bx ×ˢ Set.Icc ay by_) ×ˢ Set.Icc (0 : ℝ) tf) := by
      refine (hU_pt_cont.congr fun q hq ↦ he_pt q hq).comp
        ((planeVec.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn ?_
      rintro ⟨⟨x1, y1⟩, s⟩ ⟨⟨hx1, hy1⟩, hs⟩
      exact hW_sub ⟨⟨by simpa using hx1, by simpa using hy1⟩, hs⟩
    have h_int_prod :
        Integrable (Function.uncurry fun s (z : ℝ × ℝ) ↦ partialT e (planeVec z, s))
          ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod
            (volume.restrict (Set.Icc ax bx ×ˢ Set.Icc ay by_))) := by
      have hc : IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ partialT e (planeVec p.1, p.2))
          ((Set.Icc ax bx ×ˢ Set.Icc ay by_) ×ˢ Set.Icc (0 : ℝ) tf) :=
        he_cont.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hc
      have hswap := (MeasureTheory.integrable_swap_iff
        (f := fun p : (ℝ × ℝ) × ℝ ↦ partialT e (planeVec p.1, p.2))
        (μ := volume.restrict (Set.Icc ax bx ×ˢ Set.Icc ay by_))
        (ν := volume.restrict (Set.Icc (0 : ℝ) tf))).mpr hc
      refine hswap.mono_measure (Measure.prod_mono (Measure.restrict_mono ?_ le_rfl) le_rfl)
      rw [Set.uIoc_of_le ht0.le]
      exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht_mem.2)
    have h_time0 : ∫ s in (0 : ℝ)..t,
        ∫ z in Set.Icc ax bx ×ˢ Set.Icc ay by_, partialT e (planeVec z, s) = 0 := by
      rw [intervalIntegral.integral_of_le ht0.le,
        ← Measure.restrict_congr_set (Ioo_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm)]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
        rect_div_energy_zero hx hy hW_open hW_sub hU_cd hsol hfx_cancel hfy_cancel
          ⟨hs.1, hs.2.trans_le ht_mem.2⟩
    have h_ftc : ∀ z ∈ Set.Icc ax bx ×ˢ Set.Icc ay by_,
        ∫ s in (0 : ℝ)..t, partialT e (planeVec z, s) = e (planeVec z, t) := fun z hz ↦ by
      have hz_rect : planeVec z ∈ rectClosed ax bx ay by_ := ⟨by simp [hz.1], by simp [hz.2]⟩
      have h_sub : ∀ s ∈ Set.Icc (0 : ℝ) t, (planeVec z, s) ∈ W := fun s hs ↦
        hW_sub ⟨hz_rect, ⟨hs.1, hs.2.trans ht_mem.2⟩⟩
      have hd_t : ∀ s ∈ Set.Ioo (0 : ℝ) t,
          HasDerivAt (fun r ↦ e (planeVec z, r)) (partialT e (planeVec z, s)) s := fun s hs ↦
        hasDerivAt_time_slice (he_diff (planeVec z, s) (h_sub s (Set.Ioo_subset_Icc_self hs)))
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0.le
        (he_cont_val.comp (continuous_const.prodMk continuous_id).continuousOn h_sub)
        hd_t ((he_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ by
          rw [Set.uIcc_of_le ht0.le] at hs
          exact ⟨hz, ⟨hs.1, hs.2.trans ht_mem.2⟩⟩).intervalIntegrable)
      dsimp only [Function.comp_def, id_eq] at heq
      have he0 : e (planeVec z, 0) = 0 := by simp [e, hic (planeVec z) hz_rect];
      linarith
    have he_int_zero : ∫ z in Set.Icc ax bx ×ˢ Set.Icc ay by_, e (planeVec z, t) = 0 := by
      rw [← setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) h_ftc,
        ← MeasureTheory.intervalIntegral_integral_swap h_int_prod, h_time0]
    have he_t_cont : ContinuousOn (fun z : ℝ × ℝ ↦ e (planeVec z, t))
        (Set.Icc ax bx ×ˢ Set.Icc ay by_) := he_cont_val.comp
      (planeVec.continuous.prodMk continuous_const).continuousOn
      fun z hz ↦ hW_sub ⟨⟨by simp [hz.1], by simp [hz.2]⟩, ht_mem⟩
    have h_iter : ∫ x1 in ax..bx, ∫ y1 in ay..by_, e (planeVec (x1, y1), t) = 0 := by
      rw [← he_int_zero, Measure.volume_eq_prod, setIntegral_prod _ (by
        rw [← Measure.volume_eq_prod]
        exact he_t_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
      simp only [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hy.le,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have h_outer_cont : ContinuousOn (fun x1 ↦ ∫ y1 in ay..by_, e (planeVec (x1, y1), t))
        (Set.Icc ax bx) := by
      obtain ⟨u, v, hu_open, _, hxu, hyv, huv⟩ := generalized_tube_lemma
        (isCompact_Icc : IsCompact (Set.Icc ax bx)) (isCompact_Icc : IsCompact (Set.Icc ay by_))
        (hW_open.preimage (planeVec.continuous.prodMk continuous_const))
        (fun z hz ↦ hW_sub ⟨⟨by simp [hz.1], by simp [hz.2]⟩, ht_mem⟩)
      have h_cd0 : ContDiffOn ℝ 0 (fun z : ℝ × ℝ ↦ e (planeVec z, t)) (u ×ˢ [[ay, by_]]) := by
        rw [contDiffOn_zero]; refine he_cont_val.comp
          (planeVec.continuous.prodMk continuous_const).continuousOn fun z hz ↦ huv ⟨hz.1, by
            rw [Set.uIcc_of_le hy.le] at hz; exact hyv hz.2⟩
      exact (contDiffOn_zero.mp (h_cd0.parametric_intervalIntegral hu_open)).mono hxu
    have h_inner_zero := eq_zero_of_intervalIntegral_eq_zero_nonneg hx h_outer_cont
      (fun x1 _ ↦ intervalIntegral.integral_nonneg hy.le fun y1 _ ↦ by dsimp [e]; positivity)
      h_iter hx_mem.1
    have h_e_zero := eq_zero_of_intervalIntegral_eq_zero_nonneg hy
      (he_t_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y1 hy1 ↦ ⟨hx_mem.1, hy1⟩) (fun y1 _ ↦ by dsimp [e]; positivity)
      h_inner_zero hx_mem.2
    dsimp only [Function.comp_def, id_eq] at h_e_zero
    rw [show planeVec (x 0, x 1) = x by ext i; fin_cases i <;> simp] at h_e_zero
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by dsimp [e] at h_e_zero; linarith))

/-- **Periodic Uniqueness Theorem**: Any `C¹` solution `U` to the homogeneous first-order
hyperbolic system on `ℝ² × (0, t_f)` with `IsAxisPeriodic Lx Ly tf U` (`0 < Lx`, `0 < Ly`) and
zero initial data `U(x, 0) = 0` vanishes identically on `ℝ² × [0, t_f]`. -/
theorem eq_zero_of_isFirstOrderSol_periodic {cK cMu Lx Ly tf : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (htf : 0 < tf) {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hW_open : IsOpen W)
    (hW_sub : Set.univ ×ˢ Set.Icc (0 : ℝ) tf ⊆ W)
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)} (hU_cd : ContDiffOn ℝ 1 U W)
    (hsol : IsFirstOrderSol cK cMu Set.univ tf 0 U) (hper : IsAxisPeriodic Lx Ly tf U)
    (hic : ∀ x, U (x, 0) = 0) {x : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) tf) : U (x, t) = 0 := by
  have hbox : ∀ y ∈ rectClosed 0 Lx 0 Ly, ∀ s ∈ Set.Icc (0 : ℝ) tf, U (y, s) = 0 :=
    fun y hy s hs ↦ box_energy_eq_zero_of_flux_cancel hLx hLy htf hW_open
      (Subset.trans (Set.prod_mono (subset_univ _) subset_rfl) hW_sub) hU_cd
      (fun q hq ↦ hsol q ⟨trivial, hq.2⟩) (fun z _ ↦ hic z)
      (fun y1 _ s1 hs1 ↦ by
        have h1 := hper.1 (planeVec (0, y1)) s1 hs1
        rw [show planeVec (0, y1) + Lx • dirSpaceX = planeVec (Lx, y1) by
          ext i; fin_cases i <;> simp] at h1
        rw [h1, sub_self])
      (fun x1 _ s1 hs1 ↦ by
        have h2 := hper.2 (planeVec (x1, 0)) s1 hs1
        rw [show planeVec (x1, 0) + Ly • dirSpaceY = planeVec (x1, Ly) by
          ext i; fin_cases i <;> simp] at h2
        rw [h2, sub_self]) hy hs
  have hIoo : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ s ∈ Set.Ioo (0 : ℝ) tf, U (z, s) = 0 := by
    intro z s hs
    have hpx : Function.Periodic (fun r ↦ U (z + (r - z 0) • dirSpaceX, s)) Lx := fun r ↦ by
      dsimp only
      rw [show z + (r + Lx - z 0) • dirSpaceX = z + (r - z 0) • dirSpaceX + Lx • dirSpaceX by
        ext i; fin_cases i <;> simp]
      exact hper.1 (z + (r - z 0) • dirSpaceX) s hs
    obtain ⟨rx, hrx_mem, hrx_eq⟩ := hpx.exists_mem_Ico₀ hLx (z 0)
    have hpy : Function.Periodic
        (fun r ↦ U (z + (rx - z 0) • dirSpaceX + (r - z 1) • dirSpaceY, s)) Ly := fun r ↦ by
      dsimp only
      rw [show z + (rx - z 0) • dirSpaceX + (r + Ly - z 1) • dirSpaceY =
          z + (rx - z 0) • dirSpaceX + (r - z 1) • dirSpaceY + Ly • dirSpaceY by
        ext i; fin_cases i <;> simp]
      exact hper.2 (z + (rx - z 0) • dirSpaceX + (r - z 1) • dirSpaceY) s hs
    obtain ⟨ry, hry_mem, hry_eq⟩ := hpy.exists_mem_Ico₀ hLy (z 1)
    rw [show U (z, s) = U (z + (rx - z 0) • dirSpaceX, s) by simpa using hrx_eq,
      show U (z + (rx - z 0) • dirSpaceX, s) =
        U (z + (rx - z 0) • dirSpaceX + (ry - z 1) • dirSpaceY, s) by simpa using hry_eq]
    refine hbox _ ⟨⟨by simp [hrx_mem.1], by simp [hrx_mem.2.le]⟩,
      ⟨by simp [hry_mem.1], by simp [hry_mem.2.le]⟩⟩ s ⟨hs.1.le, hs.2.le⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact hic x
  rcases eq_or_lt_of_le ht.2 with httf_eq | httf
  · rw [httf_eq]
    have hcont : ContinuousOn (fun s ↦ U (x, s)) (Set.Icc 0 tf) :=
      hU_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦
        hW_sub ⟨trivial, hs⟩
    have h_mem : Set.Ioo (0 : ℝ) tf ∈ 𝓝[<] tf := Ioo_mem_nhdsLT htf
    exact tendsto_nhds_unique ((hcont tf ⟨htf.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset h_mem Set.Ioo_subset_Icc_self)))
      (tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem h_mem fun s hs ↦ (hIoo x s hs).symm))
  · exact hIoo x t ⟨ht0, httf⟩

/-- **Rectangular Dirichlet Uniqueness Theorem**: Any `C¹` solution `U` to the homogeneous
first-order hyperbolic system on `(ax, bx) × (ay, by_) × (0, t_f)` with vanishing velocity
`U 0 = 0 ∧ U 1 = 0` on the boundary faces and `U(x, 0) = 0` vanishes identically on
`[ax, bx] × [ay, by_] × [0, t_f]`. -/
theorem eq_zero_of_isFirstOrderSol_dirichlet_box {cK cMu ax bx ay by_ tf : ℝ} (hx : ax < bx)
    (hy : ay < by_) (htf : 0 < tf) {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hW_open : IsOpen W)
    (hW_sub : rectClosed ax bx ay by_ ×ˢ Set.Icc (0 : ℝ) tf ⊆ W)
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)} (hU_cd : ContDiffOn ℝ 1 U W)
    (hsol : IsFirstOrderSol cK cMu (rectOpen ax bx ay by_) tf 0 U)
    (hic : ∀ x ∈ rectClosed ax bx ay by_, U (x, 0) = 0)
    (hbc : ∀ x ∈ frontier (rectClosed ax bx ay by_), ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      U (x, s) 0 = 0 ∧ U (x, s) 1 = 0) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_mem : x ∈ rectClosed ax bx ay by_) {t : ℝ} (ht_mem : t ∈ Set.Icc (0 : ℝ) tf) :
    U (x, t) = 0 := by
  have hcl : IsClosed (rectClosed ax bx ay by_) :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  have hfr : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ rectClosed ax bx ay by_ →
      (z 0 = ax ∨ z 0 = bx ∨ z 1 = ay ∨ z 1 = by_) → z ∈ frontier (rectClosed ax bx ay by_) := by
    intro z hz hface; rw [hcl.frontier_eq]; refine ⟨hz, fun hint ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hint
    have hmem : ∀ w, dist w z < ε → w ∈ rectClosed ax bx ay by_ := fun _ hw ↦
      interior_subset (hball hw)
    have h_half : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
        dist (z - (ε / 2) • v) z < ε ∧ dist (z + (ε / 2) • v) z < ε := fun v hv ↦ by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, add_sub_cancel_left, norm_neg,
        norm_smul, Real.norm_of_nonneg (half_pos hε).le, hv, mul_one]
      exact ⟨half_lt_self hε, half_lt_self hε⟩
    have hnx : ‖dirSpaceX‖ = 1 := by simp [dirSpaceX_def]
    have hny : ‖dirSpaceY‖ = 1 := by simp [dirSpaceY_def]
    rcases hface with h | h | h | h
    · have h1 := (hmem _ (h_half dirSpaceX hnx).1).1.1; simp at h1; linarith
    · have h1 := (hmem _ (h_half dirSpaceX hnx).2).1.2; simp at h1; linarith
    · have h1 := (hmem _ (h_half dirSpaceY hny).1).2.1; simp at h1; linarith
    · have h1 := (hmem _ (h_half dirSpaceY hny).2).2.2; simp at h1; linarith
  refine box_energy_eq_zero_of_flux_cancel hx hy htf hW_open hW_sub hU_cd hsol hic
    (fun y hy_mem s hs ↦ ?_) (fun x1 hx1_mem s hs ↦ ?_) hx_mem ht_mem
  · have hr := hbc (planeVec (bx, y)) (hfr _ ⟨by simp [hx.le], by simpa using hy_mem⟩
      (Or.inr (Or.inl (by simp)))) s hs
    have hl := hbc (planeVec (ax, y)) (hfr _ ⟨by simp [hx.le], by simpa using hy_mem⟩
      (Or.inl (by simp))) s hs
    rw [inner_fluxX_eq_zero_of_vel_eq_zero cK cMu hr.1 hr.2,
      inner_fluxX_eq_zero_of_vel_eq_zero cK cMu hl.1 hl.2, sub_zero]
  · have ht := hbc (planeVec (x1, by_)) (hfr _ ⟨by simpa using hx1_mem, by simp [hy.le]⟩
      (Or.inr (Or.inr (Or.inr (by simp))))) s hs
    have hb := hbc (planeVec (x1, ay)) (hfr _ ⟨by simpa using hx1_mem, by simp [hy.le]⟩
      (Or.inr (Or.inr (Or.inl (by simp))))) s hs
    rw [inner_fluxY_eq_zero_of_vel_eq_zero cK cMu ht.1 ht.2,
      inner_fluxY_eq_zero_of_vel_eq_zero cK cMu hb.1 hb.2, sub_zero]

/-- **Rectangular Dirichlet Uniqueness via `bcOperator`**: Face-normal formulation using
`bcOperator cK cMu (±1, 0)` and `bcOperator cK cMu (0, ±1)` on the four box edges. -/
theorem eq_zero_of_isFirstOrderSol_dirichlet_box_faces {cK cMu ax bx ay by_ tf : ℝ}
    (hx : ax < bx) (hy : ay < by_) (htf : 0 < tf) {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hW_open : IsOpen W) (hW_sub : rectClosed ax bx ay by_ ×ˢ Set.Icc (0 : ℝ) tf ⊆ W)
    {U : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5)} (hU_cd : ContDiffOn ℝ 1 U W)
    (hsol : IsFirstOrderSol cK cMu (rectOpen ax bx ay by_) tf 0 U)
    (hic : ∀ x ∈ rectClosed ax bx ay by_, U (x, 0) = 0)
    (hleft : ∀ y ∈ Set.Icc ay by_, ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      bcOperator cK cMu (-1) 0 (U (planeVec (ax, y), s)) = 0)
    (hright : ∀ y ∈ Set.Icc ay by_, ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      bcOperator cK cMu 1 0 (U (planeVec (bx, y), s)) = 0)
    (hbot : ∀ x ∈ Set.Icc ax bx, ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      bcOperator cK cMu 0 (-1) (U (planeVec (x, ay), s)) = 0)
    (htop : ∀ x ∈ Set.Icc ax bx, ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      bcOperator cK cMu 0 1 (U (planeVec (x, by_), s)) = 0) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_mem : x ∈ rectClosed ax bx ay by_) {t : ℝ} (ht_mem : t ∈ Set.Icc (0 : ℝ) tf) :
    U (x, t) = 0 :=
  box_energy_eq_zero_of_flux_cancel hx hy htf hW_open hW_sub hU_cd hsol hic
    (fun y hy_mem s hs ↦ by rw [inner_fluxX_eq_zero_of_bcOperator_eq_zero cK cMu
      (hright y hy_mem s hs), inner_fluxX_eq_zero_of_bcOperator_eq_zero cK cMu
      (hleft y hy_mem s hs), sub_zero])
    (fun x1 hx1_mem s hs ↦ by rw [inner_fluxY_eq_zero_of_bcOperator_eq_zero cK cMu
      (htop x1 hx1_mem s hs), inner_fluxY_eq_zero_of_bcOperator_eq_zero cK cMu
      (hbot x1 hx1_mem s hs), sub_zero]) hx_mem ht_mem

end EnergyAndUniqueness
end Papers.arxiv_2408_01081.Elastodynamics
end
