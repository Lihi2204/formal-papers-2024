module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya and Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814 (2024-01-16),
   https://arxiv.org/abs/2401.08814v6. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
public import Papers.arxiv_2401_08814.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Conservation Law, Moving-Boundary Calculus, and Jump Conditions for Burgers

Analytical equivalence between the integral conservation law, moving-boundary Leibniz transport,
piecewise classical PDE recovery, and Rankine–Hugoniot jump conditions for the Burgers equation in
Kouskiya and Acharya, *Inviscid Burgers as a degenerate elliptic problem* (`arXiv:2401.08814v6`,
`new_appendix.tex`). This module covers `ConservationLawAndLeibniz`
and `ConservationLawImplications`; `WeakFormJump` and `MultiInterfaceConservation` carry the
remaining sections of Appendix C.

## Main declarations

* `burgersGeneralFlux`, `burgersGeneralFlux_zero_visc`, `IsIntegralConservationOn`:
  advective-diffusive flux $\tilde{F}(u) = \frac{1}{2} u^2 - \nu\,\partial_x u$ (bridging at
  $\nu = 0$ to `TauCeti.PDE.burgersFlux`) and the spatial-interval conservation law.
* `pullbackSpatialIntegral_eq`, `hasDerivAt_pullbackSpatialIntegral_eq_reduction`,
  `hasDerivAt_movingIntervalIntegral`:
  pullback change-of-variables, reference-interval derivative decomposition, and moving-boundary
  Leibniz/Reynolds transport theorem.
* `hasDerivAt_splitInterfaceIntegral`, `eliminate_interface_conservation`,
  `rankineHugoniot_of_isIntegralConservationOn`, `rankineHugoniot_inviscid_bridges`,
  `pde_of_isIntegralConservationOn_smooth`,
  `isClassicalConservationSolution_of_isIntegralConservationOn_zero_visc`:
  partitioned time derivative across $x = s(t)$, elimination identity, shrinking-interval
  Rankine–Hugoniot jump condition (bridged to `TauCeti.PDE.rankineHugoniotSpeed` and
  `MeasureTheory.SatisfiesRankineHugoniot`), and pointwise PDE recovery in smooth subdomains.

## Source correspondence

- Source paper: `new_appendix.tex` (`arXiv:2401.08814v6`).
- `\label{sec:conservation_law}`, `\label{eq:domain_appendix}`:
  `burgersGeneralFlux`, `burgersGeneralFlux_zero_visc`, `IsIntegralConservationOn`.
- `\label{eq:reduction}`, `\label{eq:leibniz}`:
  `pullbackSpatialIntegral_eq`, `hasDerivAt_pullbackSpatialIntegral_eq_reduction`,
  `hasDerivAt_movingIntervalIntegral`.
- `\label{eq:subdomain}`, `\label{eq:burger_conservation}`:
  `hasDerivAt_splitInterfaceIntegral`, `eliminate_interface_conservation`,
  `rankineHugoniot_of_isIntegralConservationOn`, `rankineHugoniot_inviscid_bridges`,
  `pde_of_isIntegralConservationOn_smooth`,
  `isClassicalConservationSolution_of_isIntegralConservationOn_zero_visc`.

## Formalization Notes

None (the sign typo in `\label{eq:int_conv_u}` is formalized in `MultiInterfaceConservation`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08814

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

/-! ### Flux, integral conservation law, and moving-boundary calculus -/

section ConservationLawAndLeibniz

/-- Advective-diffusive Burgers momentum flux
$\tilde{F}(u)(x, t) = \frac{1}{2} u(x, t)^2 - \nu\,\partial_x u(x, t)$ with viscosity parameter
$\nu \in \mathbb{R}$. -/
def burgersGeneralFlux (ν : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (u (x, t)) ^ 2 / 2 - ν * partialX u x t

/-- Definitional expansion of `burgersGeneralFlux`. -/
theorem burgersGeneralFlux_def (ν : ℝ) (u : ℝ × ℝ → ℝ) :
    burgersGeneralFlux ν u = fun x t ↦ (u (x, t)) ^ 2 / 2 - ν * partialX u x t := (rfl)

/-- Pointwise evaluation of `burgersGeneralFlux`. -/
@[simp, grind =]
theorem burgersGeneralFlux_apply (ν : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    burgersGeneralFlux ν u x t = (u (x, t)) ^ 2 / 2 - ν * partialX u x t := (rfl)

/-- In the inviscid limit $\nu = 0$, `burgersGeneralFlux` coincides with the canonical inviscid
Burgers flux `TauCeti.PDE.burgersFlux`. -/
theorem burgersGeneralFlux_zero_visc (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    burgersGeneralFlux 0 u x t = TauCeti.PDE.burgersFlux (u (x, t)) := by
  rw [burgersGeneralFlux_apply, TauCeti.PDE.burgersFlux_apply]; ring

/-- Spatial-interval integral conservation law on $(x_l, x_r) \times (t_0, t_1)$: for every fixed
spatial subinterval $(l, r) \subset (x_l, x_r)$ and every $t \in (t_0, t_1)$,
$\frac{d}{dt}\int_l^r u(x, t)\,dx + (\tilde{F}(u)(r, t) - \tilde{F}(u)(l, t)) = 0$. -/
def IsIntegralConservationOn (ν xl xr t0 t1 : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ l r, xl < l → l < r → r < xr → ∀ t ∈ Set.Ioo t0 t1,
    HasDerivAt (fun τ ↦ ∫ x in l..r, u (x, τ))
      (-(burgersGeneralFlux ν u r t - burgersGeneralFlux ν u l t)) t

/-- Definitional characterization of `IsIntegralConservationOn`. -/
@[simp, grind =]
theorem isIntegralConservationOn_iff {ν xl xr t0 t1 : ℝ} {u : ℝ × ℝ → ℝ} :
    IsIntegralConservationOn ν xl xr t0 t1 u ↔
      ∀ l r, xl < l → l < r → r < xr → ∀ t ∈ Set.Ioo t0 t1,
        HasDerivAt (fun τ ↦ ∫ x in l..r, u (x, τ))
          (-(burgersGeneralFlux ν u r t - burgersGeneralFlux ν u l t)) t := (Iff.rfl)

private lemma intervalIntegral_congr_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegrable_congr_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact ((hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun h
    measurableSet_Ioo

private lemma exists_thickening_rect {a b t : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hseg : ∀ x ∈ uIcc a b, (x, t) ∈ U) :
    ∃ ε > 0,
      Set.Icc (min a b - ε / 2) (max a b + ε / 2) ×ˢ Set.Icc (t - ε / 2) (t + ε / 2) ⊆ U := by
  obtain ⟨ε, hε, hth⟩ := (isCompact_uIcc.prod isCompact_singleton).exists_thickening_subset_open hU
    (by rintro ⟨x, τ⟩ ⟨hx, hτ⟩; simp only [mem_singleton_iff] at hτ; rw [hτ]; exact hseg x hx)
  refine ⟨ε, hε, fun ⟨x, τ⟩ ⟨hx, hτ⟩ ↦ hth <| Metric.mem_thickening_iff.mpr
    ⟨(max (min a b) (min (max a b) x), t), ⟨⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩,
      rfl⟩, ?_⟩⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hτ_le : |τ - t| ≤ ε / 2 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine max_lt ?_ (by linarith)
  rcases le_total x (min a b) with h1 | h2
  · rw [min_eq_right (h1.trans min_le_max), max_eq_left h1, abs_of_nonpos (sub_nonpos.mpr h1)]
    linarith [hx.1]
  · rcases le_total x (max a b) with h3 | h4
    · rw [min_eq_right h3, max_eq_right h2, sub_self, abs_zero]; linarith
    · rw [min_eq_left h4, max_eq_right min_le_max, abs_of_nonneg (sub_nonneg.mpr h4)]
      linarith [hx.2]

private lemma c1_props_of_contDiffAt {S : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hu : ∀ p ∈ S, ContDiffAt ℝ 1 u p) :
    ContinuousOn u S ∧
      (∀ p ∈ S, HasFDerivAt u (fderiv ℝ u p) p) ∧
      (∀ p ∈ S, HasDerivAt (fun y ↦ u (y, p.2)) (partialX u p.1 p.2) p.1) ∧
      (∀ p ∈ S, HasDerivAt (fun s ↦ u (p.1, s)) (partialT u p.1 p.2) p.2) ∧
      ContinuousOn (fun p ↦ partialX u p.1 p.2) S ∧
      ContinuousOn (fun p ↦ partialT u p.1 p.2) S := by
  have hdx : ∀ q, DifferentiableAt ℝ u q →
      HasDerivAt (fun y ↦ u (y, q.2)) (fderiv ℝ u q (1, 0)) q.1 := fun q hq ↦
    hq.hasFDerivAt.comp_hasDerivAt q.1
      (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))
  have hdt : ∀ q, DifferentiableAt ℝ u q →
      HasDerivAt (fun s ↦ u (q.1, s)) (fderiv ℝ u q (0, 1)) q.2 := fun q hq ↦
    hq.hasFDerivAt.comp_hasDerivAt q.2
      (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))
  refine ⟨fun p hp ↦ (hu p hp).continuousAt.continuousWithinAt,
    fun p hp ↦ ((hu p hp).differentiableAt one_ne_zero).hasFDerivAt,
    fun p hp ↦ by
      have hd := hdx p ((hu p hp).differentiableAt one_ne_zero); rwa [partialX_apply, hd.deriv],
    fun p hp ↦ by
      have hd := hdt p ((hu p hp).differentiableAt one_ne_zero); rwa [partialT_apply, hd.deriv],
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · exact ((((hu p hp).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).congr
      (by filter_upwards [(hu p hp).eventually (by simp)] with q hq
          rw [partialX_apply, (hdx q (hq.differentiableAt one_ne_zero)).deriv])).continuousWithinAt
  · exact ((((hu p hp).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).congr
      (by filter_upwards [(hu p hp).eventually (by simp)] with q hq
          rw [partialT_apply, (hdt q (hq.differentiableAt one_ne_zero)).deriv])).continuousWithinAt

/-- Pullback change-of-variables identity: for any map $\hat{x} : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ whose spatial slice $\xi \mapsto \hat{x}(\xi, t)$ is continuously differentiable on
$[0, 1]$ with $\hat{x}(0, t) = a(t)$ and $\hat{x}(1, t) = b(t)$,
$\int_{a(t)}^{b(t)} u(x, t)\,dx =
  \int_0^1 u(\hat{x}(\xi, t), t)\,\partial_\xi \hat{x}(\xi, t)\,d\xi$. -/
theorem pullbackSpatialIntegral_eq {u xHat : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {t : ℝ}
    (hx_deriv : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun η ↦ xHat (η, t)) (partialX xHat ξ t) ξ)
    (hx_cont : ContinuousOn (fun ξ ↦ partialX xHat ξ t) (Set.Icc 0 1))
    (ha : xHat (0, t) = a t) (hb : xHat (1, t) = b t)
    (hu : ContinuousOn (fun x ↦ u (x, t)) ((fun ξ ↦ xHat (ξ, t)) '' Set.Icc 0 1)) :
    (∫ x in a t..b t, u (x, t)) =
      ∫ ξ in (0 : ℝ)..1, u (xHat (ξ, t), t) * partialX xHat ξ t := by
  have huIcc : uIcc (0 : ℝ) 1 = Set.Icc 0 1 := uIcc_of_le zero_le_one
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1)
    (f := fun η ↦ xHat (η, t)) (f' := fun η ↦ partialX xHat η t) (g := fun x ↦ u (x, t))
    (by rwa [huIcc]) (by rwa [huIcc]) (by rwa [huIcc])
  rw [ha, hb] at hsub; exact hsub.symm

private lemma partialX_partialT_eq_partialT_partialX {xHat : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 xHat p) :
    partialX (fun q ↦ partialT xHat q.1 q.2) p.1 p.2 =
      partialT (fun q ↦ partialX xHat q.1 q.2) p.1 p.2 := by
  have hdf := (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev_t : (fun y ↦ partialT xHat y p.2) =ᶠ[𝓝 p.1] fun y ↦ fderiv ℝ xHat (y, p.2) (0, 1) := by
    filter_upwards [(continuous_id'.prodMk continuous_const).continuousAt.eventually
      (hx.eventually (by norm_num))] with y hy
    rw [partialT_apply]
    exact ((hy.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt p.2
      (HasDerivAt.prodMk (hasDerivAt_const p.2 y) (hasDerivAt_id' p.2))).deriv
  have hev_x : (fun s ↦ partialX xHat p.1 s) =ᶠ[𝓝 p.2] fun s ↦ fderiv ℝ xHat (p.1, s) (1, 0) := by
    filter_upwards [(continuous_const.prodMk continuous_id').continuousAt.eventually
      (hx.eventually (by norm_num))] with s hs
    rw [partialX_apply]
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt p.1
      (HasDerivAt.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 s))).deriv
  have hd1 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt p.1
    (hdf.hasFDerivAt.comp_hasDerivAt p.1
      (HasDerivAt.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)))
  have hd2 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt p.2
    (hdf.hasFDerivAt.comp_hasDerivAt p.2
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)))
  rw [partialX_apply, partialT_apply, (hd1.congr_of_eventuallyEq hev_t).deriv,
    (hd2.congr_of_eventuallyEq hev_x).deriv]
  exact (hx.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

/-- Reference-interval pullback reduction identity: for a $C^2$ pullback map
$\hat{x} : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and a $C^1$ field $u$ on an open
neighborhood $U$ containing the image of $[0, 1] \times [t - \delta, t + \delta]$,
$\frac{d}{dt}\int_0^1 u(\hat{x}(\xi, t), t)\,\partial_\xi \hat{x}(\xi, t)\,d\xi
  = \int_0^1 \partial_\xi\bigl(u(\hat{x}(\xi, t), t)\,\partial_t \hat{x}(\xi, t)\bigr)\,d\xi
    + \int_0^1 \partial_t u(\hat{x}(\xi, t), t)\,\partial_\xi \hat{x}(\xi, t)\,d\xi$,
and when $\hat{x}(0, \tau) = a(\tau)$ and $\hat{x}(1, \tau) = b(\tau)$, the two terms evaluate to
$u(b(t), t)\,b'(t) - u(a(t), t)\,a'(t)$ and $\int_{a(t)}^{b(t)} \partial_t u(x, t)\,dx$. -/
theorem hasDerivAt_pullbackSpatialIntegral_eq_reduction {u xHat : ℝ × ℝ → ℝ} {a b : ℝ → ℝ}
    {t δ a' b' : ℝ} {U : Set (ℝ × ℝ)} (hδ : 0 < δ) (hU : IsOpen U)
    (hx_c2 : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t - δ) (t + δ), ContDiffAt ℝ 2 xHat q)
    (hx_maps : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t - δ) (t + δ), (xHat q, q.2) ∈ U)
    (hu_c1 : ∀ p ∈ U, ContDiffAt ℝ 1 u p)
    (ha_eq : ∀ τ ∈ Set.Icc (t - δ) (t + δ), xHat (0, τ) = a τ)
    (hb_eq : ∀ τ ∈ Set.Icc (t - δ) (t + δ), xHat (1, τ) = b τ)
    (ha_deriv : HasDerivAt a a' t) (hb_deriv : HasDerivAt b b' t) :
    let uPull : ℝ × ℝ → ℝ := fun q ↦ u (xHat q, q.2) * partialT xHat q.1 q.2
    HasDerivAt (fun τ ↦ ∫ ξ in (0 : ℝ)..1, u (xHat (ξ, τ), τ) * partialX xHat ξ τ)
      ((∫ ξ in (0 : ℝ)..1, partialX uPull ξ t) +
        ∫ ξ in (0 : ℝ)..1, partialT u (xHat (ξ, t)) t * partialX xHat ξ t) t ∧
    (∫ ξ in (0 : ℝ)..1, partialX uPull ξ t) = u (b t, t) * b' - u (a t, t) * a' ∧
    (∫ ξ in (0 : ℝ)..1, partialT u (xHat (ξ, t)) t * partialX xHat ξ t) =
      ∫ x in a t..b t, partialT u x t := by
  intro uPull
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t - δ) (t + δ)
  obtain ⟨hx_c, _, hx_dx, hx_dt, hx_px_c, hx_pt_c⟩ :=
    c1_props_of_contDiffAt (S := K) fun q hq ↦ (hx_c2 q hq).of_le one_le_two
  obtain ⟨hu_c, hu_fd, hu_dx, hu_dt, hu_px_c, hu_pt_c⟩ := c1_props_of_contDiffAt hu_c1
  have hpt_c1 : ∀ q ∈ K, ContDiffAt ℝ 1 (fun r ↦ partialT xHat r.1 r.2) q := fun q hq ↦
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp q
      ((hx_c2 q hq).fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq
      (by filter_upwards [(hx_c2 q hq).eventually (by norm_num)] with r hr
          rw [partialT_apply]
          exact ((hr.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt r.2
            (HasDerivAt.prodMk (hasDerivAt_const r.2 r.1) (hasDerivAt_id' r.2))).deriv)
  have hpx_c1 : ∀ q ∈ K, ContDiffAt ℝ 1 (fun r ↦ partialX xHat r.1 r.2) q := fun q hq ↦
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp q
      ((hx_c2 q hq).fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq
      (by filter_upwards [(hx_c2 q hq).eventually (by norm_num)] with r hr
          rw [partialX_apply]
          exact ((hr.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt r.1
            (HasDerivAt.prodMk (hasDerivAt_id' r.1) (hasDerivAt_const r.1 r.2))).deriv)
  obtain ⟨_, _, hpt_dx, _, hpt_px_c, _⟩ := c1_props_of_contDiffAt hpt_c1
  obtain ⟨_, _, _, hpx_dt, _, hpx_pt_c⟩ := c1_props_of_contDiffAt hpx_c1
  have ht_mem : t ∈ Set.Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hmap_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (xHat q, q.2)) K := hx_c.prodMk continuousOn_snd
  have hemb : ContinuousOn (fun η : ℝ ↦ (η, t)) (Set.Icc 0 1) :=
    continuousOn_id.prodMk continuousOn_const
  have huPull_dx : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun η ↦ uPull (η, t))
      ((partialX u (xHat (ξ, t)) t * partialX xHat ξ t) * partialT xHat ξ t +
        u (xHat (ξ, t), t) * partialX (fun r ↦ partialT xHat r.1 r.2) ξ t) ξ := fun ξ hξ ↦
    (HasDerivAt.comp (h₂ := fun y ↦ u (y, t)) (h := fun η ↦ xHat (η, t)) ξ
      (hu_dx (xHat (ξ, t), t) (hx_maps (ξ, t) ⟨hξ, ht_mem⟩))
      (hx_dx (ξ, t) ⟨hξ, ht_mem⟩)).mul (hpt_dx (ξ, t) ⟨hξ, ht_mem⟩)
  have huPull_px_eq : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, partialX uPull ξ t =
      (partialX u (xHat (ξ, t)) t * partialX xHat ξ t) * partialT xHat ξ t +
        u (xHat (ξ, t), t) * partialX (fun r ↦ partialT xHat r.1 r.2) ξ t :=
    fun ξ hξ ↦ by rw [partialX_apply, (huPull_dx ξ hξ).deriv]
  have ha'_eq : partialT xHat 0 t = a' :=
    (hx_dt (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht_mem⟩).unique (ha_deriv.congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) (ha_eq ·)))
  have hb'_eq : partialT xHat 1 t = b' :=
    (hx_dt (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht_mem⟩).unique (hb_deriv.congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) (hb_eq ·)))
  have hc_px : ContinuousOn (fun η ↦ partialX uPull η t) (Set.Icc 0 1) :=
    (((((hu_px_c.comp hmap_cont hx_maps).mul hx_px_c).mul hx_pt_c).add
      ((hu_c.comp hmap_cont hx_maps).mul hpt_px_c)).comp hemb fun η hη ↦ ⟨hη, ht_mem⟩).congr
      huPull_px_eq
  have hfirst_int : (∫ ξ in (0 : ℝ)..1, partialX uPull ξ t) =
      u (b t, t) * b' - u (a t, t) * a' := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (((hu_c.comp hmap_cont hx_maps).mul hx_pt_c).comp hemb fun η hη ↦ ⟨hη, ht_mem⟩)
      (fun ξ hξ ↦ (huPull_dx ξ (Ioo_subset_Icc_self hξ)).congr_deriv
        (huPull_px_eq ξ (Ioo_subset_Icc_self hξ)).symm)
      (hc_px.intervalIntegrable_of_Icc zero_le_one)]
    simp only [Function.comp_apply, Pi.mul_apply, ha_eq t ht_mem, hb_eq t ht_mem, ha'_eq, hb'_eq]
  have hsecond_int : (∫ ξ in (0 : ℝ)..1, partialT u (xHat (ξ, t)) t * partialX xHat ξ t) =
      ∫ x in a t..b t, partialT u x t :=
    (pullbackSpatialIntegral_eq (u := fun p ↦ partialT u p.1 p.2)
      (fun ξ hξ ↦ hx_dx (ξ, t) ⟨hξ, ht_mem⟩) (hx_px_c.comp hemb fun ξ hξ ↦ ⟨hξ, ht_mem⟩)
      (ha_eq t ht_mem) (hb_eq t ht_mem) (by
        rintro _ ⟨ξ, hξ, rfl⟩
        exact (ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ partialT u p.1 p.2)
          (f := fun y : ℝ ↦ (y, t))
          ((hu_pt_c (xHat (ξ, t), t) (hx_maps (ξ, t) ⟨hξ, ht_mem⟩)).continuousAt
            (hU.mem_nhds (hx_maps (ξ, t) ⟨hξ, ht_mem⟩)))
          (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt)).symm
  let G : ℝ → ℝ → ℝ := fun ε ξ ↦ u (xHat (ξ, t + ε), t + ε) * partialX xHat ξ (t + ε)
  let G' : ℝ → ℝ → ℝ := fun ε ξ ↦
    (partialX u (xHat (ξ, t + ε)) (t + ε) * partialT xHat ξ (t + ε) +
      partialT u (xHat (ξ, t + ε)) (t + ε)) * partialX xHat ξ (t + ε) +
      u (xHat (ξ, t + ε), t + ε) * partialT (fun r ↦ partialX xHat r.1 r.2) ξ (t + ε)
  have hshift : MapsTo (fun p : ℝ × ℝ ↦ (p.2, t + p.1))
      (Set.Icc (-δ) δ ×ˢ Set.Icc (0 : ℝ) 1) K :=
    fun p hp ↦ ⟨hp.2, by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hshift_c : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, t + p.1))
      (Set.Icc (-δ) δ ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_snd.prodMk (continuousOn_const.add continuousOn_fst)
  have hLeib := hasDerivAt_intervalIntegral_of_continuousOn hδ zero_le_one
    (G := G) (G' := G')
    ((((hu_c.comp hmap_cont hx_maps).mul hx_px_c).comp hshift_c hshift).congr fun _ _ ↦ rfl)
    (((((((hu_px_c.comp hmap_cont hx_maps).mul hx_pt_c).add
      (hu_pt_c.comp hmap_cont hx_maps)).mul hx_px_c).add
      ((hu_c.comp hmap_cont hx_maps).mul hpx_pt_c)).comp hshift_c hshift).congr fun _ _ ↦ rfl)
    (fun ε hε ξ hξ ↦ by
      have hq : (ξ, t + ε) ∈ K := ⟨hξ, by linarith [hε.1], by linarith [hε.2]⟩
      have hp := hx_maps (ξ, t + ε) hq
      have ht_add : HasDerivAt (fun r ↦ t + r) 1 ε := (hasDerivAt_id ε).const_add t
      have hx_r : HasDerivAt (fun r ↦ xHat (ξ, t + r)) (partialT xHat ξ (t + ε)) ε :=
        ((hx_dt (ξ, t + ε) hq).comp ε ht_add).congr_deriv (mul_one _)
      have hpair : HasDerivAt (fun r ↦ (xHat (ξ, t + r), t + r)) (partialT xHat ξ (t + ε), 1) ε :=
        hx_r.prodMk ht_add
      refine (((hu_fd (xHat (ξ, t + ε), t + ε) hp).comp_hasDerivAt ε hpair).congr_deriv ?_).mul
        (((hpx_dt (ξ, t + ε) hq).comp ε ht_add).congr_deriv (mul_one _))
      have h1 : fderiv ℝ u (xHat (ξ, t + ε), t + ε) (1, 0) = partialX u (xHat (ξ, t + ε)) (t + ε) :=
        ((hu_fd _ hp).comp_hasDerivAt (xHat (ξ, t + ε))
          (HasDerivAt.prodMk (hasDerivAt_id' _) (hasDerivAt_const _ _))).unique (hu_dx _ hp)
      have h2 : fderiv ℝ u (xHat (ξ, t + ε), t + ε) (0, 1) = partialT u (xHat (ξ, t + ε)) (t + ε) :=
        ((hu_fd _ hp).comp_hasDerivAt (t + ε)
          (HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id' _))).unique (hu_dt _ hp)
      have hdec : ((partialT xHat ξ (t + ε), (1 : ℝ)) : ℝ × ℝ) =
          partialT xHat ξ (t + ε) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hdec, map_add, map_smul, smul_eq_mul, h1, h2, mul_comm])
  have hcomp_t : HasDerivAt (fun τ ↦ ∫ ξ in (0 : ℝ)..1, u (xHat (ξ, τ), τ) * partialX xHat ξ τ)
      (∫ ξ in (0 : ℝ)..1, G' 0 ξ) t :=
    ((hLeib.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm).congr_deriv
      (mul_one _)).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
        simp only [Function.comp_apply, G, add_sub_cancel])
  have hG'0_eq : (∫ ξ in (0 : ℝ)..1, G' 0 ξ) = (∫ ξ in (0 : ℝ)..1, partialX uPull ξ t) +
      ∫ ξ in (0 : ℝ)..1, partialT u (xHat (ξ, t)) t * partialX xHat ξ t := by
    rw [intervalIntegral.integral_congr (g := fun ξ ↦
        partialX uPull ξ t + partialT u (xHat (ξ, t)) t * partialX xHat ξ t) (fun ξ hξ ↦ by
        rw [uIcc_of_le zero_le_one] at hξ
        simp only [G', add_zero, huPull_px_eq ξ hξ,
          partialX_partialT_eq_partialT_partialX (hx_c2 (ξ, t) ⟨hξ, ht_mem⟩)]; ring)]
    exact intervalIntegral.integral_add (hc_px.intervalIntegrable_of_Icc zero_le_one)
      ((((hu_pt_c.comp hmap_cont hx_maps).mul hx_px_c).comp hemb
        fun η hη ↦ ⟨hη, ht_mem⟩).intervalIntegrable_of_Icc zero_le_one)
  rw [hG'0_eq] at hcomp_t
  exact ⟨hcomp_t, hfirst_int, hsecond_int⟩

/-- **Moving-boundary Leibniz / Reynolds transport theorem**: if $a, b : \mathbb{R} \to \mathbb{R}$
have derivatives $a', b'$ at $t$ and $u$ is $C^1$ on an open neighborhood $U$ containing the slice
segment $[[a(t), b(t)]] \times \{t\}$, then
$$\frac{d}{d\tau}\Big|_{\tau = t} \int_{a(\tau)}^{b(\tau)} u(x, \tau)\,dx
  = \int_{a(t)}^{b(t)} \partial_t u(x, t)\,dx + u(b(t), t)\,b' - u(a(t), t)\,a'.$$ -/
theorem hasDerivAt_movingIntervalIntegral {u : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {t a' b' : ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hseg : ∀ x ∈ uIcc (a t) (b t), (x, t) ∈ U)
    (hu : ∀ p ∈ U, ContDiffAt ℝ 1 u p)
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun τ ↦ ∫ x in a τ..b τ, u (x, τ))
      ((∫ x in a t..b t, partialT u x t) + u (b t, t) * b' - u (a t, t) * a') t := by
  obtain ⟨ε, hε_pos, hrect_sub⟩ := exists_thickening_rect hU hseg
  let L : ℝ := min (a t) (b t) - ε / 2; let R : ℝ := max (a t) (b t) + ε / 2
  let alin : ℝ → ℝ := fun τ ↦ a t + a' * (τ - t); let blin : ℝ → ℝ := fun τ ↦ b t + b' * (τ - t)
  have halin_d : HasDerivAt alin a' t :=
    (((hasDerivAt_id t).sub_const t).const_mul a').const_add (a t) |>.congr_deriv (by ring)
  have hblin_d : HasDerivAt blin b' t :=
    (((hasDerivAt_id t).sub_const t).const_mul b').const_add (b t) |>.congr_deriv (by ring)
  have haL : L < a t := by dsimp only [L]; linarith [min_le_left (a t) (b t)]
  have haR : a t < R := by dsimp only [R]; linarith [le_max_left (a t) (b t)]
  have hbL : L < b t := by dsimp only [L]; linarith [min_le_right (a t) (b t)]
  have hbR : b t < R := by dsimp only [R]; linarith [le_max_right (a t) (b t)]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
    (((ha.continuousAt.eventually (Icc_mem_nhds haL haR)).and
      (hb.continuousAt.eventually (Icc_mem_nhds hbL hbR))).and
     ((halin_d.continuousAt.eventually (Icc_mem_nhds (by simpa [alin] using haL)
       (by simpa [alin] using haR))).and
      (hblin_d.continuousAt.eventually (Icc_mem_nhds (by simpa [blin] using hbL)
       (by simpa [blin] using hbR)))))
  let δ : ℝ := min (ε / 2) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hRect_sub : Set.Icc L R ×ˢ Set.Icc (t - δ) (t + δ) ⊆ U :=
    (Set.prod_mono Subset.rfl (Set.Icc_subset_Icc
      (by linarith [min_le_left (ε / 2) (δ₁ / 2)])
      (by linarith [min_le_left (ε / 2) (δ₁ / 2)]))).trans hrect_sub
  have hin : ∀ τ ∈ Set.Icc (t - δ) (t + δ),
      (a τ ∈ Set.Icc L R ∧ b τ ∈ Set.Icc L R) ∧ (alin τ ∈ Set.Icc L R ∧ blin τ ∈ Set.Icc L R) :=
    fun τ hτ ↦ hδ₁ (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).trans_lt
        ((min_le_right _ _).trans_lt (by linarith)))
  let xHat : ℝ × ℝ → ℝ := fun q ↦ (1 - q.1) * alin q.2 + q.1 * blin q.2
  have hx_cd : ContDiff ℝ 2 xHat := by dsimp only [xHat, alin, blin]; fun_prop
  have hx_maps : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t - δ) (t + δ), (xHat q, q.2) ∈ U := by
    rintro ⟨ξ, τ⟩ ⟨hξ, hτ⟩; apply hRect_sub; refine ⟨⟨?_, ?_⟩, hτ⟩
    · have := (hin τ hτ).2.1.1; have := (hin τ hτ).2.2.1; dsimp only [xHat]; nlinarith [hξ.1, hξ.2]
    · have := (hin τ hτ).2.1.2; have := (hin τ hτ).2.2.2; dsimp only [xHat]; nlinarith [hξ.1, hξ.2]
  obtain ⟨hd_lin_pull, hfirst_lin, hsecond_lin⟩ := hasDerivAt_pullbackSpatialIntegral_eq_reduction
    hδ_pos hU (fun _ _ ↦ hx_cd.contDiffAt) hx_maps hu (fun _ _ ↦ by simp [xHat])
    (fun _ _ ↦ by simp [xHat]) halin_d hblin_d
  have halin_t : alin t = a t := by simp [alin]
  have hblin_t : blin t = b t := by simp [blin]
  rw [hfirst_lin, hsecond_lin, halin_t, hblin_t] at hd_lin_pull
  have ht_nhds : Set.Icc (t - δ) (t + δ) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hd_lin : HasDerivAt (fun τ ↦ ∫ x in alin τ..blin τ, u (x, τ))
      ((∫ x in a t..b t, partialT u x t) + u (b t, t) * b' - u (a t, t) * a') t := by
    obtain ⟨_, _, hx_dx, _, hx_px_c, _⟩ :=
      c1_props_of_contDiffAt (S := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t - δ) (t + δ))
        fun _ _ ↦ (hx_cd.of_le one_le_two).contDiffAt
    refine (hd_lin_pull.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [ht_nhds] with τ hτ
    exact pullbackSpatialIntegral_eq (fun ξ hξ ↦ hx_dx (ξ, τ) ⟨hξ, hτ⟩)
      (hx_px_c.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦ ⟨hξ, hτ⟩)
      (by simp [xHat]) (by simp [xHat]) (by
        rintro _ ⟨ξ, hξ, rfl⟩
        exact (ContinuousAt.comp (g := u) (f := fun y : ℝ ↦ (y, τ))
          (hu _ (hx_maps (ξ, τ) ⟨hξ, hτ⟩)).continuousAt
          (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt)
  have hu_c_Rect : ContinuousOn u (Set.Icc L R ×ˢ Set.Icc (t - δ) (t + δ)) :=
    fun p hp ↦ (hu p (hRect_sub hp)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hu_c_Rect.norm
  have herr : ∀ (c clin : ℝ → ℝ), c t = clin t →
      (∀ τ ∈ Set.Icc (t - δ) (t + δ), c τ ∈ Set.Icc L R ∧ clin τ ∈ Set.Icc L R) →
      HasDerivAt (fun τ ↦ c τ - clin τ) 0 t →
      HasDerivAt (fun τ ↦ ∫ x in clin τ..c τ, u (x, τ)) 0 t := by
    intro c clin hct_eq hc_in hd_zero
    rw [hasDerivAt_iff_isLittleO]
    refine (Asymptotics.isBigO_iff.mpr ⟨max B 0, ?_⟩).trans_isLittleO
      (by simpa [hct_eq] using hd_zero.isLittleO)
    filter_upwards [ht_nhds] with τ hτ
    rw [hct_eq, intervalIntegral.integral_same, sub_zero, smul_zero, sub_zero]
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      fun x hx ↦ (hB ⟨(x, τ), ⟨(uIoc_subset_uIcc.trans (uIcc_subset_Icc (hc_in τ hτ).2
        (hc_in τ hτ).1)) hx, hτ⟩, rfl⟩).trans (le_max_left B 0)
  have herr_b := herr b blin hblin_t.symm (fun τ hτ ↦ ⟨(hin τ hτ).1.2, (hin τ hτ).2.2⟩)
    ((hb.sub hblin_d).congr_deriv (sub_self b'))
  have herr_a := herr a alin halin_t.symm (fun τ hτ ↦ ⟨(hin τ hτ).1.1, (hin τ hτ).2.1⟩)
    ((ha.sub halin_d).congr_deriv (sub_self a'))
  refine (((hd_lin.add herr_b).sub herr_a).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [ht_nhds] with τ hτ
  have hii : ∀ x₁ x₂, x₁ ∈ Set.Icc L R → x₂ ∈ Set.Icc L R →
      IntervalIntegrable (fun x ↦ u (x, τ)) volume x₁ x₂ := fun x₁ x₂ hx₁ hx₂ ↦
    ((hu_c_Rect.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hτ⟩).mono
      (uIcc_subset_Icc hx₁ hx₂)).intervalIntegrable
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hii (alin τ) (blin τ) (hin τ hτ).2.1 (hin τ hτ).2.2)
    (hii (blin τ) (b τ) (hin τ hτ).2.2 (hin τ hτ).1.2)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hii (alin τ) (a τ) (hin τ hτ).2.1 (hin τ hτ).1.1)
    (hii (a τ) (b τ) (hin τ hτ).1.1 (hin τ hτ).1.2)
  simp only [Pi.sub_apply, Pi.add_apply] at *; linarith

end ConservationLawAndLeibniz

/-! ### Conservation law implies Rankine–Hugoniot jump condition and smooth PDE -/

section ConservationLawImplications

/-- One-sided gluing helper: if $u_L$ is $C^1$ on an open neighborhood of $[l, s(t)] \times \{t\}$
and agrees with $u$ on $\{x < s(\tau)\}$ near $t$, with left trace $u_L(s(t), t) = u_-$ and
integrable $\partial_t u$ on $[l, s(t)]$, then $\tau \mapsto \int_l^{s(\tau)} u(x, \tau)\,dx$ has
derivative $\bigl(\int_l^{s(t)} \partial_t u(x, t)\,dx\bigr) + u_- \, s'(t)$ at $t$. -/
private lemma hasDerivAt_leftInterfaceIntegral {u uL : ℝ × ℝ → ℝ} {s : ℝ → ℝ}
    {l t s' uMinus : ℝ} {UL : Set (ℝ × ℝ)}
    (hl : l < s t) (hUL : IsOpen UL)
    (hsegL : ∀ x ∈ Set.Icc l (s t), (x, t) ∈ UL)
    (huL_c1 : ∀ p ∈ UL, ContDiffAt ℝ 1 uL p)
    (huL_eq : ∀ᶠ τ in 𝓝 t, ∀ x ∈ Set.Ico l (s τ), u (x, τ) = uL (x, τ))
    (huMinus : Tendsto (fun x ↦ u (x, t)) (𝓝[<] (s t)) (𝓝 uMinus))
    (hs : HasDerivAt s s' t) :
    HasDerivAt (fun τ ↦ ∫ x in l..s τ, u (x, τ))
      ((∫ x in l..s t, partialT u x t) + uMinus * s') t := by
  have hd_uL := hasDerivAt_movingIntervalIntegral hUL
    (by rwa [uIcc_of_le hl.le]) huL_c1 (hasDerivAt_const t l) hs
  rw [mul_zero, sub_zero] at hd_uL
  have huL_st : uL (s t, t) = uMinus := by
    have huL_cont : ContinuousAt (fun x ↦ uL (x, t)) (s t) :=
      ContinuousAt.comp (g := uL) (f := fun x : ℝ ↦ (x, t))
        (huL_c1 (s t, t) (hsegL (s t) ⟨hl.le, le_rfl⟩)).continuousAt
        (continuous_id.prodMk continuous_const).continuousAt
    refine tendsto_nhds_unique ((huL_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_) huMinus
    filter_upwards [Ioo_mem_nhdsLT hl] with x hx
    exact (huL_eq.self_of_nhds x ⟨hx.1.le, hx.2⟩).symm
  have hint_pt : (∫ x in l..s t, partialT uL x t) = ∫ x in l..s t, partialT u x t := by
    refine intervalIntegral_congr_Ioo hl.le fun x hx ↦ ?_
    have hev_s : (fun τ ↦ uL (x, τ)) =ᶠ[𝓝 t] (fun τ ↦ u (x, τ)) := by
      filter_upwards [huL_eq, hs.continuousAt.eventually (Ioi_mem_nhds hx.2)] with τ hτ hlt
      exact (hτ x ⟨hx.1.le, hlt⟩).symm
    simp only [partialT_apply]; exact hev_s.deriv_eq
  rw [huL_st, hint_pt] at hd_uL
  refine hd_uL.congr_of_eventuallyEq ?_
  filter_upwards [huL_eq, hs.continuousAt.eventually (Ioi_mem_nhds hl)] with τ hτ hlt
  exact intervalIntegral_congr_Ioo hlt.le fun x hx ↦ hτ x ⟨hx.1.le, hx.2⟩

/-- Right-side gluing helper: if $u_R$ is $C^1$ on an open neighborhood of $[s(t), r] \times \{t\}$
and agrees with $u$ on $\{s(\tau) < x\}$ near $t$, with right trace $u_R(s(t), t) = u_+$, then
$\tau \mapsto \int_{s(\tau)}^r u(x, \tau)\,dx$ has derivative
$\bigl(\int_{s(t)}^r \partial_t u(x, t)\,dx\bigr) - u_+ \, s'(t)$ at $t$. -/
private lemma hasDerivAt_rightInterfaceIntegral {u uR : ℝ × ℝ → ℝ} {s : ℝ → ℝ}
    {r t s' uPlus : ℝ} {UR : Set (ℝ × ℝ)}
    (hr : s t < r) (hUR : IsOpen UR)
    (hsegR : ∀ x ∈ Set.Icc (s t) r, (x, t) ∈ UR)
    (huR_c1 : ∀ p ∈ UR, ContDiffAt ℝ 1 uR p)
    (huR_eq : ∀ᶠ τ in 𝓝 t, ∀ x ∈ Set.Ioc (s τ) r, u (x, τ) = uR (x, τ))
    (huPlus : Tendsto (fun x ↦ u (x, t)) (𝓝[>] (s t)) (𝓝 uPlus))
    (hs : HasDerivAt s s' t) :
    HasDerivAt (fun τ ↦ ∫ x in s τ..r, u (x, τ))
      ((∫ x in s t..r, partialT u x t) - uPlus * s') t := by
  have hd_uR := hasDerivAt_movingIntervalIntegral hUR
    (by rwa [uIcc_of_le hr.le]) huR_c1 hs (hasDerivAt_const t r)
  rw [mul_zero, add_zero] at hd_uR
  have huR_st : uR (s t, t) = uPlus := by
    have huR_cont : ContinuousAt (fun x ↦ uR (x, t)) (s t) :=
      ContinuousAt.comp (g := uR) (f := fun x : ℝ ↦ (x, t))
        (huR_c1 (s t, t) (hsegR (s t) ⟨le_rfl, hr.le⟩)).continuousAt
        (continuous_id.prodMk continuous_const).continuousAt
    refine tendsto_nhds_unique ((huR_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_) huPlus
    filter_upwards [Ioo_mem_nhdsGT hr] with x hx
    exact (huR_eq.self_of_nhds x ⟨hx.1, hx.2.le⟩).symm
  have hint_pt : (∫ x in s t..r, partialT uR x t) = ∫ x in s t..r, partialT u x t := by
    refine intervalIntegral_congr_Ioo hr.le fun x hx ↦ ?_
    have hev_s : (fun τ ↦ uR (x, τ)) =ᶠ[𝓝 t] (fun τ ↦ u (x, τ)) := by
      filter_upwards [huR_eq, hs.continuousAt.eventually (Iio_mem_nhds hx.1)] with τ hτ hlt
      exact (hτ x ⟨hlt, hx.2.le⟩).symm
    simp only [partialT_apply]; exact hev_s.deriv_eq
  rw [huR_st, hint_pt] at hd_uR
  refine hd_uR.congr_of_eventuallyEq ?_
  filter_upwards [huR_eq, hs.continuousAt.eventually (Iio_mem_nhds hr)] with τ hτ hlt
  exact intervalIntegral_congr_Ioo hlt.le fun x hx ↦ hτ x ⟨hx.1, hx.2.le⟩

/-- Helper returning `IntervalIntegrable` on `[a τ, b τ]` near `t` when `v` is continuous on an
open neighborhood `U` of `[[a t, b t]] × {t}` and agrees a.e. with `u (·, τ)` on `(a τ, b τ)`. -/
private lemma eventually_intervalIntegrable_of_open_nhds {u v : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {t : ℝ}
    {U : Set (ℝ × ℝ)} (hab : a t < b t) (hU : IsOpen U)
    (hseg : ∀ x ∈ Set.Icc (a t) (b t), (x, t) ∈ U)
    (hv : ∀ p ∈ U, ContinuousAt v p)
    (heq : ∀ᶠ τ in 𝓝 t, ∀ x ∈ Set.Ioo (a τ) (b τ), u (x, τ) = v (x, τ))
    (ha : ContinuousAt a t) (hb : ContinuousAt b t) :
    ∀ᶠ τ in 𝓝 t, IntervalIntegrable (fun x ↦ u (x, τ)) volume (a τ) (b τ) := by
  let K : Set (ℝ × ℝ) := Set.Icc (a t) (b t) ×ˢ ({t} : Set ℝ)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hsub : K ⊆ U := by
    rintro ⟨x, τ⟩ ⟨hx, hτ⟩
    have hτ_eq : τ = t := mem_singleton_iff.mp hτ
    rw [hτ_eq]
    exact hseg x hx
  obtain ⟨ε, hε, hth⟩ := hK.exists_thickening_subset_open hU hsub
  have ha_ev : ∀ᶠ τ in 𝓝 t, a t - ε / 2 < a τ := ha.eventually (Ioi_mem_nhds (by linarith))
  have hb_ev : ∀ᶠ τ in 𝓝 t, b τ < b t + ε / 2 := hb.eventually (Iio_mem_nhds (by linarith))
  have hlt_ev : ∀ᶠ τ in 𝓝 t, a τ < b τ :=
    (ha.tendsto.sub hb.tendsto).eventually (Iio_mem_nhds (sub_neg.mpr hab))
      |>.mono fun _ h ↦ sub_neg.mp h
  have ht_ev : ∀ᶠ τ in 𝓝 t, |τ - t| < ε / 2 :=
    Metric.tendsto_nhds.mp tendsto_id (ε / 2) (by linarith)
  filter_upwards [heq, ha_ev, hb_ev, hlt_ev, ht_ev] with τ hτ_eq ha_τ hb_τ hlt_τ ht_τ
  have hv_cont : ContinuousOn (fun x ↦ v (x, τ)) (Set.Icc (a τ) (b τ)) := by
    intro x hx
    have hp : (x, τ) ∈ U := by
      apply hth
      rw [Metric.mem_thickening_iff]
      let x0 : ℝ := max (a t) (min (b t) x)
      refine ⟨(x0, t), ⟨⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩, rfl⟩, ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_lt ?_ (by change |τ - t| < ε; linarith)
      dsimp only [x0]
      rcases le_total x (a t) with hxl | hxr
      · rw [min_eq_right (hxl.trans hab.le), max_eq_left hxl, abs_of_nonpos (sub_nonpos.mpr hxl)]
        linarith [hx.1]
      · rcases le_total x (b t) with hxm | hxh
        · rw [min_eq_right hxm, max_eq_right hxr, sub_self, abs_zero]
          linarith
        · rw [min_eq_left hxh, max_eq_right hab.le, abs_of_nonneg (sub_nonneg.mpr hxh)]
          linarith [hx.2]
    have hemb : ContinuousAt (fun y : ℝ ↦ (y, τ)) x :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact (ContinuousAt.comp (g := v) (f := fun y : ℝ ↦ (y, τ))
      (hv (x, τ) hp) hemb).continuousWithinAt
  have hv_int : IntervalIntegrable (fun x ↦ v (x, τ)) volume (a τ) (b τ) :=
    hv_cont.intervalIntegrable_of_Icc hlt_τ.le
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlt_τ.le] at hv_int ⊢
  exact hv_int.congr_fun (fun x hx ↦ (hτ_eq x hx).symm) measurableSet_Ioo

/-- **Partitioned moving-interface derivative**: if a smooth curve $x = s(\tau)$ separates a field
$u$ that agrees on $\{l \le x < s(\tau)\}$ with a $C^1$ extension $u_L$ and on
$\{s(\tau) < x \le r\}$ with a $C^1$ extension $u_R$ near time $t$, with one-sided limits $u_-$ and
$u_+$ as $x \to s(t)^-$ and $x \to s(t)^+$, then
$$\frac{d}{d\tau}\Big|_{\tau = t}\int_l^r u(x, \tau)\,dx
  = \left(\int_l^{s(t)} \partial_t u(x, t)\,dx + u_- \, s'(t)\right)
    + \left(\int_{s(t)}^r \partial_t u(x, t)\,dx - u_+ \, s'(t)\right).$$ -/
theorem hasDerivAt_splitInterfaceIntegral {u uL uR : ℝ × ℝ → ℝ} {s : ℝ → ℝ}
    {l r t s' uMinus uPlus : ℝ} {UL UR : Set (ℝ × ℝ)}
    (hl : l < s t) (hr : s t < r) (hUL : IsOpen UL) (hUR : IsOpen UR)
    (hsegL : ∀ x ∈ Set.Icc l (s t), (x, t) ∈ UL)
    (hsegR : ∀ x ∈ Set.Icc (s t) r, (x, t) ∈ UR)
    (huL_c1 : ∀ p ∈ UL, ContDiffAt ℝ 1 uL p)
    (huR_c1 : ∀ p ∈ UR, ContDiffAt ℝ 1 uR p)
    (huL_eq : ∀ᶠ τ in 𝓝 t, ∀ x ∈ Set.Ico l (s τ), u (x, τ) = uL (x, τ))
    (huR_eq : ∀ᶠ τ in 𝓝 t, ∀ x ∈ Set.Ioc (s τ) r, u (x, τ) = uR (x, τ))
    (huMinus : Tendsto (fun x ↦ u (x, t)) (𝓝[<] (s t)) (𝓝 uMinus))
    (huPlus : Tendsto (fun x ↦ u (x, t)) (𝓝[>] (s t)) (𝓝 uPlus))
    (hs : HasDerivAt s s' t) :
    HasDerivAt (fun τ ↦ ∫ x in l..r, u (x, τ))
      (((∫ x in l..s t, partialT u x t) + uMinus * s') +
        ((∫ x in s t..r, partialT u x t) - uPlus * s')) t := by
  have hdL := hasDerivAt_leftInterfaceIntegral hl hUL hsegL huL_c1 huL_eq huMinus hs
  have hdR := hasDerivAt_rightInterfaceIntegral hr hUR hsegR huR_c1 huR_eq huPlus hs
  have hiiL := eventually_intervalIntegrable_of_open_nhds (a := fun _ ↦ l) (b := s) hl hUL hsegL
    (fun p hp ↦ (huL_c1 p hp).continuousAt)
    (huL_eq.mono fun _ h x hx ↦ h x ⟨hx.1.le, hx.2⟩) continuousAt_const hs.continuousAt
  have hiiR := eventually_intervalIntegrable_of_open_nhds (a := s) (b := fun _ ↦ r) hr hUR hsegR
    (fun p hp ↦ (huR_c1 p hp).continuousAt)
    (huR_eq.mono fun _ h x hx ↦ h x ⟨hx.1, hx.2.le⟩) hs.continuousAt continuousAt_const
  refine (hdL.add hdR).congr_of_eventuallyEq ?_
  filter_upwards [hiiL, hiiR] with τ hiL hiR
  exact (intervalIntegral.integral_add_adjacent_intervals hiL hiR).symm

/-- **Interface conservation elimination identity**: combining `IsIntegralConservationOn` on
$(x_l, x_r) \times (t_0, t_1)$ with the partitioned moving-interface derivative across $x = s(t) \in
(l, r)$ yields
$$\int_l^{s(t)} \partial_t u(x, t)\,dx + \int_{s(t)}^r \partial_t u(x, t)\,dx
  + \bigl(\tilde{F}(u)(r, t) - \tilde{F}(u)(l, t)\bigr) - s'(t)\,(u_+ - u_-) = 0.$$ -/
theorem eliminate_interface_conservation {ν xl xr t0 t1 : ℝ} {u uL uR : ℝ × ℝ → ℝ}
    {s : ℝ → ℝ} {l r t s' uMinus uPlus : ℝ} {UL UR : Set (ℝ × ℝ)}
    (hcons : IsIntegralConservationOn ν xl xr t0 t1 u)
    (hxl : xl < l) (hl : l < s t) (hr : s t < r) (hxr : r < xr) (ht : t ∈ Set.Ioo t0 t1)
    (hUL : IsOpen UL) (hUR : IsOpen UR)
    (hsegL : ∀ x ∈ Set.Icc l (s t), (x, t) ∈ UL)
    (hsegR : ∀ x ∈ Set.Icc (s t) r, (x, t) ∈ UR)
    (huL_c1 : ∀ p ∈ UL, ContDiffAt ℝ 1 uL p)
    (huR_c1 : ∀ p ∈ UR, ContDiffAt ℝ 1 uR p)
    (huL_eq : ∀ᶠ τ in 𝓝 t, ∀ x ∈ Set.Ico l (s τ), u (x, τ) = uL (x, τ))
    (huR_eq : ∀ᶠ τ in 𝓝 t, ∀ x ∈ Set.Ioc (s τ) r, u (x, τ) = uR (x, τ))
    (huMinus : Tendsto (fun x ↦ u (x, t)) (𝓝[<] (s t)) (𝓝 uMinus))
    (huPlus : Tendsto (fun x ↦ u (x, t)) (𝓝[>] (s t)) (𝓝 uPlus))
    (hs : HasDerivAt s s' t) :
    (∫ x in l..s t, partialT u x t) + (∫ x in s t..r, partialT u x t) +
      (burgersGeneralFlux ν u r t - burgersGeneralFlux ν u l t) -
      s' * (uPlus - uMinus) = 0 := by
  have hd_split := hasDerivAt_splitInterfaceIntegral hl hr hUL hUR hsegL hsegR huL_c1 huR_c1
    huL_eq huR_eq huMinus huPlus hs
  have hd_cons := hcons l r hxl (hl.trans hr) hxr t ht
  have heq := hd_split.unique hd_cons
  linarith

/-- Shrinking interval integrals of bounded functions vanish in the limit: if $g$ is bounded on
$(a, c)$ and $(c, b)$ ($a < c < b$), then $\lim_{l \to c^-} \int_l^c g(x)\,dx = 0$ and
$\lim_{r \to c^+} \int_c^r g(x)\,dx = 0$. -/
private lemma tendsto_shrinking_bounded_integrals {a b c B : ℝ} {g : ℝ → ℝ}
    (hac : a < c) (hcb : c < b)
    (hbL : ∀ x ∈ Set.Ioo a c, ‖g x‖ ≤ B)
    (hbR : ∀ x ∈ Set.Ioo c b, ‖g x‖ ≤ B) :
    Tendsto (fun l ↦ ∫ x in l..c, g x) (𝓝[<] c) (𝓝 0) ∧
      Tendsto (fun r ↦ ∫ x in c..r, g x) (𝓝[>] c) (𝓝 0) := by
  let M : ℝ := max B 0
  have htL : Tendsto (fun l ↦ ∫ x in l..c, g x) (𝓝[<] c) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun l ↦ M * |c - l|) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT hac] with l hl
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      rw [uIoc_of_le hl.2.le, ← ae_restrict_iff' measurableSet_Ioc,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun x hx ↦
        (hbL x ⟨hl.1.trans hx.1, hx.2⟩).trans (le_max_left B 0)
    · have hc0 : Tendsto (fun l : ℝ ↦ M * |c - l|) (𝓝 c) (𝓝 0) := by
        have hc : Continuous (fun l : ℝ ↦ M * |c - l|) := by fun_prop
        simpa using hc.tendsto c
      exact hc0.mono_left nhdsWithin_le_nhds
  have htR : Tendsto (fun r ↦ ∫ x in c..r, g x) (𝓝[>] c) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r ↦ M * |r - c|) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hcb] with r hr
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      rw [uIoc_of_le hr.1.le, ← ae_restrict_iff' measurableSet_Ioc,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun x hx ↦
        (hbR x ⟨hx.1, hx.2.trans hr.2⟩).trans (le_max_left B 0)
    · have hc0 : Tendsto (fun r : ℝ ↦ M * |r - c|) (𝓝 c) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ ↦ M * |r - c|) := by fun_prop
        simpa using hc.tendsto c
      exact hc0.mono_left nhdsWithin_le_nhds
  exact ⟨htL, htR⟩

/-- **Conservation law implies the Rankine–Hugoniot jump condition**: passing $l \to s(t)^-$ and
$r \to s(t)^+$ in `eliminate_interface_conservation` eliminates the bulk time-derivative integrals
and yields $s'(t)\,(u_+ - u_-) = F_+ - F_-$ (and $s'(t) = (F_+ - F_-) / (u_+ - u_-)$ whenever
$u_+ \neq u_-$). -/
theorem rankineHugoniot_of_isIntegralConservationOn {ν xl xr t0 t1 : ℝ}
    {u uL uR : ℝ × ℝ → ℝ} {s : ℝ → ℝ} {l₀ r₀ t s' uMinus uPlus FMinus FPlus : ℝ}
    {UL UR : Set (ℝ × ℝ)}
    (hcons : IsIntegralConservationOn ν xl xr t0 t1 u)
    (hxl : xl < l₀) (hl₀ : l₀ < s t) (hr₀ : s t < r₀) (hxr : r₀ < xr)
    (ht : t ∈ Set.Ioo t0 t1)
    (hUL : IsOpen UL) (hUR : IsOpen UR)
    (hsegL : ∀ x ∈ Set.Icc l₀ (s t), (x, t) ∈ UL)
    (hsegR : ∀ x ∈ Set.Icc (s t) r₀, (x, t) ∈ UR)
    (huL_c1 : ∀ p ∈ UL, ContDiffAt ℝ 1 uL p)
    (huR_c1 : ∀ p ∈ UR, ContDiffAt ℝ 1 uR p)
    (huL_eq : ∀ᶠ τ in 𝓝 t, ∀ x ∈ Set.Ico l₀ (s τ), u (x, τ) = uL (x, τ))
    (huR_eq : ∀ᶠ τ in 𝓝 t, ∀ x ∈ Set.Ioc (s τ) r₀, u (x, τ) = uR (x, τ))
    (huMinus : Tendsto (fun x ↦ u (x, t)) (𝓝[<] (s t)) (𝓝 uMinus))
    (huPlus : Tendsto (fun x ↦ u (x, t)) (𝓝[>] (s t)) (𝓝 uPlus))
    (hFMinus : Tendsto (fun x ↦ burgersGeneralFlux ν u x t) (𝓝[<] (s t)) (𝓝 FMinus))
    (hFPlus : Tendsto (fun x ↦ burgersGeneralFlux ν u x t) (𝓝[>] (s t)) (𝓝 FPlus))
    (hs : HasDerivAt s s' t) :
    s' * (uPlus - uMinus) = FPlus - FMinus ∧
      (uPlus ≠ uMinus → s' = (FPlus - FMinus) / (uPlus - uMinus)) := by
  obtain ⟨_, _, _, _, _, huL_pt_c⟩ := c1_props_of_contDiffAt huL_c1
  obtain ⟨_, _, _, _, _, huR_pt_c⟩ := c1_props_of_contDiffAt huR_c1
  have hcL : ContinuousOn (fun x ↦ partialT uL x t) (Set.Icc l₀ (s t)) :=
    huL_pt_c.comp (continuousOn_id.prodMk continuousOn_const) hsegL
  have hcR : ContinuousOn (fun x ↦ partialT uR x t) (Set.Icc (s t) r₀) :=
    huR_pt_c.comp (continuousOn_id.prodMk continuousOn_const) hsegR
  obtain ⟨BL, hBL⟩ := isCompact_Icc.bddAbove_image hcL.norm
  obtain ⟨BR, hBR⟩ := isCompact_Icc.bddAbove_image hcR.norm
  have hbL : ∀ x ∈ Set.Ioo l₀ (s t), ‖partialT u x t‖ ≤ max BL BR := by
    intro x hx
    have hev_s : (fun τ ↦ u (x, τ)) =ᶠ[𝓝 t] (fun τ ↦ uL (x, τ)) := by
      have hs_gt : ∀ᶠ τ in 𝓝 t, x < s τ := hs.continuousAt.eventually (Ioi_mem_nhds hx.2)
      filter_upwards [huL_eq, hs_gt] with τ hτ hlt
      exact hτ x ⟨hx.1.le, hlt⟩
    have hpt_eq : partialT u x t = partialT uL x t := by
      simp only [partialT_apply]
      exact Filter.EventuallyEq.deriv_eq hev_s
    rw [hpt_eq]
    exact (hBL ⟨x, Ioo_subset_Icc_self hx, rfl⟩).trans (le_max_left BL BR)
  have hbR : ∀ x ∈ Set.Ioo (s t) r₀, ‖partialT u x t‖ ≤ max BL BR := by
    intro x hx
    have hev_s : (fun τ ↦ u (x, τ)) =ᶠ[𝓝 t] (fun τ ↦ uR (x, τ)) := by
      have hs_lt : ∀ᶠ τ in 𝓝 t, s τ < x := hs.continuousAt.eventually (Iio_mem_nhds hx.1)
      filter_upwards [huR_eq, hs_lt] with τ hτ hlt
      exact hτ x ⟨hlt, hx.2.le⟩
    have hpt_eq : partialT u x t = partialT uR x t := by
      simp only [partialT_apply]
      exact Filter.EventuallyEq.deriv_eq hev_s
    rw [hpt_eq]
    exact (hBR ⟨x, Ioo_subset_Icc_self hx, rfl⟩).trans (le_max_right BL BR)
  obtain ⟨htL, htR⟩ := tendsto_shrinking_bounded_integrals hl₀ hr₀ hbL hbR
  have hlim_r_all : ∀ r ∈ Set.Ioo (s t) r₀,
      (∫ x in s t..r, partialT u x t) + (burgersGeneralFlux ν u r t - FMinus) -
        s' * (uPlus - uMinus) = 0 := by
    intro r hr_in
    have helim_lr : ∀ l ∈ Set.Ioo l₀ (s t),
        (∫ x in l..s t, partialT u x t) + (∫ x in s t..r, partialT u x t) +
          (burgersGeneralFlux ν u r t - burgersGeneralFlux ν u l t) -
          s' * (uPlus - uMinus) = 0 := fun l hl_in ↦
      eliminate_interface_conservation hcons (hxl.trans hl_in.1) hl_in.2 hr_in.1
        (hr_in.2.trans hxr) ht hUL hUR
        (fun x hx ↦ hsegL x ⟨hl_in.1.le.trans hx.1, hx.2⟩)
        (fun x hx ↦ hsegR x ⟨hx.1, hx.2.trans hr_in.2.le⟩) huL_c1 huR_c1
        (huL_eq.mono fun _ h x hx ↦ h x ⟨hl_in.1.le.trans hx.1, hx.2⟩)
        (huR_eq.mono fun _ h x hx ↦ h x ⟨hx.1, hx.2.trans hr_in.2.le⟩)
        huMinus huPlus hs
    have htend : Tendsto
        (fun l ↦ (∫ x in l..s t, partialT u x t) + (∫ x in s t..r, partialT u x t) +
          (burgersGeneralFlux ν u r t - burgersGeneralFlux ν u l t) - s' * (uPlus - uMinus))
        (𝓝[<] (s t))
        (𝓝 (0 + (∫ x in s t..r, partialT u x t) +
          (burgersGeneralFlux ν u r t - FMinus) - s' * (uPlus - uMinus))) :=
      ((htL.add tendsto_const_nhds).add (tendsto_const_nhds.sub hFMinus)).sub tendsto_const_nhds
    have hev_z : (fun l ↦ (∫ x in l..s t, partialT u x t) + (∫ x in s t..r, partialT u x t) +
        (burgersGeneralFlux ν u r t - burgersGeneralFlux ν u l t) -
        s' * (uPlus - uMinus)) =ᶠ[𝓝[<] (s t)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsLT hl₀] with l hl_in
      exact helim_lr l hl_in
    have hz := tendsto_nhds_unique htend
      ((tendsto_const_nhds (x := (0 : ℝ))).congr' hev_z.symm)
    linarith
  have htend_r : Tendsto
      (fun r ↦ (∫ x in s t..r, partialT u x t) +
        (burgersGeneralFlux ν u r t - FMinus) - s' * (uPlus - uMinus))
      (𝓝[>] (s t)) (𝓝 (0 + (FPlus - FMinus) - s' * (uPlus - uMinus))) :=
    (htR.add (hFPlus.sub tendsto_const_nhds)).sub tendsto_const_nhds
  have hev_zr : (fun r ↦ (∫ x in s t..r, partialT u x t) +
      (burgersGeneralFlux ν u r t - FMinus) - s' * (uPlus - uMinus)) =ᶠ[𝓝[>] (s t)]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr_in
    exact hlim_r_all r hr_in
  have hz_final := tendsto_nhds_unique htend_r
    ((tendsto_const_nhds (x := (0 : ℝ))).congr' hev_zr.symm)
  have hrh : s' * (uPlus - uMinus) = FPlus - FMinus := by linarith
  refine ⟨hrh, fun hne ↦ ?_⟩
  have hsub : uPlus - uMinus ≠ 0 := sub_ne_zero.mpr hne
  exact eq_div_of_mul_eq hsub hrh

/-- **Canonical Rankine–Hugoniot bridges at $\nu = 0$**: for the inviscid Burgers flux
$\tilde{F}(u) = \frac{1}{2} u^2$, the jump balance $s'\,(u_+ - u_-) = F_+ - F_-$ with
$F_\pm = \frac{1}{2} u_\pm^2$ is equivalent to
`MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux s' uMinus uPlus`, and when
$u_- \neq u_+$ it equals `TauCeti.PDE.rankineHugoniotSpeed TauCeti.PDE.burgersFlux uMinus uPlus =
(uMinus + uPlus) / 2`. -/
theorem rankineHugoniot_inviscid_bridges {s' uMinus uPlus : ℝ} :
    (s' * (uPlus - uMinus) = uPlus ^ 2 / 2 - uMinus ^ 2 / 2 ↔
      MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux s' uMinus uPlus) ∧
    (uMinus ≠ uPlus →
      (MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux s' uMinus uPlus ↔
        s' = TauCeti.PDE.rankineHugoniotSpeed TauCeti.PDE.burgersFlux uMinus uPlus)) ∧
    (uMinus ≠ uPlus →
      TauCeti.PDE.rankineHugoniotSpeed TauCeti.PDE.burgersFlux uMinus uPlus =
        (uMinus + uPlus) / 2) := by
  refine ⟨?_, fun hne ↦ ?_, TauCeti.PDE.rankineHugoniotSpeed_burgersFlux⟩
  · rw [MeasureTheory.satisfiesRankineHugoniot_iff, TauCeti.PDE.burgersFlux_apply,
      TauCeti.PDE.burgersFlux_apply, smul_eq_mul]
    constructor <;> intro h <;> linarith
  · rw [MeasureTheory.satisfiesRankineHugoniot_iff, TauCeti.PDE.rankineHugoniotSpeed_apply,
      smul_eq_mul]
    have hsub : uPlus - uMinus ≠ 0 := sub_ne_zero.mpr hne.symm
    constructor
    · intro h
      exact (eq_div_iff hsub).mpr (by linarith)
    · intro h
      have hm := (eq_div_iff hsub).mp h
      linarith

/-- **Interface-free conservation law implies the pointwise conservation PDE**: if $u$ and its flux
$(x, t) \mapsto \tilde{F}(u)(x, t)$ are $C^1$ on the open space-time rectangle
$(x_l, x_r) \times (t_0, t_1)$ and $u$ satisfies `IsIntegralConservationOn ν xl xr t0 t1 u`, then
$$\partial_t u(x, t) + \partial_x\bigl(\tilde{F}(u)\bigr)(x, t) = 0$$
for every $(x, t) \in (x_l, x_r) \times (t_0, t_1)$. -/
theorem pde_of_isIntegralConservationOn_smooth {ν xl xr t0 t1 : ℝ} {u : ℝ × ℝ → ℝ}
    (hcons : IsIntegralConservationOn ν xl xr t0 t1 u)
    (hu_c1 : ∀ p ∈ Set.Ioo xl xr ×ˢ Set.Ioo t0 t1, ContDiffAt ℝ 1 u p)
    (hF_c1 : ∀ p ∈ Set.Ioo xl xr ×ˢ Set.Ioo t0 t1,
      ContDiffAt ℝ 1 (fun q ↦ burgersGeneralFlux ν u q.1 q.2) p) :
    ∀ x ∈ Set.Ioo xl xr, ∀ t ∈ Set.Ioo t0 t1,
      partialT u x t + partialX (fun q ↦ burgersGeneralFlux ν u q.1 q.2) x t = 0 := by
  let Ω : Set (ℝ × ℝ) := Set.Ioo xl xr ×ˢ Set.Ioo t0 t1
  have hΩ_open : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨_, _, _, _, _, hu_pt_c⟩ := c1_props_of_contDiffAt hu_c1
  obtain ⟨hF_c, _, hF_dx, _, hF_px_c, _⟩ := c1_props_of_contDiffAt hF_c1
  intro x₀ hx₀ t ht
  by_contra hne
  let F : ℝ × ℝ → ℝ := fun q ↦ burgersGeneralFlux ν u q.1 q.2
  let g : ℝ → ℝ := fun x ↦ partialT u x t + partialX F x t
  have hg_cont : ContinuousOn g (Set.Ioo xl xr) := by
    have hemb : ContinuousOn (fun x : ℝ ↦ (x, t)) (Set.Ioo xl xr) :=
      continuousOn_id.prodMk continuousOn_const
    exact (hu_pt_c.add hF_px_c).comp hemb fun x hx ↦ ⟨hx, ht⟩
  have hint_zero : ∀ l r, xl < l → l < r → r < xr → (∫ x in l..r, g x) = 0 := by
    intro l r hxl hlr hxr
    have hseg : ∀ x ∈ uIcc l r, (x, t) ∈ Ω := by
      rw [uIcc_of_le hlr.le]
      exact fun x hx ↦ ⟨⟨hxl.trans_le hx.1, hx.2.trans_lt hxr⟩, ht⟩
    have hd_leib := hasDerivAt_movingIntervalIntegral hΩ_open hseg hu_c1
      (hasDerivAt_const t l) (hasDerivAt_const t r)
    rw [mul_zero, mul_zero, add_zero, sub_zero] at hd_leib
    have hd_cons := hcons l r hxl hlr hxr t ht
    have hsum_zero : (∫ x in l..r, partialT u x t) + (F (r, t) - F (l, t)) = 0 := by
      linarith [hd_leib.unique hd_cons]
    have hFc_slice : ContinuousOn (fun x ↦ F (x, t)) (Set.Icc l r) :=
      hF_c.comp (continuousOn_id.prodMk continuousOn_const) fun (x : ℝ) (hx : x ∈ Set.Icc l r) ↦
        ⟨⟨hxl.trans_le hx.1, hx.2.trans_lt hxr⟩, ht⟩
    have hFpx_slice : ContinuousOn (fun x ↦ partialX F x t) (Set.Icc l r) :=
      hF_px_c.comp (continuousOn_id.prodMk continuousOn_const) fun (x : ℝ) (hx : x ∈ Set.Icc l r) ↦
        ⟨⟨hxl.trans_le hx.1, hx.2.trans_lt hxr⟩, ht⟩
    have hpt_slice : ContinuousOn (fun x ↦ partialT u x t) (Set.Icc l r) :=
      hu_pt_c.comp (continuousOn_id.prodMk continuousOn_const) fun (x : ℝ) (hx : x ∈ Set.Icc l r) ↦
        ⟨⟨hxl.trans_le hx.1, hx.2.trans_lt hxr⟩, ht⟩
    have hF_ftc : F (r, t) - F (l, t) = ∫ x in l..r, partialX F x t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr.le hFc_slice
        (fun x hx ↦ hF_dx (x, t) ⟨⟨hxl.trans hx.1, hx.2.trans hxr⟩, ht⟩)
        (hFpx_slice.intervalIntegrable_of_Icc hlr.le)).symm
    have hi_pt : IntervalIntegrable (fun x ↦ partialT u x t) volume l r :=
      hpt_slice.intervalIntegrable_of_Icc hlr.le
    have hi_px : IntervalIntegrable (fun x ↦ partialX F x t) volume l r :=
      hFpx_slice.intervalIntegrable_of_Icc hlr.le
    dsimp only [g]
    rw [intervalIntegral.integral_add hi_pt hi_px, ← hF_ftc]
    exact hsum_zero
  let l₀ : ℝ := (xl + x₀) / 2
  have hxl₀ : xl < l₀ := by dsimp only [l₀]; linarith [hx₀.1]
  have hl₀x : l₀ < x₀ := by dsimp only [l₀]; linarith [hx₀.1]
  have hg_cont_at : ContinuousAt g x₀ := hg_cont.continuousAt (isOpen_Ioo.mem_nhds hx₀)
  have hg_int : IntervalIntegrable g volume l₀ x₀ :=
    (hg_cont.mono (by rw [uIcc_of_le hl₀x.le]; exact fun x hx ↦
      ⟨hxl₀.trans_le hx.1, hx.2.trans_lt hx₀.2⟩)).intervalIntegrable
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 x₀) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hg_cont x₀ hx₀
  have hd_ftc := intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_cont_at
  have hev_zero : (fun r ↦ ∫ x in l₀..r, g x) =ᶠ[𝓝 x₀] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hl₀x hx₀.2] with r hr
    exact hint_zero l₀ r hxl₀ hr.1 hr.2
  exact hne (hd_ftc.unique ((hasDerivAt_const x₀ (0 : ℝ)).congr_of_eventuallyEq hev_zero))

/-- Bridge corollary: in the inviscid case $\nu = 0$ on $(x_l, x_r) \times (0, T)$, a $C^1$ field
$u$ satisfying `IsIntegralConservationOn 0 xl xr 0 T u` is a classical conservation solution in
`TauCeti.PDE.IsClassicalConservationSolution`. -/
theorem isClassicalConservationSolution_of_isIntegralConservationOn_zero_visc
    {xl xr T : ℝ} {u : ℝ × ℝ → ℝ}
    (hcons : IsIntegralConservationOn 0 xl xr 0 T u)
    (hu_c1 : ∀ p ∈ spaceTimeRect xl xr T, ContDiffAt ℝ 1 u p) :
    TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
      (Set.Ioo 0 T) (Set.Ioo xl xr) (swapXT u) := by
  rw [isClassicalConservationSolution_swapXT_iff]
  rw [spaceTimeRect_def] at hu_c1
  have hF_c1 : ∀ p ∈ Set.Ioo xl xr ×ˢ Set.Ioo 0 T,
      ContDiffAt ℝ 1 (fun q ↦ burgersGeneralFlux 0 u q.1 q.2) p := by
    intro p hp
    have heq : (fun q : ℝ × ℝ ↦ burgersGeneralFlux 0 u q.1 q.2) =
        fun q ↦ (1 / 2 : ℝ) * (u q) ^ 2 := funext fun q ↦ by
      rw [burgersGeneralFlux_zero_visc, TauCeti.PDE.burgersFlux_apply]
    rw [heq]
    exact contDiffAt_const.mul ((hu_c1 p hp).pow 2)
  have hpde := pde_of_isIntegralConservationOn_smooth hcons hu_c1 hF_c1
  obtain ⟨_, _, hu_dx, hu_dt, _, _⟩ := c1_props_of_contDiffAt hu_c1
  intro x t hxt
  rw [mem_spaceTimeRect] at hxt
  have hp : (x, t) ∈ Set.Ioo xl xr ×ˢ Set.Ioo 0 T := ⟨hxt.1, hxt.2⟩
  have hdt := (hu_dt (x, t) hp).differentiableAt
  have hdx_flux : DifferentiableAt ℝ (fun y ↦ TauCeti.PDE.burgersFlux (u (y, t))) x :=
    (TauCeti.PDE.differentiable_burgersFlux (u (x, t))).comp x (hu_dx (x, t) hp).differentiableAt
  refine ⟨hdt, hdx_flux, ?_⟩
  have heq_flux : (fun p : ℝ × ℝ ↦ TauCeti.PDE.burgersFlux (u p)) =
      fun q ↦ burgersGeneralFlux 0 u q.1 q.2 :=
    funext fun q ↦ (burgersGeneralFlux_zero_visc u q.1 q.2).symm
  rw [heq_flux]
  exact hpde x hxt.1 t hxt.2

end ConservationLawImplications

end Papers.arxiv_2401_08814
