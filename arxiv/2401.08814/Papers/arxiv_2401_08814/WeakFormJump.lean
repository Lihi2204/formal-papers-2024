module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya and Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814 (2024-01-16),
   https://arxiv.org/abs/2401.08814v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08814.ConservationAndJump

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Distributional Weak Form and Piecewise PDE / Jump Equivalence for Burgers

Equivalence between the distributional weak form of a one-dimensional conservation law on an open
space-time rectangle and the piecewise classical PDE coupled with the Rankine–Hugoniot jump
condition along a smooth discontinuity curve, from Appendix C.2 of Kouskiya and Acharya,
*Inviscid Burgers as a degenerate elliptic problem* (`arXiv:2401.08814v1`,
`new_appendix.tex`).

## Main declarations

* `burgersWeakFormOn`:
  distributional weak form $\iint (u\,\partial_t \delta u + F\,\partial_x \delta u) = 0$.
* `pde_of_burgersWeakFormOn_subrect`:
  pointwise PDE $\partial_t u + \partial_x F = 0$ on smooth subrectangles.
* `interfaceArcSpeed`, `interfaceUnitNormal`, `interfaceJumpLineIntegrand_eq`:
  arc-length speed and unit normal.
* `rectIntegral_weakForm_split_interface`:
  2D split-domain integration by parts across $x = s(t)$.
* `burgersWeakFormOn_iff_piecewise_pde_and_rankineHugoniot`: two-way weak form equivalence.
* `weakForm_inviscid_jump_bridges`:
  bridges to `TauCeti.PDE.rankineHugoniotSpeed` and `SatisfiesRankineHugoniot`.

## Source correspondence

- Source paper: `new_appendix.tex` (`arXiv:2401.08814v1`).
- `\label{sec:weak_form_implications}`,
  `\label{eq:weak_jump}`: all declarations in `WeakFormImplications`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08814

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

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
    ContinuousOn u S ∧ (∀ p ∈ S, HasFDerivAt u (fderiv ℝ u p) p) ∧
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

/-! ### Weak form equivalence with piecewise PDE and Rankine–Hugoniot jump condition -/

section WeakFormImplications

/-- Distributional weak form of a one-dimensional conservation law $\partial_t u + \partial_x F = 0$
on the open space-time rectangle $(x_l, x_r) \times (t_0, t_1)$: for every smooth test function
$\delta u \in C^\infty(\mathbb{R}^2)$ with compact topological support inside
$(x_l, x_r) \times (t_0, t_1)$,
$$\int_{x_l}^{x_r}\!\int_{t_0}^{t_1}
  \bigl(u\,\partial_t \delta u + F\,\partial_x \delta u\bigr)\,dt\,dx = 0.$$ -/
def burgersWeakFormOn (xl xr t0 t1 : ℝ) (u F : ℝ × ℝ → ℝ) : Prop :=
  ∀ δu : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δu → tsupport δu ⊆ Set.Ioo xl xr ×ˢ Set.Ioo t0 t1 →
    rectIntegral xl xr t0 t1 (fun p ↦ u p * partialT δu p.1 p.2 + F p * partialX δu p.1 p.2) = 0

/-- Definitional expansion of `burgersWeakFormOn`. -/
theorem burgersWeakFormOn_def (xl xr t0 t1 : ℝ) (u F : ℝ × ℝ → ℝ) :
    burgersWeakFormOn xl xr t0 t1 u F =
      ∀ δu : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δu → tsupport δu ⊆ Set.Ioo xl xr ×ˢ Set.Ioo t0 t1 →
        rectIntegral xl xr t0 t1
          (fun p ↦ u p * partialT δu p.1 p.2 + F p * partialX δu p.1 p.2) = 0 := (rfl)

/-- Definitional characterization of `burgersWeakFormOn`. -/
@[simp, grind =]
theorem burgersWeakFormOn_iff {xl xr t0 t1 : ℝ} {u F : ℝ × ℝ → ℝ} :
    burgersWeakFormOn xl xr t0 t1 u F ↔
      ∀ δu : ℝ × ℝ → ℝ, ContDiff ℝ ∞ δu → tsupport δu ⊆ Set.Ioo xl xr ×ˢ Set.Ioo t0 t1 →
        rectIntegral xl xr t0 t1
          (fun p ↦ u p * partialT δu p.1 p.2 + F p * partialX δu p.1 p.2) = 0 := (Iff.rfl)

/-- Helper: a continuous function on `[xl, xr] × [t0, t1]` vanishing outside `(a, b) × (c, d) ⊆
[xl, xr] × [t0, t1]` has identical `rectIntegral` over `[xl, xr] × [t0, t1]` and `[a, b] × [c, d]`.
-/
private lemma rectIntegral_eq_subrect_of_support_subset {xl a b xr t0 c d t1 : ℝ}
    {g : ℝ × ℝ → ℝ} (hxa : xl ≤ a) (hab : a ≤ b) (hbx : b ≤ xr)
    (htc : t0 ≤ c) (hcd : c ≤ d) (hdt : d ≤ t1)
    (hg : ContinuousOn g (Set.Icc xl xr ×ˢ Set.Icc t0 t1))
    (hsupp : ∀ p, g p ≠ 0 → p ∈ Set.Ioo a b ×ˢ Set.Ioo c d) :
    rectIntegral xl xr t0 t1 g = rectIntegral a b c d g := by
  have hsubR : Set.Icc a b ×ˢ Set.Icc c d ⊆ Set.Icc xl xr ×ˢ Set.Icc t0 t1 :=
    prod_mono (Icc_subset_Icc hxa hbx) (Icc_subset_Icc htc hdt)
  rw [rectIntegral_eq_setIntegral_Ioo (hxa.trans (hab.trans hbx)) (htc.trans (hcd.trans hdt)) hg,
    rectIntegral_eq_setIntegral_Ioo hab hcd (hg.mono hsubR)]
  exact MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet
    (Set.prod_mono (Ioo_subset_Ioo hxa hbx) (Ioo_subset_Ioo htc hdt))
    (Eventually.of_forall fun p hp ↦ by by_contra hgp; exact hp.2 (hsupp p hgp))

/-- **Smooth-subdomain PDE from the weak form**: if `burgersWeakFormOn xl xr t0 t1 u F` holds
and $u, F$ are $C^1$ on an open subrectangle $(a, b) \times (c, d) \subseteq
(x_l, x_r) \times (t_0, t_1)$, then $\partial_t u(x, t) + \partial_x F(x, t) = 0$ for every
$(x, t) \in (a, b) \times (c, d)$. -/
theorem pde_of_burgersWeakFormOn_subrect {xl xr t0 t1 a b c d : ℝ} {u F : ℝ × ℝ → ℝ}
    (hw : burgersWeakFormOn xl xr t0 t1 u F)
    (hsub : Set.Ioo a b ×ˢ Set.Ioo c d ⊆ Set.Ioo xl xr ×ˢ Set.Ioo t0 t1)
    (hu_c1 : ∀ p ∈ Set.Ioo a b ×ˢ Set.Ioo c d, ContDiffAt ℝ 1 u p)
    (hF_c1 : ∀ p ∈ Set.Ioo a b ×ˢ Set.Ioo c d, ContDiffAt ℝ 1 F p) :
    ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo c d, partialT u x t + partialX F x t = 0 := by
  obtain ⟨hu_c, _, _, hu_dt, _, hu_pt_c⟩ := c1_props_of_contDiffAt hu_c1
  obtain ⟨hF_c, _, hF_dx, _, hF_px_c, _⟩ := c1_props_of_contDiffAt hF_c1
  intro x₀ hx₀ t₀' ht₀'
  let a' : ℝ := (a + x₀) / 2; let b' : ℝ := (x₀ + b) / 2
  let c' : ℝ := (c + t₀') / 2; let d' : ℝ := (t₀' + d) / 2
  have haa' : a < a' := by dsimp only [a']; linarith [hx₀.1]
  have ha'x : a' < x₀ := by dsimp only [a']; linarith [hx₀.1]
  have hxb' : x₀ < b' := by dsimp only [b']; linarith [hx₀.2]
  have hb'b : b' < b := by dsimp only [b']; linarith [hx₀.2]
  have hcc' : c < c' := by dsimp only [c']; linarith [ht₀'.1]
  have hc't : c' < t₀' := by dsimp only [c']; linarith [ht₀'.1]
  have htd' : t₀' < d' := by dsimp only [d']; linarith [ht₀'.2]
  have hd'd : d' < d := by dsimp only [d']; linarith [ht₀'.2]
  have hbox_sub : Set.Icc a' b' ×ˢ Set.Icc c' d' ⊆ Set.Ioo a b ×ˢ Set.Ioo c d :=
    Set.prod_mono (Icc_subset_Ioo haa' hb'b) (Icc_subset_Ioo hcc' hd'd)
  have houter_l := hsub (a := (a', c')) ⟨⟨haa', ha'x.trans hx₀.2⟩, ⟨hcc', hc't.trans ht₀'.2⟩⟩
  have houter_r := hsub (a := (b', d')) ⟨⟨hx₀.1.trans hxb', hb'b⟩, ⟨ht₀'.1.trans htd', hd'd⟩⟩
  have hxa : xl ≤ a' := houter_l.1.1.le; have hbx : b' ≤ xr := houter_r.1.2.le
  have htc : t0 ≤ c' := houter_l.2.1.le; have hdt : d' ≤ t1 := houter_r.2.2.le
  let gShift : ℝ × ℝ → ℝ := fun q ↦ partialT u q.1 (q.2 + c') + partialX F q.1 (q.2 + c')
  have hg_cont : ContinuousOn gShift (spaceTimeRect a' b' (d' - c')) := by
    have hsh : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, q.2 + c')) (spaceTimeRect a' b' (d' - c')) :=
      continuousOn_fst.prodMk (continuousOn_snd.add continuousOn_const)
    refine (hu_pt_c.add hF_px_c).comp hsh fun q hq ↦ ?_
    rw [mem_spaceTimeRect] at hq
    exact hbox_sub ⟨Ioo_subset_Icc_self hq.1,
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have htest : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ spaceTimeRect a' b' (d' - c') →
      rectIntegral a' b' 0 (d' - c') (fun q ↦ gShift q * φ q) = 0 := by
    intro φ hφ hsuppφ
    let δu : ℝ × ℝ → ℝ := fun p ↦ φ (p.1, p.2 - c')
    have hδu_cd : ContDiff ℝ ∞ δu :=
      hφ.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
    have hδu_supp : tsupport δu ⊆ Set.Ioo a' b' ×ˢ Set.Ioo c' d' := by
      have hcl : IsClosed ((fun p : ℝ × ℝ ↦ (p.1, p.2 - c')) ⁻¹' tsupport φ) :=
        (isClosed_tsupport φ).preimage (continuous_fst.prodMk (continuous_snd.sub continuous_const))
      have hsub_supp : Function.support δu ⊆ (fun p : ℝ × ℝ ↦ (p.1, p.2 - c')) ⁻¹' tsupport φ :=
        fun p hp ↦ subset_tsupport φ (Function.mem_support.mpr (Function.mem_support.mp hp))
      refine (closure_minimal hsub_supp hcl).trans fun p hp ↦ ?_
      have hm := hsuppφ hp; rw [mem_spaceTimeRect] at hm
      exact ⟨hm.1, ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩⟩
    have hδu_out : ∀ p, p ∉ Set.Ioo a' b' ×ˢ Set.Ioo c' d' → δu p = 0 := fun p hp ↦
      Function.notMem_support.mp fun hm ↦ hp (hδu_supp (subset_tsupport _ hm))
    have hδu_pt_out : ∀ p, p ∉ tsupport δu → partialT δu p.1 p.2 = 0 := by
      intro p hp
      have hev : (fun s ↦ δu (p.1, s)) =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport δu).isOpen_compl.preimage
          (continuous_const.prodMk continuous_id) |>.mem_nhds hp] with s hs
        exact Function.notMem_support.mp fun hm ↦ hs (subset_tsupport _ hm)
      rw [partialT_apply, hev.deriv_eq, deriv_const]
    have hδu_px_out : ∀ p, p ∉ tsupport δu → partialX δu p.1 p.2 = 0 := by
      intro p hp
      have hev : (fun y ↦ δu (y, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport δu).isOpen_compl.preimage
          (continuous_id.prodMk continuous_const) |>.mem_nhds hp] with y hy
        exact Function.notMem_support.mp fun hm ↦ hy (subset_tsupport _ hm)
      rw [partialX_apply, hev.deriv_eq, deriv_const]
    obtain ⟨hδ_c, _, hδ_dx, hδ_dt, hδ_px_c, hδ_pt_c⟩ :=
      c1_props_of_contDiffAt (S := Set.univ) fun _ _ ↦ (hδu_cd.of_le (by simp)).contDiffAt
    have hw0 := hw δu hδu_cd (hδu_supp.trans
      ((Set.prod_mono (Ioo_subset_Ioo haa'.le hb'b.le)
        (Ioo_subset_Ioo hcc'.le hd'd.le)).trans hsub))
    have hcont_full : ContinuousOn
        (fun p ↦ u p * partialT δu p.1 p.2 + F p * partialX δu p.1 p.2)
        (Set.Icc xl xr ×ˢ Set.Icc t0 t1) := by
      intro p _
      by_cases hp : p ∈ Set.Ioo a' b' ×ˢ Set.Ioo c' d'
      · have hopen_box : IsOpen (Set.Ioo a' b' ×ˢ Set.Ioo c' d') := isOpen_Ioo.prod isOpen_Ioo
        have hmem_box : Set.Ioo a' b' ×ˢ Set.Ioo c' d' ∈ 𝓝 p := hopen_box.mem_nhds hp
        have hbox_oo : Set.Ioo a' b' ×ˢ Set.Ioo c' d' ⊆ Set.Ioo a b ×ˢ Set.Ioo c d :=
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hbox_sub
        exact ((((hu_c.mono hbox_oo).continuousAt hmem_box).mul
          (hδ_pt_c.continuousAt (mem_univ p |> isOpen_univ.mem_nhds))).add
          (((hF_c.mono hbox_oo).continuousAt hmem_box).mul
          (hδ_px_c.continuousAt (mem_univ p |> isOpen_univ.mem_nhds)))).continuousWithinAt
      · have hp_not : p ∉ tsupport δu := fun hm ↦ hp (hδu_supp hm)
        have hev0 : (fun q ↦ u q * partialT δu q.1 q.2 + F q * partialX δu q.1 q.2) =ᶠ[𝓝 p]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport δu).isOpen_compl.mem_nhds hp_not] with q hq
          rw [hδu_pt_out q hq, hδu_px_out q hq, mul_zero, mul_zero, add_zero]
        exact (continuousAt_const.congr hev0.symm).continuousWithinAt
    have hadd_rect : rectIntegral a' b' c' d'
        (fun p ↦ u p * partialT δu p.1 p.2 + F p * partialX δu p.1 p.2) =
        rectIntegral a' b' c' d' (fun p ↦ u p * partialT δu p.1 p.2) +
          rectIntegral a' b' c' d' (fun p ↦ F p * partialX δu p.1 p.2) :=
      rectIntegral_add (ha'x.trans hxb').le (hc't.trans htd').le
        ((hu_c.mono hbox_sub).mul (hδ_pt_c.mono (subset_univ _)))
        ((hF_c.mono hbox_sub).mul (hδ_px_c.mono (subset_univ _)))
    rw [rectIntegral_eq_subrect_of_support_subset hxa (ha'x.trans hxb').le hbx
      htc (hc't.trans htd').le hdt hcont_full (fun p hp ↦ by
        by_contra hnot
        have hnot' : p ∉ tsupport δu := fun hm ↦ hnot (hδu_supp hm)
        exact hp (by rw [hδu_pt_out p hnot', hδu_px_out p hnot', mul_zero, mul_zero, add_zero])),
      hadd_rect,
      rectIntegral_mul_partialT_eq (ha'x.trans hxb').le (hc't.trans htd').le
        (hu_c.mono hbox_sub) (hδ_c.mono (subset_univ _))
        (fun x hx t ht ↦ (hu_dt (x, t) (hbox_sub ⟨hx, Ioo_subset_Icc_self ht⟩)).differentiableAt)
        (fun x _ t _ ↦ (hδ_dt (x, t) trivial).differentiableAt)
        (hu_pt_c.mono hbox_sub) (hδ_pt_c.mono (subset_univ _)),
      rectIntegral_mul_partialX_eq (ha'x.trans hxb').le (hc't.trans htd').le
        (hF_c.mono hbox_sub) (hδ_c.mono (subset_univ _))
        (fun x hx t ht ↦ (hF_dx (x, t) (hbox_sub ⟨Ioo_subset_Icc_self hx, ht⟩)).differentiableAt)
        (fun x _ t _ ↦ (hδ_dx (x, t) trivial).differentiableAt)
        (hF_px_c.mono hbox_sub) (hδ_px_c.mono (subset_univ _))] at hw0
    have hbnd_t : (∫ x in a'..b', (u (x, d') * δu (x, d') - u (x, c') * δu (x, c'))) = 0 := by
      rw [intervalIntegral.integral_congr fun x _ ↦ by
        rw [hδu_out (x, d') (fun h ↦ lt_irrefl d' h.2.2),
          hδu_out (x, c') (fun h ↦ lt_irrefl c' h.2.1), mul_zero, mul_zero, sub_self],
        intervalIntegral.integral_zero]
    have hbnd_x : (∫ t in c'..d', (F (b', t) * δu (b', t) - F (a', t) * δu (a', t))) = 0 := by
      rw [intervalIntegral.integral_congr fun t _ ↦ by
        rw [hδu_out (b', t) (fun h ↦ lt_irrefl b' h.1.2),
          hδu_out (a', t) (fun h ↦ lt_irrefl a' h.1.1), mul_zero, mul_zero, sub_self],
        intervalIntegral.integral_zero]
    rw [hbnd_t, hbnd_x, zero_sub, zero_sub] at hw0
    have hbox_int : rectIntegral a' b' c' d'
        (fun p ↦ (partialT u p.1 p.2 + partialX F p.1 p.2) * δu p) = 0 := by
      have hadd_pde : rectIntegral a' b' c' d'
          (fun p ↦ partialT u p.1 p.2 * δu p + partialX F p.1 p.2 * δu p) =
          rectIntegral a' b' c' d' (fun p ↦ partialT u p.1 p.2 * δu p) +
            rectIntegral a' b' c' d' (fun p ↦ partialX F p.1 p.2 * δu p) :=
        rectIntegral_add (ha'x.trans hxb').le (hc't.trans htd').le
          ((hu_pt_c.mono hbox_sub).mul (hδ_c.mono (subset_univ _)))
          ((hF_px_c.mono hbox_sub).mul (hδ_c.mono (subset_univ _)))
      rw [rectIntegral_congr (ha'x.trans hxb').le (hc't.trans htd').le
          fun p _ ↦ add_mul _ _ _, hadd_pde]
      linarith
    rw [rectIntegral_apply] at hbox_int ⊢
    have hsh_eq : ∀ x ∈ uIcc a' b', (∫ t in (0 : ℝ)..(d' - c'), gShift (x, t) * φ (x, t)) =
        ∫ t in c'..d', (partialT u x t + partialX F x t) * δu (x, t) := fun x _ ↦ by
      have hc := intervalIntegral.integral_comp_add_right
        (fun t ↦ (partialT u x t + partialX F x t) * δu (x, t)) c' (a := 0) (b := d' - c')
      simp only [zero_add, sub_add_cancel] at hc
      rw [← hc]; exact intervalIntegral.integral_congr fun t _ ↦ by
        simp only [gShift, δu, add_sub_cancel_right]
    rw [intervalIntegral.integral_congr hsh_eq]; exact hbox_int
  have hv := eq_zero_of_rectIntegral_mul_test_eq_zero hg_cont htest (x₀, t₀' - c')
    (by rw [mem_spaceTimeRect]; exact ⟨⟨ha'x, hxb'⟩, ⟨by linarith, by linarith⟩⟩)
  simpa [gShift, sub_add_cancel] using hv

/-- Arc-length speed $\frac{d\mathcal{S}}{dt} = \sqrt{1 + (s')^2}$ along a discontinuity curve
$x = s(t)$ parameterized by time $t$. -/
def interfaceArcSpeed (s' : ℝ) : ℝ :=
  Real.sqrt (1 + s' ^ 2)

/-- Definitional expansion of `interfaceArcSpeed`. -/
theorem interfaceArcSpeed_def :
    interfaceArcSpeed = fun s' ↦ Real.sqrt (1 + s' ^ 2) := (rfl)

/-- Pointwise evaluation of `interfaceArcSpeed`. -/
@[simp, grind =]
theorem interfaceArcSpeed_apply (s' : ℝ) :
    interfaceArcSpeed s' = Real.sqrt (1 + s' ^ 2) := (rfl)

/-- `interfaceArcSpeed s'` is strictly positive for all $s' \in \mathbb{R}$. -/
theorem interfaceArcSpeed_pos (s' : ℝ) : 0 < interfaceArcSpeed s' :=
  Real.sqrt_pos.mpr (by positivity)

/-- Outward unit normal $\boldsymbol{n} = \frac{1}{\sqrt{1 + (s')^2}}(1, -s')$ from the left
region $\{x < s(t)\}$ along $x = s(t)$ in $(x, t)$ coordinates. -/
def interfaceUnitNormal (s' : ℝ) : ℝ × ℝ :=
  (1 / Real.sqrt (1 + s' ^ 2), -s' / Real.sqrt (1 + s' ^ 2))

/-- Definitional expansion of `interfaceUnitNormal`. -/
theorem interfaceUnitNormal_def :
    interfaceUnitNormal = fun s' ↦ (1 / Real.sqrt (1 + s' ^ 2), -s' / Real.sqrt (1 + s' ^ 2)) :=
  (rfl)

/-- Pointwise evaluation of `interfaceUnitNormal`. -/
@[simp, grind =]
theorem interfaceUnitNormal_apply (s' : ℝ) :
    interfaceUnitNormal s' = (1 / Real.sqrt (1 + s' ^ 2), -s' / Real.sqrt (1 + s' ^ 2)) := (rfl)

/-- `interfaceUnitNormal s'` has unit Euclidean norm. -/
theorem interfaceUnitNormal_norm_sq (s' : ℝ) :
    (interfaceUnitNormal s').1 ^ 2 + (interfaceUnitNormal s').2 ^ 2 = 1 := by
  have hpos : 0 < 1 + s' ^ 2 := by positivity
  have hsq : Real.sqrt (1 + s' ^ 2) ^ 2 = 1 + s' ^ 2 := Real.sq_sqrt hpos.le
  simp only [interfaceUnitNormal_apply]
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
  nlinarith

/-- Line-element reduction along $x = s(t)$:
$$\bigl((F_- - F_+)\,n_1 + (u_- - u_+)\,n_2\bigr)\,\frac{d\mathcal{S}}{dt}
  = (F_- - F_+) - (u_- - u_+)\,s'.$$ -/
theorem interfaceJumpLineIntegrand_eq (uMinus uPlus FMinus FPlus s' : ℝ) :
    ((FMinus - FPlus) * (interfaceUnitNormal s').1 +
      (uMinus - uPlus) * (interfaceUnitNormal s').2) * interfaceArcSpeed s' =
      (FMinus - FPlus) - (uMinus - uPlus) * s' := by
  have hne : Real.sqrt (1 + s' ^ 2) ≠ 0 := (interfaceArcSpeed_pos s').ne'
  simp only [interfaceUnitNormal_apply, interfaceArcSpeed_apply]
  field_simp [hne]
  ring

/-- Helper: Fubini swap for `rectIntegral` of a field agreeing with continuous functions $g_L, g_R$
on open neighborhoods $U_L, U_R$ of the left and right subdomains $\{x \le s(t)\}$ and
$\{s(t) \le x\}$ of $[x_l, x_r] \times [t_0, t_1]$. -/
private lemma rectIntegral_swap_split_curve {xl xr t0 t1 : ℝ} {s : ℝ → ℝ}
    {g gL gR : ℝ × ℝ → ℝ} {UL UR : Set (ℝ × ℝ)} (hx : xl ≤ xr) (ht : t0 ≤ t1)
    (hs : ContinuousOn s (Set.Icc t0 t1))
    (hUL_sub : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, p.1 ≤ s p.2 → p ∈ UL)
    (hUR_sub : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, s p.2 ≤ p.1 → p ∈ UR)
    (hgL : ContinuousOn gL UL) (hgR : ContinuousOn gR UR)
    (heqL : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, p.1 < s p.2 → g p = gL p)
    (heqR : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, s p.2 < p.1 → g p = gR p) :
    rectIntegral xl xr t0 t1 g = ∫ t in t0..t1, ∫ x in xl..xr, g (x, t) := by
  let Rcc : Set (ℝ × ℝ) := Set.Icc xl xr ×ˢ Set.Icc t0 t1
  let Roc : Set (ℝ × ℝ) := Set.Ioc xl xr ×ˢ Set.Ioc t0 t1
  have hsub : Roc ⊆ Rcc := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hK : IsCompact Rcc := isCompact_Icc.prod isCompact_Icc
  let KL : Set (ℝ × ℝ) := {p ∈ Rcc | p.1 ≤ s p.2}
  let KR : Set (ℝ × ℝ) := {p ∈ Rcc | s p.2 ≤ p.1}
  have hcont_sub : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 - s p.2) Rcc :=
    continuousOn_fst.sub (hs.comp continuousOn_snd fun _ hp ↦ hp.2)
  have hKL_cl : IsClosed KL := by
    have heq : KL = {p ∈ Rcc | p.1 - s p.2 ≤ 0} := by ext p; simp [KL]
    rw [heq]; exact hcont_sub.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  have hKR_cl : IsClosed KR := by
    have heq : KR = {p ∈ Rcc | 0 ≤ p.1 - s p.2} := by ext p; simp [KR, sub_nonneg]
    rw [heq]; exact hcont_sub.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici
  have hKL_sub : KL ⊆ UL := fun p hp ↦ hUL_sub p hp.1 hp.2
  have hKR_sub : KR ⊆ UR := fun p hp ↦ hUR_sub p hp.1 hp.2
  have hint_gL : IntegrableOn gL KL :=
    (hgL.mono hKL_sub).integrableOn_compact (hK.of_isClosed_subset hKL_cl fun _ hp ↦ hp.1)
  have hint_gR : IntegrableOn gR KR :=
    (hgR.mono hKR_sub).integrableOn_compact (hK.of_isClosed_subset hKR_cl fun _ hp ↦ hp.1)
  let SL : Set (ℝ × ℝ) := Roc ∩ (KL \ KR)
  let SR : Set (ℝ × ℝ) := Roc ∩ (KR \ KL)
  let S0 : Set (ℝ × ℝ) := Roc ∩ (KL ∩ KR)
  have hmeas_Roc : MeasurableSet Roc := measurableSet_Ioc.prod measurableSet_Ioc
  have hmeas_SL : MeasurableSet SL :=
    hmeas_Roc.inter (hKL_cl.measurableSet.diff hKR_cl.measurableSet)
  have hmeas_SR : MeasurableSet SR :=
    hmeas_Roc.inter (hKR_cl.measurableSet.diff hKL_cl.measurableSet)
  have hmeas_S0 : MeasurableSet S0 :=
    hmeas_Roc.inter (hKL_cl.measurableSet.inter hKR_cl.measurableSet)
  have hnull_S0 : volume S0 = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas_S0]
    have hslice : ∀ t : ℝ, volume ((fun x ↦ (x, t)) ⁻¹' S0) = 0 := fun t ↦
      measure_mono_null (fun x hx ↦ show x ∈ ({s t} : Set ℝ) from le_antisymm hx.2.1.2 hx.2.2.2)
        Real.volume_singleton
    simp only [hslice, lintegral_zero]
  have hint_SL : IntegrableOn g SL :=
    (hint_gL.mono_set (fun _ hp ↦ hp.2.1 : SL ⊆ KL)).congr_fun
      (fun p hp ↦ (heqL p (hsub hp.1)
        (lt_of_le_of_ne hp.2.1.2 fun heq ↦ hp.2.2 ⟨hp.2.1.1, heq.symm.le⟩)).symm)
      hmeas_SL
  have hint_SR : IntegrableOn g SR :=
    (hint_gR.mono_set (fun _ hp ↦ hp.2.1 : SR ⊆ KR)).congr_fun
      (fun p hp ↦ (heqR p (hsub hp.1)
        (lt_of_le_of_ne hp.2.1.2 fun heq ↦ hp.2.2 ⟨hp.2.1.1, heq.symm.le⟩)).symm)
      hmeas_SR
  have hint_S0 : IntegrableOn g S0 := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hnull_S0]
    exact integrable_zero_measure
  have hunion : Roc = (SL ∪ SR) ∪ S0 := by
    ext p; simp only [SL, SR, S0, KL, KR, mem_union, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
    constructor
    · intro hp; rcases le_total p.1 (s p.2) with h1 | h2
      · by_cases h2' : s p.2 ≤ p.1
        · exact Or.inr ⟨hp, ⟨⟨hsub hp, h1⟩, ⟨hsub hp, h2'⟩⟩⟩
        · exact Or.inl (Or.inl ⟨hp, ⟨⟨hsub hp, h1⟩, fun h ↦ h2' h.2⟩⟩)
      · by_cases h1' : p.1 ≤ s p.2
        · exact Or.inr ⟨hp, ⟨⟨hsub hp, h1'⟩, ⟨hsub hp, h2⟩⟩⟩
        · exact Or.inl (Or.inr ⟨hp, ⟨⟨hsub hp, h2⟩, fun h ↦ h1' h.2⟩⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hint_uIoc : IntegrableOn (Function.uncurry fun x t ↦ g (x, t))
      (uIoc xl xr ×ˢ uIoc t0 t1) := by
    dsimp only [Roc] at hunion
    rw [uIoc_of_le hx, uIoc_of_le ht, hunion]
    exact (hint_SL.union hint_SR).union hint_S0
  rw [rectIntegral_apply]
  exact intervalIntegral_intervalIntegral_swap hint_uIoc

/-- Helper: moving-endpoint integral $t \mapsto \int_{a(t)}^{b(t)} w(x, t)\,dx$ is continuous on
$[t_0, t_1]$ when $a, b$ are continuous on $[t_0, t_1]$ and $w$ is continuous on an open
neighborhood $U$ of every slice segment $[[a(t), b(t)]] \times \{t\}$. -/
private lemma continuousOn_movingIntervalIntegral {w : ℝ × ℝ → ℝ} {a b : ℝ → ℝ}
    {t0 t1 : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hseg : ∀ t ∈ Set.Icc t0 t1, ∀ x ∈ uIcc (a t) (b t), (x, t) ∈ U)
    (hw : ContinuousOn w U)
    (ha : ContinuousOn a (Set.Icc t0 t1)) (hb : ContinuousOn b (Set.Icc t0 t1)) :
    ContinuousOn (fun t ↦ ∫ x in a t..b t, w (x, t)) (Set.Icc t0 t1) := by
  intro t ht
  obtain ⟨ε, hε, hRect⟩ := exists_thickening_rect hU (hseg t ht)
  let L : ℝ := min (a t) (b t) - ε / 2
  let R : ℝ := max (a t) (b t) + ε / 2
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image (hw.mono hRect).norm
  let M : ℝ := max B 0
  have ha_t : a t ∈ Set.Icc L R := ⟨by dsimp only [L]; linarith [min_le_left (a t) (b t)],
    by dsimp only [R]; linarith [le_max_left (a t) (b t)]⟩
  have hb_t : b t ∈ Set.Icc L R := ⟨by dsimp only [L]; linarith [min_le_right (a t) (b t)],
    by dsimp only [R]; linarith [le_max_right (a t) (b t)]⟩
  have ha_ev : ∀ᶠ τ in 𝓝[Set.Icc t0 t1] t, a τ ∈ Set.Icc L R :=
    (ha t ht).eventually (Icc_mem_nhds (by dsimp only [L]; linarith [min_le_left (a t) (b t)])
      (by dsimp only [R]; linarith [le_max_left (a t) (b t)]))
  have hb_ev : ∀ᶠ τ in 𝓝[Set.Icc t0 t1] t, b τ ∈ Set.Icc L R :=
    (hb t ht).eventually (Icc_mem_nhds (by dsimp only [L]; linarith [min_le_right (a t) (b t)])
      (by dsimp only [R]; linarith [le_max_right (a t) (b t)]))
  have ht_ev : ∀ᶠ τ in 𝓝[Set.Icc t0 t1] t, τ ∈ Set.Icc (t - ε / 2) (t + ε / 2) :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
  have ht_fixed : Tendsto (fun τ ↦ ∫ x in a t..b t, w (x, τ)) (𝓝[Set.Icc t0 t1] t)
      (𝓝 (∫ x in a t..b t, w (x, t))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [ht_ev] with τ hτ
      have hc_sl : ContinuousOn (fun x ↦ w (x, τ)) (uIcc (a t) (b t)) :=
        ((hw.mono hRect).comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
          ⟨uIcc_subset_Icc ha_t hb_t hx, hτ⟩).congr fun _ _ ↦ rfl
      exact (hc_sl.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [ht_ev] with τ hτ
      exact Eventually.of_forall fun x hx ↦
        (hB ⟨(x, τ), ⟨uIoc_subset_uIcc.trans (uIcc_subset_Icc ha_t hb_t) hx, hτ⟩, rfl⟩).trans
          (le_max_left B 0)
    · refine Eventually.of_forall fun x hx ↦ ?_
      have hxLR : x ∈ Set.Icc L R := uIoc_subset_uIcc.trans (uIcc_subset_Icc ha_t hb_t) hx
      exact (ContinuousAt.comp (g := w) (f := fun τ ↦ (x, τ))
        (hw.continuousAt (hU.mem_nhds (hRect ⟨hxLR, ⟨by linarith, by linarith⟩⟩)))
        (continuous_const.prodMk continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have ht_tail : ∀ (c : ℝ → ℝ) (hct : c t ∈ Set.Icc L R)
      (hc_ev : ∀ᶠ τ in 𝓝[Set.Icc t0 t1] t, c τ ∈ Set.Icc L R)
      (hc_cont : ContinuousWithinAt c (Set.Icc t0 t1) t),
      Tendsto (fun τ ↦ ∫ x in c t..c τ, w (x, τ)) (𝓝[Set.Icc t0 t1] t) (𝓝 0) := by
    intro c hct hc_ev hc_cont
    refine squeeze_zero_norm' (a := fun τ ↦ M * |c τ - c t|) ?_ ?_
    · filter_upwards [hc_ev, ht_ev] with τ hcτ hτ
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
        (hB ⟨(x, τ), ⟨uIoc_subset_uIcc.trans (uIcc_subset_Icc hct hcτ) hx, hτ⟩, rfl⟩).trans
          (le_max_left B 0)
    · have h0 : Tendsto (fun τ ↦ c τ - c t) (𝓝[Set.Icc t0 t1] t) (𝓝 (c t - c t)) :=
        hc_cont.tendsto.sub tendsto_const_nhds
      rw [sub_self] at h0
      simpa using (h0.abs.const_mul M)
  have hev_split : (fun τ ↦ ∫ x in a τ..b τ, w (x, τ)) =ᶠ[𝓝[Set.Icc t0 t1] t]
      fun τ ↦ (∫ x in a t..b t, w (x, τ)) + (∫ x in b t..b τ, w (x, τ)) -
        ∫ x in a t..a τ, w (x, τ) := by
    filter_upwards [ha_ev, hb_ev, ht_ev] with τ haτ hbτ hτ
    have hc : ContinuousOn (fun x ↦ w (x, τ)) (Set.Icc L R) :=
      (hw.mono hRect).comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hτ⟩
    have hii : ∀ x₁ x₂, x₁ ∈ Set.Icc L R → x₂ ∈ Set.Icc L R →
        IntervalIntegrable (fun x ↦ w (x, τ)) volume x₁ x₂ := fun x₁ x₂ hx₁ hx₂ ↦
      (hc.mono (uIcc_subset_Icc hx₁ hx₂)).intervalIntegrable
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hii (a t) (b t) ha_t hb_t) (hii (b t) (b τ) hb_t hbτ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hii (a t) (a τ) ha_t haτ) (hii (a τ) (b τ) haτ hbτ)
    linarith
  have hlim := (ht_fixed.add (ht_tail b hb_t hb_ev (hb t ht))).sub (ht_tail a ha_t ha_ev (ha t ht))
  rw [add_zero, sub_zero] at hlim
  exact hlim.congr' hev_split.symm

/-- **Two-dimensional split-domain integration by parts** across a smooth interface curve
$x = s(t)$ inside $(x_l, x_r) \times (t_0, t_1)$: for any smooth test function $\delta u$ with
compact topological support inside $(x_l, x_r) \times (t_0, t_1)$,
$$\int_{x_l}^{x_r}\!\int_{t_0}^{t_1}
  \bigl(u\,\partial_t \delta u + F\,\partial_x \delta u\bigr)\,dt\,dx
  = -\!\int_{t_0}^{t_1}\!\int_{x_l}^{s(t)} (\partial_t u + \partial_x F)\,\delta u\,dx\,dt
    -\!\int_{t_0}^{t_1}\!\int_{s(t)}^{x_r} (\partial_t u + \partial_x F)\,\delta u\,dx\,dt
    +\!\int_{t_0}^{t_1} \delta u(s(t), t)\,
      \bigl((F_- - F_+) - (u_- - u_+)\,s'(t)\bigr)\,dt.$$ -/
theorem rectIntegral_weakForm_split_interface {xl xr t0 t1 : ℝ} {s : ℝ → ℝ}
    {u F uL FL uR FR : ℝ × ℝ → ℝ} {UL UR : Set (ℝ × ℝ)}
    (hxlxr : xl < xr) (ht0t1 : t0 < t1)
    (hs_c1 : ∀ t ∈ Set.Icc t0 t1, HasDerivAt s (deriv s t) t)
    (hs_deriv_c : ContinuousOn (deriv s) (Set.Icc t0 t1))
    (hs_in : ∀ t ∈ Set.Icc t0 t1, s t ∈ Set.Ioo xl xr)
    (hUL : IsOpen UL) (hUR : IsOpen UR)
    (hUL_sub : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, p.1 ≤ s p.2 → p ∈ UL)
    (hUR_sub : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, s p.2 ≤ p.1 → p ∈ UR)
    (huL_c1 : ∀ p ∈ UL, ContDiffAt ℝ 1 uL p)
    (hFL_c1 : ∀ p ∈ UL, ContDiffAt ℝ 1 FL p)
    (huR_c1 : ∀ p ∈ UR, ContDiffAt ℝ 1 uR p)
    (hFR_c1 : ∀ p ∈ UR, ContDiffAt ℝ 1 FR p)
    (hu_L : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, p.1 < s p.2 → u p = uL p)
    (hF_L : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, p.1 < s p.2 → F p = FL p)
    (hu_R : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, s p.2 < p.1 → u p = uR p)
    (hF_R : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, s p.2 < p.1 → F p = FR p)
    {δu : ℝ × ℝ → ℝ} (hδu_cd : ContDiff ℝ ∞ δu)
    (hδu_supp : tsupport δu ⊆ Set.Ioo xl xr ×ˢ Set.Ioo t0 t1) :
    rectIntegral xl xr t0 t1
      (fun p ↦ u p * partialT δu p.1 p.2 + F p * partialX δu p.1 p.2) =
      -(∫ t in t0..t1, ∫ x in xl..s t, (partialT u x t + partialX F x t) * δu (x, t)) -
        (∫ t in t0..t1, ∫ x in s t..xr, (partialT u x t + partialX F x t) * δu (x, t)) +
        ∫ t in t0..t1, δu (s t, t) *
          ((FL (s t, t) - FR (s t, t)) - (uL (s t, t) - uR (s t, t)) * deriv s t) := by
  have hs_cont : ContinuousOn s (Set.Icc t0 t1) :=
    fun t ht ↦ (hs_c1 t ht).continuousAt.continuousWithinAt
  have hδu_c1 : ContDiff ℝ 1 δu := hδu_cd.of_le (by simp)
  obtain ⟨hδ_c, _, hδ_dx, hδ_dt, hδ_px_c, hδ_pt_c⟩ :=
    c1_props_of_contDiffAt (S := Set.univ) fun _ _ ↦ hδu_c1.contDiffAt
  obtain ⟨huL_c, _, _, huL_dt, _, huL_pt_c⟩ := c1_props_of_contDiffAt huL_c1
  obtain ⟨hFL_c, _, hFL_dx, _, hFL_px_c, _⟩ := c1_props_of_contDiffAt hFL_c1
  obtain ⟨huR_c, _, _, huR_dt, _, huR_pt_c⟩ := c1_props_of_contDiffAt huR_c1
  obtain ⟨hFR_c, _, hFR_dx, _, hFR_px_c, _⟩ := c1_props_of_contDiffAt hFR_c1
  have hδ_out : ∀ p, p ∉ Set.Ioo xl xr ×ˢ Set.Ioo t0 t1 → δu p = 0 := fun p hp ↦
    Function.notMem_support.mp fun hm ↦ hp (hδu_supp (subset_tsupport _ hm))
  have hswap := rectIntegral_swap_split_curve
    (g := fun p ↦ u p * partialT δu p.1 p.2 + F p * partialX δu p.1 p.2)
    hxlxr.le ht0t1.le hs_cont hUL_sub hUR_sub
    ((huL_c.mul (hδ_pt_c.mono (subset_univ _))).add (hFL_c.mul (hδ_px_c.mono (subset_univ _))))
    ((huR_c.mul (hδ_pt_c.mono (subset_univ _))).add (hFR_c.mul (hδ_px_c.mono (subset_univ _))))
    (fun p hp hlt ↦ by rw [hu_L p hp hlt, hF_L p hp hlt]; rfl)
    (fun p hp hgt ↦ by rw [hu_R p hp hgt, hF_R p hp hgt]; rfl)
  let IL : ℝ → ℝ := fun t ↦ ∫ x in xl..s t, uL (x, t) * δu (x, t)
  let IR : ℝ → ℝ := fun t ↦ ∫ x in s t..xr, uR (x, t) * δu (x, t)
  let dSum : ℝ → ℝ := fun t ↦
    ((∫ x in xl..s t, (partialT uL x t * δu (x, t) + uL (x, t) * partialT δu x t)) +
      uL (s t, t) * δu (s t, t) * deriv s t) +
    ((∫ x in s t..xr, (partialT uR x t * δu (x, t) + uR (x, t) * partialT δu x t)) -
      uR (s t, t) * δu (s t, t) * deriv s t)
  have hILR_deriv : ∀ t ∈ Set.Icc t0 t1, HasDerivAt (fun τ ↦ IL τ + IR τ) (dSum t) t := by
    intro t ht; have hst := hs_in t ht
    have hdL := hasDerivAt_movingIntervalIntegral hUL
      (by rw [uIcc_of_le hst.1.le]; exact fun x hx ↦
        hUL_sub (x, t) ⟨⟨hx.1, hx.2.trans hst.2.le⟩, ht⟩ hx.2)
      (fun p hp ↦ (huL_c1 p hp).mul hδu_c1.contDiffAt) (hasDerivAt_const t xl) (hs_c1 t ht)
    have hdR := hasDerivAt_movingIntervalIntegral hUR
      (by rw [uIcc_of_le hst.2.le]; exact fun x hx ↦
        hUR_sub (x, t) ⟨⟨hst.1.le.trans hx.1, hx.2⟩, ht⟩ hx.1)
      (fun p hp ↦ (huR_c1 p hp).mul hδu_c1.contDiffAt) (hs_c1 t ht) (hasDerivAt_const t xr)
    rw [hδ_out (xl, t) (fun h ↦ lt_irrefl xl h.1.1), mul_zero, sub_zero] at hdL
    rw [hδ_out (xr, t) (fun h ↦ lt_irrefl xr h.1.2), mul_zero, add_zero] at hdR
    have hcL : (∫ x in xl..s t, partialT (fun q ↦ uL q * δu q) x t) =
        ∫ x in xl..s t, (partialT uL x t * δu (x, t) + uL (x, t) * partialT δu x t) :=
      intervalIntegral_congr_Ioo hst.1.le fun x hx ↦ partialT_mul
        (huL_dt (x, t) (hUL_sub (x, t)
          ⟨⟨hx.1.le, hx.2.le.trans hst.2.le⟩, ht⟩ hx.2.le)).differentiableAt
        (hδ_dt (x, t) (mem_univ _)).differentiableAt
    have hcR : (∫ x in s t..xr, partialT (fun q ↦ uR q * δu q) x t) =
        ∫ x in s t..xr, (partialT uR x t * δu (x, t) + uR (x, t) * partialT δu x t) :=
      intervalIntegral_congr_Ioo hst.2.le fun x hx ↦ partialT_mul
        (huR_dt (x, t) (hUR_sub (x, t)
          ⟨⟨hst.1.le.trans hx.1.le, hx.2.le⟩, ht⟩ hx.1.le)).differentiableAt
        (hδ_dt (x, t) (mem_univ _)).differentiableAt
    rw [hcL] at hdL; rw [hcR] at hdR
    exact hdL.add hdR
  have hcurve_emb : ContinuousOn (fun t ↦ (s t, t)) (Set.Icc t0 t1) :=
    hs_cont.prodMk continuousOn_id
  have huL_s : ContinuousOn (fun t ↦ uL (s t, t)) (Set.Icc t0 t1) :=
    huL_c.comp hcurve_emb fun t ht ↦ hUL_sub (s t, t)
      ⟨⟨(hs_in t ht).1.le, (hs_in t ht).2.le⟩, ht⟩ le_rfl
  have huR_s : ContinuousOn (fun t ↦ uR (s t, t)) (Set.Icc t0 t1) :=
    huR_c.comp hcurve_emb fun t ht ↦ hUR_sub (s t, t)
      ⟨⟨(hs_in t ht).1.le, (hs_in t ht).2.le⟩, ht⟩ le_rfl
  have hFL_s : ContinuousOn (fun t ↦ FL (s t, t)) (Set.Icc t0 t1) :=
    hFL_c.comp hcurve_emb fun t ht ↦ hUL_sub (s t, t)
      ⟨⟨(hs_in t ht).1.le, (hs_in t ht).2.le⟩, ht⟩ le_rfl
  have hFR_s : ContinuousOn (fun t ↦ FR (s t, t)) (Set.Icc t0 t1) :=
    hFR_c.comp hcurve_emb fun t ht ↦ hUR_sub (s t, t)
      ⟨⟨(hs_in t ht).1.le, (hs_in t ht).2.le⟩, ht⟩ le_rfl
  have hδ_s : ContinuousOn (fun t ↦ δu (s t, t)) (Set.Icc t0 t1) :=
    (hδ_c.mono (subset_univ _)).comp hcurve_emb fun _ _ ↦ mem_univ _
  have hsegL : ∀ t ∈ Set.Icc t0 t1, ∀ x ∈ uIcc xl (s t), (x, t) ∈ UL := fun t ht x hx ↦ by
    rw [uIcc_of_le (hs_in t ht).1.le] at hx
    exact hUL_sub (x, t) ⟨⟨hx.1, hx.2.trans (hs_in t ht).2.le⟩, ht⟩ hx.2
  have hsegR : ∀ t ∈ Set.Icc t0 t1, ∀ x ∈ uIcc (s t) xr, (x, t) ∈ UR := fun t ht x hx ↦ by
    rw [uIcc_of_le (hs_in t ht).2.le] at hx
    exact hUR_sub (x, t) ⟨⟨(hs_in t ht).1.le.trans hx.1, hx.2⟩, ht⟩ hx.1
  have hdSum_cont : ContinuousOn dSum (Set.Icc t0 t1) := by
    have hcL_int := continuousOn_movingIntervalIntegral (t0 := t0) (t1 := t1) hUL hsegL
      ((huL_pt_c.mul (hδ_c.mono (subset_univ _))).add (huL_c.mul (hδ_pt_c.mono (subset_univ _))))
      continuousOn_const hs_cont
    have hcR_int := continuousOn_movingIntervalIntegral (t0 := t0) (t1 := t1) hUR hsegR
      ((huR_pt_c.mul (hδ_c.mono (subset_univ _))).add (huR_c.mul (hδ_pt_c.mono (subset_univ _))))
      hs_cont continuousOn_const
    exact (hcL_int.add ((huL_s.mul hδ_s).mul hs_deriv_c)).add
      (hcR_int.sub ((huR_s.mul hδ_s).mul hs_deriv_c))
  have hftc_t : (∫ t in t0..t1, dSum t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0t1.le
      (fun t ht ↦ (hILR_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hILR_deriv t (Ioo_subset_Icc_self ht))
      (hdSum_cont.intervalIntegrable_of_Icc ht0t1.le)]
    have h0 : ∀ tb, (∀ x, δu (x, tb) = 0) → IL tb + IR tb = 0 := fun tb htb ↦ by
      dsimp only [IL, IR]
      have h0L : (∫ x in xl..s tb, uL (x, tb) * δu (x, tb)) = 0 := by
        rw [intervalIntegral.integral_congr fun x _ ↦ by rw [htb x, mul_zero],
          intervalIntegral.integral_zero]
      have h0R : (∫ x in s tb..xr, uR (x, tb) * δu (x, tb)) = 0 := by
        rw [intervalIntegral.integral_congr fun x _ ↦ by rw [htb x, mul_zero],
          intervalIntegral.integral_zero]
      rw [h0L, h0R, add_zero]
    rw [h0 t1 fun x ↦ hδ_out (x, t1) fun h ↦ lt_irrefl t1 h.2.2,
      h0 t0 fun x ↦ hδ_out (x, t0) fun h ↦ lt_irrefl t0 h.2.1, sub_zero]
  have hδ_end : ∀ t ∈ Set.Icc t0 t1, t ∉ Set.Ioo t0 t1 → ∀ x, δu (x, t) = 0 := by
    intro t ht hnot x; rcases eq_or_lt_of_le ht.1 with rfl | hgt0
    · exact hδ_out (x, t0) fun h ↦ lt_irrefl t0 h.2.1
    · have h_eq1 : t = t1 := le_antisymm ht.2 (not_lt.mp fun hlt1 ↦ hnot ⟨hgt0, hlt1⟩)
      rw [h_eq1]; exact hδ_out (x, t1) fun h ↦ lt_irrefl t1 h.2.2
  have hptL_eq : ∀ t ∈ Set.Icc t0 t1, ∀ x ∈ Set.Ioo xl (s t),
      partialT uL x t * δu (x, t) = partialT u x t * δu (x, t) := by
    intro t ht x hx; have hst := hs_in t ht
    by_cases ht_int : t ∈ Set.Ioo t0 t1
    · have hev : (fun τ ↦ uL (x, τ)) =ᶠ[𝓝 t] (fun τ ↦ u (x, τ)) := by
        filter_upwards [Icc_mem_nhds ht_int.1 ht_int.2,
          (hs_c1 t ht).continuousAt.eventually (Ioi_mem_nhds hx.2)] with τ hτ hlt
        exact (hu_L (x, τ) ⟨⟨hx.1.le, hx.2.le.trans hst.2.le⟩, hτ⟩ hlt).symm
      simp only [partialT_apply]; rw [hev.deriv_eq]
    · simp [hδ_end t ht ht_int x]
  have hptR_eq : ∀ t ∈ Set.Icc t0 t1, ∀ x ∈ Set.Ioo (s t) xr,
      partialT uR x t * δu (x, t) = partialT u x t * δu (x, t) := by
    intro t ht x hx; have hst := hs_in t ht
    by_cases ht_int : t ∈ Set.Ioo t0 t1
    · have hev : (fun τ ↦ uR (x, τ)) =ᶠ[𝓝 t] (fun τ ↦ u (x, τ)) := by
        filter_upwards [Icc_mem_nhds ht_int.1 ht_int.2,
          (hs_c1 t ht).continuousAt.eventually (Iio_mem_nhds hx.1)] with τ hτ hlt
        exact (hu_R (x, τ) ⟨⟨hst.1.le.trans hx.1.le, hx.2.le⟩, hτ⟩ hlt).symm
      simp only [partialT_apply]; rw [hev.deriv_eq]
    · simp [hδ_end t ht ht_int x]
  have hpxL_eq : ∀ t ∈ Set.Icc t0 t1, ∀ x ∈ Set.Ioo xl (s t), partialX FL x t = partialX F x t := by
    intro t ht x hx; have hst := hs_in t ht
    have hev : (fun y ↦ FL (y, t)) =ᶠ[𝓝 x] (fun y ↦ F (y, t)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (hF_L (y, t) ⟨⟨hy.1.le, hy.2.le.trans hst.2.le⟩, ht⟩ hy.2).symm
    simp only [partialX_apply]; rw [hev.deriv_eq]
  have hpxR_eq : ∀ t ∈ Set.Icc t0 t1, ∀ x ∈ Set.Ioo (s t) xr, partialX FR x t = partialX F x t := by
    intro t ht x hx; have hst := hs_in t ht
    have hev : (fun y ↦ FR (y, t)) =ᶠ[𝓝 x] (fun y ↦ F (y, t)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (hF_R (y, t) ⟨⟨hst.1.le.trans hy.1.le, hy.2.le⟩, ht⟩ hy.1).symm
    simp only [partialX_apply]; rw [hev.deriv_eq]
  have ht_comb : ∀ t ∈ uIcc t0 t1,
      (∫ x in xl..xr, (u (x, t) * partialT δu x t + F (x, t) * partialX δu x t)) =
        dSum t -
          ((∫ x in xl..s t, (partialT u x t + partialX F x t) * δu (x, t)) +
            (∫ x in s t..xr, (partialT u x t + partialX F x t) * δu (x, t))) +
          δu (s t, t) *
            ((FL (s t, t) - FR (s t, t)) - (uL (s t, t) - uR (s t, t)) * deriv s t) := by
    intro t ht; rw [uIcc_of_le ht0t1.le] at ht; have hst := hs_in t ht
    have hslL : ∀ {G : ℝ × ℝ → ℝ}, ContinuousOn G UL →
        ContinuousOn (fun x ↦ G (x, t)) (Set.Icc xl (s t)) := fun hG ↦
      hG.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
        hUL_sub (x, t) ⟨⟨hx.1, hx.2.trans hst.2.le⟩, ht⟩ hx.2
    have hslR : ∀ {G : ℝ × ℝ → ℝ}, ContinuousOn G UR →
        ContinuousOn (fun x ↦ G (x, t)) (Set.Icc (s t) xr) := fun hG ↦
      hG.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
        hUR_sub (x, t) ⟨⟨hst.1.le.trans hx.1, hx.2⟩, ht⟩ hx.1
    have hslU : ∀ {G : ℝ × ℝ → ℝ} {S : Set ℝ}, ContinuousOn G Set.univ →
        ContinuousOn (fun x ↦ G (x, t)) S := fun hG ↦
      hG.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ mem_univ _
    have hFL_sl := hslL hFL_c; have hFR_sl := hslR hFR_c
    have huL_sl := hslL huL_c; have huR_sl := hslR huR_c
    have hFLpx_sl := hslL hFL_px_c; have hFRpx_sl := hslR hFR_px_c
    have huLpt_sl := hslL huL_pt_c; have huRpt_sl := hslR huR_pt_c
    have hδL : ContinuousOn (fun x ↦ δu (x, t)) (Set.Icc xl (s t)) := hslU hδ_c
    have hδR : ContinuousOn (fun x ↦ δu (x, t)) (Set.Icc (s t) xr) := hslU hδ_c
    have hδpxL : ContinuousOn (fun x ↦ partialX δu x t) (Set.Icc xl (s t)) := hslU hδ_px_c
    have hδpxR : ContinuousOn (fun x ↦ partialX δu x t) (Set.Icc (s t) xr) := hslU hδ_px_c
    have hδptL : ContinuousOn (fun x ↦ partialT δu x t) (Set.Icc xl (s t)) := hslU hδ_pt_c
    have hδptR : ContinuousOn (fun x ↦ partialT δu x t) (Set.Icc (s t) xr) := hslU hδ_pt_c
    have hibpL := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := xl) (b := s t) (u := fun x ↦ FL (x, t)) (v := fun x ↦ δu (x, t))
      (u' := fun x ↦ partialX FL x t) (v' := fun x ↦ partialX δu x t)
      (by rwa [uIcc_of_le hst.1.le]) (by rwa [uIcc_of_le hst.1.le])
      (fun x hx ↦ by
        rw [min_eq_left hst.1.le, max_eq_right hst.1.le] at hx
        exact hFL_dx (x, t) (hUL_sub (x, t) ⟨⟨hx.1.le, hx.2.le.trans hst.2.le⟩, ht⟩ hx.2.le))
      (fun x _ ↦ hδ_dx (x, t) (mem_univ _))
      (hFLpx_sl.intervalIntegrable_of_Icc hst.1.le) (hδpxL.intervalIntegrable_of_Icc hst.1.le)
    have hibpR := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := s t) (b := xr) (u := fun x ↦ FR (x, t)) (v := fun x ↦ δu (x, t))
      (u' := fun x ↦ partialX FR x t) (v' := fun x ↦ partialX δu x t)
      (by rwa [uIcc_of_le hst.2.le]) (by rwa [uIcc_of_le hst.2.le])
      (fun x hx ↦ by
        rw [min_eq_left hst.2.le, max_eq_right hst.2.le] at hx
        exact hFR_dx (x, t) (hUR_sub (x, t) ⟨⟨hst.1.le.trans hx.1.le, hx.2.le⟩, ht⟩ hx.1.le))
      (fun x _ ↦ hδ_dx (x, t) (mem_univ _))
      (hFRpx_sl.intervalIntegrable_of_Icc hst.2.le) (hδpxR.intervalIntegrable_of_Icc hst.2.le)
    rw [hδ_out (xl, t) (fun h ↦ lt_irrefl xl h.1.1), mul_zero, sub_zero] at hibpL
    rw [hδ_out (xr, t) (fun h ↦ lt_irrefl xr h.1.2), mul_zero, zero_sub] at hibpR
    have hpt_on : ∀ x ∈ Set.Ioo xl (s t), u (x, t) = uL (x, t) := fun x hx ↦
      hu_L (x, t) ⟨⟨hx.1.le, hx.2.le.trans hst.2.le⟩, ht⟩ hx.2
    have hpt_onR : ∀ x ∈ Set.Ioo (s t) xr, u (x, t) = uR (x, t) := fun x hx ↦
      hu_R (x, t) ⟨⟨hst.1.le.trans hx.1.le, hx.2.le⟩, ht⟩ hx.1
    have hF_on : ∀ x ∈ Set.Ioo xl (s t), F (x, t) = FL (x, t) := fun x hx ↦
      hF_L (x, t) ⟨⟨hx.1.le, hx.2.le.trans hst.2.le⟩, ht⟩ hx.2
    have hF_onR : ∀ x ∈ Set.Ioo (s t) xr, F (x, t) = FR (x, t) := fun x hx ↦
      hF_R (x, t) ⟨⟨hst.1.le.trans hx.1.le, hx.2.le⟩, ht⟩ hx.1
    have hi_utL : IntervalIntegrable (fun x ↦ u (x, t) * partialT δu x t) volume xl (s t) :=
      intervalIntegrable_congr_Ioo hst.1.le (huL_sl.mul hδptL)
        fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hpt_on x hx]
    have hi_utR : IntervalIntegrable (fun x ↦ u (x, t) * partialT δu x t) volume (s t) xr :=
      intervalIntegrable_congr_Ioo hst.2.le (huR_sl.mul hδptR)
        fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hpt_onR x hx]
    have hi_FxL : IntervalIntegrable (fun x ↦ F (x, t) * partialX δu x t) volume xl (s t) :=
      intervalIntegrable_congr_Ioo hst.1.le (hFL_sl.mul hδpxL)
        fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hF_on x hx]
    have hi_FxR : IntervalIntegrable (fun x ↦ F (x, t) * partialX δu x t) volume (s t) xr :=
      intervalIntegrable_congr_Ioo hst.2.le (hFR_sl.mul hδpxR)
        fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hF_onR x hx]
    have hi_ptL : IntervalIntegrable (fun x ↦ partialT u x t * δu (x, t)) volume xl (s t) :=
      intervalIntegrable_congr_Ioo hst.1.le (huLpt_sl.mul hδL) (hptL_eq t ht)
    have hi_ptR : IntervalIntegrable (fun x ↦ partialT u x t * δu (x, t)) volume (s t) xr :=
      intervalIntegrable_congr_Ioo hst.2.le (huRpt_sl.mul hδR) (hptR_eq t ht)
    have hi_pxL : IntervalIntegrable (fun x ↦ partialX F x t * δu (x, t)) volume xl (s t) :=
      intervalIntegrable_congr_Ioo hst.1.le (hFLpx_sl.mul hδL)
        fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hpxL_eq t ht x hx]
    have hi_pxR : IntervalIntegrable (fun x ↦ partialX F x t * δu (x, t)) volume (s t) xr :=
      intervalIntegrable_congr_Ioo hst.2.le (hFRpx_sl.mul hδR)
        fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hpxR_eq t ht x hx]
    dsimp only [dSum]
    rw [intervalIntegral.integral_add (hi_utL.trans hi_utR) (hi_FxL.trans hi_FxR),
      ← intervalIntegral.integral_add_adjacent_intervals hi_utL hi_utR,
      ← intervalIntegral.integral_add_adjacent_intervals hi_FxL hi_FxR,
      intervalIntegral_congr_Ioo (f := fun x ↦ u (x, t) * partialT δu x t)
        (g := fun x ↦ uL (x, t) * partialT δu x t) hst.1.le (fun x hx ↦ by rw [hpt_on x hx]),
      intervalIntegral_congr_Ioo (f := fun x ↦ u (x, t) * partialT δu x t)
        (g := fun x ↦ uR (x, t) * partialT δu x t) hst.2.le (fun x hx ↦ by rw [hpt_onR x hx]),
      intervalIntegral_congr_Ioo (f := fun x ↦ F (x, t) * partialX δu x t)
        (g := fun x ↦ FL (x, t) * partialX δu x t) hst.1.le (fun x hx ↦ by rw [hF_on x hx]),
      intervalIntegral_congr_Ioo (f := fun x ↦ F (x, t) * partialX δu x t)
        (g := fun x ↦ FR (x, t) * partialX δu x t) hst.2.le (fun x hx ↦ by rw [hF_onR x hx]),
      hibpL, hibpR,
      intervalIntegral.integral_add (f := fun x ↦ partialT uL x t * δu (x, t))
        (g := fun x ↦ uL (x, t) * partialT δu x t)
        ((huLpt_sl.mul hδL).intervalIntegrable_of_Icc hst.1.le)
        ((huL_sl.mul hδptL).intervalIntegrable_of_Icc hst.1.le),
      intervalIntegral.integral_add (f := fun x ↦ partialT uR x t * δu (x, t))
        (g := fun x ↦ uR (x, t) * partialT δu x t)
        ((huRpt_sl.mul hδR).intervalIntegrable_of_Icc hst.2.le)
        ((huR_sl.mul hδptR).intervalIntegrable_of_Icc hst.2.le),
      intervalIntegral_congr_Ioo (f := fun x ↦ partialT uL x t * δu (x, t))
        (g := fun x ↦ partialT u x t * δu (x, t)) hst.1.le (hptL_eq t ht),
      intervalIntegral_congr_Ioo (f := fun x ↦ partialT uR x t * δu (x, t))
        (g := fun x ↦ partialT u x t * δu (x, t)) hst.2.le (hptR_eq t ht),
      intervalIntegral_congr_Ioo (f := fun x ↦ partialX FL x t * δu (x, t))
        (g := fun x ↦ partialX F x t * δu (x, t)) hst.1.le (fun x hx ↦ by rw [hpxL_eq t ht x hx]),
      intervalIntegral_congr_Ioo (f := fun x ↦ partialX FR x t * δu (x, t))
        (g := fun x ↦ partialX F x t * δu (x, t)) hst.2.le (fun x hx ↦ by rw [hpxR_eq t ht x hx]),
      intervalIntegral_congr_Ioo
        (f := fun x ↦ (partialT u x t + partialX F x t) * δu (x, t))
        (g := fun x ↦ partialT u x t * δu (x, t) + partialX F x t * δu (x, t))
        hst.1.le (fun _ _ ↦ add_mul _ _ _),
      intervalIntegral_congr_Ioo
        (f := fun x ↦ (partialT u x t + partialX F x t) * δu (x, t))
        (g := fun x ↦ partialT u x t * δu (x, t) + partialX F x t * δu (x, t))
        hst.2.le (fun _ _ ↦ add_mul _ _ _),
      intervalIntegral.integral_add hi_ptL hi_pxL,
      intervalIntegral.integral_add hi_ptR hi_pxR]
    ring
  rw [hswap, intervalIntegral.integral_congr ht_comb]
  have hbulkL_cont := continuousOn_movingIntervalIntegral (t0 := t0) (t1 := t1) hUL hsegL
    ((huL_pt_c.add hFL_px_c).mul (hδ_c.mono (subset_univ _))) continuousOn_const hs_cont
  have hbulkR_cont := continuousOn_movingIntervalIntegral (t0 := t0) (t1 := t1) hUR hsegR
    ((huR_pt_c.add hFR_px_c).mul (hδ_c.mono (subset_univ _))) hs_cont continuousOn_const
  have hi_bulkL : IntervalIntegrable
      (fun t ↦ ∫ x in xl..s t, (partialT u x t + partialX F x t) * δu (x, t)) volume t0 t1 :=
    (hbulkL_cont.congr fun t ht ↦ (intervalIntegral_congr_Ioo (hs_in t ht).1.le fun x hx ↦ by
      change (partialT uL x t + partialX FL x t) * δu (x, t) = _
      rw [add_mul, hptL_eq t ht x hx, hpxL_eq t ht x hx, ← add_mul]).symm).intervalIntegrable_of_Icc
      ht0t1.le
  have hi_bulkR : IntervalIntegrable
      (fun t ↦ ∫ x in s t..xr, (partialT u x t + partialX F x t) * δu (x, t)) volume t0 t1 :=
    (hbulkR_cont.congr fun t ht ↦ (intervalIntegral_congr_Ioo (hs_in t ht).2.le fun x hx ↦ by
      change (partialT uR x t + partialX FR x t) * δu (x, t) = _
      rw [add_mul, hptR_eq t ht x hx, hpxR_eq t ht x hx, ← add_mul]).symm).intervalIntegrable_of_Icc
      ht0t1.le
  have hjump_cont : ContinuousOn
      (fun t ↦ δu (s t, t) *
        ((FL (s t, t) - FR (s t, t)) - (uL (s t, t) - uR (s t, t)) * deriv s t))
      (Set.Icc t0 t1) :=
    hδ_s.mul ((hFL_s.sub hFR_s).sub ((huL_s.sub huR_s).mul hs_deriv_c))
  rw [intervalIntegral.integral_add
      ((hdSum_cont.intervalIntegrable_of_Icc ht0t1.le).sub (hi_bulkL.add hi_bulkR))
      (hjump_cont.intervalIntegrable_of_Icc ht0t1.le),
    intervalIntegral.integral_sub (hdSum_cont.intervalIntegrable_of_Icc ht0t1.le)
      (hi_bulkL.add hi_bulkR),
    intervalIntegral.integral_add hi_bulkL hi_bulkR, hftc_t]
  ring

/-- **Two-way equivalence between the weak form and the piecewise PDE plus Rankine–Hugoniot
jump condition**: across a smooth interface $x = s(t)$ inside $(x_l, x_r) \times (t_0, t_1)$,
`burgersWeakFormOn xl xr t0 t1 u F` holds if and only if $\partial_t u + \partial_x F = 0$ holds
pointwise away from $x = s(t)$ and $(F_- - F_+) - (u_- - u_+)\,s'(t) = 0$ holds along $x = s(t)$.
-/
theorem burgersWeakFormOn_iff_piecewise_pde_and_rankineHugoniot {xl xr t0 t1 : ℝ} {s : ℝ → ℝ}
    {u F uL FL uR FR : ℝ × ℝ → ℝ} {UL UR : Set (ℝ × ℝ)}
    (hxlxr : xl < xr) (ht0t1 : t0 < t1)
    (hs_smooth : ContDiff ℝ ∞ s)
    (hs_in : ∀ t ∈ Set.Icc t0 t1, s t ∈ Set.Ioo xl xr)
    (hUL : IsOpen UL) (hUR : IsOpen UR)
    (hUL_sub : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, p.1 ≤ s p.2 → p ∈ UL)
    (hUR_sub : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, s p.2 ≤ p.1 → p ∈ UR)
    (huL_c1 : ∀ p ∈ UL, ContDiffAt ℝ 1 uL p)
    (hFL_c1 : ∀ p ∈ UL, ContDiffAt ℝ 1 FL p)
    (huR_c1 : ∀ p ∈ UR, ContDiffAt ℝ 1 uR p)
    (hFR_c1 : ∀ p ∈ UR, ContDiffAt ℝ 1 FR p)
    (hu_L : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, p.1 < s p.2 → u p = uL p)
    (hF_L : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, p.1 < s p.2 → F p = FL p)
    (hu_R : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, s p.2 < p.1 → u p = uR p)
    (hF_R : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, s p.2 < p.1 → F p = FR p) :
    burgersWeakFormOn xl xr t0 t1 u F ↔
      (∀ x ∈ Set.Ioo xl xr, ∀ t ∈ Set.Ioo t0 t1, x ≠ s t →
        partialT u x t + partialX F x t = 0) ∧
      (∀ t ∈ Set.Ioo t0 t1,
        (FL (s t, t) - FR (s t, t)) - (uL (s t, t) - uR (s t, t)) * deriv s t = 0) := by
  have hs_c1 : ∀ t ∈ Set.Icc t0 t1, HasDerivAt s (deriv s t) t := fun t _ ↦
    (hs_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
  have hs_deriv_c : ContinuousOn (deriv s) (Set.Icc t0 t1) :=
    (hs_smooth.continuous_deriv (by simp)).continuousOn
  have hbulk_zero : (∀ x ∈ Set.Ioo xl xr, ∀ t ∈ Set.Ioo t0 t1, x ≠ s t →
        partialT u x t + partialX F x t = 0) → ∀ δu' : ℝ × ℝ → ℝ,
      (∫ t in t0..t1, ∫ x in xl..s t, (partialT u x t + partialX F x t) * δu' (x, t)) = 0 ∧
      (∫ t in t0..t1, ∫ x in s t..xr, (partialT u x t + partialX F x t) * δu' (x, t)) = 0 := by
    intro hpde δu'; constructor <;>
    · rw [intervalIntegral.integral_of_le ht0t1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hst := hs_in t (Ioo_subset_Icc_self ht)
      first
      | (rw [intervalIntegral.integral_of_le hst.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
         exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
           rw [hpde x ⟨hx.1, hx.2.trans hst.2⟩ t ht hx.2.ne, zero_mul])
      | (rw [intervalIntegral.integral_of_le hst.2.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
         exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
           rw [hpde x ⟨hst.1.trans hx.1, hx.2⟩ t ht hx.1.ne', zero_mul])
  constructor
  · intro hw
    have hpde : ∀ x ∈ Set.Ioo xl xr, ∀ t ∈ Set.Ioo t0 t1, x ≠ s t →
        partialT u x t + partialX F x t = 0 := by
      intro x₀ hx₀ t₀' ht₀' hne
      have hbox_sub : ∀ {S : Set (ℝ × ℝ)}, IsOpen S → (x₀, t₀') ∈ S →
          ∃ r > 0, Set.Ioo (x₀ - r / 2) (x₀ + r / 2) ×ˢ
            Set.Ioo (t₀' - r / 2) (t₀' + r / 2) ⊆ S := by
        intro S hS hp₀
        obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hS.mem_nhds hp₀)
        refine ⟨r, hr, fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ hsub ?_⟩
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hopen : IsOpen ({p : ℝ × ℝ | p.1 < s p.2} ∩ (Set.Ioo xl xr ×ˢ Set.Ioo t0 t1)) :=
          (isOpen_lt continuous_fst (hs_smooth.continuous.comp continuous_snd)).inter
            (isOpen_Ioo.prod isOpen_Ioo)
        obtain ⟨r, hr_pos, hbox⟩ := hbox_sub hopen ⟨hlt, ⟨hx₀, ht₀'⟩⟩
        exact pde_of_burgersWeakFormOn_subrect hw (fun p hp ↦ (hbox hp).2)
          (fun p hp ↦ (huL_c1 p (hUL_sub p ⟨Ioo_subset_Icc_self (hbox hp).2.1,
            Ioo_subset_Icc_self (hbox hp).2.2⟩ (hbox hp).1.le)).congr_of_eventuallyEq
            (by filter_upwards [hopen.mem_nhds (hbox hp)] with q hq
                exact hu_L q ⟨Ioo_subset_Icc_self hq.2.1, Ioo_subset_Icc_self hq.2.2⟩ hq.1))
          (fun p hp ↦ (hFL_c1 p (hUL_sub p ⟨Ioo_subset_Icc_self (hbox hp).2.1,
            Ioo_subset_Icc_self (hbox hp).2.2⟩ (hbox hp).1.le)).congr_of_eventuallyEq
            (by filter_upwards [hopen.mem_nhds (hbox hp)] with q hq
                exact hF_L q ⟨Ioo_subset_Icc_self hq.2.1, Ioo_subset_Icc_self hq.2.2⟩ hq.1))
          x₀ ⟨by linarith, by linarith⟩ t₀' ⟨by linarith, by linarith⟩
      · have hopen : IsOpen ({p : ℝ × ℝ | s p.2 < p.1} ∩ (Set.Ioo xl xr ×ˢ Set.Ioo t0 t1)) :=
          (isOpen_lt (hs_smooth.continuous.comp continuous_snd) continuous_fst).inter
            (isOpen_Ioo.prod isOpen_Ioo)
        obtain ⟨r, hr_pos, hbox⟩ := hbox_sub hopen ⟨hgt, ⟨hx₀, ht₀'⟩⟩
        exact pde_of_burgersWeakFormOn_subrect hw (fun p hp ↦ (hbox hp).2)
          (fun p hp ↦ (huR_c1 p (hUR_sub p ⟨Ioo_subset_Icc_self (hbox hp).2.1,
            Ioo_subset_Icc_self (hbox hp).2.2⟩ (hbox hp).1.le)).congr_of_eventuallyEq
            (by filter_upwards [hopen.mem_nhds (hbox hp)] with q hq
                exact hu_R q ⟨Ioo_subset_Icc_self hq.2.1, Ioo_subset_Icc_self hq.2.2⟩ hq.1))
          (fun p hp ↦ (hFR_c1 p (hUR_sub p ⟨Ioo_subset_Icc_self (hbox hp).2.1,
            Ioo_subset_Icc_self (hbox hp).2.2⟩ (hbox hp).1.le)).congr_of_eventuallyEq
            (by filter_upwards [hopen.mem_nhds (hbox hp)] with q hq
                exact hF_R q ⟨Ioo_subset_Icc_self hq.2.1, Ioo_subset_Icc_self hq.2.2⟩ hq.1))
          x₀ ⟨by linarith, by linarith⟩ t₀' ⟨by linarith, by linarith⟩
    refine ⟨hpde, ?_⟩
    obtain ⟨hFL_c, _, _, _, _, _⟩ := c1_props_of_contDiffAt hFL_c1
    obtain ⟨hFR_c, _, _, _, _, _⟩ := c1_props_of_contDiffAt hFR_c1
    obtain ⟨huL_c, _, _, _, _, _⟩ := c1_props_of_contDiffAt huL_c1
    obtain ⟨huR_c, _, _, _, _, _⟩ := c1_props_of_contDiffAt huR_c1
    let jump : ℝ → ℝ := fun t ↦
      (FL (s t, t) - FR (s t, t)) - (uL (s t, t) - uR (s t, t)) * deriv s t
    have hjump_cont : ContinuousOn jump (Set.Ioo t0 t1) := by
      have hcurve : ContinuousOn (fun t ↦ (s t, t)) (Set.Ioo t0 t1) :=
        hs_smooth.continuous.continuousOn.prodMk continuousOn_id
      have hmL : MapsTo (fun t ↦ (s t, t)) (Set.Ioo t0 t1) UL := fun t ht ↦ hUL_sub (s t, t)
        ⟨⟨(hs_in t (Ioo_subset_Icc_self ht)).1.le, (hs_in t (Ioo_subset_Icc_self ht)).2.le⟩,
          Ioo_subset_Icc_self ht⟩ le_rfl
      have hmR : MapsTo (fun t ↦ (s t, t)) (Set.Ioo t0 t1) UR := fun t ht ↦ hUR_sub (s t, t)
        ⟨⟨(hs_in t (Ioo_subset_Icc_self ht)).1.le, (hs_in t (Ioo_subset_Icc_self ht)).2.le⟩,
          Ioo_subset_Icc_self ht⟩ le_rfl
      exact ((hFL_c.comp hcurve hmL).sub (hFR_c.comp hcurve hmR)).sub
        (((huL_c.comp hcurve hmL).sub (huR_c.comp hcurve hmR)).mul
          (hs_deriv_c.mono Ioo_subset_Icc_self))
    refine eq_zero_of_intervalIntegral_mul_test_eq_zero hjump_cont fun ψ hψ hsuppψ ↦ ?_
    have hK_comp : IsCompact (tsupport ψ) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hsuppψ.trans Ioo_subset_Icc_self)
    let margin : ℝ → ℝ := fun t ↦ min (s t - xl) (xr - s t)
    have hmargin_cont : Continuous margin :=
      (hs_smooth.continuous.sub continuous_const).min (continuous_const.sub hs_smooth.continuous)
    have hmargin_pos : ∀ t ∈ Set.Icc t0 t1, 0 < margin t := fun t ht ↦
      lt_min (sub_pos.mpr (hs_in t ht).1) (sub_pos.mpr (hs_in t ht).2)
    classical
    let η : ℝ := if hne : (tsupport ψ).Nonempty then
      margin (hK_comp.exists_isMinOn hne hmargin_cont.continuousOn).choose / 2 else 1
    have hη_pos : 0 < η := by
      dsimp only [η]; split_ifs with hne
      · exact half_pos (hmargin_pos _ (Ioo_subset_Icc_self
          (hsuppψ (hK_comp.exists_isMinOn hne hmargin_cont.continuousOn).choose_spec.1)))
      · exact zero_lt_one
    have hη_le : ∀ t ∈ tsupport ψ, 2 * η ≤ margin t := by
      intro t ht; dsimp only [η]; rw [dite_eq_left_of_eq_true (eq_true ⟨t, ht⟩)]
      have hspec : margin (hK_comp.exists_isMinOn ⟨t, ht⟩ hmargin_cont.continuousOn).choose ≤
          margin t :=
        (hK_comp.exists_isMinOn ⟨t, ht⟩ hmargin_cont.continuousOn).choose_spec.2 ht
      linarith
    let B : ContDiffBump (0 : ℝ) := ⟨η / 2, η, by linarith, by linarith⟩
    let δu : ℝ × ℝ → ℝ := fun p ↦ ψ p.2 * B (p.1 - s p.2)
    have hδu_cd : ContDiff ℝ ∞ δu :=
      (hψ.comp contDiff_snd).mul (B.contDiff.comp (contDiff_fst.sub (hs_smooth.comp contDiff_snd)))
    have hδu_supp : tsupport δu ⊆ Set.Ioo xl xr ×ˢ Set.Ioo t0 t1 := by
      let Sbox : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ tsupport ψ ∧ |p.1 - s p.2| ≤ η}
      have hSbox_closed : IsClosed Sbox :=
        ((isClosed_tsupport ψ).preimage continuous_snd).inter
          (isClosed_Iic.preimage
            (continuous_fst.sub (hs_smooth.continuous.comp continuous_snd)).abs)
      refine (closure_minimal (fun p hp ↦ ?_) hSbox_closed).trans ?_
      · have hne_mul : ψ p.2 * B (p.1 - s p.2) ≠ 0 := Function.mem_support.mp hp
        refine ⟨subset_tsupport ψ (Function.mem_support.mpr (left_ne_zero_of_mul hne_mul)), ?_⟩
        have hB_mem : p.1 - s p.2 ∈ tsupport (B : ℝ → ℝ) :=
          subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hne_mul))
        rwa [B.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hB_mem
      · rintro ⟨x, t⟩ ⟨ht_supp, hx_abs⟩
        have hm := hη_le t ht_supp
        have hm1 : 2 * η ≤ s t - xl := hm.trans (min_le_left _ _)
        have hm2 : 2 * η ≤ xr - s t := hm.trans (min_le_right _ _)
        have hxb := abs_le.mp hx_abs
        exact ⟨⟨by linarith, by linarith⟩, hsuppψ ht_supp⟩
    have hsplit := rectIntegral_weakForm_split_interface hxlxr ht0t1 hs_c1 hs_deriv_c hs_in
      hUL hUR hUL_sub hUR_sub huL_c1 hFL_c1 huR_c1 hFR_c1 hu_L hF_L hu_R hF_R hδu_cd hδu_supp
    rw [hw δu hδu_cd hδu_supp, (hbulk_zero hpde δu).1, (hbulk_zero hpde δu).2, neg_zero, sub_zero,
      zero_add] at hsplit
    have hjump_eq : (∫ t in t0..t1, δu (s t, t) *
        ((FL (s t, t) - FR (s t, t)) - (uL (s t, t) - uR (s t, t)) * deriv s t)) =
        ∫ t in t0..t1, jump t * ψ t :=
      intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [δu, jump]
        rw [sub_self, B.one_of_mem_closedBall (by simp [B]; linarith), mul_one]; ring
    rw [hjump_eq] at hsplit
    exact hsplit.symm
  · rintro ⟨hpde, hrh⟩ δu hδu_cd hδu_supp
    rw [rectIntegral_weakForm_split_interface hxlxr ht0t1 hs_c1 hs_deriv_c hs_in
      hUL hUR hUL_sub hUR_sub huL_c1 hFL_c1 huR_c1 hFR_c1 hu_L hF_L hu_R hF_R hδu_cd hδu_supp,
      (hbulk_zero hpde δu).1, (hbulk_zero hpde δu).2]
    have hzeroJ : (∫ t in t0..t1, δu (s t, t) *
        ((FL (s t, t) - FR (s t, t)) - (uL (s t, t) - uR (s t, t)) * deriv s t)) = 0 := by
      rw [intervalIntegral.integral_of_le ht0t1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by rw [hrh t ht, mul_zero]
    rw [hzeroJ]; ring

/-- Bridge corollary: in the inviscid Burgers case $F_\pm = \frac{1}{2} u_\pm^2$, the weak-form
jump condition $(F_- - F_+) - (u_- - u_+)\,s'(t) = 0$ is equivalent to
`MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux (deriv s t) (uL (s t, t))
(uR (s t, t))` and to `TauCeti.PDE.rankineHugoniotSpeed` when $u_- \neq u_+$. -/
theorem weakForm_inviscid_jump_bridges {s : ℝ → ℝ} {uL uR : ℝ × ℝ → ℝ} {t : ℝ} :
    (((uL (s t, t)) ^ 2 / 2 - (uR (s t, t)) ^ 2 / 2) -
        (uL (s t, t) - uR (s t, t)) * deriv s t = 0 ↔
      MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux (deriv s t)
        (uL (s t, t)) (uR (s t, t))) ∧
    (uL (s t, t) ≠ uR (s t, t) →
      (MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux (deriv s t)
          (uL (s t, t)) (uR (s t, t)) ↔
        deriv s t = TauCeti.PDE.rankineHugoniotSpeed TauCeti.PDE.burgersFlux
          (uL (s t, t)) (uR (s t, t)))) := by
  have hb := rankineHugoniot_inviscid_bridges
    (s' := deriv s t) (uMinus := uL (s t, t)) (uPlus := uR (s t, t))
  refine ⟨?_, hb.2.1⟩
  rw [← hb.1]
  constructor <;> intro h <;> linarith

end WeakFormImplications

end Papers.arxiv_2401_08814
