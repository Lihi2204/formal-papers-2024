module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Malaguti, Elisa Sovrano, "Wavefronts
   for a degenerate reaction-diffusion system with application to bacterial growth models",
   arXiv:2407.10218 (v1), https://arxiv.org/abs/2407.10218, DOI:
   https://doi.org/10.1016/j.jde.2025.113593. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2407_10218.DesingCenterGraph

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Desingularized System Invariance and Trajectory Uniqueness

Proves under standard Lean axioms that every solution `(p, q, r)` of the desingularized
three-dimensional ODE system on `(-∞, u₀]` converging to `(0, 0, 0)` as `u → -∞` inside the
physical sector `q > 0`, `-p - q > 0`, `p + r + 1 > 0` eventually lies on the local center
invariant graph `r = centerGraph D c (p, q)`, and deduces trajectory uniqueness up to eventual
time-shift.

## Main declarations

* `Papers.«arxiv-2407.10218».IsDesingSol`: predicate for a `C¹` solution `(p, q, r)` on `(-∞, u₀]`
  converging to `(0, 0, 0)` as `u → -∞` inside the physical sector.
* `Papers.«arxiv-2407.10218».eq_centerGraph_of_isDesingSol`: every solution converging to
  `(0, 0, 0)` as `u → -∞` lies on `r = centerGraph D c (p, q)` for `u` sufficiently negative.
* `Papers.«arxiv-2407.10218».isDesingSol_unique_up_to_shift`: any two solutions on `(-∞, u₀]` agree
  up to an eventual time-shift.

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`, Section 3.2):
  `eq-manifold`, `equilibrium`, `syst-pq-xx`, and the dynamical-system core of `prop-uniq`.
-/

public section

namespace Papers.arxiv_2407_10218

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal

section DesingUniqueness

/-- Solution predicate on `Iic u₀` for the desingularized three-dimensional ODE system converging
to `(0, 0, 0)` as `u → -∞` in the physical sector `q > 0`, `-p - q > 0`, `p + r + 1 > 0`. -/
def IsDesingSol (D c u₀ : ℝ) (p q r : ℝ → ℝ) : Prop :=
  (∀ u ≤ u₀, HasDerivAt p (-D / c * q u ^ 2 * (p u + r u + 1) ^ 2) u) ∧
    (∀ u ≤ u₀, HasDerivAt q (c * D * (-p u - q u) * (p u + r u + 1) * q u) u) ∧
    (∀ u ≤ u₀, HasDerivAt r (-c * r u + D / c * q u ^ 2 * (p u + r u + 1) ^ 2) u) ∧
    Tendsto p atBot (𝓝 0) ∧
    Tendsto q atBot (𝓝 0) ∧
    Tendsto r atBot (𝓝 0) ∧
    (∀ u ≤ u₀, p u < 0 ∧ 0 < q u ∧ q u < 1 ∧ 0 < -p u - q u ∧ 0 < p u + r u + 1)

theorem isDesingSol_def (D c u₀ : ℝ) (p q r : ℝ → ℝ) :
    IsDesingSol D c u₀ p q r =
      ((∀ u ≤ u₀, HasDerivAt p (-D / c * q u ^ 2 * (p u + r u + 1) ^ 2) u) ∧
        (∀ u ≤ u₀, HasDerivAt q (c * D * (-p u - q u) * (p u + r u + 1) * q u) u) ∧
        (∀ u ≤ u₀, HasDerivAt r (-c * r u + D / c * q u ^ 2 * (p u + r u + 1) ^ 2) u) ∧
        Tendsto p atBot (𝓝 0) ∧
        Tendsto q atBot (𝓝 0) ∧
        Tendsto r atBot (𝓝 0) ∧
        (∀ u ≤ u₀, p u < 0 ∧ 0 < q u ∧ q u < 1 ∧ 0 < -p u - q u ∧ 0 < p u + r u + 1)) := by
  rfl

@[simp, grind =]
theorem isDesingSol_iff {D c u₀ : ℝ} {p q r : ℝ → ℝ} :
    IsDesingSol D c u₀ p q r ↔
      (∀ u ≤ u₀, HasDerivAt p (-D / c * q u ^ 2 * (p u + r u + 1) ^ 2) u) ∧
        (∀ u ≤ u₀, HasDerivAt q (c * D * (-p u - q u) * (p u + r u + 1) * q u) u) ∧
        (∀ u ≤ u₀, HasDerivAt r (-c * r u + D / c * q u ^ 2 * (p u + r u + 1) ^ 2) u) ∧
        Tendsto p atBot (𝓝 0) ∧
        Tendsto q atBot (𝓝 0) ∧
        Tendsto r atBot (𝓝 0) ∧
        (∀ u ≤ u₀, p u < 0 ∧ 0 < q u ∧ q u < 1 ∧ 0 < -p u - q u ∧ 0 < p u + r u + 1) := by
  rfl

private lemma IsDesingSol.shift {D c u₀ : ℝ} {p q r : ℝ → ℝ}
    (h : IsDesingSol D c u₀ p q r) (u₁ : ℝ) :
    IsDesingSol D c (u₀ - u₁)
      (fun u ↦ p (u + u₁)) (fun u ↦ q (u + u₁)) (fun u ↦ r (u + u₁)) := by
  have hbot : Tendsto (fun u : ℝ ↦ u + u₁) atBot atBot :=
    Filter.tendsto_atBot_add_const_right atBot u₁ tendsto_id
  refine ⟨?_, ?_, ?_, h.2.2.2.1.comp hbot, h.2.2.2.2.1.comp hbot, h.2.2.2.2.2.1.comp hbot, ?_⟩
  · intro u hu
    simpa [Function.comp_def] using
      (h.1 (u + u₁) (by linarith)).comp u ((hasDerivAt_id u).add_const u₁)
  · intro u hu
    simpa [Function.comp_def] using
      (h.2.1 (u + u₁) (by linarith)).comp u ((hasDerivAt_id u).add_const u₁)
  · intro u hu
    simpa [Function.comp_def] using
      (h.2.2.1 (u + u₁) (by linarith)).comp u ((hasDerivAt_id u).add_const u₁)
  · intro u hu
    exact h.2.2.2.2.2.2 (u + u₁) (by linarith)

private lemma continuous_on_Iic_of_deriv {f f' : ℝ → ℝ} {u₀ : ℝ}
    (h : ∀ u ≤ u₀, HasDerivAt f (f' u) u) : ContinuousOn f (Iic u₀) :=
  fun u hu ↦ (h u (mem_Iic.mp hu)).continuousAt.continuousWithinAt

private lemma hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {a : E} {b : F} {x : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) :
    HasDerivAt (fun t ↦ (f t, g t)) (a, b) x := by
  rw [hasDerivAt_iff_tendsto_slope] at hf hg ⊢
  have hslope : slope (fun t ↦ (f t, g t)) x = fun t ↦ (slope f x t, slope g x t) := by
    funext t
    simp only [slope, vsub_eq_sub]
    rfl
  rw [hslope]
  exact hf.prodMk_nhds hg

/-- Every solution of the desingularized system converging to `(0, 0, 0)` at `-∞` lies on
`r = centerGraph D c (p, q)` for sufficiently negative `u`. -/
theorem eq_centerGraph_of_isDesingSol {D c u₀ : ℝ} (hD : 0 < D) (hc : 0 < c)
    {p q r : ℝ → ℝ} (h : IsDesingSol D c u₀ p q r) :
    ∃ u₁ ≤ u₀, ∀ u ≤ u₁, r u = centerGraph D c (p u, q u) := by
  set δ := desingCutoffRadius D c
  have hδ : 0 < δ := desingCutoffRadius_pos hD hc
  have hlim : Tendsto (fun u ↦ ((p u, q u), r u)) atBot (𝓝 0) := by
    rw [show (0 : (ℝ × ℝ) × ℝ) = ((0, 0), 0) from rfl, nhds_prod_eq, nhds_prod_eq]
    exact (h.2.2.2.1.prodMk h.2.2.2.2.1).prodMk h.2.2.2.2.2.1
  have hev : ∀ᶠ u in atBot, ‖((p u, q u), r u)‖ ≤ δ := by
    filter_upwards [hlim (closedBall_mem_nhds (0 : (ℝ × ℝ) × ℝ) hδ)] with u hu
    simpa [mem_closedBall_zero_iff] using hu
  obtain ⟨u₁, hu₁_le⟩ := eventually_atBot.mp hev
  refine ⟨min u₀ u₁, min_le_left _ _, fun u₂ hu₂ ↦ ?_⟩
  have hsh := h.shift u₂
  let pₛ := fun u ↦ p (u + u₂)
  let qₛ := fun u ↦ q (u + u₂)
  let rₛ := fun u ↦ r (u + u₂)
  have hu2_nonpos : ∀ u : ℝ, u ≤ 0 → u + u₂ ≤ min u₀ u₁ := fun u hu ↦ by linarith
  have hbd : ∀ u ≤ (0 : ℝ), ‖((pₛ u, qₛ u), rₛ u)‖ ≤ δ := fun u hu ↦
    hu₁_le (u + u₂) ((hu2_nonpos u hu).trans (min_le_right _ _))
  have hpq_deriv : ∀ u ≤ (0 : ℝ), HasDerivAt (fun t ↦ (pₛ t, qₛ t))
      (desingCutoff D c ((pₛ u, qₛ u), rₛ u)).1 u := fun u hu ↦ by
    have hle : u ≤ u₀ - u₂ := by linarith [hu2_nonpos u hu, min_le_left u₀ u₁]
    have hmem : ((pₛ u, qₛ u), rₛ u) ∈ closedBall (0 : (ℝ × ℝ) × ℝ) δ :=
      mem_closedBall_zero_iff.mpr (hbd u hu)
    have hcut := desingCutoff_eq_of_mem hmem
    rw [hcut, desingNonlinear_def]
    exact hasDerivAt_prodMk (hsh.1 u hle) (hsh.2.1 u hle)
  have hr_deriv : ∀ u ≤ (0 : ℝ),
      HasDerivAt rₛ (-c * rₛ u + (desingCutoff D c ((pₛ u, qₛ u), rₛ u)).2) u := fun u hu ↦ by
    have hle : u ≤ u₀ - u₂ := by linarith [hu2_nonpos u hu, min_le_left u₀ u₁]
    have hmem : ((pₛ u, qₛ u), rₛ u) ∈ closedBall (0 : (ℝ × ℝ) × ℝ) δ :=
      mem_closedBall_zero_iff.mpr (hbd u hu)
    have hcut := desingCutoff_eq_of_mem hmem
    rw [hcut, desingNonlinear_def]
    exact (hsh.2.2.1 u hle).congr_deriv (by ring)
  have hcont_pq_Iic : ContinuousOn (fun u ↦ (pₛ u, qₛ u)) (Iic 0) :=
    fun u hu ↦ (hpq_deriv u (mem_Iic.mp hu)).continuousAt.continuousWithinAt
  have hcont_pq : Continuous (fun u : Iic (0 : ℝ) ↦ (pₛ (u : ℝ), qₛ (u : ℝ))) :=
    (continuousOn_iff_continuous_domRestrict (f := fun u ↦ (pₛ u, qₛ u))).mp hcont_pq_Iic
  have hcont_r : Continuous (fun u : Iic (0 : ℝ) ↦ rₛ (u : ℝ)) :=
    (continuousOn_iff_continuous_domRestrict (f := rₛ)).mp
      (continuous_on_Iic_of_deriv hr_deriv)
  let y : DesingWeightedCurve :=
    { toFun := fun u ↦ Real.exp ((c / 2) * (u : ℝ)) • ((pₛ (u : ℝ), qₛ (u : ℝ)), rₛ (u : ℝ))
      continuous_toFun :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
          (hcont_pq.prodMk hcont_r)
      map_bounded' := ⟨2 * δ, fun u v ↦ by
        have hnorm : ∀ w : Iic (0 : ℝ),
            ‖Real.exp ((c / 2) * (w : ℝ)) • ((pₛ (w : ℝ), qₛ (w : ℝ)), rₛ (w : ℝ))‖ ≤ δ := by
          intro w
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hexp : Real.exp ((c / 2) * (w : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (half_pos hc).le w.2)
          exact (mul_le_mul hexp (hbd w w.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (dist_le_norm_add_norm _ _).trans (by linarith [hnorm u, hnorm v])⟩ }
  have hunwrap : ∀ s ≤ (0 : ℝ), desingUnwrapCurve c y s = ((pₛ s, qₛ s), rₛ s) := by
    intro s hs
    rw [desingUnwrapCurve_eq_of_nonpos c y hs]
    change Real.exp (-(c / 2) * s) • (Real.exp ((c / 2) * s) • ((pₛ s, qₛ s), rₛ s)) = _
    rw [smul_smul, ← Real.exp_add]
    have h0 : -(c / 2) * s + (c / 2) * s = 0 := by ring
    rw [h0, Real.exp_zero, one_smul]
  have hy_eq : ∀ u : Iic (0 : ℝ), y u = Real.exp ((c / 2) * (u : ℝ)) •
      (((p u₂, q u₂) + ∫ s in (0 : ℝ)..(u : ℝ),
          (desingCutoff D c (desingUnwrapCurve c y s)).1),
       ∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
         (desingCutoff D c (desingUnwrapCurve c y s)).2) := by
    intro u
    have hcont_pq_raw : ContinuousOn (fun s ↦ (pₛ s, qₛ s)) (Icc (u : ℝ) 0) :=
      hcont_pq_Iic.mono fun s hs ↦ mem_Iic.mpr hs.2
    have hcont_f1 : ContinuousOn (fun s ↦ (desingCutoff D c (desingUnwrapCurve c y s)).1)
        (Icc (u : ℝ) 0) :=
      (continuous_fst.comp ((continuous_desingCutoff hD hc).comp
        (continuous_desingUnwrapCurve c y))).continuousOn
    have hftc1 : ∫ s in (0 : ℝ)..(u : ℝ), (desingCutoff D c (desingUnwrapCurve c y s)).1 =
        (pₛ (u : ℝ), qₛ (u : ℝ)) - (p u₂, q u₂) := by
      rw [intervalIntegral.integral_symm, neg_eq_iff_eq_neg, neg_sub]
      have hint : IntervalIntegrable (fun s ↦ (desingCutoff D c (desingUnwrapCurve c y s)).1)
          volume (u : ℝ) 0 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le u.2]
        exact hcont_f1.integrableOn_Icc
      have hderiv_eq : ∀ s ∈ Ioo (u : ℝ) 0, HasDerivAt (fun t ↦ (pₛ t, qₛ t))
          (desingCutoff D c (desingUnwrapCurve c y s)).1 s := fun s hs ↦ by
        rw [hunwrap s hs.2.le]
        exact hpq_deriv s hs.2.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.2 hcont_pq_raw
        hderiv_eq hint
      simpa [pₛ, qₛ] using hftc
    have hstab_eq : ∫ s in Iic (u : ℝ), Real.exp (c * (s - (u : ℝ))) *
        (desingCutoff D c (desingUnwrapCurve c y s)).2 = rₛ (u : ℝ) := by
      let G : ℝ → ℝ := fun s ↦ Real.exp (c * (s - (u : ℝ))) * rₛ s
      have hG_deriv : ∀ s ≤ (u : ℝ), HasDerivAt G
          (Real.exp (c * (s - (u : ℝ))) * (desingCutoff D c (desingUnwrapCurve c y s)).2) s := by
        intro s hs
        have hs0 : s ≤ 0 := hs.trans u.2
        rw [hunwrap s hs0]
        have he : HasDerivAt (fun t ↦ Real.exp (c * (t - (u : ℝ))))
            (c * Real.exp (c * (s - (u : ℝ)))) s := by
          have hlin : HasDerivAt (fun t : ℝ ↦ c * (t - (u : ℝ))) c s := by
            simpa using ((hasDerivAt_id s).sub_const (u : ℝ)).const_mul c
          exact hlin.exp.congr_deriv (by ring)
        refine (he.mul (hr_deriv s hs0)).congr_deriv ?_
        ring
      have hG_tend : Tendsto G atBot (𝓝 0) := by
        have hexp_lim : Tendsto (fun s : ℝ ↦ Real.exp (c * (s - (u : ℝ)))) atBot (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          have hsub : Tendsto (fun s : ℝ ↦ s - (u : ℝ)) atBot atBot :=
            Filter.tendsto_atBot_add_const_right atBot (-(u : ℝ)) tendsto_id
          exact Tendsto.const_mul_atBot hc hsub
        simpa [G] using hexp_lim.mul hsh.2.2.2.2.2.1
      have hi := integrableOn_desingStable D c hD hc y (u : ℝ) u.2
      have hftc_bot := integral_Iic_of_hasDerivAt_of_tendsto'
        (fun s hs ↦ hG_deriv s (mem_Iic.mp hs)) hi hG_tend
      simpa [G] using hftc_bot
    rw [hftc1, hstab_eq, add_sub_cancel]
    rfl
  have hval := centerGraph_eq_of_lpFixedPt hD hc (p u₂, q u₂) y hy_eq
  rw [← hval]
  simp [y, rₛ]

private lemma desingSol_eqOn_of_eq_right {D c u₀ : ℝ} (_ : 0 < D) (_ : 0 < c)
    {p₁ q₁ r₁ p₂ q₂ r₂ : ℝ → ℝ}
    (h₁ : IsDesingSol D c u₀ p₁ q₁ r₁) (h₂ : IsDesingSol D c u₀ p₂ q₂ r₂)
    {a b : ℝ} (_ : a ≤ b) (hb : b ≤ u₀)
    (heq : p₁ b = p₂ b ∧ q₁ b = q₂ b ∧ r₁ b = r₂ b) :
    ∀ u ∈ Icc a b, p₁ u = p₂ u ∧ q₁ u = q₂ u ∧ r₁ u = r₂ u := by
  let X₁ : ℝ → (ℝ × ℝ) × ℝ := fun u ↦ ((p₁ u, q₁ u), r₁ u)
  let X₂ : ℝ → (ℝ × ℝ) × ℝ := fun u ↦ ((p₂ u, q₂ u), r₂ u)
  let F : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) × ℝ := fun x ↦
    ((desingNonlinear D c x).1, -c * x.2 + (desingNonlinear D c x).2)
  let v : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun _ x ↦ F x
  have hX₁_cont : ContinuousOn X₁ (Icc a b) :=
    ((continuous_on_Iic_of_deriv h₁.1).prodMk (continuous_on_Iic_of_deriv h₁.2.1)).prodMk
      (continuous_on_Iic_of_deriv h₁.2.2.1) |>.mono (fun u hu ↦ mem_Iic.mpr (hu.2.trans hb))
  have hX₂_cont : ContinuousOn X₂ (Icc a b) :=
    ((continuous_on_Iic_of_deriv h₂.1).prodMk (continuous_on_Iic_of_deriv h₂.2.1)).prodMk
      (continuous_on_Iic_of_deriv h₂.2.2.1) |>.mono (fun u hu ↦ mem_Iic.mpr (hu.2.trans hb))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hX₁_cont.norm
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image hX₂_cont.norm
  set R : ℝ := max 1 (max M₁ M₂)
  have hv_lip : ∃ K : ℝ≥0, ∀ t ∈ Ioc a b, LipschitzOnWith K (v t) (closedBall 0 R) := by
    have hF_C1 : ContDiff ℝ 1 F := by
      have hd := contDiff_desingNonlinear D c
      have h1 : ContDiff ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦ (desingNonlinear D c x).1) :=
        contDiff_fst.comp hd
      have h2 : ContDiff ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦ -c * x.2 + (desingNonlinear D c x).2) :=
        (contDiff_const.mul (contDiff_snd)).add (contDiff_snd.comp hd)
      exact h1.prodMk h2
    obtain ⟨K, hK⟩ := hF_C1.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
      (isCompact_closedBall 0 R)
    exact ⟨K, fun _ _ ↦ hK⟩
  obtain ⟨K, hK⟩ := hv_lip
  have hX₁_mem : ∀ u ∈ Ioc a b, X₁ u ∈ closedBall (0 : (ℝ × ℝ) × ℝ) R := fun u hu ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hM₁ ⟨u, Ioc_subset_Icc_self hu, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hX₂_mem : ∀ u ∈ Ioc a b, X₂ u ∈ closedBall (0 : (ℝ × ℝ) × ℝ) R := fun u hu ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hM₂ ⟨u, Ioc_subset_Icc_self hu, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hX₁_deriv : ∀ u ∈ Ioc a b, HasDerivWithinAt X₁ (v u (X₁ u)) (Iic u) u := fun u hu ↦ by
    have hu₀ : u ≤ u₀ := hu.2.trans hb
    have h0 : HasDerivAt X₁ (v u (X₁ u)) u := by
      simpa only [v, F, X₁, desingNonlinear_def] using
        hasDerivAt_prodMk (hasDerivAt_prodMk (h₁.1 u hu₀) (h₁.2.1 u hu₀)) (h₁.2.2.1 u hu₀)
    exact h0.hasDerivWithinAt
  have hX₂_deriv : ∀ u ∈ Ioc a b, HasDerivWithinAt X₂ (v u (X₂ u)) (Iic u) u := fun u hu ↦ by
    have hu₀ : u ≤ u₀ := hu.2.trans hb
    have h0 : HasDerivAt X₂ (v u (X₂ u)) u := by
      simpa only [v, F, X₂, desingNonlinear_def] using
        hasDerivAt_prodMk (hasDerivAt_prodMk (h₂.1 u hu₀) (h₂.2.1 u hu₀)) (h₂.2.2.1 u hu₀)
    exact h0.hasDerivWithinAt
  have hb_eq : X₁ b = X₂ b := by
    ext <;> simp [X₁, X₂, heq.1, heq.2.1, heq.2.2]
  have hEqOn := ODE_solution_unique_of_mem_Icc_left hK hX₁_cont hX₁_deriv hX₁_mem
    hX₂_cont hX₂_deriv hX₂_mem hb_eq
  intro u hu
  have hxy := hEqOn hu
  refine ⟨congr_arg (fun z ↦ z.1.1) hxy, congr_arg (fun z ↦ z.1.2) hxy, congr_arg Prod.snd hxy⟩

private lemma desingSol_q_strictMono {D c u₀ : ℝ} (hD : 0 < D) (hc : 0 < c)
    {p q r : ℝ → ℝ} (h : IsDesingSol D c u₀ p q r) :
    StrictMonoOn q (Iic u₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic u₀) (continuous_on_Iic_of_deriv h.2.1) ?_
  rw [interior_Iic]
  intro u hu
  have hsec := h.2.2.2.2.2.2 u (le_of_lt hu)
  rw [(h.2.1 u (le_of_lt hu)).deriv]
  exact mul_pos (mul_pos (mul_pos (mul_pos hc hD) hsec.2.2.2.1) hsec.2.2.2.2) hsec.2.1

private lemma desingSol_exists_inv {D c u₀ : ℝ} (hD : 0 < D) (hc : 0 < c)
    {p q r : ℝ → ℝ} (h : IsDesingSol D c u₀ p q r) (u₁ : ℝ) (hu₁ : u₁ ≤ u₀) :
    ∃ invq : ℝ → ℝ,
      (∀ s ∈ Ioc 0 (q u₁), invq s ≤ u₁ ∧ q (invq s) = s) ∧
      (∀ u ≤ u₁, invq (q u) = u) ∧
      Tendsto invq (𝓝[>] 0) atBot ∧
      ContinuousOn invq (Ioc 0 (q u₁)) := by
  classical
  have hsm : StrictMonoOn q (Iic u₁) :=
    (desingSol_q_strictMono hD hc h).mono (Iic_subset_Iic.mpr hu₁)
  have hcont : ContinuousOn q (Iic u₁) :=
    (continuous_on_Iic_of_deriv h.2.1).mono (Iic_subset_Iic.mpr hu₁)
  have hsurj : ∀ s ∈ Ioc 0 (q u₁), ∃ u ≤ u₁, q u = s := by
    intro s hs
    obtain ⟨u₂, hq₂⟩ := eventually_atBot.mp (h.2.2.2.2.1 (Iio_mem_nhds hs.1))
    set a := min u₂ u₁
    have ha1 : a ≤ u₁ := min_le_right _ _
    have hqa : q a < s := mem_Iio.mp (hq₂ a (min_le_left _ _))
    obtain ⟨u, hu_mem, hqu⟩ := intermediate_value_Icc ha1
      (hcont.mono fun x hx ↦ mem_Iic.mpr hx.2) ⟨hqa.le, hs.2⟩
    exact ⟨u, hu_mem.2, hqu⟩
  choose invq hinvq using hsurj
  let g : ℝ → ℝ := fun s ↦ if hs : s ∈ Ioc 0 (q u₁) then invq s hs else u₁
  have hg_mem : ∀ s ∈ Ioc 0 (q u₁), g s ≤ u₁ ∧ q (g s) = s := fun s hs ↦ by
    simp only [g, dite_eq_left hs]
    exact hinvq s hs
  have hg_left : ∀ u ≤ u₁, g (q u) = u := fun u hu ↦ by
    have hs : q u ∈ Ioc 0 (q u₁) := by
      have hsec := h.2.2.2.2.2.2 u (hu.trans hu₁)
      rcases eq_or_lt_of_le hu with rfl | hlt
      · exact ⟨hsec.2.1, le_rfl⟩
      · exact ⟨hsec.2.1, (hsm (mem_Iic.mpr hu) (mem_Iic.mpr le_rfl) hlt).le⟩
    have hprop := hg_mem (q u) hs
    exact hsm.injOn hprop.1 hu hprop.2
  have hg_mono : StrictMonoOn g (Ioc 0 (q u₁)) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    by_contra! hle
    have h1 := hg_mem s₁ hs₁
    have h2 := hg_mem s₂ hs₂
    have hq_le : q (g s₂) ≤ q (g s₁) := hsm.monotoneOn h2.1 h1.1 hle
    rw [h1.2, h2.2] at hq_le
    linarith
  have hg_tend_bot : Tendsto g (𝓝[>] 0) atBot := by
    rw [tendsto_atBot]
    intro M
    set u_low := min M (u₁ - 1)
    have hlt_u₁ : u_low < u₁ := (min_le_right _ _).trans_lt (by linarith)
    have hq_pos : 0 < q u_low := (h.2.2.2.2.2.2 u_low (hlt_u₁.le.trans hu₁)).2.1
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hq_pos] with s hs hs0
    have hs_mem : s ∈ Ioc 0 (q u₁) :=
      ⟨hs0, (mem_Iio.mp hs).le.trans (hsm (mem_Iic.mpr hlt_u₁.le) (mem_Iic.mpr le_rfl) hlt_u₁).le⟩
    have hq_eq : q (g s) = s := (hg_mem s hs_mem).2
    have hle_low : g s ≤ u_low := by
      by_contra! hgt
      have hql : q u_low < q (g s) := hsm hlt_u₁.le (hg_mem s hs_mem).1 hgt
      rw [hq_eq] at hql
      exact (mem_Iio.mp hs).not_ge hql.le
    exact hle_low.trans (min_le_left _ _)
  have hg_cont : ContinuousOn g (Ioc 0 (q u₁)) := by
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hu_le : g s ≤ u₁ := (hg_mem s hs).1
    have hq_s : q (g s) = s := (hg_mem s hs).2
    set a := g s - ε / 2
    have ha_def : a = g s - ε / 2 := rfl
    have ha_lt : a < g s := by linarith [ha_def]
    have ha_le : a ≤ u₁ := ha_lt.le.trans hu_le
    have hqa_lt : q a < s := hq_s ▸ hsm ha_le hu_le ha_lt
    have hqa_pos : 0 < q a := (h.2.2.2.2.2.2 a (ha_le.trans hu₁)).2.1
    by_cases htop : s = q u₁
    · refine ⟨s - q a, sub_pos.mpr hqa_lt, fun t ht hdist ↦ ?_⟩
      have hqt_gt : q a < t := by
        rw [Real.dist_eq] at hdist
        linarith [(abs_lt.mp hdist).1]
      have hgt : g s = u₁ := htop ▸ hg_left u₁ le_rfl
      have hga : g (q a) = a := hg_left a ha_le
      have hga_lt : a < g t := by
        rcases eq_or_lt_of_le (mem_Ioc.mp ht).2 with hteq | _
        · rw [hteq, hg_left u₁ le_rfl]
          linarith [ha_lt]
        · rw [← hga]
          exact hg_mono ⟨hqa_pos, (hqa_lt.trans_eq htop).le⟩ ht hqt_gt
      have hgu : g t ≤ u₁ := (hg_mem t ht).1
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ha_def]
    · have hs_lt : s < q u₁ := lt_of_le_of_ne hs.2 htop
      have hu_lt : g s < u₁ := lt_of_le_of_ne hu_le fun heq ↦ by
        have : s = q u₁ := hq_s ▸ heq ▸ rfl
        exact htop this
      set b := min u₁ (g s + ε / 2)
      have hb_gt : g s < b := lt_min hu_lt (by linarith)
      have hb_le : b ≤ u₁ := min_le_left _ _
      have hqb_gt : s < q b := hq_s ▸ hsm hu_le hb_le hb_gt
      have hqb_le : q b ≤ q u₁ := hsm.monotoneOn hb_le le_rfl hb_le
      refine ⟨min (s - q a) (q b - s), lt_min (sub_pos.mpr hqa_lt) (sub_pos.mpr hqb_gt),
        fun t ht hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hqt_gt : q a < t := by linarith [min_le_left (s - q a) (q b - s)]
      have hqt_lt : t < q b := by linarith [min_le_right (s - q a) (q b - s)]
      have hga : g (q a) = a := hg_left a ha_le
      have hgb : g (q b) = b := hg_left b hb_le
      have h1 : a < g t := by
        rw [← hga]
        exact hg_mono ⟨hqa_pos, (hqa_lt.trans hs_lt).le⟩ ht hqt_gt
      have h2 : g t < b := by
        rw [← hgb]
        exact hg_mono ht ⟨(mem_Ioc.mp ht).1.trans hqt_lt, hqb_le⟩ hqt_lt
      have hb_bd : b ≤ g s + ε / 2 := min_le_right _ _
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ha_def]
  exact ⟨g, hg_mem, hg_left, hg_tend_bot, hg_cont⟩

private lemma hasDerivAt_desing_inv {D c u₀ : ℝ} (hD : 0 < D) (hc : 0 < c)
    {p q r : ℝ → ℝ} (h : IsDesingSol D c u₀ p q r)
    {u₁ : ℝ} (hu₁ : u₁ ≤ u₀) {invq : ℝ → ℝ}
    (hinv_mem : ∀ s ∈ Ioc 0 (q u₁), invq s ≤ u₁ ∧ q (invq s) = s)
    (hinv_cont : ContinuousOn invq (Ioc 0 (q u₁)))
    {s : ℝ} (hs : s ∈ Ioo 0 (q u₁)) :
    HasDerivAt invq
      (1 / (c * D * (-p (invq s) - q (invq s)) * (p (invq s) + r (invq s) + 1) * q (invq s)))
      s ∧
    HasDerivAt (fun t ↦ p (invq t))
      (s * (p (invq s) + r (invq s) + 1) / (c ^ 2 * (p (invq s) + s))) s := by
  have hmem := hinv_mem s ⟨hs.1, hs.2.le⟩
  have hu_le : invq s ≤ u₀ := hmem.1.trans hu₁
  have hq_d := h.2.1 (invq s) hu_le
  have hsec := h.2.2.2.2.2.2 (invq s) hu_le
  have hderiv_pos : 0 < c * D * (-p (invq s) - q (invq s)) * (p (invq s) + r (invq s) + 1) *
      q (invq s) :=
    mul_pos (mul_pos (mul_pos (mul_pos hc hD) hsec.2.2.2.1) hsec.2.2.2.2) hsec.2.1
  have hinv_cont_at : ContinuousAt invq s :=
    hinv_cont.continuousAt (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Ioc_self)
  have hleft_inv : ∀ᶠ t in 𝓝 s, q (invq t) = t := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact (hinv_mem t ⟨ht.1, ht.2.le⟩).2
  have hd_inv : HasDerivAt invq
      (c * D * (-p (invq s) - q (invq s)) * (p (invq s) + r (invq s) + 1) * q (invq s))⁻¹ s :=
    HasDerivAt.of_local_left_inverse hinv_cont_at hq_d hderiv_pos.ne' hleft_inv
  have hd_inv' : HasDerivAt invq
      (1 / (c * D * (-p (invq s) - q (invq s)) * (p (invq s) + r (invq s) + 1) *
        q (invq s))) s := by
    simpa [one_div] using hd_inv
  refine ⟨hd_inv', ?_⟩
  have hp_d := h.1 (invq s) hu_le
  refine (hp_d.comp s hd_inv').congr_deriv ?_
  have hq_eq : q (invq s) = s := hmem.2
  have hc0 : c ≠ 0 := hc.ne'
  have hD0 : D ≠ 0 := hD.ne'
  have hs0 : s ≠ 0 := hs.1.ne'
  have hpq0 : p (invq s) + s ≠ 0 := by linarith [hsec.2.2.2.1, hq_eq]
  have hmp_s : -p (invq s) - s ≠ 0 := by linarith [hsec.2.2.2.1, hq_eq]
  have hpr0 : p (invq s) + r (invq s) + 1 ≠ 0 := hsec.2.2.2.2.ne'
  rw [hq_eq]
  field_simp
  ring

/-- Trajectory uniqueness up to shift: any two solutions of the desingularized system converging to
`(0, 0, 0)` as `u → -∞` in the physical sector agree up to an eventual translation on `(-∞, u₀]`
(after shifting to a common level `q(a₁) = q(a₂)`). -/
theorem isDesingSol_unique_up_to_shift {D c u₀ : ℝ} (hD : 0 < D) (hc : 0 < c)
    {p₁ q₁ r₁ p₂ q₂ r₂ : ℝ → ℝ}
    (h₁ : IsDesingSol D c u₀ p₁ q₁ r₁) (h₂ : IsDesingSol D c u₀ p₂ q₂ r₂) :
    ∃ a₁ ≤ u₀, ∃ a₂ ≤ u₀, ∀ Δ ≤ (0 : ℝ),
      p₁ (a₁ + Δ) = p₂ (a₂ + Δ) ∧ q₁ (a₁ + Δ) = q₂ (a₂ + Δ) ∧ r₁ (a₁ + Δ) = r₂ (a₂ + Δ) := by
  obtain ⟨u_c1, hu_c1, hcg1⟩ := eq_centerGraph_of_isDesingSol hD hc h₁
  obtain ⟨u_c2, hu_c2, hcg2⟩ := eq_centerGraph_of_isDesingSol hD hc h₂
  set q_top : ℝ := min (q₁ u_c1) (q₂ u_c2)
  have hq_top_pos : 0 < q_top :=
    lt_min (h₁.2.2.2.2.2.2 u_c1 hu_c1).2.1 (h₂.2.2.2.2.2.2 u_c2 hu_c2).2.1
  obtain ⟨g₁, hg₁_mem, _, hg₁_bot, hg₁_cont⟩ := desingSol_exists_inv hD hc h₁ u_c1 hu_c1
  obtain ⟨g₂, hg₂_mem, _, hg₂_bot, hg₂_cont⟩ := desingSol_exists_inv hD hc h₂ u_c2 hu_c2
  set a₁ := g₁ q_top
  set a₂ := g₂ q_top
  have ha₁_le_c : a₁ ≤ u_c1 := (hg₁_mem q_top ⟨hq_top_pos, min_le_left _ _⟩).1
  have ha₂_le_c : a₂ ≤ u_c2 := (hg₂_mem q_top ⟨hq_top_pos, min_le_right _ _⟩).1
  have hqa₁ : q₁ a₁ = q_top := (hg₁_mem q_top ⟨hq_top_pos, min_le_left _ _⟩).2
  have hqa₂ : q₂ a₂ = q_top := (hg₂_mem q_top ⟨hq_top_pos, min_le_right _ _⟩).2
  let P₁ : ℝ → ℝ := fun s ↦ p₁ (g₁ s)
  let P₂ : ℝ → ℝ := fun s ↦ p₂ (g₂ s)
  have hP_top_eq : P₁ q_top = P₂ q_top := by
    have h_aux :
        ∀ (p₁ q₁ r₁ p₂ q₂ r₂ : ℝ → ℝ) (h₁ : IsDesingSol D c u₀ p₁ q₁ r₁)
          (h₂ : IsDesingSol D c u₀ p₂ q₂ r₂) (u_c1 : ℝ) (hu_c1 : u_c1 ≤ u₀)
          (hcg1 : ∀ u ≤ u_c1, r₁ u = centerGraph D c (p₁ u, q₁ u))
          (u_c2 : ℝ) (hu_c2 : u_c2 ≤ u₀)
          (hcg2 : ∀ u ≤ u_c2, r₂ u = centerGraph D c (p₂ u, q₂ u))
          (g₁ g₂ : ℝ → ℝ)
          (hg₁_mem : ∀ s ∈ Ioc 0 (q₁ u_c1), g₁ s ≤ u_c1 ∧ q₁ (g₁ s) = s)
          (hg₁_bot : Tendsto g₁ (𝓝[>] 0) atBot)
          (hg₁_cont : ContinuousOn g₁ (Ioc 0 (q₁ u_c1)))
          (hg₂_mem : ∀ s ∈ Ioc 0 (q₂ u_c2), g₂ s ≤ u_c2 ∧ q₂ (g₂ s) = s)
          (hg₂_bot : Tendsto g₂ (𝓝[>] 0) atBot)
          (hg₂_cont : ContinuousOn g₂ (Ioc 0 (q₂ u_c2))),
          let q_t := min (q₁ u_c1) (q₂ u_c2)
          p₂ (g₂ q_t) < p₁ (g₁ q_t) → False := by
      intro p₁ q₁ r₁ p₂ q₂ r₂ h₁ h₂ u_c1 hu_c1 hcg1 u_c2 hu_c2 hcg2 g₁ g₂
        hg₁_mem hg₁_bot hg₁_cont hg₂_mem hg₂_bot hg₂_cont q_t hlt
      let P₁ : ℝ → ℝ := fun s ↦ p₁ (g₁ s)
      let P₂ : ℝ → ℝ := fun s ↦ p₂ (g₂ s)
      have hq_top_pos : 0 < q_t :=
        lt_min (h₁.2.2.2.2.2.2 u_c1 hu_c1).2.1 (h₂.2.2.2.2.2.2 u_c2 hu_c2).2.1
      have hP₁_lim : Tendsto P₁ (𝓝[>] 0) (𝓝 0) := h₁.2.2.2.1.comp hg₁_bot
      have hP₂_lim : Tendsto P₂ (𝓝[>] 0) (𝓝 0) := h₂.2.2.2.1.comp hg₂_bot
      have hP₁_cont : ContinuousOn P₁ (Ioc 0 q_t) :=
        (continuous_on_Iic_of_deriv h₁.1).comp
          (hg₁_cont.mono (Ioc_subset_Ioc_right (min_le_left _ _)))
          fun s hs ↦ mem_Iic.mpr ((hg₁_mem s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).1.trans hu_c1)
      have hP₂_cont : ContinuousOn P₂ (Ioc 0 q_t) :=
        (continuous_on_Iic_of_deriv h₂.1).comp
          (hg₂_cont.mono (Ioc_subset_Ioc_right (min_le_right _ _)))
          fun s hs ↦ mem_Iic.mpr ((hg₂_mem s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).1.trans hu_c2)
      have hP₁_deriv : ∀ s ∈ Ioo 0 q_t,
          HasDerivAt P₁ (s * (P₁ s + centerGraph D c (P₁ s, s) + 1) / (c ^ 2 * (P₁ s + s))) s := by
        intro s hs
        have hs_mem : s ∈ Ioo 0 (q₁ u_c1) := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
        have hd := (hasDerivAt_desing_inv hD hc h₁ hu_c1 hg₁_mem hg₁_cont hs_mem).2
        have hmem := hg₁_mem s ⟨hs.1, hs_mem.2.le⟩
        rwa [hcg1 (g₁ s) hmem.1, hmem.2] at hd
      have hP₂_deriv : ∀ s ∈ Ioo 0 q_t,
          HasDerivAt P₂ (s * (P₂ s + centerGraph D c (P₂ s, s) + 1) / (c ^ 2 * (P₂ s + s))) s := by
        intro s hs
        have hs_mem : s ∈ Ioo 0 (q₂ u_c2) := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
        have hd := (hasDerivAt_desing_inv hD hc h₂ hu_c2 hg₂_mem hg₂_cont hs_mem).2
        have hmem := hg₂_mem s ⟨hs.1, hs_mem.2.le⟩
        rwa [hcg2 (g₂ s) hmem.1, hmem.2] at hd
      have hsep : ∀ s ∈ Ioc 0 q_t, P₂ s < P₁ s := by
        intro s₀ hs₀
        by_contra! hle
        have hdiff_cont : ContinuousOn (fun s ↦ P₁ s - P₂ s) (Icc s₀ q_t) :=
          (hP₁_cont.sub hP₂_cont).mono fun _ hs ↦ ⟨hs₀.1.trans_le hs.1, hs.2⟩
        obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ : ∃ s₁ ∈ Ico s₀ q_t, P₁ s₁ = P₂ s₁ := by
          rcases eq_or_lt_of_le hle with heq | hlt0
          · refine ⟨s₀, ⟨le_rfl, lt_of_le_of_ne hs₀.2 fun hq ↦ ?_⟩, heq⟩
            rw [hq] at heq
            exact hlt.ne heq.symm
          · have hzero : (0 : ℝ) ∈ Icc (P₁ s₀ - P₂ s₀) (P₁ q_t - P₂ q_t) :=
              ⟨by linarith, by change 0 ≤ P₁ q_t - P₂ q_t; linarith⟩
            obtain ⟨s₁, hs₁_Icc, hs₁_val⟩ := intermediate_value_Icc hs₀.2 hdiff_cont hzero
            have hs₁_lt : s₁ < q_t := lt_of_le_of_ne hs₁_Icc.2 fun hq ↦ by
              rw [hq] at hs₁_val
              change P₁ q_t - P₂ q_t = 0 at hs₁_val
              linarith
            exact ⟨s₁, ⟨hs₁_Icc.1, hs₁_lt⟩, sub_eq_zero.mp hs₁_val⟩
        let F : ℝ → ℝ → ℝ := fun s p ↦
          s * (p + centerGraph D c (p, s) + 1) / (c ^ 2 * (p + s))
        have hden_pos : ∃ δ₀ > 0, ∀ s ∈ Icc s₁ q_t, δ₀ ≤ -(P₁ s + s) ∧ δ₀ ≤ -(P₂ s + s) := by
          let G₁ : ℝ → ℝ := fun s ↦ -(P₁ s + s)
          let G₂ : ℝ → ℝ := fun s ↦ -(P₂ s + s)
          have hG₁ : ContinuousOn G₁ (Icc s₁ q_t) :=
            ((hP₁_cont.mono fun s (hs : s ∈ Icc s₁ q_t) ↦
              ⟨hs₀.1.trans_le (hs₁_mem.1.trans hs.1), hs.2⟩).add continuousOn_id).neg
          have hG₂ : ContinuousOn G₂ (Icc s₁ q_t) :=
            ((hP₂_cont.mono fun s (hs : s ∈ Icc s₁ q_t) ↦
              ⟨hs₀.1.trans_le (hs₁_mem.1.trans hs.1), hs.2⟩).add continuousOn_id).neg
          have hne_Icc : (Icc s₁ q_t).Nonempty := ⟨s₁, left_mem_Icc.mpr hs₁_mem.2.le⟩
          obtain ⟨x₁, hx₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn hne_Icc hG₁
          obtain ⟨x₂, hx₂, hmin₂⟩ := isCompact_Icc.exists_isMinOn hne_Icc hG₂
          have hx₁_pos : 0 < G₁ x₁ := by
            have hx₁_Ioc : x₁ ∈ Ioc 0 (q₁ u_c1) :=
              ⟨hs₀.1.trans_le (hs₁_mem.1.trans hx₁.1), hx₁.2.trans (min_le_left _ _)⟩
            have hmem := hg₁_mem x₁ hx₁_Ioc
            have hsec := h₁.2.2.2.2.2.2 (g₁ x₁) (hmem.1.trans hu_c1)
            dsimp [G₁, P₁]
            linarith [hsec.2.2.2.1, hmem.2]
          have hx₂_pos : 0 < G₂ x₂ := by
            have hx₂_Ioc : x₂ ∈ Ioc 0 (q₂ u_c2) :=
              ⟨hs₀.1.trans_le (hs₁_mem.1.trans hx₂.1), hx₂.2.trans (min_le_right _ _)⟩
            have hmem := hg₂_mem x₂ hx₂_Ioc
            have hsec := h₂.2.2.2.2.2.2 (g₂ x₂) (hmem.1.trans hu_c2)
            dsimp [G₂, P₂]
            linarith [hsec.2.2.2.1, hmem.2]
          refine ⟨min (G₁ x₁) (G₂ x₂), lt_min hx₁_pos hx₂_pos, fun s hs ↦
            ⟨(min_le_left _ _).trans (hmin₁ hs), (min_le_right _ _).trans (hmin₂ hs)⟩⟩
        obtain ⟨δ₀, hδ₀, hden⟩ := hden_pos
        have hP₁_bd : ∃ M₁ : ℝ, ∀ s ∈ Icc s₁ q_t, |P₁ s| ≤ M₁ := by
          have hc1 := hP₁_cont.mono fun s (hs : s ∈ Icc s₁ q_t) ↦
            ⟨hs₀.1.trans_le (hs₁_mem.1.trans hs.1), hs.2⟩
          obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hc1.norm
          exact ⟨max M₁ 0, fun s hs ↦ (hM₁ ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩
        have hP₂_bd : ∃ M₂ : ℝ, ∀ s ∈ Icc s₁ q_t, |P₂ s| ≤ M₂ := by
          have hc2 := hP₂_cont.mono fun s (hs : s ∈ Icc s₁ q_t) ↦
            ⟨hs₀.1.trans_le (hs₁_mem.1.trans hs.1), hs.2⟩
          obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image hc2.norm
          exact ⟨max M₂ 0, fun s hs ↦ (hM₂ ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩
        obtain ⟨M₁, hM₁⟩ := hP₁_bd
        obtain ⟨M₂, hM₂⟩ := hP₂_bd
        set M : ℝ := max M₁ M₂
        let dom : ℝ → Set ℝ := fun s ↦ {p : ℝ | |p| ≤ M ∧ δ₀ ≤ -(p + s)}
        have hF_lip : ∃ K : ℝ≥0, ∀ s ∈ Ico s₁ q_t, LipschitzOnWith K (F s) (dom s) := by
          have hM0 : 0 ≤ M :=
            (abs_nonneg (P₁ s₁)).trans ((hM₁ s₁ ⟨le_rfl, hs₁_mem.2.le⟩).trans (le_max_left _ _))
          have hLip_cg := lipschitzWith_centerGraph D c
          refine ⟨⟨(q_t * (5 * M + 5 * q_t + 1)) / (c ^ 2 * δ₀ ^ 2), by positivity⟩,
            fun s hs ↦ LipschitzOnWith.of_dist_le_mul fun p₁' hp₁' p₂' hp₂' ↦ ?_⟩
          have hs_pos : 0 < s := hs₀.1.trans_le (hs₁_mem.1.trans hs.1)
          have hs_le : s ≤ q_t := hs.2.le
          have hd1 : p₁' + s ≠ 0 := by linarith [hp₁'.2]
          have hd2 : p₂' + s ≠ 0 := by linarith [hp₂'.2]
          have hc0 : c ≠ 0 := hc.ne'
          have hdiff_num : F s p₁' - F s p₂' = (s / c ^ 2) *
              (((p₁' - p₂') * (s - 1 - centerGraph D c (p₂', s)) +
                (p₂' + s) * (centerGraph D c (p₁', s) - centerGraph D c (p₂', s))) /
                ((p₁' + s) * (p₂' + s))) := by
            simp only [F]
            field_simp
            ring
          have hcg_diff : |centerGraph D c (p₁', s) - centerGraph D c (p₂', s)| ≤
              2 * |p₁' - p₂'| := by
            have hd := hLip_cg.dist_le_mul (p₁', s) (p₂', s)
            change |centerGraph D c (p₁', s) - centerGraph D c (p₂', s)| ≤
              (2 : ℝ) * max |p₁' - p₂'| |s - s| at hd
            simpa [sub_self, abs_zero, max_eq_left (abs_nonneg (p₁' - p₂'))] using hd
          have hcg_bd : |centerGraph D c (p₂', s)| ≤ 2 * (M + q_t) := by
            have hd := hLip_cg.dist_le_mul (p₂', s) (0, 0)
            change |centerGraph D c (p₂', s) - centerGraph D c (0, 0)| ≤
              (2 : ℝ) * max |p₂' - 0| |s - 0| at hd
            rw [centerGraph_zero, sub_zero, sub_zero, sub_zero, abs_of_pos hs_pos] at hd
            have hmax : max |p₂'| s ≤ M + q_t :=
              max_le (by linarith [hp₂'.1, hq_top_pos]) (by linarith [hM0])
            linarith
          have hp₂_sum : |p₂' + s| ≤ M + q_t := (abs_add_le _ _).trans (by
            rw [abs_of_pos hs_pos]; exact add_le_add hp₂'.1 hs_le)
          have hterm1 : |s - 1 - centerGraph D c (p₂', s)| ≤ 3 * (M + q_t) + 1 := by
            have hs_sub : |s - 1| ≤ |s| + 1 := by
              simpa only [abs_one] using abs_sub s 1
            calc |s - 1 - centerGraph D c (p₂', s)|
                ≤ |s - 1| + |centerGraph D c (p₂', s)| := abs_sub _ _
              _ ≤ (|s| + 1) + 2 * (M + q_t) := add_le_add hs_sub hcg_bd
              _ ≤ (q_t + 1) + 2 * (M + q_t) := by rw [abs_of_pos hs_pos]; linarith
              _ ≤ 3 * (M + q_t) + 1 := by linarith
          have hnum_le : |(p₁' - p₂') * (s - 1 - centerGraph D c (p₂', s)) +
              (p₂' + s) * (centerGraph D c (p₁', s) - centerGraph D c (p₂', s))| ≤
              (5 * M + 5 * q_t + 1) * |p₁' - p₂'| := by
            calc |(p₁' - p₂') * (s - 1 - centerGraph D c (p₂', s)) +
                    (p₂' + s) * (centerGraph D c (p₁', s) - centerGraph D c (p₂', s))|
                ≤ |(p₁' - p₂') * (s - 1 - centerGraph D c (p₂', s))| +
                    |(p₂' + s) * (centerGraph D c (p₁', s) - centerGraph D c (p₂', s))| :=
                      abs_add_le _ _
              _ = |p₁' - p₂'| * |s - 1 - centerGraph D c (p₂', s)| +
                    |p₂' + s| * |centerGraph D c (p₁', s) - centerGraph D c (p₂', s)| := by
                      rw [abs_mul, abs_mul]
              _ ≤ |p₁' - p₂'| * (3 * (M + q_t) + 1) + (M + q_t) * (2 * |p₁' - p₂'|) := by
                    gcongr
              _ = (5 * M + 5 * q_t + 1) * |p₁' - p₂'| := by ring
          have hden_ge : δ₀ ^ 2 ≤ |(p₁' + s) * (p₂' + s)| := by
            rw [abs_mul]
            have h1 : δ₀ ≤ |p₁' + s| := by
              rw [abs_of_neg (by linarith [hp₁'.2])]
              exact hp₁'.2
            have h2 : δ₀ ≤ |p₂' + s| := by
              rw [abs_of_neg (by linarith [hp₂'.2])]
              exact hp₂'.2
            nlinarith
          rw [Real.dist_eq, hdiff_num, abs_mul, abs_of_pos (div_pos hs_pos (sq_pos_of_pos hc))]
          have hpos_num : 0 ≤ (5 * M + 5 * q_t + 1) * |p₁' - p₂'| := by positivity
          have hdiv_le : |((p₁' - p₂') * (s - 1 - centerGraph D c (p₂', s)) +
                (p₂' + s) * (centerGraph D c (p₁', s) - centerGraph D c (p₂', s))) /
                ((p₁' + s) * (p₂' + s))| ≤
              ((5 * M + 5 * q_t + 1) * |p₁' - p₂'|) / δ₀ ^ 2 := by
            rw [abs_div]
            exact div_le_div₀ hpos_num hnum_le (sq_pos_of_pos hδ₀) hden_ge
          have hmul1 : (s / c ^ 2) * |((p₁' - p₂') * (s - 1 - centerGraph D c (p₂', s)) +
                  (p₂' + s) * (centerGraph D c (p₁', s) - centerGraph D c (p₂', s))) /
                  ((p₁' + s) * (p₂' + s))| ≤
              (q_t / c ^ 2) * (((5 * M + 5 * q_t + 1) * |p₁' - p₂'|) / δ₀ ^ 2) := by
            gcongr
          refine hmul1.trans_eq ?_
          change (q_t / c ^ 2) * (((5 * M + 5 * q_t + 1) * |p₁' - p₂'|) / δ₀ ^ 2) =
            ((q_t * (5 * M + 5 * q_t + 1)) / (c ^ 2 * δ₀ ^ 2)) * dist p₁' p₂'
          rw [Real.dist_eq]
          ring
        obtain ⟨K, hK⟩ := hF_lip
        have hEqOn := ODE_solution_unique_of_mem_Icc_right (v := F) (s := dom) hK
          (hP₁_cont.mono fun s hs ↦ ⟨hs₀.1.trans_le (hs₁_mem.1.trans hs.1), hs.2⟩)
          (fun s hs ↦ by
            by_cases htop : s = s₁
            · rw [htop]
              have hs_in : s₁ ∈ Ioo 0 q_t := ⟨hs₀.1.trans_le hs₁_mem.1, hs₁_mem.2⟩
              exact (hP₁_deriv s₁ hs_in).hasDerivWithinAt
            · exact (hP₁_deriv s ⟨hs₀.1.trans_le (hs₁_mem.1.trans hs.1), hs.2⟩).hasDerivWithinAt)
          (fun s hs ↦ ⟨(hM₁ s (Ico_subset_Icc_self hs)).trans (le_max_left _ _),
            (hden s (Ico_subset_Icc_self hs)).1⟩)
          (hP₂_cont.mono fun s hs ↦ ⟨hs₀.1.trans_le (hs₁_mem.1.trans hs.1), hs.2⟩)
          (fun s hs ↦ (hP₂_deriv s ⟨hs₀.1.trans_le (hs₁_mem.1.trans hs.1), hs.2⟩).hasDerivWithinAt)
          (fun s hs ↦ ⟨(hM₂ s (Ico_subset_Icc_self hs)).trans (le_max_right _ _),
            (hden s (Ico_subset_Icc_self hs)).2⟩)
          hs₁_eq
        have htop_eq := hEqOn ⟨hs₁_mem.2.le, le_rfl⟩
        change P₁ q_t = P₂ q_t at htop_eq
        change P₂ q_t < P₁ q_t at hlt
        linarith
      have hlim_factor : Tendsto (fun s ↦ s - 1 - centerGraph D c (P₂ s, s) +
          (P₂ s + s) * ((centerGraph D c (P₁ s, s) - centerGraph D c (P₂ s, s)) / (P₁ s - P₂ s)))
          (𝓝[>] 0) (𝓝 (-1)) := by
        have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have hcg2_lim : Tendsto (fun s ↦ centerGraph D c (P₂ s, s)) (𝓝[>] 0) (𝓝 0) := by
          have hcomp : Tendsto (fun s ↦ centerGraph D c (P₂ s, s)) (𝓝[>] 0)
              (𝓝 (centerGraph D c (0, 0))) :=
            ((continuous_centerGraph D c).tendsto (0, 0)).comp (hP₂_lim.prodMk_nhds hid)
          rwa [centerGraph_zero] at hcomp
        have h1 : Tendsto (fun s ↦ s - 1 - centerGraph D c (P₂ s, s)) (𝓝[>] 0) (𝓝 (-1)) := by
          simpa using (hid.sub_const 1).sub hcg2_lim
        have h2_zero : Tendsto (fun s ↦ (P₂ s + s) *
            ((centerGraph D c (P₁ s, s) - centerGraph D c (P₂ s, s)) / (P₁ s - P₂ s)))
            (𝓝[>] 0) (𝓝 0) := by
          refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
          have hsum_lim : Tendsto (fun s ↦ P₂ s + s) (𝓝[>] 0) (𝓝 0) := by
            simpa using hP₂_lim.add hid
          have hε3 : 0 < ε / 3 := by linarith
          have hbd_ev : ∀ᶠ s in 𝓝[>] 0, |P₂ s + s| < ε / 3 := by
            filter_upwards [hsum_lim (ball_mem_nhds 0 hε3)] with s hs
            simpa [Real.dist_eq] using hs
          have hIoc_ev : ∀ᶠ s in 𝓝[>] 0, s ∈ Ioc 0 q_t :=
            eventually_nhdsWithin_iff.mpr (eventually_of_mem (Iio_mem_nhds hq_top_pos)
              fun s hs hs0 ↦ ⟨hs0, hs.le⟩)
          filter_upwards [hbd_ev, hIoc_ev] with s hsum hs_mem
          have hne_P : P₁ s - P₂ s ≠ 0 := sub_ne_zero.mpr (hsep s hs_mem).ne'
          have hratio : |((centerGraph D c (P₁ s, s) - centerGraph D c (P₂ s, s)) /
              (P₁ s - P₂ s))| ≤ 2 := by
            have hd := (lipschitzWith_centerGraph D c).dist_le_mul (P₁ s, s) (P₂ s, s)
            change |centerGraph D c (P₁ s, s) - centerGraph D c (P₂ s, s)| ≤
              (2 : ℝ) * max |P₁ s - P₂ s| |s - s| at hd
            rw [sub_self, abs_zero, max_eq_left (abs_nonneg (P₁ s - P₂ s))] at hd
            rw [abs_div]
            exact (div_le_iff₀ (abs_pos.mpr hne_P)).mpr hd
          rw [Real.dist_eq, sub_zero, abs_mul]
          calc |P₂ s + s| * |(centerGraph D c (P₁ s, s) - centerGraph D c (P₂ s, s)) /
                  (P₁ s - P₂ s)|
              ≤ |P₂ s + s| * 2 := mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
            _ < (ε / 3) * 2 := by linarith
            _ < ε := by linarith
        simpa using h1.add h2_zero
      have hev_neg : ∀ᶠ s in 𝓝[>] 0,
          s - 1 - centerGraph D c (P₂ s, s) +
            (P₂ s + s) * ((centerGraph D c (P₁ s, s) - centerGraph D c (P₂ s, s)) / (P₁ s - P₂ s)) <
            0 :=
        hlim_factor (Iio_mem_nhds (by norm_num))
      obtain ⟨δ₁, hδ₁, hδ₁_mem⟩ := Metric.mem_nhdsWithin_iff.mp hev_neg
      set q_cut := min (q_t / 2) (δ₁ / 2)
      have hq_cut_pos : 0 < q_cut := lt_min (half_pos hq_top_pos) (half_pos hδ₁)
      have hq_cut_lt : q_cut < q_t := (min_le_left _ _).trans_lt (half_lt_self hq_top_pos)
      have hanti : AntitoneOn (fun s ↦ P₁ s - P₂ s) (Ioc 0 q_cut) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 q_cut) ?_ ?_ ?_
        · exact (hP₁_cont.sub hP₂_cont).mono fun s hs ↦ ⟨hs.1, hs.2.trans hq_cut_lt.le⟩
        · rw [interior_Ioc]
          intro s hs
          have hs_Ioo : s ∈ Ioo 0 q_t := ⟨hs.1, hs.2.trans hq_cut_lt⟩
          exact ((hP₁_deriv s hs_Ioo).sub
            (hP₂_deriv s hs_Ioo)).differentiableAt.differentiableWithinAt
        · rw [interior_Ioc]
          intro s hs
          have hs_Ioo : s ∈ Ioo 0 q_t := ⟨hs.1, hs.2.trans hq_cut_lt⟩
          have hs_Ioc : s ∈ Ioc 0 q_t := ⟨hs.1, hs_Ioo.2.le⟩
          have hderiv := (hP₁_deriv s hs_Ioo).sub (hP₂_deriv s hs_Ioo)
          have hderiv_eq : deriv (fun t ↦ P₁ t - P₂ t) s =
              s * (P₁ s + centerGraph D c (P₁ s, s) + 1) / (c ^ 2 * (P₁ s + s)) -
                s * (P₂ s + centerGraph D c (P₂ s, s) + 1) / (c ^ 2 * (P₂ s + s)) := hderiv.deriv
          rw [hderiv_eq]
          have hmem1 := hg₁_mem s ⟨hs.1, hs_Ioc.2.trans (min_le_left _ _)⟩
          have hmem2 := hg₂_mem s ⟨hs.1, hs_Ioc.2.trans (min_le_right _ _)⟩
          have hsec1 := h₁.2.2.2.2.2.2 (g₁ s) (hmem1.1.trans hu_c1)
          have hsec2 := h₂.2.2.2.2.2.2 (g₂ s) (hmem2.1.trans hu_c2)
          have hden1 : P₁ s + s < 0 := by
            have : 0 < -p₁ (g₁ s) - q₁ (g₁ s) := hsec1.2.2.2.1
            rw [hmem1.2] at this
            linarith
          have hden2 : P₂ s + s < 0 := by
            have : 0 < -p₂ (g₂ s) - q₂ (g₂ s) := hsec2.2.2.2.1
            rw [hmem2.2] at this
            linarith
          have hp_gt : P₂ s < P₁ s := hsep s hs_Ioc
          have hfac_neg : s - 1 - centerGraph D c (P₂ s, s) +
              (P₂ s + s) * ((centerGraph D c (P₁ s, s) - centerGraph D c (P₂ s, s)) /
                (P₁ s - P₂ s)) < 0 := by
            refine hδ₁_mem ⟨mem_ball_zero_iff.mpr ?_, hs.1⟩
            rw [Real.norm_eq_abs, abs_of_pos hs.1]
            exact hs.2.trans_le ((min_le_right _ _).trans (half_lt_self hδ₁).le)
          have hAlg : s * (P₁ s + centerGraph D c (P₁ s, s) + 1) / (c ^ 2 * (P₁ s + s)) -
              s * (P₂ s + centerGraph D c (P₂ s, s) + 1) / (c ^ 2 * (P₂ s + s)) =
              (s * (P₁ s - P₂ s) / (c ^ 2 * (P₁ s + s) * (P₂ s + s))) *
                (s - 1 - centerGraph D c (P₂ s, s) + (P₂ s + s) *
                  ((centerGraph D c (P₁ s, s) - centerGraph D c (P₂ s, s)) / (P₁ s - P₂ s))) := by
            have h1 : P₁ s + s ≠ 0 := hden1.ne
            have h2 : P₂ s + s ≠ 0 := hden2.ne
            have hc0 : c ≠ 0 := hc.ne'
            have hne_P : P₁ s - P₂ s ≠ 0 := sub_ne_zero.mpr hp_gt.ne'
            field_simp
            ring
          rw [hAlg]
          have hA_pos : 0 < s * (P₁ s - P₂ s) / (c ^ 2 * (P₁ s + s) * (P₂ s + s)) := by
            refine div_pos (mul_pos hs.1 (sub_pos.mpr hp_gt)) ?_
            have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
            have hprod : 0 < (P₁ s + s) * (P₂ s + s) := mul_pos_of_neg_of_neg hden1 hden2
            nlinarith
          exact (mul_neg_of_pos_of_neg hA_pos hfac_neg).le
      have hpos_q_cut : 0 < P₁ q_cut - P₂ q_cut :=
        sub_pos.mpr (hsep q_cut ⟨hq_cut_pos, hq_cut_lt.le⟩)
      have hlim_zero : Tendsto (fun s ↦ P₁ s - P₂ s) (𝓝[>] 0) (𝓝 0) := by
        simpa using hP₁_lim.sub hP₂_lim
      have hsmall : ∀ᶠ s in 𝓝[>] 0, P₁ s - P₂ s < P₁ q_cut - P₂ q_cut :=
        hlim_zero (Iio_mem_nhds hpos_q_cut)
      have hlt_q_cut : ∀ᶠ s in 𝓝[>] 0, s ∈ Ioc 0 q_cut :=
        eventually_nhdsWithin_iff.mpr (eventually_of_mem (Iio_mem_nhds hq_cut_pos)
          fun s hs hs0 ↦ ⟨hs0, hs.le⟩)
      obtain ⟨s, hs_lt, hs_mem⟩ := (hsmall.and hlt_q_cut).exists
      have hmono := hanti hs_mem ⟨hq_cut_pos, le_rfl⟩ hs_mem.2
      linarith
    rcases lt_trichotomy (P₁ q_top) (P₂ q_top) with hlt | heq | hgt
    · exfalso
      have hlt' : p₁ (g₁ (min (q₂ u_c2) (q₁ u_c1))) < p₂ (g₂ (min (q₂ u_c2) (q₁ u_c1))) := by
        simpa only [P₁, P₂, q_top, min_comm] using hlt
      exact h_aux p₂ q₂ r₂ p₁ q₁ r₁ h₂ h₁ u_c2 hu_c2 hcg2 u_c1 hu_c1 hcg1 g₂ g₁
        hg₂_mem hg₂_bot hg₂_cont hg₁_mem hg₁_bot hg₁_cont hlt'
    · exact heq
    · exfalso
      exact h_aux p₁ q₁ r₁ p₂ q₂ r₂ h₁ h₂ u_c1 hu_c1 hcg1 u_c2 hu_c2 hcg2 g₁ g₂
        hg₁_mem hg₁_bot hg₁_cont hg₂_mem hg₂_bot hg₂_cont hgt
  have ha₁_le_u₀ : a₁ ≤ u₀ := ha₁_le_c.trans hu_c1
  have ha₂_le_u₀ : a₂ ≤ u₀ := ha₂_le_c.trans hu_c2
  have hp_match : p₁ a₁ = p₂ a₂ := hP_top_eq
  have hq_match : q₁ a₁ = q₂ a₂ := hqa₁.trans hqa₂.symm
  have hr_match : r₁ a₁ = r₂ a₂ := by
    rw [hcg1 a₁ ha₁_le_c, hcg2 a₂ ha₂_le_c, hp_match, hq_match]
  refine ⟨a₁, ha₁_le_u₀, a₂, ha₂_le_u₀, fun Δ hΔ ↦ ?_⟩
  have h₁_sh := h₁.shift a₁
  have h₂_sh := h₂.shift a₂
  have h₁_0 : IsDesingSol D c 0 (fun t ↦ p₁ (t + a₁)) (fun t ↦ q₁ (t + a₁))
      (fun t ↦ r₁ (t + a₁)) :=
    ⟨fun t ht ↦ h₁_sh.1 t (ht.trans (sub_nonneg.mpr ha₁_le_u₀)),
     fun t ht ↦ h₁_sh.2.1 t (ht.trans (sub_nonneg.mpr ha₁_le_u₀)),
     fun t ht ↦ h₁_sh.2.2.1 t (ht.trans (sub_nonneg.mpr ha₁_le_u₀)),
     h₁_sh.2.2.2.1, h₁_sh.2.2.2.2.1, h₁_sh.2.2.2.2.2.1,
     fun t ht ↦ h₁_sh.2.2.2.2.2.2 t (ht.trans (sub_nonneg.mpr ha₁_le_u₀))⟩
  have h₂_0 : IsDesingSol D c 0 (fun t ↦ p₂ (t + a₂)) (fun t ↦ q₂ (t + a₂))
      (fun t ↦ r₂ (t + a₂)) :=
    ⟨fun t ht ↦ h₂_sh.1 t (ht.trans (sub_nonneg.mpr ha₂_le_u₀)),
     fun t ht ↦ h₂_sh.2.1 t (ht.trans (sub_nonneg.mpr ha₂_le_u₀)),
     fun t ht ↦ h₂_sh.2.2.1 t (ht.trans (sub_nonneg.mpr ha₂_le_u₀)),
     h₂_sh.2.2.2.1, h₂_sh.2.2.2.2.1, h₂_sh.2.2.2.2.2.1,
     fun t ht ↦ h₂_sh.2.2.2.2.2.2 t (ht.trans (sub_nonneg.mpr ha₂_le_u₀))⟩
  have heq0 : p₁ (0 + a₁) = p₂ (0 + a₂) ∧ q₁ (0 + a₁) = q₂ (0 + a₂) ∧
      r₁ (0 + a₁) = r₂ (0 + a₂) := by
    simpa [zero_add] using And.intro hp_match (And.intro hq_match hr_match)
  have hres :=
    desingSol_eqOn_of_eq_right hD hc h₁_0 h₂_0 hΔ le_rfl heq0 Δ ⟨le_rfl, hΔ⟩
  simpa [add_comm] using hres

end DesingUniqueness

end Papers.arxiv_2407_10218
