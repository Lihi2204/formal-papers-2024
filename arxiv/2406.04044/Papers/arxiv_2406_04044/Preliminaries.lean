module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Obradovic, N. Tuneski, "Some
   differential inequalities and criteria for univalency in the unit disk", arXiv:2406.04044,
   https://arxiv.org/abs/2406.04044. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import PaperLib.Analysis.UnivalentFunctions.Starlike
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax

/-!
# Preliminaries and Jack's Lemma on Spheres

Section 1 preliminaries for M. Obradovic and N. Tuneski, *Some differential inequalities and
criteria for univalency in the unit disk* (`arXiv:2406.04044`):

- Canonical unit-disc classes imported from `PaperLib`: normalized analytic class $\mathcal{A}$
  (`Complex.IsNormalizedAnalytic`), normalized schlicht class $\mathcal{S}$ (`Complex.IsSchlicht`),
  starlike functions of order $\alpha$ (`Complex.IsStarlikeOfOrder`), geometric starlike class
  $\mathcal{S}^*$ (`Complex.IsStarlikeUnivalent`), convex functions of order $\alpha$
  (`Complex.IsConvexOfOrder`) and analytic convex class $\mathcal{K}$ (`Complex.IsConvexAnalytic`),
  and functions with bounded turning $\mathcal{R}$ (`Complex.IsNoshiroWarschawski`).
- Sphere-maximum formulation of Jack's lemma (`Papers.arxiv_2406_04044.jacks_lemma_sphere`),
  bridging a maximum on `Metric.sphere 0 r` (`0 < r < 1`) to `Complex.jacks_lemma`.
- Radial minimum-modulus, pole-exclusion, maximum-modulus, and rescaling bridges used to apply
  the differential inequalities of Section 2 to meromorphic/logarithmic-derivative ratios in
  `Metric.ball (0 : ℂ) 1`.

## Main declarations

- `Papers.arxiv_2406_04044.jacks_lemma_sphere`
- `Papers.arxiv_2406_04044.exists_min_norm_re_nonpos_of_not_re_pos`
- `Papers.arxiv_2406_04044.dslope_ne_zero_of_ball`
- `Papers.arxiv_2406_04044.re_pos_of_rescaled`
- `Papers.arxiv_2406_04044.exists_min_zero_and_re_mul_deriv_div_le`
- `Papers.arxiv_2406_04044.norm_lt_of_dense_ball_zero_lt`

## Source correspondence

In `main.tex` (`arXiv:2406.04044`):

- Equations `\eqref{e1}`, `\eqref{eq-2}`, `\eqref{eq-3}`: `Complex.IsNormalizedAnalytic`,
  `Complex.IsSchlicht`, `Complex.IsStarlikeOfOrder`, `Complex.IsStarlikeUnivalent`,
  `Complex.IsConvexOfOrder`, `Complex.IsConvexAnalytic`, `Complex.IsNoshiroWarschawski`.
- Lemma 1 (Jack's lemma, lines 98–100): `Papers.arxiv_2406_04044.jacks_lemma_sphere`
  (wrapping `Complex.jacks_lemma`).

## Formalization Notes

None for Section 1.
-/

public section

namespace Complex

/-- Compatibility alias for `PaperLib.Complex.IsStarlikeUnivalent` preserving public
signatures. -/
abbrev IsStarlikeUnivalent (f : ℂ → ℂ) : Prop :=
  PaperLib.Complex.IsStarlikeUnivalent f

end Complex

open Filter Metric Set Topology

namespace Papers.arxiv_2406_04044

/-- **Jack's lemma (sphere-maximum form).** Let `ω : ℂ → ℂ` be holomorphic on
`Metric.ball (0 : ℂ) 1` with `ω 0 = 0`, and suppose `‖ω ·‖` attains its maximum on the circle
`Metric.sphere (0 : ℂ) r` (`0 < r < 1`) at `z₀ ∈ Metric.sphere (0 : ℂ) r` with `ω z₀ ≠ 0`.
Then `z₀ * deriv ω z₀ / ω z₀` is a real number `k ≥ 1`.

Note: if `ω` is nonconstant and analytic on `Metric.ball 0 1` with `ω 0 = 0`, then `ω z₀ ≠ 0`
automatically holds on any circle `Metric.sphere 0 r` (`0 < r < 1`) by the identity principle. -/
theorem jacks_lemma_sphere {ω : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hω : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hω0 : ω 0 = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) r)
    (hmax : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.sphere 0 r) z₀) (hωz₀ : ω z₀ ≠ 0) :
    ∃ k : ℝ, 1 ≤ k ∧ z₀ * deriv ω z₀ / ω z₀ = (k : ℂ) := by
  have hz₀_norm : ‖z₀‖ = r := by simpa [mem_sphere_iff_norm, sub_zero] using hz₀
  have hdiff_cl : DiffContOnCl ℂ ω (Metric.ball 0 r) :=
    hω.diffContOnCl_ball (Metric.closedBall_subset_ball hr1)
  have hfront : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) r), ‖ω ζ‖ ≤ ‖ω z₀‖ := fun ζ hζ ↦ by
    exact hmax (frontier_ball_subset_sphere hζ)
  have hmax_cb : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r) z₀ := fun z hz ↦ by
    have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) r) := by
      rwa [closure_ball (0 : ℂ) hr0.ne']
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_cl hfront hz_cl
  exact Complex.jacks_lemma hr0 hr1 hω hω0 hz₀_norm hmax_cb hωz₀

/-- If `ω` is nonconstant on `Metric.ball (0 : ℂ) 1` (i.e., not identically `0` when `ω 0 = 0`),
holomorphic on `Metric.ball (0 : ℂ) 1`, and attains its maximum on `Metric.sphere (0 : ℂ) r`
(`0 < r < 1`) at `z₀`, then `ω z₀ ≠ 0`. -/
theorem ne_zero_at_sphere_max_of_nonconst {ω : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hω : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hω0 : ω 0 = 0)
    (hnc : ¬ Set.EqOn ω (fun _ ↦ ω 0) (Metric.ball 0 1))
    {z₀ : ℂ}
    (hmax : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.sphere 0 r) z₀) : ω z₀ ≠ 0 := by
  intro hωz₀
  have hdiff_cl : DiffContOnCl ℂ ω (Metric.ball 0 r) :=
    hω.diffContOnCl_ball (Metric.closedBall_subset_ball hr1)
  have hfront : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) r), ‖ω ζ‖ ≤ ‖ω z₀‖ := fun ζ hζ ↦
    hmax (frontier_ball_subset_sphere hζ)
  have hball_zero : ∀ z ∈ Metric.ball (0 : ℂ) r, ω z = 0 := fun z hz ↦ by
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_cl hfront
      (subset_closure hz)
    rw [hωz₀, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hω_an : AnalyticOnNhd ℂ ω (Metric.ball 0 1) := hω.analyticOnNhd isOpen_ball
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ω z = 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr0) hball_zero
  have hzero := hω_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos) hev
  exact hnc fun z hz ↦ by rw [hzero hz, hω0]; rfl

/-- Boundary-crossing extraction on `Metric.ball (0 : ℂ) 1`: if `p` is holomorphic on the unit
disc with `p 0 = 1` and fails `0 < (p z).re` at some point, there is a minimal-modulus boundary
point `z₀` (`0 < ‖z₀‖ < 1`) where `0 < (p z).re` for `‖z‖ < ‖z₀‖` and `(p z₀).re = 0`. -/
theorem exists_min_norm_re_nonpos_of_not_re_pos {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hnot : ∃ z ∈ Metric.ball (0 : ℂ) 1, (p z).re ≤ 0) :
    ∃ z₀ ∈ Metric.ball (0 : ℂ) 1,
      0 < ‖z₀‖ ∧ (∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re) ∧ (p z₀).re = 0 := by
  obtain ⟨z₁, hz₁, hz₁_re⟩ := hnot
  set R₁ : ℝ := ‖z₁‖
  have hR₁_lt : R₁ < 1 := mem_ball_zero_iff.mp hz₁
  have hsub : Metric.closedBall (0 : ℂ) R₁ ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hR₁_lt
  have hcont : ContinuousOn (fun z ↦ (p z).re) (Metric.closedBall 0 R₁) :=
    Complex.continuous_re.comp_continuousOn (hp.mono hsub).continuousOn
  let S : Set ℂ := {z ∈ Metric.closedBall (0 : ℂ) R₁ | (p z).re ≤ 0}
  have hS_closed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed (isCompact_closedBall (0 : ℂ) R₁).isClosed isClosed_Iic
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : ℂ) R₁).of_isClosed_subset hS_closed (fun _ hz ↦ hz.1)
  have hS_ne : S.Nonempty := ⟨z₁, mem_closedBall_zero_iff.mpr le_rfl, hz₁_re⟩
  obtain ⟨z₀, hz₀S, hz₀_min⟩ := hS_compact.exists_isMinOn hS_ne continuous_norm.continuousOn
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := hsub hz₀S.1
  have hz₀_pos : 0 < ‖z₀‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hre := hz₀S.2
    rw [h0, hp0, Complex.one_re] at hre
    linarith
  have hpos_ball : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re := by
    intro z hz
    by_contra hle
    push Not at hle
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R₁ :=
      mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz).le.trans
        (mem_closedBall_zero_iff.mp hz₀S.1))
    exact not_lt.mpr (hz₀_min ⟨hz_cb, hle⟩) (mem_ball_zero_iff.mp hz)
  have hre_ge : 0 ≤ (p z₀).re := by
    have htend : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z₀) atTop (𝓝 z₀) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [sub_zero] at h1
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul_const z₀
    have hcont_at : ContinuousAt (fun z ↦ (p z).re) z₀ :=
      Complex.continuous_re.continuousAt.comp
        ((hp.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).continuousAt)
    refine ge_of_tendsto (hcont_at.tendsto.comp htend) (Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcoef_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hn_pos).mpr (by linarith)
      linarith
    have hcoef_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hmem : ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z₀ ∈ Metric.ball (0 : ℂ) ‖z₀‖ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef_pos.le]
      exact mul_lt_of_lt_one_left hz₀_pos hcoef_lt
    exact (hpos_ball _ hmem).le
  exact ⟨z₀, hz₀_ball, hz₀_pos, hpos_ball, le_antisymm hz₀S.2 hre_ge⟩

/-- Nonvanishing of `dslope f 0` on `Metric.ball (0 : ℂ) 1` for `f ∈ Complex.IsNormalizedAnalytic`
satisfying `α < (z * deriv f z / f z).re` (`α < 1`) at all nonzero `z ∈ Metric.ball (0 : ℂ) 1`
where `f z ≠ 0`. -/
theorem dslope_ne_zero_of_ball {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) {α : ℝ}
    (hα : α < 1)
    (hgt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → α < (z * deriv f z / f z).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 :=
  (hf.isStarlikeOfOrder_of_re_mul_deriv_div_gt hα hgt).2.1

/-- Rescaling invariance of strict positivity of real parts on `Metric.ball (0 : ℂ) R` (`0 < R`):
if `p : ℂ → ℂ` has strictly positive real part on `Metric.ball (0 : ℂ) 1` along every radial
contraction `z ↦ p ((r : ℂ) * z)` (`0 < r < R`), then `0 < (p z).re` for all
`z ∈ Metric.ball (0 : ℂ) R`. -/
theorem re_pos_of_rescaled {p : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hres : ∀ r : ℝ, 0 < r → r < R → ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p ((r : ℂ) * z)).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) : 0 < (p z).re := by
  have hz_lt : ‖z‖ < R := mem_ball_zero_iff.mp hz
  let r : ℝ := (‖z‖ + R) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hrR : r < R := by dsimp [r]; linarith
  have hw : z / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      div_lt_one hr0]
    dsimp [r]; linarith
  have h := hres r hr0 hrR (z / (r : ℂ)) hw
  rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne')] at h

/-- **Pole-exclusion extraction on a minimal zero-free subdisc.**
If `g : ℂ → ℂ` is holomorphic on `Metric.ball (0 : ℂ) 1` with `g 0 ≠ 0` and vanishes at some
point in `Metric.ball (0 : ℂ) 1`, then there is a radius `r` (`0 < r < 1`) such that `g` has no
zeros on `Metric.ball (0 : ℂ) r` and `(w * deriv g w / g w).re` takes arbitrarily negative real
values inside `Metric.ball (0 : ℂ) r`. -/
theorem exists_min_zero_and_re_mul_deriv_div_le {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 ≠ 0)
    (hz : ∃ z ∈ Metric.ball (0 : ℂ) 1, g z = 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (∀ w ∈ Metric.ball (0 : ℂ) r, g w ≠ 0) ∧
      ∀ C : ℝ, ∃ w ∈ Metric.ball (0 : ℂ) r, w ≠ 0 ∧ (w * deriv g w / g w).re ≤ C := by
  obtain ⟨z, hz_mem, hz_zero⟩ := hz
  let R : ℝ := (‖z‖ + 1) / 2
  have hz_lt : ‖z‖ < R := by dsimp only [R]; linarith [mem_ball_zero_iff.mp hz_mem]
  have hR1 : R < 1 := by dsimp only [R]; linarith [mem_ball_zero_iff.mp hz_mem]
  let K : Set ℂ := {w ∈ Metric.closedBall (0 : ℂ) R | g w = 0}
  have hg_cont : ContinuousOn g (Metric.closedBall 0 R) :=
    (hg.mono (Metric.closedBall_subset_ball hR1)).continuousOn
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    (hg_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) fun _ h ↦ h.1
  have hK_ne : K.Nonempty := ⟨z, mem_closedBall_zero_iff.mpr hz_lt.le, hz_zero⟩
  obtain ⟨z₁, hz₁_K, hz₁_min⟩ := hK_compact.exists_isMinOn hK_ne continuous_norm.continuousOn
  set r : ℝ := ‖z₁‖
  have hr_pos : 0 < r := norm_pos_iff.mpr fun h0 ↦ hg0 (h0 ▸ hz₁_K.2)
  have hr_lt : r < 1 := (mem_closedBall_zero_iff.mp hz₁_K.1).trans_lt hR1
  have hz₁_B : z₁ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr_lt
  have hz₁_ne : z₁ ≠ 0 := norm_pos_iff.mp hr_pos
  have hno_zero : ∀ w ∈ Metric.ball (0 : ℂ) r, g w ≠ 0 := fun w hw hgw ↦ by
    have hwR : w ∈ Metric.closedBall (0 : ℂ) R :=
      Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (mem_closedBall_zero_iff.mp hz₁_K.1) hw)
    exact (mem_ball_zero_iff.mp hw).not_ge (hz₁_min ⟨hwR, hgw⟩)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) := hg.analyticOnNhd isOpen_ball
  have hg_not_ev : ¬ ∀ᶠ w in 𝓝 z₁, g w = 0 := fun hev ↦ by
    have hzero := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz₁_B hev
    exact hg0 (hzero (mem_ball_self one_pos))
  obtain ⟨m, u, hu_an, hu_ne, hg_eq⟩ :=
    (hg_an z₁ hz₁_B).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hg_not_ev
  have hm_ne : m ≠ 0 := fun hm0 ↦ by
    have hself := hg_eq.self_of_nhds
    simp only [hm0, pow_zero, one_smul, hz₁_K.2] at hself
    exact hu_ne hself.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  let γ : ℝ → ℂ := fun t ↦ z₁ * (1 + (t : ℂ))
  have hγ_tend : Tendsto γ (𝓝[<] (0 : ℝ)) (𝓝 z₁) := by
    have hc : Continuous γ :=
      continuous_const.mul (continuous_const.add Complex.continuous_ofReal)
    have hγ0 : γ 0 = z₁ := by simp [γ]
    exact (hγ0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hγ_ball_r : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), γ t ∈ Metric.ball (0 : ℂ) r := by
    have hIoo : Set.Ioo (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hIoo] with t ht
    rw [mem_ball_zero_iff]
    dsimp only [γ]
    rw [norm_mul, show ‖1 + (t : ℂ)‖ = 1 + t by
      rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.1])]]
    nlinarith [ht.2]
  have hγ_ne0 : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), γ t ≠ 0 :=
    hγ_tend.eventually (isOpen_ne.mem_nhds hz₁_ne)
  have hγ_ne_z₁ : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), γ t ≠ z₁ :=
    eventually_nhdsWithin_of_forall fun t (ht : t < 0) hgt ↦ by
      have hmul : z₁ * (t : ℂ) = 0 := by linear_combination hgt
      exact (mul_eq_zero.mp hmul).elim hz₁_ne (fun htc ↦ ht.ne (Complex.ofReal_eq_zero.mp htc))
  have hu_ne_ev : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), u (γ t) ≠ 0 :=
    (hu_an.continuousAt.tendsto.comp hγ_tend).eventually (isOpen_ne.mem_nhds hu_ne)
  have hu_an_ev : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), AnalyticAt ℂ u (γ t) :=
    hγ_tend.eventually hu_an.eventually_analyticAt
  have hg_eq_mul : g =ᶠ[𝓝 z₁] fun w ↦ (w - z₁) ^ (k + 1) * u w :=
    hg_eq.mono fun _ hw ↦ by simpa [smul_eq_mul] using hw
  have hg_nhds_ev : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ),
      g =ᶠ[𝓝 (γ t)] fun w ↦ (w - z₁) ^ (k + 1) * u w :=
    hγ_tend.eventually (eventually_eventually_nhds.mpr hg_eq_mul)
  have hlog_ev : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), γ t ∈ Metric.ball (0 : ℂ) r ∧ γ t ≠ 0 ∧
      (γ t * deriv g (γ t) / g (γ t)).re =
        ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) / t +
          (γ t * deriv u (γ t) / u (γ t)).re := by
    filter_upwards [eventually_mem_nhdsWithin, hγ_ball_r, hγ_ne0, hγ_ne_z₁, hu_ne_ev,
      hu_an_ev, hg_nhds_ev] with t (ht : t < 0) hwr hw0 hgt huz hu_at hgev
    have hsub : γ t - z₁ ≠ 0 := sub_ne_zero.mpr hgt
    have hgw : g (γ t) = (γ t - z₁) ^ (k + 1) * u (γ t) := hgev.self_of_nhds
    have hpow : HasDerivAt (fun w : ℂ ↦ (w - z₁) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (γ t - z₁) ^ k) (γ t) := by
      simpa using ((hasDerivAt_id' (γ t)).sub_const z₁).fun_pow (k + 1)
    have hdg : deriv g (γ t) =
        ((k + 1 : ℕ) : ℂ) * (γ t - z₁) ^ k * u (γ t) + (γ t - z₁) ^ (k + 1) * deriv u (γ t) := by
      rw [hgev.deriv_eq]
      exact (hpow.mul hu_at.differentiableAt.hasDerivAt).deriv
    have hlog_eq : γ t * deriv g (γ t) / g (γ t) =
        ((k + 1 : ℕ) : ℂ) * γ t / (γ t - z₁) + γ t * deriv u (γ t) / u (γ t) := by
      rw [hdg, hgw]
      have hpow_ne : (γ t - z₁) ^ k ≠ 0 := pow_ne_zero k hsub
      field_simp [hsub, hpow_ne, huz]
      ring
    have hlead : ((k + 1 : ℕ) : ℂ) * γ t / (γ t - z₁) =
        (((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) / t : ℝ) := by
      have hdiff : γ t - z₁ = z₁ * (t : ℂ) := by dsimp [γ]; ring
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne
      rw [hdiff]
      dsimp [γ]
      push_cast
      field_simp [hw0, htc, ht.ne]
      ring
    refine ⟨hwr, hw0, ?_⟩
    rw [hlog_eq, Complex.add_re, hlead, Complex.ofReal_re]
  have hcont_rem : Tendsto (fun t : ℝ ↦
      ((k + 1 : ℕ) : ℝ) + (γ t * deriv u (γ t) / u (γ t)).re) (𝓝[<] (0 : ℝ))
      (𝓝 (((k + 1 : ℕ) : ℝ) + (z₁ * deriv u z₁ / u z₁).re)) := by
    have hrem : ContinuousAt (fun w ↦ (w * deriv u w / u w).re) z₁ :=
      Complex.continuous_re.continuousAt.comp
        ((continuousAt_id.mul hu_an.deriv.continuousAt).div hu_an.continuousAt hu_ne)
    exact tendsto_const_nhds.add (hrem.tendsto.comp hγ_tend)
  have hdiv_bot : Tendsto (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) / t) (𝓝[<] (0 : ℝ)) atBot := by
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atBot (Nat.cast_pos.mpr (Nat.succ_pos k)) tendsto_inv_nhdsLT_zero
  have hsum_bot : Tendsto (fun t : ℝ ↦
      ((k + 1 : ℕ) : ℝ) / t + (((k + 1 : ℕ) : ℝ) + (γ t * deriv u (γ t) / u (γ t)).re))
      (𝓝[<] (0 : ℝ)) atBot :=
    Filter.Tendsto.atBot_add hdiv_bot hcont_rem
  refine ⟨r, hr_pos, hr_lt, hno_zero, fun C ↦ ?_⟩
  obtain ⟨t, hle, hwr, hw0, heq⟩ := ((hsum_bot.eventually (Iic_mem_atBot C)).and hlog_ev).exists
  exact ⟨γ t, hwr, hw0, by linarith⟩

/-- **Maximum-modulus extension across isolated zeros of an auxiliary analytic multiplier.**
If `E` and `h` are holomorphic on `Metric.ball (0 : ℂ) 1` with `‖E 0‖ < c` and `h 0 ≠ 0`, and
`‖E z‖ < c` holds at every nonzero point of `Metric.ball (0 : ℂ) 1` where `h z ≠ 0`, then
`‖E z‖ < c` holds everywhere on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_lt_of_dense_ball_zero_lt {E h : ℂ → ℂ} {c : ℝ}
    (hE : DifferentiableOn ℂ E (Metric.ball 0 1)) (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh0 : h 0 ≠ 0) (hc0 : ‖E 0‖ < c)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → h z ≠ 0 → ‖E z‖ < c) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖E z‖ < c := by
  have hh_an : AnalyticOnNhd ℂ h (Metric.ball 0 1) := hh.analyticOnNhd isOpen_ball
  have hE_cont : ContinuousOn (fun z ↦ ‖E z‖) (Metric.ball 0 1) := hE.continuousOn.norm
  let U : Set ℂ := {z ∈ Metric.ball (0 : ℂ) 1 | z ≠ 0 ∧ h z ≠ 0}
  have hdense : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ∈ closure U := fun z hz ↦ by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
    let η : ℝ := min ε δ
    have hη_pos : 0 < η := lt_min hε hδ_pos
    have hball_sub : Metric.ball z η ⊆ Metric.ball 0 1 :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans hδ_sub
    have hex_nz : ∃ w ∈ Metric.ball z η, w ≠ 0 := by
      by_cases hz0 : z = 0
      · subst hz0
        refine ⟨((η / 2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith
        · exact Complex.ofReal_ne_zero.mpr (by linarith)
      · exact ⟨z, Metric.mem_ball_self hη_pos, hz0⟩
    obtain ⟨w₀, hw₀_ball, hw₀_ne⟩ := hex_nz
    obtain ⟨σ, hσ_pos, hσ_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_ne) w₀ ⟨hw₀_ball, hw₀_ne⟩
    have hnot_zero : ∃ y ∈ Metric.ball w₀ σ, h y ≠ 0 := by
      by_contra hall
      push Not at hall
      have hev : h =ᶠ[𝓝 w₀] 0 := Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ hσ_pos) hall
      have hzero := hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected (hball_sub (hσ_sub (mem_ball_self hσ_pos)).1) hev
      exact hh0 (hzero (mem_ball_self one_pos))
    obtain ⟨y, hy_ball, hy_ne⟩ := hnot_zero
    obtain ⟨hy_in, hy_ne0⟩ := hσ_sub hy_ball
    refine ⟨y, ⟨hball_sub hy_in, hy_ne0, hy_ne⟩, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact (mem_ball_iff_norm.mp hy_in).trans_le (min_le_left _ _)
  have hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖E z‖ ≤ c := fun z hz ↦ by
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hdense z hz)
    exact le_of_tendsto
      ((hE_cont z hz).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
          (Eventually.of_forall fun n ↦ (hu_mem n).1)))
      (Eventually.of_forall fun n ↦ (hlt (u n) (hu_mem n).1 (hu_mem n).2.1 (hu_mem n).2.2).le)
  intro z hz
  refine lt_of_le_of_ne (hle z hz) fun heq ↦ ?_
  have hmax : IsMaxOn (norm ∘ E) (Metric.ball 0 1) z := fun w hw ↦
    (hle w hw).trans_eq heq.symm
  have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hE hz hmax
  have h0_eq : ‖E 0‖ = ‖E z‖ := hconst (mem_ball_self one_pos)
  linarith

end Papers.arxiv_2406_04044
