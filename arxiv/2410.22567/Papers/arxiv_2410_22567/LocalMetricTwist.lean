module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Li, Mattia Magnabosco, Timo Schultz, "Metric conditions that guarantee existence and
uniqueness of Optimal Transport maps", arXiv:2410.22567 (2024),
https://arxiv.org/abs/2410.22567v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2410_22567.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.Duality.CyclicalMonotonicity

/-!
# Local Metric Twist Condition and Existence/Uniqueness of Optimal Transport Maps

This module formalizes Section 2 of Shucheng Li, Mattia Magnabosco, and Timo Schultz,
*Metric conditions that guarantee existence and uniqueness of Optimal Transport maps*
(`arXiv:2410.22567`, 2024):

- The Local Metric Twist Condition (`lmtcSet`, `SatisfiesLMTC`, Definition `def:LMTC`).
- Proposition `thm:PMTC(Diff) -> LMTC`: on Euclidean space `EuclideanSpace ℝ (Fin n)` with
  Lebesgue measure, every `C¹` cost function `c : ℝⁿ × ℝⁿ → ℝ` satisfying the classical twist
  condition (`y ↦ fderiv ℝ (fun u ↦ c (u, y)) x₀` injective for every `x₀`) satisfies `[LMTC]`
  (`satisfiesLMTC_of_contDiff_twist`).
- The Pointwise Metric Twist Condition (`pmtcSet`, `SatisfiesPMTC`, Definition `def:PMTC(Met)`)
  and metric `[C1]` regularity (`IsC1Cost`, Definition `def:C1(Met)`).
- Proposition `thm:PMTC(Met) + C1(Met) = LMTC`: `[PMTC]` together with `[C1]` implies `[LMTC]`
  (`satisfiesLMTC_of_pmtc_c1`).
- Theorems `thm: LMTC -> !OTM` and `thm:main1`: on a proper separable metric space with a locally
  finite locally doubling (in particular, globally doubling) reference measure `m`, every lower
  semicontinuous cost `c : X × X → ℝ≥0∞` satisfying `[LMTC]` guarantees existence and uniqueness
  of the optimal transport plan and Monge map for all probability measures `μ, ν` with `μ ≪ m`
  and `OptPlans(μ, ν) ≠ ∅` (`exists_unique_optimalPlan_and_map_of_lmtc`,
  `exists_unique_optimalPlan_and_map_of_lmtc_doubling`).

## Main declarations

- `Papers.arxiv_2410_22567.lmtcSet`
- `Papers.arxiv_2410_22567.SatisfiesLMTC`
- `Papers.arxiv_2410_22567.satisfiesLMTC_of_contDiff_twist`
- `Papers.arxiv_2410_22567.pmtcSet`
- `Papers.arxiv_2410_22567.SatisfiesPMTC`
- `Papers.arxiv_2410_22567.IsC1Cost`
- `Papers.arxiv_2410_22567.satisfiesLMTC_of_pmtc_c1`
- `Papers.arxiv_2410_22567.exists_unique_optimalPlan_and_map_of_lmtc`
- `Papers.arxiv_2410_22567.exists_unique_optimalPlan_and_map_of_lmtc_doubling`

## Source correspondence

- `main.tex` (`arXiv:2410.22567`):
  - Section 2 (Definition 2.1, `def:LMTC`, lines 251–265): `lmtcSet`, `SatisfiesLMTC`.
  - Section 2 (Proposition 2.2, `thm:PMTC(Diff) -> LMTC`, lines 311–329):
    `satisfiesLMTC_of_contDiff_twist`.
  - Section 2 (Definition 2.3, `def:PMTC(Met)`, lines 344–351): `pmtcSet`, `SatisfiesPMTC`.
  - Section 2 (Definition 2.5, `def:C1(Met)`, lines 361–383): `IsC1Cost`.
  - Section 2 (Proposition 2.7, `thm:PMTC(Met) + C1(Met) = LMTC`, lines 391–425):
    `satisfiesLMTC_of_pmtc_c1`.
  - Section 1 (Theorem 1.1, `thm:main1`, lines 202–204) and Section 2
    (Theorem 2.10, `thm: LMTC -> !OTM`, lines 482–509):
    `exists_unique_optimalPlan_and_map_of_lmtc`,
    `exists_unique_optimalPlan_and_map_of_lmtc_doubling`.

## Formalization Notes

See `README.md#formalization-notes` for the minor boundary note on `x' = xbar` in Definition
`def:C1(Met)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_22567

/-! ### 1. Local Metric Twist Condition (`def:LMTC`) -/

section LMTCDef

variable {X : Type*} [PseudoMetricSpace X]

/-- **Definition `def:LMTC` (twist set)**: For a cost function `c : X × X → ℝ≥0∞`, points
`x, y, z : X`, and radii `s, r : ℝ`, the local metric twist set `F_{s | r}(x | y, z)` consists of
all `x' ∈ ball x s` such that
`c (x', y') + c (x, z') < c (x, y') + c (x', z')` for every `y' ∈ ball y r` and `z' ∈ ball z r`. -/
@[expose]
def lmtcSet (c : X × X → ℝ≥0∞) (s r : ℝ) (x y z : X) : Set X :=
  {x' ∈ ball x s | ∀ y' ∈ ball y r, ∀ z' ∈ ball z r,
    c (x', y') + c (x, z') < c (x, y') + c (x', z')}

/-- Definitional unfolding of `lmtcSet`. -/
theorem lmtcSet_def (c : X × X → ℝ≥0∞) (s r : ℝ) (x y z : X) :
    lmtcSet c s r x y z =
      {x' ∈ ball x s | ∀ y' ∈ ball y r, ∀ z' ∈ ball z r,
        c (x', y') + c (x, z') < c (x, y') + c (x', z')} := rfl

/-- Membership characterization of `lmtcSet`. -/
@[simp]
theorem mem_lmtcSet_iff {c : X × X → ℝ≥0∞} {s r : ℝ} {x y z x' : X} :
    x' ∈ lmtcSet c s r x y z ↔
      x' ∈ ball x s ∧ ∀ y' ∈ ball y r, ∀ z' ∈ ball z r,
        c (x', y') + c (x, z') < c (x, y') + c (x', z') := Iff.rfl

/-- `lmtcSet` is antitone in the target radius `r`. -/
theorem lmtcSet_anti_r {c : X × X → ℝ≥0∞} {s r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (x y z : X) :
    lmtcSet c s r₂ x y z ⊆ lmtcSet c s r₁ x y z := fun _ ⟨hx', h⟩ ↦
  ⟨hx', fun y' hy' z' hz' ↦ h y' (ball_subset_ball hr hy') z' (ball_subset_ball hr hz')⟩

/-- **Definition `def:LMTC`**: On a metric measure space `(X, d, m)`, a cost function
`c : X × X → ℝ≥0∞` satisfies the Local Metric Twist Condition `[LMTC]` if for every triple
`x, y, z : X` with `y ≠ z`, there exist `r₁, r₂ > 0` such that for every `xbar ∈ ball x r₁`,
`0 < liminf_{s → 0⁺} m (lmtcSet c s r₂ xbar y z) / m (ball xbar s)`. -/
@[expose]
def SatisfiesLMTC [MeasurableSpace X] (m : Measure X) (c : X × X → ℝ≥0∞) : Prop :=
  ∀ x y z : X, y ≠ z →
    ∃ r₁ > (0 : ℝ), ∃ r₂ > (0 : ℝ), ∀ xbar ∈ ball x r₁,
      (0 : ℝ≥0∞) < liminf (fun s : ℝ ↦ m (lmtcSet c s r₂ xbar y z) / m (ball xbar s)) (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `SatisfiesLMTC`. -/
theorem satisfiesLMTC_def [MeasurableSpace X] (m : Measure X) (c : X × X → ℝ≥0∞) :
    SatisfiesLMTC m c =
      (∀ x y z : X, y ≠ z →
        ∃ r₁ > (0 : ℝ), ∃ r₂ > (0 : ℝ), ∀ xbar ∈ ball x r₁,
          (0 : ℝ≥0∞) <
            liminf (fun s : ℝ ↦ m (lmtcSet c s r₂ xbar y z) / m (ball xbar s))
              (𝓝[>] (0 : ℝ))) := rfl

end LMTCDef

/-! ### 2. Classical `C¹` Twist Condition Implies `[LMTC]` (`thm:PMTC(Diff) -> LMTC`) -/

section SmoothTwist

/-- **Proposition `thm:PMTC(Diff) -> LMTC` (general finite-dimensional real normed space)**: on a
finite-dimensional real normed space `E` with Haar/Lebesgue measure `m` (`IsAddHaarMeasure m`), if
`c : E × E → ℝ` is continuously differentiable (`C¹`), nonnegative, and satisfies the classical
twist condition (`y ↦ fderiv ℝ (fun u ↦ c (u, y)) x₀` is injective for every `x₀`), then
`ENNReal.ofReal ∘ c` satisfies `[LMTC]`. -/
theorem satisfiesLMTC_of_contDiff_twist_normed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
    {c : E × E → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_C1 : ContDiff ℝ 1 c)
    (htwist : ∀ x₀ : E, Function.Injective (fun y ↦ fderiv ℝ (fun u ↦ c (u, y)) x₀)) :
    SatisfiesLMTC m (fun p ↦ ENNReal.ofReal (c p)) := by
  intro x y z hyz
  let D : E × E → (E →L[ℝ] ℝ) := fun p ↦ fderiv ℝ (fun u ↦ c (u, p.2)) p.1
  have hD_eq : ∀ p : E × E, D p = (fderiv ℝ c p).comp (ContinuousLinearMap.inl ℝ E E) := by
    intro ⟨x', y'⟩
    have hdiff_c : DifferentiableAt ℝ c (x', y') :=
      (hc_C1.differentiable one_ne_zero).differentiableAt
    have hmap : HasFDerivAt (fun u : E ↦ (u, y')) (ContinuousLinearMap.inl ℝ E E) x' :=
      (hasFDerivAt_id x').prodMk (hasFDerivAt_const y' x')
    exact (hdiff_c.hasFDerivAt.comp x' hmap).fderiv
  have hD_cont : Continuous D := by
    have heq : D = fun p ↦ (fderiv ℝ c p).comp (ContinuousLinearMap.inl ℝ E E) := funext hD_eq
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
      (ContinuousLinearMap.inl ℝ E E)).continuous.comp (hc_C1.continuous_fderiv one_ne_zero)
  let L : E →L[ℝ] ℝ := D (x, y) - D (x, z)
  have hL_ne : L ≠ 0 := by
    intro h0
    have heq : D (x, y) = D (x, z) := sub_eq_zero.mp h0
    exact hyz (htwist x heq)
  have hex_v₀ : ∃ v₀ : E, ‖v₀‖ = 1 / 2 ∧ L v₀ < 0 := by
    have hex_nz : ∃ u : E, L u ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hL_ne (ContinuousLinearMap.ext hall)
    obtain ⟨u, hu⟩ := hex_nz
    have hu_ne : u ≠ 0 := fun h ↦ hu (by simp [h])
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · refine ⟨((1 / 2) / ‖u‖) • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp [hu_pos.ne']
      · rw [map_smul, smul_eq_mul]
        exact mul_neg_of_pos_of_neg (by positivity) hlt
    · refine ⟨(-((1 / 2) / ‖u‖)) • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        field_simp [hu_pos.ne']
      · rw [map_smul, smul_eq_mul]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hgt
  obtain ⟨v₀, hv₀_norm, hv₀_neg⟩ := hex_v₀
  let δ : ℝ := -L v₀ / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hnhds_y : {p : E × E | ‖D p - D (x, y)‖ < δ / 4} ∈ 𝓝 (x, y) := by
    have hcont_norm : Continuous (fun p : E × E ↦ ‖D p - D (x, y)‖) :=
      (hD_cont.sub continuous_const).norm
    exact (isOpen_lt hcont_norm continuous_const).mem_nhds (by simp [hδ_pos])
  have hnhds_z : {p : E × E | ‖D p - D (x, z)‖ < δ / 4} ∈ 𝓝 (x, z) := by
    have hcont_norm : Continuous (fun p : E × E ↦ ‖D p - D (x, z)‖) :=
      (hD_cont.sub continuous_const).norm
    exact (isOpen_lt hcont_norm continuous_const).mem_nhds (by simp [hδ_pos])
  obtain ⟨ry, hry, hry_sub⟩ := Metric.mem_nhds_iff.mp hnhds_y
  obtain ⟨rz, hrz, hrz_sub⟩ := Metric.mem_nhds_iff.mp hnhds_z
  let r : ℝ := min ry rz
  have hr : 0 < r := lt_min hry hrz
  have hnhds_v : {v : E | L v < -δ} ∩ ball (0 : E) 1 ∈ 𝓝 v₀ := by
    refine Filter.inter_mem ?_ (isOpen_ball.mem_nhds ?_)
    · have hv₀_lt : L v₀ < -δ := by dsimp only [δ]; linarith
      exact (isOpen_lt L.continuous continuous_const).mem_nhds hv₀_lt
    · rw [mem_ball_zero_iff, hv₀_norm]; norm_num
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hnhds_v
  refine ⟨r / 2, half_pos hr, r, hr, fun xbar hxbar ↦ ?_⟩
  have hball_sub : ∀ s ∈ Ioo (0 : ℝ) (r / 2),
      ball (xbar + s • v₀) (s * ρ) ⊆ lmtcSet (fun p ↦ ENNReal.ofReal (c p)) s r xbar y z := by
    intro s ⟨hs0, hsr⟩ x' hx'
    let v : E := s⁻¹ • (x' - xbar)
    have hv_ball : v ∈ ball v₀ ρ := by
      rw [mem_ball, dist_eq_norm] at hx' ⊢
      have hsub : v - v₀ = s⁻¹ • (x' - (xbar + s • v₀)) := by
        dsimp only [v]
        rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hs0.ne']
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le)]
      have := mul_lt_mul_of_pos_left hx' (inv_pos.mpr hs0)
      rwa [← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul] at this
    obtain ⟨hLv, hv_lt1⟩ := hρ_sub hv_ball
    rw [mem_ball_zero_iff] at hv_lt1
    have hx'_eq : x' = xbar + s • v := by
      dsimp only [v]; rw [smul_inv_smul₀ hs0.ne']; abel
    refine ⟨?_, fun y' hy' z' hz' ↦ ?_⟩
    · rw [mem_ball, hx'_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs0.le]
      nlinarith
    · let g : ℝ → ℝ := fun t ↦ c (xbar + t • v, y') - c (xbar + t • v, z')
      have hg_deriv : ∀ t ∈ Icc (0 : ℝ) s,
          HasDerivAt g ((D (xbar + t • v, y') - D (xbar + t • v, z')) v) t := by
        intro t _
        have hline : HasDerivAt (fun u : ℝ ↦ xbar + u • v) v t := by
          simpa using ((hasDerivAt_id t).smul_const v).const_add xbar
        have hdiff_y :
            HasFDerivAt (fun u : E ↦ c (u, y')) (D (xbar + t • v, y')) (xbar + t • v) := by
          have hd : DifferentiableAt ℝ c (xbar + t • v, y') :=
            (hc_C1.differentiable one_ne_zero).differentiableAt
          have hmap : HasFDerivAt (fun u : E ↦ (u, y'))
              (ContinuousLinearMap.inl ℝ E E) (xbar + t • v) :=
            (hasFDerivAt_id (xbar + t • v)).prodMk (hasFDerivAt_const y' (xbar + t • v))
          have hcomp := hd.hasFDerivAt.comp (xbar + t • v) hmap
          rw [hD_eq (xbar + t • v, y')]
          exact hcomp
        have hdiff_z :
            HasFDerivAt (fun u : E ↦ c (u, z')) (D (xbar + t • v, z')) (xbar + t • v) := by
          have hd : DifferentiableAt ℝ c (xbar + t • v, z') :=
            (hc_C1.differentiable one_ne_zero).differentiableAt
          have hmap : HasFDerivAt (fun u : E ↦ (u, z'))
              (ContinuousLinearMap.inl ℝ E E) (xbar + t • v) :=
            (hasFDerivAt_id (xbar + t • v)).prodMk (hasFDerivAt_const z' (xbar + t • v))
          have hcomp := hd.hasFDerivAt.comp (xbar + t • v) hmap
          rw [hD_eq (xbar + t • v, z')]
          exact hcomp
        exact (hdiff_y.comp_hasDerivAt t hline).sub (hdiff_z.comp_hasDerivAt t hline)
      have hg_cont : ContinuousOn g (Icc (0 : ℝ) s) := fun t ht ↦
        (hg_deriv t ht).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g
        (fun t ↦ (D (xbar + t • v, y') - D (xbar + t • v, z')) v) hs0 hg_cont
        (fun t ht ↦ hg_deriv t (Ioo_subset_Icc_self ht))
      have hξ_ball : xbar + ξ • v ∈ ball x r := by
        rw [mem_ball] at hxbar ⊢
        calc dist (xbar + ξ • v) x ≤ dist (xbar + ξ • v) xbar + dist xbar x := dist_triangle _ _ _
          _ = ‖ξ • v‖ + dist xbar x := by rw [dist_eq_norm, add_sub_cancel_left]
          _ = ξ * ‖v‖ + dist xbar x := by rw [norm_smul, Real.norm_of_nonneg hξ_mem.1.le]
          _ < s * 1 + r / 2 := add_lt_add (mul_lt_mul' hξ_mem.2.le hv_lt1 (norm_nonneg v) hs0) hxbar
          _ < r := by linarith
      have hclose_y : ‖D (xbar + ξ • v, y') - D (x, y)‖ < δ / 4 := by
        apply hry_sub
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le (mem_ball.mp hξ_ball) (min_le_left _ _))
          (lt_of_lt_of_le (mem_ball.mp hy') (min_le_left _ _))
      have hclose_z : ‖D (xbar + ξ • v, z') - D (x, z)‖ < δ / 4 := by
        apply hrz_sub
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le (mem_ball.mp hξ_ball) (min_le_right _ _))
          (lt_of_lt_of_le (mem_ball.mp hz') (min_le_right _ _))
      have hclose : ‖(D (xbar + ξ • v, y') - D (xbar + ξ • v, z')) - L‖ < δ / 2 := by
        have hsplit : (D (xbar + ξ • v, y') - D (xbar + ξ • v, z')) - L =
            (D (xbar + ξ • v, y') - D (x, y)) - (D (xbar + ξ • v, z') - D (x, z)) := by
          dsimp only [L]; abel
        rw [hsplit]
        calc ‖(D (xbar + ξ • v, y') - D (x, y)) - (D (xbar + ξ • v, z') - D (x, z))‖
            ≤ ‖D (xbar + ξ • v, y') - D (x, y)‖ + ‖D (xbar + ξ • v, z') - D (x, z)‖ :=
              norm_sub_le _ _
          _ < δ / 4 + δ / 4 := add_lt_add hclose_y hclose_z
          _ = δ / 2 := by ring
      have hderiv_neg : (D (xbar + ξ • v, y') - D (xbar + ξ • v, z')) v < 0 := by
        have hdiff_bound :
            |(D (xbar + ξ • v, y') - D (xbar + ξ • v, z')) v - L v| ≤
              ‖(D (xbar + ξ • v, y') - D (xbar + ξ • v, z')) - L‖ * ‖v‖ := by
          simpa only [sub_apply, Real.norm_eq_abs] using
            ((D (xbar + ξ • v, y') - D (xbar + ξ • v, z')) - L).le_opNorm v
        have hlt_half : ‖(D (xbar + ξ • v, y') - D (xbar + ξ • v, z')) - L‖ * ‖v‖ < δ / 2 := by
          calc ‖(D (xbar + ξ • v, y') - D (xbar + ξ • v, z')) - L‖ * ‖v‖
              ≤ (δ / 2) * ‖v‖ := mul_le_mul_of_nonneg_right hclose.le (norm_nonneg v)
            _ < (δ / 2) * 1 := mul_lt_mul_of_pos_left hv_lt1 (half_pos hδ_pos)
            _ = δ / 2 := mul_one _
        have hle_abs := le_abs_self ((D (xbar + ξ • v, y') - D (xbar + ξ • v, z')) v - L v)
        have hLv' : L v < -δ := hLv
        linarith
      have hgs_lt : g s < g 0 := by
        have hslope_neg : (g s - g 0) / (s - 0) < 0 := hξ_eq ▸ hderiv_neg
        rw [sub_zero, div_lt_iff₀ hs0, zero_mul] at hslope_neg
        linarith
      have hineq : c (x', y') + c (xbar, z') < c (xbar, y') + c (x', z') := by
        dsimp only [g] at hgs_lt
        rw [zero_smul, add_zero, ← hx'_eq] at hgs_lt
        linarith
      rw [← ENNReal.ofReal_add (hc_nonneg _) (hc_nonneg _),
        ← ENNReal.ofReal_add (hc_nonneg _) (hc_nonneg _)]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (lt_of_le_of_lt (add_nonneg (hc_nonneg _) (hc_nonneg _)) hineq)).mpr hineq
  let d : ℕ := Module.finrank ℝ E
  have hratio_ge : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (ρ ^ d) ≤
        m (lmtcSet (fun p ↦ ENNReal.ofReal (c p)) s r xbar y z) / m (ball xbar s) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with s ⟨hs0, hsr⟩
    have hvol_sub : m (ball (xbar + s • v₀) (s * ρ)) ≤
        m (lmtcSet (fun p ↦ ENNReal.ofReal (c p)) s r xbar y z) :=
      measure_mono (hball_sub s ⟨hs0, hsr⟩)
    have hfin_s : m (ball xbar s) ≠ ∞ := (measure_ball_lt_top (μ := m)).ne
    have hpos_s : m (ball xbar s) ≠ 0 := (measure_ball_pos m xbar hs0).ne'
    have hvol1 : m (ball (xbar + s • v₀) (s * ρ)) =
        ENNReal.ofReal ((s * ρ) ^ d) * m (ball (0 : E) 1) := by
      exact Measure.addHaar_ball_of_pos m (xbar + s • v₀) (mul_pos hs0 hρ_pos)
    have hvol2 : m (ball xbar s) = ENNReal.ofReal (s ^ d) * m (ball (0 : E) 1) := by
      exact Measure.addHaar_ball_of_pos m xbar hs0
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos_s) (Or.inl hfin_s)]
    calc ENNReal.ofReal (ρ ^ d) * m (ball xbar s)
        = ENNReal.ofReal (ρ ^ d) * (ENNReal.ofReal (s ^ d) * m (ball (0 : E) 1)) := by
            rw [hvol2]
      _ = ENNReal.ofReal ((s * ρ) ^ d) * m (ball (0 : E) 1) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hρ_pos.le d), mul_comm (ρ ^ d),
              ← mul_pow]
      _ = m (ball (xbar + s • v₀) (s * ρ)) := hvol1.symm
      _ ≤ m (lmtcSet (fun p ↦ ENNReal.ofReal (c p)) s r xbar y z) := hvol_sub
  have hpos_const : (0 : ℝ≥0∞) < ENNReal.ofReal (ρ ^ d) :=
    ENNReal.ofReal_pos.mpr (pow_pos hρ_pos d)
  exact lt_of_lt_of_le hpos_const (le_liminf_of_le (by isBoundedDefault) hratio_ge)

/-- **Proposition `thm:PMTC(Diff) -> LMTC`**: On `EuclideanSpace ℝ (Fin n)` with Lebesgue measure,
if `c : ℝⁿ × ℝⁿ → ℝ` is continuously differentiable (`C¹`), nonnegative, and satisfies the
classical twist condition (`y ↦ fderiv ℝ (fun u ↦ c (u, y)) x₀` is injective for every `x₀`),
then the extended cost `ENNReal.ofReal ∘ c` satisfies `[LMTC]`. -/
theorem satisfiesLMTC_of_contDiff_twist {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hc_nonneg : ∀ p, 0 ≤ c p) (hc_C1 : ContDiff ℝ 1 c)
    (htwist : ∀ x₀ : EuclideanSpace ℝ (Fin n),
      Function.Injective (fun y ↦ fderiv ℝ (fun u ↦ c (u, y)) x₀)) :
    SatisfiesLMTC (volume : Measure (EuclideanSpace ℝ (Fin n))) (fun p ↦ ENNReal.ofReal (c p)) :=
  satisfiesLMTC_of_contDiff_twist_normed hc_nonneg hc_C1 htwist

end SmoothTwist

/-! ### 3. Pointwise Metric Twist Condition and Metric `[C1]` Regularity
(`def:PMTC(Met)`, `def:C1(Met)`, `thm:PMTC(Met) + C1(Met) = LMTC`) -/

section PMTCC1

variable {X : Type*} [PseudoMetricSpace X]

/-- **Definition `def:PMTC(Met)` (pointwise twist set)**: For an extended nonnegative cost
`c : X × X → ℝ≥0∞`, points `x, y, z : X`, radius `s : ℝ`, and tolerance `ε : ℝ`,
`E_s^ε(x | y, z) = {x' ∈ ball x s | c(x', y) + c(x, z) + ofReal(ε d(x', x)) < c(x, y) + c(x', z)}`
(which equals `{x' ∈ ball x s | c(x', y) + c(x, z) < c(x, y) + c(x', z) - ε * dist x' x}` for
`ε > 0` without `∞ - ε * d` subtraction issues). -/
@[expose]
def pmtcSet (c : X × X → ℝ≥0∞) (s ε : ℝ) (x y z : X) : Set X :=
  {x' ∈ ball x s |
    c (x', y) + c (x, z) + ENNReal.ofReal (ε * dist x' x) < c (x, y) + c (x', z)}

/-- Definitional unfolding of `pmtcSet`. -/
theorem pmtcSet_def (c : X × X → ℝ≥0∞) (s ε : ℝ) (x y z : X) :
    pmtcSet c s ε x y z =
      {x' ∈ ball x s |
        c (x', y) + c (x, z) + ENNReal.ofReal (ε * dist x' x) < c (x, y) + c (x', z)} := rfl

/-- Membership characterization of `pmtcSet`. -/
@[simp]
theorem mem_pmtcSet_iff {c : X × X → ℝ≥0∞} {s ε : ℝ} {x y z x' : X} :
    x' ∈ pmtcSet c s ε x y z ↔
      x' ∈ ball x s ∧
        c (x', y) + c (x, z) + ENNReal.ofReal (ε * dist x' x) < c (x, y) + c (x', z) := Iff.rfl

/-- **Definition `def:PMTC(Met)`**: An extended nonnegative cost `c : X × X → ℝ≥0∞` satisfies
the Pointwise Metric Twist Condition `[PMTC]` on `(X, d, m)` if for every triple `x, y, z : X` with
`y ≠ z`, there exists `ε > 0` such that
`0 < liminf_{s → 0⁺} m (pmtcSet c s ε x y z) / m (ball x s)`. -/
@[expose]
def SatisfiesPMTC [MeasurableSpace X] (m : Measure X) (c : X × X → ℝ≥0∞) : Prop :=
  ∀ x y z : X, y ≠ z →
    ∃ ε > (0 : ℝ),
      (0 : ℝ≥0∞) < liminf (fun s : ℝ ↦ m (pmtcSet c s ε x y z) / m (ball x s)) (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `SatisfiesPMTC`. -/
theorem satisfiesPMTC_def [MeasurableSpace X] (m : Measure X) (c : X × X → ℝ≥0∞) :
    SatisfiesPMTC m c =
      (∀ x y z : X, y ≠ z →
        ∃ ε > (0 : ℝ),
          (0 : ℝ≥0∞) <
            liminf (fun s : ℝ ↦ m (pmtcSet c s ε x y z) / m (ball x s)) (𝓝[>] (0 : ℝ))) := rfl

/-- **Definition `def:C1(Met)`**: On a metric measure space `(X, d, m)`, a nonnegative cost
`c : X × X → ℝ` satisfies metric `[C1]` regularity if:
1. For every `y, z : X` and `ε > 0`, the lower density function
   `x ↦ liminf_{s → 0⁺} m (pmtcSet (ENNReal.ofReal ∘ c) s ε x y z) / m (ball x s)` is continuous;
2. For every `x, y : X` and `ε > 0`, there exist `r₁, r₂, δ > 0` such that for all
   `xbar ∈ ball x r₁`, `ybar ∈ ball y r₂`, and `x' ∈ ball xbar δ`,
   `|(c(x', ybar) - c(xbar, ybar)) - (c(x', y) - c(xbar, y))| ≤ ε * dist x' xbar`.

Note: we use `≤ ε * dist x' xbar` (equivalently `< ε * dist x' xbar` for `x' ≠ xbar`; see
`README.md#formalization-notes` for the degenerate `x' = xbar` case of strict inequality in
Definition `def:C1(Met)`).
-/
@[expose]
def IsC1Cost [MeasurableSpace X] (m : Measure X) (c : X × X → ℝ) : Prop :=
  (∀ y z : X, ∀ ε > (0 : ℝ),
    Continuous (fun x : X ↦
      liminf (fun s : ℝ ↦
        m (pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε x y z) / m (ball x s))
        (𝓝[>] (0 : ℝ)))) ∧
  (∀ x y : X, ∀ ε > (0 : ℝ),
    ∃ r₁ > (0 : ℝ), ∃ r₂ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ xbar ∈ ball x r₁, ∀ ybar ∈ ball y r₂, ∀ x' ∈ ball xbar δ,
        |(c (x', ybar) - c (xbar, ybar)) - (c (x', y) - c (xbar, y))| ≤ ε * dist x' xbar)

/-- Definitional unfolding of `IsC1Cost`. -/
theorem isC1Cost_def [MeasurableSpace X] (m : Measure X) (c : X × X → ℝ) :
    IsC1Cost m c =
      ((∀ y z : X, ∀ ε > (0 : ℝ),
        Continuous (fun x : X ↦
          liminf (fun s : ℝ ↦
            m (pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε x y z) / m (ball x s))
            (𝓝[>] (0 : ℝ)))) ∧
      (∀ x y : X, ∀ ε > (0 : ℝ),
        ∃ r₁ > (0 : ℝ), ∃ r₂ > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ xbar ∈ ball x r₁, ∀ ybar ∈ ball y r₂, ∀ x' ∈ ball xbar δ,
            |(c (x', ybar) - c (xbar, ybar)) - (c (x', y) - c (xbar, y))| ≤
              ε * dist x' xbar)) := rfl

/-- **Proposition `thm:PMTC(Met) + C1(Met) = LMTC`**: On any metric measure space `(X, d, m)`, if a
nonnegative cost `c : X × X → ℝ` satisfies `[PMTC]` (via `ENNReal.ofReal ∘ c`) and `[C1]`, then
`ENNReal.ofReal ∘ c` satisfies `[LMTC]`. -/
theorem satisfiesLMTC_of_pmtc_c1 [MeasurableSpace X] {m : Measure X} {c : X × X → ℝ}
    (hc_nonneg : ∀ p, 0 ≤ c p)
    (hpmtc : SatisfiesPMTC m (fun p ↦ ENNReal.ofReal (c p))) (hc1 : IsC1Cost m c) :
    SatisfiesLMTC m (fun p ↦ ENNReal.ofReal (c p)) := by
  intro x y z hyz
  obtain ⟨ε, hε, hpos⟩ := hpmtc x y z hyz
  have hcont := hc1.1 y z ε hε
  have hnhds : {xbar : X | (0 : ℝ≥0∞) <
      liminf (fun s : ℝ ↦
        m (pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε xbar y z) / m (ball xbar s))
        (𝓝[>] (0 : ℝ))} ∈ 𝓝 x :=
    (isOpen_lt continuous_const hcont).mem_nhds hpos
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨r₁₁, hr₁₁, r₁₂, hr₁₂, δ₁, hδ₁, hc1_y⟩ := hc1.2 x y (ε / 3) (by positivity)
  obtain ⟨r₂₁, hr₂₁, r₂₂, hr₂₂, δ₂, hδ₂, hc1_z⟩ := hc1.2 x z (ε / 3) (by positivity)
  let r₁ : ℝ := min r₁₁ (min r₂₁ r₀)
  let r₂ : ℝ := min r₁₂ r₂₂
  let δ : ℝ := min δ₁ δ₂
  have hr₁ : 0 < r₁ := lt_min hr₁₁ (lt_min hr₂₁ hr₀)
  have hr₂ : 0 < r₂ := lt_min hr₁₂ hr₂₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨r₁, hr₁, r₂, hr₂, fun xbar hxbar ↦ ?_⟩
  have hxbar₀ : xbar ∈ ball x r₀ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hxbar
  have hxbar₁ : xbar ∈ ball x r₁₁ := ball_subset_ball (min_le_left _ _) hxbar
  have hxbar₂ : xbar ∈ ball x r₂₁ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hxbar
  have hpos_xbar : (0 : ℝ≥0∞) <
      liminf (fun s : ℝ ↦
        m (pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε xbar y z) / m (ball xbar s))
        (𝓝[>] (0 : ℝ)) :=
    hr₀_sub hxbar₀
  -- For all `s ∈ (0, δ)`, `pmtcSet (ENNReal.ofReal ∘ c) s ε xbar y z ⊆ lmtcSet ...`.
  have hsub_ev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      m (pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε xbar y z) / m (ball xbar s) ≤
        m (lmtcSet (fun p ↦ ENNReal.ofReal (c p)) s r₂ xbar y z) / m (ball xbar s) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with s ⟨_, hsδ⟩
    have hsub : pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε xbar y z ⊆
        lmtcSet (fun p ↦ ENNReal.ofReal (c p)) s r₂ xbar y z := by
      intro x' hx'
      rw [mem_pmtcSet_iff] at hx'
      obtain ⟨hx's, hx'ineq⟩ := hx'
      have hdist_nn : 0 ≤ dist x' xbar := dist_nonneg
      have hε_dist_nn : 0 ≤ ε * dist x' xbar := mul_nonneg hε.le hdist_nn
      rw [← ENNReal.ofReal_add (hc_nonneg _) (hc_nonneg _),
        ← ENNReal.ofReal_add (add_nonneg (hc_nonneg _) (hc_nonneg _)) hε_dist_nn,
        ← ENNReal.ofReal_add (hc_nonneg _) (hc_nonneg _)] at hx'ineq
      have hx'real : c (x', y) + c (xbar, z) + ε * dist x' xbar < c (xbar, y) + c (x', z) := by
        by_contra hle
        push Not at hle
        exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hx'ineq
      refine ⟨hx's, fun y' hy' z' hz' ↦ ?_⟩
      have hx'δ₁ : x' ∈ ball xbar δ₁ :=
        ball_subset_ball (hsδ.le.trans (min_le_left _ _)) hx's
      have hx'δ₂ : x' ∈ ball xbar δ₂ :=
        ball_subset_ball (hsδ.le.trans (min_le_right _ _)) hx's
      have hy'₁ : y' ∈ ball y r₁₂ := ball_subset_ball (min_le_left _ _) hy'
      have hz'₂ : z' ∈ ball z r₂₂ := ball_subset_ball (min_le_right _ _) hz'
      have hby := (abs_le.mp (hc1_y xbar hxbar₁ y' hy'₁ x' hx'δ₁)).2
      have hbz := (abs_le.mp (hc1_z xbar hxbar₂ z' hz'₂ x' hx'δ₂)).1
      have hstrict : c (x', y') + c (xbar, z') < c (xbar, y') + c (x', z') := by
        have hdecomp :
            (c (x', y') + c (xbar, z')) - (c (xbar, y') + c (x', z')) =
              ((c (x', y') - c (xbar, y')) - (c (x', y) - c (xbar, y))) -
              ((c (x', z') - c (xbar, z')) - (c (x', z) - c (xbar, z))) +
              ((c (x', y) + c (xbar, z)) - (c (xbar, y) + c (x', z))) := by ring
        nlinarith
      rw [← ENNReal.ofReal_add (hc_nonneg _) (hc_nonneg _),
        ← ENNReal.ofReal_add (hc_nonneg _) (hc_nonneg _)]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (lt_of_le_of_lt (add_nonneg (hc_nonneg _) (hc_nonneg _)) hstrict)).mpr hstrict
    exact ENNReal.div_le_div_right (measure_mono hsub) _
  exact lt_of_lt_of_le hpos_xbar (liminf_le_liminf hsub_ev)

end PMTCC1

/-! ### 4. `[LMTC]` Implies Existence and Uniqueness of Optimal Transport Maps
(`thm: LMTC -> !OTM`, `thm:main1`) -/

section MainTheorem1

variable {X : Type*} [MetricSpace X] [ProperSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Core determinism theorem under `[LMTC]`**: on a proper Polish metric space with a locally
finite locally doubling Borel measure `m`, if `c : X × X → ℝ≥0∞` is lower semicontinuous and
satisfies `[LMTC]`, then every optimal coupling `π` of finite cost between probability measures
`μ, ν` with `μ ≪ m` is induced by a transport map. -/
theorem isInducedByMap_of_isOptimalCoupling_of_lmtc
    {m : Measure X} [IsLocallyFiniteMeasure m] (hm : IsLocallyDoublingMeasure m)
    {c : X × X → ℝ≥0∞} (hc_lsc : LowerSemicontinuous c) (hlmtc : SatisfiesLMTC m c)
    {μ ν : Measure X} [IsProbabilityMeasure μ] (hμm : μ ≪ m)
    {π : Measure (X × X)} (hπ : IsOptimalCoupling c π μ ν) (hfin : transportCost c μ ν ≠ ∞) :
    IsInducedByMap π μ := by
  have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  have : Nonempty X := by
    by_contra h
    have : IsEmpty X := not_nonempty_iff.mp h
    have h0 : μ univ = 0 := by simp [eq_empty_of_isEmpty (univ : Set X)]
    exact one_ne_zero (measure_univ (μ := μ) ▸ h0)
  by_contra hnot
  obtain ⟨x₀⟩ := ‹Nonempty X›
  -- Step 1: Restrict `π` to a compact product `closedBall x₀ R ×ˢ closedBall x₀ R` using
  -- Lemma `lem:RestrictOptimal`.
  obtain ⟨R, hR_pos, hπS_pos, hnot_hat⟩ :=
    exists_restrict_closedBall_not_isInducedByMap hπ.toIsCoupling hnot x₀
  set S : Set (X × X) := closedBall x₀ R ×ˢ closedBall x₀ R
  set π' : Measure (X × X) := (π S)⁻¹ • (π.restrict S)
  obtain ⟨hπ'_prob, hfst_prob, hsnd_prob, hμ'_ac_μ, hπ'_opt, hπ'_fin⟩ :=
    isOptimalCoupling_restrict_closedBall hπ hfin x₀ R hπS_pos
  have hμ'_ac_m : π'.fst ≪ m := hμ'_ac_μ.trans hμm
  -- Step 2: By Proposition `prop:cmonotonicity`, `π'` is concentrated on a measurable
  -- `c`-cyclically monotone set `Γ₀`, and hence on `Γ := Γ₀ ∩ S`.
  obtain ⟨Γ₀, hΓ₀_meas, hΓ₀_cm, hΓ₀_ae⟩ :=
    hπ'_opt.exists_isCyclicallyMonotone_of_lowerSemicontinuous hc_lsc hπ'_fin
  have hS_meas : MeasurableSet S :=
    isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
  set Γ : Set (X × X) := Γ₀ ∩ S
  have hΓ_meas : MeasurableSet Γ := hΓ₀_meas.inter hS_meas
  have hΓ_cm : IsCyclicallyMonotone c Γ := hΓ₀_cm.mono inter_subset_left
  have hΓ_ae : π' Γᶜ = 0 := by
    rw [compl_inter]
    refine measure_union_null hΓ₀_ae ?_
    dsimp only [π']
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hS_meas.compl, compl_inter_self,
      measure_empty, mul_zero]
  -- Disintegrate `π' = π'.fst ⊗ₘ π'.condKernel`: for `π'.fst`-a.e. `x`,
  -- `π'.condKernel x (Prod.mk x ⁻¹' Γ) = 1`.
  have hdis_Γ : ∀ᵐ x ∂π'.fst, π'.condKernel x (Prod.mk x ⁻¹' Γ)ᶜ = 0 := by
    have hcomp := hπ'_opt.toIsCoupling.compProd_condKernel
    have hzero : (π'.fst ⊗ₘ π'.condKernel) Γᶜ = 0 := by rwa [hcomp]
    rw [Measure.compProd_apply hΓ_meas.compl] at hzero
    have hmeas : Measurable (fun x : X ↦ π'.condKernel x (Prod.mk x ⁻¹' Γᶜ)) :=
      Kernel.measurable_kernel_prodMk_left hΓ_meas.compl
    exact (lintegral_eq_zero_iff hmeas).mp hzero
  -- Step 3: By Lemma `lem:NotConcDiag`, `η := diagProdMeasure π' π'.fst` has `(y, z) ∈ η.support`
  -- with `y ≠ z`.
  obtain ⟨y, z, hyz, hyz_supp⟩ :=
    exists_ne_mem_support_diagProdMeasure_of_not_induced hπ'_opt.toIsCoupling hnot_hat
  let E : ℝ → Set X := fun r ↦
    {x : X | 0 < π'.condKernel x (ball y r ∩ (Prod.mk x ⁻¹' Γ)) ∧
      0 < π'.condKernel x (ball z r ∩ (Prod.mk x ⁻¹' Γ))}
  have hE_mono : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → E r₁ ⊆ E r₂ := fun hr x ⟨h1, h2⟩ ↦
    ⟨lt_of_lt_of_le h1 (measure_mono (inter_subset_inter_left _ (ball_subset_ball hr))),
     lt_of_lt_of_le h2 (measure_mono (inter_subset_inter_left _ (ball_subset_ball hr)))⟩
  have hE_sub_ball : ∀ r : ℝ, E r ⊆ closedBall x₀ R := fun r x ⟨h1, _⟩ ↦ by
    have hne : (ball y r ∩ (Prod.mk x ⁻¹' Γ)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at h1
    obtain ⟨w, _, hwΓ⟩ := hne
    exact hwΓ.2.1
  have hE_pos_m : ∀ r > (0 : ℝ), 0 < m (E r) := by
    intro r hr
    have hη_pos : 0 < diagProdMeasure π' π'.fst (ball y r ×ˢ ball z r) :=
      (Measure.mem_support_iff_forall (y, z)).mp hyz_supp _
        ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr, mem_ball_self hr⟩)
    rw [diagProdMeasure_prod π' π'.fst isOpen_ball.measurableSet isOpen_ball.measurableSet]
      at hη_pos
    have hμ'_pos : 0 < π'.fst (E r) := by
      by_contra h0
      have h0' : π'.fst (E r) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      have hae_notE : ∀ᵐ x ∂π'.fst, x ∉ E r := by
        rw [ae_iff]; simpa using h0'
      have hae_zero : ∀ᵐ x ∂π'.fst,
          π'.condKernel x (ball y r) * π'.condKernel x (ball z r) = 0 := by
        filter_upwards [hae_notE, hdis_Γ] with x hx_notE hx_Γ
        have heq_y : π'.condKernel x (ball y r) =
            π'.condKernel x (ball y r ∩ (Prod.mk x ⁻¹' Γ)) := by
          refine le_antisymm ?_ (measure_mono inter_subset_left)
          calc π'.condKernel x (ball y r)
              ≤ π'.condKernel x (ball y r ∩ (Prod.mk x ⁻¹' Γ)) +
                  π'.condKernel x (Prod.mk x ⁻¹' Γ)ᶜ := by
                refine (measure_mono fun w hw ↦ ?_).trans (measure_union_le _ _)
                by_cases hΓw : (x, w) ∈ Γ
                · exact Or.inl ⟨hw, hΓw⟩
                · exact Or.inr hΓw
            _ = π'.condKernel x (ball y r ∩ (Prod.mk x ⁻¹' Γ)) := by rw [hx_Γ, add_zero]
        have heq_z : π'.condKernel x (ball z r) =
            π'.condKernel x (ball z r ∩ (Prod.mk x ⁻¹' Γ)) := by
          refine le_antisymm ?_ (measure_mono inter_subset_left)
          calc π'.condKernel x (ball z r)
              ≤ π'.condKernel x (ball z r ∩ (Prod.mk x ⁻¹' Γ)) +
                  π'.condKernel x (Prod.mk x ⁻¹' Γ)ᶜ := by
                refine (measure_mono fun w hw ↦ ?_).trans (measure_union_le _ _)
                by_cases hΓw : (x, w) ∈ Γ
                · exact Or.inl ⟨hw, hΓw⟩
                · exact Or.inr hΓw
            _ = π'.condKernel x (ball z r ∩ (Prod.mk x ⁻¹' Γ)) := by rw [hx_Γ, add_zero]
        rw [heq_y, heq_z]
        simp only [E, mem_ofPred_eq, not_and_or, not_lt, nonpos_iff_eq_zero] at hx_notE
        rcases hx_notE with h | h <;> simp [h]
      have hint0 : ∫⁻ x, π'.condKernel x (ball y r) * π'.condKernel x (ball z r) ∂π'.fst = 0 :=
        lintegral_eq_zero_iff' (by
          exact ((Kernel.measurable_coe _ isOpen_ball.measurableSet).mul
            (Kernel.measurable_coe _ isOpen_ball.measurableSet)).aemeasurable) |>.mpr hae_zero
      exact hη_pos.ne' hint0
    by_contra hm0
    have hm0' : m (E r) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hm0)
    exact hμ'_pos.ne' (hμ'_ac_m hm0')
  -- Step 4: For each `n : ℕ`, choose an `m`-density point `x_n ∈ E (1 / (n + 1))`.
  have hex_dens : ∀ n : ℕ, ∃ xn ∈ E (1 / (n + 1 : ℝ)),
      Tendsto (fun s : ℝ ↦ m (E (1 / (n + 1 : ℝ)) ∩ ball xn s) / m (ball xn s))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := fun n ↦
    exists_openBall_density_point hm (hE_pos_m (1 / (n + 1 : ℝ)) (by positivity))
  choose seq hseq_mem hseq_dens using hex_dens
  -- Extract a convergent subsequence `seq (φ k) → x` inside the compact ball `closedBall x₀ R`.
  have hcomp : IsCompact (closedBall x₀ R) := isCompact_closedBall x₀ R
  obtain ⟨x, -, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq fun n ↦ hE_sub_ball _ (hseq_mem n)
  -- Step 5: Apply `[LMTC]` at `(x, y, z)`.
  obtain ⟨r₁, hr₁, r₂, hr₂, hlmtc_x⟩ := hlmtc x y z hyz
  have h_ev_ball : ∀ᶠ k : ℕ in atTop, seq (φ k) ∈ ball x r₁ :=
    hφ_tend.eventually (isOpen_ball.mem_nhds (mem_ball_self hr₁))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r₂)
  have h_ev_large : ∀ᶠ k : ℕ in atTop, N ≤ φ k :=
    hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop N)
  obtain ⟨k, hk_ball, hk_N⟩ := (h_ev_ball.and h_ev_large).exists
  set xbar : X := seq (φ k)
  have hinv_le : 1 / ((φ k : ℝ) + 1) ≤ r₂ := by
    have hpos_d : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos_d]
    have h1 : 1 / r₂ < (N : ℝ) := hN
    have h2 : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk_N
    have := (div_lt_iff₀ hr₂).mp (lt_of_lt_of_le h1 h2)
    linarith
  have hxbar_Er₂ : xbar ∈ E r₂ := hE_mono hinv_le (hseq_mem (φ k))
  -- `xbar` is an `m`-density point of `E r₂` since `E (1 / (φ k + 1)) ⊆ E r₂`.
  have hxbar_dens : Tendsto (fun s : ℝ ↦ m (E r₂ ∩ ball xbar s) / m (ball xbar s))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hseq_dens (φ k)) tendsto_const_nhds ?_ ?_
    · exact Eventually.of_forall fun s ↦
        ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _ (hE_mono hinv_le))) _
    · exact Eventually.of_forall fun s ↦
        ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_right)
  have hlim_pos : (0 : ℝ≥0∞) <
      liminf (fun s : ℝ ↦ m (lmtcSet c s r₂ xbar y z) / m (ball xbar s)) (𝓝[>] (0 : ℝ)) :=
    hlmtc_x xbar hk_ball
  obtain ⟨δ, hδ0, hδ_lt⟩ := exists_between (lt_min hlim_pos (zero_lt_one : (0 : ℝ≥0∞) < 1))
  have hδ_lt_lim : δ < liminf (fun s : ℝ ↦ m (lmtcSet c s r₂ xbar y z) / m (ball xbar s))
      (𝓝[>] (0 : ℝ)) := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_lt_one : δ < 1 := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  have h_ev_lmtc : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      δ < m (lmtcSet c s r₂ xbar y z) / m (ball xbar s) :=
    eventually_lt_of_lt_liminf hδ_lt_lim
  have h_ev_dens : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      1 - δ < m (E r₂ ∩ ball xbar s) / m (ball xbar s) := by
    have hlt1 : 1 - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ0.ne'
    exact hxbar_dens.eventually (Ioi_mem_nhds hlt1)
  obtain ⟨U, hxbarU, hU_open, hU_fin⟩ := m.exists_isOpen_measure_lt_top xbar
  obtain ⟨rU, hrU, hballU⟩ := Metric.isOpen_iff.mp hU_open xbar hxbarU
  have h_ev_fin : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), m (ball xbar s) < ∞ := by
    filter_upwards [Ioo_mem_nhdsGT hrU] with s ⟨_, hsU⟩
    exact lt_of_le_of_lt (measure_mono ((ball_subset_ball hsU.le).trans hballU)) hU_fin
  obtain ⟨s, hs_lmtc, hs_dens, hs_fin⟩ := (h_ev_lmtc.and (h_ev_dens.and h_ev_fin)).exists
  have hs_pos : 0 < m (ball xbar s) := by
    by_contra h0
    have h0' : m (ball xbar s) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hsub_ball : lmtcSet c s r₂ xbar y z ⊆ ball xbar s := fun _ h ↦ h.1
    have hsub0 : m (lmtcSet c s r₂ xbar y z) = 0 :=
      le_antisymm ((measure_mono hsub_ball).trans h0'.le) zero_le
    simp [h0', hsub0] at hs_lmtc
  -- Step 6: Therefore `lmtcSet c s r₂ xbar y z ∩ E r₂` is nonempty.
  have hne_inter : (lmtcSet c s r₂ xbar y z ∩ E r₂).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hEr₂_meas : MeasurableSet (E r₂) := by
      have hmeas_y : Measurable (fun x : X ↦ π'.condKernel x (ball y r₂ ∩ (Prod.mk x ⁻¹' Γ))) := by
        have hset : MeasurableSet ((univ ×ˢ ball y r₂) ∩ Γ) :=
          (MeasurableSet.univ.prod isOpen_ball.measurableSet).inter hΓ_meas
        have hsec : ∀ x : X, Prod.mk x ⁻¹' ((univ ×ˢ ball y r₂) ∩ Γ) =
            ball y r₂ ∩ (Prod.mk x ⁻¹' Γ) := fun x ↦ by
          ext w; simp
        simpa only [hsec] using Kernel.measurable_kernel_prodMk_left (κ := π'.condKernel) hset
      have hmeas_z : Measurable (fun x : X ↦ π'.condKernel x (ball z r₂ ∩ (Prod.mk x ⁻¹' Γ))) := by
        have hset : MeasurableSet ((univ ×ˢ ball z r₂) ∩ Γ) :=
          (MeasurableSet.univ.prod isOpen_ball.measurableSet).inter hΓ_meas
        have hsec : ∀ x : X, Prod.mk x ⁻¹' ((univ ×ˢ ball z r₂) ∩ Γ) =
            ball z r₂ ∩ (Prod.mk x ⁻¹' Γ) := fun x ↦ by
          ext w; simp
        simpa only [hsec] using Kernel.measurable_kernel_prodMk_left (κ := π'.condKernel) hset
      exact (measurableSet_lt measurable_const hmeas_y).inter
        (measurableSet_lt measurable_const hmeas_z)
    have hsum_le : m (lmtcSet c s r₂ xbar y z) + m (E r₂ ∩ ball xbar s) ≤ m (ball xbar s) := by
      have hpart := measure_inter_add_sdiff (μ := m) (ball xbar s) hEr₂_meas
      have h1 : m (lmtcSet c s r₂ xbar y z) ≤ m (ball xbar s \ E r₂) :=
        measure_mono fun w hw ↦ ⟨hw.1, fun hwE ↦ by
          have : w ∈ lmtcSet c s r₂ xbar y z ∩ E r₂ := ⟨hw, hwE⟩
          rw [hemp] at this; exact this⟩
      rw [inter_comm (ball xbar s) (E r₂)] at hpart
      calc m (lmtcSet c s r₂ xbar y z) + m (E r₂ ∩ ball xbar s)
          ≤ m (ball xbar s \ E r₂) + m (E r₂ ∩ ball xbar s) := add_le_add_left h1 _
        _ = m (E r₂ ∩ ball xbar s) + m (ball xbar s \ E r₂) := add_comm _ _
        _ = m (ball xbar s) := hpart
    have hsum_div :
        m (lmtcSet c s r₂ xbar y z) / m (ball xbar s) +
          m (E r₂ ∩ ball xbar s) / m (ball xbar s) ≤ 1 := by
      rw [← ENNReal.add_div, ENNReal.div_le_iff hs_pos.ne' hs_fin.ne, one_mul]
      exact hsum_le
    have hgt1 : (1 : ℝ≥0∞) <
        m (lmtcSet c s r₂ xbar y z) / m (ball xbar s) +
          m (E r₂ ∩ ball xbar s) / m (ball xbar s) := by
      calc (1 : ℝ≥0∞) = δ + (1 - δ) := (add_tsub_cancel_of_le hδ_lt_one.le).symm
        _ < m (lmtcSet c s r₂ xbar y z) / m (ball xbar s) +
              m (E r₂ ∩ ball xbar s) / m (ball xbar s) :=
            ENNReal.add_lt_add hs_lmtc hs_dens
    exact not_lt_of_ge hsum_div hgt1
  obtain ⟨xtilde, hxtilde_lmtc, hxtilde_Er₂⟩ := hne_inter
  have hne_y : (ball y r₂ ∩ (Prod.mk xbar ⁻¹' Γ)).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have := hxbar_Er₂.1; simp [hemp] at this
  have hne_z : (ball z r₂ ∩ (Prod.mk xtilde ⁻¹' Γ)).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have := hxtilde_Er₂.2; simp [hemp] at this
  obtain ⟨ybar, hybar_ball, hybar_Γ⟩ := hne_y
  obtain ⟨zbar, hzbar_ball, hzbar_Γ⟩ := hne_z
  have hlt := hxtilde_lmtc.2 ybar hybar_ball zbar hzbar_ball
  have hcm2 := hΓ_cm.add_le_add_swap hybar_Γ hzbar_Γ
  exact not_lt_of_ge hcm2 (by rwa [add_comm (c (xtilde, ybar)) (c (xbar, zbar))] at hlt)

/-- **Theorem `thm: LMTC -> !OTM` (locally doubling version)**: on a proper Polish metric space
`(X, d)` with a locally finite locally doubling Borel measure `m`, for every lower semicontinuous
cost `c : X × X → ℝ≥0∞` satisfying `[LMTC]` and every pair of probability measures `μ, ν` with
`μ ≪ m` and `HasOptimalTransportPlan c μ ν`, there exists a unique optimal transport plan
`π ∈ OptPlans(μ, ν)` and a `μ`-a.e. unique optimal transport map `T` solving both the Kantorovich
and Monge problems. -/
theorem exists_unique_optimalPlan_and_map_of_lmtc
    {m : Measure X} [IsLocallyFiniteMeasure m] (hm : IsLocallyDoublingMeasure m)
    {c : X × X → ℝ≥0∞} (hc_lsc : LowerSemicontinuous c) (hlmtc : SatisfiesLMTC m c)
    {μ ν : Measure X} [IsProbabilityMeasure μ]
    (hμm : μ ≪ m) (hopt : HasOptimalTransportPlan c μ ν) :
    (∃! π : Measure (X × X), IsOptimalCoupling c π μ ν) ∧
      ∃ T : X → X, IsKantorovichOptimalTransportMap c μ ν T ∧
        IsMongeMinimizer c μ ν T ∧
        (∀ π, IsOptimalCoupling c π μ ν → π = graphPlan T μ) ∧
        (∀ S : X → X, IsMongeMinimizer c μ ν S → S =ᵐ[μ] T) :=
  unique_optimalCoupling_and_mongeMap_of_all_induced hc_lsc.measurable hopt fun _ hπ ↦
    isInducedByMap_of_isOptimalCoupling_of_lmtc hm hc_lsc hlmtc hμm hπ hopt.1

/-- **Theorem `thm:main1` / Theorem `thm: LMTC -> !OTM` (globally doubling version)**:
specialization to a globally doubling locally finite Borel reference measure `m`. -/
theorem exists_unique_optimalPlan_and_map_of_lmtc_doubling
    {m : Measure X} [IsLocallyFiniteMeasure m] [IsDoublingMeasure m]
    {c : X × X → ℝ≥0∞} (hc_lsc : LowerSemicontinuous c) (hlmtc : SatisfiesLMTC m c)
    {μ ν : Measure X} [IsProbabilityMeasure μ]
    (hμm : μ ≪ m) (hopt : HasOptimalTransportPlan c μ ν) :
    (∃! π : Measure (X × X), IsOptimalCoupling c π μ ν) ∧
      ∃ T : X → X, IsKantorovichOptimalTransportMap c μ ν T ∧
        IsMongeMinimizer c μ ν T ∧
        (∀ π, IsOptimalCoupling c π μ ν → π = graphPlan T μ) ∧
        (∀ S : X → X, IsMongeMinimizer c μ ν S → S =ᵐ[μ] T) :=
  exists_unique_optimalPlan_and_map_of_lmtc (IsDoublingMeasure.isLocallyDoublingMeasure m)
    hc_lsc hlmtc hμm hopt

end MainTheorem1

end Papers.arxiv_2410_22567
