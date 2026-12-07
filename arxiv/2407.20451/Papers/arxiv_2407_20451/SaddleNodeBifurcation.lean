module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah K. Wyse, Eric Foxall, "Opinion
   response functions are key to understanding tipping of social conventions", arXiv:2407.20451
   (v3), https://arxiv.org/abs/2407.20451v3, DOI: https://doi.org/10.1088/1742-5468/ad86b6.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2407_20451.Model
public import Papers.arxiv_2407_20451.ResponseFunctionProperties

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Set.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Saddle-Node Bifurcation and Critical Tipping Thresholds

Proof of the general saddle-node bifurcation theorem for sigmoid opinion response functions,
definition and classification of the critical tipping threshold `C_M^*(M)`, odd-even threshold
doubling `C_M^*(2k) = C_M^*(2k - 1)`, large-memory convergence `lim_{M → ∞} C_M^*(M) = 1 / 2`,
exact `M = 3` threshold `C_M^*(3) = 1 / 9`, and counterexamples for endpoint statements in
Appendix C of Wyse and Foxall (`arXiv:2407.20451v3`).

## Main declarations

- `saddle_node_bifurcation`: Theorem C.1, proving existence and uniqueness of
  the critical threshold `C_M^* ∈ (0, 1 / 2)` and critical fixed point `r^* ∈ (0, 1 / 2)`, exact
  fixed-point counts on `[0, 1 / 2]`, and monotonicity, continuity, left limits, and `C^1`
  regularity with explicit derivatives on `[0, C_M^*)` for the two branches `r_-, r_+`.
- `criticalThreshold`: Canonical critical committed-minority threshold `C_M^*(M)`.
- `criticalThreshold_one`, `criticalThreshold_two`, `criticalThreshold_mem_Ioo`: Trivial thresholds
  `C_M^*(1) = C_M^*(2) = 0` and nontrivial threshold `C_M^*(M) ∈ (0, 1 / 2)` for `M ≥ 3`.
- `orfFixedPoints_classification_of_three_le`, `ode_equilibria_simplex_classification`,
  `modM2_saddle_node_bifurcation`: Global fixed-point and ODE equilibrium classification on the
  mass simplex (`Section 3.3`, `Appendix B`).
- `criticalThreshold_even_eq_pred`: Threshold doubling `C_M^*(M) = C_M^*(M - 1)` for even `M ≥ 2`.
- `tendsto_criticalThreshold_one_half`: Asymptotic convergence `lim_{M → ∞} C_M^*(M) = 1 / 2`.
- `criticalThreshold_three_eq`, `errata_M3_critical_limit_ne_threshold`,
  `errata_M3_branch_not_differentiable_at_threshold`: Exact `M = 3` threshold `1 / 9` and
  verification that `r^*(3) = 1 / 4 ≠ C_M^*(3)` and that the lower branch is not differentiable
  at `C_M^*(3) = 1 / 9`.

## Source correspondence

- `main.tex` Section 3.1 (`Sect:ABM_Results`), Section 3.3
  (`Sect:OpResp_Results`), Appendix B, and Appendix C
  (`Theorem C.1`).

## Formalization Notes

In `main.tex` Appendix C (`Theorem C.1`), the
final sentence states that `r_-, r_+` are `C^1` on the closed interval `[0, C_M^*]` and converge to
`Ψ(C_M^*)` (and `r ≠ C_M^*` in the proof); the branches are `C^1` on `[0, C_M^*)` and continuous on
`[0, C_M^*]` with limit `r^* = Ψ_{C_M^*}(r^*)`. For `M = 3`, `C_M^*(3) = 1 / 9` and `r^*(3) = 1 / 4`
(`errata_M3_critical_limit_ne_threshold`, `errata_M3_branch_not_differentiable_at_threshold`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_20451

open Filter Topology

/-! ### Helper Lemmas for One-Dimensional Monotone and Antitone Inverses -/

private lemma strictMonoOn_invFunOn_props {f : ℝ → ℝ} {x₀ x₁ a b : ℝ}
    (hf : StrictMonoOn f (Set.Icc x₀ x₁)) (him : f '' Set.Icc x₀ x₁ = Set.Icc a b) :
    let inv := Function.invFunOn f (Set.Icc x₀ x₁)
    (∀ y ∈ Set.Icc a b, inv y ∈ Set.Icc x₀ x₁ ∧ f (inv y) = y) ∧
      StrictMonoOn inv (Set.Icc a b) ∧
      ContinuousOn inv (Set.Icc a b) := by
  intro inv
  have hex : ∀ y ∈ Set.Icc a b, ∃ x ∈ Set.Icc x₀ x₁, f x = y := by
    intro y hy; rw [← him] at hy; exact hy
  have hmem : ∀ y ∈ Set.Icc a b, inv y ∈ Set.Icc x₀ x₁ :=
    fun y hy ↦ Function.invFunOn_mem (hex y hy)
  have hright : ∀ y ∈ Set.Icc a b, f (inv y) = y :=
    fun y hy ↦ Function.invFunOn_eq (hex y hy)
  have hmono : StrictMonoOn inv (Set.Icc a b) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    by_contra hle; push Not at hle
    have hfle := hf.monotoneOn (hmem y₂ hy₂) (hmem y₁ hy₁) hle
    rw [hright y₂ hy₂, hright y₁ hy₁] at hfle; linarith
  have hcont : ContinuousOn inv (Set.Icc a b) := by
    intro y hy
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hx₀y : x₀ ≤ inv y := (hmem y hy).1
    have hyx₁ : inv y ≤ x₁ := (hmem y hy).2
    have hlow : ∃ δ₁ > 0, ∀ z ∈ Set.Icc a b, y - δ₁ < z → inv y - ε < inv z := by
      rcases eq_or_lt_of_le hx₀y with heq | hlt
      · exact ⟨1, zero_lt_one, fun z hz _ ↦ by linarith [(hmem z hz).1]⟩
      · let u₁ : ℝ := max x₀ (inv y - ε / 2)
        have hu₁_mem : u₁ ∈ Set.Icc x₀ x₁ :=
          ⟨le_max_left _ _, max_le (le_trans hx₀y hyx₁) (by linarith)⟩
        have hfu₁ : f u₁ < y := by
          rw [← hright y hy]; exact hf hu₁_mem (hmem y hy) (max_lt hlt (by linarith))
        refine ⟨y - f u₁, sub_pos.mpr hfu₁, fun z hz hzy ↦ ?_⟩
        have hu₁_lt_z : u₁ < inv z := by
          by_contra hle; push Not at hle
          have hfle := hf.monotoneOn (hmem z hz) hu₁_mem hle
          rw [hright z hz] at hfle; linarith
        linarith [le_max_right x₀ (inv y - ε / 2)]
    have hhigh : ∃ δ₂ > 0, ∀ z ∈ Set.Icc a b, z < y + δ₂ → inv z < inv y + ε := by
      rcases eq_or_lt_of_le hyx₁ with heq | hlt
      · exact ⟨1, zero_lt_one, fun z hz _ ↦ by linarith [(hmem z hz).2]⟩
      · let u₂ : ℝ := min x₁ (inv y + ε / 2)
        have hu₂_mem : u₂ ∈ Set.Icc x₀ x₁ :=
          ⟨le_min (le_trans hx₀y hyx₁) (by linarith), min_le_left _ _⟩
        have hfu₂ : y < f u₂ := by
          rw [← hright y hy]; exact hf (hmem y hy) hu₂_mem (lt_min hlt (by linarith))
        refine ⟨f u₂ - y, sub_pos.mpr hfu₂, fun z hz hzy ↦ ?_⟩
        have hz_lt_u₂ : inv z < u₂ := by
          by_contra hle; push Not at hle
          have hfle := hf.monotoneOn hu₂_mem (hmem z hz) hle
          rw [hright z hz] at hfle; linarith
        linarith [min_le_right x₁ (inv y + ε / 2)]
    rcases hlow with ⟨δ₁, hδ₁, hlow'⟩
    rcases hhigh with ⟨δ₂, hδ₂, hhigh'⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have hlt_min := lt_min_iff.mp hdist.2
    exact ⟨by linarith [hlow' z hz (by linarith [min_le_left δ₁ δ₂])],
      by linarith [hhigh' z hz (by linarith [hlt_min.2])]⟩
  exact ⟨fun y hy ↦ ⟨hmem y hy, hright y hy⟩, hmono, hcont⟩

private lemma strictAntiOn_invFunOn_props {f : ℝ → ℝ} {x₀ x₁ a b : ℝ}
    (hf : StrictAntiOn f (Set.Icc x₀ x₁)) (him : f '' Set.Icc x₀ x₁ = Set.Icc a b) :
    let inv := Function.invFunOn f (Set.Icc x₀ x₁)
    (∀ y ∈ Set.Icc a b, inv y ∈ Set.Icc x₀ x₁ ∧ f (inv y) = y) ∧
      StrictAntiOn inv (Set.Icc a b) ∧
      ContinuousOn inv (Set.Icc a b) := by
  intro inv
  have hf_neg : StrictMonoOn (fun x ↦ -f x) (Set.Icc x₀ x₁) :=
    fun _ hx₁ _ hx₂ hlt ↦ neg_lt_neg (hf hx₁ hx₂ hlt)
  have him_neg : (fun x ↦ -f x) '' Set.Icc x₀ x₁ = Set.Icc (-b) (-a) := by
    ext z
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hfx : f x ∈ Set.Icc a b := by rw [← him]; exact ⟨x, hx, rfl⟩
      exact ⟨by linarith [hfx.2], by linarith [hfx.1]⟩
    · rintro ⟨hz1, hz2⟩
      have hmem : -z ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
      rw [← him] at hmem
      rcases hmem with ⟨x, hx, hfx⟩
      exact ⟨x, hx, by linarith⟩
  have hinv_eq : ∀ y : ℝ, inv y = Function.invFunOn (fun x ↦ -f x) (Set.Icc x₀ x₁) (-y) := by
    intro y
    by_cases h1 : ∃ x ∈ Set.Icc x₀ x₁, f x = y <;>
      by_cases h2 : ∃ x ∈ Set.Icc x₀ x₁, -f x = -y
    · simp only [inv, Function.invFunOn, h1, h2, ↓reduceDIte]
      have hspec1 := Classical.choose_spec h1
      have hspec2 := Classical.choose_spec h2
      exact hf.injOn hspec1.1 hspec2.1 (by linarith [hspec1.2, hspec2.2])
    · exfalso; rcases h1 with ⟨x, hx, rfl⟩; exact h2 ⟨x, hx, rfl⟩
    · exfalso; rcases h2 with ⟨x, hx, hfx⟩; exact h1 ⟨x, hx, by linarith⟩
    · simp only [inv, Function.invFunOn, h1, h2, ↓reduceDIte]
  obtain ⟨hmem_right, hmono_neg, hcont_neg⟩ := strictMonoOn_invFunOn_props hf_neg him_neg
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨hm, hr⟩ := hmem_right (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [hinv_eq]; exact ⟨hm, by linarith⟩
  · intro y₁ hy₁ y₂ hy₂ hlt
    rw [hinv_eq y₁, hinv_eq y₂]
    exact hmono_neg ⟨by linarith [hy₂.2], by linarith [hy₂.1]⟩
      ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩ (neg_lt_neg hlt)
  · have hfn : inv = (fun y ↦ Function.invFunOn (fun x ↦ -f x) (Set.Icc x₀ x₁) (-y)) :=
      funext hinv_eq
    rw [hfn]
    exact hcont_neg.comp continuous_neg.continuousOn
      fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩

private lemma hasDerivWithinAt_left_inverse {f inv : ℝ → ℝ} {s t : Set ℝ} {y f' : ℝ}
    (hinv_cont : ContinuousWithinAt inv s y) (hy : y ∈ s)
    (hinv_mem : Set.MapsTo inv s t) (hinv_right : ∀ z ∈ s, f (inv z) = z)
    (hf : HasDerivWithinAt f f' t (inv y)) (hf' : f' ≠ 0) :
    HasDerivWithinAt inv f'⁻¹ s y := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf ⊢
  have hmaps : Tendsto inv (𝓝[s \ {y}] y) (𝓝[t \ {inv y}] (inv y)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hinv_cont.mono_left (nhdsWithin_mono y Set.sdiff_subset), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine ⟨hinv_mem hz.1, fun heq ↦ hz.2 ?_⟩
    calc
      z = f (inv z) := (hinv_right z hz.1).symm
      _ = f (inv y) := by rw [heq]
      _ = y := hinv_right y hy
  have hcomp : Tendsto (fun z ↦ (slope f (inv y) (inv z))⁻¹) (𝓝[s \ {y}] y) (𝓝 f'⁻¹) :=
    (hf.comp hmaps).inv₀ hf'
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_field, slope_def_field, hinv_right z hz.1, hinv_right y hy, inv_div]

/-! ### Appendix C: General Saddle-Node Bifurcation (`Theorem C.1`) -/

private lemma phi_properties_on_Icc_half {Φ Φ' : ℝ → ℝ}
    (hderiv : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivWithinAt Φ (Φ' r) (Set.Icc 0 (1 / 2)) r)
    (hcont' : ContinuousOn Φ' (Set.Icc 0 (1 / 2)))
    (h0 : Φ 0 = 0) (hhalf : Φ (1 / 2) = 1 / 2)
    (hpos : ∀ r ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 < Φ r ∧ 0 < Φ' r)
    (hmono' : StrictMonoOn Φ' (Set.Ioc 0 (1 / 2))) :
    ContinuousOn Φ (Set.Icc 0 (1 / 2)) ∧
      StrictMonoOn Φ' (Set.Icc 0 (1 / 2)) ∧
      StrictMonoOn Φ (Set.Icc 0 (1 / 2)) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ Φ r ∧ Φ r ≤ 1 / 2) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), Φ r < r) ∧
      Φ' 0 < 1 ∧ 1 < Φ' (1 / 2) := by
  have hcontΦ : ContinuousOn Φ (Set.Icc 0 (1 / 2)) :=
    fun r hr ↦ (hderiv r hr).continuousWithinAt
  have hderiv_interior : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt Φ (Φ' r) r :=
    fun r hr ↦ (hderiv r (Set.Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hmono'_Icc : StrictMonoOn Φ' (Set.Icc 0 (1 / 2)) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    rcases eq_or_lt_of_le hr₁.1 with rfl | hr₁pos
    · have hmid : r₂ / 2 ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hr₂.2]⟩
      have hle_mid : Φ' 0 ≤ Φ' (r₂ / 2) := by
        have ht0 : Tendsto Φ' (𝓝[Set.Ioc 0 (1 / 2)] 0) (𝓝 (Φ' 0)) :=
          (hcont' 0 ⟨le_rfl, by norm_num⟩).mono_left
            (nhdsWithin_mono 0 Set.Ioc_subset_Icc_self)
        have hev : ∀ᶠ x in 𝓝[Set.Ioc 0 (1 / 2)] 0, Φ' x ≤ Φ' (r₂ / 2) := by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < r₂ / 2))] with x hx hxlt
          exact hmono'.monotoneOn hx hmid (le_of_lt hxlt)
        have hne : (𝓝[Set.Ioc (0 : ℝ) (1 / 2)] 0).NeBot := by
          rw [nhdsWithin_Ioc_eq_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]; infer_instance
        exact le_of_tendsto_of_tendsto ht0 tendsto_const_nhds hev
      exact lt_of_le_of_lt hle_mid (hmono' hmid ⟨hlt, hr₂.2⟩ (by linarith))
    · exact hmono' ⟨hr₁pos, hr₁.2⟩ ⟨lt_trans hr₁pos hlt, hr₂.2⟩ hlt
  have hmonoΦ : StrictMonoOn Φ (Set.Icc 0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) (1 / 2)) hcontΦ ?_
    rw [interior_Icc]; intro r hr
    rw [(hderiv_interior r hr).deriv]; exact (hpos r (Set.Ioo_subset_Ioc_self hr)).2
  have hbnd : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ Φ r ∧ Φ r ≤ 1 / 2 := by
    intro r hr
    exact ⟨h0 ▸ hmonoΦ.monotoneOn ⟨le_rfl, by norm_num⟩ hr hr.1,
      hhalf ▸ hmonoΦ.monotoneOn hr ⟨by norm_num, le_rfl⟩ hr.2⟩
  have hconv : StrictConvexOn ℝ (Set.Icc 0 (1 / 2)) Φ := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc (0 : ℝ) (1 / 2)) hcontΦ ?_
    rw [interior_Icc]
    have heq : Set.EqOn (deriv Φ) Φ' (Set.Ioo 0 (1 / 2)) :=
      fun r hr ↦ (hderiv_interior r hr).deriv
    exact (hmono'_Icc.mono Set.Ioo_subset_Icc_self).congr heq.symm
  have hlt_self : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), Φ r < r := by
    intro r hr
    have ha : 0 < 1 - 2 * r := by linarith [hr.2]
    have hb : 0 < 2 * r := by linarith [hr.1]
    have hab : (1 - 2 * r) + 2 * r = 1 := by ring
    have hpt : (1 - 2 * r) • (0 : ℝ) + (2 * r) • (1 / 2 : ℝ) = r := by
      simp only [smul_eq_mul]; ring
    have hlt := hconv.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      (by norm_num : (0 : ℝ) ≠ 1 / 2) ha hb hab
    rw [hpt, h0, hhalf] at hlt; simp only [smul_eq_mul] at hlt; linarith
  have hq_lt : Φ (1 / 4) < 1 / 4 := hlt_self (1 / 4) ⟨by norm_num, by norm_num⟩
  obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope Φ Φ' (by norm_num : (0 : ℝ) < 1 / 4)
    (hcontΦ.mono (Set.Icc_subset_Icc_right (by norm_num)))
    (fun r hr ↦ hderiv_interior r ⟨hr.1, by linarith [hr.2]⟩)
  have h0_lt : Φ' 0 < 1 := by
    rw [h0] at hc₁_eq; norm_num at hc₁_eq
    have h0c₁ := hmono'_Icc ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hc₁.1, by linarith [hc₁.2]⟩ hc₁.1
    linarith
  obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope Φ Φ' (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (hcontΦ.mono (Set.Icc_subset_Icc_left (by norm_num)))
    (fun r hr ↦ hderiv_interior r ⟨by linarith [hr.1], hr.2⟩)
  have hhalf_gt : 1 < Φ' (1 / 2) := by
    rw [hhalf] at hc₂_eq; norm_num at hc₂_eq
    have hc₂h := hmono'_Icc ⟨by linarith [hc₂.1], le_of_lt hc₂.2⟩ ⟨by norm_num, le_rfl⟩ hc₂.2
    linarith
  exact ⟨hcontΦ, hmono'_Icc, hmonoΦ, hbnd, hlt_self, h0_lt, hhalf_gt⟩

/-- **Theorem C.1**: Saddle-node bifurcation on `[0, 1 / 2]` for a `C^1`,
strictly increasing, strictly convex opinion response function `Φ` satisfying `Φ(0) = 0` and
`Φ(1 / 2) = 1 / 2`. -/
theorem saddle_node_bifurcation {Φ Φ' : ℝ → ℝ}
    (hderiv : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivWithinAt Φ (Φ' r) (Set.Icc 0 (1 / 2)) r)
    (hcont' : ContinuousOn Φ' (Set.Icc 0 (1 / 2)))
    (h0 : Φ 0 = 0) (hhalf : Φ (1 / 2) = 1 / 2)
    (hpos : ∀ r ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 < Φ r ∧ 0 < Φ' r)
    (hmono' : StrictMonoOn Φ' (Set.Ioc 0 (1 / 2))) :
    ∃! cMStar ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃! rStar ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ rMinus rPlus : ℝ → ℝ,
        (∀ cM ∈ Set.Ioo (0 : ℝ) cMStar,
          0 < rMinus cM ∧ rMinus cM < rStar ∧ rStar < rPlus cM ∧ rPlus cM < 1 / 2 ∧
          {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cM + (1 - cM) * Φ r} =
            {rMinus cM, rPlus cM}) ∧
        (rStar = cMStar + (1 - cMStar) * Φ rStar ∧
          {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cMStar + (1 - cMStar) * Φ r} = {rStar}) ∧
        (∀ cM ∈ Set.Ioc cMStar 1,
          {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cM + (1 - cM) * Φ r} = ∅) ∧
        (rMinus 0 = 0 ∧ rPlus 0 = 1 / 2 ∧ rMinus cMStar = rStar ∧ rPlus cMStar = rStar ∧
          StrictMonoOn rMinus (Set.Icc 0 cMStar) ∧ StrictAntiOn rPlus (Set.Icc 0 cMStar) ∧
          ContinuousOn rMinus (Set.Icc 0 cMStar) ∧ ContinuousOn rPlus (Set.Icc 0 cMStar) ∧
          Tendsto rMinus (𝓝[<] cMStar) (𝓝 rStar) ∧ Tendsto rPlus (𝓝[<] cMStar) (𝓝 rStar) ∧
          ContDiffOn ℝ 1 rMinus (Set.Ico 0 cMStar) ∧ ContDiffOn ℝ 1 rPlus (Set.Ico 0 cMStar) ∧
          (∀ cM ∈ Set.Ico (0 : ℝ) cMStar,
            HasDerivWithinAt rMinus
              (-((1 - Φ (rMinus cM)) / ((1 - cM) * Φ' (rMinus cM) - 1)))
              (Set.Ico 0 cMStar) cM) ∧
          (∀ cM ∈ Set.Ico (0 : ℝ) cMStar,
            HasDerivWithinAt rPlus
              (-((1 - Φ (rPlus cM)) / ((1 - cM) * Φ' (rPlus cM) - 1)))
              (Set.Ico 0 cMStar) cM)) := by
  obtain ⟨hcontΦ, hmono'_Icc, _, hbnd, _, h0_lt, hhalf_gt⟩ :=
    phi_properties_on_Icc_half hderiv hcont' h0 hhalf hpos hmono'
  have hden_pos : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < 1 - Φ r :=
    fun r hr ↦ by linarith [(hbnd r hr).2]
  let g : ℝ → ℝ := fun r ↦ (r - Φ r) / (1 - Φ r)
  let h : ℝ → ℝ := fun r ↦ 1 - Φ r - (1 - r) * Φ' r
  have hg_iff : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ cM : ℝ,
      r = cM + (1 - cM) * Φ r ↔ g r = cM := by
    intro r hr cM; dsimp only [g]; rw [div_eq_iff (ne_of_gt (hden_pos r hr))]
    constructor <;> intro heq <;> linear_combination heq
  have hg_deriv : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivWithinAt g (h r / (1 - Φ r) ^ 2) (Set.Icc 0 (1 / 2)) r := by
    intro r hr
    have hnum : HasDerivWithinAt (fun x ↦ x - Φ x) (1 - Φ' r) (Set.Icc 0 (1 / 2)) r :=
      (hasDerivWithinAt_id r _).fun_sub (hderiv r hr)
    have hden : HasDerivWithinAt (fun x ↦ 1 - Φ x) (-Φ' r) (Set.Icc 0 (1 / 2)) r := by
      simpa using (hasDerivWithinAt_const r _ (1 : ℝ)).fun_sub (hderiv r hr)
    convert hnum.div hden (ne_of_gt (hden_pos r hr)) using 1; dsimp only [h]; congr 1; ring
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) :=
    fun r hr ↦ (hg_deriv r hr).continuousWithinAt
  have hh_anti : StrictAntiOn h (Set.Icc 0 (1 / 2)) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope Φ Φ' hlt
      (hcontΦ.mono (Set.Icc_subset_Icc hr₁.1 hr₂.2))
      (fun r hr ↦ (hderiv r ⟨le_trans hr₁.1 (le_of_lt hr.1),
        le_trans (le_of_lt hr.2) hr₂.2⟩).hasDerivAt (Icc_mem_nhds
          (lt_of_le_of_lt hr₁.1 hr.1) (lt_of_lt_of_le hr.2 hr₂.2)))
    have hξ1 := hmono'_Icc hr₁ ⟨le_trans hr₁.1 (le_of_lt hξ.1), le_trans (le_of_lt hξ.2) hr₂.2⟩ hξ.1
    have hξ2 := hmono'_Icc ⟨le_trans hr₁.1 (le_of_lt hξ.1), le_trans (le_of_lt hξ.2) hr₂.2⟩ hr₂ hξ.2
    have h1 : 0 < (1 - r₁) * (Φ' ξ - Φ' r₁) := mul_pos (by linarith [hr₁.2]) (sub_pos.mpr hξ1)
    have h2 : 0 < (1 - r₂) * (Φ' r₂ - Φ' ξ) := mul_pos (by linarith [hr₂.2]) (sub_pos.mpr hξ2)
    have hslope : Φ r₂ - Φ r₁ = Φ' ξ * (r₂ - r₁) := by
      rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hlt))]
    dsimp only [h]; linarith
  have hh_cont : ContinuousOn h (Set.Icc 0 (1 / 2)) :=
    (continuousOn_const.sub hcontΦ).sub ((continuousOn_const.sub continuousOn_id).mul hcont')
  have h0_mem : (0 : ℝ) ∈ Set.Icc (h (1 / 2)) (h 0) :=
    ⟨by dsimp only [h]; rw [hhalf]; linarith, by dsimp only [h]; rw [h0]; linarith⟩
  obtain ⟨rStar, hrStar_icc, hrStar_zero⟩ := intermediate_value_Icc'
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hh_cont h0_mem
  have hrStar_ioo : rStar ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨?_, ?_⟩
    · by_contra hle; have heq : rStar = 0 := le_antisymm (not_lt.mp hle) hrStar_icc.1
      have hhz := hrStar_zero; rw [heq] at hhz; dsimp only [h] at hhz; rw [h0] at hhz; linarith
    · by_contra hle; have heq : rStar = 1 / 2 := le_antisymm hrStar_icc.2 (not_lt.mp hle)
      have hhz := hrStar_zero; rw [heq] at hhz; dsimp only [h] at hhz; rw [hhalf] at hhz; linarith
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [h0]; norm_num
  have hghalf : g (1 / 2) = 0 := by dsimp only [g]; rw [hhalf]; norm_num
  have hg_mono_left : StrictMonoOn g (Set.Icc 0 rStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) rStar)
      (hg_cont.mono (Set.Icc_subset_Icc_right (le_of_lt hrStar_ioo.2))) ?_
    rw [interior_Icc]; intro r hr
    have hr_icc : r ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_of_lt hr.1, by linarith [hr.2, hrStar_ioo.2]⟩
    have hd_at := (hg_deriv r hr_icc).hasDerivAt
      (Icc_mem_nhds hr.1 (by linarith [hr.2, hrStar_ioo.2]))
    rw [hd_at.deriv]
    exact div_pos (hrStar_zero ▸ hh_anti hr_icc hrStar_icc hr.2) (sq_pos_of_pos (hden_pos r hr_icc))
  have hg_anti_right : StrictAntiOn g (Set.Icc rStar (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc rStar (1 / 2))
      (hg_cont.mono (Set.Icc_subset_Icc_left (le_of_lt hrStar_ioo.1))) ?_
    rw [interior_Icc]; intro r hr
    have hr_icc : r ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hr.1, hrStar_ioo.1], le_of_lt hr.2⟩
    have hd_at := (hg_deriv r hr_icc).hasDerivAt
      (Icc_mem_nhds (by linarith [hr.1, hrStar_ioo.1]) hr.2)
    rw [hd_at.deriv]
    exact div_neg_of_neg_of_pos (hrStar_zero ▸ hh_anti hrStar_icc hr_icc hr.1)
      (sq_pos_of_pos (hden_pos r hr_icc))
  let cMStar : ℝ := g rStar
  have hcMStar_ioo : cMStar ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨hg0 ▸ hg_mono_left ⟨le_rfl, le_of_lt hrStar_ioo.1⟩ ⟨le_of_lt hrStar_ioo.1, le_rfl⟩
      hrStar_ioo.1, ?_⟩
    dsimp only [cMStar, g]; rw [div_lt_iff₀ (hden_pos rStar hrStar_icc)]
    linarith [(hpos rStar (Set.Ioo_subset_Ioc_self hrStar_ioo)).1, hrStar_ioo.2]
  have him_left : g '' Set.Icc 0 rStar = Set.Icc 0 cMStar := by
    apply Set.Subset.antisymm
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨hg0 ▸ hg_mono_left.monotoneOn ⟨le_rfl, le_of_lt hrStar_ioo.1⟩ hr hr.1,
        hg_mono_left.monotoneOn hr ⟨le_of_lt hrStar_ioo.1, le_rfl⟩ hr.2⟩
    · intro c hc; rw [← hg0] at hc
      exact intermediate_value_Icc (le_of_lt hrStar_ioo.1)
        (hg_cont.mono (Set.Icc_subset_Icc_right (le_of_lt hrStar_ioo.2))) hc
  have him_right : g '' Set.Icc rStar (1 / 2) = Set.Icc 0 cMStar := by
    apply Set.Subset.antisymm
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨hghalf ▸ hg_anti_right.antitoneOn hr ⟨le_of_lt hrStar_ioo.2, le_rfl⟩ hr.2,
        hg_anti_right.antitoneOn ⟨le_rfl, le_of_lt hrStar_ioo.2⟩ hr hr.1⟩
    · intro c hc; rw [← hghalf] at hc
      exact intermediate_value_Icc' (le_of_lt hrStar_ioo.2)
        (hg_cont.mono (Set.Icc_subset_Icc_left (le_of_lt hrStar_ioo.1))) hc
  let rMinus : ℝ → ℝ := Function.invFunOn g (Set.Icc 0 rStar)
  let rPlus : ℝ → ℝ := Function.invFunOn g (Set.Icc rStar (1 / 2))
  obtain ⟨hminus_mr, hminus_mono, hminus_cont⟩ := strictMonoOn_invFunOn_props hg_mono_left him_left
  obtain ⟨hplus_mr, hplus_anti, hplus_cont⟩ := strictAntiOn_invFunOn_props hg_anti_right him_right
  have hcMStar_icc : cMStar ∈ Set.Icc (0 : ℝ) cMStar := ⟨le_of_lt hcMStar_ioo.1, le_rfl⟩
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) cMStar := ⟨le_rfl, le_of_lt hcMStar_ioo.1⟩
  have hminus_0 : rMinus 0 = 0 :=
    hg_mono_left.injOn (hminus_mr 0 h0_icc).1 ⟨le_rfl, le_of_lt hrStar_ioo.1⟩
      ((hminus_mr 0 h0_icc).2.trans hg0.symm)
  have hplus_0 : rPlus 0 = 1 / 2 :=
    hg_anti_right.injOn (hplus_mr 0 h0_icc).1 ⟨le_of_lt hrStar_ioo.2, le_rfl⟩
      ((hplus_mr 0 h0_icc).2.trans hghalf.symm)
  have hminus_star : rMinus cMStar = rStar :=
    hg_mono_left.injOn (hminus_mr cMStar hcMStar_icc).1 ⟨le_of_lt hrStar_ioo.1, le_rfl⟩
      (hminus_mr cMStar hcMStar_icc).2
  have hplus_star : rPlus cMStar = rStar :=
    hg_anti_right.injOn (hplus_mr cMStar hcMStar_icc).1 ⟨le_rfl, le_of_lt hrStar_ioo.2⟩
      (hplus_mr cMStar hcMStar_icc).2
  have hstar_fix : rStar = cMStar + (1 - cMStar) * Φ rStar :=
    (hg_iff rStar hrStar_icc cMStar).mpr rfl
  have hset_star :
      {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cMStar + (1 - cMStar) * Φ r} = {rStar} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hr, hfix⟩; rw [hg_iff r hr cMStar] at hfix
      rcases le_total r rStar with hle | hge
      · exact hg_mono_left.injOn ⟨hr.1, hle⟩ ⟨le_of_lt hrStar_ioo.1, le_rfl⟩ hfix
      · exact hg_anti_right.injOn ⟨hge, hr.2⟩ ⟨le_rfl, le_of_lt hrStar_ioo.2⟩ hfix
    · rintro rfl; exact ⟨hrStar_icc, hstar_fix⟩
  have hset_above : ∀ cM ∈ Set.Ioc cMStar 1,
      {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cM + (1 - cM) * Φ r} = ∅ := by
    intro cM hcM; ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hr hfix; rw [hg_iff r hr cM] at hfix
    rcases le_total r rStar with hle | hge
    · linarith [hg_mono_left.monotoneOn ⟨hr.1, hle⟩ ⟨le_of_lt hrStar_ioo.1, le_rfl⟩ hle, hcM.1]
    · linarith [hg_anti_right.antitoneOn ⟨le_rfl, le_of_lt hrStar_ioo.2⟩ ⟨hge, hr.2⟩ hge, hcM.1]
  have hset_below : ∀ cM ∈ Set.Ioo (0 : ℝ) cMStar,
      0 < rMinus cM ∧ rMinus cM < rStar ∧ rStar < rPlus cM ∧ rPlus cM < 1 / 2 ∧
      {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cM + (1 - cM) * Φ r} = {rMinus cM, rPlus cM} := by
    intro cM hcM
    have hcM_icc : cM ∈ Set.Icc (0 : ℝ) cMStar := ⟨le_of_lt hcM.1, le_of_lt hcM.2⟩
    have hm_lt : 0 < rMinus cM := by rw [← hminus_0]; exact hminus_mono h0_icc hcM_icc hcM.1
    have hm_star : rMinus cM < rStar := by
      rw [← hminus_star]; exact hminus_mono hcM_icc hcMStar_icc hcM.2
    have hp_star : rStar < rPlus cM := by
      rw [← hplus_star]; exact hplus_anti hcM_icc hcMStar_icc hcM.2
    have hp_lt : rPlus cM < 1 / 2 := by rw [← hplus_0]; exact hplus_anti h0_icc hcM_icc hcM.1
    refine ⟨hm_lt, hm_star, hp_star, hp_lt, ?_⟩
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hr, hfix⟩; rw [hg_iff r hr cM] at hfix
      rcases le_total r rStar with hle | hge
      · exact Or.inl (hg_mono_left.injOn ⟨hr.1, hle⟩ (hminus_mr cM hcM_icc).1
          (hfix.trans (hminus_mr cM hcM_icc).2.symm))
      · exact Or.inr (hg_anti_right.injOn ⟨hge, hr.2⟩ (hplus_mr cM hcM_icc).1
          (hfix.trans (hplus_mr cM hcM_icc).2.symm))
    · rintro (rfl | rfl)
      · have hm_icc : rMinus cM ∈ Set.Icc (0 : ℝ) (1 / 2) :=
          ⟨le_of_lt hm_lt, le_of_lt (lt_trans hm_star hrStar_ioo.2)⟩
        exact ⟨hm_icc, (hg_iff (rMinus cM) hm_icc cM).mpr (hminus_mr cM hcM_icc).2⟩
      · have hp_icc : rPlus cM ∈ Set.Icc (0 : ℝ) (1 / 2) :=
          ⟨le_of_lt (lt_trans hrStar_ioo.1 hp_star), le_of_lt hp_lt⟩
        exact ⟨hp_icc, (hg_iff (rPlus cM) hp_icc cM).mpr (hplus_mr cM hcM_icc).2⟩
  have hbranch_deriv : ∀ (b : ℝ → ℝ),
      (∀ cM ∈ Set.Icc (0 : ℝ) cMStar, b cM ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ g (b cM) = cM) →
      (∀ cM ∈ Set.Ico (0 : ℝ) cMStar, b cM ≠ rStar) →
      ContinuousOn b (Set.Icc 0 cMStar) →
      ContDiffOn ℝ 1 b (Set.Ico 0 cMStar) ∧
        ∀ cM ∈ Set.Ico (0 : ℝ) cMStar,
          HasDerivWithinAt b (-((1 - Φ (b cM)) / ((1 - cM) * Φ' (b cM) - 1)))
            (Set.Ico 0 cMStar) cM := by
    intro b hb_mr hb_ne hb_cont
    have hh_ne : ∀ cM ∈ Set.Ico (0 : ℝ) cMStar, h (b cM) ≠ 0 := by
      intro cM hcM heq
      rcases lt_or_gt_of_ne (hb_ne cM hcM) with hlt | hgt
      · linarith [hh_anti (hb_mr cM (Set.Ico_subset_Icc_self hcM)).1 hrStar_icc hlt]
      · linarith [hh_anti hrStar_icc (hb_mr cM (Set.Ico_subset_Icc_self hcM)).1 hgt]
    have hformula : ∀ cM ∈ Set.Ico (0 : ℝ) cMStar,
        (h (b cM) / (1 - Φ (b cM)) ^ 2)⁻¹ =
          -((1 - Φ (b cM)) / ((1 - cM) * Φ' (b cM) - 1)) := by
      intro cM hcM
      obtain ⟨hb_icc, hgb⟩ := hb_mr cM (Set.Ico_subset_Icc_self hcM)
      have hfix : b cM = cM + (1 - cM) * Φ (b cM) := (hg_iff (b cM) hb_icc cM).mpr hgb
      have hden1 : 1 - Φ (b cM) ≠ 0 := ne_of_gt (hden_pos (b cM) hb_icc)
      have hh_fac : h (b cM) = -((1 - Φ (b cM)) * ((1 - cM) * Φ' (b cM) - 1)) := by
        dsimp only [h]; linear_combination (Φ' (b cM)) * hfix
      have hden2 : (1 - cM) * Φ' (b cM) - 1 ≠ 0 := fun h0' ↦
        hh_ne cM hcM (by rw [hh_fac, h0', mul_zero, neg_zero])
      rw [hh_fac]; field_simp
    have hhas : ∀ cM ∈ Set.Ico (0 : ℝ) cMStar,
        HasDerivWithinAt b (-((1 - Φ (b cM)) / ((1 - cM) * Φ' (b cM) - 1)))
          (Set.Ico 0 cMStar) cM := by
      intro cM hcM
      have hcM_icc := Set.Ico_subset_Icc_self hcM
      have hg'_ne : h (b cM) / (1 - Φ (b cM)) ^ 2 ≠ 0 :=
        div_ne_zero (hh_ne cM hcM) (pow_ne_zero 2 (ne_of_gt (hden_pos (b cM) (hb_mr cM hcM_icc).1)))
      rw [← hformula cM hcM]
      exact hasDerivWithinAt_left_inverse
        ((hb_cont cM hcM_icc).mono Set.Ico_subset_Icc_self) hcM
        (fun z hz ↦ (hb_mr z (Set.Ico_subset_Icc_self hz)).1)
        (fun z hz ↦ (hb_mr z (Set.Ico_subset_Icc_self hz)).2)
        (hg_deriv (b cM) (hb_mr cM hcM_icc).1) hg'_ne
    refine ⟨?_, hhas⟩
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico (0 : ℝ) cMStar)]
    refine ⟨fun cM hcM ↦ (hhas cM hcM).differentiableWithinAt, ?_⟩
    have heq : Set.EqOn (derivWithin b (Set.Ico 0 cMStar))
        (fun cM ↦ -((1 - Φ (b cM)) / ((1 - cM) * Φ' (b cM) - 1))) (Set.Ico 0 cMStar) :=
      fun cM hcM ↦ (hhas cM hcM).derivWithin ((uniqueDiffOn_Ico (0 : ℝ) cMStar) cM hcM)
    refine ContinuousOn.congr ?_ heq
    have hb_ico : ContinuousOn b (Set.Ico 0 cMStar) := hb_cont.mono Set.Ico_subset_Icc_self
    have hb_maps : Set.MapsTo b (Set.Ico 0 cMStar) (Set.Icc 0 (1 / 2)) :=
      fun cM hcM ↦ (hb_mr cM (Set.Ico_subset_Icc_self hcM)).1
    refine ContinuousOn.neg (ContinuousOn.div
      (continuousOn_const.sub (hcontΦ.comp hb_ico hb_maps))
      (((continuousOn_const.sub continuousOn_id).mul (hcont'.comp hb_ico hb_maps)).sub
        continuousOn_const) ?_)
    intro cM hcM h0'
    apply hh_ne cM hcM
    have hcM_icc := Set.Ico_subset_Icc_self hcM
    have hfix : b cM = cM + (1 - cM) * Φ (b cM) :=
      (hg_iff (b cM) (hb_mr cM hcM_icc).1 cM).mpr (hb_mr cM hcM_icc).2
    dsimp only [h]; linear_combination (Φ' (b cM)) * hfix - (1 - Φ (b cM)) * h0'
  obtain ⟨hminus_cd, hminus_hd⟩ := hbranch_deriv rMinus
    (fun cM hcM ↦ ⟨Set.Icc_subset_Icc_right (le_of_lt hrStar_ioo.2) (hminus_mr cM hcM).1,
      (hminus_mr cM hcM).2⟩)
    (fun cM hcM ↦ ne_of_lt (hminus_star ▸ hminus_mono (Set.Ico_subset_Icc_self hcM)
      hcMStar_icc hcM.2))
    hminus_cont
  obtain ⟨hplus_cd, hplus_hd⟩ := hbranch_deriv rPlus
    (fun cM hcM ↦ ⟨Set.Icc_subset_Icc_left (le_of_lt hrStar_ioo.1) (hplus_mr cM hcM).1,
      (hplus_mr cM hcM).2⟩)
    (fun cM hcM ↦ ne_of_gt (hplus_star ▸ hplus_anti (Set.Ico_subset_Icc_self hcM)
      hcMStar_icc hcM.2))
    hplus_cont
  have hlt_sub : 𝓝[<] cMStar ≤ 𝓝[Set.Icc (0 : ℝ) cMStar] cMStar := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hcMStar_ioo.1]
    exact nhdsWithin_mono cMStar Set.Ioo_subset_Icc_self
  have hminus_tendsto : Tendsto rMinus (𝓝[<] cMStar) (𝓝 rStar) := by
    rw [← hminus_star]; exact (hminus_cont cMStar hcMStar_icc).mono_left hlt_sub
  have hplus_tendsto : Tendsto rPlus (𝓝[<] cMStar) (𝓝 rStar) := by
    rw [← hplus_star]; exact (hplus_cont cMStar hcMStar_icc).mono_left hlt_sub
  refine ⟨cMStar, ⟨hcMStar_ioo, ?_⟩, ?_⟩
  · refine ⟨rStar, ⟨hrStar_ioo, ⟨rMinus, rPlus, hset_below, ⟨hstar_fix, hset_star⟩, hset_above,
      ⟨hminus_0, hplus_0, hminus_star, hplus_star, hminus_mono, hplus_anti, hminus_cont,
        hplus_cont, hminus_tendsto, hplus_tendsto, hminus_cd, hplus_cd, hminus_hd, hplus_hd⟩⟩⟩, ?_⟩
    rintro rStar' ⟨_, ⟨_, _, _, ⟨_, hset'⟩, _⟩⟩
    have hmem : rStar' ∈ ({rStar} : Set ℝ) := by
      rw [← hset_star, hset']; exact Set.mem_singleton rStar'
    exact Set.mem_singleton_iff.mp hmem
  · rintro cMStar' ⟨hcMStar'_ioo, ⟨rStar', ⟨hrStar'_ioo, ⟨_, _, _, ⟨hfix', _⟩, habove', _⟩⟩, _⟩⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : rStar ∈ (∅ : Set ℝ) := by
        rw [← habove' cMStar ⟨hlt, le_of_lt (lt_trans hcMStar_ioo.2 (by norm_num))⟩]
        exact ⟨hrStar_icc, hstar_fix⟩
      exact Set.notMem_empty rStar hmem
    · have hmem : rStar' ∈ (∅ : Set ℝ) := by
        rw [← hset_above cMStar' ⟨hgt, le_of_lt (lt_trans hcMStar'_ioo.2 (by norm_num))⟩]
        exact ⟨Set.Ioo_subset_Icc_self hrStar'_ioo, hfix'⟩
      exact Set.notMem_empty rStar' hmem

/-! ### Section 3.3: Canonical Critical Threshold and Global Equilibrium Classification -/

/-- Canonical critical committed-minority tipping threshold `C_M^*(M)`: the supremum of committed
minority sizes `C_M ∈ [0, 1]` for which `Ψ_{C_M}` admits a non-consensus fixed point
`r ∈ [0, 1)`. -/
noncomputable def criticalThreshold (M : ℕ) : ℝ :=
  sSup {cM ∈ Set.Icc (0 : ℝ) 1 | ∃ r ∈ Set.Ico (0 : ℝ) 1, IsOrfFixedPoint M cM r}

lemma criticalThreshold_def (M : ℕ) :
    criticalThreshold M =
      sSup {cM ∈ Set.Icc (0 : ℝ) 1 | ∃ r ∈ Set.Ico (0 : ℝ) 1, IsOrfFixedPoint M cM r} := by
  simp [criticalThreshold]

private lemma orfPhi_one_eq_id (r : ℝ) : orfPhi 1 r = r := by
  have h := orfPhi_odd_eq_sum 0 r
  simp only [mul_zero, zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self,
    Nat.cast_one, one_mul, pow_one, Nat.sub_self, pow_zero, mul_one] at h
  exact h

private lemma orfPhi_two_eq_id (r : ℝ) : orfPhi 2 r = r := by
  have h := congrFun (orfPhi_even_eq_pred (by omega : 2 ≤ 2) ⟨1, rfl⟩) r
  simpa [orfPhi_one_eq_id] using h

private lemma criticalThreshold_eq_zero_of_orfPhi_eq_id {M : ℕ}
    (hphi : ∀ r : ℝ, orfPhi M r = r) : criticalThreshold M = 0 := by
  have hset :
      {cM ∈ Set.Icc (0 : ℝ) 1 | ∃ r ∈ Set.Ico (0 : ℝ) 1, IsOrfFixedPoint M cM r} = {0} := by
    ext cM
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico, isOrfFixedPoint_iff, orfPsi_def, hphi,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hc0, _⟩, r, ⟨_, hr1⟩, _, hfix⟩
      have hfac : cM * (1 - r) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with rfl | hsub
      · rfl
      · linarith
    · rintro rfl
      exact ⟨⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, zero_le_one⟩, by ring⟩
  rw [criticalThreshold_def, hset, csSup_singleton]

/-- For `M = 1`, the tipping threshold is trivial: `C_M^*(1) = 0`. -/
theorem criticalThreshold_one : criticalThreshold 1 = 0 :=
  criticalThreshold_eq_zero_of_orfPhi_eq_id orfPhi_one_eq_id

/-- For `M = 2`, the tipping threshold is trivial: `C_M^*(2) = 0`. -/
theorem criticalThreshold_two : criticalThreshold 2 = 0 :=
  criticalThreshold_eq_zero_of_orfPhi_eq_id orfPhi_two_eq_id

private lemma orfPhi_bifurcation_hypotheses {M : ℕ} (hm : 3 ≤ M) :
    ∃ φ' : ℝ → ℝ,
      (∀ r ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivWithinAt (orfPhi M) (φ' r) (Set.Icc 0 (1 / 2)) r) ∧
      ContinuousOn φ' (Set.Icc 0 (1 / 2)) ∧
      orfPhi M 0 = 0 ∧
      orfPhi M (1 / 2) = 1 / 2 ∧
      (∀ r ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 < orfPhi M r ∧ 0 < φ' r) ∧
      StrictMonoOn φ' (Set.Ioc 0 (1 / 2)) := by
  have hm1 : 1 ≤ M := by omega
  obtain ⟨φ', _, hcont, hhas, _, hpos', hmono'⟩ := orfPhi_hasDerivAt_of_three_le hm
  refine ⟨φ', fun r _ ↦ (hhas r).hasDerivWithinAt, hcont.continuousOn,
    orfPhi_zero hm1, orfPhi_one_half M, fun r hr ↦ ⟨?_, hpos' r hr⟩,
    hmono'.mono Set.Ioc_subset_Icc_self⟩
  rw [← orfPhi_zero hm1]
  exact (orfPhi_strictMonoOn_Icc hm) ⟨le_rfl, zero_le_one⟩
    ⟨le_of_lt hr.1, by linarith [hr.2]⟩ hr.1

private lemma criticalThreshold_eq_of_three_le {M : ℕ} (hm : 3 ≤ M) :
    ∃ cMStar ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ rStar ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ rMinus rPlus : ℝ → ℝ,
        criticalThreshold M = cMStar ∧
        (∀ cM ∈ Set.Ioo (0 : ℝ) cMStar,
          0 < rMinus cM ∧ rMinus cM < rStar ∧ rStar < rPlus cM ∧ rPlus cM < 1 / 2 ∧
          {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cM + (1 - cM) * orfPhi M r} =
            {rMinus cM, rPlus cM}) ∧
        (rStar = cMStar + (1 - cMStar) * orfPhi M rStar ∧
          {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cMStar + (1 - cMStar) * orfPhi M r} = {rStar}) ∧
        (∀ cM ∈ Set.Ioc cMStar 1,
          {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cM + (1 - cM) * orfPhi M r} = ∅) := by
  obtain ⟨φ', hderiv, hcont', h0, hhalf, hpos, hmono'⟩ := orfPhi_bifurcation_hypotheses hm
  obtain ⟨cMStar, ⟨hcMStar, ⟨rStar, ⟨hrStar, ⟨rMinus, rPlus, hbelow, ⟨hstar_fix, hset_star⟩,
    habove, _⟩⟩, _⟩⟩, _⟩ := saddle_node_bifurcation hderiv hcont' h0 hhalf hpos hmono'
  have hset :
      {cM ∈ Set.Icc (0 : ℝ) 1 | ∃ r ∈ Set.Ico (0 : ℝ) 1, IsOrfFixedPoint M cM r} =
        Set.Icc 0 cMStar := by
    ext cM
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, isOrfFixedPoint_iff]
    constructor
    · rintro ⟨⟨hc0, hc1⟩, r, ⟨hr0, hr1⟩, _, hfix⟩
      refine ⟨hc0, ?_⟩
      by_contra hgt; push Not at hgt
      rcases le_or_gt r (1 / 2) with hr_half | hr_gt
      · have hmem : r ∈ (∅ : Set ℝ) := by
          rw [← habove cM ⟨hgt, hc1⟩]
          exact ⟨⟨hr0, hr_half⟩, by simpa [orfPsi_def] using hfix⟩
        exact Set.notMem_empty r hmem
      · linarith [self_lt_orfPsi_Ioo hm hc0 hc1 ⟨hr_gt, hr1⟩]
    · rintro ⟨hc0, hcle⟩
      refine ⟨⟨hc0, le_trans hcle (by linarith [hcMStar.2])⟩, ?_⟩
      rcases eq_or_lt_of_le hc0 with rfl | hc_pos
      · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, zero_le_one⟩, by rw [orfPsi_def, h0]; ring⟩
      · rcases eq_or_lt_of_le hcle with rfl | hc_lt
        · exact ⟨rStar, ⟨le_of_lt hrStar.1, by linarith [hrStar.2]⟩,
            ⟨le_of_lt hrStar.1, by linarith [hrStar.2]⟩, by simpa [orfPsi_def] using hstar_fix⟩
        · obtain ⟨hm0, hmstar, _, _, hset_c⟩ := hbelow cM ⟨hc_pos, hc_lt⟩
          have hmem : rMinus cM ∈ {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cM + (1 - cM) * orfPhi M r} :=
            by rw [hset_c]; exact Set.mem_insert _ _
          exact ⟨rMinus cM, ⟨le_of_lt hm0, by linarith [hmstar, hrStar.2]⟩,
            ⟨le_of_lt hm0, by linarith [hmstar, hrStar.2]⟩, by simpa [orfPsi_def] using hmem.2⟩
  refine ⟨cMStar, hcMStar, rStar, hrStar, rMinus, rPlus, ?_, hbelow, ⟨hstar_fix, hset_star⟩, habove⟩
  rw [criticalThreshold_def, hset, csSup_Icc (le_of_lt hcMStar.1)]

/-- **Section 3.3**: For every `M ≥ 3`, the critical tipping threshold `C_M^*(M)` lies strictly
inside `(0, 1 / 2)`. -/
theorem criticalThreshold_mem_Ioo {M : ℕ} (hm : 3 ≤ M) :
    criticalThreshold M ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  obtain ⟨cMStar, hcMStar, _, _, _, _, rfl, _⟩ := criticalThreshold_eq_of_three_le hm
  exact hcMStar

/-- Complete classification of fixed points of `Ψ_{C_M}` in `[0, 1]` for `M ≥ 3`. -/
theorem orfFixedPoints_classification_of_three_le {M : ℕ} (hm : 3 ≤ M) :
    ({r : ℝ | IsOrfFixedPoint M 0 r} = {0, 1 / 2, 1}) ∧
    (∀ cM ∈ Set.Ioo (0 : ℝ) (criticalThreshold M),
      ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < 1 / 2 ∧
        {r : ℝ | IsOrfFixedPoint M cM r} = {r₁, r₂, 1}) ∧
    (∃ rStar ∈ Set.Ioo (0 : ℝ) (1 / 2),
      {r : ℝ | IsOrfFixedPoint M (criticalThreshold M) r} = {rStar, 1}) ∧
    (∀ cM ∈ Set.Ioc (criticalThreshold M) 1,
      {r : ℝ | IsOrfFixedPoint M cM r} = {1}) := by
  have hm1 : 1 ≤ M := by omega
  obtain ⟨cMStar, hcMStar, rStar, hrStar, rMinus, rPlus, hcM_eq, hbelow,
    ⟨hstar_fix, hset_star⟩, habove⟩ := criticalThreshold_eq_of_three_le hm
  rw [hcM_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext r
    simp only [Set.mem_ofPred_eq, isOrfFixedPoint_iff, orfPsi_def, zero_add, sub_zero, one_mul,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hr, hfix⟩
      rcases le_or_gt r (1 / 2) with hr_half | hr_gt
      · rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hr_half with rfl | hr_lt
          · exact Or.inr (Or.inl rfl)
          · exfalso; linarith [orfPhi_lt_self_Ioo hm ⟨hr_pos, hr_lt⟩]
      · rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
        · exact Or.inr (Or.inr rfl)
        · exfalso; linarith [self_lt_orfPhi_Ioo hm ⟨hr_gt, hr_lt⟩]
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨le_rfl, zero_le_one⟩, (orfPhi_zero hm1).symm⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, (orfPhi_one_half M).symm⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, (orfPhi_one hm1).symm⟩
  · intro cM hcM
    obtain ⟨hm0, hmstar, hpstar, hp_half, hset_c⟩ := hbelow cM hcM
    refine ⟨rMinus cM, rPlus cM, hm0, lt_trans hmstar hpstar, hp_half, ?_⟩
    ext r
    simp only [Set.mem_ofPred_eq, isOrfFixedPoint_iff, orfPsi_def, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hr, hfix⟩
      rcases le_or_gt r (1 / 2) with hr_half | hr_gt
      · have hmem : r ∈ ({rMinus cM, rPlus cM} : Set ℝ) := by
          rw [← hset_c]; exact ⟨⟨hr.1, hr_half⟩, hfix⟩
        rcases hmem with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
        · exact Or.inr (Or.inr rfl)
        · exfalso
          have hlt := self_lt_orfPsi_Ioo hm (le_of_lt hcM.1)
            (le_of_lt (lt_trans hcM.2 (by linarith [hcMStar.2]))) ⟨hr_gt, hr_lt⟩
          rw [orfPsi_def] at hlt; linarith
    · rintro (rfl | rfl | rfl)
      · have hmem : rMinus cM ∈ {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cM + (1 - cM) * orfPhi M r} :=
          by rw [hset_c]; exact Set.mem_insert _ _
        exact ⟨⟨hmem.1.1, le_trans hmem.1.2 (by norm_num)⟩, hmem.2⟩
      · have hmem : rPlus cM ∈ {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cM + (1 - cM) * orfPhi M r} :=
          by rw [hset_c]; exact Or.inr (Set.mem_singleton _)
        exact ⟨⟨hmem.1.1, le_trans hmem.1.2 (by norm_num)⟩, hmem.2⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, by rw [orfPhi_one hm1]; ring⟩
  · refine ⟨rStar, hrStar, ?_⟩
    ext r
    simp only [Set.mem_ofPred_eq, isOrfFixedPoint_iff, orfPsi_def, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hr, hfix⟩
      rcases le_or_gt r (1 / 2) with hr_half | hr_gt
      · left
        have hmem : r ∈ ({rStar} : Set ℝ) := by rw [← hset_star]; exact ⟨⟨hr.1, hr_half⟩, hfix⟩
        exact Set.mem_singleton_iff.mp hmem
      · rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
        · exact Or.inr rfl
        · exfalso
          have hlt := self_lt_orfPsi_Ioo hm (le_of_lt hcMStar.1)
            (by linarith [hcMStar.2]) ⟨hr_gt, hr_lt⟩
          rw [orfPsi_def] at hlt; linarith
    · rintro (rfl | rfl)
      · exact ⟨⟨le_of_lt hrStar.1, by linarith [hrStar.2]⟩, hstar_fix⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, by rw [orfPhi_one hm1]; ring⟩
  · intro cM hcM
    ext r
    simp only [Set.mem_ofPred_eq, isOrfFixedPoint_iff, orfPsi_def, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hr, hfix⟩
      rcases le_or_gt r (1 / 2) with hr_half | hr_gt
      · exfalso
        have hmem : r ∈ (∅ : Set ℝ) := by rw [← habove cM hcM]; exact ⟨⟨hr.1, hr_half⟩, hfix⟩
        exact Set.notMem_empty r hmem
      · rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
        · rfl
        · exfalso
          have hlt := self_lt_orfPsi_Ioo hm (le_of_lt (lt_trans hcMStar.1 hcM.1))
            hcM.2 ⟨hr_gt, hr_lt⟩
          rw [orfPsi_def] at hlt; linarith
    · rintro rfl
      exact ⟨⟨zero_le_one, le_rfl⟩, by rw [orfPhi_one hm1]; ring⟩

private lemma rateOpinion_eq_ite_local {M : ℕ} {cM r : ℝ} {y : MemoryState M → ℝ}
    (hysum : ∑ x : MemoryState M, y x = 1 - cM) (hr : rateA cM y = r) (o : Opinion) :
    rateOpinion cM y o = if o = .A then r else 1 - r := by
  cases o with
  | A => simp [hr]
  | B => rw [rateOpinion_B, rateB_eq_one_sub_rateA hysum, hr]; simp

private lemma stationaryProduct_appendTail_local {M : ℕ} (hm : 0 < M) (r : ℝ)
    (x : MemoryState M) (o : Opinion) :
    (if x ⟨0, hm⟩ = .A then r else 1 - r) * stationaryProduct r (appendTail x o) =
      stationaryProduct r x * (if o = .A then r else 1 - r) := by
  set f : Opinion → ℝ := fun a ↦ if a = .A then r else 1 - r
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [stationaryProduct_eq_prod, stationaryProduct_eq_prod]
  change f (x 0) * (∏ i : Fin (m + 1), f (appendTail x o i)) = (∏ i : Fin (m + 1), f (x i)) * f o
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have htail :
      (∏ i : Fin m, f (appendTail x o (Fin.castSucc i))) = ∏ i : Fin m, f (x i.succ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hne : i.1 ≠ m := Nat.ne_of_lt i.2
    congr 1; simp [appendTail_def, hne]; rfl
  have hlast : appendTail x o (Fin.last m) = o := by simp [appendTail_def]
  rw [htail, hlast]; ring

private def prefixFilterLocal {M : ℕ} (k : ℕ) (hk : k ≤ M)
    (p : Fin k → Opinion) : Finset (MemoryState M) :=
  Finset.univ.filter fun x : MemoryState M ↦ ∀ i : Fin k, x ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = p i

private lemma prefixFilterLocal_sum_induction {M : ℕ} (hm : 0 < M) (cM : ℝ)
    {y : MemoryState M → ℝ} (hysum : ∑ x : MemoryState M, y x = 1 - cM)
    (heq : IsOdeEquilibrium hm cM y) :
    ∀ (k : ℕ) (hk : k ≤ M) (p : Fin k → Opinion),
      (∑ x ∈ prefixFilterLocal k hk p, y x) = (1 - cM) * ∏ i : Fin k, rateOpinion cM y (p i) := by
  intro k; induction k with
  | zero =>
    intro hk p
    have huniv : prefixFilterLocal (M := M) 0 hk p = Finset.univ := by
      ext x; simp only [prefixFilterLocal, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact fun i ↦ Fin.elim0 i
    rw [huniv, hysum]; simp
  | succ k ih =>
    intro hk1 p; have hk : k ≤ M := Nat.le_of_succ_le hk1
    have hstep : (∑ x ∈ prefixFilterLocal (k + 1) hk1 p, y x) =
        rateOpinion cM y (p 0) *
          ∑ x ∈ prefixFilterLocal (k + 1) hk1 p, ∑ o : Opinion, y (appendTail x o) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx0 : x ⟨0, hm⟩ = p 0 := by
        simpa using (Finset.mem_filter.mp hx).2 ⟨0, Nat.zero_lt_succ k⟩
      have hode := (isOdeEquilibrium_iff hm cM y).mp heq x
      rw [odeVectorField_def, sum_preimageSet hm x y, hx0] at hode; linarith
    have hbij : (∑ x ∈ prefixFilterLocal (k + 1) hk1 p, ∑ o : Opinion, y (appendTail x o)) =
        ∑ w ∈ prefixFilterLocal k hk (Fin.tail p), y w := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun xo ↦ appendTail xo.1 xo.2)
        (fun w ↦ (updateState (p 0) w, w ⟨M - 1, Nat.sub_lt hm zero_lt_one⟩))
        ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro xo hxo; rcases Finset.mem_product.mp hxo with ⟨hx, _⟩
        rw [prefixFilterLocal, Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
        have hjne : j.1 ≠ M - 1 := by omega
        have hxj := hx.2 j.succ
        simp only [appendTail_def, hjne, ↓reduceDIte]; simpa [Fin.tail] using hxj
      · intro w hw; rw [prefixFilterLocal, Finset.mem_filter] at hw
        refine Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩, Finset.mem_univ _⟩
        rcases i with ⟨_ | j, hj⟩
        · simp
        · simpa [updateState_def, Fin.tail] using hw.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      · intro xo hxo; rcases Finset.mem_product.mp hxo with ⟨hx, _⟩
        have hx0 : xo.1 ⟨0, hm⟩ = p 0 := by
          simpa using (Finset.mem_filter.mp hx).2 ⟨0, Nat.zero_lt_succ k⟩
        refine Prod.ext ?_ (by simp [appendTail_def])
        ext i; rcases i with ⟨_ | j, hj⟩
        · simp [hx0]
        · have hjne : j ≠ M - 1 := by omega
          simp [updateState_def, appendTail_def, hjne]
      · intro w _; ext i; by_cases hi : i.1 = M - 1
        · have hfin : i = ⟨M - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext hi
          subst hfin; simp [appendTail_def]
        · simp [appendTail_def, updateState_def, hi]
    rw [hstep, hbij, ih hk (Fin.tail p), Fin.prod_univ_succ]; simp [Fin.tail]; ring

private lemma ode_equilibrium_iff_local {M : ℕ} (hm : 0 < M) {cM : ℝ} (hc0 : 0 ≤ cM)
    {y : MemoryState M → ℝ} (hy0 : ∀ x, 0 ≤ y x) (hysum : ∑ x : MemoryState M, y x = 1 - cM) :
    IsOdeEquilibrium hm cM y ↔
      ∃ r : ℝ, IsOrfFixedPoint M cM r ∧
        ∀ x : MemoryState M, y x = (1 - cM) * stationaryProduct r x := by
  have hrate_prod : ∀ r : ℝ, (∀ x : MemoryState M, y x = (1 - cM) * stationaryProduct r x) →
      rateA cM y = orfPsi M cM r := by
    intro r hy
    rw [rateA_eq_cM_add_sum_speakProbA, orfPsi_def, orfPhi_def, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hy x]; ring
  constructor
  · intro heq; set r : ℝ := rateA cM y
    have hr0 : 0 ≤ r := by
      have h1 : 0 ≤ ∑ x : MemoryState M, y x * speakProbA x :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (hy0 x) (speakProbA_nonneg x)
      have h2 := rateA_eq_cM_add_sum_speakProbA cM y; linarith
    have hr1 : r ≤ 1 := by
      have h1 : (∑ x : MemoryState M, y x * speakProbA x) ≤ ∑ x : MemoryState M, y x :=
        Finset.sum_le_sum fun x _ ↦ mul_le_of_le_one_right (hy0 x) (speakProbA_le_one x)
      have h2 := rateA_eq_cM_add_sum_speakProbA cM y; linarith
    have hy_prod : ∀ x : MemoryState M, y x = (1 - cM) * stationaryProduct r x := by
      intro x; have hM := prefixFilterLocal_sum_induction hm cM hysum heq M (le_refl M) x
      have hsing : prefixFilterLocal (M := M) M (le_refl M) x = {x} := by
        ext z; simp only [prefixFilterLocal, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun h ↦ funext fun i ↦ h i, fun h ↦ by subst h; intro i; rfl⟩
      rw [hsing, Finset.sum_singleton] at hM; rw [hM, stationaryProduct_eq_prod]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ rateOpinion_eq_ite_local hysum rfl (x i)
    refine ⟨r, (isOrfFixedPoint_iff M cM r).mpr ⟨⟨hr0, hr1⟩, ?_⟩, hy_prod⟩
    simpa [r] using hrate_prod r hy_prod
  · rw [isOdeEquilibrium_iff]; rintro ⟨r, hr, hy_prod⟩ x
    have hr_fix := ((isOrfFixedPoint_iff M cM r).mp hr).2
    have hrateA : rateA cM y = r := by rw [hrate_prod r hy_prod, ← hr_fix]
    have hsum_pre :
        (if x ⟨0, hm⟩ = .A then r else 1 - r) * ∑ o : Opinion, y (appendTail x o) = y x := by
      simp_rw [hy_prod]
      calc (if x ⟨0, hm⟩ = .A then r else 1 - r) *
              ∑ o : Opinion, (1 - cM) * stationaryProduct r (appendTail x o)
          = (1 - cM) * ∑ o : Opinion,
              ((if x ⟨0, hm⟩ = .A then r else 1 - r) * stationaryProduct r (appendTail x o)) := by
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ ↦ by ring
        _ = (1 - cM) * ∑ o : Opinion,
              (stationaryProduct r x * (if o = .A then r else 1 - r)) := by
              congr 1
              refine Finset.sum_congr rfl fun o _ ↦ stationaryProduct_appendTail_local hm r x o
        _ = (1 - cM) * stationaryProduct r x * ∑ o : Opinion, (if o = .A then r else 1 - r) := by
              rw [← Finset.mul_sum]; ring
        _ = (1 - cM) * stationaryProduct r x := by rw [sum_opinion]; simp
    rw [odeVectorField_def, sum_preimageSet hm x y, rateOpinion_eq_ite_local hysum hrateA, hsum_pre,
      neg_add_cancel]

/-- **Sections 2.4 & 3.3**: Classification of mean-field ODE equilibria on the mass simplex
`{y : MemoryState M → ℝ | (∀ x, 0 ≤ y x) ∧ ∑ x, y x = 1 - C_M}` for `M ≥ 3` and `0 ≤ C_M < 1`
via product measures `eqOfRate r := fun x ↦ (1 - C_M) * π_r(x)`. -/
theorem ode_equilibria_simplex_classification {M : ℕ} (hm : 3 ≤ M) {cM : ℝ}
    (hc0 : 0 ≤ cM) (hc1 : cM < 1) :
    let simplex : Set (MemoryState M → ℝ) :=
      {y | (∀ x, 0 ≤ y x) ∧ ∑ x : MemoryState M, y x = 1 - cM}
    let eqSet : Set (MemoryState M → ℝ) :=
      {y ∈ simplex | IsOdeEquilibrium (by omega : 0 < M) cM y}
    let eqOfRate : ℝ → MemoryState M → ℝ := fun r x ↦ (1 - cM) * stationaryProduct r x
    (cM = 0 →
      eqSet = {eqOfRate 0, eqOfRate (1 / 2), eqOfRate 1} ∧
        eqOfRate 0 ≠ eqOfRate (1 / 2) ∧ eqOfRate 0 ≠ eqOfRate 1 ∧
        eqOfRate (1 / 2) ≠ eqOfRate 1) ∧
    (cM ∈ Set.Ioo (0 : ℝ) (criticalThreshold M) →
      ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < 1 / 2 ∧
        eqSet = {eqOfRate r₁, eqOfRate r₂, eqOfRate 1} ∧
        eqOfRate r₁ ≠ eqOfRate r₂ ∧ eqOfRate r₁ ≠ eqOfRate 1 ∧ eqOfRate r₂ ≠ eqOfRate 1) ∧
    (cM = criticalThreshold M →
      ∃ rStar ∈ Set.Ioo (0 : ℝ) (1 / 2),
        eqSet = {eqOfRate rStar, eqOfRate 1} ∧ eqOfRate rStar ≠ eqOfRate 1) ∧
    (cM ∈ Set.Ioo (criticalThreshold M) 1 →
      eqSet = {eqOfRate 1}) := by
  intro simplex eqSet eqOfRate
  have h1c : 0 < 1 - cM := sub_pos.mpr hc1
  let xAllA : MemoryState M := fun _ ↦ .A
  have hcount_allA : countA xAllA = M := by
    rw [countA_def]
    have huniv : (Finset.univ.filter fun i : Fin M ↦ xAllA i = .A) = Finset.univ := by
      ext i; simp [xAllA]
    rw [huniv, Finset.card_fin]
  have hinj : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → eqOfRate r₁ = eqOfRate r₂ → r₁ = r₂ := by
    intro r₁ r₂ hr₁ hr₂ heq
    have hx := congrFun heq xAllA
    dsimp only [eqOfRate] at hx
    simp only [stationaryProduct_def, hcount_allA, Nat.sub_self, pow_zero, mul_one] at hx
    have hpow : r₁ ^ M = r₂ ^ M := mul_left_cancel₀ (ne_of_gt h1c) hx
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (pow_lt_pow_left₀ hlt hr₁ (by omega)) hpow
    · exact ne_of_gt (pow_lt_pow_left₀ hgt hr₂ (by omega)) hpow
  have hmem_simplex : ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → eqOfRate r ∈ simplex := by
    intro r hr
    refine ⟨fun x ↦ mul_nonneg (le_of_lt h1c) (stationaryProduct_nonneg hr.1 hr.2 x), ?_⟩
    dsimp only [eqOfRate]
    rw [← Finset.mul_sum, sum_stationaryProduct_eq_one, mul_one]
  have heq_char : ∀ y : MemoryState M → ℝ,
      y ∈ eqSet ↔ ∃ r : ℝ, IsOrfFixedPoint M cM r ∧ y = eqOfRate r := by
    intro y
    simp only [eqSet, simplex, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hy0, hysum⟩, heq⟩
      obtain ⟨r, hr, hprod⟩ := (ode_equilibrium_iff_local (by omega : 0 < M) hc0 hy0 hysum).mp heq
      exact ⟨r, hr, funext hprod⟩
    · rintro ⟨r, hr, rfl⟩
      have hsim := hmem_simplex ((isOrfFixedPoint_iff M cM r).mp hr).1
      exact ⟨hsim, (ode_equilibrium_iff_local (by omega : 0 < M) hc0 hsim.1 hsim.2).mpr
        ⟨r, hr, fun _ ↦ rfl⟩⟩
  obtain ⟨hclass0, hclass_below, hclass_star, hclass_above⟩ :=
    orfFixedPoints_classification_of_three_le hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    refine ⟨?_, fun h ↦ by have := hinj le_rfl (by norm_num) h; norm_num at this,
      fun h ↦ by have := hinj le_rfl zero_le_one h; norm_num at this,
      fun h ↦ by have := hinj (by norm_num) zero_le_one h; norm_num at this⟩
    ext y; rw [heq_char]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hmem : r ∈ ({0, 1 / 2, 1} : Set ℝ) := by rw [← hclass0]; exact hr
      rcases hmem with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · refine ⟨0, ?_, rfl⟩; change 0 ∈ {r : ℝ | IsOrfFixedPoint M 0 r}; rw [hclass0]; simp
      · refine ⟨1 / 2, ?_, rfl⟩; change 1 / 2 ∈ {r : ℝ | IsOrfFixedPoint M 0 r}; rw [hclass0]; simp
      · refine ⟨1, ?_, rfl⟩; change 1 ∈ {r : ℝ | IsOrfFixedPoint M 0 r}; rw [hclass0]; simp
  · intro hcM
    obtain ⟨r₁, r₂, hr₁, hr₁₂, hr₂, hset⟩ := hclass_below cM hcM
    refine ⟨r₁, r₂, hr₁, hr₁₂, hr₂, ?_,
      fun h ↦ ne_of_lt hr₁₂ (hinj (le_of_lt hr₁) (le_of_lt (lt_trans hr₁ hr₁₂)) h),
      fun h ↦ by linarith [hinj (le_of_lt hr₁) zero_le_one h],
      fun h ↦ by linarith [hinj (le_of_lt (lt_trans hr₁ hr₁₂)) zero_le_one h]⟩
    ext y; rw [heq_char]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hmem : r ∈ ({r₁, r₂, 1} : Set ℝ) := by rw [← hset]; exact hr
      rcases hmem with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · refine ⟨r₁, ?_, rfl⟩; change r₁ ∈ {r : ℝ | IsOrfFixedPoint M cM r}; rw [hset]; simp
      · refine ⟨r₂, ?_, rfl⟩; change r₂ ∈ {r : ℝ | IsOrfFixedPoint M cM r}; rw [hset]; simp
      · refine ⟨1, ?_, rfl⟩; change 1 ∈ {r : ℝ | IsOrfFixedPoint M cM r}; rw [hset]; simp
  · rintro rfl
    obtain ⟨rStar, hrStar, hset⟩ := hclass_star
    refine ⟨rStar, hrStar, ?_,
      fun h ↦ by linarith [hinj (le_of_lt hrStar.1) zero_le_one h, hrStar.2]⟩
    ext y; rw [heq_char]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hmem : r ∈ ({rStar, 1} : Set ℝ) := by rw [← hset]; exact hr
      rcases hmem with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨rStar, ?_, rfl⟩
        change rStar ∈ {r : ℝ | IsOrfFixedPoint M (criticalThreshold M) r}; rw [hset]; simp
      · refine ⟨1, ?_, rfl⟩
        change 1 ∈ {r : ℝ | IsOrfFixedPoint M (criticalThreshold M) r}; rw [hset]; simp
  · intro hcM
    have hset := hclass_above cM ⟨hcM.1, le_of_lt hcM.2⟩
    ext y; rw [heq_char]; simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hmem : r ∈ ({1} : Set ℝ) := by rw [← hset]; exact hr
      rw [Set.mem_singleton_iff.mp hmem]
    · rintro rfl
      refine ⟨1, ?_, rfl⟩; change 1 ∈ {r : ℝ | IsOrfFixedPoint M cM r}; rw [hset]; simp

/-- **Appendix B & C**: The modified `M = 2` opinion response function
`Φ^{mod}(r) = (r^2 + r) / (2 (r^2 - r + 1))` and `Ψ^{mod}_{C_M}(r) = C_M + (1 - C_M) Φ^{mod}(r)`
undergo a saddle-node bifurcation at a unique critical threshold `C_M^* ∈ (0, 1 / 2)` with three
fixed points in `[0, 1]` for `0 ≤ C_M < C_M^*`, two fixed points at `C_M = C_M^*`, and unique
fixed point `r = 1` for `C_M^* < C_M ≤ 1`. -/
theorem modM2_saddle_node_bifurcation :
    let φ : ℝ → ℝ := fun r ↦ (r ^ 2 + r) / (2 * (r ^ 2 - r + 1))
    let ψ : ℝ → ℝ → ℝ := fun cM r ↦ cM + (1 - cM) * φ r
    ∃! cMStar ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ({r ∈ Set.Icc (0 : ℝ) 1 | r = ψ 0 r} = {0, 1 / 2, 1}) ∧
      (∀ cM ∈ Set.Ioo (0 : ℝ) cMStar,
        ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < 1 / 2 ∧
          {r ∈ Set.Icc (0 : ℝ) 1 | r = ψ cM r} = {r₁, r₂, 1}) ∧
      (∃ rStar ∈ Set.Ioo (0 : ℝ) (1 / 2),
        {r ∈ Set.Icc (0 : ℝ) 1 | r = ψ cMStar r} = {rStar, 1}) ∧
      (∀ cM ∈ Set.Ioc cMStar 1,
        {r ∈ Set.Icc (0 : ℝ) 1 | r = ψ cM r} = {1}) := by
  intro φ ψ
  let φ' : ℝ → ℝ := fun r ↦ (-2 * r ^ 2 + 2 * r + 1) / (2 * (r ^ 2 - r + 1) ^ 2)
  have hden_pos : ∀ r : ℝ, 0 < r ^ 2 - r + 1 := fun r ↦ by nlinarith [sq_nonneg (r - 1 / 2)]
  have hderiv : ∀ r : ℝ, HasDerivAt φ (φ' r) r := by
    intro r
    have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 + x) (2 * r + 1) r := hp2.fun_add (hasDerivAt_id r)
    have hden : HasDerivAt (fun x : ℝ ↦ 2 * (x ^ 2 - x + 1)) (2 * (2 * r - 1)) r :=
      ((hp2.fun_sub (hasDerivAt_id r)).add_const 1).const_mul 2
    have hne : 2 * (r ^ 2 - r + 1) ≠ 0 := by linarith [hden_pos r]
    convert hnum.div hden hne using 1
    dsimp only [φ']; have hpos := hden_pos r; field_simp; ring
  have hcont' : ContinuousOn φ' (Set.Icc 0 (1 / 2)) := by
    refine ContinuousOn.div
      (((continuousOn_const.mul (continuousOn_id.pow 2)).add
        (continuousOn_const.mul continuousOn_id)).add continuousOn_const)
      (continuousOn_const.mul
        (((continuousOn_id.pow 2).sub continuousOn_id).add continuousOn_const |>.pow 2)) ?_
    intro r _; have hpos := hden_pos r; positivity
  have hmono' : StrictMonoOn φ' (Set.Ioc 0 (1 / 2)) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only [φ']
    let u₁ : ℝ := r₁ * (1 - r₁)
    let u₂ : ℝ := r₂ * (1 - r₂)
    have hu₁_lt : u₁ < u₂ := by
      dsimp only [u₁, u₂]; nlinarith [hr₁.1, hr₂.2, sub_pos.mpr hlt]
    have hu₁_bnd : 0 ≤ u₁ ∧ u₁ ≤ 1 := ⟨by dsimp only [u₁]; nlinarith [hr₁.1, hr₁.2],
      by dsimp only [u₁]; nlinarith [hr₁.1, hr₁.2]⟩
    have hu₂_bnd : 0 ≤ u₂ ∧ u₂ ≤ 1 := ⟨by dsimp only [u₂]; nlinarith [hr₂.1, hr₂.2],
      by dsimp only [u₂]; nlinarith [hr₂.1, hr₂.2]⟩
    have hd1 : 0 < 2 * (r₁ ^ 2 - r₁ + 1) ^ 2 := by have := hden_pos r₁; positivity
    have hd2 : 0 < 2 * (r₂ ^ 2 - r₂ + 1) ^ 2 := by have := hden_pos r₂; positivity
    rw [div_lt_div_iff₀ hd1 hd2]
    have hfac :
        (-2 * r₂ ^ 2 + 2 * r₂ + 1) * (2 * (r₁ ^ 2 - r₁ + 1) ^ 2) -
          (-2 * r₁ ^ 2 + 2 * r₁ + 1) * (2 * (r₂ ^ 2 - r₂ + 1) ^ 2) =
        2 * (u₂ - u₁) * (4 - u₁ - u₂ - 2 * u₁ * u₂) := by
      dsimp only [u₁, u₂]; ring
    have h4 : 0 < 4 - u₁ - u₂ - 2 * u₁ * u₂ := by
      nlinarith [hu₁_bnd.1, hu₁_bnd.2, hu₂_bnd.1, hu₂_bnd.2]
    linarith [mul_pos (mul_pos (by positivity : (0 : ℝ) < 2) (sub_pos.mpr hu₁_lt)) h4]
  have hphi0 : φ 0 = 0 := by dsimp only [φ]; norm_num
  have hphihalf : φ (1 / 2) = 1 / 2 := by dsimp only [φ]; norm_num
  have hphi1 : φ 1 = 1 := by dsimp only [φ]; norm_num
  obtain ⟨cMStar, ⟨hcMStar, ⟨rStar, ⟨hrStar, ⟨rMinus, rPlus, hbelow, ⟨hstar_fix, hset_star⟩,
    habove, _⟩⟩, _⟩⟩, _⟩ := saddle_node_bifurcation
    (Φ := φ) (Φ' := φ') (fun r _ ↦ (hderiv r).hasDerivWithinAt) hcont' hphi0 hphihalf
    (fun r hr ↦ ⟨div_pos (by nlinarith [hr.1]) (by linarith [hden_pos r]),
      div_pos (by nlinarith [hr.1, hr.2]) (by have := hden_pos r; positivity)⟩)
    hmono'
  have hlt_half : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), φ r < r := by
    intro r hr; dsimp only [φ]; rw [div_lt_iff₀ (by linarith [hden_pos r])]
    have hfac : r * (2 * (r ^ 2 - r + 1)) - (r ^ 2 + r) = r * (1 - r) * (1 - 2 * r) := by ring
    have hpos : 0 < r * (1 - r) * (1 - 2 * r) :=
      mul_pos (mul_pos hr.1 (by linarith [hr.2])) (by linarith [hr.2])
    linarith
  have hgt_half : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1, r < φ r := by
    intro r hr; dsimp only [φ]; rw [lt_div_iff₀ (by linarith [hden_pos r])]
    have hfac : (r ^ 2 + r) - r * (2 * (r ^ 2 - r + 1)) = r * (1 - r) * (2 * r - 1) := by ring
    have hpos : 0 < r * (1 - r) * (2 * r - 1) :=
      mul_pos (mul_pos (by linarith [hr.1]) (by linarith [hr.2])) (by linarith [hr.1])
    linarith
  have hpsi_gt : ∀ {cM r : ℝ}, 0 ≤ cM → cM ≤ 1 → r ∈ Set.Ioo (1 / 2 : ℝ) 1 → r < ψ cM r := by
    intro cM r hc0 hc1 hr; dsimp only [ψ]
    rcases eq_or_lt_of_le hc1 with rfl | hc1'
    · linarith [hr.2]
    · nlinarith [hgt_half r hr, sub_pos.mpr hc1', sub_nonneg.mpr (le_of_lt hr.2)]
  refine ⟨cMStar, ⟨hcMStar, ?_, ?_, ?_, ?_⟩, ?_⟩
  · ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, ψ, zero_add, sub_zero, one_mul,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hr0, hr1⟩, hfix⟩
      rcases le_or_gt r (1 / 2) with hr_half | hr_gt
      · rcases eq_or_lt_of_le hr0 with rfl | hr_pos
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hr_half with rfl | hr_lt
          · exact Or.inr (Or.inl rfl)
          · exfalso; linarith [hlt_half r ⟨hr_pos, hr_lt⟩]
      · rcases eq_or_lt_of_le hr1 with rfl | hr_lt
        · exact Or.inr (Or.inr rfl)
        · exfalso; linarith [hgt_half r ⟨hr_gt, hr_lt⟩]
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨le_rfl, zero_le_one⟩, hphi0.symm⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, hphihalf.symm⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, hphi1.symm⟩
  · intro cM hcM
    obtain ⟨hm0, hmstar, hpstar, hp_half, hset_c⟩ := hbelow cM hcM
    refine ⟨rMinus cM, rPlus cM, hm0, lt_trans hmstar hpstar, hp_half, ?_⟩
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, ψ, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hr0, hr1⟩, hfix⟩
      rcases le_or_gt r (1 / 2) with hr_half | hr_gt
      · have hmem : r ∈ ({rMinus cM, rPlus cM} : Set ℝ) := by
          rw [← hset_c]; exact ⟨⟨hr0, hr_half⟩, hfix⟩
        rcases hmem with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hr1 with rfl | hr_lt
        · exact Or.inr (Or.inr rfl)
        · exfalso
          have hlt := hpsi_gt (le_of_lt hcM.1)
            (le_of_lt (lt_trans hcM.2 (by linarith [hcMStar.2]))) ⟨hr_gt, hr_lt⟩
          dsimp only [ψ] at hlt; linarith
    · rintro (rfl | rfl | rfl)
      · have hmem : rMinus cM ∈ {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cM + (1 - cM) * φ r} := by
          rw [hset_c]; exact Set.mem_insert _ _
        exact ⟨⟨hmem.1.1, le_trans hmem.1.2 (by norm_num)⟩, hmem.2⟩
      · have hmem : rPlus cM ∈ {r ∈ Set.Icc (0 : ℝ) (1 / 2) | r = cM + (1 - cM) * φ r} := by
          rw [hset_c]; exact Or.inr (Set.mem_singleton _)
        exact ⟨⟨hmem.1.1, le_trans hmem.1.2 (by norm_num)⟩, hmem.2⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, by rw [hphi1]; ring⟩
  · refine ⟨rStar, hrStar, ?_⟩
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, ψ, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hr0, hr1⟩, hfix⟩
      rcases le_or_gt r (1 / 2) with hr_half | hr_gt
      · left
        have hmem : r ∈ ({rStar} : Set ℝ) := by rw [← hset_star]; exact ⟨⟨hr0, hr_half⟩, hfix⟩
        exact Set.mem_singleton_iff.mp hmem
      · rcases eq_or_lt_of_le hr1 with rfl | hr_lt
        · exact Or.inr rfl
        · exfalso
          have hlt := hpsi_gt (le_of_lt hcMStar.1) (by linarith [hcMStar.2]) ⟨hr_gt, hr_lt⟩
          dsimp only [ψ] at hlt; linarith
    · rintro (rfl | rfl)
      · exact ⟨⟨le_of_lt hrStar.1, by linarith [hrStar.2]⟩, hstar_fix⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, by rw [hphi1]; ring⟩
  · intro cM hcM
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, ψ, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hr0, hr1⟩, hfix⟩
      rcases le_or_gt r (1 / 2) with hr_half | hr_gt
      · exfalso
        have hmem : r ∈ (∅ : Set ℝ) := by rw [← habove cM hcM]; exact ⟨⟨hr0, hr_half⟩, hfix⟩
        exact Set.notMem_empty r hmem
      · rcases eq_or_lt_of_le hr1 with rfl | hr_lt
        · rfl
        · exfalso
          have hlt := hpsi_gt (le_of_lt (lt_trans hcMStar.1 hcM.1)) hcM.2 ⟨hr_gt, hr_lt⟩
          dsimp only [ψ] at hlt; linarith
    · rintro rfl
      exact ⟨⟨zero_le_one, le_rfl⟩, by rw [hphi1]; ring⟩
  · rintro cMStar' ⟨hcMStar'_ioo, _, _, ⟨rStar', hrStar', hset'⟩, habove'⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : rStar ∈ ({1} : Set ℝ) := by
        rw [← habove' cMStar ⟨hlt, le_of_lt (lt_trans hcMStar.2 (by norm_num))⟩]
        exact ⟨⟨le_of_lt hrStar.1, by linarith [hrStar.2]⟩, hstar_fix⟩
      rw [Set.mem_singleton_iff] at hmem; linarith [hrStar.2]
    · have hmem' : rStar' ∈ ({rStar', 1} : Set ℝ) := Set.mem_insert _ _
      rw [← hset'] at hmem'
      have hemp : rStar' ∈ (∅ : Set ℝ) := by
        rw [← habove cMStar' ⟨hgt, le_of_lt (lt_trans hcMStar'_ioo.2 (by norm_num))⟩]
        exact ⟨Set.Ioo_subset_Icc_self hrStar', hmem'.2⟩
      exact Set.notMem_empty rStar' hemp

/-! ### Section 3.3: Odd-Even Threshold Doubling and Large-`M` Asymptotics -/

/-- **Sections 3.1 & 3.3**: For every even memory bank length `M ≥ 2`, the critical committed
minority threshold coincides with that for `M - 1`: `C_M^*(M) = C_M^*(M - 1)`. -/
theorem criticalThreshold_even_eq_pred {M : ℕ} (hm : 2 ≤ M) (heven : Even M) :
    criticalThreshold M = criticalThreshold (M - 1) := by
  rw [criticalThreshold_def, criticalThreshold_def]
  congr 1; ext cM
  simp only [Set.mem_ofPred_eq, isOrfFixedPoint_iff, orfPsi_even_eq_pred hm heven]

/-- **Section 3.3**: As the memory bank length `M → ∞`, the critical tipping threshold converges
to `1 / 2`: `lim_{M → ∞} C_M^*(M) = 1 / 2`. -/
theorem tendsto_criticalThreshold_one_half :
    Tendsto criticalThreshold atTop (𝓝 (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  let r₀ : ℝ := 1 / 2 - δ
  have hr₀_ico : r₀ ∈ Set.Ico (0 : ℝ) (1 / 2) := by
    dsimp only [r₀]; exact ⟨by linarith, by linarith⟩
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  have hlim_phi : Tendsto (fun M : ℕ ↦ orfPhi M r₀) atTop (𝓝 0) :=
    tendsto_orfPhi_zero_of_lt_one_half hr₀_ico
  let c₀ : ℕ → ℝ := fun M ↦ (r₀ - orfPhi M r₀) / (1 - orfPhi M r₀)
  have hlim_c : Tendsto c₀ atTop (𝓝 r₀) := by
    have hnum : Tendsto (fun M : ℕ ↦ r₀ - orfPhi M r₀) atTop (𝓝 (r₀ - 0)) :=
      tendsto_const_nhds.sub hlim_phi
    have hden : Tendsto (fun M : ℕ ↦ 1 - orfPhi M r₀) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hlim_phi
    rw [sub_zero] at hnum hden
    convert hnum.div hden one_ne_zero using 1
    rw [div_one]
  have hev_phi : ∀ᶠ M : ℕ in atTop, orfPhi M r₀ < r₀ :=
    hlim_phi.eventually (Iio_mem_nhds hr₀_pos)
  have hev_c : ∀ᶠ M : ℕ in atTop, 1 / 2 - ε < c₀ M :=
    hlim_c.eventually (Ioi_mem_nhds (by dsimp only [r₀]; linarith))
  rw [eventually_atTop] at hev_phi hev_c
  rcases hev_phi with ⟨M₁, hM₁⟩
  rcases hev_c with ⟨M₂, hM₂⟩
  refine ⟨max 3 (max M₁ M₂), fun M hM ↦ ?_⟩
  have hm3 : 3 ≤ M := le_trans (le_max_left _ _) hM
  have hphi_lt : orfPhi M r₀ < r₀ :=
    hM₁ M (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
  have hc_gt : 1 / 2 - ε < c₀ M :=
    hM₂ M (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM)
  have hden_pos : 0 < 1 - orfPhi M r₀ := by linarith [hr₀_ico.2]
  have hc₀_nn : 0 ≤ c₀ M := div_nonneg (sub_nonneg.mpr (le_of_lt hphi_lt)) (le_of_lt hden_pos)
  have hc₀_le1 : c₀ M ≤ 1 := by
    dsimp only [c₀]; rw [div_le_one hden_pos]; linarith [hr₀_ico.2]
  have hfix : r₀ = orfPsi M (c₀ M) r₀ := by
    have hd : 1 - orfPhi M r₀ ≠ 0 := ne_of_gt hden_pos
    rw [orfPsi_def]; dsimp only [c₀]; field_simp; ring
  have hc₀_mem :
      c₀ M ∈ {cM ∈ Set.Icc (0 : ℝ) 1 | ∃ r ∈ Set.Ico (0 : ℝ) 1, IsOrfFixedPoint M cM r} :=
    ⟨⟨hc₀_nn, hc₀_le1⟩, r₀, ⟨hr₀_ico.1, lt_trans hr₀_ico.2 (by norm_num)⟩,
      (isOrfFixedPoint_iff M (c₀ M) r₀).mpr
        ⟨⟨hr₀_ico.1, le_of_lt (lt_trans hr₀_ico.2 (by norm_num))⟩, hfix⟩⟩
  have hc₀_le_crit : c₀ M ≤ criticalThreshold M := by
    rw [criticalThreshold_def]
    exact le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ hc₀_mem
  have hcrit_lt : criticalThreshold M < 1 / 2 := (criticalThreshold_mem_Ioo hm3).2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Exact `M = 3` Threshold and Appendix C Endpoint Counterexamples -/

private lemma orfPhi_three_eq (r : ℝ) : orfPhi 3 r = 3 * r ^ 2 - 2 * r ^ 3 := by
  have h := orfPhi_odd_eq_sum 1 r
  have hset : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
  rw [hset, Finset.sum_pair (by decide)] at h
  norm_num at h
  linarith

private lemma orfPhi_three_deriv (r : ℝ) :
    HasDerivAt (orfPhi 3) (6 * r * (1 - r)) r := by
  convert orfPhi_odd_hasDerivAt 1 r using 1
  norm_num; ring

private lemma orfPsi_three_sub_self (cM r : ℝ) :
    orfPsi 3 cM r - r = (1 - r) * (cM - (1 - cM) * r * (1 - 2 * r)) := by
  rw [orfPsi_def, orfPhi_three_eq]; ring

/-- Exact critical tipping threshold for memory bank length `M = 3`: `C_M^*(3) = 1 / 9`. -/
theorem criticalThreshold_three_eq : criticalThreshold 3 = 1 / 9 := by
  have hset :
      {cM ∈ Set.Icc (0 : ℝ) 1 | ∃ r ∈ Set.Ico (0 : ℝ) 1, IsOrfFixedPoint 3 cM r} =
        Set.Icc (0 : ℝ) (1 / 9) := by
    ext cM
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, isOrfFixedPoint_iff]
    constructor
    · rintro ⟨⟨hc0, _⟩, r, ⟨hr0, hr1⟩, _, hfix⟩
      refine ⟨hc0, ?_⟩
      have hsub : orfPsi 3 cM r - r = 0 := by linarith
      rw [orfPsi_three_sub_self] at hsub
      have hquad : cM - (1 - cM) * r * (1 - 2 * r) = 0 :=
        (mul_eq_zero.mp hsub).resolve_left (by linarith)
      have hsq : 0 ≤ (1 - cM) * (4 * r - 1) ^ 2 :=
        mul_nonneg (by linarith [‹cM ≤ 1›]) (sq_nonneg _)
      linarith
    · rintro ⟨hc0, hc9⟩
      refine ⟨⟨hc0, by linarith⟩, ?_⟩
      rcases eq_or_lt_of_le hc9 with rfl | hc_lt
      · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [orfPsi_def, orfPhi_three_eq]; norm_num
      · have h1c_pos : 0 < 1 - cM := by linarith
        have h9c_pos : 0 < 1 - 9 * cM := by linarith
        let disc : ℝ := (1 - cM) * (1 - 9 * cM)
        let r : ℝ := ((1 - cM) - Real.sqrt disc) / (4 * (1 - cM))
        have hdisc_pos : 0 < disc := mul_pos h1c_pos h9c_pos
        have hsqrt_le : Real.sqrt disc ≤ 1 - cM := by
          rw [Real.sqrt_le_left (le_of_lt h1c_pos)]
          dsimp only [disc]; nlinarith
        have hsqrt_sq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt (le_of_lt hdisc_pos)
        have h4c : 0 < 4 * (1 - cM) := by linarith
        have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hsqrt_le) (le_of_lt h4c)
        have hr4 : r < 1 / 4 := by
          dsimp only [r]; rw [div_lt_div_iff₀ h4c (by norm_num : (0 : ℝ) < 4)]
          nlinarith [Real.sqrt_pos.mpr hdisc_pos]
        refine ⟨r, ⟨hr0, by linarith⟩, ⟨hr0, by linarith⟩, ?_⟩
        have hsub : orfPsi 3 cM r - r = 0 := by
          rw [orfPsi_three_sub_self]
          have hq : cM - (1 - cM) * r * (1 - 2 * r) = 0 := by
            have h1c_ne : 1 - cM ≠ 0 := ne_of_gt h1c_pos
            dsimp only [r]; field_simp
            have hpoly :
                16 * cM * (1 - cM) -
                  ((1 - cM) - Real.sqrt disc) * (4 * (1 - cM) - 2 * ((1 - cM) - Real.sqrt disc)) =
                2 * (Real.sqrt disc ^ 2 - disc) := by
              dsimp only [disc]; ring
            linarith [hpoly, hsqrt_sq]
          rw [hq, mul_zero]
        linarith
  rw [criticalThreshold_def, hset, csSup_Icc (by norm_num : (0 : ℝ) ≤ 1 / 9)]

/-- **Errata verification (`Appendix C`, `Theorem C.1`)**:
For `M = 3`, the unique critical fixed point of `Ψ_{C_M^*(3)}` in `[0, 1 / 2]` is `r^* = 1 / 4`,
which satisfies `Ψ_{1/9}(1 / 4) = 1 / 4`, whereas `1 / 4 ≠ C_M^*(3) = 1 / 9` and
`Ψ_{1/9}(C_M^*(3)) ≠ 1 / 4`. -/
theorem errata_M3_critical_limit_ne_threshold :
    (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    orfPsi 3 (1 / 9) (1 / 4) = 1 / 4 ∧
    (∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), r = orfPsi 3 (1 / 9) r ↔ r = 1 / 4) ∧
    (1 / 4 : ℝ) ≠ criticalThreshold 3 ∧
    orfPsi 3 (1 / 9) (criticalThreshold 3) ≠ 1 / 4 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · rw [orfPsi_def, orfPhi_three_eq]; norm_num
  · intro r hr
    constructor
    · intro hfix
      have hsub : orfPsi 3 (1 / 9) r - r = 0 := by linarith
      rw [orfPsi_three_sub_self] at hsub
      have hquad : 1 / 9 - (1 - 1 / 9) * r * (1 - 2 * r) = 0 :=
        (mul_eq_zero.mp hsub).resolve_left (by linarith [hr.2])
      have hsq : (4 * r - 1) ^ 2 = 0 := by linarith
      have hlin : 4 * r - 1 = 0 := sq_eq_zero_iff.mp hsq
      linarith
    · rintro rfl
      rw [orfPsi_def, orfPhi_three_eq]; norm_num
  · rw [criticalThreshold_three_eq]; norm_num
  · rw [criticalThreshold_three_eq, orfPsi_def, orfPhi_three_eq]; norm_num

/-- **Errata verification (`Appendix C`, `Theorem C.1`)**:
For `M = 3`, any lower branch function `r_- : ℝ → ℝ` on `[0, 1 / 9]` satisfying `r_-(1 / 9) = 1 / 4`
and `r_-(C_M) = Ψ_{C_M}(r_-(C_M))` with `r_-(C_M) ∈ [0, 1 / 4]` fails to be differentiable within
`(-∞, 1 / 9]` at `C_M^*(3) = 1 / 9`. -/
theorem errata_M3_branch_not_differentiable_at_threshold {rMinus : ℝ → ℝ}
    (hat : rMinus (1 / 9) = 1 / 4)
    (hbranch : ∀ cM ∈ Set.Icc (0 : ℝ) (1 / 9),
      rMinus cM ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ rMinus cM = orfPsi 3 cM (rMinus cM)) :
    ¬ DifferentiableWithinAt ℝ rMinus (Set.Iic (1 / 9)) (1 / 9) := by
  let g₃ : ℝ → ℝ := fun r ↦ (r - orfPhi 3 r) / (1 - orfPhi 3 r)
  have hden_pos : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 4), 0 < 1 - orfPhi 3 r := by
    intro r hr; rw [orfPhi_three_eq]; nlinarith [hr.1, hr.2]
  have hg₃_deriv : HasDerivWithinAt g₃ 0 (Set.Icc 0 (1 / 4)) (1 / 4) := by
    have hnum : HasDerivWithinAt (fun r ↦ r - orfPhi 3 r) (1 - 6 * (1 / 4) * (1 - 1 / 4))
        (Set.Icc 0 (1 / 4)) (1 / 4) :=
      (hasDerivWithinAt_id (1 / 4 : ℝ) _).fun_sub (orfPhi_three_deriv (1 / 4)).hasDerivWithinAt
    have hden : HasDerivWithinAt (fun r ↦ 1 - orfPhi 3 r) (-(6 * (1 / 4) * (1 - 1 / 4)))
        (Set.Icc 0 (1 / 4)) (1 / 4) := by
      simpa using (hasDerivWithinAt_const (1 / 4 : ℝ) _ (1 : ℝ)).fun_sub
        (orfPhi_three_deriv (1 / 4)).hasDerivWithinAt
    have hd : 1 - orfPhi 3 (1 / 4) ≠ 0 := ne_of_gt (hden_pos (1 / 4) ⟨by norm_num, le_rfl⟩)
    convert hnum.div hden hd using 1
    rw [orfPhi_three_eq]; norm_num
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) (1 / 9)) (1 / 9) :=
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 9)) (1 / 9) ⟨by norm_num, le_rfl⟩
  intro hdiff
  refine not_differentiableWithinAt_of_local_left_inverse_hasDerivWithinAt_zero
    (f := g₃) (g := rMinus) (a := 1 / 9) (s := Set.Icc 0 (1 / 9)) (t := Set.Icc 0 (1 / 4))
    ⟨by norm_num, le_rfl⟩ huniq ?_ (fun cM hcM ↦ (hbranch cM hcM).1) ?_
    (hdiff.mono Set.Icc_subset_Iic_self)
  · rw [hat]; exact hg₃_deriv
  · filter_upwards [self_mem_nhdsWithin] with cM hcM
    obtain ⟨hm_mem, hfix⟩ := hbranch cM hcM
    have hd : 1 - orfPhi 3 (rMinus cM) ≠ 0 := ne_of_gt (hden_pos (rMinus cM) hm_mem)
    change g₃ (rMinus cM) = cM
    dsimp only [g₃]
    rw [div_eq_iff hd]
    rw [orfPsi_def] at hfix
    linarith

end Papers.arxiv_2407_20451
