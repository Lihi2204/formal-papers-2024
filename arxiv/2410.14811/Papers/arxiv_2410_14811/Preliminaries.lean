module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Luner, Benjamin Grimmer, "Performance
   Estimation for Smooth and Strongly Convex Sets", arXiv:2410.14811,
   https://arxiv.org/abs/2410.14811, DOI: https://doi.org/10.1007/s10107-026-02373-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14811.Defs

import PaperLib.Geometry.Convex.SupportFunction
import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Equivalent Characterizations of Smooth and Strongly Convex Sets

Formalization of `Prop:SmoothProperties` (Proposition 1 / Liu & Grimmer), `Prop:SCProperties`
(Proposition 2 / Goncharov & Ivanov), `Lem:SmoothDiam` (Lemma 1), and `Lem:SmoothSCParam`
(Lemma 2) from Section 2, together with formal counterexamples
documenting the properness (`C ≠ Set.univ`) / boundedness requirement in `Prop:SCProperties`.

## Main declarations

- `Papers.arxiv_2410_14811.IsSmoothSet.mono_normal`: cocoercivity of unit normals on smooth sets
  in arbitrary inner product spaces.
- `Papers.arxiv_2410_14811.isSmoothSet_tfae`: three-way equivalence (`Prop:SmoothProperties`) for
  `0 < β ≤ ∞` in finite-dimensional Hilbert spaces.
- `Papers.arxiv_2410_14811.isStronglyConvexSet_univ_not_exists_add_closedBall`,
  `Papers.arxiv_2410_14811.not_isStronglyConvexSet_Iic_zero_and_not_exists_add_closedBall`:
  counterexamples on `ℝ` (`C = Set.univ` and `C = Set.Iic 0`) showing `C ≠ Set.univ` is sharp in
  `Prop:SCProperties`.
- `Papers.arxiv_2410_14811.isStronglyConvexSet_iff_exists_add_eq_closedBall`,
  `Papers.arxiv_2410_14811.isStronglyConvexSet_tfae`: repaired characterization and three-way
  equivalence (`Prop:SCProperties`).
- `Papers.arxiv_2410_14811.isSmoothSet_and_diam_le_iff` (`Lem:SmoothDiam`),
  `Papers.arxiv_2410_14811.isStronglyConvexSet_and_isSmoothSet_iff` (`Lem:SmoothSCParam`).

## Source correspondence

- `Preliminaries.tex`:
  `\label{Prop:SmoothProperties}`,
  `\label{Lem:SmoothSCParam}`.

## Formalization Notes

- `Prop:SCProperties` (`Preliminaries.tex`, lines 116–127, `arXiv:2410.14811`): for `0 < α < ∞`,
  `C = Set.univ` has empty boundary (`frontier Set.univ = ∅`), satisfying conditions (1) and (2)
  vacuously while failing condition (3) (`C₀ + Set.univ` is either `∅` or `Set.univ`, never
  `B(0, 1 / α)`). Adding `C ≠ Set.univ` repairs `(1) ↔ (2) ↔ (3)` unconditionally (any proper
  closed convex set with condition (1) or (2) is automatically bounded); see
  `README.md#formalization-notes`.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2410_14811

section SetHelpers

private lemma isClosed_add_compact {E : Type*} [NormedAddCommGroup E]
    {C K : Set E} (hC : IsClosed C) (hK : IsCompact K) : IsClosed (C + K) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hux
  choose c hc k hk hck using fun n ↦ Set.mem_add.1 (hu n)
  obtain ⟨k₀, hk₀, φ, hφ, hkφ⟩ := hK.tendsto_subseq hk
  have hcφ : Tendsto (c ∘ φ) atTop (𝓝 (x - k₀)) := by
    have h1 : c ∘ φ = fun n ↦ u (φ n) - k (φ n) := funext fun n ↦ eq_sub_of_add_eq (hck (φ n))
    rw [h1]
    exact (hux.comp hφ.tendsto_atTop).sub hkφ
  exact ⟨x - k₀, hC.mem_of_tendsto hcφ (Eventually.of_forall fun n ↦ hc (φ n)),
    k₀, hk₀, sub_add_cancel x k₀⟩

private lemma closedBall_zero_add_closedBall_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    Metric.closedBall (0 : E) r₁ + Metric.closedBall (0 : E) r₂ =
      Metric.closedBall (0 : E) (r₁ + r₂) := by
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [mem_closedBall_zero_iff] at ha hb ⊢
    exact (norm_add_le a b).trans (add_le_add ha hb)
  · rw [mem_closedBall_zero_iff] at hx
    rcases (add_nonneg hr₁ hr₂).eq_or_lt with h0 | hpos
    · have hr10 : r₁ = 0 := by linarith
      have hr20 : r₂ = 0 := by linarith
      have hx0 : x = 0 := norm_le_zero_iff.1 (by linarith : ‖x‖ ≤ 0)
      subst hr10 hr20 hx0
      exact ⟨0, by simp, 0, by simp, by simp⟩
    · refine ⟨(r₁ / (r₁ + r₂)) • x, ?_, (r₂ / (r₁ + r₂)) • x, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr₁ hpos.le)]
        exact (mul_le_mul_of_nonneg_left hx (div_nonneg hr₁ hpos.le)).trans_eq
          (div_mul_cancel₀ r₁ hpos.ne')
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr₂ hpos.le)]
        exact (mul_le_mul_of_nonneg_left hx (div_nonneg hr₂ hpos.le)).trans_eq
          (div_mul_cancel₀ r₂ hpos.ne')
      · dsimp only
        rw [← add_smul, ← add_div, div_self hpos.ne', one_smul]

private lemma isClosed_deltaInterior {E : Type*} [NormedAddCommGroup E]
    (δ : ℝ) {C : Set E} (hC : IsClosed C) : IsClosed (deltaInterior δ C) := by
  have heq : deltaInterior δ C =
      ⋂ u ∈ Metric.closedBall (0 : E) δ, (fun x : E ↦ x + u) ⁻¹' C := by
    ext x
    simp only [mem_deltaInterior_iff, mem_iInter, mem_preimage, mem_closedBall_zero_iff]
    refine ⟨fun h u hu ↦ h (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu),
      fun h y hy ↦ ?_⟩
    have hy' : ‖y - x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    simpa [add_sub_cancel] using h (y - x) hy'
  rw [heq]
  exact isClosed_biInter fun u _ ↦ hC.preimage (continuous_id.add continuous_const)

private lemma convex_deltaInterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) {C : Set E} (hC : Convex ℝ C) : Convex ℝ (deltaInterior δ C) := by
  intro x hx y hy a b ha hb hab
  rw [mem_deltaInterior_iff] at hx hy ⊢
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  set u : E := z - (a • x + b • y)
  have hu : ‖u‖ ≤ δ := hz
  have hxu : x + u ∈ C := hx (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
  have hyu : y + u ∈ C := hy (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
  have hcomb : a • (x + u) + b • (y + u) = z := by
    calc a • (x + u) + b • (y + u) = (a • x + b • y) + (a + b) • u := by module
      _ = (a • x + b • y) + u := by rw [hab, one_smul]
      _ = z := add_sub_cancel _ _
  exact hcomb ▸ hC hxu hyu ha hb hab

private lemma exists_frontier_and_unit_normal_of_notMem {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C)
    {y : E} (hy : y ∉ C) :
    ∃ z ∈ frontier C, ∃ n ∈ Optimization.normalCone C z,
      ‖n‖ = 1 ∧ z = Optimization.metricProj C y ∧ y - z = ‖y - z‖ • n := by
  set z : E := Optimization.metricProj C y
  have hzC : z ∈ C := Optimization.metricProj_mem hne hcl hcv y
  have hyz_ne : y - z ≠ 0 := fun h ↦ hy (sub_eq_zero.1 h ▸ hzC)
  have hd_pos : 0 < ‖y - z‖ := norm_pos_iff.2 hyz_ne
  set n : E := ‖y - z‖⁻¹ • (y - z)
  have hn1 : ‖n‖ = 1 := by
    dsimp only [n]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  have hn_cone : n ∈ Optimization.normalCone C z := by
    refine ⟨hzC, fun w hw ↦ ?_⟩
    dsimp only [n]
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hd_pos.le)
      (Optimization.inner_sub_metricProj_le_zero hne hcl hcv y hw)
  have hz_front : z ∈ frontier C := by
    refine ⟨hcl.closure_eq.symm ▸ hzC, fun hz_int ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz_int)
    have hmem : z + (ε / 2) • n ∈ C := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn1, mul_one,
        Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
    have hineq := hn_cone.2 (z + (ε / 2) • n) hmem
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn1] at hineq
    linarith
  refine ⟨z, hz_front, n, hn_cone, hn1, rfl, ?_⟩
  dsimp only [n]
  rw [smul_inv_smul₀ hd_pos.ne']

private lemma exists_frontier_unit_normal_along_dir {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C)
    (hproper : C ≠ Set.univ) :
    ∃ z ∈ frontier C, ∃ n ∈ Optimization.normalCone C z, ‖n‖ = 1 := by
  have hex : ∃ y : E, y ∉ C := by
    by_contra hall; push Not at hall; exact hproper (Set.eq_univ_of_forall hall)
  obtain ⟨y, hy⟩ := hex
  obtain ⟨z, hz, n, hn, hn1, -, -⟩ :=
    exists_frontier_and_unit_normal_of_notMem hne hcl hcv hy
  exact ⟨z, hz, n, hn, hn1⟩

private lemma normalCone_add_closedBall_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C₀ : Set E} {r : ℝ} (hr : 0 < r) {z n : E}
    (hn1 : ‖n‖ = 1) (hz : z ∈ C₀ + Metric.closedBall (0 : E) r)
    (hn : n ∈ Optimization.normalCone (C₀ + Metric.closedBall (0 : E) r) z) :
    z - r • n ∈ C₀ ∧ n ∈ Optimization.normalCone C₀ (z - r • n) := by
  rcases Set.mem_add.1 hz with ⟨c, hc, u, hu, hcu⟩
  rw [mem_closedBall_zero_iff] at hu
  have h1 : ⟪n, (c + r • n) - z⟫_ℝ ≤ 0 :=
    hn.2 (c + r • n) ⟨c, hc, r • n, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, hn1, mul_one], rfl⟩
  have hsub : (c + r • n) - z = r • n - u := by rw [← hcu]; abel
  rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn1] at h1
  have hnu : r ≤ ⟪n, u⟫_ℝ := by linarith
  have hnorm_sq : ‖u - r • n‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm n u, norm_smul,
      Real.norm_of_nonneg hr.le, hn1, mul_one]
    nlinarith [norm_nonneg u]
  have hur : u = r • n := sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (u - r • n)]))
  have hcz : z - r • n = c := by rw [← hcu, hur]; abel
  rw [hcz]
  refine ⟨hc, hc, fun y hy ↦ ?_⟩
  have h2 := hn.2 (y + r • n) ⟨y, hy, r • n, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, hn1, mul_one], rfl⟩
  have hdiff : (y + r • n) - z = y - c := by rw [← hcu, hur]; abel
  rwa [hdiff] at h2

end SetHelpers

section SmoothProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Normal-cone cocoercivity for smooth sets** (`Prop:SmoothProperties` `(1) → (2)`):
for any `β`-smooth set `C` (`0 < β ≤ ∞`), unit normals `n₁ ∈ N_C(z₁)` and `n₂ ∈ N_C(z₂)` satisfy
`⟪z₁ - z₂, n₁ - n₂⟫_ℝ ≥ β⁻¹.toReal * ‖n₁ - n₂‖ ^ 2`. -/
theorem IsSmoothSet.mono_normal {β : ℝ≥0∞} {C : Set E} (hC : IsSmoothSet β C)
    {z₁ z₂ n₁ n₂ : E} (hz₁ : z₁ ∈ frontier C) (hz₂ : z₂ ∈ frontier C)
    (hn₁ : n₁ ∈ Optimization.normalCone C z₁) (hn₂ : n₂ ∈ Optimization.normalCone C z₂)
    (h1 : ‖n₁‖ = 1) (h2 : ‖n₂‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : ENNReal.ofReal r ≤ β⁻¹) :
    r * ‖n₁ - n₂‖ ^ 2 ≤ ⟪z₁ - z₂, n₁ - n₂⟫_ℝ := by
  rw [isSmoothSet_def] at hC
  have hb1 : Metric.closedBall (z₁ - r • n₁) r ⊆ C := hC.2.2.2 r hr0 hr z₁ hz₁ n₁ hn₁ h1
  have hb2 : Metric.closedBall (z₂ - r • n₂) r ⊆ C := hC.2.2.2 r hr0 hr z₂ hz₂ n₂ hn₂ h2
  have hp1 : z₂ - r • n₂ + r • n₁ ∈ C := hb2 <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr0, h1, mul_one]
  have hp2 : z₁ - r • n₁ + r • n₂ ∈ C := hb1 <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr0, h2, mul_one]
  have hi1 := hn₁.2 _ hp1
  have hi2 := hn₂.2 _ hp2
  have hd1 : z₂ - r • n₂ + r • n₁ - z₁ = -(z₁ - z₂) + r • (n₁ - n₂) := by module
  have hd2 : z₁ - r • n₁ + r • n₂ - z₂ = (z₁ - z₂) - r • (n₁ - n₂) := by module
  rw [hd1, inner_add_right, inner_neg_right, real_inner_smul_right] at hi1
  rw [hd2, inner_sub_right, real_inner_smul_right] at hi2
  have hsum : r * ⟪n₁ - n₂, n₁ - n₂⟫_ℝ ≤ ⟪n₁ - n₂, z₁ - z₂⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left]
    linarith
  rw [real_inner_self_eq_norm_sq, real_inner_comm (z₁ - z₂) (n₁ - n₂)] at hsum
  exact hsum

/-- **Proposition 1 (`Prop:SmoothProperties`, Liu & Grimmer)** for `0 < β ≤ ∞`:
for any nonempty closed convex set `C` in a finite-dimensional real inner product space `E`,
the following are equivalent (`r = β⁻¹.toReal`):
1. `C` is `β`-smooth (`IsSmoothSet β C`).
2. `⟪z₁ - z₂, n₁ - n₂⟫_ℝ ≥ r * ‖n₁ - n₂‖ ^ 2` for all `z₁, z₂ ∈ frontier C` and unit normals
   `n₁ ∈ N_C(z₁)`, `n₂ ∈ N_C(z₂)`.
3. There exists a nonempty closed convex set `C₀` with `C₀ + closedBall 0 r = C`. -/
theorem isSmoothSet_tfae [FiniteDimensional ℝ E] {β : ℝ≥0∞} (hβ₀ : β ≠ 0)
    {C : Set E} (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) :
    List.TFAE [
      IsSmoothSet β C,
      ∀ z₁ ∈ frontier C, ∀ z₂ ∈ frontier C,
        ∀ n₁ ∈ Optimization.normalCone C z₁, ∀ n₂ ∈ Optimization.normalCone C z₂,
          ‖n₁‖ = 1 → ‖n₂‖ = 1 → β⁻¹.toReal * ‖n₁ - n₂‖ ^ 2 ≤ ⟪z₁ - z₂, n₁ - n₂⟫_ℝ,
      ∃ C₀ : Set E, C₀.Nonempty ∧ IsClosed C₀ ∧ Convex ℝ C₀ ∧
        C₀ + Metric.closedBall (0 : E) β⁻¹.toReal = C] := by
  set r : ℝ := β⁻¹.toReal
  have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
  have hr_inv : β.toReal⁻¹ = r := by rw [← ENNReal.toReal_inv]
  have hr_ofReal : ENNReal.ofReal r = β⁻¹ := ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hβ₀)
  tfae_have 1 → 2 := fun hSm z₁ hz₁ z₂ hz₂ n₁ hn₁ n₂ hn₂ h1 h2 ↦
    hSm.mono_normal hz₁ hz₂ hn₁ hn₂ h1 h2 hr_nn hr_ofReal.le
  tfae_have 2 → 1 := fun hmono ↦ by
    rw [isSmoothSet_iff_of_ne_zero hβ₀, hr_inv]
    refine ⟨hne, hcl, hcv, fun z₁ hz₁ n₁ hn₁ h1 ↦ ?_⟩
    rcases hr_nn.eq_or_lt with hr0 | hr_pos
    · intro y hy
      rw [← hr0, zero_smul, sub_zero, Metric.mem_closedBall, dist_le_zero] at hy
      exact hy ▸ hn₁.1
    · set c : E := z₁ - r • n₁
      by_contra hnot
      have hne_ball : (Metric.closedBall c r).Nonempty := Metric.nonempty_closedBall.2 hr_pos.le
      have hcomp_ball : IsCompact (Metric.closedBall c r) := isCompact_closedBall c r
      have hcont : Continuous fun y : E ↦ ‖y - Optimization.metricProj C y‖ :=
        (continuous_id.sub (Optimization.continuous_metricProj C)).norm
      obtain ⟨y, hy_ball, hy_max⟩ := hcomp_ball.exists_isMaxOn hne_ball hcont.continuousOn
      have hy_notC : y ∉ C := by
        intro hyC
        apply hnot
        intro w hw
        have hle : ‖w - Optimization.metricProj C w‖ ≤ ‖y - Optimization.metricProj C y‖ :=
          hy_max hw
        simp only [Optimization.metricProj_eq_self hyC, sub_self, norm_zero] at hle
        have hpw : Optimization.metricProj C w = w :=
          (sub_eq_zero.1 (norm_le_zero_iff.1 hle)).symm
        exact (Optimization.metricProj_eq_self_iff hne hcl hcv).1 hpw
      obtain ⟨z₂, hz₂, n₂, hn₂, h2, hz₂_eq, hyz₂⟩ :=
        exists_frontier_and_unit_normal_of_notMem hne hcl hcv hy_notC
      set dy : ℝ := ‖y - z₂‖
      have hyz₂' : y - z₂ = dy • n₂ := hyz₂
      have hd_pos : 0 < dy := norm_pos_iff.2 (fun h ↦ hy_notC (sub_eq_zero.1 h ▸ hn₂.1))
      have hyn : ‖y - c‖ = r := by
        have hle : ‖y - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_ball
        refine le_antisymm hle ?_
        by_contra hlt; push Not at hlt
        set ε : ℝ := r - ‖y - c‖
        have hε : 0 < ε := sub_pos.2 hlt
        set y' : E := y + ε • n₂
        have hy'_ball : y' ∈ Metric.closedBall c r := by
          rw [Metric.mem_closedBall, dist_eq_norm,
            show y' - c = (y - c) + ε • n₂ by dsimp only [y']; abel]
          calc ‖(y - c) + ε • n₂‖ ≤ ‖y - c‖ + ‖ε • n₂‖ := norm_add_le _ _
            _ = r := by rw [norm_smul, Real.norm_of_nonneg hε.le, h2, mul_one]; dsimp only [ε]; ring
        have hy'_diff : y' - z₂ = (dy + ε) • n₂ := by
          calc y' - z₂ = (y - z₂) + ε • n₂ := by dsimp only [y']; abel
            _ = dy • n₂ + ε • n₂ := by rw [hyz₂']
            _ = (dy + ε) • n₂ := (add_smul dy ε n₂).symm
        have hp_y' : Optimization.metricProj C y' = z₂ := by
          refine ((Optimization.eq_metricProj_iff hne hcl hcv).2 ⟨hn₂.1, fun w hw ↦ ?_⟩).symm
          rw [hy'_diff, real_inner_smul_left]
          exact mul_nonpos_of_nonneg_of_nonpos (add_pos hd_pos hε).le (hn₂.2 w hw)
        have hmax : ‖y' - Optimization.metricProj C y'‖ ≤ ‖y - Optimization.metricProj C y‖ :=
          hy_max hy'_ball
        rw [hp_y', ← hz₂_eq, hy'_diff, norm_smul, Real.norm_of_nonneg (add_pos hd_pos hε).le, h2,
          mul_one] at hmax
        linarith
      have hball_opt : ∀ w ∈ Metric.closedBall c r, ⟪n₂, w - y⟫_ℝ ≤ 0 := by
        intro w hw
        have hmax : ‖w - Optimization.metricProj C w‖ ≤ ‖y - Optimization.metricProj C y‖ :=
          hy_max hw
        have hw_le : ‖w - Optimization.metricProj C w‖ ≤ dy := by rwa [← hz₂_eq] at hmax
        have hproj_dist : ⟪n₂, w - y⟫_ℝ ≤ 0 := by
          by_contra hpos; push Not at hpos
          set w' : E := Optimization.metricProj C w
          have hw'C : w' ∈ C := Optimization.metricProj_mem hne hcl hcv w
          have h1' := hn₂.2 w' hw'C
          have h2' : ⟪n₂, w - z₂⟫_ℝ = ⟪n₂, w - y⟫_ℝ + dy := by
            rw [show w - z₂ = (w - y) + (y - z₂) by abel, inner_add_right, hyz₂',
              real_inner_smul_right, real_inner_self_eq_norm_sq, h2]; ring
          have h3' : ⟪n₂, w - w'⟫_ℝ = ⟪n₂, w - z₂⟫_ℝ - ⟪n₂, w' - z₂⟫_ℝ := by
            rw [← inner_sub_right, show (w - z₂) - (w' - z₂) = w - w' by abel]
          have h4' : dy < ⟪n₂, w - w'⟫_ℝ := by linarith
          have h5' : ⟪n₂, w - w'⟫_ℝ ≤ ‖w - w'‖ := by
            simpa [h2] using real_inner_le_norm n₂ (w - w')
          linarith
        exact hproj_dist
      have hy_eq : y = c + r • n₂ := by
        have hw_mem : c + r • n₂ ∈ Metric.closedBall c r := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hr_pos.le, h2, mul_one]
        have hle := hball_opt (c + r • n₂) hw_mem
        have hinner : r ≤ ⟪n₂, y - c⟫_ℝ := by
          have : ⟪n₂, (c + r • n₂) - y⟫_ℝ = r - ⟪n₂, y - c⟫_ℝ := by
            rw [show (c + r • n₂) - y = r • n₂ - (y - c) by abel, inner_sub_right,
              real_inner_smul_right, real_inner_self_eq_norm_sq, h2, one_pow, mul_one]
          linarith
        have hsq : ‖(y - c) - r • n₂‖ ^ 2 ≤ 0 := by
          rw [norm_sub_sq_real, hyn, norm_smul, Real.norm_of_nonneg hr_pos.le, h2, mul_one,
            real_inner_smul_right, real_inner_comm n₂ (y - c)]
          nlinarith
        have hzero : (y - c) - r • n₂ = 0 :=
          norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg ((y - c) - r • n₂)])
            (norm_nonneg _))
        exact eq_add_of_sub_eq' (sub_eq_zero.1 hzero)
      have hmc := hmono z₁ hz₁ z₂ hz₂ n₁ hn₁ n₂ hn₂ h1 h2
      have hz12 : ⟪z₁ - z₂, n₁ - n₂⟫_ℝ =
          r * ‖n₁ - n₂‖ ^ 2 + ⟪y - z₂, n₁ - n₂⟫_ℝ := by
        have hdiff : z₁ - z₂ = r • (n₁ - n₂) + (y - z₂) := by
          rw [hy_eq]; dsimp only [c]; module
        rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hrem : ⟪y - z₂, n₁ - n₂⟫_ℝ = dy * (⟪n₂, n₁⟫_ℝ - 1) := by
        rw [hyz₂', real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, h2]
        ring
      have hn12_eq : ⟪n₂, n₁⟫_ℝ = 1 := by
        have hcs : ⟪n₂, n₁⟫_ℝ ≤ 1 := by simpa [h1, h2] using real_inner_le_norm n₂ n₁
        nlinarith
      have hn_eq : n₁ = n₂ := by
        have hsq : ‖n₁ - n₂‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, h1, h2, real_inner_comm n₂ n₁, hn12_eq]; ring
        exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
      rw [← hn_eq, show c + r • n₁ = z₁ by dsimp only [c]; abel] at hy_eq
      exact hy_notC (hy_eq ▸ hn₁.1)
  tfae_have 1 → 3 := fun hSm ↦ by
    rw [isSmoothSet_def] at hSm
    rcases hr_nn.eq_or_lt with hr0 | hr_pos
    · refine ⟨C, hne, hcl, hcv, ?_⟩
      ext x
      simp [← hr0]
    · let C₀ : Set E := deltaInterior r C
      have hC₀_cl : IsClosed C₀ := isClosed_deltaInterior r hcl
      have hC₀_cv : Convex ℝ C₀ := convex_deltaInterior r hcv
      have hsub : C₀ + Metric.closedBall (0 : E) r ⊆ C := by
        rintro _ ⟨x, hx, u, hu, rfl⟩
        rw [mem_deltaInterior_iff] at hx
        exact hx (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
      have hsup : C ⊆ C₀ + Metric.closedBall (0 : E) r := by
        intro y hy
        by_cases hC_univ : C = Set.univ
        · refine ⟨y, mem_deltaInterior_iff.2 fun _ _ ↦ by rw [hC_univ]; trivial,
            0, Metric.mem_closedBall_self hr_pos.le, add_zero y⟩
        · have hC₀_ne : C₀.Nonempty := by
            obtain ⟨z, hz, n, hn, hn1⟩ := exists_frontier_unit_normal_along_dir hne hcl hcv hC_univ
            exact ⟨z - r • n, mem_deltaInterior_iff.2
              (hSm.2.2.2 r hr_pos.le hr_ofReal.le z hz n hn hn1)⟩
          set p : E := Optimization.metricProj C₀ y
          have hp : p ∈ C₀ := Optimization.metricProj_mem hC₀_ne hC₀_cl hC₀_cv y
          by_cases hdist : ‖y - p‖ ≤ r
          · exact ⟨p, hp, y - p, by simpa [mem_closedBall_zero_iff] using hdist,
              add_sub_cancel p y⟩
          · push Not at hdist
            set d : ℝ := ‖y - p‖
            have hd_pos : 0 < d := hr_pos.trans hdist
            set v : E := d⁻¹ • (y - p)
            have hv1 : ‖v‖ = 1 := by
              dsimp only [v]
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le),
                inv_mul_cancel₀ hd_pos.ne']
            have hp_vi : ∀ q ∈ C₀, ⟪v, q - p⟫_ℝ ≤ 0 := fun q hq ↦ by
              dsimp only [v]
              rw [real_inner_smul_left]
              exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hd_pos.le)
                (Optimization.inner_sub_metricProj_le_zero hC₀_ne hC₀_cl hC₀_cv y hq)
            by_cases hray : ∀ t : ℝ, 0 ≤ t → p + t • v ∈ C
            · exfalso
              have hy_in_C₀ : y ∈ C₀ := by
                rw [mem_deltaInterior_iff]
                intro w hw
                rw [Metric.mem_closedBall, dist_eq_norm] at hw
                set u : E := w - y
                have hpu : p + u ∈ C :=
                  mem_deltaInterior_iff.1 hp
                    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
                have htend : Tendsto (fun m : ℕ ↦
                    (1 - ((m : ℝ) + 1)⁻¹) • (p + u) +
                      ((m : ℝ) + 1)⁻¹ • (p + (((m : ℝ) + 1) * d) • v)) atTop (𝓝 w) := by
                  have heq : ∀ m : ℕ,
                      (1 - ((m : ℝ) + 1)⁻¹) • (p + u) +
                        ((m : ℝ) + 1)⁻¹ • (p + (((m : ℝ) + 1) * d) • v) =
                        w - ((m : ℝ) + 1)⁻¹ • u := fun m ↦ by
                    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
                    have hdv : d • v = y - p := by
                      dsimp only [v]; rw [smul_inv_smul₀ hd_pos.ne']
                    have h1 : ((m : ℝ) + 1)⁻¹ • ((((m : ℝ) + 1) * d) • v) = y - p := by
                      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hm, one_mul, hdv]
                    calc (1 - ((m : ℝ) + 1)⁻¹) • (p + u) +
                          ((m : ℝ) + 1)⁻¹ • (p + (((m : ℝ) + 1) * d) • v)
                        = ((1 - ((m : ℝ) + 1)⁻¹) + ((m : ℝ) + 1)⁻¹) • p +
                            (1 - ((m : ℝ) + 1)⁻¹) • u +
                            ((m : ℝ) + 1)⁻¹ • ((((m : ℝ) + 1) * d) • v) := by module
                      _ = p + (1 - ((m : ℝ) + 1)⁻¹) • u + (y - p) := by
                            rw [sub_add_cancel, one_smul, h1]
                      _ = (y + u) - ((m : ℝ) + 1)⁻¹ • u := by module
                      _ = w - ((m : ℝ) + 1)⁻¹ • u := by dsimp only [u]; rw [add_sub_cancel]
                  simp_rw [heq]
                  have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
                    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
                  simpa using (tendsto_const_nhds (x := w)).sub (hinv.smul_const u)
                refine hcl.mem_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
                have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
                have hinv_le : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
                exact hcv hpu (hray _ (mul_nonneg hm_pos.le hd_pos.le))
                  (sub_nonneg.2 hinv_le) (inv_nonneg.2 hm_pos.le) (sub_add_cancel 1 _)
              have hle : 0 < ⟪v, y - p⟫_ℝ := by
                dsimp only [v]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
                exact mul_pos (inv_pos.2 hd_pos) (sq_pos_of_pos hd_pos)
              linarith [hp_vi y hy_in_C₀]
            · exfalso
              push Not at hray
              obtain ⟨t₁, ht₁_nn, ht₁_not⟩ := hray
              let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ p + t • v ∈ C}
              have hdS : d ∈ S := by
                refine ⟨hd_pos.le, ?_⟩
                have hdv : p + d • v = y := by
                  dsimp only [v]; rw [smul_inv_smul₀ hd_pos.ne', add_sub_cancel]
                exact hdv ▸ hy
              have hS_ne : S.Nonempty := ⟨d, hdS⟩
              have hS_bdd : BddAbove S := by
                refine ⟨t₁, fun t ht ↦ ?_⟩
                by_contra hlt; push Not at hlt
                have ht_pos : 0 < t := lt_of_le_of_lt ht₁_nn hlt
                have hcomb : (1 - t₁ / t) • p + (t₁ / t) • (p + t • v) = p + t₁ • v := by
                  have h1 : (t₁ / t) * t = t₁ := div_mul_cancel₀ t₁ ht_pos.ne'
                  calc (1 - t₁ / t) • p + (t₁ / t) • (p + t • v)
                      = ((1 - t₁ / t) + t₁ / t) • p + ((t₁ / t) * t) • v := by module
                    _ = p + t₁ • v := by rw [sub_add_cancel, one_smul, h1]
                exact ht₁_not (hcomb ▸ hcv (deltaInterior_subset hr_pos.le C hp) ht.2
                  (sub_nonneg.2 ((div_le_one ht_pos).2 hlt.le))
                  (div_nonneg ht₁_nn ht_pos.le) (sub_add_cancel 1 _))
              set t₀ : ℝ := sSup S
              have hd_le_t₀ : d ≤ t₀ := le_csSup hS_bdd hdS
              have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hd_pos hd_le_t₀
              set z₀ : E := p + t₀ • v
              have hz₀C : z₀ ∈ C := by
                have hclS : IsClosed S :=
                  isClosed_Ici.inter (hcl.preimage (continuous_const.add
                    (continuous_id.smul continuous_const)))
                exact (hclS.csSup_mem hS_ne hS_bdd).2
              have hz₀_out : ∀ ε : ℝ, 0 < ε → p + (t₀ + ε) • v ∉ C := fun ε hε hmem ↦ by
                have hle : t₀ + ε ≤ t₀ := le_csSup hS_bdd ⟨by linarith, hmem⟩
                linarith
              have hz₀_front : z₀ ∈ frontier C := by
                refine ⟨hcl.closure_eq.symm ▸ hz₀C, fun hz_int ↦ ?_⟩
                obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz_int)
                have hmem : p + (t₀ + ε / 2) • v ∈ C := hball <| by
                  rw [Metric.mem_ball, dist_eq_norm,
                    show p + (t₀ + ε / 2) • v - z₀ = (ε / 2) • v by dsimp only [z₀]; module,
                    norm_smul, Real.norm_of_nonneg (half_pos hε).le, hv1, mul_one]
                  exact half_lt_self hε
                exact hz₀_out (ε / 2) (half_pos hε) hmem
              have hseq_out : ∀ m : ℕ, p + (t₀ + ((m : ℝ) + 1)⁻¹) • v ∉ C :=
                fun m ↦ hz₀_out _ (by positivity)
              choose zm hzm_front nm hnm_cone hnm1 hzm_proj hzm_dir using
                fun m : ℕ ↦ exists_frontier_and_unit_normal_of_notMem hne hcl hcv (hseq_out m)
              have hcomp_sph : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
              obtain ⟨ν, hν1, φ, hφ, hν_lim⟩ :=
                hcomp_sph.tendsto_subseq fun m ↦ by
                  simpa [Metric.mem_sphere, dist_zero_right] using hnm1 m
              rw [Metric.mem_sphere, dist_zero_right] at hν1
              have hzm_lim : Tendsto (zm ∘ φ) atTop (𝓝 z₀) := by
                have hy_lim :
                    Tendsto (fun m : ℕ ↦ p + (t₀ + ((φ m : ℝ) + 1)⁻¹) • v) atTop (𝓝 z₀) := by
                  have hinv : Tendsto (fun m : ℕ ↦ ((φ m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
                    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
                      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
                    exact h0.comp hφ.tendsto_atTop
                  simpa [z₀] using tendsto_const_nhds.add
                    ((tendsto_const_nhds.add hinv).smul_const v)
                have hp_lim :=
                  ((Optimization.continuous_metricProj C).continuousAt.tendsto).comp hy_lim
                simpa [Function.comp_def, hzm_proj, Optimization.metricProj_eq_self hz₀C] using
                  hp_lim
              have hν_cone : ν ∈ Optimization.normalCone C z₀ := by
                refine ⟨hz₀C, fun w hw ↦ ?_⟩
                have hlim : Tendsto (fun m ↦ ⟪nm (φ m), w - zm (φ m)⟫_ℝ) atTop
                    (𝓝 ⟪ν, w - z₀⟫_ℝ) :=
                  hν_lim.inner (tendsto_const_nhds.sub hzm_lim)
                exact le_of_tendsto hlim (Eventually.of_forall fun m ↦ (hnm_cone (φ m)).2 w hw)
              have hq_mem : z₀ - r • ν ∈ C₀ :=
                mem_deltaInterior_iff.2
                  (hSm.2.2.2 r hr_pos.le hr_ofReal.le z₀ hz₀_front ν hν_cone hν1)
              have hνv_ge : 0 ≤ ⟪ν, v⟫_ℝ := by
                have h1 := hν_cone.2 p (deltaInterior_subset hr_pos.le C hp)
                rw [show p - z₀ = (-t₀) • v by dsimp only [z₀]; module,
                  real_inner_smul_right] at h1
                nlinarith
              have hv_in : ⟪v, (z₀ - r • ν) - p⟫_ℝ ≤ 0 := hp_vi _ hq_mem
              have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv1]; norm_num
              have hcalc : ⟪v, (z₀ - r • ν) - p⟫_ℝ = t₀ - r * ⟪v, ν⟫_ℝ := by
                have h1 : (z₀ - r • ν) - p = t₀ • v - r • ν := by dsimp only [z₀]; module
                calc ⟪v, (z₀ - r • ν) - p⟫_ℝ = ⟪v, t₀ • v - r • ν⟫_ℝ := by rw [h1]
                  _ = ⟪v, t₀ • v⟫_ℝ - ⟪v, r • ν⟫_ℝ := inner_sub_right _ _ _
                  _ = t₀ * ⟪v, v⟫_ℝ - r * ⟪v, ν⟫_ℝ := by
                        rw [real_inner_smul_right v v t₀, real_inner_smul_right v ν r]
                  _ = t₀ - r * ⟪v, ν⟫_ℝ := by rw [hvv, mul_one]
              have hcs : ⟪v, ν⟫_ℝ ≤ 1 := by simpa [hv1, hν1] using real_inner_le_norm v ν
              nlinarith
      have hC₀_ne : C₀.Nonempty := by
        obtain ⟨y, hy⟩ := hne
        obtain ⟨x, hx, -, -, -⟩ := Set.mem_add.1 (hsup hy)
        exact ⟨x, hx⟩
      exact ⟨C₀, hC₀_ne, hC₀_cl, hC₀_cv, Subset.antisymm hsub hsup⟩
  tfae_have 3 → 1 := by
    rintro ⟨C₀, hC₀_ne, hC₀_cl, hC₀_cv, hEq⟩
    rw [isSmoothSet_iff_of_ne_zero hβ₀, hr_inv]
    refine ⟨hne, hcl, hcv, fun z hz n hn hn1 ↦ ?_⟩
    rcases hr_nn.eq_or_lt with hr0 | hr_pos
    · intro y hy
      rw [← hr0, zero_smul, sub_zero, Metric.mem_closedBall, dist_le_zero] at hy
      exact hy ▸ hn.1
    · have hz' : z ∈ C₀ + Metric.closedBall (0 : E) r := hEq ▸ hn.1
      have hn' : n ∈ Optimization.normalCone (C₀ + Metric.closedBall (0 : E) r) z := hEq ▸ hn
      have hcz : z - r • n ∈ C₀ := (normalCone_add_closedBall_eq hr_pos hn1 hz' hn').1
      intro y hy
      rw [← hEq]
      exact ⟨z - r • n, hcz, y - (z - r • n),
        by simpa [Metric.mem_closedBall, dist_eq_norm] using hy, add_sub_cancel _ _⟩
  tfae_finish

end SmoothProperties

section ZeroSmoothHalfspaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `Set.univ` is vacuously `0`-smooth because `frontier Set.univ = ∅`. -/
theorem isSmoothSet_zero_univ : IsSmoothSet (0 : ℝ≥0∞) (Set.univ : Set E) := by
  rw [isSmoothSet_def]
  exact ⟨Set.univ_nonempty, isClosed_univ, convex_univ, fun _ _ _ _ hz ↦ by simp at hz⟩

/-- Every closed halfspace `{y : E | ⟪n₀, y - z₀⟫_ℝ ≤ 0}` with unit outward normal `‖n₀‖ = 1`
is `0`-smooth (`Preliminaries.tex:91`). -/
theorem isSmoothSet_zero_halfspace {z₀ n₀ : E} (hn₀ : ‖n₀‖ = 1) :
    IsSmoothSet (0 : ℝ≥0∞) {y : E | ⟪n₀, y - z₀⟫_ℝ ≤ 0} := by
  let H : Set E := {y : E | ⟪n₀, y - z₀⟫_ℝ ≤ 0}
  have hH_ne : H.Nonempty := ⟨z₀, by simp [H]⟩
  have hH_cl : IsClosed H :=
    isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
  have hH_cv : Convex ℝ H := fun x hx y hy a b ha hb hab ↦ by
    change ⟪n₀, (a • x + b • y) - z₀⟫_ℝ ≤ 0
    have hlin : (a • x + b • y) - z₀ = a • (x - z₀) + b • (y - z₀) := by
      calc (a • x + b • y) - z₀ = (a • x + b • y) - (a + b) • z₀ := by rw [hab, one_smul]
        _ = a • (x - z₀) + b • (y - z₀) := by module
    rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
  rw [isSmoothSet_def]
  refine ⟨hH_ne, hH_cl, hH_cv, fun r hr _ z hz n hn hn1 y hy ↦ ?_⟩
  have hz_mem : z ∈ H := hH_cl.closure_eq ▸ hz.1
  have hz_eq : ⟪n₀, z - z₀⟫_ℝ = 0 := by
    refine le_antisymm hz_mem ?_
    by_contra hlt; push Not at hlt
    have hopen : IsOpen {u : E | ⟪n₀, u - z₀⟫_ℝ < 0} :=
      isOpen_lt (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
    have hsub : {u : E | ⟪n₀, u - z₀⟫_ℝ < 0} ⊆ H :=
      fun _ (hu : ⟪n₀, _ - z₀⟫_ℝ < 0) ↦ (hu.le : ⟪n₀, _ - z₀⟫_ℝ ≤ 0)
    exact hz.2 (interior_maximal hsub hopen hlt)
  have hhalf : ∀ w : E, ⟪n₀, w⟫_ℝ ≤ 0 → ⟪n, w⟫_ℝ ≤ 0 := fun w hw ↦ by
    have hzw : z + w ∈ H := by
      change ⟪n₀, (z + w) - z₀⟫_ℝ ≤ 0
      rw [show (z + w) - z₀ = (z - z₀) + w by abel, inner_add_right, hz_eq, zero_add]
      exact hw
    simpa [add_sub_cancel_left] using hn.2 (z + w) hzw
  have hdot_sq : ⟪n₀, n⟫_ℝ ^ 2 = 1 := by
    set w : E := n - ⟪n₀, n⟫_ℝ • n₀
    have hw_orth : ⟪n₀, w⟫_ℝ = 0 := by
      dsimp only [w]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀]
      ring
    have hw_le : ⟪n, w⟫_ℝ ≤ 0 := hhalf w hw_orth.le
    have hnw_le : ⟪n, -w⟫_ℝ ≤ 0 := hhalf (-w) (by rw [inner_neg_right, hw_orth, neg_zero])
    have hw0 : ⟪n, w⟫_ℝ = 0 := by rw [inner_neg_right] at hnw_le; linarith
    dsimp only [w] at hw0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn1,
      real_inner_comm n₀ n] at hw0
    nlinarith
  have hdot_nn : 0 ≤ ⟪n₀, n⟫_ℝ := by
    have hneg := hhalf (-n₀) (by
      rw [inner_neg_right, real_inner_self_eq_norm_sq, hn₀]; norm_num)
    rw [inner_neg_right, real_inner_comm] at hneg
    linarith
  have hdot_one : ⟪n₀, n⟫_ℝ = 1 := by nlinarith
  have hn_eq : n = n₀ := by
    have hsq : ‖n - n₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hn1, hn₀, real_inner_comm n₀ n, hdot_one]; ring
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
  rw [Metric.mem_closedBall, dist_eq_norm, hn_eq] at hy
  have hcs : ⟪n₀, y - (z - r • n₀)⟫_ℝ ≤ r := by
    calc ⟪n₀, y - (z - r • n₀)⟫_ℝ ≤ ‖n₀‖ * ‖y - (z - r • n₀)‖ := real_inner_le_norm _ _
      _ = ‖y - (z - r • n₀)‖ := by rw [hn₀, one_mul]
      _ ≤ r := hy
  change ⟪n₀, y - z₀⟫_ℝ ≤ 0
  have hdiff : y - z₀ = (y - (z - r • n₀)) - r • n₀ + (z - z₀) := by abel
  rw [hdiff, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn₀, hz_eq]
  linarith

/-- **Zero-smooth halfspace characterization (`Preliminaries.tex:91`)**:
in any complete inner product space `E`, a proper set `C ≠ Set.univ` is `0`-smooth iff it is a
closed halfspace `{y : E | ⟪n₀, y - z₀⟫_ℝ ≤ 0}` for some unit normal `‖n₀‖ = 1`. -/
theorem isSmoothSet_zero_iff_halfspace_of_ne_univ [CompleteSpace E] {C : Set E}
    (hproper : C ≠ Set.univ) :
    IsSmoothSet (0 : ℝ≥0∞) C ↔
      ∃ z₀ n₀ : E, ‖n₀‖ = 1 ∧ C = {y : E | ⟪n₀, y - z₀⟫_ℝ ≤ 0} := by
  constructor
  · intro hSm
    have hSm' := hSm
    rw [isSmoothSet_def] at hSm'
    rcases hSm' with ⟨hne, hcl, hcv, hball⟩
    obtain ⟨z₀, hz₀, n₀, hn₀_cone, hn₀⟩ :=
      exists_frontier_unit_normal_along_dir hne hcl hcv hproper
    refine ⟨z₀, n₀, hn₀, Subset.antisymm ?_ ?_⟩
    · intro y hy
      exact hn₀_cone.2 y hy
    · have hopen_sub : {y : E | ⟪n₀, y - z₀⟫_ℝ < 0} ⊆ C := by
        intro y hy
        change ⟪n₀, y - z₀⟫_ℝ < 0 at hy
        set d : ℝ := -⟪n₀, y - z₀⟫_ℝ
        have hd : 0 < d := neg_pos.2 hy
        set r : ℝ := max 0 (‖y - z₀‖ ^ 2 / (2 * d))
        have hr0 : 0 ≤ r := le_max_left _ _
        have hr_ge : ‖y - z₀‖ ^ 2 / (2 * d) ≤ r := le_max_right _ _
        have hmul : ‖y - z₀‖ ^ 2 ≤ 2 * d * r := by
          have h1 := mul_le_mul_of_nonneg_left hr_ge (by positivity : 0 ≤ 2 * d)
          rwa [mul_div_cancel₀ _ (by positivity : 2 * d ≠ 0)] at h1
        have hball_sub := hball r hr0 (by simp) z₀ hz₀ n₀ hn₀_cone hn₀
        refine hball_sub ?_
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsq : ‖y - (z₀ - r • n₀)‖ ^ 2 ≤ r ^ 2 := by
          rw [show y - (z₀ - r • n₀) = (y - z₀) + r • n₀ by abel, norm_add_sq_real,
            real_inner_smul_right, real_inner_comm n₀ (y - z₀), norm_smul,
            Real.norm_of_nonneg hr0, hn₀, mul_one]
          nlinarith
        nlinarith [norm_nonneg (y - (z₀ - r • n₀)), hr0]
      intro y hy
      change ⟪n₀, y - z₀⟫_ℝ ≤ 0 at hy
      have htend : Tendsto (fun m : ℕ ↦ y - ((m : ℝ) + 1)⁻¹ • n₀) atTop (𝓝 y) := by
        have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using (tendsto_const_nhds (x := y)).sub (hinv.smul_const n₀)
      refine hcl.mem_of_tendsto htend (Eventually.of_forall fun m ↦ hopen_sub ?_)
      change ⟪n₀, (y - ((m : ℝ) + 1)⁻¹ • n₀) - z₀⟫_ℝ < 0
      rw [show (y - ((m : ℝ) + 1)⁻¹ • n₀) - z₀ = (y - z₀) - ((m : ℝ) + 1)⁻¹ • n₀ by abel,
        inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀]
      have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      linarith
  · rintro ⟨z₀, n₀, hn₀, rfl⟩
    exact isSmoothSet_zero_halfspace hn₀

/-- Complete characterization of `0`-smooth sets (`Preliminaries.tex:91`): in any complete inner
product space `E`, `IsSmoothSet 0 C` holds iff `C = Set.univ` (vacuously) or `C` is a closed
halfspace `{y : E | ⟪n₀, y - z₀⟫_ℝ ≤ 0}` with unit outward normal `‖n₀‖ = 1`. -/
theorem isSmoothSet_zero_iff [CompleteSpace E] (C : Set E) :
    IsSmoothSet (0 : ℝ≥0∞) C ↔
      C = Set.univ ∨ ∃ z₀ n₀ : E, ‖n₀‖ = 1 ∧ C = {y : E | ⟪n₀, y - z₀⟫_ℝ ≤ 0} := by
  by_cases hproper : C = Set.univ
  · subst hproper
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isSmoothSet_zero_univ⟩
  · rw [isSmoothSet_zero_iff_halfspace_of_ne_univ hproper]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hproper⟩

end ZeroSmoothHalfspaces

section StronglyConvexProperties

/-- **Errata witness 1 (`Prop:SCProperties`)**: on `ℝ`, `C = Set.univ` is nonempty, closed, convex,
and satisfies conditions (1) and (2) of `Prop:SCProperties` vacuously for every `0 < α < ⊤`,
yet fails condition (3) (`C₀ + Set.univ = B(0, α⁻¹)` is impossible for every set `C₀`). -/
theorem isStronglyConvexSet_univ_not_exists_add_closedBall {α : ℝ≥0∞}
    (hα₀ : α ≠ 0) (hαt : α ≠ ⊤) :
    IsStronglyConvexSet α (Set.univ : Set ℝ) ∧
      (∀ z₁ ∈ frontier (Set.univ : Set ℝ), ∀ z₂ ∈ frontier (Set.univ : Set ℝ),
        ∀ n₁ ∈ Optimization.normalCone (Set.univ : Set ℝ) z₁,
        ∀ n₂ ∈ Optimization.normalCone (Set.univ : Set ℝ) z₂,
          ‖n₁‖ = 1 → ‖n₂‖ = 1 →
          ⟪z₁ - z₂, n₁ - n₂⟫_ℝ ≤ α.toReal⁻¹ * ‖n₁ - n₂‖ ^ 2) ∧
      ¬ ∃ C₀ : Set ℝ, C₀ + (Set.univ : Set ℝ) = Metric.closedBall (0 : ℝ) α.toReal⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isStronglyConvexSet_iff_of_pos_ne_top hα₀ hαt]
    refine ⟨Set.univ_nonempty, isClosed_univ, convex_univ, fun z hz ↦ by simp at hz⟩
  · intro z₁ hz₁; simp at hz₁
  · rintro ⟨C₀, hEq⟩
    rcases C₀.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · have h0 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) α.toReal⁻¹ :=
        Metric.mem_closedBall_self (inv_nonneg.2 ENNReal.toReal_nonneg)
      rw [← hEq, Set.empty_add] at h0
      exact h0
    · have hmem : α.toReal⁻¹ + 1 ∈ Metric.closedBall (0 : ℝ) α.toReal⁻¹ := by
        rw [← hEq]
        exact ⟨c, hc, α.toReal⁻¹ + 1 - c, trivial, add_sub_cancel c _⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
      have hnn : 0 ≤ α.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
      linarith [le_abs_self (α.toReal⁻¹ + 1)]

/-- **Errata witness 2 (`Prop:SCProperties`)**: on `ℝ`, the proper unbounded closed convex halfline
`C = Set.Iic 0` fails conditions (1) and (3) for every `0 < α < ⊤`, while satisfying condition (2)
trivially (see `iic_zero_satisfies_sc_cond2`). Thus `(2) → (1)` and `(2) → (3)` fail even for
proper sets `C ≠ Set.univ`, and full equivalence `(1) ↔ (2) ↔ (3)` requires boundedness. -/
theorem not_isStronglyConvexSet_Iic_zero_and_not_exists_add_closedBall {α : ℝ≥0∞}
    (hα₀ : α ≠ 0) (hαt : α ≠ ⊤) :
    ¬ IsStronglyConvexSet α (Set.Iic (0 : ℝ)) ∧
      ¬ ∃ C₀ : Set ℝ, C₀ + Set.Iic (0 : ℝ) = Metric.closedBall (0 : ℝ) α.toReal⁻¹ := by
  have hαpos : 0 < α.toReal := ENNReal.toReal_pos hα₀ hαt
  have hrpos : 0 < α.toReal⁻¹ := inv_pos.2 hαpos
  refine ⟨fun hsc ↦ ?_, fun ⟨C₀, hEq⟩ ↦ ?_⟩
  · rw [isStronglyConvexSet_iff_of_pos_ne_top hα₀ hαt] at hsc
    have h0f : (0 : ℝ) ∈ frontier (Set.Iic (0 : ℝ)) := by simp
    have h1n : (1 : ℝ) ∈ Optimization.normalCone (Set.Iic (0 : ℝ)) 0 :=
      ⟨le_rfl, fun y hy ↦ by simpa [RCLike.inner_apply] using hy⟩
    have hsub := hsc.2.2.2 0 h0f 1 h1n (by simp)
    have hmem :
        -(2 * α.toReal⁻¹ + 1) ∈ Metric.closedBall (0 - α.toReal⁻¹ • (1 : ℝ)) α.toReal⁻¹ :=
      hsub (show -(2 * α.toReal⁻¹ + 1) ≤ 0 by linarith)
    rw [Metric.mem_closedBall, Real.dist_eq, smul_eq_mul, mul_one, zero_sub, sub_neg_eq_add] at hmem
    linarith [neg_le_abs (-(2 * α.toReal⁻¹ + 1) + α.toReal⁻¹)]
  · rcases C₀.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · have h0 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) α.toReal⁻¹ :=
        Metric.mem_closedBall_self hrpos.le
      rw [← hEq, Set.empty_add] at h0; exact h0
    · set m : ℝ := min 0 (-(α.toReal⁻¹ + 1) - c)
      have hmem : c + m ∈ Metric.closedBall (0 : ℝ) α.toReal⁻¹ := by
        rw [← hEq]; exact ⟨c, hc, m, min_le_left _ _, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
      have hm : c + m ≤ -(α.toReal⁻¹ + 1) := by
        linarith [min_le_right (0 : ℝ) (-(α.toReal⁻¹ + 1) - c)]
      linarith [neg_le_abs (c + m)]

/-- On `ℝ`, the proper unbounded closed convex halfline `C = Set.Iic 0` satisfies condition (2) of
`Prop:SCProperties` for every `0 < α < ⊤` because `frontier (Set.Iic 0) = {0}` (so `z₁ = z₂ = 0`),
demonstrating that `(2) → (1)` and `(2) → (3)` require boundedness rather than merely `C ≠ univ`. -/
theorem iic_zero_satisfies_sc_cond2 {α : ℝ≥0∞} :
    ∀ z₁ ∈ frontier (Set.Iic (0 : ℝ)), ∀ z₂ ∈ frontier (Set.Iic (0 : ℝ)),
      ∀ n₁ ∈ Optimization.normalCone (Set.Iic (0 : ℝ)) z₁,
      ∀ n₂ ∈ Optimization.normalCone (Set.Iic (0 : ℝ)) z₂,
        ‖n₁‖ = 1 → ‖n₂‖ = 1 →
        ⟪z₁ - z₂, n₁ - n₂⟫_ℝ ≤ α.toReal⁻¹ * ‖n₁ - n₂‖ ^ 2 := by
  intro z₁ hz₁ z₂ hz₂ n₁ _ n₂ _ _ _
  have hz1 : z₁ = 0 := by simpa [frontier_Iic] using hz₁
  have hz2 : z₂ = 0 := by simpa [frontier_Iic] using hz₂
  subst hz1 hz2
  rw [sub_self, inner_zero_left]
  exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (sq_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any proper nonempty closed convex set satisfying the strong-convexity ball condition
(`0 < α < ∞`) is automatically bounded (contained in a ball of radius `α.toReal⁻¹`). -/
theorem isBounded_of_isStronglyConvexSet_ne_univ [CompleteSpace E] {α : ℝ≥0∞}
    (hα₀ : α ≠ 0) (hαt : α ≠ ⊤) {C : Set E} (hproper : C ≠ Set.univ)
    (hsc : IsStronglyConvexSet α C) : Bornology.IsBounded C := by
  rw [isStronglyConvexSet_iff_of_pos_ne_top hα₀ hαt] at hsc
  obtain ⟨z, hz, n, hn, hn1⟩ :=
    exists_frontier_unit_normal_along_dir hsc.1 hsc.2.1 hsc.2.2.1 hproper
  exact isBounded_closedBall.subset (hsc.2.2.2 z hz n hn hn1)

/-- **Proposition 2 (`Prop:SCProperties`, Goncharov & Ivanov)** — repaired three-way equivalence
for `0 < α < ∞` on a finite-dimensional real inner product space `E`, for any nonempty closed
convex **bounded** set `C` (note `C ≠ Set.univ` suffices for `(1) ↔ (3)` via
`isStronglyConvexSet_iff_exists_add_eq_closedBall`, whereas `(2) → (1)` fails on `Set.Iic 0` without
boundedness):
1. `C` is `α`-strongly convex (`IsStronglyConvexSet α C`).
2. `⟪z₁ - z₂, n₁ - n₂⟫_ℝ ≤ α.toReal⁻¹ * ‖n₁ - n₂‖ ^ 2` for all `z₁, z₂ ∈ frontier C` and unit
   normals `n₁ ∈ N_C(z₁)`, `n₂ ∈ N_C(z₂)`.
3. There exists a nonempty closed convex set `C₀` with `C₀ + C = Metric.closedBall 0 α.toReal⁻¹`. -/
theorem isStronglyConvexSet_tfae [FiniteDimensional ℝ E] {α : ℝ≥0∞}
    (hα₀ : α ≠ 0) (hαt : α ≠ ⊤) {C : Set E}
    (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) (hbdd : Bornology.IsBounded C) :
    List.TFAE [
      IsStronglyConvexSet α C,
      ∀ z₁ ∈ frontier C, ∀ z₂ ∈ frontier C,
        ∀ n₁ ∈ Optimization.normalCone C z₁, ∀ n₂ ∈ Optimization.normalCone C z₂,
          ‖n₁‖ = 1 → ‖n₂‖ = 1 → ⟪z₁ - z₂, n₁ - n₂⟫_ℝ ≤ α.toReal⁻¹ * ‖n₁ - n₂‖ ^ 2,
      ∃ C₀ : Set E, C₀.Nonempty ∧ IsClosed C₀ ∧ Convex ℝ C₀ ∧
        C₀ + C = Metric.closedBall (0 : E) α.toReal⁻¹] := by
  set r : ℝ := α.toReal⁻¹
  have hαpos : 0 < α.toReal := ENNReal.toReal_pos hα₀ hαt
  have hr_pos : 0 < r := inv_pos.2 hαpos
  have hC_comp : IsCompact C := Metric.isCompact_of_isClosed_isBounded hcl hbdd
  tfae_have 1 → 3 := fun hsc ↦ by
    rw [isStronglyConvexSet_iff_of_pos_ne_top hα₀ hαt] at hsc
    let C₀ : Set E := ⋂ y ∈ C, Metric.closedBall (-y) r
    have hC₀_cl : IsClosed C₀ := isClosed_biInter fun _ _ ↦ isClosed_closedBall
    have hC₀_cv : Convex ℝ C₀ := convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _
    have hC₀_ne : C₀.Nonempty := by
      by_cases hnt : Nontrivial E
      · have hproper : C ≠ Set.univ := by
          intro huniv
          obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
          obtain ⟨v, hv⟩ := exists_ne (0 : E)
          have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
          have hmem : ((max R 0 + 1) / ‖v‖) • v ∈ Metric.closedBall (0 : E) R :=
            hR (huniv ▸ trivial)
          rw [mem_closedBall_zero_iff, norm_smul,
            Real.norm_of_nonneg (div_nonneg (by positivity) hvn.le),
            div_mul_cancel₀ _ hvn.ne'] at hmem
          linarith [le_max_left R 0]
        obtain ⟨z, hz, n, hn, hn1⟩ := exists_frontier_unit_normal_along_dir hne hcl hcv hproper
        refine ⟨r • n - z, ?_⟩
        simp only [C₀, mem_iInter, Metric.mem_closedBall, dist_eq_norm]
        intro y hy
        have hyb := hsc.2.2.2 z hz n hn hn1 hy
        rw [Metric.mem_closedBall, dist_eq_norm] at hyb
        simpa only [show r • n - z - -y = y - (z - r • n) by abel] using hyb
      · rw [not_nontrivial_iff_subsingleton] at hnt
        refine ⟨0, ?_⟩
        simp only [C₀, mem_iInter, Metric.mem_closedBall, dist_eq_norm]
        intro y _
        rw [Subsingleton.elim (0 - -y) (0 : E), norm_zero]
        exact hr_pos.le
    have hsub : C₀ + C ⊆ Metric.closedBall (0 : E) r := by
      rintro _ ⟨c, hc, y, hy, rfl⟩
      have hcy : c ∈ Metric.closedBall (-y) r := (mem_iInter₂.1 hc) y hy
      rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hcy
      simpa [mem_closedBall_zero_iff] using hcy
    have hC₀_bdd : Bornology.IsBounded C₀ := by
      obtain ⟨y₀, hy₀⟩ := hne
      exact isBounded_closedBall.subset fun c hc ↦ (mem_iInter₂.1 hc) y₀ hy₀
    have hC₀_comp : IsCompact C₀ := Metric.isCompact_of_isClosed_isBounded hC₀_cl hC₀_bdd
    have hsum_cl : IsClosed (C₀ + C) := (hC₀_comp.add hC_comp).isClosed
    have hsum_cv : Convex ℝ (C₀ + C) := hC₀_cv.add hcv
    have hsup : Metric.closedBall (0 : E) r ⊆ C₀ + C := by
      intro w hw
      by_contra hw_not
      obtain ⟨f, u, hfu_sum, hfu_w⟩ :=
        geometric_hahn_banach_closed_point hsum_cv hsum_cl hw_not
      set v : E := (InnerProductSpace.toDual ℝ E).symm f
      have hf_eq : ∀ x : E, f x = ⟪v, x⟫_ℝ := fun x ↦ by simp [v]
      have hv_ne : v ≠ 0 := by
        intro hv0
        obtain ⟨c₀, hc₀⟩ := hC₀_ne
        obtain ⟨y₀, hy₀⟩ := hne
        have h1 := hfu_sum (c₀ + y₀) ⟨c₀, hc₀, y₀, hy₀, rfl⟩
        simp [hf_eq, hv0] at h1 hfu_w
        linarith
      have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
      set ν : E := ‖v‖⁻¹ • v
      have hν1 : ‖ν‖ = 1 := by
        dsimp only [ν]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']
      obtain ⟨z, hzC, hz_max⟩ :=
        hC_comp.exists_isMaxOn hne
          (Continuous.continuousOn (continuous_const.inner continuous_id :
            Continuous fun y : E ↦ ⟪ν, y⟫_ℝ))
      have hz_cone : ν ∈ Optimization.normalCone C z := by
        refine ⟨hzC, fun y hy ↦ ?_⟩
        have hle : ⟪ν, y⟫_ℝ ≤ ⟪ν, z⟫_ℝ := hz_max hy
        rw [inner_sub_right]; linarith
      have hz_front : z ∈ frontier C := by
        refine ⟨hcl.closure_eq.symm ▸ hzC, fun hz_int ↦ ?_⟩
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz_int)
        have hmem : z + (ε / 2) • ν ∈ C := hball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (half_pos hε).le, hν1, mul_one]
          exact half_lt_self hε
        have hineq := hz_cone.2 _ hmem
        rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hν1] at hineq
        linarith
      have hc_mem : r • ν - z ∈ C₀ := by
        simp only [C₀, mem_iInter, Metric.mem_closedBall, dist_eq_norm]
        intro y hy
        have hyb := hsc.2.2.2 z hz_front ν hz_cone hν1 hy
        rw [Metric.mem_closedBall, dist_eq_norm] at hyb
        simpa only [show r • ν - z - -y = y - (z - r • ν) by abel] using hyb
      have hrν_mem : r • ν ∈ C₀ + C := ⟨r • ν - z, hc_mem, z, hzC, sub_add_cancel _ _⟩
      have hlt : f (r • ν) < f w := (hfu_sum _ hrν_mem).trans hfu_w
      rw [hf_eq, hf_eq] at hlt
      have hfv : ⟪v, r • ν⟫_ℝ = r * ‖v‖ := by
        dsimp only [ν]
        rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hvn.ne']
      have hfw : ⟪v, w⟫_ℝ ≤ r * ‖v‖ := by
        rw [mem_closedBall_zero_iff] at hw
        calc ⟪v, w⟫_ℝ ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
          _ ≤ ‖v‖ * r := mul_le_mul_of_nonneg_left hw hvn.le
          _ = r * ‖v‖ := mul_comm _ _
      linarith
    exact ⟨C₀, hC₀_ne, hC₀_cl, hC₀_cv, Subset.antisymm hsub hsup⟩
  tfae_have 3 → 2 := by
    rintro ⟨C₀, -, -, -, hEq⟩ z₁ hz₁ z₂ hz₂ n₁ hn₁ n₂ hn₂ h1 h2
    have hex_pair : ∀ (z n : E), z ∈ C → n ∈ Optimization.normalCone C z → ‖n‖ = 1 →
        ∃ c ∈ C₀, c + z = r • n ∧ n ∈ Optimization.normalCone C₀ c := by
      intro z n hz hn hn1
      have hrn : r • n ∈ C₀ + C := by
        rw [hEq, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, hn1, mul_one]
      rcases Set.mem_add.1 hrn with ⟨c, hc, z', hz', hcz'⟩
      have hzz' : ⟪n, z' - z⟫_ℝ ≤ 0 := hn.2 z' hz'
      have hcz : c + z ∈ Metric.closedBall (0 : E) r := hEq ▸ ⟨c, hc, z, hz, rfl⟩
      rw [mem_closedBall_zero_iff] at hcz
      have hnorm_sq : ‖(c + z) - r • n‖ ^ 2 ≤ 0 := by
        have hdiff : (c + z) - r • n = z - z' := by rw [← hcz']; abel
        have h1' : ⟪n, (c + z) - r • n⟫_ℝ ≥ 0 := by
          rw [hdiff, show z - z' = -(z' - z) by abel, inner_neg_right]; linarith
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr_pos.le, hn1, mul_one,
          real_inner_smul_right]
        have h2' : ⟪c + z, n⟫_ℝ ≥ r := by
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn1,
            real_inner_comm (c + z) n] at h1'
          linarith
        nlinarith [norm_nonneg (c + z)]
      have hcz_eq : c + z = r • n :=
        sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg ((c + z) - r • n)]))
      refine ⟨c, hc, hcz_eq, hc, fun c' hc' ↦ ?_⟩
      have hc'z : c' + z ∈ Metric.closedBall (0 : E) r := hEq ▸ ⟨c', hc', z, hz, rfl⟩
      rw [mem_closedBall_zero_iff] at hc'z
      have hcs : ⟪n, c' + z⟫_ℝ ≤ r := by
        calc ⟪n, c' + z⟫_ℝ ≤ ‖n‖ * ‖c' + z‖ := real_inner_le_norm _ _
          _ ≤ 1 * r := by rw [hn1]; exact mul_le_mul_of_nonneg_left hc'z zero_le_one
          _ = r := one_mul r
      have hcz_in : ⟪n, c + z⟫_ℝ = r := by
        rw [hcz_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, hn1]; ring
      rw [show c' - c = (c' + z) - (c + z) by abel, inner_sub_right]
      linarith
    obtain ⟨c₁, hc₁, hcz₁, hnc₁⟩ := hex_pair z₁ n₁ hn₁.1 hn₁ h1
    obtain ⟨c₂, hc₂, hcz₂, hnc₂⟩ := hex_pair z₂ n₂ hn₂.1 hn₂ h2
    have hmon : 0 ≤ ⟪c₁ - c₂, n₁ - n₂⟫_ℝ := by
      have h1' := hnc₁.2 c₂ hc₂
      have h2' := hnc₂.2 c₁ hc₁
      rw [show c₂ - c₁ = -(c₁ - c₂) by abel, inner_neg_right] at h1'
      rw [real_inner_comm (n₁ - n₂) (c₁ - c₂), inner_sub_left]
      linarith
    have hsum_diff : (c₁ - c₂) + (z₁ - z₂) = r • (n₁ - n₂) := by
      calc (c₁ - c₂) + (z₁ - z₂) = (c₁ + z₁) - (c₂ + z₂) := by abel
        _ = r • n₁ - r • n₂ := by rw [hcz₁, hcz₂]
        _ = r • (n₁ - n₂) := (smul_sub r n₁ n₂).symm
    have hident : ⟪z₁ - z₂, n₁ - n₂⟫_ℝ + ⟪c₁ - c₂, n₁ - n₂⟫_ℝ = r * ‖n₁ - n₂‖ ^ 2 := by
      rw [← inner_add_left, add_comm (z₁ - z₂) (c₁ - c₂), hsum_diff, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    linarith
  tfae_have 2 → 1 := fun hmono ↦ by
    rw [isStronglyConvexSet_iff_of_pos_ne_top hα₀ hαt]
    refine ⟨hne, hcl, hcv, fun z₁ hz₁ n₁ hn₁ h1 ↦ ?_⟩
    set c : E := z₁ - r • n₁
    have hcont : Continuous fun y : E ↦ ‖y - c‖ := (continuous_id.sub continuous_const).norm
    obtain ⟨z₂, hz₂C, hz₂_max⟩ := hC_comp.exists_isMaxOn hne hcont.continuousOn
    intro y hyC
    have hy_le : ‖y - c‖ ≤ ‖z₂ - c‖ := hz₂_max hyC
    suffices hle : ‖z₂ - c‖ ≤ r by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hy_le.trans hle
    by_cases hz2c : z₂ = c
    · rw [hz2c, sub_self, norm_zero]; exact hr_pos.le
    · set dz : ℝ := ‖z₂ - c‖
      have hd_pos : 0 < dz := norm_pos_iff.2 (sub_ne_zero.2 hz2c)
      set n₂ : E := dz⁻¹ • (z₂ - c)
      have hz2_eq : z₂ - c = dz • n₂ := by
        dsimp only [n₂]; rw [smul_inv_smul₀ hd_pos.ne']
      have h2 : ‖n₂‖ = 1 := by
        dsimp only [n₂]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
      have hn₂ : n₂ ∈ Optimization.normalCone C z₂ := by
        refine ⟨hz₂C, fun w hw ↦ ?_⟩
        have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 →
            2 * ⟪z₂ - c, w - z₂⟫_ℝ + t * ‖w - z₂‖ ^ 2 ≤ 0 := fun t ht0 ht1 ↦ by
          have hmem : (1 - t) • z₂ + t • w ∈ C :=
            hcv hz₂C hw (sub_nonneg.2 ht1) ht0.le (sub_add_cancel 1 t)
          have hmt := pow_le_pow_left₀ (norm_nonneg _) (hz₂_max hmem) 2
          have hexp : ((1 - t) • z₂ + t • w) - c = (z₂ - c) + t • (w - z₂) := by module
          rw [hexp, norm_add_sq_real, real_inner_smul_right, norm_smul,
            Real.norm_of_nonneg ht0.le, mul_pow] at hmt
          have hfac : t * (2 * ⟪z₂ - c, w - z₂⟫_ℝ + t * ‖w - z₂‖ ^ 2) ≤ 0 := by linarith
          exact nonpos_of_mul_nonpos_right hfac ht0
        have hin : ⟪z₂ - c, w - z₂⟫_ℝ ≤ 0 := by
          by_contra hpos; push Not at hpos
          have h1' := hstep 1 zero_lt_one le_rfl
          nlinarith [sq_nonneg ‖w - z₂‖]
        dsimp only [n₂]
        rw [real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hd_pos.le) hin
      have hz₂_front : z₂ ∈ frontier C := by
        refine ⟨hcl.closure_eq.symm ▸ hz₂C, fun hz_int ↦ ?_⟩
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz_int)
        have hmem : z₂ + (ε / 2) • n₂ ∈ C := hball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (half_pos hε).le, h2, mul_one]
          exact half_lt_self hε
        have hineq := hn₂.2 _ hmem
        rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h2] at hineq
        linarith
      have hmc := hmono z₁ hz₁ z₂ hz₂_front n₁ hn₁ n₂ hn₂ h1 h2
      have hdiff : z₁ - z₂ = r • n₁ - dz • n₂ := by
        calc z₁ - z₂ = (z₁ - c) - (z₂ - c) := by abel
          _ = r • n₁ - dz • n₂ := by rw [hz2_eq]; dsimp only [c]; abel
      have h11 : ⟪n₁, n₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
      have h22 : ⟪n₂, n₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
      have hcalc : ⟪z₁ - z₂, n₁ - n₂⟫_ℝ = (r + dz) * (1 - ⟪n₁, n₂⟫_ℝ) := by
        calc ⟪z₁ - z₂, n₁ - n₂⟫_ℝ = ⟪r • n₁ - dz • n₂, n₁ - n₂⟫_ℝ := by rw [hdiff]
          _ = ⟪r • n₁, n₁⟫_ℝ - ⟪r • n₁, n₂⟫_ℝ - (⟪dz • n₂, n₁⟫_ℝ - ⟪dz • n₂, n₂⟫_ℝ) := by
                rw [inner_sub_left, inner_sub_right, inner_sub_right]
          _ = r * ⟪n₁, n₁⟫_ℝ - r * ⟪n₁, n₂⟫_ℝ - (dz * ⟪n₂, n₁⟫_ℝ - dz * ⟪n₂, n₂⟫_ℝ) := by
                rw [real_inner_smul_left n₁ n₁ r, real_inner_smul_left n₁ n₂ r,
                  real_inner_smul_left n₂ n₁ dz, real_inner_smul_left n₂ n₂ dz]
          _ = (r + dz) * (1 - ⟪n₁, n₂⟫_ℝ) := by
                rw [h11, h22, real_inner_comm n₁ n₂]; ring
      have hn_sq : ‖n₁ - n₂‖ ^ 2 = 2 * (1 - ⟪n₁, n₂⟫_ℝ) := by
        rw [norm_sub_sq_real, h1, h2]; ring
      rw [hcalc, hn_sq] at hmc
      rcases (sub_nonneg.2 (by simpa [h1, h2] using real_inner_le_norm n₁ n₂ :
          ⟪n₁, n₂⟫_ℝ ≤ 1)).eq_or_lt with h0 | hpos
      · have hn_eq : n₁ = n₂ := by
          have hsq : ‖n₁ - n₂‖ ^ 2 = 0 := by rw [hn_sq, ← h0, mul_zero]
          exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
        have hz2_le := hn₁.2 z₂ hz₂C
        have hz2_sub : z₂ - z₁ = (dz - r) • n₁ := by
          calc z₂ - z₁ = (z₂ - c) - (z₁ - c) := by abel
            _ = dz • n₁ - r • n₁ := by rw [hz2_eq, ← hn_eq]; dsimp only [c]; abel
            _ = (dz - r) • n₁ := (sub_smul dz r n₁).symm
        rw [hz2_sub, real_inner_smul_right, h11] at hz2_le
        linarith
      · nlinarith
  tfae_finish

/-- Repaired `(1) ↔ (3)` equivalence of `Prop:SCProperties` requiring only `C ≠ Set.univ`
(boundedness follows automatically from either side). -/
theorem isStronglyConvexSet_iff_exists_add_eq_closedBall [FiniteDimensional ℝ E] {α : ℝ≥0∞}
    (hα₀ : α ≠ 0) (hαt : α ≠ ⊤) {C : Set E}
    (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) (hproper : C ≠ Set.univ) :
    IsStronglyConvexSet α C ↔
      ∃ C₀ : Set E, C₀.Nonempty ∧ IsClosed C₀ ∧ Convex ℝ C₀ ∧
        C₀ + C = Metric.closedBall (0 : E) α.toReal⁻¹ := by
  constructor
  · intro hsc
    have hbdd := isBounded_of_isStronglyConvexSet_ne_univ hα₀ hαt hproper hsc
    exact ((isStronglyConvexSet_tfae hα₀ hαt hne hcl hcv hbdd).out 1 3).1 hsc
  · rintro ⟨C₀, hC₀_ne, hC₀_cl, hC₀_cv, hEq⟩
    obtain ⟨c₀, hc₀⟩ := hC₀_ne
    have hbdd : Bornology.IsBounded C := by
      refine isBounded_closedBall (x := -c₀) (r := α.toReal⁻¹) |>.subset fun y hy ↦ ?_
      have hmem : c₀ + y ∈ Metric.closedBall (0 : E) α.toReal⁻¹ := hEq ▸ ⟨c₀, hc₀, y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]
      simpa [mem_closedBall_zero_iff] using hmem
    have hiff := (isStronglyConvexSet_tfae hα₀ hαt hne hcl hcv hbdd).out 1 3
    exact hiff.2 ⟨C₀, ⟨c₀, hc₀⟩, hC₀_cl, hC₀_cv, hEq⟩

end StronglyConvexProperties

section Lemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Diameter of a Minkowski sum with a closed ball (`r ≥ 0`) on any nontrivial normed space:
for any nonempty bounded `C₀`, `diam (C₀ + closedBall 0 r) = diam C₀ + 2 * r`. -/
theorem diam_add_closedBall_zero [Nontrivial E] {C₀ : Set E} (hne : C₀.Nonempty)
    (hbdd : Bornology.IsBounded C₀) {r : ℝ} (hr : 0 ≤ r) :
    Metric.diam (C₀ + Metric.closedBall (0 : E) r) = Metric.diam C₀ + 2 * r := by
  have hsum_bdd : Bornology.IsBounded (C₀ + Metric.closedBall (0 : E) r) := by
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
    refine isBounded_closedBall (x := (0 : E)) (r := R + r) |>.subset ?_
    rintro _ ⟨a, ha, u, hu, rfl⟩
    rw [mem_closedBall_zero_iff] at hu ⊢
    exact (norm_add_le a u).trans (add_le_add (by simpa [mem_closedBall_zero_iff] using hR ha) hu)
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg (by positivity))
      fun x hx y hy ↦ ?_
    rcases Set.mem_add.1 hx with ⟨a, ha, u, hu, rfl⟩
    rcases Set.mem_add.1 hy with ⟨b, hb, v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hu hv
    have hab : ‖a - b‖ ≤ Metric.diam C₀ := by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hbdd ha hb
    rw [dist_eq_norm, show (a + u) - (b + v) = (a - b) + (u - v) by abel]
    have htri : ‖(a - b) + (u - v)‖ ≤ ‖a - b‖ + ‖u - v‖ := norm_add_le _ _
    have huv : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ C₀, ∃ b ∈ C₀, Metric.diam C₀ - ε < ‖a - b‖ := by
      by_contra hnone; push Not at hnone
      have hle : Metric.diam C₀ ≤ Metric.diam C₀ - ε :=
        Metric.diam_le_of_forall_dist_le_of_nonempty hne fun a ha b hb ↦ by
          simpa [dist_eq_norm] using hnone a ha b hb
      linarith
    obtain ⟨u, hu1, hu_align⟩ : ∃ u : E, ‖u‖ = 1 ∧ ‖(a - b) + (2 * r) • u‖ = ‖a - b‖ + 2 * r := by
      by_cases hab0 : a = b
      · obtain ⟨v, hv⟩ := exists_ne (0 : E)
        have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
        refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']
        · rw [hab0, sub_self, zero_add, norm_zero, zero_add, norm_smul,
            Real.norm_of_nonneg (by positivity), norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne', mul_one]
      · have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab0)
        refine ⟨‖a - b‖⁻¹ • (a - b), ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
        · rw [show (a - b) + (2 * r) • (‖a - b‖⁻¹ • (a - b)) =
              (1 + (2 * r) * ‖a - b‖⁻¹) • (a - b) by module,
            norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, mul_assoc,
            inv_mul_cancel₀ hpos.ne', mul_one]
    have hx_mem : a + r • u ∈ C₀ + Metric.closedBall (0 : E) r :=
      ⟨a, ha, r • u,
        by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr, hu1, mul_one], rfl⟩
    have hy_mem : b + (-r) • u ∈ C₀ + Metric.closedBall (0 : E) r :=
      ⟨b, hb, (-r) • u, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr,
          hu1, mul_one], rfl⟩
    have hdist := Metric.dist_le_diam_of_mem hsum_bdd hx_mem hy_mem
    rw [dist_eq_norm, show (a + r • u) - (b + (-r) • u) = (a - b) + (2 * r) • u by module,
      hu_align] at hdist
    linarith

/-- **Lemma 1 (`Lem:SmoothDiam`)**: on a finite-dimensional nontrivial real inner product space `E`,
for `0 < β ≤ ∞` and finite `D`, a nonempty closed convex set `C` is `β`-smooth with `diam C ≤ D`
if and only if `C = C₀ + closedBall 0 β⁻¹.toReal` for some nonempty closed convex bounded `C₀` with
`diam C₀ ≤ D - 2 * β⁻¹.toReal`. -/
theorem isSmoothSet_and_diam_le_iff [FiniteDimensional ℝ E] [Nontrivial E]
    {β : ℝ≥0∞} (hβ₀ : β ≠ 0) {D : ℝ} {C : Set E}
    (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) :
    (IsSmoothSet β C ∧ Bornology.IsBounded C ∧ Metric.diam C ≤ D) ↔
      ∃ C₀ : Set E, C₀.Nonempty ∧ IsClosed C₀ ∧ Convex ℝ C₀ ∧ Bornology.IsBounded C₀ ∧
        Metric.diam C₀ ≤ D - 2 * β⁻¹.toReal ∧
        C₀ + Metric.closedBall (0 : E) β⁻¹.toReal = C := by
  have hr_nn : 0 ≤ β⁻¹.toReal := ENNReal.toReal_nonneg
  constructor
  · rintro ⟨hSm, hbdd, hdiam⟩
    obtain ⟨C₀, hC₀_ne, hC₀_cl, hC₀_cv, hEq⟩ :=
      ((isSmoothSet_tfae hβ₀ hne hcl hcv).out 1 3).1 hSm
    have hC₀_bdd : Bornology.IsBounded C₀ :=
      hbdd.subset fun x hx ↦ hEq ▸ ⟨x, hx, 0, Metric.mem_closedBall_self hr_nn, add_zero x⟩
    have hd_eq : Metric.diam C = Metric.diam C₀ + 2 * β⁻¹.toReal := by
      rw [← hEq]; exact diam_add_closedBall_zero hC₀_ne hC₀_bdd hr_nn
    exact ⟨C₀, hC₀_ne, hC₀_cl, hC₀_cv, hC₀_bdd, by linarith, hEq⟩
  · rintro ⟨C₀, hC₀_ne, hC₀_cl, hC₀_cv, hC₀_bdd, hdiam₀, hEq⟩
    have hiff := (isSmoothSet_tfae hβ₀ hne hcl hcv).out 1 3
    have hSm : IsSmoothSet β C := hiff.2 ⟨C₀, hC₀_ne, hC₀_cl, hC₀_cv, hEq⟩
    have hbdd : Bornology.IsBounded C := by
      rw [← hEq]
      obtain ⟨R, hR⟩ := hC₀_bdd.subset_closedBall (0 : E)
      refine isBounded_closedBall (x := (0 : E)) (r := R + β⁻¹.toReal) |>.subset ?_
      rintro _ ⟨a, ha, u, hu, rfl⟩
      rw [mem_closedBall_zero_iff] at hu ⊢
      exact (norm_add_le a u).trans (add_le_add (by simpa [mem_closedBall_zero_iff] using hR ha) hu)
    have hd_eq : Metric.diam C = Metric.diam C₀ + 2 * β⁻¹.toReal := by
      rw [← hEq]; exact diam_add_closedBall_zero hC₀_ne hC₀_bdd hr_nn
    exact ⟨hSm, hbdd, by linarith⟩

/-- **Lemma 2 (`Lem:SmoothSCParam`)**: on a finite-dimensional real inner product space `E`, for
`0 < α ≤ β ≤ ∞` (with `γ = effGamma α β = (α⁻¹ - β⁻¹)⁻¹`), a nonempty proper closed convex set `C`
is `α`-strongly convex and `β`-smooth if and only if `C = C₀ + closedBall 0 β⁻¹.toReal` for some
`γ`-strongly convex set `C₀`. -/
theorem isStronglyConvexSet_and_isSmoothSet_iff [FiniteDimensional ℝ E]
    {α β : ℝ≥0∞} (hα₀ : α ≠ 0) (hαβ : α ≤ β) {C : Set E}
    (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) (hproper : C ≠ Set.univ) :
    (IsStronglyConvexSet α C ∧ IsSmoothSet β C) ↔
      ∃ C₀ : Set E, IsStronglyConvexSet (effGamma α β) C₀ ∧
        C₀ + Metric.closedBall (0 : E) β⁻¹.toReal = C := by
  have hβ₀ : β ≠ 0 := (pos_iff_ne_zero.2 hα₀ |>.trans_le hαβ).ne'
  have hrβ_nn : 0 ≤ β⁻¹.toReal := ENNReal.toReal_nonneg
  by_cases hαt : α = ⊤
  · have hβt : β = ⊤ := top_unique (hαt ▸ hαβ)
    subst hαt hβt
    simp only [effGamma_top, ENNReal.inv_top, ENNReal.toReal_zero, Metric.closedBall_zero,
      isSmoothSet_top_iff, isStronglyConvexSet_top_iff]
    constructor
    · rintro ⟨hsc, -⟩
      refine ⟨C, hsc, ?_⟩
      ext x; simp
    · rintro ⟨C₀, hsc₀, hEq⟩
      have hEq' : C₀ = C := by
        rw [← hEq]; ext x; simp
      rw [hEq'] at hsc₀
      exact ⟨hsc₀, hne, hcl, hcv⟩
  · by_cases hEq_αβ : α = β
    · subst hEq_αβ
      have hγ_top : effGamma α α = ⊤ := by
        rw [effGamma_def, tsub_self, ENNReal.inv_zero]
      have hαpos : 0 < α.toReal := ENNReal.toReal_pos hα₀ hαt
      have hr_pos : 0 < α⁻¹.toReal := by rw [ENNReal.toReal_inv]; exact inv_pos.2 hαpos
      rw [hγ_top]
      constructor
      · rintro ⟨hsc, hsm⟩
        obtain ⟨C₀sm, hsm_ne, hsm_cl, hsm_cv, hEq_sm⟩ :=
          ((isSmoothSet_tfae hα₀ hne hcl hcv).out 1 3).1 hsm
        obtain ⟨C₀sc, hsc_ne, hsc_cl, hsc_cv, hEq_sc⟩ :=
          (isStronglyConvexSet_iff_exists_add_eq_closedBall hα₀ hαt hne hcl hcv hproper).1 hsc
        have hC_bdd : Bornology.IsBounded C :=
          isBounded_of_isStronglyConvexSet_ne_univ hα₀ hαt hproper hsc
        have hsm_bdd : Bornology.IsBounded C₀sm :=
          hC_bdd.subset fun x hx ↦
            hEq_sm ▸ ⟨x, hx, 0, Metric.mem_closedBall_self hr_pos.le, add_zero x⟩
        have hsc_bdd : Bornology.IsBounded C₀sc := by
          obtain ⟨y₀, hy₀⟩ := hne
          refine isBounded_closedBall (x := -y₀) (r := α.toReal⁻¹) |>.subset fun c hc ↦ ?_
          have hm : c + y₀ ∈ Metric.closedBall (0 : E) α.toReal⁻¹ := hEq_sc ▸ ⟨c, hc, y₀, hy₀, rfl⟩
          rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
          simpa [mem_closedBall_zero_iff] using hm
        let Ksm : ConvexBody E :=
          ⟨C₀sm, hsm_cv, Metric.isCompact_of_isClosed_isBounded hsm_cl hsm_bdd, hsm_ne⟩
        let Ksc : ConvexBody E :=
          ⟨C₀sc, hsc_cv, Metric.isCompact_of_isClosed_isBounded hsc_cl hsc_bdd, hsc_ne⟩
        let B : ConvexBody E := ConvexBody.closedBall (0 : E) _ hr_pos.le
        have hadd_eq : Ksc + Ksm + B = 0 + B := by
          apply ConvexBody.ext
          simp only [ConvexBody.coe_add, ConvexBody.coe_zero, ConvexBody.coe_closedBall, B, Ksc,
            Ksm, ConvexBody.coe_mk]
          rw [add_assoc, hEq_sm, hEq_sc, ENNReal.toReal_inv]
          ext y
          simp
        have hsum_zero : Ksc + Ksm = 0 := ConvexBody.add_right_cancel_iff.1 hadd_eq
        have hsm_sub : C₀sm.Subsingleton := by
          intro a ha b hb
          obtain ⟨c, hc⟩ := hsc_ne
          have h1 : c + a = 0 := by
            have hm : c + a ∈ ((0 : ConvexBody E) : Set E) := hsum_zero ▸ ⟨c, hc, a, ha, rfl⟩
            simpa using hm
          have h2 : c + b = 0 := by
            have hm : c + b ∈ ((0 : ConvexBody E) : Set E) := hsum_zero ▸ ⟨c, hc, b, hb, rfl⟩
            simpa using hm
          exact add_left_cancel (h1.trans h2.symm)
        exact ⟨C₀sm, isStronglyConvexSet_top_iff.2 ⟨hsm_ne, hsm_cl, hsm_cv, hsm_sub⟩, hEq_sm⟩
      · rintro ⟨C₀, hsc₀, hEq⟩
        rw [isStronglyConvexSet_top_iff] at hsc₀
        rcases hsc₀ with ⟨hC₀_ne, hC₀_cl, hC₀_cv, hC₀_sub⟩
        obtain ⟨x₀, hx₀⟩ := hC₀_ne
        have hC₀_eq : C₀ = {x₀} := Set.Subset.antisymm (fun y hy ↦ hC₀_sub hy hx₀)
          (Set.singleton_subset_iff.2 hx₀)
        have hiff := (isSmoothSet_tfae hα₀ hne hcl hcv).out 1 3
        have hsm : IsSmoothSet α C := hiff.2 ⟨C₀, ⟨x₀, hx₀⟩, hC₀_cl, hC₀_cv, hEq⟩
        have hsc : IsStronglyConvexSet α C := by
          refine (isStronglyConvexSet_iff_exists_add_eq_closedBall hα₀ hαt hne hcl hcv hproper).2 ?_
          refine ⟨{-x₀}, Set.singleton_nonempty (-x₀), isClosed_singleton, convex_singleton (-x₀),
            ?_⟩
          rw [← hEq, hC₀_eq, ← add_assoc, ENNReal.toReal_inv]
          ext y
          simp
        exact ⟨hsc, hsm⟩
    · have hlt : α < β := lt_of_le_of_ne hαβ hEq_αβ
      have hαi_t : α⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hα₀
      have hβi_lt : β⁻¹ < α⁻¹ := ENNReal.inv_lt_inv.2 hlt
      have hsub_pos : 0 < α⁻¹ - β⁻¹ := tsub_pos_iff_lt.2 hβi_lt
      have hsub_t : α⁻¹ - β⁻¹ ≠ ⊤ := ne_top_of_le_ne_top hαi_t tsub_le_self
      have hγ₀ : effGamma α β ≠ 0 := by rw [effGamma_def]; exact ENNReal.inv_ne_zero.2 hsub_t
      have hγt : effGamma α β ≠ ⊤ := by rw [effGamma_def]; exact ENNReal.inv_ne_top.2 hsub_pos.ne'
      have hr_split : (effGamma α β).toReal⁻¹ + β⁻¹.toReal = α.toReal⁻¹ := by
        rw [← ENNReal.toReal_inv, effGamma_def, inv_inv,
          ENNReal.toReal_sub_of_le hβi_lt.le hαi_t, ENNReal.toReal_inv]
        ring
      have hrγ_pos : 0 < (effGamma α β).toReal⁻¹ :=
        inv_pos.2 (ENNReal.toReal_pos hγ₀ hγt)
      constructor
      · rintro ⟨hsc, hsm⟩
        obtain ⟨C₀sm, hsm_ne, hsm_cl, hsm_cv, hEq_sm⟩ :=
          ((isSmoothSet_tfae hβ₀ hne hcl hcv).out 1 3).1 hsm
        obtain ⟨C₀sc, hsc_ne, hsc_cl, hsc_cv, hEq_sc⟩ :=
          (isStronglyConvexSet_iff_exists_add_eq_closedBall hα₀ hαt hne hcl hcv hproper).1 hsc
        have hC_bdd : Bornology.IsBounded C :=
          isBounded_of_isStronglyConvexSet_ne_univ hα₀ hαt hproper hsc
        have hsm_bdd : Bornology.IsBounded C₀sm :=
          hC_bdd.subset fun x hx ↦
            hEq_sm ▸ ⟨x, hx, 0, Metric.mem_closedBall_self hrβ_nn, add_zero x⟩
        have hsc_bdd : Bornology.IsBounded C₀sc := by
          obtain ⟨y₀, hy₀⟩ := hne
          refine isBounded_closedBall (x := -y₀) (r := α.toReal⁻¹) |>.subset fun c hc ↦ ?_
          have hm : c + y₀ ∈ Metric.closedBall (0 : E) α.toReal⁻¹ := hEq_sc ▸ ⟨c, hc, y₀, hy₀, rfl⟩
          rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
          simpa [mem_closedBall_zero_iff] using hm
        let Ksm : ConvexBody E :=
          ⟨C₀sm, hsm_cv, Metric.isCompact_of_isClosed_isBounded hsm_cl hsm_bdd, hsm_ne⟩
        let Ksc : ConvexBody E :=
          ⟨C₀sc, hsc_cv, Metric.isCompact_of_isClosed_isBounded hsc_cl hsc_bdd, hsc_ne⟩
        let Bβ : ConvexBody E := ConvexBody.closedBall (0 : E) _ hrβ_nn
        let Bγ : ConvexBody E := ConvexBody.closedBall (0 : E) _ hrγ_pos.le
        have hadd_eq : Ksc + Ksm + Bβ = Bγ + Bβ := by
          apply ConvexBody.ext
          simp only [ConvexBody.coe_add, ConvexBody.coe_closedBall, Bβ, Bγ, Ksc, Ksm,
            ConvexBody.coe_mk]
          rw [add_assoc, hEq_sm, hEq_sc,
            closedBall_zero_add_closedBall_zero hrγ_pos.le hrβ_nn, hr_split]
        have hcancel : Ksc + Ksm = Bγ := ConvexBody.add_right_cancel_iff.1 hadd_eq
        have hEq_γ : C₀sc + C₀sm = Metric.closedBall (0 : E) (effGamma α β).toReal⁻¹ := by
          have h := congrArg (fun K : ConvexBody E ↦ (K : Set E)) hcancel
          simpa only [ConvexBody.coe_add, ConvexBody.coe_closedBall, Bγ, Ksc, Ksm,
            ConvexBody.coe_mk] using h
        have hiff := (isStronglyConvexSet_tfae hγ₀ hγt hsm_ne hsm_cl hsm_cv hsm_bdd).out 1 3
        have hsc_sm : IsStronglyConvexSet (effGamma α β) C₀sm :=
          hiff.2 ⟨C₀sc, hsc_ne, hsc_cl, hsc_cv, hEq_γ⟩
        exact ⟨C₀sm, hsc_sm, hEq_sm⟩
      · rintro ⟨C₀, hsc₀, hEq⟩
        have hsc₀' := hsc₀
        rw [isStronglyConvexSet_def] at hsc₀'
        have hC₀_ne : C₀.Nonempty := hsc₀'.1
        have hC₀_cl : IsClosed C₀ := hsc₀'.2.1
        have hC₀_cv : Convex ℝ C₀ := hsc₀'.2.2.1
        have hiff := (isSmoothSet_tfae hβ₀ hne hcl hcv).out 1 3
        have hsm : IsSmoothSet β C := hiff.2 ⟨C₀, hC₀_ne, hC₀_cl, hC₀_cv, hEq⟩
        have hC₀_proper : C₀ ≠ Set.univ := fun huniv ↦ by
          apply hproper
          rw [← hEq, huniv]
          exact Set.eq_univ_of_forall fun y ↦
            ⟨y, trivial, 0, Metric.mem_closedBall_self hrβ_nn, add_zero y⟩
        obtain ⟨C₀', hne', hcl', hcv', hEq'⟩ :=
          (isStronglyConvexSet_iff_exists_add_eq_closedBall hγ₀ hγt hC₀_ne hC₀_cl hC₀_cv
            hC₀_proper).1 hsc₀
        have hsc : IsStronglyConvexSet α C := by
          refine (isStronglyConvexSet_iff_exists_add_eq_closedBall hα₀ hαt hne hcl hcv hproper).2 ?_
          refine ⟨C₀', hne', hcl', hcv', ?_⟩
          rw [← hEq, ← add_assoc, hEq',
            closedBall_zero_add_closedBall_zero hrγ_pos.le hrβ_nn, hr_split]
        exact ⟨hsc, hsm⟩

end Lemmas

end Papers.arxiv_2410_14811
