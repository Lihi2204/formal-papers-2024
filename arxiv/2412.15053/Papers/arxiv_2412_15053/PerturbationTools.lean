module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.AngleOptimization

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Perturbation, Angle-Increase, and Sliding Tools for Maximal Optimal Guardings

This module develops the perturbation machinery used to prove Lemmas 7–11 and Lemma 6:

1. **Finite-checkpoint coverage** (`arcParamCheckpoints`,
   `forall_sees_Icc_iff_arcParamCheckpoints`): by Observation 1, a point covers a contiguous
   boundary arc `[a, b]` if and only if it sees the finite set of endpoints and integer vertex
   parameters inside `[a, b]`.
2. **Connected visible subarc maximality** (`subset_arc_of_connected_sees`).
3. **Algebraic angle-increase inequality** (`ccwAngle0_sub_smul_gt`,
   `guardAngle_strict_increase_contradiction`): moving a guard along a direction `d` with
   `0 < cross u d / normSq u - cross v d / normSq v` strictly increases `ccwAngle0`.
4. **Endpoint reflex-side bounds** (`endpoint_reflex_side_first`, `endpoint_reflex_side_last`):
   any reflex vertex on `openSegment p endpoint` either forces `p` onto a collinear edge/extension
   or has its exterior cone strictly on the non-arc side of the ray.
5. **Master sliding lemma** (`OnEdgeOrExtLine`, `mem_candidateSetQ_of_transverse_lines`,
   `onEdgeOrExtLine_of_slide`, `master_sliding_lemma`,
   `slide_contradiction_of_unblocked_endpoints`).
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-! ### Finite checkpoint reduction via Observation 1 -/

/-- The finite set of boundary parameter checkpoints for `[a, b]`: endpoints `a, b` together with
all integer parameters `k ∈ [⌈a⌉, ⌊b⌋]`. -/
noncomputable def arcParamCheckpoints (a b : ℝ) : Finset ℝ :=
  insert a (insert b ((Finset.Icc ⌈a⌉ ⌊b⌋).image (fun k : ℤ => (k : ℝ))))

theorem arcParamCheckpoints_subset_Icc {a b : ℝ} (hab : a ≤ b) :
    ∀ t ∈ arcParamCheckpoints a b, t ∈ Icc a b := by
  intro t ht
  unfold arcParamCheckpoints at ht
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at ht
  rcases ht with rfl | rfl | ⟨k, ⟨h1, h2⟩, rfl⟩
  · exact ⟨le_rfl, hab⟩
  · exact ⟨hab, le_rfl⟩
  · exact ⟨le_trans (Int.le_ceil a) (by exact_mod_cast h1),
      le_trans (by exact_mod_cast h2) (Int.floor_le b)⟩

private theorem boundaryParam_mem_segment_of_same_edge {n : ℕ} [NeZero n] (poly : Polygon ℂ n)
    {k : ℤ} {u t v : ℝ} (hku : (k : ℝ) ≤ u) (hut : u ≤ t) (htv : t ≤ v)
    (hvk : v ≤ (k : ℝ) + 1) :
    poly.boundaryParam t ∈ segment ℝ (poly.boundaryParam u) (poly.boundaryParam v) ∧
      segment ℝ (poly.boundaryParam u) (poly.boundaryParam v) ⊆ polyRegion poly := by
  set e : Fin n := (ZMod.finEquiv n).symm k
  set ue := poly (nextVertex e) - poly e
  have hedge : ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      poly.boundaryParam s = poly e + (s - (k : ℝ)) • ue := fun s hs => by
    rw [poly.boundaryParam_eq_edgePath k hs]
    have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (s - (k : ℝ))
    change poly.edgePath ℝ e _ = _ at hl; rw [hl]; dsimp only [ue]; module
  have hsubE : segment ℝ (poly e) (poly (nextVertex e)) ⊆ polyRegion poly := by
    refine Subset.trans ?_ (edgeSet_subset_polyRegion poly e)
    rintro z ⟨α, β, hα, hβ, hαβ, rfl⟩
    rw [Polygon.edgeSet_eq_image_edgePath]
    refine ⟨β, ⟨hβ, by linarith⟩, ?_⟩
    have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) β
    change poly.edgePath ℝ e β = _ at hl; rw [hl, show α = 1 - β by linarith]
  have hpt : ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      poly.boundaryParam s ∈ segment ℝ (poly e) (poly (nextVertex e)) := fun s hs => by
    rw [hedge s hs]
    refine ⟨1 - (s - (k : ℝ)), s - (k : ℝ), by linarith [hs.2], by linarith [hs.1], by ring, ?_⟩
    dsimp only [ue]; module
  have hseg_sub : segment ℝ (poly.boundaryParam u) (poly.boundaryParam v) ⊆ polyRegion poly :=
    ((convex_segment (poly e) (poly (nextVertex e))).segment_subset
      (hpt u ⟨hku, le_trans (le_trans hut htv) hvk⟩)
      (hpt v ⟨le_trans hku (le_trans hut htv), hvk⟩)).trans hsubE
  refine ⟨?_, hseg_sub⟩
  rcases eq_or_lt_of_le (le_trans hut htv) with heq | hlt
  · have htu : t = u := le_antisymm (by linarith) hut
    rw [htu]; exact left_mem_segment ℝ _ _
  · set lam := (t - u) / (v - u)
    refine ⟨1 - lam, lam, sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)),
      div_nonneg (by linarith) (by linarith), by ring, ?_⟩
    rw [hedge u ⟨hku, le_trans (le_trans hut htv) hvk⟩,
      hedge v ⟨le_trans hku (le_trans hut htv), hvk⟩,
      hedge t ⟨le_trans hku hut, le_trans htv hvk⟩]
    have hcalc : (1 - lam) • (poly e + (u - (k : ℝ)) • ue) +
        lam • (poly e + (v - (k : ℝ)) • ue) =
        poly e + (u - (k : ℝ) + lam * (v - u)) • ue := by module
    rw [hcalc]
    have hdiv : lam * (v - u) = t - u := div_mul_cancel₀ _ (by linarith)
    rw [hdiv]; congr 1; congr 1; ring

/-- By Observation 1 (`edge_covering_endpoints_obs`), a point `p` sees every point of the boundary
arc `[a, b]` if and only if it sees the finitely many checkpoints `arcParamCheckpoints a b`. -/
theorem forall_sees_Icc_iff_arcParamCheckpoints {n : ℕ} [NeZero n] (poly : Polygon ℂ n)
    {p : ℂ} {a b : ℝ} (hab : a ≤ b) :
    (∀ t ∈ Icc a b, Sees poly p (poly.boundaryParam t)) ↔
      (∀ t ∈ arcParamCheckpoints a b, Sees poly p (poly.boundaryParam t)) := by
  refine ⟨fun h t ht => h t (arcParamCheckpoints_subset_Icc hab t ht), fun h t ht => ?_⟩
  set k : ℤ := ⌊t⌋
  set u := max a (k : ℝ)
  set v := min b ((k : ℝ) + 1)
  have hu_mem : u ∈ arcParamCheckpoints a b := by
    unfold arcParamCheckpoints
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    rcases le_total a (k : ℝ) with h1 | h1
    · right; right
      refine ⟨k, ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr (le_trans (Int.floor_le t) ht.2)⟩, ?_⟩
      exact (max_eq_right h1).symm
    · left; exact max_eq_left h1
  have hv_mem : v ∈ arcParamCheckpoints a b := by
    unfold arcParamCheckpoints
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    rcases le_total ((k : ℝ) + 1) b with h1 | h1
    · right; right
      refine ⟨k + 1, ⟨Int.ceil_le.mpr (by push_cast; linarith [ht.1, Int.lt_floor_add_one t]),
        Int.le_floor.mpr (by push_cast; exact h1)⟩, ?_⟩
      push_cast; exact (min_eq_right h1).symm
    · right; left; exact min_eq_left h1
  have hku : (k : ℝ) ≤ u := le_max_right _ _
  have hut : u ≤ t := max_le ht.1 (Int.floor_le t)
  have htv : t ≤ v := le_min ht.2 (Int.lt_floor_add_one t).le
  have hvk : v ≤ (k : ℝ) + 1 := min_le_right _ _
  obtain ⟨ht_seg, hseg_sub⟩ := boundaryParam_mem_segment_of_same_edge poly hku hut htv hvk
  exact (edge_covering_endpoints_obs hseg_sub).mpr ⟨h u hu_mem, h v hv_mem⟩ _ ht_seg

/-- Membership in `coveringRegion poly g.arc` characterized by the finite checkpoint set. -/
theorem mem_coveringRegion_arc_iff_arcParamCheckpoints {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) {p : ℂ} :
    p ∈ coveringRegion poly g.arc ↔
      p ∈ polyRegion poly ∧
        ∀ t ∈ arcParamCheckpoints g.startParam g.endParam, Sees poly p (poly.boundaryParam t) := by
  rw [mem_coveringRegion_iff, ← forall_sees_Icc_iff_arcParamCheckpoints poly g.param_le]
  constructor
  · rintro ⟨hp, hcov⟩
    exact ⟨hp, fun t ht => hcov _ (by rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t,
      ht, rfl⟩)⟩
  · rintro ⟨hp, hcov⟩
    refine ⟨hp, fun x hx => ?_⟩
    rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact hcov t ht

/-! ### Disjointness from `Q` and connected visible subarcs -/

/-- Under the contradiction hypothesis `hnoQ`, no point covering `(Γ.guards i).arc` can belong to
`candidateSetQ poly`. -/
theorem coveringRegion_disjoint_candidateSetQ {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hopt : Γ.IsOptimal)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) {p : ℂ} (hp : p ∈ coveringRegion poly (Γ.guards i).arc) :
    p ∉ candidateSetQ poly := by
  let g := Γ.guards i
  let g' : ContiguousGuard poly :=
    { pos := p
      startParam := g.startParam
      endParam := g.endParam
      param_le := g.param_le
      span_le := g.span_le
      pos_mem := (mem_coveringRegion_iff.mp hp).1
      covers := fun t ht => (mem_coveringRegion_iff.mp hp).2 _ (by
        rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t, ht, rfl⟩) }
  let Γ' : ContiguousGuarding poly m :=
    { guards := Function.update Γ.guards i g'
      covers_boundary := fun x hx => by
        obtain ⟨j, hj⟩ := Γ.covers_boundary x hx
        by_cases hji : j = i
        · subst hji; refine ⟨j, ?_⟩
          rw [Function.update_self, ContiguousGuard.arc_eq]
          rw [ContiguousGuard.arc_eq] at hj; exact hj
        · exact ⟨j, by rw [Function.update_of_ne hji]; exact hj⟩ }
  have h := hnoQ m Γ' (ContiguousGuarding.isOptimal_iff.mpr
    (ContiguousGuarding.isOptimal_iff.mp hopt)) i
  dsimp only [Γ'] at h; rw [Function.update_self] at h
  exact h

/-- A guard in a non-star-shaped simple polygon has strictly less than full boundary span. -/
theorem guard_span_lt_of_notStarShaped {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hnotStar : ¬ IsStarShaped poly) (g : ContiguousGuard poly) :
    g.endParam - g.startParam < (n : ℝ) := by
  refine lt_of_le_of_ne g.span_le fun heq => hnotStar ?_
  rw [isStarShaped_iff_sees_boundary hs]
  refine ⟨g.pos, g.pos_mem, fun x hx => ?_⟩
  rw [← boundaryArc_full_eq_boundary poly g.startParam, ← heq, add_sub_cancel] at hx
  exact g.sees_of_mem_arc (by rw [ContiguousGuard.arc_eq]; exact hx)

/-- Any maximal guard `g` in a non-star-shaped polygon absorbs every connected visible parameter
interval `[a, b]` intersecting `[g.startParam, g.endParam]`. -/
theorem subset_arc_of_connected_sees {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hnotStar : ¬ IsStarShaped poly)
    {g : ContiguousGuard poly} (hmax : g.IsMaximal)
    {t₀ a b : ℝ} (ht₀_g : t₀ ∈ Icc g.startParam g.endParam)
    (ht₀_ab : t₀ ∈ Icc a b)
    (hcov : ∀ t ∈ Icc a b, Sees poly g.pos (poly.boundaryParam t)) :
    Icc a b ⊆ Icc g.startParam g.endParam ∧ boundaryArc poly a b ⊆ g.arc := by
  rw [ContiguousGuard.isMaximal_iff] at hmax
  have hstar_of_ge : ∀ {u v : ℝ}, (n : ℝ) ≤ v - u →
      (∀ t ∈ Icc u v, Sees poly g.pos (poly.boundaryParam t)) → False := by
    intro u v hspan hcv
    apply hnotStar
    rw [isStarShaped_iff_sees_boundary hs]
    refine ⟨g.pos, g.pos_mem, fun x hx => ?_⟩
    rw [← boundaryArc_full_eq_boundary poly u, mem_boundaryArc_iff] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact hcv t ⟨ht.1, le_trans ht.2 (by linarith)⟩
  have ha_ge : g.startParam ≤ a := by
    by_contra hlt; push Not at hlt
    have hcov_all : ∀ t ∈ Icc a g.endParam, Sees poly g.pos (poly.boundaryParam t) := fun t ht => by
      rcases le_total t g.startParam with h1 | h1
      · exact hcov t ⟨ht.1, le_trans h1 (le_trans ht₀_g.1 ht₀_ab.2)⟩
      · exact g.covers t ⟨h1, ht.2⟩
    rcases le_or_gt (g.endParam - a) (n : ℝ) with hsp | hsp
    · exact hmax.1 a hlt hsp hcov_all
    · exact hstar_of_ge hsp.le hcov_all
  have hb_le : b ≤ g.endParam := by
    by_contra hgt; push Not at hgt
    have hcov_all : ∀ t ∈ Icc g.startParam b, Sees poly g.pos (poly.boundaryParam t) :=
      fun t ht => by
      rcases le_total t g.endParam with h1 | h1
      · exact g.covers t ⟨ht.1, h1⟩
      · exact hcov t ⟨le_trans ht₀_ab.1 (le_trans ht₀_g.2 h1), ht.2⟩
    rcases le_or_gt (b - g.startParam) (n : ℝ) with hsp | hsp
    · exact hmax.2 b hgt hsp hcov_all
    · exact hstar_of_ge hsp.le hcov_all
  refine ⟨fun t ht => ⟨le_trans ha_ge ht.1, le_trans ht.2 hb_le⟩, fun x hx => ?_⟩
  rw [mem_boundaryArc_iff] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
  exact ⟨t, ⟨le_trans ha_ge ht.1, le_trans ht.2 hb_le⟩, rfl⟩

/-! ### Algebraic angle-increase perturbation lemma -/

/-- **Algebraic angle-increase inequality**: for nonzero `u, v : ℂ` with `0 < ccwAngle0 u v` and
a direction `d : ℂ` satisfying `0 < cross u d / normSq u - cross v d / normSq v`, subtracting a
small positive multiple `τ • d` strictly increases `ccwAngle0`. -/
theorem ccwAngle0_sub_smul_gt {u v d : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hang_pos : 0 < ccwAngle0 u v)
    (hderiv : 0 < cross u d / Complex.normSq u - cross v d / Complex.normSq v) :
    ∃ τ₁ > 0, ∀ τ ∈ Ioo (0 : ℝ) τ₁,
      u - τ • d ≠ 0 ∧ v - τ • d ≠ 0 ∧ ccwAngle0 u v < ccwAngle0 (u - τ • d) (v - τ • d) := by
  set a := d / v
  set b := d / u
  set Δ := cross u d / Complex.normSq u - cross v d / Complex.normSq v
  have hΔ_eq : b.im - a.im = Δ := by
    dsimp only [a, b, Δ]
    rw [div_im_eq_cross_div_normSq, div_im_eq_cross_div_normSq]
  set q : ℝ → ℂ := fun τ => (1 - (τ : ℂ) * a) / (1 - (τ : ℂ) * b)
  have hq0 : q 0 = 1 := by simp [q]
  have hq_cont : ContinuousAt q 0 := by
    have hnum : ContinuousAt (fun τ : ℝ => (1 : ℂ) - (τ : ℂ) * a) 0 := by fun_prop
    have hden : ContinuousAt (fun τ : ℝ => (1 : ℂ) - (τ : ℂ) * b) 0 := by fun_prop
    exact hnum.div hden (by simp)
  have harg_cont : ContinuousAt (fun τ : ℝ => (q τ).arg) 0 :=
    (Complex.continuousAt_arg (by rw [hq0]; exact Complex.one_mem_slitPlane)).comp hq_cont
  have harg0 : (q 0).arg = 0 := by rw [hq0, Complex.arg_one]
  have hgap : 0 < 2 * Real.pi - ccwAngle0 u v := sub_pos.mpr (ccwAngle0_lt_two_pi u v)
  have hev_arg : ∀ᶠ τ in 𝓝 (0 : ℝ), (q τ).arg < 2 * Real.pi - ccwAngle0 u v :=
    harg_cont.tendsto.eventually (by rw [harg0]; exact gt_mem_nhds hgap)
  obtain ⟨δ_arg, hδ_arg, hball_arg⟩ := Metric.eventually_nhds_iff.mp hev_arg
  set M := |a.im * b.re - a.re * b.im| + 1
  have hM : 0 < M := by positivity
  set τ₁ := min δ_arg (min (1 / (2 * (‖b‖ + 1)))
    (min (1 / (2 * (‖a‖ + 1))) (Δ / (2 * M))))
  have hτ₁ : 0 < τ₁ :=
    lt_min hδ_arg (lt_min (by positivity) (lt_min (by positivity) (div_pos hderiv (by positivity))))
  refine ⟨τ₁, hτ₁, fun τ hτ => ?_⟩
  have hτ_b : τ * ‖b‖ < 1 / 2 := by
    have h1 : τ < 1 / (2 * (‖b‖ + 1)) :=
      lt_of_lt_of_le hτ.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 := mul_lt_mul_of_pos_right h1 (show 0 < ‖b‖ + 1 by positivity)
    have h3 : 1 / (2 * (‖b‖ + 1)) * (‖b‖ + 1) = 1 / 2 := by
      field_simp [(show (‖b‖ + 1 : ℝ) ≠ 0 by positivity)]
    nlinarith [hτ.1]
  have hτ_a : τ * ‖a‖ < 1 / 2 := by
    have h1 : τ < 1 / (2 * (‖a‖ + 1)) :=
      lt_of_lt_of_le hτ.2 (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h2 := mul_lt_mul_of_pos_right h1 (show 0 < ‖a‖ + 1 by positivity)
    have h3 : 1 / (2 * (‖a‖ + 1)) * (‖a‖ + 1) = 1 / 2 := by
      field_simp [(show (‖a‖ + 1 : ℝ) ≠ 0 by positivity)]
    nlinarith [hτ.1]
  have h1b_ne : (1 : ℂ) - (τ : ℂ) * b ≠ 0 := by
    intro h0
    have h1 : (τ : ℂ) * b = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ.1, norm_one] at hnorm
    linarith
  have h1a_ne : (1 : ℂ) - (τ : ℂ) * a ≠ 0 := by
    intro h0
    have h1 : (τ : ℂ) * a = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ.1, norm_one] at hnorm
    linarith
  have huτ_eq : u - τ • d = u * ((1 : ℂ) - (τ : ℂ) * b) := by
    rw [Complex.real_smul]; dsimp only [b]; field_simp [hu]
  have hvτ_eq : v - τ • d = v * ((1 : ℂ) - (τ : ℂ) * a) := by
    rw [Complex.real_smul]; dsimp only [a]; field_simp [hv]
  have huτ_ne : u - τ • d ≠ 0 := by rw [huτ_eq]; exact mul_ne_zero hu h1b_ne
  have hvτ_ne : v - τ • d ≠ 0 := by rw [hvτ_eq]; exact mul_ne_zero hv h1a_ne
  refine ⟨huτ_ne, hvτ_ne, ?_⟩
  have hq_im_pos : 0 < (q τ).im := by
    dsimp only [q]
    rw [div_im_eq_cross_div_normSq]
    refine div_pos ?_ (Complex.normSq_pos.mpr h1b_ne)
    have hcr : cross ((1 : ℂ) - (τ : ℂ) * b) ((1 : ℂ) - (τ : ℂ) * a) =
        τ * (b.im - a.im) + τ ^ 2 * (a.im * b.re - a.re * b.im) := by
      simp only [cross_eq_re_im]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [hcr, hΔ_eq]
    have hτM : τ * M < Δ / 2 := by
      have h1 : τ < Δ / (2 * M) :=
        lt_of_lt_of_le hτ.2 (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_right _ _)))
      have h2 := mul_lt_mul_of_pos_right h1 hM
      have h3 : Δ / (2 * M) * M = Δ / 2 := by field_simp [hM.ne']
      linarith
    have habs : -(τ ^ 2 * M) ≤ τ ^ 2 * (a.im * b.re - a.re * b.im) := by
      have h1 := neg_abs_le (a.im * b.re - a.re * b.im)
      have h2 : -M ≤ a.im * b.re - a.re * b.im := by dsimp only [M]; linarith
      nlinarith [sq_nonneg τ]
    have hsq : τ ^ 2 * M < τ * (Δ / 2) := by
      have h1 : τ * (τ * M) < τ * (Δ / 2) := mul_lt_mul_of_pos_left hτM hτ.1
      linarith
    nlinarith
  have hq_arg_pos : 0 < (q τ).arg := by
    have hnn : 0 ≤ (q τ).arg := Complex.arg_nonneg_iff.mpr hq_im_pos.le
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have him0 : (q τ).im = 0 := by
      have := Complex.arg_eq_zero_iff.mp h0.symm; exact this.2
    linarith
  have hq_arg_lt : (q τ).arg < 2 * Real.pi - ccwAngle0 u v := by
    refine hball_arg ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
    exact lt_of_lt_of_le hτ.2 (min_le_left _ _)
  have hratio : (v - τ • d) / (u - τ • d) = (v / u) * q τ := by
    rw [hvτ_eq, huτ_eq]; dsimp only [q]; field_simp [hu, hv, h1b_ne]
  have hcoe : ((ccwAngle0 (u - τ • d) (v - τ • d) : ℝ) : Real.Angle) =
      ((ccwAngle0 u v + (q τ).arg : ℝ) : Real.Angle) := by
    rw [ccwAngle0_coe_angle, hratio,
      Complex.arg_mul_coe_angle (div_ne_zero hv hu) (div_ne_zero h1a_ne h1b_ne),
      ← ccwAngle0_coe_angle, Real.Angle.coe_add]
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
  have hm0 : m = 0 := by
    have h1 := ccwAngle0_nonneg (u - τ • d) (v - τ • d)
    have h2 := ccwAngle0_lt_two_pi (u - τ • d) (v - τ • d)
    have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
    have hhi : (m : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
    have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
    have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
    omega
  rw [hm0, Int.cast_zero, mul_zero] at hm
  linarith

/-- If a guard `g = Γ.guards i` of a `(guardAngle, span)`-maximal guarding `Γ` has
`0 < guardAngle g < 2π` and can move slightly along a direction `d` staying inside
`coveringRegion poly g.arc \ g.arc` with positive angle derivative, we reach a contradiction. -/
theorem guardAngle_strict_increase_contradiction {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (i : Fin m) {d : ℂ}
    (hang_pos : 0 < guardAngle (Γ.guards i)) (hang_lt : guardAngle (Γ.guards i) < 2 * Real.pi)
    (hf_ne : (Γ.guards i).firstEndpoint ≠ (Γ.guards i).pos)
    (hl_ne : (Γ.guards i).lastEndpoint ≠ (Γ.guards i).pos)
    (hderiv : 0 < cross ((Γ.guards i).firstEndpoint - (Γ.guards i).pos) d /
        Complex.normSq ((Γ.guards i).firstEndpoint - (Γ.guards i).pos) -
      cross ((Γ.guards i).lastEndpoint - (Γ.guards i).pos) d /
        Complex.normSq ((Γ.guards i).lastEndpoint - (Γ.guards i).pos))
    (hmove : ∃ τ₀ > 0, ∀ τ ∈ Ioo (0 : ℝ) τ₀,
      (Γ.guards i).pos + τ • d ∈ coveringRegion poly (Γ.guards i).arc ∧
        (Γ.guards i).pos + τ • d ∉ (Γ.guards i).arc) :
    False := by
  set g := Γ.guards i
  set u := g.firstEndpoint - g.pos
  set v := g.lastEndpoint - g.pos
  have hu : u ≠ 0 := sub_ne_zero.mpr hf_ne
  have hv : v ≠ 0 := sub_ne_zero.mpr hl_ne
  have hcov_ne0 : g.coveringAngle ≠ 0 := by
    intro h0
    rw [ContiguousGuard.coveringAngle_eq] at h0
    by_cases hex : ∃ x ∈ g.arc, (x - g.pos).re * u.re + (x - g.pos).im * u.im ≤ 0
    · have h2pi := guardAngle_eq_two_pi_of_dot_nonpos hf_ne hl_ne h0 hex
      linarith
    · push Not at hex
      have hz := guardAngle_eq_zero_of_dot_pos hf_ne hl_ne h0 hex
      linarith
  have hga_eq : guardAngle g = ccwAngle0 u v := by
    rw [guardAngle_eq_coveringAngle_of_ne_zero hf_ne hl_ne hcov_ne0,
      ContiguousGuard.coveringAngle_eq]
  have hang_pos' : 0 < ccwAngle0 u v := hga_eq ▸ hang_pos
  obtain ⟨τ₁, hτ₁, hinc⟩ := ccwAngle0_sub_smul_gt hu hv hang_pos' hderiv
  obtain ⟨τ₀, hτ₀, hcov_m⟩ := hmove
  set τ := min τ₀ τ₁ / 2
  have hτ_pos : 0 < τ := half_pos (lt_min hτ₀ hτ₁)
  have hτ_lt0 : τ < τ₀ := lt_of_lt_of_le (half_lt_self (lt_min hτ₀ hτ₁)) (min_le_left _ _)
  have hτ_lt1 : τ < τ₁ := lt_of_lt_of_le (half_lt_self (lt_min hτ₀ hτ₁)) (min_le_right _ _)
  obtain ⟨hmem_cov, hnot_arc⟩ := hcov_m τ ⟨hτ_pos, hτ_lt0⟩
  obtain ⟨huτ_ne, hvτ_ne, hccw_lt⟩ := hinc τ ⟨hτ_pos, hτ_lt1⟩
  let g' : ContiguousGuard poly :=
    { pos := g.pos + τ • d
      startParam := g.startParam
      endParam := g.endParam
      param_le := g.param_le
      span_le := g.span_le
      pos_mem := (mem_coveringRegion_iff.mp hmem_cov).1
      covers := fun t ht => (mem_coveringRegion_iff.mp hmem_cov).2 _ (by
        rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t, ht, rfl⟩) }
  have harc_eq : g'.arc = g.arc := by rw [ContiguousGuard.arc_eq, ContiguousGuard.arc_eq]
  have hfe_eq : g'.firstEndpoint = g.firstEndpoint := by
    rw [ContiguousGuard.firstEndpoint_eq, ContiguousGuard.firstEndpoint_eq]
  have hle_eq : g'.lastEndpoint = g.lastEndpoint := by
    rw [ContiguousGuard.lastEndpoint_eq, ContiguousGuard.lastEndpoint_eq]
  have hf'_ne : g'.firstEndpoint ≠ g'.pos := by
    intro h; apply huτ_ne
    have h1 : g.firstEndpoint - (g.pos + τ • d) = 0 := by
      rw [← hfe_eq]; exact sub_eq_zero.mpr h
    have hsub : u - τ • d = g.firstEndpoint - (g.pos + τ • d) := by dsimp only [u]; abel
    rwa [hsub]
  have hl'_ne : g'.lastEndpoint ≠ g'.pos := by
    intro h; apply hvτ_ne
    have h1 : g.lastEndpoint - (g.pos + τ • d) = 0 := by
      rw [← hle_eq]; exact sub_eq_zero.mpr h
    have hsub : v - τ • d = g.lastEndpoint - (g.pos + τ • d) := by dsimp only [v]; abel
    rwa [hsub]
  have hcov'_eq : g'.coveringAngle = ccwAngle0 (u - τ • d) (v - τ • d) := by
    rw [ContiguousGuard.coveringAngle_eq, hfe_eq, hle_eq]
    have h1 : g.firstEndpoint - (g.pos + τ • d) = u - τ • d := by dsimp only [u]; abel
    have h2 : g.lastEndpoint - (g.pos + τ • d) = v - τ • d := by dsimp only [v]; abel
    exact congrArg₂ ccwAngle0 h1 h2
  have hcov'_ne0 : g'.coveringAngle ≠ 0 := by
    rw [hcov'_eq]; linarith [ccwAngle0_nonneg u v]
  have hga'_eq : guardAngle g' = ccwAngle0 (u - τ • d) (v - τ • d) := by
    rw [guardAngle_eq_coveringAngle_of_ne_zero hf'_ne hl'_ne hcov'_ne0, hcov'_eq]
  have hle := (hmax.le_of_arc_subset i g' (by rw [harc_eq])).1
  linarith

/-! ### Endpoint reflex-side bounds and collinear-line predicate -/

/-- A point `p` lies on a polygon edge or extension in `allExtensions poly` parallel to `d`. -/
@[expose] def OnEdgeOrExtLine {n : ℕ} (poly : Polygon ℂ n) (p d : ℂ) : Prop :=
  (∃ i : Fin n, p ∈ poly.edgeSet ℝ i ∧ cross d (poly (nextVertex i) - poly i) = 0) ∨
  (∃ s ∈ allExtensions poly, p ∈ s ∧ ∀ z ∈ s, cross d (z - p) = 0)

/-- Two transverse `OnEdgeOrExtLine` witnesses through `p` force `p ∈ candidateSetQ poly`. -/
theorem mem_candidateSetQ_of_transverse_lines {n : ℕ} {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {p d₁ d₂ : ℂ}
    (h₁ : OnEdgeOrExtLine poly p d₁) (h₂ : OnEdgeOrExtLine poly p d₂)
    (hnc : cross d₁ d₂ ≠ 0) :
    p ∈ candidateSetQ poly := by
  have hcol_neq : ∀ {a b : ℂ}, a ≠ 0 → b ≠ 0 → cross d₁ a = 0 → cross d₂ b = 0 → cross a b ≠ 0 := by
    intro a b ha hb h1 h2 hab
    have hd1 : d₁ ≠ 0 := fun h => hnc (by rw [h, cross_zero_left])
    have hd2 : d₂ ≠ 0 := fun h => hnc (by rw [h, cross_zero_right])
    have hscale : ∀ {x y : ℂ}, x ≠ 0 → cross x y = 0 → ∃ c : ℝ, y = c • x := by
      intro x y hx h0
      by_cases hre : x.re ≠ 0
      · refine ⟨y.re / x.re, Complex.ext ?_ ?_⟩
        · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hre).symm
        · simp only [Complex.smul_im,
          smul_eq_mul]; simp only [cross_eq_re_im] at h0; field_simp [hre]; linarith
      · push Not at hre
        have him : x.im ≠ 0 := fun him => hx (Complex.ext hre him)
        refine ⟨y.im / x.im, Complex.ext ?_ ?_⟩
        · simp only [Complex.smul_re, smul_eq_mul, hre, mul_zero]
          simp only [cross_eq_re_im] at h0; rw [hre, zero_mul, zero_sub, neg_eq_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left him
        · simp only [Complex.smul_im, smul_eq_mul]; exact (div_mul_cancel₀ _ him).symm
    obtain ⟨c₁, hc₁⟩ := hscale hd1 h1
    obtain ⟨c₂, hc₂⟩ := hscale hd2 h2
    have hc1_ne : c₁ ≠ 0 := fun h => ha (by rw [hc₁, h, zero_smul])
    have hc2_ne : c₂ ≠ 0 := fun h => hb (by rw [hc₂, h, zero_smul])
    rw [hc₁, hc₂, cross_smul_left, cross_smul_right] at hab
    exact hnc ((mul_eq_zero.mp ((mul_eq_zero.mp hab).resolve_left hc1_ne)).resolve_left hc2_ne)
  rcases h₁ with ⟨i, hpi, hdi⟩ | ⟨s₁, hs₁, hps₁, hl₁⟩ <;>
  rcases h₂ with ⟨j, hpj, hdj⟩ | ⟨s₂, hs₂, hps₂, hl₂⟩
  · have hij : i ≠ j := by
      intro rfl
      have hne := sub_ne_zero.mpr (hs.hasNondegenerateEdges i).symm
      exact hcol_neq hne hne hdi hdj (cross_self _)
    rcases hs.eq_vertex_of_mem_edgeSet hij hpi hpj with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact mem_candidateSetQ_iff.mpr (Or.inl ⟨j, rfl⟩)
    · exact mem_candidateSetQ_iff.mpr (Or.inl ⟨i, rfl⟩)
  · have hdi_ne : poly (nextVertex i) - poly i ≠ 0 :=
      sub_ne_zero.mpr (hs.hasNondegenerateEdges i).symm
    have hnc' : cross d₂ (poly (nextVertex i) - poly i) ≠ 0 := by
      have h1 := hcol_neq hdi_ne (fun h => hnc (by rw [h, cross_zero_right])) hdi (cross_self d₂)
      rwa [cross_antisymm, neg_ne_zero] at h1
    exact mem_candidateSetQ_of_extension_and_edge hs₂ i hps₂ hpi hnc' hl₂
  · have hdj_ne : poly (nextVertex j) - poly j ≠ 0 :=
      sub_ne_zero.mpr (hs.hasNondegenerateEdges j).symm
    have hnc' : cross d₁ (poly (nextVertex j) - poly j) ≠ 0 :=
      hcol_neq (fun h => hnc (by rw [h, cross_zero_left])) hdj_ne (cross_self d₁) hdj
    exact mem_candidateSetQ_of_extension_and_edge hs₁ j hps₁ hpj hnc' hl₁
  · exact mem_candidateSetQ_of_two_extensions hs₁ hs₂ hps₁ hps₂ hnc hl₁ hl₂

private theorem onEdgeOrExtLine_of_collinear_edge_endpoint {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {p : ℂ} (hp_nv : ∀ i : Fin n, p ≠ poly i)
    (e : Fin n) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hsees : Sees poly p (poly.edgePath ℝ e s₀))
    (hcr : cross (poly.edgePath ℝ e s₀ - p) (poly (nextVertex e) - poly e) = 0) :
    OnEdgeOrExtLine poly p (poly.edgePath ℝ e s₀ - p) := by
  set x := poly.edgePath ℝ e s₀
  set ue := poly (nextVertex e) - poly e
  have hue_ne : ue ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  have hedge_eq : ∀ s : ℝ, poly.edgePath ℝ e s = poly e + s • ue := fun s => by
    have := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s
    change poly.edgePath ℝ e s = _ at this; rw [this]; dsimp only [ue]; module
  have hcr_ue' : cross ue (p - x) = 0 := by
    have : p - x = -(x - p) := by abel
    rw [this, cross_neg_right, cross_antisymm ue (x - p), hcr, neg_zero, neg_zero]
  have hcol : ∃ lam : ℝ, p - x = lam • ue := by
    by_cases hre : ue.re ≠ 0
    · refine ⟨(p - x).re / ue.re, Complex.ext ?_ ?_⟩
      · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hre).symm
      · simp only [Complex.smul_im,
        smul_eq_mul]; simp only [cross_eq_re_im] at hcr_ue'; field_simp [hre]; linarith
    · push Not at hre
      have him : ue.im ≠ 0 := fun him => hue_ne (Complex.ext hre him)
      refine ⟨(p - x).im / ue.im, Complex.ext ?_ ?_⟩
      · simp only [Complex.smul_re, smul_eq_mul, hre, mul_zero]
        simp only [cross_eq_re_im] at hcr_ue'; rw [hre, zero_mul, zero_sub, neg_eq_zero] at hcr_ue'
        exact (mul_eq_zero.mp hcr_ue').resolve_left him
      · simp only [Complex.smul_im, smul_eq_mul]; exact (div_mul_cancel₀ _ him).symm
  obtain ⟨lam, hlam⟩ := hcol
  have hp_eq : p = poly e + (s₀ + lam) • ue := by
    have : p = x + lam • ue := by rw [← hlam]; abel
    rw [this, show x = poly e + s₀ • ue from hedge_eq s₀]; module
  by_cases hp_in : s₀ + lam ∈ Icc (0 : ℝ) 1
  · left
    refine ⟨e, ?_, hcr⟩
    rw [Polygon.edgeSet_eq_image_edgePath]
    exact ⟨s₀ + lam, hp_in, (hedge_eq (s₀ + lam)).trans hp_eq.symm⟩
  · have hsub_edge : ∀ s ∈ Icc (0 : ℝ) 1,
        segment ℝ x (poly.edgePath ℝ e s) ⊆ polyRegion poly := fun s hsI => by
      have hsubE : segment ℝ (poly e) (poly (nextVertex e)) ⊆ polyRegion poly := by
        refine Subset.trans ?_ (edgeSet_subset_polyRegion poly e)
        rintro z ⟨a, b, ha, hb, hab, rfl⟩
        rw [Polygon.edgeSet_eq_image_edgePath]
        refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) b
        change poly.edgePath ℝ e b = _ at hl; rw [hl, show a = 1 - b by linarith]
      have hpt : ∀ u ∈ Icc (0 : ℝ) 1,
          poly.edgePath ℝ e u ∈ segment ℝ (poly e) (poly (nextVertex e)) := fun u hu => by
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) u
        change poly.edgePath ℝ e u = _ at hl
        rw [hl]; exact ⟨1 - u, u, sub_nonneg.mpr hu.2, hu.1, by ring, rfl⟩
      exact ((convex_segment (poly e) (poly (nextVertex e))).segment_subset
        (hpt s₀ hs₀) (hpt s hsI)).trans hsubE
    have hwrap : ∀ (v : Fin n) (dir : Bool), Sees poly p (poly v) →
        cross (x - p) (p - poly v) = 0 →
        (∃ s : ℝ, 0 < s ∧ (if dir then poly (nextVertex v) else poly (prevVertex v)) - poly v =
          s • (p - poly v)) →
        OnEdgeOrExtLine poly p (x - p) := by
      intro v dir hsees_v hcol_pv hpos_dir
      have hpv_ne : p - poly v ≠ 0 := sub_ne_zero.mpr (hp_nv v)
      have hpar : ∀ w : ℂ, cross (p - poly v) w = 0 → cross (x - p) w = 0 := fun w hw => by
        by_cases hre : (p - poly v).re ≠ 0
        · apply mul_left_cancel₀ hre; simp only [cross_eq_re_im] at hw hcol_pv ⊢; rw [mul_zero]
          linear_combination (x - p).re * hw + w.re * hcol_pv
        · push Not at hre
          have him : (p - poly v).im ≠ 0 := fun him => hpv_ne (Complex.ext hre him)
          apply mul_left_cancel₀ him; simp only [cross_eq_re_im] at hw hcol_pv ⊢; rw [mul_zero]
          linear_combination (x - p).im * hw + w.im * hcol_pv
      rcases collinear_chain_to_edge_or_extension hs hccw hp_nv v dir hsees_v hpos_dir with
        ⟨i, hpi, hcri⟩ | ⟨r', dir', href', hpr', hcr'⟩
      · exact Or.inl ⟨i, hpi, hpar _ hcri⟩
      · right
        refine ⟨edgeExtensionSeg poly r' dir',
          mem_allExtensions_iff.mpr (Or.inl ⟨r', dir', href', rfl⟩), hpr', fun z hz => ?_⟩
        rw [edgeExtensionSeg_eq, rayExtensionSeg_eq, segment_eq_image'] at hpr' hz
        obtain ⟨tp, _, htp⟩ := hpr'; obtain ⟨tz, _, htz⟩ := hz; dsimp only at htp htz
        set d' := poly r' - if dir' then poly (prevVertex r') else poly (nextVertex r')
        have hzp : z - p = ((tz - tp) * rayExtent poly (poly r') d') • d' := by
          rw [← htz, ← htp]; module
        rw [hzp, cross_smul_right, hpar _ hcr', mul_zero]
    rcases (show s₀ + lam < 0 ∨ 1 < s₀ + lam by
      by_contra hnot; push Not at hnot; exact hp_in ⟨hnot.1, hnot.2⟩) with hlt0 | hgt1
    · have hlam_neg : lam < 0 := by linarith [hs₀.1]
      have hsees_next : Sees poly p (poly (nextVertex e)) := by
        refine sees_iff.mpr fun z hz => ?_
        rw [segment_eq_image'] at hz; obtain ⟨t, ht, rfl⟩ := hz; dsimp only
        have hz_eq : p + t • (poly (nextVertex e) - p) =
            poly e + ((1 - t) * (s₀ + lam) + t * 1) • ue := by
          rw [hp_eq]; dsimp only [ue]; module
        rw [hz_eq]
        set μ := (1 - t) * (s₀ + lam) + t * 1
        rcases le_or_gt μ s₀ with hle | hgt
        · refine hsees.segment_subset ?_
          rw [segment_eq_image']
          refine ⟨(μ - (s₀ + lam)) / (-lam), ⟨div_nonneg (by nlinarith [ht.1, ht.2]) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
          dsimp only [x]; rw [hp_eq, hedge_eq]
          have hcalc : poly e + (s₀ + lam) • ue +
              ((μ - (s₀ + lam)) / -lam) • (poly e + s₀ • ue - (poly e + (s₀ + lam) • ue)) =
              poly e + (s₀ + lam + (μ - (s₀ + lam)) / -lam * (-lam)) • ue := by module
          rw [hcalc, div_mul_cancel₀ _ (by linarith : -lam ≠ 0)]; congr 1; congr 1; ring
        · have hs₀_lt1 : s₀ < 1 := by
            by_contra hge; push Not at hge
            have hs1 : s₀ = 1 := le_antisymm hs₀.2 hge
            nlinarith [ht.2, hlt0]
          refine hsub_edge 1 ⟨zero_le_one, le_rfl⟩ ?_
          dsimp only [x]; rw [hedge_eq, hedge_eq, segment_eq_image']
          refine ⟨(μ - s₀) / (1 - s₀), ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by nlinarith [ht.1, ht.2])⟩, ?_⟩
          dsimp only
          have hcalc : poly e + s₀ • ue +
              ((μ - s₀) / (1 - s₀)) • (poly e + (1 : ℝ) • ue - (poly e + s₀ • ue)) =
              poly e + (s₀ + (μ - s₀) / (1 - s₀) * (1 - s₀)) • ue := by module
          rw [hcalc, div_mul_cancel₀ _ (by linarith : 1 - s₀ ≠ 0)]; congr 1; congr 1; ring
      have hcol_pv : cross (x - p) (p - poly (nextVertex e)) = 0 := by
        have : p - poly (nextVertex e) = (s₀ + lam - 1) • ue := by
          rw [hp_eq]; dsimp only [ue]; module
        rw [this, cross_smul_right, hcr, mul_zero]
      refine hwrap (nextVertex e) false hsees_next hcol_pv
        ⟨1 / (1 - (s₀ + lam)), div_pos one_pos (by linarith), ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, prevVertex_nextVertex]
      have h1 : p - poly (nextVertex e) = (-(1 - (s₀ + lam))) • ue := by
        rw [hp_eq]; dsimp only [ue]; module
      have h2 : poly e - poly (nextVertex e) = -ue := by dsimp only [ue]; abel
      rw [h1, h2, smul_smul]
      have hdiv : 1 / (1 - (s₀ + lam)) * -(1 - (s₀ + lam)) = -1 := by
        field_simp [(by linarith : 1 - (s₀ + lam) ≠ 0)]
      rw [hdiv, neg_one_smul]
    · have hlam_pos : 0 < lam := by linarith [hs₀.2]
      have hsees_e : Sees poly p (poly e) := by
        refine sees_iff.mpr fun z hz => ?_
        rw [segment_eq_image'] at hz; obtain ⟨t, ht, rfl⟩ := hz; dsimp only
        have hz_eq : p + t • (poly e - p) = poly e + ((1 - t) * (s₀ + lam)) • ue := by
          rw [hp_eq]; module
        rw [hz_eq]
        set μ := (1 - t) * (s₀ + lam)
        rcases le_or_gt s₀ μ with hge | hlt
        · refine hsees.segment_subset ?_
          rw [segment_eq_image']
          refine ⟨(s₀ + lam - μ) / lam, ⟨div_nonneg (by nlinarith [ht.1, ht.2]) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
          dsimp only [x]; rw [hp_eq, hedge_eq]
          have hcalc : poly e + (s₀ + lam) • ue +
              ((s₀ + lam - μ) / lam) • (poly e + s₀ • ue - (poly e + (s₀ + lam) • ue)) =
              poly e + (s₀ + lam - (s₀ + lam - μ) / lam * lam) • ue := by module
          rw [hcalc, div_mul_cancel₀ _ (by linarith : lam ≠ 0)]; congr 1; congr 1; ring
        · have hs₀_pos : 0 < s₀ := by
            by_contra hle; push Not at hle
            have hs0 : s₀ = 0 := le_antisymm hle hs₀.1
            nlinarith [ht.1, ht.2, hgt1]
          refine hsub_edge 0 ⟨le_rfl, zero_le_one⟩ ?_
          dsimp only [x]; rw [hedge_eq, hedge_eq, segment_eq_image']
          refine ⟨(s₀ - μ) / s₀, ⟨div_nonneg (by linarith) hs₀_pos.le,
            (div_le_one hs₀_pos).mpr (by nlinarith [ht.1, ht.2])⟩, ?_⟩
          dsimp only
          have hcalc : poly e + s₀ • ue +
              ((s₀ - μ) / s₀) • (poly e + (0 : ℝ) • ue - (poly e + s₀ • ue)) =
              poly e + (s₀ - (s₀ - μ) / s₀ * s₀) • ue := by module
          rw [hcalc, div_mul_cancel₀ _ hs₀_pos.ne']; congr 1; congr 1; ring
      have hcol_pv : cross (x - p) (p - poly e) = 0 := by
        have : p - poly e = (s₀ + lam) • ue := by rw [hp_eq]; abel
        rw [this, cross_smul_right, hcr, mul_zero]
      refine hwrap e true hsees_e hcol_pv ⟨1 / (s₀ + lam), div_pos one_pos (by linarith), ?_⟩
      simp only [↓reduceIte]
      have h1 : p - poly e = (s₀ + lam) • ue := by rw [hp_eq]; abel
      rw [h1, smul_smul, one_div_mul_cancel (by linarith : s₀ + lam ≠ 0), one_smul]

/-- **First-endpoint reflex side bound**: if `p` covers `[a, b]` (`a < b`) and a reflex vertex `r`
lies on `openSegment ℝ p (poly.boundaryParam a)`, then either `p` lies on a polygon edge or
extension parallel to `poly.boundaryParam a - p`, or both edges incident to `r` lie in the CW
closed halfplane `cross (poly.boundaryParam a - p) _ ≤ 0`. -/
theorem endpoint_reflex_side_first {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {p : ℂ} (hp_nv : ∀ i : Fin n, p ≠ poly i)
    {a b : ℝ} (hab : a < b)
    (hcov : ∀ t ∈ Icc a b, Sees poly p (poly.boundaryParam t))
    (hpx : p ≠ poly.boundaryParam a)
    {r : Fin n} (href : IsReflexVertex poly r)
    (hr : poly r ∈ openSegment ℝ p (poly.boundaryParam a)) :
    OnEdgeOrExtLine poly p (poly.boundaryParam a - p) ∨
      (cross (poly.boundaryParam a - p) (poly (prevVertex r) - poly r) ≤ 0 ∧
       cross (poly.boundaryParam a - p) (poly (nextVertex r) - poly r) ≤ 0) := by
  set x := poly.boundaryParam a
  set k : ℤ := ⌊a⌋
  set e : Fin n := (ZMod.finEquiv n).symm k
  set s₀ : ℝ := a - (k : ℝ)
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le a), by linarith [Int.lt_floor_add_one a]⟩
  have hs₀_lt1 : s₀ < 1 := by dsimp only [s₀]; linarith [Int.lt_floor_add_one a]
  have hx_edge : x = poly.edgePath ℝ e s₀ :=
    poly.boundaryParam_eq_edgePath k ⟨Int.floor_le a, (Int.lt_floor_add_one a).le⟩
  set ue := poly (nextVertex e) - poly e
  have hedge_eq : ∀ s : ℝ, poly.edgePath ℝ e s = poly e + s • ue := fun s => by
    have := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s
    change poly.edgePath ℝ e s = _ at this; rw [this]; dsimp only [ue]; module
  set η₀ := min (b - a) (1 - s₀)
  have hη₀ : 0 < η₀ := lt_min (by linarith) (by linarith)
  have hsee_ue : ∀ η ∈ Ioo (0 : ℝ) η₀, Sees poly p (x + η • ue) := fun η hη => by
    have hη_b : a + η ≤ b := by linarith [hη.2, min_le_left (b - a) (1 - s₀)]
    have hη_k : a + η ≤ (k : ℝ) + 1 := by
      have hle : η < 1 - s₀ := lt_of_lt_of_le hη.2 (min_le_right (b - a) (1 - s₀))
      dsimp only [s₀] at hle; linarith
    have hbp : poly.boundaryParam (a + η) = x + η • ue := by
      rw [poly.boundaryParam_eq_edgePath k ⟨le_trans (Int.floor_le a) (by linarith [hη.1]), hη_k⟩,
        hedge_eq, hx_edge, hedge_eq]
      have : a + η - (k : ℝ) = s₀ + η := by dsimp only [s₀]; ring
      rw [this]; module
    exact hbp ▸ hcov (a + η) ⟨by linarith [hη.1], hη_b⟩
  have hcr_nn : 0 ≤ cross (x - p) ue := by
    set η := η₀ / 2
    have hη_pos : 0 < η := half_pos hη₀
    have hη_lt : η < η₀ := half_lt_self hη₀
    have hη_k : a + η ≤ (k : ℝ) + 1 := by
      have hle : η < 1 - s₀ := lt_of_lt_of_le hη_lt (min_le_right (b - a) (1 - s₀))
      dsimp only [s₀] at hle; linarith
    have hcr := cross_nonneg_of_sees_same_edge hs hccw (Int.floor_le a) (by linarith : a ≤ a + η)
      hη_k (fun t ht => hcov t ⟨ht.1, le_trans ht.2 (by linarith [min_le_left (b - a) (1 - s₀)])⟩)
    have hbp : poly.boundaryParam (a + η) = x + η • ue := by
      rw [poly.boundaryParam_eq_edgePath k ⟨le_trans (Int.floor_le a) (by linarith), hη_k⟩,
        hedge_eq, hx_edge, hedge_eq]
      have : a + η - (k : ℝ) = s₀ + η := by dsimp only [s₀]; ring
      rw [this]; module
    rw [hbp] at hcr
    have hsub : x + η • ue - p = (x - p) + η • ue := by abel
    rw [hsub, cross_add_right, cross_self, zero_add, cross_smul_right] at hcr
    exact nonneg_of_mul_nonneg_right hcr hη_pos
  rcases eq_or_lt_of_le hcr_nn with h0 | hpos
  · left
    have hres := onEdgeOrExtLine_of_collinear_edge_endpoint hs hccw hp_nv e hs₀
      (hx_edge ▸ hcov a ⟨le_rfl, hab.le⟩) (hx_edge ▸ h0.symm)
    exact hx_edge.symm ▸ hres
  · right
    rcases reflex_openSegment_blocks_ext_side hs hccw (hcov a ⟨le_rfl, hab.le⟩) hpx href hr with
      ⟨_, _, hblk⟩ | ⟨h1, h2, _⟩
    · exact absurd ⟨η₀, hη₀, hsee_ue⟩ (hblk ue hpos)
    · exact ⟨h1, h2⟩

/-- **Last-endpoint reflex side bound**: symmetric counterpart of `endpoint_reflex_side_first` at
`poly.boundaryParam b`, forcing both edges incident to `r` into the CCW closed halfplane
`0 ≤ cross (poly.boundaryParam b - p) _`. -/
theorem endpoint_reflex_side_last {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {p : ℂ} (hp_nv : ∀ i : Fin n, p ≠ poly i)
    {a b : ℝ} (hab : a < b)
    (hcov : ∀ t ∈ Icc a b, Sees poly p (poly.boundaryParam t))
    (hpx : p ≠ poly.boundaryParam b)
    {r : Fin n} (href : IsReflexVertex poly r)
    (hr : poly r ∈ openSegment ℝ p (poly.boundaryParam b)) :
    OnEdgeOrExtLine poly p (poly.boundaryParam b - p) ∨
      (0 ≤ cross (poly.boundaryParam b - p) (poly (prevVertex r) - poly r) ∧
       0 ≤ cross (poly.boundaryParam b - p) (poly (nextVertex r) - poly r)) := by
  set x := poly.boundaryParam b
  set k : ℤ := ⌈b⌉ - 1
  set e : Fin n := (ZMod.finEquiv n).symm k
  set s₀ : ℝ := b - (k : ℝ)
  have hk_lt : (k : ℝ) < b := by
    dsimp only [k]; push_cast; linarith [Int.ceil_lt_add_one b]
  have hb_le : b ≤ (k : ℝ) + 1 := by
    dsimp only [k]; push_cast; linarith [Int.le_ceil b]
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hs₀_pos : 0 < s₀ := by linarith
  have hx_edge : x = poly.edgePath ℝ e s₀ :=
    poly.boundaryParam_eq_edgePath k ⟨hk_lt.le, hb_le⟩
  set ue := poly (nextVertex e) - poly e
  have hedge_eq : ∀ s : ℝ, poly.edgePath ℝ e s = poly e + s • ue := fun s => by
    have := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s
    change poly.edgePath ℝ e s = _ at this; rw [this]; dsimp only [ue]; module
  set η₀ := min (b - a) s₀
  have hη₀ : 0 < η₀ := lt_min (by linarith) hs₀_pos
  have hsee_neg_ue : ∀ η ∈ Ioo (0 : ℝ) η₀, Sees poly p (x + η • (-ue)) := fun η hη => by
    have ha_le : a ≤ b - η := by linarith [hη.2, min_le_left (b - a) s₀]
    have hk_le : (k : ℝ) ≤ b - η := by
      have hle : η < s₀ := lt_of_lt_of_le hη.2 (min_le_right (b - a) s₀)
      dsimp only [s₀] at hle; linarith
    have hbp : poly.boundaryParam (b - η) = x + η • (-ue) := by
      rw [poly.boundaryParam_eq_edgePath k ⟨hk_le, by linarith [hη.1]⟩,
        hedge_eq, hx_edge, hedge_eq]
      have : b - η - (k : ℝ) = s₀ - η := by dsimp only [s₀]; ring
      rw [this]; module
    exact hbp ▸ hcov (b - η) ⟨ha_le, by linarith [hη.1]⟩
  have hcr_nn : 0 ≤ cross (x - p) ue := by
    set η := η₀ / 2
    have hη_pos : 0 < η := half_pos hη₀
    have hη_lt : η < η₀ := half_lt_self hη₀
    have hk_le : (k : ℝ) ≤ b - η := by
      have hle : η < s₀ := lt_of_lt_of_le hη_lt (min_le_right (b - a) s₀)
      dsimp only [s₀] at hle; linarith
    have hcr := cross_nonneg_of_sees_same_edge hs hccw hk_le (by linarith : b - η ≤ b) hb_le
      (fun t ht => hcov t ⟨le_trans (by linarith [min_le_left (b - a) s₀]) ht.1, ht.2⟩)
    have hbp : poly.boundaryParam (b - η) = x - η • ue := by
      rw [poly.boundaryParam_eq_edgePath k ⟨hk_le, by linarith⟩, hedge_eq, hx_edge, hedge_eq]
      have : b - η - (k : ℝ) = s₀ - η := by dsimp only [s₀]; ring
      rw [this]; module
    rw [hbp] at hcr
    have hsub : x - η • ue - p = (x - p) - η • ue := by abel
    rw [hsub, cross_sub_left, cross_self, zero_sub, cross_smul_left, cross_antisymm ue (x -
      p)] at hcr
    have : 0 ≤ η * cross (x - p) ue := by linarith
    exact nonneg_of_mul_nonneg_right this hη_pos
  rcases eq_or_lt_of_le hcr_nn with h0 | hpos
  · left
    have hres := onEdgeOrExtLine_of_collinear_edge_endpoint hs hccw hp_nv e hs₀
      (hx_edge ▸ hcov b ⟨hab.le, le_rfl⟩) (hx_edge ▸ h0.symm)
    exact hx_edge.symm ▸ hres
  · right
    rcases reflex_openSegment_blocks_ext_side hs hccw (hcov b ⟨hab.le, le_rfl⟩) hpx href hr with
      ⟨h1, h2, _⟩ | ⟨_, _, hblk⟩
    · exact ⟨h1, h2⟩
    · exact absurd ⟨η₀, hη₀, hsee_neg_ue⟩ (hblk (-ue) (by rw [cross_neg_right]; linarith))

/-! ### Sliding along an edge or extension line -/

/-- Sliding `p₀` along `[p₀, p₀ + t • d]` inside `polyRegion poly \ candidateSetQ poly`
keeps the point on the same edge or extension supporting `OnEdgeOrExtLine poly p₀ d`. -/
theorem onEdgeOrExtLine_of_slide {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {p₀ d : ℂ} (_hd : d ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (hline : OnEdgeOrExtLine poly p₀ d)
    (hreg : ∀ s ∈ Icc (0 : ℝ) t, p₀ + s • d ∈ polyRegion poly)
    (hnotQ : ∀ s ∈ Icc (0 : ℝ) t, p₀ + s • d ∉ candidateSetQ poly) :
    OnEdgeOrExtLine poly (p₀ + t • d) d := by
  have hscale : ∀ {a b : ℂ}, a ≠ 0 → cross a b = 0 → ∃ c : ℝ, b = c • a := by
    intro a b ha h0
    by_cases hre : a.re ≠ 0
    · refine ⟨b.re / a.re, Complex.ext ?_ ?_⟩
      · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hre).symm
      · simp only [Complex.smul_im,
        smul_eq_mul]; simp only [cross_eq_re_im] at h0; field_simp [hre]; linarith
    · push Not at hre
      have him : a.im ≠ 0 := fun him => ha (Complex.ext hre him)
      refine ⟨b.im / a.im, Complex.ext ?_ ?_⟩
      · simp only [Complex.smul_re, smul_eq_mul, hre, mul_zero]
        simp only [cross_eq_re_im] at h0; rw [hre, zero_mul, zero_sub, neg_eq_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left him
      · simp only [Complex.smul_im, smul_eq_mul]; exact (div_mul_cancel₀ _ him).symm
  rcases hline with ⟨i, hp₀i, hdi⟩ | ⟨s, hs_ext, hp₀s, hls⟩
  · -- Sliding along polygon edge `i`.
    left
    set u := poly (nextVertex i) - poly i
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges i).symm
    obtain ⟨c, hc⟩ := hscale hu_ne (by rw [cross_antisymm, hdi, neg_zero])
    rw [Polygon.edgeSet_eq_image_edgePath] at hp₀i
    obtain ⟨u₀, hu₀I, hu₀⟩ := hp₀i
    have hedge : ∀ r : ℝ, poly.edgePath ℝ i r = poly i + r • u := fun r => by
      have := AffineMap.lineMap_apply_module (poly i) (poly (nextVertex i)) r
      change poly.edgePath ℝ i r = _ at this; rw [this]; dsimp only [u]; module
    have hp₀_eq : p₀ = poly i + u₀ • u := (hedge u₀).symm.trans hu₀ |>.symm
    have hpt : ∀ r : ℝ, p₀ + r • d = poly i + (u₀ + r * c) • u := fun r => by
      rw [hp₀_eq, hc]; module
    have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀I.1 fun h0 =>
      hnotQ 0 ⟨le_rfl, ht⟩ (by
        rw [zero_smul, add_zero, hp₀_eq, ← h0, zero_smul, add_zero]
        exact mem_candidateSetQ_iff.mpr (Or.inl ⟨i, rfl⟩))
    have hu₀_lt1 : u₀ < 1 := lt_of_le_of_ne hu₀I.2 fun h1 =>
      hnotQ 0 ⟨le_rfl, ht⟩ (by
        rw [zero_smul, add_zero, hp₀_eq, h1, one_smul]
        have : poly i + u = poly (nextVertex i) := by dsimp only [u]; abel
        rw [this]; exact mem_candidateSetQ_iff.mpr (Or.inl ⟨nextVertex i, rfl⟩))
    have hut_Icc : u₀ + t * c ∈ Icc (0 : ℝ) 1 := by
      constructor <;> by_contra hbad <;> push Not at hbad
      · have hc_neg : c < 0 := by nlinarith
        set s₀ := -u₀ / c
        have hs₀_in : s₀ ∈ Icc (0 : ℝ) t :=
          ⟨div_nonneg_of_nonpos (by linarith) hc_neg.le,
           (div_le_iff_of_neg hc_neg).mpr (by linarith)⟩
        have hhit : p₀ + s₀ • d = poly i := by
          rw [hpt s₀]; dsimp only [s₀]
          rw [div_mul_cancel₀ _ hc_neg.ne, add_neg_cancel, zero_smul, add_zero]
        exact hnotQ s₀ hs₀_in (hhit ▸ mem_candidateSetQ_iff.mpr (Or.inl ⟨i, rfl⟩))
      · have hc_pos : 0 < c := by nlinarith
        set s₀ := (1 - u₀) / c
        have hs₀_in : s₀ ∈ Icc (0 : ℝ) t :=
          ⟨div_nonneg (by linarith) hc_pos.le, (div_le_iff₀ hc_pos).mpr (by linarith)⟩
        have hhit : p₀ + s₀ • d = poly (nextVertex i) := by
          rw [hpt s₀]; dsimp only [s₀]
          rw [div_mul_cancel₀ _ hc_pos.ne', add_sub_cancel, one_smul]; dsimp only [u]; abel
        exact hnotQ s₀ hs₀_in (hhit ▸ mem_candidateSetQ_iff.mpr (Or.inl ⟨nextVertex i, rfl⟩))
    refine ⟨i, ?_, hdi⟩
    rw [Polygon.edgeSet_eq_image_edgePath]
    exact ⟨u₀ + t * c, hut_Icc, (hedge _).trans (hpt t).symm⟩
  · -- Sliding along an extension `s ∈ allExtensions poly`.
    right
    have hline_shift : ∀ z ∈ s, cross d (z - (p₀ + t • d)) = 0 := fun z hz => by
      have : z - (p₀ + t • d) = (z - p₀) - t • d := by abel
      rw [this, cross_sub_right, hls z hz, cross_smul_right, cross_self, mul_zero, sub_zero]
    rw [mem_allExtensions_iff] at hs_ext
    rcases hs_ext with ⟨r, dir, href, rfl⟩ | ⟨r₁, r₂, hne, hr₁, hr₂, hvis, rfl⟩
    · set u := if dir then poly (prevVertex r) else poly (nextVertex r)
      set dr := poly r - u
      have hdr_ne : dr ≠ 0 := by
        cases dir with
        | true =>
          dsimp only [dr, u]; simp only [↓reduceIte]
          have hnd := hs.hasNondegenerateEdges (prevVertex r)
          change poly (prevVertex r) ≠ poly (nextVertex (prevVertex r)) at hnd
          rw [nextVertex_prevVertex] at hnd; exact sub_ne_zero.mpr hnd.symm
        | false =>
          dsimp only [dr, u]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact sub_ne_zero.mpr (hs.hasNondegenerateEdges r)
      set R := rayExtent poly (poly r) dr
      have hpr_mem : poly r ∈ edgeExtensionSeg poly r dir := by
        rw [edgeExtensionSeg_eq, rayExtensionSeg_eq]; exact left_mem_segment ℝ _ _
      have hcr_r : cross d (poly r - p₀) = 0 := hls (poly r) hpr_mem
      rw [edgeExtensionSeg_eq, rayExtensionSeg_eq, segment_eq_image'] at hp₀s
      obtain ⟨lam0, hlam0I, hlam0⟩ := hp₀s; dsimp only at hlam0
      have hp₀_eq : p₀ = poly r + (lam0 * R) • dr := by
        rw [← hlam0]; module
      have hR_pos : 0 < lam0 * R := by
        have hRnn := (sees_rayExtent hs (vertex_mem_polyRegion poly r) hdr_ne).1
        refine lt_of_le_of_ne (mul_nonneg hlam0I.1 hRnn) fun h0 => ?_
        exact hnotQ 0 ⟨le_rfl, ht⟩ (by
          rw [zero_smul, add_zero, hp₀_eq, ← h0, zero_smul, add_zero]
          exact mem_candidateSetQ_iff.mpr (Or.inl ⟨r, rfl⟩))
      have hcr_dr : cross dr d = 0 := by
        have : poly r - p₀ = (-(lam0 * R)) • dr := by rw [hp₀_eq]; module
        rw [this, cross_smul_right] at hcr_r
        have h0 := (mul_eq_zero.mp hcr_r).resolve_left (by linarith)
        rw [cross_antisymm, h0, neg_zero]
      obtain ⟨c, hc⟩ := hscale hdr_ne hcr_dr
      have hpt : ∀ τ : ℝ, p₀ + τ • d = poly r + (lam0 * R + τ * c) • dr := fun τ => by
        rw [hp₀_eq, hc]; module
      have hpos_end : 0 < lam0 * R + t * c := by
        by_contra hle; push Not at hle
        have hc_neg : c < 0 := by nlinarith
        set s₀ := -(lam0 * R) / c
        have hs₀_in : s₀ ∈ Icc (0 : ℝ) t :=
          ⟨div_nonneg_of_nonpos (by linarith) hc_neg.le,
           (div_le_iff_of_neg hc_neg).mpr (by linarith)⟩
        have hhit : p₀ + s₀ • d = poly r := by
          rw [hpt s₀]; dsimp only [s₀]
          rw [div_mul_cancel₀ _ hc_neg.ne, add_neg_cancel, zero_smul, add_zero]
        exact hnotQ s₀ hs₀_in (hhit ▸ mem_candidateSetQ_iff.mpr (Or.inl ⟨r, rfl⟩))
      have hR_sees := (sees_rayExtent hs (vertex_mem_polyRegion poly r) hdr_ne).2
      have hsees_rp0 : Sees poly (poly r) p₀ := by
        refine sees_iff.mpr (((convex_segment (poly r) (poly r + R • dr)).segment_subset
          (left_mem_segment ℝ _ _) ?_).trans hR_sees.segment_subset)
        rw [segment_eq_image']; exact ⟨lam0, hlam0I, hlam0⟩
      have hsees_end : Sees poly (poly r) (p₀ + t • d) := by
        refine sees_iff.mpr fun z hz => ?_
        rw [segment_eq_image'] at hz; obtain ⟨α, hα, rfl⟩ := hz; dsimp only
        rw [hpt t]
        have hz_eq : poly r + α • (poly r + (lam0 * R + t * c) • dr - poly r) =
            poly r + (α * (lam0 * R + t * c)) • dr := by module
        rw [hz_eq]
        set μ := α * (lam0 * R + t * c)
        rcases le_or_gt μ (lam0 * R) with hle | hgt
        · refine hsees_rp0.segment_subset ?_
          rw [segment_eq_image']
          refine ⟨μ / (lam0 * R), ⟨div_nonneg (mul_nonneg hα.1 hpos_end.le) hR_pos.le,
            (div_le_one hR_pos).mpr hle⟩, ?_⟩
          dsimp only; rw [hp₀_eq]
          have hcalc : poly r + (μ / (lam0 * R)) • (poly r + (lam0 * R) • dr - poly r) =
              poly r + (μ / (lam0 * R) * (lam0 * R)) • dr := by module
          rw [hcalc, div_mul_cancel₀ _ hR_pos.ne']
        · have hc_pos : 0 < c := by nlinarith [hα.2, hpos_end]
          set s₁ := (μ - lam0 * R) / c
          have hs₁_in : s₁ ∈ Icc (0 : ℝ) t :=
            ⟨div_nonneg (by linarith) hc_pos.le,
             (div_le_iff₀ hc_pos).mpr (by nlinarith [hα.2, hpos_end])⟩
          have hmem := hreg s₁ hs₁_in
          rw [hpt s₁] at hmem
          have hdiv : lam0 * R + s₁ * c = μ := by
            dsimp only [s₁]; rw [div_mul_cancel₀ _ hc_pos.ne']; ring
          rwa [hdiv] at hmem
      refine ⟨edgeExtensionSeg poly r dir,
        mem_allExtensions_iff.mpr (Or.inl ⟨r, dir, href, rfl⟩),
        mem_edgeExtensionSeg_of_pos_smul hs r dir hsees_end hpos_end.le (hpt t), hline_shift⟩
    · -- Sliding along `vertexExtensionSeg poly r₁ r₂`.
      set dv := poly r₂ - poly r₁
      have hdv_ne : dv ≠ 0 := sub_ne_zero.mpr fun heq => hne (Fin.ext (by
        have := hs.injOn_boundaryParam
          (show (r₁.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₁.isLt⟩)
          (show (r₂.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₂.isLt⟩)
          (by rw [poly.boundaryParam_natCast, poly.boundaryParam_natCast]; exact heq.symm)
        exact_mod_cast this))
      set t₁ := rayExtent poly (poly r₁) (-dv)
      set t₂ := rayExtent poly (poly r₂) dv
      have ht₁_nn : 0 ≤ t₁ :=
        (sees_rayExtent hs (vertex_mem_polyRegion poly r₁) (neg_ne_zero.mpr hdv_ne)).1
      have ht₂_nn : 0 ≤ t₂ := (sees_rayExtent hs (vertex_mem_polyRegion poly r₂) hdv_ne).1
      set y := poly r₁ + t₁ • (-dv)
      set z := poly r₂ + t₂ • dv
      have hy_inQ : y ∈ candidateSetQ poly :=
        mem_candidateSetQ_iff.mpr (Or.inr (Or.inr (Or.inl ⟨r₁, r₂, hne, hr₁, hr₂, hvis,
          Or.inl rfl⟩)))
      have hz_inQ : z ∈ candidateSetQ poly :=
        mem_candidateSetQ_iff.mpr (Or.inr (Or.inr (Or.inl ⟨r₁, r₂, hne, hr₁, hr₂, hvis,
          Or.inr rfl⟩)))
      have hy_mem : y ∈ vertexExtensionSeg poly r₁ r₂ := by
        rw [vertexExtensionSeg_eq]; exact left_mem_segment ℝ _ _
      have hz_mem : z ∈ vertexExtensionSeg poly r₁ r₂ := by
        rw [vertexExtensionSeg_eq]; exact right_mem_segment ℝ _ _
      have hzy : z - y = (1 + t₁ + t₂) • dv := by dsimp only [y, z, dv]; module
      have hden : 0 < 1 + t₁ + t₂ := by linarith
      have hcr_dv : cross dv d = 0 := by
        have h1 := hls y hy_mem; have h2 := hls z hz_mem
        have h3 : cross d (z - y) = 0 := by
          have : z - y = (z - p₀) - (y - p₀) := by abel
          rw [this, cross_sub_right, h2, h1, sub_zero]
        rw [hzy, cross_smul_right] at h3
        have h0 := (mul_eq_zero.mp h3).resolve_left hden.ne'
        rw [cross_antisymm, h0, neg_zero]
      obtain ⟨c, hc⟩ := hscale hdv_ne hcr_dv
      rw [vertexExtensionSeg_eq, segment_eq_image'] at hp₀s
      obtain ⟨lam0, hlam0I, hlam0⟩ := hp₀s; dsimp only at hlam0
      have hp₀_eq : p₀ = y + lam0 • (z - y) := hlam0.symm
      have hpt : ∀ τ : ℝ, p₀ + τ • d = y + (lam0 + τ * c / (1 + t₁ + t₂)) • (z - y) := fun τ => by
        rw [hp₀_eq, hzy, hc]
        have h1 : (lam0 + τ * c / (1 + t₁ + t₂)) * (1 + t₁ + t₂) =
            lam0 * (1 + t₁ + t₂) + τ * c := by field_simp [hden.ne']
        rw [smul_smul, smul_smul, smul_smul, h1, add_smul, add_assoc]
      have hlam0_pos : 0 < lam0 := lt_of_le_of_ne hlam0I.1 fun h0 =>
        hnotQ 0 ⟨le_rfl, ht⟩ (by
          rw [zero_smul, add_zero, hp₀_eq, ← h0, zero_smul, add_zero]; exact hy_inQ)
      have hlam0_lt1 : lam0 < 1 := lt_of_le_of_ne hlam0I.2 fun h1 =>
        hnotQ 0 ⟨le_rfl, ht⟩ (by
          rw [zero_smul, add_zero, hp₀_eq, h1, one_smul, add_sub_cancel]; exact hz_inQ)
      have hlamt_Icc : lam0 + t * c / (1 + t₁ + t₂) ∈ Icc (0 : ℝ) 1 := by
        constructor <;> by_contra hbad <;> push Not at hbad
        · have hc_neg : c < 0 := by
            have : t * c / (1 + t₁ + t₂) < 0 := by linarith
            have : t * c < 0 := by nlinarith [(div_lt_iff₀ hden).mp this]
            nlinarith
          set s₀ := -(lam0 * (1 + t₁ + t₂)) / c
          have hs₀_in : s₀ ∈ Icc (0 : ℝ) t :=
            ⟨div_nonneg_of_nonpos (by nlinarith) hc_neg.le,
             (div_le_iff_of_neg hc_neg).mpr (by
               have := (lt_div_iff₀ hden).mp (by linarith : t * c / (1 + t₁ + t₂) > t * c / (1 +
                 t₁ + t₂) - 1)
               have h2 : t * c < -lam0 * (1 + t₁ + t₂) := by
                 have := (div_lt_iff₀ hden).mp (by linarith : t * c / (1 + t₁ + t₂) < -lam0)
                 linarith
               linarith)⟩
          have hhit : p₀ + s₀ • d = y := by
            rw [hpt s₀]; dsimp only [s₀]
            have hdiv : -(lam0 * (1 + t₁ + t₂)) / c * c / (1 + t₁ + t₂) = -lam0 := by
              field_simp [hc_neg.ne, hden.ne']
            rw [hdiv, add_neg_cancel, zero_smul, add_zero]
          exact hnotQ s₀ hs₀_in (hhit ▸ hy_inQ)
        · have hc_pos : 0 < c := by
            have h1 : 0 < t * c / (1 + t₁ + t₂) := by linarith
            have h2 : 0 < t * c := by nlinarith [(lt_div_iff₀ hden).mp h1]
            nlinarith
          set s₀ := (1 - lam0) * (1 + t₁ + t₂) / c
          have hs₀_in : s₀ ∈ Icc (0 : ℝ) t :=
            ⟨div_nonneg (by nlinarith) hc_pos.le,
             (div_le_iff₀ hc_pos).mpr (by
               have := (lt_div_iff₀ hden).mp (by linarith : 1 - lam0 < t * c / (1 + t₁ + t₂))
               linarith)⟩
          have hhit : p₀ + s₀ • d = z := by
            rw [hpt s₀]; dsimp only [s₀]
            have hdiv : (1 - lam0) * (1 + t₁ + t₂) / c * c / (1 + t₁ + t₂) = 1 - lam0 := by
              field_simp [hc_pos.ne', hden.ne']
            rw [hdiv, add_sub_cancel, one_smul, add_sub_cancel]
          exact hnotQ s₀ hs₀_in (hhit ▸ hz_inQ)
      refine ⟨vertexExtensionSeg poly r₁ r₂,
        mem_allExtensions_iff.mpr (Or.inr ⟨r₁, r₂, hne, hr₁, hr₂, hvis, rfl⟩), ?_, hline_shift⟩
      rw [vertexExtensionSeg_eq, segment_eq_image']
      exact ⟨lam0 + t * c / (1 + t₁ + t₂), hlamt_Icc, (hpt t).symm⟩

/-- A point `p ∈ polyRegion poly \ candidateSetQ poly` on an edge or extension parallel to `d ≠ 0`
always stays inside `polyRegion poly` for all sufficiently small steps `τ • d`. -/
theorem eventually_mem_polyRegion_of_onEdgeOrExtLine {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {p d : ℂ} (hd : d ≠ 0)
    (hp_reg : p ∈ polyRegion poly) (hp_notQ : p ∉ candidateSetQ poly)
    (hline : OnEdgeOrExtLine poly p d) :
    ∃ τ₀ > 0, ∀ τ ∈ Icc (0 : ℝ) τ₀, p + τ • d ∈ polyRegion poly := by
  by_cases hp_bd : p ∈ poly.boundary ℝ
  · obtain ⟨e, hpe⟩ := mem_iUnion.mp hp_bd
    have hpar : cross d (poly (nextVertex e) - poly e) = 0 := by
      by_contra hnc
      exact hp_notQ (mem_candidateSetQ_of_transverse_lines hs hline
        (Or.inl ⟨e, hpe, cross_self _⟩) hnc)
    set u := poly (nextVertex e) - poly e
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
    have hcol : ∃ c : ℝ, d = c • u := by
      have hcr : cross u d = 0 := by rw [cross_antisymm, hpar, neg_zero]
      by_cases hre : u.re ≠ 0
      · refine ⟨d.re / u.re, Complex.ext ?_ ?_⟩
        · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hre).symm
        · simp only [Complex.smul_im,
          smul_eq_mul]; simp only [cross_eq_re_im] at hcr; field_simp [hre]; linarith
      · push Not at hre
        have him : u.im ≠ 0 := fun him => hu_ne (Complex.ext hre him)
        refine ⟨d.im / u.im, Complex.ext ?_ ?_⟩
        · simp only [Complex.smul_re, smul_eq_mul, hre, mul_zero]
          simp only [cross_eq_re_im] at hcr; rw [hre, zero_mul, zero_sub, neg_eq_zero] at hcr
          exact (mul_eq_zero.mp hcr).resolve_left him
        · simp only [Complex.smul_im, smul_eq_mul]; exact (div_mul_cancel₀ _ him).symm
    obtain ⟨c, hc⟩ := hcol
    have hc_ne : c ≠ 0 := fun h => hd (by rw [hc, h, zero_smul])
    rw [Polygon.edgeSet_eq_image_edgePath] at hpe
    obtain ⟨s₀, hs₀I, hs₀⟩ := hpe
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀I.1 fun h0 =>
      hp_notQ (mem_candidateSetQ_iff.mpr (Or.inl ⟨e, by rw [← hs₀, ← h0]; simp [Polygon.edgePath]⟩))
    have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀I.2 fun h1 =>
      hp_notQ (mem_candidateSetQ_iff.mpr
        (Or.inl ⟨nextVertex e, by rw [← hs₀, h1]; simp [Polygon.edgePath,
          nextVertex_eq_finRotate]⟩))
    set τ₀ := min s₀ (1 - s₀) / |c|
    have hτ₀ : 0 < τ₀ := div_pos (lt_min hs₀_pos (by linarith)) (abs_pos.mpr hc_ne)
    refine ⟨τ₀, hτ₀, fun τ hτ => edgeSet_subset_polyRegion poly e ?_⟩
    rw [Polygon.edgeSet_eq_image_edgePath]
    have hbound : |τ * c| ≤ min s₀ (1 - s₀) := by
      rw [abs_mul, abs_of_nonneg hτ.1]
      have h1 := mul_le_mul_of_nonneg_right hτ.2 (abs_nonneg c)
      have h2 : τ₀ * |c| = min s₀ (1 - s₀) := div_mul_cancel₀ _ (abs_ne_zero.mpr hc_ne)
      linarith
    have h1 := abs_le.mp hbound
    refine ⟨s₀ + τ * c, ⟨by linarith [min_le_left s₀ (1 - s₀)],
      by linarith [min_le_right s₀ (1 - s₀)]⟩, ?_⟩
    have hedge : ∀ r : ℝ, poly.edgePath ℝ e r = poly e + r • u := fun r => by
      have := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) r
      change poly.edgePath ℝ e r = _ at this; rw [this]; dsimp only [u]; module
    rw [hedge, ← hs₀, hedge, hc]; module
  · have hp_int : p ∈ polyInterior poly := by rw [polyInterior_eq_sdiff hs]; exact ⟨hp_reg, hp_bd⟩
    rw [polyInterior_eq] at hp_int
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
    set τ₀ := ρ / (2 * ‖d‖)
    have hτ₀ : 0 < τ₀ := div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hd))
    refine ⟨τ₀, hτ₀, fun τ hτ => interior_subset (hball ?_)⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hτ.1]
    have h1 := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg d)
    have h2 : τ₀ * ‖d‖ = ρ / 2 := by dsimp only [τ₀]; field_simp [(norm_pos_iff.mpr hd).ne']
    linarith

/-- **Master sliding lemma**: sliding a guard `g = Γ.guards i` (`g.startParam < g.endParam`) along
a direction `d ≠ 0` supported on `OnEdgeOrExtLine poly g.pos d` inside `coveringRegion poly g.arc`
reaches a maximal point `p* = g.pos + t* • d ∈ coveringRegion poly g.arc` where further motion is
blocked strictly by a reflex vertex on `openSegment p* g.firstEndpoint` (forcing
`cross (g.firstEndpoint - g.pos) d < 0` and `g.firstEndpoint ≠ poly r` for any reflex `r`) or on
`openSegment p* g.lastEndpoint` (forcing `0 < cross (g.lastEndpoint - g.pos) d` and
`g.lastEndpoint ≠ poly r` for any reflex `r`). -/
theorem master_sliding_lemma {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hopt : Γ.IsOptimal)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) (hlt : (Γ.guards i).startParam < (Γ.guards i).endParam)
    {d : ℂ} (hd : d ≠ 0) (hline : OnEdgeOrExtLine poly (Γ.guards i).pos d) :
    ∃ (t_star : ℝ), 0 ≤ t_star ∧
      (∀ s ∈ Icc (0 : ℝ) t_star, (Γ.guards i).pos + s • d ∈ coveringRegion poly (Γ.guards i).arc) ∧
      ((cross ((Γ.guards i).firstEndpoint - (Γ.guards i).pos) d < 0 ∧
        ∃ r : Fin n, IsReflexVertex poly r ∧
          poly r ∈ openSegment ℝ ((Γ.guards i).pos + t_star • d) (Γ.guards i).firstEndpoint) ∨
       (0 < cross ((Γ.guards i).lastEndpoint - (Γ.guards i).pos) d ∧
        ∃ r : Fin n, IsReflexVertex poly r ∧
          poly r ∈ openSegment ℝ ((Γ.guards i).pos + t_star • d) (Γ.guards i).lastEndpoint)) := by
  set g := Γ.guards i
  set S_slide : Set ℝ :=
    {t : ℝ | 0 ≤ t ∧ ∀ s ∈ Icc (0 : ℝ) t, g.pos + s • d ∈ coveringRegion poly g.arc}
  have h0_mem : (0 : ℝ) ∈ S_slide := by
    refine ⟨le_rfl, fun s hs' => ?_⟩
    have hs0 : s = 0 := le_antisymm hs'.2 hs'.1
    rw [hs0, zero_smul, add_zero]
    exact mem_coveringRegion_iff.mpr ⟨g.pos_mem, fun x hx => g.sees_of_mem_arc hx⟩
  have hbdd : BddAbove S_slide := by
    obtain ⟨R, hR⟩ := (isCompact_polyRegion hs).isBounded.subset_closedBall g.pos
    refine ⟨R / ‖d‖, fun t ht => ?_⟩
    have hmem : g.pos + t • d ∈ Metric.closedBall g.pos R :=
      hR (mem_coveringRegion_iff.mp (ht.2 t ⟨ht.1, le_rfl⟩)).1
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at hmem
    exact (le_div_iff₀ (norm_pos_iff.mpr hd)).mpr hmem
  have hcl : IsClosed S_slide := by
    have hcl_cov := isClosed_coveringRegion hs g.arc
    refine isClosed_iff_forall_filter.mpr fun t l _ hle hlt_f => ?_
    have hmem : S_slide ∈ l := Filter.le_principal_iff.mp hle
    have ht_nn : 0 ≤ t := ge_of_tendsto hlt_f (Filter.mem_of_superset hmem fun _ h => h.1)
    refine ⟨ht_nn, fun s hsI => ?_⟩
    rcases lt_or_eq_of_le hsI.2 with hst | hst_eq
    · obtain ⟨y, hyS, hsy⟩ := (Filter.Eventually.and hmem (hlt_f (lt_mem_nhds hst))).exists
      exact hyS.2 s ⟨hsI.1, hsy.le⟩
    · rw [hst_eq]
      have hcont : Continuous (fun r : ℝ => g.pos + r • d) := by fun_prop
      have hev : ∀ᶠ y in l, g.pos + y • d ∈ coveringRegion poly g.arc :=
        Filter.mem_of_superset hmem fun y hy => hy.2 y ⟨hy.1, le_rfl⟩
      exact hcl_cov.mem_of_tendsto ((hcont.tendsto t).comp hlt_f) hev
  set t_star := sSup S_slide
  have ht_mem : t_star ∈ S_slide := hcl.csSup_mem ⟨0, h0_mem⟩ hbdd
  set p_star := g.pos + t_star • d
  have hnotQ_seg : ∀ s ∈ Icc (0 : ℝ) t_star, g.pos + s • d ∉ candidateSetQ poly := fun s hs' =>
    coveringRegion_disjoint_candidateSetQ hopt hnoQ i (ht_mem.2 s hs')
  have hp_line : OnEdgeOrExtLine poly p_star d :=
    onEdgeOrExtLine_of_slide hs hd ht_mem.1 hline
      (fun s hs' => (mem_coveringRegion_iff.mp (ht_mem.2 s hs')).1) hnotQ_seg
  have hp_notQ : p_star ∉ candidateSetQ poly := hnotQ_seg t_star ⟨ht_mem.1, le_rfl⟩
  have hp_nv : ∀ v : Fin n, p_star ≠ poly v := fun v hv =>
    hp_notQ (mem_candidateSetQ_iff.mpr (Or.inl ⟨v, hv⟩))
  have hp_cov : p_star ∈ coveringRegion poly g.arc := ht_mem.2 t_star ⟨ht_mem.1, le_rfl⟩
  obtain ⟨τ₀, hτ₀, hray⟩ :=
    eventually_mem_polyRegion_of_onEdgeOrExtLine hs hd
      (mem_coveringRegion_iff.mp hp_cov).1 hp_notQ hp_line
  -- `p_star + τ • d` cannot remain in `coveringRegion poly g.arc` on any `[0, ε]` (`ε > 0`).
  have hex_not_cov : ∃ t ∈ arcParamCheckpoints g.startParam g.endParam,
      ∀ ε > 0, ∃ τ ∈ Ioo (0 : ℝ) ε, ¬ Sees poly (p_star + τ • d) (poly.boundaryParam t) := by
    by_contra hnot; push Not at hnot
    choose εfun hεpos hεsees using hnot
    have hne : (arcParamCheckpoints g.startParam g.endParam).Nonempty :=
      ⟨g.startParam, by unfold arcParamCheckpoints; exact Finset.mem_insert_self _ _⟩
    set ε := min τ₀ ((arcParamCheckpoints g.startParam g.endParam).inf' hne
      (fun t => if h : t ∈ arcParamCheckpoints g.startParam g.endParam then εfun t h else 1))
    have hε_pos : 0 < ε := by
      refine lt_min hτ₀ ?_
      rw [Finset.lt_inf'_iff]; intro t ht; simp only [ht, ↓reduceDIte]; exact hεpos t ht
    have hmem_new : t_star + ε / 2 ∈ S_slide := by
      refine ⟨by linarith [ht_mem.1], fun s hsI => ?_⟩
      rcases le_or_gt s t_star with hle | hgt
      · exact ht_mem.2 s ⟨hsI.1, hle⟩
      · set τ := s - t_star
        have hτ_pos : 0 < τ := by linarith
        have hτ_lt : τ < ε := by linarith [hsI.2]
        have hrew : g.pos + s • d = p_star + τ • d := by dsimp only [p_star, τ]; module
        rw [hrew, mem_coveringRegion_arc_iff_arcParamCheckpoints]
        refine ⟨hray τ ⟨hτ_pos.le, le_trans hτ_lt.le (min_le_left _ _)⟩, fun t ht => ?_⟩
        have hle_inf := Finset.inf'_le (f := fun t =>
          if h : t ∈ arcParamCheckpoints g.startParam g.endParam then εfun t h else 1) ht
        simp only [ht, ↓reduceDIte] at hle_inf
        exact hεsees t ht τ ⟨hτ_pos, lt_of_lt_of_le hτ_lt (le_trans (min_le_right _ _) hle_inf)⟩
    have hle_sup : t_star + ε / 2 ≤ t_star := le_csSup hbdd hmem_new
    linarith
  obtain ⟨t_b, htb_mem, htb_blk⟩ := hex_not_cov
  have htb_Icc : t_b ∈ Icc g.startParam g.endParam :=
    arcParamCheckpoints_subset_Icc g.param_le t_b htb_mem
  have hp_sees_tb : Sees poly p_star (poly.boundaryParam t_b) :=
    (mem_coveringRegion_iff.mp hp_cov).2 _
      (by rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t_b, htb_Icc, rfl⟩)
  have hpx_ne : p_star ≠ poly.boundaryParam t_b := by
    intro heq
    obtain ⟨τ, hτ, hns⟩ := htb_blk τ₀ hτ₀
    apply hns
    rw [← heq]
    refine sees_iff.mpr fun z hz => ?_
    rw [segment_symm, segment_eq_image'] at hz; obtain ⟨s, hsI, rfl⟩ := hz; dsimp only
    have : p_star + s • (p_star + τ • d - p_star) = p_star + (s * τ) • d := by module
    rw [this]; exact hray (s * τ) ⟨mul_nonneg hsI.1 hτ.1.le,
      le_trans (mul_le_of_le_one_left hτ.1.le hsI.2) hτ.2.le⟩
  obtain ⟨hcr_ne, r, href, hr_open, hside⟩ :=
    exists_blocking_reflex_on_openSegment_of_not_sees_ray hs hccw hp_sees_tb hpx_ne hd hp_nv
      hτ₀ hray htb_blk
  have hcov_p : ∀ t ∈ Icc g.startParam g.endParam, Sees poly p_star (poly.boundaryParam t) :=
    fun t ht => (mem_coveringRegion_iff.mp hp_cov).2 _
      (by rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t, ht, rfl⟩)
  have hcr_inv : ∀ x : ℂ, cross (x - p_star) d = cross (x - g.pos) d := fun x => by
    have : x - p_star = (x - g.pos) - t_star • d := by dsimp only [p_star]; abel
    rw [this, cross_sub_left, cross_smul_left, cross_self, mul_zero, sub_zero]
  refine ⟨t_star, ht_mem.1, ht_mem.2, ?_⟩
  rcases eq_or_lt_of_le htb_Icc.1 with rfl | hgt_a
  · -- `t_b = g.startParam` (`g.firstEndpoint`).
    left
    have hfe : poly.boundaryParam g.startParam = g.firstEndpoint :=
      (ContiguousGuard.firstEndpoint_eq g).symm
    rw [hfe] at hcr_ne hr_open hside
    rcases endpoint_reflex_side_first hs hccw hp_nv hlt hcov_p (hfe ▸ hpx_ne) href
        (hfe ▸ hr_open) with hline2 | ⟨h1, h2⟩
    · exact absurd (mem_candidateSetQ_of_transverse_lines hs (hfe ▸ hline2) hp_line hcr_ne) hp_notQ
    · rw [hfe] at h1 h2
      have hneg : cross (g.firstEndpoint - p_star) d < 0 := by
        rcases hside with hp1 | hp2
        · nlinarith
        · nlinarith
      exact ⟨(hcr_inv g.firstEndpoint) ▸ hneg, r, href, hr_open⟩
  rcases eq_or_lt_of_le htb_Icc.2 with rfl | hlt_b
  · -- `t_b = g.endParam` (`g.lastEndpoint`).
    right
    have hle : poly.boundaryParam g.endParam = g.lastEndpoint :=
      (ContiguousGuard.lastEndpoint_eq g).symm
    rw [hle] at hcr_ne hr_open hside
    rcases endpoint_reflex_side_last hs hccw hp_nv hlt hcov_p (hle ▸ hpx_ne) href
        (hle ▸ hr_open) with hline2 | ⟨h1, h2⟩
    · exact absurd (mem_candidateSetQ_of_transverse_lines hs (hle ▸ hline2) hp_line hcr_ne) hp_notQ
    · rw [hle] at h1 h2
      have hpos : 0 < cross (g.lastEndpoint - p_star) d := by
        rcases hside with hp1 | hp2
        · nlinarith
        · nlinarith
      exact ⟨(hcr_inv g.lastEndpoint) ▸ hpos, r, href, hr_open⟩
  · -- Interior checkpoint `t_b ∈ Ioo g.startParam g.endParam`: transverse extension puts `p_star`
    -- in `Q`!
    exfalso
    set δ := min (t_b - g.startParam) (g.endParam - t_b)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hcov_int : ∀ t ∈ Ioo (t_b - δ) (t_b + δ), Sees poly p_star (poly.boundaryParam t) :=
      fun t ht => hcov_p t ⟨by linarith [ht.1, min_le_left (t_b - g.startParam) (g.endParam - t_b)],
        by linarith [ht.2, min_le_right (t_b - g.startParam) (g.endParam - t_b)]⟩
    have hline2 : OnEdgeOrExtLine poly p_star (poly.boundaryParam t_b - p_star) :=
      on_extension_or_edge_of_interior_arc_reflex hs hccw hp_nv hδ hcov_int hpx_ne href hr_open
    exact hp_notQ (mem_candidateSetQ_of_transverse_lines hs hline2 hp_line hcr_ne)

/-- **Unblocked-endpoint sliding contradiction**: if a guard `g = Γ.guards i` lies on an edge or
extension parallel to `d ≠ 0` and neither endpoint can produce a `+d`-blocking reflex vertex
(either because `0 ≤ cross (firstEndpoint - pos) d` / `firstEndpoint` is a reflex vertex, and
`cross (lastEndpoint - pos) d ≤ 0` / `lastEndpoint` is a reflex vertex), then `False`. -/
theorem slide_contradiction_of_unblocked_endpoints {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hopt : Γ.IsOptimal)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) (hlt : (Γ.guards i).startParam < (Γ.guards i).endParam)
    {d : ℂ} (hd : d ≠ 0) (hline : OnEdgeOrExtLine poly (Γ.guards i).pos d)
    (hfirst : 0 ≤ cross ((Γ.guards i).firstEndpoint - (Γ.guards i).pos) d ∨
      ∃ r₁ : Fin n, IsReflexVertex poly r₁ ∧ (Γ.guards i).firstEndpoint = poly r₁)
    (hlast : cross ((Γ.guards i).lastEndpoint - (Γ.guards i).pos) d ≤ 0 ∨
      ∃ r₂ : Fin n, IsReflexVertex poly r₂ ∧ (Γ.guards i).lastEndpoint = poly r₂) :
    False := by
  set g := Γ.guards i
  obtain ⟨t_star, ht_nn, hcov_seg, hblk⟩ :=
    master_sliding_lemma hs hccw hopt hnoQ i hlt hd hline
  set p_star := g.pos + t_star • d
  have hnotQ_seg : ∀ s ∈ Icc (0 : ℝ) t_star, g.pos + s • d ∉ candidateSetQ poly := fun s hs' =>
    coveringRegion_disjoint_candidateSetQ hopt hnoQ i (hcov_seg s hs')
  have hp_notQ : p_star ∉ candidateSetQ poly := hnotQ_seg t_star ⟨ht_nn, le_rfl⟩
  have hp_line : OnEdgeOrExtLine poly p_star d :=
    onEdgeOrExtLine_of_slide hs hd ht_nn hline
      (fun s hs' => (mem_coveringRegion_iff.mp (hcov_seg s hs')).1) hnotQ_seg
  have hp_cov := hcov_seg t_star ⟨ht_nn, le_rfl⟩
  have hcr_inv : ∀ x : ℂ, cross (x - p_star) d = cross (x - g.pos) d := fun x => by
    have : x - p_star = (x - g.pos) - t_star • d := by dsimp only [p_star]; abel
    rw [this, cross_sub_left, cross_smul_left, cross_self, mul_zero, sub_zero]
  have hvext_line : ∀ {r_end r_mid : Fin n}, IsReflexVertex poly r_end → IsReflexVertex poly r_mid →
      Sees poly p_star (poly r_end) → poly r_mid ∈ openSegment ℝ p_star (poly r_end) →
      OnEdgeOrExtLine poly p_star (poly r_end - p_star) := by
    intro r_end r_mid hre hrm hsees hopen
    have hne : r_end ≠ r_mid := by
      intro heq; subst heq
      obtain ⟨α, β, hα, _, hαβ, hcomb⟩ := hopen
      have h0 : α • (p_star - poly r_end) = 0 := by
        have h1 : α • p_star + β • poly r_end = (α + β) • poly r_end := by
          rw [hαβ, one_smul]; exact hcomb
        have h2 : α • (p_star - poly r_end) =
            (α • p_star + β • poly r_end) - (α + β) • poly r_end := by module
        rw [h2, h1, sub_self]
      rcases smul_eq_zero.mp h0 with hα0 | hp0
      · linarith
      · exact hp_notQ (mem_candidateSetQ_iff.mpr (Or.inl ⟨r_end, sub_eq_zero.mp hp0⟩))
    obtain ⟨hvis, hp_vext⟩ := mem_vertexExtensionSeg_of_openSegment hs hne hsees hopen
    right
    refine ⟨vertexExtensionSeg poly r_end r_mid,
      mem_allExtensions_iff.mpr (Or.inr ⟨r_end, r_mid, hne, hre, hrm, hvis, rfl⟩), hp_vext,
      fun z hz => ?_⟩
    rw [vertexExtensionSeg_eq, segment_eq_image'] at hp_vext hz
    obtain ⟨tp, _, htp⟩ := hp_vext; obtain ⟨tz, _, htz⟩ := hz; dsimp only at htp htz
    set dv := poly r_mid - poly r_end
    have hzp : z - p_star = ((tz - tp) *
        (1 + rayExtent poly (poly r_mid) dv + rayExtent poly (poly r_end) (-dv))) • dv := by
      rw [← htz, ← htp]; dsimp only [dv]; module
    obtain ⟨α, β, _, _, hαβ, hcomb⟩ := hopen
    have hdv : dv = (-α) • (poly r_end - p_star) := by
      dsimp only [dv]; rw [← hcomb]
      have : α • p_star + β • poly r_end - poly r_end =
          α • p_star + β • poly r_end - (α + β) • poly r_end := by rw [hαβ, one_smul]
      rw [this]; module
    rw [hzp, hdv, smul_smul, cross_smul_right, cross_self, mul_zero]
  rcases hblk with ⟨hneg, r, href, hr_open⟩ | ⟨hpos, r, href, hr_open⟩
  · rcases hfirst with hge | ⟨r₁, hr₁, hfe⟩
    · linarith
    · have hsees1 : Sees poly p_star (poly r₁) := by
        rw [← hfe]; exact (mem_coveringRegion_iff.mp hp_cov).2 _ (by
          rw [ContiguousGuard.arc_eq, ContiguousGuard.firstEndpoint_eq, mem_boundaryArc_iff]
          exact ⟨g.startParam, ⟨le_rfl, g.param_le⟩, rfl⟩)
      have hline2 := hvext_line hr₁ href hsees1 (hfe ▸ hr_open)
      rw [← hfe] at hline2
      exact hp_notQ (mem_candidateSetQ_of_transverse_lines hs hline2 hp_line
        ((hcr_inv g.firstEndpoint).symm ▸ hneg.ne))
  · rcases hlast with hle | ⟨r₂, hr₂, hle_eq⟩
    · linarith
    · have hsees2 : Sees poly p_star (poly r₂) := by
        rw [← hle_eq]; exact (mem_coveringRegion_iff.mp hp_cov).2 _ (by
          rw [ContiguousGuard.arc_eq, ContiguousGuard.lastEndpoint_eq, mem_boundaryArc_iff]
          exact ⟨g.endParam, ⟨g.param_le, le_rfl⟩, rfl⟩)
      have hline2 := hvext_line hr₂ href hsees2 (hle_eq ▸ hr_open)
      rw [← hle_eq] at hline2
      exact hp_notQ (mem_candidateSetQ_of_transverse_lines hs hline2 hp_line
        ((hcr_inv g.lastEndpoint).symm ▸ hpos.ne'))

end Papers.arxiv_2412_15053
