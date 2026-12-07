module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v2),
   https://arxiv.org/abs/2411.08456, DOI: https://doi.org/10.1214/YY-TN. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08456.Defs

/-!
# 3D Mountain Geometry, Minkowski Gauge, and Lemma `lem:boundsg`

This module formalizes the geometric foundations of Section 4.1 of Marckert and Morin,
*The Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor* (`arXiv:2411.08456v2`,
`arkiv_version.tex:876-906`):

- Nonempty interior of every valid 2D floor (`floor_interior_nonempty`).
- The $F$-radius (Minkowski gauge) `fRadius F w = inf {a ≥ 0 : w ∈ a • F}`, its homogeneity,
  subadditivity, continuity, supporting-line lemma (`exists_supporting_of_fRadius_pos`), and
  Lebesgue volume law (`volume_fRadius_le`).
- The decreasing concave 2D chain predicate `IsValid2DChain` matching the proof of Lemma
  `lem:boundsg` and Figure `calc1`, and the repaired structural lemma `lem_boundsg_repaired`.
- A concrete counterexample (`counterexample_lem_boundsg_literal`) showing that the literal
  statement of Lemma `lem:boundsg` (omitting monotonicity/concavity of the 2D chain) fails for
  $n = 2$ on the unit square floor `[-1/2, 1/2]^2`.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace Pointwise

public section

/-! ### Coordinate helpers for `appendCoord` and `embedFloor` in 3D -/

private theorem appendCoord3_zero (v : EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
    appendCoord (by decide : 1 ≤ 3) v β 0 = v 0 := by
  have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0)
    (initCoords_appendCoord (by decide : 1 ≤ 3) v β)
  rw [initCoords_apply] at h
  exact h

private theorem appendCoord3_one (v : EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
    appendCoord (by decide : 1 ≤ 3) v β 1 = v 1 := by
  have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1)
    (initCoords_appendCoord (by decide : 1 ≤ 3) v β)
  rw [initCoords_apply] at h
  exact h

private theorem appendCoord3_two (v : EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
    appendCoord (by decide : 1 ≤ 3) v β 2 = β := by
  have h := lastCoord_appendCoord (by decide : 1 ≤ 3) v β
  rw [lastCoord_apply] at h
  exact h

private theorem embedFloor3_zero (v : EuclideanSpace ℝ (Fin 2)) :
    embedFloor (by decide : 1 ≤ 3) v 0 = v 0 := by
  simpa only [appendCoord_zero] using appendCoord3_zero v 0

private theorem embedFloor3_one (v : EuclideanSpace ℝ (Fin 2)) :
    embedFloor (by decide : 1 ≤ 3) v 1 = v 1 := by
  simpa only [appendCoord_zero] using appendCoord3_one v 0

private theorem embedFloor3_two (v : EuclideanSpace ℝ (Fin 2)) :
    embedFloor (by decide : 1 ≤ 3) v 2 = 0 := by
  simpa only [appendCoord_zero] using appendCoord3_two v 0

/-! ### Nonempty interior of a valid floor -/

/-- Every valid 2D floor (compact, convex, unit area) has nonempty interior. -/
theorem floor_interior_nonempty {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsValidFloor (d := 3) (by decide) F) : (interior F).Nonempty := by
  obtain ⟨_, hF_conv, hF_vol⟩ := (isValidFloor_def _ _).mp hF
  by_contra hne
  have hspan_ne : affineSpan ℝ F ≠ ⊤ := by
    intro htop
    exact hne ((Convex.interior_nonempty_iff_affineSpan_eq_top hF_conv).mpr htop)
  have hF_ne : F.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hF_vol
  obtain ⟨x₀, hx₀⟩ := hF_ne
  have hdir_ne : (affineSpan ℝ F).direction ≠ ⊤ := by
    intro hdir
    apply hspan_ne
    rw [eq_top_iff]
    intro y _
    have hyx : y - x₀ ∈ (affineSpan ℝ F).direction := by rw [hdir]; trivial
    simpa [vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction hyx (subset_affineSpan ℝ F hx₀)
  have hvol_dir : volume ((affineSpan ℝ F).direction : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    Measure.addHaar_submodule volume (affineSpan ℝ F).direction hdir_ne
  have hsub : (fun y => y + x₀) ⁻¹' F ⊆ ((affineSpan ℝ F).direction : Set _) := by
    intro y hy
    have hy' : y + x₀ ∈ affineSpan ℝ F := subset_affineSpan ℝ F hy
    have hx' : x₀ ∈ affineSpan ℝ F := subset_affineSpan ℝ F hx₀
    have hv := AffineSubspace.vsub_mem_direction hy' hx'
    simpa [vsub_eq_sub] using hv
  have hvolF : volume F = 0 := by
    have h1 : volume F = volume ((fun y => y + x₀) ⁻¹' F) :=
      (measure_preimage_add_right volume x₀ F).symm
    rw [h1]
    exact measure_mono_null hsub hvol_dir
  rw [hvolF] at hF_vol
  exact zero_ne_one hF_vol

/-! ### The `F`-radius (Minkowski gauge) -/

/-- The `F`-radius (Minkowski gauge) of a point `w ∈ ℝ^2` with respect to a floor `F ⊆ ℝ^2`
containing `0` in its interior (`arkiv_version.tex:882-884`). -/
noncomputable def fRadius (F : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf {a : ℝ | 0 ≤ a ∧ w ∈ a • F}

theorem fRadius_def (F : Set (EuclideanSpace ℝ (Fin 2))) (w : EuclideanSpace ℝ (Fin 2)) :
    fRadius F w = sInf {a : ℝ | 0 ≤ a ∧ w ∈ a • F} := by rfl

theorem fRadius_nonneg (F : Set (EuclideanSpace ℝ (Fin 2))) (w : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ fRadius F w :=
  Real.sInf_nonneg fun _ ha => ha.1

private theorem smul_subset_smul_of_le {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF_conv : Convex ℝ F) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ F)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a • F ⊆ b • F := by
  rintro _ ⟨x, hx, rfl⟩
  by_cases hb : b = 0
  · have ha0 : a = 0 := le_antisymm (hb ▸ hab) ha
    refine ⟨0, h0, ?_⟩
    simp [ha0, hb]
  · have hb_pos : 0 < b := lt_of_le_of_ne (le_trans ha hab) (Ne.symm hb)
    have ht0 : 0 ≤ a / b := div_nonneg ha (le_of_lt hb_pos)
    have ht1 : 0 ≤ 1 - a / b := by
      rw [sub_nonneg, div_le_one hb_pos]
      exact hab
    have hmem : (a / b) • x + (1 - a / b) • (0 : EuclideanSpace ℝ (Fin 2)) ∈ F :=
      hF_conv hx h0 ht0 ht1 (by ring)
    refine ⟨(a / b) • x + (1 - a / b) • (0 : EuclideanSpace ℝ (Fin 2)), hmem, ?_⟩
    simp only [smul_zero, add_zero, smul_smul]
    rw [mul_div_cancel₀ _ (ne_of_gt hb_pos)]

private theorem fRadius_set_nonempty {F : Set (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F) (w : EuclideanSpace ℝ (Fin 2)) :
    {a : ℝ | 0 ≤ a ∧ w ∈ a • F}.Nonempty := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  let a : ℝ := (2 * ‖w‖) / r + 1
  have ha_pos : 0 < a := by positivity
  refine ⟨a, le_of_lt ha_pos, a⁻¹ • w, ?_, ?_⟩
  · apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
    have hlt : ‖w‖ < a * r := by
      have hmul : a * r = 2 * ‖w‖ + r := by
        dsimp only [a]
        field_simp [ne_of_gt hr]
      linarith [norm_nonneg w]
    calc a⁻¹ * ‖w‖ < a⁻¹ * (a * r) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr ha_pos)
      _ = r := inv_mul_cancel_left₀ (ne_of_gt ha_pos) r
  · simp [smul_smul, mul_inv_cancel₀ (ne_of_gt ha_pos)]

private theorem mem_fRadius_smul {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF_comp : IsCompact F) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ (fRadius F w) • F := by
  set S : Set ℝ := {a : ℝ | 0 ≤ a ∧ w ∈ a • F}
  have hSne : S.Nonempty := fRadius_set_nonempty h0 w
  have hSbdd : BddBelow S := ⟨0, fun _ ha => ha.1⟩
  have hmem_cl : fRadius F w ∈ closure S := csInf_mem_closure hSne hSbdd
  obtain ⟨a, ha_mem, ha_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  have hx_ex : ∀ n, ∃ x ∈ F, a n • x = w := fun n => (ha_mem n).2
  choose x hxF hax using hx_ex
  obtain ⟨x₀, hx₀F, φ, hφ_mono, hx_lim⟩ := hF_comp.tendsto_subseq hxF
  have ha_sub : Tendsto (a ∘ φ) atTop (𝓝 (fRadius F w)) := ha_lim.comp hφ_mono.tendsto_atTop
  have hsmul_lim : Tendsto (fun n => a (φ n) • x (φ n)) atTop (𝓝 (fRadius F w • x₀)) :=
    ha_sub.smul hx_lim
  have hconst : (fun n => a (φ n) • x (φ n)) = fun _ => w := funext fun n => hax (φ n)
  rw [hconst] at hsmul_lim
  have heq : fRadius F w • x₀ = w := tendsto_nhds_unique hsmul_lim tendsto_const_nhds
  exact ⟨x₀, hx₀F, heq⟩

/-- For `a ≥ 0`, `w ∈ a • F` if and only if `fRadius F w ≤ a`. -/
theorem mem_smul_iff_fRadius_le {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF_comp : IsCompact F) (hF_conv : Convex ℝ F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F)
    {w : EuclideanSpace ℝ (Fin 2)} {a : ℝ} (ha : 0 ≤ a) :
    w ∈ a • F ↔ fRadius F w ≤ a := by
  constructor
  · intro hw
    exact csInf_le ⟨0, fun _ hb => hb.1⟩ ⟨ha, hw⟩
  · intro hle
    exact smul_subset_smul_of_le hF_conv (interior_subset h0) (fRadius_nonneg F w) hle
      (mem_fRadius_smul hF_comp h0 w)

/-- `fRadius F w ≤ 1` if and only if `w ∈ F`. -/
theorem fRadius_le_one_iff {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF_comp : IsCompact F) (hF_conv : Convex ℝ F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F)
    {w : EuclideanSpace ℝ (Fin 2)} :
    fRadius F w ≤ 1 ↔ w ∈ F := by
  simpa using (mem_smul_iff_fRadius_le hF_comp hF_conv h0 (w := w) (a := 1) zero_le_one).symm

theorem fRadius_zero {F : Set (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ F) :
    fRadius F 0 = 0 := by
  apply le_antisymm
  · exact csInf_le ⟨0, fun _ ha => ha.1⟩ ⟨le_rfl, ⟨0, h0, zero_smul ℝ 0⟩⟩
  · exact fRadius_nonneg F 0

theorem fRadius_eq_zero_iff {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF_comp : IsCompact F) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F)
    {w : EuclideanSpace ℝ (Fin 2)} :
    fRadius F w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have hw := mem_fRadius_smul hF_comp h0 w
    rw [h] at hw
    rcases hw with ⟨x, _, rfl⟩
    simp
  · rintro rfl
    exact fRadius_zero (interior_subset h0)

/-- Positive homogeneity of `fRadius`: `fRadius F (c • w) = c * fRadius F w` for `c ≥ 0`. -/
theorem fRadius_smul {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF_comp : IsCompact F) (hF_conv : Convex ℝ F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F)
    {c : ℝ} (hc : 0 ≤ c) (w : EuclideanSpace ℝ (Fin 2)) :
    fRadius F (c • w) = c * fRadius F w := by
  by_cases hc0 : c = 0
  · subst hc0
    simp [fRadius_zero (interior_subset h0)]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    apply le_antisymm
    · rw [← mem_smul_iff_fRadius_le hF_comp hF_conv h0 (mul_nonneg hc (fRadius_nonneg F w))]
      rcases mem_fRadius_smul hF_comp h0 w with ⟨x, hx, hxw⟩
      refine ⟨x, hx, ?_⟩
      dsimp only at hxw ⊢
      rw [mul_smul, hxw]
    · have h1 : fRadius F w ≤ c⁻¹ * fRadius F (c • w) := by
        rw [← mem_smul_iff_fRadius_le hF_comp hF_conv h0
          (mul_nonneg (inv_nonneg.mpr hc) (fRadius_nonneg F (c • w)))]
        rcases mem_fRadius_smul hF_comp h0 (c • w) with ⟨x, hx, hxw⟩
        refine ⟨x, hx, ?_⟩
        dsimp only at hxw ⊢
        rw [mul_smul, hxw, smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos), one_smul]
      calc c * fRadius F w ≤ c * (c⁻¹ * fRadius F (c • w)) := mul_le_mul_of_nonneg_left h1 hc
        _ = fRadius F (c • w) := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul]

/-- Subadditivity of `fRadius`. -/
theorem fRadius_add_le {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF_comp : IsCompact F) (hF_conv : Convex ℝ F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    fRadius F (u + v) ≤ fRadius F u + fRadius F v := by
  set a := fRadius F u
  set b := fRadius F v
  have ha : 0 ≤ a := fRadius_nonneg F u
  have hb : 0 ≤ b := fRadius_nonneg F v
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hu0 : u = 0 := (fRadius_eq_zero_iff hF_comp h0).mp ha0
    have hv0 : v = 0 := (fRadius_eq_zero_iff hF_comp h0).mp hb0
    simp [hu0, hv0, fRadius_zero (interior_subset h0), ha0, hb0]
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    rw [← mem_smul_iff_fRadius_le hF_comp hF_conv h0 hab_pos.le]
    rcases mem_fRadius_smul hF_comp h0 u with ⟨x, hx, hxu⟩
    rcases mem_fRadius_smul hF_comp h0 v with ⟨y, hy, hyv⟩
    have hmem : (a / (a + b)) • x + (b / (a + b)) • y ∈ F :=
      hF_conv hx hy (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le) (by
        rw [← add_div, div_self (ne_of_gt hab_pos)])
    refine ⟨(a / (a + b)) • x + (b / (a + b)) • y, hmem, ?_⟩
    dsimp only at hxu hyv ⊢
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hab_pos),
      mul_div_cancel₀ _ (ne_of_gt hab_pos), hxu, hyv]

/-- Continuity of `fRadius F` when `F` is compact, convex, and contains `0` in its interior. -/
theorem continuous_fRadius {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF_comp : IsCompact F) (hF_conv : Convex ℝ F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F) :
    Continuous (fRadius F) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  have hbound : ∀ z : EuclideanSpace ℝ (Fin 2), fRadius F z ≤ (2 / r) * ‖z‖ := by
    intro z
    by_cases hz : z = 0
    · simp [hz, fRadius_zero (interior_subset h0)]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hc_pos : 0 < (2 / r) * ‖z‖ := by positivity
      rw [← mem_smul_iff_fRadius_le hF_comp hF_conv h0 hc_pos.le]
      refine ⟨((2 / r) * ‖z‖)⁻¹ • z, ?_, ?_⟩
      · apply interior_subset
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
        have hcalc : ((2 / r) * ‖z‖)⁻¹ * ‖z‖ = r / 2 := by
          field_simp [ne_of_gt hr, ne_of_gt hz_pos]
        rw [hcalc]
        linarith
      · dsimp only
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc_pos), one_smul]
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε * r / 2, by positivity, fun v hv => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : fRadius F v - fRadius F u ≤ fRadius F (v - u) := by
    have := fRadius_add_le hF_comp hF_conv h0 (v - u) u
    rw [sub_add_cancel] at this
    linarith
  have h2 : fRadius F u - fRadius F v ≤ fRadius F (u - v) := by
    have := fRadius_add_le hF_comp hF_conv h0 (u - v) v
    rw [sub_add_cancel] at this
    linarith
  have hdist : ‖v - u‖ < ε * r / 2 := by simpa [dist_eq_norm] using hv
  have hdist' : ‖u - v‖ < ε * r / 2 := by rw [norm_sub_rev]; exact hdist
  have hmul : (2 / r) * (ε * r / 2) = ε := by field_simp [ne_of_gt hr]
  constructor
  · have : fRadius F u - fRadius F v < ε := calc
      fRadius F u - fRadius F v ≤ fRadius F (u - v) := h2
      _ ≤ (2 / r) * ‖u - v‖ := hbound (u - v)
      _ < (2 / r) * (ε * r / 2) := mul_lt_mul_of_pos_left hdist' (by positivity)
      _ = ε := hmul
    linarith
  · calc fRadius F v - fRadius F u ≤ fRadius F (v - u) := h1
      _ ≤ (2 / r) * ‖v - u‖ := hbound (v - u)
      _ < (2 / r) * (ε * r / 2) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := hmul

theorem measurable_fRadius {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF_comp : IsCompact F) (hF_conv : Convex ℝ F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F) :
    Measurable (fRadius F) :=
  (continuous_fRadius hF_comp hF_conv h0).measurable

/-- Supporting functional at a point of positive `F`-radius: if `fRadius F w > 0`, there exists
`v ≠ 0` such that `⟪v, w⟫ = fRadius F w` and `⟪v, u⟫ ≤ 1` for all `u ∈ F`. -/
theorem exists_supporting_of_fRadius_pos {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF_comp : IsCompact F) (hF_conv : Convex ℝ F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : 0 < fRadius F w) :
    ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ ⟪v, w⟫ = fRadius F w ∧ ∀ u ∈ F, ⟪v, u⟫ ≤ 1 := by
  set a := fRadius F w
  let w' : EuclideanSpace ℝ (Fin 2) := a⁻¹ • w
  have hw'_rad : fRadius F w' = 1 := by
    rw [fRadius_smul hF_comp hF_conv h0 (inv_nonneg.mpr hw.le), inv_mul_cancel₀ (ne_of_gt hw)]
  have hw'_mem : w' ∈ F := (fRadius_le_one_iff hF_comp hF_conv h0).mp (le_of_eq hw'_rad)
  have hw'_ne : w' ≠ 0 := by
    intro h0'
    rw [h0', fRadius_zero (interior_subset h0)] at hw'_rad
    exact zero_ne_one hw'_rad
  have hw'_not_int : w' ∉ interior F := by
    intro hint
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w' hint
    let t : ℝ := 1 + δ / (2 * ‖w'‖)
    have hw'_norm : 0 < ‖w'‖ := norm_pos_iff.mpr hw'_ne
    have ht_gt : 1 < t := by
      dsimp only [t]
      have : 0 < δ / (2 * ‖w'‖) := by positivity
      linarith
    have htw'_mem : t • w' ∈ F := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : t • w' - w' = (δ / (2 * ‖w'‖)) • w' := by
        dsimp only [t]
        rw [add_smul, one_smul, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hcalc : δ / (2 * ‖w'‖) * ‖w'‖ = δ / 2 := by field_simp [ne_of_gt hw'_norm]
      rw [hcalc]
      linarith
    have hle := (fRadius_le_one_iff hF_comp hF_conv h0).mpr htw'_mem
    rw [fRadius_smul hF_comp hF_conv h0 (by linarith), hw'_rad, mul_one] at hle
    linarith
  have hw'_front : w' ∈ frontier F := by
    rw [frontier, hF_comp.isClosed.closure_eq]
    exact ⟨hw'_mem, hw'_not_int⟩
  obtain ⟨v₀, hv₀_norm, hv₀_supp⟩ :=
    (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2) hF_conv hF_comp.isClosed
      hw'_mem).mp hw'_front
  obtain ⟨r, hr, hball0⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  have hpos_ip : 0 < ⟪v₀, w'⟫ := by
    have hmem_r : (r / 2) • v₀ ∈ F := by
      apply interior_subset
      apply hball0
      rw [Metric.mem_ball, dist_zero_right, norm_smul, hv₀_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hle := hv₀_supp _ hmem_r
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hv₀_norm] at hle
    linarith
  set c := ⟪v₀, w'⟫
  refine ⟨c⁻¹ • v₀, ?_, ?_, ?_⟩
  · intro hzero
    have hv₀0 : v₀ = 0 := (smul_eq_zero.mp hzero).resolve_left (inv_ne_zero (ne_of_gt hpos_ip))
    rw [hv₀0, norm_zero] at hv₀_norm
    exact zero_ne_one hv₀_norm
  · have hw_eq : w = a • w' := by
      dsimp only [w']
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hw), one_smul]
    rw [hw_eq, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
    change a * (c⁻¹ * c) = a
    rw [inv_mul_cancel₀ (ne_of_gt hpos_ip), mul_one]
  · intro u hu
    rw [inner_smul_left, RCLike.conj_to_real]
    have hle := hv₀_supp u hu
    calc c⁻¹ * ⟪v₀, u⟫ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos_ip.le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos_ip)

/-- Volume law of `fRadius F`: for a valid floor `F` with `0 ∈ interior F` and `a ≥ 0`,
`volume {w | fRadius F w ≤ a} = ENNReal.ofReal (a ^ 2)`. -/
theorem volume_fRadius_le {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsValidFloor (d := 3) (by decide) F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F) {a : ℝ} (ha : 0 ≤ a) :
    volume {w : EuclideanSpace ℝ (Fin 2) | fRadius F w ≤ a} = ENNReal.ofReal (a ^ 2) := by
  obtain ⟨hF_comp, hF_conv, hF_vol⟩ := (isValidFloor_def _ _).mp hF
  have heq : {w : EuclideanSpace ℝ (Fin 2) | fRadius F w ≤ a} = a • F := by
    ext w
    exact (mem_smul_iff_fRadius_le hF_comp hF_conv h0 ha).symm
  rw [heq, Measure.addHaar_smul, hF_vol, mul_one]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [hfin, abs_of_nonneg (sq_nonneg a)]

/-! ### Decreasing concave 2D chains and Lemma `lem:boundsg` -/

/-- A family of 2D points `(a_i, h_i)` forms a valid decreasing concave chain anchored at `(1, 0)`
if after sorting by strictly increasing height `h`, the radii `a` are strictly decreasing in
`(0, 1)` and the slopes `(a_{i-1} - a_i) / (h_i - h_{i-1})` (with `(a_{-1}, h_{-1}) = (1, 0)`) are
strictly increasing. This matches the proof of Lemma `lem:boundsg` (`arkiv_version.tex:902`) and
the recursive colored zone of Figure `calc1` (`arkiv_version.tex:939-948`). -/
def IsValid2DChain {n : ℕ} (p : Fin n → ℝ × ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    (∀ i, 0 < (p (σ i)).1 ∧ (p (σ i)).1 < 1 ∧ 0 < (p (σ i)).2) ∧
    StrictMono (fun i => (p (σ i)).2) ∧
    (∀ i j : Fin n, i < j → (p (σ j)).1 < (p (σ i)).1) ∧
    (∀ (i : Fin n) (hi : i.1 + 1 < n),
      let prev_a : ℝ := if i.1 = 0 then 1 else (p (σ ⟨i.1 - 1, by omega⟩)).1
      let prev_h : ℝ := if i.1 = 0 then 0 else (p (σ ⟨i.1 - 1, by omega⟩)).2
      (prev_a - (p (σ i)).1) * ((p (σ ⟨i.1 + 1, hi⟩)).2 - (p (σ i)).2) <
        ((p (σ i)).1 - (p (σ ⟨i.1 + 1, hi⟩)).1) * ((p (σ i)).2 - prev_h))

theorem isValid2DChain_def {n : ℕ} (p : Fin n → ℝ × ℝ) :
    IsValid2DChain p ↔
      ∃ σ : Equiv.Perm (Fin n),
        (∀ i, 0 < (p (σ i)).1 ∧ (p (σ i)).1 < 1 ∧ 0 < (p (σ i)).2) ∧
        StrictMono (fun i => (p (σ i)).2) ∧
        (∀ i j : Fin n, i < j → (p (σ j)).1 < (p (σ i)).1) ∧
        (∀ (i : Fin n) (hi : i.1 + 1 < n),
          let prev_a : ℝ := if i.1 = 0 then 1 else (p (σ ⟨i.1 - 1, by omega⟩)).1
          let prev_h : ℝ := if i.1 = 0 then 0 else (p (σ ⟨i.1 - 1, by omega⟩)).2
          (prev_a - (p (σ i)).1) * ((p (σ ⟨i.1 + 1, hi⟩)).2 - (p (σ i)).2) <
            ((p (σ i)).1 - (p (σ ⟨i.1 + 1, hi⟩)).1) * ((p (σ i)).2 - prev_h)) := by
  rfl

/-- `IsValid2DChain` is an open (hence Borel measurable) condition on `Fin n → ℝ × ℝ`. -/
theorem isOpen_isValid2DChain (n : ℕ) :
    IsOpen {p : Fin n → ℝ × ℝ | IsValid2DChain p} := by
  have heq : {p : Fin n → ℝ × ℝ | IsValid2DChain p} =
      ⋃ σ : Equiv.Perm (Fin n),
        (⋂ i : Fin n, {p | 0 < (p (σ i)).1} ∩ {p | (p (σ i)).1 < 1} ∩
          {p | 0 < (p (σ i)).2}) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
          {p | (p (σ i)).2 < (p (σ j)).2} ∩ {p | (p (σ j)).1 < (p (σ i)).1}) ∩
        (⋂ i : Fin n, ⋂ hi : i.1 + 1 < n,
          {p | (let prev_a : ℝ := if i.1 = 0 then 1 else (p (σ ⟨i.1 - 1, by omega⟩)).1
                let prev_h : ℝ := if i.1 = 0 then 0 else (p (σ ⟨i.1 - 1, by omega⟩)).2
                (prev_a - (p (σ i)).1) * ((p (σ ⟨i.1 + 1, hi⟩)).2 - (p (σ i)).2) <
                  ((p (σ i)).1 - (p (σ ⟨i.1 + 1, hi⟩)).1) * ((p (σ i)).2 - prev_h))}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      isValid2DChain_def, StrictMono]
    constructor
    · rintro ⟨σ, h1, h2, h3, h4⟩
      exact ⟨σ, ⟨⟨fun i => ⟨⟨(h1 i).1, (h1 i).2.1⟩, (h1 i).2.2⟩,
        fun i j hij => ⟨h2 hij, h3 i j hij⟩⟩, h4⟩⟩
    · rintro ⟨σ, ⟨⟨h1, h23⟩, h4⟩⟩
      exact ⟨σ, fun i => ⟨(h1 i).1.1, (h1 i).1.2, (h1 i).2⟩,
        fun i j hij => (h23 i j hij).1, fun i j hij => (h23 i j hij).2, h4⟩
  rw [heq]
  refine isOpen_iUnion fun σ => IsOpen.inter (IsOpen.inter ?_ ?_) ?_
  · refine isOpen_iInter_of_finite fun i => IsOpen.inter (IsOpen.inter ?_ ?_) ?_
    · exact isOpen_lt continuous_const (continuous_fst.comp (continuous_apply (σ i)))
    · exact isOpen_lt (continuous_fst.comp (continuous_apply (σ i))) continuous_const
    · exact isOpen_lt continuous_const (continuous_snd.comp (continuous_apply (σ i)))
  · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => IsOpen.inter ?_ ?_
    · exact isOpen_lt (continuous_snd.comp (continuous_apply (σ i)))
        (continuous_snd.comp (continuous_apply (σ j)))
    · exact isOpen_lt (continuous_fst.comp (continuous_apply (σ j)))
        (continuous_fst.comp (continuous_apply (σ i)))
  · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun hi => ?_
    by_cases h0 : i.1 = 0
    · simp only [ite_eq_left h0]
      exact isOpen_lt
        ((continuous_const.sub (continuous_fst.comp (continuous_apply (σ i)))).mul
          ((continuous_snd.comp (continuous_apply (σ ⟨i.1 + 1, hi⟩))).sub
            (continuous_snd.comp (continuous_apply (σ i)))))
        (((continuous_fst.comp (continuous_apply (σ i))).sub
          (continuous_fst.comp (continuous_apply (σ ⟨i.1 + 1, hi⟩)))).mul
          ((continuous_snd.comp (continuous_apply (σ i))).sub continuous_const))
    · simp only [ite_eq_right h0]
      exact isOpen_lt
        (((continuous_fst.comp (continuous_apply (σ ⟨i.1 - 1, by omega⟩))).sub
          (continuous_fst.comp (continuous_apply (σ i)))).mul
          ((continuous_snd.comp (continuous_apply (σ ⟨i.1 + 1, hi⟩))).sub
            (continuous_snd.comp (continuous_apply (σ i)))))
        (((continuous_fst.comp (continuous_apply (σ i))).sub
          (continuous_fst.comp (continuous_apply (σ ⟨i.1 + 1, hi⟩)))).mul
          ((continuous_snd.comp (continuous_apply (σ i))).sub
            (continuous_snd.comp (continuous_apply (σ ⟨i.1 - 1, by omega⟩)))))

theorem measurableSet_isValid2DChain (n : ℕ) :
    MeasurableSet {p : Fin n → ℝ × ℝ | IsValid2DChain p} :=
  (isOpen_isValid2DChain n).measurableSet

/-- Repaired Lemma `lem:boundsg` (`arkiv_version.tex:896-906`): if the `(F-radius, height)` pairs
of points `z_1, ..., z_n` form a decreasing concave 2D chain anchored at `(1, 0)`, then the
3D points `z_1, ..., z_n` are in convex position together with the floor `F × {0}`. -/
theorem lem_boundsg_repaired {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsValidFloor (d := 3) (by decide) F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F)
    {z : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hchain : IsValid2DChain (fun i =>
      (fRadius F (initCoords (by decide) (z i)), lastCoord (by decide) (z i)))) :
    InConvexPositionWithFloor (embedFloor (by decide) '' F) z := by
  obtain ⟨hF_comp, hF_conv, _⟩ := (isValidFloor_def _ _).mp hF
  rcases hchain with ⟨σ, hbounds, hHmono, hAanti, hslope⟩
  let A : Fin (n + 1) → ℝ := Fin.cases 1 (fun i => fRadius F (initCoords (by decide) (z (σ i))))
  let H : Fin (n + 1) → ℝ := Fin.cases 0 (fun i => lastCoord (by decide) (z (σ i)))
  have hH_strict : StrictMono H := by
    intro r s hrs
    cases r using Fin.cases with
    | zero =>
      cases s using Fin.cases with
      | zero => exact (lt_irrefl _ hrs).elim
      | succ j => exact (hbounds j).2.2
    | succ i =>
      cases s using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hrs).elim
      | succ j => exact hHmono (Fin.succ_lt_succ_iff.mp hrs)
  have hA_strict : ∀ r s : Fin (n + 1), r < s → A s < A r := by
    intro r s hrs
    cases r using Fin.cases with
    | zero =>
      cases s using Fin.cases with
      | zero => exact (lt_irrefl _ hrs).elim
      | succ j => exact (hbounds j).2.1
    | succ i =>
      cases s using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hrs).elim
      | succ j => exact hAanti i j (Fin.succ_lt_succ_iff.mp hrs)
  let s : Fin n → ℝ := fun i =>
    (A i.castSucc - A i.succ) / (H i.succ - H i.castSucc)
  have hs_step : ∀ (i : Fin n) (hi : i.1 + 1 < n), s i < s ⟨i.1 + 1, hi⟩ := by
    intro i hi
    dsimp only [s]
    have hd1 : 0 < H i.succ - H i.castSucc := sub_pos.mpr (hH_strict i.castSucc_lt_succ)
    have hd2 : 0 < H (Fin.succ ⟨i.1 + 1, hi⟩) - H (Fin.castSucc ⟨i.1 + 1, hi⟩) :=
      sub_pos.mpr (hH_strict (Fin.castSucc_lt_succ (i := ⟨i.1 + 1, hi⟩)))
    rw [div_lt_div_iff₀ hd1 hd2]
    have hsl := hslope i hi
    have hmidA : A (Fin.castSucc ⟨i.1 + 1, hi⟩) = A i.succ := congrArg A (Fin.ext rfl)
    have hmidH : H (Fin.castSucc ⟨i.1 + 1, hi⟩) = H i.succ := congrArg H (Fin.ext rfl)
    rw [hmidA, hmidH]
    by_cases hi0 : i.1 = 0
    · have hA0 : A i.castSucc = 1 := by
        have : i.castSucc = 0 := Fin.ext (by simp [hi0])
        rw [this]; rfl
      have hH0 : H i.castSucc = 0 := by
        have : i.castSucc = 0 := Fin.ext (by simp [hi0])
        rw [this]; rfl
      rw [hA0, hH0]
      simpa only [ite_eq_left hi0, A, H, Fin.cases_succ] using hsl
    · have hcastA : A i.castSucc =
          fRadius F (initCoords (by decide) (z (σ ⟨i.1 - 1, by omega⟩))) := by
        have : i.castSucc = Fin.succ ⟨i.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [this]; rfl
      have hcastH : H i.castSucc = lastCoord (by decide) (z (σ ⟨i.1 - 1, by omega⟩)) := by
        have : i.castSucc = Fin.succ ⟨i.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [this]; rfl
      rw [hcastA, hcastH]
      simpa only [ite_eq_right hi0, A, H, Fin.cases_succ] using hsl
  have hs_mono : StrictMono s := by
    cases n with
    | zero => intro i; exact i.elim0
    | succ m =>
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      simpa [Fin.castSucc, Fin.succ] using hs_step i.castSucc (Nat.add_lt_add_right i.2 1)
  rw [inConvexPositionWithFloor_def]
  intro k
  set i : Fin n := σ.symm k
  have hk_eq : k = σ i := (σ.apply_symm_apply k).symm
  rw [hk_eq]
  have hC_comp : IsCompact (Set.range z ∪ embedFloor (by decide) '' F) :=
    (isCompact_range continuous_of_discreteTopology).union (hF_comp.image (continuous_embedFloor _))
  have hC_closed : IsClosed (convexHull ℝ (Set.range z ∪ embedFloor (by decide) '' F)) :=
    (isCompact_convexHull_of_isCompact hC_comp).isClosed
  have hmem : z (σ i) ∈ convexHull ℝ (Set.range z ∪ embedFloor (by decide) '' F) :=
    subset_convexHull ℝ _ (Or.inl ⟨σ i, rfl⟩)
  rw [mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 3) (convex_convexHull ℝ _)
    hC_closed hmem]
  have hai_pos : 0 < fRadius F (initCoords (by decide) (z (σ i))) := (hbounds i).1
  obtain ⟨v, hv_ne, hvw, hvF⟩ := exists_supporting_of_fRadius_pos hF_comp hF_conv h0 hai_pos
  set β : ℝ := s i
  let V : EuclideanSpace ℝ (Fin 3) := appendCoord (by decide) v β
  have hV_ne : V ≠ 0 := by
    intro hV0
    have := congrArg (initCoords (by decide)) hV0
    simp only [V, initCoords_appendCoord] at this
    apply hv_ne
    ext j
    have hj := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x j) this
    simpa only [initCoords_apply, PiLp.zero_apply] using hj
  have hV_inner : ∀ y : EuclideanSpace ℝ (Fin 3),
      ⟪V, y⟫ = ⟪v, initCoords (by decide) y⟫ + β * lastCoord (by decide) y := by
    intro y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two, star_trivial, V, appendCoord3_zero, appendCoord3_one, appendCoord3_two,
      initCoords_apply, lastCoord_apply]
    change y 0 * v 0 + y 1 * v 1 + y 2 * β = y 0 * v 0 + y 1 * v 1 + β * y 2
    ring
  have hf_max : ∀ m : Fin (n + 1), A m + β * H m ≤ A i.succ + β * H i.succ := by
    let f : Fin (n + 1) → ℝ := fun m => A m + β * H m
    have hstep_le : ∀ (m : Fin n), m ≤ i → f m.castSucc ≤ f m.succ := by
      intro m hmi
      dsimp only [f]
      have hsm : s m ≤ β := hs_mono.monotone hmi
      have hd : 0 < H m.succ - H m.castSucc := sub_pos.mpr (hH_strict m.castSucc_lt_succ)
      have hmul : A m.castSucc - A m.succ ≤ β * (H m.succ - H m.castSucc) :=
        (div_le_iff₀ hd).mp hsm
      linarith
    have hstep_ge : ∀ (m : Fin n), i ≤ m → f m.succ ≤ f m.castSucc := by
      intro m him
      dsimp only [f]
      have hsm : β ≤ s m := hs_mono.monotone him
      have hd : 0 < H m.succ - H m.castSucc := sub_pos.mpr (hH_strict m.castSucc_lt_succ)
      have hmul : β * (H m.succ - H m.castSucc) ≤ A m.castSucc - A m.succ :=
        (le_div_iff₀ hd).mp hsm
      linarith
    have hle_left : ∀ (d : ℕ) (m : Fin (n + 1)), m.1 + d = i.1 + 1 → f m ≤ f i.succ := by
      intro d
      induction d with
      | zero =>
        intro m hm
        have hmeq : m = i.succ := Fin.ext (by simp; omega)
        rw [hmeq]
      | succ d ih =>
        intro m hm
        have hm_lt : m.1 < n := by omega
        have hmi : (⟨m.1, hm_lt⟩ : Fin n) ≤ i := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
        have h1 : f m ≤ f (Fin.succ ⟨m.1, hm_lt⟩) := by
          simpa [Fin.castSucc] using hstep_le ⟨m.1, hm_lt⟩ hmi
        have h2 : f (Fin.succ ⟨m.1, hm_lt⟩) ≤ f i.succ := ih _ (by simp; omega)
        exact le_trans h1 h2
    have hle_right : ∀ (d : ℕ) (m : Fin (n + 1)), i.1 + 1 + d = m.1 → f m ≤ f i.succ := by
      intro d
      induction d with
      | zero =>
        intro m hm
        have hmeq : m = i.succ := Fin.ext (by simp; omega)
        rw [hmeq]
      | succ d ih =>
        intro m hm
        have hpred : m.1 - 1 < n := by omega
        have him : i ≤ (⟨m.1 - 1, hpred⟩ : Fin n) := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
        have h1 : f m ≤ f (Fin.castSucc ⟨m.1 - 1, hpred⟩) := by
          have hsucc_eq : (⟨m.1 - 1, hpred⟩ : Fin n).succ = m := Fin.ext (by simp; omega)
          have h := hstep_ge ⟨m.1 - 1, hpred⟩ him
          rw [hsucc_eq] at h
          exact h
        have h2 : f (Fin.castSucc ⟨m.1 - 1, hpred⟩) ≤ f i.succ := ih _ (by simp; omega)
        exact le_trans h1 h2
    intro m
    by_cases hm : m.1 ≤ i.1 + 1
    · exact hle_left (i.1 + 1 - m.1) m (by omega)
    · exact hle_right (m.1 - (i.1 + 1)) m (by omega)
  have hv_le_rad : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪v, w⟫ ≤ fRadius F w := by
    intro w
    rcases mem_fRadius_smul hF_comp h0 w with ⟨u, huF, huw⟩
    dsimp only at huw
    conv_lhs => rw [← huw]
    rw [inner_smul_right]
    calc fRadius F w * ⟪v, u⟫ ≤ fRadius F w * 1 :=
          mul_le_mul_of_nonneg_left (hvF u huF) (fRadius_nonneg F w)
      _ = fRadius F w := mul_one _
  have hV_supp : ∀ y ∈ Set.range z ∪ embedFloor (by decide) '' F, ⟪V, y⟫ ≤ ⟪V, z (σ i)⟫ := by
    have hVi : ⟪V, z (σ i)⟫ = A i.succ + β * H i.succ := by
      rw [hV_inner, hvw]
      rfl
    rw [hVi]
    rintro y (⟨j, rfl⟩ | ⟨u, huF, rfl⟩)
    · rw [hV_inner]
      have hj : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
      rw [hj]
      calc ⟪v, initCoords (by decide) (z (σ (σ.symm j)))⟫ +
              β * lastCoord (by decide) (z (σ (σ.symm j)))
          ≤ A (σ.symm j).succ + β * H (σ.symm j).succ := add_le_add (hv_le_rad _) le_rfl
        _ ≤ A i.succ + β * H i.succ := hf_max (σ.symm j).succ
    · rw [hV_inner, initCoords_embedFloor, lastCoord_embedFloor, mul_zero, add_zero]
      calc ⟪v, u⟫ ≤ 1 := hvF u huF
        _ = A 0 + β * H 0 := by simp [A, H]
        _ ≤ A i.succ + β * H i.succ := hf_max 0
  have hconv_half : Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | ⟪V, y⟫ ≤ ⟪V, z (σ i)⟫} := by
    intro a ha b hb s' t' hs' ht' hst
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc s' * ⟪V, a⟫ + t' * ⟪V, b⟫
        ≤ s' * ⟪V, z (σ i)⟫ + t' * ⟪V, z (σ i)⟫ :=
          add_le_add (mul_le_mul_of_nonneg_left ha hs') (mul_le_mul_of_nonneg_left hb ht')
      _ = (s' + t') * ⟪V, z (σ i)⟫ := by ring
      _ = ⟪V, z (σ i)⟫ := by rw [hst, one_mul]
  refine ⟨‖V‖⁻¹ • V, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hV_ne)], ?_⟩
  intro y hy
  have hle : ⟪V, y⟫ ≤ ⟪V, z (σ i)⟫ :=
    convexHull_min (fun x hx => hV_supp x hx) hconv_half hy
  simp only [inner_smul_left, RCLike.conj_to_real]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (norm_nonneg V))

/-! ### Counterexample to the literal statement of Lemma `lem:boundsg` -/

/-- Literal 2D convex position of `(1, 0)` together with `p 0, ..., p (n-1)` in `ℝ^2`
(each point lies on the frontier of their 2D convex hull). -/
def In2DConvexPositionWithBase {n : ℕ} (p : Fin n → ℝ × ℝ) : Prop :=
  let pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) :=
    Fin.cons (WithLp.toLp 2 ![(1 : ℝ), 0]) (fun i => WithLp.toLp 2 ![(p i).1, (p i).2])
  ∀ k : Fin (n + 1), pts k ∈ frontier (convexHull ℝ (Set.range pts))

theorem in2DConvexPositionWithBase_def {n : ℕ} (p : Fin n → ℝ × ℝ) :
    In2DConvexPositionWithBase p ↔
      let pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) :=
        Fin.cons (WithLp.toLp 2 ![(1 : ℝ), 0]) (fun i => WithLp.toLp 2 ![(p i).1, (p i).2])
      ∀ k : Fin (n + 1), pts k ∈ frontier (convexHull ℝ (Set.range pts)) := by
  rfl

/-- The centered unit square floor `[-1/2, 1/2]^2 ⊆ ℝ^2`. -/
def unitSquareFloor : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ w 1 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}

theorem mem_unitSquareFloor_iff (w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ unitSquareFloor ↔
      w 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ w 1 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  rfl

theorem isValidFloor_unitSquareFloor :
    IsValidFloor (d := 3) (by decide) unitSquareFloor := by
  rw [isValidFloor_def]
  have heq : unitSquareFloor =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
        Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext w
    simp only [unitSquareFloor, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi,
      Fin.forall_fin_two]
  refine ⟨?_, ?_, ?_⟩
  · have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have himg : unitSquareFloor =
        (@WithLp.toLp 2 (Fin 2 → ℝ)) ''
          Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
      ext w
      rw [heq]
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hw; exact ⟨WithLp.ofLp w, hw, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [himg]
    exact hcomp.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))
  · intro u hu v hv s t hs ht hst
    rw [mem_unitSquareFloor_iff] at hu hv ⊢
    simp only [Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rw [heq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, Fin.prod_univ_two]
    norm_num

theorem zero_mem_interior_unitSquareFloor :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior unitSquareFloor := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 2, by norm_num, fun w hw => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hw
  simp only [mem_unitSquareFloor_iff, Set.mem_Icc]
  have h0 : |w 0| ≤ ‖w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (0 : Fin 2)
  have h1 : |w 1| ≤ ‖w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (1 : Fin 2)
  constructor <;> constructor <;>
    linarith [abs_le.mp (le_trans h0 hw.le), abs_le.mp (le_trans h1 hw.le)]

/-- Closed-form `F`-radius for the unit square `[-1/2, 1/2]^2`:
`fRadius unitSquareFloor w = 2 * max |w 0| |w 1|`. -/
theorem fRadius_unitSquareFloor (w : EuclideanSpace ℝ (Fin 2)) :
    fRadius unitSquareFloor w = 2 * max |w 0| |w 1| := by
  obtain ⟨hcomp, hconv, _⟩ := (isValidFloor_def _ _).mp isValidFloor_unitSquareFloor
  have hnonneg : 0 ≤ 2 * max |w 0| |w 1| := by positivity
  apply le_antisymm
  · rw [← mem_smul_iff_fRadius_le hcomp hconv zero_mem_interior_unitSquareFloor hnonneg]
    set a := 2 * max |w 0| |w 1|
    by_cases ha : a = 0
    · have hw0 : w 0 = 0 := by
        have : max |w 0| |w 1| = 0 := by linarith
        exact abs_nonpos_iff.mp (le_trans (le_max_left _ _) (le_of_eq this))
      have hw1 : w 1 = 0 := by
        have : max |w 0| |w 1| = 0 := by linarith
        exact abs_nonpos_iff.mp (le_trans (le_max_right _ _) (le_of_eq this))
      refine ⟨0, interior_subset zero_mem_interior_unitSquareFloor, ?_⟩
      ext i; fin_cases i <;> simp [hw0, hw1]
    · have ha_pos : 0 < a := lt_of_le_of_ne hnonneg (Ne.symm ha)
      refine ⟨a⁻¹ • w, ?_, by simp [smul_smul, mul_inv_cancel₀ (ne_of_gt ha_pos)]⟩
      simp only [mem_unitSquareFloor_iff, Set.mem_Icc, PiLp.smul_apply, smul_eq_mul]
      have h0 : |w 0| ≤ a / 2 := by dsimp only [a]; linarith [le_max_left |w 0| |w 1|]
      have h1 : |w 1| ≤ a / 2 := by dsimp only [a]; linarith [le_max_right |w 0| |w 1|]
      have h0' : |a⁻¹ * w 0| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
        calc a⁻¹ * |w 0| ≤ a⁻¹ * (a / 2) := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr ha_pos.le)
          _ = 1 / 2 := by field_simp [ne_of_gt ha_pos]
      have h1' : |a⁻¹ * w 1| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
        calc a⁻¹ * |w 1| ≤ a⁻¹ * (a / 2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha_pos.le)
          _ = 1 / 2 := by field_simp [ne_of_gt ha_pos]
      exact ⟨abs_le.mp h0', abs_le.mp h1'⟩
  · rcases mem_fRadius_smul hcomp zero_mem_interior_unitSquareFloor w with ⟨u, hu, huw⟩
    simp only [mem_unitSquareFloor_iff, Set.mem_Icc] at hu
    have hr : 0 ≤ fRadius unitSquareFloor w := fRadius_nonneg _ _
    have hw0 : |w 0| ≤ fRadius unitSquareFloor w / 2 := by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) huw
      simp only [PiLp.smul_apply, smul_eq_mul] at h
      rw [← h, abs_mul, abs_of_nonneg hr]
      have hu0 : |u 0| ≤ 1 / 2 := abs_le.mpr hu.1
      nlinarith
    have hw1 : |w 1| ≤ fRadius unitSquareFloor w / 2 := by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) huw
      simp only [PiLp.smul_apply, smul_eq_mul] at h
      rw [← h, abs_mul, abs_of_nonneg hr]
      have hu1 : |u 1| ≤ 1 / 2 := abs_le.mpr hu.2
      nlinarith
    have hmax : max |w 0| |w 1| ≤ fRadius unitSquareFloor w / 2 := max_le hw0 hw1
    linarith

/-- First counterexample point `z₀ = (1/40, 0, 1/2)` for the literal statement of Lemma
`lem:boundsg`. -/
noncomputable def counterexampleZ0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(1 / 40 : ℝ), 0, 1 / 2]

/-- Second counterexample point `z₁ = (3/10, 0, 1)` for the literal statement of Lemma
`lem:boundsg`. -/
noncomputable def counterexampleZ1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(3 / 10 : ℝ), 0, 1]

theorem counterexampleZ0_def :
    counterexampleZ0 = WithLp.toLp 2 ![(1 / 40 : ℝ), 0, 1 / 2] := by rfl

theorem counterexampleZ1_def :
    counterexampleZ1 = WithLp.toLp 2 ![(3 / 10 : ℝ), 0, 1] := by rfl

/-- Counterexample to the literal statement of Lemma `lem:boundsg` (`arkiv_version.tex:896-898`):
for the unit square floor `F = [-1/2, 1/2]^2`, the points `z₀ = (1/40, 0, 1/2)` and
`z₁ = (3/10, 0, 1)` lie in `F × [0, 3]` with `0 ≤ π_3(z₀) ≤ π_3(z₁)` and their 2D images
`(1, 0), (a(z₀), 1/2), (a(z₁), 1)` are in convex position in `[0, 1] × [0, 3]`, yet
`z₀, z₁` are NOT in convex position with the floor `F × {0}` because `z₀` lies in the interior
of `CH({z₁} ∪ F × {0})`. -/
theorem counterexample_lem_boundsg_literal :
    IsValidFloor (d := 3) (by decide) unitSquareFloor ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior unitSquareFloor ∧
    (∀ i : Fin 2, initCoords (by decide) (![counterexampleZ0, counterexampleZ1] i) ∈
      unitSquareFloor ∧
      0 ≤ lastCoord (by decide) (![counterexampleZ0, counterexampleZ1] i) ∧
      lastCoord (by decide) (![counterexampleZ0, counterexampleZ1] i) ≤ 3) ∧
    lastCoord (by decide) counterexampleZ0 ≤ lastCoord (by decide) counterexampleZ1 ∧
    In2DConvexPositionWithBase (fun i : Fin 2 =>
      (fRadius unitSquareFloor (initCoords (by decide) (![counterexampleZ0, counterexampleZ1] i)),
        lastCoord (by decide) (![counterexampleZ0, counterexampleZ1] i))) ∧
    ¬ InConvexPositionWithFloor (embedFloor (by decide) '' unitSquareFloor)
      ![counterexampleZ0, counterexampleZ1] := by
  have hz0_rad : fRadius unitSquareFloor (initCoords (by decide) counterexampleZ0) = 1 / 20 := by
    rw [fRadius_unitSquareFloor]
    simp only [initCoords_apply, counterexampleZ0]
    norm_num
  have hz1_rad : fRadius unitSquareFloor (initCoords (by decide) counterexampleZ1) = 3 / 5 := by
    rw [fRadius_unitSquareFloor]
    simp only [initCoords_apply, counterexampleZ1]
    norm_num
  refine ⟨isValidFloor_unitSquareFloor, zero_mem_interior_unitSquareFloor, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change initCoords (by decide) counterexampleZ0 ∈ unitSquareFloor ∧
        0 ≤ lastCoord (by decide) counterexampleZ0 ∧ lastCoord (by decide) counterexampleZ0 ≤ 3
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_unitSquareFloor_iff]
        simp only [Set.mem_Icc, initCoords_apply, counterexampleZ0]
        norm_num
      · simp only [lastCoord_apply, counterexampleZ0]; norm_num
      · simp only [lastCoord_apply, counterexampleZ0]; norm_num
    · change initCoords (by decide) counterexampleZ1 ∈ unitSquareFloor ∧
        0 ≤ lastCoord (by decide) counterexampleZ1 ∧ lastCoord (by decide) counterexampleZ1 ≤ 3
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_unitSquareFloor_iff]
        simp only [Set.mem_Icc, initCoords_apply, counterexampleZ1]
        norm_num
      · simp only [lastCoord_apply, counterexampleZ1]; norm_num
      · simp only [lastCoord_apply, counterexampleZ1]; norm_num
  · simp only [lastCoord_apply, counterexampleZ0, counterexampleZ1]
    norm_num
  · rw [in2DConvexPositionWithBase_def]
    dsimp only
    intro k
    set pts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      Fin.cons (WithLp.toLp 2 ![(1 : ℝ), 0])
        (fun i : Fin 2 => WithLp.toLp 2
          ![fRadius unitSquareFloor
              (initCoords (by decide) (![counterexampleZ0, counterexampleZ1] i)),
            lastCoord (by decide) (![counterexampleZ0, counterexampleZ1] i)])
    have hpts_closed : IsClosed (convexHull ℝ (Set.range pts)) :=
      (isCompact_convexHull_of_isCompact (isCompact_range continuous_of_discreteTopology)).isClosed
    have hmem : pts k ∈ convexHull ℝ (Set.range pts) := subset_convexHull ℝ _ ⟨k, rfl⟩
    rw [mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2) (convex_convexHull ℝ _)
      hpts_closed hmem]
    have h_of_nonzero : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
        (∀ j : Fin 3, ⟪v, pts j⟫ ≤ ⟪v, pts k⟫) →
        ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧
          ∀ y ∈ convexHull ℝ (Set.range pts), ⟪u, y⟫ ≤ ⟪u, pts k⟫ := by
      intro v hv hle
      have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | ⟪v, y⟫ ≤ ⟪v, pts k⟫} := by
        intro a ha b hb s t hs ht hst
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc s * ⟪v, a⟫ + t * ⟪v, b⟫ ≤ s * ⟪v, pts k⟫ + t * ⟪v, pts k⟫ :=
              add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
          _ = (s + t) * ⟪v, pts k⟫ := by ring
          _ = ⟪v, pts k⟫ := by rw [hst, one_mul]
      refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)], ?_⟩
      intro y hy
      have hvy : ⟪v, y⟫ ≤ ⟪v, pts k⟫ :=
        convexHull_min (by rintro _ ⟨j, rfl⟩; exact hle j) hconv hy
      simp only [inner_smul_left, RCLike.conj_to_real]
      exact mul_le_mul_of_nonneg_left hvy (inv_nonneg.mpr (norm_nonneg v))
    have hpts0 : pts 0 = WithLp.toLp 2 ![(1 : ℝ), 0] := rfl
    have hpts1 : pts 1 = WithLp.toLp 2 ![(1 / 20 : ℝ), 1 / 2] := by
      ext j; fin_cases j
      · simpa [pts, Fin.cons_succ] using hz0_rad
      · simp [pts, lastCoord_apply, counterexampleZ0]
    have hpts2 : pts 2 = WithLp.toLp 2 ![(3 / 5 : ℝ), 1] := by
      have h2 : pts 2 = WithLp.toLp 2
          ![fRadius unitSquareFloor (initCoords (by decide) counterexampleZ1),
            lastCoord (by decide) counterexampleZ1] := rfl
      rw [h2, hz1_rad]
      ext j
      fin_cases j
      · rfl
      · simp [lastCoord_apply, counterexampleZ1]
    have hinner2 : ∀ (v : EuclideanSpace ℝ (Fin 2)) (x y : ℝ),
        ⟪v, WithLp.toLp 2 ![x, y]⟫ = v 0 * x + v 1 * y := by
      intro v x y
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    fin_cases k
    · apply h_of_nonzero (WithLp.toLp 2 ![(1 : ℝ), 0])
      · intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h; norm_num at this
      · intro j; fin_cases j
        · rfl
        · change ⟪_, pts 1⟫ ≤ ⟪_, pts 0⟫
          rw [hpts1, hpts0, hinner2, hinner2]; norm_num
        · change ⟪_, pts 2⟫ ≤ ⟪_, pts 0⟫
          rw [hpts2, hpts0, hinner2, hinner2]; norm_num
    · apply h_of_nonzero (WithLp.toLp 2 ![(-2 : ℝ), 1])
      · intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h; norm_num at this
      · intro j; fin_cases j
        · change ⟪_, pts 0⟫ ≤ ⟪_, pts 1⟫
          rw [hpts0, hpts1, hinner2, hinner2]; norm_num
        · rfl
        · change ⟪_, pts 2⟫ ≤ ⟪_, pts 1⟫
          rw [hpts2, hpts1, hinner2, hinner2]; norm_num
    · apply h_of_nonzero (WithLp.toLp 2 ![(0 : ℝ), 1])
      · intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h; norm_num at this
      · intro j; fin_cases j
        · change ⟪_, pts 0⟫ ≤ ⟪_, pts 2⟫
          rw [hpts0, hpts2, hinner2, hinner2]; norm_num
        · change ⟪_, pts 1⟫ ≤ ⟪_, pts 2⟫
          rw [hpts1, hpts2, hinner2, hinner2]; norm_num
        · rfl
  · intro hpos
    rw [inConvexPositionWithFloor_def] at hpos
    have hfront : counterexampleZ0 ∈
        frontier (convexHull ℝ (Set.range ![counterexampleZ0, counterexampleZ1] ∪
          embedFloor (by decide) '' unitSquareFloor)) :=
      hpos 0
    have hz0_int : counterexampleZ0 ∈
        interior (convexHull ℝ (Set.range ![counterexampleZ0, counterexampleZ1] ∪
          embedFloor (by decide) '' unitSquareFloor)) := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨1 / 20, by norm_num, fun w hw => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hcoord : ∀ j : Fin 3, |w j - counterexampleZ0 j| < 1 / 20 := fun j =>
        lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - counterexampleZ0) j) hw
      have h0 : |w 0 - 1 / 40| < 1 / 20 := by simpa [counterexampleZ0] using hcoord 0
      have h1 : |w 1| < 1 / 20 := by simpa [counterexampleZ0] using hcoord 1
      have h2 : |w 2 - 1 / 2| < 1 / 20 := by simpa [counterexampleZ0] using hcoord 2
      have ht0 : 0 ≤ w 2 := by linarith [(abs_lt.mp h2).1]
      have ht1 : 0 < 1 - w 2 := by linarith [(abs_lt.mp h2).2]
      let u : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 ![(w 0 - (3 / 10) * w 2) / (1 - w 2), w 1 / (1 - w 2)]
      have hu0 : u 0 = (w 0 - (3 / 10) * w 2) / (1 - w 2) := rfl
      have hu1 : u 1 = w 1 / (1 - w 2) := rfl
      have huF : u ∈ unitSquareFloor := by
        rw [mem_unitSquareFloor_iff, hu0, hu1]
        simp only [Set.mem_Icc]
        have hx1 := (abs_lt.mp h0).1
        have hx2 := (abs_lt.mp h0).2
        have hy1 := (abs_lt.mp h1).1
        have hy2 := (abs_lt.mp h1).2
        have hz1 := (abs_lt.mp h2).1
        have hz2 := (abs_lt.mp h2).2
        constructor
        · constructor
          · rw [le_div_iff₀ ht1]; linarith
          · rw [div_le_iff₀ ht1]; linarith
        · constructor
          · rw [le_div_iff₀ ht1]; linarith
          · rw [div_le_iff₀ ht1]; linarith
      have hw_eq : w = w 2 • counterexampleZ1 + (1 - w 2) • embedFloor (by decide) u := by
        ext j
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        fin_cases j
        · change w 0 = w 2 * counterexampleZ1 0 + (1 - w 2) * embedFloor (by decide : 1 ≤ 3) u 0
          rw [embedFloor3_zero, hu0]
          change w 0 = w 2 * (3 / 10) + (1 - w 2) * ((w 0 - 3 / 10 * w 2) / (1 - w 2))
          field_simp [ne_of_gt ht1]
          ring
        · change w 1 = w 2 * counterexampleZ1 1 + (1 - w 2) * embedFloor (by decide : 1 ≤ 3) u 1
          rw [embedFloor3_one, hu1]
          change w 1 = w 2 * 0 + (1 - w 2) * (w 1 / (1 - w 2))
          field_simp [ne_of_gt ht1]
          ring
        · change w 2 = w 2 * counterexampleZ1 2 + (1 - w 2) * embedFloor (by decide : 1 ≤ 3) u 2
          rw [embedFloor3_two]
          change w 2 = w 2 * 1 + (1 - w 2) * 0
          ring
      rw [hw_eq]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Or.inl ⟨1, rfl⟩))
        (subset_convexHull ℝ _ (Or.inr ⟨u, huF, rfl⟩))
        ht0 ht1.le (by ring)
    exact hfront.2 hz0_int

end

end Papers.arxiv_2411_08456
