module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Slipantschuk, Oscar F. Bandtlow,
   Wolfram Just, "Non-periodic not everywhere dense trajectories in triangular billiards",
   arXiv:2406.17734 (ms_arxiv.tex), https://arxiv.org/abs/2406.17734v1, DOI:
   https://doi.org/10.1090/tran/9239 (Transactions of the American Mathematical Society, 2024).
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Dynamics.Circle.MapLift
public import PaperLib.Dynamics.Surface.IntervalExchange
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2406_17734.CylinderFour
public import Papers.arxiv_2406_17734.CylinderTen
public import Papers.arxiv_2406_17734.PlanarRealization

/-!
# Induced Interval Rotation, Tip Avoidance, and Non-Periodic Non-Dense Trajectories

This module completes the proof of the main results of Julia Slipantschuk, Oscar F. Bandtlow, and
Wolfram Just, *Non-periodic not everywhere dense trajectories in triangular billiards*
(`arXiv:2406.17734`, `ms_arxiv.tex`), synthesizing the length-`10` and length-`4` recurrent
cylinders into the first-return induced interval rotation on the base of the isosceles triangle and
constructing non-periodic Euclidean billiard trajectories that are not everywhere dense.

## Main declarations

* **Tip avoidance along infinite regular orbits**:
  `Papers.arxiv_2406_17734.tipAvoidanceGap`, `Papers.arxiv_2406_17734.tipAvoidanceGap_def`,
  `Papers.arxiv_2406_17734.tipAvoidanceGap_pos`,
  `Papers.arxiv_2406_17734.tip_avoidance_of_isInfiniteRegularOrbit`,
  `Papers.arxiv_2406_17734.exists_tip_avoidance_of_isInfiniteRegularOrbit`.
* **Induced base rotation, IET, and circle-rotation bridges**:
  `Papers.arxiv_2406_17734.inducedBaseMap`, `Papers.arxiv_2406_17734.inducedBaseMap_def`,
  `Papers.arxiv_2406_17734.inducedBaseMap_mem_Ico`,
  `Papers.arxiv_2406_17734.inducedBaseMap_eq_add_of_lt`,
  `Papers.arxiv_2406_17734.inducedBaseMap_eq_add_sub_one_of_le`,
  `Papers.arxiv_2406_17734.inducedBaseMap_iterate`,
  `Papers.arxiv_2406_17734.coe_inducedBaseMap_eq_circleRotation`,
  `Papers.arxiv_2406_17734.inducedBaseIET`,
  `Papers.arxiv_2406_17734.inducedBaseIET_totalLength`,
  `Papers.arxiv_2406_17734.inducedBaseIET_domain`,
  `Papers.arxiv_2406_17734.inducedBaseIET_discontinuities`,
  `Papers.arxiv_2406_17734.inducedBaseIET_apply_eq_inducedBaseMap`,
  `Papers.arxiv_2406_17734.inducedRecurrentBlock`,
  `Papers.arxiv_2406_17734.inducedRecurrentBlock_def`,
  `Papers.arxiv_2406_17734.isRecurrentRegularOrbit_inducedRecurrentBlock`,
  `Papers.arxiv_2406_17734.not_inducedRecurrentBlock_base_inductionAngle`,
  `Papers.arxiv_2406_17734.induced_base_map_theorem`.
* **Non-periodic, not everywhere dense trajectories**:
  `Papers.arxiv_2406_17734.validInducedBaseSet`,
  `Papers.arxiv_2406_17734.validInducedBaseSet_def`,
  `Papers.arxiv_2406_17734.mem_validInducedBaseSet_iff`,
  `Papers.arxiv_2406_17734.inducedBaseMap_mem_validInducedBaseSet`,
  `Papers.arxiv_2406_17734.countable_Ioo_diff_validInducedBaseSet`,
  `Papers.arxiv_2406_17734.countable_Icc_diff_validInducedBaseSet`,
  `Papers.arxiv_2406_17734.volume_Icc_diff_validInducedBaseSet`,
  `Papers.arxiv_2406_17734.nonempty_validInducedBaseSet`,
  `Papers.arxiv_2406_17734.injective_concatRecurrentOrbit`,
  `Papers.arxiv_2406_17734.exists_nonperiodic_not_dense_orbit_at`,
  `Papers.arxiv_2406_17734.exists_nonperiodic_not_dense_orbit`,
  `Papers.arxiv_2406_17734.exists_countable_bad_angles_nonperiodic_not_dense_orbit`,
  `Papers.arxiv_2406_17734.exists_nonperiodic_not_dense_orbit_of_isAlgebraic_irrational`,
  `Papers.arxiv_2406_17734.exists_nonperiodic_not_dense_orbit_canonicalBaseAngle`.

## Source correspondence

* Section 3.5, Lemma 11 (`\label{lem11}`, `ms_arxiv.tex`, lines 787–837):
  `Papers.arxiv_2406_17734.tipAvoidanceGap`, `Papers.arxiv_2406_17734.tipAvoidanceGap_pos`,
  `Papers.arxiv_2406_17734.tip_avoidance_of_isInfiniteRegularOrbit`,
  `Papers.arxiv_2406_17734.exists_tip_avoidance_of_isInfiniteRegularOrbit`.
* Section 1, Theorem 1 (`\label{thrm1}`, `ms_arxiv.tex`, lines 124–138, 781–782):
  `Papers.arxiv_2406_17734.inducedBaseMap`, `Papers.arxiv_2406_17734.inducedBaseIET`,
  `Papers.arxiv_2406_17734.coe_inducedBaseMap_eq_circleRotation`,
  `Papers.arxiv_2406_17734.inducedRecurrentBlock`,
  `Papers.arxiv_2406_17734.induced_base_map_theorem`,
  `Papers.arxiv_2406_17734.exists_countable_bad_angles_nonperiodic_not_dense_orbit`.
* Section 1, Corollary 1 (`\label{coro1}`, `ms_arxiv.tex`, lines 139–144, 839–866):
  `Papers.arxiv_2406_17734.validInducedBaseSet`,
  `Papers.arxiv_2406_17734.countable_Icc_diff_validInducedBaseSet`,
  `Papers.arxiv_2406_17734.volume_Icc_diff_validInducedBaseSet`,
  `Papers.arxiv_2406_17734.exists_nonperiodic_not_dense_orbit`,
  `Papers.arxiv_2406_17734.exists_nonperiodic_not_dense_orbit_of_isAlgebraic_irrational`,
  `Papers.arxiv_2406_17734.exists_nonperiodic_not_dense_orbit_canonicalBaseAngle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_17734

open Set Real

private lemma wide_Ioo_of_mem {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    α ∈ Ioo (π / 4) (3 * π / 10) :=
  ⟨criticalBaseAngle_mem_wide_Ioo.1.trans hα.1, hα.2⟩

private lemma pos_of_mem {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) : 0 < α := by
  have hw := wide_Ioo_of_mem hα
  linarith [hw.1, Real.pi_pos]

private lemma lt_pi_div_two_of_mem {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    α < π / 2 := by
  have hw := wide_Ioo_of_mem hα
  linarith [hw.2, Real.pi_pos]

private lemma isEuclidean_isosceles_of_mem {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    IsEuclideanTriBilliard (isoscelesBilliardGeom α) :=
  isEuclideanTriBilliard_isoscelesBilliardGeom (pos_of_mem hα) (lt_pi_div_two_of_mem hα)

/-! ### Tip avoidance along infinite regular orbits -/

section TipAvoidance

/-- Uniform tip-avoidance margin `ε > 0` along the two legs (`k = 2, 3`) of the isosceles table
for orbits initiated on the base at outgoing angle `φ_*(α)`. -/
noncomputable def tipAvoidanceGap (α : ℝ) : ℝ :=
  min ((isoscelesBilliardGeom α).sideLen 2 -
        Real.sin (shortAngleSeq α 2) / Real.sin (shortAngleSeq α 1))
    (min ((isoscelesBilliardGeom α).sideLen 2 -
          Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1))
      (min ((isoscelesBilliardGeom α).sideLen 2 -
            Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2))
        ((isoscelesBilliardGeom α).sideLen 2 -
          Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4))))

/-- Definitional unfolding of `Papers.arxiv_2406_17734.tipAvoidanceGap`. -/
theorem tipAvoidanceGap_def (α : ℝ) :
    tipAvoidanceGap α =
      min ((isoscelesBilliardGeom α).sideLen 2 -
            Real.sin (shortAngleSeq α 2) / Real.sin (shortAngleSeq α 1))
        (min ((isoscelesBilliardGeom α).sideLen 2 -
              Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1))
          (min ((isoscelesBilliardGeom α).sideLen 2 -
                Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2))
            ((isoscelesBilliardGeom α).sideLen 2 -
              Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4)))) := rfl

/-- Positivity of `tipAvoidanceGap α` for `α ∈ (α_*, 3π/10)`. -/
theorem tipAvoidanceGap_pos {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    0 < tipAvoidanceGap α := by
  have hshort := sin_shortAngleSeq_two_div_one_lt_sideLen_two hα
  have hten := cylinderTenOrbit_maxLeg_lt_sideLen hα
  have h1 : Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1) <
      (isoscelesBilliardGeom α).sideLen 2 :=
    lt_of_le_of_lt (le_max_left _ _) hten
  have h2 : Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2) <
      (isoscelesBilliardGeom α).sideLen 2 :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hten
  have h3 : Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4) <
      (isoscelesBilliardGeom α).sideLen 2 :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hten
  rw [tipAvoidanceGap_def]
  exact lt_min (sub_pos.mpr hshort)
    (lt_min (sub_pos.mpr h1) (lt_min (sub_pos.mpr h2) (sub_pos.mpr h3)))

private lemma short_ratio_le_sideLen_sub_tipAvoidanceGap (α : ℝ) :
    Real.sin (shortAngleSeq α 2) / Real.sin (shortAngleSeq α 1) ≤
      (isoscelesBilliardGeom α).sideLen 2 - tipAvoidanceGap α := by
  have hle : tipAvoidanceGap α ≤ (isoscelesBilliardGeom α).sideLen 2 -
      Real.sin (shortAngleSeq α 2) / Real.sin (shortAngleSeq α 1) := by
    rw [tipAvoidanceGap_def]; exact min_le_left _ _
  linarith

private lemma diag_max_le_sideLen_sub_tipAvoidanceGap (α : ℝ) :
    max (Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1))
        (max (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2))
          (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4))) ≤
      (isoscelesBilliardGeom α).sideLen 2 - tipAvoidanceGap α := by
  have h1 : tipAvoidanceGap α ≤ (isoscelesBilliardGeom α).sideLen 2 -
      Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1) := by
    rw [tipAvoidanceGap_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h2 : tipAvoidanceGap α ≤ (isoscelesBilliardGeom α).sideLen 2 -
      Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2) := by
    rw [tipAvoidanceGap_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : tipAvoidanceGap α ≤ (isoscelesBilliardGeom α).sideLen 2 -
      Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4) := by
    rw [tipAvoidanceGap_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

private lemma cylinderTenOrbit_tip_bounds {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hδ : δ ∈ Ioo 0 (discontinuityPoint α))
    {j : ℕ} (hj : j ≤ 10) :
    ((cylinderTenOrbit α δ j).side = 2 →
      (cylinderTenOrbit α δ j).pos ≤ (isoscelesBilliardGeom α).sideLen 2 - tipAvoidanceGap α) ∧
    ((cylinderTenOrbit α δ j).side = 3 →
      tipAvoidanceGap α ≤ (cylinderTenOrbit α δ j).pos) := by
  have hm := diag_max_le_sideLen_sub_tipAvoidanceGap α
  have hs3 : (isoscelesBilliardGeom α).sideLen 3 = (isoscelesBilliardGeom α).sideLen 2 := by
    simp [isoscelesBilliardGeom_sideLen_three]
  refine ⟨fun h2 ↦ (cylinderTenOrbit_pos_le_of_side_two hα hδ hj h2).trans hm, fun h3 ↦ ?_⟩
  have hge := cylinderTenOrbit_pos_ge_of_side_three hα hδ hj h3
  linarith

private lemma cylinderFourOrbit_tip_bounds {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hδ : δ ∈ Ioo (discontinuityPoint α) 1)
    {j : ℕ} (hj : j ≤ 4) :
    ((cylinderFourOrbit α δ j).side = 2 →
      (cylinderFourOrbit α δ j).pos ≤ (isoscelesBilliardGeom α).sideLen 2 - tipAvoidanceGap α) ∧
    ((cylinderFourOrbit α δ j).side = 3 →
      tipAvoidanceGap α ≤ (cylinderFourOrbit α δ j).pos) := by
  have hm := short_ratio_le_sideLen_sub_tipAvoidanceGap α
  have hs3 : (isoscelesBilliardGeom α).sideLen 3 = (isoscelesBilliardGeom α).sideLen 2 := by
    simp [isoscelesBilliardGeom_sideLen_three]
  refine ⟨fun h2 ↦ (cylinderFourOrbit_pos_le_of_side_two hα hδ hj h2).trans hm, fun h3 ↦ ?_⟩
  have hge := cylinderFourOrbit_le_pos_of_side_three hα hδ hj h3
  linarith

/-- For `α ∈ (α_*, 3π/10)`, every infinite regular billiard orbit `orb` in `isoscelesBilliardGeom α`
starting on the base at `orb 0 = ⟨1, φ_*(α), x₀⟩` avoids the tip neighborhoods of width
`tipAvoidanceGap α > 0` on both legs `k = 2` and `k = 3` for all `t : ℕ`. -/
theorem tip_avoidance_of_isInfiniteRegularOrbit {α x₀ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) {orb : ℕ → BilliardPoint}
    (horb : IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb)
    (hinit : orb 0 = ⟨1, inductionAngle α, x₀⟩) :
    ∀ t : ℕ,
      ((orb t).side = 2 → (orb t).pos ≤ (isoscelesBilliardGeom α).sideLen 2 - tipAvoidanceGap α) ∧
      ((orb t).side = 3 → tipAvoidanceGap α ≤ (orb t).pos) := by
  have hG := isEuclidean_isosceles_of_mem hα
  have hmain : ∀ t s : ℕ, (orb s).side = 1 → (orb s).angle = inductionAngle α →
      ((orb (s + t)).side = 2 →
        (orb (s + t)).pos ≤ (isoscelesBilliardGeom α).sideLen 2 - tipAvoidanceGap α) ∧
      ((orb (s + t)).side = 3 →
        tipAvoidanceGap α ≤ (orb (s + t)).pos) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro s hside hang
      have hs_reg := horb.1 s
      rw [BilliardPoint.isRegular_iff, hside, isoscelesBilliardGeom_sideLen_one] at hs_reg
      have hshift_init : orb s = ⟨1, inductionAngle α, (orb s).pos⟩ := by
        ext <;> simp [hside, hang]
      have hne_xd : (orb s).pos ≠ discontinuityPoint α := by
        intro heq_xd
        apply not_isInfiniteRegularOrbit_at_discontinuityPoint hα horb s
        rw [hshift_init, heq_xd]
      rcases lt_or_gt_of_ne hne_xd with hlt | hgt
      · have hδ : (orb s).pos ∈ Ioo 0 (discontinuityPoint α) := ⟨hs_reg.2.2.1, hlt⟩
        have hcyl := isRecurrentRegularOrbit_cylinderTenOrbit hα hδ
        have heq : ∀ j ≤ 10, orb (s + j) = cylinderTenOrbit α (orb s).pos j :=
          horb.eq_of_isFiniteRegularOrbit hG hcyl.2.1 hshift_init
        by_cases ht10 : t ≤ 10
        · rw [heq t ht10]
          exact cylinderTenOrbit_tip_bounds hα hδ ht10
        · have ht_lt : t - 10 < t := by omega
          have h10 := heq 10 (le_refl 10)
          rw [cylinderTenOrbit_ten] at h10
          have hstep := ih (t - 10) ht_lt (s + 10)
            (by rw [h10]) (by rw [h10])
          have hadd : s + 10 + (t - 10) = s + t := by omega
          rwa [hadd] at hstep
      · have hδ : (orb s).pos ∈ Ioo (discontinuityPoint α) 1 := ⟨hgt, hs_reg.2.2.2⟩
        have hcyl := isRecurrentRegularOrbit_cylinderFourOrbit hα hδ
        have heq : ∀ j ≤ 4, orb (s + j) = cylinderFourOrbit α (orb s).pos j :=
          horb.eq_of_isFiniteRegularOrbit hG hcyl.2.1 hshift_init
        by_cases ht4 : t ≤ 4
        · rw [heq t ht4]
          exact cylinderFourOrbit_tip_bounds hα hδ ht4
        · have ht_lt : t - 4 < t := by omega
          have h4 := heq 4 (le_refl 4)
          rw [cylinderFourOrbit_four] at h4
          have hstep := ih (t - 4) ht_lt (s + 4)
            (by rw [h4]) (by rw [h4])
          have hadd : s + 4 + (t - 4) = s + t := by omega
          rwa [hadd] at hstep
  intro t
  simpa using hmain t 0 (by rw [hinit]) (by rw [hinit])

/-- Existential uniform tip-avoidance bound for infinite regular billiard orbits in
`isoscelesBilliardGeom α` starting on the base at outgoing angle `inductionAngle α`. -/
theorem exists_tip_avoidance_of_isInfiniteRegularOrbit {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x₀ : ℝ) (orb : ℕ → BilliardPoint),
      IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb →
      orb 0 = ⟨1, inductionAngle α, x₀⟩ →
      ∀ t : ℕ,
        ((orb t).side = 2 → (orb t).pos ≤ (isoscelesBilliardGeom α).sideLen 2 - ε) ∧
        ((orb t).side = 3 → ε ≤ (orb t).pos) :=
  ⟨tipAvoidanceGap α, tipAvoidanceGap_pos hα,
    fun _ _ horb hinit ↦ tip_avoidance_of_isInfiniteRegularOrbit hα horb hinit⟩

end TipAvoidance

/-! ### Induced interval rotation on the base -/

section InducedRotationMap

private lemma fract_add_intCast (y : ℝ) (m : ℤ) : Int.fract (y + (m : ℝ)) = Int.fract y := by
  rw [Int.fract_eq_iff]
  refine ⟨Int.fract_nonneg y, Int.fract_lt_one y, ⌊y⌋ + m, ?_⟩
  have hsub : y - Int.fract y = (⌊y⌋ : ℝ) := by
    rw [← Int.self_sub_floor]
    ring
  push_cast
  linarith

/-- The induced interval rotation `x ↦ Int.fract (x + billiardRotNum α)` (`x + ω mod 1`) on the
base `[0, 1]` of the isosceles triangle. -/
noncomputable def inducedBaseMap (α x : ℝ) : ℝ :=
  Int.fract (x + billiardRotNum α)

/-- Definitional unfolding of `Papers.arxiv_2406_17734.inducedBaseMap`. -/
theorem inducedBaseMap_def (α x : ℝ) :
    inducedBaseMap α x = Int.fract (x + billiardRotNum α) := rfl

/-- `inducedBaseMap α x` is non-negative. -/
@[simp]
theorem inducedBaseMap_nonneg (α x : ℝ) : 0 ≤ inducedBaseMap α x :=
  Int.fract_nonneg _

/-- `inducedBaseMap α x` is strictly less than `1`. -/
@[simp]
theorem inducedBaseMap_lt_one (α x : ℝ) : inducedBaseMap α x < 1 :=
  Int.fract_lt_one _

/-- `inducedBaseMap α x` always lies in `[0, 1)`. -/
theorem inducedBaseMap_mem_Ico (α x : ℝ) : inducedBaseMap α x ∈ Ico (0 : ℝ) 1 :=
  ⟨inducedBaseMap_nonneg α x, inducedBaseMap_lt_one α x⟩

/-- Piecewise branch of `inducedBaseMap α` on `[0, x_D)`: `x ↦ x + billiardRotNum α`. -/
theorem inducedBaseMap_eq_add_of_lt {α x : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hx0 : 0 ≤ x)
    (hxd : x < discontinuityPoint α) :
    inducedBaseMap α x = x + billiardRotNum α := by
  have hw := billiardRotNum_mem_Ioo (wide_Ioo_of_mem hα)
  have hxd_eq := discontinuityPoint_eq_one_sub_rotNum hα
  rw [inducedBaseMap_def, Int.fract_eq_self]
  exact ⟨by linarith [hw.1], by linarith⟩

/-- Piecewise branch of `inducedBaseMap α` on `[x_D, 1)`: `x ↦ x + billiardRotNum α - 1`. -/
theorem inducedBaseMap_eq_add_sub_one_of_le {α x : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hxd : discontinuityPoint α ≤ x)
    (hx1 : x < 1) :
    inducedBaseMap α x = x + billiardRotNum α - 1 := by
  have hw := billiardRotNum_mem_Ioo (wide_Ioo_of_mem hα)
  have hxd_eq := discontinuityPoint_eq_one_sub_rotNum hα
  rw [inducedBaseMap_def]
  conv_lhs =>
    rw [show x + billiardRotNum α = (x + billiardRotNum α - 1) + ((1 : ℤ) : ℝ) by push_cast; ring,
      fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨by linarith [hxd, hxd_eq], by linarith [hx1, hw.2]⟩

/-- Value of `inducedBaseMap α` at the right endpoint `x = 1`. -/
theorem inducedBaseMap_one {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    inducedBaseMap α 1 = 1 + billiardRotNum α - 1 := by
  have hw := billiardRotNum_mem_Ioo (wide_Ioo_of_mem hα)
  rw [inducedBaseMap_def,
    show (1 : ℝ) + billiardRotNum α = billiardRotNum α + ((1 : ℤ) : ℝ) by push_cast; ring,
    fract_add_intCast, Int.fract_eq_self.mpr ⟨hw.1.le, hw.2⟩]
  ring

/-- Explicit `n`-fold iterate of `inducedBaseMap α` on `[0, 1)`:
`(inducedBaseMap α)^[n] x = Int.fract (x + n * billiardRotNum α)`. -/
theorem inducedBaseMap_iterate {α x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    (inducedBaseMap α)^[n] x = Int.fract (x + (n : ℝ) * billiardRotNum α) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero, Int.fract_eq_self.mpr hx]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, inducedBaseMap_def]
    have hfract : Int.fract (x + (n : ℝ) * billiardRotNum α) + billiardRotNum α =
        (x + ((n + 1 : ℕ) : ℝ) * billiardRotNum α) +
          ((-⌊x + (n : ℝ) * billiardRotNum α⌋ : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor]
      push_cast
      ring
    rw [hfract, fract_add_intCast]

/-- On `UnitAddCircle`, `inducedBaseMap α` projects to the rigid circle rotation
`Dynamics.circleRotation (billiardRotNum α)`. -/
theorem coe_inducedBaseMap_eq_circleRotation (α x : ℝ) :
    ((inducedBaseMap α x : ℝ) : UnitAddCircle) =
      Dynamics.circleRotation (billiardRotNum α) (x : UnitAddCircle) := by
  rw [inducedBaseMap_def, Dynamics.circleRotation_coe, UnitAddCircle.coe_eq_coe_iff_exists_int_sub]
  exact ⟨-⌊x + billiardRotNum α⌋, by rw [← Int.self_sub_floor]; push_cast; ring⟩

/-- Canonical two-interval exchange transformation `Dynamics.IntervalExchange 2` on `[0, 1)` with
subinterval lengths `(discontinuityPoint α, billiardRotNum α)` and swap permutation, realizing the
induced base rotation of `isoscelesBilliardGeom α`. -/
noncomputable def inducedBaseIET {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) : Dynamics.IntervalExchange 2 where
  one_le := by decide
  length := ![discontinuityPoint α, billiardRotNum α]
  length_pos i := by
    fin_cases i
    · exact (discontinuityPoint_mem_Ioo hα).1
    · exact (billiardRotNum_mem_Ioo (wide_Ioo_of_mem hα)).1
  perm := Equiv.swap 0 1

/-- Total length of `inducedBaseIET hα` is `1`. -/
@[simp]
theorem inducedBaseIET_totalLength {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    (inducedBaseIET hα).totalLength = 1 := by
  rw [Dynamics.IntervalExchange.totalLength_def, Fin.sum_univ_two]
  simp [inducedBaseIET, discontinuityPoint_eq_one_sub_rotNum hα]

/-- Domain of `inducedBaseIET hα` is `[0, 1)`. -/
@[simp]
theorem inducedBaseIET_domain {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    (inducedBaseIET hα).domain = Ico (0 : ℝ) 1 := by
  rw [Dynamics.IntervalExchange.domain_def, inducedBaseIET_totalLength hα]

private lemma inducedBaseIET_partEndpoint_one {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    (inducedBaseIET hα).partEndpoint 1 = discontinuityPoint α := by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  rw [h1, Dynamics.IntervalExchange.partEndpoint_succ, Fin.castSucc_zero,
    Dynamics.IntervalExchange.partEndpoint_zero, zero_add]
  rfl

/-- Interior discontinuity set of `inducedBaseIET hα` is `{discontinuityPoint α}`. -/
@[simp]
theorem inducedBaseIET_discontinuities {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    (inducedBaseIET hα).discontinuities = {discontinuityPoint α} := by
  ext x
  rw [Dynamics.IntervalExchange.mem_discontinuities_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    fin_cases i
    · simp at hi
    · exact inducedBaseIET_partEndpoint_one hα
  · rintro rfl
    exact ⟨1, le_rfl, (inducedBaseIET_partEndpoint_one hα).symm⟩

/-- On `[0, 1)`, the two-interval exchange transformation `inducedBaseIET hα` agrees pointwise with
`inducedBaseMap α`. -/
theorem inducedBaseIET_apply_eq_inducedBaseMap {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (inducedBaseIET hα : ℝ → ℝ) x = inducedBaseMap α x := by
  let T := inducedBaseIET hα
  obtain ⟨i, hi⟩ := T.exists_mem_subinterval_of_mem_domain (by rwa [inducedBaseIET_domain hα])
  rw [T.apply_of_mem_subinterval hi]
  have hi_cases : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi_cases with rfl | rfl
  · have hi0 : x ∈ Ico 0 (discontinuityPoint α) := by
      simpa only [T, Dynamics.IntervalExchange.subinterval_def, Fin.castSucc_zero,
        Dynamics.IntervalExchange.partEndpoint_zero, show (0 : Fin 2).succ = 1 from rfl,
        inducedBaseIET_partEndpoint_one hα] using hi
    have htr0 : T.translation 0 = billiardRotNum α := by
      rw [Dynamics.IntervalExchange.translation_def]
      have hs1 : (∑ j : Fin 2 with T.perm j < T.perm 0, T.length j) = billiardRotNum α := by
        rw [Finset.sum_eq_single 1]
        · rfl
        · intro j hj hj1
          rw [Finset.mem_filter] at hj
          have hj_cases : j = 0 ∨ j = 1 := by fin_cases j <;> simp
          rcases hj_cases with rfl | rfl
          · exact absurd hj.2 (lt_irrefl _)
          · exact absurd rfl hj1
        · intro h1
          exfalso
          apply h1
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ 1, by
            change (Equiv.swap (0 : Fin 2) 1) 1 < (Equiv.swap (0 : Fin 2) 1) 0
            decide⟩
      have hs2 : (∑ j : Fin 2 with j < 0, T.length j) = 0 := by simp
      rw [hs1, hs2, sub_zero]
    rw [htr0, inducedBaseMap_eq_add_of_lt hα hi0.1 hi0.2]
  · have hi1 : x ∈ Ico (discontinuityPoint α) 1 := by
      simpa only [T, Dynamics.IntervalExchange.subinterval_def,
        show (1 : Fin 2).castSucc = 1 from rfl, inducedBaseIET_partEndpoint_one hα,
        show (1 : Fin 2).succ = Fin.last 2 from rfl, Dynamics.IntervalExchange.partEndpoint_last,
        inducedBaseIET_totalLength hα] using hi
    have htr1 : T.translation 1 = billiardRotNum α - 1 := by
      rw [Dynamics.IntervalExchange.translation_def]
      have hs1 : (∑ j : Fin 2 with T.perm j < T.perm 1, T.length j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_filter] at hj
        have hlt : (Equiv.swap (0 : Fin 2) 1) j < 0 := hj.2
        exact absurd hlt (Fin.not_lt_zero _)
      have hs2 : (∑ j : Fin 2 with j < 1, T.length j) = discontinuityPoint α := by
        rw [Finset.sum_eq_single 0]
        · rfl
        · intro j hj hj0
          rw [Finset.mem_filter] at hj
          have hj_cases : j = 0 ∨ j = 1 := by fin_cases j <;> simp
          rcases hj_cases with rfl | rfl
          · exact absurd rfl hj0
          · exact absurd hj.2 (lt_irrefl _)
        · intro h0
          exfalso
          apply h0
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ 0, by decide⟩
      rw [hs1, hs2, zero_sub, discontinuityPoint_eq_one_sub_rotNum hα]
      ring
    rw [htr1, inducedBaseMap_eq_add_sub_one_of_le hα hi1.1 hi1.2]
    ring

/-- Explicit recurrent billiard block `(T(x), γ_x)` starting at `[1, φ_*(α), x]`: length `10`
(`cylinderTenOrbit`) for `x < discontinuityPoint α` and length `4` (`cylinderFourOrbit`) for
`x ≥ discontinuityPoint α`. -/
noncomputable def inducedRecurrentBlock (α x : ℝ) : ℕ × (ℕ → BilliardPoint) :=
  if x < discontinuityPoint α then (10, cylinderTenOrbit α x)
  else (4, cylinderFourOrbit α x)

/-- Definitional unfolding of `Papers.arxiv_2406_17734.inducedRecurrentBlock`. -/
theorem inducedRecurrentBlock_def (α x : ℝ) :
    inducedRecurrentBlock α x =
      if x < discontinuityPoint α then (10, cylinderTenOrbit α x)
      else (4, cylinderFourOrbit α x) := rfl

/-- The block return time `(inducedRecurrentBlock α x).1` is always `4` or `10`, hence positive. -/
theorem inducedRecurrentBlock_fst_pos (α x : ℝ) : 0 < (inducedRecurrentBlock α x).1 := by
  rw [inducedRecurrentBlock_def]
  split_ifs <;> simp

/-- The block return time `(inducedRecurrentBlock α x).1` belongs to `{4, 10}`. -/
theorem inducedRecurrentBlock_fst_mem (α x : ℝ) :
    (inducedRecurrentBlock α x).1 ∈ ({4, 10} : Set ℕ) := by
  rw [inducedRecurrentBlock_def]
  split_ifs <;> simp

/-- Initial phase-space point of `inducedRecurrentBlock α x`. -/
@[simp, grind =]
theorem inducedRecurrentBlock_zero (α x : ℝ) :
    (inducedRecurrentBlock α x).2 0 = ⟨1, inductionAngle α, x⟩ := by
  rw [inducedRecurrentBlock_def]
  split_ifs <;> simp

/-- Terminal phase-space point of `inducedRecurrentBlock α x` for `x ∈ (0, 1) \ {x_D}` lands on
`⟨1, inductionAngle α, inducedBaseMap α x⟩`. -/
theorem inducedRecurrentBlock_end {α x : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hx0 : 0 < x) (hx1 : x < 1)
    (hxd : x ≠ discontinuityPoint α) :
    (inducedRecurrentBlock α x).2 (inducedRecurrentBlock α x).1 =
      ⟨1, inductionAngle α, inducedBaseMap α x⟩ := by
  rw [inducedRecurrentBlock_def]
  split_ifs with hlt
  · dsimp only
    rw [cylinderTenOrbit_ten, inducedBaseMap_eq_add_of_lt hα hx0.le hlt,
      discontinuityPoint_eq_one_sub_rotNum hα]
    ext <;> simp; ring
  · have hgt : discontinuityPoint α < x := lt_of_le_of_ne (le_of_not_gt hlt) hxd.symm
    dsimp only
    rw [cylinderFourOrbit_four, inducedBaseMap_eq_add_sub_one_of_le hα hgt.le hx1,
      discontinuityPoint_eq_one_sub_rotNum hα]
    ext <;> simp; ring

/-- The return map of `inducedRecurrentBlock α` agrees with `inducedBaseMap α` on
`(0, 1) \ {x_D}`. -/
theorem concatRecurrentReturnMap_inducedRecurrentBlock {α x : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hx0 : 0 < x) (hx1 : x < 1)
    (hxd : x ≠ discontinuityPoint α) :
    concatRecurrentReturnMap (inducedRecurrentBlock α) x = inducedBaseMap α x := by
  rw [concatRecurrentReturnMap_def, inducedRecurrentBlock_end hα hx0 hx1 hxd]

/-- For every `x ∈ (0, 1) \ {x_D}`, `inducedRecurrentBlock α x` is a recurrent regular billiard
orbit in `isoscelesBilliardGeom α`. -/
theorem isRecurrentRegularOrbit_inducedRecurrentBlock {α x : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    (hx : x ∈ Ioo (0 : ℝ) 1 \ {discontinuityPoint α}) :
    IsRecurrentRegularOrbit (isoscelesBilliardGeom α)
      (inducedRecurrentBlock α x).1 (inducedRecurrentBlock α x).2 := by
  rw [inducedRecurrentBlock_def]
  split_ifs with hlt
  · exact isRecurrentRegularOrbit_cylinderTenOrbit hα ⟨hx.1.1, hlt⟩
  · have hgt : discontinuityPoint α < x :=
      lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hx.2)
    exact isRecurrentRegularOrbit_cylinderFourOrbit hα ⟨hgt, hx.1.2⟩

/-- First-return minimality of `inducedRecurrentBlock α x`: for `0 < t < T(x)`, the block never
visits base side `1` with outgoing angle `inductionAngle α`. -/
theorem not_inducedRecurrentBlock_base_inductionAngle {α x : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) {t : ℕ}
    (ht0 : 0 < t) (ht : t < (inducedRecurrentBlock α x).1) :
    ¬ (((inducedRecurrentBlock α x).2 t).side = 1 ∧
      ((inducedRecurrentBlock α x).2 t).angle = inductionAngle α) := by
  rw [inducedRecurrentBlock_def] at ht ⊢
  split_ifs at ht ⊢ with hlt
  · exact not_cylinderTenOrbit_base_inductionAngle hα ht0 ht
  · exact not_cylinderFourOrbit_base_inductionAngle hα ht0 ht

/-- For the isosceles triangular billiard with base angle `α ∈ (α_*, 3π/10)` (where
`π/4 < α_* < 2π/7`), there exist an outgoing base angle `φ_* ∈ (0, π)` and a first-return induced
map `T_ind` on `[0, 1]` given by the interval rotation `x ↦ Int.fract (x + ω)` (`x + ω mod 1`) with
`ω = cos(3α) / (2 cos(α) cos(4α))`, realized on every regular base point `x ∈ (0, 1) \ {x_D}` by a
first-return recurrent regular billiard orbit of length `4` or `10` starting at `[1, φ_*, x]` and
returning to `[1, φ_*, T_ind x]`. -/
theorem induced_base_map_theorem {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    criticalBaseAngle ∈ Ioo (π / 4) (2 * π / 7) ∧
    ∃ φ : ℝ, φ ∈ Ioo 0 π ∧ ∃ T_ind : ℝ → ℝ,
      (∀ x ∈ Icc (0 : ℝ) 1, T_ind x = Int.fract (x + billiardRotNum α)) ∧
      billiardRotNum α = Real.cos (3 * α) / (2 * Real.cos α * Real.cos (4 * α)) ∧
      billiardRotNum α ∈ Ioo 0 1 ∧
      ∀ x ∈ Ioo (0 : ℝ) 1 \ {discontinuityPoint α},
        ∃ T ∈ ({4, 10} : Set ℕ), ∃ γ : ℕ → BilliardPoint,
          IsRecurrentRegularOrbit (isoscelesBilliardGeom α) T γ ∧
          γ 0 = ⟨1, φ, x⟩ ∧
          γ T = ⟨1, φ, T_ind x⟩ ∧
          (∀ t, 0 < t → t < T → ¬ ((γ t).side = 1 ∧ (γ t).angle = φ)) := by
  refine ⟨criticalBaseAngle_mem_Ioo, inductionAngle α, inductionAngle_mem_Ioo α,
    inducedBaseMap α, fun _ _ ↦ rfl, billiardRotNum_def α,
    billiardRotNum_mem_Ioo (wide_Ioo_of_mem hα), fun x hx ↦ ?_⟩
  exact ⟨(inducedRecurrentBlock α x).1, inducedRecurrentBlock_fst_mem α x,
    (inducedRecurrentBlock α x).2, isRecurrentRegularOrbit_inducedRecurrentBlock hα hx,
    inducedRecurrentBlock_zero α x, inducedRecurrentBlock_end hα hx.1.1 hx.1.2 hx.2,
    fun _ ht0 ht ↦ not_inducedRecurrentBlock_base_inductionAngle hα ht0 ht⟩

end InducedRotationMap

/-! ### Non-periodic and not everywhere dense trajectories -/

section NonPeriodicNonDense

/-- Full-measure invariant set of regular base positions `x ∈ (0, 1)` whose forward orbit under
the induced rotation never hits the discontinuity point `x_D`. -/
def validInducedBaseSet (α : ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ∀ n : ℕ, Int.fract (x + (n : ℝ) * billiardRotNum α) ≠ discontinuityPoint α}

/-- Definitional unfolding of `Papers.arxiv_2406_17734.validInducedBaseSet`. -/
theorem validInducedBaseSet_def (α : ℝ) :
    validInducedBaseSet α =
      {x ∈ Ioo (0 : ℝ) 1 |
        ∀ n : ℕ, Int.fract (x + (n : ℝ) * billiardRotNum α) ≠ discontinuityPoint α} := rfl

/-- Membership characterization for `Papers.arxiv_2406_17734.validInducedBaseSet`. -/
@[simp, grind =]
theorem mem_validInducedBaseSet_iff {α x : ℝ} :
    x ∈ validInducedBaseSet α ↔
      x ∈ Ioo (0 : ℝ) 1 ∧
        ∀ n : ℕ, Int.fract (x + (n : ℝ) * billiardRotNum α) ≠ discontinuityPoint α := Iff.rfl

/-- `validInducedBaseSet α` is contained in `(0, 1)`. -/
theorem validInducedBaseSet_subset_Ioo (α : ℝ) : validInducedBaseSet α ⊆ Ioo (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Every point of `validInducedBaseSet α` lies in `(0, 1) \ {discontinuityPoint α}`. -/
theorem validInducedBaseSet_subset_base_reg (α : ℝ) :
    validInducedBaseSet α ⊆ Ioo (0 : ℝ) 1 \ {discontinuityPoint α} := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  have h0 := hx.2 0
  rw [Nat.cast_zero, zero_mul, add_zero, Int.fract_eq_self.mpr ⟨hx.1.1.le, hx.1.2⟩] at h0
  exact h0

/-- `validInducedBaseSet α` is forward invariant under `inducedBaseMap α`. -/
theorem inducedBaseMap_mem_validInducedBaseSet {α x : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hx : x ∈ validInducedBaseSet α) :
    inducedBaseMap α x ∈ validInducedBaseSet α := by
  have hw := billiardRotNum_mem_Ioo (wide_Ioo_of_mem hα)
  have hxd_eq := discontinuityPoint_eq_one_sub_rotNum hα
  have hx0 : x ≠ discontinuityPoint α := (validInducedBaseSet_subset_base_reg α hx).2
  have hmem_ico : inducedBaseMap α x ∈ Ico (0 : ℝ) 1 := inducedBaseMap_mem_Ico α x
  have hpos : 0 < inducedBaseMap α x := by
    refine lt_of_le_of_ne hmem_ico.1 (Ne.symm ?_)
    intro hzero
    rw [inducedBaseMap_def, Int.fract_eq_iff] at hzero
    rcases hzero with ⟨_, _, m, hm⟩
    have hm_gt : (0 : ℝ) < (m : ℝ) := by linarith [hx.1.1, hw.1]
    have hm_lt : (m : ℝ) < 2 := by linarith [hx.1.2, hw.2]
    have hm_pos : (0 : ℤ) < m := by exact_mod_cast hm_gt
    have hm_lt2 : m < 2 := by exact_mod_cast hm_lt
    have hm1 : m = 1 := by omega
    subst hm1
    push_cast at hm
    exact hx0 (by linarith)
  refine ⟨⟨hpos, hmem_ico.2⟩, fun n ↦ ?_⟩
  rw [← inducedBaseMap_iterate ⟨hpos.le, hmem_ico.2⟩ n,
    ← Function.iterate_succ_apply (inducedBaseMap α) n x,
    inducedBaseMap_iterate ⟨hx.1.1.le, hx.1.2⟩ (n + 1)]
  exact hx.2 (n + 1)

/-- Only countably many points of `(0, 1)` fail to lie in `validInducedBaseSet α`. -/
theorem countable_Ioo_diff_validInducedBaseSet (α : ℝ) :
    (Ioo (0 : ℝ) 1 \ validInducedBaseSet α).Countable := by
  have hsub : Ioo (0 : ℝ) 1 \ validInducedBaseSet α ⊆
      ⋃ (n : ℕ) (k : ℤ),
        {discontinuityPoint α - (n : ℝ) * billiardRotNum α + (k : ℝ)} := by
    rintro x ⟨hx, hnot⟩
    rw [mem_validInducedBaseSet_iff] at hnot
    push Not at hnot
    obtain ⟨n, hn⟩ := hnot hx
    rw [Set.mem_iUnion]
    refine ⟨n, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨⌊x + (n : ℝ) * billiardRotNum α⌋, ?_⟩
    rw [Set.mem_singleton_iff]
    rw [← Int.self_sub_floor] at hn
    linarith
  exact (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _).mono
    hsub

/-- Only countably many points of `[0, 1]` fail to lie in `validInducedBaseSet α`. -/
theorem countable_Icc_diff_validInducedBaseSet (α : ℝ) :
    (Icc (0 : ℝ) 1 \ validInducedBaseSet α).Countable := by
  have hsub : Icc (0 : ℝ) 1 \ validInducedBaseSet α ⊆
      ({(0 : ℝ), 1} ∪ (Ioo (0 : ℝ) 1 \ validInducedBaseSet α)) := by
    rintro x ⟨hx, hnot⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · exact Or.inl (Or.inl rfl)
    · rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨⟨hgt, hlt⟩, hnot⟩
  exact ((Set.countable_singleton _).insert _ |>.union
    (countable_Ioo_diff_validInducedBaseSet α)).mono hsub

/-- `validInducedBaseSet α` has full Lebesgue measure in `[0, 1]`. -/
theorem volume_Icc_diff_validInducedBaseSet (α : ℝ) :
    MeasureTheory.volume (Icc (0 : ℝ) 1 \ validInducedBaseSet α) = 0 :=
  (countable_Icc_diff_validInducedBaseSet α).measure_zero _

/-- `validInducedBaseSet α` is nonempty for every `α : ℝ`. -/
theorem nonempty_validInducedBaseSet (α : ℝ) : (validInducedBaseSet α).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hvol := volume_Icc_diff_validInducedBaseSet α
  rw [hemp, Set.sdiff_empty, Real.volume_Icc] at hvol
  norm_num at hvol

private lemma iterate_concatRecurrentReturnMap_eq {α x₀ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hx₀ : x₀ ∈ validInducedBaseSet α)
    (n : ℕ) :
    (concatRecurrentReturnMap (inducedRecurrentBlock α))^[n] x₀ =
      (inducedBaseMap α)^[n] x₀ := by
  have hn_mem : ∀ k : ℕ, (inducedBaseMap α)^[k] x₀ ∈ validInducedBaseSet α := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      exact inducedBaseMap_mem_validInducedBaseSet hα ihk
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hreg := validInducedBaseSet_subset_base_reg α (hn_mem n)
    exact concatRecurrentReturnMap_inducedRecurrentBlock hα hreg.1.1 hreg.1.2 hreg.2

private lemma orbit_shift_eq_of_eq {G : TriBilliardGeom} (hG : IsEuclideanTriBilliard G)
    {orb : ℕ → BilliardPoint} (horb : IsInfiniteRegularOrbit G orb) {t₁ t₂ : ℕ}
    (heq : orb t₁ = orb t₂) (k : ℕ) : orb (t₁ + k) = orb (t₂ + k) := by
  induction k with
  | zero => simpa using heq
  | succ k ih =>
    have h1 : BilliardStep G (orb (t₁ + k)) (orb (t₁ + k + 1)) := horb.2 (t₁ + k)
    rw [ih] at h1
    exact billiardStep_unique_of_isRegular hG h1 (horb.2 (t₂ + k))
      (horb.1 (t₁ + k + 1)) (horb.1 (t₂ + k + 1))

private lemma finite_range_of_lt_eq {G : TriBilliardGeom} (hG : IsEuclideanTriBilliard G)
    {orb : ℕ → BilliardPoint} (horb : IsInfiniteRegularOrbit G orb) {t₁ t₂ : ℕ}
    (hlt : t₁ < t₂) (heq : orb t₁ = orb t₂) : (Set.range orb).Finite := by
  classical
  set p : ℕ := t₂ - t₁
  have hp : 0 < p := Nat.sub_pos_of_lt hlt
  have hper : ∀ k : ℕ, orb (t₁ + k + p) = orb (t₁ + k) := by
    intro k
    have hsum : t₁ + k + p = t₂ + k := by omega
    rw [hsum]
    exact (orbit_shift_eq_of_eq hG horb heq k).symm
  have hmult : ∀ m r : ℕ, orb (t₁ + (m * p + r)) = orb (t₁ + r) := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ihm =>
      intro r
      have hidx : t₁ + ((m + 1) * p + r) = t₁ + (m * p + r) + p := by ring
      rw [hidx, hper, ihm]
  refine ((Finset.range (t₁ + p)).image orb).finite_toSet.subset ?_
  rintro _ ⟨t, rfl⟩
  rw [Finset.coe_image, Set.mem_image]
  by_cases ht : t < t₁
  · exact ⟨t, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
  · have hge : t₁ ≤ t := le_of_not_gt ht
    set d : ℕ := t - t₁
    have hdiv := Nat.div_add_mod d p
    have hrem : d % p < p := Nat.mod_lt d hp
    refine ⟨t₁ + d % p, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
    have ht_eq : t = t₁ + (d / p * p + d % p) := by
      rw [Nat.mul_comm (d / p) p, hdiv]
      dsimp [d]
      omega
    rw [ht_eq, hmult]

private lemma finite_range_of_not_injective {G : TriBilliardGeom} (hG : IsEuclideanTriBilliard G)
    {orb : ℕ → BilliardPoint} (horb : IsInfiniteRegularOrbit G orb)
    (hinj : ¬ Function.Injective orb) : (Set.range orb).Finite := by
  rw [Function.Injective] at hinj
  push Not at hinj
  obtain ⟨t₁, t₂, heq, hne⟩ := hinj
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact finite_range_of_lt_eq hG horb hlt heq
  · exact absurd rfl hne
  · exact finite_range_of_lt_eq hG horb hgt heq.symm

private lemma injective_fract_add_nat_mul {x₀ ω : ℝ} (hirr : Irrational ω) :
    Function.Injective (fun n : ℕ ↦ Int.fract (x₀ + (n : ℝ) * ω)) := by
  intro m n hmn
  dsimp only at hmn
  by_contra hne
  rw [← Int.self_sub_floor, ← Int.self_sub_floor] at hmn
  have hdiff_ne : ((m : ℝ) - (n : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne hne)
  have hrat : (((⌊x₀ + (m : ℝ) * ω⌋ - ⌊x₀ + (n : ℝ) * ω⌋ : ℤ) /
      ((m : ℤ) - (n : ℤ)) : ℚ) : ℝ) = ω := by
    push_cast
    rw [div_eq_iff hdiff_ne]
    linarith
  exact hirr ⟨_, hrat⟩

/-- When `billiardRotNum α` is irrational and `x₀ ∈ validInducedBaseSet α`, the concatenated
orbit `concatRecurrentOrbit (inducedRecurrentBlock α) x₀` is injective (non-periodic). -/
theorem injective_concatRecurrentOrbit {α x₀ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hirr : Irrational (billiardRotNum α))
    (hx₀ : x₀ ∈ validInducedBaseSet α) :
    Function.Injective (concatRecurrentOrbit (inducedRecurrentBlock α) x₀) := by
  have hG := isEuclidean_isosceles_of_mem hα
  have hS : ∀ x ∈ validInducedBaseSet α,
      x ∈ Ioo (0 : ℝ) 1 \ {discontinuityPoint α} :=
    fun _ hx ↦ validInducedBaseSet_subset_base_reg α hx
  have horb := isInfiniteRegularOrbit_concatRecurrentOrbit
    (fun x _ ↦ inducedRecurrentBlock_fst_pos α x)
    (fun x hx ↦ isRecurrentRegularOrbit_inducedRecurrentBlock hα (hS x hx))
    (fun x _ ↦ inducedRecurrentBlock_zero α x)
    (fun x hx ↦ by
      rw [← concatRecurrentReturnMap_def,
        concatRecurrentReturnMap_inducedRecurrentBlock hα (hS x hx).1.1 (hS x hx).1.2
          (hS x hx).2]
      exact inducedBaseMap_mem_validInducedBaseSet hα hx)
    hx₀
  by_contra hinj
  have hfin := finite_range_of_not_injective hG horb hinj
  let f : ℕ → BilliardPoint := fun n ↦
    concatRecurrentOrbit (inducedRecurrentBlock α) x₀
      (concatRecurrentTime (inducedRecurrentBlock α) x₀ n)
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hm := concatRecurrentOrbit_concatRecurrentTime
      (fun x _ ↦ inducedRecurrentBlock_fst_pos α x)
      (fun x hx ↦ isRecurrentRegularOrbit_inducedRecurrentBlock hα (hS x hx))
      (fun x _ ↦ inducedRecurrentBlock_zero α x)
      (fun x hx ↦ by
        rw [← concatRecurrentReturnMap_def,
          concatRecurrentReturnMap_inducedRecurrentBlock hα (hS x hx).1.1 (hS x hx).1.2
            (hS x hx).2]
        exact inducedBaseMap_mem_validInducedBaseSet hα hx)
      hx₀ m
    have hn := concatRecurrentOrbit_concatRecurrentTime
      (fun x _ ↦ inducedRecurrentBlock_fst_pos α x)
      (fun x hx ↦ isRecurrentRegularOrbit_inducedRecurrentBlock hα (hS x hx))
      (fun x _ ↦ inducedRecurrentBlock_zero α x)
      (fun x hx ↦ by
        rw [← concatRecurrentReturnMap_def,
          concatRecurrentReturnMap_inducedRecurrentBlock hα (hS x hx).1.1 (hS x hx).1.2
            (hS x hx).2]
        exact inducedBaseMap_mem_validInducedBaseSet hα hx)
      hx₀ n
    dsimp only [f] at hmn
    rw [hm, hn, BilliardPoint.mk.injEq,
      iterate_concatRecurrentReturnMap_eq hα hx₀ m,
      iterate_concatRecurrentReturnMap_eq hα hx₀ n,
      inducedBaseMap_iterate ⟨hx₀.1.1.le, hx₀.1.2⟩ m,
      inducedBaseMap_iterate ⟨hx₀.1.1.le, hx₀.1.2⟩ n] at hmn
    exact injective_fract_add_nat_mul hirr hmn.2.2
  exact (Set.infinite_range_of_injective hf_inj)
    (hfin.subset (Set.range_subset_iff.mpr fun n ↦ Set.mem_range_self _))

/-- Pointwise existence of a non-periodic, not everywhere dense infinite regular billiard orbit
starting at `[1, φ_*(α), x₀]` for every `x₀ ∈ validInducedBaseSet α` when `billiardRotNum α` is
irrational. -/
theorem exists_nonperiodic_not_dense_orbit_of_irrational_rotNum_at {α x₀ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    (hirr : Irrational (billiardRotNum α))
    (hx₀ : x₀ ∈ validInducedBaseSet α) :
    ∃ orb : ℕ → BilliardPoint,
      IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb ∧
      orb 0 = ⟨1, inductionAngle α, x₀⟩ ∧
      Function.Injective orb ∧
      Function.Injective
        (fun t : ℕ ↦ (billiardBoundaryPoint α (orb t), billiardBoundaryPoint α (orb (t + 1)))) ∧
      (∀ p > 0, ∃ t : ℕ, orb (t + p) ≠ orb t) ∧
      (∃ q₀ ∈ isoscelesInteriorSet α, ∃ r > 0,
        Metric.ball q₀ r ⊆ isoscelesInteriorSet α ∧
        Disjoint (Metric.ball q₀ r) (billiardTrajectorySet α orb)) ∧
      ¬ (isoscelesTableSet α ⊆ closure (billiardTrajectorySet α orb)) := by
  have hS : ∀ x ∈ validInducedBaseSet α,
      x ∈ Ioo (0 : ℝ) 1 \ {discontinuityPoint α} :=
    fun _ hx ↦ validInducedBaseSet_subset_base_reg α hx
  let orb : ℕ → BilliardPoint := concatRecurrentOrbit (inducedRecurrentBlock α) x₀
  have horb : IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb :=
    isInfiniteRegularOrbit_concatRecurrentOrbit
      (fun x _ ↦ inducedRecurrentBlock_fst_pos α x)
      (fun x hx ↦ isRecurrentRegularOrbit_inducedRecurrentBlock hα (hS x hx))
      (fun x _ ↦ inducedRecurrentBlock_zero α x)
      (fun x hx ↦ by
        rw [← concatRecurrentReturnMap_def,
          concatRecurrentReturnMap_inducedRecurrentBlock hα (hS x hx).1.1 (hS x hx).1.2
            (hS x hx).2]
        exact inducedBaseMap_mem_validInducedBaseSet hα hx)
      hx₀
  have hinit : orb 0 = ⟨1, inductionAngle α, x₀⟩ := by
    simpa [orb] using concatRecurrentOrbit_concatRecurrentTime
      (fun x _ ↦ inducedRecurrentBlock_fst_pos α x)
      (fun x hx ↦ isRecurrentRegularOrbit_inducedRecurrentBlock hα (hS x hx))
      (fun x _ ↦ inducedRecurrentBlock_zero α x)
      (fun x hx ↦ by
        rw [← concatRecurrentReturnMap_def,
          concatRecurrentReturnMap_inducedRecurrentBlock hα (hS x hx).1.1 (hS x hx).1.2
            (hS x hx).2]
        exact inducedBaseMap_mem_validInducedBaseSet hα hx)
      hx₀ 0
  have hinj : Function.Injective orb := injective_concatRecurrentOrbit hα hirr hx₀
  have htip := tip_avoidance_of_isInfiniteRegularOrbit hα horb hinit
  have hα0 := pos_of_mem hα
  have hα2 := lt_pi_div_two_of_mem hα
  have hgap := tipAvoidanceGap_pos hα
  refine ⟨orb, horb, hinit, hinj, (injective_planarBounceChord_iff hα0 hα2 horb).mpr hinj,
    fun p hp ↦ ⟨0, fun heq ↦ by
      have h0 := hinj heq
      omega⟩,
    exists_openBall_isoscelesInteriorSet_disjoint_billiardTrajectorySet
      hα0 hα2 hgap horb (fun t ↦ (htip t).1) (fun t ↦ (htip t).2),
    not_isoscelesTableSet_subset_closure_billiardTrajectorySet
      hα0 hα2 hgap horb (fun t ↦ (htip t).1) (fun t ↦ (htip t).2)⟩

/-- Pointwise existence of a non-periodic, not everywhere dense infinite regular billiard orbit
starting at `[1, φ_*(α), x₀]` for every `x₀ ∈ validInducedBaseSet α` when
`cos(5α) / cos(3α)` is irrational. -/
theorem exists_nonperiodic_not_dense_orbit_at {α x₀ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    (hratio : Irrational (cosFiveThreeRatio α))
    (hx₀ : x₀ ∈ validInducedBaseSet α) :
    ∃ orb : ℕ → BilliardPoint,
      IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb ∧
      orb 0 = ⟨1, inductionAngle α, x₀⟩ ∧
      Function.Injective orb ∧
      Function.Injective
        (fun t : ℕ ↦ (billiardBoundaryPoint α (orb t), billiardBoundaryPoint α (orb (t + 1)))) ∧
      (∀ p > 0, ∃ t : ℕ, orb (t + p) ≠ orb t) ∧
      (∃ q₀ ∈ isoscelesInteriorSet α, ∃ r > 0,
        Metric.ball q₀ r ⊆ isoscelesInteriorSet α ∧
        Disjoint (Metric.ball q₀ r) (billiardTrajectorySet α orb)) ∧
      ¬ (isoscelesTableSet α ⊆ closure (billiardTrajectorySet α orb)) :=
  exists_nonperiodic_not_dense_orbit_of_irrational_rotNum_at hα
    ((irrational_billiardRotNum_iff (wide_Ioo_of_mem hα)).mpr hratio) hx₀

/-- For every `α ∈ (α_*, 3π/10)` with `cos(5α) / cos(3α) ∉ ℚ`, the billiard dynamics in the
isosceles triangle of base angle `α` admits infinite regular trajectories that are non-periodic
and not everywhere dense. -/
theorem exists_nonperiodic_not_dense_orbit {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    (hratio : Irrational (cosFiveThreeRatio α)) :
    ∃ orb : ℕ → BilliardPoint,
      IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb ∧
      Function.Injective orb ∧
      Function.Injective
        (fun t : ℕ ↦ (billiardBoundaryPoint α (orb t), billiardBoundaryPoint α (orb (t + 1)))) ∧
      (∀ p > 0, ∃ t : ℕ, orb (t + p) ≠ orb t) ∧
      (∃ q₀ ∈ isoscelesInteriorSet α, ∃ r > 0,
        Metric.ball q₀ r ⊆ isoscelesInteriorSet α ∧
        Disjoint (Metric.ball q₀ r) (billiardTrajectorySet α orb)) ∧
      ¬ (isoscelesTableSet α ⊆ closure (billiardTrajectorySet α orb)) := by
  obtain ⟨x₀, hx₀⟩ := nonempty_validInducedBaseSet α
  obtain ⟨orb, horb, _, hinj, hchord, hnonper, hball, hndense⟩ :=
    exists_nonperiodic_not_dense_orbit_at hα hratio hx₀
  exact ⟨orb, horb, hinj, hchord, hnonper, hball, hndense⟩

/-- Outside at most countably many exceptional base angles in `(α_*, 3π/10)`, the billiard
dynamics in the isosceles triangle of base angle `α` admits infinite regular trajectories that are
non-periodic and not everywhere dense. -/
theorem exists_countable_bad_angles_nonperiodic_not_dense_orbit :
    ∃ E ⊆ Ioo criticalBaseAngle (3 * π / 10), E.Countable ∧
      ∀ α ∈ Ioo criticalBaseAngle (3 * π / 10) \ E,
        ∃ orb : ℕ → BilliardPoint,
          IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb ∧
          Function.Injective orb ∧
          Function.Injective
            (fun t : ℕ ↦
              (billiardBoundaryPoint α (orb t), billiardBoundaryPoint α (orb (t + 1)))) ∧
          (∀ p > 0, ∃ t : ℕ, orb (t + p) ≠ orb t) ∧
          (∃ q₀ ∈ isoscelesInteriorSet α, ∃ r > 0,
            Metric.ball q₀ r ⊆ isoscelesInteriorSet α ∧
            Disjoint (Metric.ball q₀ r) (billiardTrajectorySet α orb)) ∧
          ¬ (isoscelesTableSet α ⊆ closure (billiardTrajectorySet α orb)) := by
  let E : Set ℝ := {α ∈ Ioo criticalBaseAngle (3 * π / 10) | ¬ Irrational (billiardRotNum α)}
  have hE_sub : E ⊆ Ioo criticalBaseAngle (3 * π / 10) := fun _ h ↦ h.1
  have hE_cnt : E.Countable := countable_not_irrational_billiardRotNum
  refine ⟨E, hE_sub, hE_cnt, fun α ⟨hα, hnotE⟩ ↦ ?_⟩
  have hirr : Irrational (billiardRotNum α) := by
    by_contra hni
    exact hnotE ⟨hα, hni⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_validInducedBaseSet α
  obtain ⟨orb, horb, _, hinj, hchord, hnonper, hball, hndense⟩ :=
    exists_nonperiodic_not_dense_orbit_of_irrational_rotNum_at hα hirr hx₀
  exact ⟨orb, horb, hinj, hchord, hnonper, hball, hndense⟩

/-- For every `α ∈ (α_*, 3π/10)` such that `α / π` is algebraic and irrational, the isosceles
triangular billiard of base angle `α` admits non-periodic, not everywhere dense trajectories. -/
theorem exists_nonperiodic_not_dense_orbit_of_isAlgebraic_irrational {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    (halg : IsAlgebraic ℚ (α / π)) (hirr : Irrational (α / π)) :
    ∃ orb : ℕ → BilliardPoint,
      IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb ∧
      Function.Injective orb ∧
      Function.Injective
        (fun t : ℕ ↦ (billiardBoundaryPoint α (orb t), billiardBoundaryPoint α (orb (t + 1)))) ∧
      (∀ p > 0, ∃ t : ℕ, orb (t + p) ≠ orb t) ∧
      (∃ q₀ ∈ isoscelesInteriorSet α, ∃ r > 0,
        Metric.ball q₀ r ⊆ isoscelesInteriorSet α ∧
        Disjoint (Metric.ball q₀ r) (billiardTrajectorySet α orb)) ∧
      ¬ (isoscelesTableSet α ⊆ closure (billiardTrajectorySet α orb)) :=
  exists_nonperiodic_not_dense_orbit hα
    (irrational_cosFiveThreeRatio_of_isAlgebraic_irrational halg hirr)

/-- The isosceles triangular billiard with base angle `α = π * √3 / 6` admits non-periodic, not
everywhere dense infinite regular trajectories. -/
theorem exists_nonperiodic_not_dense_orbit_canonicalBaseAngle :
    ∃ orb : ℕ → BilliardPoint,
      IsInfiniteRegularOrbit (isoscelesBilliardGeom canonicalBaseAngle) orb ∧
      Function.Injective orb ∧
      Function.Injective
        (fun t : ℕ ↦
          (billiardBoundaryPoint canonicalBaseAngle (orb t),
            billiardBoundaryPoint canonicalBaseAngle (orb (t + 1)))) ∧
      (∀ p > 0, ∃ t : ℕ, orb (t + p) ≠ orb t) ∧
      (∃ q₀ ∈ isoscelesInteriorSet canonicalBaseAngle, ∃ r > 0,
        Metric.ball q₀ r ⊆ isoscelesInteriorSet canonicalBaseAngle ∧
        Disjoint (Metric.ball q₀ r) (billiardTrajectorySet canonicalBaseAngle orb)) ∧
      ¬ (isoscelesTableSet canonicalBaseAngle ⊆
        closure (billiardTrajectorySet canonicalBaseAngle orb)) :=
  exists_nonperiodic_not_dense_orbit canonicalBaseAngle_mem_Ioo
    irrational_cosFiveThreeRatio_canonicalBaseAngle

end NonPeriodicNonDense

end Papers.arxiv_2406_17734

end
