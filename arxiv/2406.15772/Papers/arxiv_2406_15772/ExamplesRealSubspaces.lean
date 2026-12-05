module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh, "Center
   and radius of a subset of metric space", arXiv:2406.15772 (v1, 2024-06-22),
   https://arxiv.org/abs/2406.15772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Irrational
public import Papers.arxiv_2406_15772.Examples

/-!
# Real Subspace, Zero-Radius, and Concentric Examples

This module formalizes the one-dimensional real-subspace, ray, zero-radius, interior/closure
comparison, and concentric-interval examples from Sections 3 and 6 of Badra and Singh, *Center and
radius of a subset of metric space* (`arXiv:2406.15772v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_15772.example_2_6_real`: frontier, center, radius, and semi-radius of
  `ℚ ∩ [0, π]` inside `(-∞, 0) ∪ (ℚ ∩ [0, π]) ∪ [π, ∞)` and inside `(ℚ ∩ [0, π]) ∪ [π, ∞)`.
- `Papers.arxiv_2406_15772.example_ray_Ici_zero`: non-clopenness, empty center, and infinite
  radius and semi-radius of `[0, ∞) ⊆ ℝ`.
- `Papers.arxiv_2406_15772.example_nat_range_real`,
  `Papers.arxiv_2406_15772.subsetCenter_of_isTotallyDisconnected_real`,
  `Papers.arxiv_2406_15772.subsetRadius_of_isTotallyDisconnected_real`: zero-radius examples for
  `ℕ ⊆ ℝ` and arbitrary totally disconnected subsets of `ℝ`.
- `Papers.arxiv_2406_15772.example_line293_and_979`: comparisons across `A`, `interior A`, and
  `closure A` for `{1 / n | n ≥ 1}`, `ℚ ∩ [0, ∞)`, and `[0, 1)` in `ℝ`.
- `Papers.arxiv_2406_15772.example_3_20_concentric`: concentric symmetric intervals `[-n, n]`
  and `(-m, m)` in `ℝ`.

## Source correspondence

- `arXiv:2406.15772v1`, Section 3 (`\label{2.6}`, line 194, line 212, line 293, Remark at
  line 323).
- `arXiv:2406.15772v1`, Section 6 (`\label{3.20}`, Remark at line 979).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

section RealSubspaceAndZeroRadius

private lemma infEDist_pair_realSub {X : Type*} [PseudoEMetricSpace X] (x a b : X) :
    infEDist x {a, b} = min (edist x a) (edist x b) := by
  rw [Set.insert_eq, infEDist_union, infEDist_singleton, infEDist_singleton]

/-- On the Euclidean subspace
`X = {x : ℝ // x < 0 ∨ (x ∈ Icc 0 Real.pi ∧ ∃ q : ℚ, (q : ℝ) = x) ∨ Real.pi ≤ x}` and its
subspace `Y = {x : X | 0 ≤ x.1}` containing
`A = {x : X | x.1 ∈ Icc 0 Real.pi ∧ ∃ q : ℚ, (q : ℝ) = x.1}`, the set `A` satisfies
`frontier A = {x0, xpi}`, `subsetCenter A = ∅`, `subsetRadius A = ⊤`, and
`subsetSemiRadius A = ENNReal.ofReal (Real.pi / 2)`, whereas `AY = Subtype.val ⁻¹' A` in `Y`
satisfies `frontier AY = {ypi}`, `subsetCenter AY = {y0}`, and
`subsetRadius AY = ENNReal.ofReal Real.pi`. -/
theorem example_2_6_real :
    let P : ℝ → Prop := fun x ↦ x < 0 ∨ (x ∈ Icc 0 Real.pi ∧ ∃ q : ℚ, (q : ℝ) = x) ∨ Real.pi ≤ x
    let X := {x : ℝ // P x}
    let A : Set X := {x | x.1 ∈ Icc 0 Real.pi ∧ ∃ q : ℚ, (q : ℝ) = x.1}
    let Y : Set X := {x | 0 ≤ x.1}
    let AY : Set Y := Subtype.val ⁻¹' A
    have h0 : P 0 := Or.inr (Or.inl ⟨⟨le_rfl, Real.pi_pos.le⟩, 0, Rat.cast_zero⟩)
    have hpi : P Real.pi := Or.inr (Or.inr le_rfl)
    let x0 : X := ⟨0, h0⟩
    let xpi : X := ⟨Real.pi, hpi⟩
    let y0 : Y := ⟨x0, le_refl (0 : ℝ)⟩
    let ypi : Y := ⟨xpi, Real.pi_pos.le⟩
    frontier A = {x0, xpi} ∧
      subsetCenter A = ∅ ∧
      subsetRadius A = ⊤ ∧
      subsetSemiRadius A = ENNReal.ofReal (Real.pi / 2) ∧
      frontier AY = {ypi} ∧
      subsetCenter AY = {y0} ∧
      subsetRadius AY = ENNReal.ofReal Real.pi := by
  intro P X A Y AY h0 hpi x0 xpi y0 ypi
  have hxpi_not_A : xpi ∉ A := by
    rintro ⟨_, q, hq⟩
    exact irrational_pi ⟨q, hq⟩
  have hmem_Ioo_X : ∀ z : X, z.1 ∈ Ioo 0 Real.pi → z ∈ A := by
    intro z hz
    rcases z.2 with hlt0 | hmid | hpi_le
    · linarith [hz.1]
    · exact hmid
    · linarith [hz.2]
  have hx0_fr : x0 ∈ frontier A := by
    refine ⟨subset_closure ⟨⟨le_rfl, Real.pi_pos.le⟩, 0, Rat.cast_zero⟩, fun hint ↦ ?_⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x0 hint
    let y : X := ⟨-(r / 2), Or.inl (by linarith)⟩
    have hyd : dist y x0 < r := by
      change |-(r / 2) - 0| < r
      rw [sub_zero, abs_neg, abs_of_pos (half_pos hr_pos)]
      exact half_lt_self hr_pos
    exact absurd (interior_subset (hr_sub hyd)).1.1 (by dsimp [y]; linarith)
  have hxpi_fr : xpi ∈ frontier A := by
    refine ⟨?_, fun hint ↦ hxpi_not_A (interior_subset hint)⟩
    rw [Metric.mem_closure_iff]
    intro r hr_pos
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt Real.pi_pos (sub_lt_self Real.pi hr_pos))
    have hq0 : 0 ≤ (q : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hq1).le
    refine ⟨⟨q, Or.inr (Or.inl ⟨⟨hq0, hq2.le⟩, q, rfl⟩)⟩, ⟨⟨hq0, hq2.le⟩, q, rfl⟩, ?_⟩
    change |Real.pi - (q : ℝ)| < r
    rw [abs_of_pos (sub_pos.mpr hq2)]
    linarith [lt_of_le_of_lt (le_max_right (0 : ℝ) (Real.pi - r)) hq1]
  have hfrA : frontier A = {x0, xpi} := by
    refine subset_antisymm ?_ ?_
    · intro x ⟨hx_cl, hx_nint⟩
      by_cases hx_neg : x.1 < 0
      · exfalso
        obtain ⟨z, hz_lt, hzA⟩ := _root_.mem_closure_iff.mp hx_cl _
          (isOpen_Iio.preimage continuous_subtype_val) hx_neg
        exact absurd hzA.1.1 (not_le_of_gt hz_lt)
      · push Not at hx_neg
        by_cases hx_gt : Real.pi < x.1
        · exfalso
          obtain ⟨z, hz_gt, hzA⟩ := _root_.mem_closure_iff.mp hx_cl _
            (isOpen_Ioi.preimage continuous_subtype_val) hx_gt
          exact absurd hzA.1.2 (not_le_of_gt hz_gt)
        · push Not at hx_gt
          rcases eq_or_lt_of_le hx_neg with hx0_eq | hx0_lt
          · exact Or.inl (Subtype.ext hx0_eq.symm)
          · rcases eq_or_lt_of_le hx_gt with hxpi_eq | hxpi_lt
            · exact Or.inr (Subtype.ext hxpi_eq)
            · exfalso
              apply hx_nint
              exact mem_interior.mpr ⟨Subtype.val ⁻¹' Ioo 0 Real.pi,
                fun z hz ↦ hmem_Ioo_X z hz, isOpen_Ioo.preimage continuous_subtype_val,
                ⟨hx0_lt, hxpi_lt⟩⟩
    · rintro x (rfl | rfl) <;> assumption
  have hdistA : ∀ x ∈ A, infEDist x (frontier A) = ENNReal.ofReal (min x.1 (Real.pi - x.1)) := by
    intro x hx
    rw [hfrA, infEDist_pair_realSub, ENNReal.ofReal_min]
    have hx0 : edist x x0 = ENNReal.ofReal x.1 := by
      rw [edist_dist]; change ENNReal.ofReal (dist x.1 0) = ENNReal.ofReal x.1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1.1]
    have hxpi : edist x xpi = ENNReal.ofReal (Real.pi - x.1) := by
      rw [edist_dist]; change ENNReal.ofReal (dist x.1 Real.pi) = ENNReal.ofReal (Real.pi - x.1)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1.2), neg_sub]
    rw [hx0, hxpi]
  have hdistA_lt : ∀ x ∈ A, infEDist x (frontier A) < ENNReal.ofReal (Real.pi / 2) := by
    intro x hx
    rw [hdistA x hx]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity [Real.pi_pos])).mpr ?_
    have hne : x.1 ≠ Real.pi / 2 := by
      intro heq
      obtain ⟨q, hq⟩ := hx.2
      exact irrational_pi ⟨2 * q, by push_cast; linarith⟩
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact min_lt_of_left_lt h1
    · exact min_lt_of_right_lt (by linarith)
  have hsradA_le : subsetSemiRadius A ≤ ENNReal.ofReal (Real.pi / 2) :=
    subsetSemiRadius_le_iff.mpr fun x hx ↦ (hdistA_lt x hx).le
  have hsradA_ge : ENNReal.ofReal (Real.pi / 2) ≤ subsetSemiRadius A := by
    refine le_of_forall_lt fun r hr ↦ ?_
    rcases ENNReal.lt_iff_exists_real_btwn.mp hr with ⟨t, _, hrt, ht⟩
    have ht_lt : t < Real.pi / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity [Real.pi_pos])).mp ht
    obtain ⟨q, hq1, hq2⟩ :=
      exists_rat_btwn (max_lt (by positivity [Real.pi_pos] : (0 : ℝ) < Real.pi / 2) ht_lt)
    have hq0 : 0 ≤ (q : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hq1).le
    have hqpi : (q : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
    let xq : X := ⟨q, Or.inr (Or.inl ⟨⟨hq0, hqpi⟩, q, rfl⟩)⟩
    have hxqA : xq ∈ A := ⟨⟨hq0, hqpi⟩, q, rfl⟩
    have ht_le : t ≤ min (q : ℝ) (Real.pi - q) :=
      le_min (lt_of_le_of_lt (le_max_right _ _) hq1).le (by linarith)
    refine hrt.trans_le ((ENNReal.ofReal_le_ofReal ht_le).trans ?_)
    rw [← hdistA xq hxqA]
    exact infEDist_le_subsetSemiRadius hxqA
  have hsradA_eq : subsetSemiRadius A = ENNReal.ofReal (Real.pi / 2) :=
    le_antisymm hsradA_le hsradA_ge
  have hcentA : subsetCenter A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_subsetCenter_iff] at hx
    have hlt := hdistA_lt x hx.1
    rw [← hsradA_eq] at hlt
    obtain ⟨y, hy, hy_gt⟩ : ∃ y ∈ A, infEDist x (frontier A) < infEDist y (frontier A) := by
      by_contra hno
      push Not at hno
      exact (subsetSemiRadius_le_iff.mpr hno).not_gt hlt
    exact hy_gt.not_ge (hx.2 y hy)
  have hypi_fr : ypi ∈ frontier AY := by
    refine ⟨?_, fun hint ↦ hxpi_not_A (interior_subset hint : ypi ∈ AY)⟩
    rw [Metric.mem_closure_iff]
    intro r hr_pos
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt Real.pi_pos (sub_lt_self Real.pi hr_pos))
    have hq0 : 0 ≤ (q : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hq1).le
    let xq : X := ⟨q, Or.inr (Or.inl ⟨⟨hq0, hq2.le⟩, q, rfl⟩)⟩
    refine ⟨⟨xq, hq0⟩, ⟨⟨hq0, hq2.le⟩, q, rfl⟩, ?_⟩
    change |Real.pi - (q : ℝ)| < r
    rw [abs_of_pos (sub_pos.mpr hq2)]
    linarith [lt_of_le_of_lt (le_max_right (0 : ℝ) (Real.pi - r)) hq1]
  have hfrAY : frontier AY = {ypi} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr hypi_fr)
    intro y ⟨hy_cl, hy_nint⟩
    by_cases hy_gt : Real.pi < y.1.1
    · exfalso
      have hopen : IsOpen ((fun z : Y ↦ z.1.1) ⁻¹' Ioi Real.pi) :=
        isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_subtype_val)
      obtain ⟨z, hz_gt, hzAY⟩ := _root_.mem_closure_iff.mp hy_cl _ hopen hy_gt
      exact absurd hzAY.1.2 (not_le_of_gt hz_gt)
    · push Not at hy_gt
      rcases eq_or_lt_of_le hy_gt with hypi_eq | hy_lt
      · exact Subtype.ext (Subtype.ext hypi_eq)
      · exfalso
        apply hy_nint
        have hopen : IsOpen ((fun z : Y ↦ z.1.1) ⁻¹' Iio Real.pi) :=
          isOpen_Iio.preimage (continuous_subtype_val.comp continuous_subtype_val)
        refine mem_interior.mpr ⟨_, fun z hz ↦ ?_, hopen, hy_lt⟩
        rcases z.1.2 with hz_neg | hmid | hz_pi
        · exact absurd hz_neg (not_lt_of_ge z.2)
        · exact hmid
        · exact absurd hz (not_lt_of_ge hz_pi)
  have hdistAY : ∀ y ∈ AY, infEDist y (frontier AY) = ENNReal.ofReal (Real.pi - y.1.1) := by
    intro y hy
    rw [hfrAY, infEDist_singleton, edist_dist]
    change ENNReal.ofReal (dist y.1.1 Real.pi) = ENNReal.ofReal (Real.pi - y.1.1)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.1.2), neg_sub]
  have hy0_mem : y0 ∈ AY := ⟨⟨le_rfl, Real.pi_pos.le⟩, 0, Rat.cast_zero⟩
  have hcentAY : subsetCenter AY = {y0} := by
    ext y
    rw [mem_subsetCenter_iff, mem_singleton_iff]
    constructor
    · intro hy
      by_contra hne
      have hy0_pos : 0 < y.1.1 :=
        lt_of_le_of_ne hy.1.1.1 fun h0_eq ↦ hne (Subtype.ext (Subtype.ext h0_eq.symm))
      have hmax := hy.2 y0 hy0_mem
      rw [hdistAY y hy.1, hdistAY y0 hy0_mem] at hmax
      have hy0_eq : y0.1.1 = 0 := rfl
      have hlt : ENNReal.ofReal (Real.pi - y.1.1) < ENNReal.ofReal (Real.pi - y0.1.1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith [Real.pi_pos] : 0 < Real.pi - y0.1.1)).mpr
          (by linarith [hy0_pos])
      exact hlt.not_ge hmax
    · rintro rfl
      refine ⟨hy0_mem, fun z hz ↦ ?_⟩
      rw [hdistAY y0 hy0_mem, hdistAY z hz]
      exact ENNReal.ofReal_le_ofReal (by dsimp [y0, x0]; linarith [hz.1.1])
  have hradAY : subsetRadius AY = ENNReal.ofReal Real.pi := by
    have hm : y0 ∈ subsetCenter AY := by rw [hcentAY]; rfl
    rw [subsetRadius_eq_infEDist_of_mem hm, hdistAY y0 hy0_mem]
    simp [y0, x0]
  exact ⟨hfrA, hcentA, subsetRadius_eq_top_of_center_empty hcentA, hsradA_eq,
    hfrAY, hcentAY, hradAY⟩

/-- In `ℝ`, the closed ray `Ici (0 : ℝ)` is not clopen, yet `subsetCenter (Ici 0) = ∅`,
`subsetRadius (Ici 0) = ⊤`, and `subsetSemiRadius (Ici 0) = ⊤`. -/
theorem example_ray_Ici_zero :
    ¬ IsClopen (Ici (0 : ℝ)) ∧
      subsetCenter (Ici (0 : ℝ)) = ∅ ∧
      subsetRadius (Ici (0 : ℝ)) = ⊤ ∧
      subsetSemiRadius (Ici (0 : ℝ)) = ⊤ := by
  have hnclop : ¬ IsClopen (Ici (0 : ℝ)) := by
    intro hcl
    have hfr : frontier (Ici (0 : ℝ)) = ∅ := isClopen_iff_frontier_eq_empty.mp hcl
    rw [frontier_Ici] at hfr
    exact singleton_ne_empty 0 hfr
  have hcent : subsetCenter (Ici (0 : ℝ)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_subsetCenter_iff] at ha
    have ha0 : 0 ≤ a := ha.1
    have h := ha.2 (a + 1) (by linarith : 0 ≤ a + 1)
    rw [frontier_Ici, infEDist_singleton, infEDist_singleton,
      edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      sub_zero, sub_zero, abs_of_nonneg ha0, abs_of_nonneg (by linarith)] at h
    exact h.not_gt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  have hrad : subsetRadius (Ici (0 : ℝ)) = ⊤ := subsetRadius_eq_top_of_center_empty hcent
  have hsrad : subsetSemiRadius (Ici (0 : ℝ)) = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨t, _, hrt, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
    have ht0 : 0 ≤ max t 0 := le_max_right _ _
    have hmem : max t 0 ∈ Ici (0 : ℝ) := ht0
    refine hrt.trans_le ((ENNReal.ofReal_le_ofReal (le_max_left t 0)).trans ?_)
    calc
      ENNReal.ofReal (max t 0) = infEDist (max t 0) (frontier (Ici (0 : ℝ))) := by
        rw [frontier_Ici, infEDist_singleton, edist_dist, Real.dist_eq,
          sub_zero, abs_of_nonneg ht0]
      _ ≤ subsetSemiRadius (Ici (0 : ℝ)) := infEDist_le_subsetSemiRadius hmem
  exact ⟨hnclop, hcent, hrad, hsrad⟩

/-- In `ℝ`, `Set.range (Nat.cast : ℕ → ℝ)` has empty interior, so its center equals
`Set.range (Nat.cast : ℕ → ℝ)` and its radius is `0`. -/
theorem example_nat_range_real :
    subsetCenter (Set.range (Nat.cast : ℕ → ℝ)) = Set.range (Nat.cast : ℕ → ℝ) ∧
      subsetRadius (Set.range (Nat.cast : ℕ → ℝ)) = 0 := by
  have hint : interior (Set.range (Nat.cast : ℕ → ℝ)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨n, rfl⟩ := interior_subset hx
    let d := min (r / 2) (1 / 2)
    have hd_pos : 0 < d := by positivity
    have hd_lt1 : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hy_ball : (n : ℝ) + d ∈ Metric.ball (n : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    obtain ⟨m, hm⟩ := interior_subset (hr_sub hy_ball)
    have hlt : (n : ℝ) < m := by linarith
    have hgt : (m : ℝ) < (n : ℝ) + 1 := by linarith
    have hn_lt_m : n < m := Nat.cast_lt.mp hlt
    have hm_lt_n1 : m < n + 1 := by exact_mod_cast hgt
    omega
  exact ⟨subsetCenter_of_interior_eq_empty hint,
    subsetRadius_of_interior_eq_empty (Set.range_nonempty _) hint⟩

/-- Any totally disconnected subset `A` of `ℝ` has empty interior and satisfies
`subsetCenter A = A`. -/
theorem subsetCenter_of_isTotallyDisconnected_real {A : Set ℝ} (hA : IsTotallyDisconnected A) :
    interior A = ∅ ∧ subsetCenter A = A := by
  have hint : interior A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hIoo_sub : Ioo (x - r) (x + r) ⊆ A := by
      intro y hy
      refine interior_subset (hr_sub ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsub := hA (Ioo (x - r) (x + r)) hIoo_sub isPreconnected_Ioo
    have hx1 : x - r / 2 ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
    have hx2 : x + r / 2 ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
    linarith [hsub hx1 hx2]
  exact ⟨hint, subsetCenter_of_interior_eq_empty hint⟩

/-- Any nonempty totally disconnected subset `A` of `ℝ` satisfies `subsetRadius A = 0`. -/
theorem subsetRadius_of_isTotallyDisconnected_real {A : Set ℝ} (hne : A.Nonempty)
    (hA : IsTotallyDisconnected A) : subsetRadius A = 0 := by
  exact subsetRadius_of_interior_eq_empty hne (subsetCenter_of_isTotallyDisconnected_real hA).1

/-- Comparison of interiors, closures, centers, and radii across `S`, `interior S`, and `closure S`
in `ℝ` for `A = {x | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ)}`, `B = {x | 0 ≤ x ∧ ∃ q : ℚ, (q : ℝ) = x}`,
and `C = Ico 0 1`. -/
theorem example_line293_and_979 :
    let A : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ)}
    let B : Set ℝ := {x | 0 ≤ x ∧ ∃ q : ℚ, (q : ℝ) = x}
    let C : Set ℝ := Ico 0 1
    interior A = ∅ ∧ closure A = insert 0 A ∧
      subsetCenter (interior A) = ∅ ∧ subsetCenter A = A ∧ subsetCenter (closure A) = closure A ∧
      subsetRadius (interior A) = ⊤ ∧ subsetRadius A = 0 ∧ subsetRadius (closure A) = 0 ∧
      interior B = ∅ ∧ closure B = Ici 0 ∧
      subsetCenter (interior B) = ∅ ∧ subsetCenter B = B ∧ subsetCenter (closure B) = ∅ ∧
      subsetRadius B = 0 ∧ subsetRadius (interior B) = ⊤ ∧ subsetRadius (closure B) = ⊤ ∧
      subsetRadius C = ENNReal.ofReal (1 / 2) ∧
      subsetRadius (interior C) = ENNReal.ofReal (1 / 2) ∧
      subsetRadius (closure C) = ENNReal.ofReal (1 / 2) := by
  intro A B C
  have hcl_A_int : interior (insert (0 : ℝ) A) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨w, hw_irr, hw1, hw2⟩ := exists_irrational_btwn (sub_lt_self x hr_pos)
    have hw_ball : w ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    rcases interior_subset (hr_sub hw_ball) with rfl | ⟨n, _, rfl⟩
    · exact hw_irr ⟨0, Rat.cast_zero⟩
    · exact hw_irr ⟨(n : ℚ)⁻¹, by push_cast; rw [one_div]⟩
  have hint_A : interior A = ∅ :=
    subset_empty_iff.mp ((interior_mono (subset_insert 0 A)).trans_eq hcl_A_int)
  have hcl_A : closure A = insert 0 A := by
    refine subset_antisymm ?_ ?_
    · intro x hx_cl
      by_contra hx
      rw [mem_insert_iff, not_or] at hx
      have hx_open : ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ Disjoint U A := by
        by_cases hx0 : x < 0
        · refine ⟨Iio 0, isOpen_Iio, hx0, disjoint_left.mpr fun y hy hyA ↦ ?_⟩
          rcases hyA with ⟨n, _, hyn⟩
          have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
          linarith [show y < 0 from hy, hyn]
        · push Not at hx0
          have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx.1)
          by_cases hx1 : 1 < x
          · refine ⟨Ioi 1, isOpen_Ioi, hx1, disjoint_left.mpr fun y hy hyA ↦ ?_⟩
            rcases hyA with ⟨n, hn1, hyn⟩
            have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hn1
            linarith [show 1 < y from hy, hyn]
          · push Not at hx1
            let n := Nat.floor (1 / x)
            have hn1 : 1 ≤ n := Nat.le_floor (by simpa using one_le_one_div hx_pos hx1)
            have hn_le : (n : ℝ) ≤ 1 / x := Nat.floor_le (by positivity)
            have hlt_n1 : 1 / x < (n : ℝ) + 1 := Nat.lt_floor_add_one (1 / x)
            have hxn_lt : x < 1 / (n : ℝ) := by
              have hle : x ≤ 1 / (n : ℝ) := (le_one_div (by positivity) hx_pos).mp hn_le
              exact lt_of_le_of_ne hle fun h ↦ hx.2 ⟨n, hn1, h⟩
            have hxn1_lt : 1 / ((n : ℝ) + 1) < x :=
              (one_div_lt hx_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hlt_n1
            refine ⟨Ioo (1 / ((n : ℝ) + 1)) (1 / n), isOpen_Ioo, ⟨hxn1_lt, hxn_lt⟩,
              disjoint_left.mpr fun y hy hyA ↦ ?_⟩
            rcases hyA with ⟨k, hk1, rfl⟩
            have hk_pos : (0 : ℝ) < k := by positivity
            have hk_gt : (n : ℝ) < k := (one_div_lt_one_div hk_pos (by positivity)).mp hy.2
            have hk_lt : (k : ℝ) < (n : ℝ) + 1 :=
              (one_div_lt_one_div (by positivity) hk_pos).mp hy.1
            have h1 : n < k := by exact_mod_cast hk_gt
            have h2 : k < n + 1 := by exact_mod_cast hk_lt
            omega
      obtain ⟨U, hU, hxU, hdisj⟩ := hx_open
      obtain ⟨y, hyU, hyA⟩ := _root_.mem_closure_iff.mp hx_cl U hU hxU
      exact hdisj.notMem_of_mem_left hyU hyA
    · refine insert_subset ?_ subset_closure
      rw [Metric.mem_closure_iff]
      intro r hr_pos
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
      let m := max n 1
      have hm1 : 1 ≤ m := le_max_right n 1
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm_gt : 1 / r < m := hn.trans_le (Nat.cast_le.mpr (le_max_left n 1))
      refine ⟨1 / (m : ℝ), ⟨m, hm1, rfl⟩, ?_⟩
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
      exact (one_div_lt hr_pos hm_pos).mp hm_gt
  have hcent_A : subsetCenter A = A := subsetCenter_of_interior_eq_empty hint_A
  have hrad_A : subsetRadius A = 0 :=
    subsetRadius_of_interior_eq_empty ⟨1, 1, le_rfl, by norm_num⟩ hint_A
  have hcent_clA : subsetCenter (closure A) = closure A := by
    rw [hcl_A]
    exact subsetCenter_of_interior_eq_empty hcl_A_int
  have hrad_clA : subsetRadius (closure A) = 0 := by
    rw [hcl_A]
    exact subsetRadius_of_interior_eq_empty ⟨0, mem_insert 0 A⟩ hcl_A_int
  have hint_B : interior B = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨w, hw_irr, hw1, hw2⟩ := exists_irrational_btwn (sub_lt_self x hr_pos)
    have hw_ball : w ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨_, q, hq⟩ := interior_subset (hr_sub hw_ball)
    exact hw_irr ⟨q, hq⟩
  have hcl_B : closure B = Ici 0 := by
    refine subset_antisymm (isClosed_Ici.closure_subset_iff.mpr fun _ hx ↦ hx.1) ?_
    intro x hx
    rw [Metric.mem_closure_iff]
    intro r hr_pos
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (show x - r < x + r by linarith)
      (by linarith [show (0 : ℝ) ≤ x from hx] : (0 : ℝ) < x + r))
    have hq_nonneg : 0 ≤ (q : ℝ) := (lt_of_le_of_lt (le_max_right _ _) hq1).le
    have hq_gt : x - r < (q : ℝ) := lt_of_le_of_lt (le_max_left (x - r) (0 : ℝ)) hq1
    refine ⟨q, ⟨hq_nonneg, q, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hcent_B : subsetCenter B = B := subsetCenter_of_interior_eq_empty hint_B
  have hrad_B : subsetRadius B = 0 :=
    subsetRadius_of_interior_eq_empty ⟨0, le_rfl, 0, Rat.cast_zero⟩ hint_B
  have hray := example_ray_Ici_zero
  have hrad_C : subsetRadius C = ENNReal.ofReal (1 / 2) := by
    simpa [one_div] using subsetRadius_Ico_real (zero_lt_one' ℝ)
  have hrad_intC : subsetRadius (interior C) = ENNReal.ofReal (1 / 2) := by
    rw [interior_Ico]
    simpa [one_div] using subsetRadius_Ioo_real (zero_lt_one' ℝ)
  have hrad_clC : subsetRadius (closure C) = ENNReal.ofReal (1 / 2) := by
    rw [closure_Ico zero_ne_one]
    simpa [one_div] using subsetRadius_Icc_real (zero_lt_one' ℝ)
  refine ⟨hint_A, hcl_A, ?_, hcent_A, hcent_clA, ?_, hrad_A, hrad_clA,
    hint_B, hcl_B, ?_, hcent_B, ?_, hrad_B, ?_, ?_, hrad_C, hrad_intC, hrad_clC⟩
  · simp [hint_A]
  · simp [hint_A]
  · simp [hint_B]
  · simp [hcl_B, hray.2.1]
  · simp [hint_B]
  · simp [hcl_B, hray.2.2.1]

/-- In `ℝ`, the symmetric intervals `Icc (-2) 2` and `Icc (-1) 1` are concentric with center `{0}`
and radii `ENNReal.ofReal 2` and `ENNReal.ofReal 1`, and for all `n, m > 0`, `Icc (-n) n` and
`Ioo (-m) m` (as well as `Icc (-n) n` and `Icc (-m) m`, and `Ioo (-n) n` and `Ioo (-m) m`) are
concentric. -/
theorem example_3_20_concentric :
    AreConcentric (Icc (-2 : ℝ) 2) (Icc (-1 : ℝ) 1) ∧
      subsetCenter (Icc (-2 : ℝ) 2) = {0} ∧
      subsetRadius (Icc (-2 : ℝ) 2) = ENNReal.ofReal 2 ∧
      subsetRadius (Icc (-1 : ℝ) 1) = ENNReal.ofReal 1 ∧
      (∀ {n m : ℝ}, 0 < n → 0 < m →
        AreConcentric (Icc (-n) n) (Ioo (-m) m) ∧
          AreConcentric (Icc (-n) n) (Icc (-m) m) ∧
          AreConcentric (Ioo (-n) n) (Ioo (-m) m)) := by
  have hc_icc : ∀ {r : ℝ}, 0 < r → subsetCenter (Icc (-r) r) = {0} := fun {r} hr ↦ by
    rw [subsetCenter_Icc_real (by linarith : -r < r), neg_add_cancel, zero_div]
  have hc_ioo : ∀ {r : ℝ}, 0 < r → subsetCenter (Ioo (-r) r) = {0} := fun {r} hr ↦ by
    rw [subsetCenter_Ioo_real (by linarith : -r < r), neg_add_cancel, zero_div]
  have hc2 : subsetCenter (Icc (-2 : ℝ) 2) = {0} := hc_icc (by norm_num)
  have hr2 : subsetRadius (Icc (-2 : ℝ) 2) = ENNReal.ofReal 2 := by
    rw [subsetRadius_Icc_real (by norm_num : (-2 : ℝ) < 2)]; norm_num
  have hr1 : subsetRadius (Icc (-1 : ℝ) 1) = ENNReal.ofReal 1 := by
    rw [subsetRadius_Icc_real (by norm_num : (-1 : ℝ) < 1)]; norm_num
  refine ⟨areConcentric_iff.mpr ⟨by rw [hc2]; exact singleton_nonempty 0,
      hc2.trans (hc_icc one_pos).symm⟩,
    hc2, hr2, hr1, fun {n m} hn hm ↦ ?_⟩
  exact ⟨areConcentric_iff.mpr ⟨by rw [hc_icc hn]; exact singleton_nonempty 0,
      (hc_icc hn).trans (hc_ioo hm).symm⟩,
    areConcentric_iff.mpr ⟨by rw [hc_icc hn]; exact singleton_nonempty 0,
      (hc_icc hn).trans (hc_icc hm).symm⟩,
    areConcentric_iff.mpr ⟨by rw [hc_ioo hn]; exact singleton_nonempty 0,
      (hc_ioo hn).trans (hc_ioo hm).symm⟩⟩

end RealSubspaceAndZeroRadius

end Papers.arxiv_2406_15772
