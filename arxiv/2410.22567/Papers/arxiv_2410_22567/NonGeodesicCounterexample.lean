module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Li, Mattia Magnabosco, Timo Schultz, "Metric conditions that guarantee existence and
uniqueness of Optimal Transport maps", arXiv:2410.22567 (2024),
https://arxiv.org/abs/2410.22567v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_22567.DenselyScattered
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Papers.arxiv_2410_22567.NonBranching

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

/-!
# Verified Counterexample for Omitting `[IsGeodesicSpace X]`

This module provides the verified counterexample `erratum_nongeodesic_not_inducedByMap` on
`NonGeoSpace = ([0, 1] × {0}) ∪ {(-10, 1), (-10, 0)} ⊂ ℝ²` showing that `[IsGeodesicSpace X]`
cannot be omitted from Theorem 1.2 (`thm:main2`, `main.tex:216–218`), Theorem 3.8
(`thm:NonBranch+ DenselyScattered -> !OTM`, `main.tex:749–878`), or Corollary 3.10
(`cor:final`, `main.tex:882–885`).

## Main declarations

In namespace `Papers.arxiv_2410_22567`:

- `NonGeoSpace`
- `erratum_nongeodesic_not_inducedByMap`
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2410_22567

/-! ### 4. Erratum 4: Omitting `[IsGeodesicSpace X]` in `thm:main2` and `cor:final` -/

section ErratumNonGeodesic

/-- Embeds `x : ℝ` as `(x, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def nonGeoSeg (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, 0]

/-- First isolated target point `(-10, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def nonGeoY1 : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-10, 1]

/-- Second isolated target point `(-10, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def nonGeoY2 : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-10, 0]

/-- Underlying subset `([0, 1] × {0}) ∪ {(-10, 1), (-10, 0)}` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def nonGeoSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  (nonGeoSeg '' Icc (0 : ℝ) 1) ∪ {nonGeoY1, nonGeoY2}

/-- Compact Polish subset `([0, 1] × {0}) ∪ {(-10, 1), (-10, 0)}` of `ℝ²` used to show that
`[IsGeodesicSpace X]` cannot be omitted from Theorem `thm:main2`, Theorem
`thm:NonBranch+ DenselyScattered -> !OTM`, or Corollary `cor:final`. -/
abbrev NonGeoSpace : Type := nonGeoSet

private lemma continuous_nonGeoSeg : Continuous nonGeoSeg := by
  have h : Continuous (fun x : ℝ ↦ (![x, 0] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp h

private lemma isCompact_nonGeoSet : IsCompact nonGeoSet :=
  (isCompact_Icc.image continuous_nonGeoSeg).union
    ((isCompact_singleton (x := nonGeoY1)).union (isCompact_singleton (x := nonGeoY2)))

private lemma isClosed_nonGeoSet : IsClosed nonGeoSet :=
  isCompact_nonGeoSet.isClosed

lemma nonGeoSeg_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : nonGeoSeg x ∈ nonGeoSet :=
  Or.inl ⟨x, hx, rfl⟩

lemma nonGeoY1_mem : nonGeoY1 ∈ nonGeoSet :=
  Or.inr (Or.inl rfl)

lemma nonGeoY2_mem : nonGeoY2 ∈ nonGeoSet :=
  Or.inr (Or.inr rfl)

private lemma dist_nonGeoSeg_nonGeoSeg (x y : ℝ) :
    dist (nonGeoSeg x) (nonGeoSeg y) = |x - y| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simpa [nonGeoSeg, Fin.sum_univ_two] using Real.sqrt_sq_eq_abs (x - y)

private lemma dist_nonGeoSeg_nonGeoY2 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    dist (nonGeoSeg x) nonGeoY2 = 10 + x := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simpa [nonGeoSeg, nonGeoY2, Fin.sum_univ_two, add_comm 10 x] using
    Real.sqrt_sq (by linarith [hx.1] : 0 ≤ x + 10)

private lemma dist_nonGeoSeg_nonGeoY1_sq (x : ℝ) :
    dist (nonGeoSeg x) nonGeoY1 ^ 2 = (10 + x) ^ 2 + 1 := by
  suffices h : √((x + 10) ^ 2 + 1) ^ 2 = (10 + x) ^ 2 + 1 by
    simpa [dist_eq_norm, EuclideanSpace.norm_eq, nonGeoSeg, nonGeoY1, Fin.sum_univ_two] using h
  rw [Real.sq_sqrt (by positivity)]
  ring

private lemma dist_nonGeoSeg_nonGeoY1_gt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    10 + x < dist (nonGeoSeg x) nonGeoY1 := by
  have hsq : (10 + x) ^ 2 < dist (nonGeoSeg x) nonGeoY1 ^ 2 := by
    rw [dist_nonGeoSeg_nonGeoY1_sq]; linarith
  exact (sq_lt_sq₀ (by linarith [hx.1]) dist_nonneg).mp hsq

private lemma dist_nonGeoY1_nonGeoY2 : dist nonGeoY1 nonGeoY2 = 1 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [nonGeoY1, nonGeoY2, Fin.sum_univ_two]

private lemma nonGeoSpace_cases (p : NonGeoSpace) :
    (∃ x, ∃ (hx : x ∈ Icc (0 : ℝ) 1), p = ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩) ∨
      p = ⟨nonGeoY1, nonGeoY1_mem⟩ ∨ p = ⟨nonGeoY2, nonGeoY2_mem⟩ := by
  rcases p with ⟨v, hv⟩
  rcases hv with ⟨x, hx, rfl⟩ | (rfl | rfl)
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma nonGeoSpace_dist_lt_or_ge {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (p : NonGeoSpace) :
    dist (⟨nonGeoSeg x₀, nonGeoSeg_mem hx₀⟩ : NonGeoSpace) p ≤ 1 ∨
      10 ≤ dist (⟨nonGeoSeg x₀, nonGeoSeg_mem hx₀⟩ : NonGeoSpace) p := by
  rcases nonGeoSpace_cases p with ⟨x, hx, rfl⟩ | rfl | rfl
  · left
    change dist (nonGeoSeg x₀) (nonGeoSeg x) ≤ 1
    rw [dist_nonGeoSeg_nonGeoSeg]
    exact abs_sub_le_iff.mpr ⟨by linarith [hx₀.2, hx.1], by linarith [hx₀.1, hx.2]⟩
  · right
    change 10 ≤ dist (nonGeoSeg x₀) nonGeoY1
    linarith [dist_nonGeoSeg_nonGeoY1_gt hx₀, hx₀.1]
  · right
    change 10 ≤ dist (nonGeoSeg x₀) nonGeoY2
    rw [dist_nonGeoSeg_nonGeoY2 hx₀]
    linarith [hx₀.1]

private lemma nonGeoSpace_not_isGeodesicSpace : ¬ IsGeodesicSpace NonGeoSpace := by
  intro hgeo
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := IsGeodesicSpace.exists_mem_geodesicPaths
    (⟨nonGeoSeg 0, nonGeoSeg_mem (by norm_num)⟩ : NonGeoSpace)
    ⟨nonGeoY2, nonGeoY2_mem⟩
  have hγ' := mem_geodesicPaths_iff.mp hγ
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hdist_mid : dist (⟨nonGeoSeg 0, nonGeoSeg_mem (by norm_num)⟩ : NonGeoSpace) (γ mid) = 5 := by
    rw [← hγ0, hγ' 0 mid, hγ0, hγ1]
    have h02 : dist (⟨nonGeoSeg 0, nonGeoSeg_mem (by norm_num)⟩ : NonGeoSpace)
        ⟨nonGeoY2, nonGeoY2_mem⟩ = 10 := by
      change dist (nonGeoSeg 0) nonGeoY2 = 10
      rw [dist_nonGeoSeg_nonGeoY2 (by norm_num)]; ring
    rw [h02]
    simp [mid]; norm_num
  rcases nonGeoSpace_dist_lt_or_ge (by norm_num : (0 : ℝ) ∈ Icc 0 1) (γ mid) with hle | hge <;>
    linarith

private lemma dist_y1_seg_gt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    10 < dist (⟨nonGeoY1, nonGeoY1_mem⟩ : NonGeoSpace) ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩ := by
  change 10 < dist nonGeoY1 (nonGeoSeg x)
  rw [dist_comm]; linarith [dist_nonGeoSeg_nonGeoY1_gt hx, hx.1]

private lemma dist_y2_seg_gt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    10 ≤ dist (⟨nonGeoY2, nonGeoY2_mem⟩ : NonGeoSpace) ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩ := by
  change 10 ≤ dist nonGeoY2 (nonGeoSeg x)
  rw [dist_comm, dist_nonGeoSeg_nonGeoY2 hx]; linarith [hx.1]

private lemma ball_y1_sub {s : ℝ} (hs : s ≤ 1) :
    ball (⟨nonGeoY1, nonGeoY1_mem⟩ : NonGeoSpace) s ⊆ {⟨nonGeoY1, nonGeoY1_mem⟩} := by
  intro q hq
  rw [mem_singleton_iff]
  rcases nonGeoSpace_cases q with ⟨x, hx, rfl⟩ | rfl | rfl
  · exfalso; have := mem_ball.mp hq; rw [dist_comm] at this; linarith [dist_y1_seg_gt hx]
  · rfl
  · exfalso; have h1 : dist nonGeoY2 nonGeoY1 < s := mem_ball.mp hq
    rw [dist_comm, dist_nonGeoY1_nonGeoY2] at h1; linarith

private lemma ball_y2_sub {s : ℝ} (hs : s ≤ 1) :
    ball (⟨nonGeoY2, nonGeoY2_mem⟩ : NonGeoSpace) s ⊆ {⟨nonGeoY2, nonGeoY2_mem⟩} := by
  intro q hq
  rw [mem_singleton_iff]
  rcases nonGeoSpace_cases q with ⟨x, hx, rfl⟩ | rfl | rfl
  · exfalso; have := mem_ball.mp hq; rw [dist_comm] at this; linarith [dist_y2_seg_gt hx]
  · exfalso; have h1 : dist nonGeoY1 nonGeoY2 < s := mem_ball.mp hq
    rw [dist_nonGeoY1_nonGeoY2] at h1; linarith
  · rfl

private lemma seg_of_dist_eq {xa : ℝ} (hxa : xa ∈ Icc (0 : ℝ) 1) {b c : NonGeoSpace}
    (hbc : b ≠ c) (heq : dist (⟨nonGeoSeg xa, nonGeoSeg_mem hxa⟩ : NonGeoSpace) b =
      dist (⟨nonGeoSeg xa, nonGeoSeg_mem hxa⟩ : NonGeoSpace) c) :
    (∃ xb, ∃ (hxb : xb ∈ Icc (0 : ℝ) 1), b = ⟨nonGeoSeg xb, nonGeoSeg_mem hxb⟩) ∧
      (∃ xc, ∃ (hxc : xc ∈ Icc (0 : ℝ) 1), c = ⟨nonGeoSeg xc, nonGeoSeg_mem hxc⟩) := by
  have no_y : ∀ p q : NonGeoSpace,
      dist (⟨nonGeoSeg xa, nonGeoSeg_mem hxa⟩ : NonGeoSpace) p =
        dist (⟨nonGeoSeg xa, nonGeoSeg_mem hxa⟩ : NonGeoSpace) q →
      p ≠ q → p ≠ ⟨nonGeoY1, nonGeoY1_mem⟩ ∧ p ≠ ⟨nonGeoY2, nonGeoY2_mem⟩ := by
    intro p q hpq hpne
    have hq_le : dist (⟨nonGeoSeg xa, nonGeoSeg_mem hxa⟩ : NonGeoSpace) q ≤ 1 ∨
        10 ≤ dist (⟨nonGeoSeg xa, nonGeoSeg_mem hxa⟩ : NonGeoSpace) q :=
      nonGeoSpace_dist_lt_or_ge hxa q
    refine ⟨?_, ?_⟩
    · rintro rfl
      rcases nonGeoSpace_cases q with ⟨xq, hxq, rfl⟩ | rfl | rfl
      · rcases hq_le with hq1 | _
        · have := dist_y1_seg_gt hxa; rw [dist_comm] at this; linarith
        · change dist (nonGeoSeg xa) nonGeoY1 = dist (nonGeoSeg xa) (nonGeoSeg xq) at hpq
          rw [dist_nonGeoSeg_nonGeoSeg] at hpq
          have : |xa - xq| ≤ 1 :=
            abs_sub_le_iff.mpr ⟨by linarith [hxa.2, hxq.1], by linarith [hxa.1, hxq.2]⟩
          linarith [dist_nonGeoSeg_nonGeoY1_gt hxa, hxa.1]
      · exact hpne rfl
      · change dist (nonGeoSeg xa) nonGeoY1 = dist (nonGeoSeg xa) nonGeoY2 at hpq
        rw [dist_nonGeoSeg_nonGeoY2 hxa] at hpq
        linarith [dist_nonGeoSeg_nonGeoY1_gt hxa]
    · rintro rfl
      rcases nonGeoSpace_cases q with ⟨xq, hxq, rfl⟩ | rfl | rfl
      · change dist (nonGeoSeg xa) nonGeoY2 = dist (nonGeoSeg xa) (nonGeoSeg xq) at hpq
        rw [dist_nonGeoSeg_nonGeoY2 hxa, dist_nonGeoSeg_nonGeoSeg] at hpq
        have : |xa - xq| ≤ 1 :=
          abs_sub_le_iff.mpr ⟨by linarith [hxa.2, hxq.1], by linarith [hxa.1, hxq.2]⟩
        linarith [hxa.1]
      · change dist (nonGeoSeg xa) nonGeoY2 = dist (nonGeoSeg xa) nonGeoY1 at hpq
        rw [dist_nonGeoSeg_nonGeoY2 hxa] at hpq
        linarith [dist_nonGeoSeg_nonGeoY1_gt hxa]
      · exact hpne rfl
  have hb := no_y b c heq hbc
  have hc := no_y c b heq.symm hbc.symm
  constructor
  · rcases nonGeoSpace_cases b with ⟨xb, hxb, rfl⟩ | h1 | h2
    · exact ⟨xb, hxb, rfl⟩
    · exact (hb.1 h1).elim
    · exact (hb.2 h2).elim
  · rcases nonGeoSpace_cases c with ⟨xc, hxc, rfl⟩ | h1 | h2
    · exact ⟨xc, hxc, rfl⟩
    · exact (hc.1 h1).elim
    · exact (hc.2 h2).elim

private lemma nonGeoSpace_locallyUniformlyNonBranching :
    IsLocallyUniformlyNonBranching NonGeoSpace ∧
      IsLocallyUniformlyNonBranchingExists NonGeoSpace := by
  have hmain : ∀ a b c : NonGeoSpace, b ≠ c → dist a b = dist a c →
      ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ∀ a' ∈ ball a r, ∀ b' ∈ ball b r, ∀ c' ∈ ball c r,
          (∃ γ ∈ geodesicPaths NonGeoSpace, γ 0 = a' ∧ γ 1 = b') ∧
          ∀ γ ∈ geodesicPaths NonGeoSpace, γ 0 = a' → γ 1 = b' →
            ((-(1 - ρ) * dist a' b' : ℝ) : EReal) ≤
              liminf (fun t : ℝ ↦
                (((dist (IccExtend zero_le_one γ t) c' - dist a' c') / t : ℝ) : EReal))
                (𝓝[>] (0 : ℝ)) := by
    intro a b c hbc heq
    rcases nonGeoSpace_cases a with ⟨xa, hxa, rfl⟩ | rfl | rfl
    · obtain ⟨⟨xb, hxb, rfl⟩, ⟨xc, hxc, rfl⟩⟩ := seg_of_dist_eq hxa hbc heq
      have hxb_ne_xc : xb ≠ xc := fun h ↦ hbc (Subtype.ext (by subst h; rfl))
      have hdist_bc_pos : 0 < |xb - xc| := abs_sub_pos.mpr hxb_ne_xc
      let r : ℝ := min (1 / 2) (|xb - xc| / 4)
      have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
      refine ⟨r, hr_pos, 1, one_pos, fun a' ha' b' hb' c' hc' ↦ ?_⟩
      have mem_seg : ∀ {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) {p : NonGeoSpace},
          p ∈ ball (⟨nonGeoSeg x₀, nonGeoSeg_mem hx₀⟩ : NonGeoSpace) r →
          ∃ x, ∃ (hx : x ∈ Icc (0 : ℝ) 1), p = ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩ :=
        fun {x₀} hx₀ {p} hp ↦ by
        rcases nonGeoSpace_cases p with ⟨x, hx, rfl⟩ | rfl | rfl
        · exact ⟨x, hx, rfl⟩
        · exfalso
          have hlt : dist (⟨nonGeoY1, nonGeoY1_mem⟩ : NonGeoSpace)
              ⟨nonGeoSeg x₀, nonGeoSeg_mem hx₀⟩ < r := mem_ball.mp hp
          have hr_le : r ≤ 1 / 2 := min_le_left _ _
          linarith [dist_y1_seg_gt hx₀]
        · exfalso
          have hlt : dist (⟨nonGeoY2, nonGeoY2_mem⟩ : NonGeoSpace)
              ⟨nonGeoSeg x₀, nonGeoSeg_mem hx₀⟩ < r := mem_ball.mp hp
          have hr_le : r ≤ 1 / 2 := min_le_left _ _
          linarith [dist_y2_seg_gt hx₀]
      obtain ⟨xa', hxa', rfl⟩ := mem_seg hxa ha'
      obtain ⟨xb', hxb', rfl⟩ := mem_seg hxb hb'
      obtain ⟨xc', hxc', rfl⟩ := mem_seg hxc hc'
      refine ⟨?_, fun γ hγ hγ0 hγ1 ↦ ?_⟩
      · let γ_seg : C(I, NonGeoSpace) :=
          ⟨fun t ↦ ⟨nonGeoSeg ((1 - (t : ℝ)) * xa' + (t : ℝ) * xb'), nonGeoSeg_mem
            ⟨by nlinarith [hxa'.1, hxb'.1, t.2.1, t.2.2],
             by nlinarith [hxa'.2, hxb'.2, t.2.1, t.2.2]⟩⟩,
            (continuous_nonGeoSeg.comp ((continuous_const.sub continuous_subtype_val).mul
              continuous_const |>.add (continuous_subtype_val.mul continuous_const))).subtype_mk _⟩
        refine ⟨γ_seg, mem_geodesicPaths_iff.mpr fun s t ↦ ?_, ?_, ?_⟩
        · dsimp only [γ_seg]
          change dist (nonGeoSeg _) (nonGeoSeg _) =
            |(s : ℝ) - (t : ℝ)| * dist (nonGeoSeg _) (nonGeoSeg _)
          rw [dist_nonGeoSeg_nonGeoSeg, dist_nonGeoSeg_nonGeoSeg]
          simp only [Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, one_mul, zero_mul, add_zero,
            zero_add, sub_self]
          have halg : (1 - (s : ℝ)) * xa' + (s : ℝ) * xb' -
              ((1 - (t : ℝ)) * xa' + (t : ℝ) * xb') = ((s : ℝ) - (t : ℝ)) * (xb' - xa') := by
            ring
          rw [halg, abs_mul, abs_sub_comm xa' xb']
        · ext i; fin_cases i <;> simp [γ_seg, nonGeoSeg]
        · ext i; fin_cases i <;> simp [γ_seg, nonGeoSeg]
      · let γE : C(I, EuclideanSpace ℝ (Fin 2)) :=
          ⟨fun t ↦ (γ t).1, continuous_subtype_val.comp γ.continuous⟩
        have hγE : γE ∈ geodesicPaths (EuclideanSpace ℝ (Fin 2)) :=
          mem_geodesicPaths_iff.mpr fun s t ↦ (mem_geodesicPaths_iff.mp hγ s t).trans rfl
        have hγE_seg : γE = segmentPath (nonGeoSeg xa', nonGeoSeg xb') := by
          have h0 : γE 0 = nonGeoSeg xa' := congrArg Subtype.val hγ0
          have h1 : γE 1 = nonGeoSeg xb' := congrArg Subtype.val hγ1
          rw [← h0, ← h1]; exact eq_segmentPath_of_mem_geodesicPaths hγE
        have hγ_val : ∀ t : I, dist (γ t) ⟨nonGeoSeg xc', nonGeoSeg_mem hxc'⟩ =
            |(1 - (t : ℝ)) * xa' + (t : ℝ) * xb' - xc'| := fun t ↦ by
          change dist (γE t) (nonGeoSeg xc') = _
          rw [hγE_seg, segmentPath_apply, AffineMap.lineMap_apply_module, dist_eq_norm,
            EuclideanSpace.norm_eq]
          simpa [nonGeoSeg, Fin.sum_univ_two] using
            Real.sqrt_sq_eq_abs ((1 - (t : ℝ)) * xa' + (t : ℝ) * xb' - xc')
        have hxa_eq : |xa - xb| = |xa - xc| := by
          change dist (nonGeoSeg xa) (nonGeoSeg xb) = dist (nonGeoSeg xa) (nonGeoSeg xc) at heq
          rwa [dist_nonGeoSeg_nonGeoSeg, dist_nonGeoSeg_nonGeoSeg] at heq
        have hxb_xc_eq : xa - xb = -(xa - xc) := by
          rcases abs_eq_abs.mp hxa_eq with h | h
          · exact (hxb_ne_xc (by linarith)).elim
          · exact h
        have ha_dist : |xa' - xa| < |xb - xc| / 4 := by
          have := lt_of_lt_of_le (mem_ball.mp ha') (min_le_right _ _)
          change dist (nonGeoSeg xa') (nonGeoSeg xa) < _ at this
          rwa [dist_nonGeoSeg_nonGeoSeg] at this
        have hb_dist : |xb' - xb| < |xb - xc| / 4 := by
          have := lt_of_lt_of_le (mem_ball.mp hb') (min_le_right _ _)
          change dist (nonGeoSeg xb') (nonGeoSeg xb) < _ at this
          rwa [dist_nonGeoSeg_nonGeoSeg] at this
        have hc_dist : |xc' - xc| < |xb - xc| / 4 := by
          have := lt_of_lt_of_le (mem_ball.mp hc') (min_le_right _ _)
          change dist (nonGeoSeg xc') (nonGeoSeg xc) < _ at this
          rwa [dist_nonGeoSeg_nonGeoSeg] at this
        have hopp : (0 < xa' - xc' ∧ 0 < xb' - xa') ∨ (xa' - xc' < 0 ∧ xb' - xa' < 0) := by
          have hxb_mid : xa - xb = (xc - xb) / 2 := by linarith
          have hxc_mid : xa - xc = (xb - xc) / 2 := by linarith
          rcases le_or_gt xb xc with hle | hgt
          · have habs : |xb - xc| = xc - xb := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
            right
            exact ⟨by linarith [abs_lt.mp ha_dist, abs_lt.mp hc_dist],
              by linarith [abs_lt.mp ha_dist, abs_lt.mp hb_dist]⟩
          · have habs : |xb - xc| = xb - xc := abs_of_pos (sub_pos.mpr hgt)
            left
            exact ⟨by linarith [abs_lt.mp ha_dist, abs_lt.mp hc_dist],
              by linarith [abs_lt.mp ha_dist, abs_lt.mp hb_dist]⟩
        have hconst : ∀ t : I, dist (γ t) ⟨nonGeoSeg xc', nonGeoSeg_mem hxc'⟩ -
            dist (⟨nonGeoSeg xa', nonGeoSeg_mem hxa'⟩ : NonGeoSpace)
              ⟨nonGeoSeg xc', nonGeoSeg_mem hxc'⟩ =
            (t : ℝ) * dist (⟨nonGeoSeg xa', nonGeoSeg_mem hxa'⟩ : NonGeoSpace)
              ⟨nonGeoSeg xb', nonGeoSeg_mem hxb'⟩ := fun t ↦ by
          rw [hγ_val t]
          change |(1 - (t : ℝ)) * xa' + (t : ℝ) * xb' - xc'| -
              dist (nonGeoSeg xa') (nonGeoSeg xc') =
            (t : ℝ) * dist (nonGeoSeg xa') (nonGeoSeg xb')
          rw [dist_nonGeoSeg_nonGeoSeg, dist_nonGeoSeg_nonGeoSeg]
          have hrew : (1 - (t : ℝ)) * xa' + (t : ℝ) * xb' - xc' =
              (xa' - xc') + (t : ℝ) * (xb' - xa') := by ring
          rw [hrew, abs_sub_comm xa' xb']
          rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ht2 : 0 ≤ (t : ℝ) * (xb' - xa') := mul_nonneg t.2.1 h2.le
            rw [abs_of_pos h1, abs_of_pos (add_pos_of_pos_of_nonneg h1 ht2), abs_of_pos h2]
            ring
          · have ht2 : (t : ℝ) * (xb' - xa') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2.1 h2.le
            rw [abs_of_neg h1, abs_of_neg (add_neg_of_neg_of_nonpos h1 ht2), abs_of_neg h2]
            ring
        have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            (((dist (IccExtend zero_le_one γ t) ⟨nonGeoSeg xc', nonGeoSeg_mem hxc'⟩ -
              dist (⟨nonGeoSeg xa', nonGeoSeg_mem hxa'⟩ : NonGeoSpace)
                ⟨nonGeoSeg xc', nonGeoSeg_mem hxc'⟩) / t : ℝ) : EReal) =
            ((dist (⟨nonGeoSeg xa', nonGeoSeg_mem hxa'⟩ : NonGeoSpace)
              ⟨nonGeoSeg xb', nonGeoSeg_mem hxb'⟩ : ℝ) : EReal) := by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
          rw [IccExtend_of_mem zero_le_one γ ⟨ht0.le, ht1.le⟩, hconst ⟨t, ⟨ht0.le, ht1.le⟩⟩]
          congr 1; field_simp [ht0.ne']
        rw [(liminf_congr hev).trans (liminf_const _), EReal.coe_le_coe_iff]
        simp only [sub_self, neg_zero, zero_mul]
        exact dist_nonneg
    · exfalso
      rcases nonGeoSpace_cases b with ⟨xp, hxp, rfl⟩ | rfl | rfl <;>
        rcases nonGeoSpace_cases c with ⟨xq, hxq, rfl⟩ | rfl | rfl
      · have hsq : dist nonGeoY1 (nonGeoSeg xp) ^ 2 = dist nonGeoY1 (nonGeoSeg xq) ^ 2 :=
          congrArg (· ^ 2) heq
        rw [dist_comm nonGeoY1, dist_comm nonGeoY1, dist_nonGeoSeg_nonGeoY1_sq,
          dist_nonGeoSeg_nonGeoY1_sq] at hsq
        have hlin : 10 + xp = 10 + xq :=
          (sq_eq_sq₀ (by linarith [hxp.1]) (by linarith [hxq.1])).mp (by linarith)
        exact hbc (Subtype.ext (congrArg nonGeoSeg (by linarith)))
      · rw [dist_self] at heq
        change dist nonGeoY1 (nonGeoSeg xp) = 0 at heq
        rw [dist_comm] at heq
        linarith [dist_nonGeoSeg_nonGeoY1_gt hxp, hxp.1]
      · change dist nonGeoY1 (nonGeoSeg xp) = dist nonGeoY1 nonGeoY2 at heq
        rw [dist_comm nonGeoY1, dist_nonGeoY1_nonGeoY2] at heq
        linarith [dist_nonGeoSeg_nonGeoY1_gt hxp, hxp.1]
      · rw [dist_self] at heq
        change (0 : ℝ) = dist nonGeoY1 (nonGeoSeg xq) at heq
        rw [dist_comm] at heq
        linarith [dist_nonGeoSeg_nonGeoY1_gt hxq, hxq.1]
      · exact hbc rfl
      · rw [dist_self] at heq
        change (0 : ℝ) = dist nonGeoY1 nonGeoY2 at heq
        rw [dist_nonGeoY1_nonGeoY2] at heq
        norm_num at heq
      · change dist nonGeoY1 nonGeoY2 = dist nonGeoY1 (nonGeoSeg xq) at heq
        rw [dist_nonGeoY1_nonGeoY2, dist_comm nonGeoY1] at heq
        linarith [dist_nonGeoSeg_nonGeoY1_gt hxq, hxq.1]
      · rw [dist_self] at heq
        change dist nonGeoY1 nonGeoY2 = (0 : ℝ) at heq
        rw [dist_nonGeoY1_nonGeoY2] at heq
        norm_num at heq
      · exact hbc rfl
    · exfalso
      rcases nonGeoSpace_cases b with ⟨xp, hxp, rfl⟩ | rfl | rfl <;>
        rcases nonGeoSpace_cases c with ⟨xq, hxq, rfl⟩ | rfl | rfl
      · change dist nonGeoY2 (nonGeoSeg xp) = dist nonGeoY2 (nonGeoSeg xq) at heq
        rw [dist_comm nonGeoY2, dist_comm nonGeoY2, dist_nonGeoSeg_nonGeoY2 hxp,
          dist_nonGeoSeg_nonGeoY2 hxq] at heq
        exact hbc (Subtype.ext (congrArg nonGeoSeg (by linarith)))
      · change dist nonGeoY2 (nonGeoSeg xp) = dist nonGeoY2 nonGeoY1 at heq
        rw [dist_comm nonGeoY2, dist_comm nonGeoY2, dist_nonGeoY1_nonGeoY2,
          dist_nonGeoSeg_nonGeoY2 hxp] at heq
        linarith [hxp.1]
      · rw [dist_self] at heq
        change dist nonGeoY2 (nonGeoSeg xp) = (0 : ℝ) at heq
        rw [dist_comm, dist_nonGeoSeg_nonGeoY2 hxp] at heq
        linarith [hxp.1]
      · change dist nonGeoY2 nonGeoY1 = dist nonGeoY2 (nonGeoSeg xq) at heq
        rw [dist_comm nonGeoY2, dist_comm nonGeoY2, dist_nonGeoY1_nonGeoY2,
          dist_nonGeoSeg_nonGeoY2 hxq] at heq
        linarith [hxq.1]
      · exact hbc rfl
      · rw [dist_self] at heq
        change dist nonGeoY2 nonGeoY1 = (0 : ℝ) at heq
        rw [dist_comm, dist_nonGeoY1_nonGeoY2] at heq
        norm_num at heq
      · rw [dist_self] at heq
        change (0 : ℝ) = dist nonGeoY2 (nonGeoSeg xq) at heq
        rw [dist_comm, dist_nonGeoSeg_nonGeoY2 hxq] at heq
        linarith [hxq.1]
      · rw [dist_self] at heq
        change (0 : ℝ) = dist nonGeoY2 nonGeoY1 at heq
        rw [dist_comm, dist_nonGeoY1_nonGeoY2] at heq
        norm_num at heq
      · exact hbc rfl
  refine ⟨fun a b c hbc heq ↦ ?_, fun a b c hbc heq ↦ ?_⟩
  · obtain ⟨r, hr, ρ, hρ, h⟩ := hmain a b c hbc heq
    exact ⟨r, hr, ρ, hρ, fun a' ha' b' hb' c' hc' ↦ (h a' ha' b' hb' c' hc').2⟩
  · obtain ⟨r, hr, ρ, hρ, h⟩ := hmain a b c hbc heq
    refine ⟨r, hr, ρ, hρ, fun a' ha' b' hb' c' hc' ↦ ?_⟩
    obtain ⟨⟨γ, hγ, hγ0, hγ1⟩, hall⟩ := h a' ha' b' hb' c' hc'
    exact ⟨γ, hγ, hγ0, hγ1, hall γ hγ hγ0 hγ1⟩

/-- Measurable parameterization of `[0, 1] × {0}` inside `NonGeoSpace` (defaulting outside
`[0, 1]` to `nonGeoY2`). -/
@[expose]
def nonGeoSegMap (x : ℝ) : NonGeoSpace :=
  if hx : x ∈ Icc (0 : ℝ) 1 then ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩ else ⟨nonGeoY2, nonGeoY2_mem⟩

/-- Definitional unfolding of `nonGeoSegMap`. -/
theorem nonGeoSegMap_def (x : ℝ) :
    nonGeoSegMap x =
      if hx : x ∈ Icc (0 : ℝ) 1 then ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩
      else ⟨nonGeoY2, nonGeoY2_mem⟩ := rfl

private lemma measurable_nonGeoSegMap : Measurable nonGeoSegMap := by
  refine Measurable.dite
    (f := fun x : Icc (0 : ℝ) 1 ↦ (⟨nonGeoSeg x.1, nonGeoSeg_mem x.2⟩ : NonGeoSpace))
    (g := fun _ ↦ (⟨nonGeoY2, nonGeoY2_mem⟩ : NonGeoSpace))
    ?_ measurable_const (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))
  exact ((continuous_nonGeoSeg.comp continuous_subtype_val).subtype_mk _).measurable

/-- Pushforward of `volume.restrict (Icc 0 1)` onto `[0, 1] × {0}` inside `NonGeoSpace`. -/
@[expose]
def nonGeoMu : Measure NonGeoSpace :=
  (volume.restrict (Icc (0 : ℝ) 1)).map nonGeoSegMap

/-- Definitional unfolding of `nonGeoMu`. -/
theorem nonGeoMu_def :
    nonGeoMu = (volume.restrict (Icc (0 : ℝ) 1)).map nonGeoSegMap := rfl

private lemma nonGeoMu_apply_ball {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {s : ℝ} (_hs : 0 < s) :
    nonGeoMu (ball ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩ s) =
      ENNReal.ofReal (min 1 (x + s) - max 0 (x - s)) := by
  dsimp only [nonGeoMu]
  rw [Measure.map_apply measurable_nonGeoSegMap isOpen_ball.measurableSet,
    Measure.restrict_apply (measurable_nonGeoSegMap isOpen_ball.measurableSet)]
  have hpre : nonGeoSegMap ⁻¹' ball ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩ s ∩ Icc (0 : ℝ) 1 =
      Ioo (x - s) (x + s) ∩ Icc (0 : ℝ) 1 := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_ball, nonGeoSegMap]
    constructor
    · rintro ⟨ht_ball, ht_Icc⟩
      rw [dite_eq_left_of_eq_true (eq_true ht_Icc)] at ht_ball
      change dist (nonGeoSeg t) (nonGeoSeg x) < s at ht_ball
      rw [dist_nonGeoSeg_nonGeoSeg, abs_sub_lt_iff] at ht_ball
      exact ⟨⟨by linarith, by linarith⟩, ht_Icc⟩
    · rintro ⟨⟨ht1, ht2⟩, ht_Icc⟩
      refine ⟨?_, ht_Icc⟩
      rw [dite_eq_left_of_eq_true (eq_true ht_Icc)]
      change dist (nonGeoSeg t) (nonGeoSeg x) < s
      rw [dist_nonGeoSeg_nonGeoSeg, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
  rw [hpre]
  have hsub : Ioo (x - s) (x + s) ∩ Icc (0 : ℝ) 1 =ᵐ[volume]
      Ioc (max 0 (x - s)) (min 1 (x + s)) := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    rw [ae_iff]
    have hdiff : {t | ¬ (t ∈ Ioo (x - s) (x + s) ∩ Icc (0 : ℝ) 1 ↔
        t ∈ Ioc (max 0 (x - s)) (min 1 (x + s)))} ⊆ ({0, 1, x + s} : Set ℝ) := by
      intro t ht
      change ¬ (t ∈ Ioo (x - s) (x + s) ∩ Icc (0 : ℝ) 1 ↔
        t ∈ Ioc (max 0 (x - s)) (min 1 (x + s))) at ht
      simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_Ioc, mem_insert_iff,
        mem_singleton_iff] at ht ⊢
      by_contra hne
      rcases not_or.mp hne with ⟨ht0, hne'⟩
      rcases not_or.mp hne' with ⟨ht1, htxs⟩
      exact ht ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
        ⟨max_lt (lt_of_le_of_ne h3 (Ne.symm ht0)) h1, le_min h4 h2.le⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨lt_of_le_of_lt (le_max_right _ _) h1,
          lt_of_le_of_ne (h2.trans (min_le_right _ _)) htxs⟩,
          ⟨(le_max_left _ _).trans h1.le, h2.trans (min_le_left _ _)⟩⟩⟩
    exact measure_mono_null hdiff
      ((Set.toFinite ({0, 1, x + s} : Set ℝ)).countable.measure_zero volume)
  rw [measure_congr hsub, Real.volume_Ioc]

private lemma nonGeoMu_apply_ball_le_two_mul {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {r : ℝ}
    (hr : 0 < r) :
    nonGeoMu (ball ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩ (2 * r)) ≤
      ENNReal.ofReal 2 * nonGeoMu (ball ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩ r) := by
  rw [nonGeoMu_apply_ball hx (by linarith), nonGeoMu_apply_ball hx hr,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rcases le_or_gt (x + r) 1 with hxr | hxr <;> rcases le_or_gt 0 (x - r) with hxm | hxm
  · rw [min_eq_right hxr, max_eq_right hxm]
    linarith [min_le_right 1 (x + 2 * r), le_max_right 0 (x - 2 * r)]
  · rw [min_eq_right hxr, max_eq_left hxm.le]
    linarith [min_le_right 1 (x + 2 * r), le_max_left 0 (x - 2 * r), hx.1]
  · rw [min_eq_left hxr.le, max_eq_right hxm]
    linarith [min_le_left 1 (x + 2 * r), le_max_right 0 (x - 2 * r), hx.2]
  · rw [min_eq_left hxr.le, max_eq_left hxm.le]
    linarith [min_le_left 1 (x + 2 * r), le_max_left 0 (x - 2 * r)]

/-- **Erratum 4 counterexample**: Omitting `[IsGeodesicSpace X]` makes Theorem 1.2 (`thm:main2`),
Theorem 3.8 (`thm:NonBranch+ DenselyScattered -> !OTM`), and Corollary 3.10 (`cor:final`)
literally false.
On the compact Polish metric space `NonGeoSpace = ([0, 1] × {0}) ∪ {(-10, 1), (-10, 0)} ⊂ ℝ²`,
`IsLocallyUniformlyNonBranching`, `IsLocallyUniformlyNonBranchingExists`, `IsDenselyScattered`,
`IsDenselyScatteredOnSupport`, `IsLocallyDoublingMeasure`, `NullSingletonClass`, and
`HasFiniteMoment 2` all hold, yet `μ.prod ν` is optimal for `sqDistCost` and is not induced by
any map. -/
theorem erratum_nongeodesic_not_inducedByMap :
    let μ : Measure NonGeoSpace := nonGeoMu
    let y₁ : NonGeoSpace := ⟨nonGeoY1, nonGeoY1_mem⟩
    let y₂ : NonGeoSpace := ⟨nonGeoY2, nonGeoY2_mem⟩
    let ν : Measure NonGeoSpace := (2⁻¹ : ℝ≥0∞) • Measure.dirac y₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac y₂
    let π : Measure (NonGeoSpace × NonGeoSpace) := μ.prod ν
    PolishSpace NonGeoSpace ∧
      ¬ IsGeodesicSpace NonGeoSpace ∧
      IsLocallyUniformlyNonBranching NonGeoSpace ∧
      IsLocallyUniformlyNonBranchingExists NonGeoSpace ∧
      IsProbabilityMeasure μ ∧
      NullSingletonClass μ ∧
      IsLocallyDoublingMeasure μ ∧
      IsDenselyScatteredOnSupport μ ∧
      IsDenselyScattered μ ∧
      IsProbabilityMeasure ν ∧
      HasFiniteMoment 2 μ ∧
      HasFiniteMoment 2 ν ∧
      HasOptimalTransportPlan sqDistCost μ ν ∧
      IsOptimalCoupling sqDistCost π μ ν ∧
      ¬ IsInducedByMap π μ := by
  intro μ y₁ y₂ ν π
  have : PolishSpace NonGeoSpace := isClosed_nonGeoSet.polishSpace
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ, nonGeoMu]
    rw [Measure.map_apply measurable_nonGeoSegMap MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    simp⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by dsimp only [ν]; simp [ENNReal.inv_two_add_inv_two]⟩
  have hμ_null : NullSingletonClass μ := ⟨fun p ↦ by
    dsimp only [μ, nonGeoMu]
    rw [Measure.map_apply measurable_nonGeoSegMap (measurableSet_singleton p),
      Measure.restrict_apply (measurable_nonGeoSegMap (measurableSet_singleton p))]
    have hsub : nonGeoSegMap ⁻¹' {p} ∩ Icc (0 : ℝ) 1 ⊆ {p.1 0} := fun x ⟨hx_pre, hx_Icc⟩ ↦ by
      rw [mem_preimage, mem_singleton_iff, nonGeoSegMap, dite_eq_left_of_eq_true (eq_true hx_Icc)]
        at hx_pre
      simpa [nonGeoSeg] using congrArg (fun q : NonGeoSpace ↦ q.1 0) hx_pre
    exact measure_mono_null hsub (by simp)⟩
  have hμ_doub : IsLocallyDoublingMeasure μ := by
    intro x₀
    rcases nonGeoSpace_cases x₀ with ⟨t₀, ht₀, rfl⟩ | rfl | rfl
    · refine ⟨1, one_pos, 2, by norm_num, fun p r hr hsub ↦ ?_⟩
      have hp_mem := hsub (mem_ball_self (by linarith : (0 : ℝ) < 2 * r))
      rcases nonGeoSpace_cases p with ⟨x, hx, rfl⟩ | rfl | rfl
      · exact nonGeoMu_apply_ball_le_two_mul hx hr
      · exfalso; have := mem_ball.mp hp_mem; linarith [dist_y1_seg_gt ht₀]
      · exfalso; have := mem_ball.mp hp_mem; linarith [dist_y2_seg_gt ht₀]
    · refine ⟨1 / 2, by norm_num, 1, one_pos, fun p r hr hsub ↦ ?_⟩
      have hp_eq : p = y₁ :=
        ball_y1_sub (by norm_num) (hsub (mem_ball_self (by linarith : (0 : ℝ) < 2 * r)))
      subst hp_eq
      have h2r_le : 2 * r ≤ 1 := by
        by_contra hgt
        have hy₂_mem : y₂ ∈ ball y₁ (2 * r) := by
          rw [mem_ball]; change dist nonGeoY2 nonGeoY1 < 2 * r
          rw [dist_comm, dist_nonGeoY1_nonGeoY2]; linarith
        exact absurd (ball_y1_sub (by norm_num) (hsub hy₂_mem)) (fun h ↦ by
          have := congrArg (fun q : NonGeoSpace ↦ q.1 1) h
          simp [y₂, nonGeoY1, nonGeoY2] at this)
      have h0 : μ (ball y₁ (2 * r)) = 0 :=
        le_antisymm ((measure_mono (ball_y1_sub h2r_le)).trans
          (by rw [hμ_null.measure_singleton])) bot_le
      rw [h0]; exact bot_le
    · refine ⟨1 / 2, by norm_num, 1, one_pos, fun p r hr hsub ↦ ?_⟩
      have hp_eq : p = y₂ :=
        ball_y2_sub (by norm_num) (hsub (mem_ball_self (by linarith : (0 : ℝ) < 2 * r)))
      subst hp_eq
      have h2r_le : 2 * r ≤ 1 := by
        by_contra hgt
        have hy₁_mem : y₁ ∈ ball y₂ (2 * r) := by
          rw [mem_ball]; change dist nonGeoY1 nonGeoY2 < 2 * r
          rw [dist_nonGeoY1_nonGeoY2]; linarith
        exact absurd (ball_y2_sub (by norm_num) (hsub hy₁_mem)) (fun h ↦ by
          have := congrArg (fun q : NonGeoSpace ↦ q.1 1) h
          simp [y₁, nonGeoY1, nonGeoY2] at this)
      have h0 : μ (ball y₂ (2 * r)) = 0 :=
        le_antisymm ((measure_mono (ball_y2_sub h2r_le)).trans
          (by rw [hμ_null.measure_singleton])) bot_le
      rw [h0]; exact bot_le
  have hμ_supp_doub : ∃ C > (0 : ℝ), ∀ p ∈ μ.support, ∀ r > (0 : ℝ),
      μ (ball p (2 * r)) ≤ ENNReal.ofReal C * μ (ball p r) := by
    refine ⟨2, by norm_num, fun p hp r hr ↦ ?_⟩
    rcases nonGeoSpace_cases p with ⟨x, hx, rfl⟩ | rfl | rfl
    · exact nonGeoMu_apply_ball_le_two_mul hx hr
    · exfalso
      have hpos := (Measure.mem_support_iff_forall y₁).mp hp _
        (ball_mem_nhds y₁ (by norm_num : (0 : ℝ) < 1 / 2))
      have h0 : μ (ball y₁ (1 / 2)) = 0 :=
        le_antisymm ((measure_mono (ball_y1_sub (by norm_num))).trans
          (by rw [hμ_null.measure_singleton])) bot_le
      exact hpos.ne' h0
    · exfalso
      have hpos := (Measure.mem_support_iff_forall y₂).mp hp _
        (ball_mem_nhds y₂ (by norm_num : (0 : ℝ) < 1 / 2))
      have h0 : μ (ball y₂ (1 / 2)) = 0 :=
        le_antisymm ((measure_mono (ball_y2_sub (by norm_num))).trans
          (by rw [hμ_null.measure_singleton])) bot_le
      exact hpos.ne' h0
  have hμ_cone : ∀ᵐ p ∂μ, ∀ γ ∈ geodesicPaths NonGeoSpace, γ 0 = p → ∀ k > (0 : ℝ),
      (0 : ℝ≥0∞) <
        liminf (fun r : ℝ ↦ μ (geodesicCone γ k ∩ ball p r) / μ (ball p r)) (𝓝[>] (0 : ℝ)) := by
    let S_open : Set NonGeoSpace := {p : NonGeoSpace | 0 < p.1 0 ∧ p.1 0 < 1}
    have hS_meas : MeasurableSet S_open := by
      have hcont : Continuous (fun p : NonGeoSpace ↦ p.1 0) :=
        (continuous_apply 0).comp
          ((EuclideanSpace.equiv (Fin 2) ℝ).continuous.comp continuous_subtype_val)
      exact (isOpen_Ioo.preimage hcont).measurableSet
    have hS_ae : ∀ᵐ p ∂μ, p ∈ S_open := by
      rw [ae_iff]
      change nonGeoMu S_openᶜ = 0
      dsimp only [nonGeoMu]
      rw [Measure.map_apply measurable_nonGeoSegMap hS_meas.compl,
        Measure.restrict_apply (measurable_nonGeoSegMap hS_meas.compl)]
      have hdiff : nonGeoSegMap ⁻¹' S_openᶜ ∩ Icc (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
        intro t ⟨ht1, ht2⟩
        rw [mem_preimage, mem_compl_iff, nonGeoSegMap, dite_eq_left_of_eq_true (eq_true ht2)] at ht1
        have hnot : ¬ (0 < t ∧ t < 1) := by simpa [S_open, nonGeoSeg] using ht1
        by_contra hne
        rcases not_or.mp hne with ⟨h0, h1⟩
        exact hnot ⟨lt_of_le_of_ne ht2.1 (Ne.symm h0), lt_of_le_of_ne ht2.2 h1⟩
      exact measure_mono_null hdiff ((Set.toFinite ({0, 1} : Set ℝ)).countable.measure_zero volume)
    filter_upwards [hS_ae] with p hpS
    have hp_Ioo : ∃ t₀, ∃ (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1),
        p = ⟨nonGeoSeg t₀, nonGeoSeg_mem (Ioo_subset_Icc_self ht₀)⟩ := by
      rcases nonGeoSpace_cases p with ⟨t₀, ht₀, rfl⟩ | rfl | rfl
      · dsimp only [S_open] at hpS
        exact ⟨t₀, by simpa [nonGeoSeg] using hpS, rfl⟩
      · exfalso; dsimp only [S_open] at hpS; simp [nonGeoY1] at hpS
        norm_num at hpS
      · exfalso; dsimp only [S_open] at hpS; simp [nonGeoY2] at hpS
        norm_num at hpS
    obtain ⟨t₀, ht₀, rfl⟩ := hp_Ioo
    have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht₀
    intro γ hγ hγ0 k hk
    have hγ1_seg : ∃ t₁, ∃ (ht₁ : t₁ ∈ Icc (0 : ℝ) 1),
        γ 1 = ⟨nonGeoSeg t₁, nonGeoSeg_mem ht₁⟩ := by
      rcases nonGeoSpace_cases (γ 1) with ⟨t₁, ht₁, h1⟩ | h1 | h1
      · exact ⟨t₁, ht₁, h1⟩
      · exfalso
        have hd_ge : 10 ≤ dist (⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ : NonGeoSpace) (γ 1) := by
          rw [h1]; change 10 ≤ dist (nonGeoSeg t₀) nonGeoY1
          linarith [dist_nonGeoSeg_nonGeoY1_gt ht₀_Icc, ht₀_Icc.1]
        let s : I := ⟨5 / dist (⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ : NonGeoSpace) (γ 1),
          ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩⟩
        have hs_dist : dist (⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ : NonGeoSpace) (γ s) = 5 := by
          rw [← hγ0, (mem_geodesicPaths_iff.mp hγ) 0 s, hγ0]
          simp only [Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg s.2.1, s]
          exact div_mul_cancel₀ _ (by linarith)
        rcases nonGeoSpace_dist_lt_or_ge ht₀_Icc (γ s) with hle | hge <;> linarith
      · exfalso
        have hd_ge : 10 ≤ dist (⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ : NonGeoSpace) (γ 1) := by
          rw [h1]; change 10 ≤ dist (nonGeoSeg t₀) nonGeoY2
          rw [dist_nonGeoSeg_nonGeoY2 ht₀_Icc]; linarith [ht₀_Icc.1]
        let s : I := ⟨5 / dist (⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ : NonGeoSpace) (γ 1),
          ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩⟩
        have hs_dist : dist (⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ : NonGeoSpace) (γ s) = 5 := by
          rw [← hγ0, (mem_geodesicPaths_iff.mp hγ) 0 s, hγ0]
          simp only [Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg s.2.1, s]
          exact div_mul_cancel₀ _ (by linarith)
        rcases nonGeoSpace_dist_lt_or_ge ht₀_Icc (γ s) with hle | hge <;> linarith
    obtain ⟨t₁, ht₁, hγ1⟩ := hγ1_seg
    let γE : C(I, EuclideanSpace ℝ (Fin 2)) :=
      ⟨fun t ↦ (γ t).1, continuous_subtype_val.comp γ.continuous⟩
    have hγE : γE ∈ geodesicPaths (EuclideanSpace ℝ (Fin 2)) :=
      mem_geodesicPaths_iff.mpr fun s t ↦ (mem_geodesicPaths_iff.mp hγ s t).trans rfl
    have hγE_seg : γE = segmentPath (nonGeoSeg t₀, nonGeoSeg t₁) := by
      have h0 : γE 0 = nonGeoSeg t₀ := congrArg Subtype.val hγ0
      have h1 : γE 1 = nonGeoSeg t₁ := congrArg Subtype.val hγ1
      rw [← h0, ← h1]; exact eq_segmentPath_of_mem_geodesicPaths hγE
    have hγ_apply : ∀ t : I, (γ t).1 = nonGeoSeg ((1 - (t : ℝ)) * t₀ + (t : ℝ) * t₁) := fun t ↦ by
      change γE t = _
      rw [hγE_seg, segmentPath_apply, AffineMap.lineMap_apply_module]
      ext i; fin_cases i <;> simp [nonGeoSeg]
    refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < 2⁻¹ by norm_num)
      (le_liminf_of_le (by isBoundedDefault) ?_)
    rcases eq_or_ne t₁ t₀ with h_eq | ht_ne
    · filter_upwards [Ioo_mem_nhdsGT hk] with r ⟨hr0, hrk⟩
      have hγ1_eq : γ 1 = ⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ :=
        Subtype.ext (by simpa [h_eq] using hγ_apply 1)
      have hsub : ball (⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ : NonGeoSpace) r ⊆
          geodesicCone γ k ∩ ball ⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ r := fun q hq ↦
        ⟨mem_geodesicCone_iff.mpr ⟨1, by
          rw [hγ1_eq]
          exact (mem_ball.mp hq).le.trans (by simpa using hrk.le)⟩, hq⟩
      rw [inter_eq_right.mpr (hsub.trans inter_subset_left)]
      have hball_pos : 0 < μ (ball ⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ r) := by
        dsimp only [μ]
        rw [nonGeoMu_apply_ball ht₀_Icc hr0, ENNReal.ofReal_pos]
        have : max 0 (t₀ - r) < min 1 (t₀ + r) := by
          simp only [lt_min_iff, max_lt_iff]
          exact ⟨⟨by norm_num, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
        linarith
      rw [ENNReal.div_self hball_pos.ne' (measure_ne_top μ _)]
      norm_num
    · let rmax : ℝ := min (min t₀ (1 - t₀)) |t₁ - t₀|
      have hrmax_pos : 0 < rmax :=
        lt_min (lt_min ht₀.1 (sub_pos.mpr ht₀.2)) (abs_sub_pos.mpr ht_ne)
      filter_upwards [Ioo_mem_nhdsGT hrmax_pos] with r ⟨hr0, hr_lt⟩
      have hr_le_t₀ : r < t₀ := lt_of_lt_of_le hr_lt ((min_le_left _ _).trans (min_le_left _ _))
      have hr_le_1t₀ : r < 1 - t₀ :=
        lt_of_lt_of_le hr_lt ((min_le_left _ _).trans (min_le_right _ _))
      have hr_le_dt : r < |t₁ - t₀| := lt_of_lt_of_le hr_lt (min_le_right _ _)
      have hμ_ball : μ (ball ⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ r) = ENNReal.ofReal (2 * r) := by
        dsimp only [μ]
        rw [nonGeoMu_apply_ball ht₀_Icc hr0,
          min_eq_right (by linarith : t₀ + r ≤ 1), max_eq_right (by linarith : 0 ≤ t₀ - r)]
        ring_nf
      have hμ_cone : ENNReal.ofReal r ≤
          μ (geodesicCone γ k ∩ ball ⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ r) := by
        have mem_cone_ball : ∀ {u : ℝ} (hu_Icc : u ∈ Icc (0 : ℝ) 1)
            (hs0 : 0 ≤ (u - t₀) / (t₁ - t₀)) (hs1 : (u - t₀) / (t₁ - t₀) ≤ 1)
            (hud : |u - t₀| < r),
            nonGeoSegMap u ∈
              geodesicCone γ k ∩ ball ⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ r := by
          intro u hu_Icc hs0 hs1 hud
          rw [nonGeoSegMap, dite_eq_left_of_eq_true (eq_true hu_Icc)]
          refine ⟨mem_geodesicCone_iff.mpr ⟨⟨(u - t₀) / (t₁ - t₀), ⟨hs0, hs1⟩⟩, ?_⟩, ?_⟩
          · have hγs : (γ ⟨(u - t₀) / (t₁ - t₀), ⟨hs0, hs1⟩⟩).1 = nonGeoSeg u := by
              rw [hγ_apply]; congr 1; field_simp [sub_ne_zero.mpr ht_ne]; ring
            have hγs_sub : γ ⟨(u - t₀) / (t₁ - t₀), ⟨hs0, hs1⟩⟩ =
                ⟨nonGeoSeg u, nonGeoSeg_mem hu_Icc⟩ := Subtype.ext hγs
            rw [hγs_sub, dist_self]
            exact mul_nonneg hs0 hk.le
          · rw [mem_ball]; change dist (nonGeoSeg u) (nonGeoSeg t₀) < r
            rwa [dist_nonGeoSeg_nonGeoSeg]
        rcases lt_or_gt_of_ne ht_ne with ht_lt | ht_gt
        · have habs : |t₁ - t₀| = t₀ - t₁ := by
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht_lt)]
          have hsub : Ioo (t₀ - r) t₀ ⊆
              nonGeoSegMap ⁻¹'
                (geodesicCone γ k ∩ ball ⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ r) := by
            intro u ⟨hu1, hu2⟩
            exact mem_cone_ball ⟨by linarith, by linarith [ht₀.2]⟩
              (div_nonneg_of_nonpos (by linarith) (by linarith))
              (by rw [div_le_one_of_neg (by linarith)]; linarith)
              (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)
          have hinter : Ioo (t₀ - r) t₀ ∩ Icc (0 : ℝ) 1 = Ioo (t₀ - r) t₀ :=
            inter_eq_left.mpr fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2, ht₀.2]⟩
          calc ENNReal.ofReal r = (volume.restrict (Icc (0 : ℝ) 1)) (Ioo (t₀ - r) t₀) := by
                rw [Measure.restrict_apply measurableSet_Ioo, hinter, Real.volume_Ioo]
                congr 1; ring
            _ ≤ (volume.restrict (Icc (0 : ℝ) 1)) (nonGeoSegMap ⁻¹'
                  (geodesicCone γ k ∩ ball ⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ r)) :=
                measure_mono hsub
            _ ≤ μ (geodesicCone γ k ∩ ball ⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ r) :=
                Measure.le_map_apply measurable_nonGeoSegMap.aemeasurable _
        · have habs : |t₁ - t₀| = t₁ - t₀ := abs_of_pos (sub_pos.mpr ht_gt)
          have hsub : Ioo t₀ (t₀ + r) ⊆
              nonGeoSegMap ⁻¹'
                (geodesicCone γ k ∩ ball ⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ r) := by
            intro u ⟨hu1, hu2⟩
            exact mem_cone_ball ⟨by linarith [ht₀.1], by linarith⟩
              (div_nonneg (by linarith) (by linarith))
              ((div_le_one (by linarith)).mpr (by linarith))
              (by rw [abs_of_pos (by linarith)]; linarith)
          have hinter : Ioo t₀ (t₀ + r) ∩ Icc (0 : ℝ) 1 = Ioo t₀ (t₀ + r) :=
            inter_eq_left.mpr fun u hu ↦ ⟨by linarith [hu.1, ht₀.1], by linarith [hu.2]⟩
          calc ENNReal.ofReal r = (volume.restrict (Icc (0 : ℝ) 1)) (Ioo t₀ (t₀ + r)) := by
                rw [Measure.restrict_apply measurableSet_Ioo, hinter, Real.volume_Ioo]
                congr 1; ring
            _ ≤ (volume.restrict (Icc (0 : ℝ) 1)) (nonGeoSegMap ⁻¹'
                  (geodesicCone γ k ∩ ball ⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ r)) :=
                measure_mono hsub
            _ ≤ μ (geodesicCone γ k ∩ ball ⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ r) :=
                Measure.le_map_apply measurable_nonGeoSegMap.aemeasurable _
      rw [hμ_ball]
      have h2r_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * r) := ENNReal.ofReal_pos.mpr (by linarith)
      rw [ENNReal.le_div_iff_mul_le (Or.inl h2r_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
      calc 2⁻¹ * ENNReal.ofReal (2 * r)
          = ENNReal.ofReal (2⁻¹) * ENNReal.ofReal (2 * r) := by
            rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
        _ = ENNReal.ofReal r := by rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
        _ ≤ μ (geodesicCone γ k ∩ ball ⟨nonGeoSeg t₀, nonGeoSeg_mem ht₀_Icc⟩ r) := hμ_cone
  have : CompactSpace NonGeoSpace := isCompact_iff_compactSpace.mp isCompact_nonGeoSet
  have hμ2 : HasFiniteMoment 2 μ :=
    hasFiniteMoment_of_ae_mem_of_isBounded y₂ isCompact_univ.isBounded
      (ae_of_all _ fun _ ↦ mem_univ _)
  have hν2 : HasFiniteMoment 2 ν :=
    hasFiniteMoment_of_ae_mem_of_isBounded y₂ isCompact_univ.isBounded
      (ae_of_all _ fun _ ↦ mem_univ _)
  let f₁ : NonGeoSpace → ℝ≥0∞ := fun a ↦ ENNReal.ofReal ((10 + a.1 0) ^ 2)
  let f₂ : NonGeoSpace → ℝ≥0∞ := fun b ↦ if b = y₁ then 1 else 0
  have hf₁_meas : Measurable f₁ := by
    have hcont : Continuous (fun a : NonGeoSpace ↦ (10 + a.1 0) ^ 2) :=
      ((continuous_const.add ((continuous_apply 0).comp
        ((EuclideanSpace.equiv (Fin 2) ℝ).continuous.comp continuous_subtype_val))).pow 2)
    exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable
  have hf₂_meas : Measurable f₂ :=
    Measurable.ite (measurableSet_singleton y₁) measurable_const measurable_const
  have h_ae_cost : ∀ (η : Measure (NonGeoSpace × NonGeoSpace)) (μ' ν' : Measure NonGeoSpace),
      IsCoupling η μ' ν' → μ' = μ → ν' = ν →
      ∀ᵐ q ∂η, sqDistCost q = f₁ q.1 + f₂ q.2 := by
    intro η μ' ν' hη hμ' hν'
    subst hμ' hν'
    have hae1 : ∀ᵐ a ∂μ,
        ∃ x, ∃ (hx : x ∈ Icc (0 : ℝ) 1), a = ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩ := by
      rw [ae_iff]
      dsimp only [μ, nonGeoMu]
      have hset_meas : MeasurableSet {a : NonGeoSpace |
          ¬ ∃ x, ∃ (hx : x ∈ Icc (0 : ℝ) 1), a = ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩} := by
        have heq : {a : NonGeoSpace |
            ¬ ∃ x, ∃ (hx : x ∈ Icc (0 : ℝ) 1), a = ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩} =
            {y₁, y₂} := by
          ext a
          rcases nonGeoSpace_cases a with ⟨x, hx, rfl⟩ | rfl | rfl
          · simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
            refine ⟨fun h ↦ (h ⟨x, hx, rfl⟩).elim, ?_⟩
            rintro (h | h) <;>
              have h0 := congrArg (fun q : NonGeoSpace ↦ q.1 0) h <;>
              simp [y₁, y₂, nonGeoSeg, nonGeoY1, nonGeoY2] at h0 <;> linarith [hx.1]
          · simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
            refine ⟨fun _ ↦ Or.inl rfl, fun _ ⟨x, hx, h⟩ ↦ ?_⟩
            have h0 := congrArg (fun q : NonGeoSpace ↦ q.1 0) h
            simp [nonGeoSeg, nonGeoY1] at h0; linarith [hx.1]
          · simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
            refine ⟨fun _ ↦ Or.inr rfl, fun _ ⟨x, hx, h⟩ ↦ ?_⟩
            have h0 := congrArg (fun q : NonGeoSpace ↦ q.1 0) h
            simp [nonGeoSeg, nonGeoY2] at h0; linarith [hx.1]
        rw [heq]; exact (measurableSet_singleton y₁).union (measurableSet_singleton y₂)
      rw [Measure.map_apply measurable_nonGeoSegMap hset_meas,
        Measure.restrict_apply (measurable_nonGeoSegMap hset_meas)]
      have hemp : nonGeoSegMap ⁻¹' {a : NonGeoSpace |
          ¬ ∃ x, ∃ (hx : x ∈ Icc (0 : ℝ) 1), a = ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩} ∩
          Icc (0 : ℝ) 1 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_and]
        intro hnot hx
        exact hnot ⟨x, hx, by simp [nonGeoSegMap, hx.1, hx.2]⟩
      rw [hemp, measure_empty]
    have hae2 : ∀ᵐ b ∂ν, b = y₁ ∨ b = y₂ := by
      rw [ae_iff]
      have heq : {b : NonGeoSpace | ¬ (b = y₁ ∨ b = y₂)} = ({y₁, y₂} : Set NonGeoSpace)ᶜ := by
        ext; simp
      rw [heq]; dsimp only [ν]; simp
    have h1 : ∀ᵐ q : NonGeoSpace × NonGeoSpace ∂η,
        ∃ x, ∃ (hx : x ∈ Icc (0 : ℝ) 1), q.1 = ⟨nonGeoSeg x, nonGeoSeg_mem hx⟩ :=
      ae_of_ae_map measurable_fst.aemeasurable
        (show ∀ᵐ a ∂η.fst, _ from hη.fst_eq ▸ hae1)
    have h2 : ∀ᵐ q : NonGeoSpace × NonGeoSpace ∂η, q.2 = y₁ ∨ q.2 = y₂ :=
      ae_of_ae_map measurable_snd.aemeasurable
        (show ∀ᵐ b ∂η.snd, _ from hη.snd_eq ▸ hae2)
    filter_upwards [h1, h2] with q hq1 hq2
    rcases q with ⟨a, b⟩
    obtain ⟨x, hx, rfl⟩ := hq1
    rcases hq2 with rfl | rfl
    · rw [sqDistCost_apply]
      change ENNReal.ofReal (dist (nonGeoSeg x) nonGeoY1 ^ 2) = f₁ ⟨nonGeoSeg x, _⟩ + f₂ y₁
      rw [dist_nonGeoSeg_nonGeoY1_sq, ENNReal.ofReal_add (sq_nonneg _) zero_le_one]
      simp [f₁, f₂, nonGeoSeg]
    · have hy2_ne_y1 : y₂ ≠ y₁ := fun h ↦ by
        have := congrArg (fun q : NonGeoSpace ↦ q.1 1) h; simp [y₁, y₂, nonGeoY1, nonGeoY2] at this
      rw [sqDistCost_apply]
      change ENNReal.ofReal (dist (nonGeoSeg x) nonGeoY2 ^ 2) = f₁ ⟨nonGeoSeg x, _⟩ + f₂ y₂
      rw [dist_nonGeoSeg_nonGeoY2 hx]
      simp [f₁, f₂, hy2_ne_y1, nonGeoSeg]
  have h_lintegral_eq : ∀ η : Measure (NonGeoSpace × NonGeoSpace), IsCoupling η μ ν →
      ∫⁻ q, sqDistCost q ∂η = ∫⁻ a, f₁ a ∂μ + ∫⁻ b, f₂ b ∂ν := fun η hη ↦ by
    have := hη.isProbabilityMeasure
    rw [lintegral_congr_ae (h_ae_cost η μ ν hη rfl rfl)]
    change ∫⁻ q, (f₁ ∘ Prod.fst) q + (f₂ ∘ Prod.snd) q ∂η = _
    rw [lintegral_add_left (hf₁_meas.comp measurable_fst)]
    dsimp only [Function.comp_def]
    congr 1
    · rw [← lintegral_map hf₁_meas measurable_fst]; change ∫⁻ a, f₁ a ∂η.fst = _; rw [hη.fst_eq]
    · rw [← lintegral_map hf₂_meas measurable_snd]; change ∫⁻ b, f₂ b ∂η.snd = _; rw [hη.snd_eq]
  have hπ_coup : IsCoupling π μ ν :=
    ⟨by dsimp only [π]; rw [Measure.fst_prod], by dsimp only [π]; rw [Measure.snd_prod]⟩
  have hπ_opt : IsOptimalCoupling sqDistCost π μ ν := by
    rw [isOptimalCoupling_iff]
    refine ⟨hπ_coup, fun η hη ↦ ?_⟩
    rw [h_lintegral_eq π hπ_coup, h_lintegral_eq η hη]
  have hcost_fin : transportCost sqDistCost μ ν ≠ ∞ := by
    rw [← hπ_opt.lintegral_eq, h_lintegral_eq π hπ_coup]
    have hf1_le : ∫⁻ a, f₁ a ∂μ ≤ 121 := by
      calc ∫⁻ a, f₁ a ∂μ ≤ ∫⁻ _, (121 : ℝ≥0∞) ∂μ := lintegral_mono fun a ↦ by
            dsimp only [f₁]
            rcases nonGeoSpace_cases a with ⟨x, hx, rfl⟩ | rfl | rfl
            · have : (10 + (nonGeoSeg x).1 0) ^ 2 ≤ 121 := by
                simp [nonGeoSeg]
                nlinarith [hx.1, hx.2]
              exact (ENNReal.ofReal_le_ofReal this).trans (by norm_num)
            · simp [nonGeoY1]
            · simp [nonGeoY2]
        _ = 121 := by simp
    have hf2_le : ∫⁻ b, f₂ b ∂ν ≤ 1 := by
      calc ∫⁻ b, f₂ b ∂ν ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν := lintegral_mono fun b ↦ by
            dsimp only [f₂]; split_ifs <;> simp
        _ = 1 := by simp
    exact ne_top_of_le_ne_top (by norm_num) (add_le_add hf1_le hf2_le)
  have hnot_ind : ¬ IsInducedByMap π μ := by
    rintro ⟨T, hT_meas, hgraph⟩
    let T' : NonGeoSpace → NonGeoSpace := hT_meas.mk T
    have hT'_meas : Measurable T' := hT_meas.measurable_mk
    have hgraph' : π = graphPlan T' μ := hgraph.trans (graphPlan_congr hT_meas.ae_eq_mk)
    let S₁ : Set NonGeoSpace := T' ⁻¹' {y₁}
    have hS₁_meas : MeasurableSet S₁ := hT'_meas (measurableSet_singleton y₁)
    have h_gp1 : π (S₁ ×ˢ {y₁}) = μ S₁ := by
      rw [hgraph',
        graphPlan_apply hT'_meas.aemeasurable (hS₁_meas.prod (measurableSet_singleton y₁))]
      congr 1; ext x; simp [S₁]
    have h_prod1 : π (S₁ ×ˢ {y₁}) = μ S₁ * ν {y₁} := by
      dsimp only [π]; exact Measure.prod_prod _ _
    have hy1_ne_y2 : y₁ ≠ y₂ := fun h ↦ by
      have := congrArg (fun q : NonGeoSpace ↦ q.1 1) h; simp [y₁, y₂, nonGeoY1, nonGeoY2] at this
    have hν_y1 : ν {y₁} = 2⁻¹ := by
      dsimp only [ν]
      simp [hy1_ne_y2.symm]
    have h_eq : μ S₁ = μ S₁ * 2⁻¹ := h_gp1.symm.trans (h_prod1.trans (by rw [hν_y1]))
    have hμ_S1_zero : μ S₁ = 0 := by
      by_contra hne
      have hpos : 0 < μ S₁ := pos_iff_ne_zero.mpr hne
      have hlt : μ S₁ * 2⁻¹ < μ S₁ * 1 :=
        ENNReal.mul_lt_mul_right hpos.ne' (measure_ne_top μ S₁) (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)
      rw [mul_one] at hlt
      exact hlt.ne h_eq.symm
    have h_univ : π (univ ×ˢ {y₁}) = μ S₁ := by
      rw [hgraph', graphPlan_apply hT'_meas.aemeasurable
        (MeasurableSet.univ.prod (measurableSet_singleton y₁))]
      congr 1; ext x; simp [S₁]
    have h_univ2 : π (univ ×ˢ {y₁}) = ν {y₁} := by
      dsimp only [π]; rw [Measure.prod_prod]; simp
    have h_contra : (2⁻¹ : ℝ≥0∞) = 0 :=
      hν_y1.symm.trans (h_univ2.symm.trans (h_univ.trans hμ_S1_zero))
    norm_num at h_contra
  exact ⟨inferInstance, nonGeoSpace_not_isGeodesicSpace,
    nonGeoSpace_locallyUniformlyNonBranching.1, nonGeoSpace_locallyUniformlyNonBranching.2,
    hμ_prob, hμ_null, hμ_doub, ⟨hμ_prob, hμ_supp_doub, hμ_cone⟩,
    ⟨hμ_prob, hμ_null, hμ_doub.isAsymptoticallyDoubling, hμ_cone⟩,
    hν_prob, hμ2, hν2, ⟨hcost_fin, π, hπ_opt⟩, hπ_opt, hnot_ind⟩

end ErratumNonGeodesic


end Papers.arxiv_2410_22567
