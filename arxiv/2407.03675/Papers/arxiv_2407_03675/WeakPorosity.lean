module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "Characterization of weakly
   porous sets via dyadic coverings", arXiv:2407.03675v2, https://arxiv.org/abs/2407.03675.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03675.DyadicCube
public import Papers.arxiv_2407_03675.ErrataCounterexamplesSVC
public import PaperLib.Topology.MetricSpace.UniformPorosity
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weakly Porous Sets in Euclidean Spaces and Fundamental Properties W1–W4

This module formalizes Vasin's dyadic definition of weakly porous sets in `EuclideanSpace ℝ (Fin d)`
($d \ge 1$) and proves the fundamental properties W1–W4 from Section 1.3 of
`main.tex` (`arXiv:2407.03675v2`), together with the equivalence
between uniform metric porosity (`Metric.IsUniformlyPorous`) and the dyadic largest-free-cube
volume bound, proved under standard Lean axioms.

## Main declarations

- `IsWeaklyPorous`, `isWeaklyPorous_def`, `isWeaklyPorous_iff`,
  `isWeaklyPorous_iff_forall_largestFreeCube`: dyadic weak porosity predicate (Definition 2).
- `exists_isLargestFreeCube_of_exists_disjoint`: existence of a largest $E$-free dyadic subcube
  whenever some dyadic subcube is disjoint from $E$.
- `exists_largestFreeCube_vol_le_of_isUniformlyPorous`,
  `isUniformlyPorous_iff_largestFreeCube_bound`: equivalence between uniform metric porosity and
  $|R| \le C |M(R)|$.
- `isWeaklyPorous_of_isUniformlyPorous` (W1), `isWeaklyPorous_closure_iff` (W2),
  `IsWeaklyPorous.volume_closure_eq_zero` / `IsWeaklyPorous.volume_eq_zero` (W3),
  `IsWeaklyPorous.isNowhereDense` (W4).
- `isWeaklyPorous_singleton`, `not_isWeaklyPorous_svcSet`: positive and negative witnesses.

## Source correspondence

- `main.tex` (`arXiv:2407.03675v2`, Section 1.3: Definition 2 /
  `e_wpde`, Properties W1–W4; Section 1.5: porosity characterization before Theorem 7).

## Formalization notes

None for Definition 2 and W1–W4 (the Smith--Volterra--Cantor set `svcSet` serves as a negative
witness confirming `¬ IsWeaklyPorous svcSet`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2407_03675

section DefinitionAndBasic

variable {d : ℕ} [NeZero d]

/-- A nonempty subset $E \subseteq \mathbb{R}^d$ is *weakly porous* if there exist
constants $c, \delta \in (0, 1)$ such that every cube $R \subset \mathbb{R}^d$ contains a finite
pairwise disjoint family $\mathcal{F}(R, E, \delta) \subset \mathcal{D}(R)$ of dyadic subcubes
disjoint from $E$, each having $|Q| \ge \delta |M(R)|$ for a largest $E$-free dyadic subcube
$M(R)$ of $R$, and covering total volume $\sum_{Q \in \mathcal{F}(R, E, \delta)} |Q| \ge c |R|$. -/
def IsWeaklyPorous (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  E.Nonempty ∧
    ∃ c ∈ Ioo (0 : ℝ) 1, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ R : Cube d,
      ∃ F : Finset (Cube d),
        (∀ Q ∈ F, Q ∈ R.dyadicDecomp ∧ Disjoint (Q : Set (EuclideanSpace ℝ (Fin d))) E) ∧
        (F : Set (Cube d)).PairwiseDisjoint
          (fun Q : Cube d ↦ (Q : Set (EuclideanSpace ℝ (Fin d)))) ∧
        ∃ M : Cube d, R.IsLargestFreeCube E M ∧
          (∀ Q ∈ F, δ * M.vol ≤ Q.vol) ∧
          c * R.vol ≤ ∑ Q ∈ F, Q.vol

lemma isWeaklyPorous_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsWeaklyPorous E =
      (E.Nonempty ∧
        ∃ c ∈ Ioo (0 : ℝ) 1, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ R : Cube d,
          ∃ F : Finset (Cube d),
            (∀ Q ∈ F, Q ∈ R.dyadicDecomp ∧ Disjoint (Q : Set (EuclideanSpace ℝ (Fin d))) E) ∧
            (F : Set (Cube d)).PairwiseDisjoint
              (fun Q : Cube d ↦ (Q : Set (EuclideanSpace ℝ (Fin d)))) ∧
            ∃ M : Cube d, R.IsLargestFreeCube E M ∧
              (∀ Q ∈ F, δ * M.vol ≤ Q.vol) ∧
              c * R.vol ≤ ∑ Q ∈ F, Q.vol) :=
  rfl

@[simp, grind =]
lemma isWeaklyPorous_iff {E : Set (EuclideanSpace ℝ (Fin d))} :
    IsWeaklyPorous E ↔
      E.Nonempty ∧
        ∃ c ∈ Ioo (0 : ℝ) 1, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ R : Cube d,
          ∃ F : Finset (Cube d),
            (∀ Q ∈ F, Q ∈ R.dyadicDecomp ∧ Disjoint (Q : Set (EuclideanSpace ℝ (Fin d))) E) ∧
            (F : Set (Cube d)).PairwiseDisjoint
              (fun Q : Cube d ↦ (Q : Set (EuclideanSpace ℝ (Fin d)))) ∧
            ∃ M : Cube d, R.IsLargestFreeCube E M ∧
              (∀ Q ∈ F, δ * M.vol ≤ Q.vol) ∧
              c * R.vol ≤ ∑ Q ∈ F, Q.vol :=
  Iff.rfl

/-- Whenever a cube $R$ contains at least one $E$-free dyadic subcube, it admits a largest $E$-free
dyadic subcube $M(R)$. -/
theorem exists_isLargestFreeCube_of_exists_disjoint (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∃ Q ∈ R.dyadicDecomp, Disjoint (Q : Set (EuclideanSpace ℝ (Fin d))) E) :
    ∃ M : Cube d, R.IsLargestFreeCube E M := by
  classical
  let S : Set ℕ := {j : ℕ | ∃ Q ∈ R.dyadicLevel j, Disjoint (Q : Set (EuclideanSpace ℝ (Fin d))) E}
  obtain ⟨Q₀, hQ₀D, hQ₀disj⟩ := h
  have hS_ne : S.Nonempty := ⟨R.dyadicLevelOf Q₀, Q₀, R.mem_dyadicLevel_dyadicLevelOf hQ₀D, hQ₀disj⟩
  let j₀ := Nat.find hS_ne
  obtain ⟨M, hML, hMdisj⟩ := Nat.find_spec hS_ne
  have hMD : M ∈ R.dyadicDecomp := Cube.mem_dyadicDecomp_iff.mpr ⟨j₀, hML⟩
  refine ⟨M, hMD, hMdisj, fun Q hQD hQdisj ↦ ?_⟩
  have hj₀_le : j₀ ≤ R.dyadicLevelOf Q :=
    Nat.find_min' hS_ne ⟨Q, R.mem_dyadicLevel_dyadicLevelOf hQD, hQdisj⟩
  have hj₀_eq : R.dyadicLevelOf M = j₀ := by
    rcases hML with ⟨k, rfl⟩
    exact R.dyadicLevelOf_subcube j₀ k
  rw [Cube.side_eq_of_mem_dyadicDecomp hQD, Cube.side_eq_of_mem_dyadicDecomp hMD, hj₀_eq]
  exact div_le_div_of_nonneg_left R.side_pos.le (pow_pos zero_lt_two _)
    (pow_le_pow_right₀ one_le_two hj₀_le)

/-- Alternative characterization quantifying over all largest $E$-free dyadic subcubes $M(R)$. -/
theorem isWeaklyPorous_iff_forall_largestFreeCube {E : Set (EuclideanSpace ℝ (Fin d))} :
    IsWeaklyPorous E ↔
      E.Nonempty ∧
        ∃ c ∈ Ioo (0 : ℝ) 1, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ R : Cube d,
          ∃ F : Finset (Cube d),
            (∀ Q ∈ F, Q ∈ R.dyadicDecomp ∧ Disjoint (Q : Set (EuclideanSpace ℝ (Fin d))) E) ∧
            (F : Set (Cube d)).PairwiseDisjoint
              (fun Q : Cube d ↦ (Q : Set (EuclideanSpace ℝ (Fin d)))) ∧
            (∀ M : Cube d, R.IsLargestFreeCube E M → ∀ Q ∈ F, δ * M.vol ≤ Q.vol) ∧
            c * R.vol ≤ ∑ Q ∈ F, Q.vol := by
  constructor
  · rintro ⟨hE, c, hc, δ, hδ, h⟩
    refine ⟨hE, c, hc, δ, hδ, fun R ↦ ?_⟩
    obtain ⟨F, hF_free, hF_disj, M₀, hM₀, hQ_vol, hsum⟩ := h R
    refine ⟨F, hF_free, hF_disj, fun M hM Q hQ ↦ ?_, hsum⟩
    rw [Cube.vol_eq_of_isLargestFreeCube hM hM₀]
    exact hQ_vol Q hQ
  · rintro ⟨hE, c, hc, δ, hδ, h⟩
    refine ⟨hE, c, hc, δ, hδ, fun R ↦ ?_⟩
    obtain ⟨F, hF_free, hF_disj, hQ_vol, hsum⟩ := h R
    have hFne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum
      linarith [mul_pos hc.1 R.vol_pos]
    obtain ⟨Q₀, hQ₀⟩ := hFne
    obtain ⟨M, hM⟩ := exists_isLargestFreeCube_of_exists_disjoint R ⟨Q₀, hF_free Q₀ hQ₀⟩
    exact ⟨F, hF_free, hF_disj, M, hM, hQ_vol M hM, hsum⟩

/-- Every weakly porous set admits a largest $E$-free dyadic subcube in every cube $R$. -/
theorem IsWeaklyPorous.exists_isLargestFreeCube {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsWeaklyPorous E) (R : Cube d) : ∃ M : Cube d, R.IsLargestFreeCube E M := by
  obtain ⟨_, _, _, _, _, h⟩ := hE
  obtain ⟨_, _, _, M, hM, _⟩ := h R
  exact ⟨M, hM⟩

end DefinitionAndBasic

section UniformPorosityEquiv

variable {d : ℕ} [NeZero d]

private lemma exists_free_dyadic_of_isUniformlyPorous
    {E : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2))
    (hpor : ∀ x ∈ E, ∀ r > 0, ∃ y ∈ Metric.ball x r, Disjoint (Metric.ball y (α * r)) E)
    (R : Cube d) :
    ∃ Q ∈ R.dyadicDecomp, Disjoint (Q : Set (EuclideanSpace ℝ (Fin d))) E ∧
      (α / (16 * √(d : ℝ))) * R.side ≤ Q.side := by
  have hd_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hα0 : 0 < α := hα.1
  have hR_pos : 0 < R.side := R.side_pos
  by_cases hhit : ((Metric.ball R.center (R.side / 4)) ∩ E).Nonempty
  · obtain ⟨x, hxB, hxE⟩ := hhit
    obtain ⟨y, hyx, hydisj⟩ := hpor x hxE (R.side / 8) (by positivity)
    have hyR : y ∈ (R : Set (EuclideanSpace ℝ (Fin d))) := by
      refine R.ball_center_subset (Metric.mem_ball.mpr ?_)
      have h1 : dist y x < R.side / 8 := Metric.mem_ball.mp hyx
      have h2 : dist x R.center < R.side / 4 := Metric.mem_ball.mp hxB
      linarith [dist_triangle y x R.center, R.side_pos]
    obtain ⟨Q, hQD, _, hQball, hQside⟩ :=
      R.exists_subcube_subset_ball hyR (r := α * (R.side / 8)) (by positivity)
    refine ⟨Q, hQD, hydisj.mono_left hQball, ?_⟩
    have hmin1 : (α / (16 * √(d : ℝ))) * R.side ≤ R.side := by
      have hratio : α / (16 * √(d : ℝ)) ≤ 1 := by
        have hd_ge1 : (1 : ℝ) ≤ √(d : ℝ) := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
          simpa using Real.sqrt_le_sqrt this
        exact (div_le_one (by positivity)).mpr (by linarith [hα.2])
      exact mul_le_of_le_one_left R.side_pos.le hratio
    have hmin2 : (α / (16 * √(d : ℝ))) * R.side ≤ (α * (R.side / 8)) / (2 * √(d : ℝ)) := by
      rw [show (α * (R.side / 8)) / (2 * √(d : ℝ)) = (α / (16 * √(d : ℝ))) * R.side by ring]
    exact (le_min hmin1 hmin2).trans hQside
  · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hhit
    obtain ⟨Q, hQD, _, hQball, hQside⟩ :=
      R.exists_subcube_subset_ball R.center_mem (r := R.side / 4) (by positivity)
    refine ⟨Q, hQD, hhit.mono_left hQball, ?_⟩
    have hmin1 : (α / (16 * √(d : ℝ))) * R.side ≤ R.side := by
      have hd_ge1 : (1 : ℝ) ≤ √(d : ℝ) := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
        simpa using Real.sqrt_le_sqrt this
      exact mul_le_of_le_one_left R.side_pos.le
        ((div_le_one (by positivity)).mpr (by linarith [hα.2]))
    have hmin2 : (α / (16 * √(d : ℝ))) * R.side ≤ (R.side / 4) / (2 * √(d : ℝ)) := by
      rw [show (R.side / 4) / (2 * √(d : ℝ)) = (1 / (8 * √(d : ℝ))) * R.side by ring]
      exact mul_le_mul_of_nonneg_right (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hα.2]) R.side_pos.le
    exact (le_min hmin1 hmin2).trans hQside

/-- A uniformly porous subset of `EuclideanSpace ℝ (Fin d)` admits a uniform largest $E$-free
dyadic subcube volume bound $|R| \le C |M(R)|$. -/
theorem exists_largestFreeCube_vol_le_of_isUniformlyPorous
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hpor : Metric.IsUniformlyPorous E) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Cube d, ∃ M : Cube d, R.IsLargestFreeCube E M ∧ R.vol ≤ C * M.vol := by
  obtain ⟨α, hα, h⟩ := Metric.isUniformlyPorous_iff.mp hpor
  have hd_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hα0 : 0 < α := hα.1
  let C : ℝ := (16 * √(d : ℝ) / α) ^ d
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun R ↦ ?_⟩
  obtain ⟨Q, hQD, hQdisj, hQside⟩ := exists_free_dyadic_of_isUniformlyPorous hα h R
  obtain ⟨M, hM⟩ := exists_isLargestFreeCube_of_exists_disjoint R ⟨Q, hQD, hQdisj⟩
  have hMR : (α / (16 * √(d : ℝ))) * R.side ≤ M.side := hQside.trans (hM.2.2 Q hQD hQdisj)
  have hR_le : R.side ≤ (16 * √(d : ℝ) / α) * M.side := by
    have hcoef : 0 ≤ 16 * √(d : ℝ) / α := by positivity
    have h1 := mul_le_mul_of_nonneg_left hMR hcoef
    rwa [← mul_assoc, show (16 * √(d : ℝ) / α) * (α / (16 * √(d : ℝ))) = 1 by
      field_simp [hα0.ne', hd_pos.ne'], one_mul] at h1
  refine ⟨M, hM, ?_⟩
  calc R.vol = R.side ^ d := rfl
    _ ≤ ((16 * √(d : ℝ) / α) * M.side) ^ d := pow_le_pow_left₀ R.side_pos.le hR_le d
    _ = C * M.vol := by rw [mul_pow]; rfl

/-- Conversely, a uniform dyadic largest-free-cube bound $|R| \le C |M(R)|$ implies uniform
metric porosity (`Metric.IsUniformlyPorous`). -/
theorem isUniformlyPorous_of_forall_largestFreeCube_vol_le
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hC : ∃ C : ℝ, ∀ R : Cube d, ∃ M : Cube d, R.IsLargestFreeCube E M ∧ R.vol ≤ C * M.vol) :
    Metric.IsUniformlyPorous E := by
  obtain ⟨C, h⟩ := hC
  have hC_pos : 1 ≤ C := by
    obtain ⟨M, hM, hvol⟩ := h (Cube.unit d)
    have hMR : M.side ≤ (Cube.unit d).side := by
      rw [Cube.side_eq_of_mem_dyadicDecomp hM.1]
      exact div_le_self (Cube.unit d).side_pos.le (one_le_pow₀ one_le_two)
    have hMvol : M.vol ≤ (Cube.unit d).vol := pow_le_pow_left₀ M.side_pos.le hMR d
    rw [Cube.unit_vol] at hvol hMvol
    nlinarith [M.vol_pos]
  have hC0 : 0 < C := by linarith
  have hd_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hdn_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let c₀ : ℝ := C ^ (-((1 : ℝ) / d))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hC0 _
  refine Metric.isUniformlyPorous_iff_exists_pos.mpr ⟨c₀ / (2 * √(d : ℝ)), by positivity, ?_⟩
  intro x _ r hr
  let s : ℝ := r / √(d : ℝ)
  have hs_pos : 0 < s := div_pos hr hd_pos
  let R : Cube d := ⟨fun i ↦ x i - s / 2, s, hs_pos⟩
  have hRc : R.center = x := by ext i; simp [R, Cube.center_apply]
  have hR_sub : (R : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball x r := fun z hz ↦ by
    rw [Metric.mem_ball]
    have hdist := R.dist_lt_of_mem hz R.center_mem
    rw [hRc] at hdist
    exact hdist.trans_eq (by dsimp [R, s]; field_simp [hd_pos.ne'])
  obtain ⟨M, hM, hvol⟩ := h R
  have hMc_ball : M.center ∈ Metric.ball x r :=
    hR_sub (Cube.subset_of_mem_dyadicDecomp hM.1 M.center_mem)
  have hCpow : C ^ (-(1 : ℝ) / d) = C⁻¹ ^ ((1 : ℝ) / d) := by
    rw [neg_div, Real.rpow_neg hC0.le, Real.inv_rpow hC0.le]
  have hMside : c₀ * s ≤ M.side := by
    have h1 : R.vol / C ≤ M.vol := (div_le_iff₀ hC0).mpr (by linarith)
    have h2 : (R.vol / C) ^ ((1 : ℝ) / d) ≤ M.vol ^ ((1 : ℝ) / d) :=
      Real.rpow_le_rpow (div_nonneg R.vol_pos.le hC0.le) h1 (by positivity)
    have hRpow : R.vol ^ ((1 : ℝ) / d) = s := by
      change (s ^ d) ^ ((1 : ℝ) / d) = s
      rw [← Real.rpow_natCast s d, ← Real.rpow_mul hs_pos.le,
        mul_one_div_cancel hdn_pos.ne', Real.rpow_one]
    have hMpow : M.vol ^ ((1 : ℝ) / d) = M.side := by
      change (M.side ^ d) ^ ((1 : ℝ) / d) = M.side
      rw [← Real.rpow_natCast M.side d, ← Real.rpow_mul M.side_pos.le,
        mul_one_div_cancel hdn_pos.ne', Real.rpow_one]
    rw [div_eq_mul_inv, Real.mul_rpow R.vol_pos.le (by positivity), hRpow, hMpow, mul_comm,
      ← hCpow, neg_div] at h2
    exact h2
  refine ⟨M.center, hMc_ball,
    hM.2.1.mono_left (Metric.ball_subset_ball ?_ |>.trans M.ball_center_subset)⟩
  rw [show (c₀ / (2 * √(d : ℝ))) * r = (c₀ * s) / 2 by dsimp [s]; ring]
  linarith

/-- Characterization of uniform porosity on subsets of `EuclideanSpace ℝ (Fin d)` via dyadic
largest-free-cube bounds $|R| \le C |M(R)|$. -/
theorem isUniformlyPorous_iff_largestFreeCube_bound {E : Set (EuclideanSpace ℝ (Fin d))} :
    Metric.IsUniformlyPorous E ↔
      ∃ C : ℝ, ∀ R : Cube d, ∃ M : Cube d, R.IsLargestFreeCube E M ∧ R.vol ≤ C * M.vol :=
  ⟨fun hpor ↦
      let ⟨C, _, hC⟩ := exists_largestFreeCube_vol_le_of_isUniformlyPorous hpor
      ⟨C, hC⟩,
    isUniformlyPorous_of_forall_largestFreeCube_vol_le⟩

end UniformPorosityEquiv

section PropertiesW1toW4

variable {d : ℕ} [NeZero d]

/-- Every uniformly porous nonempty set is weakly porous. -/
theorem isWeaklyPorous_of_isUniformlyPorous {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) (hpor : Metric.IsUniformlyPorous E) : IsWeaklyPorous E := by
  obtain ⟨α, hα, h⟩ := Metric.isUniformlyPorous_iff.mp hpor
  have hd_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hd_ge1 : (1 : ℝ) ≤ √(d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
    simpa using Real.sqrt_le_sqrt this
  have hα0 : 0 < α := hα.1
  let c : ℝ := (α / (16 * √(d : ℝ))) ^ d
  have hc_pos : 0 < c := by positivity
  have hc_lt1 : c < 1 := by
    have hbase : α / (16 * √(d : ℝ)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [hα.2])
    exact pow_lt_one₀ (by positivity) hbase (NeZero.ne d)
  refine ⟨hE, c, ⟨hc_pos, hc_lt1⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, fun R ↦ ?_⟩
  obtain ⟨Q, hQD, hQdisj, hQside⟩ := exists_free_dyadic_of_isUniformlyPorous hα h R
  obtain ⟨M, hM⟩ := exists_isLargestFreeCube_of_exists_disjoint R ⟨Q, hQD, hQdisj⟩
  have hQ_le_M : Q.side ≤ M.side := hM.2.2 Q hQD hQdisj
  have hMvol_ge : c * R.vol ≤ M.vol := by
    have hR_pos := R.side_pos
    have hside : (α / (16 * √(d : ℝ))) * R.side ≤ M.side := hQside.trans hQ_le_M
    calc c * R.vol = ((α / (16 * √(d : ℝ))) * R.side) ^ d := by rw [mul_pow]; rfl
      _ ≤ M.side ^ d := pow_le_pow_left₀ (by positivity) hside d
      _ = M.vol := rfl
  refine ⟨{M}, ?_, by simp, M, hM, ?_, by simpa using hMvol_ge⟩
  · intro Q' hQ'
    rw [Finset.mem_singleton] at hQ'
    rw [hQ']
    exact ⟨hM.1, hM.2.1⟩
  · intro Q' hQ'
    rw [Finset.mem_singleton] at hQ'
    rw [hQ']
    linarith [M.vol_pos]

/-- Positive witness in every dimension $d \ge 1$: every singleton $\{x\}$ is weakly porous. -/
theorem isWeaklyPorous_singleton (x : EuclideanSpace ℝ (Fin d)) :
    IsWeaklyPorous ({x} : Set (EuclideanSpace ℝ (Fin d))) :=
  isWeaklyPorous_of_isUniformlyPorous ⟨x, rfl⟩ (Metric.isUniformlyPorous_singleton x)

/-- The Smith--Volterra--Cantor set `svcSet` is not weakly porous. -/
theorem not_isWeaklyPorous_svcSet : ¬ IsWeaklyPorous svcSet := by
  rintro ⟨_, c, hc, _, _, h⟩
  obtain ⟨R, _, hR⟩ := not_weaklyPorous_dyadic_svcSet hc.1
  obtain ⟨F, hF_free, hF_disj, _, _, _, hsum⟩ := h R
  exact (hR F hF_free hF_disj).not_ge hsum

private def interiorSubcubeIdx (d : ℕ) : Fin d → Fin (2 ^ 2) :=
  fun _ ↦ ⟨1, by norm_num⟩

private lemma closure_subcube_two_subset_interior (Q : Cube d)
    (k : Fin d → Fin (2 ^ 2)) (hk : ∀ i : Fin d, (k i : ℕ) = 1 ∨ (k i : ℕ) = 2) :
    closure (Q.subcube 2 k : Set (EuclideanSpace ℝ (Fin d))) ⊆
      interior (Q : Set (EuclideanSpace ℝ (Fin d))) := by
  let Qint : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ i : Fin d, {x | x i ∈ Ioo (Q.origin i) (Q.origin i + Q.side)}
  have hQint : Qint ⊆ interior (Q : Set (EuclideanSpace ℝ (Fin d))) :=
    interior_maximal (fun x hx i ↦ by
        have hxi := (mem_iInter.mp hx i : x i ∈ Ioo _ _)
        exact ⟨hxi.1.le, hxi.2⟩)
      (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i))
  have hcl_sub : closure (Q.subcube 2 k : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {x | ∀ i : Fin d, Q.origin i + ((k i : ℝ) * (Q.side / 4)) ≤ x i ∧
        x i ≤ Q.origin i + (((k i : ℝ) + 1) * (Q.side / 4))} := by
    refine closure_minimal (fun x hx i ↦ ?_) ?_
    · have hxi := Cube.mem_coe_iff.mp hx i
      simp only [Cube.subcube_origin, Cube.subcube_side] at hxi
      norm_num at hxi
      exact ⟨hxi.1, by linarith [hxi.2]⟩
    · have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d,
          Q.origin i + ((k i : ℝ) * (Q.side / 4)) ≤ x i ∧
            x i ≤ Q.origin i + (((k i : ℝ) + 1) * (Q.side / 4))} =
          ⋂ i : Fin d, {x | x i ∈ Icc (Q.origin i + ((k i : ℝ) * (Q.side / 4)))
            (Q.origin i + (((k i : ℝ) + 1) * (Q.side / 4)))} := by
        ext x
        simp [mem_Icc]
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  intro x hx
  apply hQint
  rw [mem_iInter]
  intro i
  have hxi := hcl_sub hx i
  have hs := Q.side_pos
  rcases hk i with h1 | h2
  · rw [h1] at hxi; norm_num at hxi
    exact ⟨by linarith, by linarith⟩
  · rw [h2] at hxi; norm_num at hxi
    exact ⟨by linarith, by linarith⟩

private lemma disjoint_subcube_two_closure {Q : Cube d}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hdisj : Disjoint (Q : Set (EuclideanSpace ℝ (Fin d))) E)
    {k : Fin d → Fin (2 ^ 2)} (hk : ∀ i : Fin d, (k i : ℕ) = 1 ∨ (k i : ℕ) = 2) :
    Disjoint (Q.subcube 2 k : Set (EuclideanSpace ℝ (Fin d))) (closure E) := by
  have hsub : (Q.subcube 2 k : Set (EuclideanSpace ℝ (Fin d))) ⊆
      interior (Q : Set (EuclideanSpace ℝ (Fin d))) :=
    subset_closure.trans (closure_subcube_two_subset_interior Q k hk)
  have hint : Disjoint (interior (Q : Set (EuclideanSpace ℝ (Fin d)))) (closure E) :=
    (hdisj.mono_left interior_subset).closure_right isOpen_interior
  exact hint.mono_left hsub

omit [NeZero d] in
private lemma mem_dyadicDecomp_subcube_two {R Q : Cube d} (hQ : Q ∈ R.dyadicDecomp)
    (k : Fin d → Fin (2 ^ 2)) : Q.subcube 2 k ∈ R.dyadicDecomp := by
  rcases Cube.mem_dyadicDecomp_iff.mp hQ with ⟨j, k₀, rfl⟩
  refine Cube.mem_dyadicDecomp_iff.mpr ⟨j + 2, fun i ↦ ⟨(k₀ i : ℕ) * 4 + (k i : ℕ), ?_⟩, ?_⟩
  · have hk₀ := (k₀ i).isLt
    have hk' := (k i).isLt
    rw [pow_add]
    nlinarith [show 2 ^ 2 = 4 by norm_num]
  · ext i
    · simp only [Cube.subcube_origin, Cube.subcube_side]
      have hcast : (((k₀ i : ℕ) * 4 + (k i : ℕ) : ℕ) : ℝ) = (k₀ i : ℝ) * 4 + (k i : ℝ) := by
        push_cast; ring
      have hpow : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
      rw [hcast, hpow]
      ring
    · simp only [Cube.subcube_side]
      rw [pow_add]
      norm_num
      ring

/-- Closure invariance of weak porosity: a subset $E \subseteq \mathbb{R}^d$ is weakly porous if
and only if its closure $\overline{E}$ is weakly porous. -/
theorem isWeaklyPorous_closure_iff {E : Set (EuclideanSpace ℝ (Fin d))} :
    IsWeaklyPorous (closure E) ↔ IsWeaklyPorous E := by
  classical
  constructor
  · rintro ⟨hcl_ne, c, hc, δ, hδ, h⟩
    have hE : E.Nonempty := by
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty] at hnot
      rw [hnot, closure_empty] at hcl_ne
      exact hcl_ne.ne_empty rfl
    let δ' : ℝ := δ / (4 : ℝ) ^ d
    have hδ'_pos : 0 < δ' := div_pos hδ.1 (pow_pos (by norm_num) d)
    have hδ'_lt : δ' < 1 := (div_lt_one (pow_pos (by norm_num) d)).mpr
      (hδ.2.trans_le (one_le_pow₀ (by norm_num)))
    refine ⟨hE, c, hc, δ', ⟨hδ'_pos, hδ'_lt⟩, fun R ↦ ?_⟩
    obtain ⟨F, hF_free, hF_disj, Mcl, hMcl, hQ_vol, hsum⟩ := h R
    have hF_freeE : ∀ Q ∈ F, Q ∈ R.dyadicDecomp ∧
        Disjoint (Q : Set (EuclideanSpace ℝ (Fin d))) E := fun Q hQ ↦
      ⟨(hF_free Q hQ).1, (hF_free Q hQ).2.mono_right subset_closure⟩
    have hFne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum
      linarith [mul_pos hc.1 R.vol_pos]
    obtain ⟨Q₀, hQ₀⟩ := hFne
    obtain ⟨ME, hME⟩ := exists_isLargestFreeCube_of_exists_disjoint R ⟨Q₀, hF_freeE Q₀ hQ₀⟩
    let k₁ : Fin d → Fin (2 ^ 2) := fun _ ↦ ⟨1, by norm_num⟩
    have hk₁ : ∀ i : Fin d, (k₁ i : ℕ) = 1 ∨ (k₁ i : ℕ) = 2 := fun _ ↦ .inl rfl
    have hME_sub_mem : ME.subcube 2 k₁ ∈ R.dyadicDecomp := mem_dyadicDecomp_subcube_two hME.1 k₁
    have hME_sub_disj : Disjoint (ME.subcube 2 k₁ : Set (EuclideanSpace ℝ (Fin d))) (closure E) :=
      disjoint_subcube_two_closure hME.2.1 hk₁
    have hside_le : ME.side / 4 ≤ Mcl.side := by
      have h := hMcl.2.2 (ME.subcube 2 k₁) hME_sub_mem hME_sub_disj
      rw [Cube.subcube_side] at h
      norm_num at h
      exact h
    have hvol_le : ME.vol / (4 : ℝ) ^ d ≤ Mcl.vol := by
      have h := pow_le_pow_left₀ (div_nonneg ME.side_pos.le (by norm_num)) hside_le d
      simpa [Cube.vol_def, div_pow] using h
    refine ⟨F, hF_freeE, hF_disj, ME, hME, fun Q hQ ↦ ?_, hsum⟩
    have h1 := hQ_vol Q hQ
    have h2 : δ' * ME.vol ≤ δ * Mcl.vol := by
      calc δ' * ME.vol = δ * (ME.vol / (4 : ℝ) ^ d) := by dsimp [δ']; ring
        _ ≤ δ * Mcl.vol := mul_le_mul_of_nonneg_left hvol_le hδ.1.le
    exact h2.trans h1
  · rintro ⟨hE, c, hc, δ, hδ, h⟩
    let idxSet : Finset (Fin d → Fin (2 ^ 2)) :=
      Finset.univ.filter fun k ↦ ∀ i : Fin d, (k i : ℕ) = 1 ∨ (k i : ℕ) = 2
    have hidx_eq : idxSet = Fintype.piFinset fun _ : Fin d ↦
        ({⟨1, by norm_num⟩, ⟨2, by norm_num⟩} : Finset (Fin (2 ^ 2))) := by
      ext k
      simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.mem_insert, Finset.mem_singleton]
      exact forall_congr' fun i ↦ by
        constructor
        · rintro (h1 | h2)
          · left; exact Fin.ext h1
          · right; exact Fin.ext h2
        · rintro (h1 | h2)
          · left; exact congrArg Fin.val h1
          · right; exact congrArg Fin.val h2
    have hpair_card : ({⟨1, by norm_num⟩, ⟨2, by norm_num⟩} : Finset (Fin (2 ^ 2))).card = 2 := by
      decide
    have hidx_card : idxSet.card = 2 ^ d := by
      rw [hidx_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hpair_card]
    let c' : ℝ := c / (2 : ℝ) ^ d
    let δ' : ℝ := δ / (4 : ℝ) ^ d
    have hc'_pos : 0 < c' := div_pos hc.1 (pow_pos zero_lt_two d)
    have hc'_lt1 : c' < 1 := (div_lt_one (pow_pos zero_lt_two d)).mpr
      (hc.2.trans_le (one_le_pow₀ one_le_two))
    have hδ'_pos : 0 < δ' := div_pos hδ.1 (pow_pos (by norm_num) d)
    have hδ'_lt1 : δ' < 1 := (div_lt_one (pow_pos (by norm_num) d)).mpr
      (hδ.2.trans_le (one_le_pow₀ (by norm_num)))
    refine ⟨hE.closure, c', ⟨hc'_pos, hc'_lt1⟩, δ', ⟨hδ'_pos, hδ'_lt1⟩, fun R ↦ ?_⟩
    obtain ⟨F, hF_free, hF_disj, ME, hME, hQ_vol, hsum⟩ := h R
    let k₁ : Fin d → Fin (2 ^ 2) := fun _ ↦ ⟨1, by norm_num⟩
    have hk₁ : ∀ i : Fin d, (k₁ i : ℕ) = 1 ∨ (k₁ i : ℕ) = 2 := fun _ ↦ .inl rfl
    obtain ⟨Mcl, hMcl⟩ := exists_isLargestFreeCube_of_exists_disjoint R
      ⟨ME.subcube 2 k₁, mem_dyadicDecomp_subcube_two hME.1 k₁,
        disjoint_subcube_two_closure hME.2.1 hk₁⟩
    have hMcl_le : Mcl.vol ≤ ME.vol :=
      pow_le_pow_left₀ Mcl.side_pos.le
        (hME.2.2 Mcl hMcl.1 (hMcl.2.1.mono_right subset_closure)) d
    let F' : Finset (Cube d) := F.biUnion fun Q ↦ idxSet.image (Q.subcube 2)
    refine ⟨F', ?_, ?_, Mcl, hMcl, ?_, ?_⟩
    · intro Q' hQ'
      obtain ⟨Q, hQF, hk⟩ := Finset.mem_biUnion.mp hQ'
      obtain ⟨k, hk_idx, rfl⟩ := Finset.mem_image.mp hk
      exact ⟨mem_dyadicDecomp_subcube_two (hF_free Q hQF).1 k,
        disjoint_subcube_two_closure (hF_free Q hQF).2 (Finset.mem_filter.mp hk_idx).2⟩
    · intro Q₁' hQ₁' Q₂' hQ₂' hne
      obtain ⟨Q₁, hQ₁F, hk₁m⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hQ₁')
      obtain ⟨k₁', _, rfl⟩ := Finset.mem_image.mp hk₁m
      obtain ⟨Q₂, hQ₂F, hk₂m⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hQ₂')
      obtain ⟨k₂', _, rfl⟩ := Finset.mem_image.mp hk₂m
      by_cases hQQ : Q₁ = Q₂
      · subst hQQ
        have hk_ne : k₁' ≠ k₂' := fun heq ↦ hne (heq ▸ rfl)
        exact Q₁.disjoint_subcube_of_ne 2 hk_ne
      · exact (hF_disj hQ₁F hQ₂F hQQ).mono (Q₁.subcube_subset 2 k₁') (Q₂.subcube_subset 2 k₂')
    · intro Q' hQ'
      obtain ⟨Q, hQF, hk⟩ := Finset.mem_biUnion.mp hQ'
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hk
      have h1 := hQ_vol Q hQF
      have hQ'vol : (Q.subcube 2 k).vol = Q.vol / (4 : ℝ) ^ d := by
        rw [Cube.subcube_vol]
        norm_num
      rw [hQ'vol]
      calc δ' * Mcl.vol ≤ δ' * ME.vol := mul_le_mul_of_nonneg_left hMcl_le hδ'_pos.le
        _ = (δ * ME.vol) / (4 : ℝ) ^ d := by dsimp [δ']; ring
        _ ≤ Q.vol / (4 : ℝ) ^ d := div_le_div_of_nonneg_right h1 (by positivity)
    · have hpw_disj :
          Set.PairwiseDisjoint (F : Set (Cube d)) fun Q ↦ idxSet.image (Q.subcube 2) := by
        intro Q₁ hQ₁ Q₂ hQ₂ hQQ
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro Q' h1 h2
        obtain ⟨k₁', _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨k₂', _, hk2⟩ := Finset.mem_image.mp h2
        obtain ⟨x, hx⟩ := (Q₁.subcube 2 k₁').nonempty
        have hx1 := Q₁.subcube_subset 2 k₁' hx
        have hx2 := Q₂.subcube_subset 2 k₂' (hk2 ▸ hx)
        exact Set.disjoint_left.mp (hF_disj hQ₁ hQ₂ hQQ) hx1 hx2
      rw [Finset.sum_biUnion hpw_disj]
      have hsub_sum : ∀ Q ∈ F, ∑ Q' ∈ idxSet.image (Q.subcube 2), Q'.vol = Q.vol / (2 : ℝ) ^ d := by
        intro Q _
        rw [Finset.sum_image fun a _ b _ h ↦ Q.subcube_inj_of_level 2 h]
        have hterm : ∀ k ∈ idxSet, (Q.subcube 2 k).vol = Q.vol / (4 : ℝ) ^ d := fun k _ ↦ by
          rw [Cube.subcube_vol]; norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hidx_card, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat,
          show (2 : ℝ) ^ d * (Q.vol / (4 : ℝ) ^ d) = Q.vol / (2 : ℝ) ^ d by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; field_simp]
      rw [Finset.sum_congr rfl hsub_sum, ← Finset.sum_div]
      calc c' * R.vol = (c * R.vol) / (2 : ℝ) ^ d := by dsimp [c']; ring
        _ ≤ (∑ Q ∈ F, Q.vol) / (2 : ℝ) ^ d := div_le_div_of_nonneg_right hsum (by positivity)

omit [NeZero d] in
private lemma volume_closedBall_le_cube_box (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) ≤ ENNReal.ofReal ((2 * r) ^ d) := by
  let S : Set (Fin d → ℝ) := univ.pi fun i ↦ Icc (x i - r) (x i + r)
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hsub : Metric.closedBall x r ⊆ e ⁻¹' S := fun y hy i _ ↦ by
    have h1 : |y i - x i| ≤ dist y x := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
    have h2 := abs_le.mp (h1.trans (Metric.mem_closedBall.mp hy))
    change x i - r ≤ y i ∧ y i ≤ x i + r
    exact ⟨by linarith, by linarith⟩
  have hm := (measure_mono hsub).trans_eq
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet)
  rw [volume_pi, Measure.pi_pi] at hm
  simp only [Real.volume_Icc, add_sub_sub_cancel, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow (mul_nonneg zero_le_two hr)] at hm
  exact hm

/-- Every weakly porous set has closure of Lebesgue measure zero. -/
theorem IsWeaklyPorous.volume_closure_eq_zero {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsWeaklyPorous E) :
    volume (closure E) = 0 := by
  have hd_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  obtain ⟨_, c, hc, _, _, h⟩ := isWeaklyPorous_closure_iff.mpr hE
  let η : ℝ := c / (2 * √(d : ℝ)) ^ d
  have hη_pos : 0 < η := div_pos hc.1 (pow_pos (by positivity) d)
  have hη_le : η ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 2 * √(d : ℝ) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
      have hsq1 : (1 : ℝ) ≤ √(d : ℝ) := by simpa using Real.sqrt_le_sqrt hd1
      linarith
    exact (div_le_one (pow_pos (by positivity) d)).mpr
      (hc.2.le.trans (one_le_pow₀ h1))
  have hratio_le : ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      volume (closure E ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) ≤
        ENNReal.ofReal (1 - η) := by
    intro x r hr
    let s : ℝ := r / √(d : ℝ)
    have hs_pos : 0 < s := div_pos hr hd_pos
    let R : Cube d := ⟨fun i ↦ x i - s / 2, s, hs_pos⟩
    have hRc : R.center = x := by ext i; simp [R, Cube.center_apply]
    have hR_sub : (R : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall x r := fun y hy ↦ by
      rw [Metric.mem_closedBall]
      have hdist := R.dist_lt_of_mem hy R.center_mem
      rw [hRc] at hdist
      exact hdist.le.trans_eq (by dsimp [R, s]; field_simp [hd_pos.ne'])
    obtain ⟨F, hF_free, hF_disj, _, _, _, hsum⟩ := h R
    have hU_sub : (⋃ Q ∈ F, (Q : Set (EuclideanSpace ℝ (Fin d)))) ⊆
        Metric.closedBall x r \ closure E :=
      iUnion₂_subset fun Q hQ y hyQ ↦
        ⟨hR_sub (Cube.subset_of_mem_dyadicDecomp (hF_free Q hQ).1 hyQ),
          fun hycl ↦ Set.disjoint_left.mp (hF_free Q hQ).2 hyQ hycl⟩
    have hU_meas : ENNReal.ofReal (c * R.vol) ≤ volume (Metric.closedBall x r \ closure E) := by
      calc ENNReal.ofReal (c * R.vol)
        _ ≤ ENNReal.ofReal (∑ Q ∈ F, Q.vol) := ENNReal.ofReal_le_ofReal hsum
        _ = ∑ Q ∈ F, ENNReal.ofReal Q.vol :=
            ENNReal.ofReal_sum_of_nonneg fun Q _ ↦ Q.vol_pos.le
        _ = volume (⋃ Q ∈ F, (Q : Set (EuclideanSpace ℝ (Fin d)))) := by
            rw [measure_biUnion_finset hF_disj fun Q _ ↦ Q.measurableSet]
            simp_rw [Cube.volume_eq]
        _ ≤ volume (Metric.closedBall x r \ closure E) := measure_mono hU_sub
    have hcb_pos : volume (Metric.closedBall x r) ≠ 0 :=
      (Metric.measure_ball_pos volume x hr).trans_le (measure_mono ball_subset_closedBall) |>.ne'
    have hcb_top : volume (Metric.closedBall x r) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hsplit : volume (Metric.closedBall x r) =
        volume (closure E ∩ Metric.closedBall x r) +
          volume (Metric.closedBall x r \ closure E) := by
      have := measure_inter_add_sdiff (μ := volume) (Metric.closedBall x r)
        (isClosed_closure (s := E)).measurableSet
      rw [Set.inter_comm] at this
      exact this.symm
    have hcb_le := volume_closedBall_le_cube_box x hr.le
    have hvol_rel : c * R.vol = η * (2 * r) ^ d := by
      change c * (r / √(d : ℝ)) ^ d = (c / (2 * √(d : ℝ)) ^ d) * (2 * r) ^ d
      rw [div_pow, mul_pow, mul_pow]
      field_simp [hd_pos.ne']
    have hdiff_ge : ENNReal.ofReal η * volume (Metric.closedBall x r) ≤
        volume (Metric.closedBall x r \ closure E) := by
      calc ENNReal.ofReal η * volume (Metric.closedBall x r)
        _ ≤ ENNReal.ofReal η * ENNReal.ofReal ((2 * r) ^ d) :=
            mul_le_mul_right hcb_le _
        _ = ENNReal.ofReal (c * R.vol) := by
            rw [← ENNReal.ofReal_mul hη_pos.le, hvol_rel]
        _ ≤ volume (Metric.closedBall x r \ closure E) := hU_meas
    have hinter_le : volume (closure E ∩ Metric.closedBall x r) ≤
        ENNReal.ofReal (1 - η) * volume (Metric.closedBall x r) := by
      have hadd := add_le_add (le_refl (volume (closure E ∩ Metric.closedBall x r))) hdiff_ge
      rw [← hsplit] at hadd
      have h1 : ENNReal.ofReal (1 - η) + ENNReal.ofReal η = 1 := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hη_le) hη_pos.le]
        simp
      have hcomb : volume (closure E ∩ Metric.closedBall x r) +
            ENNReal.ofReal η * volume (Metric.closedBall x r) ≤
          ENNReal.ofReal (1 - η) * volume (Metric.closedBall x r) +
            ENNReal.ofReal η * volume (Metric.closedBall x r) := by
        calc volume (closure E ∩ Metric.closedBall x r) +
              ENNReal.ofReal η * volume (Metric.closedBall x r)
          _ ≤ volume (Metric.closedBall x r) := hadd
          _ = (ENNReal.ofReal (1 - η) + ENNReal.ofReal η) * volume (Metric.closedBall x r) := by
              rw [h1, one_mul]
          _ = _ := add_mul _ _ _
      exact ENNReal.add_le_add_iff_right
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcb_top) |>.mp hcomb
    exact (ENNReal.div_le_iff_le_mul (.inl hcb_pos) (.inl hcb_top)).mpr hinter_le
  have hae := Besicovitch.ae_tendsto_measure_inter_div volume (closure E)
  have hfalse : ∀ᵐ _ ∂(volume.restrict (closure E)), False := by
    filter_upwards [hae] with x hx
    have hlt1 : ENNReal.ofReal (1 - η) < 1 := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      linarith
    obtain ⟨r, hratio, hr⟩ :=
      ((hx.eventually (eventually_gt_nhds hlt1)).and self_mem_nhdsWithin).exists
    exact hratio.not_ge (hratio_le x hr)
  have hzero : volume.restrict (closure E) univ = 0 := by
    simpa [ae_iff] using hfalse
  simpa using hzero

/-- Every weakly porous set has Lebesgue measure zero. -/
theorem IsWeaklyPorous.volume_eq_zero {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsWeaklyPorous E) :
    volume E = 0 :=
  measure_mono_null subset_closure hE.volume_closure_eq_zero

/-- Every weakly porous set is nowhere dense (`IsNowhereDense E`). -/
theorem IsWeaklyPorous.isNowhereDense {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsWeaklyPorous E) :
    IsNowhereDense E := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hpos := Metric.measure_ball_pos volume x hr
  have hzero : volume (Metric.ball x r) = 0 :=
    measure_mono_null (hball.trans interior_subset) hE.volume_closure_eq_zero
  exact hpos.ne' hzero

end PropertiesW1toW4

end Papers.arxiv_2407_03675
