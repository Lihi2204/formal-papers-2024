module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, "Boundedness of some
   convolution-type operators on metric measure spaces", arXiv:2403.10437,
   https://arxiv.org/abs/2403.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2403_10437.Defs
public import Papers.arxiv_2403_10437.AveragingBounds
public import Papers.arxiv_2403_10437.FilterRegularity

import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Closed-Ball Local-Finiteness Counterexample for Averaging Operators

This module constructs a disjoint-union Vitali metric space refuting closed-ball $L^p$
measurability and boundedness of the averaging operator when bounded finiteness (`IsMetricMeasure`)
is weakened to $\tau$-additivity plus local finiteness, proved under standard Lean axioms.

## Main declarations

* `LocallyFiniteVitaliSumSpace`, `locallyFiniteVitaliMeasure`, `locallyFiniteVitaliFn`,
  `hasEqualRadiusBesicovitch_locallyFiniteVitaliSumSpace`,
  `isTauAdditive_locallyFiniteVitaliMeasure`, `isLocallyFiniteMeasure_locallyFiniteVitaliMeasure`,
  `memLp_locallyFiniteVitaliFn`, `eLpNorm_locallyFiniteVitaliFn`,
  `closedAveragingOp_locallyFiniteVitali_inl`,
  `not_aestronglyMeasurable_closedAveragingOp_locallyFiniteVitali`, and
  `locallyFiniteVitali_closedAveragingOp_counterexample`.

## Source correspondence

* Theorem 2.5 (`\label{constantE}`, `arXiv:2403.10437v1`), closed-ball local-finiteness
  counterexample: `LocallyFiniteVitaliSumSpace`, `locallyFiniteVitaliMeasure`,
  `locallyFiniteVitali_closedAveragingOp_counterexample`.

## Formalization Notes

* In `arXiv:2403.10437v1`, Theorem 2.5 states local finiteness alongside
  $\tau$-additivity without restricting to open balls or requiring bounded Borel sets to have
  finite measure (`IsMetricMeasure`). On $X = [0, 1] \sqcup V$ (`LocallyFiniteVitaliSumSpace`) with
  $\mu = \lambda|_{[0, 1]} \oplus \#_V$ (`locallyFiniteVitaliMeasure`), $(X, d)$ has equal-radius
  Besicovitch constant at most $3$ and $\mu$ is $\tau$-additive and locally finite, yet
  $f = \mathbf{1}_{[0, 1]}$ has $\|f\|_{L^p} = 1$ for all $1 \le p \le \infty$ while
  $A_{1, \mu}^{cl} f(\mathrm{inl}\,t) = 1/2$ on $V$ and $1$ off $V$, which is not $\mu$-a.e.
  strongly measurable. Imposing `IsMetricMeasure` restores separability of $\mathrm{supp}\,\mu$ and
  the closed-ball $L^p$ bound (`eLpNorm_closedAveragingOp_le`).
-/

@[expose] public section

namespace Papers.arxiv_2403_10437

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

/-- Disjoint-union metric space $[0, 1] \sqcup V$ combining the unit interval `vitaliSpace` with
an isolated copy of the Vitali transversal `vitaliTransversal`. -/
inductive LocallyFiniteVitaliSumSpace : Type
  | /-- Left inclusion from the compact unit interval $[0, 1]$. -/
    inl (t : vitaliSpace) : LocallyFiniteVitaliSumSpace
  | /-- Right inclusion from the Vitali transversal $V \subseteq [0, 1)$. -/
    inr (v : ↥vitaliTransversal) : LocallyFiniteVitaliSumSpace

private def lfVitaliCoord : LocallyFiniteVitaliSumSpace → ℝ
  | .inl t => t.1
  | .inr v => v.1

private lemma abs_lfVitaliCoord_sub_le_one (x y : LocallyFiniteVitaliSumSpace) :
    |lfVitaliCoord x - lfVitaliCoord y| ≤ 1 := by
  have hx : lfVitaliCoord x ∈ Set.Icc (0 : ℝ) 1 := by
    cases x with | inl t => exact t.2 | inr v => exact vitaliTransversal_subset_Icc v.2
  have hy : lfVitaliCoord y ∈ Set.Icc (0 : ℝ) 1 := by
    cases y with | inl t => exact t.2 | inr v => exact vitaliTransversal_subset_Icc v.2
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- Distance function on `LocallyFiniteVitaliSumSpace`: $|s - t|$ on $[0, 1]$, $1 + |t - v| / 2$
across components, and $1 + |u - v| / 2$ between distinct points of $V$. -/
noncomputable def locallyFiniteVitaliDist :
    LocallyFiniteVitaliSumSpace → LocallyFiniteVitaliSumSpace → ℝ
  | .inl s, .inl t => |s.1 - t.1|
  | .inl t, .inr v => 1 + |t.1 - v.1| / 2
  | .inr v, .inl t => 1 + |v.1 - t.1| / 2
  | .inr u, .inr v =>
    let _ := Classical.propDecidable (u = v)
    if u = v then 0 else 1 + |u.1 - v.1| / 2

private lemma lfVitaliDist_self (x : LocallyFiniteVitaliSumSpace) :
    locallyFiniteVitaliDist x x = 0 := by cases x <;> simp [locallyFiniteVitaliDist]

private lemma lfVitaliDist_nonneg (x y : LocallyFiniteVitaliSumSpace) :
    0 ≤ locallyFiniteVitaliDist x y := by
  classical
  cases x <;> cases y <;> simp only [locallyFiniteVitaliDist]
  · exact abs_nonneg _
  · positivity
  · positivity
  · split_ifs <;> positivity

private lemma lfVitaliDist_triangle (x y z : LocallyFiniteVitaliSumSpace) :
    locallyFiniteVitaliDist x z ≤ locallyFiniteVitaliDist x y + locallyFiniteVitaliDist y z := by
  classical
  if hxz : x = z then
    rw [hxz, lfVitaliDist_self]; linarith [lfVitaliDist_nonneg z y, lfVitaliDist_nonneg y z]
  else if hxy : x = y then
    rw [hxy, lfVitaliDist_self, zero_add]
  else if hyz : y = z then
    rw [← hyz, lfVitaliDist_self, add_zero]
  else
    have htri := abs_sub_le (lfVitaliCoord x) (lfVitaliCoord y) (lfVitaliCoord z)
    have h1 := abs_lfVitaliCoord_sub_le_one x z
    cases x with
    | inl s =>
      cases y with
      | inl t =>
        cases z with
        | inl u => simpa [locallyFiniteVitaliDist, lfVitaliCoord] using htri
        | inr w =>
          simp only [locallyFiniteVitaliDist, lfVitaliCoord] at htri ⊢
          linarith [abs_nonneg (s.1 - t.1)]
      | inr v =>
        cases z with
        | inl u =>
          simp only [locallyFiniteVitaliDist, lfVitaliCoord] at h1 ⊢
          linarith [abs_nonneg (s.1 - v.1), abs_nonneg (v.1 - u.1)]
        | inr w =>
          have hvw : v ≠ w := fun h ↦ hyz (congrArg LocallyFiniteVitaliSumSpace.inr h)
          simp only [locallyFiniteVitaliDist, lfVitaliCoord, ite_eq_right hvw] at htri ⊢; linarith
    | inr u =>
      cases y with
      | inl t =>
        cases z with
        | inl w =>
          simp only [locallyFiniteVitaliDist, lfVitaliCoord] at htri ⊢
          linarith [abs_nonneg (t.1 - w.1)]
        | inr w =>
          have huw : u ≠ w := fun h ↦ hxz (congrArg LocallyFiniteVitaliSumSpace.inr h)
          simp only [locallyFiniteVitaliDist, lfVitaliCoord, ite_eq_right huw] at htri ⊢; linarith
      | inr v =>
        have huv : u ≠ v := fun h ↦ hxy (congrArg LocallyFiniteVitaliSumSpace.inr h)
        cases z with
        | inl w =>
          simp only [locallyFiniteVitaliDist, lfVitaliCoord, ite_eq_right huv] at htri ⊢; linarith
        | inr w =>
          have huw : u ≠ w := fun h ↦ hxz (congrArg LocallyFiniteVitaliSumSpace.inr h)
          have hvw : v ≠ w := fun h ↦ hyz (congrArg LocallyFiniteVitaliSumSpace.inr h)
          simp only [locallyFiniteVitaliDist, lfVitaliCoord, ite_eq_right huv, ite_eq_right huw,
            ite_eq_right hvw] at htri ⊢
          linarith

/-- Metric space structure on `LocallyFiniteVitaliSumSpace`. -/
noncomputable instance instMetricSpaceLocallyFiniteVitaliSumSpace :
    MetricSpace LocallyFiniteVitaliSumSpace where
  dist := locallyFiniteVitaliDist
  dist_self := by exact lfVitaliDist_self
  dist_comm x y := by
    classical
    cases x with
    | inl s => cases y <;> simp [locallyFiniteVitaliDist, abs_sub_comm]
    | inr u =>
      cases y with
      | inl t => simp [locallyFiniteVitaliDist, abs_sub_comm]
      | inr v =>
        by_cases huv : u = v
        · subst huv; simp [locallyFiniteVitaliDist]
        · have hvu : v ≠ u := Ne.symm huv
          simp [locallyFiniteVitaliDist, huv, hvu, abs_sub_comm]
  dist_triangle := by exact lfVitaliDist_triangle
  eq_of_dist_eq_zero {x y} h := by
    classical
    cases x with
    | inl s =>
      cases y with
      | inl t =>
        simp only [locallyFiniteVitaliDist, abs_eq_zero, sub_eq_zero] at h
        exact congrArg LocallyFiniteVitaliSumSpace.inl (Subtype.ext h)
      | inr v => simp only [locallyFiniteVitaliDist] at h; linarith [abs_nonneg (s.1 - v.1)]
    | inr u =>
      cases y with
      | inl t => simp only [locallyFiniteVitaliDist] at h; linarith [abs_nonneg (u.1 - t.1)]
      | inr v =>
        by_cases huv : u = v
        · exact congrArg LocallyFiniteVitaliSumSpace.inr huv
        · simp only [locallyFiniteVitaliDist, ite_eq_right huv] at h
          linarith [abs_nonneg (u.1 - v.1)]

/-- Distance between two left points in `LocallyFiniteVitaliSumSpace`. -/
@[simp, grind =]
theorem LocallyFiniteVitaliSumSpace.dist_inl_inl (s t : vitaliSpace) :
    dist (LocallyFiniteVitaliSumSpace.inl s) (LocallyFiniteVitaliSumSpace.inl t) = |s.1 - t.1| :=
  rfl

/-- Distance between a left point and a right point in `LocallyFiniteVitaliSumSpace`. -/
@[simp, grind =]
theorem LocallyFiniteVitaliSumSpace.dist_inl_inr (t : vitaliSpace) (v : ↥vitaliTransversal) :
    dist (LocallyFiniteVitaliSumSpace.inl t) (LocallyFiniteVitaliSumSpace.inr v) =
      1 + |t.1 - v.1| / 2 := rfl

/-- Distance between a right point and a left point in `LocallyFiniteVitaliSumSpace`. -/
@[simp, grind =]
theorem LocallyFiniteVitaliSumSpace.dist_inr_inl (v : ↥vitaliTransversal) (t : vitaliSpace) :
    dist (LocallyFiniteVitaliSumSpace.inr v) (LocallyFiniteVitaliSumSpace.inl t) =
      1 + |v.1 - t.1| / 2 := rfl

/-- Distance between two right points in `LocallyFiniteVitaliSumSpace`. -/
@[simp, grind =]
theorem LocallyFiniteVitaliSumSpace.dist_inr_inr (u v : ↥vitaliTransversal) :
    dist (LocallyFiniteVitaliSumSpace.inr u) (LocallyFiniteVitaliSumSpace.inr v) =
      (let _ := Classical.propDecidable (u = v); if u = v then 0 else 1 + |u.1 - v.1| / 2) := rfl

/-- Borel measurable space on `LocallyFiniteVitaliSumSpace`. -/
noncomputable instance instMeasurableSpaceLocallyFiniteVitaliSumSpace :
    MeasurableSpace LocallyFiniteVitaliSumSpace := borel LocallyFiniteVitaliSumSpace

/-- `LocallyFiniteVitaliSumSpace` is equipped with its Borel $\sigma$-algebra. -/
instance instBorelSpaceLocallyFiniteVitaliSumSpace : BorelSpace LocallyFiniteVitaliSumSpace := ⟨rfl⟩

private lemma dist_le_three_halves_lfVitali (x y : LocallyFiniteVitaliSumSpace) :
    dist x y ≤ 3 / 2 := by
  classical
  have h1 := abs_lfVitaliCoord_sub_le_one x y
  cases x <;> cases y <;> simp only [LocallyFiniteVitaliSumSpace.dist_inl_inl,
    LocallyFiniteVitaliSumSpace.dist_inl_inr, LocallyFiniteVitaliSumSpace.dist_inr_inl,
    LocallyFiniteVitaliSumSpace.dist_inr_inr, lfVitaliCoord] at h1 ⊢
  · linarith
  · linarith
  · linarith
  · split_ifs <;> linarith

private lemma one_le_dist_inr_of_ne {v : ↥vitaliTransversal} {x : LocallyFiniteVitaliSumSpace}
    (hx : x ≠ .inr v) : 1 ≤ dist x (.inr v) := by
  cases x with
  | inl t => rw [LocallyFiniteVitaliSumSpace.dist_inl_inr]; linarith [abs_nonneg (t.1 - v.1)]
  | inr u =>
    have huv : u ≠ v := fun h ↦ hx (congrArg LocallyFiniteVitaliSumSpace.inr h)
    rw [LocallyFiniteVitaliSumSpace.dist_inr_inr, ite_eq_right huv]
    linarith [abs_nonneg (u.1 - v.1)]

private lemma ball_inl_subset_range_inl (t : vitaliSpace) {r : ℝ} (hr : r ≤ 1) :
    Metric.ball (LocallyFiniteVitaliSumSpace.inl t) r ⊆
      Set.range LocallyFiniteVitaliSumSpace.inl := by
  intro x hx; rw [Metric.mem_ball] at hx
  cases x with
  | inl s => exact mem_range_self s
  | inr v => rw [LocallyFiniteVitaliSumSpace.dist_inr_inl] at hx; linarith [abs_nonneg (v.1 - t.1)]

private lemma ball_inr_eq_singleton (v : ↥vitaliTransversal) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Metric.ball (LocallyFiniteVitaliSumSpace.inr v) r = {LocallyFiniteVitaliSumSpace.inr v} := by
  ext x; simp only [Metric.mem_ball, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, dist_self]; exact hr0⟩
  by_contra hne; linarith [one_le_dist_inr_of_ne hne]

private lemma card_le_two_of_coord_sep {α : Type*} [Fintype α] (y₀ δ : ℝ) (f : α → ℝ)
    (hclose : ∀ i, |f i - y₀| < δ) (hsep : Pairwise fun i j ↦ δ ≤ |f i - f j|) :
    Fintype.card α ≤ 2 := by
  let sgn : α → Bool := fun i ↦ decide (y₀ ≤ f i)
  have hinj : Function.Injective sgn := fun i j hij ↦ by
    by_contra hne
    have hlt : |f i - f j| < δ := by
      have hi := hclose i; have hj := hclose j
      by_cases hle : y₀ ≤ f i
      · have hleb : y₀ ≤ f j := of_decide_eq_true (by simpa [sgn, hle] using hij.symm)
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hi
        rw [abs_of_nonneg (sub_nonneg.mpr hleb)] at hj
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · have hlta : f i < y₀ := not_le.mp hle
        have hltb : f j < y₀ := not_le.mp fun hleb ↦ by simp [sgn, hle, hleb] at hij
        rw [abs_of_neg (sub_neg.mpr hlta)] at hi
        rw [abs_of_neg (sub_neg.mpr hltb)] at hj
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hd : δ ≤ |f i - f j| := hsep hne
    linarith
  simpa [Fintype.card_bool] using Fintype.card_le_of_injective sgn hinj

private lemma lfVitali_open_besicovitch_bound (y : LocallyFiniteVitaliSumSpace) (k : ℕ)
    (c : Fin k → LocallyFiniteVitaliSumSpace) {r : ℝ} (hr : 0 < r)
    (hyc : ∀ i, dist y (c i) < r)
    (hsep : Pairwise fun i j : Fin k ↦ r ≤ dist (c i) (c j)) : k ≤ 3 := by
  classical
  by_cases hr32 : 3 / 2 < r
  · have hsub : Subsingleton (Fin k) := ⟨fun i j ↦ by
      by_contra hne
      have hd : r ≤ dist (c i) (c j) := hsep hne
      linarith [dist_le_three_halves_lfVitali (c i) (c j)]⟩
    have h1 : Fintype.card (Fin k) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    simp only [Fintype.card_fin] at h1; omega
  · by_cases hr1 : r ≤ 1
    · cases y with
      | inr v =>
        have hsub : Subsingleton (Fin k) := ⟨fun i j ↦ by
          have hc : ∀ m, c m = .inr v := fun m ↦ mem_singleton_iff.mp
            (ball_inr_eq_singleton v hr hr1 ▸ Metric.mem_ball'.mpr (hyc m))
          by_contra hne; have hd : r ≤ dist (c i) (c j) := hsep hne
          rw [hc i, hc j, dist_self] at hd; linarith⟩
        have h1 : Fintype.card (Fin k) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
        simp only [Fintype.card_fin] at h1; omega
      | inl y₀ =>
        have hex : ∀ i, ∃ t : vitaliSpace, .inl t = c i := fun i ↦
          ball_inl_subset_range_inl y₀ hr1 (Metric.mem_ball'.mpr (hyc i))
        choose t ht using hex
        have hcard : Fintype.card (Fin k) ≤ 2 :=
          card_le_two_of_coord_sep y₀.1 r (fun i ↦ (t i).1)
            (fun m ↦ by simpa [← ht m, abs_sub_comm] using hyc m)
            (fun i j hne ↦ by
              have hd : r ≤ dist (c i) (c j) := hsep hne
              rwa [← ht i, ← ht j, LocallyFiniteVitaliSumSpace.dist_inl_inl] at hd)
        simp only [Fintype.card_fin] at hcard; omega
    · have hr_gt1 : 1 < r := not_le.mp hr1
      let isLeft : LocallyFiniteVitaliSumSpace → Bool | .inl _ => true | .inr _ => false
      let SL : Finset (Fin k) := Finset.univ.filter fun i ↦ isLeft (c i) = true
      let SR : Finset (Fin k) := Finset.univ.filter fun i ↦ isLeft (c i) = false
      have hcard_split : k = SL.card + SR.card := by
        have hunion : SL ∪ SR = Finset.univ := by
          ext i; simp only [SL, SR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases isLeft (c i) <;> simp
        have hdisj : Disjoint SL SR := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
          rw [h1] at h2; exact Bool.noConfusion h2
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
      have hSL_le : SL.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
        by_contra hne
        have hiL := (Finset.mem_filter.mp hi).2; have hjL := (Finset.mem_filter.mp hj).2
        cases hci : c i with
        | inr _ => simp [isLeft, hci] at hiL
        | inl s =>
          cases hcj : c j with
          | inr _ => simp [isLeft, hcj] at hjL
          | inl t =>
            have hd : r ≤ dist (c i) (c j) := hsep hne
            have hle1 : |s.1 - t.1| ≤ 1 := by
              simpa [lfVitaliCoord] using abs_lfVitaliCoord_sub_le_one (.inl s) (.inl t)
            rw [hci, hcj, LocallyFiniteVitaliSumSpace.dist_inl_inl] at hd; linarith
      have hSR_le : Fintype.card ↥SR ≤ 2 :=
        card_le_two_of_coord_sep (lfVitaliCoord y) (2 * (r - 1)) (fun i ↦ lfVitaliCoord (c i.1))
          (fun i ↦ by
            have hiR := (Finset.mem_filter.mp i.2).2
            cases hci : c i.1 with
            | inl _ => simp [isLeft, hci] at hiR
            | inr w =>
              have hw : dist y (.inr w) < r := hci ▸ hyc i.1
              cases y with
              | inl y₀ =>
                rw [LocallyFiniteVitaliSumSpace.dist_inl_inr, abs_sub_comm] at hw
                dsimp [lfVitaliCoord]; linarith
              | inr y₀ =>
                rw [LocallyFiniteVitaliSumSpace.dist_inr_inr] at hw; split_ifs at hw with hyw
                · subst hyw; simp [lfVitaliCoord]; linarith
                · rw [abs_sub_comm] at hw; dsimp [lfVitaliCoord]; linarith)
          (fun i j hne ↦ by
            have hne_val : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h)
            have hiR := (Finset.mem_filter.mp i.2).2; have hjR := (Finset.mem_filter.mp j.2).2
            cases hci : c i.1 with
            | inl _ => simp [isLeft, hci] at hiR
            | inr u =>
              cases hcj : c j.1 with
              | inl _ => simp [isLeft, hcj] at hjR
              | inr v =>
                have hd : r ≤ dist (c i.1) (c j.1) := hsep hne_val
                rw [hci, hcj, LocallyFiniteVitaliSumSpace.dist_inr_inr] at hd
                dsimp only; rw [hci, hcj]; dsimp [lfVitaliCoord]; split_ifs at hd <;> linarith)
      simp only [Fintype.card_coe] at hSR_le; omega

/-- `LocallyFiniteVitaliSumSpace` satisfies the equal-radius Besicovitch intersection property with
constant $3$. -/
theorem hasEqualRadiusBesicovitch_locallyFiniteVitaliSumSpace :
    HasEqualRadiusBesicovitch LocallyFiniteVitaliSumSpace 3 := by
  refine ⟨by norm_num, ?_⟩
  rw [equalRadiusBesicovitchConst_eq_open]
  refine iSup_le fun y ↦ iSup₂_le fun 𝒞 h𝒞 ↦ ?_
  classical
  rcases h𝒞 with ⟨r, c, hr, hB, hsep⟩
  rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
  let s' : Finset 𝒞 := s.filter fun B ↦ y ∈ B.1
  have hsum : ∑ B ∈ s, B.1.indicator (1 : LocallyFiniteVitaliSumSpace → ℝ≥0∞) y =
      (s'.card : ℝ≥0∞) := by
    calc
      ∑ B ∈ s, B.1.indicator (1 : LocallyFiniteVitaliSumSpace → ℝ≥0∞) y
        = ∑ _B ∈ s', (1 : ℝ≥0∞) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun B _ ↦ by by_cases hy : y ∈ B.1 <;> simp [hy]
      _ = (s'.card : ℝ≥0∞) := by simp
  rw [hsum, ENNReal.ofReal_ofNat]
  let e : Fin s'.card ≃ ↥s' := s'.equivFin.symm
  have hcard : s'.card ≤ 3 :=
    lfVitali_open_besicovitch_bound y s'.card (fun i ↦ c (e i).1) hr
      (fun i ↦ by
        have hyB : y ∈ ((e i).1 : Set LocallyFiniteVitaliSumSpace) :=
          (Finset.mem_filter.mp (e i).2).2
        rwa [hB (e i).1, Metric.mem_ball] at hyB)
      (fun i j hij ↦ by
        have hne : (e i).1 ≠ (e j).1 := fun h' ↦ hij (e.injective (Subtype.ext h'))
        have hnot := (hsep hne).1
        rw [hB (e j).1, Metric.mem_ball] at hnot; exact not_lt.mp hnot)
  exact_mod_cast hcard

private lemma isometry_lfVitali_inl : Isometry LocallyFiniteVitaliSumSpace.inl :=
  Isometry.of_dist_eq fun s t ↦ by
    rw [LocallyFiniteVitaliSumSpace.dist_inl_inl, Subtype.dist_eq, Real.dist_eq]

private lemma isOpen_range_lfVitali_inl : IsOpen (Set.range LocallyFiniteVitaliSumSpace.inl) :=
  Metric.isOpen_iff.mpr fun _ ⟨t, ht⟩ ↦ ht ▸ ⟨1, zero_lt_one, ball_inl_subset_range_inl t le_rfl⟩

private lemma isOpen_singleton_lfVitali_inr (v : ↥vitaliTransversal) :
    IsOpen ({LocallyFiniteVitaliSumSpace.inr v} : Set LocallyFiniteVitaliSumSpace) := by
  rw [← ball_inr_eq_singleton v (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]
  exact Metric.isOpen_ball

private lemma isOpen_subset_range_lfVitali_inr {S : Set LocallyFiniteVitaliSumSpace}
    (hS : S ⊆ Set.range LocallyFiniteVitaliSumSpace.inr) : IsOpen S := by
  have hEq : S = ⋃ x ∈ S, ({x} : Set LocallyFiniteVitaliSumSpace) := by ext z; simp
  rw [hEq]
  exact isOpen_biUnion fun x hx ↦ by obtain ⟨v, rfl⟩ := hS hx; exact isOpen_singleton_lfVitali_inr v

private lemma isOpen_range_lfVitali_inr : IsOpen (Set.range LocallyFiniteVitaliSumSpace.inr) :=
  isOpen_subset_range_lfVitali_inr Subset.rfl

private lemma compl_range_lfVitali_inl :
    (Set.range LocallyFiniteVitaliSumSpace.inl)ᶜ = Set.range LocallyFiniteVitaliSumSpace.inr := by
  ext x; cases x <;> simp

private lemma measurableEmbedding_lfVitali_inl :
    MeasurableEmbedding LocallyFiniteVitaliSumSpace.inl :=
  Topology.IsOpenEmbedding.measurableEmbedding
    ⟨isometry_lfVitali_inl.isEmbedding, isOpen_range_lfVitali_inl⟩

/-- Locally finite $\tau$-additive Borel measure $\lambda|_{[0, 1]} \oplus \#_V$ on
`LocallyFiniteVitaliSumSpace`, combining the pushforward of `vitaliMeasure` on $[0, 1]$ with
counting measure restricted to the isolated Vitali component $V$. -/
noncomputable def locallyFiniteVitaliMeasure : Measure LocallyFiniteVitaliSumSpace :=
  vitaliMeasure.map LocallyFiniteVitaliSumSpace.inl +
    Measure.count.restrict (Set.range LocallyFiniteVitaliSumSpace.inr)

/-- Explicit unfolding of `locallyFiniteVitaliMeasure`. -/
theorem locallyFiniteVitaliMeasure_def :
    locallyFiniteVitaliMeasure =
      vitaliMeasure.map LocallyFiniteVitaliSumSpace.inl +
        Measure.count.restrict (Set.range LocallyFiniteVitaliSumSpace.inr) := rfl

private lemma isTauAdditive_add {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ₁ μ₂ : Measure X} (h₁ : IsTauAdditive μ₁) (h₂ : IsTauAdditive μ₂) :
    IsTauAdditive (μ₁ + μ₂) := by
  classical
  intro 𝒞 h𝒞
  refine le_antisymm ?_ (iSup₂_le fun ℱ hℱ ↦
    measure_mono (iUnion₂_subset fun _ hU ↦ subset_sUnion_of_mem (hℱ hU)))
  let Sub : Type _ := {ℱ : Finset (Set X) // (↑ℱ : Set (Set X)) ⊆ 𝒞}
  have _ : Nonempty Sub := ⟨⟨∅, by simp⟩⟩
  have hsup : ∀ ν : Measure X,
      (⨆ (ℱ : Finset (Set X)) (_ : (↑ℱ : Set (Set X)) ⊆ 𝒞), ν (⋃ U ∈ ℱ, U)) =
        ⨆ S : Sub, ν (⋃ U ∈ S.1, U) := fun ν ↦
    le_antisymm (iSup₂_le fun ℱ hℱ ↦ le_iSup (fun S : Sub ↦ ν (⋃ U ∈ S.1, U)) ⟨ℱ, hℱ⟩)
      (iSup_le fun S ↦ le_iSup₂_of_le S.1 S.2 le_rfl)
  rw [add_apply, h₁ 𝒞 h𝒞, h₂ 𝒞 h𝒞, hsup μ₁, hsup μ₂, ENNReal.iSup_add]
  refine iSup_le fun S₁ ↦ ?_; rw [ENNReal.add_iSup]; refine iSup_le fun S₂ ↦ ?_
  let ℱ : Finset (Set X) := S₁.1 ∪ S₂.1
  have hℱ : (↑ℱ : Set (Set X)) ⊆ 𝒞 := by rw [Finset.coe_union]; exact union_subset S₁.2 S₂.2
  have hm₁ : μ₁ (⋃ U ∈ S₁.1, U) ≤ μ₁ (⋃ U ∈ ℱ, U) :=
    measure_mono (iUnion₂_mono' fun U hU ↦ ⟨U, Finset.mem_union_left S₂.1 hU, Subset.rfl⟩)
  have hm₂ : μ₂ (⋃ U ∈ S₂.1, U) ≤ μ₂ (⋃ U ∈ ℱ, U) :=
    measure_mono (iUnion₂_mono' fun U hU ↦ ⟨U, Finset.mem_union_right S₁.1 hU, Subset.rfl⟩)
  exact (add_le_add hm₁ hm₂).trans (le_iSup₂_of_le ℱ hℱ (by rw [add_apply]))

private lemma isTauAdditive_map_inl :
    IsTauAdditive (vitaliMeasure.map LocallyFiniteVitaliSumSpace.inl) := by
  classical
  have hvit : IsTauAdditive vitaliMeasure := IsTauAdditive.of_separableSpace vitaliMeasure
  intro 𝒞 h𝒞
  refine le_antisymm ?_ (iSup₂_le fun ℱ hℱ ↦
    measure_mono (iUnion₂_subset fun _ hU ↦ subset_sUnion_of_mem (hℱ hU)))
  rw [Measure.map_apply measurableEmbedding_lfVitali_inl.measurable
    (isOpen_sUnion h𝒞).measurableSet]
  have hpre : LocallyFiniteVitaliSumSpace.inl ⁻¹' (⋃₀ 𝒞) =
      ⋃ U : ↥𝒞, LocallyFiniteVitaliSumSpace.inl ⁻¹' U.1 := by ext t; simp
  rw [hpre, hvit.measure_iUnion (fun U : ↥𝒞 ↦ LocallyFiniteVitaliSumSpace.inl ⁻¹' U.1)
    (fun U ↦ (h𝒞 U.1 U.2).preimage isometry_lfVitali_inl.continuous)]
  refine iSup_le fun s ↦ ?_
  let ℱ : Finset (Set LocallyFiniteVitaliSumSpace) := s.image Subtype.val
  have hℱ : (↑ℱ : Set (Set LocallyFiniteVitaliSumSpace)) ⊆ 𝒞 := fun _ hV ↦ by
    rcases Finset.mem_image.mp hV with ⟨W, _, rfl⟩; exact W.2
  have hopenℱ : IsOpen (⋃ U ∈ ℱ, U) := isOpen_biUnion fun U hU ↦ h𝒞 U (hℱ hU)
  refine le_iSup₂_of_le ℱ hℱ ?_
  rw [Measure.map_apply measurableEmbedding_lfVitali_inl.measurable hopenℱ.measurableSet]
  refine measure_mono fun t ht ↦ ?_
  rcases mem_iUnion₂.mp ht with ⟨W, hWs, htW⟩
  exact mem_iUnion₂.mpr ⟨W.1, Finset.mem_image_of_mem Subtype.val hWs, htW⟩

private lemma isTauAdditive_count_restrict_inr :
    IsTauAdditive (Measure.count.restrict (Set.range LocallyFiniteVitaliSumSpace.inr)) := by
  classical
  let R : Set LocallyFiniteVitaliSumSpace := Set.range LocallyFiniteVitaliSumSpace.inr
  have hRmeas : MeasurableSet R := isOpen_range_lfVitali_inr.measurableSet
  intro 𝒞 _
  refine le_antisymm ?_ (iSup₂_le fun ℱ hℱ ↦
    measure_mono (iUnion₂_subset fun _ hU ↦ subset_sUnion_of_mem (hℱ hU)))
  let S : Set LocallyFiniteVitaliSumSpace := (⋃₀ 𝒞) ∩ R
  rw [Measure.restrict_apply' hRmeas,
    Measure.count_apply (isOpen_subset_range_lfVitali_inr inter_subset_right).measurableSet]
  have cover_finset : ∀ t : Finset LocallyFiniteVitaliSumSpace, (↑t : Set _) ⊆ S →
      (t.card : ℝ≥0∞) ≤ ⨆ (ℱ : Finset (Set LocallyFiniteVitaliSumSpace)) (_ : (↑ℱ : Set _) ⊆ 𝒞),
        (Measure.count.restrict R) (⋃ V ∈ ℱ, V) := fun t ht ↦ by
    choose U₀ hU₀𝒞 hxU₀ using fun x : ↥t ↦ mem_sUnion.mp (ht x.2).1
    let ℱ : Finset (Set LocallyFiniteVitaliSumSpace) := Finset.univ.image U₀
    have hℱ : (↑ℱ : Set _) ⊆ 𝒞 := fun V hV ↦ by
      rcases Finset.mem_image.mp hV with ⟨x, _, rfl⟩; exact hU₀𝒞 x
    refine le_iSup₂_of_le ℱ hℱ ?_
    rw [Measure.restrict_apply' hRmeas,
      Measure.count_apply (isOpen_subset_range_lfVitali_inr inter_subset_right).measurableSet]
    have ht_sub : (↑t : Set _) ⊆ (⋃ V ∈ ℱ, V) ∩ R := fun x hx ↦
      ⟨mem_iUnion₂.mpr ⟨U₀ ⟨x, hx⟩, Finset.mem_image_of_mem U₀ (Finset.mem_univ _),
        hxU₀ ⟨x, hx⟩⟩, (ht hx).2⟩
    have h1 := Set.encard_le_encard ht_sub
    rw [Set.encard_coe_eq_coe_finsetCard] at h1; exact_mod_cast h1
  by_cases hfin : S.Finite
  · rw [hfin.encard_eq_coe_toFinset_card]; exact_mod_cast cover_finset hfin.toFinset (by simp)
  · rw [Set.Infinite.encard_eq hfin]
    refine le_of_forall_lt fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (show b < ∞ from hb).ne
    obtain ⟨t, htsub, htcard⟩ := Set.Infinite.exists_subset_card_eq hfin n
    exact hn.trans_le (htcard ▸ cover_finset t htsub)

/-- `locallyFiniteVitaliMeasure` is $\tau$-additive on `LocallyFiniteVitaliSumSpace`. -/
theorem isTauAdditive_locallyFiniteVitaliMeasure : IsTauAdditive locallyFiniteVitaliMeasure :=
  isTauAdditive_add isTauAdditive_map_inl isTauAdditive_count_restrict_inr

private lemma locallyFiniteVitaliMeasure_range_inl :
    locallyFiniteVitaliMeasure (Set.range LocallyFiniteVitaliSumSpace.inl) = 1 := by
  have hinter : Set.range LocallyFiniteVitaliSumSpace.inl ∩
      Set.range LocallyFiniteVitaliSumSpace.inr = ∅ := by
    rw [← compl_range_lfVitali_inl, inter_compl_self]
  have hpre : LocallyFiniteVitaliSumSpace.inl ⁻¹'
      Set.range LocallyFiniteVitaliSumSpace.inl = Set.univ := by ext t; simp
  rw [locallyFiniteVitaliMeasure_def, add_apply,
    Measure.map_apply measurableEmbedding_lfVitali_inl.measurable
      isOpen_range_lfVitali_inl.measurableSet,
    Measure.restrict_apply' isOpen_range_lfVitali_inr.measurableSet,
    hpre, hinter, vitaliMeasure_univ, measure_empty, add_zero]

private lemma locallyFiniteVitaliMeasure_singleton_inr (v : ↥vitaliTransversal) :
    locallyFiniteVitaliMeasure {LocallyFiniteVitaliSumSpace.inr v} = 1 := by
  have hpre : LocallyFiniteVitaliSumSpace.inl ⁻¹' {LocallyFiniteVitaliSumSpace.inr v} = ∅ := by
    ext t; simp
  have hinter : ({LocallyFiniteVitaliSumSpace.inr v} : Set LocallyFiniteVitaliSumSpace) ∩
      Set.range LocallyFiniteVitaliSumSpace.inr = {LocallyFiniteVitaliSumSpace.inr v} :=
    inter_eq_left.mpr (singleton_subset_iff.mpr (mem_range_self v))
  rw [locallyFiniteVitaliMeasure_def, add_apply,
    Measure.map_apply measurableEmbedding_lfVitali_inl.measurable
      (isOpen_singleton_lfVitali_inr v).measurableSet,
    Measure.restrict_apply' isOpen_range_lfVitali_inr.measurableSet,
    hpre, hinter, measure_empty, Measure.count_singleton, zero_add]

/-- `locallyFiniteVitaliMeasure` is locally finite (every open ball of radius $1/2$ has measure at
most $1$). -/
theorem isLocallyFiniteMeasure_locallyFiniteVitaliMeasure :
    IsLocallyFiniteMeasure locallyFiniteVitaliMeasure := by
  refine ⟨fun x ↦ ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds x (by norm_num), ?_⟩⟩
  cases x with
  | inl t =>
    refine (measure_mono (ball_inl_subset_range_inl t (by norm_num))).trans_lt ?_
    rw [locallyFiniteVitaliMeasure_range_inl]; exact ENNReal.one_lt_top
  | inr v =>
    rw [ball_inr_eq_singleton v (by norm_num) (by norm_num),
      locallyFiniteVitaliMeasure_singleton_inr]
    exact ENNReal.one_lt_top

/-- `locallyFiniteVitaliMeasure` is not boundedly finite: the isolated Vitali component has bounded
diameter at most $3/2$ yet infinite measure. -/
theorem not_isBoundedFiniteMeasure_locallyFiniteVitaliMeasure :
    ¬ IsBoundedFiniteMeasure locallyFiniteVitaliMeasure := by
  intro hbf
  have hfin_inr : locallyFiniteVitaliMeasure (Set.range LocallyFiniteVitaliSumSpace.inr) < ∞ :=
    hbf (Set.range LocallyFiniteVitaliSumSpace.inr) isOpen_range_lfVitali_inr.measurableSet
      (Metric.isBounded_iff.mpr ⟨3 / 2, fun x _ y _ ↦ dist_le_three_halves_lfVitali x y⟩)
  have hinf_V : vitaliTransversal.Infinite := fun hVfin ↦
    not_nullMeasurableSet_vitaliTransversal hVfin.measurableSet.nullMeasurableSet
  have _ : Infinite ↥vitaliTransversal := hinf_V.to_subtype
  have hinf_range : (Set.range LocallyFiniteVitaliSumSpace.inr).Infinite :=
    Set.infinite_range_of_injective fun _ _ h ↦ by cases h; rfl
  have htop : locallyFiniteVitaliMeasure (Set.range LocallyFiniteVitaliSumSpace.inr) = ∞ := by
    rw [locallyFiniteVitaliMeasure_def, add_apply, Measure.restrict_apply_self,
      Measure.count_apply_infinite hinf_range, add_top]
  exact hfin_inr.ne htop

/-- `(LocallyFiniteVitaliSumSpace, locallyFiniteVitaliMeasure)` is not a metric measure space. -/
theorem not_isMetricMeasure_locallyFiniteVitaliMeasure :
    ¬ IsMetricMeasure locallyFiniteVitaliMeasure :=
  fun hμ ↦ not_isBoundedFiniteMeasure_locallyFiniteVitaliMeasure hμ.isBoundedFiniteMeasure

/-- Indicator function $\mathbf{1}_{[0, 1]} : [0, 1] \sqcup V \to \mathbb{R}$ taking value $1$ on
the left component and $0$ on the right component. -/
def locallyFiniteVitaliFn : LocallyFiniteVitaliSumSpace → ℝ
  | .inl _ => 1
  | .inr _ => 0

/-- Evaluation of `locallyFiniteVitaliFn` on `inl t`. -/
@[simp, grind =]
theorem locallyFiniteVitaliFn_inl (t : vitaliSpace) : locallyFiniteVitaliFn (.inl t) = 1 := rfl

/-- Evaluation of `locallyFiniteVitaliFn` on `inr v`. -/
@[simp, grind =]
theorem locallyFiniteVitaliFn_inr (v : ↥vitaliTransversal) : locallyFiniteVitaliFn (.inr v) = 0 :=
  rfl

private lemma locallyFiniteVitaliFn_eq_indicator :
    locallyFiniteVitaliFn =
      (Set.range LocallyFiniteVitaliSumSpace.inl).indicator
        (fun _ : LocallyFiniteVitaliSumSpace ↦ (1 : ℝ)) := by
  ext x; cases x <;> simp [locallyFiniteVitaliFn]

/-- For every $1 \le p \le \infty$, `locallyFiniteVitaliFn` has $L^p$ norm $1$ with respect to
`locallyFiniteVitaliMeasure`. -/
theorem eLpNorm_locallyFiniteVitaliFn {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm locallyFiniteVitaliFn p locallyFiniteVitaliMeasure = 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hnull := isOpen_range_lfVitali_inl.measurableSet.nullMeasurableSet
    (μ := locallyFiniteVitaliMeasure)
  rw [locallyFiniteVitaliFn_eq_indicator]
  rcases eq_or_ne p ∞ with rfl | hptop
  · have hne0 : locallyFiniteVitaliMeasure (Set.range LocallyFiniteVitaliSumSpace.inl) ≠ 0 := by
      rw [locallyFiniteVitaliMeasure_range_inl]; exact one_ne_zero
    rw [eLpNorm_indicator_const' hnull hne0 ENNReal.top_ne_zero]; simp
  · rw [eLpNorm_indicator_const hnull hp0 hptop, locallyFiniteVitaliMeasure_range_inl]; simp

/-- For every $p \in [0, \infty]$, `locallyFiniteVitaliFn` belongs to
$L^p(\mathrm{locallyFiniteVitaliMeasure})$. -/
theorem memLp_locallyFiniteVitaliFn (p : ℝ≥0∞) :
    MemLp locallyFiniteVitaliFn p locallyFiniteVitaliMeasure := by
  rw [locallyFiniteVitaliFn_eq_indicator]
  refine memLp_indicator_const p isOpen_range_lfVitali_inl.measurableSet.nullMeasurableSet 1
    (Or.inr ?_)
  rw [locallyFiniteVitaliMeasure_range_inl]; exact ENNReal.one_ne_top

private lemma closedBall_inl_one_eq (t : vitaliSpace) :
    Metric.closedBall (LocallyFiniteVitaliSumSpace.inl t) 1 =
      (let _ := Classical.propDecidable (t.1 ∈ vitaliTransversal)
       if ht : t.1 ∈ vitaliTransversal then
         Set.range LocallyFiniteVitaliSumSpace.inl ∪ {LocallyFiniteVitaliSumSpace.inr ⟨t.1, ht⟩}
       else Set.range LocallyFiniteVitaliSumSpace.inl) := by
  classical
  ext x; split_ifs with ht
  · simp only [Metric.mem_closedBall, mem_union, mem_range, mem_singleton_iff]
    cases x with
    | inl s =>
      simp only [LocallyFiniteVitaliSumSpace.dist_inl_inl, exists_apply_eq_apply, reduceCtorEq,
        or_false, iff_true]
      simpa [lfVitaliCoord] using abs_lfVitaliCoord_sub_le_one (.inl s) (.inl t)
    | inr v =>
      simp only [LocallyFiniteVitaliSumSpace.dist_inr_inl, reduceCtorEq, exists_false,
        LocallyFiniteVitaliSumSpace.inr.injEq, false_or]
      exact ⟨fun hle ↦ Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))),
        fun hv ↦ by rw [hv]; simp⟩
  · simp only [Metric.mem_closedBall, mem_range]
    cases x with
    | inl s =>
      simp only [LocallyFiniteVitaliSumSpace.dist_inl_inl, exists_apply_eq_apply, iff_true]
      simpa [lfVitaliCoord] using abs_lfVitaliCoord_sub_le_one (.inl s) (.inl t)
    | inr v =>
      simp only [LocallyFiniteVitaliSumSpace.dist_inr_inl, reduceCtorEq, exists_false, iff_false]
      exact fun hle ↦ ht ((sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith)) : v.1 = t.1) ▸ v.2)

private lemma locallyFiniteVitaliMeasure_closedBall_inl_one (t : vitaliSpace) :
    locallyFiniteVitaliMeasure (Metric.closedBall (LocallyFiniteVitaliSumSpace.inl t) 1) =
      (let _ := Classical.propDecidable (t.1 ∈ vitaliTransversal)
       if t.1 ∈ vitaliTransversal then 2 else 1) := by
  classical
  rw [closedBall_inl_one_eq t]
  by_cases ht : t.1 ∈ vitaliTransversal
  · rw [dite_eq_left ht, ite_eq_left ht]
    have hdisj : Disjoint (Set.range LocallyFiniteVitaliSumSpace.inl)
        {LocallyFiniteVitaliSumSpace.inr ⟨t.1, ht⟩} := by
      rw [Set.disjoint_singleton_right]; rintro ⟨s, hs⟩; cases hs
    rw [measure_union hdisj (isOpen_singleton_lfVitali_inr _).measurableSet,
      locallyFiniteVitaliMeasure_range_inl, locallyFiniteVitaliMeasure_singleton_inr]
    norm_num
  · rw [dite_eq_right ht, ite_eq_right ht, locallyFiniteVitaliMeasure_range_inl]

private lemma closedMetricConv_locallyFiniteVitali_inl (t : vitaliSpace) :
    closedMetricConv locallyFiniteVitaliMeasure locallyFiniteVitaliFn 1 (.inl t) = 1 := by
  have hsub : Set.range LocallyFiniteVitaliSumSpace.inl ⊆
      Metric.closedBall (LocallyFiniteVitaliSumSpace.inl t) 1 := by
    rintro _ ⟨s, rfl⟩; rw [Metric.mem_closedBall, LocallyFiniteVitaliSumSpace.dist_inl_inl]
    simpa [lfVitaliCoord] using abs_lfVitaliCoord_sub_le_one (.inl s) (.inl t)
  rw [closedMetricConv_apply, locallyFiniteVitaliFn_eq_indicator,
    setIntegral_indicator isOpen_range_lfVitali_inl.measurableSet,
    inter_eq_self_of_subset_right hsub, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, locallyFiniteVitaliMeasure_range_inl, ENNReal.toReal_one]

/-- On the left component $[0, 1]$, the unit closed-ball average of `locallyFiniteVitaliFn` equals
$1/2$ at points of the Vitali transversal $V$ and $1$ outside $V$. -/
theorem closedAveragingOp_locallyFiniteVitali_inl (t : vitaliSpace) :
    closedAveragingOp locallyFiniteVitaliMeasure locallyFiniteVitaliFn 1 (.inl t) =
      (let _ := Classical.propDecidable (t.1 ∈ vitaliTransversal)
       if t.1 ∈ vitaliTransversal then 1 / 2 else 1) := by
  classical
  rw [closedAveragingOp_eq_div, closedMetricConv_locallyFiniteVitali_inl, mul_one, Measure.real,
    locallyFiniteVitaliMeasure_closedBall_inl_one]
  by_cases ht : t.1 ∈ vitaliTransversal
  · rw [ite_eq_left ht, ite_eq_left ht]; norm_num
  · rw [ite_eq_right ht, ite_eq_right ht]; norm_num

/-- The unit closed-ball average of `locallyFiniteVitaliFn` is not a.e. strongly measurable with
respect to `locallyFiniteVitaliMeasure`. -/
theorem not_aestronglyMeasurable_closedAveragingOp_locallyFiniteVitali :
    ¬ AEStronglyMeasurable
      (closedAveragingOp locallyFiniteVitaliMeasure locallyFiniteVitaliFn 1)
      locallyFiniteVitaliMeasure := by
  classical
  intro hm
  let g := closedAveragingOp locallyFiniteVitaliMeasure locallyFiniteVitaliFn 1
  have hle : vitaliMeasure.map LocallyFiniteVitaliSumSpace.inl ≤ locallyFiniteVitaliMeasure := by
    rw [locallyFiniteVitaliMeasure_def]; exact Measure.le_add_right le_rfl
  have hm_comp : AEStronglyMeasurable (g ∘ LocallyFiniteVitaliSumSpace.inl) vitaliMeasure :=
    (measurableEmbedding_lfVitali_inl.aestronglyMeasurable_map_iff).mp (hm.mono_measure hle)
  have hpre : (g ∘ LocallyFiniteVitaliSumSpace.inl) ⁻¹' Set.Iio (3 / 4 : ℝ) =
      (Subtype.val : vitaliSpace → ℝ) ⁻¹' vitaliTransversal := by
    ext t
    simp only [mem_preimage, Function.comp_apply, Set.mem_Iio, g,
      closedAveragingOp_locallyFiniteVitali_inl]
    by_cases ht : t.1 ∈ vitaliTransversal
    · rw [ite_eq_left ht]; simp only [ht, iff_true]; norm_num
    · rw [ite_eq_right ht]; simp only [ht, iff_false]; norm_num
  have hnull : NullMeasurableSet ((Subtype.val : vitaliSpace → ℝ) ⁻¹' vitaliTransversal)
      vitaliMeasure := by rw [← hpre]; exact hm_comp.aemeasurable.nullMeasurable measurableSet_Iio
  exact not_nullMeasurableSet_preimage_vitaliTransversal hnull

/-- For every $p \in [0, \infty]$, the unit closed-ball average of `locallyFiniteVitaliFn` does not
belong to $L^p(\mathrm{locallyFiniteVitaliMeasure})$. -/
theorem not_memLp_closedAveragingOp_locallyFiniteVitali (p : ℝ≥0∞) :
    ¬ MemLp (closedAveragingOp locallyFiniteVitaliMeasure locallyFiniteVitaliFn 1) p
      locallyFiniteVitaliMeasure :=
  fun hm ↦ not_aestronglyMeasurable_closedAveragingOp_locallyFiniteVitali hm.aestronglyMeasurable

/-- For every $p \in [0, \infty]$, `eLpNorm` of the unit closed-ball average of
`locallyFiniteVitaliFn` equals $\infty$. -/
@[simp, grind =]
theorem eLpNorm_closedAveragingOp_locallyFiniteVitali (p : ℝ≥0∞) :
    eLpNorm (closedAveragingOp locallyFiniteVitaliMeasure locallyFiniteVitaliFn 1) p
      locallyFiniteVitaliMeasure = ∞ :=
  eLpNorm_of_not_aestronglyMeasurable
    not_aestronglyMeasurable_closedAveragingOp_locallyFiniteVitali

/-- Combined closed-ball local-finiteness counterexample: `LocallyFiniteVitaliSumSpace` has
equal-radius Besicovitch constant at most $3$, `locallyFiniteVitaliMeasure` is a $\tau$-additive
locally finite Borel measure, and `locallyFiniteVitaliFn` belongs to $L^p$ with norm $1$ for every
$1 \le p \le \infty$, yet the closed-ball average at radius $1$ fails to be a.e. strongly
measurable and violates the closed-ball $L^p$ and $L^\infty$ norm bounds. -/
theorem locallyFiniteVitali_closedAveragingOp_counterexample :
    BorelSpace LocallyFiniteVitaliSumSpace ∧
      HasEqualRadiusBesicovitch LocallyFiniteVitaliSumSpace 3 ∧
      IsTauAdditive locallyFiniteVitaliMeasure ∧
      IsLocallyFiniteMeasure locallyFiniteVitaliMeasure ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → MemLp locallyFiniteVitaliFn p locallyFiniteVitaliMeasure ∧
        eLpNorm locallyFiniteVitaliFn p locallyFiniteVitaliMeasure = 1) ∧
      ¬ AEStronglyMeasurable
          (closedAveragingOp locallyFiniteVitaliMeasure locallyFiniteVitaliFn 1)
          locallyFiniteVitaliMeasure ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ →
        ¬ (eLpNorm (closedAveragingOp locallyFiniteVitaliMeasure locallyFiniteVitaliFn 1) p
            locallyFiniteVitaliMeasure ≤
          (ENNReal.ofReal 3) ^ (1 / p.toReal) *
            eLpNorm locallyFiniteVitaliFn p locallyFiniteVitaliMeasure)) ∧
      ¬ (eLpNorm (closedAveragingOp locallyFiniteVitaliMeasure locallyFiniteVitaliFn 1) ∞
          locallyFiniteVitaliMeasure ≤
        eLpNorm locallyFiniteVitaliFn ∞ locallyFiniteVitaliMeasure) := by
  refine ⟨inferInstance, hasEqualRadiusBesicovitch_locallyFiniteVitaliSumSpace,
    isTauAdditive_locallyFiniteVitaliMeasure, isLocallyFiniteMeasure_locallyFiniteVitaliMeasure,
    fun p hp ↦ ⟨memLp_locallyFiniteVitaliFn p, eLpNorm_locallyFiniteVitaliFn hp⟩,
    not_aestronglyMeasurable_closedAveragingOp_locallyFiniteVitali,
    fun p hp1 _ hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [eLpNorm_closedAveragingOp_locallyFiniteVitali, eLpNorm_locallyFiniteVitaliFn hp1, mul_one,
      top_le_iff] at hle
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne hle
  · rw [eLpNorm_closedAveragingOp_locallyFiniteVitali, eLpNorm_locallyFiniteVitaliFn le_top,
      top_le_iff] at hle
    exact ENNReal.one_ne_top hle

end Papers.arxiv_2403_10437

