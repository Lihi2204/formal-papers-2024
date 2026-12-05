module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Abernethy, Robert E. Schapire, Umar
   Syed, "Lexicographic Optimization: Algorithms and Stability", arXiv:2405.01387,
   https://arxiv.org/abs/2405.01387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2405_01387.Basic
public import Papers.arxiv_2405_01387.RatesAndBounds

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Lexicographic Stability of Convex Polytopes

This module proves that every convex polytope (the convex hull of a finite subset of `ℝ^n`) is
lexicographically stable, deduces convergence of near exponential-loss minimizers on convex
polytopes (`paper.tex:455`), and constructs a compact convex subset of `ℝ^3` that fails to be
lexicographically stable, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_01387.fiberMaxValue_lowerSemicontinuousOn_convexHull`: lower
  semicontinuity of `fiberMaxValue (convexHull ℝ V) I` relative to `convexHull ℝ V`.
- `Papers.arxiv_2405_01387.isLexStable_convexHull_finset`: every convex polytope
  `convexHull ℝ (V : Set (Fin n → ℝ))` is lexicographically stable.
- `Papers.arxiv_2405_01387.lexDistort_tendsto_zero_of_convexHull_finset`: near exponential-loss
  minimizers on a convex polytope converge to its unique lexicographic maximum as `c → ∞`.
- `Papers.arxiv_2405_01387.compactNonStableSet`,
  `Papers.arxiv_2405_01387.isCompact_compactNonStableSet`,
  `Papers.arxiv_2405_01387.convex_compactNonStableSet`,
  `Papers.arxiv_2405_01387.lexmaxSet_compactNonStableSet`,
  `Papers.arxiv_2405_01387.mem_iterativeLexMaxSet_compactNonStableSet`,
  `Papers.arxiv_2405_01387.not_isLexStable_compactNonStableSet`: compact convex counterexample
  in `ℝ^3` failing lexicographic stability.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2405.01387`):
- `lem:gi-conc-lsc` (lsc half, L1035–1074):
  `fiberMaxValue_lowerSemicontinuousOn_convexHull`.
- `thm:convex` (L408) and Appendix B.1 (`cl:thm:convex:1`, `cl:thm:convex:2`, L804–1242):
  `isLexStable_convexHull_finset` and `lexDistort_tendsto_zero_of_convexHull_finset` (L455).
- `eqn:compact-X-not-lex-stab` (L471–489) and Appendix B.2 (L1246–1308):
  `compactNonStableSet`, `isCompact_compactNonStableSet`, `convex_compactNonStableSet`,
  `lexmaxSet_compactNonStableSet`, `mem_iterativeLexMaxSet_compactNonStableSet`, and
  `not_isLexStable_compactNonStableSet`.
-/

public section

namespace Papers.arxiv_2405_01387

open scoped Topology

section LowerSemicontinuousFiberMax

private lemma conic_caratheodory {n : ℕ} (xHat : Fin n → ℝ) (V : Finset (Fin n → ℝ))
    {y : Fin n → ℝ}
    (hy : ∃ c : (Fin n → ℝ) → ℝ, (∀ v ∈ V, 0 ≤ c v) ∧ y = ∑ v ∈ V, c v • (v - xHat)) :
    ∃ T ⊆ V, LinearIndependent ℝ (fun v : T ↦ (v : Fin n → ℝ) - xHat) ∧
      ∃ c : T → ℝ, (∀ v : T, 0 ≤ c v) ∧ y = ∑ v : T, c v • ((v : Fin n → ℝ) - xHat) := by
  classical
  have hstrong : ∀ T : Finset (Fin n → ℝ),
      (∃ c : (Fin n → ℝ) → ℝ, (∀ v ∈ T, 0 ≤ c v) ∧ y = ∑ v ∈ T, c v • (v - xHat)) →
      ∃ T' ⊆ T, LinearIndependent ℝ (fun v : T' ↦ (v : Fin n → ℝ) - xHat) ∧
        ∃ c' : (Fin n → ℝ) → ℝ, (∀ v ∈ T', 0 ≤ c' v) ∧
          y = ∑ v ∈ T', c' v • (v - xHat) := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      rintro ⟨c, hc_nonneg, hyT⟩
      by_cases hlin : LinearIndependent ℝ (fun v : T ↦ (v : Fin n → ℝ) - xHat)
      · exact ⟨T, Finset.Subset.rfl, hlin, c, hc_nonneg, hyT⟩
      · rw [Fintype.not_linearIndependent_iff] at hlin
        obtain ⟨g₀, hg₀_sum, ⟨v₁, hv₁_ne⟩⟩ := hlin
        let s : ℝ := if 0 < g₀ v₁ then 1 else -1
        let g : (Fin n → ℝ) → ℝ := fun v ↦ if hv : v ∈ T then s * g₀ ⟨v, hv⟩ else 0
        have hg_sum : ∑ v ∈ T, g v • (v - xHat) = 0 := by
          rw [← Finset.sum_coe_sort T]
          have h1 : ∑ v : T, g v.1 • (v.1 - xHat) = s • ∑ v : T, g₀ v • (v.1 - xHat) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp only [g, v.2, dite_true, mul_smul]
          rw [h1, hg₀_sum, smul_zero]
        have hv₁_pos : 0 < g v₁.1 := by
          rcases lt_or_gt_of_ne hv₁_ne with h | h <;> simp [g, v₁.2, s, h, h.not_gt]
        let S : Finset (Fin n → ℝ) := T.filter fun v ↦ 0 < g v
        obtain ⟨v₀, hv₀S, hv₀_min⟩ :=
          S.exists_min_image (fun v ↦ c v / g v) ⟨v₁.1, Finset.mem_filter.mpr ⟨v₁.2, hv₁_pos⟩⟩
        have hv₀T : v₀ ∈ T := (Finset.mem_filter.mp hv₀S).1
        have hg₀_pos : 0 < g v₀ := (Finset.mem_filter.mp hv₀S).2
        let α : ℝ := c v₀ / g v₀
        have hα_nonneg : 0 ≤ α := div_nonneg (hc_nonneg v₀ hv₀T) hg₀_pos.le
        let c' : (Fin n → ℝ) → ℝ := fun v ↦ c v - α * g v
        have hc'_v₀ : c' v₀ = 0 := by simp only [c', α, div_mul_cancel₀ _ hg₀_pos.ne', sub_self]
        have hc'_nonneg : ∀ v ∈ T.erase v₀, 0 ≤ c' v := fun v hv ↦ by
          have hvT : v ∈ T := Finset.erase_subset v₀ T hv
          by_cases hgv : 0 < g v
          · have hmul : α * g v ≤ c v :=
              (le_div_iff₀ hgv).mp (hv₀_min v (Finset.mem_filter.mpr ⟨hvT, hgv⟩))
            linarith [show c' v = c v - α * g v from rfl]
          · have hmul : α * g v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_nonneg (not_lt.mp hgv)
            linarith [hc_nonneg v hvT, show c' v = c v - α * g v from rfl]
        have hy' : y = ∑ v ∈ T.erase v₀, c' v • (v - xHat) := by
          have h1 := Finset.add_sum_erase T (fun v ↦ c' v • (v - xHat)) hv₀T
          rw [hc'_v₀, zero_smul, zero_add] at h1
          rw [h1, hyT]
          have h2 : ∑ v ∈ T, c v • (v - xHat) - α • ∑ v ∈ T, g v • (v - xHat) =
              ∑ v ∈ T, c' v • (v - xHat) := by
            simp only [c', sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
          rw [← h2, hg_sum, smul_zero, sub_zero]
        obtain ⟨T', hT'sub, hT'lin, c'', hc''_nonneg, hy''⟩ :=
          ih (T.erase v₀) (Finset.erase_ssubset hv₀T) ⟨c', hc'_nonneg, hy'⟩
        exact ⟨T', Finset.Subset.trans hT'sub (Finset.erase_subset v₀ T),
          hT'lin, c'', hc''_nonneg, hy''⟩
  obtain ⟨T, hTV, hlin, c, hc_nonneg, hyT⟩ := hstrong V hy
  refine ⟨T, hTV, hlin, fun v ↦ c v.1, fun v ↦ hc_nonneg v.1 v.2, ?_⟩
  rw [hyT, ← Finset.sum_coe_sort T]

private lemma exists_cone_norm_bound {n : ℕ} (xHat : Fin n → ℝ) (T : Finset (Fin n → ℝ))
    (hlin : LinearIndependent ℝ (fun v : T ↦ (v : Fin n → ℝ) - xHat)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ c : T → ℝ, ∑ v : T, |c v| ≤ C * ‖∑ v : T, c v • ((v : Fin n → ℝ) - xHat)‖ := by
  classical
  by_cases hT : T.Nonempty
  · let S : Set (T → ℝ) := Metric.sphere 0 1
    obtain ⟨v₀, hv₀⟩ := hT
    let u₀ : T → ℝ := fun v ↦ if v.1 = v₀ then 1 else 0
    have hu₀_norm : ‖u₀‖ = 1 := le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun v ↦ by
        by_cases h : v.1 = v₀ <;> simp [u₀, h])
      (by simpa [u₀] using norm_le_pi_norm u₀ ⟨v₀, hv₀⟩)
    have hS_ne : S.Nonempty := ⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀_norm⟩
    have hS_comp : IsCompact S := isCompact_sphere (0 : T → ℝ) 1
    let F : (T → ℝ) → ℝ := fun u ↦ ‖∑ v : T, u v • ((v : Fin n → ℝ) - xHat)‖
    have hF_sum_cont : ∀ s : Finset T,
        Continuous (fun u : T → ℝ ↦ ∑ v ∈ s, u v • ((v : Fin n → ℝ) - xHat)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((continuous_apply a).smul continuous_const).add ih
    obtain ⟨uMin, huMin_mem, huMin_min⟩ :=
      hS_comp.exists_isMinOn hS_ne (hF_sum_cont Finset.univ).norm.continuousOn
    have huMin_pos : 0 < F uMin := by
      refine lt_of_le_of_ne (norm_nonneg _) (fun hzero ↦ ?_)
      have hsum : ∑ v : T, uMin v • ((v : Fin n → ℝ) - xHat) = 0 := norm_eq_zero.mp hzero.symm
      have huMin_zero : uMin = 0 := funext (Fintype.linearIndependent_iff.mp hlin uMin hsum)
      have hnorm1 : ‖uMin‖ = 1 := mem_sphere_zero_iff_norm.mp huMin_mem
      simp [huMin_zero] at hnorm1
    refine ⟨(T.card : ℝ) / F uMin, div_nonneg (Nat.cast_nonneg _) huMin_pos.le, fun c ↦ ?_⟩
    by_cases hc : c = 0
    · simp [hc]
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      let u : T → ℝ := (‖c‖⁻¹) • c
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
          inv_mul_cancel₀ hc_pos.ne']
      have hFu : F u = ‖c‖⁻¹ * F c := by
        simp only [F, u, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      have hnorm_le : ‖c‖ ≤ F c / F uMin := by
        have h1 := mul_le_mul_of_nonneg_left
          (huMin_min (mem_sphere_zero_iff_norm.mpr hu_norm)) hc_pos.le
        change ‖c‖ * F uMin ≤ ‖c‖ * F u at h1
        rw [hFu, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at h1
        exact (le_div_iff₀ huMin_pos).mpr h1
      have hsum_le : ∑ v : T, |c v| ≤ (T.card : ℝ) * ‖c‖ :=
        (Finset.sum_le_sum fun v _ ↦ by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm c v).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      calc
        ∑ v : T, |c v| ≤ (T.card : ℝ) * ‖c‖ := hsum_le
        _ ≤ (T.card : ℝ) * (F c / F uMin) :=
          mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg _)
        _ = (T.card : ℝ) / F uMin * F c := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    exact ⟨0, le_rfl, fun c ↦ by simp⟩

private lemma ereal_coe_mul_le_of_nonneg {a : ℝ} (ha : 0 ≤ a) {u v : EReal} (huv : u ≤ v) :
    (a : EReal) * u ≤ (a : EReal) * v := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · cases u <;> cases v <;> simp_all [EReal.coe_mul_bot_of_pos, EReal.coe_mul_top_of_pos,
      ← EReal.coe_mul]

/-- Lower semicontinuity half of `lem:gi-conc-lsc`: for any finite vertex set `V` and any
proper index subset `I` (`I.card < n`), `fiberMaxValue (convexHull ℝ V) I` is lower
semicontinuous on `convexHull ℝ V`. -/
theorem fiberMaxValue_lowerSemicontinuousOn_convexHull {n : ℕ}
    (V : Finset (Fin n → ℝ)) {I : Finset (Fin n)} (hI : I.card < n) :
    LowerSemicontinuousOn (fiberMaxValue (convexHull ℝ (V : Set (Fin n → ℝ))) I)
      (convexHull ℝ (V : Set (Fin n → ℝ))) := by
  classical
  set X : Set (Fin n → ℝ) := convexHull ℝ (V : Set (Fin n → ℝ))
  by_cases hV : V.Nonempty
  · have hne : X.Nonempty := ⟨hV.choose, subset_convexHull (𝕜 := ℝ) _ hV.choose_spec⟩
    have hcomp : IsCompact X := V.finite_toSet.isCompact_convexHull ℝ
    have hconv : Convex ℝ X := convex_convexHull ℝ (V : Set (Fin n → ℝ))
    obtain ⟨zMin, hzMin_mem, hzMin⟩ :=
      hcomp.exists_isMinOn hne (continuous_nonCoordMin I).continuousOn
    obtain ⟨zMax, _, hzMax⟩ :=
      hcomp.exists_isMaxOn hne (continuous_nonCoordMin I).continuousOn
    set M : ℝ := nonCoordMin I zMin
    set N : ℝ := nonCoordMin I zMax
    have hM_le : ∀ z ∈ X, (M : EReal) ≤ fiberMaxValue X I z := fun z hz ↦
      le_trans (EReal.coe_le_coe (hzMin hz)) (nonCoordMin_le_fiberMaxValue hz)
    have hle_N : ∀ z : Fin n → ℝ, fiberMaxValue X I z ≤ (N : EReal) := fun z ↦ by
      rw [fiberMaxValue_le_iff]
      exact fun w hw _ ↦ EReal.coe_le_coe (hzMax hw)
    intro xHat hxHat y hy
    lift fiberMaxValue X I xHat to ℝ using
      ⟨ne_of_lt (lt_of_le_of_lt (hle_N xHat) (EReal.coe_lt_top N)),
       ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe M) (hM_le xHat hxHat))⟩ with G₀ hG₀
    have hMG₀ : M ≤ G₀ := EReal.coe_le_coe_iff.mp (hG₀ ▸ hM_le xHat hxHat)
    cases y with
    | top => exact absurd hy not_top_lt
    | bot =>
      exact eventually_nhdsWithin_of_forall fun x hx ↦
        lt_of_lt_of_le (EReal.bot_lt_coe M) (hM_le x hx)
    | coe r =>
      have hrG₀ : r < G₀ := EReal.coe_lt_coe_iff.mp hy
      let C_fn : Finset (Fin n → ℝ) → ℝ := fun T ↦
        if h : LinearIndependent ℝ (fun v : T ↦ (v : Fin n → ℝ) - xHat) then
          (exists_cone_norm_bound xHat T h).choose
        else 0
      have hC_fn_nonneg : ∀ T, 0 ≤ C_fn T := fun T ↦ by
        by_cases h : LinearIndependent ℝ (fun v : T ↦ (v : Fin n → ℝ) - xHat)
        · simp only [C_fn, h, dite_true]; exact (exists_cone_norm_bound xHat T h).choose_spec.1
        · simp only [C_fn, h, dite_false, le_refl]
      let hpow_ne : V.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset V)⟩
      let C : ℝ := 1 + V.powerset.sup' hpow_ne C_fn
      have hC_pos : 0 < C := by
        have hle := Finset.le_sup' C_fn (Finset.mem_powerset.mpr (Finset.empty_subset V))
        linarith [hC_fn_nonneg ∅]
      let t₀ : ℝ := min (1 / 2) ((G₀ - r) / (G₀ - M + 1))
      have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
      let δ : ℝ := t₀ / C
      have hδ_pos : 0 < δ := div_pos ht₀_pos hC_pos
      refine Filter.eventually_iff.mpr (Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ_pos, ?_⟩)
      intro x ⟨hx_ball, hxX⟩
      have hx_hull : x ∈ convexHull ℝ (V : Set (Fin n → ℝ)) := hxX
      rw [Finset.convexHull_eq] at hx_hull
      obtain ⟨w₀, hw₀_nonneg, hw₀_sum, hw₀_cm⟩ := hx_hull
      have hx_sub : x - xHat = ∑ v ∈ V, w₀ v • (v - xHat) := by
        have hx_eq : x = ∑ v ∈ V, w₀ v • v := by
          simpa using hw₀_cm.symm.trans (Finset.centerMass_eq_of_sum_1 _ id hw₀_sum)
        calc
          x - xHat = ∑ v ∈ V, w₀ v • v - (∑ v ∈ V, w₀ v) • xHat := by
            rw [hx_eq, hw₀_sum, one_smul]
          _ = ∑ v ∈ V, w₀ v • (v - xHat) := by
            simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      obtain ⟨T, hTV, hTlin, c, hc_nonneg, hc_sum⟩ :=
        conic_caratheodory xHat V ⟨w₀, hw₀_nonneg, hx_sub⟩
      let t : ℝ := ∑ v : T, c v
      have ht_nonneg : 0 ≤ t := Finset.sum_nonneg fun v _ ↦ hc_nonneg v
      have ht_le_C : t ≤ C * ‖x - xHat‖ := by
        have h1 : t = ∑ v : T, |c v| :=
          Finset.sum_congr rfl fun v _ ↦ (abs_of_nonneg (hc_nonneg v)).symm
        have h2 : (exists_cone_norm_bound xHat T hTlin).choose ≤ C := by
          have h3 : (exists_cone_norm_bound xHat T hTlin).choose = C_fn T := by
            simp [C_fn, hTlin]
          have hsup := Finset.le_sup' C_fn (Finset.mem_powerset.mpr hTV)
          linarith
        calc
          t = ∑ v : T, |c v| := h1
          _ ≤ (exists_cone_norm_bound xHat T hTlin).choose *
              ‖∑ v : T, c v • ((v : Fin n → ℝ) - xHat)‖ :=
            (exists_cone_norm_bound xHat T hTlin).choose_spec.2 c
          _ = (exists_cone_norm_bound xHat T hTlin).choose * ‖x - xHat‖ := by rw [← hc_sum]
          _ ≤ C * ‖x - xHat‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      have hdist : ‖x - xHat‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx_ball
      have ht_lt_t₀ : t < t₀ := by
        calc t ≤ C * ‖x - xHat‖ := ht_le_C
          _ < C * δ := mul_lt_mul_of_pos_left hdist hC_pos
          _ = t₀ := mul_div_cancel₀ t₀ hC_pos.ne'
      have h1mt_nonneg : 0 ≤ 1 - t := by
        linarith [lt_of_lt_of_le ht_lt_t₀ (min_le_left _ _)]
      obtain ⟨w, hwX, hxw⟩ : ∃ w ∈ X, x = (1 - t) • xHat + t • w := by
        rcases ht_nonneg.eq_or_lt with ht0 | ht_pos
        · refine ⟨xHat, hxHat, ?_⟩
          have hc_zero : ∀ v : T, c v = 0 := fun v ↦ le_antisymm
            (by linarith [Finset.single_le_sum (fun u _ ↦ hc_nonneg u) (Finset.mem_univ v),
              show t = ∑ u : T, c u from rfl, ht0]) (hc_nonneg v)
          have hxx : x = xHat := sub_eq_zero.mp (by rw [hc_sum]; simp [hc_zero])
          simp [← ht0, hxx]
        · let w : Fin n → ℝ := ∑ v : T, (c v / t) • (v : Fin n → ℝ)
          have hsum_ct : ∑ v : T, c v / t = 1 := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
            exact mul_inv_cancel₀ ht_pos.ne'
          have hwX : w ∈ X := hconv.sum_mem (fun v _ ↦ div_nonneg (hc_nonneg v) ht_pos.le)
            hsum_ct fun v _ ↦ subset_convexHull (𝕜 := ℝ) (V : Set (Fin n → ℝ)) (hTV v.2)
          refine ⟨w, hwX, ?_⟩
          have htw : t • (w - xHat) = x - xHat := by
            rw [smul_sub, Finset.smul_sum, show t • xHat = (∑ v : T, c v) • xHat from rfl,
              Finset.sum_smul, ← Finset.sum_sub_distrib, hc_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [smul_smul, mul_div_cancel₀ _ ht_pos.ne', smul_sub]
          rw [← add_sub_cancel xHat x, ← htw, smul_sub, sub_smul, one_smul]
          abel
      have hconc := fiberMaxValue_concave hI hconv h1mt_nonneg ht_nonneg (by ring) xHat w
      rw [← hxw] at hconc
      have hterm1 : ((1 - t : ℝ) : EReal) * (G₀ : EReal) ≤
          ((1 - t : ℝ) : EReal) * fiberMaxValue X I xHat := by rw [← hG₀]
      have hterm2 : (t : EReal) * (M : EReal) ≤ (t : EReal) * fiberMaxValue X I w :=
        ereal_coe_mul_le_of_nonneg ht_nonneg (hM_le w hwX)
      have hr_lt : r < (1 - t) * G₀ + t * M := by
        have hGM_pos : 0 < G₀ - M + 1 := by linarith
        have h1 : t * (G₀ - M) ≤ t * (G₀ - M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) ht_nonneg
        have h2 : t * (G₀ - M + 1) < G₀ - r := (mul_lt_mul_of_pos_right ht_lt_t₀ hGM_pos).trans_le
          ((le_div_iff₀ hGM_pos).mp (min_le_right _ _))
        linarith
      calc (r : EReal) < (((1 - t) * G₀ + t * M : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hr_lt
        _ = ((1 - t : ℝ) : EReal) * (G₀ : EReal) + (t : EReal) * (M : EReal) := by
          simp only [EReal.coe_add, EReal.coe_mul]
        _ ≤ ((1 - t : ℝ) : EReal) * fiberMaxValue X I xHat +
            (t : EReal) * fiberMaxValue X I w := add_le_add hterm1 hterm2
        _ ≤ fiberMaxValue X I x := hconc
  · rw [Finset.not_nonempty_iff_eq_empty] at hV
    subst hV
    exact fun x hx ↦ absurd hx (by simp [X])

end LowerSemicontinuousFiberMax

section ConvexPolytopeStability

private lemma exists_tiebreak_perm {n : ℕ} (x y : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i j : Fin n, i ≤ j → x (σ i) ≤ x (σ j)) ∧
        (∀ i j : Fin n, i ≤ j → x (σ i) = x (σ j) → y (σ i) ≤ y (σ j)) := by
  let f : Fin n → ℝ ×ₗ ℝ := fun i ↦ toLex (x i, y i)
  refine ⟨Tuple.sort f, ?_, ?_⟩
  · intro i j hij
    have hmon : f (Tuple.sort f i) ≤ f (Tuple.sort f j) := Tuple.monotone_sort f hij
    rcases Prod.Lex.le_iff.mp hmon with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  · intro i j hij heqx
    have hmon : f (Tuple.sort f i) ≤ f (Tuple.sort f j) := Tuple.monotone_sort f hij
    rcases Prod.Lex.le_iff.mp hmon with hlt | ⟨_, hle⟩
    · exact absurd heqx (ne_of_lt hlt)
    · exact hle

private lemma sortedCoord_prefix_eq_of_tiebreak {n : ℕ} {X : Set (Fin n → ℝ)}
    {xHat xStar : Fin n → ℝ} (hxHat : xHat ∈ X) (hxStar : xStar ∈ Multiobjective.lexmaxSet X)
    {σ : Equiv.Perm (Fin n)} (hσ_hat : Monotone (xHat ∘ σ))
    {k : Fin n} (hprefix : ∀ i : Fin n, i < k → xHat (σ i) = xStar (σ i)) :
    ∀ i : Fin n, i < k →
      Multiobjective.sortedCoord xStar i = Multiobjective.sortedCoord xHat i := by
  have hsorted_hat : ∀ i : Fin n, Multiobjective.sortedCoord xHat i = xHat (σ i) :=
    Multiobjective.sortedCoord_eq_of_monotone hσ_hat
  have hstrong : ∀ m : ℕ, ∀ hm : m < n, m < k.val →
      Multiobjective.sortedCoord xStar ⟨m, hm⟩ = Multiobjective.sortedCoord xHat ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm hmk
      let i : Fin n := ⟨m, hm⟩
      have hik : i < k := Fin.lt_def.mpr hmk
      have hge : Multiobjective.sortedCoord xHat i ≤ Multiobjective.sortedCoord xStar i := by
        have hlex := (Multiobjective.mem_lexmaxSet_iff.mp hxStar).2 xHat hxHat
        rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt] at hlex
        rcases hlex with heq | ⟨j, hjpre, hjlt⟩
        · exact le_of_eq (heq i)
        · rcases lt_trichotomy j i with hji | rfl | hij
          · have heqj := ih j.val (Fin.lt_def.mp hji) j.isLt (Fin.lt_def.mp (lt_trans hji hik))
            exact absurd heqj.symm (ne_of_lt hjlt)
          · exact le_of_lt hjlt
          · exact le_of_eq (hjpre i hij)
      have hle : Multiobjective.sortedCoord xStar i ≤ Multiobjective.sortedCoord xHat i := by
        let J : Finset (Fin n) := (Finset.Iic i).image σ
        have hJcard : i.val < J.card := by
          rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic]
          omega
        refine Multiobjective.sortedCoord_le_of_card_gt hJcard fun u hu ↦ ?_
        rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
        have hji : j ≤ i := Finset.mem_Iic.mp hj
        rw [← hprefix j (lt_of_le_of_lt hji hik), hsorted_hat i]
        exact hσ_hat hji
      exact le_antisymm hle hge
  exact fun i hi ↦ hstrong i.val i.isLt (Fin.lt_def.mp hi)

private lemma nonCoordMin_xStar_eq_sortedCoord {n : ℕ} {X : Set (Fin n → ℝ)}
    {xHat xStar : Fin n → ℝ} (hxHat : xHat ∈ X) (hxStar : xStar ∈ Multiobjective.lexmaxSet X)
    {σ : Equiv.Perm (Fin n)} (hσ_hat : Monotone (xHat ∘ σ))
    {k : Fin n} (hprefix : ∀ i : Fin n, i < k → xHat (σ i) = xStar (σ i)) :
    nonCoordMin ((Finset.Iio k).image σ) xStar = Multiobjective.sortedCoord xStar k := by
  let I : Finset (Fin n) := (Finset.Iio k).image σ
  have hIcard : I.card = k.val := by
    rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iio]
  have hI_lt : I.card < n := hIcard ▸ k.isLt
  have hpre_eq := sortedCoord_prefix_eq_of_tiebreak hxHat hxStar hσ_hat hprefix
  have hsorted_hat := Multiobjective.sortedCoord_eq_of_monotone hσ_hat
  have hle : nonCoordMin I xStar ≤ Multiobjective.sortedCoord xStar k := by
    obtain ⟨j, hjI, hjle⟩ := Multiobjective.exists_notMem_le_sortedCoord (x := xStar) (I := I)
      (k := k) (le_of_eq hIcard)
    exact le_trans (nonCoordMin_le hjI) hjle
  have hge : Multiobjective.sortedCoord xStar k ≤ nonCoordMin I xStar := by
    rw [le_nonCoordMin_iff hI_lt]
    intro j hjI
    by_contra! hlt
    let a : ℝ := Multiobjective.sortedCoord xStar k
    let A : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ xStar u < a
    have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
    have hA_le : A.card ≤ k.val := by
      by_contra! hk_lt
      exact (lt_irrefl a) ((Multiobjective.lt_card_lt_iff_sortedCoord_lt xStar k a).mp hk_lt)
    let B : Finset (Fin n) := Finset.Iio ⟨A.card, lt_of_le_of_lt hA_le k.isLt⟩
    have hB_sub : B.image σ ⊆ A := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨m, hmB, rfl⟩
      have hm_lt : m.val < A.card := Fin.lt_def.mp (Finset.mem_Iio.mp hmB)
      have hmk : m < k := Fin.lt_def.mpr (lt_of_lt_of_le hm_lt hA_le)
      have hsm_lt := (Multiobjective.lt_card_lt_iff_sortedCoord_lt xStar m a).mp hm_lt
      have hm_eq : xStar (σ m) = Multiobjective.sortedCoord xStar m := by
        rw [hpre_eq m hmk, hsorted_hat m, hprefix m hmk]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_eq ▸ hsm_lt⟩
    have hcard_eq : (B.image σ).card = A.card := by
      rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iio]
    have hBeq : B.image σ = A := Finset.eq_of_subset_of_card_le hB_sub (le_of_eq hcard_eq.symm)
    rw [← hBeq] at hjA
    rcases Finset.mem_image.mp hjA with ⟨m, hmB, rfl⟩
    have hm_lt : m.val < A.card := Fin.lt_def.mp (Finset.mem_Iio.mp hmB)
    exact hjI (Finset.mem_image_of_mem σ (Finset.mem_Iio.mpr (Fin.lt_def.mpr
      (lt_of_lt_of_le hm_lt hA_le))))
  exact le_antisymm hle hge

private lemma apply_sigma_k_lt_nonCoordMin_xStar {n : ℕ} {X : Set (Fin n → ℝ)}
    (hconv : Convex ℝ X) {xHat xStar : Fin n → ℝ}
    (hxHat : xHat ∈ X) (hxStar : xStar ∈ Multiobjective.lexmaxSet X)
    {σ : Equiv.Perm (Fin n)} (hσ_hat : ∀ i j : Fin n, i ≤ j → xHat (σ i) ≤ xHat (σ j))
    (hσ_star : ∀ i j : Fin n, i ≤ j → xHat (σ i) = xHat (σ j) → xStar (σ i) ≤ xStar (σ j))
    {k : Fin n} (hprefix : ∀ i : Fin n, i < k → xHat (σ i) = xStar (σ i))
    (hk_ne : xHat (σ k) ≠ xStar (σ k)) :
    xHat (σ k) < nonCoordMin ((Finset.Iio k).image σ) xStar := by
  let I : Finset (Fin n) := (Finset.Iio k).image σ
  have hf_eq : nonCoordMin I xStar = Multiobjective.sortedCoord xStar k :=
    nonCoordMin_xStar_eq_sortedCoord hxHat hxStar hσ_hat hprefix
  have hsorted_hat := Multiobjective.sortedCoord_eq_of_monotone hσ_hat
  have hpre_eq := sortedCoord_prefix_eq_of_tiebreak hxHat hxStar hσ_hat hprefix
  have hsorted_k_le : Multiobjective.sortedCoord xHat k ≤ Multiobjective.sortedCoord xStar k := by
    have hlex := (Multiobjective.mem_lexmaxSet_iff.mp hxStar).2 xHat hxHat
    rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt] at hlex
    rcases hlex with heq | ⟨j, hjpre, hjlt⟩
    · exact le_of_eq (heq k)
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · exact absurd (hpre_eq j hjk) (ne_of_lt hjlt).symm
      · exact le_of_lt hjlt
      · exact le_of_eq (hjpre k hkj)
  have hxk_le_fI : xHat (σ k) ≤ nonCoordMin I xStar := by
    rw [hf_eq, ← hsorted_hat k]; exact hsorted_k_le
  have hxStar_ge : ∀ j : Fin n, k ≤ j → nonCoordMin I xStar ≤ xStar (σ j) := fun j hkj ↦
    nonCoordMin_le <| by
      simp only [I, Finset.mem_image, Finset.mem_Iio]
      rintro ⟨m, hmk, hm_eq⟩
      exact absurd (σ.injective hm_eq ▸ hmk) (not_lt.mpr hkj)
  have hxk_lt_xStar : xHat (σ k) < xStar (σ k) :=
    lt_of_le_of_ne (le_trans hxk_le_fI (hxStar_ge k le_rfl)) hk_ne
  by_contra! hle_fI
  have hsk_eq_xk : Multiobjective.sortedCoord xStar k = xHat (σ k) :=
    hf_eq.symm.trans (le_antisymm hle_fI hxk_le_fI)
  let y : Fin n → ℝ := (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • xHat
  have hyX : y ∈ X := hconv hxStar.1 hxHat (by norm_num) (by norm_num) (by norm_num)
  have hy_lt : ∀ i : Fin n, i < k → y (σ i) = xStar (σ i) ∧ y (σ i) ≤ xHat (σ k) := fun i hik ↦
    have h1 : y (σ i) = xStar (σ i) := by
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hprefix i hik]; ring
    ⟨h1, h1 ▸ hprefix i hik ▸ hσ_hat i k (le_of_lt hik)⟩
  have hy_ge : ∀ i : Fin n, k ≤ i → xHat (σ k) < y (σ i) := fun i hki ↦ by
    have hsum : 2 * xHat (σ k) < xStar (σ i) + xHat (σ i) := by
      rcases eq_or_lt_of_le hki with rfl | hki_lt
      · linarith
      · have hxk_le_si := le_trans hxk_le_fI (hxStar_ge i hki)
        rcases eq_or_lt_of_le (hσ_hat k i (le_of_lt hki_lt)) with heq | hlt_hat
        · linarith [hσ_star k i (le_of_lt hki_lt) heq]
        · linarith
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hyk_gt : xHat (σ k) < Multiobjective.sortedCoord y k := by
    by_contra! hle_yk
    rw [← Multiobjective.lt_card_le_iff_sortedCoord_le] at hle_yk
    have hsub : (Finset.univ.filter fun u : Fin n ↦ y u ≤ xHat (σ k)) ⊆ I := fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine Finset.mem_image.mpr ⟨σ.symm u, Finset.mem_Iio.mpr ?_, σ.apply_symm_apply u⟩
      by_contra! hge
      have := hy_ge (σ.symm u) hge
      rw [σ.apply_symm_apply] at this; linarith
    have hcard := Finset.card_le_card hsub
    have hIcard : I.card = k.val := by
      rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iio]
    omega
  have hy_pre : ∀ i : Fin n, i < k →
      Multiobjective.sortedCoord y i = Multiobjective.sortedCoord xStar i := fun i hik ↦ by
    have hle_i : Multiobjective.sortedCoord y i ≤ xStar (σ i) := by
      refine Multiobjective.sortedCoord_le_of_card_gt
        (J := (Finset.Iic i).image σ) ?_ fun u hu ↦ ?_
      · rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic]; omega
      · rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
        have hmi : m ≤ i := Finset.mem_Iic.mp hm
        rw [(hy_lt m (lt_of_le_of_lt hmi hik)).1, ← hprefix m (lt_of_le_of_lt hmi hik),
          ← hprefix i hik]
        exact hσ_hat m i hmi
    have hge_i : xStar (σ i) ≤ Multiobjective.sortedCoord y i := by
      by_contra! hlt_i
      rw [← Multiobjective.lt_card_lt_iff_sortedCoord_lt] at hlt_i
      have hsub : (Finset.univ.filter fun u : Fin n ↦ y u < xStar (σ i)) ⊆
          (Finset.Iio i).image σ := fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine Finset.mem_image.mpr ⟨σ.symm u, Finset.mem_Iio.mpr ?_, σ.apply_symm_apply u⟩
        by_contra! hge
        rcases lt_or_ge (σ.symm u) k with hmk | hge_k
        · have hym := (hy_lt (σ.symm u) hmk).1
          rw [σ.apply_symm_apply] at hym
          have hle_m := hσ_hat i (σ.symm u) hge
          rw [hprefix i hik, hprefix (σ.symm u) hmk, σ.apply_symm_apply] at hle_m; linarith
        · have hyk := hy_ge (σ.symm u) hge_k
          rw [σ.apply_symm_apply] at hyk
          have hle_k := hσ_hat i k (le_of_lt hik)
          rw [hprefix i hik] at hle_k; linarith
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iio] at hcard; omega
    have hxStar_i : Multiobjective.sortedCoord xStar i = xStar (σ i) := by
      rw [hpre_eq i hik, hsorted_hat i, hprefix i hik]
    exact hxStar_i ▸ le_antisymm hle_i hge_i
  have hy_le_xStar := (Multiobjective.mem_lexmaxSet_iff.mp hxStar).2 y hyX
  rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt] at hy_le_xStar
  rcases hy_le_xStar with heq | ⟨j, hjpre, hjlt⟩
  · linarith [heq k]
  · rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact absurd (hy_pre j hjk) (ne_of_lt hjlt)
    · linarith
    · exact absurd (hjpre k hkj) (ne_of_gt (hsk_eq_xk ▸ hyk_gt))

/-- Theorem `thm:convex`: Every convex polytope `convexHull ℝ (V : Set (Fin n → ℝ))` is
lexicographically stable. -/
theorem isLexStable_convexHull_finset {n : ℕ} (V : Finset (Fin n → ℝ)) :
    Multiobjective.IsLexStable (convexHull ℝ (V : Set (Fin n → ℝ))) := by
  classical
  set X : Set (Fin n → ℝ) := convexHull ℝ (V : Set (Fin n → ℝ))
  rw [Multiobjective.isLexStable_iff]
  by_cases hV : V.Nonempty
  · have hne : X.Nonempty := ⟨hV.choose, subset_convexHull (𝕜 := ℝ) _ hV.choose_spec⟩
    have hcomp : IsCompact X := V.finite_toSet.isCompact_convexHull ℝ
    have hconv : Convex ℝ X := convex_convexHull ℝ (V : Set (Fin n → ℝ))
    obtain ⟨xStar, hxStar, hxStar_uniq⟩ := lexmaxSet_unique hne hcomp hconv
    by_contra hnot
    push Not at hnot
    obtain ⟨δ, hδ_pos, hbad⟩ := hnot
    have hex_seq : ∀ t : ℕ, ∃ x ∈ Multiobjective.iterativeLexMaxSet X (1 / ((t : ℝ) + 1)),
        δ ≤ Multiobjective.lexDistort Set.univ xStar x := fun t ↦ by
      obtain ⟨x, hx, yStar, hyStar, hdist⟩ := hbad (1 / ((t : ℝ) + 1)) (by positivity)
      exact ⟨x, hx, hxStar_uniq yStar hyStar ▸ hdist⟩
    choose seq hseq_iter hseq_dist using hex_seq
    have hseq_mem : ∀ t : ℕ, seq t ∈ X := fun t ↦
      Multiobjective.iterativeLexMaxSet_subset (hseq_iter t)
    obtain ⟨xHat, hxHat, φ, hφ_mono, htend⟩ := hcomp.tendsto_subseq hseq_mem
    have hne_sorted : Multiobjective.sortedCoord xHat ≠ Multiobjective.sortedCoord xStar := by
      intro heq
      have h_all : ∀ᶠ t in Filter.atTop, ∀ k ∈ (Finset.univ : Finset (Fin n)),
          Multiobjective.sortedCoord xStar k - Multiobjective.sortedCoord (seq (φ t)) k ≤
            δ / 2 := (Finset.univ : Finset (Fin n)).eventually_all.mpr fun k _ ↦ by
        have htend_k : Filter.Tendsto (fun t ↦ Multiobjective.sortedCoord (seq (φ t)) k)
            Filter.atTop (𝓝 (Multiobjective.sortedCoord xStar k)) := by
          rw [← heq]; exact ((sortedCoord_continuous k).tendsto xHat).comp htend
        have hlt_nhds : Multiobjective.sortedCoord xStar k - δ / 2 <
            Multiobjective.sortedCoord xStar k := by linarith
        exact (htend_k.eventually (lt_mem_nhds hlt_nhds)).mono fun t ht ↦ by linarith
      obtain ⟨t, ht⟩ := h_all.exists
      have hle_dist : Multiobjective.lexDistort Set.univ xStar (seq (φ t)) ≤ δ / 2 :=
        (Multiobjective.lexDistort_le_iff (by linarith)).mpr fun k _ ↦ ht k (Finset.mem_univ k)
      linarith [hseq_dist (φ t)]
    have hxHat_ne : xHat ≠ xStar := fun h ↦ hne_sorted (congrArg Multiobjective.sortedCoord h)
    obtain ⟨σ, hσ_hat, hσ_star⟩ := exists_tiebreak_perm xHat xStar
    have hsorted_hat := Multiobjective.sortedCoord_eq_of_monotone hσ_hat
    have hex_diff : ∃ m : ℕ, ∃ hm : m < n, xHat (σ ⟨m, hm⟩) ≠ xStar (σ ⟨m, hm⟩) := by
      by_contra hall
      push Not at hall
      apply hxHat_ne; ext i
      simpa using hall (σ.symm i).val (σ.symm i).isLt
    let k₀ := Nat.find hex_diff
    obtain ⟨hk₀_lt, hk₀_ne⟩ := Nat.find_spec hex_diff
    let k : Fin n := ⟨k₀, hk₀_lt⟩
    have hprefix : ∀ i : Fin n, i < k → xHat (σ i) = xStar (σ i) := fun i hik ↦ by
      by_contra hdiff; exact Nat.find_min hex_diff hik ⟨i.isLt, hdiff⟩
    let I : Finset (Fin n) := (Finset.Iio k).image σ
    have hIcard : I.card = k.val := by
      rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iio]
    have hI_lt : I.card < n := hIcard ▸ k.isLt
    have hcl2 : xHat (σ k) < nonCoordMin I xStar :=
      apply_sigma_k_lt_nonCoordMin_xStar hconv hxHat hxStar hσ_hat hσ_star hprefix hk₀_ne
    let c₀ : ℝ := (xHat (σ k) + nonCoordMin I xStar) / 2
    have hxHat_lt_c₀ : xHat (σ k) < c₀ := by dsimp [c₀]; linarith
    have hc₀_lt_fI : c₀ < nonCoordMin I xStar := by dsimp [c₀]; linarith
    have hfI_le_G : (nonCoordMin I xStar : EReal) ≤ fiberMaxValue X I xHat := by
      refine le_fiberMaxValue hxStar.1 fun i hi ↦ ?_
      rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
      exact (hprefix m (Finset.mem_Iio.mp hm)).symm
    have hlsc := fiberMaxValue_lowerSemicontinuousOn_convexHull V hI_lt
    have hc₀_lt_liminf : (c₀ : EReal) < Filter.liminf (fiberMaxValue X I) (𝓝[X] xHat) :=
      lt_of_lt_of_le (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hc₀_lt_fI) hfI_le_G)
        (hlsc.le_liminf xHat hxHat)
    have htend_within : Filter.Tendsto (seq ∘ φ) Filter.atTop (𝓝[X] xHat) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend, Filter.Eventually.of_forall fun t ↦ hseq_mem (φ t)⟩
    have h_ev_gt := htend_within.eventually (Filter.eventually_lt_of_lt_liminf hc₀_lt_liminf)
    have h_ev_upper : ∀ᶠ t in Filter.atTop,
        Multiobjective.sortedCoord (seq (φ t)) k + 1 / ((φ t : ℝ) + 1) < c₀ := by
      have htend_k : Filter.Tendsto (fun t ↦ Multiobjective.sortedCoord (seq (φ t)) k)
          Filter.atTop (𝓝 (xHat (σ k))) := by
        rw [← hsorted_hat k]; exact ((sortedCoord_continuous k).tendsto xHat).comp htend
      have htend_sum := htend_k.add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      rw [add_zero] at htend_sum
      exact htend_sum.eventually (gt_mem_nhds hxHat_lt_c₀)
    obtain ⟨t, ht_gt, ht_lt⟩ := (h_ev_gt.and h_ev_upper).exists
    have hG_le_H := fiberMaxValue_le_prefixMaxValue (hseq_mem (φ t)) hIcard
    have hH_le := (mem_iterativeLexMaxSet_iff_forall_prefixMaxValue
      (hseq_mem (φ t)) (1 / ((φ t : ℝ) + 1))).mp (hseq_iter (φ t)) k
    have hH_le_add : prefixMaxValue X k (seq (φ t)) ≤
        ((Multiobjective.sortedCoord (seq (φ t)) k + 1 / ((φ t : ℝ) + 1) : ℝ) : EReal) := by
      rw [EReal.coe_add]
      exact (EReal.sub_le_iff_le_add
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).mp hH_le
    linarith [EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le ht_gt (le_trans hG_le_H hH_le_add))]
  · rw [Finset.not_nonempty_iff_eq_empty] at hV
    subst hV
    exact fun δ _ ↦ ⟨1, one_pos, fun xHat hxHat _ _ ↦ False.elim <| by
      simpa [X] using Multiobjective.iterativeLexMaxSet_subset hxHat⟩

/-- Combining `isLexStable_convexHull_finset` (`thm:convex`) with
`lexDistort_tendsto_zero_of_isLexStable` (`thm:main`): for any convex polytope
`X = convexHull ℝ (V : Set (Fin n → ℝ))` and `γ ∈ [0, 1)`, any family of `(c, γ)`-near
minimizers of `expLoss c` on `X` converges in lexicographic distortion to any `xStar ∈ lexmaxSet X`
as `c → ∞` (recalling `paper.tex:455`). -/
theorem lexDistort_tendsto_zero_of_convexHull_finset {n : ℕ} (V : Finset (Fin n → ℝ))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ Multiobjective.lexmaxSet (convexHull ℝ (V : Set (Fin n → ℝ))))
    {xFun : ℝ → Fin n → ℝ}
    (hxFun : ∀ c : ℝ, 0 < c →
      IsNearExpLossMin (convexHull ℝ (V : Set (Fin n → ℝ))) c γ (xFun c)) :
    Filter.Tendsto (fun c ↦ Multiobjective.lexDistort Set.univ xStar (xFun c))
      Filter.atTop (𝓝 0) :=
  lexDistort_tendsto_zero_of_isLexStable (isLexStable_convexHull_finset V)
    hγ0 hγ1 hxStar hxFun

end ConvexPolytopeStability

section CompactConvexCounterexample

/-- The compact convex set in `ℝ^3` from `eqn:compact-X-not-lex-stab` that fails to be
lexicographically stable: `{x ∈ [-1, 0] × [0, 1] × [0, 1] | x 1 ^ 2 ≤ x 0 * (x 2 - 1)}`. -/
def compactNonStableSet : Set (Fin 3 → ℝ) :=
  {x | x 0 ∈ Set.Icc (-1) 0 ∧ x 1 ∈ Set.Icc 0 1 ∧ x 2 ∈ Set.Icc 0 1 ∧
    x 1 ^ 2 ≤ x 0 * (x 2 - 1)}

theorem compactNonStableSet_def :
    compactNonStableSet =
      {x : Fin 3 → ℝ | x 0 ∈ Set.Icc (-1) 0 ∧ x 1 ∈ Set.Icc 0 1 ∧ x 2 ∈ Set.Icc 0 1 ∧
        x 1 ^ 2 ≤ x 0 * (x 2 - 1)} := by rfl

@[simp]
theorem mem_compactNonStableSet_iff {x : Fin 3 → ℝ} :
    x ∈ compactNonStableSet ↔
      x 0 ∈ Set.Icc (-1) 0 ∧ x 1 ∈ Set.Icc 0 1 ∧ x 2 ∈ Set.Icc 0 1 ∧
        x 1 ^ 2 ≤ x 0 * (x 2 - 1) := by rw [compactNonStableSet_def]; rfl

/-- `compactNonStableSet` is compact in `Fin 3 → ℝ`. -/
theorem isCompact_compactNonStableSet : IsCompact compactNonStableSet := by
  let box : Set (Fin 3 → ℝ) :=
    Set.pi Set.univ fun i : Fin 3 ↦ if i = 0 then Set.Icc (-1 : ℝ) 0 else Set.Icc 0 1
  let quad : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | x 1 ^ 2 ≤ x 0 * (x 2 - 1)}
  have h_eq : compactNonStableSet = box ∩ quad := by
    ext x
    dsimp only [box, quad]
    simp only [mem_compactNonStableSet_iff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h0, h1, h2, hq⟩ ↦ ⟨fun i ↦ ?_, hq⟩,
      fun ⟨hbox, hq⟩ ↦ ⟨by simpa using hbox 0, by simpa using hbox 1, by simpa using hbox 2, hq⟩⟩
    fin_cases i <;> simpa using ‹_›
  rw [h_eq]
  have hbox : IsCompact box := isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc
  have hquad : IsClosed quad := isClosed_le ((continuous_apply 1).pow 2)
    ((continuous_apply 0).mul ((continuous_apply 2).sub continuous_const))
  exact hbox.inter_right hquad

/-- `compactNonStableSet` is convex. -/
theorem convex_compactNonStableSet : Convex ℝ compactNonStableSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_compactNonStableSet_iff] at hx hy ⊢
  rcases hx with ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩, ⟨hx2_lo, hx2_hi⟩, hxq⟩
  rcases hy with ⟨⟨hy0_lo, hy0_hi⟩, ⟨hy1_lo, hy1_hi⟩, ⟨hy2_lo, hy2_hi⟩, hyq⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
    ⟨by nlinarith, by nlinarith⟩, ?_⟩
  let u₁ : ℝ := -x 0
  let v₁ : ℝ := 1 - x 2
  let u₂ : ℝ := -y 0
  let v₂ : ℝ := 1 - y 2
  have hu₁ : 0 ≤ u₁ := by linarith
  have hv₁ : 0 ≤ v₁ := by linarith
  have hu₂ : 0 ≤ u₂ := by linarith
  have hv₂ : 0 ≤ v₂ := by linarith
  have hq₁ : x 1 ^ 2 ≤ u₁ * v₁ := by dsimp only [u₁, v₁]; linarith
  have hq₂ : y 1 ^ 2 ≤ u₂ * v₂ := by dsimp only [u₂, v₂]; linarith
  have hcross_sq : (2 * x 1 * y 1) ^ 2 ≤ (u₁ * v₂ + u₂ * v₁) ^ 2 := by
    have hxy := mul_le_mul hq₁ hq₂ (sq_nonneg _) (mul_nonneg hu₁ hv₁)
    nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]
  have hcross : 2 * x 1 * y 1 ≤ u₁ * v₂ + u₂ * v₁ :=
    (le_abs_self _).trans ((sq_le_sq.mp hcross_sq).trans_eq (abs_of_nonneg (by positivity)))
  have hcomb : (a * x 1 + b * y 1) ^ 2 ≤ (a * u₁ + b * u₂) * (a * v₁ + b * v₂) := by
    have h1 : 0 ≤ a ^ 2 * (u₁ * v₁ - x 1 ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ b ^ 2 * (u₂ * v₂ - y 1 ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
    have h3 : 0 ≤ a * b * (u₁ * v₂ + u₂ * v₁ - 2 * x 1 * y 1) :=
      mul_nonneg (mul_nonneg ha hb) (by linarith)
    linarith [show (a * u₁ + b * u₂) * (a * v₁ + b * v₂) - (a * x 1 + b * y 1) ^ 2 =
      a ^ 2 * (u₁ * v₁ - x 1 ^ 2) + b ^ 2 * (u₂ * v₂ - y 1 ^ 2) +
        a * b * (u₁ * v₂ + u₂ * v₁ - 2 * x 1 * y 1) by ring]
  have heq_rhs : (a * x 0 + b * y 0) * ((a * x 2 + b * y 2) - 1) =
      (a * u₁ + b * u₂) * (a * v₁ + b * v₂) := by
    have h2 : a * v₁ + b * v₂ = 1 - (a * x 2 + b * y 2) := by
      dsimp only [v₁, v₂]
      linarith [show a * (1 - x 2) + b * (1 - y 2) = (a + b) - (a * x 2 + b * y 2) by ring]
    rw [show a * u₁ + b * u₂ = -(a * x 0 + b * y 0) by dsimp only [u₁, u₂]; ring, h2]; ring
  linarith

private lemma sortedCoord_zero_compactNonStable {x : Fin 3 → ℝ} (hx : x ∈ compactNonStableSet) :
    Multiobjective.sortedCoord x 0 = x 0 := by
  rw [mem_compactNonStableSet_iff] at hx
  refine le_antisymm ?_ ?_
  · refine Multiobjective.sortedCoord_le_of_card_gt (J := {0}) (by simp) fun j hj ↦ ?_
    simp only [Finset.mem_singleton] at hj; subst hj; exact le_rfl
  · obtain ⟨j, hj⟩ := Multiobjective.exists_apply_eq_sortedCoord x 0
    rw [← hj]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [hx.1.2, hx.2.1.1, hx.2.2.1.1]

/-- The unique lexicographic maximum of `compactNonStableSet` is `![0, 0, 1]`. -/
theorem lexmaxSet_compactNonStableSet :
    Multiobjective.lexmaxSet compactNonStableSet = {![0, 0, 1]} := by
  let xStar : Fin 3 → ℝ := ![0, 0, 1]
  have hxStar_mem : xStar ∈ compactNonStableSet := by
    rw [mem_compactNonStableSet_iff]; norm_num [xStar]
  have hxStar_sorted : ∀ i : Fin 3, Multiobjective.sortedCoord xStar i = xStar i :=
    Multiobjective.sortedCoord_eq_of_monotone (σ := Equiv.refl _) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [xStar]
  have hxStar_lex : xStar ∈ Multiobjective.lexmaxSet compactNonStableSet := by
    rw [Multiobjective.mem_lexmaxSet_iff]
    refine ⟨hxStar_mem, fun x hx ↦ ?_⟩
    have hx' := mem_compactNonStableSet_iff.mp hx
    rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt]
    by_cases hx0 : x 0 < 0
    · refine Or.inr ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), ?_⟩
      rw [sortedCoord_zero_compactNonStable hx, hxStar_sorted 0]
      simpa [xStar] using hx0
    · have hx0_eq : x 0 = 0 := le_antisymm hx'.1.2 (not_lt.mp hx0)
      have hx1_eq : x 1 = 0 := by
        have hsq : x 1 ^ 2 ≤ 0 := by simpa [hx0_eq] using hx'.2.2.2
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      have hxs0 : Multiobjective.sortedCoord x 0 = 0 := by
        rw [sortedCoord_zero_compactNonStable hx, hx0_eq]
      have hxs1 : Multiobjective.sortedCoord x 1 = 0 := le_antisymm
        (Multiobjective.sortedCoord_le_of_card_gt (J := {0, 1}) (by simp) fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> linarith)
        (hxs0 ▸ Multiobjective.monotone_sortedCoord x (by decide))
      have hxs2 : Multiobjective.sortedCoord x 2 = x 2 := by
        refine le_antisymm ?_ ?_
        · refine Multiobjective.sortedCoord_le_of_card_gt
              (J := Finset.univ) (by simp) fun j _ ↦ ?_
          fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
            linarith [hx'.2.2.1.1]
        · by_contra! hlt
          have hsub : (Finset.univ.filter fun u : Fin 3 ↦ x u < x 2) ⊆
              ({0, 1} : Finset (Fin 3)) := fun u hu ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            fin_cases u <;> simp_all
          have hcard : (Finset.univ.filter fun u : Fin 3 ↦ x u < x 2).card ≤ 2 :=
            le_trans (Finset.card_le_card hsub) (by decide)
          have hlt' := (Multiobjective.lt_card_lt_iff_sortedCoord_lt x 2 (x 2)).mpr hlt
          simp only [Fin.val_two] at hlt'; omega
      rcases eq_or_lt_of_le hx'.2.2.1.2 with hx2_eq | hx2_lt
      · refine Or.inl fun i ↦ ?_
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · rw [hxs0, hxStar_sorted 0]; norm_num [xStar]
        · rw [hxs1, hxStar_sorted 1]; norm_num [xStar]
        · rw [hxs2, hx2_eq, hxStar_sorted 2]; norm_num [xStar]
      · refine Or.inr ⟨2, fun j hj ↦ ?_, ?_⟩
        · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          · rw [hxs0, hxStar_sorted 0]; norm_num [xStar]
          · rw [hxs1, hxStar_sorted 1]; norm_num [xStar]
          · exact absurd hj (lt_irrefl 2)
        · rw [hxs2, hxStar_sorted 2]; simpa [xStar] using hx2_lt
  ext y
  rw [Set.mem_singleton_iff]
  exact ⟨fun hy ↦ Multiobjective.lexmaxSet_subsingleton_of_convex convex_compactNonStableSet
    hy hxStar_lex, fun hy ↦ hy ▸ hxStar_lex⟩

/-- For every `ε ∈ (0, 1)`, the vector `![-(ε ^ 2), ε / 2, 3 / 4]` belongs to
`iterativeLexMaxSet compactNonStableSet ε`. -/
theorem mem_iterativeLexMaxSet_compactNonStableSet :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ![-(ε ^ 2), ε / 2, 3 / 4] ∈ Multiobjective.iterativeLexMaxSet compactNonStableSet ε := by
  rintro ε ⟨hε_pos, hε_lt⟩
  let xε : Fin 3 → ℝ := ![-(ε ^ 2), ε / 2, 3 / 4]
  have hxε0 : xε 0 = -(ε ^ 2) := by simp [xε]
  have hxε1 : xε 1 = ε / 2 := by simp [xε]
  have hxε2 : xε 2 = 3 / 4 := by simp [xε]
  have hxε_mem : xε ∈ compactNonStableSet := by
    rw [mem_compactNonStableSet_iff, hxε0, hxε1, hxε2]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by norm_num, by norm_num⟩, ?_⟩
    linarith [show (ε / 2) ^ 2 = -(ε ^ 2) * ((3 / 4 : ℝ) - 1) by ring]
  have hxε_sorted : ∀ i : Fin 3, Multiobjective.sortedCoord xε i = xε i :=
    Multiobjective.sortedCoord_eq_of_monotone (σ := Equiv.refl _) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [xε] <;> nlinarith
  rw [Multiobjective.mem_iterativeLexMaxSet_iff_forall_le hxε_mem]
  intro k z hz
  rw [Multiobjective.mem_lexPrefixConstraintSet_iff] at hz
  rcases hz with ⟨hz_mem, hz_pre⟩
  have hz' := mem_compactNonStableSet_iff.mp hz_mem
  have hzs0 : Multiobjective.sortedCoord z 0 = z 0 := sortedCoord_zero_compactNonStable hz_mem
  have hz_bound : (1 ≤ k.val) → -(ε ^ 2) ≤ z 0 ∧ z 1 ≤ ε := fun hk ↦ by
    have hz0_ge : -(ε ^ 2) ≤ z 0 := by
      have h := hz_pre 0 hk; rw [hxε_sorted 0, hzs0, hxε0] at h; exact h
    have hz1_sq : z 1 ^ 2 ≤ ε ^ 2 := by
      have hm := mul_le_mul (by linarith : -z 0 ≤ ε ^ 2)
        (by linarith [hz'.2.2.1.1] : 1 - z 2 ≤ 1) (by linarith [hz'.2.2.1.2]) (sq_nonneg ε)
      nlinarith [hz'.2.2.2]
    exact ⟨hz0_ge, by nlinarith [hz'.2.1.1]⟩
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [hxε_sorted 0, hzs0, hxε0]; nlinarith [hz'.1.2]
  · obtain ⟨_, hz1_le⟩ := hz_bound (by decide)
    have hzs1_le : Multiobjective.sortedCoord z 1 ≤ z 1 :=
      Multiobjective.sortedCoord_le_of_card_gt (J := {0, 1}) (by simp) fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> linarith [hz'.1.2, hz'.2.1.1]
    rw [hxε_sorted 1, hxε1]; linarith
  · obtain ⟨hz0_ge, hz1_le⟩ := hz_bound (by decide)
    have hzs1_ge : ε / 2 ≤ Multiobjective.sortedCoord z 1 := by
      have h := hz_pre 1 (by decide); rw [hxε_sorted 1, hxε1] at h; exact h
    have hz1_ge : ε / 2 ≤ z 1 := by
      by_contra! hlt
      have hsub : ({0, 1} : Finset (Fin 3)) ⊆
          Finset.univ.filter fun u : Fin 3 ↦ z u < Multiobjective.sortedCoord z 1 :=
        fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hu with rfl | rfl <;> linarith [hz'.1.2]
      have hcard : 1 < (Finset.univ.filter fun u : Fin 3 ↦
          z u < Multiobjective.sortedCoord z 1).card :=
        lt_of_lt_of_le (by decide) (Finset.card_le_card hsub)
      exact lt_irrefl _ ((Multiobjective.lt_card_lt_iff_sortedCoord_lt z 1
        (Multiobjective.sortedCoord z 1)).mp hcard)
    have hz2_le : z 2 ≤ 3 / 4 := by
      have hsq : (ε / 2) ^ 2 ≤ z 1 ^ 2 := by nlinarith
      have hmul : (ε / 2) ^ 2 ≤ ε ^ 2 * (1 - z 2) := by
        calc (ε / 2) ^ 2 ≤ z 1 ^ 2 := hsq
          _ ≤ (-z 0) * (1 - z 2) := by linarith [hz'.2.2.2]
          _ ≤ ε ^ 2 * (1 - z 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith [hz'.2.2.1.2])
      have hpos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
      nlinarith
    have hzs2_le : Multiobjective.sortedCoord z 2 ≤ 3 / 4 + ε := by
      refine Multiobjective.sortedCoord_le_of_card_gt (J := Finset.univ) (by simp) fun j _ ↦ ?_
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith [hz'.1.2]
    rw [hxε_sorted 2, hxε2]; exact hzs2_le

/-- Counterexample (`eqn:compact-X-not-lex-stab`): `compactNonStableSet` is compact and convex
but not lexicographically stable. -/
theorem not_isLexStable_compactNonStableSet :
    ¬ Multiobjective.IsLexStable compactNonStableSet := by
  rw [Multiobjective.isLexStable_iff]
  push Not
  refine ⟨1 / 8, by norm_num, fun ε hε ↦ ?_⟩
  let ε' : ℝ := min ε (1 / 2)
  have hε'_mem : ε' ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min hε (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  let xε' : Fin 3 → ℝ := ![-(ε' ^ 2), ε' / 2, 3 / 4]
  have hxε'_iter := Multiobjective.iterativeLexMaxSet_mono (min_le_left ε (1 / 2))
    (mem_iterativeLexMaxSet_compactNonStableSet ε' hε'_mem)
  have hxStar_mem : (![0, 0, 1] : Fin 3 → ℝ) ∈ Multiobjective.lexmaxSet compactNonStableSet := by
    rw [lexmaxSet_compactNonStableSet, Set.mem_singleton_iff]
  refine ⟨xε', hxε'_iter, ![0, 0, 1], hxStar_mem, ?_⟩
  have hs_star : Multiobjective.sortedCoord (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := by
    have hmon : Monotone ((![0, 0, 1] : Fin 3 → ℝ) ∘ Equiv.refl _) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    simpa using Multiobjective.sortedCoord_eq_of_monotone hmon 2
  have hs_xε' : Multiobjective.sortedCoord xε' 2 = 3 / 4 := by
    have hmon : Monotone (xε' ∘ Equiv.refl _) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [xε'] <;> nlinarith [hε'_mem.1, hε'_mem.2]
    simpa [xε'] using Multiobjective.sortedCoord_eq_of_monotone hmon 2
  by_contra! hlt
  have hle := (Multiobjective.lexDistort_le_iff (by norm_num)).mp hlt.le 2 (Set.mem_univ 2)
  rw [hs_star, hs_xε'] at hle
  linarith

end CompactConvexCounterexample

end Papers.arxiv_2405_01387
