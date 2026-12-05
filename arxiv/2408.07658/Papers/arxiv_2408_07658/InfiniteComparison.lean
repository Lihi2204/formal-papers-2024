module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richárd Grünwald, Zsolt Páles, "Comparison
   of Gini means with fixed number of variables", arXiv:2408.07658,
   https://arxiv.org/abs/2408.07658v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2408_07658.StructuralProperties

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Characterization of the Infinite-Variable Gini Mean Comparison Set

This module establishes, under standard Lean axioms, the explicit characterizations of the
infinite-variable comparison set $\Gamma_\infty(I) = \bigcap_{n \ge 1} \Gamma_n(I)$ on
non-degenerate positive intervals $I \subseteq (0, \infty)$, following Section 2 of Richárd
Grünwald and Zsolt Páles, *Comparison of Gini means with fixed number of variables*
(`arXiv:2408.07658v1`).

## Main declarations

* `Papers.arxiv_2408_07658.giniCompSetInf_of_bddAbove_sInf_pos`: characterization of
  $\Gamma_\infty(I)$ via $\chi_{r,s}(\inf I / \sup I) \le \chi_{p,q}(\inf I / \sup I)$ and
  $\chi_{r,s}(\sup I / \inf I) \le \chi_{p,q}(\sup I / \inf I)$ when
  $0 < \inf I < \sup I < \infty$.
* `Papers.arxiv_2408_07658.giniCompSetInf_of_sInf_eq_zero_or_not_bddAbove`: characterization of
  $\Gamma_\infty(I)$ via $\min(r, s) \le \min(p, q)$ and $\max(r, s) \le \max(p, q)$ when
  $\inf I = 0$ or $I$ is unbounded above.

## Source correspondence

* Section 2, Theorem 2, parts concerning $\Gamma_\infty(I)$:
  `giniCompSetInf_of_bddAbove_sInf_pos`,
  `giniCompSetInf_of_sInf_eq_zero_or_not_bddAbove`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2408_07658

private theorem sq_div_two_le_exp {z : ℝ} (hz : 0 ≤ z) : z ^ 2 / 2 ≤ Real.exp z := by
  let q : ℝ → ℝ := fun u ↦ Real.exp u - u ^ 2 / 2
  have hq_diff : Differentiable ℝ q :=
    Real.differentiable_exp.sub ((differentiable_pow 2).div_const 2)
  have hmono : MonotoneOn q (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      hq_diff.continuous.continuousOn hq_diff.differentiableOn fun u _ ↦ ?_
    have hd : HasDerivAt q (Real.exp u - u) u := by
      have hp : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) u u := by
        convert (hasDerivAt_pow 2 u).div_const 2 using 1
        ring
      exact (Real.hasDerivAt_exp u).sub hp
    rw [hd.deriv]
    linarith [Real.add_one_le_exp u]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hz hz
  dsimp only [q] at h0
  rw [Real.exp_zero] at h0
  linarith

private theorem tendsto_log_div_atTop :
    Filter.Tendsto (fun z : ℝ ↦ Real.log z / z) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (2 / ε ^ 2 + 1), fun z hz ↦ ?_⟩
  have hz1 : 1 ≤ z := (le_max_left _ _).trans hz
  have hz_gt : 2 / ε ^ 2 < z := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hz)
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  let w : ℝ := Real.log z
  have hw_nonneg : 0 ≤ w := Real.log_nonneg hz1
  have hexp : w ^ 2 / 2 ≤ z := by
    have h := sq_div_two_le_exp hw_nonneg
    rwa [Real.exp_log hz_pos] at h
  have hdiv_nonneg : 0 ≤ w / z := div_nonneg hw_nonneg hz_pos.le
  have hsq_lt : (w / z) ^ 2 < ε ^ 2 := by
    rw [div_pow]
    have h1 : w ^ 2 / z ^ 2 ≤ 2 / z := by
      rw [div_le_div_iff₀ (pow_pos hz_pos 2) hz_pos]
      nlinarith
    have h2 : 2 / z < ε ^ 2 := by
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      rwa [div_lt_iff₀ hz_pos, ← div_lt_iff₀' hε2]
    exact lt_of_le_of_lt h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg]
  nlinarith

private theorem tendsto_inv_atTop_zero :
    Filter.Tendsto (fun z : ℝ ↦ z⁻¹) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨ε⁻¹ + 1, fun z hz ↦ ?_⟩
  have hz_gt : ε⁻¹ < z := lt_of_lt_of_le (lt_add_one _) hz
  have hz_pos : 0 < z := lt_trans (inv_pos.mpr hε) hz_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hz_pos)]
  exact (inv_lt_comm₀ hz_pos hε).mpr hz_gt

/-! ### Characterization of $\Gamma_\infty(I)$ -/

private noncomputable def giniChiSlope (u v z : ℝ) : ℝ :=
  if z = 1 then 1 else giniChi u v z / (z - 1)

private theorem giniChi_eq_slope_mul (u v z : ℝ) :
    giniChi u v z = giniChiSlope u v z * (z - 1) := by
  dsimp only [giniChiSlope]
  split_ifs with hz
  · subst hz
    simp
  · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hz)).symm

private theorem continuousAt_giniChiSlope_one (u v : ℝ) :
    ContinuousAt (giniChiSlope u v) 1 := by
  have hd : HasDerivAt (giniChi u v) 1 1 := by
    have hd0 := (differentiableAt_giniChi (p := u) (q := v) zero_lt_one).hasDerivAt
    rwa [deriv_giniChi_one u v] at hd0
  have hsl : Filter.Tendsto (slope (giniChi u v) 1) (nhdsWithin 1 {1}ᶜ) (nhds 1) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  rw [continuousAt_iff_punctured_nhds]
  have h1 : giniChiSlope u v 1 = 1 := by simp [giniChiSlope]
  rw [h1]
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ 1 at hz
  rw [slope_def_field, giniChi_one, sub_zero, giniChiSlope, ite_eq_right hz]

private theorem sum_fin_cases_succ {k : ℕ} (x₀ y₀ : ℝ) (f : ℝ → ℝ) :
    (∑ i : Fin (k + 2), f (Fin.cases x₀ (fun _ ↦ y₀) i)) =
      f x₀ + ((k : ℝ) + 1) * f y₀ := by
  rw [Fin.sum_univ_succ, Fin.cases_zero]
  simp [Fin.cases_succ, Finset.sum_const, nsmul_eq_mul]

private theorem tendsto_const_add_mul_div_atTop {a b c d : ℝ} (hd : d ≠ 0) :
    Filter.Tendsto
      (fun k : ℕ ↦ (a + ((k : ℝ) + 1) * b) / (c + ((k : ℝ) + 1) * d))
      Filter.atTop (nhds (b / d)) := by
  have h0 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hnum : Filter.Tendsto (fun k : ℕ ↦ a * (1 / ((k : ℝ) + 1)) + b)
      Filter.atTop (nhds (a * 0 + b)) :=
    (tendsto_const_nhds.mul h0).add tendsto_const_nhds
  have hden : Filter.Tendsto (fun k : ℕ ↦ c * (1 / ((k : ℝ) + 1)) + d)
      Filter.atTop (nhds (c * 0 + d)) :=
    (tendsto_const_nhds.mul h0).add tendsto_const_nhds
  simp only [mul_zero, zero_add] at hnum hden
  refine (hnum.div hden hd).congr fun k ↦ ?_
  have hkne : (k : ℝ) + 1 ≠ 0 := by positivity
  change (a * (1 / ((k : ℝ) + 1)) + b) / (c * (1 / ((k : ℝ) + 1)) + d) =
    (a + ((k : ℝ) + 1) * b) / (c + ((k : ℝ) + 1) * d)
  field_simp

private theorem tendsto_giniMean_fin_cases (r s : ℝ) {x₀ y₀ : ℝ}
    (hy₀ : 0 < y₀) :
    Filter.Tendsto
      (fun k : ℕ ↦ giniMean (k + 2) r s (Fin.cases x₀ (fun _ ↦ y₀)))
      Filter.atTop (nhds y₀) := by
  by_cases hrs : r = s
  · subst hrs
    have hyr : y₀ ^ r ≠ 0 := (Real.rpow_pos_of_pos hy₀ r).ne'
    have hquot := tendsto_const_add_mul_div_atTop
      (a := x₀ ^ r * Real.log x₀) (b := y₀ ^ r * Real.log y₀)
      (c := x₀ ^ r) (d := y₀ ^ r) hyr
    have hval : y₀ ^ r * Real.log y₀ / y₀ ^ r = Real.log y₀ :=
      mul_div_cancel_left₀ (Real.log y₀) hyr
    rw [hval] at hquot
    have hexp := (Real.continuous_exp.tendsto (Real.log y₀)).comp hquot
    rw [Function.comp_def, Real.exp_log hy₀] at hexp
    refine hexp.congr fun k ↦ ?_
    rw [giniMean_eq_self]
    congr 1
    rw [sum_fin_cases_succ x₀ y₀ (fun u ↦ u ^ r * Real.log u),
      sum_fin_cases_succ x₀ y₀ (fun u ↦ u ^ r)]
  · have hyr : 0 < y₀ ^ r := Real.rpow_pos_of_pos hy₀ r
    have hys : 0 < y₀ ^ s := Real.rpow_pos_of_pos hy₀ s
    have hquot := tendsto_const_add_mul_div_atTop
      (a := x₀ ^ r) (b := y₀ ^ r) (c := x₀ ^ s) (d := y₀ ^ s) hys.ne'
    have hdiv_pos : 0 < y₀ ^ r / y₀ ^ s := div_pos hyr hys
    have hrpow_cont : ContinuousAt (fun w : ℝ ↦ w ^ (1 / (r - s))) (y₀ ^ r / y₀ ^ s) :=
      Real.continuousAt_rpow_const _ _ (Or.inl hdiv_pos.ne')
    have hlim := hrpow_cont.tendsto.comp hquot
    have hval : (y₀ ^ r / y₀ ^ s) ^ (1 / (r - s)) = y₀ := by
      rw [← Real.rpow_sub hy₀, ← Real.rpow_mul hy₀.le,
        mul_one_div_cancel (sub_ne_zero.mpr hrs), Real.rpow_one]
    rw [Function.comp_def, hval] at hlim
    refine hlim.congr fun k ↦ ?_
    rw [giniMean_of_ne hrs]
    congr 1
    rw [sum_fin_cases_succ x₀ y₀ (fun u ↦ u ^ r),
      sum_fin_cases_succ x₀ y₀ (fun u ↦ u ^ s)]

private theorem giniChi_div_le_of_forall_giniMean_le {r s p q x₀ y₀ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hle : ∀ k : ℕ, giniMean (k + 2) r s (Fin.cases x₀ (fun _ ↦ y₀)) ≤
      giniMean (k + 2) p q (Fin.cases x₀ (fun _ ↦ y₀))) :
    giniChi r s (x₀ / y₀) ≤ giniChi p q (x₀ / y₀) := by
  let z : ∀ k : ℕ, Fin (k + 2) → ℝ := fun k ↦ Fin.cases x₀ (fun _ ↦ y₀)
  have hz_pos : ∀ (k : ℕ) (i : Fin (k + 2)), 0 < z k i := by
    intro k i
    refine Fin.cases hx₀ (fun _ ↦ hy₀) i
  let t : ℕ → ℝ := fun k ↦ giniMean (k + 2) r s (z k)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ giniMean_pos (by omega) (hz_pos k)
  have ht_lim : Filter.Tendsto t Filter.atTop (nhds y₀) :=
    tendsto_giniMean_fin_cases r s hy₀
  have hxt_lim : Filter.Tendsto (fun k ↦ x₀ / t k) Filter.atTop (nhds (x₀ / y₀)) :=
    tendsto_const_nhds.div ht_lim hy₀.ne'
  have hyt_lim : Filter.Tendsto (fun k ↦ y₀ / t k) Filter.atTop (nhds 1) := by
    have h : Filter.Tendsto (fun k ↦ y₀ / t k) Filter.atTop (nhds (y₀ / y₀)) :=
      (tendsto_const_nhds (x := y₀)).div ht_lim hy₀.ne'
    rwa [div_self hy₀.ne'] at h
  have hchi_rs_x : Filter.Tendsto (fun k ↦ giniChi r s (x₀ / t k)) Filter.atTop
      (nhds (giniChi r s (x₀ / y₀))) := by
    have hwithin : Filter.Tendsto (fun k ↦ x₀ / t k) Filter.atTop
        (nhdsWithin (x₀ / y₀) (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxt_lim
        (Filter.Eventually.of_forall fun k ↦ div_pos hx₀ (ht_pos k))
    exact ((continuousOn_giniChi r s) (x₀ / y₀) (div_pos hx₀ hy₀)).tendsto.comp hwithin
  have hchi_pq_x : Filter.Tendsto (fun k ↦ giniChi p q (x₀ / t k)) Filter.atTop
      (nhds (giniChi p q (x₀ / y₀))) := by
    have hwithin : Filter.Tendsto (fun k ↦ x₀ / t k) Filter.atTop
        (nhdsWithin (x₀ / y₀) (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxt_lim
        (Filter.Eventually.of_forall fun k ↦ div_pos hx₀ (ht_pos k))
    exact ((continuousOn_giniChi p q) (x₀ / y₀) (div_pos hx₀ hy₀)).tendsto.comp hwithin
  have hsum_rs : ∀ k : ℕ,
      ((k : ℝ) + 1) * giniChi r s (y₀ / t k) = -giniChi r s (x₀ / t k) := by
    intro k
    have h0 : 0 = ∑ i : Fin (k + 2), giniChi r s (z k i / t k) :=
      (eq_giniMean_iff_sum_giniChi_eq_zero (by omega) (ht_pos k) (hz_pos k)).mp rfl
    have hrew : (∑ i : Fin (k + 2), giniChi r s (z k i / t k)) =
        giniChi r s (x₀ / t k) + ((k : ℝ) + 1) * giniChi r s (y₀ / t k) :=
      sum_fin_cases_succ x₀ y₀ (fun u ↦ giniChi r s (u / t k))
    linarith
  have hslope_rs : Filter.Tendsto (fun k ↦ giniChiSlope r s (y₀ / t k)) Filter.atTop (nhds 1) := by
    have hc := (continuousAt_giniChiSlope_one r s).tendsto.comp hyt_lim
    have h1 : giniChiSlope r s 1 = 1 := by simp [giniChiSlope]
    rwa [h1] at hc
  have hslope_pq : Filter.Tendsto (fun k ↦ giniChiSlope p q (y₀ / t k)) Filter.atTop (nhds 1) := by
    have hc := (continuousAt_giniChiSlope_one p q).tendsto.comp hyt_lim
    have h1 : giniChiSlope p q 1 = 1 := by simp [giniChiSlope]
    rwa [h1] at hc
  have hprod_rs : Filter.Tendsto
      (fun k : ℕ ↦ giniChiSlope r s (y₀ / t k) * (((k : ℝ) + 1) * (y₀ / t k - 1)))
      Filter.atTop (nhds (-giniChi r s (x₀ / y₀))) := by
    refine hchi_rs_x.neg.congr fun k ↦ ?_
    rw [← hsum_rs k, giniChi_eq_slope_mul r s (y₀ / t k)]
    ring
  have hlin_lim : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * (y₀ / t k - 1))
      Filter.atTop (nhds (-giniChi r s (x₀ / y₀))) := by
    have hdiv := hprod_rs.div hslope_rs one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    have hev : ∀ᶠ k in Filter.atTop, giniChiSlope r s (y₀ / t k) ≠ 0 :=
      hslope_rs.eventually_ne one_ne_zero
    filter_upwards [hev] with k hk
    exact mul_div_cancel_left₀ _ hk
  have hprod_pq : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * giniChi p q (y₀ / t k))
      Filter.atTop (nhds (-giniChi r s (x₀ / y₀))) := by
    have hm := hslope_pq.mul hlin_lim
    rw [one_mul] at hm
    refine hm.congr fun k ↦ ?_
    rw [giniChi_eq_slope_mul p q (y₀ / t k)]
    ring
  have hnonneg : ∀ k : ℕ,
      0 ≤ giniChi p q (x₀ / t k) + ((k : ℝ) + 1) * giniChi p q (y₀ / t k) := by
    intro k
    have hle_k : t k ≤ giniMean (k + 2) p q (z k) := hle k
    have hsum :=
      (le_giniMean_iff_sum_giniChi_nonneg (by omega) (ht_pos k) (hz_pos k)).mp hle_k
    rwa [sum_fin_cases_succ x₀ y₀ (fun u ↦ giniChi p q (u / t k))] at hsum
  have htot := hchi_pq_x.add hprod_pq
  have hge := ge_of_tendsto' htot hnonneg
  linarith

private noncomputable def sinhc (z : ℝ) : ℝ :=
  if z = 0 then 1 else Real.sinh z / z

private theorem sinhc_even (z : ℝ) : sinhc (-z) = sinhc z := by
  dsimp only [sinhc]
  by_cases hz : z = 0
  · subst hz; simp
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    rw [ite_eq_right hnz, ite_eq_right hz, Real.sinh_neg, neg_div_neg_eq]

private theorem sinhc_pos (z : ℝ) : 0 < sinhc z := by
  dsimp only [sinhc]
  split_ifs with hz
  · exact zero_lt_one
  · rcases lt_or_gt_of_ne hz with hneg | hpos
    · exact div_pos_of_neg_of_neg (Real.sinh_neg_iff.mpr hneg) hneg
    · exact div_pos (Real.sinh_pos_iff.mpr hpos) hpos

private theorem continuous_sinhc : Continuous sinhc := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [continuousAt_iff_punctured_nhds]
    have hd : HasDerivAt Real.sinh 1 0 := by
      simpa [Real.cosh_zero] using Real.hasDerivAt_sinh 0
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd
    have h0 : sinhc 0 = 1 := by simp [sinhc]
    rw [h0]
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    change u ≠ 0 at hu
    simp [sinhc, hu, slope_def_field]
  · have hcont : ContinuousAt (fun u ↦ Real.sinh u / u) z :=
      Real.continuous_sinh.continuousAt.div continuousAt_id hz
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds hz] with u hu
    simp [sinhc, hu]

private noncomputable def ell (z : ℝ) : ℝ :=
  Real.log (sinhc z)

private theorem ell_zero : ell 0 = 0 := by
  simp [ell, sinhc]

private theorem continuous_ell : Continuous ell :=
  continuous_sinhc.log fun z ↦ (sinhc_pos z).ne'

private theorem hasDerivAt_ell_of_pos {z : ℝ} (hz : 0 < z) :
    HasDerivAt ell (Real.cosh z / Real.sinh z - z⁻¹) z := by
  have hs_pos : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
  have hd : HasDerivAt (fun u ↦ Real.log (Real.sinh u) - Real.log u)
      (Real.cosh z / Real.sinh z - z⁻¹) z :=
    ((Real.hasDerivAt_sinh z).log hs_pos.ne').sub (Real.hasDerivAt_log hz.ne')
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hz] with u hu
  change 0 < u at hu
  have hsu : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  rw [ell, sinhc, ite_eq_right hu.ne', Real.log_div hsu.ne' hu.ne']

private noncomputable def ellAux (z : ℝ) : ℝ :=
  if z = 0 then 0 else z * Real.cosh z / Real.sinh z - 1 - ell z

private theorem continuous_ellAux : Continuous ellAux := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [continuousAt_iff_punctured_nhds]
    have h0 : ellAux 0 = 0 := by simp [ellAux]
    rw [h0]
    have hsinhc : Filter.Tendsto sinhc (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hc := continuous_sinhc.continuousAt (x := 0)
      simpa [sinhc] using hc.mono_left nhdsWithin_le_nhds
    have hinv := hsinhc.inv₀ one_ne_zero
    rw [inv_one] at hinv
    have hcosh : Filter.Tendsto Real.cosh (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa [Real.cosh_zero] using
        (Real.continuous_cosh.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
    have hell : Filter.Tendsto ell (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa [ell_zero] using
        (continuous_ell.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
    have hcomb : Filter.Tendsto (fun u ↦ (sinhc u)⁻¹ * Real.cosh u - 1 - ell u)
        (nhdsWithin 0 {0}ᶜ) (nhds (1 * 1 - 1 - 0)) :=
      ((hinv.mul hcosh).sub tendsto_const_nhds).sub hell
    have hval : (1 : ℝ) * 1 - 1 - 0 = 0 := by ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    change u ≠ 0 at hu
    have hsne : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
    rw [ellAux, ite_eq_right hu, sinhc, ite_eq_right hu]
    congr 2
    field_simp
  · have hsne : Real.sinh z ≠ 0 := Real.sinh_ne_zero.mpr hz
    have hcont : ContinuousAt (fun u ↦ u * Real.cosh u / Real.sinh u - 1 - ell u) z :=
      (((continuousAt_id.mul Real.continuous_cosh.continuousAt).div
        Real.continuous_sinh.continuousAt hsne).sub continuousAt_const).sub
        continuous_ell.continuousAt
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds hz] with u hu
    simp [ellAux, hu]

private theorem monotoneOn_ellAux : MonotoneOn ellAux (Set.Ici 0) := by
  have hd_on : ∀ z ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt ellAux ((Real.sinh z ^ 2 - z ^ 2) / (z * Real.sinh z ^ 2)) z := by
    intro z hz
    rw [interior_Ici] at hz
    have hz_pos : 0 < z := hz
    have hs_pos : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz_pos
    have hd_coth : HasDerivAt (fun u ↦ Real.cosh u / Real.sinh u)
        (-1 / Real.sinh z ^ 2) z := by
      have hd := (Real.hasDerivAt_cosh z).div (Real.hasDerivAt_sinh z) hs_pos.ne'
      convert hd using 1
      have hsq := Real.cosh_sq_sub_sinh_sq z
      have hsne : Real.sinh z ^ 2 ≠ 0 := pow_ne_zero 2 hs_pos.ne'
      field_simp
      linarith
    have hd_mul : HasDerivAt (fun u ↦ u * (Real.cosh u / Real.sinh u))
        (1 * (Real.cosh z / Real.sinh z) + z * (-1 / Real.sinh z ^ 2)) z :=
      (hasDerivAt_id z).mul hd_coth
    have hd_tot : HasDerivAt (fun u ↦ u * (Real.cosh u / Real.sinh u) - 1 - ell u)
        ((Real.sinh z ^ 2 - z ^ 2) / (z * Real.sinh z ^ 2)) z := by
      have hd := (hd_mul.sub (hasDerivAt_const z 1)).sub (hasDerivAt_ell_of_pos hz_pos)
      convert hd using 1
      have hzne : z ≠ 0 := hz_pos.ne'
      have hsne : Real.sinh z ≠ 0 := hs_pos.ne'
      field_simp
      ring
    refine hd_tot.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz_pos] with u hu
    change 0 < u at hu
    rw [ellAux, ite_eq_right hu.ne', mul_div_assoc]
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_ellAux.continuousOn
    (fun z hz ↦ (hd_on z hz).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
  rw [(hd_on z hz).deriv]
  rw [interior_Ici] at hz
  have hz_pos : 0 < z := hz
  have hs_pos : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz_pos
  have hlt : z < Real.sinh z := Real.self_lt_sinh_iff.mpr hz_pos
  have hnum : 0 ≤ Real.sinh z ^ 2 - z ^ 2 := by
    have hsq : z ^ 2 ≤ Real.sinh z ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hz_pos, abs_of_pos hs_pos]; exact hlt.le)
    linarith
  exact div_nonneg hnum (mul_nonneg hz_pos.le (sq_nonneg _))

private theorem hasDerivAt_ell_scale_div {d v : ℝ} (hd : 0 ≤ d) (hv : 0 < v) :
    HasDerivAt (fun u ↦ ell (d * u) / u) (ellAux (d * v) / v ^ 2) v := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · have hzero : (fun u : ℝ ↦ ell (0 * u) / u) = fun _ ↦ 0 := by
      ext u; simp [ell_zero]
    rw [hzero, zero_mul]
    have ha0 : ellAux 0 / v ^ 2 = 0 := by simp [ellAux]
    rw [ha0]
    exact hasDerivAt_const v 0
  · have hdv : 0 < d * v := mul_pos hd_pos hv
    have hd_comp : HasDerivAt (fun u ↦ ell (d * u))
        ((Real.cosh (d * v) / Real.sinh (d * v) - (d * v)⁻¹) * d) v := by
      have hlin : HasDerivAt (fun u ↦ d * u) d v := by
        simpa using (hasDerivAt_id v).const_mul d
      exact (hasDerivAt_ell_of_pos hdv).comp v hlin
    have hdiv := hd_comp.div (hasDerivAt_id v) hv.ne'
    refine hdiv.congr_deriv ?_
    have hell_eq : ellAux (d * v) =
        d * v * Real.cosh (d * v) / Real.sinh (d * v) - 1 - ell (d * v) := by
      rw [ellAux, ite_eq_right hdv.ne']
    rw [hell_eq]
    have hvne : v ≠ 0 := hv.ne'
    have hdvne : d * v ≠ 0 := hdv.ne'
    have hsne : Real.sinh (d * v) ≠ 0 := (Real.sinh_pos_iff.mpr hdv).ne'
    simp only [id_eq]
    field_simp

private theorem monotoneOn_abs_ell_diff_div {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    MonotoneOn (fun v ↦ |(ell (d₁ * v) - ell (d₂ * v)) / v|) (Set.Ioi 0) := by
  wlog hd : d₂ ≤ d₁ generalizing d₁ d₂
  · have h := this hd₂ hd₁ (le_of_not_ge hd)
    refine h.congr fun v _ ↦ ?_
    rw [← abs_neg, ← neg_div, neg_sub]
  have hd_diff_on : ∀ v ∈ interior (Set.Ioi (0 : ℝ)),
      HasDerivAt (fun u ↦ (ell (d₁ * u) - ell (d₂ * u)) / u)
        ((ellAux (d₁ * v) - ellAux (d₂ * v)) / v ^ 2) v := by
    intro v hv
    rw [interior_Ioi] at hv
    have hrew : (fun u ↦ (ell (d₁ * u) - ell (d₂ * u)) / u) =
        fun u ↦ ell (d₁ * u) / u - ell (d₂ * u) / u := funext fun u ↦ sub_div _ _ _
    rw [hrew]
    convert (hasDerivAt_ell_scale_div hd₁ hv).sub (hasDerivAt_ell_scale_div hd₂ hv) using 1
    ring
  have hmono_diff : MonotoneOn (fun v ↦ (ell (d₁ * v) - ell (d₂ * v)) / v) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_
      (fun v hv ↦ (hd_diff_on v hv).differentiableAt.differentiableWithinAt) fun v hv ↦ ?_
    · exact ((continuous_ell.comp (continuous_const.mul continuous_id)).sub
        (continuous_ell.comp (continuous_const.mul continuous_id))).continuousOn.div
        continuousOn_id fun u hu ↦ (ne_of_gt hu)
    · rw [(hd_diff_on v hv).deriv]
      rw [interior_Ioi] at hv
      have hle_aux : ellAux (d₂ * v) ≤ ellAux (d₁ * v) :=
        monotoneOn_ellAux (mul_nonneg hd₂ hv.le) (mul_nonneg hd₁ hv.le)
          (mul_le_mul_of_nonneg_right hd hv.le)
      exact div_nonneg (sub_nonneg.mpr hle_aux) (sq_nonneg v)
  have hell_deriv : ∀ z ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt ell (Real.cosh z / Real.sinh z - z⁻¹) z := fun z hz ↦ by
    rw [interior_Ici] at hz
    exact hasDerivAt_ell_of_pos hz
  have hell_mono : MonotoneOn ell (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_ell.continuousOn
      (fun z hz ↦ (hell_deriv z hz).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
    rw [(hell_deriv z hz).deriv]
    rw [interior_Ici] at hz
    have hs_pos : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
    have haux_nonneg : 0 ≤ ellAux z := by
      have h0 := monotoneOn_ellAux (Set.mem_Ici.mpr le_rfl) hz.le hz.le
      simpa [ellAux] using h0
    rw [ellAux, ite_eq_right hz.ne'] at haux_nonneg
    have hsinhc_ge : 1 ≤ sinhc z := by
      rw [sinhc, ite_eq_right hz.ne', one_le_div hz]
      exact Real.self_le_sinh_iff.mpr hz.le
    have hell_nonneg : 0 ≤ ell z := Real.log_nonneg hsinhc_ge
    have hprod_ge : 1 ≤ z * Real.cosh z / Real.sinh z := by linarith
    have hcoth_ge : z⁻¹ ≤ Real.cosh z / Real.sinh z := by
      rw [inv_eq_one_div, div_le_div_iff₀ hz hs_pos]
      have h1 := (one_le_div hs_pos).mp hprod_ge
      linarith
    linarith
  refine hmono_diff.congr fun v hv ↦ ?_
  change 0 < v at hv
  have hle_ell : ell (d₂ * v) ≤ ell (d₁ * v) :=
    hell_mono (mul_nonneg hd₂ hv.le) (mul_nonneg hd₁ hv.le)
      (mul_le_mul_of_nonneg_right hd hv.le)
  exact (abs_of_nonneg (div_nonneg (sub_nonneg.mpr hle_ell) hv.le)).symm

private theorem tendsto_ell_div_atTop :
    Filter.Tendsto (fun z : ℝ ↦ ell z / z) Filter.atTop (nhds 1) := by
  have hexp_neg : Filter.Tendsto (fun z : ℝ ↦ Real.exp (-2 * z)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun z : ℝ ↦ 2 * z) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop two_pos Filter.tendsto_id
    have h2 : Filter.Tendsto (fun z : ℝ ↦ -(2 * z)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp h1
    exact (Real.tendsto_exp_atBot.comp h2).congr fun z ↦ by
      dsimp only [Function.comp_def]
      congr 1
      ring
  have hlog_half : Filter.Tendsto (fun z : ℝ ↦ Real.log ((1 - Real.exp (-2 * z)) / 2))
      Filter.atTop (nhds (Real.log ((1 - 0) / 2))) := by
    have harg : Filter.Tendsto (fun z : ℝ ↦ (1 - Real.exp (-2 * z)) / 2)
        Filter.atTop (nhds ((1 - 0) / 2)) :=
      (tendsto_const_nhds.sub hexp_neg).div_const 2
    exact (Real.continuousAt_log (by norm_num)).tendsto.comp harg
  have hterm1 : Filter.Tendsto (fun z : ℝ ↦ Real.log ((1 - Real.exp (-2 * z)) / 2) * z⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using hlog_half.mul tendsto_inv_atTop_zero
  have htot : Filter.Tendsto
      (fun z : ℝ ↦ 1 + Real.log ((1 - Real.exp (-2 * z)) / 2) * z⁻¹ - Real.log z / z)
      Filter.atTop (nhds (1 + 0 - 0)) :=
    (tendsto_const_nhds.add hterm1).sub tendsto_log_div_atTop
  simp only [add_zero, sub_zero] at htot
  refine htot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with z hz
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hexp_lt : Real.exp (-2 * z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfac_pos : 0 < (1 - Real.exp (-2 * z)) / 2 := by linarith
  have hsinh_eq : Real.sinh z = Real.exp z * ((1 - Real.exp (-2 * z)) / 2) := by
    rw [Real.sinh_eq]
    have hm : Real.exp z * Real.exp (-2 * z) = Real.exp (-z) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hs_pos : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz_pos
  rw [ell, sinhc, ite_eq_right hz_pos.ne', Real.log_div hs_pos.ne' hz_pos.ne',
    hsinh_eq, Real.log_mul (Real.exp_pos z).ne' hfac_pos.ne', Real.log_exp]
  field_simp

private theorem tendsto_ell_scale_div_atTop {d : ℝ} (hd : 0 ≤ d) :
    Filter.Tendsto (fun w : ℝ ↦ ell (d * w) / w) Filter.atTop (nhds d) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp [ell_zero]
  · have hmul : Filter.Tendsto (fun w : ℝ ↦ d * w) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hd_pos Filter.tendsto_id
    have hcomp := tendsto_ell_div_atTop.comp hmul
    have hprod := tendsto_const_nhds (x := d).mul hcomp
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with w hw
    dsimp only [Function.comp_def]
    have hdne : d ≠ 0 := hd_pos.ne'
    have hwne : w ≠ 0 := hw.ne'
    field_simp

private theorem giniChi_exp_eq (u v w : ℝ) :
    giniChi u v (Real.exp w) =
      w * Real.exp (((u + v) / 2) * w) * sinhc ((|u - v| / 2) * w) := by
  let m : ℝ := (u + v) / 2
  let d : ℝ := |u - v| / 2
  have hsymm : giniChi u v (Real.exp w) = giniChi (m + d) (m - d) (Real.exp w) := by
    rcases le_total v u with hvu | huv
    · have hu_eq : m + d = u := by dsimp only [m, d]; rw [abs_of_nonneg (sub_nonneg.mpr hvu)]; ring
      have hv_eq : m - d = v := by dsimp only [m, d]; rw [abs_of_nonneg (sub_nonneg.mpr hvu)]; ring
      rw [hu_eq, hv_eq]
    · have hv_eq : m + d = v := by dsimp only [m, d]; rw [abs_of_nonpos (sub_nonpos.mpr huv)]; ring
      have hu_eq : m - d = u := by dsimp only [m, d]; rw [abs_of_nonpos (sub_nonpos.mpr huv)]; ring
      rw [hv_eq, hu_eq, giniChi_symm]
  rw [hsymm]
  change giniChi (m + d) (m - d) (Real.exp w) = w * Real.exp (m * w) * sinhc (d * w)
  by_cases hd0 : d = 0
  · rw [hd0, add_zero, sub_zero, zero_mul, giniChi_self, ← Real.exp_mul, Real.log_exp]
    simp [sinhc, mul_comm]
  · have hne : m + d ≠ m - d := by intro h; apply hd0; linarith
    rw [giniChi_of_ne hne]
    by_cases hw0 : w = 0
    · subst hw0; simp
    · have hdw : d * w ≠ 0 := mul_ne_zero hd0 hw0
      rw [sinhc, ite_eq_right hdw, ← Real.exp_mul, ← Real.exp_mul]
      have hnum : Real.exp (w * (m + d)) - Real.exp (w * (m - d)) =
          2 * Real.exp (m * w) * Real.sinh (d * w) := by
        rw [Real.sinh_eq]
        have h1 : w * (m + d) = m * w + d * w := by ring
        have h2 : w * (m - d) = m * w + -(d * w) := by ring
        rw [h1, h2, Real.exp_add, Real.exp_add]
        ring
      rw [hnum]
      have hsub : m + d - (m - d) = 2 * d := by ring
      rw [hsub]
      field_simp

private theorem giniChi_exp_pair_le_iff {r s p q v : ℝ} (hv : 0 < v) :
    (giniChi r s (Real.exp (-v)) ≤ giniChi p q (Real.exp (-v)) ∧
      giniChi r s (Real.exp v) ≤ giniChi p q (Real.exp v)) ↔
      |(ell ((|r - s| / 2) * v) - ell ((|p - q| / 2) * v)) / v| ≤
        (p + q) / 2 - (r + s) / 2 := by
  let m₁ : ℝ := (r + s) / 2
  let d₁ : ℝ := |r - s| / 2
  let m₂ : ℝ := (p + q) / 2
  let d₂ : ℝ := |p - q| / 2
  have hpos_iff :
      giniChi r s (Real.exp v) ≤ giniChi p q (Real.exp v) ↔
        (ell (d₁ * v) - ell (d₂ * v)) / v ≤ m₂ - m₁ := by
    rw [giniChi_exp_eq r s v, giniChi_exp_eq p q v]
    change v * Real.exp (m₁ * v) * sinhc (d₁ * v) ≤ v * Real.exp (m₂ * v) * sinhc (d₂ * v) ↔
      (ell (d₁ * v) - ell (d₂ * v)) / v ≤ m₂ - m₁
    have hmul_iff :
        v * Real.exp (m₁ * v) * sinhc (d₁ * v) ≤ v * Real.exp (m₂ * v) * sinhc (d₂ * v) ↔
          Real.exp (m₁ * v) * sinhc (d₁ * v) ≤ Real.exp (m₂ * v) * sinhc (d₂ * v) := by
      simp only [mul_assoc]
      exact mul_le_mul_iff_right₀ hv
    rw [hmul_iff]
    have hlhs_pos : 0 < Real.exp (m₁ * v) * sinhc (d₁ * v) :=
      mul_pos (Real.exp_pos _) (sinhc_pos _)
    have hrhs_pos : 0 < Real.exp (m₂ * v) * sinhc (d₂ * v) :=
      mul_pos (Real.exp_pos _) (sinhc_pos _)
    rw [← Real.log_le_log_iff hlhs_pos hrhs_pos,
      Real.log_mul (Real.exp_pos _).ne' (sinhc_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (sinhc_pos _).ne',
      Real.log_exp, Real.log_exp, ← ell, ← ell, div_le_iff₀ hv]
    constructor <;> intro h <;> linarith
  have hneg_iff :
      giniChi r s (Real.exp (-v)) ≤ giniChi p q (Real.exp (-v)) ↔
        -((ell (d₁ * v) - ell (d₂ * v)) / v) ≤ m₂ - m₁ := by
    rw [giniChi_exp_eq r s (-v), giniChi_exp_eq p q (-v)]
    change -v * Real.exp (m₁ * -v) * sinhc (d₁ * -v) ≤
        -v * Real.exp (m₂ * -v) * sinhc (d₂ * -v) ↔
      -((ell (d₁ * v) - ell (d₂ * v)) / v) ≤ m₂ - m₁
    have hsd1 : sinhc (d₁ * -v) = sinhc (d₁ * v) := by
      rw [mul_neg, sinhc_even]
    have hsd2 : sinhc (d₂ * -v) = sinhc (d₂ * v) := by
      rw [mul_neg, sinhc_even]
    rw [hsd1, hsd2]
    have hmul_iff :
        -v * Real.exp (m₁ * -v) * sinhc (d₁ * v) ≤ -v * Real.exp (m₂ * -v) * sinhc (d₂ * v) ↔
          Real.exp (m₂ * -v) * sinhc (d₂ * v) ≤ Real.exp (m₁ * -v) * sinhc (d₁ * v) := by
      constructor <;> intro h <;> nlinarith
    rw [hmul_iff]
    have hlhs_pos : 0 < Real.exp (m₂ * -v) * sinhc (d₂ * v) :=
      mul_pos (Real.exp_pos _) (sinhc_pos _)
    have hrhs_pos : 0 < Real.exp (m₁ * -v) * sinhc (d₁ * v) :=
      mul_pos (Real.exp_pos _) (sinhc_pos _)
    rw [← Real.log_le_log_iff hlhs_pos hrhs_pos,
      Real.log_mul (Real.exp_pos _).ne' (sinhc_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (sinhc_pos _).ne',
      Real.log_exp, Real.log_exp, ← ell, ← ell]
    have hmul_rhs :
        -((ell (d₁ * v) - ell (d₂ * v)) / v) ≤ m₂ - m₁ ↔
          -(ell (d₁ * v) - ell (d₂ * v)) ≤ (m₂ - m₁) * v := by
      rw [← neg_div, div_le_iff₀ hv]
    rw [hmul_rhs]
    constructor <;> intro h <;> linarith
  rw [hneg_iff, hpos_iff, abs_le]
  change (-((ell (d₁ * v) - ell (d₂ * v)) / v) ≤ m₂ - m₁ ∧
      (ell (d₁ * v) - ell (d₂ * v)) / v ≤ m₂ - m₁) ↔
    -(m₂ - m₁) ≤ (ell (d₁ * v) - ell (d₂ * v)) / v ∧
      (ell (d₁ * v) - ell (d₂ * v)) / v ≤ m₂ - m₁
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩

/-- Explicit characterization of $\Gamma_\infty(I)$ on a bounded-above positive interval $I$ with
$0 < \inf I < \sup I$: a parameter pair $((r, s), (p, q))$ belongs to $\Gamma_\infty(I)$ if and
only if $\chi_{r,s}(\inf I / \sup I) \le \chi_{p,q}(\inf I / \sup I)$ and
$\chi_{r,s}(\sup I / \inf I) \le \chi_{p,q}(\sup I / \inf I)$. -/
theorem giniCompSetInf_of_bddAbove_sInf_pos {I : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIint : I.OrdConnected) (hbdd : BddAbove I)
    (ha : 0 < sInf I) (hab : sInf I < sSup I) :
    giniCompSetInf I =
      { param | giniChi param.1.1 param.1.2 (sInf I / sSup I) ≤
            giniChi param.2.1 param.2.2 (sInf I / sSup I) ∧
          giniChi param.1.1 param.1.2 (sSup I / sInf I) ≤
            giniChi param.2.1 param.2.2 (sSup I / sInf I) } := by
  let a : ℝ := sInf I
  let b : ℝ := sSup I
  have hb : 0 < b := lt_trans ha hab
  have hIne : I.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at ha
  have hIcc_eq : ∀ {n : ℕ}, 1 ≤ n → giniCompSet n I = giniCompSet n (Set.Icc a b) :=
    fun hn ↦ giniCompSet_eq_Icc_of_bddAbove_sInf_pos hIpos hIint hbdd ha hab.le hn
  ext ⟨⟨r, s⟩, ⟨p, q⟩⟩
  rw [mem_giniCompSetInf_iff]
  change (∀ n : ℕ, 1 ≤ n → ((r, s), (p, q)) ∈ giniCompSet n I) ↔
    giniChi r s (a / b) ≤ giniChi p q (a / b) ∧ giniChi r s (b / a) ≤ giniChi p q (b / a)
  constructor
  · intro hall
    have hall_Icc : ∀ k : ℕ, ((r, s), (p, q)) ∈ giniCompSet (k + 2) (Set.Icc a b) := by
      intro k
      rw [← hIcc_eq (by omega)]
      exact hall (k + 2) (by omega)
    have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
    have hb_mem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
    constructor
    · refine giniChi_div_le_of_forall_giniMean_le ha hb fun k ↦ ?_
      exact mem_giniCompSet_iff.mp (hall_Icc k) _ fun i ↦
        Fin.cases ha_mem (fun _ ↦ hb_mem) i
    · refine giniChi_div_le_of_forall_giniMean_le hb ha fun k ↦ ?_
      exact mem_giniCompSet_iff.mp (hall_Icc k) _ fun i ↦
        Fin.cases hb_mem (fun _ ↦ ha_mem) i
  · rintro ⟨hab_chi, hba_chi⟩
    let W : ℝ := Real.log (b / a)
    have hba_gt1 : 1 < b / a := (one_lt_div ha).mpr hab
    have hW_pos : 0 < W := Real.log_pos hba_gt1
    have hexp_W : Real.exp W = b / a := Real.exp_log (div_pos hb ha)
    have hexp_negW : Real.exp (-W) = a / b := by
      rw [Real.exp_neg, hexp_W, inv_div]
    have hW_bound :
        |(ell ((|r - s| / 2) * W) - ell ((|p - q| / 2) * W)) / W| ≤
          (p + q) / 2 - (r + s) / 2 := by
      refine (giniChi_exp_pair_le_iff hW_pos).mp ?_
      rw [hexp_negW, hexp_W]
      exact ⟨hab_chi, hba_chi⟩
    have hpointwise : ∀ u ∈ Set.Icc (a / b) (b / a), giniChi r s u ≤ giniChi p q u := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (div_pos ha hb) hu.1
      let w : ℝ := Real.log u
      have hu_exp : Real.exp w = u := Real.exp_log hu_pos
      rw [← hu_exp]
      rcases lt_trichotomy w 0 with hw_neg | hw0 | hw_pos
      · let v : ℝ := -w
        have hv_pos : 0 < v := neg_pos.mpr hw_neg
        have hv_le_W : v ≤ W := by
          have hlog_ge : -W ≤ w := by
            have h := Real.log_le_log (div_pos ha hb) hu.1
            rwa [← hexp_negW, Real.log_exp] at h
          dsimp only [v]
          linarith
        have hv_bound :
            |(ell ((|r - s| / 2) * v) - ell ((|p - q| / 2) * v)) / v| ≤
              (p + q) / 2 - (r + s) / 2 :=
          (monotoneOn_abs_ell_diff_div (by positivity) (by positivity)
            hv_pos hW_pos hv_le_W).trans hW_bound
        have hpair := (giniChi_exp_pair_le_iff hv_pos).mpr hv_bound
        have heq_w : -v = w := neg_neg w
        simpa [heq_w] using hpair.1
      · rw [hw0, Real.exp_zero, giniChi_one, giniChi_one]
      · have hw_le_W : w ≤ W := by
          have h := Real.log_le_log hu_pos hu.2
          rwa [← hexp_W, Real.log_exp] at h
        have hw_bound :
            |(ell ((|r - s| / 2) * w) - ell ((|p - q| / 2) * w)) / w| ≤
              (p + q) / 2 - (r + s) / 2 :=
          (monotoneOn_abs_ell_diff_div (by positivity) (by positivity)
            hw_pos hW_pos hw_le_W).trans hW_bound
        exact ((giniChi_exp_pair_le_iff hw_pos).mpr hw_bound).2
    intro n hn
    rw [mem_giniCompSet_iff_forall_sum_giniChi_nonneg hIpos hIne hIint hn r s p q]
    intro u hu hsum0 hspread
    rw [sInf_mul_inv_eq_div hIpos hIne hbdd] at hspread
    have hdiv1 : (∑ i, giniChi r s (u i / 1)) = ∑ i, giniChi r s (u i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [div_one]
    have hmean1 : 1 = giniMean n r s u := by
      rw [eq_giniMean_iff_sum_giniChi_eq_zero hn zero_lt_one hu, hdiv1]
      exact hsum0.symm
    have hinf_le1 : sInf (Set.range u) ≤ 1 := hmean1.symm ▸ sInf_range_le_giniMean hn hu
    have h1_le_sup : 1 ≤ sSup (Set.range u) := hmean1 ▸ giniMean_le_sSup_range hn hu
    have hfin : (Set.range u).Finite := Set.finite_range u
    have hab_pos : 0 < a / b := div_pos ha hb
    have hu_mem : ∀ i, u i ∈ Set.Icc (a / b) (b / a) := by
      intro i
      have hui_ge : sInf (Set.range u) ≤ u i := csInf_le hfin.bddBelow ⟨i, rfl⟩
      have hui_le : u i ≤ sSup (Set.range u) := le_csSup hfin.bddAbove ⟨i, rfl⟩
      constructor
      · calc a / b = 1 * (a / b) := (one_mul _).symm
          _ ≤ sSup (Set.range u) * (a / b) := mul_le_mul_of_nonneg_right h1_le_sup hab_pos.le
          _ ≤ sInf (Set.range u) := hspread
          _ ≤ u i := hui_ge
      · have hsup_mul : sSup (Set.range u) * (a / b) ≤ 1 := hspread.trans hinf_le1
        have hsup_le : sSup (Set.range u) ≤ b / a := by
          have h1 : sSup (Set.range u) ≤ 1 / (a / b) := (le_div_iff₀ hab_pos).mpr hsup_mul
          rwa [one_div_div] at h1
        exact hui_le.trans hsup_le
    rw [← hsum0]
    exact Finset.sum_le_sum fun i _ ↦ hpointwise (u i) (hu_mem i)

/-- Explicit characterization of $\Gamma_\infty(I)$ on a nonempty order-connected positive interval
$I \subseteq (0, \infty)$ satisfying $\inf I = 0$ or $\sup I = \infty$: a parameter pair
$((r, s), (p, q))$ belongs to $\Gamma_\infty(I)$ if and only if $\min(r, s) \le \min(p, q)$ and
$\max(r, s) \le \max(p, q)$. -/
theorem giniCompSetInf_of_sInf_eq_zero_or_not_bddAbove {I : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty) (hIint : I.OrdConnected)
    (hunb : sInf I = 0 ∨ ¬ BddAbove I) :
    giniCompSetInf I =
      { param | min param.1.1 param.1.2 ≤ min param.2.1 param.2.2 ∧
          max param.1.1 param.1.2 ≤ max param.2.1 param.2.2 } := by
  have h0 : sInf (I * I⁻¹) = 0 := (sInf_mul_inv_eq_zero_iff hIpos hIne).mpr hunb
  ext ⟨⟨r, s⟩, ⟨p, q⟩⟩
  rw [mem_giniCompSetInf_iff]
  change (∀ n : ℕ, 1 ≤ n → ((r, s), (p, q)) ∈ giniCompSet n I) ↔
    min r s ≤ min p q ∧ max r s ≤ max p q
  constructor
  · intro hall
    have hall_Ioi : ∀ k : ℕ, ((r, s), (p, q)) ∈ giniCompSet (k + 2) (Set.Ioi 0) := by
      intro k
      rw [← giniCompSet_eq_Ioi_of_sInf_mul_inv_eq_zero hIpos hIne hIint (by omega) h0]
      exact hall (k + 2) (by omega)
    let m₁ : ℝ := (r + s) / 2
    let d₁ : ℝ := |r - s| / 2
    let m₂ : ℝ := (p + q) / 2
    let d₂ : ℝ := |p - q| / 2
    have hbound : ∀ W > 0, |(ell (d₁ * W) - ell (d₂ * W)) / W| ≤ m₂ - m₁ := by
      intro W hW
      refine (giniChi_exp_pair_le_iff hW).mp ?_
      have h1_mem : (1 : ℝ) ∈ Set.Ioi 0 := zero_lt_one
      have hexp_pos_mem : Real.exp W ∈ Set.Ioi 0 := Real.exp_pos W
      have hexp_neg_mem : Real.exp (-W) ∈ Set.Ioi 0 := Real.exp_pos (-W)
      constructor
      · simpa [div_one] using giniChi_div_le_of_forall_giniMean_le hexp_neg_mem h1_mem fun k ↦
          mem_giniCompSet_iff.mp (hall_Ioi k) _ fun i ↦
            Fin.cases hexp_neg_mem (fun _ ↦ h1_mem) i
      · simpa [div_one] using giniChi_div_le_of_forall_giniMean_le hexp_pos_mem h1_mem fun k ↦
          mem_giniCompSet_iff.mp (hall_Ioi k) _ fun i ↦
            Fin.cases hexp_pos_mem (fun _ ↦ h1_mem) i
    have hlim : Filter.Tendsto (fun W : ℝ ↦ |(ell (d₁ * W) - ell (d₂ * W)) / W|)
        Filter.atTop (nhds |d₁ - d₂|) := by
      have h1 := tendsto_ell_scale_div_atTop (d := d₁) (by positivity)
      have h2 := tendsto_ell_scale_div_atTop (d := d₂) (by positivity)
      have hsub : Filter.Tendsto (fun W : ℝ ↦ (ell (d₁ * W) - ell (d₂ * W)) / W)
          Filter.atTop (nhds (d₁ - d₂)) :=
        (h1.sub h2).congr fun W ↦ (sub_div _ _ _).symm
      exact continuous_abs.continuousAt.tendsto.comp hsub
    have habs_le : |d₁ - d₂| ≤ m₂ - m₁ :=
      le_of_tendsto hlim (Filter.eventually_gt_atTop 0 |>.mono fun W hW ↦ hbound W hW)
    rw [abs_le] at habs_le
    have hmin1 : min r s = m₁ - d₁ := by
      dsimp only [m₁, d₁]
      rcases le_total r s with hrs | hsr
      · rw [min_eq_left hrs, abs_of_nonpos (sub_nonpos.mpr hrs)]; ring
      · rw [min_eq_right hsr, abs_of_nonneg (sub_nonneg.mpr hsr)]; ring
    have hmax1 : max r s = m₁ + d₁ := by
      dsimp only [m₁, d₁]
      rcases le_total r s with hrs | hsr
      · rw [max_eq_right hrs, abs_of_nonpos (sub_nonpos.mpr hrs)]; ring
      · rw [max_eq_left hsr, abs_of_nonneg (sub_nonneg.mpr hsr)]; ring
    have hmin2 : min p q = m₂ - d₂ := by
      dsimp only [m₂, d₂]
      rcases le_total p q with hpq | hqp
      · rw [min_eq_left hpq, abs_of_nonpos (sub_nonpos.mpr hpq)]; ring
      · rw [min_eq_right hqp, abs_of_nonneg (sub_nonneg.mpr hqp)]; ring
    have hmax2 : max p q = m₂ + d₂ := by
      dsimp only [m₂, d₂]
      rcases le_total p q with hpq | hqp
      · rw [max_eq_right hpq, abs_of_nonpos (sub_nonpos.mpr hpq)]; ring
      · rw [max_eq_left hqp, abs_of_nonneg (sub_nonneg.mpr hqp)]; ring
    rw [hmin1, hmin2, hmax1, hmax2]
    exact ⟨by linarith [habs_le.2], by linarith [habs_le.1]⟩
  · rintro ⟨hmin, hmax⟩ n hn
    rw [mem_giniCompSet_iff]
    intro x hx
    have hx_pos : ∀ i, 0 < x i := fun i ↦ hIpos (hx i)
    have hrs_eq : giniMean n r s x = giniMean n (min r s) (max r s) x := by
      rcases le_total r s with hrs | hsr
      · rw [min_eq_left hrs, max_eq_right hrs]
      · rw [min_eq_right hsr, max_eq_left hsr, giniMean_symm_params hn hx_pos]
    have hpq_eq : giniMean n p q x = giniMean n (min p q) (max p q) x := by
      rcases le_total p q with hpq | hqp
      · rw [min_eq_left hpq, max_eq_right hpq]
      · rw [min_eq_right hqp, max_eq_left hqp, giniMean_symm_params hn hx_pos]
    rw [hrs_eq, hpq_eq]
    exact giniMean_mono_params hn hmin hmax hx_pos

end Papers.arxiv_2408_07658
