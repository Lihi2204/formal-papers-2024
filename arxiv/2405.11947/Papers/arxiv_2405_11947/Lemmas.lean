module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub Aliyev, "The extremal values of the
   ratio of differences of power mean, arithmetic mean, and geometric mean", arXiv:2405.11947,
   https://arxiv.org/abs/2405.11947, DOI: https://doi.org/10.1007/s00009-025-02937-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
public import Papers.arxiv_2405_11947.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Monoid

/-!
# Preparatory Lemmas (2.1, Eq. (1), and 2.3) for `arXiv:2405.11947`

Formalizes Section 2's diagonal limit (Lemma 2.1 and Equation (1)) and the Hardy–Littlewood–Pólya
quotient monotonicity trichotomy (Lemma 2.3) for
*The extremal values of the ratio of differences of power mean, arithmetic mean, and geometric mean*
(`arXiv:2405.11947`, `impan-article-2020Train.tex`).
Lemma 2.2 (three-variable power-sum optimization) lives in
`Papers/arxiv_2405_11947/ThreeVarOpt.lean`, and Lemma 2.4 (Anderson–Vamanamurthy–Vuorinen monotone
L'Hôpital rule) is supplied directly by `PaperLib.Analysis.MonotoneRatio.LHopital`.

## Main declarations

- `Papers.arxiv_2405_11947.neBot_nhdsWithin_nondiag`: non-triviality of the off-diagonal
  neighborhood filter for `1 < n`.
- `Papers.arxiv_2405_11947.tendsto_powerMean_sub_div` (Lemma 2.1): diagonal limit
  `(P_α - P_β) / (P_γ - P_δ) → (α - β) / (γ - δ)` for all `α, β, γ, δ : ℝ` (`γ ≠ δ`).
- `Papers.arxiv_2405_11947.tendsto_geom_sub_arith_div_power_sub_arith` (Equation (1)):
  specialization `(G_n - A_n) / (P_{1/r} - A_n) → r / (r - 1)`.
- `Papers.arxiv_2405_11947.quotient_trichotomy_pos`,
  `Papers.arxiv_2405_11947.quotient_trichotomy_neg`,
  `Papers.arxiv_2405_11947.quotient_trichotomy_of_deriv_div_strictAnti_pos`,
  `Papers.arxiv_2405_11947.quotient_trichotomy_of_deriv_div_strictAnti_neg`:
  Hardy–Littlewood–Pólya quotient monotonicity trichotomies (Lemma 2.3).

## Source correspondence

- `impan-article-2020Train.tex`, Section 2, Lemma 2.1 (lines
  161–199), Equation (1) (lines 201–204), Lemma 2.3 (lines 247–253), and Lemma 2.4 (lines
  255–260).

## Formalization Notes

None.
-/

public section

open Filter Finset PaperLib Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2405_11947

/-! ### 1. Second-order 1D Taylor asymptotics, Lemma 2.1, and Equation (1) -/

private lemma continuous_sum_fin {n : ℕ} {g : Fin n → (Fin n → ℝ) → ℝ}
    (hg : ∀ i, Continuous (g i)) : Continuous (fun y ↦ ∑ i : Fin n, g i y) := by
  classical
  have : ∀ s : Finset (Fin n), Continuous (fun y ↦ ∑ i ∈ s, g i y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a).add ih
  exact this Finset.univ

private lemma taylor2_isLittleO {f f' : ℝ → ℝ} {d₂ r : ℝ} (hr : 0 < r)
    (hf : ∀ y ∈ Metric.ball (1 : ℝ) r, HasDerivAt f (f' y) y)
    (hf' : HasDerivAt f' d₂ 1) :
    (fun t : ℝ ↦ f (1 + t) - (f 1 + f' 1 * t + (d₂ / 2) * t ^ 2)) =o[𝓝 0]
      (fun t ↦ t ^ 2) := by
  let φ : ℝ → ℝ := fun t ↦ f (1 + t) - (f 1 + f' 1 * t + (d₂ / 2) * t ^ 2)
  let φ' : ℝ → ℝ := fun t ↦ f' (1 + t) - f' 1 - d₂ * t
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_deriv : ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht1 : 1 + t ∈ Metric.ball (1 : ℝ) r := by
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hadd : HasDerivAt (fun s : ℝ ↦ 1 + s) (1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (1 + s)) (f' (1 + t)) t := by
      have hc : HasDerivAt (fun s : ℝ ↦ f (1 + s)) (f' (1 + t) * 1) t :=
        (hf (1 + t) ht1).comp t hadd
      simpa only [mul_one] using hc
    have hlin : HasDerivAt (fun s : ℝ ↦ f 1 + f' 1 * s + (d₂ / 2) * s ^ 2)
        (f' 1 + d₂ * t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ f 1 + f' 1 * s) (f' 1) t := by
        simpa using ((hasDerivAt_id t).const_mul (f' 1)).const_add (f 1)
      have h2 : HasDerivAt (fun s : ℝ ↦ (d₂ / 2) * s ^ 2) (d₂ * t) t := by
        refine (((hasDerivAt_pow 2 t).const_mul (d₂ / 2)).congr_deriv ?_)
        simp
        ring
      exact h1.add h2
    refine (hcomp.sub hlin).congr_deriv ?_
    simp [φ']
    ring
  have h_little : φ' =o[𝓝 0] id := by
    have htend : Tendsto (fun s : ℝ ↦ 1 + s) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) :=
      (continuous_const.add continuous_id).continuousAt.tendsto.mono_right (by norm_num)
    have hcomp := hf'.isLittleO.comp_tendsto htend
    refine hcomp.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ ?_)
    · simp [φ']
      ring
    · simp
  rw [Asymptotics.isLittleO_iff] at h_little ⊢
  intro c hc
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (h_little hc)
  refine Metric.eventually_nhds_iff.mpr ⟨min r δ₁, lt_min hr hδ₁, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  have htr : |t| < r := lt_of_lt_of_le ht (min_le_left _ _)
  have htδ : |t| < δ₁ := lt_of_lt_of_le ht (min_le_right _ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq]
  change |φ t| ≤ c * t ^ 2
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hsub : Set.Icc t 0 ⊆ Metric.ball (0 : ℝ) r := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hneg_lt : -r < t := by linarith [abs_lt.mp htr]
      exact ⟨lt_of_lt_of_le hneg_lt hs.1, hs.2.trans_lt hr⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' ht_neg
      (fun s hs ↦ (hφ_deriv s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hφ_deriv s (hsub (Set.Ioo_subset_Icc_self hs)))
    have hξ_ball : dist ξ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hξ.2]
      calc -ξ < -t := neg_lt_neg hξ.1
        _ = |t| := (abs_of_neg ht_neg).symm
        _ < δ₁ := htδ
    have hbound := hball₁ hξ_ball
    rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs] at hbound
    have hφt : φ t = φ' ξ * t := by
      rw [hslope, hφ0, zero_sub, zero_sub]
      field_simp [ht_neg.ne]
    rw [hφt, abs_mul]
    have hξ_le : |ξ| ≤ |t| := by
      rw [abs_of_neg hξ.2, abs_of_neg ht_neg]
      exact neg_le_neg hξ.1.le
    calc |φ' ξ| * |t| ≤ (c * |ξ|) * |t| := mul_le_mul_of_nonneg_right hbound (abs_nonneg t)
      _ ≤ (c * |t|) * |t| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le hc.le) (abs_nonneg t)
      _ = c * t ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring
  · simp [φ]
  · have hsub : Set.Icc 0 t ⊆ Metric.ball (0 : ℝ) r := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (by rw [← abs_of_pos ht_pos]; exact htr)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' ht_pos
      (fun s hs ↦ (hφ_deriv s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hφ_deriv s (hsub (Set.Ioo_subset_Icc_self hs)))
    have hξ_ball : dist ξ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
      exact hξ.2.trans (by rw [← abs_of_pos ht_pos]; exact htδ)
    have hbound := hball₁ hξ_ball
    rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs] at hbound
    have hφt : φ t = φ' ξ * t := by
      rw [hslope, hφ0, sub_zero, sub_zero]
      field_simp [ht_pos.ne']
    rw [hφt, abs_mul]
    have hξ_le : |ξ| ≤ |t| := by
      rw [abs_of_pos hξ.1, abs_of_pos ht_pos]
      exact hξ.2.le
    calc |φ' ξ| * |t| ≤ (c * |ξ|) * |t| := mul_le_mul_of_nonneg_right hbound (abs_nonneg t)
      _ ≤ (c * |t|) * |t| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le hc.le) (abs_nonneg t)
      _ = c * t ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring

private lemma log_one_add_taylor2 :
    (fun t : ℝ ↦ Real.log (1 + t) - (t - t ^ 2 / 2)) =o[𝓝 0] (fun t ↦ t ^ 2) := by
  have h := taylor2_isLittleO (f := Real.log) (f' := Inv.inv) (d₂ := -1) (r := 1 / 2)
    (by norm_num)
    (fun y hy ↦ Real.hasDerivAt_log (by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      linarith [abs_lt.mp hy]))
    (by simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0))
  refine h.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [Real.log_one, inv_one, one_mul, zero_add]
  ring

private lemma rpow_one_add_taylor2 (a : ℝ) :
    (fun t : ℝ ↦ (1 + t) ^ a - (1 + a * t + a * (a - 1) / 2 * t ^ 2)) =o[𝓝 0]
      (fun t ↦ t ^ 2) := by
  have h := taylor2_isLittleO (f := fun u : ℝ ↦ u ^ a) (f' := fun u : ℝ ↦ a * u ^ (a - 1))
    (d₂ := a * (a - 1)) (r := 1 / 2)
    (by norm_num)
    (fun y hy ↦ Real.hasDerivAt_rpow_const (Or.inl (by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      linarith [abs_lt.mp hy])))
    (by
      simpa using (Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl one_ne_zero)).const_mul a)
  refine h.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [Real.one_rpow, mul_one]

private lemma sum_isLittleO_sqSum {n : ℕ} {g : ℝ → ℝ} (hg : g =o[𝓝 0] fun t ↦ t ^ 2) :
    (fun ε : Fin n → ℝ ↦ ∑ i : Fin n, g (ε i)) =o[𝓝 0] (fun ε ↦ ∑ i : Fin n, ε i ^ 2) := by
  classical
  have hterm : ∀ i : Fin n,
      (fun ε : Fin n → ℝ ↦ g (ε i)) =o[𝓝 0] (fun ε ↦ ∑ j : Fin n, ε j ^ 2) := by
    intro i
    have htend : Tendsto (fun ε : Fin n → ℝ ↦ ε i) (𝓝 0) (𝓝 0) :=
      (continuous_apply i).continuousAt.tendsto.mono_right (by simp)
    have hcomp : (fun ε : Fin n → ℝ ↦ g (ε i)) =o[𝓝 0] (fun ε : Fin n → ℝ ↦ ε i ^ 2) :=
      hg.comp_tendsto htend
    refine hcomp.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun ε ↦ ?_⟩)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (ε i)),
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg (ε j))]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (ε j)) (Finset.mem_univ i)
  have hsubset : ∀ s : Finset (Fin n),
      (fun ε : Fin n → ℝ ↦ ∑ i ∈ s, g (ε i)) =o[𝓝 0] (fun ε ↦ ∑ j : Fin n, ε j ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsubset Finset.univ

private lemma powerMean_one_add_isLittleO (a : ℝ) {n : ℕ} (hn : 0 < n) :
    (fun ε : Fin n → ℝ ↦
      Real.powerMean (a : EReal) hn (fun i ↦ 1 + ε i) - 1 -
        ((a - 1) / (2 * (n : ℝ))) * ∑ i : Fin n, ε i ^ 2) =o[
          𝓝[{ε : Fin n → ℝ | ∑ i : Fin n, ε i = 0}] 0]
      (fun ε : Fin n → ℝ ↦ ∑ i : Fin n, ε i ^ 2) := by
  let S : Set (Fin n → ℝ) := {ε | ∑ i : Fin n, ε i = 0}
  let sqSum : (Fin n → ℝ) → ℝ := fun ε ↦ ∑ i : Fin n, ε i ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_tendsto : Tendsto sqSum (𝓝[S] 0) (𝓝 0) := by
    have hcont : Continuous sqSum := continuous_sum_fin fun i ↦ (continuous_apply i).pow 2
    have h0 : sqSum 0 = 0 := by simp [sqSum]
    exact (h0 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hpos_ev : ∀ᶠ ε : Fin n → ℝ in 𝓝[S] 0, ∀ i : Fin n, 0 < 1 + ε i := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : Fin n → ℝ) one_pos)] with ε hε i
    have hni : |ε i| < 1 := by
      have hi := norm_le_pi_norm ε i
      rw [Metric.mem_ball, dist_zero_right] at hε
      exact (Real.norm_eq_abs _ ▸ hi).trans_lt hε
    linarith [abs_lt.mp hni]
  rcases eq_or_ne a 0 with rfl | ha0
  · let u : (Fin n → ℝ) → ℝ := fun ε ↦ (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + ε i)
    have hu_rem : (fun ε ↦ u ε - (-1 / (2 * (n : ℝ))) * sqSum ε) =o[𝓝[S] 0] sqSum := by
      have hsum_o := (sum_isLittleO_sqSum (n := n) log_one_add_taylor2).mono
        (nhdsWithin_le_nhds (s := S))
      have hscale := hsum_o.const_mul_left (1 / (n : ℝ))
      refine hscale.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε ↦ ?_))
        (Eventually.of_forall fun _ ↦ rfl)
      have hsum0 : ∑ i : Fin n, ε i = 0 := hε
      simp only [u, sqSum, Finset.sum_sub_distrib, hsum0, zero_sub, ← Finset.sum_div]
      ring
    have hu_bigO : u =O[𝓝[S] 0] sqSum := by
      have h1 : (fun ε ↦ (-1 / (2 * (n : ℝ))) * sqSum ε) =O[𝓝[S] 0] sqSum :=
        (Asymptotics.isBigO_refl sqSum _).const_mul_left _
      simpa using hu_rem.isBigO.add h1
    have hu_tendsto : Tendsto u (𝓝[S] 0) (𝓝 0) := by
      obtain ⟨C, hC⟩ := hu_bigO.bound
      have hlim : Tendsto (fun ε ↦ C * ‖sqSum ε‖) (𝓝[S] 0) (𝓝 0) := by
        simpa using (hsq_tendsto.norm.const_mul C)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
        norm_nonneg _) hC hlim)
    have hexp_o : (fun t : ℝ ↦ Real.exp t - (1 + t)) =o[𝓝 0] id := by
      refine (Real.hasDerivAt_exp 0).isLittleO.congr' ?_ (Eventually.of_forall fun t ↦ by simp)
      filter_upwards with t
      simp only [Real.exp_zero, smul_eq_mul, mul_one]
      ring
    have hexp_comp : (fun ε ↦ Real.exp (u ε) - (1 + u ε)) =o[𝓝[S] 0] sqSum :=
      (hexp_o.comp_tendsto hu_tendsto).trans_isBigO hu_bigO
    have htot := hexp_comp.add hu_rem
    refine htot.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hpos_ev] with ε hε
    have hp0 : Real.powerMean ((0 : ℝ) : EReal) hn (fun i ↦ 1 + ε i) = Real.exp (u ε) := by
      rw [EReal.coe_zero, ← Real.exp_log (Real.powerMean_pos 0 hn hε),
        Real.log_powerMean_zero hn hε]
    rw [hp0]
    ring
  · let u : (Fin n → ℝ) → ℝ := fun ε ↦ (1 / (n : ℝ)) * ∑ i : Fin n, ((1 + ε i) ^ a - 1)
    have hu_rem : (fun ε ↦ u ε - (a * (a - 1) / (2 * (n : ℝ))) * sqSum ε) =o[𝓝[S] 0] sqSum := by
      have hsum_o := (sum_isLittleO_sqSum (n := n) (rpow_one_add_taylor2 a)).mono
        (nhdsWithin_le_nhds (s := S))
      have hscale := hsum_o.const_mul_left (1 / (n : ℝ))
      refine hscale.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε ↦ ?_))
        (Eventually.of_forall fun _ ↦ rfl)
      have hsum0 : ∑ i : Fin n, ε i = 0 := hε
      have hcard : ∑ _i : Fin n, (1 : ℝ) = n := by simp
      simp only [u, sqSum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hcard, ← Finset.mul_sum,
        hsum0, mul_zero, add_zero]
      ring
    have hu_bigO : u =O[𝓝[S] 0] sqSum := by
      have h1 : (fun ε ↦ (a * (a - 1) / (2 * (n : ℝ))) * sqSum ε) =O[𝓝[S] 0] sqSum :=
        (Asymptotics.isBigO_refl sqSum _).const_mul_left _
      simpa using hu_rem.isBigO.add h1
    have hu_tendsto : Tendsto u (𝓝[S] 0) (𝓝 0) := by
      obtain ⟨C, hC⟩ := hu_bigO.bound
      have hlim : Tendsto (fun ε ↦ C * ‖sqSum ε‖) (𝓝[S] 0) (𝓝 0) := by
        simpa using (hsq_tendsto.norm.const_mul C)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
        norm_nonneg _) hC hlim)
    have hrpow_o : (fun t : ℝ ↦ (1 + t) ^ (1 / a) - (1 + (1 / a) * t)) =o[𝓝 0] id := by
      have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) (1 : ℝ) (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
      have hd : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (1 / a)) (1 / a) (0 : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (1 / a))
            ((1 / a * (1 + (0 : ℝ)) ^ (1 / a - 1)) * 1) (0 : ℝ) :=
          (Real.hasDerivAt_rpow_const (p := 1 / a) (Or.inl (by norm_num))).comp (0 : ℝ) hadd
        simpa using h1
      refine hd.isLittleO.congr' ?_ (Eventually.of_forall fun t ↦ by simp)
      filter_upwards with t
      simp only [add_zero, Real.one_rpow, smul_eq_mul]
      ring
    have hrpow_comp : (fun ε ↦ (1 + u ε) ^ (1 / a) - (1 + (1 / a) * u ε)) =o[𝓝[S] 0] sqSum :=
      (hrpow_o.comp_tendsto hu_tendsto).trans_isBigO hu_bigO
    have htot := hrpow_comp.add (hu_rem.const_mul_left (1 / a))
    refine htot.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hpos_ev] with ε hε
    have h1u : 1 + u ε = (1 / (n : ℝ)) * ∑ i : Fin n, (1 + ε i) ^ a := by
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one, mul_sub]
      field_simp [hn_pos.ne']
      ring
    rw [Real.powerMean_coe_of_pos ha0 hn hε, ← h1u]
    have hcoeff : (1 / a) * (a * (a - 1) / (2 * (n : ℝ))) = (a - 1) / (2 * (n : ℝ)) := by
      field_simp [ha0]
    rw [← hcoeff]
    ring

private lemma tendsto_powerMean_sub_div_sqSum (α β : ℝ) {n : ℕ} (hn : 1 < n) {x : ℝ}
    (hx : 0 < x) :
    Tendsto (fun y : Fin n → ℝ ↦
        (Real.powerMean (α : EReal) (Nat.zero_lt_of_lt hn) y -
            Real.powerMean (β : EReal) (Nat.zero_lt_of_lt hn) y) /
          (arithMean (Nat.zero_lt_of_lt hn) y *
            ∑ i : Fin n, (y i / arithMean (Nat.zero_lt_of_lt hn) y - 1) ^ 2))
      (𝓝[{y : Fin n → ℝ | ∃ i j, y i ≠ y j}] (fun _ ↦ x))
      (𝓝 ((α - β) / (2 * (n : ℝ)))) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let F := 𝓝[{y : Fin n → ℝ | ∃ i j, y i ≠ y j}] (fun _ ↦ x)
  let A : (Fin n → ℝ) → ℝ := fun y ↦ arithMean hn_pos y
  let ε : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ y i / A y - 1
  let S : Set (Fin n → ℝ) := {e | ∑ i : Fin n, e i = 0}
  let sqSum : (Fin n → ℝ) → ℝ := fun e ↦ ∑ i : Fin n, e i ^ 2
  have hA_cont : Continuous A := by
    simp only [A, funext (arithMean_eq_sum_div hn_pos)]
    exact (continuous_sum_fin fun i ↦ continuous_apply i).div_const _
  have hA_at : A (fun _ ↦ x) = x := by
    dsimp only [A]
    rw [arithMean_apply, Real.powerMean_const _ hn_pos hx.le]
  have hA_tendsto : Tendsto A F (𝓝 x) :=
    (hA_at ▸ hA_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hA_pos_ev : ∀ᶠ y in F, 0 < A y := hA_tendsto.eventually (Ioi_mem_nhds hx)
  have hε_sum_ev : ∀ᶠ y in F, ε y ∈ S := by
    filter_upwards [hA_pos_ev] with y hAy
    change ∑ i : Fin n, (y i / A y - 1) = 0
    have hsumA : ∑ i : Fin n, y i = (n : ℝ) * A y := by
      have h := arithMean_eq_sum_div hn_pos y
      change A y = (∑ i : Fin n, y i) / (n : ℝ) at h
      field_simp [hn_real.ne'] at h ⊢
      linarith
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsumA, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp [hAy.ne']
    ring
  have hε_tendsto : Tendsto ε F (𝓝[S] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ hε_sum_ev
    rw [tendsto_pi_nhds]
    intro i
    have hlim : Tendsto (fun y ↦ y i / A y - 1) F (𝓝 (x / x - 1)) :=
      (((continuous_apply i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div
        hA_tendsto hx.ne').sub_const 1
    simpa [div_self hx.ne'] using hlim
  have hsq_pos_ev : ∀ᶠ y in F, 0 < sqSum (ε y) := by
    refine (hA_pos_ev.and eventually_mem_nhdsWithin).mono fun y ⟨hAy, hy_ne⟩ ↦ ?_
    rcases hy_ne with ⟨i, j, hij⟩
    have hne : ε y i ≠ ε y j := by
      intro heq
      apply hij
      have h1 : ε y i + 1 = ε y j + 1 := congrArg (· + 1) heq
      simp only [ε, sub_add_cancel] at h1
      exact (div_left_inj₀ hAy.ne').mp h1
    have hnonzero : ∃ k, ε y k ≠ 0 := by
      by_cases hi : ε y i = 0
      · exact ⟨j, fun hj ↦ hne (hi.trans hj.symm)⟩
      · exact ⟨i, hi⟩
    obtain ⟨k, hk⟩ := hnonzero
    exact Finset.sum_pos' (fun m _ ↦ sq_nonneg (ε y m))
      ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩
  have h1ε_nonneg_ev : ∀ᶠ y in F, ∀ i : Fin n, 0 ≤ 1 + ε y i := by
    refine (hA_pos_ev.and (eventually_all.mpr fun i ↦
      ((continuous_apply i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Ioi_mem_nhds hx))).mono fun y ⟨hAy, hy_pos⟩ i ↦ ?_
    have h_eq : 1 + ε y i = y i / A y := by simp [ε]
    rw [h_eq]
    exact div_nonneg (hy_pos i).le hAy.le
  have hdiff_o :=
    ((powerMean_one_add_isLittleO α hn_pos).sub (powerMean_one_add_isLittleO β hn_pos)).comp_tendsto
      hε_tendsto
  have hdiv_zero :
      Tendsto (fun y : Fin n → ℝ ↦
          ((Real.powerMean (α : EReal) hn_pos (fun i ↦ 1 + ε y i) -
              Real.powerMean (β : EReal) hn_pos (fun i ↦ 1 + ε y i)) -
            ((α - β) / (2 * (n : ℝ))) * sqSum (ε y)) / sqSum (ε y))
        F (𝓝 0) := by
    rw [Asymptotics.isLittleO_iff] at hdiff_o
    rw [Metric.tendsto_nhds]
    intro c hc
    filter_upwards [hdiff_o (half_pos hc), hsq_pos_ev] with y hy hsq
    have h_eq : (Real.powerMean (α : EReal) hn_pos (fun i ↦ 1 + ε y i) - 1 -
          ((α - 1) / (2 * (n : ℝ))) * sqSum (ε y)) -
        (Real.powerMean (β : EReal) hn_pos (fun i ↦ 1 + ε y i) - 1 -
          ((β - 1) / (2 * (n : ℝ))) * sqSum (ε y)) =
        (Real.powerMean (α : EReal) hn_pos (fun i ↦ 1 + ε y i) -
          Real.powerMean (β : EReal) hn_pos (fun i ↦ 1 + ε y i)) -
          ((α - β) / (2 * (n : ℝ))) * sqSum (ε y) := by
      ring
    dsimp only [Function.comp_apply] at hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsq] at hy
    rw [h_eq] at hy
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hsq, div_lt_iff₀ hsq]
    exact hy.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hc) hsq)
  have hdiv_lim :
      Tendsto (fun y : Fin n → ℝ ↦
          (Real.powerMean (α : EReal) hn_pos (fun i ↦ 1 + ε y i) -
            Real.powerMean (β : EReal) hn_pos (fun i ↦ 1 + ε y i)) / sqSum (ε y))
        F (𝓝 ((α - β) / (2 * (n : ℝ)))) := by
    have hadd := hdiv_zero.add_const ((α - β) / (2 * (n : ℝ)))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [hsq_pos_ev] with y hsq
    field_simp [hsq.ne']
    ring
  refine hdiv_lim.congr' ?_
  filter_upwards [hA_pos_ev, hsq_pos_ev, h1ε_nonneg_ev] with y hAy hsq h1ε
  let c := A y
  let z : Fin n → ℝ := fun i ↦ 1 + ε y i
  have hy_eq : y = fun i ↦ c * z i := by
    ext i
    simp [c, z, ε]
    field_simp [hAy.ne']
  have hnum_eq :
      Real.powerMean (α : EReal) hn_pos y - Real.powerMean (β : EReal) hn_pos y =
        c * (Real.powerMean (α : EReal) hn_pos z - Real.powerMean (β : EReal) hn_pos z) := by
    rw [hy_eq, Real.powerMean_smul (α : EReal) hn_pos hAy h1ε,
      Real.powerMean_smul (β : EReal) hn_pos hAy h1ε, mul_sub]
  change (Real.powerMean (α : EReal) hn_pos z -
        Real.powerMean (β : EReal) hn_pos z) / sqSum (ε y) =
      (Real.powerMean (α : EReal) hn_pos y - Real.powerMean (β : EReal) hn_pos y) /
        (c * sqSum (ε y))
  rw [hnum_eq, mul_div_mul_left _ _ hAy.ne']

/-- **Non-triviality of the off-diagonal neighborhood filter** when `1 < n`. -/
theorem neBot_nhdsWithin_nondiag {n : ℕ} (hn : 1 < n) (x : ℝ) :
    (𝓝[{y : Fin n → ℝ | ∃ i j, y i ≠ y j}] (fun _ ↦ x)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro r hr
  let i₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩
  let j₀ : Fin n := ⟨1, hn⟩
  have hij : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  let y : Fin n → ℝ := fun k ↦ if k = i₀ then x + r / 2 else x
  refine ⟨y, ⟨i₀, j₀, ?_⟩, ?_⟩
  · simp [y, hij.symm]
    linarith
  · rw [dist_pi_lt_iff hr]
    intro k
    by_cases hk : k = i₀
    · simp only [y, hk, ↓reduceIte, Real.dist_eq, sub_add_cancel_left, abs_neg,
        abs_of_pos (half_pos hr)]
      linarith
    · simp [y, hk, hr]

/-- **Lemma 2.1**: For all real numbers `α, β, γ, δ` with `γ ≠ δ` and `1 < n`,
`(P_α(y) - P_β(y)) / (P_γ(y) - P_δ(y)) → (α - β) / (γ - δ)` as `y → (x, ..., x)` (`x > 0`)
along off-diagonal tuples. -/
theorem tendsto_powerMean_sub_div {α β γ δ : ℝ} (hγδ : γ ≠ δ) {n : ℕ} (hn : 1 < n) {x : ℝ}
    (hx : 0 < x) :
    Tendsto (fun y : Fin n → ℝ ↦
        (Real.powerMean (α : EReal) (Nat.zero_lt_of_lt hn) y -
          Real.powerMean (β : EReal) (Nat.zero_lt_of_lt hn) y) /
        (Real.powerMean (γ : EReal) (Nat.zero_lt_of_lt hn) y -
          Real.powerMean (δ : EReal) (Nat.zero_lt_of_lt hn) y))
      (𝓝[{y : Fin n → ℝ | ∃ i j, y i ≠ y j}] (fun _ ↦ x))
      (𝓝 ((α - β) / (γ - δ))) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let F := 𝓝[{y : Fin n → ℝ | ∃ i j, y i ≠ y j}] (fun _ ↦ x)
  let denom : (Fin n → ℝ) → ℝ := fun y ↦
    arithMean hn_pos y * ∑ i : Fin n, (y i / arithMean hn_pos y - 1) ^ 2
  have hnum := tendsto_powerMean_sub_div_sqSum α β hn hx
  have hden := tendsto_powerMean_sub_div_sqSum γ δ hn hx
  have hden_lim_ne : (γ - δ) / (2 * (n : ℝ)) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hγδ) (mul_ne_zero two_ne_zero hn_real.ne')
  have hquot := hnum.div hden hden_lim_ne
  have hlim_eq : ((α - β) / (2 * (n : ℝ))) / ((γ - δ) / (2 * (n : ℝ))) = (α - β) / (γ - δ) := by
    field_simp [hn_real.ne']
  rw [hlim_eq] at hquot
  have hA_cont : Continuous (fun y : Fin n → ℝ ↦ arithMean hn_pos y) := by
    simp only [funext (arithMean_eq_sum_div hn_pos)]
    exact (continuous_sum_fin fun i ↦ continuous_apply i).div_const _
  have hA_at : arithMean hn_pos (fun _ ↦ x) = x := by
    rw [arithMean_apply, Real.powerMean_const _ hn_pos hx.le]
  have hA_pos_ev : ∀ᶠ y in F, 0 < arithMean hn_pos y :=
    ((hA_at ▸ hA_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds hx)
  have hdenom_ne_ev : ∀ᶠ y in F, denom y ≠ 0 := by
    refine (hA_pos_ev.and eventually_mem_nhdsWithin).mono fun y ⟨hAy, hy_ne⟩ ↦ ?_
    rcases hy_ne with ⟨i, j, hij⟩
    have hne : y i / arithMean hn_pos y - 1 ≠ y j / arithMean hn_pos y - 1 := by
      intro heq
      apply hij
      have h1 := congrArg (· + 1) heq
      simp only [sub_add_cancel] at h1
      exact (div_left_inj₀ hAy.ne').mp h1
    have hk : ∃ k, y k / arithMean hn_pos y - 1 ≠ 0 := by
      by_cases hi : y i / arithMean hn_pos y - 1 = 0
      · exact ⟨j, fun hj ↦ hne (hi.trans hj.symm)⟩
      · exact ⟨i, hi⟩
    obtain ⟨k, hk⟩ := hk
    have hsum_pos : 0 < ∑ m : Fin n, (y m / arithMean hn_pos y - 1) ^ 2 :=
      Finset.sum_pos' (fun m _ ↦ sq_nonneg _) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩
    exact (mul_pos hAy hsum_pos).ne'
  refine hquot.congr' ?_
  filter_upwards [hdenom_ne_ev] with y hden_ne
  exact div_div_div_cancel_right₀ hden_ne _ _

/-- **Equation (1)**: specialization of Lemma 2.1 to `α = 0, β = 1, γ = 1 / r, δ = 1`, giving
`(G_n(y) - A_n(y)) / (P_{1/r}(y) - A_n(y)) → r / (r - 1)` as `y → (x, ..., x)` (`x > 0`)
for `r ≠ 0, 1` and `1 < n`. -/
theorem tendsto_geom_sub_arith_div_power_sub_arith {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {n : ℕ}
    (hn : 1 < n) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : Fin n → ℝ ↦
        (geomMean (Nat.zero_lt_of_lt hn) y - arithMean (Nat.zero_lt_of_lt hn) y) /
        (Real.powerMean ((1 / r : ℝ) : EReal) (Nat.zero_lt_of_lt hn) y -
          arithMean (Nat.zero_lt_of_lt hn) y))
      (𝓝[{y : Fin n → ℝ | ∃ i j, y i ≠ y j}] (fun _ ↦ x))
      (𝓝 (r / (r - 1))) := by
  have h1r_ne : (1 / r : ℝ) ≠ 1 := fun h ↦
    hr1 (by rw [div_eq_one_iff_eq hr0] at h; exact h.symm)
  have hlim := tendsto_powerMean_sub_div (α := 0) (β := 1) (γ := 1 / r) (δ := 1) h1r_ne hn hx
  have hval : ((0 : ℝ) - 1) / (1 / r - 1) = r / (r - 1) := by
    field_simp [hr0]
    ring
  rw [hval] at hlim
  simpa only [geomMean_apply, arithMean_apply, EReal.coe_zero, EReal.coe_one] using hlim

/-! ### 2. Lemma 2.3: Hardy–Littlewood–Pólya quotient monotonicity trichotomies -/

private lemma quotient_sub_eq_mediant {f₁ f₂ : ℝ → ℝ} {x y : ℝ}
    (hx : f₂ x ≠ 0) (hy : f₂ y ≠ 0) (hsub : f₂ y - f₂ x ≠ 0) :
    f₁ y / f₂ y - f₁ x / f₂ x =
      ((f₂ y - f₂ x) / f₂ y) * ((f₁ y - f₁ x) / (f₂ y - f₂ x) - f₁ x / f₂ x) := by
  field_simp [hx, hy, hsub]
  ring

private lemma quotient_eq_convex_comb {f₁ f₂ : ℝ → ℝ} {x y : ℝ}
    (hx : f₂ x ≠ 0) (hy : f₂ y ≠ 0) (hsub : f₂ y - f₂ x ≠ 0) :
    f₁ y / f₂ y =
      (f₂ x / f₂ y) * (f₁ x / f₂ x) +
        ((f₂ y - f₂ x) / f₂ y) * ((f₁ y - f₁ x) / (f₂ y - f₂ x)) := by
  field_simp [hx, hy, hsub]
  ring

private lemma same_sign_of_continuousOn_Ioo {f₂ : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f₂ (Set.Ioo a b)) (hne : ∀ x ∈ Set.Ioo a b, f₂ x ≠ 0)
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    0 < f₂ x / f₂ y := by
  rcases le_total x y with hxy | hyx
  · have hcc : Set.Icc x y ⊆ Set.Ioo a b := Set.Icc_subset_Ioo hx.1 hy.2
    rcases lt_or_gt_of_ne (hne y hy) with hy_neg | hy_pos
    · have hx_neg : f₂ x < 0 := by
        by_contra hx_nn
        push Not at hx_nn
        have h0 : (0 : ℝ) ∈ Set.Icc (f₂ y) (f₂ x) := ⟨hy_neg.le, hx_nn⟩
        obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hxy (hcont.mono hcc) h0
        exact hne z (hcc hz) hz0
      exact div_pos_of_neg_of_neg hx_neg hy_neg
    · have hx_pos : 0 < f₂ x := by
        by_contra hx_np
        push Not at hx_np
        have h0 : (0 : ℝ) ∈ Set.Icc (f₂ x) (f₂ y) := ⟨hx_np, hy_pos.le⟩
        obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hxy (hcont.mono hcc) h0
        exact hne z (hcc hz) hz0
      exact div_pos hx_pos hy_pos
  · have hcc : Set.Icc y x ⊆ Set.Ioo a b := Set.Icc_subset_Ioo hy.1 hx.2
    rcases lt_or_gt_of_ne (hne y hy) with hy_neg | hy_pos
    · have hx_neg : f₂ x < 0 := by
        by_contra hx_nn
        push Not at hx_nn
        have h0 : (0 : ℝ) ∈ Set.Icc (f₂ y) (f₂ x) := ⟨hy_neg.le, hx_nn⟩
        obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hyx (hcont.mono hcc) h0
        exact hne z (hcc hz) hz0
      exact div_pos_of_neg_of_neg hx_neg hy_neg
    · have hx_pos : 0 < f₂ x := by
        by_contra hx_np
        push Not at hx_np
        have h0 : (0 : ℝ) ∈ Set.Icc (f₂ x) (f₂ y) := ⟨hx_np, hy_pos.le⟩
        obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hyx (hcont.mono hcc) h0
        exact hne z (hcc hz) hz0
      exact div_pos hx_pos hy_pos

private lemma deriv_div_quotient_eq {f₁ f₂ : ℝ → ℝ} {a b x : ℝ}
    (hf₁ : DifferentiableOn ℝ f₁ (Set.Ioo a b)) (hf₂ : DifferentiableOn ℝ f₂ (Set.Ioo a b))
    (hf₂_ne : ∀ t ∈ Set.Ioo a b, f₂ t ≠ 0) (hf₂'_ne : ∀ t ∈ Set.Ioo a b, deriv f₂ t ≠ 0)
    (hx : x ∈ Set.Ioo a b) :
    deriv (fun t ↦ f₁ t / f₂ t) x =
      (deriv f₁ x / deriv f₂ x - f₁ x / f₂ x) * (deriv f₂ x / f₂ x) := by
  have hd₁ : HasDerivAt f₁ (deriv f₁ x) x :=
    ((hf₁ x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hd₂ : HasDerivAt f₂ (deriv f₂ x) x :=
    ((hf₂ x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hdiv : HasDerivAt (fun t ↦ f₁ t / f₂ t)
      ((deriv f₁ x * f₂ x - f₁ x * deriv f₂ x) / f₂ x ^ 2) x :=
    hd₁.div hd₂ (hf₂_ne x hx)
  rw [hdiv.deriv]
  field_simp [hf₂_ne x hx, hf₂'_ne x hx]

private lemma deriv_div_quotient_prop_right {f₁ f₂ : ℝ → ℝ} {a b x₀ : ℝ}
    (hf₁ : DifferentiableOn ℝ f₁ (Set.Ioo a b)) (hf₂ : DifferentiableOn ℝ f₂ (Set.Ioo a b))
    (hf₂_ne : ∀ t ∈ Set.Ioo a b, f₂ t ≠ 0) (hf₂'_ne : ∀ t ∈ Set.Ioo a b, deriv f₂ t ≠ 0)
    (hsign : ∀ t ∈ Set.Ioo a b, 0 < deriv f₂ t / f₂ t)
    (hq_mono : StrictMonoOn (fun t ↦ deriv f₁ t / deriv f₂ t) (Set.Ioo a b))
    (hx₀ : x₀ ∈ Set.Ioo a b) (hderiv₀ : 0 ≤ deriv (fun t ↦ f₁ t / f₂ t) x₀) :
    StrictMonoOn (fun t ↦ f₁ t / f₂ t) (Set.Ico x₀ b) ∧
      ∀ t ∈ Set.Ioo x₀ b, 0 < deriv (fun s ↦ f₁ s / f₂ s) t := by
  have hQ₀ : f₁ x₀ / f₂ x₀ ≤ deriv f₁ x₀ / deriv f₂ x₀ := by
    rw [deriv_div_quotient_eq hf₁ hf₂ hf₂_ne hf₂'_ne hx₀] at hderiv₀
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hderiv₀ (hsign x₀ hx₀))
  have hsub_pos : ∀ {u v : ℝ}, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b → u < v →
      0 < (f₂ v - f₂ u) / f₂ v := by
    intro u v hu hv huv
    have hcc : Set.Icc u v ⊆ Set.Ioo a b := Set.Icc_subset_Ioo hu.1 hv.2
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f₂ (deriv f₂) huv
      ((hf₂.continuousOn).mono hcc) fun t ht ↦
      ((hf₂ t (hcc (Set.Ioo_subset_Icc_self ht))).differentiableAt
        (isOpen_Ioo.mem_nhds (hcc (Set.Ioo_subset_Icc_self ht)))).hasDerivAt
    have hξ_mem : ξ ∈ Set.Ioo a b := hcc (Set.Ioo_subset_Icc_self hξ)
    have h1 : (f₂ v - f₂ u) / f₂ v = (v - u) * (deriv f₂ ξ / f₂ ξ) * (f₂ ξ / f₂ v) := by
      have hsub : f₂ v - f₂ u = deriv f₂ ξ * (v - u) := by
        rw [hslope]
        field_simp [(sub_pos.mpr huv).ne']
      rw [hsub]
      field_simp [hf₂_ne ξ hξ_mem, hf₂_ne v hv]
    rw [h1]
    exact mul_pos (mul_pos (sub_pos.mpr huv) (hsign ξ hξ_mem))
      (same_sign_of_continuousOn_Ioo hf₂.continuousOn hf₂_ne hξ_mem hv)
  have h_strict_ineq : ∀ w ∈ Set.Ioo x₀ b, f₁ w / f₂ w < deriv f₁ w / deriv f₂ w := by
    intro w hw
    have hw_oo : w ∈ Set.Ioo a b := ⟨hx₀.1.trans hw.1, hw.2⟩
    have hcc : Set.Icc x₀ w ⊆ Set.Ioo a b := Set.Icc_subset_Ioo hx₀.1 hw.2
    have hoo : Set.Ioo x₀ w ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hx₀.1.le hw.2.le
    obtain ⟨ξ, hξ, hcmvt⟩ := exists_ratio_deriv_eq_ratio_slope f₁ hw.1
      (hf₁.continuousOn.mono hcc) (hf₁.mono hoo) f₂
      (hf₂.continuousOn.mono hcc) (hf₂.mono hoo)
    have hξ_oo : ξ ∈ Set.Ioo a b := hoo hξ
    have hsub_ne : f₂ w - f₂ x₀ ≠ 0 := by
      have := hsub_pos hx₀ hw_oo hw.1
      exact fun h ↦ by simp [h] at this
    have hslope_eq : (f₁ w - f₁ x₀) / (f₂ w - f₂ x₀) = deriv f₁ ξ / deriv f₂ ξ := by
      rw [div_eq_div_iff hsub_ne (hf₂'_ne ξ hξ_oo)]
      linarith [hcmvt]
    have hcomb := quotient_eq_convex_comb (f₁ := f₁) (f₂ := f₂)
      (hf₂_ne x₀ hx₀) (hf₂_ne w hw_oo) hsub_ne
    rw [hslope_eq] at hcomb
    have hw₁ : 0 < f₂ x₀ / f₂ w :=
      same_sign_of_continuousOn_Ioo hf₂.continuousOn hf₂_ne hx₀ hw_oo
    have hw₂ : 0 < (f₂ w - f₂ x₀) / f₂ w := hsub_pos hx₀ hw_oo hw.1
    have hsum1 : f₂ x₀ / f₂ w + (f₂ w - f₂ x₀) / f₂ w = 1 := by
      field_simp [hf₂_ne w hw_oo]
      ring
    have hlt₁ : f₁ x₀ / f₂ x₀ < deriv f₁ w / deriv f₂ w :=
      hQ₀.trans_lt (hq_mono hx₀ hw_oo hw.1)
    have hlt₂ : deriv f₁ ξ / deriv f₂ ξ < deriv f₁ w / deriv f₂ w :=
      hq_mono hξ_oo hw_oo hξ.2
    rw [hcomb]
    calc (f₂ x₀ / f₂ w) * (f₁ x₀ / f₂ x₀) + ((f₂ w - f₂ x₀) / f₂ w) * (deriv f₁ ξ / deriv f₂ ξ)
        < (f₂ x₀ / f₂ w) * (deriv f₁ w / deriv f₂ w) +
            ((f₂ w - f₂ x₀) / f₂ w) * (deriv f₁ w / deriv f₂ w) :=
          add_lt_add (mul_lt_mul_of_pos_left hlt₁ hw₁) (mul_lt_mul_of_pos_left hlt₂ hw₂)
      _ = deriv f₁ w / deriv f₂ w := by rw [← add_mul, hsum1, one_mul]
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    have hu_oo : u ∈ Set.Ioo a b := ⟨hx₀.1.trans_le hu.1, hu.2⟩
    have hv_oo : v ∈ Set.Ioo a b := ⟨hx₀.1.trans_le hv.1, hv.2⟩
    have hcc : Set.Icc u v ⊆ Set.Ioo a b := Set.Icc_subset_Ioo hu_oo.1 hv_oo.2
    have hoo : Set.Ioo u v ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hu_oo.1.le hv_oo.2.le
    obtain ⟨η, hη, hcmvt⟩ := exists_ratio_deriv_eq_ratio_slope f₁ huv
      (hf₁.continuousOn.mono hcc) (hf₁.mono hoo) f₂
      (hf₂.continuousOn.mono hcc) (hf₂.mono hoo)
    have hη_oo : η ∈ Set.Ioo a b := hoo hη
    have hsub_ne : f₂ v - f₂ u ≠ 0 := by
      have := hsub_pos hu_oo hv_oo huv
      exact fun h ↦ by simp [h] at this
    have hslope_eq : (f₁ v - f₁ u) / (f₂ v - f₂ u) = deriv f₁ η / deriv f₂ η := by
      rw [div_eq_div_iff hsub_ne (hf₂'_ne η hη_oo)]
      linarith [hcmvt]
    have hQu : f₁ u / f₂ u ≤ deriv f₁ u / deriv f₂ u := by
      rcases hu.1.eq_or_lt with rfl | hx₀u
      · exact hQ₀
      · exact (h_strict_ineq u ⟨hx₀u, hu.2⟩).le
    have hmed := quotient_sub_eq_mediant (f₁ := f₁) (f₂ := f₂)
      (hf₂_ne u hu_oo) (hf₂_ne v hv_oo) hsub_ne
    rw [hslope_eq] at hmed
    refine sub_pos.mp ?_
    rw [hmed]
    exact mul_pos (hsub_pos hu_oo hv_oo huv)
      (sub_pos.mpr (hQu.trans_lt (hq_mono hu_oo hη_oo hη.1)))
  · intro w hw
    have hw_oo : w ∈ Set.Ioo a b := ⟨hx₀.1.trans hw.1, hw.2⟩
    rw [deriv_div_quotient_eq hf₁ hf₂ hf₂_ne hf₂'_ne hw_oo]
    exact mul_pos (sub_pos.mpr (h_strict_ineq w hw)) (hsign w hw_oo)

/-- **Lemma 2.3 (generalized, same-sign denominator regime)**: if `f₁, f₂` are differentiable on
`(a, b)` with `f₂ ≠ 0`, `f₂' ≠ 0`, `f₂' / f₂ > 0`, and `f₁' / f₂'` strictly increasing on `(a, b)`,
then `f₁ / f₂` is either strictly increasing on `(a, b)`, strictly decreasing on `(a, b)`, or
strictly decreasing on `(a, c]` to a minimum at some `c ∈ (a, b)` and strictly increasing on
`[c, b)`. -/
theorem quotient_trichotomy_pos {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : DifferentiableOn ℝ f₁ (Set.Ioo a b)) (hf₂ : DifferentiableOn ℝ f₂ (Set.Ioo a b))
    (hf₂_ne : ∀ x ∈ Set.Ioo a b, f₂ x ≠ 0) (hf₂'_ne : ∀ x ∈ Set.Ioo a b, deriv f₂ x ≠ 0)
    (hsign : ∀ x ∈ Set.Ioo a b, 0 < deriv f₂ x / f₂ x)
    (hq_mono : StrictMonoOn (fun x ↦ deriv f₁ x / deriv f₂ x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ f₁ x / f₂ x) (Set.Ioo a b) ∨
      StrictAntiOn (fun x ↦ f₁ x / f₂ x) (Set.Ioo a b) ∨
      ∃ c ∈ Set.Ioo a b,
        StrictAntiOn (fun x ↦ f₁ x / f₂ x) (Set.Ioc a c) ∧
          StrictMonoOn (fun x ↦ f₁ x / f₂ x) (Set.Ico c b) := by
  let Q : ℝ → ℝ := fun x ↦ f₁ x / f₂ x
  let S : Set ℝ := {x ∈ Set.Ioo a b | 0 ≤ deriv Q x}
  have hQ_cont : ContinuousOn Q (Set.Ioo a b) :=
    hf₁.continuousOn.div hf₂.continuousOn hf₂_ne
  by_cases hS : S.Nonempty
  · by_cases h_all_right : ∀ y ∈ Set.Ioo a b, ∃ x ∈ S, x ≤ y
    · left
      intro u hu v hv huv
      obtain ⟨x₀, hx₀S, hx₀u⟩ := h_all_right u hu
      exact (deriv_div_quotient_prop_right hf₁ hf₂ hf₂_ne hf₂'_ne hsign hq_mono
        hx₀S.1 hx₀S.2).1 ⟨hx₀u, hu.2⟩ ⟨hx₀u.trans huv.le, hv.2⟩ huv
    · right
      right
      push Not at h_all_right
      obtain ⟨y₀, hy₀_oo, hy₀_lt⟩ := h_all_right
      let c := sInf S
      have hS_bdd : BddBelow S := ⟨a, fun x hx ↦ hx.1.1.le⟩
      have hcy₀ : y₀ ≤ c := le_csInf hS fun x hx ↦ (hy₀_lt x hx).le
      have hca : a < c := hy₀_oo.1.trans_le hcy₀
      obtain ⟨z₀, hz₀⟩ := hS
      have hS_ne : S.Nonempty := ⟨z₀, hz₀⟩
      have hcb : c < b := (csInf_le hS_bdd hz₀).trans_lt hz₀.1.2
      have hc_mem : c ∈ Set.Ioo a b := ⟨hca, hcb⟩
      have h_anti_oo : StrictAntiOn Q (Set.Ioo a c) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo a c)
          (hQ_cont.mono (Set.Ioo_subset_Ioo_right hcb.le)) fun x hx ↦ ?_
        rw [interior_Ioo] at hx
        have hx_oo : x ∈ Set.Ioo a b := ⟨hx.1, hx.2.trans hcb⟩
        have hx_notS : x ∉ S := fun hxS ↦ hx.2.not_ge (csInf_le hS_bdd hxS)
        exact lt_of_not_ge fun hge ↦ hx_notS ⟨hx_oo, hge⟩
      have h_mono_oo : StrictMonoOn Q (Set.Ioo c b) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo c b)
          (hQ_cont.mono (Set.Ioo_subset_Ioo_left hca.le)) fun x hx ↦ ?_
        rw [interior_Ioo] at hx
        obtain ⟨x₀, hx₀S, hx₀x⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hx.1
        exact (deriv_div_quotient_prop_right hf₁ hf₂ hf₂_ne hf₂'_ne hsign hq_mono
          hx₀S.1 hx₀S.2).2 x ⟨hx₀x, hx.2⟩
      have hQ_cont_c : ContinuousAt Q c :=
        (hQ_cont c hc_mem).continuousAt (isOpen_Ioo.mem_nhds hc_mem)
      refine ⟨c, hc_mem,
        Real.strictAntiOn_Ioc_of_strictAntiOn_Ioo h_anti_oo hQ_cont_c.continuousWithinAt,
        Real.strictMonoOn_Ico_of_strictMonoOn_Ioo h_mono_oo hQ_cont_c.continuousWithinAt⟩
  · right
    left
    refine strictAntiOn_of_deriv_neg (convex_Ioo a b) hQ_cont fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    exact lt_of_not_ge fun hge ↦ hS ⟨x, hx, hge⟩

/-- **Lemma 2.3 (opposite-sign denominator regime, `∩`-shape)**: if `f₁, f₂` are differentiable on
`(a, b)` with `f₂ ≠ 0`, `f₂' ≠ 0`, `f₂' / f₂ < 0`, and `f₁' / f₂'` strictly increasing on `(a, b)`,
then `f₁ / f₂` is either strictly increasing on `(a, b)`, strictly decreasing on `(a, b)`, or
strictly increasing on `(a, c]` to a maximum at some `c ∈ (a, b)` and strictly decreasing on
`[c, b)`. -/
theorem quotient_trichotomy_neg {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : DifferentiableOn ℝ f₁ (Set.Ioo a b)) (hf₂ : DifferentiableOn ℝ f₂ (Set.Ioo a b))
    (hf₂_ne : ∀ x ∈ Set.Ioo a b, f₂ x ≠ 0) (hf₂'_ne : ∀ x ∈ Set.Ioo a b, deriv f₂ x ≠ 0)
    (hsign : ∀ x ∈ Set.Ioo a b, deriv f₂ x / f₂ x < 0)
    (hq_mono : StrictMonoOn (fun x ↦ deriv f₁ x / deriv f₂ x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ f₁ x / f₂ x) (Set.Ioo a b) ∨
      StrictAntiOn (fun x ↦ f₁ x / f₂ x) (Set.Ioo a b) ∨
      ∃ c ∈ Set.Ioo a b,
        StrictMonoOn (fun x ↦ f₁ x / f₂ x) (Set.Ioc a c) ∧
          StrictAntiOn (fun x ↦ f₁ x / f₂ x) (Set.Ico c b) := by
  let g₁ : ℝ → ℝ := fun t ↦ -f₁ (-t)
  let g₂ : ℝ → ℝ := fun t ↦ f₂ (-t)
  have hmaps : Set.MapsTo Neg.neg (Set.Ioo (-b) (-a)) (Set.Ioo a b) := fun t ht ↦
    ⟨lt_neg.mp ht.2, neg_lt.mp ht.1⟩
  have hderiv₁ : ∀ t ∈ Set.Ioo (-b) (-a), HasDerivAt g₁ (deriv f₁ (-t)) t := by
    intro t ht
    have hd : HasDerivAt f₁ (deriv f₁ (-t)) (-t) :=
      ((hf₁ (-t) (hmaps ht)).differentiableAt (isOpen_Ioo.mem_nhds (hmaps ht))).hasDerivAt
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := hasDerivAt_neg t
    have hcomp : HasDerivAt (fun s : ℝ ↦ f₁ (-s)) (deriv f₁ (-t) * -1) t := hd.comp t hneg
    refine hcomp.neg.congr_deriv ?_
    ring
  have hderiv₂ : ∀ t ∈ Set.Ioo (-b) (-a), HasDerivAt g₂ (-deriv f₂ (-t)) t := by
    intro t ht
    have hd : HasDerivAt f₂ (deriv f₂ (-t)) (-t) :=
      ((hf₂ (-t) (hmaps ht)).differentiableAt (isOpen_Ioo.mem_nhds (hmaps ht))).hasDerivAt
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := hasDerivAt_neg t
    have hcomp : HasDerivAt (fun s : ℝ ↦ f₂ (-s)) (deriv f₂ (-t) * -1) t := hd.comp t hneg
    refine hcomp.congr_deriv ?_
    ring
  have hg₁ : DifferentiableOn ℝ g₁ (Set.Ioo (-b) (-a)) := fun t ht ↦
    (hderiv₁ t ht).differentiableAt.differentiableWithinAt
  have hg₂ : DifferentiableOn ℝ g₂ (Set.Ioo (-b) (-a)) := fun t ht ↦
    (hderiv₂ t ht).differentiableAt.differentiableWithinAt
  have hg₂_ne : ∀ t ∈ Set.Ioo (-b) (-a), g₂ t ≠ 0 := fun t ht ↦ hf₂_ne (-t) (hmaps ht)
  have hg₂'_ne : ∀ t ∈ Set.Ioo (-b) (-a), deriv g₂ t ≠ 0 := fun t ht ↦ by
    rw [(hderiv₂ t ht).deriv]
    exact neg_ne_zero.mpr (hf₂'_ne (-t) (hmaps ht))
  have hg_sign : ∀ t ∈ Set.Ioo (-b) (-a), 0 < deriv g₂ t / g₂ t := fun t ht ↦ by
    rw [(hderiv₂ t ht).deriv, neg_div]
    exact neg_pos.mpr (hsign (-t) (hmaps ht))
  have hgq_mono : StrictMonoOn (fun t ↦ deriv g₁ t / deriv g₂ t) (Set.Ioo (-b) (-a)) := by
    intro u hu v hv huv
    dsimp only
    rw [(hderiv₁ u hu).deriv, (hderiv₂ u hu).deriv, (hderiv₁ v hv).deriv, (hderiv₂ v hv).deriv,
      div_neg, div_neg, neg_lt_neg_iff]
    exact hq_mono (hmaps hv) (hmaps hu) (neg_lt_neg huv)
  have htri := quotient_trichotomy_pos hg₁ hg₂ hg₂_ne hg₂'_ne hg_sign hgq_mono
  have hQ_eq : ∀ x, f₁ x / f₂ x = -(g₁ (-x) / g₂ (-x)) := fun x ↦ by
    simp [g₁, g₂, neg_div]
  rcases htri with hmono | hanti | ⟨c', hc', hanti_left, hmono_right⟩
  · left
    intro u hu v hv huv
    dsimp only
    rw [hQ_eq u, hQ_eq v, neg_lt_neg_iff]
    exact hmono ⟨neg_lt_neg hv.2, neg_lt_neg hv.1⟩ ⟨neg_lt_neg hu.2, neg_lt_neg hu.1⟩
      (neg_lt_neg huv)
  · right
    left
    intro u hu v hv huv
    dsimp only
    rw [hQ_eq u, hQ_eq v, neg_lt_neg_iff]
    exact hanti ⟨neg_lt_neg hv.2, neg_lt_neg hv.1⟩ ⟨neg_lt_neg hu.2, neg_lt_neg hu.1⟩
      (neg_lt_neg huv)
  · right
    right
    refine ⟨-c', hmaps hc', ?_, ?_⟩
    · intro u hu v hv huv
      dsimp only
      rw [hQ_eq u, hQ_eq v, neg_lt_neg_iff]
      exact hmono_right ⟨by linarith [hv.2], by linarith [hv.1]⟩
        ⟨by linarith [hu.2], by linarith [hu.1]⟩ (neg_lt_neg huv)
    · intro u hu v hv huv
      dsimp only
      rw [hQ_eq u, hQ_eq v, neg_lt_neg_iff]
      exact hanti_left ⟨by linarith [hv.2], by linarith [hv.1]⟩
        ⟨by linarith [hu.2], by linarith [hu.1]⟩ (neg_lt_neg huv)

/-- **Lemma 2.3 (`f₁' / f₂'` strictly decreasing, `f₂' / f₂ > 0`, `∩`-shape)**. -/
theorem quotient_trichotomy_of_deriv_div_strictAnti_pos {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : DifferentiableOn ℝ f₁ (Set.Ioo a b)) (hf₂ : DifferentiableOn ℝ f₂ (Set.Ioo a b))
    (hf₂_ne : ∀ x ∈ Set.Ioo a b, f₂ x ≠ 0) (hf₂'_ne : ∀ x ∈ Set.Ioo a b, deriv f₂ x ≠ 0)
    (hsign : ∀ x ∈ Set.Ioo a b, 0 < deriv f₂ x / f₂ x)
    (hq_anti : StrictAntiOn (fun x ↦ deriv f₁ x / deriv f₂ x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ f₁ x / f₂ x) (Set.Ioo a b) ∨
      StrictAntiOn (fun x ↦ f₁ x / f₂ x) (Set.Ioo a b) ∨
      ∃ c ∈ Set.Ioo a b,
        StrictMonoOn (fun x ↦ f₁ x / f₂ x) (Set.Ioc a c) ∧
          StrictAntiOn (fun x ↦ f₁ x / f₂ x) (Set.Ico c b) := by
  have htri := quotient_trichotomy_pos (f₁ := fun x ↦ -f₁ x) (f₂ := f₂) hf₁.neg hf₂
    hf₂_ne hf₂'_ne hsign (fun x hx y hy hxy ↦ by
      dsimp only
      rw [deriv.fun_neg, deriv.fun_neg, neg_div, neg_div]
      exact neg_lt_neg (hq_anti hx hy hxy))
  rcases htri with hmono | hanti | ⟨c, hc, hanti_left, hmono_right⟩
  · right
    left
    intro x hx y hy hxy
    exact neg_lt_neg_iff.mp (by simpa only [neg_div] using hmono hx hy hxy)
  · left
    intro x hx y hy hxy
    exact neg_lt_neg_iff.mp (by simpa only [neg_div] using hanti hx hy hxy)
  · right
    right
    refine ⟨c, hc, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · exact neg_lt_neg_iff.mp (by simpa only [neg_div] using hanti_left hx hy hxy)
    · exact neg_lt_neg_iff.mp (by simpa only [neg_div] using hmono_right hx hy hxy)

/-- **Lemma 2.3 (`f₁' / f₂'` strictly decreasing, `f₂' / f₂ < 0`, `∪`-shape)**. -/
theorem quotient_trichotomy_of_deriv_div_strictAnti_neg {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : DifferentiableOn ℝ f₁ (Set.Ioo a b)) (hf₂ : DifferentiableOn ℝ f₂ (Set.Ioo a b))
    (hf₂_ne : ∀ x ∈ Set.Ioo a b, f₂ x ≠ 0) (hf₂'_ne : ∀ x ∈ Set.Ioo a b, deriv f₂ x ≠ 0)
    (hsign : ∀ x ∈ Set.Ioo a b, deriv f₂ x / f₂ x < 0)
    (hq_anti : StrictAntiOn (fun x ↦ deriv f₁ x / deriv f₂ x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ f₁ x / f₂ x) (Set.Ioo a b) ∨
      StrictAntiOn (fun x ↦ f₁ x / f₂ x) (Set.Ioo a b) ∨
      ∃ c ∈ Set.Ioo a b,
        StrictAntiOn (fun x ↦ f₁ x / f₂ x) (Set.Ioc a c) ∧
          StrictMonoOn (fun x ↦ f₁ x / f₂ x) (Set.Ico c b) := by
  have htri := quotient_trichotomy_neg (f₁ := fun x ↦ -f₁ x) (f₂ := f₂) hf₁.neg hf₂
    hf₂_ne hf₂'_ne hsign (fun x hx y hy hxy ↦ by
      dsimp only
      rw [deriv.fun_neg, deriv.fun_neg, neg_div, neg_div]
      exact neg_lt_neg (hq_anti hx hy hxy))
  rcases htri with hmono | hanti | ⟨c, hc, hmono_left, hanti_right⟩
  · right
    left
    intro x hx y hy hxy
    exact neg_lt_neg_iff.mp (by simpa only [neg_div] using hmono hx hy hxy)
  · left
    intro x hx y hy hxy
    exact neg_lt_neg_iff.mp (by simpa only [neg_div] using hanti hx hy hxy)
  · right
    right
    refine ⟨c, hc, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · exact neg_lt_neg_iff.mp (by simpa only [neg_div] using hmono_left hx hy hxy)
    · exact neg_lt_neg_iff.mp (by simpa only [neg_div] using hanti_right hx hy hxy)

private lemma strictMonoOn_Ioo_not_deriv_neg {Q : ℝ → ℝ} {a b x : ℝ}
    (hmono : StrictMonoOn Q (Set.Ioo a b)) (hx : x ∈ Set.Ioo a b) : 0 ≤ deriv Q x := by
  by_contra hlt
  push Not at hlt
  have hdiff : DifferentiableAt ℝ Q x := by
    by_contra hnd
    rw [deriv_zero_of_not_differentiableAt hnd] at hlt
    exact lt_irrefl 0 hlt
  have htend := hdiff.hasDerivAt.tendsto_slope_zero_right
  have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] 0, (Q (x + t) - Q x) / t < 0 := by
    simpa [smul_eq_mul, inv_mul_eq_div] using htend.eventually (Iio_mem_nhds hlt)
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t ∈ Set.Ioo a b :=
    nhdsWithin_le_nhds ((continuousAt_id.const_add x).tendsto
      (isOpen_Ioo.mem_nhds (by simpa using hx)))
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, ht_pos, ht_mem, ht_neg⟩ := (hev_pos.and (hev_mem.and hev_neg)).exists
  have hq : Q x < Q (x + t) := hmono hx ht_mem (lt_add_of_pos_right x ht_pos)
  exact ht_neg.not_ge (div_nonneg (sub_nonneg.mpr hq.le) ht_pos.le)

private lemma strictAntiOn_Ioo_not_deriv_pos {Q : ℝ → ℝ} {a b x : ℝ}
    (hanti : StrictAntiOn Q (Set.Ioo a b)) (hx : x ∈ Set.Ioo a b) : deriv Q x ≤ 0 := by
  by_contra hgt
  push Not at hgt
  have hdiff : DifferentiableAt ℝ Q x := by
    by_contra hnd
    rw [deriv_zero_of_not_differentiableAt hnd] at hgt
    exact lt_irrefl 0 hgt
  have htend := hdiff.hasDerivAt.tendsto_slope_zero_right
  have hev_pos_slope : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (Q (x + t) - Q x) / t := by
    simpa [smul_eq_mul, inv_mul_eq_div] using htend.eventually (Ioi_mem_nhds hgt)
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t ∈ Set.Ioo a b :=
    nhdsWithin_le_nhds ((continuousAt_id.const_add x).tendsto
      (isOpen_Ioo.mem_nhds (by simpa using hx)))
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, ht_pos, ht_mem, ht_slope⟩ := (hev_pos.and (hev_mem.and hev_pos_slope)).exists
  have hq : Q (x + t) < Q x := hanti hx ht_mem (lt_add_of_pos_right x ht_pos)
  exact ht_slope.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq.le) ht_pos.le)

/-- Selector extracting the `∪`-shaped branch when the quotient has both a negative and a positive
derivative inside `(a, b)`. -/
theorem exists_uShape_of_trichotomy {Q : ℝ → ℝ} {a b : ℝ}
    (htri : StrictMonoOn Q (Set.Ioo a b) ∨ StrictAntiOn Q (Set.Ioo a b) ∨
      ∃ c ∈ Set.Ioo a b, StrictAntiOn Q (Set.Ioc a c) ∧ StrictMonoOn Q (Set.Ico c b))
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Ioo a b) (hx₂ : x₂ ∈ Set.Ioo a b)
    (hd₁ : deriv Q x₁ < 0) (hd₂ : 0 < deriv Q x₂) :
    ∃ c ∈ Set.Ioo a b, StrictAntiOn Q (Set.Ioc a c) ∧ StrictMonoOn Q (Set.Ico c b) := by
  rcases htri with hmono | hanti | hU
  · have hnn := strictMonoOn_Ioo_not_deriv_neg hmono hx₁
    linarith
  · have hnp := strictAntiOn_Ioo_not_deriv_pos hanti hx₂
    linarith
  · exact hU

/-- Selector extracting the `∩`-shaped branch when the quotient has both a positive and a negative
derivative inside `(a, b)`. -/
theorem exists_capShape_of_trichotomy {Q : ℝ → ℝ} {a b : ℝ}
    (htri : StrictMonoOn Q (Set.Ioo a b) ∨ StrictAntiOn Q (Set.Ioo a b) ∨
      ∃ c ∈ Set.Ioo a b, StrictMonoOn Q (Set.Ioc a c) ∧ StrictAntiOn Q (Set.Ico c b))
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Ioo a b) (hx₂ : x₂ ∈ Set.Ioo a b)
    (hd₁ : 0 < deriv Q x₁) (hd₂ : deriv Q x₂ < 0) :
    ∃ c ∈ Set.Ioo a b, StrictMonoOn Q (Set.Ioc a c) ∧ StrictAntiOn Q (Set.Ico c b) := by
  rcases htri with hmono | hanti | hCap
  · have hnn := strictMonoOn_Ioo_not_deriv_neg hmono hx₂
    linarith
  · have hnp := strictAntiOn_Ioo_not_deriv_pos hanti hx₁
    linarith
  · exact hCap

end Papers.arxiv_2405_11947
