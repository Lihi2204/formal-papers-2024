module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10319.Model
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import Papers.arxiv_2406_10319.AsymptoticHelpers
import Papers.arxiv_2406_10319.MatchingBounds
import Papers.arxiv_2406_10319.RankGenerating
import Papers.arxiv_2406_10319.RankTailBounds
import Papers.arxiv_2406_10319.SubcriticalRanksLower
import Papers.arxiv_2406_10319.UniformSpacings
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subcritical Total-Rank Concentration (Theorem 4 (ii) and Full Theorem 4)

Formalizes Theorem 4 Part (ii) and the combined Theorem 4 of `arXiv:2406.10319` (Section 1.4):
`maxTotalRankLeft_subcritical_upperTail`, `totalRankLeft_subcritical_concentration`,
`totalRankLeft_subcritical_concentration_of_lt_one`, `totalRankRight_subcritical_concentration`,
`totalRankRight_subcritical_concentration_of_lt_one`, and their `HasConstrainedModelLaw` transfers.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped BigOperators ENNReal

/-! ### 1. Elementary Asymptotic and Exponential Helpers -/

private lemma tendsto_mul_p_atTop {c : ℝ} (hc0 : 0 < c) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop := by
  refine (Tendsto.const_mul_atTop hc0 ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).congr' ?_
  filter_upwards [eventually_ge_atTop 1, hp] with n _ hpn
  dsimp only [Function.comp_def]; rw [hpn]; field_simp [(by positivity : (n : ℝ) ≠ 0)]

private lemma log_gt_two_of_ge_eight {n : ℕ} (hn : 8 ≤ n) : 2 < Real.log n := by
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hexp : Real.exp 2 < 8 := by rw [he2]; nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact Real.log_exp 2 ▸ Real.log_lt_log (Real.exp_pos 2)
    (lt_of_lt_of_le hexp (by exact_mod_cast hn))

private lemma sqrt_mul_p_eq {c r : ℝ} (hc0 : 0 < c) {n : ℕ} (hn : 8 ≤ n)
    (hpn : r = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Real.sqrt ((n : ℝ) * r) = Real.sqrt c * Real.log n := by
  rw [show (n : ℝ) * r = c * (Real.log n) ^ 2 by rw [hpn]; field_simp [(by positivity :
    (n : ℝ) ≠ 0)], Real.sqrt_mul hc0.le, Real.sqrt_sq (by linarith [log_gt_two_of_ge_eight hn])]

private lemma tendsto_nat_pow_mul_exp_subcritical (m : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ m * Real.exp (-(a * (n : ℝ) ^ r / Real.log n))) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ (r / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (half_pos hr)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * (m : ℝ)) / r) a ha).comp
      ((tendsto_rpow_atTop (half_pos hr)).comp tendsto_natCast_atTop_atTop))
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 2, hdiv.eventually_le_const one_pos] with n _ hlog_le
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpow_le : (n : ℝ) ^ (r / 2) ≤ (n : ℝ) ^ r / Real.log n := (le_div_iff₀ hlog_pos).mpr
    ((mul_le_mul_of_nonneg_left (by simpa only [one_mul] using (div_le_iff₀
      (Real.rpow_pos_of_pos hn_pos _)).mp hlog_le) (by positivity)).trans_eq
      (by rw [← Real.rpow_add hn_pos]; congr 1; ring))
  dsimp only [Function.comp_def]
  rw [show (n : ℝ) ^ m = ((n : ℝ) ^ (r / 2)) ^ ((2 * (m : ℝ)) / r) by
    rw [← Real.rpow_mul hn_pos.le, show r / 2 * ((2 * (m : ℝ)) / r) = (m : ℝ) by
      field_simp [hr.ne'], Real.rpow_natCast]]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hpow_le ha.le
  have heq : a * (n : ℝ) ^ r / Real.log n = a * ((n : ℝ) ^ r / Real.log n) := by ring
  linarith only [hmul, heq]

private lemma exists_subcritical_upper_delta {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ε ^ 2 / (2 * (1 + ε)) <
      (1 + ε - δ) + (1 - 2 * δ) / ((1 + ε) / (1 - δ) + δ) - 2 := by
  let f (t : ℝ) := (1 + ε - t) + (1 - 2 * t) / ((1 + ε) / (1 - t) + t) - 2
  have hf_cont : ContinuousAt f 0 := by dsimp only [f]; fun_prop (disch := linarith [hε0, hε1])
  have hf0 : ε ^ 2 / (2 * (1 + ε)) < f 0 := by
    rw [show f 0 = ε ^ 2 / (1 + ε) by dsimp only [f]; field_simp [(by linarith : 1 + ε ≠ 0)]; ring]
    exact div_lt_div_of_pos_left (sq_pos_of_pos hε0) (by linarith) (by linarith)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp ((hf_cont.tendsto.eventually
    (lt_mem_nhds hf0)).and (continuousAt_id.tendsto.eventually (gt_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 2))))
  have h := hr (y := r / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith)
  exact ⟨r / 2, half_pos hr_pos, h.2, h.1⟩

/-! ### 2. Deterministic Per-Size Integral Bound (Theorem 4 Part (ii)) -/

private theorem upperTail_term_le {n ℓ k : ℕ} (hn : 4 ≤ n) (_hℓ4 : 4 ≤ ℓ) (hℓn : ℓ ≤ n)
    (hℓk : ℓ ≤ k) (_hjn : 1 ≤ n - ℓ) (p : unitInterval) (hp_pos : 0 < (p : ℝ))
    (hu₀_lt : (k : ℝ) / (ℓ : ℝ) < (p : ℝ) * (ℓ : ℝ))
    (hanti_bd : (p : ℝ) * ((ℓ - 1 : ℕ) : ℝ) ≤ ((k : ℝ) / (ℓ : ℝ)) ^ 2)
    (hkn : (k : ℝ) / ((n : ℝ) - 1) ≤ 2 * Real.log n) :
    (n.choose ℓ : ℝ) ^ 2 * (ℓ.factorial : ℝ) * (p : ℝ) ^ ℓ * (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
      ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
        ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
          (∑ m ∈ Finset.Icc (max ℓ k) (ℓ ^ 2), (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ)) *
            (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
            (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)) ≤
      (n.choose ℓ : ℝ) ^ 2 * (Real.exp 2 + 2 * Real.exp 3) * (n : ℝ) ^ 3 *
        Real.exp (-((n - ℓ : ℕ) : ℝ) * ((k : ℝ) / (n : ℝ) +
          ((ℓ - 1 : ℕ) : ℝ) * (p : ℝ) / ((k : ℝ) / (ℓ : ℝ) + (p : ℝ) * ((n - ℓ : ℕ) : ℝ)))) +
      (n.choose ℓ : ℝ) ^ 2 * Real.exp 2 * (n : ℝ) ^ 3 *
        Real.exp (-2 * ((n - ℓ : ℕ) : ℝ) * Real.sqrt ((p : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) +
          ((n - ℓ : ℕ) : ℝ) ^ 2 * (p : ℝ) - ((ℓ - 1 : ℕ) : ℝ) * (ℓ : ℝ) / (k : ℝ)) := by
  let j := n - ℓ; let p₀ : ℝ := p; let u₀ : ℝ := (k : ℝ) / ℓ
  have ⟨hℓ1, hn2, hk1⟩ : 1 ≤ ℓ ∧ 2 ≤ n ∧ 1 ≤ k := by omega
  have ⟨hℓ_pos, hn_pos, hk_pos⟩ : (0 : ℝ) < ℓ ∧ (0 : ℝ) < n ∧ (0 : ℝ) < k :=
    ⟨by positivity, by positivity, by positivity⟩
  have hu₀_pos : 0 < u₀ := div_pos hk_pos hℓ_pos
  have hj_eq : (j : ℝ) = (n : ℝ) - ℓ := Nat.cast_sub hℓn
  let B₁ (u : ℝ) := Real.exp 2 * Real.exp (-(j : ℝ) * u) * (kernelF (u + p₀ * j)) ^ ℓ
  let B₂ (u : ℝ) := Real.exp 2 * (kernelF (u₀ + p₀ * j)) ^ ℓ * u₀ ^ ((ℓ : ℤ) - k) *
    Real.exp ((k : ℝ) * ((ℓ : ℝ) - 1) / ℓ) * u ^ (k - ℓ) * Real.exp (-((n : ℝ) - 1) * u)
  let gTail (u : ℝ) : ℝ := if u ≤ u₀ then B₂ u else B₁ u
  let g₁₂ (s : ℝ) : ℝ := if s ≤ 0 then Real.exp 2 else gTail (p₀ * s)
  let h₃ (s : ℝ) (v : Fin ℓ → ℝ) : ℝ :=
    if 0 < p₀ * s ∧ p₀ * s ≤ u₀ ∧ (ℓ : ℝ) / k < maxSpacing v then B₁ (p₀ * s) else 0
  let Cube : Set (Fin ℓ → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
  let Iy (x : Fin ℓ → ℝ) := ∫ y in Cube,
    (∑ m ∈ Finset.Icc (max ℓ k) (ℓ ^ 2), (rankGenPoly ℓ p₀ x y).coeff (m - ℓ)) *
      (∏ i : Fin ℓ, (1 - p₀ * x i) ^ (n - ℓ)) * (∏ j : Fin ℓ, (1 - p₀ * y j) ^ (n - ℓ))
  have hmeasCube : MeasurableSet Cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcompCube : IsCompact Cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB1_cont : Continuous B₁ := by have := continuous_kernelF; dsimp only [B₁]; fun_prop
  have hB2_cont : Continuous B₂ := by dsimp only [B₂]; fun_prop
  have hgTail_meas : Measurable gTail := Measurable.ite measurableSet_Iic hB2_cont.measurable
    hB1_cont.measurable
  have hg12_meas : Measurable g₁₂ := Measurable.ite measurableSet_Iic measurable_const
    (hgTail_meas.comp (measurable_const.mul measurable_id))
  have hh₃_meas : Measurable fun q : ℝ × (Fin ℓ → ℝ) ↦ h₃ q.1 q.2 := Measurable.ite
    ((measurableSet_lt measurable_const (measurable_const.mul measurable_fst)).inter
      ((measurableSet_le (measurable_const.mul measurable_fst) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_maxSpacing.comp measurable_snd))))
    (hB1_cont.measurable.comp (measurable_const.mul measurable_fst)) measurable_const
  have hB1_nn (u : ℝ) : 0 ≤ B₁ u := mul_nonneg (by positivity) (pow_nonneg (kernelF_pos _).le _)
  have hB2_nn {u : ℝ} (_ : 0 ≤ u) : 0 ≤ B₂ u := by
    have := kernelF_pos (u₀ + p₀ * j); dsimp only [B₂]; positivity
  have hgTail_nn {u : ℝ} (hu : 0 ≤ u) : 0 ≤ gTail u := by
    dsimp only [gTail]; split_ifs; exacts [hB2_nn hu, hB1_nn u]
  have hg12_nn (s : ℝ) : 0 ≤ g₁₂ s := by
    dsimp only [g₁₂]; split_ifs with hs
    exacts [(Real.exp_pos 2).le, hgTail_nn (mul_pos hp_pos (lt_of_not_ge hs)).le]
  have hh₃_nn (s : ℝ) (v : Fin ℓ → ℝ) : 0 ≤ h₃ s v := by
    dsimp only [h₃]; split_ifs; exacts [hB1_nn _, le_rfl]
  have hgTail_le {u : ℝ} (hu : 0 ≤ u) : gTail u ≤ B₁ u + B₂ u := by
    dsimp only [gTail]; split_ifs <;> [linarith only [hB1_nn u]; linarith only [hB2_nn hu]]
  have hpt : ∀ x ∈ Cube, Iy x ≤
      g₁₂ (∑ i, x i) + h₃ (∑ i, x i) (fun i ↦ x i / ∑ r, x r) := fun x hx ↦ by
    set s : ℝ := ∑ i : Fin ℓ, x i; set u : ℝ := p₀ * s; set v : Fin ℓ → ℝ := fun i ↦ x i / s
    have hpx1 : ∀ i : Fin ℓ, (p : ℝ) * 1 * x i ≤ 1 := fun i ↦ by
      rw [mul_one]; exact (mul_le_of_le_one_right p.2.1 (hx i trivial).2).trans p.2.2
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ (hx i trivial).1) with hs0 | hs_pos
    · have hbd : Iy x ≤ Real.exp 2 := by
        refine (rankTail_upper_inner_y_le hℓn p hp_pos hx le_rfl hpx1).trans ?_
        rw [show ∑ i, x i = 0 from hs0.symm, mul_zero, mul_zero, Real.exp_zero, one_zpow,
          mul_one, mul_one]
        exact mul_le_of_le_one_right (Real.exp_pos 2).le
          (pow_le_one₀ (kernelF_pos _).le (kernelF_le_one (by positivity)))
      have hg0 : g₁₂ s = Real.exp 2 := by
        dsimp only [g₁₂]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs0.symm.le h
      linarith only [hbd, hg0, hh₃_nn s v]
    · have hu_pos : 0 < u := mul_pos hp_pos hs_pos
      have hIy_B1 : Iy x ≤ B₁ u := (rankTail_upper_inner_y_le hℓn p hp_pos hx le_rfl hpx1).trans_eq
        (by rw [one_zpow, mul_one, one_mul]; dsimp only [B₁, j, u]; rw [hj_eq]
            congr 2 <;> [congr 1; congr 1] <;> ring)
      rcases lt_or_ge u₀ u with hu_gt | hu_le
      · have hg1 : g₁₂ s = B₁ u := by dsimp only [g₁₂, gTail]; rw [ite_eq_right_iff.mpr fun h ↦
          absurd h (not_le.mpr hs_pos), ite_eq_right_iff.mpr fun h ↦ absurd hu_gt (not_lt.mpr h)]
        linarith only [hIy_B1, hg1, hh₃_nn s v]
      · by_cases hv : maxSpacing v ≤ (ℓ : ℝ) / k
        · have hpxξ : ∀ i : Fin ℓ, (p : ℝ) * (u₀ / u) * x i ≤ 1 := fun i ↦ by
            rw [show (p : ℝ) * (u₀ / u) * x i = u₀ * v i by
              dsimp only [v, u, p₀]; field_simp [hp_pos.ne', hs_pos.ne']]
            exact (mul_le_mul_of_nonneg_left ((le_maxSpacing v i).trans hv) hu₀_pos.le).trans_eq
              (by dsimp only [u₀]; field_simp [hℓ_pos.ne', hk_pos.ne'])
          have h1 := rankTail_upper_inner_y_le (k := k) hℓn p hp_pos hx
            ((one_le_div hu_pos).mpr hu_le) hpxξ
          have hB2_eq : Real.exp 2 * (u₀ / u) ^ ((ℓ : ℤ) - k) * Real.exp (-((n : ℝ) - 1 - u₀ / u *
              ((ℓ : ℝ) - 1)) * p₀ * s) * (kernelF (p₀ * (u₀ / u) * s + p₀ * j)) ^ ℓ = B₂ u := by
            have hexp_arg : -((n : ℝ) - 1 - u₀ / u * ((ℓ : ℝ) - 1)) * p₀ * s =
                (k : ℝ) * ((ℓ : ℝ) - 1) / ℓ + -((n : ℝ) - 1) * u := by
              rw [mul_assoc, show p₀ * s = u from rfl]
              dsimp only [u₀]
              field_simp [hu_pos.ne', hℓ_pos.ne']
              ring
            have hk_arg : p₀ * (u₀ / u) * s + p₀ * j = u₀ + p₀ * j := by
              have h1 : p₀ * (u₀ / u) * s = (u₀ / u) * u := by dsimp only [u]; ring
              rw [h1, div_mul_cancel₀ _ hu_pos.ne']
            rw [div_zpow, div_eq_mul_inv, ← zpow_neg, neg_sub, ← Nat.cast_sub hℓk, zpow_natCast,
              hexp_arg, Real.exp_add, hk_arg]
            dsimp only [B₂, j]
            ring
          have hg2 : g₁₂ s = B₂ u := by dsimp only [g₁₂, gTail]; rw [ite_eq_right_iff.mpr fun h ↦
            absurd h (not_le.mpr hs_pos), ite_eq_left_iff.mpr fun h ↦ absurd hu_le h]
          linarith only [h1, hB2_eq, hg2, hh₃_nn s v]
        · have hh3_eq : h₃ s v = B₁ u :=
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu_pos, hu_le, lt_of_not_ge hv⟩ h
          linarith only [hIy_B1, hh3_eq, hg12_nn s]
  have hsum_cont : Continuous fun x : Fin ℓ → ℝ ↦ ∑ i, x i := by fun_prop
  have hg12_cube : IntegrableOn (fun x : Fin ℓ → ℝ ↦ g₁₂ (∑ i, x i)) Cube := by
    refine ((continuous_const.add ((hB1_cont.comp (continuous_const.mul hsum_cont)).add
      (hB2_cont.comp (continuous_const.mul hsum_cont))) : Continuous fun x : Fin ℓ → ℝ ↦
        Real.exp 2 + (B₁ (p₀ * ∑ i, x i) + B₂ (p₀ * ∑ i, x i))).continuousOn.integrableOn_compact
      hcompCube).mono' (hg12_meas.comp hsum_cont.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hmeasCube] with x hx
    have hs_nn : 0 ≤ ∑ i : Fin ℓ, x i := Finset.sum_nonneg fun i _ ↦ (hx i trivial).1
    rw [Real.norm_of_nonneg (hg12_nn _)]; dsimp only [g₁₂, Pi.add_apply]; split_ifs
    · linarith only [hB1_nn (p₀ * ∑ i, x i), hB2_nn (mul_nonneg hp_pos.le hs_nn)]
    · linarith only [hgTail_le (mul_nonneg hp_pos.le hs_nn), (Real.exp_pos 2).le]
  have hh3_cube : IntegrableOn (fun x : Fin ℓ → ℝ ↦
      h₃ (∑ i, x i) (fun i ↦ x i / ∑ r, x r)) Cube := by
    have hm_v : Measurable fun x : Fin ℓ → ℝ ↦ fun i : Fin ℓ ↦ x i / ∑ r, x r :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).div hsum_cont.measurable
    have hB1_sum : Continuous fun x : Fin ℓ → ℝ ↦ B₁ (p₀ * ∑ i, x i) :=
      hB1_cont.comp (continuous_const.mul hsum_cont)
    refine (hB1_sum.continuousOn.integrableOn_compact hcompCube).mono'
      (hh₃_meas.comp (hsum_cont.measurable.prodMk hm_v)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hmeasCube] with x _
    rw [Real.norm_of_nonneg (hh₃_nn _ _)]; dsimp only [h₃]; split_ifs; exacts [le_rfl, hB1_nn _]
  have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (ℓ - 1) * gTail u) (Set.Ioo 0 (p₀ * ℓ)) := by
    refine (((continuous_id.pow (ℓ - 1)).mul (hB1_cont.add
        hB2_cont)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mono'
      ((measurable_id.pow_const (ℓ - 1)).mul hgTail_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu.1.le _) (hgTail_nn hu.1.le))]
    exact mul_le_mul_of_nonneg_left (hgTail_le hu.1.le) (pow_nonneg hu.1.le _)
  have hg12_int_le : ∫ x in Cube, g₁₂ (∑ i, x i) ≤ ((ℓ - 1).factorial : ℝ)⁻¹ * p₀ ^ (-(ℓ : ℤ)) *
      ∫ u in Set.Ioo 0 (p₀ * ℓ), u ^ (ℓ - 1) * gTail u := by
    have hcongr : ∀ s ∈ Set.Ioo (0 : ℝ) ℓ, s ^ (ℓ - 1) * g₁₂ s = s ^ (ℓ - 1) * gTail (p₀ * s) :=
      fun s hs ↦ by dsimp only [g₁₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs.1)]
    exact (integral_cube_comp_sum_le hℓ1 hg12_meas hg12_nn ((integrableOn_Ioo_scale_mul_left hℓ1
      hp_pos hint_u).congr_fun (fun s hs ↦ (hcongr s hs).symm) measurableSet_Ioo)).trans_eq
      (by rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
        integral_Ioo_scale_mul_left hℓ1 hp_pos hint_u]; ring)
  have hIoo_split : Set.Ioo 0 (p₀ * ℓ) = Set.Ioc 0 u₀ ∪ Set.Ioo u₀ (p₀ * ℓ) := by
    ext u; exact ⟨fun h ↦ (le_or_gt u u₀).imp (fun h1 ↦ ⟨h.1, h1⟩) (fun h1 ↦ ⟨h1, h.2⟩),
      fun h ↦ h.elim (fun a ↦ ⟨a.1, a.2.trans_lt hu₀_lt⟩) (fun a ↦ ⟨hu₀_pos.trans a.1, a.2⟩)⟩
  have hdisj : Disjoint (Set.Ioc 0 u₀) (Set.Ioo u₀ (p₀ * ℓ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.2
  have hsplit_int : ∫ u in Set.Ioo 0 (p₀ * ℓ), u ^ (ℓ - 1) * gTail u =
      (∫ u in Set.Ioo 0 u₀, u ^ (ℓ - 1) * B₂ u) +
        ∫ u in Set.Ioo u₀ (p₀ * ℓ), u ^ (ℓ - 1) * B₁ u := by
    rw [hIoo_split, setIntegral_union hdisj measurableSet_Ioo (hint_u.mono_set fun _ ⟨h1, h2⟩ ↦
      ⟨h1, h2.trans_lt hu₀_lt⟩) (hint_u.mono_set fun _ h ↦ ⟨hu₀_pos.trans h.1, h.2⟩),
      integral_Ioc_eq_integral_Ioo]
    exact congrArg₂ (· + ·) (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      dsimp only [gTail]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu.2.le h])
      (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        dsimp only [gTail]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hu.1)])
  let E : ℝ := (k : ℝ) / n + ((ℓ - 1 : ℕ) : ℝ) * p₀ / (u₀ + p₀ * j)
  have hI₁_le : ∫ u in Set.Ioo 0 u₀, u ^ (ℓ - 1) * B₂ u ≤
      2 * Real.exp 3 * (n : ℝ) ^ 2 * Real.exp (-(j : ℝ) * E) := by
    have heq_B2 : ∫ u in Set.Ioo 0 u₀, u ^ (ℓ - 1) * B₂ u = Real.exp 2 *
        (((kernelF (u₀ + p₀ * j)) ^ ℓ * u₀ ^ ((ℓ : ℤ) - k) * Real.exp ((k : ℝ) * ((ℓ : ℝ) - 1) /
          ℓ)) * ∫ u in Set.Ioo 0 u₀, u ^ (k - 1) * Real.exp (-((n : ℝ) - 1) * u)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_; dsimp only [B₂]
      rw [show k - 1 = (ℓ - 1) + (k - ℓ) by omega, pow_add]; ring
    have h1e_le : (1 - Real.exp (-(u₀ + p₀ * j))) ^ ℓ ≤ 1 := pow_le_one₀ (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (by linarith [Real.exp_pos (-(u₀ +
        p₀ * j))])
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
    have hratio_le : ((ℓ : ℝ) / ((n : ℝ) - 1)) ^ k ≤
        (n : ℝ) ^ 2 * Real.exp (-((j : ℝ) * ((k : ℝ) / n))) := by
      have hsub : (ℓ : ℝ) / ((n : ℝ) - 1) = 1 - ((j : ℝ) - 1) / ((n : ℝ) - 1) := by
        rw [hj_eq]; field_simp [hn1_pos.ne']; ring
      have hexp1 : ((ℓ : ℝ) / ((n : ℝ) - 1)) ^ k ≤ Real.exp ((k : ℝ) / ((n : ℝ) - 1)) *
          Real.exp (-((j : ℝ) * ((k : ℝ) / ((n : ℝ) - 1)))) :=
        (pow_le_pow_left₀ (by positivity) (hsub ▸ Real.one_sub_le_exp_neg _) k).trans_eq
          (by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
      have hkn_le : (k : ℝ) / n ≤ (k : ℝ) / ((n : ℝ) - 1) :=
        div_le_div_of_nonneg_left hk_pos.le hn1_pos (sub_le_self _ zero_le_one)
      exact hexp1.trans (mul_le_mul ((Real.exp_le_exp.mpr hkn).trans_eq (by rw [show (2 : ℝ) *
        Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul,
          Real.exp_log hn_pos]))
        (Real.exp_le_exp.mpr
          (by linarith only [mul_le_mul_of_nonneg_left hkn_le (Nat.cast_nonneg j)]))
        (Real.exp_pos _).le (by positivity))
    have hupj_le : (1 + p₀ * j / u₀) ^ (-(ℓ : ℤ)) ≤
        Real.exp (-((j : ℝ) * (((ℓ - 1 : ℕ) : ℝ) * p₀ / (u₀ + p₀ * j)))) := by
      have hupj : 0 < u₀ + p₀ * j := by positivity
      rw [zpow_neg, zpow_natCast, ← inv_pow, show (1 + p₀ * j / u₀)⁻¹ =
        1 - p₀ * j / (u₀ + p₀ * j) by field_simp [hu₀_pos.ne', hupj.ne']; ring]
      refine (pow_le_pow_left₀ (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith [hu₀_pos])
        hupj.le)) (Real.one_sub_le_exp_neg _) ℓ).trans ?_
      rw [← Real.exp_nat_mul, mul_neg]; refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [show (j : ℝ) * (((ℓ - 1 : ℕ) : ℝ) * p₀ / (u₀ + p₀ * j)) =
        ((ℓ - 1 : ℕ) : ℝ) * (p₀ * j / (u₀ + p₀ * j)) by ring]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le ℓ 1) (by positivity)
    have hgam := mul_le_mul_of_nonneg_left (rankTail_gamma_piece_le (j := j) (p := p₀)
      (a := 0) (b := u₀) hℓ1 hℓk hn2 rfl p.2.1 le_rfl) (Real.exp_pos 2).le
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
      h1e_le (by positivity : 0 ≤ 2 * Real.exp 1)) hratio_le (by positivity) (by positivity))
      hupj_le (by positivity) (by positivity)) (Real.exp_pos 2).le
    refine (heq_B2.le.trans (hgam.trans hstep)).trans_eq ?_; dsimp only [E]
    rw [mul_one, show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add, neg_mul, mul_add, neg_add,
      Real.exp_add]; ring
  have hB1_psi : ∀ {u : ℝ}, 0 < u → u ^ (ℓ - 1) * B₁ u ≤ Real.exp 2 * psiKernel ℓ j p₀ u := by
    intro u hu_pos; have hupj : 0 < u + p₀ * j := by positivity
    have hpow : u ^ (ℓ - 1) * (kernelF (u + p₀ * j)) ^ ℓ ≤ (u / (u + p₀ * j)) ^ (ℓ - 1) := by
      have := kernelF_pos (u + p₀ * j)
      nth_rw 2 [show ℓ = (ℓ - 1) + 1 by omega]; rw [pow_succ, ← mul_assoc, ← mul_pow]
      refine (mul_le_of_le_one_right (by positivity) (kernelF_le_one hupj.le)).trans ?_
      rw [div_eq_mul_one_div]; gcongr; rw [kernelF_of_ne_zero hupj.ne']
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(u + p₀ * j))]) hupj.le
    refine (show u ^ (ℓ - 1) * B₁ u = Real.exp 2 * (Real.exp (-((j : ℝ) * u)) * (u ^ (ℓ - 1) *
      (kernelF (u + p₀ * j)) ^ ℓ)) by dsimp only [B₁]; rw [neg_mul]; ring).le.trans
      (mul_le_mul_of_nonneg_left (psiKernel_apply ℓ j p₀ u ▸ mul_le_mul_of_nonneg_left hpow
        (Real.exp_pos _).le) (Real.exp_pos 2).le)
  have hI₂_le : ∫ u in Set.Ioo u₀ (p₀ * ℓ), u ^ (ℓ - 1) * B₁ u ≤
      Real.exp 2 * (n : ℝ) ^ 2 * Real.exp (-(j : ℝ) * E) := by
    have hmono : ∫ u in Set.Ioo u₀ (p₀ * ℓ), u ^ (ℓ - 1) * B₁ u ≤
        ∫ _ in Set.Ioo u₀ (p₀ * ℓ), Real.exp 2 * psiKernel ℓ j p₀ u₀ :=
      setIntegral_mono_on (((continuous_id.pow (ℓ - 1)).mul
          hB1_cont).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (integrableOn_const (μ := volume) measure_Ioo_lt_top.ne) measurableSet_Ioo fun u hu ↦
        (hB1_psi (hu₀_pos.trans hu.1)).trans (mul_le_mul_of_nonneg_left (psiKernel_antiOn p.2.1
          hu₀_pos hanti_bd le_rfl hu.1.le hu.1.le) (Real.exp_pos 2).le)
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hu₀_lt.le, smul_eq_mul] at hmono
    have hlen : p₀ * ℓ - u₀ ≤ (n : ℝ) ^ 2 := by
      have : p₀ * ℓ ≤ (n : ℝ) ^ 2 := by nlinarith only [p.2.2,
        (Nat.cast_le.mpr hℓn : (ℓ : ℝ) ≤ n), (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)]
      linarith [hu₀_pos]
    have hpsi_at : psiKernel ℓ j p₀ u₀ ≤ Real.exp (-(j : ℝ) * E) := by
      refine (psiKernel_at_le p.2.1 hu₀_pos).trans (Real.exp_le_exp.mpr ?_)
      have hkn_le := div_le_div_of_nonneg_left hk_pos.le hℓ_pos (Nat.cast_le.mpr hℓn)
      dsimp only [E]
      nlinarith only [hkn_le, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact hmono.trans ((mul_le_mul hlen (mul_le_mul_of_nonneg_left hpsi_at (Real.exp_pos 2).le)
      (mul_nonneg (Real.exp_pos 2).le (psiKernel_nonneg p.2.1 hu₀_pos.le)) (sq_nonneg _)).trans_eq
      (by ring))
  let q := (uniformSpacingsLaw ℓ).real {v : Fin ℓ → ℝ | (ℓ : ℝ) / k < maxSpacing v}
  have hI₃_le : ∫ x in Cube, h₃ (∑ i, x i) (fun i ↦ x i / ∑ r, x r) ≤
      ((ℓ - 1).factorial : ℝ)⁻¹ * p₀ ^ (-(ℓ : ℤ)) * Real.exp 2 * (n : ℝ) ^ 2 *
        Real.exp (-2 * (j : ℝ) * Real.sqrt (p₀ * ((ℓ - 1 : ℕ) : ℝ)) + (j : ℝ) ^ 2 * p₀ -
          ((ℓ - 1 : ℕ) : ℝ) * (ℓ : ℝ) / (k : ℝ)) := by
    have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ1
    let g3 (u : ℝ) : ℝ := if u ≤ u₀ then B₁ u else 0
    have hg3_int : IntegrableOn (fun u ↦ u ^ (ℓ - 1) * g3 u) (Set.Ioo 0 (p₀ * ℓ)) := by
      refine (((continuous_id.pow (ℓ - 1)).mul hB1_cont).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).mono' ((measurable_id.pow_const _).mul (Measurable.ite
        measurableSet_Iic hB1_cont.measurable measurable_const)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hnn : 0 ≤ g3 u := by dsimp only [g3]; split_ifs; exacts [hB1_nn u, le_rfl]
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu.1.le _) hnn)]
      exact mul_le_mul_of_nonneg_left (by dsimp only [g3]; split_ifs; exacts [le_rfl, hB1_nn u])
        (pow_nonneg hu.1.le _)
    have hinner_eq (s : ℝ) (hs : 0 < s) : ∫ v, h₃ s v ∂(uniformSpacingsLaw ℓ) =
      q * g3 (p₀ * s) := by
      have hps : 0 < p₀ * s := mul_pos hp_pos hs
      have hfun : h₃ s = fun v ↦ g3 (p₀ * s) • ({v : Fin ℓ → ℝ | (ℓ : ℝ) / k <
          maxSpacing v}.indicator (fun _ ↦ (1 : ℝ)) v) := by
        ext v; dsimp only [h₃, g3, smul_eq_mul, Set.indicator_apply]
        by_cases h1 : p₀ * s ≤
          u₀ <;> by_cases h2 : (ℓ : ℝ) / k < maxSpacing v <;> simp [hps, h1, h2]
      rw [hfun, integral_smul, integral_indicator (measurableSet_lt measurable_const
        measurable_maxSpacing), setIntegral_const, smul_eq_mul, smul_eq_mul]; ring
    have hv_int : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) ℓ),
        Integrable (h₃ s) (uniformSpacingsLaw ℓ) := Eventually.of_forall fun s ↦
      (integrable_const (B₁ (p₀ * s))).mono'
        (hh₃_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun v ↦ by
          rw [Real.norm_of_nonneg (hh₃_nn s v)]; dsimp only [h₃]; split_ifs
          exacts [le_rfl, hB1_nn _])
    have hs_int : IntegrableOn (fun s ↦ s ^ (ℓ - 1) * ∫ v, h₃ s v ∂(uniformSpacingsLaw ℓ))
        (Set.Ioo (0 : ℝ) ℓ) := IntegrableOn.congr_fun ((integrableOn_Ioo_scale_mul_left hℓ1
      hp_pos hg3_int).const_mul q) (fun s hs ↦ by rw [hinner_eq s hs.1]; ring) measurableSet_Ioo
    have hscale3 : ∫ s in Set.Ioo (0 : ℝ) ℓ, s ^ (ℓ - 1) * ∫ v, h₃ s v ∂(uniformSpacingsLaw ℓ) =
        q * (p₀ ^ (-(ℓ : ℤ)) * ∫ u in Set.Ioo 0 (p₀ * ℓ), u ^ (ℓ - 1) * g3 u) := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hinner_eq s hs.1],
        ← integral_Ioo_scale_mul_left hℓ1 hp_pos hg3_int, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
    have hsplit3 : ∫ u in Set.Ioo 0 (p₀ * ℓ), u ^ (ℓ - 1) * g3 u =
        ∫ u in Set.Ioc 0 u₀, u ^ (ℓ - 1) * B₁ u := by
      have hzero : ∫ u in Set.Ioo u₀ (p₀ * ℓ), u ^ (ℓ - 1) * g3 u = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          dsimp only [g3]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hu.1), mul_zero]
      rw [hIoo_split, setIntegral_union hdisj measurableSet_Ioo (hg3_int.mono_set fun _ h ↦
        ⟨h.1, h.2.trans_lt hu₀_lt⟩) (hg3_int.mono_set fun _ h ↦ ⟨hu₀_pos.trans h.1, h.2⟩), hzero,
        add_zero]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        dsimp only [g3]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h]
    have hI3_u : ∫ u in Set.Ioc 0 u₀, u ^ (ℓ - 1) * B₁ u ≤ Real.exp 2 * (n : ℝ) *
        Real.exp (-2 * (j : ℝ) * Real.sqrt (p₀ * ((ℓ - 1 : ℕ) : ℝ)) + (j : ℝ) ^ 2 * p₀) := by
      have hmono : ∫ u in Set.Ioc 0 u₀, u ^ (ℓ - 1) * B₁ u ≤
          ∫ _ in Set.Ioc 0 u₀, Real.exp 2 *
            Real.exp (-2 * (j : ℝ) * Real.sqrt (p₀ * ((ℓ - 1 : ℕ) : ℝ)) + (j : ℝ) ^ 2 * p₀) :=
        setIntegral_mono_on (((continuous_id.pow (ℓ - 1)).mul
            hB1_cont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (integrableOn_const (μ := volume) measure_Ioc_lt_top.ne) measurableSet_Ioc fun u hu ↦
          (hB1_psi hu.1).trans (mul_le_mul_of_nonneg_left (psiKernel_le_amgm p.2.1 hu.1)
            (Real.exp_pos 2).le)
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hu₀_pos.le, sub_zero, smul_eq_mul] at hmono
      have hu₀_le_n : u₀ ≤ (n : ℝ) := hu₀_lt.le.trans (by
        nlinarith only [p.2.2, (Nat.cast_le.mpr hℓn : (ℓ : ℝ) ≤ n), hℓ_pos])
      exact hmono.trans ((mul_le_mul_of_nonneg_right hu₀_le_n (by positivity)).trans_eq (by ring))
    have hq_le : q ≤ (n : ℝ) * Real.exp (-(((ℓ - 1 : ℕ) : ℝ) * (ℓ : ℝ) / (k : ℝ))) := by
      have h1lk : 0 ≤ 1 - (ℓ : ℝ) / k :=
        sub_nonneg.mpr ((div_le_one hk_pos).mpr (by exact_mod_cast hℓk))
      have hpow : (1 - (ℓ : ℝ) / k) ^ (ℓ - 1) ≤
          Real.exp (-(((ℓ - 1 : ℕ) : ℝ) * (ℓ : ℝ) / (k : ℝ))) := by
        refine (pow_le_pow_left₀ h1lk (Real.one_sub_le_exp_neg _) (ℓ - 1)).trans_eq ?_
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      exact (measureReal_mono (by simp only [Set.subset_def, Set.mem_ofPred_eq]; exact fun _ ↦
        le_of_lt) (measure_ne_top _ _)).trans ((prob_maxSpacing_ge_le hℓ1 ⟨by positivity,
        (div_le_one hk_pos).mpr (by exact_mod_cast hℓk)⟩).trans (mul_le_mul
        (by exact_mod_cast hℓn) hpow (pow_nonneg h1lk _) hn_pos.le))
    have hmul_qI := mul_le_mul hq_le hI3_u (setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      mul_nonneg (pow_nonneg hu.1.le _) (hB1_nn u)) (by positivity)
    refine (integral_cube_comp_sum_normalize_le hℓ1 hh₃_meas hh₃_nn hv_int hs_int).trans ?_
    rw [hscale3, hsplit3, mul_left_comm q]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul_qI (zpow_nonneg hp_pos.le
      (-(ℓ : ℤ)))) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
    rw [show ((ℓ - 1).factorial : ℝ)⁻¹ * (p₀ ^ (-(ℓ : ℤ)) * ((n : ℝ) * Real.exp (-(((ℓ -
      1 : ℕ) : ℝ) *
        (ℓ : ℝ) / (k : ℝ))) * (Real.exp 2 * (n : ℝ) * Real.exp (-2 * (j : ℝ) * Real.sqrt (p₀ *
        ((ℓ - 1 : ℕ) : ℝ)) + (j : ℝ) ^ 2 * p₀)))) = ((ℓ - 1).factorial : ℝ)⁻¹ * p₀ ^ (-(ℓ : ℤ)) *
      Real.exp 2 * (n : ℝ) ^ 2 * (Real.exp (-(((ℓ - 1 : ℕ) : ℝ) * (ℓ : ℝ) / (k : ℝ))) *
      Real.exp (-2 * (j : ℝ) * Real.sqrt (p₀ * ((ℓ - 1 : ℕ) : ℝ)) + (j : ℝ) ^ 2 * p₀)) by ring,
      ← Real.exp_add]; congr 2; ring
  have hfac_eq : (ℓ.factorial : ℝ) * (((ℓ - 1).factorial : ℝ)⁻¹) = ℓ := by
    rw [← Nat.mul_factorial_pred (by omega : ℓ ≠ 0), Nat.cast_mul, mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_one]
  have hp_pow : p₀ ^ ℓ * p₀ ^ (-(ℓ : ℤ)) = 1 := by
    rw [← zpow_natCast p₀ ℓ, ← zpow_add₀ hp_pos.ne', add_neg_cancel, zpow_zero]
  have hint_nn : 0 ≤ ∫ x in Cube, Iy x := setIntegral_nonneg hmeasCube fun x hx ↦
    setIntegral_nonneg hmeasCube fun y hy ↦ mul_nonneg (mul_nonneg (Finset.sum_nonneg fun m _ ↦
      coeff_rankGenPoly_nonneg p.2 (fun i ↦ hx i trivial) (fun j ↦ hy j trivial) (m - ℓ))
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (sub_nonneg.mpr (by nlinarith [p.2.1, p.2.2,
        (hx i trivial).1, (hx i trivial).2])) _)) (Finset.prod_nonneg fun j _ ↦ pow_nonneg
      (sub_nonneg.mpr (by nlinarith [p.2.1, p.2.2, (hy j trivial).1, (hy j trivial).2])) _)
  have hpre : (n.choose ℓ : ℝ) ^ 2 * ℓ.factorial * p₀ ^ ℓ * (1 - p₀) ^ (j ^ 2) ≤
      (n.choose ℓ : ℝ) ^ 2 * ℓ.factorial * p₀ ^ ℓ := mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]))
  have hg12_bd : ∫ x in Cube, g₁₂ (∑ i, x i) ≤ ((ℓ - 1).factorial : ℝ)⁻¹ * p₀ ^ (-(ℓ : ℤ)) *
      ((Real.exp 2 + 2 * Real.exp 3) * (n : ℝ) ^ 2 * Real.exp (-(j : ℝ) * E)) :=
    hg12_int_le.trans (mul_le_mul_of_nonneg_left
      (by rw [hsplit_int]; linarith only [hI₁_le, hI₂_le]) (by positivity))
  have hcomb_cube := ((setIntegral_mono_on (integrableOn_rankTail_upper_cube ℓ k n p₀)
    (hg12_cube.add hh3_cube) hmeasCube hpt).trans_eq (integral_add hg12_cube hh3_cube)).trans
    (add_le_add hg12_bd hI₃_le)
  have hscale_bd {X : ℝ} (hX : 0 ≤ X) : (n.choose ℓ : ℝ) ^ 2 * ℓ.factorial * p₀ ^ ℓ *
      (((ℓ - 1).factorial : ℝ)⁻¹ * p₀ ^ (-(ℓ : ℤ)) * X) ≤ (n.choose ℓ : ℝ) ^ 2 * n * X := by
    rw [show (n.choose ℓ : ℝ) ^ 2 * ℓ.factorial * p₀ ^ ℓ * (((ℓ - 1).factorial : ℝ)⁻¹ * p₀ ^
          (-(ℓ : ℤ)) * X) = (n.choose ℓ : ℝ) ^ 2 * ((ℓ.factorial : ℝ) *
        ((ℓ - 1).factorial : ℝ)⁻¹) * (p₀ ^ ℓ * p₀ ^ (-(ℓ : ℤ))) * X by ring, hfac_eq, hp_pow,
      mul_one]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hℓn) (by positivity)) hX
  refine (mul_le_mul hpre hcomb_cube hint_nn (by positivity)).trans ?_
  rw [mul_add]; refine add_le_add ((hscale_bd (by positivity)).trans_eq (by ring)) ?_
  rw [show ((ℓ - 1).factorial : ℝ)⁻¹ * p₀ ^ (-(ℓ : ℤ)) * Real.exp 2 * (n : ℝ) ^ 2 *
      Real.exp (-2 * (j : ℝ) * Real.sqrt (p₀ * ((ℓ - 1 : ℕ) : ℝ)) + (j : ℝ) ^ 2 * p₀ -
        ((ℓ - 1 : ℕ) : ℝ) * (ℓ : ℝ) / (k : ℝ)) = ((ℓ - 1).factorial : ℝ)⁻¹ * p₀ ^ (-(ℓ : ℤ)) *
      (Real.exp 2 * (n : ℝ) ^ 2 * Real.exp (-2 * (j : ℝ) * Real.sqrt (p₀ * ((ℓ - 1 : ℕ) : ℝ)) +
        (j : ℝ) ^ 2 * p₀ - ((ℓ - 1 : ℕ) : ℝ) * (ℓ : ℝ) / (k : ℝ))) by ring]
  exact (hscale_bd (by positivity)).trans_eq (by ring)

/-! ### 3. Theorem 4 Part (ii): Upper Tail of `maxTotalRankLeft` -/

/-- Upper-tail bound for `maxTotalRankLeft` in the subcritical regime `p(n) = c log^2 n / n`
with `0 < c < 1`: for every `0 < ε < 1`, `P(⌊(1 + ε) √(p n^3)⌋ ≤ Q_n^{(+)}) → 0`. -/
theorem maxTotalRankLeft_subcritical_upperTail {c ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3)) ≤
        maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2)}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ_half, hδ_gap⟩ := exists_subcritical_upper_delta hε0 hε1
  let κ := ε ^ 2 / (4 * (1 + ε)); let C₁ := 2 * (Real.exp 2 + 2 * Real.exp 3); let C₂ :=
    2 * Real.exp 2
  have hκ_pos : 0 < κ := by positivity
  have hsqrt_c_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hsqrt_c_le1 : Real.sqrt c ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt hc1.le
  have h1m_c_pos : 0 < 1 - Real.sqrt c := sub_pos.mpr (Real.sqrt_one ▸ Real.sqrt_lt_sqrt hc0.le hc1)
  have hsqrt_top := Real.tendsto_sqrt_atTop.comp (tendsto_mul_p_atTop hc0 hp)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top := Real.tendsto_log_atTop.comp hlog_top
  have hloglog_le : ∀ᶠ n : ℕ in atTop,
      4 * Real.log (Real.log n) + 2 ≤ κ * Real.sqrt ((n : ℝ) * (p n : ℝ)) := by
    have hsum : Tendsto (fun n : ℕ ↦ 4 * (Real.log (Real.log n) / Real.log n) + 2 / Real.log n)
        atTop (𝓝 0) := by
      simpa using ((((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp
        hlog_top).congr fun _ ↦ by simp [Real.rpow_one]).const_mul 4).add
        (tendsto_const_nhds.div_atTop hlog_top)
    filter_upwards [eventually_ge_atTop 8, hp,
      hsum.eventually_le_const (mul_pos hκ_pos hsqrt_c_pos)] with n hn8 hpn hbd
    have hlog_pos : 0 < Real.log n := by linarith only [log_gt_two_of_ge_eight hn8]
    rw [sqrt_mul_p_eq hc0 hn8 hpn]
    linarith only [mul_le_mul_of_nonneg_right hbd hlog_pos.le, show (4 * (Real.log (Real.log n) /
      Real.log n) + 2 / Real.log n) * Real.log n = 4 * Real.log (Real.log n) + 2 by
      field_simp [hlog_pos.ne']]
  have hkn_ev : ∀ᶠ n : ℕ in atTop, (1 + ε) * Real.sqrt c * ((n : ℝ) / ((n : ℝ) - 1)) ≤ 2 := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hdiv1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      refine (inv_one (G := ℝ) ▸ (tendsto_inv_iff₀ (one_ne_zero : (1 : ℝ) ≠ 0)).mpr h1).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      field_simp [(by positivity : (n : ℝ) ≠ 0), (by linarith : (n : ℝ) - 1 ≠ 0)]
    exact ((hdiv1.const_mul ((1 + ε) * Real.sqrt c)).congr fun _ ↦ by ring).eventually_le_const
      (by simpa only [mul_one] using (by nlinarith only [hε1, hsqrt_c_pos, hsqrt_c_le1] :
        (1 + ε) * Real.sqrt c < 2))
  have hll2_ev : ∀ᶠ n : ℕ in atTop,
      (216 / c) * ((Real.log (Real.log n)) ^ 2 / Real.log n) ≤ 1 / (32 * Real.sqrt c) := by
    have hsq : Tendsto (fun n : ℕ ↦ (Real.log (Real.log n)) ^ 2 / Real.log n) atTop (𝓝 0) := by
      refine (zero_pow (M₀ := ℝ) (by norm_num : 2 ≠ 0) ▸ (((isLittleO_log_rpow_atTop (by norm_num :
        (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp hlog_top).pow 2).congr' ?_
      filter_upwards [eventually_ge_atTop 8] with n hn8
      have hlog_pos : 0 < Real.log n := by linarith only [log_gt_two_of_ge_eight hn8]
      dsimp only [Function.comp_def]; rw [div_pow, ← Real.rpow_natCast ((Real.log n) ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul hlog_pos.le]; norm_num
    exact (mul_zero (216 / c) ▸ hsq.const_mul (216 / c)).eventually_le_const (by positivity)
  let decay₁ (n : ℕ) := Real.exp (-(κ * Real.sqrt c * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n))
  let decay₂ (n : ℕ) := Real.exp (-((1 / (32 * Real.sqrt c)) * (n : ℝ) / Real.log n))
  let tailTerm (n : ℕ) := (constrainedModelLaw n (p n)).real {z : ModelSpace n |
    partialStableSize (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ∉
      subcriticalWindow c p n} + C₁ * (n : ℝ) ^ 4 * decay₁ n + C₂ * (n : ℝ) ^ 4 * decay₂ n
  let Ev (n : ℕ) : Set (ModelSpace n) := {z | Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) *
    (n : ℝ) ^ 3)) ≤ maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1)
    (Function.curry z.2.2)}
  have hbound : ∀ᶠ n : ℕ in atTop, 0 ≤ (constrainedModelLaw n (p n)).real (Ev n) ∧
      (constrainedModelLaw n (p n)).real (Ev n) ≤ tailTerm n := by
    filter_upwards [eventually_ge_atTop 8, subcriticalWindow_uniform_bounds hc0 hc1 hp hδ_pos,
      choose_sq_le_exp_subcriticalWindow hc0 hc1 hp, hsqrt_top.eventually_ge_atTop 9,
      hloglog_top.eventually_ge_atTop 1, (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0)).eventually_le_const (lt_min hδ_pos hε0),
      hloglog_le, hkn_ev, hll2_ev]
      with n hn8 ⟨⟨hp_pos, hn4, hsqrt_np⟩, hwin⟩ hch_win hR9 hll1 hn_inv hll_le hkn_c hll2_c
    dsimp only [Function.comp_def] at hR9 hll1; refine ⟨measureReal_nonneg, ?_⟩
    set k := Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))
    set R := Real.sqrt ((n : ℝ) * (p n : ℝ))
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log n := by linarith only [log_gt_two_of_ge_eight hn8]
    have hR_pos : 0 < R := by linarith only [hR9]
    have hnp_eq_R2 : (n : ℝ) * (p n : ℝ) = R ^ 2 :=
      (Real.sq_sqrt (mul_nonneg hn_pos.le (p n).2.1)).symm
    have hsqrt_p3 : Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3) = (n : ℝ) * R := by
      rw [show (p n : ℝ) * (n : ℝ) ^ 3 = ((n : ℝ) * (p n : ℝ)) * (n : ℝ) ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg hn_pos.le (p n).2.1), Real.sqrt_sq hn_pos.le, mul_comm]
    have hk_ub : (k : ℝ) ≤ (1 + ε) * (n : ℝ) * R :=
      (Nat.floor_le (by positivity)).trans_eq (by rw [hsqrt_p3]; ring)
    have h1_le_δn : 1 ≤ δ * (n : ℝ) := (div_mul_cancel₀ (1 : ℝ) hn_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right (hn_inv.trans (min_le_left _ _)) hn_pos.le)
    have h1_le_εn : 1 ≤ ε * (n : ℝ) := (div_mul_cancel₀ (1 : ℝ) hn_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right (hn_inv.trans (min_le_right _ _)) hn_pos.le)
    have hfloor_lb : (1 + ε) * ((n : ℝ) * R) - 1 < (k : ℝ) :=
      hsqrt_p3 ▸ sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
    have hk_gt_nR : (n : ℝ) * R < (k : ℝ) := by nlinarith only [hfloor_lb, h1_le_εn, hR9]
    have hkn_lb : (1 + ε - δ) * R < (k : ℝ) / n :=
      (lt_div_iff₀ hn_pos).mpr (by nlinarith only [hfloor_lb, h1_le_δn, hR9])
    have hkn_ub : (k : ℝ) / ((n : ℝ) - 1) ≤ 2 * Real.log n := by
      have hn8_r : (8 : ℝ) ≤ n := by exact_mod_cast hn8
      refine (div_le_div_of_nonneg_right hk_ub (by linarith [hn8_r] : 0 ≤ (n : ℝ) - 1)).trans
        ((le_of_eq (by rw [hsqrt_np]; ring)).trans (mul_le_mul_of_nonneg_right hkn_c hlog_pos.le))
    let S := subcriticalWindow c p n
    let term (ℓ : ℕ) := (n.choose ℓ : ℝ) ^ 2 * ℓ.factorial * (p n : ℝ) ^ ℓ *
      (1 - (p n : ℝ)) ^ ((n - ℓ) ^ 2) * ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
        ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1), (∑ m ∈ Finset.Icc (max ℓ k)
          (ℓ ^ 2), (rankGenPoly ℓ (p n : ℝ) x y).coeff (m - ℓ)) * (∏ i : Fin ℓ,
          (1 - (p n : ℝ) * x i) ^ (n - ℓ)) * (∏ j : Fin ℓ, (1 - (p n : ℝ) * y j) ^ (n - ℓ))
    have hprob_le :=
      prob_maxTotalRankLeft_ge_bound (p n) k S fun _ hℓS ↦ subcriticalWindow_le c p hℓS
    have hterm_uni : ∀ ℓ ∈ S, term ℓ ≤ (Real.exp 2 + 2 * Real.exp 3) * (n : ℝ) ^ 3 * decay₁ n +
        Real.exp 2 * (n : ℝ) ^ 3 * decay₂ n := by
      intro ℓ hℓS; have hℓn := subcriticalWindow_le c p hℓS
      obtain ⟨hℓ4, hℓ_half, hℓ_δ, hj1, hj_gt, _, hpj_le⟩ := hwin ℓ hℓS
      have hℓ_pos : (0 : ℝ) < ℓ := by positivity
      have hℓk : ℓ ≤ k := by exact_mod_cast (show (ℓ : ℝ) ≤ k by
        have : (n : ℝ) ≤ (n : ℝ) * R := by nlinarith only [hn_pos, hR9]
        exact (Nat.cast_le.mpr hℓn).trans (this.trans hk_gt_nR.le))
      have hu₀_ge_R : R < (k : ℝ) / ℓ := ((le_mul_of_one_le_right hR_pos.le ((one_le_div hℓ_pos).mpr
        (Nat.cast_le.mpr hℓn))).trans_eq (by rw [← mul_div_assoc, mul_comm R (n : ℝ)])).trans_lt
        (div_lt_div_of_pos_right hk_gt_nR hℓ_pos)
      have hu₀_ub : (k : ℝ) / ℓ ≤ ((1 + ε) / (1 - δ)) * R := (div_le_div₀ (by positivity) hk_ub
        (mul_pos (by linarith only [hδ_half]) hn_pos) hℓ_δ).trans_eq (by field_simp [hn_pos.ne'])
      have hu₀_lt : (k : ℝ) / ℓ < (p n : ℝ) * ℓ := by
        have h4R := hu₀_ub.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith only
          [hδ_half])).mpr (by linarith only [hε1, hδ_half]) : (1 + ε) / (1 - δ) ≤ 4) hR_pos.le)
        nlinarith only [h4R, hR9, hℓ_half, hnp_eq_R2, hp_pos]
      have hanti_bd : (p n : ℝ) * ((ℓ - 1 : ℕ) : ℝ) ≤ ((k : ℝ) / ℓ) ^ 2 :=
        ((mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.sub_le ℓ 1).trans hℓn :
          ((ℓ - 1 : ℕ) : ℝ) ≤ n) (p n).2.1).trans_eq (by rw [mul_comm, hnp_eq_R2])).trans
          (pow_le_pow_left₀ hR_pos.le hu₀_ge_R.le 2)
      have hdet := upperTail_term_le hn4 hℓ4 hℓn hℓk hj1 (p n) hp_pos hu₀_lt hanti_bd hkn_ub
      have hℓ_sub_lb : (1 - 2 * δ) * n ≤ ((ℓ - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]; linarith only [hℓ_δ, h1_le_δn]
      let E : ℝ := (k : ℝ) / n + ((ℓ - 1 : ℕ) : ℝ) * (p n : ℝ) /
        ((k : ℝ) / ℓ + (p n : ℝ) * ((n - ℓ : ℕ) : ℝ))
      have hE_lb : (2 + 2 * κ) * R ≤ E := by
        have hfrac_lb : ((1 - 2 * δ) / ((1 + ε) / (1 - δ) + δ)) * R ≤ ((ℓ - 1 : ℕ) : ℝ) *
            (p n : ℝ) / ((k : ℝ) / ℓ + (p n : ℝ) * ((n - ℓ : ℕ) : ℝ)) := by
          have hrew : ((1 - 2 * δ) / ((1 + ε) / (1 - δ) + δ)) * R =
              ((p n : ℝ) * ((1 - 2 * δ) * n)) / (((1 + ε) / (1 - δ) + δ) * R) := by
            rw [mul_left_comm, mul_comm (p n : ℝ) (n : ℝ), hnp_eq_R2]
            field_simp [hR_pos.ne']
          rw [hrew]
          have hk1 : 1 ≤ k := (by omega : 1 ≤ ℓ).trans hℓk
          exact div_le_div₀ (by positivity) (by nlinarith only [hℓ_sub_lb, hp_pos]) (by positivity)
            (by linarith only [hu₀_ub, hpj_le])
        have h2κ : 2 * κ = ε ^ 2 / (2 * (1 + ε)) := by
          dsimp only [κ]; field_simp [(by positivity : 1 + ε ≠ 0)]; ring
        have hlin := mul_le_mul_of_nonneg_right (by linarith only [hδ_gap, h2κ] :
          2 + 2 * κ ≤ (1 + ε - δ) + (1 - 2 * δ) / ((1 + ε) / (1 - δ) + δ)) hR_pos.le
        rw [add_mul] at hlin; dsimp only [E]; linarith only [hkn_lb, hfrac_lb, hlin]
      have hexp1 : (n.choose ℓ : ℝ) ^ 2 * Real.exp (-((n - ℓ : ℕ) : ℝ) * E) ≤ decay₁ n := by
        have hj_nn : (0 : ℝ) ≤ ((n - ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
        have h1 : (n.choose ℓ : ℝ) ^ 2 * Real.exp (-((n - ℓ : ℕ) : ℝ) * E) ≤
            Real.exp (-((n - ℓ : ℕ) : ℝ) * (κ * R)) := by
          refine (mul_le_mul (hch_win ℓ hℓS) (Real.exp_le_exp.mpr (by
            simp_rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left hE_lb hj_nn)))
            (Real.exp_pos _).le (by positivity)).trans ?_
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          linarith only [mul_le_mul_of_nonneg_left hll_le hj_nn, show 2 * ((n - ℓ : ℕ) : ℝ) *
            (R + 2 * Real.log (Real.log n) + 1) + -((n - ℓ : ℕ) : ℝ) * ((2 + 2 * κ) * R) =
            -((n - ℓ : ℕ) : ℝ) * (2 * κ * R) + ((n - ℓ : ℕ) : ℝ) *
            (4 * Real.log (Real.log n) + 2) by ring]
        dsimp only [decay₁]; refine h1.trans (Real.exp_le_exp.mpr ?_)
        have heq2 : (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 * (κ * R) =
            κ * Real.sqrt c * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n := by
          rw [hsqrt_np]; field_simp [hlog_pos.ne']
        linarith only [mul_le_mul_of_nonneg_right hj_gt.le (by positivity : 0 ≤ κ * R), heq2]
      have hexp2 : (n.choose ℓ : ℝ) ^ 2 * Real.exp (-2 * ((n - ℓ : ℕ) : ℝ) *
          Real.sqrt ((p n : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) + ((n - ℓ : ℕ) : ℝ) ^ 2 * (p n : ℝ) -
          ((ℓ - 1 : ℕ) : ℝ) * (ℓ : ℝ) / (k : ℝ)) ≤ decay₂ n := by
        set j := n - ℓ
        have hjp_lt : (j : ℝ) * (p n : ℝ) < 6 * Real.log (Real.log n) := by
          have hj_lt : (j : ℝ) < 3 * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) := by linarith only
            [((mem_subcriticalWindow_iff c p n ℓ).mp hℓS).2.1, (Nat.cast_sub hℓn : (j : ℝ) = n - ℓ)]
          have hlog_R : Real.log (R ^ 2) ≤ 2 * Real.log (Real.log n) := by
            rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left (Real.log_le_log hR_pos
              (hsqrt_np ▸ mul_le_of_le_one_left hlog_pos.le hsqrt_c_le1)) (by norm_num)
          linarith only [(lt_div_iff₀ hp_pos).mp (hnp_eq_R2 ▸ hj_lt), hlog_R]
        have hj_le : (j : ℝ) ≤ 6 * (n : ℝ) * Real.log (Real.log n) / R ^ 2 := by
          have := mul_le_mul_of_nonneg_right hjp_lt.le (inv_nonneg.mpr hp_pos.le)
          rw [mul_assoc, mul_inv_cancel₀ hp_pos.ne', mul_one] at this
          refine this.trans_eq ?_; rw [show (p n : ℝ) = R ^ 2 / n by
            rw [← hnp_eq_R2]; field_simp [hn_pos.ne']]; field_simp [hR_pos.ne']
        have hsqrt_diff : R - Real.sqrt ((p n : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) ≤
          2 * (j : ℝ) * (p n : ℝ) := by
          set B := Real.sqrt ((p n : ℝ) * ((ℓ - 1 : ℕ) : ℝ))
          have hdiff : R ^ 2 - B ^ 2 ≤ 2 * (j : ℝ) * (p n : ℝ) := by
            rw [← hnp_eq_R2]; dsimp only [B]
            rw [Real.sq_sqrt (by positivity), Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one,
              show (n : ℝ) * (p n : ℝ) - (p n : ℝ) * ((ℓ : ℝ) - 1) = ((j : ℝ) + 1) * (p n : ℝ) by
                rw [(Nat.cast_sub hℓn : (j : ℝ) = n - ℓ)]; ring]
            nlinarith only [(by exact_mod_cast hj1 : (1 : ℝ) ≤ j), hp_pos]
          have hRB1 : 1 ≤ R + B := by
            linarith only [hR9, Real.sqrt_nonneg ((p n : ℝ) * ((ℓ - 1 : ℕ) : ℝ))]
          rcases le_or_gt (R - B) 0 with h | h
          · nlinarith only [h, hp_pos, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
          · nlinarith only [hdiff, hRB1, h]
        have hll_nn : 0 ≤ Real.log (Real.log n) := by linarith only [hll1]
        have h4jp : 2 * (j : ℝ) * (R - Real.sqrt ((p n : ℝ) * ((ℓ - 1 : ℕ) : ℝ))) ≤
            4 * ((j : ℝ) ^ 2 * (p n : ℝ)) :=
          (mul_le_mul_of_nonneg_left hsqrt_diff (by positivity)).trans_eq (by ring)
        have h5jp : 5 * ((j : ℝ) ^ 2 * (p n : ℝ)) ≤
          180 * ((n : ℝ) * (Real.log (Real.log n)) ^ 2 / R ^ 2) :=
          (show 5 * ((j : ℝ) ^ 2 * (p n : ℝ)) = 5 * (j : ℝ) * ((j : ℝ) * (p n : ℝ)) by ring).symm ▸
            (mul_le_mul (mul_le_mul_of_nonneg_left hj_le (by norm_num)) hjp_lt.le (by positivity)
              (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by positivity) hll_nn)
                (sq_nonneg R)))).trans_eq (by ring)
        have h2j_log : 2 * (j : ℝ) * (2 * Real.log (Real.log n) + 1) ≤
            36 * ((n : ℝ) * (Real.log (Real.log n)) ^ 2 / R ^ 2) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left hj_le (by norm_num)) (by linarith only [hll1] :
            2 * Real.log (Real.log n) + 1 ≤ 3 * Real.log (Real.log n)) (by linarith only [hll1])
            (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by positivity) hll_nn)
              (sq_nonneg R)))).trans_eq (by ring)
        have h216 : 216 * ((n : ℝ) * (Real.log (Real.log n)) ^ 2 / R ^ 2) ≤
            (1 / (32 * Real.sqrt c)) * (n : ℝ) / Real.log n := by
          rw [show R ^ 2 = c * (Real.log n) ^ 2 by rw [hsqrt_np, mul_pow, Real.sq_sqrt hc0.le],
            show 216 * ((n : ℝ) * (Real.log (Real.log n)) ^ 2 / (c * (Real.log n) ^ 2)) =
            ((216 / c) * ((Real.log (Real.log n)) ^ 2 / Real.log n)) * ((n : ℝ) / Real.log n) by
            field_simp [hc0.ne', hlog_pos.ne']]
          exact (mul_le_mul_of_nonneg_right hll2_c (by positivity)).trans_eq (by ring)
        have hpos_bd : 2 * (j : ℝ) * (R - Real.sqrt ((p n : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) +
            2 * Real.log (Real.log n) + 1) + (j : ℝ) ^ 2 * (p n : ℝ) ≤
            (1 / (32 * Real.sqrt c)) * (n : ℝ) / Real.log n := by
          rw [show 2 * (j : ℝ) * (R - Real.sqrt ((p n : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) +
            2 * Real.log (Real.log n) + 1) + (j : ℝ) ^ 2 * (p n : ℝ) =
            2 * (j : ℝ) * (R - Real.sqrt ((p n : ℝ) * ((ℓ - 1 : ℕ) : ℝ))) +
            2 * (j : ℝ) * (2 * Real.log (Real.log n) + 1) + (j : ℝ) ^ 2 * (p n : ℝ) by ring]
          linarith only [h4jp, h5jp, h2j_log, h216]
        have hneg_bd : (1 / (16 * Real.sqrt c)) * (n : ℝ) / Real.log n ≤
            ((ℓ - 1 : ℕ) : ℝ) * (ℓ : ℝ) / (k : ℝ) := by
          have hn8_r : (8 : ℝ) ≤ n := by exact_mod_cast hn8
          have hℓ1_lb : (n : ℝ) / 4 ≤ ((ℓ - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]; linarith only [hℓ_half, hn8_r]
          calc (1 / (16 * Real.sqrt c)) * (n : ℝ) / Real.log n =
                ((n : ℝ) ^ 2 / 8) / (2 * (n : ℝ) * R) := by
                  rw [hsqrt_np]; field_simp [hn_pos.ne', hlog_pos.ne', hsqrt_c_pos.ne']; ring
            _ ≤ ((ℓ - 1 : ℕ) : ℝ) * (ℓ : ℝ) / (k : ℝ) := div_le_div₀ (by positivity)
                (by nlinarith only [hℓ1_lb, hℓ_half, hn_pos]) (lt_trans (mul_pos hn_pos hR_pos)
                hk_gt_nR) (by nlinarith only [hk_ub, hε1, mul_pos hn_pos hR_pos])
        refine (mul_le_mul_of_nonneg_right (hch_win ℓ hℓS) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]; dsimp only [decay₂]; refine Real.exp_le_exp.mpr ?_
        have hhalf : (1 / (32 * Real.sqrt c)) * (n : ℝ) / Real.log n =
            (1 / (16 * Real.sqrt c)) * (n : ℝ) / Real.log n / 2 := by ring
        dsimp only [j] at hpos_bd ⊢; linarith only [hpos_bd, hneg_bd, hhalf]
      exact hdet.trans (add_le_add
        ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans_eq' (by ring))
        ((mul_le_mul_of_nonneg_left hexp2 (by positivity)).trans_eq' (by ring)))
    have hsum_le : ∑ ℓ ∈ S, term ℓ ≤ C₁ * (n : ℝ) ^ 4 * decay₁ n + C₂ * (n : ℝ) ^ 4 * decay₂ n := by
      have hSc : (S.card : ℝ) ≤ 2 * n := by exact_mod_cast (show S.card ≤ 2 * n by
        dsimp only [S]; rw [subcriticalWindow_def]
        exact ((Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))).trans (by omega))
      exact ((Finset.sum_le_sum hterm_uni).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right hSc (by positivity)).trans_eq (by dsimp only [C₁, C₂]; ring))
    exact hprob_le.trans (by linarith only [hsum_le])
  have htail_tend : Tendsto tailTerm atTop (𝓝 0) := by
    dsimp only [tailTerm, decay₁, decay₂]
    have h4 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 * Real.exp (-((1 / (32 * Real.sqrt c)) * (n : ℝ) /
        Real.log n))) atTop (𝓝 0) :=
      (tendsto_nat_pow_mul_exp_subcritical 4 (by positivity :
        0 < 1 / (32 * Real.sqrt c)) one_pos).congr'
        (Eventually.of_forall fun n ↦ by simp [Real.rpow_one])
    simpa only [add_zero, mul_zero, mul_assoc] using ((prob_not_mem_subcriticalWindow_tendsto_zero
      hc0 hc1 hp).add ((tendsto_nat_pow_mul_exp_subcritical 4 (mul_pos hκ_pos hsqrt_c_pos)
      h1m_c_pos).const_mul C₁)).add (h4.const_mul C₂)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_tend
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-! ### 4. Combined Theorem 4 (`totalRankLeft` and `totalRankRight` Concentration) -/

private lemma measureReal_all_false_of_p_zero (n : ℕ) : (constrainedModelLaw n 0).real
    {z : ModelSpace n | ∀ ij : Fin n × Fin n, z.2.2 ij = false} = 1 := by
  let S₀ : Set (Fin n × Fin n → Bool) := Set.univ.pi fun _ ↦ ({false} : Set Bool)
  have hmp : MeasurePreserving (Prod.snd ∘ Prod.snd : ModelSpace n → (Fin n × Fin n → Bool))
      (constrainedModelLaw n 0)
      (Measure.pi fun _ : Fin n × Fin n ↦ bernoulliMeasure true false 0) :=
    constrainedModelLaw_def n 0 ▸ measurePreserving_snd.comp measurePreserving_snd
  rw [show {z : ModelSpace n | ∀ ij : Fin n × Fin n, z.2.2 ij = false} =
        (Prod.snd ∘ Prod.snd) ⁻¹' S₀ by ext z; simp [S₀],
      measureReal_def, hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦
        measurableSet_singleton false).nullMeasurableSet,
      Measure.pi_pi (fun _ : Fin n × Fin n ↦ bernoulliMeasure true false 0)]
  have hpt : bernoulliMeasure true false (0 : unitInterval) {false} = 1 := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem (0 : unitInterval) (measurableSet_singleton false)
      (by simp) rfl]; simp
  simp

private lemma min_max_eq_zero_of_all_false {n : ℕ} {X Y : Fin n → Fin n → ℝ}
    {A : Fin n → Fin n → Bool} (hA : ∀ i j, A i j = false) :
    minTotalRankLeft X Y A = 0 ∧ maxTotalRankLeft X Y A = 0 := by
  have hzero : ∀ M : Finset (Fin n × Fin n),
      StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M → M = ∅ := fun M hM ↦
    Finset.eq_empty_of_forall_notMem fun e he ↦ by
      have hadm := (StableMatching.isAdmissible_def _ _).mp
        ((StableMatching.isStable_iff _ _ _ _).mp hM).2.1 e he
      rw [admRel_iff, hA e.1 e.2] at hadm; exact Bool.false_ne_true hadm
  obtain ⟨M₁, hM₁, hmin⟩ := exists_isStable_totalRankLeft_eq_min X Y A
  obtain ⟨M₂, hM₂, hmax⟩ := exists_isStable_totalRankLeft_eq_max X Y A
  rw [hzero M₁ hM₁, StableMatching.totalRankLeft_empty] at hmin
  rw [hzero M₂ hM₂, StableMatching.totalRankLeft_empty] at hmax; exact ⟨hmin.symm, hmax.symm⟩

private lemma nonneg_of_tendsto_p {c : ℝ} {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) : 0 ≤ c := by
  obtain ⟨n, hn2, hpn⟩ := ((eventually_ge_atTop 2).and hp).exists
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < n := by positivity
  by_contra hlt; linarith only [(p n).2.1, hpn, div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (not_le.mp hlt) (sq_pos_of_pos hlog_pos)) hn_pos]

/-- Full Theorem 4 for left total ranks (`0 ≤ c < 1`): in the subcritical regime
`p(n) = c log^2 n / n`, `⌊(1 - ε) √(p n^3)⌋ ≤ Q_n^{(-)} ≤ Q_n^{(+)} ≤ ⌊(1 + ε) √(p n^3)⌋` whp. -/
theorem totalRankLeft_subcritical_concentration {c ε : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3)) ≤
        minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ∧
      minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ≤
        maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ∧
      maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ≤
        Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}) atTop (𝓝 1) := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · refine tendsto_const_nhds.congr' ?_; filter_upwards [hp] with n hpn
    have hp0 : p n = (0 : unitInterval) := Subtype.ext (hpn.trans (by simp))
    rw [hp0, Set.Icc.coe_zero, zero_mul, Real.sqrt_zero, mul_zero, mul_zero, Nat.floor_zero]
    symm; refine le_antisymm measureReal_le_one ?_; rw [← measureReal_all_false_of_p_zero n]
    refine measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _)
    obtain ⟨hmin, hmax⟩ := min_max_eq_zero_of_all_false (X := Function.curry z.1)
      (Y := Function.curry z.2.1) (A := Function.curry z.2.2) fun i j ↦ hz (i, j)
    simp only [Set.mem_ofPred_eq, hmin, hmax, le_refl, and_self]
  · let k₁ (n : ℕ) := Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))
    let k₂ (n : ℕ) := Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))
    let E (n : ℕ) : Set (ModelSpace n) := {z | k₁ n ≤ minTotalRankLeft (Function.curry z.1)
        (Function.curry z.2.1) (Function.curry z.2.2) ∧ minTotalRankLeft (Function.curry z.1)
        (Function.curry z.2.1) (Function.curry z.2.2) ≤ maxTotalRankLeft (Function.curry z.1)
        (Function.curry z.2.1) (Function.curry z.2.2) ∧ maxTotalRankLeft (Function.curry z.1)
        (Function.curry z.2.1) (Function.curry z.2.2) ≤ k₂ n}
    have hE_meas (n : ℕ) : MeasurableSet (E n) := ((measurable_minTotalRankLeft n).prodMk
      (measurable_maxTotalRankLeft n)) (MeasurableSet.of_discrete (s := {q : ℕ × ℕ | k₁ n ≤ q.1 ∧
      q.1 ≤ q.2 ∧ q.2 ≤ k₂ n}))
    have hsub (n : ℕ) : (E n)ᶜ ⊆ {z : ModelSpace n | minTotalRankLeft (Function.curry z.1)
        (Function.curry z.2.1) (Function.curry z.2.2) ≤ k₁ n} ∪ {z : ModelSpace n | k₂ n ≤
        maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2)} := by
      intro z hz; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le, E] at hz
      by_cases h1 : k₁ n ≤ minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2)
      · exact Or.inr (Nat.le_of_lt (hz h1 (minTotalRankLeft_le_maxTotalRankLeft _ _ _)))
      · exact Or.inl (Nat.le_of_lt (not_le.mp h1))
    have hcompl : Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real (E n)ᶜ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (add_zero (0 : ℝ) ▸
        (minTotalRankLeft_subcritical_lowerTail hc_pos hc1 hε0 hε1 hp).add
          (maxTotalRankLeft_subcritical_upperTail hc_pos hc1 hε0 hε1 hp))
        (fun _ ↦ measureReal_nonneg) fun n ↦ (measureReal_mono (hsub n) (measure_ne_top _ _)).trans
          (measureReal_union_le _ _)
    refine (sub_zero (1 : ℝ) ▸ tendsto_const_nhds.sub hcompl).congr fun n ↦ ?_
    rw [measureReal_compl (hE_meas n), probReal_univ, sub_sub_cancel]

/-- Variant of `totalRankLeft_subcritical_concentration` assuming only `c < 1`. -/
theorem totalRankLeft_subcritical_concentration_of_lt_one {c ε : ℝ} (hc1 : c < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3)) ≤
        minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ∧
      minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ≤
        maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ∧
      maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ≤
        Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}) atTop (𝓝 1) :=
  totalRankLeft_subcritical_concentration (nonneg_of_tendsto_p hp) hc1 hε0 hε1 hp

/-- Full Theorem 4 for right total ranks (`0 ≤ c < 1`) via `identDistrib_totalRankLeft_right`. -/
theorem totalRankRight_subcritical_concentration {c ε : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3)) ≤
        minTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ∧
      minTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ≤
        maxTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ∧
      maxTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ≤
        Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}) atTop (𝓝 1) :=
  (totalRankLeft_subcritical_concentration hc0 hc1 hε0 hε1 hp).congr fun n ↦
    congrArg ENNReal.toReal ((identDistrib_totalRankLeft_right n (p n)).measure_mem_eq (s :=
      {q : ℕ × ℕ | Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3)) ≤ q.1 ∧ q.1 ≤ q.2 ∧
        q.2 ≤ Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}) MeasurableSet.of_discrete)

/-- Variant of `totalRankRight_subcritical_concentration` assuming only `c < 1`. -/
theorem totalRankRight_subcritical_concentration_of_lt_one {c ε : ℝ} (hc1 : c < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3)) ≤
        minTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ∧
      minTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ≤
        maxTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ∧
      maxTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ≤
        Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}) atTop (𝓝 1) :=
  totalRankRight_subcritical_concentration (nonneg_of_tendsto_p hp) hc1 hε0 hε1 hp

/-! ### 5. `HasConstrainedModelLaw` Distribution Transfers -/

/-- `HasConstrainedModelLaw` transfer of `maxTotalRankLeft_subcritical_upperTail`. -/
theorem HasConstrainedModelLaw.maxTotalRankLeft_subcritical_upperTail {c ε : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {A : ∀ n, Fin n → Fin n → Ω n → Bool} {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n ↦ (P n).real {ω | Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3)) ≤
      maxTotalRankLeft (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω)})
      atTop (𝓝 0) :=
  (Papers.arxiv_2406_10319.maxTotalRankLeft_subcritical_upperTail hc0 hc1 hε0 hε1 hp).congr
    fun n ↦ ((hmodel n).measureReal_maxTotalRankLeft_eq {m : ℕ | Nat.floor ((1 + ε) * Real.sqrt
      ((p n : ℝ) * (n : ℝ) ^ 3)) ≤ m}).symm

/-- `HasConstrainedModelLaw` transfer of `totalRankLeft_subcritical_concentration`. -/
theorem HasConstrainedModelLaw.totalRankLeft_subcritical_concentration {c ε : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {A : ∀ n, Fin n → Fin n → Ω n → Bool} {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n ↦ (P n).real {ω |
      Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3)) ≤
        minTotalRankLeft (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ∧
      minTotalRankLeft (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ≤
        maxTotalRankLeft (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ∧
      maxTotalRankLeft (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ≤
        Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}) atTop (𝓝 1) :=
  (Papers.arxiv_2406_10319.totalRankLeft_subcritical_concentration hc0 hc1 hε0 hε1 hp).congr
    fun n ↦ ((hmodel n).measureReal_totalRankLeft_pair_eq {q : ℕ × ℕ | Nat.floor ((1 - ε) *
      Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3)) ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ Nat.floor ((1 + ε) *
      Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}).symm

/-- `HasConstrainedModelLaw` transfer of `totalRankLeft_subcritical_concentration_of_lt_one`. -/
theorem HasConstrainedModelLaw.totalRankLeft_subcritical_concentration_of_lt_one {c ε : ℝ}
    (hc1 : c < 1) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {A : ∀ n, Fin n → Fin n → Ω n → Bool} {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n ↦ (P n).real {ω |
      Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3)) ≤
        minTotalRankLeft (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ∧
      minTotalRankLeft (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ≤
        maxTotalRankLeft (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ∧
      maxTotalRankLeft (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ≤
        Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}) atTop (𝓝 1) :=
  HasConstrainedModelLaw.totalRankLeft_subcritical_concentration (nonneg_of_tendsto_p hp)
    hc1 hε0 hε1 hmodel hp

/-- `HasConstrainedModelLaw` transfer of `totalRankRight_subcritical_concentration`. -/
theorem HasConstrainedModelLaw.totalRankRight_subcritical_concentration {c ε : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {A : ∀ n, Fin n → Fin n → Ω n → Bool} {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n ↦ (P n).real {ω |
      Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3)) ≤
        minTotalRankRight (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ∧
      minTotalRankRight (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ≤
        maxTotalRankRight (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ∧
      maxTotalRankRight (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ≤
        Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}) atTop (𝓝 1) :=
  (Papers.arxiv_2406_10319.totalRankLeft_subcritical_concentration hc0 hc1 hε0 hε1 hp).congr
    fun n ↦ ((hmodel n).measureReal_totalRankRight_pair_eq {q : ℕ × ℕ | Nat.floor ((1 - ε) *
      Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3)) ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ Nat.floor ((1 + ε) *
      Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}).symm

/-- `HasConstrainedModelLaw` transfer of `totalRankRight_subcritical_concentration_of_lt_one`. -/
theorem HasConstrainedModelLaw.totalRankRight_subcritical_concentration_of_lt_one {c ε : ℝ}
    (hc1 : c < 1) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {A : ∀ n, Fin n → Fin n → Ω n → Bool} {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n ↦ (P n).real {ω |
      Nat.floor ((1 - ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3)) ≤
        minTotalRankRight (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ∧
      minTotalRankRight (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ≤
        maxTotalRankRight (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ∧
      maxTotalRankRight (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω) (fun i j ↦ A n i j ω) ≤
        Nat.floor ((1 + ε) * Real.sqrt ((p n : ℝ) * (n : ℝ) ^ 3))}) atTop (𝓝 1) :=
  HasConstrainedModelLaw.totalRankRight_subcritical_concentration (nonneg_of_tendsto_p hp)
    hc1 hε0 hε1 hmodel hp

end Papers.arxiv_2406_10319
