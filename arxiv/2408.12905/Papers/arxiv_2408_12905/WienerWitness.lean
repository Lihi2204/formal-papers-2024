module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Kager, Ronald Meester, "On the
   relation between likelihood ratios and p-values for testing success probabilities of
   Bernoulli trials", arXiv:2408.12905, https://arxiv.org/abs/2408.12905. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Independence.InfinitePi

/-!
# Concrete Wiener Measure Witness via the Lévy–Ciesielski Series

Constructs a concrete Wiener measure on `C(unitInterval, ℝ)` via the Lévy–Ciesielski
(Faber–Schauder) series on an infinite product of standard Gaussian spaces, together with
the associated glued filtered Brownian motion on `ℝ≥0` under standard Lean axioms.

## Main declarations

* `wienerMeasureWitness`, `isWienerMeasure_wienerMeasureWitness`,
  `wienerGluedMeasure`, `wienerGluedMeasure_def`,
  `isProbabilityMeasure_wienerGluedMeasure`,
  `wienerNaturalFiltration`, `wienerNaturalFiltration_def`,
  `isFilteredPreBrownianReal_wienerGlued`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_12905

open scoped NNReal ENNReal
open Filter MeasureTheory ProbabilityTheory Topology

/-! ### Dyadic overlaps and Faber–Schauder tents -/

private lemma sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j =
      ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private def overlap (N j : ℕ) (t : ℝ) : ℝ :=
  max 0 (min t (((j : ℝ) + 1) / (2 : ℝ) ^ N) - (j : ℝ) / (2 : ℝ) ^ N)

private lemma overlap_nonneg (N j : ℕ) (t : ℝ) : 0 ≤ overlap N j t := le_max_left _ _

private lemma overlap_le_inv_two_pow (N j : ℕ) (t : ℝ) :
    overlap N j t ≤ ((2 : ℝ) ^ N)⁻¹ := by
  refine max_le (by positivity) ?_
  have h1 : min t (((j : ℝ) + 1) / (2 : ℝ) ^ N) ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ N :=
    min_le_right _ _
  have h2 : ((j : ℝ) + 1) / (2 : ℝ) ^ N - (j : ℝ) / (2 : ℝ) ^ N = ((2 : ℝ) ^ N)⁻¹ := by
    rw [← sub_div, add_sub_cancel_left, one_div]
  linarith

private lemma overlap_eq_zero_of_le {N j : ℕ} {t : ℝ} (h : t ≤ (j : ℝ) / (2 : ℝ) ^ N) :
    overlap N j t = 0 :=
  max_eq_left (by linarith [min_le_left t (((j : ℝ) + 1) / (2 : ℝ) ^ N)])

private lemma overlap_eq_inv_two_pow_of_le {N j : ℕ} {t : ℝ}
    (h : ((j : ℝ) + 1) / (2 : ℝ) ^ N ≤ t) :
    overlap N j t = ((2 : ℝ) ^ N)⁻¹ := by
  have h2 : ((j : ℝ) + 1) / (2 : ℝ) ^ N - (j : ℝ) / (2 : ℝ) ^ N = ((2 : ℝ) ^ N)⁻¹ := by
    rw [← sub_div, add_sub_cancel_left, one_div]
  simp only [overlap, min_eq_right h, h2]
  exact max_eq_right (by positivity)

private lemma max_min_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (t : ℝ) :
    max 0 (min t b - a) + max 0 (min t c - b) = max 0 (min t c - a) := by
  rcases le_total t b with htb | hbt
  · have h0 : max 0 (t - b) = 0 := max_eq_left (by linarith)
    rw [min_eq_left htb, min_eq_left (htb.trans hbc), h0, add_zero]
  · have hbc' : b ≤ min t c := le_min hbt hbc
    rw [min_eq_right hbt, max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring

private lemma overlap_split (N j : ℕ) (t : ℝ) :
    overlap (N + 1) (2 * j) t + overlap (N + 1) (2 * j + 1) t = overlap N j t := by
  unfold overlap
  have hpow : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by rw [pow_succ']
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have ha : ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) = (j : ℝ) / (2 : ℝ) ^ N := by
    push_cast; rw [hpow]; field_simp
  have hb : (((2 * j : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (N + 1) =
      ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) := by push_cast; ring
  have hc : (((2 * j + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (N + 1) =
      ((j : ℝ) + 1) / (2 : ℝ) ^ N := by push_cast; rw [hpow]; field_simp; ring
  rw [ha, hb, hc]
  exact max_min_split
    (by rw [← ha]; gcongr; linarith)
    (by rw [← hc]; gcongr; linarith) t

private lemma sum_overlap (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ j ∈ Finset.range (2 ^ N), overlap N j t = t := by
  induction N with
  | zero => simp [overlap, min_eq_left ht1, ht0]
  | succ N ih => rw [pow_succ', sum_range_two_mul]; simp_rw [overlap_split]; exact ih

private def schauderTent (m k : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ Real.sqrt ((2 : ℝ) ^ m) *
      (overlap (m + 1) (2 * k) t - overlap (m + 1) (2 * k + 1) t), by
    unfold overlap; fun_prop⟩

private lemma schauderTent_apply (m k : ℕ) (t : unitInterval) :
    schauderTent m k t = Real.sqrt ((2 : ℝ) ^ m) *
      (overlap (m + 1) (2 * k) t - overlap (m + 1) (2 * k + 1) t) := rfl

private lemma schauderTent_nonneg (m k : ℕ) (t : unitInterval) :
    0 ≤ schauderTent m k t := by
  rw [schauderTent_apply]
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  rcases le_total (t : ℝ) (((2 * k : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (m + 1)) with h | h
  · have h0 : overlap (m + 1) (2 * k + 1) t = 0 :=
      overlap_eq_zero_of_le (by simpa [Nat.cast_add, Nat.cast_mul] using h)
    rw [h0, sub_zero]
    exact overlap_nonneg _ _ _
  · rw [overlap_eq_inv_two_pow_of_le (by simpa [Nat.cast_mul] using h)]
    linarith [overlap_le_inv_two_pow (m + 1) (2 * k + 1) t]

private lemma schauderTent_le (m k : ℕ) (t : unitInterval) :
    schauderTent m k t ≤ (1 / 2 : ℝ) * (Real.sqrt 2)⁻¹ ^ m := by
  rw [schauderTent_apply]
  have hdiff : overlap (m + 1) (2 * k) t - overlap (m + 1) (2 * k + 1) t ≤
      ((2 : ℝ) ^ (m + 1))⁻¹ := by
    linarith [overlap_le_inv_two_pow (m + 1) (2 * k) t, overlap_nonneg (m + 1) (2 * k + 1) t]
  refine (mul_le_mul_of_nonneg_left hdiff (Real.sqrt_nonneg _)).trans_eq ?_
  have hsq : Real.sqrt ((2 : ℝ) ^ m) = (Real.sqrt 2) ^ m := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (by norm_num)]
  have h2m : (2 : ℝ) ^ m = (Real.sqrt 2) ^ m * (Real.sqrt 2) ^ m := by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos : (Real.sqrt 2) ^ m ≠ 0 := by positivity
  rw [hsq, pow_succ', h2m, inv_pow]; field_simp [hpos]

private lemma schauderTent_eq_zero_of_ne_floor (m k : ℕ) (t : unitInterval)
    (hk : k ≠ ⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊) :
    schauderTent m k t = 0 := by
  rw [schauderTent_apply]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have h1 : ((k : ℝ) + 1) / (2 : ℝ) ^ m ≤ (t : ℝ) := by
      rw [div_le_iff₀ hpos]
      have hle : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * (t : ℝ) :=
        (Nat.cast_le.mpr hlt).trans (Nat.floor_le (mul_nonneg hpos.le t.2.1))
      simpa [Nat.cast_add, mul_comm] using hle
    have hle1 : (((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (m + 1) ≤ (t : ℝ) :=
      le_trans (by rw [hpow, div_le_div_iff₀ (by positivity) hpos]; push_cast; nlinarith) h1
    have hle2 : (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (m + 1) ≤ (t : ℝ) :=
      le_trans (by rw [hpow, div_le_div_iff₀ (by positivity) hpos]; push_cast; nlinarith) h1
    rw [overlap_eq_inv_two_pow_of_le hle1, overlap_eq_inv_two_pow_of_le hle2, sub_self, mul_zero]
  · have h2 : (t : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ m := by
      rw [le_div_iff₀ hpos]; linarith [(Nat.floor_lt (mul_nonneg hpos.le t.2.1)).mp hgt]
    have hle1 : (t : ℝ) ≤ ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) :=
      h2.trans (by rw [hpow, div_le_div_iff₀ hpos (by positivity)]; push_cast; nlinarith)
    have hle2 : (t : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) :=
      h2.trans (by rw [hpow, div_le_div_iff₀ hpos (by positivity)]; push_cast; nlinarith)
    rw [overlap_eq_zero_of_le hle1, overlap_eq_zero_of_le hle2, sub_self, mul_zero]

private lemma norm_sum_schauderTent_le (m : ℕ) (c : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ k < 2 ^ m, |c k| ≤ B) :
    ‖∑ k ∈ Finset.range (2 ^ m), c k • schauderTent m k‖ ≤
      B * ((1 / 2 : ℝ) * (Real.sqrt 2)⁻¹ ^ m) := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [ContinuousMap.coe_sum, Finset.sum_apply]
  by_cases hj : ⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ < 2 ^ m
  · rw [Finset.sum_eq_single ⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊]
    · simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (schauderTent_nonneg m _ t)]
      exact mul_le_mul (hc _ hj) (schauderTent_le m _ t) (schauderTent_nonneg m _ t) hB
    · intro k _ hkj; simp [schauderTent_eq_zero_of_ne_floor m k t hkj]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  · rw [Finset.sum_eq_zero]
    · simp only [norm_zero]; positivity
    · intro k hk
      have hkj : k ≠ ⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ := fun h ↦ hj (h ▸ Finset.mem_range.mp hk)
      simp [schauderTent_eq_zero_of_ne_floor m k t hkj]

private lemma sum_schauderTent_mul (N : ℕ) (s t : unitInterval) :
    (s : ℝ) * (t : ℝ) +
        ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ m),
          schauderTent m k s * schauderTent m k t =
      ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * overlap N j s * overlap N j t := by
  induction N with
  | zero => simp [overlap, min_eq_left s.2.2, s.2.1, min_eq_left t.2.2, t.2.1]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, ← Finset.sum_add_distrib, pow_succ',
      sum_range_two_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [schauderTent_apply, schauderTent_apply, ← overlap_split N k s, ← overlap_split N k t]
    have hsq : Real.sqrt ((2 : ℝ) ^ N) * Real.sqrt ((2 : ℝ) ^ N) = (2 : ℝ) ^ N :=
      Real.mul_self_sqrt (by positivity)
    set as := overlap (N + 1) (2 * k) s; set bs := overlap (N + 1) (2 * k + 1) s
    set at' := overlap (N + 1) (2 * k) t; set bt := overlap (N + 1) (2 * k + 1) t
    calc
      (2 : ℝ) ^ N * (as + bs) * (at' + bt) +
          Real.sqrt ((2 : ℝ) ^ N) * (as - bs) * (Real.sqrt ((2 : ℝ) ^ N) * (at' - bt))
        = (2 : ℝ) ^ N * (as + bs) * (at' + bt) +
            (Real.sqrt ((2 : ℝ) ^ N) * Real.sqrt ((2 : ℝ) ^ N)) * ((as - bs) * (at' - bt)) := by
          ring
      _ = (2 : ℝ) ^ (N + 1) * as * at' + (2 : ℝ) ^ (N + 1) * bs * bt := by
          rw [hsq, pow_succ']; ring

private lemma abs_dyadic_cov_sub_le_of_le (N : ℕ) {s t : unitInterval}
    (hst : (s : ℝ) ≤ (t : ℝ)) :
    |(∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * overlap N j s * overlap N j t) - (s : ℝ)| ≤
      ((2 : ℝ) ^ N)⁻¹ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hdiff : (s : ℝ) -
      ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * overlap N j s * overlap N j t =
      ∑ j ∈ Finset.range (2 ^ N), overlap N j s * (1 - (2 : ℝ) ^ N * overlap N j t) := by
    calc (s : ℝ) - ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * overlap N j s * overlap N j t
        = (∑ j ∈ Finset.range (2 ^ N), overlap N j s) -
            ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * overlap N j s * overlap N j t := by
          rw [sum_overlap N s.2.1 s.2.2]
      _ = ∑ j ∈ Finset.range (2 ^ N), overlap N j s * (1 - (2 : ℝ) ^ N * overlap N j t) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hnonneg : 0 ≤ (s : ℝ) -
      ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * overlap N j s * overlap N j t := by
    rw [hdiff]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (overlap_nonneg N j s) ?_
    have hle : (2 : ℝ) ^ N * overlap N j t ≤ 1 :=
      (mul_le_mul_of_nonneg_left (overlap_le_inv_two_pow N j t) hpos.le).trans_eq
        (mul_inv_cancel₀ hpos.ne')
    linarith
  rw [abs_sub_comm, abs_of_nonneg hnonneg, hdiff]
  have hvanish : ∀ j ∈ Finset.range (2 ^ N), j ≠ ⌊(2 : ℝ) ^ N * (s : ℝ)⌋₊ →
      overlap N j s * (1 - (2 : ℝ) ^ N * overlap N j t) = 0 := by
    intro j _ hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have h1 : ((j : ℝ) + 1) / (2 : ℝ) ^ N ≤ (t : ℝ) := by
        refine le_trans ?_ hst
        rw [div_le_iff₀ hpos]
        have hle : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ N * (s : ℝ) :=
          (Nat.cast_le.mpr hlt).trans (Nat.floor_le (mul_nonneg hpos.le s.2.1))
        simpa [Nat.cast_add, mul_comm] using hle
      rw [overlap_eq_inv_two_pow_of_le h1, mul_inv_cancel₀ hpos.ne', sub_self, mul_zero]
    · have h2 : (s : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ N := by
        rw [le_div_iff₀ hpos]; linarith [(Nat.floor_lt (mul_nonneg hpos.le s.2.1)).mp hgt]
      rw [overlap_eq_zero_of_le h2, zero_mul]
  by_cases hj₀ : ⌊(2 : ℝ) ^ N * (s : ℝ)⌋₊ < 2 ^ N
  · rw [Finset.sum_eq_single _ hvanish (fun h ↦ absurd (Finset.mem_range.mpr hj₀) h)]
    have h1 : 1 - (2 : ℝ) ^ N * overlap N ⌊(2 : ℝ) ^ N * (s : ℝ)⌋₊ t ≤ 1 := by
      linarith [mul_nonneg hpos.le (overlap_nonneg N ⌊(2 : ℝ) ^ N * (s : ℝ)⌋₊ t)]
    exact (mul_le_mul_of_nonneg_left h1 (overlap_nonneg _ _ _)).trans
      (by rw [mul_one]; exact overlap_le_inv_two_pow N _ s)
  · rw [Finset.sum_eq_zero]
    · positivity
    · exact fun j hj ↦ hvanish j hj (fun h ↦ hj₀ (h ▸ Finset.mem_range.mp hj))

private lemma tendsto_dyadic_cov (s t : unitInterval) :
    Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * overlap N j s * overlap N j t)
      atTop (𝓝 (min (s : ℝ) (t : ℝ))) := by
  have hbound : ∀ N : ℕ,
      ‖(∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * overlap N j s * overlap N j t) -
          min (s : ℝ) (t : ℝ)‖ ≤ (2⁻¹ : ℝ) ^ N := by
    intro N; rw [Real.norm_eq_abs, inv_pow]
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [min_eq_left hst]; exact abs_dyadic_cov_sub_le_of_le N hst
    · rw [min_eq_right hts,
        show ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * overlap N j s * overlap N j t =
          ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * overlap N j t * overlap N j s from
            Finset.sum_congr rfl fun j _ ↦ by ring]
      exact abs_dyadic_cov_sub_le_of_le N hts
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))

/-! ### Infinite Gaussian product space and Borel–Cantelli convergence -/

private abbrev SampleSpace := Option (ℕ × ℕ) → ℝ

private def prodGauss : Measure SampleSpace :=
  Measure.infinitePi fun _ : Option (ℕ × ℕ) ↦ gaussianReal 0 1

private lemma isProbabilityMeasure_prodGauss : IsProbabilityMeasure prodGauss := by
  unfold prodGauss; infer_instance

private lemma prodGauss_abs_gt_le (i : Option (ℕ × ℕ)) {x : ℝ} (hx : 0 ≤ x) :
    prodGauss {ω | x < |ω i|} ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / 2)) := by
  have hset : {ω : SampleSpace | x < |ω i|} =
      (fun ω : SampleSpace ↦ ω i) ⁻¹' (Set.Ioi x ∪ Set.Iio (-x)) := by
    ext ω; simp [lt_abs, lt_neg]
  have hmap : prodGauss.map (fun ω : SampleSpace ↦ ω i) = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval (fun _ : Option (ℕ × ℕ) ↦ gaussianReal 0 1) i
  rw [hset, ← Measure.map_apply (measurable_pi_apply i)
    (measurableSet_Ioi.union measurableSet_Iio), hmap]
  have hle1 : gaussianReal 0 1 (Set.Ioi x ∪ Set.Iio (-x)) ≤
      gaussianReal 0 1 (Set.Ioi x) + gaussianReal 0 1 (Set.Iic (-x)) :=
    (measure_union_le _ _).trans (add_le_add le_rfl (measure_mono Set.Iio_subset_Iic_self))
  refine hle1.trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) (Set.Ioi x)),
    ← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic (-x))),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  change (gaussianReal 0 1).real (Set.Ioi x) + (gaussianReal 0 1).real (Set.Iic (-x)) ≤ _
  rw [← gaussianQ_eq_measureReal_Ioi, ← cdf_eq_real, ← gaussianQ_eq_cdf_neg]
  linarith [gaussianQ_le_half_mul_exp_neg_sq_div_two hx]

private def badEvent (m : ℕ) : Set SampleSpace :=
  ⋃ k ∈ Finset.range (2 ^ m), {ω : SampleSpace | 2 * ((m : ℝ) + 1) < |ω (some (m, k))|}

private lemma prodGauss_badEvent_le (m : ℕ) :
    prodGauss (badEvent m) ≤ ENNReal.ofReal ((2 * Real.exp (-2)) ^ m) := by
  calc prodGauss (badEvent m)
      ≤ ∑ k ∈ Finset.range (2 ^ m),
          prodGauss {ω : SampleSpace | 2 * ((m : ℝ) + 1) < |ω (some (m, k))|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (2 ^ m),
          ENNReal.ofReal (Real.exp (-(2 * ((m : ℝ) + 1)) ^ 2 / 2)) :=
        Finset.sum_le_sum fun k _ ↦ prodGauss_abs_gt_le (some (m, k)) (by positivity)
    _ = ENNReal.ofReal ((2 : ℝ) ^ m * Real.exp (-(2 * ((m : ℝ) + 1)) ^ 2 / 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num)]
        simp
    _ ≤ ENNReal.ofReal ((2 * Real.exp (-2)) ^ m) := by
        apply ENNReal.ofReal_le_ofReal
        rw [show (2 * Real.exp (-2)) ^ m = (2 : ℝ) ^ m * Real.exp ((m : ℝ) * (-2)) by
          rw [mul_pow, Real.exp_nat_mul]]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsq : (0 : ℝ) ≤ (m : ℝ) ^ 2 + (m : ℝ) + 1 := by positivity
        nlinarith

private lemma tsum_prodGauss_badEvent_ne_top : ∑' m : ℕ, prodGauss (badEvent m) ≠ ⊤ := by
  have hr_lt : 2 * Real.exp (-2) < 1 := by
    have hexp : (2 : ℝ) + 1 < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 2)]; linarith
  let r : ℝ≥0 := ⟨2 * Real.exp (-2), by positivity⟩
  have hsum : Summable (fun m : ℕ ↦ r ^ m) := by
    rw [← NNReal.summable_coe]
    exact (summable_geometric_of_lt_one (by positivity) hr_lt).congr fun m ↦ by
      rw [NNReal.coe_pow]; rfl
  have htop : ∑' m : ℕ, ((r ^ m : ℝ≥0) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.tsum_coe_ne_top_iff_summable.mpr hsum
  have hle : ∀ m : ℕ, prodGauss (badEvent m) ≤ ((r ^ m : ℝ≥0) : ℝ≥0∞) := fun m ↦ by
    refine (prodGauss_badEvent_le m).trans_eq ?_
    rw [show (2 * Real.exp (-2)) ^ m = ((r ^ m : ℝ≥0) : ℝ) by rw [NNReal.coe_pow]; rfl,
      ENNReal.ofReal_coe_nnreal]
  exact ne_top_of_le_ne_top htop (tsum_le_tsum hle)

private def levelTerm (m : ℕ) (ω : SampleSpace) : C(unitInterval, ℝ) :=
  ∑ k ∈ Finset.range (2 ^ m), ω (some (m, k)) • schauderTent m k

private lemma measurable_levelTerm (m : ℕ) : Measurable (levelTerm m) :=
  Finset.measurable_sum _ fun k _ ↦
    (measurable_pi_apply (some (m, k))).smul_const (schauderTent m k)

private def convSet : Set SampleSpace :=
  {ω : SampleSpace | Summable fun m : ℕ ↦ ‖levelTerm m ω‖}

private lemma measurableSet_convSet : MeasurableSet convSet := by
  have heq : convSet = ⋃ C : ℕ, ⋂ N : ℕ,
      {ω : SampleSpace | ∑ m ∈ Finset.range N, ‖levelTerm m ω‖ ≤ (C : ℝ)} := by
    ext ω
    simp only [convSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    exact ⟨fun h ↦ ⟨⌈∑' m, ‖levelTerm m ω‖⌉₊, fun N ↦
      (h.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)).trans (Nat.le_ceil _)⟩,
      fun ⟨C, hC⟩ ↦ summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hC⟩
  rw [heq]
  exact MeasurableSet.iUnion fun C ↦ MeasurableSet.iInter fun N ↦
    measurableSet_le (Finset.measurable_sum _ fun m _ ↦ (measurable_levelTerm m).norm)
      measurable_const

private lemma ae_mem_convSet : ∀ᵐ ω ∂prodGauss, ω ∈ convSet := by
  have hae : ∀ᵐ ω ∂prodGauss, ω ∉ limsup badEvent atTop := by
    rw [ae_iff]; simpa using measure_limsup_atTop_eq_zero tsum_prodGauss_badEvent_ne_top
  filter_upwards [hae] with ω hω
  have hev : ∀ᶠ m in atTop, ω ∉ badEvent m := by
    simpa [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] using hω
  have hr0 : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
  have hr1 : (Real.sqrt 2)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  have hsum_maj : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * (Real.sqrt 2)⁻¹ ^ m) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])
    have h0 := summable_geometric_of_lt_one hr0 hr1
    simpa [pow_one, add_mul, one_mul] using h1.add h0
  refine Summable.of_norm_bounded_eventually_nat hsum_maj ?_
  filter_upwards [hev] with m hm
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hbound : ∀ k < 2 ^ m, |ω (some (m, k))| ≤ 2 * ((m : ℝ) + 1) := fun k hk ↦ by
    by_contra hgt; push Not at hgt
    exact hm (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hgt⟩)
  exact (norm_sum_schauderTent_le m (fun k ↦ ω (some (m, k))) (by positivity) hbound).trans_eq
    (by ring)

private def idPath : C(unitInterval, ℝ) := ⟨fun t ↦ (t : ℝ), continuous_subtype_val⟩

private def partialSum (N : ℕ) (ω : SampleSpace) : C(unitInterval, ℝ) :=
  ω none • idPath + ∑ m ∈ Finset.range N, levelTerm m ω

private lemma measurable_partialSum (N : ℕ) : Measurable (partialSum N) :=
  ((measurable_pi_apply none).smul_const idPath).add
    (Finset.measurable_sum _ fun m _ ↦ measurable_levelTerm m)

private def pathMap (ω : SampleSpace) : C(unitInterval, ℝ) :=
  convSet.indicator (fun ω ↦ ω none • idPath + ∑' m, levelTerm m ω) ω

private lemma tendsto_indicator_partialSum (ω : SampleSpace) :
    Tendsto (fun N ↦ convSet.indicator (partialSum N) ω) atTop (𝓝 (pathMap ω)) := by
  by_cases hω : ω ∈ convSet
  · simp only [Set.indicator_of_mem hω, pathMap, partialSum]
    exact tendsto_const_nhds.add (Summable.of_norm hω).hasSum.tendsto_sum_nat
  · simp only [Set.indicator_of_notMem hω, pathMap]; exact tendsto_const_nhds

private lemma measurable_pathMap : Measurable pathMap :=
  measurable_of_tendsto_metrizable
    (fun N ↦ (measurable_partialSum N).indicator measurableSet_convSet)
    (tendsto_pi_nhds.mpr tendsto_indicator_partialSum)

private lemma ae_tendsto_partialSum :
    ∀ᵐ ω ∂prodGauss, Tendsto (fun N ↦ partialSum N ω) atTop (𝓝 (pathMap ω)) := by
  filter_upwards [ae_mem_convSet] with ω hω
  simpa [Set.indicator_of_mem hω] using tendsto_indicator_partialSum ω

/-! ### Finite-dimensional characteristic functions and Wiener measure -/

private lemma charFun_finset_sum_mul_prodGauss (F : Finset (Option (ℕ × ℕ)))
    (c : Option (ℕ × ℕ) → ℝ) :
    ∫ ω, Complex.exp (((∑ i ∈ F, c i * ω i : ℝ) : ℂ) * Complex.I) ∂prodGauss =
      Complex.exp (-(((∑ i ∈ F, c i ^ 2 : ℝ) : ℂ)) / 2) := by
  have : IsProbabilityMeasure prodGauss := isProbabilityMeasure_prodGauss
  have hindep : iIndepFun (fun i (ω : SampleSpace) ↦ c i * ω i) prodGauss :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : Option (ℕ × ℕ) ↦ gaussianReal 0 1)).comp
      (fun i x ↦ c i * x) (fun i ↦ measurable_const_mul (c i))
  have hmeas_i : ∀ i ∈ F, AEMeasurable (fun ω : SampleSpace ↦ c i * ω i) prodGauss :=
    fun i _ ↦ (measurable_const_mul (c i) |>.comp (measurable_pi_apply i)).aemeasurable
  have hmeas_sum : Measurable (fun ω : SampleSpace ↦ ∑ i ∈ F, c i * ω i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const_mul (c i) |>.comp (measurable_pi_apply i)
  have hcf_lhs : charFun (prodGauss.map (fun ω ↦ ∑ i ∈ F, c i * ω i)) 1 =
      ∫ ω, Complex.exp (((∑ i ∈ F, c i * ω i : ℝ) : ℂ) * Complex.I) ∂prodGauss := by
    rw [charFun_apply_real, integral_map hmeas_sum.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((1 : ℝ) * x * Complex.I)) _)]
    simp
  rw [← hcf_lhs,
    congr_fun (hindep.precomp Subtype.val_injective |>.charFun_map_fun_finsetSum_eq_prod
    (s := F) hmeas_i) 1, Finset.prod_apply]
  have hfac : ∀ i ∈ F,
      charFun (prodGauss.map (fun ω ↦ c i * ω i)) 1 = Complex.exp (-((c i : ℂ) ^ 2) / 2) := by
    intro i _
    have hpi : Measurable (fun ω : SampleSpace ↦ ω i) := measurable_pi_apply i
    have hmap : prodGauss.map (fun ω : SampleSpace ↦ c i * ω i) =
        (gaussianReal 0 1).map (fun x : ℝ ↦ c i * x) := by
      change prodGauss.map ((fun x : ℝ ↦ c i * x) ∘ fun ω : SampleSpace ↦ ω i) = _
      rw [← Measure.map_map (measurable_const_mul (c i)) hpi]
      unfold prodGauss
      rw [Measure.infinitePi_map_eval (fun _ : Option (ℕ × ℕ) ↦ gaussianReal 0 1) i]
    rw [hmap, charFun_apply_real, integral_map (measurable_const_mul _).aemeasurable
      (by fun_prop : AEStronglyMeasurable _ _)]
    have hgauss := charFun_gaussianReal (μ := 0) (v := 1) (c i)
    rw [charFun_apply_real] at hgauss
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_mul]
    rw [hgauss]; simp [neg_div]
  rw [Finset.prod_congr rfl hfac, ← Complex.exp_sum]
  congr 1; push_cast; rw [← Finset.sum_div, Finset.sum_neg_distrib]

private def levelFinset (N : ℕ) : Finset (Option (ℕ × ℕ)) :=
  insert none
    (((Finset.range N).sigma fun m ↦ Finset.range (2 ^ m)).image fun p ↦ some (p.1, p.2))

private lemma sum_levelFinset (N : ℕ) (f : Option (ℕ × ℕ) → ℝ) :
    ∑ i ∈ levelFinset N, f i =
      f none + ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ m), f (some (m, k)) := by
  unfold levelFinset
  rw [Finset.sum_insert (by simp)]
  congr 1
  rw [Finset.sum_image (by
    rintro ⟨m₁, k₁⟩ _ ⟨m₂, k₂⟩ _ h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl)]
  exact Finset.sum_sigma (Finset.range N) (fun m ↦ Finset.range (2 ^ m)) fun p ↦ f (some (p.1, p.2))

private lemma integral_exp_partialSum (J : Finset unitInterval) (ξ : EuclideanSpace ℝ J) (N : ℕ) :
    ∫ ω, Complex.exp
        (((inner ℝ (WithLp.toLp 2 (ContinuousMap.evalFinset J (partialSum N ω))) ξ : ℝ) : ℂ) *
          Complex.I) ∂prodGauss =
      Complex.exp (-(((∑ s : J, ∑ t : J, ξ.ofLp s * ξ.ofLp t *
        (∑ j ∈ Finset.range (2 ^ N),
          (2 : ℝ) ^ N * overlap N j s * overlap N j t) : ℝ) : ℂ)) / 2) := by
  let c : Option (ℕ × ℕ) → ℝ := fun
    | none => ∑ s : J, ξ.ofLp s * (s : ℝ)
    | some (m, k) => ∑ s : J, ξ.ofLp s * schauderTent m k s
  have hinner : ∀ ω : SampleSpace,
      inner ℝ (WithLp.toLp 2 (ContinuousMap.evalFinset J (partialSum N ω))) ξ =
        ∑ i ∈ levelFinset N, c i * ω i := fun ω ↦ by
    rw [PiLp.inner_apply, sum_levelFinset]
    simp only [c, ContinuousMap.evalFinset_apply, partialSum, levelTerm,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have hid : ∀ s : J, idPath s = (s : ℝ) := fun _ ↦ rfl
    simp_rw [hid, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun s _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hquad : ∑ i ∈ levelFinset N, c i ^ 2 =
      ∑ s : J, ∑ t : J, ξ.ofLp s * ξ.ofLp t *
        (∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * overlap N j s * overlap N j t) := by
    rw [sum_levelFinset]
    have hsq : ∀ g : J → ℝ, (∑ s : J, ξ.ofLp s * g s) ^ 2 =
        ∑ s : J, ∑ t : J, ξ.ofLp s * ξ.ofLp t * (g s * g t) := fun g ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    simp only [c, hsq]
    have h1 : ∀ m,
        ∑ k ∈ Finset.range (2 ^ m), ∑ s : J, ∑ t : J,
          ξ.ofLp s * ξ.ofLp t * (schauderTent m k s * schauderTent m k t) =
        ∑ s : J, ∑ t : J, ∑ k ∈ Finset.range (2 ^ m),
          ξ.ofLp s * ξ.ofLp t * (schauderTent m k s * schauderTent m k t) := fun m ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    have htail :
        ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ m),
          ∑ s : J, ∑ t : J, ξ.ofLp s * ξ.ofLp t * (schauderTent m k s * schauderTent m k t) =
        ∑ s : J, ∑ t : J, ξ.ofLp s * ξ.ofLp t *
          (∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ m),
            schauderTent m k s * schauderTent m k t) := by
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp_rw [Finset.mul_sum]
    rw [htail, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [← mul_add, sum_schauderTent_mul]
  simp_rw [hinner]
  rw [charFun_finset_sum_mul_prodGauss (levelFinset N) c, hquad]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma map_evalFinset_pathMap (J : Finset unitInterval) :
    (prodGauss.map pathMap).map (ContinuousMap.evalFinset J) = wienerFDD 1 J := by
  have : IsProbabilityMeasure prodGauss := isProbabilityMeasure_prodGauss
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (J → ℝ) → EuclideanSpace ℝ J) :=
    (MeasurableEquiv.toLp 2 (J → ℝ)).measurable
  have hmeas_eval : Measurable (ContinuousMap.evalFinset J : C(unitInterval, ℝ) → (J → ℝ)) :=
    ContinuousMap.measurable_evalFinset J
  have hmeas_all : Measurable
      ((WithLp.toLp 2 ∘ ContinuousMap.evalFinset J) ∘ pathMap :
        SampleSpace → EuclideanSpace ℝ J) :=
    (hmeas_toLp.comp hmeas_eval).comp measurable_pathMap
  have hmap_eq :
      ((prodGauss.map pathMap).map (ContinuousMap.evalFinset J)).map (WithLp.toLp 2) =
        (wienerFDD 1 J).map (WithLp.toLp 2) := by
    have : IsProbabilityMeasure (prodGauss.map pathMap) :=
      (Measure.isProbabilityMeasure_map_iff measurable_pathMap.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure ((prodGauss.map pathMap).map (ContinuousMap.evalFinset J)) :=
      (Measure.isProbabilityMeasure_map_iff hmeas_eval.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure
        (((prodGauss.map pathMap).map (ContinuousMap.evalFinset J)).map (WithLp.toLp 2)) :=
      (Measure.isProbabilityMeasure_map_iff hmeas_toLp.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure ((wienerFDD 1 J).map (WithLp.toLp 2)) :=
      (Measure.isProbabilityMeasure_map_iff hmeas_toLp.aemeasurable).mpr inferInstance
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    let φ : EuclideanSpace ℝ J → ℂ := fun x ↦ Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)
    have hcont_φ : Continuous φ := by fun_prop
    have hlhs :
        charFun (((prodGauss.map pathMap).map (ContinuousMap.evalFinset J)).map (WithLp.toLp 2)) ξ =
          ∫ ω, φ (WithLp.toLp 2 (ContinuousMap.evalFinset J (pathMap ω))) ∂prodGauss := by
      rw [Measure.map_map hmeas_toLp hmeas_eval,
        Measure.map_map (hmeas_toLp.comp hmeas_eval) measurable_pathMap,
        charFun_apply, integral_map hmeas_all.aemeasurable hcont_φ.aestronglyMeasurable]
      rfl
    have htend_lhs :
        Tendsto (fun N : ℕ ↦
            ∫ ω, φ (WithLp.toLp 2 (ContinuousMap.evalFinset J (partialSum N ω))) ∂prodGauss)
          atTop
          (𝓝 (∫ ω, φ (WithLp.toLp 2 (ContinuousMap.evalFinset J (pathMap ω))) ∂prodGauss)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1)
        ?_ ?_
      · intro N
        exact (hcont_φ.measurable.comp
          ((hmeas_toLp.comp hmeas_eval).comp (measurable_partialSum N))).aestronglyMeasurable
      · intro N; filter_upwards with ω; exact Complex.norm_exp_ofReal_mul_I _ |>.le
      · filter_upwards [ae_tendsto_partialSum] with ω hω
        have hcont_γ : Continuous fun γ : C(unitInterval, ℝ) ↦
            φ (WithLp.toLp 2 (ContinuousMap.evalFinset J γ)) :=
          hcont_φ.comp ((PiLp.continuous_toLp 2 fun _ : J ↦ ℝ).comp
            (ContinuousMap.continuous_evalFinset J))
        exact (hcont_γ.tendsto (pathMap ω)).comp hω
    have htend_rhs :
        Tendsto
          (fun N : ℕ ↦ Complex.exp (-(((∑ s : J, ∑ t : J, ξ.ofLp s * ξ.ofLp t *
            (∑ j ∈ Finset.range (2 ^ N),
              (2 : ℝ) ^ N * overlap N j s * overlap N j t) : ℝ) : ℂ)) / 2))
          atTop
          (𝓝 (charFun ((wienerFDD 1 J).map (WithLp.toLp 2)) ξ)) := by
      rw [charFun_map_toLp_wienerFDD]
      simp only [NNReal.coe_one, one_mul]
      have hsum_t := tendsto_finset_sum_real (Finset.univ : Finset J) fun (s : J) _ ↦
        tendsto_finset_sum_real (Finset.univ : Finset J) fun (t : J) _ ↦
          (tendsto_const_nhds (x := ξ.ofLp s * ξ.ofLp t)).mul (tendsto_dyadic_cov s.1 t.1)
      have hcont_exp : Continuous fun r : ℝ ↦ Complex.exp (-(r : ℂ) / 2) := by fun_prop
      exact (hcont_exp.tendsto _).comp hsum_t
    rw [hlhs]
    simp_rw [show ∀ N,
      (∫ ω, φ (WithLp.toLp 2 (ContinuousMap.evalFinset J (partialSum N ω))) ∂prodGauss) =
        Complex.exp (-(((∑ s : J, ∑ t : J, ξ.ofLp s * ξ.ofLp t *
          (∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N * overlap N j s * overlap N j t) : ℝ) : ℂ)) / 2)
      from integral_exp_partialSum J ξ] at htend_lhs
    exact tendsto_nhds_unique htend_lhs htend_rhs
  have hid : ((MeasurableEquiv.toLp 2 (J → ℝ)).symm ∘ WithLp.toLp 2) = id := by ext x i; rfl
  rw [map_toLp_wienerFDD] at hmap_eq
  have hofLp := congr_arg (Measure.map (MeasurableEquiv.toLp 2 (J → ℝ)).symm) hmap_eq
  rw [Measure.map_map (MeasurableEquiv.toLp 2 (J → ℝ)).symm.measurable hmeas_toLp,
    hid, Measure.map_id, ← wienerFDD_def] at hofLp
  exact hofLp

/-! ### Public Wiener measure witness and glued filtered Brownian motion -/

/-- A concrete Wiener measure on `C(unitInterval, ℝ)` constructed via the Lévy–Ciesielski
(Faber–Schauder) Gaussian series. -/
def wienerMeasureWitness : Measure C(unitInterval, ℝ) :=
  prodGauss.map pathMap

/-- `wienerMeasureWitness` is a standard Wiener measure of variance `1` on `C(unitInterval, ℝ)`. -/
theorem isWienerMeasure_wienerMeasureWitness :
    ProbabilityTheory.IsWienerMeasure 1 wienerMeasureWitness := by
  rw [ProbabilityTheory.isWienerMeasure_iff]
  exact map_evalFinset_pathMap

/-- Product of countably many independent copies of `wienerMeasureWitness`, serving as the
canonical probability measure for the glued Brownian motion on `ℝ≥0`. -/
def wienerGluedMeasure : Measure (ℕ → C(unitInterval, ℝ)) :=
  Measure.infinitePi fun _ : ℕ ↦ wienerMeasureWitness

/-- Definitional unfolding of `wienerGluedMeasure`. -/
theorem wienerGluedMeasure_def :
    wienerGluedMeasure = Measure.infinitePi fun _ : ℕ ↦ wienerMeasureWitness := by rfl

/-- `wienerGluedMeasure` is a probability measure. -/
theorem isProbabilityMeasure_wienerGluedMeasure :
    IsProbabilityMeasure wienerGluedMeasure := by
  have : IsProbabilityMeasure wienerMeasureWitness :=
    isWienerMeasure_wienerMeasureWitness.isProbabilityMeasure
  rw [wienerGluedMeasure_def]
  infer_instance

/-- The natural filtration of `gluedWienerProcess` on `ℕ → C(unitInterval, ℝ)`. -/
def wienerNaturalFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) :=
  Filtration.natural gluedWienerProcess fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable

/-- Definitional unfolding of `wienerNaturalFiltration`. -/
theorem wienerNaturalFiltration_def :
    wienerNaturalFiltration =
      Filtration.natural gluedWienerProcess
        fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable := by rfl

/-- The glued Wiener process equipped with its natural filtration and `wienerGluedMeasure` is a
filtered pre-Brownian motion on `ℝ≥0`. -/
theorem isFilteredPreBrownianReal_wienerGlued :
    TauCeti.Probability.IsFilteredPreBrownianReal
      wienerNaturalFiltration gluedWienerProcess wienerGluedMeasure :=
  isWienerMeasure_wienerMeasureWitness.isPreBrownianReal_gluedWienerProcess
    |>.isFilteredPreBrownianReal_natural
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable

end Papers.arxiv_2408_12905

end
