module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Fraser, "On variants of the
   Furstenberg set problem", arXiv:2409.03678v2, https://arxiv.org/abs/2409.03678v2, DOI:
   https://doi.org/10.1090/proc/17521. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03678.PackingBranch

/-!
# Upper Box-Dimension Covering Bounds (`arXiv:2409.03678v2`, Section 5)

Establishes the upper box-dimension upper bounds for `limitLines` and `limitSet` across all
intermediate scales `20 * η_{k+1} ≤ δ < 20 * η_k` in the alternating Option (A) / Option (B)
Cantor-tree construction from Section 5 of Jonathan M. Fraser, *On variants of the Furstenberg set
problem* (`arXiv:2409.03678v2`).

## Main declarations

- `Papers.arxiv_2409_03678.stageScale_le_half_pow`,
  `Papers.arxiv_2409_03678.tendsto_stageScale_zero`: super-exponential decay and convergence
  of `stageScale` to `0`.
- `Papers.arxiv_2409_03678.upperBoxDim_limitLines_le`: `upperBoxDim limitLines ≤ t`.
- `Papers.arxiv_2409_03678.upperBoxDim_limitSet_le`: `upperBoxDim limitSet ≤ max s_eff (t / 2)`
  when `stageScale` uses `stageTargetExp s_eff`.

## Source correspondence

- `main.tex`: Section 5 intermediate-scale covering bounds
  (`main.tex:512-544`) in the proof of Theorem 1.4.

## Formalization notes

None.
-/

public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2409_03678

open EuclideanGeometry

noncomputable section

section ScaleConvergence

/-- `stageScale` is bounded above by `(1 / 2) ^ k`. -/
theorem stageScale_le_half_pow {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1) (k : ℕ) :
    stageScale d hd t s_seq k ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨_, _, _, _, h64, _, _, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le k
    have hstep : stageScale d hd t s_seq (k + 1) ≤ (1 / 2) * stageScale d hd t s_seq k := by
      linarith
    rw [pow_succ, mul_comm ((1 / 2 : ℝ) ^ k)]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- `stageScale` converges to `0` as `k → ∞`. -/
theorem tendsto_stageScale_zero {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1) :
    Tendsto (stageScale d hd t s_seq) atTop (𝓝 0) :=
  squeeze_zero (fun k ↦ (stageScale_spec hd ht0 ht_le hs_pos hs_le k).1.le)
    (stageScale_le_half_pow hd ht0 ht_le hs_pos hs_le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- Every scale `0 < δ < 20 * stageScale k₀` falls into a stage interval
`20 * stageScale (k + 1) ≤ δ < 20 * stageScale k` for some `k ≥ k₀`. -/
private lemma exists_stage_interval {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {k₀ : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ_lt : δ < 20 * stageScale d hd t s_seq k₀) :
    ∃ k : ℕ, k₀ ≤ k ∧
      20 * stageScale d hd t s_seq (k + 1) ≤ δ ∧ δ < 20 * stageScale d hd t s_seq k := by
  classical
  have htend : Tendsto (fun n : ℕ ↦ 20 * stageScale d hd t s_seq (k₀ + n)) atTop (𝓝 0) := by
    have h1 := (tendsto_stageScale_zero hd ht0 ht_le hs_pos hs_le).comp (tendsto_add_atTop_nat k₀)
    simpa [add_comm k₀] using h1.const_mul 20
  have hex : ∃ n : ℕ, 20 * stageScale d hd t s_seq (k₀ + n) ≤ δ := by
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hδ0)).exists
    exact ⟨n, hn.le⟩
  let n := Nat.find hex
  have hn_spec : 20 * stageScale d hd t s_seq (k₀ + n) ≤ δ := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hn0, add_zero] at hn_spec
    linarith
  let m := n - 1
  have hm_lt : m < n := by omega
  have hm_gt : δ < 20 * stageScale d hd t s_seq (k₀ + m) := not_le.mp (Nat.find_min hex hm_lt)
  refine ⟨k₀ + m, Nat.le_add_right k₀ m, ?_, hm_gt⟩
  have heq : k₀ + m + 1 = k₀ + n := by omega
  rwa [heq]

private lemma toENNReal_coveringNumber_le_of_toNat_le {X : Type*} [PseudoEMetricSpace X]
    {ε : ℝ≥0} {A : Set X} {B : ℝ} (hne : Metric.coveringNumber ε A ≠ ⊤)
    (hle : ((Metric.coveringNumber ε A).toNat : ℝ) ≤ B) :
    (Metric.coveringNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal B := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn] at hle ⊢
  rw [ENat.toNat_natCast] at hle
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hle

private lemma rpow_neg_le_of_lt_twenty_mul {η δ e target ε : ℝ} {M : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h20 : δ < 20 * η)
    (he0 : 0 ≤ e) (heM : e ≤ (M : ℝ)) (het : e ≤ target + ε) :
    η ^ (-e) ≤ 20 ^ M * δ ^ (-(target + ε)) := by
  have hδ20_pos : 0 < δ / 20 := by positivity
  have hδ20_lt : δ / 20 < η := by linarith
  have h1 : η ^ (-e) ≤ (δ / 20) ^ (-e) :=
    Real.rpow_le_rpow_of_nonpos hδ20_pos hδ20_lt.le (neg_nonpos.mpr he0)
  have h2 : (δ / 20) ^ (-e) = (20 : ℝ) ^ e * δ ^ (-e) := by
    rw [div_eq_mul_inv, Real.mul_rpow hδ0.le (inv_nonneg.mpr (by norm_num)),
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
  have h20pow : (20 : ℝ) ^ e ≤ 20 ^ M :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) heM).trans_eq (Real.rpow_natCast _ _)
  have hδpow : δ ^ (-e) ≤ δ ^ (-(target + ε)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith)
  exact h1.trans (h2 ▸ mul_le_mul h20pow hδpow (Real.rpow_nonneg hδ0.le _) (by positivity))

end ScaleConvergence

section StageCardinalityHelpers

private lemma stageLines_card_even_le {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : Even k) :
    ((stageLines d hd t s_seq k).card : ℝ) ≤
      (stageScale d hd t s_seq k) ^ (-(1 / (k : ℝ))) := by
  let m := k - 1
  have hm_succ : m + 1 = k := Nat.sub_add_cancel hk1
  have hm_odd : Odd m := by obtain ⟨j, hj⟩ := hk; refine ⟨j - 1, ?_⟩; omega
  obtain ⟨_, _, _, _, _, _, _, hL_m, _, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le m
  have hlines : stageLines d hd t s_seq k = stageLines d hd t s_seq m := by
    rw [← hm_succ, stageLines_succ_odd d hd t s_seq hm_odd]
  have hcast : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hm_succ
  rw [hlines]
  simpa [hm_succ, hcast] using hL_m

private lemma stageLines_card_odd_le {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : Odd k) :
    ((stageLines d hd t s_seq k).card : ℝ) ≤
      (stageScale d hd t s_seq k) ^ (-(t + 1 / (k : ℝ))) := by
  classical
  let m := k - 1
  have hm_succ : m + 1 = k := Nat.sub_add_cancel hk1
  have hm_even : Even m := by obtain ⟨j, hj⟩ := hk; refine ⟨j, ?_⟩; omega
  obtain ⟨hηm0, hηm1, hηk0, _, _, h576_m, _, hL_m, _, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le m
  obtain ⟨_, _, hL_base⟩ := stageLines_spec hd ht0 ht_le hs_pos hs_le m
  have hη_succ : stageScale d hd t s_seq (m + 1) = stageScale d hd t s_seq k :=
    congrArg _ hm_succ
  have hηk_pos : 0 < stageScale d hd t s_seq k := hη_succ ▸ hηk0
  have h576_k : 576 * (stageScale d hd t s_seq k) ^ (t / (2 * ((d - 1 : ℕ) : ℝ))) ≤
      stageScale d hd t s_seq m := hη_succ ▸ h576_m
  have hsub : stageLines d hd t s_seq k ⊆
      (stageLines d hd t s_seq m).biUnion
        (optionALines hd t (stageScale d hd t s_seq m) (stageScale d hd t s_seq k)) := by
    intro L'' hL''
    have hL''m : L'' ∈ stageLines d hd t s_seq (m + 1) := by simpa [hm_succ] using hL''
    obtain ⟨hp_mem, _, hchild, _⟩ := stageParent_spec hd ht0 ht_le hs_pos hs_le m hL''m
    exact Finset.mem_biUnion.mpr ⟨_, hp_mem, by simpa [hm_succ] using hchild hm_even⟩
  have hcard_sum : ((stageLines d hd t s_seq k).card : ℝ) ≤
      ∑ L' ∈ stageLines d hd t s_seq m,
        ((optionALines hd t (stageScale d hd t s_seq m)
          (stageScale d hd t s_seq k) L').card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ L' ∈ stageLines d hd t s_seq m,
      ((optionALines hd t (stageScale d hd t s_seq m)
        (stageScale d hd t s_seq k) L').card : ℝ) ≤
        (stageScale d hd t s_seq k) ^ (-t) := fun L' hL' ↦ by
    have hAL := optionALines_spec hd ht0 ht_le hηm0 hηm1 hηk_pos h576_k (hL_base L' hL')
    have hpow1 : (stageScale d hd t s_seq m) ^ (2 * (d - 1)) ≤ 1 :=
      pow_le_one₀ hηm0.le hηm1
    exact hAL.2.2.2.2.1.trans (mul_le_of_le_one_right (Real.rpow_nonneg hηk_pos.le _) hpow1)
  have hcast : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hm_succ
  have hLm_le : ((stageLines d hd t s_seq m).card : ℝ) ≤
      (stageScale d hd t s_seq k) ^ (-(1 / (k : ℝ))) := by
    simpa [hm_succ, hcast] using hL_m
  calc ((stageLines d hd t s_seq k).card : ℝ)
    _ ≤ ∑ _L' ∈ stageLines d hd t s_seq m, (stageScale d hd t s_seq k) ^ (-t) :=
        hcard_sum.trans (Finset.sum_le_sum hterm)
    _ = ((stageLines d hd t s_seq m).card : ℝ) * (stageScale d hd t s_seq k) ^ (-t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (stageScale d hd t s_seq k) ^ (-(1 / (k : ℝ))) * (stageScale d hd t s_seq k) ^ (-t) :=
        mul_le_mul_of_nonneg_right hLm_le (Real.rpow_nonneg hηk_pos.le _)
    _ = (stageScale d hd t s_seq k) ^ (-(t + 1 / (k : ℝ))) := by
        rw [← Real.rpow_add hηk_pos, show -(1 / (k : ℝ)) + -t = -(t + 1 / (k : ℝ)) by ring]

private lemma stageMarks_sum_even_le {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : Even k) :
    (∑ L' ∈ stageLines d hd t s_seq k, ((stageMarks d hd t s_seq k L').card : ℝ)) ≤
      (stageScale d hd t s_seq k) ^ (-(s_seq (k - 1) + 1 / (k : ℝ))) := by
  let m := k - 1
  have hm_succ : m + 1 = k := Nat.sub_add_cancel hk1
  have hm_odd : Odd m := by obtain ⟨j, hj⟩ := hk; refine ⟨j - 1, ?_⟩; omega
  obtain ⟨hηm0, hηm1, hηk0, _, _, _, h128_m, _, hMQ_m, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le m
  have hη_succ : stageScale d hd t s_seq (m + 1) = stageScale d hd t s_seq k :=
    congrArg _ hm_succ
  have hηk_pos : 0 < stageScale d hd t s_seq k := hη_succ ▸ hηk0
  have h128_k : 128 * (stageScale d hd t s_seq k) ^ (s_seq m) ≤ stageScale d hd t s_seq m :=
    hη_succ ▸ h128_m
  have hlines : stageLines d hd t s_seq k = stageLines d hd t s_seq m := by
    rw [← hm_succ, stageLines_succ_odd d hd t s_seq hm_odd]
  have hterm : ∀ L' ∈ stageLines d hd t s_seq m,
      ((stageMarks d hd t s_seq k L').card : ℝ) ≤
        ((stageMarks d hd t s_seq m L').card : ℝ) *
          (stageScale d hd t s_seq k) ^ (-s_seq m) := fun L' hL' ↦ by
    have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le m hL'
    have hBM := optionBMarks_spec (hs_pos m) (hs_le m) hηm0 hηm1 hηk_pos h128_k
      hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
    have hmarks : stageMarks d hd t s_seq k L' =
        optionBMarks (s_seq m) (stageScale d hd t s_seq m) (stageScale d hd t s_seq k) L'
          (stageMarks d hd t s_seq m L') := by
      simpa only [hm_succ] using stageMarks_succ_odd d hd t s_seq hm_odd hL'
    have hcoef : (1 / 16 : ℝ) * (stageScale d hd t s_seq k) ^ (-s_seq m) *
        stageScale d hd t s_seq m ≤ (stageScale d hd t s_seq k) ^ (-s_seq m) := by
      have h1 : (1 / 16 : ℝ) * (stageScale d hd t s_seq k) ^ (-s_seq m) ≤
          (stageScale d hd t s_seq k) ^ (-s_seq m) := by
        linarith [Real.rpow_nonneg hηk_pos.le (-s_seq m)]
      exact (mul_le_of_le_one_right (by positivity) hηm1).trans h1
    rw [hmarks]
    exact hBM.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg _))
  have hQ_ge1 : (1 : ℝ) ≤ (10 * (stageRatDen d hd t s_seq m : ℝ) + 1) ^ (d - 1) :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (stageRatDen d hd t s_seq m)])
  have hcast : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hm_succ
  have hMm_le : (∑ L' ∈ stageLines d hd t s_seq m, ((stageMarks d hd t s_seq m L').card : ℝ)) ≤
      (stageScale d hd t s_seq k) ^ (-(1 / (k : ℝ))) := by
    have h1 : (∑ L' ∈ stageLines d hd t s_seq m, ((stageMarks d hd t s_seq m L').card : ℝ)) ≤
        (∑ L' ∈ stageLines d hd t s_seq m, ((stageMarks d hd t s_seq m L').card : ℝ)) *
          (10 * (stageRatDen d hd t s_seq m : ℝ) + 1) ^ (d - 1) :=
      le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hQ_ge1
    exact h1.trans (by simpa [hm_succ, hcast] using hMQ_m)
  calc ∑ L' ∈ stageLines d hd t s_seq k, ((stageMarks d hd t s_seq k L').card : ℝ)
    _ = ∑ L' ∈ stageLines d hd t s_seq m, ((stageMarks d hd t s_seq k L').card : ℝ) := by
        rw [hlines]
    _ ≤ ∑ L' ∈ stageLines d hd t s_seq m,
          ((stageMarks d hd t s_seq m L').card : ℝ) *
            (stageScale d hd t s_seq k) ^ (-s_seq m) := Finset.sum_le_sum hterm
    _ = (∑ L' ∈ stageLines d hd t s_seq m, ((stageMarks d hd t s_seq m L').card : ℝ)) *
          (stageScale d hd t s_seq k) ^ (-s_seq m) := by rw [← Finset.sum_mul]
    _ ≤ (stageScale d hd t s_seq k) ^ (-(1 / (k : ℝ))) *
          (stageScale d hd t s_seq k) ^ (-s_seq m) :=
        mul_le_mul_of_nonneg_right hMm_le (Real.rpow_nonneg hηk_pos.le _)
    _ = (stageScale d hd t s_seq k) ^ (-(s_seq m + 1 / (k : ℝ))) := by
        rw [← Real.rpow_add hηk_pos, show -(1 / (k : ℝ)) + -s_seq m = -(s_seq m + 1 / (k : ℝ)) by
          ring]

private lemma stageAllMarks_card_odd_le {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : Odd k) :
    ((stageAllMarks d hd t s_seq k).card : ℝ) ≤
      (stageScale d hd t s_seq k) ^ (-(t / 2 + 1 / (k : ℝ))) := by
  classical
  let m := k - 1
  have hm_succ : m + 1 = k := Nat.sub_add_cancel hk1
  have hm_even : Even m := by obtain ⟨j, hj⟩ := hk; refine ⟨j, ?_⟩; omega
  obtain ⟨hηm0, hηm1, hηk0, _, h64_m, h576_m, _, _, hMQ_m, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le m
  have hη_succ : stageScale d hd t s_seq (m + 1) = stageScale d hd t s_seq k :=
    congrArg _ hm_succ
  have hηk_pos : 0 < stageScale d hd t s_seq k := hη_succ ▸ hηk0
  have h64_k : 64 * stageScale d hd t s_seq k ≤ stageScale d hd t s_seq m := hη_succ ▸ h64_m
  have h576_k : 576 * (stageScale d hd t s_seq k) ^ (t / (2 * ((d - 1 : ℕ) : ℝ))) ≤
      stageScale d hd t s_seq m := hη_succ ▸ h576_m
  obtain ⟨hQ_ge1, hrat_m⟩ := stageMarks_rat_even hd ht0 ht_le hs_pos hs_le hm_even
  let U : AffineGrassmannian d 1 → Finset (EuclideanSpace ℝ (Fin d)) := fun L' ↦
    (optionALines hd t (stageScale d hd t s_seq m) (stageScale d hd t s_seq k) L').biUnion
      fun L'' ↦ optionAMarks hd t (stageScale d hd t s_seq m) (stageScale d hd t s_seq k) L' L''
        (stageMarks d hd t s_seq m L')
  have hsub : stageAllMarks d hd t s_seq k ⊆ (stageLines d hd t s_seq m).biUnion U := by
    intro x hx
    rcases (mem_stageAllMarks_iff ..).mp hx with ⟨L'', hL'', hxL''⟩
    have hL''m : L'' ∈ stageLines d hd t s_seq (m + 1) := by simpa [hm_succ] using hL''
    obtain ⟨hp_mem, _, hchild, _⟩ := stageParent_spec hd ht0 ht_le hs_pos hs_le m hL''m
    have hms := stageMarks_succ_even d hd t s_seq hm_even hL''m
    have hx_opt : x ∈ optionAMarks hd t (stageScale d hd t s_seq m) (stageScale d hd t s_seq k)
        (stageParent d hd t s_seq m L'') L''
        (stageMarks d hd t s_seq m (stageParent d hd t s_seq m L'')) := by
      have hx' : x ∈ stageMarks d hd t s_seq (m + 1) L'' := by simpa [hm_succ] using hxL''
      rw [hms] at hx'
      simpa [hm_succ] using hx'
    exact Finset.mem_biUnion.mpr ⟨_, hp_mem, Finset.mem_biUnion.mpr
      ⟨L'', by simpa [hm_succ] using hchild hm_even, hx_opt⟩⟩
  have hcard_sum : ((stageAllMarks d hd t s_seq k).card : ℝ) ≤
      ∑ L' ∈ stageLines d hd t s_seq m, ((U L').card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ L' ∈ stageLines d hd t s_seq m, ((U L').card : ℝ) ≤
      ((stageMarks d hd t s_seq m L').card : ℝ) *
        ((10 * (stageRatDen d hd t s_seq m : ℝ) + 1) ^ (d - 1) *
          (stageScale d hd t s_seq k) ^ (-t / 2)) := fun L' hL' ↦ by
    have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le m hL'
    exact (optionAMarks_biUnion_spec hd ht0 ht_le hηm0 hηm1 hηk_pos h576_k h64_k
      hM.1 hM.2.1 hM.2.2.1 hM.2.2.2).2 hQ_ge1 (hrat_m L' hL')
  have hcast : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hm_succ
  have hMQ_k : (∑ L' ∈ stageLines d hd t s_seq m, ((stageMarks d hd t s_seq m L').card : ℝ)) *
      (10 * (stageRatDen d hd t s_seq m : ℝ) + 1) ^ (d - 1) ≤
      (stageScale d hd t s_seq k) ^ (-(1 / (k : ℝ))) := by
    simpa [hm_succ, hcast] using hMQ_m
  calc ((stageAllMarks d hd t s_seq k).card : ℝ)
    _ ≤ ∑ L' ∈ stageLines d hd t s_seq m, ((stageMarks d hd t s_seq m L').card : ℝ) *
          ((10 * (stageRatDen d hd t s_seq m : ℝ) + 1) ^ (d - 1) *
            (stageScale d hd t s_seq k) ^ (-t / 2)) :=
        hcard_sum.trans (Finset.sum_le_sum hterm)
    _ = ((∑ L' ∈ stageLines d hd t s_seq m, ((stageMarks d hd t s_seq m L').card : ℝ)) *
          (10 * (stageRatDen d hd t s_seq m : ℝ) + 1) ^ (d - 1)) *
          (stageScale d hd t s_seq k) ^ (-t / 2) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (stageScale d hd t s_seq k) ^ (-(1 / (k : ℝ))) *
          (stageScale d hd t s_seq k) ^ (-t / 2) :=
        mul_le_mul_of_nonneg_right hMQ_k (Real.rpow_nonneg hηk_pos.le _)
    _ = (stageScale d hd t s_seq k) ^ (-(t / 2 + 1 / (k : ℝ))) := by
        rw [← Real.rpow_add hηk_pos, show -(1 / (k : ℝ)) + -t / 2 = -(t / 2 + 1 / (k : ℝ)) by
          ring]

end StageCardinalityHelpers

section UpperBoxBounds

private lemma limitLines_optionARadius_pow_le {d : ℕ} (hd : 2 ≤ d) {t η_k η' δ : ℝ}
    (ht0 : 0 ≤ t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ)) (hη0 : 0 < η_k) (hη1 : η_k ≤ 1)
    (hη'0 : 0 < η') (h20η' : 20 * η' ≤ δ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    max ((optionARadius d t η_k η' / δ) ^ (2 * (d - 1))) 1 ≤
      20 ^ (2 * (d - 1)) * δ ^ (-t) := by
  have hd_sub1_pos : (0 : ℝ) < 2 * ((d - 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
    linarith
  have hd_sub1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
  have h1_le : (1 : ℝ) ≤ 20 ^ (2 * (d - 1)) * δ ^ (-t) := by
    have h1 : (1 : ℝ) ≤ 20 ^ (2 * (d - 1)) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ δ ^ (-t) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (neg_nonpos.mpr ht0)
    nlinarith
  refine max_le ?_ h1_le
  have hexp_nn : 0 ≤ 1 - t / (2 * ((d - 1 : ℕ) : ℝ)) := by
    rw [sub_nonneg, div_le_one hd_sub1_pos]; exact ht_le
  have hrA_le : optionARadius d t η_k η' ≤ (δ / 20) ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) := by
    rw [optionARadius_eq]
    simpa only [mul_one] using
      mul_le_mul (Real.rpow_le_rpow hη'0.le (by linarith) hexp_nn) hη1 hη0.le
        (Real.rpow_nonneg (by positivity) _)
  have hdiv_le : optionARadius d t η_k η' / δ ≤
      20 * δ ^ (-t / (2 * ((d - 1 : ℕ) : ℝ))) := by
    have h1 : (δ / 20) ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) / δ =
        (20 : ℝ) ^ (-(1 - t / (2 * ((d - 1 : ℕ) : ℝ)))) *
          δ ^ (-t / (2 * ((d - 1 : ℕ) : ℝ))) := by
      rw [Real.div_rpow hδ0.le (by norm_num), div_div, mul_comm (20 ^ _), ← div_div,
        ← Real.rpow_sub_one hδ0.ne', div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 20),
        mul_comm _ ((20 : ℝ) ^ _)]
      congr 2; ring
    have h20_le : (20 : ℝ) ^ (-(1 - t / (2 * ((d - 1 : ℕ) : ℝ)))) ≤ 20 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 20)
    calc optionARadius d t η_k η' / δ
      _ ≤ (δ / 20) ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) / δ :=
          div_le_div_of_nonneg_right hrA_le hδ0.le
      _ = (20 : ℝ) ^ (-(1 - t / (2 * ((d - 1 : ℕ) : ℝ)))) *
            δ ^ (-t / (2 * ((d - 1 : ℕ) : ℝ))) := h1
      _ ≤ 20 * δ ^ (-t / (2 * ((d - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right h20_le (Real.rpow_nonneg hδ0.le _)
  have hrA_nn : 0 ≤ optionARadius d t η_k η' / δ := by rw [optionARadius_eq]; positivity
  calc (optionARadius d t η_k η' / δ) ^ (2 * (d - 1))
    _ ≤ (20 * δ ^ (-t / (2 * ((d - 1 : ℕ) : ℝ)))) ^ (2 * (d - 1)) :=
        pow_le_pow_left₀ hrA_nn hdiv_le _
    _ = 20 ^ (2 * (d - 1)) * δ ^ (-t) := by
        rw [mul_pow, ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le]
        congr 2; rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp [hd_sub1_ne]

/-- `upperBoxDim (limitLines d hd t s_seq) ≤ ENNReal.ofReal t`. -/
theorem upperBoxDim_limitLines_le {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1) :
    Metric.upperBoxDim (limitLines d hd t s_seq) ≤ ENNReal.ofReal t := by
  have hL_bdd : Bornology.IsBounded (limitLines d hd t s_seq) :=
    (limitLines_nonempty_and_isCompact hd ht0 ht_le hs_pos hs_le).2.isBounded
  refine Metric.upperBoxDim_le_of_eventually_coveringNumber hL_bdd fun ε hε ↦ ?_
  let K : ℕ := ⌈1 / ε⌉₊ + 2
  have hK_eps : 1 / (K : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 1 / ε < (K : ℝ) := by dsimp [K]; push_cast; linarith
    exact ((one_div_lt hε (by positivity)).mp h2).le
  let C : ℝ := euclidBallCovConst (d - 1) ^ 2 * 20 ^ (2 * (d - 1) + 1)
  have hC_pos : 0 < C := by
    dsimp [C]; positivity [one_le_euclidBallCovConst (d - 1)]
  let δ₀ : ℝ := min 1 (20 * stageScale d hd t s_seq K)
  have hδ₀_pos : 0 < δ₀ :=
    lt_min zero_lt_one (mul_pos (by norm_num) (stageScale_spec hd ht0 ht_le hs_pos hs_le K).1)
  refine ⟨C, hC_pos, δ₀, hδ₀_pos, fun δ hδ0 hδ_lt ↦ ?_⟩
  have hδ_pos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ0
  have hδ_le1 : (δ : ℝ) ≤ 1 := (hδ_lt.trans_le (min_le_left _ _)).le
  have hδ_nn : Real.toNNReal (δ : ℝ) = δ := Real.toNNReal_coe
  obtain ⟨k, hkK, hδ_ge, hδ_lt_k⟩ := exists_stage_interval hd ht0 ht_le hs_pos hs_le hδ_pos
    (hδ_lt.trans_le (min_le_right _ _))
  have hk1 : 1 ≤ k := le_trans (by dsimp [K]; omega) hkK
  obtain ⟨hη0, hη1, hη'0, _, _, h576, _, _, _, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le k
  obtain ⟨_, _, hL_base⟩ := stageLines_spec hd ht0 ht_le hs_pos hs_le k
  have hk_eps : 1 / (k : ℝ) ≤ ε := by
    have hle : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK
    exact (one_div_le_one_div (by positivity) (by positivity)).mpr hle |>.trans hK_eps
  have hsub_nhds : limitLines d hd t s_seq ⊆
      ⋃ L'' ∈ stageLines d hd t s_seq (k + 1),
        Metric.closedBall L'' (stageScale d hd t s_seq (k + 1)) := by
    intro L hL
    have hk1' := (mem_limitLines_iff ..).mp hL (k + 1)
    rwa [stageLineNhds_def] at hk1'
  have h4R : 4 * stageScale d hd t s_seq (k + 1) ≤ (δ : ℝ) := by linarith
  by_cases hk_even : Even k
  · let M : Set (AffineGrassmannian d 1) :=
      (stageLines d hd t s_seq (k + 1) : Set (AffineGrassmannian d 1))
    have hM_eq : M = ⋃ L' ∈ stageLines d hd t s_seq k,
        (optionALines hd t (stageScale d hd t s_seq k)
          (stageScale d hd t s_seq (k + 1)) L' : Set (AffineGrassmannian d 1)) := by
      ext L''
      simp only [M, Finset.mem_coe, mem_stageLines_succ_even_iff d hd t s_seq hk_even,
        mem_iUnion₂, exists_prop]
    have hAL := fun L' (hL' : L' ∈ stageLines d hd t s_seq k) ↦
      (optionALines_spec hd ht0 ht_le hη0 hη1 hη'0 h576 (hL_base L' hL')).2.2.2.2.2 hδ_pos
    obtain ⟨hU_ne, hU_sum⟩ := coveringNumber_biUnion_finset_toReal_le
      (Real.toNNReal ((δ : ℝ) / 4)) (stageLines d hd t s_seq k)
      (fun L' ↦ (optionALines hd t (stageScale d hd t s_seq k)
        (stageScale d hd t s_seq (k + 1)) L' : Set (AffineGrassmannian d 1)))
      fun L' hL' ↦ (hAL L' hL').1
    rw [← hM_eq] at hU_ne hU_sum
    have hcov_lim : Metric.coveringNumber δ (limitLines d hd t s_seq) ≤
        Metric.coveringNumber (Real.toNNReal ((δ : ℝ) / 4)) M := by
      simpa only [hδ_nn] using
        coveringNumber_biUnion_closedBall_le_of_four_mul_le hδ_pos h4R hsub_nhds hU_ne
    have hLk_bound : ((stageLines d hd t s_seq k).card : ℝ) ≤ 20 * (δ : ℝ) ^ (-ε) := by
      have hk1_le : 1 / (k : ℝ) ≤ ((1 : ℕ) : ℝ) := by
        push_cast; exact div_le_one_of_le₀ (by exact_mod_cast hk1) (by positivity)
      have hpow := rpow_neg_le_of_lt_twenty_mul (target := 0) (ε := ε) (M := 1)
        hδ_pos hδ_le1 hδ_lt_k (by positivity) hk1_le (by linarith)
      simpa using (stageLines_card_even_le hd ht0 ht_le hs_pos hs_le hk1 hk_even).trans hpow
    have hrA_pow := limitLines_optionARadius_pow_le hd ht0.le ht_le hη0 hη1 hη'0
      (by linarith) hδ_pos hδ_le1
    have hsum_le := hU_sum.trans (Finset.sum_le_sum fun L' hL' ↦ (hAL L' hL').2)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hM_toNat : ((Metric.coveringNumber (Real.toNNReal ((δ : ℝ) / 4)) M).toNat : ℝ) ≤
        C * (δ : ℝ) ^ (-(t + ε)) := by
      calc ((Metric.coveringNumber (Real.toNNReal ((δ : ℝ) / 4)) M).toNat : ℝ)
        _ ≤ ((stageLines d hd t s_seq k).card : ℝ) *
              (euclidBallCovConst (d - 1) ^ 2 *
                max ((optionARadius d t (stageScale d hd t s_seq k)
                  (stageScale d hd t s_seq (k + 1)) / (δ : ℝ)) ^ (2 * (d - 1))) 1) :=
            hsum_le
        _ ≤ (20 * (δ : ℝ) ^ (-ε)) *
              (euclidBallCovConst (d - 1) ^ 2 * (20 ^ (2 * (d - 1)) * (δ : ℝ) ^ (-t))) :=
            mul_le_mul hLk_bound
              (mul_le_mul_of_nonneg_left hrA_pow (sq_nonneg _)) (by positivity) (by positivity)
        _ = C * ((δ : ℝ) ^ (-t) * (δ : ℝ) ^ (-ε)) := by
            dsimp [C]; rw [pow_add, pow_one]; ring
        _ = C * (δ : ℝ) ^ (-(t + ε)) := by
            rw [← Real.rpow_add hδ_pos, show -t + -ε = -(t + ε) by ring]
    exact (ENat.toENNReal_mono hcov_lim).trans
      (toENNReal_coveringNumber_le_of_toNat_le hU_ne hM_toNat)
  · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_even
    have hlines_eq := stageLines_succ_odd d hd t s_seq hk_odd
    let M : Set (AffineGrassmannian d 1) :=
      (stageLines d hd t s_seq (k + 1) : Set (AffineGrassmannian d 1))
    obtain ⟨hM_ne, hM_card⟩ := coveringNumber_finset_card_le
      (Real.toNNReal ((δ : ℝ) / 4)) (stageLines d hd t s_seq (k + 1))
    have hcov_lim : Metric.coveringNumber δ (limitLines d hd t s_seq) ≤
        Metric.coveringNumber (Real.toNNReal ((δ : ℝ) / 4)) M := by
      simpa only [hδ_nn] using
        coveringNumber_biUnion_closedBall_le_of_four_mul_le hδ_pos h4R hsub_nhds hM_ne
    have hLk_bound : ((stageLines d hd t s_seq k).card : ℝ) ≤
        20 ^ (2 * (d - 1) + 1) * (δ : ℝ) ^ (-(t + ε)) := by
      have hk1_le : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk1) (by positivity)
      have hexp : t + 1 / (k : ℝ) ≤ ((2 * (d - 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hpow := rpow_neg_le_of_lt_twenty_mul (target := t) (ε := ε) (M := 2 * (d - 1) + 1)
        hδ_pos hδ_le1 hδ_lt_k (by positivity) hexp (by linarith)
      exact (stageLines_card_odd_le hd ht0 ht_le hs_pos hs_le hk1 hk_odd).trans hpow
    have hC_ge : 20 ^ (2 * (d - 1) + 1) ≤ C := by
      dsimp [C]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_euclidBallCovConst _))
    have hM_toNat : ((Metric.coveringNumber (Real.toNNReal ((δ : ℝ) / 4)) M).toNat : ℝ) ≤
        C * (δ : ℝ) ^ (-(t + ε)) := by
      calc ((Metric.coveringNumber (Real.toNNReal ((δ : ℝ) / 4)) M).toNat : ℝ)
        _ ≤ ((stageLines d hd t s_seq (k + 1)).card : ℝ) := hM_card
        _ = ((stageLines d hd t s_seq k).card : ℝ) := by rw [hlines_eq]
        _ ≤ 20 ^ (2 * (d - 1) + 1) * (δ : ℝ) ^ (-(t + ε)) := hLk_bound
        _ ≤ C * (δ : ℝ) ^ (-(t + ε)) :=
            mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hδ_pos.le _)
    exact (ENat.toENNReal_mono hcov_lim).trans
      (toENNReal_coveringNumber_le_of_toNat_le hM_ne hM_toNat)

private lemma stageAllMarks_cov_succ_even_le {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {k : ℕ} (hk : Even k) {δ : ℝ} (hδ : 0 < δ) :
    Metric.coveringNumber (Real.toNNReal (δ / 2))
        (stageAllMarks d hd t s_seq (k + 1) : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ ∧
      ((Metric.coveringNumber (Real.toNNReal (δ / 2))
          (stageAllMarks d hd t s_seq (k + 1) : Set (EuclideanSpace ℝ (Fin d)))).toNat : ℝ) ≤
        (∑ L' ∈ stageLines d hd t s_seq k, ((stageMarks d hd t s_seq k L').card : ℝ)) *
          (euclidBallCovConst (d - 1) *
            max ((optionARadius d t (stageScale d hd t s_seq k)
              (stageScale d hd t s_seq (k + 1)) / δ) ^ (d - 1)) 1) := by
  classical
  obtain ⟨hη0, hη1, hη'0, _, h64, h576, _, _, _, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le k
  obtain ⟨_, hL_sep, hL_base⟩ := stageLines_spec hd ht0 ht_le hs_pos hs_le k
  let U : AffineGrassmannian d 1 → Finset (EuclideanSpace ℝ (Fin d)) := fun L' ↦
    (optionALines hd t (stageScale d hd t s_seq k) (stageScale d hd t s_seq (k + 1)) L').biUnion
      fun L'' ↦ optionAMarks hd t (stageScale d hd t s_seq k) (stageScale d hd t s_seq (k + 1))
        L' L'' (stageMarks d hd t s_seq k L')
  have heq : (stageAllMarks d hd t s_seq (k + 1) : Set (EuclideanSpace ℝ (Fin d))) =
      ⋃ L' ∈ stageLines d hd t s_seq k, (U L' : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y
    simp only [Finset.mem_coe, mem_stageAllMarks_iff, mem_iUnion₂, exists_prop]
    constructor
    · rintro ⟨L'', hL'', hyL''⟩
      obtain ⟨hp_mem, _, hchild, _⟩ := stageParent_spec hd ht0 ht_le hs_pos hs_le k hL''
      have hms := stageMarks_succ_even d hd t s_seq hk hL''
      exact ⟨_, hp_mem, Finset.mem_biUnion.mpr ⟨L'', hchild hk, hms ▸ hyL''⟩⟩
    · rintro ⟨L', hL', hyU⟩
      rcases Finset.mem_biUnion.mp hyU with ⟨L'', hL'', hyL''⟩
      have hL''_st : L'' ∈ stageLines d hd t s_seq (k + 1) :=
        (mem_stageLines_succ_even_iff d hd t s_seq hk).mpr ⟨L', hL', hL''⟩
      obtain ⟨hp_mem, hp_dist, _, _⟩ := stageParent_spec hd ht0 ht_le hs_pos hs_le k hL''_st
      have hp_eq : stageParent d hd t s_seq k L'' = L' := by
        by_contra hne
        have hsep := hL_sep (Finset.mem_coe.mpr hp_mem) (Finset.mem_coe.mpr hL') hne
        change (Real.toNNReal (stageScale d hd t s_seq k) : ℝ≥0∞) < edist _ _ at hsep
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hη0.le] at hsep
        have hgt : stageScale d hd t s_seq k < dist (stageParent d hd t s_seq k L'') L' :=
          (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne)).mp hsep
        have hAL := optionALines_spec hd ht0 ht_le hη0 hη1 hη'0 h576 (hL_base L' hL')
        have hrA_le : optionARadius d t (stageScale d hd t s_seq k)
            (stageScale d hd t s_seq (k + 1)) ≤ stageScale d hd t s_seq k := by
          have hd_sub1_pos : (0 : ℝ) < 2 * ((d - 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
            linarith
          have hexp : 0 ≤ 1 - t / (2 * ((d - 1 : ℕ) : ℝ)) := by
            rw [sub_nonneg, div_le_one hd_sub1_pos]; exact ht_le
          rw [optionARadius_eq]
          exact mul_le_of_le_one_left hη0.le (Real.rpow_le_one hη'0.le (by linarith) hexp)
        have hdist' : dist L'' L' ≤ stageScale d hd t s_seq k / 8 :=
          (hAL.2.1 L'' hL'').trans (by linarith)
        have htri := dist_triangle (stageParent d hd t s_seq k L'') L'' L'
        rw [dist_comm (stageParent d hd t s_seq k L'') L''] at htri
        linarith
      have hms := stageMarks_succ_even d hd t s_seq hk hL''_st
      exact ⟨L'', hL''_st, by rw [hms, hp_eq]; exact hyL''⟩
  have hcov_U := fun L' (hL' : L' ∈ stageLines d hd t s_seq k) ↦
    have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le k hL'
    (optionAMarks_biUnion_spec hd ht0 ht_le hη0 hη1 hη'0 h576 h64
      hM.1 hM.2.1 hM.2.2.1 hM.2.2.2).1 hδ
  obtain ⟨hU_ne, hU_sum⟩ := coveringNumber_biUnion_finset_toReal_le (Real.toNNReal (δ / 2))
    (stageLines d hd t s_seq k) (fun L' ↦ (U L' : Set (EuclideanSpace ℝ (Fin d))))
    fun L' hL' ↦ (hcov_U L' hL').1
  rw [← heq] at hU_ne hU_sum
  refine ⟨hU_ne, hU_sum.trans (Finset.sum_le_sum fun L' hL' ↦ (hcov_U L' hL').2 |>.trans_eq
    (by rfl)) |>.trans_eq (by rw [← Finset.sum_mul])⟩

private lemma stageAllMarks_cov_succ_odd_le {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {k : ℕ} (hk : Odd k) {δ : ℝ} (hδ : 0 < δ) :
    Metric.coveringNumber (Real.toNNReal (δ / 2))
        (stageAllMarks d hd t s_seq (k + 1) : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ ∧
      ((Metric.coveringNumber (Real.toNNReal (δ / 2))
          (stageAllMarks d hd t s_seq (k + 1) : Set (EuclideanSpace ℝ (Fin d)))).toNat : ℝ) ≤
        (∑ L' ∈ stageLines d hd t s_seq k, ((stageMarks d hd t s_seq k L').card : ℝ)) *
          (4 * max (optionBRadius (s_seq k) (stageScale d hd t s_seq k)
            (stageScale d hd t s_seq (k + 1)) / δ) 1) := by
  classical
  obtain ⟨hη0, hη1, hη'0, _, _, _, h128, _, _, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le k
  let B : AffineGrassmannian d 1 → Finset (EuclideanSpace ℝ (Fin d)) := fun L' ↦
    optionBMarks (s_seq k) (stageScale d hd t s_seq k) (stageScale d hd t s_seq (k + 1)) L'
      (stageMarks d hd t s_seq k L')
  have heq : (stageAllMarks d hd t s_seq (k + 1) : Set (EuclideanSpace ℝ (Fin d))) =
      ⋃ L' ∈ stageLines d hd t s_seq k, (B L' : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y
    simp only [Finset.mem_coe, mem_stageAllMarks_iff, stageLines_succ_odd d hd t s_seq hk,
      mem_iUnion₂, exists_prop, B]
    constructor <;> rintro ⟨L', hL', hyL'⟩
    · exact ⟨L', hL', by rw [← stageMarks_succ_odd d hd t s_seq hk hL']; exact hyL'⟩
    · exact ⟨L', hL', by rw [stageMarks_succ_odd d hd t s_seq hk hL']; exact hyL'⟩
  have hcov_B := fun L' (hL' : L' ∈ stageLines d hd t s_seq k) ↦
    have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le k hL'
    optionBMarks_covering_le (hs_pos k) (hs_le k) hη0 hη1 hη'0 h128 hM.2.1 hM.2.2.2 hδ
  obtain ⟨hU_ne, hU_sum⟩ := coveringNumber_biUnion_finset_toReal_le (Real.toNNReal (δ / 2))
    (stageLines d hd t s_seq k) (fun L' ↦ (B L' : Set (EuclideanSpace ℝ (Fin d))))
    fun L' hL' ↦ (hcov_B L' hL').1
  rw [← heq] at hU_ne hU_sum
  refine ⟨hU_ne, hU_sum.trans ((Finset.sum_le_sum fun L' hL' ↦ (hcov_B L' hL').2).trans_eq
    (by rw [← Finset.sum_mul]))⟩

private lemma optionA_small_scale_product_le {d : ℕ} (hd : 2 ≤ d)
    {t s_eff s_prev η_k η' δ M_k ε : ℝ} {k : ℕ}
    (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    (hη0 : 0 < η_k) (hη1 : η_k ≤ 1) (hη'0 : 0 < η') (hη'1 : η' ≤ 1)
    (hs_prev_le : s_prev ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h20η' : 20 * η' ≤ δ) (hδ_lt_rA : δ < optionARadius d t η_k η')
    (hMk_le : M_k ≤ η_k ^ (-(s_prev + 1 / (k : ℝ)))) (hk_eps : 1 / (k : ℝ) ≤ ε) :
    M_k * max ((optionARadius d t η_k η' / δ) ^ (d - 1)) 1 ≤
      400 * δ ^ (-(max s_eff (t / 2) + ε)) := by
  have hd_sub1_pos : (0 : ℝ) < 2 * ((d - 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
    linarith
  have hd_sub1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
  have hrA_le_η : optionARadius d t η_k η' ≤ η_k := by
    have hexp : 0 ≤ 1 - t / (2 * ((d - 1 : ℕ) : ℝ)) := by
      rw [sub_nonneg, div_le_one hd_sub1_pos]; exact ht_le
    rw [optionARadius_eq]
    exact mul_le_of_le_one_left hη0.le (Real.rpow_le_one hη'0.le hη'1 hexp)
  have hδ_lt_η : δ < η_k := hδ_lt_rA.trans_le hrA_le_η
  have hexp_nn : 0 ≤ ((d - 1 : ℕ) : ℝ) - t / 2 := by
    have : t / 2 ≤ ((d - 1 : ℕ) : ℝ) := by linarith
    linarith
  have hrA_pow : (optionARadius d t η_k η' / δ) ^ (d - 1) ≤ η_k ^ (d - 1) * δ ^ (-t / 2) := by
    have hrA_eq : optionARadius d t η_k η' / δ =
        η_k * (η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) / δ) := by
      rw [optionARadius_eq]; ring
    have hpow1 : (η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) / δ) ^ (d - 1) ≤ δ ^ (-t / 2) := by
      rw [div_pow, ← Real.rpow_natCast (η' ^ _), ← Real.rpow_mul hη'0.le, ← Real.rpow_natCast δ]
      have hmul_exp : (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * ((d - 1 : ℕ) : ℝ) =
          ((d - 1 : ℕ) : ℝ) - t / 2 := by field_simp [hd_sub1_ne]
      rw [hmul_exp]
      have h1 : η' ^ (((d - 1 : ℕ) : ℝ) - t / 2) ≤ δ ^ (((d - 1 : ℕ) : ℝ) - t / 2) :=
        Real.rpow_le_rpow hη'0.le (by linarith) hexp_nn
      have h2 : δ ^ (((d - 1 : ℕ) : ℝ) - t / 2) / δ ^ ((d - 1 : ℕ) : ℝ) = δ ^ (-t / 2) := by
        rw [← Real.rpow_sub hδ0]; congr 1; ring
      exact (div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hδ0.le _)).trans_eq h2
    rw [hrA_eq, mul_pow]
    exact mul_le_mul_of_nonneg_left hpow1 (pow_nonneg hη0.le _)
  have h1_le : (1 : ℝ) ≤ η_k ^ (d - 1) * δ ^ (-t / 2) :=
    (one_le_pow₀ ((one_le_div hδ0).mpr hδ_lt_rA.le)).trans hrA_pow
  have hmax_le : max ((optionARadius d t η_k η' / δ) ^ (d - 1)) 1 ≤
      η_k ^ (d - 1) * δ ^ (-t / 2) := max_le hrA_pow h1_le
  have hη_exp : η_k ^ (-(s_prev + 1 / (k : ℝ))) * η_k ^ (d - 1) ≤ η_k ^ (-(1 / (k : ℝ))) := by
    rw [← Real.rpow_natCast η_k, ← Real.rpow_add hη0]
    have hd1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
    exact Real.rpow_le_rpow_of_exponent_ge hη0 hη1 (by linarith)
  have hη_δ : η_k ^ (-(1 / (k : ℝ))) ≤ δ ^ (-ε) := by
    have h1 : η_k ^ (-(1 / (k : ℝ))) ≤ δ ^ (-(1 / (k : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hδ0 hδ_lt_η.le (neg_nonpos.mpr (by positivity))
    exact h1.trans (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith))
  have hδ_comb : δ ^ (-ε) * δ ^ (-t / 2) ≤ δ ^ (-(max s_eff (t / 2) + ε)) := by
    rw [← Real.rpow_add hδ0, show -ε + -t / 2 = -(t / 2 + ε) by ring]
    exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith [le_max_right s_eff (t / 2)])
  calc M_k * max ((optionARadius d t η_k η' / δ) ^ (d - 1)) 1
    _ ≤ η_k ^ (-(s_prev + 1 / (k : ℝ))) * (η_k ^ (d - 1) * δ ^ (-t / 2)) :=
        mul_le_mul hMk_le hmax_le (le_trans zero_le_one (le_max_right _ _))
          (Real.rpow_nonneg hη0.le _)
    _ = (η_k ^ (-(s_prev + 1 / (k : ℝ))) * η_k ^ (d - 1)) * δ ^ (-t / 2) := by ring
    _ ≤ η_k ^ (-(1 / (k : ℝ))) * δ ^ (-t / 2) :=
        mul_le_mul_of_nonneg_right hη_exp (Real.rpow_nonneg hδ0.le _)
    _ ≤ δ ^ (-ε) * δ ^ (-t / 2) :=
        mul_le_mul_of_nonneg_right hη_δ (Real.rpow_nonneg hδ0.le _)
    _ ≤ δ ^ (-(max s_eff (t / 2) + ε)) := hδ_comb
    _ ≤ 400 * δ ^ (-(max s_eff (t / 2) + ε)) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hδ0.le _) (by norm_num)

/-- `upperBoxDim (limitSet d hd t (stageTargetExp s_eff)) ≤ ENNReal.ofReal (max s_eff (t / 2))`.
-/
theorem upperBoxDim_limitSet_le {d : ℕ} (hd : 2 ≤ d) {s_eff t : ℝ}
    (hs0 : 0 < s_eff) (hs1 : s_eff ≤ 1)
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ)) :
    Metric.upperBoxDim (limitSet d hd t (stageTargetExp s_eff)) ≤
      ENNReal.ofReal (max s_eff (t / 2)) := by
  let s_seq := stageTargetExp s_eff
  have hs_pos : ∀ k, 0 < s_seq k := stageTargetExp_pos hs0
  have hs_lt1 : ∀ k, s_seq k < 1 := stageTargetExp_lt_one s_eff
  have hs_le : ∀ k, s_seq k ≤ 1 := fun k ↦ (hs_lt1 k).le
  have hs_le_eff : ∀ k, s_seq k ≤ s_eff := stageTargetExp_le hs1
  have hX_bdd : Bornology.IsBounded (limitSet d hd t s_seq) :=
    (limitSet_nonempty_and_isCompact hd ht0 ht_le hs_pos hs_le).2.isBounded
  refine Metric.upperBoxDim_le_of_eventually_coveringNumber hX_bdd fun ε hε ↦ ?_
  let K : ℕ := ⌈1 / ε⌉₊ + 2
  have hK_eps : 1 / (K : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 1 / ε < (K : ℝ) := by dsimp [K]; push_cast; linarith
    exact ((one_div_lt hε (by positivity)).mp h2).le
  let C_ball : ℝ := euclidBallCovConst d * 3 ^ d
  let C : ℝ := C_ball * max (euclidBallCovConst (d - 1) * 400) (20 ^ d)
  have hC_pos : 0 < C := by
    dsimp [C, C_ball]; positivity [one_le_euclidBallCovConst d, one_le_euclidBallCovConst (d - 1)]
  let δ₀ : ℝ := min 1 (20 * stageScale d hd t s_seq K)
  have hδ₀_pos : 0 < δ₀ :=
    lt_min zero_lt_one (mul_pos (by norm_num) (stageScale_spec hd ht0 ht_le hs_pos hs_le K).1)
  refine ⟨C, hC_pos, δ₀, hδ₀_pos, fun δ hδ0 hδ_lt ↦ ?_⟩
  have hδ_pos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ0
  have hδ_le1 : (δ : ℝ) ≤ 1 := (hδ_lt.trans_le (min_le_left _ _)).le
  have hδ_nn : Real.toNNReal (δ : ℝ) = δ := Real.toNNReal_coe
  obtain ⟨k, hkK, hδ_ge, hδ_lt_k⟩ := exists_stage_interval hd ht0 ht_le hs_pos hs_le hδ_pos
    (hδ_lt.trans_le (min_le_right _ _))
  have hk1 : 1 ≤ k := le_trans (by dsimp [K]; omega) hkK
  obtain ⟨hη0, hη1, hη'0, hη'half, _, _, _, _, _, h8M, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le k
  have hk_eps : 1 / (k : ℝ) ≤ ε := by
    have hle : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK
    exact (one_div_le_one_div (by positivity) (by positivity)).mpr hle |>.trans hK_eps
  have hk1_eps : 1 / ((k : ℝ) + 1) ≤ ε :=
    (one_div_le_one_div (by positivity) (by positivity)).mpr (by linarith) |>.trans hk_eps
  have hsub_nhds : limitSet d hd t s_seq ⊆
      ⋃ y ∈ (stageAllMarks d hd t s_seq (k + 1) : Set (EuclideanSpace ℝ (Fin d))),
        Metric.closedBall y (5 * stageScale d hd t s_seq (k + 1)) := by
    intro z hz
    have hk1' := (mem_limitSet_iff ..).mp hz (k + 1)
    rw [stagePointNhds_def] at hk1'
    simpa only [Finset.mem_coe] using hk1'
  have hratio2 : ((δ : ℝ) / 2 + 5 * stageScale d hd t s_seq (k + 1)) / ((δ : ℝ) / 2) ≤ 3 := by
    rw [div_le_iff₀ (half_pos hδ_pos)]; linarith
  have hball_bd_2 : ∀ {M_set : Set (EuclideanSpace ℝ (Fin d))},
      limitSet d hd t s_seq ⊆ ⋃ y ∈ M_set,
        Metric.closedBall y (5 * stageScale d hd t s_seq (k + 1)) →
      Metric.coveringNumber (Real.toNNReal ((δ : ℝ) / 2)) M_set ≠ ⊤ →
      Metric.coveringNumber (Real.toNNReal (δ : ℝ)) (limitSet d hd t s_seq) ≠ ⊤ ∧
        ((Metric.coveringNumber (Real.toNNReal (δ : ℝ))
            (limitSet d hd t s_seq)).toNat : ℝ) ≤
          C_ball * ((Metric.coveringNumber (Real.toNNReal ((δ : ℝ) / 2)) M_set).toNat : ℝ) := by
    intro M_set hsub hfin
    obtain ⟨hne, hle⟩ := coveringNumber_euclidean_closedBall_nhds_le (limitSet d hd t s_seq) M_set
      hδ_pos (by positivity : 0 ≤ 5 * stageScale d hd t s_seq (k + 1)) hsub hfin
    refine ⟨hne, hle.trans ?_⟩
    have hpow : (((δ : ℝ) / 2 + 5 * stageScale d hd t s_seq (k + 1)) / ((δ : ℝ) / 2)) ^ d ≤
        3 ^ d := pow_le_pow_left₀ (by positivity) hratio2 d
    have hcoef : euclidBallCovConst d *
        (((δ : ℝ) / 2 + 5 * stageScale d hd t s_seq (k + 1)) / ((δ : ℝ) / 2)) ^ d ≤ C_ball :=
      mul_le_mul_of_nonneg_left hpow (by linarith [one_le_euclidBallCovConst d])
    exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
  have hC_ball_pos : 0 < C_ball := by dsimp [C_ball]; positivity [one_le_euclidBallCovConst d]
  by_cases hk_even : Even k
  · set rA := optionARadius d t (stageScale d hd t s_seq k) (stageScale d hd t s_seq (k + 1))
    set M_k : ℝ := ∑ L' ∈ stageLines d hd t s_seq k, ((stageMarks d hd t s_seq k L').card : ℝ)
    obtain ⟨hM_ne, hM_cov⟩ :=
      stageAllMarks_cov_succ_even_le hd ht0 ht_le hs_pos hs_le hk_even hδ_pos
    obtain ⟨hlim_ne, hlim_cov⟩ := hball_bd_2 hsub_nhds hM_ne
    have hMk_le : M_k ≤ (stageScale d hd t s_seq k) ^ (-(s_seq (k - 1) + 1 / (k : ℝ))) :=
      stageMarks_sum_even_le hd ht0 ht_le hs_pos hs_le hk1 hk_even
    have hprod_le : M_k * max ((rA / (δ : ℝ)) ^ (d - 1)) 1 ≤
        400 * (δ : ℝ) ^ (-(max s_eff (t / 2) + ε)) := by
      rcases lt_or_ge (δ : ℝ) rA with hδ_lt_rA | hrA_le_δ
      · exact optionA_small_scale_product_le hd ht_le hη0 hη1 hη'0 (by linarith)
          (hs_le (k - 1)) hδ_pos hδ_le1 hδ_ge hδ_lt_rA hMk_le hk_eps
      · have hrA_pow1 : (rA / (δ : ℝ)) ^ (d - 1) ≤ 1 := by
          have hrA_nn : 0 ≤ rA / (δ : ℝ) := by dsimp [rA]; rw [optionARadius_eq]; positivity
          exact pow_le_one₀ hrA_nn ((div_le_one hδ_pos).mpr hrA_le_δ)
        rw [max_eq_right hrA_pow1, mul_one]
        have he_nn : 0 ≤ s_seq (k - 1) + 1 / (k : ℝ) := by
          linarith [hs_pos (k - 1), show (0 : ℝ) < 1 / (k : ℝ) by positivity]
        have he_le2 : s_seq (k - 1) + 1 / (k : ℝ) ≤ ((2 : ℕ) : ℝ) := by
          have hk1_le : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk1) (by positivity)
          push_cast; linarith [hs_le (k - 1)]
        have hpow := rpow_neg_le_of_lt_twenty_mul (target := max s_eff (t / 2)) (ε := ε) (M := 2)
          hδ_pos hδ_le1 hδ_lt_k he_nn he_le2
          (by linarith [hs_le_eff (k - 1), le_max_left s_eff (t / 2)])
        exact hMk_le.trans (hpow.trans_eq (by norm_num))
    have hC_ge : C_ball * (euclidBallCovConst (d - 1) * 400) ≤ C :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hC_ball_pos.le
    have hlim1 : ((Metric.coveringNumber (Real.toNNReal (δ : ℝ))
        (limitSet d hd t s_seq)).toNat : ℝ) ≤
        C_ball * (M_k * (euclidBallCovConst (d - 1) * max ((rA / (δ : ℝ)) ^ (d - 1)) 1)) :=
      hlim_cov.trans (mul_le_mul_of_nonneg_left hM_cov hC_ball_pos.le)
    have hstep2 : C_ball * (M_k * (euclidBallCovConst (d - 1) *
          max ((rA / (δ : ℝ)) ^ (d - 1)) 1)) ≤
        (C_ball * (euclidBallCovConst (d - 1) * 400)) *
          (δ : ℝ) ^ (-(max s_eff (t / 2) + ε)) := by
      have hc_nn : 0 ≤ C_ball * euclidBallCovConst (d - 1) :=
        mul_nonneg hC_ball_pos.le (le_trans zero_le_one (one_le_euclidBallCovConst (d - 1)))
      have hm := mul_le_mul_of_nonneg_left hprod_le hc_nn
      have h_lhs : C_ball * (M_k * (euclidBallCovConst (d - 1) *
            max ((rA / (δ : ℝ)) ^ (d - 1)) 1)) =
          (C_ball * euclidBallCovConst (d - 1)) * (M_k * max ((rA / (δ : ℝ)) ^ (d - 1)) 1) := by
        ring
      exact h_lhs.le.trans (hm.trans_eq (by ring))
    have hstep3 : (C_ball * (euclidBallCovConst (d - 1) * 400)) *
          (δ : ℝ) ^ (-(max s_eff (t / 2) + ε)) ≤ C * (δ : ℝ) ^ (-(max s_eff (t / 2) + ε)) :=
      mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hδ_pos.le _)
    simpa only [hδ_nn] using
      toENNReal_coveringNumber_le_of_toNat_le hlim_ne ((hlim1.trans hstep2).trans hstep3)
  · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_even
    set rB := optionBRadius (s_seq k) (stageScale d hd t s_seq k) (stageScale d hd t s_seq (k + 1))
    rcases lt_or_ge (δ : ℝ) rB with hδ_lt_rB | hrB_le_δ
    · obtain ⟨hM_ne, hM_cov⟩ :=
        stageAllMarks_cov_succ_odd_le hd ht0 ht_le hs_pos hs_le hk_odd hδ_pos
      obtain ⟨hlim_ne, hlim_cov⟩ := hball_bd_2 hsub_nhds hM_ne
      set M_k : ℝ := ∑ L' ∈ stageLines d hd t s_seq k, ((stageMarks d hd t s_seq k L').card : ℝ)
      have hM_nn : 0 ≤ M_k := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have h8M' : 8 * M_k ≤ (2 * (stageScale d hd t s_seq (k + 1)) ^ (1 - s_seq k)) ^
          (-(1 / ((k : ℝ) + 1))) := by
        have hone_eq : (if 0 < 1 - s_seq k then 1 - s_seq k else 1) = 1 - s_seq k := by
          split_ifs with h <;> [rfl; exact absurd (sub_pos.mpr (hs_lt1 k)) h]
        rw [hone_eq, Nat.cast_sum] at h8M
        exact h8M
      have hδ_lt_2η : (δ : ℝ) ≤ 2 * (stageScale d hd t s_seq (k + 1)) ^ (1 - s_seq k) := by
        have hrB_le : rB ≤ (stageScale d hd t s_seq (k + 1)) ^ (1 - s_seq k) := by
          simpa [rB, optionBRadius_eq] using mul_le_of_le_one_right
            (Real.rpow_nonneg hη'0.le _) hη1
        have hrB_pos : 0 < rB := by dsimp [rB]; rw [optionBRadius_eq]; positivity
        linarith
      have h4M_le : 4 * M_k ≤ (δ : ℝ) ^ (-ε) := by
        have h1 : (2 * (stageScale d hd t s_seq (k + 1)) ^ (1 - s_seq k)) ^
            (-(1 / ((k : ℝ) + 1))) ≤ (δ : ℝ) ^ (-(1 / ((k : ℝ) + 1))) :=
          Real.rpow_le_rpow_of_nonpos hδ_pos hδ_lt_2η (neg_nonpos.mpr (by positivity))
        have h2 : (δ : ℝ) ^ (-(1 / ((k : ℝ) + 1))) ≤ (δ : ℝ) ^ (-ε) :=
          Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (by linarith)
        linarith [hM_nn, h8M'.trans (h1.trans h2)]
      have hrB_div : rB / (δ : ℝ) ≤ (δ : ℝ) ^ (-s_eff) := by
        have hη'_le_δ : stageScale d hd t s_seq (k + 1) ≤ (δ : ℝ) := by linarith
        have hpow : (stageScale d hd t s_seq (k + 1)) ^ (1 - s_seq k) ≤ (δ : ℝ) ^ (1 - s_seq k) :=
          Real.rpow_le_rpow hη'0.le hη'_le_δ (sub_nonneg.mpr (hs_le k))
        have hrB_le : rB ≤ (δ : ℝ) ^ (1 - s_seq k) := by
          have hrB_le1 : rB ≤ (stageScale d hd t s_seq (k + 1)) ^ (1 - s_seq k) := by
            simpa [rB, optionBRadius_eq] using
              mul_le_of_le_one_right (Real.rpow_nonneg hη'0.le _) hη1
          exact hrB_le1.trans hpow
        have hdiv1 : (δ : ℝ) ^ (1 - s_seq k) / (δ : ℝ) = (δ : ℝ) ^ (-s_seq k) := by
          rw [← Real.rpow_sub_one hδ_pos.ne']; congr 1; ring
        have hpow2 : (δ : ℝ) ^ (-s_seq k) ≤ (δ : ℝ) ^ (-s_eff) :=
          Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (neg_le_neg (hs_le_eff k))
        exact ((div_le_div_of_nonneg_right hrB_le hδ_pos.le).trans_eq hdiv1).trans hpow2
      have hmax_rB : max (rB / (δ : ℝ)) 1 = rB / (δ : ℝ) :=
        max_eq_left ((one_le_div hδ_pos).mpr hδ_lt_rB.le)
      have hC_ge : C_ball ≤ C := by
        dsimp [C]
        have h1 : (1 : ℝ) ≤ max (euclidBallCovConst (d - 1) * 400) (20 ^ d) :=
          le_trans (one_le_pow₀ (by norm_num)) (le_max_right _ _)
        exact le_mul_of_one_le_right hC_ball_pos.le h1
      have h4MrB : (4 * M_k) * (rB / (δ : ℝ)) ≤ (δ : ℝ) ^ (-(max s_eff (t / 2) + ε)) := by
        have hrB_nn : 0 ≤ rB / (δ : ℝ) := by dsimp [rB]; rw [optionBRadius_eq]; positivity
        have h1 : (4 * M_k) * (rB / (δ : ℝ)) ≤ (δ : ℝ) ^ (-ε) * (δ : ℝ) ^ (-s_eff) :=
          mul_le_mul h4M_le hrB_div hrB_nn (Real.rpow_nonneg hδ_pos.le _)
        have h2 : (δ : ℝ) ^ (-ε) * (δ : ℝ) ^ (-s_eff) = (δ : ℝ) ^ (-(s_eff + ε)) := by
          rw [← Real.rpow_add hδ_pos, show -ε + -s_eff = -(s_eff + ε) by ring]
        have h3 : (δ : ℝ) ^ (-(s_eff + ε)) ≤ (δ : ℝ) ^ (-(max s_eff (t / 2) + ε)) :=
          Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (by linarith [le_max_left s_eff (t / 2)])
        exact h1.trans (h2 ▸ h3)
      have hlim1 : ((Metric.coveringNumber (Real.toNNReal (δ : ℝ))
          (limitSet d hd t s_seq)).toNat : ℝ) ≤ C_ball * (M_k * (4 * (rB / (δ : ℝ)))) := by
        have h1 := hlim_cov.trans (mul_le_mul_of_nonneg_left hM_cov hC_ball_pos.le)
        rwa [hmax_rB] at h1
      have h2 : C_ball * (M_k * (4 * (rB / (δ : ℝ)))) ≤
          C_ball * (δ : ℝ) ^ (-(max s_eff (t / 2) + ε)) := by
        have hmul := mul_le_mul_of_nonneg_left h4MrB hC_ball_pos.le
        exact (show C_ball * (M_k * (4 * (rB / (δ : ℝ)))) =
          C_ball * ((4 * M_k) * (rB / (δ : ℝ))) by ring).le.trans hmul
      have h3 : C_ball * (δ : ℝ) ^ (-(max s_eff (t / 2) + ε)) ≤
          C * (δ : ℝ) ^ (-(max s_eff (t / 2) + ε)) :=
        mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hδ_pos.le _)
      simpa only [hδ_nn] using
        toENNReal_coveringNumber_le_of_toNat_le hlim_ne ((hlim1.trans h2).trans h3)
    · have hsub_k : limitSet d hd t s_seq ⊆
          ⋃ x ∈ (stageAllMarks d hd t s_seq k : Set (EuclideanSpace ℝ (Fin d))),
            Metric.closedBall x (δ : ℝ) := by
        intro z hz
        rcases mem_iUnion₂.mp (hsub_nhds hz) with ⟨y, hy, hzy⟩
        rw [Finset.mem_coe, mem_stageAllMarks_iff] at hy
        rcases hy with ⟨L', hL', hyL'⟩
        have hL'k : L' ∈ stageLines d hd t s_seq k :=
          (stageLines_succ_odd d hd t s_seq hk_odd) ▸ hL'
        have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le k hL'k
        have h128 := (stageScale_spec hd ht0 ht_le hs_pos hs_le k).2.2.2.2.2.2.1
        have hBM := optionBMarks_spec (hs_pos k) (hs_le k) hη0 hη1 hη'0 h128
          hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
        rw [stageMarks_succ_odd d hd t s_seq hk_odd hL'k] at hyL'
        obtain ⟨x, hx, hdist_yx, _, _⟩ := hBM.2.2.2.1 y hyL'
        refine mem_iUnion₂.mpr
          ⟨x, Finset.mem_coe.mpr ((mem_stageAllMarks_iff ..).mpr ⟨L', hL'k, hx⟩),
            Metric.mem_closedBall.mpr ?_⟩
        have hzy' := Metric.mem_closedBall.mp hzy
        have hyx' : dist y x ≤ (33 / 128 : ℝ) * (δ : ℝ) :=
          hdist_yx.trans (mul_le_mul_of_nonneg_left hrB_le_δ (by norm_num))
        exact (dist_triangle z y x).trans (by linarith)
      obtain ⟨hMk_ne, hMk_card⟩ := coveringNumber_finset_card_le
        (Real.toNNReal ((δ : ℝ) / 2)) (stageAllMarks d hd t s_seq k)
      obtain ⟨hlim_ne, hlim_cov⟩ := coveringNumber_euclidean_closedBall_nhds_le
        (limitSet d hd t s_seq) (stageAllMarks d hd t s_seq k : Set (EuclideanSpace ℝ (Fin d)))
        hδ_pos hδ_pos.le hsub_k hMk_ne
      have hcard_le : ((stageAllMarks d hd t s_seq k).card : ℝ) ≤
          20 ^ d * (δ : ℝ) ^ (-(max s_eff (t / 2) + ε)) := by
        have hk1_le : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk1) (by positivity)
        have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
        have hexp : t / 2 + 1 / (k : ℝ) ≤ (d : ℝ) := by linarith
        have hpow := rpow_neg_le_of_lt_twenty_mul (target := max s_eff (t / 2)) (ε := ε) (M := d)
          hδ_pos hδ_le1 hδ_lt_k (by positivity) hexp (by linarith [le_max_right s_eff (t / 2)])
        exact (stageAllMarks_card_odd_le hd ht0 ht_le hs_pos hs_le hk1 hk_odd).trans hpow
      have hratio3 : ((δ : ℝ) / 2 + (δ : ℝ)) / ((δ : ℝ) / 2) = 3 := by
        field_simp [hδ_pos.ne']; ring
      have hC_ge : C_ball * 20 ^ d ≤ C :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hC_ball_pos.le
      have hlim1 : ((Metric.coveringNumber (Real.toNNReal (δ : ℝ))
          (limitSet d hd t s_seq)).toNat : ℝ) ≤
          C_ball * ((stageAllMarks d hd t s_seq k).card : ℝ) := by
        rw [hratio3] at hlim_cov
        exact hlim_cov.trans (mul_le_mul_of_nonneg_left hMk_card hC_ball_pos.le)
      have h3 : C_ball * ((stageAllMarks d hd t s_seq k).card : ℝ) ≤
          C_ball * (20 ^ d * (δ : ℝ) ^ (-(max s_eff (t / 2) + ε))) :=
        mul_le_mul_of_nonneg_left hcard_le hC_ball_pos.le
      have h4 : C_ball * (20 ^ d * (δ : ℝ) ^ (-(max s_eff (t / 2) + ε))) ≤
          C * (δ : ℝ) ^ (-(max s_eff (t / 2) + ε)) := by
        have hm := mul_le_mul_of_nonneg_right hC_ge
          (Real.rpow_nonneg hδ_pos.le (-(max s_eff (t / 2) + ε)))
        exact (show C_ball * (20 ^ d * (δ : ℝ) ^ (-(max s_eff (t / 2) + ε))) =
          (C_ball * 20 ^ d) * (δ : ℝ) ^ (-(max s_eff (t / 2) + ε)) by ring).le.trans hm
      simpa only [hδ_nn] using
        toENNReal_coveringNumber_le_of_toNat_le hlim_ne ((hlim1.trans h3).trans h4)

end UpperBoxBounds

end

end Papers.arxiv_2409_03678
