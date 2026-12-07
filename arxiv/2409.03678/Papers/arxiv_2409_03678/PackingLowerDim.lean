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

public import Papers.arxiv_2409_03678.PackingCover

/-!
# Packing-Dimension Lower Bounds for Limit Sets (`arXiv:2409.03678v2`, Section 5)

Establishes the open-intersection packing-dimension lower bounds for `limitLines` and
`branchPointSet L` in the alternating Option (A) / Option (B) Cantor-tree construction from
Section 5 of Jonathan M. Fraser, *On variants of the Furstenberg set problem*
(`arXiv:2409.03678v2`).

## Main declarations

- `Papers.arxiv_2409_03678.packingDim_limitLines_ge`: `t ≤ packingDim limitLines`.
- `Papers.arxiv_2409_03678.packingDim_branchPointSet_ge`: `s_eff ≤ packingDim (branchPointSet L)`
  for every `L ∈ limitLines` when `stageScale` uses `stageTargetExp s_eff`.

## Source correspondence

- `main.tex`: Section 5 open-intersection invariance
  (`main.tex:544-545`) and Cantor interval branching lower bound (`main.tex:546-562`) in the
  proof of Theorem 1.4.

## Formalization notes

None.
-/

public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2409_03678

open EuclideanGeometry

noncomputable section

/-- `ENNReal.ofReal t ≤ Metric.packingDim (limitLines d hd t s_seq)`. -/
theorem packingDim_limitLines_ge {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1) :
    ENNReal.ofReal t ≤ Metric.packingDim (limitLines d hd t s_seq) := by
  classical
  obtain ⟨hL_ne, hL_comp⟩ := limitLines_nonempty_and_isCompact hd ht0 ht_le hs_pos hs_le
  refine Metric.le_packingDim_of_isCompact_of_forall_ball hL_comp hL_ne fun L₀ hL₀ r hr ↦ ?_
  refine Metric.le_upperBoxDim_of_frequently_separated fun ε hε ↦ ?_
  have htend := tendsto_stageScale_zero hd ht0 ht_le hs_pos hs_le
  obtain ⟨k₁, hk₁⟩ := (htend.eventually (gt_mem_nhds (half_pos hr))).exists_forall_of_atTop
  let k₀ : ℕ := max k₁ ⌈1 / ε⌉₊
  have hk₀_eps : 1 / ((k₀ : ℝ) + 2) ≤ ε := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / ε⌉₊ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast le_max_right k₁ ⌈1 / ε⌉₊
    have h3 : 1 / ε < (k₀ : ℝ) + 2 := by linarith
    exact ((one_div_lt hε (by positivity)).mp h3).le
  let cA : ℝ := 1 / (576 * Real.sqrt (max ((d - 1 : ℕ) : ℝ) 1)) ^ (2 * (d - 1))
  let c : ℝ := cA * (4 : ℝ) ^ (-t)
  have hcA_pos : 0 < cA := by dsimp [cA]; positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let kOf : ℕ → ℕ := fun m ↦ 2 * (k₀ + m)
  let δ : ℕ → ℝ≥0 := fun m ↦ Real.toNNReal (stageScale d hd t s_seq (kOf m + 1) / 4)
  have hlift : ∀ m : ℕ, ∀ L'' ∈ optionALines hd t (stageScale d hd t s_seq (kOf m))
      (stageScale d hd t s_seq (kOf m + 1)) (stageBranch d hd t s_seq L₀ (kOf m)),
      ∃ L ∈ limitLines d hd t s_seq,
        dist L L'' ≤ stageScale d hd t s_seq (kOf m + 1) / 4 := fun m L'' hL'' ↦ by
    have hbr := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL₀ (kOf m)).1
    have hmem := (mem_stageLines_succ_even_iff d hd t s_seq (k := kOf m) ⟨k₀ + m, by
      dsimp [kOf]; ring⟩).mpr ⟨_, hbr, hL''⟩
    obtain ⟨L, hL_lim, _, hdist⟩ :=
      exists_limitLine_of_mem_stageLines hd ht0 ht_le hs_pos hs_le (kOf m + 1) hmem
    exact ⟨L, hL_lim, hdist⟩
  let φ : ℕ → AffineGrassmannian d 1 → AffineGrassmannian d 1 := fun m L'' ↦
    if h : L'' ∈ optionALines hd t (stageScale d hd t s_seq (kOf m))
        (stageScale d hd t s_seq (kOf m + 1)) (stageBranch d hd t s_seq L₀ (kOf m)) then
      (hlift m L'' h).choose
    else L₀
  let S : ℕ → Finset (AffineGrassmannian d 1) := fun m ↦
    (optionALines hd t (stageScale d hd t s_seq (kOf m))
      (stageScale d hd t s_seq (kOf m + 1)) (stageBranch d hd t s_seq L₀ (kOf m))).image (φ m)
  have hδ0 : ∀ m : ℕ, 0 < δ m := fun m ↦
    Real.toNNReal_pos.mpr (by
      exact div_pos (stageScale_spec hd ht0 ht_le hs_pos hs_le (kOf m)).2.2.1 (by norm_num))
  have hδ_coe : ∀ m : ℕ, (δ m : ℝ) = stageScale d hd t s_seq (kOf m + 1) / 4 := fun m ↦
    Real.coe_toNNReal _ (by
      exact (div_pos (stageScale_spec hd ht0 ht_le hs_pos hs_le (kOf m)).2.2.1
        (by norm_num)).le)
  have htend_δ : Tendsto (fun m ↦ (δ m : ℝ)) atTop (𝓝 0) := by
    simp_rw [hδ_coe]
    have hidx : Tendsto (fun m : ℕ ↦ kOf m + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by dsimp [kOf]; omega⟩
    simpa using ((htend.comp hidx).div_const 4)
  refine ⟨c, hc_pos, δ, S, hδ0, htend_δ, ?_, ?_, ?_⟩
  · intro m L hL
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hL) with ⟨L'', hL'', rfl⟩
    obtain ⟨hL_lim, hdist_LL''⟩ := by
      simpa only [φ, hL'', ↓reduceDIte] using (hlift m L'' hL'').choose_spec
    have hk₀_le : k₁ ≤ k₀ := le_max_left k₁ ⌈1 / ε⌉₊
    have hk_ge : k₁ ≤ kOf m := hk₀_le.trans (by dsimp [kOf]; omega)
    have hη_lt : stageScale d hd t s_seq (kOf m) < r / 2 := hk₁ (kOf m) hk_ge
    obtain ⟨hη0, hη1, hη'0, hη'half, h64, h576, _, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (kOf m)
    have hbr := stageBranch_spec hd ht0 ht_le hs_pos hs_le hL₀ (kOf m)
    have hbase := (stageLines_spec hd ht0 ht_le hs_pos hs_le (kOf m)).2.2 _ hbr.1
    have hAL := optionALines_spec hd ht0 ht_le hη0 hη1 hη'0 h576 hbase
    have hd_sub1_pos : (0 : ℝ) < 2 * ((d - 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
      linarith
    have hrA_le : optionARadius d t (stageScale d hd t s_seq (kOf m))
        (stageScale d hd t s_seq (kOf m + 1)) ≤ stageScale d hd t s_seq (kOf m) := by
      have hexp : 0 ≤ 1 - t / (2 * ((d - 1 : ℕ) : ℝ)) := by
        rw [sub_nonneg, div_le_one hd_sub1_pos]; exact ht_le
      simpa [optionARadius_eq] using
        mul_le_of_le_one_left hη0.le (Real.rpow_le_one hη'0.le (by linarith) hexp)
    have hdist_L''Lk : dist L'' (stageBranch d hd t s_seq L₀ (kOf m)) ≤
        stageScale d hd t s_seq (kOf m) / 8 := (hAL.2.1 L'' hL'').trans (by linarith)
    have hdist_LkL₀ : dist (stageBranch d hd t s_seq L₀ (kOf m)) L₀ ≤
        stageScale d hd t s_seq (kOf m) / 4 := by
      rw [dist_comm]; exact hbr.2.1
    have htri : dist ((hlift m L'' hL'').choose) L₀ ≤
        dist ((hlift m L'' hL'').choose) L'' +
          dist L'' (stageBranch d hd t s_seq L₀ (kOf m)) +
          dist (stageBranch d hd t s_seq L₀ (kOf m)) L₀ := by
      linarith [dist_triangle (hlift m L'' hL'').choose L'' L₀,
        dist_triangle L'' (stageBranch d hd t s_seq L₀ (kOf m)) L₀]
    refine ⟨?_, Metric.mem_ball.mpr ?_⟩
    · simpa only [φ, hL'', ↓reduceDIte] using hL_lim
    · simp only [φ, hL'', ↓reduceDIte]; linarith
  · intro m L₁ hL₁ L₂ hL₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hL₁) with ⟨L''₁, hL''₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hL₂) with ⟨L''₂, hL''₂, rfl⟩
    have hne'' : L''₁ ≠ L''₂ := fun heq ↦ hne (congrArg (φ m) heq)
    obtain ⟨hη0, hη1, hη'0, _, _, h576, _, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (kOf m)
    have hbr := stageBranch_spec hd ht0 ht_le hs_pos hs_le hL₀ (kOf m)
    have hbase := (stageLines_spec hd ht0 ht_le hs_pos hs_le (kOf m)).2.2 _ hbr.1
    have hAL := optionALines_spec hd ht0 ht_le hη0 hη1 hη'0 h576 hbase
    have hs_sep := hAL.2.2.1 (Finset.mem_coe.mpr hL''₁) (Finset.mem_coe.mpr hL''₂) hne''
    change (Real.toNNReal (stageScale d hd t s_seq (kOf m + 1)) : ℝ≥0∞) < edist L''₁ L''₂ at hs_sep
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hη'0.le] at hs_sep
    have hgt : stageScale d hd t s_seq (kOf m + 1) < dist L''₁ L''₂ :=
      (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne'')).mp hs_sep
    have hd₁ : dist (φ m L''₁) L''₁ ≤ stageScale d hd t s_seq (kOf m + 1) / 4 := by
      simpa only [φ, hL''₁, ↓reduceDIte] using (hlift m L''₁ hL''₁).choose_spec.2
    have hd₂ : dist (φ m L''₂) L''₂ ≤ stageScale d hd t s_seq (kOf m + 1) / 4 := by
      simpa only [φ, hL''₂, ↓reduceDIte] using (hlift m L''₂ hL''₂).choose_spec.2
    have htri : dist L''₁ L''₂ ≤ dist L''₁ (φ m L''₁) + dist (φ m L''₁) (φ m L''₂) +
        dist (φ m L''₂) L''₂ := by
      linarith [dist_triangle L''₁ (φ m L''₁) L''₂,
        dist_triangle (φ m L''₁) (φ m L''₂) L''₂]
    have hgt_φ : ((2 * δ m : ℝ≥0) : ℝ) < dist (φ m L''₁) (φ m L''₂) := by
      have h2δ : ((2 * δ m : ℝ≥0) : ℝ) = stageScale d hd t s_seq (kOf m + 1) / 2 := by
        rw [NNReal.coe_mul, NNReal.coe_ofNat, hδ_coe]; ring
      rw [dist_comm L''₁ (φ m L''₁)] at htri
      rw [h2δ]; linarith
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hgt_φ)).mpr hgt_φ
  · intro m
    obtain ⟨hη0, hη1, hη'0, hη'half, _, h576, _, _, _, _, hpow⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (kOf m)
    have hbr := stageBranch_spec hd ht0 ht_le hs_pos hs_le hL₀ (kOf m)
    have hbase := (stageLines_spec hd ht0 ht_le hs_pos hs_le (kOf m)).2.2 _ hbr.1
    have hAL := optionALines_spec hd ht0 ht_le hη0 hη1 hη'0 h576 hbase
    let C := optionALines hd t (stageScale d hd t s_seq (kOf m))
      (stageScale d hd t s_seq (kOf m + 1)) (stageBranch d hd t s_seq L₀ (kOf m))
    have hinj : Set.InjOn (φ m) (C : Set (AffineGrassmannian d 1)) := fun L''₁ h₁ L''₂ h₂ heq ↦ by
      by_contra hne''
      have hs_sep := hAL.2.2.1 h₁ h₂ hne''
      change (Real.toNNReal (stageScale d hd t s_seq (kOf m + 1)) : ℝ≥0∞) <
        edist L''₁ L''₂ at hs_sep
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hη'0.le] at hs_sep
      have hgt : stageScale d hd t s_seq (kOf m + 1) < dist L''₁ L''₂ :=
        (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne'')).mp hs_sep
      have hd₁ : dist (φ m L''₁) L''₁ ≤ stageScale d hd t s_seq (kOf m + 1) / 4 := by
        simpa only [φ, C, Finset.mem_coe.mp h₁, ↓reduceDIte] using
          (hlift m L''₁ (Finset.mem_coe.mp h₁)).choose_spec.2
      have hd₂ : dist (φ m L''₂) L''₂ ≤ stageScale d hd t s_seq (kOf m + 1) / 4 := by
        simpa only [φ, C, Finset.mem_coe.mp h₂, ↓reduceDIte] using
          (hlift m L''₂ (Finset.mem_coe.mp h₂)).choose_spec.2
      have htri : dist L''₁ L''₂ ≤ dist L''₁ (φ m L''₁) + dist (φ m L''₂) L''₂ := by
        simpa [heq] using dist_triangle L''₁ (φ m L''₁) L''₂
      rw [dist_comm L''₁ (φ m L''₁)] at htri
      linarith
    have hcard_eq : ((S m).card : ℝ) = (C.card : ℝ) := by
      dsimp [S]; rw [Finset.card_image_of_injOn hinj]
    have hk_den : (0 : ℝ) < (kOf m : ℝ) + 2 := by positivity
    have hη_ge : (stageScale d hd t s_seq (kOf m + 1)) ^ (1 / ((kOf m : ℝ) + 2)) ≤
        (stageScale d hd t s_seq (kOf m)) ^ (2 * (d - 1)) := by
      have h1 : (stageScale d hd t s_seq (kOf m + 1)) ^ (1 / ((kOf m : ℝ) + 2)) ≤
          ((stageScale d hd t s_seq (kOf m)) ^
            (2 * ((d - 1 : ℕ) : ℝ) * ((kOf m : ℝ) + 2))) ^ (1 / ((kOf m : ℝ) + 2)) :=
        Real.rpow_le_rpow hη'0.le hpow (by positivity)
      have h2 : ((stageScale d hd t s_seq (kOf m)) ^
            (2 * ((d - 1 : ℕ) : ℝ) * ((kOf m : ℝ) + 2))) ^ (1 / ((kOf m : ℝ) + 2)) =
          (stageScale d hd t s_seq (kOf m)) ^ (2 * (d - 1)) := by
        rw [← Real.rpow_mul hη0.le, mul_assoc, mul_one_div_cancel hk_den.ne', mul_one,
          ← Real.rpow_natCast (stageScale d hd t s_seq (kOf m))]
        congr 1; push_cast; ring
      exact h1.trans_eq h2
    have hpow_comb : (stageScale d hd t s_seq (kOf m + 1)) ^ (-t) *
          (stageScale d hd t s_seq (kOf m)) ^ (2 * (d - 1)) ≥
        (stageScale d hd t s_seq (kOf m + 1)) ^ (-(t - 1 / ((kOf m : ℝ) + 2))) := by
      have hmul := mul_le_mul_of_nonneg_left hη_ge (Real.rpow_nonneg hη'0.le (-t))
      rwa [← Real.rpow_add hη'0, show -t + 1 / ((kOf m : ℝ) + 2) =
        -(t - 1 / ((kOf m : ℝ) + 2)) by ring] at hmul
    have hδ_pos : (0 : ℝ) < δ m := NNReal.coe_pos.mpr (hδ0 m)
    have hδ_le1 : (δ m : ℝ) ≤ 1 := by rw [hδ_coe]; linarith
    have hη'_eq : stageScale d hd t s_seq (kOf m + 1) = 4 * (δ m : ℝ) := by
      rw [hδ_coe]; ring
    have hk_inv_pos : (0 : ℝ) < 1 / ((kOf m : ℝ) + 2) := by positivity
    have h4_le : (4 : ℝ) ^ (-t) ≤ (4 : ℝ) ^ (-(t - 1 / ((kOf m : ℝ) + 2))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hk_eps : 1 / ((kOf m : ℝ) + 2) ≤ ε := by
      have hk_ge : (k₀ : ℝ) + 2 ≤ (kOf m : ℝ) + 2 := by
        exact_mod_cast (by dsimp [kOf]; omega : k₀ + 2 ≤ kOf m + 2)
      exact ((one_div_le_one_div (by positivity) (by positivity)).mpr hk_ge).trans hk₀_eps
    have hδ_le : (δ m : ℝ) ^ (-(t - ε)) ≤ (δ m : ℝ) ^ (-(t - 1 / ((kOf m : ℝ) + 2))) :=
      Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (by linarith)
    calc c * (δ m : ℝ) ^ (-(t - ε))
      _ = cA * ((4 : ℝ) ^ (-t) * (δ m : ℝ) ^ (-(t - ε))) := by dsimp [c]; ring
      _ ≤ cA * ((4 : ℝ) ^ (-(t - 1 / ((kOf m : ℝ) + 2))) *
            (δ m : ℝ) ^ (-(t - 1 / ((kOf m : ℝ) + 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h4_le hδ_le (by positivity) (by positivity))
            hcA_pos.le
      _ = cA * (stageScale d hd t s_seq (kOf m + 1)) ^ (-(t - 1 / ((kOf m : ℝ) + 2))) := by
          rw [hη'_eq, Real.mul_rpow (by norm_num) hδ_pos.le]
      _ ≤ cA * ((stageScale d hd t s_seq (kOf m + 1)) ^ (-t) *
            (stageScale d hd t s_seq (kOf m)) ^ (2 * (d - 1))) :=
          mul_le_mul_of_nonneg_left hpow_comb hcA_pos.le
      _ = cA * (stageScale d hd t s_seq (kOf m + 1)) ^ (-t) *
            (stageScale d hd t s_seq (kOf m)) ^ (2 * (d - 1)) := by ring
      _ ≤ (C.card : ℝ) := hAL.2.2.2.1
      _ = ((S m).card : ℝ) := hcard_eq.symm

/-- `ENNReal.ofReal s_eff ≤ Metric.packingDim (branchPointSet d hd t (stageTargetExp s_eff) L)`
for every `L ∈ limitLines d hd t (stageTargetExp s_eff)`. -/
theorem packingDim_branchPointSet_ge {d : ℕ} (hd : 2 ≤ d) {s_eff t : ℝ}
    (hs0 : 0 < s_eff) (hs1 : s_eff ≤ 1)
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {L : AffineGrassmannian d 1} (hL : L ∈ limitLines d hd t (stageTargetExp s_eff)) :
    ENNReal.ofReal s_eff ≤ Metric.packingDim (branchPointSet d hd t (stageTargetExp s_eff) L) := by
  classical
  let s_seq := stageTargetExp s_eff
  have hs_pos : ∀ k, 0 < s_seq k := stageTargetExp_pos hs0
  have hs_le : ∀ k, s_seq k ≤ 1 := fun k ↦ (stageTargetExp_lt_one s_eff k).le
  have h_ne := branchPointSet_nonempty hd ht0 ht_le hs_pos hs_le hL
  have h_comp := isCompact_branchPointSet d hd t s_seq L
  refine Metric.le_packingDim_of_isCompact_of_forall_ball h_comp h_ne fun x₀ hx₀ r hr ↦ ?_
  refine Metric.le_upperBoxDim_of_frequently_separated fun ε hε ↦ ?_
  have htend_η := tendsto_stageScale_zero hd ht0 ht_le hs_pos hs_le
  have htend_s := tendsto_stageTargetExp hs1
  obtain ⟨k₁, hk₁⟩ :=
    (htend_η.eventually (gt_mem_nhds (show 0 < r / 4 by positivity))).exists_forall_of_atTop
  obtain ⟨k₂, hk₂⟩ :=
    (htend_s.eventually (lt_mem_nhds
      (show s_eff - ε / 2 < s_eff by linarith))).exists_forall_of_atTop
  let k₀ : ℕ := max k₁ (max k₂ ⌈2 / ε⌉₊)
  have hk₀_eps : 1 / ((k₀ : ℝ) + 2) ≤ ε / 2 := by
    have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 / ε⌉₊ : ℝ) ≤ (k₀ : ℝ) := by
      exact_mod_cast (le_max_right k₂ _).trans (le_max_right k₁ _)
    have h3 : 1 / (ε / 2) < (k₀ : ℝ) + 2 := by rw [one_div_div]; linarith
    exact ((one_div_lt (half_pos hε) (by positivity)).mp h3).le
  let c : ℝ := 1 / 96
  have hc_pos : 0 < c := by norm_num
  let kOf : ℕ → ℕ := fun m ↦ 2 * (k₀ + m) + 1
  let y₀ : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦
    (exists_mem_stageMarks_near_mem_branchPointSet d hd t s_seq hx₀ (kOf m)).choose
  have hy₀_spec : ∀ m, y₀ m ∈ stageMarks d hd t s_seq (kOf m) (stageBranch d hd t s_seq L (kOf m)) ∧
      dist x₀ (y₀ m) ≤ 3 * stageScale d hd t s_seq (kOf m) := fun m ↦
    (exists_mem_stageMarks_near_mem_branchPointSet d hd t s_seq hx₀ (kOf m)).choose_spec
  let B : ℕ → Finset (EuclideanSpace ℝ (Fin d)) := fun m ↦
    optionBMarksForPoint (s_seq (kOf m)) (stageScale d hd t s_seq (kOf m))
      (stageScale d hd t s_seq (kOf m + 1)) (stageBranch d hd t s_seq L (kOf m)) (y₀ m)
  have hB_mem_next : ∀ m, ∀ z ∈ B m,
      z ∈ stageMarks d hd t s_seq (kOf m + 1) (stageBranch d hd t s_seq L (kOf m + 1)) := by
    intro m z hz
    have hodd : Odd (kOf m) := ⟨k₀ + m, rfl⟩
    have hbr_mem := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL (kOf m)).1
    have hbr_eq := stageBranch_succ_odd hd ht0 ht_le hs_pos hs_le hL hodd
    rw [hbr_eq, stageMarks_succ_odd d hd t s_seq hodd hbr_mem]
    exact optionBMarksForPoint_subset_optionBMarks _ _ _ _ (hy₀_spec m).1 hz
  have hlift : ∀ m : ℕ, ∀ z ∈ B m, ∃ x ∈ branchPointSet d hd t s_seq L,
      dist x z ≤ 3 * stageScale d hd t s_seq (kOf m + 1) := fun m z hz ↦
    exists_mem_branchPointSet_of_mem_stageMarks hd ht0 ht_le hs_pos hs_le hL (kOf m + 1)
      (hB_mem_next m z hz)
  let ψ : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun m z ↦
    if h : z ∈ B m then (hlift m z h).choose else x₀
  let S : ℕ → Finset (EuclideanSpace ℝ (Fin d)) := fun m ↦ (B m).image (ψ m)
  let δ : ℕ → ℝ≥0 := fun m ↦ Real.toNNReal (3 * stageScale d hd t s_seq (kOf m + 1))
  have hδ0 : ∀ m : ℕ, 0 < δ m := fun m ↦
    Real.toNNReal_pos.mpr
      (mul_pos (by norm_num) (stageScale_spec hd ht0 ht_le hs_pos hs_le (kOf m)).2.2.1)
  have hδ_coe : ∀ m : ℕ, (δ m : ℝ) = 3 * stageScale d hd t s_seq (kOf m + 1) := fun m ↦
    Real.coe_toNNReal _
      (mul_pos (by norm_num) (stageScale_spec hd ht0 ht_le hs_pos hs_le (kOf m)).2.2.1).le
  have htend_δ : Tendsto (fun m ↦ (δ m : ℝ)) atTop (𝓝 0) := by
    simp_rw [hδ_coe]
    have hidx : Tendsto (fun m : ℕ ↦ kOf m + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by dsimp [kOf]; omega⟩
    simpa using ((htend_η.comp hidx).const_mul 3)
  refine ⟨c, hc_pos, δ, S, hδ0, htend_δ, ?_, ?_, ?_⟩
  · intro m x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨z, hz, rfl⟩
    obtain ⟨hx_br, hdist_xz⟩ := by
      simpa only [ψ, hz, ↓reduceDIte] using (hlift m z hz).choose_spec
    have hk₀_le : k₁ ≤ k₀ := le_max_left k₁ (max k₂ ⌈2 / ε⌉₊)
    have hk_ge : k₁ ≤ kOf m := hk₀_le.trans (by dsimp [kOf]; omega)
    have hη_lt : stageScale d hd t s_seq (kOf m) < r / 4 := hk₁ (kOf m) hk_ge
    obtain ⟨hη0, hη1, hη'0, _, h64, _, h128, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (kOf m)
    have hbr := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL (kOf m)).1
    have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le (kOf m) hbr
    have hBM := optionBMarksForPoint_spec (hs_pos (kOf m)) (hs_le (kOf m)) hη0 hη1 hη'0 h128
      (hM.2.1 _ (hy₀_spec m).1) (hM.2.2.2 _ (hy₀_spec m).1)
    have hdist_zy₀ : dist z (y₀ m) ≤ stageScale d hd t s_seq (kOf m) / 3 := by
      have h1 := hBM.2.2.2.1 z hz
      exact h1.1.trans (h1.2.1.trans h1.2.2)
    have hdist_y₀x₀ : dist (y₀ m) x₀ ≤ 3 * stageScale d hd t s_seq (kOf m) := by
      rw [dist_comm]; exact (hy₀_spec m).2
    have htri : dist ((hlift m z hz).choose) x₀ ≤
        dist ((hlift m z hz).choose) z + dist z (y₀ m) + dist (y₀ m) x₀ := by
      linarith [dist_triangle (hlift m z hz).choose z x₀, dist_triangle z (y₀ m) x₀]
    refine ⟨?_, Metric.mem_ball.mpr ?_⟩
    · simpa only [ψ, hz, ↓reduceDIte] using hx_br
    · simp only [ψ, hz, ↓reduceDIte]; linarith
  · intro m x₁ hx₁ x₂ hx₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₁) with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₂) with ⟨z₂, hz₂, rfl⟩
    have hne_z : z₁ ≠ z₂ := fun heq ↦ hne (congrArg (ψ m) heq)
    obtain ⟨hη0, hη1, hη'0, _, _, _, h128, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (kOf m)
    have hbr := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL (kOf m)).1
    have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le (kOf m) hbr
    have hBM := optionBMarksForPoint_spec (hs_pos (kOf m)) (hs_le (kOf m)) hη0 hη1 hη'0 h128
      (hM.2.1 _ (hy₀_spec m).1) (hM.2.2.2 _ (hy₀_spec m).1)
    have hs_sep := hBM.2.2.2.2.2.2.1 (Finset.mem_coe.mpr hz₁) (Finset.mem_coe.mpr hz₂) hne_z
    change (Real.toNNReal (12 * stageScale d hd t s_seq (kOf m + 1)) : ℝ≥0∞) <
      edist z₁ z₂ at hs_sep
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (by positivity)] at hs_sep
    have hgt : 12 * stageScale d hd t s_seq (kOf m + 1) < dist z₁ z₂ :=
      (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne_z)).mp hs_sep
    have hd₁ : dist (ψ m z₁) z₁ ≤ 3 * stageScale d hd t s_seq (kOf m + 1) := by
      simpa only [ψ, hz₁, ↓reduceDIte] using (hlift m z₁ hz₁).choose_spec.2
    have hd₂ : dist (ψ m z₂) z₂ ≤ 3 * stageScale d hd t s_seq (kOf m + 1) := by
      simpa only [ψ, hz₂, ↓reduceDIte] using (hlift m z₂ hz₂).choose_spec.2
    have htri : dist z₁ z₂ ≤ dist z₁ (ψ m z₁) + dist (ψ m z₁) (ψ m z₂) + dist (ψ m z₂) z₂ := by
      linarith [dist_triangle z₁ (ψ m z₁) z₂, dist_triangle (ψ m z₁) (ψ m z₂) z₂]
    have hgt_ψ : ((2 * δ m : ℝ≥0) : ℝ) < dist (ψ m z₁) (ψ m z₂) := by
      have h2δ : ((2 * δ m : ℝ≥0) : ℝ) = 6 * stageScale d hd t s_seq (kOf m + 1) := by
        rw [NNReal.coe_mul, NNReal.coe_ofNat, hδ_coe]; ring
      rw [dist_comm z₁ (ψ m z₁)] at htri
      rw [h2δ]; linarith
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hgt_ψ)).mpr hgt_ψ
  · intro m
    obtain ⟨hη0, hη1, hη'0, _, h64, _, h128, _, _, _, hpow⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (kOf m)
    have hbr := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL (kOf m)).1
    have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le (kOf m) hbr
    have hBM := optionBMarksForPoint_spec (hs_pos (kOf m)) (hs_le (kOf m)) hη0 hη1 hη'0 h128
      (hM.2.1 _ (hy₀_spec m).1) (hM.2.2.2 _ (hy₀_spec m).1)
    have hinj : Set.InjOn (ψ m) (B m : Set (EuclideanSpace ℝ (Fin d))) := fun z₁ h₁ z₂ h₂ heq ↦ by
      by_contra hne_z
      have hs_sep := hBM.2.2.2.2.2.2.1 h₁ h₂ hne_z
      change (Real.toNNReal (12 * stageScale d hd t s_seq (kOf m + 1)) : ℝ≥0∞) <
        edist z₁ z₂ at hs_sep
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ (by positivity)] at hs_sep
      have hgt : 12 * stageScale d hd t s_seq (kOf m + 1) < dist z₁ z₂ :=
        (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne_z)).mp hs_sep
      have hd₁ : dist (ψ m z₁) z₁ ≤ 3 * stageScale d hd t s_seq (kOf m + 1) := by
        simpa only [ψ, Finset.mem_coe.mp h₁, ↓reduceDIte] using
          (hlift m z₁ (Finset.mem_coe.mp h₁)).choose_spec.2
      have hd₂ : dist (ψ m z₂) z₂ ≤ 3 * stageScale d hd t s_seq (kOf m + 1) := by
        simpa only [ψ, Finset.mem_coe.mp h₂, ↓reduceDIte] using
          (hlift m z₂ (Finset.mem_coe.mp h₂)).choose_spec.2
      have htri : dist z₁ z₂ ≤ dist z₁ (ψ m z₁) + dist (ψ m z₂) z₂ := by
        simpa [heq] using dist_triangle z₁ (ψ m z₁) z₂
      rw [dist_comm z₁ (ψ m z₁)] at htri
      linarith
    have hcard_eq : ((S m).card : ℝ) = ((B m).card : ℝ) := by
      dsimp [S]; rw [Finset.card_image_of_injOn hinj]
    have hk_den : (0 : ℝ) < (kOf m : ℝ) + 2 := by positivity
    have hη_ge : (stageScale d hd t s_seq (kOf m + 1)) ^ (1 / ((kOf m : ℝ) + 2)) ≤
        stageScale d hd t s_seq (kOf m) := by
      have hd2_ge : (2 : ℝ) ≤ 2 * ((d - 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
        linarith
      have hexp_le : (kOf m : ℝ) + 2 ≤ 2 * ((d - 1 : ℕ) : ℝ) * ((kOf m : ℝ) + 2) :=
        le_mul_of_one_le_left hk_den.le (by linarith)
      have hpow_le : (stageScale d hd t s_seq (kOf m + 1)) ≤
          (stageScale d hd t s_seq (kOf m)) ^ ((kOf m : ℝ) + 2) :=
        hpow.trans (Real.rpow_le_rpow_of_exponent_ge hη0 hη1 hexp_le)
      have h1 : (stageScale d hd t s_seq (kOf m + 1)) ^ (1 / ((kOf m : ℝ) + 2)) ≤
          ((stageScale d hd t s_seq (kOf m)) ^ ((kOf m : ℝ) + 2)) ^ (1 / ((kOf m : ℝ) + 2)) :=
        Real.rpow_le_rpow hη'0.le hpow_le (by positivity)
      have h2 : ((stageScale d hd t s_seq (kOf m)) ^ ((kOf m : ℝ) + 2)) ^
            (1 / ((kOf m : ℝ) + 2)) = stageScale d hd t s_seq (kOf m) := by
        rw [← Real.rpow_mul hη0.le, mul_one_div_cancel hk_den.ne', Real.rpow_one]
      exact h1.trans_eq h2
    let e : ℝ := s_seq (kOf m) - 1 / ((kOf m : ℝ) + 2)
    have hpow_comb : (stageScale d hd t s_seq (kOf m + 1)) ^ (-e) ≤
        (stageScale d hd t s_seq (kOf m + 1)) ^ (-s_seq (kOf m)) *
          stageScale d hd t s_seq (kOf m) := by
      have hmul := mul_le_mul_of_nonneg_left hη_ge (Real.rpow_nonneg hη'0.le (-s_seq (kOf m)))
      rwa [← Real.rpow_add hη'0, show -s_seq (kOf m) + 1 / ((kOf m : ℝ) + 2) = -e by ring] at hmul
    have hδ_pos : (0 : ℝ) < δ m := NNReal.coe_pos.mpr (hδ0 m)
    have hδ_le1 : (δ m : ℝ) ≤ 1 := by rw [hδ_coe]; linarith
    have hη'_eq : stageScale d hd t s_seq (kOf m + 1) = (δ m : ℝ) / 3 := by
      rw [hδ_coe]; ring
    have he_ge_neg1 : (-1 : ℝ) ≤ e := by
      have h1 : 1 / ((kOf m : ℝ) + 2) ≤ 1 := by
        rw [div_le_one hk_den]; linarith [Nat.cast_nonneg (α := ℝ) (kOf m)]
      dsimp [e]; linarith [hs_pos (kOf m)]
    have h3_le : (1 / 3 : ℝ) ≤ (3 : ℝ) ^ e := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he_ge_neg1
      rw [Real.rpow_neg_one] at h1
      linarith
    have hk₀2_le : k₂ ≤ k₀ := (le_max_left k₂ ⌈2 / ε⌉₊).trans (le_max_right k₁ _)
    have hk2_ge : k₂ ≤ kOf m := hk₀2_le.trans (by dsimp [kOf]; omega)
    have hs_ge : s_eff - ε / 2 ≤ s_seq (kOf m) := (hk₂ (kOf m) hk2_ge).le
    have hk_eps : 1 / ((kOf m : ℝ) + 2) ≤ ε / 2 := by
      have hk_ge : (k₀ : ℝ) + 2 ≤ (kOf m : ℝ) + 2 := by
        exact_mod_cast (by dsimp [kOf]; omega : k₀ + 2 ≤ kOf m + 2)
      exact ((one_div_le_one_div (by positivity) (by positivity)).mpr hk_ge).trans hk₀_eps
    have he_ge : s_eff - ε ≤ e := by dsimp [e]; linarith
    have hδ_le : (δ m : ℝ) ^ (-(s_eff - ε)) ≤ (δ m : ℝ) ^ (-e) :=
      Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (by linarith)
    calc c * (δ m : ℝ) ^ (-(s_eff - ε))
      _ = (1 / 32 : ℝ) * ((1 / 3 : ℝ) * (δ m : ℝ) ^ (-(s_eff - ε))) := by dsimp [c]; ring
      _ ≤ (1 / 32 : ℝ) * ((3 : ℝ) ^ e * (δ m : ℝ) ^ (-e)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h3_le hδ_le (by positivity) (by positivity))
            (by norm_num)
      _ = (1 / 32 : ℝ) * (stageScale d hd t s_seq (kOf m + 1)) ^ (-e) := by
          conv_rhs =>
            arg 2
            rw [hη'_eq, Real.div_rpow hδ_pos.le (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), neg_neg, mul_comm]
      _ ≤ (1 / 32 : ℝ) * ((stageScale d hd t s_seq (kOf m + 1)) ^ (-s_seq (kOf m)) *
            stageScale d hd t s_seq (kOf m)) :=
          mul_le_mul_of_nonneg_left hpow_comb (by norm_num)
      _ = (1 / 32 : ℝ) * (stageScale d hd t s_seq (kOf m + 1)) ^ (-s_seq (kOf m)) *
            stageScale d hd t s_seq (kOf m) := by ring
      _ ≤ ((B m).card : ℝ) := hBM.2.2.2.2.2.2.2.1
      _ = ((S m).card : ℝ) := hcard_eq.symm

end

end Papers.arxiv_2409_03678
