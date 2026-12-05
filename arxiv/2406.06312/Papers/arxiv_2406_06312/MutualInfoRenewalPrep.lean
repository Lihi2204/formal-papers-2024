module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.MutualInfoKernel

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Truncated 3-Counter Iterates and Clock Absorption Renewal Helpers

Supporting renewal lemmas for `miEstMachine`: defines the triple clamping map `clampTriple` and
the `s`-step truncated 3-counter distribution `miWinTruncIter`, proves the 1-step Markov recurrence
`miWinTruncIter_succ`, and proves the Morris clock absorption identity
`clkAlive_exit_eq_clockTimeDist'`.

## Main declarations

- **Truncated 3-counter iterates**: `clampTriple`, `clampTriple_eq_of_pos_lt`, `miWinTruncIter`,
  `miWinTruncIter_zero`, `miWinTruncIter_succ`.
- **Clock absorption renewal**: `clockTimeDist_succ_toReal'`,
  `clkInitVec_vecMul_clkStayKernel_pow'`, `clkAlive_exit_eq_clockTimeDist'`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Truncated Coupled 3-Counter Iterates -/

section TruncatedThreeCounterIter

/-- Clamping map from `ℕ × ℕ × ℕ` to `Fin (2 * M) × Fin (2 * M) × Fin (2 * M)` mapping each
coordinate via `clampCnt M`. -/
def clampTriple (M : ℕ) [NeZero M] (k : ℕ × ℕ × ℕ) :
    Fin (2 * M) × Fin (2 * M) × Fin (2 * M) :=
  (clampCnt M k.1, clampCnt M k.2.1, clampCnt M k.2.2)

lemma clampTriple_def (M : ℕ) [NeZero M] (k : ℕ × ℕ × ℕ) :
    clampTriple M k = (clampCnt M k.1, clampCnt M k.2.1, clampCnt M k.2.2) := by
  rfl

lemma clampTriple_eq_of_pos_lt {M : ℕ} [NeZero M] {j : ℕ × ℕ × ℕ}
    (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M))
    (hk1 : 1 ≤ k.1.val) (hk2 : 1 ≤ k.2.1.val) (hk3 : 1 ≤ k.2.2.val) :
    clampTriple M j = k ↔ j = (k.1.val, k.2.1.val, k.2.2.val) := by
  rw [clampTriple_def, Prod.ext_iff, Prod.ext_iff, Prod.ext_iff, Prod.ext_iff]
  rw [clampCnt_eq_of_pos_lt k.1 hk1, clampCnt_eq_of_pos_lt k.2.1 hk2,
    clampCnt_eq_of_pos_lt k.2.2 hk3]

/-- `s`-step truncated coupled 3-counter distribution starting at `(1, 1, 1)` given `xy`. -/
def miWinTruncIter {n m : ℕ} (M : ℕ) [NeZero M] (p : PMF (Fin n × Fin m)) (xy : Fin n × Fin m)
    (s : ℕ) : PMF (Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :=
  (miWinInfIter p xy s).map (clampTriple M)

lemma miWinTruncIter_def {n m : ℕ} (M : ℕ) [NeZero M] (p : PMF (Fin n × Fin m))
    (xy : Fin n × Fin m) (s : ℕ) :
    miWinTruncIter M p xy s = (miWinInfIter p xy s).map (clampTriple M) := by
  rfl

lemma miWinTruncIter_zero {n m M : ℕ} [NeZero M] (hM : 2 ≤ M) (p : PMF (Fin n × Fin m))
    (xy : Fin n × Fin m) :
    miWinTruncIter M p xy 0 = PMF.pure (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩) := by
  rw [miWinTruncIter_def, miWinInfIter_zero, PMF.pure_map, clampTriple_def,
    clampCnt_of_lt (by omega : 1 < 2 * M)]

private lemma clampCnt_morrisStep' (M : ℕ) [NeZero M] {j : ℕ} (hj : 1 ≤ j) :
    (morrisStep j).map (clampCnt M) = clampMorrisStep M (clampCnt M j) := by
  have hM0 : 0 < M := NeZero.pos M
  ext k
  have htsum : ((morrisStep j).map (clampCnt M)) k =
      (((2 : ℝ≥0∞) ^ j)⁻¹) * (if k = clampCnt M (j + 1) then 1 else 0) +
        (1 - (((2 : ℝ≥0∞) ^ j)⁻¹)) * (if k = clampCnt M j then 1 else 0) := by
    rw [PMF.map_apply, tsum_eq_sum (s := {j, j + 1}) (fun a ha ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      split_ifs
      · rw [morrisStep_apply]; simp [ha.1, ha.2]
      · rfl), Finset.sum_pair (by omega : j ≠ j + 1), morrisStep_apply, morrisStep_apply]
    simp only [show j ≠ j + 1 by omega, ↓reduceIte]
    split_ifs <;> simp [add_comm]
  have h2pow : (((2 : ℝ≥0∞) ^ j)⁻¹) = ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ))) := by
    rw [_root_.zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hsub_enn : 1 - (((2 : ℝ≥0∞) ^ j)⁻¹) = ENNReal.ofReal (1 - (2 : ℝ) ^ (-(j : ℤ))) := by
    rw [h2pow, ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
  rw [htsum]
  by_cases hjlt : j < 2 * M
  · have hj0 : j ≠ 0 := by omega
    rw [clampCnt_of_lt hjlt, clampMorrisStep_def]
    dsimp only
    simp only [hj0, ↓reduceIte, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
      bernoulliPMF_apply, Bool.false_eq_true]
    rw [hsub_enn, h2pow]
    by_cases hj1 : j + 1 < 2 * M
    · rw [clampCnt_of_lt hj1]; simp only [hj1, ↓reduceDIte]; split_ifs <;> simp [add_comm]
    · rw [clampCnt_of_ge (not_lt.mp hj1)]; simp only [hj1, ↓reduceDIte]
      split_ifs <;> simp [add_comm]
  · have hge1 : 2 * M ≤ j := not_lt.mp hjlt
    rw [clampCnt_of_ge hge1, clampMorrisStep_def]
    dsimp only
    simp only [↓reduceIte, PMF.pure_apply, clampCnt_of_ge (by omega : 2 * M ≤ j + 1)]
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]
      simp only [↓reduceIte, mul_one]
      exact add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num)))
    · simp [Fin.ext_iff, hk0]

private lemma morrisStep_zero_of_pos {j : ℕ} (hj : 1 ≤ j) : morrisStep j 0 = 0 := by
  rw [morrisStep_apply]; simp [show 0 ≠ j by omega]

private lemma miWinInfIter_zero_coord {n m : ℕ} (p : PMF (Fin n × Fin m)) (xy : Fin n × Fin m)
    (s : ℕ) {k : ℕ × ℕ × ℕ} (hk : k.1 = 0 ∨ k.2.1 = 0 ∨ k.2.2 = 0) :
    miWinInfIter p xy s k = 0 := by
  induction s generalizing k with
  | zero =>
    rw [miWinInfIter_zero, PMF.pure_apply]
    split_ifs with heq
    · subst heq; simp at hk
    · rfl
  | succ s ih =>
    rw [miWinInfIter_succ, PMF.bind_apply, tsum_eq_zero_iff]
    intro a
    by_cases ha : a.1 = 0 ∨ a.2.1 = 0 ∨ a.2.2 = 0
    · rw [ih ha, zero_mul]
    · push Not at ha
      have ha1 : 1 ≤ a.1 := Nat.one_le_iff_ne_zero.mpr ha.1
      have ha2 : 1 ≤ a.2.1 := Nat.one_le_iff_ne_zero.mpr ha.2.1
      have ha3 : 1 ≤ a.2.2 := Nat.one_le_iff_ne_zero.mpr ha.2.2
      refine mul_eq_zero_of_right _ ?_
      rw [miInfStep_def, PMF.bind_apply, tsum_eq_zero_iff]
      intro z
      refine mul_eq_zero_of_right _ ?_
      rw [PMF.bind_apply, tsum_eq_zero_iff]
      intro kx'
      rcases eq_or_ne kx' 0 with rfl | hkx0
      · refine mul_eq_zero_of_left ?_ _
        split_ifs
        · exact morrisStep_zero_of_pos ha1
        · simp [PMF.pure_apply, show 0 ≠ a.1 by omega]
      · refine mul_eq_zero_of_right _ ?_
        rw [PMF.bind_apply, tsum_eq_zero_iff]
        intro ky'
        rcases eq_or_ne ky' 0 with rfl | hky0
        · refine mul_eq_zero_of_left ?_ _
          split_ifs
          · exact morrisStep_zero_of_pos ha2
          · simp [PMF.pure_apply, show 0 ≠ a.2.1 by omega]
        · refine mul_eq_zero_of_right _ ?_
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro kxy'
          by_cases heq : k = (kx', ky', kxy')
          · rcases eq_or_ne kxy' 0 with rfl | hkxy0
            · simp only [heq, ↓reduceIte]
              by_cases hzx : z = xy <;> simp [hzx, morrisStep_zero_of_pos ha3,
                PMF.pure_apply, show 0 ≠ a.2.2 by omega]
            · exfalso
              rcases hk with h0 | h0 | h0 <;> rw [heq] at h0 <;> contradiction
          · simp [heq]

private lemma map_triple_bind {α : Type*} (f : ℕ → α) (d1 d2 d3 : PMF ℕ) :
    (d1.bind fun a ↦ d2.bind fun b ↦ d3.map fun c ↦ (a, b, c)).map
        (fun t ↦ (f t.1, f t.2.1, f t.2.2)) =
      (d1.map f).bind fun a' ↦ (d2.map f).bind fun b' ↦ (d3.map f).map fun c' ↦ (a', b', c') := by
  rw [PMF.map_bind, PMF.bind_map]
  congr 1; funext a
  dsimp only [Function.comp_apply]
  rw [PMF.map_bind, PMF.bind_map]
  congr 1; funext b
  dsimp only [Function.comp_apply]
  rw [PMF.map_comp, PMF.map_comp]
  rfl

private lemma clampTriple_miInfStep {n m M : ℕ} [NeZero M] (hM : 2 ≤ M)
    (p : PMF (Fin n × Fin m)) (xy : Fin n × Fin m) {k : ℕ × ℕ × ℕ}
    (hk1 : 1 ≤ k.1) (hk2 : 1 ≤ k.2.1) (hk3 : 1 ≤ k.2.2) :
    (miInfStep p xy k).map (clampTriple M) = miNextCntPMF hM p xy (clampTriple M k) := by
  rw [miInfStep_def, miNextCntPMF_def, PMF.map_bind]
  congr 1; funext z
  rw [miCondCntStep_def]
  have hmap := map_triple_bind (clampCnt M)
    (if z.1 = xy.1 then morrisStep k.1 else PMF.pure k.1)
    (if z.2 = xy.2 then morrisStep k.2.1 else PMF.pure k.2.1)
    (if z = xy then morrisStep k.2.2 else PMF.pure k.2.2)
  have h1 : (if z.1 = xy.1 then morrisStep k.1 else PMF.pure k.1).map (clampCnt M) =
      if z.1 = xy.1 then clampMorrisStep M (clampCnt M k.1)
      else PMF.pure (clampCnt M k.1) := by
    split_ifs <;> [exact clampCnt_morrisStep' M hk1; exact PMF.pure_map _ _]
  have h2 : (if z.2 = xy.2 then morrisStep k.2.1 else PMF.pure k.2.1).map (clampCnt M) =
      if z.2 = xy.2 then clampMorrisStep M (clampCnt M k.2.1)
      else PMF.pure (clampCnt M k.2.1) := by
    split_ifs <;> [exact clampCnt_morrisStep' M hk2; exact PMF.pure_map _ _]
  have h3 : (if z = xy then morrisStep k.2.2 else PMF.pure k.2.2).map (clampCnt M) =
      if z = xy then clampMorrisStep M (clampCnt M k.2.2)
      else PMF.pure (clampCnt M k.2.2) := by
    split_ifs <;> [exact clampCnt_morrisStep' M hk3; exact PMF.pure_map _ _]
  have hct : clampTriple M = fun t ↦ (clampCnt M t.1, clampCnt M t.2.1, clampCnt M t.2.2) :=
    funext (clampTriple_def M)
  rw [hct]; dsimp only
  rw [hmap, h1, h2, h3]

lemma miWinTruncIter_succ {n m M : ℕ} [NeZero M] (hM : 2 ≤ M) (p : PMF (Fin n × Fin m))
    (xy : Fin n × Fin m) (s : ℕ) (k' : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :
    (miWinTruncIter M p xy (s + 1) k').toReal =
      ∑ k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M),
        (miWinTruncIter M p xy s k).toReal * (miNextCntPMF hM p xy k k').toReal := by
  have hpmf : miWinTruncIter M p xy (s + 1) =
      (miWinTruncIter M p xy s).bind (miNextCntPMF hM p xy) := by
    ext j
    rw [miWinTruncIter_def, miWinInfIter_succ, PMF.map_bind, miWinTruncIter_def, PMF.bind_map,
      PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k.1 = 0 ∨ k.2.1 = 0 ∨ k.2.2 = 0
    · rw [miWinInfIter_zero_coord p xy s hk, zero_mul, zero_mul]
    · push Not at hk
      have h1 : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr hk.1
      have h2 : 1 ≤ k.2.1 := Nat.one_le_iff_ne_zero.mpr hk.2.1
      have h3 : 1 ≤ k.2.2 := Nat.one_le_iff_ne_zero.mpr hk.2.2
      rw [clampTriple_miInfStep hM p xy h1 h2 h3]; rfl
  rw [hpmf, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun k _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  exact Finset.sum_congr rfl fun k _ ↦ ENNReal.toReal_mul

end TruncatedThreeCounterIter

/-! ### 2. Morris Clock Absorption Time Renewal -/

section ClockRenewalMI

lemma clockTimeDist_succ_toReal' {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (clockTimeDist (k + 1) (m + 1)).toReal = (2 : ℝ) ^ (-(k : ℤ)) * inStageProb k m := by
  have hp0 : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hp1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hq0 : 0 ≤ 1 - (2 : ℝ) ^ (-(k : ℤ)) := sub_nonneg.mpr hp1
  rw [clockTimeDist_succ_of_pos hk, PMF.bind_apply]
  have hmap : ∀ a : ℕ,
      ((geomPMF ((2 : ℝ) ^ (-(k : ℤ))) hp0 hp1).map (a + ·)) (m + 1) =
        if a ≤ m then ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(k : ℤ))) ^ (m - a) *
          (2 : ℝ) ^ (-(k : ℤ))) else 0 := fun a ↦ by
    rw [PMF.map_apply]
    by_cases ham : a ≤ m
    · simp only [ham, ↓reduceIte]
      rw [tsum_eq_single (m - a + 1) (fun b hb ↦ by
        simp [show m + 1 ≠ a + b by omega])]
      simp only [show m + 1 = a + (m - a + 1) by omega, ↓reduceIte, geomPMF_apply_succ]
    · simp only [ham, ↓reduceIte]
      rw [tsum_eq_zero_iff]
      intro b
      rcases eq_or_ne b 0 with rfl | hb0
      · simp
      · simp [show m + 1 ≠ a + b by omega]
  simp_rw [hmap]
  rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun a ha ↦ by
    rw [Finset.mem_range, not_lt] at ha; simp [show ¬ a ≤ m by omega])]
  have heq : ∑ a ∈ Finset.range (m + 1), clockTimeDist k a * (if a ≤ m then
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(k : ℤ))) ^ (m - a) * (2 : ℝ) ^ (-(k : ℤ))) else 0) =
      ∑ a ∈ Finset.range (m + 1), ENNReal.ofReal ((clockTimeDist k a).toReal *
        ((1 - (2 : ℝ) ^ (-(k : ℤ))) ^ (m - a) * (2 : ℝ) ^ (-(k : ℤ)))) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp only [ham, ↓reduceIte]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ a)]
  rw [heq, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun _ _ ↦ by positivity), inStageProb_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inStageProb_succ' (k m : ℕ) :
    inStageProb k (m + 1) =
      (1 - (2 : ℝ) ^ (-(k : ℤ))) * inStageProb k m + (clockTimeDist k (m + 1)).toReal := by
  rw [inStageProb_def, inStageProb_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [show m + 1 - a = (m - a) + 1 by omega, pow_succ]
  ring

private lemma inStageProb_one_one' : inStageProb 1 1 = 1 / 2 := by
  rw [inStageProb_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [clockTimeDist_one, PMF.pure_apply, ↓reduceIte, Nat.one_ne_zero, ENNReal.toReal_one,
    ENNReal.toReal_zero, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, zero_mul, add_zero,
    one_mul]
  norm_num

private lemma inStageProb_two_one' : inStageProb 2 1 = 1 / 2 := by
  rw [inStageProb_def, Finset.sum_range_succ, Finset.sum_range_one,
    clockTimeDist_eq_zero_of_lt (by omega : 0 < 2 - 1), ENNReal.toReal_zero, zero_mul, zero_add]
  have h21 : (clockTimeDist 2 1).toReal = 1 / 2 := by
    rw [clockTimeDist_succ_toReal' (by omega : 1 ≤ 1) 0, inStageProb_def, Finset.sum_range_one,
      clockTimeDist_one, PMF.pure_apply]
    norm_num
  rw [h21]; simp

private lemma inStageProb_ge_three_one' {k : ℕ} (hk : 3 ≤ k) : inStageProb k 1 = 0 := by
  rw [inStageProb_def, Finset.sum_range_succ, Finset.sum_range_one,
    clockTimeDist_eq_zero_of_lt (by omega : 0 < k - 1),
    clockTimeDist_eq_zero_of_lt (by omega : 1 < k - 1)]
  simp

lemma clkInitVec_vecMul_clkStayKernel_pow' {M : ℕ} (hM : 2 ≤ M) (s : ℕ) (c : Fin M) :
    (clkInitVec M ᵥ* (clkStayKernel M) ^ s) c =
      if c.val = 0 then 0 else inStageProb c.val (s + 1) := by
  induction s generalizing c with
  | zero =>
    rw [pow_zero, Matrix.vecMul_one, clkInitVec_def]
    by_cases h0 : c.val = 0
    · simp [h0]
    · by_cases h1 : c.val = 1
      · simp [h1, inStageProb_one_one']
      · by_cases h2 : c.val = 2
        · have h2M : 2 < M := h2 ▸ c.isLt
          simp [h2, h2M, inStageProb_two_one']
        · rw [inStageProb_ge_three_one' (by omega : 3 ≤ c.val)]
          simp [h0, h1, h2]
  | succ s ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
    simp_rw [ih]
    by_cases hc0 : c.val = 0
    · simp only [hc0, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [show c = ⟨0, by omega⟩ from Fin.ext hc0, clkStayKernel_apply_zero (by omega : 1 ≤ M) x,
        mul_zero]
    · simp only [hc0, ↓reduceIte]
      have hterm : ∀ x : Fin M,
          (if x.val = 0 then 0 else inStageProb x.val (s + 1)) * clkStayKernel M x c =
          (if x = c then inStageProb c.val (s + 1) * (1 - (2 : ℝ) ^ (-(c.val : ℤ))) else 0) +
          (if 2 ≤ c.val ∧ x.val + 1 = c.val then
            inStageProb (c.val - 1) (s + 1) * (2 : ℝ) ^ (-((c.val - 1 : ℕ) : ℤ)) else 0) :=
        fun x ↦ by
          rw [clkStayKernel_apply]
          by_cases hx0 : x.val = 0
          · have hxc : x ≠ c := fun h ↦ hc0 (h ▸ hx0)
            simp only [hx0, ↓reduceIte, zero_mul, hxc,
              show ¬ (2 ≤ c.val ∧ (0 : ℕ) + 1 = c.val) by omega, add_zero]
          · by_cases hxc : x = c
            · subst hxc
              simp only [hx0, ↓reduceIte, show ¬ (2 ≤ x.val ∧ x.val + 1 = x.val) by omega,
                add_zero]
              split_ifs with hnext h2
              · exact absurd h2 (Fin.ne_of_val_ne (by simp))
              · simp only [add_zero]
              · simp only [add_zero]
            · have hnot1 : ¬ (c = x) := fun h ↦ hxc h.symm
              by_cases hstep : 2 ≤ c.val ∧ x.val + 1 = c.val
              · have hv : c.val - 1 = x.val := by omega
                rw [hv]
                simp [hx0, hnot1, hxc, hstep]
              · have hnot_step : ∀ h : x.val + 1 < M, c ≠ ⟨x.val + 1, h⟩ := fun h heq ↦ by
                  have hv : c.val = x.val + 1 := congrArg Fin.val heq
                  exact hstep ⟨by omega, hv.symm⟩
                simp only [hx0, ↓reduceIte, hnot1, hxc, hstep, zero_add, add_zero]
                split_ifs with hnext h2
                · exact absurd h2 (hnot_step hnext)
                · simp
                · simp
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hc1 : c.val = 1
      · have hnot : ∀ x : Fin M, ¬ (2 ≤ c.val ∧ x.val + 1 = c.val) := fun _ h ↦ by omega
        simp only [hnot, ↓reduceIte, Finset.sum_const_zero, add_zero]
        conv_rhs => rw [inStageProb_succ']
        rw [hc1, clockTimeDist_one, PMF.pure_apply]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ENNReal.toReal_zero,
          add_zero]
        ring
      · have hc2 : 2 ≤ c.val := by omega
        have hsnd : (∑ x : Fin M, if 2 ≤ c.val ∧ x.val + 1 = c.val then
            inStageProb (c.val - 1) (s + 1) * (2 : ℝ) ^ (-((c.val - 1 : ℕ) : ℤ)) else 0) =
            inStageProb (c.val - 1) (s + 1) * (2 : ℝ) ^ (-((c.val - 1 : ℕ) : ℤ)) := by
          let cm1 : Fin M := ⟨c.val - 1, by omega⟩
          rw [Finset.sum_eq_single cm1 (fun x _ hx ↦ by
            have hne : ¬ (2 ≤ c.val ∧ x.val + 1 = c.val) := fun h ↦
              hx (Fin.ext (by dsimp [cm1]; omega))
            simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [cm1, hc2, show c.val - 1 + 1 = c.val by omega]
        rw [hsnd]
        conv_rhs => rw [inStageProb_succ']
        have hct : (clockTimeDist c.val (s + 2)).toReal =
            (2 : ℝ) ^ (-((c.val - 1 : ℕ) : ℤ)) * inStageProb (c.val - 1) (s + 1) := by
          conv_lhs => rw [show c.val = (c.val - 1) + 1 by omega,
            clockTimeDist_succ_toReal' (by omega : 1 ≤ c.val - 1) (s + 1)]
        rw [hct]; ring

lemma clkAlive_exit_eq_clockTimeDist' {M : ℕ} (hM : 2 ≤ M) (s : ℕ) :
    ∑ c : Fin M, (clkInitVec M ᵥ* (clkStayKernel M) ^ s) c * clkExitVec M c =
      (clockTimeDist M (s + 2)).toReal := by
  have hterm : ∀ c : Fin M,
      (clkInitVec M ᵥ* (clkStayKernel M) ^ s) c * clkExitVec M c =
      if c = ⟨M - 1, by omega⟩ then
        inStageProb (M - 1) (s + 1) * (2 : ℝ) ^ (-((M - 1 : ℕ) : ℤ)) else 0 := fun c ↦ by
    rw [clkInitVec_vecMul_clkStayKernel_pow' hM s c, clkExitVec_def]
    by_cases htop : c = ⟨M - 1, by omega⟩
    · subst htop; simp [show (M - 1 : ℕ) ≠ 0 by omega, show (M - 1) + 1 = M by omega]
    · simp [htop, show c.val + 1 ≠ M by intro h; exact htop (Fin.ext (by dsimp; omega))]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [show M = (M - 1) + 1 by omega,
    clockTimeDist_succ_toReal' (by omega : 1 ≤ M - 1) (s + 1)]
  ring

end ClockRenewalMI

end Papers.arxiv_2406_06312

end
