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

public import Papers.arxiv_2406_06312.EntropyMachine

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Epoch Renewal Identity for `entEstMachine` (`alg:ent_est`)

Formalization of the exact renewal distribution of the composite entropy estimation machine
`entEstMachine`: we decompose one epoch starting from `u₀ = (0, 0, 0)` under the substochastic
stay kernel `entEpochStayKernel` into independent Morris-clock and truncated Morris-counter
dynamics, prove that the clock absorption time matches `clockTimeDist M`, and deduce
`sum_entEpochMu_mul_exit` and `sum_exit_smul_bias_eq_epochBiasMatrix`.

Reference: Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`, Section 3.4 &
Appendix C).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Truncated Morris Counter Step and Window-Count Coupling -/

section TruncatedCounterRenewal

private lemma bernoulli_map_toReal {α : Type*} [DecidableEq α] (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (f : Bool → α) (y : α) :
    (((bernoulliPMF q hq0 hq1).map f) y).toReal =
      q * (if y = f true then 1 else 0) + (1 - q) * (if y = f false then 1 else 0) := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases htf : f true = f false
  · by_cases h1 : y = f true
    · simp only [h1, htf, ↓reduceIte, mul_one]
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ true) (PMF.apply_ne_top _ false),
        bernoulliPMF_true_toReal, bernoulliPMF_false_toReal]
    · have h2 : y ≠ f false := fun h ↦ h1 (h.trans htf.symm)
      simp only [h1, h2, ↓reduceIte, add_zero, mul_zero, ENNReal.toReal_zero]
  · by_cases h1 : y = f true
    · simp only [h1, htf, ↓reduceIte, add_zero, mul_one, mul_zero]
      exact bernoulliPMF_true_toReal q hq0 hq1
    · by_cases h2 : y = f false
      · simp only [h2, Ne.symm htf, ↓reduceIte, zero_add, mul_one, mul_zero]
        exact bernoulliPMF_false_toReal q hq0 hq1
      · simp only [h1, h2, ↓reduceIte, add_zero, mul_zero, ENNReal.toReal_zero]

private lemma flajoletDist_zero_pos {j : ℕ} (hj : 1 ≤ j) : flajoletDist j 0 = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [flajoletDist_succ, flajoletDist_zero]
    · rw [flajoletDist_succ, PMF.bind_apply, tsum_eq_zero_iff]
      intro s
      rcases eq_or_ne s 0 with rfl | hs0
      · simp [ih (Nat.one_le_iff_ne_zero.mpr hj0)]
      · simp [morrisStep_apply, hs0.symm]

/-- Clamping map from `ℕ` to `Fin (2 * M)` mapping `0` and `j ≥ 2 * M` to `⟨0, _⟩`. -/
def clampCnt (M : ℕ) [NeZero M] (j : ℕ) : Fin (2 * M) :=
  if h : j < 2 * M then ⟨j, h⟩ else ⟨0, by have := NeZero.pos M; omega⟩

lemma clampCnt_def (M : ℕ) [NeZero M] (j : ℕ) :
    clampCnt M j =
      if h : j < 2 * M then ⟨j, h⟩ else ⟨0, by have := NeZero.pos M; omega⟩ := by
  rfl

lemma clampCnt_of_lt {M j : ℕ} [NeZero M] (hj : j < 2 * M) :
    clampCnt M j = ⟨j, hj⟩ := by
  simp only [clampCnt_def, hj, ↓reduceDIte]

lemma clampCnt_of_ge {M j : ℕ} [NeZero M] (hj : 2 * M ≤ j) :
    clampCnt M j = ⟨0, by have := NeZero.pos M; omega⟩ := by
  have hnot : ¬ (j < 2 * M) := not_lt.mpr hj
  simp only [clampCnt_def, hnot, ↓reduceDIte]

lemma clampCnt_eq_of_pos_lt {M j : ℕ} [NeZero M] (k : Fin (2 * M)) (hk : 1 ≤ k.val) :
    clampCnt M j = k ↔ j = k.val := by
  constructor
  · intro h
    by_cases hj : j < 2 * M
    · rw [clampCnt_of_lt hj] at h; exact congrArg Fin.val h
    · rw [clampCnt_of_ge (not_lt.mp hj)] at h
      have hv := congrArg Fin.val h
      dsimp at hv; omega
  · rintro rfl; exact clampCnt_of_lt k.isLt

/-- One truncated Morris counter transition on `Fin (2 * M)` with saturation absorbed at `0`. -/
def clampMorrisStep (M : ℕ) [NeZero M] (cnt : Fin (2 * M)) : PMF (Fin (2 * M)) :=
  let cnt0 : Fin (2 * M) := ⟨0, by have := NeZero.pos M; omega⟩
  if cnt.val = 0 then
    PMF.pure cnt0
  else
    let q_cnt : ℝ := (2 : ℝ) ^ (-(cnt.val : ℤ))
    have hqc0 : 0 ≤ q_cnt := by positivity
    have hqc1 : q_cnt ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    (bernoulliPMF q_cnt hqc0 hqc1).map fun inc ↦
      if inc then if hlt : cnt.val + 1 < 2 * M then ⟨cnt.val + 1, hlt⟩ else cnt0 else cnt

lemma clampMorrisStep_def (M : ℕ) [NeZero M] (cnt : Fin (2 * M)) :
    clampMorrisStep M cnt =
      let cnt0 : Fin (2 * M) := ⟨0, by have := NeZero.pos M; omega⟩
      if cnt.val = 0 then
        PMF.pure cnt0
      else
        let q_cnt : ℝ := (2 : ℝ) ^ (-(cnt.val : ℤ))
        have hqc0 : 0 ≤ q_cnt := by positivity
        have hqc1 : q_cnt ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        (bernoulliPMF q_cnt hqc0 hqc1).map fun inc ↦
          if inc then if hlt : cnt.val + 1 < 2 * M then ⟨cnt.val + 1, hlt⟩ else cnt0 else cnt := by
  rfl

private lemma clampCnt_morrisStep (M : ℕ) [NeZero M] {j : ℕ} (hj : 1 ≤ j) :
    (morrisStep j).map (clampCnt M) = clampMorrisStep M (clampCnt M j) := by
  have hM0 : 0 < M := NeZero.pos M
  ext k
  have htsum : ((morrisStep j).map (clampCnt M)) k =
      (((2 : ℝ≥0∞) ^ j)⁻¹) * (if k = clampCnt M (j + 1) then 1 else 0) +
        (1 - (((2 : ℝ≥0∞) ^ j)⁻¹)) * (if k = clampCnt M j then 1 else 0) := by
    rw [PMF.map_apply]
    rw [tsum_eq_sum (s := {j, j + 1}) (fun a ha ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      split_ifs
      · rw [morrisStep_apply]; simp [ha.1, ha.2]
      · rfl), Finset.sum_pair (by omega : j ≠ j + 1)]
    rw [morrisStep_apply, morrisStep_apply]
    have hne : j ≠ j + 1 := by omega
    simp only [hne, ↓reduceIte]
    split_ifs <;> simp [add_comm]
  have h2pow : (((2 : ℝ≥0∞) ^ j)⁻¹) = ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ))) := by
    rw [_root_.zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hsub_enn : 1 - (((2 : ℝ≥0∞) ^ j)⁻¹) =
      ENNReal.ofReal (1 - (2 : ℝ) ^ (-(j : ℤ))) := by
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
    · rw [clampCnt_of_lt hj1]
      simp only [hj1, ↓reduceDIte]
      split_ifs <;> simp [add_comm]
    · have hge : 2 * M ≤ j + 1 := not_lt.mp hj1
      rw [clampCnt_of_ge hge]
      simp only [hj1, ↓reduceDIte]
      split_ifs <;> simp [add_comm]
  · have hge1 : 2 * M ≤ j := not_lt.mp hjlt
    have hge2 : 2 * M ≤ j + 1 := by omega
    rw [clampCnt_of_ge hge1, clampMorrisStep_def]
    dsimp only
    simp only [↓reduceIte, PMF.pure_apply, clampCnt_of_ge hge2]
    by_cases hk0 : k.val = 0
    · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hkeq]
      simp only [↓reduceIte, mul_one]
      have hle : (((2 : ℝ≥0∞) ^ j)⁻¹) ≤ 1 := by
        rw [ENNReal.inv_le_one]; exact one_le_pow₀ (by norm_num)
      exact add_tsub_cancel_of_le hle
    · simp [Fin.ext_iff, hk0]

private lemma entNextCntPMF_eq_mix {n M : ℕ} [NeZero M] (hM : 2 ≤ M) (p : PMF (Fin n))
    (x_reg : Fin n) (k k' : Fin (2 * M)) :
    (entNextCntPMF hM p x_reg k k').toReal =
      (p x_reg).toReal * (clampMorrisStep M k k').toReal +
        (1 - (p x_reg).toReal) * (if k' = k then 1 else 0) := by
  rw [entNextCntPMF_def, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  have hterm : ∑ x : Fin n,
      (p x * (if x = x_reg then
        if k.val = 0 then PMF.pure ⟨0, by have := NeZero.pos M; omega⟩
        else (bernoulliPMF ((2 : ℝ) ^ (-(k.val : ℤ))) (by positivity)
          (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).map fun inc ↦
            if inc then if hlt : k.val + 1 < 2 * M then ⟨k.val + 1, hlt⟩
              else ⟨0, by have := NeZero.pos M; omega⟩
            else k
      else PMF.pure k) k').toReal =
      ∑ x : Fin n, (if x = x_reg then (p x).toReal * (clampMorrisStep M k k').toReal
        else (p x).toReal * (if k' = k then 1 else 0)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_mul]
    by_cases hx : x = x_reg
    · subst hx
      simp only [↓reduceIte]
      rfl
    · simp only [hx, ↓reduceIte, PMF.pure_apply]
      congr 1
      by_cases hkk : k' = k <;> simp [hkk]
  have hsum_ite : (∑ x : Fin n, if x = x_reg then (p x).toReal * (clampMorrisStep M k k').toReal
      else (p x).toReal * (if k' = k then 1 else 0)) =
      (p x_reg).toReal * (clampMorrisStep M k k').toReal +
        (∑ x ∈ Finset.univ.erase x_reg, (p x).toReal) * (if k' = k then 1 else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x_reg)]
    simp only [↓reduceIte]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hne : x ≠ x_reg := Finset.ne_of_mem_erase hx
    simp [hne]
  have hsum_erase : ∑ x ∈ Finset.univ.erase x_reg, (p x).toReal = 1 - (p x_reg).toReal := by
    have h := PMF.sum_toReal_eq_one p
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x_reg)] at h
    linarith
  exact hterm.trans (hsum_ite.trans (by rw [hsum_erase]))

/-- Clamped distribution of the Morris counter after an `m`-sample window (`1 ≤ m`) with
match probability `px ∈ [0, 1]`. -/
def truncWinCounterDist (M : ℕ) [NeZero M] (m : ℕ) (px : ℝ) (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    PMF (Fin (2 * M)) :=
  ((windowCountPMF m px h0 h1).bind flajoletDist).map (clampCnt M)

lemma truncWinCounterDist_def (M : ℕ) [NeZero M] (m : ℕ) (px : ℝ) (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    truncWinCounterDist M m px h0 h1 =
      ((windowCountPMF m px h0 h1).bind flajoletDist).map (clampCnt M) := by
  rfl

private lemma windowCountPMF_one_eq_pure {px : ℝ} (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    windowCountPMF 1 px h0 h1 = PMF.pure 1 := by
  ext j
  rcases eq_or_ne j 1 with rfl | hj1
  · rw [PMF.pure_apply]
    simp only [↓reduceIte, windowCountPMF_apply, windowCountWeight_def]
    simp
  · rw [PMF.pure_apply]
    simp only [hj1, ↓reduceIte, windowCountPMF_apply, windowCountWeight_def]
    have hnot : ¬ (1 ≤ j ∧ j ≤ 1) := fun h ↦ hj1 (by omega)
    simp [hnot]

private lemma flajoletDist_one_eq_pure : flajoletDist 1 = PMF.pure 1 := by
  rw [flajoletDist_succ, flajoletDist_zero, PMF.pure_bind]
  ext k
  rw [morrisStep_apply, PMF.pure_apply]
  by_cases hk : k = 1
  · subst hk; simp
  · rcases ne_or_eq k 0 with hne0 | rfl
    · simp [hk]
    · simp

private lemma truncWinCounterDist_one {M : ℕ} [NeZero M] (hM : 2 ≤ M) {px : ℝ}
    (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    truncWinCounterDist M 1 px h0 h1 = PMF.pure ⟨1, by omega⟩ := by
  rw [truncWinCounterDist_def, windowCountPMF_one_eq_pure, PMF.pure_bind, flajoletDist_one_eq_pure]
  ext k
  rw [PMF.map_apply, PMF.pure_apply, tsum_eq_single 1 (fun j hj ↦ by simp [PMF.pure_apply, hj])]
  simp [PMF.pure_apply, clampCnt_of_lt (by omega : 1 < 2 * M)]

private lemma windowCountPMF_toReal_pos {m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {px : ℝ} (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    (windowCountPMF m px h0 h1 k).toReal =
      ((m - 1).choose (k - 1) : ℝ) * px ^ (k - 1) * (1 - px) ^ (m - k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [windowCountPMF_toReal_succ hm (by omega) h0 h1]
  simp [show m - (j + 1) = m - 1 - j by omega]

private lemma windowCountPMF_succ {m : ℕ} (hm : 1 ≤ m) {px : ℝ} (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    windowCountPMF (m + 1) px h0 h1 =
      (windowCountPMF m px h0 h1).bind fun j ↦
        (bernoulliPMF px h0 h1).map fun inc ↦ if inc then j + 1 else j := by
  ext i
  rw [PMF.bind_apply]
  have htsum : (∑' j : ℕ, windowCountPMF m px h0 h1 j *
      ((bernoulliPMF px h0 h1).map fun inc ↦ if inc then j + 1 else j) i) =
      ENNReal.ofReal (∑ j ∈ Finset.Icc 1 m, (windowCountPMF m px h0 h1 j).toReal *
        (px * (if i = j + 1 then 1 else 0) + (1 - px) * (if i = j then 1 else 0))) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 m) (fun j hj ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
      rcases hj with hj0 | hjm
      · have hjz : j = 0 := by omega
        subst hjz; rw [windowCountPMF_zero, zero_mul]
      · have hgt : max 1 m < j := by rw [Nat.max_eq_right hm]; exact hjm
        rw [windowCountPMF_apply_of_gt px h0 h1 hgt, zero_mul])]
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (by
      have hq : 0 ≤ 1 - px := sub_nonneg.mpr h1
      split_ifs <;> positivity))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmap : (((bernoulliPMF px h0 h1).map fun inc ↦ if inc then j + 1 else j) i) =
        ENNReal.ofReal (px * (if i = j + 1 then 1 else 0) +
          (1 - px) * (if i = j then 1 else 0)) := by
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ i),
        bernoulli_map_toReal px h0 h1 (fun inc ↦ if inc then j + 1 else j) i]
      simp only [↓reduceIte, Bool.false_eq_true]
    conv_lhs =>
      arg 1
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ j)]
    rw [hmap, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  rw [htsum, windowCountPMF_apply]
  congr 1
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [windowCountWeight_def]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hnot : ¬ (1 ≤ 0 ∧ 0 ≤ m + 1) := by omega
    simp only [hnot, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have h1j : ¬ (0 = j + 1) := by omega
    have h0j : ¬ (0 = j) := by omega
    simp only [h1j, h0j, ↓reduceIte, mul_zero, add_zero]
  · rcases lt_or_ge (m + 1) i with him | him
    · have hw0 : windowCountWeight (m + 1) px i = 0 := by
        rw [windowCountWeight_def]
        have hnot : ¬ (1 ≤ i ∧ i ≤ m + 1) := by omega
        simp [hnot]
      rw [hw0]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have h1j : i ≠ j + 1 := by omega
      have h0j : i ≠ j := by omega
      simp [h1j, h0j]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hrm : r ≤ m := by omega
      have hrw1 : ∀ j ∈ Finset.Icc 1 m,
          (windowCountPMF m px h0 h1 j).toReal *
            (px * (if r + 1 = j + 1 then 1 else 0) +
              (1 - px) * (if r + 1 = j then 1 else 0)) =
          (if j = r then (windowCountPMF m px h0 h1 r).toReal * px else 0) +
            (if j = r + 1 then (windowCountPMF m px h0 h1 (r + 1)).toReal * (1 - px) else 0) :=
        fun j _ ↦ by
          by_cases h1j : j = r <;> by_cases h2j : j = r + 1
          · omega
          · rw [h1j]
            have hne1 : r + 1 ≠ r := by omega
            have hne2 : r ≠ r + 1 := by omega
            simp only [hne1, hne2, ↓reduceIte, mul_one, mul_zero, add_zero]
          · rw [h2j]
            have hne1 : r + 1 ≠ r + 1 + 1 := by omega
            have hne2 : r + 1 ≠ r := by omega
            simp only [hne1, hne2, ↓reduceIte, mul_one, mul_zero, zero_add]
          · have ha : r + 1 ≠ j + 1 := by omega
            have hb : r + 1 ≠ j := by omega
            simp only [h1j, h2j, ha, hb, ↓reduceIte, mul_zero, add_zero]
      rw [Finset.sum_congr rfl hrw1, Finset.sum_add_distrib]
      have hs1 : (∑ j ∈ Finset.Icc 1 m,
          if j = r then (windowCountPMF m px h0 h1 r).toReal * px else 0) =
          if 1 ≤ r then (windowCountPMF m px h0 h1 r).toReal * px else 0 := by
        by_cases hr1 : 1 ≤ r
        · have hmem : r ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hr1, hrm⟩
          rw [Finset.sum_eq_single r (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hmem h)]
          simp [hr1]
        · have hr0 : r = 0 := by omega
          rw [hr0]
          simp only [show ¬ (1 ≤ 0) by decide, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          have hj0 : j ≠ 0 := by omega
          simp [hj0]
      have hs2 : (∑ j ∈ Finset.Icc 1 m,
          if j = r + 1 then (windowCountPMF m px h0 h1 (r + 1)).toReal * (1 - px) else 0) =
          if r < m then (windowCountPMF m px h0 h1 (r + 1)).toReal * (1 - px) else 0 := by
        by_cases hrm' : r < m
        · have hmem : r + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hrm'⟩
          rw [Finset.sum_eq_single (r + 1) (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hmem h)]
          simp [hrm']
        · have hreq : r = m := by omega
          rw [hreq]
          simp only [lt_self_iff_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          have hjne : j ≠ m + 1 := by omega
          simp [hjne]
      rw [hs1, hs2, windowCountWeight_def]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show 1 ≤ r + 1 by omega, true_and, him, Nat.add_sub_cancel]
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
      · have hm0 : 0 < m := hm
        simp only [show ¬ (1 ≤ 0) by decide, hm0, ↓reduceIte, zero_add, Nat.sub_self,
          Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.add_sub_cancel_right]
        rw [windowCountPMF_toReal_one hm h0 h1, ← pow_succ]
        congr 1; omega
      · rcases eq_or_lt_of_le hrm with hreq | hrm'
        · subst hreq
          have hr1 : 1 ≤ r := hr_pos
          simp only [hr1, lt_self_iff_false, ↓reduceIte, add_zero, Nat.succ_eq_add_one,
            Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
          rw [windowCountPMF_toReal_pos hr1 hr1 le_rfl h0 h1]
          simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
          rw [← pow_succ, Nat.sub_add_cancel hr1]
        · have hr1 : 1 ≤ r := hr_pos
          simp only [hr1, hrm', ↓reduceIte]
          rw [windowCountPMF_toReal_pos hm hr1 hrm h0 h1,
            windowCountPMF_toReal_pos hm (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ m) h0 h1]
          have hch : (m.choose r : ℝ) = ((m - 1).choose (r - 1) : ℝ) + ((m - 1).choose r : ℝ) := by
            have hnat : m.choose r = (m - 1).choose (r - 1) + (m - 1).choose r := by
              obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
              obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
              simpa using Nat.choose_succ_succ m' r'
            exact_mod_cast hnat
          have hpow1 : px ^ r = px ^ (r - 1) * px := by
            conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ]
          have hpow2 : (1 - px) ^ (m - r) = (1 - px) ^ (m - (r + 1)) * (1 - px) := by
            rw [← pow_succ]; congr 1; omega
          have hsub1 : (r + 1 - 1 : ℕ) = r := by omega
          have hsub2 : m + 1 - (r + 1) = m - r := by omega
          simp only [hsub1, hsub2]
          rw [hch, hpow1, hpow2]
          ring

private lemma truncWinCounterDist_succ {n M : ℕ} [NeZero M] (hM : 2 ≤ M) (p : PMF (Fin n))
    (x_reg : Fin n) {m : ℕ} (hm : 1 ≤ m) (k' : Fin (2 * M)) :
    (truncWinCounterDist M (m + 1) (p x_reg).toReal ENNReal.toReal_nonneg
      (toReal_coe_le_one p x_reg) k').toReal =
      ∑ k : Fin (2 * M),
        (truncWinCounterDist M m (p x_reg).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p x_reg) k).toReal *
          (entNextCntPMF hM p x_reg k k').toReal := by
  set px := (p x_reg).toReal
  have hpx0 : 0 ≤ px := ENNReal.toReal_nonneg
  have hpx1 : px ≤ 1 := toReal_coe_le_one p x_reg
  have hdist_eq : truncWinCounterDist M (m + 1) px hpx0 hpx1 =
      (truncWinCounterDist M m px hpx0 hpx1).bind fun k ↦
        (bernoulliPMF px hpx0 hpx1).bind fun inc ↦
          if inc then clampMorrisStep M k else PMF.pure k := by
    ext k_out
    rw [truncWinCounterDist_def, windowCountPMF_succ hm hpx0 hpx1, PMF.map_bind, PMF.bind_bind,
      PMF.bind_apply, truncWinCounterDist_def, PMF.map_bind, PMF.bind_bind, PMF.bind_apply]
    refine tsum_congr fun j ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [windowCountPMF_zero, zero_mul, zero_mul]
    · congr 1
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      rw [PMF.bind_map, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.bind_map,
        PMF.bind_apply]
      dsimp only [Function.comp_def]
      simp only [↓reduceIte, Bool.false_eq_true, flajoletDist_succ]
      have hcomm :
          (∑' c : ℕ, flajoletDist j c *
            ((bernoulliPMF px hpx0 hpx1).bind fun inc ↦
              if inc then clampMorrisStep M (clampCnt M c)
              else PMF.pure (clampCnt M c)) k_out) =
          bernoulliPMF px hpx0 hpx1 true *
            (∑' c : ℕ, flajoletDist j c * clampMorrisStep M (clampCnt M c) k_out) +
          bernoulliPMF px hpx0 hpx1 false *
            (∑' c : ℕ, flajoletDist j c * PMF.pure (clampCnt M c) k_out) := by
        have hterm : ∀ c : ℕ,
            flajoletDist j c *
              ((bernoulliPMF px hpx0 hpx1).bind fun inc ↦
                if inc then clampMorrisStep M (clampCnt M c)
                else PMF.pure (clampCnt M c)) k_out =
            bernoulliPMF px hpx0 hpx1 true *
              (flajoletDist j c * clampMorrisStep M (clampCnt M c) k_out) +
            bernoulliPMF px hpx0 hpx1 false *
              (flajoletDist j c * PMF.pure (clampCnt M c) k_out) := fun c ↦ by
          rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          ring
        simp_rw [hterm, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
          ENNReal.tsum_mul_left]
      rw [hcomm]
      congr 2
      rw [PMF.map_bind, PMF.bind_apply]
      refine tsum_congr fun c ↦ ?_
      rcases eq_or_ne c 0 with rfl | hc0
      · rw [flajoletDist_zero_pos hj1, zero_mul, zero_mul]
      · congr 1
        have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
        exact congrFun (congrArg DFunLike.coe (clampCnt_morrisStep M hc1)) k_out
  rw [hdist_eq, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun k _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_mul]
  congr 1
  rw [entNextCntPMF_eq_mix hM p x_reg k k', PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    ENNReal.toReal_add
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, bernoulliPMF_true_toReal, bernoulliPMF_false_toReal]
  by_cases hkk : k' = k <;> simp [PMF.pure_apply, hkk, px]

end TruncatedCounterRenewal

/-! ### 2. Clock Absorption Time Distribution (`clockTimeDist M`) -/

section ClockRenewal

/-- Probability that stages `1, ..., k - 1` of the Morris clock have completed and stage `k` has
not yet completed by sample `m`. -/
def inStageProb (k m : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (m + 1),
    (clockTimeDist k a).toReal * (1 - (2 : ℝ) ^ (-(k : ℤ))) ^ (m - a)

lemma inStageProb_def (k m : ℕ) :
    inStageProb k m =
      ∑ a ∈ Finset.range (m + 1),
        (clockTimeDist k a).toReal * (1 - (2 : ℝ) ^ (-(k : ℤ))) ^ (m - a) := by
  rfl

private lemma clockTimeDist_succ_toReal {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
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
        have hne : m + 1 ≠ a + b := by omega
        simp [hne])]
      simp only [show m + 1 = a + (m - a + 1) by omega, ↓reduceIte, geomPMF_apply_succ]
    · simp only [ham, ↓reduceIte]
      rw [tsum_eq_zero_iff]
      intro b
      rcases eq_or_ne b 0 with rfl | hb0
      · simp
      · have hne : m + 1 ≠ a + b := by omega
        simp [hne]
  simp_rw [hmap]
  rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun a ha ↦ by
    rw [Finset.mem_range, not_lt] at ha
    have hnot : ¬ a ≤ m := by omega
    simp [hnot])]
  have heq : ∑ a ∈ Finset.range (m + 1), clockTimeDist k a * (if a ≤ m then
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(k : ℤ))) ^ (m - a) * (2 : ℝ) ^ (-(k : ℤ))) else 0) =
      ∑ a ∈ Finset.range (m + 1), ENNReal.ofReal ((clockTimeDist k a).toReal *
        ((1 - (2 : ℝ) ^ (-(k : ℤ))) ^ (m - a) * (2 : ℝ) ^ (-(k : ℤ)))) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp only [ham, ↓reduceIte]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ a)]
  rw [heq, ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ by positivity), ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun _ _ ↦ by positivity), inStageProb_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inStageProb_succ (k m : ℕ) :
    inStageProb k (m + 1) =
      (1 - (2 : ℝ) ^ (-(k : ℤ))) * inStageProb k m + (clockTimeDist k (m + 1)).toReal := by
  rw [inStageProb_def, inStageProb_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [show m + 1 - a = (m - a) + 1 by omega, pow_succ]
  ring

private lemma inStageProb_one_one : inStageProb 1 1 = 1 / 2 := by
  rw [inStageProb_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [clockTimeDist_one, PMF.pure_apply, ↓reduceIte, Nat.one_ne_zero, ENNReal.toReal_one,
    ENNReal.toReal_zero, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, zero_mul, add_zero,
    one_mul]
  norm_num

private lemma inStageProb_two_one : inStageProb 2 1 = 1 / 2 := by
  rw [inStageProb_def, Finset.sum_range_succ, Finset.sum_range_one,
    clockTimeDist_eq_zero_of_lt (by omega : 0 < 2 - 1), ENNReal.toReal_zero, zero_mul, zero_add]
  have h21 : (clockTimeDist 2 1).toReal = 1 / 2 := by
    rw [clockTimeDist_succ_toReal (by omega : 1 ≤ 1) 0, inStageProb_def, Finset.sum_range_one,
      clockTimeDist_one, PMF.pure_apply]
    norm_num
  rw [h21]
  simp

private lemma inStageProb_ge_three_one {k : ℕ} (hk : 3 ≤ k) : inStageProb k 1 = 0 := by
  rw [inStageProb_def, Finset.sum_range_succ, Finset.sum_range_one,
    clockTimeDist_eq_zero_of_lt (by omega : 0 < k - 1),
    clockTimeDist_eq_zero_of_lt (by omega : 1 < k - 1)]
  simp

/-- Initial clock distribution at `t = 1` (`clk ≥ 1`) immediately after the first sample. -/
def clkInitVec (M : ℕ) (c : Fin M) : ℝ :=
  if c.val = 1 then 1 / 2 else if 2 < M ∧ c.val = 2 then 1 / 2 else 0

lemma clkInitVec_def (M : ℕ) (c : Fin M) :
    clkInitVec M c =
      if c.val = 1 then 1 / 2 else if 2 < M ∧ c.val = 2 then 1 / 2 else 0 := by
  rfl

private lemma clkInitVec_vecMul_clkStayKernel_pow {M : ℕ} (hM : 2 ≤ M) (s : ℕ) (c : Fin M) :
    (clkInitVec M ᵥ* (clkStayKernel M) ^ s) c =
      if c.val = 0 then 0 else inStageProb c.val (s + 1) := by
  induction s generalizing c with
  | zero =>
    rw [pow_zero, Matrix.vecMul_one, clkInitVec_def]
    by_cases h0 : c.val = 0
    · simp [h0]
    · by_cases h1 : c.val = 1
      · simp [h1, inStageProb_one_one]
      · by_cases h2 : c.val = 2
        · have h2M : 2 < M := h2 ▸ c.isLt
          simp [h2, h2M, inStageProb_two_one]
        · have h3 : 3 ≤ c.val := by omega
          simp [h0, h1, h2, inStageProb_ge_three_one h3]
  | succ s ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
    simp_rw [ih]
    by_cases hc0 : c.val = 0
    · simp only [hc0, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hzero : c = ⟨0, by omega⟩ := Fin.ext hc0
      rw [hzero, clkStayKernel_apply_zero (by omega : 1 ≤ M) x, mul_zero]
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
            simp only [hx0, ↓reduceIte, zero_mul, hxc]
            have hnot : ¬ (2 ≤ c.val ∧ (0 : ℕ) + 1 = c.val) := by omega
            simp only [hnot, ↓reduceIte, add_zero]
          · by_cases hxc : x = c
            · subst hxc
              have hnot2 : ¬ (2 ≤ x.val ∧ x.val + 1 = x.val) := by omega
              simp only [hx0, ↓reduceIte, hnot2, add_zero]
              split_ifs with hnext h2
              · exact absurd h2 (Fin.ne_of_val_ne (by simp))
              · simp only [add_zero]
              · simp only [add_zero]
            · have hnot1 : ¬ (c = x) := fun h ↦ hxc h.symm
              by_cases hstep : 2 ≤ c.val ∧ x.val + 1 = c.val
              · have hlt : x.val + 1 < M := hstep.2 ▸ c.isLt
                have hceq : c = ⟨x.val + 1, hlt⟩ := Fin.ext hstep.2.symm
                have hxval : c.val - 1 = x.val := by omega
                simp only [hx0, ↓reduceIte, hnot1, hstep, hxc, zero_add, hxval]
                simp only [hceq, hlt, ↓reduceDIte, and_self, ↓reduceIte]
              · have hnot_step : ∀ h : x.val + 1 < M, c ≠ ⟨x.val + 1, h⟩ := fun h heq ↦ by
                  have hv := congrArg Fin.val heq
                  dsimp at hv
                  exact hstep ⟨by omega, hv.symm⟩
                simp only [hx0, ↓reduceIte, hnot1, hxc, hstep, zero_add, add_zero]
                split_ifs with hnext h2
                · exact absurd h2 (hnot_step hnext)
                · simp
                · simp
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      by_cases hc1 : c.val = 1
      · have hnot : ∀ x : Fin M, ¬ (2 ≤ c.val ∧ x.val + 1 = c.val) := fun _ h ↦ by omega
        simp only [hnot, ↓reduceIte, Finset.sum_const_zero, add_zero]
        conv_rhs => rw [inStageProb_succ]
        rw [hc1, clockTimeDist_one, PMF.pure_apply]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ENNReal.toReal_zero,
          add_zero]
        ring
      · have hc2 : 2 ≤ c.val := by omega
        have hcm1 : c.val - 1 < M := by omega
        have hsnd : (∑ x : Fin M, if 2 ≤ c.val ∧ x.val + 1 = c.val then
            inStageProb (c.val - 1) (s + 1) * (2 : ℝ) ^ (-((c.val - 1 : ℕ) : ℤ)) else 0) =
            inStageProb (c.val - 1) (s + 1) * (2 : ℝ) ^ (-((c.val - 1 : ℕ) : ℤ)) := by
          rw [Finset.sum_eq_single ⟨c.val - 1, hcm1⟩ (fun x _ hx ↦ by
            have hne : ¬ (2 ≤ c.val ∧ x.val + 1 = c.val) := fun h ↦
              hx (Fin.ext (by dsimp; omega))
            simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [hc2, show c.val - 1 + 1 = c.val by omega]
        rw [hsnd]
        conv_rhs => rw [inStageProb_succ]
        have hct : (clockTimeDist c.val (s + 2)).toReal =
            (2 : ℝ) ^ (-((c.val - 1 : ℕ) : ℤ)) * inStageProb (c.val - 1) (s + 1) := by
          have hce : c.val = (c.val - 1) + 1 := by omega
          conv_lhs => rw [hce, clockTimeDist_succ_toReal (by omega : 1 ≤ c.val - 1) (s + 1)]
        rw [hct]
        ring

private lemma clkAlive_exit_eq_clockTimeDist {M : ℕ} (hM : 2 ≤ M) (s : ℕ) :
    ∑ c : Fin M, (clkInitVec M ᵥ* (clkStayKernel M) ^ s) c * clkExitVec M c =
      (clockTimeDist M (s + 2)).toReal := by
  have hterm : ∀ c : Fin M,
      (clkInitVec M ᵥ* (clkStayKernel M) ^ s) c * clkExitVec M c =
      if c = ⟨M - 1, by omega⟩ then
        inStageProb (M - 1) (s + 1) * (2 : ℝ) ^ (-((M - 1 : ℕ) : ℤ)) else 0 := fun c ↦ by
    rw [clkInitVec_vecMul_clkStayKernel_pow hM s c, clkExitVec_def]
    by_cases htop : c = ⟨M - 1, by omega⟩
    · subst htop
      have hne0 : (M - 1 : ℕ) ≠ 0 := by omega
      have hsum : (M - 1) + 1 = M := by omega
      simp [hne0, hsum]
    · have hne : c.val + 1 ≠ M := fun h ↦ htop (Fin.ext (by dsimp; omega))
      simp [htop, hne]
  simp_rw [hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hMeq : M = (M - 1) + 1 := by omega
  conv_rhs => rw [hMeq, clockTimeDist_succ_toReal (by omega : 1 ≤ M - 1) (s + 1)]
  ring

end ClockRenewal

/-! ### 3. Block-Renewal Factorization and Exit Distribution -/

section EpochRenewalTheorem

private theorem entEpochStayKernel_pow_u0_eq {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    [NeZero (clockStates n c)] (p : PMF (Fin n)) (s : ℕ)
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    ((entEpochStayKernel hn hc p) ^ (s + 1)) (entInitEpochU hn hc) u =
      (p u.1).toReal *
        ((clkInitVec (clockStates n c) ᵥ* (clkStayKernel (clockStates n c)) ^ s) u.2.1) *
        (truncWinCounterDist (clockStates n c) (s + 1) (p u.1).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p u.1) u.2.2).toReal := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  induction s generalizing u with
  | zero =>
    rw [pow_one, pow_zero, Matrix.vecMul_one, entEpochStayKernel_apply, entInitEpochU_def]
    dsimp only
    rw [truncWinCounterDist_one hM2, PMF.pure_apply, clkInitVec_def]
    simp only [↓reduceIte]
    by_cases hcnt : u.2.2 = ⟨1, by omega⟩
    · simp only [hcnt, ↓reduceIte, ENNReal.toReal_one, mul_one]
      by_cases hclk1 : u.2.1 = ⟨1, by omega⟩
      · simp [hclk1]
      · have hv1 : u.2.1.val ≠ 1 := fun h ↦ hclk1 (Fin.ext h)
        by_cases h2M : 2 < clockStates n c
        · by_cases hclk2 : u.2.1 = ⟨2, h2M⟩
          · simp [h2M, hclk2]
          · have hv2 : u.2.1.val ≠ 2 := fun h ↦ hclk2 (Fin.ext h)
            simp [hclk1, hv1, h2M, hclk2, hv2]
        · simp [hclk1, hv1, h2M]
    · simp [hcnt]
  | succ s ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    have hterm : ∀ w : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
        ((p w.1).toReal *
          ((clkInitVec (clockStates n c) ᵥ* (clkStayKernel (clockStates n c)) ^ s) w.2.1) *
          (truncWinCounterDist (clockStates n c) (s + 1) (p w.1).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p w.1) w.2.2).toReal) *
          entEpochStayKernel hn hc p w u =
        (if w.1 = u.1 then
          ((p u.1).toReal *
            (((clkInitVec (clockStates n c) ᵥ* (clkStayKernel (clockStates n c)) ^ s) w.2.1) *
              clkStayKernel (clockStates n c) w.2.1 u.2.1)) *
            ((truncWinCounterDist (clockStates n c) (s + 1) (p u.1).toReal
              ENNReal.toReal_nonneg (toReal_coe_le_one p u.1) w.2.2).toReal *
              (entNextCntPMF hM2 p u.1 w.2.2 u.2.2).toReal)
        else 0) := fun w ↦ by
      rw [entEpochStayKernel_apply]
      by_cases hw0 : w.2.1.val = 0
      · rw [clkInitVec_vecMul_clkStayKernel_pow hM2 s w.2.1]
        simp only [hw0, ↓reduceIte, mul_zero, zero_mul, ite_self]
      · simp only [hw0, ↓reduceIte]
        by_cases hwx : w.1 = u.1
        · rw [hwx]
          simp only [↓reduceIte, one_mul]
          ring
        · have hux : ¬ (u.1 = w.1) := fun h ↦ hwx h.symm
          simp [hwx, hux]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    have hcollapse : (∑ x : Fin n, ∑ ck : Fin (clockStates n c) × Fin (2 * clockStates n c),
        if x = u.1 then
          ((p u.1).toReal *
            (((clkInitVec (clockStates n c) ᵥ* (clkStayKernel (clockStates n c)) ^ s) ck.1) *
              clkStayKernel (clockStates n c) ck.1 u.2.1)) *
            ((truncWinCounterDist (clockStates n c) (s + 1) (p u.1).toReal
              ENNReal.toReal_nonneg (toReal_coe_le_one p u.1) ck.2).toReal *
              (entNextCntPMF hM2 p u.1 ck.2 u.2.2).toReal)
        else 0) =
        (p u.1).toReal *
          (∑ c' : Fin (clockStates n c),
            (clkInitVec (clockStates n c) ᵥ* (clkStayKernel (clockStates n c)) ^ s) c' *
              clkStayKernel (clockStates n c) c' u.2.1) *
          (∑ k' : Fin (2 * clockStates n c),
            (truncWinCounterDist (clockStates n c) (s + 1) (p u.1).toReal
              ENNReal.toReal_nonneg (toReal_coe_le_one p u.1) k').toReal *
              (entNextCntPMF hM2 p u.1 k' u.2.2).toReal) := by
      rw [Fintype.sum_eq_single u.1 (fun x hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx])]
      simp only [↓reduceIte]
      rw [Fintype.sum_prod_type]
      have hpull_c : ∀ c' : Fin (clockStates n c),
          (∑ k' : Fin (2 * clockStates n c),
            ((p u.1).toReal *
              (((clkInitVec (clockStates n c) ᵥ* (clkStayKernel (clockStates n c)) ^ s) c') *
                clkStayKernel (clockStates n c) c' u.2.1)) *
              ((truncWinCounterDist (clockStates n c) (s + 1) (p u.1).toReal
                ENNReal.toReal_nonneg (toReal_coe_le_one p u.1) k').toReal *
                (entNextCntPMF hM2 p u.1 k' u.2.2).toReal)) =
          ((p u.1).toReal *
            (((clkInitVec (clockStates n c) ᵥ* (clkStayKernel (clockStates n c)) ^ s) c') *
              clkStayKernel (clockStates n c) c' u.2.1)) *
            (∑ k' : Fin (2 * clockStates n c),
              (truncWinCounterDist (clockStates n c) (s + 1) (p u.1).toReal
                ENNReal.toReal_nonneg (toReal_coe_le_one p u.1) k').toReal *
                (entNextCntPMF hM2 p u.1 k' u.2.2).toReal) := fun c' ↦
        (Finset.mul_sum _ _ _).symm
      simp_rw [hpull_c, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hcollapse, ← truncWinCounterDist_succ hM2 p u.1 (by omega : 1 ≤ s + 1) u.2.2]
    congr 1
    congr 1
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    rfl

private lemma toReal_infCounterEpochDist_eq_tsum {n M : ℕ} (_hM : 2 ≤ M) (p : PMF (Fin n))
    (k : ℕ) :
    (infCounterEpochDist M p k).toReal =
      ∑' m : ℕ, (clockTimeDist M m).toReal * ∑ x : Fin n, (p x).toReal *
        (((windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)).bind
          flajoletDist) k).toReal := by
  have hts_enn : infCounterEpochDist M p k =
      ∑' m : ℕ, clockTimeDist M m * ∑ x : Fin n, p x *
        ((windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)).bind
          flajoletDist) k := by
    rw [infCounterEpochDist_def, PMF.bind_apply, tsum_fintype]
    have hsplit : ∀ x : Fin n,
        p x * ((epochCountDist M p x).bind flajoletDist) k =
          ∑' m : ℕ, clockTimeDist M m * (p x *
            ((windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)).bind
              flajoletDist) k) := fun x ↦ by
      rw [PMF.bind_apply, epochCountDist_def]
      simp_rw [PMF.bind_apply]
      have hmul : ∀ j : ℕ,
          (∑' m : ℕ, clockTimeDist M m * windowCountPMF m (p x).toReal
            ENNReal.toReal_nonneg (toReal_coe_le_one p x) j) * flajoletDist j k =
          ∑' m : ℕ, clockTimeDist M m * (windowCountPMF m (p x).toReal
            ENNReal.toReal_nonneg (toReal_coe_le_one p x) j * flajoletDist j k) := fun _ ↦ by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun _ ↦ mul_assoc _ _ _
      simp_rw [hmul]
      rw [tsum_comm, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [ENNReal.tsum_mul_left, mul_left_comm]
    simp_rw [hsplit]
    have hcomm : (∑ x : Fin n, ∑' m : ℕ, clockTimeDist M m * (p x *
        ((windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)).bind
          flajoletDist) k)) =
        ∑' m : ℕ, ∑ x : Fin n, clockTimeDist M m * (p x *
          ((windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)).bind
            flajoletDist) k) := by
      clear hsplit
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ih]
    rw [hcomm]
    exact tsum_congr fun m ↦ by rw [← Finset.mul_sum]
  rw [hts_enn]
  have hne_top : ∀ m : ℕ, clockTimeDist M m * ∑ x : Fin n, p x *
      ((windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)).bind
        flajoletDist) k ≠ ⊤ := fun m ↦ by
    refine ENNReal.mul_ne_top (PMF.apply_ne_top _ m) ?_
    exact ENNReal.sum_ne_top.mpr fun x _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top p x) (PMF.apply_ne_top _ k)
  rw [ENNReal.tsum_toReal_eq hne_top]
  refine tsum_congr fun m ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun x _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top p x) (PMF.apply_ne_top _ k))]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- **Exact epoch exit distribution (`sum_entEpochMu_mul_exit`)**:
under the renewal measure `entEpochMu`, the total epoch exit probability at non-saturating
counter state `k` (`1 ≤ k.val`) equals `(infCounterEpochDist M p k.val).toReal`, and at the
saturation state `k.val = 0` equals `1 - truncCounterProbLt M p`. -/
theorem sum_entEpochMu_mul_exit {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (k : Fin (2 * clockStates n c)) :
    (1 ≤ k.val →
      ∑ u, entEpochMu hn hc p u * entEpochExitKernel hn hc p k u =
        (infCounterEpochDist (clockStates n c) p k.val).toReal) ∧
    (k.val = 0 →
      ∑ u, entEpochMu hn hc p u * entEpochExitKernel hn hc p k u =
        1 - truncCounterProbLt (clockStates n c) p) := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  have : NeZero (clockStates n c) := ⟨by omega⟩
  have hpos_part : ∀ k' : Fin (2 * clockStates n c), 1 ≤ k'.val →
      ∑ u, entEpochMu hn hc p u * entEpochExitKernel hn hc p k' u =
        (infCounterEpochDist (clockStates n c) p k'.val).toReal := by
    intro k' hk'
    let Q := entEpochStayKernel hn hc p
    let u₀ := entInitEpochU hn hc
    have hhs_u : ∀ u, HasSum (fun t : ℕ ↦ (Q ^ t) u₀ u * entEpochExitKernel hn hc p k' u)
        (entEpochMu hn hc p u * entEpochExitKernel hn hc p k' u) := fun u ↦
      (entEpochMu_hasSum_pow hn hc p u).mul_right _
    have hhs_sum : HasSum
        (fun t : ℕ ↦ ∑ u, (Q ^ t) u₀ u * entEpochExitKernel hn hc p k' u)
        (∑ u, entEpochMu hn hc p u * entEpochExitKernel hn hc p k' u) :=
      hasSum_sum fun u _ ↦ hhs_u u
    have hstep_t : ∀ t : ℕ,
        (∑ u, (Q ^ t) u₀ u * entEpochExitKernel hn hc p k' u) =
        (clockTimeDist (clockStates n c) (t + 1)).toReal * ∑ x : Fin n, (p x).toReal *
          (((windowCountPMF (t + 1) (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x)).bind flajoletDist) k'.val).toReal := by
      have htrunc_eq : ∀ (m : ℕ) (x : Fin n),
          (truncWinCounterDist (clockStates n c) m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x) k').toReal =
          (((windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x)).bind flajoletDist) k'.val).toReal := fun m x ↦ by
        rw [truncWinCounterDist_def, PMF.map_apply, tsum_eq_single k'.val (fun j hj ↦ by
          have hne : k' ≠ clampCnt (clockStates n c) j := fun h ↦
            hj ((clampCnt_eq_of_pos_lt k' hk').mp h.symm)
          simp [hne])]
        simp [clampCnt_of_lt k'.isLt]
      intro t
      rcases t with _ | s
      · rw [pow_zero]
        have h0 : (∑ u, (1 : Matrix _ _ ℝ) u₀ u * entEpochExitKernel hn hc p k' u) =
            entEpochExitKernel hn hc p k' u₀ := by
          rw [Fintype.sum_eq_single u₀ (fun u hu ↦ by simp [hu.symm])]
          simp
        rw [h0]
        dsimp only [u₀]
        rw [entEpochExitKernel_apply, entInitEpochU_def]
        dsimp only
        simp only [↓reduceIte]
        have hwin1 : ∀ x : Fin n,
            (((windowCountPMF 1 (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)).bind
              flajoletDist) k'.val).toReal = if k' = ⟨1, by omega⟩ then 1 else 0 := fun x ↦ by
          rw [← htrunc_eq 1 x, truncWinCounterDist_one hM2, PMF.pure_apply]
          by_cases h1 : k' = ⟨1, by omega⟩ <;> simp [h1]
        simp_rw [hwin1, ← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
        have hclk1 : (clockTimeDist (clockStates n c) 1).toReal =
            if 2 < clockStates n c then 0 else 1 / 2 := by
          by_cases h2M : 2 < clockStates n c
          · simp only [h2M, ↓reduceIte]
            rw [clockTimeDist_eq_zero_of_lt (by omega : 1 < clockStates n c - 1),
              ENNReal.toReal_zero]
          · have hMeq : clockStates n c = 2 := by omega
            simp only [h2M, ↓reduceIte]
            rw [hMeq, clockTimeDist_succ_toReal (by omega : 1 ≤ 1) 0, inStageProb_def,
              Finset.sum_range_one, clockTimeDist_one, PMF.pure_apply]
            norm_num
        rw [hclk1]
        split_ifs <;> ring
      · have hterm_u : ∀ u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
            (Q ^ (s + 1)) u₀ u * entEpochExitKernel hn hc p k' u =
            (clkInitVec (clockStates n c) ᵥ* (clkStayKernel (clockStates n c)) ^ s) u.2.1 *
              clkExitVec (clockStates n c) u.2.1 *
              ((p u.1).toReal *
                ((truncWinCounterDist (clockStates n c) (s + 1) (p u.1).toReal
                  ENNReal.toReal_nonneg (toReal_coe_le_one p u.1) u.2.2).toReal *
                  (entNextCntPMF hM2 p u.1 u.2.2 k').toReal)) := fun u ↦ by
          dsimp [Q, u₀]
          rw [entEpochStayKernel_pow_u0_eq hn hc p s u, entEpochExitKernel_apply]
          by_cases hu0 : u.2.1.val = 0
          · rw [clkInitVec_vecMul_clkStayKernel_pow hM2 s u.2.1]
            simp [hu0]
          · simp only [hu0, ↓reduceIte]
            ring
        simp_rw [hterm_u]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hpull_x : ∀ x : Fin n,
            (∑ c' : Fin (clockStates n c), ∑ j : Fin (2 * clockStates n c),
              (clkInitVec (clockStates n c) ᵥ* (clkStayKernel (clockStates n c)) ^ s) c' *
                clkExitVec (clockStates n c) c' *
                ((p x).toReal *
                  ((truncWinCounterDist (clockStates n c) (s + 1) (p x).toReal
                    ENNReal.toReal_nonneg (toReal_coe_le_one p x) j).toReal *
                    (entNextCntPMF hM2 p x j k').toReal))) =
            (∑ c' : Fin (clockStates n c),
              (clkInitVec (clockStates n c) ᵥ* (clkStayKernel (clockStates n c)) ^ s) c' *
                clkExitVec (clockStates n c) c') *
              ((p x).toReal *
                (∑ j : Fin (2 * clockStates n c),
                  (truncWinCounterDist (clockStates n c) (s + 1) (p x).toReal
                    ENNReal.toReal_nonneg (toReal_coe_le_one p x) j).toReal *
                    (entNextCntPMF hM2 p x j k').toReal)) := fun x ↦ by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [hpull_x, ← Finset.mul_sum, clkAlive_exit_eq_clockTimeDist hM2 s]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← truncWinCounterDist_succ hM2 p x (by omega : 1 ≤ s + 1) k', htrunc_eq (s + 2) x]
    have hhs_shift : HasSum
        (fun m : ℕ ↦ (clockTimeDist (clockStates n c) m).toReal * ∑ x : Fin n, (p x).toReal *
          (((windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x)).bind flajoletDist) k'.val).toReal)
        (∑ u, entEpochMu hn hc p u * entEpochExitKernel hn hc p k' u) := by
      have h0 : (clockTimeDist (clockStates n c) 0).toReal * ∑ x : Fin n, (p x).toReal *
          (((windowCountPMF 0 (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x)).bind flajoletDist) k'.val).toReal = 0 := by
        rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < clockStates n c - 1),
          ENNReal.toReal_zero, zero_mul]
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0, sub_zero]
      exact hhs_sum.congr_fun fun t ↦ (hstep_t t).symm
    rw [← hhs_shift.tsum_eq, toReal_infCounterEpochDist_eq_tsum hM2 p k'.val]
  refine ⟨hpos_part k, fun hk0 ↦ ?_⟩
  have hsum_all : ∑ j : Fin (2 * clockStates n c),
      ∑ u, entEpochMu hn hc p u * entEpochExitKernel hn hc p j u = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact sum_entEpochMu_mul_sum_exit_eq_one hn hc p
  let j0 : Fin (2 * clockStates n c) := ⟨0, by omega⟩
  have hk_eq : k = j0 := Fin.ext hk0
  rw [hk_eq]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)] at hsum_all
  have herase : (∑ j ∈ Finset.univ.erase j0,
      ∑ u, entEpochMu hn hc p u * entEpochExitKernel hn hc p j u) =
      truncCounterProbLt (clockStates n c) p := by
    have hterm : ∀ j ∈ Finset.univ.erase j0,
        (∑ u, entEpochMu hn hc p u * entEpochExitKernel hn hc p j u) =
          (infCounterEpochDist (clockStates n c) p j.val).toReal := fun j hj ↦ by
      have hne : j ≠ j0 := Finset.ne_of_mem_erase hj
      have hj1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr (fun h ↦ hne (Fin.ext h))
      exact hpos_part j hj1
    rw [Finset.sum_congr rfl hterm, truncCounterProbLt_def]
    rw [← Finset.add_sum_erase (Finset.range (2 * clockStates n c))
      (fun m ↦ (infCounterEpochDist (clockStates n c) p m).toReal)
      (Finset.mem_range.mpr (by omega : 0 < 2 * clockStates n c))]
    rw [infCounterEpochDist_zero hM2 p, ENNReal.toReal_zero, zero_add]
    refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
    · intro j hj
      have hne : j ≠ j0 := Finset.ne_of_mem_erase hj
      exact Finset.mem_erase.mpr ⟨fun h ↦ hne (Fin.ext h), Finset.mem_range.mpr j.isLt⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro m hm
      rw [Finset.mem_erase, Finset.mem_range] at hm
      exact ⟨⟨m, hm.2⟩, Finset.mem_erase.mpr ⟨fun h ↦ hm.1 (congrArg Fin.val h),
        Finset.mem_univ _⟩, rfl⟩
    · intro _ _; rfl
  linarith

private lemma samaniegoMatrix_affine {S_b : ℕ} (p : ℝ) (sb sb' : Fin S_b) :
    samaniegoMatrix S_b p sb sb' =
      (1 - p) * samaniegoMatrix S_b 0 sb sb' + p * samaniegoMatrix S_b 1 sb sb' := by
  rw [samaniegoMatrix_apply, samaniegoMatrix_apply, samaniegoMatrix_apply]
  split_ifs <;> ring

/-- Exact identity connecting the weighted epoch-exit bias operator to `epochBiasMatrix`:
`∑ u, μ(u) * ∑ k, R(k, u) * B_k = epochBiasMatrix S_b q θ` where `q = truncCounterProbLt M p`
and `θ = cleanBiasParam M p`. -/
theorem sum_exit_smul_bias_eq_epochBiasMatrix {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) (S_b : ℕ) (sb sb' : Fin S_b) :
    ∑ u, entEpochMu hn hc p u * ∑ k : Fin (2 * clockStates n c),
      entEpochExitKernel hn hc p k u * entEpochBiasKernel (clockStates n c) S_b k sb sb' =
    epochBiasMatrix S_b (truncCounterProbLt (clockStates n c) p)
      (cleanBiasParam (clockStates n c) p) sb sb' := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  let M := clockStates n c
  let q := truncCounterProbLt M p
  let θ := cleanBiasParam M p
  have hswap : (∑ u, entEpochMu hn hc p u * ∑ k : Fin (2 * M),
      entEpochExitKernel hn hc p k u * entEpochBiasKernel M S_b k sb sb') =
      ∑ k : Fin (2 * M), (∑ u, entEpochMu hn hc p u * entEpochExitKernel hn hc p k u) *
        entEpochBiasKernel M S_b k sb sb' := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hswap]
  let k0 : Fin (2 * M) := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
  have h0_term : (∑ u, entEpochMu hn hc p u * entEpochExitKernel hn hc p k0 u) *
      entEpochBiasKernel M S_b k0 sb sb' =
      if sb = sb' then 1 - q else 0 := by
    rw [(sum_entEpochMu_mul_exit hn hc p k0).2 rfl, entEpochBiasKernel_def]
    simp only [k0, ↓reduceIte, Matrix.one_apply]
    dsimp only [q]
    split_ifs <;> ring
  have hpos_term : ∀ k ∈ Finset.univ.erase k0,
      (∑ u, entEpochMu hn hc p u * entEpochExitKernel hn hc p k u) *
        entEpochBiasKernel M S_b k sb sb' =
      (infCounterEpochDist M p k.val).toReal *
        ((k.val : ℝ) / (2 * (M : ℝ)) * samaniegoMatrix S_b 0 sb sb' +
          (1 - (k.val : ℝ) / (2 * (M : ℝ))) * samaniegoMatrix S_b 1 sb sb') := by
    intro k hk
    have hne : k ≠ k0 := Finset.ne_of_mem_erase hk
    have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr (fun h ↦ hne (Fin.ext h))
    rw [(sum_entEpochMu_mul_exit hn hc p k).1 hk1, entEpochBiasKernel_def]
    simp only [show k.val ≠ 0 by omega, ↓reduceIte]
    rw [samaniegoMatrix_affine]
    congr 1
    ring
  rw [h0_term, Finset.sum_congr rfl hpos_term]
  have hsum_erase_eq : ∀ f : ℕ → ℝ, f 0 = 0 →
      (∑ k ∈ Finset.univ.erase k0, f k.val) = ∑ m ∈ Finset.range (2 * M), f m := by
    intro f hf0
    have hmem0 : 0 ∈ Finset.range (2 * M) := Finset.mem_range.mpr (by omega : 0 < 2 * M)
    rw [← Finset.add_sum_erase (Finset.range (2 * M)) f hmem0, hf0, zero_add]
    refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ ?_
    · intro k hk
      have hne : k ≠ k0 := Finset.ne_of_mem_erase hk
      exact Finset.mem_erase.mpr ⟨fun h ↦ hne (Fin.ext h), Finset.mem_range.mpr k.isLt⟩
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro m hm
      rw [Finset.mem_erase, Finset.mem_range] at hm
      exact ⟨⟨m, hm.2⟩, Finset.mem_erase.mpr ⟨fun h ↦ hm.1 (congrArg Fin.val h),
        Finset.mem_univ _⟩, rfl⟩
    · intro _ _; rfl
  have hsplit_sum :
      (∑ k ∈ Finset.univ.erase k0, (infCounterEpochDist M p k.val).toReal *
        ((k.val : ℝ) / (2 * (M : ℝ)) * samaniegoMatrix S_b 0 sb sb' +
          (1 - (k.val : ℝ) / (2 * (M : ℝ))) * samaniegoMatrix S_b 1 sb sb')) =
      (∑ k ∈ Finset.univ.erase k0, (infCounterEpochDist M p k.val).toReal *
        ((k.val : ℝ) / (2 * (M : ℝ)))) * samaniegoMatrix S_b 0 sb sb' +
      (∑ k ∈ Finset.univ.erase k0, (infCounterEpochDist M p k.val).toReal *
        (1 - (k.val : ℝ) / (2 * (M : ℝ)))) * samaniegoMatrix S_b 1 sb sb' := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [hsplit_sum]
  have hf0_a :
      (infCounterEpochDist M p 0).toReal * (((0 : ℕ) : ℝ) / (2 * (M : ℝ))) = 0 := by simp
  have hf0_b :
      (infCounterEpochDist M p 0).toReal * (1 - ((0 : ℕ) : ℝ) / (2 * (M : ℝ))) = 0 := by
    rw [infCounterEpochDist_zero hM2 p, ENNReal.toReal_zero, zero_mul]
  rw [hsum_erase_eq (fun m ↦ (infCounterEpochDist M p m).toReal * ((m : ℝ) / (2 * (M : ℝ))))
      hf0_a,
    hsum_erase_eq (fun m ↦ (infCounterEpochDist M p m).toReal * (1 - (m : ℝ) / (2 * (M : ℝ))))
      hf0_b]
  have hnum : (∑ m ∈ Finset.range (2 * M),
      (infCounterEpochDist M p m).toReal * ((m : ℝ) / (2 * (M : ℝ)))) =
      q * (1 - θ) := by
    have heq : (∑ m ∈ Finset.range (2 * M),
        (infCounterEpochDist M p m).toReal * ((m : ℝ) / (2 * (M : ℝ)))) =
        (∑ m ∈ Finset.range (2 * M), (m : ℝ) * (infCounterEpochDist M p m).toReal) /
          (2 * (M : ℝ)) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    by_cases hq0 : q = 0
    · have hq0' : truncCounterProbLt M p = 0 := hq0
      have hterm0 : ∀ m ∈ Finset.range (2 * M), (infCounterEpochDist M p m).toReal = 0 := by
        rw [truncCounterProbLt_def] at hq0'
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hq0'
      rw [Finset.sum_eq_zero fun m hm ↦ by rw [hterm0 m hm, mul_zero], zero_div, hq0, zero_mul]
    · dsimp only [q, θ]
      rw [cleanBiasParam_def, truncCounterExpect_def]
      dsimp only [q] at hq0
      field_simp [hq0]
      ring
  have hrem : (∑ m ∈ Finset.range (2 * M),
      (infCounterEpochDist M p m).toReal * (1 - (m : ℝ) / (2 * (M : ℝ)))) =
      q * θ := by
    have hq_eq : ∑ m ∈ Finset.range (2 * M), (infCounterEpochDist M p m).toReal = q :=
      (truncCounterProbLt_def M p).symm
    have hrew : ∀ m ∈ Finset.range (2 * M),
        (infCounterEpochDist M p m).toReal * (1 - (m : ℝ) / (2 * (M : ℝ))) =
        (infCounterEpochDist M p m).toReal -
          (infCounterEpochDist M p m).toReal * ((m : ℝ) / (2 * (M : ℝ))) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, hq_eq, hnum]
    ring
  rw [hnum, hrem, epochBiasMatrix_apply, samaniegoMatrix_affine θ sb sb']
  ring

end EpochRenewalTheorem

end Papers.arxiv_2406_06312

end
