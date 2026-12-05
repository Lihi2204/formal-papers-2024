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

public import Papers.arxiv_2406_06312.ClockConcentration
public import Papers.arxiv_2406_06312.Defs
public import Papers.arxiv_2406_06312.FlajoletAsymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Epoch Window Distributions and Small-Ratio Log Bound (`lem:smallratio`)

Foundational single-epoch distributions and small-ratio analysis (Section 3.3) in Tomer Berg,
Or Ordentlich, and Ofer Shayevitz, *Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

- `windowCountPMF`, `epochCountDist`, `infCounterEpochDist`: distributions of
  `N_X | (X = x, N = m)`, marginal `N_x | X = x`, and unconditional `C_{N_X}^∞` over an epoch
  `N ~ clockTimeDist M`.
- `logRatioExpect`, `lem_smallratio_general`, `lem_smallratio`:
  `0 ≤ E[log₂(N_X / (N · p_X))] ≤ |X| · E[N⁻¹] ≤ (e + 1) n^{-(c-1)+v_n(1)}`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

open Filter MeasureTheory Set

namespace Papers.arxiv_2406_06312

/-! ### 1. Window-Count and Morris-Counter Epoch Distributions -/

section EpochDistributions

lemma toReal_coe_le_one {X : Type*} (p : PMF X) (x : X) : (p x).toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p x)

/-- Binomial weight of `1 + Bin(m - 1, px)` at `j : ℕ` (Dirac at `1` when `m = 0`). -/
def windowCountWeight (m : ℕ) (px : ℝ) (j : ℕ) : ℝ :=
  if m = 0 then (if j = 1 then 1 else 0)
  else if 1 ≤ j ∧ j ≤ m then
    ((m - 1).choose (j - 1) : ℝ) * px ^ (j - 1) * (1 - px) ^ (m - j)
  else 0

lemma windowCountWeight_def (m : ℕ) (px : ℝ) (j : ℕ) :
    windowCountWeight m px j =
      if m = 0 then (if j = 1 then 1 else 0)
      else if 1 ≤ j ∧ j ≤ m then
        ((m - 1).choose (j - 1) : ℝ) * px ^ (j - 1) * (1 - px) ^ (m - j)
      else 0 := by
  rfl

lemma windowCountWeight_nonneg {m : ℕ} {px : ℝ} (h0 : 0 ≤ px) (h1 : px ≤ 1) (j : ℕ) :
    0 ≤ windowCountWeight m px j := by
  unfold windowCountWeight
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))
      (pow_nonneg (sub_nonneg.mpr h1) _)
  · exact le_rfl

private lemma sum_binom_range_eq_one (m : ℕ) (hm : 1 ≤ m) (px : ℝ) :
    ∑ k ∈ Finset.range m, ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) = 1 := by
  have hm_eq : m = (m - 1) + 1 := by omega
  calc ∑ k ∈ Finset.range m, ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k)
      = ∑ k ∈ Finset.range ((m - 1) + 1),
          px ^ k * (1 - px) ^ (m - 1 - k) * ((m - 1).choose k : ℝ) := by
        rw [← hm_eq]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (px + (1 - px)) ^ (m - 1) := (add_pow px (1 - px) (m - 1)).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

lemma sum_windowCountWeight_eq_one (m : ℕ) (px : ℝ) :
    ∑ j ∈ Finset.Icc 1 (max 1 m), windowCountWeight m px j = 1 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [windowCountWeight]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rw [Nat.max_eq_right hm]
    have hbij :
        ∑ j ∈ Finset.Icc 1 m, windowCountWeight m px j =
          ∑ k ∈ Finset.range m,
            ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj
        simp only [windowCountWeight, hm0, ↓reduceIte, hj.1, hj.2, and_self]
        congr 2; omega
    rw [hbij, sum_binom_range_eq_one m hm px]

/-- Distribution of `1 + Bin(m - 1, px)` supported on `{1, ..., max 1 m}`. For `m = 0`, returns
`PMF.pure 1`. -/
def windowCountPMF (m : ℕ) (px : ℝ) (h0 : 0 ≤ px) (h1 : px ≤ 1) : PMF ℕ :=
  PMF.ofFinset
    (fun j ↦ ENNReal.ofReal (windowCountWeight m px j))
    (Finset.Icc 1 (max 1 m))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ windowCountWeight_nonneg h0 h1 j),
        sum_windowCountWeight_eq_one, ENNReal.ofReal_one])
    (fun j hj ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
      have hz : windowCountWeight m px j = 0 := by
        unfold windowCountWeight
        split_ifs with hm hjm
        · subst hm; rcases hj with h | h <;> simp at h <;> omega
        · rfl
        · rcases hj with h | h
          · omega
          · have hle : m ≤ max 1 m := le_max_right 1 m; omega
        · rfl
      rw [hz, ENNReal.ofReal_zero])

lemma windowCountPMF_def (m : ℕ) (px : ℝ) (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    windowCountPMF m px h0 h1 =
      PMF.ofFinset
        (fun j ↦ ENNReal.ofReal (windowCountWeight m px j))
        (Finset.Icc 1 (max 1 m))
        (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ windowCountWeight_nonneg h0 h1 j),
            sum_windowCountWeight_eq_one, ENNReal.ofReal_one])
        (fun j hj ↦ by
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
          have hz : windowCountWeight m px j = 0 := by
            unfold windowCountWeight
            split_ifs with hm hjm
            · subst hm; rcases hj with h | h <;> simp at h <;> omega
            · rfl
            · rcases hj with h | h
              · omega
              · have hle : m ≤ max 1 m := le_max_right 1 m; omega
            · rfl
          rw [hz, ENNReal.ofReal_zero]) := by
  rfl

@[simp, grind =]
lemma windowCountPMF_apply (m : ℕ) (px : ℝ) (h0 : 0 ≤ px) (h1 : px ≤ 1) (j : ℕ) :
    windowCountPMF m px h0 h1 j = ENNReal.ofReal (windowCountWeight m px j) := by
  rfl

lemma windowCountPMF_zero (m : ℕ) (px : ℝ) (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    windowCountPMF m px h0 h1 0 = 0 := by
  rw [windowCountPMF_apply]
  have hz : windowCountWeight m px 0 = 0 := by simp [windowCountWeight]
  rw [hz, ENNReal.ofReal_zero]

lemma windowCountPMF_apply_of_gt {m j : ℕ} (px : ℝ) (h0 : 0 ≤ px) (h1 : px ≤ 1)
    (hj : max 1 m < j) : windowCountPMF m px h0 h1 j = 0 := by
  rw [windowCountPMF_apply]
  have hz : windowCountWeight m px j = 0 := by
    unfold windowCountWeight
    split_ifs with hm hjm
    · omega
    · rfl
    · omega
    · rfl
  rw [hz, ENNReal.ofReal_zero]

lemma windowCountPMF_toReal_succ {m k : ℕ} (hm : 1 ≤ m) (hk : k < m)
    {px : ℝ} (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    (windowCountPMF m px h0 h1 (k + 1)).toReal =
      ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) := by
  rw [windowCountPMF_apply, ENNReal.toReal_ofReal (windowCountWeight_nonneg h0 h1 (k + 1))]
  have hm0 : m ≠ 0 := by omega
  have h1k : 1 ≤ k + 1 := by omega
  have hkm : k + 1 ≤ m := by omega
  have hsub : m - (k + 1) = m - 1 - k := by omega
  simp [windowCountWeight, hm0, h1k, hkm, hsub]

lemma windowCountPMF_toReal_one {m : ℕ} (hm : 1 ≤ m) {px : ℝ} (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    (windowCountPMF m px h0 h1 1).toReal = (1 - px) ^ (m - 1) := by
  rw [windowCountPMF_toReal_succ hm hm h0 h1]
  simp

/-- Marginal epoch count law of `N_x` given `X = x` under clock `clockTimeDist M`. -/
def epochCountDist {X : Type*} (M : ℕ) (p : PMF X) (x : X) : PMF ℕ :=
  (clockTimeDist M).bind fun m ↦
    windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)

lemma epochCountDist_def {X : Type*} (M : ℕ) (p : PMF X) (x : X) :
    epochCountDist M p x =
      (clockTimeDist M).bind fun m ↦
        windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x) := by
  rfl

/-- Unconditional distribution of the infinite-memory Morris counter `C_{N_X}^∞` at the end of a
clock epoch for source distribution `p : PMF X`. -/
def infCounterEpochDist {X : Type*} (M : ℕ) (p : PMF X) : PMF ℕ :=
  p.bind fun x ↦ (epochCountDist M p x).bind flajoletDist

lemma infCounterEpochDist_def {X : Type*} (M : ℕ) (p : PMF X) :
    infCounterEpochDist M p =
      p.bind fun x ↦ (epochCountDist M p x).bind flajoletDist := by
  rfl

private lemma flajoletDist_zero_of_pos {j : ℕ} (hj : 1 ≤ j) : flajoletDist j 0 = 0 := by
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

/-- For `2 ≤ M`, `C_{N_X}^∞ ≥ 1` almost surely (`infCounterEpochDist M p 0 = 0`). -/
theorem infCounterEpochDist_zero {X : Type*} {M : ℕ} (hM : 2 ≤ M) (p : PMF X) :
    infCounterEpochDist M p 0 = 0 := by
  rw [infCounterEpochDist_def, PMF.bind_apply, tsum_eq_zero_iff]
  intro x
  rw [mul_eq_zero]; right
  rw [PMF.bind_apply, tsum_eq_zero_iff]
  intro j
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [mul_eq_zero]; left
    rw [epochCountDist_def, PMF.bind_apply, tsum_eq_zero_iff]
    intro m
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1), zero_mul]
    · rw [windowCountPMF_zero, mul_zero]
  · rw [mul_eq_zero]; right
    exact flajoletDist_zero_of_pos (Nat.one_le_iff_ne_zero.mpr hj0)

private lemma toReal_tsum_pmf_mul {α : Type*} (q : PMF α) (f : α → ℝ≥0∞)
    (hf : ∀ a, f a ≤ 1) :
    (∑' a : α, q a * f a).toReal = ∑' a : α, (q a).toReal * (f a).toReal := by
  have hne : ∀ a : α, q a * f a ≠ ⊤ := fun a ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top q a) (ne_top_of_le_ne_top ENNReal.one_ne_top (hf a))
  rw [ENNReal.tsum_toReal_eq hne]
  exact tsum_congr fun a ↦ ENNReal.toReal_mul

lemma infCounterEpochDist_apply_toReal {X : Type*} [Fintype X] {M : ℕ} (hM : 2 ≤ M)
    (p : PMF X) (k : ℕ) :
    (infCounterEpochDist M p k).toReal =
      ∑ x : X, (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
        ∑ j ∈ Finset.range m,
          (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
            (j + 1)).toReal * (flajoletDist (j + 1) k).toReal := by
  rw [infCounterEpochDist_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p x)
      (PMF.apply_ne_top _ k))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul]
  congr 1
  have heq_enn :
      ((epochCountDist M p x).bind flajoletDist) k =
        ∑' m : ℕ, clockTimeDist M m *
          ∑' j : ℕ, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x) j * flajoletDist j k := by
    rw [PMF.bind_apply]
    simp_rw [epochCountDist_def, PMF.bind_apply]
    have hmul : ∀ j : ℕ,
        (∑' m : ℕ, clockTimeDist M m * windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p x) j) * flajoletDist j k =
        ∑' m : ℕ, clockTimeDist M m * windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p x) j * flajoletDist j k :=
      fun j ↦ ENNReal.tsum_mul_right.symm
    simp_rw [hmul]
    rw [tsum_comm]
    refine tsum_congr fun m ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun j ↦ by ring
  rw [heq_enn, toReal_tsum_pmf_mul _ _ (fun m ↦ by
    calc (∑' j : ℕ, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p x) j * flajoletDist j k)
        ≤ ∑' j : ℕ, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x) j * 1 := tsum_le_tsum fun j ↦
          mul_le_mul_of_nonneg_left (PMF.coe_le_one _ k) zero_le
      _ = 1 := by simp_rw [mul_one]; exact PMF.tsum_coe _)]
  refine tsum_congr fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    congr 1
    rw [toReal_tsum_pmf_mul _ _ (fun j ↦ PMF.coe_le_one _ k),
      tsum_eq_sum (s := Finset.Icc 1 m) (fun j hj ↦ ?_)]
    · refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hj_eq : j - 1 + 1 = j := by omega
        rw [hj_eq]
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
      rcases hj with h0 | hgt
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [windowCountPMF_zero, ENNReal.toReal_zero, zero_mul]
      · have hmax : max 1 m < j := by rw [Nat.max_eq_right hm]; exact hgt
        rw [windowCountPMF_apply_of_gt _ _ _ hmax, ENNReal.toReal_zero, zero_mul]

end EpochDistributions

/-! ### 2. Lemma `lem:smallratio`: Binomial Identities and Log-Ratio Expectation -/

section SmallRatio

private lemma sum_binom_mul_inv {m : ℕ} (hm : 1 ≤ m) {px : ℝ} (hpx : 0 < px) :
    ∑ k ∈ Finset.range m,
      ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) * (1 / ((k + 1 : ℕ) : ℝ)) =
      (1 - (1 - px) ^ m) / ((m : ℝ) * px) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden : (m : ℝ) * px ≠ 0 := (mul_pos hm_pos hpx).ne'
  rw [eq_div_iff hden, Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.range m,
      ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) *
        (1 / ((k + 1 : ℕ) : ℝ)) * ((m : ℝ) * px) =
      (m.choose (k + 1) : ℝ) * px ^ (k + 1) * (1 - px) ^ (m - (k + 1)) := by
    intro k _
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hch : (m : ℝ) * ((m - 1).choose k : ℝ) = (m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hnat : m * (m - 1).choose k = m.choose (k + 1) * (k + 1) := by
        have h := Nat.add_one_mul_choose_eq (m - 1) k
        rwa [Nat.sub_add_cancel hm] at h
      exact_mod_cast hnat
    calc ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) *
          (1 / ((k + 1 : ℕ) : ℝ)) * ((m : ℝ) * px)
        = (((m : ℝ) * ((m - 1).choose k : ℝ)) / ((k + 1 : ℕ) : ℝ)) *
            (px ^ (k + 1) * (1 - px) ^ (m - (k + 1))) := by
          rw [pow_succ, show m - 1 - k = m - (k + 1) by omega]; ring
      _ = (m.choose (k + 1) : ℝ) * px ^ (k + 1) * (1 - px) ^ (m - (k + 1)) := by
          rw [hch, mul_div_cancel_right₀ _ hk1_ne]; ring
  rw [Finset.sum_congr rfl hterm]
  have hfull : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * px ^ j * (1 - px) ^ (m - j) = 1 := by
    calc ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * px ^ j * (1 - px) ^ (m - j)
        = ∑ j ∈ Finset.range (m + 1), px ^ j * (1 - px) ^ (m - j) * (m.choose j : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (px + (1 - px)) ^ m := (add_pow px (1 - px) m).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hsplit : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * px ^ j * (1 - px) ^ (m - j) =
      (1 - px) ^ m + ∑ k ∈ Finset.range m,
        (m.choose (k + 1) : ℝ) * px ^ (k + 1) * (1 - px) ^ (m - (k + 1)) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  linarith

private lemma sum_binom_mul_inv_le {m : ℕ} (hm : 1 ≤ m) {px : ℝ} (hpx0 : 0 < px) (hpx1 : px ≤ 1) :
    ∑ k ∈ Finset.range m,
      ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) * (1 / ((k + 1 : ℕ) : ℝ)) ≤
      1 / ((m : ℝ) * px) := by
  rw [sum_binom_mul_inv hm hpx0]
  exact div_le_div_of_nonneg_right
    (sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hpx1) m)) (by positivity)

private lemma binom_expect_succ (n : ℕ) (px : ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 2),
        ((n + 1).choose k : ℝ) * px ^ k * (1 - px) ^ (n + 1 - k) * f k =
      px * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * px ^ k * (1 - px) ^ (n - k) * f (k + 1) +
        (1 - px) * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * px ^ k * (1 - px) ^ (n - k) * f k := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero]
  have hsplit : ∑ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : ℝ) * px ^ (k + 1) * (1 - px) ^ (n + 1 - (k + 1)) * f (k + 1) =
      (px * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * px ^ k * (1 - px) ^ (n - k) * f (k + 1)) +
      ∑ k ∈ Finset.range (n + 1),
        (n.choose (k + 1) : ℝ) * px ^ (k + 1) * (1 - px) ^ (n - k) * f (k + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n k
    rw [hch, show n + 1 - (k + 1) = n - k by omega, pow_succ]
    ring
  have hright : (1 - px) ^ (n + 1) * f 0 +
      ∑ k ∈ Finset.range (n + 1),
        (n.choose (k + 1) : ℝ) * px ^ (k + 1) * (1 - px) ^ (n - k) * f (k + 1) =
      (1 - px) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * px ^ k * (1 - px) ^ (n - k) * f k := by
    rw [Finset.mul_sum, Finset.sum_range_succ' (fun k ↦
      (1 - px) * ((n.choose k : ℝ) * px ^ k * (1 - px) ^ (n - k) * f k)) n]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero]
    rw [show (1 - px) ^ (n + 1) * f 0 = (1 - px) * ((1 - px) ^ n * f 0) by
      rw [pow_succ]; ring, add_comm ((1 - px) * ((1 - px) ^ n * f 0))]
    congr 1
    rw [Finset.sum_range_succ (fun k ↦
      (n.choose (k + 1) : ℝ) * px ^ (k + 1) * (1 - px) ^ (n - k) * f (k + 1)) n]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hp : (1 - px) ^ (n - k) = (1 - px) * (1 - px) ^ (n - (k + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [hp]; ring
  rw [hsplit]
  linarith

private lemma binom_central_moments (n : ℕ) (px : ℝ) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * px ^ k * (1 - px) ^ (n - k) * ((k : ℝ) - (n : ℝ) * px) = 0) ∧
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * px ^ k * (1 - px) ^ (n - k) * ((k : ℝ) - (n : ℝ) * px) ^ 2 =
      (n : ℝ) * px * (1 - px)) ∧
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * px ^ k * (1 - px) ^ (n - k) * ((k : ℝ) - (n : ℝ) * px) ^ 3 =
      (n : ℝ) * px * (1 - px) * (1 - 2 * px)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ih1, ih2, ih3⟩
    have ih0 : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * px ^ k * (1 - px) ^ (n - k) = 1 :=
      sum_binom_range_eq_one (n + 1) (Nat.succ_pos n) px
    set S1 := fun f : ℕ → ℝ ↦
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * px ^ k * (1 - px) ^ (n - k) * f k
    have hD1 : S1 (fun k ↦ (k : ℝ) - (n : ℝ) * px) = 0 := ih1
    have hD2 : S1 (fun k ↦ ((k : ℝ) - (n : ℝ) * px) ^ 2) = (n : ℝ) * px * (1 - px) := ih2
    have hD3 : S1 (fun k ↦ ((k : ℝ) - (n : ℝ) * px) ^ 3) =
        (n : ℝ) * px * (1 - px) * (1 - 2 * px) := ih3
    have hD0 : S1 (fun _ ↦ (1 : ℝ)) = 1 := by simpa [S1] using ih0
    have hlin1 : ∀ a : ℝ, S1 (fun k ↦ ((k : ℝ) - (n : ℝ) * px) + a) = a := fun a ↦ by
      simp only [S1, mul_add, Finset.sum_add_distrib]
      rw [show ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * px ^ k * (1 - px) ^ (n - k) * ((k : ℝ) - (n : ℝ) * px) = 0 from hD1,
        zero_add, ← Finset.sum_mul, ih0, one_mul]
    have hquad : ∀ a : ℝ,
        S1 (fun k ↦ (((k : ℝ) - (n : ℝ) * px) + a) ^ 2) = (n : ℝ) * px * (1 - px) + a ^ 2 := by
      intro a
      have hexp : S1 (fun k ↦ (((k : ℝ) - (n : ℝ) * px) + a) ^ 2) =
          S1 (fun k ↦ ((k : ℝ) - (n : ℝ) * px) ^ 2) +
            2 * a * S1 (fun k ↦ (k : ℝ) - (n : ℝ) * px) + a ^ 2 * S1 (fun _ ↦ 1) := by
        simp only [S1, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hexp, hD2, hD1, hD0]; ring
    have hcub : ∀ a : ℝ,
        S1 (fun k ↦ (((k : ℝ) - (n : ℝ) * px) + a) ^ 3) =
          (n : ℝ) * px * (1 - px) * (1 - 2 * px) + 3 * a * ((n : ℝ) * px * (1 - px)) +
            a ^ 3 := by
      intro a
      have hexp : S1 (fun k ↦ (((k : ℝ) - (n : ℝ) * px) + a) ^ 3) =
          S1 (fun k ↦ ((k : ℝ) - (n : ℝ) * px) ^ 3) +
            3 * a * S1 (fun k ↦ ((k : ℝ) - (n : ℝ) * px) ^ 2) +
            3 * a ^ 2 * S1 (fun k ↦ (k : ℝ) - (n : ℝ) * px) +
            a ^ 3 * S1 (fun _ ↦ 1) := by
        simp only [S1, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hexp, hD3, hD2, hD1, hD0]; ring
    have hs1 (k : ℕ) : ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * px =
        ((k : ℝ) - (n : ℝ) * px) + (1 - px) := by push_cast; ring
    have hs0 (k : ℕ) : (k : ℝ) - ((n + 1 : ℕ) : ℝ) * px =
        ((k : ℝ) - (n : ℝ) * px) + (-px) := by push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [binom_expect_succ]
      change px * S1 (fun k ↦ ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * px) +
          (1 - px) * S1 (fun k ↦ (k : ℝ) - ((n + 1 : ℕ) : ℝ) * px) = 0
      simp_rw [hs1, hs0, hlin1]; ring
    · rw [binom_expect_succ]
      change px * S1 (fun k ↦ (((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * px) ^ 2) +
          (1 - px) * S1 (fun k ↦ ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * px) ^ 2) =
          ((n + 1 : ℕ) : ℝ) * px * (1 - px)
      simp_rw [hs1, hs0, hquad]; push_cast; ring
    · rw [binom_expect_succ]
      change px * S1 (fun k ↦ (((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * px) ^ 3) +
          (1 - px) * S1 (fun k ↦ ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * px) ^ 3) =
          ((n + 1 : ℕ) : ℝ) * px * (1 - px) * (1 - 2 * px)
      simp_rw [hs1, hs0, hcub]; push_cast; ring

private lemma log_le_cubic {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ (u - 1) - (u - 1) ^ 2 / 2 + (u - 1) ^ 3 / 3 := by
  let f : ℝ → ℝ := fun x ↦ (x - 1) - (x - 1) ^ 2 / 2 + (x - 1) ^ 3 / 3 - Real.log x
  have hf1 : f 1 = 0 := by simp [f]
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f ((x - 1) ^ 3 / x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hd1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have hd2 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2 / 2) ((2 * (x - 1) ^ 1 * 1) / 2) x :=
      (hd1.pow 2).div_const 2
    have hd3 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 3 / 3) ((3 * (x - 1) ^ 2 * 1) / 3) x :=
      (hd1.pow 3).div_const 3
    refine (((hd1.sub hd2).add hd3).sub (Real.hasDerivAt_log hx0)).congr_deriv ?_
    field_simp [hx0]; ring
  rcases le_or_gt u 1 with hu1 | hu1
  · have hanti : AntitoneOn f (Set.Ioc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1) ?_
        (fun x hx ↦ (hderiv x (by rw [interior_Ioc] at hx; exact hx.1)).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Ioc] at hx
          have hx1 : x - 1 ≤ 0 := by linarith [hx.2]
          exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - 1)]) hx.1.le)
      exact ContinuousOn.sub (by fun_prop) (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx.1)
    exact sub_nonneg.mp (hf1 ▸ hanti ⟨hu, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1)
  · have hmono : MonotoneOn f (Set.Ici 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) ?_
        (fun x hx ↦ by
          rw [interior_Ici] at hx
          exact (hderiv x (lt_trans zero_lt_one hx)).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Ici] at hx
          have hx_gt : 1 < x := hx
          exact div_nonneg (pow_nonneg (by linarith) 3) (lt_trans zero_lt_one hx_gt).le)
      exact ContinuousOn.sub (by fun_prop)
        (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hx))
    exact sub_nonneg.mp (hf1 ▸ hmono (le_rfl : (1 : ℝ) ≤ 1) hu1.le hu1.le)

private lemma log_one_add_le_pade {y : ℝ} (hy : 0 ≤ y) :
    Real.log (1 + y) ≤ y * (2 + y) / (2 * (1 + y)) := by
  let h : ℝ → ℝ := fun t ↦ t * (2 + t) / (2 * (1 + t)) - Real.log (1 + t)
  have hh0 : h 0 = 0 := by simp [h]
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt h (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have ht1 : 1 + t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * (2 + x)) (1 * (2 + t) + t * 1) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 2)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x)) (2 * 1) t :=
      ((hasDerivAt_id t).const_add 1).const_mul 2
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 * (1 + t)⁻¹) t :=
      ((hasDerivAt_id t).const_add 1).log ht1
    refine ((hd1.div hd2 (mul_ne_zero two_ne_zero ht1)).sub hlog).congr_deriv ?_
    field_simp [ht1]; ring
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) ?_
      (fun t ht ↦ by rw [interior_Ici] at ht; exact (hderiv t ht.le).hasDerivWithinAt)
      (fun t _ ↦ by positivity)
    refine ContinuousOn.sub ?_ ?_
    · exact (continuousOn_id.mul (continuousOn_const.add continuousOn_id)).div
        (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
        fun t ht ↦ mul_ne_zero two_ne_zero (by have ht0 : 0 ≤ t := ht; linarith)
    · exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        fun t ht ↦ by have ht0 : 0 ≤ t := ht; change 1 + t ≠ 0; linarith
  exact sub_nonneg.mp (hh0 ▸ hmono (le_rfl : (0 : ℝ) ≤ 0) hy hy)

private lemma one_add_le_two_rpow {v : ℝ} (hv : 1 ≤ v) : 1 + v ≤ (2 : ℝ) ^ v := by
  let g : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ t - 1 - t
  have hg1 : g 1 = 0 := by norm_num [g]
  have hderiv : ∀ t : ℝ, HasDerivAt g ((2 : ℝ) ^ t * Real.log 2 - 1) t := fun t ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ x) ((2 : ℝ) ^ t * Real.log 2) t := by
      simpa [mul_comm] using (hasDerivAt_id t).const_rpow two_pos
    exact (hd1.sub_const 1).sub (hasDerivAt_id t)
  have hmono : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) (by fun_prop)
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) (fun t ht ↦ ?_)
    rw [interior_Ici] at ht
    have h2t : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht.le
    have hln : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    nlinarith
  linarith [hmono (le_rfl : (1 : ℝ) ≤ 1) hv hv]

private lemma bin_logb_div_lower {m : ℕ} (hm : 1 ≤ m) {px : ℝ} (hpx0 : 0 < px) (hpx1 : px ≤ 1) :
    0 ≤ ∑ k ∈ Finset.range m,
      ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) *
        Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * px)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hneg : ∑ k ∈ Finset.range m,
      ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) *
        Real.log (((m : ℝ) * px) / ((k + 1 : ℕ) : ℝ)) ≤ 0 := by
    have hpt : ∀ k ∈ Finset.range m,
        ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) *
          Real.log (((m : ℝ) * px) / ((k + 1 : ℕ) : ℝ)) ≤
        ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) *
          (((m : ℝ) * px) * (1 / ((k + 1 : ℕ) : ℝ)) - 1) := by
      intro k _
      have hw : 0 ≤ ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpx0.le k))
          (pow_nonneg (sub_nonneg.mpr hpx1) _)
      refine mul_le_mul_of_nonneg_left ?_ hw
      rw [← mul_div_assoc, mul_one]
      exact Real.log_le_sub_one_of_pos (div_pos (mul_pos hm_pos hpx0)
        (Nat.cast_pos.mpr (Nat.succ_pos k)))
    refine (Finset.sum_le_sum hpt).trans ?_
    have hexp : ∑ k ∈ Finset.range m,
        ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) *
          (((m : ℝ) * px) * (1 / ((k + 1 : ℕ) : ℝ)) - 1) =
        ((m : ℝ) * px) * (∑ k ∈ Finset.range m,
          ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) *
            (1 / ((k + 1 : ℕ) : ℝ))) -
        ∑ k ∈ Finset.range m,
          ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) rfl
    rw [hexp, sum_binom_range_eq_one m hm px]
    have hinv := mul_le_mul_of_nonneg_left (sum_binom_mul_inv_le hm hpx0 hpx1)
      (mul_pos hm_pos hpx0).le
    rw [mul_one_div_cancel (mul_pos hm_pos hpx0).ne'] at hinv
    linarith
  have hlog_eq : ∀ k ∈ Finset.range m,
      Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * px)) =
        -(Real.log (((m : ℝ) * px) / ((k + 1 : ℕ) : ℝ)) / Real.log 2) := by
    intro k _
    rw [Real.logb, Real.log_div (Nat.cast_pos.mpr (Nat.succ_pos k)).ne'
      (mul_pos hm_pos hpx0).ne', Real.log_div (mul_pos hm_pos hpx0).ne'
      (Nat.cast_pos.mpr (Nat.succ_pos k)).ne']
    ring
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [hlog_eq k hk]]
  simp_rw [mul_neg, Finset.sum_neg_distrib, ← mul_div_assoc, ← Finset.sum_div]
  rw [neg_nonneg, div_nonpos_iff]
  right
  exact ⟨hneg, hln2.le⟩

private lemma bin_logb_div_upper {m : ℕ} (hm : 1 ≤ m) {px : ℝ} (hpx0 : 0 < px) (hpx1 : px ≤ 1) :
    ∑ k ∈ Finset.range m,
      ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) *
        Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * px)) ≤ 1 / ((m : ℝ) * px) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set n := m - 1
  have hm_eq : m = n + 1 := (Nat.sub_add_cancel hm).symm
  set lam : ℝ := (m : ℝ) * px
  set a : ℝ := 1 - px
  set mu : ℝ := (n : ℝ) * px + 1
  have hlam_pos : 0 < lam := mul_pos hm_pos hpx0
  have ha0 : 0 ≤ a := sub_nonneg.mpr hpx1
  have ha1 : a < 1 := by linarith
  have hmu_eq : mu = lam + a := by dsimp [mu, lam, a]; rw [hm_eq]; push_cast; ring
  have hmu_pos : 0 < mu := by linarith
  have hn_eq : lam - px = (n : ℝ) * px := by dsimp [lam]; rw [hm_eq]; push_cast; ring
  have hlog_step :
      ∑ k ∈ Finset.range m,
        (n.choose k : ℝ) * px ^ k * a ^ (n - k) * Real.log (((k + 1 : ℕ) : ℝ) / lam) ≤
      Real.log (mu / lam) - (lam - px) * a * (3 * lam + 1 + px) / (6 * mu ^ 3) := by
    have hsplit : ∀ k ∈ Finset.range m,
        Real.log (((k + 1 : ℕ) : ℝ) / lam) =
          Real.log (mu / lam) + Real.log (((k + 1 : ℕ) : ℝ) / mu) := by
      intro k _
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      rw [← Real.log_mul (div_pos hmu_pos hlam_pos).ne' (div_pos hk1 hmu_pos).ne']
      congr 1; field_simp [hlam_pos.ne', hmu_pos.ne']
    have hcub : ∀ k ∈ Finset.range m,
        (n.choose k : ℝ) * px ^ k * a ^ (n - k) * Real.log (((k + 1 : ℕ) : ℝ) / lam) ≤
        (n.choose k : ℝ) * px ^ k * a ^ (n - k) *
          (Real.log (mu / lam) +
            (((k : ℝ) - (n : ℝ) * px) / mu -
              ((k : ℝ) - (n : ℝ) * px) ^ 2 / (2 * mu ^ 2) +
              ((k : ℝ) - (n : ℝ) * px) ^ 3 / (3 * mu ^ 3))) := by
      intro k hk
      have hw : 0 ≤ (n.choose k : ℝ) * px ^ k * a ^ (n - k) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpx0.le k)) (pow_nonneg ha0 _)
      refine mul_le_mul_of_nonneg_left ?_ hw
      rw [hsplit k hk]
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hu := log_le_cubic (div_pos hk1 hmu_pos)
      have hu_sub : ((k + 1 : ℕ) : ℝ) / mu - 1 = ((k : ℝ) - (n : ℝ) * px) / mu := by
        dsimp [mu]; push_cast; field_simp [hmu_pos.ne']; ring
      rw [hu_sub] at hu
      have hsq_eq : (((k : ℝ) - (n : ℝ) * px) / mu) ^ 2 / 2 =
          ((k : ℝ) - (n : ℝ) * px) ^ 2 / (2 * mu ^ 2) := by
        field_simp [hmu_pos.ne']
      have hcu_eq : (((k : ℝ) - (n : ℝ) * px) / mu) ^ 3 / 3 =
          ((k : ℝ) - (n : ℝ) * px) ^ 3 / (3 * mu ^ 3) := by
        field_simp [hmu_pos.ne']
      linarith
    refine (Finset.sum_le_sum hcub).trans_eq ?_
    have hsum_range : Finset.range m = Finset.range (n + 1) := congrArg Finset.range hm_eq
    rw [hsum_range]
    have hm0 := sum_binom_range_eq_one m hm px
    rw [hsum_range] at hm0
    have ⟨hm1, hm2, hm3⟩ := binom_central_moments n px
    have hrew : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * px ^ k * a ^ (n - k) *
          (Real.log (mu / lam) + (((k : ℝ) - (n : ℝ) * px) / mu -
            ((k : ℝ) - (n : ℝ) * px) ^ 2 / (2 * mu ^ 2) +
            ((k : ℝ) - (n : ℝ) * px) ^ 3 / (3 * mu ^ 3))) =
        Real.log (mu / lam) * (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * px ^ k * a ^ (n - k)) +
        (1 / mu) * (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * px ^ k * a ^ (n - k) * ((k : ℝ) - (n : ℝ) * px)) -
        (1 / (2 * mu ^ 2)) * (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * px ^ k * a ^ (n - k) * ((k : ℝ) - (n : ℝ) * px) ^ 2) +
        (1 / (3 * mu ^ 3)) * (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * px ^ k * a ^ (n - k) * ((k : ℝ) - (n : ℝ) * px) ^ 3) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew, hm0, hm1, hm2, hm3]
    dsimp [a]; rw [← hn_eq, hmu_eq]
    field_simp [hmu_pos.ne']; ring
  have hmain :
      ∑ k ∈ Finset.range m,
        (n.choose k : ℝ) * px ^ k * a ^ (n - k) * Real.log (((k + 1 : ℕ) : ℝ) / lam) ≤
      Real.log 2 / lam := by
    refine hlog_step.trans ?_
    rcases le_or_gt lam 1 with hlam1 | hlam1
    · have hdrop : 0 ≤ (lam - px) * a * (3 * lam + 1 + px) / (6 * mu ^ 3) := by
        have h1 : 0 ≤ lam - px := by rw [hn_eq]; positivity
        positivity
      have harg : mu / lam ≤ 1 + 1 / lam := by
        rw [hmu_eq, add_div, div_self hlam_pos.ne']
        exact add_le_add_right (div_le_div_of_nonneg_right ha1.le hlam_pos.le) 1
      have hlog_le : Real.log (mu / lam) ≤ Real.log (1 + 1 / lam) :=
        Real.log_le_log (div_pos hmu_pos hlam_pos) harg
      have h2pow : 1 + 1 / lam ≤ (2 : ℝ) ^ (1 / lam) :=
        one_add_le_two_rpow (one_le_one_div hlam_pos hlam1)
      have hlog_2 : Real.log (1 + 1 / lam) ≤ Real.log ((2 : ℝ) ^ (1 / lam)) :=
        Real.log_le_log (by positivity) h2pow
      rw [Real.log_rpow two_pos, one_div_mul_eq_div] at hlog_2
      linarith
    · have hmu_div : mu / lam = 1 + a / lam := by rw [hmu_eq, add_div, div_self hlam_pos.ne']
      have hpade := log_one_add_le_pade (div_nonneg ha0 hlam_pos.le)
      have hpade_eq : (a / lam) * (2 + a / lam) / (2 * (1 + a / lam)) =
          a * (2 * lam + a) / (2 * lam * mu) := by
        rw [hmu_eq]; field_simp [hlam_pos.ne', hmu_pos.ne']
      set t : ℝ := lam - 1
      have ht0 : 0 ≤ t := by linarith
      have hlam_t : lam = 1 + t := by dsimp [t]; ring
      have hpx_a : px = 1 - a := by dsimp [a]; ring
      have hmu_ta : mu = 1 + t + a := by rw [hmu_eq, hlam_t]
      have hln2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have ha3 : a ^ 3 ≤ 1 := pow_le_one₀ ha0 ha1.le
      have ha3_a : a ^ 3 ≤ a := by nlinarith [sq_nonneg a]
      have ha4_a2 : a ^ 4 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
      have hc3 : 0 ≤ (414 / 100 - 3 * a) * t ^ 3 :=
        mul_nonneg (by linarith) (by positivity)
      have hc2 : 0 ≤ ((1242 / 100 : ℝ) * (1 + a) - (10 * a + 13 * a ^ 2)) * t ^ 2 := by
        refine mul_nonneg ?_ (sq_nonneg t)
        nlinarith [sq_nonneg a]
      have hc1 : 0 ≤ ((1242 / 100 : ℝ) * (1 + a) ^ 2 -
          (13 * a + 23 * a ^ 2 + 13 * a ^ 3)) * t := by
        refine mul_nonneg ?_ ht0
        nlinarith
      have hc0 : 0 ≤ (414 / 100 : ℝ) * (1 + a) ^ 3 -
          (6 * a + 10 * a ^ 2 + 13 * a ^ 3 + 3 * a ^ 4) := by nlinarith
      have hpoly_id :
          (69 / 100 : ℝ) * (6 * (1 + t + a) ^ 3) -
            (3 * a * (2 * (1 + t) + a) * (1 + t + a) ^ 2 -
              (1 + t) * ((1 + t) - (1 - a)) * a * (3 * (1 + t) + 1 + (1 - a))) =
          (414 / 100 - 3 * a) * t ^ 3 +
            ((1242 / 100 : ℝ) * (1 + a) - (10 * a + 13 * a ^ 2)) * t ^ 2 +
            ((1242 / 100 : ℝ) * (1 + a) ^ 2 - (13 * a + 23 * a ^ 2 + 13 * a ^ 3)) * t +
            ((414 / 100 : ℝ) * (1 + a) ^ 3 - (6 * a + 10 * a ^ 2 + 13 * a ^ 3 + 3 * a ^ 4)) := by
        ring
      have hnum : (3 * a * (2 * lam + a) * mu ^ 2 -
          lam * (lam - px) * a * (3 * lam + 1 + px)) ≤ (69 / 100 : ℝ) * (6 * mu ^ 3) := by
        rw [hlam_t, hpx_a, hmu_ta]; linarith
      have hden_pos : 0 < 6 * lam * mu ^ 3 := by positivity
      have hdiff_eq :
          (a * (2 * lam + a) / (2 * lam * mu) -
              (lam - px) * a * (3 * lam + 1 + px) / (6 * mu ^ 3)) =
            (3 * a * (2 * lam + a) * mu ^ 2 -
              lam * (lam - px) * a * (3 * lam + 1 + px)) / (6 * lam * mu ^ 3) := by
        field_simp [hlam_pos.ne', hmu_pos.ne']; ring
      have hdiv_le : (3 * a * (2 * lam + a) * mu ^ 2 -
          lam * (lam - px) * a * (3 * lam + 1 + px)) / (6 * lam * mu ^ 3) ≤
          (69 / 100 : ℝ) / lam := by
        rw [div_le_div_iff₀ hden_pos hlam_pos]
        calc (3 * a * (2 * lam + a) * mu ^ 2 - lam * (lam - px) * a * (3 * lam + 1 + px)) * lam
            ≤ ((69 / 100 : ℝ) * (6 * mu ^ 3)) * lam :=
              mul_le_mul_of_nonneg_right hnum hlam_pos.le
          _ = (69 / 100 : ℝ) * (6 * lam * mu ^ 3) := by ring
      have hlog_rat : (69 / 100 : ℝ) / lam ≤ Real.log 2 / lam :=
        div_le_div_of_nonneg_right hln2_gt.le hlam_pos.le
      rw [hmu_div]
      linarith
  simp_rw [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_le_iff₀ hln2]
  exact hmain.trans_eq (by rw [one_div_mul_eq_div])

/-- Log-ratio expectation `E[log₂(N_X / (N · p_X))]` (`lem:smallratio`). Zero terms `p x = 0` are
skipped consistently with `X ~ p` having `p_X > 0` almost surely. -/
def logRatioExpect {X : Type*} [Fintype X] (M : ℕ) (p : PMF X) : ℝ :=
  ∑ x : X, if (p x).toReal = 0 then 0 else
    (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
      ∑ k ∈ Finset.range m,
        (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
          (k + 1)).toReal * Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal))

lemma logRatioExpect_def {X : Type*} [Fintype X] (M : ℕ) (p : PMF X) :
    logRatioExpect M p =
      ∑ x : X, if (p x).toReal = 0 then 0 else
        (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
          ∑ k ∈ Finset.range m,
            (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
              (k + 1)).toReal * Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal)) := by
  rfl

/-- General form of Lemma `lem:smallratio` for any finite alphabet `X` and `M ≥ 2`. -/
theorem lem_smallratio_general {X : Type*} [Fintype X] {M : ℕ} (hM : 2 ≤ M) (p : PMF X) :
    0 ≤ logRatioExpect M p ∧
      logRatioExpect M p ≤
        (Fintype.card X : ℝ) * ∑' m : ℕ, (m : ℝ)⁻¹ * (clockTimeDist M m).toReal := by
  have hsum_pmf : Summable fun m : ℕ ↦ (clockTimeDist M m).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum_inv : Summable fun m : ℕ ↦ (m : ℝ)⁻¹ * (clockTimeDist M m).toReal := by
    refine hsum_pmf.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    rcases m with _ | m
    · simp
    · have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg (inv_le_one_of_one_le₀ hm1)
  have hterm : ∀ x : X,
      (0 ≤ if (p x).toReal = 0 then 0 else
        (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
          ∑ k ∈ Finset.range m,
            (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
              (k + 1)).toReal * Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal))) ∧
      (if (p x).toReal = 0 then 0 else
        (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
          ∑ k ∈ Finset.range m,
            (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
              (k + 1)).toReal * Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal))) ≤
        ∑' m : ℕ, (m : ℝ)⁻¹ * (clockTimeDist M m).toReal := by
    intro x
    by_cases hpx0 : (p x).toReal = 0
    · simp only [hpx0, ↓reduceIte, le_rfl, true_and]
      exact tsum_nonneg fun _ ↦ by positivity
    · have hpx_pos : 0 < (p x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx0)
      have hpx_le1 : (p x).toReal ≤ 1 := toReal_coe_le_one p x
      have hinner_nn : ∀ m : ℕ, 0 ≤ (clockTimeDist M m).toReal *
          ∑ k ∈ Finset.range m,
            (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (k + 1)).toReal *
              Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal)) := by
        intro m
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          refine mul_nonneg ENNReal.toReal_nonneg ?_
          have heq : ∑ k ∈ Finset.range m,
              (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (k + 1)).toReal *
                Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal)) =
              ∑ k ∈ Finset.range m,
                ((m - 1).choose k : ℝ) * (p x).toReal ^ k * (1 - (p x).toReal) ^ (m - 1 - k) *
                  Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal)) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [windowCountPMF_toReal_succ hm1 (Finset.mem_range.mp hk)]
          rw [heq]
          exact bin_logb_div_lower hm1 hpx_pos hpx_le1
      have hinner_ub : ∀ m : ℕ,
          (p x).toReal * ((clockTimeDist M m).toReal *
            ∑ k ∈ Finset.range m,
              (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (k + 1)).toReal *
                Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal))) ≤
            (m : ℝ)⁻¹ * (clockTimeDist M m).toReal := by
        intro m
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have heq : ∑ k ∈ Finset.range m,
              (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (k + 1)).toReal *
                Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal)) =
              ∑ k ∈ Finset.range m,
                ((m - 1).choose k : ℝ) * (p x).toReal ^ k * (1 - (p x).toReal) ^ (m - 1 - k) *
                  Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal)) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [windowCountPMF_toReal_succ hm1 (Finset.mem_range.mp hk)]
          have hbin := bin_logb_div_upper hm1 hpx_pos hpx_le1
          rw [← heq] at hbin
          calc (p x).toReal * ((clockTimeDist M m).toReal *
                ∑ k ∈ Finset.range m,
                  (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (k + 1)).toReal *
                    Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal)))
              ≤ (p x).toReal * ((clockTimeDist M m).toReal * (1 / ((m : ℝ) * (p x).toReal))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbin ENNReal.toReal_nonneg)
                  hpx_pos.le
            _ = (m : ℝ)⁻¹ * (clockTimeDist M m).toReal := by
                rw [one_div]; field_simp [hpx0, (Nat.cast_pos.mpr hm1).ne']
      have hsumm_x : Summable fun m : ℕ ↦ (p x).toReal * ((clockTimeDist M m).toReal *
          ∑ k ∈ Finset.range m,
            (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (k + 1)).toReal *
              Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal))) :=
        hsum_inv.of_nonneg_of_le (fun m ↦ mul_nonneg hpx_pos.le (hinner_nn m)) hinner_ub
      simp only [hpx0, ↓reduceIte]
      refine ⟨mul_nonneg hpx_pos.le (tsum_nonneg hinner_nn), ?_⟩
      rw [← tsum_mul_left]
      exact hsumm_x.tsum_le_tsum hinner_ub hsum_inv
  refine ⟨Finset.sum_nonneg fun x _ ↦ (hterm x).1, ?_⟩
  calc logRatioExpect M p
      ≤ ∑ _x : X, ∑' m : ℕ, (m : ℝ)⁻¹ * (clockTimeDist M m).toReal :=
        Finset.sum_le_sum fun x _ ↦ (hterm x).2
    _ = (Fintype.card X : ℝ) * ∑' m : ℕ, (m : ℝ)⁻¹ * (clockTimeDist M m).toReal := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Specialized Lemma `lem:smallratio` (`EntropyPaper.tex`,
lines 446–471): for `2 ≤ n`, `1 < c`, and `M = clockStates n c`,
`0 ≤ logRatioExpect M p ≤ (e + 1) · n^{-(c-1) + v_n(1)}`. -/
theorem lem_smallratio {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 1 < c) (p : PMF (Fin n)) :
    0 ≤ logRatioExpect (clockStates n c) p ∧
      logRatioExpect (clockStates n c) p ≤
        (Real.exp 1 + 1) * (n : ℝ) ^ (-(c - 1) + morrisV n c 1) := by
  have hM : 2 ≤ clockStates n c := clockStates_ge_two hn (by linarith)
  obtain ⟨h0, h1⟩ := lem_smallratio_general hM p
  refine ⟨h0, h1.trans ?_⟩
  rw [Fintype.card_fin]
  have ⟨_, hexp⟩ := expect_clockTime_neg_rpow hn hc zero_lt_one le_rfl
  have hrw : (∑' m : ℕ, (m : ℝ)⁻¹ * (clockTimeDist (clockStates n c) m).toReal) =
      ∑' m : ℕ, (m : ℝ) ^ (-(1 : ℝ)) * (clockTimeDist (clockStates n c) m).toReal :=
    tsum_congr fun m ↦ by rw [Real.rpow_neg_one]
  rw [hrw]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow_eq : (n : ℝ) * ((Real.exp 1 + 1) * (n : ℝ) ^ (-c * 1 + morrisV n c 1)) =
      (Real.exp 1 + 1) * (n : ℝ) ^ (-(c - 1) + morrisV n c 1) := by
    calc (n : ℝ) * ((Real.exp 1 + 1) * (n : ℝ) ^ (-c * 1 + morrisV n c 1))
        = (Real.exp 1 + 1) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-c * 1 + morrisV n c 1)) := by
          rw [Real.rpow_one]; ring
      _ = (Real.exp 1 + 1) * (n : ℝ) ^ (1 + (-c * 1 + morrisV n c 1)) := by
          rw [← Real.rpow_add hn_pos]
      _ = (Real.exp 1 + 1) * (n : ℝ) ^ (-(c - 1) + morrisV n c 1) := by
          congr 2; ring
  calc (n : ℝ) * ∑' m : ℕ, (m : ℝ) ^ (-(1 : ℝ)) * (clockTimeDist (clockStates n c) m).toReal
      ≤ (n : ℝ) * ((Real.exp 1 + 1) * (n : ℝ) ^ (-c * 1 + morrisV n c 1)) :=
        mul_le_mul_of_nonneg_left hexp hn_pos.le
    _ = (Real.exp 1 + 1) * (n : ℝ) ^ (-(c - 1) + morrisV n c 1) := hpow_eq

end SmallRatio

end Papers.arxiv_2406_06312

end
