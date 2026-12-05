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

public import Papers.arxiv_2406_06312.BiasMachine
public import Papers.arxiv_2406_06312.WindowAnalysis

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Coupled 3-Counter Epoch Law and Infinite-Memory Bias (`lem:biasMIsmall`)

Formalization of the coupled infinite-memory 3-counter epoch law
`(C_{N_X}^∞, C_{N_Y}^∞, C_{N_{XY}}^∞)` and Lemma `\label{lem:biasMIsmall}` in Section 5 of
Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

- **Coupled 3-counter epoch law**: `miInfStep`, `miWinInfIter`, `miInfEpochDist`,
  `miInfEpochDist_fst`, `miInfEpochDist_snd`, `miInfEpochDist_thd`, `miInfEpochDist_zero_coord`,
  `miInfEpochDist_coord_summable`.
- **Infinite-counter mutual information bias (`lem:biasMIsmall`)**: `phiMI`, `miInfDiffExpect`,
  `miInfDiffExpect_eq`, `four_le_clockStates_prod`, `card_prod_lt_two_pow_clockStates_sub_one`,
  `lem_biasMIsmall`, `morrisD`, `phiPaper`, `not_phiPaper_isBigO`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

open Asymptotics Filter MeasureTheory Set

namespace Papers.arxiv_2406_06312

/-! ### 1. Coupled 3-Counter Infinite Epoch Law and Exact Marginals -/

section CoupledThreeCounter

/-- One coupled stream step updating `(k_x, k_y, k_{xy})` via independent Morris increments
whenever `z.1 = xy.1`, `z.2 = xy.2`, and `z = xy` respectively. -/
def miInfStep {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (p : PMF (X × Y)) (xy : X × Y) (k : ℕ × ℕ × ℕ) : PMF (ℕ × ℕ × ℕ) :=
  p.bind fun z ↦
    (if z.1 = xy.1 then morrisStep k.1 else PMF.pure k.1).bind fun kx' ↦
      (if z.2 = xy.2 then morrisStep k.2.1 else PMF.pure k.2.1).bind fun ky' ↦
        (if z = xy then morrisStep k.2.2 else PMF.pure k.2.2).map fun kxy' ↦
          (kx', ky', kxy')

lemma miInfStep_def {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (p : PMF (X × Y)) (xy : X × Y) (k : ℕ × ℕ × ℕ) :
    miInfStep p xy k =
      p.bind fun z ↦
        (if z.1 = xy.1 then morrisStep k.1 else PMF.pure k.1).bind fun kx' ↦
          (if z.2 = xy.2 then morrisStep k.2.1 else PMF.pure k.2.1).bind fun ky' ↦
            (if z = xy then morrisStep k.2.2 else PMF.pure k.2.2).map fun kxy' ↦
              (kx', ky', kxy') := by
  rfl

/-- `s`-step iterated law of the coupled infinite 3-counter starting at `(1, 1, 1)` given initial
pair `xy`. -/
def miWinInfIter {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (p : PMF (X × Y)) (xy : X × Y) : ℕ → PMF (ℕ × ℕ × ℕ)
  | 0 => PMF.pure (1, 1, 1)
  | s + 1 => (miWinInfIter p xy s).bind (miInfStep p xy)

@[simp]
lemma miWinInfIter_zero {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (p : PMF (X × Y)) (xy : X × Y) :
    miWinInfIter p xy 0 = PMF.pure (1, 1, 1) := by
  rfl

@[simp]
lemma miWinInfIter_succ {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (p : PMF (X × Y)) (xy : X × Y) (s : ℕ) :
    miWinInfIter p xy (s + 1) = (miWinInfIter p xy s).bind (miInfStep p xy) := by
  rfl

/-- Joint infinite-memory 3-counter epoch distribution `(C_{N_X}^∞, C_{N_Y}^∞, C_{N_{XY}}^∞)` over
clock `clockTimeDist M` (`N ≥ 1`). -/
def miInfEpochDist {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : ℕ) (p : PMF (X × Y)) : PMF (ℕ × ℕ × ℕ) :=
  p.bind fun xy ↦ (clockTimeDist M).bind fun m ↦ miWinInfIter p xy (m - 1)

lemma miInfEpochDist_def {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : ℕ) (p : PMF (X × Y)) :
    miInfEpochDist M p =
      p.bind fun xy ↦ (clockTimeDist M).bind fun m ↦ miWinInfIter p xy (m - 1) := by
  rfl

private lemma pmf_map_const {α β : Type*} (q : PMF α) (b : β) :
    q.map (fun _ ↦ b) = PMF.pure b := by
  ext y
  rw [PMF.map_apply, PMF.pure_apply]
  by_cases hy : y = b
  · subst hy
    simp only [↓reduceIte, q.tsum_coe]
  · simp [hy]

private lemma pmf_bind_const {α β : Type*} (q : PMF α) (r : PMF β) :
    q.bind (fun _ ↦ r) = r := by
  ext y
  rw [PMF.bind_apply, ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

private lemma miInfStep_map_coord_aux {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (p : PMF (X × Y)) (xy : X × Y) (k : ℕ × ℕ × ℕ) :
    ((miInfStep p xy k).map (fun t ↦ t.1) =
        p.bind fun z ↦ if z.1 = xy.1 then morrisStep k.1 else PMF.pure k.1) ∧
      ((miInfStep p xy k).map (fun t ↦ t.2.1) =
        p.bind fun z ↦ if z.2 = xy.2 then morrisStep k.2.1 else PMF.pure k.2.1) ∧
      ((miInfStep p xy k).map (fun t ↦ t.2.2) =
        p.bind fun z ↦ if z = xy then morrisStep k.2.2 else PMF.pure k.2.2) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [miInfStep_def, PMF.map_bind] <;> congr 1 <;> funext z
  · rw [PMF.map_bind]
    have hinner : ∀ kx' : ℕ,
        ((if z.2 = xy.2 then morrisStep k.2.1 else PMF.pure k.2.1).bind fun ky' ↦
          (if z = xy then morrisStep k.2.2 else PMF.pure k.2.2).map fun kxy' ↦
            (kx', ky', kxy')).map (fun t ↦ t.1) = PMF.pure kx' := fun kx' ↦ by
      rw [PMF.map_bind]
      have h2 : ∀ ky' : ℕ,
          ((if z = xy then morrisStep k.2.2 else PMF.pure k.2.2).map fun kxy' ↦
            (kx', ky', kxy')).map (fun t ↦ t.1) = PMF.pure kx' := fun ky' ↦ by
        rw [PMF.map_comp]; exact pmf_map_const _ kx'
      simp_rw [h2]
      exact pmf_bind_const _ _
    simp_rw [hinner, PMF.bind_pure]
  · rw [PMF.map_bind]
    have hinner : ∀ kx' : ℕ,
        ((if z.2 = xy.2 then morrisStep k.2.1 else PMF.pure k.2.1).bind fun ky' ↦
          (if z = xy then morrisStep k.2.2 else PMF.pure k.2.2).map fun kxy' ↦
            (kx', ky', kxy')).map (fun t ↦ t.2.1) =
          if z.2 = xy.2 then morrisStep k.2.1 else PMF.pure k.2.1 := fun kx' ↦ by
      rw [PMF.map_bind]
      have h2 : ∀ ky' : ℕ,
          ((if z = xy then morrisStep k.2.2 else PMF.pure k.2.2).map fun kxy' ↦
            (kx', ky', kxy')).map (fun t ↦ t.2.1) = PMF.pure ky' := fun ky' ↦ by
        rw [PMF.map_comp]; exact pmf_map_const _ ky'
      simp_rw [h2, PMF.bind_pure]
    simp_rw [hinner]
    exact pmf_bind_const _ _
  · rw [PMF.map_bind]
    have hinner : ∀ kx' : ℕ,
        ((if z.2 = xy.2 then morrisStep k.2.1 else PMF.pure k.2.1).bind fun ky' ↦
          (if z = xy then morrisStep k.2.2 else PMF.pure k.2.2).map fun kxy' ↦
            (kx', ky', kxy')).map (fun t ↦ t.2.2) =
          if z = xy then morrisStep k.2.2 else PMF.pure k.2.2 := fun kx' ↦ by
      rw [PMF.map_bind]
      have h2 : ∀ ky' : ℕ,
          ((if z = xy then morrisStep k.2.2 else PMF.pure k.2.2).map fun kxy' ↦
            (kx', ky', kxy')).map (fun t ↦ t.2.2) =
            if z = xy then morrisStep k.2.2 else PMF.pure k.2.2 := fun ky' ↦ by
        rw [PMF.map_comp]; exact PMF.map_id _
      simp_rw [h2]
      exact pmf_bind_const _ _
    simp_rw [hinner]
    exact pmf_bind_const _ _

private lemma bernoulli_bind_toReal_pmf {α : Type*} [Finite α] [DecidableEq α]
    (q : PMF α) (w₀ : α) {β : Type*} (ft ff : PMF β) :
    (q.bind fun w ↦ if w = w₀ then ft else ff) =
      (bernoulliPMF (q w₀).toReal ENNReal.toReal_nonneg (toReal_coe_le_one q w₀)).bind
        fun inc ↦ if inc then ft else ff := by
  let _ : Fintype α := Fintype.ofFinite α
  ext b
  rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, bernoulliPMF_apply,
    ENNReal.ofReal_toReal (PMF.apply_ne_top q w₀)]
  have hsub : 1 - (q w₀).toReal = ∑ w ∈ Finset.univ.erase w₀, (q w).toReal := by
    have h := PMF.sum_toReal_eq_one q
    rw [← Finset.add_sum_erase Finset.univ (fun w ↦ (q w).toReal) (Finset.mem_univ w₀)] at h
    linarith
  have h1m : ENNReal.ofReal (1 - (q w₀).toReal) = ∑ w ∈ Finset.univ.erase w₀, q w := by
    rw [hsub, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun w _ ↦ ENNReal.ofReal_toReal (PMF.apply_ne_top q w)
  rw [h1m, Finset.sum_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀)]
  simp only [↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hne : w ≠ w₀ := Finset.ne_of_mem_erase hw
  simp [hne]

private lemma bernoulli_map_ite_toReal {px : ℝ} (h0 : 0 ≤ px) (h1 : px ≤ 1) (j i : ℕ) :
    (((bernoulliPMF px h0 h1).map fun inc : Bool ↦ if inc then j + 1 else j) i).toReal =
      px * (if i = j + 1 then 1 else 0) + (1 - px) * (if i = j then 1 else 0) := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases h11 : i = j + 1
  · subst h11
    simp [bernoulliPMF_apply, ENNReal.toReal_ofReal h0]
  · by_cases h10 : i = j
    · subst h10
      simp [bernoulliPMF_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]
    · simp [h11, h10]

private lemma windowCountPMF_toReal_pos {m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {px : ℝ} (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    (windowCountPMF m px h0 h1 k).toReal =
      ((m - 1).choose (k - 1) : ℝ) * px ^ (k - 1) * (1 - px) ^ (m - k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [windowCountPMF_toReal_succ hm (by omega) h0 h1]
  simp [show m - (j + 1) = m - 1 - j by omega]

private lemma windowCountPMF_succ_eq {m : ℕ} (hm : 1 ≤ m) {px : ℝ} (h0 : 0 ≤ px) (h1 : px ≤ 1) :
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
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by
      have hq : 0 ≤ 1 - px := sub_nonneg.mpr h1
      split_ifs <;> positivity))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmap : (((bernoulliPMF px h0 h1).map fun inc ↦ if inc then j + 1 else j) i) =
        ENNReal.ofReal (px * (if i = j + 1 then 1 else 0) +
          (1 - px) * (if i = j then 1 else 0)) := by
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ i), bernoulli_map_ite_toReal h0 h1 j i]
    conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ j)]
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
    have h1j : 0 ≠ j + 1 := by omega
    have h0j : 0 ≠ j := by omega
    simp only [h1j, h0j, ↓reduceIte, mul_zero, add_zero]
  · rcases lt_or_ge (m + 1) i with him | him
    · have hw0 : windowCountWeight (m + 1) px i = 0 := by
        rw [windowCountWeight_def]
        have hnot : ¬ (1 ≤ i ∧ i ≤ m + 1) := by omega
        simp [hnot]
      rw [hw0]; symm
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
      have hsum_split :
          (∑ j ∈ Finset.Icc 1 m, (windowCountPMF m px h0 h1 j).toReal *
            (px * (if r + 1 = j + 1 then 1 else 0) +
              (1 - px) * (if r + 1 = j then 1 else 0))) =
          (if 1 ≤ r then (windowCountPMF m px h0 h1 r).toReal * px else 0) +
            (if r < m then (windowCountPMF m px h0 h1 (r + 1)).toReal * (1 - px) else 0) := by
        rw [Finset.sum_congr rfl hrw1, Finset.sum_add_distrib]
        congr 1
        · by_cases hr1 : 1 ≤ r
          · have hmem : r ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hr1, hrm⟩
            rw [Finset.sum_eq_single r (fun _ _ hj ↦ by simp [hj]) (fun h ↦ absurd hmem h)]
            simp [hr1]
          · have hr0 : r = 0 := by omega
            rw [hr0]
            simp only [show ¬ (1 ≤ 0) by decide, ↓reduceIte]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have h1j : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
            simp [h1j]
        · by_cases hrm' : r < m
          · have hmem : r + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hrm'⟩
            rw [Finset.sum_eq_single (r + 1) (fun _ _ hj ↦ by simp [hj]) (fun h ↦ absurd hmem h)]
            simp [hrm']
          · have hreq : r = m := by omega
            rw [hreq]
            simp only [lt_self_iff_false, ↓reduceIte]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjne : j ≠ m + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
            simp [hjne]
      rw [hsum_split, windowCountWeight_def]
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
          simp only [Nat.succ_eq_add_one, hsub1, hsub2]
          rw [hch, hpow1, hpow2]; ring

private lemma windowCountPMF_one_pure {px : ℝ} (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    windowCountPMF 1 px h0 h1 = PMF.pure 1 := by
  ext j
  rcases eq_or_ne j 1 with rfl | hj1
  · simp [windowCountPMF_apply, windowCountWeight_def, PMF.pure_apply]
  · simp [windowCountPMF_apply, windowCountWeight_def, PMF.pure_apply, hj1,
      show ¬ (1 ≤ j ∧ j ≤ 1) by omega]

private lemma winInf_bind_flajolet_succ {s : ℕ} {px : ℝ} (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    (windowCountPMF (s + 2) px h0 h1).bind flajoletDist =
      ((windowCountPMF (s + 1) px h0 h1).bind flajoletDist).bind fun k ↦
        (bernoulliPMF px h0 h1).bind fun inc ↦ if inc then morrisStep k else PMF.pure k := by
  rw [windowCountPMF_succ_eq (Nat.succ_pos s) h0 h1, PMF.bind_bind, PMF.bind_bind]
  congr 1; funext j
  rw [PMF.bind_map, PMF.bind_comm (flajoletDist j)]
  congr 1; funext inc
  cases inc <;> simp [flajoletDist_succ, PMF.bind_pure]

private lemma miWinInfIter_map_proj {X Y Z : Type*} [Finite Z] [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] (p : PMF (X × Y)) (xy : X × Y) (f : X × Y → Z) (proj : ℕ × ℕ × ℕ → ℕ)
    (h1 : proj (1, 1, 1) = 1)
    (hstep : ∀ k, (miInfStep p xy k).map proj =
      p.bind fun z ↦ if f z = f xy then morrisStep (proj k) else PMF.pure (proj k)) (s : ℕ) :
    (miWinInfIter p xy s).map proj =
      (windowCountPMF (s + 1) ((p.map f) (f xy)).toReal
        ENNReal.toReal_nonneg (toReal_coe_le_one (p.map f) (f xy))).bind flajoletDist := by
  set px := ((p.map f) (f xy)).toReal
  have h0 : 0 ≤ px := ENNReal.toReal_nonneg
  have h1' : px ≤ 1 := toReal_coe_le_one (p.map f) (f xy)
  induction s with
  | zero =>
    rw [miWinInfIter_zero, PMF.pure_map, h1, windowCountPMF_one_pure h0 h1', PMF.pure_bind,
      flajoletDist_succ, flajoletDist_zero, PMF.pure_bind, morrisStep_zero]
  | succ s ih =>
    rw [miWinInfIter_succ, PMF.map_bind, winInf_bind_flajolet_succ h0 h1', ← ih, PMF.bind_map]
    congr 1; funext k
    rw [hstep k]
    have hmap : (p.bind fun z ↦ if f z = f xy then morrisStep (proj k) else PMF.pure (proj k)) =
        (p.map f).bind fun w ↦ if w = f xy then morrisStep (proj k) else PMF.pure (proj k) :=
      (PMF.bind_map p f
        (fun w ↦ if w = f xy then morrisStep (proj k) else PMF.pure (proj k))).symm
    rw [hmap]
    exact bernoulli_bind_toReal_pmf (p.map f) (f xy) (morrisStep (proj k)) (PMF.pure (proj k))

/-- First marginal of `miInfEpochDist M p` equals `infCounterEpochDist M (p.map Prod.fst)`. -/
theorem miInfEpochDist_fst {X Y : Type*} [Finite X] [DecidableEq X] [DecidableEq Y]
    {M : ℕ} (hM : 2 ≤ M) (p : PMF (X × Y)) :
    (miInfEpochDist M p).map (fun k ↦ k.1) = infCounterEpochDist M (p.map Prod.fst) := by
  rw [miInfEpochDist_def, infCounterEpochDist_def, PMF.map_bind, PMF.bind_map]
  congr 1; funext xy
  rw [PMF.map_bind]
  ext k
  dsimp only [Function.comp_def]
  rw [PMF.bind_apply, epochCountDist_def, PMF.bind_bind, PMF.bind_apply]
  refine tsum_congr fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1), zero_mul, zero_mul]
  · have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)
    rw [miWinInfIter_map_proj p xy Prod.fst (fun k ↦ k.1) rfl
      (fun k ↦ (miInfStep_map_coord_aux p xy k).1) (m - 1), hm_eq]

/-- Second marginal of `miInfEpochDist M p` equals `infCounterEpochDist M (p.map Prod.snd)`. -/
theorem miInfEpochDist_snd {X Y : Type*} [Finite Y] [DecidableEq X] [DecidableEq Y]
    {M : ℕ} (hM : 2 ≤ M) (p : PMF (X × Y)) :
    (miInfEpochDist M p).map (fun k ↦ k.2.1) = infCounterEpochDist M (p.map Prod.snd) := by
  rw [miInfEpochDist_def, infCounterEpochDist_def, PMF.map_bind, PMF.bind_map]
  congr 1; funext xy
  rw [PMF.map_bind]
  ext k
  dsimp only [Function.comp_def]
  rw [PMF.bind_apply, epochCountDist_def, PMF.bind_bind, PMF.bind_apply]
  refine tsum_congr fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1), zero_mul, zero_mul]
  · have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)
    rw [miWinInfIter_map_proj p xy Prod.snd (fun k ↦ k.2.1) rfl
      (fun k ↦ (miInfStep_map_coord_aux p xy k).2.1) (m - 1), hm_eq]

/-- Third marginal of `miInfEpochDist M p` equals `infCounterEpochDist M p`. -/
theorem miInfEpochDist_thd {X Y : Type*} [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y]
    {M : ℕ} (hM : 2 ≤ M) (p : PMF (X × Y)) :
    (miInfEpochDist M p).map (fun k ↦ k.2.2) = infCounterEpochDist M p := by
  rw [miInfEpochDist_def, infCounterEpochDist_def, PMF.map_bind]
  congr 1; funext xy
  rw [PMF.map_bind]
  ext k
  rw [PMF.bind_apply, epochCountDist_def, PMF.bind_bind, PMF.bind_apply]
  refine tsum_congr fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1), zero_mul, zero_mul]
  · have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)
    have hid : p.map id = p := PMF.map_id p
    rw [miWinInfIter_map_proj p xy id (fun k ↦ k.2.2) rfl
      (fun k ↦ (miInfStep_map_coord_aux p xy k).2.2) (m - 1), hm_eq, hid]
    rfl

private lemma pmf_le_map_apply {α β : Type*} (q : PMF α) (f : α → β) (a : α) :
    q a ≤ q.map f (f a) := by
  classical
  rw [PMF.map_apply]
  calc q a = (if f a = f a then q a else 0) := by simp
    _ ≤ ∑' b : α, if f a = f b then q b else 0 :=
      le_tsum (fun b ↦ if f a = f b then q b else 0) a

/-- For `2 ≤ M`, any triple with a zero coordinate has zero mass under `miInfEpochDist M p`. -/
theorem miInfEpochDist_zero_coord {X Y : Type*} [Finite X] [Finite Y]
    [DecidableEq X] [DecidableEq Y] {M : ℕ} (hM : 2 ≤ M) (p : PMF (X × Y))
    {k : ℕ × ℕ × ℕ} (hk : k.1 = 0 ∨ k.2.1 = 0 ∨ k.2.2 = 0) :
    miInfEpochDist M p k = 0 := by
  rcases hk with h | h | h
  · have hle := pmf_le_map_apply (miInfEpochDist M p) (fun t ↦ t.1) k
    rw [h, miInfEpochDist_fst hM p, infCounterEpochDist_zero hM] at hle
    exact le_antisymm hle zero_le
  · have hle := pmf_le_map_apply (miInfEpochDist M p) (fun t ↦ t.2.1) k
    rw [h, miInfEpochDist_snd hM p, infCounterEpochDist_zero hM] at hle
    exact le_antisymm hle zero_le
  · have hle := pmf_le_map_apply (miInfEpochDist M p) (fun t ↦ t.2.2) k
    rw [h, miInfEpochDist_thd hM p, infCounterEpochDist_zero hM] at hle
    exact le_antisymm hle zero_le

end CoupledThreeCounter

/-! ### 2. Lemma `lem:biasMIsmall`: Infinite-Counter Bias for Mutual Information -/

section InfiniteBiasMI

/-- Finite-`(n, m)` bias correction `φ_c(n, m)` for `lem:biasMIsmall` (Theorem 2, lines 745–750).
-/
def phiMI (c : ℝ) (n m : ℕ) : ℝ :=
  (Real.exp 1 + 1) * (n * m : ℝ) ^ (-(c - 1) + morrisV (n * m) c 1) +
    3 * min 1 (psiCConst * (n * m : ℝ) ^ (-(c - 1) / 2 + morrisV (n * m) c (1 / 2)))

lemma phiMI_def (c : ℝ) (n m : ℕ) :
    phiMI c n m =
      (Real.exp 1 + 1) * (n * m : ℝ) ^ (-(c - 1) + morrisV (n * m) c 1) +
        3 * min 1 (psiCConst * (n * m : ℝ) ^ (-(c - 1) / 2 + morrisV (n * m) c (1 / 2))) := by
  rfl

/-- Expected uncentered counter combination `E[C_{N_X}^∞ + C_{N_Y}^∞ - C_{N_{XY}}^∞]` over one
clock epoch. -/
def miInfDiffExpect {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : ℕ) (p : PMF (X × Y)) : ℝ :=
  ∑' k : ℕ × ℕ × ℕ, ((k.1 : ℝ) + (k.2.1 : ℝ) - (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal

lemma miInfDiffExpect_def {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : ℕ) (p : PMF (X × Y)) :
    miInfDiffExpect M p =
      ∑' k : ℕ × ℕ × ℕ,
        ((k.1 : ℝ) + (k.2.1 : ℝ) - (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal := by
  rfl

lemma tsum_map_nat_mul_eq {α : Type*} (q : PMF α) (f : α → ℕ)
    (hsumm : Summable fun m : ℕ ↦ (m : ℝ) * (q.map f m).toReal) :
    Summable (fun a : α ↦ (f a : ℝ) * (q a).toReal) ∧
      (∑' a : α, (f a : ℝ) * (q a).toReal) = ∑' m : ℕ, (m : ℝ) * (q.map f m).toReal := by
  have henn : (∑' a : α, ENNReal.ofReal ((f a : ℝ) * (q a).toReal)) =
      ∑' m : ℕ, ENNReal.ofReal ((m : ℝ) * (q.map f m).toReal) := by
    have hL : (∑' a : α, ENNReal.ofReal ((f a : ℝ) * (q a).toReal)) =
        ∑' a : α, (f a : ℝ≥0∞) * q a := by
      refine tsum_congr fun a ↦ ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (PMF.apply_ne_top q a)]
    have hR : (∑' m : ℕ, ENNReal.ofReal ((m : ℝ) * (q.map f m).toReal)) =
        ∑' m : ℕ, (m : ℝ≥0∞) * q.map f m := by
      refine tsum_congr fun m ↦ ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ m)]
    rw [hL, hR]
    simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun a ↦ ?_
    rw [tsum_eq_single (f a) (fun m hm ↦ by simp [hm])]
    simp
  have hne_top_r : (∑' m : ℕ, ENNReal.ofReal ((m : ℝ) * (q.map f m).toReal)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  have hne_top_l : (∑' a : α, ENNReal.ofReal ((f a : ℝ) * (q a).toReal)) ≠ ⊤ :=
    henn.symm ▸ hne_top_r
  have hs_l : Summable (fun a : α ↦ (f a : ℝ) * (q a).toReal) :=
    (ENNReal.summable_toReal hne_top_l).congr fun a ↦ ENNReal.toReal_ofReal (by positivity)
  have hto := congrArg ENNReal.toReal henn
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top),
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)] at hto
  have h1 : ∑' a : α, (ENNReal.ofReal ((f a : ℝ) * (q a).toReal)).toReal =
      ∑' a : α, (f a : ℝ) * (q a).toReal :=
    tsum_congr fun _ ↦ ENNReal.toReal_ofReal (by positivity)
  have h2 : ∑' m : ℕ, (ENNReal.ofReal ((m : ℝ) * (q.map f m).toReal)).toReal =
      ∑' m : ℕ, (m : ℝ) * (q.map f m).toReal :=
    tsum_congr fun _ ↦ ENNReal.toReal_ofReal (by positivity)
  rw [h1, h2] at hto
  exact ⟨hs_l, hto⟩

lemma miInfEpochDist_coord_summable {X Y : Type*} [Finite X] [Finite Y]
    [DecidableEq X] [DecidableEq Y] {M : ℕ} (hM : 2 ≤ M) (p : PMF (X × Y)) :
    Summable (fun k : ℕ × ℕ × ℕ ↦ (k.1 : ℝ) * (miInfEpochDist M p k).toReal) ∧
      Summable (fun k : ℕ × ℕ × ℕ ↦ (k.2.1 : ℝ) * (miInfEpochDist M p k).toReal) ∧
      Summable (fun k : ℕ × ℕ × ℕ ↦ (k.2.2 : ℝ) * (miInfEpochDist M p k).toReal) := by
  have h1 := (tsum_map_nat_mul_eq (miInfEpochDist M p) (fun k ↦ k.1)
    ((miInfEpochDist_fst hM p).symm ▸ infCounterExpect_summable hM (p.map Prod.fst))).1
  have h2 := (tsum_map_nat_mul_eq (miInfEpochDist M p) (fun k ↦ k.2.1)
    ((miInfEpochDist_snd hM p).symm ▸ infCounterExpect_summable hM (p.map Prod.snd))).1
  have h3 := (tsum_map_nat_mul_eq (miInfEpochDist M p) (fun k ↦ k.2.2)
    ((miInfEpochDist_thd hM p).symm ▸ infCounterExpect_summable hM p)).1
  exact ⟨h1, h2, h3⟩

theorem miInfDiffExpect_eq {X Y : Type*} [Finite X] [Finite Y]
    [DecidableEq X] [DecidableEq Y] {M : ℕ} (hM : 2 ≤ M) (p : PMF (X × Y)) :
    miInfDiffExpect M p =
      infCounterExpect M (p.map Prod.fst) + infCounterExpect M (p.map Prod.snd) -
        infCounterExpect M p := by
  have h1 := tsum_map_nat_mul_eq (miInfEpochDist M p) (fun k ↦ k.1)
    ((miInfEpochDist_fst hM p).symm ▸ infCounterExpect_summable hM (p.map Prod.fst))
  have h2 := tsum_map_nat_mul_eq (miInfEpochDist M p) (fun k ↦ k.2.1)
    ((miInfEpochDist_snd hM p).symm ▸ infCounterExpect_summable hM (p.map Prod.snd))
  have h3 := tsum_map_nat_mul_eq (miInfEpochDist M p) (fun k ↦ k.2.2)
    ((miInfEpochDist_thd hM p).symm ▸ infCounterExpect_summable hM p)
  rw [miInfDiffExpect_def]
  have hrew : (fun k : ℕ × ℕ × ℕ ↦
      ((k.1 : ℝ) + (k.2.1 : ℝ) - (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal) =
      fun k ↦ ((k.1 : ℝ) * (miInfEpochDist M p k).toReal +
        (k.2.1 : ℝ) * (miInfEpochDist M p k).toReal) -
        (k.2.2 : ℝ) * (miInfEpochDist M p k).toReal := funext fun _ ↦ by ring
  rw [hrew, (h1.1.add h2.1).tsum_sub h3.1, h1.1.tsum_add h2.1, h1.2, h2.2, h3.2,
    miInfEpochDist_fst hM p, miInfEpochDist_snd hM p, miInfEpochDist_thd hM p,
    infCounterExpect_def, infCounterExpect_def, infCounterExpect_def]

lemma four_le_clockStates_prod {n m : ℕ} {c : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hc : 1 < c) :
    4 ≤ clockStates (n * m) c := by
  have hnm4 : 4 ≤ n * m := by nlinarith
  have hpow4 : (4 : ℝ) < ((n * m : ℕ) : ℝ) ^ c := by
    have h41 : (1 : ℝ) < ((n * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n * m)
    calc (4 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast hnm4
      _ = ((n * m : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < ((n * m : ℕ) : ℝ) ^ c := Real.rpow_lt_rpow_of_exponent_lt h41 hc
  have hceil : 4 < Nat.ceil (((n * m : ℕ) : ℝ) ^ c) := by
    exact_mod_cast lt_of_lt_of_le hpow4 (Nat.le_ceil _)
  have hclog : 2 < clockBits (n * m) c := by
    rw [clockBits_def, Nat.lt_clog_iff_pow_lt one_lt_two]
    simpa using hceil
  rw [clockStates_def]
  omega

lemma card_prod_lt_two_pow_clockStates_sub_one {n m : ℕ} {c : ℝ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hc : 1 < c) :
    ((n * m : ℕ) : ℝ) < (2 : ℝ) ^ (clockStates (n * m) c - 1) := by
  have hnm4 : 4 ≤ n * m := by nlinarith
  have h1 : (1 : ℝ) < ((n * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n * m)
  have hlt : ((n * m : ℕ) : ℝ) < ((n * m : ℕ) : ℝ) ^ c := by
    calc ((n * m : ℕ) : ℝ) = ((n * m : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < ((n * m : ℕ) : ℝ) ^ c := Real.rpow_lt_rpow_of_exponent_lt h1 hc
  have h2 : ((n * m : ℕ) : ℝ) ^ c ≤ (2 : ℝ) ^ clockBits (n * m) c := le_two_pow_clockBits
  rw [clockStates_def, Nat.add_sub_cancel]
  exact hlt.trans_le h2

/-- **Lemma `lem:biasMIsmall`** (`EntropyPaper.tex`, lines 742–750):
for `2 ≤ n`, `2 ≤ m`, `1 < c`, and `M = clockStates (n * m) c`,
`|E[C̄_{N_X}^∞ + C̄_{N_Y}^∞ - C̄_{N_{XY}}^∞] + I(X; Y)| ≤ 3 · 10^{-5} + φ_c(n, m)`. -/
theorem lem_biasMIsmall {n m : ℕ} {c : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hc : 1 < c)
    (p : PMF (Fin n × Fin m)) :
    |centeredInfCounterExpect (clockStates (n * m) c) (p.map Prod.fst) +
      centeredInfCounterExpect (clockStates (n * m) c) (p.map Prod.snd) -
      centeredInfCounterExpect (clockStates (n * m) c) p + mutualInfoBits p| ≤
      3 * (10 : ℝ) ^ (-5 : ℤ) + phiMI c n m := by
  set M := clockStates (n * m) c
  have hM4 : 4 ≤ M := four_le_clockStates_prod hn hm hc
  have hM3 : 3 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hnm4 : 4 ≤ n * m := by nlinarith
  have hcard_nm : (Fintype.card (Fin n × Fin m) : ℝ) < (2 : ℝ) ^ (M - 1) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      card_prod_lt_two_pow_clockStates_sub_one hn hm hc
  have hnm_lt : (n : ℝ) * (m : ℝ) < (2 : ℝ) ^ (M - 1) := by
    simpa [Nat.cast_mul] using card_prod_lt_two_pow_clockStates_sub_one hn hm hc
  have hcard_n : (Fintype.card (Fin n) : ℝ) < (2 : ℝ) ^ (M - 1) := by
    have hle : (n : ℝ) ≤ (n : ℝ) * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    simpa [Fintype.card_fin] using hle.trans_lt hnm_lt
  have hcard_m : (Fintype.card (Fin m) : ℝ) < (2 : ℝ) ^ (M - 1) := by
    have hle : (m : ℝ) ≤ (n : ℝ) * (m : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    simpa [Fintype.card_fin] using hle.trans_lt hnm_lt
  have hid :
      centeredInfCounterExpect M (p.map Prod.fst) +
        centeredInfCounterExpect M (p.map Prod.snd) -
        centeredInfCounterExpect M p + mutualInfoBits p =
      (logRatioExpect M (p.map Prod.fst) + logRatioExpect M (p.map Prod.snd) -
        logRatioExpect M p) +
        (gammaExpect M (p.map Prod.fst) + gammaExpect M (p.map Prod.snd) -
          gammaExpect M p) := by
    rw [centeredInfCounterExpect_def, centeredInfCounterExpect_def, centeredInfCounterExpect_def,
      infCounterExpect_eq hM2 (p.map Prod.fst), infCounterExpect_eq hM2 (p.map Prod.snd),
      infCounterExpect_eq hM2 p, mutualInfoBits_def]
    ring
  rw [hid]
  have hlr_x := lem_smallratio_general hM2 (p.map Prod.fst)
  have hlr_y := lem_smallratio_general hM2 (p.map Prod.snd)
  have hlr_xy := lem_smallratio_general hM2 p
  simp only [Fintype.card_fin, Fintype.card_prod] at hlr_x hlr_y hlr_xy
  have hnm_sum : (n : ℝ) + (m : ℝ) ≤ (n : ℝ) * (m : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hE1 := (expect_clockTime_neg_rpow (n := n * m) (c := c) (α := 1) (by omega) hc
    zero_lt_one le_rfl).2
  have hE1_eq : (∑' m' : ℕ, (m' : ℝ)⁻¹ * (clockTimeDist M m').toReal) =
      ∑' m' : ℕ, (m' : ℝ) ^ (-(1 : ℝ)) * (clockTimeDist M m').toReal := by
    refine tsum_congr fun m' ↦ ?_
    rw [Real.rpow_neg_one]
  have hnm_pos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by positivity
  have hEnn : 0 ≤ ∑' m' : ℕ, (m' : ℝ)⁻¹ * (clockTimeDist M m').toReal :=
    tsum_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
  have hlr_abs :
      |logRatioExpect M (p.map Prod.fst) + logRatioExpect M (p.map Prod.snd) -
        logRatioExpect M p| ≤
        (Real.exp 1 + 1) * (n * m : ℝ) ^ (-(c - 1) + morrisV (n * m) c 1) := by
    have hhi : logRatioExpect M (p.map Prod.fst) + logRatioExpect M (p.map Prod.snd) -
        logRatioExpect M p ≤ (n : ℝ) * (m : ℝ) *
          ∑' m' : ℕ, (m' : ℝ)⁻¹ * (clockTimeDist M m').toReal := by
      have hsum : ((n : ℝ) + (m : ℝ)) * ∑' m' : ℕ, (m' : ℝ)⁻¹ * (clockTimeDist M m').toReal ≤
          (n : ℝ) * (m : ℝ) * ∑' m' : ℕ, (m' : ℝ)⁻¹ * (clockTimeDist M m').toReal :=
        mul_le_mul_of_nonneg_right hnm_sum hEnn
      linarith
    have hlo : -((n : ℝ) * (m : ℝ) * ∑' m' : ℕ, (m' : ℝ)⁻¹ * (clockTimeDist M m').toReal) ≤
        logRatioExpect M (p.map Prod.fst) + logRatioExpect M (p.map Prod.snd) -
        logRatioExpect M p := by
      push_cast at hlr_xy
      linarith
    have hmul : (n : ℝ) * (m : ℝ) * ∑' m' : ℕ, (m' : ℝ)⁻¹ * (clockTimeDist M m').toReal ≤
        (Real.exp 1 + 1) * (n * m : ℝ) ^ (-(c - 1) + morrisV (n * m) c 1) := by
      rw [hE1_eq]
      calc (n : ℝ) * (m : ℝ) * ∑' m' : ℕ, (m' : ℝ) ^ (-(1 : ℝ)) * (clockTimeDist M m').toReal
          ≤ (n : ℝ) * (m : ℝ) * ((Real.exp 1 + 1) *
              ((n * m : ℕ) : ℝ) ^ (-c * 1 + morrisV (n * m) c 1)) :=
            mul_le_mul_of_nonneg_left hE1 hnm_pos.le
        _ = (Real.exp 1 + 1) * (((n : ℝ) * (m : ℝ)) ^ (1 : ℝ) *
              ((n : ℝ) * (m : ℝ)) ^ (-c * 1 + morrisV (n * m) c 1)) := by
            push_cast; rw [Real.rpow_one]; ring
        _ = (Real.exp 1 + 1) * (n * m : ℝ) ^ (-(c - 1) + morrisV (n * m) c 1) := by
            rw [← Real.rpow_add hnm_pos]; congr 2; ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hEhalf := (expect_clockTime_neg_rpow (n := n * m) (c := c) (α := 1 / 2)
    (by omega) hc (by norm_num) (by norm_num)).2
  have hg_x := lem_gammaB_general hM3 hcard_n (p.map Prod.fst)
  have hg_y := lem_gammaB_general hM3 hcard_m (p.map Prod.snd)
  have hg_xy := lem_gammaB_general hM3 hcard_nm p
  have hpsi_bd : ∀ (K' : ℕ), K' ≤ n * m →
      2 * (10 : ℝ) ^ 8 * Real.sqrt K' *
        ∑' m' : ℕ, (m' : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m').toReal ≤
      psiCConst * (n * m : ℝ) ^ (-(c - 1) / 2 + morrisV (n * m) c (1 / 2)) := fun K' hK' ↦ by
    have hK_le : Real.sqrt K' ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hK')
    have hS_nn : 0 ≤ ∑' m' : ℕ, (m' : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m').toReal :=
      tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg
    calc 2 * (10 : ℝ) ^ 8 * Real.sqrt K' *
          ∑' m' : ℕ, (m' : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m').toReal
        ≤ 2 * (10 : ℝ) ^ 8 * Real.sqrt ((n : ℝ) * (m : ℝ)) *
            ∑' m' : ℕ, (m' : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m').toReal := by
          gcongr
      _ ≤ 2 * (10 : ℝ) ^ 8 * Real.sqrt ((n : ℝ) * (m : ℝ)) *
            ((Real.exp 1 + 1) * ((n * m : ℕ) : ℝ) ^ (-c * (1 / 2) + morrisV (n * m) c (1 / 2))) :=
          mul_le_mul_of_nonneg_left hEhalf (by positivity)
      _ = psiCConst * (((n : ℝ) * (m : ℝ)) ^ (1 / 2 : ℝ) *
            ((n : ℝ) * (m : ℝ)) ^ (-c * (1 / 2) + morrisV (n * m) c (1 / 2))) := by
          rw [psiCConst_def, Real.sqrt_eq_rpow]; push_cast; ring
      _ = psiCConst * (n * m : ℝ) ^ (-(c - 1) / 2 + morrisV (n * m) c (1 / 2)) := by
          rw [← Real.rpow_add hnm_pos]; congr 2; ring
  have hgx_le : |gammaExpect M (p.map Prod.fst)| ≤ (10 : ℝ) ^ (-5 : ℤ) +
      min 1 (psiCConst * (n * m : ℝ) ^ (-(c - 1) / 2 + morrisV (n * m) c (1 / 2))) := by
    have hb := hpsi_bd n (Nat.le_mul_of_pos_right n (by omega))
    simp only [Fintype.card_fin] at hg_x
    linarith [min_le_min_left (1 : ℝ) hb]
  have hgy_le : |gammaExpect M (p.map Prod.snd)| ≤ (10 : ℝ) ^ (-5 : ℤ) +
      min 1 (psiCConst * (n * m : ℝ) ^ (-(c - 1) / 2 + morrisV (n * m) c (1 / 2))) := by
    have hb := hpsi_bd m (Nat.le_mul_of_pos_left m (by omega))
    simp only [Fintype.card_fin] at hg_y
    linarith [min_le_min_left (1 : ℝ) hb]
  have hgxy_le : |gammaExpect M p| ≤ (10 : ℝ) ^ (-5 : ℤ) +
      min 1 (psiCConst * (n * m : ℝ) ^ (-(c - 1) / 2 + morrisV (n * m) c (1 / 2))) := by
    have hb := hpsi_bd (n * m) le_rfl
    rw [Nat.cast_mul] at hb
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hg_xy
    linarith [min_le_min_left (1 : ℝ) hb]
  have hg_abs : |gammaExpect M (p.map Prod.fst) + gammaExpect M (p.map Prod.snd) -
      gammaExpect M p| ≤
      3 * (10 : ℝ) ^ (-5 : ℤ) +
        3 * min 1 (psiCConst * (n * m : ℝ) ^ (-(c - 1) / 2 + morrisV (n * m) c (1 / 2))) := by
    have h1 := abs_add_le (gammaExpect M (p.map Prod.fst) + gammaExpect M (p.map Prod.snd))
      (-gammaExpect M p)
    have h2 := abs_add_le (gammaExpect M (p.map Prod.fst)) (gammaExpect M (p.map Prod.snd))
    rw [abs_neg, ← sub_eq_add_neg] at h1
    linarith
  rw [phiMI_def]
  exact (abs_add_le _ _).trans (by linarith)

/-- Paper exponent helper `d_c(n, α) = n^{-α (c - 1) + v_n(α)}` from Lemma `lem:biasMIsmall`
(lines 743–745). -/
def morrisD (c : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  (n : ℝ) ^ (-α * (c - 1) + morrisV n c α)

lemma morrisD_def (c : ℝ) (n : ℕ) (α : ℝ) :
    morrisD c n α = (n : ℝ) ^ (-α * (c - 1) + morrisV n c α) := by
  rfl

/-- Verbatim statement expression `φ_c(n, m)` from Lemma `lem:biasMIsmall` (`EntropyPaper.tex`,
lines 743–745):
`2(e + 1) max{d_c(n, 1), d_c(m, 1)} + 3 min{1, C max{d_c(n, 1/2), d_c(m, 1/2), d_c(nm, 1/2)}}`.
See `not_phiPaper_isBigO` proving this verbatim formula violates the line-783 asymptotic for every
`c > 1` on unbalanced alphabets `(n, m) = (2^(k^2), 2^k)`. -/
def phiPaper (c : ℝ) (n m : ℕ) : ℝ :=
  2 * (Real.exp 1 + 1) * max (morrisD c n 1) (morrisD c m 1) +
    3 * min 1 (psiCConst * max (morrisD c n (1 / 2))
      (max (morrisD c m (1 / 2)) (morrisD c (n * m) (1 / 2))))

lemma phiPaper_def (c : ℝ) (n m : ℕ) :
    phiPaper c n m =
      2 * (Real.exp 1 + 1) * max (morrisD c n 1) (morrisD c m 1) +
        3 * min 1 (psiCConst * max (morrisD c n (1 / 2))
          (max (morrisD c m (1 / 2)) (morrisD c (n * m) (1 / 2)))) := by
  rfl

/-- Exact erratum witness for Lemma `lem:biasMIsmall` (line 745 vs. line 783): for EVERY `c > 1`,
`phiPaper c n m` is NOT `O(min {2^{√(log₂ n)} n^{-(c-1)/2}, 2^{√(log₂ m)} m^{-(c-1)/2}})` along
`atTop ×ˢ atTop`, witnessed along `(n, m) = (2^(k^2), 2^k)`. -/
theorem not_phiPaper_isBigO {c : ℝ} (hc : 1 < c) :
    ¬ ((fun p : ℕ × ℕ ↦ phiPaper c p.1 p.2) =O[atTop ×ˢ atTop]
        (fun p : ℕ × ℕ ↦
          min ((2 : ℝ) ^ Real.sqrt (Real.logb 2 p.1) * (p.1 : ℝ) ^ (-(c - 1) / 2))
            ((2 : ℝ) ^ Real.sqrt (Real.logb 2 p.2) * (p.2 : ℝ) ^ (-(c - 1) / 2)))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨K, hK⟩ := hO
  have hk_sq : Tendsto (fun k : ℕ ↦ k ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have h2p : Tendsto (fun k : ℕ ↦ (2 : ℕ) ^ k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ hk.trans (Nat.lt_two_pow_self).le⟩
  have hseq : Tendsto (fun k : ℕ ↦ (2 ^ (k ^ 2), 2 ^ k)) atTop (atTop ×ˢ atTop) :=
    (h2p.comp hk_sq).prodMk h2p
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hseq.eventually hK)
  have hCpos : 0 < psiCConst := by rw [psiCConst_def]; positivity
  set K' : ℝ := max K 0 + 1
  have hK'pos : 0 < K' := by positivity
  set d : ℝ := (c - 1) / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith
  set B1 : ℝ := max 0 (Real.logb 2 K')
  set B2 : ℝ := max 0 (Real.logb 2 (K' / (3 * psiCConst)))
  set k : ℕ := max N (max 1 (max (Nat.ceil ((B1 + 2) / d) + 1)
    (Nat.ceil (((c + 1) / 2 + B2 + 1) / d) + 1)))
  have hkN : N ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hkB1 : (B1 + 2) / d ≤ (k : ℝ) := by
    have hle : Nat.ceil ((B1 + 2) / d) + 1 ≤ k :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hc1 : (B1 + 2) / d ≤ Nat.ceil ((B1 + 2) / d) := Nat.le_ceil _
    exact hc1.trans (by exact_mod_cast (by omega : Nat.ceil ((B1 + 2) / d) ≤ k))
  have hkB2 : ((c + 1) / 2 + B2 + 1) / d ≤ (k : ℝ) := by
    have hle : Nat.ceil (((c + 1) / 2 + B2 + 1) / d) + 1 ≤ k :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hc2 : ((c + 1) / 2 + B2 + 1) / d ≤ Nat.ceil (((c + 1) / 2 + B2 + 1) / d) := Nat.le_ceil _
    exact hc2.trans (by exact_mod_cast (by omega : Nat.ceil (((c + 1) / 2 + B2 + 1) / d) ≤ k))
  set n : ℕ := 2 ^ (k ^ 2)
  set m : ℕ := 2 ^ k
  have hm2 : 2 ≤ m := Nat.le_self_pow (by omega : k ≠ 0) 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_real : (m : ℝ) = (2 : ℝ) ^ (k : ℝ) := by
    dsimp [m]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  have hn_real : (n : ℝ) = (2 : ℝ) ^ ((k : ℝ) ^ 2) := by
    dsimp [n]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_pow]
  have hmv_nn : 0 ≤ morrisV m c (1 / 2) := by
    have hlogm_pos : 0 < Real.logb 2 (m : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < m))
    rw [morrisV_def]
    positivity
  have hmD_ge : (2 : ℝ) ^ (-d * (k : ℝ)) ≤ morrisD c m (1 / 2) := by
    rw [morrisD_def]
    have hexp : -(1 / 2 : ℝ) * (c - 1) ≤ -(1 / 2 : ℝ) * (c - 1) + morrisV m c (1 / 2) := by
      linarith
    have h1 : (m : ℝ) ^ (-(1 / 2 : ℝ) * (c - 1)) ≤
        (m : ℝ) ^ (-(1 / 2 : ℝ) * (c - 1) + morrisV m c (1 / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) hexp
    refine le_trans ?_ h1
    rw [hm_real, ← Real.rpow_mul zero_le_two]
    refine le_of_eq (congrArg ((2 : ℝ) ^ ·) ?_)
    dsimp [d]; ring
  have hphi_ge : 3 * min 1 (psiCConst * (2 : ℝ) ^ (-d * (k : ℝ))) ≤ phiPaper c n m := by
    rw [phiPaper_def]
    have ht1 : 0 ≤ 2 * (Real.exp 1 + 1) * max (morrisD c n 1) (morrisD c m 1) := by
      have hnD : 0 ≤ morrisD c n 1 := by rw [morrisD_def]; positivity
      have hmD1 : 0 ≤ morrisD c m 1 := by rw [morrisD_def]; positivity
      exact mul_nonneg (by positivity) (le_max_of_le_left hnD)
    have hmax_ge : (2 : ℝ) ^ (-d * (k : ℝ)) ≤
        max (morrisD c n (1 / 2)) (max (morrisD c m (1 / 2)) (morrisD c (n * m) (1 / 2))) :=
      hmD_ge.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    have hmin_ge : min 1 (psiCConst * (2 : ℝ) ^ (-d * (k : ℝ))) ≤
        min 1 (psiCConst *
          max (morrisD c n (1 / 2)) (max (morrisD c m (1 / 2)) (morrisD c (n * m) (1 / 2)))) :=
      min_le_min le_rfl (mul_le_mul_of_nonneg_left hmax_ge hCpos.le)
    linarith
  have hphi_nn : 0 ≤ phiPaper c n m :=
    (mul_nonneg (by norm_num) (le_min zero_le_one (by positivity))).trans hphi_ge
  have hlogn_eq : Real.logb 2 (n : ℝ) = (k : ℝ) ^ 2 := by
    rw [hn_real, Real.logb_rpow zero_lt_two one_lt_two.ne']
  have hsq_eq : Real.sqrt (Real.logb 2 (n : ℝ)) = (k : ℝ) := by
    rw [hlogn_eq, Real.sqrt_sq (Nat.cast_nonneg k)]
  have hg_le :
      min ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(c - 1) / 2))
          ((2 : ℝ) ^ Real.sqrt (Real.logb 2 m) * (m : ℝ) ^ (-(c - 1) / 2)) ≤
        (2 : ℝ) ^ ((k : ℝ) - d * (k : ℝ) ^ 2) := by
    refine (min_le_left _ _).trans_eq ?_
    rw [hsq_eq, hn_real, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
    refine congrArg ((2 : ℝ) ^ ·) ?_
    dsimp [d]; ring
  have hg_nn : 0 ≤
      min ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(c - 1) / 2))
        ((2 : ℝ) ^ Real.sqrt (Real.logb 2 m) * (m : ℝ) ^ (-(c - 1) / 2)) :=
    le_min (by positivity) (by positivity)
  have hKk := hN k hkN
  dsimp only at hKk
  rw [Real.norm_of_nonneg hphi_nn, Real.norm_of_nonneg hg_nn] at hKk
  have hKphi : phiPaper c n m ≤ K' * (2 : ℝ) ^ ((k : ℝ) - d * (k : ℝ) ^ 2) := by
    calc phiPaper c n m
        ≤ K * min ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(c - 1) / 2))
            ((2 : ℝ) ^ Real.sqrt (Real.logb 2 m) * (m : ℝ) ^ (-(c - 1) / 2)) := hKk
      _ ≤ K' * min ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(c - 1) / 2))
            ((2 : ℝ) ^ Real.sqrt (Real.logb 2 m) * (m : ℝ) ^ (-(c - 1) / 2)) :=
          mul_le_mul_of_nonneg_right (by dsimp [K']; linarith [le_max_left K 0]) hg_nn
      _ ≤ K' * (2 : ℝ) ^ ((k : ℝ) - d * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hg_le hK'pos.le
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hlt1 : K' * (2 : ℝ) ^ ((k : ℝ) - d * (k : ℝ) ^ 2) < 3 := by
    have hk_d : B1 + 2 ≤ d * (k : ℝ) := by
      have h1 := (div_le_iff₀ hd_pos).mp hkB1
      linarith
    have hB1_nn : 0 ≤ B1 := le_max_left _ _
    have hB1_ge : Real.logb 2 K' ≤ B1 := le_max_right _ _
    have hmul_le : (k : ℝ) * (B1 + 2) ≤ d * (k : ℝ) ^ 2 := by nlinarith
    have hkB1_le : B1 ≤ (k : ℝ) * B1 := by nlinarith
    have hexp_lt : (k : ℝ) - d * (k : ℝ) ^ 2 < -Real.logb 2 K' := by linarith
    have hpow : (2 : ℝ) ^ ((k : ℝ) - d * (k : ℝ) ^ 2) < (2 : ℝ) ^ (-Real.logb 2 K') :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
    have hK'_inv : (2 : ℝ) ^ (-Real.logb 2 K') = K'⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two one_lt_two.ne' hK'pos]
    rw [hK'_inv] at hpow
    have h1 : K' * (2 : ℝ) ^ ((k : ℝ) - d * (k : ℝ) ^ 2) < K' * K'⁻¹ :=
      mul_lt_mul_of_pos_left hpow hK'pos
    rw [mul_inv_cancel₀ hK'pos.ne'] at h1
    linarith
  have hlt2 : K' * (2 : ℝ) ^ ((k : ℝ) - d * (k : ℝ) ^ 2) <
      3 * (psiCConst * (2 : ℝ) ^ (-d * (k : ℝ))) := by
    have hk_d2 : (c + 1) / 2 + B2 + 1 ≤ d * (k : ℝ) := by
      have h1 := (div_le_iff₀ hd_pos).mp hkB2
      linarith
    have hB2_nn : 0 ≤ B2 := le_max_left _ _
    have hquad : (c + 1) / 2 * (k : ℝ) + B2 + 1 ≤ d * (k : ℝ) ^ 2 := by
      have h1 : (k : ℝ) * ((c + 1) / 2 + B2 + 1) ≤ d * (k : ℝ) ^ 2 := by nlinarith
      have h2 : B2 ≤ (k : ℝ) * B2 := by nlinarith
      linarith
    have hexp_lt : (k : ℝ) - d * (k : ℝ) ^ 2 + d * (k : ℝ) <
        -Real.logb 2 (K' / (3 * psiCConst)) := by
      have hB2_ge : Real.logb 2 (K' / (3 * psiCConst)) ≤ B2 := le_max_right _ _
      have hd_eq : (k : ℝ) + d * (k : ℝ) = ((c + 1) / 2) * (k : ℝ) := by dsimp [d]; ring
      linarith
    have hpow : (2 : ℝ) ^ ((k : ℝ) - d * (k : ℝ) ^ 2 + d * (k : ℝ)) <
        (2 : ℝ) ^ (-Real.logb 2 (K' / (3 * psiCConst))) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
    have harg_pos : 0 < K' / (3 * psiCConst) := by positivity
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two one_lt_two.ne' harg_pos,
      Real.rpow_add zero_lt_two] at hpow
    have hmul : (2 : ℝ) ^ ((k : ℝ) - d * (k : ℝ) ^ 2) <
        (K' / (3 * psiCConst))⁻¹ * (2 : ℝ) ^ (-d * (k : ℝ)) := by
      have hpos2 : 0 < (2 : ℝ) ^ (d * (k : ℝ)) := by positivity
      have hinv2 : ((2 : ℝ) ^ (d * (k : ℝ)))⁻¹ = (2 : ℝ) ^ (-d * (k : ℝ)) := by
        rw [← Real.rpow_neg zero_le_two, neg_mul]
      rw [← hinv2]
      exact (lt_mul_inv_iff₀ hpos2).mpr hpow
    calc K' * (2 : ℝ) ^ ((k : ℝ) - d * (k : ℝ) ^ 2)
        < K' * ((K' / (3 * psiCConst))⁻¹ * (2 : ℝ) ^ (-d * (k : ℝ))) :=
          mul_lt_mul_of_pos_left hmul hK'pos
      _ = 3 * (psiCConst * (2 : ℝ) ^ (-d * (k : ℝ))) := by field_simp [hK'pos.ne', hCpos.ne']
  have hlt_min : K' * (2 : ℝ) ^ ((k : ℝ) - d * (k : ℝ) ^ 2) <
      3 * min 1 (psiCConst * (2 : ℝ) ^ (-d * (k : ℝ))) := by
    by_cases hle1 : 1 ≤ psiCConst * (2 : ℝ) ^ (-d * (k : ℝ))
    · rwa [min_eq_left hle1, mul_one]
    · rwa [min_eq_right (le_of_not_ge hle1)]
  linarith

end InfiniteBiasMI

end Papers.arxiv_2406_06312

end
