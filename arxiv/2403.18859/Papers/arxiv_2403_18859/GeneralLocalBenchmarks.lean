module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maddalena Donà, Pieter Trapman, "Possible
   counter-intuitive impact of local vaccine mandates for vaccine-preventable infectious
   diseases", arXiv:2403.18859 (v1), https://arxiv.org/abs/2403.18859v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2403_18859.GeneralLocal

/-!
# General Local Infection Probabilities: `R_0 = 15` Comparisons (`Appendix B`)

Formalizes the binomial-collapsed bounds on `gwPGFGeneralLocal` and exact rational/exponential
comparisons across `p_L = 1, 1/2, 1/5` at `R_0 = 15, n_c = 25, \pi = 1/2` from Appendix B of
Maddalena Donà and Pieter Trapman, *Possible counter-intuitive impact of local vaccine mandates for
vaccine-preventable infectious diseases* (`arXiv:2403.18859v1`, `Paper.tex:374, 410–412`):

* `pMeGeneralLocal_strictAnti_pL_at_eighty`: at `v = 0.80`, `p_{me}` strictly decreases as `p_L`
  drops from `1` to `1/2` to `1/5`.
* `pL_comparison_at_eightyFive`: at `v = 0.85`, `p_{me}` still strictly decreases across
  `1 → 1/2 → 1/5`, even though `\bar{q}_{p_L}` strictly increases from `p_L = 1/2` to `p_L = 1/5`.
* `pL_comparison_at_ninety` and `barQGeneralLocal_half_lt_fifth_at_ninetyThree`: `\bar{q}_{p_L}`
  continues to increase from `p_L = 1/2` to `p_L = 1/5` at `v = 0.90` and `v = 0.93`.
* `pL_reversal_at_ninetyFive`: at `v = 0.95`, `p_L = 1` and `p_L = 1/5` are already subcritical
  (`\bar{q} = 1, p_{me} = 1`) whereas `p_L = 1/2` remains supercritical (`p_{me} < 1`), showing
  why `Paper.tex:412` states "`p_{me}` tends to decrease when `p_L` decreases".
-/

public section

namespace Papers.arxiv_2403_18859

open scoped BigOperators

/-! ### 4. Binomial-collapsed bounds on `gwPGFGeneralLocal` and `R_0 = 15` `p_L`-comparisons -/

private noncomputable def collapsedClassWeight (n_c : ℕ) (p_L u : ℝ) (j : ℕ) : ℝ :=
  ((n_c - 1).choose j : ℝ) * u ^ j * sirFinalSizeProb p_L j j *
    (1 - u * (1 - (1 - p_L) ^ (j + 1))) ^ (n_c - 1 - j)

private lemma sum_binom_sirFinalSizeProb_eq_collapsed {n_c : ℕ} (hn : 1 ≤ n_c) (p_L u : ℝ)
    {j : ℕ} (hj : j < n_c) :
    ∑ k ∈ Finset.Icc 1 n_c,
      ((n_c - 1).choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (n_c - k) *
        sirFinalSizeProb p_L (k - 1) j =
      collapsedClassWeight n_c p_L u j := by
  have hshift : ∑ k ∈ Finset.Icc 1 n_c,
        ((n_c - 1).choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (n_c - k) *
          sirFinalSizeProb p_L (k - 1) j =
      ∑ m ∈ Finset.range n_c,
        ((n_c - 1).choose m : ℝ) * u ^ m * (1 - u) ^ (n_c - 1 - m) *
          sirFinalSizeProb p_L m j := by
    refine Finset.sum_nbij' (fun k ↦ k - 1) (fun m ↦ m + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro m _; simp
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hsub : n_c - k = n_c - 1 - (k - 1) := by omega
      simp [hsub]
  rw [hshift]
  have hsplit : ∑ m ∈ Finset.range n_c,
        ((n_c - 1).choose m : ℝ) * u ^ m * (1 - u) ^ (n_c - 1 - m) * sirFinalSizeProb p_L m j =
      ∑ m ∈ Finset.Ico j n_c,
        ((n_c - 1).choose m : ℝ) * u ^ m * (1 - u) ^ (n_c - 1 - m) * sirFinalSizeProb p_L m j := by
    symm
    refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2) ?_
    intro m hm hnot
    have hmn : m < n_c := Finset.mem_range.mp hm
    have hlt : m < j := by
      by_contra hge
      exact hnot (Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hge, hmn⟩)
    rw [sirFinalSizeProb_eq_zero_of_gt hlt, mul_zero]
  rw [hsplit]
  have hreidx : ∑ m ∈ Finset.Ico j n_c,
        ((n_c - 1).choose m : ℝ) * u ^ m * (1 - u) ^ (n_c - 1 - m) * sirFinalSizeProb p_L m j =
      ((n_c - 1).choose j : ℝ) * u ^ j * sirFinalSizeProb p_L j j *
        ∑ r ∈ Finset.range (n_c - j),
          ((n_c - 1 - j).choose r : ℝ) * (u * (1 - p_L) ^ (j + 1)) ^ r *
            (1 - u) ^ (n_c - 1 - j - r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun m ↦ m - j) (fun r ↦ j + r) ?_ ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
    · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega
    · intro m hm; rw [Finset.mem_Ico] at hm; omega
    · intro r _; omega
    · intro m hm
      have hjm : j ≤ m := (Finset.mem_Ico.mp hm).1
      have hmn : m ≤ n_c - 1 := by have := (Finset.mem_Ico.mp hm).2; omega
      rw [sirFinalSizeProb_eq_mul_diag p_L hjm]
      have hchoose : ((n_c - 1).choose m : ℝ) * (m.choose j : ℝ) =
          ((n_c - 1).choose j : ℝ) * ((n_c - 1 - j).choose (m - j) : ℝ) := by
        exact_mod_cast Nat.choose_mul hjm
      have hm_eq : m = j + (m - j) := (Nat.add_sub_cancel' hjm).symm
      have hsub_eq : n_c - 1 - m = n_c - 1 - j - (m - j) := by omega
      calc
        ((n_c - 1).choose m : ℝ) * u ^ m * (1 - u) ^ (n_c - 1 - m) *
            ((m.choose j : ℝ) * sirFinalSizeProb p_L j j * (1 - p_L) ^ ((j + 1) * (m - j)))
          = (((n_c - 1).choose m : ℝ) * (m.choose j : ℝ)) * u ^ (j + (m - j)) *
              (1 - u) ^ (n_c - 1 - j - (m - j)) * sirFinalSizeProb p_L j j *
              ((1 - p_L) ^ (j + 1)) ^ (m - j) := by
            rw [← hm_eq, hsub_eq, pow_mul]; ring
        _ = (((n_c - 1).choose j : ℝ) * ((n_c - 1 - j).choose (m - j) : ℝ)) *
              (u ^ j * u ^ (m - j)) * (1 - u) ^ (n_c - 1 - j - (m - j)) *
              sirFinalSizeProb p_L j j * ((1 - p_L) ^ (j + 1)) ^ (m - j) := by
            rw [hchoose, pow_add]
        _ = ((n_c - 1).choose j : ℝ) * u ^ j * sirFinalSizeProb p_L j j *
              (((n_c - 1 - j).choose (m - j) : ℝ) * (u * (1 - p_L) ^ (j + 1)) ^ (m - j) *
                (1 - u) ^ (n_c - 1 - j - (m - j))) := by
            rw [mul_pow]; ring
  rw [hreidx, collapsedClassWeight]
  congr 1
  have hsub1 : n_c - j = (n_c - 1 - j) + 1 := by omega
  rw [hsub1]
  have hbin := add_pow (u * (1 - p_L) ^ (j + 1)) (1 - u) (n_c - 1 - j)
  have hsum1 : u * (1 - p_L) ^ (j + 1) + (1 - u) = 1 - u * (1 - (1 - p_L) ^ (j + 1)) := by ring
  rw [hsum1] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma collapsed_le_gwPGFGeneralLocal {n_c J : ℕ} (hn : 1 ≤ n_c) (hJ : J ≤ n_c)
    {p_L : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) {lamG v pi q : ℝ}
    (hv : v ≤ 1) (hpi : pi < 1) (hpiv : pi ≤ v) :
    ∑ j ∈ Finset.range J, collapsedClassWeight n_c p_L (unvaccClassProb v pi) j *
        Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ≤
      gwPGFGeneralLocal n_c p_L lamG v pi q := by
  have hu0 : 0 ≤ unvaccClassProb v pi := div_nonneg (sub_nonneg.mpr hv) (sub_pos.mpr hpi).le
  have hu1 : unvaccClassProb v pi ≤ 1 := unvaccClassProb_le_one hpi hpiv
  have h1u : 0 ≤ 1 - unvaccClassProb v pi := sub_nonneg.mpr hu1
  have htrunc : ∑ j ∈ Finset.range J, collapsedClassWeight n_c p_L (unvaccClassProb v pi) j *
        Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) =
      ∑ k ∈ Finset.Icc 1 n_c,
        ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k) *
          ∑ j ∈ Finset.range (min k J),
            sirFinalSizeProb p_L (k - 1) j *
              Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) := by
    calc
      ∑ j ∈ Finset.range J, collapsedClassWeight n_c p_L (unvaccClassProb v pi) j *
            Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q))
        = ∑ j ∈ Finset.range J,
            (∑ k ∈ Finset.Icc 1 n_c,
              ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
                (1 - unvaccClassProb v pi) ^ (n_c - k) *
                sirFinalSizeProb p_L (k - 1) j) *
              Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [sum_binom_sirFinalSizeProb_eq_collapsed hn p_L (unvaccClassProb v pi)
              ((Finset.mem_range.mp hj).trans_le hJ)]
      _ = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Icc 1 n_c,
            ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
              (1 - unvaccClassProb v pi) ^ (n_c - k) *
              (sirFinalSizeProb p_L (k - 1) j *
                Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ Finset.Icc 1 n_c, ∑ j ∈ Finset.range J,
            ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
              (1 - unvaccClassProb v pi) ^ (n_c - k) *
              (sirFinalSizeProb p_L (k - 1) j *
                Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q))) := Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 n_c,
            ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
              (1 - unvaccClassProb v pi) ^ (n_c - k) *
              ∑ j ∈ Finset.range (min k J),
                sirFinalSizeProb p_L (k - 1) j *
                  Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [← Finset.mul_sum]
            congr 1
            symm
            refine Finset.sum_subset (Finset.range_mono (min_le_right k J)) ?_
            intro j hj hnot
            rw [Finset.mem_range] at hj hnot
            have hk_le : k ≤ j := by omega
            have hlt : k - 1 < j := by
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              omega
            rw [sirFinalSizeProb_eq_zero_of_gt hlt, zero_mul]
  rw [htrunc, gwPGFGeneralLocal_def]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_left k J)) ?_
  intro j _ _
  exact mul_nonneg (sirFinalSizeProb_nonneg hp0 hp1 (k - 1) j) (Real.exp_pos _).le

private lemma gwPGFGeneralLocal_le_collapsed {n_c J : ℕ} (hn : 1 ≤ n_c) (hJ : J ≤ n_c)
    {p_L : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) {lamG v pi q : ℝ} (hlam : 0 ≤ lamG)
    (hv : v ≤ 1) (hpi : pi < 1) (hpiv : pi ≤ v) (hq1 : q ≤ 1) :
    gwPGFGeneralLocal n_c p_L lamG v pi q ≤
      Real.exp (-lamG * (1 - v) * ((J : ℝ) + 1) * (1 - q)) +
        ∑ j ∈ Finset.range J, collapsedClassWeight n_c p_L (unvaccClassProb v pi) j *
          (Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) -
            Real.exp (-lamG * (1 - v) * ((J : ℝ) + 1) * (1 - q))) := by
  have hu0 : 0 ≤ unvaccClassProb v pi := div_nonneg (sub_nonneg.mpr hv) (sub_pos.mpr hpi).le
  have hu1 : unvaccClassProb v pi ≤ 1 := unvaccClassProb_le_one hpi hpiv
  have h1u : 0 ≤ 1 - unvaccClassProb v pi := sub_nonneg.mpr hu1
  set eJ : ℝ := Real.exp (-lamG * (1 - v) * ((J : ℝ) + 1) * (1 - q))
  have hinner_le : ∀ k ∈ Finset.Icc 1 n_c,
      ∑ j ∈ Finset.range k,
        sirFinalSizeProb p_L (k - 1) j * Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ≤
      eJ + ∑ j ∈ Finset.range J, sirFinalSizeProb p_L (k - 1) j *
        (Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) - eJ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsumP : ∑ j ∈ Finset.range k, sirFinalSizeProb p_L (k - 1) j = 1 := by
      nth_rw 1 [← Nat.sub_add_cancel hk1]
      exact sum_sirFinalSizeProb_eq_one_all p_L (k - 1)
    have hJ_sum : ∑ j ∈ Finset.range J, sirFinalSizeProb p_L (k - 1) j *
          (Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) - eJ) =
        ∑ j ∈ Finset.range (min k J), sirFinalSizeProb p_L (k - 1) j *
          (Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) - eJ) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (min_le_right k J)) ?_
      intro j hj hnot
      rw [Finset.mem_range] at hj hnot
      have hlt : k - 1 < j := by omega
      rw [sirFinalSizeProb_eq_zero_of_gt hlt, zero_mul]
    rw [hJ_sum]
    have hdiff : eJ + ∑ j ∈ Finset.range (min k J), sirFinalSizeProb p_L (k - 1) j *
          (Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) - eJ) -
        ∑ j ∈ Finset.range k,
          sirFinalSizeProb p_L (k - 1) j * Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) =
        ∑ j ∈ Finset.range k \ Finset.range (min k J), sirFinalSizeProb p_L (k - 1) j *
          (eJ - Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q))) := by
      have hsub_r : Finset.range (min k J) ⊆ Finset.range k := Finset.range_mono (min_le_left k J)
      rw [← Finset.sum_sdiff hsub_r (f := fun j ↦ sirFinalSizeProb p_L (k - 1) j *
        Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)))]
      have hP_split := Finset.sum_sdiff hsub_r (f := fun j ↦ sirFinalSizeProb p_L (k - 1) j)
      rw [hsumP] at hP_split
      have heJ_eq : eJ =
          (∑ j ∈ Finset.range k \ Finset.range (min k J), sirFinalSizeProb p_L (k - 1) j) * eJ +
          (∑ j ∈ Finset.range (min k J), sirFinalSizeProb p_L (k - 1) j) * eJ := by
        rw [← add_mul, hP_split, one_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      linarith
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range k \ Finset.range (min k J),
        sirFinalSizeProb p_L (k - 1) j *
          (eJ - Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q))) := by
      refine Finset.sum_nonneg fun j hj ↦ mul_nonneg (sirFinalSizeProb_nonneg hp0 hp1 (k - 1) j) ?_
      have hj_lt : j < k := (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
      have hj_nlt : ¬ j < min k J := fun h ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_range.mpr h)
      have hJj : (J : ℝ) ≤ j := by exact_mod_cast (by omega : J ≤ j)
      have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      have hexp : Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ≤ eJ := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hlam (mul_nonneg h1v h1q)]
      linarith
    linarith
  have houter : gwPGFGeneralLocal n_c p_L lamG v pi q ≤
      ∑ k ∈ Finset.Icc 1 n_c,
        ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k) *
          (eJ + ∑ j ∈ Finset.range J, sirFinalSizeProb p_L (k - 1) j *
            (Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) - eJ)) := by
    rw [gwPGFGeneralLocal_def]
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hinner_le k hk) (by positivity)
  refine houter.trans_eq ?_
  have hsplit_sum : ∑ k ∈ Finset.Icc 1 n_c,
        ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k) *
          (eJ + ∑ j ∈ Finset.range J, sirFinalSizeProb p_L (k - 1) j *
            (Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) - eJ)) =
      (∑ k ∈ Finset.Icc 1 n_c,
        ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k)) * eJ +
        ∑ j ∈ Finset.range J,
          (∑ k ∈ Finset.Icc 1 n_c,
            ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
              (1 - unvaccClassProb v pi) ^ (n_c - k) * sirFinalSizeProb p_L (k - 1) j) *
            (Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) - eJ) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit_sum, sum_binom_Icc_eq_one hn, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [sum_binom_sirFinalSizeProb_eq_collapsed hn p_L (unvaccClassProb v pi)
    ((Finset.mem_range.mp hj).trans_le hJ)]

private lemma sirFinalSizeProb_half_diag_0123 :
    sirFinalSizeProb (1 / 2 : ℝ) 0 0 = 1 ∧
    sirFinalSizeProb (1 / 2 : ℝ) 1 1 = 1 / 2 ∧
    sirFinalSizeProb (1 / 2 : ℝ) 2 2 = 1 / 2 ∧
    sirFinalSizeProb (1 / 2 : ℝ) 3 3 = 19 / 32 := by
  have hp : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have h00 : sirFinalSizeProb (1 / 2 : ℝ) 0 0 = 1 := sirFinalSizeProb_zero_zero _
  have h11 : sirFinalSizeProb (1 / 2 : ℝ) 1 1 = 1 / 2 := sirFinalSizeProb_one_one hp
  have h20 : sirFinalSizeProb (1 / 2 : ℝ) 2 0 = 1 / 4 := by
    rw [sirFinalSizeProb_eq_mul_diag _ (Nat.zero_le 2), h00]; norm_num
  have h21 : sirFinalSizeProb (1 / 2 : ℝ) 2 1 = 1 / 4 := by
    rw [sirFinalSizeProb_eq_mul_diag _ (by omega : 1 ≤ 2), h11]; norm_num
  have h22 : sirFinalSizeProb (1 / 2 : ℝ) 2 2 = 1 / 2 := by
    have hs := sum_sirFinalSizeProb_eq_one hp 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h20, h21] at hs
    linarith
  have h30 : sirFinalSizeProb (1 / 2 : ℝ) 3 0 = 1 / 8 := by
    rw [sirFinalSizeProb_eq_mul_diag _ (Nat.zero_le 3), h00]; norm_num
  have h31 : sirFinalSizeProb (1 / 2 : ℝ) 3 1 = 3 / 32 := by
    rw [sirFinalSizeProb_eq_mul_diag _ (by omega : 1 ≤ 3), h11]; norm_num
  have h32 : sirFinalSizeProb (1 / 2 : ℝ) 3 2 = 3 / 16 := by
    rw [sirFinalSizeProb_eq_mul_diag _ (by omega : 2 ≤ 3), h22]; norm_num
  have h33 : sirFinalSizeProb (1 / 2 : ℝ) 3 3 = 19 / 32 := by
    have hs := sum_sirFinalSizeProb_eq_one hp 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h30, h31, h32] at hs
    linarith
  exact ⟨h00, h11, h22, h33⟩

private lemma sirFinalSizeProb_fifth_diag_0123 :
    sirFinalSizeProb (1 / 5 : ℝ) 0 0 = 1 ∧
    sirFinalSizeProb (1 / 5 : ℝ) 1 1 = 1 / 5 ∧
    sirFinalSizeProb (1 / 5 : ℝ) 2 2 = 13 / 125 ∧
    sirFinalSizeProb (1 / 5 : ℝ) 3 3 = 1289 / 15625 := by
  have hp : (1 / 5 : ℝ) ≠ 1 := by norm_num
  have h00 : sirFinalSizeProb (1 / 5 : ℝ) 0 0 = 1 := sirFinalSizeProb_zero_zero _
  have h11 : sirFinalSizeProb (1 / 5 : ℝ) 1 1 = 1 / 5 := sirFinalSizeProb_one_one hp
  have h20 : sirFinalSizeProb (1 / 5 : ℝ) 2 0 = 16 / 25 := by
    rw [sirFinalSizeProb_eq_mul_diag _ (Nat.zero_le 2), h00]; norm_num
  have h21 : sirFinalSizeProb (1 / 5 : ℝ) 2 1 = 32 / 125 := by
    rw [sirFinalSizeProb_eq_mul_diag _ (by omega : 1 ≤ 2), h11]; norm_num
  have h22 : sirFinalSizeProb (1 / 5 : ℝ) 2 2 = 13 / 125 := by
    have hs := sum_sirFinalSizeProb_eq_one hp 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h20, h21] at hs
    linarith
  have h30 : sirFinalSizeProb (1 / 5 : ℝ) 3 0 = 64 / 125 := by
    rw [sirFinalSizeProb_eq_mul_diag _ (Nat.zero_le 3), h00]; norm_num
  have h31 : sirFinalSizeProb (1 / 5 : ℝ) 3 1 = 768 / 3125 := by
    rw [sirFinalSizeProb_eq_mul_diag _ (by omega : 1 ≤ 3), h11]; norm_num
  have h32 : sirFinalSizeProb (1 / 5 : ℝ) 3 2 = 2496 / 15625 := by
    rw [sirFinalSizeProb_eq_mul_diag _ (by omega : 2 ≤ 3), h22]; norm_num
  have h33 : sirFinalSizeProb (1 / 5 : ℝ) 3 3 = 1289 / 15625 := by
    have hs := sum_sirFinalSizeProb_eq_one hp 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h30, h31, h32] at hs
    linarith
  exact ⟨h00, h11, h22, h33⟩

/-- Polynomial Taylor upper bound for `Real.exp (-x)` on `x ≥ 0`:
`exp (-x) ≤ 1 - x + x^2 / 2` (or via `(1 + x + ... )⁻¹` for sharp numeric certification). -/
private lemma exp_neg_le_inv_poly3 {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6)⁻¹ := by
  have hpoly : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht 4
    simpa [Finset.sum_range_succ, Nat.factorial] using hsum
  have hpos : 0 < 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by positivity
  rw [Real.exp_neg]
  exact inv_anti₀ hpos hpoly

private lemma exp_neg_ge_max_pow8 (t : ℝ) :
    (max 0 (1 - t / 8)) ^ 8 ≤ Real.exp (-t) := by
  have h1 : max 0 (1 - t / 8) ≤ Real.exp (-t / 8) :=
    max_le (Real.exp_pos _).le (by linarith [Real.add_one_le_exp (-t / 8)])
  have hpow : (max 0 (1 - t / 8)) ^ 8 ≤ (Real.exp (-t / 8)) ^ 8 :=
    pow_le_pow_left₀ (le_max_left 0 _) h1 8
  refine hpow.trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma sirFinalSizeProb_diag_step {p_L : ℝ} (hp : p_L ≠ 1) (n : ℕ) :
    sirFinalSizeProb p_L n n = 1 -
      ∑ j ∈ Finset.range n,
        (n.choose j : ℝ) * sirFinalSizeProb p_L j j * (1 - p_L) ^ ((j + 1) * (n - j)) := by
  have hsum := sum_sirFinalSizeProb_eq_one hp n
  rw [Finset.sum_range_succ] at hsum
  have hpref : ∑ j ∈ Finset.range n, sirFinalSizeProb p_L n j =
      ∑ j ∈ Finset.range n,
        (n.choose j : ℝ) * sirFinalSizeProb p_L j j * (1 - p_L) ^ ((j + 1) * (n - j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact sirFinalSizeProb_eq_mul_diag p_L (le_of_lt (Finset.mem_range.mp hj))
  linarith

private lemma sirFinalSizeProb_fifth_diag_456 :
    sirFinalSizeProb (1 / 5 : ℝ) 4 4 = 800249 / 9765625 ∧
    sirFinalSizeProb (1 / 5 : ℝ) 5 5 = 563333609 / 6103515625 ∧
    sirFinalSizeProb (1 / 5 : ℝ) 6 6 = 10611584722481 / 95367431640625 := by
  have hp : (1 / 5 : ℝ) ≠ 1 := by norm_num
  have hch : (4 : ℕ).choose 2 = 6 ∧ (5 : ℕ).choose 2 = 10 ∧ (5 : ℕ).choose 3 = 10 ∧
      (6 : ℕ).choose 2 = 15 ∧ (6 : ℕ).choose 3 = 20 ∧ (6 : ℕ).choose 4 = 15 := by decide
  rcases sirFinalSizeProb_fifth_diag_0123 with ⟨h0, h1, h2, h3⟩
  have h4 : sirFinalSizeProb (1 / 5 : ℝ) 4 4 = 800249 / 9765625 := by
    rw [sirFinalSizeProb_diag_step hp 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, hch.1]
    norm_num
  have h5 : sirFinalSizeProb (1 / 5 : ℝ) 5 5 = 563333609 / 6103515625 := by
    rw [sirFinalSizeProb_diag_step hp 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4,
      hch.2.1, hch.2.2.1]
    norm_num
  have h6 : sirFinalSizeProb (1 / 5 : ℝ) 6 6 = 10611584722481 / 95367431640625 := by
    rw [sirFinalSizeProb_diag_step hp 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5,
      hch.2.2.2.1, hch.2.2.2.2.1, hch.2.2.2.2.2]
    norm_num
  exact ⟨h4, h5, h6⟩

private lemma choose_24_values :
    (24 : ℕ).choose 0 = 1 ∧ (24 : ℕ).choose 1 = 24 ∧ (24 : ℕ).choose 2 = 276 ∧
    (24 : ℕ).choose 3 = 2024 ∧ (24 : ℕ).choose 4 = 10626 ∧
    (24 : ℕ).choose 5 = 42504 ∧ (24 : ℕ).choose 6 = 134596 := by
  have c0 : (24 : ℕ).choose 0 = 1 := Nat.choose_zero_right 24
  have c1 : (24 : ℕ).choose 1 = 24 := Nat.choose_one_right 24
  have c2 : (24 : ℕ).choose 2 = 276 := by
    have h := Nat.choose_succ_right_eq 24 1
    simp only [Nat.reduceAdd, Nat.reduceSub, c1] at h
    omega
  have c3 : (24 : ℕ).choose 3 = 2024 := by
    have h := Nat.choose_succ_right_eq 24 2
    simp only [Nat.reduceAdd, Nat.reduceSub, c2] at h
    omega
  have c4 : (24 : ℕ).choose 4 = 10626 := by
    have h := Nat.choose_succ_right_eq 24 3
    simp only [Nat.reduceAdd, Nat.reduceSub, c3] at h
    omega
  have c5 : (24 : ℕ).choose 5 = 42504 := by
    have h := Nat.choose_succ_right_eq 24 4
    simp only [Nat.reduceAdd, Nat.reduceSub, c4] at h
    omega
  have c6 : (24 : ℕ).choose 6 = 134596 := by
    have h := Nat.choose_succ_right_eq 24 5
    simp only [Nat.reduceAdd, Nat.reduceSub, c5] at h
    omega
  exact ⟨c0, c1, c2, c3, c4, c5, c6⟩

private lemma collapsedClassWeight_nonneg_half {p_L v : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1)
    (hv : v ≤ 1) (hv_ge : (1 / 2 : ℝ) ≤ v) (j : ℕ) :
    0 ≤ collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j := by
  have hpi : (1 / 2 : ℝ) < 1 := by norm_num
  have hu0 : 0 ≤ unvaccClassProb v (1 / 2) := div_nonneg (sub_nonneg.mpr hv) (by norm_num)
  have hu1 : unvaccClassProb v (1 / 2) ≤ 1 := unvaccClassProb_le_one hpi hv_ge
  rw [collapsedClassWeight]
  have hP := sirFinalSizeProb_nonneg hp0 hp1 j j
  have h1p0 : 0 ≤ 1 - p_L := sub_nonneg.mpr hp1
  have h1p1 : 1 - p_L ≤ 1 := by linarith
  have hpow0 : 0 ≤ (1 - p_L) ^ (j + 1) := pow_nonneg h1p0 (j + 1)
  have hpow1 : (1 - p_L) ^ (j + 1) ≤ 1 := pow_le_one₀ h1p0 h1p1
  have h1m : 0 ≤ 1 - unvaccClassProb v (1 / 2) * (1 - (1 - p_L) ^ (j + 1)) := by nlinarith
  positivity

private lemma sum_collapsed4_le_one {p_L v : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1)
    (hv : v ≤ 1) (hv_ge : (1 / 2 : ℝ) ≤ v) :
    ∑ j ∈ Finset.range 4, collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j ≤ 1 := by
  have hpi : (1 / 2 : ℝ) < 1 := by norm_num
  have hu0 : 0 ≤ unvaccClassProb v (1 / 2) := div_nonneg (sub_nonneg.mpr hv) (by norm_num)
  have hu1 : unvaccClassProb v (1 / 2) ≤ 1 := unvaccClassProb_le_one hpi hv_ge
  have hsum : ∀ k ∈ Finset.Icc 1 25,
      ∑ j ∈ Finset.range 4, sirFinalSizeProb p_L (k - 1) j ≤ 1 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    calc
      ∑ j ∈ Finset.range 4, sirFinalSizeProb p_L (k - 1) j
        = ∑ j ∈ Finset.range (min k 4), sirFinalSizeProb p_L (k - 1) j := by
          symm
          refine Finset.sum_subset (Finset.range_mono (min_le_right k 4)) ?_
          intro j hj hnot
          rw [Finset.mem_range] at hj hnot
          exact sirFinalSizeProb_eq_zero_of_gt (by omega)
      _ ≤ ∑ j ∈ Finset.range k, sirFinalSizeProb p_L (k - 1) j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_left k 4))
            (fun j _ _ ↦ sirFinalSizeProb_nonneg hp0 hp1 (k - 1) j)
      _ = 1 := by
          nth_rw 1 [← Nat.sub_add_cancel hk1]
          exact sum_sirFinalSizeProb_eq_one_all _ _
  let w_fun : ℕ → ℝ := fun k ↦
    ((25 - 1).choose (k - 1) : ℝ) * unvaccClassProb v (1 / 2) ^ (k - 1) *
      (1 - unvaccClassProb v (1 / 2)) ^ (25 - k)
  have hsum_eq : ∑ j ∈ Finset.range 4,
      collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j =
      ∑ k ∈ Finset.Icc 1 25,
        w_fun k * ∑ j ∈ Finset.range 4, sirFinalSizeProb p_L (k - 1) j := by
    calc
      ∑ j ∈ Finset.range 4, collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j
        = ∑ j ∈ Finset.range 4, ∑ k ∈ Finset.Icc 1 25,
            w_fun k * sirFinalSizeProb p_L (k - 1) j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          exact (sum_binom_sirFinalSizeProb_eq_collapsed (by decide) p_L
            (unvaccClassProb v (1 / 2)) ((Finset.mem_range.mp hj).trans_le (by decide))).symm
      _ = ∑ k ∈ Finset.Icc 1 25, ∑ j ∈ Finset.range 4,
            w_fun k * sirFinalSizeProb p_L (k - 1) j :=
          Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 25,
            w_fun k * ∑ j ∈ Finset.range 4, sirFinalSizeProb p_L (k - 1) j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum]
  calc
    ∑ j ∈ Finset.range 4, collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j
      ≤ ∑ k ∈ Finset.Icc 1 25, w_fun k * 1 := by
          rw [hsum_eq]
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hsum k hk) ?_
          have h1u : 0 ≤ 1 - unvaccClassProb v (1 / 2) := sub_nonneg.mpr hu1
          dsimp [w_fun]; positivity
    _ = 1 := by
      simpa [w_fun] using sum_binom_Icc_eq_one (n_c := 25) (by decide) (unvaccClassProb v (1 / 2))

private lemma collapsed4_ub {p_L lamG v q : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1)
    (hlam : 0 ≤ lamG) (hv : v ≤ 1) (hv_ge : (1 / 2 : ℝ) ≤ v) (hq1 : q ≤ 1) :
    gwPGFGeneralLocal 25 p_L lamG v (1 / 2) q ≤
      (1 + lamG * (1 - v) * 5 * (1 - q) + (lamG * (1 - v) * 5 * (1 - q)) ^ 2 / 2 +
        (lamG * (1 - v) * 5 * (1 - q)) ^ 3 / 6)⁻¹ +
      ∑ j ∈ Finset.range 4,
        collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j *
          ((1 + lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q) +
              (lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ^ 2 / 2 +
              (lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ^ 3 / 6)⁻¹ -
            (1 + lamG * (1 - v) * 5 * (1 - q) + (lamG * (1 - v) * 5 * (1 - q)) ^ 2 / 2 +
              (lamG * (1 - v) * 5 * (1 - q)) ^ 3 / 6)⁻¹) := by
  have hpi : (1 / 2 : ℝ) < 1 := by norm_num
  have hle := gwPGFGeneralLocal_le_collapsed (n_c := 25) (J := 4) (by decide) (by decide)
    hp0 hp1 hlam hv hpi hv_ge hq1
  rw [show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num] at hle
  refine hle.trans ?_
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hwt_nonneg : ∀ j ∈ Finset.range 4,
      0 ≤ collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j :=
    fun j _ ↦ collapsedClassWeight_nonneg_half hp0 hp1 hv hv_ge j
  have hwt_sum_le : ∑ j ∈ Finset.range 4,
      collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j ≤ 1 :=
    sum_collapsed4_le_one hp0 hp1 hv hv_ge
  set e4 := Real.exp (-lamG * (1 - v) * 5 * (1 - q))
  set u4 := (1 + lamG * (1 - v) * 5 * (1 - q) + (lamG * (1 - v) * 5 * (1 - q)) ^ 2 / 2 +
    (lamG * (1 - v) * 5 * (1 - q)) ^ 3 / 6)⁻¹
  have he4 : e4 ≤ u4 := by
    have h := exp_neg_le_inv_poly3 (t := lamG * (1 - v) * 5 * (1 - q)) (by positivity)
    simpa [e4, u4, mul_assoc] using h
  have hej : ∀ j ∈ Finset.range 4,
      Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ≤
      (1 + lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q) +
        (lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ^ 2 / 2 +
        (lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ^ 3 / 6)⁻¹ := by
    intro j _
    have h := exp_neg_le_inv_poly3 (t := lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) (by positivity)
    simpa [mul_assoc] using h
  have hrewrite1 : e4 + ∑ j ∈ Finset.range 4,
        collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j *
          (Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) - e4) =
      (1 - ∑ j ∈ Finset.range 4,
          collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j) * e4 +
        ∑ j ∈ Finset.range 4, collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j *
          Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hrewrite2 : u4 + ∑ j ∈ Finset.range 4,
        collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j *
          ((1 + lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q) +
              (lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ^ 2 / 2 +
              (lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ^ 3 / 6)⁻¹ - u4) =
      (1 - ∑ j ∈ Finset.range 4,
          collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j) * u4 +
        ∑ j ∈ Finset.range 4, collapsedClassWeight 25 p_L (unvaccClassProb v (1 / 2)) j *
          (1 + lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q) +
            (lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ^ 2 / 2 +
            (lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ^ 3 / 6)⁻¹ := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  change e4 + _ ≤ u4 + _
  rw [hrewrite1, hrewrite2]
  refine add_le_add (mul_le_mul_of_nonneg_left he4 (sub_nonneg.mpr hwt_sum_le)) ?_
  exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hej j hj) (hwt_nonneg j hj)

private lemma collapsed4_lb_fifth {lamG v q : ℝ} (hv : v ≤ 1) (hv_ge : (1 / 2 : ℝ) ≤ v) :
    ∑ j ∈ Finset.range 4, collapsedClassWeight 25 (1 / 5) (unvaccClassProb v (1 / 2)) j *
        (max 0 (1 - lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q) / 8)) ^ 8 ≤
      gwPGFGeneralLocal 25 (1 / 5) lamG v (1 / 2) q := by
  have hpi : (1 / 2 : ℝ) < 1 := by norm_num
  refine le_trans ?_ (collapsed_le_gwPGFGeneralLocal (n_c := 25) (J := 4) (by decide) (by decide)
    (by norm_num) (by norm_num) hv hpi hv_ge)
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
    (collapsedClassWeight_nonneg_half (by norm_num) (by norm_num) hv hv_ge j)
  have h := exp_neg_ge_max_pow8 (lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q))
  simpa [mul_assoc] using h

private noncomputable def invPoly3 (x : ℝ) : ℝ :=
  (1 + x + x ^ 2 / 2 + x ^ 3 / 6)⁻¹

private noncomputable def pow8Lb (x : ℝ) : ℝ :=
  (max 0 (1 - x / 8)) ^ 8

private noncomputable def halfUb4 (v q : ℝ) : ℝ :=
  let u := 2 * (1 - v)
  let c := (1125 / 139 : ℝ) * (1 - v) * (1 - q)
  let u4 := invPoly3 (5 * c)
  u4 +
    1 * u ^ 0 * 1 * (1 - u * (1 - (1 / 2 : ℝ) ^ 1)) ^ 24 * (invPoly3 (1 * c) - u4) +
    24 * u ^ 1 * (1 / 2) * (1 - u * (1 - (1 / 2 : ℝ) ^ 2)) ^ 23 * (invPoly3 (2 * c) - u4) +
    276 * u ^ 2 * (1 / 2) * (1 - u * (1 - (1 / 2 : ℝ) ^ 3)) ^ 22 * (invPoly3 (3 * c) - u4) +
    2024 * u ^ 3 * (19 / 32) * (1 - u * (1 - (1 / 2 : ℝ) ^ 4)) ^ 21 * (invPoly3 (4 * c) - u4)

private noncomputable def fifthUb4 (v q : ℝ) : ℝ :=
  let u := 2 * (1 - v)
  let c := (5625 / 527 : ℝ) * (1 - v) * (1 - q)
  let u4 := invPoly3 (5 * c)
  u4 +
    1 * u ^ 0 * 1 * (1 - u * (1 - (4 / 5 : ℝ) ^ 1)) ^ 24 * (invPoly3 (1 * c) - u4) +
    24 * u ^ 1 * (1 / 5) * (1 - u * (1 - (4 / 5 : ℝ) ^ 2)) ^ 23 * (invPoly3 (2 * c) - u4) +
    276 * u ^ 2 * (13 / 125) * (1 - u * (1 - (4 / 5 : ℝ) ^ 3)) ^ 22 * (invPoly3 (3 * c) - u4) +
    2024 * u ^ 3 * (1289 / 15625) * (1 - u * (1 - (4 / 5 : ℝ) ^ 4)) ^ 21 * (invPoly3 (4 * c) - u4)

private noncomputable def fifthLb4 (v q : ℝ) : ℝ :=
  let u := 2 * (1 - v)
  let c := (5625 / 527 : ℝ) * (1 - v) * (1 - q)
  1 * u ^ 0 * 1 * (1 - u * (1 - (4 / 5 : ℝ) ^ 1)) ^ 24 * pow8Lb (1 * c) +
    24 * u ^ 1 * (1 / 5) * (1 - u * (1 - (4 / 5 : ℝ) ^ 2)) ^ 23 * pow8Lb (2 * c) +
    276 * u ^ 2 * (13 / 125) * (1 - u * (1 - (4 / 5 : ℝ) ^ 3)) ^ 22 * pow8Lb (3 * c) +
    2024 * u ^ 3 * (1289 / 15625) * (1 - u * (1 - (4 / 5 : ℝ) ^ 4)) ^ 21 * pow8Lb (4 * c)

private lemma barQ_half_le_of_collapsed4 {v q : ℝ} (hv_ge : (1 / 2 : ℝ) ≤ v) (hv1 : v ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hnum : halfUb4 v q ≤ q) :
    barQGeneralLocal 25 (1 / 2) (1125 / 139) v (1 / 2) ≤ q := by
  refine barQGeneralLocal_le_of_gwPGFGeneralLocal_le (by decide) (by norm_num) (by norm_num)
    hv1 (by norm_num) hv_ge hq0 hq1 ?_
  have hub := collapsed4_ub (p_L := 1 / 2) (lamG := 1125 / 139) (v := v) (q := q)
    (by norm_num) (by norm_num) (by norm_num) hv1 hv_ge hq1
  refine le_trans (hub.trans_eq ?_) hnum
  rcases sirFinalSizeProb_half_diag_0123 with ⟨h0, h1, h2, h3⟩
  rcases choose_24_values with ⟨c0, c1, c2, c3, _⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, collapsedClassWeight,
    unvaccClassProb_def, h0, h1, h2, h3, c0, c1, c2, c3, halfUb4, invPoly3]
  norm_num [Nat.cast_ofNat]
  ring

private lemma barQ_fifth_le_of_collapsed4 {v q : ℝ} (hv_ge : (1 / 2 : ℝ) ≤ v) (hv1 : v ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hnum : fifthUb4 v q ≤ q) :
    barQGeneralLocal 25 (1 / 5) (5625 / 527) v (1 / 2) ≤ q := by
  refine barQGeneralLocal_le_of_gwPGFGeneralLocal_le (by decide) (by norm_num) (by norm_num)
    hv1 (by norm_num) hv_ge hq0 hq1 ?_
  have hub := collapsed4_ub (p_L := 1 / 5) (lamG := 5625 / 527) (v := v) (q := q)
    (by norm_num) (by norm_num) (by norm_num) hv1 hv_ge hq1
  refine le_trans (hub.trans_eq ?_) hnum
  rcases sirFinalSizeProb_fifth_diag_0123 with ⟨h0, h1, h2, h3⟩
  rcases choose_24_values with ⟨c0, c1, c2, c3, _⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, collapsedClassWeight,
    unvaccClassProb_def, h0, h1, h2, h3, c0, c1, c2, c3, fifthUb4, invPoly3]
  norm_num [Nat.cast_ofNat]
  ring

private lemma fifthLb4_le_gwPGF {v q : ℝ} (hv_ge : (1 / 2 : ℝ) ≤ v) (hv1 : v ≤ 1) :
    fifthLb4 v q ≤ gwPGFGeneralLocal 25 (1 / 5) (5625 / 527) v (1 / 2) q := by
  have hlb := collapsed4_lb_fifth (lamG := 5625 / 527) (v := v) (q := q) hv1 hv_ge
  refine le_trans (le_of_eq ?_) hlb
  rcases sirFinalSizeProb_fifth_diag_0123 with ⟨h0, h1, h2, h3⟩
  rcases choose_24_values with ⟨c0, c1, c2, c3, _⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, collapsedClassWeight,
    unvaccClassProb_def, h0, h1, h2, h3, c0, c1, c2, c3, fifthLb4, pow8Lb]
  norm_num [Nat.cast_ofNat]
  ring_nf

private lemma barQ_half_le_at_eighty :
    barQGeneralLocal 25 (1 / 2) (1125 / 139) (4 / 5) (1 / 2) ≤ 1 / 50 :=
  barQ_half_le_of_collapsed4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [halfUb4, invPoly3]; norm_num)

private lemma barQ_fifth_le_at_eighty :
    barQGeneralLocal 25 (1 / 5) (5625 / 527) (4 / 5) (1 / 2) ≤ 1 / 20 :=
  barQ_fifth_le_of_collapsed4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [fifthUb4, invPoly3]; norm_num)

/-- At `v = 0.80` (`R_0 = 15, n_c = 25, \pi = 1/2`), `p_{me}` strictly decreases as `p_L` drops
from `1` to `1/2` to `1/5` (`Paper.tex:374, 412`). -/
theorem pMeGeneralLocal_strictAnti_pL_at_eighty :
    pMeGeneralLocal 25 (1 / 5) (5625 / 527) (4 / 5) (1 / 2) <
      pMeGeneralLocal 25 (1 / 2) (1125 / 139) (4 / 5) (1 / 2) ∧
    pMeGeneralLocal 25 (1 / 2) (1125 / 139) (4 / 5) (1 / 2) <
      pMe 25 (lambdaGOfR0 25 15) (4 / 5) (1 / 2) := by
  have hbar1 : 0 ≤ barQ 25 (lambdaGOfR0 25 15) (4 / 5) (1 / 2) :=
    (barQ_mem_Icc (by decide) (by norm_num) (by norm_num) (by norm_num)).1
  have hlam1 : lambdaGOfR0 25 15 = 75 / 13 := by norm_num [lambdaGOfR0_def]
  rw [hlam1] at hbar1
  have hpme1_lb : Real.exp (-(75 / 13) * (1 - 4 / 5) * (1 - 0)) ≤
      pMe 25 (lambdaGOfR0 25 15) (4 / 5) (1 / 2) := by
    rw [pMe_def, hlam1]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hq2_ub := barQ_half_le_at_eighty
  have hq2_nn : 0 ≤ barQGeneralLocal 25 (1 / 2) (1125 / 139) (4 / 5) (1 / 2) :=
    (barQGeneralLocal_mem_Icc (by decide) _ _ _ _).1
  have hpme2_ub : pMeGeneralLocal 25 (1 / 2) (1125 / 139) (4 / 5) (1 / 2) ≤
      Real.exp (-(1125 / 139) * (1 - 4 / 5) * (1 - 1 / 50)) := by
    rw [pMeGeneralLocal_def]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hpme2_lb : Real.exp (-(1125 / 139) * (1 - 4 / 5) * (1 - 0)) ≤
      pMeGeneralLocal 25 (1 / 2) (1125 / 139) (4 / 5) (1 / 2) := by
    rw [pMeGeneralLocal_def]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hq5_ub := barQ_fifth_le_at_eighty
  have hpme5_ub : pMeGeneralLocal 25 (1 / 5) (5625 / 527) (4 / 5) (1 / 2) ≤
      Real.exp (-(5625 / 527) * (1 - 4 / 5) * (1 - 1 / 20)) := by
    rw [pMeGeneralLocal_def]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hcmp1 : Real.exp (-(1125 / 139) * (1 - 4 / 5) * (1 - 1 / 50)) <
      Real.exp (-(75 / 13) * (1 - 4 / 5) * (1 - 0)) := by
    apply Real.exp_lt_exp.mpr
    norm_num
  have hcmp2 : Real.exp (-(5625 / 527) * (1 - 4 / 5) * (1 - 1 / 20)) <
      Real.exp (-(1125 / 139) * (1 - 4 / 5) * (1 - 0)) := by
    apply Real.exp_lt_exp.mpr
    norm_num
  exact ⟨lt_of_le_of_lt hpme5_ub (lt_of_lt_of_le hcmp2 hpme2_lb),
    lt_of_le_of_lt hpme2_ub (lt_of_lt_of_le hcmp1 hpme1_lb)⟩

private lemma barQ_half_le_at_eightyFive :
    barQGeneralLocal 25 (1 / 2) (1125 / 139) (17 / 20) (1 / 2) ≤ 3 / 100 :=
  barQ_half_le_of_collapsed4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [halfUb4, invPoly3]; norm_num)

private lemma barQ_fifth_le_at_eightyFive :
    barQGeneralLocal 25 (1 / 5) (5625 / 527) (17 / 20) (1 / 2) ≤ 2 / 25 :=
  barQ_fifth_le_of_collapsed4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [fifthUb4, invPoly3]; norm_num)

private lemma barQ_fifth_gt_at_eightyFive :
    7 / 200 < barQGeneralLocal 25 (1 / 5) (5625 / 527) (17 / 20) (1 / 2) := by
  have hlb := fifthLb4_le_gwPGF (v := 17 / 20) (q := 0) (by norm_num) (by norm_num)
  have hnum : (7 / 200 : ℝ) < fifthLb4 (17 / 20) 0 := by
    dsimp [fifthLb4, pow8Lb]
    norm_num
  have hbar := gwPGFGeneralLocal_zero_le_barQGeneralLocal (n_c := 25) (by decide)
    (p_L := 1 / 5) (by norm_num) (by norm_num) (lamG := 5625 / 527) (v := 17 / 20) (pi := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- At `v = 0.85` (`R_0 = 15, n_c = 25, \pi = 1/2`), `p_{me}` still decreases from `p_L = 1` to
`1/2` to `1/5`, **even though** `\bar{q}_{p_L}` strictly increases from `p_L = 1/2` to `p_L = 1/5`
(`Paper.tex:374, 412`). -/
theorem pL_comparison_at_eightyFive :
    barQGeneralLocal 25 (1 / 2) (1125 / 139) (17 / 20) (1 / 2) <
      barQGeneralLocal 25 (1 / 5) (5625 / 527) (17 / 20) (1 / 2) ∧
    pMeGeneralLocal 25 (1 / 5) (5625 / 527) (17 / 20) (1 / 2) <
      pMeGeneralLocal 25 (1 / 2) (1125 / 139) (17 / 20) (1 / 2) ∧
    pMeGeneralLocal 25 (1 / 2) (1125 / 139) (17 / 20) (1 / 2) <
      pMe 25 (lambdaGOfR0 25 15) (17 / 20) (1 / 2) := by
  have hq2 := barQ_half_le_at_eightyFive
  have hq5_gt := barQ_fifth_gt_at_eightyFive
  have hq5_le := barQ_fifth_le_at_eightyFive
  have hq2_nn : 0 ≤ barQGeneralLocal 25 (1 / 2) (1125 / 139) (17 / 20) (1 / 2) :=
    (barQGeneralLocal_mem_Icc (by decide) _ _ _ _).1
  have hbar1 : 0 ≤ barQ 25 (lambdaGOfR0 25 15) (17 / 20) (1 / 2) :=
    (barQ_mem_Icc (by decide) (by norm_num) (by norm_num) (by norm_num)).1
  have hlam1 : lambdaGOfR0 25 15 = 75 / 13 := by norm_num [lambdaGOfR0_def]
  rw [hlam1] at hbar1
  have hpme1_lb : Real.exp (-(75 / 13) * (1 - 17 / 20) * (1 - 0)) ≤
      pMe 25 (lambdaGOfR0 25 15) (17 / 20) (1 / 2) := by
    rw [pMe_def, hlam1]; apply Real.exp_le_exp.mpr; nlinarith
  have hpme2_ub : pMeGeneralLocal 25 (1 / 2) (1125 / 139) (17 / 20) (1 / 2) ≤
      Real.exp (-(1125 / 139) * (1 - 17 / 20) * (1 - 3 / 100)) := by
    rw [pMeGeneralLocal_def]; apply Real.exp_le_exp.mpr; nlinarith
  have hpme2_lb : Real.exp (-(1125 / 139) * (1 - 17 / 20) * (1 - 0)) ≤
      pMeGeneralLocal 25 (1 / 2) (1125 / 139) (17 / 20) (1 / 2) := by
    rw [pMeGeneralLocal_def]; apply Real.exp_le_exp.mpr; nlinarith
  have hpme5_ub : pMeGeneralLocal 25 (1 / 5) (5625 / 527) (17 / 20) (1 / 2) ≤
      Real.exp (-(5625 / 527) * (1 - 17 / 20) * (1 - 2 / 25)) := by
    rw [pMeGeneralLocal_def]; apply Real.exp_le_exp.mpr; nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · exact lt_of_le_of_lt hpme5_ub (lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num)) hpme2_lb)
  · exact lt_of_le_of_lt hpme2_ub (lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num)) hpme1_lb)

private lemma barQ_half_le_at_ninety :
    barQGeneralLocal 25 (1 / 2) (1125 / 139) (9 / 10) (1 / 2) ≤ 3 / 25 :=
  barQ_half_le_of_collapsed4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [halfUb4, invPoly3]; norm_num)

private lemma barQ_fifth_gt_at_ninety :
    13 / 100 < barQGeneralLocal 25 (1 / 5) (5625 / 527) (9 / 10) (1 / 2) := by
  have hlb := fifthLb4_le_gwPGF (v := 9 / 10) (q := 0) (by norm_num) (by norm_num)
  have hnum : (13 / 100 : ℝ) < fifthLb4 (9 / 10) 0 := by
    dsimp [fifthLb4, pow8Lb]
    norm_num
  have hbar := gwPGFGeneralLocal_zero_le_barQGeneralLocal (n_c := 25) (by decide)
    (p_L := 1 / 5) (by norm_num) (by norm_num) (lamG := 5625 / 527) (v := 9 / 10) (pi := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- At `v = 0.90` (`R_0 = 15, n_c = 25, \pi = 1/2`), `\bar{q}_{p_L}` increases from `p_L = 1/2`
to `p_L = 1/5` while `pMeGeneralLocal(1/2) < pMe(1)` (`Paper.tex:374, 412`). -/
theorem pL_comparison_at_ninety :
    barQGeneralLocal 25 (1 / 2) (1125 / 139) (9 / 10) (1 / 2) <
      barQGeneralLocal 25 (1 / 5) (5625 / 527) (9 / 10) (1 / 2) ∧
    pMeGeneralLocal 25 (1 / 2) (1125 / 139) (9 / 10) (1 / 2) <
      pMe 25 (lambdaGOfR0 25 15) (9 / 10) (1 / 2) := by
  have hq2 := barQ_half_le_at_ninety
  have hq5 := barQ_fifth_gt_at_ninety
  have hbar1 : 0 ≤ barQ 25 (lambdaGOfR0 25 15) (9 / 10) (1 / 2) :=
    (barQ_mem_Icc (by decide) (by norm_num) (by norm_num) (by norm_num)).1
  have hlam1 : lambdaGOfR0 25 15 = 75 / 13 := by norm_num [lambdaGOfR0_def]
  rw [hlam1] at hbar1
  have hpme1_lb : Real.exp (-(75 / 13) * (1 - 9 / 10) * (1 - 0)) ≤
      pMe 25 (lambdaGOfR0 25 15) (9 / 10) (1 / 2) := by
    rw [pMe_def, hlam1]; apply Real.exp_le_exp.mpr; nlinarith
  have hpme2_ub : pMeGeneralLocal 25 (1 / 2) (1125 / 139) (9 / 10) (1 / 2) ≤
      Real.exp (-(1125 / 139) * (1 - 9 / 10) * (1 - 3 / 25)) := by
    rw [pMeGeneralLocal_def]; apply Real.exp_le_exp.mpr; nlinarith
  exact ⟨by linarith, lt_of_le_of_lt hpme2_ub
    (lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num)) hpme1_lb)⟩

private lemma barQ_half_le_at_ninetyThree :
    barQGeneralLocal 25 (1 / 2) (1125 / 139) (93 / 100) (1 / 2) ≤ 9 / 25 :=
  barQ_half_le_of_collapsed4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [halfUb4, invPoly3]; norm_num)

private lemma barQ_fifth_gt_at_ninetyThree :
    37 / 100 < barQGeneralLocal 25 (1 / 5) (5625 / 527) (93 / 100) (1 / 2) := by
  have h1 : (7 / 25 : ℝ) < barQGeneralLocal 25 (1 / 5) (5625 / 527) (93 / 100) (1 / 2) := by
    have hlb := fifthLb4_le_gwPGF (v := 93 / 100) (q := 0) (by norm_num) (by norm_num)
    have hnum : (7 / 25 : ℝ) < fifthLb4 (93 / 100) 0 := by
      dsimp [fifthLb4, pow8Lb]
      norm_num
    have hbar := gwPGFGeneralLocal_zero_le_barQGeneralLocal (n_c := 25) (by decide)
      (p_L := 1 / 5) (by norm_num) (by norm_num) (lamG := 5625 / 527) (v := 93 / 100)
      (pi := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hlb2 := fifthLb4_le_gwPGF (v := 93 / 100) (q := 7 / 25) (by norm_num) (by norm_num)
  have hnum2 : (37 / 100 : ℝ) < fifthLb4 (93 / 100) (7 / 25) := by
    dsimp [fifthLb4, pow8Lb]
    norm_num
  have hbar2 := gwPGFGeneralLocal_le_barQGeneralLocal (n_c := 25) (by decide)
    (p_L := 1 / 5) (by norm_num) (by norm_num) (lamG := 5625 / 527) (v := 93 / 100)
    (pi := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1.le
  linarith

/-- At `v = 0.93` (`R_0 = 15, n_c = 25, \pi = 1/2`), the general-`p_L` fixed point
`\bar{q}_{p_L}` strictly increases as `p_L` drops from `1/2` to `1/5`. -/
theorem barQGeneralLocal_half_lt_fifth_at_ninetyThree :
    barQGeneralLocal 25 (1 / 2) (1125 / 139) (93 / 100) (1 / 2) <
      barQGeneralLocal 25 (1 / 5) (5625 / 527) (93 / 100) (1 / 2) :=
  lt_of_le_of_lt (barQ_half_le_at_ninetyThree.trans (by norm_num)) barQ_fifth_gt_at_ninetyThree

private lemma sum_binom_25_weighted (u c : ℝ) :
    ∑ k ∈ Finset.Icc 1 25,
      ((24 : ℕ).choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (25 - k) * (c * (k : ℝ)) =
    c * (1 + 24 * u) := by
  have hshift : ∑ k ∈ Finset.Icc 1 25,
        ((24 : ℕ).choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (25 - k) * (c * (k : ℝ)) =
      ∑ m ∈ Finset.range 25,
        ((24 : ℕ).choose m : ℝ) * u ^ m * (1 - u) ^ (24 - m) * (c * ((m : ℝ) + 1)) := by
    refine Finset.sum_nbij' (fun k ↦ k - 1) (fun m ↦ m + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro m _; simp
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk25 : k ≤ 25 := (Finset.mem_Icc.mp hk).2
      have h1 : 25 - k = 24 - (k - 1) := by omega
      have h2 : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]; ring
      rw [h1, h2]
  rw [hshift]
  have hsplit : ∑ m ∈ Finset.range 25,
        ((24 : ℕ).choose m : ℝ) * u ^ m * (1 - u) ^ (24 - m) * (c * ((m : ℝ) + 1)) =
      c * (∑ m ∈ Finset.range 25, ((24 : ℕ).choose m : ℝ) * u ^ m * (1 - u) ^ (24 - m) * (m : ℝ) +
        ∑ m ∈ Finset.range 25, ((24 : ℕ).choose m : ℝ) * u ^ m * (1 - u) ^ (24 - m)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hsum1 : ∑ m ∈ Finset.range 25, ((24 : ℕ).choose m : ℝ) * u ^ m * (1 - u) ^ (24 - m) = 1 := by
    have hb := add_pow u (1 - u) 24
    rw [add_sub_cancel, one_pow] at hb
    calc
      ∑ m ∈ Finset.range 25, ((24 : ℕ).choose m : ℝ) * u ^ m * (1 - u) ^ (24 - m)
        = ∑ m ∈ Finset.range 25, u ^ m * (1 - u) ^ (24 - m) * ((24 : ℕ).choose m : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 1 := hb.symm
  have hsumM : ∑ m ∈ Finset.range 25,
        ((24 : ℕ).choose m : ℝ) * u ^ m * (1 - u) ^ (24 - m) * (m : ℝ) = 24 * u := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_zero, mul_zero, add_zero]
    have hterm : ∀ r ∈ Finset.range 24,
        ((24 : ℕ).choose (r + 1) : ℝ) * u ^ (r + 1) * (1 - u) ^ (24 - (r + 1)) *
          ((r + 1 : ℕ) : ℝ) =
        24 * u * (((23 : ℕ).choose r : ℝ) * u ^ r * (1 - u) ^ (23 - r)) := by
      intro r _
      have hch : 24 * (23 : ℕ).choose r = (24 : ℕ).choose (r + 1) * (r + 1) :=
        Nat.add_one_mul_choose_eq 23 r
      have hchR : ((24 : ℕ).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
          24 * ((23 : ℕ).choose r : ℝ) := by
        exact_mod_cast hch.symm
      have hsub : 24 - (r + 1) = 23 - r := by omega
      rw [hsub, pow_succ]
      calc
        ((24 : ℕ).choose (r + 1) : ℝ) * (u ^ r * u) * (1 - u) ^ (23 - r) * ((r + 1 : ℕ) : ℝ)
          = (((24 : ℕ).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
              (u ^ r * u * (1 - u) ^ (23 - r)) := by ring
        _ = (24 * ((23 : ℕ).choose r : ℝ)) * (u ^ r * u * (1 - u) ^ (23 - r)) := by rw [hchR]
        _ = 24 * u * (((23 : ℕ).choose r : ℝ) * u ^ r * (1 - u) ^ (23 - r)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hb := add_pow u (1 - u) 23
    rw [add_sub_cancel, one_pow] at hb
    have hsum23 : ∑ r ∈ Finset.range 24,
        ((23 : ℕ).choose r : ℝ) * u ^ r * (1 - u) ^ (23 - r) = 1 := by
      calc
        ∑ r ∈ Finset.range 24, ((23 : ℕ).choose r : ℝ) * u ^ r * (1 - u) ^ (23 - r)
          = ∑ r ∈ Finset.range 24, u ^ r * (1 - u) ^ (23 - r) * ((23 : ℕ).choose r : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 1 := hb.symm
    rw [hsum23, mul_one]
  rw [hsplit, hsum1, hsumM]
  ring

private lemma sirFinalSizeProb_fifth_expect_1_to_7 :
    (∑ j ∈ Finset.range 1, sirFinalSizeProb (1 / 5) 0 j * ((j : ℝ) + 1) = 1) ∧
    (∑ j ∈ Finset.range 2, sirFinalSizeProb (1 / 5) 1 j * ((j : ℝ) + 1) = 6 / 5) ∧
    (∑ j ∈ Finset.range 3, sirFinalSizeProb (1 / 5) 2 j * ((j : ℝ) + 1) = 183 / 125) ∧
    (∑ j ∈ Finset.range 4, sirFinalSizeProb (1 / 5) 3 j * ((j : ℝ) + 1) = 28324 / 15625) ∧
    (∑ j ∈ Finset.range 5, sirFinalSizeProb (1 / 5) 4 j * ((j : ℝ) + 1) = 22169309 / 9765625) ∧
    (∑ j ∈ Finset.range 6, sirFinalSizeProb (1 / 5) 5 j * ((j : ℝ) + 1) =
      17460216694 / 6103515625) ∧
    (∑ j ∈ Finset.range 7, sirFinalSizeProb (1 / 5) 6 j * ((j : ℝ) + 1) =
      343780666710871 / 95367431640625) := by
  rcases sirFinalSizeProb_fifth_diag_0123 with ⟨h0, h1, h2, h3⟩
  rcases sirFinalSizeProb_fifth_diag_456 with ⟨h4, h5, h6⟩
  have hP : ∀ n j : ℕ, j ≤ n →
      sirFinalSizeProb (1 / 5 : ℝ) n j =
        (n.choose j : ℝ) * sirFinalSizeProb (1 / 5 : ℝ) j j *
          (1 - 1 / 5 : ℝ) ^ ((j + 1) * (n - j)) :=
    fun n j hj ↦ sirFinalSizeProb_eq_mul_diag _ hj
  have c32 : (3 : ℕ).choose 2 = 3 := by decide
  have c42 : (4 : ℕ).choose 2 = 6 := by decide
  have c43 : (4 : ℕ).choose 3 = 4 := by decide
  have c52 : (5 : ℕ).choose 2 = 10 := by decide
  have c53 : (5 : ℕ).choose 3 = 10 := by decide
  have c54 : (5 : ℕ).choose 4 = 5 := by decide
  have c62 : (6 : ℕ).choose 2 = 15 := by decide
  have c63 : (6 : ℕ).choose 3 = 20 := by decide
  have c64 : (6 : ℕ).choose 4 = 15 := by decide
  have c65 : (6 : ℕ).choose 5 = 6 := by decide
  have e0 : ∑ j ∈ Finset.range 1, sirFinalSizeProb (1 / 5) 0 j * ((j : ℝ) + 1) = 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0]
    norm_num
  have e1 : ∑ j ∈ Finset.range 2, sirFinalSizeProb (1 / 5) 1 j * ((j : ℝ) + 1) = 6 / 5 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hP 1 0 (by decide),
      Nat.choose_zero_right, h0, h1]
    norm_num
  have e2 : ∑ j ∈ Finset.range 3, sirFinalSizeProb (1 / 5) 2 j * ((j : ℝ) + 1) = 183 / 125 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hP 2 0 (by decide),
      hP 2 1 (by decide), Nat.choose_zero_right, Nat.choose_one_right, h0, h1, h2]
    norm_num
  have e3 : ∑ j ∈ Finset.range 4, sirFinalSizeProb (1 / 5) 3 j * ((j : ℝ) + 1) =
      28324 / 15625 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hP 3 0 (by decide),
      hP 3 1 (by decide), hP 3 2 (by decide), Nat.choose_zero_right, Nat.choose_one_right, c32,
      h0, h1, h2, h3]
    norm_num
  have e4 : ∑ j ∈ Finset.range 5, sirFinalSizeProb (1 / 5) 4 j * ((j : ℝ) + 1) =
      22169309 / 9765625 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hP 4 0 (by decide),
      hP 4 1 (by decide), hP 4 2 (by decide), hP 4 3 (by decide), Nat.choose_zero_right,
      Nat.choose_one_right, c42, c43, h0, h1, h2, h3, h4]
    norm_num
  have e5 : ∑ j ∈ Finset.range 6, sirFinalSizeProb (1 / 5) 5 j * ((j : ℝ) + 1) =
      17460216694 / 6103515625 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hP 5 0 (by decide),
      hP 5 1 (by decide), hP 5 2 (by decide), hP 5 3 (by decide), hP 5 4 (by decide),
      Nat.choose_zero_right, Nat.choose_one_right, c52, c53, c54, h0, h1, h2, h3, h4, h5]
    norm_num
  have e6 : ∑ j ∈ Finset.range 7, sirFinalSizeProb (1 / 5) 6 j * ((j : ℝ) + 1) =
      343780666710871 / 95367431640625 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hP 6 0 (by decide),
      hP 6 1 (by decide), hP 6 2 (by decide), hP 6 3 (by decide), hP 6 4 (by decide),
      hP 6 5 (by decide), Nat.choose_zero_right, Nat.choose_one_right, c62, c63, c64, c65,
      h0, h1, h2, h3, h4, h5, h6]
    norm_num
  exact ⟨e0, e1, e2, e3, e4, e5, e6⟩

/-- Near herd immunity (`v = 0.95`, `R_0 = 15, n_c = 25, \pi = 1/2`), `p_L = 1` and `p_L = 1/5`
are already subcritical (`\bar{q} = 1`, `p_{me} = 1`) whereas `p_L = 1/2` remains supercritical
(`\bar{q} ≤ 9/10 < 1`, `p_{me} < 1`), proving that `p_{me}` does not decrease monotonically
for every `p_L` across all `v` (explaining why `Paper.tex:412` states "`p_{me}` tends to
decrease when `p_L` decreases"). -/
theorem pL_reversal_at_ninetyFive :
    barQGeneralLocal 25 (1 / 2) (1125 / 139) (95 / 100) (1 / 2) ≤ 9 / 10 ∧
    pMeGeneralLocal 25 (1 / 2) (1125 / 139) (95 / 100) (1 / 2) < 1 ∧
    pMe 25 (lambdaGOfR0 25 15) (95 / 100) (1 / 2) = 1 ∧
    barQGeneralLocal 25 (1 / 5) (5625 / 527) (95 / 100) (1 / 2) = 1 ∧
    pMeGeneralLocal 25 (1 / 5) (5625 / 527) (95 / 100) (1 / 2) = 1 := by
  have hq2_le : barQGeneralLocal 25 (1 / 2) (1125 / 139) (95 / 100) (1 / 2) ≤ 9 / 10 :=
    barQ_half_le_of_collapsed4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by dsimp [halfUb4, invPoly3]; norm_num)
  have hpme2_lt : pMeGeneralLocal 25 (1 / 2) (1125 / 139) (95 / 100) (1 / 2) < 1 := by
    rw [pMeGeneralLocal_def, Real.exp_lt_one_iff]
    nlinarith
  have hpme1_eq : pMe 25 (lambdaGOfR0 25 15) (95 / 100) (1 / 2) = 1 := by
    rw [pMe_eq_one_iff (by decide) (lambdaGOfR0_pos (by decide) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num)]
    rw [householdR0_def, unvaccClassProb_def, lambdaGOfR0_def]
    norm_num
  have hR5_le : householdR0GeneralLocal 25 (1 / 5) (5625 / 527) (95 / 100) (1 / 2) ≤ 1 := by
    rw [householdR0GeneralLocal_def]
    let u : ℝ := unvaccClassProb (95 / 100) (1 / 2)
    let c : ℝ := (5625 / 527 : ℝ) * (1 - 95 / 100)
    let w : ℕ → ℝ := fun k ↦ ((24 : ℕ).choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (25 - k)
    let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, sirFinalSizeProb (1 / 5) (k - 1) j *
      (c * ((j : ℝ) + 1))
    have hk_le : ∀ k ∈ Finset.Icc 1 25, ¬ k ≤ 7 → S k ≤ c * (k : ℝ) := by
      intro k hk _
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      calc
        S k ≤ ∑ j ∈ Finset.range k, sirFinalSizeProb (1 / 5) (k - 1) j * (c * (k : ℝ)) := by
            refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_
              (sirFinalSizeProb_nonneg (by norm_num) (by norm_num) (k - 1) j)
            have hj_le : ((j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
            exact mul_le_mul_of_nonneg_left hj_le (by dsimp [c]; norm_num)
        _ = (∑ j ∈ Finset.range k, sirFinalSizeProb (1 / 5) (k - 1) j) * (c * (k : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
        _ = c * (k : ℝ) := by
            nth_rw 1 [← Nat.sub_add_cancel hk1]
            rw [sum_sirFinalSizeProb_eq_one_all, one_mul]
    have hsplit : ∑ k ∈ Finset.Icc 1 25, w k * S k ≤
        ∑ k ∈ Finset.Icc 1 25, (w k * (c * (k : ℝ)) +
          if k ∈ Finset.Icc 1 7 then w k * S k - w k * (c * (k : ℝ)) else 0) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hw0 : 0 ≤ w k := by
        have h1u : 0 ≤ 1 - u := by norm_num [u, unvaccClassProb_def]
        have hu : 0 ≤ u := by norm_num [u, unvaccClassProb_def]
        dsimp [w]; positivity
      by_cases hle : k ≤ 7
      · have hmem : k ∈ Finset.Icc 1 7 := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hle⟩
        simp [hmem]
      · have hnmem : k ∉ Finset.Icc 1 7 := fun h ↦ hle (Finset.mem_Icc.mp h).2
        simp only [hnmem, ↓reduceIte, add_zero]
        exact mul_le_mul_of_nonneg_left (hk_le k hk hle) hw0
    have hsplit_eq : ∑ k ∈ Finset.Icc 1 25, (w k * (c * (k : ℝ)) +
          if k ∈ Finset.Icc 1 7 then w k * S k - w k * (c * (k : ℝ)) else 0) =
        c * (1 + 24 * u) + ∑ k ∈ Finset.Icc 1 7, (w k * S k - w k * (c * (k : ℝ))) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (Finset.Icc_subset_Icc le_rfl (by decide))]
      congr 1
      exact sum_binom_25_weighted u c
    refine hsplit.trans (hsplit_eq.trans_le ?_)
    have hIcc7 : (Finset.Icc 1 7 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7} := by decide
    have hS_eq : ∀ k : ℕ, S k =
        c * ∑ j ∈ Finset.range k, sirFinalSizeProb (1 / 5) (k - 1) j * ((j : ℝ) + 1) := by
      intro k
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rcases sirFinalSizeProb_fifth_expect_1_to_7 with ⟨e0, e1, e2, e3, e4, e5, e6⟩
    rcases choose_24_values with ⟨c0, c1, c2, c3, c4, c5, c6⟩
    rw [hIcc7, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hS_eq, w, u, c, unvaccClassProb_def, e0, e1, e2, e3, e4, e5, e6,
      c0, c1, c2, c3, c4, c5, c6]
    norm_num
  have hq5_eq : barQGeneralLocal 25 (1 / 5) (5625 / 527) (95 / 100) (1 / 2) = 1 :=
    (barQGeneralLocal_eq_one_iff (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).mpr hR5_le
  have hpme5_eq : pMeGeneralLocal 25 (1 / 5) (5625 / 527) (95 / 100) (1 / 2) = 1 := by
    rw [pMeGeneralLocal_def, hq5_eq]
    simp
  exact ⟨hq2_le, hpme2_lt, hpme1_eq, hq5_eq, hpme5_eq⟩

end Papers.arxiv_2403_18859

