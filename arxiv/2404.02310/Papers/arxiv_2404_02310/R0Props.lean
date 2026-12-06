module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from:
   Christopher O'Neill, Vadim Ponomarenko, and Eric Ren,
   "Perspicacious $l_p$ norm parameters", arXiv:2404.02310 (v1),
   https://arxiv.org/abs/2404.02310.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications / Changes: Formalized in Lean 4; mathematical statements and
   proofs translated and adapted; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2404_02310.MuProps
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Global Minimum `rMin`, Lemma 3 (`r0`), and Slope Parameter `P(t)` (Section 2)

This module formalizes Section 2.2 (`r_0`) and Subsection `P` of `arXiv:2404.02310v1`:

1. **Global minimizer `rMin`** (`paper.tex:L121, L141`): existence and uniqueness of the critical
   point $r_m \in (0, 1)$ with $\mu_t'(r_m) = 0$, strict decrease on $[0, r_m]$, and strict
   increase on $[r_m, 1]$.
2. **Lemma 3 (`\label{r0}`, `paper.tex:L129-L138`)**: least-element property of $r_0(t)$,
   containment $r_0(t) \in (0, r_m)$, unique preimage $r_l \in [0, r_0(t))$ for
   $l \in (\frac{1}{a_2}, \frac{1}{a_1}]$, and $\mu_t(r) < l \iff r > r_l$.
3. **Closed-form identity for $P(t)$ (`paper.tex:L152-L154`)**:
   $P(t) = -\frac{1}{a_2} \frac{1 - r_0(t)^{t - 1}}{1 - r_0(t)}$, $-\frac{1}{a_1} < P(t) < 0$,
   and $|P(t)| > \frac{1}{a_2} \iff t > 2$.

## Source correspondence

- Lemma 3 (`\label{r0}`, `paper.tex:L129-L138`): `isLeast_r0`, `r0Real_mem_Ioo`, `lemma_3_r0`.
- Section 2, Subsection $P$ (`paper.tex:L152-L154`): `slopeParam_eq`, `slopeParam_bounds`,
  `one_div_lt_abs_slopeParam_iff_two_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02310

open scoped ENNReal NNReal
open Filter Set Topology

/-! ### 4. Global Minimum `rMin`, Lemma 3 (`\label{r0}`), and Closed-Form $P(t)$ -/

/-- The unique critical point / global minimizer $\mathrm{argmin}(\mu_t) \in (0, 1)$ for $t > 1$
(`paper.tex:L121, L141, L242`). -/
noncomputable def rMin (a₁ a₂ : ℕ) (t : ℝ) : ℝ :=
  sInf {r ∈ Icc (0 : ℝ) 1 | 0 ≤ deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r}

/-- Characterization of `rMin`: $r_m \in (0, 1)$, $\mu_t'(r_m) = 0$, $\mu_t$ is strictly decreasing
on $[0, r_m]$ and strictly increasing on $[r_m, 1]$. -/
theorem rMin_spec {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) {t : ℝ} (ht : 1 < t) :
    rMin a₁ a₂ t ∈ Ioo (0 : ℝ) 1 ∧
      deriv (muAt a₁ a₂ (ENNReal.ofReal t)) (rMin a₁ a₂ t) = 0 ∧
      StrictAntiOn (muAt a₁ a₂ (ENNReal.ofReal t)) (Icc 0 (rMin a₁ a₂ t)) ∧
      StrictMonoOn (muAt a₁ a₂ (ENNReal.ofReal t)) (Icc (rMin a₁ a₂ t) 1) := by
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
  let g := muAt a₁ a₂ (ENNReal.ofReal t)
  let g' := deriv g
  have hg'_cont : ContinuousOn g' (Icc 0 1) := continuousOn_deriv_muAt_Icc ha₁ ha ht
  have hg'_mono : StrictMonoOn g' (Icc 0 1) := strictMonoOn_deriv_muAt_Icc ha₁ ha ht
  have hg'0 : g' 0 = -1 / (a₁ : ℝ) := deriv_muAt_zero ha₁ ha₂ ht
  have hg'1 : g' 1 = 1 / (a₂ : ℝ) := deriv_muAt_one ha₁ ha₂ ht
  have h0_mem : (0 : ℝ) ∈ Icc (g' 0) (g' 1) := by
    rw [hg'0, hg'1, neg_div]
    exact ⟨by linarith [div_pos one_pos ha₁_pos], by positivity⟩
  obtain ⟨rm, hrm_icc, hrm_zero⟩ := intermediate_value_Icc zero_le_one hg'_cont h0_mem
  have hrm_eq : rMin a₁ a₂ t = rm := by
    apply le_antisymm
    · refine csInf_le ⟨0, fun z hz ↦ hz.1.1⟩ ⟨hrm_icc, hrm_zero.symm.le⟩
    · refine le_csInf ⟨rm, hrm_icc, hrm_zero.symm.le⟩ fun z hz ↦ ?_
      by_contra! hlt
      have hz_neg : g' z < g' rm := hg'_mono hz.1 hrm_icc hlt
      linarith [hz.2, hrm_zero]
  rw [hrm_eq]
  have hrm_ioo : rm ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hrm_icc.1 with rfl | hpos
      · rw [neg_div] at hg'0
        linarith [div_pos one_pos ha₁_pos]
      · exact hpos
    · rcases eq_or_lt_of_le hrm_icc.2 with rfl | hlt1
      · have : (0 : ℝ) < 1 / a₂ := by positivity
        linarith
      · exact hlt1
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  have hg_cont : ContinuousOn g (Icc 0 1) := (continuous_muAt ht_enn).continuousOn
  have hanti : StrictAntiOn g (Icc 0 rm) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 rm)
      (hg_cont.mono (Icc_subset_Icc_right hrm_icc.2)) ?_
    intro z hz
    rw [interior_Icc] at hz
    have hz_icc : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, le_trans hz.2.le hrm_icc.2⟩
    have hlt := hg'_mono hz_icc hrm_icc hz.2
    linarith
  have hmono : StrictMonoOn g (Icc rm 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc rm 1)
      (hg_cont.mono (Icc_subset_Icc_left hrm_icc.1)) ?_
    intro z hz
    rw [interior_Icc] at hz
    have hz_icc : z ∈ Icc (0 : ℝ) 1 := ⟨le_trans hrm_icc.1 hz.1.le, hz.2.le⟩
    have hgt := hg'_mono hrm_icc hz_icc hz.1
    linarith
  exact ⟨hrm_ioo, hrm_zero, hanti, hmono⟩

/-- For all $t \in [1, \infty]$, $r_0(t)$ is the least element of
$\{r \in [0, 1] : \mu_t(r) = \frac{1}{a_2}\}$ (`paper.tex:L124`). -/
theorem isLeast_r0 {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) {t : ℝ≥0∞} (ht : 1 ≤ t) :
    IsLeast {r ∈ Icc (0 : ℝ) 1 | muAt a₁ a₂ t r = 1 / (a₂ : ℝ)} (r0 a₁ a₂ t) := by
  let A : Set ℝ := {r ∈ Icc (0 : ℝ) 1 | muAt a₁ a₂ t r = 1 / (a₂ : ℝ)}
  have h1_mem : (1 : ℝ) ∈ A := ⟨⟨zero_le_one, le_rfl⟩, (muprops_endpoints ha₁ ha ht).2.1⟩
  have hclosed : IsClosed A :=
    isClosed_Icc.inter (isClosed_eq (continuous_muAt ht) continuous_const)
  exact ⟨hclosed.csInf_mem ⟨1, h1_mem⟩ ⟨0, fun r hr ↦ hr.1.1⟩,
    fun r hr ↦ csInf_le ⟨0, fun z hz ↦ hz.1.1⟩ hr⟩

/-- For all $t > 1$, $r_0(t) \in (0, r_m) \subset (0, 1)$ and $\mu_t(r_0(t)) = \frac{1}{a_2}$. -/
theorem r0Real_mem_Ioo {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) {t : ℝ} (ht : 1 < t) :
    r0Real a₁ a₂ t ∈ Ioo (0 : ℝ) (rMin a₁ a₂ t) ∧
      muAt a₁ a₂ (ENNReal.ofReal t) (r0Real a₁ a₂ t) = 1 / (a₂ : ℝ) := by
  obtain ⟨hrm_ioo, _, hanti, hmono⟩ := rMin_spec ha₁ ha ht
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  have hend := muprops_endpoints ha₁ ha ht_enn
  let g := muAt a₁ a₂ (ENNReal.ofReal t)
  have hg_cont : ContinuousOn g (Icc 0 (rMin a₁ a₂ t)) :=
    (continuous_muAt ht_enn).continuousOn.mono (Icc_subset_Icc_right hrm_ioo.2.le)
  have hg_rm_lt : g (rMin a₁ a₂ t) < 1 / (a₂ : ℝ) := by
    rw [← hend.2.1]
    exact hmono ⟨le_rfl, hrm_ioo.2.le⟩ ⟨hrm_ioo.2.le, le_rfl⟩ hrm_ioo.2
  have hmem_val : 1 / (a₂ : ℝ) ∈ Icc (g (rMin a₁ a₂ t)) (g 0) := by
    refine ⟨hg_rm_lt.le, ?_⟩
    change 1 / (a₂ : ℝ) ≤ muAt a₁ a₂ (ENNReal.ofReal t) 0
    linarith [hend.1, hend.2.1, hend.2.2]
  obtain ⟨r_star, hr_star_icc, hr_star_eq⟩ :=
    intermediate_value_Icc' hrm_ioo.1.le hg_cont hmem_val
  have hleast := isLeast_r0 ha₁ ha ht_enn
  have hr0_le : r0Real a₁ a₂ t ≤ r_star :=
    hleast.2 ⟨⟨hr_star_icc.1, le_trans hr_star_icc.2 hrm_ioo.2.le⟩, hr_star_eq⟩
  have hr0_mem := hleast.1
  have hr0_eq_r_star : r0Real a₁ a₂ t = r_star := by
    have hr0_icc_rm : r0Real a₁ a₂ t ∈ Icc 0 (rMin a₁ a₂ t) :=
      ⟨hr0_mem.1.1, le_trans hr0_le hr_star_icc.2⟩
    exact hanti.injOn hr0_icc_rm hr_star_icc (hr0_mem.2.trans hr_star_eq.symm)
  refine ⟨⟨?_, ?_⟩, hr0_mem.2⟩
  · rcases eq_or_lt_of_le hr0_mem.1.1 with h0 | hpos
    · exfalso
      have hg0 : muAt a₁ a₂ (ENNReal.ofReal t) (r0Real a₁ a₂ t) = 1 / (a₁ : ℝ) := by
        rw [r0Real_apply, ← h0, hend.1]
      have hg1 : muAt a₁ a₂ (ENNReal.ofReal t) (r0Real a₁ a₂ t) = 1 / (a₂ : ℝ) := hr0_mem.2
      linarith [hend.1, hend.2.1, hend.2.2]
    · exact hpos
  · rcases eq_or_lt_of_le (hr0_eq_r_star ▸ hr_star_icc.2) with hrm | hlt
    · exfalso
      have hgrm : g (r0Real a₁ a₂ t) < 1 / (a₂ : ℝ) := hrm.symm ▸ hg_rm_lt
      have hg1 : g (r0Real a₁ a₂ t) = 1 / (a₂ : ℝ) := hr0_mem.2
      linarith
    · exact hlt

/-- **Lemma 3** (`\label{r0}`, `paper.tex:L129-L138`): for all $t \in (1, \infty)$ and
$l \in (\frac{1}{a_2}, \frac{1}{a_1}]$, there exists $r_l \in [0, r_0(t))$ such that
$\{r \in [0, 1] : \mu_t(r) = l\} = \{r_l\}$ and, for all $r \in [0, 1]$,
$\mu_t(r) < l \iff r > r_l$. -/
theorem lemma_3_r0 {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ} (ht : 1 < t) {l : ℝ} (hl : l ∈ Ioc (1 / (a₂ : ℝ)) (1 / (a₁ : ℝ))) :
    ∃ r_l ∈ Ico (0 : ℝ) (r0Real a₁ a₂ t),
      {r ∈ Icc (0 : ℝ) 1 | muAt a₁ a₂ (ENNReal.ofReal t) r = l} = {r_l} ∧
        ∀ r ∈ Icc (0 : ℝ) 1, muAt a₁ a₂ (ENNReal.ofReal t) r < l ↔ r_l < r := by
  obtain ⟨hrm_ioo, _, hanti, hmono⟩ := rMin_spec ha₁ ha ht
  obtain ⟨hr0_ioo, hr0_val⟩ := r0Real_mem_Ioo ha₁ ha ht
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  have hend := muprops_endpoints ha₁ ha ht_enn
  let g := muAt a₁ a₂ (ENNReal.ofReal t)
  have hr0_le_1 : r0Real a₁ a₂ t ≤ 1 := le_trans hr0_ioo.2.le hrm_ioo.2.le
  have hg_cont : ContinuousOn g (Icc 0 (r0Real a₁ a₂ t)) :=
    (continuous_muAt ht_enn).continuousOn.mono (Icc_subset_Icc_right hr0_le_1)
  have hl_mem : l ∈ Icc (g (r0Real a₁ a₂ t)) (g 0) := by
    change l ∈ Icc (muAt a₁ a₂ (ENNReal.ofReal t) (r0Real a₁ a₂ t))
      (muAt a₁ a₂ (ENNReal.ofReal t) 0)
    rw [hr0_val, hend.1]
    exact ⟨hl.1.le, hl.2⟩
  obtain ⟨r_l, hrl_icc, hrl_eq⟩ :=
    intermediate_value_Icc' hr0_ioo.1.le hg_cont hl_mem
  have hrl_lt_r0 : r_l < r0Real a₁ a₂ t := by
    rcases eq_or_lt_of_le hrl_icc.2 with heq | hlt
    · exfalso
      have : g r_l = 1 / (a₂ : ℝ) := heq ▸ hr0_val
      linarith [hl.1]
    · exact hlt
  have hge_r0_lt : ∀ r ∈ Icc (r0Real a₁ a₂ t) 1, g r < l := by
    intro r hr
    by_cases hrm : r ≤ rMin a₁ a₂ t
    · have hle : g r ≤ g (r0Real a₁ a₂ t) :=
        hanti.antitoneOn ⟨hr0_ioo.1.le, hr0_ioo.2.le⟩ ⟨le_trans hr0_ioo.1.le hr.1, hrm⟩ hr.1
      linarith [hr0_val, hl.1]
    · push Not at hrm
      have hle : g r ≤ g 1 :=
        hmono.monotoneOn ⟨hrm.le, hr.2⟩ ⟨hrm_ioo.2.le, le_rfl⟩ hr.2
      linarith [hend.2.1, hl.1]
  have hanti_r0 : StrictAntiOn g (Icc 0 (r0Real a₁ a₂ t)) :=
    hanti.mono (Icc_subset_Icc_right hr0_ioo.2.le)
  refine ⟨r_l, ⟨hrl_icc.1, hrl_lt_r0⟩, ?_, ?_⟩
  · ext r
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hr_icc, hr_eq⟩
      by_cases hle : r ≤ r0Real a₁ a₂ t
      · exact hanti_r0.injOn ⟨hr_icc.1, hle⟩ hrl_icc (hr_eq.trans hrl_eq.symm)
      · push Not at hle
        exfalso
        linarith [hge_r0_lt r ⟨hle.le, hr_icc.2⟩]
    · rintro rfl
      exact ⟨⟨hrl_icc.1, le_trans hrl_lt_r0.le hr0_le_1⟩, hrl_eq⟩
  · intro r hr_icc
    by_cases hle : r ≤ r0Real a₁ a₂ t
    · rw [← hrl_eq]
      constructor
      · intro hlt_g
        by_contra! hle_r
        have hge_g := hanti_r0.antitoneOn ⟨hr_icc.1, hle⟩ hrl_icc hle_r
        linarith
      · intro hlt_r
        exact hanti_r0 hrl_icc ⟨hr_icc.1, hle⟩ hlt_r
    · push Not at hle
      exact ⟨fun _ ↦ lt_trans hrl_lt_r0 hle, fun _ ↦ hge_r0_lt r ⟨hle.le, hr_icc.2⟩⟩

/-- Closed-form algebraic identity for $P(t) = \mu_t'(r_0(t))$ (`paper.tex:L152-L154`):
for all $t \in (1, \infty)$,
$P(t) = -\frac{1}{a_2} \cdot \frac{1 - r_0(t)^{t - 1}}{1 - r_0(t)}$. -/
theorem slopeParam_eq {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) {t : ℝ} (ht : 1 < t) :
    slopeParam a₁ a₂ t =
      -(1 / (a₂ : ℝ)) * ((1 - r0Real a₁ a₂ t ^ (t - 1)) / (1 - r0Real a₁ a₂ t)) := by
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  obtain ⟨hr0_rm, hr0_val⟩ := r0Real_mem_Ioo ha₁ ha ht
  obtain ⟨hrm_ioo, _, _, _⟩ := rMin_spec ha₁ ha ht
  let v : ℝ := r0Real a₁ a₂ t
  have hv_ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hr0_rm.1, lt_trans hr0_rm.2 hrm_ioo.2⟩
  have hv_icc : v ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hv_ioo
  rw [slopeParam_def, deriv_muAt_of_mem_Icc ha₁ ha₂ ht hv_icc]
  change muAt a₁ a₂ (ENNReal.ofReal t) v ^ (1 - t) *
      (-(1 / (a₁ : ℝ)) * ((1 - v) / (a₁ : ℝ)) ^ (t - 1) +
        (1 / (a₂ : ℝ)) * (v / (a₂ : ℝ)) ^ (t - 1)) =
    -(1 / (a₂ : ℝ)) * ((1 - v ^ (t - 1)) / (1 - v))
  have hu_pos : 0 < (1 - v) / (a₁ : ℝ) := div_pos (by linarith [hv_ioo.2]) ha₁_pos
  have hv_pos : 0 < v / (a₂ : ℝ) := div_pos hv_ioo.1 ha₂_pos
  have hmu_pow : ((1 - v) / (a₁ : ℝ)) ^ t + (v / (a₂ : ℝ)) ^ t = (1 / (a₂ : ℝ)) ^ t := by
    have h1 := muAt_ofReal_eq (a₁ := a₁) (a₂ := a₂) ht0 hv_icc
    have h2 : muAt a₁ a₂ (ENNReal.ofReal t) v = 1 / (a₂ : ℝ) := hr0_val
    rw [h2] at h1
    have hsum_nonneg : 0 ≤ ((1 - v) / (a₁ : ℝ)) ^ t + (v / (a₂ : ℝ)) ^ t :=
      add_nonneg (Real.rpow_nonneg hu_pos.le t) (Real.rpow_nonneg hv_pos.le t)
    calc
      ((1 - v) / (a₁ : ℝ)) ^ t + (v / (a₂ : ℝ)) ^ t =
          ((((1 - v) / (a₁ : ℝ)) ^ t + (v / (a₂ : ℝ)) ^ t) ^ (1 / t)) ^ t := by
        rw [← Real.rpow_mul hsum_nonneg, one_div_mul_cancel ht0.ne', Real.rpow_one]
      _ = (1 / (a₂ : ℝ)) ^ t := by rw [← h1]
  have hu_split : ((1 - v) / (a₁ : ℝ)) ^ t =
      ((1 - v) / (a₁ : ℝ)) * ((1 - v) / (a₁ : ℝ)) ^ (t - 1) := by
    have h1 : t = 1 + (t - 1) := by ring
    nth_rw 1 [h1]
    rw [Real.rpow_add hu_pos, Real.rpow_one]
  have hut1_eq : (-(1 / (a₁ : ℝ)) * ((1 - v) / (a₁ : ℝ)) ^ (t - 1)) =
      -(((1 - v) / (a₁ : ℝ)) ^ t / (1 - v)) := by
    have hne : 1 - v ≠ 0 := sub_ne_zero.mpr hv_ioo.2.ne'
    rw [hu_split]
    field_simp [ha₁_pos.ne', hne]
  have hv_div : (v / (a₂ : ℝ)) ^ (t - 1) = v ^ (t - 1) * (1 / (a₂ : ℝ)) ^ (t - 1) := by
    rw [div_eq_mul_one_div, Real.mul_rpow hv_ioo.1.le (by positivity)]
  have hv_t_div : (v / (a₂ : ℝ)) ^ t = v ^ t * (1 / (a₂ : ℝ)) ^ t := by
    rw [div_eq_mul_one_div, Real.mul_rpow hv_ioo.1.le (by positivity)]
  have ha₂_split : (1 / (a₂ : ℝ)) ^ t = (1 / (a₂ : ℝ)) * (1 / (a₂ : ℝ)) ^ (t - 1) := by
    have h1 : t = 1 + (t - 1) := by ring
    nth_rw 1 [h1]
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  have ha₂_cancel : (1 / (a₂ : ℝ)) ^ (1 - t) * (1 / (a₂ : ℝ)) ^ (t - 1) = 1 := by
    rw [← Real.rpow_add (by positivity)]
    simp
  have hu_t_val : ((1 - v) / (a₁ : ℝ)) ^ t = (1 - v ^ t) * (1 / (a₂ : ℝ)) ^ t := by
    linarith [hmu_pow, hv_t_div]
  have hv_t_split : v ^ t = v * v ^ (t - 1) := by
    have h1 : t = 1 + (t - 1) := by ring
    nth_rw 1 [h1]
    rw [Real.rpow_add hv_ioo.1, Real.rpow_one]
  have h1v_ne : 1 - v ≠ 0 := sub_ne_zero.mpr hv_ioo.2.ne'
  rw [hr0_val, hut1_eq, hu_t_val, ha₂_split, hv_div]
  calc
    (1 / (a₂ : ℝ)) ^ (1 - t) *
        (-((1 - v ^ t) * (1 / (a₂ : ℝ) * (1 / (a₂ : ℝ)) ^ (t - 1)) / (1 - v)) +
          1 / (a₂ : ℝ) * (v ^ (t - 1) * (1 / (a₂ : ℝ)) ^ (t - 1))) =
        ((1 / (a₂ : ℝ)) ^ (1 - t) * (1 / (a₂ : ℝ)) ^ (t - 1)) *
          (1 / (a₂ : ℝ)) * (-(1 - v ^ t) / (1 - v) + v ^ (t - 1)) := by
      field_simp [h1v_ne]
    _ = -(1 / (a₂ : ℝ)) * ((1 - v ^ (t - 1)) / (1 - v)) := by
      rw [ha₂_cancel, hv_t_split]
      field_simp [h1v_ne]
      ring

/-- Strict bounds $-\frac{1}{a_1} < P(t) < 0$ for all $t \in (1, \infty)$. -/
theorem slopeParam_bounds {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) {t : ℝ} (ht : 1 < t) :
    -1 / (a₁ : ℝ) < slopeParam a₁ a₂ t ∧ slopeParam a₁ a₂ t < 0 := by
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha
  obtain ⟨hrm_ioo, hrm_zero, _, _⟩ := rMin_spec ha₁ ha ht
  obtain ⟨hr0_rm, _⟩ := r0Real_mem_Ioo ha₁ ha ht
  have hmono := strictMonoOn_deriv_muAt_Icc ha₁ ha ht
  have hr0_icc : r0Real a₁ a₂ t ∈ Icc (0 : ℝ) 1 :=
    ⟨hr0_rm.1.le, le_trans hr0_rm.2.le hrm_ioo.2.le⟩
  rw [slopeParam_def]
  constructor
  · rw [← deriv_muAt_zero ha₁ ha₂ ht]
    exact hmono ⟨le_rfl, zero_le_one⟩ hr0_icc hr0_rm.1
  · rw [← hrm_zero]
    exact hmono hr0_icc (Ioo_subset_Icc_self hrm_ioo) hr0_rm.2

/-- Exact characterization $|P(t)| > \frac{1}{a_2} \iff t > 2$ for $t \in (1, \infty)$
(resolving Remark 1, `paper.tex:L465`). -/
theorem one_div_lt_abs_slopeParam_iff_two_lt {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ} (ht : 1 < t) :
    1 / (a₂ : ℝ) < |slopeParam a₁ a₂ t| ↔ 2 < t := by
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  have hneg := (slopeParam_bounds ha₁ ha ht).2
  obtain ⟨hr0_rm, _⟩ := r0Real_mem_Ioo ha₁ ha ht
  obtain ⟨hrm_ioo, _, _, _⟩ := rMin_spec ha₁ ha ht
  let v : ℝ := r0Real a₁ a₂ t
  have hv0 : 0 < v := hr0_rm.1
  have hv1 : v < 1 := lt_trans hr0_rm.2 hrm_ioo.2
  rw [abs_of_neg hneg, slopeParam_eq ha₁ ha ht]
  change 1 / (a₂ : ℝ) < -(-(1 / (a₂ : ℝ)) * ((1 - v ^ (t - 1)) / (1 - v))) ↔ 2 < t
  have hsimp : -(-(1 / (a₂ : ℝ)) * ((1 - v ^ (t - 1)) / (1 - v))) =
      (1 / (a₂ : ℝ)) * ((1 - v ^ (t - 1)) / (1 - v)) := by ring
  rw [hsimp]
  have h1a2_pos : 0 < 1 / (a₂ : ℝ) := by positivity
  have h1v_pos : 0 < 1 - v := by linarith
  constructor
  · intro hlt
    have hquot : 1 < (1 - v ^ (t - 1)) / (1 - v) := by
      have h1 : 1 * (1 / (a₂ : ℝ)) < ((1 - v ^ (t - 1)) / (1 - v)) * (1 / (a₂ : ℝ)) := by
        linarith
      exact lt_of_mul_lt_mul_right h1 h1a2_pos.le
    have hv_pow_lt : v ^ (t - 1) < v ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have h2 := (lt_div_iff₀ h1v_pos).mp hquot
      linarith
    by_contra! hle2
    have hv_pow_ge : v ^ (1 : ℝ) ≤ v ^ (t - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hv0 hv1.le (by linarith)
    linarith
  · intro ht2
    have hv_pow_lt : v ^ (t - 1) < v ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt hv0 hv1 (by linarith)
    rw [Real.rpow_one] at hv_pow_lt
    have hquot : 1 < (1 - v ^ (t - 1)) / (1 - v) :=
      (lt_div_iff₀ h1v_pos).mpr (by linarith)
    calc
      1 / (a₂ : ℝ) = (1 / (a₂ : ℝ)) * 1 := (mul_one _).symm
      _ < (1 / (a₂ : ℝ)) * ((1 - v ^ (t - 1)) / (1 - v)) :=
        mul_lt_mul_of_pos_left hquot h1a2_pos

end Papers.arxiv_2404_02310

