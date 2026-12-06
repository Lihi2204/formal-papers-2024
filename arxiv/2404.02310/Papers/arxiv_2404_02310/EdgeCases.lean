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

public import Papers.arxiv_2404_02310.SparseInterval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Rat.Denumerable

/-!
# Locating the Edge Cases (Section 6)

This module formalizes Section 6 of `arXiv:2404.02310v1`:

1. **Lemma 4 (`\label{decrease}`, `paper.tex:L274-L276`)**: $r_0$ is strictly decreasing on
   $[1, \infty]$ (`lemma_4_decrease` and `strictAntiOn_r0Real_Ici`).
2. **Lemma 5 (`\label{IVT}`, `paper.tex:L282-L287`)**: $\mathrm{range}(r_0) = [r_0(\infty), r_0(1)]
   = [\frac{a_2 - a_1}{a_2}, 1]$.
3. **Corollary 1 (`\label{r0cor}`, `paper.tex:L301-L308`)**: countability of $r_0^{-1}(\mathbb{Q})$
   and $\mathcal{T}$, continuity of $r_0$, and density of $r_0^{-1}(\mathbb{Q})$ in every ray
   $(a, \infty)$ with $a > 1$ (and indeed $a \ge 1$).
4. **Lemma 6 (`\label{limlemma}`, `paper.tex:L386-L388`)**: for $0 < r < \frac{a_2}{a_1 + a_2}$,
   $\lim_{t \to \infty} \mu_t'(r) = -\frac{1}{a_1}$.
5. **Corollary 2 (`\label{limcor}`, `paper.tex:L402-L404`)**: for $0 < r < \frac{a_2}{a_1 + a_2}$,
   there exists $T$ such that $\mu_t'(r) < -\frac{1}{a_2}$ for all $t \ge T$.
6. **Proposition 4 (`\label{bigTprop}`, `paper.tex:L412-L414`)**: there exists $T > 1$ such that
   $|\mu_t'(r_0(t))| > \frac{1}{a_2}$ for all $t \in (T, \infty)$ and $\mathcal{T}$ is dense in
   $(T, \infty)$.

## Source correspondence

- Lemma 4 (`\label{decrease}`, `paper.tex:L274-L276`): `lemma_4_decrease`,
  `strictAntiOn_r0Real_Ici`.
- Lemma 5 (`\label{IVT}`, `paper.tex:L282-L287`): `lemma_5_IVT`, `r0_one`, `r0_top`,
  `image_r0Real_Ioi`.
- Corollary 1 (`\label{r0cor}`, `paper.tex:L301-L308`): `corollary_1_r0cor`.
- Lemma 6 (`\label{limlemma}`, `paper.tex:L386-L388`): `lemma_6_limlemma`.
- Corollary 2 (`\label{limcor}`, `paper.tex:L402-L404`): `corollary_2_limcor`.
- Proposition 4 (`\label{bigTprop}`, `paper.tex:L412-L414`): `proposition_4_bigTprop`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02310

open scoped ENNReal NNReal
open Filter Set Topology

/-! ### 1. Endpoint Values $r_0(1)$, $r_0(\infty)$, and Uniqueness on $[0, 1)$ -/

/-- Exact value $r_0(1) = 1$ (`paper.tex:L283, L292`). -/
theorem r0_one {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    r0 a₁ a₂ 1 = 1 := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have hleast := isLeast_r0 ha₁ ha (le_rfl : (1 : ℝ≥0∞) ≤ 1)
  rcases hleast.1 with ⟨hr_icc, hr_eq⟩
  rcases eq_or_lt_of_le hr_icc.2 with heq | hlt
  · exact heq
  · exfalso
    have h1_eq : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    nth_rw 1 [h1_eq] at hr_eq
    rw [muAt_ofReal_eq (a₁ := a₁) (a₂ := a₂) zero_lt_one hr_icc] at hr_eq
    simp only [Real.rpow_one, one_div, inv_one] at hr_eq
    have hlt_inv : (a₂ : ℝ)⁻¹ < (a₁ : ℝ)⁻¹ :=
      inv_strictAnti₀ ha₁_pos (Nat.cast_lt.mpr ha)
    have hpos : 0 < 1 - r0 a₁ a₂ 1 := sub_pos.mpr hlt
    have hgt : (a₂ : ℝ)⁻¹ < (1 - r0 a₁ a₂ 1) / (a₁ : ℝ) + r0 a₁ a₂ 1 / (a₂ : ℝ) := by
      calc
        (a₂ : ℝ)⁻¹ = (1 - r0 a₁ a₂ 1) * (a₂ : ℝ)⁻¹ + r0 a₁ a₂ 1 * (a₂ : ℝ)⁻¹ := by ring
        _ < (1 - r0 a₁ a₂ 1) * (a₁ : ℝ)⁻¹ + r0 a₁ a₂ 1 * (a₂ : ℝ)⁻¹ := by nlinarith
        _ = (1 - r0 a₁ a₂ 1) / (a₁ : ℝ) + r0 a₁ a₂ 1 / (a₂ : ℝ) := by ring
    linarith

/-- Exact value $r_0(\infty) = \frac{a_2 - a_1}{a_2}$ (`paper.tex:L283, L294, L417`). -/
theorem r0_top {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    r0 a₁ a₂ ⊤ = ((a₂ : ℝ) - a₁) / (a₂ : ℝ) := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  have ha_lt : (a₁ : ℝ) < a₂ := Nat.cast_lt.mpr ha
  let r_inf : ℝ := ((a₂ : ℝ) - a₁) / (a₂ : ℝ)
  have hr_inf_icc : r_inf ∈ Icc (0 : ℝ) 1 := by
    dsimp [r_inf]
    refine ⟨div_nonneg (by linarith) ha₂_pos.le, ?_⟩
    rw [div_le_one ha₂_pos]
    linarith
  have hval_inf : muAt a₁ a₂ ⊤ r_inf = 1 / (a₂ : ℝ) := by
    rw [muAt_top_eq_max hr_inf_icc]
    have h1 : (1 - r_inf) / (a₁ : ℝ) = 1 / (a₂ : ℝ) := by
      dsimp [r_inf]
      field_simp [ha₁_pos.ne', ha₂_pos.ne']
      ring
    have h2 : r_inf / (a₂ : ℝ) ≤ 1 / (a₂ : ℝ) :=
      div_le_div_of_nonneg_right hr_inf_icc.2 ha₂_pos.le
    rw [h1, max_eq_left h2]
  have hleast := isLeast_r0 ha₁ ha (le_top : (1 : ℝ≥0∞) ≤ ⊤)
  apply le_antisymm
  · exact hleast.2 ⟨hr_inf_icc, hval_inf⟩
  · rcases hleast.1 with ⟨hr_icc, hr_eq⟩
    rw [muAt_top_eq_max hr_icc] at hr_eq
    have hle1 : (1 - r0 a₁ a₂ ⊤) / (a₁ : ℝ) ≤ 1 / (a₂ : ℝ) := by
      rw [← hr_eq]
      exact le_max_left _ _
    have hmul : 1 - r0 a₁ a₂ ⊤ ≤ (a₁ : ℝ) / (a₂ : ℝ) := by
      have h1 := (div_le_iff₀ ha₁_pos).mp hle1
      linarith [show 1 / (a₂ : ℝ) * (a₁ : ℝ) = (a₁ : ℝ) / (a₂ : ℝ) by ring]
    have heq_inf : r_inf = 1 - (a₁ : ℝ) / (a₂ : ℝ) := by
      dsimp [r_inf]
      field_simp [ha₂_pos.ne']
    linarith

/-- Uniqueness of $r_0(t)$ on $[0, 1)$: if $t > 1$, $r \in [0, 1)$, and $\mu_t(r) = \frac{1}{a_2}$,
then $r_0(t) = r$. -/
theorem eq_r0Real_of_muAt_eq {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ} (ht : 1 < t) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hval : muAt a₁ a₂ (ENNReal.ofReal t) r = 1 / (a₂ : ℝ)) :
    r0Real a₁ a₂ t = r := by
  obtain ⟨hrm_ioo, _, hanti, hmono⟩ := rMin_spec ha₁ ha ht
  obtain ⟨hr₀_rm, hr₀_val⟩ := r0Real_mem_Ioo ha₁ ha ht
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  by_cases hle : r ≤ rMin a₁ a₂ t
  · exact hanti.injOn ⟨hr₀_rm.1.le, hr₀_rm.2.le⟩ ⟨hr.1, hle⟩ (hr₀_val.trans hval.symm)
  · push Not at hle
    exfalso
    have hlt_1 : muAt a₁ a₂ (ENNReal.ofReal t) r < muAt a₁ a₂ (ENNReal.ofReal t) 1 :=
      hmono ⟨hle.le, hr.2.le⟩ ⟨hrm_ioo.2.le, le_rfl⟩ hr.2
    have hg1 : muAt a₁ a₂ (ENNReal.ofReal t) 1 = 1 / (a₂ : ℝ) :=
      (muprops_endpoints ha₁ ha ht_enn).2.1
    linarith

/-! ### 2. Lemma 4 (`\label{decrease}`), Lemma 5 (`\label{IVT}`), and
Corollary 1 (`\label{r0cor}`) -/

private lemma strictAnti_lp_pair {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {t₁ t₂ : ℝ≥0∞} (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂) :
    pairLpNorm t₂ u v < pairLpNorm t₁ u v := by
  have ht₁_top : t₁ ≠ ⊤ := ne_top_of_lt hlt
  let p₁ : ℝ := t₁.toReal
  have hp₁_pos : 0 < p₁ :=
    ENNReal.toReal_pos (pos_of_gt (lt_of_lt_of_le zero_lt_one ht₁)).ne' ht₁_top
  have hnorm₁ : pairLpNorm t₁ u v = (u ^ p₁ + v ^ p₁) ^ (1 / p₁) := by
    rw [pairLpNorm_def, WithLp.prod_norm_eq_add hp₁_pos]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
      abs_of_pos hu, abs_of_pos hv, one_div]
    rfl
  rcases eq_or_ne t₂ ⊤ with rfl | ht₂_top
  · rw [hnorm₁, pairLpNorm_def, WithLp.prod_norm_eq_sup]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, abs_of_pos hu, abs_of_pos hv]
    have hu_lt : u < (u ^ p₁ + v ^ p₁) ^ (1 / p₁) := by
      have hup : u = (u ^ p₁) ^ (1 / p₁) := by
        rw [← Real.rpow_mul hu.le, mul_one_div_cancel hp₁_pos.ne', Real.rpow_one]
      nth_rw 1 [hup]
      exact Real.rpow_lt_rpow (Real.rpow_nonneg hu.le p₁)
        (lt_add_of_pos_right _ (Real.rpow_pos_of_pos hv p₁)) (by positivity)
    have hv_lt : v < (u ^ p₁ + v ^ p₁) ^ (1 / p₁) := by
      have hvp : v = (v ^ p₁) ^ (1 / p₁) := by
        rw [← Real.rpow_mul hv.le, mul_one_div_cancel hp₁_pos.ne', Real.rpow_one]
      nth_rw 1 [hvp]
      exact Real.rpow_lt_rpow (Real.rpow_nonneg hv.le p₁)
        (lt_add_of_pos_left _ (Real.rpow_pos_of_pos hu p₁)) (by positivity)
    exact max_lt hu_lt hv_lt
  · let p₂ : ℝ := t₂.toReal
    have hp₁_lt_p₂ : p₁ < p₂ := (ENNReal.toReal_lt_toReal ht₁_top ht₂_top).mpr hlt
    have hp₂_pos : 0 < p₂ := lt_trans hp₁_pos hp₁_lt_p₂
    have hnorm₂ : pairLpNorm t₂ u v = (u ^ p₂ + v ^ p₂) ^ (1 / p₂) := by
      rw [pairLpNorm_def, WithLp.prod_norm_eq_add hp₂_pos]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
        abs_of_pos hu, abs_of_pos hv, one_div]
      rfl
    rw [hnorm₁, hnorm₂]
    let c : ℝ := (u ^ p₁ + v ^ p₁) ^ (1 / p₁)
    have hc_pos : 0 < c := by
      dsimp [c]
      exact Real.rpow_pos_of_pos
        (add_pos (Real.rpow_pos_of_pos hu p₁) (Real.rpow_pos_of_pos hv p₁)) _
    have huc_lt1 : u / c < 1 := by
      rw [div_lt_one hc_pos]
      have hup : u = (u ^ p₁) ^ (1 / p₁) := by
        rw [← Real.rpow_mul hu.le, mul_one_div_cancel hp₁_pos.ne', Real.rpow_one]
      nth_rw 1 [hup]
      exact Real.rpow_lt_rpow (Real.rpow_nonneg hu.le p₁)
        (lt_add_of_pos_right _ (Real.rpow_pos_of_pos hv p₁)) (by positivity)
    have hvc_lt1 : v / c < 1 := by
      rw [div_lt_one hc_pos]
      have hvp : v = (v ^ p₁) ^ (1 / p₁) := by
        rw [← Real.rpow_mul hv.le, mul_one_div_cancel hp₁_pos.ne', Real.rpow_one]
      nth_rw 1 [hvp]
      exact Real.rpow_lt_rpow (Real.rpow_nonneg hv.le p₁)
        (lt_add_of_pos_left _ (Real.rpow_pos_of_pos hu p₁)) (by positivity)
    have hsum1 : (u / c) ^ p₁ + (v / c) ^ p₁ = 1 := by
      rw [Real.div_rpow hu.le hc_pos.le, Real.div_rpow hv.le hc_pos.le, ← add_div]
      have hcp₁ : c ^ p₁ = u ^ p₁ + v ^ p₁ := by
        dsimp [c]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp₁_pos.ne', Real.rpow_one]
      rw [hcp₁, div_self (by positivity)]
    have hlt_u : (u / c) ^ p₂ < (u / c) ^ p₁ :=
      Real.rpow_lt_rpow_of_exponent_gt (div_pos hu hc_pos) huc_lt1 hp₁_lt_p₂
    have hlt_v : (v / c) ^ p₂ < (v / c) ^ p₁ :=
      Real.rpow_lt_rpow_of_exponent_gt (div_pos hv hc_pos) hvc_lt1 hp₁_lt_p₂
    have hsum2_lt1 : (u / c) ^ p₂ + (v / c) ^ p₂ < 1 := by linarith
    rw [Real.div_rpow hu.le hc_pos.le, Real.div_rpow hv.le hc_pos.le, ← add_div,
      div_lt_one (Real.rpow_pos_of_pos hc_pos p₂)] at hsum2_lt1
    calc
      (u ^ p₂ + v ^ p₂) ^ (1 / p₂) < (c ^ p₂) ^ (1 / p₂) :=
        Real.rpow_lt_rpow (by positivity) hsum2_lt1 (by positivity)
      _ = c := by
        rw [← Real.rpow_mul hc_pos.le, mul_one_div_cancel hp₂_pos.ne', Real.rpow_one]

/-- **Lemma 4** (`\label{decrease}`, `paper.tex:L274-L276`): $r_0$ is strictly decreasing on
$[1, \infty]$. -/
theorem lemma_4_decrease {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    StrictAntiOn (r0 a₁ a₂) (Icc 1 ⊤) := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  have ha_lt : (a₁ : ℝ) < a₂ := Nat.cast_lt.mpr ha
  intro t₁ ht₁ t₂ ht₂ hlt
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_gt1
  · rw [r0_one ha₁ ha]
    rcases eq_or_ne t₂ ⊤ with rfl | ht₂_top
    · rw [r0_top ha₁ ha, div_lt_one ha₂_pos]
      linarith
    · have ht₂_real : 1 < t₂.toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht₂_top).mpr hlt
      have heq_t₂ : t₂ = ENNReal.ofReal t₂.toReal := (ENNReal.ofReal_toReal ht₂_top).symm
      rw [heq_t₂, ← r0Real_apply]
      obtain ⟨hr₀_rm, _⟩ := r0Real_mem_Ioo ha₁ ha ht₂_real
      obtain ⟨hrm_ioo, _, _, _⟩ := rMin_spec ha₁ ha ht₂_real
      exact lt_trans hr₀_rm.2 hrm_ioo.2
  · have ht₁_top : t₁ ≠ ⊤ := ne_top_of_lt hlt
    have ht₁_real : 1 < t₁.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht₁_top).mpr ht₁_gt1
    have heq_t₁ : t₁ = ENNReal.ofReal t₁.toReal := (ENNReal.ofReal_toReal ht₁_top).symm
    obtain ⟨hr₁_rm, hr₁_val⟩ := r0Real_mem_Ioo ha₁ ha ht₁_real
    obtain ⟨hrm₁_ioo, _, _, _⟩ := rMin_spec ha₁ ha ht₁_real
    let r₁ : ℝ := r0 a₁ a₂ t₁
    have hr₁_eq : r₁ = r0Real a₁ a₂ t₁.toReal := by
      change r0 a₁ a₂ t₁ = r0 a₁ a₂ (ENNReal.ofReal t₁.toReal)
      rw [← heq_t₁]
    have hr₁_ioo : r₁ ∈ Ioo (0 : ℝ) 1 := by
      rw [hr₁_eq]
      exact ⟨hr₁_rm.1, lt_trans hr₁_rm.2 hrm₁_ioo.2⟩
    have hu_pos : 0 < (1 - r₁) / (a₁ : ℝ) := div_pos (by linarith [hr₁_ioo.2]) ha₁_pos
    have hv_pos : 0 < r₁ / (a₂ : ℝ) := div_pos hr₁_ioo.1 ha₂_pos
    have hmu_lt : muAt a₁ a₂ t₂ r₁ < 1 / (a₂ : ℝ) := by
      have h1 : muAt a₁ a₂ t₂ r₁ < muAt a₁ a₂ t₁ r₁ :=
        strictAnti_lp_pair hu_pos hv_pos ht₁.1 hlt
      have h2 : muAt a₁ a₂ t₁ r₁ = 1 / (a₂ : ℝ) := by
        rw [heq_t₁, hr₁_eq]
        exact hr₁_val
      linarith
    rcases eq_or_ne t₂ ⊤ with rfl | ht₂_top
    · rw [r0_top ha₁ ha]
      rw [muAt_top_eq_max (Ioo_subset_Icc_self hr₁_ioo)] at hmu_lt
      have hlt_u : (1 - r₁) / (a₁ : ℝ) < 1 / (a₂ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hmu_lt
      have hmul := (div_lt_iff₀ ha₁_pos).mp hlt_u
      rw [div_lt_iff₀ ha₂_pos]
      have h3 : (1 - r₁) * (a₂ : ℝ) < (a₁ : ℝ) := by
        have h4 := mul_lt_mul_of_pos_right hmul ha₂_pos
        have h5 : 1 / (a₂ : ℝ) * (a₁ : ℝ) * (a₂ : ℝ) = (a₁ : ℝ) := by
          field_simp [ha₂_pos.ne']
        linarith
      linarith
    · have ht₂_gt1 : (1 : ℝ≥0∞) < t₂ := lt_trans ht₁_gt1 hlt
      have ht₂_real : 1 < t₂.toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht₂_top).mpr ht₂_gt1
      have heq_t₂ : t₂ = ENNReal.ofReal t₂.toReal := (ENNReal.ofReal_toReal ht₂_top).symm
      obtain ⟨_, _, hanti₂, _⟩ := rMin_spec ha₁ ha ht₂_real
      obtain ⟨hr₂_rm, hr₂_val⟩ := r0Real_mem_Ioo ha₁ ha ht₂_real
      rw [heq_t₂, ← r0Real_apply]
      rw [heq_t₂] at hmu_lt
      by_contra! hge
      have hge_g := hanti₂.antitoneOn ⟨hr₁_ioo.1.le, le_trans hge hr₂_rm.2.le⟩
        ⟨hr₂_rm.1.le, hr₂_rm.2.le⟩ hge
      linarith [hr₂_val]

/-- Real-parameter version of Lemma 4 (`\label{decrease}`): `r0Real` is strictly decreasing on
$[1, \infty)$. -/
theorem strictAntiOn_r0Real_Ici {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    StrictAntiOn (r0Real a₁ a₂) (Ici 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁_enn : ENNReal.ofReal t₁ ∈ Icc (1 : ℝ≥0∞) ⊤ := by
    refine ⟨?_, le_top⟩
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht₁
  have ht₂_enn : ENNReal.ofReal t₂ ∈ Icc (1 : ℝ≥0∞) ⊤ := by
    refine ⟨?_, le_top⟩
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht₂
  have hlt_enn : ENNReal.ofReal t₁ < ENNReal.ofReal t₂ :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le zero_lt_one ht₂)).mpr hlt
  exact lemma_4_decrease ha₁ ha ht₁_enn ht₂_enn hlt_enn

/-- Open-interval image $r_0((1, \infty)) = (\frac{a_2 - a_1}{a_2}, 1)$ (`paper.tex:L290`). -/
theorem image_r0Real_Ioi {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    r0Real a₁ a₂ '' Ioi 1 = Ioo (((a₂ : ℝ) - a₁) / (a₂ : ℝ)) 1 := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hanti := lemma_4_decrease ha₁ ha
    have ht_enn : (1 : ℝ≥0∞) < ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one ht)).mpr ht
    have hlow : r0 a₁ a₂ ⊤ < r0 a₁ a₂ (ENNReal.ofReal t) :=
      hanti ⟨ht_enn.le, le_top⟩ ⟨le_top, le_top⟩ ENNReal.ofReal_lt_top
    have hhigh : r0 a₁ a₂ (ENNReal.ofReal t) < r0 a₁ a₂ 1 :=
      hanti ⟨le_rfl, le_top⟩ ⟨ht_enn.le, le_top⟩ ht_enn
    rw [r0_top ha₁ ha] at hlow
    rw [r0_one ha₁ ha] at hhigh
    exact ⟨hlow, hhigh⟩
  · intro hr
    have ha_lt : (a₁ : ℝ) < a₂ := Nat.cast_lt.mpr ha
    have hr_icc : r ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (div_nonneg (by linarith) ha₂_pos.le) hr.1.le, hr.2.le⟩
    have hmu1_gt : 1 / (a₂ : ℝ) < muAt a₁ a₂ (ENNReal.ofReal 1) r := by
      rw [muAt_ofReal_eq (a₁ := a₁) (a₂ := a₂) zero_lt_one hr_icc]
      simp only [Real.rpow_one, one_div, inv_one]
      have hlt_inv : (a₂ : ℝ)⁻¹ < (a₁ : ℝ)⁻¹ := inv_strictAnti₀ ha₁_pos (Nat.cast_lt.mpr ha)
      have hpos : 0 < 1 - r := sub_pos.mpr hr.2
      calc
        (a₂ : ℝ)⁻¹ = (1 - r) * (a₂ : ℝ)⁻¹ + r * (a₂ : ℝ)⁻¹ := by ring
        _ < (1 - r) * (a₁ : ℝ)⁻¹ + r * (a₂ : ℝ)⁻¹ := by nlinarith
        _ = (1 - r) / (a₁ : ℝ) + r / (a₂ : ℝ) := by ring
    have hmu_top_lt : muAt a₁ a₂ ⊤ r < 1 / (a₂ : ℝ) := by
      rw [muAt_top_eq_max hr_icc]
      refine max_lt ?_ (div_lt_div_of_pos_right (by linarith [hr.2]) ha₂_pos)
      have h1 : (a₂ : ℝ) - a₁ < r * (a₂ : ℝ) := (div_lt_iff₀ ha₂_pos).mp hr.1
      rw [div_lt_div_iff₀ ha₁_pos ha₂_pos]
      linarith
    have hlim := tendsto_mu_ofReal_atTop (a₁ := a₁) (a₂ := a₂) hr_icc
    have hev := hlim.eventually (gt_mem_nhds hmu_top_lt)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨B, hB⟩ := hev
    let T : ℝ := max 2 B
    have hT_gt1 : 1 < T := lt_of_lt_of_le one_lt_two (le_max_left 2 B)
    have hmuT_lt : muAt a₁ a₂ (ENNReal.ofReal T) r < 1 / (a₂ : ℝ) :=
      hB T (le_max_right 2 B)
    have hcont_t : ContinuousOn (fun p : ℝ ↦ muAt a₁ a₂ (ENNReal.ofReal p) r) (Icc 1 T) := by
      have hc1 : ContinuousOn (mu a₁ a₂ r) (Icc 1 ⊤) :=
        continuousOn_mu_Icc_top ha₁ (lt_trans ha₁ ha) hr_icc
      refine hc1.comp ENNReal.continuous_ofReal.continuousOn fun p hp ↦ ⟨?_, le_top⟩
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp.1
    obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc' hT_gt1.le hcont_t
      ⟨hmuT_lt.le, hmu1_gt.le⟩
    have ht_gt1 : 1 < t := by
      rcases eq_or_lt_of_le ht_icc.1 with rfl | hgt
      · linarith
      · exact hgt
    exact ⟨t, ht_gt1, eq_r0Real_of_muAt_eq ha₁ ha ht_gt1 ⟨hr_icc.1, hr.2⟩ ht_eq⟩

/-- **Lemma 5** (`\label{IVT}`, `paper.tex:L282-L287`):
$\mathrm{range}(r_0) = [r_0(\infty), r_0(1)] = [\frac{a_2 - a_1}{a_2}, 1]$. -/
theorem lemma_5_IVT {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    r0 a₁ a₂ '' Icc 1 ⊤ = Icc (r0 a₁ a₂ ⊤) (r0 a₁ a₂ 1) ∧
      Icc (r0 a₁ a₂ ⊤) (r0 a₁ a₂ 1) = Icc (((a₂ : ℝ) - a₁) / (a₂ : ℝ)) 1 := by
  have hend_eq : Icc (r0 a₁ a₂ ⊤) (r0 a₁ a₂ 1) = Icc (((a₂ : ℝ) - a₁) / (a₂ : ℝ)) 1 := by
    rw [r0_top ha₁ ha, r0_one ha₁ ha]
  refine ⟨?_, hend_eq⟩
  rw [hend_eq]
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hanti := lemma_4_decrease ha₁ ha
    have hlow : r0 a₁ a₂ ⊤ ≤ r0 a₁ a₂ t := hanti.antitoneOn ht ⟨le_top, le_top⟩ ht.2
    have hhigh : r0 a₁ a₂ t ≤ r0 a₁ a₂ 1 := hanti.antitoneOn ⟨le_rfl, le_top⟩ ht ht.1
    rw [r0_top ha₁ ha] at hlow
    rw [r0_one ha₁ ha] at hhigh
    exact ⟨hlow, hhigh⟩
  · intro hr
    rcases eq_or_lt_of_le hr.1 with rfl | hgt
    · exact ⟨⊤, ⟨le_top, le_rfl⟩, r0_top ha₁ ha⟩
    · rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · exact ⟨1, ⟨le_rfl, le_top⟩, r0_one ha₁ ha⟩
      · obtain ⟨t, ht, hrt⟩ := (Set.ext_iff.mp (image_r0Real_Ioi ha₁ ha) r).mpr ⟨hgt, hlt⟩
        refine ⟨ENNReal.ofReal t, ⟨?_, le_top⟩, hrt⟩
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ht.le

/-- Corollary 1, part (1) (`\label{r0cor}`, `paper.tex:L304`): $r_0^{-1}(\mathbb{Q})$ and
$\mathcal{T}$ are countable. -/
theorem countable_r0RatPreimage_and_edgeCaseSet {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    (r0ENNRealRatPreimage a₁ a₂).Countable ∧
      (r0RatPreimage a₁ a₂).Countable ∧
      (edgeCaseSet a₁ a₂).Countable := by
  have hc_enn : (r0ENNRealRatPreimage a₁ a₂).Countable := by
    have hcnt : (⋃ q : ℚ, {t ∈ Icc (1 : ℝ≥0∞) ⊤ | r0 a₁ a₂ t = (q : ℝ)}).Countable :=
      Set.countable_iUnion fun q ↦ Set.Subsingleton.countable fun t₁ ht₁ t₂ ht₂ ↦
        (lemma_4_decrease ha₁ ha).injOn ht₁.1 ht₂.1 (ht₁.2.trans ht₂.2.symm)
    refine hcnt.mono fun t ht ↦ ?_
    rcases ht.2 with ⟨q, hq⟩
    exact Set.mem_iUnion.mpr ⟨q, ⟨ht.1, le_top⟩, hq.symm⟩
  have hc_real : (r0RatPreimage a₁ a₂).Countable := by
    have hcnt : (⋃ q : ℚ, {t ∈ Ici (1 : ℝ) | r0Real a₁ a₂ t = (q : ℝ)}).Countable :=
      Set.countable_iUnion fun q ↦ Set.Subsingleton.countable fun t₁ ht₁ t₂ ht₂ ↦
        (strictAntiOn_r0Real_Ici ha₁ ha).injOn ht₁.1 ht₂.1 (ht₁.2.trans ht₂.2.symm)
    refine hcnt.mono fun t ht ↦ ?_
    rcases ht.2 with ⟨q, hq⟩
    exact Set.mem_iUnion.mpr ⟨q, ht.1, hq.symm⟩
  have hc_edge : (edgeCaseSet a₁ a₂).Countable := by
    refine hc_real.mono fun _ ht ↦ ?_
    exact ⟨ht.1.le, ht.2.2⟩
  exact ⟨hc_enn, hc_real, hc_edge⟩

/-- Corollary 1, part (2) (`\label{r0cor}`, `paper.tex:L305`): $r_0$ is continuous on
$[1, \infty]$ (and `r0Real` is continuous on $[1, \infty)$). -/
theorem continuousOn_r0_Icc {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    ContinuousOn (r0 a₁ a₂) (Icc 1 ⊤) ∧ ContinuousOn (r0Real a₁ a₂) (Ici 1) := by
  have hanti := lemma_4_decrease ha₁ ha
  obtain ⟨himg, _⟩ := lemma_5_IVT ha₁ ha
  have hc_enn : ContinuousOn (r0 a₁ a₂) (Icc 1 ⊤) := by
    intro t₀ ht₀
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hlt_ends : r0 a₁ a₂ ⊤ < r0 a₁ a₂ 1 :=
      hanti ⟨le_rfl, le_top⟩ ⟨le_top, le_top⟩ (by simp)
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_gt1
    · let y_lo : ℝ := max (r0 a₁ a₂ ⊤) (r0 a₁ a₂ 1 - ε / 2)
      have hy_mem : y_lo ∈ r0 a₁ a₂ '' Icc 1 ⊤ := by
        rw [himg]
        exact ⟨le_max_left _ _, max_le hlt_ends.le (by linarith)⟩
      obtain ⟨t₂, ht₂, hrt₂⟩ := hy_mem
      have ht₂_gt1 : (1 : ℝ≥0∞) < t₂ := by
        rcases eq_or_lt_of_le ht₂.1 with rfl | hgt
        · exfalso
          have hlt_ylo : y_lo < r0 a₁ a₂ 1 := max_lt hlt_ends (by linarith)
          linarith
        · exact hgt
      have hnhds : Iio t₂ ∈ 𝓝[Icc 1 ⊤] (1 : ℝ≥0∞) :=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht₂_gt1)
      filter_upwards [self_mem_nhdsWithin, hnhds] with t ht_icc ht_lt
      have hle_1 : r0 a₁ a₂ t ≤ r0 a₁ a₂ 1 := hanti.antitoneOn ⟨le_rfl, le_top⟩ ht_icc ht_icc.1
      have hgt_t₂ : r0 a₁ a₂ t₂ < r0 a₁ a₂ t := hanti ht_icc ht₂ ht_lt
      have hge_eps : r0 a₁ a₂ 1 - ε / 2 ≤ y_lo := le_max_right _ _
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rcases eq_or_lt_of_le ht₀.2 with rfl | ht₀_lt_top
      · let y_hi : ℝ := min (r0 a₁ a₂ 1) (r0 a₁ a₂ ⊤ + ε / 2)
        have hy_mem : y_hi ∈ r0 a₁ a₂ '' Icc 1 ⊤ := by
          rw [himg]
          exact ⟨le_min hlt_ends.le (by linarith), min_le_left _ _⟩
        obtain ⟨t₁, ht₁, hrt₁⟩ := hy_mem
        have ht₁_lt_top : t₁ < (⊤ : ℝ≥0∞) := by
          rcases eq_or_lt_of_le ht₁.2 with rfl | hlt
          · exfalso
            have hgt_yhi : r0 a₁ a₂ ⊤ < y_hi := lt_min hlt_ends (by linarith)
            linarith
          · exact hlt
        have hnhds : Ioi t₁ ∈ 𝓝[Icc 1 ⊤] (⊤ : ℝ≥0∞) :=
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht₁_lt_top)
        filter_upwards [self_mem_nhdsWithin, hnhds] with t ht_icc ht_gt
        have hge_top : r0 a₁ a₂ ⊤ ≤ r0 a₁ a₂ t := hanti.antitoneOn ht_icc ⟨le_top, le_top⟩ ht_icc.2
        have hlt_t₁ : r0 a₁ a₂ t < r0 a₁ a₂ t₁ := hanti ht₁ ht_icc ht_gt
        have hle_eps : y_hi ≤ r0 a₁ a₂ ⊤ + ε / 2 := min_le_right _ _
        rw [Real.dist_eq]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · have hy₀_ioo : r0 a₁ a₂ t₀ ∈ Ioo (r0 a₁ a₂ ⊤) (r0 a₁ a₂ 1) :=
          ⟨hanti ht₀ ⟨le_top, le_top⟩ ht₀_lt_top, hanti ⟨le_rfl, le_top⟩ ht₀ ht₀_gt1⟩
        let y_hi : ℝ := min (r0 a₁ a₂ 1) (r0 a₁ a₂ t₀ + ε / 2)
        let y_lo : ℝ := max (r0 a₁ a₂ ⊤) (r0 a₁ a₂ t₀ - ε / 2)
        have hy_hi_mem : y_hi ∈ r0 a₁ a₂ '' Icc 1 ⊤ := by
          rw [himg]
          exact ⟨le_min hlt_ends.le (by linarith [hy₀_ioo.1]), min_le_left _ _⟩
        have hy_lo_mem : y_lo ∈ r0 a₁ a₂ '' Icc 1 ⊤ := by
          rw [himg]
          exact ⟨le_max_left _ _, max_le hlt_ends.le (by linarith [hy₀_ioo.2])⟩
        obtain ⟨t₁, ht₁, hrt₁⟩ := hy_hi_mem
        obtain ⟨t₂, ht₂, hrt₂⟩ := hy_lo_mem
        have ht₁_lt_t₀ : t₁ < t₀ := by
          by_contra! hge
          have hle_r := hanti.antitoneOn ht₀ ht₁ hge
          have hgt_yhi : r0 a₁ a₂ t₀ < y_hi := lt_min hy₀_ioo.2 (by linarith)
          linarith
        have ht₀_lt_t₂ : t₀ < t₂ := by
          by_contra! hle
          have hge_r := hanti.antitoneOn ht₂ ht₀ hle
          have hlt_ylo : y_lo < r0 a₁ a₂ t₀ := max_lt hy₀_ioo.1 (by linarith)
          linarith
        have hnhds : Ioo t₁ t₂ ∈ 𝓝[Icc 1 ⊤] t₀ :=
          nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨ht₁_lt_t₀, ht₀_lt_t₂⟩)
        filter_upwards [self_mem_nhdsWithin, hnhds] with t ht_icc ht_ioo
        have hlt_hi : r0 a₁ a₂ t < r0 a₁ a₂ t₁ := hanti ht₁ ht_icc ht_ioo.1
        have hgt_lo : r0 a₁ a₂ t₂ < r0 a₁ a₂ t := hanti ht_icc ht₂ ht_ioo.2
        have h1 : y_hi ≤ r0 a₁ a₂ t₀ + ε / 2 := min_le_right _ _
        have h2 : r0 a₁ a₂ t₀ - ε / 2 ≤ y_lo := le_max_right _ _
        rw [Real.dist_eq]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hc_real : ContinuousOn (r0Real a₁ a₂) (Ici 1) := by
    refine hc_enn.comp ENNReal.continuous_ofReal.continuousOn fun t ht ↦ ⟨?_, le_top⟩
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht
  exact ⟨hc_enn, hc_real⟩

/-- Corollary 1, part (3) (`\label{r0cor}`, `paper.tex:L306`): $r_0^{-1}(\mathbb{Q})$ is dense in
every ray $(a, \infty)$ with $a \ge 1$ (in particular $a > 1$). -/
theorem dense_r0RatPreimage_ray {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {a : ℝ} (ha_ge1 : 1 ≤ a) :
    Ioi a ⊆ closure (r0RatPreimage a₁ a₂ ∩ Ioi a) := by
  intro t₀ ht₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ht₀_gt_a : a < t₀ := mem_Ioi.mp ht₀
  let s₁ : ℝ := max ((a + t₀) / 2) (t₀ - ε / 2)
  let s₂ : ℝ := t₀ + ε / 2
  have hs₁_gt_a : a < s₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs₁_lt_t₀ : s₁ < t₀ := max_lt (by linarith) (by linarith)
  have ht₀_lt_s₂ : t₀ < s₂ := by
    dsimp [s₂]
    linarith
  have hs₁_gt1 : 1 < s₁ := lt_of_le_of_lt ha_ge1 hs₁_gt_a
  have hs₂_gt1 : 1 < s₂ := lt_trans hs₁_gt1 (lt_trans hs₁_lt_t₀ ht₀_lt_s₂)
  have hanti := strictAntiOn_r0Real_Ici ha₁ ha
  have hr_lt : r0Real a₁ a₂ s₂ < r0Real a₁ a₂ s₁ :=
    hanti hs₁_gt1.le hs₂_gt1.le (lt_trans hs₁_lt_t₀ ht₀_lt_s₂)
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hr_lt
  have hs₂_img : r0Real a₁ a₂ s₂ ∈ Ioo (((a₂ : ℝ) - a₁) / (a₂ : ℝ)) 1 := by
    rw [← image_r0Real_Ioi ha₁ ha]
    exact ⟨s₂, hs₂_gt1, rfl⟩
  have hs₁_img : r0Real a₁ a₂ s₁ ∈ Ioo (((a₂ : ℝ) - a₁) / (a₂ : ℝ)) 1 := by
    rw [← image_r0Real_Ioi ha₁ ha]
    exact ⟨s₁, hs₁_gt1, rfl⟩
  have hq_mem : (q : ℝ) ∈ r0Real a₁ a₂ '' Ioi 1 := by
    rw [image_r0Real_Ioi ha₁ ha]
    exact ⟨lt_trans hs₂_img.1 hq_gt, lt_trans hq_lt hs₁_img.2⟩
  obtain ⟨t, ht_gt1, hrt⟩ := hq_mem
  have hs₁_lt_t : s₁ < t := by
    by_contra! hle
    have hge_r := hanti.antitoneOn ht_gt1.le hs₁_gt1.le hle
    linarith
  have ht_lt_s₂ : t < s₂ := by
    by_contra! hge
    have hle_r := hanti.antitoneOn hs₂_gt1.le ht_gt1.le hge
    linarith
  refine ⟨t, ⟨⟨ht_gt1.le, ⟨q, hrt.symm⟩⟩, lt_trans hs₁_gt_a hs₁_lt_t⟩, ?_⟩
  rw [Real.dist_eq]
  have hs₁_ge : t₀ - ε / 2 ≤ s₁ := le_max_right _ _
  exact abs_lt.mpr ⟨by linarith [show s₂ = t₀ + ε / 2 from rfl],
    by linarith [show s₂ = t₀ + ε / 2 from rfl]⟩

/-- Combined **Corollary 1** (`\label{r0cor}`, `paper.tex:L301-L308`):
(1) $r_0^{-1}(\mathbb{Q})$ and $\mathcal{T}$ are countable;
(2) $r_0$ is continuous on $[1, \infty]$;
(3) $r_0^{-1}(\mathbb{Q})$ is dense in every ray $(a, \infty)$ with $a > 1$. -/
theorem corollary_1_r0cor {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    ((r0ENNRealRatPreimage a₁ a₂).Countable ∧
      (r0RatPreimage a₁ a₂).Countable ∧
      (edgeCaseSet a₁ a₂).Countable) ∧
      (ContinuousOn (r0 a₁ a₂) (Icc 1 ⊤) ∧ ContinuousOn (r0Real a₁ a₂) (Ici 1)) ∧
      (∀ a : ℝ, 1 < a → Ioi a ⊆ closure (r0RatPreimage a₁ a₂ ∩ Ioi a)) :=
  ⟨countable_r0RatPreimage_and_edgeCaseSet ha₁ ha,
    continuousOn_r0_Icc ha₁ ha,
    fun _ ha_gt1 ↦ dense_r0RatPreimage_ray ha₁ ha ha_gt1.le⟩

/-! ### 3. Lemma 6 (`\label{limlemma}`), Corollary 2 (`\label{limcor}`), and Proposition 4
(`\label{bigTprop}`) -/

/-- **Lemma 6** (`\label{limlemma}`, `paper.tex:L386-L388`): if $0 < r < \frac{a_2}{a_1 + a_2}$,
then $\lim_{t \to \infty} \mu_t'(r) = -\frac{1}{a_1}$. -/
theorem lemma_6_limlemma {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) ((a₂ : ℝ) / ((a₁ : ℝ) + a₂))) :
    Tendsto (fun t : ℝ ↦ deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r) atTop (𝓝 (-1 / (a₁ : ℝ))) := by
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
  have hr_lt1 : r < 1 := by
    refine lt_trans hr.2 ?_
    rw [div_lt_one (by positivity)]
    linarith
  have hr_icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr_lt1.le⟩
  let u : ℝ := (1 - r) / (a₁ : ℝ)
  let v : ℝ := r / (a₂ : ℝ)
  have hu_pos : 0 < u := div_pos (by linarith) ha₁_pos
  have hv_pos : 0 < v := div_pos hr.1 ha₂_pos
  have hv_lt_u : v < u := by
    dsimp [u, v]
    rw [div_lt_div_iff₀ ha₂_pos ha₁_pos]
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (a₁ : ℝ) + a₂)).mp hr.2
    linarith
  let Q : ℝ := v / u
  have hQ_pos : 0 < Q := div_pos hv_pos hu_pos
  have hQ_lt1 : Q < 1 := (div_lt_one hu_pos).mpr hv_lt_u
  have heq_ev : (fun t : ℝ ↦ deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r) =ᶠ[atTop]
      fun t : ℝ ↦ muAt a₁ a₂ (ENNReal.ofReal t) r * (1 / u) *
        ((-1 / (a₁ : ℝ) + (1 / (a₂ : ℝ)) * Q ^ (t - 1)) / (1 + Q ^ t)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [deriv_muAt_of_mem_Icc ha₁ ha₂ ht hr_icc]
    have hmu_pow : muAt a₁ a₂ (ENNReal.ofReal t) r ^ t = u ^ t + v ^ t := by
      rw [muAt_ofReal_eq (a₁ := a₁) (a₂ := a₂) ht0 hr_icc]
      change ((u ^ t + v ^ t) ^ (1 / t)) ^ t = u ^ t + v ^ t
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ht0.ne', Real.rpow_one]
    have hmu_pos : 0 < muAt a₁ a₂ (ENNReal.ofReal t) r := by
      rw [muAt_ofReal_eq (a₁ := a₁) (a₂ := a₂) ht0 hr_icc]
      exact Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hu_pos t)
        (Real.rpow_pos_of_pos hv_pos t)) _
    have hmu_1t : muAt a₁ a₂ (ENNReal.ofReal t) r ^ (1 - t) =
        muAt a₁ a₂ (ENNReal.ofReal t) r / (u ^ t + v ^ t) := by
      have h1 : 1 - t = 1 + (-t) := by ring
      rw [h1, Real.rpow_add hmu_pos, Real.rpow_one, Real.rpow_neg hmu_pos.le, hmu_pow,
        div_eq_mul_inv]
    have hv_eq : v = u * Q := by
      dsimp [Q]
      field_simp [hu_pos.ne']
    have hvt : v ^ t = u ^ t * Q ^ t := by
      rw [hv_eq, Real.mul_rpow hu_pos.le hQ_pos.le]
    have hvt1 : v ^ (t - 1) = u ^ (t - 1) * Q ^ (t - 1) := by
      rw [hv_eq, Real.mul_rpow hu_pos.le hQ_pos.le]
    have hut_split : u ^ t = u * u ^ (t - 1) := by
      have h1 : t = 1 + (t - 1) := by ring
      nth_rw 1 [h1]
      rw [Real.rpow_add hu_pos, Real.rpow_one]
    change muAt a₁ a₂ (ENNReal.ofReal t) r ^ (1 - t) *
        (-(1 / (a₁ : ℝ)) * u ^ (t - 1) + (1 / (a₂ : ℝ)) * v ^ (t - 1)) = _
    rw [hmu_1t, hvt, hvt1, hut_split]
    have hut1_ne : u ^ (t - 1) ≠ 0 := (Real.rpow_pos_of_pos hu_pos (t - 1)).ne'
    have h1Qt_ne : 1 + Q ^ t ≠ 0 := by positivity
    field_simp [hu_pos.ne', hut1_ne, h1Qt_ne, ha₁_pos.ne', ha₂_pos.ne']
  refine Tendsto.congr' heq_ev.symm ?_
  have hQ_lim : Tendsto (fun t : ℝ ↦ Q ^ t) atTop (𝓝 0) :=
    tendsto_rpow_atTop_of_base_lt_one Q (by linarith) hQ_lt1
  have hQ1_lim : Tendsto (fun t : ℝ ↦ Q ^ (t - 1)) atTop (𝓝 0) :=
    hQ_lim.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hmu_lim : Tendsto (fun t : ℝ ↦ muAt a₁ a₂ (ENNReal.ofReal t) r) atTop (𝓝 u) := by
    have h1 := tendsto_mu_ofReal_atTop (a₁ := a₁) (a₂ := a₂) hr_icc
    have htop : muAt a₁ a₂ ⊤ r = u := by
      rw [muAt_top_eq_max hr_icc]
      exact max_eq_left hv_lt_u.le
    rwa [htop] at h1
  have hnum_lim : Tendsto (fun t : ℝ ↦ -1 / (a₁ : ℝ) + (1 / (a₂ : ℝ)) * Q ^ (t - 1))
      atTop (𝓝 (-1 / (a₁ : ℝ) + (1 / (a₂ : ℝ)) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hQ1_lim)
  have hden_lim : Tendsto (fun t : ℝ ↦ 1 + Q ^ t) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hQ_lim
  have hcomb := (hmu_lim.mul_const (1 / u)).mul (Tendsto.div hnum_lim hden_lim (by norm_num))
  have htarget : u * (1 / u) * ((-1 / (a₁ : ℝ) + 1 / (a₂ : ℝ) * 0) / (1 + 0)) = -1 / (a₁ : ℝ) := by
    field_simp [hu_pos.ne', ha₁_pos.ne', ha₂_pos.ne']
    ring
  rwa [htarget] at hcomb

/-- **Corollary 2** (`\label{limcor}`, `paper.tex:L402-L404`): for all
$r \in (0, \frac{a_2}{a_1 + a_2})$, there exists $T$ such that if $t \ge T$, then
$\mu_t'(r) < -\frac{1}{a_2}$. -/
theorem corollary_2_limcor {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) ((a₂ : ℝ) / ((a₁ : ℝ) + a₂))) :
    ∃ T : ℝ, 1 < T ∧ ∀ t ≥ T, deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r < -1 / (a₂ : ℝ) := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have hlt : -1 / (a₁ : ℝ) < -1 / (a₂ : ℝ) := by
    have hinv : (a₂ : ℝ)⁻¹ < (a₁ : ℝ)⁻¹ := inv_strictAnti₀ ha₁_pos (Nat.cast_lt.mpr ha)
    linarith [show -1 / (a₁ : ℝ) = -(a₁ : ℝ)⁻¹ by ring,
      show -1 / (a₂ : ℝ) = -(a₂ : ℝ)⁻¹ by ring]
  have hev := (lemma_6_limlemma ha₁ ha hr).eventually (gt_mem_nhds hlt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨B, hB⟩ := hev
  exact ⟨max 2 B, lt_of_lt_of_le one_lt_two (le_max_left 2 B),
    fun t ht ↦ hB t (le_trans (le_max_right 2 B) ht)⟩

/-- **Proposition 4** (`\label{bigTprop}`, `paper.tex:L412-L414`, repaired with derivative prime):
there exists $T > 1$ such that for all $t \in (T, \infty)$, $|\mu_t'(r_0(t))| > \frac{1}{a_2}$, and
thus $\mathcal{T}$ is dense in $(T, \infty)$. -/
theorem proposition_4_bigTprop {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    ∃ T : ℝ, 1 < T ∧
      (∀ t > T, 1 / (a₂ : ℝ) < |slopeParam a₁ a₂ t|) ∧
      Ioi T ⊆ closure (edgeCaseSet a₁ a₂ ∩ Ioi T) := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  -- Follow the paper's proof (`paper.tex:L416-L422`): r₀(∞) < a₂ / (a₁ + a₂)
  have hr_inf_lt : ((a₂ : ℝ) - a₁) / (a₂ : ℝ) < (a₂ : ℝ) / ((a₁ : ℝ) + a₂) := by
    rw [div_lt_div_iff₀ ha₂_pos (by positivity)]
    nlinarith
  let r_mid : ℝ := (((a₂ : ℝ) - a₁) / (a₂ : ℝ) + (a₂ : ℝ) / ((a₁ : ℝ) + a₂)) / 2
  have hr_mid_img : r_mid ∈ r0Real a₁ a₂ '' Ioi 1 := by
    rw [image_r0Real_Ioi ha₁ ha]
    refine ⟨?_, ?_⟩
    · dsimp [r_mid]
      linarith
    · have hlt1 : (a₂ : ℝ) / ((a₁ : ℝ) + a₂) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      dsimp [r_mid]
      linarith
  obtain ⟨T₁, hT₁_gt1, hrT₁⟩ := hr_mid_img
  have hrT₁_ioo : r0Real a₁ a₂ T₁ ∈ Ioo (0 : ℝ) ((a₂ : ℝ) / ((a₁ : ℝ) + a₂)) := by
    refine ⟨(r0Real_mem_Ioo ha₁ ha hT₁_gt1).1.1, ?_⟩
    rw [hrT₁]
    dsimp [r_mid]
    linarith
  obtain ⟨T₂, hT₂_gt1, hT₂_deriv⟩ := corollary_2_limcor ha₁ ha hrT₁_ioo
  let T : ℝ := max T₁ T₂
  have hT_gt1 : 1 < T := lt_of_lt_of_le hT₁_gt1 (le_max_left T₁ T₂)
  have hP_gt : ∀ t > T, 1 / (a₂ : ℝ) < |slopeParam a₁ a₂ t| := by
    intro t ht
    have ht_gt_T₁ : T₁ < t := lt_of_le_of_lt (le_max_left T₁ T₂) ht
    have ht_gt_T₂ : T₂ < t := lt_of_le_of_lt (le_max_right T₁ T₂) ht
    have ht_gt1 : 1 < t := lt_trans hT_gt1 ht
    have hr_lt : r0Real a₁ a₂ t < r0Real a₁ a₂ T₁ :=
      strictAntiOn_r0Real_Ici ha₁ ha hT₁_gt1.le ht_gt1.le ht_gt_T₁
    obtain ⟨hr₀_rm, _⟩ := r0Real_mem_Ioo ha₁ ha ht_gt1
    obtain ⟨hrm_ioo, _, _, _⟩ := rMin_spec ha₁ ha ht_gt1
    obtain ⟨hrT₁_rm, _⟩ := r0Real_mem_Ioo ha₁ ha hT₁_gt1
    obtain ⟨hrm₁_ioo, _, _, _⟩ := rMin_spec ha₁ ha hT₁_gt1
    have hderiv_lt :
        slopeParam a₁ a₂ t < deriv (muAt a₁ a₂ (ENNReal.ofReal t)) (r0Real a₁ a₂ T₁) :=
      strictMonoOn_deriv_muAt_Icc ha₁ ha ht_gt1
        ⟨hr₀_rm.1.le, le_trans hr₀_rm.2.le hrm_ioo.2.le⟩
        ⟨hrT₁_rm.1.le, le_trans hrT₁_rm.2.le hrm₁_ioo.2.le⟩ hr_lt
    have hlt_a₂ : deriv (muAt a₁ a₂ (ENNReal.ofReal t)) (r0Real a₁ a₂ T₁) < -1 / (a₂ : ℝ) :=
      hT₂_deriv t ht_gt_T₂.le
    have hneg : slopeParam a₁ a₂ t < 0 := by
      have h1 : -1 / (a₂ : ℝ) < 0 := by
        rw [neg_div]
        linarith [div_pos one_pos ha₂_pos]
      linarith
    rw [abs_of_neg hneg]
    linarith [show -(-1 / (a₂ : ℝ)) = 1 / (a₂ : ℝ) by ring]
  refine ⟨T, hT_gt1, hP_gt, ?_⟩
  have hdense := dense_r0RatPreimage_ray ha₁ ha hT_gt1.le
  refine hdense.trans (closure_mono ?_)
  rintro t ⟨ht_rat, ht_gt⟩
  exact ⟨⟨lt_trans hT_gt1 ht_gt, hP_gt t ht_gt, ht_rat.2⟩, ht_gt⟩

end Papers.arxiv_2404_02310
