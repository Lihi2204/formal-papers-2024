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

public import Papers.arxiv_2404_02310.Density
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The Sparse Interval $[a_1, |a_1 a_2 P(t)|]$ (Section 5)

This module formalizes Section 5 of `arXiv:2404.02310v1`:

1. **Straddling-gap lattice `gapLattice`** (`paper.tex:L240, L457`):
   $\Lambda = \{\frac{\lambda_1 |P(t)|}{N} + \frac{\lambda_2}{a_2} : \lambda_1, \lambda_2 \in
   \mathbb{N}\}$.
2. **Quantitative gap-isolation theorem (`disjoint_tDeltaSetAt_Ioo_of_quad_bound`)**
   (`paper.tex:L242-L267, L457`): for every $x \in \langle a_1, a_2 \rangle$ with
   $K (a_1 a_2)^2 / x < \varepsilon$, $\Delta_t(x) \cap (d - \varepsilon, d + \varepsilon) =
   \emptyset$.
3. **Proposition 3 (`\label{edgecase}`, `paper.tex:L235-L237`)**: if $r_0(t)$ is rational and
   $|a_1 a_2 P(t)| > a_1$, then $t$ is perspicacious (`proposition_3_edgecase`), yielding
   $\mathcal{T} \subseteq \mathcal{P}$ (`edgeCaseSet_subset_perspicaciousSet`).

## Source correspondence

- Proposition 3 (`\label{edgecase}`, `paper.tex:L235-L237`): `proposition_3_edgecase`,
  `disjoint_tDeltaSetAt_Ioo_of_quad_bound`, `notMem_closure_tDeltaSet_of_notMem_gapLattice`,
  `edgeCaseSet_subset_perspicaciousSet`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02310

open scoped ENNReal NNReal
open Filter Set Topology


/-- The discrete straddling-gap lattice
$\Lambda = \{\frac{\lambda_1 |P(t)|}{N} + \frac{\lambda_2}{a_2} : \lambda_1, \lambda_2 \in
\mathbb{N}\}$ from the proof of Proposition 3 (`paper.tex:L240, L457`). -/
noncomputable def gapLattice (a₁ a₂ N : ℕ) (t : ℝ) : Set ℝ :=
  {z : ℝ | ∃ j₁ j₂ : ℕ,
    z = (j₁ : ℝ) * |slopeParam a₁ a₂ t| / (N : ℝ) + (j₂ : ℝ) / (a₂ : ℝ)}

private lemma exists_crossing_nat (K : ℕ) (f : ℕ → ℝ) {l₁ : ℝ}
    (h0 : f 0 ≤ l₁) (hK : l₁ < f K) :
    ∃ j < K, f j ≤ l₁ ∧ l₁ < f (j + 1) := by
  induction K with
  | zero => linarith
  | succ k ih =>
    by_cases hk : l₁ < f k
    · obtain ⟨j, hj, hle, hgt⟩ := ih hk
      exact ⟨j, Nat.lt_succ_of_lt hj, hle, hgt⟩
    · exact ⟨k, Nat.lt_succ_self k, not_lt.mp hk, hK⟩

private lemma global_min_muAt {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ} (ht : 1 < t) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    muAt a₁ a₂ (ENNReal.ofReal t) (rMin a₁ a₂ t) ≤ muAt a₁ a₂ (ENNReal.ofReal t) r := by
  obtain ⟨hrm_ioo, _, hanti, hmono⟩ := rMin_spec ha₁ ha ht
  by_cases hle : r ≤ rMin a₁ a₂ t
  · exact hanti.antitoneOn ⟨hr.1, hle⟩ ⟨hrm_ioo.1.le, le_rfl⟩ hle
  · push Not at hle
    exact hmono.monotoneOn ⟨le_rfl, hrm_ioo.2.le⟩ ⟨hle.le, hr.2⟩ hle.le

private lemma muAt_sub_le_div_a₂_of_ge_rMin {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ} (ht : 1 < t) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Icc (rMin a₁ a₂ t) 1) (hr₂ : r₂ ∈ Icc (rMin a₁ a₂ t) 1) (hle : r₁ ≤ r₂) :
    muAt a₁ a₂ (ENNReal.ofReal t) r₂ - muAt a₁ a₂ (ENNReal.ofReal t) r₁ ≤
      (r₂ - r₁) / (a₂ : ℝ) := by
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · obtain ⟨hrm_ioo, _, _, _⟩ := rMin_spec ha₁ ha ht
    have hsub : Icc r₁ r₂ ⊆ Icc (0 : ℝ) 1 :=
      fun z hz ↦ ⟨le_trans hrm_ioo.1.le (le_trans hr₁.1 hz.1), le_trans hz.2 hr₂.2⟩
    have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ht.le
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (muAt a₁ a₂ (ENNReal.ofReal t)) (deriv (muAt a₁ a₂ (ENNReal.ofReal t))) hlt
      ((continuous_muAt ht_enn).continuousOn.mono hsub)
      (fun z hz ↦ (hasDerivAt_muAt_of_mem_Icc ha₁ ha₂ ht
        (hsub (Ioo_subset_Icc_self hz))).congr_deriv
          (deriv_muAt_of_mem_Icc ha₁ ha₂ ht (hsub (Ioo_subset_Icc_self hz))).symm)
    have hξ_icc : ξ ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self hξ)
    have hderiv_le : deriv (muAt a₁ a₂ (ENNReal.ofReal t)) ξ ≤ 1 / (a₂ : ℝ) := by
      rw [← deriv_muAt_one ha₁ ha₂ ht]
      exact (strictMonoOn_deriv_muAt_Icc ha₁ ha ht).monotoneOn hξ_icc ⟨zero_le_one, le_rfl⟩
        (le_trans hξ.2.le hr₂.2)
    have hpos : 0 < r₂ - r₁ := sub_pos.mpr hlt
    have hdiff : muAt a₁ a₂ (ENNReal.ofReal t) r₂ - muAt a₁ a₂ (ENNReal.ofReal t) r₁ =
        deriv (muAt a₁ a₂ (ENNReal.ofReal t)) ξ * (r₂ - r₁) :=
      ((eq_div_iff hpos.ne').mp hslope).symm
    rw [hdiff]
    calc
      deriv (muAt a₁ a₂ (ENNReal.ofReal t)) ξ * (r₂ - r₁) ≤
          (1 / (a₂ : ℝ)) * (r₂ - r₁) :=
        mul_le_mul_of_nonneg_right hderiv_le hpos.le
      _ = (r₂ - r₁) / (a₂ : ℝ) := by ring

private lemma pair_ratio_spec {a₁ a₂ x m n : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hx : 0 < x) {t : ℝ} (ht : 1 < t) (hp : m * a₁ + n * a₂ = x) :
    (n : ℝ) * (a₂ : ℝ) / (x : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      pairLpNorm (ENNReal.ofReal t) (m : ℝ) (n : ℝ) =
        (x : ℝ) * muAt a₁ a₂ (ENNReal.ofReal t) ((n : ℝ) * (a₂ : ℝ) / (x : ℝ)) := by
  have hx_r : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  have hp_r : (m : ℝ) * (a₁ : ℝ) + (n : ℝ) * (a₂ : ℝ) = (x : ℝ) := by exact_mod_cast hp
  refine ⟨⟨by positivity, ?_⟩, pairLpNorm_eq_mul_muAt ha₁ ha₂ ht_enn hx_r hp_r⟩
  rw [div_le_one hx_r]
  exact le_trans (le_add_of_nonneg_left (by positivity)) hp_r.le

private lemma quad_mul_lt_eps {a₁ a₂ x : ℕ} {K ε u : ℝ} (hx_r : (0 : ℝ) < x)
    (hstep : |u| ≤ K * ((a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)) ^ 2)
    (hx_large : K * ((a₁ : ℝ) * (a₂ : ℝ)) ^ 2 / (x : ℝ) < ε) :
    (x : ℝ) * |u| < ε := by
  calc
    (x : ℝ) * |u| ≤ (x : ℝ) * (K * ((a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hstep hx_r.le
    _ = K * ((a₁ : ℝ) * (a₂ : ℝ)) ^ 2 / (x : ℝ) := by field_simp [hx_r.ne']
    _ < ε := hx_large

private lemma false_of_gap_near_lattice {d ε gap z_lat : ℝ} (hε_pos : 0 < ε)
    (hgap_ioo : gap ∈ Ioo (d - ε) (d + ε)) (h4eps : 4 * ε ≤ |d - z_lat|)
    (hsum_approx : |gap - z_lat| < 2 * ε) : False := by
  have hgap_near : |d - gap| < ε :=
    abs_lt.mpr ⟨by linarith [hgap_ioo.2], by linarith [hgap_ioo.1]⟩
  linarith [abs_sub_le d gap z_lat]

private lemma disjoint_subcase_low {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) {t : ℝ} (ht : 1 < t) {K : ℝ} (hK_pos : 0 < K)
    (hquad : ∀ r₁ ∈ Icc (0 : ℝ) 1, ∀ r₂ ∈ Icc (0 : ℝ) 1,
      |muAt a₁ a₂ (ENNReal.ofReal t) r₁ +
          (r₂ - r₁) * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r₁ -
          muAt a₁ a₂ (ENNReal.ofReal t) r₂| ≤ K * (r₂ - r₁) ^ 2)
    {d ε : ℝ} (hε_pos : 0 < ε) (hd_low : 4 * ε ≤ d - (a₁ : ℝ))
    {x : ℕ} (hx_pos : 0 < x)
    (hx_large : K * ((a₁ : ℝ) * (a₂ : ℝ)) ^ 2 / (x : ℝ) < ε)
    {m₁ n₁ m₂ n₂ : ℕ} (hp₁ : m₁ * a₁ + n₁ * a₂ = x)
    (hcons : ∀ l ∈ pairLengthSet (ENNReal.ofReal t) a₁ a₂ x,
      l ≤ pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) ∨
        pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) ≤ l)
    (hgap_ioo : pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) -
      pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) ∈ Ioo (d - ε) (d + ε))
    (hcase_low : pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) ≤ (x : ℝ) / (a₂ : ℝ)) :
    False := by
  have ha₁_pos : 0 < a₁ := lt_trans zero_lt_one ha₁
  have ha₂_pos : 0 < a₂ := lt_trans ha₁_pos ha
  have ha₁_r : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁_pos
  have ha₂_r : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂_pos
  have hx_r : (0 : ℝ) < x := Nat.cast_pos.mpr hx_pos
  have hprod_r : (0 : ℝ) < (a₁ : ℝ) * (a₂ : ℝ) := mul_pos ha₁_r ha₂_r
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  let g := muAt a₁ a₂ (ENNReal.ofReal t)
  let rm : ℝ := rMin a₁ a₂ t
  obtain ⟨hrm_ioo, hrm_deriv, _, _⟩ := rMin_spec ha₁_pos ha ht
  let r₁ : ℝ := (n₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)
  obtain ⟨hr₁_icc, hl₁_eq⟩ := pair_ratio_spec ha₁_pos ha₂_pos hx_pos ht hp₁
  by_cases htriv : False
  · exact htriv
  · -- Subcase A: both l₁ < l₂ ≤ x / a₂; consecutive gap is < d - ε
    have hfin_Z := finite_pairFactorizations ha₁_pos ha₂_pos x
    have hne_Z : (pairFactorizations a₁ a₂ x).Nonempty := ⟨(m₁, n₁), hp₁⟩
    let Zfin := hfin_Z.toFinset
    have hZfin_ne : Zfin.Nonempty := by
      rw [Set.Finite.toFinset_nonempty]
      exact hne_Z
    obtain ⟨p_max, hp_max_mem, hp_max_ge⟩ :=
      Zfin.exists_max_image Prod.snd hZfin_ne
    have hp_max_Z : p_max ∈ pairFactorizations a₁ a₂ x := (hfin_Z.mem_toFinset).mp hp_max_mem
    rw [mem_pairFactorizations_iff] at hp_max_Z
    have hm_max_lt : p_max.1 < a₂ := by
      by_contra! hge
      let p' : ℕ × ℕ := (p_max.1 - a₂, p_max.2 + a₁)
      have hp'_Z : p' ∈ pairFactorizations a₁ a₂ x := by
        rw [mem_pairFactorizations_iff]
        dsimp [p']
        zify [hge]
        linarith [hp_max_Z]
      have hp'_le := hp_max_ge p' ((hfin_Z.mem_toFinset).mpr hp'_Z)
      dsimp [p'] at hp'_le
      omega
    let r_max : ℝ := (p_max.2 : ℝ) * (a₂ : ℝ) / (x : ℝ)
    have hp_max_r : (p_max.1 : ℝ) * (a₁ : ℝ) + (p_max.2 : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
      exact_mod_cast hp_max_Z
    have h1_sub_rmax : 1 - r_max < (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) := by
      have h1 : 1 - r_max = (p_max.1 : ℝ) * (a₁ : ℝ) / (x : ℝ) := by
        dsimp [r_max]
        field_simp [hx_r.ne']
        linarith
      rw [h1]
      refine div_lt_div_of_pos_right ?_ hx_r
      have hm_lt_r : (p_max.1 : ℝ) < (a₂ : ℝ) := Nat.cast_lt.mpr hm_max_lt
      simpa [mul_comm] using mul_lt_mul_of_pos_right hm_lt_r ha₁_r
    let Fset : Set (ℕ × ℕ) :=
      {p ∈ pairFactorizations a₁ a₂ x | rm ≤ (p.2 : ℝ) * (a₂ : ℝ) / (x : ℝ)}
    by_cases hF_ne : Fset.Nonempty
    · have hF_fin : Fset.Finite := hfin_Z.subset fun _ hp ↦ hp.1
      let Ffin := hF_fin.toFinset
      have hFfin_ne : Ffin.Nonempty := (Set.Finite.toFinset_nonempty hF_fin).mpr hF_ne
      obtain ⟨p_min, hp_min_mem, hp_min_le⟩ := Ffin.exists_min_image Prod.snd hFfin_ne
      have hp_min_F : p_min ∈ Fset := (hF_fin.mem_toFinset).mp hp_min_mem
      have hp_max_F : p_max ∈ Fset := by
        refine ⟨hp_max_Z, ?_⟩
        have hle_n : p_min.2 ≤ p_max.2 :=
          hp_max_ge p_min ((hfin_Z.mem_toFinset).mpr hp_min_F.1)
        have hle_r : (p_min.2 : ℝ) * (a₂ : ℝ) / (x : ℝ) ≤ r_max := by
          dsimp [r_max]
          gcongr
        exact le_trans hp_min_F.2 hle_r
      let r_min : ℝ := (p_min.2 : ℝ) * (a₂ : ℝ) / (x : ℝ)
      have hr_min_icc : r_min ∈ Icc (0 : ℝ) 1 := by
        have hp_min_r : (p_min.1 : ℝ) * (a₁ : ℝ) + (p_min.2 : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
          exact_mod_cast hp_min_F.1
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hx_r]
        exact le_trans (le_add_of_nonneg_left (by positivity)) hp_min_r.le
      have hr_min_gap : r_min - rm < (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) := by
        by_cases hn_lt : p_min.2 < a₁
        · have hr_lt : r_min < (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) := by
            dsimp [r_min]
            refine div_lt_div_of_pos_right ?_ hx_r
            have hlt_r : (p_min.2 : ℝ) < (a₁ : ℝ) := Nat.cast_lt.mpr hn_lt
            exact mul_lt_mul_of_pos_right hlt_r ha₂_r
          linarith [hrm_ioo.1]
        · push Not at hn_lt
          let p_prev : ℕ × ℕ := (p_min.1 + a₂, p_min.2 - a₁)
          have hp_prev_Z : p_prev ∈ pairFactorizations a₁ a₂ x := by
            rw [mem_pairFactorizations_iff]
            dsimp [p_prev]
            zify [hn_lt]
            have hZ : p_min.1 * a₁ + p_min.2 * a₂ = x := hp_min_F.1
            linarith
          have hp_prev_not_F : p_prev ∉ Fset := by
            intro hmem
            have hle := hp_min_le p_prev ((hF_fin.mem_toFinset).mpr hmem)
            dsimp [p_prev] at hle
            omega
          have hlt_rm : (p_prev.2 : ℝ) * (a₂ : ℝ) / (x : ℝ) < rm := by
            by_contra! hge
            exact hp_prev_not_F ⟨hp_prev_Z, hge⟩
          have heq_prev : (p_prev.2 : ℝ) * (a₂ : ℝ) / (x : ℝ) =
              r_min - (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) := by
            dsimp [p_prev, r_min]
            rw [Nat.cast_sub hn_lt]
            field_simp [hx_r.ne']
          linarith
      have hg_min_ub : (x : ℝ) * g r_min < (x : ℝ) * g rm + ε := by
        have hq : |g rm + (r_min - rm) * deriv g rm - g r_min| ≤ K * (r_min - rm) ^ 2 :=
          hquad rm (Ioo_subset_Icc_self hrm_ioo) r_min hr_min_icc
        have hrm_d : deriv g rm = 0 := hrm_deriv
        rw [hrm_d, mul_zero, add_zero] at hq
        have hge_min : g rm ≤ g r_min :=
          global_min_muAt ha₁_pos ha ht hr_min_icc
        have hdiff_le : g r_min - g rm ≤ K * (r_min - rm) ^ 2 := by
          have habs : |g rm - g r_min| = g r_min - g rm := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge_min)]
          linarith
        have hnonneg_gap : 0 ≤ r_min - rm := sub_nonneg.mpr hp_min_F.2
        have hsq_lt : (r_min - rm) ^ 2 < ((a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)) ^ 2 :=
          sq_lt_sq' (by linarith [div_pos hprod_r hx_r]) hr_min_gap
        have hmul_lt : (x : ℝ) * (g r_min - g rm) <
            K * ((a₁ : ℝ) * (a₂ : ℝ)) ^ 2 / (x : ℝ) := by
          calc
            (x : ℝ) * (g r_min - g rm) ≤ (x : ℝ) * (K * (r_min - rm) ^ 2) :=
              mul_le_mul_of_nonneg_left hdiff_le hx_r.le
            _ < (x : ℝ) * (K * ((a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)) ^ 2) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsq_lt hK_pos) hx_r
            _ = K * ((a₁ : ℝ) * (a₂ : ℝ)) ^ 2 / (x : ℝ) := by
              field_simp [hx_r.ne']
        linarith
      have hr_max_icc : r_max ∈ Icc rm 1 := by
        refine ⟨hp_max_F.2, ?_⟩
        dsimp [r_max]
        rw [div_le_one hx_r]
        exact le_trans (le_add_of_nonneg_left (by positivity)) hp_max_r.le
      have hg_max_lb : (x : ℝ) / (a₂ : ℝ) - (a₁ : ℝ) < (x : ℝ) * g r_max := by
        have hstep := muAt_sub_le_div_a₂_of_ge_rMin ha₁_pos ha ht hr_max_icc
          ⟨hrm_ioo.2.le, le_rfl⟩ hr_max_icc.2
        have hg1 : g 1 = 1 / (a₂ : ℝ) := (muprops_endpoints ha₁_pos ha ht_enn).2.1
        have h1_pos : 0 ≤ 1 - r_max := sub_nonneg.mpr hr_max_icc.2
        have hmul : (x : ℝ) * (g 1 - g r_max) < (a₁ : ℝ) := by
          calc
            (x : ℝ) * (g 1 - g r_max) ≤ (x : ℝ) * ((1 - r_max) / (a₂ : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep hx_r.le
            _ < (x : ℝ) * (((a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)) / (a₂ : ℝ)) := by
              refine mul_lt_mul_of_pos_left ?_ hx_r
              exact div_lt_div_of_pos_right h1_sub_rmax ha₂_r
            _ = (a₁ : ℝ) := by field_simp [hx_r.ne', ha₂_r.ne']
        have hx_g1 : (x : ℝ) * g 1 = (x : ℝ) / (a₂ : ℝ) := by
          rw [hg1]
          ring
        linarith
      -- Coprime difference between p_min and p_max
      have heq_int : (p_min.1 : ℤ) * a₁ + (p_min.2 : ℤ) * a₂ =
          (p_max.1 : ℤ) * a₁ + (p_max.2 : ℤ) * a₂ := by
        have h1 : p_min.1 * a₁ + p_min.2 * a₂ = x := hp_min_F.1
        exact_mod_cast h1.trans hp_max_Z.symm
      have hdvd_mul : (a₁ : ℤ) ∣ ((p_max.2 : ℤ) - (p_min.2 : ℤ)) * (a₂ : ℤ) :=
        ⟨(p_min.1 : ℤ) - (p_max.1 : ℤ), by linarith⟩
      obtain ⟨k_int, hk_int⟩ :=
        (Nat.Coprime.isCoprime hcop).dvd_of_dvd_mul_right hdvd_mul
      have hn_le_max : p_min.2 ≤ p_max.2 :=
        hp_max_ge p_min ((hfin_Z.mem_toFinset).mpr hp_min_F.1)
      have hk_nonneg : 0 ≤ k_int := by
        have h1 : (0 : ℤ) ≤ (p_max.2 : ℤ) - (p_min.2 : ℤ) := by omega
        rw [hk_int] at h1
        exact nonneg_of_mul_nonneg_right h1 (by omega)
      let Kstep : ℕ := k_int.toNat
      have hK_cast : (Kstep : ℤ) = k_int := Int.toNat_of_nonneg hk_nonneg
      have hn_step : p_min.2 + Kstep * a₁ = p_max.2 := by
        zify
        rw [hK_cast]
        linarith
      have hm_step : p_max.1 + Kstep * a₂ = p_min.1 := by
        have ha₁_ne : (a₁ : ℤ) ≠ 0 := by omega
        zify
        apply mul_right_cancel₀ ha₁_ne
        rw [hK_cast]
        have hring : ((p_max.1 : ℤ) + k_int * (a₂ : ℤ)) * (a₁ : ℤ) =
            (p_max.1 : ℤ) * (a₁ : ℤ) + ((a₁ : ℤ) * k_int) * (a₂ : ℤ) := by ring
        rw [hring, ← hk_int]
        linarith [heq_int]
      let chain : ℕ → ℕ × ℕ := fun j ↦ (p_min.1 - j * a₂, p_min.2 + j * a₁)
      have hchain_Z : ∀ j ≤ Kstep, chain j ∈ pairFactorizations a₁ a₂ x := by
        intro j hj
        rw [mem_pairFactorizations_iff]
        dsimp [chain]
        have hj_le : j * a₂ ≤ p_min.1 := by
          have hmul := Nat.mul_le_mul_right a₂ hj
          omega
        zify [hj_le]
        have hZ : p_min.1 * a₁ + p_min.2 * a₂ = x := hp_min_F.1
        linarith
      let fchain : ℕ → ℝ :=
        fun j ↦ pairLpNorm (ENNReal.ofReal t) ((chain j).1 : ℝ) ((chain j).2 : ℝ)
      have hf0 : fchain 0 = (x : ℝ) * g r_min := by
        have h0 : chain 0 = p_min := by simp [chain]
        dsimp [fchain]
        rw [h0]
        have hp_min_r : (p_min.1 : ℝ) * (a₁ : ℝ) + (p_min.2 : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
          exact_mod_cast hp_min_F.1
        exact pairLpNorm_eq_mul_muAt ha₁_pos ha₂_pos ht_enn hx_r hp_min_r
      have hfK : fchain Kstep = (x : ℝ) * g r_max := by
        have hK : chain Kstep = p_max := by
          ext
          · dsimp [chain]
            omega
          · dsimp [chain]
            omega
        dsimp [fchain]
        rw [hK]
        exact pairLpNorm_eq_mul_muAt ha₁_pos ha₂_pos ht_enn hx_r hp_max_r
      by_cases hl₂_le_f0 : pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) ≤ fchain 0
      · have hl₁_ge_min : (x : ℝ) * g rm ≤ pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) := by
          rw [hl₁_eq]
          exact mul_le_mul_of_nonneg_left (global_min_muAt ha₁_pos ha ht hr₁_icc) hx_r.le
        linarith [hgap_ioo.1, hd_low]
      · push Not at hl₂_le_f0
        have hf0_mem : fchain 0 ∈ pairLengthSet (ENNReal.ofReal t) a₁ a₂ x :=
          ⟨chain 0, hchain_Z 0 (Nat.zero_le Kstep), rfl⟩
        have hf0_le_l₁ : fchain 0 ≤ pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) := by
          rcases hcons (fchain 0) hf0_mem with hle | hge
          · exact hle
          · linarith
        by_cases hl₁_lt_fK : pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) < fchain Kstep
        · obtain ⟨j, hjK, hfj_le, hfj1_gt⟩ :=
            exists_crossing_nat Kstep fchain hf0_le_l₁ hl₁_lt_fK
          have hfj1_mem : fchain (j + 1) ∈ pairLengthSet (ENNReal.ofReal t) a₁ a₂ x :=
            ⟨chain (j + 1), hchain_Z (j + 1) (by omega), rfl⟩
          have hl₂_le_fj1 : pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) ≤ fchain (j + 1) := by
            rcases hcons (fchain (j + 1)) hfj1_mem with hle | hge
            · linarith
            · exact hge
          have hstep_le : fchain (j + 1) - fchain j ≤ (a₁ : ℝ) := by
            have hj_Z := hchain_Z j (by omega)
            have hj1_Z := hchain_Z (j + 1) (by omega)
            rw [mem_pairFactorizations_iff] at hj_Z hj1_Z
            have hj_r : ((chain j).1 : ℝ) * (a₁ : ℝ) + ((chain j).2 : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
              exact_mod_cast hj_Z
            have hj1_r : ((chain (j + 1)).1 : ℝ) * (a₁ : ℝ) +
                ((chain (j + 1)).2 : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
              exact_mod_cast hj1_Z
            let rj : ℝ := ((chain j).2 : ℝ) * (a₂ : ℝ) / (x : ℝ)
            let rj1 : ℝ := ((chain (j + 1)).2 : ℝ) * (a₂ : ℝ) / (x : ℝ)
            have hfj_eq : fchain j = (x : ℝ) * g rj :=
              pairLpNorm_eq_mul_muAt ha₁_pos ha₂_pos ht_enn hx_r hj_r
            have hfj1_eq : fchain (j + 1) = (x : ℝ) * g rj1 :=
              pairLpNorm_eq_mul_muAt ha₁_pos ha₂_pos ht_enn hx_r hj1_r
            have hrj_ge : rm ≤ rj := by
              have hle_n : p_min.2 ≤ (chain j).2 := by
                dsimp [chain]
                omega
              have hle_r : r_min ≤ rj := by
                dsimp [r_min, rj]
                gcongr
              exact le_trans hp_min_F.2 hle_r
            have hrj1_le1 : rj1 ≤ 1 := by
              dsimp [rj1]
              rw [div_le_one hx_r]
              exact le_trans (le_add_of_nonneg_left (by positivity)) hj1_r.le
            have hrj_le_rj1 : rj ≤ rj1 := by
              dsimp [rj, rj1, chain]
              gcongr
              omega
            have hmu_step := muAt_sub_le_div_a₂_of_ge_rMin ha₁_pos ha ht
              ⟨hrj_ge, le_trans hrj_le_rj1 hrj1_le1⟩ ⟨le_trans hrj_ge hrj_le_rj1, hrj1_le1⟩
              hrj_le_rj1
            have hr_diff : rj1 - rj = (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) := by
              dsimp [rj, rj1, chain]
              push_cast
              field_simp [hx_r.ne']
              ring
            rw [hfj_eq, hfj1_eq]
            calc
              (x : ℝ) * g rj1 - (x : ℝ) * g rj = (x : ℝ) * (g rj1 - g rj) := by ring
              _ ≤ (x : ℝ) * ((rj1 - rj) / (a₂ : ℝ)) :=
                mul_le_mul_of_nonneg_left hmu_step hx_r.le
              _ = (a₁ : ℝ) := by
                rw [hr_diff]
                field_simp [hx_r.ne', ha₂_r.ne']
          linarith [hgap_ioo.1, hd_low]
        · push Not at hl₁_lt_fK
          linarith [hfK, hg_max_lb, hcase_low, hgap_ioo.1, hd_low]
    · -- Fset is empty, so r_max < rm and 1 - rm < a₁ a₂ / x
      have hrmax_lt : r_max < rm := by
        by_contra! hge
        exact hF_ne ⟨p_max, ⟨hp_max_Z, hge⟩⟩
      have h1_sub_rm : 1 - rm < (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) := by linarith
      have hq : |g rm + (1 - rm) * deriv g rm - g 1| ≤ K * (1 - rm) ^ 2 :=
        hquad rm (Ioo_subset_Icc_self hrm_ioo) 1 ⟨zero_le_one, le_rfl⟩
      have hrm_d : deriv g rm = 0 := hrm_deriv
      have hg1 : g 1 = 1 / (a₂ : ℝ) := (muprops_endpoints ha₁_pos ha ht_enn).2.1
      rw [hrm_d, mul_zero, add_zero, hg1] at hq
      have hrm_le_g1 : g rm ≤ 1 / (a₂ : ℝ) := by
        rw [← hg1]
        exact global_min_muAt ha₁_pos ha ht ⟨zero_le_one, le_rfl⟩
      have hdiff_le : 1 / (a₂ : ℝ) - g rm ≤ K * (1 - rm) ^ 2 := by
        have habs : |g rm - 1 / (a₂ : ℝ)| = 1 / (a₂ : ℝ) - g rm := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrm_le_g1)]
        linarith
      have hrm_lt1 : rm < 1 := hrm_ioo.2
      have hsq_lt : (1 - rm) ^ 2 < ((a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)) ^ 2 :=
        sq_lt_sq' (by linarith [hrm_lt1, div_pos hprod_r hx_r]) h1_sub_rm
      have hwidth_lt : (x : ℝ) / (a₂ : ℝ) - (x : ℝ) * g rm < ε := by
        have h1 : (x : ℝ) / (a₂ : ℝ) - (x : ℝ) * g rm = (x : ℝ) * (1 / (a₂ : ℝ) - g rm) := by
          ring
        rw [h1]
        calc
          (x : ℝ) * (1 / (a₂ : ℝ) - g rm) ≤ (x : ℝ) * (K * (1 - rm) ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff_le hx_r.le
          _ < (x : ℝ) * (K * ((a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)) ^ 2) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsq_lt hK_pos) hx_r
          _ = K * ((a₁ : ℝ) * (a₂ : ℝ)) ^ 2 / (x : ℝ) := by field_simp [hx_r.ne']
          _ < ε := hx_large
      have hl₁_ge : (x : ℝ) * g rm ≤ pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) := by
        rw [hl₁_eq]
        exact mul_le_mul_of_nonneg_left (global_min_muAt ha₁_pos ha ht hr₁_icc) hx_r.le
      linarith [hcase_low, hgap_ioo.1, hd_low]

private lemma disjoint_subcase_high {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) {t : ℝ} (ht : 1 < t)
    {d ε : ℝ} (hε_pos : 0 < ε)
    (hd_high : 4 * ε ≤ |(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| - d)
    {x : ℕ} (hx_pos : 0 < x)
    {m₁ n₁ m₂ n₂ : ℕ} (hp₁ : m₁ * a₁ + n₁ * a₂ = x) (hp₂ : m₂ * a₁ + n₂ * a₂ = x)
    (hlt : pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) <
      pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ))
    (hgap_ioo : pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) -
      pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) ∈ Ioo (d - ε) (d + ε))
    (hcase_high : (x : ℝ) / (a₂ : ℝ) < pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ)) :
    False := by
  have ha₁_pos : 0 < a₁ := lt_trans zero_lt_one ha₁
  have ha₂_pos : 0 < a₂ := lt_trans ha₁_pos ha
  have ha₂_r : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂_pos
  have hx_r : (0 : ℝ) < x := Nat.cast_pos.mpr hx_pos
  have hprod_r : (0 : ℝ) < (a₁ : ℝ) * (a₂ : ℝ) := mul_pos (Nat.cast_pos.mpr ha₁_pos) ha₂_r
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  let g := muAt a₁ a₂ (ENNReal.ofReal t)
  let g' := deriv g
  let r₀ : ℝ := r0Real a₁ a₂ t
  let rm : ℝ := rMin a₁ a₂ t
  let P : ℝ := slopeParam a₁ a₂ t
  obtain ⟨hrm_ioo, _, hanti_rm, hmono_rm⟩ := rMin_spec ha₁_pos ha ht
  obtain ⟨hr₀_rm, hr₀_val⟩ := r0Real_mem_Ioo ha₁_pos ha ht
  have hP_abs : |P| = -P := abs_of_neg (slopeParam_bounds ha₁_pos ha ht).2
  have hprod_P_abs : |(a₁ : ℝ) * (a₂ : ℝ) * P| = (a₁ : ℝ) * (a₂ : ℝ) * |P| := by
    rw [abs_mul, abs_of_pos hprod_r]
  let r₁ : ℝ := (n₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)
  let r₂ : ℝ := (n₂ : ℝ) * (a₂ : ℝ) / (x : ℝ)
  obtain ⟨hr₁_icc, hl₁_eq⟩ := pair_ratio_spec ha₁_pos ha₂_pos hx_pos ht hp₁
  obtain ⟨hr₂_icc, hl₂_eq⟩ := pair_ratio_spec ha₁_pos ha₂_pos hx_pos ht hp₂
  by_cases htriv1 : False
  · exact htriv1
  · by_cases htriv2 : True
    · -- Subcase B: both x / a₂ < l₁ < l₂; consecutive gap is > |a₁ a₂ P(t)| > d + ε
      have hg_r₁_gt : 1 / (a₂ : ℝ) < g r₁ := by
        have hx_div : (x : ℝ) * (1 / (a₂ : ℝ)) = (x : ℝ) / (a₂ : ℝ) := by ring
        have h1 : (x : ℝ) * (1 / (a₂ : ℝ)) < (x : ℝ) * g r₁ := by
          linarith [hl₁_eq, hcase_high, hx_div]
        exact lt_of_mul_lt_mul_left h1 hx_r.le
      have hg_r₂_gt : 1 / (a₂ : ℝ) < g r₂ := by
        have h1 : (x : ℝ) * g r₁ < (x : ℝ) * g r₂ := by linarith [hl₁_eq, hl₂_eq]
        exact lt_trans hg_r₁_gt (lt_of_mul_lt_mul_left h1 hx_r.le)
      have hr₁_lt_r₀ : r₁ < r₀ := by
        by_contra! hge
        by_cases hle_rm : r₁ ≤ rm
        · have hle_g := hanti_rm.antitoneOn ⟨hr₀_rm.1.le, hr₀_rm.2.le⟩
            ⟨le_trans hr₀_rm.1.le hge, hle_rm⟩ hge
          linarith [hr₀_val]
        · push Not at hle_rm
          have hle_g := hmono_rm.monotoneOn ⟨hle_rm.le, hr₁_icc.2⟩ ⟨hrm_ioo.2.le, le_rfl⟩
            hr₁_icc.2
          have hg1 : g 1 = 1 / (a₂ : ℝ) := (muprops_endpoints ha₁_pos ha ht_enn).2.1
          linarith
      have hr₂_lt_r₁ : r₂ < r₁ := by
        by_contra! hge
        have hr₂_le_r₀ : r₂ ≤ r₀ := by
          by_contra! hgt_r₀
          by_cases hle_rm : r₂ ≤ rm
          · have hle_g := hanti_rm.antitoneOn ⟨hr₀_rm.1.le, hr₀_rm.2.le⟩
              ⟨le_trans hr₀_rm.1.le hgt_r₀.le, hle_rm⟩ hgt_r₀.le
            linarith [hr₀_val]
          · push Not at hle_rm
            have hle_g := hmono_rm.monotoneOn ⟨hle_rm.le, hr₂_icc.2⟩ ⟨hrm_ioo.2.le, le_rfl⟩
              hr₂_icc.2
            have hg1 : g 1 = 1 / (a₂ : ℝ) := (muprops_endpoints ha₁_pos ha ht_enn).2.1
            linarith
        have hle_g := hanti_rm.antitoneOn ⟨hr₁_icc.1, le_trans hr₁_lt_r₀.le hr₀_rm.2.le⟩
          ⟨hr₂_icc.1, le_trans hr₂_le_r₀ hr₀_rm.2.le⟩ hge
        have hlt_g : g r₁ < g r₂ :=
          lt_of_mul_lt_mul_left (by linarith [hl₁_eq, hl₂_eq]) hx_r.le
        linarith
      have hn₂_lt_n₁ : n₂ < n₁ := by
        by_contra! hge
        have hle_r : r₁ ≤ r₂ := by
          dsimp [r₁, r₂]
          gcongr
        linarith
      have heq_int : (m₁ : ℤ) * a₁ + (n₁ : ℤ) * a₂ = (m₂ : ℤ) * a₁ + (n₂ : ℤ) * a₂ := by
        exact_mod_cast hp₁.trans hp₂.symm
      have hdvd_mul : (a₁ : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) * (a₂ : ℤ) :=
        ⟨(m₂ : ℤ) - (m₁ : ℤ), by linarith⟩
      obtain ⟨k_int, hk_int⟩ :=
        (Nat.Coprime.isCoprime hcop).dvd_of_dvd_mul_right hdvd_mul
      have hk_pos : 1 ≤ k_int := by
        have hpos_diff : (0 : ℤ) < (n₁ : ℤ) - (n₂ : ℤ) := by omega
        rw [hk_int] at hpos_diff
        have hk0 : 0 < k_int := pos_of_mul_pos_right hpos_diff (Nat.cast_nonneg a₁)
        omega
      have hr_diff_ge : (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) ≤ r₁ - r₂ := by
        have hn_ge : a₁ ≤ n₁ - n₂ := by
          zify [hn₂_lt_n₁.le]
          rw [hk_int]
          exact le_mul_of_one_le_right (Nat.cast_nonneg a₁) hk_pos
        have hn_ge_r : (a₁ : ℝ) * (a₂ : ℝ) ≤ ((n₁ : ℝ) - (n₂ : ℝ)) * (a₂ : ℝ) := by
          have h1 : (a₁ : ℝ) ≤ (n₁ : ℝ) - (n₂ : ℝ) := by
            have hcast : ((n₁ - n₂ : ℕ) : ℝ) = (n₁ : ℝ) - (n₂ : ℝ) :=
              Nat.cast_sub hn₂_lt_n₁.le
            rw [← hcast]
            exact Nat.cast_le.mpr hn_ge
          exact mul_le_mul_of_nonneg_right h1 ha₂_r.le
        have heq_diff : r₁ - r₂ = ((n₁ : ℝ) - (n₂ : ℝ)) * (a₂ : ℝ) / (x : ℝ) := by
          dsimp [r₁, r₂]
          ring
        rw [heq_diff]
        exact div_le_div_of_nonneg_right hn_ge_r hx_r.le
      have hsub_01 : Icc r₂ r₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hr₂_icc.1 hr₁_icc.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hr₂_lt_r₁
        ((continuous_muAt ht_enn).continuousOn.mono hsub_01)
        (fun z hz ↦ (hasDerivAt_muAt_of_mem_Icc ha₁_pos ha₂_pos ht
          (hsub_01 (Ioo_subset_Icc_self hz))).congr_deriv
            (deriv_muAt_of_mem_Icc ha₁_pos ha₂_pos ht (hsub_01 (Ioo_subset_Icc_self hz))).symm)
      have hξ_lt_r₀ : ξ < r₀ := lt_trans hξ.2 hr₁_lt_r₀
      have hderiv_lt : g' ξ < P :=
        strictMonoOn_deriv_muAt_Icc ha₁_pos ha ht
          (hsub_01 (Ioo_subset_Icc_self hξ))
          ⟨hr₀_rm.1.le, le_trans hr₀_rm.2.le hrm_ioo.2.le⟩ hξ_lt_r₀
      have hneg_deriv_gt : |P| < -g' ξ := by linarith [hP_abs]
      have hpos_r : 0 < r₁ - r₂ := sub_pos.mpr hr₂_lt_r₁
      have hg_diff : g r₂ - g r₁ = (-g' ξ) * (r₁ - r₂) := by
        have h1 : g r₁ - g r₂ = g' ξ * (r₁ - r₂) := ((eq_div_iff hpos_r.ne').mp hslope).symm
        linarith
      have hgap_gt : (a₁ : ℝ) * (a₂ : ℝ) * |P| <
          pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) -
            pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) := by
        rw [hl₁_eq, hl₂_eq]
        calc
          (a₁ : ℝ) * (a₂ : ℝ) * |P| =
              (x : ℝ) * (|P| * ((a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ))) := by
            field_simp [hx_r.ne']
          _ ≤ (x : ℝ) * (|P| * (r₁ - r₂)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hr_diff_ge (abs_nonneg P)) hx_r.le
          _ < (x : ℝ) * ((-g' ξ) * (r₁ - r₂)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hneg_deriv_gt hpos_r) hx_r
          _ = (x : ℝ) * g r₂ - (x : ℝ) * g r₁ := by
            rw [← hg_diff]
            ring
      linarith [hgap_ioo.2, hd_high, hprod_P_abs]
    · exact htriv2 trivial

private lemma disjoint_subcase_straddle {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    {t : ℝ} (ht : 1 < t) {q : ℚ} (hrat : r0Real a₁ a₂ t = (q : ℝ))
    {K : ℝ} (hK_pos : 0 < K)
    (hquad : ∀ r₁ ∈ Icc (0 : ℝ) 1, ∀ r₂ ∈ Icc (0 : ℝ) 1,
      |muAt a₁ a₂ (ENNReal.ofReal t) r₁ +
          (r₂ - r₁) * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r₁ -
          muAt a₁ a₂ (ENNReal.ofReal t) r₂| ≤ K * (r₂ - r₁) ^ 2)
    {d ε : ℝ} (hε_pos : 0 < ε) (hd_lat : ∀ z ∈ gapLattice a₁ a₂ q.den t, 4 * ε ≤ |d - z|)
    {x : ℕ} (hx_pos : 0 < x)
    (hx_large : K * ((a₁ : ℝ) * (a₂ : ℝ)) ^ 2 / (x : ℝ) < ε)
    {m₁ n₁ m₂ n₂ : ℕ} (hp₁ : m₁ * a₁ + n₁ * a₂ = x) (hp₂ : m₂ * a₁ + n₂ * a₂ = x)
    (hcons : ∀ l ∈ pairLengthSet (ENNReal.ofReal t) a₁ a₂ x,
      l ≤ pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) ∨
        pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) ≤ l)
    (hgap_ioo : pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) -
      pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) ∈ Ioo (d - ε) (d + ε))
    (hcase_low : (x : ℝ) / (a₂ : ℝ) < pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ))
    (hcase_high : pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) ≤ (x : ℝ) / (a₂ : ℝ)) :
    False := by
  have ha₁_pos : 0 < a₁ := lt_trans zero_lt_one ha₁
  have ha₂_pos : 0 < a₂ := lt_trans ha₁_pos ha
  have ha₁_r : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁_pos
  have ha₂_r : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂_pos
  have hx_r : (0 : ℝ) < x := Nat.cast_pos.mpr hx_pos
  have hprod_r : (0 : ℝ) < (a₁ : ℝ) * (a₂ : ℝ) := mul_pos ha₁_r ha₂_r
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  let g := muAt a₁ a₂ (ENNReal.ofReal t)
  let r₀ : ℝ := r0Real a₁ a₂ t
  let rm : ℝ := rMin a₁ a₂ t
  let P : ℝ := slopeParam a₁ a₂ t
  obtain ⟨hrm_ioo, _, hanti_rm, hmono_rm⟩ := rMin_spec ha₁_pos ha ht
  obtain ⟨hr₀_rm, hr₀_val⟩ := r0Real_mem_Ioo ha₁_pos ha ht
  have hP_abs : |P| = -P := abs_of_neg (slopeParam_bounds ha₁_pos ha ht).2
  have hp₁_r : (m₁ : ℝ) * (a₁ : ℝ) + (n₁ : ℝ) * (a₂ : ℝ) = (x : ℝ) := by exact_mod_cast hp₁
  have hp₂_r : (m₂ : ℝ) * (a₁ : ℝ) + (n₂ : ℝ) * (a₂ : ℝ) = (x : ℝ) := by exact_mod_cast hp₂
  let r₁ : ℝ := (n₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)
  let r₂ : ℝ := (n₂ : ℝ) * (a₂ : ℝ) / (x : ℝ)
  obtain ⟨hr₁_icc, hl₁_eq⟩ := pair_ratio_spec ha₁_pos ha₂_pos hx_pos ht hp₁
  obtain ⟨hr₂_icc, hl₂_eq⟩ := pair_ratio_spec ha₁_pos ha₂_pos hx_pos ht hp₂
  by_cases htriv1 : False
  · exact htriv1
  · by_cases htriv2 : False
    · exact htriv2
    · -- Subcase C: l₁ ≤ x / a₂ < l₂ (the straddling gap)
      let N : ℕ := q.den
      have hN_pos : 0 < N := q.pos
      have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hr₀_num : (N : ℝ) * r₀ = (q.num : ℝ) := by
        change (q.den : ℝ) * r0Real a₁ a₂ t = (q.num : ℝ)
        rw [hrat, Rat.cast_def]
        field_simp [Nat.cast_ne_zero.mpr q.pos.ne']
      -- Upper straddler l₂: r₂ < r₀ and r₀ - r₂ ≤ a₁ a₂ / x
      have hg_r₂_gt : 1 / (a₂ : ℝ) < g r₂ := by
        have h1 : (x : ℝ) * (1 / (a₂ : ℝ)) < (x : ℝ) * g r₂ := by
          have hx_div : (x : ℝ) * (1 / (a₂ : ℝ)) = (x : ℝ) / (a₂ : ℝ) := by ring
          linarith [hl₂_eq]
        exact lt_of_mul_lt_mul_left h1 hx_r.le
      have hr₂_lt_r₀ : r₂ < r₀ := by
        by_contra! hge
        by_cases hle_rm : r₂ ≤ rm
        · have hle_g := hanti_rm.antitoneOn ⟨hr₀_rm.1.le, hr₀_rm.2.le⟩
            ⟨le_trans hr₀_rm.1.le hge, hle_rm⟩ hge
          linarith [hr₀_val]
        · push Not at hle_rm
          have hle_g := hmono_rm.monotoneOn ⟨hle_rm.le, hr₂_icc.2⟩ ⟨hrm_ioo.2.le, le_rfl⟩
            hr₂_icc.2
          have hg1 : g 1 = 1 / (a₂ : ℝ) := (muprops_endpoints ha₁_pos ha ht_enn).2.1
          linarith
      have hr₀_sub_r₂_le : r₀ - r₂ ≤ (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) := by
        by_contra! hgt
        have hr'_lt_r₀ : r₂ + (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) < r₀ := by linarith
        have hr'_lt_1 : r₂ + (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) < 1 :=
          lt_trans hr'_lt_r₀ (lt_trans hr₀_rm.2 hrm_ioo.2)
        have hm₂_ge : a₂ ≤ m₂ := by
          have h1 : (n₂ : ℝ) * (a₂ : ℝ) + (a₁ : ℝ) * (a₂ : ℝ) < (x : ℝ) := by
            have h2 := (div_lt_one hx_r).mp (by
              have heq : ((n₂ : ℝ) * (a₂ : ℝ) + (a₁ : ℝ) * (a₂ : ℝ)) / (x : ℝ) =
                  r₂ + (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) := by
                dsimp [r₂]
                ring
              rwa [heq])
            exact h2
          have hm_gt : (a₂ : ℝ) * (a₁ : ℝ) < (m₂ : ℝ) * (a₁ : ℝ) := by linarith [hp₂_r]
          have hm_gt' : (a₂ : ℝ) < (m₂ : ℝ) := lt_of_mul_lt_mul_right hm_gt ha₁_r.le
          exact le_of_lt (Nat.cast_lt.mp hm_gt')
        let p' : ℕ × ℕ := (m₂ - a₂, n₂ + a₁)
        have hp'_Z : p' ∈ pairFactorizations a₁ a₂ x := by
          rw [mem_pairFactorizations_iff]
          dsimp [p']
          zify [hm₂_ge]
          linarith [hp₂]
        have hp'_r : (p'.1 : ℝ) * (a₁ : ℝ) + (p'.2 : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
          exact_mod_cast hp'_Z
        let r' : ℝ := (p'.2 : ℝ) * (a₂ : ℝ) / (x : ℝ)
        have hr'_eq : r' = r₂ + (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) := by
          dsimp [r', p', r₂]
          push_cast
          ring
        have hl'_eq : pairLpNorm (ENNReal.ofReal t) (p'.1 : ℝ) (p'.2 : ℝ) = (x : ℝ) * g r' :=
          pairLpNorm_eq_mul_muAt ha₁_pos ha₂_pos ht_enn hx_r hp'_r
        have hr'_lt_r0 : r' < r₀ := by linarith [hr'_eq, hr'_lt_r₀]
        have hr'_gt_r2 : r₂ < r' := by
          rw [hr'_eq]
          linarith [div_pos hprod_r hx_r]
        have hr'_mem_rm : r' ∈ Icc 0 rm :=
          ⟨by positivity, le_trans hr'_lt_r0.le hr₀_rm.2.le⟩
        have hg_r'_gt : 1 / (a₂ : ℝ) < g r' := by
          have hg_r0 : g r₀ = 1 / (a₂ : ℝ) := hr₀_val
          rw [← hg_r0]
          exact hanti_rm hr'_mem_rm ⟨hr₀_rm.1.le, hr₀_rm.2.le⟩ hr'_lt_r0
        have hg_r'_lt : g r' < g r₂ :=
          hanti_rm ⟨hr₂_icc.1, le_trans hr₂_lt_r₀.le hr₀_rm.2.le⟩ hr'_mem_rm hr'_gt_r2
        have hl'_mem : pairLpNorm (ENNReal.ofReal t) (p'.1 : ℝ) (p'.2 : ℝ) ∈
            pairLengthSet (ENNReal.ofReal t) a₁ a₂ x := ⟨p', hp'_Z, rfl⟩
        have hl'_gt_x : (x : ℝ) / (a₂ : ℝ) <
            pairLpNorm (ENNReal.ofReal t) (p'.1 : ℝ) (p'.2 : ℝ) := by
          rw [hl'_eq]
          have h1 := mul_lt_mul_of_pos_left hg_r'_gt hx_r
          have hx_div : (x : ℝ) * (1 / (a₂ : ℝ)) = (x : ℝ) / (a₂ : ℝ) := by ring
          linarith [h1, hx_div]
        have hl'_lt_l₂ : pairLpNorm (ENNReal.ofReal t) (p'.1 : ℝ) (p'.2 : ℝ) <
            pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) := by
          rw [hl'_eq, hl₂_eq]
          exact mul_lt_mul_of_pos_left hg_r'_lt hx_r
        rcases hcons _ hl'_mem with hle | hge
        · linarith
        · linarith
      let k₂_int : ℤ := (x : ℤ) * q.num - (N : ℤ) * (n₂ : ℤ) * (a₂ : ℤ)
      have hk₂_r : (k₂_int : ℝ) = (N : ℝ) * ((x : ℝ) * (r₀ - r₂)) := by
        dsimp [k₂_int, r₂]
        push_cast
        have h1 : (x : ℝ) * (q.num : ℝ) = (x : ℝ) * ((N : ℝ) * r₀) := by rw [hr₀_num]
        rw [h1]
        field_simp [hx_r.ne']
      have hk₂_nonneg : 0 ≤ k₂_int := by
        have hpos_r : (0 : ℝ) < (k₂_int : ℝ) := by
          rw [hk₂_r]
          exact mul_pos hN_r (mul_pos hx_r (sub_pos.mpr hr₂_lt_r₀))
        exact le_of_lt (Int.cast_pos.mp hpos_r)
      let k₂ : ℕ := k₂_int.toNat
      have hk₂_cast : (k₂ : ℝ) = (N : ℝ) * ((x : ℝ) * (r₀ - r₂)) := by
        have h1 : (k₂ : ℤ) = k₂_int := Int.toNat_of_nonneg hk₂_nonneg
        have h2 : (k₂ : ℝ) = (k₂_int : ℝ) := by exact_mod_cast h1
        exact h2.trans hk₂_r
      have hl₂_approx :
          |(pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) - (x : ℝ) / (a₂ : ℝ)) -
              (k₂ : ℝ) * |P| / (N : ℝ)| < ε := by
        have hr₀_icc : r₀ ∈ Icc (0 : ℝ) 1 := ⟨hr₀_rm.1.le, le_trans hr₀_rm.2.le hrm_ioo.2.le⟩
        have hq_r₂ : |g r₀ + (r₂ - r₀) * deriv g r₀ - g r₂| ≤ K * (r₂ - r₀) ^ 2 :=
          hquad r₀ hr₀_icc r₂ hr₂_icc
        have hsq_le : (r₂ - r₀) ^ 2 ≤ ((a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)) ^ 2 := by
          have h1 : (r₂ - r₀) ^ 2 = (r₀ - r₂) ^ 2 := by ring
          rw [h1]
          exact sq_le_sq' (by linarith [hr₂_lt_r₀, div_pos hprod_r hx_r]) hr₀_sub_r₂_le
        have hterm_eq : (x : ℝ) * g r₂ - (x : ℝ) / (a₂ : ℝ) - (k₂ : ℝ) * |P| / (N : ℝ) =
            -(x : ℝ) * (g r₀ + (r₂ - r₀) * deriv g r₀ - g r₂) := by
          have hg_r₀ : g r₀ = 1 / (a₂ : ℝ) := hr₀_val
          have hg'r₀ : deriv g r₀ = -|P| := by
            have hP_def : deriv g r₀ = P := rfl
            linarith [hP_abs, hP_def]
          rw [hk₂_cast, hg_r₀, hg'r₀]
          field_simp [hN_r.ne', ha₂_r.ne']
          ring
        rw [hl₂_eq, hterm_eq, abs_mul, abs_neg, abs_of_pos hx_r]
        exact quad_mul_lt_eps hx_r
          (hq_r₂.trans (mul_le_mul_of_nonneg_left hsq_le hK_pos.le)) hx_large
      -- Lower straddler l₁: r₀ ≤ r₁, split on rm ≤ r₁ vs r₁ < rm
      have hg_r₁_le : g r₁ ≤ 1 / (a₂ : ℝ) := by
        have hx_div : (x : ℝ) * (1 / (a₂ : ℝ)) = (x : ℝ) / (a₂ : ℝ) := by ring
        have h1 : (x : ℝ) * g r₁ ≤ (x : ℝ) * (1 / (a₂ : ℝ)) := by
          linarith [hl₁_eq, hcase_high, hx_div]
        exact le_of_mul_le_mul_left h1 hx_r
      have hr₀_le_r₁ : r₀ ≤ r₁ := by
        by_contra! hlt_r₀
        have hgt_g := hanti_rm ⟨hr₁_icc.1, le_trans hlt_r₀.le hr₀_rm.2.le⟩
          ⟨hr₀_rm.1.le, hr₀_rm.2.le⟩ hlt_r₀
        linarith [hr₀_val]
      by_cases hr₁_ge_rm : rm ≤ r₁
      · -- Case C1: r₁ ≥ rm, so m₁ < a₂ and (x / a₂ - l₁) ≈ m₁ a₁ / a₂
        have hm₁_lt : m₁ < a₂ := by
          by_contra! hge
          let p' : ℕ × ℕ := (m₁ - a₂, n₁ + a₁)
          have hp'_Z : p' ∈ pairFactorizations a₁ a₂ x := by
            rw [mem_pairFactorizations_iff]
            dsimp [p']
            zify [hge]
            linarith [hp₁]
          have hp'_r : (p'.1 : ℝ) * (a₁ : ℝ) + (p'.2 : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
            exact_mod_cast hp'_Z
          let r' : ℝ := (p'.2 : ℝ) * (a₂ : ℝ) / (x : ℝ)
          have hr'_le1 : r' ≤ 1 := by
            dsimp [r']
            rw [div_le_one hx_r]
            exact le_trans (le_add_of_nonneg_left (by positivity)) hp'_r.le
          have hr₁_lt_r' : r₁ < r' := by
            dsimp [r₁, r', p']
            refine div_lt_div_of_pos_right ?_ hx_r
            push_cast
            calc
              (n₁ : ℝ) * (a₂ : ℝ) < (n₁ : ℝ) * (a₂ : ℝ) + (a₁ : ℝ) * (a₂ : ℝ) :=
                lt_add_of_pos_right _ hprod_r
              _ = ((n₁ : ℝ) + (a₁ : ℝ)) * (a₂ : ℝ) := by ring
          have hg_lt : g r₁ < g r' :=
            hmono_rm ⟨hr₁_ge_rm, hr₁_icc.2⟩ ⟨le_trans hr₁_ge_rm hr₁_lt_r'.le, hr'_le1⟩ hr₁_lt_r'
          have hg_le1 : g r' ≤ 1 / (a₂ : ℝ) := by
            rw [← (muprops_endpoints ha₁_pos ha ht_enn).2.1]
            exact hmono_rm.monotoneOn ⟨le_trans hr₁_ge_rm hr₁_lt_r'.le, hr'_le1⟩
              ⟨hrm_ioo.2.le, le_rfl⟩ hr'_le1
          have hl'_eq : pairLpNorm (ENNReal.ofReal t) (p'.1 : ℝ) (p'.2 : ℝ) = (x : ℝ) * g r' :=
            pairLpNorm_eq_mul_muAt ha₁_pos ha₂_pos ht_enn hx_r hp'_r
          have hl'_mem : pairLpNorm (ENNReal.ofReal t) (p'.1 : ℝ) (p'.2 : ℝ) ∈
              pairLengthSet (ENNReal.ofReal t) a₁ a₂ x := ⟨p', hp'_Z, rfl⟩
          have hl'_gt_l₁ : pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) <
              pairLpNorm (ENNReal.ofReal t) (p'.1 : ℝ) (p'.2 : ℝ) := by
            rw [hl₁_eq, hl'_eq]
            exact mul_lt_mul_of_pos_left hg_lt hx_r
          have hl'_le_x : pairLpNorm (ENNReal.ofReal t) (p'.1 : ℝ) (p'.2 : ℝ) ≤
              (x : ℝ) / (a₂ : ℝ) := by
            rw [hl'_eq]
            have h1 := mul_le_mul_of_nonneg_left hg_le1 hx_r.le
            have hx_div : (x : ℝ) * (1 / (a₂ : ℝ)) = (x : ℝ) / (a₂ : ℝ) := by ring
            exact h1.trans hx_div.le
          rcases hcons _ hl'_mem with hle | hge
          · linarith
          · linarith
        have h1_sub_r₁ : 1 - r₁ < (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) := by
          have heq : 1 - r₁ = (m₁ : ℝ) * (a₁ : ℝ) / (x : ℝ) := by
            dsimp [r₁]
            field_simp [hx_r.ne']
            linarith [hp₁_r]
          rw [heq]
          refine div_lt_div_of_pos_right ?_ hx_r
          have hm_r : (m₁ : ℝ) < (a₂ : ℝ) := Nat.cast_lt.mpr hm₁_lt
          simpa [mul_comm] using mul_lt_mul_of_pos_right hm_r ha₁_r
        have hl₁_approx :
            |((x : ℝ) / (a₂ : ℝ) - pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ)) -
                ((m₁ * a₁ : ℕ) : ℝ) / (a₂ : ℝ)| < ε := by
          have hq_r₁ :
              |g (1 : ℝ) + (r₁ - (1 : ℝ)) * deriv g (1 : ℝ) - g r₁| ≤ K * (r₁ - (1 : ℝ)) ^ 2 :=
            hquad (1 : ℝ) ⟨zero_le_one, le_rfl⟩ r₁ hr₁_icc
          have hg1 : g (1 : ℝ) = 1 / (a₂ : ℝ) := (muprops_endpoints ha₁_pos ha ht_enn).2.1
          have hg'1 : deriv g (1 : ℝ) = 1 / (a₂ : ℝ) := deriv_muAt_one ha₁_pos ha₂_pos ht
          have hsq_le : (r₁ - (1 : ℝ)) ^ 2 ≤ ((a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)) ^ 2 := by
            have h1 : (r₁ - (1 : ℝ)) ^ 2 = (1 - r₁) ^ 2 := by ring
            rw [h1]
            exact sq_le_sq' (by linarith [hr₁_icc.2, div_pos hprod_r hx_r]) h1_sub_r₁.le
          have hterm_eq :
              (x : ℝ) / (a₂ : ℝ) - (x : ℝ) * g r₁ - ((m₁ * a₁ : ℕ) : ℝ) / (a₂ : ℝ) =
                (x : ℝ) * (g (1 : ℝ) + (r₁ - (1 : ℝ)) * deriv g (1 : ℝ) - g r₁) := by
            have hm_eq : ((m₁ * a₁ : ℕ) : ℝ) = (x : ℝ) * (1 - r₁) := by
              push_cast
              dsimp [r₁]
              field_simp [hx_r.ne']
              linarith [hp₁_r]
            rw [hm_eq, hg1, hg'1]
            ring
          rw [hl₁_eq, hterm_eq, abs_mul, abs_of_pos hx_r]
          exact quad_mul_lt_eps hx_r
            (hq_r₁.trans (mul_le_mul_of_nonneg_left hsq_le hK_pos.le)) hx_large
        let z_lat : ℝ := (k₂ : ℝ) * |P| / (N : ℝ) + ((m₁ * a₁ : ℕ) : ℝ) / (a₂ : ℝ)
        have hz_mem : z_lat ∈ gapLattice a₁ a₂ q.den t := ⟨k₂, m₁ * a₁, rfl⟩
        have hsum_approx :
            |(pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) -
                pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ)) - z_lat| < 2 * ε := by
          let u₁ : ℝ := (x : ℝ) / (a₂ : ℝ) - pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) -
            ((m₁ * a₁ : ℕ) : ℝ) / (a₂ : ℝ)
          let u₂ : ℝ := pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) - (x : ℝ) / (a₂ : ℝ) -
            (k₂ : ℝ) * |P| / (N : ℝ)
          have hsum_u : pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) -
              pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) - z_lat = u₁ + u₂ := by
            dsimp [u₁, u₂, z_lat]
            ring
          rw [hsum_u]
          linarith [add_lt_add hl₁_approx hl₂_approx, abs_add_le u₁ u₂]
        exact false_of_gap_near_lattice hε_pos hgap_ioo (hd_lat z_lat hz_mem) hsum_approx
      · -- Case C2: r₀ ≤ r₁ < rm, so r₁ - r₀ < a₁ a₂ / x
        push Not at hr₁_ge_rm
        have hr₁_sub_r₀ : r₁ - r₀ < (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) := by
          by_contra! hge
          have hr₁_gt : (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) < r₁ := by linarith [hr₀_rm.1]
          have hn₁_ge : a₁ ≤ n₁ := by
            have h1 : (a₁ : ℝ) * (a₂ : ℝ) < (n₁ : ℝ) * (a₂ : ℝ) := by
              have h2 := (div_lt_div_iff_of_pos_right hx_r).mp hr₁_gt
              exact h2
            have hn_gt : (a₁ : ℝ) < (n₁ : ℝ) := lt_of_mul_lt_mul_right h1 ha₂_r.le
            exact le_of_lt (Nat.cast_lt.mp hn_gt)
          let p' : ℕ × ℕ := (m₁ + a₂, n₁ - a₁)
          have hp'_Z : p' ∈ pairFactorizations a₁ a₂ x := by
            rw [mem_pairFactorizations_iff]
            dsimp [p']
            zify [hn₁_ge]
            linarith [hp₁]
          have hp'_r : (p'.1 : ℝ) * (a₁ : ℝ) + (p'.2 : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
            exact_mod_cast hp'_Z
          let r' : ℝ := (p'.2 : ℝ) * (a₂ : ℝ) / (x : ℝ)
          have hr'_eq : r' = r₁ - (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) := by
            dsimp [r', p', r₁]
            rw [Nat.cast_sub hn₁_ge]
            field_simp [hx_r.ne']
          have hr₀_le_r' : r₀ ≤ r' := by linarith
          have hr'_lt_r₁ : r' < r₁ := by
            rw [hr'_eq]
            linarith [div_pos hprod_r hx_r]
          have hg_gt : g r₁ < g r' :=
            hanti_rm ⟨le_trans hr₀_rm.1.le hr₀_le_r', le_trans hr'_lt_r₁.le hr₁_ge_rm.le⟩
              ⟨hr₁_icc.1, hr₁_ge_rm.le⟩ hr'_lt_r₁
          have hg_le : g r' ≤ 1 / (a₂ : ℝ) := by
            rw [← hr₀_val]
            exact hanti_rm.antitoneOn ⟨hr₀_rm.1.le, hr₀_rm.2.le⟩
              ⟨le_trans hr₀_rm.1.le hr₀_le_r', le_trans hr'_lt_r₁.le hr₁_ge_rm.le⟩ hr₀_le_r'
          have hl'_eq : pairLpNorm (ENNReal.ofReal t) (p'.1 : ℝ) (p'.2 : ℝ) = (x : ℝ) * g r' :=
            pairLpNorm_eq_mul_muAt ha₁_pos ha₂_pos ht_enn hx_r hp'_r
          have hl'_mem : pairLpNorm (ENNReal.ofReal t) (p'.1 : ℝ) (p'.2 : ℝ) ∈
              pairLengthSet (ENNReal.ofReal t) a₁ a₂ x := ⟨p', hp'_Z, rfl⟩
          have hl'_gt_l₁ : pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) <
              pairLpNorm (ENNReal.ofReal t) (p'.1 : ℝ) (p'.2 : ℝ) := by
            rw [hl₁_eq, hl'_eq]
            exact mul_lt_mul_of_pos_left hg_gt hx_r
          have hl'_le_x : pairLpNorm (ENNReal.ofReal t) (p'.1 : ℝ) (p'.2 : ℝ) ≤
              (x : ℝ) / (a₂ : ℝ) := by
            rw [hl'_eq]
            have h1 := mul_le_mul_of_nonneg_left hg_le hx_r.le
            have hx_div : (x : ℝ) * (1 / (a₂ : ℝ)) = (x : ℝ) / (a₂ : ℝ) := by ring
            exact h1.trans hx_div.le
          rcases hcons _ hl'_mem with hle | hge
          · linarith
          · linarith
        let k₁_int : ℤ := (N : ℤ) * (n₁ : ℤ) * (a₂ : ℤ) - (x : ℤ) * q.num
        have hk₁_r : (k₁_int : ℝ) = (N : ℝ) * ((x : ℝ) * (r₁ - r₀)) := by
          dsimp [k₁_int, r₁]
          push_cast
          have h1 : (x : ℝ) * (q.num : ℝ) = (x : ℝ) * ((N : ℝ) * r₀) := by rw [hr₀_num]
          rw [h1]
          field_simp [hx_r.ne']
        have hk₁_nonneg : 0 ≤ k₁_int := by
          have hnonneg_r : (0 : ℝ) ≤ (k₁_int : ℝ) := by
            rw [hk₁_r]
            exact mul_nonneg hN_r.le (mul_nonneg hx_r.le (sub_nonneg.mpr hr₀_le_r₁))
          exact_mod_cast hnonneg_r
        let k₁ : ℕ := k₁_int.toNat
        have hk₁_cast : (k₁ : ℝ) = (N : ℝ) * ((x : ℝ) * (r₁ - r₀)) := by
          have h1 : (k₁ : ℤ) = k₁_int := Int.toNat_of_nonneg hk₁_nonneg
          have h2 : (k₁ : ℝ) = (k₁_int : ℝ) := by exact_mod_cast h1
          exact h2.trans hk₁_r
        have hl₁_approx :
            |((x : ℝ) / (a₂ : ℝ) - pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ)) -
                (k₁ : ℝ) * |P| / (N : ℝ)| < ε := by
          have hr₀_icc : r₀ ∈ Icc (0 : ℝ) 1 := ⟨hr₀_rm.1.le, le_trans hr₀_rm.2.le hrm_ioo.2.le⟩
          have hq_r₁ : |g r₀ + (r₁ - r₀) * deriv g r₀ - g r₁| ≤ K * (r₁ - r₀) ^ 2 :=
            hquad r₀ hr₀_icc r₁ hr₁_icc
          have hsq_le : (r₁ - r₀) ^ 2 ≤ ((a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)) ^ 2 :=
            sq_le_sq' (by linarith [hr₀_le_r₁, div_pos hprod_r hx_r]) hr₁_sub_r₀.le
          have hterm_eq :
              (x : ℝ) / (a₂ : ℝ) - (x : ℝ) * g r₁ - (k₁ : ℝ) * |P| / (N : ℝ) =
                (x : ℝ) * (g r₀ + (r₁ - r₀) * deriv g r₀ - g r₁) := by
            have hg_r₀ : g r₀ = 1 / (a₂ : ℝ) := hr₀_val
            have hg'r₀ : deriv g r₀ = -|P| := by
              have hP_def : deriv g r₀ = P := rfl
              linarith [hP_abs, hP_def]
            rw [hk₁_cast, hg_r₀, hg'r₀]
            field_simp [hN_r.ne', ha₂_r.ne']
            ring
          rw [hl₁_eq, hterm_eq, abs_mul, abs_of_pos hx_r]
          exact quad_mul_lt_eps hx_r
            (hq_r₁.trans (mul_le_mul_of_nonneg_left hsq_le hK_pos.le)) hx_large
        let z_lat : ℝ := ((k₁ + k₂ : ℕ) : ℝ) * |P| / (N : ℝ) + ((0 : ℕ) : ℝ) / (a₂ : ℝ)
        have hz_mem : z_lat ∈ gapLattice a₁ a₂ q.den t := ⟨k₁ + k₂, 0, rfl⟩
        have hsum_approx :
            |(pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) -
                pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ)) - z_lat| < 2 * ε := by
          let u₁ : ℝ := (x : ℝ) / (a₂ : ℝ) - pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) -
            (k₁ : ℝ) * |P| / (N : ℝ)
          let u₂ : ℝ := pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) - (x : ℝ) / (a₂ : ℝ) -
            (k₂ : ℝ) * |P| / (N : ℝ)
          have hsum_u : pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) -
              pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ) - z_lat = u₁ + u₂ := by
            dsimp [u₁, u₂, z_lat]
            push_cast
            ring
          rw [hsum_u]
          linarith [add_lt_add hl₁_approx hl₂_approx, abs_add_le u₁ u₂]
        exact false_of_gap_near_lattice hε_pos hgap_ioo (hd_lat z_lat hz_mem) hsum_approx

/-- Quantitative gap-isolation theorem from the proof of Proposition 3 (`paper.tex:L242-L267,
L457`): if $r_0(t) = q \in \mathbb{Q}$ ($N = q.\mathrm{den}$), $K > 0$ bounds the quadratic Taylor
remainder of $\mu_t$ on $[0, 1]$, and $\varepsilon > 0$ satisfies $4\varepsilon \le d - a_1$,
$4\varepsilon \le |a_1 a_2 P(t)| - d$, and $4\varepsilon \le |d - z|$ for all $z \in \Lambda$,
then for every $x \in \langle a_1, a_2 \rangle$ with $K (a_1 a_2)^2 / x < \varepsilon$,
$\Delta_t(x) \cap (d - \varepsilon, d + \varepsilon) = \emptyset$. -/
theorem disjoint_tDeltaSetAt_Ioo_of_quad_bound {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) {t : ℝ} (ht : 1 < t) {q : ℚ}
    (hrat : r0Real a₁ a₂ t = (q : ℝ)) {K : ℝ} (hK_pos : 0 < K)
    (hquad : ∀ r₁ ∈ Icc (0 : ℝ) 1, ∀ r₂ ∈ Icc (0 : ℝ) 1,
      |muAt a₁ a₂ (ENNReal.ofReal t) r₁ +
          (r₂ - r₁) * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r₁ -
          muAt a₁ a₂ (ENNReal.ofReal t) r₂| ≤ K * (r₂ - r₁) ^ 2)
    {d ε : ℝ} (hε_pos : 0 < ε)
    (hd_low : 4 * ε ≤ d - (a₁ : ℝ))
    (hd_high : 4 * ε ≤ |(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| - d)
    (hd_lat : ∀ z ∈ gapLattice a₁ a₂ q.den t, 4 * ε ≤ |d - z|)
    {x : ℕ} (hx_pos : 0 < x)
    (hx_large : K * ((a₁ : ℝ) * (a₂ : ℝ)) ^ 2 / (x : ℝ) < ε) :
    Disjoint (tDeltaSetAt (ENNReal.ofReal t) (twoGenSemigroup a₁ a₂) x)
      (Ioo (d - ε) (d + ε)) := by
  rw [tDeltaSetAt_twoGenSemigroup_eq_pairDeltaSetAt ha₁ ha hcop, Set.disjoint_left]
  intro gap hgap hgap_ioo
  rcases hgap with ⟨l₁, ⟨⟨m₁, n₁⟩, hp₁, rfl⟩, l₂, ⟨⟨m₂, n₂⟩, hp₂, rfl⟩,
    hlt, hcons, rfl⟩
  rw [mem_pairFactorizations_iff] at hp₁ hp₂
  dsimp only at hp₁ hp₂ hlt hcons hgap_ioo
  by_cases hcase_low : pairLpNorm (ENNReal.ofReal t) (m₂ : ℝ) (n₂ : ℝ) ≤ (x : ℝ) / (a₂ : ℝ)
  · exact disjoint_subcase_low ha₁ ha hcop ht hK_pos hquad hε_pos hd_low hx_pos hx_large hp₁
      hcons hgap_ioo hcase_low
  · push Not at hcase_low
    by_cases hcase_high : (x : ℝ) / (a₂ : ℝ) < pairLpNorm (ENNReal.ofReal t) (m₁ : ℝ) (n₁ : ℝ)
    · exact disjoint_subcase_high ha₁ ha hcop ht hε_pos hd_high hx_pos hp₁ hp₂ hlt
        hgap_ioo hcase_high
    · push Not at hcase_high
      exact disjoint_subcase_straddle ha₁ ha ht hrat hK_pos hquad hε_pos hd_lat hx_pos hx_large
        hp₁ hp₂ hcons hgap_ioo hcase_low hcase_high

private lemma finite_gapLattice_inter_Iic {a₁ a₂ N : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hN : 0 < N) {t : ℝ} (ht : 1 < t) (B : ℝ) :
    (gapLattice a₁ a₂ N t ∩ Iic B).Finite := by
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hP_pos : 0 < |slopeParam a₁ a₂ t| :=
    abs_pos.mpr (slopeParam_bounds ha₁ ha ht).2.ne
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (max 0 (B * (N : ℝ) / |slopeParam a₁ a₂ t|))
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (max 0 (B * (a₂ : ℝ)))
  let box : Finset (ℕ × ℕ) := Finset.Iic M₁ ×ˢ Finset.Iic M₂
  let f : ℕ × ℕ → ℝ :=
    fun p ↦ (p.1 : ℝ) * |slopeParam a₁ a₂ t| / (N : ℝ) + (p.2 : ℝ) / (a₂ : ℝ)
  refine ((box.image f).finite_toSet).subset ?_
  rintro z ⟨⟨j₁, j₂, rfl⟩, hz_le⟩
  rw [Finset.coe_image, Set.mem_image]
  refine ⟨(j₁, j₂), ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic]
  have h1_nonneg : 0 ≤ (j₁ : ℝ) * |slopeParam a₁ a₂ t| / (N : ℝ) := by positivity
  have h2_nonneg : 0 ≤ (j₂ : ℝ) / (a₂ : ℝ) := by positivity
  have hj₁_le : j₁ ≤ M₁ := by
    have hle1 : (j₁ : ℝ) * |slopeParam a₁ a₂ t| / (N : ℝ) ≤ B := by
      linarith [mem_Iic.mp hz_le]
    have hle2 : (j₁ : ℝ) ≤ B * (N : ℝ) / |slopeParam a₁ a₂ t| := by
      have hmul := (div_le_iff₀ hN_pos).mp hle1
      exact (le_div_iff₀ hP_pos).mpr hmul
    have hlt_M₁ : (j₁ : ℝ) < (M₁ : ℝ) :=
      lt_of_le_of_lt hle2 (lt_of_le_of_lt (le_max_right _ _) hM₁)
    exact le_of_lt (Nat.cast_lt.mp hlt_M₁)
  have hj₂_le : j₂ ≤ M₂ := by
    have hle1 : (j₂ : ℝ) / (a₂ : ℝ) ≤ B := by
      linarith [mem_Iic.mp hz_le]
    have hle2 : (j₂ : ℝ) ≤ B * (a₂ : ℝ) := (div_le_iff₀ ha₂_pos).mp hle1
    have hlt_M₂ : (j₂ : ℝ) < (M₂ : ℝ) :=
      lt_of_le_of_lt hle2 (lt_of_le_of_lt (le_max_right _ _) hM₂)
    exact le_of_lt (Nat.cast_lt.mp hlt_M₂)
  exact ⟨hj₁_le, hj₂_le⟩

/-- Every $d \in (a_1, |a_1 a_2 P(t)|) \setminus \Lambda$ is not a limit point (nor even a closure
point, apart from finitely many $x < x_0$) of $\Delta_t(\langle a_1, a_2 \rangle)$
(`paper.tex:L240, L267, L457`). -/
theorem notMem_closure_tDeltaSet_of_notMem_gapLattice {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) {t : ℝ} (ht : 1 < t) {q : ℚ}
    (hrat : r0Real a₁ a₂ t = (q : ℝ))
    {d : ℝ} (hd_mem : d ∈ Ioo (a₁ : ℝ) |(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t|)
    (hd_notMem : d ∉ gapLattice a₁ a₂ q.den t) :
    ¬ AccPt d (𝓟 (tDeltaSet (ENNReal.ofReal t) (twoGenSemigroup a₁ a₂))) := by
  have ha₁_pos : 0 < a₁ := lt_trans zero_lt_one ha₁
  have ha₂_pos : 0 < a₂ := lt_trans ha₁_pos ha
  have ha₁_r : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁_pos
  have ha₂_r : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂_pos
  have hslope_gt : 1 / (a₂ : ℝ) < |slopeParam a₁ a₂ t| := by
    have hlt : (a₁ : ℝ) < (a₁ : ℝ) * (a₂ : ℝ) * |slopeParam a₁ a₂ t| := by
      have hprod : |(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| =
          (a₁ : ℝ) * (a₂ : ℝ) * |slopeParam a₁ a₂ t| := by
        rw [abs_mul, abs_of_pos (mul_pos ha₁_r ha₂_r)]
      linarith [hd_mem.1, hd_mem.2, hprod]
    have h2 : 1 < (a₂ : ℝ) * |slopeParam a₁ a₂ t| := by
      have h3 : (a₁ : ℝ) * 1 < (a₁ : ℝ) * ((a₂ : ℝ) * |slopeParam a₁ a₂ t|) := by linarith
      exact lt_of_mul_lt_mul_left h3 ha₁_r.le
    exact (div_lt_iff₀ ha₂_r).mpr (by linarith)
  have ht2 : 2 < t := (one_div_lt_abs_slopeParam_iff_two_lt ha₁_pos ha ht).mp hslope_gt
  obtain ⟨k_t, hk_pos, hquad_mu, _⟩ := approx_global_ge_two ha₁_pos ha ht2.le
  let B : ℝ := d + (|(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| - d) + 1
  have hfin_lat := finite_gapLattice_inter_Iic ha₁_pos ha q.pos ht B
  -- Distance from d to gapLattice ∩ Iic B is positive
  let Lfin := hfin_lat.toFinset
  have hd_pos_fin : ∃ δ_lat > 0, ∀ z ∈ gapLattice a₁ a₂ q.den t, δ_lat ≤ |d - z| := by
    by_cases hL_ne : Lfin.Nonempty
    · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := Lfin.exists_min_image (fun z ↦ |d - z|) hL_ne
      have hz₀_set : z₀ ∈ gapLattice a₁ a₂ q.den t ∩ Iic B := (hfin_lat.mem_toFinset).mp hz₀_mem
      have hz₀_ne : d ≠ z₀ := fun heq ↦ hd_notMem (heq ▸ hz₀_set.1)
      have hmin_pos : 0 < |d - z₀| := abs_sub_pos.mpr hz₀_ne
      refine ⟨min 1 |d - z₀|, lt_min zero_lt_one hmin_pos, fun z hz ↦ ?_⟩
      by_cases hz_le : z ≤ B
      · exact le_trans (min_le_right 1 |d - z₀|)
          (hz₀_min z ((hfin_lat.mem_toFinset).mpr ⟨hz, hz_le⟩))
      · push Not at hz_le
        have hgt1 : 1 < z - d := by
          dsimp [B] at hz_le
          linarith [hd_mem.2]
        have habs_gt1 : 1 ≤ |d - z| := by
          rw [abs_sub_comm, abs_of_pos (by linarith)]
          linarith
        exact le_trans (min_le_left 1 |d - z₀|) habs_gt1
    · refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
      have hz_gt : B < z := by
        by_contra! hle
        exact hL_ne ⟨z, (hfin_lat.mem_toFinset).mpr ⟨hz, hle⟩⟩
      dsimp [B] at hz_gt
      rw [abs_sub_comm, abs_of_pos (by linarith [hd_mem.2])]
      linarith [hd_mem.2]
  obtain ⟨δ_lat, hδ_lat_pos, hδ_lat⟩ := hd_pos_fin
  let ε : ℝ :=
    min (d - (a₁ : ℝ))
      (min (|(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| - d) δ_lat) / 4
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have h1 : 0 < d - (a₁ : ℝ) := sub_pos.mpr hd_mem.1
    have h2 : 0 < |(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| - d := sub_pos.mpr hd_mem.2
    exact div_pos (lt_min h1 (lt_min h2 hδ_lat_pos)) (by norm_num)
  have hd_low : 4 * ε ≤ d - (a₁ : ℝ) := by
    have h1 : min (d - (a₁ : ℝ))
        (min (|(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| - d) δ_lat) ≤ d - (a₁ : ℝ) :=
      min_le_left _ _
    dsimp [ε]
    linarith
  have hd_high : 4 * ε ≤ |(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| - d := by
    have h1 : min (d - (a₁ : ℝ))
        (min (|(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| - d) δ_lat) ≤
        |(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| - d :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp [ε]
    linarith
  have hd_lat : ∀ z ∈ gapLattice a₁ a₂ q.den t, 4 * ε ≤ |d - z| := by
    intro z hz
    have h1 : min (d - (a₁ : ℝ))
        (min (|(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| - d) δ_lat) ≤ δ_lat :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 := hδ_lat z hz
    dsimp [ε]
    linarith
  obtain ⟨x₀, hx₀_gt⟩ := exists_nat_gt ((k_t / 2) * ((a₁ : ℝ) * (a₂ : ℝ)) ^ 2 / ε)
  let x_cut : ℕ := max 1 x₀
  -- Union of tDeltaSetAt for x < x_cut is finite!
  have hfin_below : (⋃ x ∈ Finset.range x_cut,
      tDeltaSetAt (ENNReal.ofReal t) (twoGenSemigroup a₁ a₂) x).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet (Finset.range x_cut)) fun x _ ↦ ?_
    rw [tDeltaSetAt_twoGenSemigroup_eq_pairDeltaSetAt ha₁ ha hcop]
    have hfin_len : (pairLengthSet (ENNReal.ofReal t) a₁ a₂ x).Finite :=
      (finite_pairFactorizations ha₁_pos ha₂_pos x).image _
    refine ((hfin_len.prod hfin_len).image fun p : ℝ × ℝ ↦ p.2 - p.1).subset ?_
    rintro gap ⟨l₁, hl₁, l₂, hl₂, _, _, rfl⟩
    exact ⟨(l₁, l₂), ⟨hl₁, hl₂⟩, rfl⟩
  have hsub_small :
      tDeltaSet (ENNReal.ofReal t) (twoGenSemigroup a₁ a₂) ∩ Ioo (d - ε) (d + ε) ⊆
        ⋃ x ∈ Finset.range x_cut,
          tDeltaSetAt (ENNReal.ofReal t) (twoGenSemigroup a₁ a₂) x := by
    rintro gap ⟨hmem_S, hmem_ioo⟩
    rw [mem_tDeltaSet_iff] at hmem_S
    rcases hmem_S with ⟨x, _, hx_gap⟩
    by_cases hx_lt : x < x_cut
    · exact Set.mem_biUnion (Finset.mem_range.mpr hx_lt) hx_gap
    · push Not at hx_lt
      exfalso
      have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left 1 x₀)) hx_lt
      have hx_gt_x₀ : (x₀ : ℝ) ≤ (x : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_max_right 1 x₀) hx_lt)
      have hx_large : (k_t / 2) * ((a₁ : ℝ) * (a₂ : ℝ)) ^ 2 / (x : ℝ) < ε := by
        have h1 : (k_t / 2) * ((a₁ : ℝ) * (a₂ : ℝ)) ^ 2 < (x₀ : ℝ) * ε :=
          (div_lt_iff₀ hε_pos).mp hx₀_gt
        have h2 : (x₀ : ℝ) * ε ≤ (x : ℝ) * ε := mul_le_mul_of_nonneg_right hx_gt_x₀ hε_pos.le
        exact (div_lt_iff₀ (Nat.cast_pos.mpr hx_pos)).mpr (by linarith)
      have hdisj := disjoint_tDeltaSetAt_Ioo_of_quad_bound ha₁ ha hcop ht hrat
        (half_pos hk_pos) hquad_mu hε_pos hd_low hd_high hd_lat hx_pos hx_large
      exact Set.disjoint_left.mp hdisj hx_gap hmem_ioo
  have hfin_inter :
      (tDeltaSet (ENNReal.ofReal t) (twoGenSemigroup a₁ a₂) ∩ Ioo (d - ε) (d + ε)).Finite :=
    hfin_below.subset hsub_small
  intro hacc
  let Fset : Set ℝ :=
    (tDeltaSet (ENNReal.ofReal t) (twoGenSemigroup a₁ a₂) ∩ Ioo (d - ε) (d + ε)) \ {d}
  have hF_closed : IsClosed Fset := (hfin_inter.sdiff).isClosed
  let U : Set ℝ := Ioo (d - ε) (d + ε) \ Fset
  have hU_open : IsOpen U := IsOpen.sdiff isOpen_Ioo hF_closed
  have hd_U : d ∈ U := ⟨⟨by linarith, by linarith⟩, fun h ↦ h.2 rfl⟩
  obtain ⟨y, ⟨hy_U, hy_S⟩, hy_ne⟩ := accPt_iff_nhds.mp hacc U (hU_open.mem_nhds hd_U)
  exact hy_U.2 ⟨⟨hy_S, hy_U.1⟩, hy_ne⟩

private lemma exists_mem_Ioo_notMem_finite {a b : ℝ} (hab : a < b) {S : Set ℝ} (hS : S.Finite) :
    ∃ d ∈ Ioo a b, d ∉ S := by
  let F := hS.toFinset
  let m : ℕ := F.card
  let pts : Fin (m + 1) → ℝ :=
    fun k ↦ a + ((k.1 + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * (b - a)
  have hinj : Function.Injective pts := by
    intro i j hij
    dsimp [pts] at hij
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul : ((i.1 + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) =
        ((j.1 + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) :=
      mul_right_cancel₀ hba (add_left_cancel hij)
    have hnum : ((i.1 + 1 : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) :=
      div_left_inj₀ hm2 |>.mp hmul
    have hnat : i.1 + 1 = j.1 + 1 := Nat.cast_injective hnum
    exact Fin.ext (by omega)
  let Pfin : Finset ℝ := Finset.univ.image pts
  have hcard : F.card < Pfin.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    omega
  obtain ⟨d, hd_P, hd_not_F⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_image] at hd_P
  rcases hd_P with ⟨k, _, rfl⟩
  refine ⟨pts k, ⟨?_, ?_⟩, fun hmem ↦ hd_not_F ((hS.mem_toFinset).mpr hmem)⟩
  · dsimp [pts]
    have hpos : 0 < ((k.1 + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * (b - a) :=
      mul_pos (by positivity) (sub_pos.mpr hab)
    linarith
  · dsimp [pts]
    have hlt1 : ((k.1 + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast (show k.1 + 1 < m + 2 by omega)
    have hmul : ((k.1 + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * (b - a) < 1 * (b - a) :=
      mul_lt_mul_of_pos_right hlt1 (sub_pos.mpr hab)
    linarith

/-- **Proposition 3** (`\label{edgecase}`, `paper.tex:L235-L237`): if $r_0(t)$ is rational and
$|a_1 a_2 P(t)| > a_1$, then $t$ is perspicacious. -/
theorem proposition_3_edgecase {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) {t : ℝ} (ht : 1 < t)
    (hrat : r0Real a₁ a₂ t ∈ Set.range ((↑) : ℚ → ℝ))
    (hslope : (a₁ : ℝ) < |(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t|) :
    IsPerspicacious a₁ a₂ t := by
  rcases hrat with ⟨q, hq_eq⟩
  have ha₁_pos : 0 < a₁ := lt_trans zero_lt_one ha₁
  let B : ℝ := |(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t|
  have hfin := finite_gapLattice_inter_Iic ha₁_pos ha q.pos ht B
  obtain ⟨d, hd_ioo, hd_not_in⟩ := exists_mem_Ioo_notMem_finite hslope hfin
  have hd_not_lat : d ∉ gapLattice a₁ a₂ q.den t :=
    fun hmem ↦ hd_not_in ⟨hmem, hd_ioo.2.le⟩
  have hnot_acc :=
    notMem_closure_tDeltaSet_of_notMem_gapLattice ha₁ ha hcop ht hq_eq.symm hd_ioo hd_not_lat
  refine ⟨ht, fun hsub ↦ hnot_acc ?_⟩
  -- Show d is an AccPt of Δ_t(S) from Icc 0 a₂ ⊆ closure Δ_t(S)
  have ha₂_r : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁_pos ha)
  have hprod_pos : (0 : ℝ) < (a₁ : ℝ) * (a₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr ha₁_pos) ha₂_r
  obtain ⟨hP_gt, hP_neg⟩ := slopeParam_bounds ha₁_pos ha ht
  have hB_lt_a₂ : B < (a₂ : ℝ) := by
    dsimp [B]
    rw [abs_of_neg (mul_neg_of_pos_of_neg hprod_pos hP_neg)]
    have h1 := mul_lt_mul_of_pos_right hP_gt hprod_pos
    have h2 : (-1 / (a₁ : ℝ)) * ((a₁ : ℝ) * (a₂ : ℝ)) = -(a₂ : ℝ) := by
      field_simp [(Nat.cast_pos.mpr ha₁_pos : (0 : ℝ) < a₁).ne']
    linarith
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := min (ε / 2) ((B - d) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hd_ioo.2))
  let y : ℝ := d + δ
  have hy_icc : y ∈ Icc (0 : ℝ) (a₂ : ℝ) := by
    refine ⟨?_, ?_⟩
    · dsimp [y]
      have ha₁_nonneg : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg a₁
      linarith [hd_ioo.1, ha₁_nonneg]
    · have hle : δ ≤ (B - d) / 2 := min_le_right _ _
      dsimp [y]
      linarith
  have hy_cl : y ∈ closure (tDeltaSet (ENNReal.ofReal t) (twoGenSemigroup a₁ a₂)) := hsub hy_icc
  obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp hy_cl (δ / 2) (half_pos hδ_pos)
  have hz_ball : z ∈ Metric.ball d ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Real.dist_eq] at hz_dist
    have hle_eps : δ ≤ ε / 2 := min_le_left _ _
    have hy_d : y - d = δ := by
      dsimp [y]
      ring
    have htri : |z - d| ≤ |z - y| + |y - d| := abs_sub_le z y d
    rw [abs_sub_comm y z] at hz_dist
    rw [hy_d, abs_of_pos hδ_pos] at htri
    linarith
  refine ⟨z, ⟨hball hz_ball, hz_mem⟩, ?_⟩
  intro hzd
  subst hzd
  rw [Real.dist_eq] at hz_dist
  have habs : |y - z| = δ := by
    dsimp [y]
    rw [add_sub_cancel_left, abs_of_pos hδ_pos]
  linarith [abs_lt.mp hz_dist]

/-- Inclusion $\mathcal{T} \subseteq \mathcal{P}$ (`paper.tex:L272, L435`). -/
theorem edgeCaseSet_subset_perspicaciousSet {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) :
    edgeCaseSet a₁ a₂ ⊆ perspicaciousSet a₁ a₂ := by
  intro t ht_mem
  rcases ht_mem with ⟨ht, hP, hrat⟩
  have ha₁_r : (0 : ℝ) < a₁ := Nat.cast_pos.mpr (lt_trans zero_lt_one ha₁)
  have ha₂_r : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans (lt_trans zero_lt_one ha₁) ha)
  have hslope : (a₁ : ℝ) < |(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| := by
    rw [abs_mul, abs_of_pos (mul_pos ha₁_r ha₂_r)]
    have h1 : (a₂ : ℝ) * (1 / (a₂ : ℝ)) < (a₂ : ℝ) * |slopeParam a₁ a₂ t| :=
      mul_lt_mul_of_pos_left hP ha₂_r
    have h2 : (a₂ : ℝ) * (1 / (a₂ : ℝ)) = 1 := by field_simp [ha₂_r.ne']
    rw [h2] at h1
    have h3 := mul_lt_mul_of_pos_left h1 ha₁_r
    linarith
  exact proposition_3_edgecase ha₁ ha hcop ht hrat hslope


end Papers.arxiv_2404_02310
