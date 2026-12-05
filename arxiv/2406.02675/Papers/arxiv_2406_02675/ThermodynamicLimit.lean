module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Watanabe, "On perturbation around
   closed exclusion processes", arXiv:2406.02675 (v1), https://arxiv.org/abs/2406.02675v1, DOI:
   https://doi.org/10.21468/SciPostPhys.17.3.092. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02675.KinkLocalization

/-!
# Bulk Density Thermodynamic Limit of the Open ASEP-LK (`arXiv:2406.02675v1`, Section 4.2)

Genuine thermodynamic-limit convergence of the cumulative sector-weight tail ratio (Section 4.2,
eq. (4.25)) and of the leading-order stationary single-site particle number density
$\langle \tau_i \rangle$ of the open ASEP with Langmuir kinetics to the step profile
$\rho(x) \in \{0, 1\}$ with domain wall at
$x_d = (\Omega_b - \alpha + \beta) / (\Omega_a + \Omega_b)$
(eqs. (4.25)--(4.27), Figures 3--4), for all $0 \le q < 1$:

- `tendsto_openASEPLK_tailRatio_of_lt_domainWallPos` and
  `tendsto_openASEPLK_tailRatio_of_domainWallPos_lt`: convergence of the cumulative sector-weight
  tail ratio $\big(\sum_{N = L - i(L)}^L p_N\big) / \big(\sum_{N = 0}^L p_N\big)$ to $0$ for
  $x < x_d$ and to $1$ for $x_d < x$.
- `tendsto_siteOccupation_openASEPLK_of_lt_domainWallPos` and
  `tendsto_siteOccupation_openASEPLK_of_domainWallPos_lt`: convergence of the genuine single-site
  density `siteOccupation` of `leadingStationaryState` to $0$ ($x < x_d$) and $1$ ($x_d < x$) for
  all $0 \le q < 1$.
- `tendsto_siteOccupation_openASEPLK_lowDensity` and
  `tendsto_siteOccupation_openASEPLK_highDensity`: bulk low-density ($\alpha + \Omega_a < \beta$)
  and high-density ($\beta < \alpha - \Omega_b$) phase-diagram corollaries (Figure 4).
-/

namespace Papers.arxiv_2406_02675

public section

/-! ### Uniform step-ratio bounds and geometric tail/head estimates -/

private theorem openASEPLK_stepRatio_upper_uniform {q Ωa Ωb α β : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hΩa : 0 ≤ Ωa) (hΩb : 0 ≤ Ωb) (hα : 0 ≤ α) (hβ : 0 < β)
    {L N N₀ : ℕ} (hL : 2 ≤ L) (hN0 : N₀ ≤ N) (hNL : N ≤ L - 1)
    (hden_pos :
      0 < β * (1 - q ^ N₀) + Ωb * ((N₀ : ℝ) / (L : ℝ)) * (1 - q ^ L) - Ωb / (L : ℝ)) :
    (sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) L -
      sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) N) /
    sectorDesorptionRate L (closedASEPStationary L q)
      (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) (N + 1) ≤
      (α + Ωa * (((L - N₀ : ℕ) : ℝ) / (L : ℝ)) + Ωa / (L : ℝ)) /
        (β * (1 - q ^ N₀) + Ωb * ((N₀ : ℝ) / (L : ℝ)) * (1 - q ^ L) - Ωb / (L : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqL_pos : 0 < 1 - q ^ L := sub_pos.mpr (pow_lt_one₀ hq0 hq1 (by omega : L ≠ 0))
  have hB_pos :
      0 < sectorDesorptionRate L (closedASEPStationary L q)
        (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) (N + 1) :=
    openASEPLK_sectorDesorptionRate_pos hL (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      hq0 (div_nonneg hΩb hLpos.le) hβ
  have hnum_id :
      (1 - q ^ L) *
        (sectorAdsorptionRate L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) L -
          sectorAdsorptionRate L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) N) =
      α * (1 - q ^ (L - N)) +
        (Ωa / (L : ℝ)) * ((((L - N : ℕ) : ℝ) - 1) * (1 - q ^ L) + q ^ (L - N) - q ^ N) := by
    rw [openASEPLK_sectorAdsorptionRate hL le_rfl (qBinom_pos_of_nonneg hq0 le_rfl).ne' hqL_pos.ne',
      openASEPLK_sectorAdsorptionRate hL (by omega)
        (qBinom_pos_of_nonneg hq0 (by omega)).ne' hqL_pos.ne',
      Nat.sub_self, pow_zero, ← sub_div, mul_div_cancel₀ _ hqL_pos.ne',
      Nat.cast_sub (by omega : N ≤ L)]
    ring
  have hden_id :
      (1 - q ^ L) *
        sectorDesorptionRate L (closedASEPStationary L q)
          (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) (N + 1) =
      β * (1 - q ^ (N + 1)) +
        (Ωb / (L : ℝ)) * ((N : ℝ) * (1 - q ^ L) + q ^ (N + 1) - q ^ (L - (N + 1))) := by
    rw [openASEPLK_sectorDesorptionRate hL (by omega)
        (qBinom_pos_of_nonneg hq0 (by omega)).ne' hqL_pos.ne',
      mul_div_cancel₀ _ hqL_pos.ne', Nat.cast_add, Nat.cast_one]
    ring
  have hnum_le :
      (1 - q ^ L) *
        (sectorAdsorptionRate L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) L -
          sectorAdsorptionRate L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) N) ≤
      α + Ωa * (((L - N₀ : ℕ) : ℝ) / (L : ℝ)) + Ωa / (L : ℝ) := by
    rw [hnum_id]
    have h1 : α * (1 - q ^ (L - N)) ≤ α := by nlinarith [pow_nonneg hq0 (L - N)]
    have hLN_le : ((L - N : ℕ) : ℝ) ≤ ((L - N₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_left hN0 L
    have hLN_ge1 : (1 : ℝ) ≤ ((L - N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L - N)
    have hq_le1 : q ^ (L - N) ≤ 1 := pow_le_one₀ hq0 hq1.le
    have hqN_nn : 0 ≤ q ^ N := pow_nonneg hq0 N
    have h2 : (((L - N : ℕ) : ℝ) - 1) * (1 - q ^ L) + q ^ (L - N) - q ^ N ≤
        ((L - N₀ : ℕ) : ℝ) + 1 := by
      have hsub_le : (((L - N : ℕ) : ℝ) - 1) * (1 - q ^ L) ≤ ((L - N : ℕ) : ℝ) - 1 := by
        nlinarith [pow_nonneg hq0 L]
      linarith
    have ha_nn : 0 ≤ Ωa / (L : ℝ) := div_nonneg hΩa hLpos.le
    have h3 : (Ωa / (L : ℝ)) * ((((L - N : ℕ) : ℝ) - 1) * (1 - q ^ L) + q ^ (L - N) - q ^ N) ≤
        (Ωa / (L : ℝ)) * (((L - N₀ : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_left h2 ha_nn
    have h4 : (Ωa / (L : ℝ)) * (((L - N₀ : ℕ) : ℝ) + 1) =
        Ωa * (((L - N₀ : ℕ) : ℝ) / (L : ℝ)) + Ωa / (L : ℝ) := by ring
    linarith
  have hden_ge :
      β * (1 - q ^ N₀) + Ωb * ((N₀ : ℝ) / (L : ℝ)) * (1 - q ^ L) - Ωb / (L : ℝ) ≤
        (1 - q ^ L) *
          sectorDesorptionRate L (closedASEPStationary L q)
            (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) (N + 1) := by
    rw [hden_id]
    have hq_mono : q ^ (N + 1) ≤ q ^ N₀ := pow_le_pow_of_le_one hq0 hq1.le (by omega)
    have h1 : β * (1 - q ^ N₀) ≤ β * (1 - q ^ (N + 1)) := by nlinarith
    have hN_ge : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0
    have hq_le1 : q ^ (L - (N + 1)) ≤ 1 := pow_le_one₀ hq0 hq1.le
    have hqN1_nn : 0 ≤ q ^ (N + 1) := pow_nonneg hq0 (N + 1)
    have h2 : (N₀ : ℝ) * (1 - q ^ L) - 1 ≤
        (N : ℝ) * (1 - q ^ L) + q ^ (N + 1) - q ^ (L - (N + 1)) := by nlinarith
    have hb_nn : 0 ≤ Ωb / (L : ℝ) := div_nonneg hΩb hLpos.le
    have h3 := mul_le_mul_of_nonneg_left h2 hb_nn
    have h4 : (Ωb / (L : ℝ)) * ((N₀ : ℝ) * (1 - q ^ L) - 1) =
        Ωb * ((N₀ : ℝ) / (L : ℝ)) * (1 - q ^ L) - Ωb / (L : ℝ) := by ring
    linarith
  conv_lhs => rw [← mul_div_mul_left _ _ hqL_pos.ne']
  have hnum_nn : 0 ≤ α + Ωa * (((L - N₀ : ℕ) : ℝ) / (L : ℝ)) + Ωa / (L : ℝ) := by positivity
  exact (div_le_div_of_nonneg_right hnum_le (mul_pos hqL_pos hB_pos).le).trans
    (div_le_div_of_nonneg_left hnum_nn hden_pos hden_ge)

private theorem openASEPLK_stepRatio_lower_uniform {q Ωa Ωb α β : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hΩa : 0 ≤ Ωa) (hΩb : 0 ≤ Ωb) (hα : 0 ≤ α) (hβ : 0 < β)
    {L N N₁ : ℕ} (hL : 2 ≤ L) (hN1 : N ≤ N₁) (hN1L : N₁ ≤ L - 1) :
    (α * (1 - q ^ (L - N₁)) + Ωa * (((L - N₁ : ℕ) : ℝ) / (L : ℝ)) * (1 - q ^ L) -
      2 * (Ωa / (L : ℝ))) /
      (β + Ωb * ((N₁ : ℝ) / (L : ℝ)) + Ωb / (L : ℝ)) ≤
    (sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) L -
      sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) N) /
    sectorDesorptionRate L (closedASEPStationary L q)
      (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) (N + 1) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqL_pos : 0 < 1 - q ^ L := sub_pos.mpr (pow_lt_one₀ hq0 hq1 (by omega : L ≠ 0))
  have hB_pos :
      0 < sectorDesorptionRate L (closedASEPStationary L q)
        (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) (N + 1) :=
    openASEPLK_sectorDesorptionRate_pos hL (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      hq0 (div_nonneg hΩb hLpos.le) hβ
  have hnum_id :
      (1 - q ^ L) *
        (sectorAdsorptionRate L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) L -
          sectorAdsorptionRate L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) N) =
      α * (1 - q ^ (L - N)) +
        (Ωa / (L : ℝ)) * ((((L - N : ℕ) : ℝ) - 1) * (1 - q ^ L) + q ^ (L - N) - q ^ N) := by
    rw [openASEPLK_sectorAdsorptionRate hL le_rfl (qBinom_pos_of_nonneg hq0 le_rfl).ne' hqL_pos.ne',
      openASEPLK_sectorAdsorptionRate hL (by omega)
        (qBinom_pos_of_nonneg hq0 (by omega)).ne' hqL_pos.ne',
      Nat.sub_self, pow_zero, ← sub_div, mul_div_cancel₀ _ hqL_pos.ne',
      Nat.cast_sub (by omega : N ≤ L)]
    ring
  have hden_id :
      (1 - q ^ L) *
        sectorDesorptionRate L (closedASEPStationary L q)
          (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) (N + 1) =
      β * (1 - q ^ (N + 1)) +
        (Ωb / (L : ℝ)) * ((N : ℝ) * (1 - q ^ L) + q ^ (N + 1) - q ^ (L - (N + 1))) := by
    rw [openASEPLK_sectorDesorptionRate hL (by omega)
        (qBinom_pos_of_nonneg hq0 (by omega)).ne' hqL_pos.ne',
      mul_div_cancel₀ _ hqL_pos.ne', Nat.cast_add, Nat.cast_one]
    ring
  have hnum_ge :
      α * (1 - q ^ (L - N₁)) + Ωa * (((L - N₁ : ℕ) : ℝ) / (L : ℝ)) * (1 - q ^ L) -
        2 * (Ωa / (L : ℝ)) ≤
        (1 - q ^ L) *
          (sectorAdsorptionRate L (closedASEPStationary L q)
              (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) L -
            sectorAdsorptionRate L (closedASEPStationary L q)
              (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) N) := by
    rw [hnum_id]
    have hq_mono : q ^ (L - N) ≤ q ^ (L - N₁) := pow_le_pow_of_le_one hq0 hq1.le (by omega)
    have h1 : α * (1 - q ^ (L - N₁)) ≤ α * (1 - q ^ (L - N)) := by nlinarith
    have hLN_ge : ((L - N₁ : ℕ) : ℝ) ≤ ((L - N : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_left hN1 L
    have hqN_le1 : q ^ N ≤ 1 := pow_le_one₀ hq0 hq1.le
    have hqLN_nn : 0 ≤ q ^ (L - N) := pow_nonneg hq0 (L - N)
    have h1qL_le1 : 1 - q ^ L ≤ 1 := sub_le_self 1 (pow_nonneg hq0 L)
    have h2 : ((L - N₁ : ℕ) : ℝ) * (1 - q ^ L) - 2 ≤
        (((L - N : ℕ) : ℝ) - 1) * (1 - q ^ L) + q ^ (L - N) - q ^ N := by nlinarith
    have ha_nn : 0 ≤ Ωa / (L : ℝ) := div_nonneg hΩa hLpos.le
    have h3 := mul_le_mul_of_nonneg_left h2 ha_nn
    have h4 : (Ωa / (L : ℝ)) * (((L - N₁ : ℕ) : ℝ) * (1 - q ^ L) - 2) =
        Ωa * (((L - N₁ : ℕ) : ℝ) / (L : ℝ)) * (1 - q ^ L) - 2 * (Ωa / (L : ℝ)) := by ring
    linarith
  have hden_le :
      (1 - q ^ L) *
        sectorDesorptionRate L (closedASEPStationary L q)
          (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) (N + 1) ≤
      β + Ωb * ((N₁ : ℝ) / (L : ℝ)) + Ωb / (L : ℝ) := by
    rw [hden_id]
    have h1 : β * (1 - q ^ (N + 1)) ≤ β := by nlinarith [pow_nonneg hq0 (N + 1)]
    have hN_le : (N : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN1
    have hqN1_le1 : q ^ (N + 1) ≤ 1 := pow_le_one₀ hq0 hq1.le
    have hq_nn : 0 ≤ q ^ (L - (N + 1)) := pow_nonneg hq0 (L - (N + 1))
    have h2 : (N : ℝ) * (1 - q ^ L) + q ^ (N + 1) - q ^ (L - (N + 1)) ≤ (N₁ : ℝ) + 1 := by
      have : (N : ℝ) * (1 - q ^ L) ≤ (N : ℝ) := by nlinarith [pow_nonneg hq0 L]
      linarith
    have hb_nn : 0 ≤ Ωb / (L : ℝ) := div_nonneg hΩb hLpos.le
    have h3 := mul_le_mul_of_nonneg_left h2 hb_nn
    have h4 : (Ωb / (L : ℝ)) * ((N₁ : ℝ) + 1) =
        Ωb * ((N₁ : ℝ) / (L : ℝ)) + Ωb / (L : ℝ) := by ring
    linarith
  conv_rhs => rw [← mul_div_mul_left _ _ hqL_pos.ne']
  have hden_ub_pos : 0 < β + Ωb * ((N₁ : ℝ) / (L : ℝ)) + Ωb / (L : ℝ) := by positivity
  have hnum_nn : 0 ≤ (1 - q ^ L) *
      (sectorAdsorptionRate L (closedASEPStationary L q) (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) L -
        sectorAdsorptionRate L (closedASEPStationary L q)
          (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) N) := by
    have hS := closedASEPStationary_isSectorStationaryFamily_of_nonneg (L := L) hq0
    have hnorm := hS.normalized N (by omega)
    rw [stateInner_leftSectorVec] at hnorm
    refine mul_nonneg hqL_pos.le ?_
    rw [sectorAdsorptionRate_top hS, sectorAdsorptionRate_def]
    have h1 : (∑ j : Fin L, openASEPLKAlpha L α (Ωa / (L : ℝ)) 0 j) =
        ∑ s ∈ sectorFinset L N,
          closedASEPStationary L q N s * ∑ j : Fin L, openASEPLKAlpha L α (Ωa / (L : ℝ)) 0 j := by
      rw [← Finset.sum_mul, hnorm, one_mul]
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun s hs ↦ ?_
    have hcompl :
        (∑ j : Fin L, openASEPLKAlpha L α (Ωa / (L : ℝ)) 0 j) -
          (∑ j ∈ s, openASEPLKAlpha L α (Ωa / (L : ℝ)) 0 j) =
          ∑ j ∈ sᶜ, openASEPLKAlpha L α (Ωa / (L : ℝ)) 0 j :=
      (eq_sub_of_add_eq' (Finset.sum_add_sum_compl s _)).symm
    rw [← mul_sub, hcompl]
    refine mul_nonneg ?_ (Finset.sum_nonneg fun j _ ↦ ?_)
    · rw [closedASEPStationary_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_sectorFinset.mp hs)))]
      exact mul_nonneg (inv_nonneg.mpr (qBinom_pos_of_nonneg hq0 (by omega)).le)
        (by rw [asepUnnormWeight_def]; exact pow_nonneg hq0 _)
    · rw [openASEPLKAlpha_apply]; split_ifs <;> positivity
  exact (div_le_div_of_nonneg_right hnum_ge hden_ub_pos.le).trans
    (div_le_div_of_nonneg_left hnum_nn (mul_pos hqL_pos hB_pos) hden_le)

private theorem geometric_tail_upper {p : ℕ → ℝ} {N₀ M L : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hN0M : N₀ ≤ M) (hML : M ≤ L)
    (hp_nn : ∀ N ≤ L, 0 ≤ p N)
    (hstep : ∀ N, N₀ ≤ N → N < L → p (N + 1) ≤ μ * p N)
    (hZ_pos : 0 < ∑ N ∈ Finset.range (L + 1), p N) :
    (∑ N ∈ Finset.Icc M L, p N) / (∑ N ∈ Finset.range (L + 1), p N) ≤
      μ ^ (M - N₀) / (1 - μ) := by
  have hpow : ∀ k, N₀ + k ≤ L → p (N₀ + k) ≤ μ ^ k * p N₀ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := hstep (N₀ + k) (by omega) (by omega)
      have h2 := ih (by omega)
      calc
        p (N₀ + (k + 1)) = p (N₀ + k + 1) := by ring_nf
        _ ≤ μ * p (N₀ + k) := h1
        _ ≤ μ * (μ ^ k * p N₀) := mul_le_mul_of_nonneg_left h2 hμ0
        _ = μ ^ (k + 1) * p N₀ := by rw [pow_succ']; ring
  have hsum_tail : ∑ N ∈ Finset.Icc M L, p N ≤ (μ ^ (M - N₀) / (1 - μ)) * p N₀ := by
    have hbij :
        ∑ N ∈ Finset.Icc M L, p N = ∑ j ∈ Finset.range (L - M + 1), p (M + j) := by
      refine Finset.sum_bij (fun N _ ↦ N - M) ?_ ?_ ?_ ?_
      · intro N hN; rw [Finset.mem_Icc] at hN; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨M + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro N hN; rw [Finset.mem_Icc] at hN; congr 1; omega
    rw [hbij]
    have hterm : ∀ j ∈ Finset.range (L - M + 1), p (M + j) ≤ μ ^ (M - N₀ + j) * p N₀ := by
      intro j hj
      rw [Finset.mem_range] at hj
      have heq : M + j = N₀ + (M - N₀ + j) := by omega
      rw [heq]; exact hpow (M - N₀ + j) (by omega)
    calc
      ∑ j ∈ Finset.range (L - M + 1), p (M + j)
        ≤ ∑ j ∈ Finset.range (L - M + 1), μ ^ (M - N₀ + j) * p N₀ := Finset.sum_le_sum hterm
      _ = (μ ^ (M - N₀) * ∑ j ∈ Finset.range (L - M + 1), μ ^ j) * p N₀ := by
          rw [← Finset.sum_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ pow_add μ (M - N₀) j
      _ ≤ (μ ^ (M - N₀) / (1 - μ)) * p N₀ := by
          refine mul_le_mul_of_nonneg_right ?_ (hp_nn N₀ (by omega))
          rw [geom_sum_eq hμ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
          have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
          calc
            μ ^ (M - N₀) * ((1 - μ ^ (L - M + 1)) / (1 - μ))
              ≤ μ ^ (M - N₀) * (1 / (1 - μ)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hμ0 _)) h1μ.le)
                  (pow_nonneg hμ0 _)
            _ = μ ^ (M - N₀) / (1 - μ) := by ring
  have hpN0_le_Z : p N₀ ≤ ∑ N ∈ Finset.range (L + 1), p N :=
    Finset.single_le_sum (fun N hN ↦ hp_nn N (Nat.le_of_lt_succ (Finset.mem_range.mp hN)))
      (Finset.mem_range.mpr (by omega))
  rw [div_le_iff₀ hZ_pos]
  exact hsum_tail.trans
    (mul_le_mul_of_nonneg_left hpN0_le_Z (div_nonneg (pow_nonneg hμ0 _) (sub_pos.mpr hμ1).le))

private theorem geometric_head_upper {p : ℕ → ℝ} {M N₁ L : ℕ} {lam : ℝ}
    (hlam : 1 < lam) (hMN1 : M ≤ N₁) (hN1L : N₁ ≤ L)
    (hp_nn : ∀ N ≤ L, 0 ≤ p N)
    (hstep : ∀ N, N < N₁ → lam * p N ≤ p (N + 1))
    (hZ_pos : 0 < ∑ N ∈ Finset.range (L + 1), p N) :
    (∑ N ∈ Finset.range M, p N) / (∑ N ∈ Finset.range (L + 1), p N) ≤
      (lam⁻¹) ^ (N₁ - M) / (lam - 1) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hinv0 : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam0.le
  have hinv1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hstep_inv : ∀ N, N < N₁ → p N ≤ lam⁻¹ * p (N + 1) := fun N hN ↦ by
    have := mul_le_mul_of_nonneg_left (hstep N hN) hinv0
    rwa [← mul_assoc, inv_mul_cancel₀ hlam0.ne', one_mul] at this
  have hpow : ∀ k, k ≤ N₁ → p (N₁ - k) ≤ (lam⁻¹) ^ k * p N₁ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := hstep_inv (N₁ - (k + 1)) (by omega)
      have h2 := ih (by omega)
      have heq : N₁ - (k + 1) + 1 = N₁ - k := by omega
      rw [heq] at h1
      calc
        p (N₁ - (k + 1)) ≤ lam⁻¹ * p (N₁ - k) := h1
        _ ≤ lam⁻¹ * ((lam⁻¹) ^ k * p N₁) := mul_le_mul_of_nonneg_left h2 hinv0
        _ = (lam⁻¹) ^ (k + 1) * p N₁ := by rw [pow_succ']; ring
  have hsum_head : ∑ N ∈ Finset.range M, p N ≤ ((lam⁻¹) ^ (N₁ - M) / (lam - 1)) * p N₁ := by
    have hbij :
        ∑ N ∈ Finset.range M, p N = ∑ j ∈ Finset.range M, p (N₁ - (N₁ - M + 1 + j)) := by
      refine Finset.sum_bij (fun N _ ↦ M - 1 - N) ?_ ?_ ?_ ?_
      · intro N hN; rw [Finset.mem_range] at hN ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨M - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro N hN; rw [Finset.mem_range] at hN; congr 1; omega
    rw [hbij]
    have hterm : ∀ j ∈ Finset.range M,
        p (N₁ - (N₁ - M + 1 + j)) ≤ (lam⁻¹) ^ (N₁ - M + 1 + j) * p N₁ := fun j hj ↦
      hpow _ (by rw [Finset.mem_range] at hj; omega)
    calc
      ∑ j ∈ Finset.range M, p (N₁ - (N₁ - M + 1 + j))
        ≤ ∑ j ∈ Finset.range M, (lam⁻¹) ^ (N₁ - M + 1 + j) * p N₁ := Finset.sum_le_sum hterm
      _ = ((lam⁻¹) ^ (N₁ - M) * (lam⁻¹ * ∑ j ∈ Finset.range M, (lam⁻¹) ^ j)) * p N₁ := by
          rw [← Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by
            rw [pow_add, pow_add, pow_one]; ring
      _ ≤ ((lam⁻¹) ^ (N₁ - M) / (lam - 1)) * p N₁ := by
          refine mul_le_mul_of_nonneg_right ?_ (hp_nn N₁ hN1L)
          rw [geom_sum_eq hinv1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
          have h1inv : 0 < 1 - lam⁻¹ := sub_pos.mpr hinv1
          have hle1 : (1 - (lam⁻¹) ^ M) / (1 - lam⁻¹) ≤ 1 / (1 - lam⁻¹) :=
            div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hinv0 _)) h1inv.le
          have hid : lam⁻¹ * (1 / (1 - lam⁻¹)) = 1 / (lam - 1) := by
            have hlam1 : lam - 1 ≠ 0 := (sub_pos.mpr hlam).ne'
            have h1inv_ne : 1 - lam⁻¹ ≠ 0 := h1inv.ne'
            field_simp [hlam0.ne', hlam1, h1inv_ne]
          calc
            (lam⁻¹) ^ (N₁ - M) * (lam⁻¹ * ((1 - (lam⁻¹) ^ M) / (1 - lam⁻¹)))
              ≤ (lam⁻¹) ^ (N₁ - M) * (lam⁻¹ * (1 / (1 - lam⁻¹))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hle1 hinv0) (pow_nonneg hinv0 _)
            _ = (lam⁻¹) ^ (N₁ - M) / (lam - 1) := by rw [hid]; ring
  have hpN1_le_Z : p N₁ ≤ ∑ N ∈ Finset.range (L + 1), p N :=
    Finset.single_le_sum (fun N hN ↦ hp_nn N (Nat.le_of_lt_succ (Finset.mem_range.mp hN)))
      (Finset.mem_range.mpr (by omega))
  rw [div_le_iff₀ hZ_pos]
  exact hsum_head.trans
    (mul_le_mul_of_nonneg_left hpN1_le_Z (div_nonneg (pow_nonneg hinv0 _) (sub_pos.mpr hlam).le))

/-! ### Section 4.2, eq. (4.25): Cumulative sector-weight tail-ratio limits -/

/-- Genuine thermodynamic limit of the open ASEP-LK cumulative sector-weight tail ratio
(Section 4.2, eq. (4.25)) to the left of the domain wall ($x < x_d$) for all $0 \le q < 1$:
along any $i(L) / L \to x$ with $0 < x < 1$ and $x < x_d$,
$\big(\sum_{N = L - i(L)}^L p_N\big) / \big(\sum_{N = 0}^L p_N\big) \to 0$. -/
theorem tendsto_openASEPLK_tailRatio_of_lt_domainWallPos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {Ωa Ωb α β x : ℝ} (hΩa : 0 ≤ Ωa) (hΩb : 0 ≤ Ωb) (hΩ : 0 < Ωa + Ωb)
    (hα : 0 ≤ α) (hβ : 0 < β) (hx0 : 0 < x) (hx1 : x < 1)
    (hxd : x < domainWallPos Ωa Ωb α β) {i : ℕ → ℕ}
    (hx : Filter.Tendsto (fun L : ℕ ↦ (i L : ℝ) / (L : ℝ)) Filter.atTop (nhds x)) :
    Filter.Tendsto
      (fun L : ℕ ↦
        (∑ N ∈ Finset.Icc (L - i L) L,
          sectorWeight L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) N) /
        (∑ N ∈ Finset.range (L + 1),
          sectorWeight L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) N))
      Filter.atTop (nhds 0) := by
  let x' := (x + min 1 (domainWallPos Ωa Ωb α β)) / 2
  have hx_lt_x' : x < x' := by dsimp only [x']; linarith [lt_min hx1 hxd]
  have hx'_pos : 0 < x' := hx0.trans hx_lt_x'
  have hx'_lt1 : x' < 1 := by dsimp only [x']; linarith [min_le_left 1 (domainWallPos Ωa Ωb α β)]
  have hx'_ltxd : x' < domainWallPos Ωa Ωb α β := by
    dsimp only [x']; linarith [min_le_right 1 (domainWallPos Ωa Ωb α β)]
  have hden'_pos : 0 < Ωb * (1 - x') + β := by nlinarith
  have hr'_lt1 : openASEPLKAsymptoticRatio Ωa Ωb α β x' < 1 :=
    (openASEPLKAsymptoticRatio_lt_one_iff hΩ hden'_pos).mpr hx'_ltxd
  let μ := (openASEPLKAsymptoticRatio Ωa Ωb α β x' + 1) / 2
  have hμ_pos : 0 < μ := by
    have hr'_nn : 0 ≤ openASEPLKAsymptoticRatio Ωa Ωb α β x' := by
      rw [openASEPLKAsymptoticRatio_def]; exact div_nonneg (by nlinarith) hden'_pos.le
    dsimp only [μ]; linarith
  have hμ_lt1 : μ < 1 := by dsimp only [μ]; linarith
  have hr'_lt_μ : openASEPLKAsymptoticRatio Ωa Ωb α β x' < μ := by dsimp only [μ]; linarith
  let N₀ : ℕ → ℕ := fun L ↦ L - ⌊x' * (L : ℝ)⌋₊
  have hN0_ratio :
      Filter.Tendsto (fun L : ℕ ↦ (N₀ L : ℝ) / (L : ℝ)) Filter.atTop (nhds (1 - x')) := by
    have hfl :
        Filter.Tendsto (fun L : ℕ ↦ (⌊x' * (L : ℝ)⌋₊ : ℝ) / (L : ℝ)) Filter.atTop (nhds x') := by
      have hinv : Filter.Tendsto (fun L : ℕ ↦ x' - (L : ℝ)⁻¹) Filter.atTop (nhds x') := by
        simpa [sub_zero] using (tendsto_const_nhds (x := x')).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : x' * (L : ℝ) - 1 ≤ (⌊x' * (L : ℝ)⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
        rw [le_div_iff₀ hLpos]; field_simp [hLpos.ne']; linarith
      · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : (⌊x' * (L : ℝ)⌋₊ : ℝ) ≤ x' * (L : ℝ) :=
          Nat.floor_le (mul_nonneg hx'_pos.le hLpos.le)
        exact (div_le_iff₀ hLpos).mpr h1
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hfl).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : ⌊x' * (L : ℝ)⌋₊ ≤ L := Nat.floor_le_of_le (by nlinarith)
    dsimp only [N₀]
    rw [Nat.cast_sub hle, sub_div, div_self hLpos.ne']
  have hN0_top : Filter.Tendsto N₀ Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro b
    have hlim : Filter.Tendsto (fun L : ℕ ↦ ((1 - x') / 2) * (L : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
    filter_upwards [hN0_ratio.eventually (Ioi_mem_nhds (by linarith : (1 - x') / 2 < 1 - x')),
      hlim.eventually_ge_atTop (b : ℝ), Filter.eventually_ge_atTop 1] with L h1 h2 hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge : ((1 - x') / 2) * (L : ℝ) ≤ (N₀ L : ℝ) := (le_div_iff₀ hLpos).mp h1.le
    exact Nat.cast_le.mp (h2.trans hge)
  have hLN0_ratio :
      Filter.Tendsto (fun L : ℕ ↦ (((L - N₀ L : ℕ) : ℝ) / (L : ℝ))) Filter.atTop (nhds x') := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hN0_ratio
    rw [sub_sub_cancel] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : N₀ L ≤ L := Nat.sub_le _ _
    rw [Nat.cast_sub hle, sub_div, div_self hLpos.ne']
  have hinv_zero : Filter.Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hqL_zero : Filter.Tendsto (fun L : ℕ ↦ q ^ L) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hqN0_zero : Filter.Tendsto (fun L : ℕ ↦ q ^ (N₀ L)) Filter.atTop (nhds 0) :=
    hqL_zero.comp hN0_top
  have hden_lim :
      Filter.Tendsto
        (fun L : ℕ ↦
          β * (1 - q ^ (N₀ L)) + Ωb * ((N₀ L : ℝ) / (L : ℝ)) * (1 - q ^ L) - Ωb / (L : ℝ))
        Filter.atTop (nhds (Ωb * (1 - x') + β)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hqN0_zero).const_mul β
    have h2 := (hN0_ratio.const_mul Ωb).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hqL_zero)
    have h3 : Filter.Tendsto (fun L : ℕ ↦ Ωb / (L : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv_zero.const_mul Ωb
    have htot := (h1.add h2).sub h3
    have heq : β * (1 - 0) + Ωb * (1 - x') * (1 - 0) - 0 = Ωb * (1 - x') + β := by ring
    rwa [heq] at htot
  have hnum_lim :
      Filter.Tendsto
        (fun L : ℕ ↦ α + Ωa * (((L - N₀ L : ℕ) : ℝ) / (L : ℝ)) + Ωa / (L : ℝ))
        Filter.atTop (nhds (Ωa * x' + α)) := by
    have h1 := (tendsto_const_nhds (x := α)).add (hLN0_ratio.const_mul Ωa)
    have h2 : Filter.Tendsto (fun L : ℕ ↦ Ωa / (L : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv_zero.const_mul Ωa
    have htot := h1.add h2
    have heq : α + Ωa * x' + 0 = Ωa * x' + α := by ring
    rwa [heq] at htot
  have hbound_lim :
      Filter.Tendsto
        (fun L : ℕ ↦
          (α + Ωa * (((L - N₀ L : ℕ) : ℝ) / (L : ℝ)) + Ωa / (L : ℝ)) /
            (β * (1 - q ^ (N₀ L)) + Ωb * ((N₀ L : ℝ) / (L : ℝ)) * (1 - q ^ L) - Ωb / (L : ℝ)))
        Filter.atTop (nhds (openASEPLKAsymptoticRatio Ωa Ωb α β x')) := by
    rw [openASEPLKAsymptoticRatio_def]
    exact (hnum_lim.div hden_lim hden'_pos.ne').congr fun _ ↦ rfl
  have hgap_top : Filter.Tendsto (fun L : ℕ ↦ (L - i L) - N₀ L) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro b
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hmid : x < (x + x') / 2 := by linarith
    have hlim : Filter.Tendsto (fun L : ℕ ↦ ((x' - x) / 2) * (L : ℝ) - 1)
        Filter.atTop Filter.atTop :=
      (Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop).atTop_add
        tendsto_const_nhds
    filter_upwards [hx.eventually (Iio_mem_nhds hmid), hlim.eventually_ge_atTop (b : ℝ),
      Filter.eventually_ge_atTop 1] with L h1 h2 hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hi_le : (i L : ℝ) ≤ ((x + x') / 2) * (L : ℝ) := (div_le_iff₀ hLpos).mp h1.le
    have hfl_ge : x' * (L : ℝ) - 1 ≤ (⌊x' * (L : ℝ)⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
    have hfl_le : ⌊x' * (L : ℝ)⌋₊ ≤ L := Nat.floor_le_of_le (by nlinarith)
    have hi_leL : i L ≤ L := Nat.cast_le.mp (hi_le.trans (by nlinarith))
    have hsub_ge : (b : ℝ) ≤ ((⌊x' * (L : ℝ)⌋₊ : ℝ) - (i L : ℝ)) := by linarith
    have hi_le_fl : i L ≤ ⌊x' * (L : ℝ)⌋₊ := Nat.cast_le (α := ℝ).mp (by linarith)
    have heq : (L - i L) - N₀ L = ⌊x' * (L : ℝ)⌋₊ - i L := by dsimp only [N₀]; omega
    rw [heq]
    exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_sub hi_le_fl]; linarith)
  have hupper_lim :
      Filter.Tendsto (fun L : ℕ ↦ μ ^ ((L - i L) - N₀ L) / (1 - μ)) Filter.atTop (nhds 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hμ_pos.le hμ_lt1).comp hgap_top).div_const
      (1 - μ)
    simpa [zero_div] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_nn : 0 ≤ Ωa / (L : ℝ) := div_nonneg hΩa hLpos.le
    have hb_nn : 0 ≤ Ωb / (L : ℝ) := div_nonneg hΩb hLpos.le
    have hZ_pos := openASEPLK_sum_sectorWeight_pos hL hq0 hα ha_nn hb_nn hβ
    refine div_nonneg (Finset.sum_nonneg fun N hN ↦ ?_) hZ_pos.le
    exact openASEPLK_sectorWeight_nonneg hL (Finset.mem_Icc.mp hN).2 hq0 hα ha_nn hb_nn hβ
  · filter_upwards [Filter.eventually_ge_atTop 2,
      hden_lim.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < Ωb * (1 - x') + β)),
      hbound_lim.eventually (Iio_mem_nhds hr'_lt_μ),
      hgap_top.eventually_ge_atTop 1,
      hx.eventually (Iio_mem_nhds hx_lt_x')] with L hL hden_pos hbound hgap hxi
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_nn : 0 ≤ Ωa / (L : ℝ) := div_nonneg hΩa hLpos.le
    have hb_nn : 0 ≤ Ωb / (L : ℝ) := div_nonneg hΩb hLpos.le
    have hZ_pos := openASEPLK_sum_sectorWeight_pos hL hq0 hα ha_nn hb_nn hβ
    have hN0_le : N₀ L ≤ L - i L := by omega
    refine geometric_tail_upper hμ_pos.le hμ_lt1 hN0_le (Nat.sub_le _ _)
      (fun N hNL ↦ openASEPLK_sectorWeight_nonneg hL hNL hq0 hα ha_nn hb_nn hβ) ?_ hZ_pos
    intro N hN_ge hN_lt
    rw [sectorWeight_succ]
    have hstep_le :=
      (openASEPLK_stepRatio_upper_uniform hq0 hq1 hΩa hΩb hα hβ hL (N := N) hN_ge (by omega)
        hden_pos).trans hbound.le
    have hpN_nn := openASEPLK_sectorWeight_nonneg hL (N := N) (by omega) hq0 hα ha_nn hb_nn hβ
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hstep_le hpN_nn

/-- Genuine thermodynamic limit of the open ASEP-LK cumulative sector-weight tail ratio
(Section 4.2, eq. (4.25)) to the right of the domain wall ($x_d < x$) for all $0 \le q < 1$:
along any $i(L) / L \to x$ with $0 < x < 1$ and $x_d < x$,
$\big(\sum_{N = L - i(L)}^L p_N\big) / \big(\sum_{N = 0}^L p_N\big) \to 1$. -/
theorem tendsto_openASEPLK_tailRatio_of_domainWallPos_lt {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {Ωa Ωb α β x : ℝ} (hΩa : 0 ≤ Ωa) (hΩb : 0 ≤ Ωb) (hΩ : 0 < Ωa + Ωb)
    (hα : 0 ≤ α) (hβ : 0 < β) (hx0 : 0 < x) (hx1 : x < 1)
    (hxd : domainWallPos Ωa Ωb α β < x) {i : ℕ → ℕ}
    (hx : Filter.Tendsto (fun L : ℕ ↦ (i L : ℝ) / (L : ℝ)) Filter.atTop (nhds x)) :
    Filter.Tendsto
      (fun L : ℕ ↦
        (∑ N ∈ Finset.Icc (L - i L) L,
          sectorWeight L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) N) /
        (∑ N ∈ Finset.range (L + 1),
          sectorWeight L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) N))
      Filter.atTop (nhds 1) := by
  let x' := (max 0 (domainWallPos Ωa Ωb α β) + x) / 2
  have hx'_lt_x : x' < x := by dsimp only [x']; linarith [max_lt hx0 hxd]
  have hx'_pos : 0 < x' := by dsimp only [x']; linarith [le_max_left 0 (domainWallPos Ωa Ωb α β)]
  have hx'_lt1 : x' < 1 := hx'_lt_x.trans hx1
  have hxd_lt_x' : domainWallPos Ωa Ωb α β < x' := by
    dsimp only [x']; linarith [le_max_right 0 (domainWallPos Ωa Ωb α β)]
  have hden'_pos : 0 < Ωb * (1 - x') + β := by nlinarith
  have h1_lt_r' : 1 < openASEPLKAsymptoticRatio Ωa Ωb α β x' :=
    (one_lt_openASEPLKAsymptoticRatio_iff hΩ hden'_pos).mpr hxd_lt_x'
  let lam := (1 + openASEPLKAsymptoticRatio Ωa Ωb α β x') / 2
  have h1_lt_lam : 1 < lam := by dsimp only [lam]; linarith
  have hlam_lt_r' : lam < openASEPLKAsymptoticRatio Ωa Ωb α β x' := by dsimp only [lam]; linarith
  let N₁ : ℕ → ℕ := fun L ↦ L - ⌈x' * (L : ℝ)⌉₊
  have hceil_ratio :
      Filter.Tendsto (fun L : ℕ ↦ (⌈x' * (L : ℝ)⌉₊ : ℝ) / (L : ℝ)) Filter.atTop (nhds x') := by
    have hup : Filter.Tendsto (fun L : ℕ ↦ x' + (L : ℝ)⁻¹) Filter.atTop (nhds x') := by
      simpa [add_zero] using (tendsto_const_nhds (x := x')).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (le_div_iff₀ hLpos).mpr (Nat.le_ceil _)
    · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (⌈x' * (L : ℝ)⌉₊ : ℝ) ≤ x' * (L : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg hx'_pos.le hLpos.le)).le
      rw [div_le_iff₀ hLpos]; field_simp [hLpos.ne']; linarith
  have hN1_ratio :
      Filter.Tendsto (fun L : ℕ ↦ (N₁ L : ℝ) / (L : ℝ)) Filter.atTop (nhds (1 - x')) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hceil_ratio).congr' ?_
    filter_upwards [hceil_ratio.eventually (Iio_mem_nhds hx'_lt1),
      Filter.eventually_ge_atTop 1] with L h1 hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : ⌈x' * (L : ℝ)⌉₊ ≤ L := Nat.cast_le.mp ((div_le_one hLpos).mp h1.le)
    dsimp only [N₁]
    rw [Nat.cast_sub hle, sub_div, div_self hLpos.ne']
  have hLN1_ratio :
      Filter.Tendsto (fun L : ℕ ↦ (((L - N₁ L : ℕ) : ℝ) / (L : ℝ))) Filter.atTop (nhds x') := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hN1_ratio
    rw [sub_sub_cancel] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_sub (Nat.sub_le _ _), sub_div, div_self hLpos.ne']
  have hLN1_top : Filter.Tendsto (fun L : ℕ ↦ L - N₁ L) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro b
    have hlim : Filter.Tendsto (fun L : ℕ ↦ (x' / 2) * (L : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
    filter_upwards [hLN1_ratio.eventually (Ioi_mem_nhds (by linarith : x' / 2 < x')),
      hlim.eventually_ge_atTop (b : ℝ), Filter.eventually_ge_atTop 1] with L h1 h2 hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Nat.cast_le.mp (h2.trans ((le_div_iff₀ hLpos).mp h1.le))
  have hinv_zero : Filter.Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hqL_zero : Filter.Tendsto (fun L : ℕ ↦ q ^ L) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hqLN1_zero : Filter.Tendsto (fun L : ℕ ↦ q ^ (L - N₁ L)) Filter.atTop (nhds 0) :=
    hqL_zero.comp hLN1_top
  have hnum_lim :
      Filter.Tendsto
        (fun L : ℕ ↦
          α * (1 - q ^ (L - N₁ L)) + Ωa * (((L - N₁ L : ℕ) : ℝ) / (L : ℝ)) * (1 - q ^ L) -
            2 * (Ωa / (L : ℝ)))
        Filter.atTop (nhds (Ωa * x' + α)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hqLN1_zero).const_mul α
    have h2 := (hLN1_ratio.const_mul Ωa).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hqL_zero)
    have h3 : Filter.Tendsto (fun L : ℕ ↦ 2 * (Ωa / (L : ℝ))) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv, mul_assoc] using (hinv_zero.const_mul Ωa).const_mul 2
    have htot := (h1.add h2).sub h3
    have heq : α * (1 - 0) + Ωa * x' * (1 - 0) - 0 = Ωa * x' + α := by ring
    rwa [heq] at htot
  have hden_lim :
      Filter.Tendsto
        (fun L : ℕ ↦ β + Ωb * ((N₁ L : ℝ) / (L : ℝ)) + Ωb / (L : ℝ))
        Filter.atTop (nhds (Ωb * (1 - x') + β)) := by
    have h1 := (tendsto_const_nhds (x := β)).add (hN1_ratio.const_mul Ωb)
    have h2 : Filter.Tendsto (fun L : ℕ ↦ Ωb / (L : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv_zero.const_mul Ωb
    have htot := h1.add h2
    have heq : β + Ωb * (1 - x') + 0 = Ωb * (1 - x') + β := by ring
    rwa [heq] at htot
  have hbound_lim :
      Filter.Tendsto
        (fun L : ℕ ↦
          (α * (1 - q ^ (L - N₁ L)) + Ωa * (((L - N₁ L : ℕ) : ℝ) / (L : ℝ)) * (1 - q ^ L) -
            2 * (Ωa / (L : ℝ))) /
          (β + Ωb * ((N₁ L : ℝ) / (L : ℝ)) + Ωb / (L : ℝ)))
        Filter.atTop (nhds (openASEPLKAsymptoticRatio Ωa Ωb α β x')) := by
    rw [openASEPLKAsymptoticRatio_def]
    exact (hnum_lim.div hden_lim hden'_pos.ne').congr fun _ ↦ rfl
  have hgap_top : Filter.Tendsto (fun L : ℕ ↦ N₁ L - (L - i L)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro b
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hmid : (x' + x) / 2 < x := by linarith
    have hlim : Filter.Tendsto (fun L : ℕ ↦ ((x - x') / 2) * (L : ℝ) - 1)
        Filter.atTop Filter.atTop :=
      (Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop).atTop_add
        tendsto_const_nhds
    filter_upwards [hx.eventually (Ioi_mem_nhds hmid), hx.eventually (Iio_mem_nhds hx1),
      hceil_ratio.eventually (Iio_mem_nhds hx'_lt1),
      hlim.eventually_ge_atTop (b : ℝ), Filter.eventually_ge_atTop 1] with L h1 h1' h2 h3 hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hi_ge : ((x' + x) / 2) * (L : ℝ) ≤ (i L : ℝ) := (le_div_iff₀ hLpos).mp h1.le
    have hi_leL : i L ≤ L := Nat.cast_le.mp ((div_le_one hLpos).mp h1'.le)
    have hcl_leL : ⌈x' * (L : ℝ)⌉₊ ≤ L := Nat.cast_le.mp ((div_le_one hLpos).mp h2.le)
    have hcl_le : (⌈x' * (L : ℝ)⌉₊ : ℝ) ≤ x' * (L : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hx'_pos.le hLpos.le)).le
    have hcl_le_i : ⌈x' * (L : ℝ)⌉₊ ≤ i L := Nat.cast_le (α := ℝ).mp (by linarith)
    have heq : N₁ L - (L - i L) = i L - ⌈x' * (L : ℝ)⌉₊ := by dsimp only [N₁]; omega
    rw [heq]
    exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_sub hcl_le_i]; linarith)
  have hhead_zero :
      Filter.Tendsto
        (fun L : ℕ ↦
          (∑ N ∈ Finset.range (L - i L),
            sectorWeight L (closedASEPStationary L q)
              (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) N) /
          (∑ N ∈ Finset.range (L + 1),
            sectorWeight L (closedASEPStationary L q)
              (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) N))
        Filter.atTop (nhds 0) := by
    have hinv0 : 0 ≤ lam⁻¹ := inv_nonneg.mpr (zero_lt_one.trans h1_lt_lam).le
    have hinv1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1_lt_lam
    have hupper_lim :
        Filter.Tendsto (fun L : ℕ ↦ (lam⁻¹) ^ (N₁ L - (L - i L)) / (lam - 1))
          Filter.atTop (nhds 0) := by
      have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hinv0 hinv1).comp hgap_top).div_const
        (lam - 1)
      simpa [zero_div] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with L hL
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha_nn : 0 ≤ Ωa / (L : ℝ) := div_nonneg hΩa hLpos.le
      have hb_nn : 0 ≤ Ωb / (L : ℝ) := div_nonneg hΩb hLpos.le
      have hZ_pos := openASEPLK_sum_sectorWeight_pos hL hq0 hα ha_nn hb_nn hβ
      refine div_nonneg (Finset.sum_nonneg fun N hN ↦ ?_) hZ_pos.le
      exact openASEPLK_sectorWeight_nonneg hL
        ((Finset.mem_range.mp hN).le.trans (Nat.sub_le _ _)) hq0 hα ha_nn hb_nn hβ
    · filter_upwards [Filter.eventually_ge_atTop 2,
        hbound_lim.eventually (Ioi_mem_nhds hlam_lt_r'),
        hgap_top.eventually_ge_atTop 1,
        hLN1_top.eventually_ge_atTop 1] with L hL hbound hgap hLN1
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha_nn : 0 ≤ Ωa / (L : ℝ) := div_nonneg hΩa hLpos.le
      have hb_nn : 0 ≤ Ωb / (L : ℝ) := div_nonneg hΩb hLpos.le
      have hZ_pos := openASEPLK_sum_sectorWeight_pos hL hq0 hα ha_nn hb_nn hβ
      have hMN1 : L - i L ≤ N₁ L := by omega
      have hN1L : N₁ L ≤ L - 1 := by omega
      refine geometric_head_upper h1_lt_lam hMN1 (by omega)
        (fun N hNL ↦ openASEPLK_sectorWeight_nonneg hL hNL hq0 hα ha_nn hb_nn hβ) ?_ hZ_pos
      intro N hN_lt
      rw [sectorWeight_succ]
      have hstep_ge :=
        hbound.le.trans
          (openASEPLK_stepRatio_lower_uniform hq0 hq1 hΩa hΩb hα hβ hL (N := N) (by omega) hN1L)
      have hpN_nn := openASEPLK_sectorWeight_nonneg hL (N := N) (by omega) hq0 hα ha_nn hb_nn hβ
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hstep_ge hpN_nn
  have h1sub :
      Filter.Tendsto
        (fun L : ℕ ↦
          1 - (∑ N ∈ Finset.range (L - i L),
              sectorWeight L (closedASEPStationary L q)
                (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) N) /
            (∑ N ∈ Finset.range (L + 1),
              sectorWeight L (closedASEPStationary L q)
                (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) N))
        Filter.atTop (nhds 1) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hhead_zero
  refine h1sub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with L hL
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ_pos := openASEPLK_sum_sectorWeight_pos hL hq0 hα (div_nonneg hΩa hLpos.le)
    (div_nonneg hΩb hLpos.le) hβ
  have hsplit :
      (∑ N ∈ Finset.range (L - i L),
          sectorWeight L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) N) +
        (∑ N ∈ Finset.Icc (L - i L) L,
          sectorWeight L (closedASEPStationary L q)
            (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) N) =
      ∑ N ∈ Finset.range (L + 1),
        sectorWeight L (closedASEPStationary L q)
          (openASEPLKAlpha L α (Ωa / (L : ℝ)) 0) (openASEPLKBeta L 0 (Ωb / (L : ℝ)) β) N := by
    have hIco : Finset.Icc (L - i L) L = Finset.Ico (L - i L) (L + 1) := rfl
    rw [hIco, Finset.sum_range_add_sum_Ico _ (by omega)]
  rw [eq_sub_of_add_eq' hsplit, sub_div, div_self hZ_pos.ne']

/-! ### Section 4.2, eq. (4.25) & Figure 4: Direct `siteOccupation` bulk density limits -/

private theorem closedASEPStationary_nonneg {L N : ℕ} (hNL : N ≤ L) {q : ℝ} (hq0 : 0 ≤ q)
    (s : Finset (Fin L)) : 0 ≤ closedASEPStationary L q N s := by
  rw [closedASEPStationary_apply]
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (qBinom_pos_of_nonneg hq0 hNL).le)
      (by rw [asepUnnormWeight_def]; exact pow_nonneg hq0 _)
  · exact le_rfl

private theorem siteOccupation_closedASEPStationary_nonneg {L N : ℕ} (hNL : N ≤ L) {q : ℝ}
    (hq0 : 0 ≤ q) (i : Fin L) : 0 ≤ siteOccupation i (closedASEPStationary L q N) := by
  rw [siteOccupation_def]
  exact Finset.sum_nonneg fun s _ ↦ closedASEPStationary_nonneg hNL hq0 s

private theorem siteOccupation_closedASEPStationary_le_one {L N : ℕ} (hNL : N ≤ L) {q : ℝ}
    (hq0 : 0 ≤ q) (i : Fin L) : siteOccupation i (closedASEPStationary L q N) ≤ 1 := by
  have h1 : 0 ≤ siteOccupation (Fin.rev i) (closedASEPStationary L q (L - N)) :=
    siteOccupation_closedASEPStationary_nonneg (Nat.sub_le L N) hq0 (Fin.rev i)
  have hsym := one_sub_siteOccupation_closedASEPStationary hNL hq0 i
  linarith

/-- Genuine thermodynamic limit of the single-site particle number density $\langle \tau_i \rangle$
of the leading-order stationary state of the open ASEP-LK to the left of the domain wall
($x < x_d$) for all $0 \le q < 1$: $\langle \tau_{i(L)} \rangle \to 0$ (Section 4.2, eq. (4.25)). -/
theorem tendsto_siteOccupation_openASEPLK_of_lt_domainWallPos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {Ωa Ωb α β x : ℝ} (hΩa : 0 ≤ Ωa) (hΩb : 0 ≤ Ωb) (hΩ : 0 < Ωa + Ωb)
    (hα : 0 ≤ α) (hβ : 0 < β) (hx0 : 0 < x) (hx1 : x < 1)
    (hxd : x < domainWallPos Ωa Ωb α β) {site : ∀ L : ℕ, Fin (L + 2)}
    (hx : Filter.Tendsto (fun L : ℕ ↦ ((site L).1 : ℝ) / ((L + 2 : ℕ) : ℝ))
      Filter.atTop (nhds x)) :
    Filter.Tendsto
      (fun L : ℕ ↦
        siteOccupation (site L)
          (leadingStationaryState (L + 2) (closedASEPStationary (L + 2) q)
            (openASEPLKAlpha (L + 2) α (Ωa / ((L + 2 : ℕ) : ℝ)) 0)
            (openASEPLKBeta (L + 2) 0 (Ωb / ((L + 2 : ℕ) : ℝ)) β)))
      Filter.atTop (nhds 0) := by
  let x₁ := (x + min 1 (domainWallPos Ωa Ωb α β)) / 2
  have hx_lt_x1 : x < x₁ := by dsimp only [x₁]; linarith [lt_min hx1 hxd]
  have hx1_pos : 0 < x₁ := hx0.trans hx_lt_x1
  have hx1_lt1 : x₁ < 1 := by dsimp only [x₁]; linarith [min_le_left 1 (domainWallPos Ωa Ωb α β)]
  have hx1_ltxd : x₁ < domainWallPos Ωa Ωb α β := by
    dsimp only [x₁]; linarith [min_le_right 1 (domainWallPos Ωa Ωb α β)]
  let iShift : ℕ → ℕ := fun M ↦ ⌊x₁ * (M : ℝ)⌋₊
  have hiShift : Filter.Tendsto (fun M : ℕ ↦ (iShift M : ℝ) / (M : ℝ)) Filter.atTop (nhds x₁) := by
    have hinv : Filter.Tendsto (fun M : ℕ ↦ x₁ - (M : ℝ)⁻¹) Filter.atTop (nhds x₁) := by
      simpa [sub_zero] using (tendsto_const_nhds (x := x₁)).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : x₁ * (M : ℝ) - 1 ≤ (⌊x₁ * (M : ℝ)⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
      rw [le_div_iff₀ hMpos]; field_simp [hMpos.ne']; linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (div_le_iff₀ hMpos).mpr (Nat.floor_le (mul_nonneg hx1_pos.le hMpos.le))
  have htail :=
    (tendsto_openASEPLK_tailRatio_of_lt_domainWallPos hq0 hq1 hΩa hΩb hΩ hα hβ hx1_pos hx1_lt1
      hx1_ltxd hiShift).comp (Filter.tendsto_add_atTop_nat 2)
  have hgap_top :
      Filter.Tendsto (fun L : ℕ ↦ iShift (L + 2) - (site L).1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro b
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hmid : x < (x + x₁) / 2 := by linarith
    have hlim : Filter.Tendsto (fun L : ℕ ↦ ((x₁ - x) / 2) * ((L + 2 : ℕ) : ℝ) - 1)
        Filter.atTop Filter.atTop :=
      ((Filter.Tendsto.const_mul_atTop (by linarith)
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))).atTop_add
        tendsto_const_nhds)
    filter_upwards [hx.eventually (Iio_mem_nhds hmid),
      hlim.eventually_ge_atTop (b : ℝ)] with L h1 h2
    have hLpos : (0 : ℝ) < ((L + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_le : ((site L).1 : ℝ) ≤ ((x + x₁) / 2) * ((L + 2 : ℕ) : ℝ) :=
      (div_le_iff₀ hLpos).mp h1.le
    have hfl_ge : x₁ * ((L + 2 : ℕ) : ℝ) - 1 ≤ (iShift (L + 2) : ℝ) :=
      (Nat.sub_one_lt_floor _).le
    have hs_le_fl : (site L).1 ≤ iShift (L + 2) :=
      Nat.cast_le (α := ℝ).mp (by linarith)
    exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_sub hs_le_fl]; linarith)
  have hq_lim :
      Filter.Tendsto (fun L : ℕ ↦ q ^ (iShift (L + 2) - (site L).1) / (1 - q))
        Filter.atTop (nhds 0) := by
    simpa [zero_div] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hgap_top).div_const
      (1 - q)
  have hsum_lim :
      Filter.Tendsto
        (fun L : ℕ ↦
          q ^ (iShift (L + 2) - (site L).1) / (1 - q) +
            (∑ N ∈ Finset.Icc ((L + 2) - iShift (L + 2)) (L + 2),
              sectorWeight (L + 2) (closedASEPStationary (L + 2) q)
                (openASEPLKAlpha (L + 2) α (Ωa / ((L + 2 : ℕ) : ℝ)) 0)
                (openASEPLKBeta (L + 2) 0 (Ωb / ((L + 2 : ℕ) : ℝ)) β) N) /
            (∑ N ∈ Finset.range (L + 2 + 1),
              sectorWeight (L + 2) (closedASEPStationary (L + 2) q)
                (openASEPLKAlpha (L + 2) α (Ωa / ((L + 2 : ℕ) : ℝ)) 0)
                (openASEPLKBeta (L + 2) 0 (Ωb / ((L + 2 : ℕ) : ℝ)) β) N))
        Filter.atTop (nhds 0) := by
    simpa [add_zero] using hq_lim.add htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim ?_ ?_
  · refine Filter.Eventually.of_forall fun L ↦ ?_
    have hLpos : (0 : ℝ) < ((L + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_nn : 0 ≤ Ωa / ((L + 2 : ℕ) : ℝ) := div_nonneg hΩa hLpos.le
    have hb_nn : 0 ≤ Ωb / ((L + 2 : ℕ) : ℝ) := div_nonneg hΩb hLpos.le
    have hZ_pos := openASEPLK_sum_sectorWeight_pos (L := L + 2) (by omega) hq0 hα ha_nn hb_nn hβ
    rw [siteOccupation_leadingStationaryState_eq_sum_div]
    refine div_nonneg (Finset.sum_nonneg fun N hN ↦ mul_nonneg ?_ ?_) hZ_pos.le
    · exact openASEPLK_sectorWeight_nonneg (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hN))
        hq0 hα ha_nn hb_nn hβ
    · exact siteOccupation_closedASEPStationary_nonneg (Nat.le_of_lt_succ (Finset.mem_range.mp hN))
        hq0 (site L)
  · filter_upwards [hgap_top.eventually_ge_atTop 1] with L hgap
    have hLpos : (0 : ℝ) < ((L + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_nn : 0 ≤ Ωa / ((L + 2 : ℕ) : ℝ) := div_nonneg hΩa hLpos.le
    have hb_nn : 0 ≤ Ωb / ((L + 2 : ℕ) : ℝ) := div_nonneg hΩb hLpos.le
    have hZ_pos := openASEPLK_sum_sectorWeight_pos (L := L + 2) (by omega) hq0 hα ha_nn hb_nn hβ
    let p : ℕ → ℝ := sectorWeight (L + 2) (closedASEPStationary (L + 2) q)
      (openASEPLKAlpha (L + 2) α (Ωa / ((L + 2 : ℕ) : ℝ)) 0)
      (openASEPLKBeta (L + 2) 0 (Ωb / ((L + 2 : ℕ) : ℝ)) β)
    let Z : ℝ := ∑ N ∈ Finset.range (L + 2 + 1), p N
    let M := (L + 2) - iShift (L + 2)
    have hfl_le : iShift (L + 2) ≤ L + 2 := Nat.floor_le_of_le (by nlinarith)
    have hsplit :
        (∑ N ∈ Finset.range (L + 2 + 1),
            p N * siteOccupation (site L) (closedASEPStationary (L + 2) q N)) =
          (∑ N ∈ Finset.range M,
            p N * siteOccupation (site L) (closedASEPStationary (L + 2) q N)) +
          (∑ N ∈ Finset.Icc M (L + 2),
            p N * siteOccupation (site L) (closedASEPStationary (L + 2) q N)) := by
      have hIco : Finset.Icc M (L + 2) = Finset.Ico M (L + 2 + 1) := rfl
      rw [hIco, Finset.sum_range_add_sum_Ico _ (by omega)]
    have hhead_le :
        (∑ N ∈ Finset.range M,
            p N * siteOccupation (site L) (closedASEPStationary (L + 2) q N)) ≤
          (q ^ (iShift (L + 2) - (site L).1) / (1 - q)) * Z := by
      have hterm : ∀ N ∈ Finset.range M,
          p N * siteOccupation (site L) (closedASEPStationary (L + 2) q N) ≤
            p N * (q ^ (iShift (L + 2) - (site L).1) / (1 - q)) := by
        intro N hN
        rw [Finset.mem_range] at hN
        have hp_nn : 0 ≤ p N :=
          openASEPLK_sectorWeight_nonneg (by omega) (N := N) (by omega) hq0 hα ha_nn hb_nn hβ
        have hlt : (site L).1 < (L + 2) - N := by omega
        have hocc_le := siteOccupation_closedASEPStationary_le hq0 hq1 (site L) hlt
        have hpow_le : q ^ ((L + 2) - N - (site L).1) ≤ q ^ (iShift (L + 2) - (site L).1) :=
          pow_le_pow_of_le_one hq0 hq1.le (by omega)
        exact mul_le_mul_of_nonneg_left
          (hocc_le.trans (div_le_div_of_nonneg_right hpow_le (sub_pos.mpr hq1).le)) hp_nn
      calc
        (∑ N ∈ Finset.range M, p N * siteOccupation (site L) (closedASEPStationary (L + 2) q N))
          ≤ ∑ N ∈ Finset.range M, p N * (q ^ (iShift (L + 2) - (site L).1) / (1 - q)) :=
            Finset.sum_le_sum hterm
        _ = (q ^ (iShift (L + 2) - (site L).1) / (1 - q)) * ∑ N ∈ Finset.range M, p N := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (q ^ (iShift (L + 2) - (site L).1) / (1 - q)) * Z := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (pow_nonneg hq0 _) (sub_pos.mpr hq1).le)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega : M ≤ L + 2 + 1)) fun N hN _ ↦
                openASEPLK_sectorWeight_nonneg (by omega)
                  (Nat.le_of_lt_succ (Finset.mem_range.mp hN)) hq0 hα ha_nn hb_nn hβ
    have htail_le :
        (∑ N ∈ Finset.Icc M (L + 2),
            p N * siteOccupation (site L) (closedASEPStationary (L + 2) q N)) ≤
          ∑ N ∈ Finset.Icc M (L + 2), p N := by
      refine Finset.sum_le_sum fun N hN ↦ ?_
      have hNL : N ≤ L + 2 := (Finset.mem_Icc.mp hN).2
      have hp_nn : 0 ≤ p N := openASEPLK_sectorWeight_nonneg (by omega) hNL hq0 hα ha_nn hb_nn hβ
      simpa using mul_le_mul_of_nonneg_left
        (siteOccupation_closedASEPStationary_le_one hNL hq0 (site L)) hp_nn
    rw [siteOccupation_leadingStationaryState_eq_sum_div]
    change (∑ N ∈ Finset.range (L + 2 + 1),
        p N * siteOccupation (site L) (closedASEPStationary (L + 2) q N)) / Z ≤
      q ^ (iShift (L + 2) - (site L).1) / (1 - q) + (∑ N ∈ Finset.Icc M (L + 2), p N) / Z
    rw [hsplit, add_div]
    exact add_le_add
      ((div_le_iff₀ hZ_pos).mpr hhead_le)
      (div_le_div_of_nonneg_right htail_le hZ_pos.le)

/-- Genuine thermodynamic limit of the single-site particle number density $\langle \tau_i \rangle$
of the leading-order stationary state of the open ASEP-LK to the right of the domain wall
($x_d < x$) for all $0 \le q < 1$: $\langle \tau_{i(L)} \rangle \to 1$ (Section 4.2, eq. (4.25)). -/
theorem tendsto_siteOccupation_openASEPLK_of_domainWallPos_lt {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {Ωa Ωb α β x : ℝ} (hΩa : 0 ≤ Ωa) (hΩb : 0 ≤ Ωb) (hΩ : 0 < Ωa + Ωb)
    (hα : 0 ≤ α) (hβ : 0 < β) (hx0 : 0 < x) (hx1 : x < 1)
    (hxd : domainWallPos Ωa Ωb α β < x) {site : ∀ L : ℕ, Fin (L + 2)}
    (hx : Filter.Tendsto (fun L : ℕ ↦ ((site L).1 : ℝ) / ((L + 2 : ℕ) : ℝ))
      Filter.atTop (nhds x)) :
    Filter.Tendsto
      (fun L : ℕ ↦
        siteOccupation (site L)
          (leadingStationaryState (L + 2) (closedASEPStationary (L + 2) q)
            (openASEPLKAlpha (L + 2) α (Ωa / ((L + 2 : ℕ) : ℝ)) 0)
            (openASEPLKBeta (L + 2) 0 (Ωb / ((L + 2 : ℕ) : ℝ)) β)))
      Filter.atTop (nhds 1) := by
  let x₁ := (max 0 (domainWallPos Ωa Ωb α β) + x) / 2
  have hx1_lt_x : x₁ < x := by dsimp only [x₁]; linarith [max_lt hx0 hxd]
  have hx1_pos : 0 < x₁ := by dsimp only [x₁]; linarith [le_max_left 0 (domainWallPos Ωa Ωb α β)]
  have hx1_lt1 : x₁ < 1 := hx1_lt_x.trans hx1
  have hxd_lt_x1 : domainWallPos Ωa Ωb α β < x₁ := by
    dsimp only [x₁]; linarith [le_max_right 0 (domainWallPos Ωa Ωb α β)]
  let iShift : ℕ → ℕ := fun M ↦ ⌈x₁ * (M : ℝ)⌉₊
  have hiShift : Filter.Tendsto (fun M : ℕ ↦ (iShift M : ℝ) / (M : ℝ)) Filter.atTop (nhds x₁) := by
    have hup : Filter.Tendsto (fun M : ℕ ↦ x₁ + (M : ℝ)⁻¹) Filter.atTop (nhds x₁) := by
      simpa [add_zero] using (tendsto_const_nhds (x := x₁)).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (le_div_iff₀ hMpos).mpr (Nat.le_ceil _)
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (⌈x₁ * (M : ℝ)⌉₊ : ℝ) ≤ x₁ * (M : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg hx1_pos.le hMpos.le)).le
      rw [div_le_iff₀ hMpos]; field_simp [hMpos.ne']; linarith
  have htail :=
    (tendsto_openASEPLK_tailRatio_of_domainWallPos_lt hq0 hq1 hΩa hΩb hΩ hα hβ hx1_pos hx1_lt1
      hxd_lt_x1 hiShift).comp (Filter.tendsto_add_atTop_nat 2)
  have hgap_top :
      Filter.Tendsto (fun L : ℕ ↦ (site L).1 - iShift (L + 2)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro b
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hmid : (x₁ + x) / 2 < x := by linarith
    have hlim : Filter.Tendsto (fun L : ℕ ↦ ((x - x₁) / 2) * ((L + 2 : ℕ) : ℝ) - 1)
        Filter.atTop Filter.atTop :=
      ((Filter.Tendsto.const_mul_atTop (by linarith)
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))).atTop_add
        tendsto_const_nhds)
    filter_upwards [hx.eventually (Ioi_mem_nhds hmid),
      hlim.eventually_ge_atTop (b : ℝ)] with L h1 h2
    have hLpos : (0 : ℝ) < ((L + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_ge : ((x₁ + x) / 2) * ((L + 2 : ℕ) : ℝ) ≤ ((site L).1 : ℝ) :=
      (le_div_iff₀ hLpos).mp h1.le
    have hcl_le : (iShift (L + 2) : ℝ) ≤ x₁ * ((L + 2 : ℕ) : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hx1_pos.le hLpos.le)).le
    have hcl_le_s : iShift (L + 2) ≤ (site L).1 :=
      Nat.cast_le (α := ℝ).mp (by linarith)
    exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_sub hcl_le_s]; linarith)
  have hq_lim :
      Filter.Tendsto (fun L : ℕ ↦ q ^ ((site L).1 - iShift (L + 2)) / (1 - q))
        Filter.atTop (nhds 0) := by
    simpa [zero_div] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hgap_top).div_const
      (1 - q)
  have h1sub_lim :
      Filter.Tendsto
        (fun L : ℕ ↦
          1 - siteOccupation (site L)
            (leadingStationaryState (L + 2) (closedASEPStationary (L + 2) q)
              (openASEPLKAlpha (L + 2) α (Ωa / ((L + 2 : ℕ) : ℝ)) 0)
              (openASEPLKBeta (L + 2) 0 (Ωb / ((L + 2 : ℕ) : ℝ)) β)))
        Filter.atTop (nhds 0) := by
    have hsum_lim :
        Filter.Tendsto
          (fun L : ℕ ↦
            (1 -
              (∑ N ∈ Finset.Icc ((L + 2) - iShift (L + 2)) (L + 2),
                sectorWeight (L + 2) (closedASEPStationary (L + 2) q)
                  (openASEPLKAlpha (L + 2) α (Ωa / ((L + 2 : ℕ) : ℝ)) 0)
                  (openASEPLKBeta (L + 2) 0 (Ωb / ((L + 2 : ℕ) : ℝ)) β) N) /
              (∑ N ∈ Finset.range (L + 2 + 1),
                sectorWeight (L + 2) (closedASEPStationary (L + 2) q)
                  (openASEPLKAlpha (L + 2) α (Ωa / ((L + 2 : ℕ) : ℝ)) 0)
                  (openASEPLKBeta (L + 2) 0 (Ωb / ((L + 2 : ℕ) : ℝ)) β) N)) +
            q ^ ((site L).1 - iShift (L + 2)) / (1 - q))
          Filter.atTop (nhds 0) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub htail).add hq_lim
      simpa [sub_self, zero_add] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim ?_ ?_
    · refine Filter.Eventually.of_forall fun L ↦ ?_
      have hLpos : (0 : ℝ) < ((L + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha_nn : 0 ≤ Ωa / ((L + 2 : ℕ) : ℝ) := div_nonneg hΩa hLpos.le
      have hb_nn : 0 ≤ Ωb / ((L + 2 : ℕ) : ℝ) := div_nonneg hΩb hLpos.le
      have hZ_pos := openASEPLK_sum_sectorWeight_pos (L := L + 2) (by omega) hq0 hα ha_nn hb_nn hβ
      rw [siteOccupation_leadingStationaryState_eq_sum_div, sub_nonneg, div_le_one hZ_pos]
      refine Finset.sum_le_sum fun N hN ↦ ?_
      have hNL : N ≤ L + 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hN)
      have hp_nn := openASEPLK_sectorWeight_nonneg (by omega) hNL hq0 hα ha_nn hb_nn hβ
      simpa using mul_le_mul_of_nonneg_left
        (siteOccupation_closedASEPStationary_le_one hNL hq0 (site L)) hp_nn
    · filter_upwards [hgap_top.eventually_ge_atTop 1,
        (hiShift.comp (Filter.tendsto_add_atTop_nat 2)).eventually (Iio_mem_nhds hx1_lt1)]
        with L hgap hcl_lt1
      have hLpos : (0 : ℝ) < ((L + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha_nn : 0 ≤ Ωa / ((L + 2 : ℕ) : ℝ) := div_nonneg hΩa hLpos.le
      have hb_nn : 0 ≤ Ωb / ((L + 2 : ℕ) : ℝ) := div_nonneg hΩb hLpos.le
      have hZ_pos := openASEPLK_sum_sectorWeight_pos (L := L + 2) (by omega) hq0 hα ha_nn hb_nn hβ
      let p : ℕ → ℝ := sectorWeight (L + 2) (closedASEPStationary (L + 2) q)
        (openASEPLKAlpha (L + 2) α (Ωa / ((L + 2 : ℕ) : ℝ)) 0)
        (openASEPLKBeta (L + 2) 0 (Ωb / ((L + 2 : ℕ) : ℝ)) β)
      let Z : ℝ := ∑ N ∈ Finset.range (L + 2 + 1), p N
      let M := (L + 2) - iShift (L + 2)
      have hcl_le : iShift (L + 2) ≤ L + 2 := Nat.cast_le.mp ((div_le_one hLpos).mp hcl_lt1.le)
      have h1sub_eq :
          1 - (∑ N ∈ Finset.range (L + 2 + 1),
              p N * siteOccupation (site L) (closedASEPStationary (L + 2) q N)) / Z =
            (∑ N ∈ Finset.range (L + 2 + 1),
              p N * (1 - siteOccupation (site L) (closedASEPStationary (L + 2) q N))) / Z := by
        have hZ_ne : Z ≠ 0 := hZ_pos.ne'
        rw [one_sub_div hZ_ne]
        congr 1
        change (∑ N ∈ Finset.range (L + 2 + 1), p N) -
            (∑ N ∈ Finset.range (L + 2 + 1),
              p N * siteOccupation (site L) (closedASEPStationary (L + 2) q N)) =
          ∑ N ∈ Finset.range (L + 2 + 1),
            p N * (1 - siteOccupation (site L) (closedASEPStationary (L + 2) q N))
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun N _ ↦ by ring
      have hsplit :
          (∑ N ∈ Finset.range (L + 2 + 1),
              p N * (1 - siteOccupation (site L) (closedASEPStationary (L + 2) q N))) =
            (∑ N ∈ Finset.range M,
              p N * (1 - siteOccupation (site L) (closedASEPStationary (L + 2) q N))) +
            (∑ N ∈ Finset.Icc M (L + 2),
              p N * (1 - siteOccupation (site L) (closedASEPStationary (L + 2) q N))) := by
        have hIco : Finset.Icc M (L + 2) = Finset.Ico M (L + 2 + 1) := rfl
        rw [hIco, Finset.sum_range_add_sum_Ico _ (by omega)]
      have hhead_le :
          (∑ N ∈ Finset.range M,
              p N * (1 - siteOccupation (site L) (closedASEPStationary (L + 2) q N))) ≤
            ∑ N ∈ Finset.range M, p N := by
        refine Finset.sum_le_sum fun N hN ↦ ?_
        have hNL : N ≤ L + 2 := (Finset.mem_range.mp hN).le.trans (by omega)
        have hp_nn : 0 ≤ p N := openASEPLK_sectorWeight_nonneg (by omega) hNL hq0 hα ha_nn hb_nn hβ
        have hocc_nn := siteOccupation_closedASEPStationary_nonneg hNL hq0 (site L)
        have : 1 - siteOccupation (site L) (closedASEPStationary (L + 2) q N) ≤ 1 := by linarith
        simpa using mul_le_mul_of_nonneg_left this hp_nn
      have htail_le :
          (∑ N ∈ Finset.Icc M (L + 2),
              p N * (1 - siteOccupation (site L) (closedASEPStationary (L + 2) q N))) ≤
            (q ^ ((site L).1 - iShift (L + 2)) / (1 - q)) * Z := by
        have hterm : ∀ N ∈ Finset.Icc M (L + 2),
            p N * (1 - siteOccupation (site L) (closedASEPStationary (L + 2) q N)) ≤
              p N * (q ^ ((site L).1 - iShift (L + 2)) / (1 - q)) := by
          intro N hN
          rw [Finset.mem_Icc] at hN
          have hp_nn : 0 ≤ p N :=
            openASEPLK_sectorWeight_nonneg (by omega) hN.2 hq0 hα ha_nn hb_nn hβ
          have hge : (L + 2) - N ≤ (site L).1 := by omega
          have h1s := one_sub_siteOccupation_closedASEPStationary_le hN.2 hq0 hq1 (site L) hge
          have hpow_le : q ^ ((site L).1 - ((L + 2) - N) + 1) ≤
              q ^ ((site L).1 - iShift (L + 2)) :=
            pow_le_pow_of_le_one hq0 hq1.le (by omega)
          exact mul_le_mul_of_nonneg_left
            (h1s.trans (div_le_div_of_nonneg_right hpow_le (sub_pos.mpr hq1).le)) hp_nn
        calc
          (∑ N ∈ Finset.Icc M (L + 2),
              p N * (1 - siteOccupation (site L) (closedASEPStationary (L + 2) q N)))
            ≤ ∑ N ∈ Finset.Icc M (L + 2), p N * (q ^ ((site L).1 - iShift (L + 2)) / (1 - q)) :=
              Finset.sum_le_sum hterm
          _ = (q ^ ((site L).1 - iShift (L + 2)) / (1 - q)) * ∑ N ∈ Finset.Icc M (L + 2), p N := by
              rw [← Finset.sum_mul, mul_comm]
          _ ≤ (q ^ ((site L).1 - iShift (L + 2)) / (1 - q)) * Z := by
              refine mul_le_mul_of_nonneg_left ?_
                (div_nonneg (pow_nonneg hq0 _) (sub_pos.mpr hq1).le)
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun N hN _ ↦
                openASEPLK_sectorWeight_nonneg (by omega)
                  (Nat.le_of_lt_succ (Finset.mem_range.mp hN)) hq0 hα ha_nn hb_nn hβ
              intro N hN
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hN).2)
      have hhead_div :
          (∑ N ∈ Finset.range M, p N) / Z = 1 - (∑ N ∈ Finset.Icc M (L + 2), p N) / Z := by
        have hsp : (∑ N ∈ Finset.range M, p N) + (∑ N ∈ Finset.Icc M (L + 2), p N) = Z := by
          have hIco : Finset.Icc M (L + 2) = Finset.Ico M (L + 2 + 1) := rfl
          rw [hIco, Finset.sum_range_add_sum_Ico _ (by omega)]
        rw [eq_sub_of_add_eq hsp, sub_div, div_self hZ_pos.ne']
      rw [siteOccupation_leadingStationaryState_eq_sum_div]
      change 1 - (∑ N ∈ Finset.range (L + 2 + 1),
          p N * siteOccupation (site L) (closedASEPStationary (L + 2) q N)) / Z ≤
        (1 - (∑ N ∈ Finset.Icc M (L + 2), p N) / Z) + q ^ ((site L).1 - iShift (L + 2)) / (1 - q)
      rw [h1sub_eq, hsplit, add_div, ← hhead_div]
      exact add_le_add (div_le_div_of_nonneg_right hhead_le hZ_pos.le)
        ((div_le_iff₀ hZ_pos).mpr htail_le)
  have hfinal := (tendsto_const_nhds (x := (1 : ℝ))).sub h1sub_lim
  simpa [sub_sub_cancel, sub_zero] using hfinal

/-- Open ASEP-LK low-density phase ($\alpha + \Omega_a < \beta$, Figure 4): for every $0 \le q < 1$
and every bulk coordinate $0 < x < 1$, the single-site particle number density converges to $0$. -/
theorem tendsto_siteOccupation_openASEPLK_lowDensity {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {Ωa Ωb α β x : ℝ} (hΩa : 0 ≤ Ωa) (hΩb : 0 ≤ Ωb) (hΩ : 0 < Ωa + Ωb)
    (hα : 0 ≤ α) (hβ : 0 < β) (hlow : α + Ωa < β) (hx0 : 0 < x) (hx1 : x < 1)
    {site : ∀ L : ℕ, Fin (L + 2)}
    (hx : Filter.Tendsto (fun L : ℕ ↦ ((site L).1 : ℝ) / ((L + 2 : ℕ) : ℝ))
      Filter.atTop (nhds x)) :
    Filter.Tendsto
      (fun L : ℕ ↦
        siteOccupation (site L)
          (leadingStationaryState (L + 2) (closedASEPStationary (L + 2) q)
            (openASEPLKAlpha (L + 2) α (Ωa / ((L + 2 : ℕ) : ℝ)) 0)
            (openASEPLKBeta (L + 2) 0 (Ωb / ((L + 2 : ℕ) : ℝ)) β)))
      Filter.atTop (nhds 0) :=
  tendsto_siteOccupation_openASEPLK_of_lt_domainWallPos hq0 hq1 hΩa hΩb hΩ hα hβ hx0 hx1
    (hx1.trans ((one_lt_domainWallPos_iff hΩ).mpr hlow)) hx

/-- Open ASEP-LK high-density phase ($\beta < \alpha - \Omega_b$, Figure 4): for every $0 \le q < 1$
and every bulk coordinate $0 < x < 1$, the single-site particle number density converges to $1$. -/
theorem tendsto_siteOccupation_openASEPLK_highDensity {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {Ωa Ωb α β x : ℝ} (hΩa : 0 ≤ Ωa) (hΩb : 0 ≤ Ωb) (hΩ : 0 < Ωa + Ωb)
    (hα : 0 ≤ α) (hβ : 0 < β) (hhigh : β < α - Ωb) (hx0 : 0 < x) (hx1 : x < 1)
    {site : ∀ L : ℕ, Fin (L + 2)}
    (hx : Filter.Tendsto (fun L : ℕ ↦ ((site L).1 : ℝ) / ((L + 2 : ℕ) : ℝ))
      Filter.atTop (nhds x)) :
    Filter.Tendsto
      (fun L : ℕ ↦
        siteOccupation (site L)
          (leadingStationaryState (L + 2) (closedASEPStationary (L + 2) q)
            (openASEPLKAlpha (L + 2) α (Ωa / ((L + 2 : ℕ) : ℝ)) 0)
            (openASEPLKBeta (L + 2) 0 (Ωb / ((L + 2 : ℕ) : ℝ)) β)))
      Filter.atTop (nhds 1) :=
  tendsto_siteOccupation_openASEPLK_of_domainWallPos_lt hq0 hq1 hΩa hΩb hΩ hα hβ hx0 hx1
    (((domainWallPos_lt_zero_iff hΩ).mpr hhigh).trans hx0) hx

end

end Papers.arxiv_2406_02675
