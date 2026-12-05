module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Eleni Hübner-Rosenau,
   "One-dimensional inelastic collapse of four particles: asymmetric collision sequences and
   spherical billiard reduction", arXiv:2411.10324, https://arxiv.org/abs/2411.10324, DOI:
   https://doi.org/10.1088/1361-6544/adc9ee. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10324.PatternAbabcb.Trajectory

/-!
# Self-Similar Eigenvalue Swap, Intermediate Positivity, and Concrete Sign Checks for `ababcb`

Self-similar eigenvalue swap `μ = p_1(t_6)`, branch-swap identification `λ_3 ↔ λ_1`, intermediate
concavity and contact positivity from endpoint heights, concrete sign verification at `r = 1/20`,
and double-root elimination at `r = (7 - 2√10)/3`, all proved under standard Lean axioms.

## Source correspondence

`asymmetric_patterns_eleni.tex` (`arXiv:2411.10324`),
Steps 1–4 (lines 125, 221–314).

## Formalization Notes

None.
-/

public section

open Matrix WithLp

namespace Papers.arxiv_2411_10324

/-! ### Self-similar eigenvalue swap and intermediate concavity positivity -/

section EigenvalueSwapAndIntermediatePos

/-- First algebraic identity for the `μ = p_1(t_6)` eigenvalue swap. -/
theorem ababcb_mu_swap_id1 (r lam x : ℝ) :
    (lam * ababcbP1t6Den r lam + ababcbP1t6Num r lam x) * ababcbFixALam r x +
        ababcbFixBLam r x * ababcbP1t6Den r lam =
      -1024 * (ababcbFixALam r x * lam ^ 2 + ababcbFixBLam r x * lam + ababcbFixCLam r x) := by
  simp only [ababcbP1t6Den_apply, ababcbP1t6Num_apply, ababcbVelUCore_apply,
    ababcbFixALam_apply, ababcbFixBLam_apply, ababcbFixCLam_apply]; ring

/-- Second algebraic identity (`λ * μ` Vieta product) for the `μ = p_1(t_6)` swap. -/
theorem ababcb_mu_swap_id2 (r lam x : ℝ) :
    lam * ababcbP1t6Num r lam x * ababcbFixALam r x - ababcbFixCLam r x * ababcbP1t6Den r lam =
      -64 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) *
        (ababcbFixALam r x * lam ^ 2 + ababcbFixBLam r x * lam + ababcbFixCLam r x) := by
  simp only [ababcbP1t6Den_apply, ababcbP1t6Num_apply, ababcbVelUCore_apply,
    ababcbFixALam_apply, ababcbFixBLam_apply, ababcbFixCLam_apply]; ring

/-- Third algebraic identity factoring `(cp64(μ) - cp64(λ)) / (μ - λ)` through
`ababcbFixedPtK`. -/
theorem ababcb_mu_swap_id3 (r x : ℝ) :
    64 * (ababcbFixBLam r x ^ 2 - ababcbFixALam r x * ababcbFixCLam r x) +
        ababcbTraceNum r * ababcbFixALam r x * ababcbFixBLam r x +
        ababcbQuadNum r * ababcbFixALam r x ^ 2 =
      1024 * (r - 1) ^ 2 * (r + 1) ^ 2 *
        ((r ^ 6 - 10 * r ^ 5 - r ^ 4 + 20 * r ^ 3 - r ^ 2 - 10 * r + 1) * x +
          4 * r ^ 2 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1)) *
        ababcbFixedPtK r x := by
  simp only [ababcbFixALam_apply, ababcbFixBLam_apply, ababcbFixCLam_apply,
    ababcbTraceNum_apply, ababcbQuadNum_apply, ababcbFixedPtK_apply]; ring

/-- Fourth algebraic identity ruling out simultaneous vanishing of `ababcbFixALam` and
`ababcbFixCLam`. -/
theorem ababcb_mu_swap_id4 (r x : ℝ) :
    16 * r ^ 6 * ababcbFixALam r x -
        (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * ababcbFixCLam r x =
      64 * r ^ 6 * (r - 1) ^ 2 * (r + 1) * ababcbP3 r := by
  simp only [ababcbFixALam_apply, ababcbFixCLam_apply, ababcbP3_apply]; ring

/-- Nonvanishing of `ababcbFixALam r x` for any solution of `cp64 = 0` and the fixed-point
quadratic on `(0, r_crit)`. -/
theorem ababcbFixALam_ne_zero_of_mem_Ioo_crit {r lam x : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) (hcp : ababcbCp64 r lam = 0)
    (hfix : ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x -
      ababcbB r lam = 0) :
    ababcbFixALam r x ≠ 0 := by
  intro hA
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ababcbCritR_lt_one⟩
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr01.2.ne
  have hrn1 : r + 1 ≠ 0 := by linarith [hr.1]
  have hP3 : ababcbP3 r ≠ 0 := (ababcbP3_pos_of_mem_Ioc_crit ⟨hr.1, hr.2.le⟩).ne'
  obtain ⟨_, hu, _, _, _, _⟩ := ababcb_velCores_ne_zero_of_mem_Ioo_crit hr hcp
  have hden6 : ababcbP1t6Den r lam ≠ 0 := by
    rw [ababcbP1t6Den_apply]; exact mul_ne_zero (by norm_num) hu
  have hqf : ababcbFixALam r x * lam ^ 2 + ababcbFixBLam r x * lam + ababcbFixCLam r x = 0 := by
    rw [← ababcbFix_lam_decomp]; exact hfix
  have hid1 := ababcb_mu_swap_id1 r lam x
  rw [hqf, hA, mul_zero, zero_add, mul_zero] at hid1
  have hB : ababcbFixBLam r x = 0 := (mul_eq_zero.mp hid1).resolve_right hden6
  have hC : ababcbFixCLam r x = 0 := by rw [hA, hB] at hqf; simpa using hqf
  have hid4 := ababcb_mu_swap_id4 r x
  rw [hA, hC, mul_zero, mul_zero, sub_zero] at hid4
  have hprod_ne : 64 * r ^ 6 * (r - 1) ^ 2 * (r + 1) * ababcbP3 r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hr_ne))
      (pow_ne_zero 2 hr1)) hrn1) hP3
  exact hprod_ne hid4.symm

/-- Complete self-similar eigenvalue swap theorem: `μ = p_1(t_6)` is a distinct root of
`ababcbCp64 r`, solves the Vieta relation with `λ`, preserves the fixed-point quadratic at `x`,
and satisfies `p_3(t_6) = μ * x`. -/
theorem ababcb_mu_swap {r lam x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR)
    (hcp : ababcbCp64 r lam = 0)
    (hfix : ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x -
      ababcbB r lam = 0) :
    let μ := ababcbP1t6Num r lam x / ababcbP1t6Den r lam
    ababcbCp64 r μ = 0 ∧ μ ≠ lam ∧
      64 * (μ ^ 2 + μ * lam + lam ^ 2) - ababcbTraceNum r * (μ + lam) + ababcbQuadNum r = 0 ∧
      (ababcbC r μ * x ^ 2 + (ababcbD r μ - ababcbA r μ) * x - ababcbB r μ = 0) ∧
      ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 0 = μ ∧
      ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 2 = μ * x := by
  dsimp only
  set μ := ababcbP1t6Num r lam x / ababcbP1t6Den r lam
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ababcbCritR_lt_one⟩
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr01.2.ne
  have hrn1 : r + 1 ≠ 0 := by linarith [hr.1]
  have hq : 0 < r ^ 2 - 10 * r + 1 := (quadCrit_pos_iff hr01).mpr hr.2
  have hlam : lam ≠ 0 := lam_ne_zero_of_ababcbCp64_eq_zero hr_ne hcp
  obtain ⟨hden, hu, hq1, hq2, hq3, hq4⟩ := ababcb_velCores_ne_zero_of_mem_Ioo_crit hr hcp
  have hden6 : ababcbP1t6Den r lam ≠ 0 := by
    rw [ababcbP1t6Den_apply]; exact mul_ne_zero (by norm_num) hu
  have hA : ababcbFixALam r x ≠ 0 := ababcbFixALam_ne_zero_of_mem_Ioo_crit hr hcp hfix
  have hqf : ababcbFixALam r x * lam ^ 2 + ababcbFixBLam r x * lam + ababcbFixCLam r x = 0 := by
    rw [← ababcbFix_lam_decomp]; exact hfix
  have hsum : ababcbFixALam r x * (μ + lam) + ababcbFixBLam r x = 0 := by
    have hid1 := ababcb_mu_swap_id1 r lam x; rw [hqf, mul_zero] at hid1
    apply mul_right_cancel₀ hden6; simp only [μ]; field_simp [hden6]; linear_combination hid1
  have hprod : ababcbFixALam r x * (μ * lam) - ababcbFixCLam r x = 0 := by
    have hid2 := ababcb_mu_swap_id2 r lam x; rw [hqf, mul_zero] at hid2
    apply mul_right_cancel₀ hden6; simp only [μ]; field_simp [hden6]; linear_combination hid2
  have hK : ababcbFixedPtK r x = 0 :=
    (mul_eq_zero.mp (ababcbFixedPtK_eq_zero_of_mem_Ioo hr01 hcp hfix)).resolve_left hq.ne'
  have hid3 := ababcb_mu_swap_id3 r x
  rw [hK, mul_zero] at hid3
  have hvieta : 64 * (μ ^ 2 + μ * lam + lam ^ 2) - ababcbTraceNum r * (μ + lam) +
      ababcbQuadNum r = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hA); rw [mul_zero]
    have hsq : ababcbFixALam r x ^ 2 * (64 * (μ ^ 2 + μ * lam + lam ^ 2) -
          ababcbTraceNum r * (μ + lam) + ababcbQuadNum r) -
        (64 * (ababcbFixBLam r x ^ 2 - ababcbFixALam r x * ababcbFixCLam r x) +
          ababcbTraceNum r * ababcbFixALam r x * ababcbFixBLam r x +
          ababcbQuadNum r * ababcbFixALam r x ^ 2) =
        64 * (ababcbFixALam r x * (μ + lam) + ababcbFixBLam r x) *
            (ababcbFixALam r x * (μ + lam) - ababcbFixBLam r x) -
          64 * ababcbFixALam r x * (ababcbFixALam r x * (μ * lam) - ababcbFixCLam r x) -
          ababcbTraceNum r * ababcbFixALam r x *
            (ababcbFixALam r x * (μ + lam) + ababcbFixBLam r x) := by ring
    linear_combination hsq + hid3 +
      (64 * (ababcbFixALam r x * (μ + lam) - ababcbFixBLam r x) -
        ababcbTraceNum r * ababcbFixALam r x) * hsum -
      64 * ababcbFixALam r x * hprod
  have hcp_mu : ababcbCp64 r μ = 0 := by
    have hdiff : ababcbCp64 r μ - ababcbCp64 r lam = (μ - lam) *
        (64 * (μ ^ 2 + μ * lam + lam ^ 2) - ababcbTraceNum r * (μ + lam) + ababcbQuadNum r) := by
      simp only [ababcbCp64_apply]; ring
    rw [hvieta, mul_zero] at hdiff; linear_combination hdiff + hcp
  have hne : μ ≠ lam := by
    intro heq; rw [heq] at hvieta
    have hres := ababcbCp64_deriv_resultant hcp (by linear_combination hvieta)
    have hP0 : ababcbP0 r ≠ 0 := (ababcbP0_pos_of_mem_Ioc_crit ⟨hr.1, hr.2.le⟩).ne'
    have hdbl : 3 * r ^ 2 - 14 * r + 3 ≠ 0 := fun h0 ↦ by
      have := (three_mul_sq_sub_fourteen_add_three_eq_zero_iff hr01).mp h0
      linarith [ababcbCritR_bounds.2, ababcbDoubleRootR_bounds.1, hr.2]
    simp [-ababcbP0_apply, hr1, hrn1, hdbl, hP0] at hres
  have hfix_mu : ababcbC r μ * x ^ 2 + (ababcbD r μ - ababcbA r μ) * x - ababcbB r μ = 0 := by
    rw [ababcbFix_lam_decomp]
    linear_combination μ * hsum - hprod
  obtain ⟨hp60, _, hhom⟩ := ababcbStepP6_coords_and_homog (x := x) hr1 hrn1 hlam hden hu
    hq1 hq2 hq3 hq4
  have hmu_ne : μ ≠ 0 := lam_ne_zero_of_ababcbCp64_eq_zero hr_ne hcp_mu
  have hp1t6_ne : ababcbP1t6Num r lam x ≠ 0 := fun h0 ↦ hmu_ne (by simp only [μ, h0, zero_div])
  have hcd_ne : ababcbC r lam * x + ababcbD r lam ≠ 0 := by
    have hcd : ababcbC r lam * x + ababcbD r lam = lam * ababcbP1t6Num r lam x := by
      simp only [ababcbC_apply, ababcbD_apply, ababcbP1t6Num_apply]; ring
    rw [hcd]; exact mul_ne_zero hlam hp1t6_ne
  have hp62 : ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 2 = μ * x := by
    have hhom' : ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 2 *
        (ababcbC r lam * x + ababcbD r lam) = μ * (ababcbA r lam * x + ababcbB r lam) := by
      simpa only [μ, hp60] using hhom
    apply mul_right_cancel₀ hcd_ne
    linear_combination hhom' - μ * hfix
  exact ⟨hcp_mu, hne, hvieta, hfix_mu, hp60, hp62⟩

/-- Branch-swap identification: on `(0, r_crit)` when the middle branch `lam2` satisfies
`a(lam2) - d(lam2) < 0` and `b(lam2) < 0`, `μ` swaps `lam3 ↔ lam1`. -/
theorem ababcb_mu_swap_branches {r x lam1 lam2 lam3 : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) (h12 : lam1 < lam2) (h23 : lam2 < lam3)
    (hroots : Polynomial.cubicRootSet 64 (-ababcbTraceNum r) (ababcbQuadNum r)
      (-64 * r ^ 6) = {lam1, lam2, lam3})
    (hx : 0 ≤ x) (had2 : ababcbA r lam2 - ababcbD r lam2 < 0) (hb2 : ababcbB r lam2 < 0) :
    (ababcbC r lam3 * x ^ 2 + (ababcbD r lam3 - ababcbA r lam3) * x - ababcbB r lam3 = 0 →
      let μ := ababcbP1t6Num r lam3 x / ababcbP1t6Den r lam3
      μ = lam1 ∧ μ < lam3) ∧
    (ababcbC r lam1 * x ^ 2 + (ababcbD r lam1 - ababcbA r lam1) * x - ababcbB r lam1 = 0 →
      let μ := ababcbP1t6Num r lam1 x / ababcbP1t6Den r lam1
      μ = lam3 ∧ lam1 < μ) := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ababcbCritR_lt_one⟩
  have hmem : ∀ y, ababcbCp64 r y = 0 → y = lam1 ∨ y = lam2 ∨ y = lam3 := fun y hy ↦ by
    have hset : y ∈ ({lam1, lam2, lam3} : Set ℝ) := hroots ▸ Polynomial.mem_cubicRootSet_iff.mpr
      (by rw [ababcbCp64_apply] at hy; linear_combination hy)
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hset
  have hcp_of : ∀ y, y ∈ ({lam1, lam2, lam3} : Set ℝ) → ababcbCp64 r y = 0 := fun y hy ↦ by
    have hr' := Polynomial.mem_cubicRootSet_iff.mp (hroots.symm ▸ hy)
    rw [ababcbCp64_apply]; linear_combination hr'
  have hcp1 : ababcbCp64 r lam1 = 0 := hcp_of lam1 (by simp)
  have hcp2 : ababcbCp64 r lam2 = 0 := hcp_of lam2 (by simp)
  have hcp3 : ababcbCp64 r lam3 = 0 := hcp_of lam3 (by simp)
  have hlam2_pos : 0 < lam2 := lam_pos_of_mem_Ioc_crit ⟨hr.1, hr.2.le⟩ hcp2
  have hc2 : 0 < ababcbC r lam2 := by
    rw [ababcbC_apply]
    have hq : 0 < r ^ 2 - 10 * r + 1 := (quadCrit_pos_iff hr01).mpr hr.2
    have hr1 : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr01.2.ne)
    have hrn1 : 0 < (r + 1) ^ 2 := sq_pos_of_ne_zero (by linarith [hr.1])
    positivity
  have hno2 := ababcbFixedPt_quad_ne_zero_of_neg_signs hc2 had2 hb2 hx
  constructor
  · intro hfix3
    obtain ⟨hcp_mu, hne, _, hfix_mu, _, _⟩ := ababcb_mu_swap hr hcp3 hfix3
    rcases hmem _ hcp_mu with h1 | h2 | h3
    · exact ⟨h1, h1 ▸ (h12.trans h23)⟩
    · exfalso; rw [h2] at hfix_mu; exact hno2 hfix_mu
    · exact absurd h3 hne
  · intro hfix1
    obtain ⟨hcp_mu, hne, _, hfix_mu, _, _⟩ := ababcb_mu_swap hr hcp1 hfix1
    rcases hmem _ hcp_mu with h1 | h2 | h3
    · exact absurd h1 hne
    · exfalso; rw [h2] at hfix_mu; exact hno2 hfix_mu
    · exact ⟨h3, h3 ▸ (h12.trans h23)⟩

/-- Concavity / monotonicity of `p_3` along steps `t_0..t_4`: `0 < x` and `0 < p_4[2]` force
`0 < p_1[2], p_2[2], p_3[2]`. -/
theorem ababcb_p3_intermediate_pos_of_endpoints {r u v x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hu : 0 < u) (hq1 : ababcbStepQ1 r u v 1 < 0) (hq2 : ababcbStepQ2 r u v 0 < 0)
    (hq3 : ababcbStepQ3 r u v 1 < 0) (hp20 : 0 < ababcbStepP2 r u v x 0)
    (hp31 : 0 < ababcbStepP3 r u v x 1) (hp42 : 0 < ababcbStepP4 r u v x 2) :
    0 < ababcbStepP1 r u v x 2 ∧ 0 < ababcbStepP2 r u v x 2 ∧
      0 < ababcbStepP3 r u v x 2 := by
  have hp11 : ababcbStepP1 r u v x 1 = u := by simp [ababcbStepP1_def]
  have hdt2 : 0 < -ababcbStepP1 r u v x 1 / ababcbStepQ1 r u v 1 := by
    rw [hp11]; exact div_pos_of_neg_of_neg (neg_neg_of_pos hu) hq1
  have hdt3 : 0 < -ababcbStepP2 r u v x 0 / ababcbStepQ2 r u v 0 :=
    div_pos_of_neg_of_neg (neg_neg_of_pos hp20) hq2
  have hdt4 : 0 < -ababcbStepP3 r u v x 1 / ababcbStepQ3 r u v 1 :=
    div_pos_of_neg_of_neg (neg_neg_of_pos hp31) hq3
  have hp12_eq : ababcbStepP1 r u v x 2 = x + v := by
    simp only [ababcbStepP1_def, ababcbStepP0_zero, ababcbStepP0_two, ababcbStepQ0_zero,
      ababcbStepQ0_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hq12_eq : ababcbStepQ1 r u v 2 = v := by simp [ababcbStepQ1_def]
  have hq22_lt : ababcbStepQ2 r u v 2 < v := by
    simp only [ababcbStepQ2_def, collisionOp_b_two, hq12_eq]
    have hhalf : 0 < (1 + r) / 2 := by linarith
    nlinarith
  have hq32_eq : ababcbStepQ3 r u v 2 = ababcbStepQ2 r u v 2 := by simp [ababcbStepQ3_def]
  have hp22_eq : ababcbStepP2 r u v x 2 = ababcbStepP1 r u v x 2 +
      (-ababcbStepP1 r u v x 1 / ababcbStepQ1 r u v 1) * v := by
    simp only [ababcbStepP2_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq12_eq]
  have hp32_eq : ababcbStepP3 r u v x 2 = ababcbStepP2 r u v x 2 +
      (-ababcbStepP2 r u v x 0 / ababcbStepQ2 r u v 0) * ababcbStepQ2 r u v 2 := by
    simp only [ababcbStepP3_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hp42_eq : ababcbStepP4 r u v x 2 = ababcbStepP3 r u v x 2 +
      (-ababcbStepP3 r u v x 1 / ababcbStepQ3 r u v 1) * ababcbStepQ2 r u v 2 := by
    simp only [ababcbStepP4_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq32_eq]
  by_cases hq22 : 0 ≤ ababcbStepQ2 r u v 2
  · have hv : 0 < v := hq22.trans_lt hq22_lt
    exact ⟨by linarith, by nlinarith, by nlinarith⟩
  · push Not at hq22
    have hp32 : 0 < ababcbStepP3 r u v x 2 := by nlinarith
    by_cases hv : 0 ≤ v
    · exact ⟨by linarith, by nlinarith, hp32⟩
    · push Not at hv
      have hp22 : 0 < ababcbStepP2 r u v x 2 := by nlinarith
      exact ⟨by nlinarith, hp22, hp32⟩

/-- Automatic positivity of all intermediate step positions `p_1..p_5` (and zero contacts) from
`0 < r, 0 < x, 0 < u`, negative active velocities, and `0 < p_4[2]`. -/
theorem ababcb_stepP_pos_of_vel_and_endpoints {r u v x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hu : 0 < u) (hq1 : ababcbStepQ1 r u v 1 < 0) (hq2 : ababcbStepQ2 r u v 0 < 0)
    (hq3 : ababcbStepQ3 r u v 1 < 0) (hq4 : ababcbStepQ4 r u v 2 < 0)
    (hp42 : 0 < ababcbStepP4 r u v x 2) :
    ababcbStepP1 r u v x 0 = 0 ∧ ababcbStepP1 r u v x 1 = u ∧
      ababcbStepP2 r u v x 1 = 0 ∧ 0 < ababcbStepP2 r u v x 0 ∧
      ababcbStepP3 r u v x 0 = 0 ∧ 0 < ababcbStepP3 r u v x 1 ∧
      ababcbStepP4 r u v x 1 = 0 ∧ 0 < ababcbStepP4 r u v x 0 ∧
      ababcbStepP5 r u v x 2 = 0 ∧ 0 < ababcbStepP5 r u v x 1 ∧
      0 < ababcbStepP1 r u v x 2 ∧ 0 < ababcbStepP2 r u v x 2 ∧
      0 < ababcbStepP3 r u v x 2 := by
  have hp10 : ababcbStepP1 r u v x 0 = 0 := by simp [ababcbStepP1_def]
  have hp11 : ababcbStepP1 r u v x 1 = u := by simp [ababcbStepP1_def]
  have hp20_eq : ababcbStepP2 r u v x 0 = (-u / ababcbStepQ1 r u v 1) * r := by
    simp only [ababcbStepP2_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp10, hp11,
      ababcbStepQ1_def, collisionOp_a_zero, ababcbStepQ0_zero, zero_add]; ring
  have hp20 : 0 < ababcbStepP2 r u v x 0 :=
    hp20_eq ▸ mul_pos (div_pos_of_neg_of_neg (neg_neg_of_pos hu) hq1) hr
  have hp21 : ababcbStepP2 r u v x 1 = 0 := by
    simp only [ababcbStepP2_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hq1.ne]; ring
  have hq21 : ababcbStepQ2 r u v 1 = -r * ababcbStepQ1 r u v 1 := by
    simp [ababcbStepQ2_def]
  have hq21_pos : 0 < ababcbStepQ2 r u v 1 := by rw [hq21]; nlinarith
  have hp30 : ababcbStepP3 r u v x 0 = 0 := by
    simp only [ababcbStepP3_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hq2.ne]; ring
  have hp31_eq : ababcbStepP3 r u v x 1 =
      (-ababcbStepP2 r u v x 0 / ababcbStepQ2 r u v 0) * ababcbStepQ2 r u v 1 := by
    simp only [ababcbStepP3_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp21, zero_add]
  have hp31 : 0 < ababcbStepP3 r u v x 1 :=
    hp31_eq ▸ mul_pos (div_pos_of_neg_of_neg (neg_neg_of_pos hp20) hq2) hq21_pos
  have hq30 : ababcbStepQ3 r u v 0 = -r * ababcbStepQ2 r u v 0 := by
    simp [ababcbStepQ3_def]
  have hq30_pos : 0 < ababcbStepQ3 r u v 0 := by rw [hq30]; nlinarith
  have hp41 : ababcbStepP4 r u v x 1 = 0 := by
    simp only [ababcbStepP4_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hq3.ne]; ring
  have hp40_eq : ababcbStepP4 r u v x 0 =
      (-ababcbStepP3 r u v x 1 / ababcbStepQ3 r u v 1) * ababcbStepQ3 r u v 0 := by
    simp only [ababcbStepP4_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp30, zero_add]
  have hp40 : 0 < ababcbStepP4 r u v x 0 :=
    hp40_eq ▸ mul_pos (div_pos_of_neg_of_neg (neg_neg_of_pos hp31) hq3) hq30_pos
  have hq41 : ababcbStepQ4 r u v 1 = -r * ababcbStepQ3 r u v 1 := by
    simp [ababcbStepQ4_def]
  have hq41_pos : 0 < ababcbStepQ4 r u v 1 := by rw [hq41]; nlinarith
  have hp52 : ababcbStepP5 r u v x 2 = 0 := by
    simp only [ababcbStepP5_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hq4.ne]; ring
  have hp51_eq : ababcbStepP5 r u v x 1 =
      (-ababcbStepP4 r u v x 2 / ababcbStepQ4 r u v 2) * ababcbStepQ4 r u v 1 := by
    simp only [ababcbStepP5_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp41, zero_add]
  have hp51 : 0 < ababcbStepP5 r u v x 1 :=
    hp51_eq ▸ mul_pos (div_pos_of_neg_of_neg (neg_neg_of_pos hp42) hq4) hq41_pos
  obtain ⟨hp12, hp22, hp32⟩ :=
    ababcb_p3_intermediate_pos_of_endpoints hr hx hu hq1 hq2 hq3 hp20 hp31 hp42
  exact ⟨hp10, hp11, hp21, hp20, hp30, hp31, hp41, hp40, hp52, hp51, hp12, hp22, hp32⟩

end EigenvalueSwapAndIntermediatePos

/-! ### Concrete checks at `r = 1/20` and `r = ababcbDoubleRootR` -/

section ConcreteCheckOneTwentiethAndDoubleRoot

private lemma quad_pos_on_Ioo {A B C a b x : ℝ} (hx : x ∈ Set.Ioo a b)
    (ha : 0 < A * a ^ 2 + B * a + C) (hb : 0 < A * b ^ 2 + B * b + C)
    (hmono : (0 ≤ 2 * A * a + B ∧ 0 ≤ 2 * A * b + B) ∨
      (2 * A * a + B ≤ 0 ∧ 2 * A * b + B ≤ 0)) :
    0 < A * x ^ 2 + B * x + C := by
  have hab : 0 < b - a := by linarith [hx.1, hx.2]
  have hid1 : (b - a) * (2 * A * x + B) =
      (b - x) * (2 * A * a + B) + (x - a) * (2 * A * b + B) := by ring
  rcases hmono with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have h2 : 0 ≤ 2 * A * x + B := by
      nlinarith [mul_nonneg (sub_pos.mpr hx.2).le h0, mul_nonneg (sub_pos.mpr hx.1).le h1]
    have hdiff : (A * x ^ 2 + B * x + C) - (A * a ^ 2 + B * a + C) =
        (x - a) * ((2 * A * a + B) + (2 * A * x + B)) / 2 := by ring
    nlinarith [sub_pos.mpr hx.1]
  · have h2 : 2 * A * x + B ≤ 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hx.2).le h0,
        mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hx.1).le h1]
    have hdiff : (A * b ^ 2 + B * b + C) - (A * x ^ 2 + B * x + C) =
        (b - x) * ((2 * A * x + B) + (2 * A * b + B)) / 2 := by ring
    nlinarith [sub_pos.mpr hx.2]

private lemma quad_neg_on_Ioo {A B C a b x : ℝ} (hx : x ∈ Set.Ioo a b)
    (ha : A * a ^ 2 + B * a + C < 0) (hb : A * b ^ 2 + B * b + C < 0)
    (hmono : (0 ≤ 2 * A * a + B ∧ 0 ≤ 2 * A * b + B) ∨
      (2 * A * a + B ≤ 0 ∧ 2 * A * b + B ≤ 0)) :
    A * x ^ 2 + B * x + C < 0 := by
  have h := quad_pos_on_Ioo (A := -A) (B := -B) (C := -C) hx (by linarith) (by linarith)
    (by
      rcases hmono with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩)
  linarith

private lemma fixedPt_quad_factor {r lam z : ℝ} (hc : ababcbC r lam ≠ 0)
    (hΔ : 0 ≤ ababcbDiscF r lam) :
    ababcbC r lam * z ^ 2 + (ababcbD r lam - ababcbA r lam) * z - ababcbB r lam =
      ababcbC r lam * (z - ababcbFixedPtPlus r lam) * (z - ababcbFixedPtMinus r lam) := by
  have hs := ababcbFixedPtPlus_add_fixedPtMinus hc
  have hp := ababcbFixedPtPlus_mul_fixedPtMinus hc hΔ
  have hs' : ababcbC r lam * (ababcbFixedPtPlus r lam + ababcbFixedPtMinus r lam) =
      ababcbA r lam - ababcbD r lam := by rw [hs]; field_simp [hc]
  have hp' : ababcbC r lam * (ababcbFixedPtPlus r lam * ababcbFixedPtMinus r lam) =
      -ababcbB r lam := by rw [hp]; field_simp [hc]
  linear_combination z * hs' - hp'

/-- Ordered three-root localization of `ababcbCp64 (1 / 20)` inside narrow rational intervals. -/
theorem ababcb_r20_ordered_roots :
    ∃ lam1 lam2 lam3 : ℝ, lam1 < lam2 ∧ lam2 < lam3 ∧
      Polynomial.cubicRootSet 64 (-ababcbTraceNum (1 / 20)) (ababcbQuadNum (1 / 20))
        (-64 * ((1 : ℝ) / 20) ^ 6) = {lam1, lam2, lam3} ∧
      lam1 ∈ Set.Ioo ((1 : ℝ) / 10 ^ 6) (2 / 10 ^ 6) ∧
      lam2 ∈ Set.Ioo ((28 : ℝ) / 1000) (29 / 1000) ∧
      lam3 ∈ Set.Ioo ((305 : ℝ) / 1000) (306 / 1000) := by
  set r : ℝ := 1 / 20
  have hP0 : 0 < ababcbP0 r := ababcbP0_pos_of_mem_Icc ⟨by norm_num [r], by norm_num [r]⟩
  have hdisc : 0 < Polynomial.cubicDisc 64 (-ababcbTraceNum r) (ababcbQuadNum r)
      (-64 * r ^ 6) := by
    rw [ababcbCp64_cubicDisc_eq]
    have h1 : 0 < (r - 1) ^ 4 := by norm_num [r]
    have h2 : 0 < (r + 1) ^ 6 := by norm_num [r]
    have h3 : 0 < (3 * r ^ 2 - 14 * r + 3) ^ 2 := by norm_num [r]
    positivity
  obtain ⟨lam1, lam2, lam3, h12, h23, hset, _⟩ :=
    Polynomial.exists_ordered_roots_of_cubicDisc_pos (by norm_num : (64 : ℝ) ≠ 0) hdisc
  have hcont : Continuous (fun y : ℝ ↦ ababcbCp64 r y) := by
    simp only [ababcbCp64_def]; fun_prop
  have ivt_root : ∀ {lo hi : ℝ}, lo < hi → ababcbCp64 r lo * ababcbCp64 r hi < 0 →
      ∃ y ∈ Set.Ioo lo hi, ababcbCp64 r y = 0 := by
    intro lo hi hlt hprod
    rcases lt_trichotomy (ababcbCp64 r lo) 0 with hlo | hlo | hlo
    · have hhi : 0 < ababcbCp64 r hi := by nlinarith
      obtain ⟨y, ⟨hyl, hyh⟩, hy⟩ :=
        intermediate_value_Icc hlt.le hcont.continuousOn ⟨hlo.le, hhi.le⟩
      refine ⟨y, ⟨lt_of_le_of_ne hyl fun h ↦ by subst h; linarith,
        lt_of_le_of_ne hyh fun h ↦ by subst h; linarith⟩, hy⟩
    · rw [hlo, zero_mul] at hprod; exact absurd hprod (lt_irrefl 0)
    · have hhi : ababcbCp64 r hi < 0 := by nlinarith
      obtain ⟨y, ⟨hyl, hyh⟩, hy⟩ := intermediate_value_Icc' hlt.le hcont.continuousOn
        ⟨hhi.le, hlo.le⟩
      refine ⟨y, ⟨lt_of_le_of_ne hyl fun h ↦ by subst h; linarith,
        lt_of_le_of_ne hyh fun h ↦ by subst h; linarith⟩, hy⟩
  obtain ⟨y1, hy1, hcp1⟩ := ivt_root (lo := 1 / 10 ^ 6) (hi := 2 / 10 ^ 6) (by norm_num)
    (by simp only [ababcbCp64_apply, ababcbTraceNum_apply, ababcbQuadNum_apply, r]; norm_num)
  obtain ⟨y2, hy2, hcp2⟩ := ivt_root (lo := 28 / 1000) (hi := 29 / 1000) (by norm_num)
    (by simp only [ababcbCp64_apply, ababcbTraceNum_apply, ababcbQuadNum_apply, r]; norm_num)
  obtain ⟨y3, hy3, hcp3⟩ := ivt_root (lo := 305 / 1000) (hi := 306 / 1000) (by norm_num)
    (by simp only [ababcbCp64_apply, ababcbTraceNum_apply, ababcbQuadNum_apply, r]; norm_num)
  have hmem : ∀ y, ababcbCp64 r y = 0 → y = lam1 ∨ y = lam2 ∨ y = lam3 := fun y hy ↦ by
    have hs : y ∈ ({lam1, lam2, lam3} : Set ℝ) := hset ▸ Polynomial.mem_cubicRootSet_iff.mpr
      (by rw [ababcbCp64_apply] at hy; linear_combination hy)
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hs
  have hy12 : y1 < y2 := by linarith [hy1.2, hy2.1]
  have hy23 : y2 < y3 := by linarith [hy2.2, hy3.1]
  rcases hmem y1 hcp1 with hy1_eq | hy1_eq | hy1_eq <;>
    rcases hmem y2 hcp2 with hy2_eq | hy2_eq | hy2_eq <;>
    rcases hmem y3 hcp3 with hy3_eq | hy3_eq | hy3_eq
  all_goals subst hy1_eq hy2_eq hy3_eq
  all_goals try (exfalso; linarith)
  exact ⟨y1, y2, y3, h12, h23, hset, hy1, hy2, hy3⟩

private noncomputable def r20AD_A : ℝ :=
  64 * (((1 : ℝ) / 20) ^ 4 - 8 * (1 / 20) ^ 3 - 2 * (1 / 20) ^ 2 - 8 * (1 / 20) + 1)
private noncomputable def r20AD_B : ℝ :=
  -64 * ((1 : ℝ) / 20) ^ 2 *
      ((1 / 20) ^ 4 - 8 * (1 / 20) ^ 3 - 2 * (1 / 20) ^ 2 - 8 * (1 / 20) + 1) -
    ((1 / 20) ^ 10 - 18 * (1 / 20) ^ 9 + 101 * (1 / 20) ^ 8 - 216 * (1 / 20) ^ 7 +
      66 * (1 / 20) ^ 6 + 372 * (1 / 20) ^ 5 + 594 * (1 / 20) ^ 4 - 24 * (1 / 20) ^ 3 +
      253 * (1 / 20) ^ 2 - 114 * (1 / 20) + 9)
private noncomputable def r20AD_C : ℝ := 1024 * ((1 : ℝ) / 20) ^ 6

private lemma r20_a_sub_d_eq (lam : ℝ) :
    ababcbA (1 / 20) lam - ababcbD (1 / 20) lam =
      r20AD_A * lam ^ 2 + r20AD_B * lam + r20AD_C := by
  simp only [ababcbA_apply, ababcbD_apply, r20AD_A, r20AD_B, r20AD_C]; ring

private noncomputable def r20B_A : ℝ :=
  256 * ((1 : ℝ) / 20) ^ 2 * ((1 / 20) ^ 2 - 6 * (1 / 20) + 1)
private noncomputable def r20B_B : ℝ :=
  -4 * ((1 : ℝ) / 20) ^ 2 * (1 / 20 - 1) ^ 2 * (1 / 20 - 3) ^ 2 *
    ((1 / 20) ^ 4 - 8 * (1 / 20) ^ 3 - 2 * (1 / 20) ^ 2 - 8 * (1 / 20) + 1)
private noncomputable def r20B_C : ℝ :=
  64 * ((1 : ℝ) / 20) ^ 6 * ((1 / 20) ^ 4 - 8 * (1 / 20) ^ 3 + 18 * (1 / 20) ^ 2 + 5)

private lemma r20_b_eq (lam : ℝ) :
    ababcbB (1 / 20) lam = r20B_A * lam ^ 2 + r20B_B * lam + r20B_C := by
  simp only [ababcbB_apply, r20B_A, r20B_B, r20B_C]; ring

/-- Middle-branch signs at `r = 1/20`: `a - d < 0`, `b < 0`, `0 < c`, and no nonnegative
fixed point exists on `lam2`. -/
theorem ababcb_r20_middle_signs {lam2 : ℝ}
    (hlam2 : lam2 ∈ Set.Ioo ((28 : ℝ) / 1000) (29 / 1000)) :
    ababcbA (1 / 20) lam2 - ababcbD (1 / 20) lam2 < 0 ∧ ababcbB (1 / 20) lam2 < 0 ∧
      0 < ababcbC (1 / 20) lam2 ∧
      ∀ x : ℝ, 0 ≤ x →
        ababcbC (1 / 20) lam2 * x ^ 2 + (ababcbD (1 / 20) lam2 - ababcbA (1 / 20) lam2) * x -
          ababcbB (1 / 20) lam2 ≠ 0 := by
  have had : ababcbA (1 / 20) lam2 - ababcbD (1 / 20) lam2 < 0 := by
    rw [r20_a_sub_d_eq]
    exact quad_neg_on_Ioo hlam2 (by norm_num [r20AD_A, r20AD_B, r20AD_C])
      (by norm_num [r20AD_A, r20AD_B, r20AD_C])
      (by right; constructor <;> norm_num [r20AD_A, r20AD_B])
  have hb : ababcbB (1 / 20) lam2 < 0 := by
    rw [r20_b_eq]
    exact quad_neg_on_Ioo hlam2 (by norm_num [r20B_A, r20B_B, r20B_C])
      (by norm_num [r20B_A, r20B_B, r20B_C])
      (by right; constructor <;> norm_num [r20B_A, r20B_B])
  have hc : 0 < ababcbC (1 / 20) lam2 := by
    rw [ababcbC_apply]; have hpos : (0 : ℝ) < lam2 := by linarith [hlam2.1]
    norm_num; exact hpos
  exact ⟨had, hb, hc, fun x hx ↦ ababcbFixedPt_quad_ne_zero_of_neg_signs hc had hb hx⟩

private lemma r20_homog_vel_signs_branch1 {lam : ℝ}
    (hlam : lam ∈ Set.Ioo ((1 : ℝ) / 10 ^ 6) (2 / 10 ^ 6)) :
    0 < ababcbA (1 / 20) lam - ababcbD (1 / 20) lam ∧ 0 < ababcbB (1 / 20) lam ∧
      0 < ababcbC (1 / 20) lam ∧ 0 < ababcbA (1 / 20) lam + ababcbD (1 / 20) lam ∧
      0 < ababcbDetHomogRed (1 / 20) lam ∧ ababcbEigDenExpr (1 / 20) lam < 0 ∧
      ababcbVelUCore (1 / 20) lam < 0 ∧ ababcbVelQ1Core (1 / 20) lam < 0 ∧
      0 < ababcbVelQ2Core (1 / 20) lam ∧ 0 < ababcbVelQ3Core (1 / 20) lam ∧
      ababcbVelQ4Core (1 / 20) lam < 0 ∧ ababcbP3t4Den (1 / 20) lam < 0 ∧
      ababcbPosQ4 (1 / 20) lam < 0 ∧ ababcbP1t5C1 (1 / 20) lam < 0 ∧
      ababcbP1t5C0 (1 / 20) lam < 0 := by
  have hlpos : 0 < lam := by linarith [hlam.1]
  have had : 0 < ababcbA (1 / 20) lam - ababcbD (1 / 20) lam := by
    rw [r20_a_sub_d_eq]
    exact quad_pos_on_Ioo hlam (by norm_num [r20AD_A, r20AD_B, r20AD_C])
      (by norm_num [r20AD_A, r20AD_B, r20AD_C])
      (by right; constructor <;> norm_num [r20AD_A, r20AD_B])
  have hb : 0 < ababcbB (1 / 20) lam := by
    rw [r20_b_eq]
    exact quad_pos_on_Ioo hlam (by norm_num [r20B_A, r20B_B, r20B_C])
      (by norm_num [r20B_A, r20B_B, r20B_C])
      (by right; constructor <;> norm_num [r20B_A, r20B_B])
  have hc : 0 < ababcbC (1 / 20) lam := by rw [ababcbC_apply]; norm_num; exact hlpos
  have hapd : 0 < ababcbA (1 / 20) lam + ababcbD (1 / 20) lam := by
    have hq := quad_pos_on_Ioo hlam
      (A := -64 * (((1 : ℝ) / 20) ^ 4 - 8 * (1 / 20) ^ 3 - 2 * (1 / 20) ^ 2 - 8 * (1 / 20) + 1))
      (B := -64 * ((1 : ℝ) / 20) ^ 2 *
          ((1 / 20) ^ 4 - 8 * (1 / 20) ^ 3 - 2 * (1 / 20) ^ 2 - 8 * (1 / 20) + 1) +
        ((1 / 20) ^ 10 - 18 * (1 / 20) ^ 9 + 101 * (1 / 20) ^ 8 - 216 * (1 / 20) ^ 7 +
          66 * (1 / 20) ^ 6 + 372 * (1 / 20) ^ 5 + 594 * (1 / 20) ^ 4 - 24 * (1 / 20) ^ 3 +
          253 * (1 / 20) ^ 2 - 114 * (1 / 20) + 9))
      (C := 1024 * ((1 : ℝ) / 20) ^ 6) (by norm_num) (by norm_num)
      (by left; constructor <;> norm_num)
    simpa only [ababcbA_apply, ababcbD_apply] using by linear_combination hq
  have hdetR : 0 < ababcbDetHomogRed (1 / 20) lam := by
    have hq := quad_pos_on_Ioo hlam
      (A := 4 * ((1 : ℝ) / 20) ^ 6 - 40 * (1 / 20) ^ 5 + 60 * (1 / 20) ^ 4 + 80 * (1 / 20) ^ 3 +
        124 * (1 / 20) ^ 2 - 40 * (1 / 20) + 68)
      (B := ((1 : ℝ) / 20) ^ 8 - 16 * (1 / 20) ^ 7 - 40 * (1 / 20) ^ 6 + 312 * (1 / 20) ^ 5 +
        74 * (1 / 20) ^ 4 + 192 * (1 / 20) ^ 3 - 32 * (1 / 20) ^ 2 + 24 * (1 / 20) - 3)
      (C := 256 * ((1 : ℝ) / 20) ^ 6) (by norm_num) (by norm_num)
      (by right; constructor <;> norm_num)
    simpa only [ababcbDetHomogRed_apply] using by linear_combination hq
  have hden : ababcbEigDenExpr (1 / 20) lam < 0 := by
    rw [ababcbEigDenExpr_apply]; linarith [hlam.2]
  have hu : ababcbVelUCore (1 / 20) lam < 0 := by rw [ababcbVelUCore_apply]; linarith [hlam.2]
  have hq1 : ababcbVelQ1Core (1 / 20) lam < 0 := by rw [ababcbVelQ1Core_apply]; linarith [hlam.2]
  have hq2 : 0 < ababcbVelQ2Core (1 / 20) lam := by rw [ababcbVelQ2Core_apply]; linarith [hlam.2]
  have hq3 : 0 < ababcbVelQ3Core (1 / 20) lam := by rw [ababcbVelQ3Core_apply]; linarith [hlam.2]
  have hq4 : ababcbVelQ4Core (1 / 20) lam < 0 := by
    have hq := quad_neg_on_Ioo hlam (A := 16)
      (B := ((1 : ℝ) / 20) ^ 5 - 9 * (1 / 20) ^ 4 + 6 * (1 / 20) ^ 3 - 6 * (1 / 20) ^ 2 +
        9 * (1 / 20) - 1)
      (C := -16 * ((1 : ℝ) / 20) ^ 5) (by norm_num) (by norm_num)
      (by right; constructor <;> norm_num)
    simpa only [ababcbVelQ4Core_apply] using by linear_combination hq
  have hp3t4D : ababcbP3t4Den (1 / 20) lam < 0 := by rw [ababcbP3t4Den_apply]; linarith [hlam.2]
  have hpq4 : ababcbPosQ4 (1 / 20) lam < 0 := by
    have hq := quad_neg_on_Ioo hlam (A := -64 * ((1 : ℝ) / 20) ^ 2 + 384 * (1 / 20) - 64)
      (B := ((1 : ℝ) / 20) ^ 8 - 16 * (1 / 20) ^ 7 + 84 * (1 / 20) ^ 6 - 192 * (1 / 20) ^ 5 +
        222 * (1 / 20) ^ 4 - 208 * (1 / 20) ^ 3 + 196 * (1 / 20) ^ 2 - 96 * (1 / 20) + 9)
      (C := -16 * ((1 : ℝ) / 20) ^ 8 + 128 * (1 / 20) ^ 7 - 288 * (1 / 20) ^ 6 -
        80 * (1 / 20) ^ 4) (by norm_num) (by norm_num) (by left; constructor <;> norm_num)
    simpa only [ababcbPosQ4_apply] using by linear_combination hq
  have hp1t5C1 : ababcbP1t5C1 (1 / 20) lam < 0 := by
    rw [ababcbP1t5C1_apply]; norm_num; exact hlpos
  have hp1t5C0 : ababcbP1t5C0 (1 / 20) lam < 0 := by
    have hq := quad_neg_on_Ioo hlam
      (A := 64 * ((1 : ℝ) / 20) ^ 4 - 512 * (1 / 20) ^ 3 - 128 * (1 / 20) ^ 2 -
        512 * (1 / 20) + 64)
      (B := -((1 : ℝ) / 20) ^ 10 + 18 * (1 / 20) ^ 9 - 101 * (1 / 20) ^ 8 +
        216 * (1 / 20) ^ 7 - 66 * (1 / 20) ^ 6 + 652 * (1 / 20) ^ 5 - 594 * (1 / 20) ^ 4 +
        24 * (1 / 20) ^ 3 - 253 * (1 / 20) ^ 2 + 114 * (1 / 20) - 9)
      (C := -64 * ((1 : ℝ) / 20) ^ 9 + 512 * (1 / 20) ^ 8 + 128 * (1 / 20) ^ 7 +
        512 * (1 / 20) ^ 6 - 64 * (1 / 20) ^ 5)
      (by norm_num) (by norm_num) (by right; constructor <;> norm_num)
    simpa only [ababcbP1t5C0_apply] using by linear_combination hq
  exact ⟨had, hb, hc, hapd, hdetR, hden, hu, hq1, hq2, hq3, hq4, hp3t4D, hpq4, hp1t5C1, hp1t5C0⟩

private lemma r20_homog_vel_signs_branch3 {lam : ℝ}
    (hlam : lam ∈ Set.Ioo ((305 : ℝ) / 1000) (306 / 1000)) :
    0 < ababcbA (1 / 20) lam - ababcbD (1 / 20) lam ∧ 0 < ababcbB (1 / 20) lam ∧
      0 < ababcbC (1 / 20) lam ∧ ababcbA (1 / 20) lam + ababcbD (1 / 20) lam < 0 ∧
      0 < ababcbDetHomogRed (1 / 20) lam ∧ 0 < ababcbEigDenExpr (1 / 20) lam ∧
      0 < ababcbVelUCore (1 / 20) lam ∧ 0 < ababcbVelQ1Core (1 / 20) lam ∧
      ababcbVelQ2Core (1 / 20) lam < 0 ∧ ababcbVelQ3Core (1 / 20) lam < 0 ∧
      0 < ababcbVelQ4Core (1 / 20) lam ∧ 0 < ababcbP3t4Den (1 / 20) lam ∧
      ababcbPosQ4 (1 / 20) lam < 0 ∧ ababcbP1t5C1 (1 / 20) lam < 0 ∧
      0 < ababcbP1t5C0 (1 / 20) lam ∧ 0 < ababcbPosQ5 (1 / 20) lam := by
  have hlpos : 0 < lam := by linarith [hlam.1]
  have had : 0 < ababcbA (1 / 20) lam - ababcbD (1 / 20) lam := by
    rw [r20_a_sub_d_eq]
    exact quad_pos_on_Ioo hlam (by norm_num [r20AD_A, r20AD_B, r20AD_C])
      (by norm_num [r20AD_A, r20AD_B, r20AD_C])
      (by left; constructor <;> norm_num [r20AD_A, r20AD_B])
  have hb : 0 < ababcbB (1 / 20) lam := by
    rw [r20_b_eq]
    exact quad_pos_on_Ioo hlam (by norm_num [r20B_A, r20B_B, r20B_C])
      (by norm_num [r20B_A, r20B_B, r20B_C])
      (by left; constructor <;> norm_num [r20B_A, r20B_B])
  have hc : 0 < ababcbC (1 / 20) lam := by rw [ababcbC_apply]; norm_num; exact hlpos
  have hapd : ababcbA (1 / 20) lam + ababcbD (1 / 20) lam < 0 := by
    have hq := quad_neg_on_Ioo hlam
      (A := -64 * (((1 : ℝ) / 20) ^ 4 - 8 * (1 / 20) ^ 3 - 2 * (1 / 20) ^ 2 - 8 * (1 / 20) + 1))
      (B := -64 * ((1 : ℝ) / 20) ^ 2 *
          ((1 / 20) ^ 4 - 8 * (1 / 20) ^ 3 - 2 * (1 / 20) ^ 2 - 8 * (1 / 20) + 1) +
        ((1 / 20) ^ 10 - 18 * (1 / 20) ^ 9 + 101 * (1 / 20) ^ 8 - 216 * (1 / 20) ^ 7 +
          66 * (1 / 20) ^ 6 + 372 * (1 / 20) ^ 5 + 594 * (1 / 20) ^ 4 - 24 * (1 / 20) ^ 3 +
          253 * (1 / 20) ^ 2 - 114 * (1 / 20) + 9))
      (C := 1024 * ((1 : ℝ) / 20) ^ 6) (by norm_num) (by norm_num)
      (by right; constructor <;> norm_num)
    simpa only [ababcbA_apply, ababcbD_apply] using by linear_combination hq
  have hdetR : 0 < ababcbDetHomogRed (1 / 20) lam := by
    have hq := quad_pos_on_Ioo hlam
      (A := 4 * ((1 : ℝ) / 20) ^ 6 - 40 * (1 / 20) ^ 5 + 60 * (1 / 20) ^ 4 + 80 * (1 / 20) ^ 3 +
        124 * (1 / 20) ^ 2 - 40 * (1 / 20) + 68)
      (B := ((1 : ℝ) / 20) ^ 8 - 16 * (1 / 20) ^ 7 - 40 * (1 / 20) ^ 6 + 312 * (1 / 20) ^ 5 +
        74 * (1 / 20) ^ 4 + 192 * (1 / 20) ^ 3 - 32 * (1 / 20) ^ 2 + 24 * (1 / 20) - 3)
      (C := 256 * ((1 : ℝ) / 20) ^ 6) (by norm_num) (by norm_num)
      (by left; constructor <;> norm_num)
    simpa only [ababcbDetHomogRed_apply] using by linear_combination hq
  have hden : 0 < ababcbEigDenExpr (1 / 20) lam := by
    rw [ababcbEigDenExpr_apply]; linarith [hlam.1]
  have hu : 0 < ababcbVelUCore (1 / 20) lam := by rw [ababcbVelUCore_apply]; linarith [hlam.1]
  have hq1 : 0 < ababcbVelQ1Core (1 / 20) lam := by rw [ababcbVelQ1Core_apply]; linarith [hlam.1]
  have hq2 : ababcbVelQ2Core (1 / 20) lam < 0 := by rw [ababcbVelQ2Core_apply]; linarith [hlam.1]
  have hq3 : ababcbVelQ3Core (1 / 20) lam < 0 := by rw [ababcbVelQ3Core_apply]; linarith [hlam.1]
  have hq4 : 0 < ababcbVelQ4Core (1 / 20) lam := by
    have hq := quad_pos_on_Ioo hlam (A := 16)
      (B := ((1 : ℝ) / 20) ^ 5 - 9 * (1 / 20) ^ 4 + 6 * (1 / 20) ^ 3 - 6 * (1 / 20) ^ 2 +
        9 * (1 / 20) - 1)
      (C := -16 * ((1 : ℝ) / 20) ^ 5) (by norm_num) (by norm_num)
      (by left; constructor <;> norm_num)
    simpa only [ababcbVelQ4Core_apply] using by linear_combination hq
  have hp3t4D : 0 < ababcbP3t4Den (1 / 20) lam := by rw [ababcbP3t4Den_apply]; linarith [hlam.1]
  have hpq4 : ababcbPosQ4 (1 / 20) lam < 0 := by
    have hq := quad_neg_on_Ioo hlam (A := -64 * ((1 : ℝ) / 20) ^ 2 + 384 * (1 / 20) - 64)
      (B := ((1 : ℝ) / 20) ^ 8 - 16 * (1 / 20) ^ 7 + 84 * (1 / 20) ^ 6 - 192 * (1 / 20) ^ 5 +
        222 * (1 / 20) ^ 4 - 208 * (1 / 20) ^ 3 + 196 * (1 / 20) ^ 2 - 96 * (1 / 20) + 9)
      (C := -16 * ((1 : ℝ) / 20) ^ 8 + 128 * (1 / 20) ^ 7 - 288 * (1 / 20) ^ 6 -
        80 * (1 / 20) ^ 4) (by norm_num) (by norm_num) (by right; constructor <;> norm_num)
    simpa only [ababcbPosQ4_apply] using by linear_combination hq
  have hp1t5C1 : ababcbP1t5C1 (1 / 20) lam < 0 := by
    rw [ababcbP1t5C1_apply]; norm_num; exact hlpos
  have hp1t5C0 : 0 < ababcbP1t5C0 (1 / 20) lam := by
    have hq := quad_pos_on_Ioo hlam
      (A := 64 * ((1 : ℝ) / 20) ^ 4 - 512 * (1 / 20) ^ 3 - 128 * (1 / 20) ^ 2 -
        512 * (1 / 20) + 64)
      (B := -((1 : ℝ) / 20) ^ 10 + 18 * (1 / 20) ^ 9 - 101 * (1 / 20) ^ 8 +
        216 * (1 / 20) ^ 7 - 66 * (1 / 20) ^ 6 + 652 * (1 / 20) ^ 5 - 594 * (1 / 20) ^ 4 +
        24 * (1 / 20) ^ 3 - 253 * (1 / 20) ^ 2 + 114 * (1 / 20) - 9)
      (C := -64 * ((1 : ℝ) / 20) ^ 9 + 512 * (1 / 20) ^ 8 + 128 * (1 / 20) ^ 7 +
        512 * (1 / 20) ^ 6 - 64 * (1 / 20) ^ 5)
      (by norm_num) (by norm_num) (by left; constructor <;> norm_num)
    simpa only [ababcbP1t5C0_apply] using by linear_combination hq
  have hpq5 : 0 < ababcbPosQ5 (1 / 20) lam := by
    have hq := quad_pos_on_Ioo hlam (A := -64 * ((1 : ℝ) / 20) ^ 2 + 512 * (1 / 20) + 64)
      (B := ((1 : ℝ) / 20) ^ 8 - 18 * (1 / 20) ^ 7 + 102 * (1 / 20) ^ 6 - 234 * (1 / 20) ^ 5 +
        104 * (1 / 20) ^ 4 - 310 * (1 / 20) ^ 3 + 314 * (1 / 20) ^ 2 + 50 * (1 / 20) - 9)
      (C := 64 * ((1 : ℝ) / 20) ^ 7 - 512 * (1 / 20) ^ 6 - 64 * (1 / 20) ^ 5)
      (by norm_num) (by norm_num) (by left; constructor <;> norm_num)
    simpa only [ababcbPosQ5_apply] using by linear_combination hq
  exact ⟨had, hb, hc, hapd, hdetR, hden, hu, hq1, hq2, hq3, hq4, hp3t4D, hpq4, hp1t5C1, hp1t5C0,
    hpq5⟩

private lemma r20_branch1_signs {lam1 lam2 lam3 : ℝ}
    (h12 : lam1 < lam2) (h23 : lam2 < lam3)
    (hroots : Polynomial.cubicRootSet 64 (-ababcbTraceNum (1 / 20)) (ababcbQuadNum (1 / 20))
      (-64 * ((1 : ℝ) / 20) ^ 6) = {lam1, lam2, lam3})
    (hlam1 : lam1 ∈ Set.Ioo ((1 : ℝ) / 10 ^ 6) (2 / 10 ^ 6))
    (hlam2 : lam2 ∈ Set.Ioo ((28 : ℝ) / 1000) (29 / 1000)) :
    let x1 := ababcbFixedPtPlus (1 / 20) lam1
    let u1 := ababcbUExpr (1 / 20) lam1; let v1 := ababcbVExpr (1 / 20) lam1
    0 < ababcbDiscF (1 / 20) lam1 ∧ 0 < x1 ∧
      0 < ababcbA (1 / 20) lam1 * ababcbD (1 / 20) lam1 -
        ababcbB (1 / 20) lam1 * ababcbC (1 / 20) lam1 ∧
      0 < u1 ∧ ababcbStepQ1 (1 / 20) u1 v1 1 < 0 ∧ ababcbStepQ2 (1 / 20) u1 v1 0 < 0 ∧
      ababcbStepQ3 (1 / 20) u1 v1 1 < 0 ∧ ababcbStepQ4 (1 / 20) u1 v1 2 < 0 ∧
      ababcbStepQ5 (1 / 20) u1 v1 1 < 0 ∧
      0 < ababcbStepP2 (1 / 20) u1 v1 x1 0 ∧ 0 < ababcbStepP3 (1 / 20) u1 v1 x1 1 ∧
      0 < ababcbStepP4 (1 / 20) u1 v1 x1 0 ∧ 0 < ababcbStepP4 (1 / 20) u1 v1 x1 2 ∧
      0 < ababcbStepP5 (1 / 20) u1 v1 x1 0 ∧ 0 < ababcbStepP5 (1 / 20) u1 v1 x1 1 ∧
      0 < ababcbStepP1 (1 / 20) u1 v1 x1 2 ∧ 0 < ababcbStepP2 (1 / 20) u1 v1 x1 2 ∧
      0 < ababcbStepP3 (1 / 20) u1 v1 x1 2 ∧ 0 < ababcbStepP6 (1 / 20) u1 v1 x1 0 ∧
      0 < ababcbStepP6 (1 / 20) u1 v1 x1 2 ∧
      0 < (ababcbA (1 / 20) lam1 * ababcbD (1 / 20) lam1 -
          ababcbB (1 / 20) lam1 * ababcbC (1 / 20) lam1) /
        (ababcbC (1 / 20) lam1 * x1 + ababcbD (1 / 20) lam1) ^ 2 ∧
      (ababcbA (1 / 20) lam1 * ababcbD (1 / 20) lam1 -
          ababcbB (1 / 20) lam1 * ababcbC (1 / 20) lam1) /
        (ababcbC (1 / 20) lam1 * x1 + ababcbD (1 / 20) lam1) ^ 2 < 1 ∧
      ababcbP1t6Num (1 / 20) lam1 x1 / ababcbP1t6Den (1 / 20) lam1 = lam3 ∧
      lam1 < ababcbP1t6Num (1 / 20) lam1 x1 / ababcbP1t6Den (1 / 20) lam1 := by
  have hr : ((1 : ℝ) / 20) ∈ Set.Ioo (0 : ℝ) ababcbCritR :=
    ⟨by norm_num, lt_trans (by norm_num) ababcbCritR_bounds.1⟩
  have hrpos : (0 : ℝ) < 1 / 20 := by norm_num
  have hr1 : (1 : ℝ) / 20 - 1 ≠ 0 := by norm_num
  have hrn1 : (1 : ℝ) / 20 + 1 ≠ 0 := by norm_num
  have hcp1 : ababcbCp64 (1 / 20) lam1 = 0 := by
    have hmem : lam1 ∈ ({lam1, lam2, lam3} : Set ℝ) := by simp
    have hr' := Polynomial.mem_cubicRootSet_iff.mp (hroots.symm ▸ hmem)
    rw [ababcbCp64_apply]; linear_combination hr'
  obtain ⟨had2, hb2, _, _⟩ := ababcb_r20_middle_signs hlam2
  have hlam1_pos : 0 < lam1 := by linarith [hlam1.1]
  have hlam3_pos : 0 < lam3 := by linarith [hlam1.1, h12, h23]
  obtain ⟨had1, hb1, hc1, hapd1, hdetR1, hden1, hu1, hq11, hq21, hq31, hq41, hp3t4D1, hpq41,
    hp1t5C1_1, hp1t5C0_1⟩ := r20_homog_vel_signs_branch1 hlam1
  obtain ⟨hΔ1, hx1, _⟩ := ababcbFixedPtPlus_pos_of_pos hc1 had1 hb1
  have hdet1 : 0 < ababcbA (1 / 20) lam1 * ababcbD (1 / 20) lam1 -
      ababcbB (1 / 20) lam1 * ababcbC (1 / 20) lam1 := by
    have hmod := ababcb_det_homog_mod_cp64 (1 / 20) lam1; rw [hcp1] at hmod
    have hr6 : (0 : ℝ) < ((1 : ℝ) / 20) ^ 6 := by norm_num
    have hpos4 : 0 < 4096 * ((1 : ℝ) / 20) ^ 6 * ababcbDetHomogRed (1 / 20) lam1 := by positivity
    linear_combination -hmod + hpos4
  obtain ⟨e0_1, e1_1, e2_1, e3_1, e4_1, e5_1⟩ := ababcbStepQ_coords_expr hrn1 hden1.ne
  have hU1 : 0 < ababcbUExpr (1 / 20) lam1 := by
    rw [e0_1]; exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hrpos hu1)
      (mul_neg_of_pos_of_neg (by norm_num) hden1)
  have hQ1_1 : ababcbStepQ1 (1 / 20) (ababcbUExpr (1 / 20) lam1)
      (ababcbVExpr (1 / 20) lam1) 1 < 0 := by
    rw [e1_1]; exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by norm_num) hq11)
      (mul_neg_of_pos_of_neg (by norm_num) hden1)
  have hQ2_1 : ababcbStepQ2 (1 / 20) (ababcbUExpr (1 / 20) lam1)
      (ababcbVExpr (1 / 20) lam1) 0 < 0 := by
    rw [e2_1]; exact div_neg_of_pos_of_neg hq21 hden1
  have hQ3_1 : ababcbStepQ3 (1 / 20) (ababcbUExpr (1 / 20) lam1)
      (ababcbVExpr (1 / 20) lam1) 1 < 0 := by
    rw [e3_1]; exact div_neg_of_pos_of_neg hq31 (mul_neg_of_pos_of_neg (by norm_num) hden1)
  have hQ4_1 : ababcbStepQ4 (1 / 20) (ababcbUExpr (1 / 20) lam1)
      (ababcbVExpr (1 / 20) lam1) 2 < 0 := by
    rw [e4_1]; exact div_neg_of_pos_of_neg (neg_pos.mpr hq41)
      (mul_neg_of_pos_of_neg (by norm_num) hden1)
  have hQ5_1 : ababcbStepQ5 (1 / 20) (ababcbUExpr (1 / 20) lam1)
      (ababcbVExpr (1 / 20) lam1) 1 < 0 := by
    rw [e5_1]
    exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (neg_neg_of_pos hlam1_pos) hu1)
      (mul_neg_of_pos_of_neg (by norm_num) hden1)
  have hp42_1 : 0 < ababcbStepP4 (1 / 20) (ababcbUExpr (1 / 20) lam1)
      (ababcbVExpr (1 / 20) lam1) (ababcbFixedPtPlus (1 / 20) lam1) 2 := by
    rw [ababcbStepP4_two hr1 hrn1 hden1.ne hq11.ne hq21.ne' hq31.ne', ababcbP3t4Num_apply]
    exact div_pos_of_neg_of_neg (add_neg (mul_neg_of_neg_of_pos hp3t4D1 hx1) hpq41) hp3t4D1
  have hp50_1 : 0 < ababcbStepP5 (1 / 20) (ababcbUExpr (1 / 20) lam1)
      (ababcbVExpr (1 / 20) lam1) (ababcbFixedPtPlus (1 / 20) lam1) 0 := by
    rw [ababcbStepP5_zero hr1 hrn1 hden1.ne hq11.ne hq21.ne' hq31.ne' hq41.ne,
      ababcbP1t5Num_apply, ababcbP1t5Den_apply]
    exact div_pos_of_neg_of_neg (add_neg (mul_neg_of_neg_of_pos hp1t5C1_1 hx1) hp1t5C0_1)
      (mul_neg_of_pos_of_neg (by norm_num) hq41)
  obtain ⟨_, _, _, hp20_1, _, hp31_1, _, hp40_1, _, hp51_1, hp12_1, hp22_1, hp32_1⟩ :=
    ababcb_stepP_pos_of_vel_and_endpoints hrpos hx1 hU1 hQ1_1 hQ2_1 hQ3_1 hQ4_1 hp42_1
  have hfix1 := ababcbFixedPtPlus_quad hc1.ne' hΔ1.le
  obtain ⟨_, _, _, _, hp60_1, hp62_1⟩ := ababcb_mu_swap hr hcp1 hfix1
  obtain ⟨hmu1_eq, hmu1_gt⟩ :=
    (ababcb_mu_swap_branches hr h12 h23 hroots hx1.le had2 hb2).2 hfix1
  have hp6_pos1 : 0 < ababcbStepP6 (1 / 20) (ababcbUExpr (1 / 20) lam1)
      (ababcbVExpr (1 / 20) lam1) (ababcbFixedPtPlus (1 / 20) lam1) 0 := by
    rw [hp60_1, hmu1_eq]; exact hlam3_pos
  have hp62_pos1 : 0 < ababcbStepP6 (1 / 20) (ababcbUExpr (1 / 20) lam1)
      (ababcbVExpr (1 / 20) lam1) (ababcbFixedPtPlus (1 / 20) lam1) 2 := by
    rw [hp62_1, hmu1_eq]; exact mul_pos hlam3_pos hx1
  have hderiv1 := ababcbFixedPtMap_deriv_lt_one_of_add_pos hc1.ne' hΔ1 hdet1 hapd1
  exact ⟨hΔ1, hx1, hdet1, hU1, hQ1_1, hQ2_1, hQ3_1, hQ4_1, hQ5_1, hp20_1, hp31_1, hp40_1, hp42_1,
    hp50_1, hp51_1, hp12_1, hp22_1, hp32_1, hp6_pos1, hp62_pos1, hderiv1.1, hderiv1.2, hmu1_eq,
    hmu1_gt⟩

private lemma r20_branch3_signs {lam1 lam2 lam3 : ℝ}
    (h12 : lam1 < lam2) (h23 : lam2 < lam3)
    (hroots : Polynomial.cubicRootSet 64 (-ababcbTraceNum (1 / 20)) (ababcbQuadNum (1 / 20))
      (-64 * ((1 : ℝ) / 20) ^ 6) = {lam1, lam2, lam3})
    (hlam1 : lam1 ∈ Set.Ioo ((1 : ℝ) / 10 ^ 6) (2 / 10 ^ 6))
    (hlam2 : lam2 ∈ Set.Ioo ((28 : ℝ) / 1000) (29 / 1000))
    (hlam3 : lam3 ∈ Set.Ioo ((305 : ℝ) / 1000) (306 / 1000)) :
    let x3 := ababcbFixedPtPlus (1 / 20) lam3
    let u3 := ababcbUExpr (1 / 20) lam3; let v3 := ababcbVExpr (1 / 20) lam3
    0 < ababcbDiscF (1 / 20) lam3 ∧ 0 < x3 ∧
      0 < ababcbA (1 / 20) lam3 * ababcbD (1 / 20) lam3 -
        ababcbB (1 / 20) lam3 * ababcbC (1 / 20) lam3 ∧
      0 < u3 ∧ ababcbStepQ1 (1 / 20) u3 v3 1 < 0 ∧ ababcbStepQ2 (1 / 20) u3 v3 0 < 0 ∧
      ababcbStepQ3 (1 / 20) u3 v3 1 < 0 ∧ ababcbStepQ4 (1 / 20) u3 v3 2 < 0 ∧
      ababcbStepQ5 (1 / 20) u3 v3 1 < 0 ∧
      0 < ababcbStepP2 (1 / 20) u3 v3 x3 0 ∧ 0 < ababcbStepP3 (1 / 20) u3 v3 x3 1 ∧
      0 < ababcbStepP4 (1 / 20) u3 v3 x3 0 ∧ 0 < ababcbStepP4 (1 / 20) u3 v3 x3 2 ∧
      0 < ababcbStepP5 (1 / 20) u3 v3 x3 0 ∧ 0 < ababcbStepP5 (1 / 20) u3 v3 x3 1 ∧
      0 < ababcbStepP1 (1 / 20) u3 v3 x3 2 ∧ 0 < ababcbStepP2 (1 / 20) u3 v3 x3 2 ∧
      0 < ababcbStepP3 (1 / 20) u3 v3 x3 2 ∧ 0 < ababcbStepP6 (1 / 20) u3 v3 x3 0 ∧
      0 < ababcbStepP6 (1 / 20) u3 v3 x3 2 ∧
      1 < (ababcbA (1 / 20) lam3 * ababcbD (1 / 20) lam3 -
          ababcbB (1 / 20) lam3 * ababcbC (1 / 20) lam3) /
        (ababcbC (1 / 20) lam3 * x3 + ababcbD (1 / 20) lam3) ^ 2 ∧
      ababcbP1t6Num (1 / 20) lam3 x3 / ababcbP1t6Den (1 / 20) lam3 = lam1 ∧
      ababcbP1t6Num (1 / 20) lam3 x3 / ababcbP1t6Den (1 / 20) lam3 < lam3 := by
  have hr : ((1 : ℝ) / 20) ∈ Set.Ioo (0 : ℝ) ababcbCritR :=
    ⟨by norm_num, lt_trans (by norm_num) ababcbCritR_bounds.1⟩
  have hrpos : (0 : ℝ) < 1 / 20 := by norm_num
  have hr1 : (1 : ℝ) / 20 - 1 ≠ 0 := by norm_num
  have hrn1 : (1 : ℝ) / 20 + 1 ≠ 0 := by norm_num
  have hcp3 : ababcbCp64 (1 / 20) lam3 = 0 := by
    have hmem : lam3 ∈ ({lam1, lam2, lam3} : Set ℝ) := by simp
    have hr' := Polynomial.mem_cubicRootSet_iff.mp (hroots.symm ▸ hmem)
    rw [ababcbCp64_apply]; linear_combination hr'
  obtain ⟨had2, hb2, _, _⟩ := ababcb_r20_middle_signs hlam2
  have hlam1_pos : 0 < lam1 := by linarith [hlam1.1]
  have hlam3_pos : 0 < lam3 := by linarith [hlam3.1]
  obtain ⟨had3, hb3, hc3, hapd3, hdetR3, hden3, hu3, hq13, hq23, hq33, hq43, hp3t4D3, hpq43,
    hp1t5C1_3, hp1t5C0_3, hpq53⟩ := r20_homog_vel_signs_branch3 hlam3
  obtain ⟨hΔ3, hx3, hx3_m⟩ := ababcbFixedPtPlus_pos_of_pos hc3 had3 hb3
  have hdet3 : 0 < ababcbA (1 / 20) lam3 * ababcbD (1 / 20) lam3 -
      ababcbB (1 / 20) lam3 * ababcbC (1 / 20) lam3 := by
    have hmod := ababcb_det_homog_mod_cp64 (1 / 20) lam3; rw [hcp3] at hmod
    have hr6 : (0 : ℝ) < ((1 : ℝ) / 20) ^ 6 := by norm_num
    have hpos4 : 0 < 4096 * ((1 : ℝ) / 20) ^ 6 * ababcbDetHomogRed (1 / 20) lam3 := by positivity
    linear_combination -hmod + hpos4
  obtain ⟨e0_3, e1_3, e2_3, e3_3, e4_3, e5_3⟩ := ababcbStepQ_coords_expr hrn1 hden3.ne'
  have hU3 : 0 < ababcbUExpr (1 / 20) lam3 := by
    rw [e0_3]; exact div_pos (mul_pos hrpos hu3) (mul_pos (by norm_num) hden3)
  have hQ1_3 : ababcbStepQ1 (1 / 20) (ababcbUExpr (1 / 20) lam3)
      (ababcbVExpr (1 / 20) lam3) 1 < 0 := by
    rw [e1_3]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hq13)
      (mul_pos (by norm_num) hden3)
  have hQ2_3 : ababcbStepQ2 (1 / 20) (ababcbUExpr (1 / 20) lam3)
      (ababcbVExpr (1 / 20) lam3) 0 < 0 := by
    rw [e2_3]; exact div_neg_of_neg_of_pos hq23 hden3
  have hQ3_3 : ababcbStepQ3 (1 / 20) (ababcbUExpr (1 / 20) lam3)
      (ababcbVExpr (1 / 20) lam3) 1 < 0 := by
    rw [e3_3]; exact div_neg_of_neg_of_pos hq33 (mul_pos (by norm_num) hden3)
  have hQ4_3 : ababcbStepQ4 (1 / 20) (ababcbUExpr (1 / 20) lam3)
      (ababcbVExpr (1 / 20) lam3) 2 < 0 := by
    rw [e4_3]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hq43) (mul_pos (by norm_num) hden3)
  have hQ5_3 : ababcbStepQ5 (1 / 20) (ababcbUExpr (1 / 20) lam3)
      (ababcbVExpr (1 / 20) lam3) 1 < 0 := by
    rw [e5_3]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hlam3_pos) hu3)
      (mul_pos (by norm_num) hden3)
  have hp42_3 : 0 < ababcbStepP4 (1 / 20) (ababcbUExpr (1 / 20) lam3)
      (ababcbVExpr (1 / 20) lam3) (ababcbFixedPtPlus (1 / 20) lam3) 2 := by
    rw [ababcbStepP4_two hr1 hrn1 hden3.ne' hq13.ne' hq23.ne hq33.ne, ababcbP3t4Num_apply]
    set z := -ababcbPosQ4 (1 / 20) lam3 / ababcbP3t4Den (1 / 20) lam3
    have hz_pos : 0 < z := div_pos (neg_pos.mpr hpq43) hp3t4D3
    have hfac := fixedPt_quad_factor (z := z) hc3.ne' hΔ3.le
    have hquad_eq : ababcbP3t4Den (1 / 20) lam3 ^ 2 *
        (ababcbC (1 / 20) lam3 * z ^ 2 +
          (ababcbD (1 / 20) lam3 - ababcbA (1 / 20) lam3) * z - ababcbB (1 / 20) lam3) =
        1024 * lam3 * ((1 : ℝ) / 20) ^ 4 * ababcbVelUCore (1 / 20) lam3 ^ 2 *
          ababcbPosQ4 (1 / 20) lam3 := by
      rw [← ababcb_p3t4_elim]; simp only [z]; field_simp [hp3t4D3.ne']; ring
    have hrhs : 1024 * lam3 * ((1 : ℝ) / 20) ^ 4 * ababcbVelUCore (1 / 20) lam3 ^ 2 *
        ababcbPosQ4 (1 / 20) lam3 < 0 := by
      have hu2 : 0 < ababcbVelUCore (1 / 20) lam3 ^ 2 := sq_pos_of_ne_zero hu3.ne'
      have hpos : 0 < 1024 * lam3 * ((1 : ℝ) / 20) ^ 4 * ababcbVelUCore (1 / 20) lam3 ^ 2 := by
        positivity
      exact mul_neg_of_pos_of_neg hpos hpq43
    have hneg : ababcbC (1 / 20) lam3 * (z - ababcbFixedPtPlus (1 / 20) lam3) *
        (z - ababcbFixedPtMinus (1 / 20) lam3) < 0 := by
      rw [← hfac]; by_contra hge; push Not at hge
      have := mul_nonneg (sq_nonneg (ababcbP3t4Den (1 / 20) lam3)) hge; linarith
    have hzm : 0 < z - ababcbFixedPtMinus (1 / 20) lam3 := by linarith [hx3_m]
    have hzx : z < ababcbFixedPtPlus (1 / 20) lam3 := by
      by_contra hle; push Not at hle
      have hnn := mul_nonneg (mul_nonneg hc3.le
        (show 0 ≤ z - ababcbFixedPtPlus (1 / 20) lam3 by linarith)) hzm.le
      linarith
    have hnum : 0 < ababcbP3t4Den (1 / 20) lam3 * ababcbFixedPtPlus (1 / 20) lam3 +
        ababcbPosQ4 (1 / 20) lam3 := by
      have hmul := mul_lt_mul_of_pos_left hzx hp3t4D3
      have hcancel : ababcbP3t4Den (1 / 20) lam3 * z = -ababcbPosQ4 (1 / 20) lam3 := by
        simp only [z]; field_simp [hp3t4D3.ne']
      linarith
    exact div_pos hnum hp3t4D3
  have hp50_3 : 0 < ababcbStepP5 (1 / 20) (ababcbUExpr (1 / 20) lam3)
      (ababcbVExpr (1 / 20) lam3) (ababcbFixedPtPlus (1 / 20) lam3) 0 := by
    rw [ababcbStepP5_zero hr1 hrn1 hden3.ne' hq13.ne' hq23.ne hq33.ne hq43.ne',
      ababcbP1t5Num_apply, ababcbP1t5Den_apply]
    set z := -ababcbP1t5C0 (1 / 20) lam3 / ababcbP1t5C1 (1 / 20) lam3
    have hfac := fixedPt_quad_factor (z := z) hc3.ne' hΔ3.le
    have hquad_eq : ababcbP1t5C1 (1 / 20) lam3 ^ 2 *
        (ababcbC (1 / 20) lam3 * z ^ 2 +
          (ababcbD (1 / 20) lam3 - ababcbA (1 / 20) lam3) * z - ababcbB (1 / 20) lam3) =
        -1024 * lam3 * ((1 : ℝ) / 20) ^ 5 * ((1 : ℝ) / 20 - 1) ^ 3 *
          ((1 : ℝ) / 20 + 1) ^ 3 * (((1 : ℝ) / 20) ^ 2 - 10 * (1 / 20) + 1) *
          ababcbVelUCore (1 / 20) lam3 * ababcbPosQ5 (1 / 20) lam3 := by
      rw [← ababcb_p1t5_elim]; simp only [z]; field_simp [hp1t5C1_3.ne]; ring
    have hrhs : 0 < -1024 * lam3 * ((1 : ℝ) / 20) ^ 5 * ((1 : ℝ) / 20 - 1) ^ 3 *
        ((1 : ℝ) / 20 + 1) ^ 3 * (((1 : ℝ) / 20) ^ 2 - 10 * (1 / 20) + 1) *
        ababcbVelUCore (1 / 20) lam3 * ababcbPosQ5 (1 / 20) lam3 := by
      have h1 : 0 < -1024 * lam3 * ((1 : ℝ) / 20) ^ 5 * ((1 : ℝ) / 20 - 1) ^ 3 := by
        linear_combination (1024 * ((1 : ℝ) / 20) ^ 5 * (1 - (1 : ℝ) / 20) ^ 3) * hlam3_pos
      have h2 : 0 < -1024 * lam3 * ((1 : ℝ) / 20) ^ 5 * ((1 : ℝ) / 20 - 1) ^ 3 *
          ((1 : ℝ) / 20 + 1) ^ 3 := mul_pos h1 (by norm_num)
      have h3 : 0 < -1024 * lam3 * ((1 : ℝ) / 20) ^ 5 * ((1 : ℝ) / 20 - 1) ^ 3 *
          ((1 : ℝ) / 20 + 1) ^ 3 * (((1 : ℝ) / 20) ^ 2 - 10 * (1 / 20) + 1) :=
        mul_pos h2 (by norm_num)
      exact mul_pos (mul_pos h3 hu3) hpq53
    have hpos_q : 0 < ababcbC (1 / 20) lam3 * (z - ababcbFixedPtPlus (1 / 20) lam3) *
        (z - ababcbFixedPtMinus (1 / 20) lam3) := by
      rw [← hfac]; by_contra hle; push Not at hle
      have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (ababcbP1t5C1 (1 / 20) lam3)) hle
      linarith
    have hz_pos : 0 < z := div_pos_of_neg_of_neg (neg_neg_of_pos hp1t5C0_3) hp1t5C1_3
    have hzm : 0 < z - ababcbFixedPtMinus (1 / 20) lam3 := by linarith [hx3_m]
    have hzx : ababcbFixedPtPlus (1 / 20) lam3 < z := by
      by_contra hle; push Not at hle
      have hnp1 := mul_nonpos_of_nonneg_of_nonpos hc3.le
        (show z - ababcbFixedPtPlus (1 / 20) lam3 ≤ 0 by linarith)
      have hnp := mul_nonpos_of_nonpos_of_nonneg hnp1 hzm.le
      linarith
    have hnum : 0 < ababcbP1t5C1 (1 / 20) lam3 * ababcbFixedPtPlus (1 / 20) lam3 +
        ababcbP1t5C0 (1 / 20) lam3 := by
      have hmul := mul_lt_mul_of_pos_left hzx (neg_pos.mpr hp1t5C1_3)
      have hcancel : -ababcbP1t5C1 (1 / 20) lam3 * z = ababcbP1t5C0 (1 / 20) lam3 := by
        simp only [z]; field_simp [hp1t5C1_3.ne]
      linarith
    exact div_pos hnum (by linarith)
  obtain ⟨_, _, _, hp20_3, _, hp31_3, _, hp40_3, _, hp51_3, hp12_3, hp22_3, hp32_3⟩ :=
    ababcb_stepP_pos_of_vel_and_endpoints hrpos hx3 hU3 hQ1_3 hQ2_3 hQ3_3 hQ4_3 hp42_3
  have hfix3 := ababcbFixedPtPlus_quad hc3.ne' hΔ3.le
  obtain ⟨_, _, _, _, hp60_3, hp62_3⟩ := ababcb_mu_swap hr hcp3 hfix3
  obtain ⟨hmu3_eq, hmu3_lt⟩ :=
    (ababcb_mu_swap_branches hr h12 h23 hroots hx3.le had2 hb2).1 hfix3
  have hp6_pos3 : 0 < ababcbStepP6 (1 / 20) (ababcbUExpr (1 / 20) lam3)
      (ababcbVExpr (1 / 20) lam3) (ababcbFixedPtPlus (1 / 20) lam3) 0 := by
    rw [hp60_3, hmu3_eq]; exact hlam1_pos
  have hp62_pos3 : 0 < ababcbStepP6 (1 / 20) (ababcbUExpr (1 / 20) lam3)
      (ababcbVExpr (1 / 20) lam3) (ababcbFixedPtPlus (1 / 20) lam3) 2 := by
    rw [hp62_3, hmu3_eq]; exact mul_pos hlam1_pos hx3
  have hderiv3 := ababcbFixedPtMap_deriv_gt_one_of_add_neg hc3.ne' hΔ3 hdet3 hapd3
  exact ⟨hΔ3, hx3, hdet3, hU3, hQ1_3, hQ2_3, hQ3_3, hQ4_3, hQ5_3, hp20_3, hp31_3, hp40_3, hp42_3,
    hp50_3, hp51_3, hp12_3, hp22_3, hp32_3, hp6_pos3, hp62_pos3, hderiv3, hmu3_eq, hmu3_lt⟩

/-- Complete sign, velocity, position, derivative, and eigenvalue-swap verification at
`r = 1/20` on the lower (`lam1`) and upper (`lam3`) branches. -/
theorem ababcb_r20_lower_and_upper_signs {lam1 lam2 lam3 : ℝ}
    (h12 : lam1 < lam2) (h23 : lam2 < lam3)
    (hroots : Polynomial.cubicRootSet 64 (-ababcbTraceNum (1 / 20)) (ababcbQuadNum (1 / 20))
      (-64 * ((1 : ℝ) / 20) ^ 6) = {lam1, lam2, lam3})
    (hlam1 : lam1 ∈ Set.Ioo ((1 : ℝ) / 10 ^ 6) (2 / 10 ^ 6))
    (hlam2 : lam2 ∈ Set.Ioo ((28 : ℝ) / 1000) (29 / 1000))
    (hlam3 : lam3 ∈ Set.Ioo ((305 : ℝ) / 1000) (306 / 1000)) :
    let r : ℝ := 1 / 20
    let x1 := ababcbFixedPtPlus r lam1
    let u1 := ababcbUExpr r lam1; let v1 := ababcbVExpr r lam1
    let x3 := ababcbFixedPtPlus r lam3
    let u3 := ababcbUExpr r lam3; let v3 := ababcbVExpr r lam3
    (0 < ababcbDiscF r lam1 ∧ 0 < x1 ∧
      0 < ababcbA r lam1 * ababcbD r lam1 - ababcbB r lam1 * ababcbC r lam1 ∧
      0 < u1 ∧ ababcbStepQ1 r u1 v1 1 < 0 ∧ ababcbStepQ2 r u1 v1 0 < 0 ∧
      ababcbStepQ3 r u1 v1 1 < 0 ∧ ababcbStepQ4 r u1 v1 2 < 0 ∧ ababcbStepQ5 r u1 v1 1 < 0 ∧
      0 < ababcbStepP2 r u1 v1 x1 0 ∧ 0 < ababcbStepP3 r u1 v1 x1 1 ∧
      0 < ababcbStepP4 r u1 v1 x1 0 ∧ 0 < ababcbStepP4 r u1 v1 x1 2 ∧
      0 < ababcbStepP5 r u1 v1 x1 0 ∧ 0 < ababcbStepP5 r u1 v1 x1 1 ∧
      0 < ababcbStepP1 r u1 v1 x1 2 ∧ 0 < ababcbStepP2 r u1 v1 x1 2 ∧
      0 < ababcbStepP3 r u1 v1 x1 2 ∧ 0 < ababcbStepP6 r u1 v1 x1 0 ∧
      0 < ababcbStepP6 r u1 v1 x1 2 ∧
      0 < (ababcbA r lam1 * ababcbD r lam1 - ababcbB r lam1 * ababcbC r lam1) /
        (ababcbC r lam1 * x1 + ababcbD r lam1) ^ 2 ∧
      (ababcbA r lam1 * ababcbD r lam1 - ababcbB r lam1 * ababcbC r lam1) /
        (ababcbC r lam1 * x1 + ababcbD r lam1) ^ 2 < 1 ∧
      ababcbP1t6Num r lam1 x1 / ababcbP1t6Den r lam1 = lam3 ∧
      lam1 < ababcbP1t6Num r lam1 x1 / ababcbP1t6Den r lam1) ∧
    (0 < ababcbDiscF r lam3 ∧ 0 < x3 ∧
      0 < ababcbA r lam3 * ababcbD r lam3 - ababcbB r lam3 * ababcbC r lam3 ∧
      0 < u3 ∧ ababcbStepQ1 r u3 v3 1 < 0 ∧ ababcbStepQ2 r u3 v3 0 < 0 ∧
      ababcbStepQ3 r u3 v3 1 < 0 ∧ ababcbStepQ4 r u3 v3 2 < 0 ∧ ababcbStepQ5 r u3 v3 1 < 0 ∧
      0 < ababcbStepP2 r u3 v3 x3 0 ∧ 0 < ababcbStepP3 r u3 v3 x3 1 ∧
      0 < ababcbStepP4 r u3 v3 x3 0 ∧ 0 < ababcbStepP4 r u3 v3 x3 2 ∧
      0 < ababcbStepP5 r u3 v3 x3 0 ∧ 0 < ababcbStepP5 r u3 v3 x3 1 ∧
      0 < ababcbStepP1 r u3 v3 x3 2 ∧ 0 < ababcbStepP2 r u3 v3 x3 2 ∧
      0 < ababcbStepP3 r u3 v3 x3 2 ∧ 0 < ababcbStepP6 r u3 v3 x3 0 ∧
      0 < ababcbStepP6 r u3 v3 x3 2 ∧
      1 < (ababcbA r lam3 * ababcbD r lam3 - ababcbB r lam3 * ababcbC r lam3) /
        (ababcbC r lam3 * x3 + ababcbD r lam3) ^ 2 ∧
      ababcbP1t6Num r lam3 x3 / ababcbP1t6Den r lam3 = lam1 ∧
      ababcbP1t6Num r lam3 x3 / ababcbP1t6Den r lam3 < lam3) :=
  ⟨r20_branch1_signs h12 h23 hroots hlam1 hlam2,
    r20_branch3_signs h12 h23 hroots hlam1 hlam2 hlam3⟩

/-- Double-root elimination at `r = ababcbDoubleRootR`: at the unique nonnegative fixed-point
root `x = √10 - 3`, `ababcbFixALam r x > 0` and `ababcbFixCLam r x < 0`, so `λ * μ < 0` and
`λ` and `μ` cannot both be positive. -/
theorem ababcb_doubleRootR_no_selfSimilar {lam x : ℝ}
    (hcp : ababcbCp64 ababcbDoubleRootR lam = 0) (hx : 0 ≤ x)
    (hfix : ababcbC ababcbDoubleRootR lam * x ^ 2 +
      (ababcbD ababcbDoubleRootR lam - ababcbA ababcbDoubleRootR lam) * x -
      ababcbB ababcbDoubleRootR lam = 0) :
    x = Real.sqrt 10 - 3 ∧
      0 < ababcbFixALam ababcbDoubleRootR x ∧ ababcbFixCLam ababcbDoubleRootR x < 0 ∧
      ababcbP1t6Den ababcbDoubleRootR lam ≠ 0 ∧
      lam * (ababcbP1t6Num ababcbDoubleRootR lam x / ababcbP1t6Den ababcbDoubleRootR lam) < 0 ∧
      (0 < lam → ababcbP1t6Num ababcbDoubleRootR lam x /
        ababcbP1t6Den ababcbDoubleRootR lam < 0) := by
  have hrcrit : ababcbCritR < ababcbDoubleRootR := by
    linarith [ababcbCritR_bounds.2, ababcbDoubleRootR_bounds.1]
  set r := ababcbDoubleRootR
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ababcbDoubleRootR_mem_Ioo
  have hq : r ^ 2 - 10 * r + 1 < 0 := (quadCrit_neg_iff hr01).mpr hrcrit
  have hK : ababcbFixedPtK r x = 0 :=
    (mul_eq_zero.mp (ababcbFixedPtK_eq_zero_of_mem_Ioo hr01 hcp hfix)).resolve_left hq.ne
  have hxeq : x = Real.sqrt 10 - 3 := (ababcbFixedPtK_at_doubleRootR_nonneg_iff hx).mp hK
  have hxpos : 0 < x := by
    rw [hxeq]
    have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
    by_contra hle; push Not at hle; nlinarith
  have hrb := ababcbDoubleRootR_bounds
  have hA : 0 < ababcbFixALam r x := by
    rw [ababcbFixALam_apply]
    have h1 : r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1 < 0 := by nlinarith [hrb.1, hrb.2]
    have h2 : r ^ 2 - 6 * r + 1 < 0 := by nlinarith [hrb.1, hrb.2]
    have hid : -64 * (r ^ 4 * x + 4 * r ^ 4 - 8 * r ^ 3 * x - 24 * r ^ 3 -
        2 * r ^ 2 * x + 4 * r ^ 2 - 8 * r * x + x) =
        -64 * ((r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * x +
          4 * r ^ 2 * (r ^ 2 - 6 * r + 1)) := by ring
    rw [hid]; have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr01.1; nlinarith
  have hC : ababcbFixCLam r x < 0 := by
    rw [ababcbFixCLam_apply]
    have hpos := r_pow_four_sub_eight_mul_r_cube_add_pos r
    have hr6 : 0 < r ^ 6 := pow_pos hr01.1 6
    nlinarith
  have hu_ne : ababcbVelUCore r lam ≠ 0 := fun hu0 ↦ by
    have hres := ababcbCp64_velUCore_resultant hcp hu0
    have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr01.2.ne
    have hrn1 : r + 1 ≠ 0 := by linarith [hr01.1]
    have hP3 : ababcbP3 r ≠ 0 := (ababcbP3_neg_of_mem_Icc ⟨by linarith [hrb.1], hr01.2.le⟩).ne
    simp [-ababcbP3_apply, hr1, hrn1, hq.ne, hP3] at hres
  have hden6 : ababcbP1t6Den r lam ≠ 0 := by
    rw [ababcbP1t6Den_apply]; exact mul_ne_zero (by norm_num) hu_ne
  have hqf : ababcbFixALam r x * lam ^ 2 + ababcbFixBLam r x * lam + ababcbFixCLam r x = 0 := by
    rw [← ababcbFix_lam_decomp]; exact hfix
  have hid2 := ababcb_mu_swap_id2 r lam x; rw [hqf, mul_zero] at hid2
  set μ := ababcbP1t6Num r lam x / ababcbP1t6Den r lam
  have hprod : lam * μ * ababcbFixALam r x = ababcbFixCLam r x := by
    apply mul_right_cancel₀ hden6; simp only [μ]; field_simp [hden6]; linear_combination hid2
  have hlt : lam * μ < 0 := by nlinarith
  exact ⟨hxeq, hA, hC, hden6, hlt, fun hpos ↦ by nlinarith⟩

end ConcreteCheckOneTwentiethAndDoubleRoot

end Papers.arxiv_2411_10324
