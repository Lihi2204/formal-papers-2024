module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziao Qin, Haifan Yin, "Partial
   reciprocity-based precoding matrix prediction in FDD massive MIMO with mobility",
   arXiv:2410.04475 (v1), https://arxiv.org/abs/2410.04475v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04475.ChannelEstimation

/-!
# Computational Complexity Analysis of Precoding Matrix Prediction Schemes

Formalizes the computational complexity scaling expressions, exact difference factorizations,
angle-delay support intersection cardinality bounds, feedback-compression lower bounds, 5G
parameter-regime dominance inequalities, and simulation Table I specializations from Section IV-A
and Section IV-B of `arXiv:2410.04475v1` (`bare_jrnl.tex`).

## Main declarations

- `Papers.arxiv_2410_04475.maxAngleDelayInterCard`,
  `Papers.arxiv_2410_04475.maxAngleDelayInterCard_le`: maximum pairwise angle-delay support
  intersection cardinality `|𝒢_{i,j}|_max` across UE antenna pairs and its upper bound `≤ N_s`.
- `Papers.arxiv_2410_04475.fullTimeSvdComplexity`,
  `Papers.arxiv_2410_04475.egvpPrwcmComplexity`,
  `Papers.arxiv_2410_04475.egvpPrcgmComplexity`: complexity order expressions for full-time SVD,
  wideband-matrix prediction (EGVP-PRWCM), and Gram-matrix prediction (EGVP-PRCGM).
- `Papers.arxiv_2410_04475.fullTimeSvdComplexity_sub_egvpPrwcmComplexity`,
  `Papers.arxiv_2410_04475.egvpPrwcmComplexity_le_fullTimeSvdComplexity`,
  `Papers.arxiv_2410_04475.egvpPrwcmComplexity_lt_fullTimeSvdComplexity_iff`,
  `Papers.arxiv_2410_04475.fullTimeSvdComplexity_eq_egvpPrwcmComplexity_two_two`: exact
  reduction from full-time SVD to EGVP-PRWCM, nonnegativity for `T_svd, N_svd ≥ 2`, zero boundary
  at `(T_svd, N_svd) = (2, 2)`, and exact strict positivity characterization.
- `Papers.arxiv_2410_04475.egvpPrwcmComplexity_sub_egvpPrcgmComplexity`,
  `Papers.arxiv_2410_04475.egvpPrwcmComplexity_sub_egvpPrcgmComplexity_ge_kappa`,
  `Papers.arxiv_2410_04475.egvpPrcgmComplexity_lt_egvpPrwcmComplexity_fiveG`: exact reduction
  from EGVP-PRWCM to EGVP-PRCGM, lower bound in terms of `κ = (N_s * M) / (N_f * N_t)`, and strict
  dominance in the practical 5G parameter regime `N_r ≤ 4`, `κ ≤ 1/4`, `N_t, N_f ≥ 16`.
- `Papers.arxiv_2410_04475.dualPolAntennaCount`,
  `Papers.arxiv_2410_04475.tableOne_strict_complexity_hierarchy`,
  `Papers.arxiv_2410_04475.tableOne_strict_complexity_hierarchy_eight_one`: dual-polarized UPA
  antenna count `N_v * N_h * P_t` and strict three-tier complexity hierarchy for the Table I
  configurations (`κ ≤ 1/4` and concrete `(N_s, M) = (8, 1)`).
- `Papers.arxiv_2410_04475.multiUeFullTimeSvdComplexity`,
  `Papers.arxiv_2410_04475.multiUeEgvpPrwcmComplexity`,
  `Papers.arxiv_2410_04475.multiUeEgvpPrcgmComplexity`,
  `Papers.arxiv_2410_04475.multiUe_strict_complexity_hierarchy_fiveG`,
  `Papers.arxiv_2410_04475.tableOne_multiUe_strict_complexity_hierarchy`: `K`-user complexity
  scaling expressions and strict three-tier dominance in the practical 5G regime and Table I.

## Source correspondence

- Complexity scaling formulas (`bare_jrnl.tex:650-652`): `maxAngleDelayInterCard`,
  `maxAngleDelayInterCard_le`, `fullTimeSvdComplexity`, `egvpPrwcmComplexity`,
  `egvpPrcgmComplexity`.
- Full-time SVD vs. EGVP-PRWCM reduction (`bare_jrnl.tex:653`):
  `fullTimeSvdComplexity_sub_egvpPrwcmComplexity`,
  `egvpPrwcmComplexity_le_fullTimeSvdComplexity`,
  `egvpPrwcmComplexity_lt_fullTimeSvdComplexity_iff`,
  `egvpPrwcmComplexity_lt_fullTimeSvdComplexity`.
- EGVP-PRWCM vs. EGVP-PRCGM reduction and 5G regime (`bare_jrnl.tex:653-656`):
  `egvpPrwcmComplexity_sub_egvpPrcgmComplexity`,
  `egvpPrwcmComplexity_sub_egvpPrcgmComplexity_ge_kappa`,
  `egvpPrcgmComplexity_lt_egvpPrwcmComplexity_fiveG`.
- Table I parameter configurations (`bare_jrnl.tex:657-695`):
  `dualPolAntennaCount`, `tableOne_strict_complexity_hierarchy`,
  `tableOne_strict_complexity_hierarchy_eight_one`.
- Multi-UE (`K` users, `K = 8` in Table I; `bare_jrnl.tex:651, 682`) complexity scaling and 5G
  dominance: `multiUeFullTimeSvdComplexity`, `multiUeEgvpPrwcmComplexity`,
  `multiUeEgvpPrcgmComplexity`, `multiUe_strict_complexity_hierarchy_fiveG`,
  `tableOne_multiUe_strict_complexity_hierarchy`.

## Formalization notes

- In `bare_jrnl.tex:653`, the complexity reduction `(N_f^3 N_t^3)(N_svd * T_svd - N_svd - 2)` is
  stated to be "always positive since `T_svd, N_svd ≥ 2`". At `(T_svd, N_svd) = (2, 2)`,
  `2 * 2 - 2 - 2 = 0`, so the reduction is nonnegative (`≥ 0`) on `T_svd, N_svd ≥ 2` and strictly
  positive (`> 0`) for `N_f, N_t ≥ 1` iff `3 ≤ T_svd ∨ 3 ≤ N_svd` (see
  `fullTimeSvdComplexity_eq_egvpPrwcmComplexity_two_two` and `Papers/arxiv_2410_04475/README.md`).
-/

public section

namespace Papers.arxiv_2410_04475

/-! ### Section 1: Maximum Angle-Delay Support Intersection Cardinality -/

/-- Maximum cardinality `max_{i,j} |S j ∩ S i|` of pairwise angle-delay support intersections
across `N_r` receive antennas. -/
def maxAngleDelayInterCard {ι : Type*} [DecidableEq ι] {N_r : ℕ}
    (S : Fin N_r → Finset ι) : ℕ :=
  Finset.univ.sup fun p : Fin N_r × Fin N_r ↦ (S p.2 ∩ S p.1).card

theorem maxAngleDelayInterCard_def {ι : Type*} [DecidableEq ι] {N_r : ℕ}
    (S : Fin N_r → Finset ι) :
    maxAngleDelayInterCard S =
      Finset.univ.sup fun p : Fin N_r × Fin N_r ↦ (S p.2 ∩ S p.1).card := by
  rfl

/-- Every pairwise support intersection `(S j ∩ S i).card` is bounded by
`maxAngleDelayInterCard S`. -/
theorem card_inter_le_maxAngleDelayInterCard {ι : Type*} [DecidableEq ι] {N_r : ℕ}
    (S : Fin N_r → Finset ι) (i j : Fin N_r) :
    (S j ∩ S i).card ≤ maxAngleDelayInterCard S :=
  Finset.le_sup (f := fun p : Fin N_r × Fin N_r ↦ (S p.2 ∩ S p.1).card) (Finset.mem_univ (i, j))

/-- Whenever every antenna support `S r` has cardinality at most `N_s`, the maximum pairwise
intersection cardinality `maxAngleDelayInterCard S` is also at most `N_s`. -/
theorem maxAngleDelayInterCard_le {ι : Type*} [DecidableEq ι] {N_r N_s : ℕ}
    {S : Fin N_r → Finset ι} (hS : ∀ r : Fin N_r, (S r).card ≤ N_s) :
    maxAngleDelayInterCard S ≤ N_s :=
  Finset.sup_le fun p _ ↦ (Finset.card_le_card Finset.inter_subset_left).trans (hS p.2)

/-! ### Section 2: Complexity Order Expressions -/

/-- Leading complexity term `(N_svd * T_svd) * (N_f * N_t)^3` of full-time SVD precoding over a
window of `N_svd * T_svd` subframes. -/
def fullTimeSvdComplexity (N_svd T_svd N_f N_t : ℕ) : ℝ :=
  ((N_svd * T_svd : ℕ) : ℝ) * (((N_f * N_t : ℕ) : ℝ) ^ 3)

theorem fullTimeSvdComplexity_def (N_svd T_svd N_f N_t : ℕ) :
    fullTimeSvdComplexity N_svd T_svd N_f N_t =
      ((N_svd * T_svd : ℕ) : ℝ) * (((N_f * N_t : ℕ) : ℝ) ^ 3) := by
  rfl

/-- Leading complexity term `(N_svd + 2) * (N_f * N_t)^3` of the wideband channel matrix
eigenvector prediction scheme (EGVP-PRWCM). -/
def egvpPrwcmComplexity (N_svd N_f N_t : ℕ) : ℝ :=
  ((N_svd + 2 : ℕ) : ℝ) * (((N_f * N_t : ℕ) : ℝ) ^ 3)

theorem egvpPrwcmComplexity_def (N_svd N_f N_t : ℕ) :
    egvpPrwcmComplexity N_svd N_f N_t =
      ((N_svd + 2 : ℕ) : ℝ) * (((N_f * N_t : ℕ) : ℝ) ^ 3) := by
  rfl

/-- Leading complexity term `N_svd * N_r^5 * g_max^2 * M^2 + 2 * (N_f * N_t)^3` of the channel
Gram matrix eigenvector prediction scheme (EGVP-PRCGM). -/
def egvpPrcgmComplexity (N_svd N_r g_max M N_f N_t : ℕ) : ℝ :=
  (N_svd : ℝ) * (N_r : ℝ) ^ 5 * (g_max : ℝ) ^ 2 * (M : ℝ) ^ 2 +
    2 * (((N_f * N_t : ℕ) : ℝ) ^ 3)

theorem egvpPrcgmComplexity_def (N_svd N_r g_max M N_f N_t : ℕ) :
    egvpPrcgmComplexity N_svd N_r g_max M N_f N_t =
      (N_svd : ℝ) * (N_r : ℝ) ^ 5 * (g_max : ℝ) ^ 2 * (M : ℝ) ^ 2 +
        2 * (((N_f * N_t : ℕ) : ℝ) ^ 3) := by
  rfl

/-! ### Section 3: Complexity Reduction from Full-Time SVD to EGVP-PRWCM -/

/-- Exact factorization of the complexity reduction from full-time SVD to EGVP-PRWCM:
`(N_f^3 * N_t^3) * (N_svd * T_svd - N_svd - 2)`. -/
theorem fullTimeSvdComplexity_sub_egvpPrwcmComplexity (N_svd T_svd N_f N_t : ℕ) :
    fullTimeSvdComplexity N_svd T_svd N_f N_t - egvpPrwcmComplexity N_svd N_f N_t =
      ((N_f : ℝ) ^ 3 * (N_t : ℝ) ^ 3) * ((N_svd : ℝ) * (T_svd : ℝ) - (N_svd : ℝ) - 2) := by
  simp only [fullTimeSvdComplexity, egvpPrwcmComplexity, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat]
  ring

/-- For `T_svd ≥ 2` and `N_svd ≥ 2`, EGVP-PRWCM complexity never exceeds full-time SVD
complexity. -/
theorem egvpPrwcmComplexity_le_fullTimeSvdComplexity {N_svd T_svd : ℕ} (N_f N_t : ℕ)
    (hT : 2 ≤ T_svd) (hN : 2 ≤ N_svd) :
    egvpPrwcmComplexity N_svd N_f N_t ≤ fullTimeSvdComplexity N_svd T_svd N_f N_t := by
  rw [← sub_nonneg, fullTimeSvdComplexity_sub_egvpPrwcmComplexity]
  have hT' : (2 : ℝ) ≤ T_svd := by exact_mod_cast hT
  have hN' : (2 : ℝ) ≤ N_svd := by exact_mod_cast hN
  have hfactor : 0 ≤ (N_svd : ℝ) * (T_svd : ℝ) - (N_svd : ℝ) - 2 := by nlinarith
  have hcube : 0 ≤ (N_f : ℝ) ^ 3 * (N_t : ℝ) ^ 3 := by positivity
  exact mul_nonneg hcube hfactor

/-- Boundary equality at `(T_svd, N_svd) = (2, 2)`: full-time SVD and EGVP-PRWCM have identical
leading complexity expression, so their difference is `0` rather than strictly positive. -/
theorem fullTimeSvdComplexity_eq_egvpPrwcmComplexity_two_two (N_f N_t : ℕ) :
    fullTimeSvdComplexity 2 2 N_f N_t = egvpPrwcmComplexity 2 N_f N_t := by
  rw [← sub_eq_zero, fullTimeSvdComplexity_sub_egvpPrwcmComplexity]
  norm_num

/-- Under `T_svd ≥ 2`, `N_svd ≥ 2`, and positive dimensions `N_f, N_t ≥ 1`, EGVP-PRWCM has
strictly lower complexity than full-time SVD if and only if `3 ≤ T_svd ∨ 3 ≤ N_svd`. -/
theorem egvpPrwcmComplexity_lt_fullTimeSvdComplexity_iff {N_svd T_svd N_f N_t : ℕ}
    (hNf : 0 < N_f) (hNt : 0 < N_t) (hT : 2 ≤ T_svd) (hN : 2 ≤ N_svd) :
    egvpPrwcmComplexity N_svd N_f N_t < fullTimeSvdComplexity N_svd T_svd N_f N_t ↔
      3 ≤ T_svd ∨ 3 ≤ N_svd := by
  rw [← sub_pos, fullTimeSvdComplexity_sub_egvpPrwcmComplexity]
  have hcube : 0 < (N_f : ℝ) ^ 3 * (N_t : ℝ) ^ 3 := by positivity
  rw [mul_pos_iff_of_pos_left hcube]
  refine ⟨fun hpos ↦ ?_, fun hor ↦ ?_⟩
  · by_contra! hle
    have hT2 : T_svd = 2 := by omega
    have hN2 : N_svd = 2 := by omega
    subst hT2 hN2
    norm_num at hpos
  · have hT' : (2 : ℝ) ≤ T_svd := by exact_mod_cast hT
    have hN' : (2 : ℝ) ≤ N_svd := by exact_mod_cast hN
    rcases hor with hT3 | hN3
    · have hT3' : (3 : ℝ) ≤ T_svd := by exact_mod_cast hT3
      nlinarith
    · have hN3' : (3 : ℝ) ≤ N_svd := by exact_mod_cast hN3
      nlinarith

/-- Sufficient strict complexity reduction from full-time SVD to EGVP-PRWCM when `T_svd, N_svd ≥ 2`
and at least one of `T_svd, N_svd` is `≥ 3`. -/
theorem egvpPrwcmComplexity_lt_fullTimeSvdComplexity {N_svd T_svd N_f N_t : ℕ}
    (hNf : 0 < N_f) (hNt : 0 < N_t) (hT : 2 ≤ T_svd) (hN : 2 ≤ N_svd)
    (hstrict : 3 ≤ T_svd ∨ 3 ≤ N_svd) :
    egvpPrwcmComplexity N_svd N_f N_t < fullTimeSvdComplexity N_svd T_svd N_f N_t :=
  (egvpPrwcmComplexity_lt_fullTimeSvdComplexity_iff hNf hNt hT hN).mpr hstrict

/-! ### Section 4: Complexity Reduction from EGVP-PRWCM to EGVP-PRCGM and 5G Dominance -/

/-- Exact factorization of the complexity reduction from EGVP-PRWCM to EGVP-PRCGM:
`N_svd * (N_f^3 * N_t^3 - N_r^5 * g_max^2 * M^2)`. -/
theorem egvpPrwcmComplexity_sub_egvpPrcgmComplexity (N_svd N_r g_max M N_f N_t : ℕ) :
    egvpPrwcmComplexity N_svd N_f N_t - egvpPrcgmComplexity N_svd N_r g_max M N_f N_t =
      (N_svd : ℝ) *
        ((N_f : ℝ) ^ 3 * (N_t : ℝ) ^ 3 - (N_r : ℝ) ^ 5 * (g_max : ℝ) ^ 2 * (M : ℝ) ^ 2) := by
  simp only [egvpPrwcmComplexity, egvpPrcgmComplexity, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

/-- Feedback-compression lower bound on the complexity reduction from EGVP-PRWCM to EGVP-PRCGM:
when `g_max ≤ N_s` and `N_f, N_t > 0`, the reduction is at least
`N_svd * N_f^2 * N_t^2 * (N_f * N_t - κ^2 * N_r^5)` where
`κ = feedbackCompressionRatio N_s M N_f N_t`. -/
theorem egvpPrwcmComplexity_sub_egvpPrcgmComplexity_ge_kappa
    {N_svd N_r g_max N_s M N_f N_t : ℕ} (hNf : 0 < N_f) (hNt : 0 < N_t)
    (hg : g_max ≤ N_s) :
    (N_svd : ℝ) * (N_f : ℝ) ^ 2 * (N_t : ℝ) ^ 2 *
        ((N_f : ℝ) * (N_t : ℝ) -
          (feedbackCompressionRatio N_s M N_f N_t) ^ 2 * (N_r : ℝ) ^ 5) ≤
      egvpPrwcmComplexity N_svd N_f N_t - egvpPrcgmComplexity N_svd N_r g_max M N_f N_t := by
  have hNf0 : (N_f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNf.ne'
  have hNt0 : (N_t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNt.ne'
  have hprod : (feedbackCompressionRatio N_s M N_f N_t) * ((N_f : ℝ) * (N_t : ℝ)) =
      (N_s : ℝ) * (M : ℝ) := by
    rw [feedbackCompressionRatio_def, Nat.cast_mul, Nat.cast_mul, div_mul_cancel₀ _
      (mul_ne_zero hNf0 hNt0)]
  have hlhs : (N_svd : ℝ) * (N_f : ℝ) ^ 2 * (N_t : ℝ) ^ 2 *
        ((N_f : ℝ) * (N_t : ℝ) -
          (feedbackCompressionRatio N_s M N_f N_t) ^ 2 * (N_r : ℝ) ^ 5) =
      (N_svd : ℝ) *
        ((N_f : ℝ) ^ 3 * (N_t : ℝ) ^ 3 - (N_r : ℝ) ^ 5 * (N_s : ℝ) ^ 2 * (M : ℝ) ^ 2) := by
    calc (N_svd : ℝ) * (N_f : ℝ) ^ 2 * (N_t : ℝ) ^ 2 *
          ((N_f : ℝ) * (N_t : ℝ) -
            (feedbackCompressionRatio N_s M N_f N_t) ^ 2 * (N_r : ℝ) ^ 5)
      _ = (N_svd : ℝ) * ((N_f : ℝ) ^ 3 * (N_t : ℝ) ^ 3 -
            (N_r : ℝ) ^ 5 *
              ((feedbackCompressionRatio N_s M N_f N_t) * ((N_f : ℝ) * (N_t : ℝ))) ^ 2) := by
          ring
      _ = (N_svd : ℝ) *
            ((N_f : ℝ) ^ 3 * (N_t : ℝ) ^ 3 - (N_r : ℝ) ^ 5 * (N_s : ℝ) ^ 2 * (M : ℝ) ^ 2) := by
          rw [hprod]; ring
  rw [hlhs, egvpPrwcmComplexity_sub_egvpPrcgmComplexity]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N_svd)
  have hg' : (g_max : ℝ) ≤ (N_s : ℝ) := by exact_mod_cast hg
  have hg2 : (g_max : ℝ) ^ 2 ≤ (N_s : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg g_max) hg' 2
  have hfac : (N_r : ℝ) ^ 5 * (g_max : ℝ) ^ 2 * (M : ℝ) ^ 2 ≤
      (N_r : ℝ) ^ 5 * (N_s : ℝ) ^ 2 * (M : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg2 (by positivity)) (by positivity)
  linarith

/-- Quantitative 5G complexity dominance: for `1 ≤ N_svd`, `N_r ≤ 4`, `g_max ≤ N_s`,
`feedbackCompressionRatio N_s M N_f N_t ≤ 1 / 4`, `16 ≤ N_t`, and `16 ≤ N_f`, EGVP-PRCGM has
strictly lower complexity than EGVP-PRWCM by at least `192 * N_svd * N_f^2 * N_t^2`. -/
theorem egvpPrwcmComplexity_sub_egvpPrcgmComplexity_fiveG_margin
    {N_svd N_r g_max N_s M N_f N_t : ℕ} (hNr : N_r ≤ 4) (hg : g_max ≤ N_s)
    (hκ : feedbackCompressionRatio N_s M N_f N_t ≤ 1 / 4) (hNt : 16 ≤ N_t) (hNf : 16 ≤ N_f) :
    192 * (N_svd : ℝ) * (N_f : ℝ) ^ 2 * (N_t : ℝ) ^ 2 ≤
      egvpPrwcmComplexity N_svd N_f N_t - egvpPrcgmComplexity N_svd N_r g_max M N_f N_t := by
  have hNf_pos : 0 < N_f := by omega
  have hNt_pos : 0 < N_t := by omega
  have hlow := egvpPrwcmComplexity_sub_egvpPrcgmComplexity_ge_kappa
    (N_svd := N_svd) (N_r := N_r) (M := M) hNf_pos hNt_pos hg
  have hκ0 : 0 ≤ feedbackCompressionRatio N_s M N_f N_t := by
    rw [feedbackCompressionRatio_def]; positivity
  have hκ2 : (feedbackCompressionRatio N_s M N_f N_t) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hκ0 hκ 2
  have hNr' : (N_r : ℝ) ≤ 4 := by exact_mod_cast hNr
  have hNr5 : (N_r : ℝ) ^ 5 ≤ (4 : ℝ) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg N_r) hNr' 5
  have hprod64 : (feedbackCompressionRatio N_s M N_f N_t) ^ 2 * (N_r : ℝ) ^ 5 ≤ 64 := by
    calc (feedbackCompressionRatio N_s M N_f N_t) ^ 2 * (N_r : ℝ) ^ 5
      _ ≤ (1 / 4 : ℝ) ^ 2 * (4 : ℝ) ^ 5 :=
          mul_le_mul hκ2 hNr5 (by positivity) (by positivity)
      _ = 64 := by norm_num
  have hNf' : (16 : ℝ) ≤ N_f := by exact_mod_cast hNf
  have hNt' : (16 : ℝ) ≤ N_t := by exact_mod_cast hNt
  have h256 : (256 : ℝ) ≤ (N_f : ℝ) * (N_t : ℝ) := by nlinarith
  have hgap : (192 : ℝ) ≤
      (N_f : ℝ) * (N_t : ℝ) -
        (feedbackCompressionRatio N_s M N_f N_t) ^ 2 * (N_r : ℝ) ^ 5 := by
    linarith
  have hpref : 0 ≤ (N_svd : ℝ) * (N_f : ℝ) ^ 2 * (N_t : ℝ) ^ 2 := by positivity
  calc 192 * (N_svd : ℝ) * (N_f : ℝ) ^ 2 * (N_t : ℝ) ^ 2
    _ = ((N_svd : ℝ) * (N_f : ℝ) ^ 2 * (N_t : ℝ) ^ 2) * 192 := by ring
    _ ≤ ((N_svd : ℝ) * (N_f : ℝ) ^ 2 * (N_t : ℝ) ^ 2) *
          ((N_f : ℝ) * (N_t : ℝ) -
            (feedbackCompressionRatio N_s M N_f N_t) ^ 2 * (N_r : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_left hgap hpref
    _ ≤ egvpPrwcmComplexity N_svd N_f N_t - egvpPrcgmComplexity N_svd N_r g_max M N_f N_t := hlow

/-- Strict 5G complexity dominance `egvpPrcgmComplexity < egvpPrwcmComplexity` for actual
angle-delay supports `S : Fin N_r → Finset ι` with `∀ r, (S r).card ≤ N_s`. -/
theorem egvpPrcgmComplexity_lt_egvpPrwcmComplexity_fiveG {ι : Type*} [DecidableEq ι]
    {N_svd N_r N_s M N_f N_t : ℕ} {S : Fin N_r → Finset ι}
    (hNsvd : 1 ≤ N_svd) (hNr : N_r ≤ 4) (hS : ∀ r : Fin N_r, (S r).card ≤ N_s)
    (hκ : feedbackCompressionRatio N_s M N_f N_t ≤ 1 / 4) (hNt : 16 ≤ N_t) (hNf : 16 ≤ N_f) :
    egvpPrcgmComplexity N_svd N_r (maxAngleDelayInterCard S) M N_f N_t <
      egvpPrwcmComplexity N_svd N_f N_t := by
  rw [← sub_pos]
  have hmargin := egvpPrwcmComplexity_sub_egvpPrcgmComplexity_fiveG_margin
    (N_svd := N_svd) hNr (maxAngleDelayInterCard_le hS) hκ hNt hNf
  have hNsvd' : (1 : ℝ) ≤ N_svd := by exact_mod_cast hNsvd
  have hNf' : (16 : ℝ) ≤ N_f := by exact_mod_cast hNf
  have hNt' : (16 : ℝ) ≤ N_t := by exact_mod_cast hNt
  have hpos : 0 < 192 * (N_svd : ℝ) * (N_f : ℝ) ^ 2 * (N_t : ℝ) ^ 2 := by positivity
  linarith

/-! ### Section 5: Dual-Polarized UPA Antenna Count and Simulation Table Specialization -/

/-- Total antenna count `N_v * N_h * P_t` of a multi-polarized uniform planar array with `N_v`
vertical elements, `N_h` horizontal elements, and `P_t` polarization directions. -/
def dualPolAntennaCount (N_v N_h P_t : ℕ) : ℕ :=
  N_v * N_h * P_t

theorem dualPolAntennaCount_def (N_v N_h P_t : ℕ) :
    dualPolAntennaCount N_v N_h P_t = N_v * N_h * P_t := by
  rfl

@[simp]
theorem dualPolAntennaCount_bs_default : dualPolAntennaCount 4 8 2 = 64 := by
  rfl

@[simp]
theorem dualPolAntennaCount_ue_default : dualPolAntennaCount 1 2 2 = 4 := by
  rfl

/-- Strict three-tier complexity hierarchy under the CDL-A simulation parameter configuration
(`(N_v, N_h, P_t)_BS = (4, 8, 2)`, `(N_v, N_h, P_t)_UE = (1, 2, 2)`, `N_f = 51`, `T_svd = 5`,
`L = 3`, `κ ≤ 1/4`) for every sample count `N_svd` satisfying `2 * 3 ≤ N_svd`. -/
theorem tableOne_strict_complexity_hierarchy {ι : Type*} [DecidableEq ι] {N_svd N_s M : ℕ}
    {S : Fin (dualPolAntennaCount 1 2 2) → Finset ι}
    (hNsvd : 2 * 3 ≤ N_svd)
    (hS : ∀ r, (S r).card ≤ N_s)
    (hκ : feedbackCompressionRatio N_s M 51 (dualPolAntennaCount 4 8 2) ≤ 1 / 4) :
    egvpPrcgmComplexity N_svd (dualPolAntennaCount 1 2 2) (maxAngleDelayInterCard S) M 51
        (dualPolAntennaCount 4 8 2) <
      egvpPrwcmComplexity N_svd 51 (dualPolAntennaCount 4 8 2) ∧
    egvpPrwcmComplexity N_svd 51 (dualPolAntennaCount 4 8 2) <
      fullTimeSvdComplexity N_svd 5 51 (dualPolAntennaCount 4 8 2) := by
  refine ⟨?_, ?_⟩
  · exact egvpPrcgmComplexity_lt_egvpPrwcmComplexity_fiveG (by omega) (by decide) hS hκ
      (by decide) (by decide)
  · exact egvpPrwcmComplexity_lt_fullTimeSvdComplexity (by decide) (by decide) (by decide)
      (by omega) (Or.inl (by decide))

/-- Concrete instantiation of the Table I strict complexity hierarchy at `(N_s, M) = (8, 1)`,
where `κ = 8 / (51 * 64) = 1 / 408 ≤ 1 / 4`. -/
theorem tableOne_strict_complexity_hierarchy_eight_one {ι : Type*} [DecidableEq ι] {N_svd : ℕ}
    {S : Fin (dualPolAntennaCount 1 2 2) → Finset ι}
    (hNsvd : 2 * 3 ≤ N_svd)
    (hS : ∀ r, (S r).card ≤ 8) :
    egvpPrcgmComplexity N_svd (dualPolAntennaCount 1 2 2) (maxAngleDelayInterCard S) 1 51
        (dualPolAntennaCount 4 8 2) <
      egvpPrwcmComplexity N_svd 51 (dualPolAntennaCount 4 8 2) ∧
    egvpPrwcmComplexity N_svd 51 (dualPolAntennaCount 4 8 2) <
      fullTimeSvdComplexity N_svd 5 51 (dualPolAntennaCount 4 8 2) := by
  refine tableOne_strict_complexity_hierarchy hNsvd hS ?_
  rw [feedbackCompressionRatio_def, dualPolAntennaCount_bs_default]
  norm_num

/-! ### Section 6: Multi-UE Complexity Scaling and Strict Hierarchy -/

/-- Total `K`-user leading complexity `(K : ℝ) * fullTimeSvdComplexity N_svd T_svd N_f N_t` of
full-time SVD precoding across `K` single-user streams. -/
def multiUeFullTimeSvdComplexity (K N_svd T_svd N_f N_t : ℕ) : ℝ :=
  (K : ℝ) * fullTimeSvdComplexity N_svd T_svd N_f N_t

theorem multiUeFullTimeSvdComplexity_def (K N_svd T_svd N_f N_t : ℕ) :
    multiUeFullTimeSvdComplexity K N_svd T_svd N_f N_t =
      (K : ℝ) * fullTimeSvdComplexity N_svd T_svd N_f N_t := by
  rfl

@[simp]
theorem multiUeFullTimeSvdComplexity_apply (K N_svd T_svd N_f N_t : ℕ) :
    multiUeFullTimeSvdComplexity K N_svd T_svd N_f N_t =
      (K : ℝ) * fullTimeSvdComplexity N_svd T_svd N_f N_t := by
  rfl

/-- Total `K`-user leading complexity `(K : ℝ) * egvpPrwcmComplexity N_svd N_f N_t` of the
wideband matrix eigenvector prediction scheme (EGVP-PRWCM). -/
def multiUeEgvpPrwcmComplexity (K N_svd N_f N_t : ℕ) : ℝ :=
  (K : ℝ) * egvpPrwcmComplexity N_svd N_f N_t

theorem multiUeEgvpPrwcmComplexity_def (K N_svd N_f N_t : ℕ) :
    multiUeEgvpPrwcmComplexity K N_svd N_f N_t =
      (K : ℝ) * egvpPrwcmComplexity N_svd N_f N_t := by
  rfl

@[simp]
theorem multiUeEgvpPrwcmComplexity_apply (K N_svd N_f N_t : ℕ) :
    multiUeEgvpPrwcmComplexity K N_svd N_f N_t =
      (K : ℝ) * egvpPrwcmComplexity N_svd N_f N_t := by
  rfl

/-- Total `K`-user leading complexity `(K : ℝ) * egvpPrcgmComplexity N_svd N_r g_max M N_f N_t` of
the channel Gram matrix eigenvector prediction scheme (EGVP-PRCGM). -/
def multiUeEgvpPrcgmComplexity (K N_svd N_r g_max M N_f N_t : ℕ) : ℝ :=
  (K : ℝ) * egvpPrcgmComplexity N_svd N_r g_max M N_f N_t

theorem multiUeEgvpPrcgmComplexity_def (K N_svd N_r g_max M N_f N_t : ℕ) :
    multiUeEgvpPrcgmComplexity K N_svd N_r g_max M N_f N_t =
      (K : ℝ) * egvpPrcgmComplexity N_svd N_r g_max M N_f N_t := by
  rfl

@[simp]
theorem multiUeEgvpPrcgmComplexity_apply (K N_svd N_r g_max M N_f N_t : ℕ) :
    multiUeEgvpPrcgmComplexity K N_svd N_r g_max M N_f N_t =
      (K : ℝ) * egvpPrcgmComplexity N_svd N_r g_max M N_f N_t := by
  rfl

/-- Strict three-tier `K`-user complexity hierarchy
`multiUeEgvpPrcgmComplexity < multiUeEgvpPrwcmComplexity < multiUeFullTimeSvdComplexity`
in the practical 5G parameter regime (`0 < K`, `2 ≤ N_svd`, `2 ≤ T_svd`,
`3 ≤ T_svd ∨ 3 ≤ N_svd`, `N_r ≤ 4`, `κ ≤ 1 / 4`, `16 ≤ N_t`, `16 ≤ N_f`). -/
theorem multiUe_strict_complexity_hierarchy_fiveG {ι : Type*} [DecidableEq ι]
    {K N_svd T_svd N_r N_s M N_f N_t : ℕ} {S : Fin N_r → Finset ι}
    (hK : 0 < K) (hNsvd : 2 ≤ N_svd) (hTsvd : 2 ≤ T_svd)
    (hstrict : 3 ≤ T_svd ∨ 3 ≤ N_svd) (hNr : N_r ≤ 4)
    (hS : ∀ r : Fin N_r, (S r).card ≤ N_s)
    (hκ : feedbackCompressionRatio N_s M N_f N_t ≤ 1 / 4)
    (hNt : 16 ≤ N_t) (hNf : 16 ≤ N_f) :
    multiUeEgvpPrcgmComplexity K N_svd N_r (maxAngleDelayInterCard S) M N_f N_t <
      multiUeEgvpPrwcmComplexity K N_svd N_f N_t ∧
    multiUeEgvpPrwcmComplexity K N_svd N_f N_t <
      multiUeFullTimeSvdComplexity K N_svd T_svd N_f N_t := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  simp only [multiUeEgvpPrcgmComplexity_apply, multiUeEgvpPrwcmComplexity_apply,
    multiUeFullTimeSvdComplexity_apply]
  refine ⟨mul_lt_mul_of_pos_left ?_ hKpos, mul_lt_mul_of_pos_left ?_ hKpos⟩
  · exact egvpPrcgmComplexity_lt_egvpPrwcmComplexity_fiveG (by omega) hNr hS hκ hNt hNf
  · exact egvpPrwcmComplexity_lt_fullTimeSvdComplexity (by omega) (by omega) hTsvd hNsvd hstrict

/-- Strict three-tier multi-UE complexity hierarchy for Table I's `K = 8` users under the
CDL-A simulation parameter configuration (`(N_v, N_h, P_t)_BS = (4, 8, 2)`,
`(N_v, N_h, P_t)_UE = (1, 2, 2)`, `N_f = 51`, `T_svd = 5`, `L = 3`, `κ ≤ 1 / 4`,
`2 * 3 ≤ N_svd`). -/
theorem tableOne_multiUe_strict_complexity_hierarchy {ι : Type*} [DecidableEq ι]
    {N_svd N_s M : ℕ} {S : Fin (dualPolAntennaCount 1 2 2) → Finset ι}
    (hNsvd : 2 * 3 ≤ N_svd)
    (hS : ∀ r, (S r).card ≤ N_s)
    (hκ : feedbackCompressionRatio N_s M 51 (dualPolAntennaCount 4 8 2) ≤ 1 / 4) :
    multiUeEgvpPrcgmComplexity 8 N_svd (dualPolAntennaCount 1 2 2)
        (maxAngleDelayInterCard S) M 51 (dualPolAntennaCount 4 8 2) <
      multiUeEgvpPrwcmComplexity 8 N_svd 51 (dualPolAntennaCount 4 8 2) ∧
    multiUeEgvpPrwcmComplexity 8 N_svd 51 (dualPolAntennaCount 4 8 2) <
      multiUeFullTimeSvdComplexity 8 N_svd 5 51 (dualPolAntennaCount 4 8 2) :=
  multiUe_strict_complexity_hierarchy_fiveG (by decide) (by omega) (by decide)
    (Or.inl (by decide)) (by decide) hS hκ (by decide) (by decide)

end Papers.arxiv_2410_04475
