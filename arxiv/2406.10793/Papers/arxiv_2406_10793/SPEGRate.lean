module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "Symplectic
   Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem",
   arXiv:2406.10793, https://arxiv.org/abs/2406.10793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10793.Defs

/-!
# SPEG+ Convergence Rates and Missing-`D` Counterexample (`arxiv-2406.10793`)

Formalizes the Lyapunov analysis and convergence rates of the Symplectic Projected Extra-gradient+
(SPEG+) method (`al:spegm`, `thm:spegrate`) from Ya-xiang Yuan and Yi Zhang, *Symplectic
Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem*
(`arXiv:2406.10793`) under standard Lean axioms.

## Main declarations

- General `s`-step SPEG+ identities and Lyapunov descent: `spegStepZ_eq_zTilde_sub`,
  `spegStepZHalf_eq_zTilde_sub`, `spegStepZ_sub_spegStepZHalf`,
  `spegStep_norm_f_sub_fHalf_sq_le`, `spegStep_lyap_diff_le`, `spegStepLyap_decomp`,
  `spegStepLyap_nonneg`, `spegStepLyap_antitone`, `spegStepLyap_le_zero`.
- General `s`-step SPEG+ rates and summability: `spegStep_norm_residual_sq_le`,
  `spegStep_rate_of_mem`, `spegStep_gap_le`, `spegStep_summable_residual_scaled`,
  `spegStep_summable_residual`, `spegStep_summable_normalCone_scaled`,
  `spegStep_summable_normalCone`.
- `thm:spegrate` (`s = 1 / L` specialization): `speg_lyap_diff_le`, `speg_rate_sq`, `speg_gap_le`,
  `speg_last_iterate_rate`, `speg_gap_rate`, `speg_summable_residual`,
  `speg_summable_residual_div_D`, `speg_summable_normalCone`.
- Counterexample and non-vacuity: `spegrate_missing_D_counterexample` and
  `speg_2d_constrained_vi_witness`.

## Source correspondence

- `Manuscript.tex:415-432` (`thm:spegrate`, `arXiv:2406.10793`)
- `Manuscript.tex:434-571` (proof of `thm:spegrate`, general `s`-step SPEG+ Lyapunov descent)

## Formalization Notes

- `Manuscript.tex:429` omits the factor `D` on the left-hand side (or equivalently `D` in the
  right-hand denominator `2D`, cf. `Manuscript.tex:567`). Both the repaired statement
  (`speg_summable_residual`, `speg_summable_residual_div_D`) and a compiling counterexample to the
  literal statement (`spegrate_missing_D_counterexample`) are proved below.
- Intermediate displays `Manuscript.tex:458, 518` omit the square exponent on
  `\norm{\tilde{C}_{k+1/2}}^2`; `spegStep_norm_f_sub_fHalf_sq_le` formalizes the squared form.
-/

public section

namespace Papers.arxiv_2406_10793

open Filter Metric MonotoneOperator Optimization Topology VariationalAnalysis
open scoped InnerProductSpace

section Helpers

private lemma le_mul_infDist_sq_of_forall_mem {H : Type*} [NormedAddCommGroup H]
    {S : Set H} (hS : S.Nonempty) {z₀ : H} {c K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y ∈ S, c ≤ K * ‖z₀ - y‖ ^ 2) : c ≤ K * Metric.infDist z₀ S ^ 2 := by
  by_cases hc : c ≤ 0
  · exact hc.trans (mul_nonneg hK (sq_nonneg _))
  · push Not at hc
    rcases eq_or_lt_of_le hK with rfl | hK_pos
    · rcases hS with ⟨y, hy⟩
      have hle := h y hy
      simp only [zero_mul] at hle
      linarith
    · have hsqrt : Real.sqrt (c / K) ≤ Metric.infDist z₀ S := by
        refine (Metric.le_infDist hS).mpr fun y hy ↦ ?_
        have hle := h y hy
        have hdiv : c / K ≤ dist z₀ y ^ 2 := by
          rw [dist_eq_norm, div_le_iff₀ hK_pos]
          linarith
        exact Real.sqrt_le_iff.mpr ⟨dist_nonneg, hdiv⟩
      have hsq : Real.sqrt (c / K) ^ 2 ≤ Metric.infDist z₀ S ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      rw [Real.sq_sqrt (div_nonneg hc.le hK_pos.le), div_le_iff₀ hK_pos] at hsq
      linarith

private lemma summable_and_tsum_le_of_lyap {E f : ℕ → ℝ} (hE : ∀ k, 0 ≤ E k)
    (hf : ∀ k, 0 ≤ f k) (hstep : ∀ k, E (k + 1) - E k ≤ -f k) :
    Summable f ∧ ∑' k, f k ≤ E 0 := by
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, f k ≤ E 0 := by
    intro N
    have h1 : ∑ k ∈ Finset.range N, f k ≤ ∑ k ∈ Finset.range N, (E k - E (k + 1)) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [hstep k]
    have h2 : ∑ k ∈ Finset.range N, (E k - E (k + 1)) = E 0 - E N := by
      have ht := Finset.sum_range_sub' E N
      linarith
    linarith [hE N]
  exact ⟨summable_of_sum_range_le hf hsum, Real.tsum_le_of_sum_range_le hf hsum⟩

end Helpers

section GeneralStepSPEG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Representation `z_{k+1} = \tilde{z}_{k+1} - s (F(z_{k+1/2}) + \tilde{C}_{k+1})` for the
general `s`-step SPEG+ scheme (Eq. (21) `eq:usefulthm2_d`). -/
theorem spegStepZ_eq_zTilde_sub (F : H → H) (C : Set H) {s : ℝ} (hs : s ≠ 0) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    spegStepZ F C s r D z₀ (k + 1) =
      spegStepZTilde F C s r D z₀ k -
        s • (F (spegStepZHalf F C s r D z₀ k) + spegStepCTilde F C s r D z₀ (k + 1)) := by
  have hc := congrArg (s • ·) (spegStepCTilde_succ F C s r D z₀ k)
  rw [smul_inv_smul₀ hs] at hc
  calc
    spegStepZ F C s r D z₀ (k + 1) =
        (spegStepZTilde F C s r D z₀ k - s • F (spegStepZHalf F C s r D z₀ k)) -
          (spegStepZTilde F C s r D z₀ k - s • F (spegStepZHalf F C s r D z₀ k) -
            spegStepZ F C s r D z₀ (k + 1)) := by abel
    _ = (spegStepZTilde F C s r D z₀ k - s • F (spegStepZHalf F C s r D z₀ k)) -
          s • spegStepCTilde F C s r D z₀ (k + 1) := by rw [← hc]
    _ = spegStepZTilde F C s r D z₀ k -
          s • (F (spegStepZHalf F C s r D z₀ k) + spegStepCTilde F C s r D z₀ (k + 1)) := by
      rw [smul_add]; abel

/-- Representation `z_{k+1/2} = \tilde{z}_{k+1} - \frac{ks}{k+r} F(z_k) - s \tilde{C}_{k+1/2}`
for the general `s`-step SPEG+ scheme (Eq. (22) `eq:usefulthm2_e`). -/
theorem spegStepZHalf_eq_zTilde_sub (F : H → H) (C : Set H) {s : ℝ} (hs : s ≠ 0) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    spegStepZHalf F C s r D z₀ k =
      spegStepZTilde F C s r D z₀ k -
        (((k : ℝ) * s) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k) -
        s • spegStepCHalfTilde F C s r D z₀ k := by
  have hc := congrArg (s • ·) (spegStepCHalfTilde_def F C s r D z₀ k)
  rw [smul_inv_smul₀ hs] at hc
  calc
    spegStepZHalf F C s r D z₀ k =
        (spegStepZTilde F C s r D z₀ k -
            (((k : ℝ) * s) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k)) -
          (spegStepZTilde F C s r D z₀ k -
            (((k : ℝ) * s) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k) -
            spegStepZHalf F C s r D z₀ k) := by abel
    _ = spegStepZTilde F C s r D z₀ k -
          (((k : ℝ) * s) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k) -
          s • spegStepCHalfTilde F C s r D z₀ k := by rw [← hc]

/-- Step difference `z_{k+1} - z_{k+1/2}` expressed in terms of `F` and the normal-cone
elements `\tilde{C}_{k+1}` and `\tilde{C}_{k+1/2}`. -/
theorem spegStepZ_sub_spegStepZHalf (F : H → H) (C : Set H) {s : ℝ} (hs : s ≠ 0) (r D : ℝ)
    (z₀ : H) (k : ℕ) :
    spegStepZ F C s r D z₀ (k + 1) - spegStepZHalf F C s r D z₀ k =
      s • (((k : ℝ) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k) -
        F (spegStepZHalf F C s r D z₀ k) - spegStepCTilde F C s r D z₀ (k + 1) +
        spegStepCHalfTilde F C s r D z₀ k) := by
  rw [spegStepZ_eq_zTilde_sub F C hs r D z₀ k, spegStepZHalf_eq_zTilde_sub F C hs r D z₀ k]
  have hkr : ((k : ℝ) * s) / ((k : ℝ) + r) = s * ((k : ℝ) / ((k : ℝ) + r)) := by ring
  simp only [hkr, ← smul_smul, smul_add, smul_sub]
  abel

private lemma spegStep_rel_a (F : H → H) (C : Set H) {s : ℝ} (hs : s ≠ 0) {r : ℝ}
    (hkr_ne : ∀ k : ℕ, (k : ℝ) + r ≠ 0) (D : ℝ) (z₀ : H) (k : ℕ) :
    (k : ℝ) • (spegStepZ F C s r D z₀ (k + 1) - spegStepZ F C s r D z₀ k) =
      r • (spegStepU F C s r D z₀ k - spegStepZ F C s r D z₀ (k + 1)) -
        (((k : ℝ) + r) * s) •
          (F (spegStepZHalf F C s r D z₀ k) + spegStepCTilde F C s r D z₀ (k + 1)) := by
  have hz1 := congrArg (((k : ℝ) + r) • ·) (spegStepZ_eq_zTilde_sub F C hs r D z₀ k)
  rw [spegStepZTilde_def, smul_sub, smul_add, smul_smul, smul_smul, smul_smul,
    mul_div_cancel₀ _ (hkr_ne k), mul_div_cancel₀ _ (hkr_ne k)] at hz1
  calc
    (k : ℝ) • (spegStepZ F C s r D z₀ (k + 1) - spegStepZ F C s r D z₀ k) =
        ((k : ℝ) + r) • spegStepZ F C s r D z₀ (k + 1) -
          (k : ℝ) • spegStepZ F C s r D z₀ k - r • spegStepZ F C s r D z₀ (k + 1) := by
      rw [add_smul, smul_sub]; abel
    _ = ((k : ℝ) • spegStepZ F C s r D z₀ k + r • spegStepU F C s r D z₀ k -
            (((k : ℝ) + r) * s) •
              (F (spegStepZHalf F C s r D z₀ k) + spegStepCTilde F C s r D z₀ (k + 1))) -
          (k : ℝ) • spegStepZ F C s r D z₀ k - r • spegStepZ F C s r D z₀ (k + 1) := by
      rw [hz1]
    _ = r • (spegStepU F C s r D z₀ k - spegStepZ F C s r D z₀ (k + 1)) -
          (((k : ℝ) + r) * s) •
            (F (spegStepZHalf F C s r D z₀ k) + spegStepCTilde F C s r D z₀ (k + 1)) := by
      rw [smul_sub]; abel

private lemma spegStep_rel_b (F : H → H) (C : Set H) {s : ℝ} (hs : s ≠ 0) {r : ℝ}
    (hkr_ne : ∀ k : ℕ, (k : ℝ) + r ≠ 0) (D : ℝ) (z₀ : H) (k : ℕ) :
    r • (spegStepZ F C s r D z₀ k - spegStepU F C s r D z₀ k) =
      -(((k : ℝ) + r) • (spegStepZ F C s r D z₀ (k + 1) - spegStepZ F C s r D z₀ k)) -
        (((k : ℝ) + r) * s) •
          (F (spegStepZHalf F C s r D z₀ k) + spegStepCTilde F C s r D z₀ (k + 1)) := by
  have ha := spegStep_rel_a F C hs hkr_ne D z₀ k
  calc
    r • (spegStepZ F C s r D z₀ k - spegStepU F C s r D z₀ k) =
        -(r • (spegStepU F C s r D z₀ k - spegStepZ F C s r D z₀ (k + 1))) -
          r • (spegStepZ F C s r D z₀ (k + 1) - spegStepZ F C s r D z₀ k) := by
      rw [smul_sub, smul_sub, smul_sub]; abel
    _ = -((k : ℝ) • (spegStepZ F C s r D z₀ (k + 1) - spegStepZ F C s r D z₀ k) +
            (((k : ℝ) + r) * s) •
              (F (spegStepZHalf F C s r D z₀ k) + spegStepCTilde F C s r D z₀ (k + 1))) -
          r • (spegStepZ F C s r D z₀ (k + 1) - spegStepZ F C s r D z₀ k) := by
      rw [ha]; abel
    _ = -(((k : ℝ) + r) • (spegStepZ F C s r D z₀ (k + 1) - spegStepZ F C s r D z₀ k)) -
          (((k : ℝ) + r) * s) •
            (F (spegStepZHalf F C s r D z₀ k) + spegStepCTilde F C s r D z₀ (k + 1)) := by
      rw [add_smul]; abel

/-- Midpoint Lipschitz and normal-cone squared error bound (Eq. (25) `eq:usefulthm3_c`,
generalized to arbitrary step size `s > 0`). -/
theorem spegStep_norm_f_sub_fHalf_sq_le [CompleteSpace H] {F : H → H} {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {s : ℝ} (hs : 0 < s)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖) (r D : ℝ) (z₀ : H) (k : ℕ) :
    ‖F (spegStepZ F C s r D z₀ (k + 1)) - F (spegStepZHalf F C s r D z₀ k)‖ ^ 2 ≤
      ‖((k : ℝ) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k) -
          F (spegStepZHalf F C s r D z₀ k) - spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2 -
        ‖spegStepCHalfTilde F C s r D z₀ k‖ ^ 2 := by
  have hlip := pow_le_pow_left₀ (norm_nonneg _)
    (hF_lip (spegStepZ F C s r D z₀ (k + 1)) (spegStepZHalf F C s r D z₀ k)) 2
  rw [mul_pow] at hlip
  have hch := spegStepCHalfTilde_mem hC_ne hC_closed hC_conv F hs r D z₀ k
  have hz1 := spegStepZ_mem_succ hC_ne hC_closed hC_conv F s r D z₀ k
  have hinner : 0 ≤ ⟪spegStepCHalfTilde F C s r D z₀ k,
      spegStepZHalf F C s r D z₀ k - spegStepZ F C s r D z₀ (k + 1)⟫_ℝ := by
    have hle := (mem_convexNormalCone_iff.mp hch).2 _ hz1
    rw [← neg_sub (spegStepZ F C s r D z₀ (k + 1)), inner_neg_right]
    linarith
  have hproj :
      ‖spegStepZ F C s r D z₀ (k + 1) - spegStepZHalf F C s r D z₀ k‖ ^ 2 ≤
        ‖spegStepZ F C s r D z₀ (k + 1) - spegStepZHalf F C s r D z₀ k -
            s • spegStepCHalfTilde F C s r D z₀ k‖ ^ 2 -
          s ^ 2 * ‖spegStepCHalfTilde F C s r D z₀ k‖ ^ 2 := by
    rw [norm_sub_sq_real (spegStepZ F C s r D z₀ (k + 1) - spegStepZHalf F C s r D z₀ k)
        (s • spegStepCHalfTilde F C s r D z₀ k),
      norm_smul, Real.norm_of_nonneg hs.le, mul_pow, real_inner_smul_right, real_inner_comm]
    have hneg : ⟪spegStepCHalfTilde F C s r D z₀ k,
        spegStepZ F C s r D z₀ (k + 1) - spegStepZHalf F C s r D z₀ k⟫_ℝ =
        -⟪spegStepCHalfTilde F C s r D z₀ k,
          spegStepZHalf F C s r D z₀ k - spegStepZ F C s r D z₀ (k + 1)⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [hneg]
    nlinarith [hs.le, hinner]
  have hsub :
      spegStepZ F C s r D z₀ (k + 1) - spegStepZHalf F C s r D z₀ k -
          s • spegStepCHalfTilde F C s r D z₀ k =
        s • (((k : ℝ) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k) -
          F (spegStepZHalf F C s r D z₀ k) - spegStepCTilde F C s r D z₀ (k + 1)) := by
    rw [spegStepZ_sub_spegStepZHalf F C hs.ne' r D z₀ k, smul_add]
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg hs.le, mul_pow] at hproj
  have hmul := mul_le_mul_of_nonneg_left hproj (sq_nonneg (s⁻¹))
  have hs_ne : s ≠ 0 := hs.ne'
  calc
    ‖F (spegStepZ F C s r D z₀ (k + 1)) - F (spegStepZHalf F C s r D z₀ k)‖ ^ 2 ≤
        s⁻¹ ^ 2 * ‖spegStepZ F C s r D z₀ (k + 1) - spegStepZHalf F C s r D z₀ k‖ ^ 2 := hlip
    _ ≤ s⁻¹ ^ 2 *
          (s ^ 2 *
              ‖((k : ℝ) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k) -
                  F (spegStepZHalf F C s r D z₀ k) - spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2 -
            s ^ 2 * ‖spegStepCHalfTilde F C s r D z₀ k‖ ^ 2) := hmul
    _ = ‖((k : ℝ) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k) -
            F (spegStepZHalf F C s r D z₀ k) - spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2 -
          ‖spegStepCHalfTilde F C s r D z₀ k‖ ^ 2 := by
        field_simp [hs_ne]

private lemma spegStep_lyap_s_terms_eq (f₀ f₁ fh c₀ c₁ ch : H) {m r s D : ℝ}
    (hmr : m + r ≠ 0) :
    (D * (m + 1) ^ 2 * s / 2) * ‖f₁ + c₁‖ ^ 2 -
        (D * m ^ 2 * s / 2) * ‖f₀ + c₀‖ ^ 2 +
        (D ^ 2 * (2 * m + r + 1) / 2) * ‖f₁ + c₁‖ ^ 2 -
        D * (m + r) ^ 2 * s * ⟪f₁ + c₁, fh + c₁⟫_ℝ +
        D * m * (m + r) * s * ⟪f₀, fh + c₁⟫_ℝ +
        D * m ^ 2 * s * ⟪c₀, f₀⟫_ℝ +
        D * m * (m + r) * s * ⟪c₀, ch⟫_ℝ =
      -(D / 2) * ((r - 1) * s - D) * (2 * m + r + 1) * ‖f₁ + c₁‖ ^ 2 -
        (D * s / 2) * ‖(m + r) • ch - m • c₀‖ ^ 2 +
        (D * s / 2) *
          ((m + r) ^ 2 * ‖f₁ - fh‖ ^ 2 -
            (m + r) ^ 2 * ‖(m / (m + r)) • f₀ - fh - c₁‖ ^ 2 +
            (m + r) ^ 2 * ‖ch‖ ^ 2) := by
  have h1 : ‖f₁ + c₁‖ ^ 2 = ‖f₁‖ ^ 2 + 2 * ⟪f₁, c₁⟫_ℝ + ‖c₁‖ ^ 2 := norm_add_sq_real f₁ c₁
  have h2 : ‖f₀ + c₀‖ ^ 2 = ‖f₀‖ ^ 2 + 2 * ⟪f₀, c₀⟫_ℝ + ‖c₀‖ ^ 2 := norm_add_sq_real f₀ c₀
  have h3 : ‖(m + r) • ch - m • c₀‖ ^ 2 =
      (m + r) ^ 2 * ‖ch‖ ^ 2 - 2 * ((m + r) * m) * ⟪ch, c₀⟫_ℝ + m ^ 2 * ‖c₀‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have h4 : ‖f₁ - fh‖ ^ 2 = ‖f₁‖ ^ 2 - 2 * ⟪f₁, fh⟫_ℝ + ‖fh‖ ^ 2 := norm_sub_sq_real f₁ fh
  have h5 : ‖(m / (m + r)) • f₀ - fh - c₁‖ ^ 2 =
      (m / (m + r)) ^ 2 * ‖f₀‖ ^ 2 - 2 * (m / (m + r)) * ⟪f₀, fh + c₁⟫_ℝ +
        (‖fh‖ ^ 2 + 2 * ⟪fh, c₁⟫_ℝ + ‖c₁‖ ^ 2) := by
    rw [sub_sub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, norm_add_sq_real]
    ring
  have h6 : ⟪f₁ + c₁, fh + c₁⟫_ℝ = ⟪f₁, fh⟫_ℝ + ⟪f₁, c₁⟫_ℝ + ⟪fh, c₁⟫_ℝ + ‖c₁‖ ^ 2 := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_comm c₁ fh]
    ring
  have h7 : ⟪f₀, fh + c₁⟫_ℝ = ⟪f₀, fh⟫_ℝ + ⟪f₀, c₁⟫_ℝ := inner_add_right f₀ fh c₁
  have hc0f0 : ⟪c₀, f₀⟫_ℝ = ⟪f₀, c₀⟫_ℝ := real_inner_comm f₀ c₀
  have hc0ch : ⟪c₀, ch⟫_ℝ = ⟪ch, c₀⟫_ℝ := real_inner_comm ch c₀
  rw [h1, h2, h3, h4, h5, h6, h7, hc0f0, hc0ch]
  field_simp [hmr]
  ring

private lemma spegStep_lyap_diff_alg (z₀ z₁ zh c₀ c₁ ch u₀ u₁ f₀ f₁ fh z_star : H)
    {m r s D : ℝ} (hr0 : r ≠ 0) (hmr : m + r ≠ 0)
    (hu₁ : u₁ = u₀ - (D / r) • (f₁ + c₁))
    (hrel_a : m • (z₁ - z₀) = r • (u₀ - z₁) - ((m + r) * s) • (fh + c₁))
    (hrel_b : r • (z₀ - u₀) = -((m + r) • (z₁ - z₀)) - ((m + r) * s) • (fh + c₁))
    (hzh_rel : z₁ + s • (fh + c₁) = zh + ((m * s) / (m + r)) • f₀ + s • ch) :
    ((D * (m + 1) ^ 2 * s / 2) * ‖f₁ + c₁‖ ^ 2 +
        D * r * (m + 1) * ⟪f₁ + c₁, z₁ - u₁⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u₁ - z_star‖ ^ 2) -
      ((D * m ^ 2 * s / 2) * ‖f₀ + c₀‖ ^ 2 +
        D * r * m * ⟪f₀ + c₀, z₀ - u₀⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u₀ - z_star‖ ^ 2) =
    -(D / 2) * ((r - 1) * s - D) * (2 * m + r + 1) * ‖f₁ + c₁‖ ^ 2 -
      (D * s / 2) * ‖(m + r) • ch - m • c₀‖ ^ 2 +
      (D * s / 2) * ((m + r) ^ 2 * ‖f₁ - fh‖ ^ 2 -
        (m + r) ^ 2 * ‖(m / (m + r)) • f₀ - fh - c₁‖ ^ 2 + (m + r) ^ 2 * ‖ch‖ ^ 2) -
      D * r * (r - 1) * ⟪f₁ + c₁, z₁ - z_star⟫_ℝ -
      D * m * (m + r) * ⟪f₁ - f₀, z₁ - z₀⟫_ℝ -
      D * m * (m + r) * ⟪c₁, z₁ - z₀⟫_ℝ +
      D * m * (m + r) * ⟪c₀, zh - z₀⟫_ℝ := by
  let T₁ : H := f₁ + c₁
  let T₀ : H := f₀ + c₀
  have hIII : ((r ^ 3 - r ^ 2) / 2) * (‖u₁ - z_star‖ ^ 2 - ‖u₀ - z_star‖ ^ 2) =
      -D * r * (r - 1) * ⟪T₁, u₀ - z_star⟫_ℝ + (D ^ 2 * (r - 1) / 2) * ‖T₁‖ ^ 2 := by
    have hdiff : ‖u₁ - z_star‖ ^ 2 - ‖u₀ - z_star‖ ^ 2 =
        -2 * (D / r) * ⟪T₁, u₀ - z_star⟫_ℝ + (D / r) ^ 2 * ‖T₁‖ ^ 2 := by
      have hu : u₁ - z_star = (u₀ - z_star) - (D / r) • T₁ := by
        rw [hu₁]; abel
      rw [hu, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm (u₀ - z_star) T₁]
      ring
    rw [hdiff]
    field_simp [hr0]
  have hz₁u₁ : ⟪T₁, z₁ - u₁⟫_ℝ = ⟪T₁, z₁ - u₀⟫_ℝ + (D / r) * ‖T₁‖ ^ 2 := by
    have hz : z₁ - u₁ = (z₁ - u₀) + (D / r) • T₁ := by
      rw [hu₁]; abel
    rw [hz, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hu₀zs : ⟪T₁, u₀ - z_star⟫_ℝ = ⟪T₁, z₁ - z_star⟫_ℝ - ⟪T₁, z₁ - u₀⟫_ℝ := by
    have hz : u₀ - z_star = (z₁ - z_star) - (z₁ - u₀) := by abel
    rw [hz, inner_sub_right]
  have hz₁u₀ : r * ⟪T₁, z₁ - u₀⟫_ℝ =
      -m * ⟪T₁, z₁ - z₀⟫_ℝ - (m + r) * s * ⟪T₁, fh + c₁⟫_ℝ := by
    have hr_mul : r • (z₁ - u₀) = -m • (z₁ - z₀) - ((m + r) * s) • (fh + c₁) := by
      calc
        r • (z₁ - u₀) = -(r • (u₀ - z₁)) := by rw [← smul_neg, neg_sub]
        _ = -(m • (z₁ - z₀) + ((m + r) * s) • (fh + c₁)) := by rw [hrel_a]; abel
        _ = -m • (z₁ - z₀) - ((m + r) * s) • (fh + c₁) := by rw [neg_smul]; abel
    have h := congrArg (⟪T₁, ·⟫_ℝ) hr_mul
    simp only [inner_sub_right, real_inner_smul_right, neg_smul, inner_neg_right] at h ⊢
    linarith
  have hz₀u₀ : r * ⟪T₀, z₀ - u₀⟫_ℝ =
      -(m + r) * ⟪T₀, z₁ - z₀⟫_ℝ - (m + r) * s * ⟪T₀, fh + c₁⟫_ℝ := by
    have h := congrArg (⟪T₀, ·⟫_ℝ) hrel_b
    simp only [inner_sub_right, real_inner_smul_right, inner_neg_right] at h ⊢
    linarith
  have hcombine_u :
      D * r * (m + 1) * ⟪T₁, z₁ - u₁⟫_ℝ - D * r * m * ⟪T₀, z₀ - u₀⟫_ℝ +
          ((r ^ 3 - r ^ 2) / 2) * (‖u₁ - z_star‖ ^ 2 - ‖u₀ - z_star‖ ^ 2) =
        (D ^ 2 * (2 * m + r + 1) / 2) * ‖T₁‖ ^ 2 -
          D * r * (r - 1) * ⟪T₁, z₁ - z_star⟫_ℝ -
          D * m * (m + r) * ⟪T₁ - T₀, z₁ - z₀⟫_ℝ -
          D * (m + r) ^ 2 * s * ⟪T₁, fh + c₁⟫_ℝ +
          D * m * (m + r) * s * ⟪T₀, fh + c₁⟫_ℝ := by
    rw [hIII, hz₁u₁, hu₀zs]
    have h1 : D * r * (m + 1) * (⟪T₁, z₁ - u₀⟫_ℝ + (D / r) * ‖T₁‖ ^ 2) -
          D * r * m * ⟪T₀, z₀ - u₀⟫_ℝ +
          (-D * r * (r - 1) * (⟪T₁, z₁ - z_star⟫_ℝ - ⟪T₁, z₁ - u₀⟫_ℝ) +
            (D ^ 2 * (r - 1) / 2) * ‖T₁‖ ^ 2) =
        D * (m + r) * (r * ⟪T₁, z₁ - u₀⟫_ℝ) - D * m * (r * ⟪T₀, z₀ - u₀⟫_ℝ) +
          (D ^ 2 * (2 * m + r + 1) / 2) * ‖T₁‖ ^ 2 - D * r * (r - 1) * ⟪T₁, z₁ - z_star⟫_ℝ := by
      field_simp [hr0]
      ring
    rw [h1, hz₁u₀, hz₀u₀, inner_sub_left]
    ring
  have hT_split :
      -D * m * (m + r) * ⟪T₁ - T₀, z₁ - z₀⟫_ℝ + D * m * (m + r) * s * ⟪T₀, fh + c₁⟫_ℝ =
        -D * m * (m + r) * ⟪f₁ - f₀, z₁ - z₀⟫_ℝ -
          D * m * (m + r) * ⟪c₁, z₁ - z₀⟫_ℝ +
          D * m * (m + r) * ⟪c₀, zh - z₀⟫_ℝ +
          D * m * (m + r) * s * ⟪f₀, fh + c₁⟫_ℝ +
          D * m ^ 2 * s * ⟪c₀, f₀⟫_ℝ +
          D * m * (m + r) * s * ⟪c₀, ch⟫_ℝ := by
    have hzh : zh - z₀ = (z₁ - z₀) + s • (fh + c₁) - ((m * s) / (m + r)) • f₀ - s • ch := by
      calc
        zh - z₀ = (zh + ((m * s) / (m + r)) • f₀ + s • ch) - ((m * s) / (m + r)) • f₀ -
            s • ch - z₀ := by abel
        _ = (z₁ + s • (fh + c₁)) - ((m * s) / (m + r)) • f₀ - s • ch - z₀ := by rw [← hzh_rel]
        _ = (z₁ - z₀) + s • (fh + c₁) - ((m * s) / (m + r)) • f₀ - s • ch := by abel
    have hc0 : ⟪c₀, zh - z₀⟫_ℝ =
        ⟪c₀, z₁ - z₀⟫_ℝ + s * ⟪c₀, fh + c₁⟫_ℝ -
          ((m * s) / (m + r)) * ⟪c₀, f₀⟫_ℝ - s * ⟪c₀, ch⟫_ℝ := by
      rw [hzh, inner_sub_right, inner_sub_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    have hTdiff : ⟪T₁ - T₀, z₁ - z₀⟫_ℝ =
        ⟪f₁ - f₀, z₁ - z₀⟫_ℝ + ⟪c₁, z₁ - z₀⟫_ℝ - ⟪c₀, z₁ - z₀⟫_ℝ := by
      have h : T₁ - T₀ = (f₁ - f₀) + c₁ - c₀ := by dsimp [T₁, T₀]; abel
      rw [h, inner_sub_left, inner_add_left]
    have hT0 : ⟪T₀, fh + c₁⟫_ℝ = ⟪f₀, fh + c₁⟫_ℝ + ⟪c₀, fh + c₁⟫_ℝ :=
      inner_add_left f₀ c₀ (fh + c₁)
    rw [hTdiff, hT0, hc0]
    field_simp [hmr]
    ring
  have hs_eq := spegStep_lyap_s_terms_eq f₀ f₁ fh c₀ c₁ ch (s := s) (D := D) hmr
  calc
    ((D * (m + 1) ^ 2 * s / 2) * ‖f₁ + c₁‖ ^ 2 +
        D * r * (m + 1) * ⟪f₁ + c₁, z₁ - u₁⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u₁ - z_star‖ ^ 2) -
      ((D * m ^ 2 * s / 2) * ‖f₀ + c₀‖ ^ 2 +
        D * r * m * ⟪f₀ + c₀, z₀ - u₀⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u₀ - z_star‖ ^ 2) =
        ((D * (m + 1) ^ 2 * s / 2) * ‖T₁‖ ^ 2 - (D * m ^ 2 * s / 2) * ‖T₀‖ ^ 2) +
          (D * r * (m + 1) * ⟪T₁, z₁ - u₁⟫_ℝ - D * r * m * ⟪T₀, z₀ - u₀⟫_ℝ +
            ((r ^ 3 - r ^ 2) / 2) * (‖u₁ - z_star‖ ^ 2 - ‖u₀ - z_star‖ ^ 2)) := by
          dsimp [T₁, T₀]; ring
    _ = ((D * (m + 1) ^ 2 * s / 2) * ‖T₁‖ ^ 2 - (D * m ^ 2 * s / 2) * ‖T₀‖ ^ 2 +
            (D ^ 2 * (2 * m + r + 1) / 2) * ‖T₁‖ ^ 2 -
            D * (m + r) ^ 2 * s * ⟪T₁, fh + c₁⟫_ℝ +
            D * m * (m + r) * s * ⟪f₀, fh + c₁⟫_ℝ +
            D * m ^ 2 * s * ⟪c₀, f₀⟫_ℝ +
            D * m * (m + r) * s * ⟪c₀, ch⟫_ℝ) -
          D * r * (r - 1) * ⟪T₁, z₁ - z_star⟫_ℝ -
          D * m * (m + r) * ⟪f₁ - f₀, z₁ - z₀⟫_ℝ -
          D * m * (m + r) * ⟪c₁, z₁ - z₀⟫_ℝ +
          D * m * (m + r) * ⟪c₀, zh - z₀⟫_ℝ := by
          rw [hcombine_u]
          linear_combination hT_split
    _ = -(D / 2) * ((r - 1) * s - D) * (2 * m + r + 1) * ‖f₁ + c₁‖ ^ 2 -
          (D * s / 2) * ‖(m + r) • ch - m • c₀‖ ^ 2 +
          (D * s / 2) * ((m + r) ^ 2 * ‖f₁ - fh‖ ^ 2 -
            (m + r) ^ 2 * ‖(m / (m + r)) • f₀ - fh - c₁‖ ^ 2 + (m + r) ^ 2 * ‖ch‖ ^ 2) -
          D * r * (r - 1) * ⟪f₁ + c₁, z₁ - z_star⟫_ℝ -
          D * m * (m + r) * ⟪f₁ - f₀, z₁ - z₀⟫_ℝ -
          D * m * (m + r) * ⟪c₁, z₁ - z₀⟫_ℝ +
          D * m * (m + r) * ⟪c₀, zh - z₀⟫_ℝ := by
          dsimp [T₁, T₀]
          linear_combination hs_eq

/-- One-step Lyapunov descent inequality for the general `s`-step SPEG+ scheme
(`Manuscript.tex:549-551` generalized to step size `s > 0`). -/
theorem spegStep_lyap_diff_le [CompleteSpace H] {F : H → H} {C : Set H} {s r D : ℝ}
    {z₀ z_star : H} (hs : 0 < s) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D)
    (hz : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C))) (k : ℕ) :
    spegStepLyap F C s r D z₀ z_star (k + 1) - spegStepLyap F C s r D z₀ z_star k ≤
      -(D / 2) * ((r - 1) * s - D) * (2 * (k : ℝ) + r + 1) *
          ‖F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2 -
        (D * s / 2) *
          ‖((k : ℝ) + r) • spegStepCHalfTilde F C s r D z₀ k -
            (k : ℝ) • spegStepCTilde F C s r D z₀ k‖ ^ 2 := by
  have hr0 : r ≠ 0 := by linarith
  have hkr_ne : ∀ j : ℕ, (j : ℝ) + r ≠ 0 := fun j ↦ by
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hzh_rel :
      spegStepZ F C s r D z₀ (k + 1) +
          s • (F (spegStepZHalf F C s r D z₀ k) + spegStepCTilde F C s r D z₀ (k + 1)) =
        spegStepZHalf F C s r D z₀ k +
          (((k : ℝ) * s) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k) +
          s • spegStepCHalfTilde F C s r D z₀ k := by
    rw [spegStepZ_eq_zTilde_sub F C hs.ne' r D z₀ k,
      spegStepZHalf_eq_zTilde_sub F C hs.ne' r D z₀ k]
    abel
  have halg := spegStep_lyap_diff_alg
    (spegStepZ F C s r D z₀ k) (spegStepZ F C s r D z₀ (k + 1))
    (spegStepZHalf F C s r D z₀ k) (spegStepCTilde F C s r D z₀ k)
    (spegStepCTilde F C s r D z₀ (k + 1)) (spegStepCHalfTilde F C s r D z₀ k)
    (spegStepU F C s r D z₀ k) (spegStepU F C s r D z₀ (k + 1))
    (F (spegStepZ F C s r D z₀ k)) (F (spegStepZ F C s r D z₀ (k + 1)))
    (F (spegStepZHalf F C s r D z₀ k)) z_star hr0 (hkr_ne k)
    (spegStepU_succ F C s r D z₀ k)
    (spegStep_rel_a F C hs.ne' hkr_ne D z₀ k)
    (spegStep_rel_b F C hs.ne' hkr_ne D z₀ k) hzh_rel
  rw [spegStepLyap_def, spegStepLyap_def]
  push_cast
  rw [halg]
  have hlip_err := spegStep_norm_f_sub_fHalf_sq_le hC_ne hC_closed hC_conv hs hF_lip r D z₀ k
  have hterm1 :
      (D * s / 2) *
          (((k : ℝ) + r) ^ 2 *
              ‖F (spegStepZ F C s r D z₀ (k + 1)) - F (spegStepZHalf F C s r D z₀ k)‖ ^ 2 -
            ((k : ℝ) + r) ^ 2 *
              ‖((k : ℝ) / ((k : ℝ) + r)) • F (spegStepZ F C s r D z₀ k) -
                  F (spegStepZHalf F C s r D z₀ k) -
                  spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2 +
            ((k : ℝ) + r) ^ 2 * ‖spegStepCHalfTilde F C s r D z₀ k‖ ^ 2) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have hmul := mul_le_mul_of_nonneg_left hlip_err (sq_nonneg ((k : ℝ) + r))
    linarith
  have hmono_op : IsSetMonotone (opAdd (ofFun F) (convexNormalCone C)) :=
    isSetMonotone_opAdd (isSetMonotone_ofFun_iff.mpr hF_mono) (isSetMonotone_convexNormalCone C)
  have hT1_mem := spegStepTildeT_mem_succ hC_ne hC_closed hC_conv F hs r D z₀ k
  have hz_mem : (0 : H) ∈ opAdd (ofFun F) (convexNormalCone C) z_star :=
    mem_zeroSet_iff.mp hz
  have hgap_nonneg : 0 ≤
      ⟪F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1),
        spegStepZ F C s r D z₀ (k + 1) - z_star⟫_ℝ := by
    have hle := (isSetMonotone_iff.mp hmono_op) hT1_mem hz_mem
    rw [sub_zero, real_inner_comm] at hle
    exact hle
  have hterm2 :
      -D * r * (r - 1) *
          ⟪F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1),
            spegStepZ F C s r D z₀ (k + 1) - z_star⟫_ℝ ≤ 0 := by
    have hc : 0 ≤ D * r * (r - 1) := by
      have : 0 < r - 1 := sub_pos.mpr hr
      positivity
    nlinarith
  have hF_diff : 0 ≤
      ⟪F (spegStepZ F C s r D z₀ (k + 1)) - F (spegStepZ F C s r D z₀ k),
        spegStepZ F C s r D z₀ (k + 1) - spegStepZ F C s r D z₀ k⟫_ℝ :=
    isMonotoneOperator_iff.mp hF_mono _ _
  have hterm3 :
      -D * (k : ℝ) * ((k : ℝ) + r) *
          ⟪F (spegStepZ F C s r D z₀ (k + 1)) - F (spegStepZ F C s r D z₀ k),
            spegStepZ F C s r D z₀ (k + 1) - spegStepZ F C s r D z₀ k⟫_ℝ ≤ 0 := by
    have hc : 0 ≤ D * (k : ℝ) * ((k : ℝ) + r) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : 0 ≤ (k : ℝ) + r := by linarith
      positivity
    nlinarith
  have hterm4 :
      -D * (k : ℝ) * ((k : ℝ) + r) *
          ⟪spegStepCTilde F C s r D z₀ (k + 1),
            spegStepZ F C s r D z₀ (k + 1) - spegStepZ F C s r D z₀ k⟫_ℝ ≤ 0 := by
    cases k with
    | zero => simp
    | succ k' =>
      have hc1 := spegStepCTilde_mem_succ hC_ne hC_closed hC_conv F hs r D z₀ (k' + 1)
      have hz0 := spegStepZ_mem_succ hC_ne hC_closed hC_conv F s r D z₀ k'
      have hle := (mem_convexNormalCone_iff.mp hc1).2 _ hz0
      have hneg : 0 ≤ ⟪spegStepCTilde F C s r D z₀ (k' + 1 + 1),
          spegStepZ F C s r D z₀ (k' + 1 + 1) - spegStepZ F C s r D z₀ (k' + 1)⟫_ℝ := by
        rw [← neg_sub (spegStepZ F C s r D z₀ (k' + 1)), inner_neg_right]
        linarith
      have hc : 0 ≤ D * ((k' + 1 : ℕ) : ℝ) * (((k' + 1 : ℕ) : ℝ) + r) := by
        have hk0 : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have : 0 ≤ ((k' + 1 : ℕ) : ℝ) + r := by linarith
        positivity
      nlinarith
  have hterm5 :
      D * (k : ℝ) * ((k : ℝ) + r) *
          ⟪spegStepCTilde F C s r D z₀ k,
            spegStepZHalf F C s r D z₀ k - spegStepZ F C s r D z₀ k⟫_ℝ ≤ 0 := by
    cases k with
    | zero => simp
    | succ k' =>
      have hc0 := spegStepCTilde_mem_succ hC_ne hC_closed hC_conv F hs r D z₀ k'
      have hzh := spegStepZHalf_mem hC_ne hC_closed hC_conv F s r D z₀ (k' + 1)
      have hle := (mem_convexNormalCone_iff.mp hc0).2 _ hzh
      have hc : 0 ≤ D * ((k' + 1 : ℕ) : ℝ) * (((k' + 1 : ℕ) : ℝ) + r) := by
        have hk0 : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have : 0 ≤ ((k' + 1 : ℕ) : ℝ) + r := by linarith
        positivity
      exact mul_nonpos_of_nonneg_of_nonpos hc hle
  linarith

/-- Decomposition of `spegStepLyap` into three terms that are nonnegative whenever
`0 < D ≤ (r - 1) * s` (`Manuscript.tex:557-558` generalized to `s`). -/
theorem spegStepLyap_decomp (F : H → H) (C : Set H) (s : ℝ) {r : ℝ} (hr : 1 < r) (D : ℝ)
    (z₀ z_star : H) (k : ℕ) :
    spegStepLyap F C s r D z₀ z_star k =
      (D * s / 2 - D ^ 2 / (2 * (r - 1))) * (k : ℝ) ^ 2 *
          ‖F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k‖ ^ 2 +
        D * r * (k : ℝ) *
          ⟪F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k,
            spegStepZ F C s r D z₀ k - z_star⟫_ℝ +
        (1 / 2 : ℝ) *
          ‖(D * (k : ℝ) / Real.sqrt (r - 1)) •
              (F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k) -
            Real.sqrt (r ^ 3 - r ^ 2) • (spegStepU F C s r D z₀ k - z_star)‖ ^ 2 := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hr3 : 0 ≤ r ^ 3 - r ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (r ^ 3 - r ^ 2) = r * Real.sqrt (r - 1) := by
    have hfac : r ^ 3 - r ^ 2 = r ^ 2 * (r - 1) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (by linarith)]
  have hsq1 : Real.sqrt (r - 1) ^ 2 = r - 1 := Real.sq_sqrt hr1.le
  have hsq2 : Real.sqrt (r ^ 3 - r ^ 2) ^ 2 = r ^ 3 - r ^ 2 := Real.sq_sqrt hr3
  have hsq1_ne : Real.sqrt (r - 1) ≠ 0 := (Real.sqrt_pos.mpr hr1).ne'
  rw [spegStepLyap_def,
    norm_sub_sq_real ((D * (k : ℝ) / Real.sqrt (r - 1)) • _) (Real.sqrt (r ^ 3 - r ^ 2) • _),
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    mul_pow, sq_abs, hsq2, real_inner_smul_left, real_inner_smul_right, div_pow, hsq1, hsqrt]
  have hz_eq :
      ⟪F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k,
          spegStepZ F C s r D z₀ k - spegStepU F C s r D z₀ k⟫_ℝ =
        ⟪F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k,
            spegStepZ F C s r D z₀ k - z_star⟫_ℝ -
          ⟪F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k,
            spegStepU F C s r D z₀ k - z_star⟫_ℝ := by
    have hsub : spegStepZ F C s r D z₀ k - spegStepU F C s r D z₀ k =
        (spegStepZ F C s r D z₀ k - z_star) - (spegStepU F C s r D z₀ k - z_star) := by abel
    rw [hsub, inner_sub_right]
  rw [hz_eq]
  field_simp [hr1.ne', hsq1_ne]
  ring

private lemma spegStep_inner_nonneg [CompleteSpace H] {F : H → H} {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {s : ℝ} (hs : 0 < s)
    (hF_mono : IsMonotoneOperator F) (r D : ℝ) {z₀ z_star : H}
    (hz : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C))) (k : ℕ) :
    0 ≤ (k : ℝ) *
      ⟪F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k,
        spegStepZ F C s r D z₀ k - z_star⟫_ℝ := by
  cases k with
  | zero => simp
  | succ k' =>
    have hmono : IsSetMonotone (opAdd (ofFun F) (convexNormalCone C)) :=
      isSetMonotone_opAdd (isSetMonotone_ofFun_iff.mpr hF_mono) (isSetMonotone_convexNormalCone C)
    have hmem := spegStepTildeT_mem_succ hC_ne hC_closed hC_conv F hs r D z₀ k'
    have hz_mem : (0 : H) ∈ opAdd (ofFun F) (convexNormalCone C) z_star :=
      mem_zeroSet_iff.mp hz
    have hle := (isSetMonotone_iff.mp hmono) hmem hz_mem
    rw [sub_zero, real_inner_comm] at hle
    exact mul_nonneg (Nat.cast_nonneg _) hle

/-- Nonnegativity of `spegStepLyap` under `1 < r` and `0 < D ≤ (r - 1) * s`. -/
theorem spegStepLyap_nonneg [CompleteSpace H] {F : H → H} {C : Set H} {s r D : ℝ}
    {z₀ z_star : H} (hs : 0 < s) (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D)
    (hD_le : D ≤ (r - 1) * s) (hz : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)))
    (k : ℕ) :
    0 ≤ spegStepLyap F C s r D z₀ z_star k := by
  rw [spegStepLyap_decomp F C s hr D z₀ z_star k]
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hc1 : 0 ≤ D * s / 2 - D ^ 2 / (2 * (r - 1)) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith
  have h1 : 0 ≤ (D * s / 2 - D ^ 2 / (2 * (r - 1))) * (k : ℝ) ^ 2 *
      ‖F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k‖ ^ 2 := by positivity
  have h2 : 0 ≤ D * r * (k : ℝ) *
      ⟪F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k,
        spegStepZ F C s r D z₀ k - z_star⟫_ℝ := by
    have hi := spegStep_inner_nonneg hC_ne hC_closed hC_conv hs hF_mono r D (z₀ := z₀) hz k
    have hdr : 0 ≤ D * r := by positivity
    nlinarith
  have h3 : 0 ≤ (1 / 2 : ℝ) *
      ‖(D * (k : ℝ) / Real.sqrt (r - 1)) •
          (F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k) -
        Real.sqrt (r ^ 3 - r ^ 2) • (spegStepU F C s r D z₀ k - z_star)‖ ^ 2 := by positivity
  linarith

/-- Monotonicity (`Antitone`) of `spegStepLyap` along iterations under `0 < D ≤ (r - 1) * s`. -/
theorem spegStepLyap_antitone [CompleteSpace H] {F : H → H} {C : Set H} {s r D : ℝ}
    {z₀ z_star : H} (hs : 0 < s) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) * s)
    (hz : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C))) :
    Antitone (spegStepLyap F C s r D z₀ z_star) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdiff := spegStep_lyap_diff_le (z₀ := z₀) hs hF_lip hF_mono hC_ne hC_closed hC_conv
    hr hD_pos hz k
  have hr1 : 0 ≤ (r - 1) * s - D := sub_nonneg.mpr hD_le
  have hk : 0 ≤ 2 * (k : ℝ) + r + 1 := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have h1 : 0 ≤ (D / 2) * ((r - 1) * s - D) * (2 * (k : ℝ) + r + 1) *
      ‖F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2 := by
    positivity
  have h2 : 0 ≤ (D * s / 2) *
      ‖((k : ℝ) + r) • spegStepCHalfTilde F C s r D z₀ k -
        (k : ℝ) • spegStepCTilde F C s r D z₀ k‖ ^ 2 := by positivity
  linarith

/-- Upper bound `spegStepLyap ... k ≤ ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2`. -/
theorem spegStepLyap_le_zero [CompleteSpace H] {F : H → H} {C : Set H} {s r D : ℝ}
    {z₀ z_star : H} (hs : 0 < s) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) * s)
    (hz : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C))) (k : ℕ) :
    spegStepLyap F C s r D z₀ z_star k ≤ ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 :=
  (spegStepLyap_antitone hs hF_lip hF_mono hC_ne hC_closed hC_conv hr hD_pos hD_le hz
    (Nat.zero_le k)).trans_eq (spegStepLyap_zero F C s r D z₀ z_star)

/-- Residual squared norm bound for the general `s`-step SPEG+ scheme. -/
theorem spegStep_norm_residual_sq_le [CompleteSpace H] {F : H → H} {C : Set H} {s r D : ℝ}
    {z₀ z_star : H} (hs : 0 < s) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) * s)
    (hz : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C))) (k : ℕ) :
    (D * s / 2 - D ^ 2 / (2 * (r - 1))) * (k : ℝ) ^ 2 *
        ‖F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k‖ ^ 2 ≤
      ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
  have hle := spegStepLyap_le_zero (z₀ := z₀) hs hF_lip hF_mono hC_ne hC_closed hC_conv hr hD_pos
    hD_le hz k
  rw [spegStepLyap_decomp F C s hr D z₀ z_star k] at hle
  have h2 : 0 ≤ D * r * (k : ℝ) *
      ⟪F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k,
        spegStepZ F C s r D z₀ k - z_star⟫_ℝ := by
    have hi := spegStep_inner_nonneg hC_ne hC_closed hC_conv hs hF_mono r D (z₀ := z₀) hz k
    have hdr : 0 ≤ D * r := by positivity
    nlinarith
  have h3 : 0 ≤ (1 / 2 : ℝ) *
      ‖(D * (k : ℝ) / Real.sqrt (r - 1)) •
          (F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k) -
        Real.sqrt (r ^ 3 - r ^ 2) • (spegStepU F C s r D z₀ k - z_star)‖ ^ 2 := by positivity
  linarith

/-- Weighted `infDist` residual bound for the general `s`-step SPEG+ scheme (`k ≥ 1`). -/
theorem spegStep_rate_of_mem [CompleteSpace H] {F : H → H} {C : Set H} {s r D : ℝ} {z₀ : H}
    (hs : 0 < s) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) * s)
    (hzer : (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    (s / 2 - D / (2 * (r - 1))) * (k : ℝ) ^ 2 *
        Metric.infDist 0 (opAdd (ofFun F) (convexNormalCone C) (spegStepZ F C s r D z₀ k)) ^ 2 ≤
      ((r ^ 3 - r ^ 2) / (2 * D)) *
        Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by
  have hr3 : 0 ≤ (r ^ 3 - r ^ 2) / (2 * D) := by
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    have : 0 ≤ r ^ 3 - r ^ 2 := by nlinarith
    positivity
  refine le_mul_infDist_sq_of_forall_mem hzer hr3 fun z_star hz ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmem := spegStepCTilde_mem_succ hC_ne hC_closed hC_conv F hs r D z₀ m
  have hdist : Metric.infDist 0
      (opAdd (ofFun F) (convexNormalCone C) (spegStepZ F C s r D z₀ (m + 1))) ≤
      ‖F (spegStepZ F C s r D z₀ (m + 1)) + spegStepCTilde F C s r D z₀ (m + 1)‖ :=
    infDist_zero_opAdd_le_norm hmem
  have hdist_sq : Metric.infDist 0
      (opAdd (ofFun F) (convexNormalCone C) (spegStepZ F C s r D z₀ (m + 1))) ^ 2 ≤
      ‖F (spegStepZ F C s r D z₀ (m + 1)) + spegStepCTilde F C s r D z₀ (m + 1)‖ ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg hdist 2
  have hc : 0 ≤ D * s / 2 - D ^ 2 / (2 * (r - 1)) := by
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith
  have hmul : (D * s / 2 - D ^ 2 / (2 * (r - 1))) * ((m + 1 : ℕ) : ℝ) ^ 2 *
      Metric.infDist 0
        (opAdd (ofFun F) (convexNormalCone C) (spegStepZ F C s r D z₀ (m + 1))) ^ 2 ≤
      (D * s / 2 - D ^ 2 / (2 * (r - 1))) * ((m + 1 : ℕ) : ℝ) ^ 2 *
        ‖F (spegStepZ F C s r D z₀ (m + 1)) + spegStepCTilde F C s r D z₀ (m + 1)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hdist_sq (by positivity)
  have hbound := spegStep_norm_residual_sq_le (z₀ := z₀) hs hF_lip hF_mono hC_ne hC_closed hC_conv
    hr hD_pos hD_le hz (m + 1)
  have hdiv := mul_le_mul_of_nonneg_left (hmul.trans hbound) (inv_nonneg.mpr hD_pos.le)
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hr1_ne : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'
  calc
    (s / 2 - D / (2 * (r - 1))) * ((m + 1 : ℕ) : ℝ) ^ 2 *
        Metric.infDist 0
          (opAdd (ofFun F) (convexNormalCone C) (spegStepZ F C s r D z₀ (m + 1))) ^ 2 =
        D⁻¹ * ((D * s / 2 - D ^ 2 / (2 * (r - 1))) * ((m + 1 : ℕ) : ℝ) ^ 2 *
          Metric.infDist 0
            (opAdd (ofFun F) (convexNormalCone C) (spegStepZ F C s r D z₀ (m + 1))) ^ 2) := by
        field_simp [hD_ne, hr1_ne]
    _ ≤ D⁻¹ * (((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2) := hdiv
    _ = ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2 := by ring

/-- Weighted variational-inequality gap bound for the general `s`-step SPEG+ scheme. -/
theorem spegStep_gap_le [CompleteSpace H] {F : H → H} {C : Set H} {s r D : ℝ}
    {z₀ z_star : H} (hs : 0 < s) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) * s)
    (hz : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C))) (k : ℕ) :
    D * r * (k : ℝ) *
        ⟪F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k,
          spegStepZ F C s r D z₀ k - z_star⟫_ℝ ≤
      ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
  have hle := spegStepLyap_le_zero (z₀ := z₀) hs hF_lip hF_mono hC_ne hC_closed hC_conv hr hD_pos
    hD_le hz k
  rw [spegStepLyap_decomp F C s hr D z₀ z_star k] at hle
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hc1 : 0 ≤ D * s / 2 - D ^ 2 / (2 * (r - 1)) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith
  have h1 : 0 ≤ (D * s / 2 - D ^ 2 / (2 * (r - 1))) * (k : ℝ) ^ 2 *
      ‖F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k‖ ^ 2 := by positivity
  have h3 : 0 ≤ (1 / 2 : ℝ) *
      ‖(D * (k : ℝ) / Real.sqrt (r - 1)) •
          (F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k) -
        Real.sqrt (r ^ 3 - r ^ 2) • (spegStepU F C s r D z₀ k - z_star)‖ ^ 2 := by positivity
  linarith

/-- Scaled residual summability (`D` factor retained on LHS) for the general `s`-step SPEG+
scheme (`Manuscript.tex:567` generalized to `s`). -/
theorem spegStep_summable_residual_scaled [CompleteSpace H] {F : H → H} {C : Set H} {s r D : ℝ}
    {z₀ : H} (hs : 0 < s) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) * s)
    (hzer : (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty) :
    Summable (fun k : ℕ ↦ (D / 2) * ((r - 1) * s - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2) ∧
      (∑' k : ℕ, (D / 2) * ((r - 1) * s - D) * (2 * (k : ℝ) + r + 1) *
          ‖F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2) ≤
        ((r ^ 3 - r ^ 2) / 2) *
          Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by
  let f : ℕ → ℝ := fun k ↦ (D / 2) * ((r - 1) * s - D) * (2 * (k : ℝ) + r + 1) *
    ‖F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by
    have hr1 : 0 ≤ (r - 1) * s - D := sub_nonneg.mpr hD_le
    have hk : 0 ≤ 2 * (k : ℝ) + r + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    dsimp [f]
    positivity
  have hpoint : ∀ z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)),
      Summable f ∧ ∑' k, f k ≤ ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
    intro z_star hz
    have hlyap := summable_and_tsum_le_of_lyap
      (spegStepLyap_nonneg (z₀ := z₀) hs hF_mono hC_ne hC_closed hC_conv hr hD_pos hD_le hz) hf_nn
      fun k ↦ by
        have hd := spegStep_lyap_diff_le (z₀ := z₀) hs hF_lip hF_mono hC_ne hC_closed hC_conv
          hr hD_pos hz k
        have h2 : 0 ≤ (D * s / 2) *
            ‖((k : ℝ) + r) • spegStepCHalfTilde F C s r D z₀ k -
              (k : ℝ) • spegStepCTilde F C s r D z₀ k‖ ^ 2 := by positivity
        dsimp [f]
        linarith
    simpa [spegStepLyap_zero] using hlyap
  rcases hzer with ⟨z_star0, hz0⟩
  have hsum := (hpoint z_star0 hz0).1
  have hr3 : 0 ≤ (r ^ 3 - r ^ 2) / 2 := by
    have : 0 ≤ r ^ 3 - r ^ 2 := by nlinarith
    positivity
  refine ⟨hsum, le_mul_infDist_sq_of_forall_mem ⟨z_star0, hz0⟩ hr3 fun z_star hz ↦ ?_⟩
  exact (hpoint z_star hz).2

/-- Residual summability (`D` in denominator of RHS) for the general `s`-step SPEG+ scheme. -/
theorem spegStep_summable_residual [CompleteSpace H] {F : H → H} {C : Set H} {s r D : ℝ}
    {z₀ : H} (hs : 0 < s) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) * s)
    (hzer : (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty) :
    Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * ((r - 1) * s - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2) ∧
      (∑' k : ℕ, (1 / 2 : ℝ) * ((r - 1) * s - D) * (2 * (k : ℝ) + r + 1) *
          ‖F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2) ≤
        ((r ^ 3 - r ^ 2) / (2 * D)) *
          Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by
  have hscaled := spegStep_summable_residual_scaled (z₀ := z₀) hs hF_lip hF_mono hC_ne hC_closed
    hC_conv hr hD_pos hD_le hzer
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hfun : (fun k : ℕ ↦ (1 / 2 : ℝ) * ((r - 1) * s - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2) =
      (fun k : ℕ ↦ D⁻¹ * ((D / 2) * ((r - 1) * s - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2)) := by
    ext k
    field_simp [hD_ne]
  rw [hfun]
  refine ⟨hscaled.1.mul_left D⁻¹, ?_⟩
  rw [tsum_mul_left]
  have hle := mul_le_mul_of_nonneg_left hscaled.2 (inv_nonneg.mpr hD_pos.le)
  calc
    D⁻¹ * ∑' k : ℕ, (D / 2) * ((r - 1) * s - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2 ≤
        D⁻¹ * (((r ^ 3 - r ^ 2) / 2) *
          Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2) := hle
    _ = ((r ^ 3 - r ^ 2) / (2 * D)) *
        Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by ring

/-- Scaled normal-cone summability (`D` factor retained on LHS) for the general `s`-step
SPEG+ scheme (`Manuscript.tex:568` generalized to `s`). -/
theorem spegStep_summable_normalCone_scaled [CompleteSpace H] {F : H → H} {C : Set H} {s r D : ℝ}
    {z₀ : H} (hs : 0 < s) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) * s)
    (hzer : (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty) :
    Summable (fun k : ℕ ↦ (D * s / 2) *
        ‖((k : ℝ) + r) • spegStepCHalfTilde F C s r D z₀ k -
          (k : ℝ) • spegStepCTilde F C s r D z₀ k‖ ^ 2) ∧
      (∑' k : ℕ, (D * s / 2) *
          ‖((k : ℝ) + r) • spegStepCHalfTilde F C s r D z₀ k -
            (k : ℝ) • spegStepCTilde F C s r D z₀ k‖ ^ 2) ≤
        ((r ^ 3 - r ^ 2) / 2) *
          Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by
  let f : ℕ → ℝ := fun k ↦ (D * s / 2) *
    ‖((k : ℝ) + r) • spegStepCHalfTilde F C s r D z₀ k -
      (k : ℝ) • spegStepCTilde F C s r D z₀ k‖ ^ 2
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by
    dsimp [f]
    positivity
  have hpoint : ∀ z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)),
      Summable f ∧ ∑' k, f k ≤ ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
    intro z_star hz
    have hlyap := summable_and_tsum_le_of_lyap
      (spegStepLyap_nonneg (z₀ := z₀) hs hF_mono hC_ne hC_closed hC_conv hr hD_pos hD_le hz) hf_nn
      fun k ↦ by
        have hd := spegStep_lyap_diff_le (z₀ := z₀) hs hF_lip hF_mono hC_ne hC_closed hC_conv
          hr hD_pos hz k
        have hr1 : 0 ≤ (r - 1) * s - D := sub_nonneg.mpr hD_le
        have hk : 0 ≤ 2 * (k : ℝ) + r + 1 := by
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
        have h1 : 0 ≤ (D / 2) * ((r - 1) * s - D) * (2 * (k : ℝ) + r + 1) *
            ‖F (spegStepZ F C s r D z₀ (k + 1)) +
              spegStepCTilde F C s r D z₀ (k + 1)‖ ^ 2 := by positivity
        dsimp [f]
        linarith
    simpa [spegStepLyap_zero] using hlyap
  rcases hzer with ⟨z_star0, hz0⟩
  have hsum := (hpoint z_star0 hz0).1
  have hr3 : 0 ≤ (r ^ 3 - r ^ 2) / 2 := by
    have : 0 ≤ r ^ 3 - r ^ 2 := by nlinarith
    positivity
  refine ⟨hsum, le_mul_infDist_sq_of_forall_mem ⟨z_star0, hz0⟩ hr3 fun z_star hz ↦ ?_⟩
  exact (hpoint z_star hz).2

/-- Normal-cone midpoint summability (`D` in denominator of RHS) for the general `s`-step SPEG+
scheme (`Manuscript.tex:430` generalized to `s`). -/
theorem spegStep_summable_normalCone [CompleteSpace H] {F : H → H} {C : Set H} {s r D : ℝ}
    {z₀ : H} (hs : 0 < s) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) * s)
    (hzer : (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty) :
    Summable (fun k : ℕ ↦ (((k : ℝ) + r) ^ 2 * s / 2) *
        ‖spegStepCHalfTilde F C s r D z₀ k -
          ((k : ℝ) / ((k : ℝ) + r)) • spegStepCTilde F C s r D z₀ k‖ ^ 2) ∧
      (∑' k : ℕ, (((k : ℝ) + r) ^ 2 * s / 2) *
          ‖spegStepCHalfTilde F C s r D z₀ k -
            ((k : ℝ) / ((k : ℝ) + r)) • spegStepCTilde F C s r D z₀ k‖ ^ 2) ≤
        ((r ^ 3 - r ^ 2) / (2 * D)) *
          Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by
  have hscaled := spegStep_summable_normalCone_scaled (z₀ := z₀) hs hF_lip hF_mono hC_ne hC_closed
    hC_conv hr hD_pos hD_le hzer
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hfun : (fun k : ℕ ↦ (((k : ℝ) + r) ^ 2 * s / 2) *
        ‖spegStepCHalfTilde F C s r D z₀ k -
          ((k : ℝ) / ((k : ℝ) + r)) • spegStepCTilde F C s r D z₀ k‖ ^ 2) =
      (fun k : ℕ ↦ D⁻¹ * ((D * s / 2) *
        ‖((k : ℝ) + r) • spegStepCHalfTilde F C s r D z₀ k -
          (k : ℝ) • spegStepCTilde F C s r D z₀ k‖ ^ 2)) := by
    ext k
    have hkr_pos : 0 < (k : ℝ) + r := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hvec : ((k : ℝ) + r) • spegStepCHalfTilde F C s r D z₀ k -
          (k : ℝ) • spegStepCTilde F C s r D z₀ k =
        ((k : ℝ) + r) • (spegStepCHalfTilde F C s r D z₀ k -
          ((k : ℝ) / ((k : ℝ) + r)) • spegStepCTilde F C s r D z₀ k) := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ hkr_pos.ne']
    rw [hvec, norm_smul, Real.norm_of_nonneg hkr_pos.le, mul_pow]
    field_simp [hD_ne]
  rw [hfun]
  refine ⟨hscaled.1.mul_left D⁻¹, ?_⟩
  rw [tsum_mul_left]
  have hle := mul_le_mul_of_nonneg_left hscaled.2 (inv_nonneg.mpr hD_pos.le)
  calc
    D⁻¹ * ∑' k : ℕ, (D * s / 2) *
        ‖((k : ℝ) + r) • spegStepCHalfTilde F C s r D z₀ k -
          (k : ℝ) • spegStepCTilde F C s r D z₀ k‖ ^ 2 ≤
        D⁻¹ * (((r ^ 3 - r ^ 2) / 2) *
          Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2) := hle
    _ = ((r ^ 3 - r ^ 2) / (2 * D)) *
        Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by ring

end GeneralStepSPEG

section SPEGRateTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma speg_lip_inv {F : H → H} {L : ℝ} (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) :
    ∀ x y : H, ‖F x - F y‖ ≤ (1 / L)⁻¹ * ‖x - y‖ := by
  simpa [one_div] using hF

private lemma speg_D_le_mul {r L D : ℝ} (hD_le : D ≤ (r - 1) / L) :
    D ≤ (r - 1) * (1 / L) := by
  simpa [div_eq_mul_inv] using hD_le

/-- One-step Lyapunov descent inequality for SPEG+ (`al:spegm`, `s = 1 / L`). -/
theorem speg_lyap_diff_le [CompleteSpace H] {F : H → H} {C : Set H} {L r D : ℝ}
    {z₀ z_star : H} (hL : 0 < L) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D)
    (hz : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C))) (k : ℕ) :
    spegLyap F C L r D z₀ z_star (k + 1) - spegLyap F C L r D z₀ z_star k ≤
      -(D / 2) * ((r - 1) / L - D) * (2 * (k : ℝ) + r + 1) *
          ‖F (spegZ F C L r D z₀ (k + 1)) + spegCTilde F C L r D z₀ (k + 1)‖ ^ 2 -
        (D / (2 * L)) *
          ‖((k : ℝ) + r) • spegCHalfTilde F C L r D z₀ k -
            (k : ℝ) • spegCTilde F C L r D z₀ k‖ ^ 2 := by
  have hs : 0 < 1 / L := one_div_pos.mpr hL
  have hstep := spegStep_lyap_diff_le (z₀ := z₀) hs (speg_lip_inv hF_lip) hF_mono hC_ne hC_closed
    hC_conv hr hD_pos hz k
  simp only [← spegLyap_def, ← spegZ_def, ← spegCTilde_def, ← spegCHalfTilde_def] at hstep
  have hcoef1 : (r - 1) * (1 / L) - D = (r - 1) / L - D := by ring
  have hcoef2 : D * (1 / L) / 2 = D / (2 * L) := by ring
  rwa [hcoef1, hcoef2] at hstep

/-- Weighted `infDist` residual bound of `thm:spegrate` (`Manuscript.tex:419`). -/
theorem speg_rate_sq [CompleteSpace H] {F : H → H} {C : Set H} {L r D : ℝ} {z₀ : H}
    (hL : 0 < L) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) / L)
    (hzer : (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    (1 / (2 * L) - D / (2 * (r - 1))) * (k : ℝ) ^ 2 *
        Metric.infDist 0 (opAdd (ofFun F) (convexNormalCone C) (spegZ F C L r D z₀ k)) ^ 2 ≤
      ((r ^ 3 - r ^ 2) / (2 * D)) *
        Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by
  have hrate := spegStep_rate_of_mem (z₀ := z₀) (one_div_pos.mpr hL) (speg_lip_inv hF_lip) hF_mono
    hC_ne hC_closed hC_conv hr hD_pos (speg_D_le_mul hD_le) hzer hk
  rw [← spegZ_def] at hrate
  have hcoef : (1 / L) / 2 = 1 / (2 * L) := by ring
  rwa [hcoef] at hrate

/-- Weighted variational-inequality gap bound of `thm:spegrate` (`Manuscript.tex:420`). -/
theorem speg_gap_le [CompleteSpace H] {F : H → H} {C : Set H} {L r D : ℝ} {z₀ z_star : H}
    (hL : 0 < L) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) / L)
    (hz : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C))) (k : ℕ) :
    D * r * (k : ℝ) *
        ⟪F (spegZ F C L r D z₀ k) + spegCTilde F C L r D z₀ k,
          spegZ F C L r D z₀ k - z_star⟫_ℝ ≤
      ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
  have hgap := spegStep_gap_le (z₀ := z₀) (one_div_pos.mpr hL) (speg_lip_inv hF_lip) hF_mono hC_ne
    hC_closed hC_conv hr hD_pos (speg_D_le_mul hD_le) hz k
  rwa [← spegZ_def, ← spegCTilde_def] at hgap

/-- Explicit `O(1 / k^2)` last-iterate residual rate of `thm:spegrate` (`Manuscript.tex:424`). -/
theorem speg_last_iterate_rate [CompleteSpace H] {F : H → H} {C : Set H} {L r D : ℝ} {z₀ : H}
    (hL : 0 < L) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_lt : D < (r - 1) / L)
    (hzer : (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    Metric.infDist 0 (opAdd (ofFun F) (convexNormalCone C) (spegZ F C L r D z₀ k)) ^ 2 ≤
      (r ^ 2 * (r - 1) ^ 2 / (((r - 1) / L * D - D ^ 2) * (k : ℝ) ^ 2)) *
        Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by
  have hrate :=
    speg_rate_sq (z₀ := z₀) hL hF_lip hF_mono hC_ne hC_closed hC_conv hr hD_pos hD_lt.le hzer hk
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc_pos : 0 < (1 / (2 * L) - D / (2 * (r - 1))) * (k : ℝ) ^ 2 := by
    have hc : 0 < 1 / (2 * L) - D / (2 * (r - 1)) := by
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
      rw [lt_div_iff₀ hL] at hD_lt
      linarith
    positivity
  have hdiv := mul_le_mul_of_nonneg_left hrate (inv_nonneg.mpr hc_pos.le)
  have hL_ne : L ≠ 0 := hL.ne'
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hc_ne : 1 / (2 * L) - D / (2 * (r - 1)) ≠ 0 := by
    intro heq
    rw [heq, zero_mul] at hc_pos
    exact lt_irrefl 0 hc_pos
  have hrLD : r - 1 - L * D ≠ 0 := by
    rw [lt_div_iff₀ hL] at hD_lt
    linarith
  have hden : (r - 1) / L * D - D ^ 2 ≠ 0 := by
    have hpos : 0 < (r - 1) / L * D - D ^ 2 := by
      have : 0 < (r - 1) / L - D := sub_pos.mpr hD_lt
      nlinarith
    exact hpos.ne'
  calc
    Metric.infDist 0 (opAdd (ofFun F) (convexNormalCone C) (spegZ F C L r D z₀ k)) ^ 2 =
        ((1 / (2 * L) - D / (2 * (r - 1))) * (k : ℝ) ^ 2)⁻¹ *
          ((1 / (2 * L) - D / (2 * (r - 1))) * (k : ℝ) ^ 2 *
            Metric.infDist 0
              (opAdd (ofFun F) (convexNormalCone C) (spegZ F C L r D z₀ k)) ^ 2) := by
        field_simp [hc_ne, hk_ne, hrLD]
    _ ≤ ((1 / (2 * L) - D / (2 * (r - 1))) * (k : ℝ) ^ 2)⁻¹ *
          (((r ^ 3 - r ^ 2) / (2 * D)) *
            Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2) := hdiv
    _ = (r ^ 2 * (r - 1) ^ 2 / (((r - 1) / L * D - D ^ 2) * (k : ℝ) ^ 2)) *
          Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by
        field_simp [hL_ne, hD_ne, hk_ne, hr1.ne', hc_ne, hden]

/-- Explicit `O(1 / k)` variational-inequality gap rate of `thm:spegrate`
(`Manuscript.tex:425`). -/
theorem speg_gap_rate [CompleteSpace H] {F : H → H} {C : Set H} {L r D : ℝ} {z₀ z_star : H}
    (hL : 0 < L) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) / L)
    (hz : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)))
    {k : ℕ} (hk : 1 ≤ k) :
    ⟪F (spegZ F C L r D z₀ k) + spegCTilde F C L r D z₀ k,
        spegZ F C L r D z₀ k - z_star⟫_ℝ ≤
      ((r ^ 2 - r) / (2 * D * (k : ℝ))) * ‖z₀ - z_star‖ ^ 2 := by
  have hgap :=
    speg_gap_le (z₀ := z₀) hL hF_lip hF_mono hC_ne hC_closed hC_conv hr hD_pos hD_le hz k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdrk : 0 < D * r * (k : ℝ) := by positivity
  have hdiv := mul_le_mul_of_nonneg_left hgap (inv_nonneg.mpr hdrk.le)
  have hr_ne : r ≠ 0 := by linarith
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  calc
    ⟪F (spegZ F C L r D z₀ k) + spegCTilde F C L r D z₀ k,
        spegZ F C L r D z₀ k - z_star⟫_ℝ =
        (D * r * (k : ℝ))⁻¹ * (D * r * (k : ℝ) *
          ⟪F (spegZ F C L r D z₀ k) + spegCTilde F C L r D z₀ k,
            spegZ F C L r D z₀ k - z_star⟫_ℝ) := by
        field_simp [hD_ne, hr_ne, hk_ne]
    _ ≤ (D * r * (k : ℝ))⁻¹ * (((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2) := hdiv
    _ = ((r ^ 2 - r) / (2 * D * (k : ℝ))) * ‖z₀ - z_star‖ ^ 2 := by
        field_simp [hD_ne, hr_ne, hk_ne]

/-- Repaired weighted residual summability of `thm:spegrate` (`Manuscript.tex:429` repaired with
the `D` factor from `Manuscript.tex:567`). -/
theorem speg_summable_residual [CompleteSpace H] {F : H → H} {C : Set H} {L r D : ℝ} {z₀ : H}
    (hL : 0 < L) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) / L)
    (hzer : (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty) :
    Summable (fun k : ℕ ↦ (D / 2) * ((r - 1) / L - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (spegZ F C L r D z₀ (k + 1)) + spegCTilde F C L r D z₀ (k + 1)‖ ^ 2) ∧
      (∑' k : ℕ, (D / 2) * ((r - 1) / L - D) * (2 * (k : ℝ) + r + 1) *
          ‖F (spegZ F C L r D z₀ (k + 1)) + spegCTilde F C L r D z₀ (k + 1)‖ ^ 2) ≤
        ((r ^ 3 - r ^ 2) / 2) *
          Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by
  have hsum := spegStep_summable_residual_scaled (z₀ := z₀) (one_div_pos.mpr hL)
    (speg_lip_inv hF_lip) hF_mono hC_ne hC_closed hC_conv hr hD_pos (speg_D_le_mul hD_le) hzer
  simpa only [← spegZ_def, ← spegCTilde_def, mul_one_div] using hsum

/-- Equivalent form of the repaired `Manuscript.tex:429` residual summability dividing both
sides by `D` (`2 * D` in the right-hand denominator). -/
theorem speg_summable_residual_div_D [CompleteSpace H] {F : H → H} {C : Set H} {L r D : ℝ}
    {z₀ : H} (hL : 0 < L) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) / L)
    (hzer : (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty) :
    Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * ((r - 1) / L - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (spegZ F C L r D z₀ (k + 1)) + spegCTilde F C L r D z₀ (k + 1)‖ ^ 2) ∧
      (∑' k : ℕ, (1 / 2 : ℝ) * ((r - 1) / L - D) * (2 * (k : ℝ) + r + 1) *
          ‖F (spegZ F C L r D z₀ (k + 1)) + spegCTilde F C L r D z₀ (k + 1)‖ ^ 2) ≤
        ((r ^ 3 - r ^ 2) / (2 * D)) *
          Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by
  have hsum := spegStep_summable_residual (z₀ := z₀) (one_div_pos.mpr hL) (speg_lip_inv hF_lip)
    hF_mono hC_ne hC_closed hC_conv hr hD_pos (speg_D_le_mul hD_le) hzer
  simpa only [← spegZ_def, ← spegCTilde_def, mul_one_div] using hsum

/-- Midpoint normal-cone difference summability of `thm:spegrate` (`Manuscript.tex:430`). -/
theorem speg_summable_normalCone [CompleteSpace H] {F : H → H} {C : Set H} {L r D : ℝ}
    {z₀ : H} (hL : 0 < L) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hr : 1 < r) (hD_pos : 0 < D) (hD_le : D ≤ (r - 1) / L)
    (hzer : (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty) :
    Summable (fun k : ℕ ↦ (((k : ℝ) + r) ^ 2 / (2 * L)) *
        ‖spegCHalfTilde F C L r D z₀ k -
          ((k : ℝ) / ((k : ℝ) + r)) • spegCTilde F C L r D z₀ k‖ ^ 2) ∧
      (∑' k : ℕ, (((k : ℝ) + r) ^ 2 / (2 * L)) *
          ‖spegCHalfTilde F C L r D z₀ k -
            ((k : ℝ) / ((k : ℝ) + r)) • spegCTilde F C L r D z₀ k‖ ^ 2) ≤
        ((r ^ 3 - r ^ 2) / (2 * D)) *
          Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by
  have hsum := spegStep_summable_normalCone (z₀ := z₀) (one_div_pos.mpr hL) (speg_lip_inv hF_lip)
    hF_mono hC_ne hC_closed hC_conv hr hD_pos (speg_D_le_mul hD_le) hzer
  have hfun : (fun k : ℕ ↦ (((k : ℝ) + r) ^ 2 / (2 * L)) *
        ‖spegCHalfTilde F C L r D z₀ k -
          ((k : ℝ) / ((k : ℝ) + r)) • spegCTilde F C L r D z₀ k‖ ^ 2) =
      (fun k : ℕ ↦ (((k : ℝ) + r) ^ 2 * (1 / L) / 2) *
        ‖spegStepCHalfTilde F C (1 / L) r D z₀ k -
          ((k : ℝ) / ((k : ℝ) + r)) • spegStepCTilde F C (1 / L) r D z₀ k‖ ^ 2) := by
    ext k
    rw [← spegCHalfTilde_def, ← spegCTilde_def]
    ring_nf
  rwa [hfun]

end SPEGRateTheorem

section CounterexampleAndWitness

/-- Counterexample to the literal `Manuscript.tex:429` inequality lacking the `D` factor:
on `H = ℝ`, `C = Set.univ`, `F x = 50 * x`, `L = 100`, `r = 2`, `D = 1 / 200`, `z₀ = 1`, all
hypotheses of `thm:spegrate` hold, yet the `k = 0` term of the literal `Manuscript.tex:429` series
already equals `75 / 16 > 2 = ((r^3 - r^2) / 2) * infDist z₀ (zeroSet ...) ^ 2` (and hence the
convergent infinite sum strictly exceeds `2`), while including `D` gives `75 / 3200 ≤ 2` and
total sum `≤ 2`. -/
theorem spegrate_missing_D_counterexample :
    let F : ℝ → ℝ := fun x ↦ 50 * x
    let C : Set ℝ := Set.univ
    let L : ℝ := 100
    let r : ℝ := 2
    let D : ℝ := 1 / 200
    let z₀ : ℝ := 1
    let z_star : ℝ := 0
    IsMonotoneOperator F ∧
      (∀ x y : ℝ, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      0 < L ∧ 1 < r ∧ 0 < D ∧ D < (r - 1) / L ∧
      z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)) ∧
      Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) = 1 ∧
      (1 / 2 : ℝ) * ((r - 1) / L - D) * (2 * (0 : ℝ) + r + 1) *
          ‖F (spegZ F C L r D z₀ 1) + spegCTilde F C L r D z₀ 1‖ ^ 2 = 75 / 16 ∧
      (75 / 16 : ℝ) > ((r ^ 3 - r ^ 2) / 2) *
          Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 ∧
      (Summable fun k : ℕ ↦ (1 / 2 : ℝ) * ((r - 1) / L - D) * (2 * (k : ℝ) + r + 1) *
          ‖F (spegZ F C L r D z₀ (k + 1)) + spegCTilde F C L r D z₀ (k + 1)‖ ^ 2) ∧
      ((r ^ 3 - r ^ 2) / 2) *
          Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 <
        (∑' k : ℕ, (1 / 2 : ℝ) * ((r - 1) / L - D) * (2 * (k : ℝ) + r + 1) *
          ‖F (spegZ F C L r D z₀ (k + 1)) + spegCTilde F C L r D z₀ (k + 1)‖ ^ 2) ∧
      (D / 2) * ((r - 1) / L - D) * (2 * (0 : ℝ) + r + 1) *
          ‖F (spegZ F C L r D z₀ 1) + spegCTilde F C L r D z₀ 1‖ ^ 2 = 75 / 3200 ∧
      (75 / 3200 : ℝ) ≤ ((r ^ 3 - r ^ 2) / 2) *
          Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 := by
  intro F C L r D z₀ z_star
  have hmono : IsMonotoneOperator F := by
    rw [isMonotoneOperator_iff]
    intro x y
    simp only [F, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (x - y)]
  have hlip : ∀ x y : ℝ, ‖F x - F y‖ ≤ L * ‖x - y‖ := by
    intro x y
    dsimp [F, L]
    rw [← mul_sub, abs_mul, show |(50 : ℝ)| = 50 by norm_num]
    nlinarith [abs_nonneg (x - y)]
  have hzer_eq : zeroSet (opAdd (ofFun F) (convexNormalCone C)) = {0} := by
    ext x
    simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff, C, convexNormalCone_univ,
      Set.mem_singleton_iff, exists_eq_left, add_zero]
    constructor
    · intro hx
      dsimp [F] at hx
      linarith
    · intro hx
      subst hx
      dsimp [F]
      norm_num
  have hz_mem : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)) := by
    rw [hzer_eq]
    rfl
  have hinf : Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) = 1 := by
    rw [hzer_eq, Metric.infDist_singleton]
    dsimp [z₀]
    norm_num
  have hzTilde0 : spegZTilde F C L r D z₀ 0 = 1 := by
    rw [spegZTilde_def, spegStepZTilde_def, ← spegZ_def, ← spegU_def, spegZ_zero, spegU_zero]
    dsimp [z₀, r]
    norm_num
  have hzHalf0 : spegZHalf F C L r D z₀ 0 = 1 := by
    rw [spegZHalf_def, spegStepZHalf_def, ← spegZTilde_def, hzTilde0]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_smul, sub_zero]
    exact Metric.nearestPointProj_of_mem (Set.mem_univ (1 : ℝ))
  have hz1 : spegZ F C L r D z₀ 1 = 1 / 2 := by
    rw [spegZ_def, spegStepZ_succ, ← spegZTilde_def, ← spegZHalf_def, hzTilde0, hzHalf0]
    dsimp [F, L]
    norm_num [smul_eq_mul]
    exact Metric.nearestPointProj_of_mem (Set.mem_univ ((1 / 2 : ℝ)))
  have hc1 : spegCTilde F C L r D z₀ 1 = 0 := by
    have hc := spegStepCTilde_mem_succ Set.univ_nonempty isClosed_univ convex_univ F
      (one_div_pos.mpr (by norm_num : (0 : ℝ) < L)) r D z₀ 0
    rw [← spegCTilde_def, ← spegZ_def, convexNormalCone_univ, Set.mem_singleton_iff] at hc
    exact hc
  have hterm : (1 / 2 : ℝ) * ((r - 1) / L - D) * (2 * (0 : ℝ) + r + 1) *
      ‖F (spegZ F C L r D z₀ 1) + spegCTilde F C L r D z₀ 1‖ ^ 2 = 75 / 16 := by
    rw [hz1, hc1]
    dsimp [F, L, r, D]
    norm_num
  have hterm_D : (D / 2) * ((r - 1) / L - D) * (2 * (0 : ℝ) + r + 1) *
      ‖F (spegZ F C L r D z₀ 1) + spegCTilde F C L r D z₀ 1‖ ^ 2 = 75 / 3200 := by
    rw [hz1, hc1]
    dsimp [F, L, r, D]
    norm_num
  have hsum := speg_summable_residual_div_D (z₀ := z₀) (by norm_num : 0 < L) hlip hmono
    Set.univ_nonempty isClosed_univ convex_univ (by norm_num : 1 < r)
    (by norm_num : 0 < D) (by norm_num : D ≤ (r - 1) / L) ⟨z_star, hz_mem⟩
  have hterm_le : (1 / 2 : ℝ) * ((r - 1) / L - D) * (2 * (0 : ℝ) + r + 1) *
      ‖F (spegZ F C L r D z₀ 1) + spegCTilde F C L r D z₀ 1‖ ^ 2 ≤
      ∑' k : ℕ, (1 / 2 : ℝ) * ((r - 1) / L - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (spegZ F C L r D z₀ (k + 1)) + spegCTilde F C L r D z₀ (k + 1)‖ ^ 2 := by
    simpa [C] using hsum.1.le_tsum 0 fun k _ ↦ by
      have hk : 0 ≤ 2 * (k : ℝ) + r + 1 := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        dsimp [r]
        linarith
      dsimp [L, r, D]
      positivity
  have hgt : ((r ^ 3 - r ^ 2) / 2) *
      Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2 < 75 / 16 := by
    rw [hinf]
    dsimp [r]
    norm_num
  refine ⟨hmono, hlip, Set.univ_nonempty, isClosed_univ, convex_univ, by norm_num, by norm_num,
    by norm_num, by norm_num, hz_mem, hinf, hterm, hgt, hsum.1, hgt.trans_le ?_, hterm_D, ?_⟩
  · rw [← hterm]
    exact hterm_le
  · rw [hinf]
    dsimp [r]
    norm_num

/-- Non-degenerate 2D constrained monotone variational-inequality witness on
`EuclideanSpace ℝ (Fin 2)` with closed unit-ball constraint `C = closedBall 0 1`, non-symmetric
monotone linear-affine operator `F x = planarSpiralOp 3 4 x - ![5, 4]`, active boundary
solution `z_star = ![1, 0]` (`F z_star ≠ 0`), and exterior initialization `z₀ = ![3, 4] ∉ C`,
simultaneously satisfying all hypotheses and rate conclusions of `thm:spegrate`. -/
theorem speg_2d_constrained_vi_witness :
    let H := EuclideanSpace ℝ (Fin 2)
    let C : Set H := Metric.closedBall 0 1
    let F : H → H := fun x ↦ planarSpiralOp 3 4 x - WithLp.toLp 2 ![5, 4]
    let z₀ : H := WithLp.toLp 2 ![3, 4]
    let z_star : H := WithLp.toLp 2 ![1, 0]
    let L : ℝ := 5
    let r : ℝ := 2
    let D : ℝ := 1 / 10
    C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      IsMonotoneOperator F ∧
      (∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧
      ⟪F (WithLp.toLp 2 ![1, 0]) - F 0, WithLp.toLp 2 ![0, 1]⟫_ℝ ≠
        ⟪F (WithLp.toLp 2 ![0, 1]) - F 0, WithLp.toLp 2 ![1, 0]⟫_ℝ ∧
      z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)) ∧
      F z_star ≠ 0 ∧ z₀ ∉ C ∧
      0 < L ∧ 1 < r ∧ 0 < D ∧ D < (r - 1) / L ∧
      (∀ {k : ℕ}, 1 ≤ k →
        Metric.infDist 0 (opAdd (ofFun F) (convexNormalCone C) (spegZ F C L r D z₀ k)) ^ 2 ≤
          (r ^ 2 * (r - 1) ^ 2 / (((r - 1) / L * D - D ^ 2) * (k : ℝ) ^ 2)) *
            Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2) ∧
      (∀ {k : ℕ}, 1 ≤ k →
        ⟪F (spegZ F C L r D z₀ k) + spegCTilde F C L r D z₀ k,
            spegZ F C L r D z₀ k - z_star⟫_ℝ ≤
          ((r ^ 2 - r) / (2 * D * (k : ℝ))) * ‖z₀ - z_star‖ ^ 2) ∧
      (Summable (fun k : ℕ ↦ (D / 2) * ((r - 1) / L - D) * (2 * (k : ℝ) + r + 1) *
          ‖F (spegZ F C L r D z₀ (k + 1)) + spegCTilde F C L r D z₀ (k + 1)‖ ^ 2) ∧
        (∑' k : ℕ, (D / 2) * ((r - 1) / L - D) * (2 * (k : ℝ) + r + 1) *
            ‖F (spegZ F C L r D z₀ (k + 1)) + spegCTilde F C L r D z₀ (k + 1)‖ ^ 2) ≤
          ((r ^ 3 - r ^ 2) / 2) *
            Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2) ∧
      (Summable (fun k : ℕ ↦ (((k : ℝ) + r) ^ 2 / (2 * L)) *
          ‖spegCHalfTilde F C L r D z₀ k -
            ((k : ℝ) / ((k : ℝ) + r)) • spegCTilde F C L r D z₀ k‖ ^ 2) ∧
        (∑' k : ℕ, (((k : ℝ) + r) ^ 2 / (2 * L)) *
            ‖spegCHalfTilde F C L r D z₀ k -
              ((k : ℝ) / ((k : ℝ) + r)) • spegCTilde F C L r D z₀ k‖ ^ 2) ≤
          ((r ^ 3 - r ^ 2) / (2 * D)) *
            Metric.infDist z₀ (zeroSet (opAdd (ofFun F) (convexNormalCone C))) ^ 2) := by
  intro H C F z₀ z_star L r D
  have hC_ne : C.Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  have hC_closed : IsClosed C := Metric.isClosed_closedBall
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have hF_diff : ∀ x y : H, F x - F y = planarSpiralOp 3 4 (x - y) := by
    intro x y
    dsimp [F]
    rw [sub_sub_sub_cancel_right, planarSpiralOp_sub]
  have hmono : IsMonotoneOperator F := by
    rw [isMonotoneOperator_iff]
    intro x y
    rw [hF_diff, inner_planarSpiralOp_self]
    positivity
  have hlip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖ := by
    intro x y
    rw [hF_diff]
    have hsq : ‖planarSpiralOp 3 4 (x - y)‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
      rw [norm_sq_planarSpiralOp, mul_pow]
      dsimp [L]
      nlinarith [sq_nonneg ‖x - y‖]
    exact (sq_le_sq₀ (norm_nonneg _) (by dsimp [L]; positivity)).mp hsq
  have hskew : ⟪F (WithLp.toLp 2 ![1, 0]) - F 0, WithLp.toLp 2 ![0, 1]⟫_ℝ ≠
      ⟪F (WithLp.toLp 2 ![0, 1]) - F 0, WithLp.toLp 2 ![1, 0]⟫_ℝ := by
    rw [hF_diff, hF_diff, sub_zero, sub_zero, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, planarSpiralOp_apply_zero,
      planarSpiralOp_apply_one]
    norm_num
  have hnorm_sq_2d : ∀ v : H, ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    intro v
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [sq]
  have hzs0 : z_star 0 = 1 := rfl
  have hzs1 : z_star 1 = 0 := rfl
  have hz0_c0 : z₀ 0 = 3 := rfl
  have hz0_c1 : z₀ 1 = 4 := rfl
  have hs5 : (WithLp.toLp 2 (![5, 4] : Fin 2 → ℝ)) 0 = 5 := rfl
  have hs4 : (WithLp.toLp 2 (![5, 4] : Fin 2 → ℝ)) 1 = 4 := rfl
  have hF0 : F z_star 0 = -2 := by
    dsimp [F]
    rw [PiLp.sub_apply, planarSpiralOp_apply_zero, hzs0, hzs1, hs5]
    norm_num
  have hF1 : F z_star 1 = 0 := by
    dsimp [F]
    rw [PiLp.sub_apply, planarSpiralOp_apply_one, hzs0, hzs1, hs4]
    norm_num
  have hz_in_C : z_star ∈ C := by
    change dist z_star 0 ≤ 1
    rw [dist_zero_right]
    have hsq : ‖z_star‖ ^ 2 ≤ 1 ^ 2 := by
      rw [hnorm_sq_2d, hzs0, hzs1]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hnc : -F z_star ∈ convexNormalCone C z_star := by
    rw [mem_convexNormalCone_iff]
    refine ⟨hz_in_C, fun y hy ↦ ?_⟩
    have hy_norm : ‖y‖ ≤ 1 := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hy
    have hy0 : y 0 ≤ 1 := by
      have h0 : (y 0) ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [hnorm_sq_2d]
        linarith [sq_nonneg (y 1)]
      have h1 : (y 0) ^ 2 ≤ 1 ^ 2 := h0.trans (pow_le_pow_left₀ (norm_nonneg _) hy_norm 2)
      nlinarith
    have hinner : ⟪-F z_star, y - z_star⟫_ℝ = 2 * (y 0 - 1) := by
      have hneg0 : (-F z_star) 0 = -(F z_star 0) := rfl
      have hneg1 : (-F z_star) 1 = -(F z_star 1) := rfl
      have hsub0 : (y - z_star) 0 = y 0 - z_star 0 := rfl
      have hsub1 : (y - z_star) 1 = y 1 - z_star 1 := rfl
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hneg0, hneg1, hsub0, hsub1, hF0, hF1, hzs0, hzs1]
      ring
    rw [hinner]
    linarith
  have hz_mem : z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)) := by
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    exact ⟨F z_star, rfl, -F z_star, hnc, add_neg_cancel _⟩
  have hFz_ne : F z_star ≠ 0 := by
    intro heq
    have h0 := congrArg (fun v : H ↦ v 0) heq
    rw [hF0, PiLp.zero_apply] at h0
    norm_num at h0
  have hz0_notin : z₀ ∉ C := by
    intro hmem
    have hy_norm : ‖z₀‖ ≤ 1 := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hmem
    have hsq : ‖z₀‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_norm 2
    rw [hnorm_sq_2d, hz0_c0, hz0_c1] at hsq
    norm_num at hsq
  have hL : 0 < L := by norm_num
  have hr : 1 < r := by norm_num
  have hD_pos : 0 < D := by norm_num
  have hD_lt : D < (r - 1) / L := by norm_num
  refine ⟨hC_ne, hC_closed, hC_conv, hmono, hlip, hskew, hz_mem, hFz_ne, hz0_notin, hL, hr,
    hD_pos, hD_lt, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact speg_last_iterate_rate hL hlip hmono hC_ne hC_closed hC_conv hr hD_pos hD_lt
      ⟨z_star, hz_mem⟩ hk
  · intro k hk
    exact speg_gap_rate hL hlip hmono hC_ne hC_closed hC_conv hr hD_pos hD_lt.le hz_mem hk
  · exact speg_summable_residual hL hlip hmono hC_ne hC_closed hC_conv hr hD_pos hD_lt.le
      ⟨z_star, hz_mem⟩
  · exact speg_summable_normalCone hL hlip hmono hC_ne hC_closed hC_conv hr hD_pos hD_lt.le
      ⟨z_star, hz_mem⟩

end CounterexampleAndWitness

end Papers.arxiv_2406_10793

end
