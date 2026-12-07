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
# Appendix A: Convergence Rates of Symplectic Extra-Gradient (`arxiv-2406.10793`)

Formalizes Appendix A (`Manuscript.tex:1092-1348`) of Ya-xiang Yuan and Yi Zhang,
*Symplectic Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem*
(`arXiv:2406.10793`), establishing the `O(1 / k^2)` residual and `O(1 / k)` gap rates of
varying-step (`al:segvary`) and constant-step (`al:segconstant`) symplectic extra-gradient
methods for `L`-Lipschitz monotone operators under standard Lean axioms.

## Main declarations

- `seg_lyap_noninc` (`thm:lyapunov`, `Manuscript.tex:1101-1181`): monotonicity of `segLyap`
  under Eqs. (41)–(44) (`eq:thm1assumption1`–`eq:thm1assumption4`).
- `segVaryBeta_antitone_pos_limit` (`lem:1`, `Manuscript.tex:1211-1237`): monotonicity,
  interval confinement, and positive limit of `segVaryBeta`.
- `bounded_of_rec_inv_sq` (`lem:2`, `Manuscript.tex:1240-1275`): uniform boundedness from a
  quadratic inverse-square recurrence.
- `segVary_rate_sq`, `segVary_gap_le` (Appendix A Theorem, `Manuscript.tex:1277-1315`):
  `O(1 / ((k + r - 1)(k + r)))` squared-residual rate and `O(1 / (k + r - 1))` gap bound for
  `al:segvary`, valid for all `-1 < D` below the upper threshold including negative `D ∈ (-1, 0)`.
- `segConst_rate_sq`, `segConst_gap_le` (`coro:segconstant`, `Manuscript.tex:1341-1347`):
  analogous rates for constant-step `al:segconstant` (`1 < r`, `β ∈ (0, 1 / L)`).
- `segVary_swapped_alpha_counterexample`, `segConstant_swapped_alpha_counterexample`:
  compiling counterexamples showing failure of the `O(1 / k^2)` rate under the literal swapped
  weights `(1 / (k + r)) z_k + ((k + r - 1) / (k + r)) u_k` at `Manuscript.tex:1198,1331`.
- `seg_planarSpiralOp_witness`: non-degenerate 2D witness on `planarSpiralOp 0 1` (`L = 1`,
  `r = 2`, `D = -1 / 2`, `β₀ = 1 / 2`) verifying joint satisfiability of all theorem hypotheses.

## Source correspondence

- `Manuscript.tex:1101-1181` (`thm:lyapunov`)
- `Manuscript.tex:1192-1204` (`al:segvary`)
- `Manuscript.tex:1211-1237` (`lem:1`)
- `Manuscript.tex:1240-1275` (`lem:2`)
- `Manuscript.tex:1277-1315` (Appendix A unlabelled `O(1/k^2)` theorem)
- `Manuscript.tex:1325-1347` (`al:segconstant`, `coro:segconstant`)

## Formalization Notes

1. `Manuscript.tex:1198` (`al:segvary`) and `Manuscript.tex:1331` (`al:segconstant`) write
   `\tilde{z}_{k+1} = (1/(k+r)) z_k + ((k+r-1)/(k+r)) u_k`, swapping the weights relative to
   `\alpha_k = 1/(k+r)` and `\tilde{z}_{k+1} = (1 - \alpha_k) z_k + \alpha_k u_k` (`eq:seg`,
   `L1209`, `L1321`). `segConstant_swapped_alpha_counterexample` and
   `segVary_swapped_alpha_counterexample` prove that the literal swapped weights fail to vanish
   on `H = ℝ`, `F = id`.
2. `Manuscript.tex:1101-1109` omits explicit mention of monotonicity and `L`-Lipschitz continuity
   of `F`, `α_k ∈ (0, 1)`, and `0 ≤ B_0` from the statement of `thm:lyapunov`, though all are
   used in its proof (`L1144`, `L1147`, `L1168`, `L1178`). `Manuscript.tex:1285` states `B_0 = 1`
   when `B_k = k + r - 1` requires `B_0 = r - 1`.
3. `Manuscript.tex:1301-1305` bounds `|D|` using the upper limit of `lem:1`, which fails when
   `-1 < D < 0` (`D = -1` in `coro:segconstant`), and `(1 - E₁ / ((k + r)^2 - 1))` can be
   negative for small `k`. We handle all negative `D ∈ (-1, 0)` (and `D = -1`) unconditionally
   via a finite-step Lipschitz bound for `k < k₀` combined with shifted `lem:2` for `k ≥ k₀`.
-/

public section

namespace Papers.arxiv_2406_10793

open Filter Metric MonotoneOperator Optimization Topology
open scoped InnerProductSpace

/-! ## Lyapunov Monotonicity (`thm:lyapunov`) -/

section Lyapunov

private lemma seg_sub_u_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → H) {α β C : ℕ → ℝ} (z₀ : H) {k : ℕ} (hα_ne : α k ≠ 0) :
    segZ F α β C z₀ k - segU F α β C z₀ k =
      -(α k)⁻¹ • (segZ F α β C z₀ (k + 1) - segZ F α β C z₀ k) -
        (β k / α k) • F (segZHalf F α β C z₀ k) := by
  have hz : segZ F α β C z₀ (k + 1) =
      (1 - α k) • segZ F α β C z₀ k + α k • segU F α β C z₀ k -
        β k • F (segZHalf F α β C z₀ k) := by
    rw [segZ_succ, segZTilde_def]
  apply smul_right_injective H hα_ne
  dsimp only
  simp only [smul_sub, smul_smul, mul_inv_cancel₀ hα_ne, neg_smul, smul_neg, one_smul]
  have hcoef : α k * (β k / α k) = β k := by field_simp
  rw [hcoef, hz]
  module

private lemma seg_step_diff_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → H) {α β C : ℕ → ℝ} (z₀ : H) {k : ℕ} (h1α_ne : 1 - α k ≠ 0) :
    segZ F α β C z₀ (k + 1) - segZ F α β C z₀ k -
        segU F α β C z₀ (k + 1) + segU F α β C z₀ k =
      (α k / (1 - α k)) • (segU F α β C z₀ k - segZ F α β C z₀ (k + 1)) -
        (β k / (1 - α k)) • F (segZHalf F α β C z₀ k) +
        C k • F (segZ F α β C z₀ (k + 1)) := by
  have hz : segZ F α β C z₀ (k + 1) =
      (1 - α k) • segZ F α β C z₀ k + α k • segU F α β C z₀ k -
        β k • F (segZHalf F α β C z₀ k) := by
    rw [segZ_succ, segZTilde_def]
  have hu : segU F α β C z₀ (k + 1) =
      segU F α β C z₀ k - C k • F (segZ F α β C z₀ (k + 1)) :=
    segU_succ F α β C z₀ k
  have h1 : (1 - α k) • (segZ F α β C z₀ (k + 1) - segZ F α β C z₀ k) =
      α k • (segU F α β C z₀ k - segZ F α β C z₀ (k + 1)) -
        β k • F (segZHalf F α β C z₀ k) := by
    rw [hz]; module
  have h2 : segZ F α β C z₀ (k + 1) - segZ F α β C z₀ k =
      (α k / (1 - α k)) • (segU F α β C z₀ k - segZ F α β C z₀ (k + 1)) -
        (β k / (1 - α k)) • F (segZHalf F α β C z₀ k) := by
    apply smul_right_injective H h1α_ne
    dsimp only
    rw [h1]
    simp only [smul_sub, smul_smul, mul_div_cancel₀ _ h1α_ne]
  rw [h2, hu]; module

private lemma seg_B_nonneg {α B : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioo 0 1)
    (hB₀ : 0 ≤ B 0) (hB : ∀ k, B (k + 1) = B k / (1 - α k)) (k : ℕ) : 0 ≤ B k := by
  induction k with
  | zero => exact hB₀
  | succ k ih => rw [hB]; exact div_nonneg ih (sub_pos.mpr (hα k).2).le

/-- Lyapunov monotonicity (`thm:lyapunov`, `Manuscript.tex:1101-1181`): for an `L`-Lipschitz
monotone operator `F`, parameters `(α, β, C, A, B)` satisfying `α_k ∈ (0, 1)`,
`β_k ∈ (0, 1 / L)`, `0 ≤ B 0`, and Eqs. (41)–(43) (`eq:thm1assumption1`–`eq:thm1assumption3`),
the Lyapunov sequence `segLyap F α β C z₀ A B` is non-increasing. -/
theorem seg_lyap_noninc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {L : ℝ} (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F)
    {α β C A B : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Set.Ioo 0 1)
    (hβ : ∀ k, β k ∈ Set.Ioo 0 (1 / L))
    (hB₀ : 0 ≤ B 0)
    (hA : ∀ k, A k = B k * β k / α k)
    (hB : ∀ k, B (k + 1) = B k / (1 - α k))
    (hβ_rel : ∀ k, β (k + 1) + 2 * C k * α (k + 1) =
      β k * α (k + 1) * (1 - L ^ 2 * β k ^ 2 - α k ^ 2) /
        (α k * (1 - α k) * (1 - L ^ 2 * β k ^ 2)))
    (z₀ : H) (k : ℕ) :
    segLyap F α β C z₀ A B (k + 1) ≤ segLyap F α β C z₀ A B k := by
  have hαk_pos : 0 < α k := (hα k).1
  have hαk1_pos : 0 < α (k + 1) := (hα (k + 1)).1
  have h1α_pos : 0 < 1 - α k := sub_pos.mpr (hα k).2
  have hβk_pos : 0 < β k := (hβ k).1
  have hLβ_lt : L * β k < 1 := (lt_div_iff₀' hL).mp (hβ k).2
  have hc_pos : 0 < 1 - L ^ 2 * β k ^ 2 := by
    nlinarith [mul_pos hL hβk_pos, show L ^ 2 * β k ^ 2 = (L * β k) ^ 2 by ring]
  have hBk_nn : 0 ≤ B k := seg_B_nonneg hα hB₀ hB k
  have hAk_nn : 0 ≤ A k := by
    rw [hA k]; exact div_nonneg (mul_nonneg hBk_nn hβk_pos.le) hαk_pos.le
  set z0 := segZ F α β C z₀ k
  set u0 := segU F α β C z₀ k
  set zh := segZHalf F α β C z₀ k
  set z1 := segZ F α β C z₀ (k + 1)
  set u1 := segU F α β C z₀ (k + 1)
  have hz1_sub_zh : z1 - zh = (-β k) • (F zh - F z0) := by
    dsimp [z1, zh]; rw [segZ_succ, segZHalf_def]; module
  have hlip_exp :
      ‖F z1‖ ^ 2 - 2 * ⟪F z1, F zh⟫_ℝ + ‖F zh‖ ^ 2 ≤
        L ^ 2 * β k ^ 2 * (‖F zh‖ ^ 2 - 2 * ⟪F z0, F zh⟫_ℝ + ‖F z0‖ ^ 2) := by
    have h2 : ‖F z1 - F zh‖ ^ 2 ≤ L ^ 2 * β k ^ 2 * ‖F zh - F z0‖ ^ 2 := by
      have h1 : ‖F z1 - F zh‖ ≤ L * (β k * ‖F zh - F z0‖) :=
        (hF_lip z1 zh).trans_eq (by
          rw [hz1_sub_zh, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hβk_pos])
      calc _ ≤ (L * (β k * ‖F zh - F z0‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = _ := by ring
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_comm (F z0) (F zh)] at h2
    linarith [h2]
  have hmono : 0 ≤ (B k / α k) * ⟪F z1 - F z0, z1 - z0⟫_ℝ :=
    mul_nonneg (div_nonneg hBk_nn hαk_pos.le) ((isMonotoneOperator_iff.mp hF_mono) z1 z0)
  have hII :
      B (k + 1) * ⟪F z1, z1 - u1⟫_ℝ - B k * ⟪F z0, z0 - u0⟫_ℝ =
        B (k + 1) * C k * ‖F z1‖ ^ 2 - (B k / α k) * ⟪F z1 - F z0, z1 - z0⟫_ℝ -
          (B k * β k / α k + B k * β k / (1 - α k)) * ⟪F z1, F zh⟫_ℝ +
          (B k * β k / α k) * ⟪F z0, F zh⟫_ℝ := by
    have hu1 : z1 - u1 = (z1 - u0) + C k • F z1 := by
      dsimp [z1, u1]; rw [segU_succ]; module
    have hp1 : (B (k + 1) - B k) * ⟪F z1, z1 - u1⟫_ℝ =
        (B (k + 1) - B k) * C k * ‖F z1‖ ^ 2 + (B (k + 1) - B k) * ⟪F z1, z1 - u0⟫_ℝ := by
      rw [hu1, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have hp2 : B k * ⟪F z1, z1 - z0 - u1 + u0⟫_ℝ =
        -(B k * (α k / (1 - α k))) * ⟪F z1, z1 - u0⟫_ℝ -
          (B k * β k / (1 - α k)) * ⟪F z1, F zh⟫_ℝ + B k * C k * ‖F z1‖ ^ 2 := by
      rw [seg_step_diff_eq F z₀ h1α_pos.ne', inner_add_right, inner_sub_right,
        inner_smul_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        show u0 - z1 = -(z1 - u0) by module, inner_neg_right]; ring
    have hp3 : B k * ⟪F z1 - F z0, z0 - u0⟫_ℝ =
        -(B k / α k) * ⟪F z1 - F z0, z1 - z0⟫_ℝ -
          (B k * β k / α k) * ⟪F z1, F zh⟫_ℝ + (B k * β k / α k) * ⟪F z0, F zh⟫_ℝ := by
      rw [seg_sub_u_eq F z₀ hαk_pos.ne']
      simp only [inner_sub_left, inner_sub_right, inner_smul_right]; field_simp; ring
    have hsplit :
        B (k + 1) * ⟪F z1, z1 - u1⟫_ℝ - B k * ⟪F z0, z0 - u0⟫_ℝ =
          (B (k + 1) - B k) * ⟪F z1, z1 - u1⟫_ℝ +
            B k * ⟪F z1, z1 - z0 - u1 + u0⟫_ℝ + B k * ⟪F z1 - F z0, z0 - u0⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right, inner_add_right]; ring
    rw [hsplit, hp1, hp2, hp3, hB k]; field_simp; ring
  have hcomp_nn :
      0 ≤ (A k / (2 * L ^ 2 * β k ^ 2 * (1 - α k) ^ 2 * (1 - L ^ 2 * β k ^ 2))) *
        ‖(1 - L ^ 2 * β k ^ 2 - α k) • F z1 -
          ((1 - α k) * (1 - L ^ 2 * β k ^ 2)) • F zh‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs] at hcomp_nn
  have hA1_C : A (k + 1) / 2 + B (k + 1) * C k =
      A k * (1 - L ^ 2 * β k ^ 2 - α k ^ 2) /
        (2 * (1 - α k) ^ 2 * (1 - L ^ 2 * β k ^ 2)) := by
    rw [hA (k + 1), hA k, hB k]
    have hbc : β (k + 1) / (2 * α (k + 1)) + C k =
        (β (k + 1) + 2 * C k * α (k + 1)) / (2 * α (k + 1)) := by field_simp
    calc (B k / (1 - α k) * β (k + 1) / α (k + 1)) / 2 + B k / (1 - α k) * C k
        = (B k / (1 - α k)) * (β (k + 1) / (2 * α (k + 1)) + C k) := by ring
      _ = (B k / (1 - α k)) *
            ((β k * α (k + 1) * (1 - L ^ 2 * β k ^ 2 - α k ^ 2) /
              (α k * (1 - α k) * (1 - L ^ 2 * β k ^ 2))) / (2 * α (k + 1))) := by
        rw [hbc, hβ_rel k]
      _ = (B k * β k / α k) * (1 - L ^ 2 * β k ^ 2 - α k ^ 2) /
            (2 * (1 - α k) ^ 2 * (1 - L ^ 2 * β k ^ 2)) := by field_simp
  have hscale_lip :
      0 ≤ (A k / (2 * L ^ 2 * β k ^ 2)) *
        (L ^ 2 * β k ^ 2 * (‖F zh‖ ^ 2 - 2 * ⟪F z0, F zh⟫_ℝ + ‖F z0‖ ^ 2) -
          (‖F z1‖ ^ 2 - 2 * ⟪F z1, F zh⟫_ℝ + ‖F zh‖ ^ 2)) :=
    mul_nonneg (div_nonneg hAk_nn (by positivity)) (sub_nonneg.mpr hlip_exp)
  have hdiff_lyap :
      segLyap F α β C z₀ A B (k + 1) - segLyap F α β C z₀ A B k =
        (A (k + 1) / 2) * ‖F z1‖ ^ 2 - (A k / 2) * ‖F z0‖ ^ 2 +
          (B (k + 1) * ⟪F z1, z1 - u1⟫_ℝ - B k * ⟪F z0, z0 - u0⟫_ℝ) := by
    rw [segLyap_def, segLyap_def]; ring
  have hBk_eq : B k * β k / α k = A k := (hA k).symm
  have hBk_1α : B k * β k / (1 - α k) = A k * (α k / (1 - α k)) := by
    rw [← hBk_eq]; field_simp
  have hid :
      (A (k + 1) / 2) * ‖F z1‖ ^ 2 + B (k + 1) * C k * ‖F z1‖ ^ 2 - (A k / 2) * ‖F z0‖ ^ 2 -
        (B k * β k / α k + B k * β k / (1 - α k)) * ⟪F z1, F zh⟫_ℝ +
        (B k * β k / α k) * ⟪F z0, F zh⟫_ℝ +
        (A k / (2 * L ^ 2 * β k ^ 2)) *
          (L ^ 2 * β k ^ 2 * (‖F zh‖ ^ 2 - 2 * ⟪F z0, F zh⟫_ℝ + ‖F z0‖ ^ 2) -
            (‖F z1‖ ^ 2 - 2 * ⟪F z1, F zh⟫_ℝ + ‖F zh‖ ^ 2)) =
      -(A k / (2 * L ^ 2 * β k ^ 2 * (1 - α k) ^ 2 * (1 - L ^ 2 * β k ^ 2))) *
        ((1 - L ^ 2 * β k ^ 2 - α k) ^ 2 * ‖F z1‖ ^ 2 -
          2 * ((1 - L ^ 2 * β k ^ 2 - α k) * ((1 - α k) * (1 - L ^ 2 * β k ^ 2)) *
            ⟪F z1, F zh⟫_ℝ) +
          ((1 - α k) * (1 - L ^ 2 * β k ^ 2)) ^ 2 * ‖F zh‖ ^ 2) := by
    rw [show (A (k + 1) / 2) * ‖F z1‖ ^ 2 + B (k + 1) * C k * ‖F z1‖ ^ 2 =
        (A (k + 1) / 2 + B (k + 1) * C k) * ‖F z1‖ ^ 2 by ring,
      hA1_C, hBk_1α, hBk_eq]; field_simp; ring
  rw [← sub_nonpos, hdiff_lyap, hII]
  linarith [hid, hcomp_nn, hmono, hscale_lip]

end Lyapunov

/-! ## Varying Step-Size Lower Bound (`lem:1`) -/

section Lemma1

private lemma sum_inv_sq_sub_one_le (r : ℝ) (hr : 1 < r) (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 / (((i : ℝ) + r) ^ 2 - 1)) ≤
      (2 * r - 1) / (2 * r * (r - 1)) := by
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr
  have hterm : ∀ i : ℕ, 1 / (((i : ℝ) + r) ^ 2 - 1) =
      (1 / 2 : ℝ) * (1 / ((i : ℝ) + r - 1) - 1 / ((i : ℝ) + r + 1)) := by
    intro i
    have h1 : (0 : ℝ) < (i : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have h2 : (0 : ℝ) < (i : ℝ) + r + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have h0 : ((i : ℝ) + r) ^ 2 - 1 ≠ 0 := by
      rw [show ((i : ℝ) + r) ^ 2 - 1 = ((i : ℝ) + r - 1) * ((i : ℝ) + r + 1) by ring]
      exact mul_ne_zero h1.ne' h2.ne'
    field_simp [h0, h1.ne', h2.ne']; ring
  have htele : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + r - 1) - 1 / ((i : ℝ) + r + 1)) =
        1 / (r - 1) + 1 / r - 1 / ((n : ℝ) + r - 1) - 1 / ((n : ℝ) + r) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; push_cast
      have h1 : (0 : ℝ) < (n : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : (0 : ℝ) < (n : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h3 : (0 : ℝ) < (n : ℝ) + 1 + r - 1 := by linarith
      have h4 : (0 : ℝ) < (n : ℝ) + 1 + r := by linarith
      field_simp; ring
  simp_rw [hterm, ← Finset.mul_sum]; rw [htele k]
  have hnk1 : 0 ≤ 1 / ((k : ℝ) + r - 1) :=
    div_nonneg zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hnk2 : 0 ≤ 1 / ((k : ℝ) + r) :=
    div_nonneg zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hsum : (1 / 2 : ℝ) * (1 / (r - 1) + 1 / r) = (2 * r - 1) / (2 * r * (r - 1)) := by
    field_simp; ring
  linarith

/-- Varying step-size monotonicity and positive limit (`lem:1`, `Manuscript.tex:1211-1237`):
under Eqs. (48) (`eq:lem1_a`) and (49) (`eq:lem1_b`), `segVaryBeta L r D β₀` is antitone,
confined to `(0, 1 / L)`, and converges to a strictly positive limit `β_inf > 0`. -/
theorem segVaryBeta_antitone_pos_limit {L r D β₀ : ℝ}
    (hr : 1 < r) (hL : 0 < L)
    (hβ₀ : β₀ ∈ Set.Ioo 0 (1 / L))
    (hD_lo : -1 < D)
    (hD_hi : D < r * (r - 1) * (1 - L ^ 2 * β₀ ^ 2) / ((2 * r - 1) * L ^ 2 * β₀ ^ 2) - 1) :
    Antitone (segVaryBeta L r D β₀) ∧
      (∀ k, segVaryBeta L r D β₀ k ∈ Set.Ioo 0 (1 / L)) ∧
      ∃ β_inf > 0,
        (∀ k, β_inf ≤ segVaryBeta L r D β₀ k) ∧
        Tendsto (segVaryBeta L r D β₀) atTop (𝓝 β_inf) := by
  have hβ₀_pos : 0 < β₀ := hβ₀.1
  have hβ₀_lt : β₀ < 1 / L := hβ₀.2
  have hLβ₀_lt : L * β₀ < 1 := (lt_div_iff₀' hL).mp hβ₀_lt
  have hc₀_pos : 0 < 1 - L ^ 2 * β₀ ^ 2 := by
    nlinarith [mul_pos hL hβ₀_pos, show L ^ 2 * β₀ ^ 2 = (L * β₀) ^ 2 by ring]
  have h1D_pos : 0 < 1 + D := by linarith
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr
  have h2r_pos : 0 < 2 * r - 1 := by linarith
  have hdenom_pos : 0 < (2 * r - 1) * L ^ 2 * β₀ ^ 2 := by positivity
  have hfrac_lt :
      (2 * r - 1) * (1 + D) * L ^ 2 * β₀ ^ 2 / (r * (r - 1) * (1 - L ^ 2 * β₀ ^ 2)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hmul := (lt_div_iff₀ hdenom_pos).mp (show 1 + D < _ by linarith)
    linarith
  set β_lo : ℝ :=
    (1 - (2 * r - 1) * (1 + D) * L ^ 2 * β₀ ^ 2 / (r * (r - 1) * (1 - L ^ 2 * β₀ ^ 2))) * β₀
  have hβ_lo_pos : 0 < β_lo := mul_pos (sub_pos.mpr hfrac_lt) hβ₀_pos
  set c : ℝ := (1 + D) * (L ^ 2 * β₀ ^ 3 / (1 - L ^ 2 * β₀ ^ 2))
  have hc_pos : 0 < c := by positivity
  have hc_bound : c * ((2 * r - 1) / (2 * r * (r - 1))) ≤ β₀ - β_lo := by
    have h1 : c * ((2 * r - 1) / (2 * r * (r - 1))) = (1 / 2 : ℝ) * (β₀ - β_lo) := by
      dsimp [c, β_lo]; field_simp; ring
    have hdiff : 0 ≤ β₀ - β_lo := by
      have : β₀ - β_lo =
          ((2 * r - 1) * (1 + D) * L ^ 2 * β₀ ^ 2 / (r * (r - 1) * (1 - L ^ 2 * β₀ ^ 2))) * β₀ := by
        dsimp [β_lo]; ring
      rw [this]; positivity
    linarith
  have h_inv_step : ∀ k : ℕ,
      β₀ - c * ∑ i ∈ Finset.range k, (1 / (((i : ℝ) + r) ^ 2 - 1)) ≤
          segVaryBeta L r D β₀ k ∧
        segVaryBeta L r D β₀ k ≤ β₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlo_le : β_lo ≤ segVaryBeta L r D β₀ k := by
        have hmul := mul_le_mul_of_nonneg_left (sum_inv_sq_sub_one_le r hr k) hc_pos.le
        linarith [ih.1, hc_bound]
      have hbk_pos : 0 < segVaryBeta L r D β₀ k := lt_of_lt_of_le hβ_lo_pos hlo_le
      have hbk_le : segVaryBeta L r D β₀ k ≤ β₀ := ih.2
      have hsq_le : (segVaryBeta L r D β₀ k) ^ 2 ≤ β₀ ^ 2 :=
        pow_le_pow_left₀ hbk_pos.le hbk_le 2
      have hratio_le :
          L ^ 2 * (segVaryBeta L r D β₀ k) ^ 3 / (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2) ≤
            L ^ 2 * β₀ ^ 3 / (1 - L ^ 2 * β₀ ^ 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbk_pos.le hbk_le 3) (sq_nonneg L))
          hc₀_pos (by nlinarith [sq_nonneg L])
      have hk_den_pos : 0 < ((k : ℝ) + r) ^ 2 - 1 := by
        have hkr : 1 < (k : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      have hden_pos : 0 < 1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2 := by nlinarith [sq_nonneg L]
      have hstep_le :
          (1 + D) * (L ^ 2 * (segVaryBeta L r D β₀ k) ^ 3 /
            ((((k : ℝ) + r) ^ 2 - 1) * (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2))) ≤
              c * (1 / (((k : ℝ) + r) ^ 2 - 1)) := by
        rw [show (1 + D) * (L ^ 2 * (segVaryBeta L r D β₀ k) ^ 3 /
              ((((k : ℝ) + r) ^ 2 - 1) * (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2))) =
            (1 + D) * (L ^ 2 * (segVaryBeta L r D β₀ k) ^ 3 /
              (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2)) *
              (1 / (((k : ℝ) + r) ^ 2 - 1)) by field_simp]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio_le h1D_pos.le) (by positivity)
      have hstep_nn :
          0 ≤ (1 + D) * (L ^ 2 * (segVaryBeta L r D β₀ k) ^ 3 /
            ((((k : ℝ) + r) ^ 2 - 1) * (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2))) := by
        positivity
      rw [segVaryBeta_succ]
      exact ⟨by rw [Finset.sum_range_succ, mul_add]; linarith [ih.1, hstep_le], by linarith⟩
  have h_bounds : ∀ k : ℕ, β_lo ≤ segVaryBeta L r D β₀ k ∧ segVaryBeta L r D β₀ k ≤ β₀ := fun k ↦
    ⟨by have := mul_le_mul_of_nonneg_left (sum_inv_sq_sub_one_le r hr k) hc_pos.le
        linarith [(h_inv_step k).1, hc_bound], (h_inv_step k).2⟩
  have hIoo : ∀ k, segVaryBeta L r D β₀ k ∈ Set.Ioo 0 (1 / L) := fun k ↦
    ⟨lt_of_lt_of_le hβ_lo_pos (h_bounds k).1, lt_of_le_of_lt (h_bounds k).2 hβ₀_lt⟩
  have hanti : Antitone (segVaryBeta L r D β₀) := by
    apply antitone_nat_of_succ_le; intro k; rw [segVaryBeta_succ]
    have hbk := hIoo k
    have hLbk_lt : L * segVaryBeta L r D β₀ k < 1 := (lt_div_iff₀' hL).mp hbk.2
    have hden_pos : 0 < 1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2 := by
      nlinarith [mul_pos hL hbk.1,
        show L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2 = (L * segVaryBeta L r D β₀ k) ^ 2 by ring]
    have hk_den_pos : 0 < ((k : ℝ) + r) ^ 2 - 1 := by
      have hkr : 1 < (k : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hbk_nn : 0 ≤ segVaryBeta L r D β₀ k := hbk.1.le
    have hstep_nn :
        0 ≤ (1 + D) * (L ^ 2 * (segVaryBeta L r D β₀ k) ^ 3 /
          ((((k : ℝ) + r) ^ 2 - 1) * (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2))) := by
      positivity
    linarith
  have hbdd : BddBelow (Set.range (segVaryBeta L r D β₀)) :=
    ⟨β_lo, fun _ hy ↦ by rcases hy with ⟨k, rfl⟩; exact (h_bounds k).1⟩
  refine ⟨hanti, hIoo, ⨅ k, segVaryBeta L r D β₀ k,
    lt_of_lt_of_le hβ_lo_pos (le_ciInf fun k ↦ (h_bounds k).1),
    fun k ↦ ciInf_le hbdd k, tendsto_atTop_ciInf hanti hbdd⟩

end Lemma1

/-! ## Recurrence Boundedness (`lem:2`) -/

section Lemma2

private lemma prod_rec_inv_sq_uniform {r E₁ E₂ : ℝ}
    (hr : 1 < r) (hE₁_nn : 0 ≤ E₁) (hE₂_nn : 0 ≤ E₂) (hE₁_lt : E₁ < r ^ 2 - 1) :
    ∃ E₃ > 0, ∀ a : ℕ → ℝ, (∀ k : ℕ, 0 ≤ a k) →
      (∀ k : ℕ, (1 - E₁ / (((k : ℝ) + r) ^ 2 - 1)) * a (k + 1) ≤
        (E₂ / (((k : ℝ) + r - 1) * ((k : ℝ) + r))) * a 0 + a k) →
      ∀ k : ℕ, a k ≤ E₃ * a 0 := by
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr
  have hδ_pos : 0 < r ^ 2 - 1 - E₁ := sub_pos.mpr hE₁_lt
  let p : ℕ → ℝ := fun j ↦ 1 - E₁ / (((j : ℝ) + r) ^ 2 - 1)
  have hp_Ioc : ∀ j : ℕ, 0 < p j ∧ p j ≤ 1 := by
    intro j
    have hj : r ^ 2 - 1 ≤ ((j : ℝ) + r) ^ 2 - 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hden_pos : 0 < ((j : ℝ) + r) ^ 2 - 1 := by linarith
    exact ⟨by dsimp [p]; rw [sub_pos, div_lt_one hden_pos]; linarith,
      by dsimp [p]; linarith [div_nonneg hE₁_nn hden_pos.le]⟩
  let Q : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, p j
  have hQ_bnd : ∀ k : ℕ, 0 < Q k ∧ Q k ≤ 1 := by
    intro k
    induction k with
    | zero => simp [Q]
    | succ k ih =>
      dsimp [Q] at ih ⊢
      rw [Finset.prod_range_succ]
      exact ⟨mul_pos ih.1 (hp_Ioc k).1, by nlinarith [(hp_Ioc k).1, (hp_Ioc k).2]⟩
  have hQ_inv_le : ∀ k : ℕ, (Q k)⁻¹ ≤ Real.exp (E₁ / (r ^ 2 - 1 - E₁) + E₁) := by
    intro k
    have hprod_inv :
        (Q k)⁻¹ = ∏ j ∈ Finset.range k, (1 + E₁ / (((j : ℝ) + r) ^ 2 - 1 - E₁)) := by
      dsimp [Q]
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : r ^ 2 - 1 ≤ ((j : ℝ) + r) ^ 2 - 1 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have h1 : 0 < ((j : ℝ) + r) ^ 2 - 1 := by linarith
      have h2 : 0 < ((j : ℝ) + r) ^ 2 - 1 - E₁ := by linarith
      dsimp [p]; field_simp; ring
    have hprod_exp :
        (Q k)⁻¹ ≤ Real.exp (∑ j ∈ Finset.range k, E₁ / (((j : ℝ) + r) ^ 2 - 1 - E₁)) := by
      rw [hprod_inv, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ by
        linarith [Real.add_one_le_exp (E₁ / (((j : ℝ) + r) ^ 2 - 1 - E₁))])
      have hj : r ^ 2 - 1 ≤ ((j : ℝ) + r) ^ 2 - 1 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have h2 : 0 < ((j : ℝ) + r) ^ 2 - 1 - E₁ := by linarith
      positivity
    refine hprod_exp.trans (Real.exp_le_exp.mpr ?_)
    cases k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add]
      have htele : ∀ m : ℕ,
          ∑ i ∈ Finset.range m, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) =
            1 - 1 / ((m : ℝ) + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, ihm]; push_cast; ring
      have hstep : ∀ m : ℕ,
          E₁ / (((↑(m + 1) : ℝ) + r) ^ 2 - 1 - E₁) ≤
            E₁ * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) := by
        intro m
        have hcomp : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ ((↑(m + 1) : ℝ) + r) ^ 2 - 1 - E₁ := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hm_pos : 0 < ((m : ℝ) + 1) * ((m : ℝ) + 2) := by positivity
        rw [show E₁ * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) =
            E₁ / (((m : ℝ) + 1) * ((m : ℝ) + 2)) by field_simp; ring]
        exact div_le_div_of_nonneg_left hE₁_nn hm_pos hcomp
      have htail :
          ∑ m ∈ Finset.range n, E₁ / (((↑(m + 1) : ℝ) + r) ^ 2 - 1 - E₁) ≤ E₁ :=
        calc _ ≤ ∑ m ∈ Finset.range n, E₁ * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) :=
                Finset.sum_le_sum fun m _ ↦ hstep m
          _ = E₁ * (1 - 1 / ((n : ℝ) + 1)) := by rw [← Finset.mul_sum, htele n]
          _ ≤ E₁ := by nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      linarith
  let E₃ : ℝ := Real.exp (E₁ / (r ^ 2 - 1 - E₁) + E₁) * (1 + E₂ / (r - 1))
  refine ⟨E₃, by positivity, fun a ha_nn hrec k ↦ ?_⟩
  have hQ_step : ∀ j : ℕ, Q (j + 1) * a (j + 1) ≤
      Q j * a j + (E₂ / (((j : ℝ) + r - 1) * ((j : ℝ) + r))) * a 0 := by
    intro j
    have hmul := mul_le_mul_of_nonneg_left (hrec j) (hQ_bnd j).1.le
    have hQsucc : Q (j + 1) = Q j * p j := by dsimp [Q]; rw [Finset.prod_range_succ]
    dsimp [p] at hQsucc
    have h1 : 0 < (j : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : 0 < (j : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hterm_nn : 0 ≤ (E₂ / (((j : ℝ) + r - 1) * ((j : ℝ) + r))) * a 0 :=
      mul_nonneg (div_nonneg hE₂_nn (mul_pos h1 h2).le) (ha_nn 0)
    have hdrop := mul_le_of_le_one_left hterm_nn (hQ_bnd j).2
    rw [mul_add, ← mul_assoc, ← hQsucc] at hmul
    linarith
  have hQ_sum : ∀ m : ℕ, Q m * a m ≤
      a 0 + (∑ j ∈ Finset.range m, E₂ / (((j : ℝ) + r - 1) * ((j : ℝ) + r))) * a 0 := by
    intro m
    induction m with
    | zero => simp [Q]
    | succ m ihm => rw [Finset.sum_range_succ, add_mul]; linarith [hQ_step m, ihm]
  have hsum_le :
      ∑ j ∈ Finset.range k, E₂ / (((j : ℝ) + r - 1) * ((j : ℝ) + r)) ≤ E₂ / (r - 1) := by
    have htele : ∀ m : ℕ,
        ∑ j ∈ Finset.range m, (1 / ((j : ℝ) + r - 1) - 1 / ((j : ℝ) + r)) =
          1 / (r - 1) - 1 / ((m : ℝ) + r - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm]; push_cast; ring
    have hrew : ∀ j : ℕ, E₂ / (((j : ℝ) + r - 1) * ((j : ℝ) + r)) =
        E₂ * (1 / ((j : ℝ) + r - 1) - 1 / ((j : ℝ) + r)) := by
      intro j
      have h1 : 0 < (j : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have h2 : 0 < (j : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) j]
      field_simp; ring
    simp_rw [hrew, ← Finset.mul_sum, htele k]
    have hkr_pos : 0 < (k : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hnon : 0 ≤ E₂ * (1 / ((k : ℝ) + r - 1)) := mul_nonneg hE₂_nn (by positivity)
    rw [mul_sub, mul_one_div]
    linarith
  have hQa_le : Q k * a k ≤ (1 + E₂ / (r - 1)) * a 0 := by
    linarith [hQ_sum k, mul_le_mul_of_nonneg_right hsum_le (ha_nn 0)]
  have ha_eq : a k = (Q k)⁻¹ * (Q k * a k) := by field_simp [(hQ_bnd k).1.ne']
  calc a k = (Q k)⁻¹ * (Q k * a k) := ha_eq
    _ ≤ Real.exp (E₁ / (r ^ 2 - 1 - E₁) + E₁) * ((1 + E₂ / (r - 1)) * a 0) :=
      mul_le_mul (hQ_inv_le k) hQa_le (mul_nonneg (hQ_bnd k).1.le (ha_nn k))
        (Real.exp_pos _).le
    _ = E₃ * a 0 := by ring

/-- Boundedness from a quadratic inverse-square recurrence (`lem:2`, `Manuscript.tex:1240-1275`):
if `a k ≥ 0`, `1 < r`, `0 < E₁ < r ^ 2 - 1`, `0 < E₂`, and
`(1 - E₁ / ((k + r)^2 - 1)) a (k + 1) ≤ (E₂ / ((k + r - 1)(k + r))) a 0 + a k`, then
`a k ≤ E₃ * a 0` for all `k ≥ 1`. -/
theorem bounded_of_rec_inv_sq {r E₁ E₂ : ℝ} {a : ℕ → ℝ}
    (hr : 1 < r) (hE₁_pos : 0 < E₁) (hE₂_pos : 0 < E₂) (hE₁_lt : E₁ < r ^ 2 - 1)
    (ha_nn : ∀ k : ℕ, 0 ≤ a k)
    (hrec : ∀ k : ℕ,
      (1 - E₁ / (((k : ℝ) + r) ^ 2 - 1)) * a (k + 1) ≤
        (E₂ / (((k : ℝ) + r - 1) * ((k : ℝ) + r))) * a 0 + a k) :
    ∃ E₃ > 0, ∀ k : ℕ, 1 ≤ k → a k ≤ E₃ * a 0 := by
  rcases prod_rec_inv_sq_uniform hr hE₁_pos.le hE₂_pos.le hE₁_lt with ⟨E₃, hE₃, hbound⟩
  exact ⟨E₃, hE₃, fun k _ ↦ hbound a ha_nn hrec k⟩

end Lemma2

/-! ## Appendix A Theorem & Constant Step-Size Corollary (`coro:segconstant`) -/

section ConvergenceRates

private lemma seg_lyap_lower_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → H) (α β C : ℕ → ℝ) (z₀ z_star : H) (A B : ℕ → ℝ) (k : ℕ)
    (hA_pos : 0 < A k) :
    (A k / 4) * ‖F (segZ F α β C z₀ k)‖ ^ 2 +
        B k * ⟪F (segZ F α β C z₀ k), segZ F α β C z₀ k - z_star⟫_ℝ -
        (B k ^ 2 / A k) * ‖segU F α β C z₀ k - z_star‖ ^ 2 ≤
      segLyap F α β C z₀ A B k := by
  set z := segZ F α β C z₀ k
  set u := segU F α β C z₀ k
  have hsq : 0 ≤ ‖A k • F z + (2 * B k) • (z_star - u)‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs] at hsq
  have hnorm : ‖z_star - u‖ ^ 2 = ‖u - z_star‖ ^ 2 := norm_sub_rev z_star u ▸ rfl
  have hmul :
      4 * A k * ((A k / 4) * ‖F z‖ ^ 2 + B k * ⟪F z, z_star - u⟫_ℝ +
        (B k ^ 2 / A k) * ‖u - z_star‖ ^ 2) =
        A k ^ 2 * ‖F z‖ ^ 2 + 2 * (A k * (2 * B k * ⟪F z, z_star - u⟫_ℝ)) +
          (2 * B k) ^ 2 * ‖z_star - u‖ ^ 2 := by
    rw [hnorm]; field_simp; ring
  have hcomp :
      0 ≤ (A k / 4) * ‖F z‖ ^ 2 + B k * ⟪F z, z_star - u⟫_ℝ +
        (B k ^ 2 / A k) * ‖u - z_star‖ ^ 2 := by
    nlinarith [hsq, hmul, show (0 : ℝ) < 4 * A k by positivity]
  have hid :
      segLyap F α β C z₀ A B k =
        (A k / 2) * ‖F z‖ ^ 2 + B k * ⟪F z, z - z_star⟫_ℝ + B k * ⟪F z, z_star - u⟫_ℝ := by
    rw [segLyap_def]
    change (A k / 2) * ‖F z‖ ^ 2 + B k * ⟪F z, z - u⟫_ℝ = _
    rw [show z - u = (z - z_star) + (z_star - u) by module, inner_add_right]
    ring
  linarith

private lemma seg_finite_step_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {L r : ℝ} (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {β C : ℕ → ℝ} (hβ : ∀ k, β k ∈ Set.Ioo 0 (1 / L))
    {C_bnd : ℝ} (hC_pos : 0 < C_bnd) (hC_le : ∀ k, |C k| ≤ C_bnd / ((k : ℝ) + r - 1))
    (hr : 1 < r) {z₀ z_star : H} (hz_star : F z_star = 0) :
    let ρ_step : ℝ := max 5 (1 + 5 * L * (C_bnd / (r - 1)))
    1 ≤ ρ_step ∧ ∀ j : ℕ,
      max ‖segZ F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ j - z_star‖
          ‖segU F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ j - z_star‖ ≤
        ρ_step ^ j * ‖z₀ - z_star‖ := by
  intro ρ_step
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr
  have hρ1 : 1 ≤ ρ_step := le_trans (by norm_num) (le_max_left 5 _)
  refine ⟨hρ1, fun j ↦ ?_⟩
  induction j with
  | zero => simp
  | succ k ih =>
    set α : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + r)
    have hαk_pos : 0 < α k := by positivity
    have hkr : 1 < (k : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1α_nn : 0 ≤ 1 - α k := sub_nonneg.mpr ((div_lt_one (by positivity)).mpr hkr).le
    have hβL : β k * L ≤ 1 := (le_div_iff₀ hL).mp (hβ k).2.le
    set zk := segZ F α β C z₀ k
    set uk := segU F α β C z₀ k
    set M := max ‖zk - z_star‖ ‖uk - z_star‖
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
    have hlip0 : ∀ x : H, ‖F x‖ ≤ L * ‖x - z_star‖ := fun x ↦ by
      simpa [hz_star, sub_zero] using hF_lip x z_star
    have hzt : ‖segZTilde F α β C z₀ k - z_star‖ ≤ M := by
      have hid : segZTilde F α β C z₀ k - z_star =
          (1 - α k) • (zk - z_star) + α k • (uk - z_star) := by
        rw [segZTilde_def]; module
      calc ‖segZTilde F α β C z₀ k - z_star‖
          ≤ ‖(1 - α k) • (zk - z_star)‖ + ‖α k • (uk - z_star)‖ := by
            rw [hid]; exact norm_add_le _ _
        _ = (1 - α k) * ‖zk - z_star‖ + α k * ‖uk - z_star‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1α_nn, Real.norm_of_nonneg hαk_pos.le]
        _ ≤ (1 - α k) * M + α k * M := by
          nlinarith [le_max_left ‖zk - z_star‖ ‖uk - z_star‖,
            le_max_right ‖zk - z_star‖ ‖uk - z_star‖]
        _ = M := by ring
    have hzh : ‖segZHalf F α β C z₀ k - z_star‖ ≤ 2 * M := by
      have hid : segZHalf F α β C z₀ k - z_star =
          (segZTilde F α β C z₀ k - z_star) - β k • F zk := by
        rw [segZHalf_def]; module
      have hFzk : ‖F zk‖ ≤ L * M :=
        (hlip0 zk).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hL.le)
      calc ‖segZHalf F α β C z₀ k - z_star‖
          ≤ ‖segZTilde F α β C z₀ k - z_star‖ + ‖β k • F zk‖ := by
            rw [hid]; exact norm_sub_le _ _
        _ = ‖segZTilde F α β C z₀ k - z_star‖ + β k * ‖F zk‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hβ k).1.le]
        _ ≤ M + β k * (L * M) := by nlinarith [(hβ k).1.le]
        _ ≤ 2 * M := by nlinarith
    have hz1 : ‖segZ F α β C z₀ (k + 1) - z_star‖ ≤ 5 * M := by
      have hFzh : ‖F (segZHalf F α β C z₀ k)‖ ≤ 2 * L * M :=
        (hlip0 _).trans (by nlinarith [hL.le])
      have hid : segZ F α β C z₀ (k + 1) - z_star =
          (segZTilde F α β C z₀ k - z_star) - β k • F (segZHalf F α β C z₀ k) := by
        rw [segZ_succ]; module
      calc ‖segZ F α β C z₀ (k + 1) - z_star‖
          ≤ ‖segZTilde F α β C z₀ k - z_star‖ + ‖β k • F (segZHalf F α β C z₀ k)‖ := by
            rw [hid]; exact norm_sub_le _ _
        _ = ‖segZTilde F α β C z₀ k - z_star‖ + β k * ‖F (segZHalf F α β C z₀ k)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hβ k).1.le]
        _ ≤ M + β k * (2 * L * M) := by nlinarith [(hβ k).1.le]
        _ ≤ 5 * M := by nlinarith
    have hCk_le : |C k| ≤ C_bnd / (r - 1) :=
      (hC_le k).trans (div_le_div_of_nonneg_left hC_pos.le hr_sub
        (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have hFz1 : ‖F (segZ F α β C z₀ (k + 1))‖ ≤ 5 * L * M :=
      (hlip0 _).trans (by nlinarith [hL.le])
    have hu1 : ‖segU F α β C z₀ (k + 1) - z_star‖ ≤
        (1 + 5 * L * (C_bnd / (r - 1))) * M := by
      have hid : segU F α β C z₀ (k + 1) - z_star =
          (uk - z_star) - C k • F (segZ F α β C z₀ (k + 1)) := by
        rw [segU_succ]; module
      have hmul := mul_le_mul hCk_le hFz1 (norm_nonneg _) (by positivity)
      calc ‖segU F α β C z₀ (k + 1) - z_star‖
          ≤ ‖uk - z_star‖ + ‖C k • F (segZ F α β C z₀ (k + 1))‖ := by
            rw [hid]; exact norm_sub_le _ _
        _ = ‖uk - z_star‖ + |C k| * ‖F (segZ F α β C z₀ (k + 1))‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M + (C_bnd / (r - 1)) * (5 * L * M) :=
            add_le_add (le_max_right _ _) hmul
        _ = (1 + 5 * L * (C_bnd / (r - 1))) * M := by ring
    have hmax1 : max ‖segZ F α β C z₀ (k + 1) - z_star‖
        ‖segU F α β C z₀ (k + 1) - z_star‖ ≤ ρ_step * M :=
      max_le (hz1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM_nn))
        (hu1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn))
    calc _ ≤ ρ_step * M := hmax1
      _ ≤ ρ_step * (ρ_step ^ k * ‖z₀ - z_star‖) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      _ = ρ_step ^ (k + 1) * ‖z₀ - z_star‖ := by ring

private lemma seg_lyap_sq_and_gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {L r β₀ β_inf : ℝ}
    (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F)
    (hr : 1 < r) (hβ_inf : 0 < β_inf)
    {β C : ℕ → ℝ}
    (hβ_range : ∀ k, β k ∈ Set.Ioo 0 (1 / L))
    (hβ_lo : ∀ k, β_inf ≤ β k)
    (hβ₀_eq : β 0 = β₀)
    (hβ_rel : ∀ k,
      β (k + 1) + 2 * C k * (1 / (((k + 1 : ℕ) : ℝ) + r)) =
        β k * (1 / (((k + 1 : ℕ) : ℝ) + r)) *
          (1 - L ^ 2 * β k ^ 2 - (1 / ((k : ℝ) + r)) ^ 2) /
          ((1 / ((k : ℝ) + r)) * (1 - 1 / ((k : ℝ) + r)) * (1 - L ^ 2 * β k ^ 2))) :
    (∀ z₀ z_star : H, z_star ∈ zeroSet (ofFun F) → ∀ k : ℕ,
      ‖F (segZ F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k)‖ ^ 2 ≤
        (2 * (r - 1) * r * L ^ 2 * β₀ / (β_inf * ((k : ℝ) + r - 1) * ((k : ℝ) + r))) *
            ‖z₀ - z_star‖ ^ 2 +
          (4 / (β_inf ^ 2 * ((k : ℝ) + r) ^ 2)) *
            ‖segU F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k - z_star‖ ^ 2) ∧
    (∀ z₀ z_star : H, z_star ∈ zeroSet (ofFun F) → ∀ k : ℕ,
      ⟪F (segZ F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k),
          segZ F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k - z_star⟫_ℝ ≤
        ((r - 1) * r * L ^ 2 * β₀ / 2) / ((k : ℝ) + r - 1) * ‖z₀ - z_star‖ ^ 2 +
          (1 / (β_inf * ((k : ℝ) + r))) *
            ‖segU F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k - z_star‖ ^ 2) := by
  let α : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + r)
  let B : ℕ → ℝ := fun i ↦ (i : ℝ) + r - 1
  let A : ℕ → ℝ := fun i ↦ β i * ((i : ℝ) + r - 1) * ((i : ℝ) + r)
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le hβ_inf (hβ₀_eq ▸ hβ_lo 0)
  have hα_Ioo : ∀ k, α k ∈ Set.Ioo 0 1 := fun k ↦
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hlyap_noninc : ∀ z₀ k,
      segLyap F α β C z₀ A B (k + 1) ≤ segLyap F α β C z₀ A B k :=
    seg_lyap_noninc hL hF_lip hF_mono hα_Ioo hβ_range (by dsimp [B]; linarith)
      (fun k ↦ by
        dsimp [A, B, α]
        have hkr : (0 : ℝ) < (k : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) k]
        field_simp)
      (fun k ↦ by
        dsimp [B, α]; push_cast
        have hkr : (0 : ℝ) < (k : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hkr1 : (0 : ℝ) < (k : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        field_simp; ring)
      hβ_rel
  have hlyap_le_zero : ∀ z₀ z_star : H, z_star ∈ zeroSet (ofFun F) → ∀ k : ℕ,
      segLyap F α β C z₀ A B k ≤ ((r - 1) * r * L ^ 2 * β₀ / 2) * ‖z₀ - z_star‖ ^ 2 := by
    intro z₀ z_star hz_star k
    have hk_le : segLyap F α β C z₀ A B k ≤ segLyap F α β C z₀ A B 0 := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (hlyap_noninc z₀ k).trans ih
    have hz_eq : F z_star = 0 := (mem_ofFun_iff.mp (mem_zeroSet_iff.mp hz_star)).symm
    have hF0 : ‖F z₀‖ ^ 2 ≤ L ^ 2 * ‖z₀ - z_star‖ ^ 2 := by
      have h1 : ‖F z₀‖ ≤ L * ‖z₀ - z_star‖ := by simpa [hz_eq, sub_zero] using hF_lip z₀ z_star
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
    have h0 : segLyap F α β C z₀ A B 0 ≤ ((r - 1) * r * L ^ 2 * β₀ / 2) * ‖z₀ - z_star‖ ^ 2 := by
      rw [segLyap_zero, show A 0 / 2 = (r - 1) * r * β₀ / 2 by dsimp [A]; rw [hβ₀_eq]; ring]
      nlinarith [show 0 ≤ (r - 1) * r * β₀ / 2 by positivity]
    exact hk_le.trans h0
  have hAk_pos : ∀ k : ℕ, 0 < A k := fun k ↦
    mul_pos (mul_pos (hβ_range k).1 (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  constructor
  · intro z₀ z_star hz_star k
    have hz_eq : F z_star = 0 := (mem_ofFun_iff.mp (mem_zeroSet_iff.mp hz_star)).symm
    have hk1 : 0 < (k : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk2 : 0 < (k : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hmono : 0 ≤ B k * ⟪F (segZ F α β C z₀ k), segZ F α β C z₀ k - z_star⟫_ℝ := by
      have hm := (isMonotoneOperator_iff.mp hF_mono) (segZ F α β C z₀ k) z_star
      rw [hz_eq, sub_zero] at hm
      exact mul_nonneg (by dsimp [B]; positivity) hm
    have hlow := seg_lyap_lower_bound F α β C z₀ z_star A B k (hAk_pos k)
    have hup := hlyap_le_zero z₀ z_star hz_star k
    have h1 : (A k / 4) * ‖F (segZ F α β C z₀ k)‖ ^ 2 ≤
        ((r - 1) * r * L ^ 2 * β₀ / 2) * ‖z₀ - z_star‖ ^ 2 +
          (B k ^ 2 / A k) * ‖segU F α β C z₀ k - z_star‖ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hAk_pos k).le)
    have hleft : 4 / A k * (A k / 4 * ‖F (segZ F α β C z₀ k)‖ ^ 2) =
        ‖F (segZ F α β C z₀ k)‖ ^ 2 := by field_simp [(hAk_pos k).ne']
    have hterm1 : 4 / A k * ((r - 1) * r * L ^ 2 * β₀ / 2) ≤
        2 * (r - 1) * r * L ^ 2 * β₀ / (β_inf * ((k : ℝ) + r - 1) * ((k : ℝ) + r)) := by
      rw [show 4 / A k * ((r - 1) * r * L ^ 2 * β₀ / 2) =
          2 * (r - 1) * r * L ^ 2 * β₀ / (β k * ((k : ℝ) + r - 1) * ((k : ℝ) + r))
        by dsimp [A]; field_simp; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hβ_lo k) hk1.le) hk2.le)
    have hterm2 : 4 / A k * (B k ^ 2 / A k) ≤ 4 / (β_inf ^ 2 * ((k : ℝ) + r) ^ 2) := by
      rw [show 4 / A k * (B k ^ 2 / A k) = 4 / (β k ^ 2 * ((k : ℝ) + r) ^ 2)
        by dsimp [A, B]; field_simp]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ_inf.le (hβ_lo k) 2) (sq_nonneg _))
    nlinarith [sq_nonneg ‖z₀ - z_star‖, sq_nonneg ‖segU F α β C z₀ k - z_star‖]
  · intro z₀ z_star hz_star k
    have hk1 : 0 < (k : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk2 : 0 < (k : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hBk_pos : 0 < B k := by dsimp [B]; positivity
    have hlow := seg_lyap_lower_bound F α β C z₀ z_star A B k (hAk_pos k)
    have hup := hlyap_le_zero z₀ z_star hz_star k
    have h1 : B k * ⟪F (segZ F α β C z₀ k), segZ F α β C z₀ k - z_star⟫_ℝ ≤
        ((r - 1) * r * L ^ 2 * β₀ / 2) * ‖z₀ - z_star‖ ^ 2 +
          (B k ^ 2 / A k) * ‖segU F α β C z₀ k - z_star‖ ^ 2 := by
      nlinarith [mul_nonneg (div_nonneg (hAk_pos k).le (by norm_num : (0 : ℝ) ≤ 4))
        (sq_nonneg ‖F (segZ F α β C z₀ k)‖)]
    have hmul := div_le_div_of_nonneg_right h1 hBk_pos.le
    rw [show B k * ⟪F (segZ F α β C z₀ k), segZ F α β C z₀ k - z_star⟫_ℝ / B k =
        ⟪F (segZ F α β C z₀ k), segZ F α β C z₀ k - z_star⟫_ℝ
      by field_simp [hBk_pos.ne'], add_div] at hmul
    have hterm2 : (B k ^ 2 / A k) / B k ≤ 1 / (β_inf * ((k : ℝ) + r)) := by
      rw [show (B k ^ 2 / A k) / B k = 1 / (β k * ((k : ℝ) + r))
        by dsimp [A, B]; field_simp]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_right (hβ_lo k) hk2.le)
    have ht1 : ((r - 1) * r * L ^ 2 * β₀ / 2) * ‖z₀ - z_star‖ ^ 2 / B k =
        ((r - 1) * r * L ^ 2 * β₀ / 2) / ((k : ℝ) + r - 1) * ‖z₀ - z_star‖ ^ 2 := by
      dsimp [B]; ring
    have hdiv2 : (B k ^ 2 / A k) * ‖segU F α β C z₀ k - z_star‖ ^ 2 / B k ≤
        (1 / (β_inf * ((k : ℝ) + r))) * ‖segU F α β C z₀ k - z_star‖ ^ 2 := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hterm2 (sq_nonneg _)
    linarith

private lemma seg_u_rec_of_lyap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {L r β₀ β_inf C_bnd : ℝ}
    (hL : 0 < L) (hr : 1 < r) (hβ_inf : 0 < β_inf) (hβ₀_pos : 0 < β₀) (hC_pos : 0 < C_bnd)
    {β C : ℕ → ℝ} (hC_le : ∀ k, |C k| ≤ C_bnd / ((k : ℝ) + r - 1))
    (hF_sq_bound : ∀ z₀ z_star : H, z_star ∈ zeroSet (ofFun F) → ∀ k : ℕ,
      ‖F (segZ F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k)‖ ^ 2 ≤
        (2 * (r - 1) * r * L ^ 2 * β₀ / (β_inf * ((k : ℝ) + r - 1) * ((k : ℝ) + r))) *
            ‖z₀ - z_star‖ ^ 2 +
          (4 / (β_inf ^ 2 * ((k : ℝ) + r) ^ 2)) *
            ‖segU F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k - z_star‖ ^ 2) :
    let M₁ : ℝ := 2 * C_bnd / β_inf
    let M₂ : ℝ := C_bnd * Real.sqrt (2 * (r - 1) * (r + 1) * L ^ 2 * β₀ / β_inf)
    ∀ z₀ z_star : H, z_star ∈ zeroSet (ofFun F) → ∀ k : ℕ,
      (1 - M₁ / (((k : ℝ) + r) ^ 2 - 1)) *
          ‖segU F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ (k + 1) - z_star‖ ≤
        (M₂ / (((k : ℝ) + r - 1) * ((k : ℝ) + r))) * ‖z₀ - z_star‖ +
          ‖segU F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k - z_star‖ := by
  intro M₁ M₂ z₀ z_star hz_star k
  let α : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + r)
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr
  have hk1_pos : 0 < (k : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk2_pos : 0 < (k : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk3_pos : 0 < (k : ℝ) + r + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hM₂_pos : 0 < M₂ := mul_pos hC_pos (Real.sqrt_pos.mpr (by positivity))
  have htri : ‖segU F α β C z₀ (k + 1) - z_star‖ ≤
      |C k| * ‖F (segZ F α β C z₀ (k + 1))‖ + ‖segU F α β C z₀ k - z_star‖ := by
    have hid : segU F α β C z₀ (k + 1) - z_star =
        (segU F α β C z₀ k - z_star) - C k • F (segZ F α β C z₀ (k + 1)) := by
      rw [segU_succ]; module
    calc _ ≤ ‖segU F α β C z₀ k - z_star‖ + ‖C k • F (segZ F α β C z₀ (k + 1))‖ := by
          rw [hid]; exact norm_sub_le _ _
      _ = |C k| * ‖F (segZ F α β C z₀ (k + 1))‖ + ‖segU F α β C z₀ k - z_star‖ := by
        rw [norm_smul, Real.norm_eq_abs, add_comm]
  have hF1_sq := hF_sq_bound z₀ z_star hz_star (k + 1)
  have hrat_le : 1 / (((k : ℝ) + r) * ((k : ℝ) + r + 1)) ≤
      ((r + 1) / r) / ((k : ℝ) + r + 1) ^ 2 := by
    have h1 : r * ((k : ℝ) + r + 1) ≤ (r + 1) * ((k : ℝ) + r) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp; linarith
  have hF1_sq' :
      ‖F (segZ F α β C z₀ (k + 1))‖ ^ 2 ≤
        ((2 * (r - 1) * (r + 1) * L ^ 2 * β₀ / β_inf) / ((k : ℝ) + r + 1) ^ 2) *
            ‖z₀ - z_star‖ ^ 2 +
          (4 / (β_inf ^ 2 * ((k : ℝ) + r + 1) ^ 2)) *
            ‖segU F α β C z₀ (k + 1) - z_star‖ ^ 2 := by
    have h1 : β_inf * ((↑(k + 1) : ℝ) + r - 1) * ((↑(k + 1) : ℝ) + r) =
        β_inf * ((k : ℝ) + r) * ((k : ℝ) + r + 1) := by push_cast; ring
    have h2 : ((↑(k + 1) : ℝ) + r) ^ 2 = ((k : ℝ) + r + 1) ^ 2 := by push_cast; ring
    rw [h1, h2] at hF1_sq
    have hterm1 :
        2 * (r - 1) * r * L ^ 2 * β₀ / (β_inf * ((k : ℝ) + r) * ((k : ℝ) + r + 1)) ≤
          (2 * (r - 1) * (r + 1) * L ^ 2 * β₀ / β_inf) / ((k : ℝ) + r + 1) ^ 2 := by
      rw [show 2 * (r - 1) * r * L ^ 2 * β₀ / (β_inf * ((k : ℝ) + r) * ((k : ℝ) + r + 1)) =
          (2 * (r - 1) * r * L ^ 2 * β₀ / β_inf) *
            (1 / (((k : ℝ) + r) * ((k : ℝ) + r + 1))) by
          field_simp [hβ_inf.ne', hk2_pos.ne', hk3_pos.ne']]
      exact (mul_le_mul_of_nonneg_left hrat_le (by positivity)).trans_eq
        (by field_simp [hr.ne', hβ_inf.ne', hk3_pos.ne'])
    nlinarith [sq_nonneg ‖z₀ - z_star‖]
  set P := Real.sqrt (2 * (r - 1) * (r + 1) * L ^ 2 * β₀ / β_inf) / ((k : ℝ) + r + 1) *
    ‖z₀ - z_star‖
  set Q := 2 / (β_inf * ((k : ℝ) + r + 1)) * ‖segU F α β C z₀ (k + 1) - z_star‖
  have hPsq : P ^ 2 = ((2 * (r - 1) * (r + 1) * L ^ 2 * β₀ / β_inf) /
      ((k : ℝ) + r + 1) ^ 2) * ‖z₀ - z_star‖ ^ 2 := by
    dsimp [P]; rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  have hQsq : Q ^ 2 = (4 / (β_inf ^ 2 * ((k : ℝ) + r + 1) ^ 2)) *
      ‖segU F α β C z₀ (k + 1) - z_star‖ ^ 2 := by
    dsimp [Q]; field_simp [hβ_inf.ne', hk3_pos.ne']; ring
  have hsqrt_le : ‖F (segZ F α β C z₀ (k + 1))‖ ≤ P + Q := by
    have hsq : ‖F (segZ F α β C z₀ (k + 1))‖ ^ 2 ≤ (P + Q) ^ 2 := by
      nlinarith [show 0 ≤ 2 * P * Q by positivity]
    exact le_of_sq_le_sq hsq (by positivity)
  have h1 := mul_le_mul (hC_le k) hsqrt_le (norm_nonneg _) (by positivity)
  rw [mul_add] at h1
  have ht1 : (C_bnd / ((k : ℝ) + r - 1)) * P ≤
      (M₂ / (((k : ℝ) + r - 1) * ((k : ℝ) + r))) * ‖z₀ - z_star‖ := by
    have hcoef : (C_bnd / ((k : ℝ) + r - 1)) *
          (Real.sqrt (2 * (r - 1) * (r + 1) * L ^ 2 * β₀ / β_inf) / ((k : ℝ) + r + 1)) ≤
        M₂ / (((k : ℝ) + r - 1) * ((k : ℝ) + r)) := by
      rw [show (C_bnd / ((k : ℝ) + r - 1)) *
          (Real.sqrt (2 * (r - 1) * (r + 1) * L ^ 2 * β₀ / β_inf) / ((k : ℝ) + r + 1)) =
          M₂ / (((k : ℝ) + r - 1) * ((k : ℝ) + r + 1)) by
        dsimp [M₂]; field_simp [hk1_pos.ne', hk3_pos.ne']]
      exact div_le_div_of_nonneg_left hM₂_pos.le (by positivity) (by nlinarith)
    dsimp [P]; nlinarith [norm_nonneg (z₀ - z_star)]
  have ht2 : (C_bnd / ((k : ℝ) + r - 1)) * Q =
      (M₁ / (((k : ℝ) + r) ^ 2 - 1)) * ‖segU F α β C z₀ (k + 1) - z_star‖ := by
    dsimp [M₁, Q]
    rw [show ((k : ℝ) + r) ^ 2 - 1 = ((k : ℝ) + r - 1) * ((k : ℝ) + r + 1) by ring]
    field_simp [hβ_inf.ne', hk1_pos.ne', hk3_pos.ne']
  linarith

private lemma seg_rate_and_gap_of_params
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {L r β₀ β_inf C_bnd : ℝ}
    (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F)
    (hr : 1 < r) (hβ_inf : 0 < β_inf) (hC_pos : 0 < C_bnd)
    {β C : ℕ → ℝ}
    (hβ_range : ∀ k, β k ∈ Set.Ioo 0 (1 / L))
    (hβ_lo : ∀ k, β_inf ≤ β k)
    (hβ₀_eq : β 0 = β₀)
    (hC_le : ∀ k, |C k| ≤ C_bnd / ((k : ℝ) + r - 1))
    (hβ_rel : ∀ k,
      β (k + 1) + 2 * C k * (1 / (((k + 1 : ℕ) : ℝ) + r)) =
        β k * (1 / (((k + 1 : ℕ) : ℝ) + r)) *
          (1 - L ^ 2 * β k ^ 2 - (1 / ((k : ℝ) + r)) ^ 2) /
          ((1 / ((k : ℝ) + r)) * (1 - 1 / ((k : ℝ) + r)) * (1 - L ^ 2 * β k ^ 2))) :
    (∃ K₁ > 0, ∀ (z₀ : H) (z_star : H), z_star ∈ zeroSet (ofFun F) → ∀ k : ℕ,
      ‖F (segZ F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k)‖ ^ 2 ≤
        K₁ * ‖z₀ - z_star‖ ^ 2 / (((k : ℝ) + r - 1) * ((k : ℝ) + r))) ∧
    (∃ K₂ > 0, ∀ (z₀ : H) (z_star : H), z_star ∈ zeroSet (ofFun F) → ∀ k : ℕ,
      ⟪F (segZ F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k),
        segZ F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k - z_star⟫_ℝ ≤
        K₂ * ‖z₀ - z_star‖ ^ 2 / ((k : ℝ) + r - 1)) := by
  let α : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + r)
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le hβ_inf (hβ₀_eq ▸ hβ_lo 0)
  obtain ⟨hF_sq_bound, hgap_raw⟩ :=
    seg_lyap_sq_and_gap hL hF_lip hF_mono hr hβ_inf hβ_range hβ_lo hβ₀_eq hβ_rel
  set M₁ : ℝ := 2 * C_bnd / β_inf
  set M₂ : ℝ := C_bnd * Real.sqrt (2 * (r - 1) * (r + 1) * L ^ 2 * β₀ / β_inf)
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_pos : 0 < M₂ := mul_pos hC_pos (Real.sqrt_pos.mpr (by positivity))
  have h_rec_u := seg_u_rec_of_lyap hL hr hβ_inf hβ₀_pos hC_pos hC_le hF_sq_bound
  let k₀ : ℕ := Nat.ceil (M₁ + 1)
  let r' : ℝ := r + (k₀ : ℝ)
  have hk₀_ge : M₁ + 1 ≤ (k₀ : ℝ) := Nat.le_ceil (M₁ + 1)
  have hr'_gt : 1 < r' := by dsimp [r']; linarith [Nat.cast_nonneg (α := ℝ) k₀]
  have hM₁_lt' : M₁ < r' ^ 2 - 1 := by dsimp [r']; nlinarith [Nat.cast_nonneg (α := ℝ) k₀]
  rcases prod_rec_inv_sq_uniform hr'_gt hM₁_pos.le hM₂_pos.le hM₁_lt' with ⟨E₃, _, hE₃_bound⟩
  let ρ_step : ℝ := max 5 (1 + 5 * L * (C_bnd / (r - 1)))
  have hρ_ge1 : 1 ≤ ρ_step := le_trans (by norm_num) (le_max_left 5 _)
  have hρ_pow_ge1 : 1 ≤ ρ_step ^ k₀ := one_le_pow₀ hρ_ge1
  let C_u : ℝ := max (ρ_step ^ k₀) (E₃ * ρ_step ^ k₀)
  have hC_u_pos : 0 < C_u := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h_u_bound : ∀ z₀ z_star : H, z_star ∈ zeroSet (ofFun F) → ∀ k : ℕ,
      ‖segU F α β C z₀ k - z_star‖ ≤ C_u * ‖z₀ - z_star‖ := by
    intro z₀ z_star hz_star k
    have hz_eq : F z_star = 0 := (mem_ofFun_iff.mp (mem_zeroSet_iff.mp hz_star)).symm
    have hfin := seg_finite_step_bound hL hF_lip hβ_range hC_pos hC_le hr (z₀ := z₀) hz_eq
    by_cases hk : k ≤ k₀
    · have hk_le : ρ_step ^ k ≤ ρ_step ^ k₀ := pow_le_pow_right₀ hρ_ge1 hk
      calc ‖segU F α β C z₀ k - z_star‖ ≤ ρ_step ^ k * ‖z₀ - z_star‖ :=
            le_trans (le_max_right _ _) (hfin.2 k)
        _ ≤ ρ_step ^ k₀ * ‖z₀ - z_star‖ := mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)
        _ ≤ C_u * ‖z₀ - z_star‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · push Not at hk
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + k₀ := ⟨k - k₀, (Nat.sub_add_cancel hk.le).symm⟩
      let b : ℕ → ℝ := fun i ↦
        if i = 0 then ρ_step ^ k₀ * ‖z₀ - z_star‖ else ‖segU F α β C z₀ (i + k₀) - z_star‖
      have hb_nn : ∀ i : ℕ, 0 ≤ b i := fun i ↦ by dsimp [b]; split_ifs <;> positivity
      have hb_rec : ∀ i : ℕ,
          (1 - M₁ / (((i : ℝ) + r') ^ 2 - 1)) * b (i + 1) ≤
            (M₂ / (((i : ℝ) + r' - 1) * ((i : ℝ) + r'))) * b 0 + b i := by
        intro i
        have hi := h_rec_u z₀ z_star hz_star (i + k₀)
        have hb1 : b (i + 1) = ‖segU F α β C z₀ (i + k₀ + 1) - z_star‖ := by
          dsimp [b]; simp [add_assoc, add_left_comm, add_comm]
        have hb0 : b 0 = ρ_step ^ k₀ * ‖z₀ - z_star‖ := by simp [b]
        have hcast1 : ((i : ℝ) + r') ^ 2 - 1 = (((↑(i + k₀) : ℝ) + r) ^ 2 - 1) := by
          dsimp [r']; push_cast; ring
        have hcast2 : ((i : ℝ) + r' - 1) * ((i : ℝ) + r') =
            (((↑(i + k₀) : ℝ) + r - 1) * ((↑(i + k₀) : ℝ) + r)) := by
          dsimp [r']; push_cast; ring
        have hden_pos : 0 < ((↑(i + k₀) : ℝ) + r - 1) * ((↑(i + k₀) : ℝ) + r) := by
          have h1 : 0 < (↑(i + k₀) : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) (i + k₀)]
          have h2 : 0 < (↑(i + k₀) : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) (i + k₀)]
          exact mul_pos h1 h2
        have hb0_ge : ‖z₀ - z_star‖ ≤ b 0 := by
          rw [hb0]; exact le_mul_of_one_le_left (norm_nonneg _) hρ_pow_ge1
        have h1 := mul_le_mul_of_nonneg_left hb0_ge (div_nonneg hM₂_pos.le hden_pos.le)
        have h2 : ‖segU F α β C z₀ (i + k₀) - z_star‖ ≤ b i := by
          dsimp [b]; split_ifs with hiz
          · subst hiz
            have hfin0 : ‖segU F α β C z₀ (0 + k₀) - z_star‖ ≤
                ρ_step ^ k₀ * ‖z₀ - z_star‖ := by
              rw [zero_add]; exact le_trans (le_max_right _ _) (hfin.2 k₀)
            exact hfin0
          · exact le_rfl
        rw [hb1, hcast1, hcast2]; linarith
      have hb_m := hE₃_bound b hb_nn hb_rec m
      have hbm : b m = ‖segU F α β C z₀ (m + k₀) - z_star‖ := by
        dsimp [b]; simp [show m ≠ 0 by omega]
      rw [hbm, show b 0 = ρ_step ^ k₀ * ‖z₀ - z_star‖ by simp [b]] at hb_m
      exact hb_m.trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hu_sq : ∀ z₀ z_star : H, z_star ∈ zeroSet (ofFun F) → ∀ k : ℕ,
      ‖segU F α β C z₀ k - z_star‖ ^ 2 ≤ C_u ^ 2 * ‖z₀ - z_star‖ ^ 2 := by
    intro z₀ z_star hz_star k
    calc _ ≤ (C_u * ‖z₀ - z_star‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (h_u_bound z₀ z_star hz_star k) 2
      _ = _ := by ring
  refine ⟨⟨2 * (r - 1) * r * L ^ 2 * β₀ / β_inf + 4 * C_u ^ 2 / β_inf ^ 2, by positivity, ?_⟩,
    ⟨(r - 1) * r * L ^ 2 * β₀ / 2 + C_u ^ 2 / β_inf, by positivity, ?_⟩⟩
  · intro z₀ z_star hz_star k
    have hk1_pos : 0 < (k : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk2_pos : 0 < (k : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden_le : 1 / ((k : ℝ) + r) ^ 2 ≤ 1 / (((k : ℝ) + r - 1) * ((k : ℝ) + r)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have ht1 :
        2 * (r - 1) * r * L ^ 2 * β₀ / (β_inf * ((k : ℝ) + r - 1) * ((k : ℝ) + r)) *
            ‖z₀ - z_star‖ ^ 2 =
          (2 * (r - 1) * r * L ^ 2 * β₀ / β_inf) * ‖z₀ - z_star‖ ^ 2 /
            (((k : ℝ) + r - 1) * ((k : ℝ) + r)) := by
      field_simp [hβ_inf.ne', hk1_pos.ne', hk2_pos.ne']
    have ht2 :
        4 / (β_inf ^ 2 * ((k : ℝ) + r) ^ 2) * ‖segU F α β C z₀ k - z_star‖ ^ 2 ≤
          (4 * C_u ^ 2 / β_inf ^ 2) * ‖z₀ - z_star‖ ^ 2 /
            (((k : ℝ) + r - 1) * ((k : ℝ) + r)) := by
      calc 4 / (β_inf ^ 2 * ((k : ℝ) + r) ^ 2) * ‖segU F α β C z₀ k - z_star‖ ^ 2
          ≤ 4 / (β_inf ^ 2 * ((k : ℝ) + r) ^ 2) * (C_u ^ 2 * ‖z₀ - z_star‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hu_sq z₀ z_star hz_star k) (by positivity)
        _ = (4 * C_u ^ 2 / β_inf ^ 2) * ‖z₀ - z_star‖ ^ 2 * (1 / ((k : ℝ) + r) ^ 2) := by
            field_simp [hβ_inf.ne', hk2_pos.ne']
        _ ≤ (4 * C_u ^ 2 / β_inf ^ 2) * ‖z₀ - z_star‖ ^ 2 *
              (1 / (((k : ℝ) + r - 1) * ((k : ℝ) + r))) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = (4 * C_u ^ 2 / β_inf ^ 2) * ‖z₀ - z_star‖ ^ 2 /
              (((k : ℝ) + r - 1) * ((k : ℝ) + r)) := by ring
    calc ‖F (segZ F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k)‖ ^ 2
        ≤ (2 * (r - 1) * r * L ^ 2 * β₀ / (β_inf * ((k : ℝ) + r - 1) * ((k : ℝ) + r))) *
              ‖z₀ - z_star‖ ^ 2 +
            (4 / (β_inf ^ 2 * ((k : ℝ) + r) ^ 2)) * ‖segU F α β C z₀ k - z_star‖ ^ 2 :=
          hF_sq_bound z₀ z_star hz_star k
      _ ≤ (2 * (r - 1) * r * L ^ 2 * β₀ / β_inf) * ‖z₀ - z_star‖ ^ 2 /
              (((k : ℝ) + r - 1) * ((k : ℝ) + r)) +
            (4 * C_u ^ 2 / β_inf ^ 2) * ‖z₀ - z_star‖ ^ 2 /
              (((k : ℝ) + r - 1) * ((k : ℝ) + r)) := add_le_add ht1.le ht2
      _ = _ := by ring
  · intro z₀ z_star hz_star k
    have hk1_pos : 0 < (k : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk2_pos : 0 < (k : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden_le : 1 / ((k : ℝ) + r) ≤ 1 / ((k : ℝ) + r - 1) :=
      div_le_div_of_nonneg_left zero_le_one hk1_pos (by linarith)
    have ht1 :
        ((r - 1) * r * L ^ 2 * β₀ / 2) / ((k : ℝ) + r - 1) * ‖z₀ - z_star‖ ^ 2 =
          ((r - 1) * r * L ^ 2 * β₀ / 2) * ‖z₀ - z_star‖ ^ 2 / ((k : ℝ) + r - 1) := by ring
    have ht2 :
        (1 / (β_inf * ((k : ℝ) + r))) * ‖segU F α β C z₀ k - z_star‖ ^ 2 ≤
          (C_u ^ 2 / β_inf) * ‖z₀ - z_star‖ ^ 2 / ((k : ℝ) + r - 1) := by
      calc (1 / (β_inf * ((k : ℝ) + r))) * ‖segU F α β C z₀ k - z_star‖ ^ 2
          ≤ (1 / (β_inf * ((k : ℝ) + r))) * (C_u ^ 2 * ‖z₀ - z_star‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hu_sq z₀ z_star hz_star k) (by positivity)
        _ = (C_u ^ 2 / β_inf) * ‖z₀ - z_star‖ ^ 2 * (1 / ((k : ℝ) + r)) := by
            field_simp [hβ_inf.ne', hk2_pos.ne']
        _ ≤ (C_u ^ 2 / β_inf) * ‖z₀ - z_star‖ ^ 2 * (1 / ((k : ℝ) + r - 1)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = (C_u ^ 2 / β_inf) * ‖z₀ - z_star‖ ^ 2 / ((k : ℝ) + r - 1) := by ring
    calc ⟪F (segZ F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k),
            segZ F (fun i ↦ 1 / ((i : ℝ) + r)) β C z₀ k - z_star⟫_ℝ
        ≤ ((r - 1) * r * L ^ 2 * β₀ / 2) / ((k : ℝ) + r - 1) * ‖z₀ - z_star‖ ^ 2 +
            (1 / (β_inf * ((k : ℝ) + r))) * ‖segU F α β C z₀ k - z_star‖ ^ 2 :=
          hgap_raw z₀ z_star hz_star k
      _ ≤ ((r - 1) * r * L ^ 2 * β₀ / 2) * ‖z₀ - z_star‖ ^ 2 / ((k : ℝ) + r - 1) +
            (C_u ^ 2 / β_inf) * ‖z₀ - z_star‖ ^ 2 / ((k : ℝ) + r - 1) := add_le_add ht1.le ht2
      _ = _ := by ring

private lemma infDist_sq_of_forall_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    {S : Set H} (hS : S.Nonempty) {v z₀ : H} {K den : ℝ}
    (hK : 0 < K) (hden : 0 < den)
    (hle : ∀ z_star ∈ S, ‖v‖ ^ 2 ≤ K * ‖z₀ - z_star‖ ^ 2 / den) :
    ‖v‖ ^ 2 ≤ K * (infDist z₀ S) ^ 2 / den := by
  have hc_pos : 0 < K / den := div_pos hK hden
  have hsqrt_pos : 0 < Real.sqrt (K / den) := Real.sqrt_pos.mpr hc_pos
  have hdiv : ∀ z_star ∈ S, ‖v‖ / Real.sqrt (K / den) ≤ dist z₀ z_star := by
    intro z_star hz
    rw [dist_eq_norm, div_le_iff₀ hsqrt_pos]
    have hsq : ‖v‖ ^ 2 ≤ (‖z₀ - z_star‖ * Real.sqrt (K / den)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc_pos.le]
      linarith [hle z_star hz, show K * ‖z₀ - z_star‖ ^ 2 / den =
        ‖z₀ - z_star‖ ^ 2 * (K / den) by ring]
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) hsqrt_pos.le)
  have hmul : ‖v‖ ≤ infDist z₀ S * Real.sqrt (K / den) :=
    (div_le_iff₀ hsqrt_pos).mp ((Metric.le_infDist hS).mpr hdiv)
  have hsq : ‖v‖ ^ 2 ≤ (infDist z₀ S * Real.sqrt (K / den)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmul 2
  rw [mul_pow, Real.sq_sqrt hc_pos.le] at hsq
  linarith [show infDist z₀ S ^ 2 * (K / den) = K * infDist z₀ S ^ 2 / den by ring]

private lemma segVary_and_gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {L r D β₀ : ℝ}
    (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F)
    (hr : 1 < r) (hβ₀ : β₀ ∈ Set.Ioo 0 (1 / L)) (hD_lo : -1 < D)
    (hD_hi : D < r * (r - 1) * (1 - L ^ 2 * β₀ ^ 2) / ((2 * r - 1) * L ^ 2 * β₀ ^ 2) - 1) :
    (∃ K₁ > 0, ∀ (z₀ z_star : H), z_star ∈ zeroSet (ofFun F) → ∀ k : ℕ,
      ‖F (segVaryZ F L r D β₀ z₀ k)‖ ^ 2 ≤
        K₁ * ‖z₀ - z_star‖ ^ 2 / (((k : ℝ) + r - 1) * ((k : ℝ) + r))) ∧
    (∃ K₂ > 0, ∀ (z₀ z_star : H), z_star ∈ zeroSet (ofFun F) → ∀ k : ℕ,
      ⟪F (segVaryZ F L r D β₀ z₀ k), segVaryZ F L r D β₀ z₀ k - z_star⟫_ℝ ≤
        K₂ * ‖z₀ - z_star‖ ^ 2 / ((k : ℝ) + r - 1)) := by
  have hlem1 := segVaryBeta_antitone_pos_limit hr hL hβ₀ hD_lo hD_hi
  rcases hlem1.2.2 with ⟨β_inf, hβ_inf_pos, hβ_inf_le, _⟩
  have hLβ₀_lt : L * β₀ < 1 := (lt_div_iff₀' hL).mp hβ₀.2
  have hc₀_pos : 0 < 1 - L ^ 2 * β₀ ^ 2 := by
    nlinarith [mul_pos hL hβ₀.1, show L ^ 2 * β₀ ^ 2 = (L * β₀) ^ 2 by ring]
  have hβ₀_pos : 0 < β₀ := hβ₀.1
  set C_bnd : ℝ := max 1 |D| * L ^ 2 * β₀ ^ 3 / (2 * (1 - L ^ 2 * β₀ ^ 2))
  have hC_pos : 0 < C_bnd := by
    have hm : 0 < max (1 : ℝ) |D| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hβ_hi : ∀ k, segVaryBeta L r D β₀ k ≤ β₀ := fun k ↦ by
    simpa [segVaryBeta_zero] using hlem1.1 (Nat.zero_le k)
  have hC_le : ∀ k, |segVaryC L r D β₀ k| ≤ C_bnd / ((k : ℝ) + r - 1) := by
    intro k
    rw [segVaryC_def, abs_mul, abs_div]
    have hbk := hlem1.2.1 k
    have hbk_nn : 0 ≤ segVaryBeta L r D β₀ k := hbk.1.le
    have hsq : (segVaryBeta L r D β₀ k) ^ 2 ≤ β₀ ^ 2 := pow_le_pow_left₀ hbk_nn (hβ_hi k) 2
    have hden_pos : 0 < 1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2 := by nlinarith [sq_nonneg L]
    have hk1_pos : 0 < (k : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg L) (pow_nonneg hbk_nn 3)),
      abs_of_pos (mul_pos (mul_pos two_pos hk1_pos) hden_pos)]
    have hrat :
        L ^ 2 * (segVaryBeta L r D β₀ k) ^ 3 / (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2) ≤
          L ^ 2 * β₀ ^ 3 / (1 - L ^ 2 * β₀ ^ 2) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbk_nn (hβ_hi k) 3) (sq_nonneg L))
        hc₀_pos (by nlinarith [sq_nonneg L])
    rw [show |D| * (L ^ 2 * (segVaryBeta L r D β₀ k) ^ 3 /
          (2 * ((k : ℝ) + r - 1) * (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2))) =
          |D| * (L ^ 2 * (segVaryBeta L r D β₀ k) ^ 3 /
            (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2)) / (2 * ((k : ℝ) + r - 1)) by
          field_simp [hk1_pos.ne', hden_pos.ne'],
      show C_bnd / ((k : ℝ) + r - 1) =
        (max 1 |D| * (L ^ 2 * β₀ ^ 3 / (1 - L ^ 2 * β₀ ^ 2))) / (2 * ((k : ℝ) + r - 1)) by
          dsimp [C_bnd]; field_simp [hk1_pos.ne', hc₀_pos.ne']]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (le_max_right _ _) hrat (by positivity) (by positivity)) (by positivity)
  have hβ_rel : ∀ k,
      segVaryBeta L r D β₀ (k + 1) + 2 * segVaryC L r D β₀ k * (1 / (((k + 1 : ℕ) : ℝ) + r)) =
        segVaryBeta L r D β₀ k * (1 / (((k + 1 : ℕ) : ℝ) + r)) *
          (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2 - (1 / ((k : ℝ) + r)) ^ 2) /
          ((1 / ((k : ℝ) + r)) * (1 - 1 / ((k : ℝ) + r)) *
            (1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2)) := by
    intro k
    rw [segVaryBeta_succ, segVaryC_def]; push_cast
    have hbk := hlem1.2.1 k
    have hsq : (segVaryBeta L r D β₀ k) ^ 2 ≤ β₀ ^ 2 := pow_le_pow_left₀ hbk.1.le (hβ_hi k) 2
    have hden_ne : 1 - L ^ 2 * (segVaryBeta L r D β₀ k) ^ 2 ≠ 0 := by nlinarith [sq_nonneg L]
    have hden_ne' : 1 - (segVaryBeta L r D β₀ k) ^ 2 * L ^ 2 ≠ 0 := by
      simpa [mul_comm] using hden_ne
    have hkr1 : (k : ℝ) + r - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkr2 : (k : ℝ) + r ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkr3 : (k : ℝ) + 1 + r ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq_ne : ((k : ℝ) + r) ^ 2 - 1 ≠ 0 := by
      rw [show ((k : ℝ) + r) ^ 2 - 1 = ((k : ℝ) + r - 1) * ((k : ℝ) + 1 + r) by ring]
      exact mul_ne_zero hkr1 hkr3
    have h1α_ne : 1 - 1 / ((k : ℝ) + r) ≠ 0 := by
      rw [show 1 - 1 / ((k : ℝ) + r) = ((k : ℝ) + r - 1) / ((k : ℝ) + r) by field_simp [hkr2]]
      exact div_ne_zero hkr1 hkr2
    field_simp [hden_ne, hden_ne', hkr1, hkr2, hkr3, hsq_ne, h1α_ne]; ring
  simpa [segVaryZ_def] using
    seg_rate_and_gap_of_params hL hF_lip hF_mono hr hβ_inf_pos hC_pos
      hlem1.2.1 hβ_inf_le (segVaryBeta_zero L r D β₀) hC_le hβ_rel

/-- Appendix A Theorem squared-residual rate (`Manuscript.tex:1277-1315`): for `al:segvary`
with `1 < r`, `β₀ ∈ (0, 1 / L)`, and `-1 < D < r(r - 1)(1 - L^2 β₀^2) / ((2r - 1) L^2 β₀^2) - 1`,
the squared gradient norm `‖F (z_k)‖^2` decays at rate
`O(infDist(z₀, zero(F))^2 / ((k + r - 1)(k + r)))`, uniformly in `z₀` and `k`. -/
theorem segVary_rate_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {L r D β₀ : ℝ}
    (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F)
    (hzero : (zeroSet (ofFun F)).Nonempty)
    (hr : 1 < r)
    (hβ₀ : β₀ ∈ Set.Ioo 0 (1 / L))
    (hD_lo : -1 < D)
    (hD_hi : D < r * (r - 1) * (1 - L ^ 2 * β₀ ^ 2) / ((2 * r - 1) * L ^ 2 * β₀ ^ 2) - 1) :
    ∃ K₁ > 0, ∀ (z₀ : H) (k : ℕ),
      ‖F (segVaryZ F L r D β₀ z₀ k)‖ ^ 2 ≤
        K₁ * (infDist z₀ (zeroSet (ofFun F))) ^ 2 / (((k : ℝ) + r - 1) * ((k : ℝ) + r)) := by
  obtain ⟨⟨K₁, hK₁_pos, hK₁⟩, _⟩ := segVary_and_gap hL hF_lip hF_mono hr hβ₀ hD_lo hD_hi
  have hden_pos : ∀ k : ℕ, 0 < ((k : ℝ) + r - 1) * ((k : ℝ) + r) := fun k ↦
    mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine ⟨K₁, hK₁_pos, fun z₀ k ↦ infDist_sq_of_forall_norm_sq_le hzero hK₁_pos (hden_pos k)
    fun z_star hz ↦ hK₁ z₀ z_star hz k⟩

/-- Appendix A Theorem gap rate (`Manuscript.tex:1277-1315`): under the hypotheses of
`segVary_rate_sq`, `⟪F (z_k), z_k - z_star⟫_ℝ ≤ K₂ * ‖z₀ - z_star‖^2 / (k + r - 1)` for all
`z_star ∈ zeroSet (ofFun F)`, `z₀ : H`, and `k : ℕ`. -/
theorem segVary_gap_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {L r D β₀ : ℝ}
    (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F)
    (hr : 1 < r)
    (hβ₀ : β₀ ∈ Set.Ioo 0 (1 / L))
    (hD_lo : -1 < D)
    (hD_hi : D < r * (r - 1) * (1 - L ^ 2 * β₀ ^ 2) / ((2 * r - 1) * L ^ 2 * β₀ ^ 2) - 1) :
    ∃ K₂ > 0, ∀ (z₀ : H), ∀ z_star ∈ zeroSet (ofFun F), ∀ (k : ℕ),
      ⟪F (segVaryZ F L r D β₀ z₀ k), segVaryZ F L r D β₀ z₀ k - z_star⟫_ℝ ≤
        K₂ * ‖z₀ - z_star‖ ^ 2 / ((k : ℝ) + r - 1) :=
  (segVary_and_gap hL hF_lip hF_mono hr hβ₀ hD_lo hD_hi).2

private lemma segConst_and_gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {L r β : ℝ}
    (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F)
    (hr : 1 < r) (hβ : β ∈ Set.Ioo 0 (1 / L)) :
    (∃ K₁ > 0, ∀ (z₀ : H) (z_star : H), z_star ∈ zeroSet (ofFun F) → ∀ k : ℕ,
      ‖F (segConstZ F L r β z₀ k)‖ ^ 2 ≤
        K₁ * ‖z₀ - z_star‖ ^ 2 / (((k : ℝ) + r - 1) * ((k : ℝ) + r))) ∧
    (∃ K₂ > 0, ∀ (z₀ : H) (z_star : H), z_star ∈ zeroSet (ofFun F) → ∀ k : ℕ,
      ⟪F (segConstZ F L r β z₀ k), segConstZ F L r β z₀ k - z_star⟫_ℝ ≤
        K₂ * ‖z₀ - z_star‖ ^ 2 / ((k : ℝ) + r - 1)) := by
  have hβ_pos : 0 < β := hβ.1
  have hLβ_lt : L * β < 1 := (lt_div_iff₀' hL).mp hβ.2
  have hc_pos : 0 < 1 - L ^ 2 * β ^ 2 := by
    nlinarith [mul_pos hL hβ_pos, show L ^ 2 * β ^ 2 = (L * β) ^ 2 by ring]
  set C_bnd : ℝ := L ^ 2 * β ^ 3 / (2 * (1 - L ^ 2 * β ^ 2))
  have hC_pos : 0 < C_bnd := by positivity
  have hC_le : ∀ k, |segConstC L r β k| ≤ C_bnd / ((k : ℝ) + r - 1) := by
    intro k
    rw [segConstC_def, abs_neg]
    have hk1_pos : 0 < (k : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [abs_of_nonneg (by positivity)]
    exact (show L ^ 2 * β ^ 3 / (2 * ((k : ℝ) + r - 1) * (1 - L ^ 2 * β ^ 2)) =
      C_bnd / ((k : ℝ) + r - 1) by dsimp [C_bnd]; field_simp [hk1_pos.ne', hc_pos.ne']).le
  have hβ_rel : ∀ k,
      β + 2 * segConstC L r β k * (1 / (((k + 1 : ℕ) : ℝ) + r)) =
        β * (1 / (((k + 1 : ℕ) : ℝ) + r)) *
          (1 - L ^ 2 * β ^ 2 - (1 / ((k : ℝ) + r)) ^ 2) /
          ((1 / ((k : ℝ) + r)) * (1 - 1 / ((k : ℝ) + r)) * (1 - L ^ 2 * β ^ 2)) := by
    intro k
    rw [segConstC_def]; push_cast
    have hkr1 : (k : ℝ) + r - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkr2 : (k : ℝ) + r ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkr3 : (k : ℝ) + 1 + r ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hc_ne : 1 - L ^ 2 * β ^ 2 ≠ 0 := hc_pos.ne'
    have hc_ne' : 1 - β ^ 2 * L ^ 2 ≠ 0 := by simpa [mul_comm] using hc_ne
    have h1α_ne : 1 - 1 / ((k : ℝ) + r) ≠ 0 := by
      rw [show 1 - 1 / ((k : ℝ) + r) = ((k : ℝ) + r - 1) / ((k : ℝ) + r) by field_simp [hkr2]]
      exact div_ne_zero hkr1 hkr2
    field_simp [hkr1, hkr2, hkr3, hc_ne, hc_ne', h1α_ne]; ring
  simpa [segConstZ_def] using
    seg_rate_and_gap_of_params hL hF_lip hF_mono hr hβ_pos hC_pos
      (fun _ ↦ hβ) (fun _ ↦ le_rfl) rfl hC_le hβ_rel

/-- Constant step-size SEG squared-residual rate (`coro:segconstant`, `Manuscript.tex:1341-1347`):
for `al:segconstant` with `1 < r` and `β ∈ (0, 1 / L)`, `‖F (z_k)‖^2` decays at rate
`O(infDist(z₀, zero(F))^2 / ((k + r - 1)(k + r)))`. -/
theorem segConst_rate_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {L r β : ℝ}
    (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F)
    (hzero : (zeroSet (ofFun F)).Nonempty)
    (hr : 1 < r)
    (hβ : β ∈ Set.Ioo 0 (1 / L)) :
    ∃ K₁ > 0, ∀ (z₀ : H) (k : ℕ),
      ‖F (segConstZ F L r β z₀ k)‖ ^ 2 ≤
        K₁ * (infDist z₀ (zeroSet (ofFun F))) ^ 2 / (((k : ℝ) + r - 1) * ((k : ℝ) + r)) := by
  obtain ⟨⟨K₁, hK₁_pos, hK₁⟩, _⟩ := segConst_and_gap hL hF_lip hF_mono hr hβ
  have hden_pos : ∀ k : ℕ, 0 < ((k : ℝ) + r - 1) * ((k : ℝ) + r) := fun k ↦
    mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine ⟨K₁, hK₁_pos, fun z₀ k ↦ infDist_sq_of_forall_norm_sq_le hzero hK₁_pos (hden_pos k)
    fun z_star hz ↦ hK₁ z₀ z_star hz k⟩

/-- Constant step-size SEG gap rate (`coro:segconstant`, `Manuscript.tex:1341-1347`):
for `al:segconstant` with `1 < r` and `β ∈ (0, 1 / L)`,
`⟪F (z_k), z_k - z_star⟫_ℝ ≤ K₂ * ‖z₀ - z_star‖^2 / (k + r - 1)` for all
`z_star ∈ zeroSet (ofFun F)`. -/
theorem segConst_gap_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {L r β : ℝ}
    (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_mono : IsMonotoneOperator F)
    (hr : 1 < r)
    (hβ : β ∈ Set.Ioo 0 (1 / L)) :
    ∃ K₂ > 0, ∀ (z₀ : H), ∀ z_star ∈ zeroSet (ofFun F), ∀ (k : ℕ),
      ⟪F (segConstZ F L r β z₀ k), segConstZ F L r β z₀ k - z_star⟫_ℝ ≤
        K₂ * ‖z₀ - z_star‖ ^ 2 / ((k : ℝ) + r - 1) :=
  (segConst_and_gap hL hF_lip hF_mono hr hβ).2

end ConvergenceRates

/-! ## Swapped-Weight Errata Counterexamples (`Manuscript.tex:1198,1331`) -/

section SwappedWeightsCounterexample

private lemma seg_swapped_id_ge_quarter {β C : ℕ → ℝ}
    (hβ_hi : ∀ k, β k ≤ 1 / 2) (hC_nonpos : ∀ k, C k ≤ 0) :
    ∀ k : ℕ,
      (1 / 4 : ℝ) ≤
          segZ (id : ℝ → ℝ) (fun i ↦ ((i : ℝ) + 2 - 1) / ((i : ℝ) + 2)) β C 1 k ∧
        (1 : ℝ) ≤
          segU (id : ℝ → ℝ) (fun i ↦ ((i : ℝ) + 2 - 1) / ((i : ℝ) + 2)) β C 1 k := by
  let α : ℕ → ℝ := fun i ↦ ((i : ℝ) + 2 - 1) / ((i : ℝ) + 2)
  intro k
  induction k with
  | zero => rw [segZ_zero, segU_zero]; norm_num
  | succ k ih =>
    have hzt : segZTilde (id : ℝ → ℝ) α β C 1 k =
        (1 / ((k : ℝ) + 2)) * segZ id α β C 1 k +
          (((k : ℝ) + 1) / ((k : ℝ) + 2)) * segU id α β C 1 k := by
      rw [segZTilde_def]
      change (1 - ((k : ℝ) + 2 - 1) / ((k : ℝ) + 2)) * segZ id α β C 1 k +
          (((k : ℝ) + 2 - 1) / ((k : ℝ) + 2)) * segU id α β C 1 k = _
      have hne : (k : ℝ) + 2 ≠ 0 := by positivity
      rw [show 1 - ((k : ℝ) + 2 - 1) / ((k : ℝ) + 2) = 1 / ((k : ℝ) + 2) by field_simp; ring,
        show ((k : ℝ) + 2 - 1) / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) by ring]
    have hz1 : segZ (id : ℝ → ℝ) α β C 1 (k + 1) =
        (1 - β k) * segZTilde id α β C 1 k + (β k) ^ 2 * segZ id α β C 1 k := by
      rw [segZ_succ, segZHalf_def]; simp only [id_eq, smul_eq_mul]; ring
    have hα_ge : (1 / 2 : ℝ) ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hzt_ge : (1 / 2 : ℝ) ≤ segZTilde (id : ℝ → ℝ) α β C 1 k := by
      rw [hzt]
      have ht1 : 0 ≤ (1 / ((k : ℝ) + 2)) * segZ (id : ℝ → ℝ) α β C 1 k :=
        mul_nonneg (by positivity) (by linarith [ih.1])
      have ht2 : (1 / 2 : ℝ) * 1 ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * segU id α β C 1 k :=
        mul_le_mul hα_ge ih.2 zero_le_one (by linarith)
      linarith
    have hz1_ge : (1 / 4 : ℝ) ≤ segZ (id : ℝ → ℝ) α β C 1 (k + 1) := by
      rw [hz1]
      have ht1 := mul_le_mul (show 1 / 2 ≤ 1 - β k by linarith [hβ_hi k])
        hzt_ge (by norm_num) (by linarith [hβ_hi k])
      have ht2 : 0 ≤ (β k) ^ 2 * segZ (id : ℝ → ℝ) α β C 1 k :=
        mul_nonneg (sq_nonneg _) (by linarith [ih.1])
      linarith
    have hu1_ge : (1 : ℝ) ≤ segU (id : ℝ → ℝ) α β C 1 (k + 1) := by
      rw [segU_succ]; simp only [id_eq, smul_eq_mul]
      have hnon : C k * segZ (id : ℝ → ℝ) α β C 1 (k + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hC_nonpos k) (by linarith)
      linarith [ih.2]
    exact ⟨hz1_ge, hu1_ge⟩

private lemma not_inv_sq_rate_of_ge_quarter {z : ℕ → ℝ} (hz : ∀ k : ℕ, (1 / 4 : ℝ) ≤ z k) :
    ¬ ∃ K : ℝ, ∀ k : ℕ,
      ‖(id : ℝ → ℝ) (z k)‖ ^ 2 ≤
        K * (infDist (1 : ℝ) (zeroSet (ofFun (id : ℝ → ℝ)))) ^ 2 /
          (((k : ℝ) + 2 - 1) * ((k : ℝ) + 2)) := by
  rintro ⟨K, hK⟩
  have hzero_set : zeroSet (ofFun (id : ℝ → ℝ)) = {(0 : ℝ)} := by
    rw [zeroSet_ofFun]; ext x; simp only [Set.mem_ofPred_eq, id_eq, Set.mem_singleton_iff]
  have hinf : infDist (1 : ℝ) (zeroSet (ofFun (id : ℝ → ℝ))) = 1 := by
    rw [hzero_set, infDist_singleton, Real.dist_eq]; norm_num
  let k : ℕ := Nat.ceil (16 * |K| + 1)
  have hk_gt : 16 * |K| < (k : ℝ) := lt_of_lt_of_le (by linarith [abs_nonneg K]) (Nat.le_ceil _)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 2 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hden : 0 < ((k : ℝ) + 2 - 1) * ((k : ℝ) + 2) := mul_pos hk1_pos (by positivity)
  have hbound := hK k
  rw [hinf, one_pow, mul_one] at hbound
  have hnorm : (1 / 16 : ℝ) ≤ ‖(id : ℝ → ℝ) (z k)‖ ^ 2 := by
    have h1 : (1 / 4 : ℝ) ≤ ‖z k‖ := (hz k).trans (le_abs_self _)
    simpa using (by nlinarith : (1 / 16 : ℝ) ≤ ‖z k‖ ^ 2)
  have hmul : ((k : ℝ) + 2 - 1) * ((k : ℝ) + 2) * (1 / 16 : ℝ) ≤ K := by
    have h1 := mul_le_mul_of_nonneg_left (hnorm.trans hbound) hden.le
    rw [show ((k : ℝ) + 2 - 1) * ((k : ℝ) + 2) *
        (K / (((k : ℝ) + 2 - 1) * ((k : ℝ) + 2))) = K by field_simp [hden.ne']] at h1
    exact h1
  have hk_sq : (k : ℝ) < ((k : ℝ) + 2 - 1) * ((k : ℝ) + 2) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  linarith [le_abs_self K]

/-- Errata counterexample (`Manuscript.tex:1331`): using the literal swapped weights
`\tilde{z}_{k+1} = (1 / (k + r)) z_k + ((k + r - 1) / (k + r)) u_k` in `al:segconstant` on
`H = ℝ`, `F = id`, `L = 1`, `r = 2`, `β = 1 / 2`, `z₀ = 1` keeps `z_k ≥ 1 / 4` for all `k`
and therefore fails the `O(1 / ((k + r - 1)(k + r)))` squared-residual rate. -/
theorem segConstant_swapped_alpha_counterexample :
    (∀ k : ℕ, (1 / 4 : ℝ) ≤
      segZ (id : ℝ → ℝ) (fun i ↦ ((i : ℝ) + 2 - 1) / ((i : ℝ) + 2))
        (fun _ ↦ 1 / 2) (segConstC 1 2 (1 / 2)) 1 k) ∧
    ¬ ∃ K : ℝ, ∀ k : ℕ,
      ‖(id : ℝ → ℝ) (segZ id (fun i ↦ ((i : ℝ) + 2 - 1) / ((i : ℝ) + 2))
        (fun _ ↦ 1 / 2) (segConstC 1 2 (1 / 2)) 1 k)‖ ^ 2 ≤
        K * (infDist (1 : ℝ) (zeroSet (ofFun (id : ℝ → ℝ)))) ^ 2 /
          (((k : ℝ) + 2 - 1) * ((k : ℝ) + 2)) := by
  have hC : ∀ k : ℕ, segConstC 1 2 (1 / 2) k ≤ 0 := fun k ↦ by
    rw [segConstC_def]
    have hk : (0 : ℝ) < (k : ℝ) + 2 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [show 0 ≤ (1 : ℝ) ^ 2 * (1 / 2) ^ 3 /
      (2 * ((k : ℝ) + 2 - 1) * (1 - 1 ^ 2 * (1 / 2) ^ 2)) by positivity]
  have hge := fun k ↦ (seg_swapped_id_ge_quarter (fun _ ↦ le_rfl) hC k).1
  exact ⟨hge, not_inv_sq_rate_of_ge_quarter hge⟩

/-- Errata counterexample (`Manuscript.tex:1198`): using the literal swapped weights
`\tilde{z}_{k+1} = (1 / (k + r)) z_k + ((k + r - 1) / (k + r)) u_k` in `al:segvary` on
`H = ℝ`, `F = id`, `L = 1`, `r = 2`, `D = 0`, `β₀ = 1 / 2`, `z₀ = 1` keeps `z_k ≥ 1 / 4` for
all `k` and fails the `O(1 / ((k + r - 1)(k + r)))` squared-residual rate. -/
theorem segVary_swapped_alpha_counterexample :
    (∀ k : ℕ, (1 / 4 : ℝ) ≤
      segZ (id : ℝ → ℝ) (fun i ↦ ((i : ℝ) + 2 - 1) / ((i : ℝ) + 2))
        (segVaryBeta 1 2 0 (1 / 2)) (segVaryC 1 2 0 (1 / 2)) 1 k) ∧
    ¬ ∃ K : ℝ, ∀ k : ℕ,
      ‖(id : ℝ → ℝ) (segZ id (fun i ↦ ((i : ℝ) + 2 - 1) / ((i : ℝ) + 2))
        (segVaryBeta 1 2 0 (1 / 2)) (segVaryC 1 2 0 (1 / 2)) 1 k)‖ ^ 2 ≤
        K * (infDist (1 : ℝ) (zeroSet (ofFun (id : ℝ → ℝ)))) ^ 2 /
          (((k : ℝ) + 2 - 1) * ((k : ℝ) + 2)) := by
  have hlem1 := segVaryBeta_antitone_pos_limit (L := 1) (r := 2) (D := 0) (β₀ := 1 / 2)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hβ_hi : ∀ k, segVaryBeta 1 2 0 (1 / 2) k ≤ 1 / 2 := fun k ↦ by
    simpa [segVaryBeta_zero] using hlem1.1 (Nat.zero_le k)
  have hC : ∀ k, segVaryC 1 2 0 (1 / 2) k ≤ 0 := fun k ↦ by rw [segVaryC_def]; norm_num
  have hge := fun k ↦ (seg_swapped_id_ge_quarter hβ_hi hC k).1
  exact ⟨hge, not_inv_sq_rate_of_ge_quarter hge⟩

end SwappedWeightsCounterexample

/-! ## Concrete 2D Non-Degenerate Witness -/

section PlanarSpiralWitness

/-- Non-degenerate 2D witness (`planarSpiralOp 0 1` on `EuclideanSpace ℝ (Fin 2)` with `L = 1`,
`r = 2`, `β₀ = 1 / 2`, negative `D = -1 / 2`, and `z₀ = (1, 0)`): verifies joint satisfiability
of `IsMonotoneOperator`, `1`-Lipschitz continuity, nonempty `zeroSet` containing `0` with
`z₀ ∉ zeroSet`, and concrete `segVary` (`D < 0`) and `segConst` `O(1/k^2)` / `O(1/k)` rates. -/
theorem seg_planarSpiralOp_witness :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := planarSpiralOp 0 1
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsMonotoneOperator F ∧
    (∀ x y, ‖F x - F y‖ ≤ 1 * ‖x - y‖) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (ofFun F) ∧
    z₀ ∉ zeroSet (ofFun F) ∧
    (∃ K₁ > 0, ∀ k : ℕ,
      ‖F (segVaryZ F 1 2 (-1 / 2) (1 / 2) z₀ k)‖ ^ 2 ≤
        K₁ * (infDist z₀ (zeroSet (ofFun F))) ^ 2 / (((k : ℝ) + 2 - 1) * ((k : ℝ) + 2))) ∧
    (∃ K₂ > 0, ∀ k : ℕ,
      ⟪F (segVaryZ F 1 2 (-1 / 2) (1 / 2) z₀ k),
        segVaryZ F 1 2 (-1 / 2) (1 / 2) z₀ k - 0⟫_ℝ ≤
        K₂ * ‖z₀ - 0‖ ^ 2 / ((k : ℝ) + 2 - 1)) ∧
    (∃ K₁ > 0, ∀ k : ℕ,
      ‖F (segConstZ F 1 2 (1 / 2) z₀ k)‖ ^ 2 ≤
        K₁ * (infDist z₀ (zeroSet (ofFun F))) ^ 2 / (((k : ℝ) + 2 - 1) * ((k : ℝ) + 2))) ∧
    (∃ K₂ > 0, ∀ k : ℕ,
      ⟪F (segConstZ F 1 2 (1 / 2) z₀ k), segConstZ F 1 2 (1 / 2) z₀ k - 0⟫_ℝ ≤
        K₂ * ‖z₀ - 0‖ ^ 2 / ((k : ℝ) + 2 - 1)) := by
  intro F z₀
  have hF_mono : IsMonotoneOperator F := by
    rw [isMonotoneOperator_iff]; intro x y; dsimp [F]
    rw [← planarSpiralOp_sub, inner_planarSpiralOp_self]; norm_num
  have hF_lip : ∀ x y, ‖F x - F y‖ ≤ 1 * ‖x - y‖ := by
    intro x y; dsimp [F]; rw [← planarSpiralOp_sub]
    have hsq : ‖planarSpiralOp 0 1 (x - y)‖ ^ 2 = (1 * ‖x - y‖) ^ 2 := by
      rw [norm_sq_planarSpiralOp]; ring
    exact le_of_sq_le_sq hsq.le (by positivity)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (ofFun F) := by
    rw [mem_zeroSet_iff, mem_ofFun_iff]; exact (planarSpiralOp_zero 0 1).symm
  have hz₀_nmem : z₀ ∉ zeroSet (ofFun F) := by
    rw [mem_zeroSet_iff, mem_ofFun_iff]; intro h
    have h1 : (F z₀) 1 = 0 := by rw [← h]; rfl
    dsimp [F] at h1; norm_num [z₀] at h1
  have hzero : (zeroSet (ofFun F)).Nonempty := ⟨0, h0_mem⟩
  obtain ⟨K₁v, hK₁v_pos, hK₁v⟩ := segVary_rate_sq (L := 1) (r := 2) (D := -1 / 2) (β₀ := 1 / 2)
    (by norm_num) hF_lip hF_mono hzero (by norm_num) ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  obtain ⟨K₂v, hK₂v_pos, hK₂v⟩ := segVary_gap_le (L := 1) (r := 2) (D := -1 / 2) (β₀ := 1 / 2)
    (by norm_num) hF_lip hF_mono (by norm_num) ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  obtain ⟨K₁c, hK₁c_pos, hK₁c⟩ := segConst_rate_sq (L := 1) (r := 2) (β := 1 / 2)
    (by norm_num) hF_lip hF_mono hzero (by norm_num) ⟨by norm_num, by norm_num⟩
  obtain ⟨K₂c, hK₂c_pos, hK₂c⟩ := segConst_gap_le (L := 1) (r := 2) (β := 1 / 2)
    (by norm_num) hF_lip hF_mono (by norm_num) ⟨by norm_num, by norm_num⟩
  exact ⟨hF_mono, hF_lip, h0_mem, hz₀_nmem,
    ⟨K₁v, hK₁v_pos, hK₁v z₀⟩, ⟨K₂v, hK₂v_pos, fun k ↦ hK₂v z₀ 0 h0_mem k⟩,
    ⟨K₁c, hK₁c_pos, hK₁c z₀⟩, ⟨K₂c, hK₂c_pos, fun k ↦ hK₂c z₀ 0 h0_mem k⟩⟩

end PlanarSpiralWitness

end Papers.arxiv_2406_10793

end
