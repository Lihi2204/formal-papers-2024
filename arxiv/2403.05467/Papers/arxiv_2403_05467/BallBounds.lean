/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moslem Zamani, François Glineur, Julien M.
   Hendrickx, "On the Set of Possible Minimizers of a Sum of Convex Functions",
   arXiv:2403.05467, https://arxiv.org/abs/2403.05467. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05467.ManySmooth

/-!
# Section 5: Tight Norm Bounds When Summand Minimizers Lie in a Ball

Formalization under standard Lean axioms of Section 5 (Theorem 5.1 and Theorem 5.2) of Zamani,
Glineur, and Hendrickx, "On the Set of Possible Minimizers of a Sum of Convex Functions"
(`arXiv:2403.05467`), together with tight 2D Euclidean realizations and a 1D counterexample to
the misprinted `+2⟪xStar - x_i^\star, xStar⟫` sign in Eq. (14) of Theorem 5.1, Eqs. (16)–(17) of
Theorem 5.2, and the corresponding sum-of-squares identities.

## Main declarations

- `Papers.arxiv_2403_05467.thm_5_1_ball_bound_smooth`,
  `Papers.arxiv_2403_05467.thm_5_1_ball_bound_smooth_fin`: tight bound
  `‖xStar - xBar‖ ≤ (1 / 2) * (√(L / μ) + 1 / √(L / μ))` when all summands lie in
  `IsSmoothStronglyConvexMin μ ↑L` (`0 < μ < L`) with minimizers in `closedBall xBar 1`.
- `Papers.arxiv_2403_05467.thm_5_1_tight_euclidean2`: exact attainment of the bound in Theorem
  5.1 on `EuclideanSpace ℝ (Fin 2)` for every `0 < μ < L` and `xBar`.
- `Papers.arxiv_2403_05467.thm_5_2_ball_bound_one_nonsmooth`,
  `Papers.arxiv_2403_05467.thm_5_2_ball_bound_one_nonsmooth_fin`: tight bound
  `‖xStar - xBar‖ ≤ √(L / μ + 1)` when one summand is arbitrary closed proper convex (`0, ⊤`).
- `Papers.arxiv_2403_05467.thm_5_2_tight_euclidean2`: exact attainment of the bound in Theorem
  5.2 on `EuclideanSpace ℝ (Fin 2)` for every `0 < μ < L` and `xBar`.
- `Papers.arxiv_2403_05467.erratum_ball_bound_sign_counterexample`: 1D counterexample to the
  misprinted `+2⟪xStar - x_i^\star, xStar⟫` sign in Eq. (14), Eqs. (16)–(17), and the two
  sum-of-squares identities in Section 5.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.05467`), Section 5 (Theorem 5.1 and Theorem 5.2, lines
686–754). See `README.md` (`## Formalization Notes`) for details on the Section 5 proof sign
corrections.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators NNReal InnerProductSpace RealInnerProductSpace
open PaperLib.Optimization

namespace Papers.arxiv_2403_05467

section Helpers

private lemma sq_sum_le_card_mul_sum_sq_real
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, a i ^ 2) - 2 * (∑ i ∈ s, a i) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma norm_sub_ball_expand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x x_i xBar : H} (hx : ‖x_i - xBar‖ ≤ 1) :
    ‖x - x_i‖ ^ 2 + ‖x - xBar‖ ^ 2 - 2 * ⟪x - x_i, x - xBar⟫_ℝ - 1 ≤ 0 := by
  have hdiff : x_i - xBar = (x - xBar) - (x - x_i) := by abel
  have hsq : ‖x_i - xBar‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (x_i - xBar)]
  rw [hdiff, norm_sub_sq_real, real_inner_comm] at hsq
  linarith

end Helpers

/-! ### Section 5: Ball Bounds on Minimizers -/

section BallBounds

/-- **Theorem 5.1 (`Theorem \ref{Theo.2}`)**: if all summands `f i` (`i ∈ s`, `s.Nonempty`) belong
to `IsSmoothStronglyConvexMin μ ↑L (xStar_i i)` with `0 < μ < L` and `‖xStar_i i - xBar‖ ≤ 1`,
then any global minimizer `xStar` of `∑ i ∈ s, f i` satisfies
`‖xStar - xBar‖ ≤ (1 / 2) * (√(L / μ) + 1 / √(L / μ))`. -/
theorem thm_5_1_ball_bound_smooth
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {s : Finset ι} (hs : s.Nonempty) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    {xStar_i : ι → H} {xBar xStar : H} (hxBall : ∀ i ∈ s, ‖xStar_i i - xBar‖ ≤ 1)
    {f : ι → H → EReal}
    (hf : ∀ i ∈ s, IsSmoothStronglyConvexMin μ (L : WithTop ℝ) (xStar_i i) (f i))
    (hmin : IsMinOn (fun x ↦ ∑ i ∈ s, f i x) Set.univ xStar) :
    ‖xStar - xBar‖ ≤ (1 / 2 : ℝ) * (Real.sqrt (L / μ) + 1 / Real.sqrt (L / μ)) := by
  let κ : ℝ := L / μ
  have hκ_gt : 1 < κ := (one_lt_div hμ).mpr hμL
  have hκ_pos : 0 < κ := by linarith
  have hm_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  let m : ℝ := (s.card : ℝ)
  let v : ι → H := fun i ↦ xStar - xStar_i i
  let S : H := ∑ i ∈ s, v i
  let Y : H := xStar - xBar
  have hth1 := (thm_4_1_many_smooth (s := s) (fun _ _ ↦ hμ.le) (fun _ _ ↦ hμL) xStar_i xStar).mp
    ⟨f, hf, hmin⟩
  have hL_add : L + μ = μ * (κ + 1) := by dsimp only [κ]; field_simp [hμ.ne']
  have hL_sub : L - μ = μ * (κ - 1) := by dsimp only [κ]; field_simp [hμ.ne']
  have hscale : (κ + 1) * ‖S‖ ≤ (κ - 1) * ∑ i ∈ s, ‖v i‖ := by
    have hlhs : ‖∑ i ∈ s, (L + μ) • v i‖ = μ * ((κ + 1) * ‖S‖) := by
      rw [← Finset.smul_sum, norm_smul,
        Real.norm_of_nonneg (add_nonneg (lt_trans hμ hμL).le hμ.le), hL_add, mul_assoc]
    have hrhs : ∑ i ∈ s, (L - μ) * ‖v i‖ = μ * ((κ - 1) * ∑ i ∈ s, ‖v i‖) := by
      rw [← Finset.mul_sum, hL_sub, mul_assoc]
    rw [hlhs, hrhs] at hth1
    exact le_of_mul_le_mul_left hth1 hμ
  have hsq : ((κ + 1) * ‖S‖) ^ 2 ≤ ((κ - 1) * ∑ i ∈ s, ‖v i‖) ^ 2 := by
    have h1 : 0 ≤ (κ + 1) * ‖S‖ := by positivity
    have h2 : 0 ≤ (κ - 1) * ∑ i ∈ s, ‖v i‖ :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    exact (sq_le_sq₀ h1 h2).mpr hscale
  have hcs : (∑ i ∈ s, ‖v i‖) ^ 2 ≤ m * ∑ i ∈ s, ‖v i‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq_real s (fun i ↦ ‖v i‖)
  have hT21 : (κ + 1) ^ 2 * ‖S‖ ^ 2 - m * (κ - 1) ^ 2 * ∑ i ∈ s, ‖v i‖ ^ 2 ≤ 0 := by
    have hmul_cs : (κ - 1) ^ 2 * (∑ i ∈ s, ‖v i‖) ^ 2 ≤
        m * (κ - 1) ^ 2 * ∑ i ∈ s, ‖v i‖ ^ 2 := by
      calc (κ - 1) ^ 2 * (∑ i ∈ s, ‖v i‖) ^ 2
          ≤ (κ - 1) ^ 2 * (m * ∑ i ∈ s, ‖v i‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = m * (κ - 1) ^ 2 * ∑ i ∈ s, ‖v i‖ ^ 2 := by ring
    nlinarith [show ((κ + 1) * ‖S‖) ^ 2 = (κ + 1) ^ 2 * ‖S‖ ^ 2 by ring,
      show ((κ - 1) * ∑ i ∈ s, ‖v i‖) ^ 2 = (κ - 1) ^ 2 * (∑ i ∈ s, ‖v i‖) ^ 2 by ring]
  have hT22_sum : (∑ i ∈ s, ‖v i‖ ^ 2) + m * ‖Y‖ ^ 2 - 2 * ⟪S, Y⟫_ℝ - m ≤ 0 := by
    have hsum_le : ∑ i ∈ s, (‖v i‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪v i, Y⟫_ℝ - 1) ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ norm_sub_ball_expand (hxBall i hi)
    have hrew : ∑ i ∈ s, (‖v i‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪v i, Y⟫_ℝ - 1) =
        (∑ i ∈ s, ‖v i‖ ^ 2) + m * ‖Y‖ ^ 2 - 2 * ⟪S, Y⟫_ℝ - m := by
      dsimp only [m, S]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, ← Finset.mul_sum, ← sum_inner]
    linarith
  have hsos_id :
      m ^ 2 * (κ - 1) ^ 2 * (4 * κ * ‖Y‖ ^ 2 - (κ + 1) ^ 2) +
          ‖(m * (κ - 1) ^ 2) • Y - ((κ + 1) ^ 2) • S‖ ^ 2 =
        (κ + 1) ^ 2 * ((κ + 1) ^ 2 * ‖S‖ ^ 2 - m * (κ - 1) ^ 2 * ∑ i ∈ s, ‖v i‖ ^ 2) +
          m * (κ - 1) ^ 2 * (κ + 1) ^ 2 *
            ((∑ i ∈ s, ‖v i‖ ^ 2) + m * ‖Y‖ ^ 2 - 2 * ⟪S, Y⟫_ℝ - m) := by
    conv_lhs => rhs; rw [norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left,
      real_inner_smul_right, mul_pow, sq_abs, real_inner_comm Y S]
    ring
  have hrhs_le : (κ + 1) ^ 2 * ((κ + 1) ^ 2 * ‖S‖ ^ 2 - m * (κ - 1) ^ 2 * ∑ i ∈ s, ‖v i‖ ^ 2) +
      m * (κ - 1) ^ 2 * (κ + 1) ^ 2 *
        ((∑ i ∈ s, ‖v i‖ ^ 2) + m * ‖Y‖ ^ 2 - 2 * ⟪S, Y⟫_ℝ - m) ≤ 0 := by
    have h1 : (κ + 1) ^ 2 * ((κ + 1) ^ 2 * ‖S‖ ^ 2 - m * (κ - 1) ^ 2 * ∑ i ∈ s, ‖v i‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hT21
    have h2 : m * (κ - 1) ^ 2 * (κ + 1) ^ 2 *
        ((∑ i ∈ s, ‖v i‖ ^ 2) + m * ‖Y‖ ^ 2 - 2 * ⟪S, Y⟫_ℝ - m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hT22_sum
    linarith
  have hbound_mul : m ^ 2 * (κ - 1) ^ 2 * (4 * κ * ‖Y‖ ^ 2 - (κ + 1) ^ 2) ≤ 0 := by
    linarith [sq_nonneg ‖(m * (κ - 1) ^ 2) • Y - ((κ + 1) ^ 2) • S‖]
  have hpos_fac : 0 < m ^ 2 * (κ - 1) ^ 2 := by positivity [sub_pos.mpr hκ_gt]
  have hY_sq : 4 * κ * ‖Y‖ ^ 2 ≤ (κ + 1) ^ 2 := by
    nlinarith [nonpos_of_mul_nonpos_right hbound_mul hpos_fac]
  have hrt_sq : ((1 / 2 : ℝ) * (Real.sqrt κ + 1 / Real.sqrt κ)) ^ 2 = (κ + 1) ^ 2 / (4 * κ) := by
    have hs_ne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ_pos).ne'
    have hsqk : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ_pos.le
    field_simp [hs_ne]
    rw [hsqk]
    ring
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hrt_sq, le_div_iff₀ (by positivity)]
  nlinarith

/-- Finite-index (`Fin m`, `0 < m`) specialization of `thm_5_1_ball_bound_smooth`. -/
theorem thm_5_1_ball_bound_smooth_fin
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (m : ℕ) (hm : 0 < m) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    {xStar_i : Fin m → H} {xBar xStar : H} (hxBall : ∀ i : Fin m, ‖xStar_i i - xBar‖ ≤ 1)
    {f : Fin m → H → EReal}
    (hf : ∀ i : Fin m, IsSmoothStronglyConvexMin μ (L : WithTop ℝ) (xStar_i i) (f i))
    (hmin : IsMinOn (fun x ↦ ∑ i : Fin m, f i x) Set.univ xStar) :
    ‖xStar - xBar‖ ≤ (1 / 2 : ℝ) * (Real.sqrt (L / μ) + 1 / Real.sqrt (L / μ)) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact thm_5_1_ball_bound_smooth Finset.univ_nonempty hμ hμL (fun i _ ↦ hxBall i)
    (fun i _ ↦ hf i) hmin

/-- Tightness of Theorem 5.1 on `EuclideanSpace ℝ (Fin 2)` for every `0 < μ < L` and `xBar`. -/
theorem thm_5_1_tight_euclidean2
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (xBar : EuclideanSpace ℝ (Fin 2)) :
    ∃ (xStar_i : Fin 2 → EuclideanSpace ℝ (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EReal),
      (∀ i : Fin 2, ‖xStar_i i - xBar‖ ≤ 1) ∧
      (∀ i : Fin 2, IsSmoothStronglyConvexMin μ (L : WithTop ℝ) (xStar_i i) (f i)) ∧
      IsMinOn (fun x ↦ ∑ i : Fin 2, f i x) Set.univ xStar ∧
      ‖xStar - xBar‖ = (1 / 2 : ℝ) * (Real.sqrt (L / μ) + 1 / Real.sqrt (L / μ)) := by
  let κ : ℝ := L / μ
  have hκ_gt : 1 < κ := (one_lt_div hμ).mpr hμL
  have hκ_pos : 0 < κ := by linarith
  let sκ : ℝ := Real.sqrt κ
  have hsκ_pos : 0 < sκ := Real.sqrt_pos.mpr hκ_pos
  have hsκ_sq : sκ ^ 2 = κ := Real.sq_sqrt hκ_pos.le
  let x₀ : EuclideanSpace ℝ (Fin 2) := xBar + !₂[2 * sκ / (κ + 1), (κ - 1) / (κ + 1)]
  let x₁ : EuclideanSpace ℝ (Fin 2) := xBar + !₂[2 * sκ / (κ + 1), -((κ - 1) / (κ + 1))]
  let xStar_i : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
  let xStar : EuclideanSpace ℝ (Fin 2) := xBar + !₂[(κ + 1) / (2 * sκ), 0]
  have hx0_norm : ‖x₀ - xBar‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, show x₀ - xBar =
      !₂[2 * sκ / (κ + 1), (κ - 1) / (κ + 1)] by dsimp only [x₀]; abel,
      EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hden : κ + 1 ≠ 0 := by linarith
    field_simp [hden]
    nlinarith [hsκ_sq]
  have hx1_norm : ‖x₁ - xBar‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, show x₁ - xBar =
      !₂[2 * sκ / (κ + 1), -((κ - 1) / (κ + 1))] by dsimp only [x₁]; abel,
      EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hden : κ + 1 ≠ 0 := by linarith
    field_simp [hden]
    nlinarith [hsκ_sq]
  have hxBall : ∀ i : Fin 2, ‖xStar_i i - xBar‖ ≤ 1 := fun i ↦ by
    fin_cases i
    · simpa [xStar_i] using hx0_norm.le
    · simpa [xStar_i] using hx1_norm.le
  have hv0_norm : ‖xStar - x₀‖ = (κ - 1) / (2 * sκ) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity [sub_pos.mpr hκ_gt]),
      show xStar - x₀ = !₂[(κ + 1) / (2 * sκ) - 2 * sκ / (κ + 1),
        -((κ - 1) / (κ + 1))] by ext i; fin_cases i <;> simp [xStar, x₀],
      EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hden1 : 2 * sκ ≠ 0 := by positivity
    have hden2 : κ + 1 ≠ 0 := by linarith
    field_simp [hden1, hden2]
    nlinarith [hsκ_sq]
  have hv1_norm : ‖xStar - x₁‖ = (κ - 1) / (2 * sκ) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity [sub_pos.mpr hκ_gt]),
      show xStar - x₁ = !₂[(κ + 1) / (2 * sκ) - 2 * sκ / (κ + 1),
        (κ - 1) / (κ + 1)] by ext i; fin_cases i <;> simp [xStar, x₁],
      EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hden1 : 2 * sκ ≠ 0 := by positivity
    have hden2 : κ + 1 ≠ 0 := by linarith
    field_simp [hden1, hden2]
    nlinarith [hsκ_sq]
  have hsum_vec : (L + μ) • (xStar - x₀) + (L + μ) • (xStar - x₁) =
      !₂[(L + μ) * ((κ - 1) ^ 2 / (sκ * (κ + 1))), 0] := by
    ext i
    fin_cases i
    · simp [xStar, x₀, x₁]
      have hden1 : sκ ≠ 0 := hsκ_pos.ne'
      have hden2 : κ + 1 ≠ 0 := by linarith
      field_simp [hden1, hden2]
      have hsκ_pow : sκ ^ 4 = κ ^ 2 := by calc sκ ^ 4 = (sκ ^ 2) ^ 2 := by ring
        _ = κ ^ 2 := by rw [hsκ_sq]
      nlinarith [hsκ_sq, hsκ_pow]
    · simp [xStar, x₀, x₁]
  have hineq : ‖∑ i : Fin 2, (L + μ) • (xStar - xStar_i i)‖ ≤
      ∑ i : Fin 2, (L - μ) * ‖xStar - xStar_i i‖ := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, xStar_i]
    rw [hsum_vec, hv0_norm, hv1_norm]
    have hvec_nn : 0 ≤ (L + μ) * ((κ - 1) ^ 2 / (sκ * (κ + 1))) :=
      mul_nonneg (add_nonneg (lt_trans hμ hμL).le hμ.le)
        (div_nonneg (sq_nonneg _) (mul_nonneg hsκ_pos.le (by linarith)))
    have hlhs : ‖(!₂[(L + μ) * ((κ - 1) ^ 2 / (sκ * (κ + 1))), 0] :
        EuclideanSpace ℝ (Fin 2))‖ = (L + μ) * ((κ - 1) ^ 2 / (sκ * (κ + 1))) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hvec_nn, EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
    rw [hlhs]
    have hL_add : L + μ = μ * (κ + 1) := by dsimp only [κ]; field_simp [hμ.ne']
    have hL_sub : L - μ = μ * (κ - 1) := by dsimp only [κ]; field_simp [hμ.ne']
    have hden1 : sκ ≠ 0 := hsκ_pos.ne'
    have hden2 : κ + 1 ≠ 0 := by linarith
    rw [hL_add, hL_sub]
    apply le_of_eq
    field_simp [hden1, hden2]
    ring
  obtain ⟨f, hf, hmin⟩ :=
    (thm_4_1_many_smooth_fin 2 (fun _ ↦ hμ.le) (fun _ ↦ hμL) xStar_i xStar).mpr hineq
  refine ⟨xStar_i, xStar, f, hxBall, hf, hmin, ?_⟩
  have hnorm_y : ‖xStar - xBar‖ = (κ + 1) / (2 * sκ) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),
      show xStar - xBar = !₂[(κ + 1) / (2 * sκ), 0] by dsimp only [xStar]; abel,
      EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [hnorm_y]
  dsimp only [sκ, κ]
  field_simp [hsκ_pos.ne']
  rw [hsκ_sq]
  dsimp only [κ]
  field_simp [hμ.ne']

/-- **Theorem 5.2 (`Theorem \ref{Theo.3}`)**: if `s.Nonempty` smooth summands `f i` (`i ∈ s`)
belong to `IsSmoothStronglyConvexMin μ ↑L (xStar_i i)` with `0 < μ < L`, `fLast` belongs to
`IsSmoothStronglyConvexMin 0 ⊤ xStarLast`, and all minimizers lie in `closedBall xBar 1`, then
any global minimizer `xStar` of `(∑ i ∈ s, f i) + fLast` satisfies
`‖xStar - xBar‖ ≤ √(L / μ + 1)`. -/
theorem thm_5_2_ball_bound_one_nonsmooth
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {s : Finset ι} (hs : s.Nonempty) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    {xStar_i : ι → H} {xStarLast xBar xStar : H}
    (hxBall : ∀ i ∈ s, ‖xStar_i i - xBar‖ ≤ 1) (hxLastBall : ‖xStarLast - xBar‖ ≤ 1)
    {f : ι → H → EReal} {fLast : H → EReal}
    (hf : ∀ i ∈ s, IsSmoothStronglyConvexMin μ (L : WithTop ℝ) (xStar_i i) (f i))
    (hfLast : IsSmoothStronglyConvexMin 0 ⊤ xStarLast fLast)
    (hmin : IsMinOn (fun x ↦ (∑ i ∈ s, f i x) + fLast x) Set.univ xStar) :
    ‖xStar - xBar‖ ≤ Real.sqrt (L / μ + 1) := by
  let κ : ℝ := L / μ
  have hκ_gt : 1 < κ := (one_lt_div hμ).mpr hμL
  have hκ_pos : 0 < κ := by linarith
  have hm₁_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  let m₁ : ℝ := (s.card : ℝ)
  let v : ι → H := fun i ↦ xStar - xStar_i i
  let vL : H := xStar - xStarLast
  let Y : H := xStar - xBar
  have hcor := (cor_4_2_one_nonsmooth (s := s) (fun _ _ ↦ hμ.le) (fun _ _ ↦ hμL) le_rfl
    xStar_i xStarLast xStar).mp ⟨f, fLast, hf, hfLast, hmin⟩
  have hL_add : L + μ = μ * (κ + 1) := by dsimp only [κ]; field_simp [hμ.ne']
  have hL_sub : L - μ = μ * (κ - 1) := by dsimp only [κ]; field_simp [hμ.ne']
  have hhalf_pos : 0 < μ / 2 := by positivity
  have hscaled : (κ + 1) * ∑ i ∈ s, ⟪v i, vL⟫_ℝ ≤ (κ - 1) * ∑ i ∈ s, ‖v i‖ * ‖vL‖ := by
    have hlhs : (∑ i ∈ s, ((L + μ) / 2) * ⟪v i, vL⟫_ℝ) + 0 * ‖vL‖ ^ 2 =
        (μ / 2) * ((κ + 1) * ∑ i ∈ s, ⟪v i, vL⟫_ℝ) := by
      rw [zero_mul, add_zero, hL_add, ← Finset.mul_sum]
      ring
    have hrhs : ∑ i ∈ s, ((L - μ) / 2) * ‖v i‖ * ‖vL‖ =
        (μ / 2) * ((κ - 1) * ∑ i ∈ s, ‖v i‖ * ‖vL‖) := by
      rw [hL_sub]
      trans ∑ i ∈ s, (μ / 2) * ((κ - 1) * (‖v i‖ * ‖vL‖))
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlhs, hrhs] at hcor
    exact le_of_mul_le_mul_left hcor hhalf_pos
  have ham_gm : (κ - 1) * ∑ i ∈ s, ‖v i‖ * ‖vL‖ ≤
      ((κ - 1) / 2) * ∑ i ∈ s, (‖v i‖ ^ 2 + ‖vL‖ ^ 2) := by
    have hsum : 2 * ∑ i ∈ s, ‖v i‖ * ‖vL‖ ≤ ∑ i ∈ s, (‖v i‖ ^ 2 + ‖vL‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by linarith [two_mul_le_add_sq ‖v i‖ ‖vL‖]
    nlinarith [sub_pos.mpr hκ_gt]
  have hT31 : (κ + 1) * ∑ i ∈ s, ⟪v i, vL⟫_ℝ -
      ((κ - 1) / 2) * ∑ i ∈ s, (‖v i‖ ^ 2 + ‖vL‖ ^ 2) ≤ 0 := by
    linarith
  have hT32 : ∀ i ∈ s, ‖v i‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪v i, Y⟫_ℝ - 1 ≤ 0 := fun i hi ↦
    norm_sub_ball_expand (hxBall i hi)
  have hT33 : ‖vL‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪vL, Y⟫_ℝ - 1 ≤ 0 :=
    norm_sub_ball_expand hxLastBall
  have hsos_term : ∀ i : ι,
      4 * κ * (‖Y‖ ^ 2 - (κ + 1)) + ‖(2 * κ) • Y - (κ + 1) • vL - (κ + 1) • v i‖ ^ 2 =
        2 * (κ + 1) * ((κ + 1) * ⟪v i, vL⟫_ℝ - ((κ - 1) / 2) * (‖v i‖ ^ 2 + ‖vL‖ ^ 2)) +
          2 * κ * (κ + 1) * (‖v i‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪v i, Y⟫_ℝ - 1) +
          2 * κ * (κ + 1) * (‖vL‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪vL, Y⟫_ℝ - 1) := fun i ↦ by
    rw [show (2 * κ) • Y - (κ + 1) • vL - (κ + 1) • v i =
        (2 * κ) • Y - ((κ + 1) • vL + (κ + 1) • v i) by abel]
    conv_lhs => rhs; rw [norm_sub_sq_real, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, mul_pow, sq_abs, real_inner_comm Y vL, real_inner_comm Y (v i),
      real_inner_comm vL (v i)]
    ring
  have hsos_sum :
      4 * κ * m₁ * (‖Y‖ ^ 2 - (κ + 1)) +
          ∑ i ∈ s, ‖(2 * κ) • Y - (κ + 1) • vL - (κ + 1) • v i‖ ^ 2 =
        2 * (κ + 1) * ((κ + 1) * ∑ i ∈ s, ⟪v i, vL⟫_ℝ -
            ((κ - 1) / 2) * ∑ i ∈ s, (‖v i‖ ^ 2 + ‖vL‖ ^ 2)) +
          2 * κ * (κ + 1) * ∑ i ∈ s, (‖v i‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪v i, Y⟫_ℝ - 1) +
          2 * κ * m₁ * (κ + 1) * (‖vL‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪vL, Y⟫_ℝ - 1) := by
    have hlhs : ∑ i ∈ s, (4 * κ * (‖Y‖ ^ 2 - (κ + 1)) +
          ‖(2 * κ) • Y - (κ + 1) • vL - (κ + 1) • v i‖ ^ 2) =
        4 * κ * m₁ * (‖Y‖ ^ 2 - (κ + 1)) +
          ∑ i ∈ s, ‖(2 * κ) • Y - (κ + 1) • vL - (κ + 1) • v i‖ ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [m₁]; ring
    have hrhs : ∑ i ∈ s, (2 * (κ + 1) * ((κ + 1) * ⟪v i, vL⟫_ℝ -
            ((κ - 1) / 2) * (‖v i‖ ^ 2 + ‖vL‖ ^ 2)) +
          2 * κ * (κ + 1) * (‖v i‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪v i, Y⟫_ℝ - 1) +
          2 * κ * (κ + 1) * (‖vL‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪vL, Y⟫_ℝ - 1)) =
        2 * (κ + 1) * ((κ + 1) * ∑ i ∈ s, ⟪v i, vL⟫_ℝ -
            ((κ - 1) / 2) * ∑ i ∈ s, (‖v i‖ ^ 2 + ‖vL‖ ^ 2)) +
          2 * κ * (κ + 1) * ∑ i ∈ s, (‖v i‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪v i, Y⟫_ℝ - 1) +
          2 * κ * m₁ * (κ + 1) * (‖vL‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪vL, Y⟫_ℝ - 1) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
      dsimp only [m₁]; ring
    rw [← hlhs, ← hrhs]
    exact Finset.sum_congr rfl fun i _ ↦ hsos_term i
  have hrhs_le :
      2 * (κ + 1) * ((κ + 1) * ∑ i ∈ s, ⟪v i, vL⟫_ℝ -
          ((κ - 1) / 2) * ∑ i ∈ s, (‖v i‖ ^ 2 + ‖vL‖ ^ 2)) +
        2 * κ * (κ + 1) * ∑ i ∈ s, (‖v i‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪v i, Y⟫_ℝ - 1) +
        2 * κ * m₁ * (κ + 1) * (‖vL‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪vL, Y⟫_ℝ - 1) ≤ 0 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * (κ + 1)) hT31
    have h2 : 2 * κ * (κ + 1) * ∑ i ∈ s, (‖v i‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪v i, Y⟫_ℝ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos hT32)
    have h3 : 2 * κ * m₁ * (κ + 1) * (‖vL‖ ^ 2 + ‖Y‖ ^ 2 - 2 * ⟪vL, Y⟫_ℝ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hT33
    linarith
  have hsum_sq_nn : 0 ≤ ∑ i ∈ s, ‖(2 * κ) • Y - (κ + 1) • vL - (κ + 1) • v i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY_le : 4 * κ * m₁ * (‖Y‖ ^ 2 - (κ + 1)) ≤ 0 := by linarith
  have hY_sq : ‖Y‖ ^ 2 ≤ κ + 1 := by
    linarith [nonpos_of_mul_nonpos_right hY_le (by positivity : 0 < 4 * κ * m₁)]
  exact Real.le_sqrt_of_sq_le hY_sq

/-- Finite-index (`Fin (m + 1)`, `0 < m`) specialization of `thm_5_2_ball_bound_one_nonsmooth`. -/
theorem thm_5_2_ball_bound_one_nonsmooth_fin
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (m : ℕ) (hm : 0 < m) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    {xStar_i : Fin (m + 1) → H} {xBar xStar : H}
    (hxBall : ∀ i : Fin (m + 1), ‖xStar_i i - xBar‖ ≤ 1)
    {f : Fin (m + 1) → H → EReal}
    (hf : ∀ i : Fin m,
      IsSmoothStronglyConvexMin μ (L : WithTop ℝ) (xStar_i i.castSucc) (f i.castSucc))
    (hfLast : IsSmoothStronglyConvexMin 0 ⊤ (xStar_i (Fin.last m)) (f (Fin.last m)))
    (hmin : IsMinOn (fun x ↦ ∑ i : Fin (m + 1), f i x) Set.univ xStar) :
    ‖xStar - xBar‖ ≤ Real.sqrt (L / μ + 1) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hmin' : IsMinOn (fun x ↦ (∑ i : Fin m, f i.castSucc x) + f (Fin.last m) x)
      Set.univ xStar := by
    simpa only [Fin.sum_univ_castSucc] using hmin
  exact thm_5_2_ball_bound_one_nonsmooth Finset.univ_nonempty hμ hμL
    (fun i _ ↦ hxBall i.castSucc) (hxBall (Fin.last m)) (fun i _ ↦ hf i) hfLast hmin'

/-- Tightness of Theorem 5.2 on `EuclideanSpace ℝ (Fin 2)` (`m = 1` smooth `(μ, L)` summand plus
one nonsmooth `(0, ⊤)` summand) for every `0 < μ < L` and `xBar`. -/
theorem thm_5_2_tight_euclidean2
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (xBar : EuclideanSpace ℝ (Fin 2)) :
    ∃ (xStar_i : Fin 2 → EuclideanSpace ℝ (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EReal),
      (∀ i : Fin 2, ‖xStar_i i - xBar‖ ≤ 1) ∧
      IsSmoothStronglyConvexMin μ (L : WithTop ℝ) (xStar_i 0) (f 0) ∧
      IsSmoothStronglyConvexMin 0 ⊤ (xStar_i 1) (f 1) ∧
      IsMinOn (fun x ↦ ∑ i : Fin 2, f i x) Set.univ xStar ∧
      ‖xStar - xBar‖ = Real.sqrt (L / μ + 1) := by
  let κ : ℝ := L / μ
  have hκ_gt : 1 < κ := (one_lt_div hμ).mpr hμL
  have hκ1_pos : 0 < κ + 1 := by linarith
  have hκ_pos : 0 < κ := by linarith
  let s1 : ℝ := Real.sqrt (κ + 1)
  let s2 : ℝ := Real.sqrt (κ / (κ + 1))
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hκ1_pos
  have hs1_sq : s1 ^ 2 = κ + 1 := Real.sq_sqrt hκ1_pos.le
  have hs2_sq : s2 ^ 2 = κ / (κ + 1) := Real.sq_sqrt (by positivity)
  let x₀ : EuclideanSpace ℝ (Fin 2) := xBar + !₂[1 / s1, s2]
  let x₁ : EuclideanSpace ℝ (Fin 2) := xBar + !₂[1 / s1, -s2]
  let xStar_i : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
  let xStar : EuclideanSpace ℝ (Fin 2) := xBar + !₂[s1, 0]
  have hx0_norm : ‖x₀ - xBar‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      show x₀ - xBar = !₂[1 / s1, s2] by dsimp only [x₀]; abel, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hden : κ + 1 ≠ 0 := hκ1_pos.ne'
    rw [div_pow, one_pow, hs1_sq, hs2_sq]
    field_simp [hden]
    ring
  have hx1_norm : ‖x₁ - xBar‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      show x₁ - xBar = !₂[1 / s1, -s2] by dsimp only [x₁]; abel, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hden : κ + 1 ≠ 0 := hκ1_pos.ne'
    rw [div_pow, one_pow, neg_sq, hs1_sq, hs2_sq]
    field_simp [hden]
    ring
  have hxBall : ∀ i : Fin 2, ‖xStar_i i - xBar‖ ≤ 1 := fun i ↦ by
    fin_cases i
    · simpa [xStar_i] using hx0_norm.le
    · simpa [xStar_i] using hx1_norm.le
  have hv0_norm : ‖xStar - x₀‖ = Real.sqrt κ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hκ_pos.le,
      show xStar - x₀ = !₂[s1 - 1 / s1, -s2] by
        ext i; fin_cases i <;> simp [xStar, x₀],
      EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hs1_ne : s1 ≠ 0 := hs1_pos.ne'
    have hden : κ + 1 ≠ 0 := hκ1_pos.ne'
    rw [sub_sq, div_pow, one_pow, neg_sq, hs1_sq, hs2_sq]
    field_simp [hs1_ne, hden]
    ring
  have hv1_norm : ‖xStar - x₁‖ = Real.sqrt κ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hκ_pos.le,
      show xStar - x₁ = !₂[s1 - 1 / s1, s2] by
        ext i; fin_cases i <;> simp [xStar, x₁],
      EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hs1_ne : s1 ≠ 0 := hs1_pos.ne'
    have hden : κ + 1 ≠ 0 := hκ1_pos.ne'
    rw [sub_sq, div_pow, one_pow, hs1_sq, hs2_sq]
    field_simp [hs1_ne, hden]
    ring
  have hinner : ⟪xStar - x₀, xStar - x₁⟫_ℝ = κ * (κ - 1) / (κ + 1) := by
    rw [show xStar - x₀ = !₂[s1 - 1 / s1, -s2] by
          ext i; fin_cases i <;> simp [xStar, x₀],
      show xStar - x₁ = !₂[s1 - 1 / s1, s2] by
          ext i; fin_cases i <;> simp [xStar, x₁], PiLp.inner_apply]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    have hs1_ne : s1 ≠ 0 := hs1_pos.ne'
    have hden : κ + 1 ≠ 0 := hκ1_pos.ne'
    have hsq1 : (s1 - 1 / s1) * (s1 - 1 / s1) = s1 ^ 2 - 2 + 1 / s1 ^ 2 := by
      field_simp [hs1_ne]; ring
    rw [hsq1, mul_neg, ← sq, hs1_sq, hs2_sq]
    field_simp [hs1_ne, hden]
    ring
  have hcond : (∑ i : Fin 1, ((L + (![μ, 0] : Fin 2 → ℝ) i.castSucc) / 2) *
        ⟪xStar - xStar_i i.castSucc, xStar - xStar_i (Fin.last 1)⟫_ℝ) +
      (![μ, 0] : Fin 2 → ℝ) (Fin.last 1) * ‖xStar - xStar_i (Fin.last 1)‖ ^ 2 ≤
      ∑ i : Fin 1, ((L - (![μ, 0] : Fin 2 → ℝ) i.castSucc) / 2) *
        ‖xStar - xStar_i i.castSucc‖ * ‖xStar - xStar_i (Fin.last 1)‖ := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.reduceLast,
      Finset.sum_singleton, Fin.castSucc_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, xStar_i]
    rw [hinner, hv0_norm, hv1_norm]
    have hL_add : L + μ = μ * (κ + 1) := by dsimp only [κ]; field_simp [hμ.ne']
    have hL_sub : L - μ = μ * (κ - 1) := by dsimp only [κ]; field_simp [hμ.ne']
    have hsqk : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ_pos.le
    rw [hL_add, hL_sub, mul_assoc ((μ * (κ - 1)) / 2), hsqk]
    have hden : κ + 1 ≠ 0 := hκ1_pos.ne'
    apply le_of_eq
    field_simp [hden]
  obtain ⟨f, hfInit, hfLast, hmin⟩ :=
    (cor_4_2_one_nonsmooth_fin 1 (μ := ![μ, 0])
      (fun i ↦ by fin_cases i <;> simp [hμ.le])
      (fun i ↦ by fin_cases i; simpa using hμL) xStar_i xStar).mpr hcond
  refine ⟨xStar_i, xStar, f, hxBall,
    by simpa [xStar_i] using hfInit 0,
    by simpa [xStar_i] using hfLast,
    by simpa [Fin.sum_univ_two] using hmin, ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hκ1_pos.le,
    show xStar - xBar = !₂[s1, 0] by dsimp only [xStar]; abel, EuclideanSpace.real_norm_sq_eq]
  simp [hs1_sq]

/-- 1D counterexample on `EuclideanSpace ℝ (Fin 1)` to the misprinted `+2⟪xStar - x_i^\star,
xStar⟫` sign in `\eqref{T2.2}` (line 710), `\eqref{T3.2}` (line 739), `\eqref{T3.3}` (line 743),
and both sum-of-squares inequalities in Section 5 (lines 714 and 748):
taking `μ = 1, L = 3` (`κ = 3`), `xBar = 0`, `m = 2`, and `xStar = !₂[3 / 4]` gives valid unit-ball
minimizers violating every misprinted inequality (Theorem 5.1 SOS fails with LHS `1 / 4 > 0`, and
Theorem 5.2 SOS fails with LHS `1 / 12 > 0`). -/
theorem erratum_ball_bound_sign_counterexample :
    let μ : ℝ := 1
    let L : ℝ := 3
    let κ : ℝ := L / μ
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let x₁ : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let xStar : EuclideanSpace ℝ (Fin 1) := !₂[3 / 4]
    let f₀ := quadMinFun 1 x₀
    let f₁ := quadMinFun 3 x₁
    let g₀ := quadMinFun 3 x₁
    let g₁ := quadMinFun 1 x₀
    let α : ℝ := ((1 / (4 * Real.sqrt κ * (Real.sqrt κ - 1 / Real.sqrt κ))) *
      (Real.sqrt κ + 1 / Real.sqrt κ)) ^ 2
    ‖x₀‖ ≤ 1 ∧ ‖x₁‖ ≤ 1 ∧
      IsSmoothStronglyConvexMin μ (L : WithTop ℝ) x₀ f₀ ∧
      IsSmoothStronglyConvexMin μ (L : WithTop ℝ) x₁ f₁ ∧
      IsMinOn (fun x ↦ f₀ x + f₁ x) Set.univ xStar ∧
      ¬ (‖xStar - x₀‖ ^ 2 + ‖xStar‖ ^ 2 + 2 * ⟪xStar - x₀, xStar⟫_ℝ - 1 ≤ 0) ∧
      ¬ (‖xStar‖ ^ 2 - (1 / 4 : ℝ) * (Real.sqrt κ + 1 / Real.sqrt κ) ^ 2 +
        ‖((1 / 2 : ℝ) * (Real.sqrt κ - 1 / Real.sqrt κ)) • xStar +
          (Real.sqrt α * (κ + 1)) • ((xStar - x₀) + (xStar - x₁))‖ ^ 2 ≤ 0) ∧
      IsSmoothStronglyConvexMin μ (L : WithTop ℝ) x₁ g₀ ∧
      IsSmoothStronglyConvexMin 0 ⊤ x₀ g₁ ∧
      IsMinOn (fun x ↦ g₀ x + g₁ x) Set.univ xStar ∧
      ¬ (‖xStar‖ ^ 2 - (κ + 1) + (1 / (4 * κ)) *
        ‖(2 * κ) • xStar + (κ + 1) • (xStar - x₀) + (κ + 1) • (xStar - x₁)‖ ^ 2 ≤ 0) := by
  intro μ L κ x₀ x₁ xStar f₀ f₁ g₀ g₁ α
  have hκ_eq : κ = 3 := by dsimp only [κ, L, μ]; norm_num
  have hf₀_min : IsSmoothStronglyConvexMin μ (L : WithTop ℝ) x₀ f₀ :=
    (isSmoothStronglyConvexMin_quadMinFun 1 zero_le_one x₀).mono le_rfl
      (WithTop.coe_le_coe.mpr (by norm_num [μ, L]))
  have hf₁_min : IsSmoothStronglyConvexMin μ (L : WithTop ℝ) x₁ f₁ :=
    (isSmoothStronglyConvexMin_quadMinFun 3 (by norm_num) x₁).mono (by norm_num [μ]) le_rfl
  have hg₀_min : IsSmoothStronglyConvexMin μ (L : WithTop ℝ) x₁ g₀ := hf₁_min
  have hg₁_min : IsSmoothStronglyConvexMin 0 ⊤ x₀ g₁ :=
    (isSmoothStronglyConvexMin_quadMinFun 1 zero_le_one x₀).mono zero_le_one le_top
  have hsub_f₀ : (1 : ℝ) • (xStar - x₀) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f₀ xStar :=
    mem_subdifferential_quadMinFun zero_le_one x₀ xStar
  have hsub_f₁ : -((1 : ℝ) • (xStar - x₀)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f₁ xStar := by
    have heq : -((1 : ℝ) • (xStar - x₀)) = (3 : ℝ) • (xStar - x₁) := by
      ext i; fin_cases i; simp [xStar, x₀, x₁]; norm_num
    rw [heq]
    exact mem_subdifferential_quadMinFun (by norm_num) x₁ xStar
  have hsub_g₀ : (3 : ℝ) • (xStar - x₁) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) g₀ xStar :=
    mem_subdifferential_quadMinFun (by norm_num) x₁ xStar
  have hsub_g₁ : -((3 : ℝ) • (xStar - x₁)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) g₁ xStar := by
    have heq : -((3 : ℝ) • (xStar - x₁)) = (1 : ℝ) • (xStar - x₀) := by
      ext i; fin_cases i; simp [xStar, x₀, x₁]; norm_num
    rw [heq]
    exact mem_subdifferential_quadMinFun zero_le_one x₀ xStar
  have hx0_norm : ‖x₀‖ = 0 := by simp [x₀]
  have hx1_norm : ‖x₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]; simp [x₁]
  have hxStar_sq : ‖xStar‖ ^ 2 = 9 / 16 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [xStar]; norm_num
  have hxv0_sq : ‖xStar - x₀‖ ^ 2 = 9 / 16 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [xStar, x₀]; norm_num
  have hin0 : ⟪xStar - x₀, xStar⟫_ℝ = 9 / 16 := by
    rw [PiLp.inner_apply]; simp [xStar, x₀]; norm_num
  refine ⟨by rw [hx0_norm]; norm_num, by rw [hx1_norm], hf₀_min, hf₁_min,
    isMinOn_add_of_mem_subdifferential_neg hf₀_min.ne_bot hf₁_min.ne_bot hsub_f₀ hsub_f₁,
    ?_, ?_, hg₀_min, hg₁_min,
    isMinOn_add_of_mem_subdifferential_neg hg₀_min.ne_bot hg₁_min.ne_bot hsub_g₀ hsub_g₁, ?_⟩
  · rw [hxv0_sq, hxStar_sq, hin0]; norm_num
  · have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hα_val : α = 1 / 12 := by
      dsimp only [α]
      rw [hκ_eq]
      have hsub_ne : Real.sqrt 3 - 1 / Real.sqrt 3 ≠ 0 := by
        intro h
        have h1 : Real.sqrt 3 ^ 2 = 1 := by
          have : Real.sqrt 3 = 1 / Real.sqrt 3 := sub_eq_zero.mp h
          calc Real.sqrt 3 ^ 2 = Real.sqrt 3 * Real.sqrt 3 := sq _
            _ = Real.sqrt 3 * (1 / Real.sqrt 3) := by nth_rw 2 [this]
            _ = 1 := mul_one_div_cancel hs3_pos.ne'
        linarith
      field_simp [hs3_pos.ne', hsub_ne]
      rw [hs3_sq]; norm_num
    have hrtα : Real.sqrt α = 1 / (2 * Real.sqrt 3) := by
      rw [hα_val, Real.sqrt_div zero_le_one, Real.sqrt_one]
      have h12 : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
      rw [h12, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hvec_sq : ‖((1 / 2 : ℝ) * (Real.sqrt κ - 1 / Real.sqrt κ)) • xStar +
          (Real.sqrt α * (κ + 1)) • ((xStar - x₀) + (xStar - x₁))‖ ^ 2 = 49 / 48 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, xStar, x₀, x₁, PiLp.zero_apply,
        Matrix.cons_val_zero]
      rw [hrtα, hκ_eq]
      field_simp [hs3_pos.ne']
      nlinarith [hs3_sq]
    have hconst : (1 / 4 : ℝ) * (Real.sqrt κ + 1 / Real.sqrt κ) ^ 2 = 4 / 3 := by
      rw [hκ_eq]
      field_simp [hs3_pos.ne']
      nlinarith [hs3_sq]
    rw [hxStar_sq, hconst, hvec_sq]
    norm_num
  · have hvec_sq : ‖(2 * κ) • xStar + (κ + 1) • (xStar - x₀) + (κ + 1) • (xStar - x₁)‖ ^ 2 =
        169 / 4 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, xStar, x₀, x₁, PiLp.zero_apply,
        Matrix.cons_val_zero]
      rw [hκ_eq]
      norm_num
    rw [hxStar_sq, hvec_sq, hκ_eq]
    norm_num

end BallBounds

end Papers.arxiv_2403_05467

end
