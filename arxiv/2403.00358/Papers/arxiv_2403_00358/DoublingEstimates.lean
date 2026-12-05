module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.SemijetBridge
public import PaperLib.Analysis.ParabolicViscosity.ParabolicMaxPrinciple

/-!
# Variable-Doubling Block Matrix and Barrier Estimates

Block-matrix inequalities, quartic/temporal barrier Taylor estimates, and compact minimizer
existence for variable-doubling comparison arguments for Kuniyasu Misu, *"A game-theoretic
approach to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
equation"* (`arXiv:2403.00358`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Matrix Metric Set Topology
open scoped MatrixOrder RealInnerProductSpace

/-! ### Part 2: Comparison Principle (`\cite{koike}`) -/

/-- Restricting a parabolic superjet closure from `closedBall (R + 1)` to `univ`. -/
theorem parabolicSuperjet1Closure_to_univ {d : ℕ} {R T₁ T : ℝ}
    (hT : T₁ < T) {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ a : ℝ}
    {p : EuclideanSpace ℝ (Fin d)} {X : Matrix (Fin d) (Fin d) ℝ}
    (hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (ht₀ : t₀ < T₁)
    (h : (a, p, X) ∈ TauCeti.PDE.parabolicSuperjet1Closure
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)) (Set.Ioc 0 T₁) u x₀ t₀) :
    (a, p, X) ∈ TauCeti.PDE.parabolicSuperjet1Closure Set.univ (Set.Ioc 0 T) u x₀ t₀ := by
  obtain ⟨hX_symm, xSeq, tSeq, aSeq, pSeq, XSeq, _, htI, htle, hjet, hx, ht, hu, ha, hp, hX⟩ :=
    TauCeti.PDE.mem_parabolicSuperjet1Closure_iff.mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually (Metric.isOpen_ball.mem_nhds hx₀))
  have hshift := Filter.tendsto_add_atTop_nat N
  refine TauCeti.PDE.mem_parabolicSuperjet1Closure_iff.mpr
    ⟨hX_symm, fun n ↦ xSeq (n + N), fun n ↦ tSeq (n + N), fun n ↦ aSeq (n + N),
      fun n ↦ pSeq (n + N), fun n ↦ XSeq (n + N), fun _ ↦ trivial,
      fun n ↦ ⟨(htI (n + N)).1, (htI (n + N)).2.trans hT.le⟩, fun n ↦ htle (n + N),
      fun n ↦ ?_, hx.comp hshift, ht.comp hshift, hu.comp hshift, ha.comp hshift,
      hp.comp hshift, hX.comp hshift⟩
  have hΩ_eq : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) ∩
        Metric.ball (xSeq (n + N)) 1 =
      Set.univ ∩ Metric.ball (xSeq (n + N)) 1 := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Metric.mem_closedBall, Metric.mem_ball,
      dist_eq_norm, and_iff_right_iff_imp]
    intro hz
    have hxn : ‖xSeq (n + N)‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hN (n + N) (Nat.le_add_left N n)
    calc ‖z - 0‖ = ‖(z - xSeq (n + N)) + xSeq (n + N)‖ := by rw [sub_zero, sub_add_cancel]
      _ ≤ ‖z - xSeq (n + N)‖ + ‖xSeq (n + N)‖ := norm_add_le _ _
      _ ≤ 1 + R := by linarith
      _ = R + 1 := by ring
  have hI_eq : Set.Ioc 0 T₁ ∩ {t | t ≤ tSeq (n + N) ∧ tSeq (n + N) - t < 1} =
      Set.Ioc 0 T ∩ {t | t ≤ tSeq (n + N) ∧ tSeq (n + N) - t < 1} := by
    ext t
    have htn : tSeq (n + N) < T₁ := (htle (n + N)).trans_lt ht₀
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨ht0, ht1⟩, h2⟩ ↦ ⟨⟨ht0, ht1.trans hT.le⟩, h2⟩,
      fun ⟨⟨ht0, _⟩, hle, hlt⟩ ↦ ⟨⟨ht0, hle.trans htn.le⟩, hle, hlt⟩⟩
  rw [← TauCeti.PDE.parabolicSuperjet1_congr_nhds zero_lt_one hΩ_eq hI_eq]
  exact hjet (n + N)

/-- Restricting a parabolic subjet closure from `closedBall (R + 1)` to `univ`. -/
theorem parabolicSubjet1Closure_to_univ {d : ℕ} {R T₁ T : ℝ}
    (hT : T₁ < T) {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ a : ℝ}
    {p : EuclideanSpace ℝ (Fin d)} {X : Matrix (Fin d) (Fin d) ℝ}
    (hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (ht₀ : t₀ < T₁)
    (h : (a, p, X) ∈ TauCeti.PDE.parabolicSubjet1Closure
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)) (Set.Ioc 0 T₁) v x₀ t₀) :
    (a, p, X) ∈ TauCeti.PDE.parabolicSubjet1Closure Set.univ (Set.Ioc 0 T) v x₀ t₀ :=
  TauCeti.PDE.mem_parabolicSubjet1Closure_iff_neg.mpr
    (parabolicSuperjet1Closure_to_univ hT hx₀ ht₀
      (TauCeti.PDE.mem_parabolicSubjet1Closure_iff_neg.mp h))

/-- Antisymmetric block matrix `[[B, -B], [-B, B]]` is symmetric when `B` is symmetric. -/
theorem fromBlocks_symm_anti_symm {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) :
    (Matrix.fromBlocks B (-B) (-B) B).IsSymm := by
  change (Matrix.fromBlocks B (-B) (-B) B)ᵀ = Matrix.fromBlocks B (-B) (-B) B
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, hB.eq]

private lemma fromBlocks_anti_quad {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    Sum.elim u v ⬝ᵥ (Matrix.fromBlocks B (-B) (-B) B *ᵥ Sum.elim u v) =
      (u - v) ⬝ᵥ (B *ᵥ (u - v)) := by
  have hmv : Matrix.fromBlocks B (-B) (-B) B *ᵥ Sum.elim u v =
      Sum.elim (B *ᵥ u + (-B) *ᵥ v) ((-B) *ᵥ u + B *ᵥ v) := by
    ext i
    rcases i with i | i <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
  rw [hmv]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_sub,
    Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  have h1 : ∑ x, u x * ((B *ᵥ u) x + -(B *ᵥ v) x) =
      ∑ x, u x * (B *ᵥ u) x - ∑ x, u x * (B *ᵥ v) x := by
    simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]
  have h2 : ∑ x, v x * (-(B *ᵥ u) x + (B *ᵥ v) x) =
      -(∑ x, v x * (B *ᵥ u) x) + ∑ x, v x * (B *ᵥ v) x := by
    simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h3 : ∑ x, (u x - v x) * ((B *ᵥ u) x - (B *ᵥ v) x) =
      (∑ x, u x * (B *ᵥ u) x - ∑ x, u x * (B *ᵥ v) x) +
        (-(∑ x, v x * (B *ᵥ u) x) + ∑ x, v x * (B *ᵥ v) x) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  rw [h1, h2, h3]

/-- Two-variable matrix inequality implies `Y ≤ X`. -/
theorem order_from_two_var_blocks {d : ℕ} {κ : ℝ} {B X Y : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm)
    (hle : Matrix.fromBlocks B (-B) (-B) B -
        κ • (Matrix.fromBlocks B (-B) (-B) B ^ 2) ≤ Matrix.fromBlocks X 0 0 (-Y)) :
    Y ≤ X := by
  set H := Matrix.fromBlocks B (-B) (-B) B
  have hpsd := Matrix.le_iff.mp hle
  refine Matrix.le_iff.mpr (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hX.sub hY)) fun ξ ↦ ?_)
  set v : Fin d ⊕ Fin d → ℝ := Sum.elim ξ ξ
  have hHv : H *ᵥ v = 0 := by
    ext i
    rcases i with i | i <;>
      simp [H, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
  have hH2v : (H ^ 2) *ᵥ v = 0 := by
    rw [sq, ← Matrix.mulVec_mulVec, hHv, Matrix.mulVec_zero]
  have hpos := hpsd.dotProduct_mulVec_nonneg v
  have hmv_diff : (Matrix.fromBlocks X 0 0 (-Y) - (H - κ • H ^ 2)) *ᵥ v =
      Matrix.fromBlocks X 0 0 (-Y) *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, hHv, hH2v, smul_zero,
      sub_zero, sub_zero]
  rw [hmv_diff] at hpos
  have hblk : star v ⬝ᵥ (Matrix.fromBlocks X 0 0 (-Y) *ᵥ v) = ξ ⬝ᵥ ((X - Y) *ᵥ ξ) := by
    have hmv : Matrix.fromBlocks X 0 0 (-Y) *ᵥ v = Sum.elim (X *ᵥ ξ) (-Y *ᵥ ξ) := by
      ext i
      rcases i with i | i <;>
        simp [v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
    rw [hmv, Matrix.sub_mulVec, dotProduct_sub]
    simp only [v, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, star_trivial,
      Matrix.neg_mulVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  rwa [hblk] at hpos

/-- Zero two-variable matrix inequality splits into `0 ≤ X` and `Y ≤ 0`. -/
theorem zero_le_blocks_split {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm)
    (hle : (0 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) ≤ Matrix.fromBlocks X 0 0 (-Y)) :
    0 ≤ X ∧ Y ≤ 0 := by
  have hpsd := Matrix.le_iff.mp hle
  rw [sub_zero] at hpsd
  refine ⟨Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (by simpa using hX)) fun ξ ↦ ?_
    have hpos := hpsd.dotProduct_mulVec_nonneg (Sum.elim ξ (0 : Fin d → ℝ))
    have hmv : Matrix.fromBlocks X 0 0 (-Y) *ᵥ Sum.elim ξ (0 : Fin d → ℝ) =
        Sum.elim (X *ᵥ ξ) (0 : Fin d → ℝ) := by
      ext i; rcases i with i | i <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
    rw [hmv] at hpos
    simpa [dotProduct, Fintype.sum_sum_type, star_trivial] using hpos
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (by simpa using hY.neg)) fun ξ ↦ ?_
    have hpos := hpsd.dotProduct_mulVec_nonneg (Sum.elim (0 : Fin d → ℝ) ξ)
    have hmv : Matrix.fromBlocks X 0 0 (-Y) *ᵥ Sum.elim (0 : Fin d → ℝ) ξ =
        Sum.elim (0 : Fin d → ℝ) (-Y *ᵥ ξ) := by
      ext i; rcases i with i | i <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
    rw [hmv] at hpos
    simpa [dotProduct, Fintype.sum_sum_type, star_trivial] using hpos

private lemma barrier_taylor_est {T t₀ γ : ℝ} (ht₀ : t₀ < T) (hγ : 0 ≤ γ) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, t ≤ t₀ → t₀ - t < δ →
      |-(γ / (T - t)) - (-(γ / (T - t₀)) + (-(γ / (T - t₀) ^ 2)) * (t - t₀))| ≤
        ε * (t₀ - t) := by
  intro ε hε
  have hT₀ : 0 < T - t₀ := sub_pos.mpr ht₀
  set M : ℝ := 2 * γ / (T - t₀) ^ 3 + 1
  have hM : 0 < M := by positivity
  refine ⟨min ((T - t₀) / 2) (ε / M), lt_min (half_pos hT₀) (div_pos hε hM),
    fun t hle hdt ↦ ?_⟩
  have hT_half : (T - t₀) / 2 < T - t := by linarith [hdt.trans_le (min_le_left _ _)]
  have hT_pos : 0 < T - t := (half_pos hT₀).trans hT_half
  have hEq : -(γ / (T - t)) - (-(γ / (T - t₀)) + (-(γ / (T - t₀) ^ 2)) * (t - t₀)) =
      -(γ * (t - t₀) ^ 2) / ((T - t) * (T - t₀) ^ 2) := by
    field_simp [hT_pos.ne', hT₀.ne']; ring
  rw [hEq, abs_div, abs_neg, abs_of_nonneg (mul_nonneg hγ (sq_nonneg _)),
    abs_of_pos (mul_pos hT_pos (sq_pos_of_pos hT₀))]
  have hden : (T - t₀) ^ 3 / 2 ≤ (T - t) * (T - t₀) ^ 2 := by nlinarith [sq_nonneg (T - t₀)]
  have h1 : γ * (t - t₀) ^ 2 / ((T - t) * (T - t₀) ^ 2) ≤
      γ * (t₀ - t) ^ 2 / ((T - t₀) ^ 3 / 2) := by
    rw [show (t - t₀) ^ 2 = (t₀ - t) ^ 2 by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg hγ (sq_nonneg _)) (by positivity) hden
  have h2 : γ * (t₀ - t) ^ 2 / ((T - t₀) ^ 3 / 2) ≤ M * (t₀ - t) ^ 2 := by
    rw [show γ * (t₀ - t) ^ 2 / ((T - t₀) ^ 3 / 2) = (2 * γ / (T - t₀) ^ 3) * (t₀ - t) ^ 2 by
      field_simp [hT₀.ne']]
    exact mul_le_mul_of_nonneg_right (by linarith [show M = 2 * γ / (T - t₀) ^ 3 + 1 from rfl])
      (sq_nonneg _)
  have h3 : M * (t₀ - t) ≤ ε :=
    (mul_le_mul_of_nonneg_left (hdt.trans_le (min_le_right _ _)).le hM.le).trans
      (by rw [mul_div_cancel₀ _ hM.ne'])
  calc γ * (t - t₀) ^ 2 / ((T - t) * (T - t₀) ^ 2)
      ≤ M * (t₀ - t) ^ 2 := h1.trans h2
    _ = (M * (t₀ - t)) * (t₀ - t) := by ring
    _ ≤ ε * (t₀ - t) := mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hle)

private lemma quartic_taylor_est {d : ℕ} (α : ℝ) (hα : 0 ≤ α)
    (x₀ y₀ : EuclideanSpace ℝ (Fin d)) :
    let w₀ := x₀ - y₀
    let p_x := -(α * ‖w₀‖ ^ 2) • w₀
    let p_y := (α * ‖w₀‖ ^ 2) • w₀
    let B : Matrix (Fin d) (Fin d) ℝ :=
      -((α * ‖w₀‖ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (2 * α) • Matrix.vecMulVec w₀.ofLp w₀.ofLp)
    ∀ ε > 0, ∃ δ > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2 < δ ^ 2 →
        |-(α / 4) * ‖x - y‖ ^ 4 -
          (-(α / 4) * ‖w₀‖ ^ 4 + ⟪p_x, x - x₀⟫ + ⟪p_y, y - y₀⟫ +
            (1 / 2 : ℝ) * ((x - x₀ - (y - y₀)).ofLp ⬝ᵥ
              (B *ᵥ (x - x₀ - (y - y₀)).ofLp)))| ≤
          ε * (‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2) := by
  intro w₀ p_x p_y B ε hε
  set C : ℝ := α * (2 * ‖w₀‖ + 1) + 1
  have hC : 0 < C := by positivity
  set δ : ℝ := min 1 (ε / (2 * C))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  set dx := x - x₀; set dy := y - y₀; set dw := dx - dy
  have hxy_sub : x - y = w₀ + dw := by simp only [w₀, dw, dx, dy]; abel
  have hnorm_four : ‖x - y‖ ^ 4 = (‖w₀‖ ^ 2 + 2 * ⟪w₀, dw⟫ + ‖dw‖ ^ 2) ^ 2 := by
    rw [show ‖x - y‖ ^ 4 = (‖x - y‖ ^ 2) ^ 2 by ring, hxy_sub, norm_add_sq_real]
  have hB_quad : dw.ofLp ⬝ᵥ (B *ᵥ dw.ofLp) =
      -(α * ‖w₀‖ ^ 2 * ‖dw‖ ^ 2 + 2 * α * ⟪w₀, dw⟫ ^ 2) := by
    rw [← Matrix.inner_toEuclideanCLM]
    have hone : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) dw = dw := by
      ext i; simp
    dsimp only [B]
    rw [map_neg, neg_apply, inner_neg_right,
      map_add, add_apply, inner_add_right,
      map_smul, smul_apply, inner_smul_right,
      map_smul, smul_apply, inner_smul_right,
      hone, vecMulVec_toEuclideanCLM, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm dw w₀]
    ring
  have hlin : ⟪p_x, dx⟫ + ⟪p_y, dy⟫ = -(α * ‖w₀‖ ^ 2 * ⟪w₀, dw⟫) := by
    dsimp only [p_x, p_y, dw]
    rw [inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    rw [show ⟪w₀, dx - dy⟫ = ⟪w₀, dx⟫ - ⟪w₀, dy⟫ from inner_sub_right w₀ dx dy]
    ring
  rw [hnorm_four, hB_quad, add_assoc _ ⟪p_x, dx⟫ ⟪p_y, dy⟫, hlin]
  have hrem_eq : -(α / 4) * (‖w₀‖ ^ 2 + 2 * ⟪w₀, dw⟫ + ‖dw‖ ^ 2) ^ 2 -
      (-(α / 4) * ‖w₀‖ ^ 4 + -(α * ‖w₀‖ ^ 2 * ⟪w₀, dw⟫) +
        (1 / 2 : ℝ) * -(α * ‖w₀‖ ^ 2 * ‖dw‖ ^ 2 + 2 * α * ⟪w₀, dw⟫ ^ 2)) =
      -(α / 4) * (4 * ⟪w₀, dw⟫ * ‖dw‖ ^ 2 + ‖dw‖ ^ 4) := by ring
  rw [hrem_eq, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hdw_le : ‖dw‖ ≤ 2 * δ := by
    have hdx_lt : ‖dx‖ < δ := by nlinarith [sq_nonneg ‖dx‖, sq_nonneg ‖dy‖, hδ]
    have hdy_lt : ‖dy‖ < δ := by nlinarith [sq_nonneg ‖dx‖, sq_nonneg ‖dy‖, hδ]
    exact (norm_sub_le dx dy).trans (by linarith)
  have hdw_sq : ‖dw‖ ^ 2 ≤ 2 * (‖dx‖ ^ 2 + ‖dy‖ ^ 2) := by
    have h1 : ‖dw‖ ≤ ‖dx‖ + ‖dy‖ := norm_sub_le dx dy
    nlinarith [norm_nonneg dw, norm_nonneg dx, norm_nonneg dy, sq_nonneg (‖dx‖ - ‖dy‖)]
  have h_in : |4 * ⟪w₀, dw⟫ * ‖dw‖ ^ 2 + ‖dw‖ ^ 4| ≤
      (4 * ‖w₀‖ * ‖dw‖ + ‖dw‖ ^ 2) * ‖dw‖ ^ 2 := by
    calc |4 * ⟪w₀, dw⟫ * ‖dw‖ ^ 2 + ‖dw‖ ^ 4|
        ≤ |4 * ⟪w₀, dw⟫ * ‖dw‖ ^ 2| + |‖dw‖ ^ 4| := abs_add_le _ _
      _ = 4 * |⟪w₀, dw⟫| * ‖dw‖ ^ 2 + ‖dw‖ ^ 2 * ‖dw‖ ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg ‖dw‖),
            abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]; ring
      _ ≤ 4 * (‖w₀‖ * ‖dw‖) * ‖dw‖ ^ 2 + ‖dw‖ ^ 2 * ‖dw‖ ^ 2 := by
          gcongr; exact abs_real_inner_le_norm w₀ dw
      _ = (4 * ‖w₀‖ * ‖dw‖ + ‖dw‖ ^ 2) * ‖dw‖ ^ 2 := by ring
  have h_coeff : α / 4 * (4 * ‖w₀‖ * ‖dw‖ + ‖dw‖ ^ 2) ≤ C * δ := by
    have h1 : 4 * ‖w₀‖ * ‖dw‖ + ‖dw‖ ^ 2 ≤ 4 * (2 * ‖w₀‖ + 1) * δ := by
      have hdw_lt2 : ‖dw‖ ≤ 2 := hdw_le.trans (by linarith [min_le_left (1 : ℝ) (ε / (2 * C))])
      have h2 : ‖dw‖ ^ 2 = ‖dw‖ * ‖dw‖ := sq _
      nlinarith [norm_nonneg w₀, norm_nonneg dw]
    calc α / 4 * (4 * ‖w₀‖ * ‖dw‖ + ‖dw‖ ^ 2)
        ≤ α / 4 * (4 * (2 * ‖w₀‖ + 1) * δ) := by gcongr
      _ = α * (2 * ‖w₀‖ + 1) * δ := by ring
      _ ≤ C * δ := mul_le_mul_of_nonneg_right
          (by linarith [show C = α * (2 * ‖w₀‖ + 1) + 1 from rfl])
          (le_min zero_le_one (div_nonneg hε.le (by positivity)))
  have hCδ : C * δ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans (by field_simp [hC.ne']; rfl)
  calc α / 4 * |4 * ⟪w₀, dw⟫ * ‖dw‖ ^ 2 + ‖dw‖ ^ 4|
      ≤ (α / 4 * (4 * ‖w₀‖ * ‖dw‖ + ‖dw‖ ^ 2)) * ‖dw‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left h_in (by positivity)).trans_eq (mul_assoc _ _ _).symm
    _ ≤ (C * δ) * (2 * (‖dx‖ ^ 2 + ‖dy‖ ^ 2)) :=
        mul_le_mul h_coeff hdw_sq (sq_nonneg _) (by positivity)
    _ ≤ (ε / 2) * (2 * (‖dx‖ ^ 2 + ‖dy‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right hCδ (by positivity)
    _ = ε * (‖dx‖ ^ 2 + ‖dy‖ ^ 2) := by ring

/-- Second-order parabolic Taylor upper bound for the doubling barrier test function. -/
theorem doubling_taylor_est {d : ℕ} {α β γ T : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (xk yk : EuclideanSpace ℝ (Fin d)) {tk sk : ℝ}
    (htk : tk < T) (hsk : sk < T) :
    let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ :=
      fun x y t s ↦ -(α / 4) * ‖x - y‖ ^ 4 - (α / 2) * (t - s) ^ 2 -
        (β / 2) * (t + s) - γ / (T - t) - γ / (T - s)
    let w₀ := xk - yk
    let p_x := -(α * ‖w₀‖ ^ 2) • w₀
    let p_y := (α * ‖w₀‖ ^ 2) • w₀
    let B : Matrix (Fin d) (Fin d) ℝ :=
      -((α * ‖w₀‖ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (2 * α) • Matrix.vecMulVec w₀.ofLp w₀.ofLp)
    let H := Matrix.fromBlocks B (-B) (-B) B
    let a_t := α * (sk - tk) - β / 2 - γ / (T - tk) ^ 2
    let a_s := α * (tk - sk) - β / 2 - γ / (T - sk) ^ 2
    ∀ ε > 0, ∃ δ > 0, ∀ x y t s, t ≤ tk → s ≤ sk →
      ‖x - xk‖ ^ 2 + ‖y - yk‖ ^ 2 < δ ^ 2 → (tk - t) + (sk - s) < δ →
        |φ x y t s - (φ xk yk tk sk + a_t * (t - tk) + a_s * (s - sk) +
          ⟪p_x, x - xk⟫ + ⟪p_y, y - yk⟫ +
          (1 / 2 : ℝ) * (Sum.elim (x - xk).ofLp (y - yk).ofLp ⬝ᵥ
            (H *ᵥ Sum.elim (x - xk).ofLp (y - yk).ofLp)))| ≤
          ε * ((tk - t) + (sk - s) + ‖x - xk‖ ^ 2 + ‖y - yk‖ ^ 2) := by
  intro φ w₀ p_x p_y B H a_t a_s ε hε
  obtain ⟨δx, hδx, hxt⟩ := quartic_taylor_est α hα.le xk yk ε hε
  obtain ⟨δt, hδt, htt⟩ := barrier_taylor_est htk hγ (ε / 2) (half_pos hε)
  obtain ⟨δs, hδs, hst⟩ := barrier_taylor_est hsk hγ (ε / 2) (half_pos hε)
  set δ := min (min δx (ε / (2 * α + 1))) (min δt δs)
  have hδ : 0 < δ := lt_min (lt_min hδx (div_pos hε (by positivity))) (lt_min hδt hδs)
  refine ⟨δ, hδ, fun x y t s htle hsle hdx hdt ↦ ?_⟩
  have hquad_sp := hxt x y
    (hdx.trans_le (sq_le_sq' (by linarith [hδ]) ((min_le_left _ _).trans (min_le_left _ _))))
  have hbt := htt t htle ((by linarith [sub_nonneg.mpr hsle] :
    tk - t ≤ (tk - t) + (sk - s)).trans_lt (hdt.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hbs := hst s hsle ((by linarith [sub_nonneg.mpr htle] :
    sk - s ≤ (tk - t) + (sk - s)).trans_lt (hdt.trans_le
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hts_rem : |-(α / 2) * (t - s) ^ 2 -
      (-(α / 2) * (tk - sk) ^ 2 + (α * (sk - tk)) * (t - tk) +
        (α * (tk - sk)) * (s - sk))| ≤ (ε / 2) * ((tk - t) + (sk - s)) := by
    have heq : -(α / 2) * (t - s) ^ 2 -
        (-(α / 2) * (tk - sk) ^ 2 + (α * (sk - tk)) * (t - tk) +
          (α * (tk - sk)) * (s - sk)) = -((α / 2) * ((t - tk) - (s - sk)) ^ 2) := by ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    have hsq : ((t - tk) - (s - sk)) ^ 2 ≤ ((tk - t) + (sk - s)) ^ 2 := by
      nlinarith [sub_nonneg.mpr htle, sub_nonneg.mpr hsle]
    have hdt_bd : (tk - t) + (sk - s) ≤ ε / (2 * α + 1) :=
      hdt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h1 : (α / 2) * ((tk - t) + (sk - s)) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hdt_bd (by positivity)).trans (by
        calc (α / 2) * (ε / (2 * α + 1)) = (α / (2 * α + 1)) * (ε / 2) := by ring
          _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
              ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
          _ = ε / 2 := one_mul _)
    calc (α / 2) * ((t - tk) - (s - sk)) ^ 2
        ≤ (α / 2) * ((tk - t) + (sk - s)) ^ 2 := by gcongr
      _ = ((α / 2) * ((tk - t) + (sk - s))) * ((tk - t) + (sk - s)) := by ring
      _ ≤ (ε / 2) * ((tk - t) + (sk - s)) :=
          mul_le_mul_of_nonneg_right h1 (add_nonneg (sub_nonneg.mpr htle) (sub_nonneg.mpr hsle))
  have hsplit : φ x y t s - (φ xk yk tk sk + a_t * (t - tk) + a_s * (s - sk) +
        ⟪p_x, x - xk⟫ + ⟪p_y, y - yk⟫ +
        (1 / 2 : ℝ) * (Sum.elim (x - xk).ofLp (y - yk).ofLp ⬝ᵥ
          (H *ᵥ Sum.elim (x - xk).ofLp (y - yk).ofLp))) =
      (-(α / 4) * ‖x - y‖ ^ 4 - (-(α / 4) * ‖w₀‖ ^ 4 + ⟪p_x, x - xk⟫ + ⟪p_y, y - yk⟫ +
        (1 / 2 : ℝ) * ((x - xk - (y - yk)).ofLp ⬝ᵥ (B *ᵥ (x - xk - (y - yk)).ofLp)))) +
      (-(α / 2) * (t - s) ^ 2 - (-(α / 2) * (tk - sk) ^ 2 + (α * (sk - tk)) * (t - tk) +
        (α * (tk - sk)) * (s - sk))) +
      (-(γ / (T - t)) - (-(γ / (T - tk)) + (-(γ / (T - tk) ^ 2)) * (t - tk))) +
      (-(γ / (T - s)) - (-(γ / (T - sk)) + (-(γ / (T - sk) ^ 2)) * (s - sk))) := by
    have hq := fromBlocks_anti_quad B (x - xk).ofLp (y - yk).ofLp
    change Sum.elim (x - xk).ofLp (y - yk).ofLp ⬝ᵥ
        (H *ᵥ Sum.elim (x - xk).ofLp (y - yk).ofLp) =
        (x - xk - (y - yk)).ofLp ⬝ᵥ (B *ᵥ (x - xk - (y - yk)).ofLp) at hq
    rw [hq]; dsimp only [φ, a_t, a_s, w₀]; ring
  rw [hsplit]
  have h1 := abs_add_le
    ((-(α / 4) * ‖x - y‖ ^ 4 - (-(α / 4) * ‖w₀‖ ^ 4 + ⟪p_x, x - xk⟫ + ⟪p_y, y - yk⟫ +
      (1 / 2 : ℝ) * ((x - xk - (y - yk)).ofLp ⬝ᵥ (B *ᵥ (x - xk - (y - yk)).ofLp)))) +
    (-(α / 2) * (t - s) ^ 2 - (-(α / 2) * (tk - sk) ^ 2 + (α * (sk - tk)) * (t - tk) +
      (α * (tk - sk)) * (s - sk))) +
    (-(γ / (T - t)) - (-(γ / (T - tk)) + (-(γ / (T - tk) ^ 2)) * (t - tk))))
    (-(γ / (T - s)) - (-(γ / (T - sk)) + (-(γ / (T - sk) ^ 2)) * (s - sk)))
  have h2 := abs_add_le
    ((-(α / 4) * ‖x - y‖ ^ 4 - (-(α / 4) * ‖w₀‖ ^ 4 + ⟪p_x, x - xk⟫ + ⟪p_y, y - yk⟫ +
      (1 / 2 : ℝ) * ((x - xk - (y - yk)).ofLp ⬝ᵥ (B *ᵥ (x - xk - (y - yk)).ofLp)))) +
    (-(α / 2) * (t - s) ^ 2 - (-(α / 2) * (tk - sk) ^ 2 + (α * (sk - tk)) * (t - tk) +
      (α * (tk - sk)) * (s - sk))))
    (-(γ / (T - t)) - (-(γ / (T - tk)) + (-(γ / (T - tk) ^ 2)) * (t - tk)))
  have h3 := abs_add_le
    (-(α / 4) * ‖x - y‖ ^ 4 - (-(α / 4) * ‖w₀‖ ^ 4 + ⟪p_x, x - xk⟫ + ⟪p_y, y - yk⟫ +
      (1 / 2 : ℝ) * ((x - xk - (y - yk)).ofLp ⬝ᵥ (B *ᵥ (x - xk - (y - yk)).ofLp))))
    (-(α / 2) * (t - s) ^ 2 - (-(α / 2) * (tk - sk) ^ 2 + (α * (sk - tk)) * (t - tk) +
      (α * (tk - sk)) * (s - sk)))
  linarith

/-- Sequence with `f(k)^m ≤ C / (k + 1)` tends to `0`. -/
theorem tendsto_zero_of_pow_le {f : ℕ → ℝ} {C : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hf_nn : ∀ k : ℕ, 0 ≤ f k) (hbd : ∀ k : ℕ, (f k) ^ m ≤ C / ((k : ℝ) + 1)) :
    Tendsto f atTop (𝓝 0) := by
  have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  have hzero : Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, one_mul] using
      (tendsto_const_nhds (x := C)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine (hzero.eventually (Iio_mem_nhds (pow_pos hε m))).mono fun k hk ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn k)]
  by_contra! hle
  have hpow : ε ^ m ≤ (f k) ^ m := by
    have h := pow_le_pow_left₀ hε.le hle ((m - 1) + 1)
    rwa [hm1] at h
  linarith [(hbd k).trans_lt hk]

/-- Existence of minimizers for the penalized variable-doubling function on compact cylinders. -/
theorem doubling_min_seq_exists {d : ℕ} {R T₁ T β γ : ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hv_lsc : LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hR : 0 ≤ R + 1) (hT₁ : 0 ≤ T₁) (hT₁_T : T₁ < T) (k : ℕ) :
    let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (R + 1)
    let S : Set ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ)) :=
      (K ×ˢ K) ×ˢ (Set.Icc 0 T₁ ×ˢ Set.Icc 0 T₁)
    let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ :=
      fun x y t s ↦ -(((k : ℝ) + 1) / 4) * ‖x - y‖ ^ 4 - (((k : ℝ) + 1) / 2) * (t - s) ^ 2 -
        (β / 2) * (t + s) - γ / (T - t) - γ / (T - s)
    ∃ z ∈ S, ∀ w ∈ S,
      v z.1.1 z.2.1 - u z.1.2 z.2.2 - φ z.1.1 z.1.2 z.2.1 z.2.2 ≤
        v w.1.1 w.2.1 - u w.1.2 w.2.2 - φ w.1.1 w.1.2 w.2.1 w.2.2 := by
  intro K S φ
  have hK_comp : IsCompact K := isCompact_closedBall 0 (R + 1)
  have hS_comp : IsCompact S := (hK_comp.prod hK_comp).prod (isCompact_Icc.prod isCompact_Icc)
  have hS_ne : S.Nonempty := ⟨((0, 0), (0, 0)),
    ⟨Metric.mem_closedBall_self hR, Metric.mem_closedBall_self hR⟩,
    ⟨⟨le_rfl, hT₁⟩, ⟨le_rfl, hT₁⟩⟩⟩
  have hv_comp : LowerSemicontinuousOn
      (fun w : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
        v w.1.1 w.2.1) S :=
    hv_lsc.comp (continuous_fst.fst.prodMk continuous_snd.fst).continuousOn
      fun _ ⟨_, ⟨ht1, _⟩, _⟩ ↦ ⟨trivial, ht1⟩
  have hu_comp : LowerSemicontinuousOn
      (fun w : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
        -u w.1.2 w.2.2) S :=
    (lowerSemicontinuousOn_neg_iff.mpr hu_usc).comp
      (continuous_fst.snd.prodMk continuous_snd.snd).continuousOn
      fun _ ⟨_, _, ⟨hs1, _⟩⟩ ↦ ⟨trivial, hs1⟩
  have hφ_cont : ContinuousOn
      (fun w : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
        -φ w.1.1 w.1.2 w.2.1 w.2.2) S := by
    have hc1 : ContinuousOn (fun w :
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
        (((k : ℝ) + 1) / 4) * ‖w.1.1 - w.1.2‖ ^ 4 +
          (((k : ℝ) + 1) / 2) * (w.2.1 - w.2.2) ^ 2 + (β / 2) * (w.2.1 + w.2.2)) S :=
      Continuous.continuousOn (by fun_prop)
    have hc2 : ContinuousOn (fun w :
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦ γ / (T - w.2.1)) S :=
      continuousOn_const.div (continuous_const.sub continuous_snd.fst).continuousOn
        fun _ ⟨_, ⟨_, ht2⟩, _⟩ ↦ sub_ne_zero.mpr (ht2.trans_lt hT₁_T).ne'
    have hc3 : ContinuousOn (fun w :
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦ γ / (T - w.2.2)) S :=
      continuousOn_const.div (continuous_const.sub continuous_snd.snd).continuousOn
        fun _ ⟨_, _, ⟨_, hs2⟩⟩ ↦ sub_ne_zero.mpr (hs2.trans_lt hT₁_T).ne'
    exact ((hc1.add hc2).add hc3).congr fun _ _ ↦ by simp only [Pi.add_apply, φ]; ring
  have hsum : LowerSemicontinuousOn
      (fun w : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
        v w.1.1 w.2.1 - u w.1.2 w.2.2 - φ w.1.1 w.1.2 w.2.1 w.2.2) S := by
    simpa only [sub_eq_add_neg] using (hv_comp.add hu_comp).add hφ_cont.lowerSemicontinuousOn
  exact hsum.exists_isMinOn hS_ne hS_comp

/-- Barrier growth forces minimizing times strictly below `T₁`. -/
theorem doubling_barrier_lt {t T₁ T m_v M_u v_val u_val neg_φ γ η₀ : ℝ}
    (ht : t ≤ T₁) (hm : m_v ≤ v_val) (hM : u_val ≤ M_u)
    (hle : v_val - u_val + neg_φ ≤ -(3 * η₀ / 4)) (hη : 0 < η₀)
    (hnonneg : 0 ≤ neg_φ - γ / (T - t)) (hbar : 1 ≤ m_v - M_u + γ / (T - T₁)) : t < T₁ := by
  by_contra! hge
  have hteq : t = T₁ := le_antisymm ht hge
  rw [hteq] at hnonneg
  linarith

end Papers.arxiv_2403_00358
