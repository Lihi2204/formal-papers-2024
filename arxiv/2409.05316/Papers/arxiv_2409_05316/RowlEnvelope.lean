module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Yukawa, "Continuous Relaxation of
   Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion", arXiv:2409.05316 (v1),
   https://arxiv.org/abs/2409.05316, DOI: https://doi.org/10.1109/OJSP.2025.3579646. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05316.RowlPenalty

/-!
# Weakly Convex Envelope and Relaxed Proximity Operator of the ROWL Penalty

This module formalizes the conjugate duality and $1$-weakly-convex envelope theory of Section IV-B
of Masahiro Yukawa, *"Continuous Relaxation of Discontinuous Shrinkage Operator: Proximal Inclusion
and Conversion"*, arXiv:2409.05316v1, under standard Lean axioms:

- **Explicit Fenchel conjugate** of $\Omega_{\mathbf{w}} + \frac{1}{2}\|\cdot\|^2$
  (`fenchelConjugate_rowlPenalty_add_halfNormSq`), properness of the conjugate, and
  $\Gamma_0(\mathbb{R}^2)$ membership of $\widetilde{\Omega}_{\mathbf{w}} + \frac{1}{2}\|\cdot\|^2$
  (`inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq`).
- **Proximity operator of the $1$-weakly-convex envelope**:
  $\mathbf{Prox}_{\widetilde{\Omega}_{\mathbf{w}}} = \mathsf{R}$
  (`proxSet_weaklyConvexEnv_rowlPenalty_eq`).
- **Exact three-piece closed form and continuity** of $\widetilde{\Omega}_{\mathbf{w}}$
  (`rowlEnvExact`, `continuous_rowlEnvExact`, `weaklyConvexEnv_rowlPenalty_eq_exact`), exact
  characterization of agreement with the two-piece display outside the diamond
  $|x_1| + |x_2| \ge w_2 - w_1$ (`weaklyConvexEnv_rowlPenalty_eq_paperDisplay_of_sum_ge`,
  `rowlEnvExact_eq_paperDisplay_iff`), and origin counterexamples
  (`weaklyConvexEnv_rowlPenalty_zero_ne_paperDisplay`, `weaklyConvexEnv_rowlPenalty_fig3_zero`).

## Main declarations

- `fenchelConjugate_rowlPenalty_add_halfNormSq`,
  `isProperPotential_fenchelConjugate_rowlPenalty`,
  `inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq`,
  `proxSet_weaklyConvexEnv_rowlPenalty_eq`
- `rowlMatrixC`, `rowlConeK1`, `rowlConeK2`, `vecAbsDec`, `rowlEnvPaperDisplay`, `rowlEnvExact`,
  `continuous_rowlEnvExact`, `weaklyConvexEnv_rowlPenalty_eq_exact`,
  `weaklyConvexEnv_rowlPenalty_eq_paperDisplay_of_sum_ge`, `rowlEnvExact_eq_paperDisplay_iff`,
  `weaklyConvexEnv_rowlPenalty_zero_ne_paperDisplay`, `weaklyConvexEnv_rowlPenalty_fig3_zero`

## Source correspondence

Read against `weaklyconvex.tex` (arXiv:2409.05316v1, lines
1450–1612): Eq. (16), $\mathsf{R} =
\mathbf{Prox}_{\widetilde{\Omega}_{\mathbf{w}}}$, and the unnumbered display for
$\widetilde{\Omega}_{\mathbf{w}}$ together with Figure 3.

## Formalization Notes

- Display formula for $\widetilde{\Omega}_{\mathbf{w}}$ (`weaklyconvex.tex`, lines 1548–1611,
  arXiv:2409.05316v1): the two-piece quadratic formula (`rowlEnvPaperDisplay`) agrees with
  $\widetilde{\Omega}_{\mathbf{w}}(\mathbf{x})$ if and only if $|x_1| + |x_2| \ge w_2 - w_1$
  (`weaklyConvexEnv_rowlPenalty_eq_paperDisplay_of_sum_ge`, `rowlEnvExact_eq_paperDisplay_iff`).
  Inside the diamond $|x_1| + |x_2| < w_2 - w_1$, the true envelope equals
  $w_1(|x_1| + |x_2|) + |x_1||x_2|$ (`rowlEnvExact`, `weaklyConvexEnv_rowlPenalty_eq_exact`). At
  $\mathbf{x} = \mathbf{0}$ for any $0 \le w_1 < w_2$, $\widetilde{\Omega}_{\mathbf{w}}(\mathbf{0})
  = 0$ (matching Figure 3a for $w_1 = 1, w_2 = 5$), whereas the two-piece display gives
  $-(w_2 - w_1)^2 / 4 < 0$ (`weaklyConvexEnv_rowlPenalty_zero_ne_paperDisplay`,
  `weaklyConvexEnv_rowlPenalty_fig3_zero`).
-/

public section

open Filter Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_05316

open TauCeti (decSort fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsProperPotential halfNormSq)

/-! ### 1. Explicit Fenchel conjugate and proximity operator of $\widetilde{\Omega}_{\mathbf{w}}$ -/

private noncomputable def rowlConjBranch1 (w : Fin 2 → ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖vecPosPart (vecAbs u - weightVec w)‖ ^ 2 / 2

private noncomputable def rowlConjBranch2 (w : Fin 2 → ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖vecPosPart (vecAbs u - weightSwap w)‖ ^ 2 / 2

private noncomputable def rowlConjReal (w : Fin 2 → ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (rowlConjBranch1 w u) (rowlConjBranch2 w u)

/-- **Explicit Fenchel conjugate of $\Omega_{\mathbf{w}} + \frac{1}{2}\|\cdot\|^2$**: for
$0 \le w_1 \le w_2$ and every $\mathbf{u} \in \mathbb{R}^2$,
$(\Omega_{\mathbf{w}} + \frac{1}{2}\|\cdot\|^2)^\star(\mathbf{u}) =
\max(\frac{1}{2}\|(|\mathbf{u}| - \mathbf{w})_+\|^2,
\frac{1}{2}\|(|\mathbf{u}| - \mathbf{w}_\downarrow)_+\|^2)$. -/
theorem fenchelConjugate_rowlPenalty_add_halfNormSq {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0)
    (hw : w 0 ≤ w 1) (u : EuclideanSpace ℝ (Fin 2)) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ rowlPenalty w y + halfNormSq y) u =
      ((max (‖vecPosPart (vecAbs u - weightVec w)‖ ^ 2 / 2)
        (‖vecPosPart (vecAbs u - weightSwap w)‖ ^ 2 / 2) : ℝ) : EReal) := by
  have hw1 : 0 ≤ w 1 := hw0.trans hw
  let g : EuclideanSpace ℝ (Fin 2) → EReal := fun y ↦ rowlPenalty w y + halfNormSq y
  set p₁ := vecPosPart (vecAbs u - weightVec w)
  set p₂ := vecPosPart (vecAbs u - weightSwap w)
  have hterm (y : EuclideanSpace ℝ (Fin 2)) :
      (innerₗ (EuclideanSpace ℝ (Fin 2)) y u : EReal) - g y =
        ((⟪hadamard (vecUnitSign u) y, vecAbs u⟫ -
          (rowlPenaltyReal w (hadamard (vecUnitSign u) y) +
            (2 : ℝ)⁻¹ * ‖hadamard (vecUnitSign u) y‖ ^ 2) : ℝ) : EReal) := by
    dsimp only [g]
    rw [innerₗ_apply_apply, rowlPenalty_apply, VariationalAnalysis.halfNormSq_apply,
      ← EReal.coe_add, ← EReal.coe_sub]
    congr 1
    rw [← hadamard_vecUnitSign_self_arg u, inner_hadamard_vecUnitSign,
      rowlPenaltyReal_hadamard_vecUnitSign, norm_hadamard_vecUnitSign]
  have hub (z : EuclideanSpace ℝ (Fin 2)) :
      ⟪z, vecAbs u⟫ - (rowlPenaltyReal w z + (2 : ℝ)⁻¹ * ‖z‖ ^ 2) ≤
        max (‖p₁‖ ^ 2 / 2) (‖p₂‖ ^ 2 / 2) := by
    have hrew : ⟪z, vecAbs u⟫ - (rowlPenaltyReal w z + (2 : ℝ)⁻¹ * ‖z‖ ^ 2) =
        (2 : ℝ)⁻¹ * ‖vecAbs u‖ ^ 2 - (rowlPenaltyReal w z + (2 : ℝ)⁻¹ * ‖vecAbs u - z‖ ^ 2) := by
      rw [norm_sub_sq_real, real_inner_comm]; ring
    rw [hrew, rowlPenaltyReal_fin2_eq_min hw, norm_sq_fin2 (vecAbs u - z)]
    rcases le_total (w 0 * |z 0| + w 1 * |z 1|) (w 1 * |z 0| + w 0 * |z 1|) with hmin | hmin
    · rw [min_eq_left hmin]
      have h0 := oneDim_abs_prox_strong_min hw0 (abs_nonneg (u 0)) (z 0)
      have h1 := oneDim_abs_prox_strong_min hw1 (abs_nonneg (u 1)) (z 1)
      have hsum : ‖vecAbs u‖ ^ 2 / 2 - ‖p₁‖ ^ 2 / 2 ≤
          w 0 * |z 0| + w 1 * |z 1| +
            (2 : ℝ)⁻¹ * ((vecAbs u - z) 0 ^ 2 + (vecAbs u - z) 1 ^ 2) := by
        rw [norm_sq_fin2 (vecAbs u), norm_sq_fin2 p₁]
        simp only [p₁, vecPosPart_apply, PiLp.sub_apply, vecAbs_apply, weightVec_zero_apply,
          weightVec_one_apply] at h0 h1 ⊢
        linarith [sq_nonneg (z 0 - max (|u 0| - w 0) 0), sq_nonneg (z 1 - max (|u 1| - w 1) 0)]
      exact (by linarith : _ ≤ ‖p₁‖ ^ 2 / 2).trans (le_max_left _ _)
    · rw [min_eq_right hmin]
      have h0 := oneDim_abs_prox_strong_min hw1 (abs_nonneg (u 0)) (z 0)
      have h1 := oneDim_abs_prox_strong_min hw0 (abs_nonneg (u 1)) (z 1)
      have hsum : ‖vecAbs u‖ ^ 2 / 2 - ‖p₂‖ ^ 2 / 2 ≤
          w 1 * |z 0| + w 0 * |z 1| +
            (2 : ℝ)⁻¹ * ((vecAbs u - z) 0 ^ 2 + (vecAbs u - z) 1 ^ 2) := by
        rw [norm_sq_fin2 (vecAbs u), norm_sq_fin2 p₂]
        simp only [p₂, vecPosPart_apply, PiLp.sub_apply, vecAbs_apply, weightSwap_zero_apply,
          weightSwap_one_apply] at h0 h1 ⊢
        linarith [sq_nonneg (z 0 - max (|u 0| - w 1) 0), sq_nonneg (z 1 - max (|u 1| - w 0) 0)]
      exact (by linarith : _ ≤ ‖p₂‖ ^ 2 / 2).trans (le_max_right _ _)
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun y ↦ ?_) ?_
  · rw [hterm y, EReal.coe_le_coe_iff]; exact hub _
  · have hp1_att : ‖p₁‖ ^ 2 / 2 ≤
        ⟪p₁, vecAbs u⟫ - (rowlPenaltyReal w p₁ + (2 : ℝ)⁻¹ * ‖p₁‖ ^ 2) := by
      have hrew : ⟪p₁, vecAbs u⟫ - (rowlPenaltyReal w p₁ + (2 : ℝ)⁻¹ * ‖p₁‖ ^ 2) =
          (2 : ℝ)⁻¹ * ‖vecAbs u‖ ^ 2 -
            (rowlPenaltyReal w p₁ + (2 : ℝ)⁻¹ * ‖vecAbs u - p₁‖ ^ 2) := by
        rw [norm_sub_sq_real, real_inner_comm]; ring
      rw [hrew, rowlPenaltyReal_fin2_eq_min hw, norm_sq_fin2 (vecAbs u), norm_sq_fin2 p₁,
        norm_sq_fin2 (vecAbs u - p₁)]
      have hle_min := min_le_left (w 0 * |p₁ 0| + w 1 * |p₁ 1|) (w 1 * |p₁ 0| + w 0 * |p₁ 1|)
      have h0 := oneDim_abs_prox_min_val (w 0) |u 0|
      have h1 := oneDim_abs_prox_min_val (w 1) |u 1|
      simp only [p₁, vecPosPart_apply, PiLp.sub_apply, vecAbs_apply, weightVec_zero_apply,
        weightVec_one_apply] at hle_min h0 h1 ⊢
      linarith
    have hp2_att : ‖p₂‖ ^ 2 / 2 ≤
        ⟪p₂, vecAbs u⟫ - (rowlPenaltyReal w p₂ + (2 : ℝ)⁻¹ * ‖p₂‖ ^ 2) := by
      have hrew : ⟪p₂, vecAbs u⟫ - (rowlPenaltyReal w p₂ + (2 : ℝ)⁻¹ * ‖p₂‖ ^ 2) =
          (2 : ℝ)⁻¹ * ‖vecAbs u‖ ^ 2 -
            (rowlPenaltyReal w p₂ + (2 : ℝ)⁻¹ * ‖vecAbs u - p₂‖ ^ 2) := by
        rw [norm_sub_sq_real, real_inner_comm]; ring
      rw [hrew, rowlPenaltyReal_fin2_eq_min hw, norm_sq_fin2 (vecAbs u), norm_sq_fin2 p₂,
        norm_sq_fin2 (vecAbs u - p₂)]
      have hle_min := min_le_right (w 0 * |p₂ 0| + w 1 * |p₂ 1|) (w 1 * |p₂ 0| + w 0 * |p₂ 1|)
      have h0 := oneDim_abs_prox_min_val (w 1) |u 0|
      have h1 := oneDim_abs_prox_min_val (w 0) |u 1|
      simp only [p₂, vecPosPart_apply, PiLp.sub_apply, vecAbs_apply, weightSwap_zero_apply,
        weightSwap_one_apply] at hle_min h0 h1 ⊢
      linarith
    rcases le_total (‖p₁‖ ^ 2 / 2) (‖p₂‖ ^ 2 / 2) with hm | hm
    · rw [max_eq_right hm]
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ _) g (hadamard (vecUnitSign u) p₂) u
      rw [hterm, hadamard_vecUnitSign_self] at hle
      exact (EReal.coe_le_coe_iff.mpr hp2_att).trans hle
    · rw [max_eq_left hm]
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ _) g (hadamard (vecUnitSign u) p₁) u
      rw [hterm, hadamard_vecUnitSign_self] at hle
      exact (EReal.coe_le_coe_iff.mpr hp1_att).trans hle

/-- Properness of $(\Omega_{\mathbf{w}} + \frac{1}{2}\|\cdot\|^2)^\star$ for $0 \le w_1 \le w_2$. -/
theorem isProperPotential_fenchelConjugate_rowlPenalty {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0)
    (hw : w 0 ≤ w 1) :
    IsProperPotential (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun y ↦ rowlPenalty w y + halfNormSq y)) := by
  have heq : fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun y ↦ rowlPenalty w y + halfNormSq y) = fun u ↦ (rowlConjReal w u : EReal) :=
    funext fun u ↦ fenchelConjugate_rowlPenalty_add_halfNormSq hw0 hw u
  rw [heq]
  exact VariationalAnalysis.isProperPotential_iff.mpr
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

/-- Membership $\widetilde{\Omega}_{\mathbf{w}} + \frac{1}{2}\|\cdot\|^2 \in
\Gamma_0(\mathbb{R}^2)$ for $0 \le w_1 \le w_2$. -/
theorem inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0)
    (hw : w 0 ≤ w 1) :
    InGamma0 (fun y ↦ weaklyConvexEnv (rowlPenalty w) y + halfNormSq y) :=
  inGamma0_weaklyConvexEnv_add_halfNormSq (isProperPotential_fenchelConjugate_rowlPenalty hw0 hw)

private lemma oneDim_posPart_sq_quad_bounds (r r' : ℝ) :
    0 ≤ (max r' 0) ^ 2 / 2 - (max r 0) ^ 2 / 2 - max r 0 * (r' - r) ∧
      (max r' 0) ^ 2 / 2 - (max r 0) ^ 2 / 2 - max r 0 * (r' - r) ≤ (r' - r) ^ 2 / 2 := by
  rcases le_total r 0 with hr | hr <;> rcases le_total r' 0 with hr' | hr'
  · rw [max_eq_right hr, max_eq_right hr']
    exact ⟨by ring_nf; rfl, by nlinarith [sq_nonneg (r' - r)]⟩
  · rw [max_eq_right hr, max_eq_left hr']; exact ⟨by nlinarith, by nlinarith⟩
  · rw [max_eq_left hr, max_eq_right hr']; exact ⟨by nlinarith, by nlinarith⟩
  · rw [max_eq_left hr, max_eq_left hr']; exact ⟨by nlinarith [sq_nonneg (r' - r)], by linarith⟩

private lemma oneDim_abs_posPart_sq_quad_bounds {α : ℝ} (hα : 0 ≤ α) (t t' : ℝ) :
    0 ≤ (max (|t'| - α) 0) ^ 2 / 2 - (max (|t| - α) 0) ^ 2 / 2 -
        (Real.sign t * max (|t| - α) 0) * (t' - t) ∧
      (max (|t'| - α) 0) ^ 2 / 2 - (max (|t| - α) 0) ^ 2 / 2 -
        (Real.sign t * max (|t| - α) 0) * (t' - t) ≤ (t' - t) ^ 2 := by
  have hq_decomp (s : ℝ) :
      (max (|s| - α) 0) ^ 2 / 2 = (max (s - α) 0) ^ 2 / 2 + (max (-s - α) 0) ^ 2 / 2 := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs, max_eq_right (by linarith : -s - α ≤ 0)]; ring
    · rw [abs_of_nonpos hs, max_eq_right (by linarith : s - α ≤ 0)]; ring
  have hd_decomp : Real.sign t * max (|t| - α) 0 = max (t - α) 0 - max (-t - α) 0 := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [Real.sign_of_neg ht, abs_of_neg ht, max_eq_right (by linarith : t - α ≤ 0)]; ring
    · rw [Real.sign_zero, max_eq_right (by linarith : (0 : ℝ) - α ≤ 0),
        max_eq_right (by linarith : -(0 : ℝ) - α ≤ 0)]; ring
    · rw [Real.sign_of_pos ht, abs_of_pos ht, max_eq_right (by linarith : -t - α ≤ 0)]; ring
  obtain ⟨h1_lo, h1_hi⟩ := oneDim_posPart_sq_quad_bounds (t - α) (t' - α)
  obtain ⟨h2_lo, h2_hi⟩ := oneDim_posPart_sq_quad_bounds (-t - α) (-t' - α)
  rw [hq_decomp t', hq_decomp t, hd_decomp]
  exact ⟨by linarith, by nlinarith⟩

private lemma branch_quad_bounds {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ‖vecPosPart (vecAbs y - vec2 a₀ a₁)‖ ^ 2 / 2 -
        ‖vecPosPart (vecAbs x - vec2 a₀ a₁)‖ ^ 2 / 2 -
        ⟪y - x, hadamard (vecSign x) (vecPosPart (vecAbs x - vec2 a₀ a₁))⟫ ∧
      ‖vecPosPart (vecAbs y - vec2 a₀ a₁)‖ ^ 2 / 2 -
        ‖vecPosPart (vecAbs x - vec2 a₀ a₁)‖ ^ 2 / 2 -
        ⟪y - x, hadamard (vecSign x) (vecPosPart (vecAbs x - vec2 a₀ a₁))⟫ ≤ ‖y - x‖ ^ 2 := by
  have hG (z : EuclideanSpace ℝ (Fin 2)) :
      ‖vecPosPart (vecAbs z - vec2 a₀ a₁)‖ ^ 2 / 2 =
        (max (|z 0| - a₀) 0) ^ 2 / 2 + (max (|z 1| - a₁) 0) ^ 2 / 2 := by
    rw [norm_sq_fin2]
    simp only [vecPosPart_apply, PiLp.sub_apply, vecAbs_apply, vec2_zero_apply, vec2_one_apply]
    ring
  have hin : ⟪y - x, hadamard (vecSign x) (vecPosPart (vecAbs x - vec2 a₀ a₁))⟫ =
      (Real.sign (x 0) * max (|x 0| - a₀) 0) * (y 0 - x 0) +
        (Real.sign (x 1) * max (|x 1| - a₁) 0) * (y 1 - x 1) := by
    rw [inner_fin2]; simp [mul_comm]
  obtain ⟨h0_lo, h0_hi⟩ := oneDim_abs_posPart_sq_quad_bounds ha₀ (x 0) (y 0)
  obtain ⟨h1_lo, h1_hi⟩ := oneDim_abs_posPart_sq_quad_bounds ha₁ (x 1) (y 1)
  rw [hG y, hG x, hin, norm_sq_fin2 (y - x)]
  simp only [PiLp.sub_apply] at h0_lo h0_hi h1_lo h1_hi ⊢
  exact ⟨by linarith, by linarith⟩

private lemma mem_segment_of_forall_inner_le_max {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b z : H} (h : ∀ v : H, ⟪v, z⟫ ≤ max ⟪v, a⟫ ⟪v, b⟫) :
    z ∈ segment ℝ a b := by
  set d : H := b - a
  have hbd : b = a + d := (add_sub_cancel a b).symm
  rcases eq_or_ne d 0 with hd0 | hd
  · have hab : b = a := sub_eq_zero.mp hd0
    have hz := h (z - a)
    rw [hab, max_self] at hz
    have h0 : ‖z - a‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq, inner_sub_right]; linarith
    have hza : z = a := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm h0 (sq_nonneg _))))
    rw [hza]; exact left_mem_segment ℝ a b
  · have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
    set lam : ℝ := ⟪z - a, d⟫ / ‖d‖ ^ 2
    set q : H := (1 - lam) • a + lam • b
    have hqa : q = a + lam • d := by dsimp [q, d]; rw [sub_smul, one_smul, smul_sub]; abel
    have horth : ⟪z - q, d⟫ = 0 := by
      rw [hqa, show z - (a + lam • d) = (z - a) - lam • d by abel, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      dsimp [lam]; field_simp [hd_pos.ne']; ring
    have heq_ab : ⟪z - q, b⟫ = ⟪z - q, a⟫ := by rw [hbd, inner_add_right, horth, add_zero]
    have hzq_eq : z = q := by
      have hz := h (z - q)
      rw [heq_ab, max_self] at hz
      have hqd : ⟪z - q, q⟫ = ⟪z - q, a⟫ :=
        calc ⟪z - q, q⟫ = ⟪z - q, a + lam • d⟫ := by rw [hqa]
          _ = ⟪z - q, a⟫ := by
            rw [inner_add_right, real_inner_smul_right, horth, mul_zero, add_zero]
      have h0 : ‖z - q‖ ^ 2 ≤ 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_right, hqd]; linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))
    have hlam_le : lam ≤ 1 := by
      have hz := h d
      rw [hzq_eq, hqa, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hbd, inner_add_right, real_inner_self_eq_norm_sq, max_eq_right (by linarith)] at hz
      exact le_of_mul_le_mul_right (by linarith) hd_pos
    have hlam_ge : 0 ≤ lam := by
      have hz := h (-d)
      rw [hzq_eq, hqa, inner_neg_left, inner_neg_left, inner_neg_left, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hbd, inner_add_right,
        real_inner_self_eq_norm_sq, max_eq_left (by linarith)] at hz
      exact nonneg_of_mul_nonneg_left (by linarith) hd_pos
    rw [hzq_eq, segment_eq_image]
    exact ⟨lam, ⟨hlam_ge, hlam_le⟩, rfl⟩

private lemma subdifferential_max_eq_left_of_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g₁ g₂ : H → ℝ} {x d₁ d₂ : H}
    (hb₁ : ∀ y, 0 ≤ g₁ y - g₁ x - ⟪y - x, d₁⟫ ∧ g₁ y - g₁ x - ⟪y - x, d₁⟫ ≤ ‖y - x‖ ^ 2)
    (hb₂ : ∀ y, 0 ≤ g₂ y - g₂ x - ⟪y - x, d₂⟫ ∧ g₂ y - g₂ x - ⟪y - x, d₂⟫ ≤ ‖y - x‖ ^ 2)
    (hgt : g₂ x < g₁ x) :
    subdifferential (innerₗ H) (fun u ↦ ((max (g₁ u) (g₂ u) : ℝ) : EReal)) x = {d₁} := by
  ext z; rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz y ↦ ?_⟩
  · have hv : ∀ v : H, ⟪v, z⟫ ≤ ⟪v, d₁⟫ := fun v ↦ by
      by_contra hnot; push Not at hnot
      set gap := g₁ x - g₂ x; have hgap : 0 < gap := sub_pos.mpr hgt
      set δ := ⟪v, z⟫ - ⟪v, d₁⟫; have hδ : 0 < δ := sub_pos.mpr hnot
      set M : ℝ := |⟪v, d₂ - d₁⟫| + ‖v‖ ^ 2 + 1
      have hM : 0 < 2 * M := by dsimp [M]; positivity
      have hV : 0 < 2 * (‖v‖ ^ 2 + 1) := by positivity
      set t : ℝ := min (δ / (2 * (‖v‖ ^ 2 + 1))) (gap / (2 * M))
      have ht : 0 < t := lt_min (div_pos hδ hV) (div_pos hgap hM)
      have hy := hz (x + t • v)
      rw [innerₗ_apply_apply, max_eq_left hgt.le, add_sub_cancel_left, real_inner_smul_left] at hy
      have h1_hi := (hb₁ (x + t • v)).2
      have h2_hi := (hb₂ (x + t • v)).2
      simp only [add_sub_cancel_left, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht.le,
        mul_pow] at h1_hi h2_hi
      have ht_b1 : t * (2 * (‖v‖ ^ 2 + 1)) ≤ δ := (le_div_iff₀ hV).mp (min_le_left _ _)
      have ht_b2 : t * (2 * M) ≤ gap := (le_div_iff₀ hM).mp (min_le_right _ _)
      have hin_diff : ⟪v, d₂⟫ - ⟪v, d₁⟫ ≤ M := by
        rw [← inner_sub_right (𝕜 := ℝ)]
        exact (le_abs_self _).trans (by dsimp [M]; linarith [sq_nonneg ‖v‖])
      have h2_bound : g₂ (x + t • v) ≤ g₁ x + t * ⟪v, d₁⟫ + t ^ 2 * ‖v‖ ^ 2 := by
        have ht_lin : t * (⟪v, d₂⟫ - ⟪v, d₁⟫) ≤ t * M := mul_le_mul_of_nonneg_left hin_diff ht.le
        have htM_pos : 0 ≤ t * M := mul_nonneg ht.le (by linarith)
        have hgap_def : gap = g₁ x - g₂ x := rfl
        linarith
      have h1_bound : g₁ (x + t • v) ≤ g₁ x + t * ⟪v, d₁⟫ + t ^ 2 * ‖v‖ ^ 2 := by linarith
      have hmax_le := hy.trans (max_le h1_bound h2_bound)
      have hδ_def : δ = ⟪v, z⟫ - ⟪v, d₁⟫ := rfl
      have hδ_le : δ ≤ t * ‖v‖ ^ 2 := le_of_mul_le_mul_left (by nlinarith) ht
      nlinarith [sq_nonneg ‖v‖]
    have h0 := hv (z - d₁)
    have hsq : ‖z - d₁‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq, inner_sub_right]; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · subst hz
    rw [innerₗ_apply_apply, max_eq_left hgt.le]
    linarith [(hb₁ y).1, le_max_left (g₁ y) (g₂ y)]

private lemma subdifferential_max_eq_segment_of_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g₁ g₂ : H → ℝ} {x d₁ d₂ : H}
    (hb₁ : ∀ y, 0 ≤ g₁ y - g₁ x - ⟪y - x, d₁⟫ ∧ g₁ y - g₁ x - ⟪y - x, d₁⟫ ≤ ‖y - x‖ ^ 2)
    (hb₂ : ∀ y, 0 ≤ g₂ y - g₂ x - ⟪y - x, d₂⟫ ∧ g₂ y - g₂ x - ⟪y - x, d₂⟫ ≤ ‖y - x‖ ^ 2)
    (heq : g₁ x = g₂ x) :
    subdifferential (innerₗ H) (fun u ↦ ((max (g₁ u) (g₂ u) : ℝ) : EReal)) x = segment ℝ d₁ d₂ := by
  have hd₁_mem :
      d₁ ∈ subdifferential (innerₗ H) (fun u ↦ ((max (g₁ u) (g₂ u) : ℝ) : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y; rw [innerₗ_apply_apply, heq, max_self]
    linarith [heq, (hb₁ y).1, le_max_left (g₁ y) (g₂ y)]
  have hd₂_mem :
      d₂ ∈ subdifferential (innerₗ H) (fun u ↦ ((max (g₁ u) (g₂ u) : ℝ) : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y; rw [innerₗ_apply_apply, heq, max_self]
    linarith [(hb₂ y).1, le_max_right (g₁ y) (g₂ y)]
  ext z; refine ⟨fun hz ↦ ?_, fun hz ↦
    (TauCeti.convex_subdifferential (innerₗ H) _ x).segment_subset hd₁_mem hd₂_mem hz⟩
  rw [TauCeti.mem_subdifferential_coe_iff] at hz
  refine mem_segment_of_forall_inner_le_max fun v ↦ ?_
  by_contra hnot; push Not at hnot
  set δ := ⟪v, z⟫ - max ⟪v, d₁⟫ ⟪v, d₂⟫; have hδ : 0 < δ := sub_pos.mpr hnot
  have hV : 0 < 2 * (‖v‖ ^ 2 + 1) := by positivity
  set t : ℝ := δ / (2 * (‖v‖ ^ 2 + 1))
  have ht : 0 < t := div_pos hδ hV
  have hy := hz (x + t • v)
  rw [innerₗ_apply_apply, heq, max_self, add_sub_cancel_left, real_inner_smul_left] at hy
  have h1_hi := (hb₁ (x + t • v)).2
  have h2_hi := (hb₂ (x + t • v)).2
  simp only [add_sub_cancel_left, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht.le,
    mul_pow] at h1_hi h2_hi
  have h1_bound : g₁ (x + t • v) ≤ g₂ x + t * max ⟪v, d₁⟫ ⟪v, d₂⟫ + t ^ 2 * ‖v‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le_max_left ⟪v, d₁⟫ ⟪v, d₂⟫) ht.le
    linarith
  have h2_bound : g₂ (x + t • v) ≤ g₂ x + t * max ⟪v, d₁⟫ ⟪v, d₂⟫ + t ^ 2 * ‖v‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le_max_right ⟪v, d₁⟫ ⟪v, d₂⟫) ht.le
    linarith
  have hmax_le := hy.trans (max_le h1_bound h2_bound)
  have hδ_le : δ ≤ t * ‖v‖ ^ 2 := le_of_mul_le_mul_left (by dsimp [δ]; nlinarith) ht
  have ht_eq : t * (2 * (‖v‖ ^ 2 + 1)) = δ := div_mul_cancel₀ δ hV.ne'
  nlinarith [sq_nonneg ‖v‖]

/-- **Proximity operator of the $1$-weakly-convex envelope $\widetilde{\Omega}_{\mathbf{w}}$**:
for $0 \le w_1 < w_2$ and every $\mathbf{x} \in \mathbb{R}^2$,
$\mathbf{Prox}_{\widetilde{\Omega}_{\mathbf{w}}}(\mathbf{x}) = \mathsf{R}(\mathbf{x})$. -/
theorem proxSet_weaklyConvexEnv_rowlPenalty_eq {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    proxSet (weaklyConvexEnv (rowlPenalty w)) x = rowlRelaxedOp w x := by
  have hw1 : 0 ≤ w 1 := hw0.trans hw.le
  have hg0 := inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq hw0 hw.le
  have hconj_eq : fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun y ↦ weaklyConvexEnv (rowlPenalty w) y + halfNormSq y) =
      fun u ↦ ((max (rowlConjBranch1 w u) (rowlConjBranch2 w u) : ℝ) : EReal) := by
    ext u; rw [funext (weaklyConvexEnv_add_halfNormSq (rowlPenalty w))]
    have h3 : fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (fun y ↦ rowlPenalty w y + halfNormSq y))) u =
        fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun y ↦ rowlPenalty w y + halfNormSq y) u := by
      simpa only [flip_innerₗ] using congrFun
        (TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate
          (innerₗ (EuclideanSpace ℝ (Fin 2))) (fun y ↦ rowlPenalty w y + halfNormSq y)) u
    rw [h3, fenchelConjugate_rowlPenalty_add_halfNormSq hw0 hw.le u]; rfl
  rw [congrFun (proxSet_eq_subdifferential_fenchelConjugate_add hg0) x, hconj_eq]
  set grad₁ := hadamard (vecSign x) (vecPosPart (vecAbs x - weightVec w))
  set grad₂ := hadamard (vecSign x) (vecPosPart (vecAbs x - weightSwap w))
  have hb₁ : ∀ y, 0 ≤ rowlConjBranch1 w y - rowlConjBranch1 w x - ⟪y - x, grad₁⟫ ∧
      rowlConjBranch1 w y - rowlConjBranch1 w x - ⟪y - x, grad₁⟫ ≤ ‖y - x‖ ^ 2 := fun y ↦ by
    simpa only [rowlConjBranch1, grad₁, weightVec_def] using branch_quad_bounds hw0 hw1 x y
  have hb₂ : ∀ y, 0 ≤ rowlConjBranch2 w y - rowlConjBranch2 w x - ⟪y - x, grad₂⟫ ∧
      rowlConjBranch2 w y - rowlConjBranch2 w x - ⟪y - x, grad₂⟫ ≤ ‖y - x‖ ^ 2 := fun y ↦ by
    simpa only [rowlConjBranch2, grad₂, weightSwap_def] using branch_quad_bounds hw1 hw0 x y
  have hb_diff : rowlConjBranch1 w x - rowlConjBranch2 w x =
      (2 : ℝ)⁻¹ * (((max (|x 0| - w 0) 0) ^ 2 - (max (|x 0| - w 1) 0) ^ 2) -
        ((max (|x 1| - w 0) 0) ^ 2 - (max (|x 1| - w 1) 0) ^ 2)) := by
    dsimp [rowlConjBranch1, rowlConjBranch2]; rw [norm_sq_fin2, norm_sq_fin2]
    simp only [vecPosPart_apply, PiLp.sub_apply, vecAbs_apply, weightVec_zero_apply,
      weightVec_one_apply, weightSwap_zero_apply, weightSwap_one_apply]; ring
  rw [rowlRelaxedOp_apply, rowlRelaxedOpPos_apply]
  split_ifs with hgt heq
  · simp only [vecAbs_apply] at hgt
    have hset_rhs : {hadamard (vecSign x) y | y ∈ ({vecPosPart (vecAbs x - weightVec w)} :
        Set (EuclideanSpace ℝ (Fin 2)))} = {grad₁} := by ext z; simp [grad₁, eq_comm]
    rw [hset_rhs]
    rcases le_or_gt |x 0| (w 0) with hxw | hxw
    · have hg10 : grad₁ = 0 := ext_fin2
        (by dsimp [grad₁]; simp [max_eq_right (by linarith : |x 0| - w 0 ≤ 0)])
        (by dsimp [grad₁]; simp [max_eq_right (by linarith : |x 1| - w 1 ≤ 0)])
      have hg20 : grad₂ = 0 := ext_fin2
        (by dsimp [grad₂]; simp [max_eq_right (by linarith : |x 0| - w 1 ≤ 0)])
        (by dsimp [grad₂]; simp [max_eq_right (by linarith : |x 1| - w 0 ≤ 0)])
      have hb_eq : rowlConjBranch1 w x = rowlConjBranch2 w x := by
        rw [show rowlConjBranch1 w x = 0 by
            dsimp [rowlConjBranch1]; rw [norm_sq_fin2]
            simp [max_eq_right (by linarith : |x 0| - w 0 ≤ 0),
              max_eq_right (by linarith : |x 1| - w 1 ≤ 0)],
          show rowlConjBranch2 w x = 0 by
            dsimp [rowlConjBranch2]; rw [norm_sq_fin2]
            simp [max_eq_right (by linarith : |x 0| - w 1 ≤ 0),
              max_eq_right (by linarith : |x 1| - w 0 ≤ 0)]]
      rw [subdifferential_max_eq_segment_of_eq hb₁ hb₂ hb_eq, hg10, hg20, segment_same]
    · exact subdifferential_max_eq_left_of_lt hb₁ hb₂
        (by linarith [hb_diff, sq_posPart_diff_lt_of_lt hw hgt hxw])
  · simp only [vecAbs_apply] at heq
    rw [closure_convexHull_pair_fin2]
    have hseg_img : {hadamard (vecSign x) y | y ∈ segment ℝ
        (vecPosPart (vecAbs x - weightVec w)) (vecPosPart (vecAbs x - weightSwap w))} =
        segment ℝ grad₁ grad₂ := by
      ext z; simp only [segment_eq_image, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨fun ⟨y, ⟨t, ht, hy⟩, hz⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, hz⟩ ↦
        ⟨(1 - t) • vecPosPart (vecAbs x - weightVec w) +
          t • vecPosPart (vecAbs x - weightSwap w), ⟨t, ht, rfl⟩, ?_⟩⟩
      · rw [← hz, ← hy]; refine ext_fin2 ?_ ?_ <;> (dsimp [grad₁, grad₂]; simp; ring)
      · rw [← hz]; refine ext_fin2 ?_ ?_ <;> (dsimp [grad₁, grad₂]; simp; ring)
    rw [hseg_img]
    exact subdifferential_max_eq_segment_of_eq hb₁ hb₂ (by rw [heq] at hb_diff; linarith)
  · simp only [vecAbs_apply] at hgt heq
    have hlt : |x 0| < |x 1| := lt_of_le_of_ne (not_lt.mp hgt) heq
    have hset_rhs : {hadamard (vecSign x) y | y ∈ ({vecPosPart (vecAbs x - weightSwap w)} :
        Set (EuclideanSpace ℝ (Fin 2)))} = {grad₂} := by ext z; simp [grad₂, eq_comm]
    rw [hset_rhs]
    rcases le_or_gt |x 1| (w 0) with hxw | hxw
    · have hg10 : grad₁ = 0 := ext_fin2
        (by dsimp [grad₁]; simp [max_eq_right (by linarith : |x 0| - w 0 ≤ 0)])
        (by dsimp [grad₁]; simp [max_eq_right (by linarith : |x 1| - w 1 ≤ 0)])
      have hg20 : grad₂ = 0 := ext_fin2
        (by dsimp [grad₂]; simp [max_eq_right (by linarith : |x 0| - w 1 ≤ 0)])
        (by dsimp [grad₂]; simp [max_eq_right (by linarith : |x 1| - w 0 ≤ 0)])
      have hb_eq : rowlConjBranch1 w x = rowlConjBranch2 w x := by
        rw [show rowlConjBranch1 w x = 0 by
            dsimp [rowlConjBranch1]; rw [norm_sq_fin2]
            simp [max_eq_right (by linarith : |x 0| - w 0 ≤ 0),
              max_eq_right (by linarith : |x 1| - w 1 ≤ 0)],
          show rowlConjBranch2 w x = 0 by
            dsimp [rowlConjBranch2]; rw [norm_sq_fin2]
            simp [max_eq_right (by linarith : |x 0| - w 1 ≤ 0),
              max_eq_right (by linarith : |x 1| - w 0 ≤ 0)]]
      rw [subdifferential_max_eq_segment_of_eq hb₁ hb₂ hb_eq, hg10, hg20, segment_same]
    · simp_rw [max_comm (rowlConjBranch1 w _) (rowlConjBranch2 w _)]
      exact subdifferential_max_eq_left_of_lt hb₂ hb₁
        (by linarith [hb_diff, sq_posPart_diff_lt_of_lt hw hlt hxw])

/-! ### 2. Exact three-piece envelope formula, continuity, and display discrepancy -/

/-- Orthogonal projection matrix operator
$\mathbf{C}\mathbf{v} = \frac{1}{2}\begin{bmatrix} 1 & -1 \\ -1 & 1 \end{bmatrix}\mathbf{v}$
onto $\mathrm{span}\{[1, -1]^\top\}$. -/
noncomputable def rowlMatrixC (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 ((v 0 - v 1) / 2) ((v 1 - v 0) / 2)

theorem rowlMatrixC_def :
    rowlMatrixC = fun v : EuclideanSpace ℝ (Fin 2) ↦ vec2 ((v 0 - v 1) / 2) ((v 1 - v 0) / 2) :=
  by rfl

@[simp, grind =]
theorem rowlMatrixC_zero_apply (v : EuclideanSpace ℝ (Fin 2)) :
    rowlMatrixC v 0 = (v 0 - v 1) / 2 := by simp [rowlMatrixC_def]

@[simp, grind =]
theorem rowlMatrixC_one_apply (v : EuclideanSpace ℝ (Fin 2)) :
    rowlMatrixC v 1 = (v 1 - v 0) / 2 := by simp [rowlMatrixC_def]

/-- Cone $\mathcal{K}_1 = \{\mathbf{z} \in \mathbb{R}_+^2 \mid z_1 \ge z_2 + w_2 - w_1\}$. -/
def rowlConeK1 (w : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 1 + w 1 - w 0 ≤ z 0}

theorem rowlConeK1_def (w : Fin 2 → ℝ) :
    rowlConeK1 w = {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 1 + w 1 - w 0 ≤ z 0} := by
  rfl

@[simp, grind =]
theorem mem_rowlConeK1_iff {w : Fin 2 → ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ rowlConeK1 w ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 1 + w 1 - w 0 ≤ z 0 := Iff.rfl

/-- Cone $\mathcal{K}_2 = \{\mathbf{z} \in \mathbb{R}_+^2 \mid z_2 \le z_1 < z_2 + w_2 - w_1\}$. -/
def rowlConeK2 (w : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 < z 1 + w 1 - w 0}

theorem rowlConeK2_def (w : Fin 2 → ℝ) :
    rowlConeK2 w = {z : EuclideanSpace ℝ (Fin 2) |
      0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 < z 1 + w 1 - w 0} := by rfl

@[simp, grind =]
theorem mem_rowlConeK2_iff {w : Fin 2 → ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ rowlConeK2 w ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 < z 1 + w 1 - w 0 := Iff.rfl

/-- Decreasingly sorted magnitude vector
$|\mathbf{x}|_\downarrow \in \mathbb{R}_{+\downarrow}^2$. -/
noncomputable def vecAbsDec (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (decSort fun j ↦ |x j|)

theorem vecAbsDec_def :
    vecAbsDec = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (decSort fun j ↦ |x j|) := by rfl

/-- Explicit planar coordinates of `vecAbsDec x`. -/
theorem vecAbsDec_eq_vec2 (x : EuclideanSpace ℝ (Fin 2)) :
    vecAbsDec x = vec2 (max |x 0| |x 1|) (min |x 0| |x 1|) := by
  have hfun : (fun j : Fin 2 ↦ |x j|) = ![|x 0|, |x 1|] := by ext j; fin_cases j <;> rfl
  refine ext_fin2 ?_ ?_ <;>
    (change decSort (fun j ↦ |x j|) _ = _; rw [hfun, TauCeti.decSort_fin2]; simp)

@[simp, grind =]
theorem vecAbsDec_zero_apply (x : EuclideanSpace ℝ (Fin 2)) : vecAbsDec x 0 = max |x 0| |x 1| := by
  rw [vecAbsDec_eq_vec2, vec2_zero_apply]

@[simp, grind =]
theorem vecAbsDec_one_apply (x : EuclideanSpace ℝ (Fin 2)) : vecAbsDec x 1 = min |x 0| |x 1| := by
  rw [vecAbsDec_eq_vec2, vec2_one_apply]

/-- Classical decidability of membership in the closed cone $\mathcal{K}_1$. -/
noncomputable instance instDecidableMemRowlConeK1 (w : Fin 2 → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : Decidable (z ∈ rowlConeK1 w) :=
  inferInstanceAs (Decidable (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 1 + w 1 - w 0 ≤ z 0))

/-- Two-piece quadratic display formula for $\widetilde{\Omega}_{\mathbf{w}}$ written in the
source paper over $\mathbb{R}_{+\downarrow}^2 = \mathcal{K}_1 \sqcup \mathcal{K}_2$. -/
noncomputable def rowlEnvPaperDisplay (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if vecAbsDec x ∈ rowlConeK1 w then ⟪weightVec w, vecAbsDec x⟫
  else ⟪weightVec w, vecAbsDec x⟫ -
    (2 : ℝ)⁻¹ * ⟪vecAbsDec x + weightVec w, rowlMatrixC (vecAbsDec x + weightVec w)⟫

theorem rowlEnvPaperDisplay_def (w : Fin 2 → ℝ) :
    rowlEnvPaperDisplay w = fun x : EuclideanSpace ℝ (Fin 2) ↦
      if vecAbsDec x ∈ rowlConeK1 w then ⟪weightVec w, vecAbsDec x⟫
      else ⟪weightVec w, vecAbsDec x⟫ -
        (2 : ℝ)⁻¹ * ⟪vecAbsDec x + weightVec w, rowlMatrixC (vecAbsDec x + weightVec w)⟫ := by rfl

@[simp, grind =]
theorem rowlEnvPaperDisplay_apply (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rowlEnvPaperDisplay w x =
      if vecAbsDec x ∈ rowlConeK1 w then ⟪weightVec w, vecAbsDec x⟫
      else ⟪weightVec w, vecAbsDec x⟫ -
        (2 : ℝ)⁻¹ * ⟪vecAbsDec x + weightVec w, rowlMatrixC (vecAbsDec x + weightVec w)⟫ := by rfl

/-- Explicit algebraic expansion of `rowlEnvPaperDisplay` in terms of $a = \max(|x_1|, |x_2|)$ and
$b = \min(|x_1|, |x_2|)$. -/
theorem rowlEnvPaperDisplay_eq_ite (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rowlEnvPaperDisplay w x =
      let a := max |x 0| |x 1|
      let b := min |x 0| |x 1|
      if w 1 - w 0 ≤ a - b then w 0 * a + w 1 * b
      else w 0 * a + w 1 * b - ((a - b) - (w 1 - w 0)) ^ 2 / 4 := by
  rw [rowlEnvPaperDisplay_apply]
  have ha : 0 ≤ max |x 0| |x 1| := le_max_of_le_left (abs_nonneg _)
  have hb : 0 ≤ min |x 0| |x 1| := le_min (abs_nonneg _) (abs_nonneg _)
  dsimp only
  split_ifs with h1 h2
  · simp [inner_fin2]
  · exfalso; rw [mem_rowlConeK1_iff] at h1
    simp only [vecAbsDec_zero_apply, vecAbsDec_one_apply] at h1; exact h2 (by linarith [h1.2.2])
  · exfalso; apply h1; rw [mem_rowlConeK1_iff]
    simp only [vecAbsDec_zero_apply, vecAbsDec_one_apply]; exact ⟨ha, hb, by linarith⟩
  · simp only [vecAbsDec_zero_apply, vecAbsDec_one_apply, inner_fin2, weightVec_zero_apply,
      weightVec_one_apply, PiLp.add_apply, rowlMatrixC_zero_apply, rowlMatrixC_one_apply]
    ring

/-- Exact three-piece closed form of the $1$-weakly-convex envelope
$\widetilde{\Omega}_{\mathbf{w}}(\mathbf{x})$ on $\mathbb{R}^2$. -/
noncomputable def rowlEnvExact (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let a := max |x 0| |x 1|
  let b := min |x 0| |x 1|
  if w 1 - w 0 ≤ a - b then w 0 * a + w 1 * b
  else if w 1 - w 0 ≤ a + b then w 0 * a + w 1 * b - ((a - b) - (w 1 - w 0)) ^ 2 / 4
  else w 0 * (a + b) + a * b

theorem rowlEnvExact_def (w : Fin 2 → ℝ) :
    rowlEnvExact w = fun x : EuclideanSpace ℝ (Fin 2) ↦
      let a := max |x 0| |x 1|
      let b := min |x 0| |x 1|
      if w 1 - w 0 ≤ a - b then w 0 * a + w 1 * b
      else if w 1 - w 0 ≤ a + b then w 0 * a + w 1 * b - ((a - b) - (w 1 - w 0)) ^ 2 / 4
      else w 0 * (a + b) + a * b := by rfl

@[simp, grind =]
theorem rowlEnvExact_apply (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rowlEnvExact w x =
      let a := max |x 0| |x 1|
      let b := min |x 0| |x 1|
      if w 1 - w 0 ≤ a - b then w 0 * a + w 1 * b
      else if w 1 - w 0 ≤ a + b then w 0 * a + w 1 * b - ((a - b) - (w 1 - w 0)) ^ 2 / 4
      else w 0 * (a + b) + a * b := by rfl

private lemma rowlEnvExact_eq_posPart_sq (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rowlEnvExact w x =
      let a := max |x 0| |x 1|
      let b := min |x 0| |x 1|
      w 0 * a + w 1 * b -
        ((max (w 1 - w 0 - (a - b)) 0) ^ 2 - (max (w 1 - w 0 - (a + b)) 0) ^ 2) / 4 := by
  rw [rowlEnvExact_apply]
  generalize ha_eq : max |x 0| |x 1| = a
  generalize hb_eq : min |x 0| |x 1| = b
  have hb : 0 ≤ b := hb_eq ▸ le_min (abs_nonneg _) (abs_nonneg _)
  dsimp only
  split_ifs with h1 h2
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring

/-- Continuity of `rowlEnvExact w` on $\mathbb{R}^2$. -/
theorem continuous_rowlEnvExact (w : Fin 2 → ℝ) : Continuous (rowlEnvExact w) := by
  rw [funext (rowlEnvExact_eq_posPart_sq w)]
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) :=
    continuous_abs.comp (PiLp.continuous_apply 2 _ 0)
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1|) :=
    continuous_abs.comp (PiLp.continuous_apply 2 _ 1)
  have ha : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ max |x 0| |x 1|) := hc0.max hc1
  have hb : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ min |x 0| |x 1|) := hc0.min hc1
  exact ((continuous_const.mul ha).add (continuous_const.mul hb)).sub
    ((((continuous_const.sub (ha.sub hb)).max continuous_const).pow 2 |>.sub
      (((continuous_const.sub (ha.add hb)).max continuous_const).pow 2)).div_const 4)

private lemma weaklyConvexEnv_inv_of_involutive_isometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {T : H → H} (hinv : ∀ z, T (T z) = z)
    (hnorm : ∀ z, ‖T z‖ = ‖z‖) (hinner : ∀ y z, ⟪T y, T z⟫ = ⟪y, z⟫)
    (hf : ∀ z, f (T z) = f z) (x : H) :
    weaklyConvexEnv f (T x) = weaklyConvexEnv f x := by
  have hconj_inv {g : H → EReal} (hg : ∀ z, g (T z) = g z) (u : H) :
      fenchelConjugate (innerₗ H) g (T u) = fenchelConjugate (innerₗ H) g u := by
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun y ↦ ?_)
      (TauCeti.fenchelConjugate_le _ fun y ↦ ?_)
    · have hle := TauCeti.sub_le_fenchelConjugate (innerₗ H) g (T y) u
      simp only [innerₗ_apply_apply] at hle ⊢
      rwa [← hinner (T y) u, hinv y, hg y] at hle
    · have hle := TauCeti.sub_le_fenchelConjugate (innerₗ H) g (T y) (T u)
      simp only [innerₗ_apply_apply] at hle ⊢
      rwa [hinner y u, hg y] at hle
  have hg_inv (z : H) : f (T z) + halfNormSq (T z) = f z + halfNormSq z := by
    rw [hf z, VariationalAnalysis.halfNormSq_apply, VariationalAnalysis.halfNormSq_apply, hnorm z]
  rw [weaklyConvexEnv_apply, weaklyConvexEnv_apply,
    hconj_inv (fun u ↦ hconj_inv hg_inv u) x, VariationalAnalysis.halfNormSq_apply,
    VariationalAnalysis.halfNormSq_apply, hnorm x]

/-- **Exact three-piece formula for the $1$-weakly-convex envelope
$\widetilde{\Omega}_{\mathbf{w}}$**: for $0 \le w_1 < w_2$ and every
$\mathbf{x} \in \mathbb{R}^2$,
$\widetilde{\Omega}_{\mathbf{w}}(\mathbf{x}) = (\mathrm{rowlEnvExact}\,\mathbf{w}\,\mathbf{x} :
\overline{\mathbb{R}})$. -/
theorem weaklyConvexEnv_rowlPenalty_eq_exact {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    weaklyConvexEnv (rowlPenalty w) x = (rowlEnvExact w x : EReal) := by
  have hg0 := inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq hw0 hw.le
  let ψ : EuclideanSpace ℝ (Fin 2) → EReal :=
    fenchelConjugate (innerₗ _) (fun y ↦ rowlPenalty w y + halfNormSq y)
  have hψ_val (u : EuclideanSpace ℝ (Fin 2)) : ψ u = (rowlConjReal w u : EReal) :=
    fenchelConjugate_rowlPenalty_add_halfNormSq hw0 hw.le u
  have hsub_eq (u : EuclideanSpace ℝ (Fin 2)) :
      subdifferential (innerₗ _) ψ u = rowlRelaxedOp w u := by
    have h3 : fenchelConjugate (innerₗ _)
        (fun y ↦ weaklyConvexEnv (rowlPenalty w) y + halfNormSq y) = ψ := by
      ext v; rw [funext (weaklyConvexEnv_add_halfNormSq (rowlPenalty w))]
      simpa only [ψ, flip_innerₗ] using congrFun
        (TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate (innerₗ _)
          (fun y ↦ rowlPenalty w y + halfNormSq y)) v
    rw [← h3, ← congrFun (proxSet_eq_subdifferential_fenchelConjugate_add hg0) u,
      proxSet_weaklyConvexEnv_rowlPenalty_eq hw0 hw u]
  have hfy {z u : EuclideanSpace ℝ (Fin 2)} (hzu : z ∈ rowlRelaxedOp w u) :
      weaklyConvexEnv (rowlPenalty w) z =
        ((⟪u, z⟫ - rowlConjReal w u - ‖z‖ ^ 2 / 2 : ℝ) : EReal) := by
    rw [← hsub_eq u] at hzu
    rw [weaklyConvexEnv_apply]
    change fenchelConjugate (innerₗ _) ψ z - halfNormSq z = _
    rw [TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ _) hzu]
    simp only [innerₗ_apply_apply]
    rw [hψ_val u, VariationalAnalysis.halfNormSq_apply, ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1; ring
  have hordered : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      weaklyConvexEnv (rowlPenalty w) (vec2 a b) = (rowlEnvExact w (vec2 a b) : EReal) := by
    intro a b hb hba
    have ha : 0 ≤ a := hb.trans hba
    have hexact : rowlEnvExact w (vec2 a b) =
        if w 1 - w 0 ≤ a - b then w 0 * a + w 1 * b
        else if w 1 - w 0 ≤ a + b then w 0 * a + w 1 * b - ((a - b) - (w 1 - w 0)) ^ 2 / 4
        else w 0 * (a + b) + a * b := by
      rw [rowlEnvExact_apply]
      simp [abs_of_nonneg ha, abs_of_nonneg hb, max_eq_left hba, min_eq_right hba]
    rw [hexact]
    split_ifs with h1 h2
    · let u := vec2 (a + w 0) (b + w 1)
      have hu0 : 0 ≤ u 0 := by simp [u]; linarith
      have hu1 : 0 < u 1 := by simp [u]; linarith
      have hu_ge : u 1 ≤ u 0 := by simp [u]; linarith
      have habs_u : vecAbs u = u :=
        ext_fin2 (by simp [abs_of_nonneg hu0]) (by simp [abs_of_nonneg hu1.le])
      have hp1 : vecPosPart (u - weightVec w) = vec2 a b :=
        ext_fin2 (by simp [u, max_eq_left ha]) (by simp [u, max_eq_left hb])
      have hmem : vec2 a b ∈ rowlRelaxedOp w u := by
        rw [rowlRelaxedOp_apply]
        refine ⟨vec2 a b, ?_, ext_fin2 ?_ (by simp [Real.sign_of_pos hu1])⟩
        · rw [habs_u, rowlRelaxedOpPos_apply]
          split_ifs with hgt heq
          · simp [hp1]
          · rw [closure_convexHull_pair_fin2, hp1]; exact left_mem_segment _ _ _
          · exfalso; exact heq (le_antisymm (not_lt.mp hgt) hu_ge)
        · simp only [hadamard_apply, vecSign_apply, vec2_zero_apply]
          rcases eq_or_lt_of_le hu0 with h0 | h0
          · have ha0 : a = 0 := by simp [u] at h0; linarith
            simp [ha0]
          · simp [Real.sign_of_pos h0]
      have hconj_u : rowlConjReal w u = (a ^ 2 + b ^ 2) / 2 := by
        dsimp [rowlConjReal, rowlConjBranch1, rowlConjBranch2]
        have hb2_le : ‖vecPosPart (vecAbs u - weightSwap w)‖ ^ 2 ≤
            ‖vecPosPart (vecAbs u - weightVec w)‖ ^ 2 := by
          rw [norm_sq_fin2, norm_sq_fin2]
          simp only [vecPosPart_apply, PiLp.sub_apply, vecAbs_apply, weightVec_zero_apply,
            weightVec_one_apply, weightSwap_zero_apply, weightSwap_one_apply,
            abs_of_nonneg hu0, abs_of_nonneg hu1.le]
          linarith [sq_posPart_diff_le_of_le hw hu_ge]
        rw [max_eq_left (div_le_div_of_nonneg_right hb2_le zero_le_two), habs_u, hp1, norm_sq_vec2]
      rw [hfy hmem, hconj_u, inner_fin2, norm_sq_vec2]; congr 1; simp [u]; ring
    · set m : ℝ := (a + b + w 0 + w 1) / 2
      have hm_w1 : w 1 ≤ m := by dsimp [m]; linarith
      have hm_pos : 0 < m := lt_of_lt_of_le (lt_of_le_of_lt hw0 hw) hm_w1
      let u := vec2 m m
      have habs_u : vecAbs u = u :=
        ext_fin2 (by simp [u, abs_of_pos hm_pos]) (by simp [u, abs_of_pos hm_pos])
      have hp1 : vecPosPart (u - weightVec w) = vec2 (m - w 0) (m - w 1) :=
        ext_fin2 (by simp [u, max_eq_left (by linarith : 0 ≤ m - w 0)])
          (by simp [u, max_eq_left (sub_nonneg.mpr hm_w1)])
      have hp2 : vecPosPart (u - weightSwap w) = vec2 (m - w 1) (m - w 0) :=
        ext_fin2 (by simp [u, max_eq_left (sub_nonneg.mpr hm_w1)])
          (by simp [u, max_eq_left (by linarith : 0 ≤ m - w 0)])
      have hmem : vec2 a b ∈ rowlRelaxedOp w u := by
        rw [rowlRelaxedOp_apply]
        refine ⟨vec2 a b, ?_, ext_fin2 (by simp [u, Real.sign_of_pos hm_pos])
          (by simp [u, Real.sign_of_pos hm_pos])⟩
        rw [habs_u, rowlRelaxedOpPos_of_eq (by simp [u]), hp1, hp2, segment_eq_image]
        set t : ℝ := ((w 1 - w 0) - (a - b)) / (2 * (w 1 - w 0))
        have hdw : 0 < 2 * (w 1 - w 0) := by linarith
        refine ⟨t, ⟨div_nonneg (by linarith) hdw.le, (div_le_one hdw).mpr (by linarith)⟩, ?_⟩
        refine ext_fin2 ?_ ?_ <;> (simp [t, m]; field_simp [hdw.ne', (sub_pos.mpr hw).ne']; ring)
      have hconj_u : rowlConjReal w u = ((m - w 0) ^ 2 + (m - w 1) ^ 2) / 2 := by
        dsimp [rowlConjReal, rowlConjBranch1, rowlConjBranch2]
        rw [habs_u, hp1, hp2, norm_sq_vec2, norm_sq_vec2, add_comm ((m - w 1) ^ 2), max_self]
      rw [hfy hmem, hconj_u, inner_fin2, norm_sq_vec2]; congr 1; simp [u, m]; ring
    · set m : ℝ := a + b + w 0
      have hm_nn : 0 ≤ m := by dsimp [m]; linarith
      let u := vec2 m m
      have habs_u : vecAbs u = u :=
        ext_fin2 (by simp [u, abs_of_nonneg hm_nn]) (by simp [u, abs_of_nonneg hm_nn])
      have hp1 : vecPosPart (u - weightVec w) = vec2 (a + b) 0 :=
        ext_fin2 (by simp [u, m, max_eq_left (add_nonneg ha hb)])
          (by simp [u, max_eq_right (by dsimp [m]; linarith : m - w 1 ≤ 0)])
      have hp2 : vecPosPart (u - weightSwap w) = vec2 0 (a + b) :=
        ext_fin2 (by simp [u, max_eq_right (by dsimp [m]; linarith : m - w 1 ≤ 0)])
          (by simp [u, m, max_eq_left (add_nonneg ha hb)])
      have hmem : vec2 a b ∈ rowlRelaxedOp w u := by
        rw [rowlRelaxedOp_apply]
        refine ⟨vec2 a b, ?_, ?_⟩
        · rw [habs_u, rowlRelaxedOpPos_of_eq (by simp [u]), hp1, hp2, segment_eq_image]
          rcases eq_or_lt_of_le (add_nonneg ha hb) with hsum0 | hsum_pos
          · exact ⟨0, ⟨le_rfl, zero_le_one⟩,
              by simp [show a = 0 by linarith, show b = 0 by linarith]⟩
          · refine ⟨b / (a + b), ⟨div_nonneg hb hsum_pos.le,
              (div_le_one hsum_pos).mpr (by linarith)⟩, ?_⟩
            refine ext_fin2 ?_ ?_
            · simp; field_simp [hsum_pos.ne']; ring
            · simp; field_simp [hsum_pos.ne']
        · rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
          · have ha0 : a = 0 := by dsimp [m] at hm0; linarith
            have hb0 : b = 0 := by dsimp [m] at hm0; linarith
            exact ext_fin2 (by simp [ha0]) (by simp [hb0])
          · exact ext_fin2 (by simp [u, Real.sign_of_pos hm_pos])
              (by simp [u, Real.sign_of_pos hm_pos])
      have hconj_u : rowlConjReal w u = (a + b) ^ 2 / 2 := by
        dsimp [rowlConjReal, rowlConjBranch1, rowlConjBranch2]
        rw [habs_u, hp1, hp2, norm_sq_vec2, norm_sq_vec2]; simp
      rw [hfy hmem, hconj_u, inner_fin2, norm_sq_vec2]; congr 1; simp [u, m]; ring
  have hsign_inv : weaklyConvexEnv (rowlPenalty w) (vecAbs x) =
      weaklyConvexEnv (rowlPenalty w) x := by
    rw [← hadamard_vecUnitSign_self_arg x]
    exact weaklyConvexEnv_inv_of_involutive_isometry (hadamard_vecUnitSign_self x)
      (norm_hadamard_vecUnitSign x) (inner_hadamard_vecUnitSign x)
      (fun z ↦ by rw [rowlPenalty_apply, rowlPenalty_apply, rowlPenaltyReal_hadamard_vecUnitSign]) x
  have hswap_inv (z : EuclideanSpace ℝ (Fin 2)) :
      weaklyConvexEnv (rowlPenalty w) (coordSwap z) = weaklyConvexEnv (rowlPenalty w) z :=
    weaklyConvexEnv_inv_of_involutive_isometry coordSwap_coordSwap
      (fun y ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [norm_sq_fin2, norm_sq_fin2]; simp [add_comm]))
      (fun y v ↦ by rw [inner_fin2, inner_fin2]; simp [add_comm])
      (fun y ↦ by rw [rowlPenalty_apply, rowlPenalty_apply, rowlPenaltyReal_coordSwap]) z
  rw [← hsign_inv]
  rcases le_total |x 1| |x 0| with hge | hle
  · rw [show vecAbs x = vec2 |x 0| |x 1| from ext_fin2 (by simp) (by simp),
      hordered |x 0| |x 1| (abs_nonneg _) hge]
    congr 1; simp [rowlEnvExact_apply]
  · rw [← hswap_inv (vecAbs x),
      show coordSwap (vecAbs x) = vec2 |x 1| |x 0| from ext_fin2 (by simp) (by simp),
      hordered |x 1| |x 0| (abs_nonneg _) hle]
    congr 1; simp [rowlEnvExact_apply, max_comm, min_comm]

/-- Algebraic difference identity between `rowlEnvExact` and `rowlEnvPaperDisplay`. -/
theorem rowlEnvExact_sub_paperDisplay (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rowlEnvExact w x - rowlEnvPaperDisplay w x =
      if w 1 - w 0 ≤ |x 0| + |x 1| then 0
      else ((w 1 - w 0) - (|x 0| + |x 1|)) ^ 2 / 4 := by
  rw [rowlEnvExact_apply, rowlEnvPaperDisplay_eq_ite]
  dsimp only
  rcases le_total |x 0| |x 1| with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm |x 1| |x 0|]
    split_ifs with h1 h2 <;> [ring; linarith [abs_nonneg (x 0)]; ring; ring]
  · rw [max_eq_left h, min_eq_right h]
    split_ifs with h1 h2 <;> [ring; linarith [abs_nonneg (x 1)]; ring; ring]

/-- **Agreement of $\widetilde{\Omega}_{\mathbf{w}}$ with the paper's two-piece display outside
the diamond**: whenever $|x_1| + |x_2| \ge w_2 - w_1$ and $0 \le w_1 < w_2$,
$\widetilde{\Omega}_{\mathbf{w}}(\mathbf{x}) = (\mathrm{rowlEnvPaperDisplay}\,\mathbf{w}\,\mathbf{x}
: \overline{\mathbb{R}})$. -/
theorem weaklyConvexEnv_rowlPenalty_eq_paperDisplay_of_sum_ge {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0)
    (hw : w 0 < w 1) {x : EuclideanSpace ℝ (Fin 2)} (hsum : w 1 - w 0 ≤ |x 0| + |x 1|) :
    weaklyConvexEnv (rowlPenalty w) x = (rowlEnvPaperDisplay w x : EReal) := by
  rw [weaklyConvexEnv_rowlPenalty_eq_exact hw0 hw, EReal.coe_eq_coe_iff]
  have h := rowlEnvExact_sub_paperDisplay w x
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd hsum hc] at h; linarith

/-- Exact domain of agreement: `rowlEnvExact w x = rowlEnvPaperDisplay w x` holds if and only if
$w_2 - w_1 \le |x_1| + |x_2|$. -/
theorem rowlEnvExact_eq_paperDisplay_iff {w : Fin 2 → ℝ} (x : EuclideanSpace ℝ (Fin 2)) :
    rowlEnvExact w x = rowlEnvPaperDisplay w x ↔ w 1 - w 0 ≤ |x 0| + |x 1| := by
  have h := rowlEnvExact_sub_paperDisplay w x
  refine ⟨fun heq ↦ ?_, fun hle ↦ by
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hle hc] at h; linarith⟩
  by_contra hlt; push Not at hlt
  rw [heq, sub_self, ite_eq_right_iff.mpr fun hc ↦ absurd hc hlt.not_ge] at h
  have hpos : 0 < ((w 1 - w 0) - (|x 0| + |x 1|)) ^ 2 / 4 :=
    div_pos (sq_pos_of_pos (sub_pos.mpr hlt)) (by norm_num)
  linarith

/-- **Origin counterexample for the two-piece envelope display**: for all $0 \le w_1 < w_2$,
$\widetilde{\Omega}_{\mathbf{w}}(\mathbf{0}) = 0$, whereas `rowlEnvPaperDisplay w 0` equals
$-(w_2 - w_1)^2 / 4 < 0$. -/
theorem weaklyConvexEnv_rowlPenalty_zero_ne_paperDisplay {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0)
    (hw : w 0 < w 1) :
    weaklyConvexEnv (rowlPenalty w) 0 = 0 ∧
      rowlEnvPaperDisplay w 0 = -(w 1 - w 0) ^ 2 / 4 ∧
      rowlEnvPaperDisplay w 0 < 0 ∧
      weaklyConvexEnv (rowlPenalty w) 0 ≠ (rowlEnvPaperDisplay w 0 : EReal) := by
  have hnot : ¬ w 1 - w 0 ≤ 0 := by linarith
  have henv0 : weaklyConvexEnv (rowlPenalty w) 0 = 0 := by
    rw [weaklyConvexEnv_rowlPenalty_eq_exact hw0 hw, rowlEnvExact_apply]
    simp only [PiLp.zero_apply, abs_zero, max_self, min_self, sub_self, add_zero, mul_zero]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      EReal.coe_zero]
  have hdisp0 : rowlEnvPaperDisplay w 0 = -(w 1 - w 0) ^ 2 / 4 := by
    rw [rowlEnvPaperDisplay_eq_ite]
    simp only [PiLp.zero_apply, abs_zero, max_self, min_self, sub_self, mul_zero, add_zero]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; ring
  have hlt0 : rowlEnvPaperDisplay w 0 < 0 := by
    rw [hdisp0]; have : 0 < (w 1 - w 0) ^ 2 := sq_pos_of_pos (sub_pos.mpr hw); linarith
  refine ⟨henv0, hdisp0, hlt0, ?_⟩
  rw [henv0, ← EReal.coe_zero, ne_eq, EReal.coe_eq_coe_iff]
  exact hlt0.ne'

/-- Concrete specialization to the parameter vector $\mathbf{w} = [1, 5]^\top$:
$\widetilde{\Omega}_{[1, 5]}(\mathbf{0}) = 0 \ne -4 =
\mathrm{rowlEnvPaperDisplay}\,[1, 5]\,\mathbf{0}$. -/
theorem weaklyConvexEnv_rowlPenalty_fig3_zero :
    weaklyConvexEnv (rowlPenalty ![1, 5]) 0 = 0 ∧
      rowlEnvPaperDisplay ![1, 5] 0 = -4 ∧
      weaklyConvexEnv (rowlPenalty ![1, 5]) 0 ≠ (rowlEnvPaperDisplay ![1, 5] 0 : EReal) := by
  obtain ⟨h0, hdisp, _, hne⟩ :=
    weaklyConvexEnv_rowlPenalty_zero_ne_paperDisplay (w := ![1, 5]) (by norm_num) (by norm_num)
  exact ⟨h0, by rw [hdisp]; norm_num, hne⟩

end Papers.arxiv_2409_05316
