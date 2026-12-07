module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Lei Xin, Shreyas
   Sundaram, "Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine
   Adversaries", arXiv:2403.06502 (v2), https://arxiv.org/abs/2403.06502v2, DOI:
   https://doi.org/10.1109/TSIPN.2024.3379844. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06502.TrueSolution
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Gradient Step Distance Bounds and Auxiliary Quadratic Margins

This module formalizes the one-step gradient descent distance analysis of Kuwaranancharoen, Xin,
and Sundaram (`arXiv:2403.06502v2`) in all three radial regimes relative to `y[∞]`:

1. Auxiliary quantities `Δ_i(p, l)` (`deltaAux`), `Γ_i(p, l)` (`gammaFn`), quadratic roots
   `a_i^±` (`quadCoeffPlus`, `quadCoeffMinus`), linear margin `b_i` (`linearMargin`), and
   subgradient lower bound `L̲_i := ε / δ` (`underL`).
2. Case 1 (`grad_update_case_one`): ball preservation for `‖z_i[k] - y[∞]‖ ≤ Rmax`.
3. One-step squared distance descent (`grad_update_decrease_sq`) outside `R̃_i + δ_i`.
4. Elementary algebraic concavity of `p ↦ √(p^2 - R^2)` on `[R, ∞)` (`sqrtConcave`), yielding
   the endpoint maximum bound `gammaFn_le_max_endpoints` and Case 2 (`grad_update_case_two`).
5. Strict monotonicity and lower bound (`deltaAux_lower_bound`) outside the convergence ball `s*`.

## Main declarations

- `Papers.arxiv_2403_06502.deltaAux`, `Papers.arxiv_2403_06502.gammaFn`,
  `Papers.arxiv_2403_06502.quadCoeffPlus`, `Papers.arxiv_2403_06502.quadCoeffMinus`,
  `Papers.arxiv_2403_06502.linearMargin`, `Papers.arxiv_2403_06502.underL`
- `Papers.arxiv_2403_06502.grad_update_case_one`,
  `Papers.arxiv_2403_06502.grad_update_decrease_sq`,
  `Papers.arxiv_2403_06502.sqrtConcave`,
  `Papers.arxiv_2403_06502.gammaFn_le_max_endpoints`,
  `Papers.arxiv_2403_06502.grad_update_case_two`,
  `Papers.arxiv_2403_06502.deltaAux_lower_bound`

## Source correspondence

- `contents/sec-result.tex`: `lem: dist grad update 1`, `\eqref{def: delta}`, `lem: grad update`,
  `\eqref{def: a_i & b_i}`, `lem: dist grad update 2`, and `lem: Delta lower bound`.
- `contents/sec-supp_proof_conv.tex`: Section 1 (`sec: proof_main_1`), including
  `\eqref{def: Gamma function}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2403_06502

/-! ### Auxiliary functions `Δ_i`, `Γ_i`, `a_i^±`, `b_i`, and `L̲_i` -/

section Definitions

/-- Descent quantity `Δ_i(p, l) := 2 l (√(p^2 - R̃_i^2) cos θ_i - R̃_i sin θ_i) - l^2`
(`\eqref{def: delta}`). -/
noncomputable def deltaAux (Rtilde θ p l : ℝ) : ℝ :=
  2 * l * (Real.sqrt (p ^ 2 - Rtilde ^ 2) * Real.cos θ - Rtilde * Real.sin θ) - l ^ 2

lemma deltaAux_def (Rtilde θ p l : ℝ) :
    deltaAux Rtilde θ p l =
      2 * l * (Real.sqrt (p ^ 2 - Rtilde ^ 2) * Real.cos θ - Rtilde * Real.sin θ) - l ^ 2 := by
  rfl

/-- Next-step squared radius upper bound `Γ_i(p, l) := p^2 - Δ_i(p, l)`
(`\eqref{def: Gamma function}`). -/
noncomputable def gammaFn (Rtilde θ p l : ℝ) : ℝ :=
  p ^ 2 - deltaAux Rtilde θ p l

lemma gammaFn_def (Rtilde θ p l : ℝ) :
    gammaFn Rtilde θ p l = p ^ 2 - deltaAux Rtilde θ p l := by rfl

/-- Upper quadratic step-size root `a_i^+ := -R̃_i sin θ_i + √((s*)^2 - R̃_i^2 cos^2 θ_i)`
(`\eqref{def: a_i & b_i}`). -/
noncomputable def quadCoeffPlus (Rtilde θ sStar : ℝ) : ℝ :=
  -Rtilde * Real.sin θ + Real.sqrt (sStar ^ 2 - Rtilde ^ 2 * Real.cos θ ^ 2)

lemma quadCoeffPlus_def (Rtilde θ sStar : ℝ) :
    quadCoeffPlus Rtilde θ sStar =
      -Rtilde * Real.sin θ + Real.sqrt (sStar ^ 2 - Rtilde ^ 2 * Real.cos θ ^ 2) := by rfl

/-- Lower quadratic step-size root `a_i^- := -R̃_i sin θ_i - √((s*)^2 - R̃_i^2 cos^2 θ_i)`
(`\eqref{def: a_i & b_i}`). -/
noncomputable def quadCoeffMinus (Rtilde θ sStar : ℝ) : ℝ :=
  -Rtilde * Real.sin θ - Real.sqrt (sStar ^ 2 - Rtilde ^ 2 * Real.cos θ ^ 2)

lemma quadCoeffMinus_def (Rtilde θ sStar : ℝ) :
    quadCoeffMinus Rtilde θ sStar =
      -Rtilde * Real.sin θ - Real.sqrt (sStar ^ 2 - Rtilde ^ 2 * Real.cos θ ^ 2) := by rfl

/-- Linear margin `b_i := 2 (√((s*)^2 - R̃_i^2) cos θ_i - R̃_i sin θ_i)`
(`\eqref{def: a_i & b_i}`). -/
noncomputable def linearMargin (Rtilde θ sStar : ℝ) : ℝ :=
  2 * (Real.sqrt (sStar ^ 2 - Rtilde ^ 2) * Real.cos θ - Rtilde * Real.sin θ)

lemma linearMargin_def (Rtilde θ sStar : ℝ) :
    linearMargin Rtilde θ sStar =
      2 * (Real.sqrt (sStar ^ 2 - Rtilde ^ 2) * Real.cos θ - Rtilde * Real.sin θ) := by rfl

/-- Subgradient norm lower bound `L̲_i := ε / δ_i` outside the `ε`-sublevel set. -/
noncomputable def underL (ε δ : ℝ) : ℝ := ε / δ

lemma underL_def (ε δ : ℝ) : underL ε δ = ε / δ := by rfl

lemma underL_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : 0 < underL ε δ :=
  div_pos hε hδ

private lemma cos_pos_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

private lemma sin_nonneg_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) :
    0 ≤ Real.sin θ :=
  Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

/-- Positivity of `quadCoeffPlus` when `θ ∈ [0, π / 2)` and `0 ≤ Rtilde < sStar`. -/
theorem quadCoeffPlus_pos {Rtilde θ sStar : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hR : 0 ≤ Rtilde) (hRs : Rtilde < sStar) :
    0 < quadCoeffPlus Rtilde θ sStar := by
  rw [quadCoeffPlus_def]
  have hcos_le : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  have hsin_nn : 0 ≤ Real.sin θ := sin_nonneg_of_mem_Ico hθ
  have hs_pos : 0 < sStar := lt_of_le_of_lt hR hRs
  have hsq_lt : (Rtilde * Real.sin θ) ^ 2 < sStar ^ 2 - Rtilde ^ 2 * Real.cos θ ^ 2 := by
    have htrig : (Rtilde * Real.sin θ) ^ 2 + Rtilde ^ 2 * Real.cos θ ^ 2 = Rtilde ^ 2 := by
      calc (Rtilde * Real.sin θ) ^ 2 + Rtilde ^ 2 * Real.cos θ ^ 2
          = Rtilde ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = Rtilde ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    nlinarith [sq_lt_sq' (by linarith) hRs]
  have hlt : Rtilde * Real.sin θ < Real.sqrt (sStar ^ 2 - Rtilde ^ 2 * Real.cos θ ^ 2) := by
    rw [← Real.sqrt_sq (mul_nonneg hR hsin_nn)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  linarith

/-- Negativity of `quadCoeffMinus` when `θ ∈ [0, π / 2)` and `0 ≤ Rtilde < sStar`. -/
theorem quadCoeffMinus_neg {Rtilde θ sStar : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hR : 0 ≤ Rtilde) (hRs : Rtilde < sStar) :
    quadCoeffMinus Rtilde θ sStar < 0 := by
  rw [quadCoeffMinus_def]
  have hsin_nn : 0 ≤ Real.sin θ := sin_nonneg_of_mem_Ico hθ
  have hcos_le : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  have hs_pos : 0 < sStar := lt_of_le_of_lt hR hRs
  have hD_pos : 0 < sStar ^ 2 - Rtilde ^ 2 * Real.cos θ ^ 2 := by
    nlinarith [sq_lt_sq' (by linarith) hRs, mul_le_of_le_one_right (sq_nonneg Rtilde) hcos_le]
  have hsqrt_pos : 0 < Real.sqrt (sStar ^ 2 - Rtilde ^ 2 * Real.cos θ ^ 2) :=
    Real.sqrt_pos.mpr hD_pos
  nlinarith [mul_nonneg hR hsin_nn]

/-- Positivity of `linearMargin` when `θ ∈ [0, π / 2)`, `0 ≤ Rtilde`, and
`Rtilde / cos θ < sStar`. -/
theorem linearMargin_pos {Rtilde θ sStar : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hR : 0 ≤ Rtilde) (hRs : Rtilde / Real.cos θ < sStar) :
    0 < linearMargin Rtilde θ sStar := by
  rw [linearMargin_def]
  have hcos_pos : 0 < Real.cos θ := cos_pos_of_mem_Ico hθ
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsin_nn : 0 ≤ Real.sin θ := sin_nonneg_of_mem_Ico hθ
  have hRcos : Rtilde < sStar * Real.cos θ := (div_lt_iff₀ hcos_pos).mp hRs
  have hs_pos : 0 < sStar := by nlinarith
  have hRs' : Rtilde ≤ sStar := by nlinarith
  have hsq_lt : (Rtilde * Real.sin θ) ^ 2 <
      (Real.sqrt (sStar ^ 2 - Rtilde ^ 2) * Real.cos θ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]
    have htrig : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [htrig]
    nlinarith [sq_lt_sq' (by nlinarith [mul_nonneg hs_pos.le hcos_pos.le]) hRcos]
  have hlt : Rtilde * Real.sin θ < Real.sqrt (sStar ^ 2 - Rtilde ^ 2) * Real.cos θ := by
    rw [← Real.sqrt_sq (mul_nonneg hR hsin_nn)]
    have hrhs_nn : 0 ≤ Real.sqrt (sStar ^ 2 - Rtilde ^ 2) * Real.cos θ :=
      mul_nonneg (Real.sqrt_nonneg _) hcos_pos.le
    rw [← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  linarith

end Definitions

/-! ### Radial Case 1 and one-step gradient squared distance decrease -/

section CaseOneAndDecrease

/-- Case 1 (`lem: dist grad update 1`): for `k ≥ k₁` with `η k₁ ≤ ξ / L`, if `‖z - yInf‖ ≤ Rmax`
and `Rmax + ξ ≤ sStar`, then `xNext = z - η k • g` satisfies `‖xNext - yInf‖ ≤ sStar`. -/
theorem grad_update_case_one {d : ℕ} {η : ℕ → ℝ} {L ξ Rmax sStar : ℝ} {k₁ k : ℕ}
    {z g xNext yInf : EuclideanSpace ℝ (Fin d)}
    (hη : IsHarmonicStepSize η) (hL : 0 < L) (hg : ‖g‖ ≤ L) (hk₁ : η k₁ ≤ ξ / L)
    (hk : k₁ ≤ k) (hz : ‖z - yInf‖ ≤ Rmax) (hx : xNext = z - η k • g) (hs : Rmax + ξ ≤ sStar) :
    ‖xNext - yInf‖ ≤ sStar := by
  have hη_pos : 0 < η k := hη.pos k
  have hη_le : η k ≤ η k₁ := hη.antitone hk
  have hηL : η k * L ≤ ξ := (hη_le.trans hk₁ |> (mul_le_mul_of_nonneg_right · hL.le)).trans_eq
    (div_mul_cancel₀ ξ hL.ne')
  calc ‖xNext - yInf‖
      = ‖(z - yInf) - η k • g‖ := by rw [hx, sub_right_comm]
    _ ≤ ‖z - yInf‖ + ‖η k • g‖ := norm_sub_le _ _
    _ = ‖z - yInf‖ + η k * ‖g‖ := by rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
    _ ≤ Rmax + η k * L := add_le_add hz (mul_le_mul_of_nonneg_left hg hη_pos.le)
    _ ≤ Rmax + ξ := add_le_add le_rfl hηL
    _ ≤ sStar := hs

/-- One-step squared distance decrease (`lem: grad update`): when `‖z - yInf‖ > ‖xStar - yInf‖ + δ`
for a valid sublevel radius `δ` and angle bound `θ` of `f_i` around `xStar`, any subgradient step
`xNext = z - ηk • g` (`ηk ≥ 0`) satisfies
`‖xNext - yInf‖^2 ≤ ‖z - yInf‖^2 - Δ_i(‖z - yInf‖, ηk ‖g‖)`. -/
theorem grad_update_decrease_sq {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar z g xNext yInf : EuclideanSpace ℝ (Fin d)} {ε δ θ ηk : ℝ}
    (hx : xNext = z - ηk • g) (hη : 0 ≤ ηk) (hg : g ∈ euclideanSubdiff fi z)
    (hδ : IsSublevelRadius fi xStar ε δ) (hθ : IsSubgradAngleBound fi xStar ε θ)
    (hz : ‖xStar - yInf‖ + δ < ‖z - yInf‖) :
    ‖xNext - yInf‖ ^ 2 ≤
      ‖z - yInf‖ ^ 2 - deltaAux (tildeR xStar yInf) θ ‖z - yInf‖ (ηk * ‖g‖) := by
  rcases isSublevelRadius_iff.mp hδ with ⟨hδ_pos, hδ_sub⟩
  rcases isSubgradAngleBound_iff.mp hθ with ⟨hθ_mem, hθ_ub⟩
  set Rtilde := tildeR xStar yInf
  set p := ‖z - yInf‖
  have hRtilde_nn : 0 ≤ Rtilde := tildeR_nonneg xStar yInf
  have hp_gt_R : Rtilde < p := by
    dsimp only [Rtilde]
    rw [tildeR_def]
    linarith
  have hp_pos : 0 < p := lt_of_le_of_lt hRtilde_nn hp_gt_R
  have hz_notSub : z ∉ sublevelSet fi xStar ε := by
    intro hmem
    have hball := hδ_sub hmem
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    have htri := norm_add_le (z - xStar) (xStar - yInf)
    rw [show (z - xStar) + (xStar - yInf) = z - yInf by abel] at htri
    linarith
  have h_ang1 : InnerProductGeometry.angle (-g) (xStar - z) ≤ θ :=
    hθ_ub z hz_notSub g hg
  have hz_notBall : z ∉ Metric.closedBall yInf Rtilde := by
    rw [Metric.mem_closedBall, dist_eq_norm, not_le]
    exact hp_gt_R
  have hxStar_ball : xStar ∈ Metric.closedBall yInf Rtilde := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp only [Rtilde]
    rw [tildeR_def]
  have h_ang2 : InnerProductGeometry.angle (xStar - z) (yInf - z) ≤ Real.arcsin (Rtilde / p) := by
    rw [show xStar - z = -(z - xStar) from (neg_sub _ _).symm,
      show yInf - z = -(z - yInf) from (neg_sub _ _).symm,
      InnerProductGeometry.angle_neg_neg]
    exact angle_sub_le_arcsin_of_notMem_closedBall hRtilde_nn hz_notBall hxStar_ball
  set α := InnerProductGeometry.angle (-g) (yInf - z)
  set ψ := θ + Real.arcsin (Rtilde / p)
  have hα_le_ψ : α ≤ ψ :=
    (InnerProductGeometry.angle_le_angle_add_angle (-g) (xStar - z) (yInf - z)).trans
      (add_le_add h_ang1 h_ang2)
  have hRp_nn : 0 ≤ Rtilde / p := div_nonneg hRtilde_nn hp_pos.le
  have hRp_lt_one : Rtilde / p < 1 := (div_lt_one hp_pos).mpr hp_gt_R
  have harcsin_lt : Real.arcsin (Rtilde / p) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr hRp_lt_one
  have hcos_le : Real.cos ψ ≤ Real.cos α :=
    Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (by linarith [hθ_mem.2, harcsin_lt]) hα_le_ψ
  have hp_sq_nn : 0 ≤ p ^ 2 - Rtilde ^ 2 := by nlinarith
  have hcos_arcsin : Real.cos (Real.arcsin (Rtilde / p)) = Real.sqrt (p ^ 2 - Rtilde ^ 2) / p := by
    rw [Real.cos_arcsin]
    have h1 : 1 - (Rtilde / p) ^ 2 = (p ^ 2 - Rtilde ^ 2) / p ^ 2 := by field_simp [hp_pos.ne']
    rw [h1, Real.sqrt_div hp_sq_nn, Real.sqrt_sq hp_pos.le]
  have hsin_arcsin : Real.sin (Real.arcsin (Rtilde / p)) = Rtilde / p :=
    Real.sin_arcsin (by linarith) hRp_lt_one.le
  have hp_cos_ψ :
      p * Real.cos ψ = Real.sqrt (p ^ 2 - Rtilde ^ 2) * Real.cos θ - Rtilde * Real.sin θ := by
    rw [show ψ = θ + Real.arcsin (Rtilde / p) from rfl, Real.cos_add, hcos_arcsin, hsin_arcsin]
    field_simp [hp_pos.ne']
  have hinner_ge : p * Real.cos ψ * ‖g‖ ≤ inner ℝ (-g) (yInf - z) := by
    have hcos_mul : inner ℝ (-g) (yInf - z) = Real.cos α * (‖-g‖ * ‖yInf - z‖) :=
      (InnerProductGeometry.cos_angle_mul_norm_mul_norm (-g) (yInf - z)).symm
    rw [norm_neg, norm_sub_rev, ← mul_assoc] at hcos_mul
    change inner ℝ (-g) (yInf - z) = Real.cos α * ‖g‖ * p at hcos_mul
    rw [hcos_mul]
    nlinarith [mul_nonneg (norm_nonneg g) hp_pos.le]
  have hexpand : ‖xNext - yInf‖ ^ 2 =
      p ^ 2 + (ηk * ‖g‖) ^ 2 - 2 * ηk * inner ℝ (-g) (yInf - z) := by
    rw [hx, show z - ηk • g - yInf = (z - yInf) - ηk • g by abel, norm_sub_sq_real,
      norm_smul, Real.norm_of_nonneg hη, real_inner_smul_right,
      show inner ℝ (z - yInf) g = inner ℝ (-g) (yInf - z) by
        rw [real_inner_comm, ← neg_sub z yInf, inner_neg_left, inner_neg_right, neg_neg]]
    ring
  rw [hexpand, deltaAux_def, ← hp_cos_ψ]
  nlinarith

end CaseOneAndDecrease

/-! ### Concavity of `p ↦ √(p^2 - R^2)`, endpoint reduction, and Case 2 -/

section CaseTwo

/-- Elementary algebraic concavity of `p ↦ √(p^2 - R^2)` on `[R, ∞)` for `R ≥ 0`. -/
theorem sqrtConcave {R p₁ p₂ a b : ℝ} (hR : 0 ≤ R) (hp₁ : R ≤ p₁) (hp₂ : R ≤ p₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.sqrt (p₁ ^ 2 - R ^ 2) + b * Real.sqrt (p₂ ^ 2 - R ^ 2) ≤
      Real.sqrt ((a * p₁ + b * p₂) ^ 2 - R ^ 2) := by
  have h1 : 0 ≤ p₁ ^ 2 - R ^ 2 := by nlinarith
  have h2 : 0 ≤ p₂ ^ 2 - R ^ 2 := by nlinarith
  have hp_ge : R ≤ a * p₁ + b * p₂ := by nlinarith
  have h3 : 0 ≤ (a * p₁ + b * p₂) ^ 2 - R ^ 2 := by nlinarith
  have hmul_prod : Real.sqrt ((p₁ ^ 2 - R ^ 2) * (p₂ ^ 2 - R ^ 2)) ≤ p₁ * p₂ - R ^ 2 := by
    have hprod_nn : 0 ≤ p₁ * p₂ - R ^ 2 := by nlinarith
    have hsq_le : (p₁ ^ 2 - R ^ 2) * (p₂ ^ 2 - R ^ 2) ≤ (p₁ * p₂ - R ^ 2) ^ 2 := by
      have hid : (p₁ * p₂ - R ^ 2) ^ 2 - (p₁ ^ 2 - R ^ 2) * (p₂ ^ 2 - R ^ 2) =
          R ^ 2 * (p₁ - p₂) ^ 2 := by ring
      nlinarith [sq_nonneg (R * (p₁ - p₂))]
    have hsq := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq hprod_nn] at hsq
  have hcomb_sq : (a * Real.sqrt (p₁ ^ 2 - R ^ 2) + b * Real.sqrt (p₂ ^ 2 - R ^ 2)) ^ 2 ≤
      (a * p₁ + b * p₂) ^ 2 - R ^ 2 := by
    have hrhs_id : (a * p₁ + b * p₂) ^ 2 - R ^ 2 =
        a ^ 2 * (p₁ ^ 2 - R ^ 2) + b ^ 2 * (p₂ ^ 2 - R ^ 2) + 2 * a * b * (p₁ * p₂ - R ^ 2) := by
      calc (a * p₁ + b * p₂) ^ 2 - R ^ 2
          = (a * p₁ + b * p₂) ^ 2 - (a + b) ^ 2 * R ^ 2 := by rw [hab, one_pow, one_mul]
        _ = a ^ 2 * (p₁ ^ 2 - R ^ 2) + b ^ 2 * (p₂ ^ 2 - R ^ 2) +
            2 * a * b * (p₁ * p₂ - R ^ 2) := by ring
    have hlhs_id : (a * Real.sqrt (p₁ ^ 2 - R ^ 2) + b * Real.sqrt (p₂ ^ 2 - R ^ 2)) ^ 2 =
        a ^ 2 * (p₁ ^ 2 - R ^ 2) + b ^ 2 * (p₂ ^ 2 - R ^ 2) +
          2 * a * b * Real.sqrt ((p₁ ^ 2 - R ^ 2) * (p₂ ^ 2 - R ^ 2)) := by
      have hrt : Real.sqrt (p₁ ^ 2 - R ^ 2) * Real.sqrt (p₂ ^ 2 - R ^ 2) =
          Real.sqrt ((p₁ ^ 2 - R ^ 2) * (p₂ ^ 2 - R ^ 2)) := (Real.sqrt_mul h1 _).symm
      calc (a * Real.sqrt (p₁ ^ 2 - R ^ 2) + b * Real.sqrt (p₂ ^ 2 - R ^ 2)) ^ 2
          = a ^ 2 * (Real.sqrt (p₁ ^ 2 - R ^ 2)) ^ 2 + b ^ 2 * (Real.sqrt (p₂ ^ 2 - R ^ 2)) ^ 2 +
            2 * a * b * (Real.sqrt (p₁ ^ 2 - R ^ 2) * Real.sqrt (p₂ ^ 2 - R ^ 2)) := by ring
        _ = a ^ 2 * (p₁ ^ 2 - R ^ 2) + b ^ 2 * (p₂ ^ 2 - R ^ 2) +
            2 * a * b * Real.sqrt ((p₁ ^ 2 - R ^ 2) * (p₂ ^ 2 - R ^ 2)) := by
          rw [Real.sq_sqrt h1, Real.sq_sqrt h2, hrt]
    rw [hrhs_id, hlhs_id]
    nlinarith [mul_nonneg ha hb]
  have hsqrt := Real.sqrt_le_sqrt hcomb_sq
  rwa [Real.sqrt_sq (by positivity)] at hsqrt

/-- Convex endpoint maximum bound for `Γ_i(p, l)` on `[Rtilde, sStar]`
(`\eqref{eqn: gamma chain}`). -/
theorem gammaFn_le_max_endpoints {Rtilde θ sStar p l : ℝ} (hR : 0 ≤ Rtilde)
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) (hl : 0 ≤ l) (hp : p ∈ Set.Icc Rtilde sStar) :
    gammaFn Rtilde θ p l ≤ max (gammaFn Rtilde θ Rtilde l) (gammaFn Rtilde θ sStar l) := by
  rcases eq_or_lt_of_le (hp.1.trans hp.2) with hEq | hRs
  · have hp_eq : p = Rtilde := le_antisymm (hp.2.trans_eq hEq.symm) hp.1
    rw [hp_eq]
    exact le_max_left _ _
  · set b : ℝ := (p - Rtilde) / (sStar - Rtilde)
    set a : ℝ := 1 - b
    have hden_pos : 0 < sStar - Rtilde := sub_pos.mpr hRs
    have hb_nn : 0 ≤ b := div_nonneg (sub_nonneg.mpr hp.1) hden_pos.le
    have ha_nn : 0 ≤ a := sub_nonneg.mpr ((div_le_one hden_pos).mpr (sub_le_sub_right hp.2 Rtilde))
    have hab : a + b = 1 := by ring
    have hp_comb : a * Rtilde + b * sStar = p := by
      dsimp only [a, b]
      field_simp [hden_pos.ne']
      ring
    have hsq_conv : p ^ 2 ≤ a * Rtilde ^ 2 + b * sStar ^ 2 := by
      have hid : a * Rtilde ^ 2 + b * sStar ^ 2 - (a * Rtilde + b * sStar) ^ 2 =
          a * b * (Rtilde - sStar) ^ 2 := by
        calc a * Rtilde ^ 2 + b * sStar ^ 2 - (a * Rtilde + b * sStar) ^ 2
            = (a + b) * (a * Rtilde ^ 2 + b * sStar ^ 2) - (a * Rtilde + b * sStar) ^ 2 := by
              rw [hab, one_mul]
          _ = a * b * (Rtilde - sStar) ^ 2 := by ring
      rw [← hp_comb]
      nlinarith [mul_nonneg ha_nn hb_nn, sq_nonneg (Rtilde - sStar)]
    have hsqrt_conc := sqrtConcave hR le_rfl hRs.le ha_nn hb_nn hab
    rw [hp_comb] at hsqrt_conc
    have hcos_nn : 0 ≤ Real.cos θ := (cos_pos_of_mem_Ico hθ).le
    have hcomb_gam : gammaFn Rtilde θ p l ≤
        a * gammaFn Rtilde θ Rtilde l + b * gammaFn Rtilde θ sStar l := by
      have hterm : 0 ≤ 2 * l * Real.cos θ := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsqrt_conc hterm
      simp only [gammaFn_def, deltaAux_def]
      calc p ^ 2 - (2 * l * (Real.sqrt (p ^ 2 - Rtilde ^ 2) * Real.cos θ -
            Rtilde * Real.sin θ) - l ^ 2)
          = p ^ 2 - 2 * l * Real.cos θ * Real.sqrt (p ^ 2 - Rtilde ^ 2) +
            (a + b) * (2 * l * Rtilde * Real.sin θ + l ^ 2) := by rw [hab, one_mul]; ring
        _ ≤ a * Rtilde ^ 2 + b * sStar ^ 2 -
            2 * l * Real.cos θ * (a * Real.sqrt (Rtilde ^ 2 - Rtilde ^ 2) +
              b * Real.sqrt (sStar ^ 2 - Rtilde ^ 2)) +
            (a + b) * (2 * l * Rtilde * Real.sin θ + l ^ 2) := by linarith
        _ = a * (Rtilde ^ 2 - (2 * l * (Real.sqrt (Rtilde ^ 2 - Rtilde ^ 2) * Real.cos θ -
              Rtilde * Real.sin θ) - l ^ 2)) +
            b * (sStar ^ 2 - (2 * l * (Real.sqrt (sStar ^ 2 - Rtilde ^ 2) * Real.cos θ -
              Rtilde * Real.sin θ) - l ^ 2)) := by ring
    set M := max (gammaFn Rtilde θ Rtilde l) (gammaFn Rtilde θ sStar l)
    calc gammaFn Rtilde θ p l
        ≤ a * gammaFn Rtilde θ Rtilde l + b * gammaFn Rtilde θ sStar l := hcomb_gam
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha_nn)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb_nn)
      _ = M := by rw [← add_mul, hab, one_mul]

/-- Characterization of the left endpoint bound `Γ_i(R̃_i, l) ≤ (s*)^2`
(`\eqref{eqn: gamma_leq_1}`). -/
theorem gammaFn_left_endpoint_le_iff {Rtilde θ sStar l : ℝ}
    (hD : 0 ≤ sStar ^ 2 - Rtilde ^ 2 * Real.cos θ ^ 2) :
    gammaFn Rtilde θ Rtilde l ≤ sStar ^ 2 ↔
      l ∈ Set.Icc (quadCoeffMinus Rtilde θ sStar) (quadCoeffPlus Rtilde θ sStar) := by
  have hgam : gammaFn Rtilde θ Rtilde l =
      (l + Rtilde * Real.sin θ) ^ 2 + Rtilde ^ 2 * Real.cos θ ^ 2 := by
    rw [gammaFn_def, deltaAux_def, sub_self, Real.sqrt_zero, zero_mul, zero_sub]
    have htrig : Rtilde ^ 2 * (1 - Real.sin θ ^ 2) = Rtilde ^ 2 * Real.cos θ ^ 2 := by
      have : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [this]
    nlinarith [htrig]
  rw [hgam, Set.mem_Icc, quadCoeffMinus_def, quadCoeffPlus_def]
  set D := sStar ^ 2 - Rtilde ^ 2 * Real.cos θ ^ 2
  calc (l + Rtilde * Real.sin θ) ^ 2 + Rtilde ^ 2 * Real.cos θ ^ 2 ≤ sStar ^ 2
      ↔ (l + Rtilde * Real.sin θ) ^ 2 ≤ D := by constructor <;> intro h <;> linarith
    _ ↔ |l + Rtilde * Real.sin θ| ≤ Real.sqrt D := by
        rw [← Real.sqrt_le_sqrt_iff hD, Real.sqrt_sq_eq_abs]
    _ ↔ -Real.sqrt D ≤ l + Rtilde * Real.sin θ ∧ l + Rtilde * Real.sin θ ≤ Real.sqrt D := abs_le
    _ ↔ -Rtilde * Real.sin θ - Real.sqrt D ≤ l ∧ l ≤ -Rtilde * Real.sin θ + Real.sqrt D := by
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Characterization of the right endpoint bound `Γ_i(s*, l) ≤ (s*)^2`
(`\eqref{eqn: gamma_leq_2}`). -/
theorem gammaFn_right_endpoint_le_iff {Rtilde θ sStar l : ℝ}
    (hb : 0 ≤ linearMargin Rtilde θ sStar) :
    gammaFn Rtilde θ sStar l ≤ sStar ^ 2 ↔ l ∈ Set.Icc 0 (linearMargin Rtilde θ sStar) := by
  rw [gammaFn_def, deltaAux_def, linearMargin_def] at *
  set b := 2 * (Real.sqrt (sStar ^ 2 - Rtilde ^ 2) * Real.cos θ - Rtilde * Real.sin θ)
  have hsub : sStar ^ 2 - (2 * l * (Real.sqrt (sStar ^ 2 - Rtilde ^ 2) * Real.cos θ -
      Rtilde * Real.sin θ) - l ^ 2) ≤ sStar ^ 2 ↔ l * (l - b) ≤ 0 := by
    constructor <;> intro h <;> nlinarith
  rw [hsub, Set.mem_Icc]
  constructor
  · intro hmul
    have hl0 : 0 ≤ l := by
      by_contra hlt
      push Not at hlt
      have : 0 < l * (l - b) := mul_pos_of_neg_of_neg hlt (by linarith)
      linarith
    have hlb : l ≤ b := by
      by_contra hgt
      push Not at hgt
      have : 0 < l * (l - b) := mul_pos (by linarith) (sub_pos.mpr hgt)
      linarith
    exact ⟨hl0, hlb⟩
  · rintro ⟨hl0, hlb⟩
    exact mul_nonpos_of_nonneg_of_nonpos hl0 (sub_nonpos.mpr hlb)

/-- Case 2 (`lem: dist grad update 2`): for `k ≥ k₂` with
`η k₂ * L ≤ min (quadCoeffPlus R̃_i θ s*) (linearMargin R̃_i θ s*)`, if
`R̃_i + δ < ‖z - yInf‖ ≤ s*`, then `xNext = z - η k • g` satisfies `‖xNext - yInf‖ ≤ s*`. -/
theorem grad_update_case_two {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ}
    {xStar z g xNext yInf : EuclideanSpace ℝ (Fin d)} {ε δ θ L sStar : ℝ} {k₂ k : ℕ}
    (hη : IsHarmonicStepSize η) (hk : k₂ ≤ k) (hz_le : ‖z - yInf‖ ≤ sStar)
    (hz_gt : tildeR xStar yInf + δ < ‖z - yInf‖) (hg : g ∈ euclideanSubdiff fi z)
    (hg_norm : ‖g‖ ≤ L) (hδ : IsSublevelRadius fi xStar ε δ)
    (hθ : IsSubgradAngleBound fi xStar ε θ)
    (hk₂ : η k₂ * L ≤ min (quadCoeffPlus (tildeR xStar yInf) θ sStar)
      (linearMargin (tildeR xStar yInf) θ sStar))
    (hx : xNext = z - η k • g) :
    ‖xNext - yInf‖ ≤ sStar := by
  set Rtilde := tildeR xStar yInf
  have hRtilde_nn : 0 ≤ Rtilde := tildeR_nonneg xStar yInf
  have hδ_pos : 0 < δ := (isSublevelRadius_iff.mp hδ).1
  have hθ_mem : θ ∈ Set.Ico 0 (Real.pi / 2) := (isSubgradAngleBound_iff.mp hθ).1
  have hRs_lt : Rtilde < sStar := by linarith
  have hs_pos : 0 < sStar := lt_of_le_of_lt hRtilde_nn hRs_lt
  have hηk_pos : 0 < η k := hη.pos k
  have hηk₂_pos : 0 < η k₂ := hη.pos k₂
  have hL_nn : 0 ≤ L := (norm_nonneg g).trans hg_norm
  have hstep_le : η k * ‖g‖ ≤ min (quadCoeffPlus Rtilde θ sStar) (linearMargin Rtilde θ sStar) :=
    (mul_le_mul (hη.antitone hk) hg_norm (norm_nonneg g) hηk₂_pos.le).trans hk₂
  have hl_nn : 0 ≤ η k * ‖g‖ := mul_nonneg hηk_pos.le (norm_nonneg g)
  have hD_nn : 0 ≤ sStar ^ 2 - Rtilde ^ 2 * Real.cos θ ^ 2 := by
    have hcos_le : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
    nlinarith [sq_lt_sq' (by linarith) hRs_lt, mul_le_of_le_one_right (sq_nonneg Rtilde) hcos_le]
  have hb_nn : 0 ≤ linearMargin Rtilde θ sStar :=
    le_trans (mul_nonneg hηk₂_pos.le hL_nn) (hk₂.trans (min_le_right _ _))
  have ha_neg : quadCoeffMinus Rtilde θ sStar < 0 := quadCoeffMinus_neg hθ_mem hRtilde_nn hRs_lt
  have hleft_le : gammaFn Rtilde θ Rtilde (η k * ‖g‖) ≤ sStar ^ 2 :=
    (gammaFn_left_endpoint_le_iff hD_nn).mpr
      ⟨ha_neg.le.trans hl_nn, hstep_le.trans (min_le_left _ _)⟩
  have hright_le : gammaFn Rtilde θ sStar (η k * ‖g‖) ≤ sStar ^ 2 :=
    (gammaFn_right_endpoint_le_iff hb_nn).mpr ⟨hl_nn, hstep_le.trans (min_le_right _ _)⟩
  have hgam_le : gammaFn Rtilde θ ‖z - yInf‖ (η k * ‖g‖) ≤ sStar ^ 2 :=
    (gammaFn_le_max_endpoints hRtilde_nn hθ_mem hl_nn ⟨by linarith, hz_le⟩).trans
      (max_le hleft_le hright_le)
  have hdec := grad_update_decrease_sq hx hηk_pos.le hg hδ hθ (by rwa [← tildeR_def])
  rw [← gammaFn_def] at hdec
  have hsq_le : ‖xNext - yInf‖ ^ 2 ≤ sStar ^ 2 := hdec.trans hgam_le
  nlinarith [norm_nonneg (xNext - yInf)]

end CaseTwo

/-! ### Monotonicity and lower bound on `Δ_i` outside `s*` -/

section DeltaLowerBound

/-- Strict monotonicity of `p ↦ Δ_i(p, l)` on `[Rtilde, ∞)` for `Rtilde ≥ 0`, `l > 0`, and
`θ ∈ [0, π / 2)`. -/
theorem deltaAux_strictMono_left {Rtilde θ p₁ p₂ l : ℝ} (hR : 0 ≤ Rtilde) (hRp₂ : Rtilde ≤ p₂)
    (hp : p₂ < p₁) (hl : 0 < l) (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) :
    deltaAux Rtilde θ p₂ l < deltaAux Rtilde θ p₁ l := by
  simp only [deltaAux_def]
  have hcos_pos : 0 < Real.cos θ := cos_pos_of_mem_Ico hθ
  have hsq_lt : p₂ ^ 2 - Rtilde ^ 2 < p₁ ^ 2 - Rtilde ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt (p₂ ^ 2 - Rtilde ^ 2) < Real.sqrt (p₁ ^ 2 - Rtilde ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith) hsq_lt
  have hmul : 2 * l * Real.cos θ * Real.sqrt (p₂ ^ 2 - Rtilde ^ 2) <
      2 * l * Real.cos θ * Real.sqrt (p₁ ^ 2 - Rtilde ^ 2) :=
    mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
  linarith

/-- Linear lower bound `(1 / 2) b_i(p) l ≤ Δ_i(p, l)` for `0 ≤ l ≤ b_i(p) / 2`. -/
theorem deltaAux_ge_linear {Rtilde θ p l : ℝ} (hl0 : 0 ≤ l)
    (hl_le : l ≤ linearMargin Rtilde θ p / 2) :
    (1 / 2 : ℝ) * linearMargin Rtilde θ p * l ≤ deltaAux Rtilde θ p l := by
  rw [deltaAux_def, linearMargin_def] at *
  have hdiff : deltaAux Rtilde θ p l - (1 / 2 : ℝ) * linearMargin Rtilde θ p * l =
      l * (linearMargin Rtilde θ p / 2 - l) := by
    rw [deltaAux_def, linearMargin_def]
    ring
  rw [deltaAux_def, linearMargin_def] at hdiff
  have hnonneg : 0 ≤ l * (2 * (Real.sqrt (p ^ 2 - Rtilde ^ 2) * Real.cos θ -
      Rtilde * Real.sin θ) / 2 - l) :=
    mul_nonneg hl0 (sub_nonneg.mpr hl_le)
  linarith

/-- Lower bound (`lem: Delta lower bound`) outside the convergence ball `s*`: for `k ≥ k₃` with
`η k₃ * L ≤ linearMargin R̃_i θ s* / 2`, if `s* < ‖z - yInf‖` and `R̃_i + δ ≤ s*`, then
`(1 / 2) * linearMargin R̃_i θ s* * underL ε δ * η k < Δ_i(‖z - yInf‖, η k ‖g‖)`. -/
theorem deltaAux_lower_bound {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ}
    {xStar z g yInf : EuclideanSpace ℝ (Fin d)} {ε δ θ L sStar : ℝ} {k₃ k : ℕ}
    (hf : ConvexOn ℝ Set.univ fi) (hη : IsHarmonicStepSize η) (hk : k₃ ≤ k)
    (hs_lt : sStar < ‖z - yInf‖) (hRs : tildeR xStar yInf + δ ≤ sStar) (hε : 0 < ε)
    (hδ : IsSublevelRadius fi xStar ε δ) (hθ : IsSubgradAngleBound fi xStar ε θ)
    (hg : g ∈ euclideanSubdiff fi z) (hg_norm : ‖g‖ ≤ L)
    (hk₃ : η k₃ * L ≤ linearMargin (tildeR xStar yInf) θ sStar / 2) :
    (1 / 2 : ℝ) * linearMargin (tildeR xStar yInf) θ sStar * underL ε δ * η k <
      deltaAux (tildeR xStar yInf) θ ‖z - yInf‖ (η k * ‖g‖) := by
  set Rtilde := tildeR xStar yInf
  have hRtilde_nn : 0 ≤ Rtilde := tildeR_nonneg xStar yInf
  have hδ_pos : 0 < δ := (isSublevelRadius_iff.mp hδ).1
  have hδ_sub : sublevelSet fi xStar ε ⊆ Metric.closedBall xStar δ :=
    (isSublevelRadius_iff.mp hδ).2
  have hθ_mem : θ ∈ Set.Ico 0 (Real.pi / 2) := (isSubgradAngleBound_iff.mp hθ).1
  have hz_notSub : z ∉ sublevelSet fi xStar ε := by
    intro hmem
    have hball := hδ_sub hmem
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    have htri := norm_add_le (z - xStar) (xStar - yInf)
    rw [show (z - xStar) + (xStar - yInf) = z - yInf by abel] at htri
    dsimp only [Rtilde] at hRs
    rw [tildeR_def] at hRs
    linarith
  obtain ⟨hg_ge, hg_ne⟩ := norm_subgrad_ge_of_notMem_sublevelSet hf hε hδ hz_notSub hg
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hηk_pos : 0 < η k := hη.pos k
  have hηk₃_pos : 0 < η k₃ := hη.pos k₃
  have hl_pos : 0 < η k * ‖g‖ := mul_pos hηk_pos hg_pos
  have hl_le : η k * ‖g‖ ≤ linearMargin Rtilde θ sStar / 2 :=
    (mul_le_mul (hη.antitone hk) hg_norm hg_pos.le hηk₃_pos.le).trans hk₃
  have hb_pos : 0 < linearMargin Rtilde θ sStar := by linarith
  have h1 : (1 / 2 : ℝ) * linearMargin Rtilde θ sStar * underL ε δ * η k ≤
      (1 / 2 : ℝ) * linearMargin Rtilde θ sStar * (η k * ‖g‖) := by
    rw [underL_def]
    have hmul : (ε / δ) * η k ≤ η k * ‖g‖ := by
      rw [mul_comm (ε / δ) (η k)]
      exact mul_le_mul_of_nonneg_left hg_ge hηk_pos.le
    calc (1 / 2 : ℝ) * linearMargin Rtilde θ sStar * (ε / δ) * η k
        = (1 / 2 : ℝ) * linearMargin Rtilde θ sStar * ((ε / δ) * η k) := by ring
      _ ≤ (1 / 2 : ℝ) * linearMargin Rtilde θ sStar * (η k * ‖g‖) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  have h2 : (1 / 2 : ℝ) * linearMargin Rtilde θ sStar * (η k * ‖g‖) ≤
      deltaAux Rtilde θ sStar (η k * ‖g‖) :=
    deltaAux_ge_linear hl_pos.le hl_le
  have h3 : deltaAux Rtilde θ sStar (η k * ‖g‖) < deltaAux Rtilde θ ‖z - yInf‖ (η k * ‖g‖) :=
    deltaAux_strictMono_left hRtilde_nn (by linarith) hs_lt hl_pos hθ_mem
  exact lt_of_le_of_lt (h1.trans h2) h3

end DeltaLowerBound

end Papers.arxiv_2403_06502
