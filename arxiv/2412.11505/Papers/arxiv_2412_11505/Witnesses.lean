module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Boţ, Dang-Khoa Nguyen, Chunxiang
   Zong, "Fast Reflected Forward-Backward algorithm: achieving fast convergence rates for convex
   optimization with linear cone constraints", arXiv:2412.11505,
   https://arxiv.org/abs/2412.11505, DOI: https://doi.org/10.1007/s10915-025-03103-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11505.ConicOptimization

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Section 3 Joint Non-Vacuity Witnesses

Concrete, non-degenerate instantiations verifying that all hypotheses of the Section 3 main
theorems (`fastSaddle_convergence`, `fastComposite_convergence`, and `fastConic_convergence`) are
jointly consistent and inhabited on non-trivial intended-domain objects:

- `fastSaddle_convergence_witness_real`: strictly non-zero coupling $\Phi(x, \lambda) =
  \frac{1}{2} x^2 + \lambda (x - 3) - \frac{1}{2} \lambda^2$ on $\mathbb{R} \times \mathbb{R}$
  with $f = \delta_{[1, \infty)}$, $g = \delta_{[0, \infty)}$, saddle point $(1, 0)$, and
  Lipschitz constant $\sqrt{2}$.
- `fastComposite_convergence_witness_real`: composite optimization with $A = 2 \cdot \mathrm{id}
  \ne 0$, $h(x) = \frac{1}{2} x^2$ ($L_{\nabla h} = 1$), $f = \delta_{[0, \infty)}$,
  $g = \delta_{[2, \infty)}$, and KKT pair $(1, -1/2)$.
- `fastConic_convergence_witness_fin2`: conic optimization on $\mathbb{R}^2$ with the
  nonnegative orthant $\mathcal{K} = \mathbb{R}_{\ge 0}^2$, $A = \mathrm{id} \ne 0$,
  $b = (2, 1)$, $h(x) = \frac{1}{2} \|x - (3, 0)\|^2$, $f = \delta_{\mathcal{K}}$, and active/slack
  KKT pair $(x_*, \lambda_*) = ((2, 0), (1, 0))$.

## Source correspondence

Corresponds to Section 3 of
`fastreflectedfb20251016.tex` (`arXiv:2412.11505`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Real Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2412_11505

section Section3Witnesses

private lemma convexOn_half_norm_sub_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E) :
    ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hxy : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    have hc : c = a • c + b • c := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hc]
    module
  have hcross : 2 * ⟪x - c, y - c⟫_ℝ ≤ ‖x - c‖ ^ 2 + ‖y - c‖ ^ 2 := by
    have h0 : 0 ≤ ‖(x - c) - (y - c)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h0
    linarith
  have hmul : 2 * (a * b) * ⟪x - c, y - c⟫_ℝ ≤ (a * b) * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2) := by
    have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
    nlinarith
  have hnorm_sq : ‖a • (x - c) + b • (y - c)‖ ^ 2 =
      a ^ 2 * ‖x - c‖ ^ 2 + 2 * (a * b) * ⟪x - c, y - c⟫_ℝ + b ^ 2 * ‖y - c‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hcomb : a ^ 2 * ‖x - c‖ ^ 2 + (a * b) * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2) +
      b ^ 2 * ‖y - c‖ ^ 2 = a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 := by
    calc a ^ 2 * ‖x - c‖ ^ 2 + (a * b) * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2) + b ^ 2 * ‖y - c‖ ^ 2
        = a * (a + b) * ‖x - c‖ ^ 2 + b * (a + b) * ‖y - c‖ ^ 2 := by ring
      _ = a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 := by rw [hab, mul_one, mul_one]
  dsimp only [smul_eq_mul]
  rw [hxy, hnorm_sq]
  linarith

private lemma hasGradientAt_half_norm_sub_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (c x : E) :
    HasGradientAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) (x - c) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun y : E ↦ y - c) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const c
  have hsq := hsub.norm_sq.const_mul (1 / 2 : ℝ)
  convert hsq using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Joint non-vacuity witness for `fastSaddle_convergence` on `ℝ × ℝ` with coupling
$\Phi(x, \lambda) = \frac{1}{2} x^2 + \lambda (x - 3) - \frac{1}{2} \lambda^2$,
$f = \delta_{[1, \infty)}$, $g = \delta_{[0, \infty)}$, and saddle point $(1, 0)$. -/
theorem fastSaddle_convergence_witness_real :
    let f : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ))
    let g : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Ici (0 : ℝ))
    let Φ : ℝ × ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z.1 ^ 2 + z.2 * (z.1 - 3) - (1 / 2 : ℝ) * z.2 ^ 2
    let p : FastRFBParams :=
      { alpha := 4
        c := 5 / 2
        gamma := 1 / 8
        L := Real.sqrt 2
        alpha_gt_two := by norm_num
        c_gt := by norm_num
        c_lt := by norm_num
        gamma_pos := by norm_num
        L_pos := by positivity
        gamma_lt := by
          have hsq : Real.sqrt 2 < 2 := by
            rw [Real.sqrt_lt' (by norm_num)]
            norm_num
          have hden : 0 < 2 * Real.sqrt 2 := by positivity
          rw [lt_div_iff₀ hden]
          linarith }
    IsSaddlePoint f g Φ (1, 0) ∧
      (∃ zHat : ℝ × ℝ, IsSaddlePoint f g Φ zHat ∧
        Tendsto (fun k : ℕ ↦ toWeakSpace ℝ (WithLp 2 (ℝ × ℝ))
          (WithLp.toLp 2 (fastSaddle_x f g Φ p 2 2 2 1 1 1 k,
            fastSaddle_lam f g Φ p 2 2 2 1 1 1 k)))
          atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (ℝ × ℝ)) (WithLp.toLp 2 zHat)))) ∧
      (fun k : ℕ ↦
        ((f (fastSaddle_x f g Φ p 2 2 2 1 1 1 k)).toReal +
            Φ (fastSaddle_x f g Φ p 2 2 2 1 1 1 k, 0) - (g 0).toReal) -
          ((f 1).toReal + Φ (1, fastSaddle_lam f g Φ p 2 2 2 1 1 1 k) -
            (g (fastSaddle_lam f g Φ p 2 2 2 1 1 1 k)).toReal)) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  let f : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Ici (1 : ℝ))
  let g : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Ici (0 : ℝ))
  let Φ : ℝ × ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z.1 ^ 2 + z.2 * (z.1 - 3) - (1 / 2 : ℝ) * z.2 ^ 2
  let p : FastRFBParams :=
    { alpha := 4
      c := 5 / 2
      gamma := 1 / 8
      L := Real.sqrt 2
      alpha_gt_two := by norm_num
      c_gt := by norm_num
      c_lt := by norm_num
      gamma_pos := by norm_num
      L_pos := by positivity
      gamma_lt := by
        have hsq : Real.sqrt 2 < 2 := by
          rw [Real.sqrt_lt' (by norm_num)]
          norm_num
        have hden : 0 < 2 * Real.sqrt 2 := by positivity
        rw [lt_div_iff₀ hden]
        linarith }
  have hf_prop : VariationalAnalysis.IsProperPotential f :=
    ⟨VariationalAnalysis.charIndicator_ne_bot _, ⟨1, by simp [f]⟩⟩
  have hf_conv : Convex ℝ {q : ℝ × ℝ | f q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_Ici (1 : ℝ))
  have hf_lsc : LowerSemicontinuous f :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr isClosed_Ici
  have hg_prop : VariationalAnalysis.IsProperPotential g :=
    ⟨VariationalAnalysis.charIndicator_ne_bot _, ⟨0, by simp [g]⟩⟩
  have hg_conv : Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_Ici (0 : ℝ))
  have hg_lsc : LowerSemicontinuous g :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr isClosed_Ici
  have hgradX : ∀ x lam : ℝ, HasGradientAt (fun x' ↦ Φ (x', lam)) (x + lam) x := by
    intro x lam
    have hderiv : HasDerivAt (fun x' : ℝ ↦
        (1 / 2 : ℝ) * x' ^ 2 + lam * (x' - 3) - (1 / 2 : ℝ) * lam ^ 2) (x + lam) x := by
      have h1 : HasDerivAt (fun x' : ℝ ↦ (1 / 2 : ℝ) * x' ^ 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))
      have h2 : HasDerivAt (fun x' : ℝ ↦ lam * (x' - 3)) lam x := by
        simpa using ((hasDerivAt_id x).sub_const 3).const_mul lam
      simpa using (h1.add h2).sub_const ((1 / 2 : ℝ) * lam ^ 2)
    simpa [Φ] using hderiv.hasGradientAt
  have hgradY : ∀ x lam : ℝ, HasGradientAt (fun lam' ↦ Φ (x, lam')) (x - 3 - lam) lam := by
    intro x lam
    have hderiv : HasDerivAt (fun lam' : ℝ ↦
        (1 / 2 : ℝ) * x ^ 2 + lam' * (x - 3) - (1 / 2 : ℝ) * lam' ^ 2) (x - 3 - lam) lam := by
      have h1 : HasDerivAt (fun lam' : ℝ ↦ lam' * (x - 3)) (x - 3) lam := by
        simpa using (hasDerivAt_id lam).mul_const (x - 3)
      have h2 : HasDerivAt (fun lam' : ℝ ↦ (1 / 2 : ℝ) * lam' ^ 2) lam lam := by
        simpa using ((hasDerivAt_pow 2 lam).const_mul (1 / 2 : ℝ))
      have h12 : HasDerivAt (fun lam' : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + lam' * (x - 3))
          (0 + (x - 3)) lam := (hasDerivAt_const lam ((1 / 2 : ℝ) * x ^ 2)).add h1
      convert h12.sub h2 using 1
      ring
    simpa [Φ] using hderiv.hasGradientAt
  have hPhi_diff_x : ∀ lam : ℝ, Differentiable ℝ (fun x' ↦ Φ (x', lam)) :=
    fun lam x ↦ (hgradX x lam).differentiableAt
  have hPhi_diff_y : ∀ x : ℝ, Differentiable ℝ (fun lam' ↦ Φ (x, lam')) :=
    fun x lam ↦ (hgradY x lam).differentiableAt
  have hPhi_conv : ∀ lam : ℝ, ConvexOn ℝ Set.univ (fun x' ↦ Φ (x', lam)) := by
    intro lam
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    have hsq := (convexOn_half_norm_sub_sq (0 : ℝ)).2 (x := x₁) trivial (y := x₂) trivial ha hb hab
    simp only [sub_zero, Real.norm_eq_abs, sq_abs, smul_eq_mul] at hsq
    have haff : (a * x₁ + b * x₂ - 3) = a * (x₁ - 3) + b * (x₂ - 3) := by
      calc a * x₁ + b * x₂ - 3 = a * x₁ + b * x₂ - (a + b) * 3 := by rw [hab, one_mul]
        _ = a * (x₁ - 3) + b * (x₂ - 3) := by ring
    have hconst : (1 / 2 : ℝ) * lam ^ 2 =
        a * ((1 / 2 : ℝ) * lam ^ 2) + b * ((1 / 2 : ℝ) * lam ^ 2) := by
      calc (1 / 2 : ℝ) * lam ^ 2 = (a + b) * ((1 / 2 : ℝ) * lam ^ 2) := by rw [hab, one_mul]
        _ = a * ((1 / 2 : ℝ) * lam ^ 2) + b * ((1 / 2 : ℝ) * lam ^ 2) := by ring
    simp only [Φ, smul_eq_mul]
    nlinarith
  have hPhi_conc : ∀ x : ℝ, ConvexOn ℝ Set.univ (fun lam' ↦ -Φ (x, lam')) := by
    intro x
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    have hsq := (convexOn_half_norm_sub_sq (0 : ℝ)).2 (x := y₁) trivial (y := y₂) trivial ha hb hab
    simp only [sub_zero, Real.norm_eq_abs, sq_abs, smul_eq_mul] at hsq
    have hconst : (1 / 2 : ℝ) * x ^ 2 =
        a * ((1 / 2 : ℝ) * x ^ 2) + b * ((1 / 2 : ℝ) * x ^ 2) := by
      calc (1 / 2 : ℝ) * x ^ 2 = (a + b) * ((1 / 2 : ℝ) * x ^ 2) := by rw [hab, one_mul]
        _ = a * ((1 / 2 : ℝ) * x ^ 2) + b * ((1 / 2 : ℝ) * x ^ 2) := by ring
    simp only [Φ, smul_eq_mul]
    nlinarith
  have hPhi_lip : ∀ z₁ z₂ : WithLp 2 (ℝ × ℝ),
      ‖saddleGradOp Φ z₁ - saddleGradOp Φ z₂‖ ≤ p.L * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    have hgrad1 : ∀ x lam : ℝ, gradX Φ x lam = x + lam := fun x lam ↦ (hgradX x lam).gradient
    have hgrad2 : ∀ x lam : ℝ, gradY Φ x lam = x - 3 - lam := fun x lam ↦ (hgradY x lam).gradient
    have hnorm_sq : ‖saddleGradOp Φ z₁ - saddleGradOp Φ z₂‖ ^ 2 =
        (p.L * ‖z₁ - z₂‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        WithLp.prod_norm_sq_eq_of_L2]
      have h1 : (saddleGradOp Φ z₁ - saddleGradOp Φ z₂).fst =
          (z₁.fst - z₂.fst) + (z₁.snd - z₂.snd) := by
        change gradX Φ z₁.fst z₁.snd - gradX Φ z₂.fst z₂.snd = _
        rw [hgrad1, hgrad1]; ring
      have h2 : (saddleGradOp Φ z₁ - saddleGradOp Φ z₂).snd =
          -(z₁.fst - z₂.fst) + (z₁.snd - z₂.snd) := by
        change -gradY Φ z₁.fst z₁.snd - (-gradY Φ z₂.fst z₂.snd) = _
        rw [hgrad2, hgrad2]; ring
      have hzf : (z₁ - z₂).fst = z₁.fst - z₂.fst := rfl
      have hzs : (z₁ - z₂).snd = z₁.snd - z₂.snd := rfl
      rw [h1, h2, hzf, hzs]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    exact le_of_sq_le_sq hnorm_sq.le (mul_nonneg p.L_pos.le (norm_nonneg _))
  have hsaddle : IsSaddlePoint f g Φ (1, 0) := by
    refine ⟨by simp [f], by simp [g], fun x lam ↦ ⟨?_, ?_⟩⟩
    · by_cases hlam : (0 : ℝ) ≤ lam
      · have hf1 : f 1 = 0 := by simp [f]
        have hg0 : g 0 = 0 := by simp [g]
        have hgl : g lam = 0 := by simp [g, hlam]
        rw [saddleFun_def, saddleFun_def]
        simp only [hf1, hg0, hgl, zero_add, sub_zero, EReal.coe_le_coe_iff, Φ]
        nlinarith [sq_nonneg lam]
      · have hgl : g lam = ⊤ := VariationalAnalysis.charIndicator_of_notMem hlam
        rw [saddleFun_def, saddleFun_def]
        simp only [hgl, sub_eq_add_neg, EReal.neg_top, EReal.add_bot, bot_le]
    · by_cases hx : (1 : ℝ) ≤ x
      · have hf1 : f 1 = 0 := by simp [f]
        have hg0 : g 0 = 0 := by simp [g]
        have hfx : f x = 0 := by simp [f, hx]
        rw [saddleFun_def, saddleFun_def]
        simp only [hf1, hg0, hfx, zero_add, sub_zero, EReal.coe_le_coe_iff, Φ]
        nlinarith [sq_nonneg (x - 1)]
      · have hfx : f x = ⊤ := VariationalAnalysis.charIndicator_of_notMem hx
        have hg0 : g 0 = 0 := by simp [g]
        rw [saddleFun_def, saddleFun_def]
        simp only [hfx, hg0, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), sub_zero, le_top]
  obtain ⟨hconv, _, _, _, _, _, _, ho_gap⟩ :=
    fastSaddle_convergence p hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
      hPhi_diff_x hPhi_diff_y hPhi_conv hPhi_conc hPhi_lip 2 2 2 1 1 1 hsaddle
  exact ⟨hsaddle, hconv, ho_gap⟩

/-- Joint non-vacuity witness for `fastComposite_convergence` on `ℝ` with
$A = 2 \cdot \mathrm{id}$, $h(x) = \frac{1}{2} x^2$ ($L_{\nabla h} = 1$),
$f = \delta_{[0, \infty)}$, $g = \delta_{[2, \infty)}$, and KKT pair $(1, -1/2)$. -/
theorem fastComposite_convergence_witness_real :
    let A : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let h : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let f : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Ici (0 : ℝ))
    let g : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Ici (2 : ℝ))
    A ≠ 0 ∧ IsCompositeKKT f g h A (1, -1 / 2) ∧
      (∃ zHat : ℝ × ℝ, IsCompositeKKT f g h A zHat ∧
        Tendsto (fun k : ℕ ↦ toWeakSpace ℝ (WithLp 2 (ℝ × ℝ))
          (WithLp.toLp 2 (fastSaddle_x f (TauCeti.fenchelConjugate (innerₗ ℝ) g)
            (compositePhi h A 0)
            (mkCompositeFastRFBParams 4 (5 / 2) (1 / 10) 1 A
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
                have hA : ‖A‖ = 2 := by
                  simp [A, norm_smul, ContinuousLinearMap.norm_id]
                rw [hA]
                have hsq : Real.sqrt ((1 + 2 : ℝ) ^ 2 + 2 ^ 2) < 4 := by
                  rw [Real.sqrt_lt' (by norm_num)]; norm_num
                have hden : 0 < 2 * Real.sqrt ((1 + 2 : ℝ) ^ 2 + 2 ^ 2) := by positivity
                rw [lt_div_iff₀ hden]
                calc (1 / 10 : ℝ) * (2 * Real.sqrt ((1 + 2 : ℝ) ^ 2 + 2 ^ 2))
                    < (1 / 10 : ℝ) * (2 * 4) := by gcongr
                  _ < 1 := by norm_num))
            1 1 1 0 0 0 k,
            fastSaddle_lam f (TauCeti.fenchelConjugate (innerₗ ℝ) g)
            (compositePhi h A 0)
            (mkCompositeFastRFBParams 4 (5 / 2) (1 / 10) 1 A
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
                have hA : ‖A‖ = 2 := by
                  simp [A, norm_smul, ContinuousLinearMap.norm_id]
                rw [hA]
                have hsq : Real.sqrt ((1 + 2 : ℝ) ^ 2 + 2 ^ 2) < 4 := by
                  rw [Real.sqrt_lt' (by norm_num)]; norm_num
                have hden : 0 < 2 * Real.sqrt ((1 + 2 : ℝ) ^ 2 + 2 ^ 2) := by positivity
                rw [lt_div_iff₀ hden]
                calc (1 / 10 : ℝ) * (2 * Real.sqrt ((1 + 2 : ℝ) ^ 2 + 2 ^ 2))
                    < (1 / 10 : ℝ) * (2 * 4) := by gcongr
                  _ < 1 := by norm_num))
            1 1 1 0 0 0 k)))
          atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (ℝ × ℝ)) (WithLp.toLp 2 zHat)))) := by
  let A : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let h : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
  let f : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Ici (0 : ℝ))
  let g : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Ici (2 : ℝ))
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) h0
    simp [A] at h1
  have hA_norm : ‖A‖ = 2 := by simp [A, norm_smul, ContinuousLinearMap.norm_id]
  have hgamma_lt : (1 / 10 : ℝ) < 1 / (2 * Real.sqrt ((1 + ‖A‖) ^ 2 + ‖A‖ ^ 2)) := by
    rw [hA_norm]
    have hsq : Real.sqrt ((1 + 2 : ℝ) ^ 2 + 2 ^ 2) < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hden : 0 < 2 * Real.sqrt ((1 + 2 : ℝ) ^ 2 + 2 ^ 2) := by positivity
    rw [lt_div_iff₀ hden]
    calc (1 / 10 : ℝ) * (2 * Real.sqrt ((1 + 2 : ℝ) ^ 2 + 2 ^ 2))
        < (1 / 10 : ℝ) * (2 * 4) := by gcongr
      _ < 1 := by norm_num
  have hh_grad : ∀ x : ℝ, gradient h x = x := fun x ↦ by
    have hg := hasGradientAt_half_norm_sub_sq (0 : ℝ) x
    have heq : (fun y : ℝ ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2) = h := by
      ext y; simp [h, Real.norm_eq_abs, sq_abs]
    rw [heq] at hg
    simpa only [sub_zero] using hg.gradient
  have hh_diff : Differentiable ℝ h := fun x ↦ by
    have hg := hasGradientAt_half_norm_sub_sq (0 : ℝ) x
    have heq : (fun y : ℝ ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2) = h := by
      ext y; simp [h, Real.norm_eq_abs, sq_abs]
    rw [heq] at hg
    exact hg.differentiableAt
  have hh_conv : ConvexOn ℝ Set.univ h := by
    have hc := convexOn_half_norm_sub_sq (0 : ℝ)
    have heq : (fun y : ℝ ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2) = h := by
      ext y; simp [h, Real.norm_eq_abs, sq_abs]
    rwa [heq] at hc
  have hh_lip : ∀ x₁ x₂ : ℝ, ‖gradient h x₁ - gradient h x₂‖ ≤ 1 * ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    rw [hh_grad, hh_grad, one_mul]
  have hf_prop : VariationalAnalysis.IsProperPotential f :=
    ⟨VariationalAnalysis.charIndicator_ne_bot _, ⟨0, by simp [f]⟩⟩
  have hf_conv : Convex ℝ {q : ℝ × ℝ | f q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_Ici (0 : ℝ))
  have hf_lsc : LowerSemicontinuous f :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr isClosed_Ici
  have hg_prop : VariationalAnalysis.IsProperPotential g :=
    ⟨VariationalAnalysis.charIndicator_ne_bot _, ⟨2, by simp [g]⟩⟩
  have hg_conv : Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_Ici (2 : ℝ))
  have hg_lsc : LowerSemicontinuous g :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr isClosed_Ici
  have hkkt : IsCompositeKKT f g h A (1, -1 / 2) := by
    refine ⟨?_, ?_⟩
    · rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
      refine ⟨by norm_num, fun z _ ↦ ?_⟩
      have hadj : ContinuousLinearMap.adjoint A (-1 / 2) = -1 := by
        simp [A, ContinuousLinearMap.adjoint_id]
        norm_num
      simp [hh_grad, hadj]
    · rw [VariationalAnalysis.fenchelConjugate_charIndicator, TauCeti.mem_subdifferential_iff]
      have hval : VariationalAnalysis.supportFun (innerₗ ℝ) (Set.Ici (2 : ℝ)) (-1 / 2) =
          ((-1 : ℝ) : EReal) := by
        refine le_antisymm ?_ ?_
        · rw [VariationalAnalysis.supportFun_le_iff]
          intro y hy
          simp only [Set.mem_Ici] at hy
          simp only [innerₗ_apply_apply, RCLike.inner_apply, RCLike.conj_to_real,
            EReal.coe_le_coe_iff]
          linarith
        · simpa using VariationalAnalysis.le_supportFun (innerₗ ℝ)
            (show (2 : ℝ) ∈ Set.Ici (2 : ℝ) from le_rfl) (-1 / 2)
      refine ⟨by rw [hval]; exact EReal.coe_ne_bot _, by rw [hval]; exact EReal.coe_ne_top _, ?_⟩
      intro μ
      rw [hval]
      have hA1 : A 1 = 2 := by simp [A]
      rw [hA1]
      have hsub_eq : ((-1 : ℝ) : EReal) + ((innerₗ ℝ (μ - (-1 / 2)) 2 : ℝ) : EReal) =
          ((2 * μ : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        simp only [innerₗ_apply_apply, RCLike.inner_apply, RCLike.conj_to_real]
        ring
      rw [hsub_eq]
      have h2 := VariationalAnalysis.le_supportFun (innerₗ ℝ)
        (show (2 : ℝ) ∈ Set.Ici (2 : ℝ) from le_rfl) μ
      simpa only [innerₗ_apply_apply, RCLike.inner_apply, RCLike.conj_to_real, mul_comm] using h2
  obtain ⟨_, _, hconv, _⟩ :=
    fastComposite_convergence A 4 (5 / 2) (1 / 10) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgamma_lt
      hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hh_conv hh_diff hh_lip
      1 1 1 0 0 0 hkkt
  exact ⟨hA_ne, hkkt, hconv⟩

/-- Joint non-vacuity witness for `fastConic_convergence` on `EuclideanSpace ℝ (Fin 2)` with
$\mathcal{K} = \mathbb{R}_{\ge 0}^2$, $A = \mathrm{id} \ne 0$, $b = (2, 1)$,
$h(x) = \frac{1}{2} \|x - (3, 0)\|^2$, $f = \delta_{\mathcal{K}}$, and active/slack KKT pair
$((2, 0), (1, 0))$. -/
theorem fastConic_convergence_witness_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let K : ProperCone ℝ E := ProperCone.nonnegOrthant (Fin 2)
    let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let b : E := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1
    let c₀ : E := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (3 : ℝ) else 0
    let xStar : E := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0
    let lamStar : E := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0
    let h : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - c₀‖ ^ 2
    let f : E → EReal := VariationalAnalysis.charIndicator (K : Set E)
    A ≠ 0 ∧ K ≠ ⊥ ∧ IsConicKKT f h A b K (xStar, lamStar) ∧
      (∃ zHat : E × E, IsConicKKT f h A b K zHat ∧
        Tendsto (fun k : ℕ ↦ toWeakSpace ℝ (WithLp 2 (E × E))
          (WithLp.toLp 2 (fastSaddle_x f
            (VariationalAnalysis.charIndicator (ProperCone.innerDual (K : Set E) : Set E))
            (compositePhi h A b)
            (mkCompositeFastRFBParams 4 (5 / 2) (1 / 8) 1 A
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
                have hA : ‖A‖ = 1 := ContinuousLinearMap.norm_id
                rw [hA]
                have hsq : Real.sqrt ((1 + 1 : ℝ) ^ 2 + 1 ^ 2) < 3 := by
                  rw [Real.sqrt_lt' (by norm_num)]; norm_num
                have hden : 0 < 2 * Real.sqrt ((1 + 1 : ℝ) ^ 2 + 1 ^ 2) := by positivity
                rw [lt_div_iff₀ hden]
                calc (1 / 8 : ℝ) * (2 * Real.sqrt ((1 + 1 : ℝ) ^ 2 + 1 ^ 2))
                    < (1 / 8 : ℝ) * (2 * 3) := by gcongr
                  _ < 1 := by norm_num))
            0 0 0 0 0 0 k,
            fastSaddle_lam f
            (VariationalAnalysis.charIndicator (ProperCone.innerDual (K : Set E) : Set E))
            (compositePhi h A b)
            (mkCompositeFastRFBParams 4 (5 / 2) (1 / 8) 1 A
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
                have hA : ‖A‖ = 1 := ContinuousLinearMap.norm_id
                rw [hA]
                have hsq : Real.sqrt ((1 + 1 : ℝ) ^ 2 + 1 ^ 2) < 3 := by
                  rw [Real.sqrt_lt' (by norm_num)]; norm_num
                have hden : 0 < 2 * Real.sqrt ((1 + 1 : ℝ) ^ 2 + 1 ^ 2) := by positivity
                rw [lt_div_iff₀ hden]
                calc (1 / 8 : ℝ) * (2 * Real.sqrt ((1 + 1 : ℝ) ^ 2 + 1 ^ 2))
                    < (1 / 8 : ℝ) * (2 * 3) := by gcongr
                  _ < 1 := by norm_num))
            0 0 0 0 0 0 k)))
          atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (E × E)) (WithLp.toLp 2 zHat)))) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let K : ProperCone ℝ E := ProperCone.nonnegOrthant (Fin 2)
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let b : E := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1
  let c₀ : E := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (3 : ℝ) else 0
  let xStar : E := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0
  let lamStar : E := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0
  let h : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - c₀‖ ^ 2
  let f : E → EReal := VariationalAnalysis.charIndicator (K : Set E)
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun T : E →L[ℝ] E ↦ (T xStar).ofLp 0) h0
    norm_num [A, xStar] at h1
  have hK_ne : K ≠ ⊥ := fun hbot ↦ by
    have hx : xStar ∈ K := fun i ↦ by fin_cases i <;> simp [xStar]
    rw [hbot, ProperCone.mem_bot] at hx
    have h0 := congrArg (fun z : E ↦ z.ofLp 0) hx
    norm_num [xStar] at h0
  have hA_norm : ‖A‖ = 1 := ContinuousLinearMap.norm_id
  have hgamma_lt : (1 / 8 : ℝ) < 1 / (2 * Real.sqrt ((1 + ‖A‖) ^ 2 + ‖A‖ ^ 2)) := by
    rw [hA_norm]
    have hsq : Real.sqrt ((1 + 1 : ℝ) ^ 2 + 1 ^ 2) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hden : 0 < 2 * Real.sqrt ((1 + 1 : ℝ) ^ 2 + 1 ^ 2) := by positivity
    rw [lt_div_iff₀ hden]
    calc (1 / 8 : ℝ) * (2 * Real.sqrt ((1 + 1 : ℝ) ^ 2 + 1 ^ 2))
        < (1 / 8 : ℝ) * (2 * 3) := by gcongr
      _ < 1 := by norm_num
  have hh_grad : ∀ x : E, gradient h x = x - c₀ :=
    fun x ↦ (hasGradientAt_half_norm_sub_sq c₀ x).gradient
  have hh_diff : Differentiable ℝ h :=
    fun x ↦ (hasGradientAt_half_norm_sub_sq c₀ x).differentiableAt
  have hh_conv : ConvexOn ℝ Set.univ h := convexOn_half_norm_sub_sq c₀
  have hh_lip : ∀ x₁ x₂ : E, ‖gradient h x₁ - gradient h x₂‖ ≤ 1 * ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    rw [hh_grad, hh_grad, one_mul, sub_sub_sub_cancel_right]
  have hf_prop : VariationalAnalysis.IsProperPotential f :=
    ⟨VariationalAnalysis.charIndicator_ne_bot _, ⟨0, by simp [f]⟩⟩
  have hf_conv : Convex ℝ {q : E × ℝ | f q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr K.convex
  have hf_lsc : LowerSemicontinuous f :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr K.isClosed
  have hkkt : IsConicKKT f h A b K (xStar, lamStar) := by
    refine ⟨?_, ?_⟩
    · rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
      refine ⟨fun i ↦ by fin_cases i <;> simp [xStar], fun z _ ↦ ?_⟩
      have hadj : ContinuousLinearMap.adjoint A lamStar = lamStar := by
        simp [A, ContinuousLinearMap.adjoint_id]
      have hzero : gradient h xStar + ContinuousLinearMap.adjoint A lamStar = 0 := by
        rw [hh_grad, hadj]
        apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
        ext i
        change (xStar.ofLp i - c₀.ofLp i) + lamStar.ofLp i = 0
        fin_cases i <;> simp [xStar, c₀, lamStar]
        norm_num
      simp [hzero]
    · rw [VariationalAnalysis.mem_convexNormalCone_iff]
      have hsd : ProperCone.innerDual (K : Set E) = K := ProperCone.isSelfDual_nonnegOrthant (Fin 2)
      rw [hsd]
      refine ⟨fun i ↦ by fin_cases i <;> simp [lamStar], fun μ hμ ↦ ?_⟩
      have hμ' : ∀ i : Fin 2, 0 ≤ μ.ofLp i := hμ
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [A, ContinuousLinearMap.id_apply, RCLike.inner_apply, RCLike.conj_to_real]
      change (μ.ofLp 0 - lamStar.ofLp 0) * (xStar.ofLp 0 - b.ofLp 0) +
        (μ.ofLp 1 - lamStar.ofLp 1) * (xStar.ofLp 1 - b.ofLp 1) ≤ 0
      simp only [xStar, b, lamStar]
      norm_num
      linarith [hμ' 1]
  obtain ⟨_, _, hconv, _⟩ :=
    fastConic_convergence A b K 4 (5 / 2) (1 / 8) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgamma_lt
      hf_prop hf_conv hf_lsc hh_conv hh_diff hh_lip 0 0 0 0 0 0 hkkt
  exact ⟨hA_ne, hK_ne, hkkt, hconv⟩

end Section3Witnesses

end Papers.arxiv_2412_11505
