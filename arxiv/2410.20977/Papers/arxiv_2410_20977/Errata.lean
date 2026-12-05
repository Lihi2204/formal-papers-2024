module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, The Hung Tran, Monika Syga,
   "Primal-dual algorithm for weakly convex functions under sharpness conditions",
   arXiv:2410.20977, https://arxiv.org/abs/2410.20977v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20977.DualFirstAlgorithm
public import Papers.arxiv_2410_20977.PrimalFirstAlgorithm

import TauCeti.Data.EReal.Operations

/-!
# Formalization Notes and Verified Counterexamples

Concrete counterexamples on the real Hilbert space `ℝ` verifying every source erratum identified
in Bednarczuk, Tran, and Syga, *Primal-dual algorithm for weakly convex functions under sharpness
conditions* (`arXiv:2410.20977`), under standard Lean axioms. All examples instantiate the full
standing assumptions of the corresponding results.

## Main declarations

* `Papers.arxiv_2410_20977.erratum_544_gap_sign`: counterexample showing `- f⋆ (-L† y)`
  evaluates to `0 ≠ 1 = gapFun (lagrangian f g L) z`.
* `Papers.arxiv_2410_20977.erratum_1161_primalFirst_literal`: counterexample showing the
  literal `τ L† yₙ` primal-first step violates the one-step Lagrangian lower bound (`0 < 11 / 4`).
* `Papers.arxiv_2410_20977.erratum_988_dualFirst_nonmonotone_outside_ball` and
  `Papers.arxiv_2410_20977.erratum_1226_primalFirst_nonmonotone_outside_ball`: counterexamples
  showing both algorithms can strictly increase distance to `S` when starting outside the local
  convergence ball of radius `R = 1`.
* `Papers.arxiv_2410_20977.example7K`,
  `Papers.arxiv_2410_20977.erratum_2005_example7_origin_not_saddlePoint`,
  `Papers.arxiv_2410_20977.erratum_2005_example7_saddlePointSet_empty`, and
  `Papers.arxiv_2410_20977.erratum_2012_example7_radius_ne`: analysis of
  `|x| + |x² - 2| + x y - |y| - |y² - 2|`, showing `(0, 0)` is not a saddle point,
  `saddlePointSet` is empty, and the tube radius strictly exceeds `9 / 20 ≠ 0.3199`.

## Source correspondence

* `main.tex:544` (second line under `\label{eq: def sharpness Lagrangian inseparable}`):
  `erratum_544_gap_sign`.
* `main.tex:1161` (Algorithm 2):
  `erratum_1161_primalFirst_literal`.
* `main.tex:988-992` (Proposition 3):
  `erratum_988_dualFirst_nonmonotone_outside_ball`.
* `main.tex:1226-1230` (Proposition 5):
  `erratum_1226_primalFirst_nonmonotone_outside_ball`.
* `main.tex:2004-2015` (Example 7): `example7K`,
  `erratum_2005_example7_origin_not_saddlePoint`, `erratum_2005_example7_saddlePointSet_empty`,
  `erratum_2012_example7_radius_ne`.

## Formalization Notes

All four items above are verified against `arXiv:2410.20977v1` (`main.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2410_20977

noncomputable section

open Set
open scoped NNReal InnerProductSpace

/-! ### Shared real-Hilbert conjugate and proximal helpers -/

section Helpers

private lemma adjoint_id_real :
    ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ ℝ) = ContinuousLinearMap.id ℝ ℝ := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply]

private lemma proximalMap_eq_of_mem_strongSubdifferential {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {ρ : ℝ} {f : X → EReal} {σ : ℝ≥0}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_wc : IsRhoWeaklyConvex ρ f) (hσ : 0 < σ) (hσρ : (σ : ℝ) * ρ < 1) {z p₀ : X}
    (hp₀ : (σ : ℝ)⁻¹ • (z - p₀) ∈ TauCeti.strongSubdifferential (-ρ) f p₀) :
    TauCeti.proximalMap f σ z = p₀ := by
  set p := TauCeti.proximalMap f σ z
  have hp := smul_sub_proximalMap_mem_strongSubdifferential hf_prop hf_lsc hf_wc hσ hσρ z
  have hle := TauCeti.lam_mul_norm_sub_sq_le_inner_of_mem_strongSubdifferential hp hp₀
  have hdiff : (σ : ℝ)⁻¹ • (z - p) - (σ : ℝ)⁻¹ • (z - p₀) = -((σ : ℝ)⁻¹ • (p - p₀)) := by
    rw [← smul_sub, ← smul_neg]; congr 1; abel
  rw [hdiff, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hcoeff : 0 < (σ : ℝ)⁻¹ - ρ := by
    rw [← one_div, sub_pos, lt_div_iff₀ hσ_pos]; linarith
  have hsq : ‖p - p₀‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hcoeff) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma fenchelConjugate_half_sq (y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun w : ℝ ↦ ((w ^ 2 / 2 : ℝ) : EReal)) y =
      ((y ^ 2 / 2 : ℝ) : EReal) := by
  rw [fenchelConjugate_innerₗ_eq_iSup]
  refine le_antisymm (iSup_le fun w ↦ ?_) (le_iSup_of_le y ?_)
  · rw [Real.inner_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith [sq_nonneg (w - y)]
  · rw [Real.inner_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]; exact le_of_eq (by ring)

private lemma fenchelConjugate_unitBall (y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun w : ℝ ↦ if |w| ≤ 1 then (0 : EReal) else ⊤) y =
      ((|y| : ℝ) : EReal) := by
  rw [fenchelConjugate_innerₗ_eq_iSup]
  refine le_antisymm (iSup_le fun w ↦ ?_) (le_iSup_of_le (if 0 ≤ y then 1 else -1) ?_)
  · by_cases hw : |w| ≤ 1
    · simp only [hw, ↓reduceIte, sub_zero, Real.inner_apply, EReal.coe_le_coe_iff]
      have h1 : y * w ≤ |y * w| := le_abs_self _
      rw [abs_mul] at h1; nlinarith [abs_nonneg y]
    · simp only [hw, ↓reduceIte, EReal.sub_top, bot_le]
  · by_cases hy : 0 ≤ y
    · simp only [hy, ↓reduceIte, abs_one, le_refl, sub_zero, Real.inner_apply, mul_one,
        EReal.coe_le_coe_iff]
      exact (abs_of_nonneg hy).le
    · simp only [hy, ↓reduceIte, abs_neg, abs_one, le_refl, sub_zero, Real.inner_apply, mul_neg,
        mul_one, EReal.coe_le_coe_iff]
      exact (abs_of_neg (lt_of_not_ge hy)).le

private lemma convexOn_abs_add_affine (c a b : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ c * |x| + a * x + b) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : |s * x + t * y| ≤ s * |x| + t * |y| := by
    calc |s * x + t * y| ≤ |s * x| + |t * y| := abs_add_le _ _
      _ = s * |x| + t * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  have hb : s * b + t * b = b := by linear_combination b * hst
  nlinarith

private lemma norm_withLp_real_le_abs_add_abs (z : WithLp 2 (ℝ × ℝ)) :
    ‖z‖ ≤ |z.ofLp.1| + |z.ofLp.2| := by
  rw [WithLp.prod_norm_eq_of_L2 z, WithLp.ofLp_fst, WithLp.ofLp_snd,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  nlinarith [sq_abs z.fst, sq_abs z.snd, abs_nonneg z.fst, abs_nonneg z.snd]

private lemma infDist_singleton_zero_fst (a : ℝ) :
    Metric.infDist (WithLp.toLp 2 (a, (0 : ℝ))) {WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))} = |a| := by
  rw [Metric.infDist_singleton, dist_eq_norm,
    show WithLp.toLp 2 (a, (0 : ℝ)) - WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) =
      WithLp.toLp 2 (a, (0 : ℝ)) from
        congrArg (WithLp.toLp 2) (Prod.ext (sub_zero a) (sub_zero (0 : ℝ))),
    WithLp.prod_norm_eq_of_L2]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

end Helpers

/-! ### Counterexample 1: Duality gap sign discrepancy -/

section GapSign

/-- Duality gap sign discrepancy: for `f x = x ^ 2 / 2`, `g y = y ^ 2 / 2`, `L = id` on `ℝ`, and
`z = (0, 1)`, all standing assumptions hold and `gapFun (lagrangian f g L) z = 1`, while replacing
`+ f⋆ (-L† y)` by `- f⋆ (-L† y)` evaluates to `0 ≠ 1`. -/
theorem erratum_544_gap_sign :
    let f : ℝ → EReal := fun x ↦ ((x ^ 2 / 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ ((y ^ 2 / 2 : ℝ) : EReal)
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let z : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
    let fstar := TauCeti.fenchelConjugate (innerₗ ℝ) f
    let gstar := TauCeti.fenchelConjugate (innerₗ ℝ) g
    let gstar2 := TauCeti.fenchelConjugate (innerₗ ℝ) gstar
    TauCeti.IsProper f ∧ LowerSemicontinuous f ∧
      Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} ∧ IsRhoWeaklyConvex 0 f ∧
      TauCeti.IsProper g ∧ LowerSemicontinuous g ∧
      Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} ∧ IsRhoWeaklyConvex 0 g ∧
      (effDom f ∩ L ⁻¹' effDom g).Nonempty ∧
      (saddlePointSet (lagrangian f g L)).Nonempty ∧
      gapFun (lagrangian f g L) z = 1 ∧
      f z.ofLp.1 + gstar z.ofLp.2 + gstar2 (L z.ofLp.1) -
        fstar (-(ContinuousLinearMap.adjoint L z.ofLp.2)) = 0 ∧
      f z.ofLp.1 + gstar z.ofLp.2 + g (L z.ofLp.1) -
        fstar (-(ContinuousLinearMap.adjoint L z.ofLp.2)) = 0 ∧
      f z.ofLp.1 + gstar z.ofLp.2 + gstar2 (L z.ofLp.1) -
        fstar (-(ContinuousLinearMap.adjoint L z.ofLp.2)) ≠ gapFun (lagrangian f g L) z := by
  intro f g L z fstar gstar gstar2
  have hf_prop : TauCeti.IsProper f := TauCeti.isProper_coe _
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp ((continuous_id.pow 2).div_const 2)).lowerSemicontinuous
  have hf_conv : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} := by
    simpa [f, Real.norm_eq_abs, sq_abs] using TauCeti.convex_epigraph_half_norm_sq (H := ℝ)
  have hf_wc : IsRhoWeaklyConvex 0 f := by
    rw [isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq le_rfl (fun _ ↦ EReal.coe_ne_bot _)]
    simpa [f] using hf_conv
  have hdom : (effDom f ∩ L ⁻¹' effDom g).Nonempty := ⟨0, by simp [f, g, L]⟩
  have hnt (u : ℝ) : f u ≠ ⊤ := EReal.coe_ne_top _
  have hsad : (saddlePointSet (lagrangian f g L)).Nonempty := by
    refine ⟨WithLp.toLp 2 (0, 0), mem_saddlePointSet_iff.2 fun x y ↦ ?_⟩
    rw [lagrangian_of_ne_top g L (hnt _), lagrangian_of_ne_top g L (hnt _)]
    simp only [L, ContinuousLinearMap.id_apply, Real.inner_apply, f]
    dsimp only [g]; rw [fenchelConjugate_half_sq, fenchelConjugate_half_sq]
    norm_cast; nlinarith [sq_nonneg x, sq_nonneg y]
  have hgap : gapFun (lagrangian f g L) z = 1 := by
    rw [gapFun_lagrangian_eq hf_prop hf_prop hf_conv hf_lsc L z]
    dsimp only [z, L, f]
    rw [ContinuousLinearMap.id_apply, adjoint_id_real, ContinuousLinearMap.id_apply,
      fenchelConjugate_half_sq, fenchelConjugate_half_sq, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, ← EReal.coe_one, EReal.coe_eq_coe_iff]
    norm_num
  have hbiconj : gstar2 (L z.ofLp.1) = g (L z.ofLp.1) :=
    congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hf_conv hf_lsc hf_prop.ne_bot) (L z.ofLp.1)
  have hlit : f z.ofLp.1 + gstar z.ofLp.2 + g (L z.ofLp.1) -
      fstar (-(ContinuousLinearMap.adjoint L z.ofLp.2)) = 0 := by
    simp only [z, L, f, g, fstar, gstar, ContinuousLinearMap.id_apply,
      adjoint_id_real, fenchelConjugate_half_sq]
    norm_num
  have hlit2 : f z.ofLp.1 + gstar z.ofLp.2 + gstar2 (L z.ofLp.1) -
      fstar (-(ContinuousLinearMap.adjoint L z.ofLp.2)) = 0 := by rw [hbiconj]; exact hlit
  have hne : f z.ofLp.1 + gstar z.ofLp.2 + gstar2 (L z.ofLp.1) -
      fstar (-(ContinuousLinearMap.adjoint L z.ofLp.2)) ≠ gapFun (lagrangian f g L) z := by
    rw [hlit2, hgap]; norm_num
  exact ⟨hf_prop, hf_lsc, hf_conv, hf_wc, hf_prop, hf_lsc, hf_conv, hf_wc,
    hdom, hsad, hgap, hlit2, hlit, hne⟩

end GapSign

/-! ### Counterexample 2: Literal `τ L† yₙ` step in primal-first update -/

section PrimalFirstLiteral

/-- Literal primal-first step failure: with `f = 0`, `g y = y ^ 2 / 2`, `L = id` on `ℝ`, `ρ = 0`,
`σ = 1 / 4`, `τ = 1`, `θ = 0`, `(x₀, y₀) = (0, 1)`, and test point `(x, y) = (0, 0)`, all
standing and step-size hypotheses hold, yet the literal `τ L† yₙ` iterate gives
`z 1 = (-1, 0)` where the one-step Lagrangian difference `0` violates the quadratic lower bound
`11 / 4`. -/
theorem erratum_1161_primalFirst_literal :
    let f : ℝ → EReal := fun _ ↦ (0 : EReal)
    let g : ℝ → EReal := fun y ↦ ((y ^ 2 / 2 : ℝ) : EReal)
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let ρ : ℝ := 0
    let σ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
    let τ : ℝ≥0 := 1
    let θ : ℝ := 0
    let x₀ : ℝ := 0
    let y₀ : ℝ := 1
    let z := primalFirstLiteralIterates f g L σ τ θ x₀ y₀
    let rhs : ℝ :=
      (1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)) *
          ‖(0 : ℝ) - (z 1).ofLp.2‖ ^ 2 -
        1 / (2 * (τ : ℝ)) * ‖(0 : ℝ) - (z 0).ofLp.2‖ ^ 2 +
        (1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)) *
          ‖(z 0).ofLp.2 - (z 1).ofLp.2‖ ^ 2 +
        (1 - (σ : ℝ) * ρ - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) *
          ‖(0 : ℝ) - (z 1).ofLp.1‖ ^ 2 -
        1 / (2 * (σ : ℝ)) * ‖(0 : ℝ) - (z 0).ofLp.1‖ ^ 2 +
        (1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) *
          ‖(z 0).ofLp.1 - (z 1).ofLp.1‖ ^ 2
    TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ IsRhoWeaklyConvex ρ f ∧
      TauCeti.IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} ∧
      x₀ ∈ effDom f ∩ L ⁻¹' effDom g ∧
      WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈ saddlePointSet (lagrangian f g L) ∧
      0 < σ ∧ 0 < τ ∧ (σ : ℝ) * ρ < 1 ∧
      Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 ∧ θ ∈ Set.Icc (0 : ℝ) 1 ∧
      z 1 = WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ)) ∧
      lagrangian f g L 0 (z 1).ofLp.2 - lagrangian f g L (z 1).ofLp.1 0 = 0 ∧
      (rhs : EReal) = ((11 / 4 : ℝ) : EReal) ∧
      ¬ ((rhs : EReal) ≤ lagrangian f g L 0 (z 1).ofLp.2 - lagrangian f g L (z 1).ofLp.1 0) := by
  intro f g L ρ σ τ θ x₀ y₀ z rhs
  have hσ_coe : (σ : ℝ) = 1 / 4 := rfl
  have hf_prop : TauCeti.IsProper f := TauCeti.isProper_coe (fun _ : ℝ ↦ (0 : ℝ))
  have hf_lsc : LowerSemicontinuous f := lowerSemicontinuous_const
  have hf_wc : IsRhoWeaklyConvex ρ f := by
    rw [show f = fun _ : ℝ ↦ ((0 : ℝ) : EReal) from rfl, show ρ = 0 from rfl,
      isRhoWeaklyConvex_coe_iff_isWeaklyConvex le_rfl, NonsmoothOptimization.isWeaklyConvex_iff]
    refine ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ ?_⟩; simp
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_coe _
  have hg_lsc : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp ((continuous_id.pow 2).div_const 2)).lowerSemicontinuous
  have hg_conv : Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} := by
    simpa [g, Real.norm_eq_abs, sq_abs] using TauCeti.convex_epigraph_half_norm_sq (H := ℝ)
  have hdom : x₀ ∈ effDom f ∩ L ⁻¹' effDom g := by simp [f, g, L, x₀]
  have hnt (u : ℝ) : f u ≠ ⊤ := EReal.coe_ne_top _
  have hsad : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈ saddlePointSet (lagrangian f g L) := by
    rw [mem_saddlePointSet_iff]; intro x y
    rw [lagrangian_of_ne_top g L (hnt _), lagrangian_of_ne_top g L (hnt _)]
    simp only [L, ContinuousLinearMap.id_apply, Real.inner_apply, f]
    dsimp only [g]; rw [fenchelConjugate_half_sq, fenchelConjugate_half_sq]
    norm_cast; nlinarith [sq_nonneg y]
  have hσ_pos : 0 < σ := NNReal.coe_pos.mp (by rw [hσ_coe]; norm_num)
  have hτ_pos : 0 < τ := one_pos
  have hσρ : (σ : ℝ) * ρ < 1 := by rw [hσ_coe]; norm_num [ρ]
  have hnormL : ‖L‖ = 1 := ContinuousLinearMap.norm_id
  have hsqrt : Real.sqrt ((σ : ℝ) * (τ : ℝ)) = 1 / 2 := by
    rw [hσ_coe, show (τ : ℝ) = 1 from rfl, mul_one,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hL_lt : Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 := by rw [hnormL, hsqrt]; norm_num
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by norm_num [θ]
  have hprox_f : TauCeti.proximalMap f σ (-1 : ℝ) = -1 := by
    refine proximalMap_eq_of_mem_strongSubdifferential hf_prop hf_lsc hf_wc hσ_pos hσρ ?_
    rw [sub_self, smul_zero, TauCeti.mem_strongSubdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x ↦ ?_⟩
    dsimp only [f]; rw [← EReal.coe_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]; simp [ρ]
  have hprox_gs :
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) g) τ (0 : ℝ) = 0 := by
    have hgs : TauCeti.fenchelConjugate (innerₗ ℝ) g =
        fun w : ℝ ↦ ((‖w‖ ^ 2 / 2 : ℝ) : EReal) := by
      ext w; rw [fenchelConjugate_half_sq, Real.norm_eq_abs, sq_abs]
    rw [hgs, TauCeti.proximalMap_half_norm_sq, smul_zero]
  have hz1 : z 1 = WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ)) := by
    dsimp only [z]
    rw [primalFirstLiteralIterates_succ, primalFirstLiteralIterates_zero,
      primalFirstLiteralStep_def, WithLp.ofLp_toLp]
    have harg1 : x₀ - (τ : ℝ) • ContinuousLinearMap.adjoint L y₀ = -1 := by
      rw [adjoint_id_real, ContinuousLinearMap.id_apply]; norm_num [x₀, y₀, τ]
    change WithLp.toLp 2 (TauCeti.proximalMap f σ (x₀ - (τ : ℝ) • ContinuousLinearMap.adjoint L y₀),
      _) = _
    rw [harg1, hprox_f]
    have harg2 : y₀ + (τ : ℝ) • L (-1 + θ • (-1 - x₀)) = 0 := by
      rw [ContinuousLinearMap.id_apply]; norm_num [x₀, y₀, τ, θ]
    rw [harg2, hprox_gs]
  have hlag : lagrangian f g L 0 (z 1).ofLp.2 - lagrangian f g L (z 1).ofLp.1 0 = 0 := by
    rw [hz1, lagrangian_of_ne_top g L (hnt _), lagrangian_of_ne_top g L (hnt _)]
    simp [f, g, L, fenchelConjugate_half_sq]
  have hrhs : (rhs : EReal) = ((11 / 4 : ℝ) : EReal) := by
    have h0 : z 0 = WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) := rfl
    dsimp only [rhs]; rw [hz1, h0, hnormL, hsqrt, hσ_coe, show (τ : ℝ) = 1 from rfl]
    simp only [Real.norm_eq_abs]; norm_num [θ, ρ]
  have hnot :
      ¬ ((rhs : EReal) ≤ lagrangian f g L 0 (z 1).ofLp.2 - lagrangian f g L (z 1).ofLp.1 0) := by
    rw [hrhs, hlag, ← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num
  exact ⟨hf_prop, hf_lsc, hf_wc, hg_prop, hg_lsc, hg_conv, hdom, hsad,
    hσ_pos, hτ_pos, hσρ, hL_lt, hθ_mem, hz1, hlag, hrhs, hnot⟩

end PrimalFirstLiteral

/-! ### Counterexample 3: Unqualified distance monotonicity outside the local ball -/

section NonmonotoneOutsideBall

private lemma ce3_f_props :
    let f : ℝ → EReal := fun x ↦ ((max (3 * |x| - x ^ 2) |x| : ℝ) : EReal)
    TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ IsRhoWeaklyConvex 2 f := by
  intro f
  refine ⟨TauCeti.isProper_coe _, ?_, ?_⟩
  · exact (continuous_coe_real_ereal.comp
      (((continuous_const.mul continuous_abs).sub (continuous_id.pow 2)).max
        continuous_abs)).lowerSemicontinuous
  · rw [isRhoWeaklyConvex_coe_iff_isWeaklyConvex (by norm_num),
      NonsmoothOptimization.isWeaklyConvex_iff]
    have heq : (fun x : ℝ ↦ max (3 * |x| - x ^ 2) |x| + 2 / 2 * ‖x‖ ^ 2) =
        fun x : ℝ ↦ max (3 * |x|) (|x| + x ^ 2) := by
      ext x; rw [Real.norm_eq_abs, sq_abs, div_self two_ne_zero, one_mul]
      rcases le_total (3 * |x| - x ^ 2) |x| with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    rw [heq]
    have hc1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ 3 * |x|) := by
      convert convexOn_abs_add_affine 3 0 0 (by norm_num) using 1
      ext x; simp
    have hc2 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| + x ^ 2) := by
      have hsq : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
            a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by
          have hsq' : (a * x + b * y) ^ 2 =
              (a + b) * (a * x ^ 2 + b * y ^ 2) - a * b * (x - y) ^ 2 := by ring
          rw [hsq']; ring
        rw [hab, sub_self, zero_mul, add_zero] at hid
        linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
      convert (convexOn_abs_add_affine 1 0 0 zero_le_one).add hsq using 1
      ext x; simp
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, max_le_iff]
    exact ⟨(hc1.2 (mem_univ x) (mem_univ y) ha hb hab).trans
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)),
      (hc2.2 (mem_univ x) (mem_univ y) ha hb hab).trans
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))⟩

private lemma ce3_g_props :
    let g : ℝ → EReal := fun y ↦ if |y| ≤ 1 then (0 : EReal) else ⊤
    TauCeti.IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} := by
  intro g
  refine ⟨TauCeti.isProper_iff.2 ⟨fun y ↦ by dsimp only [g]; split_ifs <;> simp,
      ⟨0, by simp [g]⟩⟩, ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    induction a using EReal.rec with
    | bot =>
      have hpre : g ⁻¹' Set.Ioi ⊥ = Set.univ := by
        ext y; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true, g]
        split_ifs <;> simp
      rw [hpre]; exact isOpen_univ
    | top =>
      have hpre : g ⁻¹' Set.Ioi ⊤ = ∅ := by ext y; simp
      rw [hpre]; exact isOpen_empty
    | coe r =>
      by_cases hr : r < 0
      · have hpre : g ⁻¹' Set.Ioi (r : EReal) = Set.univ := by
          ext y; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true, g]
          split_ifs
          · exact EReal.coe_lt_coe_iff.2 hr
          · exact EReal.coe_lt_top _
        rw [hpre]; exact isOpen_univ
      · have hpre : g ⁻¹' Set.Ioi (r : EReal) = (Set.Icc (-1 : ℝ) 1)ᶜ := by
          ext y; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_Icc, g]
          rw [← abs_le]
          split_ifs with hy
          · simp [hy, not_lt.mp hr]
          · simp [hy, EReal.coe_lt_top]
        rw [hpre]; exact isClosed_Icc.isOpen_compl
  · have hepi : {q : ℝ × ℝ | g q.1 ≤ q.2} = {q : ℝ × ℝ | |q.1| ≤ 1 ∧ 0 ≤ q.2} := by
      ext ⟨y, r⟩; simp only [Set.mem_ofPred_eq, g]
      split_ifs with hy
      · simp [hy]
      · simp [hy, not_le_of_gt (EReal.coe_lt_top r)]
    rw [hepi]
    intro ⟨y₁, r₁⟩ hy₁ ⟨y₂, r₂⟩ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hy₁ hy₂ ⊢
    refine ⟨?_, by nlinarith [hy₁.2, hy₂.2]⟩
    calc |a * y₁ + b * y₂| ≤ |a * y₁| + |b * y₂| := abs_add_le _ _
      _ = a * |y₁| + b * |y₂| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by nlinarith [hy₁.1, hy₂.1]
      _ = 1 := by linear_combination hab

private lemma ce3_saddle_and_sharp :
    let f : ℝ → EReal := fun x ↦ ((max (3 * |x| - x ^ 2) |x| : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ if |y| ≤ 1 then (0 : EReal) else ⊤
    let L : ℝ →L[ℝ] ℝ := 0
    saddlePointSet (lagrangian f g L) = {WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))} ∧
      IsInfSharpLagrangian (lagrangian f g L) 1 := by
  intro f g L
  have hnt (u : ℝ) : f u ≠ ⊤ := EReal.coe_ne_top _
  have hlag (x y : ℝ) :
      lagrangian f g L x y = ((max (3 * |x| - x ^ 2) |x| - |y| : ℝ) : EReal) := by
    rw [lagrangian_of_ne_top g L (hnt _)]
    dsimp only [g]; rw [fenchelConjugate_unitBall]; simp [f, L]
  have hsad : saddlePointSet (lagrangian f g L) = {WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))} := by
    ext z; rw [mem_saddlePointSet_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      have h00 := hz 0 0; rw [hlag, hlag, EReal.coe_le_coe_iff] at h00
      simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, max_self] at h00
      have hax : |z.ofLp.1| ≤ max (3 * |z.ofLp.1| - z.ofLp.1 ^ 2) |z.ofLp.1| := le_max_right _ _
      have hx0 : z.ofLp.1 = 0 := abs_eq_zero.mp (by
        linarith [abs_nonneg z.ofLp.1, abs_nonneg z.ofLp.2])
      have hy0 : z.ofLp.2 = 0 := abs_eq_zero.mp (by
        linarith [abs_nonneg z.ofLp.1, abs_nonneg z.ofLp.2])
      exact congrArg (WithLp.toLp 2) (Prod.ext hx0 hy0)
    · rintro rfl x y; rw [hlag, hlag, EReal.coe_le_coe_iff]
      simp only [abs_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, max_self, zero_sub]
      linarith [le_max_right (3 * |x| - x ^ 2) |x|, abs_nonneg x, abs_nonneg y]
  refine ⟨hsad, ⟨by rw [hsad]; exact Set.singleton_nonempty _, one_pos, fun z ↦ ?_⟩⟩
  rw [hsad, Metric.infDist_singleton, dist_eq_norm,
    show WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero, one_mul]
  have hmod : modGapFun (lagrangian f g L) z =
      ((max (3 * |z.ofLp.1| - z.ofLp.1 ^ 2) |z.ofLp.1| + |z.ofLp.2| : ℝ) : EReal) := by
    have hmem : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈ saddlePointSet (lagrangian f g L) := by
      rw [hsad]; exact Set.mem_singleton _
    refine le_antisymm ?_ (le_iInf fun s ↦ ?_)
    · refine (modGapFun_le z hmem).trans_eq ?_
      rw [hlag, hlag]
      simp only [abs_zero, mul_zero, zero_pow two_ne_zero, sub_zero, max_self, zero_sub]
      rw [← EReal.coe_sub, sub_neg_eq_add]
    · have hs : s.1 = WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) := by simpa [hsad] using s.2
      rw [hs, hlag, hlag]
      simp only [abs_zero, mul_zero, zero_pow two_ne_zero, sub_zero, max_self, zero_sub]
      rw [← EReal.coe_sub, sub_neg_eq_add]
  rw [hmod, EReal.coe_le_coe_iff]
  exact (norm_withLp_real_le_abs_add_abs z).trans
    (add_le_add (le_max_right (3 * |z.ofLp.1| - z.ofLp.1 ^ 2) |z.ofLp.1|) le_rfl)

private lemma ce3_proximal_f :
    let f : ℝ → EReal := fun x ↦ ((max (3 * |x| - x ^ 2) |x| : ℝ) : EReal)
    let σ : ℝ≥0 := ⟨2 / 5, by norm_num⟩
    TauCeti.proximalMap f σ (17 / 10 : ℝ) = 2 := by
  intro f σ
  have hσ_coe : (σ : ℝ) = 2 / 5 := rfl
  obtain ⟨hf_prop, hf_lsc, hf_wc⟩ := ce3_f_props
  refine proximalMap_eq_of_mem_strongSubdifferential hf_prop hf_lsc hf_wc
    (NNReal.coe_pos.mp (by rw [hσ_coe]; norm_num)) (by rw [hσ_coe]; norm_num) ?_
  rw [TauCeti.mem_strongSubdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x ↦ ?_⟩
  have hsmul : ((σ : ℝ)⁻¹ • ((17 / 10 : ℝ) - 2)) = (-3 / 4 : ℝ) := by
    rw [smul_eq_mul, hσ_coe]; norm_num
  rw [hsmul, Real.inner_apply, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hf2 : max (3 * |(2 : ℝ)| - (2 : ℝ) ^ 2) |(2 : ℝ)| = 2 := by norm_num
  rw [hf2]
  by_cases hx0 : 0 ≤ x
  · by_cases hx2 : x ≤ 2
    · refine le_trans ?_ (le_max_left _ _); rw [abs_of_nonneg hx0]; nlinarith
    · refine le_trans ?_ (le_max_right _ _)
      have hx2' : 2 < x := lt_of_not_ge hx2
      rw [abs_of_nonneg hx0]; nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    rw [abs_of_neg (lt_of_not_ge hx0)]; nlinarith [sq_nonneg x]

private lemma ce3_proximal_gstar :
    let g : ℝ → EReal := fun y ↦ if |y| ≤ 1 then (0 : EReal) else ⊤
    let τ : ℝ≥0 := ⟨2 / 5, by norm_num⟩
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) g) τ (0 : ℝ) = 0 := by
  intro g τ
  have hτ_coe : (τ : ℝ) = 2 / 5 := rfl
  obtain ⟨hg_prop, hg_lsc, hg_conv⟩ := ce3_g_props
  have hwc : IsRhoWeaklyConvex 0 (TauCeti.fenchelConjugate (innerₗ ℝ) g) := by
    rw [isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq le_rfl]
    · simpa using TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) g
    · intro w; obtain ⟨w₀, hw₀⟩ := hg_prop.exists_ne_top
      exact TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hw₀ w
  refine proximalMap_eq_of_mem_strongSubdifferential
    (TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g) hwc
    (NNReal.coe_pos.mp (by rw [hτ_coe]; norm_num)) (by rw [hτ_coe]; norm_num) ?_
  rw [sub_self, smul_zero, TauCeti.mem_strongSubdifferential_iff]
  refine ⟨?_, ?_, fun y ↦ ?_⟩
  · rw [fenchelConjugate_unitBall]; exact EReal.coe_ne_bot _
  · rw [fenchelConjugate_unitBall]; exact EReal.coe_ne_top _
  · simp [fenchelConjugate_unitBall, abs_nonneg]

/-- Non-monotonicity of `dualFirstIterates` outside the local convergence ball `R = 1`: with
`f x = max (3|x| - x²) |x|`, `g` the indicator of `[-1, 1]`, `L = 0`, `ρ = 2`, `μ = 1`,
`σ = τ = 2 / 5`, `θ = 0`, and `(x₀, y₀) = (17 / 10, 0)`, all standing and step-size hypotheses
hold, `R = 1`, `z 1 = (2, 0)`, and `dist (z 1) S = 2 > 17 / 10 = dist (z 0) S`. -/
theorem erratum_988_dualFirst_nonmonotone_outside_ball :
    let f : ℝ → EReal := fun x ↦ ((max (3 * |x| - x ^ 2) |x| : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ if |y| ≤ 1 then (0 : EReal) else ⊤
    let L : ℝ →L[ℝ] ℝ := 0
    let ρ : ℝ := 2
    let μ : ℝ := 1
    let σ : ℝ≥0 := ⟨2 / 5, by norm_num⟩
    let τ : ℝ≥0 := ⟨2 / 5, by norm_num⟩
    let θ : ℝ := 0
    let x₀ : ℝ := 17 / 10
    let y₀ : ℝ := 0
    let z := dualFirstIterates f g L σ τ θ x₀ y₀
    let S := saddlePointSet (lagrangian f g L)
    let A : ℝ := min ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)))
    let R : ℝ := μ / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - A)
    TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ IsRhoWeaklyConvex ρ f ∧
      TauCeti.IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} ∧
      x₀ ∈ effDom f ∩ L ⁻¹' effDom g ∧
      0 < σ ∧ 0 < τ ∧ θ ∈ Set.Icc (0 : ℝ) 1 ∧
      (σ : ℝ) * ρ + θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 ∧
      Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 ∧
      (0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ)) ∧
      S = {WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))} ∧
      IsInfSharpLagrangian (lagrangian f g L) μ ∧ R = 1 ∧
      z 1 = WithLp.toLp 2 ((2 : ℝ), (0 : ℝ)) ∧
      Metric.infDist (z 0) S = 17 / 10 ∧ Metric.infDist (z 1) S = 2 ∧
      Metric.infDist (z 0) S < Metric.infDist (z 1) S ∧
      ¬ Metric.infDist (z 1) S ≤ Metric.infDist (z 0) S := by
  intro f g L ρ μ σ τ θ x₀ y₀ z S A R
  have hσ_coe : (σ : ℝ) = 2 / 5 := rfl
  obtain ⟨hf_prop, hf_lsc, hf_wc⟩ := ce3_f_props
  obtain ⟨hg_prop, hg_lsc, hg_conv⟩ := ce3_g_props
  obtain ⟨hS, hsharp⟩ := ce3_saddle_and_sharp
  have hdom : x₀ ∈ effDom f ∩ L ⁻¹' effDom g := ⟨EReal.coe_ne_top _, by simp [g, L]⟩
  have hσ_pos : 0 < σ := NNReal.coe_pos.mp (by rw [hσ_coe]; norm_num)
  have hτ_pos : 0 < τ := NNReal.coe_pos.mp (by rw [hσ_coe]; norm_num)
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by norm_num [θ]
  have hstep : (σ : ℝ) * ρ + θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 := by
    rw [hσ_coe]; simp [L, θ]; norm_num [ρ]
  have hL_lt : Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 := by simp [L]
  have hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ) := Or.inl (by norm_num [ρ])
  have hR : R = 1 := by
    have hA : A = 1 / 4 := by
      dsimp only [A]; rw [hσ_coe]; simp only [L, norm_zero, mul_zero, sub_zero]
      norm_num [ρ]
    dsimp only [R]; rw [hA, hσ_coe]; norm_num [μ]
  have hz1 : z 1 = WithLp.toLp 2 ((2 : ℝ), (0 : ℝ)) := by
    dsimp only [z]
    rw [dualFirstIterates_succ, dualFirstIterates_zero, dualFirstStep_def, WithLp.ofLp_toLp]
    simp only [L, zero_apply, map_zero]
    have hy1 : TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) g) τ
        (y₀ + (τ : ℝ) • (0 : ℝ)) = 0 := by rw [smul_zero, add_zero]; exact ce3_proximal_gstar
    have hx1 : TauCeti.proximalMap f σ (x₀ - (σ : ℝ) • (0 : ℝ)) = 2 := by
      rw [smul_zero, sub_zero]; exact ce3_proximal_f
    rw [hy1, hx1]
  have hd0 : Metric.infDist (z 0) S = 17 / 10 := by
    dsimp only [S]
    rw [show z 0 = WithLp.toLp 2 ((17 / 10 : ℝ), (0 : ℝ)) from rfl, hS, infDist_singleton_zero_fst]
    norm_num
  have hd1 : Metric.infDist (z 1) S = 2 := by
    dsimp only [S]; rw [hz1, hS, infDist_singleton_zero_fst]; norm_num
  have hlt : Metric.infDist (z 0) S < Metric.infDist (z 1) S := by linarith
  exact ⟨hf_prop, hf_lsc, hf_wc, hg_prop, hg_lsc, hg_conv, hdom, hσ_pos, hτ_pos, hθ_mem,
    hstep, hL_lt, hnondeg, hS, hsharp, hR, hz1, hd0, hd1, hlt, not_le_of_gt hlt⟩

/-- Non-monotonicity of `primalFirstIterates` outside the local convergence ball `R₁ = 1`: with
`f x = max (3|x| - x²) |x|`, `g` the indicator of `[-1, 1]`, `L = 0`, `ρ = 2`, `μ = 1`,
`σ = τ = 2 / 5`, `θ = 0`, and `(x₀, y₀) = (17 / 10, 0)`, all standing and step-size hypotheses
hold, `primalFirstRadius = 1`, `z 1 = (2, 0)`, and `dist (z 1) S = 2 > 17 / 10 = dist (z 0) S`. -/
theorem erratum_1226_primalFirst_nonmonotone_outside_ball :
    let f : ℝ → EReal := fun x ↦ ((max (3 * |x| - x ^ 2) |x| : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ if |y| ≤ 1 then (0 : EReal) else ⊤
    let L : ℝ →L[ℝ] ℝ := 0
    let ρ : ℝ := 2
    let μ : ℝ := 1
    let σ : ℝ≥0 := ⟨2 / 5, by norm_num⟩
    let τ : ℝ≥0 := ⟨2 / 5, by norm_num⟩
    let θ : ℝ := 0
    let x₀ : ℝ := 17 / 10
    let y₀ : ℝ := 0
    let z := primalFirstIterates f g L σ τ θ x₀ y₀
    let S := saddlePointSet (lagrangian f g L)
    let R := primalFirstRadius σ τ ρ θ μ ‖L‖
    TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ IsRhoWeaklyConvex ρ f ∧
      TauCeti.IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} ∧
      x₀ ∈ effDom f ∩ L ⁻¹' effDom g ∧
      0 < σ ∧ 0 < τ ∧ θ ∈ Set.Icc (0 : ℝ) 1 ∧
      (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 ∧
      (0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ)) ∧
      S = {WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))} ∧
      IsInfSharpLagrangian (lagrangian f g L) μ ∧ R = 1 ∧
      z 1 = WithLp.toLp 2 ((2 : ℝ), (0 : ℝ)) ∧
      Metric.infDist (z 0) S = 17 / 10 ∧ Metric.infDist (z 1) S = 2 ∧
      Metric.infDist (z 0) S ^ 2 < Metric.infDist (z 1) S ^ 2 ∧
      ¬ Metric.infDist (z 1) S ^ 2 ≤ Metric.infDist (z 0) S ^ 2 := by
  intro f g L ρ μ σ τ θ x₀ y₀ z S R
  have hσ_coe : (σ : ℝ) = 2 / 5 := rfl
  obtain ⟨hf_prop, hf_lsc, hf_wc⟩ := ce3_f_props
  obtain ⟨hg_prop, hg_lsc, hg_conv⟩ := ce3_g_props
  obtain ⟨hS, hsharp⟩ := ce3_saddle_and_sharp
  have hdom : x₀ ∈ effDom f ∩ L ⁻¹' effDom g := ⟨EReal.coe_ne_top _, by simp [g, L]⟩
  have hσ_pos : 0 < σ := NNReal.coe_pos.mp (by rw [hσ_coe]; norm_num)
  have hτ_pos : 0 < τ := NNReal.coe_pos.mp (by rw [hσ_coe]; norm_num)
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by norm_num [θ]
  have hstep : (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 := by
    rw [hσ_coe]; simp [L]; norm_num [ρ]
  have hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ) := Or.inl (by norm_num [ρ])
  have hR : R = 1 := by
    dsimp only [R]; rw [primalFirstRadius_apply, primalFirstCoeff_apply, hσ_coe]
    simp only [L, norm_zero, mul_zero, sub_zero]; norm_num [ρ, μ]
  have hz1 : z 1 = WithLp.toLp 2 ((2 : ℝ), (0 : ℝ)) := by
    dsimp only [z]
    rw [primalFirstIterates_succ, primalFirstIterates_zero, primalFirstStep_def, WithLp.ofLp_toLp]
    simp only [L, map_zero, zero_apply]
    have hx1 : TauCeti.proximalMap f σ (x₀ - (σ : ℝ) • (0 : ℝ)) = 2 := by
      rw [smul_zero, sub_zero]; exact ce3_proximal_f
    have hy1 : TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) g) τ
        (y₀ + (τ : ℝ) • (0 : ℝ)) = 0 := by rw [smul_zero, add_zero]; exact ce3_proximal_gstar
    rw [hx1, hy1]
  have hd0 : Metric.infDist (z 0) S = 17 / 10 := by
    dsimp only [S]
    rw [show z 0 = WithLp.toLp 2 ((17 / 10 : ℝ), (0 : ℝ)) from rfl, hS, infDist_singleton_zero_fst]
    norm_num
  have hd1 : Metric.infDist (z 1) S = 2 := by
    dsimp only [S]; rw [hz1, hS, infDist_singleton_zero_fst]; norm_num
  have hsq : Metric.infDist (z 0) S ^ 2 < Metric.infDist (z 1) S ^ 2 := by rw [hd0, hd1]; norm_num
  exact ⟨hf_prop, hf_lsc, hf_wc, hg_prop, hg_lsc, hg_conv, hdom, hσ_pos, hτ_pos, hθ_mem,
    hstep, hnondeg, hS, hsharp, hR, hz1, hd0, hd1, hsq, not_le_of_gt hsq⟩

end NonmonotoneOutsideBall

/-! ### Counterexample 4: Empty saddle-point set and tube-radius mismatch -/

section Example7Errata

/-- Numerical-experiment saddle function `example7K x y = |x| + |x² - 2| + x y - |y| - |y² - 2|`
on `ℝ × ℝ`. -/
def example7K (x y : ℝ) : EReal :=
  ((|x| + |x ^ 2 - 2| + x * y - |y| - |y ^ 2 - 2| : ℝ) : EReal)

/-- Definitional formula for `example7K`. -/
theorem example7K_def :
    example7K = fun x y : ℝ ↦ ((|x| + |x ^ 2 - 2| + x * y - |y| - |y ^ 2 - 2| : ℝ) : EReal) :=
  rfl

/-- Applied formula for `example7K`. -/
@[simp, grind =]
theorem example7K_apply (x y : ℝ) :
    example7K x y = ((|x| + |x ^ 2 - 2| + x * y - |y| - |y ^ 2 - 2| : ℝ) : EReal) :=
  rfl

private lemma example7K_weaklyConvex_concave :
    (∀ y : ℝ, IsRhoWeaklyConvex 2 (fun x ↦ example7K x y)) ∧
      (∀ x : ℝ, IsRhoWeaklyConvex 2 (fun y ↦ -example7K x y)) := by
  have hbase : IsRhoWeaklyConvex 2 (fun t : ℝ ↦ ((|t ^ 2 - 2| : ℝ) : EReal)) := by
    have heq : (fun t : ℝ ↦ ((|t ^ 2 - 2| : ℝ) : EReal)) =
        fun t : ℝ ↦ ((|(t - (-Real.sqrt 2)) * (t - Real.sqrt 2)| : ℝ) : EReal) := by
      ext t; congr 2
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linarith [show (t - -Real.sqrt 2) * (t - Real.sqrt 2) = t ^ 2 - Real.sqrt 2 ^ 2 by ring]
    rw [heq]; exact example1_isRhoWeaklyConvex (-Real.sqrt 2) (Real.sqrt 2)
  have hadd : ∀ a b : ℝ, IsRhoWeaklyConvex 2
      (fun t : ℝ ↦ ((|t ^ 2 - 2| + (1 * |t| + a * t + b) : ℝ) : EReal)) := by
    intro a b
    rw [isRhoWeaklyConvex_coe_iff_isWeaklyConvex (by norm_num),
      NonsmoothOptimization.isWeaklyConvex_iff] at hbase ⊢
    have hfun : (fun t : ℝ ↦ (|t ^ 2 - 2| + (1 * |t| + a * t + b)) + 2 / 2 * ‖t‖ ^ 2) =
        fun t : ℝ ↦ (|t ^ 2 - 2| + 2 / 2 * ‖t‖ ^ 2) + (1 * |t| + a * t + b) := by
      ext t; ring
    rw [hfun]; exact hbase.add (convexOn_abs_add_affine 1 a b zero_le_one)
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · have heq : (fun x : ℝ ↦ example7K x y) =
        fun x : ℝ ↦ ((|x ^ 2 - 2| + (1 * |x| + y * x + (-|y| - |y ^ 2 - 2|)) : ℝ) : EReal) := by
      ext x; simp only [example7K_apply]; congr 1; ring
    rw [heq]; exact hadd y (-|y| - |y ^ 2 - 2|)
  · have heq : (fun y : ℝ ↦ -example7K x y) =
        fun y : ℝ ↦ ((|y ^ 2 - 2| + (1 * |y| + (-x) * y + (-|x| - |x ^ 2 - 2|)) : ℝ) : EReal) := by
      ext y; simp only [example7K_apply, ← EReal.coe_neg]; congr 1; ring
    rw [heq]; exact hadd (-x) (-|x| - |x ^ 2 - 2|)

private lemma two_le_twelve_fifths_abs_add (t : ℝ) :
    2 ≤ (12 / 5 : ℝ) * |t| + |t ^ 2 - 2| := by
  by_cases ht : t ^ 2 ≤ 2
  · rw [abs_of_nonpos (sub_nonpos.mpr ht)]
    have habs : |t| ≤ 12 / 5 := by
      have hsq : |t| ^ 2 ≤ (12 / 5 : ℝ) ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg t]
    nlinarith [sq_abs t, abs_nonneg t]
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge ht))]
    have habs : (7 / 5 : ℝ) < |t| := by
      have hsq : (7 / 5 : ℝ) ^ 2 < |t| ^ 2 := by rw [sq_abs]; linarith [lt_of_not_ge ht]
      nlinarith [abs_nonneg t]
    nlinarith

/-- Non-saddle witness at the origin for `example7K`: `example7K` is `2`-weakly convex in `x`
and `2`-weakly concave in `y`, yet `example7K (3 / 2) 0 = -1 / 4 < 0 = example7K 0 0`, so
`(0, 0) ∉ saddlePointSet example7K`. -/
theorem erratum_2005_example7_origin_not_saddlePoint :
    (∀ y : ℝ, IsRhoWeaklyConvex 2 (fun x ↦ example7K x y)) ∧
      (∀ x : ℝ, IsRhoWeaklyConvex 2 (fun y ↦ -example7K x y)) ∧
      example7K (3 / 2) 0 = ((-1 / 4 : ℝ) : EReal) ∧
      example7K 0 0 = 0 ∧
      example7K (3 / 2) 0 < example7K 0 0 ∧
      WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∉ saddlePointSet example7K := by
  have h1 : example7K (3 / 2) 0 = ((-1 / 4 : ℝ) : EReal) := by simp only [example7K_apply]; norm_num
  have h0 : example7K 0 0 = 0 := by simp only [example7K_apply]; norm_num
  have hlt : example7K (3 / 2) 0 < example7K 0 0 := by
    rw [h1, h0, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num
  have hnot : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∉ saddlePointSet example7K := fun hmem ↦
    not_lt_of_ge ((mem_saddlePointSet_iff.1 hmem) (3 / 2) 0) hlt
  exact ⟨example7K_weaklyConvex_concave.1, example7K_weaklyConvex_concave.2, h1, h0, hlt, hnot⟩

/-- `saddlePointSet example7K` is empty: testing `(± 7 / 5, y*)` gives `L(x*, y*) ≤ -14 / 25`,
while testing `(x*, ± 7 / 5)` gives `14 / 25 ≤ L(x*, y*)`. -/
theorem erratum_2005_example7_saddlePointSet_empty :
    saddlePointSet example7K = ∅ := by
  ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
  rw [mem_saddlePointSet_iff] at hz
  set x := z.ofLp.1; set y := z.ofLp.2
  let x' : ℝ := if 0 ≤ y then -(7 / 5) else 7 / 5
  let y' : ℝ := if 0 ≤ x then 7 / 5 else -(7 / 5)
  have hupper := hz x' y; have hlower := hz x y'
  rw [example7K_apply, example7K_apply, EReal.coe_le_coe_iff] at hupper hlower
  have hx'y : x' * y = -(7 / 5 : ℝ) * |y| := by
    by_cases hy : 0 ≤ y
    · simp only [x', hy, ↓reduceIte, abs_of_nonneg hy]
    · simp only [x', hy, ↓reduceIte, abs_of_neg (lt_of_not_ge hy)]; ring
  have hxy' : x * y' = (7 / 5 : ℝ) * |x| := by
    by_cases hx : 0 ≤ x
    · simp only [y', hx, ↓reduceIte, abs_of_nonneg hx]; ring
    · simp only [y', hx, ↓reduceIte, abs_of_neg (lt_of_not_ge hx)]; ring
  have hx'_val : |x'| + |x' ^ 2 - 2| = 36 / 25 := by
    by_cases hy : 0 ≤ y <;> simp only [x', hy, ↓reduceIte] <;> norm_num
  have hy'_val : |y'| + |y' ^ 2 - 2| = 36 / 25 := by
    by_cases hx : 0 ≤ x <;> simp only [y', hx, ↓reduceIte] <;> norm_num
  have hK_le : |x| + |x ^ 2 - 2| + x * y - |y| - |y ^ 2 - 2| ≤ -14 / 25 := by
    linarith [hupper, hx'y, hx'_val, two_le_twelve_fifths_abs_add y]
  have hK_ge : 14 / 25 ≤ |x| + |x ^ 2 - 2| + x * y - |y| - |y ^ 2 - 2| := by
    linarith [hlower, hxy', hy'_val, two_le_twelve_fifths_abs_add x]
  linarith

/-- Exact tube radius verification for the numerical-experiment parameters `τ = 1 / 4`,
`σ = 7 / 20`, `θ = 1`, `ρ = 2`, `μ = 9 / 10`, `normL = 1`: all step-size conditions hold with
`0 < A`, and `R = μ / (max (1 / (2σ)) (1 / (2τ)) - A) > 9 / 20 > 0.44 > 0.3199`. -/
theorem erratum_2012_example7_radius_ne :
    let τ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
    let σ : ℝ≥0 := ⟨7 / 20, by norm_num⟩
    let θ : ℝ := 1
    let ρ : ℝ := 2
    let μ : ℝ := 9 / 10
    let normL : ℝ := 1
    let A : ℝ := min ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / (2 * (σ : ℝ)))
    let R : ℝ := μ / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - A)
    0 < σ ∧ 0 < τ ∧ θ ∈ Set.Icc (0 : ℝ) 1 ∧
      (σ : ℝ) * ρ + θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL < 1 ∧
      Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL < 1 ∧
      0 < A ∧ (9 / 20 : ℝ) < R ∧ (3199 / 10000 : ℝ) < 33 / 100 ∧
      (44 / 100 : ℝ) < R ∧ R ≠ 3199 / 10000 := by
  intro τ σ θ ρ μ normL A R
  have hσ_coe : (σ : ℝ) = 7 / 20 := rfl
  have hτ_coe : (τ : ℝ) = 1 / 4 := rfl
  have hσ_pos : 0 < σ := NNReal.coe_pos.mp (by rw [hσ_coe]; norm_num)
  have hτ_pos : 0 < τ := NNReal.coe_pos.mp (by rw [hτ_coe]; norm_num)
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by norm_num [θ]
  set s : ℝ := Real.sqrt ((σ : ℝ) * (τ : ℝ))
  have hs_lt : s < 3 / 10 := by
    dsimp [s]; rw [Real.sqrt_lt' (by norm_num), hσ_coe, hτ_coe]; norm_num
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hstep : (σ : ℝ) * ρ + θ * s * normL < 1 := by
    rw [hσ_coe, show ρ = 2 from rfl, show θ = 1 from rfl, show normL = 1 from rfl]; linarith
  have hL_lt : s * normL < 1 := by rw [show normL = 1 from rfl]; linarith
  have hA_pos : 0 < A := by
    dsimp only [A]; change 0 < min ((1 - s * normL) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - θ * s * normL) / (2 * (σ : ℝ)))
    rw [hσ_coe, hτ_coe, show ρ = 2 from rfl, show θ = 1 from rfl, show normL = 1 from rfl]
    exact lt_min (div_pos (by linarith) (by norm_num)) (div_pos (by linarith) (by norm_num))
  have hA_lt : A < 2 := by
    dsimp only [A]; change min ((1 - s * normL) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - θ * s * normL) / (2 * (σ : ℝ))) < 2
    refine (min_le_right _ _).trans_lt ?_
    rw [hσ_coe, show ρ = 2 from rfl, show θ = 1 from rfl, show normL = 1 from rfl]
    exact (div_lt_iff₀ (by norm_num)).mpr (by linarith)
  have hmax : max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) = 2 := by
    rw [hσ_coe, hτ_coe]; norm_num
  have hR_gt : (9 / 20 : ℝ) < R := by
    dsimp only [R]; rw [hmax, show (9 / 20 : ℝ) = μ / 2 by norm_num [μ]]
    exact div_lt_div_of_pos_left (by norm_num [μ]) (sub_pos.mpr hA_lt) (by linarith)
  exact ⟨hσ_pos, hτ_pos, hθ_mem, hstep, hL_lt, hA_pos, hR_gt, by norm_num, by linarith,
    ne_of_gt (lt_trans (by norm_num) hR_gt)⟩

end Example7Errata

end

end Papers.arxiv_2410_20977

end
