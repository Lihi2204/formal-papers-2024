module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Ruben Weinmann, "The Coherent State
   Transform and an Application to the Hyperbolic Laplacian", arXiv:2406.16657 (v2),
   https://arxiv.org/abs/2406.16657v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16657.HyperbolicUpper
public import PaperLib.Analysis.Spectral.WeylRiesz.LipschitzTube

/-!
# Source Scaling-Typo Counterexample (`Lemma 4.2`)

Compiling counterexample on a genuine Lipschitz domain witnessing the literal `λ`-integrand
scaling typo in `Lemma 4.2` of Timon Ruben Weinmann, *The Coherent State Transform and an
Application to the Hyperbolic Laplacian* (`arXiv:2406.16657v2`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2406_16657.lemma4_2_literal_counterexample`: counterexample on the unit ball
  `Metric.ball 0 1 ⊆ ℝⁿ⁺¹` witnessing that the literal integrand `(λ - ξ₁² - e^{2y₁}|ξ̃|²)_+` in
  `Lemma 4.2` cannot satisfy the stated lower bound with an `O(λ^{(n+1)/2 + 2/3})` remainder.

## Source correspondence

Corresponds to Section 4 (`Lemma 4.2`, lines 534–536, 575, and 577) of
`main.tex` (`arXiv:2406.16657v2`).

## Source notes

Witnesses the Case-1 literal `λ` vs `1` scaling typo inside the symbol integrand of `Lemma 4.2`
(`Papers/arxiv_2406_16657/README.md`, `## Formalization Notes`); the intended `1`-integrand
theorem is proved in `Papers.arxiv_2406_16657.rieszSum_hyperbolic_remainder_lower`.
-/

public section

noncomputable section

open Asymptotics Bornology Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2406_16657

private abbrev ℝE (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private abbrev normSqTilde {n : ℕ} (ξ : ℝE n) : ℝ := ∑ j : Fin n, (ξ j.succ) ^ 2

/-! ### Lemma 4.2 Literal Counterexample -/

section Lemma42Erratum

private lemma hyperbolicPhaseSymbol_smul_left (n : ℕ) (c : ℝ) (η y : ℝE n) :
    hyperbolicPhaseSymbol n (c • η) y = c ^ 2 * hyperbolicPhaseSymbol n η y := by
  rw [hyperbolicPhaseSymbol_def, hyperbolicPhaseSymbol_def]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma weylIntegralHyperbolic_ball_pos (n : ℕ) :
    0 < weylIntegralHyperbolic n (Metric.ball (0 : ℝE n) 1) := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  let Ωset : Set (ℝE n) := Metric.ball 0 1
  let μ := (freqMeasure (n + 1)).prod (volume.restrict Ωset)
  have hint := integrable_max_hyperbolicPhaseSymbol (n := n) (S := Ωset)
    Metric.isBounded_ball (C₀ := 0) zero_lt_one
  have hint' : Integrable (fun p : ℝE n × ℝE n ↦
      max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0) μ :=
    hint.congr (.of_forall fun p ↦ congrArg (max · 0) (by rw [hyperbolicPhaseSymbol_def]; ring))
  rw [weylIntegralHyperbolic_def]
  refine (integral_pos_iff_support_of_nonneg
    (f := fun p : ℝE n × ℝE n ↦ max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0)
    (fun _ ↦ le_max_right _ _) hint').mpr ?_
  let δ : ℝ := (2 * Real.exp 1)⁻¹
  have hδ : 0 < δ := by positivity
  let U := Metric.ball (0 : ℝE n) δ ×ˢ Ωset
  have hU_sub : U ⊆ Function.support fun p : ℝE n × ℝE n ↦
      max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0 := by
    intro ⟨ξ, y⟩ ⟨hξ, hy⟩
    have hξ_norm : ‖ξ‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
    have hy_norm : ‖y‖ < 1 := by simpa [Ωset, Metric.mem_ball, dist_zero_right] using hy
    have hy0 : y 0 ≤ 1 := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y 0).trans
      hy_norm.le)
    have hsum_le : (ξ 0) ^ 2 + normSqTilde ξ = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    have h1_le_exp : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hsym_lt : hyperbolicPhaseSymbol n ξ y < 1 := by
      rw [hyperbolicPhaseSymbol_def]
      have hexp_le : Real.exp (2 * y 0) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      calc (ξ 0) ^ 2 + Real.exp (2 * y 0) * normSqTilde ξ
          ≤ (ξ 0) ^ 2 + Real.exp 2 * normSqTilde ξ := add_le_add (le_refl _)
            (mul_le_mul_of_nonneg_right hexp_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ ≤ Real.exp 2 * ((ξ 0) ^ 2 + normSqTilde ξ) := by
            nlinarith [sq_nonneg (ξ 0), h1_le_exp]
        _ = Real.exp 2 * ‖ξ‖ ^ 2 := by rw [hsum_le]
        _ < Real.exp 2 * δ ^ 2 := mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ hξ_norm (norm_nonneg _) two_ne_zero) (Real.exp_pos 2)
        _ = 1 / 4 := by
            dsimp only [δ]
            rw [inv_pow, mul_pow, ← Real.exp_nat_mul]
            have hexp2 : Real.exp ((2 : ℕ) * 1) = Real.exp 2 := by norm_num
            rw [hexp2]; field_simp [(Real.exp_pos 2).ne']; norm_num
        _ < 1 := by norm_num
    exact ne_of_gt (lt_max_of_lt_left (sub_pos.mpr hsym_lt))
  have hfreq_pos : 0 < (freqMeasure (n + 1)) (Metric.ball (0 : ℝE n) δ) := by
    rw [freqMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (Metric.measure_ball_pos volume 0 hδ).ne'
  have hΩ_pos : 0 < volume.restrict Ωset Ωset := by
    rw [Measure.restrict_apply_self]
    exact Metric.measure_ball_pos volume 0 zero_lt_one
  refine lt_of_lt_of_le ?_ (measure_mono hU_sub)
  change 0 < μ U
  rw [show μ U = freqMeasure (n + 1) (Metric.ball 0 δ) * volume.restrict Ωset Ωset from
    Measure.prod_prod _ _]
  exact ENNReal.mul_pos hfreq_pos.ne' hΩ_pos.ne'

/-- Counterexample on the unit ball `Ω = Metric.ball 0 1 ⊆ ℝⁿ⁺¹` (a nonempty bounded open
Lipschitz domain): replacing `1` by `λ` inside `(λ - ξ₀² - e^{2y₀}|ξ̃|²)_+` produces a lower
bound growing like `Θ(λ ^ (2 + n + 1))`, whereas `rieszSum d.kappa λ = Θ(λ ^ (1 + (n+1)/2))`,
so no `O(λ ^ ((n+1)/2 + 2/3))` remainder `f` satisfies `RHS + f ≤ rieszSum d.kappa λ`. -/
theorem lemma4_2_literal_counterexample (n : ℕ) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
        (EuclideanSpace ℝ (Fin n)) ∧
      ∃ d : DirichletEigenData Ω (hyperbolicCoeff n),
        ∀ f : ℝ → ℝ, f =O[atTop] (fun lam : ℝ ↦ lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3)) →
          ¬ ∀ᶠ lam : ℝ in atTop,
            lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
              ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
                max (lam - hyperbolicPhaseSymbol n p.1 p.2) 0
                ∂((freqMeasure (n + 1)).prod
                  (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) + f lam ≤
              rieszSum d.kappa lam := by
  intro Ω
  have hΩ_bdd : IsBounded (Ω : Set (ℝE n)) := Metric.isBounded_ball
  have hΩ_lip : (Ω : Set (ℝE n)).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) := by
    change (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n))
    exact Set.isLipschitzDomain_ball (d := n + 1) (0 : EuclideanSpace ℝ (Fin (n + 1))) zero_lt_one
  have hΩ_ne : (Ω : Set (ℝE n)).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨d⟩ := exists_dirichletEigenData_hyperbolic hΩ_bdd hΩ_ne
  refine ⟨hΩ_bdd, hΩ_lip, d, fun f hf hle ↦ ?_⟩
  let W : ℝ := weylIntegralHyperbolic n (Ω : Set (ℝE n))
  have hW_pos : 0 < W := by
    change 0 < weylIntegralHyperbolic n (Metric.ball 0 1)
    exact weylIntegralHyperbolic_ball_pos n
  have hlim_up : ∀ᶠ lam : ℝ in atTop,
      rieszSum d.kappa lam ≤ (W + 1) * lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) := by
    have ht := (tendsto_rieszSum_hyperbolic hΩ_bdd d).eventually
      (Iic_mem_nhds (by linarith : W < W + 1))
    filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with lam hlam_ub hlam
    have hpow_pos : 0 < lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
    have hpow_neg : lam ^ (-1 - ((n + 1 : ℕ) : ℝ) / 2) =
        (lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg hlam.le]; congr 1; ring
    rw [hpow_neg] at hlam_ub
    calc rieszSum d.kappa lam
        = lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
            ((lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2))⁻¹ * rieszSum d.kappa lam) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul]
      _ ≤ lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * (W + 1) :=
          mul_le_mul_of_nonneg_left hlam_ub hpow_pos.le
      _ = (W + 1) * lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) := mul_comm _ _
  have hscale_rhs : ∀ᶠ lam : ℝ in atTop,
      lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
        ∫ p : ℝE n × ℝE n, max (lam - hyperbolicPhaseSymbol n p.1 p.2) 0
          ∂((freqMeasure (n + 1)).prod (volume.restrict (Ω : Set (ℝE n)))) =
        W * lam ^ (2 + ((n + 1 : ℕ) : ℝ)) := by
    have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hint1 : Integrable (fun p : ℝE n × ℝE n ↦ max (lam - hyperbolicPhaseSymbol n p.1 p.2) 0)
        ((freqMeasure (n + 1)).prod (volume.restrict (Ω : Set (ℝE n)))) :=
      (integrable_max_hyperbolicPhaseSymbol (n := n) hΩ_bdd (C₀ := lam - 1) zero_lt_one).congr
        (.of_forall fun p ↦ congrArg (max · 0) (by rw [hyperbolicPhaseSymbol_def]; ring))
    have hint2 : Integrable (fun p : ℝE n × ℝE n ↦ max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0)
        ((freqMeasure (n + 1)).prod (volume.restrict (Ω : Set (ℝE n)))) :=
      (integrable_max_hyperbolicPhaseSymbol (n := n) hΩ_bdd (C₀ := 0) zero_lt_one).congr
        (.of_forall fun p ↦ congrArg (max · 0) (by rw [hyperbolicPhaseSymbol_def]; ring))
    rw [integral_prod_symm _ hint1]
    have hslice (y : ℝE n) :
        (∫ ξ, max (lam - hyperbolicPhaseSymbol n ξ y) 0 ∂freqMeasure (n + 1)) =
          lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
            ∫ η, max (1 - hyperbolicPhaseSymbol n η y) 0 ∂freqMeasure (n + 1) := by
      rw [integral_freqMeasure_rescale hlam]
      have harg : (fun η : ℝE n ↦ max (lam - hyperbolicPhaseSymbol n (Real.sqrt lam • η) y) 0) =
          fun η ↦ lam * max (1 - hyperbolicPhaseSymbol n η y) 0 := by
        ext η
        rw [hyperbolicPhaseSymbol_smul_left, Real.sq_sqrt hlam.le,
          mul_max_of_nonneg _ _ hlam.le, mul_zero, mul_sub, mul_one]
      rw [harg, integral_const_mul, ← mul_assoc]
      conv_lhs => arg 1; arg 2; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam]; congr 2; ring
    simp_rw [hslice, integral_const_mul]
    rw [← integral_prod_symm _ hint2, ← weylIntegralHyperbolic_def, ← mul_assoc,
      ← Real.rpow_add hlam, mul_comm W]
    congr 2; ring
  obtain ⟨C, hC_nonneg, hCf⟩ := hf.exists_nonneg
  have hf_bound : ∀ᶠ lam : ℝ in atTop,
      |f lam| ≤ C * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3) := by
    filter_upwards [hCf.bound, eventually_gt_atTop (0 : ℝ)] with lam h1 hlam
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlam.le _)] using h1
  have h1_lt : 1 + ((n + 1 : ℕ) : ℝ) / 2 < 2 + ((n + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
    linarith
  have h2_lt : ((n + 1 : ℕ) : ℝ) / 2 + 2 / 3 < 2 + ((n + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
    linarith
  have hd1 : Tendsto (fun lam : ℝ ↦
      (W + 1) * lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2 - (2 + ((n + 1 : ℕ) : ℝ))))
      atTop (nhds 0) := by
    have hexp : 0 < -(1 + ((n + 1 : ℕ) : ℝ) / 2 - (2 + ((n + 1 : ℕ) : ℝ))) := by linarith
    simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hexp)
  have hd2 : Tendsto (fun lam : ℝ ↦
      C * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3 - (2 + ((n + 1 : ℕ) : ℝ))))
      atTop (nhds 0) := by
    have hexp : 0 < -(((n + 1 : ℕ) : ℝ) / 2 + 2 / 3 - (2 + ((n + 1 : ℕ) : ℝ))) := by linarith
    simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hexp)
  have hev_small := ((hd1.add hd2).eventually (Iio_mem_nhds (by simpa using hW_pos)))
  obtain ⟨lam, h1, h2, h3, hf_b, hsmall, hlam_pos⟩ :=
    (hle.and (hlim_up.and (hscale_rhs.and (hf_bound.and (hev_small.and
      (eventually_gt_atTop (0 : ℝ))))))).exists
  have hpow_pos : 0 < lam ^ (2 + ((n + 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hlam_pos _
  have hdiv : W ≤ (W + 1) * lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2 - (2 + ((n + 1 : ℕ) : ℝ))) +
      C * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3 - (2 + ((n + 1 : ℕ) : ℝ))) := by
    have hineq : W * lam ^ (2 + ((n + 1 : ℕ) : ℝ)) ≤
        (W + 1) * lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) +
          C * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3) := by
      have hf_lo : -(C * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3)) ≤ f lam := (abs_le.mp hf_b).1
      linarith
    have hmul_inv := mul_le_mul_of_nonneg_right hineq (inv_nonneg.mpr hpow_pos.le)
    rw [mul_assoc, mul_inv_cancel₀ hpow_pos.ne', mul_one, add_mul, mul_assoc, mul_assoc,
      ← Real.rpow_neg hlam_pos.le, ← Real.rpow_add hlam_pos, ← Real.rpow_add hlam_pos,
      ← sub_eq_add_neg, ← sub_eq_add_neg] at hmul_inv
    exact hmul_inv
  linarith

end Lemma42Erratum

end Papers.arxiv_2406_16657
