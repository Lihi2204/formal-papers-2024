module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jathin Korrapati, Tanish Baranwal, Rahul
   Shah, "Discrete vs. Continuous Trade-offs for Generative Models", arXiv:2412.19114 (v1),
   https://arxiv.org/abs/2412.19114v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19114.DiffusionBounds

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Formalized Discrepancies and Sharp Counterexamples for `arXiv:2412.19114v1`

This module formalizes concrete, kernel-checked counterexamples and sharp repairs for two
mathematical discrepancies in *Discrete vs. Continuous Trade-offs for Generative Models*
(`arXiv:2412.19114v1`):

1. **Quadratic drift sign under process (1) (`main.tex:307-309`)**: at `main.tex:308`, substituting
   `√h g̃_k = (h / √2) Δ_b + √h g_k` into `-1/4 * h ‖Δ_b‖² + (1/√2) ⟪(h/√2) Δ_b, Δ_b⟫` produces
   `+1/4 * h ‖Δ_b‖²` rather than `-1/4 * h ‖Δ_b‖²` (and the paper corrects to `+1/4` at
   `main.tex:321`). We exhibit a concrete 1D example (`d = 1`, `h = 1`, `b = 1`, `b' = 0`, `g = 0`)
   showing that the LHS ratio is `exp (1 / 4) ≠ exp (-1 / 4)`, paired with the sharp corrected
   identity `stepLikelihoodRatio_eq_processOne`.
2. **Unqualified TV-to-`W₂` bound (`main.tex:191`)**: `main.tex:191` gives `TV(q, p_T) ≤ W_2`
   without regularity assumptions. On `EuclideanSpace ℝ (Fin 1)`, the Dirac probability measures
   `δ₀` and `δ_{1/2}` satisfy `W_2(δ₀, δ_{1/2}) = 1/2` while `TV(δ₀, δ_{1/2}) = (1/2) * tvDist = 1`,
   contradicting `TV ≤ W_2`. The qualified SGM bound `sgm_half_tvDist_bound` in
   `DiffusionBounds.lean` adds the explicit comparison hypothesis `tvDist / 2 ≤ C_tv * W_2`.

## Main declarations

* `Papers.arxiv_2412_19114.erratum_processOne_likelihoodRatio_counterexample`: concrete
  counterexample showing the `-1/4` expression at `main.tex:308` differs from the LHS ratio.
* `Papers.arxiv_2412_19114.erratum_tv_le_wassersteinTwo_counterexample`: concrete Dirac
  counterexample on `EuclideanSpace ℝ (Fin 1)` disproving unqualified `TV(μ, ν) ≤ W₂(μ, ν)`.

## Source correspondence

* `main.tex:307-309`: sign discrepancy (`-1/4` instead of `+1/4`) under process (1) noise.
* `main.tex:191`: unqualified inequality `TV(q, p_T) ≤ W_2(q, p_T)`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_19114

section Counterexamples

/-- **Counterexample to the `-1/4` expression in `main.tex:308`**: for `d = 1`, `h = 1`, `b = 1`,
`b' = 0`, and `g = 0`, the exact one-step likelihood ratio under process (1) is `Real.exp (1/4)`,
whereas the `-1/4` expression printed at `main.tex:308` evaluates to `Real.exp (-1/4)`. The sharp
corrected identity is proved in `stepLikelihoodRatio_eq_processOne`. -/
theorem erratum_processOne_likelihoodRatio_counterexample :
    ∃ (h : ℝ) (_ : 0 < h) (b b' g : EuclideanSpace ℝ (Fin 1)),
      Real.exp (-‖(h • b + Real.sqrt (2 * h) • g) - h • b‖ ^ 2 / (4 * h)) /
          Real.exp (-‖(h • b + Real.sqrt (2 * h) • g) - h • b'‖ ^ 2 / (4 * h)) ≠
        Real.exp (-(h / 4) * ‖b - b'‖ ^ 2 +
          (1 / Real.sqrt 2) * ⟪Real.sqrt h • g, b - b'⟫) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  refine ⟨1, one_pos, e, 0, 0, ?_⟩
  rw [stepLikelihoodRatio_eq_processOne one_pos e 0 0]
  have he : ‖e‖ = 1 := by simp [e]
  simp only [sub_zero, smul_zero, inner_zero_left, mul_zero, add_zero, he, one_pow, mul_one]
  intro heq
  have hinj := Real.exp_injective heq
  linarith

/-- **Counterexample to the unqualified `TV(μ, ν) ≤ W₂(μ, ν)` inequality in `main.tex:191`**: on
`EuclideanSpace ℝ (Fin 1)`, the Borel probability measures `μ = Measure.dirac 0` and
`ν = Measure.dirac ((1 / 2 : ℝ) • EuclideanSpace.single 0 1)` satisfy `W₂(μ, ν) = 1 / 2`, whereas
the paper's normalized total variation `TV(μ, ν) = tvDist μ ν / 2 = 1`, so
`W₂(μ, ν) < TV(μ, ν)`. -/
theorem erratum_tv_le_wassersteinTwo_counterexample :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure μ)
      (_ : IsProbabilityMeasure ν),
      (TauCeti.wassersteinEDist 2 μ ν).toReal < tvDist μ ν / 2 := by
  let x : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  refine ⟨Measure.dirac 0, Measure.dirac x, inferInstance, inferInstance, ?_⟩
  have hxnorm : ‖x‖ = 1 / 2 := by
    simp [x, norm_smul, PiLp.norm_single]
  have hne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ x := by
    intro h0
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 1))‖ = ‖x‖ := congrArg norm h0
    rw [norm_zero, hxnorm] at hnorm
    norm_num at hnorm
  have hsing : (Measure.dirac x : Measure (EuclideanSpace ℝ (Fin 1))).real {0} = 0 := by
    simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      hne.symm]
  have htv : tvDist (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) (Measure.dirac x) / 2 = 1 := by
    rw [MeasureTheory.tvDist_dirac_left 0, hsing, sub_zero]
    ring
  have hw2 : (TauCeti.wassersteinEDist 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
      (Measure.dirac x)).toReal = 1 / 2 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac (by norm_num) 0 x, edist_zero_left,
      ENNReal.coe_toReal, coe_nnNorm, hxnorm]
  linarith

end Counterexamples

end Papers.arxiv_2412_19114
