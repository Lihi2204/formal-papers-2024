module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z.S. Boxonov, "Global Dynamics of a
   Discrete Mosquito Model with Allee Effect", arXiv:2407.01969 (v1),
   https://arxiv.org/abs/2407.01969v1. Original paper copyright (c) 2024 Z.S. Boxonov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury
public import Papers.arxiv_2407_01969.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Fixed-Point Classification and Local Stability for the Mosquito Allee Model

Complete fixed-point classification on $\mathbb{R}_+^2$, Fréchet differentiability, Jacobian
characteristic polynomial, local stability at all equilibria, and stability witnesses for
`Papers.arxiv_2407_01969.mosquitoAlleeMap` (`arXiv:2407.01969v1`).

## Main declarations

- `Papers.arxiv_2407_01969.fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_lt`,
  `Papers.arxiv_2407_01969.fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_eq`,
  `Papers.arxiv_2407_01969.fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_gt`: exact fixed-point
  sets in `Papers.arxiv_2407_01969.nonnegQuadrant` across $\beta < \nu$, $\beta = \nu$, and
  $\beta > \nu$, with pairwise distinctness and strict North-East ordering
  $(x_2^*, y_2^*) \prec_{NE} (x_3^*, y_3^*)$.
- `Papers.arxiv_2407_01969.mosquitoAlleeFDeriv`,
  `Papers.arxiv_2407_01969.hasFDerivAt_mosquitoAlleeMap`,
  `Papers.arxiv_2407_01969.differentiableAt_mosquitoAlleeMap`,
  `Papers.arxiv_2407_01969.planarJacobianMatrix_mosquitoAlleeMap`,
  `Papers.arxiv_2407_01969.planarCharPolyB_mosquitoAlleeMap`,
  `Papers.arxiv_2407_01969.planarCharPolyC_mosquitoAlleeMap`,
  `Papers.arxiv_2407_01969.monicQuadraticEval_one_mosquitoAlleeMap_of_posFixedPt`: Fréchet
  derivative, Jacobian entries, characteristic coefficients $B$ and $C$, and factored $F(1)$
  formula at positive roots.
- `Papers.arxiv_2407_01969.isPlanarAttractingFixedPt_mosquitoAlleeMap_zero`,
  `Papers.arxiv_2407_01969.fixedPt_type_of_lt`,
  `Papers.arxiv_2407_01969.isPlanarSemiAttractingFixedPt_coexistencePtTan`,
  `Papers.arxiv_2407_01969.not_isPlanarHyperbolicFixedPt_coexistencePtTan`,
  `Papers.arxiv_2407_01969.fixedPt_type_of_eq`,
  `Papers.arxiv_2407_01969.isPlanarAttractingFixedPt_coexistencePtUpper`,
  `Papers.arxiv_2407_01969.monicQuadraticEval_one_coexistencePtLower_neg`,
  `Papers.arxiv_2407_01969.isPlanarSaddleFixedPt_coexistencePtLower_iff`,
  `Papers.arxiv_2407_01969.not_isPlanarHyperbolicFixedPt_coexistencePtLower_iff`,
  `Papers.arxiv_2407_01969.isPlanarRepellingFixedPt_coexistencePtLower_iff`,
  `Papers.arxiv_2407_01969.coexistencePtLower_stability_trichotomy`,
  `Papers.arxiv_2407_01969.fixedPt_type_of_gt`: local stability classification across all three
  parameter regimes.
- `Papers.arxiv_2407_01969.mosquitoAlleeMap_saddle_counterexample_coexistencePtLower`,
  `Papers.arxiv_2407_01969.mosquitoAlleeMap_repelling_witness_coexistencePtLower`: saddle
  counterexample at Example 2 and repelling witness at $(x_2^*, y_2^*)$ (see `README.md`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.01969v1`), Sections 2–3 and Subsection 4.2 (Example 2):
- Section 2, Definitions 1–2 and Lemma 2: `PaperLib.Dynamics.IsPlanarHyperbolicFixedPt`,
  `PaperLib.Dynamics.IsPlanarAttractingFixedPt`, `PaperLib.Dynamics.IsPlanarRepellingFixedPt`,
  `PaperLib.Dynamics.IsPlanarSaddleFixedPt`, `PaperLib.Dynamics.IsPlanarSemiAttractingFixedPt`,
  and Jury criteria from `PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury`.
- Section 3, Proposition 2 and Equation (3.4):
  `Papers.arxiv_2407_01969.fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_lt`,
  `Papers.arxiv_2407_01969.fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_eq`,
  `Papers.arxiv_2407_01969.fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_gt`,
  `Papers.arxiv_2407_01969.zero_ne_coexistencePtTan`,
  `Papers.arxiv_2407_01969.zero_ne_coexistencePtLower`,
  `Papers.arxiv_2407_01969.zero_ne_coexistencePtUpper`,
  `Papers.arxiv_2407_01969.coexistencePtLower_ne_coexistencePtUpper`,
  `Papers.arxiv_2407_01969.northEastLE_coexistencePtLower_coexistencePtUpper`.
- Section 3, Equation (3.5): `Papers.arxiv_2407_01969.hasFDerivAt_mosquitoAlleeMap`,
  `Papers.arxiv_2407_01969.planarJacobianMatrix_mosquitoAlleeMap`,
  `Papers.arxiv_2407_01969.planarCharPolyB_mosquitoAlleeMap`,
  `Papers.arxiv_2407_01969.planarCharPolyC_mosquitoAlleeMap`,
  `Papers.arxiv_2407_01969.monicQuadraticEval_one_mosquitoAlleeMap_of_posFixedPt`.
- Section 3, Theorem 1 and Subsection 4.2, Example 2:
  `Papers.arxiv_2407_01969.isPlanarAttractingFixedPt_mosquitoAlleeMap_zero`,
  `Papers.arxiv_2407_01969.fixedPt_type_of_lt`, `Papers.arxiv_2407_01969.fixedPt_type_of_eq`,
  `Papers.arxiv_2407_01969.fixedPt_type_of_gt`,
  `Papers.arxiv_2407_01969.mosquitoAlleeMap_saddle_counterexample_coexistencePtLower`,
  `Papers.arxiv_2407_01969.mosquitoAlleeMap_repelling_witness_coexistencePtLower`.
-/

@[expose] public section

namespace Papers.arxiv_2407_01969

open PaperLib.Dynamics

/-! ### 1. Fixed-Point Classification on the Nonnegative Quadrant -/

section FixedPointClassification

/-- When $\beta < \nu$ under $\alpha, \gamma, \mu, d_0 > 0$, `(0, 0)` is the unique fixed point of
`mosquitoAlleeMap` in `nonnegQuadrant`. -/
theorem fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_lt {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : β < alleeThreshold α γ μ d₀) :
    {z ∈ nonnegQuadrant | Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) z} = {(0, 0)} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, hfix⟩
    rw [isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff hγ hμ₀ hz] at hfix
    rcases hfix with rfl | ⟨hx_pos, -, hquad⟩
    · rfl
    · exfalso
      have hpos := alleeQuadEval_pos_of_lt hα hγ hμ₀ hd₀ hβ hx_pos.le
      linarith
  · rintro rfl
    exact ⟨zero_mem_nonnegQuadrant, isFixedPt_mosquitoAlleeMap_zero α β γ μ d₀⟩

/-- Under positive parameters, `(0, 0)` is distinct from `coexistencePtTan`. -/
theorem zero_ne_coexistencePtTan {α γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) :
    ((0 : ℝ), (0 : ℝ)) ≠ coexistencePtTan α γ μ d₀ := by
  have hpos := coexistenceCoordTan_pos hα hγ hμ₀ hd₀
  exact fun heq ↦ hpos.ne (by simpa [coexistencePtTan_fst] using congrArg Prod.fst heq)

/-- At the critical birth rate $\beta = \nu$ under $\alpha, \gamma, \mu, d_0 > 0$, the fixed-point
set of `mosquitoAlleeMap` in `nonnegQuadrant` equals `{(0, 0), coexistencePtTan α γ μ d₀}`. -/
theorem fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_eq {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : β = alleeThreshold α γ μ d₀) :
    {z ∈ nonnegQuadrant | Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) z} =
      {(0, 0), coexistencePtTan α γ μ d₀} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, hfix⟩
    rw [isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff hγ hμ₀ hz] at hfix
    rcases hfix with rfl | ⟨-, hy_eq, hquad⟩
    · exact Or.inl rfl
    · right
      rw [alleeQuadEval_eq_mul_sq_of_eq hα hγ hμ₀ hd₀ hβ] at hquad
      have hsq : (z.1 - coexistenceCoordTan α γ μ d₀) ^ 2 = 0 :=
        (mul_eq_zero.mp hquad).resolve_left (alleeQuadA_pos hα hγ hμ₀ hd₀).ne'
      have hx_eq : z.1 = coexistenceCoordTan α γ μ d₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      exact Prod.ext (by rw [coexistencePtTan_fst, hx_eq])
        (by rw [coexistencePtTan_snd, hy_eq, hx_eq])
  · rintro (rfl | rfl)
    · exact ⟨zero_mem_nonnegQuadrant, isFixedPt_mosquitoAlleeMap_zero α β γ μ d₀⟩
    · exact ⟨coexistencePtTan_mem_nonnegQuadrant hα hγ hμ₀ hd₀,
        isFixedPt_mosquitoAlleeMap_coexistencePtTan hα hγ hμ₀ hd₀ hβ⟩

/-- Complete fixed-point classification at $\beta = \nu$: exact fixed-point set in `nonnegQuadrant`
together with distinctness of `(0, 0)` and `coexistencePtTan`. -/
theorem fixedPts_mosquitoAlleeMap_nonnegQuadrant_of_eq {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : β = alleeThreshold α γ μ d₀) :
    {z ∈ nonnegQuadrant | Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) z} =
        {(0, 0), coexistencePtTan α γ μ d₀} ∧
      ((0 : ℝ), (0 : ℝ)) ≠ coexistencePtTan α γ μ d₀ :=
  ⟨fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_eq hα hγ hμ₀ hd₀ hβ,
    zero_ne_coexistencePtTan hα hγ hμ₀ hd₀⟩

/-- For $\beta \ge \nu$ under positive parameters, `(0, 0)` is distinct from `coexistencePtLower`.
-/
theorem zero_ne_coexistencePtLower {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) :
    ((0 : ℝ), (0 : ℝ)) ≠ coexistencePtLower α β γ μ d₀ := by
  have hpos := coexistenceCoordLower_pos hα hγ hμ₀ hd₀ hβ
  exact fun heq ↦ hpos.ne (by simpa [coexistencePtLower_fst] using congrArg Prod.fst heq)

/-- For $\beta \ge \nu$ under positive parameters, `(0, 0)` is distinct from `coexistencePtUpper`.
-/
theorem zero_ne_coexistencePtUpper {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) :
    ((0 : ℝ), (0 : ℝ)) ≠ coexistencePtUpper α β γ μ d₀ := by
  have hpos := coexistenceCoordUpper_pos hα hγ hμ₀ hd₀ hβ
  exact fun heq ↦ hpos.ne (by simpa [coexistencePtUpper_fst] using congrArg Prod.fst heq)

/-- When $\beta > \nu$ under positive parameters, the lower and upper coexistence points satisfy
`(coexistencePtLower ...).1 < (coexistencePtUpper ...).1`. -/
theorem coexistencePtLower_fst_lt_coexistencePtUpper_fst {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ < β) :
    (coexistencePtLower α β γ μ d₀).1 < (coexistencePtUpper α β γ μ d₀).1 := by
  rw [coexistencePtLower_fst, coexistencePtUpper_fst]
  exact coexistenceCoordLower_lt_coexistenceCoordUpper hα hγ hμ₀ hd₀ hβ

/-- When $\beta > \nu$ under positive parameters, the lower and upper coexistence points satisfy
`(coexistencePtLower ...).2 < (coexistencePtUpper ...).2`. -/
theorem coexistencePtLower_snd_lt_coexistencePtUpper_snd {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ < β) :
    (coexistencePtLower α β γ μ d₀).2 < (coexistencePtUpper α β γ μ d₀).2 := by
  rw [coexistencePtLower_snd, coexistencePtUpper_snd]
  exact strictMonoOn_adultEquilibriumOfLarvae hα hμ₀
    (coexistenceCoordLower_pos hα hγ hμ₀ hd₀ hβ.le).le
    (coexistenceCoordUpper_pos hα hγ hμ₀ hd₀ hβ.le).le
    (coexistenceCoordLower_lt_coexistenceCoordUpper hα hγ hμ₀ hd₀ hβ)

/-- When $\beta > \nu$ under positive parameters, `coexistencePtLower` and `coexistencePtUpper` are
distinct. -/
theorem coexistencePtLower_ne_coexistencePtUpper {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ < β) :
    coexistencePtLower α β γ μ d₀ ≠ coexistencePtUpper α β γ μ d₀ :=
  fun heq ↦ (coexistencePtLower_fst_lt_coexistencePtUpper_fst hα hγ hμ₀ hd₀ hβ).ne
    (congrArg Prod.fst heq)

/-- When $\beta > \nu$ under positive parameters, `NorthEastLE` holds from `coexistencePtLower` to
`coexistencePtUpper` with strict inequality in both coordinates. -/
theorem northEastLE_coexistencePtLower_coexistencePtUpper {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ < β) :
    NorthEastLE (coexistencePtLower α β γ μ d₀) (coexistencePtUpper α β γ μ d₀) :=
  ⟨(coexistencePtLower_fst_lt_coexistencePtUpper_fst hα hγ hμ₀ hd₀ hβ).le,
    (coexistencePtLower_snd_lt_coexistencePtUpper_snd hα hγ hμ₀ hd₀ hβ).le⟩

/-- Above the critical birth rate ($\beta > \nu$) under $\alpha, \gamma, \mu, d_0 > 0$, the
fixed-point set of `mosquitoAlleeMap` in `nonnegQuadrant` equals
`{(0, 0), coexistencePtLower α β γ μ d₀, coexistencePtUpper α β γ μ d₀}`. -/
theorem fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_gt {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ < β) :
    {z ∈ nonnegQuadrant | Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) z} =
      {(0, 0), coexistencePtLower α β γ μ d₀, coexistencePtUpper α β γ μ d₀} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, hfix⟩
    rw [isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff hγ hμ₀ hz] at hfix
    rcases hfix with rfl | ⟨-, hy_eq, hquad⟩
    · exact Or.inl rfl
    · right
      rw [alleeQuadEval_eq_mul_roots_of_ge hα hγ hμ₀ hd₀ hβ.le] at hquad
      have hA_ne : alleeQuadA α γ μ d₀ ≠ 0 := (alleeQuadA_pos hα hγ hμ₀ hd₀).ne'
      rcases mul_eq_zero.mp hquad with hleft | hright
      · have hx := sub_eq_zero.mp ((mul_eq_zero.mp hleft).resolve_left hA_ne)
        exact Or.inl (Prod.ext (by rw [coexistencePtLower_fst, hx])
          (by rw [coexistencePtLower_snd, hy_eq, hx]))
      · have hx := sub_eq_zero.mp hright
        exact Or.inr (Prod.ext (by rw [coexistencePtUpper_fst, hx])
          (by rw [coexistencePtUpper_snd, hy_eq, hx]))
  · rintro (rfl | rfl | rfl)
    · exact ⟨zero_mem_nonnegQuadrant, isFixedPt_mosquitoAlleeMap_zero α β γ μ d₀⟩
    · exact ⟨coexistencePtLower_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβ.le,
        isFixedPt_mosquitoAlleeMap_coexistencePtLower hα hγ hμ₀ hd₀ hβ.le⟩
    · exact ⟨coexistencePtUpper_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβ.le,
        isFixedPt_mosquitoAlleeMap_coexistencePtUpper hα hγ hμ₀ hd₀ hβ.le⟩

/-- Complete fixed-point classification for $\beta > \nu$: exact fixed-point set in
`nonnegQuadrant`, pairwise distinctness of all three equilibria, and strict North-East ordering from
`coexistencePtLower` to `coexistencePtUpper`. -/
theorem fixedPts_mosquitoAlleeMap_nonnegQuadrant_of_gt {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) (hβ : alleeThreshold α γ μ d₀ < β) :
    {z ∈ nonnegQuadrant | Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) z} =
        {(0, 0), coexistencePtLower α β γ μ d₀, coexistencePtUpper α β γ μ d₀} ∧
      ((0 : ℝ), (0 : ℝ)) ≠ coexistencePtLower α β γ μ d₀ ∧
      ((0 : ℝ), (0 : ℝ)) ≠ coexistencePtUpper α β γ μ d₀ ∧
      coexistencePtLower α β γ μ d₀ ≠ coexistencePtUpper α β γ μ d₀ ∧
      NorthEastLE (coexistencePtLower α β γ μ d₀) (coexistencePtUpper α β γ μ d₀) ∧
      (coexistencePtLower α β γ μ d₀).1 < (coexistencePtUpper α β γ μ d₀).1 ∧
      (coexistencePtLower α β γ μ d₀).2 < (coexistencePtUpper α β γ μ d₀).2 :=
  ⟨fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_gt hα hγ hμ₀ hd₀ hβ,
    zero_ne_coexistencePtLower hα hγ hμ₀ hd₀ hβ.le,
    zero_ne_coexistencePtUpper hα hγ hμ₀ hd₀ hβ.le,
    coexistencePtLower_ne_coexistencePtUpper hα hγ hμ₀ hd₀ hβ,
    northEastLE_coexistencePtLower_coexistencePtUpper hα hγ hμ₀ hd₀ hβ,
    coexistencePtLower_fst_lt_coexistencePtUpper_fst hα hγ hμ₀ hd₀ hβ,
    coexistencePtLower_snd_lt_coexistencePtUpper_snd hα hγ hμ₀ hd₀ hβ⟩

end FixedPointClassification

/-! ### 2. Fréchet Differentiability, Jacobian Matrix, and Characteristic Polynomial -/

section JacobianAndCharPoly

/-- Explicit continuous linear map giving the Fréchet derivative of `mosquitoAlleeMap` at any
point `z : ℝ × ℝ` away from the singular lines `1 + z.1 = 0` and `γ + z.2 = 0`. -/
noncomputable def mosquitoAlleeFDeriv (α β γ μ d₀ : ℝ) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((1 - d₀ - α / (1 + z.1) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (β * z.2 * (2 * γ + z.2) / (γ + z.2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((α / (1 + z.1) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 - μ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Defining formula for `Dynamics.mosquitoAlleeFDeriv`. -/
theorem mosquitoAlleeFDeriv_def (α β γ μ d₀ : ℝ) (z : ℝ × ℝ) :
    mosquitoAlleeFDeriv α β γ μ d₀ z =
      ((1 - d₀ - α / (1 + z.1) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (β * z.2 * (2 * γ + z.2) / (γ + z.2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((α / (1 + z.1) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 - μ) • ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

@[simp, grind =] theorem mosquitoAlleeFDeriv_apply (α β γ μ d₀ : ℝ) (z v : ℝ × ℝ) :
    mosquitoAlleeFDeriv α β γ μ d₀ z v =
      ((1 - d₀ - α / (1 + z.1) ^ 2) * v.1 + (β * z.2 * (2 * γ + z.2) / (γ + z.2) ^ 2) * v.2,
        (α / (1 + z.1) ^ 2) * v.1 + (1 - μ) * v.2) := rfl

private lemma hasDerivAt_alleeBirthTerm (β γ y : ℝ) (hy : γ + y ≠ 0) :
    HasDerivAt (fun t ↦ β * t ^ 2 / (γ + t)) (β * y * (2 * γ + y) / (γ + y) ^ 2) y := by
  have hnum : HasDerivAt (fun t ↦ β * t ^ 2) (β * (2 * y)) y := by
    simpa [pow_one] using (hasDerivAt_pow 2 y).const_mul β
  have hden : HasDerivAt (fun t ↦ γ + t) 1 y := by simpa using (hasDerivAt_id y).const_add γ
  convert hnum.div hden hy using 1; field_simp [hy]; ring

private lemma hasDerivAt_larvaeSurvTerm (α d₀ x : ℝ) (hx : 1 + x ≠ 0) :
    HasDerivAt (fun t ↦ (1 - d₀ - α / (1 + t)) * t) (1 - d₀ - α / (1 + x) ^ 2) x := by
  have hden : HasDerivAt (fun t ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have hfrac : HasDerivAt (fun t ↦ α / (1 + t)) (-α / (1 + x) ^ 2) x := by
    convert (hasDerivAt_const x α).div hden hx using 1; ring
  have hcoef : HasDerivAt (fun t ↦ 1 - d₀ - α / (1 + t)) (α / (1 + x) ^ 2) x := by
    convert (hasDerivAt_const x (1 - d₀)).sub hfrac using 1; ring
  have hmul : HasDerivAt (fun t ↦ (1 - d₀ - α / (1 + t)) * t)
      (α / (1 + x) ^ 2 * x + (1 - d₀ - α / (1 + x)) * 1) x := hcoef.mul (hasDerivAt_id x)
  rwa [show α / (1 + x) ^ 2 * x + (1 - d₀ - α / (1 + x)) * 1 =
    1 - d₀ - α / (1 + x) ^ 2 by field_simp [hx]; ring] at hmul

private lemma hasDerivAt_emergenceTerm (α x : ℝ) (hx : 1 + x ≠ 0) :
    HasDerivAt (fun t ↦ α * t / (1 + t)) (α / (1 + x) ^ 2) x := by
  have hnum : HasDerivAt (fun t ↦ α * t) α x := by simpa using (hasDerivAt_id x).const_mul α
  have hden : HasDerivAt (fun t ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  convert hnum.div hden hx using 1; field_simp [hx]; ring

/-- Explicit Fréchet derivative of `mosquitoAlleeMap` at any `z : ℝ × ℝ` with `1 + z.1 ≠ 0` and
`γ + z.2 ≠ 0`. -/
theorem hasFDerivAt_mosquitoAlleeMap (α β γ μ d₀ : ℝ) {z : ℝ × ℝ}
    (hx : 1 + z.1 ≠ 0) (hy : γ + z.2 ≠ 0) :
    HasFDerivAt (mosquitoAlleeMap α β γ μ d₀) (mosquitoAlleeFDeriv α β γ μ d₀ z) z := by
  have hf1_y := (hasDerivAt_alleeBirthTerm β γ z.2 hy).comp_hasFDerivAt z
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hf1_x := (hasDerivAt_larvaeSurvTerm α d₀ z.1 hx).comp_hasFDerivAt z
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hf2_x := (hasDerivAt_emergenceTerm α z.1 hx).comp_hasFDerivAt z
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hf2_y := (by simpa using (hasDerivAt_id z.2).const_mul (1 - μ) :
    HasDerivAt (fun t ↦ (1 - μ) * t) (1 - μ) z.2).comp_hasFDerivAt z
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  rw [mosquitoAlleeMap_def, mosquitoAlleeFDeriv_def]
  have hf1 := hf1_y.add hf1_x
  rw [add_comm ((β * z.2 * (2 * γ + z.2) / (γ + z.2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)] at hf1
  exact hf1.prodMk (hf2_x.add hf2_y)

/-- `mosquitoAlleeMap` is Fréchet differentiable at `z : ℝ × ℝ` with `1 + z.1 ≠ 0` and
`γ + z.2 ≠ 0`. -/
theorem differentiableAt_mosquitoAlleeMap (α β γ μ d₀ : ℝ) {z : ℝ × ℝ}
    (hx : 1 + z.1 ≠ 0) (hy : γ + z.2 ≠ 0) :
    DifferentiableAt ℝ (mosquitoAlleeMap α β γ μ d₀) z :=
  (hasFDerivAt_mosquitoAlleeMap α β γ μ d₀ hx hy).differentiableAt

/-- For $\gamma > 0$, `mosquitoAlleeMap` is Fréchet differentiable at every point of
`nonnegQuadrant`. -/
theorem differentiableAt_mosquitoAlleeMap_of_mem_nonnegQuadrant (α β γ μ d₀ : ℝ)
    (hγ : 0 < γ) {z : ℝ × ℝ} (hz : z ∈ nonnegQuadrant) :
    DifferentiableAt ℝ (mosquitoAlleeMap α β γ μ d₀) z := by
  rcases mem_nonnegQuadrant_iff.mp hz with ⟨hx, hy⟩
  exact differentiableAt_mosquitoAlleeMap α β γ μ d₀ (by linarith) (by linarith)

/-- Exact $2 \times 2$ Jacobian matrix $J_{W_0}(z)$ of `mosquitoAlleeMap` at any `z : ℝ × ℝ` with
`1 + z.1 ≠ 0` and `γ + z.2 ≠ 0`. -/
theorem planarJacobianMatrix_mosquitoAlleeMap (α β γ μ d₀ : ℝ) {z : ℝ × ℝ}
    (hx : 1 + z.1 ≠ 0) (hy : γ + z.2 ≠ 0) :
    planarJacobianMatrix (mosquitoAlleeMap α β γ μ d₀) z =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then 1 - d₀ - α / (1 + z.1) ^ 2 else β * z.2 * (2 * γ + z.2) / (γ + z.2) ^ 2
        else
          if j = 0 then α / (1 + z.1) ^ 2 else 1 - μ := by
  rw [planarJacobianMatrix_of_hasFDerivAt (hasFDerivAt_mosquitoAlleeMap α β γ μ d₀ hx hy)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Top-left Jacobian entry $(0, 0)$ of `mosquitoAlleeMap`. -/
theorem planarJacobianMatrix_mosquitoAlleeMap_zero_zero (α β γ μ d₀ : ℝ) {z : ℝ × ℝ}
    (hx : 1 + z.1 ≠ 0) (hy : γ + z.2 ≠ 0) :
    planarJacobianMatrix (mosquitoAlleeMap α β γ μ d₀) z 0 0 = 1 - d₀ - α / (1 + z.1) ^ 2 := by
  rw [planarJacobianMatrix_mosquitoAlleeMap α β γ μ d₀ hx hy]; simp

/-- Top-right Jacobian entry $(0, 1)$ of `mosquitoAlleeMap`. -/
theorem planarJacobianMatrix_mosquitoAlleeMap_zero_one (α β γ μ d₀ : ℝ) {z : ℝ × ℝ}
    (hx : 1 + z.1 ≠ 0) (hy : γ + z.2 ≠ 0) :
    planarJacobianMatrix (mosquitoAlleeMap α β γ μ d₀) z 0 1 =
      β * z.2 * (2 * γ + z.2) / (γ + z.2) ^ 2 := by
  rw [planarJacobianMatrix_mosquitoAlleeMap α β γ μ d₀ hx hy]; simp

/-- Bottom-left Jacobian entry $(1, 0)$ of `mosquitoAlleeMap`. -/
theorem planarJacobianMatrix_mosquitoAlleeMap_one_zero (α β γ μ d₀ : ℝ) {z : ℝ × ℝ}
    (hx : 1 + z.1 ≠ 0) (hy : γ + z.2 ≠ 0) :
    planarJacobianMatrix (mosquitoAlleeMap α β γ μ d₀) z 1 0 = α / (1 + z.1) ^ 2 := by
  rw [planarJacobianMatrix_mosquitoAlleeMap α β γ μ d₀ hx hy]; simp

/-- Bottom-right Jacobian entry $(1, 1)$ of `mosquitoAlleeMap`. -/
theorem planarJacobianMatrix_mosquitoAlleeMap_one_one (α β γ μ d₀ : ℝ) {z : ℝ × ℝ}
    (hx : 1 + z.1 ≠ 0) (hy : γ + z.2 ≠ 0) :
    planarJacobianMatrix (mosquitoAlleeMap α β γ μ d₀) z 1 1 = 1 - μ := by
  rw [planarJacobianMatrix_mosquitoAlleeMap α β γ μ d₀ hx hy]; simp

/-- Linear coefficient $B = \mu + d_0 + \frac{\alpha}{(1 + x)^2} - 2$ of the Jacobian
characteristic polynomial of `mosquitoAlleeMap` at `z = (x, y)`. -/
theorem planarCharPolyB_mosquitoAlleeMap (α β γ μ d₀ : ℝ) {z : ℝ × ℝ}
    (hx : 1 + z.1 ≠ 0) (hy : γ + z.2 ≠ 0) :
    planarCharPolyB (mosquitoAlleeMap α β γ μ d₀) z = μ + d₀ + α / (1 + z.1) ^ 2 - 2 := by
  rw [planarCharPolyB_of_hasFDerivAt (hasFDerivAt_mosquitoAlleeMap α β γ μ d₀ hx hy)]
  simp only [mosquitoAlleeFDeriv_apply, mul_one, mul_zero, add_zero, zero_add]
  ring

/-- Determinant form of the constant term $C = \det J_{W_0}(z)$ for `mosquitoAlleeMap`. -/
theorem planarCharPolyC_mosquitoAlleeMap_eq_sub (α β γ μ d₀ : ℝ) {z : ℝ × ℝ}
    (hx : 1 + z.1 ≠ 0) (hy : γ + z.2 ≠ 0) :
    planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) z =
      (1 - d₀ - α / (1 + z.1) ^ 2) * (1 - μ) -
        (β * z.2 * (2 * γ + z.2) / (γ + z.2) ^ 2) * (α / (1 + z.1) ^ 2) := by
  rw [planarCharPolyC_of_hasFDerivAt (hasFDerivAt_mosquitoAlleeMap α β γ μ d₀ hx hy)]
  simp [mosquitoAlleeFDeriv_apply]

/-- Expanded formula for the constant term
$C = 1 - \mu - d_0 - \frac{\alpha}{(1 + x)^2} + \mu d_0 + \frac{\alpha}{(1 + x)^2}
\left(\mu - \frac{\beta y (2 \gamma + y)}{(\gamma + y)^2}\right)$ of the Jacobian characteristic
polynomial of `mosquitoAlleeMap`. -/
theorem planarCharPolyC_mosquitoAlleeMap (α β γ μ d₀ : ℝ) {z : ℝ × ℝ}
    (hx : 1 + z.1 ≠ 0) (hy : γ + z.2 ≠ 0) :
    planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) z =
      1 - μ - d₀ - α / (1 + z.1) ^ 2 + μ * d₀ +
        α / (1 + z.1) ^ 2 * (μ - β * z.2 * (2 * γ + z.2) / (γ + z.2) ^ 2) := by
  rw [planarCharPolyC_mosquitoAlleeMap_eq_sub α β γ μ d₀ hx hy]; ring

/-- On `nonnegQuadrant`, the Jacobian determinant $C = \det J_{W_0}(z)$ satisfies $C < 1$ under
$\alpha > 0$, $\beta \ge 0$, $\gamma > 0$, $0 < \mu \le 1$, $d_0 > 0$, and $\alpha + d_0 \le 1$. -/
theorem planarCharPolyC_mosquitoAlleeMap_lt_one {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) {z : ℝ × ℝ} (hz : z ∈ nonnegQuadrant) :
    planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) z < 1 := by
  rcases mem_nonnegQuadrant_iff.mp hz with ⟨hx, hy⟩
  rw [planarCharPolyC_mosquitoAlleeMap_eq_sub α β γ μ d₀ (by linarith) (by linarith)]
  have hdiv_le : α / (1 + z.1) ^ 2 ≤ α := div_le_self hα.le (by nlinarith)
  have hdiv_pos : 0 < α / (1 + z.1) ^ 2 := div_pos hα (by positivity)
  have hprod1 : (1 - d₀ - α / (1 + z.1) ^ 2) * (1 - μ) < 1 := by
    calc (1 - d₀ - α / (1 + z.1) ^ 2) * (1 - μ)
        ≤ 1 * (1 - μ) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hμ₁)
      _ < 1 := by linarith
  have hprod2 : 0 ≤ (β * z.2 * (2 * γ + z.2) / (γ + z.2) ^ 2) * (α / (1 + z.1) ^ 2) := by
    positivity
  linarith

/-- Key algebraic identity for $F(1)$ at any positive fixed point `zStar ∈ nonnegQuadrant`
(`0 < zStar.1`) of `mosquitoAlleeMap` when $\alpha, \gamma, \mu > 0$:
$$F(1) = \frac{A \, (z^*.1)^2 - C_q}{(1 + z^*.1)(\gamma \mu + (\alpha + \gamma \mu) z^*.1)},$$
where $A = \mathrm{alleeQuadA}\;\alpha\;\gamma\;\mu\;d_0$ and
$C_q = \mathrm{alleeQuadC}\;\alpha\;\gamma\;\mu\;d_0$. -/
theorem monicQuadraticEval_one_mosquitoAlleeMap_of_posFixedPt {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) {zStar : ℝ × ℝ}
    (hz : zStar ∈ nonnegQuadrant) (hx_pos : 0 < zStar.1)
    (hfix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) zStar) :
    monicQuadraticEval (planarCharPolyB (mosquitoAlleeMap α β γ μ d₀) zStar)
        (planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) zStar) 1 =
      (alleeQuadA α γ μ d₀ * zStar.1 ^ 2 - alleeQuadC α γ μ d₀) /
        ((1 + zStar.1) * (γ * μ + (α + γ * μ) * zStar.1)) := by
  have hy_nonneg : 0 ≤ zStar.2 := (mem_nonnegQuadrant_iff.mp hz).2
  have h1x_ne : 1 + zStar.1 ≠ 0 := by linarith
  have hγy_ne : γ + zStar.2 ≠ 0 := by linarith
  have hμ_ne : μ ≠ 0 := hμ₀.ne'
  have hD_ne : γ * μ + (α + γ * μ) * zStar.1 ≠ 0 :=
    (by positivity : 0 < γ * μ + (α + γ * μ) * zStar.1).ne'
  rcases (isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff hγ hμ₀ hz).mp hfix with
    hzero | ⟨-, hy_eq, hquad⟩
  · exfalso; rw [hzero] at hx_pos; exact lt_irrefl 0 hx_pos
  · rw [adultEquilibriumOfLarvae_apply] at hy_eq
    have hβ_eq : α ^ 2 * β * zStar.1 =
        d₀ * μ * (α + γ * μ) * zStar.1 ^ 2 +
          μ * (d₀ * γ * μ + (α + d₀) * (α + γ * μ)) * zStar.1 +
          γ * μ ^ 2 * (α + d₀) := by
      rw [alleeQuadEval_apply, alleeQuadA_def, alleeQuadB_def, alleeQuadC_def] at hquad; linarith
    rw [monicQuadraticEval_one, planarCharPolyB_mosquitoAlleeMap α β γ μ d₀ h1x_ne hγy_ne,
      planarCharPolyC_mosquitoAlleeMap α β γ μ d₀ h1x_ne hγy_ne,
      alleeQuadA_def, alleeQuadC_def]
    rw [hy_eq] at hγy_ne ⊢
    rw [show 1 + (μ + d₀ + α / (1 + zStar.1) ^ 2 - 2) +
        (1 - μ - d₀ - α / (1 + zStar.1) ^ 2 + μ * d₀ + α / (1 + zStar.1) ^ 2 *
          (μ - β * (α * zStar.1 / (μ * (1 + zStar.1))) *
            (2 * γ + α * zStar.1 / (μ * (1 + zStar.1))) /
            (γ + α * zStar.1 / (μ * (1 + zStar.1))) ^ 2)) =
      (μ * (d₀ * (1 + zStar.1) ^ 2 + α) * (γ * μ + (α + γ * μ) * zStar.1) ^ 2 -
        α ^ 2 * β * zStar.1 * (2 * γ * μ * (1 + zStar.1) + α * zStar.1)) /
          ((1 + zStar.1) ^ 2 * (γ * μ + (α + γ * μ) * zStar.1) ^ 2) by
      field_simp [h1x_ne, hμ_ne, hD_ne, hγy_ne]; ring, hβ_eq]
    field_simp [h1x_ne, hD_ne]; ring

end JacobianAndCharPoly

/-! ### 3. Local Stability Classification at All Equilibria -/

section EquilibriumStability

/-- Under $\alpha, \gamma, \mu, d_0 > 0$, $\mu \le 1$, and $\alpha + d_0 \le 1$, the extinction
equilibrium `(0, 0)` is an attracting planar fixed point of `mosquitoAlleeMap` for all $\beta \in
\mathbb{R}$. -/
theorem isPlanarAttractingFixedPt_mosquitoAlleeMap_zero {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) :
    IsPlanarAttractingFixedPt (mosquitoAlleeMap α β γ μ d₀) (0, 0) := by
  have hfix := isFixedPt_mosquitoAlleeMap_zero α β γ μ d₀
  have hdiff := differentiableAt_mosquitoAlleeMap_of_mem_nonnegQuadrant
    α β γ μ d₀ hγ zero_mem_nonnegQuadrant
  rw [isPlanarAttractingFixedPt_iff_jury hfix hdiff]
  have hγ0 : γ + ((0 : ℝ), (0 : ℝ)).2 ≠ 0 := by simpa using hγ.ne'
  rw [planarCharPolyB_mosquitoAlleeMap α β γ μ d₀ (by norm_num) hγ0,
    planarCharPolyC_mosquitoAlleeMap_eq_sub α β γ μ d₀ (by norm_num) hγ0]
  simp only [add_zero, one_pow, div_one, zero_mul, mul_zero, zero_div, sub_zero]
  have hmul : 0 < μ * (α + d₀) := mul_pos hμ₀ (add_pos hα hd₀)
  refine ⟨by rw [monicQuadraticEval_one]; linarith,
    by rw [monicQuadraticEval_neg_one]; linarith,
    calc (1 - d₀ - α) * (1 - μ) ≤ 1 * (1 - μ) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hμ₁)
      _ < 1 := by linarith⟩

/-- Local stability classification when $\beta < \nu$: `(0, 0)` is the unique fixed point of
`mosquitoAlleeMap` in `nonnegQuadrant` and is attracting. -/
theorem fixedPt_type_of_lt {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβ : β < alleeThreshold α γ μ d₀) :
    {z ∈ nonnegQuadrant | Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) z} = {(0, 0)} ∧
      IsPlanarAttractingFixedPt (mosquitoAlleeMap α β γ μ d₀) (0, 0) :=
  ⟨fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_lt hα hγ hμ₀ hd₀ hβ,
    isPlanarAttractingFixedPt_mosquitoAlleeMap_zero hα hγ hμ₀ hμ₁ hd₀ hαd₀⟩

/-- At the tangent bifurcation $\beta = \nu$, the characteristic polynomial at `coexistencePtTan`
satisfies $F(1) = 0$. -/
theorem monicQuadraticEval_one_coexistencePtTan_eq_zero {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) (hβ : β = alleeThreshold α γ μ d₀) :
    monicQuadraticEval
      (planarCharPolyB (mosquitoAlleeMap α β γ μ d₀) (coexistencePtTan α γ μ d₀))
      (planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) (coexistencePtTan α γ μ d₀)) 1 = 0 := by
  rw [monicQuadraticEval_one_mosquitoAlleeMap_of_posFixedPt hα hγ hμ₀
    (coexistencePtTan_mem_nonnegQuadrant hα hγ hμ₀ hd₀)
    (by simpa [coexistencePtTan_fst] using coexistenceCoordTan_pos hα hγ hμ₀ hd₀)
    (isFixedPt_mosquitoAlleeMap_coexistencePtTan hα hγ hμ₀ hd₀ hβ),
    coexistencePtTan_fst, sq_coexistenceCoordTan hα hγ hμ₀ hd₀,
    mul_div_cancel₀ _ (alleeQuadA_pos hα hγ hμ₀ hd₀).ne', sub_self, zero_div]

/-- At $\beta = \nu$ under $\alpha, \gamma, \mu, d_0 > 0$, $\mu \le 1$, and $\alpha + d_0 \le 1$,
the Jacobian determinant at `coexistencePtTan` satisfies $|C| < 1$. -/
theorem abs_planarCharPolyC_coexistencePtTan_lt_one {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβ : β = alleeThreshold α γ μ d₀) :
    |planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) (coexistencePtTan α γ μ d₀)| < 1 := by
  have hF1 := monicQuadraticEval_one_coexistencePtTan_eq_zero hα hγ hμ₀ hd₀ hβ
  rw [monicQuadraticEval_one] at hF1
  rcases mem_nonnegQuadrant_iff.mp
    (coexistencePtTan_mem_nonnegQuadrant hα hγ hμ₀ hd₀) with ⟨hx_ge, hy_ge⟩
  have hB := planarCharPolyB_mosquitoAlleeMap α β γ μ d₀ (by linarith) (by linarith)
  have hx_pos : 0 < (coexistencePtTan α γ μ d₀).1 := by
    simpa [coexistencePtTan_fst] using coexistenceCoordTan_pos hα hγ hμ₀ hd₀
  have hdiv_pos : 0 < α / (1 + (coexistencePtTan α γ μ d₀).1) ^ 2 := div_pos hα (by positivity)
  have hdiv_lt : α / (1 + (coexistencePtTan α γ μ d₀).1) ^ 2 < α :=
    (div_lt_iff₀ (by positivity)).mpr (lt_mul_of_one_lt_right hα (by nlinarith))
  rw [show planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) (coexistencePtTan α γ μ d₀) =
      1 - μ - d₀ - α / (1 + (coexistencePtTan α γ μ d₀).1) ^ 2 by linarith, abs_lt]
  constructor <;> linarith

/-- At $\beta = \nu$ under $\alpha, \gamma, \mu, d_0 > 0$, $\mu \le 1$, and $\alpha + d_0 \le 1$,
`coexistencePtTan` is a semi-attracting planar fixed point of `mosquitoAlleeMap`. -/
theorem isPlanarSemiAttractingFixedPt_coexistencePtTan {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβ : β = alleeThreshold α γ μ d₀) :
    IsPlanarSemiAttractingFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtTan α γ μ d₀) := by
  rw [isPlanarSemiAttractingFixedPt_iff_jury
    (isFixedPt_mosquitoAlleeMap_coexistencePtTan hα hγ hμ₀ hd₀ hβ)
    (differentiableAt_mosquitoAlleeMap_of_mem_nonnegQuadrant α β γ μ d₀ hγ
      (coexistencePtTan_mem_nonnegQuadrant hα hγ hμ₀ hd₀))]
  exact ⟨monicQuadraticEval_one_coexistencePtTan_eq_zero hα hγ hμ₀ hd₀ hβ,
    abs_planarCharPolyC_coexistencePtTan_lt_one hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβ⟩

/-- At $\beta = \nu$ under $\alpha, \gamma, \mu, d_0 > 0$, $\mu \le 1$, and $\alpha + d_0 \le 1$,
`coexistencePtTan` is non-hyperbolic. -/
theorem not_isPlanarHyperbolicFixedPt_coexistencePtTan {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβ : β = alleeThreshold α γ μ d₀) :
    ¬ IsPlanarHyperbolicFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtTan α γ μ d₀) :=
  (isPlanarSemiAttractingFixedPt_coexistencePtTan
    hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβ).not_isPlanarHyperbolicFixedPt

/-- Local stability classification at $\beta = \nu$: `nonnegQuadrant` contains two distinct fixed
points `(0, 0)` and `coexistencePtTan α γ μ d₀`, with `(0, 0)` attracting and `coexistencePtTan`
non-hyperbolic and semi-attracting. -/
theorem fixedPt_type_of_eq {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβ : β = alleeThreshold α γ μ d₀) :
    {z ∈ nonnegQuadrant | Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) z} =
        {(0, 0), coexistencePtTan α γ μ d₀} ∧
      ((0 : ℝ), (0 : ℝ)) ≠ coexistencePtTan α γ μ d₀ ∧
      IsPlanarAttractingFixedPt (mosquitoAlleeMap α β γ μ d₀) (0, 0) ∧
      ¬ IsPlanarHyperbolicFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtTan α γ μ d₀) ∧
      IsPlanarSemiAttractingFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtTan α γ μ d₀) :=
  ⟨fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_eq hα hγ hμ₀ hd₀ hβ,
    zero_ne_coexistencePtTan hα hγ hμ₀ hd₀,
    isPlanarAttractingFixedPt_mosquitoAlleeMap_zero hα hγ hμ₀ hμ₁ hd₀ hαd₀,
    not_isPlanarHyperbolicFixedPt_coexistencePtTan hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβ,
    isPlanarSemiAttractingFixedPt_coexistencePtTan hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβ⟩

private lemma alleeQuadA_mul_sq_sub_alleeQuadC_eq {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ ≤ β) (x : ℝ) :
    alleeQuadA α γ μ d₀ * x ^ 2 - alleeQuadC α γ μ d₀ =
      alleeQuadA α γ μ d₀ *
        (x ^ 2 - coexistenceCoordLower α β γ μ d₀ * coexistenceCoordUpper α β γ μ d₀) := by
  rw [mul_sub, ← mul_div_cancel₀ (alleeQuadC α γ μ d₀) (alleeQuadA_pos hα hγ hμ₀ hd₀).ne',
    ← coexistenceCoordLower_mul_coexistenceCoordUpper hα hγ hμ₀ hd₀ hβ]

/-- For $\beta > \nu$ under positive parameters, $F(1) > 0$ at `coexistencePtUpper`. -/
theorem monicQuadraticEval_one_coexistencePtUpper_pos {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀)
    (hβ : alleeThreshold α γ μ d₀ < β) :
    0 < monicQuadraticEval
      (planarCharPolyB (mosquitoAlleeMap α β γ μ d₀) (coexistencePtUpper α β γ μ d₀))
      (planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) (coexistencePtUpper α β γ μ d₀)) 1 := by
  have hx₃_pos := coexistenceCoordUpper_pos hα hγ hμ₀ hd₀ hβ.le
  rw [monicQuadraticEval_one_mosquitoAlleeMap_of_posFixedPt hα hγ hμ₀
    (coexistencePtUpper_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβ.le)
    (by simpa [coexistencePtUpper_fst] using hx₃_pos)
    (isFixedPt_mosquitoAlleeMap_coexistencePtUpper hα hγ hμ₀ hd₀ hβ.le), coexistencePtUpper_fst,
    alleeQuadA_mul_sq_sub_alleeQuadC_eq hα hγ hμ₀ hd₀ hβ.le]
  have hnum_pos : 0 < alleeQuadA α γ μ d₀ *
      ((coexistenceCoordUpper α β γ μ d₀) ^ 2 -
        coexistenceCoordLower α β γ μ d₀ * coexistenceCoordUpper α β γ μ d₀) := by
    rw [show (coexistenceCoordUpper α β γ μ d₀) ^ 2 -
        coexistenceCoordLower α β γ μ d₀ * coexistenceCoordUpper α β γ μ d₀ =
      coexistenceCoordUpper α β γ μ d₀ *
        (coexistenceCoordUpper α β γ μ d₀ - coexistenceCoordLower α β γ μ d₀) by ring]
    exact mul_pos (alleeQuadA_pos hα hγ hμ₀ hd₀) (mul_pos hx₃_pos
      (sub_pos.mpr (coexistenceCoordLower_lt_coexistenceCoordUpper hα hγ hμ₀ hd₀ hβ)))
  exact div_pos hnum_pos (by positivity)

/-- For $\beta > \nu$ under $\alpha, \gamma, \mu, d_0 > 0$, $\mu \le 1$, and $\alpha + d_0 \le 1$,
$F(-1) > 0$ at `coexistencePtUpper`. -/
theorem monicQuadraticEval_neg_one_coexistencePtUpper_pos {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβ : alleeThreshold α γ μ d₀ < β) :
    0 < monicQuadraticEval
      (planarCharPolyB (mosquitoAlleeMap α β γ μ d₀) (coexistencePtUpper α β γ μ d₀))
      (planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) (coexistencePtUpper α β γ μ d₀)) (-1) := by
  have hF1 := monicQuadraticEval_one_coexistencePtUpper_pos hα hγ hμ₀ hd₀ hβ
  have hsub := monicQuadraticEval_sub_neg_one
    (planarCharPolyB (mosquitoAlleeMap α β γ μ d₀) (coexistencePtUpper α β γ μ d₀))
    (planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) (coexistencePtUpper α β γ μ d₀))
  rcases mem_nonnegQuadrant_iff.mp
    (coexistencePtUpper_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβ.le) with ⟨hx_ge, hy_ge⟩
  have hB := planarCharPolyB_mosquitoAlleeMap α β γ μ d₀ (by linarith) (by linarith)
  have hdiv_le : α / (1 + (coexistencePtUpper α β γ μ d₀).1) ^ 2 ≤ α :=
    div_le_self hα.le (by nlinarith)
  linarith

/-- For $\beta > \nu$ under $\alpha, \gamma, \mu, d_0 > 0$, $\mu \le 1$, and $\alpha + d_0 \le 1$,
the upper coexistence equilibrium `coexistencePtUpper` is always an attracting planar fixed point
of `mosquitoAlleeMap`. -/
theorem isPlanarAttractingFixedPt_coexistencePtUpper {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβ : alleeThreshold α γ μ d₀ < β) :
    IsPlanarAttractingFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtUpper α β γ μ d₀) := by
  have hz := coexistencePtUpper_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβ.le
  rw [isPlanarAttractingFixedPt_iff_jury
    (isFixedPt_mosquitoAlleeMap_coexistencePtUpper hα hγ hμ₀ hd₀ hβ.le)
    (differentiableAt_mosquitoAlleeMap_of_mem_nonnegQuadrant α β γ μ d₀ hγ hz)]
  exact ⟨monicQuadraticEval_one_coexistencePtUpper_pos hα hγ hμ₀ hd₀ hβ,
    monicQuadraticEval_neg_one_coexistencePtUpper_pos hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβ,
    planarCharPolyC_mosquitoAlleeMap_lt_one hα ((alleeThreshold_pos hα hγ hμ₀ hd₀).trans hβ).le
      hγ hμ₀ hμ₁ hd₀ hαd₀ hz⟩

/-- For $\beta > \nu$ under positive parameters, $F(1) < 0$ always holds at `coexistencePtLower`.
-/
theorem monicQuadraticEval_one_coexistencePtLower_neg {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) (hβ : alleeThreshold α γ μ d₀ < β) :
    monicQuadraticEval
      (planarCharPolyB (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀))
      (planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀)) 1 < 0 := by
  have hx₂_pos := coexistenceCoordLower_pos hα hγ hμ₀ hd₀ hβ.le
  rw [monicQuadraticEval_one_mosquitoAlleeMap_of_posFixedPt hα hγ hμ₀
    (coexistencePtLower_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβ.le)
    (by simpa [coexistencePtLower_fst] using hx₂_pos)
    (isFixedPt_mosquitoAlleeMap_coexistencePtLower hα hγ hμ₀ hd₀ hβ.le), coexistencePtLower_fst,
    alleeQuadA_mul_sq_sub_alleeQuadC_eq hα hγ hμ₀ hd₀ hβ.le]
  have hnum_neg : alleeQuadA α γ μ d₀ *
      ((coexistenceCoordLower α β γ μ d₀) ^ 2 -
        coexistenceCoordLower α β γ μ d₀ * coexistenceCoordUpper α β γ μ d₀) < 0 := by
    rw [show (coexistenceCoordLower α β γ μ d₀) ^ 2 -
        coexistenceCoordLower α β γ μ d₀ * coexistenceCoordUpper α β γ μ d₀ =
      -(coexistenceCoordLower α β γ μ d₀ *
        (coexistenceCoordUpper α β γ μ d₀ - coexistenceCoordLower α β γ μ d₀)) by ring, mul_neg]
    exact neg_neg_of_pos (mul_pos (alleeQuadA_pos hα hγ hμ₀ hd₀) (mul_pos hx₂_pos
      (sub_pos.mpr (coexistenceCoordLower_lt_coexistenceCoordUpper hα hγ hμ₀ hd₀ hβ))))
  exact div_neg_of_neg_of_pos hnum_neg (by positivity)

private lemma coexistencePtLower_diff {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) (hβ : alleeThreshold α γ μ d₀ < β) :
    DifferentiableAt ℝ (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀) :=
  differentiableAt_mosquitoAlleeMap_of_mem_nonnegQuadrant α β γ μ d₀ hγ
    (coexistencePtLower_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβ.le)

/-- For $\beta > \nu$ under positive parameters, `coexistencePtLower` is a saddle fixed point if
and only if $0 < F(-1)$. -/
theorem isPlanarSaddleFixedPt_coexistencePtLower_iff {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) (hβ : alleeThreshold α γ μ d₀ < β) :
    IsPlanarSaddleFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀) ↔
      0 < monicQuadraticEval
        (planarCharPolyB (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀))
        (planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀)) (-1) :=
  isPlanarSaddleFixedPt_iff_of_eval_one_neg
    (isFixedPt_mosquitoAlleeMap_coexistencePtLower hα hγ hμ₀ hd₀ hβ.le)
    (coexistencePtLower_diff hα hγ hμ₀ hd₀ hβ)
    (monicQuadraticEval_one_coexistencePtLower_neg hα hγ hμ₀ hd₀ hβ)

/-- For $\beta > \nu$ under positive parameters, `coexistencePtLower` is non-hyperbolic if and only
if $F(-1) = 0$. -/
theorem not_isPlanarHyperbolicFixedPt_coexistencePtLower_iff {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) (hβ : alleeThreshold α γ μ d₀ < β) :
    ¬ IsPlanarHyperbolicFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀) ↔
      monicQuadraticEval
        (planarCharPolyB (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀))
        (planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀)) (-1) = 0 :=
  not_isPlanarHyperbolicFixedPt_iff_of_eval_one_neg
    (isFixedPt_mosquitoAlleeMap_coexistencePtLower hα hγ hμ₀ hd₀ hβ.le)
    (coexistencePtLower_diff hα hγ hμ₀ hd₀ hβ)
    (monicQuadraticEval_one_coexistencePtLower_neg hα hγ hμ₀ hd₀ hβ)

/-- For $\beta > \nu$ under positive parameters, `coexistencePtLower` is repelling if and only if
$F(-1) < 0$. -/
theorem isPlanarRepellingFixedPt_coexistencePtLower_iff {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) (hβ : alleeThreshold α γ μ d₀ < β) :
    IsPlanarRepellingFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀) ↔
      monicQuadraticEval
        (planarCharPolyB (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀))
        (planarCharPolyC (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀)) (-1) < 0 :=
  isPlanarRepellingFixedPt_iff_of_eval_one_neg
    (isFixedPt_mosquitoAlleeMap_coexistencePtLower hα hγ hμ₀ hd₀ hβ.le)
    (coexistencePtLower_diff hα hγ hμ₀ hd₀ hβ)
    (monicQuadraticEval_one_coexistencePtLower_neg hα hγ hμ₀ hd₀ hβ)

/-- Sharp stability trichotomy at `coexistencePtLower` when $\beta > \nu$: `coexistencePtLower` is
either a saddle ($0 < F(-1)$), non-hyperbolic ($F(-1) = 0$), or repelling ($F(-1) < 0$). -/
theorem coexistencePtLower_stability_trichotomy {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hd₀ : 0 < d₀) (hβ : alleeThreshold α γ μ d₀ < β) :
    IsPlanarSaddleFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀) ∨
      ¬ IsPlanarHyperbolicFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀) ∨
      IsPlanarRepellingFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀) := by
  let W := mosquitoAlleeMap α β γ μ d₀
  let p := coexistencePtLower α β γ μ d₀
  rcases lt_trichotomy (monicQuadraticEval (planarCharPolyB W p) (planarCharPolyC W p) (-1)) 0 with
    hneg | hzero | hpos
  · exact Or.inr (Or.inr
      ((isPlanarRepellingFixedPt_coexistencePtLower_iff hα hγ hμ₀ hd₀ hβ).mpr hneg))
  · exact Or.inr (Or.inl
      ((not_isPlanarHyperbolicFixedPt_coexistencePtLower_iff hα hγ hμ₀ hd₀ hβ).mpr hzero))
  · exact Or.inl ((isPlanarSaddleFixedPt_coexistencePtLower_iff hα hγ hμ₀ hd₀ hβ).mpr hpos)

/-- Sharp local stability classification when $\beta > \nu$: `nonnegQuadrant` contains three
pairwise distinct fixed points `(0, 0)`, `coexistencePtLower`, and `coexistencePtUpper`, where
`(0, 0)` and `coexistencePtUpper` are attracting and `coexistencePtLower` satisfies the
saddle/non-hyperbolic/repelling trichotomy. -/
theorem fixedPt_type_of_gt {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβ : alleeThreshold α γ μ d₀ < β) :
    {z ∈ nonnegQuadrant | Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) z} =
        {(0, 0), coexistencePtLower α β γ μ d₀, coexistencePtUpper α β γ μ d₀} ∧
      ((0 : ℝ), (0 : ℝ)) ≠ coexistencePtLower α β γ μ d₀ ∧
      ((0 : ℝ), (0 : ℝ)) ≠ coexistencePtUpper α β γ μ d₀ ∧
      coexistencePtLower α β γ μ d₀ ≠ coexistencePtUpper α β γ μ d₀ ∧
      IsPlanarAttractingFixedPt (mosquitoAlleeMap α β γ μ d₀) (0, 0) ∧
      IsPlanarAttractingFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtUpper α β γ μ d₀) ∧
      (IsPlanarSaddleFixedPt (mosquitoAlleeMap α β γ μ d₀) (coexistencePtLower α β γ μ d₀) ∨
        ¬ IsPlanarHyperbolicFixedPt (mosquitoAlleeMap α β γ μ d₀)
          (coexistencePtLower α β γ μ d₀) ∨
        IsPlanarRepellingFixedPt (mosquitoAlleeMap α β γ μ d₀)
          (coexistencePtLower α β γ μ d₀)) :=
  ⟨fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_gt hα hγ hμ₀ hd₀ hβ,
    zero_ne_coexistencePtLower hα hγ hμ₀ hd₀ hβ.le,
    zero_ne_coexistencePtUpper hα hγ hμ₀ hd₀ hβ.le,
    coexistencePtLower_ne_coexistencePtUpper hα hγ hμ₀ hd₀ hβ,
    isPlanarAttractingFixedPt_mosquitoAlleeMap_zero hα hγ hμ₀ hμ₁ hd₀ hαd₀,
    isPlanarAttractingFixedPt_coexistencePtUpper hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβ,
    coexistencePtLower_stability_trichotomy hα hγ hμ₀ hd₀ hβ⟩

end EquilibriumStability

/-! ### 4. Saddle Counterexample and Repelling Witness -/

section ErrataCounterexamples

private lemma alleeThreshold_lt_of_sqrt_bounds {α β γ μ d₀ p q : ℝ}
    (hα : α ≠ 0) (hμ₀ : 0 < μ) (hp₀ : 0 < p) (hq₀ : 0 < q)
    (hp : d₀ * γ * μ < p ^ 2) (hq : (α + d₀) * (α + γ * μ) < q ^ 2)
    (hbd : (μ / α ^ 2) * (p + q) ^ 2 ≤ β) : alleeThreshold α γ μ d₀ < β := by
  rw [alleeThreshold_def]
  have hs₁ := (Real.sqrt_lt' hp₀).mpr hp
  have hs₂ := (Real.sqrt_lt' hq₀).mpr hq
  have hsq : (√(d₀ * γ * μ) + √((α + d₀) * (α + γ * μ))) ^ 2 < (p + q) ^ 2 := by
    have h1 := Real.sqrt_nonneg (d₀ * γ * μ)
    have h2 := Real.sqrt_nonneg ((α + d₀) * (α + γ * μ))
    nlinarith
  exact (mul_lt_mul_of_pos_left hsq (by positivity)).trans_le hbd

private lemma sqrt_alleeDiscriminant_example2 :
    √(alleeDiscriminant (2 / 5) 9 1 (3 / 5) (1 / 2)) = 9 / 25 := by
  have hD : alleeDiscriminant (2 / 5) 9 1 (3 / 5) (1 / 2) = (9 / 25 : ℝ) ^ 2 := by
    rw [alleeDiscriminant_def, alleeQuadB_def]; norm_num
  rw [hD, Real.sqrt_sq (by norm_num)]

/-- For $\alpha = 2/5$, $\gamma = 1$, $\mu = 3/5$, and $d_0 = 1/2$, the critical threshold satisfies
`alleeThreshold (2/5) 1 (3/5) (1/2) < 9`. -/
theorem alleeThreshold_example2_lt : alleeThreshold (2 / 5) 1 (3 / 5) (1 / 2) < 9 :=
  alleeThreshold_lt_of_sqrt_bounds (p := 11 / 20) (q := 19 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For $\alpha = 2/5, \beta = 9, \gamma = 1, \mu = 3/5, d_0 = 1/2$, the lower coexistence point
equals `(3/5, 1/4)`. -/
theorem coexistencePtLower_example2_eq :
    coexistencePtLower (2 / 5) 9 1 (3 / 5) (1 / 2) = (3 / 5, 1 / 4) :=
  Prod.ext (by rw [coexistencePtLower_fst, coexistenceCoordLower_def,
    sqrt_alleeDiscriminant_example2]; norm_num)
    (by rw [coexistencePtLower_snd, coexistenceCoordLower_def, sqrt_alleeDiscriminant_example2,
      adultEquilibriumOfLarvae_apply]; norm_num)

/-- For $\alpha = 2/5, \beta = 9, \gamma = 1, \mu = 3/5, d_0 = 1/2$, the upper coexistence point
equals `(9/5, 3/7)`. -/
theorem coexistencePtUpper_example2_eq :
    coexistencePtUpper (2 / 5) 9 1 (3 / 5) (1 / 2) = (9 / 5, 3 / 7) :=
  Prod.ext (by rw [coexistencePtUpper_fst, coexistenceCoordUpper_def,
    sqrt_alleeDiscriminant_example2]; norm_num)
    (by rw [coexistencePtUpper_snd, coexistenceCoordUpper_def, sqrt_alleeDiscriminant_example2,
      adultEquilibriumOfLarvae_apply]; norm_num)

/-- Counterexample on the exact parameter values $\alpha = 2/5, \beta = 9, \gamma = 1, \mu = 3/5,
d_0 = 1/2$: all standing assumptions and $\beta > \nu$ hold, the positive equilibria are
$(3/5, 1/4)$ and $(9/5, 3/7)$, and `coexistencePtLower` is a saddle fixed point and not repelling.
-/
theorem mosquitoAlleeMap_saddle_counterexample_coexistencePtLower :
    (0 < (2 / 5 : ℝ) ∧ 0 < (9 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (3 / 5 : ℝ) ∧ (3 / 5 : ℝ) ≤ 1 ∧
        0 < (1 / 2 : ℝ) ∧ (2 / 5 : ℝ) + 1 / 2 ≤ 1) ∧
      alleeThreshold (2 / 5) 1 (3 / 5) (1 / 2) < 9 ∧
      coexistencePtLower (2 / 5) 9 1 (3 / 5) (1 / 2) = (3 / 5, 1 / 4) ∧
      coexistencePtUpper (2 / 5) 9 1 (3 / 5) (1 / 2) = (9 / 5, 3 / 7) ∧
      IsPlanarSaddleFixedPt (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))
        (coexistencePtLower (2 / 5) 9 1 (3 / 5) (1 / 2)) ∧
      ¬ IsPlanarRepellingFixedPt (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))
        (coexistencePtLower (2 / 5) 9 1 (3 / 5) (1 / 2)) := by
  have hsaddle : IsPlanarSaddleFixedPt (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))
      (coexistencePtLower (2 / 5) 9 1 (3 / 5) (1 / 2)) := by
    rw [isPlanarSaddleFixedPt_coexistencePtLower_iff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) alleeThreshold_example2_lt, coexistencePtLower_example2_eq,
      planarCharPolyB_mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2) (by norm_num) (by norm_num),
      planarCharPolyC_mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2) (by norm_num) (by norm_num),
      monicQuadraticEval_neg_one]
    norm_num
  exact ⟨by norm_num, alleeThreshold_example2_lt, coexistencePtLower_example2_eq,
    coexistencePtUpper_example2_eq, hsaddle, hsaddle.not_isPlanarRepellingFixedPt⟩

/-- For $\alpha = 1/2, \gamma = 1, \mu = 1, d_0 = 1/2$, the critical birth-rate threshold satisfies
`alleeThreshold (1/2) 1 1 (1/2) < 100`. -/
theorem alleeThreshold_repelling_witness_lt : alleeThreshold (1 / 2) 1 1 (1 / 2) < 100 :=
  alleeThreshold_lt_of_sqrt_bounds (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Witness showing that the repelling regime at `coexistencePtLower` is nonempty under all
standing parameter assumptions: at $\alpha = 1/2, \beta = 100, \gamma = 1, \mu = 1, d_0 = 1/2$, we
have $\beta > \nu$ and `coexistencePtLower` is a repelling planar fixed point. -/
theorem mosquitoAlleeMap_repelling_witness_coexistencePtLower :
    (0 < (1 / 2 : ℝ) ∧ 0 < (100 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧
        0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) + 1 / 2 ≤ 1) ∧
      alleeThreshold (1 / 2) 1 1 (1 / 2) < 100 ∧
      IsPlanarRepellingFixedPt (mosquitoAlleeMap (1 / 2) 100 1 1 (1 / 2))
        (coexistencePtLower (1 / 2) 100 1 1 (1 / 2)) := by
  refine ⟨by norm_num, alleeThreshold_repelling_witness_lt, ?_⟩
  rw [isPlanarRepellingFixedPt_coexistencePtLower_iff
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) alleeThreshold_repelling_witness_lt]
  have hβ := alleeThreshold_repelling_witness_lt
  let x₂ := coexistenceCoordLower (1 / 2) 100 1 1 (1 / 2)
  let x₃ := coexistenceCoordUpper (1 / 2) 100 1 1 (1 / 2)
  let W := mosquitoAlleeMap (1 / 2) 100 1 1 (1 / 2)
  let p := coexistencePtLower (1 / 2) 100 1 1 (1 / 2)
  have hx₂_pos : 0 < x₂ := coexistenceCoordLower_pos (α := 1 / 2) (β := 100) (γ := 1) (μ := 1)
    (d₀ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ.le
  have hx₃_gt : 1 < x₃ := by
    have hsum := coexistenceCoordLower_add_coexistenceCoordUpper (1 / 2) 100 1 1 (1 / 2)
    rw [alleeQuadA_def, alleeQuadB_def] at hsum
    have hle : x₂ ≤ x₃ := coexistenceCoordLower_le_coexistenceCoordUpper (α := 1 / 2) (β := 100)
      (γ := 1) (μ := 1) (d₀ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsum_val : x₂ + x₃ = 92 / 3 := hsum.trans (by norm_num)
    linarith
  have hx₂_lt : x₂ < 1 / 10 := by
    have heval : alleeQuadEval (1 / 2) 100 1 1 (1 / 2) (1 / 10) < 0 := by
      rw [alleeQuadEval_apply, alleeQuadA_def, alleeQuadB_def, alleeQuadC_def]; norm_num
    rw [alleeQuadEval_eq_mul_roots_of_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hβ.le] at heval
    have hA := alleeQuadA_pos (α := 1 / 2) (γ := 1) (μ := 1) (d₀ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_contra! hge
    have hl : (1 / 10 : ℝ) - x₂ ≤ 0 := by linarith
    have hr : (1 / 10 : ℝ) - x₃ ≤ 0 := by linarith
    linarith [mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hA.le hl) hr]
  have hz : p ∈ nonnegQuadrant := coexistencePtLower_mem_nonnegQuadrant (α := 1 / 2) (β := 100)
    (γ := 1) (μ := 1) (d₀ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ.le
  have hy_nonneg : 0 ≤ p.2 := (mem_nonnegQuadrant_iff.mp hz).2
  have hF1 : monicQuadraticEval (planarCharPolyB W p) (planarCharPolyC W p) 1 < -1 / 4 := by
    rw [monicQuadraticEval_one_mosquitoAlleeMap_of_posFixedPt (by norm_num) (by norm_num)
        (by norm_num) hz (by rw [coexistencePtLower_fst]; exact hx₂_pos)
        (isFixedPt_mosquitoAlleeMap_coexistencePtLower (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hβ.le), coexistencePtLower_fst, alleeQuadA_def, alleeQuadC_def]
    change (1 / 2 * 1 * (1 / 2 + 1 * 1) * x₂ ^ 2 - 1 * 1 ^ 2 * (1 / 2 + 1 / 2)) /
      ((1 + x₂) * (1 * 1 + (1 / 2 + 1 * 1) * x₂)) < -1 / 4
    rw [div_lt_iff₀ (by positivity : 0 < (1 + x₂) * (1 * 1 + (1 / 2 + 1 * 1) * x₂))]; nlinarith
  have hB_bound : -1 / 10 < planarCharPolyB W p := by
    rw [planarCharPolyB_mosquitoAlleeMap (1 / 2) 100 1 1 (1 / 2)
      (by rw [coexistencePtLower_fst]; exact (by linarith : 1 + x₂ ≠ 0)) (by linarith),
      coexistencePtLower_fst]
    change -1 / 10 < 1 + 1 / 2 + 1 / 2 / (1 + x₂) ^ 2 - 2
    have hdiv : (2 / 5 : ℝ) < (1 / 2 : ℝ) / (1 + x₂) ^ 2 := by
      rw [lt_div_iff₀ (by positivity : 0 < (1 + x₂) ^ 2)]; nlinarith
    linarith
  have hsub := monicQuadraticEval_sub_neg_one (planarCharPolyB W p) (planarCharPolyC W p)
  linarith

end ErrataCounterexamples

end Papers.arxiv_2407_01969
