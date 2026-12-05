module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Duc Anh, Tran Anh Tuan, Tran Ngoc Thang,
   Nguyen Thi Ngoc Anh, "A Novel Approach in Solving Stochastic Generalized Linear Regression
   via Nonconvex Programming", arXiv:2401.08488 (v1), https://arxiv.org/abs/2401.08488v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08488.EvaluationMetrics
public import Papers.arxiv_2401_08488.ConvexityPrelims
public import Papers.arxiv_2401_08488.ChanceConstrainedSLR
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Source Discrepancy Counterexamples and Joint Intended-Domain Non-Vacuity

This module formalizes concrete Lean 4 counterexamples for the five compiled-source statement
discrepancies in Vu Duc Anh, Tran Anh Tuan, Tran Ngoc Thang, and Nguyen Thi Ngoc Anh,
*A Novel Approach in Solving Stochastic Generalized Linear Regression via Nonconvex Programming*
(`arXiv:2401.08488v1`, `templateArxiv.tex`), together with an
end-to-end joint intended-domain non-vacuity witness on a non-degenerate two-group Gaussian
dataset, all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2401_08488.counterexample_prop_2_2`: counterexample showing that convexity of
  `v` and convexity plus monotonicity of the inner function `l` do not imply convexity of `v ∘ l`
  (monotonicity is required on the outer convex function `v`).
- `Papers.arxiv_2401_08488.counterexample_thm_2_1_converse`: counterexample showing that
  continuity and convexity of all lower level sets do not imply semistrict quasiconvexity under
  the non-strict endpoint definition.
- `Papers.arxiv_2401_08488.counterexample_def_2_4_nonneg_not_convex_and_not_psd`: indefinite
  symmetric $2 \times 2$ matrix whose quadratic form is nonnegative on a full-dimensional convex
  set $\Omega \subset \mathbb{R}^2$ yet neither convex on $\Omega$ nor positive semidefinite.
- `Papers.arxiv_2401_08488.counterexample_def_2_4_convex_on_proper_subspace_not_psd`: indefinite
  symmetric $2 \times 2$ matrix whose quadratic form is both convex and nonnegative on a proper
  linear subspace $\Omega \subset \mathbb{R}^2$ yet not positive semidefinite.
- `Papers.arxiv_2401_08488.counterexample_p1_not_implies_p2_at_zero_var`: degenerate zero-variance
  boundary witness (`wᵀ V_i w = 0`, `α_i = 0`, `β_i = 1 / 2`) feasible for $(P_1)$ but infeasible
  for $(P_2)$.
- `Papers.arxiv_2401_08488.augCovMatrix_not_posDef`: singularity witness showing that the
  augmented block covariance matrix `augCovMatrix 1 V` fails to be positive definite even when `V`
  is strictly positive definite.
- `Papers.arxiv_2401_08488.counterexample_lemma_3_1_feasibleSetP4_not_convex`: counterexample
  showing that the raw block-vector feasible region `feasibleSetP4` (which excludes `0` and is
  centrally symmetric) is not convex even for strictly positive-definite covariance matrices.
- `Papers.arxiv_2401_08488.exists_intended_domain_slr_witness`: joint intended-domain
  non-vacuity theorem constructing a concrete $d = 2, N = 2$ multi-group Gaussian model with
  strictly positive-definite covariances, distinct nonzero group means, soft binary labels in
  $(0, 1)$, positive tolerances $\alpha_i > 0$, confidence levels $\beta_i \in (0, 1)$, and a
  nonzero weight $w \neq 0$ simultaneously inhabiting $(P_1)$, $(P_2)$, $(P_3)$, $(P_4)$, and both
  cleared-denominator SOCP feasible sets, together with convexity of `feasibleSetSOCP_p4` and
  `objectiveP4 y`.

## Source correspondence

Anchored to `templateArxiv.tex` (`arXiv:2401.08488v1`):
- Proposition 2.2 (`\label{p2.3}`, line 233): `counterexample_prop_2_2`.
- Theorem 2.1 (`\label{tr1}`, line 195) and semistrict quasiconvexity (lines 178–181):
  `counterexample_thm_2_1_converse`.
- Definition 2.4 (`\label{df2.4}`, lines 212–215):
  `counterexample_def_2_4_nonneg_not_convex_and_not_psd`,
  `counterexample_def_2_4_convex_on_proper_subspace_not_psd`.
- Problems $(P_1)$ and $(P_2)$ (`\label{p1}`–`\label{p2}`, lines 289–325):
  `counterexample_p1_not_implies_p2_at_zero_var`.
- Problem $(P_4)$ (`\label{p4}`, line 388) and Lemma 3.1 (`\label{lm3.1}`, lines 419–450):
  `augCovMatrix_not_posDef`, `counterexample_lemma_3_1_feasibleSetP4_not_convex`.
- Joint intended-domain model across $(P_1)$–$(P_4)$ and cleared-denominator SOCP (Sections 3.1–3.2,
  lines 289–452): `exists_intended_domain_slr_witness`.

## Formalization Notes

Each theorem in this module directly witnesses a compiled-source discrepancy in
`arXiv:2401.08488v1`:
1. Composition monotonicity (`\label{p2.3}`, line 233): `v(u) = -u` and `l(x) = exp(x)` refute
   convexity of `v ∘ l` when monotonicity is placed on `l` instead of `v`.
2. Converse of sublevel convexity (`\label{tr1}`, line 195): `J(x) = min(0, x)` has convex lower
   level sets for all `α ∈ ℝ` but violates the segment condition at `w₁ = 1, w₂ = -1, λ = 1 / 2`.
3. Quadratic-form domain (`\label{df2.4}`, lines 212–215): `Q = diag(1, -1)` is nonnegative (and
   non-convex) on `{w ∈ ℝ² | w₀ ≥ 1, -1 ≤ w₁ ≤ 1}`, and both convex and nonnegative on
   `{w ∈ ℝ² | w₁ = 0}`, without being positive semidefinite.
4. Zero-variance boundary (`\label{p1}`–`\label{p2}`, lines 289–325): when `V = 0`, `α = 0`, and
   `β = 1 / 2`, `(w, ε) = (0, 0)` satisfies `ℙ(|0| ≤ 0) = 1 ≥ 1 / 2` in `(P₁)` but violates
   `ℙ(0 ≤ -0) = 1 ≤ 1 / 4` in `(P₂)`.
5. Augmented covariance singularity and `(P₄)` non-convexity (`\label{p4}`, line 388;
   `\label{lm3.1}`, lines 419–450): `augCovMatrix 1 1` annihilates `(0, 1)` and is not positive
   definite, and `feasibleSetP4` contains both `Z` and `-Z` for `Z = (1 / (2 Φ⁻¹(3 / 4)), 0)`
   while excluding their midpoint `0`.
-/

@[expose] public section

namespace Papers.arxiv_2401_08488

open MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace MatrixOrder Matrix

/-! ### Counterexample 1: Monotone-Convex Composition -/

/-- Counterexample showing that if `v : ℝ → ℝ` and `l : ℝ → ℝ` are globally convex and `l` is
monotone, the composition `v ∘ l` need not be convex (`v u = -u`, `l x = exp x`). -/
theorem counterexample_prop_2_2 :
    ∃ (v l : ℝ → ℝ), ConvexOn ℝ Set.univ v ∧ ConvexOn ℝ Set.univ l ∧
      Monotone l ∧ ¬ ConvexOn ℝ Set.univ (v ∘ l) := by
  refine ⟨fun u : ℝ ↦ -u, Real.exp, ?_, convexOn_exp, Real.exp_monotone, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  · intro hconv
    have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) = 1 := by norm_num
    have hexp2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, hmid] at h
    simp only [Real.exp_zero, hexp2, smul_eq_mul] at h
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    nlinarith

/-! ### Counterexample 2: Sublevel Convexity vs. Semistrict Quasiconvexity -/

/-- Counterexample showing that continuity and convexity of all lower level sets do not imply
`IsSemiStrictlyQuasiconvexOn` (`J x = min 0 x` at `w₁ = 1`, `w₂ = -1`, `lam = 1 / 2`). -/
theorem counterexample_thm_2_1_converse :
    ∃ J : ℝ → ℝ, Continuous J ∧ (∀ α : ℝ, Convex ℝ (lowerLevelSet Set.univ J α)) ∧
      ¬ IsSemiStrictlyQuasiconvexOn Set.univ J := by
  refine ⟨fun x : ℝ ↦ min (0 : ℝ) x, continuous_const.min continuous_id, ?_, ?_⟩
  · intro α x hx y hy a b ha hb hab
    rw [mem_lowerLevelSet_iff] at hx hy ⊢
    refine ⟨Set.mem_univ _, ?_⟩
    simp only [smul_eq_mul]
    rcases le_or_gt (0 : ℝ) α with hα | hα
    · exact (min_le_left 0 _).trans hα
    · have hx_le : x ≤ α := by
        rcases min_cases (0 : ℝ) x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hx.2]
      have hy_le : y ≤ α := by
        rcases min_cases (0 : ℝ) y with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hy.2]
      refine (min_le_right 0 _).trans ?_
      calc
        a * x + b * y ≤ a * α + b * α :=
          add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)
        _ = (a + b) * α := by ring
        _ = α := by rw [hab, one_mul]
  · intro hss
    rw [isSemiStrictlyQuasiconvexOn_def] at hss
    have hmid : (1 / 2 : ℝ) • (1 : ℝ) + ((1 : ℝ) - 1 / 2) • (-1 : ℝ) = 0 := by norm_num
    have hge :
        min (0 : ℝ) ((1 / 2 : ℝ) • (1 : ℝ) + ((1 : ℝ) - 1 / 2) • (-1 : ℝ)) ≥ min 0 1 := by
      rw [hmid]
      norm_num
    have hres := hss (Set.mem_univ (1 : ℝ)) (Set.mem_univ (-1 : ℝ)) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hge
    norm_num at hres

/-! ### Counterexample 3: Quadratic Forms on Proper Convex Subsets -/

private def indefDiag2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (1 : ℝ) else -1) else 0

private def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y)

private lemma vec2_ofLp_zero (x y : ℝ) : (vec2 x y).ofLp 0 = x := rfl

private lemma vec2_ofLp_one (x y : ℝ) : (vec2 x y).ofLp 1 = y := by
  simp [vec2]

private lemma isSymm_indefDiag2 : indefDiag2.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [indefDiag2]

private lemma quadFormVec_indefDiag2 (w : EuclideanSpace ℝ (Fin 2)) :
    quadFormVec indefDiag2 w = (w.ofLp 0) ^ 2 - (w.ofLp 1) ^ 2 := by
  rw [quadFormVec_apply, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, indefDiag2, Matrix.of_apply]
  norm_num
  ring

private lemma not_posSemidef_indefDiag2 : ¬ indefDiag2.PosSemidef := by
  intro hpsd
  have h := (posSemidef_iff_forall_quadFormVec_nonneg isSymm_indefDiag2).mp hpsd (vec2 0 1)
  rw [quadFormVec_indefDiag2, vec2_ofLp_zero, vec2_ofLp_one] at h
  norm_num at h

/-- Counterexample showing that a symmetric quadratic form `quadFormVec Q` can be nonnegative on a
nonempty full-dimensional convex set `Ω ⊂ ℝ²` while failing both convexity on `Ω` and positive
semidefiniteness of `Q`. -/
theorem counterexample_def_2_4_nonneg_not_convex_and_not_psd :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Q.IsSymm ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧
      (∀ w ∈ Ω, 0 ≤ quadFormVec Q w) ∧ ¬ ConvexOn ℝ Ω (quadFormVec Q) ∧ ¬ Q.PosSemidef := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {w | 1 ≤ w.ofLp 0 ∧ -1 ≤ w.ofLp 1 ∧ w.ofLp 1 ≤ 1}
  refine ⟨indefDiag2, Ω, isSymm_indefDiag2, ?_, ?_, ?_, ?_, not_posSemidef_indefDiag2⟩
  · intro u hu v hv a b ha hb hab
    rcases hu with ⟨hu0, hu1l, hu1u⟩
    rcases hv with ⟨hv0, hv1l, hv1u⟩
    simp only [Ω, Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · refine ⟨vec2 1 0, ?_⟩
    simp [Ω, vec2_ofLp_zero, vec2_ofLp_one]
  · intro w ⟨hw0, hw1l, hw1u⟩
    rw [quadFormVec_indefDiag2]
    nlinarith
  · intro hconv
    have hw1 : vec2 1 1 ∈ Ω := by simp [Ω, vec2_ofLp_zero, vec2_ofLp_one]
    have hw2 : vec2 1 (-1) ∈ Ω := by simp [Ω, vec2_ofLp_zero, vec2_ofLp_one]
    have h := hconv.2 hw1 hw2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid : (1 / 2 : ℝ) • vec2 1 1 + (1 / 2 : ℝ) • vec2 1 (-1) = vec2 1 0 := by
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      · simp [vec2_ofLp_zero]
        norm_num
      · simp [vec2_ofLp_one]
    rw [hmid, quadFormVec_indefDiag2, quadFormVec_indefDiag2, quadFormVec_indefDiag2,
      vec2_ofLp_zero, vec2_ofLp_one, vec2_ofLp_zero, vec2_ofLp_one,
      vec2_ofLp_zero, vec2_ofLp_one] at h
    norm_num at h

/-- Counterexample showing that a symmetric quadratic form `quadFormVec Q` can be both convex and
nonnegative on a nonempty proper linear subspace `Ω ⊂ ℝ²` while `Q` fails to be positive
semidefinite. -/
theorem counterexample_def_2_4_convex_on_proper_subspace_not_psd :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Q.IsSymm ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧
      ConvexOn ℝ Ω (quadFormVec Q) ∧ (∀ w ∈ Ω, 0 ≤ quadFormVec Q w) ∧ ¬ Q.PosSemidef := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {w | w.ofLp 1 = 0}
  have hΩ : Convex ℝ Ω := by
    intro u hu v hv a b _ _ _
    simp only [Ω, Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    rw [hu, hv]
    ring
  refine ⟨indefDiag2, Ω, isSymm_indefDiag2, hΩ, ⟨0, by simp [Ω]⟩, ?_, ?_,
    not_posSemidef_indefDiag2⟩
  · refine ⟨hΩ, fun u hu v hv a b ha hb hab ↦ ?_⟩
    simp only [Ω, Set.mem_ofPred_eq] at hu hv
    rw [quadFormVec_indefDiag2, quadFormVec_indefDiag2, quadFormVec_indefDiag2]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hu, hv, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero]
    have hsq : 0 ≤ a * b * (u.ofLp 0 - v.ofLp 0) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * (u.ofLp 0) ^ 2 + b * (v.ofLp 0) ^ 2 - (a * u.ofLp 0 + b * v.ofLp 0) ^ 2 =
        a * b * (u.ofLp 0 - v.ofLp 0) ^ 2 := by
      calc
        a * (u.ofLp 0) ^ 2 + b * (v.ofLp 0) ^ 2 - (a * u.ofLp 0 + b * v.ofLp 0) ^ 2
            = a * (a + b) * (u.ofLp 0) ^ 2 + b * (a + b) * (v.ofLp 0) ^ 2 -
                (a * u.ofLp 0 + b * v.ofLp 0) ^ 2 := by rw [hab, mul_one, mul_one]
        _ = a * b * (u.ofLp 0 - v.ofLp 0) ^ 2 := by ring
    linarith
  · intro w hw
    simp only [Ω, Set.mem_ofPred_eq] at hw
    rw [quadFormVec_indefDiag2, hw]
    norm_num
    exact sq_nonneg _

/-! ### Counterexample 4: Degenerate Variance Boundary Between $(P_1)$ and $(P_2)$ -/

/-- Counterexample showing that at the degenerate variance boundary `wᵀ V_i w = 0` with `α_i = 0`
and `β_i ∈ (0, 1)`, feasibility in `(P₁)` does not imply feasibility in `(P₂)`. -/
theorem counterexample_p1_not_implies_p2_at_zero_var :
    ∃ (V : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (m : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (xBar : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (α β : Fin 1 → ℝ)
      (w : EuclideanSpace ℝ (Fin 1))
      (ε : Fin 1 → ℝ),
      (∀ i, (V i).PosSemidef) ∧
      (∀ i, ProbabilityTheory.HasLaw (xBar i)
        (ProbabilityTheory.multivariateGaussian (m i) (V i))
        (MeasureTheory.Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))) ∧
      (∀ i, 0 ≤ α i) ∧
      (∀ i, β i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (w, ε) ∈ feasibleSetP1 (MeasureTheory.Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
        xBar α β ∧
      (w, ε) ∉ feasibleSetP2 (MeasureTheory.Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
        xBar α β := by
  let P₀ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1)) :=
    MeasureTheory.Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))
  let V : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let m : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let xBar : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let α : Fin 1 → ℝ := fun _ ↦ 0
  let β : Fin 1 → ℝ := fun _ ↦ 1 / 2
  refine ⟨V, m, xBar, α, β, 0, 0, fun _ ↦ Matrix.PosSemidef.zero, ?_,
    fun _ ↦ le_rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro i
    have hmg : ProbabilityTheory.multivariateGaussian (m i) (V i) = P₀ := by
      simp [V, m, P₀, ProbabilityTheory.multivariateGaussian, MeasureTheory.Measure.map_const]
    refine ⟨aemeasurable_const, ?_⟩
    rw [hmg, MeasureTheory.Measure.map_const, measure_univ, one_smul]
  · rw [mem_feasibleSetP1_iff]
    intro i
    have huniv : {ω : EuclideanSpace ℝ (Fin 1) | |inner ℝ (0 : EuclideanSpace ℝ (Fin 1))
        (xBar i ω) - (0 : Fin 1 → ℝ) i| ≤ α i} = Set.univ := by
      ext ω
      simp [xBar, α]
    refine ⟨?_, ?_⟩
    · rw [huniv, probReal_univ]
      norm_num [β]
    · simp [xBar]
  · intro hp2
    rw [mem_feasibleSetP2_iff] at hp2
    have h0 := (hp2 0).2.1
    have huniv : {ω : EuclideanSpace ℝ (Fin 1) | inner ℝ (0 : EuclideanSpace ℝ (Fin 1))
        (xBar 0 ω) - (0 : Fin 1 → ℝ) 0 ≤ -α 0} = Set.univ := by
      ext ω
      simp [xBar, α]
    rw [huniv, probReal_univ] at h0
    norm_num [β] at h0

/-! ### Counterexample 5: Singularity of `augCovMatrix` and Non-Convexity of `feasibleSetP4` -/

/-- Even when `V = (1 : Matrix (Fin 1) (Fin 1) ℝ)` is strictly positive definite, the augmented
block covariance matrix `augCovMatrix 1 V` is not positive definite because it annihilates
`(0, 1) ≠ 0`. -/
theorem augCovMatrix_not_posDef :
    ¬ (augCovMatrix 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
  intro hpd
  let Z : EuclideanSpace ℝ (Fin (1 + 1)) :=
    joinZ (0 : EuclideanSpace ℝ (Fin 1)) (fun _ : Fin 1 ↦ (1 : ℝ))
  have hZ_ne : Z ≠ 0 := by
    intro h0
    have hcomp := (joinZ_eq_zero_iff (0 : EuclideanSpace ℝ (Fin 1))
      (fun _ : Fin 1 ↦ (1 : ℝ))).mp h0
    exact one_ne_zero (congrFun hcomp.2 0)
  have hZ_ofLp : Z.ofLp ≠ 0 := by
    intro h0
    apply hZ_ne
    refine PiLp.ext fun k ↦ ?_
    exact congrFun h0 k
  have hquad : Z.ofLp ⬝ᵥ augCovMatrix 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ Z.ofLp = 0 := by
    rw [quadForm_augCovMatrix]
    simp [Z]
  have hpos := hpd.dotProduct_mulVec_pos hZ_ofLp
  rw [star_trivial] at hpos
  linarith

private lemma neg_mem_feasibleSetP4_of_mem {d N : ℕ}
    {V : Fin N → Matrix (Fin d) (Fin d) ℝ} {m : Fin N → EuclideanSpace ℝ (Fin d)}
    {α β : Fin N → ℝ} {Z : EuclideanSpace ℝ (Fin (d + N))}
    (hZ : Z ∈ feasibleSetP4 V m α β) :
    -Z ∈ feasibleSetP4 V m α β := by
  rw [mem_feasibleSetP4_iff] at hZ ⊢
  refine ⟨neg_ne_zero.mpr hZ.1, fun i ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hZ.2 i
  have hq : (-Z).ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ (-Z).ofLp =
      Z.ofLp ⬝ᵥ augCovMatrix N (V i) *ᵥ Z.ofLp := by
    simp [WithLp.ofLp_neg, Matrix.mulVec_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [constraintG1_def, hq, ← constraintG1_def]
  · rwa [constraintG2_def, hq, ← constraintG2_def]
  · rw [constraintG3_def, inner_neg_right, ← constraintG4_def]
    exact h4
  · rw [constraintG4_def, inner_neg_right, neg_neg, ← constraintG3_def]
    exact h3

/-- Counterexample showing that even with strictly positive-definite covariance matrices `V i = 1`,
positive tolerances `α i = 1`, and confidence levels `β i = 1 / 2`, the raw block-vector feasible
set `feasibleSetP4 V m α β` is not convex. -/
theorem counterexample_lemma_3_1_feasibleSetP4_not_convex :
    ∃ (V : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (m : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (α β : Fin 1 → ℝ),
      (∀ i, (V i).PosDef) ∧
      (∀ i, 0 < α i) ∧
      (∀ i, β i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ¬ Convex ℝ (feasibleSetP4 V m α β) := by
  let V : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let m : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let α : Fin 1 → ℝ := fun _ ↦ 1
  let β : Fin 1 → ℝ := fun _ ↦ 1 / 2
  refine ⟨V, m, α, β, fun _ ↦ Matrix.PosDef.one, fun _ ↦ zero_lt_one,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  intro hconv
  have hq_pos : 0 < stdNormalQuantile (3 / 4) :=
    stdNormalQuantile_pos_of_mem_Ioo ⟨by norm_num, by norm_num⟩
  let c : ℝ := 1 / (2 * stdNormalQuantile (3 / 4))
  have hc_pos : 0 < c := by positivity
  let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ c)
  have hw_ne : w ≠ 0 := by
    intro h0
    have h0' : w.ofLp 0 = 0 := by simp [h0]
    simp only [w] at h0'
    linarith
  have hw_quad : ∀ i : Fin 1, w.ofLp ⬝ᵥ V i *ᵥ w.ofLp = c ^ 2 := by
    intro i
    simp only [V, Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, w]
    ring
  have hw_pos : ∀ i : Fin 1, 0 < w.ofLp ⬝ᵥ V i *ᵥ w.ofLp := by
    intro i
    rw [hw_quad i]
    exact sq_pos_of_pos hc_pos
  have hsocp : (w, (0 : Fin 1 → ℝ)) ∈ feasibleSetSOCP V m α β := by
    rw [mem_feasibleSetSOCP_iff]
    intro i
    rw [hw_quad i, Real.sqrt_sq hc_pos.le]
    have hβ_eq : (β i + 1) / 2 = 3 / 4 := by norm_num [β]
    rw [hβ_eq]
    refine ⟨?_, ?_⟩
    · have hprod : stdNormalQuantile (3 / 4) * c = 1 / 2 := by
        dsimp only [c]
        field_simp [hq_pos.ne']
      rw [hprod]
      norm_num [α]
    · simp [m]
  have hp3 : (w, (0 : Fin 1 → ℝ)) ∈ feasibleSetP3 V m α β :=
    (mem_feasibleSetP3_iff_mem_feasibleSetSOCP_of_pos m α
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) hw_pos 0).mpr hsocp
  let Z : EuclideanSpace ℝ (Fin (1 + 1)) := joinZ w (0 : Fin 1 → ℝ)
  have hZ : Z ∈ feasibleSetP4 V m α β :=
    (joinZ_mem_feasibleSetP4_iff V m α β w 0).mpr ⟨Or.inl hw_ne, hp3⟩
  have hnegZ : -Z ∈ feasibleSetP4 V m α β := neg_mem_feasibleSetP4_of_mem hZ
  have h0_mem := hconv hZ hnegZ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • Z + (1 / 2 : ℝ) • (-Z) = 0 := by
    rw [← smul_add, add_neg_cancel, smul_zero]
  rw [hmid] at h0_mem
  exact ((mem_feasibleSetP4_iff V m α β 0).mp h0_mem).1 rfl

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

private lemma stdNormalQuantile_three_quarters_le_two :
    stdNormalQuantile (3 / 4) ≤ 2 := by
  rw [stdNormalQuantile_le_iff ⟨by norm_num, by norm_num⟩]
  let μ : MeasureTheory.Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hX : MemLp id 2 μ := ProbabilityTheory.IsGaussian.memLp_two_id
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hX (by norm_num : (0 : ℝ) < 2)
  have hmean : μ[id] = 0 := by simp [μ]
  have hvar : Var[id; μ] = 1 := by simp [μ]
  rw [hmean, hvar] at hcheb
  have hreal : μ.real {x : ℝ | 2 ≤ |x - 0|} ≤ 1 / 4 := by
    rw [measureReal_def]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 2)] at hto
    simp only [id_eq] at hto
    linarith
  have hsub : Set.Ioi (2 : ℝ) ⊆ {x : ℝ | 2 ≤ |x - 0|} := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    simp only [Set.mem_ofPred_eq, sub_zero]
    exact hx.le.trans (le_abs_self x)
  have hioi : μ.real (Set.Ioi (2 : ℝ)) ≤ 1 / 4 :=
    (measureReal_mono hsub).trans hreal
  have hcompl : μ.real (Set.Ioi (2 : ℝ)) = 1 - stdNormalCdf 2 := by
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
      ← ProbabilityTheory.cdf_eq_real, stdNormalCdf_def]
  linarith

/-- End-to-end joint intended-domain non-vacuity witness: constructs a non-degenerate $d = 2, N = 2$
two-group Gaussian dataset with strictly positive-definite covariance matrices `V i = 1`, distinct
nonzero group means `m 0 ≠ m 1`, soft labels `y i ∈ (0, 1)`, positive tolerances `α i > 0`,
confidence levels `β i ∈ (0, 1)`, and a nonzero weight `w ≠ 0` satisfying `0 < wᵀ V_i w` that
simultaneously inhabits `(P₁)`, `(P₂)`, `(P₃)`, `(P₄)`, and both cleared-denominator SOCP
feasible sets, together with convexity of `feasibleSetSOCP_p4` and `objectiveP4 y`. -/
theorem exists_intended_domain_slr_witness :
    ∃ (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)))
      (V : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (m : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (y α β : Fin 2 → ℝ)
      (xBar : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w : EuclideanSpace ℝ (Fin 2))
      (ε : Fin 2 → ℝ),
      MeasureTheory.IsProbabilityMeasure P ∧
      (∀ i, (V i).PosDef) ∧
      (∀ i, (V i).PosSemidef) ∧
      (∀ i, m i ≠ 0) ∧
      m 0 ≠ m 1 ∧
      (∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i, 0 < α i) ∧
      (∀ i, β i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i, ProbabilityTheory.HasLaw (xBar i)
        (ProbabilityTheory.multivariateGaussian (m i) (V i)) P) ∧
      w ≠ 0 ∧
      (∀ i, ε i = inner ℝ w (m i)) ∧
      (∀ i, 0 < w.ofLp ⬝ᵥ V i *ᵥ w.ofLp) ∧
      (w, ε) ∈ feasibleSetP1 P xBar α β ∧
      (w, ε) ∈ feasibleSetP2 P xBar α β ∧
      (w, ε) ∈ feasibleSetP3 V m α β ∧
      (w, ε) ∈ feasibleSetSOCP V m α β ∧
      joinZ w ε ∈ feasibleSetP4 V m α β ∧
      joinZ w ε ∈ feasibleSetSOCP_p4 V m α β ∧
      Convex ℝ (feasibleSetSOCP_p4 V m α β) ∧
      ConvexOn ℝ (feasibleSetSOCP_p4 V m α β) (objectiveP4 y) := by
  let P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)) :=
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
  have hP : MeasureTheory.IsProbabilityMeasure P := inferInstance
  let V : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let m : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then vec2 1 0 else vec2 0 1
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 3 / 4
  let α : Fin 2 → ℝ := fun _ ↦ 2
  let β : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let xBar : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i ω ↦ m i + ω
  let w : EuclideanSpace ℝ (Fin 2) := vec2 1 0
  let ε : Fin 2 → ℝ := fun i ↦ inner ℝ w (m i)
  have hV_pd : ∀ i, (V i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hV_psd : ∀ i, (V i).PosSemidef := fun _ ↦ Matrix.PosSemidef.one
  have hm_ne : ∀ i, m i ≠ 0 := by
    intro i h0
    fin_cases i
    · have h := congrFun (congrArg WithLp.ofLp h0) 0
      simp [m, vec2_ofLp_zero] at h
    · have h := congrFun (congrArg WithLp.ofLp h0) 1
      simp [m, vec2_ofLp_one] at h
  have hm01 : m 0 ≠ m 1 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [m, vec2_ofLp_zero] at h0
  have hy : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> exact ⟨by norm_num [y], by norm_num [y]⟩
  have hα_pos : ∀ i, 0 < α i := fun _ ↦ by norm_num [α]
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i ↦ (hα_pos i).le
  have hβ : ∀ i, β i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num [β], by norm_num [β]⟩
  have hX : ∀ i, ProbabilityTheory.HasLaw (xBar i)
      (ProbabilityTheory.multivariateGaussian (m i) (V i)) P := by
    intro i
    refine ⟨(measurable_const_add (m i)).aemeasurable, ?_⟩
    simp [P, xBar, V, ProbabilityTheory.multivariateGaussian]
  have hw_ne : w ≠ 0 := by
    intro h0
    have h := congrFun (congrArg WithLp.ofLp h0) 0
    simp [w, vec2_ofLp_zero] at h
  have hw_quad : ∀ i, w.ofLp ⬝ᵥ V i *ᵥ w.ofLp = 1 := by
    intro i
    rw [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
    simp [w, vec2_ofLp_zero, vec2_ofLp_one]
  have hw_pos : ∀ i, 0 < w.ofLp ⬝ᵥ V i *ᵥ w.ofLp := by
    intro i
    rw [hw_quad i]
    exact zero_lt_one
  have hSOCP : (w, ε) ∈ feasibleSetSOCP V m α β := by
    rw [mem_feasibleSetSOCP_iff]
    intro i
    rw [hw_quad i, Real.sqrt_one, mul_one]
    have hβ_eq : (β i + 1) / 2 = 3 / 4 := by norm_num [β]
    rw [hβ_eq]
    exact ⟨stdNormalQuantile_three_quarters_le_two, sub_self _⟩
  have hP1 : (w, ε) ∈ feasibleSetP1 P xBar α β :=
    (mem_feasibleSetP1_iff_mem_feasibleSetSOCP hX hV_psd hα_nonneg hβ w ε).mpr hSOCP
  have hP3 : (w, ε) ∈ feasibleSetP3 V m α β :=
    (mem_feasibleSetP3_iff_mem_feasibleSetSOCP_of_pos m α hβ hw_pos ε).mpr hSOCP
  have hP2 : (w, ε) ∈ feasibleSetP2 P xBar α β :=
    (mem_feasibleSetP1_iff_mem_feasibleSetP2_of_pos hX hV_psd hα_nonneg hβ hw_pos ε).mp hP1
  have hP4 : joinZ w ε ∈ feasibleSetP4 V m α β :=
    (joinZ_mem_feasibleSetP4_iff V m α β w ε).mpr ⟨Or.inl hw_ne, hP3⟩
  have hSOCP_p4 : joinZ w ε ∈ feasibleSetSOCP_p4 V m α β :=
    (joinZ_mem_feasibleSetSOCP_p4_iff V m α β w ε).mpr hSOCP
  refine ⟨P, V, m, y, α, β, xBar, w, ε, hP, hV_pd, hV_psd, hm_ne, hm01, hy, hα_pos, hβ,
    hX, hw_ne, fun _ ↦ rfl, hw_pos, hP1, hP2, hP3, hSOCP, hP4, hSOCP_p4,
    convex_feasibleSetSOCP_p4 hV_psd m α hβ,
    convexOn_feasibleSetSOCP_p4_objectiveP4 hV_psd m α hβ y⟩

end Papers.arxiv_2401_08488
