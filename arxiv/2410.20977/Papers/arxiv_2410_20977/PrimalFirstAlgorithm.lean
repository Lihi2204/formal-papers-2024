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

public import Papers.arxiv_2410_20977.LagrangianSharpness

import PaperLib.Analysis.Variational.MoreauDecomposition
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Section 5: Primal-Dual Algorithm with Primal Update First

Formalization of Section 5 (`sec: primal dual xy`) of Bednarczuk, Tran, and Syga, *Primal-dual
algorithm for weakly convex functions under sharpness conditions* (`arXiv:2410.20977`).

## Main declarations

* `Papers.arxiv_2410_20977.primalFirstStep`, `Papers.arxiv_2410_20977.primalFirstIterates`,
  `Papers.arxiv_2410_20977.primalFirstRelax`: repaired primal-first step, iterates, and
  extrapolation; `primalFirstLiteralStep` and `primalFirstLiteralIterates` keep the `τ` form.
* `Papers.arxiv_2410_20977.primalFirst_primal_strongSubdifferential` and
  `Papers.arxiv_2410_20977.primalFirst_dual_subdifferential`: step optimality inclusions.
* `Papers.arxiv_2410_20977.primalFirst_lagrangian_bound`: one-step Lagrangian estimate.
* `Papers.arxiv_2410_20977.primalFirstCoeff`, `Papers.arxiv_2410_20977.primalFirstRadius`,
  `Papers.arxiv_2410_20977.primalFirst_ball_invariance`,
  `Papers.arxiv_2410_20977.primalFirst_infDist_antitone_of_le`,
  `Papers.arxiv_2410_20977.primalFirst_infDist_sq_le_pow`,
  `Papers.arxiv_2410_20977.primalFirst_tendsto_infDist_zero`,
  `Papers.arxiv_2410_20977.primalFirst_tendsto_saddlePointSet`: local contraction & convergence.

## Source correspondence

* Algorithm 2 (`\label{alg: prima-dual no with primal update 1st}`, `main.tex:1156-1168`):
  `primalFirstStep`, `primalFirstIterates`, `primalFirstRelax`, `primalFirstLiteralStep`.
* Proposition 4 (`\label{prop: pd-xy Lagrange estimation}`, `main.tex:1173-1212`):
  `primalFirst_lagrangian_bound`.
* Proposition 5 (`\label{prop: pd-xy contraction bhvr}`, `main.tex:1217-1236`):
  `primalFirstCoeff`, `primalFirstRadius`, `primalFirst_ball_invariance`,
  `primalFirst_infDist_sq_antitone_of_le`, `primalFirst_infDist_antitone_of_le`,
  `primalFirst_infDist_sq_le_pow`, `primalFirst_tendsto_infDist_zero`.
* Theorem 3 (`\label{theo: pd-xy seq convergence}`, `main.tex:1239-1248`):
  `primalFirst_tendsto_saddlePointSet`.

## Formalization Notes

* Algorithm 2 (`main.tex:1161`) writes `\tau L^* y_n` instead of `\sigma L^* y_n` in the primal
  proximal step; `primalFirstStep` uses `σ`, while `primalFirstLiteralStep` and
  `primalFirstLiteralIterates` export the literal `τ` step for `Errata.lean`.
* Proposition 5 (`main.tex:1226-1230`) omits `dist((x_n, y_n), S) ≤ R_1` from monotonicity
  (`main.tex:977`, `1034-1043`); without it, `f x = max (3 * |x| - x ^ 2) |x|`, `g⋆ y = |y|`,
  `L = 0`, `σ = τ = 2 / 5`, `x₀ = 17 / 10`, `y₀ = 0` yields `R₁ = 1` and `dist(z₁, S) = 2 > 1.7`.
  We require `Metric.infDist (z n) S ≤ R₁` and `0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ)`
  (`main.tex:1046`).
-/

@[expose] public section

namespace Papers.arxiv_2410_20977

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Primal-first primal-dual step, iterates, and relaxation -/

section AlgorithmDefs

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (σ τ : ℝ≥0) (θ : ℝ)

/-- One step of the repaired primal-first primal-dual update. -/
def primalFirstStep (p : X × Y) : X × Y :=
  let x₁ := TauCeti.proximalMap f σ (p.1 - (σ : ℝ) • ContinuousLinearMap.adjoint L p.2)
  (x₁, TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) g) τ
    (p.2 + (τ : ℝ) • L (x₁ + θ • (x₁ - p.1))))

/-- Definitional formula for `primalFirstStep`. -/
theorem primalFirstStep_def : primalFirstStep f g L σ τ θ = fun p ↦
    let x₁ := TauCeti.proximalMap f σ (p.1 - (σ : ℝ) • ContinuousLinearMap.adjoint L p.2)
    (x₁, TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) g) τ
      (p.2 + (τ : ℝ) • L (x₁ + θ • (x₁ - p.1)))) := rfl

/-- First coordinate of `primalFirstStep`. -/
@[simp, grind =] theorem primalFirstStep_fst (p : X × Y) : (primalFirstStep f g L σ τ θ p).1 =
    TauCeti.proximalMap f σ (p.1 - (σ : ℝ) • ContinuousLinearMap.adjoint L p.2) := rfl

/-- Second coordinate of `primalFirstStep`. -/
@[simp, grind =] theorem primalFirstStep_snd (p : X × Y) : (primalFirstStep f g L σ τ θ p).2 =
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) g) τ (p.2 + (τ : ℝ) •
      L ((primalFirstStep f g L σ τ θ p).1 + θ • ((primalFirstStep f g L σ τ θ p).1 - p.1))) :=
  rfl

/-- Literal primal-first step using `τ` instead of `σ` in the primal proximal argument. -/
def primalFirstLiteralStep (p : X × Y) : X × Y :=
  let x₁ := TauCeti.proximalMap f σ (p.1 - (τ : ℝ) • ContinuousLinearMap.adjoint L p.2)
  (x₁, TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) g) τ
    (p.2 + (τ : ℝ) • L (x₁ + θ • (x₁ - p.1))))

/-- Definitional formula for `primalFirstLiteralStep`. -/
theorem primalFirstLiteralStep_def : primalFirstLiteralStep f g L σ τ θ = fun p ↦
    let x₁ := TauCeti.proximalMap f σ (p.1 - (τ : ℝ) • ContinuousLinearMap.adjoint L p.2)
    (x₁, TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) g) τ
      (p.2 + (τ : ℝ) • L (x₁ + θ • (x₁ - p.1)))) := rfl

section Iterates
variable (x₀ : X) (y₀ : Y)

/-- Sequence of iterates `(x_n, y_n)` in `WithLp 2 (X × Y)` generated by `primalFirstStep`. -/
def primalFirstIterates (n : ℕ) : WithLp 2 (X × Y) :=
  WithLp.toLp 2 ((primalFirstStep f g L σ τ θ)^[n] (x₀, y₀))

/-- Definitional formula for `primalFirstIterates`. -/
theorem primalFirstIterates_def : primalFirstIterates f g L σ τ θ x₀ y₀ =
    fun n ↦ WithLp.toLp 2 ((primalFirstStep f g L σ τ θ)^[n] (x₀, y₀)) := rfl

/-- Initial iterate of `primalFirstIterates`. -/
@[simp, grind =] theorem primalFirstIterates_zero :
    primalFirstIterates f g L σ τ θ x₀ y₀ 0 = WithLp.toLp 2 (x₀, y₀) := rfl

/-- Step recurrence for `primalFirstIterates`. -/
@[simp, grind =] theorem primalFirstIterates_succ (n : ℕ) :
    primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1) = WithLp.toLp 2
      (primalFirstStep f g L σ τ θ (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp) := by
  simp only [primalFirstIterates, Function.iterate_succ_apply', WithLp.ofLp_toLp]

/-- Sequence of iterates in `WithLp 2 (X × Y)` generated by `primalFirstLiteralStep`. -/
def primalFirstLiteralIterates (n : ℕ) : WithLp 2 (X × Y) :=
  WithLp.toLp 2 ((primalFirstLiteralStep f g L σ τ θ)^[n] (x₀, y₀))

/-- Definitional formula for `primalFirstLiteralIterates`. -/
theorem primalFirstLiteralIterates_def : primalFirstLiteralIterates f g L σ τ θ x₀ y₀ =
    fun n ↦ WithLp.toLp 2 ((primalFirstLiteralStep f g L σ τ θ)^[n] (x₀, y₀)) := rfl

/-- Initial iterate of `primalFirstLiteralIterates`. -/
@[simp, grind =] theorem primalFirstLiteralIterates_zero :
    primalFirstLiteralIterates f g L σ τ θ x₀ y₀ 0 = WithLp.toLp 2 (x₀, y₀) := rfl

/-- Step recurrence for `primalFirstLiteralIterates`. -/
@[simp, grind =] theorem primalFirstLiteralIterates_succ (n : ℕ) :
    primalFirstLiteralIterates f g L σ τ θ x₀ y₀ (n + 1) = WithLp.toLp 2
      (primalFirstLiteralStep f g L σ τ θ
        (primalFirstLiteralIterates f g L σ τ θ x₀ y₀ n).ofLp) := by
  simp only [primalFirstLiteralIterates, Function.iterate_succ_apply', WithLp.ofLp_toLp]

/-- Primal relaxation sequence `xbar₀ = x₀`, `xbar_{n+1} = x_{n+1} + θ • (x_{n+1} - x_n)`. -/
def primalFirstRelax : ℕ → X
  | 0 => x₀
  | n + 1 => let z := primalFirstIterates f g L σ τ θ x₀ y₀
    (z (n + 1)).ofLp.1 + θ • ((z (n + 1)).ofLp.1 - (z n).ofLp.1)

/-- Definitional formula for `primalFirstRelax`. -/
theorem primalFirstRelax_def : primalFirstRelax f g L σ τ θ x₀ y₀ = fun n ↦ match n with
    | 0 => x₀
    | k + 1 => let z := primalFirstIterates f g L σ τ θ x₀ y₀
      (z (k + 1)).ofLp.1 + θ • ((z (k + 1)).ofLp.1 - (z k).ofLp.1) := rfl

/-- Initial value of `primalFirstRelax`. -/
@[simp, grind =] theorem primalFirstRelax_zero : primalFirstRelax f g L σ τ θ x₀ y₀ 0 = x₀ := rfl

/-- Successor formula for `primalFirstRelax`. -/
@[simp, grind =] theorem primalFirstRelax_succ (n : ℕ) :
    primalFirstRelax f g L σ τ θ x₀ y₀ (n + 1) =
      (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1 +
        θ • ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1 -
          (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.1) := rfl

/-- Primal coordinate update equation for `primalFirstIterates`. -/
theorem primalFirstIterates_fst_succ (n : ℕ) :
    (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1 = TauCeti.proximalMap f σ
      ((primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.1 - (σ : ℝ) •
        ContinuousLinearMap.adjoint L (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2) := by
  simp

/-- Dual coordinate update equation for `primalFirstIterates`. -/
theorem primalFirstIterates_snd_succ (n : ℕ) :
    (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.2 =
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) g) τ
        ((primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2 +
          (τ : ℝ) • L (primalFirstRelax f g L σ τ θ x₀ y₀ (n + 1))) := by
  simp [primalFirstRelax_succ]

end Iterates
end AlgorithmDefs

/-! ### Step optimality inclusions and one-step Lagrangian estimate -/

section LagrangianEstimate

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Primal step optimality inclusion for `ρ`-weakly convex `f` under `0 < σ` and `σ * ρ < 1`. -/
theorem primalFirst_primal_strongSubdifferential
    {ρ : ℝ} {f : X → EReal} (g : Y → EReal) (L : X →L[ℝ] Y)
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_wc : IsRhoWeaklyConvex ρ f) {σ : ℝ≥0} (τ : ℝ≥0) (hσ : 0 < σ)
    (hσρ : (σ : ℝ) * ρ < 1) (θ : ℝ) (x₀ : X) (y₀ : Y) (n : ℕ) :
    ((σ : ℝ)⁻¹ • ((primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.1 -
        (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1) -
        ContinuousLinearMap.adjoint L (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2) ∈
      TauCeti.strongSubdifferential (-ρ) f
        (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1 := by
  set z := primalFirstIterates f g L σ τ θ x₀ y₀
  set p := (z n).ofLp.1 - (σ : ℝ) • ContinuousLinearMap.adjoint L (z n).ofLp.2
  have hmem := smul_sub_proximalMap_mem_strongSubdifferential hf_prop hf_lsc hf_wc hσ hσρ p
  rw [← primalFirstIterates_fst_succ f g L σ τ θ x₀ y₀ n] at hmem
  simpa only [z, p, sub_right_comm, smul_sub,
    inv_smul_smul₀ (NNReal.coe_pos.mpr hσ).ne'] using hmem

/-- Dual step optimality inclusion for proper lower semicontinuous convex `g` and `0 < τ`. -/
theorem primalFirst_dual_subdifferential
    (f : X → EReal) {g : Y → EReal} (L : X →L[ℝ] Y)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (σ : ℝ≥0) {τ : ℝ≥0} (hτ : 0 < τ)
    (θ : ℝ) (x₀ : X) (y₀ : Y) (n : ℕ) :
    ((τ : ℝ)⁻¹ • ((primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2 -
        (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.2) +
        L (primalFirstRelax f g L σ τ θ x₀ y₀ (n + 1))) ∈
      TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g)
        (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.2 := by
  set z := primalFirstIterates f g L σ τ θ x₀ y₀
  set xbar := primalFirstRelax f g L σ τ θ x₀ y₀ (n + 1)
  set q := (z n).ofLp.2 + (τ : ℝ) • L xbar
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential
    (TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Y) g)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g) hτ q
  rw [← primalFirstIterates_snd_succ f g L σ τ θ x₀ y₀ n] at hmem
  simpa only [z, xbar, q, add_sub_right_comm, smul_add,
    inv_smul_smul₀ (NNReal.coe_pos.mpr hτ).ne'] using hmem

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma neg_inner_map_ge (L : X →L[ℝ] Y) {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ)
    (u : X) (v : Y) :
    -(Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ *
      (‖u‖ ^ 2 / (2 * (σ : ℝ)) + ‖v‖ ^ 2 / (2 * (τ : ℝ)))) ≤ -⟪L u, v⟫_ℝ := by
  have hs := NNReal.coe_pos.mpr hσ; have ht := NNReal.coe_pos.mpr hτ
  have hs0 := hs.ne'; have ht0 := ht.ne'
  have hmul : 2 * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * (‖u‖ * ‖v‖) ≤
      ‖u‖ ^ 2 * (τ : ℝ) + ‖v‖ ^ 2 * (σ : ℝ) := by
    have hsq := sq_nonneg (‖u‖ * Real.sqrt (τ : ℝ) - ‖v‖ * Real.sqrt (σ : ℝ))
    rw [Real.sqrt_mul hs.le]; nlinarith [Real.sq_sqrt hs.le, Real.sq_sqrt ht.le]
  have hsqst := Real.mul_self_sqrt (by positivity : 0 ≤ (σ : ℝ) * (τ : ℝ))
  have hcs := (real_inner_le_norm (L u) v).trans
    ((mul_le_mul_of_nonneg_right (L.le_opNorm u) (norm_nonneg v)).trans_eq (mul_assoc _ _ _))
  have h_eq : ‖L‖ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) *
      (2 * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * (‖u‖ * ‖v‖)) =
      (2 * (σ : ℝ) * (τ : ℝ)) * (‖L‖ * (‖u‖ * ‖v‖)) := by
    linear_combination 2 * ‖L‖ * (‖u‖ * ‖v‖) * hsqst
  refine neg_le_neg (le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * (σ : ℝ) * (τ : ℝ)))
  calc (2 * (σ : ℝ) * (τ : ℝ)) * ⟪L u, v⟫_ℝ
      ≤ ‖L‖ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) *
          (2 * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * (‖u‖ * ‖v‖)) :=
        (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq h_eq.symm
    _ ≤ ‖L‖ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * (‖u‖ ^ 2 * (τ : ℝ) + ‖v‖ ^ 2 * (σ : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul (mul_nonneg (norm_nonneg L) (Real.sqrt_nonneg _))
    _ = _ := by field_simp

private lemma inv_mul_inner_sub_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℝ} (hs : s ≠ 0) (a b c : E) :
    s⁻¹ * ⟪a - b, c - b⟫_ℝ = (‖a - b‖ ^ 2 + ‖c - b‖ ^ 2 - ‖c - a‖ ^ 2) / (2 * s) := by
  have h2 : 2 * ⟪a - b, c - b⟫_ℝ = ‖a - b‖ ^ 2 + ‖c - b‖ ^ 2 - ‖c - a‖ ^ 2 := by
    rw [show c - a = (c - b) - (a - b) by abel, norm_sub_sq_real (c - b) (a - b),
      real_inner_comm (c - b) (a - b)]; ring
  rw [← h2]; field_simp

/-- One-step Lagrangian lower bound for the primal-first primal-dual algorithm: for all
`(x, y) : X × Y`, `lagrangian f g L x y_{n+1} - lagrangian f g L x_{n+1} y` dominates the
six-term quadratic combination in `x, y, x_n, y_n, x_{n+1}, y_{n+1}`. -/
theorem primalFirst_lagrangian_bound
    {ρ : ℝ} {f : X → EReal} {g : Y → EReal} (L : X →L[ℝ] Y)
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_wc : IsRhoWeaklyConvex ρ f) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) (hσρ : (σ : ℝ) * ρ < 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (x₀ : X) (y₀ : Y) (n : ℕ) (x : X) (y : Y) :
    let z := primalFirstIterates f g L σ τ θ x₀ y₀
    let xₙ := (z n).ofLp.1; let yₙ := (z n).ofLp.2
    let xₙ₁ := (z (n + 1)).ofLp.1; let yₙ₁ := (z (n + 1)).ofLp.2
    (((1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)) * ‖y - yₙ₁‖ ^ 2 -
        1 / (2 * (τ : ℝ)) * ‖y - yₙ‖ ^ 2 +
        (1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)) * ‖yₙ - yₙ₁‖ ^ 2 +
        (1 - (σ : ℝ) * ρ - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) *
          ‖x - xₙ₁‖ ^ 2 -
        1 / (2 * (σ : ℝ)) * ‖x - xₙ‖ ^ 2 +
        (1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) * ‖xₙ - xₙ₁‖ ^ 2 : ℝ) :
        EReal) ≤
      lagrangian f g L x yₙ₁ - lagrangian f g L xₙ₁ y := by
  intro z xₙ yₙ xₙ₁ yₙ₁
  have hpf := primalFirst_primal_strongSubdifferential g L hf_prop hf_lsc hf_wc τ hσ hσρ θ x₀ y₀ n
  have hdg := primalFirst_dual_subdifferential f L hg_prop hg_conv hg_lsc σ hτ θ x₀ y₀ n
  have hfxn1_top := TauCeti.ne_top_of_mem_strongSubdifferential hpf
  have hgsyn1_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hdg
  rcases eq_or_ne (f x) ⊤ with hxt | hxt
  · rw [lagrangian_of_eq_top g L hxt yₙ₁]
    have hnt := lagrangian_ne_top_of_ne_top hg_prop L hfxn1_top y
    rcases eq_or_ne (lagrangian f g L xₙ₁ y) ⊥ with hsb | hsb
    · rw [hsb, EReal.top_sub_bot]; exact le_top
    · rw [← EReal.coe_toReal hnt hsb, EReal.top_sub_coe]; exact le_top
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y) ⊤ with hyt | hyt
  · rw [lagrangian_of_ne_top g L hfxn1_top y, show f xₙ₁ + (⟪L xₙ₁, y⟫_ℝ : EReal) -
      TauCeti.fenchelConjugate (innerₗ Y) g y = ⊥ by rw [hyt, EReal.sub_top],
      ← EReal.coe_toReal (lagrangian_ne_top_of_ne_top hg_prop L hxt yₙ₁)
        (lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L x hgsyn1_top), EReal.coe_sub_bot]
    exact le_top
  have hgs_bot : ∀ w : Y, TauCeti.fenchelConjugate (innerₗ Y) g w ≠ ⊥ := fun w ↦ by
    obtain ⟨w₀, hw₀⟩ := hg_prop.exists_ne_top
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hw₀ w
  have hf_ineq := inner_sub_le_toReal_sub_of_mem_strongSubdifferential hpf hxt
  have hg_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hdg hyt
  rw [innerₗ_apply_apply, real_inner_comm] at hg_ineq
  rw [inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left] at hf_ineq
  rw [inner_add_left, real_inner_smul_left, primalFirstRelax_succ, map_add, map_smul,
    inner_add_left, real_inner_smul_left] at hg_ineq
  dsimp only [z, xₙ, yₙ, xₙ₁, yₙ₁] at hf_ineq hg_ineq ⊢
  have hL_split : -⟪yₙ, L (x - xₙ₁)⟫_ℝ + (⟪L xₙ₁, y - yₙ₁⟫_ℝ + θ * ⟪L (xₙ₁ - xₙ), y - yₙ₁⟫_ℝ) +
        ⟪L x, yₙ₁⟫_ℝ - ⟪L xₙ₁, y⟫_ℝ =
      -⟪L (x - xₙ₁), yₙ - yₙ₁⟫_ℝ - θ * ⟪L (xₙ - xₙ₁), y - yₙ₁⟫_ℝ := by
    rw [real_inner_comm (L (x - xₙ₁)) yₙ]; simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  have h_abs1 := neg_inner_map_ge L hσ hτ (x - xₙ₁) (yₙ - yₙ₁)
  have h_mul2 := mul_le_mul_of_nonneg_left (neg_inner_map_ge L hσ hτ (xₙ - xₙ₁) (y - yₙ₁)) hθ
  have hinv_x := inv_mul_inner_sub_sub_eq (NNReal.coe_pos.mpr hσ).ne' xₙ xₙ₁ x
  have hinv_y := inv_mul_inner_sub_sub_eq (NNReal.coe_pos.mpr hτ).ne' yₙ yₙ₁ y
  rw [lagrangian_of_ne_top g L hxt yₙ₁, lagrangian_of_ne_top g L hfxn1_top y,
    ← EReal.coe_toReal hxt (hf_prop.ne_bot x),
    ← EReal.coe_toReal hfxn1_top (TauCeti.ne_bot_of_mem_strongSubdifferential hpf),
    ← EReal.coe_toReal hgsyn1_top (TauCeti.ne_bot_of_mem_subdifferential (innerₗ Y) hdg),
    ← EReal.coe_toReal hyt (hgs_bot y), ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add,
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hgoal : (‖yₙ - yₙ₁‖ ^ 2 + ‖y - yₙ₁‖ ^ 2 - ‖y - yₙ‖ ^ 2) / (2 * (τ : ℝ)) +
        (‖xₙ - xₙ₁‖ ^ 2 + ‖x - xₙ₁‖ ^ 2 - ‖x - xₙ‖ ^ 2) / (2 * (σ : ℝ)) -
        ρ / 2 * ‖x - xₙ₁‖ ^ 2 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ *
          (‖x - xₙ₁‖ ^ 2 / (2 * (σ : ℝ)) + ‖yₙ - yₙ₁‖ ^ 2 / (2 * (τ : ℝ))) -
        θ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ *
          (‖xₙ - xₙ₁‖ ^ 2 / (2 * (σ : ℝ)) + ‖y - yₙ₁‖ ^ 2 / (2 * (τ : ℝ)))) ≤
      (f x).toReal + ⟪L x, yₙ₁⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ Y) g yₙ₁).toReal -
        ((f xₙ₁).toReal + ⟪L xₙ₁, y⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ Y) g y).toReal) := by
    rw [← hinv_x, ← hinv_y]
    dsimp only [z, xₙ, yₙ, xₙ₁, yₙ₁] at hL_split h_abs1 h_mul2 ⊢; linarith
  exact le_of_eq_of_le (by field_simp; ring) hgoal

end LagrangianEstimate

/-! ### Step-size coefficients and abstract quadratic-recurrence helpers -/

section Coeffs

/-- Contraction quadratic coefficient `A₁` for the primal-first algorithm. -/
def primalFirstCoeff (σ τ : ℝ≥0) (ρ θ normL : ℝ) : ℝ :=
  min ((1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / (2 * (τ : ℝ)))
    ((1 - (σ : ℝ) * ρ - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / (2 * (σ : ℝ)))

/-- Definitional formula for `primalFirstCoeff`. -/
theorem primalFirstCoeff_def (σ τ : ℝ≥0) (ρ θ normL : ℝ) : primalFirstCoeff σ τ ρ θ normL =
    min ((1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / (2 * (σ : ℝ))) := rfl

/-- Applied formula for `primalFirstCoeff`. -/
@[simp, grind =] theorem primalFirstCoeff_apply (σ τ : ℝ≥0) (ρ θ normL : ℝ) :
    primalFirstCoeff σ τ ρ θ normL =
      min ((1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / (2 * (τ : ℝ)))
        ((1 - (σ : ℝ) * ρ - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / (2 * (σ : ℝ))) := rfl

/-- Local convergence ball radius `R₁ = μ / (max (1 / (2 σ)) (1 / (2 τ)) - A₁)`. -/
def primalFirstRadius (σ τ : ℝ≥0) (ρ θ μ normL : ℝ) : ℝ :=
  μ / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - primalFirstCoeff σ τ ρ θ normL)

/-- Definitional formula for `primalFirstRadius`. -/
theorem primalFirstRadius_def (σ τ : ℝ≥0) (ρ θ μ normL : ℝ) : primalFirstRadius σ τ ρ θ μ normL =
    μ / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - primalFirstCoeff σ τ ρ θ normL) := rfl

/-- Applied formula for `primalFirstRadius`. -/
@[simp, grind =] theorem primalFirstRadius_apply (σ τ : ℝ≥0) (ρ θ μ normL : ℝ) :
    primalFirstRadius σ τ ρ θ μ normL =
      μ / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - primalFirstCoeff σ τ ρ θ normL) := rfl

section CoeffPos

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) {ρ : ℝ} (hρ : 0 ≤ ρ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
  (L : X →L[ℝ] Y)

include hσ hτ hρ hθ

/-- Positivity of `primalFirstCoeff` under `0 < σ, 0 < τ, 0 ≤ ρ, θ ∈ [0, 1]`, and
`σ * ρ + √(σ * τ) * ‖L‖ < 1`. -/
theorem primalFirstCoeff_pos (hstep : (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1) :
    0 < primalFirstCoeff σ τ ρ θ ‖L‖ := by
  have hs := NNReal.coe_pos.mpr hσ; have ht := NNReal.coe_pos.mpr hτ
  have hθ_prod : θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 := by
    have h1 := mul_le_mul_of_nonneg_right hθ.2
      (mul_nonneg (Real.sqrt_nonneg ((σ : ℝ) * (τ : ℝ))) (norm_nonneg L))
    nlinarith [mul_nonneg hs.le hρ]
  rw [primalFirstCoeff_apply, lt_min_iff]
  exact ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith)⟩

private lemma primalFirst_stepC_pos
    (hstep : (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1) :
    0 < min ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ))) := by
  have hs := NNReal.coe_pos.mpr hσ; have ht := NNReal.coe_pos.mpr hτ
  have h1 : Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 := by linarith [mul_nonneg hs.le hρ]
  have hm := mul_le_mul_of_nonneg_right hθ.2
    (mul_nonneg (Real.sqrt_nonneg ((σ : ℝ) * (τ : ℝ))) (norm_nonneg L))
  exact lt_min (div_pos (by linarith) (by positivity)) (div_pos (by linarith) (by positivity))

/-- Strict gap `A₁ < max (1 / (2 σ)) (1 / (2 τ))` under `0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ)`. -/
theorem primalFirstCoeff_lt_max (hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ)) :
    primalFirstCoeff σ τ ρ θ ‖L‖ < max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) := by
  have hs := NNReal.coe_pos.mpr hσ; have ht := NNReal.coe_pos.mpr hτ
  have hprod_nn := mul_nonneg (Real.sqrt_nonneg ((σ : ℝ) * (τ : ℝ))) (norm_nonneg L)
  have hθ_nn : 0 ≤ θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ := by
    rw [mul_assoc]; exact mul_nonneg hθ.1 hprod_nn
  rw [primalFirstCoeff_apply]
  rcases hnondeg with hρ_pos | hL_ne | hστ
  · exact (min_le_right _ _).trans_lt ((div_lt_div_of_pos_right
      (by linarith [mul_pos hs hρ_pos]) (by positivity)).trans_le (le_max_left _ _))
  · have hprod_pos := mul_pos (Real.sqrt_pos.mpr (mul_pos hs ht)) (norm_pos_iff.mpr hL_ne)
    exact (min_le_right _ _).trans_lt ((div_lt_div_of_pos_right
      (by linarith [mul_nonneg hs.le hρ]) (by positivity)).trans_le (le_max_left _ _))
  · have hne : 1 / (2 * (σ : ℝ)) ≠ 1 / (2 * (τ : ℝ)) := fun h ↦
      hστ (by field_simp at h; linarith)
    have h1 := div_le_div_of_nonneg_right (sub_le_self 1 hθ_nn) (by positivity : 0 ≤ 2 * (τ : ℝ))
    have h2 := div_le_div_of_nonneg_right
      ((sub_le_self _ hprod_nn).trans (sub_le_self 1 (mul_nonneg hs.le hρ)))
      (by positivity : 0 ≤ 2 * (σ : ℝ))
    refine (min_le_min h1 h2).trans_lt ?_
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_right h.le, max_eq_right h.le]; exact h
    · rw [min_eq_left h.le, max_eq_left h.le]; exact h

/-- Positivity of `primalFirstRadius` when `0 < μ` and the non-degeneracy guard holds. -/
theorem primalFirstRadius_pos {μ : ℝ} (hμ : 0 < μ)
    (hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ)) :
    0 < primalFirstRadius σ τ ρ θ μ ‖L‖ :=
  div_pos hμ (sub_pos.mpr (primalFirstCoeff_lt_max hσ hτ hρ hθ L hnondeg))

end CoeffPos

private lemma quad_rec_ball {A μ M : ℝ} (hA : 0 < A) (hμ : 0 < μ) (hAM : A < M)
    {d : ℕ → ℝ} (hd_nn : ∀ k, 0 ≤ d k)
    (hrec : ∀ k, A * d (k + 1) ^ 2 + μ * d (k + 1) ≤ M * d k ^ 2)
    {n : ℕ} (hn : d n ≤ μ / (M - A)) : d (n + 1) ≤ μ / (M - A) := by
  set R := μ / (M - A); have hR_pos := div_pos hμ (sub_pos.mpr hAM)
  by_contra hlt; rw [not_le] at hlt
  have hR_id : A * R ^ 2 + μ * R = M * R ^ 2 := by
    have hMA := (sub_pos.mpr hAM).ne'; dsimp only [R]; field_simp [hMA]; ring
  have hM_le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd_nn n) hn 2) (hA.trans hAM).le
  nlinarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hR_pos.le two_ne_zero) hA,
    mul_lt_mul_of_pos_left hlt hμ, hrec n]

private lemma quad_rec_antitone {A μ M : ℝ} (hA : 0 < A) (hμ : 0 < μ) (hAM : A < M)
    {d : ℕ → ℝ} (hd_nn : ∀ k, 0 ≤ d k)
    (hrec : ∀ k, A * d (k + 1) ^ 2 + μ * d (k + 1) ≤ M * d k ^ 2)
    {n : ℕ} (hn : d n ≤ μ / (M - A)) : d (n + 1) ^ 2 ≤ d n ^ 2 := by
  have hlin := (le_div_iff₀ (sub_pos.mpr hAM)).mp (quad_rec_ball hA hμ hAM hd_nn hrec hn)
  have hquad : M * d (n + 1) ^ 2 ≤ A * d (n + 1) ^ 2 + μ * d (n + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hlin (hd_nn (n + 1))]
  exact (mul_le_mul_iff_right₀ (hA.trans hAM)).mp (hquad.trans (hrec n))

private lemma quad_rec_summary {E : Type*} [MetricSpace E] {A μ M C : ℝ}
    (hA : 0 < A) (hμ : 0 < μ) (hAM : A < M) (hC : 0 < C) {z : ℕ → E} {d : ℕ → ℝ}
    (hd_nn : ∀ k, 0 ≤ d k)
    (hrec : ∀ k, A * d (k + 1) ^ 2 + μ * d (k + 1) + C * dist (z k) (z (k + 1)) ^ 2 ≤ M * d k ^ 2)
    (h0 : d 0 < μ / (M - A)) :
    (∀ n, d n ^ 2 ≤ (M / (A + μ / d 0)) ^ n * d 0 ^ 2) ∧
      Tendsto d atTop (𝓝 0) ∧ CauchySeq z := by
  have hM_pos := hA.trans hAM
  have hrec' : ∀ k, A * d (k + 1) ^ 2 + μ * d (k + 1) ≤ M * d k ^ 2 := fun k ↦ by
    nlinarith [hrec k, sq_nonneg (dist (z k) (z (k + 1)))]
  have h_le_d0 : ∀ k, d k ≤ d 0 := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (le_of_pow_le_pow_left₀ two_ne_zero (hd_nn _)
        (quad_rec_antitone hA hμ hAM hd_nn hrec' (ih.trans h0.le))).trans ih
  rcases eq_or_lt_of_le (hd_nn 0) with hd0 | hd0
  · have hzero : ∀ n, d n = 0 := fun n ↦ le_antisymm (hd0 ▸ h_le_d0 n) (hd_nn n)
    have hz_eq : z = fun _ ↦ z 0 := funext fun n ↦ by
      induction n with | zero => rfl | succ k ih =>
        have hk : C * dist (z k) (z (k + 1)) ^ 2 ≤ 0 := by simpa [hzero] using hrec k
        exact (dist_eq_zero.mp (sq_eq_zero_iff.mp
          (le_antisymm (by nlinarith) (sq_nonneg _)))).symm.trans ih
    exact ⟨fun n ↦ by simp [hzero n, ← hd0], (funext hzero) ▸ tendsto_const_nhds,
      hz_eq ▸ cauchySeq_const (z 0)⟩
  · set B := M / (A + μ / d 0)
    have hden_pos := add_pos hA (div_pos hμ hd0); have hB_nn := div_nonneg hM_pos.le hden_pos.le
    have hB_lt : B < 1 := (div_lt_one hden_pos).mpr <| by
      have hlt := (lt_div_iff₀ (sub_pos.mpr hAM)).mp h0
      have hdiv : M - A < μ / d 0 := (lt_div_iff₀ hd0).mpr (by linarith); linarith
    have hpow : ∀ n, d n ^ 2 ≤ B ^ n * d 0 ^ 2 := fun n ↦ by
      induction n with | zero => simp | succ k ih =>
        rcases eq_or_lt_of_le (hd_nn (k + 1)) with hd1 | hd1
        · rw [← hd1, zero_pow two_ne_zero]; positivity
        · have hd1_ne := hd1.ne'; have hmu_le := div_le_div_of_nonneg_left hμ.le hd1 (h_le_d0 _)
          have h2 : (A + μ / d (k + 1)) * d (k + 1) ^ 2 = A * d (k + 1) ^ 2 + μ * d (k + 1) := by
            field_simp
          have h3 : d (k + 1) ^ 2 ≤ B * d k ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀' hden_pos]
            nlinarith [mul_le_mul_of_nonneg_right (add_le_add_right hmu_le A)
              (sq_nonneg (d (k + 1))), hrec' k]
          exact h3.trans ((mul_le_mul_of_nonneg_left ih hB_nn).trans_eq (by rw [pow_succ']; ring))
    have hlim_d : Tendsto d atTop (𝓝 0) := by
      have h0' := (tendsto_pow_atTop_nhds_zero_of_lt_one hB_nn hB_lt).mul_const (d 0 ^ 2)
      have h := (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using h0') (fun _ ↦ sq_nonneg _) hpow).sqrt
      simpa [fun n ↦ Real.sqrt_sq (hd_nn n)] using h
    have hsqrt_pow : ∀ m : ℕ, Real.sqrt (B ^ m) = Real.sqrt B ^ m := fun m ↦ by
      induction m with | zero => simp | succ k ih =>
        rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hB_nn _), ih]
    have hdist_le (n : ℕ) :
        dist (z n) (z (n + 1)) ≤ Real.sqrt (M / C) * d 0 * Real.sqrt B ^ n := by
      have h1 : dist (z n) (z (n + 1)) ^ 2 ≤ (M / C) * d n ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hC]
        nlinarith [hrec n, mul_nonneg hA.le (sq_nonneg (d (n + 1))),
          mul_nonneg hμ.le (hd_nn (n + 1))]
      have hcomb := h1.trans ((mul_le_mul_of_nonneg_left (hpow n)
        (div_nonneg hM_pos.le hC.le)).trans_eq (mul_assoc _ _ _).symm)
      refine ((Real.sqrt_sq dist_nonneg).symm.trans_le (Real.sqrt_le_sqrt hcomb)).trans_eq ?_
      rw [Real.sqrt_mul (mul_nonneg (div_nonneg hM_pos.le hC.le) (pow_nonneg hB_nn _)),
        Real.sqrt_mul (div_nonneg hM_pos.le hC.le), Real.sqrt_sq hd0.le, hsqrt_pow]; ring
    exact ⟨hpow, hlim_d, cauchySeq_of_summable_dist (Summable.of_nonneg_of_le
      (fun _ ↦ dist_nonneg) hdist_le ((summable_geometric_of_lt_one (Real.sqrt_nonneg _)
        ((Real.sqrt_lt' one_pos).mpr (by simpa using hB_lt))).mul_left _))⟩

end Coeffs

/-! ### Local contraction, geometric decay, and saddle-point convergence under inf-sharpness -/

section Convergence

private lemma min_mul_l2_le {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min a b * (x + y) ≤ a * y + b * x := by
  rw [mul_add, add_comm (min a b * x)]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hy)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hx)

private lemma l2_mul_le_max {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    b * y + a * x ≤ max a b * (x + y) := by
  rw [mul_add, add_comm (max a b * x)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hy)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {ρ μ : ℝ} {f : X → EReal} {g : Y → EReal} (L : X →L[ℝ] Y)
  (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
  (hf_wc : IsRhoWeaklyConvex ρ f) (hg_prop : TauCeti.IsProper g)
  (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
  {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
  (hstep : (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1)
  (hsharp : IsInfSharpLagrangian (lagrangian f g L) μ)

include hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc hσ hτ hθ hstep hsharp

/-- Master one-step distance recurrence including the step-difference norm squared. -/
theorem primalFirst_dist_sq_step_recurrence (x₀ : X) (y₀ : Y) (n : ℕ) :
    let z := primalFirstIterates f g L σ τ θ x₀ y₀
    let S := saddlePointSet (lagrangian f g L)
    let A₁ := primalFirstCoeff σ τ ρ θ ‖L‖
    let C := min ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)))
    A₁ * Metric.infDist (z (n + 1)) S ^ 2 + μ * Metric.infDist (z (n + 1)) S +
        C * ‖z n - z (n + 1)‖ ^ 2 ≤
      max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) * Metric.infDist (z n) S ^ 2 := by
  intro z S A₁ C
  have hσρ : (σ : ℝ) * ρ < 1 := by
    linarith [mul_nonneg (Real.sqrt_nonneg ((σ : ℝ) * (τ : ℝ))) (norm_nonneg L)]
  have hA₁_pos := primalFirstCoeff_pos hσ hτ hf_wc.1 hθ L hstep
  have hC_pos : 0 < C := primalFirst_stepC_pos hσ hτ hf_wc.1 hθ L hstep
  set M := max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ)))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set lhs := A₁ * Metric.infDist (z (n + 1)) S ^ 2 + μ * Metric.infDist (z (n + 1)) S +
    C * ‖z n - z (n + 1)‖ ^ 2
  have hLHS_nn : 0 ≤ lhs := add_nonneg (add_nonneg (mul_nonneg hA₁_pos.le (sq_nonneg _))
    (mul_nonneg hsharp.2.1.le Metric.infDist_nonneg)) (mul_nonneg hC_pos.le (sq_nonneg _))
  have hpf := primalFirst_primal_strongSubdifferential g L hf_prop hf_lsc hf_wc τ hσ hσρ θ x₀ y₀ n
  have hdg := primalFirst_dual_subdifferential f L hg_prop hg_conv hg_lsc σ hτ θ x₀ y₀ n
  have hfxn1_top := TauCeti.ne_top_of_mem_strongSubdifferential hpf
  have hgsyn1_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hdg
  have hL2 (a b : WithLp 2 (X × Y)) :
      ‖a - b‖ ^ 2 = ‖a.ofLp.1 - b.ofLp.1‖ ^ 2 + ‖a.ofLp.2 - b.ofLp.2‖ ^ 2 := by
    simpa using WithLp.prod_norm_sq_eq_of_L2 (a - b)
  have hpoint : ∀ s ∈ S, lhs ≤ M * dist (z n) s ^ 2 := by
    intro s hs_mem
    obtain ⟨hsx, hsy, _, _⟩ :=
      mem_saddlePointSet_lagrangian_effDom hf_prop hg_prop hg_conv hg_lsc L hs_mem
    have hbound := primalFirst_lagrangian_bound L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
      hσ hτ hσρ hθ.1 x₀ y₀ n s.ofLp.1 s.ofLp.2
    dsimp only at hbound
    have hsharp_le : ((μ * Metric.infDist (z (n + 1)) S : ℝ) : EReal) ≤
        lagrangian f g L (z (n + 1)).ofLp.1 s.ofLp.2 -
          lagrangian f g L s.ofLp.1 (z (n + 1)).ofLp.2 :=
      (hsharp.2.2 (z (n + 1))).trans (modGapFun_le (z (n + 1)) hs_mem)
    have h1 := EReal.coe_toReal (lagrangian_ne_top_of_ne_top hg_prop L hfxn1_top s.ofLp.2)
      (lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L (z (n + 1)).ofLp.1 hsy)
    have h2 := EReal.coe_toReal (lagrangian_ne_top_of_ne_top hg_prop L hsx (z (n + 1)).ofLp.2)
      (lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L s.ofLp.1 hgsyn1_top)
    rw [← h2, ← h1, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hbound
    rw [← h1, ← h2, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsharp_le
    have hdist_next : Metric.infDist (z (n + 1)) S ≤ ‖s - z (n + 1)‖ :=
      (Metric.infDist_le_dist_of_mem hs_mem).trans_eq (by rw [dist_eq_norm, norm_sub_rev])
    have hsq := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ Metric.infDist_nonneg hdist_next 2) hA₁_pos.le
    dsimp only [A₁, primalFirstCoeff] at hsq; rw [hL2 s (z (n + 1))] at hsq
    have hA_bound := hsq.trans (min_mul_l2_le (sq_nonneg _) (sq_nonneg _))
    have hC_bound := (congrArg (C * ·) (hL2 (z n) (z (n + 1)))).le.trans
      (min_mul_l2_le (sq_nonneg _) (sq_nonneg _))
    have hM_bound : 1 / (2 * (τ : ℝ)) * ‖s.ofLp.2 - (z n).ofLp.2‖ ^ 2 +
        1 / (2 * (σ : ℝ)) * ‖s.ofLp.1 - (z n).ofLp.1‖ ^ 2 ≤ M * dist (z n) s ^ 2 := by
      rw [dist_eq_norm, norm_sub_rev (z n) s, hL2 s (z n)]
      exact l2_mul_le_max (sq_nonneg _) (sq_nonneg _)
    dsimp only [lhs, z, A₁, primalFirstCoeff, C] at hA_bound hC_bound ⊢
    linarith only [hbound, hsharp_le, hA_bound, hC_bound, hM_bound]
  have hsqrt_le : Real.sqrt (lhs / M) ≤ Metric.infDist (z n) S :=
    (Metric.le_infDist hsharp.1).mpr fun s hs ↦ (Real.sqrt_le_sqrt ((div_le_iff₀ hM_pos).mpr
      ((hpoint s hs).trans_eq (mul_comm _ _)))).trans_eq (Real.sqrt_sq dist_nonneg)
  have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rw [Real.sq_sqrt (div_nonneg hLHS_nn hM_pos.le), div_le_iff₀ hM_pos] at hsq_le
  linarith only [hsq_le]

/-- One-step distance recurrence for the primal-first iterates:
`A₁ * dist(z_{n+1}, S)² + μ * dist(z_{n+1}, S) ≤ max (1/(2σ)) (1/(2τ)) * dist(z_n, S)²`. -/
theorem primalFirst_dist_sq_recurrence (x₀ : X) (y₀ : Y) (n : ℕ) :
    let z := primalFirstIterates f g L σ τ θ x₀ y₀
    let S := saddlePointSet (lagrangian f g L)
    primalFirstCoeff σ τ ρ θ ‖L‖ * Metric.infDist (z (n + 1)) S ^ 2 +
        μ * Metric.infDist (z (n + 1)) S ≤
      max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) * Metric.infDist (z n) S ^ 2 := by
  have hC := (primalFirst_stepC_pos hσ hτ hf_wc.1 hθ L hstep).le
  have hrec := primalFirst_dist_sq_step_recurrence L hf_prop hf_lsc hf_wc hg_prop hg_conv
    hg_lsc hσ hτ hθ hstep hsharp x₀ y₀ n
  exact (le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg _))).trans hrec

section BallAndLimit

variable (hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ)) (x₀ : X) (y₀ : Y)
include hnondeg x₀ y₀

/-- Ball invariance for the primal-first algorithm:
`dist(z_n, S) ≤ R₁ → dist(z_{n+1}, S) ≤ R₁`. -/
theorem primalFirst_ball_invariance (n : ℕ)
    (hn : Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n)
      (saddlePointSet (lagrangian f g L)) ≤ primalFirstRadius σ τ ρ θ μ ‖L‖) :
    Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1))
      (saddlePointSet (lagrangian f g L)) ≤ primalFirstRadius σ τ ρ θ μ ‖L‖ :=
  quad_rec_ball (primalFirstCoeff_pos hσ hτ hf_wc.1 hθ L hstep) hsharp.2.1
    (primalFirstCoeff_lt_max hσ hτ hf_wc.1 hθ L hnondeg) (fun _ ↦ Metric.infDist_nonneg)
    (primalFirst_dist_sq_recurrence L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
      hσ hτ hθ hstep hsharp x₀ y₀) hn

/-- Squared-distance monotonicity inside the convergence ball `dist(z_n, S) ≤ R₁`. -/
theorem primalFirst_infDist_sq_antitone_of_le (n : ℕ)
    (hn : Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n)
      (saddlePointSet (lagrangian f g L)) ≤ primalFirstRadius σ τ ρ θ μ ‖L‖) :
    Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1))
        (saddlePointSet (lagrangian f g L)) ^ 2 ≤
      Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n)
        (saddlePointSet (lagrangian f g L)) ^ 2 :=
  quad_rec_antitone (primalFirstCoeff_pos hσ hτ hf_wc.1 hθ L hstep) hsharp.2.1
    (primalFirstCoeff_lt_max hσ hτ hf_wc.1 hθ L hnondeg) (fun _ ↦ Metric.infDist_nonneg)
    (primalFirst_dist_sq_recurrence L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
      hσ hτ hθ hstep hsharp x₀ y₀) hn

/-- Distance monotonicity inside the convergence ball `dist(z_n, S) ≤ R₁`. -/
theorem primalFirst_infDist_antitone_of_le (n : ℕ)
    (hn : Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n)
      (saddlePointSet (lagrangian f g L)) ≤ primalFirstRadius σ τ ρ θ μ ‖L‖) :
    Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1))
        (saddlePointSet (lagrangian f g L)) ≤
      Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n)
        (saddlePointSet (lagrangian f g L)) :=
  le_of_pow_le_pow_left₀ two_ne_zero Metric.infDist_nonneg
    (primalFirst_infDist_sq_antitone_of_le L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
      hσ hτ hθ hstep hsharp hnondeg x₀ y₀ n hn)

private lemma primalFirst_summary
    (h₀ : Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ 0)
      (saddlePointSet (lagrangian f g L)) < primalFirstRadius σ τ ρ θ μ ‖L‖) :
    let z := primalFirstIterates f g L σ τ θ x₀ y₀; let S := saddlePointSet (lagrangian f g L)
    let B := max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) /
      (primalFirstCoeff σ τ ρ θ ‖L‖ + μ / Metric.infDist (z 0) S)
    (∀ n, Metric.infDist (z n) S ^ 2 ≤ B ^ n * Metric.infDist (z 0) S ^ 2) ∧
      Tendsto (fun n ↦ Metric.infDist (z n) S) atTop (𝓝 0) ∧ CauchySeq z :=
  quad_rec_summary (primalFirstCoeff_pos hσ hτ hf_wc.1 hθ L hstep) hsharp.2.1
    (primalFirstCoeff_lt_max hσ hτ hf_wc.1 hθ L hnondeg)
    (primalFirst_stepC_pos hσ hτ hf_wc.1 hθ L hstep) (fun _ ↦ Metric.infDist_nonneg)
    (fun k ↦ by
      rw [dist_eq_norm]
      exact primalFirst_dist_sq_step_recurrence L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
        hσ hτ hθ hstep hsharp x₀ y₀ k) h₀

/-- Geometric decay of `dist(z_n, S)²` when starting strictly inside the ball `R₁`. -/
theorem primalFirst_infDist_sq_le_pow
    (h₀ : Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ 0)
      (saddlePointSet (lagrangian f g L)) < primalFirstRadius σ τ ρ θ μ ‖L‖) (n : ℕ) :
    let z := primalFirstIterates f g L σ τ θ x₀ y₀; let S := saddlePointSet (lagrangian f g L)
    let B := max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) /
      (primalFirstCoeff σ τ ρ θ ‖L‖ + μ / Metric.infDist (z 0) S)
    Metric.infDist (z n) S ^ 2 ≤ B ^ n * Metric.infDist (z 0) S ^ 2 :=
  (primalFirst_summary L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
    hσ hτ hθ hstep hsharp hnondeg x₀ y₀ h₀).1 n

/-- Convergence to zero of `dist(z_n, S)` when starting strictly inside the ball `R₁`. -/
theorem primalFirst_tendsto_infDist_zero
    (h₀ : Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ 0)
      (saddlePointSet (lagrangian f g L)) < primalFirstRadius σ τ ρ θ μ ‖L‖) :
    Tendsto (fun n ↦ Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n)
      (saddlePointSet (lagrangian f g L))) atTop (𝓝 0) :=
  (primalFirst_summary L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
    hσ hτ hθ hstep hsharp hnondeg x₀ y₀ h₀).2.1

/-- Strong convergence of the primal-first primal-dual iterates to a saddle point of
`lagrangian f g L` when starting strictly inside the convergence ball `R₁`. -/
theorem primalFirst_tendsto_saddlePointSet
    (h₀ : Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ 0)
      (saddlePointSet (lagrangian f g L)) < primalFirstRadius σ τ ρ θ μ ‖L‖) :
    ∃ z_star ∈ saddlePointSet (lagrangian f g L),
      Tendsto (primalFirstIterates f g L σ τ θ x₀ y₀) atTop (𝓝 z_star) := by
  have hsum := primalFirst_summary L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
    hσ hτ hθ hstep hsharp hnondeg x₀ y₀ h₀
  obtain ⟨z_star, hz_lim⟩ := cauchySeq_tendsto_of_complete hsum.2.2
  have hcl := isClosed_saddlePointSet_lagrangian hf_prop hf_lsc hg_prop hg_conv hg_lsc L
  have hdist_zero := tendsto_nhds_unique
    ((Metric.continuous_infDist_pt _).continuousAt.tendsto.comp hz_lim) hsum.2.1
  refine ⟨z_star, by_contra fun hz_not ↦ ?_, hz_lim⟩
  linarith [(hcl.notMem_iff_infDist_pos hsharp.1).mp hz_not]

end BallAndLimit
end Convergence
end
end Papers.arxiv_2410_20977
end
