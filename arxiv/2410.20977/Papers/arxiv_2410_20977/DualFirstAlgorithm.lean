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
# Section 4: Primal-Dual Algorithm with Dual Update First

Formalization of Section 4 (`sec: primal dual yx`) of Bednarczuk, Tran, and Syga,
*Primal-dual algorithm for weakly convex functions under sharpness conditions*
(`arXiv:2410.20977`).

## Main declarations

* `Papers.arxiv_2410_20977.dualFirstStep`, `Papers.arxiv_2410_20977.dualFirstIterates`,
  `Papers.arxiv_2410_20977.dualFirstRelax`: dual-first primal-dual algorithm and relaxation.
* `Papers.arxiv_2410_20977.dualFirst_dual_subdifferential`,
  `Papers.arxiv_2410_20977.dualFirst_primal_strongSubdifferential`: proximal subdifferential
  inclusions for the iterates.
* `Papers.arxiv_2410_20977.dualFirst_lagrangian_sub_ge`: one-step Lagrangian gap estimate.
* `Papers.arxiv_2410_20977.dualFirst_dist_sq_recurrence`,
  `Papers.arxiv_2410_20977.dualFirst_infDist_le_radius`,
  `Papers.arxiv_2410_20977.dualFirst_infDist_succ_le`: quadratic distance recurrence, basin
  invariance, and local monotonicity under inf-sharpness.
* `Papers.arxiv_2410_20977.dualFirst_infDist_sq_le_pow`,
  `Papers.arxiv_2410_20977.dualFirst_infDist_tendsto_zero`: geometric decay and convergence to
  `saddlePointSet (lagrangian f g L)`.
* `Papers.arxiv_2410_20977.dualFirst_step_norm_sq_le`,
  `Papers.arxiv_2410_20977.dualFirst_cauchySeq`,
  `Papers.arxiv_2410_20977.dualFirst_tendsto_saddlePointSet`: Cauchy property and strong
  convergence to a saddle point.

## Source correspondence

* Algorithm 1 (`\label{alg: prima-dual no xn-1}`, `main.tex:885-898`): `dualFirstStep`,
  `dualFirstIterates`, `dualFirstRelax`.
* Equations (15)–(17) (`\label{eq: pd prox update in subdiff}`, `main.tex:902-915`):
  `dualFirst_dual_subdifferential`, `dualFirst_primal_strongSubdifferential`.
* Proposition 2 (`\label{prop: pd-yx Lagrange estimation}`, `main.tex:921-971`):
  `dualFirst_lagrangian_sub_ge`.
* Proposition 3 (`\label{prop: pd-yx contraction bhvr}`, `main.tex:978-1064`):
  `dualFirst_dist_sq_recurrence`, `dualFirst_infDist_le_radius`, `dualFirst_infDist_succ_le`.
* Corollary 1 (`\label{cor: pd-yx dist to zero}`, `main.tex:1075-1112`):
  `dualFirst_infDist_sq_le_pow`, `dualFirst_infDist_tendsto_zero`.
* Theorem 2 (`\label{theo: pd-yx seq convergence}`, `main.tex:1116-1149`):
  `dualFirst_step_norm_sq_le`, `dualFirst_cauchySeq`, `dualFirst_tendsto_saddlePointSet`.

## Formalization Notes

* `main.tex:988-992` (Proposition 3) states distance monotonicity without repeating the local
  radius bound `dist((x_n, y_n), S) ≤ R` used in its proof (`main.tex:1034-1063`) and prose
  (`main.tex:977`); `dualFirst_infDist_succ_le` includes `Metric.infDist (z n) S ≤ R`.
* `main.tex:1046` writes `min {1 / (2σ), 1 / (2τ)} > A`, which holds with equality when `ρ = 0`,
  `L = 0`, and `σ = τ`; `dualFirst_infDist_le_radius` and subsequent theorems include the guard
  `0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ)` ensuring `A < max (1/(2σ)) (1/(2τ))`.
-/

@[expose] public section

namespace Papers.arxiv_2410_20977

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

/-! ### Primal-dual iteration with dual update first -/

section AlgorithmDef

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (σ τ : ℝ≥0) (θ : ℝ)

/-- One step of the dual-first primal-dual algorithm: dual proximal update on `g⋆`,
`θ`-relaxation, and primal proximal update on `f`. -/
def dualFirstStep (p : X × Y) : X × Y :=
  let y₁ := TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) g) τ (p.2 + (τ : ℝ) • L p.1)
  let ybar₁ := y₁ + θ • (y₁ - p.2)
  (TauCeti.proximalMap f σ (p.1 - (σ : ℝ) • ContinuousLinearMap.adjoint L ybar₁), y₁)

/-- Definitional formula for `dualFirstStep`. -/
theorem dualFirstStep_def : dualFirstStep f g L σ τ θ = fun p ↦
    let y₁ :=
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) g) τ (p.2 + (τ : ℝ) • L p.1)
    let ybar₁ := y₁ + θ • (y₁ - p.2)
    (TauCeti.proximalMap f σ (p.1 - (σ : ℝ) • ContinuousLinearMap.adjoint L ybar₁), y₁) := rfl

/-- Second coordinate (dual update) of `dualFirstStep`. -/
@[simp, grind =]
theorem dualFirstStep_snd (p : X × Y) : (dualFirstStep f g L σ τ θ p).2 =
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) g) τ (p.2 + (τ : ℝ) • L p.1) := rfl

/-- First coordinate (primal update) of `dualFirstStep`. -/
@[simp, grind =]
theorem dualFirstStep_fst (p : X × Y) : (dualFirstStep f g L σ τ θ p).1 =
    TauCeti.proximalMap f σ (p.1 - (σ : ℝ) • ContinuousLinearMap.adjoint L
      ((dualFirstStep f g L σ τ θ p).2 + θ • ((dualFirstStep f g L σ τ θ p).2 - p.2))) := rfl

/-- Primal-dual iterate sequence `(xₙ, yₙ)` in `WithLp 2 (X × Y)` generated by `dualFirstStep`
starting from `(x₀, y₀)`. -/
def dualFirstIterates (x₀ : X) (y₀ : Y) : ℕ → WithLp 2 (X × Y)
  | 0 => WithLp.toLp 2 (x₀, y₀)
  | n + 1 => WithLp.toLp 2 (dualFirstStep f g L σ τ θ (dualFirstIterates x₀ y₀ n).ofLp)

/-- Definitional recursion for `dualFirstIterates`. -/
theorem dualFirstIterates_def (x₀ : X) (y₀ : Y) : dualFirstIterates f g L σ τ θ x₀ y₀ =
    Nat.rec (WithLp.toLp 2 (x₀, y₀)) fun _ p ↦
      WithLp.toLp 2 (dualFirstStep f g L σ τ θ p.ofLp) := by
  ext n; induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (fun p ↦ WithLp.toLp 2 (dualFirstStep f g L σ τ θ p.ofLp)) ih

/-- Initial iterate of `dualFirstIterates`. -/
@[simp, grind =]
theorem dualFirstIterates_zero (x₀ : X) (y₀ : Y) :
    dualFirstIterates f g L σ τ θ x₀ y₀ 0 = WithLp.toLp 2 (x₀, y₀) := rfl

/-- Step recurrence for `dualFirstIterates`. -/
@[simp, grind =]
theorem dualFirstIterates_succ (x₀ : X) (y₀ : Y) (n : ℕ) :
    dualFirstIterates f g L σ τ θ x₀ y₀ (n + 1) =
      WithLp.toLp 2 (dualFirstStep f g L σ τ θ (dualFirstIterates f g L σ τ θ x₀ y₀ n).ofLp) :=
  rfl

/-- Relaxed dual sequence `ȳₙ`, initialized at `y₀`, with `ȳ_{n+1} = y_{n+1} + θ(y_{n+1} - yₙ)`.
-/
def dualFirstRelax (x₀ : X) (y₀ : Y) : ℕ → Y
  | 0 => y₀
  | n + 1 => (dualFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.2 + θ •
      ((dualFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.2 -
        (dualFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2)

/-- Definitional formula for `dualFirstRelax`. -/
theorem dualFirstRelax_def (x₀ : X) (y₀ : Y) : dualFirstRelax f g L σ τ θ x₀ y₀ =
    Nat.rec y₀ fun n _ ↦ (dualFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.2 + θ •
      ((dualFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.2 -
        (dualFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2) := by ext n; cases n <;> rfl

/-- Initial value of `dualFirstRelax`. -/
@[simp, grind =]
theorem dualFirstRelax_zero (x₀ : X) (y₀ : Y) : dualFirstRelax f g L σ τ θ x₀ y₀ 0 = y₀ := rfl

/-- Successor formula for `dualFirstRelax`. -/
@[simp, grind =]
theorem dualFirstRelax_succ (x₀ : X) (y₀ : Y) (n : ℕ) : dualFirstRelax f g L σ τ θ x₀ y₀ (n + 1) =
    (dualFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.2 + θ •
      ((dualFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.2 -
        (dualFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2) := rfl

/-- Dual iterate step formula in terms of `TauCeti.proximalMap`. -/
theorem dualFirstIterates_snd_succ (x₀ : X) (y₀ : Y) (n : ℕ) :
    (dualFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.2 =
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) g) τ
        ((dualFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2 +
          (τ : ℝ) • L (dualFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.1) := rfl

/-- Primal iterate step formula in terms of `TauCeti.proximalMap` and `dualFirstRelax`. -/
theorem dualFirstIterates_fst_succ (x₀ : X) (y₀ : Y) (n : ℕ) :
    (dualFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1 =
      TauCeti.proximalMap f σ ((dualFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.1 -
        (σ : ℝ) • ContinuousLinearMap.adjoint L (dualFirstRelax f g L σ τ θ x₀ y₀ (n + 1))) := rfl

end AlgorithmDef

/-! ### Proximal subdifferential inclusions and Lagrangian one-step estimation -/

section SubdiffAndEstimation

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Dual subdifferential inclusion at each step of the dual-first primal-dual algorithm. -/
theorem dualFirst_dual_subdifferential {f : X → EReal} {g : Y → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (L : X →L[ℝ] Y) (σ : ℝ≥0) {τ : ℝ≥0} (hτ : 0 < τ)
    (θ : ℝ) (x₀ : X) (y₀ : Y) (n : ℕ) :
    let z := dualFirstIterates f g L σ τ θ x₀ y₀
    ((τ : ℝ)⁻¹ • ((z n).ofLp.2 - (z (n + 1)).ofLp.2) + L (z n).ofLp.1) ∈
      TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g)
        (z (n + 1)).ofLp.2 := by
  intro z
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential
    (TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Y) g)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g) hτ
    ((z n).ofLp.2 + (τ : ℝ) • L (z n).ofLp.1)
  rw [← dualFirstIterates_snd_succ f g L σ τ θ x₀ y₀ n] at hmem
  rwa [show (τ : ℝ)⁻¹ • ((z n).ofLp.2 + (τ : ℝ) • L (z n).ofLp.1 - (z (n + 1)).ofLp.2) =
      (τ : ℝ)⁻¹ • ((z n).ofLp.2 - (z (n + 1)).ofLp.2) + L (z n).ofLp.1 by
    rw [add_sub_right_comm, smul_add, smul_smul, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hτ.ne'),
      one_smul]] at hmem

/-- Primal strong-subdifferential inclusion at each step of the dual-first algorithm. -/
theorem dualFirst_primal_strongSubdifferential {ρ : ℝ} {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_wc : IsRhoWeaklyConvex ρ f) (g : Y → EReal) (L : X →L[ℝ] Y)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσρ : (σ : ℝ) * ρ < 1) (τ : ℝ≥0) (θ : ℝ)
    (x₀ : X) (y₀ : Y) (n : ℕ) :
    let z := dualFirstIterates f g L σ τ θ x₀ y₀
    let ybar := dualFirstRelax f g L σ τ θ x₀ y₀
    ((σ : ℝ)⁻¹ • ((z n).ofLp.1 - (z (n + 1)).ofLp.1) -
        ContinuousLinearMap.adjoint L (ybar (n + 1))) ∈
      TauCeti.strongSubdifferential (-ρ) f (z (n + 1)).ofLp.1 := by
  intro z ybar
  have hmem := smul_sub_proximalMap_mem_strongSubdifferential hf_prop hf_lsc hf_wc hσ hσρ
    ((z n).ofLp.1 - (σ : ℝ) • ContinuousLinearMap.adjoint L (ybar (n + 1)))
  rw [← dualFirstIterates_fst_succ f g L σ τ θ x₀ y₀ n] at hmem
  rwa [show (σ : ℝ)⁻¹ • ((z n).ofLp.1 - (σ : ℝ) • ContinuousLinearMap.adjoint L (ybar (n + 1)) -
        (z (n + 1)).ofLp.1) =
      (σ : ℝ)⁻¹ • ((z n).ofLp.1 - (z (n + 1)).ofLp.1) -
        ContinuousLinearMap.adjoint L (ybar (n + 1)) by
    rw [sub_right_comm, smul_sub, smul_smul, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hσ.ne'),
      one_smul]] at hmem

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Scaled Young-Cauchy-Schwarz bound for a bounded linear operator. -/
theorem abs_inner_map_le_sqrt_mul_opNorm {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ)
    (L : X →L[ℝ] Y) (u : X) (v : Y) :
    |⟪L u, v⟫_ℝ| ≤
      Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ * (‖u‖ ^ 2 / (2 * σ) + ‖v‖ ^ 2 / (2 * τ)) := by
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hcs : |⟪L u, v⟫_ℝ| ≤ ‖L‖ * (‖u‖ * ‖v‖) := (abs_real_inner_le_norm (L u) v).trans <| by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (L.le_opNorm u) (norm_nonneg v)
  have hy : ‖u‖ * ‖v‖ ≤
      Real.sqrt ((σ : ℝ) * (τ : ℝ)) * (‖u‖ ^ 2 / (2 * σ) + ‖v‖ ^ 2 / (2 * τ)) := by
    let a : ℝ := ‖u‖ / Real.sqrt (σ : ℝ); let b : ℝ := ‖v‖ / Real.sqrt (τ : ℝ)
    have hsq : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by rw [← mul_assoc]; exact two_mul_le_add_sq a b
    have hsum : a ^ 2 + b ^ 2 = 2 * (‖u‖ ^ 2 / (2 * σ) + ‖v‖ ^ 2 / (2 * τ)) := by
      simp only [a, b, div_pow, Real.sq_sqrt hσ_pos.le, Real.sq_sqrt hτ_pos.le]; ring
    have hprod : ‖u‖ * ‖v‖ = Real.sqrt ((σ : ℝ) * (τ : ℝ)) * (a * b) := by
      simp only [a, b, Real.sqrt_mul hσ_pos.le]; field_simp
    nlinarith [Real.sqrt_nonneg ((σ : ℝ) * (τ : ℝ))]
  exact hcs.trans ((mul_le_mul_of_nonneg_left hy (norm_nonneg L)).trans_eq (by ring))

private lemma three_point_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) : ⟪b - c, a - c⟫_ℝ = (‖a - c‖ ^ 2 - ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2) / 2 := by
  have hsq : ‖a - b‖ ^ 2 = ‖a - c‖ ^ 2 - 2 * ⟪a - c, b - c⟫_ℝ + ‖b - c‖ ^ 2 := by
    rw [show a - b = (a - c) - (b - c) by abel]; exact norm_sub_sq_real _ _
  rw [hsq, real_inner_comm (a - c)]; ring

/-- One-step Lagrangian difference lower bound for `dualFirstIterates`. -/
theorem dualFirst_lagrangian_sub_ge {ρ : ℝ} {f : X → EReal} {g : Y → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_wc : IsRhoWeaklyConvex ρ f) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) (hσρ : (σ : ℝ) * ρ < 1)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (x₀ : X) (y₀ : Y) (n : ℕ) (x : X) (y : Y) :
    let z := dualFirstIterates f g L σ τ θ x₀ y₀
    (((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)) *
          ‖y - (z (n + 1)).ofLp.2‖ ^ 2 - 1 / (2 * (τ : ℝ)) * ‖y - (z n).ofLp.2‖ ^ 2 +
        (1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)) *
          ‖(z n).ofLp.2 - (z (n + 1)).ofLp.2‖ ^ 2 +
        (1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) *
          ‖x - (z (n + 1)).ofLp.1‖ ^ 2 - 1 / (2 * (σ : ℝ)) * ‖x - (z n).ofLp.1‖ ^ 2 +
        (1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) *
          ‖(z n).ofLp.1 - (z (n + 1)).ofLp.1‖ ^ 2 : ℝ) : EReal) ≤
      lagrangian f g L x (z (n + 1)).ofLp.2 - lagrangian f g L (z (n + 1)).ofLp.1 y := by
  intro z
  set xₙ := (z n).ofLp.1; set yₙ := (z n).ofLp.2
  set xₙ₁ := (z (n + 1)).ofLp.1; set yₙ₁ := (z (n + 1)).ofLp.2
  set ybar := dualFirstRelax f g L σ τ θ x₀ y₀ (n + 1)
  have h_dual := dualFirst_dual_subdifferential (f := f) hg_prop hg_conv hg_lsc L σ hτ θ x₀ y₀ n
  have h_primal :=
    dualFirst_primal_strongSubdifferential hf_prop hf_lsc hf_wc g L hσ hσρ τ θ x₀ y₀ n
  have hx1_nb := TauCeti.ne_bot_of_mem_strongSubdifferential h_primal
  have hx1_nt := TauCeti.ne_top_of_mem_strongSubdifferential h_primal
  have hy1_nb := TauCeti.ne_bot_of_mem_subdifferential (innerₗ Y) h_dual
  have hy1_nt := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) h_dual
  have hgs_bot : ∀ w : Y, TauCeti.fenchelConjugate (innerₗ Y) g w ≠ ⊥ := fun w ↦
    let ⟨_, hw₀⟩ := hg_prop.exists_ne_top; TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hw₀ w
  have lag_bot : TauCeti.fenchelConjugate (innerₗ Y) g y = ⊤ → lagrangian f g L xₙ₁ y = ⊥ :=
    fun hyt ↦ by rw [lagrangian_of_ne_top g L hx1_nt y, hyt, EReal.sub_top]
  rcases eq_or_ne (f x) ⊤ with hxt | hxt
  · rw [lagrangian_of_eq_top g L hxt yₙ₁]
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y) ⊤ with hyt | hyt
    · rw [lag_bot hyt, EReal.top_sub_bot]; exact le_top
    · rw [← EReal.coe_toReal (lagrangian_ne_top_of_ne_top hg_prop L hx1_nt y)
        (lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L xₙ₁ hyt), EReal.top_sub_coe]; exact le_top
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y) ⊤ with hyt | hyt
  · rw [lag_bot hyt, ← EReal.coe_toReal (lagrangian_ne_top_of_ne_top hg_prop L hxt yₙ₁)
      (lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L x hy1_nt), EReal.coe_sub_bot]; exact le_top
  have hp := inner_sub_le_toReal_sub_of_mem_strongSubdifferential h_primal hxt
  have hd := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) h_dual hyt
  rw [inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left] at hp
  change (σ : ℝ)⁻¹ * ⟪xₙ - xₙ₁, x - xₙ₁⟫_ℝ - ⟪ybar, L (x - xₙ₁)⟫_ℝ -
      ρ / 2 * ‖x - xₙ₁‖ ^ 2 ≤ (f x).toReal - (f xₙ₁).toReal at hp
  nth_rw 2 [real_inner_comm] at hp; rw [three_point_inner x xₙ xₙ₁] at hp
  rw [innerₗ_apply_apply, real_inner_comm, inner_add_left, real_inner_smul_left] at hd
  change (TauCeti.fenchelConjugate (innerₗ Y) g yₙ₁).toReal +
      ((τ : ℝ)⁻¹ * ⟪yₙ - yₙ₁, y - yₙ₁⟫_ℝ + ⟪L xₙ, y - yₙ₁⟫_ℝ) ≤
    (TauCeti.fenchelConjugate (innerₗ Y) g y).toReal at hd
  rw [three_point_inner y yₙ yₙ₁] at hd
  have hL_id : -⟪L (x - xₙ₁), ybar⟫_ℝ + ⟪L xₙ, y - yₙ₁⟫_ℝ + ⟪L x, yₙ₁⟫_ℝ - ⟪L xₙ₁, y⟫_ℝ =
      ⟪L (xₙ - xₙ₁), y - yₙ₁⟫_ℝ + θ * ⟪L (x - xₙ₁), yₙ - yₙ₁⟫_ℝ := by
    rw [show ybar = yₙ₁ + θ • (yₙ₁ - yₙ) from dualFirstRelax_succ f g L σ τ θ x₀ y₀ n]
    simp only [map_sub, inner_add_right, inner_smul_right, inner_sub_right, inner_sub_left]; ring
  have hy1 := (neg_le_abs _).trans (abs_inner_map_le_sqrt_mul_opNorm hσ hτ L (xₙ - xₙ₁) (y - yₙ₁))
  have hy2 := mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans (abs_inner_map_le_sqrt_mul_opNorm hσ hτ L (x - xₙ₁) (yₙ - yₙ₁))) hθ₀
  rw [lagrangian_of_ne_top g L hxt yₙ₁, lagrangian_of_ne_top g L hx1_nt y,
    ← EReal.coe_toReal hxt (hf_prop.ne_bot x), ← EReal.coe_toReal hx1_nt hx1_nb,
    ← EReal.coe_toReal hyt (hgs_bot y), ← EReal.coe_toReal hy1_nt hy1_nb,
    ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]
  have hσ_ne := NNReal.coe_ne_zero.mpr hσ.ne'; have hτ_ne := NNReal.coe_ne_zero.mpr hτ.ne'
  have hrearr :
      (σ : ℝ)⁻¹ * ((‖x - xₙ₁‖ ^ 2 - ‖x - xₙ‖ ^ 2 + ‖xₙ - xₙ₁‖ ^ 2) / 2) - ρ / 2 * ‖x - xₙ₁‖ ^ 2 +
        (τ : ℝ)⁻¹ * ((‖y - yₙ₁‖ ^ 2 - ‖y - yₙ‖ ^ 2 + ‖yₙ - yₙ₁‖ ^ 2) / 2) -
        (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ *
            (‖xₙ - xₙ₁‖ ^ 2 / (2 * σ) + ‖y - yₙ₁‖ ^ 2 / (2 * τ)) +
          θ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ *
            (‖x - xₙ₁‖ ^ 2 / (2 * σ) + ‖yₙ - yₙ₁‖ ^ 2 / (2 * τ)))) =
      (1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)) * ‖y - yₙ₁‖ ^ 2 -
        1 / (2 * (τ : ℝ)) * ‖y - yₙ‖ ^ 2 +
        (1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)) * ‖yₙ - yₙ₁‖ ^ 2 +
        (1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) *
          ‖x - xₙ₁‖ ^ 2 -
        1 / (2 * (σ : ℝ)) * ‖x - xₙ‖ ^ 2 +
        (1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) * ‖xₙ - xₙ₁‖ ^ 2 := by
    field_simp; ring
  change _ ≤ ((f x).toReal + ⟪L x, yₙ₁⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ Y) g yₙ₁).toReal) -
    ((f xₙ₁).toReal + ⟪L xₙ₁, y⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ Y) g y).toReal)
  linarith

end SubdiffAndEstimation

/-! ### Quadratic recurrence, contraction, geometric decay, and sequence convergence -/

section ConvergenceAux

private lemma le_mul_infDist_sq_of_forall_mem {E : Type*} [PseudoMetricSpace E]
    {S : Set E} (hS : S.Nonempty) {a M : ℝ} (hM : 0 < M) (z : E)
    (h : ∀ s ∈ S, a ≤ M * dist z s ^ 2) : a ≤ M * Metric.infDist z S ^ 2 := by
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans (by positivity)
  have hle : Real.sqrt (a / M) ≤ Metric.infDist z S :=
    (Metric.le_infDist hS).mpr fun s hs ↦
      (Real.sqrt_le_left dist_nonneg).mpr ((div_le_iff₀' hM).mpr (h s hs))
  have hsq : a / M ≤ Metric.infDist z S ^ 2 := by
    simpa [Real.sq_sqrt (div_pos ha hM).le] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  exact (div_le_iff₀' hM).mp hsq

private lemma contractCoeff_pos {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ρ : ℝ} (L : X →L[ℝ] Y) {σ τ : ℝ≥0}
    (hσ : 0 < σ) (hτ : 0 < τ) {θ : ℝ}
    (hstep : (σ : ℝ) * ρ + θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1)
    (hL : Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1) :
    0 < min ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ))) :=
  lt_min (div_pos (sub_pos.mpr hL) (mul_pos two_pos (NNReal.coe_pos.mpr hτ)))
    (div_pos (by linarith) (mul_pos two_pos (NNReal.coe_pos.mpr hσ)))

private lemma contractCoeff_lt_max {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ρ : ℝ} (hρ : 0 ≤ ρ) (L : X →L[ℝ] Y)
    {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ)) :
    min ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
        ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ))) <
      max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) := by
  have hσ_pos := NNReal.coe_pos.mpr hσ; have hτ_pos := NNReal.coe_pos.mpr hτ
  have hsq_nn := mul_nonneg (Real.sqrt_nonneg ((σ : ℝ) * τ)) (norm_nonneg L)
  have hθ_sq_nn : 0 ≤ θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ := by
    rw [mul_assoc]; exact mul_nonneg hθ.1 hsq_nn
  rcases hnondeg with hρ_pos | hL_ne | hστ
  · exact (min_le_right _ _).trans_lt <| lt_of_lt_of_le
      (div_lt_div_of_pos_right (by nlinarith) (by positivity)) (le_max_left _ _)
  · have hL_pos := norm_pos_iff.mpr hL_ne
    have hst_pos := Real.sqrt_pos.mpr (mul_pos hσ_pos hτ_pos)
    exact (min_le_left _ _).trans_lt <| lt_of_lt_of_le
      (div_lt_div_of_pos_right (by nlinarith) (by positivity)) (le_max_right _ _)
  · rcases lt_or_gt_of_ne hστ with hlt | hgt
    · exact (min_le_left _ _).trans_lt <| (div_le_div_of_nonneg_right (by linarith)
        (by positivity)).trans_lt <| (one_div_lt_one_div_of_lt (by positivity)
        (by linarith)).trans_le (le_max_left _ _)
    · exact (min_le_right _ _).trans_lt <| (div_le_div_of_nonneg_right (by nlinarith)
        (by positivity)).trans_lt <| (one_div_lt_one_div_of_lt (by positivity)
        (by linarith)).trans_le (le_max_right _ _)

private lemma min_mul_prod_sq_le {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {a b : ℝ} (p : WithLp 2 (X × Y)) :
    min a b * ‖p‖ ^ 2 ≤ b * ‖p.ofLp.1‖ ^ 2 + a * ‖p.ofLp.2‖ ^ 2 := by
  have hnorm : ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := by
    simpa using WithLp.prod_norm_sq_eq_of_L2 p
  rw [hnorm, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))

end ConvergenceAux

section Convergence

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {ρ : ℝ} {f : X → EReal} {g : Y → EReal}
  (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
  (hf_wc : IsRhoWeaklyConvex ρ f) (hg_prop : TauCeti.IsProper g)
  (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
  (L : X →L[ℝ] Y) {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
  (hstep : (σ : ℝ) * ρ + θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1)
  (hL : Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1)
  {μ : ℝ} (hsharp : IsInfSharpLagrangian (lagrangian f g L) μ)

include hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc hσ hτ hθ hstep hL hsharp

private lemma dualFirst_dist_sq_and_step_recurrence (x₀ : X) (y₀ : Y) (n : ℕ) :
    let z := dualFirstIterates f g L σ τ θ x₀ y₀
    let S := saddlePointSet (lagrangian f g L)
    let A : ℝ := min ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)))
    let c : ℝ := min ((1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)))
    let M : ℝ := max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ)))
    A * Metric.infDist (z (n + 1)) S ^ 2 + μ * Metric.infDist (z (n + 1)) S +
        c * ‖z n - z (n + 1)‖ ^ 2 ≤ M * Metric.infDist (z n) S ^ 2 := by
  intro z S A c M
  have hσ_pos := NNReal.coe_pos.mpr hσ; have hτ_pos := NNReal.coe_pos.mpr hτ
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hσρ : (σ : ℝ) * ρ < 1 := by
    have : 0 ≤ θ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) :=
      mul_nonneg hθ.1 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg L))
    linarith [mul_assoc θ (Real.sqrt ((σ : ℝ) * (τ : ℝ))) ‖L‖]
  have hA_pos : 0 < A := contractCoeff_pos L hσ hτ hstep hL
  have h_dual := dualFirst_dual_subdifferential (f := f) hg_prop hg_conv hg_lsc L σ hτ θ x₀ y₀ n
  have h_primal :=
    dualFirst_primal_strongSubdifferential hf_prop hf_lsc hf_wc g L hσ hσρ τ θ x₀ y₀ n
  have hx1_nt := TauCeti.ne_top_of_mem_strongSubdifferential h_primal
  have hy1_nt := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) h_dual
  refine le_mul_infDist_sq_of_forall_mem hsharp.1 hM_pos (z n) fun s hs ↦ ?_
  have h_est := dualFirst_lagrangian_sub_ge hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc L hσ hτ
    hσρ hθ.1 x₀ y₀ n s.ofLp.1 s.ofLp.2
  dsimp only at h_est
  obtain ⟨hsx, hsy, _, _⟩ :=
    mem_saddlePointSet_lagrangian_effDom hf_prop hg_prop hg_conv hg_lsc L hs
  set u := lagrangian f g L s.ofLp.1 (z (n + 1)).ofLp.2
  set v := lagrangian f g L (z (n + 1)).ofLp.1 s.ofLp.2
  have hu_nb : u ≠ ⊥ := lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L s.ofLp.1 hy1_nt
  have hu_nt : u ≠ ⊤ := lagrangian_ne_top_of_ne_top hg_prop L hsx (z (n + 1)).ofLp.2
  have hv_nb : v ≠ ⊥ := lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L (z (n + 1)).ofLp.1 hsy
  have hv_nt : v ≠ ⊤ := lagrangian_ne_top_of_ne_top hg_prop L hx1_nt s.ofLp.2
  rw [← EReal.coe_toReal hu_nt hu_nb, ← EReal.coe_toReal hv_nt hv_nb, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at h_est
  have h_sharp_s : ((μ * Metric.infDist (z (n + 1)) S : ℝ) : EReal) ≤ v - u :=
    (hsharp.2.2 (z (n + 1))).trans (modGapFun_le (z (n + 1)) hs)
  rw [← EReal.coe_toReal hv_nt hv_nb, ← EReal.coe_toReal hu_nt hu_nb, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at h_sharp_s
  have h_A_sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg
    ((Metric.infDist_le_dist_of_mem (x := z (n + 1)) hs).trans_eq
      (by rw [dist_comm, dist_eq_norm])) 2) hA_pos.le
  have hA_lb : A * ‖s - z (n + 1)‖ ^ 2 ≤ _ := min_mul_prod_sq_le (s - z (n + 1))
  have hc_lb : c * ‖z n - z (n + 1)‖ ^ 2 ≤ _ := min_mul_prod_sq_le (z n - z (n + 1))
  have hM_ub : 1 / (2 * (τ : ℝ)) * ‖s.ofLp.2 - (z n).ofLp.2‖ ^ 2 +
      1 / (2 * (σ : ℝ)) * ‖s.ofLp.1 - (z n).ofLp.1‖ ^ 2 ≤ M * dist (z n) s ^ 2 := by
    rw [dist_comm, dist_eq_norm, show ‖s - z n‖ ^ 2 =
        ‖s.ofLp.1 - (z n).ofLp.1‖ ^ 2 + ‖s.ofLp.2 - (z n).ofLp.2‖ ^ 2 by
      simpa using WithLp.prod_norm_sq_eq_of_L2 (s - z n), mul_add, add_comm (M * _)]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at hA_lb hc_lb
  dsimp only [z] at *; linarith

/-- Quadratic distance recurrence to `saddlePointSet (lagrangian f g L)` under inf-sharpness. -/
theorem dualFirst_dist_sq_recurrence (x₀ : X) (y₀ : Y) (n : ℕ) :
    let z := dualFirstIterates f g L σ τ θ x₀ y₀; let S := saddlePointSet (lagrangian f g L)
    let A : ℝ := min ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)))
    A * Metric.infDist (z (n + 1)) S ^ 2 + μ * Metric.infDist (z (n + 1)) S ≤
      max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) * Metric.infDist (z n) S ^ 2 := by
  have hrec := dualFirst_dist_sq_and_step_recurrence hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
    L hσ hτ hθ hstep hL hsharp x₀ y₀ n
  dsimp only at hrec ⊢
  have hσ_pos := NNReal.coe_pos.mpr hσ; have hτ_pos := NNReal.coe_pos.mpr hτ
  have hθL := (mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg L))
    hθ.2).trans hL.le
  have hterm : 0 ≤ min ((1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ))) *
      ‖dualFirstIterates f g L σ τ θ x₀ y₀ n -
        dualFirstIterates f g L σ τ θ x₀ y₀ (n + 1)‖ ^ 2 :=
    mul_nonneg (le_min (div_nonneg (by rw [mul_assoc]; exact sub_nonneg.mpr hθL) (by positivity))
      (div_nonneg (sub_pos.mpr hL).le (by positivity))) (sq_nonneg _)
  linarith

/-- Invariance of the local ball around `saddlePointSet (lagrangian f g L)` of radius `R`. -/
theorem dualFirst_infDist_le_radius (hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ))
    (x₀ : X) (y₀ : Y) (n : ℕ) :
    let z := dualFirstIterates f g L σ τ θ x₀ y₀; let S := saddlePointSet (lagrangian f g L)
    let A : ℝ := min ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)))
    let R : ℝ := μ / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - A)
    Metric.infDist (z n) S ≤ R → Metric.infDist (z (n + 1)) S ≤ R := by
  intro z S A R hn
  set M : ℝ := max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ)))
  have hA_pos := contractCoeff_pos L hσ hτ hstep hL
  have hAM := contractCoeff_lt_max hf_wc.1 L hσ hτ hθ hnondeg
  have hMA : 0 < M - A := sub_pos.mpr hAM
  have hrec := dualFirst_dist_sq_recurrence hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc L hσ hτ hθ
    hstep hL hsharp x₀ y₀ n
  dsimp only at hrec
  set d₁ := Metric.infDist (z (n + 1)) S
  have hle : A * d₁ ^ 2 + μ * d₁ ≤ A * R ^ 2 + μ * R := hrec.trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg hn 2)
      (hA_pos.trans hAM).le).trans_eq
      (by rw [show μ = (M - A) * R from (mul_div_cancel₀ μ hMA.ne').symm]; ring))
  have hpos : 0 < A * (d₁ + R) + μ := by
    nlinarith [Metric.infDist_nonneg (x := z (n + 1)) (s := S), div_pos hsharp.2.1 hMA,
      hsharp.2.1]
  linarith [nonpos_of_mul_nonpos_left (by linarith : (d₁ - R) * (A * (d₁ + R) + μ) ≤ 0) hpos]

/-- One-step distance monotonicity within the local radius `R`. -/
theorem dualFirst_infDist_succ_le (hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ))
    (x₀ : X) (y₀ : Y) (n : ℕ) :
    let z := dualFirstIterates f g L σ τ θ x₀ y₀; let S := saddlePointSet (lagrangian f g L)
    let R : ℝ := μ / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - min
      ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ))))
    Metric.infDist (z n) S ≤ R → Metric.infDist (z (n + 1)) S ≤ Metric.infDist (z n) S := by
  intro z S R hn
  set A : ℝ := min ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
    ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)))
  set M : ℝ := max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ)))
  have hAM := contractCoeff_lt_max hf_wc.1 L hσ hτ hθ hnondeg
  have hMA : 0 < M - A := sub_pos.mpr hAM
  have hn1 := dualFirst_infDist_le_radius hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc L hσ hτ hθ
    hstep hL hsharp hnondeg x₀ y₀ n hn
  have hrec := dualFirst_dist_sq_recurrence hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc L hσ hτ hθ
    hstep hL hsharp x₀ y₀ n
  dsimp only at hn1 hrec
  set d₀ := Metric.infDist (z n) S; set d₁ := Metric.infDist (z (n + 1)) S
  have hmul : (M - A) * d₁ ≤ μ :=
    (mul_le_mul_of_nonneg_left hn1 hMA.le).trans_eq (mul_div_cancel₀ μ hMA.ne')
  have hsq : d₁ ^ 2 ≤ d₀ ^ 2 := le_of_mul_le_mul_left (le_trans
    (by nlinarith [Metric.infDist_nonneg (x := z (n + 1)) (s := S)]) hrec)
    ((contractCoeff_pos L hσ hτ hstep hL).trans hAM)
  nlinarith [Metric.infDist_nonneg (x := z n) (s := S),
    Metric.infDist_nonneg (x := z (n + 1)) (s := S)]

private lemma dualFirst_infDist_eq_zero_of_zero (hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ))
    (x₀ : X) (y₀ : Y)
    (h0_eq : Metric.infDist (dualFirstIterates f g L σ τ θ x₀ y₀ 0)
      (saddlePointSet (lagrangian f g L)) = 0)
    (h0_le : 0 ≤ μ / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - min
      ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ))))) :
    ∀ n : ℕ, Metric.infDist (dualFirstIterates f g L σ τ θ x₀ y₀ n)
      (saddlePointSet (lagrangian f g L)) = 0 := by
  intro n
  induction n with
  | zero => exact h0_eq
  | succ n ih =>
    exact le_antisymm ((dualFirst_infDist_succ_le hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc L
      hσ hτ hθ hstep hL hsharp hnondeg x₀ y₀ n (ih.symm ▸ h0_le)).trans_eq ih)
      Metric.infDist_nonneg

/-- Geometric decay of squared distance to `saddlePointSet (lagrangian f g L)` when
`0 < dist(z₀, S) < R`. -/
theorem dualFirst_infDist_sq_le_pow (hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ))
    (x₀ : X) (y₀ : Y)
    (h0_pos : 0 < Metric.infDist (dualFirstIterates f g L σ τ θ x₀ y₀ 0)
      (saddlePointSet (lagrangian f g L)))
    (h0 : Metric.infDist (dualFirstIterates f g L σ τ θ x₀ y₀ 0)
        (saddlePointSet (lagrangian f g L)) <
      μ / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - min
        ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
        ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ))))) :
    let z := dualFirstIterates f g L σ τ θ x₀ y₀; let S := saddlePointSet (lagrangian f g L)
    let A : ℝ := min ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)))
    let B : ℝ := max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) / (A + μ / Metric.infDist (z 0) S)
    0 < B ∧ B < 1 ∧ (∀ n : ℕ, Metric.infDist (z n) S ^ 2 ≤ B ^ n * Metric.infDist (z 0) S ^ 2) ∧
      (∀ n : ℕ, 1 ≤ n →
        Metric.infDist (z (n + 1)) S ^ 2 ≤ B ^ (n - 1) * Metric.infDist (z 0) S ^ 2) := by
  intro z S A B
  set M : ℝ := max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ)))
  have hA_pos := contractCoeff_pos L hσ hτ hstep hL
  have hAM := contractCoeff_lt_max hf_wc.1 L hσ hτ hθ hnondeg
  have hden_pos : 0 < A + μ / Metric.infDist (z 0) S := add_pos hA_pos (div_pos hsharp.2.1 h0_pos)
  have hB_pos : 0 < B := div_pos (hA_pos.trans hAM) hden_pos
  have hB_lt : B < 1 := (div_lt_one hden_pos).2 <| by
    linarith [(lt_div_iff₀' h0_pos).2 ((lt_div_iff₀ (sub_pos.mpr hAM)).1 h0)]
  have hmono : ∀ n : ℕ, Metric.infDist (z n) S ≤ Metric.infDist (z 0) S := fun n ↦ by
    induction n with | zero => exact le_rfl | succ n ih => ?_
    exact (dualFirst_infDist_succ_le hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc L hσ hτ hθ
      hstep hL hsharp hnondeg x₀ y₀ n (ih.trans h0.le)).trans ih
  have hstep_sq : ∀ n : ℕ, Metric.infDist (z (n + 1)) S ^ 2 ≤ B * Metric.infDist (z n) S ^ 2 := by
    intro n
    have hrec := dualFirst_dist_sq_recurrence hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
      L hσ hτ hθ hstep hL hsharp x₀ y₀ n
    dsimp only at hrec
    rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := z (n + 1)) (s := S)) with hd1_z | hd1_pos
    · rw [← hd1_z, zero_pow two_ne_zero]; exact mul_nonneg hB_pos.le (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right (add_le_add_right
      (div_le_div_of_nonneg_left hsharp.2.1.le hd1_pos (hmono (n + 1))) A)
      (sq_nonneg (Metric.infDist (z (n + 1)) S))
    have h2 : (A + μ / Metric.infDist (z (n + 1)) S) * Metric.infDist (z (n + 1)) S ^ 2 =
        A * Metric.infDist (z (n + 1)) S ^ 2 + μ * Metric.infDist (z (n + 1)) S := by field_simp
    dsimp only [B]; rw [div_mul_eq_mul_div, le_div_iff₀' hden_pos]; linarith
  have hpow : ∀ n : ℕ, Metric.infDist (z n) S ^ 2 ≤ B ^ n * Metric.infDist (z 0) S ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      exact (hstep_sq n).trans ((mul_le_mul_of_nonneg_left ih hB_pos.le).trans_eq (by ring))
  exact ⟨hB_pos, hB_lt, hpow, fun n _ ↦ (hpow (n + 1)).trans <| mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hB_pos.le hB_lt.le (by omega)) (sq_nonneg _)⟩

/-- Within the local radius `R`, `Metric.infDist (z n) S` converges to `0` as `n → ∞`. -/
theorem dualFirst_infDist_tendsto_zero (hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ))
    (x₀ : X) (y₀ : Y)
    (h0 : Metric.infDist (dualFirstIterates f g L σ τ θ x₀ y₀ 0)
        (saddlePointSet (lagrangian f g L)) <
      μ / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - min
        ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
        ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ))))) :
    Filter.Tendsto (fun n ↦ Metric.infDist (dualFirstIterates f g L σ τ θ x₀ y₀ n)
      (saddlePointSet (lagrangian f g L))) Filter.atTop (𝓝 0) := by
  set z := dualFirstIterates f g L σ τ θ x₀ y₀; set S := saddlePointSet (lagrangian f g L)
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := z 0) (s := S)) with h0_eq | h0_pos
  · exact tendsto_const_nhds.congr fun n ↦ (dualFirst_infDist_eq_zero_of_zero hf_prop hf_lsc hf_wc
      hg_prop hg_conv hg_lsc L hσ hτ hθ hstep hL hsharp hnondeg x₀ y₀ h0_eq.symm (by linarith)
      n).symm
  · obtain ⟨hB_pos, hB_lt, hpow, _⟩ := dualFirst_infDist_sq_le_pow hf_prop hf_lsc hf_wc hg_prop
      hg_conv hg_lsc L hσ hτ hθ hstep hL hsharp hnondeg x₀ y₀ h0_pos h0
    have hsq_lim : Filter.Tendsto (fun n ↦ Metric.infDist (z n) S ^ 2) Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
        simpa [z, zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hB_pos.le hB_lt).mul_const
            (Metric.infDist (z 0) S ^ 2)) (fun n ↦ sq_nonneg _) hpow
    simpa [Real.sqrt_sq Metric.infDist_nonneg] using hsq_lim.sqrt

/-- Step-length quadratic bound by the squared distance to `saddlePointSet (lagrangian f g L)`. -/
theorem dualFirst_step_norm_sq_le (x₀ : X) (y₀ : Y) (n : ℕ) :
    let z := dualFirstIterates f g L σ τ θ x₀ y₀
    let c : ℝ := min ((1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)))
    c * ‖z n - z (n + 1)‖ ^ 2 ≤ max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) *
      Metric.infDist (z n) (saddlePointSet (lagrangian f g L)) ^ 2 := by
  have hrec := dualFirst_dist_sq_and_step_recurrence hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
    L hσ hτ hθ hstep hL hsharp x₀ y₀ n
  dsimp only at hrec ⊢
  linarith [add_nonneg (mul_nonneg (contractCoeff_pos L hσ hτ hstep hL).le
      (sq_nonneg (Metric.infDist (dualFirstIterates f g L σ τ θ x₀ y₀ (n + 1))
        (saddlePointSet (lagrangian f g L)))))
    (mul_nonneg hsharp.2.1.le (Metric.infDist_nonneg (x := dualFirstIterates f g L σ τ θ x₀ y₀
      (n + 1)) (s := saddlePointSet (lagrangian f g L))))]

/-- Within the local radius `R`, `dualFirstIterates` is a Cauchy sequence in
`WithLp 2 (X × Y)`. -/
theorem dualFirst_cauchySeq (hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ))
    (x₀ : X) (y₀ : Y)
    (h0 : Metric.infDist (dualFirstIterates f g L σ τ θ x₀ y₀ 0)
        (saddlePointSet (lagrangian f g L)) <
      μ / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - min
        ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
        ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ))))) :
    CauchySeq (dualFirstIterates f g L σ τ θ x₀ y₀) := by
  set z := dualFirstIterates f g L σ τ θ x₀ y₀; set S := saddlePointSet (lagrangian f g L)
  set c : ℝ := min ((1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
    ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)))
  set M : ℝ := max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ)))
  have hσ_pos := NNReal.coe_pos.mpr hσ; have hτ_pos := NNReal.coe_pos.mpr hτ
  have hc_pos : 0 < c := lt_min (div_pos (sub_pos.mpr <| by
    rw [mul_assoc]; exact (mul_le_of_le_one_left
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg L)) hθ.2).trans_lt hL) (by positivity))
    (div_pos (sub_pos.mpr hL) (by positivity))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := z 0) (s := S)) with h0_eq | h0_pos
  · refine cauchySeq_of_le_geometric (r := 1 / 2) (C := 0) (by norm_num) fun n ↦ ?_
    have hn := dualFirst_step_norm_sq_le hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc L hσ hτ hθ
      hstep hL hsharp x₀ y₀ n
    dsimp only at hn
    rw [dualFirst_infDist_eq_zero_of_zero hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc L hσ hτ hθ
      hstep hL hsharp hnondeg x₀ y₀ h0_eq.symm (by linarith) n, zero_pow two_ne_zero,
      mul_zero] at hn
    rw [dist_eq_norm, sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hn hc_pos) (sq_nonneg _))]; norm_num
  · obtain ⟨hB_pos, hB_lt, hpow, _⟩ := dualFirst_infDist_sq_le_pow hf_prop hf_lsc hf_wc hg_prop
      hg_conv hg_lsc L hσ hτ hθ hstep hL hsharp hnondeg x₀ y₀ h0_pos h0
    set B := M / (min ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ))) +
      μ / Metric.infDist (z 0) S)
    set r := Real.sqrt B; set C := Real.sqrt (M / c) * Metric.infDist (z 0) S
    refine cauchySeq_of_le_geometric (r := r) (C := C)
      (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hB_pos.le hB_lt) fun n ↦ ?_
    have hn := dualFirst_step_norm_sq_le hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc L hσ hτ hθ
      hstep hL hsharp x₀ y₀ n
    dsimp only at hn
    have hsq_le : dist (z n) (z (n + 1)) ^ 2 ≤ (C * r ^ n) ^ 2 := by
      rw [dist_eq_norm]
      have h1 : ‖z n - z (n + 1)‖ ^ 2 ≤ (M / c) * Metric.infDist (z n) S ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos, mul_comm]; exact hn
      refine h1.trans ((mul_le_mul_of_nonneg_left (hpow n)
        (div_nonneg hM_pos.le hc_pos.le)).trans_eq ?_)
      dsimp only [C, r]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hM_pos.le hc_pos.le), ← pow_mul,
        mul_comm n 2, pow_mul, Real.sq_sqrt hB_pos.le]; ring
    exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      Metric.infDist_nonneg) (pow_nonneg (Real.sqrt_nonneg _) n))).2

/-- Strong convergence of `dualFirstIterates` to a saddle point in
`saddlePointSet (lagrangian f g L)` when `Metric.infDist (z 0) S < R`. -/
theorem dualFirst_tendsto_saddlePointSet (hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ))
    (x₀ : X) (y₀ : Y)
    (h0 : Metric.infDist (dualFirstIterates f g L σ τ θ x₀ y₀ 0)
        (saddlePointSet (lagrangian f g L)) <
      μ / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - min
        ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
        ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ))))) :
    ∃ z_star ∈ saddlePointSet (lagrangian f g L),
      Filter.Tendsto (dualFirstIterates f g L σ τ θ x₀ y₀) Filter.atTop (𝓝 z_star) := by
  obtain ⟨z_star, hz_lim⟩ := cauchySeq_tendsto_of_complete <| dualFirst_cauchySeq hf_prop hf_lsc
    hf_wc hg_prop hg_conv hg_lsc L hσ hτ hθ hstep hL hsharp hnondeg x₀ y₀ h0
  have hinf_eq : Metric.infDist z_star (saddlePointSet (lagrangian f g L)) = 0 :=
    tendsto_nhds_unique ((Metric.continuous_infDist_pt
        (saddlePointSet (lagrangian f g L))).continuousAt.tendsto.comp hz_lim)
      (dualFirst_infDist_tendsto_zero hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc L hσ hτ hθ
        hstep hL hsharp hnondeg x₀ y₀ h0)
  have hcl := isClosed_saddlePointSet_lagrangian hf_prop hf_lsc hg_prop hg_conv hg_lsc L
  refine ⟨z_star, by_contra fun h ↦ by linarith [(hcl.notMem_iff_infDist_pos hsharp.1).1 h],
    hz_lim⟩

end Convergence

end

end Papers.arxiv_2410_20977

end
