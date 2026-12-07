module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanqi Hu, Qi Qi, Zhaosong Lu, Tianbao
   Yang, "Single-Loop Stochastic Algorithms for Difference of Max-Structured Weakly Convex
   Functions", arXiv:2405.18577, https://arxiv.org/abs/2405.18577. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18577.SionSaddle

import Mathlib.MeasureTheory.Integral.Prod

/-!
# SMAG Trajectory Measurability and `L^2` Integrability

Finite-history factorization (`smagEval`), domain invariance of the dual iterates (`smagIter_y_mem`,
`smagIter_z_mem`), `L^2(P)` integrability induction for all Algorithm 1 iterates
(`integrable_smagIter_sq`), and integrability of Moreau envelope evaluations
(`integrable_moreauApprox_smagIter`).

## Main declarations

- `finSnocEquiv`, `smagEval`, `smagEval_zero`, `smagEval_succ`, `smagIter_eq_smagEval`
- `smagEval_y_mem`, `smagEval_z_mem`, `smagIter_y_mem`, `smagIter_z_mem`
- `measurable_smagEval`, `aemeasurable_prefix`, `map_smagHistory_prod_eq`,
  `map_smagHistory_succ_eq`
- `integrable_smagEval_sq`, `integrable_smagIter_sq`, `integrable_moreauApprox_smagIter`

## Source correspondence

From `SLDC_arxiv_v3.tex` (`arXiv:2405.18577v4`):
- Algorithm 1 (`\label{algo:1}`, L433--449) trajectory measurability, product-measure
  factorization, and second-moment integrability needed for `\label{lem:2}`,
  and `\label{thm:1_full}`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2405_18577

/-! ### Finite History Evaluator, Measurability, and `L^2` Integrability -/

section SmagMeasurabilityAndL2

private lemma norm_three_sum_sq_le {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    linarith only [norm_add_le (a + b) c, norm_add_le a b]
  have h1 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2 : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
  exact h1.trans h2

/-- Measurable equivalence appending one noise sample to a finite trajectory prefix. -/
@[expose] def finSnocEquiv (t : ℕ) (Ξ : Type*) [MeasurableSpace Ξ] :
    ((Fin t → Ξ) × Ξ) ≃ᵐ (Fin (t + 1) → Ξ) where
  toFun p := Fin.snoc (α := fun _ ↦ Ξ) p.1 p.2
  invFun f := (Fin.init f, f (Fin.last t))
  left_inv p := by ext i <;> simp
  right_inv f := Fin.snoc_init_self f
  measurable_toFun := measurable_pi_iff.2 fun i ↦
    Fin.lastCases
      (by
        change Measurable (fun p : (Fin t → Ξ) × Ξ ↦
          Fin.snoc (α := fun _ ↦ Ξ) p.1 p.2 (Fin.last t))
        simp_rw [Fin.snoc_last]
        exact measurable_snd)
      (fun j ↦ by
        change Measurable (fun p : (Fin t → Ξ) × Ξ ↦
          Fin.snoc (α := fun _ ↦ Ξ) p.1 p.2 j.castSucc)
        simp_rw [Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp measurable_fst)
      i
  measurable_invFun := Measurable.prodMk
    (measurable_pi_iff.2 fun j : Fin t ↦ measurable_pi_apply (Fin.castSucc j))
    (measurable_pi_apply (Fin.last t))

/-- Evaluation of `finSnocEquiv`. -/
@[simp] theorem finSnocEquiv_apply (t : ℕ) {Ξ : Type*} [MeasurableSpace Ξ]
    (p : (Fin t → Ξ) × Ξ) : finSnocEquiv t Ξ p = Fin.snoc (α := fun _ ↦ Ξ) p.1 p.2 := rfl

/-- Deterministic trajectory evaluator for Algorithm 1 (`smagIter`) as a measurable function of
the finite noise prefix `η : Fin t → Ξ`. -/
@[expose] noncomputable def smagEval {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (x₀ xPhi₀ xPsi₀ : Hₓ) (y₀ : Hᵧ) (z₀ : H_z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z) :
    (t : ℕ) → (Fin t → Ξ) → SMAGIterate Hₓ Hᵧ H_z
  | 0, _ => ⟨x₀, xPhi₀, xPsi₀, y₀, z₀, 0⟩
  | t + 1, η => smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ
      (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ t (Fin.init η))
      (η (Fin.last t))

/-- Base value of `smagEval` at `t = 0`. -/
@[simp] theorem smagEval_zero {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (x₀ xPhi₀ xPsi₀ : Hₓ) (y₀ : Hᵧ) (z₀ : H_z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (η : Fin 0 → Ξ) :
    smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ 0 η =
      ⟨x₀, xPhi₀, xPsi₀, y₀, z₀, 0⟩ := rfl

/-- Step recurrence for `smagEval` at `t + 1`. -/
@[simp] theorem smagEval_succ {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (x₀ xPhi₀ xPsi₀ : Hₓ) (y₀ : Hᵧ) (z₀ : H_z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (t : ℕ) (η : Fin (t + 1) → Ξ) :
    smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 1) η =
      smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ
        (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ t (Fin.init η))
        (η (Fin.last t)) := rfl

/-- `smagIter` factors through the finite noise prefix `fun k : Fin t ↦ ξ k.1 ω`. -/
theorem smagIter_eq_smagEval {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (x₀ xPhi₀ xPsi₀ : Hₓ) (y₀ : Hᵧ) (z₀ : H_z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ t ω =
      smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ t
        (fun k : Fin t ↦ ξ k.1 ω) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [smagIter_succ, smagEval_succ, ih]
    rfl

/-- Domain invariance `(smagEval ... t η).y ∈ Y`. -/
theorem smagEval_y_mem {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    {Y : Set Hᵧ} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y) (z₀ : H_z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (t : ℕ) (η : Fin t → Ξ) :
    (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ t η).y ∈ Y := by
  cases t with
  | zero => exact hy₀
  | succ t =>
    rw [smagEval_succ, smagStep_y]
    exact Optimization.metricProj_mem hY_ne hY_closed hY_conv _

/-- Domain invariance `(smagEval ... t η).z ∈ Z`. -/
theorem smagEval_z_mem {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) {Z : Set H_z} (hZ_ne : Z.Nonempty) (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ) (y₀ : Hᵧ) {z₀ : H_z} (hz₀ : z₀ ∈ Z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (t : ℕ) (η : Fin t → Ξ) :
    (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ t η).z ∈ Z := by
  cases t with
  | zero => exact hz₀
  | succ t =>
    rw [smagEval_succ, smagStep_z]
    exact Optimization.metricProj_mem hZ_ne hZ_closed hZ_conv _

/-- Domain invariance `(smagIter ... ξ t ω).y ∈ Y`. -/
theorem smagIter_y_mem {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    {Y : Set Hᵧ} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y) (z₀ : H_z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ t ω).y ∈ Y := by
  rw [smagIter_eq_smagEval]
  exact smagEval_y_mem hY_ne hY_closed hY_conv Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ z₀
    gPhiX gPhiY gPsiX gPsiZ t _

/-- Domain invariance `(smagIter ... ξ t ω).z ∈ Z`. -/
theorem smagIter_z_mem {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) {Z : Set H_z} (hZ_ne : Z.Nonempty) (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ) (y₀ : Hᵧ) {z₀ : H_z} (hz₀ : z₀ ∈ Z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ t ω).z ∈ Z := by
  rw [smagIter_eq_smagEval]
  exact smagEval_z_mem Y hZ_ne hZ_closed hZ_conv γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ hz₀
    gPhiX gPhiY gPsiX gPsiZ t _

/-- Componentwise Borel measurability of `smagEval` at every iteration `t`. -/
theorem measurable_smagEval {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ξ]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (x₀ xPhi₀ xPsi₀ : Hₓ) (y₀ : Hᵧ) (z₀ : H_z)
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    (hgPhiX : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gPhiX p.1.1 p.1.2 p.2))
    (hgPhiY : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gPhiY p.1.1 p.1.2 p.2))
    (hgPsiX : Measurable (fun p : (Hₓ × H_z) × Ξ ↦ gPsiX p.1.1 p.1.2 p.2))
    (hgPsiZ : Measurable (fun p : (Hₓ × H_z) × Ξ ↦ gPsiZ p.1.1 p.1.2 p.2))
    (t : ℕ) :
    let E := smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ t
    Measurable (fun η ↦ (E η).x) ∧
      Measurable (fun η ↦ (E η).xPhi) ∧
      Measurable (fun η ↦ (E η).xPsi) ∧
      Measurable (fun η ↦ (E η).y) ∧
      Measurable (fun η ↦ (E η).z) ∧
      Measurable (fun η ↦ (E η).grad) := by
  induction t with
  | zero => exact ⟨measurable_const, measurable_const, measurable_const,
      measurable_const, measurable_const, measurable_const⟩
  | succ t ih =>
    rcases ih with ⟨hx, hxPhi, hxPsi, hy, hz, _⟩
    have hinit : Measurable (Fin.init : (Fin (t + 1) → Ξ) → Fin t → Ξ) :=
      measurable_pi_iff.2 fun j ↦ measurable_pi_apply (Fin.castSucc j)
    have hlast : Measurable (fun η : Fin (t + 1) → Ξ ↦ η (Fin.last t)) :=
      measurable_pi_apply (Fin.last t)
    have hx' := hx.comp hinit
    have hxPhi' := hxPhi.comp hinit
    have hxPsi' := hxPsi.comp hinit
    have hy' := hy.comp hinit
    have hz' := hz.comp hinit
    have hxPhiNext : Measurable (fun η : Fin (t + 1) → Ξ ↦
        (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 1) η).xPhi) :=
      hxPhi'.sub (measurable_const.smul ((hgPhiX.comp ((hxPhi'.prodMk hy').prodMk hlast)).add
        (measurable_const.smul (hxPhi'.sub hx'))))
    have hyNext : Measurable (fun η : Fin (t + 1) → Ξ ↦
        (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 1) η).y) :=
      (Optimization.continuous_metricProj Y).measurable.comp
        (hy'.add (measurable_const.smul (hgPhiY.comp ((hxPhi'.prodMk hy').prodMk hlast))))
    have hxPsiNext : Measurable (fun η : Fin (t + 1) → Ξ ↦
        (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 1) η).xPsi) :=
      hxPsi'.sub (measurable_const.smul ((hgPsiX.comp ((hxPsi'.prodMk hz').prodMk hlast)).add
        (measurable_const.smul (hxPsi'.sub hx'))))
    have hzNext : Measurable (fun η : Fin (t + 1) → Ξ ↦
        (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 1) η).z) :=
      (Optimization.continuous_metricProj Z).measurable.comp
        (hz'.add (measurable_const.smul (hgPsiZ.comp ((hxPsi'.prodMk hz').prodMk hlast))))
    have hgradNext : Measurable (fun η : Fin (t + 1) → Ξ ↦
        (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 1) η).grad) :=
      (measurable_const.smul (hx'.sub hxPhiNext)).sub
        (measurable_const.smul (hx'.sub hxPsiNext))
    have hxNext : Measurable (fun η : Fin (t + 1) → Ξ ↦
        (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 1) η).x) :=
      hx'.sub (measurable_const.smul hgradNext)
    exact ⟨hxNext, hxPhiNext, hxPsiNext, hyNext, hzNext, hgradNext⟩

/-- A.e. measurability of the finite noise prefix `ω ↦ (k ↦ ξ k.1 ω)`. -/
theorem aemeasurable_prefix {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, AEMeasurable (ξ i) P) (t : ℕ) :
    AEMeasurable (fun ω (k : Fin t) ↦ ξ k.1 ω) P :=
  aemeasurable_pi_iff.2 fun k ↦ hξ k.1

/-- Product-law factorization for `(prefix t, ξ t)` under i.i.d. noise `ξ`. -/
theorem map_smagHistory_prod_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ i, HasLaw (ξ i) ν P) (t : ℕ) :
    P.map (fun ω ↦ (fun k : Fin t ↦ ξ k.1 ω, ξ t ω)) =
      (P.map (fun ω (k : Fin t) ↦ ξ k.1 ω)).prod ν := by
  have hdisj : Disjoint (Finset.range t) ({t} : Finset ℕ) := by simp
  have hind0 := hξ_indep.indepFun_finset₀ (Finset.range t) {t} hdisj
    (fun i ↦ (hξ_law i).aemeasurable)
  let m₁ : (↥(Finset.range t) → Ξ) → (Fin t → Ξ) := fun f k ↦
    f ⟨k.1, Finset.mem_range.2 k.2⟩
  let m₂ : (↥({t} : Finset ℕ) → Ξ) → Ξ := fun g ↦ g ⟨t, Finset.mem_singleton_self t⟩
  have hm₁ : Measurable m₁ := measurable_pi_iff.2 fun k : Fin t ↦
    measurable_pi_apply (⟨k.1, Finset.mem_range.2 k.2⟩ : ↥(Finset.range t))
  have hm₂ : Measurable m₂ :=
    measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ↥({t} : Finset ℕ))
  have hind : IndepFun (fun ω (k : Fin t) ↦ ξ k.1 ω) (ξ t) P := hind0.comp hm₁ hm₂
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map
    (aemeasurable_prefix (fun i ↦ (hξ_law i).aemeasurable) t)
    (hξ_law t).aemeasurable).1 hind
  simpa only [(hξ_law t).map_eq] using hmap

/-- Pushforward law of `prefix (t + 1)` via `finSnocEquiv`. -/
theorem map_smagHistory_succ_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ i, HasLaw (ξ i) ν P) (t : ℕ) :
    P.map (fun ω (k : Fin (t + 1)) ↦ ξ k.1 ω) =
      ((P.map (fun ω (k : Fin t) ↦ ξ k.1 ω)).prod ν).map (finSnocEquiv t Ξ) := by
  have hcomp : (fun ω (k : Fin (t + 1)) ↦ ξ k.1 ω) =
      (finSnocEquiv t Ξ) ∘ (fun ω ↦ (fun k : Fin t ↦ ξ k.1 ω, ξ t ω)) := by
    ext ω k
    refine Fin.lastCases ?_ ?_ k
    · simp [finSnocEquiv_apply]
    · intro j
      simp [finSnocEquiv_apply]
  have hpair_meas : AEMeasurable (fun ω ↦ (fun k : Fin t ↦ ξ k.1 ω, ξ t ω)) P :=
    (aemeasurable_prefix (fun i ↦ (hξ_law i).aemeasurable) t).prodMk (hξ_law t).aemeasurable
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (finSnocEquiv t Ξ).measurable.aemeasurable
      hpair_meas,
    map_smagHistory_prod_eq hξ_indep hξ_law t]

private lemma integrable_smagBranch_succ {Hₓ H_b Ω Ξ S : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    [IsProbabilityMeasure ν] (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ i, HasLaw (ξ i) ν P)
    {B : Set H_b} {M : ℝ} (γ : ℝ≥0) (_hγ : 0 < γ) (η₁ : ℝ)
    (gX : Hₓ → H_b → Ξ → Hₓ)
    (h_int_gX : ∀ x, ∀ b ∈ B, Integrable (fun η ↦ ‖gX x b η‖ ^ 2) ν)
    (h_bd_gX : ∀ x, ∀ b ∈ B, ∫ η, ‖gX x b η‖ ^ 2 ∂ν ≤ M ^ 2)
    (step : S → Ξ → S) (eval : (t : ℕ) → (Fin t → Ξ) → S)
    (heval_succ : ∀ t η, eval (t + 1) η = step (eval t (Fin.init η)) (η (Fin.last t)))
    (projX : S → Hₓ) (projB : S → H_b) (projPrimal : S → Hₓ)
    (hstep_eq : ∀ s η, projX (step s η) =
      projX s - η₁ • (gX (projX s) (projB s) η + (γ : ℝ)⁻¹ • (projX s - projPrimal s)))
    (hB_mem : ∀ t u, projB (eval t u) ∈ B)
    (t : ℕ)
    (hm_succ : Measurable (fun η ↦ projX (eval (t + 1) η)))
    (ih_primal : Integrable (fun u ↦ ‖projPrimal (eval t u)‖ ^ 2)
      (P.map (fun ω (k : Fin t) ↦ ξ k.1 ω)))
    (ih_X : Integrable (fun u ↦ ‖projX (eval t u)‖ ^ 2)
      (P.map (fun ω (k : Fin t) ↦ ξ k.1 ω))) :
    Integrable (fun u ↦ ‖projX (eval (t + 1) u)‖ ^ 2)
      (P.map (fun ω (k : Fin (t + 1)) ↦ ξ k.1 ω)) := by
  set μₜ := P.map (fun ω (k : Fin t) ↦ ξ k.1 ω)
  have : IsProbabilityMeasure μₜ :=
    (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_prefix (fun i ↦ (hξ_law i).aemeasurable) t)).2 ‹_›
  rw [map_smagHistory_succ_eq hξ_indep hξ_law t,
    integrable_map_measure (hm_succ.norm.pow_const 2).aestronglyMeasurable
      (finSnocEquiv t Ξ).measurable.aemeasurable]
  let f : (Fin t → Ξ) × Ξ → ℝ := fun p ↦ ‖projX (step (eval t p.1) p.2)‖ ^ 2
  have hf_eq : (fun p : (Fin t → Ξ) × Ξ ↦ ‖projX (eval (t + 1) (finSnocEquiv t Ξ p))‖ ^ 2) =
      f := by
    ext p
    simp only [f, heval_succ, finSnocEquiv_apply, Fin.init_snoc, Fin.snoc_last]
  dsimp only [Function.comp_def]
  rw [hf_eq]
  have hf_meas : StronglyMeasurable f := by
    rw [← hf_eq]
    exact ((hm_succ.comp (finSnocEquiv t Ξ).measurable).norm.pow_const 2).stronglyMeasurable
  rw [integrable_prod_iff hf_meas.aestronglyMeasurable]
  have hpt : ∀ u η, f (u, η) ≤
      (3 + 6 * (η₁ * (γ : ℝ)⁻¹) ^ 2) * ‖projX (eval t u)‖ ^ 2 +
        6 * (η₁ * (γ : ℝ)⁻¹) ^ 2 * ‖projPrimal (eval t u)‖ ^ 2 +
        3 * η₁ ^ 2 * ‖gX (projX (eval t u)) (projB (eval t u)) η‖ ^ 2 := fun u η ↦ by
    dsimp only [f]
    rw [hstep_eq, smul_add, smul_smul]
    have htri := norm_three_sum_sq_le (projX (eval t u))
      (-(η₁ • gX (projX (eval t u)) (projB (eval t u)) η))
      (-((η₁ * (γ : ℝ)⁻¹) • (projX (eval t u) - projPrimal (eval t u))))
    have hid : projX (eval t u) + (-(η₁ • gX (projX (eval t u)) (projB (eval t u)) η)) +
        (-((η₁ * (γ : ℝ)⁻¹) • (projX (eval t u) - projPrimal (eval t u)))) =
        projX (eval t u) - (η₁ • gX (projX (eval t u)) (projB (eval t u)) η +
          (η₁ * (γ : ℝ)⁻¹) • (projX (eval t u) - projPrimal (eval t u))) := by abel
    rw [hid, norm_neg, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs] at htri
    have hdiff : ‖projX (eval t u) - projPrimal (eval t u)‖ ^ 2 ≤
        2 * ‖projX (eval t u)‖ ^ 2 + 2 * ‖projPrimal (eval t u)‖ ^ 2 := by
      have h := norm_sub_le (projX (eval t u)) (projPrimal (eval t u))
      nlinarith [sq_nonneg (‖projX (eval t u)‖ - ‖projPrimal (eval t u)‖),
        norm_nonneg (projX (eval t u) - projPrimal (eval t u))]
    nlinarith [mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 3 * (η₁ * (γ : ℝ)⁻¹) ^ 2)]
  have hslice_int : ∀ u, Integrable (fun η ↦ f (u, η)) ν := fun u ↦ by
    have hrhs : Integrable (fun η ↦
        (3 + 6 * (η₁ * (γ : ℝ)⁻¹) ^ 2) * ‖projX (eval t u)‖ ^ 2 +
          6 * (η₁ * (γ : ℝ)⁻¹) ^ 2 * ‖projPrimal (eval t u)‖ ^ 2 +
          3 * η₁ ^ 2 * ‖gX (projX (eval t u)) (projB (eval t u)) η‖ ^ 2) ν :=
      (integrable_const _).add
        ((h_int_gX (projX (eval t u)) (projB (eval t u)) (hB_mem t u)).const_mul _)
    exact hrhs.mono' (hf_meas.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun η ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt u η)
  refine ⟨Eventually.of_forall hslice_int, ?_⟩
  have hbd_u : ∀ u, ‖∫ η, ‖f (u, η)‖ ∂ν‖ ≤
      (3 + 6 * (η₁ * (γ : ℝ)⁻¹) ^ 2) * ‖projX (eval t u)‖ ^ 2 +
        6 * (η₁ * (γ : ℝ)⁻¹) ^ 2 * ‖projPrimal (eval t u)‖ ^ 2 +
        3 * η₁ ^ 2 * M ^ 2 := fun u ↦ by
    have hrhs : Integrable (fun η ↦
        (3 + 6 * (η₁ * (γ : ℝ)⁻¹) ^ 2) * ‖projX (eval t u)‖ ^ 2 +
          6 * (η₁ * (γ : ℝ)⁻¹) ^ 2 * ‖projPrimal (eval t u)‖ ^ 2 +
          3 * η₁ ^ 2 * ‖gX (projX (eval t u)) (projB (eval t u)) η‖ ^ 2) ν :=
      (integrable_const _).add
        ((h_int_gX (projX (eval t u)) (projB (eval t u)) (hB_mem t u)).const_mul _)
    have hmono := integral_mono (hslice_int u).norm hrhs fun η ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt u η
    have hsplit : ∫ η, ((3 + 6 * (η₁ * (γ : ℝ)⁻¹) ^ 2) * ‖projX (eval t u)‖ ^ 2 +
        6 * (η₁ * (γ : ℝ)⁻¹) ^ 2 * ‖projPrimal (eval t u)‖ ^ 2 +
        3 * η₁ ^ 2 * ‖gX (projX (eval t u)) (projB (eval t u)) η‖ ^ 2) ∂ν =
        (3 + 6 * (η₁ * (γ : ℝ)⁻¹) ^ 2) * ‖projX (eval t u)‖ ^ 2 +
          6 * (η₁ * (γ : ℝ)⁻¹) ^ 2 * ‖projPrimal (eval t u)‖ ^ 2 +
          3 * η₁ ^ 2 * ∫ η, ‖gX (projX (eval t u)) (projB (eval t u)) η‖ ^ 2 ∂ν := by
      rw [show (fun η ↦ (3 + 6 * (η₁ * (γ : ℝ)⁻¹) ^ 2) * ‖projX (eval t u)‖ ^ 2 +
          6 * (η₁ * (γ : ℝ)⁻¹) ^ 2 * ‖projPrimal (eval t u)‖ ^ 2 +
          3 * η₁ ^ 2 * ‖gX (projX (eval t u)) (projB (eval t u)) η‖ ^ 2) = fun η ↦
          ((3 + 6 * (η₁ * (γ : ℝ)⁻¹) ^ 2) * ‖projX (eval t u)‖ ^ 2 +
          6 * (η₁ * (γ : ℝ)⁻¹) ^ 2 * ‖projPrimal (eval t u)‖ ^ 2) +
          3 * η₁ ^ 2 * ‖gX (projX (eval t u)) (projB (eval t u)) η‖ ^ 2 from funext fun _ ↦ by ring]
      rw [integral_add (integrable_const _)
        ((h_int_gX (projX (eval t u)) (projB (eval t u)) (hB_mem t u)).const_mul _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have hg_le := h_bd_gX (projX (eval t u)) (projB (eval t u)) (hB_mem t u)
    have hnonneg : 0 ≤ ∫ η, ‖f (u, η)‖ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    nlinarith [sq_nonneg η₁]
  have hrhs_mu : Integrable (fun u ↦
      (3 + 6 * (η₁ * (γ : ℝ)⁻¹) ^ 2) * ‖projX (eval t u)‖ ^ 2 +
        6 * (η₁ * (γ : ℝ)⁻¹) ^ 2 * ‖projPrimal (eval t u)‖ ^ 2 +
        3 * η₁ ^ 2 * M ^ 2) μₜ :=
    ((ih_X.const_mul _).add (ih_primal.const_mul _)).add (integrable_const _)
  exact hrhs_mu.mono' (hf_meas.norm.integral_prod_right').aestronglyMeasurable
    (Eventually.of_forall hbd_u)

/-- Second-moment integrability of `smagEval` under the prefix pushforward measure. -/
theorem integrable_smagEval_sq {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (hγ : 0 < γ) (η₀ η₁ : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} {z₀ : H_z}
    (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Z) (t : ℕ) :
    let μ := P.map (fun ω (k : Fin t) ↦ ξ k.1 ω)
    let E := smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ t
    Integrable (fun u ↦ ‖(E u).x‖ ^ 2) μ ∧
      Integrable (fun u ↦ ‖(E u).xPhi‖ ^ 2) μ ∧
      Integrable (fun u ↦ ‖(E u).xPsi‖ ^ 2) μ ∧
      Integrable (fun u ↦ ‖(E u).grad‖ ^ 2) μ := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw (hAss.hξ_law 0)
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  induction t with
  | zero =>
    have : IsProbabilityMeasure (P.map (fun ω (k : Fin 0) ↦ ξ k.1 ω)) :=
      (Measure.isProbabilityMeasure_map_iff
        (aemeasurable_prefix (fun i ↦ (hAss.hξ_law i).aemeasurable) 0)).2 ‹_›
    simp only [smagEval_zero]
    exact ⟨integrable_const _, integrable_const _, integrable_const _, integrable_const _⟩
  | succ t ih =>
    rcases ih with ⟨ihx, ihxPhi, ihxPsi, _⟩
    have hm_t := measurable_smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀
      hAss.h_meas_gPhiX hAss.h_meas_gPhiY hAss.h_meas_gPsiX hAss.h_meas_gPsiZ t
    have hm_succ := measurable_smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀
      hAss.h_meas_gPhiX hAss.h_meas_gPhiY hAss.h_meas_gPsiX hAss.h_meas_gPsiZ (t + 1)
    dsimp only at hm_t hm_succ
    set Eₜ := smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ t
    set Eₛ := smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 1)
    have hxPhi_succ := integrable_smagBranch_succ hAss.hξ_indep hAss.hξ_law γ hγ η₁ gPhiX
      hAss.h_int_gPhiX hAss.h_bd_gPhiX
      (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ)
      (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ)
      (smagEval_succ Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ)
      SMAGIterate.xPhi SMAGIterate.y SMAGIterate.x
      (fun _ _ ↦ rfl)
      (fun k u ↦ smagEval_y_mem hAss.hY_ne hAss.hY_comp.isClosed hAss.hY_conv Z γ η₀ η₁
        x₀ xPhi₀ xPsi₀ hy₀ z₀ gPhiX gPhiY gPsiX gPsiZ k u)
      t hm_succ.2.1 ihx ihxPhi
    have hxPsi_succ := integrable_smagBranch_succ hAss.hξ_indep hAss.hξ_law γ hγ η₁ gPsiX
      hAss.h_int_gPsiX hAss.h_bd_gPsiX
      (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ)
      (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ)
      (smagEval_succ Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ)
      SMAGIterate.xPsi SMAGIterate.z SMAGIterate.x
      (fun _ _ ↦ rfl)
      (fun k u ↦ smagEval_z_mem Y hAss.hZ_ne hAss.hZ_comp.isClosed hAss.hZ_conv γ η₀ η₁
        x₀ xPhi₀ xPsi₀ y₀ hz₀ gPhiX gPhiY gPsiX gPsiZ k u)
      t hm_succ.2.2.1 ihx ihxPsi
    have hgrad_succ : Integrable (fun u ↦ ‖(Eₛ u).grad‖ ^ 2)
        (P.map (fun ω (k : Fin (t + 1)) ↦ ξ k.1 ω)) := by
      have hpt : ∀ u, ‖(Eₛ u).grad‖ ^ 2 ≤
          2 * (γ : ℝ)⁻¹ ^ 2 * ‖(Eₛ u).xPsi‖ ^ 2 + 2 * (γ : ℝ)⁻¹ ^ 2 * ‖(Eₛ u).xPhi‖ ^ 2 := by
        intro u
        have heq : (Eₛ u).grad = (γ : ℝ)⁻¹ • ((Eₛ u).xPsi - (Eₛ u).xPhi) :=
          smagStep_grad_eq Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ _ _
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ'.le), mul_pow]
        have htri := norm_sub_le (Eₛ u).xPsi (Eₛ u).xPhi
        have hsub : ‖(Eₛ u).xPsi - (Eₛ u).xPhi‖ ^ 2 ≤
            2 * ‖(Eₛ u).xPsi‖ ^ 2 + 2 * ‖(Eₛ u).xPhi‖ ^ 2 := by
          nlinarith [sq_nonneg (‖(Eₛ u).xPsi‖ - ‖(Eₛ u).xPhi‖),
            norm_nonneg ((Eₛ u).xPsi - (Eₛ u).xPhi)]
        nlinarith [sq_nonneg (γ : ℝ)⁻¹]
      have hrhs := (hxPsi_succ.const_mul (2 * (γ : ℝ)⁻¹ ^ 2)).add
        (hxPhi_succ.const_mul (2 * (γ : ℝ)⁻¹ ^ 2))
      exact hrhs.mono' (hm_succ.2.2.2.2.2.norm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hpt u)
    have hx_init : Integrable (fun u ↦ ‖(Eₜ (Fin.init u)).x‖ ^ 2)
        (P.map (fun ω (k : Fin (t + 1)) ↦ ξ k.1 ω)) := by
      have hinit : Measurable (Fin.init : (Fin (t + 1) → Ξ) → Fin t → Ξ) :=
        measurable_pi_iff.2 fun j : Fin t ↦ measurable_pi_apply (Fin.castSucc j)
      have hm_t_x : Measurable (fun η ↦ (Eₜ η).x) := hm_t.1
      have hm_init0 := hm_t_x.comp hinit
      have hm_init : Measurable (fun u : Fin (t + 1) → Ξ ↦ ‖(Eₜ (Fin.init u)).x‖ ^ 2) := by
        simpa only [Function.comp_def] using hm_init0.norm.pow_const 2
      rw [map_smagHistory_succ_eq hAss.hξ_indep hAss.hξ_law t,
        integrable_map_measure hm_init.aestronglyMeasurable
          (finSnocEquiv t Ξ).measurable.aemeasurable]
      have hf_eq : (fun p : (Fin t → Ξ) × Ξ ↦ ‖(Eₜ (Fin.init (finSnocEquiv t Ξ p))).x‖ ^ 2) =
          fun p ↦ ‖(Eₜ p.1).x‖ ^ 2 := by
        ext p
        simp only [finSnocEquiv_apply, Fin.init_snoc]
      dsimp only [Function.comp_def]
      rw [hf_eq]
      exact ihx.comp_fst ν
    have hx_succ : Integrable (fun u ↦ ‖(Eₛ u).x‖ ^ 2)
        (P.map (fun ω (k : Fin (t + 1)) ↦ ξ k.1 ω)) := by
      have hpt : ∀ u, ‖(Eₛ u).x‖ ^ 2 ≤
          2 * ‖(Eₜ (Fin.init u)).x‖ ^ 2 + 2 * η₀ ^ 2 * ‖(Eₛ u).grad‖ ^ 2 := fun u ↦ by
        have heq : (Eₛ u).x = (Eₜ (Fin.init u)).x - η₀ • (Eₛ u).grad := rfl
        rw [heq]
        have htri := norm_sub_le (Eₜ (Fin.init u)).x (η₀ • (Eₛ u).grad)
        have h2 : ‖(Eₜ (Fin.init u)).x - η₀ • (Eₛ u).grad‖ ^ 2 ≤
            2 * ‖(Eₜ (Fin.init u)).x‖ ^ 2 + 2 * ‖η₀ • (Eₛ u).grad‖ ^ 2 := by
          nlinarith [sq_nonneg (‖(Eₜ (Fin.init u)).x‖ - ‖η₀ • (Eₛ u).grad‖),
            norm_nonneg ((Eₜ (Fin.init u)).x - η₀ • (Eₛ u).grad)]
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc] at h2
        exact h2
      have hrhs := (hx_init.const_mul 2).add (hgrad_succ.const_mul (2 * η₀ ^ 2))
      exact hrhs.mono' (hm_succ.1.norm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hpt u)
    exact ⟨hx_succ, hxPhi_succ, hxPsi_succ, hgrad_succ⟩

/-- All iterates of `smagIter` (`x`, `xPhi`, `xPsi`, `grad`, and `y`, `z`) have finite second
moments (`L^2(P)`) and are a.e. measurable at every iteration `t : ℕ`. -/
theorem integrable_smagIter_sq {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (hγ : 0 < γ) (η₀ η₁ : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} {z₀ : H_z}
    (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Z) (t : ℕ) :
    let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ t
    Integrable (fun ω ↦ ‖(s ω).x‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖(s ω).xPhi‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖(s ω).xPsi‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖(s ω).grad‖ ^ 2) P ∧
      AEMeasurable (fun ω ↦ (s ω).x) P ∧
      AEMeasurable (fun ω ↦ (s ω).xPhi) P ∧
      AEMeasurable (fun ω ↦ (s ω).xPsi) P ∧
      AEMeasurable (fun ω ↦ (s ω).y) P ∧
      AEMeasurable (fun ω ↦ (s ω).z) P ∧
      AEMeasurable (fun ω ↦ (s ω).grad) P := by
  have hm := measurable_smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀
    hAss.h_meas_gPhiX hAss.h_meas_gPhiY hAss.h_meas_gPsiX hAss.h_meas_gPsiZ t
  have hpref : AEMeasurable (fun ω (k : Fin t) ↦ ξ k.1 ω) P :=
    aemeasurable_prefix (fun i ↦ (hAss.hξ_law i).aemeasurable) t
  have hint := integrable_smagEval_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ t
  have hcomp_eq : ∀ ω, smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ t ω =
      smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ t
        (fun k : Fin t ↦ ξ k.1 ω) :=
    smagIter_eq_smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def, hcomp_eq] using (integrable_map_measure
      (hm.1.norm.pow_const 2).aestronglyMeasurable hpref).1 hint.1
  · simpa only [Function.comp_def, hcomp_eq] using (integrable_map_measure
      (hm.2.1.norm.pow_const 2).aestronglyMeasurable hpref).1 hint.2.1
  · simpa only [Function.comp_def, hcomp_eq] using (integrable_map_measure
      (hm.2.2.1.norm.pow_const 2).aestronglyMeasurable hpref).1 hint.2.2.1
  · simpa only [Function.comp_def, hcomp_eq] using (integrable_map_measure
      (hm.2.2.2.2.2.norm.pow_const 2).aestronglyMeasurable hpref).1 hint.2.2.2
  · simpa only [Function.comp_def, hcomp_eq] using hm.1.comp_aemeasurable hpref
  · simpa only [Function.comp_def, hcomp_eq] using hm.2.1.comp_aemeasurable hpref
  · simpa only [Function.comp_def, hcomp_eq] using hm.2.2.1.comp_aemeasurable hpref
  · simpa only [Function.comp_def, hcomp_eq] using hm.2.2.2.1.comp_aemeasurable hpref
  · simpa only [Function.comp_def, hcomp_eq] using hm.2.2.2.2.1.comp_aemeasurable hpref
  · simpa only [Function.comp_def, hcomp_eq] using hm.2.2.2.2.2.comp_aemeasurable hpref

/-- Integrability of `F_γ(x_t)` along the SMAG trajectory, deduced from `L_F`-smoothness of
`moreauApprox γ Φ Ψ` and `L^2` integrability of `x_t`. -/
theorem integrable_moreauApprox_smagIter {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    (η₀ η₁ : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} {z₀ : H_z}
    (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Z) (t : ℕ) :
    let Φ := dmaxPhi ϕ Y
    let Ψ := dmaxPhi ψ Z
    let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ t
    Integrable (fun ω ↦ moreauApprox γ Φ Ψ (s ω).x) P := by
  dsimp only
  set Φ := dmaxPhi ϕ Y
  set Ψ := dmaxPhi ψ Z
  set s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ t
  have hΦ_cont := continuous_dmaxPhi hAss.hY_ne hAss.hY_comp hAss.hϕ_wc
    (fun u y hy ↦ (hAss.hϕ_derivY u y hy).continuousAt.continuousWithinAt)
  have hΨ_cont := continuous_dmaxPhi hAss.hZ_ne hAss.hZ_comp hAss.hψ_wc
    (fun u z hz ↦ (hAss.hψ_derivZ u z hz).continuousAt.continuousWithinAt)
  have hF := hasLipschitzGrad_moreauApprox_repaired
    (isWeaklyConvex_dmaxPhi hAss.hY_ne hAss.hY_comp hAss.hϕ_wc
      (fun u y hy ↦ (hAss.hϕ_derivY u y hy).continuousAt.continuousWithinAt))
    (isWeaklyConvex_dmaxPhi hAss.hZ_ne hAss.hZ_comp hAss.hψ_wc
      (fun u z hz ↦ (hAss.hψ_derivZ u z hz).continuousAt.continuousWithinAt))
    hΦ_cont hΨ_cont hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγ hγϕ hγψ
  set L_F := ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹ + ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ψ)⁻¹
  set g0 := moreauApproxGrad γ Φ Ψ 0
  have hint_sq := (integrable_smagIter_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ t)
  have hpt : ∀ ω, ‖moreauApprox γ Φ Ψ (s ω).x‖ ≤
      |moreauApprox γ Φ Ψ 0| + ‖g0‖ ^ 2 / 2 + ((1 + L_F) / 2) * ‖(s ω).x‖ ^ 2 := fun ω ↦ by
    have habs := hF.abs_sub_sub_inner_le 0 (s ω).x
    rw [sub_zero] at habs
    have htri : |moreauApprox γ Φ Ψ (s ω).x| ≤
        |moreauApprox γ Φ Ψ 0| + |⟪g0, (s ω).x⟫| + (L_F / 2) * ‖(s ω).x‖ ^ 2 := by
      have h1 := (abs_le.1 habs).1
      have h2 := (abs_le.1 habs).2
      have h3 := le_abs_self (moreauApprox γ Φ Ψ 0)
      have h4 := neg_le_abs (moreauApprox γ Φ Ψ 0)
      have h5 := le_abs_self ⟪g0, (s ω).x⟫
      have h6 := neg_le_abs ⟪g0, (s ω).x⟫
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hcs : |⟪g0, (s ω).x⟫| ≤ ‖g0‖ * ‖(s ω).x‖ := abs_real_inner_le_norm g0 (s ω).x
    have hyoung : ‖g0‖ * ‖(s ω).x‖ ≤ ‖g0‖ ^ 2 / 2 + ‖(s ω).x‖ ^ 2 / 2 := by
      nlinarith [sq_nonneg (‖g0‖ - ‖(s ω).x‖)]
    rw [Real.norm_eq_abs]
    linarith
  have hrhs : Integrable (fun ω ↦
      |moreauApprox γ Φ Ψ 0| + ‖g0‖ ^ 2 / 2 + ((1 + L_F) / 2) * ‖(s ω).x‖ ^ 2) P :=
    (integrable_const _).add (hint_sq.1.const_mul _)
  exact hrhs.mono'
    (hF.continuous.measurable.comp_aemeasurable hint_sq.2.2.2.2.1).aestronglyMeasurable
    (Eventually.of_forall hpt)

end SmagMeasurabilityAndL2

end Papers.arxiv_2405_18577

end
