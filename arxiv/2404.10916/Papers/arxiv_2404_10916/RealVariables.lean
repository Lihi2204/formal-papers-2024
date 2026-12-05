module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On the Li--Zheng
   theorem", arXiv:2404.10916, https://arxiv.org/abs/2404.10916v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_10916/README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.LinearFormPolynomial
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Complex.ContinuousLog.Basic

/-!
# Real-Variable Li--Zheng Theorems

This module formalizes the real-variable results of Gennadiy Feldman's *"On the Li--Zheng
theorem"* (`arXiv:2404.10916`), proved under standard Lean axioms:

1. **Polynomial classification (`lemma_1_1`)**: Continuous solutions of
   $$\sum_{j=1}^{n} \psi_j(a_j u + b_j v) = A(u) + B(v)$$
   on `ℝ` with nonvanishing, pairwise non-proportional coefficient pairs are complex polynomials of
   degree at most `n`.
2. **Real Li--Zheng theorem (`theorem_A_li_zheng`, `theorem_2_1`, `theorem_2_2`)**:
   For four independent real-valued random variables `ξ₀, ξ₁, ξ₂, ξ₃` with nonvanishing
   characteristic functions and `ξ₁ =ᵈ ξ₂`, the joint distribution of the two linear forms
   `realLinearForm₁ a₂ a₃ ξ = ξ₀ + a₂ ξ₁ + a₃ ξ₂` and
   `realLinearForm₂ b₂ b₃ ξ = b₂ ξ₁ + b₃ ξ₂ + ξ₃` uniquely determines the distribution of each
   `ξ_j` up to shift whenever `a₂ b₂ ≠ -a₃ b₃` and `(a₂, b₂) ≠ (-a₃, -b₃)` (equivalently,
   under the three-case coefficient condition `real_coeff_conditions_iff`), including the
   finite-moment formulation (`theorem_A_li_zheng`).
3. **Boundary behavior and Poisson counterexample (`remark_2_3_unique_marginals`,
   `remark_2_3_counterexample`, `remark_2_3_counterexample_exists`)**: When `a₂ b₃ = a₃ b₂` and
   `a₂ = -a₃`, the outer marginals `ξ₀` and `ξ₃` are still uniquely determined, whereas the middle
   marginals `ξ₁, ξ₂` need not be determined up to shift or even up to convolution, as witnessed
   by Poisson distributions and their reflections for arbitrary outer marginals `μ₁, μ₄`.

## Main declarations

* `Papers.arxiv_2404_10916.realLinearForm₁`, `Papers.arxiv_2404_10916.realLinearForm₁_def`,
  `Papers.arxiv_2404_10916.realLinearForm₁_apply`
* `Papers.arxiv_2404_10916.realLinearForm₂`, `Papers.arxiv_2404_10916.realLinearForm₂_def`,
  `Papers.arxiv_2404_10916.realLinearForm₂_apply`
* `Papers.arxiv_2404_10916.lemma_1_1`
* `Papers.arxiv_2404_10916.theorem_A_li_zheng`
* `Papers.arxiv_2404_10916.theorem_2_1`
* `Papers.arxiv_2404_10916.real_coeff_conditions_iff`, `Papers.arxiv_2404_10916.theorem_2_2`
* `Papers.arxiv_2404_10916.remark_2_3_unique_marginals`,
  `Papers.arxiv_2404_10916.remark_2_3_counterexample`,
  `Papers.arxiv_2404_10916.remark_2_3_counterexample_exists`

## Source correspondence

* `main.tex` (`arXiv:2404.10916v1`):
  - Section 1, `\label{le1}` (Lemma 1.1): `lemma_1_1`
  - Section 1, `\begin{A}` (Li--Zheng theorem): `theorem_A_li_zheng`
  - Section 2, `\label{th1}` (Theorem 2.1): `theorem_2_1`
  - Section 2, `\label{th3}` (Theorem 2.2): `real_coeff_conditions_iff`, `theorem_2_2`
  - Section 2, `\label{re1}` (Remark 2.3): `remark_2_3_unique_marginals`,
    `remark_2_3_counterexample`, `remark_2_3_counterexample_exists`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MeasureTheory NNReal Real

namespace Papers.arxiv_2404_10916

section LinearForms

/-- First real linear form `ξ₀ + a₂ * ξ₁ + a₃ * ξ₂` of a 4-tuple of real-valued random
variables. -/
def realLinearForm₁ {Ω : Type*} (a₂ a₃ : ℝ) (ξ : Fin 4 → Ω → ℝ) (ω : Ω) : ℝ :=
  ξ 0 ω + a₂ * ξ 1 ω + a₃ * ξ 2 ω

/-- Definitional equality for `realLinearForm₁`. -/
theorem realLinearForm₁_def {Ω : Type*} (a₂ a₃ : ℝ) (ξ : Fin 4 → Ω → ℝ) :
    realLinearForm₁ a₂ a₃ ξ = fun ω ↦ ξ 0 ω + a₂ * ξ 1 ω + a₃ * ξ 2 ω :=
  rfl

/-- Evaluation of `realLinearForm₁` at an outcome `ω`. -/
@[simp, grind =]
theorem realLinearForm₁_apply {Ω : Type*} (a₂ a₃ : ℝ) (ξ : Fin 4 → Ω → ℝ) (ω : Ω) :
    realLinearForm₁ a₂ a₃ ξ ω = ξ 0 ω + a₂ * ξ 1 ω + a₃ * ξ 2 ω :=
  rfl

/-- Second real linear form `b₂ * ξ₁ + b₃ * ξ₂ + ξ₃` of a 4-tuple of real-valued random
variables. -/
def realLinearForm₂ {Ω : Type*} (b₂ b₃ : ℝ) (ξ : Fin 4 → Ω → ℝ) (ω : Ω) : ℝ :=
  b₂ * ξ 1 ω + b₃ * ξ 2 ω + ξ 3 ω

/-- Definitional equality for `realLinearForm₂`. -/
theorem realLinearForm₂_def {Ω : Type*} (b₂ b₃ : ℝ) (ξ : Fin 4 → Ω → ℝ) :
    realLinearForm₂ b₂ b₃ ξ = fun ω ↦ b₂ * ξ 1 ω + b₃ * ξ 2 ω + ξ 3 ω :=
  rfl

/-- Evaluation of `realLinearForm₂` at an outcome `ω`. -/
@[simp, grind =]
theorem realLinearForm₂_apply {Ω : Type*} (b₂ b₃ : ℝ) (ξ : Fin 4 → Ω → ℝ) (ω : Ω) :
    realLinearForm₂ b₂ b₃ ξ ω = b₂ * ξ 1 ω + b₃ * ξ 2 ω + ξ 3 ω :=
  rfl

end LinearForms

section Lemma11

/-- Continuous complex-valued functions `ψ j : ℝ → ℂ` solving a linear-form functional equation
`∑ j, ψ j (a j * u + b j * v) = A u + B v` with nonvanishing, pairwise non-proportional
coefficient pairs `(a j, b j)` are complex polynomials of degree at most `n` (without requiring
continuity of `A` or `B`). -/
theorem lemma_1_1 {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hdet : ∀ i j, i ≠ j → a i * b j ≠ a j * b i)
    {ψ : Fin n → ℝ → ℂ} {A B : ℝ → ℂ}
    (hψ : ∀ j, Continuous (ψ j))
    (h : ∀ u v : ℝ, ∑ j : Fin n, ψ j (a j * u + b j * v) = A u + B v) :
    ∀ j : Fin n, ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ y : ℝ, ψ j y = P.eval (y : ℂ) :=
  Real.exists_polynomial_natDegree_le_of_sum_linearForm_eq_add ha hb hdet hψ h

end Lemma11

section CharacteristicFunctionHelpers

private lemma aemeasurable_linearForms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (a₂ a₃ b₂ b₃ : ℝ) (ξ : Fin 4 → Ω → ℝ) (hξ : ∀ j, AEMeasurable (ξ j) P) :
    AEMeasurable (fun ω ↦ (realLinearForm₁ a₂ a₃ ξ ω, realLinearForm₂ b₂ b₃ ξ ω)) P := by
  simp only [realLinearForm₁_apply, realLinearForm₂_apply]
  have h0 : AEMeasurable (ξ 0) P := hξ 0
  have h1 : AEMeasurable (ξ 1) P := hξ 1
  have h2 : AEMeasurable (ξ 2) P := hξ 2
  have h3 : AEMeasurable (ξ 3) P := hξ 3
  fun_prop

private lemma charFun_map_toLp_linearForms {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (a₂ a₃ b₂ b₃ : ℝ) (ξ : Fin 4 → Ω → ℝ)
    (hξ_indep : iIndepFun ξ P) (hξ_meas : ∀ j, AEMeasurable (ξ j) P)
    (t : WithLp 2 (ℝ × ℝ)) :
    charFun (P.map (fun ω ↦ WithLp.toLp 2
      (realLinearForm₁ a₂ a₃ ξ ω, realLinearForm₂ b₂ b₃ ξ ω))) t =
      charFun (P.map (ξ 0)) (WithLp.ofLp t).1 *
        charFun (P.map (ξ 1)) (a₂ * (WithLp.ofLp t).1 + b₂ * (WithLp.ofLp t).2) *
        charFun (P.map (ξ 2)) (a₃ * (WithLp.ofLp t).1 + b₃ * (WithLp.ofLp t).2) *
        charFun (P.map (ξ 3)) (WithLp.ofLp t).2 := by
  let u : ℝ := (WithLp.ofLp t).1
  let v : ℝ := (WithLp.ofLp t).2
  let L : Ω → WithLp 2 (ℝ × ℝ) := fun ω ↦
    WithLp.toLp 2 (realLinearForm₁ a₂ a₃ ξ ω, realLinearForm₂ b₂ b₃ ξ ω)
  have hL : AEMeasurable L P :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable.comp_aemeasurable
      (aemeasurable_linearForms a₂ a₃ b₂ b₃ ξ hξ_meas)
  rw [charFun_apply, integral_map hL (by fun_prop)]
  let c : Fin 4 → ℝ := ![u, a₂ * u + b₂ * v, a₃ * u + b₃ * v, v]
  let g : Fin 4 → ℝ → ℂ := fun j x ↦ Complex.exp ((c j * x : ℝ) * Complex.I)
  have hint : (fun ω ↦ Complex.exp (⟪L ω, t⟫_ℝ * Complex.I)) =
      fun ω ↦ ∏ j : Fin 4, g j (ξ j ω) := by
    ext ω
    rw [Fin.prod_univ_four]
    simp only [L, WithLp.prod_inner_apply, Real.inner_apply,
      realLinearForm₁_apply, realLinearForm₂_apply, g, c, ← Complex.exp_add]
    congr 1
    change ((ξ 0 ω + a₂ * ξ 1 ω + a₃ * ξ 2 ω) * u +
      (b₂ * ξ 1 ω + b₃ * ξ 2 ω + ξ 3 ω) * v : ℝ) * Complex.I =
      (u * ξ 0 ω : ℝ) * Complex.I + ((a₂ * u + b₂ * v) * ξ 1 ω : ℝ) * Complex.I +
        ((a₃ * u + b₃ * v) * ξ 2 ω : ℝ) * Complex.I + (v * ξ 3 ω : ℝ) * Complex.I
    push_cast
    ring
  rw [hint, hξ_indep.integral_fun_prod_comp hξ_meas (fun j ↦ by fun_prop), Fin.prod_univ_four]
  have hterm : ∀ j : Fin 4, ∫ ω, g j (ξ j ω) ∂P = charFun (P.map (ξ j)) (c j) := by
    intro j
    rw [charFun_apply_real, integral_map (hξ_meas j) (by fun_prop)]
    simp only [g, Complex.ofReal_mul]
  simp only [hterm, c]
  rfl

private lemma charFun_eq_of_identDistrib_linearForms {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    (a₂ a₃ b₂ b₃ : ℝ) (ξ : Fin 4 → Ω → ℝ) (η : Fin 4 → Ω' → ℝ)
    (hξ_indep : iIndepFun ξ P) (hη_indep : iIndepFun η P')
    (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (hη_meas : ∀ j, AEMeasurable (η j) P')
    (heq : IdentDistrib
      (fun ω ↦ (realLinearForm₁ a₂ a₃ ξ ω, realLinearForm₂ b₂ b₃ ξ ω))
      (fun ω' ↦ (realLinearForm₁ a₂ a₃ η ω', realLinearForm₂ b₂ b₃ η ω')) P P')
    (u v : ℝ) :
    charFun (P.map (ξ 0)) u * charFun (P.map (ξ 1)) (a₂ * u + b₂ * v) *
        charFun (P.map (ξ 2)) (a₃ * u + b₃ * v) * charFun (P.map (ξ 3)) v =
      charFun (P'.map (η 0)) u * charFun (P'.map (η 1)) (a₂ * u + b₂ * v) *
        charFun (P'.map (η 2)) (a₃ * u + b₃ * v) * charFun (P'.map (η 3)) v := by
  have heq_lp := heq.comp (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable
  have hcf := congr_arg (fun μ ↦ charFun μ (WithLp.toLp 2 (u, v))) heq_lp.map_eq
  dsimp only [Function.comp_def] at hcf
  simp only [MeasurableEquiv.coe_toLp] at hcf
  rw [charFun_map_toLp_linearForms P a₂ a₃ b₂ b₃ ξ hξ_indep hξ_meas,
    charFun_map_toLp_linearForms P' a₂ a₃ b₂ b₃ η hη_indep hη_meas] at hcf
  simpa only [WithLp.ofLp_toLp] using hcf

private lemma identDistrib_linearForms_of_charFun_eq {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (a₂ a₃ b₂ b₃ : ℝ) (ξ : Fin 4 → Ω → ℝ) (η : Fin 4 → Ω' → ℝ)
    (hξ_indep : iIndepFun ξ P) (hη_indep : iIndepFun η P')
    (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (hη_meas : ∀ j, AEMeasurable (η j) P')
    (hcf : ∀ u v : ℝ,
      charFun (P.map (ξ 0)) u * charFun (P.map (ξ 1)) (a₂ * u + b₂ * v) *
          charFun (P.map (ξ 2)) (a₃ * u + b₃ * v) * charFun (P.map (ξ 3)) v =
        charFun (P'.map (η 0)) u * charFun (P'.map (η 1)) (a₂ * u + b₂ * v) *
          charFun (P'.map (η 2)) (a₃ * u + b₃ * v) * charFun (P'.map (η 3)) v) :
    IdentDistrib
      (fun ω ↦ (realLinearForm₁ a₂ a₃ ξ ω, realLinearForm₂ b₂ b₃ ξ ω))
      (fun ω' ↦ (realLinearForm₁ a₂ a₃ η ω', realLinearForm₂ b₂ b₃ η ω')) P P' := by
  have hL := aemeasurable_linearForms a₂ a₃ b₂ b₃ ξ hξ_meas
  have hM := aemeasurable_linearForms a₂ a₃ b₂ b₃ η hη_meas
  refine ⟨hL, hM, ?_⟩
  let e := MeasurableEquiv.toLp 2 (ℝ × ℝ)
  have hmap_eq : P.map (e ∘ fun ω ↦
      (realLinearForm₁ a₂ a₃ ξ ω, realLinearForm₂ b₂ b₃ ξ ω)) =
      P'.map (e ∘ fun ω' ↦
        (realLinearForm₁ a₂ a₃ η ω', realLinearForm₂ b₂ b₃ η ω')) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    dsimp only [Function.comp_def, e, MeasurableEquiv.coe_toLp]
    rw [charFun_map_toLp_linearForms P a₂ a₃ b₂ b₃ ξ hξ_indep hξ_meas,
      charFun_map_toLp_linearForms P' a₂ a₃ b₂ b₃ η hη_indep hη_meas]
    exact hcf (WithLp.ofLp t).1 (WithLp.ofLp t).2
  rw [← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hL,
    ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hM] at hmap_eq
  exact e.map_measurableEquiv_injective hmap_eq

end CharacteristicFunctionHelpers

section LogarithmAndFunctionalEquation

private lemma continuous_log_conj {f : ℝ → ℂ} (hf_cont : Continuous f) (hf0 : f 0 = 1)
    (hf_nz : ∀ y, f y ≠ 0) (hf_conj : ∀ y, f (-y) = star (f y)) :
    ∃ ψ : ℝ → ℂ, Continuous ψ ∧ ψ 0 = 0 ∧
      (∀ y, Complex.exp (ψ y) = f y) ∧ (∀ y, ψ (-y) = star (ψ y)) := by
  have hsc : IsSimplyConnected (Set.univ : Set ℝ) :=
    @SimplyConnectedSpace.ofContractible _ _ (convex_univ.contractibleSpace Set.univ_nonempty)
  have himg : (0 : ℂ) ∉ f '' Set.univ := by
    rintro ⟨y, -, hy⟩
    exact hf_nz y hy
  obtain ⟨g, hgc, hg⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hf_cont.continuousOn himg
  have hg_cont : Continuous g := continuousOn_univ.mp hgc
  let ψ : ℝ → ℂ := fun y ↦ g y - g 0
  have hψ_cont : Continuous ψ := hg_cont.sub continuous_const
  have hψ0 : ψ 0 = 0 := sub_self (g 0)
  have hψ_exp : ∀ y, Complex.exp (ψ y) = f y := by
    intro y
    have hy : Complex.exp (g y) = f y := hg (Set.mem_univ y)
    have h0 : Complex.exp (g 0) = 1 := (hg (Set.mem_univ 0)).trans hf0
    simp only [ψ, Complex.exp_sub, hy, h0, div_one]
  refine ⟨ψ, hψ_cont, hψ0, hψ_exp, fun y ↦ ?_⟩
  let h : ℝ → ℂ := fun z ↦ ψ (-z) - star (ψ z)
  have hc : Continuous h := (hψ_cont.comp continuous_neg).sub (continuous_star.comp hψ_cont)
  have hexp_h : ∀ z, Complex.exp (h z) = 1 := by
    intro z
    have hstar : Complex.exp (star (ψ z)) = f (-z) := by
      rw [Complex.star_def, Complex.exp_conj, ← Complex.star_def, hψ_exp z, ← hf_conj z]
    simp only [h, Complex.exp_sub, hψ_exp (-z), hstar, div_self (hf_nz (-z))]
  have hconst := TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one
    (isPreconnected_univ.image h hc.continuousOn)
    (by rintro _ ⟨z, -, rfl⟩; exact hexp_h z)
    (Set.mem_image_of_mem h (Set.mem_univ y))
    (Set.mem_image_of_mem h (Set.mem_univ 0))
  have h0_eq : h 0 = 0 := by simp [h, hψ0]
  exact sub_eq_zero.mp (hconst.trans h0_eq)

private lemma ratio_charFun_props {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ξ : Ω → ℝ} {η : Ω' → ℝ}
    (hξ_nz : ∀ y, charFun (P.map ξ) y ≠ 0) (hη_nz : ∀ y, charFun (P'.map η) y ≠ 0) :
    let f : ℝ → ℂ := fun y ↦ charFun (P'.map η) y / charFun (P.map ξ) y
    Continuous f ∧ f 0 = 1 ∧ (∀ y, f y ≠ 0) ∧ (∀ y, f (-y) = star (f y)) := by
  refine ⟨continuous_charFun.div continuous_charFun hξ_nz, ?_,
    fun y ↦ div_ne_zero (hη_nz y) (hξ_nz y), fun y ↦ ?_⟩
  · simp [charFun_zero]
  · simp only [charFun_neg, Complex.star_def, map_div₀]

private lemma map_eq_map_add_of_exp_eq_linear {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ξ : Ω → ℝ} {η : Ω' → ℝ}
    (hξ_nz : ∀ y, charFun (P.map ξ) y ≠ 0)
    {ψ : ℝ → ℂ} {β : ℂ}
    (hψ_exp : ∀ y, Complex.exp (ψ y) = charFun (P'.map η) y / charFun (P.map ξ) y)
    (hψ_conj : ∀ y, ψ (-y) = star (ψ y))
    (hψ_lin : ∀ y : ℝ, ψ y = β * (y : ℂ)) :
    ∃ α : ℝ, P'.map η = (P.map ξ).map (· + α) := by
  have h1 := hψ_conj 1
  rw [hψ_lin (-1), hψ_lin 1] at h1
  simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one] at h1
  have hre : β.re = 0 := by
    have hre1 := congr_arg Complex.re h1
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre1
    linarith
  let α : ℝ := β.im
  have hβ : β = (α : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre]
    · simp [α]
  refine ⟨α, ?_⟩
  refine Measure.ext_of_charFun (funext fun y ↦ ?_)
  rw [charFun_map_add_const α y, Real.inner_apply]
  have hdiv := hψ_exp y
  rw [eq_div_iff (hξ_nz y)] at hdiv
  rw [← hdiv, mul_comm, hψ_lin y, hβ]
  congr 2
  push_cast
  ring

private lemma linearize_det_ne {a₂ a₃ b₂ b₃ : ℝ}
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hprod : a₂ * b₂ ≠ -a₃ * b₃) (hdet : a₂ * b₃ ≠ a₃ * b₂)
    {ψ₀ ψ₁ ψ₃ : ℝ → ℂ} (hψ₁_cont : Continuous ψ₁)
    (hψ₀_zero : ψ₀ 0 = 0) (hψ₁_zero : ψ₁ 0 = 0) (hψ₃_zero : ψ₃ 0 = 0)
    (heq : ∀ u v : ℝ, ψ₀ u + ψ₁ (a₂ * u + b₂ * v) + ψ₁ (a₃ * u + b₃ * v) + ψ₃ v = 0) :
    ∃ β₁ : ℂ, ∀ y : ℝ, ψ₁ y = β₁ * (y : ℂ) := by
  let a : Fin 2 → ℝ := ![a₂, a₃]
  let b : Fin 2 → ℝ := ![b₂, b₃]
  let ψ' : Fin 2 → ℝ → ℂ := ![ψ₁, ψ₁]
  have ha : ∀ j, a j ≠ 0 := fun j ↦ by fin_cases j <;> assumption
  have hb : ∀ j, b j ≠ 0 := fun j ↦ by fin_cases j <;> assumption
  have hab : ∀ i j, i ≠ j → a i * b j ≠ a j * b i := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdet
    · exact hdet.symm
    · exact absurd rfl hij
  have hψ' : ∀ j, Continuous (ψ' j) := fun j ↦ by fin_cases j <;> exact hψ₁_cont
  have hsum : ∀ u v : ℝ, ∑ j : Fin 2, ψ' j (a j * u + b j * v) = (-ψ₀ u) + (-ψ₃ v) := by
    intro u v
    rw [Fin.sum_univ_two]
    simp only [ψ', a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination heq u v
  obtain ⟨P, hdeg, hP⟩ := lemma_1_1 ha hb hab hψ' hsum 0
  simp only [ψ', Matrix.cons_val_zero] at hP
  let σ₂ : ℂ := P.coeff 2
  let β₁ : ℂ := P.coeff 1
  have hP0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [hψ₁_zero] using (hP 0).symm
  have hquad : ∀ y : ℝ, ψ₁ y = σ₂ * (y : ℂ) ^ 2 + β₁ * (y : ℂ) := by
    intro y
    rw [hP y, P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hP0, σ₂, β₁, pow_zero, pow_one, zero_mul, zero_add, add_comm]
  have h0_expr : ∀ u : ℝ, ψ₀ u = -(ψ₁ (a₂ * u) + ψ₁ (a₃ * u)) := by
    intro u
    have hu := heq u 0
    simp only [mul_zero, add_zero, hψ₃_zero] at hu
    linear_combination hu
  have h3_expr : ∀ v : ℝ, ψ₃ v = -(ψ₁ (b₂ * v) + ψ₁ (b₃ * v)) := by
    intro v
    have hv := heq 0 v
    simp only [mul_zero, zero_add, hψ₀_zero] at hv
    linear_combination hv
  have h11 := heq 1 1
  rw [h0_expr 1, h3_expr 1] at h11
  simp only [hquad] at h11
  push_cast at h11
  have hcross : 2 * σ₂ * ((a₂ * b₂ + a₃ * b₃ : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination h11
  have hne : ((a₂ * b₂ + a₃ * b₃ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    intro hzero
    exact hprod (by linarith)
  have hσ₂ : σ₂ = 0 := by
    rcases mul_eq_zero.mp hcross with h2σ | hne'
    · exact (mul_eq_zero.mp h2σ).resolve_left two_ne_zero
    · exact absurd hne' hne
  refine ⟨β₁, fun y ↦ ?_⟩
  rw [hquad y, hσ₂, zero_mul, zero_add]

private lemma linearize_det_eq {a₂ a₃ b₂ b₃ : ℝ}
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hpair : (a₂, b₂) ≠ (-a₃, -b₃)) (hdet : a₂ * b₃ = a₃ * b₂)
    {ψ₀ ψ₁ ψ₃ : ℝ → ℂ} (hψ₁_cont : Continuous ψ₁)
    (hψ₀_zero : ψ₀ 0 = 0) (hψ₁_zero : ψ₁ 0 = 0) (hψ₃_zero : ψ₃ 0 = 0)
    (heq : ∀ u v : ℝ, ψ₀ u + ψ₁ (a₂ * u + b₂ * v) + ψ₁ (a₃ * u + b₃ * v) + ψ₃ v = 0) :
    ∃ β₁ : ℂ, ∀ y : ℝ, ψ₁ y = β₁ * (y : ℂ) := by
  let c : ℝ := b₂ / a₂
  have hc : c ≠ 0 := div_ne_zero hb₂ ha₂
  have hb₂_eq : b₂ = a₂ * c := (mul_div_cancel₀ b₂ ha₂).symm
  have hb₃_eq : b₃ = a₃ * c := by
    calc b₃ = (a₂ * b₃) / a₂ := (mul_div_cancel_left₀ b₃ ha₂).symm
      _ = (a₃ * b₂) / a₂ := by rw [hdet]
      _ = a₃ * c := by dsimp only [c]; ring
  let φ : ℝ → ℂ := fun y ↦ ψ₁ (a₂ * y) + ψ₁ (a₃ * y)
  have hφ_cont : Continuous φ :=
    (hψ₁_cont.comp (continuous_const.mul continuous_id)).add
      (hψ₁_cont.comp (continuous_const.mul continuous_id))
  have hφ0 : φ 0 = 0 := by simp [φ, hψ₁_zero]
  have hφ_add : ∀ u w : ℝ, φ (u + w) = φ u + φ w := by
    intro u w
    have hu0 := heq u 0
    simp only [mul_zero, add_zero, hψ₃_zero] at hu0
    have hv0 := heq 0 (w / c)
    simp only [mul_zero, zero_add, hψ₀_zero] at hv0
    have huv := heq u (w / c)
    have h1 : a₂ * u + b₂ * (w / c) = a₂ * (u + w) := by
      rw [hb₂_eq, mul_assoc, mul_div_cancel₀ w hc, mul_add]
    have h2 : a₃ * u + b₃ * (w / c) = a₃ * (u + w) := by
      rw [hb₃_eq, mul_assoc, mul_div_cancel₀ w hc, mul_add]
    have h3 : b₂ * (w / c) = a₂ * w := by rw [hb₂_eq, mul_assoc, mul_div_cancel₀ w hc]
    have h4 : b₃ * (w / c) = a₃ * w := by rw [hb₃_eq, mul_assoc, mul_div_cancel₀ w hc]
    rw [h1, h2] at huv
    rw [h3, h4] at hv0
    dsimp only [φ]
    linear_combination huv - hu0 - hv0
  let φHom : ℝ →+ ℂ := ⟨⟨φ, hφ0⟩, hφ_add⟩
  let Lφ : ℝ →L[ℝ] ℂ := φHom.toRealLinearMap hφ_cont
  have hφ_lin : ∀ y : ℝ, φ y = φ 1 * (y : ℂ) := by
    intro y
    have hy : φ y = Lφ (y • (1 : ℝ)) := by simp [Lφ, φHom]
    rw [hy, Lφ.map_smul, Complex.real_smul]
    simp [Lφ, φHom, mul_comm]
  by_cases ha_eq : a₂ = a₃
  · refine ⟨φ 1 / (2 * (a₂ : ℂ)), fun y ↦ ?_⟩
    have h2 : 2 * ψ₁ (a₂ * (y / a₂)) = φ 1 * ((y / a₂ : ℝ) : ℂ) := by
      have hlin := hφ_lin (y / a₂)
      dsimp only [φ] at hlin ⊢
      rw [← ha_eq] at hlin ⊢
      linear_combination hlin
    rw [mul_div_cancel₀ y ha₂] at h2
    have h2a : (2 : ℂ) * (a₂ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha₂)
    rw [div_mul_eq_mul_div, eq_div_iff h2a]
    push_cast at h2 ⊢
    calc ψ₁ y * (2 * (a₂ : ℂ)) = (a₂ : ℂ) * (2 * ψ₁ y) := by ring
      _ = (a₂ : ℂ) * (φ 1 * ((y : ℂ) / (a₂ : ℂ))) := by rw [h2]
      _ = φ 1 * (y : ℂ) := by
          rw [mul_left_comm, mul_div_cancel₀ (y : ℂ) (Complex.ofReal_ne_zero.mpr ha₂)]
  · have ha_sum_ne : a₂ + a₃ ≠ 0 := by
      intro hsum
      have ha_neg : a₂ = -a₃ := eq_neg_of_add_eq_zero_left hsum
      have hb_neg : b₂ = -b₃ := by
        rw [ha_neg] at hdet
        exact mul_left_cancel₀ ha₃ (by linear_combination -hdet)
      exact hpair (Prod.ext ha_neg hb_neg)
    let β₁ : ℂ := φ 1 / ((a₂ + a₃ : ℝ) : ℂ)
    let γ : ℝ → ℂ := fun y ↦ ψ₁ y - β₁ * (y : ℂ)
    have hγ_cont : Continuous γ := hψ₁_cont.sub (continuous_const.mul Complex.continuous_ofReal)
    have hγ0 : γ 0 = 0 := by simp [γ, hψ₁_zero]
    have hγ_eq : ∀ y : ℝ, γ (a₂ * y) + γ (a₃ * y) = 0 := by
      intro y
      have hsum_ne_c : ((a₂ + a₃ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_sum_ne
      dsimp only [γ]
      have hsub : ψ₁ (a₂ * y) - β₁ * ((a₂ * y : ℝ) : ℂ) +
          (ψ₁ (a₃ * y) - β₁ * ((a₃ * y : ℝ) : ℂ)) =
          φ y - β₁ * ((a₂ + a₃ : ℝ) : ℂ) * (y : ℂ) := by
        dsimp only [φ]
        push_cast
        ring
      rw [hsub, div_mul_cancel₀ _ hsum_ne_c, hφ_lin y, sub_self]
    let k : ℝ := a₂ / a₃
    have hk_ne1 : k ≠ 1 := fun hk1 ↦ ha_eq ((div_eq_one_iff_eq ha₃).mp hk1)
    have hk_neneg1 : k ≠ -1 := fun hk1 ↦ ha_sum_ne (by
      have hdiv : a₂ = -a₃ := by
        calc a₂ = k * a₃ := (div_mul_cancel₀ a₂ ha₃).symm
          _ = (-1) * a₃ := by rw [hk1]
          _ = -a₃ := by ring
      linarith)
    have hk_abs_ne1 : |k| ≠ 1 := by
      intro habs
      rcases abs_eq (zero_le_one' ℝ) |>.mp habs with hk1 | hk1
      · exact hk_ne1 hk1
      · exact hk_neneg1 hk1
    let r : ℝ := if |k| < 1 then k else k⁻¹
    have hr_abs : |r| < 1 := by
      dsimp only [r]
      split_ifs with hlt
      · exact hlt
      · have hgt : 1 < |k| := lt_of_le_of_ne (not_lt.mp hlt) hk_abs_ne1.symm
        rw [abs_inv]
        exact inv_lt_one_of_one_lt₀ hgt
    have hγ_step : ∀ y : ℝ, γ y = -γ (r * y) := by
      intro y
      dsimp only [r]
      split_ifs with hlt
      · have hy := hγ_eq (y / a₃)
        have ha2y : a₂ * (y / a₃) = k * y := by dsimp only [k]; ring
        have ha3y : a₃ * (y / a₃) = y := mul_div_cancel₀ y ha₃
        rw [ha2y, ha3y] at hy
        exact eq_neg_of_add_eq_zero_right hy
      · have hy := hγ_eq (y / a₂)
        have ha2y : a₂ * (y / a₂) = y := mul_div_cancel₀ y ha₂
        have ha3y : a₃ * (y / a₂) = k⁻¹ * y := by
          dsimp only [k]
          rw [inv_div]
          ring
        rw [ha2y, ha3y] at hy
        exact eq_neg_of_add_eq_zero_left hy
    have hγ_iter : ∀ (n : ℕ) (y : ℝ), γ y = (-1 : ℂ) ^ n * γ (r ^ n * y) := by
      intro n
      induction n with
      | zero => intro y; simp
      | succ n ih =>
        intro y
        rw [ih y, hγ_step (r ^ n * y)]
        have hr_pow : r * (r ^ n * y) = r ^ (n + 1) * y := by ring
        rw [hr_pow, pow_succ]
        ring
    refine ⟨β₁, fun y ↦ ?_⟩
    have hnorm_eq : ∀ n : ℕ, ‖γ y‖ = ‖γ (r ^ n * y)‖ := by
      intro n
      have hn := congr_arg norm (hγ_iter n y)
      simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using hn
    have htend : Tendsto (fun n : ℕ ↦ ‖γ (r ^ n * y)‖) atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ r ^ n * y) atTop (nhds (0 * y)) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr_abs).mul_const y
      rw [zero_mul] at hpow
      have hcont0 := (continuous_norm.comp hγ_cont).continuousAt.tendsto.comp hpow
      change Tendsto (fun n : ℕ ↦ ‖γ (r ^ n * y)‖) atTop (nhds ‖γ 0‖) at hcont0
      simpa [hγ0] using hcont0
    have hconst_tend : Tendsto (fun _ : ℕ ↦ ‖γ y‖) atTop (nhds 0) := by
      simpa only [← hnorm_eq] using htend
    have hγy : γ y = 0 := norm_eq_zero.mp (tendsto_const_nhds_iff.mp hconst_tend)
    exact sub_eq_zero.mp hγy

private lemma ratio_prod_eq_one {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (a₂ a₃ b₂ b₃ : ℝ)
    (ξ : Fin 4 → Ω → ℝ) (η : Fin 4 → Ω' → ℝ)
    (hξ_nz : ∀ j y, charFun (P.map (ξ j)) y ≠ 0)
    (hcf : ∀ u v : ℝ,
      charFun (P.map (ξ 0)) u * charFun (P.map (ξ 1)) (a₂ * u + b₂ * v) *
          charFun (P.map (ξ 2)) (a₃ * u + b₃ * v) * charFun (P.map (ξ 3)) v =
        charFun (P'.map (η 0)) u * charFun (P'.map (η 1)) (a₂ * u + b₂ * v) *
          charFun (P'.map (η 2)) (a₃ * u + b₃ * v) * charFun (P'.map (η 3)) v)
    (u v : ℝ) :
    (charFun (P'.map (η 0)) u / charFun (P.map (ξ 0)) u) *
      (charFun (P'.map (η 1)) (a₂ * u + b₂ * v) /
        charFun (P.map (ξ 1)) (a₂ * u + b₂ * v)) *
      (charFun (P'.map (η 2)) (a₃ * u + b₃ * v) /
        charFun (P.map (ξ 2)) (a₃ * u + b₃ * v)) *
      (charFun (P'.map (η 3)) v / charFun (P.map (ξ 3)) v) = 1 := by
  have h0 := hξ_nz 0 u
  have h1 := hξ_nz 1 (a₂ * u + b₂ * v)
  have h2 := hξ_nz 2 (a₃ * u + b₃ * v)
  have h3 := hξ_nz 3 v
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3)]
  exact (hcf u v).symm

end LogarithmAndFunctionalEquation

section MainTheorems

/-- Real Li--Zheng theorem without moment assumptions: for four independent real-valued random
variables `ξ 0, ξ 1, ξ 2, ξ 3` with nonvanishing characteristic functions and `ξ 1 =ᵈ ξ 2`, the
joint distribution of `realLinearForm₁ a₂ a₃ ξ` and `realLinearForm₂ b₂ b₃ ξ` uniquely determines
the distributions of all four variables up to shift whenever `a₂, a₃, b₂, b₃ ≠ 0`,
`a₂ * b₂ ≠ -a₃ * b₃`, and `(a₂, b₂) ≠ (-a₃, -b₃)`. -/
theorem theorem_2_1 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (a₂ a₃ b₂ b₃ : ℝ)
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hprod : a₂ * b₂ ≠ -a₃ * b₃) (hpair : (a₂, b₂) ≠ (-a₃, -b₃))
    (ξ : Fin 4 → Ω → ℝ) (η : Fin 4 → Ω' → ℝ)
    (hξ_indep : iIndepFun ξ P) (hη_indep : iIndepFun η P')
    (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (hη_meas : ∀ j, AEMeasurable (η j) P')
    (hξ_nz : ∀ j y, charFun (P.map (ξ j)) y ≠ 0)
    (hη_nz : ∀ j y, charFun (P'.map (η j)) y ≠ 0)
    (hξ_id : IdentDistrib (ξ 1) (ξ 2) P P)
    (hη_id : IdentDistrib (η 1) (η 2) P' P')
    (heq : IdentDistrib
      (fun ω ↦ (realLinearForm₁ a₂ a₃ ξ ω, realLinearForm₂ b₂ b₃ ξ ω))
      (fun ω' ↦ (realLinearForm₁ a₂ a₃ η ω', realLinearForm₂ b₂ b₃ η ω')) P P') :
    ∀ j : Fin 4, ∃ α : ℝ, P'.map (η j) = (P.map (ξ j)).map (· + α) := by
  have hcf := charFun_eq_of_identDistrib_linearForms P P' a₂ a₃ b₂ b₃ ξ η
    hξ_indep hη_indep hξ_meas hη_meas heq
  let f : Fin 4 → ℝ → ℂ := fun j y ↦ charFun (P'.map (η j)) y / charFun (P.map (ξ j)) y
  have hf_props : ∀ j : Fin 4,
      Continuous (f j) ∧ f j 0 = 1 ∧ (∀ y, f j y ≠ 0) ∧ (∀ y, f j (-y) = star (f j y)) :=
    fun j ↦ ratio_charFun_props P P' (hξ_nz j) (hη_nz j)
  have hf12 : f 1 = f 2 := by
    ext y
    simp only [f, hξ_id.map_eq, hη_id.map_eq]
  obtain ⟨ψ₀, hψ₀_cont, hψ₀_zero, hψ₀_exp, hψ₀_conj⟩ :=
    continuous_log_conj (hf_props 0).1 (hf_props 0).2.1 (hf_props 0).2.2.1 (hf_props 0).2.2.2
  obtain ⟨ψ₁, hψ₁_cont, hψ₁_zero, hψ₁_exp, hψ₁_conj⟩ :=
    continuous_log_conj (hf_props 1).1 (hf_props 1).2.1 (hf_props 1).2.2.1 (hf_props 1).2.2.2
  obtain ⟨ψ₃, hψ₃_cont, hψ₃_zero, hψ₃_exp, hψ₃_conj⟩ :=
    continuous_log_conj (hf_props 3).1 (hf_props 3).2.1 (hf_props 3).2.2.1 (hf_props 3).2.2.2
  have hf_prod : ∀ u v : ℝ,
      f 0 u * f 1 (a₂ * u + b₂ * v) * f 1 (a₃ * u + b₃ * v) * f 3 v = 1 := by
    intro u v
    nth_rw 2 [hf12]
    exact ratio_prod_eq_one P P' a₂ a₃ b₂ b₃ ξ η hξ_nz hcf u v
  let Φ : ℝ × ℝ → ℂ := fun uv ↦
    ψ₀ uv.1 + ψ₁ (a₂ * uv.1 + b₂ * uv.2) + ψ₁ (a₃ * uv.1 + b₃ * uv.2) + ψ₃ uv.2
  have hΦ_cont : Continuous Φ := by fun_prop
  have hexp_Φ : ∀ uv : ℝ × ℝ, Complex.exp (Φ uv) = 1 := by
    intro ⟨u, v⟩
    simp only [Φ, Complex.exp_add, hψ₀_exp, hψ₁_exp, hψ₃_exp]
    exact hf_prod u v
  have heq_sum : ∀ u v : ℝ, ψ₀ u + ψ₁ (a₂ * u + b₂ * v) + ψ₁ (a₃ * u + b₃ * v) + ψ₃ v = 0 := by
    intro u v
    have hconst := TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one
      (isPreconnected_univ.image Φ hΦ_cont.continuousOn)
      (by rintro _ ⟨uv, -, rfl⟩; exact hexp_Φ uv)
      (Set.mem_image_of_mem Φ (Set.mem_univ (u, v)))
      (Set.mem_image_of_mem Φ (Set.mem_univ (0, 0)))
    have h00 : Φ (0, 0) = 0 := by simp [Φ, hψ₀_zero, hψ₁_zero, hψ₃_zero]
    exact hconst.trans h00
  have hβ₁ : ∃ β₁ : ℂ, ∀ y : ℝ, ψ₁ y = β₁ * (y : ℂ) := by
    by_cases hdet : a₂ * b₃ = a₃ * b₂
    · exact linearize_det_eq ha₂ ha₃ hb₂ hpair hdet hψ₁_cont hψ₀_zero hψ₁_zero hψ₃_zero heq_sum
    · exact linearize_det_ne ha₂ ha₃ hb₂ hb₃ hprod hdet hψ₁_cont
        hψ₀_zero hψ₁_zero hψ₃_zero heq_sum
  obtain ⟨β₁, hψ₁_lin⟩ := hβ₁
  have hψ₀_lin : ∀ y : ℝ, ψ₀ y = (-(β₁ * ((a₂ + a₃ : ℝ) : ℂ))) * (y : ℂ) := by
    intro y
    have hy := heq_sum y 0
    simp only [mul_zero, add_zero, hψ₃_zero, hψ₁_lin] at hy
    push_cast at hy ⊢
    linear_combination hy
  have hψ₃_lin : ∀ y : ℝ, ψ₃ y = (-(β₁ * ((b₂ + b₃ : ℝ) : ℂ))) * (y : ℂ) := by
    intro y
    have hy := heq_sum 0 y
    simp only [mul_zero, zero_add, hψ₀_zero, hψ₁_lin] at hy
    push_cast at hy ⊢
    linear_combination hy
  intro j
  fin_cases j
  · exact map_eq_map_add_of_exp_eq_linear P P' (hξ_nz 0) hψ₀_exp hψ₀_conj hψ₀_lin
  · exact map_eq_map_add_of_exp_eq_linear P P' (hξ_nz 1) hψ₁_exp hψ₁_conj hψ₁_lin
  · have hψ₂_exp : ∀ y, Complex.exp (ψ₁ y) = charFun (P'.map (η 2)) y / charFun (P.map (ξ 2)) y :=
      fun y ↦ (hψ₁_exp y).trans (congr_fun hf12 y)
    exact map_eq_map_add_of_exp_eq_linear P P' (hξ_nz 2) hψ₂_exp hψ₁_conj hψ₁_lin
  · exact map_eq_map_add_of_exp_eq_linear P P' (hξ_nz 3) hψ₃_exp hψ₃_conj hψ₃_lin

private lemma mul_ne_neg_mul_of_cross_eq {a₂ a₃ b₂ b₃ : ℝ}
    (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) (hdet : a₂ * b₃ = a₃ * b₂) :
    a₂ * b₂ ≠ -a₃ * b₃ := by
  intro h
  have hsq : (a₂ ^ 2 + a₃ ^ 2) * b₂ = 0 := by linear_combination a₂ * h - a₃ * hdet
  have hpos : 0 < a₂ ^ 2 + a₃ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha₂) (sq_nonneg a₃)
  exact mul_ne_zero hpos.ne' hb₂ hsq

/-- Equivalence between the compact non-degeneracy conditions `a₂ * b₂ ≠ -a₃ * b₃ ∧ (a₂, b₂) ≠
(-a₃, -b₃)` and the three-case coefficient condition for nonzero real numbers `a₂, a₃, b₂, b₃`. -/
theorem real_coeff_conditions_iff {a₂ a₃ b₂ b₃ : ℝ}
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) :
    (a₂ * b₂ ≠ -a₃ * b₃ ∧ (a₂, b₂) ≠ (-a₃, -b₃)) ↔
      (a₂ * b₃ ≠ a₃ * b₂ ∧ a₂ * b₂ ≠ -a₃ * b₃) ∨
        (a₂ * b₃ = a₃ * b₂ ∧ |a₂| ≠ |a₃|) ∨
        (a₂ * b₃ = a₃ * b₂ ∧ a₂ = a₃) := by
  constructor
  · rintro ⟨hprod, hpair⟩
    by_cases hdet : a₂ * b₃ = a₃ * b₂
    · by_cases habs : |a₂| = |a₃|
      · rcases abs_eq_abs.mp habs with ha_eq | ha_neg
        · exact Or.inr (Or.inr ⟨hdet, ha_eq⟩)
        · exfalso
          have hb_neg : b₂ = -b₃ := by
            rw [ha_neg] at hdet
            exact mul_left_cancel₀ ha₃ (by linear_combination -hdet)
          exact hpair (Prod.ext ha_neg hb_neg)
      · exact Or.inr (Or.inl ⟨hdet, habs⟩)
    · exact Or.inl ⟨hdet, hprod⟩
  · rintro (⟨hdet, hprod⟩ | ⟨hdet, habs⟩ | ⟨hdet, ha_eq⟩)
    · refine ⟨hprod, fun hpair ↦ ?_⟩
      obtain ⟨ha_neg, hb_neg⟩ := Prod.mk.inj hpair
      exact hdet (by linear_combination b₃ * ha_neg - a₃ * hb_neg)
    · refine ⟨mul_ne_neg_mul_of_cross_eq ha₂ hb₂ hdet, fun hpair ↦ ?_⟩
      obtain ⟨ha_neg, -⟩ := Prod.mk.inj hpair
      exact habs (by rw [ha_neg, abs_neg])
    · refine ⟨mul_ne_neg_mul_of_cross_eq ha₂ hb₂ hdet, fun hpair ↦ ?_⟩
      obtain ⟨-, hb_neg⟩ := Prod.mk.inj hpair
      have hb_eq : b₂ = b₃ := by
        rw [ha_eq] at hdet
        exact (mul_left_cancel₀ ha₃ hdet).symm
      exact hb₃ (by linarith)

/-- Three-case reformulation of the real Li--Zheng theorem without moment assumptions. -/
theorem theorem_2_2 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (a₂ a₃ b₂ b₃ : ℝ)
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hcond : (a₂ * b₃ ≠ a₃ * b₂ ∧ a₂ * b₂ ≠ -a₃ * b₃) ∨
      (a₂ * b₃ = a₃ * b₂ ∧ |a₂| ≠ |a₃|) ∨
      (a₂ * b₃ = a₃ * b₂ ∧ a₂ = a₃))
    (ξ : Fin 4 → Ω → ℝ) (η : Fin 4 → Ω' → ℝ)
    (hξ_indep : iIndepFun ξ P) (hη_indep : iIndepFun η P')
    (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (hη_meas : ∀ j, AEMeasurable (η j) P')
    (hξ_nz : ∀ j y, charFun (P.map (ξ j)) y ≠ 0)
    (hη_nz : ∀ j y, charFun (P'.map (η j)) y ≠ 0)
    (hξ_id : IdentDistrib (ξ 1) (ξ 2) P P)
    (hη_id : IdentDistrib (η 1) (η 2) P' P')
    (heq : IdentDistrib
      (fun ω ↦ (realLinearForm₁ a₂ a₃ ξ ω, realLinearForm₂ b₂ b₃ ξ ω))
      (fun ω' ↦ (realLinearForm₁ a₂ a₃ η ω', realLinearForm₂ b₂ b₃ η ω')) P P') :
    ∀ j : Fin 4, ∃ α : ℝ, P'.map (η j) = (P.map (ξ j)).map (· + α) := by
  obtain ⟨hprod, hpair⟩ := (real_coeff_conditions_iff ha₂ ha₃ hb₂ hb₃).mpr hcond
  exact theorem_2_1 P P' a₂ a₃ b₂ b₃ ha₂ ha₃ hb₂ hb₃ hprod hpair
    ξ η hξ_indep hη_indep hξ_meas hη_meas hξ_nz hη_nz hξ_id hη_id heq

private lemma charFun_linearForm_fst_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c₁ c₂ : ℝ) (ξ : Fin 4 → Ω → ℝ)
    (hξ_indep : iIndepFun ξ P) (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (t : ℝ) :
    charFun (P.map (fun ω ↦ ξ 0 ω + c₁ * ξ 1 ω + c₂ * ξ 2 ω)) t =
      charFun (P.map (ξ 0)) t * charFun (P.map (ξ 1)) (c₁ * t) *
        charFun (P.map (ξ 2)) (c₂ * t) := by
  have hL : AEMeasurable (fun ω ↦ ξ 0 ω + c₁ * ξ 1 ω + c₂ * ξ 2 ω) P :=
    ((hξ_meas 0).add (aemeasurable_const.mul (hξ_meas 1))).add
      (aemeasurable_const.mul (hξ_meas 2))
  rw [charFun_apply_real, integral_map hL (by fun_prop)]
  let w : Fin 4 → ℝ := ![t, c₁ * t, c₂ * t, 0]
  let g : Fin 4 → ℝ → ℂ := fun j x ↦ Complex.exp ((w j * x : ℝ) * Complex.I)
  have hint : (fun ω ↦ Complex.exp ((t : ℂ) * ((ξ 0 ω + c₁ * ξ 1 ω + c₂ * ξ 2 ω : ℝ) : ℂ) *
      Complex.I)) = fun ω ↦ ∏ j : Fin 4, g j (ξ j ω) := by
    ext ω
    rw [Fin.prod_univ_four]
    simp only [g, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      Complex.ofReal_zero, Complex.exp_zero, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hint, hξ_indep.integral_fun_prod_comp hξ_meas (fun j ↦ by fun_prop), Fin.prod_univ_four]
  have hterm : ∀ j : Fin 4, ∫ ω, g j (ξ j ω) ∂P = charFun (P.map (ξ j)) (w j) := fun j ↦ by
    rw [charFun_apply_real, integral_map (hξ_meas j) (by fun_prop)]
    simp only [g, Complex.ofReal_mul]
  have hterm3 : ∫ ω, g 3 (ξ 3 ω) ∂P = 1 := by simp [g, w]
  rw [hterm 0, hterm 1, hterm 2, hterm3, mul_one]
  rfl

private lemma charFun_linearForm_snd_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (d₁ d₂ : ℝ) (ξ : Fin 4 → Ω → ℝ)
    (hξ_indep : iIndepFun ξ P) (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (t : ℝ) :
    charFun (P.map (fun ω ↦ ξ 3 ω + d₁ * ξ 1 ω + d₂ * ξ 2 ω)) t =
      charFun (P.map (ξ 1)) (d₁ * t) * charFun (P.map (ξ 2)) (d₂ * t) *
        charFun (P.map (ξ 3)) t := by
  have hL : AEMeasurable (fun ω ↦ ξ 3 ω + d₁ * ξ 1 ω + d₂ * ξ 2 ω) P :=
    ((hξ_meas 3).add (aemeasurable_const.mul (hξ_meas 1))).add
      (aemeasurable_const.mul (hξ_meas 2))
  rw [charFun_apply_real, integral_map hL (by fun_prop)]
  let w : Fin 4 → ℝ := ![0, d₁ * t, d₂ * t, t]
  let g : Fin 4 → ℝ → ℂ := fun j x ↦ Complex.exp ((w j * x : ℝ) * Complex.I)
  have hint : (fun ω ↦ Complex.exp ((t : ℂ) * ((ξ 3 ω + d₁ * ξ 1 ω + d₂ * ξ 2 ω : ℝ) : ℂ) *
      Complex.I)) = fun ω ↦ ∏ j : Fin 4, g j (ξ j ω) := by
    ext ω
    rw [Fin.prod_univ_four]
    simp only [g, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      Complex.ofReal_zero, Complex.exp_zero, one_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hint, hξ_indep.integral_fun_prod_comp hξ_meas (fun j ↦ by fun_prop), Fin.prod_univ_four]
  have hterm : ∀ j : Fin 4, ∫ ω, g j (ξ j ω) ∂P = charFun (P.map (ξ j)) (w j) := fun j ↦ by
    rw [charFun_apply_real, integral_map (hξ_meas j) (by fun_prop)]
    simp only [g, Complex.ofReal_mul]
  have hterm0 : ∫ ω, g 0 (ξ 0 ω) ∂P = 1 := by simp [g, w]
  rw [hterm0, hterm 1, hterm 2, hterm 3, one_mul]
  rfl

private lemma charFun_ne_zero_of_linearForms {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ξ : Fin 4 → Ω → ℝ) (hξ_indep : iIndepFun ξ P) (hξ_meas : ∀ j, AEMeasurable (ξ j) P)
    (hU_nz : ∀ y : ℝ, charFun (P.map (fun ω ↦ ξ 0 ω + a * ξ 1 ω + b * ξ 2 ω)) y ≠ 0)
    (hV_nz : ∀ y : ℝ, charFun (P.map (fun ω ↦ ξ 3 ω + c * ξ 1 ω + d * ξ 2 ω)) y ≠ 0) :
    ∀ j y, charFun (P.map (ξ j)) y ≠ 0 := by
  intro j y
  fin_cases j
  · have h := hU_nz y
    rw [charFun_linearForm_fst_eq P a b ξ hξ_indep hξ_meas y] at h
    exact left_ne_zero_of_mul (left_ne_zero_of_mul h)
  · have h := hU_nz (y / a)
    rw [charFun_linearForm_fst_eq P a b ξ hξ_indep hξ_meas (y / a), mul_div_cancel₀ y ha] at h
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
  · have h := hU_nz (y / b)
    rw [charFun_linearForm_fst_eq P a b ξ hξ_indep hξ_meas (y / b), mul_div_cancel₀ y hb] at h
    exact right_ne_zero_of_mul h
  · have h := hV_nz y
    rw [charFun_linearForm_snd_eq P c d ξ hξ_indep hξ_meas y] at h
    exact right_ne_zero_of_mul h

/-- Classical Li--Zheng theorem with finite first and second moments (`MemLp ... 2`): for four
independent real-valued random variables `X, Y, Z₁, Z₂` with finite second (and hence first)
moments and `Z₁ =ᵈ Z₂`, if `a, b, c, d ≠ 0` satisfy `a * c ≠ -b * d` and `(a, c) ≠ (-b, -d)` and
the linear combinations `U = X + a * Z₁ + b * Z₂` and `V = Y + c * Z₁ + d * Z₂` have
nowhere-vanishing characteristic functions, then the joint distribution of `(U, V)` uniquely
determines the distributions of `X`, `Y`, `Z₁`, and `Z₂` up to shift. -/
theorem theorem_A_li_zheng {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hac : a * c ≠ -b * d) (hpairs : (a, c) ≠ (-b, -d))
    (X Z₁ Z₂ Y : Ω → ℝ) (X' Z₁' Z₂' Y' : Ω' → ℝ)
    (h_indep : iIndepFun ![X, Z₁, Z₂, Y] P)
    (h_indep' : iIndepFun ![X', Z₁', Z₂', Y'] P')
    (hX_mem : MemLp X 2 P) (hZ₁_mem : MemLp Z₁ 2 P)
    (hZ₂_mem : MemLp Z₂ 2 P) (hY_mem : MemLp Y 2 P)
    (hX'_mem : MemLp X' 2 P') (hZ₁'_mem : MemLp Z₁' 2 P')
    (hZ₂'_mem : MemLp Z₂' 2 P') (hY'_mem : MemLp Y' 2 P')
    (hU_nz : ∀ y : ℝ, charFun (P.map (fun ω ↦ X ω + a * Z₁ ω + b * Z₂ ω)) y ≠ 0)
    (hV_nz : ∀ y : ℝ, charFun (P.map (fun ω ↦ Y ω + c * Z₁ ω + d * Z₂ ω)) y ≠ 0)
    (hZ_id : IdentDistrib Z₁ Z₂ P P)
    (hZ'_id : IdentDistrib Z₁' Z₂' P' P')
    (heq : IdentDistrib
      (fun ω ↦ (X ω + a * Z₁ ω + b * Z₂ ω, Y ω + c * Z₁ ω + d * Z₂ ω))
      (fun ω' ↦ (X' ω' + a * Z₁' ω' + b * Z₂' ω', Y' ω' + c * Z₁' ω' + d * Z₂' ω')) P P') :
    (∃ α : ℝ, P'.map X' = (P.map X).map (· + α)) ∧
    (∃ α : ℝ, P'.map Y' = (P.map Y).map (· + α)) ∧
    (∃ α : ℝ, P'.map Z₁' = (P.map Z₁).map (· + α)) ∧
    (∃ α : ℝ, P'.map Z₂' = (P.map Z₂).map (· + α)) := by
  let ξ : Fin 4 → Ω → ℝ := ![X, Z₁, Z₂, Y]
  let η : Fin 4 → Ω' → ℝ := ![X', Z₁', Z₂', Y']
  have hξ_meas : ∀ j, AEMeasurable (ξ j) P := fun j ↦ by
    fin_cases j
    · exact hX_mem.aestronglyMeasurable.aemeasurable
    · exact hZ₁_mem.aestronglyMeasurable.aemeasurable
    · exact hZ₂_mem.aestronglyMeasurable.aemeasurable
    · exact hY_mem.aestronglyMeasurable.aemeasurable
  have hη_meas : ∀ j, AEMeasurable (η j) P' := fun j ↦ by
    fin_cases j
    · exact hX'_mem.aestronglyMeasurable.aemeasurable
    · exact hZ₁'_mem.aestronglyMeasurable.aemeasurable
    · exact hZ₂'_mem.aestronglyMeasurable.aemeasurable
    · exact hY'_mem.aestronglyMeasurable.aemeasurable
  have hξ_nz : ∀ j y, charFun (P.map (ξ j)) y ≠ 0 :=
    charFun_ne_zero_of_linearForms P ha hb ξ h_indep hξ_meas hU_nz hV_nz
  have hmapU : P'.map (fun ω' ↦ X' ω' + a * Z₁' ω' + b * Z₂' ω') =
      P.map (fun ω ↦ X ω + a * Z₁ ω + b * Z₂ ω) :=
    (heq.comp measurable_fst).map_eq.symm
  have hmapV : P'.map (fun ω' ↦ Y' ω' + c * Z₁' ω' + d * Z₂' ω') =
      P.map (fun ω ↦ Y ω + c * Z₁ ω + d * Z₂ ω) :=
    (heq.comp measurable_snd).map_eq.symm
  have hU'_nz : ∀ y : ℝ, charFun (P'.map (fun ω' ↦ X' ω' + a * Z₁' ω' + b * Z₂' ω')) y ≠ 0 :=
    fun y ↦ hmapU ▸ hU_nz y
  have hV'_nz : ∀ y : ℝ, charFun (P'.map (fun ω' ↦ Y' ω' + c * Z₁' ω' + d * Z₂' ω')) y ≠ 0 :=
    fun y ↦ hmapV ▸ hV_nz y
  have hη_nz : ∀ j y, charFun (P'.map (η j)) y ≠ 0 :=
    charFun_ne_zero_of_linearForms P' ha hb η h_indep' hη_meas hU'_nz hV'_nz
  have hf_eq : (fun ω ↦ (X ω + a * Z₁ ω + b * Z₂ ω, Y ω + c * Z₁ ω + d * Z₂ ω)) =
      fun ω ↦ (realLinearForm₁ a b ξ ω, realLinearForm₂ c d ξ ω) := by
    ext ω
    · simp [realLinearForm₁_apply, ξ]
    · simp [realLinearForm₂_apply, ξ]
      ring
  have hg_eq : (fun ω' ↦ (X' ω' + a * Z₁' ω' + b * Z₂' ω', Y' ω' + c * Z₁' ω' + d * Z₂' ω')) =
      fun ω' ↦ (realLinearForm₁ a b η ω', realLinearForm₂ c d η ω') := by
    ext ω'
    · simp [realLinearForm₁_apply, η]
    · simp [realLinearForm₂_apply, η]
      ring
  have heq_forms : IdentDistrib
      (fun ω ↦ (realLinearForm₁ a b ξ ω, realLinearForm₂ c d ξ ω))
      (fun ω' ↦ (realLinearForm₁ a b η ω', realLinearForm₂ c d η ω')) P P' := by
    rwa [hf_eq, hg_eq] at heq
  have hres := theorem_2_1 P P' a b c d ha hb hc hd hac hpairs
    ξ η h_indep h_indep' hξ_meas hη_meas hξ_nz hη_nz hZ_id hZ'_id heq_forms
  exact ⟨hres 0, hres 3, hres 1, hres 2⟩

end MainTheorems

section Remark23

/-- In the boundary case `a₂ * b₃ = a₃ * b₂` and `a₂ = -a₃`, the joint distribution of
`(realLinearForm₁ a₂ a₃ ξ, realLinearForm₂ b₂ b₃ ξ)` still uniquely determines the outer
marginal distributions `P.map (ξ 0)` and `P.map (ξ 3)` without shift. -/
theorem remark_2_3_unique_marginals {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (a₂ a₃ b₂ b₃ : ℝ)
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hdet : a₂ * b₃ = a₃ * b₂) (hneg : a₂ = -a₃)
    (ξ : Fin 4 → Ω → ℝ) (η : Fin 4 → Ω' → ℝ)
    (hξ_indep : iIndepFun ξ P) (hη_indep : iIndepFun η P')
    (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (hη_meas : ∀ j, AEMeasurable (η j) P')
    (hξ_nz : ∀ j y, charFun (P.map (ξ j)) y ≠ 0)
    (hη_nz : ∀ j y, charFun (P'.map (η j)) y ≠ 0)
    (hξ_id : IdentDistrib (ξ 1) (ξ 2) P P)
    (hη_id : IdentDistrib (η 1) (η 2) P' P')
    (heq : IdentDistrib
      (fun ω ↦ (realLinearForm₁ a₂ a₃ ξ ω, realLinearForm₂ b₂ b₃ ξ ω))
      (fun ω' ↦ (realLinearForm₁ a₂ a₃ η ω', realLinearForm₂ b₂ b₃ η ω')) P P') :
    P'.map (η 0) = P.map (ξ 0) ∧ P'.map (η 3) = P.map (ξ 3) := by
  have hcf := charFun_eq_of_identDistrib_linearForms P P' a₂ a₃ b₂ b₃ ξ η
    hξ_indep hη_indep hξ_meas hη_meas heq
  let f : Fin 4 → ℝ → ℂ := fun j y ↦ charFun (P'.map (η j)) y / charFun (P.map (ξ j)) y
  have hf_props : ∀ j : Fin 4,
      Continuous (f j) ∧ f j 0 = 1 ∧ (∀ y, f j y ≠ 0) ∧ (∀ y, f j (-y) = star (f j y)) :=
    fun j ↦ ratio_charFun_props P P' (hξ_nz j) (hη_nz j)
  have hf12 : f 1 = f 2 := by
    ext y
    simp only [f, hξ_id.map_eq, hη_id.map_eq]
  have hb_div : b₂ / b₃ = -1 := by
    rw [div_eq_iff hb₃, neg_one_mul]
    have hsum : a₃ * (b₂ + b₃) = 0 := by linear_combination -hdet + b₃ * hneg
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum).resolve_left ha₃)
  have hb_neg : b₃ = -b₂ := by
    rw [div_eq_iff hb₃] at hb_div
    linarith
  let c : ℝ := b₂ / a₂
  have hc : c ≠ 0 := div_ne_zero hb₂ ha₂
  have hb₂_eq : b₂ = a₂ * c := (mul_div_cancel₀ b₂ ha₂).symm
  let g : ℝ → ℝ := fun z ↦ Complex.normSq (f 1 (a₂ * z))
  have hg_pos : ∀ z : ℝ, 0 < g z :=
    fun z ↦ Complex.normSq_pos.mpr ((hf_props 1).2.2.1 (a₂ * z))
  have hg_cont : Continuous g :=
    Complex.continuous_normSq.comp ((hf_props 1).1.comp (continuous_const.mul continuous_id))
  have hg_even : ∀ z : ℝ, g (-z) = g z := by
    intro z
    dsimp only [g]
    rw [mul_neg, (hf_props 1).2.2.2 (a₂ * z), Complex.star_def, Complex.normSq_conj]
  have hmain : ∀ u v : ℝ, f 0 u * (g (u + c * v) : ℂ) * f 3 v = 1 := by
    intro u v
    have hprod : f 0 u * f 1 (a₂ * u + b₂ * v) * f 2 (a₃ * u + b₃ * v) * f 3 v = 1 :=
      ratio_prod_eq_one P P' a₂ a₃ b₂ b₃ ξ η hξ_nz hcf u v
    have h1 : a₂ * u + b₂ * v = a₂ * (u + c * v) := by rw [hb₂_eq]; ring
    have h2 : a₃ * u + b₃ * v = -(a₂ * (u + c * v)) := by rw [hb_neg, hb₂_eq, hneg]; ring
    rw [← hf12, h1, h2, (hf_props 1).2.2.2 (a₂ * (u + c * v)), Complex.star_def,
      mul_assoc (f 0 u), Complex.mul_conj] at hprod
    exact hprod
  have hf0_eq : ∀ u : ℝ, f 0 u = (g u : ℂ)⁻¹ := by
    intro u
    have hu := hmain u 0
    simp only [mul_zero, add_zero, (hf_props 3).2.1, mul_one] at hu
    exact eq_inv_of_mul_eq_one_left hu
  have hf3_eq : ∀ w : ℝ, f 3 (w / c) = (g w : ℂ)⁻¹ := by
    intro w
    have hw := hmain 0 (w / c)
    simp only [zero_add, mul_div_cancel₀ w hc, (hf_props 0).2.1, one_mul] at hw
    exact eq_inv_of_mul_eq_one_right hw
  have hg_mul : ∀ u w : ℝ, g (u + w) = g u * g w := by
    intro u w
    have huw := hmain u (w / c)
    rw [mul_div_cancel₀ w hc, hf0_eq u, hf3_eq w] at huw
    have hgu : (g u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hg_pos u).ne'
    have hgw : (g w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hg_pos w).ne'
    have hcomplex : (g (u + w) : ℂ) = (g u * g w : ℂ) := by
      calc (g (u + w) : ℂ) = (g u : ℂ) * ((g u : ℂ)⁻¹ * (g (u + w) : ℂ) * (g w : ℂ)⁻¹) *
            (g w : ℂ) := by field_simp [hgu, hgw]
        _ = (g u : ℂ) * 1 * (g w : ℂ) := by rw [huw]
        _ = (g u * g w : ℂ) := by ring
    exact Complex.ofReal_injective (by push_cast; exact hcomplex)
  let h : ℝ → ℝ := fun z ↦ Real.log (g z)
  have hh_cont : Continuous h := hg_cont.log (fun z ↦ (hg_pos z).ne')
  have hh0 : h 0 = 0 := by
    have hg0 : g 0 = 1 := by
      have h00 := hmain 0 0
      simp only [mul_zero, add_zero, (hf_props 0).2.1, (hf_props 3).2.1, one_mul, mul_one] at h00
      exact Complex.ofReal_injective (by simpa using h00)
    simp [h, hg0]
  have hh_add : ∀ u w : ℝ, h (u + w) = h u + h w :=
    fun u w ↦ by simp only [h, hg_mul u w, Real.log_mul (hg_pos u).ne' (hg_pos w).ne']
  let hHom : ℝ →+ ℝ := ⟨⟨h, hh0⟩, hh_add⟩
  let Lh : ℝ →L[ℝ] ℝ := hHom.toRealLinearMap hh_cont
  have hh_lin : ∀ z : ℝ, h z = z * h 1 := by
    intro z
    have hz : h z = Lh (z • (1 : ℝ)) := by simp [Lh, hHom]
    rw [hz, Lh.map_smul, smul_eq_mul]
    rfl
  have hh1 : h 1 = 0 := by
    have hev : h (-1) = h 1 := by simp [h, hg_even 1]
    rw [hh_lin (-1)] at hev
    linarith
  have hg_one : ∀ z : ℝ, g z = 1 := by
    intro z
    have hhz : h z = 0 := by rw [hh_lin z, hh1, mul_zero]
    exact (Real.log_eq_zero.mp hhz).resolve_left (hg_pos z).ne' |>.resolve_right
      (by linarith [hg_pos z])
  refine ⟨Measure.ext_of_charFun (funext fun u ↦ ?_), Measure.ext_of_charFun (funext fun v ↦ ?_)⟩
  · have hu : f 0 u = 1 := by rw [hf0_eq u, hg_one u]; simp
    exact (div_eq_one_iff_eq (hξ_nz 0 u)).mp hu
  · have hv : f 3 v = 1 := by
      have hvc : v = (c * v) / c := (mul_div_cancel_left₀ v hc).symm
      rw [hvc, hf3_eq (c * v), hg_one (c * v)]
      simp
    exact (div_eq_one_iff_eq (hξ_nz 3 v)).mp hv

private lemma conv_eq_zero_imp {ρ₁ ρ₂ : Measure ℝ}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {s : Set ℝ} (hs : MeasurableSet s) (hzero : (ρ₁ ∗ ρ₂) s = 0) :
    ∃ y : ℝ, ∀ x₀ : ℝ, y + x₀ ∈ s → ρ₁ {x₀} = 0 := by
  have hcomm : (ρ₂ ∗ ρ₁) s = 0 := by rwa [Measure.conv_comm]
  rw [← lintegral_indicator_one hs, Measure.lintegral_conv (measurable_one.indicator hs)] at hcomm
  let F : ℝ → ℝ≥0∞ := fun y ↦ ∫⁻ x, s.indicator (1 : ℝ → ℝ≥0∞) (y + x) ∂ρ₁
  have hF_meas : Measurable F :=
    Measurable.lintegral_prod_right
      (f := fun y x ↦ s.indicator (1 : ℝ → ℝ≥0∞) (y + x))
      ((measurable_one.indicator hs).comp measurable_add)
  have hae : F =ᵐ[ρ₂] 0 := (lintegral_eq_zero_iff hF_meas).mp hcomm
  obtain ⟨y, hy⟩ := hae.exists
  refine ⟨y, fun x₀ hx₀ ↦ ?_⟩
  have hset : F y = ρ₁ ((y + ·) ⁻¹' s) := by
    dsimp only [F]
    have hind : (fun x ↦ s.indicator (1 : ℝ → ℝ≥0∞) (y + x)) =
        ((y + ·) ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) := by
      ext x
      by_cases hx : y + x ∈ s <;> simp [hx]
    rw [hind, lintegral_indicator_one (hs.preimage (measurable_const_add y))]
  have hle : ρ₁ {x₀} ≤ ρ₁ ((y + ·) ⁻¹' s) :=
    measure_mono (Set.singleton_subset_iff.mpr hx₀)
  rw [← hset, hy] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Counterexample in the boundary case `a₂ * b₃ = a₃ * b₂` and `a₂ = -a₃`: for any nonzero
real coefficients satisfying these two equations and any outer probability distributions `μ₁, μ₄` on
`ℝ` with nowhere-vanishing characteristic functions, there exist independent random variables `ξ`
and `η` on `Fin 4 → ℝ` with outer marginals `μ₁, μ₄`, nowhere-vanishing characteristic functions,
`ξ 1 =ᵈ ξ 2`, `η 1 =ᵈ η 2`, and `(realLinearForm₁ a₂ a₃ ξ, realLinearForm₂ b₂ b₃ ξ) =ᵈ
(realLinearForm₁ a₂ a₃ η, realLinearForm₂ b₂ b₃ η)`, while `η 1` is neither a shift of `ξ 1` nor
related to `ξ 1` by convolution with any probability measure. -/
theorem remark_2_3_counterexample {a₂ a₃ b₂ b₃ : ℝ}
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hdet : a₂ * b₃ = a₃ * b₂) (hneg : a₂ = -a₃)
    (μ₁ μ₄ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₄]
    (hμ₁_nz : ∀ y : ℝ, charFun μ₁ y ≠ 0) (hμ₄_nz : ∀ y : ℝ, charFun μ₄ y ≠ 0) :
    ∃ (P P' : Measure (Fin 4 → ℝ)) (ξ η : Fin 4 → (Fin 4 → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      IsProbabilityMeasure P' ∧
      iIndepFun ξ P ∧
      iIndepFun η P' ∧
      (∀ j, AEMeasurable (ξ j) P) ∧
      (∀ j, AEMeasurable (η j) P') ∧
      P.map (ξ 0) = μ₁ ∧
      P.map (ξ 3) = μ₄ ∧
      P'.map (η 0) = μ₁ ∧
      P'.map (η 3) = μ₄ ∧
      (∀ j y, charFun (P.map (ξ j)) y ≠ 0) ∧
      (∀ j y, charFun (P'.map (η j)) y ≠ 0) ∧
      IdentDistrib (ξ 1) (ξ 2) P P ∧
      IdentDistrib (η 1) (η 2) P' P' ∧
      IdentDistrib
        (fun ω ↦ (realLinearForm₁ a₂ a₃ ξ ω, realLinearForm₂ b₂ b₃ ξ ω))
        (fun ω' ↦ (realLinearForm₁ a₂ a₃ η ω', realLinearForm₂ b₂ b₃ η ω')) P P' ∧
      (¬ ∃ α : ℝ, P'.map (η 1) = (P.map (ξ 1)).map (· + α)) ∧
      (¬ ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
        (P'.map (η 1) = P.map (ξ 1) ∗ ρ ∨ P.map (ξ 1) = P'.map (η 1) ∗ ρ)) := by
  let μ : Measure ℝ := (poissonMeasure 1).map (Nat.cast : ℕ → ℝ)
  let ν : Measure ℝ := μ.map (fun x : ℝ ↦ -x)
  let m : Fin 4 → Measure ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => μ₁
    | ⟨1, _⟩ => μ
    | ⟨2, _⟩ => μ
    | ⟨3, _⟩ => μ₄
  let m' : Fin 4 → Measure ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => μ₁
    | ⟨1, _⟩ => ν
    | ⟨2, _⟩ => ν
    | ⟨3, _⟩ => μ₄
  have hm0 : m 0 = μ₁ := rfl
  have hm1 : m 1 = μ := rfl
  have hm2 : m 2 = μ := rfl
  have hm3 : m 3 = μ₄ := rfl
  have hm'0 : m' 0 = μ₁ := rfl
  have hm'1 : m' 1 = ν := rfl
  have hm'2 : m' 2 = ν := rfl
  have hm'3 : m' 3 = μ₄ := rfl
  have hm_prob : ∀ i : Fin 4, IsProbabilityMeasure (m i) := by
    intro i
    fin_cases i <;> dsimp only [m] <;> infer_instance
  have hm'_prob : ∀ i : Fin 4, IsProbabilityMeasure (m' i) := by
    intro i
    fin_cases i <;> dsimp only [m'] <;> infer_instance
  let P : Measure (Fin 4 → ℝ) := Measure.pi m
  let P' : Measure (Fin 4 → ℝ) := Measure.pi m'
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hP'_prob : IsProbabilityMeasure P' := inferInstance
  let ξ : Fin 4 → (Fin 4 → ℝ) → ℝ := fun j ω ↦ ω j
  let η : Fin 4 → (Fin 4 → ℝ) → ℝ := fun j ω ↦ ω j
  have hξ_indep : iIndepFun ξ P :=
    iIndepFun_pi (X := fun (_ : Fin 4) (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)
  have hη_indep : iIndepFun η P' :=
    iIndepFun_pi (X := fun (_ : Fin 4) (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)
  have hξ_meas : ∀ j, AEMeasurable (ξ j) P := fun j ↦ (measurable_pi_apply j).aemeasurable
  have hη_meas : ∀ j, AEMeasurable (η j) P' := fun j ↦ (measurable_pi_apply j).aemeasurable
  have hP_map : ∀ j : Fin 4, P.map (ξ j) = m j :=
    fun j ↦ (measurePreserving_eval m j).map_eq
  have hP'_map : ∀ j : Fin 4, P'.map (η j) = m' j :=
    fun j ↦ (measurePreserving_eval m' j).map_eq
  have hcf_μ : ∀ y : ℝ, charFun μ y ≠ 0 := by
    intro y
    rw [charFun_map_cast_poissonMeasure 1 y]
    exact Complex.exp_ne_zero _
  have hcf_ν : ∀ y : ℝ, charFun ν y = charFun μ (-y) := by
    intro y
    have hneg_mul : (fun x : ℝ ↦ -x) = ((-1 : ℝ) * ·) := by ext x; ring
    rw [show ν = μ.map (fun x : ℝ ↦ -x) from rfl, hneg_mul, charFun_map_mul (-1) y, neg_one_mul]
  have hcf_ν_nz : ∀ y : ℝ, charFun ν y ≠ 0 := fun y ↦ by rw [hcf_ν y]; exact hcf_μ (-y)
  have hξ_nz : ∀ j y, charFun (P.map (ξ j)) y ≠ 0 := by
    intro j y
    rw [hP_map j]
    fin_cases j
    · exact hμ₁_nz y
    · exact hcf_μ y
    · exact hcf_μ y
    · exact hμ₄_nz y
  have hη_nz : ∀ j y, charFun (P'.map (η j)) y ≠ 0 := by
    intro j y
    rw [hP'_map j]
    fin_cases j
    · exact hμ₁_nz y
    · exact hcf_ν_nz y
    · exact hcf_ν_nz y
    · exact hμ₄_nz y
  have hξ_id : IdentDistrib (ξ 1) (ξ 2) P P :=
    ⟨hξ_meas 1, hξ_meas 2, by rw [hP_map 1, hP_map 2]⟩
  have hη_id : IdentDistrib (η 1) (η 2) P' P' :=
    ⟨hη_meas 1, hη_meas 2, by rw [hP'_map 1, hP'_map 2]⟩
  have ha_inv : a₃ / a₂ = -1 := (div_eq_iff ha₂).mpr (by linear_combination hneg)
  have hb_div : b₂ / b₃ = -1 := by
    rw [div_eq_iff hb₃, neg_one_mul]
    have hsum : a₃ * (b₂ + b₃) = 0 := by linear_combination -hdet + b₃ * hneg
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum).resolve_left ha₃)
  have hb_inv : b₃ / b₂ = -1 := by
    rw [← inv_div b₂ b₃, hb_div, inv_neg, inv_one]
  have heq_forms : IdentDistrib
      (fun ω ↦ (realLinearForm₁ a₂ a₃ ξ ω, realLinearForm₂ b₂ b₃ ξ ω))
      (fun ω' ↦ (realLinearForm₁ a₂ a₃ η ω', realLinearForm₂ b₂ b₃ η ω')) P P' := by
    refine identDistrib_linearForms_of_charFun_eq P P' a₂ a₃ b₂ b₃ ξ η
      hξ_indep hη_indep hξ_meas hη_meas fun u v ↦ ?_
    rw [hP_map 0, hP_map 1, hP_map 2, hP_map 3,
      hP'_map 0, hP'_map 1, hP'_map 2, hP'_map 3]
    change charFun μ₁ u * charFun μ (a₂ * u + b₂ * v) * charFun μ (a₃ * u + b₃ * v) *
        charFun μ₄ v =
      charFun μ₁ u * charFun ν (a₂ * u + b₂ * v) * charFun ν (a₃ * u + b₃ * v) * charFun μ₄ v
    rw [hcf_ν, hcf_ν]
    have hlin : a₃ * u + b₃ * v = -(a₂ * u + b₂ * v) := by
      calc a₃ * u + b₃ * v
          = (a₃ / a₂) * (a₂ * u) + (b₃ / b₂) * (b₂ * v) := by
            rw [← mul_assoc (a₃ / a₂), div_mul_cancel₀ _ ha₂,
              ← mul_assoc (b₃ / b₂), div_mul_cancel₀ _ hb₂]
        _ = (-1) * (a₂ * u) + (-1) * (b₂ * v) := by rw [ha_inv, hb_inv]
        _ = -(a₂ * u + b₂ * v) := by ring
    rw [hlin, neg_neg]
    ring
  have hμ_atom : ∀ n : ℕ, 0 < μ {(n : ℝ)} := by
    intro n
    rw [show μ = (poissonMeasure 1).map (Nat.cast : ℕ → ℝ) from rfl,
      Measure.map_apply measurable_from_top (measurableSet_singleton (n : ℝ))]
    have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {(n : ℝ)} = {n} := by
      ext m
      simp
    rw [hpre, poissonMeasure_singleton 1 n, ENNReal.ofReal_pos]
    positivity
  have hμ_neg_zero : μ (Set.Iio (0 : ℝ)) = 0 := by
    rw [show μ = (poissonMeasure 1).map (Nat.cast : ℕ → ℝ) from rfl,
      Measure.map_apply measurable_from_top measurableSet_Iio]
    have hempty : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = ∅ := by
      ext n
      simp
    rw [hempty, measure_empty]
  have hν_pos_zero : ν (Set.Ioi (0 : ℝ)) = 0 := by
    rw [show ν = μ.map (fun x : ℝ ↦ -x) from rfl,
      Measure.map_apply measurable_neg measurableSet_Ioi]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x
      simp
    rw [hpre, hμ_neg_zero]
  have hnot_conv : ¬ ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      (P'.map (η 1) = P.map (ξ 1) ∗ ρ ∨ P.map (ξ 1) = P'.map (η 1) ∗ ρ) := by
    rintro ⟨ρ, hρ_prob, hconv | hconv⟩
    · rw [hP'_map 1, hP_map 1] at hconv
      have hzero : (μ ∗ ρ) (Set.Ioi (0 : ℝ)) = 0 := by rw [← hconv]; exact hν_pos_zero
      obtain ⟨y, hy⟩ := conv_eq_zero_imp measurableSet_Ioi hzero
      obtain ⟨n, hn⟩ := exists_nat_gt (-y)
      have hpos : y + (n : ℝ) ∈ Set.Ioi (0 : ℝ) := by simp; linarith
      exact (hμ_atom n).ne' (hy (n : ℝ) hpos)
    · rw [hP'_map 1, hP_map 1] at hconv
      have hzero : (ν ∗ ρ) (Set.Iio (0 : ℝ)) = 0 := by rw [← hconv]; exact hμ_neg_zero
      obtain ⟨y, hy⟩ := conv_eq_zero_imp measurableSet_Iio hzero
      obtain ⟨n, hn⟩ := exists_nat_gt y
      have hneg_mem : y + (-(n : ℝ)) ∈ Set.Iio (0 : ℝ) := by simp; linarith
      have hν_atom : 0 < ν {-(n : ℝ)} := by
        rw [show ν = μ.map (fun x : ℝ ↦ -x) from rfl,
          Measure.map_apply measurable_neg (measurableSet_singleton (-(n : ℝ)))]
        have hpre : (fun x : ℝ ↦ -x) ⁻¹' {-(n : ℝ)} = {(n : ℝ)} := by
          ext x
          simp
        rw [hpre]
        exact hμ_atom n
      exact hν_atom.ne' (hy (-(n : ℝ)) hneg_mem)
  have hnot_shift : ¬ ∃ α : ℝ, P'.map (η 1) = (P.map (ξ 1)).map (· + α) := by
    rintro ⟨α, hα⟩
    refine hnot_conv ⟨Measure.dirac α, Measure.dirac.isProbabilityMeasure, Or.inl ?_⟩
    rw [Measure.conv_dirac]
    exact hα
  exact ⟨P, P', ξ, η, hP_prob, hP'_prob, hξ_indep, hη_indep, hξ_meas, hη_meas,
    (hP_map 0).trans hm0, (hP_map 3).trans hm3, (hP'_map 0).trans hm'0, (hP'_map 3).trans hm'3,
    hξ_nz, hη_nz, hξ_id, hη_id, heq_forms, hnot_shift, hnot_conv⟩

/-- Existential boundary counterexample in the case `a₂ * b₃ = a₃ * b₂` and `a₂ = -a₃` using
unit-rate Poisson outer marginals. -/
theorem remark_2_3_counterexample_exists {a₂ a₃ b₂ b₃ : ℝ}
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hdet : a₂ * b₃ = a₃ * b₂) (hneg : a₂ = -a₃) :
    ∃ (P P' : Measure (Fin 4 → ℝ)) (ξ η : Fin 4 → (Fin 4 → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      IsProbabilityMeasure P' ∧
      iIndepFun ξ P ∧
      iIndepFun η P' ∧
      (∀ j, AEMeasurable (ξ j) P) ∧
      (∀ j, AEMeasurable (η j) P') ∧
      (∀ j y, charFun (P.map (ξ j)) y ≠ 0) ∧
      (∀ j y, charFun (P'.map (η j)) y ≠ 0) ∧
      IdentDistrib (ξ 1) (ξ 2) P P ∧
      IdentDistrib (η 1) (η 2) P' P' ∧
      IdentDistrib
        (fun ω ↦ (realLinearForm₁ a₂ a₃ ξ ω, realLinearForm₂ b₂ b₃ ξ ω))
        (fun ω' ↦ (realLinearForm₁ a₂ a₃ η ω', realLinearForm₂ b₂ b₃ η ω')) P P' ∧
      (¬ ∃ α : ℝ, P'.map (η 1) = (P.map (ξ 1)).map (· + α)) ∧
      (¬ ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
        (P'.map (η 1) = P.map (ξ 1) ∗ ρ ∨ P.map (ξ 1) = P'.map (η 1) ∗ ρ)) := by
  let μ : Measure ℝ := (poissonMeasure 1).map (Nat.cast : ℕ → ℝ)
  have hcf_μ : ∀ y : ℝ, charFun μ y ≠ 0 := fun y ↦ by
    rw [charFun_map_cast_poissonMeasure 1 y]
    exact Complex.exp_ne_zero _
  obtain ⟨P, P', ξ, η, h1, h2, h3, h4, h5, h6, _, _, _, _, h7, h8, h9, h10, h11, h12, h13⟩ :=
    remark_2_3_counterexample ha₂ ha₃ hb₂ hb₃ hdet hneg μ μ hcf_μ hcf_μ
  exact ⟨P, P', ξ, η, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end Remark23

end Papers.arxiv_2404_10916
