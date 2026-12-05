module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Andrea Simonetto, "Flexible Optimization for Cyber-Physical and Human Systems",
   arXiv:2403.03847 (v1), https://arxiv.org/abs/2403.03847. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03847.SaddleEquilibrium
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Stochastic Primal–Dual Method, Theorem 1, and Appendix B

Formalizes the stochastic primal–dual algorithm (`\label{pd}`, Section 2.3), gradient deviation and
variance bounds, Appendix B one-step recurrences,
Theorem 1, a non-vacuity witness, and two source discrepancy counterexamples from
Andrea Simonetto, *Flexible Optimization for Cyber-Physical and Human Systems*
(`main-arXiv.tex`, `arXiv:2403.03847v1`).

## Main declarations

- **Stochastic primal–dual step and iterates**: `Papers.arxiv_2403_03847.stochPrimalDualStep`,
  `Papers.arxiv_2403_03847.stochPrimalDualStep_fst`,
  `Papers.arxiv_2403_03847.stochPrimalDualStep_snd`,
  `Papers.arxiv_2403_03847.IsStochPrimalDualIterates`.
- **Gradient deviation and variance bounds**: `Papers.arxiv_2403_03847.StochasticGradDevBound`,
  `Papers.arxiv_2403_03847.StochasticGradVarBound`,
  `Papers.arxiv_2403_03847.StochasticGradDevBound.integral_norm_stochSaddleGrad_sub_le`,
  `Papers.arxiv_2403_03847.StochasticGradVarBound.integral_norm_stochSaddleGrad_sub_le`,
  `Papers.arxiv_2403_03847.StochasticGradVarBound.toDevBound`.
- **Appendix B recurrences & Theorem 1**: `Papers.arxiv_2403_03847.ap2_three_term_triangle_bound`,
  `Papers.arxiv_2403_03847.ap2_one_step_expectation_rec_of_devBound`,
  `Papers.arxiv_2403_03847.ap2_one_step_expectation_rec_of_varBound`,
  `Papers.arxiv_2403_03847.th1_stochastic_primal_dual_convergence_of_devBound`,
  `Papers.arxiv_2403_03847.th1_stochastic_primal_dual_convergence_of_varBound`.
- **Witness & errata counterexamples**:
  `Papers.arxiv_2403_03847.th1_nontrivial_stochastic_witness`,
  `Papers.arxiv_2403_03847.errata_th1_equality_counterexample`,
  `Papers.arxiv_2403_03847.errata_th1_sqrt2_counterexample`.

## Source correspondence

Anchored to `main-arXiv.tex` (`arXiv:2403.03847v1`):
- Section 2.3 (`\label{pd}`, L240–246): `stochPrimalDualStep`, `stochPrimalDualStep_fst`,
  `stochPrimalDualStep_snd`, `IsStochPrimalDualIterates`.
- Section 2.3 (`\label{st.setting}`, L248–256): `StochasticGradDevBound`, `StochasticGradVarBound`,
  `StochasticGradDevBound.integral_norm_stochSaddleGrad_sub_le`,
  `StochasticGradVarBound.integral_norm_stochSaddleGrad_sub_le`.
- Appendix B (`\label{ap.2}`, L512–546): `ap2_three_term_triangle_bound`,
  `ap2_one_step_expectation_rec_of_devBound`, `ap2_one_step_expectation_rec_of_varBound`.
- Section 2.3 (`\label{th.1}`, L259–269): `th1_stochastic_primal_dual_convergence_of_devBound`,
  `th1_stochastic_primal_dual_convergence_of_varBound`, `th1_nontrivial_stochastic_witness`.

## Formalization Notes

- Section 2.3, Eq. (14) (`main-arXiv.tex` L248–256) and Theorem 1 (`\label{th.1}`, L266):
  equality in `limsup E[‖p_k - pBar‖] = η σ / (1 - ϱ)` fails (`errata_th1_equality_counterexample`),
  and the literal `L¹` deviation hypothesis (`StochasticGradDevBound`) yields bound
  `η * (Real.sqrt 2 * σ) / (1 - ϱ)` (`th1_stochastic_primal_dual_convergence_of_devBound`, with
  tightness counterexample `errata_th1_sqrt2_counterexample`), whereas the `L²` variance hypothesis
  (`StochasticGradVarBound`) yields `η * σ / (1 - ϱ)`
  (`th1_stochastic_primal_dual_convergence_of_varBound`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2403_03847

/-! ### Stochastic primal–dual update and iterate specification -/

section StochasticStepAndIterates

section StepDefs
variable {n m : ℕ} (Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
  (Mset : Set (EuclideanSpace ℝ (Fin m))) (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset)
  (hY_conv : Convex ℝ Yset) (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset)
  (hM_conv : Convex ℝ Mset) (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
  (η : ℝ) (p : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
    EuclideanSpace ℝ (Fin m))) (z : ↥(unitHyperbox n))

/-- One step of the stochastic primal–dual method. -/
noncomputable def stochPrimalDualStep :
    WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m)) :=
  GameTheory.hilbertProjection (Optimization.prodSetLp Yset Mset)
    (Optimization.nonempty_prodSetLp hY_ne hM_ne)
    (Optimization.isComplete_prodSetLp hY_comp hM_comp)
    (Optimization.convex_prodSetLp hY_conv hM_conv) (p - η • stochSaddleGrad φ p z)

/-- Definitional unfolding of `stochPrimalDualStep`. -/
theorem stochPrimalDualStep_def :
    stochPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv φ η p z =
      GameTheory.hilbertProjection (Optimization.prodSetLp Yset Mset)
        (Optimization.nonempty_prodSetLp hY_ne hM_ne)
        (Optimization.isComplete_prodSetLp hY_comp hM_comp)
        (Optimization.convex_prodSetLp hY_conv hM_conv)
        (p - η • stochSaddleGrad φ p z) := by rfl

/-- Evaluation of `stochPrimalDualStep` always lies in `Optimization.prodSetLp Yset Mset`. -/
theorem stochPrimalDualStep_mem :
    stochPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv φ η p z ∈
      Optimization.prodSetLp Yset Mset := GameTheory.hilbertProjection_mem _ _ _ _ _

end StepDefs

section StepCoords
variable {n m : ℕ} {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
  {Mset : Set (EuclideanSpace ℝ (Fin m))} (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset)
  (hY_conv : Convex ℝ Yset) (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset)
  (hM_conv : Convex ℝ Mset) {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ} {η : ℝ}
  {p : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
    EuclideanSpace ℝ (Fin m))} {z : ↥(unitHyperbox n)}

private lemma stochPrimalDualStep_proj_eq :
    stochPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv φ η p z =
      WithLp.toLp 2 (GameTheory.hilbertProjection Yset hY_ne hY_comp hY_conv (p.fst - η •
          partialGradY φ p.fst p.snd z), GameTheory.hilbertProjection Mset hM_ne hM_comp
          hM_conv (p.snd + η • partialGradLam φ p.fst p.snd z)) := by
  rw [stochPrimalDualStep_def, show p - η • stochSaddleGrad φ p z = WithLp.toLp 2
      (p.fst - η • partialGradY φ p.fst p.snd z, p.snd + η • partialGradLam φ p.fst p.snd z) by
    apply WithLp.ofLp_injective 2; ext <;> simp [sub_eq_add_neg],
    Optimization.hilbertProjection_prodSetLp hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv]
  rfl

/-- Coordinatewise primal update of `stochPrimalDualStep`. -/
theorem stochPrimalDualStep_fst :
    (stochPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv φ η p z).fst =
      GameTheory.hilbertProjection Yset hY_ne hY_comp hY_conv
        (p.fst - η • partialGradY φ p.fst p.snd z) := by rw [stochPrimalDualStep_proj_eq]; rfl

/-- Coordinatewise dual update of `stochPrimalDualStep`. -/
theorem stochPrimalDualStep_snd :
    (stochPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv φ η p z).snd =
      GameTheory.hilbertProjection Mset hM_ne hM_comp hM_conv
        (p.snd + η • partialGradLam φ p.fst p.snd z) := by rw [stochPrimalDualStep_proj_eq]; rfl

end StepCoords

section IteratesDefs
variable {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  (Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
  (Mset : Set (EuclideanSpace ℝ (Fin m))) (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset)
  (hY_conv : Convex ℝ Yset) (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset)
  (hM_conv : Convex ℝ Mset) (D : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n)) → Measure ↥(unitHyperbox n)) (φ : WithLp 2 (EuclideanSpace ℝ
    (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
  (η : ℝ) (P : Measure Ω) [IsFiniteMeasure P] (p : ℕ → Ω → WithLp 2 ((WithLp 2 (EuclideanSpace ℝ
    (Fin n) × EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)))
  (z : ℕ → Ω → ↥(unitHyperbox n))

/-- Trajectory specification for stochastic primal–dual iterates `(p_k, z_k)` on `(Ω, P)`. -/
def IsStochPrimalDualIterates : Prop :=
  ∀ k : ℕ, (∀ᵐ ω ∂P, p k ω ∈ Optimization.prodSetLp Yset Mset) ∧
    (∀ᵐ ω ∂P, p (k + 1) ω = stochPrimalDualStep Yset Mset hY_ne hY_comp hY_conv
      hM_ne hM_comp hM_conv φ η (p k ω) (z k ω)) ∧ Measurable (p k) ∧ AEMeasurable (z k) P ∧
    (∀ᵐ ω ∂P, ProbabilityTheory.condDistrib (z k) (p k) P (p k ω) = D (p k ω).fst)

/-- Definitional unfolding of `IsStochPrimalDualIterates`. -/
theorem isStochPrimalDualIterates_def :
    IsStochPrimalDualIterates Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η P p z =
      ∀ k : ℕ, (∀ᵐ ω ∂P, p k ω ∈ Optimization.prodSetLp Yset Mset) ∧
        (∀ᵐ ω ∂P, p (k + 1) ω = stochPrimalDualStep Yset Mset hY_ne hY_comp hY_conv
          hM_ne hM_comp hM_conv φ η (p k ω) (z k ω)) ∧ Measurable (p k) ∧ AEMeasurable (z k) P ∧
        (∀ᵐ ω ∂P, ProbabilityTheory.condDistrib (z k) (p k) P (p k ω) = D (p k ω).fst) := by rfl

end IteratesDefs

/-- Equivalence characterization of `IsStochPrimalDualIterates`. -/
@[simp, grind =] theorem isStochPrimalDualIterates_iff {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))} {hY_ne : Yset.Nonempty} {hY_comp : IsComplete Yset}
    {hY_conv : Convex ℝ Yset} {hM_ne : Mset.Nonempty} {hM_comp : IsComplete Mset}
    {hM_conv : Convex ℝ Mset} {D : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) → Measure ↥(unitHyperbox n)} {φ : WithLp 2 (EuclideanSpace ℝ
      (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {η : ℝ} {P : Measure Ω} [IsFiniteMeasure P] {p : ℕ → Ω → WithLp 2 ((WithLp 2
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m))}
    {z : ℕ → Ω → ↥(unitHyperbox n)} :
    IsStochPrimalDualIterates Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η P p z ↔
      ∀ k : ℕ, (∀ᵐ ω ∂P, p k ω ∈ Optimization.prodSetLp Yset Mset) ∧
        (∀ᵐ ω ∂P, p (k + 1) ω = stochPrimalDualStep Yset Mset hY_ne hY_comp hY_conv
          hM_ne hM_comp hM_conv φ η (p k ω) (z k ω)) ∧ Measurable (p k) ∧ AEMeasurable (z k) P ∧
        (∀ᵐ ω ∂P, ProbabilityTheory.condDistrib (z k) (p k) P (p k ω) = D (p k ω).fst) := by rfl

end StochasticStepAndIterates

/-! ### Stochastic gradient deviation and variance bounds -/

section GradientDeviationAndVariance

private abbrev YVec (n : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
private abbrev PVec (n m : ℕ) := WithLp 2 (YVec n × EuclideanSpace ℝ (Fin m))

section BoundDefs
variable {n m : ℕ} (Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
  (Mset : Set (EuclideanSpace ℝ (Fin m))) (D : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n)) → Measure ↥(unitHyperbox n)) (φ : WithLp 2 (EuclideanSpace ℝ
    (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
  (σ : ℝ)

/-- Literal `L¹` stochastic gradient deviation bound. -/
def StochasticGradDevBound : Prop :=
  0 ≤ σ ∧ ∀ y ∈ Yset, ∀ lam ∈ Mset,
    (∫ ω, ‖partialGradY φ y lam ω - ∫ z, partialGradY φ y lam z ∂(D y)‖ ∂(D y) ≤
      σ / Real.sqrt 2) ∧
    (∫ ω, ‖partialGradLam φ y lam ω - ∫ z, partialGradLam φ y lam z ∂(D y)‖ ∂(D y) ≤
      σ / Real.sqrt 2)

/-- Definitional unfolding of `StochasticGradDevBound`. -/
theorem stochasticGradDevBound_def :
    StochasticGradDevBound Yset Mset D φ σ = (0 ≤ σ ∧ ∀ y ∈ Yset, ∀ lam ∈ Mset,
      (∫ ω, ‖partialGradY φ y lam ω - ∫ z, partialGradY φ y lam z ∂(D y)‖ ∂(D y) ≤
        σ / Real.sqrt 2) ∧
      (∫ ω, ‖partialGradLam φ y lam ω - ∫ z, partialGradLam φ y lam z ∂(D y)‖ ∂(D y) ≤
        σ / Real.sqrt 2)) := by rfl

/-- Second-moment stochastic gradient variance bound: `E[‖∇ φ - E[∇ φ]‖^2] ≤ σ^2 / 2`. -/
def StochasticGradVarBound : Prop :=
  0 ≤ σ ∧ ∀ y ∈ Yset, ∀ lam ∈ Mset,
    (∫ ω, ‖partialGradY φ y lam ω - ∫ z, partialGradY φ y lam z ∂(D y)‖ ^ 2 ∂(D y) ≤
      σ ^ 2 / 2) ∧
    (∫ ω, ‖partialGradLam φ y lam ω - ∫ z, partialGradLam φ y lam z ∂(D y)‖ ^ 2 ∂(D y) ≤
      σ ^ 2 / 2)

/-- Definitional unfolding of `StochasticGradVarBound`. -/
theorem stochasticGradVarBound_def :
    StochasticGradVarBound Yset Mset D φ σ = (0 ≤ σ ∧ ∀ y ∈ Yset, ∀ lam ∈ Mset,
      (∫ ω, ‖partialGradY φ y lam ω - ∫ z, partialGradY φ y lam z ∂(D y)‖ ^ 2 ∂(D y) ≤
        σ ^ 2 / 2) ∧
      (∫ ω, ‖partialGradLam φ y lam ω - ∫ z, partialGradLam φ y lam z ∂(D y)‖ ^ 2 ∂(D y) ≤
        σ ^ 2 / 2)) := by rfl

end BoundDefs

private lemma sq_integral_le_integral_sq {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [IsProbabilityMeasure ν] {f : Z → ℝ} (hf : Integrable f ν)
    (hf_sq : Integrable (fun z ↦ (f z) ^ 2) ν) : (∫ z, f z ∂ν) ^ 2 ≤ ∫ z, (f z) ^ 2 ∂ν := by
  let c : ℝ := ∫ z, f z ∂ν
  have h1 : Integrable (fun z ↦ (f z) ^ 2 - 2 * c * f z) ν := hf_sq.sub (hf.const_mul (2 * c))
  have hnn : 0 ≤ ∫ z, (((f z) ^ 2 - 2 * c * f z) + c ^ 2) ∂ν := integral_nonneg fun z ↦
    (show ((f z) ^ 2 - 2 * c * f z) + c ^ 2 = (f z - c) ^ 2 by ring) ▸ sq_nonneg _
  rw [integral_add h1 (integrable_const _), integral_sub hf_sq (hf.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  change 0 ≤ (∫ z, (f z) ^ 2 ∂ν) - 2 * c * c + c ^ 2 at hnn; linarith

private lemma integrable_norm_sub_sq {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    {ν : Measure Z} [IsFiniteMeasure ν] {f : Z → E} (hf : Integrable f ν)
    (hf_sq : Integrable (fun z ↦ ‖f z‖ ^ 2) ν) (c : E) : Integrable (fun z ↦ ‖f z - c‖ ^ 2) ν :=
  ((hf_sq.const_mul 2).add (integrable_const (2 * ‖c‖ ^ 2))).mono
    ((hf.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
    (Filter.Eventually.of_forall fun z ↦ by
      rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
        (by nlinarith [sq_nonneg (‖f z‖ - ‖c‖)]))

private lemma stochSaddleGrad_fun_eq {n m : ℕ}
    (φ : YVec n → EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ) (p : PVec n m) :
    stochSaddleGrad φ p = fun z ↦ Optimization.saddleGradOp
      (fun y lam ↦ partialGradY φ y lam z) (fun y lam ↦ partialGradLam φ y lam z) p :=
  funext fun z ↦ stochSaddleGrad_def φ p z

private lemma norm_stochSaddleGrad_sub_exp_sq {n m : ℕ}
    {φ : YVec n → EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ} {p : PVec n m}
    {ν : Measure ↥(unitHyperbox n)} (hgy : Integrable (partialGradY φ p.fst p.snd) ν)
    (hglam : Integrable (partialGradLam φ p.fst p.snd) ν) (z : ↥(unitHyperbox n)) :
    ‖stochSaddleGrad φ p z - ∫ z', stochSaddleGrad φ p z' ∂ν‖ ^ 2 =
      ‖partialGradY φ p.fst p.snd z - ∫ z', partialGradY φ p.fst p.snd z' ∂ν‖ ^ 2 +
      ‖partialGradLam φ p.fst p.snd z - ∫ z', partialGradLam φ p.fst p.snd z' ∂ν‖ ^ 2 := by
  let gY := partialGradY φ p.fst p.snd; let gL := partialGradLam φ p.fst p.snd
  have hint : ∫ z', stochSaddleGrad φ p z' ∂ν = WithLp.toLp 2 (∫ z', gY z' ∂ν, -∫ z', gL z' ∂ν) :=
    (stochSaddleGrad_fun_eq φ p).symm ▸ Performative.integral_saddleGradOp_eq hgy hglam
  rw [hint, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
    stochSaddleGrad_fst, stochSaddleGrad_snd]
  rw [show (-gL z) - (-∫ z', gL z' ∂ν) = -(gL z - ∫ z', gL z' ∂ν) by abel, norm_neg]

private lemma integrable_stochSaddleGrad_dev {n m : ℕ}
    {φ : YVec n → EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ} {p : PVec n m}
    {ν : Measure ↥(unitHyperbox n)} [IsFiniteMeasure ν]
    (hgy : Integrable (partialGradY φ p.fst p.snd) ν)
    (hglam : Integrable (partialGradLam φ p.fst p.snd) ν) :
    Integrable (fun z ↦ ‖stochSaddleGrad φ p z - ∫ z', stochSaddleGrad φ p z' ∂ν‖) ν :=
  (((by rw [stochSaddleGrad_fun_eq]; exact Performative.integrable_toLp_prod hgy hglam.neg :
    Integrable (stochSaddleGrad φ p) ν)).sub (integrable_const _)).norm

section BoundLemmas
variable {n m : ℕ} {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
  {Mset : Set (EuclideanSpace ℝ (Fin m))} {D : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n)) → Measure ↥(unitHyperbox n)} {φ : WithLp 2 (EuclideanSpace ℝ
    (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
  {σ : ℝ}

/-- Equivalence characterization of `StochasticGradDevBound`. -/
@[simp, grind =] theorem stochasticGradDevBound_iff :
    StochasticGradDevBound Yset Mset D φ σ ↔ 0 ≤ σ ∧ ∀ y ∈ Yset, ∀ lam ∈ Mset,
      (∫ ω, ‖partialGradY φ y lam ω - ∫ z, partialGradY φ y lam z ∂(D y)‖ ∂(D y) ≤
        σ / Real.sqrt 2) ∧
      (∫ ω, ‖partialGradLam φ y lam ω - ∫ z, partialGradLam φ y lam z ∂(D y)‖ ∂(D y) ≤
        σ / Real.sqrt 2) := by rfl

/-- Equivalence characterization of `StochasticGradVarBound`. -/
@[simp, grind =] theorem stochasticGradVarBound_iff :
    StochasticGradVarBound Yset Mset D φ σ ↔ 0 ≤ σ ∧ ∀ y ∈ Yset, ∀ lam ∈ Mset,
      (∫ ω, ‖partialGradY φ y lam ω - ∫ z, partialGradY φ y lam z ∂(D y)‖ ^ 2 ∂(D y) ≤
        σ ^ 2 / 2) ∧
      (∫ ω, ‖partialGradLam φ y lam ω - ∫ z, partialGradLam φ y lam z ∂(D y)‖ ^ 2 ∂(D y) ≤
        σ ^ 2 / 2) := by rfl

/-- Under `StochasticGradDevBound`, the expected `L²`-product norm deviation of
`stochSaddleGrad φ p z` from its expectation at `D p.fst` is at most `Real.sqrt 2 * σ`. -/
theorem StochasticGradDevBound.integral_norm_stochSaddleGrad_sub_le
    (hdev : StochasticGradDevBound Yset Mset D φ σ) {p : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ
      (Fin n) × EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure (D p.fst)] (hp : p ∈ Optimization.prodSetLp Yset Mset)
    (hgy : Integrable (partialGradY φ p.fst p.snd) (D p.fst))
    (hglam : Integrable (partialGradLam φ p.fst p.snd) (D p.fst)) :
    ∫ z, ‖stochSaddleGrad φ p z - ∫ z', stochSaddleGrad φ p z' ∂(D p.fst)‖ ∂(D p.fst) ≤
      Real.sqrt 2 * σ := by
  let gY := partialGradY φ p.fst p.snd; let gL := partialGradLam φ p.fst p.snd; let ν := D p.fst
  have hy : Integrable (fun z ↦ ‖gY z - ∫ z', gY z' ∂ν‖) ν := (hgy.sub (integrable_const _)).norm
  have hl : Integrable (fun z ↦ ‖gL z - ∫ z', gL z' ∂ν‖) ν := (hglam.sub (integrable_const _)).norm
  have hpt : ∀ z, ‖stochSaddleGrad φ p z - ∫ z', stochSaddleGrad φ p z' ∂ν‖ ≤
      ‖gY z - ∫ z', gY z' ∂ν‖ + ‖gL z - ∫ z', gL z' ∂ν‖ := fun z ↦
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp <|
      (norm_stochSaddleGrad_sub_exp_sq hgy hglam z).trans_le
        (by nlinarith [norm_nonneg (gY z - ∫ z', gY z' ∂ν), norm_nonneg (gL z - ∫ z', gL z' ∂ν)])
  have hb := (stochasticGradDevBound_iff.mp hdev).2 p.fst hp.1 p.snd hp.2
  have hsqrt2 : σ / Real.sqrt 2 + σ / Real.sqrt 2 = Real.sqrt 2 * σ := by
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; rw [h2]; ring
  exact ((integral_mono (integrable_stochSaddleGrad_dev hgy hglam) (hy.add hl) hpt).trans_eq
    (integral_add hy hl)).trans ((add_le_add hb.1 hb.2).trans_eq hsqrt2)

/-- Under `StochasticGradVarBound` and square-integrability, the expected `L²`-product norm
deviation of `stochSaddleGrad φ p z` from its expectation at `D p.fst` is at most `σ`. -/
theorem StochasticGradVarBound.integral_norm_stochSaddleGrad_sub_le
    (hvar : StochasticGradVarBound Yset Mset D φ σ) {p : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ
      (Fin n) × EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure (D p.fst)] (hp : p ∈ Optimization.prodSetLp Yset Mset)
    (hgy : Integrable (partialGradY φ p.fst p.snd) (D p.fst))
    (hglam : Integrable (partialGradLam φ p.fst p.snd) (D p.fst))
    (hgy_sq : Integrable (fun z ↦ ‖partialGradY φ p.fst p.snd z‖ ^ 2) (D p.fst))
    (hglam_sq : Integrable (fun z ↦ ‖partialGradLam φ p.fst p.snd z‖ ^ 2) (D p.fst)) :
    ∫ z, ‖stochSaddleGrad φ p z - ∫ z', stochSaddleGrad φ p z' ∂(D p.fst)‖ ∂(D p.fst) ≤ σ := by
  have hsq := norm_stochSaddleGrad_sub_exp_sq hgy hglam
  have hdy := integrable_norm_sub_sq hgy hgy_sq (∫ z', partialGradY φ p.fst p.snd z' ∂(D p.fst))
  have hdl := integrable_norm_sub_sq hglam hglam_sq
    (∫ z', partialGradLam φ p.fst p.snd z' ∂(D p.fst))
  have hvar' := stochasticGradVarBound_iff.mp hvar
  have hb := hvar'.2 p.fst hp.1 p.snd hp.2
  refine (sq_le_sq₀ (integral_nonneg fun _ ↦ norm_nonneg _) hvar'.1).mp
    ((sq_integral_le_integral_sq (integrable_stochSaddleGrad_dev hgy hglam)
      ((hdy.add hdl).congr (Filter.Eventually.of_forall fun z ↦ (hsq z).symm))).trans ?_)
  rw [integral_congr_ae (Filter.Eventually.of_forall hsq), integral_add hdy hdl]
  exact (add_le_add hb.1 hb.2).trans_eq (add_halves _)

private lemma l1_dev_le_of_l2_var {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : Measure Z} [IsProbabilityMeasure ν] {f : Z → E} {σ : ℝ} (hσ : 0 ≤ σ)
    (hf : Integrable f ν) (hf_sq : Integrable (fun z ↦ ‖f z‖ ^ 2) ν)
    (hbd : ∫ z, ‖f z - ∫ z', f z' ∂ν‖ ^ 2 ∂ν ≤ σ ^ 2 / 2) :
    ∫ z, ‖f z - ∫ z', f z' ∂ν‖ ∂ν ≤ σ / Real.sqrt 2 :=
  (sq_le_sq₀ (integral_nonneg fun _ ↦ norm_nonneg _) (div_nonneg hσ (Real.sqrt_nonneg 2))).mp <|
    (by rw [div_pow, Real.sq_sqrt (by norm_num)] : (σ / Real.sqrt 2) ^ 2 = σ ^ 2 / 2) ▸
      (sq_integral_le_integral_sq (hf.sub (integrable_const _)).norm
        (integrable_norm_sub_sq hf hf_sq _)).trans hbd

/-- Every `StochasticGradVarBound` implies `StochasticGradDevBound` with the same `σ`. -/
theorem StochasticGradVarBound.toDevBound [∀ y, IsProbabilityMeasure (D y)]
    (hvar : StochasticGradVarBound Yset Mset D φ σ)
    (hgy : ∀ y ∈ Yset, ∀ lam ∈ Mset, Integrable (partialGradY φ y lam) (D y))
    (hglam : ∀ y ∈ Yset, ∀ lam ∈ Mset, Integrable (partialGradLam φ y lam) (D y))
    (hgy_sq : ∀ y ∈ Yset, ∀ lam ∈ Mset, Integrable (fun z ↦ ‖partialGradY φ y lam z‖ ^ 2) (D y))
    (hglam_sq : ∀ y ∈ Yset, ∀ lam ∈ Mset,
      Integrable (fun z ↦ ‖partialGradLam φ y lam z‖ ^ 2) (D y)) :
    StochasticGradDevBound Yset Mset D φ σ := by
  have hvar' := stochasticGradVarBound_iff.mp hvar; rw [stochasticGradDevBound_iff]
  exact ⟨hvar'.1, fun y hy lam hlam ↦
    ⟨l1_dev_le_of_l2_var hvar'.1 (hgy y hy lam hlam) (hgy_sq y hy lam hlam)
        (hvar'.2 y hy lam hlam).1,
     l1_dev_le_of_l2_var hvar'.1 (hglam y hy lam hlam) (hglam_sq y hy lam hlam)
        (hvar'.2 y hy lam hlam).2⟩⟩

end BoundLemmas

end GradientDeviationAndVariance

/-! ### Appendix B one-step recurrences and Theorem 1 convergence -/

section AppendixBAndTheorem1

/-- **Appendix B three-term triangle inequality**. -/
theorem ap2_three_term_triangle_bound {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))} (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset)
    (hY_conv : Convex ℝ Yset) (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset)
    (hM_conv : Convex ℝ Mset) {D : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) → Measure ↥(unitHyperbox n)} {φ : WithLp 2 (EuclideanSpace ℝ
      (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {η : ℝ} {p pBar : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m))} {z : ↥(unitHyperbox n)}
    (hfix : detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η
      pBar pBar = pBar) :
    ‖stochPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv φ η p z - pBar‖ ≤
      ‖detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p pBar -
        detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η pBar pBar‖ +
      ‖detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p p -
        detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p pBar‖ +
      ‖stochPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv φ η p z -
        detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p p‖ := by
  let G := detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η
  let Gt := stochPrimalDualStep Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv φ η
  change ‖Gt p z - pBar‖ ≤ ‖G p pBar - G pBar pBar‖ + ‖G p p - G p pBar‖ + ‖Gt p z - G p p‖
  have h1 := norm_sub_le_norm_sub_add_norm_sub (Gt p z) (G p p) pBar
  have h2 := norm_sub_le_norm_sub_add_norm_sub (G p p) (G p pBar) (G pBar pBar)
  have h3 : G p p - G pBar pBar = G p p - pBar := by rw [show G pBar pBar = pBar from hfix]
  rw [h3] at h2; linarith

private lemma aestronglyMeasurable_stochSaddleGrad_noise {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Yset : Set (YVec n)} {Mset : Set (EuclideanSpace ℝ (Fin m))}
    (hY_sub : Yset ⊆ flexDomain n) (hM_sub : Mset ⊆ Performative.nonnegOrthant m)
    (hY_comp : IsCompact Yset) (hM_comp : IsCompact Mset)
    {D : YVec n → Measure ↥(unitHyperbox n)} [∀ y, IsProbabilityMeasure (D y)]
    {φ : YVec n → EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ} {μ L ε : ℝ}
    (hA : Assumption1 Yset Mset D φ μ L ε) {P : Measure Ω} [IsProbabilityMeasure P]
    {p : Ω → PVec n m} {z : Ω → ↥(unitHyperbox n)}
    (hp_mem : ∀ᵐ ω ∂P, p ω ∈ Optimization.prodSetLp Yset Mset) (hp_meas : Measurable p)
    (hz_meas : AEMeasurable z P) :
    let D' := fun y ↦ D (projFlexDomain n y)
    let F : PVec n m × ↥(unitHyperbox n) → ℝ :=
      fun qz ↦ ‖stochSaddleGrad φ qz.1 qz.2 - ∫ z', stochSaddleGrad φ qz.1 z' ∂(D' qz.1.fst)‖
    AEStronglyMeasurable F (P.map fun ω ↦ (p ω, z ω)) ∧ Integrable (fun ω ↦ F (p ω, z ω)) P := by
  intro D' F
  let S := Optimization.prodSetLp Yset Mset ×ˢ (Set.univ : Set ↥(unitHyperbox n))
  have hS_comp : IsCompact S :=
    (Optimization.isCompact_prodSetLp hY_comp hM_comp).prod isCompact_univ
  have hS_meas : MeasurableSet S := hS_comp.isClosed.measurableSet
  have hgrad_cont : ContinuousOn (fun qz : PVec n m × ↥(unitHyperbox n) ↦
      stochSaddleGrad φ qz.1 qz.2) S := hA.continuousOn_stochSaddleGrad hY_sub hM_sub
  obtain ⟨hD'_sens, _⟩ := isEpsilonSensitive_comp_projFlexDomain hA.eps_nonneg hA.wasserstein_le
  have hexp_cont : ContinuousOn (fun q ↦ ∫ z', stochSaddleGrad φ q z' ∂(D' q.fst))
      (Optimization.prodSetLp Yset Mset) := by
    rw [Metric.continuousOn_iff]; intro q₀ hq₀ δ hδ
    have hden : 0 < L * ε + L + 1 := by nlinarith [hA.L_nonneg, hD'_sens.nonneg]
    refine ⟨δ / (L * ε + L + 1), div_pos hδ hden, fun q hq hdist ↦ ?_⟩
    have h1 := (Performative.norm_integral_sub_integral_le_of_isEpsilonSensitive hD'_sens
      hA.L_nonneg (hA.stochSaddleGrad_lip_z q hq) (measurable_edist_unitHyperbox n)
      (hA.integrable_stochSaddleGrad (D' q.fst) q (hY_sub hq.1) (hM_sub hq.2))
      (hA.integrable_stochSaddleGrad (D' q₀.fst) q (hY_sub hq.1) (hM_sub hq.2))).trans
        (mul_le_mul_of_nonneg_left (WithLp.dist_fst_le q q₀)
          (mul_nonneg hA.L_nonneg hD'_sens.nonneg))
    have h2 : ‖(∫ z', stochSaddleGrad φ q z' ∂(D' q₀.fst)) -
        (∫ z', stochSaddleGrad φ q₀ z' ∂(D' q₀.fst))‖ ≤ L * dist q q₀ := by
      simpa only [dist_eq_norm] using
        hA.norm_expectedSaddleGrad_sub_le hY_sub hM_sub (D' q₀.fst) hq hq₀
    have htri : dist (∫ z', stochSaddleGrad φ q z' ∂(D' q.fst))
        (∫ z', stochSaddleGrad φ q₀ z' ∂(D' q₀.fst)) ≤ (L * ε + L) * dist q q₀ := by
      rw [dist_eq_norm]; exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)
    have hmul : (L * ε + L + 1) * dist q q₀ < δ := (lt_div_iff₀' hden).mp hdist
    exact htri.trans_lt (by nlinarith [dist_nonneg (x := q) (y := q₀)])
  have hF_cont : ContinuousOn F S := (hgrad_cont.sub
    (hexp_cont.comp continuousOn_fst fun _ h ↦ (Set.mem_prod.mp h).1)).norm
  have hQ_ae : ∀ᵐ qz ∂(P.map fun ω ↦ (p ω, z ω)), qz ∈ S := by
    rw [Measure.map_congr (hz_meas.ae_eq_mk.mono fun ω (hω : z ω = hz_meas.mk z ω) ↦
      show (p ω, z ω) = (p ω, hz_meas.mk z ω) from Prod.ext rfl hω)]
    exact (ae_map_iff (hp_meas.prodMk hz_meas.measurable_mk).aemeasurable hS_meas).mpr
      (hp_mem.mono fun ω hω ↦ ⟨hω, Set.mem_univ _⟩)
  have hF_meas : AEStronglyMeasurable F (P.map fun ω ↦ (p ω, z ω)) :=
    (Measure.restrict_eq_self_of_ae_mem hQ_ae) ▸
      hF_cont.aestronglyMeasurable_of_isCompact hS_comp hS_meas
  obtain ⟨C, hC⟩ := hS_comp.bddAbove_image hF_cont
  refine ⟨hF_meas, Integrable.of_bound (hF_meas.comp_aemeasurable
    (hp_meas.aemeasurable.prodMk hz_meas)) C (hp_mem.mono fun ω hω ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hC ⟨(p ω, z ω), ⟨hω, Set.mem_univ _⟩, rfl⟩

private lemma integrable_norm_iterate_sub_of_compact {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Yset : Set (YVec n)} {Mset : Set (EuclideanSpace ℝ (Fin m))} (hY_comp : IsCompact Yset)
    (hM_comp : IsCompact Mset) {P : Measure Ω} [IsProbabilityMeasure P] {p : Ω → PVec n m}
    (pBar : PVec n m) (hp_mem : ∀ᵐ ω ∂P, p ω ∈ Optimization.prodSetLp Yset Mset)
    (hp_meas : Measurable p) : Integrable (fun ω ↦ ‖p ω - pBar‖) P := by
  obtain ⟨C, hC⟩ := (Optimization.isCompact_prodSetLp hY_comp hM_comp).bddAbove_image
    (by fun_prop : Continuous fun q ↦ ‖q - pBar‖).continuousOn
  exact Integrable.of_bound (hp_meas.sub measurable_const).norm.aestronglyMeasurable C
    (hp_mem.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs, abs_norm] using hC ⟨p ω, hω, rfl⟩)

section RecurrenceAndTh1
variable {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
  {Mset : Set (EuclideanSpace ℝ (Fin m))} (hY_sub : Yset ⊆ flexDomain n)
  (hM_sub : Mset ⊆ Performative.nonnegOrthant m) (hY_ne : Yset.Nonempty) (hY_comp : IsCompact Yset)
  (hY_conv : Convex ℝ Yset) (hM_ne : Mset.Nonempty) (hM_comp : IsCompact Mset)
  (hM_conv : Convex ℝ Mset) {D : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n)) → Measure ↥(unitHyperbox n)} [∀ y, IsProbabilityMeasure (D y)]
  {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
    EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ} {μ L ε η : ℝ}
  {pBar : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
    EuclideanSpace ℝ (Fin m))} {P : Measure Ω} [IsProbabilityMeasure P]
  {p : ℕ → Ω → WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
    EuclideanSpace ℝ (Fin m))} {z : ℕ → Ω → ↥(unitHyperbox n)}

include hY_sub hM_sub in
private lemma ap2_one_step_expectation_rec_of_sigmaTot {σ_tot : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η)
    (hrho : 0 ≤ 1 - 2 * η * μ + η ^ 2 * L ^ 2) (hA : Assumption1 Yset Mset D φ μ L ε)
    (hpBar : Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd)
    (hit : IsStochPrimalDualIterates Yset Mset hY_ne hY_comp.isComplete hY_conv hM_ne
      hM_comp.isComplete hM_conv D φ η P p z) (hdev : ∀ q ∈ Optimization.prodSetLp Yset Mset,
      ∫ z', ‖stochSaddleGrad φ q z' - ∫ z'', stochSaddleGrad φ q z'' ∂(D q.fst)‖ ∂(D q.fst) ≤
        σ_tot) (k : ℕ) :
    ∫ ω, ‖p (k + 1) ω - pBar‖ ∂P ≤
      Performative.performativeContractionFactor μ L ε η * ∫ ω, ‖p k ω - pBar‖ ∂P + η * σ_tot := by
  obtain ⟨hD'_sens, hD'_eq⟩ :=
    isEpsilonSensitive_comp_projFlexDomain hA.eps_nonneg hA.wasserstein_le
  have hDp : D (projFlexDomain n pBar.fst) = D pBar.fst := hD'_eq pBar.fst (hY_sub hpBar.1)
  have hnoise := aestronglyMeasurable_stochSaddleGrad_noise hY_sub hM_sub hY_comp hM_comp hA
    (hit k).1 (hit k).2.2.1 (hit k).2.2.2.1
  rw [Performative.performativeContractionFactor_def]
  exact Performative.integral_norm_succ_sub_le_of_condDistrib hY_ne hY_comp.isComplete hY_conv hM_ne
    hM_comp.isComplete hM_conv hA.L_nonneg hA.L_nonneg hη hrho hD'_sens
    (hDp.symm ▸ hA.isStronglyMonotone_expectedSaddleGrad hY_sub hY_conv hM_sub hM_conv _)
    (fun _ hq₁ _ hq₂ ↦ hDp.symm ▸ hA.norm_expectedSaddleGrad_sub_le hY_sub hM_sub _ hq₁ hq₂)
    hA.stochSaddleGrad_lip_z (measurable_edist_unitHyperbox n)
    (fun q hq ↦ hA.integrable_stochSaddleGrad (D (projFlexDomain n q.fst)) q
      (hY_sub hq.1) (hM_sub hq.2))
    (fun q hq ↦ hA.integrable_stochSaddleGrad (D (projFlexDomain n pBar.fst)) q
      (hY_sub hq.1) (hM_sub hq.2))
    (hDp.symm ▸ (equilibrium_iff_vi hY_sub hM_sub hY_ne hY_comp.isClosed hY_conv
      hM_ne hM_comp.isClosed hM_conv hμ hA).mp hpBar)
    (hit k).1 ((hit k).2.1.mono fun _ hω ↦ by simpa only [stochPrimalDualStep_def] using hω)
    (hit k).2.2.1 (hit k).2.2.2.1
    ((hit k).2.2.2.2.and (hit k).1 |>.mono fun ω ⟨hω, hmem⟩ ↦ by
      rw [hω, hD'_eq (p k ω).fst (hY_sub hmem.1)])
    hnoise.1 hnoise.2 (integrable_norm_iterate_sub_of_compact hY_comp hM_comp pBar (hit (k + 1)).1
      (hit (k + 1)).2.2.1)
    (integrable_norm_iterate_sub_of_compact hY_comp hM_comp pBar (hit k).1 (hit k).2.2.1)
    (fun q hq ↦ (hD'_eq q.fst (hY_sub hq.1)).symm ▸ hdev q hq)

include hY_sub hM_sub in
private lemma dev_tot_of_devBound {σ : ℝ} (hA : Assumption1 Yset Mset D φ μ L ε)
    (hdev : StochasticGradDevBound Yset Mset D φ σ) (q)
    (hq : q ∈ Optimization.prodSetLp Yset Mset) :
    ∫ z', ‖stochSaddleGrad φ q z' - ∫ z'', stochSaddleGrad φ q z'' ∂(D q.fst)‖ ∂(D q.fst) ≤
      Real.sqrt 2 * σ :=
  hdev.integral_norm_stochSaddleGrad_sub_le hq
    (hA.integrable_partialGradY (D q.fst) q.fst q.snd (hY_sub hq.1) (hM_sub hq.2))
    (hA.integrable_partialGradLam (D q.fst) q.fst q.snd (hY_sub hq.1) (hM_sub hq.2))

include hY_sub hM_sub in
private lemma dev_tot_of_varBound {σ : ℝ} (hA : Assumption1 Yset Mset D φ μ L ε)
    (hvar : StochasticGradVarBound Yset Mset D φ σ) (q)
    (hq : q ∈ Optimization.prodSetLp Yset Mset) :
    ∫ z', ‖stochSaddleGrad φ q z' - ∫ z'', stochSaddleGrad φ q z'' ∂(D q.fst)‖ ∂(D q.fst) ≤ σ :=
  hvar.integral_norm_stochSaddleGrad_sub_le hq
    (hA.integrable_partialGradY (D q.fst) q.fst q.snd (hY_sub hq.1) (hM_sub hq.2))
    (hA.integrable_partialGradLam (D q.fst) q.fst q.snd (hY_sub hq.1) (hM_sub hq.2))
    (hA.integrable_sq_partialGradY (D q.fst) q.fst q.snd (hY_sub hq.1) (hM_sub hq.2))
    (hA.integrable_sq_partialGradLam (D q.fst) q.fst q.snd (hY_sub hq.1) (hM_sub hq.2))

include hY_sub hM_sub in
/-- **Appendix B one-step expectation recurrence under literal deviation bound**.
-/
theorem ap2_one_step_expectation_rec_of_devBound {σ : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η)
    (hrho : 0 ≤ 1 - 2 * η * μ + η ^ 2 * L ^ 2) (hA : Assumption1 Yset Mset D φ μ L ε)
    (hdev : StochasticGradDevBound Yset Mset D φ σ)
    (hpBar : Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd)
    (hit : IsStochPrimalDualIterates Yset Mset hY_ne hY_comp.isComplete hY_conv hM_ne
      hM_comp.isComplete hM_conv D φ η P p z) (k : ℕ) :
    ∫ ω, ‖p (k + 1) ω - pBar‖ ∂P ≤ Performative.performativeContractionFactor μ L ε η *
      ∫ ω, ‖p k ω - pBar‖ ∂P + η * (Real.sqrt 2 * σ) :=
  ap2_one_step_expectation_rec_of_sigmaTot hY_sub hM_sub hY_ne hY_comp hY_conv hM_ne hM_comp
    hM_conv hμ hη hrho hA hpBar hit (dev_tot_of_devBound hY_sub hM_sub hA hdev) k

include hY_sub hM_sub in
/-- **Appendix B one-step expectation recurrence under variance bound**. -/
theorem ap2_one_step_expectation_rec_of_varBound {σ : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η)
    (hrho : 0 ≤ 1 - 2 * η * μ + η ^ 2 * L ^ 2) (hA : Assumption1 Yset Mset D φ μ L ε)
    (hvar : StochasticGradVarBound Yset Mset D φ σ)
    (hpBar : Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd)
    (hit : IsStochPrimalDualIterates Yset Mset hY_ne hY_comp.isComplete hY_conv hM_ne
      hM_comp.isComplete hM_conv D φ η P p z) (k : ℕ) :
    ∫ ω, ‖p (k + 1) ω - pBar‖ ∂P ≤
      Performative.performativeContractionFactor μ L ε η * ∫ ω, ‖p k ω - pBar‖ ∂P + η * σ :=
  ap2_one_step_expectation_rec_of_sigmaTot hY_sub hM_sub hY_ne hY_comp hY_conv hM_ne hM_comp
    hM_conv hμ hη hrho hA hpBar hit (dev_tot_of_varBound hY_sub hM_sub hA hvar) k

include hY_sub hM_sub in
private theorem th1_convergence_of_sigmaTot {σ_tot : ℝ}
    (hnt : (Optimization.prodSetLp Yset Mset).Nontrivial) (hμ : 0 < μ) (hσ : 0 ≤ σ_tot)
    (hA : Assumption1 Yset Mset D φ μ L ε) (hcontract : ε * L / μ < 1) (hη_pos : 0 < η)
    (hη_lt : η < 2 * (μ - ε * L) / (L ^ 2 * (1 - ε ^ 2)))
    (hpBar : Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd)
    (hit : IsStochPrimalDualIterates Yset Mset hY_ne hY_comp.isComplete hY_conv hM_ne
      hM_comp.isComplete hM_conv D φ η P p z) (hdev : ∀ q ∈ Optimization.prodSetLp Yset Mset,
      ∫ z', ‖stochSaddleGrad φ q z' - ∫ z'', stochSaddleGrad φ q z'' ∂(D q.fst)‖ ∂(D q.fst) ≤
        σ_tot) :
    let ϱ := Performative.performativeContractionFactor μ L ε η
    0 ≤ ϱ ∧ ϱ < 1 ∧ (∀ k : ℕ, ∫ ω, ‖p k ω - pBar‖ ∂P ≤ ϱ ^ k * ∫ ω, ‖p 0 ω - pBar‖ ∂P +
        (η * σ_tot) / (1 - ϱ)) ∧
      Filter.limsup (fun k ↦ ∫ ω, ‖p k ω - pBar‖ ∂P) Filter.atTop ≤ (η * σ_tot) / (1 - ϱ) := by
  intro ϱ
  have hcf := Performative.performativeContractionFactor_lt_one hμ
    (hA.mu_le_L hY_sub hY_conv hM_sub hM_conv hnt) hA.eps_nonneg
    ((div_lt_one hμ).mp hcontract) hη_pos hη_lt
  have hrec := ap2_one_step_expectation_rec_of_sigmaTot hY_sub hM_sub hY_ne hY_comp hY_conv
    hM_ne hM_comp hM_conv hμ hη_pos.le hcf.1 hA hpBar hit hdev
  exact ⟨hcf.2.2.1, hcf.2.2.2, Performative.perturbedContraction_le_of_recurrence hcf.2.2.1
    hcf.2.2.2 (mul_nonneg hη_pos.le hσ) hrec, (Performative.limsup_le_of_perturbedContraction
      hcf.2.2.1 hcf.2.2.2 (mul_nonneg hη_pos.le hσ)
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hrec).2⟩

include hY_sub hM_sub in
/-- **Theorem 1 under literal deviation bound (`StochasticGradDevBound`)**. -/
theorem th1_stochastic_primal_dual_convergence_of_devBound {σ : ℝ}
    (hnt : (Optimization.prodSetLp Yset Mset).Nontrivial) (hμ : 0 < μ)
    (hA : Assumption1 Yset Mset D φ μ L ε) (hdev : StochasticGradDevBound Yset Mset D φ σ)
    (hcontract : ε * L / μ < 1) (hη_pos : 0 < η)
    (hη_lt : η < 2 * (μ - ε * L) / (L ^ 2 * (1 - ε ^ 2)))
    (hpBar : Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd)
    (hit : IsStochPrimalDualIterates Yset Mset hY_ne hY_comp.isComplete hY_conv hM_ne
      hM_comp.isComplete hM_conv D φ η P p z) :
    let ϱ := Performative.performativeContractionFactor μ L ε η
    0 ≤ ϱ ∧ ϱ < 1 ∧ (∀ k : ℕ, ∫ ω, ‖p k ω - pBar‖ ∂P ≤ ϱ ^ k * ∫ ω, ‖p 0 ω - pBar‖ ∂P +
        (η * (Real.sqrt 2 * σ)) / (1 - ϱ)) ∧
      Filter.limsup (fun k ↦ ∫ ω, ‖p k ω - pBar‖ ∂P) Filter.atTop ≤
        (η * (Real.sqrt 2 * σ)) / (1 - ϱ) :=
  th1_convergence_of_sigmaTot hY_sub hM_sub hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv hnt
    hμ (mul_nonneg (Real.sqrt_nonneg 2) hdev.1) hA hcontract hη_pos hη_lt hpBar hit
    (dev_tot_of_devBound hY_sub hM_sub hA hdev)

include hY_sub hM_sub in
/-- **Theorem 1 under the variance bound (`StochasticGradVarBound`)**. -/
theorem th1_stochastic_primal_dual_convergence_of_varBound {σ : ℝ}
    (hnt : (Optimization.prodSetLp Yset Mset).Nontrivial) (hμ : 0 < μ)
    (hA : Assumption1 Yset Mset D φ μ L ε) (hvar : StochasticGradVarBound Yset Mset D φ σ)
    (hcontract : ε * L / μ < 1) (hη_pos : 0 < η)
    (hη_lt : η < 2 * (μ - ε * L) / (L ^ 2 * (1 - ε ^ 2)))
    (hpBar : Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd)
    (hit : IsStochPrimalDualIterates Yset Mset hY_ne hY_comp.isComplete hY_conv hM_ne
      hM_comp.isComplete hM_conv D φ η P p z) :
    let ϱ := Performative.performativeContractionFactor μ L ε η
    0 ≤ ϱ ∧ ϱ < 1 ∧ (∀ k : ℕ, ∫ ω, ‖p k ω - pBar‖ ∂P ≤ ϱ ^ k * ∫ ω, ‖p 0 ω - pBar‖ ∂P +
        (η * σ) / (1 - ϱ)) ∧
      Filter.limsup (fun k ↦ ∫ ω, ‖p k ω - pBar‖ ∂P) Filter.atTop ≤ (η * σ) / (1 - ϱ) :=
  th1_convergence_of_sigmaTot hY_sub hM_sub hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv hnt
    hμ hvar.1 hA hcontract hη_pos hη_lt hpBar hit (dev_tot_of_varBound hY_sub hM_sub hA hvar)

end RecurrenceAndTh1

end AppendixBAndTheorem1

/-! ### Non-vacuity witness and Theorem 1 errata counterexamples -/

section WitnessesAndErrata

private abbrev Y1 := WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
private abbrev M1 := EuclideanSpace ℝ (Fin 1)
private abbrev P1 := WithLp 2 (Y1 × M1)
private abbrev qbYset : Set Y1 := {y | y.fst 0 ∈ Icc (-1 : ℝ) 1 ∧ y.snd 0 ∈ Icc (0 : ℝ) 2}
private abbrev qbMset : Set M1 := {lam | lam 0 ∈ Icc (0 : ℝ) 2}
private noncomputable def qbEY : Y1 := WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), 0)
private noncomputable def qbEM : M1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
private noncomputable def qbPhi (c : ℝ) (y₀ : Y1) (lam₀ : M1) (u v : ℝ → ℝ)
    (y : Y1) (lam : M1) (z : ↥(unitHyperbox 1)) : ℝ :=
  (c / 2) * ‖y - y₀‖ ^ 2 - (c / 2) * ‖lam - lam₀‖ ^ 2 + u (z.1 0) * (y.fst 0) + v (z.1 0) * (lam 0)

private lemma infinitePi_map_fin {α : Type*} [MeasurableSpace α]
    (ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) :
    (Measure.infinitePi ν).map (fun ω (j : Fin k) ↦ ω j) = Measure.pi (fun j : Fin k ↦ ν j) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm; classical
  have hpre : (fun (ω : ℕ → α) (j : Fin k) ↦ ω j) ⁻¹' Set.univ.pi s =
      (Finset.range k : Set ℕ).pi (fun i ↦ if hi : i < k then s ⟨i, hi⟩ else Set.univ) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe,
      Finset.mem_range]
    exact ⟨fun h i hi ↦ by simp [hi, h ⟨i, hi⟩], fun h j ↦ by simpa [j.isLt] using h j j.isLt⟩
  rw [Measure.map_apply (measurable_pi_iff.mpr fun j : Fin k ↦ measurable_pi_apply (j : ℕ))
      (MeasurableSet.univ_pi hs), hpre, Measure.infinitePi_pi _ fun i hi ↦ by
    simp only [Finset.mem_range.mp hi, ↓reduceDIte]; exact hs ⟨i, Finset.mem_range.mp hi⟩,
    ← Fin.prod_univ_eq_prod_range (fun i ↦ ν i (if hi : i < k then s ⟨i, hi⟩ else Set.univ)) k]
  exact Fintype.prod_congr _ _ fun j ↦ by simp [j.isLt]

private lemma condDistrib_infinitePi_prefix {α β Z : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) {pf : (Fin k → α) → β}
    (hpf : Measurable pf) {g : β → α → Z} (hg : Measurable (Function.uncurry g)) :
    let P := Measure.infinitePi ν; let p : (ℕ → α) → β := fun ω ↦ pf (fun j : Fin k ↦ ω j)
    ∀ᵐ ω ∂P, ProbabilityTheory.condDistrib (fun ω ↦ g (p ω) (ω k)) p P (p ω) =
      (ν k).map (g (p ω)) := by
  intro P p
  have hpref : Measurable fun (ω : ℕ → α) (j : Fin k) ↦ ω j :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j : ℕ)
  have hsucc : Measurable fun (ω : ℕ → α) (j : Fin (k + 1)) ↦ ω j :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j : ℕ)
  have hp : Measurable p := hpf.comp hpref
  let κ : ProbabilityTheory.Kernel β Z := ProbabilityTheory.Kernel.map
    (ProbabilityTheory.Kernel.id ×ₖ ProbabilityTheory.Kernel.const β (ν k)) (Function.uncurry g)
  have hκ : ∀ q : β, κ q = (ν k).map (g q) := fun q ↦ by
    ext s hs; have hm : Measurable (g q) := hg.comp (measurable_const.prodMk measurable_id)
    rw [ProbabilityTheory.Kernel.map_apply' _ hg _ hs, ProbabilityTheory.Kernel.prod_apply' _ _ q
      (hg hs), ProbabilityTheory.Kernel.id_apply, ProbabilityTheory.Kernel.const_apply,
      lintegral_dirac' _ (measurable_measure_prodMk_left (hg hs))]
    exact (Measure.map_apply hm hs).symm
  have hcomp := (Measure.measurePreserving_swap).comp (by
    simpa only [Fin.val_last, Fin.succAbove_last, Fin.val_castSucc] using
      measurePreserving_piFinSuccAbove (fun j : Fin (k + 1) ↦ ν j) (Fin.last k))
  have hpair0 : P.map (fun ω ↦ (fun j : Fin k ↦ ω j, ω k)) =
      (Measure.pi (fun j : Fin k ↦ ν j)).prod (ν k) := by
    rw [show (fun ω : ℕ → α ↦ (fun j : Fin k ↦ ω j, ω k)) = (Prod.swap ∘
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) (Fin.last k)) ∘ (fun ω (j : Fin (k + 1)) ↦
        ω j) from by ext ω <;> simp [Fin.init], ← Measure.map_map hcomp.measurable hsucc,
      infinitePi_map_fin ν (k + 1), hcomp.map_eq]
  have hpair_m : Measurable (fun qc : β × α ↦ (qc.1, g qc.1 qc.2)) :=
    measurable_fst.prodMk (hg.comp (measurable_fst.prodMk measurable_snd))
  have hcompProd : P.map (fun ω ↦ (p ω, g (p ω) (ω k))) = (P.map p) ⊗ₘ κ := by
    have hmap_pair : P.map (fun ω ↦ (p ω, g (p ω) (ω k))) =
        ((P.map p).prod (ν k)).map (fun qc : β × α ↦ (qc.1, g qc.1 qc.2)) := by
      rw [show (fun ω : ℕ → α ↦ (p ω, g (p ω) (ω k))) = (fun qc : β × α ↦ (qc.1, g qc.1 qc.2)) ∘
          (Prod.map pf id) ∘ (fun ω ↦ (fun j : Fin k ↦ ω j, ω k)) from by ext ω <;> rfl,
        ← Measure.map_map hpair_m ((hpf.prodMap measurable_id).comp
          (hpref.prodMk (measurable_pi_apply k))), ← Measure.map_map (hpf.prodMap measurable_id)
          (hpref.prodMk (measurable_pi_apply k)), hpair0, ← Measure.map_prod_map _ _ hpf
          measurable_id, Measure.map_id, show P.map p = (Measure.pi (fun j : Fin k ↦ ν j)).map pf
          from by
            have hp_eq : p = pf ∘ fun ω (j : Fin k) ↦ ω j := rfl
            rw [hp_eq, ← Measure.map_map hpf hpref, infinitePi_map_fin ν k]]
    ext s hs; rw [hmap_pair, Measure.map_apply hpair_m hs, Measure.prod_apply (hpair_m hs),
      Measure.compProd_apply hs]
    refine lintegral_congr fun q ↦ ?_
    have hm : Measurable (g q) := hg.comp (measurable_const.prodMk measurable_id)
    rw [hκ q, Measure.map_apply hm (hs.preimage measurable_prodMk_left)]; rfl
  filter_upwards [ae_of_ae_map hp.aemeasurable
    (ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := P) hp
      (hg.comp (hp.prodMk (measurable_pi_apply k))) hcompProd)] with ω hω
  exact hω.trans (hκ (p ω))

private lemma hasFDerivAt_quad_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (c₀ v x : E) (d : ℝ) :
    HasFDerivAt (fun t : E ↦ (c / 2) * ‖t - c₀‖ ^ 2 + ⟪v, t⟫_ℝ + d)
      (innerSL ℝ (c • (x - c₀) + v)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hε)
    (by positivity : (0 : ℝ) < |c| + 1))] with h hh
  have hh_lt : ‖h‖ < 2 * ε / (|c| + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
  rw [show ((c / 2) * ‖(x + h) - c₀‖ ^ 2 + ⟪v, x + h⟫_ℝ + d) - ((c / 2) * ‖x - c₀‖ ^ 2 +
        ⟪v, x⟫_ℝ + d) - innerSL ℝ (c • (x - c₀) + v) h = (c / 2) * ‖h‖ ^ 2 by
      rw [show (x + h) - c₀ = (x - c₀) + h by abel, norm_add_sq_real, inner_add_right,
        innerSL_apply_apply, inner_add_left, real_inner_smul_left]; ring,
    Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (sq_nonneg ‖h‖), pow_two]
  have hmul : (|c| + 1) * ‖h‖ < 2 * ε := (lt_div_iff₀' (by positivity : (0 : ℝ) < |c| + 1)).mp hh_lt
  have h1 : |c| * ‖h‖ ≤ 2 * ε := by nlinarith [norm_nonneg h]
  nlinarith [norm_nonneg h]

private lemma strongConvexOn_c_half_norm_sub_sq_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} (hs : Convex ℝ s) (c : ℝ) (c₀ v : E) (d : ℝ) :
    StrongConvexOn s c (fun t : E ↦ (c / 2) * ‖t - c₀‖ ^ 2 + ⟪v, t⟫_ℝ + d) := by
  rw [strongConvexOn_iff_convex,
    show (fun t : E ↦ ((c / 2) * ‖t - c₀‖ ^ 2 + ⟪v, t⟫_ℝ + d) - c / 2 * ‖t‖ ^ 2) =
      fun t : E ↦ ⟪v - c • c₀, t⟫_ℝ + ((c / 2) * ‖c₀‖ ^ 2 + d) from funext fun t ↦ by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_smul_left, real_inner_comm t c₀]; ring]
  exact ((innerSL ℝ (v - c • c₀)).toLinearMap.convexOn hs).add (convexOn_const _ hs)

private lemma abs_clamp_sub_le (lo hi x y : ℝ) :
    |max lo (min hi x) - max lo (min hi y)| ≤ |x - y| :=
  (abs_max_sub_max_le_max _ _ _ _).trans <|
    max_le (by simp) <| (abs_min_sub_min_le_max _ _ _ _).trans <| max_le (by simp) le_rfl

private lemma qb_domain_props :
    qbYset ⊆ flexDomain 1 ∧ qbMset ⊆ Performative.nonnegOrthant 1 ∧ qbYset.Nonempty ∧
      IsCompact qbYset ∧ Convex ℝ qbYset ∧ qbMset.Nonempty ∧ IsCompact qbMset ∧ Convex ℝ qbMset ∧
      (Optimization.prodSetLp qbYset qbMset).Nontrivial := by
  have hYc : IsCompact qbYset := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_Icc.preimage ((PiLp.continuous_apply 2 _ 0).comp
      (WithLp.fstL 2 ℝ _ _).continuous)).inter (isClosed_Icc.preimage
      ((PiLp.continuous_apply 2 _ 0).comp (WithLp.sndL 2 ℝ _ _).continuous)))
    ((Metric.isBounded_closedBall (x := (0 : Y1)) (r := 3)).subset fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      nlinarith [hy.1.1, hy.1.2, hy.2.1, hy.2.2])
  have hMc : IsCompact qbMset := Metric.isCompact_of_isClosed_isBounded
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0))
    ((Metric.isBounded_closedBall (x := (0 : M1)) (r := 2)).subset fun m hm ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]; nlinarith [hm.1, hm.2])
  refine ⟨fun _ hy ↦ by simp [mem_flexDomain_iff, Fin.forall_fin_one, hy.2.1],
    fun _ hm ↦ by simp [Performative.mem_nonnegOrthant_iff, Fin.forall_fin_one, hm.1],
    ⟨0, by simp⟩, hYc, fun y₁ hy₁ y₂ hy₂ a b ha hb _ ↦ ?_, ⟨0, by simp⟩, hMc,
    fun m₁ hm₁ m₂ hm₂ a b ha hb _ ↦ ?_, ⟨0, by simp, WithLp.toLp 2 (0, qbEM), by simp [qbEM],
      fun h ↦ by have := congrArg (fun p : P1 ↦ p.snd 0) h; simp [qbEM] at this⟩⟩
  · simp only [mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc] at hy₁ hy₂ ⊢
    exact ⟨⟨by nlinarith [hy₁.1.1, hy₂.1.1], by nlinarith [hy₁.1.2, hy₂.1.2]⟩,
      ⟨by nlinarith [hy₁.2.1, hy₂.2.1], by nlinarith [hy₁.2.2, hy₂.2.2]⟩⟩
  · simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc] at hm₁ hm₂ ⊢
    exact ⟨by nlinarith [hm₁.1, hm₂.1], by nlinarith [hm₁.2, hm₂.2]⟩

private lemma quadBox_assumption1 {D : Y1 → Measure ↥(unitHyperbox 1)} (y₀ : Y1) (lam₀ : M1)
    (u v : ℝ → ℝ) (hu_cont : Continuous u) (hv_cont : Continuous v) {c L ε : ℝ} (hc : 0 < c)
    (hcL : c ≤ L) (hε : 0 ≤ ε)
    (hLip_uv : ∀ t₁ t₂ : ℝ, |u t₁ - u t₂| ^ 2 + |v t₁ - v t₂| ^ 2 ≤ L ^ 2 * |t₁ - t₂| ^ 2)
    (hW : ∀ y ∈ flexDomain 1, ∀ y' ∈ flexDomain 1,
      TauCeti.wassersteinEDist 1 (D y) (D y') ≤ ENNReal.ofReal (ε * ‖y - y'‖)) :
    let φ := qbPhi c y₀ lam₀ u v
    Assumption1 qbYset qbMset D φ c L ε ∧
      (∀ y lam z, partialGradY φ y lam z = c • (y - y₀) + u (z.1 0) • qbEY) ∧
      (∀ y lam z, partialGradLam φ y lam z = -c • (lam - lam₀) + v (z.1 0) • qbEM) ∧
      ‖qbEY‖ = 1 ∧ ‖qbEM‖ = 1 := by
  intro φ
  have heY : ∀ w : Y1, ⟪qbEY, w⟫_ℝ = w.fst 0 := fun w ↦ by
    rw [WithLp.prod_inner_apply]; simp [qbEY, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have heM : ∀ w : M1, ⟪qbEM, w⟫_ℝ = w 0 := fun w ↦ by
    simp [qbEM, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have heY_n : ‖qbEY‖ = 1 := (sq_eq_one_iff.mp (by
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [qbEY])).resolve_right (by linarith [norm_nonneg qbEY])
  have heM_n : ‖qbEM‖ = 1 := (sq_eq_one_iff.mp (by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [qbEM])).resolve_right
    (by linarith [norm_nonneg qbEM])
  have hdy : ∀ y lam z, HasFDerivAt (fun y' ↦ φ y' lam z)
      (innerSL ℝ (c • (y - y₀) + u (z.1 0) • qbEY)) y := fun y lam z ↦
    (hasFDerivAt_quad_add c y₀ (u (z.1 0) • qbEY) y
      (-(c / 2) * ‖lam - lam₀‖ ^ 2 + v (z.1 0) * (lam 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' ↦ by
        simp only [φ, qbPhi, real_inner_smul_left, heY]; ring)
  have hdl : ∀ y lam z, HasFDerivAt (fun lam' ↦ φ y lam' z)
      (innerSL ℝ (-c • (lam - lam₀) + v (z.1 0) • qbEM)) lam := fun y lam z ↦ by
    have h1 := (hasFDerivAt_quad_add c lam₀ (-(v (z.1 0) • qbEM)) lam
      (-((c / 2) * ‖y - y₀‖ ^ 2 + u (z.1 0) * (y.fst 0)))).neg
    rw [show -(innerSL ℝ (c • (lam - lam₀) + -(v (z.1 0) • qbEM))) =
      innerSL ℝ (-c • (lam - lam₀) + v (z.1 0) • qbEM) from by ext w; simp; ring] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam' ↦ by
      simp only [Pi.neg_apply, φ, qbPhi, inner_neg_left, real_inner_smul_left, heM]; ring)
  have hgy : ∀ y lam z, partialGradY φ y lam z = c • (y - y₀) + u (z.1 0) • qbEY :=
    fun y lam z ↦ partialGradY_eq_of_hasFDerivAt (hdy y lam z)
  have hgl : ∀ y lam z, partialGradLam φ y lam z = -c • (lam - lam₀) + v (z.1 0) • qbEM :=
    fun y lam z ↦ partialGradLam_eq_of_hasFDerivAt (hdl y lam z)
  have hq3 : Continuous (fun q : (Y1 × M1) × ↥(unitHyperbox 1) ↦ q.2.1 0) :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).comp continuous_snd
  refine ⟨(assumption1_iff.mpr ⟨⟨Set.univ, isOpen_univ, subset_univ _, ?_,
    fun y lam _ z ↦ ⟨(hdy y lam z).differentiableAt, (hdl y lam z).differentiableAt⟩, ?_, ?_⟩,
    fun z ↦ ⟨fun lam _ ↦ ?_, fun y _ ↦ ?_⟩, hc.le.trans hcL, ?_, ?_, hε, hW⟩),
    hgy, hgl, heY_n, heM_n⟩
  · have hy0 := (PiLp.continuous_apply 2 _ 0).comp ((WithLp.fstL 2 ℝ _ _).continuous.comp
      (continuous_fst.comp continuous_fst :
        Continuous fun q : (Y1 × M1) × ↥(unitHyperbox 1) ↦ q.1.1))
    have hl0 := (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp continuous_fst :
      Continuous fun q : (Y1 × M1) × ↥(unitHyperbox 1) ↦ q.1.2)
    exact (by dsimp only [φ, qbPhi]; fun_prop :
      Continuous fun q : (Y1 × M1) × ↥(unitHyperbox 1) ↦ φ q.1.1 q.1.2 q.2).continuousOn
  · simp_rw [hgy]
    exact (((continuous_const : Continuous fun _ ↦ c).smul
      ((continuous_fst.comp continuous_fst).sub continuous_const)).add
      ((hu_cont.comp hq3).smul continuous_const)).continuousOn
  · simp_rw [hgl]
    exact (((continuous_const : Continuous fun _ ↦ -c).smul
      ((continuous_snd.comp continuous_fst).sub continuous_const)).add
      ((hv_cont.comp hq3).smul continuous_const)).continuousOn
  · rw [show (fun y ↦ φ y lam z) = fun y ↦ (c / 2) * ‖y - y₀‖ ^ 2 + ⟪u (z.1 0) • qbEY, y⟫_ℝ +
        (-(c / 2) * ‖lam - lam₀‖ ^ 2 + v (z.1 0) * (lam 0)) from funext fun y ↦ by
      simp only [φ, qbPhi, real_inner_smul_left, heY]; ring]
    exact strongConvexOn_c_half_norm_sub_sq_add (convex_flexDomain 1) c y₀ _ _
  · have heq : (-fun lam ↦ (c / 2) * ‖lam - lam₀‖ ^ 2 + ⟪-(v (z.1 0) • qbEM), lam⟫_ℝ +
        (-((c / 2) * ‖y - y₀‖ ^ 2 + u (z.1 0) * (y.fst 0)))) = fun lam ↦ φ y lam z := funext
      fun lam ↦ by
        simp only [Pi.neg_apply, φ, qbPhi, inner_neg_left, real_inner_smul_left, heM]; ring
    rw [← heq]; exact (strongConvexOn_c_half_norm_sub_sq_add
      (Performative.convex_nonnegOrthant 1) c lam₀ _ _).neg
  · intro z p₁ _ p₂ _
    have hsub : stochSaddleGrad φ p₁ z - stochSaddleGrad φ p₂ z = c • (p₁ - p₂) := by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · apply WithLp.ofLp_injective 2; apply Prod.ext <;> ext i <;> simp [hgy] <;> ring
      · ext i; simp [hgl]; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_right hcL (norm_nonneg _)
  · intro p _ z₁ z₂
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hc.le.trans hcL) dist_nonneg),
      norm_stochSaddleGrad_sub_sq, hgy, hgy, hgl, hgl, mul_pow,
      show (c • (p.fst - y₀) + u (z₁.1 0) • qbEY) - (c • (p.fst - y₀) + u (z₂.1 0) • qbEY) =
        (u (z₁.1 0) - u (z₂.1 0)) • qbEY by rw [sub_smul]; abel,
      show (-c • (p.snd - lam₀) + v (z₁.1 0) • qbEM) - (-c • (p.snd - lam₀) + v (z₂.1 0) • qbEM) =
        (v (z₁.1 0) - v (z₂.1 0)) • qbEM by rw [sub_smul]; abel,
      norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      show ‖qbEY‖ ^ 2 = 1 by rw [heY_n]; ring, show ‖qbEM‖ ^ 2 = 1 by rw [heM_n]; ring, mul_one,
      mul_one]
    have hd : |z₁.1 0 - z₂.1 0| ^ 2 ≤ dist z₁ z₂ ^ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs]
    exact (hLip_uv _ _).trans (mul_le_mul_of_nonneg_left hd (sq_nonneg L))

private lemma equilibrium_of_zero_expected_grads {D : Y1 → Measure ↥(unitHyperbox 1)}
    [∀ y, IsProbabilityMeasure (D y)] {φ : Y1 → M1 → ↥(unitHyperbox 1) → ℝ} {μ L ε : ℝ}
    (hμ : 0 < μ) (hA : Assumption1 qbYset qbMset D φ μ L ε) {pBar : P1}
    (hpBar : pBar ∈ Optimization.prodSetLp qbYset qbMset)
    (hy0 : ∫ z, partialGradY φ pBar.fst pBar.snd z ∂(D pBar.fst) = 0)
    (hl0 : ∫ z, partialGradLam φ pBar.fst pBar.snd z ∂(D pBar.fst) = 0) :
    Performative.IsPerformativeSaddleEquilibrium qbYset qbMset D φ pBar.fst pBar.snd := by
  obtain ⟨hY_sub, hM_sub, hY_ne, hY_comp, hY_conv, hM_ne, hM_comp, hM_conv, _⟩ := qb_domain_props
  rw [equilibrium_iff_vi hY_sub hM_sub hY_ne hY_comp.isClosed hY_conv hM_ne hM_comp.isClosed
    hM_conv hμ hA, GameTheory.isVariationalInequalitySol_iff]
  refine ⟨hpBar, fun q _ ↦ ?_⟩
  rw [show ∫ z, stochSaddleGrad φ pBar z ∂(D pBar.fst) = 0 by
    rw [stochSaddleGrad_fun_eq, Performative.integral_saddleGradOp_eq
      (hA.integrable_partialGradY (D pBar.fst) pBar.fst pBar.snd
        (hY_sub hpBar.1) (hM_sub hpBar.2))
      (hA.integrable_partialGradLam (D pBar.fst) pBar.fst pBar.snd
        (hY_sub hpBar.1) (hM_sub hpBar.2)), hy0, hl0, neg_zero]; rfl,
    inner_zero_left]

private lemma quadBox_discrete_grad_moments {α E : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {ν : Measure α} [IsProbabilityMeasure ν] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {zPts : α → ↥(unitHyperbox 1)}
    {g : ↥(unitHyperbox 1) → E} {v₀ e : E} {s : ℝ → ℝ} {m₀ : ℝ} (he : ‖e‖ = 1)
    (hs_cont : Continuous s) (hg : ∀ z, g z = v₀ + s (z.1 0) • e)
    (hsm : ∫ a, s ((zPts a).1 0) ∂ν = m₀) :
    (∫ z, g z ∂(ν.map zPts) = v₀ + m₀ • e) ∧
      (∫ z, ‖g z - ∫ z', g z' ∂(ν.map zPts)‖ ∂(ν.map zPts) = ∫ a, |s ((zPts a).1 0) - m₀| ∂ν) ∧
      (∫ z, ‖g z - ∫ z', g z' ∂(ν.map zPts)‖ ^ 2 ∂(ν.map zPts) =
        ∫ a, |s ((zPts a).1 0) - m₀| ^ 2 ∂ν) := by
  have hg_cont : Continuous g := by
    rw [show g = fun z ↦ v₀ + s (z.1 0) • e from funext hg]
    exact continuous_const.add ((hs_cont.comp ((PiLp.continuous_apply 2 _ 0).comp
      continuous_subtype_val)).smul continuous_const)
  have hm : ∫ z, g z ∂(ν.map zPts) = v₀ + m₀ • e := by
    rw [integral_map (measurable_of_countable zPts).aemeasurable hg_cont.aestronglyMeasurable]
    simp_rw [hg, integral_add (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul, integral_smul_const, hsm]
  have hd : ∀ a, g (zPts a) - (v₀ + m₀ • e) = (s ((zPts a).1 0) - m₀) • e := fun a ↦ by
    rw [hg, sub_smul]; abel
  refine ⟨hm, ?_, ?_⟩
  · rw [hm, integral_map (measurable_of_countable zPts).aemeasurable
      (by fun_prop : Continuous fun z ↦ ‖g z - (v₀ + m₀ • e)‖).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by simp [hd a, norm_smul, he])
  · rw [hm, integral_map (measurable_of_countable zPts).aemeasurable
      (by fun_prop : Continuous fun z ↦ ‖g z - (v₀ + m₀ • e)‖ ^ 2).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by simp [hd a, norm_smul, he])

private lemma quadBox_var_to_dev {D : Y1 → Measure ↥(unitHyperbox 1)}
    [∀ y, IsProbabilityMeasure (D y)] {φ : Y1 → M1 → ↥(unitHyperbox 1) → ℝ} {μ L ε σ : ℝ}
    (hA : Assumption1 qbYset qbMset D φ μ L ε)
    (hvar : StochasticGradVarBound qbYset qbMset D φ σ) :
    StochasticGradDevBound qbYset qbMset D φ σ := by
  obtain ⟨hY_sub, hM_sub, _⟩ := qb_domain_props
  exact hvar.toDevBound
    (fun y hy lam hlam ↦ hA.integrable_partialGradY (D y) y lam (hY_sub hy) (hM_sub hlam))
    (fun y hy lam hlam ↦ hA.integrable_partialGradLam (D y) y lam (hY_sub hy) (hM_sub hlam))
    (fun y hy lam hlam ↦ hA.integrable_sq_partialGradY (D y) y lam (hY_sub hy) (hM_sub hlam))
    (fun y hy lam hlam ↦ hA.integrable_sq_partialGradLam (D y) y lam (hY_sub hy) (hM_sub hlam))

private lemma integral_bool_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂((1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)) =
      (1 / 2 : ℝ) • (f true + f false) := by
  rw [smul_add, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_add]

private lemma integral_fin4_quarter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 4 → E) :
    ∫ c, f c ∂((1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 +
        Measure.dirac 2 + Measure.dirac 3)) = (1 / 4 : ℝ) • (f 0 + f 1 + f 2 + f 3) := by
  have hi : ∀ c : Fin 4, Integrable f ((1 / 4 : ℝ≥0∞) • Measure.dirac c) := fun _ ↦
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [smul_add, smul_add, smul_add, integral_add_measure (((hi 0).add_measure
      (hi 1)).add_measure (hi 2)) (hi 3), integral_add_measure ((hi 0).add_measure (hi 1)) (hi 2),
    integral_add_measure (hi 0) (hi 1), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]; module

private lemma infinitePi_stochIterates {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν]
    (hY_ne : qbYset.Nonempty) (hY_comp : IsComplete qbYset) (hY_conv : Convex ℝ qbYset)
    (hM_ne : qbMset.Nonempty) (hM_comp : IsComplete qbMset) (hM_conv : Convex ℝ qbMset)
    (φ : Y1 → M1 → ↥(unitHyperbox 1) → ℝ) (η : ℝ) (zMap : Y1 → α → ↥(unitHyperbox 1))
    (hz_meas : Measurable (Function.uncurry zMap)) (pBar : P1)
    (hpBar : pBar ∈ Optimization.prodSetLp qbYset qbMset) :
    let D : Y1 → Measure ↥(unitHyperbox 1) := fun y ↦ ν.map (zMap y)
    let pf : ∀ k : ℕ, (Fin k → α) → P1 := Nat.rec (fun _ ↦ pBar) fun k prev u ↦
      stochPrimalDualStep qbYset qbMset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv φ η
        (prev fun j : Fin k ↦ u j.castSucc)
        (zMap (prev fun j : Fin k ↦ u j.castSucc).fst (u (Fin.last k)))
    IsStochPrimalDualIterates qbYset qbMset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η
      (Measure.infinitePi fun _ : ℕ ↦ ν) (fun k ω ↦ pf k fun j : Fin k ↦ ω j)
      (fun k ω ↦ zMap (pf k fun j : Fin k ↦ ω j).fst (ω k)) := by
  intro D pf k
  have hpm : Measurable (fun ω : ℕ → α ↦ pf k fun j : Fin k ↦ ω j) :=
    (measurable_of_countable (pf k)).comp
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j : ℕ))
  refine ⟨Filter.Eventually.of_forall fun _ ↦ by
      cases k with
      | zero => exact hpBar
      | succ _ => exact stochPrimalDualStep_mem _ _ _ _ _ _ _ _ _ _ _ _,
    Filter.Eventually.of_forall fun _ ↦ rfl, hpm, (hz_meas.comp
      (((WithLp.fstL 2 ℝ Y1 M1).continuous.measurable.comp hpm).prodMk
        (measurable_pi_apply k))).aemeasurable,
    condDistrib_infinitePi_prefix (fun _ : ℕ ↦ ν) k (measurable_of_countable (pf k))
      (g := fun (q : P1) (a : α) ↦ zMap q.fst a) (hz_meas.comp
        (((WithLp.fstL 2 ℝ Y1 M1).continuous.measurable.comp measurable_fst).prodMk
          measurable_snd))⟩

/-- **Nontrivial stochastic witness for Theorem 1**: exhibits `ε > 0`, `σ > 0`, nontrivial compact
convex `Yset, Mset`, and genuine i.i.d. `Measure.infinitePi` Bernoulli iterates `(ℕ → Bool)`. -/
theorem th1_nontrivial_stochastic_witness :
    ∃ (Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
      (Mset : Set (EuclideanSpace ℝ (Fin 1))) (hY_ne : Yset.Nonempty) (hY_comp : IsCompact Yset)
      (hY_conv : Convex ℝ Yset) (hM_ne : Mset.Nonempty) (hM_comp : IsCompact Mset)
      (hM_conv : Convex ℝ Mset) (D : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ
        (Fin 1)) → Measure ↥(unitHyperbox 1)) (_ : ∀ y, IsProbabilityMeasure (D y))
      (φ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1) → ↥(unitHyperbox 1) → ℝ) (pBar : WithLp 2 ((WithLp 2
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) × EuclideanSpace ℝ (Fin 1)))
      (p : ℕ → (ℕ → Bool) → WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ
        (Fin 1))) × EuclideanSpace ℝ (Fin 1))) (z : ℕ → (ℕ → Bool) → ↥(unitHyperbox 1))
      (μBool : Measure Bool) (_ : IsProbabilityMeasure μBool),
      let μ : ℝ := 2; let L : ℝ := 2; let ε : ℝ := 1 / 2; let η : ℝ := 1 / 2; let σ : ℝ := 1
      let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μBool
      let ϱ : ℝ := Performative.performativeContractionFactor μ L ε η
      μBool {true} = 1 / 2 ∧ μBool {false} = 1 / 2 ∧ Yset ⊆ flexDomain 1 ∧
        Mset ⊆ Performative.nonnegOrthant 1 ∧ (Optimization.prodSetLp Yset Mset).Nontrivial ∧
        0 < ε ∧ 0 < σ ∧ 0 < μ ∧ ε * L / μ < 1 ∧ 0 < η ∧
        η < 2 * (μ - ε * L) / (L ^ 2 * (1 - ε ^ 2)) ∧ Assumption1 Yset Mset D φ μ L ε ∧
        StochasticGradVarBound Yset Mset D φ σ ∧ StochasticGradDevBound Yset Mset D φ σ ∧
        Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd ∧
        IsStochPrimalDualIterates Yset Mset hY_ne hY_comp.isComplete hY_conv hM_ne
          hM_comp.isComplete hM_conv D φ η P p z ∧
        Filter.limsup (fun k ↦ ∫ ω, ‖p k ω - pBar‖ ∂P) Filter.atTop ≤ η * σ / (1 - ϱ) := by
  obtain ⟨hY_sub, hM_sub, hY_ne, hY_comp, hY_conv, hM_ne, hM_comp, hM_conv, hnt⟩ := qb_domain_props
  let pBar : P1 := WithLp.toLp 2 (0, qbEM)
  let clip : ℝ → ℝ := fun t ↦ max (-1 / 2 : ℝ) (min (1 / 2) ((1 / 2 : ℝ) * t))
  let zMap : Y1 → Bool → ↥(unitHyperbox 1) := fun y b ↦
    ⟨WithLp.toLp 2 (fun _ ↦ clip (y.fst 0) + (if b then (1 / 2 : ℝ) else (-1 / 2 : ℝ))), by
      rw [mem_unitHyperbox_iff]; intro _
      have hc : clip (y.fst 0) ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
        exact ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩
  let μBool : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hμBool_prob : IsProbabilityMeasure μBool := ⟨by simp [μBool, ENNReal.inv_two_add_inv_two]⟩
  let D : Y1 → Measure ↥(unitHyperbox 1) := fun y ↦ μBool.map (zMap y)
  have hW : ∀ y ∈ flexDomain 1, ∀ y' ∈ flexDomain 1,
      TauCeti.wassersteinEDist 1 (D y) (D y') ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ‖y - y'‖) := by
    intro y _ y' _
    have hπ : TauCeti.IsCoupling (μBool.map fun b ↦ (zMap y b, zMap y' b)) (D y) (D y') :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst (measurable_of_countable _)]; rfl,
       by rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_countable _)]; rfl⟩
    refine (TauCeti.wassersteinEDist_le hπ 1).trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm,
      lintegral_map measurable_edist.eNorm (measurable_of_countable _)]
    · refine (lintegral_mono fun b ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
      rw [eNorm_eq_self, edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
      have hd : dist (zMap y b) (zMap y' b) = |clip (y.fst 0) - clip (y'.fst 0)| := by
        rw [Subtype.dist_eq, dist_eq_norm, PiLp.norm_eq_of_L2]
        simp [zMap, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      have hfst0 : |y.fst 0 - y'.fst 0| ≤ ‖y.fst - y'.fst‖ := (sq_le_sq₀ (abs_nonneg _)
        (norm_nonneg _)).mp (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp)
      have hfst := hfst0.trans (by simpa only [dist_eq_norm] using WithLp.dist_fst_le y y')
      rw [hd]; exact ((abs_clamp_sub_le _ _ _ _).trans (by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)])).trans
        (mul_le_mul_of_nonneg_left hfst (by norm_num))
    · exact continuous_edist.measurable.aestronglyMeasurable
  let φ := qbPhi 2 0 qbEM (fun t ↦ t) (fun t ↦ t)
  obtain ⟨hA, hgy_eq, hglam_eq, heY_n, heM_n⟩ := quadBox_assumption1 (D := D) 0 qbEM (fun t ↦ t)
    (fun t ↦ t) continuous_id continuous_id (c := 2) (L := 2) (ε := 1 / 2) (by norm_num) le_rfl
    (by norm_num) (fun t₁ t₂ ↦ by nlinarith [sq_nonneg (t₁ - t₂)]) hW
  have hz_mean : ∀ y, ∫ b, (zMap y b).1 0 ∂μBool = clip (y.fst 0) := fun y ↦ by
    rw [integral_bool_half]; simp only [zMap, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]; ring
  have hvar : StochasticGradVarBound qbYset qbMset D φ 1 := by
    rw [stochasticGradVarBound_iff]; refine ⟨zero_le_one, fun y _ lam _ ↦ ⟨?_, ?_⟩⟩
    · rw [(quadBox_discrete_grad_moments heY_n continuous_id (hgy_eq y lam) (hz_mean y)).2.2,
        integral_bool_half]; simp [zMap]; norm_num
    · rw [(quadBox_discrete_grad_moments heM_n continuous_id (hglam_eq y lam) (hz_mean y)).2.2,
        integral_bool_half]; simp [zMap]; norm_num
  have hclip0 : clip 0 = 0 := by simp [clip]; norm_num
  have hpBar_eqm := equilibrium_of_zero_expected_grads (by norm_num) hA (pBar := pBar)
    ⟨by simp [pBar], by simp [pBar, qbEM]⟩
    (by rw [(quadBox_discrete_grad_moments heY_n continuous_id (hgy_eq pBar.fst pBar.snd)
      (hz_mean pBar.fst)).1]; simp [pBar, hclip0])
    (by rw [(quadBox_discrete_grad_moments heM_n continuous_id (hglam_eq pBar.fst pBar.snd)
      (hz_mean pBar.fst)).1]; simp [pBar, hclip0])
  have hc1 : Continuous (fun qb : Y1 × Bool ↦ fun _ : Fin 1 ↦
      clip (qb.1.fst 0) + (if qb.2 then (1 / 2 : ℝ) else (-1 / 2 : ℝ))) :=
    continuous_pi fun _ ↦ (by fun_prop : Continuous fun qb : Y1 × Bool ↦ clip (qb.1.fst 0)).add
      ((continuous_of_discreteTopology : Continuous fun b : Bool ↦
        if b then (1 / 2 : ℝ) else (-1 / 2 : ℝ)).comp continuous_snd)
  have hit := infinitePi_stochIterates μBool hY_ne hY_comp.isComplete hY_conv hM_ne
    hM_comp.isComplete hM_conv φ (1 / 2) zMap (Continuous.subtype_mk
      ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)).comp hc1) _).measurable
    pBar ⟨by simp [pBar], by simp [pBar, qbEM]⟩
  exact ⟨qbYset, qbMset, hY_ne, hY_comp, hY_conv, hM_ne, hM_comp, hM_conv, D,
    fun _ ↦ inferInstance, φ, pBar, _, _, μBool, hμBool_prob, by simp [μBool], by simp [μBool],
    hY_sub, hM_sub, hnt, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hA, hvar, quadBox_var_to_dev hA hvar, hpBar_eqm, hit,
    (th1_stochastic_primal_dual_convergence_of_varBound hY_sub hM_sub hY_ne hY_comp hY_conv hM_ne
      hM_comp hM_conv hnt (by norm_num) hA hvar (by norm_num) (by norm_num) (by norm_num)
      hpBar_eqm hit).2.2.2⟩

/-- **Errata counterexample to equality in Theorem 1**: for deterministic `D y = δ₀` with
`σ = 1 > 0` satisfying `StochasticGradVarBound` and `Assumption1`, `limsup = 0 ≠ η * σ / (1 - ϱ)`.
-/
theorem errata_th1_equality_counterexample :
    ∃ (Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
      (Mset : Set (EuclideanSpace ℝ (Fin 1))) (hY_ne : Yset.Nonempty) (hY_comp : IsCompact Yset)
      (hY_conv : Convex ℝ Yset) (hM_ne : Mset.Nonempty) (hM_comp : IsCompact Mset)
      (hM_conv : Convex ℝ Mset) (φ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ
        (Fin 1)) → EuclideanSpace ℝ (Fin 1) → ↥(unitHyperbox 1) → ℝ) (pBar : WithLp 2 ((WithLp 2
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) × EuclideanSpace ℝ (Fin 1)))
      (p : ℕ → Unit → WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) ×
        EuclideanSpace ℝ (Fin 1))) (z : ℕ → Unit → ↥(unitHyperbox 1)),
      let D : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
          Measure ↥(unitHyperbox 1) := fun _ ↦ Measure.dirac ⟨0, zero_mem_unitHyperbox 1⟩
      let P : Measure Unit := Measure.dirac ()
      let μ : ℝ := 1; let L : ℝ := 1; let ε : ℝ := 0; let η : ℝ := 1; let σ : ℝ := 1
      let ϱ : ℝ := Performative.performativeContractionFactor μ L ε η
      Yset ⊆ flexDomain 1 ∧ Mset ⊆ Performative.nonnegOrthant 1 ∧
        (Optimization.prodSetLp Yset Mset).Nontrivial ∧ 0 < σ ∧ 0 < μ ∧ ε * L / μ < 1 ∧ 0 < η ∧
        η < 2 * (μ - ε * L) / (L ^ 2 * (1 - ε ^ 2)) ∧ Assumption1 Yset Mset D φ μ L ε ∧
        StochasticGradVarBound Yset Mset D φ σ ∧ StochasticGradDevBound Yset Mset D φ σ ∧
        Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd ∧
        IsStochPrimalDualIterates Yset Mset hY_ne hY_comp.isComplete hY_conv hM_ne
          hM_comp.isComplete hM_conv D φ η P p z ∧
        Filter.limsup (fun k ↦ ∫ ω, ‖p k ω - pBar‖ ∂P) Filter.atTop = 0 ∧
        Filter.limsup (fun k ↦ ∫ ω, ‖p k ω - pBar‖ ∂P) Filter.atTop ≠ η * σ / (1 - ϱ) := by
  obtain ⟨hY_sub, hM_sub, hY_ne, hY_comp, hY_conv, hM_ne, hM_comp, hM_conv, hnt⟩ := qb_domain_props
  let z₀ : ↥(unitHyperbox 1) := ⟨0, zero_mem_unitHyperbox 1⟩
  let D : Y1 → Measure ↥(unitHyperbox 1) := fun _ ↦ Measure.dirac z₀
  let φ := qbPhi 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
  obtain ⟨hA, hgy_eq, hglam_eq, _, _⟩ := quadBox_assumption1 (D := D) 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
    continuous_const continuous_const (c := 1) (L := 1) (ε := 0) zero_lt_one le_rfl le_rfl
    (fun t₁ t₂ ↦ by norm_num; exact sq_nonneg (t₁ - t₂)) (fun _ _ _ _ ↦ by simp [D])
  have hvar : StochasticGradVarBound qbYset qbMset D φ 1 := by
    rw [stochasticGradVarBound_iff]; exact ⟨zero_le_one, fun _ _ _ _ ↦ by simp [D]⟩
  have hpBar_eqm := equilibrium_of_zero_expected_grads zero_lt_one hA (pBar := 0) ⟨by simp, by simp⟩
    (by simp [D, hgy_eq]) (by simp [D, hglam_eq])
  let P : Measure Unit := Measure.dirac ()
  let p : ℕ → Unit → P1 := fun _ _ ↦ 0; let z : ℕ → Unit → ↥(unitHyperbox 1) := fun _ _ ↦ z₀
  have hstep : stochPrimalDualStep qbYset qbMset hY_ne hY_comp.isComplete hY_conv hM_ne
      hM_comp.isComplete hM_conv φ 1 0 z₀ = 0 := by
    rw [stochPrimalDualStep_def, show stochSaddleGrad φ 0 z₀ = 0 by
        apply WithLp.ofLp_injective 2; apply Prod.ext
        · change (stochSaddleGrad φ 0 z₀).fst = _; rw [stochSaddleGrad_fst]; simp [φ, hgy_eq]
        · change (stochSaddleGrad φ 0 z₀).snd = _; rw [stochSaddleGrad_snd]; simp [φ, hglam_eq],
      smul_zero, sub_zero]
    exact GameTheory.hilbertProjection_eq_self _ _ _ ⟨hpBar_eqm.1, hpBar_eqm.2.1⟩
  have hae : ∀ᵐ x ∂(P.map fun _ : Unit ↦ (0 : P1)),
      ProbabilityTheory.condDistrib (fun _ : Unit ↦ z₀) (fun _ : Unit ↦ (0 : P1)) P x =
        (ProbabilityTheory.Kernel.const P1 (Measure.dirac z₀)) x :=
    ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := P)
      measurable_const measurable_const (by
        rw [Measure.compProd_const, Measure.map_const, measure_univ, one_smul,
          Measure.map_const, measure_univ, one_smul, Measure.prod_dirac,
          Measure.map_dirac' measurable_prodMk_right])
  have hit : IsStochPrimalDualIterates qbYset qbMset hY_ne hY_comp.isComplete hY_conv hM_ne
      hM_comp.isComplete hM_conv D φ 1 P p z := fun k ↦
    ⟨Filter.Eventually.of_forall fun _ ↦ ⟨hpBar_eqm.1, hpBar_eqm.2.1⟩,
     Filter.Eventually.of_forall fun _ ↦ hstep.symm, measurable_const,
     measurable_const.aemeasurable, ae_of_ae_map measurable_const.aemeasurable hae⟩
  have hlim : Filter.limsup (fun k ↦ ∫ ω, ‖p k ω - 0‖ ∂P) Filter.atTop = 0 := by simp [p, P]
  have hne : (0 : ℝ) ≠ 1 * 1 / (1 - Performative.performativeContractionFactor 1 1 0 1) := by
    rw [Performative.performativeContractionFactor_def]; norm_num
  refine ⟨qbYset, qbMset, hY_ne, hY_comp, hY_conv, hM_ne, hM_comp, hM_conv, φ, 0, p, z, ?_⟩
  exact ⟨hY_sub, hM_sub, hnt, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one, by norm_num,
    hA, hvar, quadBox_var_to_dev hA hvar, hpBar_eqm, hit, hlim, hlim ▸ hne⟩

/-- **Errata counterexample to `η * σ / (1 - ϱ)` under literal deviation bound**: on `ℕ → Fin 4`
with `Measure.infinitePi`, `n = 1, m = 1, μ = 1, L = 1, ε = 0, η = 1, σ = 1 / 10`, all hypotheses
of Theorem 1 and literal `StochasticGradDevBound` hold, yet `limsup = √2 * σ > η * σ / (1 - ϱ)`.
-/
theorem errata_th1_sqrt2_counterexample :
    ∃ (Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
      (Mset : Set (EuclideanSpace ℝ (Fin 1))) (hY_ne : Yset.Nonempty) (hY_comp : IsCompact Yset)
      (hY_conv : Convex ℝ Yset) (hM_ne : Mset.Nonempty) (hM_comp : IsCompact Mset)
      (hM_conv : Convex ℝ Mset) (D : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ
        (Fin 1)) → Measure ↥(unitHyperbox 1)) (_ : ∀ y, IsProbabilityMeasure (D y))
      (φ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1) → ↥(unitHyperbox 1) → ℝ) (pBar : WithLp 2 ((WithLp 2
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) × EuclideanSpace ℝ (Fin 1)))
      (p : ℕ → (ℕ → Fin 4) → WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ
        (Fin 1))) × EuclideanSpace ℝ (Fin 1))) (z : ℕ → (ℕ → Fin 4) → ↥(unitHyperbox 1))
      (μ₄ : Measure (Fin 4)) (_ : IsProbabilityMeasure μ₄),
      let μ : ℝ := 1; let L : ℝ := 1; let ε : ℝ := 0; let η : ℝ := 1; let σ : ℝ := 1 / 10
      let P : Measure (ℕ → Fin 4) := Measure.infinitePi fun _ : ℕ ↦ μ₄
      let ϱ : ℝ := Performative.performativeContractionFactor μ L ε η
      (∀ c : Fin 4, μ₄ {c} = 1 / 4) ∧ Yset ⊆ flexDomain 1 ∧ Mset ⊆ Performative.nonnegOrthant 1 ∧
        (Optimization.prodSetLp Yset Mset).Nontrivial ∧ 0 < μ ∧ ε * L / μ < 1 ∧ 0 < η ∧
        η < 2 * (μ - ε * L) / (L ^ 2 * (1 - ε ^ 2)) ∧ Assumption1 Yset Mset D φ μ L ε ∧
        StochasticGradDevBound Yset Mset D φ σ ∧
        Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd ∧
        IsStochPrimalDualIterates Yset Mset hY_ne hY_comp.isComplete hY_conv hM_ne
          hM_comp.isComplete hM_conv D φ η P p z ∧
        Filter.limsup (fun k ↦ ∫ ω, ‖p k ω - pBar‖ ∂P) Filter.atTop = Real.sqrt 2 * σ ∧
        η * σ / (1 - ϱ) < Filter.limsup (fun k ↦ ∫ ω, ‖p k ω - pBar‖ ∂P) Filter.atTop := by
  obtain ⟨hY_sub, hM_sub, hY_ne, hY_comp, hY_conv, hM_ne, hM_comp, hM_conv, hnt⟩ := qb_domain_props
  let yBar : Y1 := WithLp.toLp 2 (0, qbEM); let pBar : P1 := WithLp.toLp 2 (yBar, qbEM)
  let a : ℝ := Real.sqrt 2 * (1 / 10 : ℝ); have ha_pos : 0 < a := by positivity
  let r₁ : ℝ → ℝ := fun t ↦ max (-1 : ℝ) (min 1 (-3 * t - 2))
  let r₂ : ℝ → ℝ := fun t ↦ max (0 : ℝ) (min 1 ((3 * t + 1) / 2))
  let ramp : ℝ → ℝ := fun t ↦ r₁ t + r₂ t
  let u : ℝ → ℝ := fun t ↦ a * ramp t; let v : ℝ → ℝ := fun t ↦ a * ramp (-t)
  have hramp_cont : Continuous ramp := by fun_prop
  have hsc : ∀ s₁ s₂ : ℝ, |a * ramp s₁ - a * ramp s₂| ≤ (9 / 2 : ℝ) * a * |s₁ - s₂| :=
    fun s₁ s₂ ↦ by
      have h1 : |r₁ s₁ - r₁ s₂| ≤ 3 * |s₁ - s₂| := (abs_clamp_sub_le (-1) 1 _ _).trans <| by
        rw [show (-3 * s₁ - 2) - (-3 * s₂ - 2) = -3 * (s₁ - s₂) by ring, abs_mul]; norm_num
      have h2 : |r₂ s₁ - r₂ s₂| ≤ (3 / 2 : ℝ) * |s₁ - s₂| := (abs_clamp_sub_le 0 1 _ _).trans <| by
        rw [show (3 * s₁ + 1) / 2 - (3 * s₂ + 1) / 2 = (3 / 2 : ℝ) * (s₁ - s₂) by ring, abs_mul]
        norm_num
      have hr : |ramp s₁ - ramp s₂| ≤ (9 / 2 : ℝ) * |s₁ - s₂| :=
        (show ramp s₁ - ramp s₂ = (r₁ s₁ - r₁ s₂) + (r₂ s₁ - r₂ s₂) by dsimp [ramp]; ring) ▸
          (abs_add_le _ _).trans (by linarith)
      rw [← mul_sub, abs_mul, abs_of_pos ha_pos]
      exact (mul_le_mul_of_nonneg_left hr ha_pos.le).trans_eq (by ring)
  have hLip_uv : ∀ t₁ t₂ : ℝ, |u t₁ - u t₂| ^ 2 + |v t₁ - v t₂| ^ 2 ≤ 1 ^ 2 * |t₁ - t₂| ^ 2 := by
    intro t₁ t₂; have ha2 : a ^ 2 = 2 / 100 := by
      simp [a, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hv : |v t₁ - v t₂| ≤ (9 / 2 : ℝ) * a * |t₁ - t₂| := by
      simpa only [v, show -t₁ - -t₂ = -(t₁ - t₂) by ring, abs_neg] using hsc (-t₁) (-t₂)
    have hnum : 2 * ((9 / 2 : ℝ) * a * |t₁ - t₂|) ^ 2 = (81 / 100 : ℝ) * |t₁ - t₂| ^ 2 := by
      rw [mul_pow, mul_pow, ha2]; ring
    linarith [sq_nonneg |t₁ - t₂|, pow_le_pow_left₀ (abs_nonneg _) (hsc t₁ t₂) 2,
      pow_le_pow_left₀ (abs_nonneg _) hv 2, hnum]
  let coord : Fin 4 → ℝ := ![(-1 : ℝ), -1 / 3, 1 / 3, 1]
  let zPts : Fin 4 → ↥(unitHyperbox 1) := fun c ↦ ⟨WithLp.toLp 2 (fun _ ↦ coord c), by
    rw [mem_unitHyperbox_iff]; intro _; fin_cases c <;> simp [coord] <;> norm_num⟩
  let μ₄ : Measure (Fin 4) :=
    (1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
  have hμ₄_prob : IsProbabilityMeasure μ₄ := ⟨by
    simp only [μ₄, smul_apply, add_apply, Measure.dirac_apply, smul_eq_mul]
    norm_num [ENNReal.inv_mul_cancel]⟩
  let D : Y1 → Measure ↥(unitHyperbox 1) := fun _ ↦ μ₄.map zPts
  let φ := qbPhi 1 yBar qbEM u v
  have hu_cont : Continuous u := continuous_const.mul hramp_cont
  have hv_cont : Continuous v := continuous_const.mul (hramp_cont.comp continuous_neg)
  obtain ⟨hA, hgy_eq, hglam_eq, heY_n, heM_n⟩ := quadBox_assumption1 (D := D) yBar qbEM u v
    hu_cont hv_cont (c := 1) (L := 1) (ε := 0) zero_lt_one le_rfl le_rfl hLip_uv
    (fun _ _ _ _ ↦ by simp [D])
  have hu_vals : u (coord 0) = a ∧ u (coord 1) = -a ∧ u (coord 2) = 0 ∧ u (coord 3) = 0 := by
    simp [u, ramp, r₁, r₂, coord]; norm_num
  have hv_vals : v (coord 0) = 0 ∧ v (coord 1) = 0 ∧ v (coord 2) = -a ∧ v (coord 3) = a := by
    simp [v, ramp, r₁, r₂, coord]; norm_num
  have hu_mean : ∫ c, u ((zPts c).1 0) ∂μ₄ = 0 := by
    rw [integral_fin4_quarter]; simp [zPts, hu_vals]
  have hv_mean : ∫ c, v ((zPts c).1 0) ∂μ₄ = 0 := by
    rw [integral_fin4_quarter]; simp [zPts, hv_vals]
  have hsr : (1 / 4 : ℝ) * (a + a + 0 + 0) = (1 / 10 : ℝ) / Real.sqrt 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    dsimp [a]; field_simp; nlinarith [h2]
  have hdev : StochasticGradDevBound qbYset qbMset D φ (1 / 10) := by
    rw [stochasticGradDevBound_iff]; refine ⟨by norm_num, fun y _ lam _ ↦ ⟨?_, ?_⟩⟩
    · rw [(quadBox_discrete_grad_moments heY_n hu_cont (hgy_eq y lam) hu_mean).2.1,
        integral_fin4_quarter]; simpa [zPts, hu_vals, abs_of_pos ha_pos] using hsr.le
    · rw [(quadBox_discrete_grad_moments heM_n hv_cont (hglam_eq y lam) hv_mean).2.1,
        integral_fin4_quarter]; simpa [zPts, hv_vals, abs_of_pos ha_pos] using hsr.le
  have hpBar_eqm := equilibrium_of_zero_expected_grads zero_lt_one hA (pBar := pBar)
    ⟨by simp [pBar, yBar, qbEM], by simp [pBar, qbEM]⟩
    (by rw [(quadBox_discrete_grad_moments heY_n hu_cont (hgy_eq pBar.fst pBar.snd) hu_mean).1]
        simp [pBar])
    (by rw [(quadBox_discrete_grad_moments heM_n hv_cont (hglam_eq pBar.fst pBar.snd) hv_mean).1]
        simp [pBar])
  let pf : ∀ k : ℕ, (Fin k → Fin 4) → P1 := Nat.rec (fun _ ↦ pBar) fun k prev u ↦
    stochPrimalDualStep qbYset qbMset hY_ne hY_comp.isComplete hY_conv hM_ne hM_comp.isComplete
      hM_conv φ 1 (prev fun j : Fin k ↦ u j.castSucc) (zPts (u (Fin.last k)))
  let p : ℕ → (ℕ → Fin 4) → P1 := fun k ω ↦ pf k fun j : Fin k ↦ ω j
  have hit := infinitePi_stochIterates μ₄ hY_ne hY_comp.isComplete hY_conv hM_ne hM_comp.isComplete
    hM_conv φ 1 (fun _ c ↦ zPts c) ((measurable_of_countable zPts).comp measurable_snd)
    pBar ⟨by simp [pBar, yBar, qbEM], by simp [pBar, qbEM]⟩
  have hstep_norm : ∀ q (c : Fin 4), ‖stochPrimalDualStep qbYset qbMset hY_ne hY_comp.isComplete
      hY_conv hM_ne hM_comp.isComplete hM_conv φ 1 q (zPts c) - pBar‖ = a := fun q c ↦ by
    let target := pBar - WithLp.toLp 2 (u (coord c) • qbEY, -(v (coord c) • qbEM))
    have hpre : q - (1 : ℝ) • stochSaddleGrad φ q (zPts c) = target := by
      have hss : stochSaddleGrad φ q (zPts c) = WithLp.toLp 2
          (q.fst - yBar + u (coord c) • qbEY, -(-(q.snd - qbEM) + v (coord c) • qbEM)) := by
        apply WithLp.ofLp_injective 2; apply Prod.ext
        · change (stochSaddleGrad φ q (zPts c)).fst = _
          rw [stochSaddleGrad_fst]; simp [φ, hgy_eq, zPts]
        · change (stochSaddleGrad φ q (zPts c)).snd = _
          rw [stochSaddleGrad_snd]; simp [φ, hglam_eq, zPts]
      rw [hss]; apply WithLp.ofLp_injective 2; apply Prod.ext
      · apply WithLp.ofLp_injective 2; apply Prod.ext <;> ext i <;>
          simp [target, pBar, yBar, qbEM, qbEY]
      · ext i; simp [target, pBar, qbEM]; ring
    have ha_le : a ≤ 1 := by
      have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      dsimp [a]; linarith
    have hu_bd : |u (coord c)| ≤ a := by
      fin_cases c <;> simp [hu_vals, abs_of_pos ha_pos, ha_pos.le]
    have hv_bd : |v (coord c)| ≤ a := by
      fin_cases c <;> simp [hv_vals, abs_of_pos ha_pos, ha_pos.le]
    have ht_mem : target ∈ Optimization.prodSetLp qbYset qbMset := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_Icc, show (target.fst).fst 0 = -u (coord c) by
          simp [target, pBar, yBar, qbEY, qbEM]]
        have hc := abs_le.mp hu_bd; exact ⟨by linarith, by linarith⟩
      · rw [mem_Icc, show (target.fst).snd 0 = 1 by
          simp [target, pBar, yBar, qbEY, qbEM]]; norm_num
      · change target.snd 0 ∈ Icc (0 : ℝ) 2
        rw [mem_Icc, show target.snd 0 = 1 + v (coord c) by simp [target, pBar, qbEM]]
        have hc := abs_le.mp hv_bd; exact ⟨by linarith, by linarith⟩
    rw [stochPrimalDualStep_def, hpre, GameTheory.hilbertProjection_eq_self _ _ _ ht_mem,
      show target - pBar = -WithLp.toLp 2 (u (coord c) • qbEY, -(v (coord c) • qbEM)) by
        simp [target], norm_neg, ← sq_eq_sq₀ (norm_nonneg _) ha_pos.le,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, show ‖qbEY‖ ^ 2 = 1 by rw [heY_n]; ring,
      show ‖qbEM‖ ^ 2 = 1 by rw [heM_n]; ring, mul_one]
    fin_cases c <;> simp [hu_vals, hv_vals]
  have hlim : Filter.limsup (fun k ↦ ∫ ω, ‖p k ω - pBar‖ ∂(Measure.infinitePi fun _ : ℕ ↦ μ₄))
      Filter.atTop = a := (tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun k hk ↦ by
      cases k with
      | zero => simp at hk
      | succ k' =>
        have hconst : ∀ ω, ‖p (k' + 1) ω - pBar‖ = a := fun ω ↦ hstep_norm _ (ω k')
        simp_rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]⟩).symm).limsup_eq
  have hlt : 1 * (1 / 10 : ℝ) / (1 - Performative.performativeContractionFactor 1 1 0 1) < a := by
    rw [Performative.performativeContractionFactor_def]
    have h12 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp [a]; norm_num; linarith
  exact ⟨qbYset, qbMset, hY_ne, hY_comp, hY_conv, hM_ne, hM_comp, hM_conv, D,
    fun _ ↦ inferInstance, φ, pBar, p, _, μ₄, hμ₄_prob, fun c ↦ by fin_cases c <;> simp [μ₄],
    hY_sub, hM_sub, hnt, zero_lt_one, by norm_num, zero_lt_one, by norm_num, hA, hdev, hpBar_eqm,
    hit, hlim, hlim ▸ hlt⟩

end WitnessesAndErrata

end Papers.arxiv_2403_03847
