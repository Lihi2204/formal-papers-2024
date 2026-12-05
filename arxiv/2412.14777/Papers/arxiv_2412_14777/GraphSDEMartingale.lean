module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Itoh, "Narayana numbers in
   "explicit sufficient invariants for an interacting particle system ( by Itoh, Mallows, and
   Shepp)"", arXiv:2412.14777 (v1), https://arxiv.org/abs/2412.14777v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14777.GraphSDE

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FiniteDimIto
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Multivariate Polynomial Itô Formula and Narayana Martingale Invariants

Formalizes the multivariate polynomial Itô formula and polynomial martingale invariants of
Sections 1 and 2 of Yoshiaki Itoh, *"Narayana numbers in 'explicit sufficient invariants for an
interacting particle system (by Itoh, Mallows, and Shepp)'"* (`arXiv:2412.14777v1`), building on
`Papers.arxiv_2412_14777.GraphSDE`:

* Multivariate polynomial Itô formula (`main.tex`, lines 122–128) for any polynomial
  $Y \in \mathbb{R}[X_i : i \in V]$ evaluated along a weak graph diffusion solution
  `IsGraphDiffusionSolution`.
* `MeasureTheory.Martingale` property for arbitrary zero-drift polynomials (`itoDrift G Y = 0`)
  and for the Narayana martingale invariants $Y_n(X(t))$ (`main.tex`, lines 104–105, 150–156).

All proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_14777.IsGraphDiffusionSolution.eval_mvPolynomial`: multivariate polynomial
  Itô formula showing $Y(X(t))$ is an $L^2$ multi-Brownian Itô process with drift
  `itoDrift G Y`.
* `Papers.arxiv_2412_14777.IsGraphDiffusionSolution.martingale_eval_of_itoDrift_eq_zero`: any
  polynomial $Y$ with `itoDrift G Y = 0` yields a `MeasureTheory.Martingale` $t \mapsto Y(X(t))$.
* `Papers.arxiv_2412_14777.IsGraphDiffusionSolution.martingale_narayanaMartingalePoly`:
  martingale property of the Narayana polynomial invariants $Y_n(X(t))$ on $S_2$.
-/

public section

namespace Papers.arxiv_2412_14777

open Finset MeasureTheory MvPolynomial ProbabilityTheory SimpleGraph TauCeti TauCeti.Probability
open scoped NNReal

noncomputable section

/-! ### Multivariate polynomial Itô formula and zero-drift polynomial martingales -/

section MultivariatePolynomialIto

variable {V : Type*}

private lemma pderiv_X_eq_ite [DecidableEq V] (j k : V) :
    pderiv j (MvPolynomial.X k : MvPolynomial V ℝ) = if k = j then 1 else 0 := by
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp [hkj, pderiv_X_of_ne hkj]

private lemma isStronglyPredictable_eval_mvPolynomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → V → ℝ}
    (hX : ∀ i : V, IsStronglyPredictable ℱ (fun t ω ↦ X t ω i))
    (Q : MvPolynomial V ℝ) :
    IsStronglyPredictable ℱ (fun t ω ↦ MvPolynomial.eval (X t ω) Q) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ MvPolynomial.eval (X p.1 p.2) Q)
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simpa only [eval_C] using stronglyMeasurable_const
  | add p q ihp ihq =>
    have heq : (fun p_1 : ℝ≥0 × Ω ↦ MvPolynomial.eval (X p_1.1 p_1.2) (p + q)) =
        (fun p_1 ↦ MvPolynomial.eval (X p_1.1 p_1.2) p) +
          fun p_1 ↦ MvPolynomial.eval (X p_1.1 p_1.2) q := by
      ext p_1
      simp only [eval_add, Pi.add_apply]
    rw [heq]
    exact ihp.add ihq
  | mul_X p k ihp =>
    have heq : (fun p_1 : ℝ≥0 × Ω ↦ MvPolynomial.eval (X p_1.1 p_1.2) (p * MvPolynomial.X k)) =
        (fun p_1 ↦ MvPolynomial.eval (X p_1.1 p_1.2) p) *
          Function.uncurry (fun t ω ↦ X t ω k) := by
      ext p_1
      simp only [eval_mul, eval_X, Pi.mul_apply, Function.uncurry_def]
    rw [heq]
    exact ihp.mul (hX k)

private lemma isStronglyPredictable_graphDiffusionCoeff [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → V → ℝ}
    (hX : ∀ i : V, IsStronglyPredictable ℱ (fun t ω ↦ X t ω i))
    (i : V) (e : G.edgeFinset) :
    IsStronglyPredictable ℱ (fun t ω ↦ graphDiffusionCoeff G i e (X t ω)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ graphDiffusionCoeff G i e (X p.1 p.2))
  simp_rw [graphDiffusionCoeff_def]
  refine Finset.stronglyMeasurable_fun_sum (G.neighborFinset i) fun j _ ↦ ?_
  by_cases he : e.val = s(i, j)
  · simp only [he, ↓reduceIte]
    exact stronglyMeasurable_const.mul
      (Real.continuous_sqrt.comp_stronglyMeasurable ((hX i).mul (hX j)))
  · simp only [he, ↓reduceIte]
    exact stronglyMeasurable_zero

private lemma ae_continuous_eval_mvPolynomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → V → ℝ}
    (hX : ∀ᵐ ω ∂P, ∀ i : V, Continuous (fun t ↦ X t ω i))
    (Q : MvPolynomial V ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ MvPolynomial.eval (X t ω) Q) := by
  filter_upwards [hX] with ω hω
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simpa only [eval_C] using continuous_const
  | add p q ihp ihq =>
    have heq : (fun t ↦ MvPolynomial.eval (X t ω) (p + q)) =
        (fun t ↦ MvPolynomial.eval (X t ω) p) + fun t ↦ MvPolynomial.eval (X t ω) q := by
      ext t
      simp only [eval_add, Pi.add_apply]
    rw [heq]
    exact ihp.add ihq
  | mul_X p k ihp =>
    have heq : (fun t ↦ MvPolynomial.eval (X t ω) (p * MvPolynomial.X k)) =
        (fun t ↦ MvPolynomial.eval (X t ω) p) * fun t ↦ X t ω k := by
      ext t
      simp only [eval_mul, eval_X, Pi.mul_apply]
    rw [heq]
    exact ihp.mul (hω k)

private lemma abs_eval_mvPolynomial_le (Q : MvPolynomial V ℝ) {x : V → ℝ}
    (hx : ∀ i : V, x i ∈ Set.Icc (0 : ℝ) 1) :
    |MvPolynomial.eval x Q| ≤ ∑ d ∈ Q.support, |Q.coeff d| := by
  rw [MvPolynomial.eval_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [abs_mul, Finset.abs_prod]
  have hprod : ∏ i ∈ d.support, |x i ^ d i| ≤ 1 := by
    refine (Finset.prod_induction (fun i ↦ |x i ^ d i|) (fun y ↦ 0 ≤ y ∧ y ≤ 1)
      (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
        (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)⟩)
      ⟨zero_le_one, le_rfl⟩ fun i _ ↦ ⟨abs_nonneg _, ?_⟩).2
    rw [abs_pow, abs_of_nonneg (hx i).1]
    exact pow_le_one₀ (hx i).1 (hx i).2
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (abs_nonneg _)

private lemma abs_graphDiffusionCoeff_le_one [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) (e : G.edgeFinset) {x : V → ℝ}
    (hx : ∀ k : V, x k ∈ Set.Icc (0 : ℝ) 1) :
    |graphDiffusionCoeff G i e x| ≤ 1 := by
  by_cases hi : i ∈ e.val
  · have heq : e.val = s(i, Sym2.Mem.other hi) := (Sym2.other_spec hi).symm
    have hadj : G.Adj i (Sym2.Mem.other hi) := by
      have hmem : e.val ∈ G.edgeSet := G.mem_edgeFinset.mp e.property
      rw [heq] at hmem
      exact hmem
    rw [graphDiffusionCoeff_of_eq_mk G hadj heq, abs_mul]
    have hsign : |edgeSign i (Sym2.Mem.other hi)| ≤ 1 := by
      rcases lt_trichotomy i (Sym2.Mem.other hi) with h | h | h
      · rw [edgeSign_of_lt h, abs_one]
      · exact False.elim (hadj.ne h)
      · rw [edgeSign_of_gt h, abs_neg, abs_one]
    have hsqrt : |Real.sqrt (x i * x (Sym2.Mem.other hi))| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have hmul : x i * x (Sym2.Mem.other hi) ≤ 1 :=
        (mul_le_mul (hx i).2 (hx _).2 (hx _).1 zero_le_one).trans_eq (one_mul 1)
      exact (Real.sqrt_le_sqrt hmul).trans_eq Real.sqrt_one
    simpa only [mul_one] using mul_le_mul hsign hsqrt (abs_nonneg _) zero_le_one
  · rw [graphDiffusionCoeff_of_notMem G hi, abs_zero]
    exact zero_le_one

private lemma brownianIntegrable_of_isStronglyPredictable_ae_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {F : ℝ≥0 → Ω → ℝ} (hF : IsStronglyPredictable ℱ F)
    (C : ℝ) (hC : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |F t ω| ≤ C) :
    BrownianIntegrable ℱ P F := by
  refine ⟨hF, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine MemLp.of_bound (hF.mono ℱ.predictable_le_prod).aestronglyMeasurable C ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hC] with p hp
  rw [Real.norm_eq_abs]
  exact hp p.1

private lemma contDiff_eval_mvPolynomial [Fintype V] (Y : MvPolynomial V ℝ) :
    ContDiff ℝ 2 (fun z : V → ℝ ↦ MvPolynomial.eval z Y) := by
  induction Y using MvPolynomial.induction_on with
  | C a =>
    simpa only [eval_C] using contDiff_const
  | add p q ihp ihq =>
    simpa only [eval_add] using ihp.add ihq
  | mul_X p k ihp =>
    have hk : ContDiff ℝ 2 (fun z : V → ℝ ↦ z k) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) k).contDiff
    simpa only [eval_mul, eval_X] using ihp.mul hk

private lemma hasFDerivAt_eval_mvPolynomial [Fintype V]
    (Y : MvPolynomial V ℝ) (x : V → ℝ) :
    HasFDerivAt (fun z : V → ℝ ↦ MvPolynomial.eval z Y)
      (∑ i : V, MvPolynomial.eval x (pderiv i Y) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) x := by
  classical
  induction Y using MvPolynomial.induction_on with
  | C a =>
    simpa only [eval_C, pderiv_C, map_zero, zero_smul, Finset.sum_const_zero] using
      hasFDerivAt_const (𝕜 := ℝ) a x
  | add p q ihp ihq =>
    have hadd := ihp.fun_add ihq
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hadd
  | mul_X p k ihp =>
    have hX : HasFDerivAt (fun z : V → ℝ ↦ z k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) k) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) k).hasFDerivAt
    have hmul := ihp.fun_mul hX
    have heq_f : (fun z : V → ℝ ↦ MvPolynomial.eval z (p * MvPolynomial.X k)) =
        fun z : V → ℝ ↦ MvPolynomial.eval z p * z k := by
      ext z
      simp only [eval_mul, eval_X]
    have heq_d :
        (∑ i : V, MvPolynomial.eval x (pderiv i (p * MvPolynomial.X k)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) =
        MvPolynomial.eval x p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) k +
          x k • ∑ i : V, MvPolynomial.eval x (pderiv i p) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i := by
      ext v
      simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Finset.mul_sum]
      calc ∑ i : V, MvPolynomial.eval x (pderiv i (p * MvPolynomial.X k)) * v i
          = ∑ i : V, (MvPolynomial.eval x p * (if k = i then 1 else 0) +
              x k * MvPolynomial.eval x (pderiv i p)) * v i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hki : k = i <;>
              simp [Derivation.leibniz, hki, smul_eq_mul]
        _ = (∑ i : V, if k = i then MvPolynomial.eval x p * v i else 0) +
              ∑ i : V, x k * (MvPolynomial.eval x (pderiv i p) * v i) := by
            simp_rw [add_mul, Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> ring
            · refine Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
        _ = MvPolynomial.eval x p * v k +
              ∑ i : V, x k * (MvPolynomial.eval x (pderiv i p) * v i) := by
            simp
    rw [heq_f, heq_d]
    exact hmul

private lemma fderiv_eval_mvPolynomial_apply [Fintype V]
    (Y : MvPolynomial V ℝ) (x v : V → ℝ) :
    fderiv ℝ (fun z : V → ℝ ↦ MvPolynomial.eval z Y) x v =
      ∑ i : V, MvPolynomial.eval x (pderiv i Y) * v i := by
  rw [(hasFDerivAt_eval_mvPolynomial Y x).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

private lemma fderiv_fderiv_eval_mvPolynomial_apply [Fintype V]
    (Y : MvPolynomial V ℝ) (x v : V → ℝ) :
    fderiv ℝ (fderiv ℝ (fun z : V → ℝ ↦ MvPolynomial.eval z Y)) x v v =
      ∑ i : V, ∑ j : V, MvPolynomial.eval x (pderiv j (pderiv i Y)) * v j * v i := by
  have hfd : fderiv ℝ (fun z : V → ℝ ↦ MvPolynomial.eval z Y) =
      fun z ↦ ∑ i : V, MvPolynomial.eval z (pderiv i Y) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i :=
    funext fun z ↦ (hasFDerivAt_eval_mvPolynomial Y z).fderiv
  have hderiv :
      HasFDerivAt
        (fun z ↦ ∑ i : V, MvPolynomial.eval z (pderiv i Y) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i)
        (∑ i : V,
          (∑ j : V, MvPolynomial.eval x (pderiv j (pderiv i Y)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).smulRight
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      (hasFDerivAt_eval_mvPolynomial (pderiv i Y) x).smul_const
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i)
  rw [hfd, hderiv.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_mul]

/-- **Multivariate polynomial Itô formula** for a graph diffusion solution (`main.tex`,
lines 104–128): for any polynomial $Y \in \mathbb{R}[X_i : i \in V]$, $Y(X(t))$ is an $L^2$
multi-Brownian Itô process with drift $R(Y)(X(t)) = (\mathrm{itoDrift}_G Y)(X(t))$ and
diffusion coefficients $\sum_{i \in V} \frac{\partial Y}{\partial X_i}(X(t))\,\sigma_{i,e}(X(t))$.
-/
theorem IsGraphDiffusionSolution.eval_mvPolynomial [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : G.edgeFinset → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → V → ℝ} {x₀ : V → ℝ}
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) (Y : MvPolynomial V ℝ) :
    IsMultiItoProcess ℱ B P
      (fun e ↦ hX.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal e)
      (fun t ω ↦ MvPolynomial.eval (X t ω) Y)
      (fun _ ↦ MvPolynomial.eval x₀ Y)
      (fun t ω ↦ MvPolynomial.eval (X t ω) (itoDrift G Y))
      (fun e t ω ↦
        ∑ i : V, MvPolynomial.eval (X t ω) (pderiv i Y) * graphDiffusionCoeff G i e (X t ω)) := by
  have := hX.isProbabilityMeasure
  let hB := hX.isFilteredIndepPreBrownian
  let hc : ∀ e : G.edgeFinset, ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ B e t ω) :=
    hX.ae_continuous_B_coord
  let Xc : V → ℝ≥0 → Ω → ℝ := fun i t ω ↦ X t ω i
  let σc : V → G.edgeFinset → ℝ≥0 → Ω → ℝ := fun i e t ω ↦ graphDiffusionCoeff G i e (X t ω)
  let diffY : G.edgeFinset → ℝ≥0 → Ω → ℝ := fun e t ω ↦
    ∑ i : V, MvPolynomial.eval (X t ω) (pderiv i Y) * graphDiffusionCoeff G i e (X t ω)
  have hY_pred : IsStronglyPredictable ℱ (fun t ω ↦ MvPolynomial.eval (X t ω) Y) :=
    isStronglyPredictable_eval_mvPolynomial hX.isStronglyPredictable Y
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ MvPolynomial.eval (X t ω) Y) :=
    ae_continuous_eval_mvPolynomial hX.ae_continuous Y
  have hY_lp (t : ℝ≥0) : MemLp (fun ω ↦ MvPolynomial.eval (X t ω) Y) 2 P := by
    refine MemLp.of_bound ((hY_pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      (∑ d ∈ Y.support, |Y.coeff d|) ?_
    filter_upwards [hX.ae_mem_Icc] with ω hω
    rw [Real.norm_eq_abs]
    exact abs_eval_mvPolynomial_le Y (hω t)
  have hdrift_bi :
      BrownianIntegrable ℱ P (fun t ω ↦ MvPolynomial.eval (X t ω) (itoDrift G Y)) :=
    brownianIntegrable_of_isStronglyPredictable_ae_bound
      (isStronglyPredictable_eval_mvPolynomial hX.isStronglyPredictable (itoDrift G Y))
      (∑ d ∈ (itoDrift G Y).support, |(itoDrift G Y).coeff d|)
      (hX.ae_mem_Icc.mono fun ω hω t ↦ abs_eval_mvPolynomial_le (itoDrift G Y) (hω t))
  have hdiff_pred (e : G.edgeFinset) : IsStronglyPredictable ℱ (diffY e) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ diffY e p.1 p.2)
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact (isStronglyPredictable_eval_mvPolynomial hX.isStronglyPredictable (pderiv i Y)).mul
      (isStronglyPredictable_graphDiffusionCoeff G hX.isStronglyPredictable i e)
  have hdiff_bi (e : G.edgeFinset) : BrownianIntegrable ℱ P (diffY e) := by
    refine brownianIntegrable_of_isStronglyPredictable_ae_bound (hdiff_pred e)
      (∑ i : V, ∑ d ∈ (pderiv i Y).support, |(pderiv i Y).coeff d|) ?_
    filter_upwards [hX.ae_mem_Icc] with ω hω t
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    have h1 := abs_eval_mvPolynomial_le (pderiv i Y) (hω t)
    have h2 := abs_graphDiffusionCoeff_le_one G i e (hω t)
    have h1_nn : 0 ≤ ∑ d ∈ (pderiv i Y).support, |(pderiv i Y).coeff d| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simpa only [mul_one] using mul_le_mul h1 h2 (abs_nonneg _) h1_nn
  have hσ_loc (i : V) (e : G.edgeFinset) : LocallyBrownianIntegrable ℱ P (σc i e) :=
    ((hX.isMultiIto i).brownianIntegrable_diff e).locallyBrownianIntegrable
  have hX_local (i : V) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Xc i t ω = Xc i 0 ω + multiLocalItoIntegral hB (σc i) t ω +
        ∫ _ in Set.Iic t, (0 : ℝ) ∂nnvolume := by
    have hloc := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc
      fun e ↦ (hX.isMultiIto i).brownianIntegrable_diff e
    have hcont_rhs : ∀ᵐ ω ∂P, Continuous (fun t ↦
        Xc i 0 ω + multiLocalItoIntegral hB (σc i) t ω +
          ∫ _ in Set.Iic t, (0 : ℝ) ∂nnvolume) := by
      filter_upwards [hB.ae_continuous_multiLocalItoIntegral hc (hσ_loc i)] with ω hm
      simp only [integral_zero, add_zero]
      exact continuous_const.add hm
    have h_ae_t (t : ℝ≥0) : ∀ᵐ ω ∂P,
        Xc i t ω = Xc i 0 ω + multiLocalItoIntegral hB (σc i) t ω +
          ∫ _ in Set.Iic t, (0 : ℝ) ∂nnvolume := by
      filter_upwards [(hX.isMultiIto i).ae_eq t, hX.ae_init_eq, hloc.ae_eq_eval t]
        with ω hito hinit hloc_t
      have hinit_i : X 0 ω i = x₀ i := congrFun hinit i
      have hloc' : multiLocalItoIntegral hB (σc i) t ω = indepMultiIto hB (σc i) t ω := hloc_t
      rw [indepMultiIto_apply] at hloc'
      dsimp only [Xc, σc] at hito hloc' ⊢
      simp only [integral_zero, add_zero] at hito ⊢
      rw [hinit_i, hloc']
      exact hito
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    filter_upwards [hX.ae_continuous_coord i, hcont_rhs, (ae_ball_iff hDc).2 fun t _ ↦ h_ae_t t]
      with ω hcX hcY heq
    exact funext_iff.mp (Continuous.ext_on hDd hcX hcY heq)
  let F : (V → ℝ) → ℝ := fun x ↦ MvPolynomial.eval x Y
  have hF_all : ∀ N : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0),
      F (fun i ↦ Xc i t ω) - F (fun i ↦ Xc i 0 ω) =
        multiLocalItoIntegral hB
          (fun e s ω' ↦ fderiv ℝ F (fun i ↦ Xc i s ω') (fun i ↦ σc i e s ω')) t ω +
        ∫ s in Set.Iic t,
          (fderiv ℝ F (fun i ↦ Xc i s ω) (fun _ ↦ (0 : ℝ)) +
            (1 / 2 : ℝ) * ∑ e : G.edgeFinset,
              fderiv ℝ (fderiv ℝ F) (fun i ↦ Xc i s ω)
                (fun i ↦ σc i e s ω) (fun i ↦ σc i e s ω)) ∂nnvolume :=
    fun N ↦ hB.ito_formula_contDiff_pi_predictable hc (contDiff_eval_mvPolynomial Y)
      (T := (N : ℝ≥0)) (X := Xc) (b := fun _ _ _ ↦ (0 : ℝ)) (σ := σc)
      hX.isStronglyPredictable hX.ae_continuous_coord hσ_loc
      (fun _ ↦ .of_forall fun _ ↦ integrableOn_zero)
      (fun i ↦ (hX_local i).mono fun _ h t _ ↦ h t)
  have hloc_diff := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hdiff_bi
  have h_ae_eq : ∀ t : ℝ≥0, (fun ω ↦ MvPolynomial.eval (X t ω) Y) =ᵐ[P] fun ω ↦
      MvPolynomial.eval x₀ Y +
        (∫ s in Set.Ioc 0 t, MvPolynomial.eval (X s ω) (itoDrift G Y) ∂nnvolume) +
        ∑ e : G.edgeFinset,
          (hB.coord_isFilteredPreBrownianReal e).itoIntegral (diffY e) t ω := by
    intro t
    obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
    have htN : t ≤ (N : ℝ≥0) := NNReal.coe_le_coe.mp hN
    filter_upwards [hF_all N, hX.ae_nonneg, hX.ae_init_eq, hloc_diff.ae_eq_eval t]
      with ω hω hnn hinit hloc_t
    have hito := hω t htN
    have hderiv_eq : (fun e s ω' ↦
        fderiv ℝ F (fun i ↦ Xc i s ω') (fun i ↦ σc i e s ω')) = diffY := by
      ext e s ω'
      exact fderiv_eval_mvPolynomial_apply Y (X s ω')
        (fun i ↦ graphDiffusionCoeff G i e (X s ω'))
    have hdrift_eq : (fun s : ℝ≥0 ↦
        fderiv ℝ F (fun i ↦ Xc i s ω) (fun _ ↦ (0 : ℝ)) +
          (1 / 2 : ℝ) * ∑ e : G.edgeFinset,
            fderiv ℝ (fderiv ℝ F) (fun i ↦ Xc i s ω)
              (fun i ↦ σc i e s ω) (fun i ↦ σc i e s ω)) =
        fun s ↦ MvPolynomial.eval (X s ω) (itoDrift G Y) := by
      ext s
      have hz0 : fderiv ℝ F (fun i ↦ Xc i s ω) (fun _ ↦ (0 : ℝ)) = 0 := map_zero _
      rw [hz0, zero_add]
      have hfd2 (e : G.edgeFinset) :
          fderiv ℝ (fderiv ℝ F) (fun i ↦ Xc i s ω)
            (fun i ↦ σc i e s ω) (fun i ↦ σc i e s ω) =
            ∑ i : V, ∑ j : V, MvPolynomial.eval (X s ω) (pderiv j (pderiv i Y)) *
              graphDiffusionCoeff G j e (X s ω) * graphDiffusionCoeff G i e (X s ω) :=
        fderiv_fderiv_eval_mvPolynomial_apply Y (X s ω)
          (fun i ↦ graphDiffusionCoeff G i e (X s ω))
      simp_rw [hfd2]
      rw [itoDrift_def, map_mul, eval_C, map_sum]
      congr 1
      calc ∑ e : G.edgeFinset, ∑ i : V, ∑ j : V,
              MvPolynomial.eval (X s ω) (pderiv j (pderiv i Y)) *
                graphDiffusionCoeff G j e (X s ω) * graphDiffusionCoeff G i e (X s ω)
          = ∑ i : V, ∑ e : G.edgeFinset, ∑ j : V,
              MvPolynomial.eval (X s ω) (pderiv j (pderiv i Y)) *
                graphDiffusionCoeff G j e (X s ω) * graphDiffusionCoeff G i e (X s ω) :=
            Finset.sum_comm
        _ = ∑ i : V, ∑ j : V, ∑ e : G.edgeFinset,
              MvPolynomial.eval (X s ω) (pderiv j (pderiv i Y)) *
                (graphDiffusionCoeff G j e (X s ω) * graphDiffusionCoeff G i e (X s ω)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
        _ = ∑ i : V, ∑ j : V,
              MvPolynomial.eval (X s ω) (pderiv j (pderiv i Y)) *
                MvPolynomial.eval (X s ω) (itoCovariation G j i) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum,
              sum_graphDiffusionCoeff_mul_eq_eval_itoCovariation G j i (hnn s)]
        _ = ∑ i : V, ∑ j : V,
              MvPolynomial.eval (X s ω) (itoCovariation G i j * pderiv i (pderiv j Y)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pderiv_comm j i Y, itoCovariation_comm G j i, mul_comm, ← map_mul]
        _ = ∑ i : V, MvPolynomial.eval (X s ω)
              (∑ j : V, itoCovariation G i j * pderiv i (pderiv j Y)) := by
            refine Finset.sum_congr rfl fun i _ ↦ (map_sum _ _ _).symm
    have hIic_eq : ∫ s in Set.Iic t, MvPolynomial.eval (X s ω) (itoDrift G Y) ∂nnvolume =
        ∫ s in Set.Ioc 0 t, MvPolynomial.eval (X s ω) (itoDrift G Y) ∂nnvolume := by
      have hr : nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
        rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
      rw [hr]
    have hloc' : multiLocalItoIntegral hB diffY t ω =
        ∑ e : G.edgeFinset,
          (hB.coord_isFilteredPreBrownianReal e).itoIntegral (diffY e) t ω := by
      have h' : multiLocalItoIntegral hB diffY t ω = indepMultiIto hB diffY t ω := hloc_t
      rwa [indepMultiIto_apply] at h'
    have h0 : F (fun i ↦ Xc i 0 ω) = MvPolynomial.eval x₀ Y := by
      dsimp only [F, Xc]
      rw [hinit]
    rw [hderiv_eq, hdrift_eq, hIic_eq, hloc', h0] at hito
    dsimp only [F, Xc] at hito
    linarith
  exact isMultiItoProcess_iff.mpr
    ⟨stronglyMeasurable_const, memLp_const _, hY_pred, hY_cont, hY_lp, hdrift_bi, hdiff_bi,
      h_ae_eq⟩

/-- Every multivariate polynomial $Y \in \mathbb{R}[X_i : i \in V]$ with vanishing Itô drift
`itoDrift G Y = 0` yields a `MeasureTheory.Martingale` $t \mapsto Y(X(t))$ (`main.tex`,
lines 104–128). -/
theorem IsGraphDiffusionSolution.martingale_eval_of_itoDrift_eq_zero [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : G.edgeFinset → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → V → ℝ} {x₀ : V → ℝ}
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) {Y : MvPolynomial V ℝ}
    (hzero : itoDrift G Y = 0) :
    Martingale (fun t ω ↦ MvPolynomial.eval (X t ω) Y) ℱ P := by
  have := hX.isProbabilityMeasure
  have hev := hX.eval_mvPolynomial Y
  rw [show (fun t ω ↦ MvPolynomial.eval (X t ω) (itoDrift G Y)) = fun _ _ ↦ (0 : ℝ) by
    ext _ _; simp [hzero]] at hev
  exact martingale_of_isMultiItoProcess_zero_drift hX.ae_continuous_B_coord hev

/-- **Martingale property of the Narayana polynomial invariants $Y_n(X(t))$ on $S_2$**
(`main.tex`, lines 104–105 and 150–156): for every $n \in \mathbb{N}$ (in particular $n \ge 2$),
$t \mapsto Y_n(X(t))$ is a `MeasureTheory.Martingale` with respect to `ℱ` under `P`. -/
theorem IsGraphDiffusionSolution.martingale_narayanaMartingalePoly
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : starGraphS2.edgeFinset → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → Fin 3 → ℝ} {x₀ : Fin 3 → ℝ}
    (hX : IsGraphDiffusionSolution starGraphS2 ℱ P B X x₀) (n : ℕ) :
    Martingale (fun t ω ↦ MvPolynomial.eval (X t ω) (narayanaMartingalePoly n)) ℱ P :=
  hX.martingale_eval_of_itoDrift_eq_zero (itoDrift_narayanaMartingalePoly_eq_zero n)

end MultivariatePolynomialIto

end

end Papers.arxiv_2412_14777
