module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Davies, "Estimating sample paths
   of Gauss-Markov processes from noisy data", arXiv:2404.00784,
   https://arxiv.org/abs/2404.00784v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00784.GaussianConditioning
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Gauss–Markov Processes and One- and Two-Point Conditional Distributions

Definition of Gauss–Markov processes `(G) + (M)` on `[0, ∞)` (`ℝ≥0`), their mean, covariance, and
variance functions, three-point Markov covariance factorization, multi-point conditional
independence with independent Gaussian observation errors, and Lemma 2 (`lem:conditional-12`).

## Main declarations

- `Papers.arxiv_2404_00784.IsGaussMarkov`: Gauss–Markov process predicate combining `(G)`
  (`IsGaussianProcess f P`) and `(M)` (`f x ⟂ᵢ[f x'; P] f x''` for `x < x' < x''`).
- `Papers.arxiv_2404_00784.meanFun`, `Papers.arxiv_2404_00784.covFun`,
  `Papers.arxiv_2404_00784.varFun`: mean, covariance, and variance functions of a process on
  `[0, ∞)`, with `covFun_three_point` (`C(x, x'') = C(x, x') V(x')⁻¹ C(x', x'')` for
  `x ≤ x' ≤ x''`).
- `Papers.arxiv_2404_00784.condIndepFun_target_noisyObs_of_le`,
  `Papers.arxiv_2404_00784.condIndepFun_target_noisyObs_of_mem_Icc`,
  `Papers.arxiv_2404_00784.condIndepFun_target_noisyObs_of_le_right`: Markov conditional
  independence of `f(x)` from noisy observations `y_i = f(x_i) + ε_i` given the closest
  noiseless boundary value(s).
- `Papers.arxiv_2404_00784.weightTwo`, `Papers.arxiv_2404_00784.lemma_conditional_1`,
  `Papers.arxiv_2404_00784.lemma_conditional_2`,
  `Papers.arxiv_2404_00784.lemma_conditional_2_pseudoinv`: conditional Gaussian distribution,
  expectation, and variance of `f(x)` given `f(x')` and given `(f(x'), f(x''))`.

## Source correspondence

- `main.tex`, Section 1 (`\label{sec:intro}`, properties `(G)` and
  `(M)`) and Section 2 (`\label{sec:prelims}`, Lemma 2 `\label{lem:conditional-12}`, eqs.
  `\label{eq:conditional-mean-1}`–`\label{eq:conditional-variance-1}`).
- `proofs/conditional-12.tex`.

## Formalization Notes

- In Lemma 2 (`\label{lem:conditional-12}`, line 162 of `main.tex`), the weight formula
  `w(x, x', x'')` divides by `V(x') V(x'') - C(x', x'')^2`, which vanishes when `x' = x''` or
  when `(f(x'), f(x''))` has singular covariance. `lemma_conditional_2` requires
  `V(x') V(x'') - C(x', x'')^2 ≠ 0`, while `lemma_conditional_2_pseudoinv` holds unconditionally
  via the Moore–Penrose pseudoinverse.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators Matrix RealInnerProductSpace NNReal

namespace Papers.arxiv_2404_00784

/-! ### 1. Gauss–Markov Processes, Moments, and Three-Point Covariance Factorization -/

section ProcessMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean function `m(x) = E[f(x)]` of a stochastic process `f` on `[0, ∞)`. -/
def meanFun (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x : ℝ≥0) : ℝ :=
  ∫ ω, f x ω ∂P

/-- Definitional expansion of `meanFun`. -/
lemma meanFun_def (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x : ℝ≥0) :
    meanFun f P x = ∫ ω, f x ω ∂P := rfl

/-- Covariance function `C(x, x') = Cov(f(x), f(x'))` of a stochastic process `f` on `[0, ∞)`. -/
def covFun (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x x' : ℝ≥0) : ℝ :=
  cov[f x, f x'; P]

/-- Definitional expansion of `covFun`. -/
lemma covFun_def (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x x' : ℝ≥0) :
    covFun f P x x' = cov[f x, f x'; P] := rfl

/-- Symmetry of the covariance function `C(x, x') = C(x', x)`. -/
lemma covFun_comm (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x x' : ℝ≥0) :
    covFun f P x x' = covFun f P x' x :=
  covariance_comm (f x) (f x')

/-- Variance function `V(x) = C(x, x)` of a stochastic process `f` on `[0, ∞)`. -/
def varFun (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x : ℝ≥0) : ℝ :=
  covFun f P x x

/-- Definitional expansion of `varFun`. -/
lemma varFun_def (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x : ℝ≥0) :
    varFun f P x = covFun f P x x := rfl

/-- `varFun f P x` equals `Var[f x; P]`. -/
lemma varFun_eq_variance (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {x : ℝ≥0}
    (hx : AEMeasurable (f x) P) :
    varFun f P x = Var[f x; P] :=
  covariance_self hx

/-- Variance `varFun f P x` is always nonnegative. -/
lemma varFun_nonneg (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x : ℝ≥0) :
    0 ≤ varFun f P x := by
  rw [varFun_def, covFun_def, covariance]
  exact integral_nonneg fun ω ↦ mul_self_nonneg _

lemma comap_measurableEquiv_comp {Ω β γ : Type*} [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    (e : β ≃ᵐ γ) (g : Ω → β) :
    MeasurableSpace.comap (e ∘ g) mγ = MeasurableSpace.comap g mβ := by
  refine le_antisymm ?_ ?_
  · rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono e.measurable.comap_le
  · have hg : g = e.symm ∘ (e ∘ g) := funext fun ω ↦ (e.symm_apply_apply (g ω)).symm
    conv_lhs => rw [hg]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono e.symm.measurable.comap_le

lemma condDistrib_comp_equiv {α β γ : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → β} (hX : Measurable X)
    {Y : Ω → α} (hY : Measurable Y) (e : β ≃ᵐ γ) :
    condDistrib Y (e ∘ X) P =ᵐ[P.map (e ∘ X)] fun z ↦ condDistrib Y X P (e.symm z) := by
  let κ : Kernel γ α := (condDistrib Y X P).comap e.symm e.symm.measurable
  refine condDistrib_ae_eq_of_measure_eq_compProd (κ := κ)
    (e.measurable.comp hX).aemeasurable hY.aemeasurable ?_
  have hfun : (fun ω ↦ ((e ∘ X) ω, Y ω)) = Prod.map e id ∘ (fun ω ↦ (X ω, Y ω)) := rfl
  have hcomp : P.map (fun ω ↦ ((e ∘ X) ω, Y ω)) =
      (P.map (fun ω ↦ (X ω, Y ω))).map (Prod.map e id) := by
    rw [hfun]
    exact (Measure.map_map (by fun_prop : Measurable (Prod.map e id)) (hX.prodMk hY)).symm
  have hmapX : P.map (e ∘ X) = (P.map X).map e :=
    (Measure.map_map e.measurable hX).symm
  rw [hcomp, ← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]
  ext s hs
  rw [Measure.map_apply (by fun_prop : Measurable (Prod.map e id)) hs,
    Measure.compProd_apply (hs.preimage (by fun_prop : Measurable (Prod.map e id))),
    Measure.compProd_apply hs, hmapX,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) e.measurable]
  congr 1 with b
  simp only [κ, Kernel.comap_apply, e.symm_apply_apply]
  rfl

end ProcessMoments

section GaussMarkovDef

/-- A real-valued stochastic process `{f(x)}_{x ≥ 0}` on `(Ω, P)` is a Gauss–Markov process if:
- `(G)` every finite marginal `(f(x))_{x ∈ X}` is multivariate Gaussian (`IsGaussianProcess f P`);
- `(M)` for all `x < x' < x''` in `[0, ∞)`, `f(x)` and `f(x'')` are conditionally independent
  given `f(x')`. -/
structure IsGaussMarkov {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] : Prop where
  isGaussianProcess : IsGaussianProcess f P
  measurable : ∀ x : ℝ≥0, Measurable (f x)
  condIndepFun : ∀ {x x' x'' : ℝ≥0}, x < x' → x' < x'' →
    f x ⟂ᵢ[f x', measurable x'; P] f x''

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {f : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]

/-- Underlying probability measure instance of a Gauss–Markov process. -/
lemma IsGaussMarkov.isProbabilityMeasure (hf : IsGaussMarkov f P) :
    IsProbabilityMeasure P :=
  hf.isGaussianProcess.isProbabilityMeasure

/-- Each coordinate `f x` of a Gauss–Markov process has a Gaussian law. -/
lemma IsGaussMarkov.hasGaussianLaw_eval (hf : IsGaussMarkov f P) (x : ℝ≥0) :
    HasGaussianLaw (f x) P :=
  hf.isGaussianProcess.hasGaussianLaw_eval x

/-- Each coordinate `f x` of a Gauss–Markov process belongs to `L²(P)`. -/
lemma IsGaussMarkov.memLp_two_eval (hf : IsGaussMarkov f P) (x : ℝ≥0) :
    MemLp (f x) 2 P :=
  (hf.hasGaussianLaw_eval x).memLp_two

/-- Each coordinate `f x` of a Gauss–Markov process is `P`-integrable. -/
lemma IsGaussMarkov.integrable_eval (hf : IsGaussMarkov f P) (x : ℝ≥0) :
    Integrable (f x) P :=
  (hf.hasGaussianLaw_eval x).integrable

/-- `varFun f P x` equals `Var[f x; P]` for a Gauss–Markov process. -/
lemma IsGaussMarkov.varFun_eq_variance (hf : IsGaussMarkov f P) (x : ℝ≥0) :
    varFun f P x = Var[f x; P] :=
  covariance_self (hf.measurable x).aemeasurable

/-- Any finite tuple `(f(t i))_{i : ι}` of a Gauss–Markov process has a Gaussian law. -/
lemma IsGaussMarkov.hasGaussianLaw_tuple (hf : IsGaussMarkov f P)
    {ι : Type*} [Finite ι] (t : ι → ℝ≥0) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ f (t i) ω) P := by
  cases nonempty_fintype ι
  classical
  let I : Finset ℝ≥0 := Finset.univ.image t
  let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : ι ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
          ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩)
  have hcomp : (fun ω ↦ WithLp.toLp 2 fun i ↦ f (t i) ω) =
      L ∘ (fun ω ↦ I.restrict (f · ω)) := by
    ext ω i
    rfl
  rw [hcomp]
  exact (hf.isGaussianProcess.hasGaussianLaw I).map L

/-- Any finite tuple `(f(t i))_{i : ι}` of a Gauss–Markov process has law
`multivariateGaussian m S` with `m i = meanFun f P (t i)` and `S i j = covFun f P (t i) (t j)`,
and `S` is positive semidefinite. -/
lemma IsGaussMarkov.hasLaw_tuple (hf : IsGaussMarkov f P)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → ℝ≥0) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ f (t i) ω)
      (multivariateGaussian (WithLp.toLp 2 fun i ↦ meanFun f P (t i))
        (Matrix.of fun i j ↦ covFun f P (t i) (t j))) P ∧
      (Matrix.of fun i j ↦ covFun f P (t i) (t j)).PosSemidef := by
  have hm : Measurable (fun ω ↦ WithLp.toLp 2 fun i ↦ f (t i) ω) :=
    (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ hf.measurable (t i))
  exact hasLaw_multivariateGaussian_of_hasGaussianLaw hm (hf.hasGaussianLaw_tuple t)

lemma unit_covariancePseudoInverse_apply (v : ℝ) (hv : 0 ≤ v) :
    (Matrix.of fun (_ _ : Unit) ↦ v).covariancePseudoInverse () () = v⁻¹ := by
  let M : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ v
  by_cases hv0 : v = 0
  · subst hv0
    have hM0 : (Matrix.of fun (_ _ : Unit) ↦ (0 : ℝ)) = 0 := by ext ⟨⟩ ⟨⟩; rfl
    rw [hM0, Matrix.covariancePseudoInverse_zero, inv_zero]
    rfl
  · have hv_pos : (0 : ℝ) < v := lt_of_le_of_ne hv (Ne.symm hv0)
    have hpd : M.PosDef := (Matrix.posDef_iff_dotProduct_mulVec).mpr
      ⟨by ext ⟨⟩ ⟨⟩; rfl, fun x hx ↦ by
        have hx0 : x PUnit.unit ≠ 0 := fun h ↦ hx (funext fun u ↦ by cases u; exact h)
        have hpos : 0 < x PUnit.unit * (v * x PUnit.unit) := by
          rw [← mul_assoc, mul_comm (x PUnit.unit) v, mul_assoc]
          exact mul_pos hv_pos (mul_self_pos.mpr hx0)
        simpa [M, Matrix.mulVec, dotProduct, Fintype.sum_unique, Matrix.of_apply,
          star_trivial] using hpos⟩
    rw [Matrix.covariancePseudoInverse_of_posDef hpd]
    have hmul : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hpd.isUnit)
    have h1 := congrFun (congrFun hmul ()) ()
    simp only [M, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte] at h1
    exact eq_inv_of_mul_eq_one_right h1

lemma covFun_eq_zero_of_varFun_eq_zero (hf : IsGaussMarkov f P) {x y : ℝ≥0}
    (hx : varFun f P x = 0) : covFun f P x y = 0 := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  rw [hf.varFun_eq_variance, variance_eq_integral (hf.measurable x).aemeasurable] at hx
  have hsq_int : Integrable (fun ω ↦ (f x ω - P[f x]) ^ 2) P :=
    ((hf.memLp_two_eval x).sub (memLp_const _)).integrable_sq
  have hae_sq : (fun ω ↦ (f x ω - P[f x]) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hsq_int).mp hx
  dsimp only [covFun_def, covariance]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_sq] with ω hω
  have h0 : f x ω - P[f x] = 0 := sq_eq_zero_iff.mp hω
  simp [h0]

/-- **Three-point Markov covariance factorization**: for any Gauss–Markov process `f` and
`x ≤ x' ≤ x''`,
`C(x, x'') = C(x, x') * V(x')⁻¹ * C(x', x'')` (valid unconditionally, including when
`V(x') = 0` or endpoints coincide). -/
theorem covFun_three_point (hf : IsGaussMarkov f P) {x x' x'' : ℝ≥0}
    (hxx' : x ≤ x') (hx'x'' : x' ≤ x'') :
    covFun f P x x'' = covFun f P x x' * (varFun f P x')⁻¹ * covFun f P x' x'' := by
  by_cases h1 : x = x'
  · subst h1
    by_cases hv : varFun f P x = 0
    · simp only [covFun_eq_zero_of_varFun_eq_zero hf hv, varFun_def, zero_mul]
    · simp only [← varFun_def, mul_inv_cancel₀ hv, one_mul]
  · by_cases h2 : x' = x''
    · subst h2
      by_cases hv : varFun f P x' = 0
      · simp only [covFun_comm f P x x', covFun_eq_zero_of_varFun_eq_zero hf hv, varFun_def,
          zero_mul]
      · simp only [← varFun_def, mul_assoc, inv_mul_cancel₀ hv, mul_one]
    · have hlt1 : x < x' := lt_of_le_of_ne hxx' h1
      have hlt2 : x' < x'' := lt_of_le_of_ne hx'x'' h2
      let t : Unit ⊕ Unit ⊕ Unit → ℝ≥0
        | Sum.inl () => x
        | Sum.inr (Sum.inl ()) => x'
        | Sum.inr (Sum.inr ()) => x''
      obtain ⟨hZ, hS⟩ := hf.hasLaw_tuple t
      let Z : Ω → EuclideanSpace ℝ (Unit ⊕ Unit ⊕ Unit) := fun ω ↦ WithLp.toLp 2 fun u ↦ f (t u) ω
      have hZm : Measurable Z :=
        (MeasurableEquiv.toLp 2 _).measurable.comp
          (Measurable.of_eval fun u ↦ hf.measurable (t u))
      let e : Unit ⊕ Unit ⊕ Unit ≃ Unit ⊕ Unit ⊕ Unit :=
        Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumComm Unit Unit)
      let Z' : Ω → EuclideanSpace ℝ (Unit ⊕ Unit ⊕ Unit) := fun ω ↦ WithLp.toLp 2 fun u ↦ Z ω (e u)
      let m' : EuclideanSpace ℝ (Unit ⊕ Unit ⊕ Unit) :=
        WithLp.toLp 2 fun u ↦ meanFun f P (t (e u))
      let S' : Matrix (Unit ⊕ Unit ⊕ Unit) (Unit ⊕ Unit ⊕ Unit) ℝ :=
        (Matrix.of fun u v ↦ covFun f P (t u) (t v)).submatrix e e
      have hZ'm : Measurable Z' :=
        (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦ by fun_prop)
      have hZ' : HasLaw Z' (multivariateGaussian m' S') P :=
        ⟨hZ'm.aemeasurable, by
          have hmap := map_comp_multivariateGaussian
            (WithLp.toLp 2 fun u ↦ meanFun f P (t u)) hS e
          rw [← hZ.map_eq, Measure.map_map (by fun_prop) hZm] at hmap
          exact hmap⟩
      have hS' : S'.PosSemidef := hS.submatrix e
      let e₁ : ℝ ≃ᵐ EuclideanSpace ℝ Unit :=
        (MeasurableEquiv.funUnique Unit ℝ).symm.trans (MeasurableEquiv.toLp 2 (Unit → ℝ))
      let Z'₁ : Ω → EuclideanSpace ℝ Unit := fun ω ↦ WithLp.toLp 2 fun i ↦ Z' ω (Sum.inl i)
      let Z'₂ : Ω → EuclideanSpace ℝ Unit :=
        fun ω ↦ WithLp.toLp 2 fun j ↦ Z' ω (Sum.inr (Sum.inl j))
      let Z'₃ : Ω → EuclideanSpace ℝ Unit :=
        fun ω ↦ WithLp.toLp 2 fun k ↦ Z' ω (Sum.inr (Sum.inr k))
      have hZ'₃m : Measurable Z'₃ :=
        (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦ by fun_prop)
      have h1_eq : Z'₁ = e₁ ∘ f x := by ext ω ⟨⟩; rfl
      have h2_eq : Z'₂ = e₁ ∘ f x'' := by ext ω ⟨⟩; rfl
      have h3_eq : Z'₃ = e₁ ∘ f x' := by ext ω ⟨⟩; rfl
      have hci_Z' : Z'₁ ⟂ᵢ[Z'₃, hZ'₃m; P] Z'₂ := by
        rw [h1_eq, h2_eq]
        convert (hf.condIndepFun hlt1 hlt2).comp e₁.measurable e₁.measurable using 2
        refine le_antisymm ?_ ?_
        · rw [h3_eq, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono e₁.measurable.comap_le
        · have hfx' : f x' = e₁.symm ∘ Z'₃ := by ext ω; simp [h3_eq]
          nth_rw 1 [hfx', ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono e₁.symm.measurable.comap_le
      have hschur := (condIndepFun_triple_of_hasLaw_multivariateGaussian_iff hZ'm hZ' hS').mp hci_Z'
      have hent := congrFun (congrFun hschur ()) ()
      have h12 : S'.submatrix Sum.inl (Sum.inr ∘ Sum.inl) () () = covFun f P x x'' := rfl
      have h13 : S'.submatrix Sum.inl (Sum.inr ∘ Sum.inr) =
          Matrix.of fun (_ _ : Unit) ↦ covFun f P x x' := by
        ext ⟨⟩ ⟨⟩; rfl
      have h32 : S'.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl) =
          Matrix.of fun (_ _ : Unit) ↦ covFun f P x' x'' := by
        ext ⟨⟩ ⟨⟩; rfl
      have h33 : S'.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) =
          Matrix.of fun (_ _ : Unit) ↦ varFun f P x' := by
        ext ⟨⟩ ⟨⟩; rfl
      rw [h12, h13, h32, h33] at hent
      simp only [Matrix.mul_apply, Fintype.sum_unique] at hent
      rw [unit_covariancePseudoInverse_apply (varFun f P x') (varFun_nonneg f P x')] at hent
      exact hent

end GaussMarkovDef

/-! ### 2. Markov Conditional Independence with Noisy Observations -/

section NoisyConditionalIndependence

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {f : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]

omit [StandardBorelSpace Ω] in
lemma cov_add_indep_right {P : Measure Ω} [IsProbabilityMeasure P] {U V E : Ω → ℝ}
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hE : MemLp E 2 P) (hind : IndepFun U E P) :
    cov[U, fun ω ↦ V ω + E ω; P] = cov[U, V; P] := by
  change cov[U, V + E; P] = cov[U, V; P]
  rw [covariance_add_right hU hV hE, hind.covariance_eq_zero hU hE, add_zero]

private lemma condIndepFun_target_noisyObs_of_separating
    (hf : IsGaussMarkov f P) (t : ℝ≥0) {n : ℕ} {x : Fin n → ℝ≥0}
    {ε : Ω → Fin n → ℝ} (hε_meas : Measurable ε) (hε_gauss : HasGaussianLaw ε P)
    (hfε_indep : IndepFun (fun ω s ↦ f s ω) ε P)
    {ι₃ : Type*} [Finite ι₃] (s : ι₃ → ℝ≥0)
    (hsep : ∀ i : Fin n, ∃ u₀ : ι₃,
      ((t ≤ s u₀ ∧ ∀ u, s u ≤ s u₀) ∧ s u₀ ≤ x i) ∨
      (x i ≤ s u₀ ∧ (s u₀ ≤ t ∧ ∀ u, s u₀ ≤ s u))) :
    let Z₃ : Ω → EuclideanSpace ℝ ι₃ := fun ω ↦ WithLp.toLp 2 fun u ↦ f (s u) ω
    let y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω + ε ω i
    have hZ₃m : Measurable Z₃ :=
      (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun u ↦ hf.measurable (s u))
    f t ⟂ᵢ[Z₃, hZ₃m; P] y := by
  intro Z₃ y hZ₃m
  classical
  cases nonempty_fintype ι₃
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let timeIdx : Unit ⊕ Fin n ⊕ ι₃ → ℝ≥0
    | Sum.inl () => t
    | Sum.inr (Sum.inl i) => x i
    | Sum.inr (Sum.inr u) => s u
  let Fvec : Ω → EuclideanSpace ℝ (Unit ⊕ Fin n ⊕ ι₃) :=
    fun ω ↦ WithLp.toLp 2 fun v ↦ f (timeIdx v) ω
  let Eproj : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Unit ⊕ Fin n ⊕ ι₃) :=
    (EuclideanSpace.equiv (Unit ⊕ Fin n ⊕ ι₃) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun v : Unit ⊕ Fin n ⊕ ι₃ ↦
        match v with
        | Sum.inl () => 0
        | Sum.inr (Sum.inl i) => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
        | Sum.inr (Sum.inr _) => 0)
  let Evec : Ω → EuclideanSpace ℝ (Unit ⊕ Fin n ⊕ ι₃) := fun ω ↦ Eproj (ε ω)
  let Z : Ω → EuclideanSpace ℝ (Unit ⊕ Fin n ⊕ ι₃) := fun ω ↦ Fvec ω + Evec ω
  have hF_gauss : HasGaussianLaw Fvec P := hf.hasGaussianLaw_tuple timeIdx
  have hE_gauss : HasGaussianLaw Evec P := hε_gauss.map Eproj
  have hFE_indep : IndepFun Fvec Evec P := by
    have hF_meas : Measurable (fun g : ℝ≥0 → ℝ ↦
        (WithLp.toLp 2 fun v ↦ g (timeIdx v) : EuclideanSpace ℝ (Unit ⊕ Fin n ⊕ ι₃))) :=
      (MeasurableEquiv.toLp 2 _).measurable.comp
        (Measurable.of_eval fun v ↦ measurable_pi_apply (timeIdx v))
    exact hfε_indep.comp hF_meas Eproj.continuous.measurable
  have hZ_gauss : HasGaussianLaw Z P := by
    have hpair : HasGaussianLaw (fun ω ↦ (Fvec ω, Evec ω)) P :=
      ProbabilityTheory.IndepFun.hasGaussianLaw hF_gauss hE_gauss hFE_indep
    have hsum : Z = (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Unit ⊕ Fin n ⊕ ι₃))
        (EuclideanSpace ℝ (Unit ⊕ Fin n ⊕ ι₃)) +
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Unit ⊕ Fin n ⊕ ι₃))
        (EuclideanSpace ℝ (Unit ⊕ Fin n ⊕ ι₃))) ∘ (fun ω ↦ (Fvec ω, Evec ω)) := by
      ext ω v
      rfl
    rw [hsum]
    exact hpair.map _
  have hF_meas : Measurable Fvec :=
    (MeasurableEquiv.toLp 2 _).measurable.comp
      (Measurable.of_eval fun v ↦ hf.measurable (timeIdx v))
  have hE_meas : Measurable Evec := Eproj.continuous.measurable.comp hε_meas
  have hZm : Measurable Z := hF_meas.add hE_meas
  obtain ⟨hZ_law, hS⟩ := hasLaw_multivariateGaussian_of_hasGaussianLaw hZm hZ_gauss
  let m : EuclideanSpace ℝ (Unit ⊕ Fin n ⊕ ι₃) := WithLp.toLp 2 fun v ↦ ∫ ω, Z ω v ∂P
  let S : Matrix (Unit ⊕ Fin n ⊕ ι₃) (Unit ⊕ Fin n ⊕ ι₃) ℝ :=
    Matrix.of fun u v ↦ cov[fun ω ↦ Z ω u, fun ω ↦ Z ω v; P]
  have hS_eq : (Matrix.of fun u v ↦ cov[fun ω ↦ Z ω u, fun ω ↦ Z ω v; P]) = S := rfl
  rw [hS_eq] at hZ_law hS
  have hε_lp : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 P := fun i ↦
    (hε_gauss.map (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)).memLp_two
  have hZ_inl : (fun ω ↦ Z ω (Sum.inl ())) = f t := funext fun ω ↦ add_zero (f t ω)
  have hZ_inr : ∀ u : ι₃, (fun ω ↦ Z ω (Sum.inr (Sum.inr u))) = f (s u) :=
    fun u ↦ funext fun ω ↦ add_zero (f (s u) ω)
  have hcov_12 : ∀ i : Fin n, S (Sum.inl ()) (Sum.inr (Sum.inl i)) = covFun f P t (x i) :=
    fun i ↦ by
      have hind : IndepFun (f t) (fun ω ↦ ε ω i) P :=
        hfε_indep.comp (measurable_pi_apply t) (measurable_pi_apply i)
      dsimp only [S, Matrix.of_apply]
      rw [hZ_inl]
      exact cov_add_indep_right (hf.memLp_two_eval t) (hf.memLp_two_eval (x i))
        (hε_lp i) hind
  have hcov_32 : ∀ (u : ι₃) (i : Fin n),
      S (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inl i)) = covFun f P (s u) (x i) := fun u i ↦ by
    have hind : IndepFun (f (s u)) (fun ω ↦ ε ω i) P :=
      hfε_indep.comp (measurable_pi_apply (s u)) (measurable_pi_apply i)
    dsimp only [S, Matrix.of_apply]
    rw [hZ_inr u]
    exact cov_add_indep_right (hf.memLp_two_eval (s u)) (hf.memLp_two_eval (x i))
      (hε_lp i) hind
  have hcov_13 : ∀ u : ι₃, S (Sum.inl ()) (Sum.inr (Sum.inr u)) = covFun f P t (s u) :=
    fun u ↦ by
      dsimp only [S, Matrix.of_apply]
      rw [hZ_inl, hZ_inr u]
      rfl
  have hcov_33 : ∀ u v : ι₃,
      S (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inr v)) = covFun f P (s u) (s v) :=
    fun u v ↦ by
      dsimp only [S, Matrix.of_apply]
      rw [hZ_inr u, hZ_inr v]
      rfl
  let e23 : (Unit ⊕ Fin n) ⊕ ι₃ ≃ Unit ⊕ Fin n ⊕ ι₃ := Equiv.sumAssoc Unit (Fin n) ι₃
  have hSe23 : (S.submatrix e23 e23).PosSemidef := hS.submatrix e23
  have hK33 := hSe23.toBlocks₁₂_mul_covariancePseudoInverse_mul
  let S₁₃ : Matrix Unit ι₃ ℝ := S.submatrix Sum.inl (Sum.inr ∘ Sum.inr)
  let S₃₃ : Matrix ι₃ ι₃ ℝ := S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)
  let K : Matrix Unit ι₃ ℝ := S₁₃ * S₃₃.covariancePseudoInverse
  have hsub33 : (S.submatrix e23 e23).submatrix Sum.inr Sum.inr = S₃₃ := by ext i j; rfl
  have hK_orth : ∀ v : ι₃, ∑ u : ι₃, K () u * covFun f P (s u) (s v) = covFun f P t (s v) :=
    fun v ↦ by
      have h := congrFun (congrFun hK33 (Sum.inl ())) v
      rw [Matrix.toBlocks₂₂_eq_submatrix, hsub33] at h
      simpa [Matrix.toBlocks₁₂_eq_submatrix, K, S₁₃, S₃₃, e23, Matrix.mul_apply, hcov_33,
        hcov_13] using h
  have hci_vec := (condIndepFun_triple_of_hasLaw_multivariateGaussian_iff hZm hZ_law hS).mpr ?_
  · have hproj : f t =
        (⇑(EuclideanSpace.proj (𝕜 := ℝ) ())) ∘
          (fun ω ↦ WithLp.toLp 2 fun i : Unit ↦ Z ω (Sum.inl i)) := by
      ext ω
      exact (congrFun hZ_inl ω).symm
    have hy_eq : (fun ω ↦ WithLp.toLp 2 fun j : Fin n ↦ Z ω (Sum.inr (Sum.inl j))) = y := by
      ext ω i
      rfl
    rw [hy_eq] at hci_vec
    rw [hproj]
    convert hci_vec.comp (EuclideanSpace.proj (𝕜 := ℝ) ()).continuous.measurable measurable_id
      using 2
    · ext ω u
      exact (congrFun (hZ_inr u) ω).symm
    · rfl
  · ext ⟨⟩ i
    simp (config := {zeta := false}) only [Matrix.submatrix_apply, Function.comp_apply,
      Matrix.mul_apply, hcov_12, hcov_32]
    change covFun f P t (x i) = ∑ u : ι₃, K () u * covFun f P (s u) (x i)
    obtain ⟨u₀, hleft | hright⟩ := hsep i
    · have ht_eq : covFun f P t (x i) =
          covFun f P t (s u₀) * (varFun f P (s u₀))⁻¹ * covFun f P (s u₀) (x i) :=
        covFun_three_point hf hleft.1.1 hleft.2
      have hu_eq : ∀ u : ι₃, covFun f P (s u) (x i) =
          covFun f P (s u) (s u₀) * (varFun f P (s u₀))⁻¹ * covFun f P (s u₀) (x i) :=
        fun u ↦ covFun_three_point hf (hleft.1.2 u) hleft.2
      calc covFun f P t (x i)
          = (covFun f P t (s u₀) * (varFun f P (s u₀))⁻¹) * covFun f P (s u₀) (x i) := ht_eq
        _ = (∑ u : ι₃, K () u * covFun f P (s u) (s u₀)) * (varFun f P (s u₀))⁻¹ *
              covFun f P (s u₀) (x i) := by rw [hK_orth u₀]
        _ = ∑ u : ι₃, K () u *
              (covFun f P (s u) (s u₀) * (varFun f P (s u₀))⁻¹ * covFun f P (s u₀) (x i)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            ring
        _ = ∑ u : ι₃, K () u * covFun f P (s u) (x i) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← hu_eq u]
    · have ht_eq : covFun f P t (x i) =
          covFun f P t (s u₀) * (varFun f P (s u₀))⁻¹ * covFun f P (s u₀) (x i) := by
        rw [covFun_comm, covFun_three_point hf hright.1 hright.2.1, covFun_comm f P (x i) (s u₀),
          covFun_comm f P (s u₀) t]
        ring
      have hu_eq : ∀ u : ι₃, covFun f P (s u) (x i) =
          covFun f P (s u) (s u₀) * (varFun f P (s u₀))⁻¹ * covFun f P (s u₀) (x i) :=
        fun u ↦ by
          rw [covFun_comm, covFun_three_point hf hright.1 (hright.2.2 u),
            covFun_comm f P (x i) (s u₀), covFun_comm f P (s u₀) (s u)]
          ring
      calc covFun f P t (x i)
          = (covFun f P t (s u₀) * (varFun f P (s u₀))⁻¹) * covFun f P (s u₀) (x i) := ht_eq
        _ = (∑ u : ι₃, K () u * covFun f P (s u) (s u₀)) * (varFun f P (s u₀))⁻¹ *
              covFun f P (s u₀) (x i) := by rw [hK_orth u₀]
        _ = ∑ u : ι₃, K () u *
              (covFun f P (s u) (s u₀) * (varFun f P (s u₀))⁻¹ * covFun f P (s u₀) (x i)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            ring
        _ = ∑ u : ι₃, K () u * covFun f P (s u) (x i) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← hu_eq u]

/-- **Left-tail Markov conditional independence with noisy data**: if `t ≤ x i₀` and `x` is
non-decreasing from `i₀` (e.g. `i₀ = ⟨0, hn⟩`), then `f(t)` is conditionally independent of
the noisy data vector `y = (f(x_i) + ε_i)_{i=1}^n` given `f(x_{i₀})`. -/
theorem condIndepFun_target_noisyObs_of_le
    (hf : IsGaussMarkov f P) {n : ℕ} {x : Fin n → ℝ≥0} {i₀ : Fin n}
    (hi₀ : ∀ i : Fin n, x i₀ ≤ x i) {t : ℝ≥0} (ht : t ≤ x i₀)
    {ε : Ω → Fin n → ℝ} (hε_meas : Measurable ε) (hε_gauss : HasGaussianLaw ε P)
    (hfε_indep : IndepFun (fun ω s ↦ f s ω) ε P) :
    let y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω + ε ω i
    f t ⟂ᵢ[f (x i₀), hf.measurable (x i₀); P] y := by
  intro y
  have hci := condIndepFun_target_noisyObs_of_separating (t := t) hf hε_meas hε_gauss hfε_indep
    (fun _ : Unit ↦ x i₀) fun i ↦ ⟨(), Or.inl ⟨⟨ht, fun _ ↦ le_rfl⟩, hi₀ i⟩⟩
  let e : ℝ ≃ᵐ EuclideanSpace ℝ Unit :=
    (MeasurableEquiv.funUnique Unit ℝ).symm.trans (MeasurableEquiv.toLp 2 (Unit → ℝ))
  have hZ₃_eq : (fun ω ↦ WithLp.toLp 2 fun _ : Unit ↦ f (x i₀) ω) = e ∘ f (x i₀) := by
    ext ω ⟨⟩; rfl
  convert hci using 2
  rw [hZ₃_eq]
  exact (comap_measurableEquiv_comp e (f (x i₀))).symm

/-- **Interior-bracket Markov conditional independence with noisy data**: if `x k ≤ t ≤ x k'`
and every sample time satisfies `x i ≤ x k` or `x k' ≤ x i` (e.g. `k' = ⟨k.1 + 1, ...⟩` when `x`
is non-decreasing), then `f(t)` is conditionally independent of `y` given `(f(x_k), f(x_{k'}))`. -/
theorem condIndepFun_target_noisyObs_of_mem_Icc
    (hf : IsGaussMarkov f P) {n : ℕ} {x : Fin n → ℝ≥0} {k k' : Fin n}
    (hkk' : x k ≤ x k') (hsplit : ∀ i : Fin n, x i ≤ x k ∨ x k' ≤ x i)
    {t : ℝ≥0} (ht₁ : x k ≤ t) (ht₂ : t ≤ x k')
    {ε : Ω → Fin n → ℝ} (hε_meas : Measurable ε) (hε_gauss : HasGaussianLaw ε P)
    (hfε_indep : IndepFun (fun ω s ↦ f s ω) ε P) :
    let z₃ : Ω → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then f (x k) ω else f (x k') ω
    let y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω + ε ω i
    have hz₃m : Measurable z₃ := (MeasurableEquiv.toLp 2 _).measurable.comp
      (Measurable.of_eval fun j ↦ by fin_cases j <;> simp [hf.measurable])
    f t ⟂ᵢ[z₃, hz₃m; P] y := by
  intro z₃ y hz₃m
  let s : Fin 2 → ℝ≥0 := fun j ↦ if j = 0 then x k else x k'
  have hci := condIndepFun_target_noisyObs_of_separating (t := t) hf hε_meas hε_gauss hfε_indep
    s fun i ↦ by
      rcases hsplit i with hik | hk'i
      · refine ⟨0, Or.inr ⟨hik, ht₁, fun j ↦ ?_⟩⟩
        fin_cases j
        · exact le_rfl
        · exact hkk'
      · refine ⟨1, Or.inl ⟨⟨ht₂, fun j ↦ ?_⟩, hk'i⟩⟩
        fin_cases j
        · exact hkk'
        · exact le_rfl
  have hz3 : z₃ = fun ω ↦ WithLp.toLp 2 fun u : Fin 2 ↦ f (s u) ω := by
    ext ω j
    fin_cases j <;> rfl
  convert hci using 2

/-- **Right-tail Markov conditional independence with noisy data**: if `x i₁ ≤ t` and `x` is
non-decreasing up to `i₁` (e.g. `i₁ = ⟨n - 1, hn⟩`), then `f(t)` is conditionally independent of
`y` given `f(x_{i₁})`. -/
theorem condIndepFun_target_noisyObs_of_le_right
    (hf : IsGaussMarkov f P) {n : ℕ} {x : Fin n → ℝ≥0} {i₁ : Fin n}
    (hi₁ : ∀ i : Fin n, x i ≤ x i₁) {t : ℝ≥0} (ht : x i₁ ≤ t)
    {ε : Ω → Fin n → ℝ} (hε_meas : Measurable ε) (hε_gauss : HasGaussianLaw ε P)
    (hfε_indep : IndepFun (fun ω s ↦ f s ω) ε P) :
    let y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω + ε ω i
    f t ⟂ᵢ[f (x i₁), hf.measurable (x i₁); P] y := by
  intro y
  have hci := condIndepFun_target_noisyObs_of_separating (t := t) hf hε_meas hε_gauss hfε_indep
    (fun _ : Unit ↦ x i₁) fun i ↦ ⟨(), Or.inr ⟨hi₁ i, ht, fun _ ↦ le_rfl⟩⟩
  let e : ℝ ≃ᵐ EuclideanSpace ℝ Unit :=
    (MeasurableEquiv.funUnique Unit ℝ).symm.trans (MeasurableEquiv.toLp 2 (Unit → ℝ))
  have hZ₃_eq : (fun ω ↦ WithLp.toLp 2 fun _ : Unit ↦ f (x i₁) ω) = e ∘ f (x i₁) := by
    ext ω ⟨⟩; rfl
  convert hci using 2
  rw [hZ₃_eq]
  exact (comap_measurableEquiv_comp e (f (x i₁))).symm

end NoisyConditionalIndependence

/-! ### 3. Lemma 2 (`lem:conditional-12`): Conditioning on One or Two Process Values -/

section WeightTwo

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two-point regression weight vector `w(x, x', x'')` from Lemma 2 (`lem:conditional-12`). -/
def weightTwo (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x x' x'' : ℝ≥0) : Fin 2 → ℝ :=
  let det := varFun f P x' * varFun f P x'' - covFun f P x' x'' ^ 2
  fun j ↦ if j = 0 then
    (covFun f P x x' * varFun f P x'' - covFun f P x x'' * covFun f P x' x'') / det
  else
    (covFun f P x x'' * varFun f P x' - covFun f P x x' * covFun f P x' x'') / det

/-- Definitional expansion of `weightTwo`. -/
lemma weightTwo_def (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x x' x'' : ℝ≥0) :
    weightTwo f P x x' x'' =
      let det := varFun f P x' * varFun f P x'' - covFun f P x' x'' ^ 2
      fun j ↦ if j = 0 then
        (covFun f P x x' * varFun f P x'' - covFun f P x x'' * covFun f P x' x'') / det
      else
        (covFun f P x x'' * varFun f P x' - covFun f P x x' * covFun f P x' x'') / det := rfl

/-- First coordinate `w(x, x', x'')₀` of the two-point regression weight vector. -/
@[simp]
lemma weightTwo_zero (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x x' x'' : ℝ≥0) :
    weightTwo f P x x' x'' 0 =
      (covFun f P x x' * varFun f P x'' - covFun f P x x'' * covFun f P x' x'') /
        (varFun f P x' * varFun f P x'' - covFun f P x' x'' ^ 2) := rfl

/-- Second coordinate `w(x, x', x'')₁` of the two-point regression weight vector. -/
@[simp]
lemma weightTwo_one (f : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x x' x'' : ℝ≥0) :
    weightTwo f P x x' x'' 1 =
      (covFun f P x x'' * varFun f P x' - covFun f P x x' * covFun f P x' x'') /
        (varFun f P x' * varFun f P x'' - covFun f P x' x'' ^ 2) := rfl

end WeightTwo

section LemmaConditional12

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {f : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]

/-- **Lemma 2, part 1 (`lem:conditional-12`)**:
For any Gauss–Markov process `f` and `x, x' ≥ 0`, `f(x) | f(x')` is Gaussian with conditional
mean `m(x) + (C(x, x') / V(x')) (f(x') - m(x'))` and conditional variance
`V(x) - C(x, x')^2 / V(x')` (eqs. `eq:conditional-mean-1`–`eq:conditional-variance-1`). -/
theorem lemma_conditional_1 (hf : IsGaussMarkov f P) (x x' : ℝ≥0) :
    condDistrib (f x) (f x') P =ᵐ[P.map (f x')]
      (fun z' ↦ gaussianReal
        (meanFun f P x + (covFun f P x x' / varFun f P x') * (z' - meanFun f P x'))
        (varFun f P x - covFun f P x x' ^ 2 / varFun f P x').toNNReal) ∧
    P[f x | MeasurableSpace.comap (f x') inferInstance] =ᵐ[P]
      (fun ω ↦ meanFun f P x +
        (covFun f P x x' / varFun f P x') * (f x' ω - meanFun f P x')) ∧
    condVar P (f x) (f x') =ᵐ[P]
      (fun _ ↦ varFun f P x - covFun f P x x' ^ 2 / varFun f P x') := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let t : Unit ⊕ Unit → ℝ≥0
    | Sum.inl () => x
    | Sum.inr () => x'
  obtain ⟨hZ, hS⟩ := hf.hasLaw_tuple t
  let Z : Ω → EuclideanSpace ℝ (Unit ⊕ Unit) := fun ω ↦ WithLp.toLp 2 fun u ↦ f (t u) ω
  let m : EuclideanSpace ℝ (Unit ⊕ Unit) := WithLp.toLp 2 fun u ↦ meanFun f P (t u)
  let S : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := Matrix.of fun u v ↦ covFun f P (t u) (t v)
  have hZm : Measurable Z :=
    (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun u ↦ hf.measurable (t u))
  have h22 : S.submatrix Sum.inr Sum.inr = Matrix.of fun (_ _ : Unit) ↦ varFun f P x' := by
    ext ⟨⟩ ⟨⟩; rfl
  have hmean_eq : ∀ z₂ : EuclideanSpace ℝ Unit,
      (m.gaussianCondMean S z₂) () =
        meanFun f P x + (covFun f P x x' / varFun f P x') * (z₂ () - meanFun f P x') :=
    fun z₂ ↦ by
      rw [EuclideanSpace.gaussianCondMean_def]
      change meanFun f P x +
          ((S.submatrix Sum.inl Sum.inr *
            (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
            (z₂ - (EuclideanSpace.sumEquivProd m).2)) () = _
      have hmul : ((S.submatrix Sum.inl Sum.inr *
          (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
          (z₂ - (EuclideanSpace.sumEquivProd m).2)).ofLp =
          (S.submatrix Sum.inl Sum.inr *
            (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse).mulVec
            (z₂ - (EuclideanSpace.sumEquivProd m).2).ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) _ _
      change meanFun f P x + ((S.submatrix Sum.inl Sum.inr *
          (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
          (z₂ - (EuclideanSpace.sumEquivProd m).2)).ofLp () = _
      rw [hmul, h22]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_unique,
        Matrix.submatrix_apply, WithLp.ofLp_sub]
      rw [unit_covariancePseudoInverse_apply (varFun f P x') (varFun_nonneg f P x')]
      change meanFun f P x +
        covFun f P x x' * (varFun f P x')⁻¹ * (z₂ () - meanFun f P x') = _
      rw [div_eq_mul_inv]
  have hcov_eq : S.gaussianCondCov () () =
      varFun f P x - covFun f P x x' ^ 2 / varFun f P x' := by
    rw [Matrix.gaussianCondCov_def, h22]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.submatrix_apply]
    rw [unit_covariancePseudoInverse_apply (varFun f P x') (varFun_nonneg f P x')]
    change varFun f P x - covFun f P x x' * (varFun f P x')⁻¹ * covFun f P x' x = _
    rw [covFun_comm f P x' x]
    ring
  have hcd := condDistrib_scalar_of_hasLaw_multivariateGaussian hZm hZ hS
  have hce := condExp_fst_of_hasLaw_multivariateGaussian hZm hZ hS ()
  have hcv := condVar_fst_of_hasLaw_multivariateGaussian hZm hZ hS ()
  let e : ℝ ≃ᵐ EuclideanSpace ℝ Unit :=
    (MeasurableEquiv.funUnique Unit ℝ).symm.trans (MeasurableEquiv.toLp 2 (Unit → ℝ))
  have hfx'_eq : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) = e ∘ f x' := by
    ext ω ⟨⟩; rfl
  refine ⟨?_, ?_, ?_⟩
  · have hcomp := condDistrib_comp_equiv (P := P) (hf.measurable x') (hf.measurable x) e
    rw [← hfx'_eq] at hcomp
    have hmap_eq : P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) =
        (P.map (f x')).map e := by
      rw [hfx'_eq, ← Measure.map_map e.measurable (hf.measurable x')]
    have hcomp' : ∀ᵐ z' ∂(P.map (f x')),
        condDistrib (f x) (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P (e z') =
          condDistrib (f x) (f x') P (e.symm (e z')) :=
      ae_of_ae_map e.measurable.aemeasurable (by rw [← hmap_eq]; exact hcomp)
    have hcd' := ae_of_ae_map e.measurable.aemeasurable (by rw [← hmap_eq]; exact hcd)
    filter_upwards [hcomp', hcd'] with z' hz1 hz2
    simp only [e.symm_apply_apply] at hz1
    rw [← hz1]
    exact hz2.trans (by rw [hmean_eq (e z'), hcov_eq]; rfl)
  · have hσ : MeasurableSpace.comap (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) inferInstance =
        MeasurableSpace.comap (f x') inferInstance := by
      rw [hfx'_eq]
      exact comap_measurableEquiv_comp e (f x')
    rw [hσ] at hce
    filter_upwards [hce] with ω hω
    exact hω.trans (hmean_eq ((fun ω' ↦ (EuclideanSpace.sumEquivProd (Z ω')).2) ω))
  · have hσ : MeasurableSpace.comap (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) inferInstance =
        MeasurableSpace.comap (f x') inferInstance := by
      rw [hfx'_eq]
      exact comap_measurableEquiv_comp e (f x')
    have hcv' : condVar P (f x) (f x') =
        condVar P (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 ())
          (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) := by
      simp_rw [condVar_def, hσ]
      rfl
    rw [hcv']
    filter_upwards [hcv] with ω hω
    exact hω.trans hcov_eq

/-- **Lemma 2, part 2 (`lem:conditional-12`, general pseudoinverse form)**:
Unconditional conditional distribution, conditional expectation, and conditional variance of
`f(x)` given `(f(x'), f(x''))`, valid even when `(f(x'), f(x''))` has singular covariance. -/
theorem lemma_conditional_2_pseudoinv (hf : IsGaussMarkov f P) (x x' x'' : ℝ≥0) :
    let Z₂ : Ω → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then f x' ω else f x'' ω
    let m : EuclideanSpace ℝ (Unit ⊕ Fin 2) := WithLp.toLp 2 fun u ↦
      match u with
      | Sum.inl () => meanFun f P x
      | Sum.inr j => if j = 0 then meanFun f P x' else meanFun f P x''
    let t : Unit ⊕ Fin 2 → ℝ≥0
      | Sum.inl () => x
      | Sum.inr j => if j = 0 then x' else x''
    let S : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
      Matrix.of fun u v ↦ covFun f P (t u) (t v)
    condDistrib (f x) Z₂ P =ᵐ[P.map Z₂]
      (fun z₂ ↦ gaussianReal ((m.gaussianCondMean S z₂) ())
        (S.gaussianCondCov () ()).toNNReal) ∧
    P[f x | MeasurableSpace.comap Z₂ inferInstance] =ᵐ[P]
      (fun ω ↦ (m.gaussianCondMean S (Z₂ ω)) ()) ∧
    condVar P (f x) Z₂ =ᵐ[P] (fun _ ↦ S.gaussianCondCov () ()) := by
  intro Z₂ m t S
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  obtain ⟨hZ, hS⟩ := hf.hasLaw_tuple t
  let Z : Ω → EuclideanSpace ℝ (Unit ⊕ Fin 2) := fun ω ↦ WithLp.toLp 2 fun u ↦ f (t u) ω
  have hZm : Measurable Z :=
    (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun u ↦ hf.measurable (t u))
  have hZ₂_eq : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) = Z₂ := by
    ext ω j
    fin_cases j <;> rfl
  have hm_eq : (WithLp.toLp 2 fun u ↦ meanFun f P (t u)) = m := by
    ext (⟨⟩ | j)
    · rfl
    · fin_cases j <;> rfl
  have hS_eq : (Matrix.of fun i j ↦ covFun f P (t i) (t j)) = S := rfl
  have hZ' : HasLaw Z (multivariateGaussian m S) P := by
    rw [← hm_eq, ← hS_eq]
    exact hZ
  have hcd := condDistrib_scalar_of_hasLaw_multivariateGaussian hZm hZ' hS
  have hce := condExp_fst_of_hasLaw_multivariateGaussian hZm hZ' hS ()
  have hcv := condVar_fst_of_hasLaw_multivariateGaussian hZm hZ' hS ()
  have hfst : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 ()) = f x := rfl
  have hZ₂_pt : ∀ ω, (EuclideanSpace.sumEquivProd (Z ω)).2 = Z₂ ω :=
    fun ω ↦ congrFun hZ₂_eq ω
  rw [hZ₂_eq] at hcd hce hcv
  rw [hfst] at hce
  simp_rw [hZ₂_pt] at hce
  exact ⟨hcd, hce, hcv⟩

private noncomputable def invTwoByTwo (a b d det : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then det⁻¹ * d else -(det⁻¹ * b))
    else (if j = 0 then -(det⁻¹ * b) else det⁻¹ * a)

private lemma mul_invTwoByTwo {a b d : ℝ} (hdet : a * d - b ^ 2 ≠ 0) :
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a else b)
      else (if j = 0 then b else d)) *
      invTwoByTwo a b d (a * d - b ^ 2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [invTwoByTwo, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- **Lemma 2, part 2 (`lem:conditional-12`, lines 162–165)**:
When `(f(x'), f(x''))` has nonsingular covariance `V(x') V(x'') - C(x', x'')^2 ≠ 0`,
`f(x) | (f(x'), f(x''))` is Gaussian with mean
`m(x) + w₁ (f(x') - m(x')) + w₂ (f(x'') - m(x''))` and variance
`V(x) - (w₁ C(x, x') + w₂ C(x, x''))`, where `w = weightTwo f P x x' x''`. -/
theorem lemma_conditional_2 (hf : IsGaussMarkov f P) {x x' x'' : ℝ≥0}
    (hdet : varFun f P x' * varFun f P x'' - covFun f P x' x'' ^ 2 ≠ 0) :
    let Z₂ : Ω → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then f x' ω else f x'' ω
    let w := weightTwo f P x x' x''
    condDistrib (f x) Z₂ P =ᵐ[P.map Z₂]
      (fun z₂ ↦ gaussianReal
        (meanFun f P x + (w 0 * (z₂ 0 - meanFun f P x') + w 1 * (z₂ 1 - meanFun f P x'')))
        (varFun f P x - (w 0 * covFun f P x x' + w 1 * covFun f P x x'')).toNNReal) ∧
    P[f x | MeasurableSpace.comap Z₂ inferInstance] =ᵐ[P]
      (fun ω ↦ meanFun f P x +
        (w 0 * (f x' ω - meanFun f P x') + w 1 * (f x'' ω - meanFun f P x''))) ∧
    condVar P (f x) Z₂ =ᵐ[P]
      (fun _ ↦ varFun f P x - (w 0 * covFun f P x x' + w 1 * covFun f P x x'')) := by
  intro Z₂ w
  let t : Unit ⊕ Fin 2 → ℝ≥0
    | Sum.inl () => x
    | Sum.inr j => if j = 0 then x' else x''
  let m : EuclideanSpace ℝ (Unit ⊕ Fin 2) := WithLp.toLp 2 fun u ↦ meanFun f P (t u)
  let S : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ := Matrix.of fun u v ↦ covFun f P (t u) (t v)
  obtain ⟨_, hS⟩ := hf.hasLaw_tuple t
  let S₂₂ : Matrix (Fin 2) (Fin 2) ℝ := S.submatrix Sum.inr Sum.inr
  let det : ℝ := varFun f P x' * varFun f P x'' - covFun f P x' x'' ^ 2
  have hS₂₂_eq : S₂₂ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then varFun f P x' else covFun f P x' x'')
      else (if j = 0 then covFun f P x' x'' else varFun f P x'') := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S₂₂, S, t, varFun_def, covFun_comm]
  have hmul : S₂₂ * invTwoByTwo (varFun f P x') (covFun f P x' x'') (varFun f P x'') det = 1 := by
    rw [hS₂₂_eq]
    exact mul_invTwoByTwo hdet
  have hunit : IsUnit S₂₂ :=
    (Matrix.isUnit_iff_isUnit_det S₂₂).mpr (by
      rw [hS₂₂_eq, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [← sq]
      exact Ne.isUnit hdet)
  have hpd : S₂₂.PosDef := (posDef_submatrix_inr_iff_isUnit hS).mpr hunit
  have hinv : S₂₂⁻¹ = invTwoByTwo (varFun f P x') (covFun f P x' x'') (varFun f P x'') det :=
    Matrix.inv_eq_right_inv hmul
  have hpse : S₂₂.covariancePseudoInverse =
      invTwoByTwo (varFun f P x') (covFun f P x' x'') (varFun f P x'') det := by
    rw [Matrix.covariancePseudoInverse_of_posDef hpd, hinv]
  have h13_0 : S.submatrix Sum.inl Sum.inr () 0 = covFun f P x x' := rfl
  have h13_1 : S.submatrix Sum.inl Sum.inr () 1 = covFun f P x x'' := rfl
  have hK0 : (S.submatrix Sum.inl Sum.inr * S₂₂.covariancePseudoInverse) () 0 = w 0 := by
    dsimp only [w]
    rw [hpse, Matrix.mul_apply, Fin.sum_univ_two, h13_0, h13_1, weightTwo_zero]
    simp only [invTwoByTwo, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, det]
    ring
  have hK1 : (S.submatrix Sum.inl Sum.inr * S₂₂.covariancePseudoInverse) () 1 = w 1 := by
    dsimp only [w]
    rw [hpse, Matrix.mul_apply, Fin.sum_univ_two, h13_0, h13_1, weightTwo_one]
    simp only [invTwoByTwo, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, det]
    ring
  have hmean_eq : ∀ z₂ : EuclideanSpace ℝ (Fin 2),
      (m.gaussianCondMean S z₂) () =
        meanFun f P x + (w 0 * (z₂ 0 - meanFun f P x') + w 1 * (z₂ 1 - meanFun f P x'')) :=
    fun z₂ ↦ by
      rw [EuclideanSpace.gaussianCondMean_def]
      have hmulv : ((S.submatrix Sum.inl Sum.inr * S₂₂.covariancePseudoInverse).toEuclideanLin
          (z₂ - (EuclideanSpace.sumEquivProd m).2)).ofLp =
          (S.submatrix Sum.inl Sum.inr * S₂₂.covariancePseudoInverse).mulVec
            (z₂ - (EuclideanSpace.sumEquivProd m).2).ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) _ _
      change meanFun f P x + ((S.submatrix Sum.inl Sum.inr *
          S₂₂.covariancePseudoInverse).toEuclideanLin
          (z₂ - (EuclideanSpace.sumEquivProd m).2)).ofLp () = _
      rw [hmulv]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub]
      rw [hK0, hK1]
      rfl
  have hcov_eq : S.gaussianCondCov () () =
      varFun f P x - (w 0 * covFun f P x x' + w 1 * covFun f P x x'') := by
    rw [Matrix.gaussianCondCov_def]
    change S (Sum.inl ()) (Sum.inl ()) -
        ∑ j : Fin 2, (S.submatrix Sum.inl Sum.inr * S₂₂.covariancePseudoInverse) () j *
          S (Sum.inr j) (Sum.inl ()) = _
    rw [Fin.sum_univ_two, hK0, hK1]
    simp only [S, t, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, varFun_def]
    rw [covFun_comm f P x' x, covFun_comm f P x'' x]
  have hm_eq : m = WithLp.toLp 2 fun u : Unit ⊕ Fin 2 ↦
      match u with
      | Sum.inl () => meanFun f P x
      | Sum.inr j => if j = 0 then meanFun f P x' else meanFun f P x'' := by
    ext (⟨⟩ | j)
    · rfl
    · fin_cases j <;> rfl
  rw [hm_eq] at hmean_eq
  dsimp only [S, t] at hmean_eq hcov_eq
  obtain ⟨hcd, hce, hcv⟩ := lemma_conditional_2_pseudoinv hf x x' x''
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hcd] with z₂ hz₂
    rw [hz₂, hmean_eq z₂, hcov_eq]
  · filter_upwards [hce] with ω hω
    exact hω.trans (hmean_eq (Z₂ ω))
  · filter_upwards [hcv] with ω hω
    exact hω.trans hcov_eq

end LemmaConditional12

end Papers.arxiv_2404_00784
