module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12102.OUGaussianMixing
public import Papers.arxiv_2409_12102.OUGaussianProcess
public import Papers.arxiv_2409_12102.OUMarkovErgodicity

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiIto
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Ornstein–Uhlenbeck Statistics, Stationarity, and Ergodicity Instantiation (Theorems 3.4–3.6)

This module formalizes Chapter 3, Theorems 3.4–3.6 of Vivek Kaushik, *Cyclicity Analysis of the
Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`), working directly on `ouExplicitProcess` under
standard Lean axioms:

1. **Theorem 3.4 (`\label{thm: OU Process Statistics}`, eqs. (3.14)–(3.15))**: proves that the
   Ornstein–Uhlenbeck process has zero mean (`ouMean_eq_zero`), computes the stochastic-convolution
   autocovariance via Itô cross-orthogonality and isometry (`ouStochPart_covariance_eq`), derives
   the full autocovariance formula (`ouAutocov_formula`), and identifies second moments with
   autocovariances (`ouSecondMoment_eq_ouAutocov`).
2. **Theorem 3.5 (`\label{thm: OU Process Stationary}`, eq. (3.16) and remark)**: under
   `(-B).IsHurwitzStable` and `X₀ ~ ouStationaryLaw B Σ`, proves the lag-only autocovariance
   formulas (`ouAutocov_add_right`, `ouAutocov_add_left`), constant covariance matrix `V_x(t) = S`
   (`ouAutocov_self_eq`, `ouSecondMoment_self_eq`), weak shift-invariance
   (`ouAutocov_shift_invariant`), asymptotic covariance decay (`ouAutocov_tendsto_zero`),
   marginal Gaussian stationarity `x(t) ~ N(0, S)` (`hasLaw_ouExplicitProcess_eval`), and strict
   finite-dimensional stationarity (`ouExplicitProcess_strictlyStationary`).
3. **Theorem 3.6 (`\label{thm: OU Process Ergodicity}`)**: establishes coordinatewise measurability
   (`measurable_ouExplicitProcess_eval`) and almost-sure path continuity
   (`ae_continuous_ouExplicitProcess`), instantiates the path-space strong-mixing, shift-ergodicity,
   and Birkhoff empirical second-moment SLLN (`ouExplicitProcess_birkhoff_outer`,
   `exists_continuous_modification_ouExplicitProcess_ergodic`), and bundles unique stationary law,
   Foster–Lyapunov drift, and Birkhoff SLLN in `ouProcess_ergodic_theorem`.

## Main declarations

- **Theorem 3.4**: `ouMean_eq_zero`, `ouStochPart_covariance_eq`, `ouAutocov_formula`,
  `ouSecondMoment_eq_ouAutocov`.
- **Theorem 3.5**: `ouAutocov_add_right`, `ouAutocov_add_left`, `ouAutocov_self_eq`,
  `ouSecondMoment_self_eq`, `ouAutocov_shift_invariant`, `ouAutocov_tendsto_zero`,
  `hasLaw_ouExplicitProcess_eval`, `ouExplicitProcess_strictlyStationary`.
- **Theorem 3.6**: `measurable_ouExplicitProcess_eval`, `ae_continuous_ouExplicitProcess`,
  `ouExplicitProcess_birkhoff_outer`,
  `exists_continuous_modification_ouExplicitProcess_ergodic`, `ouProcess_ergodic_theorem`.

## Source correspondence

Corresponds to `Chapter3/ch3-ouprocess.tex` (`arXiv:2409.12102v1`,
§3.1 Theorems 3.4–3.5 and §3.2 Theorem 3.6).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open Complex Filter Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### Private Algebraic, Continuity, and Moment Helpers -/

section Helpers

private lemma finset_sum_apply_of_closed {α β ι : Type*} [AddCommMonoid β]
    {Q : (α → β) → Prop} (h0 : Q fun _ ↦ 0)
    (hadd : ∀ f g, Q f → Q g → Q fun x ↦ f x + g x)
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Q (f i)) :
    Q fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using h0
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq]
    exact hadd _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_apply {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) :=
  finset_sum_apply_of_closed (Q := Continuous) continuous_const (fun _ _ ↦ Continuous.add) s hf

private lemma measurable_finset_sum_apply {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [AddCommMonoid β] [MeasurableAdd₂ β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Measurable (f i)) : Measurable (fun a ↦ ∑ i ∈ s, f i a) :=
  finset_sum_apply_of_closed (Q := Measurable) measurable_const (fun _ _ ↦ Measurable.add) s hf

private lemma memLp_finset_sum_apply {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {p : ℝ≥0∞} {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun a ↦ ∑ i ∈ s, f i a) p μ :=
  finset_sum_apply_of_closed (Q := fun g ↦ MemLp g p μ) MemLp.zero (fun _ _ ↦ MemLp.add) s hf

private lemma integrable_finset_sum_apply {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ :=
  finset_sum_apply_of_closed (Q := fun g ↦ Integrable g μ) (integrable_zero _ _ _)
    (fun _ _ ↦ Integrable.add) s hf

private lemma integral_finset_sum_apply {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_apply t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_fintype_sum_double {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] {P : Measure Ω} (f : α → β → Ω → ℝ)
    (hf : ∀ a b, Integrable (f a b) P) :
    Integrable (fun ω ↦ ∑ a : α, ∑ b : β, f a b ω) P :=
  integrable_finset_sum_apply Finset.univ fun a _ ↦
    integrable_finset_sum_apply Finset.univ fun b _ ↦ hf a b

private lemma integral_fintype_sum_double {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] {P : Measure Ω} (f : α → β → Ω → ℝ)
    (hf : ∀ a b, Integrable (f a b) P) :
    ∫ ω, (∑ a : α, ∑ b : β, f a b ω) ∂P = ∑ a : α, ∑ b : β, ∫ ω, f a b ω ∂P := by
  rw [integral_finset_sum_apply Finset.univ fun a _ ↦
    integrable_finset_sum_apply Finset.univ fun b _ ↦ hf a b]
  exact Finset.sum_congr rfl fun a _ ↦ integral_finset_sum_apply Finset.univ fun b _ ↦ hf a b

private lemma continuous_ouGreen_comp {α : Type*} [TopologicalSpace α] {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ) {φ : α → ℝ}
    (hφ : Continuous φ) (i : Fin N) (m : Fin M) :
    Continuous (fun a : α ↦ (ouGreen B (φ a) * S) i m) := by
  have heq : (fun a : α ↦ (ouGreen B (φ a) * S) i m) =
      fun a ↦ ∑ k : Fin N, ouGreen B (φ a) i k * S k m :=
    funext fun _ ↦ Matrix.mul_apply
  rw [heq]
  refine continuous_finset_sum_apply Finset.univ fun k _ ↦ ?_
  exact (((continuous_apply k).comp ((continuous_apply i).comp (continuous_ouGreen B))).comp
    hφ).mul continuous_const

private lemma continuous_ouGreen_diffusion_mul_transpose {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ) (s t : ℝ) :
    Continuous (fun u : ℝ ↦
      ouGreen B (s - u) * ouDiffusion S * (ouGreen B (t - u))ᵀ) := by
  have h1 : Continuous (fun u : ℝ ↦ ouGreen B (s - u)) :=
    (continuous_ouGreen B).comp (continuous_const.sub continuous_id)
  have h2 : Continuous (fun u : ℝ ↦ (ouGreen B (t - u))ᵀ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      ((continuous_apply i).comp ((continuous_apply j).comp
        ((continuous_ouGreen B).comp (continuous_const.sub continuous_id))))
  exact (h1.mul continuous_const).mul h2

private lemma matrix_entry_intervalIntegral {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i j : Fin N) :
    (∫ u in a..b, f u) i j = ∫ u in a..b, f u i j := by
  let L : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin N → ℝ) i)
  exact L.intervalIntegral_comp_comm hf |>.symm

private lemma two_smul_integral_ouGreen_eq_gramian {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ) (t : ℝ) :
    (2 : ℝ) • ∫ u in (0 : ℝ)..t,
        ouGreen B (t - u) * ouDiffusion S * (ouGreen B (t - u))ᵀ =
      Matrix.continuousControllabilityGramian (-B) S t := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun v : ℝ ↦ ouGreen B v * ouDiffusion S * (ouGreen B v)ᵀ) t (a := (0 : ℝ)) (b := t)
  rw [sub_self, sub_zero] at hsub
  rw [hsub]
  have hcont : Continuous (fun v : ℝ ↦ ouGreen B v * ouDiffusion S * (ouGreen B v)ᵀ) := by
    have h1 : Continuous (fun v : ℝ ↦ (ouGreen B v)ᵀ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        ((continuous_apply i).comp ((continuous_apply j).comp (continuous_ouGreen B)))
    exact ((continuous_ouGreen B).mul continuous_const).mul h1
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul,
    matrix_entry_intervalIntegral (hcont.intervalIntegrable 0 t) i j,
    ← intervalIntegral.integral_const_mul,
    Matrix.continuousControllabilityGramian_apply]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have hmat : (2 : ℝ) • (ouGreen B v * ouDiffusion S * (ouGreen B v)ᵀ) =
      NormedSpace.exp (v • (-B)) * (S * Sᵀ) * NormedSpace.exp (v • (-B)ᵀ) := by
    rw [ouGreen_def, ouDiffusion_def, ← Matrix.exp_transpose, Matrix.transpose_smul,
      neg_smul, ← smul_neg, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    norm_num
  simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hmat i) j

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
  {S₀ : Matrix (Fin N) (Fin N) ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X₀ : Ω → Fin N → ℝ}

private lemma memLp_init_coord_of_hasLaw
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 S₀) P) (i : Fin N) :
    MemLp (fun ω ↦ X₀ ω i) 2 P :=
  (hX₀_law.hasGaussianLaw.map_fun (EuclideanSpace.proj i)).memLp_two

private lemma integral_init_coord_eq_zero
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 S₀) P) (i : Fin N) :
    ∫ ω, X₀ ω i ∂P = 0 := by
  have h1 : ∫ ω, X₀ ω i ∂P =
      ∫ x : EuclideanSpace ℝ (Fin N), (EuclideanSpace.proj i) x
        ∂(P.map (fun ω ↦ WithLp.toLp 2 (X₀ ω))) := by
    rw [integral_map hX₀_law.aemeasurable
      (EuclideanSpace.proj i).continuous.aestronglyMeasurable]
    rfl
  rw [h1, hX₀_law.map_eq]
  exact TauCeti.Probability.integral_eval_multivariateGaussian 0 S₀ i

private lemma covariance_init_coord (hS₀ : S₀.PosSemidef)
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 S₀) P)
    (i j : Fin N) :
    cov[fun ω ↦ X₀ ω i, fun ω ↦ X₀ ω j; P] = S₀ i j := by
  have hmap := ProbabilityTheory.covariance_map_fun
    (μ := P) (Z := fun ω ↦ WithLp.toLp 2 (X₀ ω))
    (X := fun x : EuclideanSpace ℝ (Fin N) ↦ x i)
    (Y := fun x : EuclideanSpace ℝ (Fin N) ↦ x j)
    (EuclideanSpace.proj i).continuous.aestronglyMeasurable
    (EuclideanSpace.proj j).continuous.aestronglyMeasurable
    hX₀_law.aemeasurable
  rw [hX₀_law.map_eq, ProbabilityTheory.covariance_eval_multivariateGaussian hS₀ i j] at hmap
  exact hmap.symm

private lemma memLp_ouDetPart_eval (B : Matrix (Fin N) (Fin N) ℝ)
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 S₀) P)
    (t : ℝ≥0) (i : Fin N) :
    MemLp (fun ω ↦ ouDetPart B X₀ t ω i) 2 P := by
  have heq : (fun ω ↦ ouDetPart B X₀ t ω i) =
      fun ω ↦ ∑ k : Fin N, ouGreen B (t : ℝ) i k * X₀ ω k := by
    ext ω; simp [ouDetPart_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact memLp_finset_sum_apply Finset.univ fun k _ ↦
    (memLp_init_coord_of_hasLaw hX₀_law k).const_mul _

private lemma memLp_ouStochPart_eval (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    [IsProbabilityMeasure P] (hWc : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω)) (t : ℝ≥0) (i : Fin N) :
    MemLp (fun ω ↦ ouStochPart B S ℱ W P hWc t ω i) 2 P := by
  have heq : (fun ω ↦ ouStochPart B S ℱ W P hWc t ω i) = fun ω ↦
      ∑ j : Fin N, ouGreen B (t : ℝ) i j *
        ∑ m : Fin M, (hWc m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω :=
    funext fun ω ↦ ouStochPart_apply B S ℱ W P hWc t ω i
  rw [heq]
  refine memLp_finset_sum_apply Finset.univ fun j _ ↦
    (memLp_finset_sum_apply Finset.univ fun m _ ↦ ?_).const_mul _
  exact (hWc m).memLp_itoIntegral (hW_cont m)
    (brownianIntegrable_of_continuous_det (continuous_ouGreen_comp B S continuous_neg j m)) t

private lemma memLp_ouExplicitProcess_eval (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 S₀) P)
    (t : ℝ≥0) (i : Fin N) :
    MemLp (fun ω ↦ ouExplicitProcess B S ℱ W P
      (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀ t ω i) 2 P := by
  have := hW.isProbabilityMeasure
  have heq : (fun ω ↦ ouExplicitProcess B S ℱ W P
        (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀ t ω i) =
      fun ω ↦ ouDetPart B X₀ t ω i +
        ouStochPart B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) t ω i :=
    funext fun ω ↦ ouExplicitProcess_apply B S ℱ W P _ X₀ t ω i
  rw [heq]
  exact (memLp_ouDetPart_eval B hX₀_law t i).add
    (memLp_ouStochPart_eval B S (fun m ↦ hW.coord_isFilteredPreBrownianReal m) hW_cont t i)

private lemma integral_ouStochPart_eq_zero (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω)) (t : ℝ≥0) (i : Fin N) :
    ∫ ω, ouStochPart B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) t ω i ∂P = 0 := by
  have := hW.isProbabilityMeasure
  let hWc := fun m : Fin M ↦ hW.coord_isFilteredPreBrownianReal m
  have hbi (j : Fin N) (m : Fin M) :
      BrownianIntegrable ℱ P (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) :=
    brownianIntegrable_of_continuous_det (continuous_ouGreen_comp B S continuous_neg j m)
  have hint_jm (j : Fin N) (m : Fin M) :
      Integrable (fun ω ↦ (hWc m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω) P :=
    ((hWc m).memLp_itoIntegral (hW_cont m) (hbi j m) t).integrable one_le_two
  simp_rw [ouStochPart_apply]
  rw [integral_finset_sum_apply Finset.univ fun j _ ↦
    (integrable_finset_sum_apply Finset.univ fun m _ ↦ hint_jm j m).const_mul _]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, integral_finset_sum_apply Finset.univ fun m _ ↦ hint_jm j m]
  have hsum0 : ∑ m : Fin M,
      ∫ ω, (hWc m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω ∂P = 0 :=
    Finset.sum_eq_zero fun m _ ↦ (hWc m).integral_itoIntegral_eq_zero (hW_cont m) (hbi j m) t
  rw [hsum0, mul_zero]

private lemma isGaussianProcess_ouStationary {B : Matrix (Fin N) (Fin N) ℝ}
    {S : Matrix (Fin N) (Fin M) ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) :
    IsGaussianProcess
      (ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀) P :=
  isGaussianProcess_ouExplicitProcess_of_hasLaw B S hW hW_cont
    (by rwa [← ouStationaryLaw_def]) hind

end Helpers

/-! ### 1. Mean and Autocovariance of the Ornstein–Uhlenbeck Process (Theorem 3.4) -/

section Theorem34

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
  {S₀ : Matrix (Fin N) (Fin N) ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X₀ : Ω → Fin N → ℝ}

/-- Every coordinate of the Ornstein–Uhlenbeck process with centered Gaussian initial condition
has zero expectation at every time `t`. -/
theorem ouMean_eq_zero (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 S₀) P)
    (t : ℝ≥0) (i : Fin N) :
    ∫ ω, ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
      X₀ t ω i ∂P = 0 := by
  have := hW.isProbabilityMeasure
  let hWc := fun m : Fin M ↦ hW.coord_isFilteredPreBrownianReal m
  have hdet_int : Integrable (fun ω ↦ ouDetPart B X₀ t ω i) P :=
    (memLp_ouDetPart_eval B hX₀_law t i).integrable one_le_two
  have hstoch_int : Integrable (fun ω ↦ ouStochPart B S ℱ W P hWc t ω i) P :=
    (memLp_ouStochPart_eval B S hWc hW_cont t i).integrable one_le_two
  have hdet_zero : ∫ ω, ouDetPart B X₀ t ω i ∂P = 0 := by
    have heq : (fun ω ↦ ouDetPart B X₀ t ω i) =
        fun ω ↦ ∑ k : Fin N, ouGreen B (t : ℝ) i k * X₀ ω k := by
      ext ω; simp [ouDetPart_apply, Matrix.mulVec, dotProduct]
    rw [heq, integral_finset_sum_apply Finset.univ fun k _ ↦
      ((memLp_init_coord_of_hasLaw hX₀_law k).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [integral_const_mul, integral_init_coord_eq_zero hX₀_law k, mul_zero]
  simp_rw [ouExplicitProcess_apply]
  rw [integral_add hdet_int hstoch_int, hdet_zero,
    integral_ouStochPart_eq_zero B S hW hW_cont t i, add_zero]

/-- Autocovariance formula for the stochastic convolution component `ouStochPart` of the
Ornstein–Uhlenbeck process. -/
theorem ouStochPart_covariance_eq (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (s t : ℝ≥0) (i j : Fin N) :
    cov[fun ω ↦ ouStochPart B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) s ω i,
        fun ω ↦ ouStochPart B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) t ω j; P] =
      ((2 : ℝ) • ∫ u in (0 : ℝ)..min (s : ℝ) (t : ℝ),
        ouGreen B ((s : ℝ) - u) * ouDiffusion S * (ouGreen B ((t : ℝ) - u))ᵀ) i j := by
  have := hW.isProbabilityMeasure
  let hWc := fun m : Fin M ↦ hW.coord_isFilteredPreBrownianReal m
  rw [covariance_eq_sub (memLp_ouStochPart_eval B S hWc hW_cont s i)
      (memLp_ouStochPart_eval B S hWc hW_cont t j),
    integral_ouStochPart_eq_zero B S hW hW_cont s i,
    integral_ouStochPart_eq_zero B S hW hW_cont t j, mul_zero, sub_zero]
  let g₁ (m : Fin M) (u : ℝ) : ℝ := (ouGreen B ((s : ℝ) - u) * S) i m
  let g₂ (m : Fin M) (u : ℝ) : ℝ := (ouGreen B ((t : ℝ) - u) * S) j m
  have hg₁_cont (m : Fin M) : Continuous (g₁ m) :=
    continuous_ouGreen_comp B S (continuous_const.sub continuous_id) i m
  have hg₂_cont (m : Fin M) : Continuous (g₂ m) :=
    continuous_ouGreen_comp B S (continuous_const.sub continuous_id) j m
  have hbi₁ (m : Fin M) : BrownianIntegrable ℱ P (fun u _ ↦ g₁ m (u : ℝ)) :=
    brownianIntegrable_of_continuous_det (hg₁_cont m)
  have hbi₂ (m : Fin M) : BrownianIntegrable ℱ P (fun u _ ↦ g₂ m (u : ℝ)) :=
    brownianIntegrable_of_continuous_det (hg₂_cont m)
  let I₁ (m : Fin M) (ω : Ω) : ℝ := (hWc m).itoIntegral (fun u _ ↦ g₁ m (u : ℝ)) s ω
  let I₂ (m : Fin M) (ω : Ω) : ℝ := (hWc m).itoIntegral (fun u _ ↦ g₂ m (u : ℝ)) t ω
  have hint_prod (m₁ m₂ : Fin M) : Integrable (fun ω ↦ I₁ m₁ ω * I₂ m₂ ω) P :=
    ((hWc m₁).memLp_itoIntegral (hW_cont m₁) (hbi₁ m₁) s).integrable_mul
      ((hWc m₂).memLp_itoIntegral (hW_cont m₂) (hbi₂ m₂) t)
  have hae_prod :
      (fun ω ↦ ouStochPart B S ℱ W P hWc s ω i * ouStochPart B S ℱ W P hWc t ω j) =ᵐ[P]
        fun ω ↦ ∑ m₁ : Fin M, ∑ m₂ : Fin M, I₁ m₁ ω * I₂ m₂ ω := by
    filter_upwards [ouStochPart_ae_eq_convolution hWc hW_cont s i,
      ouStochPart_ae_eq_convolution hWc hW_cont t j] with ω hs ht
    have hs' : ouStochPart B S ℱ W P hWc s ω i = ∑ m₁ : Fin M, I₁ m₁ ω := hs
    have ht' : ouStochPart B S ℱ W P hWc t ω j = ∑ m₂ : Fin M, I₂ m₂ ω := ht
    rw [hs', ht', Finset.sum_mul_sum]
  simp only [Pi.mul_apply]
  rw [integral_congr_ae hae_prod, integral_fintype_sum_double _ hint_prod]
  have hcross {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂) : ∫ ω, I₁ m₁ ω * I₂ m₂ ω ∂P = 0 := by
    let R : ℝ≥0 := max s t
    have hclip1 := ((hWc m₁).itoIntegral_indicator_Iic_indist (hW_cont m₁) (hbi₁ m₁) s).ae_eq_eval R
    have hclip2 := ((hWc m₂).itoIntegral_indicator_Iic_indist (hW_cont m₂) (hbi₂ m₂) t).ae_eq_eval R
    have hae_clip : (fun ω ↦ I₁ m₁ ω * I₂ m₂ ω) =ᵐ[P]
        fun ω ↦
          (hWc m₁).itoIntegral (fun u _ ↦ if u ≤ s then g₁ m₁ (u : ℝ) else 0) R ω *
            (hWc m₂).itoIntegral (fun u _ ↦ if u ≤ t then g₂ m₂ (u : ℝ) else 0) R ω := by
      filter_upwards [hclip1, hclip2] with ω h1 h2
      have h1' : (hWc m₁).itoIntegral (fun u _ ↦ if u ≤ s then g₁ m₁ (u : ℝ) else 0) R ω =
          (hWc m₁).itoIntegral (fun u _ ↦ g₁ m₁ (u : ℝ)) (min R s) ω := h1
      have h2' : (hWc m₂).itoIntegral (fun u _ ↦ if u ≤ t then g₂ m₂ (u : ℝ) else 0) R ω =
          (hWc m₂).itoIntegral (fun u _ ↦ g₂ m₂ (u : ℝ)) (min R t) ω := h2
      rw [h1', h2', min_eq_right (le_max_left s t), min_eq_right (le_max_right s t)]
    rw [integral_congr_ae hae_clip]
    exact hW.integral_itoIntegral_mul_of_ne hne (hW_cont m₁) (hW_cont m₂)
      ((hbi₁ m₁).ite_le_const s) ((hbi₂ m₂).ite_le_const t) R
  have hsum_diag :
      (∑ m₁ : Fin M, ∑ m₂ : Fin M, ∫ ω, I₁ m₁ ω * I₂ m₂ ω ∂P) =
        ∑ m : Fin M, ∫ u in (0 : ℝ)..min (s : ℝ) (t : ℝ), g₁ m u * g₂ m u := by
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_eq_single m₁ (fun m₂ _ hne ↦ hcross hne.symm)
      (fun h ↦ absurd (Finset.mem_univ m₁) h)]
    exact integral_itoIntegral_det_eval_mul (hWc m₁) (hW_cont m₁) (hg₁_cont m₁) (hg₂_cont m₁) s t
  have hgg_int (m : Fin M) :
      IntervalIntegrable (fun u : ℝ ↦ g₁ m u * g₂ m u) volume 0 (min (s : ℝ) (t : ℝ)) :=
    ((hg₁_cont m).mul (hg₂_cont m)).intervalIntegrable 0 (min (s : ℝ) (t : ℝ))
  rw [hsum_diag, ← intervalIntegral.integral_finsetSum fun m _ ↦ hgg_int m,
    Matrix.smul_apply, smul_eq_mul,
    matrix_entry_intervalIntegral
      ((continuous_ouGreen_diffusion_mul_transpose B S (s : ℝ) (t : ℝ)).intervalIntegrable
        0 (min (s : ℝ) (t : ℝ))) i j,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hmat : (ouGreen B ((s : ℝ) - u) * S) * (ouGreen B ((t : ℝ) - u) * S)ᵀ =
      (2 : ℝ) • (ouGreen B ((s : ℝ) - u) * ouDiffusion S * (ouGreen B ((t : ℝ) - u))ᵀ) := by
    rw [ouDiffusion_def, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    norm_num
    simp only [Matrix.mul_assoc]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    g₁, g₂] using congrFun (congrFun hmat i) j

/-- Full autocovariance formula for the Ornstein–Uhlenbeck process with centered Gaussian initial
condition `X₀ ~ N(0, S₀)` independent of the driving Brownian motion `W`. -/
theorem ouAutocov_formula (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (hS₀ : S₀.PosSemidef) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 S₀) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) (s t : ℝ≥0) (i j : Fin N) :
    cov[fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ s ω i,
        fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ t ω j; P] =
      (ouGreen B (s : ℝ) * S₀ * (ouGreen B (t : ℝ))ᵀ +
        (2 : ℝ) • ∫ u in (0 : ℝ)..min (s : ℝ) (t : ℝ),
          ouGreen B ((s : ℝ) - u) * ouDiffusion S * (ouGreen B ((t : ℝ) - u))ᵀ) i j := by
  have := hW.isProbabilityMeasure
  let hWc := fun m : Fin M ↦ hW.coord_isFilteredPreBrownianReal m
  let Y := ouDetPart B X₀
  let Z := ouStochPart B S ℱ W P hWc
  have hYs_lp := memLp_ouDetPart_eval B hX₀_law s i
  have hYt_lp := memLp_ouDetPart_eval B hX₀_law t j
  have hZs_lp := memLp_ouStochPart_eval B S hWc hW_cont s i
  have hZt_lp := memLp_ouStochPart_eval B S hWc hW_cont t j
  have hX₀_meas : AEMeasurable X₀ P :=
    (WithLp.linearEquiv 2 ℝ
      (Fin N → ℝ)).toContinuousLinearEquiv.continuous.measurable.comp_aemeasurable
      hX₀_law.aemeasurable
  have hind_proc := indepFun_ouDetPart_ouStochPart B S hW hW_cont hX₀_meas hind
  have hind_YZ : IndepFun (fun ω ↦ Y s ω i) (fun ω ↦ Z t ω j) P :=
    hind_proc.comp ((measurable_pi_apply i).comp (measurable_pi_apply s))
      ((measurable_pi_apply j).comp (measurable_pi_apply t))
  have hind_ZY : IndepFun (fun ω ↦ Z s ω i) (fun ω ↦ Y t ω j) P :=
    hind_proc.symm.comp ((measurable_pi_apply i).comp (measurable_pi_apply s))
      ((measurable_pi_apply j).comp (measurable_pi_apply t))
  have hsplit :
      cov[fun ω ↦ Y s ω i + Z s ω i, fun ω ↦ Y t ω j + Z t ω j; P] =
        cov[fun ω ↦ Y s ω i, fun ω ↦ Y t ω j; P] +
          cov[fun ω ↦ Z s ω i, fun ω ↦ Z t ω j; P] := by
    have hL : (fun ω ↦ Y s ω i + Z s ω i) = (fun ω ↦ Y s ω i) + fun ω ↦ Z s ω i := rfl
    have hR : (fun ω ↦ Y t ω j + Z t ω j) = (fun ω ↦ Y t ω j) + fun ω ↦ Z t ω j := rfl
    rw [hL, hR, covariance_add_left hYs_lp hZs_lp (hYt_lp.add hZt_lp),
      covariance_add_right hYs_lp hYt_lp hZt_lp,
      covariance_add_right hZs_lp hYt_lp hZt_lp,
      hind_YZ.covariance_eq_zero hYs_lp hZt_lp,
      hind_ZY.covariance_eq_zero hZs_lp hYt_lp, add_zero, zero_add]
  have hdet_cov :
      cov[fun ω ↦ Y s ω i, fun ω ↦ Y t ω j; P] =
        (ouGreen B (s : ℝ) * S₀ * (ouGreen B (t : ℝ))ᵀ) i j := by
    have hdet_mean (u : ℝ≥0) (k : Fin N) : ∫ ω, Y u ω k ∂P = 0 := by
      have heq : (fun ω ↦ Y u ω k) = fun ω ↦ ∑ l : Fin N, ouGreen B (u : ℝ) k l * X₀ ω l := by
        ext ω; simp [Y, ouDetPart_apply, Matrix.mulVec, dotProduct]
      rw [heq, integral_finset_sum_apply Finset.univ fun l _ ↦
        ((memLp_init_coord_of_hasLaw hX₀_law l).integrable one_le_two).const_mul _]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [integral_const_mul, integral_init_coord_eq_zero hX₀_law l, mul_zero]
    rw [covariance_eq_sub hYs_lp hYt_lp, hdet_mean s i, hdet_mean t j, mul_zero, sub_zero]
    simp only [Pi.mul_apply]
    have hprod_eq (ω : Ω) :
        Y s ω i * Y t ω j =
          ∑ k : Fin N, ∑ l : Fin N,
            (ouGreen B (s : ℝ) i k * ouGreen B (t : ℝ) j l) * (X₀ ω k * X₀ ω l) := by
      have h1 : Y s ω i = ∑ k : Fin N, ouGreen B (s : ℝ) i k * X₀ ω k := by
        simp [Y, ouDetPart_apply, Matrix.mulVec, dotProduct]
      have h2 : Y t ω j = ∑ l : Fin N, ouGreen B (t : ℝ) j l * X₀ ω l := by
        simp [Y, ouDetPart_apply, Matrix.mulVec, dotProduct]
      rw [h1, h2, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [show (fun ω ↦ Y s ω i * Y t ω j) =
        fun ω ↦ ∑ k : Fin N, ∑ l : Fin N,
          (ouGreen B (s : ℝ) i k * ouGreen B (t : ℝ) j l) * (X₀ ω k * X₀ ω l) from
      funext hprod_eq]
    have hint_kl (k l : Fin N) :
        Integrable (fun ω ↦ (ouGreen B (s : ℝ) i k * ouGreen B (t : ℝ) j l) *
          (X₀ ω k * X₀ ω l)) P :=
      ((memLp_init_coord_of_hasLaw hX₀_law k).integrable_mul
        (memLp_init_coord_of_hasLaw hX₀_law l)).const_mul _
    rw [integral_fintype_sum_double _ hint_kl]
    have hsum_eq :
        (∑ k : Fin N, ∑ l : Fin N, ∫ ω,
            (ouGreen B (s : ℝ) i k * ouGreen B (t : ℝ) j l) * (X₀ ω k * X₀ ω l) ∂P) =
          ∑ k : Fin N, ∑ l : Fin N,
            ouGreen B (s : ℝ) i k * S₀ k l * ouGreen B (t : ℝ) j l := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul]
      have hmom : ∫ ω, X₀ ω k * X₀ ω l ∂P = S₀ k l := by
        have hc := covariance_init_coord hS₀ hX₀_law k l
        rw [covariance_eq_sub (memLp_init_coord_of_hasLaw hX₀_law k)
          (memLp_init_coord_of_hasLaw hX₀_law l),
          integral_init_coord_eq_zero hX₀_law k,
          integral_init_coord_eq_zero hX₀_law l, mul_zero, sub_zero] at hc
        simpa only [Pi.mul_apply] using hc
      rw [hmom]; ring
    rw [hsum_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [ouExplicitProcess_apply]
  rw [hsplit, hdet_cov, ouStochPart_covariance_eq B S hW hW_cont s t i j, Matrix.add_apply]

/-- Equality of raw second moments and autocovariances for the centered Ornstein–Uhlenbeck
process. -/
theorem ouSecondMoment_eq_ouAutocov (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 S₀) P)
    (s t : ℝ≥0) (i j : Fin N) :
    ∫ ω, ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀ s ω i *
        ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ t ω j ∂P =
      cov[fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
            X₀ s ω i,
          fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
            X₀ t ω j; P] := by
  have := hW.isProbabilityMeasure
  rw [covariance_eq_sub (memLp_ouExplicitProcess_eval B S hW hW_cont hX₀_law s i)
      (memLp_ouExplicitProcess_eval B S hW hW_cont hX₀_law t j),
    ouMean_eq_zero B S hW hW_cont hX₀_law s i,
    ouMean_eq_zero B S hW hW_cont hX₀_law t j, mul_zero, sub_zero]
  simp only [Pi.mul_apply]

end Theorem34

/-! ### 2. Weak and Strict Stationarity of the Ornstein–Uhlenbeck Process (Theorem 3.5) -/

section Theorem35

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
  {B : Matrix (Fin N) (Fin N) ℝ} {S : Matrix (Fin N) (Fin M) ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X₀ : Ω → Fin N → ℝ}

/-- Lag-only autocovariance formula `Cov(X_i(t + h), X_j(t)) = (G(h) S)_{i, j}` for the
stationary Ornstein–Uhlenbeck process. -/
theorem ouAutocov_add_right (hB : (-B).IsHurwitzStable) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) (t h : ℝ≥0) (i j : Fin N) :
    cov[fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ (t + h) ω i,
        fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ t ω j; P] =
      (ouGreen B (h : ℝ) * ouStationaryCov B S) i j := by
  have hX₀_law' :
      HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 (ouStationaryCov B S)) P := by
    rwa [← ouStationaryLaw_def]
  rw [ouAutocov_formula B S (posSemidef_ouStationaryCov B S) hW hW_cont hX₀_law' hind (t + h) t i j]
  have hmin : min ((t + h : ℝ≥0) : ℝ) (t : ℝ) = (t : ℝ) := by
    rw [NNReal.coe_add, min_eq_right (le_add_of_nonneg_right h.coe_nonneg)]
  rw [hmin]
  have hfirst :
      ouGreen B ((t + h : ℝ≥0) : ℝ) * ouStationaryCov B S * (ouGreen B (t : ℝ))ᵀ =
        ouGreen B (h : ℝ) * (ouGreen B (t : ℝ) * ouStationaryCov B S * (ouGreen B (t : ℝ))ᵀ) := by
    rw [NNReal.coe_add, add_comm, ouGreen_add]
    simp only [Matrix.mul_assoc]
  have hsecond :
      (2 : ℝ) • ∫ u in (0 : ℝ)..(t : ℝ),
          ouGreen B (((t + h : ℝ≥0) : ℝ) - u) * ouDiffusion S * (ouGreen B ((t : ℝ) - u))ᵀ =
        ouGreen B (h : ℝ) * Matrix.continuousControllabilityGramian (-B) S (t : ℝ) := by
    rw [← two_smul_integral_ouGreen_eq_gramian B S (t : ℝ), Matrix.mul_smul]
    congr 1
    let L : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
      { toFun := fun A ↦ ouGreen B (h : ℝ) * A
        map_add' := fun A₁ A₂ ↦ Matrix.mul_add _ _ _
        map_smul' := fun c A ↦ Matrix.mul_smul _ _ _ }
    let Lc : Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ := L.toContinuousLinearMap
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ ouGreen B ((t : ℝ) - u) * ouDiffusion S * (ouGreen B ((t : ℝ) - u))ᵀ)
        volume (0 : ℝ) (t : ℝ) :=
      (continuous_ouGreen_diffusion_mul_transpose B S (t : ℝ) (t : ℝ)).intervalIntegrable 0 (t : ℝ)
    change ∫ u in (0 : ℝ)..(t : ℝ), _ = Lc _
    rw [← Lc.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    change ouGreen B (((t + h : ℝ≥0) : ℝ) - u) * ouDiffusion S * (ouGreen B ((t : ℝ) - u))ᵀ =
      ouGreen B (h : ℝ) * (ouGreen B ((t : ℝ) - u) * ouDiffusion S * (ouGreen B ((t : ℝ) - u))ᵀ)
    have harg : ((t + h : ℝ≥0) : ℝ) - u = (h : ℝ) + ((t : ℝ) - u) := by
      rw [NNReal.coe_add]; ring
    rw [harg, ouGreen_add]
    simp only [Matrix.mul_assoc]
  rw [hfirst, hsecond, ← Matrix.mul_add, ouGreen_mul_ouStationaryCov_add_gramian hB S (t : ℝ)]

/-- Lag-only autocovariance formula `Cov(X_i(t), X_j(t + h)) = (S G(h)ᵀ)_{i, j}` for the
stationary Ornstein–Uhlenbeck process. -/
theorem ouAutocov_add_left (hB : (-B).IsHurwitzStable) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) (t h : ℝ≥0) (i j : Fin N) :
    cov[fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ t ω i,
        fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ (t + h) ω j; P] =
      (ouStationaryCov B S * (ouGreen B (h : ℝ))ᵀ) i j := by
  rw [covariance_comm, ouAutocov_add_right hB hW hW_cont hX₀_law hind t h j i]
  have htr : (ouGreen B (h : ℝ) * ouStationaryCov B S)ᵀ =
      ouStationaryCov B S * (ouGreen B (h : ℝ))ᵀ := by
    rw [Matrix.transpose_mul, (isSymm_ouStationaryCov B S).eq]
  simpa only [Matrix.transpose_apply] using congrFun (congrFun htr i) j

/-- Constant equal-time covariance matrix `Cov(X_i(t), X_j(t)) = S_{i, j}` for the stationary
Ornstein–Uhlenbeck process. -/
theorem ouAutocov_self_eq (hB : (-B).IsHurwitzStable) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) (t : ℝ≥0) (i j : Fin N) :
    cov[fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ t ω i,
        fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ t ω j; P] =
      ouStationaryCov B S i j := by
  simpa only [add_zero, NNReal.coe_zero, ouGreen_zero, Matrix.one_mul] using
    ouAutocov_add_right hB hW hW_cont hX₀_law hind t 0 i j

/-- Constant equal-time second moment `E[X_i(t) X_j(t)] = S_{i, j}` for the stationary
Ornstein–Uhlenbeck process. -/
theorem ouSecondMoment_self_eq (hB : (-B).IsHurwitzStable) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) (t : ℝ≥0) (i j : Fin N) :
    ∫ ω, ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀ t ω i *
        ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ t ω j ∂P =
      ouStationaryCov B S i j := by
  have hX₀_law' :
      HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 (ouStationaryCov B S)) P := by
    rwa [← ouStationaryLaw_def]
  rw [ouSecondMoment_eq_ouAutocov B S hW hW_cont hX₀_law' t t i j,
    ouAutocov_self_eq hB hW hW_cont hX₀_law hind t i j]

/-- Weak stationarity (shift-invariance of the autocovariance function) for the stationary
Ornstein–Uhlenbeck process. -/
theorem ouAutocov_shift_invariant (hB : (-B).IsHurwitzStable)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) (s t h : ℝ≥0) (i j : Fin N) :
    cov[fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ (s + h) ω i,
        fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ (t + h) ω j; P] =
      cov[fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
            X₀ s ω i,
          fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
            X₀ t ω j; P] := by
  rcases le_total s t with hst | hts
  · have ht : t = s + (t - s) := (add_tsub_cancel_of_le hst).symm
    have hth : t + h = (s + h) + (t - s) := by
      conv_lhs => rw [ht]
      exact add_right_comm s (t - s) h
    conv_lhs => rw [hth]
    conv_rhs => rw [ht]
    rw [ouAutocov_add_left hB hW hW_cont hX₀_law hind (s + h) (t - s) i j,
      ouAutocov_add_left hB hW hW_cont hX₀_law hind s (t - s) i j]
  · have hs : s = t + (s - t) := (add_tsub_cancel_of_le hts).symm
    have hsh : s + h = (t + h) + (s - t) := by
      conv_lhs => rw [hs]
      exact add_right_comm t (s - t) h
    conv_lhs => rw [hsh]
    conv_rhs => rw [hs]
    rw [ouAutocov_add_right hB hW hW_cont hX₀_law hind (t + h) (s - t) i j,
      ouAutocov_add_right hB hW hW_cont hX₀_law hind t (s - t) i j]

/-- Asymptotic autocovariance decay `Cov(X_i(s), X_j(t + h)) → 0` as `h → ∞` for the stationary
Ornstein–Uhlenbeck process. -/
theorem ouAutocov_tendsto_zero (hB : (-B).IsHurwitzStable) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) (s t : ℝ≥0) (i j : Fin N) :
    Tendsto
      (fun h : ℝ≥0 ↦
        cov[fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
              X₀ s ω i,
            fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
              X₀ (t + h) ω j; P])
      atTop (𝓝 0) := by
  have hev : ∀ᶠ h : ℝ≥0 in atTop,
      cov[fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
            X₀ s ω i,
          fun ω ↦ ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
            X₀ (t + h) ω j; P] =
        (ouStationaryCov B S * (ouGreen B ((t : ℝ) + (h : ℝ) - (s : ℝ)))ᵀ) i j := by
    filter_upwards [eventually_ge_atTop s] with h hs
    have hle : s ≤ t + h := le_add_left hs
    have hsplit : t + h = s + (t + h - s) := (add_tsub_cancel_of_le hle).symm
    have hcoe : ((t + h - s : ℝ≥0) : ℝ) = (t : ℝ) + (h : ℝ) - (s : ℝ) := by
      rw [NNReal.coe_sub hle, NNReal.coe_add]
    conv_lhs => rw [hsplit]
    rw [ouAutocov_add_left hB hW hW_cont hX₀_law hind s (t + h - s) i j, hcoe]
  have harg : Tendsto (fun h : ℝ≥0 ↦ (t : ℝ) + (h : ℝ) - (s : ℝ)) atTop atTop := by
    have hcoe : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_left atTop (t : ℝ) hcoe).atTop_add tendsto_const_nhds
  have hgreen : Tendsto (fun r : ℝ ↦ ouGreen B r) atTop (𝓝 0) := by
    have heq : ouGreen B = fun r : ℝ ↦ NormedSpace.exp (r • (-B)) := by
      ext r k l; rw [ouGreen_def, neg_smul, smul_neg]
    rw [heq]
    exact hB.tendsto_exp_smul_atTop_zero
  let L : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ (ouStationaryCov B S * Aᵀ) i j
      map_add' := fun A₁ A₂ ↦ by simp [Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun c A ↦ by simp [Matrix.transpose_smul] }
  have hlim : Tendsto
      (fun h : ℝ≥0 ↦ (ouStationaryCov B S * (ouGreen B ((t : ℝ) + (h : ℝ) - (s : ℝ)))ᵀ) i j)
      atTop (𝓝 0) := by
    have hL0 : L 0 = 0 := map_zero L
    rw [← hL0]
    exact ((L.continuous_of_finiteDimensional.tendsto 0).comp hgreen).comp harg
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- Constant marginal Gaussian distribution `X(t) ~ N(0, ouStationaryCov B Σ)` at every time `t`
for the stationary Ornstein–Uhlenbeck process. -/
theorem hasLaw_ouExplicitProcess_eval (hB : (-B).IsHurwitzStable)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) (t : ℝ≥0) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2
        (ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀ t ω))
      (ouStationaryLaw B S) P := by
  have := hW.isProbabilityMeasure
  let X := ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀
  have hX_gauss := isGaussianProcess_ouStationary hW hW_cont hX₀_law hind
  have hX₀_law' :
      HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 (ouStationaryCov B S)) P := by
    rwa [← ouStationaryLaw_def]
  let toE : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hY_gauss : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (X t ω)) P :=
    (hX_gauss.hasGaussianLaw_eval t).map_fun toE
  refine ⟨hY_gauss.aemeasurable, ?_⟩
  have : IsProbabilityMeasure (P.map (fun ω ↦ WithLp.toLp 2 (X t ω))) :=
    (Measure.isProbabilityMeasure_map_iff hY_gauss.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [hY_gauss.charFun_map_eq ξ, ouStationaryLaw_def,
    ProbabilityTheory.charFun_multivariateGaussian (posSemidef_ouStationaryCov B S) ξ]
  have hinner (ω : Ω) :
      inner ℝ ξ (WithLp.toLp 2 (X t ω)) = ∑ i : Fin N, ξ.ofLp i * X t ω i := by
    simp [PiLp.inner_apply, mul_comm]
  have hcoord_lp (i : Fin N) : MemLp (fun ω ↦ X t ω i) 2 P :=
    memLp_ouExplicitProcess_eval B S hW hW_cont hX₀_law' t i
  have hlin_lp : MemLp (fun ω ↦ inner ℝ ξ (WithLp.toLp 2 (X t ω))) 2 P := by
    simp_rw [hinner]
    exact memLp_finset_sum_apply Finset.univ fun i _ ↦ (hcoord_lp i).const_mul _
  have hmean0 : ∫ ω, inner ℝ ξ (WithLp.toLp 2 (X t ω)) ∂P = 0 := by
    simp_rw [hinner]
    rw [integral_finset_sum_apply Finset.univ fun i _ ↦
      ((hcoord_lp i).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, ouMean_eq_zero B S hW hW_cont hX₀_law' t i, mul_zero]
  have hvar : Var[fun ω ↦ inner ℝ ξ (WithLp.toLp 2 (X t ω)); P] =
      ξ.ofLp ⬝ᵥ ouStationaryCov B S *ᵥ ξ.ofLp := by
    rw [variance_eq_integral hlin_lp.aemeasurable, hmean0]
    simp only [sub_zero, sq, hinner]
    have hexp (ω : Ω) :
        (∑ i : Fin N, ξ.ofLp i * X t ω i) * (∑ j : Fin N, ξ.ofLp j * X t ω j) =
          ∑ i : Fin N, ∑ j : Fin N, (ξ.ofLp i * ξ.ofLp j) * (X t ω i * X t ω j) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [integral_fintype_sum_double
      (fun i j ω ↦ (ξ.ofLp i * ξ.ofLp j) * (X t ω i * X t ω j)) fun i j ↦ by
        simpa only [Pi.mul_apply] using ((hcoord_lp i).integrable_mul (hcoord_lp j)).const_mul _]
    have hsum :
        (∑ i : Fin N, ∑ j : Fin N, ∫ ω, (ξ.ofLp i * ξ.ofLp j) * (X t ω i * X t ω j) ∂P) =
          ∑ i : Fin N, ∑ j : Fin N, ξ.ofLp i * (ouStationaryCov B S i j * ξ.ofLp j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, ouSecondMoment_self_eq hB hW hW_cont hX₀_law hind t i j]; ring
    rw [hsum]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hmean0, hvar]
  simp

/-- Strict stationarity (shift-invariance of all finite-dimensional distributions) for the
stationary Ornstein–Uhlenbeck process. -/
theorem ouExplicitProcess_strictlyStationary (hB : (-B).IsHurwitzStable)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) (h : ℝ≥0) (I : Finset ℝ≥0) :
    P.map (fun ω (t : I) ↦
        ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ (t.1 + h) ω) =
      P.map (fun ω (t : I) ↦
        ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
          X₀ t.1 ω) := by
  classical
  have := hW.isProbabilityMeasure
  let X := ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀
  have hX_gauss := isGaussianProcess_ouStationary hW hW_cont hX₀_law hind
  have hX₀_law' :
      HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 (ouStationaryCov B S)) P := by
    rwa [← ouStationaryLaw_def]
  let Y₁ : Ω → (I → Fin N → ℝ) := fun ω t ↦ X (t.1 + h) ω
  let Y₂ : Ω → (I → Fin N → ℝ) := fun ω t ↦ X t.1 ω
  have hY₁ : HasGaussianLaw Y₁ P := by
    let J : Finset ℝ≥0 := I.image (· + h)
    let Lshift : (J → Fin N → ℝ) →L[ℝ] (I → Fin N → ℝ) :=
      { toFun := fun f t ↦ f ⟨t.1 + h, Finset.mem_image_of_mem (· + h) t.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun _ ↦ continuous_apply _ }
    exact (hX_gauss.hasGaussianLaw J).map_fun Lshift
  have hY₂ : HasGaussianLaw Y₂ P := hX_gauss.hasGaussianLaw I
  have : IsProbabilityMeasure (P.map Y₁) :=
    (Measure.isProbabilityMeasure_map_iff hY₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y₂) :=
    (Measure.isProbabilityMeasure_map_iff hY₂.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [hY₁.charFunDual_map_eq L, hY₂.charFunDual_map_eq L]
  let c : I → Fin N → ℝ := fun t i ↦ L (Pi.single t (Pi.single i 1))
  have hL_expand (y : I → Fin N → ℝ) : L y = ∑ t : I, ∑ i : Fin N, c t i * y t i := by
    have hy : y = ∑ t : I, ∑ i : Fin N, y t i • Pi.single t (Pi.single i (1 : ℝ)) := by
      ext s k
      rw [Finset.sum_apply, Finset.sum_apply,
        Finset.sum_eq_single s
          (fun t _ ht ↦ by rw [Finset.sum_apply]; simp [Pi.single_eq_of_ne ht.symm])
          (fun hm ↦ absurd (Finset.mem_univ s) hm),
        Finset.sum_apply]
      simp [Pi.single_apply]
    conv_lhs => rw [hy]
    simp [map_sum, map_smul, c, mul_comm]
  have hcoord_lp (u : ℝ≥0) (i : Fin N) : MemLp (fun ω ↦ X u ω i) 2 P :=
    memLp_ouExplicitProcess_eval B S hW hW_cont hX₀_law' u i
  have hmean_comb (τ : I → ℝ≥0) :
      ∫ ω, (∑ t : I, ∑ i : Fin N, c t i * X (τ t) ω i) ∂P = 0 := by
    rw [integral_fintype_sum_double _ fun t i ↦
      ((hcoord_lp (τ t) i).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, ouMean_eq_zero B S hW hW_cont hX₀_law' (τ t) i, mul_zero]
  have hvar_comb (τ : I → ℝ≥0) :
      Var[fun ω ↦ ∑ t : I, ∑ i : Fin N, c t i * X (τ t) ω i; P] =
        ∑ s : I, ∑ i : Fin N, ∑ t : I, ∑ j : Fin N,
          c s i * c t j * cov[fun ω ↦ X (τ s) ω i, fun ω ↦ X (τ t) ω j; P] := by
    let Zlin : Ω → ℝ := fun ω ↦ ∑ t : I, ∑ i : Fin N, c t i * X (τ t) ω i
    have hZlin_lp : MemLp Zlin 2 P :=
      memLp_finset_sum_apply Finset.univ fun t _ ↦
        memLp_finset_sum_apply Finset.univ fun i _ ↦ (hcoord_lp (τ t) i).const_mul _
    rw [variance_eq_integral hZlin_lp.aemeasurable, hmean_comb τ]
    simp only [sub_zero, sq]
    have hexp (ω : Ω) :
        Zlin ω * Zlin ω =
          ∑ s : I, ∑ i : Fin N, ∑ t : I, ∑ j : Fin N,
            c s i * c t j * (X (τ s) ω i * X (τ t) ω j) := by
      simp only [Zlin, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    have hint_term (s : I) (i : Fin N) (t : I) (j : Fin N) :
        Integrable (fun ω ↦ c s i * c t j * (X (τ s) ω i * X (τ t) ω j)) P :=
      ((hcoord_lp (τ s) i).integrable_mul (hcoord_lp (τ t) j)).const_mul _
    rw [integral_fintype_sum_double _ fun s i ↦ integrable_fintype_sum_double _ (hint_term s i)]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_fintype_sum_double _ (hint_term s i)]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, ouSecondMoment_eq_ouAutocov B S hW hW_cont hX₀_law' (τ s) (τ t) i j]
  have hcomp1 : L ∘ Y₁ = fun ω ↦ ∑ t : I, ∑ i : Fin N, c t i * X (t.1 + h) ω i :=
    funext fun ω ↦ hL_expand (Y₁ ω)
  have hcomp2 : L ∘ Y₂ = fun ω ↦ ∑ t : I, ∑ i : Fin N, c t i * X t.1 ω i :=
    funext fun ω ↦ hL_expand (Y₂ ω)
  rw [hcomp1, hcomp2, hmean_comb (fun t : I ↦ t.1 + h), hmean_comb (fun t : I ↦ t.1),
    hvar_comb (fun t : I ↦ t.1 + h), hvar_comb (fun t : I ↦ t.1)]
  refine congrArg
    (fun x : ℝ ↦ Complex.exp (Complex.ofReal 0 * Complex.I - Complex.ofReal x / 2)) ?_
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ouAutocov_shift_invariant hB hW hW_cont hX₀_law hind s.1 t.1 h i j]

end Theorem35

/-! ### 3. Instantiation of OU Ergodicity and Birkhoff SLLN on `ouExplicitProcess` (Theorem 3.6) -/

section Theorem36

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X₀ : Ω → Fin N → ℝ}

/-- Borel measurability of `ouExplicitProcess` at every time `t` when `X₀` is `ℱ 0`-strongly
measurable. -/
theorem measurable_ouExplicitProcess_eval (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_meas : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i)) (t : ℝ≥0) :
    Measurable
      (ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀ t) := by
  have := hW.isProbabilityMeasure
  let hWc := fun m : Fin M ↦ hW.coord_isFilteredPreBrownianReal m
  have hbi_neg (j : Fin N) (m : Fin M) :
      BrownianIntegrable ℱ P (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) :=
    brownianIntegrable_of_continuous_det (continuous_ouGreen_comp B S continuous_neg j m)
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hdet : Measurable (fun ω ↦ ouDetPart B X₀ t ω i) := by
    have heq : (fun ω ↦ ouDetPart B X₀ t ω i) =
        fun ω ↦ ∑ j : Fin N, ouGreen B (t : ℝ) i j * X₀ ω j := by
      ext ω; simp [ouDetPart_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact measurable_finset_sum_apply Finset.univ fun j _ ↦
      measurable_const.mul ((hX₀_meas j).mono (ℱ.le 0)).measurable
  have hstoch : Measurable (fun ω ↦ ouStochPart B S ℱ W P hWc t ω i) := by
    have heq : (fun ω ↦ ouStochPart B S ℱ W P hWc t ω i) =
        fun ω ↦ ∑ j : Fin N, ouGreen B (t : ℝ) i j *
          ∑ m : Fin M, (hWc m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω :=
      funext fun ω ↦ ouStochPart_apply B S ℱ W P hWc t ω i
    rw [heq]
    refine measurable_finset_sum_apply Finset.univ fun j _ ↦ measurable_const.mul
      (measurable_finset_sum_apply Finset.univ fun m _ ↦ ?_)
    exact ((((hWc m).isStronglyPredictable_itoIntegral (hW_cont m)
      (hbi_neg j m)).stronglyAdapted t).mono (ℱ.le t)).measurable
  have heq : (fun ω ↦ ouExplicitProcess B S ℱ W P hWc X₀ t ω i) =
      fun ω ↦ ouDetPart B X₀ t ω i + ouStochPart B S ℱ W P hWc t ω i :=
    funext fun ω ↦ ouExplicitProcess_apply B S ℱ W P hWc X₀ t ω i
  rw [heq]
  exact hdet.add hstoch

/-- Almost-sure sample-path continuity of `ouExplicitProcess` on `[0, ∞)` when `X₀` is
`ℱ 0`-strongly measurable and square-integrable. -/
theorem ae_continuous_ouExplicitProcess (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_meas : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    (hX₀_lp : ∀ i : Fin N, MemLp (fun ω ↦ X₀ ω i) 2 P) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦
      ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀ t ω) := by
  have := hW.isProbabilityMeasure
  have hsol := isSDESolution_ouExplicitProcess (B := B) (S := S)
    (fun m ↦ hW.coord_isFilteredPreBrownianReal m) hW_cont (fun i ↦ ⟨hX₀_meas i, hX₀_lp i⟩)
  filter_upwards [ae_all_iff.mpr fun i ↦ hsol.ae_continuous i] with ω hω
  exact continuous_pi hω

variable {B : Matrix (Fin N) (Fin N) ℝ} {S : Matrix (Fin N) (Fin M) ℝ}

/-- Birkhoff empirical second-moment strong law of large numbers instantiated directly on the
stationary Ornstein–Uhlenbeck process `ouExplicitProcess`. -/
theorem ouExplicitProcess_birkhoff_outer (hB : (-B).IsHurwitzStable)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_meas : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) :
    ∀ᵐ ω ∂P, ∀ i j : Fin N,
      Tendsto
        (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t,
          ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
            X₀ s.toNNReal ω i *
          ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
            X₀ s.toNNReal ω j)
        atTop (𝓝 (ouStationaryCov B S i j)) := by
  have hX₀_law' :
      HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 (ouStationaryCov B S)) P := by
    rwa [← ouStationaryLaw_def]
  have hbirk := ae_tendsto_inv_mul_integral_outer_of_ae_continuous_stationary_gaussian
    (measurable_ouExplicitProcess_eval B S hW hW_cont hX₀_meas)
    (ae_continuous_ouExplicitProcess B S hW hW_cont hX₀_meas
      (fun i ↦ memLp_init_coord_of_hasLaw hX₀_law' i))
    (isGaussianProcess_ouStationary hW hW_cont hX₀_law hind)
    (ouMean_eq_zero B S hW hW_cont hX₀_law')
    (ouAutocov_shift_invariant hB hW hW_cont hX₀_law hind)
    (ouAutocov_tendsto_zero hB hW hW_cont hX₀_law hind)
  filter_upwards [hbirk] with ω hω i j
  have hωij := hω i j
  rwa [ouSecondMoment_self_eq hB hW hW_cont hX₀_law hind 0 i j] at hωij

/-- Continuous path-space modification of the stationary Ornstein–Uhlenbeck process whose induced
canonical path law on `C(ℝ≥0, Fin N → ℝ)` is strongly mixing and ergodic under `ouPathShift`. -/
theorem exists_continuous_modification_ouExplicitProcess_ergodic (hB : (-B).IsHurwitzStable)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_meas : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) :
    ∃ (X' : ℝ≥0 → Ω → (Fin N → ℝ)) (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω)),
      (∀ t : ℝ≥0,
        ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀ t =ᵐ[P]
          X' t) ∧
      IsErgodicSemiflow (ouPathShift (N := N)) (P.map (ouPathMap X' hX'_cont)) ∧
      ∀ {A Bset : Set C(ℝ≥0, Fin N → ℝ)}, MeasurableSet A → MeasurableSet Bset →
        Tendsto
          (fun h : ℝ≥0 ↦
            (P.map (ouPathMap X' hX'_cont)) (A ∩ ouPathShift h ⁻¹' Bset))
          atTop
          (𝓝 ((P.map (ouPathMap X' hX'_cont)) A * (P.map (ouPathMap X' hX'_cont)) Bset)) := by
  classical
  let X := ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀
  have hX₀_law' :
      HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 (ouStationaryCov B S)) P := by
    rwa [← ouStationaryLaw_def]
  have hX_meas := measurable_ouExplicitProcess_eval B S hW hW_cont hX₀_meas
  have hX_gauss := isGaussianProcess_ouStationary hW hW_cont hX₀_law hind
  obtain ⟨E, hE_sub, hE_meas, hE_zero⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (ae_continuous_ouExplicitProcess B S hW hW_cont hX₀_meas
      (fun i ↦ memLp_init_coord_of_hasLaw hX₀_law' i)))
  let X' : ℝ≥0 → Ω → (Fin N → ℝ) := fun t ω ↦ if ω ∈ E then 0 else X t ω
  have hX'_meas : ∀ t : ℝ≥0, Measurable (X' t) := fun t ↦
    Measurable.ite hE_meas measurable_const (hX_meas t)
  have hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω) := fun ω ↦ by
    by_cases hω : ω ∈ E
    · simp only [X', hω, ↓reduceIte]; exact continuous_const
    · simp only [X', hω, ↓reduceIte]; by_contra hnc; exact hω (hE_sub hnc)
  have hXX' : ∀ t : ℝ≥0, X t =ᵐ[P] X' t := fun t ↦ by
    change ∀ᵐ ω ∂P, X t ω = X' t ω
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hE_zero
    by_contra hnotE
    exact hω (by simp [X', hnotE])
  have hcov_eq (s t : ℝ≥0) (i j : Fin N) :
      cov[fun ω ↦ X' s ω i, fun ω ↦ X' t ω j; P] =
        cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P] :=
    TauCeti.covariance_congr_ae ((hXX' s).symm.mono fun _ e ↦ congrFun e i)
      ((hXX' t).symm.mono fun _ e ↦ congrFun e j)
  have hX'_mean (t : ℝ≥0) (i : Fin N) : ∫ ω, X' t ω i ∂P = 0 := by
    rw [← ouMean_eq_zero B S hW hW_cont hX₀_law' t i]
    exact integral_congr_ae ((hXX' t).symm.mono fun _ h ↦ congrFun h i)
  have hX'_stat (s t h : ℝ≥0) (i j : Fin N) :
      cov[fun ω ↦ X' (s + h) ω i, fun ω ↦ X' (t + h) ω j; P] =
        cov[fun ω ↦ X' s ω i, fun ω ↦ X' t ω j; P] := by
    rw [hcov_eq, hcov_eq]
    exact ouAutocov_shift_invariant hB hW hW_cont hX₀_law hind s t h i j
  have hX'_decay (s t : ℝ≥0) (i j : Fin N) :
      Tendsto (fun h : ℝ≥0 ↦ cov[fun ω ↦ X' s ω i, fun ω ↦ X' (t + h) ω j; P]) atTop (𝓝 0) := by
    have hc : (fun h : ℝ≥0 ↦ cov[fun ω ↦ X' s ω i, fun ω ↦ X' (t + h) ω j; P]) =
        fun h : ℝ≥0 ↦ cov[fun ω ↦ X s ω i, fun ω ↦ X (t + h) ω j; P] :=
      funext fun h ↦ hcov_eq s (t + h) i j
    rw [hc]
    exact ouAutocov_tendsto_zero hB hW hW_cont hX₀_law hind s t i j
  refine ⟨X', hX'_cont, hXX',
    isErgodicSemiflow_ouPathShift_of_stationary_gaussian hX'_meas hX'_cont (hX_gauss.congr hXX')
      hX'_mean hX'_stat hX'_decay,
    fun hA hBset ↦ strongMixing_ouPathShift_of_stationary_gaussian hX'_meas hX'_cont
      (hX_gauss.congr hXX') hX'_mean hX'_stat hX'_decay hA hBset⟩

/-- Complete ergodicity theorem for the Ornstein–Uhlenbeck process under Hurwitz-stable `-B` and
invertible diffusion matrix `ouDiffusion Σ`: combines (1) existence and uniqueness of the
stationary Gaussian invariant law `ouStationaryLaw B Σ`, (2) the Foster–Lyapunov generator drift
condition on the complement of `Metric.ball 0 √(3 tr(P) tr(D))`, and (3) the almost-sure Birkhoff
empirical second-moment strong law of large numbers for `ouExplicitProcess`. -/
theorem ouProcess_ergodic_theorem [NeZero N] (hB : (-B).IsHurwitzStable)
    (hD : IsUnit (ouDiffusion S)) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX₀_meas : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i))
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (ouStationaryLaw B S) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) :
    (IsOUInvariantMeasure B S (ouStationaryLaw B S) ∧
      ∀ μ : Measure (EuclideanSpace ℝ (Fin N)),
        IsOUInvariantMeasure B S μ → μ = ouStationaryLaw B S) ∧
    (∃ P_lyap : Matrix (Fin N) (Fin N) ℝ,
      Bᵀ * P_lyap + P_lyap * B = 1 ∧ P_lyap.PosDef ∧
      let U : Set (EuclideanSpace ℝ (Fin N)) :=
        Metric.ball 0 (Real.sqrt (3 * P_lyap.trace * (ouDiffusion S).trace))
      U.Nonempty ∧ IsOpen U ∧ Bornology.IsBounded U ∧
      (∀ z, 0 ≤ fosterLyapunovFun P_lyap z) ∧
      ContDiff ℝ 2 (fosterLyapunovFun P_lyap) ∧
      -(P_lyap.trace * (ouDiffusion S).trace) < 0 ∧
      ∀ z ∉ U, ouGenerator B (ouDiffusion S) (fosterLyapunovFun P_lyap) z ≤
        -(P_lyap.trace * (ouDiffusion S).trace)) ∧
    (∀ᵐ ω ∂P, ∀ i j : Fin N,
      Tendsto
        (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t,
          ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
            X₀ s.toNNReal ω i *
          ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)
            X₀ s.toNNReal ω j)
        atTop (𝓝 (ouStationaryCov B S i j))) :=
  ⟨⟨isOUInvariantMeasure_ouStationaryLaw hB S,
      fun _ hμ ↦ eq_ouStationaryLaw_of_isOUInvariantMeasure hB S hμ⟩,
    fosterLyapunov_condition_ou hB S hD,
    ouExplicitProcess_birkhoff_outer hB hW hW_cont hX₀_meas hX₀_law hind⟩

end Theorem36

end Papers.arxiv_2409_12102

end
end
