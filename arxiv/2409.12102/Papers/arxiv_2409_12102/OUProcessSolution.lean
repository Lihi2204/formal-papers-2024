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

public import Papers.arxiv_2409_12102.OUItoWienerBridge

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ornstein–Uhlenbeck Process SDE Solution and Explicit Representation (Theorem 3.2)

This module formalizes Chapter 3, Section 3.1, Theorem 3.2 (`\label{thm: OU Process Explicit
Representation Theorem}`) of Vivek Kaushik, *Cyclicity Analysis of the Ornstein-Uhlenbeck Process*
(`arXiv:2409.12102v1`):

1. **OU SDE coefficients and regularity**: defines `ouDrift` and `ouVol` and establishes joint
   measurability, Lipschitz continuity (`hasSDELipschitz_ou` with constant `matFrobNorm B`), and
   linear growth (`hasSDELinearGrowth_ou` with constant `max (matFrobNorm B) (matFrobNorm Σ)`).
2. **Explicit OU decomposition**: defines `ouDetPart`, `ouStochPart`, and `ouExplicitProcess`
   corresponding to eq. (3.6) and the proof decomposition in eqs. (3.11)–(3.12), and proves the
   almost-sure convolution identity `ouStochPart_ae_eq_convolution`.
3. **Theorem 3.2 (`isSDESolution_ouExplicitProcess`, `ouSDE_solution_unique`,
   `ouSDE_exists_unique_representation`)**: proves that `ouExplicitProcess` is a strong $L^2$
   solution (`IsSDESolution`) of $dX_t = -B X_t\,dt + \Sigma\,dW_t$, is square-integrable on every
   compact time horizon, and is unique up to coordinatewise indistinguishability.

## Main declarations

- **OU SDE coefficients & regularity**: `ouDrift`, `ouDrift_def`, `ouDrift_apply`, `ouVol`,
  `ouVol_def`, `ouVol_apply`, `measurable_ouDrift`, `measurable_ouVol`, `hasSDELipschitz_ou`,
  `hasSDELinearGrowth_ou`.
- **Explicit OU representation**: `ouDetPart`, `ouDetPart_def`, `ouDetPart_apply`, `ouStochPart`,
  `ouStochPart_def`, `ouStochPart_apply`, `ouExplicitProcess`, `ouExplicitProcess_def`,
  `ouExplicitProcess_apply`, `ouStochPart_ae_eq_convolution`.
- **Theorem 3.2**: `isSDESolution_ouExplicitProcess`, `ouSDE_solution_unique`,
  `ouSDE_exists_unique_representation`.

## Source correspondence

Corresponds to `Chapter3/ch3-ouprocess.tex` (`arXiv:2409.12102v1`,
§3.1, eqs. (3.1), (3.6)–(3.10), and Theorem 3.2 `\label{thm: OU Process Explicit Representation
Theorem}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open MeasureTheory ProbabilityTheory Filter Matrix TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal Topology

/-! ### 1. OU SDE Coefficients and Lipschitz / Linear Growth Regularity -/

section OUCoefficients

/-- Linear drift coefficient `b(t, y) = -B *ᵥ y` of the $N$-dimensional Ornstein–Uhlenbeck SDE
$dX_t = -B X_t\,dt + \Sigma\,dW_t$. -/
def ouDrift {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ) :=
  fun _ y ↦ -(B *ᵥ y)

/-- Definitional unfolding of `ouDrift`. -/
theorem ouDrift_def {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    ouDrift B = fun _ y ↦ -(B *ᵥ y) := by rfl

/-- Evaluation of `ouDrift` at `(t, y)`. -/
@[simp, grind =]
theorem ouDrift_apply {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ≥0) (y : Fin N → ℝ) :
    ouDrift B t y = -(B *ᵥ y) := by rfl

/-- Constant volatility coefficient `σ(t, y) = Σ` of the Ornstein–Uhlenbeck SDE. -/
def ouVol {N M : ℕ} (S : Matrix (Fin N) (Fin M) ℝ) :
    ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ :=
  fun _ _ ↦ S

/-- Definitional unfolding of `ouVol`. -/
theorem ouVol_def {N M : ℕ} (S : Matrix (Fin N) (Fin M) ℝ) :
    ouVol S = fun _ _ ↦ S := by rfl

/-- Evaluation of `ouVol` at `(t, y)`. -/
@[simp, grind =]
theorem ouVol_apply {N M : ℕ} (S : Matrix (Fin N) (Fin M) ℝ) (t : ℝ≥0) (y : Fin N → ℝ) :
    ouVol S t y = S := by rfl

/-- Joint Borel measurability of `Function.uncurry (ouDrift B)`. -/
theorem measurable_ouDrift {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    Measurable (Function.uncurry (ouDrift B)) := by
  have hcont : Continuous (Function.uncurry (ouDrift B)) := by
    rw [continuous_pi_iff]
    intro i
    have heq : (fun p : ℝ≥0 × (Fin N → ℝ) ↦ Function.uncurry (ouDrift B) p i) =
        fun p ↦ -∑ j : Fin N, B i j * p.2 j := by
      ext ⟨t, y⟩
      simp [Function.uncurry_apply_pair, ouDrift_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    fun_prop
  exact hcont.measurable

/-- Joint Borel measurability of `Function.uncurry (ouVol S)`. -/
theorem measurable_ouVol {N M : ℕ} (S : Matrix (Fin N) (Fin M) ℝ) :
    Measurable (Function.uncurry (ouVol S)) :=
  measurable_const

/-- Cauchy–Schwarz bound `‖B *ᵥ y‖ ≤ ‖B‖_F * ‖y‖` for Euclidean vector and Frobenius norms. -/
private lemma vecEuclidNorm_mulVec_le {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) :
    vecEuclidNorm (B *ᵥ y) ≤ matFrobNorm B * vecEuclidNorm y := by
  have hrhs_nn : 0 ≤ matFrobNorm B * vecEuclidNorm y :=
    mul_nonneg (matFrobNorm_nonneg B) (vecEuclidNorm_nonneg y)
  rw [vecEuclidNorm_def]
  refine Real.sqrt_le_iff.mpr ⟨hrhs_nn, ?_⟩
  rw [mul_pow, sq_matFrobNorm, sq_vecEuclidNorm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [Matrix.mulVec, dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ B i j) y

/-- Negation invariance of `vecEuclidNorm`. -/
private lemma vecEuclidNorm_neg {N : ℕ} (y : Fin N → ℝ) :
    vecEuclidNorm (-y) = vecEuclidNorm y := by
  simp [vecEuclidNorm_def]

/-- The Ornstein–Uhlenbeck coefficients `(ouDrift B, ouVol Σ)` satisfy the joint Lipschitz
condition `HasSDELipschitz` with constant `matFrobNorm B`. -/
theorem hasSDELipschitz_ou {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) :
    HasSDELipschitz (ouDrift B) (ouVol S) (matFrobNorm B) := by
  refine hasSDELipschitz_iff.mpr fun t y z ↦ ?_
  have hdiff : ouDrift B t z - ouDrift B t y = -(B *ᵥ (z - y)) := by
    ext i
    simp [ouDrift_apply, Matrix.mulVec_sub]
    ring
  rw [hdiff, ouVol_apply, ouVol_apply, sub_self, matFrobNorm_zero, add_zero, vecEuclidNorm_neg]
  exact vecEuclidNorm_mulVec_le B (z - y)

/-- The Ornstein–Uhlenbeck coefficients `(ouDrift B, ouVol Σ)` satisfy the linear growth condition
`HasSDELinearGrowth` with constant `max (matFrobNorm B) (matFrobNorm Σ)`. -/
theorem hasSDELinearGrowth_ou {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) :
    HasSDELinearGrowth (ouDrift B) (ouVol S) (max (matFrobNorm B) (matFrobNorm S)) := by
  refine hasSDELinearGrowth_iff.mpr fun t y ↦ ?_
  rw [ouDrift_apply, ouVol_apply, vecEuclidNorm_neg]
  have h1 := vecEuclidNorm_mulVec_le B y
  have h2 : matFrobNorm B ≤ max (matFrobNorm B) (matFrobNorm S) := le_max_left _ _
  have h3 : matFrobNorm S ≤ max (matFrobNorm B) (matFrobNorm S) := le_max_right _ _
  have hy := vecEuclidNorm_nonneg y
  nlinarith

end OUCoefficients

/-! ### 2. Explicit Ornstein–Uhlenbeck Process Definition and Convolution Identity -/

section ExplicitRepresentation

/-- Deterministic homogeneous propagator component `y(t) = G(t) *ᵥ X₀` of the Ornstein–Uhlenbeck
process. -/
def ouDetPart {Ω : Type*} {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (X₀ : Ω → Fin N → ℝ)
    (t : ℝ≥0) (ω : Ω) : Fin N → ℝ :=
  ouGreen B (t : ℝ) *ᵥ X₀ ω

/-- Definitional unfolding of `ouDetPart`. -/
theorem ouDetPart_def {Ω : Type*} {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (X₀ : Ω → Fin N → ℝ) :
    ouDetPart B X₀ = fun (t : ℝ≥0) ω ↦ ouGreen B (t : ℝ) *ᵥ X₀ ω := by rfl

/-- Evaluation of `ouDetPart` at `(t, ω, i)`. -/
@[simp, grind =]
theorem ouDetPart_apply {Ω : Type*} {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (X₀ : Ω → Fin N → ℝ)
    (t : ℝ≥0) (ω : Ω) (i : Fin N) :
    ouDetPart B X₀ t ω i = (ouGreen B (t : ℝ) *ᵥ X₀ ω) i := by rfl

/-- Stochastic convolution component
`z(t) = G(t) *ᵥ (∫_0^t G(-s) Σ dW_s)` of the Ornstein–Uhlenbeck process, defined pathwise with
continuous sample paths whenever each Brownian coordinate has continuous sample paths. -/
def ouStochPart {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (t : ℝ≥0) (ω : Ω) (i : Fin N) : ℝ :=
  ∑ j : Fin N, ouGreen B (t : ℝ) i j *
    ∑ m : Fin M, (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω

/-- Definitional unfolding of `ouStochPart`. -/
theorem ouStochPart_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P) :
    ouStochPart B S ℱ W P hW = fun (t : ℝ≥0) ω i ↦
      ∑ j : Fin N, ouGreen B (t : ℝ) i j *
        ∑ m : Fin M, (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω := by rfl

/-- Evaluation of `ouStochPart` at `(t, ω, i)`. -/
@[simp, grind =]
theorem ouStochPart_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (t : ℝ≥0) (ω : Ω) (i : Fin N) :
    ouStochPart B S ℱ W P hW t ω i =
      ∑ j : Fin N, ouGreen B (t : ℝ) i j *
        ∑ m : Fin M, (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω := by rfl

/-- Explicit Ornstein–Uhlenbeck process `X(t) = G(t) X₀ + G(t) ∫_0^t G(-s) Σ dW_s` (eq. (3.6) of
`arXiv:2409.12102v1`). -/
def ouExplicitProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (X₀ : Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) : Fin N → ℝ :=
  ouDetPart B X₀ t ω + ouStochPart B S ℱ W P hW t ω

/-- Definitional unfolding of `ouExplicitProcess`. -/
theorem ouExplicitProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P) (X₀ : Ω → Fin N → ℝ) :
    ouExplicitProcess B S ℱ W P hW X₀ =
      fun t ω ↦ ouDetPart B X₀ t ω + ouStochPart B S ℱ W P hW t ω := by rfl

/-- Evaluation of `ouExplicitProcess` at `(t, ω, i)`. -/
@[simp, grind =]
theorem ouExplicitProcess_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin M → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (X₀ : Ω → Fin N → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin N) :
    ouExplicitProcess B S ℱ W P hW X₀ t ω i =
      ouDetPart B X₀ t ω i + ouStochPart B S ℱ W P hW t ω i := by rfl

/-- Continuity of a finite sum of continuous functions. -/
private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `x ↦ (ouGreen B (-x) * S) j m`. -/
private lemma continuous_ouGreen_neg_mul_apply {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (j : Fin N) (m : Fin M) :
    Continuous (fun x : ℝ ↦ (ouGreen B (-x) * S) j m) := by
  have heq : (fun x : ℝ ↦ (ouGreen B (-x) * S) j m) =
      fun x : ℝ ↦ ∑ k : Fin N, ouGreen B (-x) j k * S k m := by
    ext x; rw [Matrix.mul_apply]
  rw [heq]
  refine continuous_sum_finset Finset.univ fun k _ ↦ ?_
  exact (((continuous_apply k).comp ((continuous_apply j).comp (continuous_ouGreen B))).comp
    continuous_neg).mul continuous_const

/-- Continuity of `x ↦ (ouGreen B (t - x) * S) i m`. -/
private lemma continuous_ouGreen_sub_mul_apply {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (t : ℝ) (i : Fin N) (m : Fin M) :
    Continuous (fun x : ℝ ↦ (ouGreen B (t - x) * S) i m) := by
  have heq : (fun x : ℝ ↦ (ouGreen B (t - x) * S) i m) =
      fun x : ℝ ↦ ∑ k : Fin N, ouGreen B (t - x) i k * S k m := by
    ext x; rw [Matrix.mul_apply]
  rw [heq]
  refine continuous_sum_finset Finset.univ fun k _ ↦ ?_
  exact (((continuous_apply k).comp ((continuous_apply i).comp (continuous_ouGreen B))).comp
    (continuous_const.sub continuous_id)).mul continuous_const

/-- Almost-sure stochastic convolution identity for `ouStochPart`: for every fixed `t : ℝ≥0` and
coordinate `i : Fin N`,
$$z_i(t) = \sum_{m=1}^M \int_0^t (\mathbf{G}(t - s) \boldsymbol{\Sigma})_{i, m}\,dW_m(s)$$
almost surely under `P`. -/
theorem ouStochPart_ae_eq_convolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} {S : Matrix (Fin N) (Fin M) ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (t : ℝ≥0) (i : Fin N) :
    (fun ω ↦ ouStochPart B S ℱ W P hW t ω i) =ᵐ[P]
      fun ω ↦ ∑ m : Fin M,
        (hW m).itoIntegral (fun s _ ↦ (ouGreen B ((t : ℝ) - (s : ℝ)) * S) i m) t ω := by
  have hbi_neg (j : Fin N) (m : Fin M) :
      BrownianIntegrable ℱ P (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) :=
    brownianIntegrable_of_continuous_det (continuous_ouGreen_neg_mul_apply B S j m)
  have hm_eq (m : Fin M) :
      (hW m).itoIntegral (fun s _ ↦ (ouGreen B ((t : ℝ) - (s : ℝ)) * S) i m) t =ᵐ[P]
        fun ω ↦ ∑ j : Fin N, ouGreen B (t : ℝ) i j *
          (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω := by
    have hker_eq : (fun (s : ℝ≥0) (_ : Ω) ↦ (ouGreen B ((t : ℝ) - (s : ℝ)) * S) i m) =
        fun (s : ℝ≥0) (_ : Ω) ↦
          ∑ j : Fin N, ouGreen B (t : ℝ) i j * (ouGreen B (-(s : ℝ)) * S) j m := by
      ext s ω
      rw [ouGreen_sub, Matrix.mul_assoc, Matrix.mul_apply]
    have hsum_ind := (itoIntegral_finset_sum_indist (hW m) (hW_cont m) Finset.univ
      (H := fun j (s : ℝ≥0) _ ↦ ouGreen B (t : ℝ) i j * (ouGreen B (-(s : ℝ)) * S) j m)
      (fun j _ ↦ (hbi_neg j m).const_mul (ouGreen B (t : ℝ) i j))).ae_eq_eval t
    have hcmul_ae : ∀ᵐ ω ∂P, ∀ j : Fin N,
        (hW m).itoIntegral
          (fun s _ ↦ ouGreen B (t : ℝ) i j * (ouGreen B (-(s : ℝ)) * S) j m) t ω =
          ouGreen B (t : ℝ) i j *
            (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω :=
      ae_all_iff.mpr fun j ↦
        ((hW m).itoIntegral_const_mul_indist (hW_cont m) (hbi_neg j m)
          (ouGreen B (t : ℝ) i j)).ae_eq_eval t
    rw [hker_eq]
    filter_upwards [hsum_ind, hcmul_ae] with ω h1 h2
    have h1' : (hW m).itoIntegral
        (fun (s : ℝ≥0) ω' ↦
          ∑ j : Fin N, ouGreen B (t : ℝ) i j * (ouGreen B (-(s : ℝ)) * S) j m) t ω =
        ∑ j : Fin N, (hW m).itoIntegral
          (fun s _ ↦ ouGreen B (t : ℝ) i j * (ouGreen B (-(s : ℝ)) * S) j m) t ω := h1
    rw [h1']
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  filter_upwards [ae_all_iff.mpr hm_eq] with ω hω
  rw [ouStochPart_apply]
  simp_rw [hω]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

end ExplicitRepresentation

/-! ### 3. Theorem 3.2: OU Process Explicit Representation and Uniqueness -/

section Theorem32

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
  {B : Matrix (Fin N) (Fin N) ℝ} {S : Matrix (Fin N) (Fin M) ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Finite-sum preservation for `IsStronglyPredictable`. -/
private lemma isStronglyPredictable_finset_sum {ι : Type*} (s : Finset ι)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, IsStronglyPredictable ℱ (H i)) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : IsStronglyPredictable ℱ (fun _ _ ↦ (0 : ℝ)) := isStronglyPredictable_det
      stronglyMeasurable_const
    simpa only [Finset.sum_empty] using h0
  | insert a s ha ih =>
    have ha_p := hH a (Finset.mem_insert_self a s)
    have hs_p := ih (fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using ha_p.add hs_p

/-- **Theorem 3.2 (existence & explicit representation)**: under `[IsProbabilityMeasure P]`,
almost-surely continuous Brownian coordinates, and an `ℱ 0`-measurable `L²(P)` initial vector `X₀`,
the explicit process `ouExplicitProcess B Σ ℱ W P hW X₀` is a strong `L²` solution
(`IsSDESolution`) of the Ornstein–Uhlenbeck SDE $dX_t = -B X_t\,dt + \Sigma\,dW_t$. -/
theorem isSDESolution_ouExplicitProcess [IsProbabilityMeasure P]
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    {X₀ : Ω → Fin N → ℝ}
    (hX₀ : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P) :
    IsSDESolution ℱ W P hW (ouDrift B) (ouVol S) X₀ (ouExplicitProcess B S ℱ W P hW X₀) := by
  let X := ouExplicitProcess B S ℱ W P hW X₀
  have hbi_neg (j : Fin N) (m : Fin M) :
      BrownianIntegrable ℱ P (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) :=
    brownianIntegrable_of_continuous_det (continuous_ouGreen_neg_mul_apply B S j m)
  have hX_pred (i : Fin N) : IsStronglyPredictable ℱ (fun t ω ↦ X t ω i) := by
    have hdet_pred : IsStronglyPredictable ℱ (fun t ω ↦ ouDetPart B X₀ t ω i) := by
      have hterm (j : Fin N) :
          IsStronglyPredictable ℱ (fun t ω ↦ ouGreen B (t : ℝ) i j * X₀ ω j) := by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        have h1 : StronglyMeasurable[ℱ.predictable]
            (fun p : ℝ≥0 × Ω ↦ ouGreen B (p.1 : ℝ) i j) :=
          (((continuous_apply j).comp ((continuous_apply i).comp (continuous_ouGreen B))).comp
            NNReal.continuous_coe).stronglyMeasurable.comp_measurable ℱ.measurable_fst_predictable
        have h2 : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ X₀ p.2 j) :=
          ((brownianIntegrable_const_iff (ℱ := ℱ) (P := P)
            (ξ := fun ω ↦ X₀ ω j)).mpr (hX₀ j)).isStronglyPredictable
        exact h1.mul h2
      have heq : (fun t ω ↦ ouDetPart B X₀ t ω i) =
          fun (t : ℝ≥0) ω ↦ ∑ j : Fin N, ouGreen B (t : ℝ) i j * X₀ ω j := by
        ext t ω; simp [ouDetPart_apply, Matrix.mulVec, dotProduct]
      rw [heq]
      exact isStronglyPredictable_finset_sum Finset.univ fun j _ ↦ hterm j
    have hstoch_pred : IsStronglyPredictable ℱ (fun t ω ↦ ouStochPart B S ℱ W P hW t ω i) := by
      have hterm (j : Fin N) :
          IsStronglyPredictable ℱ
            (fun t ω ↦ ouGreen B (t : ℝ) i j *
              ∑ m : Fin M,
                (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω) := by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        have h1 : StronglyMeasurable[ℱ.predictable]
            (fun p : ℝ≥0 × Ω ↦ ouGreen B (p.1 : ℝ) i j) :=
          (((continuous_apply j).comp ((continuous_apply i).comp (continuous_ouGreen B))).comp
            NNReal.continuous_coe).stronglyMeasurable.comp_measurable ℱ.measurable_fst_predictable
        have h2 : IsStronglyPredictable ℱ
            (fun t ω ↦ ∑ m : Fin M,
              (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω) :=
          isStronglyPredictable_finset_sum Finset.univ fun m _ ↦
            (hW m).isStronglyPredictable_itoIntegral (hW_cont m) (hbi_neg j m)
        exact h1.mul h2
      have heq : (fun t ω ↦ ouStochPart B S ℱ W P hW t ω i) =
          fun (t : ℝ≥0) ω ↦ ∑ j : Fin N, ouGreen B (t : ℝ) i j *
            ∑ m : Fin M, (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω := by
        ext t ω; rw [ouStochPart_apply]
      rw [heq]
      exact isStronglyPredictable_finset_sum Finset.univ fun j _ ↦ hterm j
    have heq : (fun t ω ↦ X t ω i) =
        fun t ω ↦ ouDetPart B X₀ t ω i + ouStochPart B S ℱ W P hW t ω i := by
      ext t ω; change ouExplicitProcess B S ℱ W P hW X₀ t ω i = _; rw [ouExplicitProcess_apply]
    rw [heq]
    exact hdet_pred.add hstoch_pred
  have hX_ae_cont_all : ∀ᵐ ω ∂P, ∀ i : Fin N, Continuous (fun t ↦ X t ω i) := by
    have hito_cont : ∀ᵐ ω ∂P, ∀ (j : Fin N) (m : Fin M),
        Continuous (fun t ↦ (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω) :=
      ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun m ↦
        (hW m).ae_continuous_itoIntegral (hW_cont m) (hbi_neg j m)
    filter_upwards [hito_cont] with ω hω i
    have heq : (fun t : ℝ≥0 ↦ X t ω i) = fun (t : ℝ≥0) ↦
        (∑ j : Fin N, ouGreen B (t : ℝ) i j * X₀ ω j) +
        (∑ j : Fin N, ouGreen B (t : ℝ) i j *
          ∑ m : Fin M, (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω) := by
      ext t
      simp [X, ouExplicitProcess_apply, ouDetPart_apply, ouStochPart_apply, Matrix.mulVec,
        dotProduct]
    rw [heq]
    refine Continuous.add (continuous_sum_finset Finset.univ fun j _ ↦ ?_)
      (continuous_sum_finset Finset.univ fun j _ ↦ ?_)
    · exact (((continuous_apply j).comp ((continuous_apply i).comp (continuous_ouGreen B))).comp
        NNReal.continuous_coe).mul continuous_const
    · exact (((continuous_apply j).comp ((continuous_apply i).comp (continuous_ouGreen B))).comp
        NNReal.continuous_coe).mul
          (continuous_sum_finset Finset.univ fun m _ ↦ hω j m)
  have hX_L2 : ∀ T : ℝ≥0, ∃ C_B : ℝ, ∀ t ≤ T, ∀ i : Fin N,
      MemLp (fun ω ↦ X t ω i) 2 P ∧ ∫ ω, (X t ω i) ^ 2 ∂P ≤ C_B := by
    intro T
    have hentry_bdd (i j : Fin N) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, |ouGreen B (t : ℝ) i j| ≤ C := by
      have hc : Continuous (fun t : ℝ≥0 ↦ ouGreen B (t : ℝ) i j) :=
        (((continuous_apply j).comp ((continuous_apply i).comp (continuous_ouGreen B))).comp
          NNReal.continuous_coe)
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
        hc.continuousOn
      refine ⟨max 0 C, le_max_left 0 C, fun t ht ↦ ?_⟩
      have h : |ouGreen B (t : ℝ) i j| ≤ C := by
        simpa only [Real.norm_eq_abs] using hC t ⟨zero_le, ht⟩
      exact h.trans (le_max_right 0 C)
    choose Cg_ij hCg_nn hCg_le using hentry_bdd
    have hentry_bdd2 (j : Fin N) (m : Fin M) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ T, |(ouGreen B (-(s : ℝ)) * S) j m| ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
        ((continuous_ouGreen_neg_mul_apply B S j m).comp NNReal.continuous_coe).continuousOn
      refine ⟨max 0 C, le_max_left 0 C, fun s hs ↦ ?_⟩
      have h : |(ouGreen B (-(s : ℝ)) * S) j m| ≤ C := by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using hC s ⟨zero_le, hs⟩
      exact h.trans (le_max_right 0 C)
    choose Ck_jm hCk_nn hCk_le using hentry_bdd2
    let Cg_max : ℝ := ∑ i : Fin N, ∑ j : Fin N, Cg_ij i j
    let Ck_max : ℝ := ∑ j : Fin N, ∑ m : Fin M, Ck_jm j m
    let EX0 : ℝ := ∑ j : Fin N, ∫ ω, (X₀ ω j) ^ 2 ∂P
    refine ⟨2 * ((N : ℝ) * Cg_max ^ 2 * EX0) +
        2 * ((N : ℝ) * Cg_max ^ 2 * ((N : ℝ) * ((M : ℝ) * ((T : ℝ) * Ck_max ^ 2 * (M : ℝ))))),
      fun t ht i ↦ ?_⟩
    have hdet_lp : MemLp (fun ω ↦ ouDetPart B X₀ t ω i) 2 P := by
      have heq : (fun ω ↦ ouDetPart B X₀ t ω i) =
          fun ω ↦ ∑ j : Fin N, ouGreen B (t : ℝ) i j * X₀ ω j := by
        ext ω; simp [ouDetPart_apply, Matrix.mulVec, dotProduct]
      rw [heq]
      exact memLp_finsetSum Finset.univ fun j _ ↦ (hX₀ j).2.const_mul _
    have hstoch_lp : MemLp (fun ω ↦ ouStochPart B S ℱ W P hW t ω i) 2 P := by
      have heq : (fun ω ↦ ouStochPart B S ℱ W P hW t ω i) =
          fun ω ↦ ∑ j : Fin N, ouGreen B (t : ℝ) i j *
            ∑ m : Fin M, (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω := by
        ext ω; rw [ouStochPart_apply]
      rw [heq]
      refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
      exact (memLp_finsetSum Finset.univ fun m _ ↦
        (hW m).memLp_itoIntegral (hW_cont m) (hbi_neg j m) t).const_mul _
    have hX_mem : MemLp (fun ω ↦ X t ω i) 2 P := hdet_lp.add hstoch_lp
    refine ⟨hX_mem, ?_⟩
    have hCg_ij_le_max (j : Fin N) : |ouGreen B (t : ℝ) i j| ≤ Cg_max := by
      refine (hCg_le i j t ht).trans ?_
      exact (Finset.single_le_sum (f := fun k ↦ Cg_ij i k) (fun k _ ↦ hCg_nn i k)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun l ↦ ∑ k : Fin N, Cg_ij l k)
          (fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hCg_nn l k) (Finset.mem_univ i))
    have hCg_max_nn : 0 ≤ Cg_max :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun k _ ↦ hCg_nn _ k
    have hCk_max_nn : 0 ≤ Ck_max :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun m _ ↦ hCk_nn _ m
    have hdet_sq_le : ∫ ω, (ouDetPart B X₀ t ω i) ^ 2 ∂P ≤ (N : ℝ) * Cg_max ^ 2 * EX0 := by
      have hpw (ω : Ω) : (ouDetPart B X₀ t ω i) ^ 2 ≤
          (N : ℝ) * ∑ j : Fin N, Cg_max ^ 2 * (X₀ ω j) ^ 2 := by
        have heq : ouDetPart B X₀ t ω i = ∑ j : Fin N, ouGreen B (t : ℝ) i j * X₀ ω j := by
          simp [ouDetPart_apply, Matrix.mulVec, dotProduct]
        rw [heq]
        calc (∑ j : Fin N, ouGreen B (t : ℝ) i j * X₀ ω j) ^ 2
            ≤ (N : ℝ) * ∑ j : Fin N, (ouGreen B (t : ℝ) i j * X₀ ω j) ^ 2 := by
              simpa only [Finset.card_univ, Fintype.card_fin] using
                sq_finset_sum_le_card_mul_sum_sq Finset.univ
                  (fun j : Fin N ↦ ouGreen B (t : ℝ) i j * X₀ ω j)
          _ ≤ (N : ℝ) * ∑ j : Fin N, Cg_max ^ 2 * (X₀ ω j) ^ 2 := by
              gcongr with j _
              rw [mul_pow, ← sq_abs (ouGreen B (t : ℝ) i j)]
              gcongr
              exact hCg_ij_le_max j
      have hint_rhs : Integrable (fun ω ↦ (N : ℝ) * ∑ j : Fin N, Cg_max ^ 2 * (X₀ ω j) ^ 2) P :=
        (integrable_finsetSum Finset.univ fun j _ ↦
          ((hX₀ j).2.integrable_sq).const_mul _).const_mul _
      calc ∫ ω, (ouDetPart B X₀ t ω i) ^ 2 ∂P
          ≤ ∫ ω, (N : ℝ) * ∑ j : Fin N, Cg_max ^ 2 * (X₀ ω j) ^ 2 ∂P :=
            integral_mono_ae hdet_lp.integrable_sq hint_rhs (.of_forall hpw)
        _ = (N : ℝ) * Cg_max ^ 2 * EX0 := by
            rw [integral_const_mul,
              integral_finsetSum Finset.univ fun j _ ↦ ((hX₀ j).2.integrable_sq).const_mul _]
            simp_rw [integral_const_mul, ← Finset.mul_sum]
            ring
    have hstoch_sq_le : ∫ ω, (ouStochPart B S ℱ W P hW t ω i) ^ 2 ∂P ≤
        (N : ℝ) * Cg_max ^ 2 * ((N : ℝ) * ((M : ℝ) * ((T : ℝ) * Ck_max ^ 2 * (M : ℝ)))) := by
      have hj_le (j : Fin N) :
          ∫ ω, (∑ m : Fin M,
            (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω) ^ 2 ∂P ≤
          (M : ℝ) * ((T : ℝ) * Ck_max ^ 2 * (M : ℝ)) := by
        have hm_sum :=
          (memLp_and_integral_sq_sum_ito_le (hW := hW) hW_cont (fun m ↦ hbi_neg j m) t).2
        refine hm_sum.trans ?_
        gcongr
        have hm_each (m : Fin M) :
            ∫ p : ℝ≥0 × Ω, ((ouGreen B (-(p.1 : ℝ)) * S) j m) ^ 2 ∂((timeMeasure t).prod P) ≤
              (T : ℝ) * Ck_max ^ 2 := by
          have hint_m :
              Integrable (fun p : ℝ≥0 × Ω ↦ ((ouGreen B (-(p.1 : ℝ)) * S) j m) ^ 2)
                ((timeMeasure t).prod P) :=
            ((hbi_neg j m).memLp_timeMeasure t).integrable_sq
          have hnull_t : ((timeMeasure t).prod P) ((Set.Ioc 0 t)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
            rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
              Set.compl_inter_self, measure_empty, zero_mul]
          have hCk_jm_le : Ck_jm j m ≤ Ck_max :=
            (Finset.single_le_sum (f := fun k ↦ Ck_jm j k) (fun k _ ↦ hCk_nn j k)
              (Finset.mem_univ m)).trans
              (Finset.single_le_sum (f := fun l ↦ ∑ k : Fin M, Ck_jm l k)
                (fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hCk_nn l k) (Finset.mem_univ j))
          calc ∫ p : ℝ≥0 × Ω, ((ouGreen B (-(p.1 : ℝ)) * S) j m) ^ 2 ∂((timeMeasure t).prod P)
              ≤ ∫ _ : ℝ≥0 × Ω, Ck_max ^ 2 ∂((timeMeasure t).prod P) := by
                refine integral_mono_ae hint_m (integrable_const _) ?_
                filter_upwards [compl_mem_ae_iff.mpr hnull_t] with ⟨s, _⟩ hs
                have hs_le : s ≤ T := (by simpa using hs : s ∈ Set.Ioc 0 t).2.trans ht
                have habs : |(ouGreen B (-(s : ℝ)) * S) j m| ≤ Ck_max :=
                  (hCk_le j m s hs_le).trans hCk_jm_le
                dsimp only
                nlinarith [abs_nonneg ((ouGreen B (-(s : ℝ)) * S) j m),
                  sq_abs ((ouGreen B (-(s : ℝ)) * S) j m)]
            _ = (t : ℝ) * Ck_max ^ 2 := by
                rw [integral_const, measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod,
                  timeMeasure_univ, measure_univ, mul_one, ENNReal.coe_toReal, smul_eq_mul]
            _ ≤ (T : ℝ) * Ck_max ^ 2 := by gcongr
        calc ∑ m : Fin M,
              ∫ p : ℝ≥0 × Ω, ((ouGreen B (-(p.1 : ℝ)) * S) j m) ^ 2 ∂((timeMeasure t).prod P)
            ≤ ∑ _m : Fin M, (T : ℝ) * Ck_max ^ 2 := Finset.sum_le_sum fun m _ ↦ hm_each m
          _ = (T : ℝ) * Ck_max ^ 2 * (M : ℝ) := by simp [mul_comm (M : ℝ)]
      have hpw (ω : Ω) : (ouStochPart B S ℱ W P hW t ω i) ^ 2 ≤
          (N : ℝ) * ∑ j : Fin N, Cg_max ^ 2 *
            (∑ m : Fin M,
              (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω) ^ 2 := by
        rw [ouStochPart_apply]
        calc (∑ j : Fin N, ouGreen B (t : ℝ) i j *
              ∑ m : Fin M, (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω) ^ 2
            ≤ (N : ℝ) * ∑ j : Fin N, (ouGreen B (t : ℝ) i j *
                ∑ m : Fin M,
                  (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω) ^ 2 := by
              simpa only [Finset.card_univ, Fintype.card_fin] using
                sq_finset_sum_le_card_mul_sum_sq Finset.univ
                  (fun j : Fin N ↦ ouGreen B (t : ℝ) i j *
                    ∑ m : Fin M,
                      (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω)
          _ ≤ (N : ℝ) * ∑ j : Fin N, Cg_max ^ 2 *
                (∑ m : Fin M,
                  (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω) ^ 2 := by
              gcongr with j _
              rw [mul_pow, ← sq_abs (ouGreen B (t : ℝ) i j)]
              gcongr
              exact hCg_ij_le_max j
      have hsum_j_int (j : Fin N) :
          Integrable (fun ω ↦ (∑ m : Fin M,
            (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω) ^ 2) P :=
        (memLp_finsetSum Finset.univ fun m _ ↦
          (hW m).memLp_itoIntegral (hW_cont m) (hbi_neg j m) t).integrable_sq
      calc ∫ ω, (ouStochPart B S ℱ W P hW t ω i) ^ 2 ∂P
          ≤ ∫ ω, (N : ℝ) * ∑ j : Fin N, Cg_max ^ 2 *
              (∑ m : Fin M,
                (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω) ^ 2 ∂P :=
            integral_mono_ae hstoch_lp.integrable_sq
              ((integrable_finsetSum Finset.univ fun j _ ↦ (hsum_j_int j).const_mul _).const_mul _)
              (.of_forall hpw)
        _ = (N : ℝ) * Cg_max ^ 2 * ∑ j : Fin N,
              ∫ ω, (∑ m : Fin M,
                (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω) ^ 2 ∂P := by
            rw [integral_const_mul,
              integral_finsetSum Finset.univ fun j _ ↦ (hsum_j_int j).const_mul _]
            simp_rw [integral_const_mul, ← Finset.mul_sum]
            ring
        _ ≤ (N : ℝ) * Cg_max ^ 2 * ∑ _j : Fin N, ((M : ℝ) * ((T : ℝ) * Ck_max ^ 2 * (M : ℝ))) := by
            gcongr with j _
            exact hj_le j
        _ = (N : ℝ) * Cg_max ^ 2 * ((N : ℝ) * ((M : ℝ) * ((T : ℝ) * Ck_max ^ 2 * (M : ℝ)))) := by
            simp
    have hsq_add (ω : Ω) : (X t ω i) ^ 2 ≤
        2 * (ouDetPart B X₀ t ω i) ^ 2 + 2 * (ouStochPart B S ℱ W P hW t ω i) ^ 2 := by
      have h := sq_nonneg (ouDetPart B X₀ t ω i - ouStochPart B S ℱ W P hW t ω i)
      dsimp only [X]
      rw [ouExplicitProcess_apply]
      nlinarith
    calc ∫ ω, (X t ω i) ^ 2 ∂P
        ≤ ∫ ω, 2 * (ouDetPart B X₀ t ω i) ^ 2 + 2 * (ouStochPart B S ℱ W P hW t ω i) ^ 2 ∂P :=
          integral_mono_ae hX_mem.integrable_sq
            ((hdet_lp.integrable_sq.const_mul 2).add (hstoch_lp.integrable_sq.const_mul 2))
            (.of_forall hsq_add)
      _ = 2 * (∫ ω, (ouDetPart B X₀ t ω i) ^ 2 ∂P) +
            2 * (∫ ω, (ouStochPart B S ℱ W P hW t ω i) ^ 2 ∂P) := by
          rw [integral_add (hdet_lp.integrable_sq.const_mul 2)
            (hstoch_lp.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ 2 * ((N : ℝ) * Cg_max ^ 2 * EX0) +
            2 * ((N : ℝ) * Cg_max ^ 2 *
              ((N : ℝ) * ((M : ℝ) * ((T : ℝ) * Ck_max ^ 2 * (M : ℝ))))) := by
          gcongr
  obtain ⟨hdrift_bi, hdiff_bi⟩ := brownianIntegrable_drift_diff_of_L2
    (measurable_ouDrift B) (measurable_ouVol S) (hasSDELinearGrowth_ou B S) hX_pred hX_L2
  refine isSDESolution_iff.mpr fun i ↦ isMultiItoProcess_iff.mpr
    ⟨(hX₀ i).1, (hX₀ i).2, hX_pred i, hX_ae_cont_all.mono (fun ω hω ↦ hω i),
      fun t ↦ (hX_L2 t).choose_spec t le_rfl i |>.1, hdrift_bi i, hdiff_bi i, fun t ↦ ?_⟩
  have hdet_eq (ω : Ω) :
      ouDetPart B X₀ t ω i =
        X₀ ω i + ∫ u in Set.Ioc 0 t, (-(B *ᵥ ouDetPart B X₀ u ω)) i ∂nnvolume := by
    have hj_ftc (j : Fin N) :
        ouGreen B (t : ℝ) i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j =
          ∫ u in Set.Ioc 0 t, -(B * ouGreen B (u : ℝ)) i j ∂nnvolume := by
      have h1 : ∫ u in Set.Ioc 0 t, -(B * ouGreen B (u : ℝ)) i j ∂nnvolume =
          ∫ x in (0 : ℝ)..(t : ℝ), deriv (fun r ↦ ouGreen B r i j) x := by
        have hcongr :
            (∫ u in Set.Ioc 0 t, -(B * ouGreen B (u : ℝ)) i j ∂nnvolume) =
              ∫ u in Set.Ioc 0 t, deriv (fun r ↦ ouGreen B r i j) (u : ℝ) ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ (deriv_ouGreen_apply B (u : ℝ) i j).symm
        rw [hcongr, ← timeMeasure_eq_nnvolume_restrict,
          intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
      rw [h1]
      have hcont_d : Continuous (deriv (fun r ↦ ouGreen B r i j)) :=
        (contDiff_one_iff_deriv.mp (contDiff_one_ouGreen_apply B i j)).2
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun x _ ↦ (hasDerivAt_ouGreen_apply B x i j).differentiableAt)
        (hcont_d.intervalIntegrable 0 (t : ℝ)), ouGreen_zero]
    have hj_int (j : Fin N) :
        IntegrableOn (fun u : ℝ≥0 ↦ -(B * ouGreen B (u : ℝ)) i j * X₀ ω j)
          (Set.Ioc 0 t) nnvolume := by
      have hm : Continuous (fun r : ℝ ↦ -(B * ouGreen B r)) :=
        (continuous_const.mul (continuous_ouGreen B)).neg
      exact (((((continuous_apply j).comp ((continuous_apply i).comp hm)).comp
        NNReal.continuous_coe)).mul continuous_const).integrableOn_Ioc
    have hpoint (u : ℝ≥0) :
        (-(B *ᵥ ouDetPart B X₀ u ω)) i =
          ∑ j : Fin N, -(B * ouGreen B (u : ℝ)) i j * X₀ ω j := by
      rw [ouDetPart_def, Pi.neg_apply, Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct]
    simp_rw [hpoint]
    rw [integral_finsetSum Finset.univ fun j _ ↦ hj_int j]
    have hsum_j : ∑ j : Fin N,
        (∫ u in Set.Ioc 0 t, -(B * ouGreen B (u : ℝ)) i j * X₀ ω j ∂nnvolume) =
        ∑ j : Fin N, (ouGreen B (t : ℝ) i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j) * X₀ ω j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_mul_const, hj_ftc j]
    rw [hsum_j]
    have h1_sum : ∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) i j * X₀ ω j = X₀ ω i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun (Matrix.one_mulVec (X₀ ω)) i
    have hdet_sum : ouDetPart B X₀ t ω i = ∑ j : Fin N, ouGreen B (t : ℝ) i j * X₀ ω j := by
      simp [ouDetPart_apply, Matrix.mulVec, dotProduct]
    rw [hdet_sum, ← h1_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hibp_ae : ∀ᵐ ω ∂P, ∀ (j : Fin N) (m : Fin M),
      ouGreen B (t : ℝ) i j *
        (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω =
      (∫ u in Set.Ioc 0 t, -(B * ouGreen B (u : ℝ)) i j *
        (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) u ω ∂nnvolume) +
      (hW m).itoIntegral
        (fun s _ ↦ ouGreen B (s : ℝ) i j * (ouGreen B (-(s : ℝ)) * S) j m) t ω := by
    refine ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun m ↦ ?_
    have h := itoIntegral_det_mul_ae_eq (hW m) (hW_cont m)
      (contDiff_one_ouGreen_apply B i j) (continuous_ouGreen_neg_mul_apply B S j m) t
    filter_upwards [h] with ω hω
    have hω' : ouGreen B (t : ℝ) i j *
        (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω =
      (∫ u in Set.Ioc 0 t, deriv (fun r ↦ ouGreen B r i j) (u : ℝ) *
        (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) u ω ∂nnvolume) +
      (hW m).itoIntegral
        (fun s _ ↦ ouGreen B (s : ℝ) i j * (ouGreen B (-(s : ℝ)) * S) j m) t ω := hω
    rw [hω']
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [deriv_ouGreen_apply B (u : ℝ) i j]
  have hito_cancel_ae : ∀ᵐ ω ∂P, ∀ m : Fin M,
      ∑ j : Fin N, (hW m).itoIntegral
        (fun s _ ↦ ouGreen B (s : ℝ) i j * (ouGreen B (-(s : ℝ)) * S) j m) t ω =
      (hW m).itoIntegral (fun s ω' ↦ ouVol S s (X s ω') i m) t ω := by
    refine ae_all_iff.mpr fun m ↦ ?_
    have hker_sum :
        (fun (s : ℝ≥0) (_ : Ω) ↦ ∑ j : Fin N,
          ouGreen B (s : ℝ) i j * (ouGreen B (-(s : ℝ)) * S) j m) =
        fun (s : ℝ≥0) (ω' : Ω) ↦ ouVol S s (X s ω') i m := by
      ext s ω'
      have hmul : ouGreen B (s : ℝ) * (ouGreen B (-(s : ℝ)) * S) = S := by
        rw [← Matrix.mul_assoc, ← ouGreen_add, add_neg_cancel, ouGreen_zero, Matrix.one_mul]
      simpa only [Matrix.mul_apply, ouVol_apply] using congrFun (congrFun hmul i) m
    have hsum_ind := (itoIntegral_finset_sum_indist (hW m) (hW_cont m) Finset.univ
      (H := fun j (s : ℝ≥0) _ ↦ ouGreen B (s : ℝ) i j * (ouGreen B (-(s : ℝ)) * S) j m)
      (fun j _ ↦ brownianIntegrable_of_continuous_det
        (g := fun r ↦ ouGreen B r i j * (ouGreen B (-r) * S) j m)
        (((continuous_apply j).comp ((continuous_apply i).comp (continuous_ouGreen B))).mul
          (continuous_ouGreen_neg_mul_apply B S j m)))).ae_eq_eval t
    filter_upwards [hsum_ind] with ω hω
    have hω' : (hW m).itoIntegral
        (fun (s : ℝ≥0) _ ↦
          ∑ j : Fin N, ouGreen B (s : ℝ) i j * (ouGreen B (-(s : ℝ)) * S) j m) t ω =
      ∑ j : Fin N, (hW m).itoIntegral
        (fun (s : ℝ≥0) _ ↦ ouGreen B (s : ℝ) i j * (ouGreen B (-(s : ℝ)) * S) j m) t ω := hω
    rw [← hω', hker_sum]
  have hito_cont : ∀ᵐ ω ∂P, ∀ (j : Fin N) (m : Fin M),
      Continuous (fun u ↦ (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) u ω) :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun m ↦
      (hW m).ae_continuous_itoIntegral (hW_cont m) (hbi_neg j m)
  filter_upwards [hibp_ae, hito_cancel_ae, hito_cont] with ω hibp hcancel hcont_jm
  have hint_jm (j : Fin N) (m : Fin M) :
      IntegrableOn (fun u : ℝ≥0 ↦ -(B * ouGreen B (u : ℝ)) i j *
        (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) u ω)
        (Set.Ioc 0 t) nnvolume := by
    have hm : Continuous (fun r : ℝ ↦ -(B * ouGreen B r)) :=
      (continuous_const.mul (continuous_ouGreen B)).neg
    exact (((((continuous_apply j).comp ((continuous_apply i).comp hm)).comp
      NNReal.continuous_coe)).mul (hcont_jm j m)).integrableOn_Ioc
  have hstoch_eq : ouStochPart B S ℱ W P hW t ω i =
      (∫ u in Set.Ioc 0 t, (-(B *ᵥ ouStochPart B S ℱ W P hW u ω)) i ∂nnvolume) +
      ∑ m : Fin M, (hW m).itoIntegral (fun s ω' ↦ ouVol S s (X s ω') i m) t ω := by
    rw [ouStochPart_apply]
    simp_rw [Finset.mul_sum, hibp, Finset.sum_add_distrib]
    congr 1
    · have hpt (u : ℝ≥0) :
          (-(B *ᵥ ouStochPart B S ℱ W P hW u ω)) i =
            ∑ j : Fin N, ∑ m : Fin M, -(B * ouGreen B (u : ℝ)) i j *
              (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) u ω := by
        have hv : ouStochPart B S ℱ W P hW u ω =
            ouGreen B (u : ℝ) *ᵥ fun j ↦
              ∑ m : Fin M, (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) u ω := by
          ext k; simp [ouStochPart_apply, Matrix.mulVec, dotProduct]
        rw [hv, Pi.neg_apply, Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
      simp_rw [hpt]
      rw [integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun m _ ↦ hint_jm j m]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun m _ ↦ hint_jm j m]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ hcancel m
  have hdrift_split :
      (∫ u in Set.Ioc 0 t, ouDrift B u (X u ω) i ∂nnvolume) =
        (∫ u in Set.Ioc 0 t, (-(B *ᵥ ouDetPart B X₀ u ω)) i ∂nnvolume) +
        (∫ u in Set.Ioc 0 t, (-(B *ᵥ ouStochPart B S ℱ W P hW u ω)) i ∂nnvolume) := by
    have hpt (u : ℝ≥0) :
        ouDrift B u (X u ω) i =
          (-(B *ᵥ ouDetPart B X₀ u ω)) i + (-(B *ᵥ ouStochPart B S ℱ W P hW u ω)) i := by
      change ouDrift B u (ouExplicitProcess B S ℱ W P hW X₀ u ω) i = _
      rw [ouDrift_apply, ouExplicitProcess_def, Matrix.mulVec_add]
      simp only [Pi.neg_apply, Pi.add_apply]
      ring
    simp_rw [hpt]
    have hint_det : IntegrableOn (fun u : ℝ≥0 ↦ (-(B *ᵥ ouDetPart B X₀ u ω)) i)
        (Set.Ioc 0 t) nnvolume := by
      have hc : Continuous (fun u : ℝ≥0 ↦ (-(B *ᵥ ouDetPart B X₀ u ω)) i) := by
        have heq : (fun u : ℝ≥0 ↦ (-(B *ᵥ ouDetPart B X₀ u ω)) i) =
            fun u : ℝ≥0 ↦ ∑ j : Fin N, -(B * ouGreen B (u : ℝ)) i j * X₀ ω j := by
          ext u
          rw [ouDetPart_def, Pi.neg_apply, Matrix.mulVec_mulVec]
          simp [Matrix.mulVec, dotProduct]
        rw [heq]
        refine continuous_sum_finset Finset.univ fun j _ ↦ ?_
        have hm : Continuous (fun r : ℝ ↦ -(B * ouGreen B r)) :=
          (continuous_const.mul (continuous_ouGreen B)).neg
        exact ((((continuous_apply j).comp ((continuous_apply i).comp hm)).comp
          NNReal.continuous_coe)).mul continuous_const
      exact hc.integrableOn_Ioc
    have hint_stoch : IntegrableOn (fun u : ℝ≥0 ↦ (-(B *ᵥ ouStochPart B S ℱ W P hW u ω)) i)
        (Set.Ioc 0 t) nnvolume := by
      have heq : (fun u : ℝ≥0 ↦ (-(B *ᵥ ouStochPart B S ℱ W P hW u ω)) i) =
          fun u : ℝ≥0 ↦ ∑ j : Fin N, ∑ m : Fin M, -(B * ouGreen B (u : ℝ)) i j *
            (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) u ω := by
        ext u
        have hv : ouStochPart B S ℱ W P hW u ω =
            ouGreen B (u : ℝ) *ᵥ fun j ↦
              ∑ m : Fin M, (hW m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) u ω := by
          ext k; simp [ouStochPart_apply, Matrix.mulVec, dotProduct]
        rw [hv, Pi.neg_apply, Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [heq]
      exact integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun m _ ↦ hint_jm j m
    exact integral_add hint_det hint_stoch
  change ouExplicitProcess B S ℱ W P hW X₀ t ω i = _
  rw [ouExplicitProcess_apply, hdet_eq ω, hstoch_eq, hdrift_split]
  ring

/-- **Theorem 3.2 (pathwise uniqueness)**: any strong `L²` solution `X` of the Ornstein–Uhlenbeck
SDE $dX_t = -B X_t\,dt + \Sigma\,dW_t$ with initial vector `X₀` is coordinatewise indistinguishable
from `ouExplicitProcess B Σ ℱ W P hW X₀`. -/
theorem ouSDE_solution_unique [IsProbabilityMeasure P]
    {hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P}
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    {X₀ : Ω → Fin N → ℝ} {X : ℝ≥0 → Ω → Fin N → ℝ}
    (hX : IsSDESolution ℱ W P hW (ouDrift B) (ouVol S) X₀ X) :
    ∀ i : Fin N, (fun t ω ↦ X t ω i) ≡ᵐ[P]
      fun t ω ↦ ouExplicitProcess B S ℱ W P hW X₀ t ω i :=
  sde_solution_indist hW_cont (hasSDELipschitz_ou B S) hX
    (isSDESolution_ouExplicitProcess hW hW_cont
      (fun i ↦ ⟨hX.stronglyMeasurable_init i, hX.memLp_init i⟩))

/-- **Theorem 3.2 (OU Process Explicit Representation)**: under `[IsProbabilityMeasure P]`,
almost-surely continuous Brownian coordinates, and an `ℱ 0`-measurable `L²(P)` initial vector `X₀`,
the Ornstein–Uhlenbeck SDE $dX_t = -B X_t\,dt + \Sigma\,dW_t$ admits `ouExplicitProcess` as its
unique strong `L²` solution up to coordinatewise indistinguishability, and this solution is
square-integrable on every compact horizon `[0, T]`. -/
theorem ouSDE_exists_unique_representation [IsProbabilityMeasure P]
    (hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    {X₀ : Ω → Fin N → ℝ}
    (hX₀ : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P) :
    IsSDESolution ℱ W P hW (ouDrift B) (ouVol S) X₀ (ouExplicitProcess B S ℱ W P hW X₀) ∧
      (∀ T : ℝ≥0, Integrable
        (fun ω ↦ ∫ s in Set.Ioc 0 T,
          ∑ i : Fin N, (ouExplicitProcess B S ℱ W P hW X₀ s ω i) ^ 2 ∂nnvolume) P) ∧
      (∀ Y : ℝ≥0 → Ω → Fin N → ℝ,
        IsSDESolution ℱ W P hW (ouDrift B) (ouVol S) X₀ Y →
          ∀ i : Fin N, (fun t ω ↦ Y t ω i) ≡ᵐ[P]
            fun t ω ↦ ouExplicitProcess B S ℱ W P hW X₀ t ω i) := by
  have hsol := isSDESolution_ouExplicitProcess (B := B) (S := S) hW hW_cont hX₀
  exact ⟨hsol, hsol.integrable_integral_sum_sq hW_cont, fun _ hY ↦ ouSDE_solution_unique hW_cont hY⟩

end Theorem32

end Papers.arxiv_2409_12102

end
end
