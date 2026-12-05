module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.BosonicQuarticEnsemble
public import Papers.arxiv_2405_05056.FermionicInteraction
public import Papers.arxiv_2405_05056.HeatKernelTransform
public import Papers.arxiv_2405_05056.TracialObservables

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Tracial Observable Examples and Spectral Estimator Convergence

This module formalizes the tracial observable examples, the Case-1 normalization discrepancy on the
majorant sum in `main.tex` line 588, the Chebyshev covariance dominance bounds, strict positivity of
the heat-kernel denominator, the link to `heatKernelSpectralDimension` and
`heatKernelSpectralVariance`, and the large-`N` convergence theorems for `d_s(t)` and `v_s(t)`
in Sections 3.1 and 4 of Khalkhali, Pagliaroli, and Verhoeven (`arXiv:2405.05056`), under standard
Lean axioms.

## Source correspondence

* Section 3.1 (`main.tex`, lines 475–501, 575–608) and Section 4 (`main.tex`, lines 833–871).
* Missing `N⁻²` factor in `main.tex:588` (`erratum_spectralDim_sum_missing_inv_N_sq`); see
  `Papers/arxiv-2405.05056/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

private theorem symmAvg_two_eq_sum (N : ℕ) (f : (Fin 2 → ℝ) → ℝ) (lam : Fin N → ℝ) :
    symmAvg 2 N f lam = ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, f ![lam i, lam j] := by
  rw [symmAvg_apply]; congr 1
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ : Fin 2 ↦ Fin N) _
      (fun p : Fin N × Fin N ↦ f ![lam p.1, lam p.2])
      (fun ι ↦ by congr 1; ext a; fin_cases a <;> rfl),
    Fintype.sum_prod_type]

/-! ## Normalized Matrix Trace Examples -/

section MatrixTraceExamples

/-- Normalized product of spectral sums as a `tracialObservable` and as `symmAvg 2 N`. -/
theorem normalizedTestProd_eq_tracialObservable (f₁ f₂ : ℝ → ℝ) (N : ℕ) (lam : Fin N → ℝ) :
    (N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, f₁ (lam i)) * (∑ j : Fin N, f₂ (lam j))) =
      tracialObservable (fun v ↦ v 0 * v 1) (fun _ : Fin 2 ↦ (1 : ℕ))
        (fun i x ↦ if i = 0 then f₁ (x 0) else f₂ (x 0)) N lam ∧
    (N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, f₁ (lam i)) * (∑ j : Fin N, f₂ (lam j))) =
      symmAvg 2 N (fun x ↦ f₁ (x 0) * f₂ (x 1)) lam := by
  refine ⟨?_, ?_⟩
  · rw [tracialObservable_apply]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero, symmAvg_one]
    ring
  · rw [symmAvg_two_eq_sum, inv_pow]; simp [Finset.sum_mul_sum]

/-- Normalized Hermitian matrix power trace product `N⁻² Re Tr(H^p) Re Tr(H^q)`. -/
theorem normalizedTraceProd_eq_tracialObservable {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (p q : ℕ) :
    (N : ℝ)⁻¹ ^ 2 * ((H ^ p).trace.re * (H ^ q).trace.re) =
      tracialObservable (fun v ↦ v 0 * v 1) (fun _ : Fin 2 ↦ (1 : ℕ))
        (fun i x ↦ if i = 0 then x 0 ^ p else x 0 ^ q) N hH.eigenvalues ∧
    (N : ℝ)⁻¹ ^ 2 * ((H ^ p).trace.re * (H ^ q).trace.re) =
      symmAvg 2 N (fun x ↦ x 0 ^ p * x 1 ^ q) hH.eigenvalues := by
  have htr : ∀ k : ℕ, (H ^ k).trace.re = ∑ i : Fin N, hH.eigenvalues i ^ k := fun k ↦ by
    rw [hH.trace_pow_eq_sum_eigenvalues_pow k, Complex.re_sum]; norm_cast
  rw [htr p, htr q]
  exact normalizedTestProd_eq_tracialObservable (fun t ↦ t ^ p) (fun t ↦ t ^ q) N hH.eigenvalues

/-- Cubic-linear specialization `N⁻² Re Tr(H^3) Re Tr(H)`. -/
theorem normalizedTraceCubeMul_eq_tracialObservable {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) :
    (N : ℝ)⁻¹ ^ 2 * ((H ^ 3).trace.re * H.trace.re) =
      tracialObservable (fun v ↦ v 0 * v 1) (fun _ : Fin 2 ↦ (1 : ℕ))
        (fun i x ↦ if i = 0 then x 0 ^ 3 else x 0) N hH.eigenvalues ∧
    (N : ℝ)⁻¹ ^ 2 * ((H ^ 3).trace.re * H.trace.re) =
      symmAvg 2 N (fun x ↦ x 0 ^ 3 * x 1) hH.eigenvalues := by
  simpa using normalizedTraceProd_eq_tracialObservable hH 3 1

/-- Normalized commutator power trace `N⁻² Re Tr(D_H^k) = Sym_N((x - y)^k)(λ)`. -/
theorem normalizedFuzzyDiracPow_eq_symmAvg {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (k : ℕ) :
    (N : ℝ)⁻¹ ^ 2 *
        (LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) ((fuzzyDiracOp H ^ k).toLinearMap)).re =
      symmAvg 2 N (fun x ↦ (x 0 - x 1) ^ k) hH.eigenvalues := by
  have hpow : (fuzzyDiracOp H ^ k).toLinearMap = (fuzzyDiracOp H).toLinearMap ^ k := by
    induction k with
    | zero => ext X; simp
    | succ k ih => ext X; simp [pow_succ, ih]
  rw [hpow, trace_fuzzyDiracOp_pow hH k, symmAvg_two_eq_sum, inv_pow]
  simp only [Complex.re_sum, Complex.ofReal_re, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

/-- Normalized quadratic commutator trace `N⁻² Re Tr(D_H^2) = Sym_N((x - y)^2)(λ)`. -/
theorem normalizedFuzzyDiracSq_eq_symmAvg {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) :
    (N : ℝ)⁻¹ ^ 2 *
        (LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) ((fuzzyDiracOp H ^ 2).toLinearMap)).re =
      symmAvg 2 N (fun x ↦ (x 0 - x 1) ^ 2) hH.eigenvalues :=
  normalizedFuzzyDiracPow_eq_symmAvg hH 2

private theorem integral_pi_finOne_eq (μ : Measure ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∫ y : Fin 1 → ℝ, g (y 0) ∂(Measure.pi fun _ : Fin 1 ↦ μ) = ∫ t : ℝ, g t ∂μ := by
  have hmp := measurePreserving_funUnique μ (Fin 1)
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hg.aestronglyMeasurable)]; rfl

private theorem abs_avg_single_le {f : ℝ → ℝ} {B : ℝ} (hB : ∀ t, |f t| ≤ B) (hB0 : 0 ≤ B)
    (N : ℕ) (x : Fin N → ℝ) : |(N : ℝ)⁻¹ * ∑ i : Fin N, f (x i)| ≤ B := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hB0
  · rw [← symmAvg_one (fun y ↦ f (y 0)) x]
    exact ((abs_symmAvg_le 1 N _ x).trans
      (symmAvg_le_symmAvg (fun y ↦ hB (y 0)) x)).trans_eq (symmAvg_const (Or.inl hN) B x)

/-- Convergence of single-trace bounded continuous observables `⟨N⁻¹ ∑ f(λ_i)⟩ → ⟨f, μ_E⟩`. -/
theorem tendsto_normalizedTrace_single {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ M, ∀ t, |f t| ≤ M) :
    Tendsto (fun N : ℕ ↦
      ∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ i : Fin N, f (x i))
        ∂(eigenvalueMeasure β k U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop (𝓝 (∫ t : ℝ, f t ∂(equilibriumMeasure h : Measure ℝ))) := by
  obtain ⟨M, hM⟩ := hf_bdd; let M₀ := max M 0
  have hM₀ : ∀ t, |f t| ≤ M₀ := fun t ↦ (hM t).trans (le_max_left _ _)
  have ht := tendsto_tracialObservable_equilibriumMeasure h (m := fun _ : Fin 1 ↦ (1 : ℕ))
    (m_g := 0) (f := fun v ↦ v 0) (constituents := fun _ y ↦ f (y 0)) (g := fun _ ↦ M₀)
    measurable_const (fun _ ↦ le_max_right M 0)
    (fun r _ ↦ by simpa [← Real.exp_sum, Finset.sum_neg_distrib] using
      (integrable_prod_pi r fun _ ↦ integrable_exp_neg_u h).const_mul M₀)
    (fun N x ↦ by
      rw [symmAvg_const (Or.inr rfl), tracialObservable_apply, symmAvg_one]
      exact abs_avg_single_le hM₀ (le_max_right M 0) N x)
    (fun _ ↦ hf_cont.comp (continuous_apply 0)) (fun _ ↦ ⟨M₀, fun y ↦ hM₀ (y 0)⟩)
    (fun _ ↦ (continuous_apply 0).continuousAt)
  rw [integral_pi_finOne_eq (equilibriumMeasure h : Measure ℝ) hf_cont] at ht
  exact ht.congr fun N ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
    rw [tracialObservable_apply, symmAvg_one])

/-- Large-`N` factorization of normalized trace products for bounded continuous `f₁, f₂`. -/
theorem tendsto_normalizedTraceProd {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {f₁ f₂ : ℝ → ℝ}
    (hf₁_cont : Continuous f₁) (hf₁_bdd : ∃ M₁, ∀ t, |f₁ t| ≤ M₁)
    (hf₂_cont : Continuous f₂) (hf₂_bdd : ∃ M₂, ∀ t, |f₂ t| ≤ M₂) :
    Tendsto (fun N : ℕ ↦
      ∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ ^ 2 * ((∑ i : Fin N, f₁ (x i)) * (∑ j : Fin N, f₂ (x j))))
        ∂(eigenvalueMeasure β k U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop
      (𝓝 ((∫ t : ℝ, f₁ t ∂(equilibriumMeasure h : Measure ℝ)) *
        (∫ t : ℝ, f₂ t ∂(equilibriumMeasure h : Measure ℝ)))) := by
  obtain ⟨M₁, hM₁⟩ := hf₁_bdd; obtain ⟨M₂, hM₂⟩ := hf₂_bdd
  let B₁ := max M₁ 0; let B₂ := max M₂ 0
  have hB₁ : ∀ t, |f₁ t| ≤ B₁ := fun t ↦ (hM₁ t).trans (le_max_left _ _)
  have hB₂ : ∀ t, |f₂ t| ≤ B₂ := fun t ↦ (hM₂ t).trans (le_max_left _ _)
  let c : ∀ _ : Fin 2, (Fin 1 → ℝ) → ℝ := fun i x ↦ if i = 0 then f₁ (x 0) else f₂ (x 0)
  have ht := tendsto_tracialObservable_equilibriumMeasure h (m := fun _ : Fin 2 ↦ (1 : ℕ))
    (m_g := 0) (f := fun v ↦ v 0 * v 1) (constituents := c) (g := fun _ ↦ B₁ * B₂)
    measurable_const (fun _ ↦ mul_nonneg (le_max_right M₁ 0) (le_max_right M₂ 0))
    (fun r _ ↦ by simpa [← Real.exp_sum, Finset.sum_neg_distrib] using
      (integrable_prod_pi r fun _ ↦ integrable_exp_neg_u h).const_mul (B₁ * B₂))
    (fun N x ↦ by
      rw [symmAvg_const (Or.inr rfl), ← (normalizedTestProd_eq_tracialObservable f₁ f₂ N x).1]
      calc |(N : ℝ)⁻¹ ^ 2 * ((∑ i, f₁ (x i)) * (∑ j, f₂ (x j)))|
          = |(N : ℝ)⁻¹ * ∑ i, f₁ (x i)| * |(N : ℝ)⁻¹ * ∑ j, f₂ (x j)| := by
            rw [← abs_mul]; congr 1; ring
        _ ≤ B₁ * B₂ := mul_le_mul (abs_avg_single_le hB₁ (le_max_right M₁ 0) N x)
            (abs_avg_single_le hB₂ (le_max_right M₂ 0) N x) (abs_nonneg _) (le_max_right M₁ 0))
    (fun i ↦ by fin_cases i <;> [exact hf₁_cont.comp (continuous_apply 0);
      exact hf₂_cont.comp (continuous_apply 0)])
    (fun i ↦ by fin_cases i <;> [exact ⟨B₁, fun y ↦ hB₁ (y 0)⟩; exact ⟨B₂, fun y ↦ hB₂ (y 0)⟩])
    (fun _ ↦ ((continuous_apply 0).mul (continuous_apply 1)).continuousAt)
  have hlim :
      (∫ y : Fin 1 → ℝ, c 0 y ∂(Measure.pi fun _ : Fin 1 ↦ (equilibriumMeasure h : Measure ℝ))) *
        (∫ y : Fin 1 → ℝ, c 1 y ∂(Measure.pi fun _ : Fin 1 ↦ (equilibriumMeasure h : Measure ℝ))) =
      (∫ t : ℝ, f₁ t ∂(equilibriumMeasure h : Measure ℝ)) *
        (∫ t : ℝ, f₂ t ∂(equilibriumMeasure h : Measure ℝ)) := by
    simp only [c, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [integral_pi_finOne_eq _ hf₁_cont, integral_pi_finOne_eq _ hf₂_cont]
  rw [hlim] at ht
  exact ht.congr fun N ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only [c]; exact (normalizedTestProd_eq_tracialObservable f₁ f₂ N x).1.symm)

end MatrixTraceExamples

/-! ## Spectral Dimension and Variance as Tracial Observables -/

section SpectralObservables

/-- Numerator constituent `(m^2 + (x - y)^2) exp (-t (m^2 + (x - y)^2))`. -/
def spectralDimConstituentNum (m t : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  (m ^ 2 + (y 0 - y 1) ^ 2) * Real.exp (-t * (m ^ 2 + (y 0 - y 1) ^ 2))

theorem spectralDimConstituentNum_def :
    spectralDimConstituentNum = fun (m t : ℝ) (y : Fin 2 → ℝ) ↦
      (m ^ 2 + (y 0 - y 1) ^ 2) * Real.exp (-t * (m ^ 2 + (y 0 - y 1) ^ 2)) := by rfl

@[simp] theorem spectralDimConstituentNum_apply (m t : ℝ) (y : Fin 2 → ℝ) :
    spectralDimConstituentNum m t y =
      (m ^ 2 + (y 0 - y 1) ^ 2) * Real.exp (-t * (m ^ 2 + (y 0 - y 1) ^ 2)) := by rfl

/-- Denominator constituent `exp (-t (m^2 + (x - y)^2))`. -/
def spectralDimConstituentDen (m t : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  Real.exp (-t * (m ^ 2 + (y 0 - y 1) ^ 2))

theorem spectralDimConstituentDen_def :
    spectralDimConstituentDen = fun (m t : ℝ) (y : Fin 2 → ℝ) ↦
      Real.exp (-t * (m ^ 2 + (y 0 - y 1) ^ 2)) := by rfl

@[simp] theorem spectralDimConstituentDen_apply (m t : ℝ) (y : Fin 2 → ℝ) :
    spectralDimConstituentDen m t y = Real.exp (-t * (m ^ 2 + (y 0 - y 1) ^ 2)) := by rfl

/-- Fourth-moment constituent `(m^2 + (x - y)^2)^2 exp (-t (m^2 + (x - y)^2))`. -/
def spectralVarConstituentNum (m t : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  (m ^ 2 + (y 0 - y 1) ^ 2) ^ 2 * Real.exp (-t * (m ^ 2 + (y 0 - y 1) ^ 2))

theorem spectralVarConstituentNum_def :
    spectralVarConstituentNum = fun (m t : ℝ) (y : Fin 2 → ℝ) ↦
      (m ^ 2 + (y 0 - y 1) ^ 2) ^ 2 * Real.exp (-t * (m ^ 2 + (y 0 - y 1) ^ 2)) := by rfl

@[simp] theorem spectralVarConstituentNum_apply (m t : ℝ) (y : Fin 2 → ℝ) :
    spectralVarConstituentNum m t y =
      (m ^ 2 + (y 0 - y 1) ^ 2) ^ 2 * Real.exp (-t * (m ^ 2 + (y 0 - y 1) ^ 2)) := by rfl

/-- Outer rational map `(u, v) ↦ 2 t (u / v)` for `spectralDimTracial`. -/
def spectralDimOuter (t : ℝ) (v : Fin 2 → ℝ) : ℝ := 2 * t * (v 0 / v 1)

theorem spectralDimOuter_def :
    spectralDimOuter = fun (t : ℝ) (v : Fin 2 → ℝ) ↦ 2 * t * (v 0 / v 1) := by rfl

@[simp] theorem spectralDimOuter_apply (t : ℝ) (v : Fin 2 → ℝ) :
    spectralDimOuter t v = 2 * t * (v 0 / v 1) := by rfl

/-- Outer rational map `(u, v, w) ↦ 2 t^2 (w / v - (u / v)^2)` for `spectralVarTracial`. -/
def spectralVarOuter (t : ℝ) (v : Fin 3 → ℝ) : ℝ := 2 * t ^ 2 * (v 2 / v 1 - (v 0 / v 1) ^ 2)

theorem spectralVarOuter_def :
    spectralVarOuter = fun (t : ℝ) (v : Fin 3 → ℝ) ↦
      2 * t ^ 2 * (v 2 / v 1 - (v 0 / v 1) ^ 2) := by rfl

@[simp] theorem spectralVarOuter_apply (t : ℝ) (v : Fin 3 → ℝ) :
    spectralVarOuter t v = 2 * t ^ 2 * (v 2 / v 1 - (v 0 / v 1) ^ 2) := by rfl

/-- Constituent pair `(f₁, f₂)` for `spectralDimTracial`. -/
def spectralDimConstituents (m t : ℝ) : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  fun i ↦ if i = 0 then spectralDimConstituentNum m t else spectralDimConstituentDen m t

theorem spectralDimConstituents_def :
    spectralDimConstituents = fun (m t : ℝ) (i : Fin 2) ↦
      if i = 0 then spectralDimConstituentNum m t else spectralDimConstituentDen m t := by rfl

@[simp] theorem spectralDimConstituents_zero (m t : ℝ) :
    spectralDimConstituents m t 0 = spectralDimConstituentNum m t := by rfl

@[simp] theorem spectralDimConstituents_one (m t : ℝ) :
    spectralDimConstituents m t 1 = spectralDimConstituentDen m t := by rfl

/-- Constituent triple `(f₁, f₂, f₄)` for `spectralVarTracial`. -/
def spectralVarConstituents (m t : ℝ) : Fin 3 → (Fin 2 → ℝ) → ℝ :=
  fun i ↦ if i = 0 then spectralDimConstituentNum m t else
    if i = 1 then spectralDimConstituentDen m t else spectralVarConstituentNum m t

theorem spectralVarConstituents_def :
    spectralVarConstituents = fun (m t : ℝ) (i : Fin 3) ↦
      if i = 0 then spectralDimConstituentNum m t else
        if i = 1 then spectralDimConstituentDen m t else spectralVarConstituentNum m t := by rfl

@[simp] theorem spectralVarConstituents_zero (m t : ℝ) :
    spectralVarConstituents m t 0 = spectralDimConstituentNum m t := by rfl

@[simp] theorem spectralVarConstituents_one (m t : ℝ) :
    spectralVarConstituents m t 1 = spectralDimConstituentDen m t := by rfl

@[simp] theorem spectralVarConstituents_two (m t : ℝ) :
    spectralVarConstituents m t 2 = spectralVarConstituentNum m t := by rfl

/-- Spectral dimension `d_s(t)(λ)` written as a tracial observable. -/
def spectralDimTracial (m t : ℝ) (N : ℕ) (lam : Fin N → ℝ) : ℝ :=
  tracialObservable (spectralDimOuter t) (fun _ ↦ 2) (spectralDimConstituents m t) N lam

theorem spectralDimTracial_def :
    spectralDimTracial = fun (m t : ℝ) (N : ℕ) (lam : Fin N → ℝ) ↦
      tracialObservable (spectralDimOuter t) (fun _ ↦ 2)
        (spectralDimConstituents m t) N lam := by rfl

@[simp] theorem spectralDimTracial_apply (m t : ℝ) (N : ℕ) (lam : Fin N → ℝ) :
    spectralDimTracial m t N lam =
      tracialObservable (spectralDimOuter t) (fun _ ↦ 2)
        (spectralDimConstituents m t) N lam := by rfl

/-- Spectral variance `v_s(t)(λ)` written as a tracial observable. -/
def spectralVarTracial (m t : ℝ) (N : ℕ) (lam : Fin N → ℝ) : ℝ :=
  tracialObservable (spectralVarOuter t) (fun _ ↦ 2) (spectralVarConstituents m t) N lam

theorem spectralVarTracial_def :
    spectralVarTracial = fun (m t : ℝ) (N : ℕ) (lam : Fin N → ℝ) ↦
      tracialObservable (spectralVarOuter t) (fun _ ↦ 2)
        (spectralVarConstituents m t) N lam := by rfl

@[simp] theorem spectralVarTracial_apply (m t : ℝ) (N : ℕ) (lam : Fin N → ℝ) :
    spectralVarTracial m t N lam =
      tracialObservable (spectralVarOuter t) (fun _ ↦ 2)
        (spectralVarConstituents m t) N lam := by rfl

/-- Exact finite-`N` ratio formula for `spectralDimTracial` (`1 ≤ N`). -/
theorem spectralDimTracial_eq_sum_ratio (m t : ℝ) {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℝ) :
    spectralDimTracial m t N lam = 2 * t *
      ((∑ i : Fin N, ∑ j : Fin N,
          (m ^ 2 + (lam i - lam j) ^ 2) * Real.exp (-t * (m ^ 2 + (lam i - lam j) ^ 2))) /
        (∑ i : Fin N, ∑ j : Fin N, Real.exp (-t * (m ^ 2 + (lam i - lam j) ^ 2)))) := by
  have hN2 : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  rw [spectralDimTracial_apply, tracialObservable_apply, spectralDimOuter_apply,
    spectralDimConstituents_zero, spectralDimConstituents_one, symmAvg_two_eq_sum,
    symmAvg_two_eq_sum]
  simp only [spectralDimConstituentNum_apply, spectralDimConstituentDen_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [mul_div_mul_left _ _ (inv_ne_zero hN2)]

/-- Exact finite-`N` ratio formula for `spectralVarTracial` (`1 ≤ N`). -/
theorem spectralVarTracial_eq_sum_ratio (m t : ℝ) {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℝ) :
    spectralVarTracial m t N lam = 2 * t ^ 2 *
      ((∑ i : Fin N, ∑ j : Fin N,
          (m ^ 2 + (lam i - lam j) ^ 2) ^ 2 * Real.exp (-t * (m ^ 2 + (lam i - lam j) ^ 2))) /
        (∑ i : Fin N, ∑ j : Fin N, Real.exp (-t * (m ^ 2 + (lam i - lam j) ^ 2))) -
        ((∑ i : Fin N, ∑ j : Fin N,
          (m ^ 2 + (lam i - lam j) ^ 2) * Real.exp (-t * (m ^ 2 + (lam i - lam j) ^ 2))) /
        (∑ i : Fin N, ∑ j : Fin N, Real.exp (-t * (m ^ 2 + (lam i - lam j) ^ 2)))) ^ 2) := by
  have hN2 : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  rw [spectralVarTracial_apply, tracialObservable_apply, spectralVarOuter_apply,
    spectralVarConstituents_zero, spectralVarConstituents_one, spectralVarConstituents_two,
    symmAvg_two_eq_sum, symmAvg_two_eq_sum, symmAvg_two_eq_sum]
  simp only [spectralVarConstituentNum_apply, spectralDimConstituentNum_apply,
    spectralDimConstituentDen_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [mul_div_mul_left _ _ (inv_ne_zero hN2), mul_div_mul_left _ _ (inv_ne_zero hN2)]

/-- Finite-spectrum mass shift identity for spectral dimension (Section 4). -/
theorem finiteSpectrum_spectralDim_mass_shift {ι : Type*} [Fintype ι] [Nonempty ι]
    (α : ι → ℝ) (m t : ℝ) :
    2 * t * ((∑ x : ι, 2 * (m ^ 2 + α x ^ 2) * Real.exp (-t * (m ^ 2 + α x ^ 2))) /
        (∑ x : ι, 2 * Real.exp (-t * (m ^ 2 + α x ^ 2)))) =
      2 * t * (m ^ 2 + (∑ x : ι, α x ^ 2 * Real.exp (-t * α x ^ 2)) /
        (∑ x : ι, Real.exp (-t * α x ^ 2))) := by
  have hden_pos : 0 < ∑ x : ι, Real.exp (-t * α x ^ 2) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsplit_num : (∑ x : ι, 2 * (m ^ 2 + α x ^ 2) * Real.exp (-t * (m ^ 2 + α x ^ 2))) =
      2 * Real.exp (-t * m ^ 2) * (m ^ 2 * ∑ x : ι, Real.exp (-t * α x ^ 2) +
        ∑ x : ι, α x ^ 2 * Real.exp (-t * α x ^ 2)) := by
    simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.exp_add]; ring
  have hsplit_den : (∑ x : ι, 2 * Real.exp (-t * (m ^ 2 + α x ^ 2))) =
      2 * Real.exp (-t * m ^ 2) * ∑ x : ι, Real.exp (-t * α x ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_add, Real.exp_add]; ring
  rw [hsplit_num, hsplit_den, mul_div_mul_left _ _ (by positivity)]
  field_simp [hden_pos.ne']

/-- Mass shift identity `d_s^{(m)}(t)(λ) = 2 t m^2 + d_s^{(0)}(t)(λ)` (`1 ≤ N`). -/
theorem spectralDimTracial_mass_shift (m t : ℝ) {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℝ) :
    spectralDimTracial m t N lam = 2 * t * m ^ 2 + spectralDimTracial 0 t N lam := by
  have : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
  have hshift := finiteSpectrum_spectralDim_mass_shift
    (fun p : Fin N × Fin N ↦ lam p.1 - lam p.2) m t
  rw [spectralDimTracial_eq_sum_ratio m t hN lam, spectralDimTracial_eq_sum_ratio 0 t hN lam]
  simp_rw [← Fintype.sum_prod_type']
  have h2 :
      (∑ p : Fin N × Fin N, (m ^ 2 + (lam p.1 - lam p.2) ^ 2) *
          Real.exp (-t * (m ^ 2 + (lam p.1 - lam p.2) ^ 2))) /
        (∑ p : Fin N × Fin N, Real.exp (-t * (m ^ 2 + (lam p.1 - lam p.2) ^ 2))) =
      (∑ p : Fin N × Fin N, 2 * (m ^ 2 + (lam p.1 - lam p.2) ^ 2) *
          Real.exp (-t * (m ^ 2 + (lam p.1 - lam p.2) ^ 2))) /
        (∑ p : Fin N × Fin N, 2 * Real.exp (-t * (m ^ 2 + (lam p.1 - lam p.2) ^ 2))) := by
    rw [show (∑ p : Fin N × Fin N, 2 * (m ^ 2 + (lam p.1 - lam p.2) ^ 2) *
        Real.exp (-t * (m ^ 2 + (lam p.1 - lam p.2) ^ 2))) = 2 * ∑ p : Fin N × Fin N,
        (m ^ 2 + (lam p.1 - lam p.2) ^ 2) * Real.exp (-t * (m ^ 2 + (lam p.1 - lam p.2) ^ 2)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show (∑ p : Fin N × Fin N, 2 * Real.exp (-t * (m ^ 2 + (lam p.1 - lam p.2) ^ 2))) =
        2 * ∑ p : Fin N × Fin N, Real.exp (-t * (m ^ 2 + (lam p.1 - lam p.2) ^ 2)) by
      rw [← Finset.mul_sum], mul_div_mul_left _ _ two_ne_zero]
  rw [h2, hshift]; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add]; ring

/-- Mass invariance `v_s^{(m)}(t)(λ) = v_s^{(0)}(t)(λ)` (`1 ≤ N`). -/
theorem spectralVarTracial_mass_shift (m t : ℝ) {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℝ) :
    spectralVarTracial m t N lam = spectralVarTracial 0 t N lam := by
  let a : Fin N × Fin N → ℝ := fun p ↦ (lam p.1 - lam p.2) ^ 2
  let w : Fin N × Fin N → ℝ := fun p ↦ Real.exp (-t * a p)
  let c : ℝ := Real.exp (-t * m ^ 2)
  have hw_pos : 0 < ∑ p : Fin N × Fin N, w p :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
  have hw_split : ∀ p, Real.exp (-t * (m ^ 2 + a p)) = c * w p := fun p ↦ by
    dsimp [c, w]; rw [mul_add, Real.exp_add]
  rw [spectralVarTracial_eq_sum_ratio m t hN lam, spectralVarTracial_eq_sum_ratio 0 t hN lam]
  simp_rw [← Fintype.sum_prod_type', zero_pow (by norm_num : 2 ≠ 0), zero_add]
  have hs0 : ∑ p : Fin N × Fin N, Real.exp (-t * (m ^ 2 + a p)) = c * ∑ p, w p := by
    simp_rw [hw_split, ← Finset.mul_sum]
  have hs1 : ∑ p : Fin N × Fin N, (m ^ 2 + a p) * Real.exp (-t * (m ^ 2 + a p)) =
      c * (m ^ 2 * ∑ p, w p + ∑ p, a p * w p) := by
    simp_rw [hw_split, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : ∑ p : Fin N × Fin N, (m ^ 2 + a p) ^ 2 * Real.exp (-t * (m ^ 2 + a p)) =
      c * (m ^ 4 * ∑ p, w p + 2 * m ^ 2 * ∑ p, a p * w p + ∑ p, a p ^ 2 * w p) := by
    simp_rw [hw_split, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change 2 * t ^ 2 * ((∑ p, (m ^ 2 + a p) ^ 2 * Real.exp (-t * (m ^ 2 + a p))) /
      (∑ p, Real.exp (-t * (m ^ 2 + a p))) -
    ((∑ p, (m ^ 2 + a p) * Real.exp (-t * (m ^ 2 + a p))) /
      (∑ p, Real.exp (-t * (m ^ 2 + a p)))) ^ 2) =
    2 * t ^ 2 * ((∑ p, a p ^ 2 * w p) / (∑ p, w p) - ((∑ p, a p * w p) / (∑ p, w p)) ^ 2)
  rw [hs0, hs1, hs2, mul_div_mul_left _ _ (Real.exp_pos _).ne',
    mul_div_mul_left _ _ (Real.exp_pos _).ne']
  field_simp [hw_pos.ne']; ring

end SpectralObservables

/-! ## Denominator Positivity, Continuity, and Heat Kernel Equivalence -/

section PositivityAndHeatKernel

private theorem continuous_spectralDimConstituentNum (m t : ℝ) :
    Continuous (spectralDimConstituentNum m t) := by rw [spectralDimConstituentNum_def]; fun_prop

private theorem continuous_spectralDimConstituentDen (m t : ℝ) :
    Continuous (spectralDimConstituentDen m t) := by rw [spectralDimConstituentDen_def]; fun_prop

private theorem continuous_spectralVarConstituentNum (m t : ℝ) :
    Continuous (spectralVarConstituentNum m t) := by rw [spectralVarConstituentNum_def]; fun_prop

private theorem pow_mul_exp_neg_le {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) (k : ℕ) :
    u ^ k * Real.exp (-(c * u)) ≤ c⁻¹ ^ k * (k.factorial : ℝ) := by
  have hexp := Real.pow_div_factorial_le_exp (c * u) (mul_nonneg hc.le hu) k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(c * u))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  calc u ^ k * Real.exp (-(c * u))
      = (c⁻¹ ^ k * (k.factorial : ℝ)) * (((c * u) ^ k / (k.factorial : ℝ)) *
          Real.exp (-(c * u))) := by rw [mul_pow, inv_pow]; field_simp [hc.ne', hfac.ne']
    _ ≤ (c⁻¹ ^ k * (k.factorial : ℝ)) * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = c⁻¹ ^ k * (k.factorial : ℝ) := mul_one _

private theorem integral_pi_finTwo_eq_prod (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    ∫ y : Fin 2 → ℝ, g y ∂(Measure.pi fun _ : Fin 2 ↦ μ) =
      ∫ p : ℝ × ℝ, g ![p.1, p.2] ∂(μ.prod μ) := by
  have hmp := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ)
  have hg' : Continuous fun p : ℝ × ℝ ↦ g ![p.1, p.2] :=
    hg.comp (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hg'.aestronglyMeasurable)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; congr 1; ext i; fin_cases i <;> rfl)

/-- Uniform positive lower bound `1 / 4 * exp (-t * (m^2 + 4 * R^2)) ≤ ⟨f₂, ν⟩` for every
`ν : ProbabilityMeasure ℝ` and `0 ≤ t`. -/
theorem exists_pos_lower_bound_integral_exp_neg_sq (ν : ProbabilityMeasure ℝ) (m : ℝ) :
    ∃ R : ℝ, 0 < R ∧ (1 / 2 : ℝ≥0∞) ≤ (ν : Measure ℝ) (Set.Icc (-R) R) ∧
      ∀ {t : ℝ}, 0 ≤ t →
        1 / 4 * Real.exp (-t * (m ^ 2 + 4 * R ^ 2)) ≤
          ∫ p : ℝ × ℝ, spectralDimConstituentDen m t ![p.1, p.2]
            ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) := by
  have hmono : Monotone fun n : ℕ ↦ Set.Icc (-(n : ℝ)) (n : ℝ) := fun a b hab x hx ↦
    ⟨by linarith [Nat.cast_le (α := ℝ).mpr hab, hx.1], hx.2.trans (Nat.cast_le (α := ℝ).mpr hab)⟩
  have hunion : (⋃ n : ℕ, Set.Icc (-(n : ℝ)) (n : ℝ)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    exact ⟨Nat.ceil |x|, ⟨neg_le.mp ((neg_le_abs x).trans (Nat.le_ceil |x|)),
      (le_abs_self x).trans (Nat.le_ceil |x|)⟩⟩
  have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := (ν : Measure ℝ)) hmono
  rw [hunion, measure_univ] at htend
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (lt_mem_nhds (by norm_num :
    (1 / 2 : ℝ≥0∞) < 1)))
  let R : ℝ := (max N 1 : ℕ)
  have hNR : (ν : Measure ℝ) (Set.Icc (-(N : ℝ)) (N : ℝ)) ≤ (ν : Measure ℝ) (Set.Icc (-R) R) :=
    measure_mono (hmono (le_max_left N 1))
  refine ⟨R, by dsimp [R]; positivity, (hN N le_rfl).le.trans hNR, fun {t} ht ↦ ?_⟩
  let S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  let F : ℝ × ℝ → ℝ := fun p ↦ spectralDimConstituentDen m t ![p.1, p.2]
  have hF_int : Integrable F ((ν : Measure ℝ).prod (ν : Measure ℝ)) := by
    refine (integrable_const (1 : ℝ)).mono' ((continuous_spectralDimConstituentDen m t).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
      ).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [F]
    rw [spectralDimConstituentDen_apply, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity)
  have hset_le : ∫ _ in S, Real.exp (-t * (m ^ 2 + 4 * R ^ 2))
      ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) ≤
      ∫ p in S, F p ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) := by
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
      hF_int.integrableOn (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ ?_
    dsimp [F]; simp only [spectralDimConstituentDen_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr ht))
    have hdiff : |p.1 - p.2| ≤ 2 * R :=
      abs_le.mpr ⟨by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2, hp.2.1]⟩
    linarith [show (p.1 - p.2) ^ 2 ≤ (2 * R) ^ 2 by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2]
  have hS_ge : 1 / 4 * Real.exp (-t * (m ^ 2 + 4 * R ^ 2)) ≤
      ∫ _ in S, Real.exp (-t * (m ^ 2 + 4 * R ^ 2))
        ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    have hν_ge : 1 / 2 ≤ ((ν : Measure ℝ) (Set.Icc (-R) R)).toReal := by
      simpa using ENNReal.toReal_mono (measure_ne_top (ν : Measure ℝ) _)
        ((hN N le_rfl).le.trans hNR)
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  exact hS_ge.trans (hset_le.trans (setIntegral_le_integral hF_int
    (Eventually.of_forall fun p ↦ (Real.exp_pos _).le)))

/-- Positivity of `∫ y, spectralDimConstituentDen m t y ∂(ν × ν)` (`0 ≤ t`). -/
theorem integral_spectralDimConstituentDen_pos (ν : ProbabilityMeasure ℝ) (m : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    0 < ∫ p : ℝ × ℝ, spectralDimConstituentDen m t ![p.1, p.2]
      ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) := by
  obtain ⟨R, _, _, hle⟩ := exists_pos_lower_bound_integral_exp_neg_sq ν m
  exact lt_of_lt_of_le (by positivity) (hle ht)

/-- Continuity of `spectralDimOuter t` at `(⟨f₁, ν⟩, ⟨f₂, ν⟩)`. -/
theorem continuousAt_spectralDimOuter (ν : ProbabilityMeasure ℝ) (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (spectralDimOuter t)
      (fun i : Fin 2 ↦ ∫ y : Fin 2 → ℝ, spectralDimConstituents m t i y
        ∂(Measure.pi fun _ : Fin 2 ↦ (ν : Measure ℝ))) := by
  let x : Fin 2 → ℝ := fun i ↦ ∫ y : Fin 2 → ℝ, spectralDimConstituents m t i y
    ∂(Measure.pi fun _ : Fin 2 ↦ (ν : Measure ℝ))
  have hden : x 1 ≠ 0 := by
    dsimp [x]; rw [spectralDimConstituents_one,
      integral_pi_finTwo_eq_prod _ (continuous_spectralDimConstituentDen m t)]
    exact (integral_spectralDimConstituentDen_pos ν m ht).ne'
  rw [spectralDimOuter_def]; dsimp only
  exact ContinuousAt.mul continuousAt_const
    ((continuous_apply 0).continuousAt.div (continuous_apply 1).continuousAt hden)

/-- Continuity of `spectralVarOuter t` at `(⟨f₁, ν⟩, ⟨f₂, ν⟩, ⟨f₄, ν⟩)`. -/
theorem continuousAt_spectralVarOuter (ν : ProbabilityMeasure ℝ) (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (spectralVarOuter t)
      (fun i : Fin 3 ↦ ∫ y : Fin 2 → ℝ, spectralVarConstituents m t i y
        ∂(Measure.pi fun _ : Fin 2 ↦ (ν : Measure ℝ))) := by
  let x : Fin 3 → ℝ := fun i ↦ ∫ y : Fin 2 → ℝ, spectralVarConstituents m t i y
    ∂(Measure.pi fun _ : Fin 2 ↦ (ν : Measure ℝ))
  have hden : x 1 ≠ 0 := by
    dsimp [x]; rw [spectralVarConstituents_one,
      integral_pi_finTwo_eq_prod _ (continuous_spectralDimConstituentDen m t)]
    exact (integral_spectralDimConstituentDen_pos ν m ht).ne'
  have hx0 : ContinuousAt (fun v : Fin 3 → ℝ ↦ v 0) x := (continuous_apply 0).continuousAt
  have hx1 : ContinuousAt (fun v : Fin 3 → ℝ ↦ v 1) x := (continuous_apply 1).continuousAt
  have hx2 : ContinuousAt (fun v : Fin 3 → ℝ ↦ v 2) x := (continuous_apply 2).continuousAt
  rw [spectralVarOuter_def]; dsimp only
  exact ContinuousAt.mul continuousAt_const ((hx2.div hx1 hden).sub ((hx0.div hx1 hden).pow 2))

private theorem hasDerivAt_integral_pow_mul_exp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ p : ℝ × ℝ, (p.1 - p.2) ^ (2 * k) * Real.exp (-(s * (p.1 - p.2) ^ 2))
        ∂(μ.prod μ))
      (-(∫ p : ℝ × ℝ, (p.1 - p.2) ^ (2 * (k + 1)) * Real.exp (-(t * (p.1 - p.2) ^ 2))
        ∂(μ.prod μ))) t := by
  let F : ℝ → ℝ × ℝ → ℝ := fun s p ↦ (p.1 - p.2) ^ (2 * k) * Real.exp (-(s * (p.1 - p.2) ^ 2))
  let F' : ℝ → ℝ × ℝ → ℝ := fun s p ↦
    -((p.1 - p.2) ^ (2 * (k + 1)) * Real.exp (-(s * (p.1 - p.2) ^ 2)))
  have hF_int : Integrable (F t) (μ.prod μ) := by
    refine (integrable_const (t⁻¹ ^ k * (k.factorial : ℝ))).mono'
      (by fun_prop : Continuous (F t)).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [F]
    rw [abs_of_nonneg (mul_nonneg (Even.pow_nonneg (even_two_mul k) _) (Real.exp_pos _).le),
      pow_mul]
    exact pow_mul_exp_neg_le (sq_nonneg _) ht k
  have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith : t / 2 < t) (by linarith : t < 3 * t / 2))
    (Eventually.of_forall fun x ↦ (by fun_prop : Continuous (F x)).aestronglyMeasurable)
    hF_int (by fun_prop : Continuous (F' t)).aestronglyMeasurable
    (Eventually.of_forall fun p x hx ↦ by
      rw [Real.norm_eq_abs]; dsimp [F']
      rw [abs_neg, abs_of_nonneg (mul_nonneg (Even.pow_nonneg (even_two_mul (k + 1)) _)
        (Real.exp_pos _).le), pow_mul]
      have hmono := Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right hx.1.le (sq_nonneg (p.1 - p.2))))
      have h1 := (mul_le_mul_of_nonneg_left hmono
        (pow_nonneg (sq_nonneg (p.1 - p.2)) (k + 1))).trans
        (pow_mul_exp_neg_le (sq_nonneg _) (half_pos ht) (k + 1))
      rwa [inv_div] at h1)
    (integrable_const ((2 / t) ^ (k + 1) * ((k + 1).factorial : ℝ)))
    (Eventually.of_forall fun p x _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -(s * (p.1 - p.2) ^ 2)) (-((p.1 - p.2) ^ 2)) x :=
        ((hasDerivAt_id' x).mul_const ((p.1 - p.2) ^ 2)).neg.congr_deriv (by ring)
      refine (hd1.exp.const_mul ((p.1 - p.2) ^ (2 * k))).congr_deriv ?_
      dsimp [F']; rw [mul_add, pow_add]; ring)
  simpa [F, F', integral_neg] using hkey.2

/-- Exact ratio representation of `heatKernelSpectralDimension (ν : Measure ℝ) t` (`0 < t`). -/
theorem heatKernelSpectralDimension_eq_ratio (ν : ProbabilityMeasure ℝ) {t : ℝ} (ht : 0 < t) :
    heatKernelSpectralDimension (ν : Measure ℝ) t =
      2 * t *
        ((∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2)
            ∂((ν : Measure ℝ).prod (ν : Measure ℝ))) /
          measureHeatKernelDSq (ν : Measure ℝ) t) := by
  have hk_pos : 0 < measureHeatKernelDSq (ν : Measure ℝ) t := by
    simpa [measureHeatKernelDSq_apply] using integral_spectralDimConstituentDen_pos ν 0 ht.le
  have hd_k : HasDerivAt (measureHeatKernelDSq (ν : Measure ℝ))
      (-(∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2)
        ∂((ν : Measure ℝ).prod (ν : Measure ℝ)))) t := by
    simpa [measureHeatKernelDSq_def, neg_mul] using
      hasDerivAt_integral_pow_mul_exp (ν : Measure ℝ) 0 ht
  rw [heatKernelSpectralDimension_apply, (hd_k.log hk_pos.ne').deriv]; ring

/-- Exact ratio representation of `heatKernelSpectralVariance (ν : Measure ℝ) t` (`0 < t`). -/
theorem heatKernelSpectralVariance_eq_ratio (ν : ProbabilityMeasure ℝ) {t : ℝ} (ht : 0 < t) :
    heatKernelSpectralVariance (ν : Measure ℝ) t =
      2 * t ^ 2 *
        ((∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 * Real.exp (-t * (p.1 - p.2) ^ 2)
            ∂((ν : Measure ℝ).prod (ν : Measure ℝ))) /
          measureHeatKernelDSq (ν : Measure ℝ) t -
          ((∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2)
              ∂((ν : Measure ℝ).prod (ν : Measure ℝ))) /
            measureHeatKernelDSq (ν : Measure ℝ) t) ^ 2) := by
  let K := measureHeatKernelDSq (ν : Measure ℝ)
  let K₁ : ℝ → ℝ := fun s ↦
    ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (-s * (p.1 - p.2) ^ 2)
      ∂((ν : Measure ℝ).prod (ν : Measure ℝ))
  let K₂ : ℝ → ℝ := fun s ↦
    ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 * Real.exp (-s * (p.1 - p.2) ^ 2)
      ∂((ν : Measure ℝ).prod (ν : Measure ℝ))
  have hK_pos : ∀ {s : ℝ}, 0 < s → 0 < K s := fun {s} hs ↦ by
    simpa [K, measureHeatKernelDSq_apply] using integral_spectralDimConstituentDen_pos ν 0 hs.le
  have hd_K : ∀ {s : ℝ}, 0 < s → HasDerivAt K (-K₁ s) s := fun {s} hs ↦ by
    simpa [K, K₁, measureHeatKernelDSq_def, neg_mul] using
      hasDerivAt_integral_pow_mul_exp (ν : Measure ℝ) 0 hs
  have hd_K₁ : HasDerivAt (fun s ↦ -K₁ s) (K₂ t) t := by
    have hd : HasDerivAt K₁ (-K₂ t) t := by
      simpa [K₁, K₂, neg_mul] using hasDerivAt_integral_pow_mul_exp (ν : Measure ℝ) 1 ht
    exact hd.neg.congr_deriv (neg_neg _)
  have hev : (deriv fun s ↦ Real.log (K s)) =ᶠ[𝓝 t] fun s ↦ -K₁ s / K s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact ((hd_K hs).log (hK_pos hs).ne').deriv
  have hd_quot : HasDerivAt (fun s ↦ -K₁ s / K s) ((K₂ t * K t - K₁ t * K₁ t) / K t ^ 2) t :=
    (hd_K₁.div (hd_K ht) (hK_pos ht).ne').congr_deriv (by ring)
  rw [heatKernelSpectralVariance_apply]
  change 2 * t ^ 2 * deriv (deriv fun s ↦ Real.log (K s)) t =
    2 * t ^ 2 * (K₂ t / K t - (K₁ t / K t) ^ 2)
  rw [(hd_quot.congr_of_eventuallyEq hev).deriv]
  field_simp [(hK_pos ht).ne']

/-- Bridge linking `spectralDimTracial` to `heatKernelSpectralDimension` on
`empiricalMeasureOfFintype lam` (`[NeZero N]`, `0 < t`). -/
theorem spectralDimTracial_eq_heatKernelSpectralDimension (m : ℝ) {t : ℝ} (ht : 0 < t) {N : ℕ}
    [NeZero N] (lam : Fin N → ℝ) :
    spectralDimTracial m t N lam =
      2 * t * m ^ 2 +
        heatKernelSpectralDimension
          (TauCeti.Probability.empiricalMeasureOfFintype lam : Measure ℝ) t := by
  rw [spectralDimTracial_mass_shift m t (NeZero.pos N) lam,
    heatKernelSpectralDimension_eq_ratio (TauCeti.Probability.empiricalMeasureOfFintype lam) ht,
    spectralDimTracial_apply, tracialObservable_eq_integral, spectralDimOuter_apply,
    spectralDimConstituents_zero, spectralDimConstituents_one,
    integral_pi_finTwo_eq_prod _ (continuous_spectralDimConstituentNum 0 t),
    integral_pi_finTwo_eq_prod _ (continuous_spectralDimConstituentDen 0 t),
    measureHeatKernelDSq_apply]
  simp only [spectralDimConstituentNum_apply, spectralDimConstituentDen_apply,
    zero_pow (by norm_num : 2 ≠ 0), zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_mul]

/-- Bridge linking `spectralVarTracial` to `heatKernelSpectralVariance` on
`empiricalMeasureOfFintype lam` (`[NeZero N]`, `0 < t`). -/
theorem spectralVarTracial_eq_heatKernelSpectralVariance (m : ℝ) {t : ℝ} (ht : 0 < t) {N : ℕ}
    [NeZero N] (lam : Fin N → ℝ) :
    spectralVarTracial m t N lam =
      heatKernelSpectralVariance
        (TauCeti.Probability.empiricalMeasureOfFintype lam : Measure ℝ) t := by
  rw [spectralVarTracial_mass_shift m t (NeZero.pos N) lam,
    heatKernelSpectralVariance_eq_ratio (TauCeti.Probability.empiricalMeasureOfFintype lam) ht,
    spectralVarTracial_apply, tracialObservable_eq_integral, spectralVarOuter_apply,
    spectralVarConstituents_zero, spectralVarConstituents_one, spectralVarConstituents_two,
    integral_pi_finTwo_eq_prod _ (continuous_spectralDimConstituentNum 0 t),
    integral_pi_finTwo_eq_prod _ (continuous_spectralDimConstituentDen 0 t),
    integral_pi_finTwo_eq_prod _ (continuous_spectralVarConstituentNum 0 t),
    measureHeatKernelDSq_apply]
  simp only [spectralVarConstituentNum_apply, spectralDimConstituentNum_apply,
    spectralDimConstituentDen_apply, zero_pow (by norm_num : 2 ≠ 0), zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul]
  simp_rw [← pow_mul]

end PositivityAndHeatKernel

/-! ## Chebyshev Covariance Bounds and Normalization Counterexample -/

section ChebyshevBoundsAndErratum

private theorem antivary_ratio_le {ι : Type*} [Fintype ι] [Nonempty ι] (w f : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hanti : Antivary w f) :
    (∑ i : ι, f i * w i) / (∑ i : ι, w i) ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i := by
  have hden : 0 < ∑ i : ι, w i := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcheb : (Fintype.card ι : ℝ) * ∑ i : ι, w i * f i ≤ (∑ i : ι, w i) * ∑ i : ι, f i := by
    simpa [nsmul_eq_mul] using hanti.card_mul_sum_le_sum_mul_sum
  have hcomm : ∑ i : ι, f i * w i = ∑ i : ι, w i * f i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [div_le_iff₀ hden]
  calc ∑ i, f i * w i = (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * ∑ i, w i * f i) := by
        rw [hcomm]; field_simp [hcard.ne']
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ((∑ i, w i) * ∑ i, f i) :=
        mul_le_mul_of_nonneg_left hcheb (by positivity)
    _ = (Fintype.card ι : ℝ)⁻¹ * (∑ i, f i) * ∑ i, w i := by ring

/-- Chebyshev covariance upper bound for `spectralDimTracial` (`0 ≤ t`). -/
theorem spectralDimTracial_abs_le_symmAvg (m : ℝ) {t : ℝ} (ht : 0 ≤ t) (N : ℕ)
    (lam : Fin N → ℝ) :
    |spectralDimTracial m t N lam| ≤
      symmAvg 2 N (fun y ↦ 2 * t * (m ^ 2 + (y 0 - y 1) ^ 2)) lam := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [spectralDimTracial_apply, symmAvg_apply]
  · have : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
    let a : Fin N × Fin N → ℝ := fun p ↦ m ^ 2 + (lam p.1 - lam p.2) ^ 2
    let w : Fin N × Fin N → ℝ := fun p ↦ Real.exp (-t * a p)
    have hden_pos : 0 < ∑ p : Fin N × Fin N, w p :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hratio := antivary_ratio_le w a (fun _ ↦ Real.exp_pos _)
      (fun _ _ hpq ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpq.le (neg_nonpos.mpr ht)))
    simp only [Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow] at hratio
    have hval : spectralDimTracial m t N lam =
        2 * t * ((∑ p : Fin N × Fin N, a p * w p) / ∑ p : Fin N × Fin N, w p) := by
      rw [spectralDimTracial_eq_sum_ratio m t hN lam]; simp_rw [← Fintype.sum_prod_type']; rfl
    have hrhs : symmAvg 2 N (fun y ↦ 2 * t * (m ^ 2 + (y 0 - y 1) ^ 2)) lam =
        2 * t * (((N : ℝ) ^ 2)⁻¹ * ∑ p : Fin N × Fin N, a p) := by
      rw [symmAvg_two_eq_sum]; simp_rw [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ← Fintype.sum_prod_type', ← Finset.mul_sum]; dsimp [a]; ring
    rw [hval, abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun p _ ↦
      mul_nonneg (by dsimp [a]; positivity) (Real.exp_pos _).le) hden_pos.le)), hrhs]
    exact mul_le_mul_of_nonneg_left hratio (by positivity)

/-- Chebyshev covariance upper bound for `spectralVarTracial` (`0 ≤ t`). -/
theorem spectralVarTracial_abs_le_symmAvg (m : ℝ) {t : ℝ} (ht : 0 ≤ t) (N : ℕ)
    (lam : Fin N → ℝ) :
    |spectralVarTracial m t N lam| ≤
      symmAvg 2 N (fun y ↦ 2 * t ^ 2 * (m ^ 2 + (y 0 - y 1) ^ 2) ^ 2) lam := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [spectralVarTracial_apply, symmAvg_apply]
  · have : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
    let a : Fin N × Fin N → ℝ := fun p ↦ m ^ 2 + (lam p.1 - lam p.2) ^ 2
    let w : Fin N × Fin N → ℝ := fun p ↦ Real.exp (-t * a p)
    let μ : ℝ := (∑ p : Fin N × Fin N, a p * w p) / (∑ p : Fin N × Fin N, w p)
    have hden_pos : 0 < ∑ p : Fin N × Fin N, w p :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hvar_nn : 0 ≤ (∑ p : Fin N × Fin N, a p ^ 2 * w p) / (∑ p : Fin N × Fin N, w p) -
        μ ^ 2 := by
      have h0 : 0 ≤ ∑ p : Fin N × Fin N, (a p - μ) ^ 2 * w p :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      have hterm : ∀ p : Fin N × Fin N,
          (a p - μ) ^ 2 * w p = a p ^ 2 * w p - 2 * μ * (a p * w p) + μ ^ 2 * w p := fun p ↦ by
        ring
      have hid : ∑ p : Fin N × Fin N, (a p - μ) ^ 2 * w p =
          (∑ p, w p) * ((∑ p, a p ^ 2 * w p) / (∑ p, w p) - μ ^ 2) := by
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp [μ]; field_simp [hden_pos.ne']; ring
      exact nonneg_of_mul_nonneg_right (hid ▸ h0) hden_pos
    have hratio := antivary_ratio_le w (fun p ↦ a p ^ 2) (fun _ ↦ Real.exp_pos _)
      (fun p q hpq ↦ by
        have hlt : a p < a q := by
          by_contra hle; push Not at hle
          exact hpq.not_ge (pow_le_pow_left₀ (by dsimp [a]; positivity) hle 2)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlt.le (neg_nonpos.mpr ht)))
    simp only [Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow] at hratio
    have hval : spectralVarTracial m t N lam =
        2 * t ^ 2 * ((∑ p : Fin N × Fin N, a p ^ 2 * w p) / ∑ p : Fin N × Fin N, w p - μ ^ 2) := by
      rw [spectralVarTracial_eq_sum_ratio m t hN lam]; simp_rw [← Fintype.sum_prod_type']; rfl
    have hrhs : symmAvg 2 N (fun y ↦ 2 * t ^ 2 * (m ^ 2 + (y 0 - y 1) ^ 2) ^ 2) lam =
        2 * t ^ 2 * (((N : ℝ) ^ 2)⁻¹ * ∑ p : Fin N × Fin N, a p ^ 2) := by
      rw [symmAvg_two_eq_sum]; simp_rw [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ← Fintype.sum_prod_type', ← Finset.mul_sum]; dsimp [a]; ring
    rw [hval, abs_of_nonneg (mul_nonneg (by positivity) hvar_nn), hrhs]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg μ]) (by positivity)

/-- Sharp repaired identity for the spectral dimension majorant with `N⁻²` restored. -/
theorem sum_spectralDimMajorant_eq_symmAvg (m t : ℝ) (N : ℕ) (lam : Fin N → ℝ) :
    2 * t * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (m ^ 2 + (lam i - lam j) ^ 2) =
      symmAvg 2 N (fun y ↦ 2 * t * (m ^ 2 + (y 0 - y 1) ^ 2)) lam := by
  rw [symmAvg_two_eq_sum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← Finset.mul_sum]
  ring

/-- Counterexample witness for the unnormalized majorant sum (`8 ≠ 2` at `N = 2, m = 1, t = 1,`
`lam = 0`). -/
theorem erratum_spectralDim_sum_missing_inv_N_sq :
    let lam : Fin 2 → ℝ := fun _ ↦ 0
    (2 * (1 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, ((1 : ℝ) ^ 2 + (lam i - lam j) ^ 2)) = 8 ∧
      symmAvg 2 2 (fun y : Fin 2 → ℝ ↦ 2 * (1 : ℝ) * ((1 : ℝ) ^ 2 + (y 0 - y 1) ^ 2)) lam = 2 ∧
      (2 * (1 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, ((1 : ℝ) ^ 2 + (lam i - lam j) ^ 2)) ≠
        symmAvg 2 2 (fun y : Fin 2 → ℝ ↦ 2 * (1 : ℝ) * ((1 : ℝ) ^ 2 + (y 0 - y 1) ^ 2)) lam := by
  intro lam; rw [symmAvg_two_eq_sum]
  simp only [lam, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

end ChebyshevBoundsAndErratum

/-! ## Large-`N` Convergence of Spectral Dimension and Spectral Variance -/

section MainConvergence

private theorem integrable_fermionic_majorant_deg {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4)
    (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a)
    (C : ℝ) (hC : 0 ≤ C) {g : (Fin 2 → ℝ) → ℝ} (hg_m : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    {p : ℕ} (hg_le : ∀ y : Fin 2 → ℝ, g y ≤ C * (1 + (y 0 ^ 2 + y 1 ^ 2) ^ p))
    (r : ℕ) (τ : Fin 2 → Fin r) :
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    Integrable (fun z : Fin r → ℝ ↦ g (z ∘ τ) * Real.exp (-∑ j : Fin r, h.u (z j))) volume := by
  intro h
  have h0 := integrable_pow_mul_exp_neg_u_fermionic hβ hg4 g2 hβ2 hm ha r 0
  have hp := integrable_pow_mul_exp_neg_u_fermionic hβ hg4 g2 hβ2 hm ha r p
  refine ((h0.add (hp.const_mul ((2 : ℝ) ^ p))).const_mul C).mono'
    ((hg_m.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (τ i))).mul
      (Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ ↦
        h.continuous_u.measurable.comp (measurable_pi_apply j)).neg)).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn _) (Real.exp_pos _).le)]
  let S : ℝ := ∑ j : Fin r, z j ^ 2
  have hz0 : z (τ 0) ^ 2 ≤ S := Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have hz1 : z (τ 1) ^ 2 ≤ S := Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have hpow : (z (τ 0) ^ 2 + z (τ 1) ^ 2) ^ p ≤ (2 : ℝ) ^ p * S ^ p :=
    (pow_le_pow_left₀ (by positivity) (by linarith) p).trans_eq (mul_pow _ _ _)
  have hpt : g (z ∘ τ) ≤ C * (1 + (2 : ℝ) ^ p * S ^ p) :=
    (hg_le (z ∘ τ)).trans (mul_le_mul_of_nonneg_left (add_le_add_right hpow 1) hC)
  calc g (z ∘ τ) * Real.exp (-∑ j : Fin r, h.u (z j))
      ≤ C * (1 + (2 : ℝ) ^ p * S ^ p) * Real.exp (-∑ j : Fin r, h.u (z j)) :=
        mul_le_mul_of_nonneg_right hpt (Real.exp_pos _).le
    _ = C * ((S ^ 0 * Real.exp (-∑ j : Fin r, h.u (z j))) +
          (2 : ℝ) ^ p * (S ^ p * Real.exp (-∑ j : Fin r, h.u (z j)))) := by rw [pow_zero]; ring

private theorem integrable_pow_diff_mul_exp (μ : ProbabilityMeasure ℝ) {t : ℝ} (ht : 0 < t)
    (k : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (2 * k) * Real.exp (-t * (p.1 - p.2) ^ 2))
      ((μ : Measure ℝ).prod (μ : Measure ℝ)) := by
  refine (integrable_const (t⁻¹ ^ k * (k.factorial : ℝ))).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Even.pow_nonneg (even_two_mul k) _) (Real.exp_pos _).le),
    pow_mul, neg_mul]
  exact pow_mul_exp_neg_le (sq_nonneg _) ht k

private theorem spectralMoments_eq_prod_integrals (μ : ProbabilityMeasure ℝ) (m : ℝ) {t : ℝ}
    (ht : 0 < t) :
    (∫ p : ℝ × ℝ, (m ^ 2 + (p.1 - p.2) ^ 2) * Real.exp (-t * (m ^ 2 + (p.1 - p.2) ^ 2))
        ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) /
      (∫ p : ℝ × ℝ, Real.exp (-t * (m ^ 2 + (p.1 - p.2) ^ 2))
        ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) =
      m ^ 2 +
        (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2)
          ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) / measureHeatKernelDSq (μ : Measure ℝ) t ∧
    (∫ p : ℝ × ℝ, (m ^ 2 + (p.1 - p.2) ^ 2) ^ 2 * Real.exp (-t * (m ^ 2 + (p.1 - p.2) ^ 2))
        ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) /
      (∫ p : ℝ × ℝ, Real.exp (-t * (m ^ 2 + (p.1 - p.2) ^ 2))
        ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) -
      ((∫ p : ℝ × ℝ, (m ^ 2 + (p.1 - p.2) ^ 2) * Real.exp (-t * (m ^ 2 + (p.1 - p.2) ^ 2))
          ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) /
        (∫ p : ℝ × ℝ, Real.exp (-t * (m ^ 2 + (p.1 - p.2) ^ 2))
          ∂((μ : Measure ℝ).prod (μ : Measure ℝ)))) ^ 2 =
      (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 * Real.exp (-t * (p.1 - p.2) ^ 2)
          ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) / measureHeatKernelDSq (μ : Measure ℝ) t -
        ((∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2)
            ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) /
          measureHeatKernelDSq (μ : Measure ℝ) t) ^ 2 := by
  let c : ℝ := Real.exp (-t * m ^ 2)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  have hden_pos : 0 < measureHeatKernelDSq (μ : Measure ℝ) t := by
    simpa [measureHeatKernelDSq_apply] using integral_spectralDimConstituentDen_pos μ 0 ht.le
  have hint0 := integrable_pow_diff_mul_exp μ ht 0
  have hint1 := integrable_pow_diff_mul_exp μ ht 1
  have hint2 := integrable_pow_diff_mul_exp μ ht 2
  simp only [mul_zero, pow_zero, one_mul, mul_one] at hint0 hint1
  rw [show (2 * 2 : ℕ) = 4 from rfl] at hint2
  let I₀ := measureHeatKernelDSq (μ : Measure ℝ) t
  let I₁ := ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2)
    ∂((μ : Measure ℝ).prod (μ : Measure ℝ))
  let I₂ := ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 * Real.exp (-t * (p.1 - p.2) ^ 2)
    ∂((μ : Measure ℝ).prod (μ : Measure ℝ))
  have h0 : (∫ p : ℝ × ℝ, Real.exp (-t * (m ^ 2 + (p.1 - p.2) ^ 2))
      ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) = c * I₀ := by
    rw [show I₀ = _ from measureHeatKernelDSq_apply _ _, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp [c]; rw [mul_add, Real.exp_add]; simp_rw [neg_mul])
  have h1 : (∫ p : ℝ × ℝ, (m ^ 2 + (p.1 - p.2) ^ 2) * Real.exp (-t * (m ^ 2 + (p.1 - p.2) ^ 2))
      ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) = c * (m ^ 2 * I₀ + I₁) := by
    have heq : (fun p : ℝ × ℝ ↦
        (m ^ 2 + (p.1 - p.2) ^ 2) * Real.exp (-t * (m ^ 2 + (p.1 - p.2) ^ 2))) = fun p ↦
        c * (m ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2)) +
          c * ((p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2)) := by
      ext p; dsimp [c]; rw [mul_add, Real.exp_add]; ring
    rw [heq, integral_add ((hint0.const_mul (m ^ 2)).const_mul c) (hint1.const_mul c)]
    dsimp [I₀, I₁]; rw [measureHeatKernelDSq_apply]; simp_rw [integral_const_mul, neg_mul]; ring
  have h2 : (∫ p : ℝ × ℝ, (m ^ 2 + (p.1 - p.2) ^ 2) ^ 2 *
      Real.exp (-t * (m ^ 2 + (p.1 - p.2) ^ 2)) ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) =
      c * (m ^ 4 * I₀ + 2 * m ^ 2 * I₁ + I₂) := by
    have heq : (fun p : ℝ × ℝ ↦
        (m ^ 2 + (p.1 - p.2) ^ 2) ^ 2 * Real.exp (-t * (m ^ 2 + (p.1 - p.2) ^ 2))) = fun p ↦
        (c * (m ^ 4 * Real.exp (-t * (p.1 - p.2) ^ 2)) +
          c * (2 * m ^ 2 * ((p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2)))) +
          c * ((p.1 - p.2) ^ 4 * Real.exp (-t * (p.1 - p.2) ^ 2)) := by
      ext p; dsimp [c]; rw [mul_add, Real.exp_add]; ring
    have ha : Integrable (fun p : ℝ × ℝ ↦ c * (m ^ 4 * Real.exp (-t * (p.1 - p.2) ^ 2)))
        ((μ : Measure ℝ).prod (μ : Measure ℝ)) := (hint0.const_mul (m ^ 4)).const_mul c
    have hb : Integrable (fun p : ℝ × ℝ ↦
        c * (2 * m ^ 2 * ((p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2))))
        ((μ : Measure ℝ).prod (μ : Measure ℝ)) := (hint1.const_mul (2 * m ^ 2)).const_mul c
    have hab : Integrable (fun p : ℝ × ℝ ↦
        c * (m ^ 4 * Real.exp (-t * (p.1 - p.2) ^ 2)) +
          c * (2 * m ^ 2 * ((p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2))))
        ((μ : Measure ℝ).prod (μ : Measure ℝ)) := ha.add hb
    rw [heq, integral_add hab (hint2.const_mul c), integral_add ha hb]
    dsimp [I₀, I₁, I₂]; rw [measureHeatKernelDSq_apply]; simp_rw [integral_const_mul, neg_mul]; ring
  rw [h0, h1, h2, mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc]
  change (m ^ 2 * I₀ + I₁) / I₀ = m ^ 2 + I₁ / I₀ ∧
    (m ^ 4 * I₀ + 2 * m ^ 2 * I₁ + I₂) / I₀ - ((m ^ 2 * I₀ + I₁) / I₀) ^ 2 =
      I₂ / I₀ - (I₁ / I₀) ^ 2
  have hI0 : I₀ ≠ 0 := hden_pos.ne'
  clear_value I₀ I₁ I₂
  exact ⟨by rw [add_div, mul_div_cancel_right₀ _ hI0], by field_simp [hI0]; ring⟩

/-- Uniform bound `|spectralDimConstituentNum m t y| ≤ t⁻¹` (`0 < t`). -/
theorem spectralDimConstituentNum_abs_le {m t : ℝ} (ht : 0 < t) (y : Fin 2 → ℝ) :
    |spectralDimConstituentNum m t y| ≤ t⁻¹ := by
  rw [spectralDimConstituentNum_apply, abs_of_nonneg (by positivity)]
  simpa using pow_mul_exp_neg_le (by positivity : 0 ≤ m ^ 2 + (y 0 - y 1) ^ 2) ht 1

/-- Uniform bound `|spectralDimConstituentDen m t y| ≤ 1` (`0 ≤ t`). -/
theorem spectralDimConstituentDen_abs_le {m t : ℝ} (ht : 0 ≤ t) (y : Fin 2 → ℝ) :
    |spectralDimConstituentDen m t y| ≤ 1 := by
  rw [spectralDimConstituentDen_apply, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity)

/-- Uniform bound `|spectralVarConstituentNum m t y| ≤ 2 * t⁻¹ ^ 2` (`0 < t`). -/
theorem spectralVarConstituentNum_abs_le {m t : ℝ} (ht : 0 < t) (y : Fin 2 → ℝ) :
    |spectralVarConstituentNum m t y| ≤ 2 * t⁻¹ ^ 2 := by
  rw [spectralVarConstituentNum_apply, abs_of_nonneg (by positivity)]
  have h := pow_mul_exp_neg_le (by positivity : 0 ≤ m ^ 2 + (y 0 - y 1) ^ 2) ht 2
  simpa only [Nat.factorial_two, Nat.cast_ofNat, mul_comm _ (2 : ℝ), neg_mul] using h

/-- Large-`N` convergence of `spectralDimTracial m_obs t` to the equilibrium-measure ratio
`2 t m_obs^2 + 2 t (∫ (x - y)^2 e^{-t(x-y)^2} / k_{D^2}(t))` (`0 < t`). -/
theorem tendsto_spectralDimTracial_equilibriumMeasure_of_mass {β g4 : ℝ} (hβ : 0 < β)
    (hg4 : 0 < g4) (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a)
    (m_obs : ℝ) {t : ℝ} (ht : 0 < t) :
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    Tendsto (fun N : ℕ ↦
      ∫ x : Fin N → ℝ, spectralDimTracial m_obs t N x
        ∂(eigenvalueMeasure β _ _ N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop
      (𝓝 (2 * t * m_obs ^ 2 + 2 * t *
        ((∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2)
            ∂((equilibriumMeasure h : Measure ℝ).prod (equilibriumMeasure h : Measure ℝ))) /
          measureHeatKernelDSq (equilibriumMeasure h : Measure ℝ) t))) := by
  intro h
  let g : (Fin 2 → ℝ) → ℝ := fun y ↦ 2 * t * (m_obs ^ 2 + (y 0 - y 1) ^ 2)
  let C : ℝ := 2 * t * max (m_obs ^ 2) 2
  have hg_le : ∀ y : Fin 2 → ℝ, g y ≤ C * (1 + (y 0 ^ 2 + y 1 ^ 2) ^ 1) := fun y ↦ by
    have hsq : (y 0 - y 1) ^ 2 ≤ 2 * (y 0 ^ 2 + y 1 ^ 2) := by nlinarith [sq_nonneg (y 0 + y 1)]
    have hm_le : m_obs ^ 2 ≤ max (m_obs ^ 2) 2 := le_max_left _ _
    have h2_le : (2 : ℝ) ≤ max (m_obs ^ 2) 2 := le_max_right _ _
    have hpoly : m_obs ^ 2 + (y 0 - y 1) ^ 2 ≤
        max (m_obs ^ 2) 2 * (1 + (y 0 ^ 2 + y 1 ^ 2) ^ 1) := by
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    exact (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq (by dsimp [C]; ring)
  have htend := tendsto_tracialObservable_equilibriumMeasure h (m_g := 2) (g := g)
    (by dsimp [g]; fun_prop : Continuous g).measurable (fun y ↦ by dsimp [g]; positivity)
    (fun r τ ↦ integrable_fermionic_majorant_deg hβ hg4 g2 hβ2 hm ha C (by dsimp [C]; positivity)
      (by dsimp [g]; fun_prop : Continuous g).measurable (fun y ↦ by dsimp [g]; positivity)
      hg_le r τ)
    (fun N x ↦ spectralDimTracial_abs_le_symmAvg m_obs ht.le N x)
    (fun i ↦ by fin_cases i <;> [exact continuous_spectralDimConstituentNum _ _;
      exact continuous_spectralDimConstituentDen _ _])
    (fun i ↦ by fin_cases i <;> [exact ⟨t⁻¹, spectralDimConstituentNum_abs_le ht⟩;
      exact ⟨1, spectralDimConstituentDen_abs_le ht.le⟩])
    (fun ν ↦ continuousAt_spectralDimOuter ν m_obs ht.le)
  have hlim :
      spectralDimOuter t
        (fun i : Fin 2 ↦ ∫ y : Fin 2 → ℝ, spectralDimConstituents m_obs t i y
          ∂(Measure.pi fun _ : Fin 2 ↦ (equilibriumMeasure h : Measure ℝ))) =
      2 * t * m_obs ^ 2 + 2 * t *
        ((∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2)
            ∂((equilibriumMeasure h : Measure ℝ).prod (equilibriumMeasure h : Measure ℝ))) /
          measureHeatKernelDSq (equilibriumMeasure h : Measure ℝ) t) := by
    rw [spectralDimOuter_apply, spectralDimConstituents_zero, spectralDimConstituents_one,
      integral_pi_finTwo_eq_prod _ (continuous_spectralDimConstituentNum m_obs t),
      integral_pi_finTwo_eq_prod _ (continuous_spectralDimConstituentDen m_obs t)]
    simp only [spectralDimConstituentNum_apply, spectralDimConstituentDen_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [(spectralMoments_eq_prod_integrals (equilibriumMeasure h) m_obs ht).1]; ring
  rw [hlim] at htend
  exact htend.congr fun N ↦ integral_congr_ae (Eventually.of_forall fun x ↦
    (spectralDimTracial_apply m_obs t N x).symm)

/-- Large-`N` convergence of `spectralDimTracial m t` to `2 t m^2 + heatKernelSpectralDimension`. -/
theorem tendsto_spectralDimTracial_equilibriumMeasure {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4)
    (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) {t : ℝ}
    (ht : 0 < t) :
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    Tendsto (fun N : ℕ ↦
      ∫ x : Fin N → ℝ, spectralDimTracial m t N x
        ∂(eigenvalueMeasure β _ _ N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop
      (𝓝 (2 * t * m ^ 2 + heatKernelSpectralDimension (equilibriumMeasure h : Measure ℝ) t)) := by
  intro h
  have htend := tendsto_spectralDimTracial_equilibriumMeasure_of_mass hβ hg4 g2 hβ2 hm ha m ht
  dsimp only at htend
  rwa [← heatKernelSpectralDimension_eq_ratio (equilibriumMeasure h) ht] at htend

/-- Large-`N` convergence of the massless fuzzy Dirac spectral dimension `d_s^{(0)}(t)` to
`heatKernelSpectralDimension (equilibriumMeasure h) t`. -/
theorem tendsto_fuzzySpectralDimTracial_equilibriumMeasure {β g4 : ℝ} (hβ : 0 < β)
    (hg4 : 0 < g4) (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) :
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    Tendsto (fun N : ℕ ↦
      ∫ x : Fin N → ℝ, spectralDimTracial 0 t N x
        ∂(eigenvalueMeasure β _ _ N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop (𝓝 (heatKernelSpectralDimension (equilibriumMeasure h : Measure ℝ) t)) := by
  intro h
  have htend := tendsto_spectralDimTracial_equilibriumMeasure_of_mass hβ hg4 g2 hβ2 hm ha 0 ht
  dsimp only at htend
  rw [← heatKernelSpectralDimension_eq_ratio (equilibriumMeasure h) ht] at htend
  simpa using htend

/-- Large-`N` convergence of `spectralVarTracial m_obs t` to
`heatKernelSpectralVariance (equilibriumMeasure h) t` for any mass `m_obs : ℝ` and `0 < t`. -/
theorem tendsto_spectralVarTracial_equilibriumMeasure_of_mass {β g4 : ℝ} (hβ : 0 < β)
    (hg4 : 0 < g4) (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a)
    (m_obs : ℝ) {t : ℝ} (ht : 0 < t) :
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    Tendsto (fun N : ℕ ↦
      ∫ x : Fin N → ℝ, spectralVarTracial m_obs t N x
        ∂(eigenvalueMeasure β _ _ N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop (𝓝 (heatKernelSpectralVariance (equilibriumMeasure h : Measure ℝ) t)) := by
  intro h
  let g : (Fin 2 → ℝ) → ℝ := fun y ↦ 2 * t ^ 2 * (m_obs ^ 2 + (y 0 - y 1) ^ 2) ^ 2
  let C : ℝ := 2 * t ^ 2 * max (2 * m_obs ^ 4) 8
  have hg_le : ∀ y : Fin 2 → ℝ, g y ≤ C * (1 + (y 0 ^ 2 + y 1 ^ 2) ^ 2) := fun y ↦ by
    have hsq1 : (y 0 - y 1) ^ 2 ≤ 2 * (y 0 ^ 2 + y 1 ^ 2) := by nlinarith [sq_nonneg (y 0 + y 1)]
    have hsq2 : (y 0 - y 1) ^ 4 ≤ 4 * (y 0 ^ 2 + y 1 ^ 2) ^ 2 :=
      (by ring : (y 0 - y 1) ^ 4 = ((y 0 - y 1) ^ 2) ^ 2).symm ▸
        ((pow_le_pow_left₀ (sq_nonneg _) hsq1 2).trans_eq (by ring))
    have hadd : (m_obs ^ 2 + (y 0 - y 1) ^ 2) ^ 2 ≤ 2 * m_obs ^ 4 + 2 * (y 0 - y 1) ^ 4 := by
      nlinarith [sq_nonneg (m_obs ^ 2 - (y 0 - y 1) ^ 2)]
    have hm_le : 2 * m_obs ^ 4 ≤ max (2 * m_obs ^ 4) 8 := le_max_left _ _
    have h8_le : (8 : ℝ) ≤ max (2 * m_obs ^ 4) 8 := le_max_right _ _
    have hpoly : (m_obs ^ 2 + (y 0 - y 1) ^ 2) ^ 2 ≤
        max (2 * m_obs ^ 4) 8 * (1 + (y 0 ^ 2 + y 1 ^ 2) ^ 2) := by
      nlinarith [sq_nonneg (y 0 ^ 2 + y 1 ^ 2)]
    exact (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq (by dsimp [C]; ring)
  have htend := tendsto_tracialObservable_equilibriumMeasure h (m_g := 2) (g := g)
    (by dsimp [g]; fun_prop : Continuous g).measurable (fun y ↦ by dsimp [g]; positivity)
    (fun r τ ↦ integrable_fermionic_majorant_deg hβ hg4 g2 hβ2 hm ha C (by dsimp [C]; positivity)
      (by dsimp [g]; fun_prop : Continuous g).measurable (fun y ↦ by dsimp [g]; positivity)
      hg_le r τ)
    (fun N x ↦ spectralVarTracial_abs_le_symmAvg m_obs ht.le N x)
    (fun i ↦ by fin_cases i <;> [exact continuous_spectralDimConstituentNum _ _;
      exact continuous_spectralDimConstituentDen _ _;
      exact continuous_spectralVarConstituentNum _ _])
    (fun i ↦ by
      fin_cases i
      · exact ⟨t⁻¹, spectralDimConstituentNum_abs_le ht⟩
      · exact ⟨1, spectralDimConstituentDen_abs_le ht.le⟩
      · exact ⟨2 * t⁻¹ ^ 2, spectralVarConstituentNum_abs_le ht⟩)
    (fun ν ↦ continuousAt_spectralVarOuter ν m_obs ht.le)
  have hlim :
      spectralVarOuter t
        (fun i : Fin 3 ↦ ∫ y : Fin 2 → ℝ, spectralVarConstituents m_obs t i y
          ∂(Measure.pi fun _ : Fin 2 ↦ (equilibriumMeasure h : Measure ℝ))) =
      heatKernelSpectralVariance (equilibriumMeasure h : Measure ℝ) t := by
    rw [spectralVarOuter_apply, spectralVarConstituents_zero, spectralVarConstituents_one,
      spectralVarConstituents_two,
      integral_pi_finTwo_eq_prod _ (continuous_spectralDimConstituentNum m_obs t),
      integral_pi_finTwo_eq_prod _ (continuous_spectralDimConstituentDen m_obs t),
      integral_pi_finTwo_eq_prod _ (continuous_spectralVarConstituentNum m_obs t)]
    simp only [spectralVarConstituentNum_apply, spectralDimConstituentNum_apply,
      spectralDimConstituentDen_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [(spectralMoments_eq_prod_integrals (equilibriumMeasure h) m_obs ht).2,
      ← heatKernelSpectralVariance_eq_ratio (equilibriumMeasure h) ht]
  rw [hlim] at htend
  exact htend.congr fun N ↦ integral_congr_ae (Eventually.of_forall fun x ↦
    (spectralVarTracial_apply m_obs t N x).symm)

/-- Large-`N` convergence of `spectralVarTracial m t` to
`heatKernelSpectralVariance (equilibriumMeasure h) t`. -/
theorem tendsto_spectralVarTracial_equilibriumMeasure {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4)
    (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) {t : ℝ}
    (ht : 0 < t) :
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    Tendsto (fun N : ℕ ↦
      ∫ x : Fin N → ℝ, spectralVarTracial m t N x
        ∂(eigenvalueMeasure β _ _ N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop (𝓝 (heatKernelSpectralVariance (equilibriumMeasure h : Measure ℝ) t)) :=
  tendsto_spectralVarTracial_equilibriumMeasure_of_mass hβ hg4 g2 hβ2 hm ha m ht

end MainConvergence

end Papers.arxiv_2405_05056
