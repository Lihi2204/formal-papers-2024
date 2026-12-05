module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2406_03972.Defs
public import Papers.arxiv_2406_03972.ProjectorBounds
public import Papers.arxiv_2406_03972.PhaseRandomisation
public import Papers.arxiv_2406_03972.ErrorBound
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Noisy Phase Randomisation ODE & Simulation Error Bounds (Lemmas 12–13)

This module formalizes the noisy phase-randomisation channel, marginalized noisy master equation,
and trace-norm/variation-of-constants error bounds from Appendix B (`main.tex:509-534`) of
Cunningham and Roland (`arXiv:2406.03972`):

* **Lemma 13** (`\label{simulationErrorLemma}`, `main.tex:529-534`): Trace-norm perturbation
  bound `Tr(|A ρ A* - B ρ B*|) ≤ 2 δ ‖A‖ + δ²`, plus contraction refinement `≤ 3 δ`.
* **Lemma 12** (`\label{lemma:errorBoundWithError}`, `main.tex:509-527`): Noisy ODE error bound.
* **Sharp noisy variation-of-constants bound** (`noisy_infidelity_variation_of_constants`):
  Unconditional contraction bound used in `CircuitModel.lean` for Theorems 14 and 15.

## Main definitions

* `Papers.arxiv_2406_03972.noisyPhaseRandomisationChannel`: Noisy phase-randomisation CP map
  `ρ ↦ ∫ t, A(s, t) ρ A(s, t)ᴴ dμ_{Δ(s)}`.
* `Papers.arxiv_2406_03972.noisyChannelError`: Channel perturbation `Φ̃_s(ρ) - Φ_{Δ(s), H(s)}(ρ)`.
* `Papers.arxiv_2406_03972.SatisfiesNoisyPhaseRandomisationODE`: Marginalized noisy ODE
  (`main.tex:518`) on `[0, 1]`.

## Main results

* `Papers.arxiv_2406_03972.lemma_simulationErrorLemma` (Lemma 13).
* `Papers.arxiv_2406_03972.lemma_errorBoundWithError` (Lemma 12).
* `Papers.arxiv_2406_03972.noisy_infidelity_variation_of_constants`.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators
open MeasureTheory Filter Topology

namespace Papers.arxiv_2406_03972

section SimulationErrorLemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealCM : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Triangle inequality for `Matrix.traceNorm`. -/
private lemma traceNorm_add_le (X Y : Matrix ι ι ℂ) :
    (X + Y).traceNorm ≤ X.traceNorm + Y.traceNorm := by
  obtain ⟨W, hW, hWeq, _⟩ := Matrix.traceNorm_eq_max_re_trace (X + Y)
  obtain ⟨UX, _, hUXeq, hUXmax⟩ := Matrix.traceNorm_eq_max_re_trace X
  obtain ⟨UY, _, hUYeq, hUYmax⟩ := Matrix.traceNorm_eq_max_re_trace Y
  rw [← hWeq, Matrix.mul_add, Matrix.trace_add, Complex.add_re, ← hUXeq, ← hUYeq]
  exact add_le_add (hUXmax W hW) (hUYmax W hW)

/-- Nonnegativity of `Matrix.traceNorm`. -/
private lemma traceNorm_nonneg_cm (X : Matrix ι ι ℂ) : 0 ≤ X.traceNorm := by
  obtain ⟨_, _, hWeq, hWmax⟩ := Matrix.traceNorm_eq_max_re_trace X
  by_cases h : 0 ≤ X.trace.re
  · have h1 := hWmax 1 (Submonoid.one_mem _)
    rw [Matrix.conjTranspose_one, Matrix.one_mul, hWeq] at h1
    exact h.trans h1
  · have hneg : (-1 : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; simp
    have h1 := hWmax (-1) hneg
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_one, Matrix.neg_mul, Matrix.one_mul,
      Matrix.trace_neg, Complex.neg_re, hWeq] at h1
    linarith

/-- Negation invariance of `Matrix.traceNorm`. -/
private lemma traceNorm_neg (X : Matrix ι ι ℂ) : (-X).traceNorm = X.traceNorm := by
  have h : (-X).traceNorm ≤ X.traceNorm := by
    have h1 := traceNorm_mul_le_opNorm_mul_traceNorm ((-1 : Matrix ι ι ℂ)) X
    rw [Matrix.neg_mul, Matrix.one_mul, norm_neg] at h1
    exact h1.trans (mul_le_of_le_one_left (traceNorm_nonneg_cm X) Matrix.l2_opNorm_one_le)
  have h' : X.traceNorm ≤ (-X).traceNorm := by
    have h1 := traceNorm_mul_le_opNorm_mul_traceNorm ((-1 : Matrix ι ι ℂ)) (-X)
    rw [Matrix.neg_mul, Matrix.one_mul, neg_neg, norm_neg] at h1
    exact h1.trans (mul_le_of_le_one_left (traceNorm_nonneg_cm (-X)) Matrix.l2_opNorm_one_le)
  exact le_antisymm h h'

/-- Subtractive triangle inequality for `Matrix.traceNorm`. -/
private lemma traceNorm_sub_le (X Y : Matrix ι ι ℂ) :
    (X - Y).traceNorm ≤ X.traceNorm + Y.traceNorm := by
  rw [sub_eq_add_neg, ← traceNorm_neg Y]
  exact traceNorm_add_le X (-Y)

/-- **Lemma 13 (general PSD form)**: If `‖A - B‖ ≤ δ` and `ρ` is positive semidefinite, then
`Tr(|A ρ A* - B ρ B*|) ≤ (2 δ ‖A‖ + δ²) (Tr ρ).re`. -/
public theorem lemma_simulationErrorLemma_posSemidef
    {A B ρ : Matrix ι ι ℂ} {δ : ℝ}
    (hAB : ‖A - B‖ ≤ δ) (hρ : ρ.PosSemidef) :
    (A * ρ * Aᴴ - B * ρ * Bᴴ).traceNorm ≤ (2 * δ * ‖A‖ + δ ^ 2) * ρ.trace.re := by
  let D : Matrix ι ι ℂ := A - B
  have hD_le : ‖D‖ ≤ δ := hAB
  have hD_nn : 0 ≤ ‖D‖ := norm_nonneg D
  have hδ_nn : 0 ≤ δ := le_trans hD_nn hD_le
  have hid : A * ρ * Aᴴ - B * ρ * Bᴴ = A * ρ * Dᴴ + D * ρ * Aᴴ - D * ρ * Dᴴ := by
    simp only [D, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have htr : ρ.traceNorm = ρ.trace.re := traceNorm_eq_trace_of_posSemidef hρ
  have htr_nn : 0 ≤ ρ.trace.re := by rw [← htr]; exact traceNorm_nonneg_cm ρ
  have ht1 : (A * ρ * Dᴴ).traceNorm ≤ ‖A‖ * ‖D‖ * ρ.trace.re := by
    calc
      (A * ρ * Dᴴ).traceNorm ≤ (A * ρ).traceNorm * ‖Dᴴ‖ :=
        traceNorm_mul_le_traceNorm_mul_opNorm (A * ρ) Dᴴ
      _ ≤ (‖A‖ * ρ.traceNorm) * ‖D‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (traceNorm_mul_le_opNorm_mul_traceNorm A ρ) hD_nn
      _ = ‖A‖ * ‖D‖ * ρ.trace.re := by rw [htr]; ring
  have ht2 : (D * ρ * Aᴴ).traceNorm ≤ ‖D‖ * ‖A‖ * ρ.trace.re := by
    calc
      (D * ρ * Aᴴ).traceNorm ≤ (D * ρ).traceNorm * ‖Aᴴ‖ :=
        traceNorm_mul_le_traceNorm_mul_opNorm (D * ρ) Aᴴ
      _ ≤ (‖D‖ * ρ.traceNorm) * ‖A‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (traceNorm_mul_le_opNorm_mul_traceNorm D ρ) (norm_nonneg A)
      _ = ‖D‖ * ‖A‖ * ρ.trace.re := by rw [htr]; ring
  have ht3 : (D * ρ * Dᴴ).traceNorm ≤ ‖D‖ ^ 2 * ρ.trace.re := by
    calc
      (D * ρ * Dᴴ).traceNorm ≤ (D * ρ).traceNorm * ‖Dᴴ‖ :=
        traceNorm_mul_le_traceNorm_mul_opNorm (D * ρ) Dᴴ
      _ ≤ (‖D‖ * ρ.traceNorm) * ‖D‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (traceNorm_mul_le_opNorm_mul_traceNorm D ρ) hD_nn
      _ = ‖D‖ ^ 2 * ρ.trace.re := by rw [htr]; ring
  have hsum : (A * ρ * Aᴴ - B * ρ * Bᴴ).traceNorm ≤ (2 * ‖D‖ * ‖A‖ + ‖D‖ ^ 2) * ρ.trace.re := by
    rw [hid]
    calc
      (A * ρ * Dᴴ + D * ρ * Aᴴ - D * ρ * Dᴴ).traceNorm
          ≤ (A * ρ * Dᴴ + D * ρ * Aᴴ).traceNorm + (D * ρ * Dᴴ).traceNorm := traceNorm_sub_le _ _
      _ ≤ (A * ρ * Dᴴ).traceNorm + (D * ρ * Aᴴ).traceNorm + (D * ρ * Dᴴ).traceNorm := by
            gcongr; exact traceNorm_add_le _ _
      _ ≤ ‖A‖ * ‖D‖ * ρ.trace.re + ‖D‖ * ‖A‖ * ρ.trace.re + ‖D‖ ^ 2 * ρ.trace.re := by
            linarith
      _ = (2 * ‖D‖ * ‖A‖ + ‖D‖ ^ 2) * ρ.trace.re := by ring
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ htr_nn)
  have hsq : ‖D‖ ^ 2 ≤ δ ^ 2 := by nlinarith
  have hlin : 2 * ‖D‖ * ‖A‖ ≤ 2 * δ * ‖A‖ := by nlinarith [norm_nonneg A]
  linarith

/-- **Lemma 13** (`\label{simulationErrorLemma}`, `main.tex:529-534`, Lemma 9 of
[QLSPwithPRnumerics]): If `‖A - B‖ ≤ δ` and `ρ` is a density matrix, then
`Tr(|A ρ A* - B ρ B*|) ≤ 2 δ ‖A‖ + δ²`. -/
public theorem lemma_simulationErrorLemma
    {A B ρ : Matrix ι ι ℂ} {δ : ℝ}
    (hAB : ‖A - B‖ ≤ δ) (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (A * ρ * Aᴴ - B * ρ * Bᴴ).traceNorm ≤ 2 * δ * ‖A‖ + δ ^ 2 := by
  have h := lemma_simulationErrorLemma_posSemidef hAB hρ.posSemidef
  rwa [hρ.trace_eq_one, Complex.one_re, mul_one] at h

/-- **Contraction refinement of Lemma 13**: When `‖A‖ ≤ 1`, `‖B‖ ≤ 1`, `‖A - B‖ ≤ δ`, and
`ρ` is sub-normalized PSD (`ρ ≥ 0`, `(Tr ρ).re ≤ 1`), we have both
`Tr(|A ρ A* - B ρ B*|) ≤ 2 δ + δ²`, `Tr(|A ρ A* - B ρ B*|) ≤ 2`, and hence
`Tr(|A ρ A* - B ρ B*|) ≤ 3 δ` unconditionally for all `δ ≥ 0`. -/
public theorem lemma_simulationErrorLemma_contraction
    {A B ρ : Matrix ι ι ℂ} {δ : ℝ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hAB : ‖A - B‖ ≤ δ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re ≤ 1) :
    (A * ρ * Aᴴ - B * ρ * Bᴴ).traceNorm ≤ 2 * δ + δ ^ 2 ∧
    (A * ρ * Aᴴ - B * ρ * Bᴴ).traceNorm ≤ 2 ∧
    (A * ρ * Aᴴ - B * ρ * Bᴴ).traceNorm ≤ 3 * δ := by
  have hδ_nn : 0 ≤ δ := le_trans (norm_nonneg _) hAB
  have htr_nn : 0 ≤ ρ.trace.re := by
    rw [← traceNorm_eq_trace_of_posSemidef hρ]; exact traceNorm_nonneg_cm ρ
  have h1 : (A * ρ * Aᴴ - B * ρ * Bᴴ).traceNorm ≤ 2 * δ + δ ^ 2 := by
    calc
      (A * ρ * Aᴴ - B * ρ * Bᴴ).traceNorm ≤ (2 * δ * ‖A‖ + δ ^ 2) * ρ.trace.re :=
        lemma_simulationErrorLemma_posSemidef hAB hρ
      _ ≤ (2 * δ * 1 + δ ^ 2) * 1 := by
        refine mul_le_mul (by nlinarith) htr htr_nn (by positivity)
      _ = 2 * δ + δ ^ 2 := by ring
  have h2 : (A * ρ * Aᴴ - B * ρ * Bᴴ).traceNorm ≤ 2 := by
    have htr_eq : ρ.traceNorm = ρ.trace.re := traceNorm_eq_trace_of_posSemidef hρ
    have hAρA : (A * ρ * Aᴴ).traceNorm ≤ 1 := by
      calc
        (A * ρ * Aᴴ).traceNorm ≤ (A * ρ).traceNorm * ‖Aᴴ‖ :=
          traceNorm_mul_le_traceNorm_mul_opNorm _ _
        _ ≤ (‖A‖ * ρ.traceNorm) * ‖A‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (traceNorm_mul_le_opNorm_mul_traceNorm A ρ)
            (norm_nonneg A)
        _ ≤ (1 * 1) * 1 := by
          rw [htr_eq]
          refine mul_le_mul (mul_le_mul hA htr htr_nn zero_le_one) hA (norm_nonneg A)
            (by norm_num)
        _ = 1 := by ring
    have hBρB : (B * ρ * Bᴴ).traceNorm ≤ 1 := by
      calc
        (B * ρ * Bᴴ).traceNorm ≤ (B * ρ).traceNorm * ‖Bᴴ‖ :=
          traceNorm_mul_le_traceNorm_mul_opNorm _ _
        _ ≤ (‖B‖ * ρ.traceNorm) * ‖B‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (traceNorm_mul_le_opNorm_mul_traceNorm B ρ)
            (norm_nonneg B)
        _ ≤ (1 * 1) * 1 := by
          rw [htr_eq]
          refine mul_le_mul (mul_le_mul hB htr htr_nn zero_le_one) hB (norm_nonneg B)
            (by norm_num)
        _ = 1 := by ring
    exact (traceNorm_sub_le _ _).trans (by linarith)
  refine ⟨h1, h2, ?_⟩
  by_cases hδ1 : δ ≤ 1
  · nlinarith
  · linarith

end SimulationErrorLemma

section NoisyODEAndLemma11

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealNoisy : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Helper: `Matrix.trace` as a continuous `ℝ`-linear map `Matrix ι ι ℂ →L[ℝ] ℂ`. -/
private noncomputable def traceCLMCM : Matrix ι ι ℂ →L[ℝ] ℂ :=
  let L : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r M => by simp [Matrix.trace_smul] }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Helper: `(fun M => Mᴴ)` as a continuous `ℝ`-linear map. -/
private noncomputable def conjTransposeCLMCM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  let L : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M => by
        ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Helper: FTC-2 on a subinterval `[a, b] ⊆ [0, 1]` from `HasDerivWithinAt` on `[0, 1]`. -/
public lemma integral_eq_sub_of_hasDerivWithinAt_Icc_cm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc (0 : ℝ) 1) t)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ t in a..b, f' t = f b - f a := by
  have hcont_Icc : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hf t ht).continuousWithinAt
  have hcont : ContinuousOn f (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hcont_Icc.mono (Set.Icc_subset_Icc ha0 hb1)
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont (fun t ht => ?_) hint
  rw [min_eq_left hab, max_eq_right hab] at ht
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 (le_of_lt ht.1), le_trans (le_of_lt ht.2) hb1⟩
  have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ioi t] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, lt_of_lt_of_le ht.2 hb1,
      fun x ⟨hx1, hxt⟩ => ⟨le_trans (le_trans ha0 (le_of_lt ht.1)) (le_of_lt hxt), le_of_lt hx1⟩⟩
  exact (hf t ht1).mono_of_mem_nhdsWithin hmem

/-- Helper: FTC-1 on `[0, 1]` for a function continuous on `[0, 1]`. -/
public lemma integral_hasDerivWithinAt_right_Icc_cm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => ∫ u in (0 : ℝ)..t, g u) (g s) (Set.Icc (0 : ℝ) 1) s := by
  let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_id : ∀ t ∈ Set.Icc (0 : ℝ) 1, clamp t = t := fun t ht => by
    dsimp only [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hg_ext_cont : Continuous (fun t => g (clamp t)) :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hg_ext_cont.intervalIntegrable 0 s)
    (hg_ext_cont.stronglyMeasurableAtFilter volume (𝓝 s))
    hg_ext_cont.continuousAt).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
  rw [hclamp_id s hs] at hd
  refine hd.congr (fun t ht => ?_) ?_
  · refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le ht.1] at hu
    exact congrArg g (hclamp_id u ⟨hu.1, le_trans hu.2 ht.2⟩).symm
  · refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hs.1] at hu
    exact congrArg g (hclamp_id u ⟨hu.1, le_trans hu.2 hs.2⟩).symm

/-- Helper: `pathDeriv H` and `pathDeriv₂ H` are continuous on `[0, 1]` under
`SpectralAssumptions`. -/
public lemma contDiff_H_derivs_continuousOn_cm
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) :
    ContinuousOn (pathDeriv H) (Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn (pathDeriv₂ H) (Set.Icc (0 : ℝ) 1) := by
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have h1 : ContDiffOn ℝ 1 (pathDeriv H) (Set.Icc (0 : ℝ) 1) :=
    hA.contDiff_H.derivWithin hu (by norm_num)
  exact ⟨h1.continuousOn, h1.continuousOn_derivWithin hu (by norm_num)⟩

/-- Noisy phase-randomisation CP map at parameter `s`, replacing exact `e^{-i t H(s)}` with the
approximate operator `A(s, t)` (`main.tex:518`):
`Φ̃_s(ρ) = ∫ t, A(s, t) ρ A(s, t)ᴴ dμ_{Δ(s)}`. -/
@[expose] public noncomputable def noisyPhaseRandomisationChannel
    (Δ : ℝ → ℝ) (A : ℝ → ℝ → Matrix ι ι ℂ) (s : ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∫ t : ℝ, A s t * ρ * (A s t)ᴴ ∂(phaseRandomisationMeasure (Δ s))

/-- Integral formula for `noisyPhaseRandomisationChannel`. -/
public lemma noisyPhaseRandomisationChannel_eq_integral
    (Δ : ℝ → ℝ) (A : ℝ → ℝ → Matrix ι ι ℂ) (s : ℝ) (ρ : Matrix ι ι ℂ) :
    noisyPhaseRandomisationChannel Δ A s ρ =
      ∫ t : ℝ, A s t * ρ * (A s t)ᴴ ∂(phaseRandomisationMeasure (Δ s)) := rfl

/-- Channel perturbation `E(s, ρ) = Φ̃_s(ρ) - Φ_{Δ(s), H(s)}(ρ)` (`main.tex:520`). -/
@[expose] public noncomputable def noisyChannelError
    (H : ℝ → Matrix ι ι ℂ) (Δ : ℝ → ℝ) (A : ℝ → ℝ → Matrix ι ι ℂ) (s : ℝ)
    (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  noisyPhaseRandomisationChannel Δ A s ρ - phaseRandomisationChannel (Δ s) (H s) ρ

/-- A path of sub-normalized positive semidefinite operators `ρ : ℝ → Matrix ι ι ℂ` satisfies the
marginalised noisy Poisson phase-randomisation ODE (`main.tex:518`) on `[0, 1]`. -/
public structure SatisfiesNoisyPhaseRandomisationODE
    (H : ℝ → Matrix ι ι ℂ) (ω₀ Δ : ℝ → ℝ) (Δ_m : ℝ)
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    (A : ℝ → ℝ → Matrix ι ι ℂ) (lam : ℝ → ℝ) (ρ : ℝ → Matrix ι ι ℂ) : Prop where
  /-- The initial state `ρ(0)` is a density matrix. -/
  init_density : Cslib.Quantum.IsDensityMatrix (ρ 0)
  /-- The initial state lies in the target eigenspace: `Tr(P(0) ρ(0)) = 1`. -/
  init_in_eigenspace : (Matrix.trace (hA.projector 0 * ρ 0)).re = 1
  /-- `ρ(s)` remains positive semidefinite along `[0, 1]`. -/
  posSemidef : ∀ s ∈ Set.Icc (0 : ℝ) 1, (ρ s).PosSemidef
  /-- `ρ(s)` remains sub-normalized (`(Tr ρ(s)).re ≤ 1`) along `[0, 1]`. -/
  trace_le_one : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Matrix.trace (ρ s)).re ≤ 1
  /-- The noisy channel output `s ↦ Φ̃_s(ρ(s))` is continuous on `[0, 1]`. -/
  continuous_channel :
    ContinuousOn (fun s => noisyPhaseRandomisationChannel Δ A s (ρ s)) (Set.Icc (0 : ℝ) 1)
  /-- `ρ` satisfies `ρ'(s) = λ(s) (Φ̃_s(ρ(s)) - ρ(s))` on `[0, 1]`. -/
  hasDeriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt ρ
      ((lam s : ℂ) • (noisyPhaseRandomisationChannel Δ A s (ρ s) - ρ s))
      (Set.Icc (0 : ℝ) 1) s

/-- Trace norm of a Bochner integral is at most the integral of the trace norm (for a probability
measure on `ℝ`). -/
private lemma traceNorm_integral_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {F : ℝ → Matrix ι ι ℂ} (hF : Integrable F μ) {M : ℝ}
    (hbound : ∀ t : ℝ, (F t).traceNorm ≤ M) :
    (∫ t, F t ∂μ).traceNorm ≤ M := by
  obtain ⟨W, hW_mem, hW_eq, _⟩ := Matrix.traceNorm_eq_max_re_trace (∫ t, F t ∂μ)
  let Llin : Matrix ι ι ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X => (Matrix.trace (Wᴴ * X)).re
      map_add' := fun X Y => by simp [Matrix.mul_add]
      map_smul' := fun r X => by simp [Complex.real_smul] }
  let L : Matrix ι ι ℂ →L[ℝ] ℝ := ⟨Llin, Llin.continuous_of_finiteDimensional⟩
  have hcomm := L.integral_comp_comm hF
  rw [← hW_eq]
  change L (∫ t, F t ∂μ) ≤ M
  rw [← hcomm]
  have hle : ∀ t : ℝ, L (F t) ≤ M := fun t => by
    obtain ⟨U, _, hUeq, hUmax⟩ := Matrix.traceNorm_eq_max_re_trace (F t)
    exact ((hUmax W hW_mem).trans (le_of_eq hUeq)).trans (hbound t)
  calc
    ∫ t, L (F t) ∂μ ≤ ∫ _, M ∂μ := integral_mono (L.integrable_comp hF) (integrable_const M) hle
    _ = M := by simp

/-- Integrability of `t ↦ A(s, t) ρ A(s, t)ᴴ` whenever `A(s, ·)` is measurable and bounded. -/
private lemma integrable_noisyConj {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {F : ℝ → Matrix ι ι ℂ} (hF_meas : AEStronglyMeasurable F μ) {C : ℝ}
    (hF_bdd : ∀ t : ℝ, ‖F t‖ ≤ C) (ρ : Matrix ι ι ℂ) :
    Integrable (fun t => F t * ρ * (F t)ᴴ) μ := by
  have hmeas : AEStronglyMeasurable (fun t => F t * ρ * (F t)ᴴ) μ := by
    have h1 : AEStronglyMeasurable (fun t => F t * ρ) μ :=
      hF_meas.mul aestronglyMeasurable_const
    have h2 : AEStronglyMeasurable (fun t => (F t)ᴴ) μ :=
      conjTransposeCLMCM.continuous.comp_aestronglyMeasurable hF_meas
    exact h1.mul h2
  refine Integrable.of_bound hmeas ((max C 0) ^ 2 * ‖ρ‖) (Filter.Eventually.of_forall fun t => ?_)
  have hC : ‖F t‖ ≤ max C 0 := (hF_bdd t).trans (le_max_left _ _)
  have hC' : ‖(F t)ᴴ‖ ≤ max C 0 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hC
  calc
    ‖F t * ρ * (F t)ᴴ‖ ≤ ‖F t * ρ‖ * ‖(F t)ᴴ‖ := norm_mul_le _ _
    _ ≤ (‖F t‖ * ‖ρ‖) * ‖(F t)ᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (max C 0 * ‖ρ‖) * max C 0 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) hC'
            (norm_nonneg _) (mul_nonneg (le_max_right _ _) (norm_nonneg _))
    _ = (max C 0) ^ 2 * ‖ρ‖ := by ring

/-- Pointwise trace-norm bound on `noisyChannelError`:
`(noisyChannelError H Δ A s ρ).traceNorm ≤ 2 δ(s) + δ(s)²` from
`‖e^{-i t H(s)} - A(s, t)‖ ≤ δ(s)`. -/
public lemma traceNorm_noisyChannelError_le
    {H : ℝ → Matrix ι ι ℂ} {Δ : ℝ → ℝ} {A : ℝ → ℝ → Matrix ι ι ℂ} {s δs : ℝ}
    (hH : (H s).IsHermitian)
    (hA_meas : AEStronglyMeasurable (A s) (phaseRandomisationMeasure (Δ s)))
    (hA_approx : ∀ t : ℝ, ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) - A s t‖ ≤ δs)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace.re ≤ 1) :
    (noisyChannelError H Δ A s ρ).traceNorm ≤ 2 * δs + δs ^ 2 := by
  have : IsProbabilityMeasure (phaseRandomisationMeasure (Δ s)) :=
    phaseRandomisationMeasure_isProbabilityMeasure (Δ s)
  have hA_bdd : ∀ t : ℝ, ‖A s t‖ ≤ 1 + δs := fun t => by
    have h1 := norm_sub_le (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s))
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) - A s t)
    have hsub : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) -
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) - A s t) = A s t := by abel
    rw [hsub] at h1
    linarith [l2_opNorm_matrixExp_hermitian_le_one hH t, hA_approx t]
  have hIntA : Integrable (fun t : ℝ => A s t * ρ * (A s t)ᴴ) (phaseRandomisationMeasure (Δ s)) :=
    integrable_noisyConj hA_meas hA_bdd ρ
  have hIntU : Integrable (fun t : ℝ => NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) * ρ *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H s)) (phaseRandomisationMeasure (Δ s)) :=
    integrable_unitaryConj_of_isHermitian hH ρ
  have hrew : noisyChannelError H Δ A s ρ =
      ∫ t : ℝ, (A s t * ρ * (A s t)ᴴ -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) * ρ *
          NormedSpace.exp ((Complex.I * (t : ℂ)) • H s)) ∂(phaseRandomisationMeasure (Δ s)) := by
    unfold noisyChannelError noisyPhaseRandomisationChannel
    rw [phaseRandomisationChannel_eq_integral, ← integral_sub hIntA hIntU]
  rw [hrew]
  refine traceNorm_integral_le (hIntA.sub hIntU) fun t => ?_
  dsimp only [Pi.sub_apply]
  have hadj : (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s))ᴴ =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H s) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]; simp
  rw [← hadj, ← traceNorm_neg, neg_sub]
  have htr_nn : 0 ≤ ρ.trace.re := by
    rw [← traceNorm_eq_trace_of_posSemidef hρ]; exact traceNorm_nonneg_cm ρ
  have hδ_nn : 0 ≤ δs := le_trans (norm_nonneg _) (hA_approx t)
  have hU_le : ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s)‖ ≤ 1 :=
    l2_opNorm_matrixExp_hermitian_le_one hH t
  calc
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) * ρ *
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s))ᴴ - A s t * ρ * (A s t)ᴴ).traceNorm
        ≤ (2 * δs * ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s)‖ + δs ^ 2) * ρ.trace.re :=
          lemma_simulationErrorLemma_posSemidef (hA_approx t) hρ
    _ ≤ (2 * δs * 1 + δs ^ 2) * 1 :=
          mul_le_mul (by nlinarith) htr htr_nn (by positivity)
    _ = 2 * δs + δs ^ 2 := by ring

/-- Contraction refinement: when `‖A(s, t)‖ ≤ 1` for all `t`,
`(noisyChannelError H Δ A s ρ).traceNorm ≤ 3 * δs` unconditionally for all `δs ≥ 0`. -/
public lemma traceNorm_noisyChannelError_le_three_mul
    {H : ℝ → Matrix ι ι ℂ} {Δ : ℝ → ℝ} {A : ℝ → ℝ → Matrix ι ι ℂ} {s δs : ℝ}
    (hH : (H s).IsHermitian)
    (hA_meas : AEStronglyMeasurable (A s) (phaseRandomisationMeasure (Δ s)))
    (hA_contr : ∀ t : ℝ, ‖A s t‖ ≤ 1)
    (hA_approx : ∀ t : ℝ, ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) - A s t‖ ≤ δs)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace.re ≤ 1) :
    (noisyChannelError H Δ A s ρ).traceNorm ≤ 3 * δs := by
  have : IsProbabilityMeasure (phaseRandomisationMeasure (Δ s)) :=
    phaseRandomisationMeasure_isProbabilityMeasure (Δ s)
  have hIntA : Integrable (fun t : ℝ => A s t * ρ * (A s t)ᴴ) (phaseRandomisationMeasure (Δ s)) :=
    integrable_noisyConj hA_meas hA_contr ρ
  have hIntU : Integrable (fun t : ℝ => NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) * ρ *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H s)) (phaseRandomisationMeasure (Δ s)) :=
    integrable_unitaryConj_of_isHermitian hH ρ
  have hrew : noisyChannelError H Δ A s ρ =
      ∫ t : ℝ, (A s t * ρ * (A s t)ᴴ -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) * ρ *
          NormedSpace.exp ((Complex.I * (t : ℂ)) • H s)) ∂(phaseRandomisationMeasure (Δ s)) := by
    unfold noisyChannelError noisyPhaseRandomisationChannel
    rw [phaseRandomisationChannel_eq_integral, ← integral_sub hIntA hIntU]
  rw [hrew]
  refine traceNorm_integral_le (hIntA.sub hIntU) fun t => ?_
  dsimp only [Pi.sub_apply]
  have hadj : (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s))ᴴ =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H s) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]; simp
  rw [← hadj, ← traceNorm_neg, neg_sub]
  exact (lemma_simulationErrorLemma_contraction (l2_opNorm_matrixExp_hermitian_le_one hH t)
    (hA_contr t) (hA_approx t) hρ htr).2.2

/-- Exact dephasing cancellation `Tr(P(s) (Φ_{Δ(s), H(s)}(M) - M)) = 0`. -/
private lemma trace_projector_mul_exact_channel_sub_eq_zero
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (M : Matrix ι ι ℂ) :
    Matrix.trace (hA.projector s * (phaseRandomisationChannel (Δ s) (H s) M - M)) = 0 := by
  let P := hA.projector s
  let Q := hA.complProjector s
  have hP := hA.isOrthogonalProjector hs
  have hdeph := phaseRandomisationChannel_dephasing (hA.Δ_pos hs) (hA.hermitian s hs)
    (fun i hi => by
      by_contra hlt; push Not at hlt
      exact hi (hA.gap_isolated s hs i hlt)) M
  have hP_eq : eigenprojector (H s) (hA.hermitian s hs) (ω₀ s) = P :=
    (hA.projector_of_mem hs).symm
  have hQ_eq : eigenprojectorCompl (H s) (hA.hermitian s hs) (ω₀ s) = Q := by
    dsimp only [Q]
    rw [eigenprojectorCompl_eq_one_sub, hP_eq, hA.complProjector_eq_one_sub]
  dsimp only at hdeph
  rw [hP_eq, hQ_eq] at hdeph
  have hPQ : P * Q = 0 := by
    dsimp only [Q]; rw [hA.complProjector_eq_one_sub]; exact hP.mul_complement
  change Matrix.trace (P * (phaseRandomisationChannel (Δ s) (H s) M - M)) = 0
  rw [hdeph, Matrix.mul_sub, Matrix.mul_add]
  have h1 : P * (P * M * P) = P * M * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.mul_self]
  have h2 : P * (Q * phaseRandomisationChannel (Δ s) (H s) M * Q) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.zero_mul, Matrix.zero_mul]
  rw [h1, h2, add_zero, Matrix.trace_sub, Matrix.trace_mul_cycle, hP.mul_self, sub_self]

/-- Exact derivative-projector identity `Tr(P'(s) (Φ_{Δ(s), H(s)}(M) - M)) = -Tr(P'(s) M)`. -/
private lemma trace_projectorDeriv_mul_exact_channel_sub
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (M : Matrix ι ι ℂ) :
    Matrix.trace (pathDeriv hA.projector s * (phaseRandomisationChannel (Δ s) (H s) M - M)) =
      -Matrix.trace (pathDeriv hA.projector s * M) := by
  let P := hA.projector s
  let Q := hA.complProjector s
  have hreg := hA.projector_regularity
  have hPP'P : P * pathDeriv hA.projector s * P = 0 :=
    projector_mul_deriv_mul_projector (fun t ht => (hA.isOrthogonalProjector ht).mul_self) hs
      (hreg.1 s hs)
  have hQP'Q : Q * pathDeriv hA.projector s * Q = 0 := by
    dsimp only [Q]
    rw [hA.complProjector_eq_one_sub]
    exact complProjector_mul_deriv_mul_complProjector
      (fun t ht => (hA.isOrthogonalProjector ht).mul_self) hs (hreg.1 s hs)
  have hdeph := phaseRandomisationChannel_dephasing (hA.Δ_pos hs) (hA.hermitian s hs)
    (fun i hi => by
      by_contra hlt; push Not at hlt
      exact hi (hA.gap_isolated s hs i hlt)) M
  have hP_eq : eigenprojector (H s) (hA.hermitian s hs) (ω₀ s) = P :=
    (hA.projector_of_mem hs).symm
  have hQ_eq : eigenprojectorCompl (H s) (hA.hermitian s hs) (ω₀ s) = Q := by
    dsimp only [Q]
    rw [eigenprojectorCompl_eq_one_sub, hP_eq, hA.complProjector_eq_one_sub]
  dsimp only at hdeph
  rw [hP_eq, hQ_eq] at hdeph
  rw [hdeph, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
  have ht1 : Matrix.trace (pathDeriv hA.projector s * (P * M * P)) = 0 := by
    calc
      Matrix.trace (pathDeriv hA.projector s * (P * M * P))
          = Matrix.trace ((pathDeriv hA.projector s * P * M) * P) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (P * (pathDeriv hA.projector s * P * M)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((P * pathDeriv hA.projector s * P) * M) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPP'P, Matrix.zero_mul, Matrix.trace_zero]
  have ht2 : Matrix.trace (pathDeriv hA.projector s *
      (Q * phaseRandomisationChannel (Δ s) (H s) M * Q)) = 0 := by
    calc
      Matrix.trace (pathDeriv hA.projector s * (Q * phaseRandomisationChannel (Δ s) (H s) M * Q))
          = Matrix.trace ((pathDeriv hA.projector s * Q *
              phaseRandomisationChannel (Δ s) (H s) M) * Q) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Q * (pathDeriv hA.projector s * Q *
              phaseRandomisationChannel (Δ s) (H s) M)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Q * pathDeriv hA.projector s * Q) *
              phaseRandomisationChannel (Δ s) (H s) M) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQP'Q, Matrix.zero_mul, Matrix.trace_zero]
  rw [ht1, ht2, add_zero, zero_sub]

/-- **Lemma 12** (`\label{lemma:errorBoundWithError}`, `main.tex:509-527`):
Under `SpectralAssumptions` and approximation `‖e^{-i t H(s)} - A(s, t)‖ ≤ δ(s)`, the noisy
phase-randomisation ODE with positive `C¹` rate `λ(s)` has infidelity bounded by
`∫₀¹ (2 δ + δ²) (2 ‖H'‖/Δ + λ) ds + ‖λ(0)⁻¹ P'(0)‖ + ‖λ(1)⁻¹ P'(1)‖ +`
`∫₀¹ (‖λ⁻¹ P''‖ + |(1/λ)'| ‖P'‖) ds`. -/
public theorem lemma_errorBoundWithError
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    (hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1))
    {δ : ℝ → ℝ} (hδ_cont : ContinuousOn δ (Set.Icc (0 : ℝ) 1))
    {A : ℝ → ℝ → Matrix ι ι ℂ}
    (hA_meas : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      AEStronglyMeasurable (A s) (phaseRandomisationMeasure (Δ s)))
    (hA_approx : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
      ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) - A s t‖ ≤ δ s)
    {lam : ℝ → ℝ} (hlam_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < lam s)
    (hlam_diff : DifferentiableOn ℝ lam (Set.Icc (0 : ℝ) 1))
    (hlam'_cont : ContinuousOn (pathDeriv lam) (Set.Icc (0 : ℝ) 1))
    {ρ : ℝ → Matrix ι ι ℂ}
    (hODE : SatisfiesNoisyPhaseRandomisationODE H ω₀ Δ Δ_m hA A lam ρ) :
    1 - (Matrix.trace (hA.projector 1 * ρ 1)).re ≤
      (∫ s in (0 : ℝ)..1, (2 * δ s + δ s ^ 2) * (2 * ‖pathDeriv H s‖ / Δ s + lam s)) +
      ‖(lam 0)⁻¹ • pathDeriv hA.projector 0‖ + ‖(lam 1)⁻¹ • pathDeriv hA.projector 1‖ +
      ∫ s in (0 : ℝ)..1,
        (‖(lam s)⁻¹ • pathDeriv₂ hA.projector s‖ +
         |pathDeriv (fun t => (lam t)⁻¹) s| * ‖pathDeriv hA.projector s‖) := by
  let P := hA.projector
  let P' := pathDeriv P
  let P'' := pathDeriv₂ P
  let E : ℝ → Matrix ι ι ℂ := fun s => noisyChannelError H Δ A s (ρ s)
  have hreg := hA.projector_regularity
  have hP''_cont : ContinuousOn P'' (Set.Icc 0 1) := hA.projector_second_deriv_continuousOn
  have hlam_cont : ContinuousOn lam (Set.Icc 0 1) := hlam_diff.continuousOn
  have hinv_diff : DifferentiableOn ℝ (fun t => (lam t)⁻¹) (Set.Icc 0 1) :=
    hlam_diff.inv fun t ht => ne_of_gt (hlam_pos t ht)
  have hinv_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => (lam t)⁻¹) (pathDeriv (fun t => (lam t)⁻¹) s) (Set.Icc 0 1) s :=
    fun s hs => (hinv_diff s hs).hasDerivWithinAt
  have hinv'_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      pathDeriv (fun t => (lam t)⁻¹) s = -(pathDeriv lam s) / lam s ^ 2 := fun s hs =>
    ((hlam_diff s hs).hasDerivWithinAt.inv (ne_of_gt (hlam_pos s hs))).derivWithin
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs)
  have hinv'_cont : ContinuousOn (pathDeriv (fun t => (lam t)⁻¹)) (Set.Icc 0 1) :=
    (hlam'_cont.neg.div (hlam_cont.pow 2)
      fun s hs => pow_ne_zero 2 (ne_of_gt (hlam_pos s hs))).congr hinv'_eq
  have hρ_cont : ContinuousOn ρ (Set.Icc 0 1) := fun s hs => (hODE.hasDeriv s hs).continuousWithinAt
  have hρ_bdd : ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ρ s‖ ≤ M := by
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_refl 0, zero_le_one⟩ hρ_cont.norm
    exact ⟨‖ρ s₀‖, fun s hs => hs₀ hs⟩
  have hE_cont : ContinuousOn E (Set.Icc 0 1) :=
    hODE.continuous_channel.sub (continuousOn_phaseRandomisationChannel
      hΔ_cont (fun _ hs => hA.Δ_pos hs) hA.contDiff_H.continuousOn hA.hermitian hρ_cont hρ_bdd)
  -- `f(s) = Tr(P(s) ρ(s))`, `g(s) = Tr(λ(s)⁻¹ P'(s) ρ(s))`
  let f : ℝ → ℂ := fun s => Matrix.trace (P s * ρ s)
  let g : ℝ → ℂ := fun s => Matrix.trace ((lam s)⁻¹ • P' s * ρ s)
  let h1 : ℝ → ℂ := fun s =>
    Matrix.trace (((lam s)⁻¹ • P'' s + pathDeriv (fun t => (lam t)⁻¹) s • P' s) * ρ s)
  let h2 : ℝ → ℂ := fun s =>
    (lam s : ℂ) * Matrix.trace (P s * E s) + Matrix.trace (P' s * E s)
  have hf_add_g : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => f t + g t) (h1 s + h2 s)
      (Set.Icc 0 1) s := by
    intro s hs
    let ρ's : Matrix ι ι ℂ := (lam s : ℂ) • (noisyPhaseRandomisationChannel Δ A s (ρ s) - ρ s)
    have hρ's_split : ρ's = (lam s : ℂ) • (phaseRandomisationChannel (Δ s) (H s) (ρ s) - ρ s) +
        (lam s : ℂ) • E s := by
      dsimp only [ρ's, E, noisyChannelError]; rw [← smul_add]; congr 1; abel
    have hP_d : HasDerivWithinAt P (P' s) (Set.Icc 0 1) s := (hreg.1 s hs).hasDerivWithinAt
    have hP'_d : HasDerivWithinAt P' (P'' s) (Set.Icc 0 1) s := (hreg.2.1 s hs).hasDerivWithinAt
    have hρ_d : HasDerivWithinAt ρ ρ's (Set.Icc 0 1) s := hODE.hasDeriv s hs
    have hf_d : HasDerivWithinAt f
        (Matrix.trace (P' s * ρ s) + (lam s : ℂ) * Matrix.trace (P s * E s)) (Set.Icc 0 1) s := by
      have hd := (traceCLMCM.hasFDerivAt.comp_hasDerivWithinAt s (hP_d.mul hρ_d)).congr
        (f₁ := f) (fun _ _ => rfl) rfl
      convert hd using 1
      change Matrix.trace (P' s * ρ s) + (lam s : ℂ) * Matrix.trace (P s * E s) =
        Matrix.trace (P' s * ρ s + P s * ρ's)
      rw [hρ's_split, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        trace_projector_mul_exact_channel_sub_eq_zero hA hs (ρ s), mul_zero, zero_add]
    have hsc_d : HasDerivWithinAt (fun t => (lam t)⁻¹ • P' t)
        ((lam s)⁻¹ • P'' s + pathDeriv (fun t => (lam t)⁻¹) s • P' s) (Set.Icc 0 1) s :=
      (hinv_deriv s hs).smul hP'_d
    have hg_d : HasDerivWithinAt g
        (h1 s + Matrix.trace (((lam s)⁻¹ • P' s) * ρ's)) (Set.Icc 0 1) s := by
      have hd := (traceCLMCM.hasFDerivAt.comp_hasDerivWithinAt s (hsc_d.mul hρ_d)).congr
        (f₁ := g) (fun _ _ => rfl) rfl
      convert hd using 1
      change h1 s + Matrix.trace (((lam s)⁻¹ • P' s) * ρ's) = Matrix.trace _
      dsimp only [h1]; rw [Matrix.trace_add]
    have hsum_d := hf_d.add hg_d
    convert hsum_d using 1
    have htr_g : Matrix.trace (((lam s)⁻¹ • P' s) * ρ's) =
        -Matrix.trace (P' s * ρ s) + Matrix.trace (P' s * E s) := by
      rw [hρ's_split, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        trace_projectorDeriv_mul_exact_channel_sub hA hs (ρ s)]
      simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
      have hne : (lam s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hlam_pos s hs))
      field_simp [hne]; ring
    rw [htr_g]
    dsimp only [h2]; ring
  have hh1_cont : ContinuousOn h1 (Set.Icc 0 1) :=
    traceCLMCM.continuous.comp_continuousOn
      (((hinv_diff.continuousOn.smul hP''_cont).add (hinv'_cont.smul hreg.2.2.2)).mul hρ_cont)
  have hh2_cont : ContinuousOn h2 (Set.Icc 0 1) :=
    ((Complex.continuous_ofReal.comp_continuousOn hlam_cont).mul
      (traceCLMCM.continuous.comp_continuousOn (hreg.2.2.1.mul hE_cont))).add
      (traceCLMCM.continuous.comp_continuousOn (hreg.2.2.2.mul hE_cont))
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc_cm (le_refl 0) zero_le_one (le_refl 1)
    hf_add_g
    (((hh1_cont.add hh2_cont).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
  have hf_diff : f 0 - f 1 = g 1 - g 0 - (∫ s in (0 : ℝ)..1, h1 s) - ∫ s in (0 : ℝ)..1, h2 s := by
    rw [intervalIntegral.integral_add
      ((hh1_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
      ((hh2_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)] at hftc
    linear_combination hftc
  have hre_le : 1 - (Matrix.trace (P 1 * ρ 1)).re ≤
      ‖g 0‖ + ‖g 1‖ + ‖∫ s in (0 : ℝ)..1, h1 s‖ + ‖∫ s in (0 : ℝ)..1, h2 s‖ := by
    calc
      1 - (Matrix.trace (P 1 * ρ 1)).re = (f 0 - f 1).re := by
        rw [Complex.sub_re, hODE.init_in_eigenspace]
      _ ≤ ‖f 0 - f 1‖ := Complex.re_le_norm _
      _ = ‖g 1 - g 0 - (∫ s in (0 : ℝ)..1, h1 s) - ∫ s in (0 : ℝ)..1, h2 s‖ := by rw [hf_diff]
      _ ≤ ‖g 1 - g 0 - ∫ s in (0 : ℝ)..1, h1 s‖ + ‖∫ s in (0 : ℝ)..1, h2 s‖ := norm_sub_le _ _
      _ ≤ (‖g 1 - g 0‖ + ‖∫ s in (0 : ℝ)..1, h1 s‖) + ‖∫ s in (0 : ℝ)..1, h2 s‖ := by
            gcongr; exact norm_sub_le _ _
      _ ≤ (‖g 1‖ + ‖g 0‖ + ‖∫ s in (0 : ℝ)..1, h1 s‖) + ‖∫ s in (0 : ℝ)..1, h2 s‖ := by
            gcongr; exact norm_sub_le _ _
      _ = ‖g 0‖ + ‖g 1‖ + ‖∫ s in (0 : ℝ)..1, h1 s‖ + ‖∫ s in (0 : ℝ)..1, h2 s‖ := by ring
  -- Bound `‖g 0‖`, `‖g 1‖`, `‖∫ h1‖`, `‖∫ h2‖`
  have hg_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g s‖ ≤ ‖(lam s)⁻¹ • P' s‖ := fun s hs => by
    have htr_nn : 0 ≤ (ρ s).trace.re := by
      rw [← traceNorm_eq_trace_of_posSemidef (hODE.posSemidef s hs)]
      exact traceNorm_nonneg_cm (ρ s)
    calc
      ‖g s‖ ≤ ‖(lam s)⁻¹ • P' s‖ * (ρ s).trace.re :=
        norm_trace_mul_le_of_posSemidef _ (hODE.posSemidef s hs)
      _ ≤ ‖(lam s)⁻¹ • P' s‖ * 1 :=
        mul_le_mul_of_nonneg_left (hODE.trace_le_one s hs) (norm_nonneg _)
      _ = ‖(lam s)⁻¹ • P' s‖ := mul_one _
  have h1_bound : ‖∫ s in (0 : ℝ)..1, h1 s‖ ≤
      ∫ s in (0 : ℝ)..1, (‖(lam s)⁻¹ • P'' s‖ + |pathDeriv (fun t => (lam t)⁻¹) s| * ‖P' s‖) := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hh1_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable.norm)
      ((((hinv_diff.continuousOn.smul hP''_cont).norm.add
        (hinv'_cont.abs.mul hreg.2.2.2.norm)).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
      fun s hs => ?_
    calc
      ‖h1 s‖ ≤ ‖(lam s)⁻¹ • P'' s + pathDeriv (fun t => (lam t)⁻¹) s • P' s‖ * (ρ s).trace.re :=
        norm_trace_mul_le_of_posSemidef _ (hODE.posSemidef s hs)
      _ ≤ ‖(lam s)⁻¹ • P'' s + pathDeriv (fun t => (lam t)⁻¹) s • P' s‖ * 1 :=
        mul_le_mul_of_nonneg_left (hODE.trace_le_one s hs) (norm_nonneg _)
      _ = ‖(lam s)⁻¹ • P'' s + pathDeriv (fun t => (lam t)⁻¹) s • P' s‖ := mul_one _
      _ ≤ ‖(lam s)⁻¹ • P'' s‖ + ‖pathDeriv (fun t => (lam t)⁻¹) s • P' s‖ := norm_add_le _ _
      _ = ‖(lam s)⁻¹ • P'' s‖ + |pathDeriv (fun t => (lam t)⁻¹) s| * ‖P' s‖ := by
        congr 1; rw [norm_smul, Real.norm_eq_abs]
  have hH'_cont : ContinuousOn (pathDeriv H) (Set.Icc 0 1) :=
    (contDiff_H_derivs_continuousOn_cm hA).1
  have h2_rhs_cont : ContinuousOn
      (fun s => (2 * δ s + δ s ^ 2) * (2 * ‖pathDeriv H s‖ / Δ s + lam s)) (Set.Icc 0 1) :=
    ((continuousOn_const.mul hδ_cont).add (hδ_cont.pow 2)).mul
      (((continuousOn_const.mul hH'_cont.norm).div hΔ_cont
        fun s hs => ne_of_gt (hA.Δ_pos hs)).add hlam_cont)
  have h2_bound : ‖∫ s in (0 : ℝ)..1, h2 s‖ ≤
      ∫ s in (0 : ℝ)..1, (2 * δ s + δ s ^ 2) * (2 * ‖pathDeriv H s‖ / Δ s + lam s) := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hh2_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable.norm)
      ((h2_rhs_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
      fun s hs => ?_
    have hEnorm : (E s).traceNorm ≤ 2 * δ s + δ s ^ 2 :=
      traceNorm_noisyChannelError_le (hA.hermitian s hs) (hA_meas s hs) (hA_approx s hs)
        (hODE.posSemidef s hs) (hODE.trace_le_one s hs)
    have hP_le : ‖P s‖ ≤ 1 := (hA.isOrthogonalProjector hs).l2_opNorm_le_one
    have hP'_le : ‖P' s‖ ≤ 2 * ‖pathDeriv H s‖ / Δ s := (lemma_projectorDerivativeBounds hA hs).1
    have hEnn : 0 ≤ (E s).traceNorm := traceNorm_nonneg_cm (E s)
    calc
      ‖h2 s‖ ≤ ‖(lam s : ℂ) * Matrix.trace (P s * E s)‖ + ‖Matrix.trace (P' s * E s)‖ :=
        norm_add_le _ _
      _ = lam s * ‖Matrix.trace (P s * E s)‖ + ‖Matrix.trace (P' s * E s)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hlam_pos s hs))]
      _ ≤ lam s * (‖P s‖ * (E s).traceNorm) + ‖P' s‖ * (E s).traceNorm :=
        add_le_add
          (mul_le_mul_of_nonneg_left (norm_trace_mul_le_opNorm_mul_traceNorm _ _)
            (le_of_lt (hlam_pos s hs)))
          (norm_trace_mul_le_opNorm_mul_traceNorm _ _)
      _ ≤ lam s * (1 * (E s).traceNorm) + (2 * ‖pathDeriv H s‖ / Δ s) * (E s).traceNorm :=
        add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP_le hEnn)
            (le_of_lt (hlam_pos s hs)))
          (mul_le_mul_of_nonneg_right hP'_le hEnn)
      _ = (E s).traceNorm * (2 * ‖pathDeriv H s‖ / Δ s + lam s) := by ring
      _ ≤ (2 * δ s + δ s ^ 2) * (2 * ‖pathDeriv H s‖ / Δ s + lam s) :=
        mul_le_mul_of_nonneg_right hEnorm (add_nonneg
          (div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (le_of_lt (hA.Δ_pos hs)))
          (le_of_lt (hlam_pos s hs)))
  have hg0 := hg_le 0 ⟨le_refl 0, zero_le_one⟩
  have hg1 := hg_le 1 ⟨zero_le_one, le_refl 1⟩
  linarith

/-- **Sharp variation-of-constants bound for the noisy phase-randomisation ODE** (for contraction
approximations `‖A(s, t)‖ ≤ 1` with `‖e^{-i t H(s)} - A(s, t)‖ ≤ δ(s)`):
`1 - Re Tr(P(1) ρ(1)) ≤ ∫₀¹ 3 λ δ + 4 ∫₀¹ ‖H'‖² / (Δ² λ) +`
`∫₀¹ 3 λ(u) δ(u) (∫_u¹ 2 ‖P'(s)‖ e^{-(Λ s - Λ u)} ds) du`. -/
public theorem noisy_infidelity_variation_of_constants
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    (hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1))
    {δ : ℝ → ℝ} (hδ_cont : ContinuousOn δ (Set.Icc (0 : ℝ) 1))
    {A : ℝ → ℝ → Matrix ι ι ℂ}
    (hA_meas : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      AEStronglyMeasurable (A s) (phaseRandomisationMeasure (Δ s)))
    (hA_contr : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, ‖A s t‖ ≤ 1)
    (hA_approx : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
      ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) - A s t‖ ≤ δ s)
    {lam : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Set.Icc (0 : ℝ) 1))
    (hlam_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < lam s)
    {ρ : ℝ → Matrix ι ι ℂ}
    (hODE : SatisfiesNoisyPhaseRandomisationODE H ω₀ Δ Δ_m hA A lam ρ) :
    let Λ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, lam u
    1 - (Matrix.trace (hA.projector 1 * ρ 1)).re ≤
      (∫ s in (0 : ℝ)..1, lam s * (3 * δ s)) +
      4 * (∫ s in (0 : ℝ)..1, ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * lam s)) +
      ∫ u in (0 : ℝ)..1, (lam u * (3 * δ u)) *
        ∫ s in u..1, 2 * ‖pathDeriv hA.projector s‖ * Real.exp (-(Λ s - Λ u)) := by
  dsimp only
  let P := hA.projector
  let Q := hA.complProjector
  let P' := pathDeriv P
  let E : ℝ → Matrix ι ι ℂ := fun s => noisyChannelError H Δ A s (ρ s)
  let X : ℝ → Matrix ι ι ℂ := fun s => P s * ρ s * Q s
  let B : ℝ → Matrix ι ι ℂ := fun s => P' s * ρ s * Q s - P s * ρ s * P' s
  let Λ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, lam u
  have hreg := hA.projector_regularity
  have hρ_cont : ContinuousOn ρ (Set.Icc 0 1) := fun s hs => (hODE.hasDeriv s hs).continuousWithinAt
  have hρ_bdd : ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ρ s‖ ≤ M := by
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_refl 0, zero_le_one⟩ hρ_cont.norm
    exact ⟨‖ρ s₀‖, fun s hs => hs₀ hs⟩
  have hE_cont : ContinuousOn E (Set.Icc 0 1) :=
    hODE.continuous_channel.sub (continuousOn_phaseRandomisationChannel
      hΔ_cont (fun _ hs => hA.Δ_pos hs) hA.contDiff_H.continuousOn hA.hermitian hρ_cont hρ_bdd)
  have hQ_eq_fun : Q = fun s => 1 - P s := funext fun s => hA.complProjector_eq_one_sub s
  have hQ_cont : ContinuousOn Q (Set.Icc 0 1) := by
    rw [hQ_eq_fun]; exact continuousOn_const.sub hreg.2.2.1
  have hB_cont : ContinuousOn B (Set.Icc 0 1) :=
    ((hreg.2.2.2.mul hρ_cont).mul hQ_cont).sub ((hreg.2.2.1.mul hρ_cont).mul hreg.2.2.2)
  have hPEQ_cont : ContinuousOn (fun s => (lam s : ℂ) • (P s * E s * Q s)) (Set.Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hlam_cont).smul
      ((hreg.2.2.1.mul hE_cont).mul hQ_cont)
  have hlam_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable lam volume 0 s := fun s hs =>
    (hlam_cont.mono (by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2)).intervalIntegrable
  have hΛ_cont : ContinuousOn Λ (Set.Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (hlam_int 1 ⟨zero_le_one, le_refl 1⟩) (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    rwa [Set.uIcc_of_le zero_le_one] at h
  have hΛ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Λ (lam s) (Set.Icc 0 1) s :=
    fun s hs => integral_hasDerivWithinAt_right_Icc_cm hlam_cont hs
  -- `X(0) = 0`
  have hX0 : X 0 = 0 := by
    have hP0 := hA.isOrthogonalProjector ⟨le_refl 0, zero_le_one⟩
    have hfull : (P 0 * ρ 0).trace = (ρ 0).trace := by
      have him := (trace_mul_projector_isReal_and_bounds hP0 hODE.init_density).1
      rw [hODE.init_density.trace_eq_one]
      apply Complex.ext
      · exact hODE.init_in_eigenspace
      · exact him
    dsimp only [X, Q]
    rw [hA.complProjector_eq_one_sub]
    exact projector_mul_density_mul_compl_eq_zero hP0 hODE.init_density.posSemidef hfull
  -- Noisy variation-of-constants ODE for `X(s) = P(s) ρ(s) Q(s)`
  have hX_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt X
        (-(lam s : ℂ) • X s + B s + (lam s : ℂ) • (P s * E s * Q s)) (Set.Icc 0 1) s := by
    intro s hs
    have hP_d := (hreg.1 s hs).hasDerivWithinAt
    have hQ_d := ((hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1) (1 : Matrix ι ι ℂ)).sub hP_d).congr
      (f₁ := Q) (fun t _ => hA.complProjector_eq_one_sub t) (hA.complProjector_eq_one_sub s)
    rw [zero_sub] at hQ_d
    have hprod := (hP_d.mul (hODE.hasDeriv s hs)).mul hQ_d
    convert hprod using 1
    have hdeph := phaseRandomisationChannel_dephasing (hA.Δ_pos hs) (hA.hermitian s hs)
      (fun i hi => by by_contra hlt; push Not at hlt; exact hi (hA.gap_isolated s hs i hlt)) (ρ s)
    have hP_eq : eigenprojector (H s) (hA.hermitian s hs) (ω₀ s) = P s :=
      (hA.projector_of_mem hs).symm
    have hQ_eq : eigenprojectorCompl (H s) (hA.hermitian s hs) (ω₀ s) = Q s := by
      dsimp only [Q]; rw [eigenprojectorCompl_eq_one_sub, hP_eq, hA.complProjector_eq_one_sub]
    dsimp only at hdeph; rw [hP_eq, hQ_eq] at hdeph
    have hPQ : P s * Q s = 0 := by
      dsimp only [Q]
      rw [hA.complProjector_eq_one_sub]
      exact (hA.isOrthogonalProjector hs).mul_complement
    have hPΦQ : P s * phaseRandomisationChannel (Δ s) (H s) (ρ s) * Q s = 0 := by
      rw [hdeph, Matrix.mul_add, Matrix.add_mul]
      have h1 : P s * (P s * ρ s * P s) * Q s = 0 := by
        simp only [Matrix.mul_assoc, hPQ, Matrix.mul_zero]
      have h2 : P s * (Q s * phaseRandomisationChannel (Δ s) (H s) (ρ s) * Q s) * Q s = 0 := by
        simp only [← Matrix.mul_assoc, hPQ, Matrix.zero_mul]
      rw [h1, h2, add_zero]
    have hsplit : noisyPhaseRandomisationChannel Δ A s (ρ s) - ρ s =
        (phaseRandomisationChannel (Δ s) (H s) (ρ s) - ρ s) + E s := by
      dsimp only [E, noisyChannelError]; abel
    rw [hsplit, smul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hPΦQ,
      zero_sub, smul_neg, neg_smul]
    have hP'_eq : derivWithin hA.projector (Set.Icc (0 : ℝ) 1) s = P' s := rfl
    rw [hP'_eq]
    dsimp only [X, B, P, Pi.mul_apply]; simp only [Matrix.mul_neg]; abel
  -- Integrate `e^{Λ(u)} X(u)` from `0` to `s`
  have hX_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      X s = ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) •
        (B u + (lam u : ℂ) • (P u * E u * Q u)) := by
    intro s hs
    have hd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t => Real.exp (Λ t) • X t)
          (Real.exp (Λ u) • (B u + (lam u : ℂ) • (P u * E u * Q u))) (Set.Icc 0 1) u := by
      intro u hu
      have h1 := ((hΛ_deriv u hu).exp).smul (hX_deriv u hu)
      convert h1 using 1
      have hsc : (Real.exp (Λ u) * lam u) • X u =
          Real.exp (Λ u) • ((lam u : ℂ) • X u) := by
        ext i j; simp [Complex.real_smul]; ring
      rw [smul_add, smul_add, smul_add, hsc, neg_smul, smul_neg]
      abel
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    have hint := ((Real.continuous_exp.comp_continuousOn (hΛ_cont.mono hsub)).smul
      ((hB_cont.mono hsub).add (hPEQ_cont.mono hsub))).intervalIntegrable (μ := volume)
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc_cm (le_refl 0) hs.1 hs.2 hd hint
    rw [hX0, smul_zero, sub_zero] at hftc
    have hmul := congrArg (fun M : Matrix ι ι ℂ => Real.exp (-Λ s) • M) hftc
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at hmul
    rw [← hmul, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [smul_smul, ← Real.exp_add]; congr 2; ring
  -- `P' s` is Hermitian
  have hP'_herm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (P' s).IsHermitian := fun s hs => by
    have hu := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs
    have hd1 := (hreg.1 s hs).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun t => (P t)ᴴ) ((P' s)ᴴ) (Set.Icc 0 1) s :=
      (conjTransposeCLMCM.hasFDerivAt.comp_hasDerivWithinAt s hd1).congr
        (f₁ := fun t => (P t)ᴴ) (fun _ _ => rfl) rfl
    have hd2' : HasDerivWithinAt (fun t => (P t)ᴴ) (P' s) (Set.Icc 0 1) s :=
      hd1.congr (fun t ht => (hA.isOrthogonalProjector ht).isHermitian.eq)
        (hA.isOrthogonalProjector hs).isHermitian.eq
    exact (hd2.derivWithin hu).symm.trans (hd2'.derivWithin hu)
  -- Pointwise bound on `‖Tr(P' s * ρ s)‖`
  have htr_P'ρ_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖Matrix.trace (P' s * ρ s)‖ ≤
        4 * ‖P' s‖ * (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * ‖P' u‖) +
        2 * ‖P' s‖ * (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * (lam u * (3 * δ u))) := by
    intro s hs
    have hP := hA.isOrthogonalProjector hs
    have hPP'P : P s * P' s * P s = 0 :=
      projector_mul_deriv_mul_projector (fun t ht => (hA.isOrthogonalProjector ht).mul_self) hs
        (hreg.1 s hs)
    have hQP'Q : Q s * P' s * Q s = 0 := by
      dsimp only [Q]; rw [hA.complProjector_eq_one_sub]
      exact complProjector_mul_deriv_mul_complProjector
        (fun t ht => (hA.isOrthogonalProjector ht).mul_self) hs (hreg.1 s hs)
    have hP'_split : P' s = P s * P' s * Q s + Q s * P' s * P s := by
      have h1 : P' s = (P s + Q s) * P' s * (P s + Q s) := by
        dsimp only [P, Q]; rw [hA.projector_add_complProjector, Matrix.one_mul, Matrix.mul_one]
      calc
        P' s = (P s + Q s) * P' s * (P s + Q s) := h1
        _ = P s * P' s * P s + P s * P' s * Q s + (Q s * P' s * P s + Q s * P' s * Q s) := by
              rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]; abel
        _ = P s * P' s * Q s + Q s * P' s * P s := by rw [hPP'P, hQP'Q, zero_add, add_zero]
    have htr_X : Matrix.trace (P' s * ρ s) =
        Matrix.trace (P' s * X s) + starRingEnd ℂ (Matrix.trace (P' s * X s)) := by
      have h1 : Matrix.trace (P' s * ρ s) =
          Matrix.trace (Q s * P' s * P s * ρ s) + Matrix.trace (P s * P' s * Q s * ρ s) := by
        conv_lhs => rw [hP'_split]; rw [Matrix.add_mul, Matrix.trace_add, add_comm]
      have ht1 : Matrix.trace (Q s * P' s * P s * ρ s) = Matrix.trace (P' s * X s) := by
        calc
          Matrix.trace (Q s * P' s * P s * ρ s) = Matrix.trace (Q s * (P' s * P s * ρ s)) := by
            simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((P' s * P s * ρ s) * Q s) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (P' s * X s) := by simp only [Matrix.mul_assoc, X]
      have ht2 : Matrix.trace (P s * P' s * Q s * ρ s) =
          starRingEnd ℂ (Matrix.trace (P' s * X s)) := by
        have hadj : (P' s * X s)ᴴ = Q s * ρ s * P s * P' s := by
          dsimp only [X]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            (hP'_herm s hs).eq, (hA.isOrthogonalProjector_compl hs).isHermitian.eq,
            (hODE.posSemidef s hs).isHermitian.eq, hP.isHermitian.eq]
          simp only [Matrix.mul_assoc]; rfl
        calc
          Matrix.trace (P s * P' s * Q s * ρ s) = Matrix.trace ((P s * P' s) * (Q s * ρ s)) := by
            simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((Q s * ρ s) * (P s * P' s)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((P' s * X s)ᴴ) := by simp only [Matrix.mul_assoc, hadj]
          _ = starRingEnd ℂ (Matrix.trace (P' s * X s)) := Matrix.trace_conjTranspose _
      rw [h1, ht1, ht2]
    let Llin : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M => Matrix.trace (P' s * M)
        map_add' := fun X Y => by simp [Matrix.mul_add]
        map_smul' := fun r X => by simp [Matrix.trace_smul] }
    let L : Matrix ι ι ℂ →L[ℝ] ℂ := ⟨Llin, Llin.continuous_of_finiteDimensional⟩
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    have hContBody : ContinuousOn (fun u => Real.exp (-(Λ s - Λ u)) •
        (B u + (lam u : ℂ) • (P u * E u * Q u))) (Set.uIcc 0 s) :=
      (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).smul
        ((hB_cont.mono hsub).add (hPEQ_cont.mono hsub))
    have hX_tr : Matrix.trace (P' s * X s) =
        ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) •
          L (B u + (lam u : ℂ) • (P u * E u * Q u)) := by
      change L (X s) = _
      rw [hX_eq s hs, ← L.intervalIntegral_comp_comm hContBody.intervalIntegrable]
      refine intervalIntegral.integral_congr fun u _ => L.map_smul _ _
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) s,
        ‖L (B u + (lam u : ℂ) • (P u * E u * Q u))‖ ≤
          2 * ‖P' s‖ * ‖P' u‖ + ‖P' s‖ * (lam u * (3 * δ u)) := by
      intro u hu
      have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, le_trans hu.2 hs.2⟩
      have hB_le : ‖Matrix.trace (P' s * B u)‖ ≤ 2 * ‖P' s‖ * ‖P' u‖ := by
        dsimp only [B]; rw [Matrix.mul_sub, Matrix.trace_sub]
        have h1 : ‖Matrix.trace (P' s * (P' u * ρ u * Q u))‖ ≤ ‖P' s‖ * ‖P' u‖ := by
          have hcyc : Matrix.trace (P' s * (P' u * ρ u * Q u)) =
              Matrix.trace ((Q u * P' s * P' u) * ρ u) := by
            calc
              Matrix.trace (P' s * (P' u * ρ u * Q u))
                  = Matrix.trace ((P' s * P' u * ρ u) * Q u) := by simp only [Matrix.mul_assoc]
              _ = Matrix.trace (Q u * (P' s * P' u * ρ u)) := Matrix.trace_mul_comm _ _
              _ = Matrix.trace ((Q u * P' s * P' u) * ρ u) := by simp only [Matrix.mul_assoc]
          rw [hcyc]
          calc
            ‖Matrix.trace ((Q u * P' s * P' u) * ρ u)‖ ≤ ‖Q u * P' s * P' u‖ * (ρ u).trace.re :=
              norm_trace_mul_le_of_posSemidef _ (hODE.posSemidef u hu1)
            _ ≤ ‖Q u * P' s * P' u‖ * 1 :=
              mul_le_mul_of_nonneg_left (hODE.trace_le_one u hu1) (norm_nonneg _)
            _ = ‖Q u * P' s * P' u‖ := mul_one _
            _ ≤ ‖Q u‖ * ‖P' s‖ * ‖P' u‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ 1 * ‖P' s‖ * ‖P' u‖ := by
              gcongr; exact (hA.isOrthogonalProjector_compl hu1).l2_opNorm_le_one
            _ = ‖P' s‖ * ‖P' u‖ := by ring
        have h2 : ‖Matrix.trace (P' s * (P u * ρ u * P' u))‖ ≤ ‖P' s‖ * ‖P' u‖ := by
          have hcyc : Matrix.trace (P' s * (P u * ρ u * P' u)) =
              Matrix.trace ((P' u * P' s * P u) * ρ u) := by
            calc
              Matrix.trace (P' s * (P u * ρ u * P' u))
                  = Matrix.trace ((P' s * P u * ρ u) * P' u) := by simp only [Matrix.mul_assoc]
              _ = Matrix.trace (P' u * (P' s * P u * ρ u)) := Matrix.trace_mul_comm _ _
              _ = Matrix.trace ((P' u * P' s * P u) * ρ u) := by simp only [Matrix.mul_assoc]
          rw [hcyc]
          calc
            ‖Matrix.trace ((P' u * P' s * P u) * ρ u)‖ ≤ ‖P' u * P' s * P u‖ * (ρ u).trace.re :=
              norm_trace_mul_le_of_posSemidef _ (hODE.posSemidef u hu1)
            _ ≤ ‖P' u * P' s * P u‖ * 1 :=
              mul_le_mul_of_nonneg_left (hODE.trace_le_one u hu1) (norm_nonneg _)
            _ = ‖P' u * P' s * P u‖ := mul_one _
            _ ≤ ‖P' u‖ * ‖P' s‖ * ‖P u‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ ‖P' u‖ * ‖P' s‖ * 1 := by
              gcongr; exact (hA.isOrthogonalProjector hu1).l2_opNorm_le_one
            _ = ‖P' s‖ * ‖P' u‖ := by ring
        linarith [norm_sub_le (Matrix.trace (P' s * (P' u * ρ u * Q u)))
          (Matrix.trace (P' s * (P u * ρ u * P' u)))]
      have hE_le : ‖Matrix.trace (P' s * ((lam u : ℂ) • (P u * E u * Q u)))‖ ≤
          ‖P' s‖ * (lam u * (3 * δ u)) := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt (hlam_pos u hu1))]
        have hcyc : Matrix.trace (P' s * (P u * E u * Q u)) =
            Matrix.trace ((Q u * P' s * P u) * E u) := by
          calc
            Matrix.trace (P' s * (P u * E u * Q u))
                = Matrix.trace ((P' s * P u * E u) * Q u) := by simp only [Matrix.mul_assoc]
            _ = Matrix.trace (Q u * (P' s * P u * E u)) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace ((Q u * P' s * P u) * E u) := by simp only [Matrix.mul_assoc]
        rw [hcyc]
        have hEn := traceNorm_noisyChannelError_le_three_mul (hA.hermitian u hu1) (hA_meas u hu1)
          (hA_contr u hu1) (hA_approx u hu1) (hODE.posSemidef u hu1) (hODE.trace_le_one u hu1)
        have h1 : ‖Q u * P' s * P u‖ ≤ ‖P' s‖ := by
          calc
            ‖Q u * P' s * P u‖ ≤ ‖Q u‖ * ‖P' s‖ * ‖P u‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ 1 * ‖P' s‖ * 1 := by
              gcongr
              · exact (hA.isOrthogonalProjector_compl hu1).l2_opNorm_le_one
              · exact (hA.isOrthogonalProjector hu1).l2_opNorm_le_one
            _ = ‖P' s‖ := by ring
        calc
          lam u * ‖Matrix.trace ((Q u * P' s * P u) * E u)‖
              ≤ lam u * (‖Q u * P' s * P u‖ * (E u).traceNorm) :=
                mul_le_mul_of_nonneg_left (norm_trace_mul_le_opNorm_mul_traceNorm _ _)
                  (le_of_lt (hlam_pos u hu1))
          _ ≤ lam u * (‖P' s‖ * (3 * δ u)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul h1 hEn (traceNorm_nonneg_cm _) (norm_nonneg _))
                  (le_of_lt (hlam_pos u hu1))
          _ = ‖P' s‖ * (lam u * (3 * δ u)) := by ring
      change ‖Matrix.trace (P' s * (B u + (lam u : ℂ) • (P u * E u * Q u)))‖ ≤ _
      rw [Matrix.mul_add, Matrix.trace_add]
      exact (norm_add_le _ _).trans (add_le_add hB_le hE_le)
    have hI_p1 : IntervalIntegrable
        (fun u => 2 * ‖P' s‖ * (Real.exp (-(Λ s - Λ u)) * ‖P' u‖)) volume 0 s :=
      (continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).mul
        (hreg.2.2.2.mono hsub).norm)).intervalIntegrable
    have hI_p2 : IntervalIntegrable
        (fun u => ‖P' s‖ * (Real.exp (-(Λ s - Λ u)) * (lam u * (3 * δ u)))) volume 0 s :=
      (continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).mul
        ((hlam_cont.mono hsub).mul
          (continuousOn_const.mul (hδ_cont.mono hsub))))).intervalIntegrable
    have hnorm_X : ‖Matrix.trace (P' s * X s)‖ ≤
        2 * ‖P' s‖ * (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * ‖P' u‖) +
        ‖P' s‖ * (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * (lam u * (3 * δ u))) := by
      rw [hX_tr, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hI_p1 hI_p2]
      refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
      have hIntL : IntervalIntegrable
          (fun u => Real.exp (-(Λ s - Λ u)) • L (B u + (lam u : ℂ) • (P u * E u * Q u)))
          volume 0 s :=
        ((L.continuous.comp_continuousOn hContBody).congr fun u _ =>
          (L.map_smul _ _).symm).intervalIntegrable
      refine intervalIntegral.integral_mono_on hs.1 hIntL.norm (hI_p1.add hI_p2) fun u hu => ?_
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
      have hp := hpt u hu
      have hexp := le_of_lt (Real.exp_pos (-(Λ s - Λ u)))
      nlinarith
    calc
      ‖Matrix.trace (P' s * ρ s)‖
          = ‖Matrix.trace (P' s * X s) + starRingEnd ℂ (Matrix.trace (P' s * X s))‖ := by
            rw [htr_X]
      _ ≤ ‖Matrix.trace (P' s * X s)‖ + ‖starRingEnd ℂ (Matrix.trace (P' s * X s))‖ :=
            norm_add_le _ _
      _ = 2 * ‖Matrix.trace (P' s * X s)‖ := by rw [Complex.norm_conj]; ring
      _ ≤ 4 * ‖P' s‖ * (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * ‖P' u‖) +
          2 * ‖P' s‖ * (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * (lam u * (3 * δ u))) := by
            linarith
  -- Integrate `Tr(P ρ)' = Tr(P' ρ) + λ Tr(P E)` from `0` to `1`
  have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => Matrix.trace (P t * ρ t))
        (Matrix.trace (P' s * ρ s) + (lam s : ℂ) * Matrix.trace (P s * E s))
        (Set.Icc 0 1) s := by
    intro s hs
    have hd := (traceCLMCM.hasFDerivAt.comp_hasDerivWithinAt s
      ((hreg.1 s hs).hasDerivWithinAt.mul (hODE.hasDeriv s hs))).congr
      (f₁ := fun t => Matrix.trace (P t * ρ t)) (fun _ _ => rfl) rfl
    convert hd using 1
    have hsplit : noisyPhaseRandomisationChannel Δ A s (ρ s) - ρ s =
        (phaseRandomisationChannel (Δ s) (H s) (ρ s) - ρ s) + E s := by
      dsimp only [E, noisyChannelError]; abel
    change Matrix.trace (P' s * ρ s) + (lam s : ℂ) * Matrix.trace (P s * E s) =
      Matrix.trace (P' s * ρ s + P s *
        ((lam s : ℂ) • (noisyPhaseRandomisationChannel Δ A s (ρ s) - ρ s)))
    rw [hsplit, smul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      trace_projector_mul_exact_channel_sub_eq_zero hA hs (ρ s), mul_zero, zero_add]
  have htr1_cont : ContinuousOn (fun s => Matrix.trace (P' s * ρ s)) (Set.Icc 0 1) :=
    traceCLMCM.continuous.comp_continuousOn (hreg.2.2.2.mul hρ_cont)
  have htr2_cont : ContinuousOn (fun s => (lam s : ℂ) * Matrix.trace (P s * E s)) (Set.Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hlam_cont).mul
      (traceCLMCM.continuous.comp_continuousOn (hreg.2.2.1.mul hE_cont))
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc_cm (le_refl 0) zero_le_one (le_refl 1)
    hf_deriv
    (((htr1_cont.add htr2_cont).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
  -- Exponential-rate integrals for AM-GM + Fubini
  have hexp_int_u : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * lam u = 1 - Real.exp (-Λ s) := by
    intro s hs
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t => Real.exp (-(Λ s - Λ t)))
          (Real.exp (-(Λ s - Λ u)) * lam u) (Set.Icc 0 1) u := fun u hu => by
      have hd := (((hasDerivWithinAt_const u (Set.Icc (0 : ℝ) 1) (Λ s)).sub
        (hΛ_deriv u hu)).neg).exp
      convert hd using 1; dsimp only [Pi.neg_apply, Pi.sub_apply]; ring
    rw [integral_eq_sub_of_hasDerivWithinAt_Icc_cm (le_refl 0) hs.1 hs.2 hderiv
      ((Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).mul
        (hlam_cont.mono hsub)).intervalIntegrable]
    have hΛ0 : Λ 0 = 0 := by simp [Λ]
    simp [hΛ0]
  have hexp_int_s : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∫ s in u..1, Real.exp (-(Λ s - Λ u)) * lam s = 1 - Real.exp (-(Λ 1 - Λ u)) := by
    intro u hu
    have hsub : Set.uIcc u 1 ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hu.2]; exact Set.Icc_subset_Icc_left hu.1
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t => -Real.exp (-(Λ t - Λ u)))
          (Real.exp (-(Λ s - Λ u)) * lam s) (Set.Icc 0 1) s := fun s hs => by
      have hd := ((((hΛ_deriv s hs).sub_const (Λ u)).neg).exp).neg
      convert hd using 1; dsimp only [Pi.neg_apply, Pi.sub_apply]; ring
    rw [integral_eq_sub_of_hasDerivWithinAt_Icc_cm hu.1 hu.2 (le_refl 1) hderiv
      ((Real.continuous_exp.comp_continuousOn
        (((hΛ_cont.mono hsub).sub continuousOn_const).neg)).mul
        (hlam_cont.mono hsub)).intervalIntegrable]
    simp; ring
  -- Generic triangular Fubini swap on `0 ≤ u ≤ s ≤ 1`
  have hfubini_tri : ∀ {g : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
      ∫ s in (0 : ℝ)..1, (∫ u in (0 : ℝ)..s, g s u) =
        ∫ u in (0 : ℝ)..1, (∫ s in u..1, g s u) := by
    intro g hg
    let F : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => g p.1 p.2)
    have hF_int : IntegrableOn F (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) :=
      ((hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).indicator
        (measurableSet_le measurable_snd measurable_fst)
    have hL : ∫ s in (0 : ℝ)..1, (∫ u in (0 : ℝ)..s, g s u) =
        ∫ s in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, F (s, u) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [intervalIntegral.integral_of_le (le_of_lt hs.1)]
      have h1 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, F (s, u) = (Set.Iic s).indicator (g s) u := fun u _ => by
        dsimp only [F, Set.indicator]; by_cases hle : u ≤ s <;> simp [Set.mem_Iic, hle]
      rw [setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_indicator measurableSet_Iic]
      have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Iic s = Set.Ioc (0 : ℝ) s := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, le_trans h2 hs.2⟩, h2⟩⟩
      rw [hinter]
    have hR : ∫ u in Set.Ioc (0 : ℝ) 1, ∫ s in Set.Ioc (0 : ℝ) 1, F (s, u) =
        ∫ u in (0 : ℝ)..1, (∫ s in u..1, g s u) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have h1 : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          F (s, u) = (Set.Ici u).indicator (fun s => g s u) s := fun s _ => by
        dsimp only [F, Set.indicator]; by_cases hle : u ≤ s <;> simp [Set.mem_Ici, hle]
      rw [setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_indicator measurableSet_Ici]
      have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ici u = Set.Icc u 1 := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_of_lt_of_le hu.1 h1, h2⟩, h1⟩⟩
      rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hu.2]
    have hswap : ∫ s in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, F (s, u) =
        ∫ u in Set.Ioc (0 : ℝ) 1, ∫ s in Set.Ioc (0 : ℝ) 1, F (s, u) := by
      have h := MeasureTheory.integral_integral_swap (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
        (ν := volume.restrict (Set.Ioc (0 : ℝ) 1)) (f := fun s u => F (s, u))
      rw [Measure.prod_restrict] at h; exact h hF_int
    rw [hL, hswap, hR]
  -- Bound the first integral via AM-GM + Fubini
  let G : ℝ → ℝ := fun s => ‖P' s‖ ^ 2 / lam s
  have hG_cont : ContinuousOn G (Set.Icc 0 1) :=
    (hreg.2.2.2.norm.pow 2).div hlam_cont fun s hs => ne_of_gt (hlam_pos s hs)
  have hG_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G s := fun s hs =>
    div_nonneg (sq_nonneg _) (le_of_lt (hlam_pos s hs))
  have hterm1_le : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      4 * ‖P' s‖ * (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * ‖P' u‖) ≤
        2 * G s + 2 * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * G u * lam s := by
    intro s hs
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    have hI1 : IntervalIntegrable
        (fun u => 4 * ‖P' s‖ * (Real.exp (-(Λ s - Λ u)) * ‖P' u‖)) volume 0 s :=
      (continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).mul
        (hreg.2.2.2.mono hsub).norm)).intervalIntegrable
    have hI2a : IntervalIntegrable
        (fun u => 2 * G s * (Real.exp (-(Λ s - Λ u)) * lam u)) volume 0 s :=
      (continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).mul
        (hlam_cont.mono hsub))).intervalIntegrable
    have hI2b : IntervalIntegrable
        (fun u => 2 * (Real.exp (-(Λ s - Λ u)) * G u * lam s)) volume 0 s :=
      (continuousOn_const.mul (((Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).mul (hG_cont.mono hsub)).mul
        continuousOn_const)).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul]
    calc
      ∫ u in (0 : ℝ)..s, 4 * ‖P' s‖ * (Real.exp (-(Λ s - Λ u)) * ‖P' u‖)
          ≤ ∫ u in (0 : ℝ)..s,
              (2 * G s * (Real.exp (-(Λ s - Λ u)) * lam u) +
                2 * (Real.exp (-(Λ s - Λ u)) * G u * lam s)) := by
            refine intervalIntegral.integral_mono_on hs.1 hI1 (hI2a.add hI2b) fun u hu => ?_
            have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, le_trans hu.2 hs.2⟩
            have hls := hlam_pos s hs; have hlu := hlam_pos u hu1
            have hsq : 0 ≤ (‖P' s‖ * lam u - ‖P' u‖ * lam s) ^ 2 / (lam s * lam u) := by positivity
            have h1 : 2 * ‖P' s‖ * ‖P' u‖ ≤ G s * lam u + G u * lam s := by
              have hdiff : G s * lam u + G u * lam s - 2 * ‖P' s‖ * ‖P' u‖ =
                  (‖P' s‖ * lam u - ‖P' u‖ * lam s) ^ 2 / (lam s * lam u) := by
                dsimp only [G]; field_simp [ne_of_gt hls, ne_of_gt hlu]; ring
              linarith
            have hexp := le_of_lt (Real.exp_pos (-(Λ s - Λ u)))
            nlinarith
      _ = 2 * G s * (1 - Real.exp (-Λ s)) +
            2 * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * G u * lam s := by
            rw [intervalIntegral.integral_add hI2a hI2b, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul, hexp_int_u s hs]
      _ ≤ 2 * G s + 2 * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * G u * lam s := by
            nlinarith [hG_nn s hs, Real.exp_pos (-Λ s)]
  have hI_G : IntervalIntegrable G volume 0 1 :=
    (hG_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hI_sec1_cont : ContinuousOn (fun s =>
      ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * G u * lam s) (Set.Icc 0 1) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      ((((Real.continuous_exp.comp_continuousOn hΛ_cont).mul hG_cont).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume))
      (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    rw [Set.uIcc_of_le zero_le_one] at hprim
    refine (((Real.continuous_exp.comp_continuousOn hΛ_cont.neg).mul hlam_cont).mul hprim).congr
      fun s _ => ?_
    dsimp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [show -(Λ s - Λ u) = -Λ s + Λ u by ring, Real.exp_add]; ring
  have hI_sec2_cont : ContinuousOn (fun s =>
      2 * ‖P' s‖ * ∫ u in (0 : ℝ)..s,
        Real.exp (-(Λ s - Λ u)) * (lam u * (3 * δ u))) (Set.Icc 0 1) := by
    have hInt_p : IntervalIntegrable
        (fun u => Real.exp (Λ u) * (lam u * (3 * δ u))) volume 0 1 :=
      (((Real.continuous_exp.comp_continuousOn hΛ_cont).mul
        (hlam_cont.mul (continuousOn_const.mul hδ_cont))).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hprim := intervalIntegral.continuousOn_primitive_interval' hInt_p
      (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    rw [Set.uIcc_of_le zero_le_one] at hprim
    refine (((continuousOn_const (c := (2 : ℝ)).mul hreg.2.2.2.norm).mul
      (Real.continuous_exp.comp_continuousOn hΛ_cont.neg)).mul hprim).congr fun s _ => ?_
    dsimp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply]
    rw [mul_assoc (2 * ‖P' s‖), ← intervalIntegral.integral_const_mul (Real.exp (-Λ s))]
    refine congrArg (2 * ‖P' s‖ * ·) (intervalIntegral.integral_congr fun u _ => ?_)
    rw [show -(Λ s - Λ u) = -Λ s + Λ u by ring, Real.exp_add]; ring
  have hfst : ContinuousOn (Prod.fst : ℝ × ℝ → ℝ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuous_fst.continuousOn
  have hsnd : ContinuousOn (Prod.snd : ℝ × ℝ → ℝ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuous_snd.continuousOn
  have hfub1 : ∫ s in (0 : ℝ)..1, (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * G u * lam s) ≤
      ∫ u in (0 : ℝ)..1, G u := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-(Λ p.1 - Λ p.2)) * G p.2 * lam p.1)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      ((Real.continuous_exp.comp_continuousOn
        (((hΛ_cont.comp hfst fun _ hp => hp.1).sub
          (hΛ_cont.comp hsnd fun _ hp => hp.2)).neg)).mul
        (hG_cont.comp hsnd fun _ hp => hp.2)).mul
        (hlam_cont.comp hfst fun _ hp => hp.1)
    rw [hfubini_tri hcont]
    have hrhs_eq : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        (∫ s in u..1, Real.exp (-(Λ s - Λ u)) * G u * lam s) =
          G u * (1 - Real.exp (-(Λ 1 - Λ u))) := fun u hu => by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hpull : (fun s => Real.exp (-(Λ s - Λ u)) * G u * lam s) =
          fun s => G u * (Real.exp (-(Λ s - Λ u)) * lam s) := funext fun s => by ring
      rw [hpull, intervalIntegral.integral_const_mul, hexp_int_s u hu]
    rw [intervalIntegral.integral_congr hrhs_eq]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hG_cont.mul (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub hΛ_cont).neg)))).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      hI_G fun u hu => by nlinarith [hG_nn u hu, Real.exp_pos (-(Λ 1 - Λ u))]
  have hfub2 : ∫ s in (0 : ℝ)..1,
        (2 * ‖P' s‖ * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * (lam u * (3 * δ u))) =
      ∫ u in (0 : ℝ)..1, (lam u * (3 * δ u)) *
        ∫ s in u..1, 2 * ‖P' s‖ * Real.exp (-(Λ s - Λ u)) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        2 * ‖P' p.1‖ * (Real.exp (-(Λ p.1 - Λ p.2)) * (lam p.2 * (3 * δ p.2))))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      (continuousOn_const.mul (hreg.2.2.2.norm.comp hfst fun _ hp => hp.1)).mul
        ((Real.continuous_exp.comp_continuousOn
          (((hΛ_cont.comp hfst fun _ hp => hp.1).sub
            (hΛ_cont.comp hsnd fun _ hp => hp.2)).neg)).mul
          ((hlam_cont.comp hsnd fun _ hp => hp.2).mul
            (continuousOn_const.mul (hδ_cont.comp hsnd fun _ hp => hp.2))))
    have hL : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        2 * ‖P' s‖ * (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * (lam u * (3 * δ u))) =
          ∫ u in (0 : ℝ)..s,
            2 * ‖P' s‖ * (Real.exp (-(Λ s - Λ u)) * (lam u * (3 * δ u))) := fun s _ =>
      (intervalIntegral.integral_const_mul _ _).symm
    rw [intervalIntegral.integral_congr hL, hfubini_tri hcont]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => by ring
  -- Bound `∫ ‖λ Tr(P E)‖ ≤ ∫ λ (3 δ)` and `∫ G ≤ ∫ ‖H'‖² / (Δ² λ)`
  have htr2_le : ∫ s in (0 : ℝ)..1, ‖(lam s : ℂ) * Matrix.trace (P s * E s)‖ ≤
      ∫ s in (0 : ℝ)..1, lam s * (3 * δ s) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((htr2_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable.norm)
      (((hlam_cont.mul (continuousOn_const.mul hδ_cont)).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
      fun s hs => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hlam_pos s hs))]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hlam_pos s hs))
    calc
      ‖Matrix.trace (P s * E s)‖ ≤ ‖P s‖ * (E s).traceNorm :=
        norm_trace_mul_le_opNorm_mul_traceNorm _ _
      _ ≤ 1 * (3 * δ s) :=
        mul_le_mul (hA.isOrthogonalProjector hs).l2_opNorm_le_one
          (traceNorm_noisyChannelError_le_three_mul (hA.hermitian s hs) (hA_meas s hs)
            (hA_contr s hs) (hA_approx s hs) (hODE.posSemidef s hs) (hODE.trace_le_one s hs))
          (traceNorm_nonneg_cm _) zero_le_one
      _ = 3 * δ s := one_mul _
  have hG_le_H : ∫ s in (0 : ℝ)..1, G s ≤
      ∫ s in (0 : ℝ)..1, ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * lam s) := by
    have hH'_cont : ContinuousOn (pathDeriv H) (Set.Icc 0 1) :=
      (contDiff_H_derivs_continuousOn_cm hA).1
    refine intervalIntegral.integral_mono_on zero_le_one hI_G
      ((((hH'_cont.norm.pow 2).div ((hΔ_cont.pow 2).mul hlam_cont)
        fun s hs => mul_ne_zero (pow_ne_zero 2 (ne_of_gt (hA.Δ_pos hs)))
          (ne_of_gt (hlam_pos s hs))).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
      fun s hs => ?_
    have hsharp := hA.projector_deriv_norm_le_sharp hs
    have hsq : ‖P' s‖ ^ 2 ≤ (‖pathDeriv H s‖ / Δ s) ^ 2 := by
      nlinarith [norm_nonneg (P' s),
        div_nonneg (norm_nonneg (pathDeriv H s)) (le_of_lt (hA.Δ_pos hs))]
    dsimp only [G]
    calc
      ‖P' s‖ ^ 2 / lam s ≤ (‖pathDeriv H s‖ / Δ s) ^ 2 / lam s :=
        div_le_div_of_nonneg_right hsq (le_of_lt (hlam_pos s hs))
      _ = ‖pathDeriv H s‖ ^ 2 / (Δ s ^ 2 * lam s) := by rw [div_pow, div_div]
  -- Assemble all bounds
  have h1_le : 1 - (Matrix.trace (P 1 * ρ 1)).re ≤
      (∫ s in (0 : ℝ)..1, ‖Matrix.trace (P' s * ρ s)‖) +
      ∫ s in (0 : ℝ)..1, ‖(lam s : ℂ) * Matrix.trace (P s * E s)‖ := by
    rw [intervalIntegral.integral_add
      ((htr1_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
      ((htr2_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)] at hftc
    calc
      1 - (Matrix.trace (P 1 * ρ 1)).re
          = (Matrix.trace (P 0 * ρ 0) - Matrix.trace (P 1 * ρ 1)).re := by
        rw [Complex.sub_re, hODE.init_in_eigenspace]
      _ ≤ ‖Matrix.trace (P 0 * ρ 0) - Matrix.trace (P 1 * ρ 1)‖ := Complex.re_le_norm _
      _ = ‖-((∫ s in (0 : ℝ)..1, Matrix.trace (P' s * ρ s)) +
            ∫ s in (0 : ℝ)..1, (lam s : ℂ) * Matrix.trace (P s * E s))‖ := by
            rw [hftc, neg_sub]
      _ = ‖(∫ s in (0 : ℝ)..1, Matrix.trace (P' s * ρ s)) +
            ∫ s in (0 : ℝ)..1, (lam s : ℂ) * Matrix.trace (P s * E s)‖ := norm_neg _
      _ ≤ ‖∫ s in (0 : ℝ)..1, Matrix.trace (P' s * ρ s)‖ +
            ‖∫ s in (0 : ℝ)..1, (lam s : ℂ) * Matrix.trace (P s * E s)‖ := norm_add_le _ _
      _ ≤ (∫ s in (0 : ℝ)..1, ‖Matrix.trace (P' s * ρ s)‖) +
            ∫ s in (0 : ℝ)..1, ‖(lam s : ℂ) * Matrix.trace (P s * E s)‖ :=
            add_le_add (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
              (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
  have htr1_le : ∫ s in (0 : ℝ)..1, ‖Matrix.trace (P' s * ρ s)‖ ≤
      4 * (∫ s in (0 : ℝ)..1, G s) +
      ∫ u in (0 : ℝ)..1, (lam u * (3 * δ u)) *
        ∫ s in u..1, 2 * ‖P' s‖ * Real.exp (-(Λ s - Λ u)) := by
    have hI_sec1 := (hI_sec1_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      (μ := volume)
    have hI_sec2 := (hI_sec2_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      (μ := volume)
    calc
      ∫ s in (0 : ℝ)..1, ‖Matrix.trace (P' s * ρ s)‖
          ≤ ∫ s in (0 : ℝ)..1, ((2 * G s + 2 * ∫ u in (0 : ℝ)..s,
                Real.exp (-(Λ s - Λ u)) * G u * lam s) +
              2 * ‖P' s‖ * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * (lam u * (3 * δ u))) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              ((htr1_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable.norm)
              (((hI_G.const_mul 2).add (hI_sec1.const_mul 2)).add hI_sec2)
              fun s hs => (htr_P'ρ_bound s hs).trans (add_le_add (hterm1_le s hs) le_rfl)
      _ = 2 * (∫ s in (0 : ℝ)..1, G s) +
            2 * (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * G u * lam s) +
            ∫ s in (0 : ℝ)..1,
              2 * ‖P' s‖ * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * (lam u * (3 * δ u)) := by
            rw [intervalIntegral.integral_add
                ((hI_G.const_mul 2).add (hI_sec1.const_mul 2)) hI_sec2,
              intervalIntegral.integral_add (hI_G.const_mul 2) (hI_sec1.const_mul 2),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ 4 * (∫ s in (0 : ℝ)..1, G s) +
            ∫ u in (0 : ℝ)..1, (lam u * (3 * δ u)) *
              ∫ s in u..1, 2 * ‖P' s‖ * Real.exp (-(Λ s - Λ u)) := by
            rw [hfub2]; linarith [hfub1]
  dsimp only [P, P', Λ] at h1_le htr1_le htr2_le hG_le_H
  linarith [h1_le, htr1_le, htr2_le, hG_le_H]


/-- Constant-Hamiltonian edge case for the noisy ODE: if `H' ≡ 0` and `λ ≡ 0`, fidelity is `1`. -/
public theorem noisy_fidelity_eq_one_of_zero_rate
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    {A : ℝ → ℝ → Matrix ι ι ℂ} {lam : ℝ → ℝ} {ρ : ℝ → Matrix ι ι ℂ}
    (hODE : SatisfiesNoisyPhaseRandomisationODE H ω₀ Δ Δ_m hA A lam ρ)
    (hlam0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, lam s = 0)
    (hH'0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, pathDeriv H s = 0) :
    (Matrix.trace (hA.projector 1 * ρ 1)).re = 1 := by
  have hf_d : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => Matrix.trace (hA.projector t * ρ t)) 0 (Set.Icc 0 1) s := by
    intro s hs
    have hP'0 : pathDeriv hA.projector s = 0 := by
      have hle := hA.projector_deriv_norm_le_sharp hs
      rw [hH'0 s hs, norm_zero, zero_div] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hd := (traceCLMCM.hasFDerivAt.comp_hasDerivWithinAt s
      ((hA.projector_regularity.1 s hs).hasDerivWithinAt.mul (hODE.hasDeriv s hs))).congr
      (f₁ := fun t => Matrix.trace (hA.projector t * ρ t)) (fun _ _ => rfl) rfl
    convert hd using 1
    change (0 : ℂ) = Matrix.trace (pathDeriv hA.projector s * ρ s + hA.projector s *
      ((lam s : ℂ) • (noisyPhaseRandomisationChannel Δ A s (ρ s) - ρ s)))
    rw [hP'0, hlam0 s hs, Complex.ofReal_zero, zero_smul, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, Matrix.trace_zero]
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc_cm (le_refl 0) zero_le_one (le_refl 1) hf_d
    (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_zero] at hftc
  have heq : Matrix.trace (hA.projector 1 * ρ 1) = Matrix.trace (hA.projector 0 * ρ 0) :=
    sub_eq_zero.mp hftc.symm
  rw [heq, hODE.init_in_eigenspace]


end NoisyODEAndLemma11

end Papers.arxiv_2406_03972
