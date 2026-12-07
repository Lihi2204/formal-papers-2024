module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v2, https://arxiv.org/abs/2411.03145. Original paper copyright (c)
   2024 Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2411_03145.FourierDensityL2
public import Papers.arxiv_2411_03145.FourierExamples
public import TauCeti.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.Bochner.LevyInversion
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PositiveDefinite.AddGroup
import TauCeti.Analysis.Sobolev.BesselPotential.Basic

/-!
# Sobolev Compact-Support Regularity, Lévy/Distributional Inversion, and the Bochner Test

Formalizes the remainder of Section 4 (`\label{sec:fullR}`, ll. 1074–1243) of Philipp J. di Dio,
*"Absolutely Continuous Representing Measures of Moment Sequences with an Emphasis on the Regularity
of the Densities"* (`arXiv:2411.03145v2`), proved under standard Lean axioms:

1. **Compactly supported $H^d(\mathbb{R}^n)$ densities** (`ll. 1074–1156`): multi-index
   distributional derivatives `iteratedCoordLineDerivOp`, characterization of `MemSobolev d 2` via
   `iteratedCoordLineDerivOp` and `TauCeti.Wkp volume ⊤ 2 d`, five-way equivalence
   `densityL2Compact_sobolev_tfae`, and uniqueness / compact support / characteristic function
   identities `distDeriv_measure_charSeries_and_compactSupport` for `∂^β μ`.
2. **Lévy inversion and Schwartz-distribution recovery** (`\label{rem:invFourierMeasure}`,
   `eq:levyInversion`, `eq:inverseMeasure`, ll. 1159–1203): univariate Lévy inversion from entire
   characteristic series (`levyInversion_of_isEntireMvCharSeries`), literal sign evaluation
   (`integral_schwartz_neg_eq_inverseMeasure`), explicit sign counterexample
   (`inverseMeasure_sign_counterexample`), and repaired inversion formulas
   (`integral_schwartz_eq_inverseMeasure_neg_exp`, `integral_schwartz_eq_inverseMeasure_neg_arg`).
3. **Bochner test** (`\label{thm:bochnerTest}`, ll. 1211–1243): Hermitian/positive-semidefinite
   matrix characterization `bochnerTest_tfae` and Hermitian symmetry `bochnerTest_hermitian`.

## Main declarations

* `iteratedCoordLineDerivOp`, `fourier_iteratedCoordLineDerivOp`,
  `memSobolev_natCast_iff_forall_iteratedCoordLineDerivOp`, `densityL2Compact_sobolev_tfae`,
  `densityL2Compact_sobolev_wkp_iff`, `distDeriv_measure_charSeries_and_compactSupport`.
* `levyInversion_of_isEntireMvCharSeries`, `levyInversion_half_Ioc_add_Ico_of_isEntireMvCharSeries`,
  `integral_schwartz_eq_inverseMeasure_neg_exp`, `integral_schwartz_eq_inverseMeasure_neg_arg`,
  `integral_schwartz_neg_eq_inverseMeasure`, `inverseMeasure_sign_counterexample`.
* `bochnerTest_tfae`, `bochnerTest_hermitian`.

## Source correspondence (`main.tex`)

* Section 4 Sobolev Corollary (`ll. 1077–1156`): `densityL2Compact_sobolev_tfae`,
  `densityL2Compact_sobolev_wkp_iff`, `distDeriv_measure_charSeries_and_compactSupport`.
* Remark 4.9 (`\label{rem:invFourierMeasure}`, ll. 1159–1203):
  `levyInversion_of_isEntireMvCharSeries`,
  `integral_schwartz_eq_inverseMeasure_neg_exp`, `integral_schwartz_neg_eq_inverseMeasure`,
  `inverseMeasure_sign_counterexample`.
* Theorem 4.10 (`\label{thm:bochnerTest}`, ll. 1211–1243): `bochnerTest_tfae`,
  `bochnerTest_hermitian`.

## Formalization notes

* Equation `(\ref{eq:inverseMeasure})` (ll. 1194–1196): writing `exp(i ⟪x, z⟫)` together with
  `f(z) = \hat\mu(z) = ∫ exp(i ⟪u, z⟫) d\mu(u)` evaluates to `∫ φ(-x) d\mu(x)`
  (`integral_schwartz_neg_eq_inverseMeasure`) rather than `∫ φ(x) d\mu(x)`
  (`inverseMeasure_sign_counterexample`). Replacing `exp(i ⟪x, z⟫)` by `exp(-i ⟪x, z⟫)`
  (`integral_schwartz_eq_inverseMeasure_neg_exp`) or `f(z)` by `f(-z)`
  (`integral_schwartz_eq_inverseMeasure_neg_arg`) recovers `∫ φ(x) d\mu(x)`.
-/

public section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped ENNReal NNReal ContDiff FourierTransform Real LineDeriv SchwartzMap ComplexOrder

private lemma finrank_euclideanSpace_fin' (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp [finrank_euclideanSpace]

/-! ### 1. Distributional Coordinate Derivatives and Compact-Support Sobolev Regularity -/

/-- Multi-index coordinatewise distributional derivative `∂^β f` on tempered distributions
`𝓢'(EuclideanSpace ℝ (Fin n), F)`, given by composing `(∂_{e_j})^[β j]` for `j : Fin n`. -/
noncomputable def iteratedCoordLineDerivOp {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (β : Fin n → ℕ) :
    𝓢'(EuclideanSpace ℝ (Fin n), F) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), F) :=
  Fin.foldr n (fun j T ↦
    (LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), F)
      (EuclideanSpace.single j (1 : ℝ))) ^ β j * T) 1

/-- Definitional unfolding of `Papers.arxiv_2411_03145.iteratedCoordLineDerivOp`. -/
theorem iteratedCoordLineDerivOp_def {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (β : Fin n → ℕ) :
    iteratedCoordLineDerivOp (n := n) (F := F) β = Fin.foldr n (fun j T ↦
      (LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), F)
        (EuclideanSpace.single j (1 : ℝ))) ^ β j * T) 1 := by
  rfl

private lemma foldr_zero_eq_id {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (m : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    Fin.foldr m (fun j T ↦ (LineDeriv.lineDerivOpCLM ℂ
      𝓢'(EuclideanSpace ℝ (Fin n), F) (v j)) ^ 0 * T) 1 = 1 := by
  induction m with
  | zero => simp [Fin.foldr_zero]
  | succ m ih =>
    rw [Fin.foldr_succ, pow_zero, one_mul]
    exact ih (fun j ↦ v j.succ)

/-- The zeroth multi-index derivative `iteratedCoordLineDerivOp 0` is the identity. -/
@[simp, grind =]
theorem iteratedCoordLineDerivOp_zero {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : 𝓢'(EuclideanSpace ℝ (Fin n), F)) :
    iteratedCoordLineDerivOp (0 : Fin n → ℕ) f = f := by
  rw [iteratedCoordLineDerivOp_def]
  change (Fin.foldr n (fun j T ↦ (LineDeriv.lineDerivOpCLM ℂ
    𝓢'(EuclideanSpace ℝ (Fin n), F) (EuclideanSpace.single j (1 : ℝ))) ^ 0 * T) 1) f = f
  rw [foldr_zero_eq_id]; rfl

private lemma hasTemperateGrowth_inner_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : E) :
    (fun x : E ↦ (inner ℝ x m : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_inner_left m)

private lemma hasTemperateGrowth_inner_complex_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : E) (k : ℕ) :
    (fun x : E ↦ (inner ℝ x m : ℂ) ^ k).HasTemperateGrowth :=
  (hasTemperateGrowth_inner_complex m).pow k

private lemma hasTemperateGrowth_prod_inner_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (v : Fin m → E) (d : Fin m → ℕ) :
    (fun ξ : E ↦ ∏ j : Fin m, (inner ℝ ξ (v j) : ℂ) ^ d j).HasTemperateGrowth := by
  classical
  have hfun : (fun ξ : E ↦ ∏ j : Fin m, (inner ℝ ξ (v j) : ℂ) ^ d j) =
      ∏ j : Fin m, fun ξ : E ↦ (inner ℝ ξ (v j) : ℂ) ^ d j := by
    ext ξ; simp
  rw [hfun]
  exact Finset.prod_induction (fun j ξ ↦ (inner ℝ ξ (v j) : ℂ) ^ d j)
    (fun f : E → ℂ ↦ f.HasTemperateGrowth) (fun _ _ hf hg ↦ hf.mul hg)
    (Function.HasTemperateGrowth.const 1) fun j _ ↦
      hasTemperateGrowth_inner_complex_pow (v j) (d j)

private lemma hasTemperateGrowth_monomial_complex {n : ℕ} (β : Fin n → ℕ) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ∏ j : Fin n, (ξ j : ℂ) ^ β j).HasTemperateGrowth := by
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ∏ j : Fin n, (ξ j : ℂ) ^ β j) =
      fun ξ ↦ ∏ j : Fin n, (inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) : ℂ) ^ β j := by
    ext ξ; refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [EuclideanSpace.inner_single_right]
  rw [heq]
  exact hasTemperateGrowth_prod_inner_pow (fun j ↦ EuclideanSpace.single j (1 : ℝ)) β

private lemma fourier_pow_lineDerivOp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (m : E) (k : ℕ) (f : 𝓢'(E, F)) :
    𝓕 (((LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, F) m) ^ k) f) =
      (2 * Real.pi * Complex.I) ^ k •
        TemperedDistribution.smulLeftCLM F (fun ξ : E ↦ (inner ℝ ξ m : ℂ) ^ k) (𝓕 f) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_smul]
    change 𝓕 f = TemperedDistribution.smulLeftCLM F (fun _ : E ↦ (1 : ℂ)) (𝓕 f)
    rw [TemperedDistribution.smulLeftCLM_const, one_smul]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, pow_succ]
    change 𝓕 (∂_{m} (((LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, F) m) ^ k) f)) = _
    rw [TemperedDistribution.fourier_lineDerivOp_eq, ih, map_smul,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
        (hasTemperateGrowth_inner_complex_pow m k) (hasTemperateGrowth_inner_complex m),
      smul_smul, mul_comm (2 * Real.pi * Complex.I)]
    congr 2

private lemma fourier_foldr_lineDerivOp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (m : ℕ) (v : Fin m → E) (d : Fin m → ℕ)
    (f : 𝓢'(E, F)) :
    𝓕 ((Fin.foldr m (fun j T ↦ (LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, F) (v j)) ^ d j * T)
        1) f) =
      (2 * Real.pi * Complex.I) ^ (∑ j : Fin m, d j) •
        TemperedDistribution.smulLeftCLM F
          (fun ξ : E ↦ ∏ j : Fin m, (inner ℝ ξ (v j) : ℂ) ^ d j) (𝓕 f) := by
  induction m with
  | zero =>
    rw [Fin.foldr_zero]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_smul, Finset.prod_empty]
    change 𝓕 f = TemperedDistribution.smulLeftCLM F (fun _ : E ↦ (1 : ℂ)) (𝓕 f)
    rw [TemperedDistribution.smulLeftCLM_const, one_smul]
  | succ m ih =>
    rw [Fin.foldr_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      fourier_pow_lineDerivOp, ih (fun j ↦ v j.succ) (fun j ↦ d j.succ), map_smul,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
        (hasTemperateGrowth_prod_inner_pow (fun j ↦ v j.succ) (fun j ↦ d j.succ))
        (hasTemperateGrowth_inner_complex_pow (v 0) (d 0)),
      smul_smul, Fin.sum_univ_succ, pow_add]
    congr 3; ext ξ
    rw [Pi.mul_apply, Fin.prod_univ_succ, mul_comm]

/-- **Fourier Multiplier Law for `iteratedCoordLineDerivOp`**:
`𝓕 (∂^β f) = (2πi)^{|β|} ξ^β 𝓕 f` on `𝓢'(EuclideanSpace ℝ (Fin n), F)`. -/
theorem fourier_iteratedCoordLineDerivOp {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (β : Fin n → ℕ) (f : 𝓢'(EuclideanSpace ℝ (Fin n), F)) :
    𝓕 (iteratedCoordLineDerivOp β f) =
      (2 * Real.pi * Complex.I) ^ (∑ j : Fin n, β j) •
        TemperedDistribution.smulLeftCLM F
          (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ∏ j : Fin n, (ξ j : ℂ) ^ β j) (𝓕 f) := by
  rw [iteratedCoordLineDerivOp_def,
    fourier_foldr_lineDerivOp n (fun j ↦ EuclideanSpace.single j (1 : ℝ)) β f]
  congr 2; ext ξ; simp [EuclideanSpace.inner_single_right]

private lemma exists_lp_smulLeftCLM_iff_memLp {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℂ} (hψ_tg : ψ.HasTemperateGrowth)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (∃ f' : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        TemperedDistribution.smulLeftCLM ℂ ψ (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
          (f' : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) ↔
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ψ ξ * v ξ) 2
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  constructor
  · rintro ⟨f', hf'⟩
    refine (Lp.memLp f').ae_eq (MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq f'
      (((Lp.memLp v).locallyIntegrable (by norm_num)).continuous_mul hψ_tg.1.continuous)
      fun φ ↦ ?_)
    rw [← hf', MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply hψ_tg]
    rfl
  · intro hmem
    refine ⟨hmem.toLp _, ?_⟩
    ext φ
    rw [MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply hψ_tg,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ by
      simp only [hξ, smul_eq_mul])

private lemma prod_sq_le_one_add_norm_sq_pow {n d : ℕ} (ξ : EuclideanSpace ℝ (Fin n))
    (β : Fin n → ℕ) (hβ : ∑ j : Fin n, β j ≤ d) :
    (∏ j : Fin n, (ξ j ^ 2) ^ β j) ≤ (1 + ‖ξ‖ ^ 2) ^ d := by
  have h1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hle_j (j : Fin n) : ξ j ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
    have hnj : |ξ j| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
    have hsq : ξ j ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [← sq_abs (ξ j)]; exact pow_le_pow_left₀ (abs_nonneg _) hnj 2
    linarith
  calc ∏ j : Fin n, (ξ j ^ 2) ^ β j
      ≤ ∏ j : Fin n, (1 + ‖ξ‖ ^ 2) ^ β j :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
          pow_le_pow_left₀ (sq_nonneg _) (hle_j j) (β j)
    _ = (1 + ‖ξ‖ ^ 2) ^ (∑ j : Fin n, β j) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ (1 + ‖ξ‖ ^ 2) ^ d := pow_right_mono₀ h1 hβ

private noncomputable def sobolevMultiIndexBox (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter fun β ↦ ∑ j, β j ≤ d

private lemma mem_sobolevMultiIndexBox_iff {n d : ℕ} {β : Fin n → ℕ} :
    β ∈ sobolevMultiIndexBox n d ↔ ∑ j, β j ≤ d := by
  simp only [sobolevMultiIndexBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hβ j
  exact Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)).trans hβ)

private lemma one_add_norm_sq_pow_le_sum_prod {n d : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖ξ‖ ^ 2) ^ d ≤ (n + 1 : ℝ) ^ d *
      ∑ β ∈ sobolevMultiIndexBox n d, ∏ j : Fin n, (ξ j ^ 2) ^ β j := by
  classical
  have h0_mem : (0 : Fin n → ℕ) ∈ sobolevMultiIndexBox n d :=
    mem_sobolevMultiIndexBox_iff.mpr (by simp)
  by_cases hn : n = 0
  · subst hn
    have hnorm0 : ‖ξ‖ = 0 := by rw [Subsingleton.elim ξ 0, norm_zero]
    rw [hnorm0, zero_pow two_ne_zero, add_zero, one_pow, Nat.cast_zero, zero_add, one_pow,
      one_mul]
    exact (Finset.single_le_sum (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      h0_mem).trans' (by simp)
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ ξ j ^ 2) hne
    have hnorm_sq : ‖ξ‖ ^ 2 = ∑ j : Fin n, ξ j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]
    have h1_le : 1 + ‖ξ‖ ^ 2 ≤ (n + 1 : ℝ) * max 1 (ξ j₀ ^ 2) := by
      have hle_j : ∑ j : Fin n, ξ j ^ 2 ≤ (n : ℝ) * max 1 (ξ j₀ ^ 2) :=
        (Finset.sum_le_sum fun j _ ↦ (hj₀ j (Finset.mem_univ j)).trans (le_max_right _ _)).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      nlinarith [le_max_left (1 : ℝ) (ξ j₀ ^ 2)]
    have hpow_le : (1 + ‖ξ‖ ^ 2) ^ d ≤ (n + 1 : ℝ) ^ d * (max 1 (ξ j₀ ^ 2)) ^ d :=
      (pow_le_pow_left₀ (by positivity) h1_le d).trans_eq (mul_pow _ _ d)
    refine hpow_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases le_total (ξ j₀ ^ 2) 1 with hmax | hmax
    · rw [max_eq_left hmax, one_pow]
      exact (Finset.single_le_sum (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
        h0_mem).trans' (by simp)
    · rw [max_eq_right hmax]
      let β₀ : Fin n → ℕ := Pi.single j₀ d
      have hβ₀_mem : β₀ ∈ sobolevMultiIndexBox n d :=
        mem_sobolevMultiIndexBox_iff.mpr (by simp [β₀])
      have hβ₀_val : (∏ j : Fin n, (ξ j ^ 2) ^ β₀ j) = (ξ j₀ ^ 2) ^ d := by
        rw [Finset.prod_eq_single j₀ (fun k _ hk ↦ by simp [β₀, hk])
          (fun h ↦ False.elim (h (Finset.mem_univ j₀)))]
        simp [β₀]
      rw [← hβ₀_val]
      exact Finset.single_le_sum (f := fun β : Fin n → ℕ ↦ ∏ j : Fin n, (ξ j ^ 2) ^ β j)
        (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) hβ₀_mem

private lemma memLp_two_mul_one_add_norm_sq_iff {n d : ℕ} (v : EuclideanSpace ℝ (Fin n) → ℂ) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((1 + ‖ξ‖ ^ 2) ^ ((d : ℝ) / 2) : ℝ) • v ξ) 2 volume ↔
      ∀ β : Fin n → ℕ, (∑ j : Fin n, β j) ≤ d →
        MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (∏ j : Fin n, (ξ j : ℂ) ^ β j) * v ξ) 2
          volume := by
  classical
  have hcont_pos (r : ℝ) : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ r) :=
    (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖ξ‖ ^ 2).rpow_const
      fun _ ↦ Or.inl (by positivity)
  have hmeas_v (hv : AEStronglyMeasurable v volume) :
      AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((1 + ‖ξ‖ ^ 2) ^ ((d : ℝ) / 2) : ℝ) • v ξ) volume :=
    (hcont_pos ((d : ℝ) / 2)).aestronglyMeasurable.smul hv
  have hmeas_β (β : Fin n → ℕ) (hv : AEStronglyMeasurable v volume) :
      AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (∏ j : Fin n, (ξ j : ℂ) ^ β j) * v ξ) volume :=
    (hasTemperateGrowth_monomial_complex β).1.continuous.aestronglyMeasurable.mul hv
  have hv_of_smul (h : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((1 + ‖ξ‖ ^ 2) ^ ((d : ℝ) / 2) : ℝ) • v ξ) volume) : AEStronglyMeasurable v volume := by
    refine ((hcont_pos (-(d : ℝ) / 2)).aestronglyMeasurable.smul h).congr
      (.of_forall fun ξ ↦ ?_)
    change ((1 + ‖ξ‖ ^ 2) ^ (-(d : ℝ) / 2)) • (((1 + ‖ξ‖ ^ 2) ^ ((d : ℝ) / 2)) • v ξ) = v ξ
    rw [smul_smul, ← Real.rpow_add (by positivity),
      show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_smul]
  have hsq_bessel (ξ : EuclideanSpace ℝ (Fin n)) :
      ‖((1 + ‖ξ‖ ^ 2) ^ ((d : ℝ) / 2) : ℝ) • v ξ‖ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ d * ‖v ξ‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity), show ((d : ℝ) / 2) * (2 : ℕ) = (d : ℝ) by norm_cast; ring,
      Real.rpow_natCast]
  have hsq_mon (β : Fin n → ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
      ‖(∏ j : Fin n, (ξ j : ℂ) ^ β j) * v ξ‖ ^ 2 =
        (∏ j : Fin n, (ξ j ^ 2) ^ β j) * ‖v ξ‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, mul_comm, pow_mul, sq_abs]
  constructor
  · intro hL2 β hβ
    have hv_m : AEStronglyMeasurable v volume := hv_of_smul hL2.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm (hmeas_β β hv_m)]
    have hL2_int := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
    refine hL2_int.mono' ((hmeas_β β hv_m).norm.pow 2) (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hsq_mon, hsq_bessel]
    exact mul_le_mul_of_nonneg_right (prod_sq_le_one_add_norm_sq_pow ξ β hβ) (sq_nonneg _)
  · intro hβ_all
    have hv_m : AEStronglyMeasurable v volume := by
      have h0 := (hβ_all 0 (by simp)).aestronglyMeasurable
      exact h0.congr (.of_forall fun ξ ↦ by simp)
    rw [memLp_two_iff_integrable_sq_norm (hmeas_v hv_m)]
    have hint_sum : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (n + 1 : ℝ) ^ d * ∑ β ∈ sobolevMultiIndexBox n d,
          ‖(∏ j, (ξ j : ℂ) ^ β j) * v ξ‖ ^ 2) volume :=
      (integrable_finsetSum (sobolevMultiIndexBox n d) fun β hβ ↦
        (memLp_two_iff_integrable_sq_norm (hmeas_β β hv_m)).mp
          (hβ_all β (mem_sobolevMultiIndexBox_iff.mp hβ))).const_mul _
    refine hint_sum.mono' ((hmeas_v hv_m).norm.pow 2) (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hsq_bessel]
    calc (1 + ‖ξ‖ ^ 2) ^ d * ‖v ξ‖ ^ 2
        ≤ ((n + 1 : ℝ) ^ d * ∑ β ∈ sobolevMultiIndexBox n d,
            ∏ j : Fin n, (ξ j ^ 2) ^ β j) * ‖v ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (one_add_norm_sq_pow_le_sum_prod ξ) (sq_nonneg _)
      _ = (n + 1 : ℝ) ^ d * ∑ β ∈ sobolevMultiIndexBox n d,
            ‖(∏ j, (ξ j : ℂ) ^ β j) * v ξ‖ ^ 2 := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun β _ ↦ (hsq_mon β ξ).symm

/-- For any `u : Lp ℂ 2 volume` on `EuclideanSpace ℝ (Fin n)` and `d : ℕ`, `u` lies in the
Bessel-potential Sobolev space `H^d(ℝⁿ)` (`MemSobolev (d : ℝ) 2`) iff every distributional
partial derivative `iteratedCoordLineDerivOp β u` (`|β| ≤ d`) lies in `L²(ℝⁿ, ℂ)`. -/
theorem memSobolev_natCast_iff_forall_iteratedCoordLineDerivOp {n : ℕ} (d : ℕ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    TemperedDistribution.MemSobolev (d : ℝ) 2
        (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ↔
      ∀ β : Fin n → ℕ, (∑ j : Fin n, β j) ≤ d →
        ∃ Dβ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
          iteratedCoordLineDerivOp β (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
            (Dβ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  obtain ⟨v, hv⟩ := TemperedDistribution.memSobolev_zero_iff_exists_fourier.mp
    (TemperedDistribution.memSobolev_zero_iff.mpr ⟨u, rfl⟩)
  have hsob_v : TemperedDistribution.MemSobolev (d : ℝ) 2
      (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ↔
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((1 + ‖ξ‖ ^ 2) ^ ((d : ℝ) / 2) : ℝ) • (v ξ : ℂ)) 2 volume := by
    rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier, hv]
    have htg : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((1 + ‖ξ‖ ^ 2) ^ ((d : ℝ) / 2) : ℝ)).HasTemperateGrowth := by fun_prop
    have htc : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (((1 + ‖ξ‖ ^ 2) ^ ((d : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp htg
    simpa [Complex.real_smul] using exists_lp_smulLeftCLM_iff_memLp htc v
  have hderiv_v (β : Fin n → ℕ) :
      (∃ Dβ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
          iteratedCoordLineDerivOp β (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
            (Dβ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) ↔
        MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (∏ j : Fin n, (ξ j : ℂ) ^ β j) * v ξ) 2 volume := by
    rw [← TemperedDistribution.memSobolev_zero_iff,
      TemperedDistribution.memSobolev_zero_iff_exists_fourier, fourier_iteratedCoordLineDerivOp, hv]
    have hc : (2 * Real.pi * Complex.I) ^ (∑ j : Fin n, β j) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    have hsc : (∃ f' : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        (2 * Real.pi * Complex.I) ^ (∑ j : Fin n, β j) •
          TemperedDistribution.smulLeftCLM ℂ
            (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ∏ j : Fin n, (ξ j : ℂ) ^ β j)
            (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = (f' : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) ↔
        (∃ f'' : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
          TemperedDistribution.smulLeftCLM ℂ
            (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ∏ j : Fin n, (ξ j : ℂ) ^ β j)
            (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
              (f'' : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) := by
      constructor
      · rintro ⟨f', hf'⟩
        refine ⟨((2 * Real.pi * Complex.I) ^ (∑ j : Fin n, β j))⁻¹ • f', ?_⟩
        rw [MeasureTheory.Lp.toTemperedDistribution_smul, ← hf', smul_smul, inv_mul_cancel₀ hc,
          one_smul]
      · rintro ⟨f'', hf''⟩
        refine ⟨(2 * Real.pi * Complex.I) ^ (∑ j : Fin n, β j) • f'', ?_⟩
        rw [MeasureTheory.Lp.toTemperedDistribution_smul, hf'']
    exact hsc.trans (exists_lp_smulLeftCLM_iff_memLp (hasTemperateGrowth_monomial_complex β) v)
  rw [hsob_v, memLp_two_mul_one_add_norm_sq_iff]
  exact forall₂_congr fun β _ ↦ (hderiv_v β).symm

private lemma memLp_comp_smul {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℂ} {r : ℝ} (hr : r ≠ 0)
    (h : MemLp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ F (r • ξ)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hmap : Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ r • x) volume =
      ENNReal.ofReal |(r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| •
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    Measure.map_addHaar_smul volume hr
  have hmem_map : MemLp F 2 (Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ r • x) volume) :=
    hmap ▸ h.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff hmem_map.aestronglyMeasurable
    (continuous_const_smul r).aemeasurable).mp hmem_map

private lemma fourier_toTemperedDistribution_of_real_density {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s)) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_l2 : MemLp g 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hg_int : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hrep : RepresentsMvMoments
      (volume.withDensity fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (g x)) s)
    (hg_nonneg : ∀ᵐ x ∂volume, 0 ≤ g x) :
    ∃ v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      (v : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
        (fun ξ ↦ mvCharSeriesReal (ofRealSeq s) ((-2 * Real.pi) • ξ)) ∧
      𝓕 ((Complex.ofRealCLM.compLp (hg_l2.toLp g) : Lp ℂ 2 volume) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  have hg_c_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (g x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hg_int
  have hf_l2 : MemLp (mvCharSeriesReal (ofRealSeq s)) 2 volume :=
    (g_eq_fourierMomentDensityL2 hs hg_l2 hg_nonneg hrep).1
  have hneg2pi : (-2 * Real.pi : ℝ) ≠ 0 := by linarith [Real.pi_pos]
  have hv_l2 : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      mvCharSeriesReal (ofRealSeq s) ((-2 * Real.pi) • ξ)) 2 volume :=
    memLp_comp_smul hneg2pi hf_l2
  refine ⟨hv_l2.toLp _, hv_l2.coeFn_toLp, ?_⟩
  ext φ
  have hu_ae : (Complex.ofRealCLM.compLp (hg_l2.toLp g) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ (g x : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hg_l2.toLp g), hg_l2.coeFn_toLp] with
      x hx1 hx2
    simp [hx1, hx2]
  rw [MeasureTheory.Lp.fourier_toTemperedDistribution_apply _ hg_c_int hu_ae φ,
    MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (hv_l2.coeFn_toLp.mono fun ξ hξ ↦ ?_)
  dsimp only; rw [hξ]; dsimp only; congr 1
  rw [Real.fourier_eq', ← charFun_eq_mvCharSeriesReal_of_representsMvMoments hs hrep, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul₀
      hg_l2.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hg_nonneg.mono fun x hx ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal hx, smul_eq_mul, Complex.real_smul,
    real_inner_smul_right, mul_comm]

private lemma memLp_comp_neg_two_pi_iff {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℂ} :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ F ((-2 * Real.pi) • ξ)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin n))) ↔
      MemLp F 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hneg2pi : (-2 * Real.pi : ℝ) ≠ 0 := by linarith [Real.pi_pos]
  have hinv_ne : ((-2 * Real.pi)⁻¹ : ℝ) ≠ 0 := inv_ne_zero hneg2pi
  constructor
  · intro h
    exact (memLp_comp_smul hinv_ne h).ae_eq (.of_forall fun z ↦ by
      rw [smul_smul, mul_inv_cancel₀ hneg2pi, one_smul])
  · exact memLp_comp_smul hneg2pi

private lemma memLp_monomial_mul_comp_neg_two_pi_iff {n : ℕ} (β : Fin n → ℕ)
    (F : EuclideanSpace ℝ (Fin n) → ℂ) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (∏ j, (ξ j : ℂ) ^ β j) * F ((-2 * Real.pi) • ξ)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin n))) ↔
      MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ (∏ j, (z j : ℂ) ^ β j) * F z) 2
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [← memLp_comp_neg_two_pi_iff (F := fun z ↦ (∏ j, (z j : ℂ) ^ β j) * F z)]
  let c : ℂ := ((-2 * Real.pi : ℝ) : ℂ) ^ (∑ j : Fin n, β j)
  have hc : c ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by linarith [Real.pi_pos]))
  have hfn : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (∏ j, (((-2 * Real.pi) • ξ) j : ℂ) ^ β j) * F ((-2 * Real.pi) • ξ)) =
      c • fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (∏ j, (ξ j : ℂ) ^ β j) * F ((-2 * Real.pi) • ξ) := by
    ext ξ; simp only [Pi.smul_apply, smul_eq_mul, PiLp.smul_apply, Complex.ofReal_mul, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, c]; ring
  rw [hfn]
  exact ⟨fun h ↦ h.const_smul c, fun h ↦ (h.const_smul c⁻¹).ae_eq (.of_forall fun ξ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul])⟩

/-- **Section 4 Compact-Support $H^d(\mathbb{R}^n)$ Sobolev Corollary (`main.tex:1077-1156`)**:
five-way equivalence characterizing real moment sequences `s` represented by a nonnegative compactly
supported Sobolev density `g ∈ H^d(ℝⁿ)` (`d : ℕ`). -/
theorem densityL2Compact_sobolev_tfae (n d : ℕ) (s : (Fin n → ℕ) → ℝ) :
    List.TFAE
      [ IsEntireMvCharSeries (ofRealSeq s) ∧
          ∃ hf : MemLp (mvCharSeriesReal (ofRealSeq s)) 2 volume,
            (∀ β : Fin n → ℕ, (∑ j : Fin n, β j) ≤ d →
              MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦
                (∏ j, (x j : ℂ) ^ β j) * mvCharSeriesReal (ofRealSeq s) x) 2 volume) ∧
            (∀ᵐ x ∂volume,
              0 ≤ (fourierMomentDensityL2 hf x).re ∧ (fourierMomentDensityL2 hf x).im = 0) ∧
            ∃ c : ℝ, 0 ≤ c ∧ ∀ᵐ x ∂volume, x ∉ centeredBox c → fourierMomentDensityL2 hf x = 0,
        IsEntireMvCharSeries (ofRealSeq s) ∧
          ∃ hf : MemLp (mvCharSeriesReal (ofRealSeq s)) 2 volume,
            (∀ β : Fin n → ℕ, (∑ j : Fin n, β j) ≤ d →
              MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦
                (∏ j, (x j : ℂ) ^ β j) * mvCharSeriesReal (ofRealSeq s) x) 2 volume) ∧
            (∀ᵐ x ∂volume,
              0 ≤ (fourierMomentDensityL2 hf x).re ∧ (fourierMomentDensityL2 hf x).im = 0) ∧
            ∃ c : ℝ, 0 ≤ c ∧ ∀ j : Fin n, ∃ L : ℝ,
              Tendsto (fun k : ℕ ↦ (s (fun i ↦ if i = j then 2 * k else 0)) ^
                (1 / (2 * k : ℝ))) atTop (𝓝 L) ∧ L ≤ c,
        (∀ β : Fin n → ℕ, (∑ j : Fin n, β j) ≤ d →
            IsEntireMvCharSeries (ofRealSeq (mvMomentDeriv β s)) ∧
              MemLp (mvCharSeriesReal (ofRealSeq (mvMomentDeriv β s))) 2 volume) ∧
          ∃ hf : MemLp (mvCharSeriesReal (ofRealSeq s)) 2 volume,
            (∀ᵐ x ∂volume,
              0 ≤ (fourierMomentDensityL2 hf x).re ∧ (fourierMomentDensityL2 hf x).im = 0) ∧
            ∃ c : ℝ, 0 ≤ c ∧ ∀ᵐ x ∂volume, x ∉ centeredBox c → fourierMomentDensityL2 hf x = 0,
        (∀ β : Fin n → ℕ, (∑ j : Fin n, β j) ≤ d →
            IsEntireMvCharSeries (ofRealSeq (mvMomentDeriv β s)) ∧
              MemLp (mvCharSeriesReal (ofRealSeq (mvMomentDeriv β s))) 2 volume) ∧
          ∃ hf : MemLp (mvCharSeriesReal (ofRealSeq s)) 2 volume,
            (∀ᵐ x ∂volume,
              0 ≤ (fourierMomentDensityL2 hf x).re ∧ (fourierMomentDensityL2 hf x).im = 0) ∧
            ∃ c : ℝ, 0 ≤ c ∧ ∀ j : Fin n, ∃ L : ℝ,
              Tendsto (fun k : ℕ ↦ (s (fun i ↦ if i = j then 2 * k else 0)) ^
                (1 / (2 * k : ℝ))) atTop (𝓝 L) ∧ L ≤ c,
        IsDeterminateMvMomentSeq s ∧
          ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
            0 ≤ c ∧ ∃ hg : MemLp g 2 volume,
              (∀ᵐ x ∂volume, 0 ≤ g x) ∧
              (∀ᵐ x ∂volume, x ∉ centeredBox c → g x = 0) ∧
              RepresentsMvMoments
                (volume.withDensity fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (g x)) s ∧
              ∀ β : Fin n → ℕ, (∑ j : Fin n, β j) ≤ d →
                ∃ Dβ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
                  iteratedCoordLineDerivOp β
                    ((Complex.ofRealCLM.compLp (hg.toLp g) : Lp ℂ 2 volume) :
                      𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
                    (Dβ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ] := by
  have hmem_deriv (β : Fin n → ℕ) :
      MemLp (mvCharSeriesReal (ofRealSeq (mvMomentDeriv β s))) 2 volume ↔
        MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦
          (∏ j, (x j : ℂ) ^ β j) * mvCharSeriesReal (ofRealSeq s) x) 2 volume := by
    let c : ℂ := (-Complex.I) ^ (∑ j : Fin n, β j)
    have hc : c ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
    have heq : mvCharSeriesReal (ofRealSeq (mvMomentDeriv β s)) = c •
        fun x : EuclideanSpace ℝ (Fin n) ↦
          (∏ j, (x j : ℂ) ^ β j) * mvCharSeriesReal (ofRealSeq s) x :=
      funext fun x ↦ by
        dsimp only [Pi.smul_apply, smul_eq_mul, c]; rw [mvCharSeriesReal_mvMomentDeriv, mul_assoc]
    rw [heq]
    exact ⟨fun h ↦ (h.const_smul c⁻¹).ae_eq (.of_forall fun x ↦ by
        dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]),
      fun h ↦ h.const_smul c⟩
  tfae_have 1 ↔ 3 := by
    constructor
    · rintro ⟨hs, hf, hβ_l2, hnn, hsupp⟩
      refine ⟨fun β hβ ↦ ⟨isEntireMvCharSeries_mvMomentDeriv hs β,
        (hmem_deriv β).mpr (hβ_l2 β hβ)⟩, hf, hnn, hsupp⟩
    · rintro ⟨hβ_all, hf, hnn, hsupp⟩
      have h0 := hβ_all 0 (by simp)
      rw [mvMomentDeriv_zero] at h0
      exact ⟨h0.1, hf, fun β hβ ↦ (hmem_deriv β).mp (hβ_all β hβ).2, hnn, hsupp⟩
  tfae_have 2 ↔ 4 := by
    constructor
    · rintro ⟨hs, hf, hβ_l2, hnn, hlim⟩
      refine ⟨fun β hβ ↦ ⟨isEntireMvCharSeries_mvMomentDeriv hs β,
        (hmem_deriv β).mpr (hβ_l2 β hβ)⟩, hf, hnn, hlim⟩
    · rintro ⟨hβ_all, hf, hnn, hlim⟩
      have h0 := hβ_all 0 (by simp)
      rw [mvMomentDeriv_zero] at h0
      exact ⟨h0.1, hf, fun β hβ ↦ (hmem_deriv β).mp (hβ_all β hβ).2, hnn, hlim⟩
  tfae_have 1 ↔ 2 := by
    constructor
    · rintro ⟨hs, hf, hβ_l2, hnn, hsupp⟩
      have h12 := (densityL2Compact_tfae n s).out 1 2
      obtain ⟨_, _, _, hlim⟩ := h12.mp ⟨hs, hf, hnn, hsupp⟩
      exact ⟨hs, hf, hβ_l2, hnn, hlim⟩
    · rintro ⟨hs, hf, hβ_l2, hnn, hlim⟩
      have h21 := (densityL2Compact_tfae n s).out 2 1
      obtain ⟨_, _, _, hsupp⟩ := h21.mp ⟨hs, hf, hnn, hlim⟩
      exact ⟨hs, hf, hβ_l2, hnn, hsupp⟩
  tfae_have 1 → 5 := by
    rintro ⟨hs, hf, hβ_l2, hnn, hsupp⟩
    have h13 := (densityL2Compact_tfae n s).out 1 3
    obtain ⟨hdet, g, c, hc, hg_l2, hg_nn, hg_supp, hrep⟩ := h13.mp ⟨hs, hf, hnn, hsupp⟩
    have hg_int : Integrable g volume := ⟨hg_l2.aestronglyMeasurable, by
      have := hrep.isFiniteMeasure
      rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae (hg_nn.mono fun x hx ↦
        Real.eNorm_of_nonneg hx), ← Measure.restrict_univ (μ := volume),
        ← withDensity_apply' _ Set.univ]
      exact measure_lt_top _ Set.univ⟩
    obtain ⟨v, hv_ae, hv_four⟩ :=
      fourier_toTemperedDistribution_of_real_density hs hg_l2 hg_int hrep hg_nn
    refine ⟨hdet, g, c, hc, hg_l2, hg_nn, hg_supp, hrep, fun β hβ ↦ ?_⟩
    have hmem_v : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (∏ j, (ξ j : ℂ) ^ β j) * v ξ) 2 volume := by
      refine ((memLp_monomial_mul_comp_neg_two_pi_iff β
        (mvCharSeriesReal (ofRealSeq s))).mpr (hβ_l2 β hβ)).ae_eq
        (hv_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    rw [← TemperedDistribution.memSobolev_zero_iff,
      TemperedDistribution.memSobolev_zero_iff_exists_fourier,
      fourier_iteratedCoordLineDerivOp, hv_four]
    obtain ⟨f', hf'⟩ := (exists_lp_smulLeftCLM_iff_memLp
      (hasTemperateGrowth_monomial_complex β) v).mpr hmem_v
    refine ⟨(2 * Real.pi * Complex.I) ^ (∑ j : Fin n, β j) • f', ?_⟩
    rw [MeasureTheory.Lp.toTemperedDistribution_smul, hf']
  tfae_have 5 → 1 := by
    rintro ⟨hdet, g, c, hc, hg_l2, hg_nn, hg_supp, hrep, hDβ⟩
    have h31 := (densityL2Compact_tfae n s).out 3 1
    obtain ⟨hs, hf, hnn, hsupp⟩ := h31.mp ⟨hdet, g, c, hc, hg_l2, hg_nn, hg_supp, hrep⟩
    have hg_int : Integrable g volume := ⟨hg_l2.aestronglyMeasurable, by
      have := hrep.isFiniteMeasure
      rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae (hg_nn.mono fun x hx ↦
        Real.eNorm_of_nonneg hx), ← Measure.restrict_univ (μ := volume),
        ← withDensity_apply' _ Set.univ]
      exact measure_lt_top _ Set.univ⟩
    obtain ⟨v, hv_ae, hv_four⟩ :=
      fourier_toTemperedDistribution_of_real_density hs hg_l2 hg_int hrep hg_nn
    refine ⟨hs, hf, fun β hβ ↦ ?_, hnn, hsupp⟩
    obtain ⟨Dβ, hD⟩ := hDβ β hβ
    have hfour_D : ∃ f' : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        TemperedDistribution.smulLeftCLM ℂ
          (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ∏ j, (ξ j : ℂ) ^ β j)
          (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = (f' : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
      have h0 : ∃ f₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
          𝓕 ((Dβ : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
            (f₀ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :=
        TemperedDistribution.memSobolev_zero_iff_exists_fourier.mp
          (TemperedDistribution.memSobolev_zero_iff.mpr ⟨Dβ, rfl⟩)
      obtain ⟨f₀, hf₀⟩ := h0
      have hc0 : (2 * Real.pi * Complex.I) ^ (∑ j : Fin n, β j) ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      refine ⟨((2 * Real.pi * Complex.I) ^ (∑ j : Fin n, β j))⁻¹ • f₀, ?_⟩
      rw [MeasureTheory.Lp.toTemperedDistribution_smul, ← hf₀, ← hD,
        fourier_iteratedCoordLineDerivOp, hv_four, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hmem_v := (exists_lp_smulLeftCLM_iff_memLp (hasTemperateGrowth_monomial_complex β) v).mp
      hfour_D
    exact (memLp_monomial_mul_comp_neg_two_pi_iff β
      (mvCharSeriesReal (ofRealSeq s))).mp (hmem_v.ae_eq (hv_ae.mono fun ξ hξ ↦ by
        dsimp only; rw [hξ]))
  tfae_finish

/-- Equivalence between the multi-index distributional derivative characterization in
`densityL2Compact_sobolev_tfae` `(v)`, Mathlib's Bessel-potential Sobolev space `MemSobolev d 2`,
`TauCeti.realSobolevFunctions`, and `TauCeti.Wkp volume ⊤ 2 d`. -/
theorem densityL2Compact_sobolev_wkp_iff {n d : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : MemLp g 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    List.TFAE
      [ ∀ β : Fin n → ℕ, (∑ j : Fin n, β j) ≤ d →
          ∃ Dβ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
            iteratedCoordLineDerivOp β
              ((Complex.ofRealCLM.compLp (hg.toLp g) : Lp ℂ 2 volume) :
                𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
              (Dβ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)),
        TemperedDistribution.MemSobolev (d : ℝ) 2
          ((Complex.ofRealCLM.compLp (hg.toLp g) : Lp ℂ 2 volume) :
            𝓢'(EuclideanSpace ℝ (Fin n), ℂ)),
        g ∈ TemperedDistribution.realSobolevFunctions (EuclideanSpace ℝ (Fin n)) d 2,
        ∃ w : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 d,
          (TauCeti.Wkp.value d w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] g ] := by
  tfae_have 1 ↔ 2 := (memSobolev_natCast_iff_forall_iteratedCoordLineDerivOp d _).symm
  tfae_have 2 ↔ 4 := by
    have h2 := MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq
      (E := EuclideanSpace ℝ (Fin n)) (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top d
      (hg.toLp g)
    refine h2.trans (exists_congr fun w ↦ ⟨fun h ↦ h.trans hg.coeFn_toLp,
      fun h ↦ h.trans hg.coeFn_toLp.symm⟩)
  tfae_have 2 → 3 := fun h ↦ TemperedDistribution.mem_realSobolevFunctions.mpr ⟨hg.toLp g,
    hg.coeFn_toLp, h⟩
  tfae_have 3 → 2 := by
    intro h
    obtain ⟨u, hu_ae, hu_sob⟩ := TemperedDistribution.mem_realSobolevFunctions.mp h
    have heq : u = hg.toLp g := Lp.ext (hu_ae.trans hg.coeFn_toLp.symm)
    rwa [← heq]
  tfae_finish

private lemma apply_foldr_lineDerivOp_vanish {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (m : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin n)) (d : Fin m → ℕ)
    (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (hf : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), tsupport ψ ⊆ U → f ψ = 0)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hψ : tsupport ψ ⊆ U) :
    ((Fin.foldr m (fun j T ↦ (LineDeriv.lineDerivOpCLM ℂ
      𝓢'(EuclideanSpace ℝ (Fin n), ℂ) (v j)) ^ d j * T) 1) f) ψ = 0 := by
  have hstep (w : EuclideanSpace ℝ (Fin n)) (g : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (hg : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), tsupport φ ⊆ U → g φ = 0)
      (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hφ : tsupport φ ⊆ U) : (∂_{w} g) φ = 0 := by
    rw [TemperedDistribution.lineDerivOp_apply_apply]
    refine hg (-∂_{w} φ) ?_
    have hcoe : (⇑(-∂_{w} φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))) =
        -(⇑(∂_{w} φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))) := rfl
    change tsupport (⇑(-∂_{w} φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))) ⊆ U
    rw [hcoe, tsupport_neg]
    exact (SchwartzMap.tsupport_lineDerivOp_subset w φ).trans hφ
  have hpow (w : EuclideanSpace ℝ (Fin n)) (k : ℕ) (g : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (hg : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), tsupport φ ⊆ U → g φ = 0) :
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), tsupport φ ⊆ U →
        (((LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) w) ^ k) g) φ =
          0 := by
    induction k generalizing g with
    | zero => simpa using hg
    | succ k ih =>
      intro φ hφ
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact hstep w _ (ih g hg) φ hφ
  induction m generalizing ψ with
  | zero => simp only [Fin.foldr_zero, one_apply_eq_self]; exact hf ψ hψ
  | succ m ih =>
    rw [Fin.foldr_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact hpow (v 0) (d 0) _ (fun φ hφ ↦ ih (fun j ↦ v j.succ) (fun j ↦ d j.succ) φ hφ) ψ hψ

/-- **Distributional Derivatives of Compactly Supported $H^d$ Measures (`main.tex:1154-1156`)**:
for a nonnegative representing density `g ∈ H^d(ℝⁿ)` supported in `centeredBox c` (`μ = g dx`),
each `∂^β μ` (`|β| ≤ d`) is uniquely represented by an `L² ∩ L¹` function `Dβ` supported in
`centeredBox c` whose characteristic function is `f_β = mvCharSeriesReal (ofRealSeq (mvMomentDeriv
β s))` and whose moments equal `mvComplexMomentDeriv β (ofRealSeq s)`. -/
theorem distDeriv_measure_charSeries_and_compactSupport {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg_l2 : MemLp g 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hg_nn : ∀ᵐ x ∂volume, 0 ≤ g x)
    (hg_supp : ∀ᵐ x ∂volume, x ∉ centeredBox c → g x = 0)
    (hrep : RepresentsMvMoments
      (volume.withDensity fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (g x)) s)
    (β : Fin n → ℕ) {Dβ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hDβ : iteratedCoordLineDerivOp β
      ((Complex.ofRealCLM.compLp (hg_l2.toLp g) : Lp ℂ 2 volume) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = (Dβ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) :
    let μ := volume.withDensity fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (g x)
    have : IsFiniteMeasure μ := hrep.isFiniteMeasure
    μ.toTemperedDistribution =
        ((Complex.ofRealCLM.compLp (hg_l2.toLp g) : Lp ℂ 2 volume) :
          𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ∧
      (∀ Dβ' : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        iteratedCoordLineDerivOp β μ.toTemperedDistribution =
          (Dβ' : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) → Dβ' = Dβ) ∧
      (∀ᵐ x ∂volume, x ∉ centeredBox c → Dβ x = 0) ∧
      Integrable (Dβ : EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      (∀ z : EuclideanSpace ℝ (Fin n),
        (∫ x : EuclideanSpace ℝ (Fin n),
          Complex.exp ((inner ℝ x z : ℂ) * Complex.I) * Dβ x) =
          mvCharSeriesReal (ofRealSeq (mvMomentDeriv β s)) z) ∧
      (∀ α : Fin n → ℕ,
        Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          (∏ j, (x j : ℂ) ^ α j) * Dβ x) volume ∧
        mvComplexMomentDeriv β (ofRealSeq s) α =
          ∫ x : EuclideanSpace ℝ (Fin n), (∏ j, (x j : ℂ) ^ α j) * Dβ x) := by
  classical
  intro μ
  have : IsFiniteMeasure μ := hrep.isFiniteMeasure
  have hu_eq : μ.toTemperedDistribution =
      ((Complex.ofRealCLM.compLp (hg_l2.toLp g) : Lp ℂ 2 volume) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    ext φ
    rw [MeasureTheory.Measure.toTemperedDistribution_apply μ,
      MeasureTheory.Lp.toTemperedDistribution_ofRealCLM_compLp_apply]
    dsimp only [μ]
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hg_l2.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (hg_nn.mp (hg_l2.coeFn_toLp.mono fun x hx1 hx2 ↦ ?_))
    dsimp only
    rw [ENNReal.toReal_ofReal hx2, Complex.real_smul, hx1, mul_comm]
  have huniq : ∀ Dβ' : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      iteratedCoordLineDerivOp β μ.toTemperedDistribution =
        (Dβ' : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) → Dβ' = Dβ := by
    intro Dβ' hDβ'
    rw [hu_eq, hDβ] at hDβ'
    let T := MeasureTheory.Lp.toTemperedDistributionCLM ℂ
      (volume : Measure (EuclideanSpace ℝ (Fin n))) 2
    have hker : Dβ' - Dβ ∈ LinearMap.ker
        (T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →ₗ[ℂ]
          𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
      change T (Dβ' - Dβ) = 0
      rw [map_sub, MeasureTheory.Lp.toTemperedDistributionCLM_apply,
        MeasureTheory.Lp.toTemperedDistributionCLM_apply, hDβ', sub_self]
    rw [MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot, Submodule.mem_bot,
      sub_eq_zero] at hker
    exact hker
  have hu_ae : (Complex.ofRealCLM.compLp (hg_l2.toLp g) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ (g x : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hg_l2.toLp g), hg_l2.coeFn_toLp] with
      x hx1 hx2
    simp [hx1, hx2]
  have hsupp_Dβ : ∀ᵐ x ∂volume, x ∉ centeredBox c → Dβ x = 0 := by
    let U : Set (EuclideanSpace ℝ (Fin n)) := (centeredBox c)ᶜ
    have hU_open : IsOpen U := (isCompact_centeredBox c).isClosed.isOpen_compl
    have hu_vanish : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), tsupport ψ ⊆ U →
        ((Complex.ofRealCLM.compLp (hg_l2.toLp g) : Lp ℂ 2 volume) :
          𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ψ = 0 := by
      intro ψ hψ
      rw [MeasureTheory.Lp.toTemperedDistribution_apply]
      refine integral_eq_zero_of_ae (hu_ae.mp (hg_supp.mono fun x hxg hxu ↦ ?_))
      by_cases hmem : x ∈ centeredBox c
      · have hnot : x ∉ tsupport ψ := fun ht ↦ hψ ht hmem
        simp [image_eq_zero_of_notMem_tsupport hnot]
      · simp [hxu, hxg hmem]
    refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp Dβ).locallyIntegrable (by norm_num)).locallyIntegrableOn U)
      fun φ hφ hφ_supp hφ_U ↦ ?_
    let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
      (hφ_supp.toSchwartzMap hφ).postcompCLM Complex.ofRealCLM
    have hψ_U : tsupport ψ ⊆ U := (tsupport_comp_subset Complex.ofReal_zero _).trans hφ_U
    have hD_van : (Dβ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ψ = 0 := by
      rw [← hDβ, iteratedCoordLineDerivOp_def]
      exact apply_foldr_lineDerivOp_vanish n (fun j ↦ EuclideanSpace.single j (1 : ℝ)) β
        ((Complex.ofRealCLM.compLp (hg_l2.toLp g) : Lp ℂ 2 volume) :
          𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) hu_vanish ψ hψ_U
    rw [MeasureTheory.Lp.toTemperedDistribution_apply] at hD_van
    rw [← hD_van]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [ψ, Complex.real_smul]
  have hbox_meas : MeasurableSet (centeredBox (n := n) c) := (isCompact_centeredBox c).measurableSet
  have hmom_int (α : Fin n → ℕ) :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (∏ j, (x j : ℂ) ^ α j) * Dβ x) volume := by
    have hfin : IsFiniteMeasure (volume.restrict (centeredBox (n := n) c)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_centeredBox c).measure_lt_top⟩
    have hD_intOn : IntegrableOn (Dβ : EuclideanSpace ℝ (Fin n) → ℂ) (centeredBox c) volume :=
      ((Lp.memLp Dβ).restrict (centeredBox c)).integrable (by norm_num)
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ j : Fin n, (x j : ℂ) ^ α j) :=
      (hasTemperateGrowth_monomial_complex α).1.continuous
    have hbd (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ centeredBox c) :
        ‖∏ j : Fin n, (x j : ℂ) ^ α j‖ ≤ (max c 1) ^ (∑ j : Fin n, α j) := by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (((mem_centeredBox_iff.mp hx) j).trans (le_max_left c 1)) _
    have hmul_intOn : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        (∏ j, (x j : ℂ) ^ α j) * Dβ x) (centeredBox c) volume := by
      refine (hD_intOn.norm.const_mul ((max c 1) ^ (∑ j : Fin n, α j))).mono'
        ((hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable Dβ)).restrict) ?_
      rw [ae_restrict_iff' hbox_meas]
      refine .of_forall fun x hx ↦ ?_
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbd x hx) (norm_nonneg _)
    refine hmul_intOn.integrable_indicator hbox_meas |>.congr (hsupp_Dβ.mono fun x hx ↦ ?_)
    by_cases hmem : x ∈ centeredBox c
    · simp [hmem]
    · simp [hmem, hx hmem]
  have hDβ_int : Integrable (Dβ : EuclideanSpace ℝ (Fin n) → ℂ) volume := by
    simpa using hmom_int 0
  have hμ_supp : μ (centeredBox c)ᶜ = 0 := by
    have hS : MeasurableSet (centeredBox (n := n) c)ᶜ := hbox_meas.compl
    have hzero : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[volume.restrict (centeredBox c)ᶜ] fun _ ↦ 0 := by
      change ∀ᵐ x ∂volume.restrict (centeredBox c)ᶜ, ENNReal.ofReal (g x) = 0
      rw [ae_restrict_iff' hS]; filter_upwards [hg_supp] with x hx hmem; simp [hx hmem]
    rw [withDensity_apply _ hS, lintegral_congr_ae hzero, lintegral_zero]
  have hs_entire : IsEntireMvCharSeries (ofRealSeq s) :=
    isEntireMvCharSeries_of_representsMvMoments_compact hrep hc hμ_supp
  have hg_int : Integrable g volume := ⟨hg_l2.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae (hg_nn.mono fun x hx ↦
      Real.eNorm_of_nonneg hx), ← Measure.restrict_univ (μ := volume),
      ← withDensity_apply' _ Set.univ]
    change μ Set.univ < ⊤
    exact measure_lt_top μ Set.univ⟩
  have hfour_Dβ : ∀ z : EuclideanSpace ℝ (Fin n),
      (∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp ((inner ℝ x z : ℂ) * Complex.I) * Dβ x) =
        mvCharSeriesReal (ofRealSeq (mvMomentDeriv β s)) z := by
    obtain ⟨v, hv_ae, hv_four⟩ :=
      fourier_toTemperedDistribution_of_real_density hs_entire hg_l2 hg_int hrep hg_nn
    let F_rhs : EuclideanSpace ℝ (Fin n) → ℂ :=
      fun ξ ↦ mvCharSeriesReal (ofRealSeq (mvMomentDeriv β s)) ((-2 * Real.pi) • ξ)
    have hF_rhs_cont : Continuous F_rhs :=
      (continuous_mvCharSeriesReal (isEntireMvCharSeries_mvMomentDeriv hs_entire β)).comp
        (continuous_const_smul _)
    have hF_lhs_cont : Continuous (𝓕 (Dβ : EuclideanSpace ℝ (Fin n) → ℂ)) :=
      hDβ_int.continuous_fourier
    have hF_rhs_eq (ξ : EuclideanSpace ℝ (Fin n)) :
        (2 * Real.pi * Complex.I) ^ (∑ j : Fin n, β j) * (∏ j, (ξ j : ℂ) ^ β j) *
          mvCharSeriesReal (ofRealSeq s) ((-2 * Real.pi) • ξ) = F_rhs ξ := by
      dsimp only [F_rhs]
      rw [mvCharSeriesReal_mvMomentDeriv]
      have hprod : (∏ j : Fin n, (((-2 * Real.pi) • ξ) j : ℂ) ^ β j) =
          ((-2 * Real.pi : ℝ) : ℂ) ^ (∑ j : Fin n, β j) * ∏ j : Fin n, (ξ j : ℂ) ^ β j := by
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow,
          Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hprod]
      congr 1; rw [← mul_assoc]; congr 1; rw [← mul_pow]; congr 1; push_cast; ring
    have hae_four : 𝓕 (Dβ : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] F_rhs := by
      refine ae_eq_of_integral_contDiff_smul_eq hF_lhs_cont.locallyIntegrable
        hF_rhs_cont.locallyIntegrable fun φ hφ hφc ↦ ?_
      let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
        (hφc.toSchwartzMap hφ).postcompCLM Complex.ofRealCLM
      have h1 : 𝓕 (Dβ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ψ =
          ((2 * Real.pi * Complex.I) ^ (∑ j : Fin n, β j) •
            TemperedDistribution.smulLeftCLM ℂ
              (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ∏ j : Fin n, (ξ j : ℂ) ^ β j)
              (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) ψ := by
        rw [← hDβ, fourier_iteratedCoordLineDerivOp, hv_four]
      rw [MeasureTheory.Lp.fourier_toTemperedDistribution_apply Dβ hDβ_int .rfl ψ,
        show ((2 * Real.pi * Complex.I) ^ (∑ j : Fin n, β j) •
          TemperedDistribution.smulLeftCLM ℂ
            (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ∏ j : Fin n, (ξ j : ℂ) ^ β j)
            (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) ψ =
          (2 * Real.pi * Complex.I) ^ (∑ j : Fin n, β j) •
            (TemperedDistribution.smulLeftCLM ℂ
              (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ∏ j : Fin n, (ξ j : ℂ) ^ β j)
              (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ψ) from rfl,
        MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply
          (hasTemperateGrowth_monomial_complex β) v ψ,
        smul_eq_mul, ← integral_const_mul] at h1
      have hψ_eq (ξ : EuclideanSpace ℝ (Fin n)) : ψ ξ = (φ ξ : ℂ) := rfl
      refine (integral_congr_ae (.of_forall fun ξ ↦ by
        simp only [hψ_eq, Complex.real_smul, smul_eq_mul])).symm.trans <| h1.trans <|
        integral_congr_ae (hv_ae.mono fun ξ hξ ↦ ?_)
      dsimp only; rw [hψ_eq, Complex.real_smul, hξ, ← hF_rhs_eq ξ]; ring
    have heq_all := Measure.eq_of_ae_eq hae_four hF_lhs_cont hF_rhs_cont
    intro z
    have hz := congrFun heq_all ((-2 * Real.pi)⁻¹ • z)
    dsimp only [F_rhs] at hz
    have hneg2pi : (-2 * Real.pi : ℝ) ≠ 0 := by linarith [Real.pi_pos]
    rw [smul_smul, mul_inv_cancel₀ hneg2pi, one_smul] at hz
    rw [← hz, Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [real_inner_smul_right, smul_eq_mul]; congr 2; push_cast
    field_simp [Real.pi_ne_zero]
  have hmom_val (α : Fin n → ℕ) :
      mvComplexMomentDeriv β (ofRealSeq s) α =
        ∫ x : EuclideanSpace ℝ (Fin n), (∏ j, (x j : ℂ) ^ α j) * Dβ x := by
    rw [mvComplexMomentDeriv_ofRealSeq]
    exact (integral_monomial_mul_eq_of_fourier_eq_mvCharSeriesReal
      (isEntireMvCharSeries_mvMomentDeriv hs_entire β) hmom_int hfour_Dβ α).symm
  exact ⟨hu_eq, huniq, hsupp_Dβ, hDβ_int, hfour_Dβ, fun α ↦ ⟨hmom_int α, hmom_val α⟩⟩

/-! ### 2. Lévy Inversion and Schwartz-Distribution Measure Recovery -/

private lemma charFun_finOne_eq_mvCharSeriesReal {μ : Measure ℝ}
    {s : (Fin 1 → ℕ) → ℝ} (hs : IsEntireMvCharSeries (ofRealSeq s))
    (hrep : RepresentsMvMoments (μ.map euclideanFinOneEquiv.symm) s) (t : ℝ) :
    charFun μ t = mvCharSeriesReal (ofRealSeq s) (EuclideanSpace.single 0 t) := by
  rw [← charFun_eq_mvCharSeriesReal_of_representsMvMoments hs hrep (EuclideanSpace.single 0 t),
    charFun_apply, charFun_apply, integral_map euclideanFinOneEquiv.symm.continuous.aemeasurable
      (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [EuclideanSpace.inner_single_right, euclideanFinOneEquiv_symm_apply]
  simp [mul_comm]

/-- **Equation `(\ref{eq:levyInversion})` (`\label{rem:invFourierMeasure}`, ll. 1171–1180)**:
for a probability measure `μ` on `ℝ` with entire moment characteristic series `f(t)` and
`a < b`, the truncated Lévy inversion integral of `f` converges as `T → ∞` to
`2⁻¹ * μ.real {a} + μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {b}`. -/
theorem levyInversion_of_isEntireMvCharSeries {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : (Fin 1 → ℕ) → ℝ} (hs : IsEntireMvCharSeries (ofRealSeq s))
    (hrep : RepresentsMvMoments (μ.map euclideanFinOneEquiv.symm) s)
    {a b : ℝ} (hab : a < b) :
    Tendsto (fun T : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T,
        ((Complex.exp (-(t * a * Complex.I)) - Complex.exp (-(t * b * Complex.I))) /
          (Complex.I * t)) * mvCharSeriesReal (ofRealSeq s) (EuclideanSpace.single 0 t))
      atTop (𝓝 ((2⁻¹ * μ.real {a} + μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {b} : ℝ) : ℂ)) := by
  have hlim := MeasureTheory.tendsto_levyInversionIntegral_atTop μ hab
  rw [show μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {a} + 2⁻¹ * μ.real {b} =
      2⁻¹ * μ.real {a} + μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {b} by ring] at hlim
  refine hlim.congr fun T ↦ ?_
  rw [MeasureTheory.levyInversionIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hae0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [hae0] with t ht _
  rw [MeasureTheory.levyFreqMultiplier_of_ne_zero a b ht,
    charFun_finOne_eq_mvCharSeriesReal hs hrep t]

/-- Half-open interval average form of `levyInversion_of_isEntireMvCharSeries`. -/
theorem levyInversion_half_Ioc_add_Ico_of_isEntireMvCharSeries {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {s : (Fin 1 → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s))
    (hrep : RepresentsMvMoments (μ.map euclideanFinOneEquiv.symm) s)
    {a b : ℝ} (hab : a < b) :
    Tendsto (fun T : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T,
        ((Complex.exp (-(t * a * Complex.I)) - Complex.exp (-(t * b * Complex.I))) /
          (Complex.I * t)) * mvCharSeriesReal (ofRealSeq s) (EuclideanSpace.single 0 t))
      atTop (𝓝 ((2⁻¹ * (μ.real (Set.Ioc a b) + μ.real (Set.Ico a b)) : ℝ) : ℂ)) := by
  rw [← MeasureTheory.measureReal_Ioo_add_half_endpoints μ hab,
    show μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {a} + 2⁻¹ * μ.real {b} =
      2⁻¹ * μ.real {a} + μ.real (Set.Ioo a b) + 2⁻¹ * μ.real {b} by ring]
  exact levyInversion_of_isEntireMvCharSeries hs hrep hab

/-- **Repaired Equation `(\ref{eq:inverseMeasure})` (negative Fourier exponent `-i ⟪x, z⟫`)**:
for any finite representing measure `μ` of `s` with entire characteristic series and any Schwartz
function `φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)`,
`∫ x, φ x ∂μ = (2π)^{-n} ∫ z, (∫ x, φ x * exp(-i ⟪x, z⟫)) * mvCharSeriesReal (ofRealSeq s) z`. -/
theorem integral_schwartz_eq_inverseMeasure_neg_exp {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s)) (hrep : RepresentsMvMoments μ s)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x : EuclideanSpace ℝ (Fin n), φ x ∂μ) =
      ((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) • ∫ z : EuclideanSpace ℝ (Fin n),
        (∫ x : EuclideanSpace ℝ (Fin n),
          φ x * Complex.exp (-(inner ℝ x z : ℂ) * Complex.I)) *
          mvCharSeriesReal (ofRealSeq s) z := by
  have := hrep.isFiniteMeasure
  let F : EuclideanSpace ℝ (Fin n) → ℂ := fun z ↦
    (∫ x : EuclideanSpace ℝ (Fin n), φ x * Complex.exp (-(inner ℝ x z : ℂ) * Complex.I)) *
      mvCharSeriesReal (ofRealSeq s) z
  have hscale : ((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) • ∫ z : EuclideanSpace ℝ (Fin n), F z =
      ∫ ξ : EuclideanSpace ℝ (Fin n), F ((-2 * Real.pi) • ξ) := by
    rw [Measure.integral_comp_smul (volume : Measure _) F (-2 * Real.pi),
      finrank_euclideanSpace_fin', abs_inv, abs_pow,
      show |-2 * Real.pi| = 2 * Real.pi by rw [neg_mul, abs_neg, abs_of_pos (by positivity)],
      ← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_neg (by positivity)]
  rw [show (∫ z : EuclideanSpace ℝ (Fin n), (∫ x : EuclideanSpace ℝ (Fin n),
      φ x * Complex.exp (-(inner ℝ x z : ℂ) * Complex.I)) *
      mvCharSeriesReal (ofRealSeq s) z) = ∫ z, F z from rfl]
  rw [hscale]
  have hF_eval (ξ : EuclideanSpace ℝ (Fin n)) :
      F ((-2 * Real.pi) • ξ) =
        ∫ u : EuclideanSpace ℝ (Fin n),
          Complex.exp (-(2 * Real.pi * inner ℝ u ξ : ℝ) * Complex.I) *
            ((𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ) ∂μ := by
    dsimp only [F]
    have hfourInv : (∫ x : EuclideanSpace ℝ (Fin n),
        φ x * Complex.exp (-(inner ℝ x ((-2 * Real.pi) • ξ) : ℂ) * Complex.I)) =
        (𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [real_inner_smul_right, smul_eq_mul, mul_comm (φ x)]
      congr 2; push_cast; ring
    have hchar : mvCharSeriesReal (ofRealSeq s) ((-2 * Real.pi) • ξ) =
        ∫ u : EuclideanSpace ℝ (Fin n),
          Complex.exp (-(2 * Real.pi * inner ℝ u ξ : ℝ) * Complex.I) ∂μ := by
      rw [← charFun_eq_mvCharSeriesReal_of_representsMvMoments hs hrep, charFun_apply]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [real_inner_smul_right]; congr 1; push_cast; ring
    rw [hfourInv, hchar, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; ring)
  simp_rw [hF_eval]
  have hprod_int : Integrable (Function.uncurry fun ξ u : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-(2 * Real.pi * inner ℝ u ξ : ℝ) * Complex.I) *
        ((𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ)) ((volume : Measure _).prod μ) := by
    have hcont : Continuous (Function.uncurry fun ξ u : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-(2 * Real.pi * inner ℝ u ξ : ℝ) * Complex.I) *
          ((𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ)) := by
      have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          inner ℝ p.2 p.1) := continuous_snd.inner continuous_fst
      have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) p.1) :=
        (𝓕⁻ φ).continuous.comp continuous_fst
      fun_prop
    refine (((𝓕⁻ φ).integrable.norm).mul_prod (integrable_const (1 : ℝ))).mono'
      hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have hu_inv : φ u = (𝓕 ((𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      EuclideanSpace ℝ (Fin n) → ℂ)) u := by
    rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq φ]
  rw [hu_inv, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [real_inner_comm u ξ, smul_eq_mul]; congr 2; push_cast; ring

/-- **Repaired Equation `(\ref{eq:inverseMeasure})` (evaluated at `-z`)**:
`∫ x, φ x ∂μ = (2π)^{-n} ∫ z, (∫ x, φ x * exp(i ⟪x, z⟫)) * mvCharSeriesReal (ofRealSeq s) (-z)`. -/
theorem integral_schwartz_eq_inverseMeasure_neg_arg {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s)) (hrep : RepresentsMvMoments μ s)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x : EuclideanSpace ℝ (Fin n), φ x ∂μ) =
      ((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) • ∫ z : EuclideanSpace ℝ (Fin n),
        (∫ x : EuclideanSpace ℝ (Fin n),
          φ x * Complex.exp ((inner ℝ x z : ℂ) * Complex.I)) *
          mvCharSeriesReal (ofRealSeq s) (-z) := by
  rw [integral_schwartz_eq_inverseMeasure_neg_exp hs hrep φ]
  congr 1
  rw [← integral_neg_eq_self _ (volume : Measure (EuclideanSpace ℝ (Fin n)))]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [inner_neg_right, Complex.ofReal_neg, neg_neg]

/-- **Exact Evaluation of Literal `(\ref{eq:inverseMeasure})` (`main.tex:1194-1196`)**:
with `+i ⟪x, z⟫` and `+z` in `f(z)`, the RHS of `(\ref{eq:inverseMeasure})` evaluates to the
reflected pairing `∫ x, φ (-x) ∂μ` rather than `∫ x, φ x ∂μ`. -/
theorem integral_schwartz_neg_eq_inverseMeasure {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s)) (hrep : RepresentsMvMoments μ s)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x : EuclideanSpace ℝ (Fin n), φ (-x) ∂μ) =
      ((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) • ∫ z : EuclideanSpace ℝ (Fin n),
        (∫ x : EuclideanSpace ℝ (Fin n),
          φ x * Complex.exp ((inner ℝ x z : ℂ) * Complex.I)) *
          mvCharSeriesReal (ofRealSeq s) z := by
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv φ
  have hψ (x : EuclideanSpace ℝ (Fin n)) : ψ x = φ (-x) := rfl
  have h1 := integral_schwartz_eq_inverseMeasure_neg_exp hs hrep ψ
  simp only [hψ] at h1
  refine h1.trans ?_
  congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only; congr 1
  rw [← integral_neg_eq_self _ (volume : Measure (EuclideanSpace ℝ (Fin n)))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; simp [inner_neg_left]

/-- **Counterexample for `(\ref{eq:inverseMeasure})` (`main.tex:1194-1196`)**:
for `n = 1`, `μ = δ_{e₀}`, `s = allOneSeq` (`f(z) = exp(iz)`), and a smooth bump function `φ`
supported near `e₀`, `∫ φ dμ = 1 ≠ 0 =` literal RHS of `(\ref{eq:inverseMeasure})`. -/
theorem inverseMeasure_sign_counterexample :
    ∃ φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ),
      RepresentsMvMoments (Measure.dirac (EuclideanSpace.single 0 1)) allOneSeq ∧
      IsEntireMvCharSeries (ofRealSeq allOneSeq) ∧
      (∫ x : EuclideanSpace ℝ (Fin 1), φ x ∂Measure.dirac (EuclideanSpace.single 0 1)) ≠
        ((2 * Real.pi) ^ (-(1 : ℝ)) : ℝ) • ∫ z : EuclideanSpace ℝ (Fin 1),
          (∫ x : EuclideanSpace ℝ (Fin 1),
            φ x * Complex.exp ((inner ℝ x z : ℂ) * Complex.I)) *
            mvCharSeriesReal (ofRealSeq allOneSeq) z := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let b : ContDiffBump e0 := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    (b.hasCompactSupport.toSchwartzMap b.contDiff).postcompCLM Complex.ofRealCLM
  obtain ⟨hs, _, _, _, hrep, _, _⟩ := allOneSeq_dirac_determinate
  refine ⟨φ, hrep, hs, ?_⟩
  have hinv := integral_schwartz_neg_eq_inverseMeasure hs hrep φ
  simp only [Nat.cast_one] at hinv
  rw [← hinv, integral_dirac, integral_dirac]
  have h1 : φ e0 = 1 := by
    change (b e0 : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), Complex.ofReal_one]
  have h0 : φ (-e0) = 0 := by
    change (b (-e0) : ℂ) = 0
    have hdist : b.rOut ≤ dist (-e0) e0 := by
      rw [dist_eq_norm, show -e0 - e0 = (-2 : ℝ) • e0 by module, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        show ‖e0‖ = 1 by simp [e0, PiLp.norm_single]]
      dsimp [b]; norm_num
    rw [b.zero_of_le_dist hdist, Complex.ofReal_zero]
  rw [h1, h0]; exact one_ne_zero

/-! ### 3. The Bochner Test -/

/-- Hermitian symmetry of the evaluation matrices `(f(z_j - z_k))`, `(f_2(z_j - z_k))`, and
`(f_1(z_j - z_k))` appearing in Theorem `thm:bochnerTest`. -/
theorem bochnerTest_hermitian {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s)) (d : ℕ) (z : Fin d → EuclideanSpace ℝ (Fin n)) :
    (Matrix.of fun j k : Fin d ↦ mvCharSeriesReal (ofRealSeq s) (z j - z k)).IsHermitian ∧
      (Matrix.of fun j k : Fin d ↦
        mvCharSeriesEven (ofRealSeq s) (euclideanToComplexVec (z j - z k))).IsHermitian ∧
      (Matrix.of fun j k : Fin d ↦
        mvCharSeriesOdd (ofRealSeq s) (euclideanToComplexVec (z j - z k))).IsHermitian := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j k
  · simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [star_mvCharSeriesReal_ofRealSeq hs, neg_sub]
  · simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [star_mvCharSeriesEven_ofRealSeq, ← neg_sub (z j) (z k), euclideanToComplexVec_neg]
    exact mvCharSeriesEven_neg (ofRealSeq s) (euclideanToComplexVec (z j - z k))
  · simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [star_mvCharSeriesOdd_ofRealSeq, ← mvCharSeriesOdd_neg, ← euclideanToComplexVec_neg, neg_sub]

/-- **Theorem 4.10 (`\label{thm:bochnerTest}`, ll. 1211–1243, Bochner Test)**:
for a real sequence `s` with `s 0 = 1` and entire characteristic series `f`, determinacy of `s`
is equivalent to positive semidefiniteness of `(f(z_j - z_k))` (and equivalently to
`(f_2(z_j - z_k)) ⪰ 0` and `(f_2(z_j - z_k)) ⪰ (f_1(z_j - z_k))`) for all finite point tuples
`z₁, …, z_d ∈ ℝⁿ`. -/
theorem bochnerTest_tfae (n : ℕ) (s : (Fin n → ℕ) → ℝ) (hs0 : s 0 = 1)
    (hs : IsEntireMvCharSeries (ofRealSeq s)) :
    List.TFAE
      [ IsDeterminateMvMomentSeq s,
        ∀ (d : ℕ) (z : Fin d → EuclideanSpace ℝ (Fin n)),
          Matrix.PosSemidef fun j k : Fin d ↦ mvCharSeriesReal (ofRealSeq s) (z j - z k),
        ∀ (d : ℕ) (z : Fin d → EuclideanSpace ℝ (Fin n)),
          Matrix.PosSemidef (fun j k : Fin d ↦
            mvCharSeriesEven (ofRealSeq s) (euclideanToComplexVec (z j - z k))) ∧
          Matrix.PosSemidef (fun j k : Fin d ↦
            mvCharSeriesEven (ofRealSeq s) (euclideanToComplexVec (z j - z k)) -
              mvCharSeriesOdd (ofRealSeq s) (euclideanToComplexVec (z j - z k))) ] := by
  let F : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun v ↦ mvCharSeriesReal (ofRealSeq s) ((-2 * Real.pi) • v)
  have hneg2pi : (-2 * Real.pi : ℝ) ≠ 0 := by linarith [Real.pi_pos]
  tfae_have 1 → 2 := by
    rintro hdet d z
    rw [isDeterminateMvMomentSeq_iff] at hdet
    obtain ⟨⟨μ, hrep⟩, _⟩ := hdet
    have hprob : IsProbabilityMeasure μ := hrep.isProbabilityMeasure_of_zero_eq_one hs0
    have hpsd := (TauCeti.posSemidef_charFun_neg_two_pi_smul_sub (ν := μ)).submatrix
      (fun j : Fin d ↦ (-2 * Real.pi)⁻¹ • z j)
    have heq : (Matrix.submatrix (fun a b : EuclideanSpace ℝ (Fin n) ↦
        charFun μ ((-2 * Real.pi) • (a - b)))
        (fun j : Fin d ↦ (-2 * Real.pi)⁻¹ • z j)
        (fun j : Fin d ↦ (-2 * Real.pi)⁻¹ • z j)) =
        fun j k : Fin d ↦ mvCharSeriesReal (ofRealSeq s) (z j - z k) := by
      ext j k
      change charFun μ ((-2 * Real.pi) • ((-2 * Real.pi)⁻¹ • z j - (-2 * Real.pi)⁻¹ • z k)) =
        mvCharSeriesReal (ofRealSeq s) (z j - z k)
      rw [← smul_sub, smul_smul, mul_inv_cancel₀ hneg2pi, one_smul]
      exact charFun_eq_mvCharSeriesReal_of_representsMvMoments hs hrep (z j - z k)
    exact heq ▸ hpsd
  tfae_have 2 → 1 := by
    intro hpsd_all
    have hpd : TauCeti.IsPositiveDefiniteSub F :=
      TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mpr fun d c v ↦ by
        have hdot := (hpsd_all d (fun j ↦ (-2 * Real.pi) • v j)).dotProduct_mulVec_nonneg (star c)
        refine hdot.trans_eq ?_
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def,
          starRingEnd_self_apply, F, ← smul_sub]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    have hF_cont : Continuous F := (continuous_mvCharSeriesReal hs).comp (continuous_const_smul _)
    have hF0 : F 0 = 1 := by simp [F, hs0]
    obtain ⟨μ, ⟨hprob, hrep⟩, _⟩ := (TauCeti.bochner_probabilityMeasure F).mp ⟨hF_cont, hpd, hF0⟩
    have hchar (z : EuclideanSpace ℝ (Fin n)) :
        charFun μ z = mvCharSeriesReal (ofRealSeq s) z := by
      have hv := hrep ((-2 * Real.pi)⁻¹ • z)
      rw [TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul, smul_smul,
        mul_inv_cancel₀ hneg2pi, one_smul] at hv
      dsimp only [F] at hv
      rw [smul_smul, mul_inv_cancel₀ hneg2pi, one_smul] at hv
      exact hv.symm
    exact (representsMvMoments_and_isDeterminate_of_charFun_eq_entire hs hchar).2
  have hneg_eval (z : EuclideanSpace ℝ (Fin n)) :
      mvCharSeriesEven (ofRealSeq s) (euclideanToComplexVec z) -
          mvCharSeriesOdd (ofRealSeq s) (euclideanToComplexVec z) =
        mvCharSeriesReal (ofRealSeq s) (-z) := by
    rw [mvCharSeriesReal_apply, mvCharSeries_eq_odd_add_even hs, euclideanToComplexVec_neg,
      mvCharSeriesOdd_neg, mvCharSeriesEven_neg]
    ring
  tfae_have 2 → 3 := by
    intro hpsd_all d z
    have hpos : Matrix.PosSemidef fun j k : Fin d ↦ mvCharSeriesReal (ofRealSeq s) (z j - z k) :=
      hpsd_all d z
    have hneg : Matrix.PosSemidef fun j k : Fin d ↦
        mvCharSeriesReal (ofRealSeq s) (-(z j - z k)) := by
      simpa only [neg_sub, sub_neg_eq_add, neg_add_eq_sub] using hpsd_all d (fun j ↦ -z j)
    refine ⟨?_, ?_⟩
    · have hhalf : (fun j k : Fin d ↦
          mvCharSeriesEven (ofRealSeq s) (euclideanToComplexVec (z j - z k))) =
          ((1 / 2 : ℝ) • (fun j k : Fin d ↦ mvCharSeriesReal (ofRealSeq s) (z j - z k)) +
            (1 / 2 : ℝ) • (fun j k : Fin d ↦ mvCharSeriesReal (ofRealSeq s) (-(z j - z k)))) := by
        ext j k; simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
        rw [mvCharSeriesReal_apply, mvCharSeries_eq_odd_add_even hs, mvCharSeriesReal_apply,
          mvCharSeries_eq_odd_add_even hs, euclideanToComplexVec_neg, mvCharSeriesOdd_neg,
          mvCharSeriesEven_neg]
        push_cast; ring
      rw [hhalf]
      exact (hpos.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
        (hneg.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    · simpa only [hneg_eval] using hneg
  tfae_have 3 → 2 := by
    intro h3 d z
    have hneg := (h3 d (fun j ↦ -z j)).2
    have heq : (fun j k : Fin d ↦ mvCharSeriesReal (ofRealSeq s) (z j - z k)) =
        fun j k : Fin d ↦
          mvCharSeriesEven (ofRealSeq s) (euclideanToComplexVec (-z j - -z k)) -
            mvCharSeriesOdd (ofRealSeq s) (euclideanToComplexVec (-z j - -z k)) := by
      ext j k; rw [hneg_eval]; congr 2; abel
    rwa [heq]
  tfae_finish

end Papers.arxiv_2411_03145
