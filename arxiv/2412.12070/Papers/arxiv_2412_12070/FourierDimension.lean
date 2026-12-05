module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.MissingDigitFractals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.MeasureTheory.Constructions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Fourier $\ell^1$ Dimension Estimates for Missing-Digit Measures

This module formalizes the self-similar Fourier product identity, multi-scale grid-average $\ell^1$
dimension lower bounds, and explicit combinatorial estimates for missing-digit probability measures
and Cantor–Lebesgue measures on $[0, 1]^k$, proved in Lean with standard axioms:

- **Single-digit and multi-scale Fourier symbols**: `digitFourierSymbol`
  ($g(\mathbf{x}) = |\sum_{\mathbf{d}} \mathbb{P}(\mathbf{d}) e(\mathbf{d} \cdot \mathbf{x})|$) and
  `digitFourierBlock` ($S_L(\mathbf{x}) = \prod_{j=0}^{L-1} g(b^j \mathbf{x})$), with nonnegativity,
  upper bound $1$, evenness, $\mathbb{Z}^k$-periodicity, and continuity.
- **Self-similar factorization and infinite product identity**: the one-step recurrence
  $|\hat{\mu}(\mathbf{x})| = g(b^{-1}\mathbf{x}) |\hat{\mu}(b^{-1}\mathbf{x})|$, the $L$-step block
  factorization $|\hat{\mu}(\mathbf{x})| = S_L(b^{-L}\mathbf{x}) |\hat{\mu}(b^{-L}\mathbf{x})|$,
  and the infinite product $|\hat{\mu}(\mathbf{x})| = \prod_{j=1}^\infty g(b^{-j}\mathbf{x})$
  for every missing-digit probability measure $\mu = \mu_{b,\mathbb{P}}$ ($b \ge 2$).
- **Multi-scale $\ell^1$ lower bound**: `digitBlockGridSup` and `digitBlockL1LowerBound`, the
  inductive $b^{LN}$-box moment inequality, and the polynomial $\ell^1$ Fourier sum bound over
  $\|\boldsymbol{\xi}\|_\infty \le Q$.
- **Special digit-set bounds**: the sharp $1$-dimensional geometric exponential-sum grid inequality
  $\sum_{i=0}^{b-1} |\sum_{d=0}^{m-1} e(d(x + i/b))| \le 2 b \log b$ ($b \ge 4$, $1 \le m \le b$),
  the Cartesian box lower bound $\log(\#\mathcal{D}) / \log b - k \log(2 \log b) / \log b$, and the
  asymptotic full-dimension limit for $\#\mathcal{D} \ge b^k - t$ as $b \to \infty$.

## Main declarations

- `Papers.arxiv_2412_12070.digitFourierSymbol`, `Papers.arxiv_2412_12070.digitFourierBlock`,
  `Papers.arxiv_2412_12070.digitBlockGridSup`, `Papers.arxiv_2412_12070.digitBlockL1LowerBound`.
- `Papers.arxiv_2412_12070.norm_integral_exp_missingDigitMeasure_step`,
  `Papers.arxiv_2412_12070.norm_integral_exp_missingDigitMeasure_block`,
  `Papers.arxiv_2412_12070.tendsto_prod_digitFourierSymbol_missingDigitMeasure`,
  `Papers.arxiv_2412_12070.hasProd_digitFourierSymbol_missingDigitMeasure`,
  `Papers.arxiv_2412_12070.tprod_digitFourierSymbol_missingDigitMeasure`.
- `Papers.arxiv_2412_12070.sum_norm_integral_exp_missingDigitMeasure_fin_le`,
  `Papers.arxiv_2412_12070.sum_Icc_norm_integral_exp_missingDigitMeasure_le`,
  `Papers.arxiv_2412_12070.digitBlockL1LowerBound_Icc_ge`,
  `Papers.arxiv_2412_12070.digitBlockL1LowerBound_box_ge`,
  `Papers.arxiv_2412_12070.digitBlockL1LowerBound_of_card_ge`,
  `Papers.arxiv_2412_12070.tendsto_largeCardLowerTerm_atTop`.

## Source correspondence

Appendix A (`\label{sec: morel1}`, lines 1993–2106) of `GallagherOnFractals.tex`
(`arXiv:2412.12070`): §A.1 (`\label{sec: special}`, Theorem A.1 `\label{thm: l1 bound}`) and
§A.2 (`\label{sec: compute}`, `\eqref{ProductFormula}` and Theorem A.2 `\label{l1lower}`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Measure Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Single-digit Fourier symbol $g(\mathbf{x})$ -/

/-- Single-digit Fourier modulus $g(\mathbf{x}) = \bigl|\sum_{\mathbf{d} \in \{0,\dots,b-1\}^k}
\mathbb{P}(\{\mathbf{d}\}) e(\mathbf{d} \cdot \mathbf{x})\bigr|$. -/
noncomputable def digitFourierSymbol {k b : ℕ} (P : Measure (Fin k → Fin b)) (x : Fin k → ℝ) : ℝ :=
  ‖∑ d : Fin k → Fin b, ((P {d}).toReal : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin k, ((d j : ℕ) : ℝ) * x j)‖

/-- Definitional formula for `digitFourierSymbol`. -/
theorem digitFourierSymbol_def {k b : ℕ} (P : Measure (Fin k → Fin b)) (x : Fin k → ℝ) :
    digitFourierSymbol P x = ‖∑ d : Fin k → Fin b, ((P {d}).toReal : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin k, ((d j : ℕ) : ℝ) * x j)‖ := by rfl

/-- Representation of `digitFourierSymbol` in terms of `CircleMethod.stdExp`. -/
theorem digitFourierSymbol_eq_norm_stdExp {k b : ℕ} (P : Measure (Fin k → Fin b))
    (x : Fin k → ℝ) : digitFourierSymbol P x = ‖∑ d : Fin k → Fin b, ((P {d}).toReal : ℂ) *
      CircleMethod.stdExp (∑ j : Fin k, ((d j : ℕ) : ℝ) * x j)‖ := by
  rw [digitFourierSymbol_def]; congr 1
  exact Finset.sum_congr rfl fun d _ ↦ by rw [CircleMethod.stdExp_def]

/-- Nonnegativity of `digitFourierSymbol`. -/
theorem digitFourierSymbol_nonneg {k b : ℕ} (P : Measure (Fin k → Fin b)) (x : Fin k → ℝ) :
    0 ≤ digitFourierSymbol P x := norm_nonneg _

private lemma sum_toReal_singleton_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsProbabilityMeasure P] :
    (∑ d : α, (P {d}).toReal) = 1 := by
  have h1 : ∫ _ : α, (1 : ℝ) ∂P = 1 := by simp
  rw [integral_fintype Integrable.of_finite] at h1; simpa [Measure.real] using h1

/-- At the origin $\mathbf{x} = \mathbf{0}$, `digitFourierSymbol P 0 = 1`. -/
@[simp, grind =]
theorem digitFourierSymbol_zero {k b : ℕ} (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] :
    digitFourierSymbol P 0 = 1 := by
  rw [digitFourierSymbol_def]
  rw [show (∑ d : Fin k → Fin b, ((P {d}).toReal : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin k, ((d j : ℕ) : ℝ) * (0 : Fin k → ℝ) j)) =
      ((∑ d : Fin k → Fin b, (P {d}).toReal : ℝ) : ℂ) by simp, sum_toReal_singleton_eq_one P]; simp

/-- Upper bound `digitFourierSymbol P x ≤ 1` for every probability measure $P$. -/
theorem digitFourierSymbol_le_one {k b : ℕ} (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] (x : Fin k → ℝ) : digitFourierSymbol P x ≤ 1 := by
  rw [digitFourierSymbol_eq_norm_stdExp]; refine (norm_sum_le _ _).trans ?_
  rw [show (∑ d : Fin k → Fin b,
      ‖((P {d}).toReal : ℂ) * CircleMethod.stdExp (∑ j : Fin k, ((d j : ℕ) : ℝ) * x j)‖) =
      ∑ d : Fin k → Fin b, (P {d}).toReal from Finset.sum_congr rfl fun d _ ↦ by
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ENNReal.toReal_nonneg], sum_toReal_singleton_eq_one P]

/-- Evenness $g(-\mathbf{x}) = g(\mathbf{x})$ of `digitFourierSymbol`. -/
@[simp, grind =]
theorem digitFourierSymbol_neg {k b : ℕ} (P : Measure (Fin k → Fin b)) (x : Fin k → ℝ) :
    digitFourierSymbol P (-x) = digitFourierSymbol P x := by
  rw [digitFourierSymbol_eq_norm_stdExp, digitFourierSymbol_eq_norm_stdExp]
  have hstar : (∑ d : Fin k → Fin b,
      ((P {d}).toReal : ℂ) * CircleMethod.stdExp (∑ j : Fin k, ((d j : ℕ) : ℝ) * (-x) j)) =
      star (∑ d : Fin k → Fin b,
        ((P {d}).toReal : ℂ) * CircleMethod.stdExp (∑ j : Fin k, ((d j : ℕ) : ℝ) * x j)) := by
    rw [star_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      CircleMethod.star_stdExp]; congr 2; simp [Finset.sum_neg_distrib]
  rw [hstar, norm_star]

/-- Conjugated exponential form of `digitFourierSymbol`. -/
theorem norm_sum_neg_exp_eq_digitFourierSymbol {k b : ℕ} (P : Measure (Fin k → Fin b))
    (x : Fin k → ℝ) : ‖∑ d : Fin k → Fin b, ((P {d}).toReal : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin k, ((d j : ℕ) : ℝ) * x j)‖ =
      digitFourierSymbol P x := by
  rw [← digitFourierSymbol_neg P x, digitFourierSymbol_def]; congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_; congr 2
  rw [show (∑ j : Fin k, ((d j : ℕ) : ℝ) * (-x) j) = -(∑ j : Fin k, ((d j : ℕ) : ℝ) * x j) by
    simp [Finset.sum_neg_distrib]]; push_cast; ring

/-- Lattice periodicity $g(\mathbf{x} + \mathbf{m}) = g(\mathbf{x})$ for
$\mathbf{m} \in \mathbb{Z}^k$. -/
theorem digitFourierSymbol_add_intCast {k b : ℕ} (P : Measure (Fin k → Fin b))
    (x : Fin k → ℝ) (m : Fin k → ℤ) :
    digitFourierSymbol P (fun j ↦ x j + (m j : ℝ)) = digitFourierSymbol P x := by
  rw [digitFourierSymbol_eq_norm_stdExp, digitFourierSymbol_eq_norm_stdExp]; congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_; congr 1
  have hsplit : (∑ j : Fin k, ((d j : ℕ) : ℝ) * (x j + (m j : ℝ))) =
      (∑ j : Fin k, ((d j : ℕ) : ℝ) * x j) + ((∑ j : Fin k, ((d j : ℕ) : ℤ) * m j : ℤ) : ℝ) := by
    push_cast; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, CircleMethod.stdExp_add_intCast]

/-- Continuity of `digitFourierSymbol P` on $\mathbb{R}^k$. -/
@[fun_prop]
theorem continuous_digitFourierSymbol {k b : ℕ} (P : Measure (Fin k → Fin b)) :
    Continuous (digitFourierSymbol P) := by
  rw [show digitFourierSymbol P = fun x : Fin k → ℝ ↦ ‖∑ d : Fin k → Fin b, ((P {d}).toReal : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin k, ((d j : ℕ) : ℝ) * x j)‖ from
    funext (digitFourierSymbol_def P)]; fun_prop

/-! ### Multi-scale block symbol $S_L(\mathbf{x})$ -/

/-- Multi-scale digit Fourier block product $S_L(\mathbf{x}) = \prod_{j=0}^{L-1} g(b^j \mathbf{x})$.
-/
noncomputable def digitFourierBlock {k b : ℕ} (P : Measure (Fin k → Fin b)) (L : ℕ)
    (x : Fin k → ℝ) : ℝ :=
  ∏ j ∈ Finset.range L, digitFourierSymbol P (fun r ↦ ((b : ℝ) ^ j) * x r)

/-- Definitional formula for `digitFourierBlock`. -/
theorem digitFourierBlock_def {k b : ℕ} (P : Measure (Fin k → Fin b)) (L : ℕ) (x : Fin k → ℝ) :
    digitFourierBlock P L x =
      ∏ j ∈ Finset.range L, digitFourierSymbol P (fun r ↦ ((b : ℝ) ^ j) * x r) := by rfl

/-- Empty block product ($L = 0$) equals $1$. -/
@[simp, grind =]
theorem digitFourierBlock_zero_left {k b : ℕ} (P : Measure (Fin k → Fin b)) (x : Fin k → ℝ) :
    digitFourierBlock P 0 x = 1 := by simp [digitFourierBlock_def]

/-- Single-step block product ($L = 1$) equals `digitFourierSymbol P x`. -/
@[simp, grind =]
theorem digitFourierBlock_one_left {k b : ℕ} (P : Measure (Fin k → Fin b)) (x : Fin k → ℝ) :
    digitFourierBlock P 1 x = digitFourierSymbol P x := by simp [digitFourierBlock_def]

/-- Nonnegativity of `digitFourierBlock`. -/
theorem digitFourierBlock_nonneg {k b : ℕ} (P : Measure (Fin k → Fin b)) (L : ℕ) (x : Fin k → ℝ) :
    0 ≤ digitFourierBlock P L x := Finset.prod_nonneg fun _ _ ↦ digitFourierSymbol_nonneg P _

/-- At $\mathbf{x} = \mathbf{0}$, `digitFourierBlock P L 0 = 1`. -/
@[simp, grind =]
theorem digitFourierBlock_zero_right {k b : ℕ} (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] (L : ℕ) : digitFourierBlock P L 0 = 1 := by
  rw [digitFourierBlock_def]; refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [show (fun r : Fin k ↦ ((b : ℝ) ^ j) * (0 : Fin k → ℝ) r) = 0 by ext r; simp,
    digitFourierSymbol_zero]

/-- Upper bound `digitFourierBlock P L x ≤ 1` for every probability measure $P$. -/
theorem digitFourierBlock_le_one {k b : ℕ} (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] (L : ℕ) (x : Fin k → ℝ) : digitFourierBlock P L x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ digitFourierSymbol_nonneg P _)
    fun _ _ ↦ digitFourierSymbol_le_one P _

/-- Evenness $S_L(-\mathbf{x}) = S_L(\mathbf{x})$ of `digitFourierBlock`. -/
@[simp, grind =]
theorem digitFourierBlock_neg {k b : ℕ} (P : Measure (Fin k → Fin b)) (L : ℕ) (x : Fin k → ℝ) :
    digitFourierBlock P L (-x) = digitFourierBlock P L x := by
  rw [digitFourierBlock_def, digitFourierBlock_def]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show (fun r : Fin k ↦ ((b : ℝ) ^ j) * (-x) r) =
      -(fun r : Fin k ↦ ((b : ℝ) ^ j) * x r) by ext r; simp [mul_neg], digitFourierSymbol_neg]

/-- Lattice periodicity $S_L(\mathbf{x} + \mathbf{m}) = S_L(\mathbf{x})$ for
$\mathbf{m} \in \mathbb{Z}^k$. -/
theorem digitFourierBlock_add_intCast {k b : ℕ} (P : Measure (Fin k → Fin b)) (L : ℕ)
    (x : Fin k → ℝ) (m : Fin k → ℤ) :
    digitFourierBlock P L (fun r ↦ x r + (m r : ℝ)) = digitFourierBlock P L x := by
  rw [digitFourierBlock_def, digitFourierBlock_def]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show (fun r : Fin k ↦ ((b : ℝ) ^ j) * (x r + (m r : ℝ))) =
      fun r : Fin k ↦ ((b : ℝ) ^ j) * x r + ((((b : ℤ) ^ j) * m r : ℤ) : ℝ) by
        ext r; push_cast; ring, digitFourierSymbol_add_intCast]

/-- Continuity of `digitFourierBlock P L` on $\mathbb{R}^k$. -/
@[fun_prop]
theorem continuous_digitFourierBlock {k b : ℕ} (P : Measure (Fin k → Fin b)) (L : ℕ) :
    Continuous (digitFourierBlock P L) := by
  rw [show digitFourierBlock P L = fun x : Fin k → ℝ ↦
      ∏ j ∈ Finset.range L, digitFourierSymbol P (fun r ↦ ((b : ℝ) ^ j) * x r) from
    funext (digitFourierBlock_def P L)]; fun_prop

/-! ### Self-similar Fourier factorization and infinite product identity -/

/-- Every missing-digit measure assigns zero mass to the complement of $[0, 1]^k$. -/
theorem missingDigitMeasure_compl_Icc_eq_zero {k b : ℕ} (P : Measure (Fin k → Fin b)) :
    missingDigitMeasure P (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0 := by
  by_cases hP : IsProbabilityMeasure P
  · let _ : IsProbabilityMeasure P := hP
    rw [missingDigitMeasure_def, Measure.map_apply (measurable_missingDigitEval k b)
      isClosed_Icc.isOpen_compl.measurableSet]
    rw [show missingDigitEval k b ⁻¹' (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = ∅ by
      ext ω; simp [missingDigitEval_mem_Icc k b ω], measure_empty]
  · have hnot : ¬(∀ _ : ℕ, IsProbabilityMeasure P) := fun h ↦ hP (h 0)
    have hpi : (Measure.infinitePi fun _ : ℕ ↦ P) = 0 := by
      classical rw [Measure.infinitePi]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
    simp [missingDigitMeasure_def, hpi]

/-- Integrating over $[0, 1]^k$ with respect to `missingDigitMeasure P` coincides with
integrating over all of $\mathbb{R}^k$. -/
theorem setIntegral_Icc_missingDigitMeasure {k b : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure (Fin k → Fin b)) (f : (Fin k → ℝ) → E) :
    ∫ z in Set.Icc (0 : Fin k → ℝ) 1, f z ∂(missingDigitMeasure P) =
      ∫ z, f z ∂(missingDigitMeasure P) := by
  have hae : ∀ᵐ z ∂(missingDigitMeasure P), z ∈ Set.Icc (0 : Fin k → ℝ) 1 :=
    ae_iff.mpr (missingDigitMeasure_compl_Icc_eq_zero P)
  rw [show (missingDigitMeasure P).restrict (Set.Icc (0 : Fin k → ℝ) 1) =
      missingDigitMeasure P by
    ext s hs; rw [Measure.restrict_apply hs, Set.inter_comm]; exact measure_inter_eq_of_ae hae]

private def consDigitStream {α : Type*} (p : α × (ℕ → α)) : ℕ → α
  | 0 => p.1
  | m + 1 => p.2 m

private lemma measurable_consDigitStream {α : Type*} [MeasurableSpace α] :
    Measurable (consDigitStream (α := α)) :=
  measurable_pi_iff.mpr fun n ↦ match n with
    | 0 => measurable_fst
    | m + 1 => (measurable_pi_apply m).comp measurable_snd

private lemma map_consDigitStream_prod_infinitePi {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] :
    (P.prod (Measure.infinitePi fun _ : ℕ ↦ P)).map consDigitStream =
      Measure.infinitePi fun _ : ℕ ↦ P := by
  let ν : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ P
  have hmeas : Measurable (consDigitStream (α := α)) := measurable_consDigitStream
  let _ : IsProbabilityMeasure ((P.prod ν).map consDigitStream) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine MeasureTheory.measure_ext_of_wordCylinder fun w ↦ ?_
  cases w with
  | nil => simp [Measure.map_apply hmeas MeasurableSet.univ]
  | cons d u =>
    rw [Measure.map_apply hmeas (PiNat.measurableSet_wordCylinder (d :: u))]
    have hpre : consDigitStream ⁻¹' PiNat.wordCylinder (d :: u) =
        ({d} : Set α) ×ˢ PiNat.wordCylinder u := by
      ext ⟨a, ω⟩; simp only [Set.mem_preimage, PiNat.mem_wordCylinder_iff, List.length_cons,
        Set.mem_prod, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ⟨by simpa [consDigitStream] using h 0 (Nat.zero_lt_succ u.length),
          fun i hi ↦ by simpa [consDigitStream] using h (i + 1) (Nat.succ_lt_succ hi)⟩,
        fun ⟨ha, hu⟩ i hi ↦ ?_⟩
      cases i with
      | zero => simpa [consDigitStream] using ha
      | succ m => simpa [consDigitStream] using hu m (Nat.lt_of_succ_lt_succ hi)
    rw [hpre, Measure.prod_prod, MeasureTheory.infinitePi_wordCylinder (fun _ : ℕ ↦ P) (d :: u),
      MeasureTheory.infinitePi_wordCylinder (fun _ : ℕ ↦ P) u]
    simp only [List.length_cons, Fin.prod_univ_succ, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ]

private noncomputable def missingDigitChar {k b : ℕ} (P : Measure (Fin k → Fin b))
    (x : Fin k → ℝ) : ℂ :=
  ∫ z, Complex.exp (-2 * Real.pi * Complex.I * ∑ r : Fin k, x r * z r)
    ∂(missingDigitMeasure P)

private lemma missingDigitChar_eq_stdExp {k b : ℕ} (P : Measure (Fin k → Fin b))
    (x : Fin k → ℝ) : missingDigitChar P x =
      ∫ z, CircleMethod.stdExp (-∑ r : Fin k, x r * z r) ∂(missingDigitMeasure P) := by
  dsimp only [missingDigitChar]; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [CircleMethod.stdExp_def]; congr 1; push_cast; ring

private lemma continuous_stdExp_linear {k : ℕ} (x : Fin k → ℝ) :
    Continuous (fun z : Fin k → ℝ ↦ CircleMethod.stdExp (-∑ r : Fin k, x r * z r)) := by fun_prop

private lemma integrable_stdExp_linear {k : ℕ} (μ : Measure (Fin k → ℝ)) [IsFiniteMeasure μ]
    (x : Fin k → ℝ) :
    Integrable (fun z : Fin k → ℝ ↦ CircleMethod.stdExp (-∑ r : Fin k, x r * z r)) μ :=
  Integrable.of_bound (continuous_stdExp_linear x).aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ (CircleMethod.norm_stdExp _).le)

private lemma missingDigitChar_zero {k b : ℕ} (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] : missingDigitChar P 0 = 1 := by simp [missingDigitChar]

private lemma norm_missingDigitChar_le_one {k b : ℕ} (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] (x : Fin k → ℝ) : ‖missingDigitChar P x‖ ≤ 1 := by
  rw [missingDigitChar_eq_stdExp]; exact (norm_integral_le_integral_norm _).trans_eq (by simp)

private lemma continuous_missingDigitChar {k b : ℕ} (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] : Continuous (missingDigitChar P) := by
  let μ := missingDigitMeasure P
  refine LipschitzWith.continuous (K := ⟨2 * Real.pi * k, by positivity⟩)
    (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
  rw [dist_eq_norm, missingDigitChar_eq_stdExp, missingDigitChar_eq_stdExp,
    ← integral_sub (integrable_stdExp_linear μ x) (integrable_stdExp_linear μ y)]
  have hae : ∀ᵐ z ∂μ, z ∈ Set.Icc (0 : Fin k → ℝ) 1 :=
    ae_iff.mpr (missingDigitMeasure_compl_Icc_eq_zero P)
  calc ‖∫ z, (CircleMethod.stdExp (-∑ r : Fin k, x r * z r) -
          CircleMethod.stdExp (-∑ r : Fin k, y r * z r)) ∂μ‖
      ≤ ∫ z, ‖CircleMethod.stdExp (-∑ r : Fin k, x r * z r) -
          CircleMethod.stdExp (-∑ r : Fin k, y r * z r)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, (2 * Real.pi * (k : ℝ) * dist x y) ∂μ :=
        integral_mono_ae ((integrable_stdExp_linear μ x).sub (integrable_stdExp_linear μ y)).norm
          (integrable_const _) (hae.mono fun z hz ↦ by
            calc ‖CircleMethod.stdExp (-∑ r : Fin k, x r * z r) -
                    CircleMethod.stdExp (-∑ r : Fin k, y r * z r)‖
                ≤ 2 * Real.pi * |(-∑ r : Fin k, x r * z r) - (-∑ r : Fin k, y r * z r)| :=
                  CircleMethod.norm_stdExp_sub_stdExp_le _ _
              _ = 2 * Real.pi * |∑ r : Fin k, (y r - x r) * z r| := by
                  congr 2; rw [neg_sub_neg, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ ≤ 2 * Real.pi * ∑ r : Fin k, |(y r - x r) * z r| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
              _ ≤ 2 * Real.pi * ∑ _r : Fin k, dist x y := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
                  rw [abs_mul, abs_sub_comm, ← Real.dist_eq, abs_of_nonneg (hz.1 r)]
                  exact (mul_le_of_le_one_right dist_nonneg (hz.2 r)).trans (dist_le_pi_dist x y r)
              _ = 2 * Real.pi * (k : ℝ) * dist x y := by simp [mul_assoc])
    _ = (⟨2 * Real.pi * (k : ℝ), by positivity⟩ : ℝ≥0) * dist x y := by simp

private lemma missingDigitChar_step {k b : ℕ} (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] (x : Fin k → ℝ) :
    missingDigitChar P x = (∑ d : Fin k → Fin b, ((P {d}).toReal : ℂ) *
      CircleMethod.stdExp (-∑ r : Fin k, ((d r : ℕ) : ℝ) * (x r / (b : ℝ)))) *
      missingDigitChar P (fun r ↦ x r / (b : ℝ)) := by
  let ν : Measure (ℕ → Fin k → Fin b) := Measure.infinitePi fun _ : ℕ ↦ P
  let F : (Fin k → ℝ) → ℂ := fun z ↦ CircleMethod.stdExp (-∑ r : Fin k, x r * z r)
  let G : (Fin k → ℝ) → ℂ := fun z ↦ CircleMethod.stdExp (-∑ r : Fin k, (x r / (b : ℝ)) * z r)
  have hF_cont : Continuous F := continuous_stdExp_linear x
  have hG_cont : Continuous G := continuous_stdExp_linear (fun r ↦ x r / (b : ℝ))
  have hcomp_int : Integrable (fun p : (Fin k → Fin b) × (ℕ → Fin k → Fin b) ↦
      F (missingDigitEval k b (consDigitStream p))) (P.prod ν) :=
    Integrable.of_bound ((hF_cont.measurable.comp ((measurable_missingDigitEval k b).comp
      measurable_consDigitStream)).aestronglyMeasurable) 1
      (Eventually.of_forall fun _ ↦ (CircleMethod.norm_stdExp _).le)
  have hshift : ∀ (d : Fin k → Fin b) (ω' : ℕ → Fin k → Fin b),
      F (missingDigitEval k b (consDigitStream (d, ω'))) =
        CircleMethod.stdExp (-∑ r : Fin k, ((d r : ℕ) : ℝ) * (x r / (b : ℝ))) *
          G (missingDigitEval k b ω') := fun d ω' ↦ by
    dsimp only [F, G]; rw [← CircleMethod.stdExp_add]; congr 1
    rw [← neg_add, neg_inj, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hs := missingDigitEval_shift k b (consDigitStream (d, ω')) r
    have htail : (fun m : ℕ ↦ consDigitStream (d, ω') (m + 1)) = ω' := rfl
    have hhead : consDigitStream (d, ω') 0 = d := rfl
    rw [hhead, htail] at hs; rw [hs]; ring
  have hmap : (P.prod ν).map consDigitStream = ν := map_consDigitStream_prod_infinitePi P
  rw [missingDigitChar_eq_stdExp P x, missingDigitChar_eq_stdExp P (fun r ↦ x r / (b : ℝ))]
  calc ∫ z, F z ∂(missingDigitMeasure P)
      = ∫ ω, F (missingDigitEval k b ω) ∂ν := by
        rw [missingDigitMeasure_def]
        exact integral_map (measurable_missingDigitEval k b).aemeasurable
          hF_cont.aestronglyMeasurable
    _ = ∫ p, F (missingDigitEval k b (consDigitStream p)) ∂(P.prod ν) := by
        conv_lhs => rw [← hmap]
        exact integral_map measurable_consDigitStream.aemeasurable
          (hF_cont.comp (continuous_missingDigitEval k b)).aestronglyMeasurable
    _ = ∫ d, (∫ ω', F (missingDigitEval k b (consDigitStream (d, ω'))) ∂ν) ∂P :=
        integral_prod _ hcomp_int
    _ = ∫ d, (CircleMethod.stdExp (-∑ r : Fin k, ((d r : ℕ) : ℝ) * (x r / (b : ℝ))) *
          ∫ z, G z ∂(missingDigitMeasure P)) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun d ↦ ?_); dsimp only
        simp_rw [hshift d]; rw [integral_const_mul, missingDigitMeasure_def,
          integral_map (measurable_missingDigitEval k b).aemeasurable
            hG_cont.aestronglyMeasurable]
    _ = (∑ d : Fin k → Fin b, ((P {d}).toReal : ℂ) *
          CircleMethod.stdExp (-∑ r : Fin k, ((d r : ℕ) : ℝ) * (x r / (b : ℝ)))) *
          ∫ z, G z ∂(missingDigitMeasure P) := by
        rw [integral_mul_const, integral_fintype Integrable.of_finite]; rfl

/-- One-step self-similar Fourier modulus identity
$|\hat{\mu}(\mathbf{x})| = g(b^{-1}\mathbf{x}) |\hat{\mu}(b^{-1}\mathbf{x})|$. -/
theorem norm_integral_exp_missingDigitMeasure_step {k b : ℕ} (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] (x : Fin k → ℝ) :
    ‖∫ z, Complex.exp (-2 * Real.pi * Complex.I * ∑ r : Fin k, x r * z r)
        ∂(missingDigitMeasure P)‖ =
      digitFourierSymbol P (fun r ↦ x r / (b : ℝ)) *
        ‖∫ z, Complex.exp (-2 * Real.pi * Complex.I * ∑ r : Fin k, (x r / (b : ℝ)) * z r)
          ∂(missingDigitMeasure P)‖ := by
  change ‖missingDigitChar P x‖ =
    digitFourierSymbol P (fun r ↦ x r / (b : ℝ)) * ‖missingDigitChar P (fun r ↦ x r / (b : ℝ))‖
  rw [missingDigitChar_step P x, norm_mul, ← norm_sum_neg_exp_eq_digitFourierSymbol]; congr 2
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [CircleMethod.stdExp_def]; congr 2; push_cast; ring

/-- $N$-step iterated Fourier modulus factorization for `missingDigitMeasure P`. -/
theorem norm_integral_exp_missingDigitMeasure_iterate {k b : ℕ} (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] (N : ℕ) (x : Fin k → ℝ) :
    ‖∫ z, Complex.exp (-2 * Real.pi * Complex.I * ∑ r : Fin k, x r * z r)
        ∂(missingDigitMeasure P)‖ =
      (∏ j ∈ Finset.range N, digitFourierSymbol P (fun r ↦ x r / (b : ℝ) ^ (j + 1))) *
        ‖∫ z, Complex.exp (-2 * Real.pi * Complex.I * ∑ r : Fin k, (x r / (b : ℝ) ^ N) * z r)
          ∂(missingDigitMeasure P)‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, norm_integral_exp_missingDigitMeasure_step P (fun r ↦ x r / (b : ℝ) ^ N)]
    simp_rw [div_div, ← pow_succ, Finset.prod_range_succ, mul_assoc]

/-- $L$-step block Fourier modulus factorization
$|\hat{\mu}(\mathbf{x})| = S_L(b^{-L}\mathbf{x}) |\hat{\mu}(b^{-L}\mathbf{x})|$ for $b \ge 1$. -/
theorem norm_integral_exp_missingDigitMeasure_block {k b : ℕ} (hb : 1 ≤ b)
    (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] (L : ℕ) (x : Fin k → ℝ) :
    ‖∫ z, Complex.exp (-2 * Real.pi * Complex.I * ∑ r : Fin k, x r * z r)
        ∂(missingDigitMeasure P)‖ =
      digitFourierBlock P L (fun r ↦ x r / (b : ℝ) ^ L) *
        ‖∫ z, Complex.exp (-2 * Real.pi * Complex.I * ∑ r : Fin k, (x r / (b : ℝ) ^ L) * z r)
          ∂(missingDigitMeasure P)‖ := by
  rw [norm_integral_exp_missingDigitMeasure_iterate P L x]; congr 1
  rw [digitFourierBlock_def]
  conv_rhs => rw [← Finset.prod_range_reflect
    (fun j ↦ digitFourierSymbol P (fun r ↦ ((b : ℝ) ^ j) * (x r / (b : ℝ) ^ L))) L]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_lt : j < L := Finset.mem_range.mp hj
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  congr 1; ext r
  have hpow : (b : ℝ) ^ L = (b : ℝ) ^ (L - 1 - j) * (b : ℝ) ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  have h1 : (b : ℝ) ^ (L - 1 - j) ≠ 0 := pow_ne_zero _ hb0
  have h2 : (b : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ hb0
  rw [hpow]; field_simp

/-- Sequential infinite product formula
$\lim_{N \to \infty} \prod_{j=0}^{N-1} g(b^{-(j+1)}\mathbf{x}) = |\hat{\mu}(\mathbf{x})|$ for
$b \ge 2$. -/
theorem tendsto_prod_digitFourierSymbol_missingDigitMeasure {k b : ℕ} (hb : 2 ≤ b)
    (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] (x : Fin k → ℝ) :
    Tendsto
      (fun N : ℕ ↦ ∏ j ∈ Finset.range N, digitFourierSymbol P (fun r ↦ x r / (b : ℝ) ^ (j + 1)))
      atTop (𝓝 ‖∫ z, Complex.exp (-2 * Real.pi * Complex.I * ∑ r : Fin k, x r * z r)
        ∂(missingDigitMeasure P)‖) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hscale : Tendsto (fun N : ℕ ↦ fun r : Fin k ↦ x r / (b : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun r ↦ by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb1)
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := x r)).mul hp
  have hchar : Tendsto (fun N : ℕ ↦ ‖missingDigitChar P (fun r ↦ x r / (b : ℝ) ^ N)‖)
      atTop (𝓝 1) := by
    have hc := (continuous_missingDigitChar P).norm.continuousAt.tendsto.comp hscale
    rwa [show ‖missingDigitChar P 0‖ = 1 by rw [missingDigitChar_zero, norm_one]] at hc
  have hev_ne : ∀ᶠ N : ℕ in atTop, ‖missingDigitChar P (fun r ↦ x r / (b : ℝ) ^ N)‖ ≠ 0 :=
    (hchar.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ hpos ↦ hpos.ne'
  have heq : (fun N : ℕ ↦
        ∏ j ∈ Finset.range N, digitFourierSymbol P (fun r ↦ x r / (b : ℝ) ^ (j + 1))) =ᶠ[atTop]
      fun N : ℕ ↦ ‖missingDigitChar P x‖ / ‖missingDigitChar P (fun r ↦ x r / (b : ℝ) ^ N)‖ := by
    refine hev_ne.mono fun N hne ↦ ?_
    have hit := norm_integral_exp_missingDigitMeasure_iterate P N x
    change ‖missingDigitChar P x‖ =
      (∏ j ∈ Finset.range N, digitFourierSymbol P (fun r ↦ x r / (b : ℝ) ^ (j + 1))) *
        ‖missingDigitChar P (fun r ↦ x r / (b : ℝ) ^ N)‖ at hit
    exact eq_div_of_mul_eq hne hit.symm
  have hd := Tendsto.div (tendsto_const_nhds (x := ‖missingDigitChar P x‖)) hchar one_ne_zero
  rw [div_one] at hd; exact hd.congr' heq.symm

private lemma prod_subset_le_of_mem_Icc {ι : Type*} {s t : Finset ι} {f : ι → ℝ} (hst : s ⊆ t)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) : (∏ i ∈ t, f i) ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ ↦ hf0 i)
    (Finset.prod_le_one₀ (fun i _ ↦ hf0 i) fun i _ ↦ hf1 i)

/-- Unconditional infinite product formula `HasProd` for the Fourier modulus of a missing-digit
probability measure ($b \ge 2$). -/
theorem hasProd_digitFourierSymbol_missingDigitMeasure {k b : ℕ} (hb : 2 ≤ b)
    (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] (x : Fin k → ℝ) :
    HasProd (fun j : ℕ ↦ digitFourierSymbol P (fun r ↦ x r / (b : ℝ) ^ (j + 1)))
      ‖∫ z, Complex.exp (-2 * Real.pi * Complex.I * ∑ r : Fin k, x r * z r)
          ∂(missingDigitMeasure P)‖ := by
  let f : ℕ → ℝ := fun j ↦ digitFourierSymbol P (fun r ↦ x r / (b : ℝ) ^ (j + 1))
  let Lval : ℝ := ‖∫ z, Complex.exp (-2 * Real.pi * Complex.I * ∑ r : Fin k, x r * z r)
      ∂(missingDigitMeasure P)‖
  have hf0 : ∀ j, 0 ≤ f j := fun _ ↦ digitFourierSymbol_nonneg P _
  have hf1 : ∀ j, f j ≤ 1 := fun _ ↦ digitFourierSymbol_le_one P _
  have htend : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, f j) atTop (𝓝 Lval) :=
    tendsto_prod_digitFourierSymbol_missingDigitMeasure hb P x
  have hant : Antitone (fun N : ℕ ↦ ∏ j ∈ Finset.range N, f j) := fun _ _ hmn ↦
    prod_subset_le_of_mem_Icc (Finset.range_mono hmn) hf0 hf1
  have hge : ∀ N : ℕ, Lval ≤ ∏ j ∈ Finset.range N, f j := fun N ↦
    le_of_tendsto htend (eventually_atTop.mpr ⟨N, fun _ hNM ↦ hant hNM⟩)
  simp only [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨Finset.range N, fun s hs ↦ ?_⟩
  have hupper : (∏ j ∈ s, f j) ≤ ∏ j ∈ Finset.range N, f j := prod_subset_le_of_mem_Icc hs hf0 hf1
  have hs_sub : s ⊆ Finset.range (s.sup id + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  have hlower : Lval ≤ ∏ j ∈ s, f j :=
    (hge (s.sup id + 1)).trans (prod_subset_le_of_mem_Icc hs_sub hf0 hf1)
  have hdistN : dist (∏ j ∈ Finset.range N, f j) Lval < ε := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge N))] at hdistN
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlower)]; linarith

/-- Infinite product evaluation `∏' j : ℕ, g(b^{-(j+1)} x) = |hat_μ(x)|` ($b \ge 2$). -/
theorem tprod_digitFourierSymbol_missingDigitMeasure {k b : ℕ} (hb : 2 ≤ b)
    (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] (x : Fin k → ℝ) :
    (∏' j : ℕ, digitFourierSymbol P (fun r ↦ x r / (b : ℝ) ^ (j + 1))) =
      ‖∫ z, Complex.exp (-2 * Real.pi * Complex.I * ∑ r : Fin k, x r * z r)
          ∂(missingDigitMeasure P)‖ :=
  (hasProd_digitFourierSymbol_missingDigitMeasure hb P x).tprod_eq

/-! ### Multi-scale grid average supremum and general $\ell^1$ lower bound -/

/-- $L$-step grid-average supremum $\sup_{\mathbf{x} \in \mathbb{R}^k} b^{-kL}
\sum_{\mathbf{i} \in \{0,\dots,b^L-1\}^k} S_L(\mathbf{x} + \mathbf{i}/b^L)$. -/
noncomputable def digitBlockGridSup {k b : ℕ} (P : Measure (Fin k → Fin b)) (L : ℕ) : ℝ :=
  sSup (Set.range fun x : Fin k → ℝ ↦ ((b : ℝ) ^ (k * L))⁻¹ *
    ∑ i : Fin k → Fin (b ^ L),
      digitFourierBlock P L (fun r ↦ x r + ((i r : ℕ) : ℝ) / ((b : ℝ) ^ L)))

/-- Definitional formula for `digitBlockGridSup`. -/
theorem digitBlockGridSup_def {k b : ℕ} (P : Measure (Fin k → Fin b)) (L : ℕ) :
    digitBlockGridSup P L = sSup (Set.range fun x : Fin k → ℝ ↦ ((b : ℝ) ^ (k * L))⁻¹ *
      ∑ i : Fin k → Fin (b ^ L),
        digitFourierBlock P L (fun r ↦ x r + ((i r : ℕ) : ℝ) / ((b : ℝ) ^ L))) := by rfl

private lemma digitBlockGridAvg_le_one {k b : ℕ} (hb : 1 ≤ b) (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] (L : ℕ) (x : Fin k → ℝ) : ((b : ℝ) ^ (k * L))⁻¹ *
      (∑ i : Fin k → Fin (b ^ L),
        digitFourierBlock P L (fun r ↦ x r + ((i r : ℕ) : ℝ) / ((b : ℝ) ^ L))) ≤ 1 := by
  have hsum : (∑ i : Fin k → Fin (b ^ L),
      digitFourierBlock P L (fun r ↦ x r + ((i r : ℕ) : ℝ) / ((b : ℝ) ^ L))) ≤
      ∑ _i : Fin k → Fin (b ^ L), (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ ↦ digitFourierBlock_le_one P L _
  have hcard : (∑ _i : Fin k → Fin (b ^ L), (1 : ℝ)) = (b : ℝ) ^ (k * L) := by
    simp [Fintype.card_fin, ← pow_mul, mul_comm k L]
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ (k * L) := by positivity
  exact (mul_le_mul_of_nonneg_left (hsum.trans_eq hcard) (by positivity)).trans_eq
    (inv_mul_cancel₀ hb_pos.ne')

private lemma bddAbove_range_digitBlockGridAvg {k b : ℕ} (hb : 1 ≤ b)
    (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] (L : ℕ) :
    BddAbove (Set.range fun x : Fin k → ℝ ↦ ((b : ℝ) ^ (k * L))⁻¹ * ∑ i : Fin k → Fin (b ^ L),
      digitFourierBlock P L (fun r ↦ x r + ((i r : ℕ) : ℝ) / ((b : ℝ) ^ L))) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact digitBlockGridAvg_le_one hb P L x⟩

/-- Upper bound `digitBlockGridSup P L ≤ 1` for $b \ge 1$ and any probability measure $P$. -/
theorem digitBlockGridSup_le_one {k b : ℕ} (hb : 1 ≤ b) (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] (L : ℕ) : digitBlockGridSup P L ≤ 1 := by
  rw [digitBlockGridSup_def]; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩; exact digitBlockGridAvg_le_one hb P L x

/-- Criterion for bounding `digitBlockGridSup P L` from a uniform pointwise bound. -/
theorem digitBlockGridSup_le_of_forall {k b : ℕ} (P : Measure (Fin k → Fin b)) (L : ℕ) {B : ℝ}
    (h : ∀ x : Fin k → ℝ, ((b : ℝ) ^ (k * L))⁻¹ * (∑ i : Fin k → Fin (b ^ L),
      digitFourierBlock P L (fun r ↦ x r + ((i r : ℕ) : ℝ) / ((b : ℝ) ^ L))) ≤ B) :
    digitBlockGridSup P L ≤ B := by
  rw [digitBlockGridSup_def]; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩; exact h x

private lemma digitBlockGridSup_one_le_of_forall {k b : ℕ} (P : Measure (Fin k → Fin b)) {B : ℝ}
    (h : ∀ x : Fin k → ℝ, ((b : ℝ) ^ k)⁻¹ * (∑ i : Fin k → Fin b,
      digitFourierSymbol P (fun r ↦ x r + ((i r : ℕ) : ℝ) / (b : ℝ))) ≤ B) :
    digitBlockGridSup P 1 ≤ B := by
  refine digitBlockGridSup_le_of_forall P 1 fun x ↦ ?_
  let e : (Fin k → Fin (b ^ 1)) ≃ (Fin k → Fin b) :=
    Equiv.arrowCongr (Equiv.refl _) (finCongr (pow_one b))
  have hsum : (∑ i : Fin k → Fin (b ^ 1),
      digitFourierBlock P 1 (fun r ↦ x r + ((i r : ℕ) : ℝ) / ((b : ℝ) ^ 1))) =
      ∑ i : Fin k → Fin b, digitFourierSymbol P (fun r ↦ x r + ((i r : ℕ) : ℝ) / (b : ℝ)) := by
    rw [← Equiv.sum_comp e.symm]; exact Finset.sum_congr rfl fun i _ ↦ by simp [e, pow_one]
  simpa only [mul_one, hsum] using h x

/-- Lower bound $b^{-kL} \le \mathrm{digitBlockGridSup}(P, L)$ from evaluating at $\mathbf{0}$. -/
theorem inv_pow_le_digitBlockGridSup {k b : ℕ} (hb : 1 ≤ b) (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] (L : ℕ) : ((b : ℝ) ^ (k * L))⁻¹ ≤ digitBlockGridSup P L := by
  have hq : 1 ≤ b ^ L := Nat.one_le_pow L b hb; let _ : NeZero (b ^ L) := ⟨by omega⟩
  rw [digitBlockGridSup_def]
  refine le_trans ?_ (le_csSup (bddAbove_range_digitBlockGridAvg hb P L) ⟨0, rfl⟩)
  let i₀ : Fin k → Fin (b ^ L) := 0
  let g (i : Fin k → Fin (b ^ L)) : ℝ :=
    digitFourierBlock P L (fun r ↦ (0 : Fin k → ℝ) r + ((i r : ℕ) : ℝ) / ((b : ℝ) ^ L))
  have h0 : g i₀ = 1 := by
    dsimp only [g, i₀]; rw [show (fun r : Fin k ↦
      (0 : Fin k → ℝ) r + (((0 : Fin k → Fin (b ^ L)) r : ℕ) : ℝ) / ((b : ℝ) ^ L)) = 0 by
        ext r; simp, digitFourierBlock_zero_right]
  have hge1 : (1 : ℝ) ≤ ∑ i : Fin k → Fin (b ^ L), g i := h0 ▸
    Finset.single_le_sum (f := g) (fun _ _ ↦ digitFourierBlock_nonneg P L _) (Finset.mem_univ i₀)
  simpa [g] using mul_le_mul_of_nonneg_left hge1 (by positivity : 0 ≤ ((b : ℝ) ^ (k * L))⁻¹)

/-- Strict positivity `0 < digitBlockGridSup P L` for $b \ge 1$ and any probability measure $P$. -/
theorem digitBlockGridSup_pos {k b : ℕ} (hb : 1 ≤ b) (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] (L : ℕ) : 0 < digitBlockGridSup P L :=
  lt_of_lt_of_le (by positivity) (inv_pow_le_digitBlockGridSup hb P L)

/-- Unnormalized grid-sum bound
$\sum_{\mathbf{i}} S_L(\mathbf{x} + \mathbf{i}/b^L) \le b^{kL} \, \mathrm{digitBlockGridSup}(P, L)$.
-/
theorem sum_digitFourierBlock_le_mul_digitBlockGridSup {k b : ℕ} (hb : 1 ≤ b)
    (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] (L : ℕ) (x : Fin k → ℝ) :
    (∑ i : Fin k → Fin (b ^ L),
      digitFourierBlock P L (fun r ↦ x r + ((i r : ℕ) : ℝ) / ((b : ℝ) ^ L))) ≤
      (b : ℝ) ^ (k * L) * digitBlockGridSup P L := by
  have hle : ((b : ℝ) ^ (k * L))⁻¹ * (∑ i : Fin k → Fin (b ^ L),
      digitFourierBlock P L (fun r ↦ x r + ((i r : ℕ) : ℝ) / ((b : ℝ) ^ L))) ≤
      digitBlockGridSup P L := by
    rw [digitBlockGridSup_def]; exact le_csSup (bddAbove_range_digitBlockGridAvg hb P L) ⟨x, rfl⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ (k * L) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle hb_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul] at hmul

/-- Inductive $b^{LN}$-box Fourier $\ell^1$ inequality: for every $N \in \mathbb{N}$ and shift
$\mathbf{y} \in \mathbb{R}^k$,
$\sum_{\boldsymbol{\xi} \in \{0,\dots,b^{LN}-1\}^k} |\hat{\mu}(\mathbf{y} + \boldsymbol{\xi})|
\le (b^{kL} \, \mathrm{digitBlockGridSup}(P, L))^N$. -/
theorem sum_norm_integral_exp_missingDigitMeasure_fin_le {k b : ℕ} (hb : 1 ≤ b)
    (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] (L N : ℕ) (y : Fin k → ℝ) :
    (∑ ξ : Fin k → Fin ((b ^ L) ^ N), ‖∫ z, Complex.exp (-2 * Real.pi * Complex.I *
        ∑ r : Fin k, (y r + ((ξ r : ℕ) : ℝ)) * z r) ∂(missingDigitMeasure P)‖) ≤
      (((b : ℝ) ^ (k * L)) * digitBlockGridSup P L) ^ N := by
  change (∑ ξ : Fin k → Fin ((b ^ L) ^ N),
      ‖missingDigitChar P (fun r ↦ y r + ((ξ r : ℕ) : ℝ))‖) ≤ _
  induction N generalizing y with
  | zero =>
    let ξ₀ : Fin k → Fin ((b ^ L) ^ 0) := fun _ ↦ ⟨0, by simp⟩
    have huniv : (Finset.univ : Finset (Fin k → Fin ((b ^ L) ^ 0))) = {ξ₀} := by
      ext ξ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext r
      have h1 : (ξ r : ℕ) < 1 := (ξ r).is_lt.trans_eq (Nat.pow_zero _)
      have h2 : (ξ₀ r : ℕ) < 1 := (ξ₀ r).is_lt.trans_eq (Nat.pow_zero _)
      omega
    rw [huniv, Finset.sum_singleton]
    exact (norm_missingDigitChar_le_one P _).trans_eq (pow_zero _).symm
  | succ N ih =>
    let q : ℕ := b ^ L
    let e : (Fin k → Fin (q ^ N)) × (Fin k → Fin q) ≃ (Fin k → Fin (q ^ N * q)) :=
      { toFun := fun p r ↦ finProdFinEquiv (p.1 r, p.2 r)
        invFun := fun ξ ↦ (fun r ↦ (finProdFinEquiv.symm (ξ r)).1,
          fun r ↦ (finProdFinEquiv.symm (ξ r)).2)
        left_inv := fun ⟨_, _⟩ ↦ by ext r <;> simp
        right_inv := fun ξ ↦ by ext r; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply _) }
    have hsum_eq : (∑ ξ : Fin k → Fin (q ^ (N + 1)),
          ‖missingDigitChar P (fun r ↦ y r + ((ξ r : ℕ) : ℝ))‖) =
        ∑ i : Fin k → Fin q, ∑ ξ₂ : Fin k → Fin (q ^ N),
          ‖missingDigitChar P (fun r ↦ y r + (((i r : ℕ) + q * (ξ₂ r : ℕ) : ℕ) : ℝ))‖ := by
      change (∑ ξ : Fin k → Fin (q ^ N * q),
        ‖missingDigitChar P (fun r ↦ y r + ((ξ r : ℕ) : ℝ))‖) = _
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]; rfl
    have hterm : ∀ (i : Fin k → Fin q) (ξ₂ : Fin k → Fin (q ^ N)),
        ‖missingDigitChar P (fun r ↦ y r + (((i r : ℕ) + q * (ξ₂ r : ℕ) : ℕ) : ℝ))‖ =
          digitFourierBlock P L (fun r ↦ y r / (b : ℝ) ^ L + ((i r : ℕ) : ℝ) / (b : ℝ) ^ L) *
            ‖missingDigitChar P (fun r ↦ (y r / (b : ℝ) ^ L + ((i r : ℕ) : ℝ) / (b : ℝ) ^ L) +
              ((ξ₂ r : ℕ) : ℝ))‖ := fun i ξ₂ ↦ by
      have hblk := norm_integral_exp_missingDigitMeasure_block hb P L
        (fun r ↦ y r + (((i r : ℕ) + q * (ξ₂ r : ℕ) : ℕ) : ℝ))
      change ‖missingDigitChar P (fun r ↦ y r + (((i r : ℕ) + q * (ξ₂ r : ℕ) : ℕ) : ℝ))‖ =
        digitFourierBlock P L
          (fun r ↦ (y r + (((i r : ℕ) + q * (ξ₂ r : ℕ) : ℕ) : ℝ)) / (b : ℝ) ^ L) *
          ‖missingDigitChar P
            (fun r ↦ (y r + (((i r : ℕ) + q * (ξ₂ r : ℕ) : ℕ) : ℝ)) / (b : ℝ) ^ L)‖ at hblk
      have hdiv : (fun r : Fin k ↦
          (y r + (((i r : ℕ) + q * (ξ₂ r : ℕ) : ℕ) : ℝ)) / (b : ℝ) ^ L) =
          fun r : Fin k ↦ (y r / (b : ℝ) ^ L + ((i r : ℕ) : ℝ) / (b : ℝ) ^ L) +
            (((ξ₂ r : ℕ) : ℤ) : ℝ) := by
        have hq0 : (b : ℝ) ^ L ≠ 0 := by positivity
        ext r; dsimp only [q]; push_cast; field_simp; ring
      rw [hblk, hdiv, digitFourierBlock_add_intCast]; simp
    rw [hsum_eq]; simp_rw [hterm, ← Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (ih (fun r ↦ y r / (b : ℝ) ^ L + ((i r : ℕ) : ℝ) / (b : ℝ) ^ L))
      (digitFourierBlock_nonneg P L _)).trans ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right
      (sum_digitFourierBlock_le_mul_digitBlockGridSup hb P L (fun r ↦ y r / (b : ℝ) ^ L))
      (pow_nonneg (mul_nonneg (by positivity) (digitBlockGridSup_pos hb P L).le) N)).trans_eq
      (pow_succ' _ N).symm

/-- Multi-scale lower-bound exponent $s_L(P) = -\log(\mathrm{digitBlockGridSup}(P, L)) / \log(b^L)$.
-/
noncomputable def digitBlockL1LowerBound {k b : ℕ} (P : Measure (Fin k → Fin b)) (L : ℕ) : ℝ :=
  -Real.log (digitBlockGridSup P L) / Real.log ((b : ℝ) ^ L)

/-- Definitional formula for `digitBlockL1LowerBound`. -/
theorem digitBlockL1LowerBound_def {k b : ℕ} (P : Measure (Fin k → Fin b)) (L : ℕ) :
    digitBlockL1LowerBound P L =
      -Real.log (digitBlockGridSup P L) / Real.log ((b : ℝ) ^ L) := by rfl

/-- Nonnegativity `0 ≤ digitBlockL1LowerBound P L` for $b \ge 2$ and $L \ge 1$. -/
theorem digitBlockL1LowerBound_nonneg {k b : ℕ} (hb : 2 ≤ b) {L : ℕ} (hL : 1 ≤ L)
    (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] :
    0 ≤ digitBlockL1LowerBound P L := by
  rw [digitBlockL1LowerBound_def]; have hb1 : 1 ≤ b := by omega
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (digitBlockGridSup_pos hb1 P L).le
    (digitBlockGridSup_le_one hb1 P L)))
    (Real.log_pos (one_lt_pow₀ (by exact_mod_cast hb) (by omega))).le

/-- Dimensional upper bound `digitBlockL1LowerBound P L ≤ k` for $b \ge 2$ and $L \ge 1$. -/
theorem digitBlockL1LowerBound_le_dim {k b : ℕ} (hb : 2 ≤ b) {L : ℕ} (hL : 1 ≤ L)
    (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] :
    digitBlockL1LowerBound P L ≤ (k : ℝ) := by
  rw [digitBlockL1LowerBound_def]; have hb1 : 1 ≤ b := by omega
  rw [div_le_iff₀ (Real.log_pos (one_lt_pow₀ (by exact_mod_cast hb) (by omega)))]
  have hlog_ge := Real.log_le_log (by positivity) (inv_pow_le_digitBlockGridSup hb1 P L)
  rw [Real.log_inv, show (b : ℝ) ^ (k * L) = ((b : ℝ) ^ L) ^ k by rw [← pow_mul, mul_comm],
    Real.log_pow] at hlog_ge
  linarith

/-- Quantitative polynomial $\ell^1$ Fourier sum bound over $\|\boldsymbol{\xi}\|_\infty \le Q$:
for $b \ge 2$, $L \ge 1$, and $s = \mathrm{digitBlockL1LowerBound}(P, L)$, there exists $C > 0$
such that $\sum_{\|\boldsymbol{\xi}\|_\infty \le Q} |\hat{\mu}(\boldsymbol{\xi})| \le C Q^{k - s}$
for every real $Q \ge 1$. -/
theorem sum_Icc_norm_integral_exp_missingDigitMeasure_le {k b : ℕ} (hb : 2 ≤ b) {L : ℕ}
    (hL : 1 ≤ L) (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] :
    let s := digitBlockL1LowerBound P L
    ∃ C > (0 : ℝ), ∀ Q : ℝ, 1 ≤ Q →
      (∑ ξ ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc (-(⌊Q⌋₊ : ℤ)) (⌊Q⌋₊ : ℤ)),
        ‖∫ z, Complex.exp (-2 * Real.pi * Complex.I * ∑ r : Fin k, (ξ r : ℝ) * z r)
          ∂(missingDigitMeasure P)‖) ≤ C * Q ^ ((k : ℝ) - s) := by
  intro s; have hb1 : 1 ≤ b := by omega
  let q : ℕ := b ^ L
  have hq2 : 2 ≤ q := le_trans hb (Nat.le_self_pow (by omega) b)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hks_nn : 0 ≤ (k : ℝ) - s := sub_nonneg.mpr (digitBlockL1LowerBound_le_dim hb hL P)
  refine ⟨(3 * (q : ℝ)) ^ ((k : ℝ) - s), Real.rpow_pos_of_pos (by positivity) _, fun Q hQ ↦ ?_⟩
  let M : ℕ := ⌊Q⌋₊
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hQ).ne'
  have hM_le_Q : (M : ℝ) ≤ Q := Nat.floor_le (by positivity)
  let N : ℕ := Nat.log q (2 * M + 1) + 1
  have h2M_lt : 2 * M + 1 < q ^ N := Nat.lt_pow_succ_log_self (by omega : 1 < q) (2 * M + 1)
  have hqN_pred_le : q ^ Nat.log q (2 * M + 1) ≤ 2 * M + 1 :=
    Nat.pow_log_le_self q (by omega : 2 * M + 1 ≠ 0)
  have hqN_le_3qQ : ((q ^ N : ℕ) : ℝ) ≤ (3 * (q : ℝ)) * Q := by
    have hpred_nat : q ^ Nat.log q (2 * M + 1) ≤ 3 * M := by omega
    have hpred_real : ((q ^ Nat.log q (2 * M + 1) : ℕ) : ℝ) ≤ 3 * Q :=
      (by exact_mod_cast hpred_nat : _ ≤ ((3 * M : ℕ) : ℝ)).trans (by push_cast; linarith)
    have hsucc : ((q ^ N : ℕ) : ℝ) = (q : ℝ) * ((q ^ Nat.log q (2 * M + 1) : ℕ) : ℝ) := by
      dsimp only [N]; rw [pow_succ']; push_cast; rfl
    nlinarith
  let emb1 (x : {n : ℤ // n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)}) : Fin (q ^ N) :=
    ⟨(x.1 + (M : ℤ)).toNat, by obtain ⟨_, _⟩ := Finset.mem_Icc.mp x.2; omega⟩
  have hemb1_inj : Function.Injective emb1 := by
    rintro ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ heq
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hn₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hn₂
    have hval : ((n₁ + (M : ℤ)).toNat : ℤ) = ((n₂ + (M : ℤ)).toNat : ℤ) :=
      congrArg Nat.cast (congrArg Fin.val heq)
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hval
    apply Subtype.ext; change n₁ = n₂; omega
  let box : Finset (Fin k → ℤ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let emb (x : {ξ : Fin k → ℤ // ξ ∈ box}) (r : Fin k) : Fin (q ^ N) :=
    emb1 ⟨x.1 r, (Fintype.mem_piFinset.mp x.2) r⟩
  have hemb_inj : Function.Injective emb := fun _ _ heq ↦ Subtype.ext <| funext fun r ↦
    congrArg Subtype.val (hemb1_inj (congrFun heq r))
  have hterm_eq : ∀ x : {ξ : Fin k → ℤ // ξ ∈ box},
      ‖missingDigitChar P (fun r ↦ (x.1 r : ℝ))‖ =
        ‖missingDigitChar P (fun r ↦ -(M : ℝ) + ((emb x r : ℕ) : ℝ))‖ := fun ⟨ξ, hξ⟩ ↦ by
    congr 2; ext r; obtain ⟨_, _⟩ := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hξ) r)
    dsimp only [emb, emb1]
    rw [show (((ξ r + (M : ℤ)).toNat : ℕ) : ℝ) = ((ξ r + (M : ℤ) : ℤ) : ℝ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
    push_cast; ring
  have hsum_box_le : (∑ ξ ∈ box, ‖missingDigitChar P (fun r ↦ (ξ r : ℝ))‖) ≤
      (((b : ℝ) ^ (k * L)) * digitBlockGridSup P L) ^ N := by
    rw [← Finset.sum_coe_sort box]; simp_rw [hterm_eq]
    have himg : (∑ η ∈ Finset.univ.image emb,
          ‖missingDigitChar P (fun r ↦ -(M : ℝ) + ((η r : ℕ) : ℝ))‖) =
        ∑ x : {ξ : Fin k → ℤ // ξ ∈ box},
          ‖missingDigitChar P (fun r ↦ -(M : ℝ) + ((emb x r : ℕ) : ℝ))‖ :=
      Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h
    rw [← himg]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ norm_nonneg _).trans
      (sum_norm_integral_exp_missingDigitMeasure_fin_le hb1 P L N (fun _ ↦ -(M : ℝ)))
  have hbase_eq : ((b : ℝ) ^ (k * L)) * digitBlockGridSup P L = (q : ℝ) ^ ((k : ℝ) - s) := by
    have hA_pos : 0 < digitBlockGridSup P L := digitBlockGridSup_pos hb1 P L
    have hlog_q_ne : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hq2)).ne'
    have hA_eq : digitBlockGridSup P L = (q : ℝ) ^ (-s) := by
      rw [Real.rpow_def_of_pos hq_pos]; dsimp only [s, q]
      rw [digitBlockL1LowerBound_def]; push_cast
      have hne : Real.log ((b : ℝ) ^ L) ≠ 0 := by simpa [q] using hlog_q_ne
      rw [show Real.log ((b : ℝ) ^ L) *
          (-(-Real.log (digitBlockGridSup P L) / Real.log ((b : ℝ) ^ L))) =
          Real.log (digitBlockGridSup P L) by field_simp, Real.exp_log hA_pos]
    rw [show (b : ℝ) ^ (k * L) = (q : ℝ) ^ (k : ℝ) by
        dsimp only [q]; rw [Real.rpow_natCast]; push_cast; rw [← pow_mul, mul_comm],
      hA_eq, ← Real.rpow_add hq_pos, sub_eq_add_neg]
  have hrpow_N : (((b : ℝ) ^ (k * L)) * digitBlockGridSup P L) ^ N =
      ((q ^ N : ℕ) : ℝ) ^ ((k : ℝ) - s) := by
    rw [hbase_eq, ← Real.rpow_natCast ((q : ℝ) ^ ((k : ℝ) - s)) N, ← Real.rpow_mul hq_pos.le,
      mul_comm, Real.rpow_mul hq_pos.le, Real.rpow_natCast]; push_cast; rfl
  exact (hsum_box_le.trans_eq hrpow_N).trans
    ((Real.rpow_le_rpow (by positivity) hqN_le_3qQ hks_nn).trans_eq
      (Real.mul_rpow (by positivity) (by positivity)))

/-! ### One-dimensional geometric exponential sum and grid estimate -/

private noncomputable def geomExpNorm (m : ℕ) (y : ℝ) : ℝ :=
  ‖∑ d ∈ Finset.range m, CircleMethod.stdExp ((d : ℝ) * y)‖
private lemma geomExpNorm_nonneg (m : ℕ) (y : ℝ) : 0 ≤ geomExpNorm m y := norm_nonneg _
private lemma geomExpNorm_le_nat (m : ℕ) (y : ℝ) : geomExpNorm m y ≤ m :=
  (norm_sum_le _ _).trans_eq (by simp)

private lemma geomExpNorm_add_intCast (m : ℕ) (y : ℝ) (z : ℤ) :
    geomExpNorm m (y + z) = geomExpNorm m y := by
  dsimp only [geomExpNorm]; congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [show (d : ℝ) * (y + (z : ℝ)) = (d : ℝ) * y + (((d : ℤ) * z : ℤ) : ℝ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

private lemma geomExpNorm_neg (m : ℕ) (y : ℝ) : geomExpNorm m (-y) = geomExpNorm m y := by
  dsimp only [geomExpNorm]
  rw [show (∑ d ∈ Finset.range m, CircleMethod.stdExp ((d : ℝ) * (-y))) =
      star (∑ d ∈ Finset.range m, CircleMethod.stdExp ((d : ℝ) * y)) by
    rw [star_sum]; exact Finset.sum_congr rfl fun d _ ↦ by rw [mul_neg, ← CircleMethod.star_stdExp],
    norm_star]

private lemma geomExpNorm_one_sub (m : ℕ) (y : ℝ) : geomExpNorm m (1 - y) = geomExpNorm m y := by
  rw [show 1 - y = -y + ((1 : ℤ) : ℝ) by norm_num; ring, geomExpNorm_add_intCast, geomExpNorm_neg]

private lemma geomExpNorm_le_inv_sin (m : ℕ) {y : ℝ} (hy : 0 < Real.distInt y) :
    geomExpNorm m y ≤ (Real.sin (Real.pi * Real.distInt y))⁻¹ := by
  let z : ℝ := y - round y
  have hz_abs : |z| = Real.distInt y := (Real.distInt_def y).symm
  have hdist_le : Real.distInt y ≤ 1 / 2 := Real.distInt_le_half y
  have hsin_pos : 0 < Real.sin (Real.pi * Real.distInt y) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy) (by nlinarith [Real.pi_pos])
  have hnorm_sub : ‖CircleMethod.stdExp y - 1‖ = 2 * Real.sin (Real.pi * Real.distInt y) := by
    have hyz : CircleMethod.stdExp y = CircleMethod.stdExp z := by
      conv_lhs => rw [show y = z + (round y : ℝ) by dsimp only [z]; ring]
      exact CircleMethod.stdExp_add_intCast z (round y)
    rw [hyz, show CircleMethod.stdExp z = Complex.exp (Complex.I * ((2 * Real.pi * z : ℝ) : ℂ)) by
        rw [CircleMethod.stdExp_def]; congr 1; push_cast; ring,
      Complex.norm_exp_I_mul_ofReal_sub_one, show (2 * Real.pi * z) / 2 = Real.pi * z by ring,
      Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; congr 1
    rcases le_or_gt 0 z with hz0 | hz0
    · rw [← show Real.distInt y = z by rw [← hz_abs, abs_of_nonneg hz0], abs_of_pos hsin_pos]
    · have habs : Real.distInt y = -z := by rw [← hz_abs, abs_of_neg hz0]
      rw [show Real.pi * z = -(Real.pi * Real.distInt y) by rw [habs]; ring,
        Real.sin_neg, abs_neg, abs_of_pos hsin_pos]
  have hgeom : (∑ d ∈ Finset.range m, CircleMethod.stdExp ((d : ℝ) * y)) *
      (CircleMethod.stdExp y - 1) = CircleMethod.stdExp ((m : ℝ) * y) - 1 := by
    rw [show (∑ d ∈ Finset.range m, CircleMethod.stdExp ((d : ℝ) * y)) =
        ∑ d ∈ Finset.range m, (CircleMethod.stdExp y) ^ d from
      Finset.sum_congr rfl fun d _ ↦ CircleMethod.stdExp_nat_mul d y,
      geom_sum_mul, CircleMethod.stdExp_nat_mul]
  have hprod_le : geomExpNorm m y * (2 * Real.sin (Real.pi * Real.distInt y)) ≤ 2 := by
    rw [← hnorm_sub, geomExpNorm, ← norm_mul, hgeom]
    exact (norm_sub_le _ _).trans_eq (by rw [CircleMethod.norm_stdExp, norm_one]; norm_num)
  rw [← one_div, le_div_iff₀ hsin_pos]; linarith

private lemma geomExpNorm_le_inv_two_distInt (m : ℕ) {y : ℝ} (hy : 0 < Real.distInt y) :
    geomExpNorm m y ≤ (2 * Real.distInt y)⁻¹ := by
  have hdist_le : Real.distInt y ≤ 1 / 2 := Real.distInt_le_half y
  have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hy.le)
    (by nlinarith [Real.pi_pos] : Real.pi * Real.distInt y ≤ Real.pi / 2)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show 2 / Real.pi * (Real.pi * Real.distInt y) = 2 * Real.distInt y by field_simp] at h
  exact (geomExpNorm_le_inv_sin m hy).trans (inv_anti₀ (by positivity) h)

private noncomputable def invMinKernel (t : ℝ) : ℝ := max ((2 * t)⁻¹) ((2 * (1 - t))⁻¹)

private lemma geomExpNorm_le_invMinKernel (m : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    geomExpNorm m t ≤ invMinKernel t := by
  obtain ⟨z, hz⟩ := Real.exists_int_distInt_eq t
  have hmin_le : min t (1 - t) ≤ Real.distInt t := by
    rw [hz]; rcases le_or_gt z 0 with hz0 | hz1
    · have hcast : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
      rw [abs_of_pos (by linarith)]; exact (min_le_left _ _).trans (by linarith)
    · have hcast : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
      rw [abs_of_neg (by linarith)]; exact (min_le_right _ _).trans (by linarith)
  have hmin_pos : 0 < min t (1 - t) := lt_min ht0 (by linarith)
  have h2min : 2 * min t (1 - t) ≤ 2 * Real.distInt t := by linarith
  refine ((geomExpNorm_le_inv_two_distInt m (hmin_pos.trans_le hmin_le)).trans
    (inv_anti₀ (by positivity) h2min)).trans ?_; dsimp only [invMinKernel]
  rcases le_total t (1 - t) with h | h
  · rw [min_eq_left h]; exact le_max_left _ _
  · rw [min_eq_right h]; exact le_max_right _ _

private lemma two_mul_invMinKernel_le_add {c s : ℝ} (hs : 0 ≤ s) (hlo : 0 < c - s)
    (hhi : c + s < 1) : 2 * invMinKernel c ≤ invMinKernel (c - s) + invMinKernel (c + s) := by
  have haux : ∀ a : ℝ, 0 < a - s → 2 * (2 * a)⁻¹ ≤ (2 * (a - s))⁻¹ + (2 * (a + s))⁻¹ :=
    fun a ha ↦ by
      have ha_pos : 0 < a := by linarith
      have hap_pos : 0 < a + s := by linarith
      have hdiff : (2 * (a - s))⁻¹ + (2 * (a + s))⁻¹ - 2 * (2 * a)⁻¹ =
          s ^ 2 / (a * (a - s) * (a + s)) := by field_simp; ring
      linarith [show 0 ≤ s ^ 2 / (a * (a - s) * (a + s)) by positivity]
  dsimp only [invMinKernel]; rw [mul_max_of_nonneg _ _ zero_le_two]
  refine max_le ((haux c hlo).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  refine (haux (1 - c) (by linarith)).trans ?_
  rw [show 1 - c - s = 1 - (c + s) by ring, show 1 - c + s = 1 - (c - s) by ring, add_comm]
  exact add_le_add (le_max_right _ _) (le_max_right _ _)

private lemma continuousOn_invMinKernel {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    ContinuousOn invMinKernel (Set.uIcc p q) := by
  rw [Set.uIcc_of_le hpq]
  exact ((continuousOn_const.mul continuousOn_id).inv₀
      fun t ht ↦ by change 2 * t ≠ 0; linarith [ht.1]).sup
    ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).inv₀
      fun t ht ↦ by change 2 * (1 - t) ≠ 0; linarith [ht.2])

private lemma midpoint_integral_invMinKernel {c δ : ℝ} (hδ : 0 < δ) (hlo : 0 < c - δ)
    (hhi : c + δ < 1) : 2 * δ * invMinKernel c ≤ ∫ t in (c - δ)..(c + δ), invMinKernel t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuousOn_invMinKernel hlo (by linarith) (by linarith)).intervalIntegrable
    (continuousOn_invMinKernel (by linarith) (by linarith) hhi).intervalIntegrable]
  have hsub1 : (∫ t in (c - δ)..c, invMinKernel t) = ∫ s in (0 : ℝ)..δ, invMinKernel (c - s) := by
    have h := (intervalIntegral.integral_comp_sub_left invMinKernel c (a := 0) (b := δ)).symm
    rwa [sub_zero] at h
  have hsub2 : (∫ t in c..(c + δ), invMinKernel t) = ∫ s in (0 : ℝ)..δ, invMinKernel (c + s) := by
    have h := (intervalIntegral.integral_comp_add_right invMinKernel c (a := 0) (b := δ)).symm
    rw [zero_add, add_comm δ c] at h; simp_rw [add_comm _ c] at h; exact h
  rw [hsub1, hsub2]
  have hi1 : IntervalIntegrable (fun s ↦ invMinKernel (c - s)) volume 0 δ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hδ.le]
    have hc1 := continuousOn_invMinKernel (p := c - δ) (q := c) hlo (by linarith) (by linarith)
    rw [Set.uIcc_of_le (by linarith)] at hc1
    exact hc1.comp (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ ⟨by change c - δ ≤ c - s; linarith [hs.2], by change c - s ≤ c; linarith [hs.1]⟩
  have hi2 : IntervalIntegrable (fun s ↦ invMinKernel (c + s)) volume 0 δ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hδ.le]
    have hc2 := continuousOn_invMinKernel (p := c) (q := c + δ) (by linarith) (by linarith) hhi
    rw [Set.uIcc_of_le (by linarith)] at hc2
    exact hc2.comp (continuousOn_const.add continuousOn_id)
      fun s hs ↦ ⟨by change c ≤ c + s; linarith [hs.1], by change c + s ≤ c + δ; linarith [hs.2]⟩
  rw [← intervalIntegral.integral_add hi1 hi2,
    show 2 * δ * invMinKernel c = ∫ _ in (0 : ℝ)..δ, (2 * invMinKernel c) by
      simp [mul_comm δ, mul_assoc]]
  exact intervalIntegral.integral_mono_on hδ.le intervalIntegrable_const (hi1.add hi2)
    fun s hs ↦ two_mul_invMinKernel_le_add hs.1 (by linarith [hs.2]) (by linarith [hs.2])

private lemma two_mul_log_two_le_log_of_four_le {b : ℕ} (hb : 4 ≤ b) :
    2 * Real.log 2 ≤ Real.log (b : ℝ) := by
  have h4 : Real.log (4 : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

private lemma sum_geomExpNorm_range_le_of_small {b m : ℕ} (hb : 4 ≤ b) (hm : m ≤ b) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / (2 * (b : ℝ))) :
    (∑ r ∈ Finset.range b, geomExpNorm m (u + (r : ℝ) / (b : ℝ))) ≤
      2 * (b : ℝ) * Real.log (b : ℝ) := by
  have hb_real : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  let δ : ℝ := 1 / (2 * (b : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have h2b_eq : 1 / (b : ℝ) = 2 * (1 / (2 * (b : ℝ))) := by ring
  have hsplit : (∑ r ∈ Finset.range b, geomExpNorm m (u + (r : ℝ) / (b : ℝ))) =
      geomExpNorm m (u + (0 : ℝ) / (b : ℝ)) +
        (∑ j ∈ Finset.range (b - 2), geomExpNorm m (u + ((j + 1 : ℕ) : ℝ) / (b : ℝ))) +
        geomExpNorm m (u + ((b - 1 : ℕ) : ℝ) / (b : ℝ)) := by
    rw [show Finset.range b = Finset.range ((b - 1) + 1) by congr 1; omega, Finset.sum_range_succ,
      show Finset.range (b - 1) = Finset.range ((b - 2) + 1) by congr 1; omega,
      Finset.sum_range_succ']
    simp only [Nat.cast_zero]; ac_rfl
  have hr0 : geomExpNorm m (u + (0 : ℝ) / (b : ℝ)) ≤ (b : ℝ) :=
    (geomExpNorm_le_nat m _).trans (by exact_mod_cast hm)
  have hrb1 : geomExpNorm m (u + ((b - 1 : ℕ) : ℝ) / (b : ℝ)) ≤ 2 / 3 * (b : ℝ) := by
    let w : ℝ := 1 / (b : ℝ) - u
    have hw_lo : 1 / (2 * (b : ℝ)) ≤ w := by dsimp only [w]; linarith
    have hw_hi : w ≤ 1 / 4 := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hb_real]
    have harg : u + ((b - 1 : ℕ) : ℝ) / (b : ℝ) = 1 - w := by
      dsimp only [w]; rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp; ring
    have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw_lo
    have hdist_w : Real.distInt w = w := by
      refine le_antisymm ((Real.distInt_le_abs_sub_int w 0).trans_eq
        (by simp [abs_of_pos hw_pos])) ?_
      obtain ⟨z, hz⟩ := Real.exists_int_distInt_eq w; rw [hz]
      rcases le_or_gt z 0 with hz0 | hz1
      · have h0 : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
        rw [abs_of_pos (by linarith)]; linarith
      · have h1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
        rw [abs_of_neg (by linarith)]; linarith
    let θ : ℝ := Real.pi / (2 * (b : ℝ))
    have hθ_pos : 0 < θ := by positivity
    have hθ_hi : θ < 2 / 5 := by
      dsimp only [θ]; rw [div_lt_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    have hsin_θ : 3 / (2 * (b : ℝ)) < Real.sin θ := by
      have hcube := Real.sin_gt_sub_cube hθ_pos
      have h73 : 3 / (2 * (b : ℝ)) < 73 / 75 * θ := by
        dsimp only [θ]; field_simp; linarith [Real.pi_gt_d2]
      nlinarith [show θ ^ 2 < 4 / 25 by nlinarith]
    have hθ_le : θ ≤ Real.pi * w := by
      dsimp only [θ]; rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hw_lo Real.pi_pos.le
      nlinarith [show Real.pi * (1 / (2 * (b : ℝ))) * (2 * (b : ℝ)) = Real.pi by field_simp]
    have hsin_mono : Real.sin θ ≤ Real.sin (Real.pi * Real.distInt w) := by
      rw [hdist_w]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) hθ_le
    rw [harg, geomExpNorm_one_sub]
    exact ((geomExpNorm_le_inv_sin m (by rw [hdist_w]; exact hw_pos)).trans
      (inv_anti₀ (by positivity) (hsin_θ.le.trans hsin_mono))).trans_eq (by field_simp)
  let a : ℕ → ℝ := fun j ↦ u + (2 * (j : ℝ) + 1) / (2 * (b : ℝ))
  have ha0_lo : 1 / (2 * (b : ℝ)) ≤ a 0 := by dsimp only [a]; simp; linarith
  have hab_hi : a (b - 2) ≤ 1 - 1 / (b : ℝ) := by
    dsimp only [a]; rw [Nat.cast_sub (by omega)]; push_cast
    linarith [show 1 / (2 * (b : ℝ)) + (2 * ((b : ℝ) - 2) + 1) / (2 * (b : ℝ)) ≤
      1 - 1 / (b : ℝ) by field_simp; linarith]
  have ha_mono : ∀ j ≤ b - 2, a 0 ≤ a j ∧ a j ≤ a (b - 2) := fun j hj ↦ by
    dsimp only [a]; simp only [Nat.cast_zero, mul_zero, zero_add]
    have hj_real : (j : ℝ) ≤ ((b - 2 : ℕ) : ℝ) := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have h2b_nn : (0 : ℝ) ≤ 2 * (b : ℝ) := by positivity
    have hd1 := div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * (j : ℝ) + 1) h2b_nn
    have hd2 := div_le_div_of_nonneg_right
      (by linarith : 2 * (j : ℝ) + 1 ≤ 2 * ((b - 2 : ℕ) : ℝ) + 1) h2b_nn
    exact ⟨by linarith, by linarith⟩
  have hmid_sum : (∑ j ∈ Finset.range (b - 2), geomExpNorm m (u + ((j + 1 : ℕ) : ℝ) / (b : ℝ))) ≤
      (b : ℝ) * (Real.log (b : ℝ) - Real.log 2 / 2) := by
    have hterm_le : ∀ j ∈ Finset.range (b - 2),
        (b : ℝ)⁻¹ * geomExpNorm m (u + ((j + 1 : ℕ) : ℝ) / (b : ℝ)) ≤
          ∫ t in (a j)..(a (j + 1)), invMinKernel t := fun j hj ↦ by
      have hj_lt : j < b - 2 := Finset.mem_range.mp hj
      let c : ℝ := u + ((j + 1 : ℕ) : ℝ) / (b : ℝ)
      have hc_lo : c - δ = a j := by dsimp only [c, δ, a]; push_cast; field_simp; ring
      have hc_hi : c + δ = a (j + 1) := by dsimp only [c, δ, a]; push_cast; field_simp; ring
      have haj_pos : 0 < a j :=
        lt_of_lt_of_le (by positivity) (ha0_lo.trans (ha_mono j (by omega)).1)
      have haj1_lt : a (j + 1) < 1 := lt_of_le_of_lt ((ha_mono (j + 1) (by omega)).2.trans hab_hi)
        (by linarith [show 0 < 1 / (b : ℝ) by positivity])
      rw [show (b : ℝ)⁻¹ = 2 * δ by dsimp only [δ]; field_simp]
      exact (mul_le_mul_of_nonneg_left
        (geomExpNorm_le_invMinKernel m (by linarith) (by linarith)) (by positivity)).trans
        (by rw [← hc_lo, ← hc_hi]
            exact midpoint_integral_invMinKernel hδ_pos (hc_lo ▸ haj_pos) (hc_hi ▸ haj1_lt))
    have hadj : (∑ j ∈ Finset.range (b - 2), ∫ t in (a j)..(a (j + 1)), invMinKernel t) =
        ∫ t in (a 0)..(a (b - 2)), invMinKernel t :=
      intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦
        (continuousOn_invMinKernel
          (lt_of_lt_of_le (by positivity) (ha0_lo.trans (ha_mono j (by omega)).1))
          (by dsimp only [a]; gcongr; omega)
          (lt_of_le_of_lt ((ha_mono (j + 1) (by omega)).2.trans hab_hi)
            (by linarith [show 0 < 1 / (b : ℝ) by positivity]))).intervalIntegrable
    have h1b : 1 / (b : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hb_real
    have hdom_le : (∫ t in (a 0)..(a (b - 2)), invMinKernel t) ≤
        ∫ t in (1 / (2 * (b : ℝ)))..(1 - 1 / (b : ℝ)), invMinKernel t :=
      intervalIntegral.integral_mono_interval ha0_lo (ha_mono (b - 2) le_rfl).1 hab_hi
        (Filter.Eventually.of_forall fun t ↦ by
          change (0 : ℝ) ≤ max ((2 * t)⁻¹) ((2 * (1 - t))⁻¹)
          rcases le_or_gt 0 t with ht | ht
          · exact le_trans (by positivity) (le_max_left _ _)
          · exact le_trans (inv_nonneg.mpr (by linarith)) (le_max_right _ _))
        (continuousOn_invMinKernel (by positivity) (by linarith)
          (by linarith [show 0 < 1 / (b : ℝ) by positivity])).intervalIntegrable
    have hint_eval : (∫ t in (1 / (2 * (b : ℝ)))..(1 - 1 / (b : ℝ)), invMinKernel t) =
        Real.log (b : ℝ) - Real.log 2 / 2 := by
      have h12b : 1 / (2 * (b : ℝ)) ≤ 1 / 2 := by linarith
      have hhalf_hi : (1 / 2 : ℝ) ≤ 1 - 1 / (b : ℝ) := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (continuousOn_invMinKernel (by positivity) h12b (by norm_num)).intervalIntegrable
        (continuousOn_invMinKernel (by norm_num) hhalf_hi
          (by linarith [show 0 < 1 / (b : ℝ) by positivity])).intervalIntegrable]
      have hleft_eq : (∫ t in (1 / (2 * (b : ℝ)))..(1 / 2), invMinKernel t) =
          Real.log (b : ℝ) / 2 := by
        have hcongr : Set.EqOn invMinKernel (fun t : ℝ ↦ (2 : ℝ)⁻¹ * t⁻¹)
            (Set.uIcc (1 / (2 * (b : ℝ))) (1 / 2)) := by
          rw [Set.uIcc_of_le h12b]; intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          have hle : (2 * (1 - t))⁻¹ ≤ (2 * t)⁻¹ := inv_anti₀ (by positivity) (by linarith [ht.2])
          dsimp only [invMinKernel]; rw [max_eq_left hle, mul_inv]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
          integral_inv_of_pos (by positivity) (by norm_num),
          show (1 / 2 : ℝ) / (1 / (2 * (b : ℝ))) = (b : ℝ) by field_simp]; ring
      have hright_eq : (∫ t in (1 / 2 : ℝ)..(1 - 1 / (b : ℝ)), invMinKernel t) =
          (Real.log (b : ℝ) - Real.log 2) / 2 := by
        have hrefl := intervalIntegral.integral_comp_sub_left invMinKernel 1
          (a := 1 / (b : ℝ)) (b := 1 / 2)
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hrefl; rw [← hrefl]
        have h1b_half : 1 / (b : ℝ) ≤ 1 / 2 := by linarith
        have hcongr : Set.EqOn (fun s : ℝ ↦ invMinKernel (1 - s)) (fun s : ℝ ↦ (2 : ℝ)⁻¹ * s⁻¹)
            (Set.uIcc (1 / (b : ℝ)) (1 / 2)) := by
          rw [Set.uIcc_of_le h1b_half]; intro s hs
          have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
          have hle : (2 * (1 - s))⁻¹ ≤ (2 * s)⁻¹ := inv_anti₀ (by positivity) (by linarith [hs.2])
          dsimp only [invMinKernel]; rw [sub_sub_cancel, max_comm, max_eq_left hle, mul_inv]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
          integral_inv_of_pos (by positivity) (by norm_num),
          show (1 / 2 : ℝ) / (1 / (b : ℝ)) = (b : ℝ) / 2 by field_simp,
          Real.log_div hb_pos.ne' two_ne_zero]; ring
      rw [hleft_eq, hright_eq]; ring
    have hsum_inv : (b : ℝ)⁻¹ *
        (∑ j ∈ Finset.range (b - 2), geomExpNorm m (u + ((j + 1 : ℕ) : ℝ) / (b : ℝ))) ≤
        Real.log (b : ℝ) - Real.log 2 / 2 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hterm_le).trans (hadj.trans_le (hdom_le.trans_eq hint_eval))
    have hmul := mul_le_mul_of_nonneg_left hsum_inv hb_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul] at hmul
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4 := two_mul_log_two_le_log_of_four_le hb
  rw [hsplit]; nlinarith

private theorem sum_geomExpNorm_grid_le {b m : ℕ} (hb : 4 ≤ b) (hm : m ≤ b) (x : ℝ) :
    (∑ i : Fin b, geomExpNorm m (x + ((i : ℕ) : ℝ) / (b : ℝ))) ≤
      2 * (b : ℝ) * Real.log (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb_int : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
  let k₀ : ℤ := ⌊(b : ℝ) * x⌋
  let u₀ : ℝ := x - (k₀ : ℝ) / (b : ℝ)
  have hu₀_lo : 0 ≤ u₀ := by
    dsimp only [u₀]; rw [sub_nonneg, div_le_iff₀ hb_pos]; linarith [Int.floor_le ((b : ℝ) * x)]
  have hu₀_hi : u₀ < 1 / (b : ℝ) := by
    dsimp only [u₀]; have hlt := Int.lt_floor_add_one ((b : ℝ) * x); field_simp; linarith
  let remMap : Fin b → Fin b := fun i ↦ ⟨((k₀ + (i : ℕ)) % (b : ℤ)).toNat, by
    have := Int.emod_nonneg (k₀ + (i : ℕ)) hb_int.ne'
    have := Int.emod_lt_of_pos (k₀ + (i : ℕ)) hb_int; omega⟩
  have hrem_inj : Function.Injective remMap := fun i₁ i₂ heq ↦ by
    have hval : (((k₀ + (i₁ : ℕ)) % (b : ℤ)).toNat : ℤ) =
        (((k₀ + (i₂ : ℕ)) % (b : ℤ)).toNat : ℤ) := congrArg Nat.cast (congrArg Fin.val heq)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hb_int.ne'),
      Int.toNat_of_nonneg (Int.emod_nonneg _ hb_int.ne')] at hval
    have hdvd : (b : ℤ) ∣ (k₀ + (i₁ : ℕ)) - (k₀ + (i₂ : ℕ)) := Int.ModEq.dvd (Int.ModEq.symm hval)
    rw [show (k₀ + (i₁ : ℕ)) - (k₀ + (i₂ : ℕ)) = (i₁ : ℤ) - (i₂ : ℤ) by ring] at hdvd
    obtain ⟨c, hc⟩ := hdvd; have hi₁ := i₁.is_lt; have hi₂ := i₂.is_lt
    rcases lt_trichotomy c 0 with hc0 | rfl | hc0
    · have : c ≤ -1 := by omega
      have : (b : ℤ) * c ≤ -(b : ℤ) := by nlinarith
      omega
    · exact Fin.ext (by omega)
    · have : 1 ≤ c := by omega
      have : (b : ℤ) ≤ (b : ℤ) * c := by nlinarith
      omega
  let remEquiv : Fin b ≃ Fin b :=
    Equiv.ofBijective remMap (Finite.injective_iff_bijective.mp hrem_inj)
  have hshift_eq : ∀ i : Fin b, geomExpNorm m (x + ((i : ℕ) : ℝ) / (b : ℝ)) =
      geomExpNorm m (u₀ + ((remEquiv i : ℕ) : ℝ) / (b : ℝ)) := fun i ↦ by
    let z : ℤ := k₀ + (i : ℕ)
    have hdiv_mod : z % (b : ℤ) + z / (b : ℤ) * (b : ℤ) = z := Int.emod_add_ediv_mul z b
    have hrem_cast : ((remEquiv i : ℕ) : ℝ) = ((z % (b : ℤ) : ℤ) : ℝ) := by
      change ((remMap i : ℕ) : ℝ) = ((z % (b : ℤ) : ℤ) : ℝ); dsimp only [remMap]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hb_int.ne')]
    have hz_real : ((z % (b : ℤ) : ℤ) : ℝ) + ((z / (b : ℤ) : ℤ) : ℝ) * (b : ℝ) = (z : ℝ) := by
      exact_mod_cast hdiv_mod
    have hz_def : (z : ℝ) = (k₀ : ℝ) + ((i : ℕ) : ℝ) := by dsimp only [z]; push_cast; rfl
    rw [show x + ((i : ℕ) : ℝ) / (b : ℝ) =
      (u₀ + ((remEquiv i : ℕ) : ℝ) / (b : ℝ)) + ((z / (b : ℤ) : ℤ) : ℝ) by
        rw [hrem_cast]; dsimp only [u₀]; field_simp; linarith, geomExpNorm_add_intCast]
  simp_rw [hshift_eq]
  rw [Equiv.sum_comp remEquiv (fun r : Fin b ↦ geomExpNorm m (u₀ + ((r : ℕ) : ℝ) / (b : ℝ))),
    Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ geomExpNorm m (u₀ + (r : ℝ) / (b : ℝ))) b]
  rcases le_or_gt u₀ (1 / (2 * (b : ℝ))) with hu_half | hu_half
  · exact sum_geomExpNorm_range_le_of_small hb hm hu₀_lo hu_half
  · let u₁ : ℝ := 1 / (b : ℝ) - u₀
    have h2b_eq : 1 / (b : ℝ) = 2 * (1 / (2 * (b : ℝ))) := by ring
    rw [← Finset.sum_range_reflect]
    have hrefl : (∑ s ∈ Finset.range b, geomExpNorm m (u₀ + ((b - 1 - s : ℕ) : ℝ) / (b : ℝ))) =
        ∑ s ∈ Finset.range b, geomExpNorm m (u₁ + (s : ℝ) / (b : ℝ)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : s < b := Finset.mem_range.mp hs
      have hcast : ((b - 1 - s : ℕ) : ℝ) = (b : ℝ) - 1 - (s : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [show u₀ + ((b - 1 - s : ℕ) : ℝ) / (b : ℝ) = 1 - (u₁ + (s : ℝ) / (b : ℝ)) by
        dsimp only [u₁]; rw [hcast]; field_simp; ring, geomExpNorm_one_sub]
    rw [hrefl]; exact sum_geomExpNorm_range_le_of_small hb hm (by dsimp only [u₁]; linarith)
      (by dsimp only [u₁]; linarith)

/-! ### Special digit sets: Cartesian boxes and large-cardinality alphabets -/

private lemma stdExp_sum_eq_prod {k : ℕ} (f : Fin k → ℝ) :
    CircleMethod.stdExp (∑ r : Fin k, f r) = ∏ r : Fin k, CircleMethod.stdExp (f r) := by
  induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
  | empty => simp
  | cons r s hrs ih => rw [Finset.sum_cons, Finset.prod_cons, CircleMethod.stdExp_add, ih]

private lemma digitFourierSymbol_uniformDigitMeasure {k b : ℕ} {D : Finset (Fin k → Fin b)}
    (hD : D.Nonempty) (y : Fin k → ℝ) :
    digitFourierSymbol (uniformDigitMeasure D) y =
      (D.card : ℝ)⁻¹ * ‖∑ d ∈ D, CircleMethod.stdExp (∑ r : Fin k, ((d r : ℕ) : ℝ) * y r)‖ := by
  rw [digitFourierSymbol_eq_norm_stdExp]
  have hsum_D : (∑ d : Fin k → Fin b, (((uniformDigitMeasure D) {d}).toReal : ℂ) *
        CircleMethod.stdExp (∑ r : Fin k, ((d r : ℕ) : ℝ) * y r)) =
      (((D.card : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ d ∈ D, CircleMethod.stdExp (∑ r : Fin k, ((d r : ℕ) : ℝ) * y r) := by
    classical
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ D)]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [uniformDigitMeasure_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hd h,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · intro d _ hd
      rw [uniformDigitMeasure_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h hd,
        ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul]
  have _ := hD
  rw [hsum_D, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private lemma norm_sum_Icc_stdExp_eq_geomExpNorm {b : ℕ} (u v : Fin b) (huv : u ≤ v) (y : ℝ) :
    ‖∑ d ∈ Finset.Icc u v, CircleMethod.stdExp (((d : ℕ) : ℝ) * y)‖ =
      geomExpNorm ((Finset.Icc u v).card) y := by
  let m : ℕ := (v : ℕ) + 1 - (u : ℕ)
  rw [show (Finset.Icc u v).card = m by simp [Fin.card_Icc, m]]
  have himg : Finset.Icc u v = (Finset.range m).attach.image (fun ⟨j, hj⟩ ↦ (⟨(u : ℕ) + j, by
      have := Finset.mem_range.mp hj; have := v.is_lt; have : (u : ℕ) ≤ (v : ℕ) := huv
      omega⟩ : Fin b)) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_range, Fin.le_def]
    refine ⟨fun ⟨_, _⟩ ↦ ⟨(d : ℕ) - (u : ℕ), by omega, Fin.ext (by dsimp only; omega)⟩, ?_⟩
    rintro ⟨j, _, rfl⟩; dsimp only; exact ⟨by omega, by omega⟩
  rw [himg, Finset.sum_image]
  · rw [Finset.sum_attach (Finset.range m) (fun j ↦
      CircleMethod.stdExp ((((u : ℕ) + j : ℕ) : ℝ) * y))]
    have hfac : (∑ j ∈ Finset.range m, CircleMethod.stdExp ((((u : ℕ) + j : ℕ) : ℝ) * y)) =
        CircleMethod.stdExp (((u : ℕ) : ℝ) * y) *
          ∑ j ∈ Finset.range m, CircleMethod.stdExp ((j : ℝ) * y) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← CircleMethod.stdExp_add]; congr 1; push_cast; ring
    rw [hfac, norm_mul, CircleMethod.norm_stdExp, one_mul, geomExpNorm]
  · rintro ⟨j₁, _⟩ _ ⟨j₂, _⟩ _ heq
    have hval := congrArg Fin.val heq; dsimp only at hval; apply Subtype.ext; change j₁ = j₂; omega

/-- Product-of-intervals lower bound on `digitBlockL1LowerBound`: for $b \ge 4$ and $u \le v$ in
$\{0,\dots,b-1\}^k$, $\mathcal{D} = \prod_{r=1}^k [u_r, v_r]$ satisfies
$\mathrm{digitBlockL1LowerBound}(\mathbb{U}_{\mathcal{D}}, 1) \ge
\log(\#\mathcal{D}) / \log b - k \log(2 \log b) / \log b$. -/
theorem digitBlockL1LowerBound_Icc_ge {k b : ℕ} (hb : 4 ≤ b) (u v : Fin k → Fin b) (huv : u ≤ v) :
    let D : Finset (Fin k → Fin b) := Fintype.piFinset fun r : Fin k ↦ Finset.Icc (u r) (v r)
    Real.log (D.card : ℝ) / Real.log (b : ℝ) -
        (k : ℝ) * Real.log (2 * Real.log (b : ℝ)) / Real.log (b : ℝ) ≤
      digitBlockL1LowerBound (uniformDigitMeasure D) 1 := by
  intro D
  have hD_ne : D.Nonempty :=
    ⟨u, Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_Icc.mpr ⟨le_rfl, huv r⟩⟩
  let P : Measure (Fin k → Fin b) := uniformDigitMeasure D
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformDigitMeasure hD_ne
  let m : Fin k → ℕ := fun r ↦ (Finset.Icc (u r) (v r)).card
  have hm_le : ∀ r : Fin k, m r ≤ b := fun _ ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin b)
  have hsym_eq : ∀ y : Fin k → ℝ,
      digitFourierSymbol P y = (D.card : ℝ)⁻¹ * ∏ r : Fin k, geomExpNorm (m r) (y r) := fun y ↦ by
    rw [digitFourierSymbol_uniformDigitMeasure hD_ne y]
    have hprod_sum : (∑ d ∈ D, CircleMethod.stdExp (∑ r : Fin k, ((d r : ℕ) : ℝ) * y r)) =
        ∏ r : Fin k, ∑ c ∈ Finset.Icc (u r) (v r), CircleMethod.stdExp (((c : ℕ) : ℝ) * y r) := by
      simp_rw [stdExp_sum_eq_prod]
      exact (Finset.prod_univ_sum (fun r : Fin k ↦ Finset.Icc (u r) (v r))
        (fun r c ↦ CircleMethod.stdExp (((c : ℕ) : ℝ) * y r))).symm
    rw [hprod_sum, norm_prod]; congr 1
    exact Finset.prod_congr rfl fun r _ ↦
      norm_sum_Icc_stdExp_eq_geomExpNorm (u r) (v r) (huv r) (y r)
  have hsup_le : digitBlockGridSup P 1 ≤ (2 * Real.log (b : ℝ)) ^ k / (D.card : ℝ) := by
    refine digitBlockGridSup_one_le_of_forall P fun x ↦ ?_
    simp_rw [hsym_eq, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (r : Fin k) (c : Fin b) ↦
      geomExpNorm (m r) (x r + ((c : ℕ) : ℝ) / (b : ℝ)))]
    have hprod_le : (∏ r : Fin k, ∑ c : Fin b, geomExpNorm (m r) (x r + ((c : ℕ) : ℝ) / (b : ℝ))) ≤
        ∏ _r : Fin k, (2 * (b : ℝ) * Real.log (b : ℝ)) := by
      gcongr with r
      · exact fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ geomExpNorm_nonneg _ _
      · exact sum_geomExpNorm_grid_le hb (hm_le r) (x r)
    have hb_pos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (by positivity)).trans_eq ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show (2 * (b : ℝ) * Real.log (b : ℝ)) ^ k =
      (b : ℝ) ^ k * (2 * Real.log (b : ℝ)) ^ k by ring]; field_simp
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD_ne.card_pos
  have hlog_sup := (Real.log_le_log (digitBlockGridSup_pos (by omega) P 1) hsup_le).trans_eq
    (by rw [Real.log_div (by positivity) hD_pos.ne', Real.log_pow])
  rw [digitBlockL1LowerBound_def]; simp only [pow_one, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hlogb_pos.le

/-- Real-interval Cartesian box lower bound on `digitBlockL1LowerBound`: for $b \ge 4$ and any
nonempty digit set $\mathcal{D} = \prod_{r=1}^k [a_r, c_r] \cap \{0,\dots,b-1\}^k$,
$\mathrm{digitBlockL1LowerBound}(\mathbb{U}_{\mathcal{D}}, 1) \ge
\log(\#\mathcal{D}) / \log b - k \log(2 \log b) / \log b$. -/
theorem digitBlockL1LowerBound_box_ge {k b : ℕ} (hb : 4 ≤ b) (a c : Fin k → ℝ)
    {D : Finset (Fin k → Fin b)} (hD_ne : D.Nonempty)
    (hD : D = Finset.univ.filter fun d : Fin k → Fin b ↦
      ∀ r : Fin k, a r ≤ ((d r : ℕ) : ℝ) ∧ ((d r : ℕ) : ℝ) ≤ c r) :
    Real.log (D.card : ℝ) / Real.log (b : ℝ) -
        (k : ℝ) * Real.log (2 * Real.log (b : ℝ)) / Real.log (b : ℝ) ≤
      digitBlockL1LowerBound (uniformDigitMeasure D) 1 := by
  let S (r : Fin k) : Finset (Fin b) :=
    Finset.univ.filter fun d : Fin b ↦ a r ≤ ((d : ℕ) : ℝ) ∧ ((d : ℕ) : ℝ) ≤ c r
  obtain ⟨d₀, hd₀⟩ := hD_ne
  have hS_ne : ∀ r : Fin k, (S r).Nonempty := fun r ↦ by
    have hd₀' := hd₀; rw [hD, Finset.mem_filter] at hd₀'
    exact ⟨d₀ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀'.2 r⟩⟩
  let u : Fin k → Fin b := fun r ↦ (S r).min' (hS_ne r)
  let v : Fin k → Fin b := fun r ↦ (S r).max' (hS_ne r)
  have huv : u ≤ v := fun r ↦ Finset.min'_le (S r) _ (Finset.max'_mem (S r) (hS_ne r))
  have hS_eq : ∀ r : Fin k, S r = Finset.Icc (u r) (v r) := fun r ↦ by
    ext d; simp only [Finset.mem_Icc]
    refine ⟨fun hd ↦ ⟨Finset.min'_le _ _ hd, Finset.le_max' _ _ hd⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    have hu_mem := (Finset.mem_filter.mp (Finset.min'_mem (S r) (hS_ne r))).2
    have hv_mem := (Finset.mem_filter.mp (Finset.max'_mem (S r) (hS_ne r))).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨hu_mem.1.trans (by exact_mod_cast hlo), (by exact_mod_cast hhi : _ ≤ _).trans hv_mem.2⟩⟩
  have hD_pi : D = Fintype.piFinset fun r : Fin k ↦ Finset.Icc (u r) (v r) := by
    ext d; rw [hD, Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, ← hS_eq]; exact forall_congr' fun r ↦ by simp [S]
  rw [hD_pi]; exact digitBlockL1LowerBound_Icc_ge hb u v huv

/-- Quantitative lower bound for large-cardinality digit alphabets $\#\mathcal{D} \ge b^k - t$:
whenever $b \ge 4$ and $t < b^k$, $\mathrm{digitBlockL1LowerBound}(\mathbb{U}_{\mathcal{D}}, 1) \ge
(\log(b^k - t) - \log((2 \log b)^k + t)) / \log b$. -/
theorem digitBlockL1LowerBound_of_card_ge {k b t : ℕ} (hb : 4 ≤ b) (ht : t < b ^ k)
    {D : Finset (Fin k → Fin b)} (hcard : b ^ k - t ≤ D.card) :
    (Real.log ((b : ℝ) ^ k - (t : ℝ)) - Real.log ((2 * Real.log (b : ℝ)) ^ k + (t : ℝ))) /
        Real.log (b : ℝ) ≤
      digitBlockL1LowerBound (uniformDigitMeasure D) 1 := by
  have hD_pos_nat : 0 < D.card := by omega
  have hD_ne : D.Nonempty := Finset.card_pos.mp hD_pos_nat
  let P : Measure (Fin k → Fin b) := uniformDigitMeasure D
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformDigitMeasure hD_ne
  have hsym_le : ∀ y : Fin k → ℝ, (D.card : ℝ) * digitFourierSymbol P y ≤
      (∏ r : Fin k, geomExpNorm b (y r)) + (t : ℝ) := fun y ↦ by
    classical
    rw [digitFourierSymbol_uniformDigitMeasure hD_ne y, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hD_pos_nat.ne'), one_mul]
    have hcompl : (∑ d ∈ D, CircleMethod.stdExp (∑ r : Fin k, ((d r : ℕ) : ℝ) * y r)) =
        (∑ d : Fin k → Fin b, CircleMethod.stdExp (∑ r : Fin k, ((d r : ℕ) : ℝ) * y r)) -
          ∑ d ∈ Dᶜ, CircleMethod.stdExp (∑ r : Fin k, ((d r : ℕ) : ℝ) * y r) := by
      rw [eq_sub_iff_add_eq, Finset.sum_add_sum_compl]
    have huniv_prod :
        ‖∑ d : Fin k → Fin b, CircleMethod.stdExp (∑ r : Fin k, ((d r : ℕ) : ℝ) * y r)‖ =
          ∏ r : Fin k, geomExpNorm b (y r) := by
      have hprod : (∑ d : Fin k → Fin b, CircleMethod.stdExp (∑ r : Fin k, ((d r : ℕ) : ℝ) * y r)) =
          ∏ r : Fin k, ∑ c : Fin b, CircleMethod.stdExp (((c : ℕ) : ℝ) * y r) := by
        simp_rw [stdExp_sum_eq_prod]
        exact (Fintype.prod_sum (fun (r : Fin k) (c : Fin b) ↦
          CircleMethod.stdExp (((c : ℕ) : ℝ) * y r))).symm
      rw [hprod, norm_prod]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Fin.sum_univ_eq_sum_range (fun c : ℕ ↦ CircleMethod.stdExp ((c : ℝ) * y r)) b,
        geomExpNorm]
    have hcompl_le :
        ‖∑ d ∈ Dᶜ, CircleMethod.stdExp (∑ r : Fin k, ((d r : ℕ) : ℝ) * y r)‖ ≤ (t : ℝ) := by
      have hle_univ : D.card ≤ b ^ k := by simpa [Fintype.card_fin] using D.card_le_univ
      have hcompl_eq : Dᶜ.card = b ^ k - D.card := by simp [Finset.card_compl, Fintype.card_fin]
      exact (norm_sum_le _ _).trans ((by simp : _ = (Dᶜ.card : ℝ)).trans_le
        (by exact_mod_cast (by omega : Dᶜ.card ≤ t)))
    rw [hcompl]; exact (norm_sub_le _ _).trans (by linarith [huniv_prod])
  have hbkt_pos : 0 < (b : ℝ) ^ k - (t : ℝ) := by
    have hlt : (t : ℝ) < ((b ^ k : ℕ) : ℝ) := by exact_mod_cast ht
    push_cast at hlt; linarith
  have hD_ge : (b : ℝ) ^ k - (t : ℝ) ≤ (D.card : ℝ) := by
    have hnat : ((b ^ k - t : ℕ) : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hcard
    rwa [Nat.cast_sub ht.le, Nat.cast_pow] at hnat
  have hsup_le : digitBlockGridSup P 1 ≤
      ((2 * Real.log (b : ℝ)) ^ k + (t : ℝ)) / ((b : ℝ) ^ k - (t : ℝ)) := by
    refine digitBlockGridSup_one_le_of_forall P fun x ↦ ?_
    have hsum_mul : (D.card : ℝ) * (∑ i : Fin k → Fin b,
          digitFourierSymbol P (fun r ↦ x r + ((i r : ℕ) : ℝ) / (b : ℝ))) ≤
        (b : ℝ) ^ k * ((2 * Real.log (b : ℝ)) ^ k + (t : ℝ)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun _ _ ↦ hsym_le _).trans ?_
      rw [Finset.sum_add_distrib, ← Fintype.prod_sum (fun (r : Fin k) (c : Fin b) ↦
        geomExpNorm b (x r + ((c : ℕ) : ℝ) / (b : ℝ)))]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      have hp : (∏ r : Fin k, ∑ c : Fin b, geomExpNorm b (x r + ((c : ℕ) : ℝ) / (b : ℝ))) ≤
          ∏ _r : Fin k, (2 * (b : ℝ) * Real.log (b : ℝ)) := by
        gcongr with r
        · exact fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ geomExpNorm_nonneg _ _
        · exact sum_geomExpNorm_grid_le hb le_rfl (x r)
      refine (add_le_add hp le_rfl).trans_eq ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    have hD_pos : (0 : ℝ) < (D.card : ℝ) := by linarith
    have hb_pos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
    have hdiv1 : ((b : ℝ) ^ k)⁻¹ * (∑ i : Fin k → Fin b,
          digitFourierSymbol P (fun r ↦ x r + ((i r : ℕ) : ℝ) / (b : ℝ))) ≤
        ((2 * Real.log (b : ℝ)) ^ k + (t : ℝ)) / (D.card : ℝ) := by
      rw [le_div_iff₀ hD_pos]
      have hmul := mul_le_mul_of_nonneg_left hsum_mul (inv_nonneg.mpr hb_pos.le)
      rw [← mul_assoc, mul_comm ((b : ℝ) ^ k)⁻¹, mul_assoc, inv_mul_cancel_left₀ hb_pos.ne',
        mul_comm (D.card : ℝ)] at hmul
      exact hmul
    refine hdiv1.trans (div_le_div_of_nonneg_left ?_ hbkt_pos hD_ge)
    have : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
    positivity
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlog_sup := (Real.log_le_log (digitBlockGridSup_pos (by omega) P 1) hsup_le).trans_eq
    (Real.log_div (by positivity) hbkt_pos.ne')
  rw [digitBlockL1LowerBound_def]; simp only [pow_one]
  exact div_le_div_of_nonneg_right (by linarith) hlogb_pos.le

/-- Asymptotic full-dimension limit: for $k \ge 1$ and any $t \in \mathbb{N}$,
$\lim_{b \to \infty} (\log(b^k - t) - \log((2 \log b)^k + t)) / \log b = k$. -/
theorem tendsto_largeCardLowerTerm_atTop {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    Tendsto (fun b : ℕ ↦
      (Real.log ((b : ℝ) ^ k - (t : ℝ)) - Real.log ((2 * Real.log (b : ℝ)) ^ k + (t : ℝ))) /
        Real.log (b : ℝ)) atTop (𝓝 (k : ℝ)) := by
  have hlog_atTop : Tendsto (fun b : ℕ ↦ Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpart1 : Tendsto (fun b : ℕ ↦ Real.log ((b : ℝ) ^ k - (t : ℝ)) / Real.log (b : ℝ))
      atTop (𝓝 (k : ℝ)) := by
    have hbk_atTop : Tendsto (fun b : ℕ ↦ (b : ℝ) ^ k) atTop atTop :=
      (tendsto_pow_atTop (by omega : k ≠ 0)).comp tendsto_natCast_atTop_atTop
    have hratio : Tendsto (fun b : ℕ ↦ 1 - (t : ℝ) / (b : ℝ) ^ k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hbk_atTop)
    have hlog_ratio : Tendsto (fun b : ℕ ↦ Real.log (1 - (t : ℝ) / (b : ℝ) ^ k)) atTop (𝓝 0) := by
      rw [← Real.log_one]; exact (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    have hrem := hlog_ratio.div_atTop hlog_atTop
    have heq : (fun b : ℕ ↦ Real.log ((b : ℝ) ^ k - (t : ℝ)) / Real.log (b : ℝ)) =ᶠ[atTop]
        fun b : ℕ ↦ (k : ℝ) + Real.log (1 - (t : ℝ) / (b : ℝ) ^ k) / Real.log (b : ℝ) := by
      refine (eventually_ge_atTop (t + 2)).mono fun b hb ↦ ?_; dsimp only
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
      have hlogb_ne : Real.log (b : ℝ) ≠ 0 := (Real.log_pos hb_gt1).ne'
      have hbk_ge : (b : ℝ) ≤ (b : ℝ) ^ k := le_self_pow₀ hb_gt1.le (by omega)
      have ht_lt : (t : ℝ) < (b : ℝ) ^ k := by
        have : (t : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hb
        linarith
      have h1_pos : 0 < 1 - (t : ℝ) / (b : ℝ) ^ k := by
        rw [sub_pos, div_lt_one (by positivity)]; exact ht_lt
      rw [show (b : ℝ) ^ k - (t : ℝ) =
            (b : ℝ) ^ k * (1 - (t : ℝ) / (b : ℝ) ^ k) by field_simp,
        Real.log_mul (by positivity) h1_pos.ne', Real.log_pow, add_div,
        mul_div_cancel_right₀ _ hlogb_ne]
    exact (by simpa using tendsto_const_nhds.add hrem :
      Tendsto (fun b : ℕ ↦ (k : ℝ) + Real.log (1 - (t : ℝ) / (b : ℝ) ^ k) / Real.log (b : ℝ))
        atTop (𝓝 (k : ℝ))).congr' heq.symm
  have hpart2 : Tendsto
      (fun b : ℕ ↦ Real.log ((2 * Real.log (b : ℝ)) ^ k + (t : ℝ)) / Real.log (b : ℝ))
      atTop (𝓝 0) := by
    have hsqrt_atTop := Real.tendsto_sqrt_atTop.comp hlog_atTop
    have hupper_tend : Tendsto
        (fun b : ℕ ↦ Real.log ((2 : ℝ) ^ k + (t : ℝ)) / Real.log (b : ℝ) +
          (2 * (k : ℝ)) / Real.sqrt (Real.log (b : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hlog_atTop).add
        (tendsto_const_nhds.div_atTop hsqrt_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
    · refine (eventually_ge_atTop 4).mono fun b hb ↦ ?_
      have hlogb_gt1 : 1 < Real.log (b : ℝ) := by
        linarith [two_mul_log_two_le_log_of_four_le hb, Real.log_two_gt_d9]
      have hge1 : 1 ≤ (2 * Real.log (b : ℝ)) ^ k + (t : ℝ) := by
        linarith [one_le_pow₀ (n := k) (by linarith : 1 ≤ 2 * Real.log (b : ℝ)),
          show (0 : ℝ) ≤ (t : ℝ) by positivity]
      exact div_nonneg (Real.log_nonneg hge1) (by linarith)
    · refine (eventually_ge_atTop 4).mono fun b hb ↦ ?_
      let L : ℝ := Real.log (b : ℝ)
      have hL_gt1 : 1 < L := by
        dsimp only [L]; linarith [two_mul_log_two_le_log_of_four_le hb, Real.log_two_gt_d9]
      have hL_pos : 0 < L := by linarith
      have hLk : 1 ≤ L ^ k := one_le_pow₀ hL_gt1.le
      have hnum_le : (2 * L) ^ k + (t : ℝ) ≤ ((2 : ℝ) ^ k + (t : ℝ)) * L ^ k := by
        rw [mul_pow, add_mul]
        linarith [le_mul_of_one_le_right (by positivity : 0 ≤ (t : ℝ)) hLk]
      have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
      have hlogL_le : Real.log L ≤ 2 * Real.sqrt L := by
        linarith [Real.log_le_sub_one_of_pos hsqrt_pos, Real.log_sqrt hL_pos.le]
      have hlog_num : Real.log ((2 * L) ^ k + (t : ℝ)) ≤
          Real.log ((2 : ℝ) ^ k + (t : ℝ)) + (2 * (k : ℝ)) * Real.sqrt L :=
        (Real.log_le_log (by positivity) hnum_le).trans
          (by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; nlinarith)
      have hsq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_pos.le).symm
      refine (div_le_div_of_nonneg_right hlog_num hL_pos.le).trans_eq ?_
      rw [add_div]; congr 1
      exact (congrArg (fun d ↦ 2 * (k : ℝ) * Real.sqrt L / d) hsq).trans
        (mul_div_mul_right (2 * (k : ℝ)) (Real.sqrt L) hsqrt_pos.ne')
  simpa [sub_div] using hpart1.sub hpart2

end Papers.arxiv_2412_12070
