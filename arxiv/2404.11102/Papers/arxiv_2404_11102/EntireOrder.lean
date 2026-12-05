module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Existence of Solutions to Systems of General Quadratic Functional Equations in
   $\mathbb{C}^n$", arXiv:2404.11102, https://arxiv.org/abs/2404.11102. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Several Complex Variables Growth Order and Exponential Modulus Bounds

This module develops, under standard Lean axioms, the differential, linear-form, and spherical
Nevanlinna growth-order foundations in $\mathbb{C}^n$ (`Fin n → ℂ`) underlying the classification
of finite-order transcendental entire solutions to systems of general quadratic difference,
partial differential, and partial differential-difference equations:

* First-coordinate complex partial derivatives (`firstPartial`) and homogeneous linear forms
  (`linearForm`), together with chain rules, translation compatibility, and compatibility with
  algebraic partial differentiation (`MvPolynomial.pderiv 0`) and multivariate Cauchy--Taylor
  coefficients (`Complex.holomorphicTaylorCoeff`).
* The spherical Nevanlinna proximity function (`scvProximity`) and order of growth (`scvOrder`,
  `HasSCVOrderLE`, `IsFiniteSCVOrder`, `IsTranscendentalEntire`,
  `IsFiniteOrderTranscendentalEntire`) on `Fin n → ℂ`.
* Equivalence between spherical Nevanlinna finite order and global exponential-of-power modulus
  bounds (`hasSCVOrderLE_iff_forall_exp_norm_bound`, `isFiniteSCVOrder_iff_exists_exp_norm_bound`)
  via rotation invariance on the unit sphere in `EuclideanSpace ℂ (Fin n)`, complex-line
  Poisson--Jensen slicing, and polar coordinates, together with directional ray lower bounds
  (`ofReal_le_scvOrder_of_ray_exp_lower_bound`).

## Main declarations

* `Papers.«arxiv-2404.11102».firstPartial`, `Papers.«arxiv-2404.11102».linearForm`
* `Papers.«arxiv-2404.11102».scvProximity`, `Papers.«arxiv-2404.11102».scvOrder`,
  `Papers.«arxiv-2404.11102».HasSCVOrderLE`, `Papers.«arxiv-2404.11102».IsFiniteSCVOrder`,
  `Papers.«arxiv-2404.11102».IsTranscendentalEntire`,
  `Papers.«arxiv-2404.11102».IsFiniteOrderTranscendentalEntire`
* `Papers.«arxiv-2404.11102».scvOrder_le_ofReal_iff`,
  `Papers.«arxiv-2404.11102».isFiniteSCVOrder_iff_exists_hasSCVOrderLE`
* `Papers.«arxiv-2404.11102».hasSCVOrderLE_iff_forall_exp_norm_bound`,
  `Papers.«arxiv-2404.11102».isFiniteSCVOrder_iff_exists_exp_norm_bound`,
  `Papers.«arxiv-2404.11102».ofReal_le_scvOrder_of_ray_exp_lower_bound`

## Source correspondence

In `arXiv:2404.11102`:
* Section 1 and Section 3 differential-difference operators ($\partial f / \partial z_1$,
  $L(z) = \sum_{r=1}^n a_r z_r$): `firstPartial`, `linearForm`.
* Section 2 (lines 448--498, spherical proximity $m(r, f) = T(r, f)$ for entire maps and order of
  growth $\rho(f) = \limsup_{r \to \infty} \frac{\log^+ T(r, f)}{\log r}$): `scvProximity`,
  `scvOrder`, `HasSCVOrderLE`, `IsFiniteSCVOrder`, `IsTranscendentalEntire`,
  `IsFiniteOrderTranscendentalEntire`, `hasSCVOrderLE_iff_forall_exp_norm_bound`,
  `isFiniteSCVOrder_iff_exists_exp_norm_bound`, `ofReal_le_scvOrder_of_ray_exp_lower_bound`.
-/

public section

open Asymptotics Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2404_11102

/-! ### Section 1: First Partial Derivative, Linear Forms, and SCV Nevanlinna Order -/

/-- First-coordinate complex partial derivative $\partial f / \partial z_1$ of a map
`f : (Fin n → ℂ) → ℂ` at `z`, defined as `fderiv ℂ f z (Pi.single ⟨0, h⟩ 1)` when `0 < n` and `0`
when `n = 0`. -/
@[expose] noncomputable def firstPartial {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  if h : 0 < n then fderiv ℂ f z (Pi.single ⟨0, h⟩ 1) else 0

/-- Definitional unfolding of `firstPartial`. -/
theorem firstPartial_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    firstPartial f z = if h : 0 < n then fderiv ℂ f z (Pi.single ⟨0, h⟩ 1) else 0 := rfl

/-- For positive dimension `[NeZero n]`, `firstPartial f z` evaluates `fderiv ℂ f z` on the first
standard basis vector `Pi.single 0 1`. -/
theorem firstPartial_apply {n : ℕ} [NeZero n] (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    firstPartial f z = fderiv ℂ f z (Pi.single 0 1) := by
  have h : 0 < n := NeZero.pos n
  simp only [firstPartial, h, ↓reduceDIte]
  rfl

/-- In dimension `0`, `firstPartial` vanishes identically. -/
@[simp, grind =]
theorem firstPartial_zero_dim (f : (Fin 0 → ℂ) → ℂ) (z : Fin 0 → ℂ) :
    firstPartial f z = 0 := by simp [firstPartial]

/-- The first partial derivative of a constant function is `0`. -/
@[simp]
theorem firstPartial_const {n : ℕ} (w : ℂ) (z : Fin n → ℂ) :
    firstPartial (fun _ : Fin n → ℂ ↦ w) z = 0 := by simp [firstPartial]

/-- Additivity of `firstPartial` for differentiable maps. -/
theorem firstPartial_add {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    firstPartial (fun w ↦ f w + g w) z = firstPartial f z + firstPartial g z := by
  by_cases h : 0 < n
  · simp only [firstPartial, h, ↓reduceDIte]
    change fderiv ℂ (f + g) z (Pi.single ⟨0, h⟩ 1) = _
    rw [fderiv_add hf hg]; rfl
  · simp [firstPartial, h]

/-- Subtraction rule for `firstPartial` on differentiable maps. -/
theorem firstPartial_sub {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    firstPartial (fun w ↦ f w - g w) z = firstPartial f z - firstPartial g z := by
  by_cases h : 0 < n
  · simp only [firstPartial, h, ↓reduceDIte]
    change fderiv ℂ (f - g) z (Pi.single ⟨0, h⟩ 1) = _
    rw [fderiv_sub hf hg]; rfl
  · simp [firstPartial, h]

/-- Constant scalar multiplication rule for `firstPartial`. -/
theorem firstPartial_const_mul {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (c : ℂ)
    (hf : DifferentiableAt ℂ f z) :
    firstPartial (fun w ↦ c * f w) z = c * firstPartial f z := by
  by_cases h : 0 < n
  · simp [firstPartial, h, fderiv_const_mul hf]
  · simp [firstPartial, h]

/-- Translation compatibility of `firstPartial`: differentiating `w ↦ f (w + c)` at `z` evaluates
`firstPartial f` at `z + c`. -/
theorem firstPartial_shift {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (c z : Fin n → ℂ) :
    firstPartial (fun w ↦ f (w + c)) z = firstPartial f (z + c) := by
  by_cases h : 0 < n
  · have hcomp := (hf (z + c)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const c)
    simp only [firstPartial, h, ↓reduceDIte]
    change fderiv ℂ (f ∘ fun w ↦ id w + c) z (Pi.single ⟨0, h⟩ 1) = _
    rw [hcomp.fderiv]; rfl
  · simp [firstPartial, h]

/-- Chain rule for `firstPartial` of `Complex.cos ∘ h`. -/
theorem firstPartial_cos_comp {n : ℕ} {h : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hh : DifferentiableAt ℂ h z) :
    firstPartial (fun w ↦ Complex.cos (h w)) z = -Complex.sin (h z) * firstPartial h z := by
  by_cases hn : 0 < n
  · have hc := (Complex.hasDerivAt_cos (h z)).comp_hasFDerivAt z hh.hasFDerivAt
    simp only [firstPartial, hn, ↓reduceDIte]
    change fderiv ℂ (Complex.cos ∘ h) z (Pi.single ⟨0, hn⟩ 1) = _
    rw [hc.fderiv]; rfl
  · simp [firstPartial, hn]

/-- Chain rule for `firstPartial` of `Complex.sin ∘ h`. -/
theorem firstPartial_sin_comp {n : ℕ} {h : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hh : DifferentiableAt ℂ h z) :
    firstPartial (fun w ↦ Complex.sin (h w)) z = Complex.cos (h z) * firstPartial h z := by
  by_cases hn : 0 < n
  · have hc := (Complex.hasDerivAt_sin (h z)).comp_hasFDerivAt z hh.hasFDerivAt
    simp only [firstPartial, hn, ↓reduceDIte]
    change fderiv ℂ (Complex.sin ∘ h) z (Pi.single ⟨0, hn⟩ 1) = _
    rw [hc.fderiv]; rfl
  · simp [firstPartial, hn]

/-- Chain rule for `firstPartial` of `Complex.exp ∘ h`. -/
theorem firstPartial_exp_comp {n : ℕ} {h : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hh : DifferentiableAt ℂ h z) :
    firstPartial (fun w ↦ Complex.exp (h w)) z = Complex.exp (h z) * firstPartial h z := by
  by_cases hn : 0 < n
  · have hc := (Complex.hasDerivAt_exp (h z)).comp_hasFDerivAt z hh.hasFDerivAt
    simp only [firstPartial, hn, ↓reduceDIte]
    change fderiv ℂ (Complex.exp ∘ h) z (Pi.single ⟨0, hn⟩ 1) = _
    rw [hc.fderiv]; rfl
  · simp [firstPartial, hn]

/-- For any multivariate polynomial `P : MvPolynomial (Fin n) ℂ` with `[NeZero n]`, the analytic
first partial derivative of `eval · P` coincides with evaluation of `MvPolynomial.pderiv 0 P`. -/
@[simp]
theorem firstPartial_mvPolynomial_eval {n : ℕ} [NeZero n] (P : MvPolynomial (Fin n) ℂ)
    (z : Fin n → ℂ) :
    firstPartial (fun w ↦ MvPolynomial.eval w P) z =
      MvPolynomial.eval z (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    rw [firstPartial_add (MvPolynomial.differentiable_eval p z)
      (MvPolynomial.differentiable_eval q z), hp, hq]
  | mul_X p i hp =>
    have hdx : HasFDerivAt (fun w : Fin n → ℂ ↦ w i) (ContinuousLinearMap.proj i) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).hasFDerivAt
    have hmul := (MvPolynomial.differentiable_eval p z).hasFDerivAt.mul hdx
    simp only [map_mul, MvPolynomial.eval_X, firstPartial_apply] at hp ⊢
    change fderiv ℂ ((fun w ↦ MvPolynomial.eval w p) * fun w ↦ w i) z (Pi.single 0 1) = _
    rw [hmul.fderiv, Derivation.leibniz]
    have hlhs : ((MvPolynomial.eval z p •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i +
        z i • fderiv ℂ (fun w ↦ MvPolynomial.eval w p) z) (Pi.single 0 (1 : ℂ))) =
        MvPolynomial.eval z p * (Pi.single 0 (1 : ℂ) : Fin n → ℂ) i +
          z i * fderiv ℂ (fun w ↦ MvPolynomial.eval w p) z (Pi.single 0 (1 : ℂ)) := by
      simp [smul_eq_mul]
    rw [hlhs, hp, MvPolynomial.pderiv_X]
    simp only [map_add, Pi.single_apply]
    split_ifs with hi <;> simp [hi, mul_comm]

private lemma holomorphicTaylorCoeff_single_one {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ)
    (i₀ : Fin n) :
    Complex.holomorphicTaylorCoeff f z (Pi.single i₀ (1 : ℕ)) =
      fderiv ℂ f z (Pi.single i₀ 1) := by
  have haux (α : Fin n → ℕ) (m : ℕ) (hm : ∑ j, α j = m) :
      Complex.holomorphicTaylorCoeff f z α =
        (m.factorial : ℂ)⁻¹ •
          ∑ a ∈ Finset.univ.filter (fun a : Fin m → Fin n ↦
            ∀ j, Fintype.card {k // a k = j} = α j),
            iteratedFDeriv ℂ m f z (fun k ↦ Pi.single (a k) 1) := by
    rw [Complex.holomorphicTaylorCoeff_def]; subst hm; rfl
  rw [haux (Pi.single i₀ (1 : ℕ)) 1 (by simp)]
  have hfilter : Finset.univ.filter (fun a : Fin 1 → Fin n ↦
      ∀ j, Fintype.card {k // a k = j} = (Pi.single i₀ (1 : ℕ) : Fin n → ℕ) j) =
      {fun _ ↦ i₀} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ha ↦ funext fun k ↦ ?_, fun ha j ↦ ?_⟩
    · have hcard : Fintype.card {k' : Fin 1 // a k' = i₀} = 1 := by simpa using ha i₀
      have hpos : 0 < Fintype.card {k' : Fin 1 // a k' = i₀} := by omega
      obtain ⟨⟨k', hk'⟩⟩ := Fintype.card_pos_iff.mp hpos
      rwa [Subsingleton.elim k k']
    · subst ha
      by_cases hj : i₀ = j
      · subst hj; simp
      · simp [hj, Ne.symm hj]
  rw [hfilter, Finset.sum_singleton]
  simp [iteratedFDeriv_one_apply]

/-- For `[NeZero n]`, `firstPartial f z` equals the first-coordinate Cauchy--Taylor coefficient
`Complex.holomorphicTaylorCoeff f z (Pi.single 0 1)`. -/
theorem firstPartial_eq_holomorphicTaylorCoeff {n : ℕ} [NeZero n] (f : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) :
    firstPartial f z = Complex.holomorphicTaylorCoeff f z (Pi.single 0 (1 : ℕ)) := by
  rw [firstPartial_apply, holomorphicTaylorCoeff_single_one]

/-- For an entire map `f : (Fin n → ℂ) → ℂ`, its first partial derivative `firstPartial f` is
also entire. -/
theorem differentiable_firstPartial {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (firstPartial f) := by
  by_cases h : 0 < n
  · have heq : firstPartial f =
        fun z ↦ Complex.holomorphicTaylorCoeff f z (Pi.single ⟨0, h⟩ (1 : ℕ)) := by
      ext z; simp [firstPartial, h, holomorphicTaylorCoeff_single_one]
    rw [heq, ← differentiableOn_univ]
    exact Complex.differentiableOn_holomorphicTaylorCoeff isOpen_univ hf.differentiableOn _
  · have heq : firstPartial f = 0 := by ext z; simp [firstPartial, h]
    rw [heq]; exact differentiable_const 0

/-- Homogeneous complex linear form $L(z) = \sum_{r=0}^{n-1} a_r z_r$ on `Fin n → ℂ`. -/
@[expose] noncomputable def linearForm {n : ℕ} (a : Fin n → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑ r : Fin n, a r * z r

/-- Definitional unfolding of `linearForm`. -/
theorem linearForm_def {n : ℕ} (a : Fin n → ℂ) (z : Fin n → ℂ) :
    linearForm a z = ∑ r : Fin n, a r * z r := rfl

/-- Evaluating `linearForm a` at `0` gives `0`. -/
@[simp, grind =]
theorem linearForm_zero {n : ℕ} (a : Fin n → ℂ) : linearForm a 0 = 0 := by simp [linearForm]

/-- The zero coefficient vector defines the identically zero linear form. -/
@[simp, grind =]
theorem linearForm_zero_left {n : ℕ} (z : Fin n → ℂ) : linearForm 0 z = 0 := by simp [linearForm]

/-- Additivity of `linearForm a` in its vector argument. -/
@[simp, grind =]
theorem linearForm_add {n : ℕ} (a z w : Fin n → ℂ) :
    linearForm a (z + w) = linearForm a z + linearForm a w := by
  simp [linearForm, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `linearForm a` in its vector argument. -/
@[simp, grind =]
theorem linearForm_sub {n : ℕ} (a z w : Fin n → ℂ) :
    linearForm a (z - w) = linearForm a z - linearForm a w := by
  simp [linearForm, mul_sub, Finset.sum_sub_distrib]

/-- Negation linearity of `linearForm a` in its vector argument. -/
@[simp, grind =]
theorem linearForm_neg {n : ℕ} (a z : Fin n → ℂ) :
    linearForm a (-z) = -linearForm a z := by simp [linearForm, Finset.sum_neg_distrib]

/-- Complex scalar homogeneity of `linearForm a`. -/
@[simp, grind =]
theorem linearForm_smul {n : ℕ} (a : Fin n → ℂ) (t : ℂ) (z : Fin n → ℂ) :
    linearForm a (t • z) = t * linearForm a z := by
  simp only [linearForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every `linearForm a` is everywhere complex differentiable. -/
theorem differentiable_linearForm {n : ℕ} (a : Fin n → ℂ) :
    Differentiable ℂ (linearForm a) := by unfold linearForm; fun_prop

/-- For `[NeZero n]`, the first partial derivative of `linearForm a` is `a 0`. -/
@[simp, grind =]
theorem firstPartial_linearForm {n : ℕ} [NeZero n] (a z : Fin n → ℂ) :
    firstPartial (linearForm a) z = a 0 := by
  have heval : linearForm a =
      fun w ↦ MvPolynomial.eval w (∑ r : Fin n, MvPolynomial.C (a r) * MvPolynomial.X r) := by
    ext w; simp [linearForm]
  rw [heval, firstPartial_mvPolynomial_eval]
  simp [Pi.single_apply]

/-- Spherical Nevanlinna proximity function $m(r, f) = T(r, f)$ of an entire function on
`Fin n → ℂ`, defined for `0 < r` as the spherical average of $\log^+ \|f(r u)\|$ on the unit
sphere in `EuclideanSpace ℂ (Fin n)` and as `Real.posLog ‖f 0‖` for `r ≤ 0`. -/
@[expose] noncomputable def scvProximity {n : ℕ} (f : (Fin n → ℂ) → ℂ) (r : ℝ) : ℝ :=
  if 0 < r then
    ⨍ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      Real.posLog ‖f (fun j ↦ (r : ℂ) * u.1.ofLp j)‖
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℂ (Fin n))).toSphere
  else Real.posLog ‖f 0‖

/-- Definitional unfolding of `scvProximity`. -/
theorem scvProximity_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (r : ℝ) :
    scvProximity f r =
      if 0 < r then
        ⨍ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          Real.posLog ‖f (fun j ↦ (r : ℂ) * u.1.ofLp j)‖
          ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℂ (Fin n))).toSphere
      else Real.posLog ‖f 0‖ := rfl

/-- For `r ≤ 0`, `scvProximity f r` equals `Real.posLog ‖f 0‖`. -/
@[simp, grind =]
theorem scvProximity_of_nonpos {n : ℕ} (f : (Fin n → ℂ) → ℂ) {r : ℝ} (hr : r ≤ 0) :
    scvProximity f r = Real.posLog ‖f 0‖ := by simp [scvProximity, not_lt.mpr hr]

/-- For `0 < r`, `scvProximity f r` is the unit-sphere average of `u ↦ log⁺ ‖f(r u)‖`. -/
theorem scvProximity_of_pos {n : ℕ} (f : (Fin n → ℂ) → ℂ) {r : ℝ} (hr : 0 < r) :
    scvProximity f r =
      ⨍ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        Real.posLog ‖f (fun j ↦ (r : ℂ) * u.1.ofLp j)‖
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℂ (Fin n))).toSphere := by
  simp [scvProximity, hr]

/-- `scvProximity f r` is non-negative for all `f` and `r`. -/
theorem scvProximity_nonneg {n : ℕ} (f : (Fin n → ℂ) → ℂ) (r : ℝ) :
    0 ≤ scvProximity f r := by
  rw [scvProximity_def]
  split_ifs
  · rw [average_eq]
    exact smul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ Real.posLog_nonneg)
  · exact Real.posLog_nonneg

/-- Order of growth $\rho(f) = \limsup_{r \to \infty} \frac{\log^+ T(r, f)}{\log r}$ of a map
`f : (Fin n → ℂ) → ℂ` in `ENNReal`. -/
@[expose] noncomputable def scvOrder {n : ℕ} (f : (Fin n → ℂ) → ℂ) : ENNReal :=
  Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (scvProximity f r) / Real.log r))
    Filter.atTop

/-- Definitional unfolding of `scvOrder`. -/
theorem scvOrder_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) :
    scvOrder f =
      Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (scvProximity f r) / Real.log r))
        Filter.atTop := rfl

/-- Upper bound predicate on the SCV Nevanlinna order: for every `σ' > σ`, `scvProximity f` is
`O(r ^ σ')` as `r → ∞`. -/
@[expose] def HasSCVOrderLE {n : ℕ} (f : (Fin n → ℂ) → ℂ) (σ : ℝ) : Prop :=
  ∀ σ' > σ, scvProximity f =O[Filter.atTop] fun r : ℝ ↦ r ^ σ'

/-- Definitional unfolding of `HasSCVOrderLE`. -/
theorem hasSCVOrderLE_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (σ : ℝ) :
    HasSCVOrderLE f σ ↔ ∀ σ' > σ, scvProximity f =O[Filter.atTop] fun r : ℝ ↦ r ^ σ' := Iff.rfl

/-- Simplifier characterization of `HasSCVOrderLE`. -/
@[simp, grind =]
theorem hasSCVOrderLE_iff {n : ℕ} {f : (Fin n → ℂ) → ℂ} {σ : ℝ} :
    HasSCVOrderLE f σ ↔ ∀ σ', σ < σ' → scvProximity f =O[Filter.atTop] fun r : ℝ ↦ r ^ σ' :=
  Iff.rfl

/-- Monotonicity of `HasSCVOrderLE` in the exponent `σ`. -/
theorem HasSCVOrderLE.mono {n : ℕ} {f : (Fin n → ℂ) → ℂ} {σ₁ σ₂ : ℝ}
    (h : HasSCVOrderLE f σ₁) (h₁₂ : σ₁ ≤ σ₂) : HasSCVOrderLE f σ₂ :=
  fun σ' hσ' ↦ h σ' (h₁₂.trans_lt hσ')

/-- Finiteness of the SCV Nevanlinna order: `scvOrder f < ⊤`. -/
@[expose] def IsFiniteSCVOrder {n : ℕ} (f : (Fin n → ℂ) → ℂ) : Prop :=
  scvOrder f < ⊤

/-- Definitional unfolding of `IsFiniteSCVOrder`. -/
theorem isFiniteSCVOrder_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) :
    IsFiniteSCVOrder f ↔ scvOrder f < ⊤ := Iff.rfl

/-- Simplifier characterization of `IsFiniteSCVOrder`. -/
@[simp, grind =]
theorem isFiniteSCVOrder_iff {n : ℕ} {f : (Fin n → ℂ) → ℂ} :
    IsFiniteSCVOrder f ↔ scvOrder f < ⊤ := Iff.rfl

/-- Transcendental entire function on `Fin n → ℂ`: everywhere complex differentiable and not
equal to evaluation of any multivariate polynomial. -/
@[expose] def IsTranscendentalEntire {n : ℕ} (f : (Fin n → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ ¬ ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, f z = MvPolynomial.eval z P

/-- Definitional unfolding of `IsTranscendentalEntire`. -/
theorem isTranscendentalEntire_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) :
    IsTranscendentalEntire f ↔
      Differentiable ℂ f ∧ ¬ ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, f z = MvPolynomial.eval z P :=
  Iff.rfl

/-- Simplifier characterization of `IsTranscendentalEntire`. -/
@[simp, grind =]
theorem isTranscendentalEntire_iff {n : ℕ} {f : (Fin n → ℂ) → ℂ} :
    IsTranscendentalEntire f ↔
      Differentiable ℂ f ∧ ¬ ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, f z = MvPolynomial.eval z P :=
  Iff.rfl

/-- Finite-order transcendental entire function on `Fin n → ℂ`. -/
@[expose] def IsFiniteOrderTranscendentalEntire {n : ℕ} (f : (Fin n → ℂ) → ℂ) : Prop :=
  IsTranscendentalEntire f ∧ IsFiniteSCVOrder f

/-- Definitional unfolding of `IsFiniteOrderTranscendentalEntire`. -/
theorem isFiniteOrderTranscendentalEntire_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) :
    IsFiniteOrderTranscendentalEntire f ↔ IsTranscendentalEntire f ∧ IsFiniteSCVOrder f := Iff.rfl

/-- Simplifier characterization of `IsFiniteOrderTranscendentalEntire`. -/
@[simp, grind =]
theorem isFiniteOrderTranscendentalEntire_iff {n : ℕ} {f : (Fin n → ℂ) → ℂ} :
    IsFiniteOrderTranscendentalEntire f ↔ IsTranscendentalEntire f ∧ IsFiniteSCVOrder f := Iff.rfl

/-- For `0 ≤ σ`, `scvOrder f ≤ ENNReal.ofReal σ` holds if and only if `HasSCVOrderLE f σ`. -/
theorem scvOrder_le_ofReal_iff {n : ℕ} {f : (Fin n → ℂ) → ℂ} {σ : ℝ} (hσ : 0 ≤ σ) :
    scvOrder f ≤ ENNReal.ofReal σ ↔ HasSCVOrderLE f σ := by
  rw [scvOrder_def, hasSCVOrderLE_iff]
  constructor
  · intro hle σ' hσ'
    have hσ'_pos : 0 < σ' := hσ.trans_lt hσ'
    have hlt := hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hσ'_pos).mpr hσ')
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_lt_of_limsup_lt hlt, eventually_gt_atTop (1 : ℝ)] with r hr hr1
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hpl_lt : Real.posLog (scvProximity f r) < σ' * Real.log r :=
      (div_lt_iff₀ (Real.log_pos hr1)).mp ((ENNReal.ofReal_lt_ofReal_iff hσ'_pos).mp hr)
    rw [Real.norm_of_nonneg (scvProximity_nonneg f r),
      Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le σ'), one_mul]
    rcases le_or_gt (scvProximity f r) 1 with hle1 | hgt1
    · exact hle1.trans (Real.one_le_rpow hr1.le hσ'_pos.le)
    · rw [Real.posLog_eq_log (by rw [abs_of_nonneg (scvProximity_nonneg f r)]; exact hgt1.le),
        ← Real.log_rpow hr_pos] at hpl_lt
      exact ((Real.log_lt_log_iff (zero_lt_one.trans hgt1)
        (Real.rpow_pos_of_pos hr_pos σ')).mp hpl_lt).le
  · intro hord
    by_contra hnot
    push Not at hnot
    obtain ⟨q, hq0, hσq, hqlim⟩ := ENNReal.lt_iff_exists_real_btwn.mp hnot
    have hσ_lt_q : σ < q := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hσ).mp hσq
    have hq_pos : 0 < q := hσ.trans_lt hσ_lt_q
    let τ := (σ + q) / 2
    have hστ : σ < τ := by dsimp [τ]; linarith
    have hτq : τ < q := by dsimp [τ]; linarith
    obtain ⟨C, _, hC⟩ := (hord τ hστ).exists_pos
    set C₀ := max C 1
    have hC₀_ge : 1 ≤ C₀ := le_max_right _ _
    have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge
    have htend : Tendsto (fun r : ℝ ↦ Real.log C₀ / Real.log r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hev_le : ∀ᶠ r : ℝ in atTop,
        ENNReal.ofReal (Real.posLog (scvProximity f r) / Real.log r) ≤ ENNReal.ofReal q := by
      filter_upwards [hC.bound, eventually_gt_atTop (1 : ℝ),
        htend.eventually (gt_mem_nhds (sub_pos.mpr hτq))] with r hrC hr1 hlogC
      have hr_pos : 0 < r := zero_lt_one.trans hr1
      have hlog_pos : 0 < Real.log r := Real.log_pos hr1
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt (scvProximity f r) 1 with hle1 | hgt1
      · rw [(Real.posLog_eq_zero_iff _).mpr
          (by rw [abs_of_nonneg (scvProximity_nonneg f r)]; exact hle1), zero_div]
        exact hq0
      · rw [Real.posLog_eq_log (by rw [abs_of_nonneg (scvProximity_nonneg f r)]; exact hgt1.le),
          div_le_iff₀ hlog_pos]
        have hTr_le : scvProximity f r ≤ C₀ * r ^ τ := by
          rw [Real.norm_of_nonneg (scvProximity_nonneg f r),
            Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le τ)] at hrC
          exact hrC.trans (mul_le_mul_of_nonneg_right (le_max_left C 1)
            (Real.rpow_nonneg hr_pos.le τ))
        have hlog_le : Real.log (scvProximity f r) ≤ Real.log C₀ + τ * Real.log r := by
          calc Real.log (scvProximity f r)
              ≤ Real.log (C₀ * r ^ τ) := Real.log_le_log (zero_lt_one.trans hgt1) hTr_le
            _ = Real.log C₀ + τ * Real.log r := by
              rw [Real.log_mul hC₀_pos.ne' (Real.rpow_pos_of_pos hr_pos τ).ne',
                Real.log_rpow hr_pos]
        linarith [(div_lt_iff₀ hlog_pos).mp hlogC]
    have hlim_le : Filter.limsup
        (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (scvProximity f r) / Real.log r)) atTop ≤
        ENNReal.ofReal q :=
      Filter.limsup_le_of_le (⟨(0 : ℝ≥0∞), fun _ _ ↦ bot_le⟩) hev_le
    exact (hqlim.trans_le hlim_le).false

/-- `IsFiniteSCVOrder f` holds if and only if `HasSCVOrderLE f σ` holds for some `0 ≤ σ`. -/
theorem isFiniteSCVOrder_iff_exists_hasSCVOrderLE {n : ℕ} {f : (Fin n → ℂ) → ℂ} :
    IsFiniteSCVOrder f ↔ ∃ σ : ℝ, 0 ≤ σ ∧ HasSCVOrderLE f σ := by
  rw [isFiniteSCVOrder_def]
  refine ⟨fun hlt ↦ ?_, fun ⟨σ, hσ0, hσ⟩ ↦
    ((scvOrder_le_ofReal_iff hσ0).mpr hσ).trans_lt ENNReal.ofReal_lt_top⟩
  lift scvOrder f to ℝ≥0 using hlt.ne with σ₀ hσ₀
  refine ⟨(σ₀ : ℝ), σ₀.coe_nonneg, (scvOrder_le_ofReal_iff σ₀.coe_nonneg).mp ?_⟩
  rw [← hσ₀, ENNReal.ofReal_coe_nnreal]

/-! ### Polar Coordinates, Unit-Sphere Rotation Invariance, and Exponential Norm Bounds -/

section PolarEquivalence

private lemma finrank_real_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

/-- For `[NeZero n]`, `EuclideanSpace ℂ (Fin n)` is nontrivial. -/
theorem nontrivial_euclideanSpace_complex (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℂ (Fin n)) := by
  refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
  rw [finrank_real_euclideanSpace_complex]
  exact Nat.mul_pos (by norm_num) (NeZero.pos n)

private lemma norm_ofLp_le {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) : ‖x.ofLp‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j ↦ PiLp.norm_apply_le x j

private lemma norm_toLp_le_sqrt_mul {n : ℕ} (z : Fin n → ℂ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n))‖ ≤ Real.sqrt n * ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i : Fin n, ‖z i‖ ^ 2
      ≤ ∑ _i : Fin n, ‖z‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
    _ = (n : ℝ) * ‖z‖ ^ 2 := by simp

private lemma continuous_ofLp_euclidean {n : ℕ} :
    Continuous (WithLp.ofLp : EuclideanSpace ℂ (Fin n) → Fin n → ℂ) :=
  PiLp.continuous_ofLp 2 _

private noncomputable def unitComplexRotLIE (n : ℕ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun y := ζ • y
  invFun y := ζ⁻¹ • y
  map_add' x y := smul_add ζ x y
  map_smul' r x := (smul_comm r ζ x).symm
  left_inv x := by
    have hne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
    dsimp; rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  right_inv x := by
    have hne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
    dsimp; rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  norm_map' x := by dsimp; rw [norm_smul, hζ, one_mul]

private noncomputable def lieSphereHomeomorph {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : E ≃ₗᵢ[ℝ] E) :
    Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1 where
  toFun u := ⟨L u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩
  invFun u := ⟨L.symm u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩
  left_inv u := Subtype.ext (L.symm_apply_apply u.1)
  right_inv u := Subtype.ext (L.apply_symm_apply u.1)
  continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma measurePreserving_lieSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (lieSphereHomeomorph L).toMeasurableEquiv
      (volume : Measure E).toSphere (volume : Measure E).toSphere := by
  let φ := (lieSphereHomeomorph L).toMeasurableEquiv
  refine ⟨φ.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply φ.measurable hs,
    Measure.toSphere_apply' volume (φ.measurable hs), Measure.toSphere_apply' volume hs]
  have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' (φ ⁻¹' s)) =
      L.toMeasurableEquiv ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext y
    simp only [mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv]
    constructor
    · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨t, ht, (φ u).1, ⟨φ u, hu, rfl⟩, ?_⟩
      change t • L u.1 = L (t • u.1)
      exact (L.map_smul t u.1).symm
    · rintro ⟨t, ht, _, ⟨v, hv, rfl⟩, hy⟩
      refine ⟨t, ht, (φ.symm v).1, ⟨φ.symm v, ?_, rfl⟩, ?_⟩
      · simpa using hv
      · change t • v.1 = L y at hy
        change t • L.symm v.1 = y
        apply L.injective
        rw [L.map_smul, L.apply_symm_apply, hy]
  rw [hset]
  have hmp : MeasurePreserving L.toMeasurableEquiv (volume : Measure E) (volume : Measure E) :=
    L.measurePreserving
  congr 1
  exact hmp.measure_preimage_equiv (Ioo (0 : ℝ) 1 • (Subtype.val '' s))

private lemma posLog_norm_le_sphere_average_shift {n : ℕ} [NeZero n]
    {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (x : EuclideanSpace ℂ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Real.posLog ‖f x.ofLp‖ ≤
      ⨍ ω : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        Real.posLog ‖f (x + t • ω.1).ofLp‖
        ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere := by
  let E := EuclideanSpace ℂ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let ν : Measure S := (volume : Measure E).toSphere
  have : Nontrivial E := nontrivial_euclideanSpace_complex n
  have hdim : 0 < Module.finrank ℝ E := by
    rw [finrank_real_euclideanSpace_complex]; exact Nat.mul_pos (by norm_num) (NeZero.pos n)
  have hν_pos : 0 < ν.real univ := by
    rw [Measure.toSphere_real_apply_univ]
    exact mul_pos (Nat.cast_pos.mpr hdim)
      (ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one))
        measure_ball_lt_top.ne)
  let u : E → ℝ := fun y ↦ Real.posLog ‖f y.ofLp‖
  have hu_cont : Continuous u :=
    Real.continuous_posLog.comp
      (continuous_norm.comp (hf.continuous.comp continuous_ofLp_euclidean))
  have hslice (ω : S) :
      u x ≤ (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi),
        u (x + t • (circleMap 0 1 θ • ω.1)) := by
    let g : ℂ → ℂ := fun ζ ↦ f (x.ofLp + ζ • ω.1.ofLp)
    have hg : Differentiable ℂ g :=
      hf.comp ((differentiable_id.smul_const ω.1.ofLp).const_add x.ofLp)
    have hpj := ValueDistribution.posLog_norm_le_proximity_of_differentiable hg 0
      (by simpa using ht : ‖(0 : ℂ)‖ < t)
    have hrat : (t + ‖(0 : ℂ)‖) / (t - ‖(0 : ℂ)‖) = 1 := by simp [ht.ne']
    rw [hrat, one_mul, ValueDistribution.proximity_top, circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le] at hpj
    have hg0 : Real.posLog ‖g 0‖ = u x := by simp [g, u]
    rw [← hg0]
    refine hpj.trans_eq <| congr_arg ((2 * Real.pi)⁻¹ * ·) <|
      setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    have hmap : x.ofLp + circleMap 0 t θ • ω.1.ofLp = (x + t • (circleMap 0 1 θ • ω.1)).ofLp := by
      ext j
      change x.ofLp j + circleMap 0 t θ * ω.1.ofLp j =
        x.ofLp j + (t : ℂ) * (circleMap 0 1 θ * ω.1.ofLp j)
      simp [circleMap, mul_assoc]
    simp [g, u, hmap]
  let μI : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let F : S × ℝ → ℝ := fun p ↦ u (x + t • (circleMap 0 1 p.2 • p.1.1))
  have hF_cont : Continuous F := by
    refine hu_cont.comp (continuous_const.add (Continuous.const_smul ?_ t))
    exact ((continuous_circleMap 0 1).comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun p : S × Icc (0 : ℝ) (2 * Real.pi) ↦ F (p.1, p.2.1))
    (hF_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).continuousOn
  have hF_int : Integrable F (ν.prod μI) := by
    refine Integrable.of_bound hF_cont.aestronglyMeasurable B ?_
    have hae : ∀ᵐ p : S × ℝ ∂(ν.prod μI), p.2 ∈ Ioc 0 (2 * Real.pi) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    exact hB (p.1, ⟨p.2, Ioc_subset_Icc_self hp⟩) (mem_univ _)
  have hrot (θ : ℝ) :
      (∫ ω : S, F (ω, θ) ∂ν) = ∫ ω : S, u (x + t • ω.1) ∂ν := by
    let L := unitComplexRotLIE n (circleMap 0 1 θ) (by simp [circleMap])
    have hmp := measurePreserving_lieSphere L
    simpa [F, L, unitComplexRotLIE, lieSphereHomeomorph] using
      hmp.integral_comp' (f := (lieSphereHomeomorph L).toMeasurableEquiv)
        (fun ω : S ↦ u (x + t • ω.1))
  have hswap :
      (∫ ω : S, (∫ θ, F (ω, θ) ∂μI) ∂ν) = (2 * Real.pi) * ∫ ω : S, u (x + t • ω.1) ∂ν := by
    rw [integral_integral_swap hF_int]
    simp_rw [hrot]
    rw [integral_const, smul_eq_mul]
    have hmeas : μI.real univ = 2 * Real.pi := by
      rw [Measure.real, Measure.restrict_apply_univ]
      simp only [Real.volume_Ioc, sub_zero]
      exact ENNReal.toReal_ofReal Real.two_pi_pos.le
    rw [hmeas]
  have hint_slice : Integrable (fun ω : S ↦ (2 * Real.pi)⁻¹ * ∫ θ, F (ω, θ) ∂μI) ν :=
    hF_int.integral_prod_left.const_mul _
  have hle_int :
      (∫ _ω : S, u x ∂ν) ≤ ∫ ω : S, ((2 * Real.pi)⁻¹ * ∫ θ, F (ω, θ) ∂μI) ∂ν :=
    integral_mono (integrable_const _) hint_slice hslice
  rw [integral_const, smul_eq_mul, integral_const_mul, hswap,
    inv_mul_cancel_left₀ Real.two_pi_pos.ne'] at hle_int
  rw [average_eq, smul_eq_mul]
  exact (le_inv_mul_iff₀ hν_pos).mpr (by linarith)

private lemma setIntegral_ball_zero_polar {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg : Continuous g) {R : ℝ} (_hR : 0 < R) :
    (∫ x in ball (0 : EuclideanSpace ℂ (Fin n)) R, g x) =
      ∫ r in Ioo 0 R, r ^ (2 * n - 1) *
        ∫ ω : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, g (r • ω.1)
          ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere := by
  let E := EuclideanSpace ℂ (Fin n)
  let S := Metric.sphere (0 : E) 1
  have : Nontrivial E := nontrivial_euclideanSpace_complex n
  let G : E → ℝ := (ball (0 : E) R).indicator g
  have hG_int : Integrable G (volume : Measure E) := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  let H : S × Ioi (0 : ℝ) → ℝ := fun p ↦ G (p.2.1 • p.1.1)
  have hcomp : G ∘ (Subtype.val : ({0}ᶜ : Set E) → E) = H ∘ homeomorphUnitSphereProd E := by
    ext ⟨x, hx⟩
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (by simpa using hx)
    simp [H, smul_smul, mul_inv_cancel₀ hx_pos.ne']
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hH_int : Integrable H
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    have h1 : Integrable (G ∘ (Subtype.val : ({0}ᶜ : Set E) → E))
        ((volume : Measure E).comap Subtype.val) :=
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).mp
        hG_int.integrableOn
    rwa [hcomp, hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)] at h1
  calc (∫ x in ball (0 : E) R, g x)
      = ∫ x, G x := (integral_indicator measurableSet_ball).symm
    _ = ∫ x : ({0}ᶜ : Set E), G x.1 ∂(volume : Measure E).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl G, restrict_compl_singleton]
    _ = ∫ p, H p
          ∂((volume : Measure E).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
      change (∫ x : ({0}ᶜ : Set E), (G ∘ Subtype.val) x
        ∂(volume : Measure E).comap Subtype.val) = _
      rw [hcomp]
      exact hmp.integral_comp (Homeomorph.measurableEmbedding _) H
    _ = ∫ r : Ioi (0 : ℝ), (∫ ω : S, H (ω, r) ∂(volume : Measure E).toSphere)
          ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) := integral_prod_symm H hH_int
    _ = ∫ r in Ioi (0 : ℝ), r ^ (2 * n - 1) *
          ∫ ω : S, G (r • ω.1) ∂(volume : Measure E).toSphere := by
      rw [finrank_real_euclideanSpace_complex]
      have hdens : Measurable (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ (2 * n - 1))) :=
        (measurable_subtype_coe.pow_const _).ennreal_ofReal
      rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul hdens
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        integral_subtype_comap measurableSet_Ioi
          (fun a : ℝ ↦ (ENNReal.ofReal (a ^ (2 * n - 1))).toReal •
            ∫ ω : S, G (a • ω.1) ∂(volume : Measure E).toSphere)]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg hr.out.le _)]
    _ = ∫ r in Ioo 0 R, r ^ (2 * n - 1) *
          ∫ ω : S, g (r • ω.1) ∂(volume : Measure E).toSphere := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      congr 1; ext r
      by_cases hr0 : 0 < r
      · by_cases hrR : r < R
        · have hmem (ω : S) : r • ω.1 ∈ ball (0 : E) R := by
            rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp ω.2, mul_one,
              Real.norm_of_nonneg hr0.le]; exact hrR
          simp [hr0, hrR, G, hmem]
        · have hnmem (ω : S) : r • ω.1 ∉ ball (0 : E) R := by
            rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp ω.2, mul_one,
              Real.norm_of_nonneg hr0.le]; exact hrR
          rw [indicator_of_mem hr0, indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hrR h.2)]
          have hG0 : (fun ω : S ↦ G (r • ω.1)) = 0 :=
            funext fun ω ↦ indicator_of_notMem (hnmem ω) g
          simp [hG0]
      · simp [hr0]

private lemma integral_Ioo_pow_pos {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) :
    (∫ t in Ioo 0 R, t ^ (k - 1)) = R ^ k / k := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
    integral_pow, Nat.sub_add_cancel hk, zero_pow hk.ne', sub_zero, Nat.cast_pred hk,
    sub_add_cancel]

private lemma posLog_norm_le_two_pow_mul_bound {n : ℕ} [NeZero n]
    {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (x : EuclideanSpace ℂ (Fin n)) (hx : x ≠ 0)
    {B : ℝ} (hB : ∀ t ∈ Ioo 0 (2 * ‖x‖), scvProximity f t ≤ B) :
    Real.posLog ‖f x.ofLp‖ ≤ (2 : ℝ) ^ (2 * n) * B := by
  let E := EuclideanSpace ℂ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let ν : Measure S := (volume : Measure E).toSphere
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have h2n : 0 < 2 * n := Nat.mul_pos (by norm_num) (NeZero.pos n)
  have : Nontrivial E := nontrivial_euclideanSpace_complex n
  have hν_pos : 0 < ν.real univ := by
    rw [Measure.toSphere_real_apply_univ, finrank_real_euclideanSpace_complex]
    exact mul_pos (Nat.cast_pos.mpr h2n)
      (ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one))
        measure_ball_lt_top.ne)
  let u : E → ℝ := fun y ↦ Real.posLog ‖f y.ofLp‖
  have hu_cont : Continuous u :=
    Real.continuous_posLog.comp
      (continuous_norm.comp (hf.continuous.comp continuous_ofLp_euclidean))
  have hlow : ν.real univ * u x * (r ^ (2 * n) / (2 * n : ℕ)) ≤
      ∫ z in ball (0 : E) r, u (x + z) := by
    have hux_cont : Continuous (fun z : E ↦ u (x + z)) :=
      hu_cont.comp (continuous_const.add continuous_id)
    rw [setIntegral_ball_zero_polar hux_cont hr, ← integral_Ioo_pow_pos h2n hr,
      ← integral_const_mul]
    have hcont_sph : Continuous (fun p : ℝ × S ↦ u (x + p.1 • p.2.1)) := by
      refine hu_cont.comp (continuous_const.add ?_)
      exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
    have hint_rhs : IntegrableOn
        (fun t : ℝ ↦ t ^ (2 * n - 1) * ∫ ω : S, u (x + t • ω.1) ∂ν) (Ioo 0 r) := by
      have hc : Continuous (fun t : ℝ ↦ t ^ (2 * n - 1) * ∫ ω in univ, u (x + t • ω.1) ∂ν) :=
        (continuous_pow _).mul
          (continuous_parametric_integral_of_continuous (μ := ν) hcont_sph isCompact_univ)
      simp only [Measure.restrict_univ] at hc
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_lhs : IntegrableOn (fun t : ℝ ↦ ν.real univ * u x * t ^ (2 * n - 1)) (Ioo 0 r) :=
      (((continuous_pow _).const_mul _).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun t ht ↦ ?_
    have havg := posLog_norm_le_sphere_average_shift hf x ht.1
    rw [average_eq, smul_eq_mul] at havg
    have hint_le : ν.real univ * u x ≤ ∫ ω : S, u (x + t • ω.1) ∂ν := by
      have := mul_le_mul_of_nonneg_left havg hν_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hν_pos.ne', one_mul] at this
    calc ν.real univ * u x * t ^ (2 * n - 1)
        = t ^ (2 * n - 1) * (ν.real univ * u x) := mul_comm _ _
      _ ≤ t ^ (2 * n - 1) * ∫ ω : S, u (x + t • ω.1) ∂ν :=
          mul_le_mul_of_nonneg_left hint_le (pow_nonneg ht.1.le _)
  have htrans : (∫ z in ball (0 : E) r, u (x + z)) = ∫ y in ball x r, u y := by
    have hpre : (Homeomorph.addLeft x) ⁻¹' ball x r = ball (0 : E) r := by
      ext z; simp [mem_ball, dist_eq_norm]
    rw [← hpre]
    exact (measurePreserving_add_left volume x).setIntegral_preimage_emb
      (Homeomorph.addLeft x).measurableEmbedding u (ball x r)
  have hsub_ball : ball x r ⊆ ball (0 : E) (2 * r) := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    calc ‖y‖ = ‖(y - x) + x‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ < 2 * r := by dsimp [r] at hy ⊢; linarith
  have hmono_ball : (∫ y in ball x r, u y) ≤ ∫ y in ball (0 : E) (2 * r), u y :=
    setIntegral_mono_set
      ((hu_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * r))).mono_set
        ball_subset_closedBall)
      (ae_of_all _ fun _ ↦ Real.posLog_nonneg) hsub_ball.eventuallySubset
  have hhigh : (∫ y in ball (0 : E) (2 * r), u y) ≤
      ν.real univ * ((2 : ℝ) ^ (2 * n) * B) * (r ^ (2 * n) / (2 * n : ℕ)) := by
    have h2r : 0 < 2 * r := by positivity
    rw [setIntegral_ball_zero_polar hu_cont h2r]
    have hcont_sph : Continuous ((fun t (ω : S) ↦ u (t • ω.1)).uncurry) :=
      hu_cont.comp ((continuous_fst : Continuous fun p : ℝ × S ↦ p.1).smul
        (continuous_subtype_val.comp continuous_snd))
    have hint_lhs : IntegrableOn
        (fun t : ℝ ↦ t ^ (2 * n - 1) * ∫ ω : S, u (t • ω.1) ∂ν) (Ioo 0 (2 * r)) := by
      have hc : Continuous (fun t : ℝ ↦ t ^ (2 * n - 1) * ∫ ω in univ, u (t • ω.1) ∂ν) :=
        (continuous_pow _).mul
          (continuous_parametric_integral_of_continuous (μ := ν) hcont_sph isCompact_univ)
      simp only [Measure.restrict_univ] at hc
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_rhs : IntegrableOn
        (fun t : ℝ ↦ ν.real univ * B * t ^ (2 * n - 1)) (Ioo 0 (2 * r)) :=
      (((continuous_pow _).const_mul _).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    calc (∫ t in Ioo 0 (2 * r), t ^ (2 * n - 1) * ∫ ω : S, u (t • ω.1) ∂ν)
        ≤ ∫ t in Ioo 0 (2 * r), ν.real univ * B * t ^ (2 * n - 1) := by
          refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun t ht ↦ ?_
          have hprox_eq : (∫ ω : S, u (t • ω.1) ∂ν) = ν.real univ * scvProximity f t := by
            rw [scvProximity_of_pos f ht.1, average_eq, smul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ hν_pos.ne', one_mul]
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            have heq_arg : (t • ω.1).ofLp = fun j ↦ (t : ℂ) * ω.1.ofLp j := by
              ext j; exact Complex.real_smul
            simp [u, heq_arg]
          rw [hprox_eq, mul_comm (ν.real univ * B)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hB t ht) hν_pos.le) (pow_nonneg ht.1.le _)
      _ = ν.real univ * B * ((2 * r) ^ (2 * n) / (2 * n : ℕ)) := by
          rw [integral_const_mul, integral_Ioo_pow_pos h2n h2r]
      _ = ν.real univ * ((2 : ℝ) ^ (2 * n) * B) * (r ^ (2 * n) / (2 * n : ℕ)) := by
          rw [mul_pow]; ring
  have hcomb := hlow.trans (htrans.le.trans (hmono_ball.trans hhigh))
  have hfac_pos : 0 < r ^ (2 * n) / (2 * n : ℕ) :=
    div_pos (pow_pos hr _) (Nat.cast_pos.mpr h2n)
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hcomb hfac_pos) hν_pos

/-- For `0 ≤ K`, `0 < τ`, and `τ < σ'`, there exists `D ≥ 0` such that
`K * s ^ τ ≤ D + s ^ σ'` for all `s ≥ 0`. -/
theorem const_mul_rpow_le_const_add_rpow {K τ σ' : ℝ} (hK : 0 ≤ K) (hτ : 0 < τ)
    (hτσ' : τ < σ') :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, 0 ≤ s → K * s ^ τ ≤ D + s ^ σ' := by
  let S₀ : ℝ := max 1 ((max K 1) ^ ((σ' - τ)⁻¹))
  have hS₀_pos : 0 < S₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K * S₀ ^ τ, mul_nonneg hK (Real.rpow_nonneg hS₀_pos.le τ), fun s hs ↦ ?_⟩
  rcases le_or_gt s S₀ with hle | hgt
  · calc K * s ^ τ ≤ K * S₀ ^ τ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hle hτ.le) hK
      _ ≤ K * S₀ ^ τ + s ^ σ' := le_add_of_nonneg_right (Real.rpow_nonneg hs σ')
  · have hs_pos : 0 < s := hS₀_pos.trans hgt
    have hsub_pos : 0 < σ' - τ := sub_pos.mpr hτσ'
    have hK_le : K ≤ s ^ (σ' - τ) := by
      calc K ≤ max K 1 := le_max_left _ _
        _ = ((max K 1) ^ ((σ' - τ)⁻¹)) ^ (σ' - τ) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hsub_pos.ne', Real.rpow_one]
        _ ≤ S₀ ^ (σ' - τ) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hsub_pos.le
        _ ≤ s ^ (σ' - τ) := Real.rpow_le_rpow hS₀_pos.le hgt.le hsub_pos.le
    calc K * s ^ τ ≤ s ^ (σ' - τ) * s ^ τ :=
          mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hs_pos.le τ)
      _ = s ^ σ' := by rw [← Real.rpow_add hs_pos, sub_add_cancel]
      _ ≤ K * S₀ ^ τ + s ^ σ' :=
          le_add_of_nonneg_left (mul_nonneg hK (Real.rpow_nonneg hS₀_pos.le τ))

/-- **Equivalence of `HasSCVOrderLE` and global exponential-of-power bounds**: for `[NeZero n]`,
an entire map `f : (Fin n → ℂ) → ℂ`, and `0 ≤ σ`, `HasSCVOrderLE f σ` holds if and only if for
every `σ' > σ` there exists `C > 0` such that `‖f z‖ ≤ C * Real.exp (‖z‖ ^ σ')` for all `z`. -/
theorem hasSCVOrderLE_iff_forall_exp_norm_bound {n : ℕ} [NeZero n] {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) {σ : ℝ} (hσ : 0 ≤ σ) :
    HasSCVOrderLE f σ ↔
      ∀ σ' > σ, ∃ C > 0, ∀ z : Fin n → ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ σ') := by
  let E := EuclideanSpace ℂ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let ν : Measure S := (volume : Measure E).toSphere
  have h2n : 0 < 2 * n := Nat.mul_pos (by norm_num) (NeZero.pos n)
  have : Nontrivial E := nontrivial_euclideanSpace_complex n
  have hν_pos : 0 < ν.real univ := by
    rw [Measure.toSphere_real_apply_univ, finrank_real_euclideanSpace_complex]
    exact mul_pos (Nat.cast_pos.mpr h2n)
      (ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one))
        measure_ball_lt_top.ne)
  constructor
  · intro hord σ' hσ'
    let τ := (σ + σ') / 2
    have hστ : σ < τ := by dsimp [τ]; linarith
    have hτσ' : τ < σ' := by dsimp [τ]; linarith
    have hτ_pos : 0 < τ := hσ.trans_lt hστ
    obtain ⟨M, hM_pos, hM⟩ := (hord τ hστ).exists_pos
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hM.bound
    let R₀ := max 1 R₁
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Fin n → ℂ) R₀).exists_bound_of_continuousOn
      (Real.continuous_posLog.comp (continuous_norm.comp hf.continuous)).continuousOn
    let K₀ := max M₀ 0
    have hK₀_nonneg : 0 ≤ K₀ := le_max_right _ _
    have hprox_all (t : ℝ) (ht : 0 < t) : scvProximity f t ≤ K₀ + M * t ^ τ := by
      rcases le_or_gt t R₀ with htR₀ | htR₀
      · have hle_K₀ : scvProximity f t ≤ K₀ := by
          rw [scvProximity_of_pos f ht, average_eq, smul_eq_mul]
          have hcont_t : Continuous (fun ω : S ↦
              Real.posLog ‖f (fun j ↦ (t : ℂ) * ω.1.ofLp j)‖) := by
            refine Real.continuous_posLog.comp (continuous_norm.comp (hf.continuous.comp ?_))
            exact continuous_pi fun j ↦ continuous_const.mul
              ((continuous_apply j).comp (continuous_ofLp_euclidean.comp continuous_subtype_val))
          have hint_le : (∫ ω : S, Real.posLog ‖f (fun j ↦ (t : ℂ) * ω.1.ofLp j)‖ ∂ν) ≤
              ∫ _ω : S, K₀ ∂ν := by
            refine integral_mono
              (hcont_t.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun ω ↦ ?_
            have hmem : (fun j ↦ (t : ℂ) * ω.1.ofLp j) ∈ closedBall (0 : Fin n → ℂ) R₀ := by
              rw [mem_closedBall_zero_iff]
              have heq_lp : (fun j ↦ (t : ℂ) * ω.1.ofLp j) = (t • ω.1).ofLp := by
                ext j; exact (Complex.real_smul).symm
              rw [heq_lp]
              exact (norm_ofLp_le _).trans (by
                rw [norm_smul, mem_sphere_zero_iff_norm.mp ω.2, mul_one,
                  Real.norm_of_nonneg ht.le]; exact htR₀)
            exact (le_abs_self _).trans ((hM₀ _ hmem).trans (le_max_left _ _))
          rw [integral_const, smul_eq_mul] at hint_le
          exact (inv_mul_le_iff₀ hν_pos).mpr hint_le
        exact hle_K₀.trans (le_add_of_nonneg_right
          (mul_nonneg hM_pos.le (Real.rpow_nonneg ht.le τ)))
      · have h1 := hR₁ t ((le_max_right 1 R₁).trans htR₀.le)
        rw [Real.norm_of_nonneg (scvProximity_nonneg f t),
          Real.norm_of_nonneg (Real.rpow_nonneg ht.le τ)] at h1
        exact le_add_of_nonneg_of_le hK₀_nonneg h1
    let K₂ := (2 : ℝ) ^ (2 * n) * M * (2 * Real.sqrt n) ^ τ
    obtain ⟨D, _, hD⟩ := const_mul_rpow_le_const_add_rpow (by positivity : 0 ≤ K₂) hτ_pos hτσ'
    let C := max (‖f 0‖ + 1) (Real.exp ((2 : ℝ) ^ (2 * n) * K₀ + D))
    refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun z ↦ ?_⟩
    by_cases hz : z = 0
    · subst hz
      calc ‖f 0‖ ≤ C := (by linarith : ‖f 0‖ ≤ ‖f 0‖ + 1).trans (le_max_left _ _)
        _ ≤ C * Real.exp (‖(0 : Fin n → ℂ)‖ ^ σ') := by
          rw [norm_zero]
          refine le_mul_of_one_le_right (by positivity) ?_
          exact Real.one_le_exp (Real.rpow_nonneg le_rfl σ')
    · let x : E := WithLp.toLp 2 z
      have hx : x ≠ 0 := fun hx0 ↦ hz (by simpa [x] using congr_arg WithLp.ofLp hx0)
      have hrx : ‖x‖ ≤ Real.sqrt n * ‖z‖ := norm_toLp_le_sqrt_mul z
      have hB_in : ∀ t ∈ Ioo 0 (2 * ‖x‖),
          scvProximity f t ≤ K₀ + M * (2 * Real.sqrt n) ^ τ * ‖z‖ ^ τ := fun t ht ↦ by
        have ht_le : t ≤ 2 * Real.sqrt n * ‖z‖ := ht.2.le.trans (by linarith)
        calc scvProximity f t ≤ K₀ + M * t ^ τ := hprox_all t ht.1
          _ ≤ K₀ + M * (2 * Real.sqrt n * ‖z‖) ^ τ :=
              add_le_add_right (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow ht.1.le ht_le hτ_pos.le) hM_pos.le) K₀
          _ = K₀ + M * (2 * Real.sqrt n) ^ τ * ‖z‖ ^ τ := by
              rw [Real.mul_rpow (by positivity) (norm_nonneg z)]; ring
      have hpl := posLog_norm_le_two_pow_mul_bound hf x hx hB_in
      have hpl' : Real.posLog ‖f z‖ ≤ (2 : ℝ) ^ (2 * n) * K₀ + D + ‖z‖ ^ σ' := by
        have hx_z : x.ofLp = z := rfl
        rw [hx_z] at hpl
        have hstep : (2 : ℝ) ^ (2 * n) * (K₀ + M * (2 * Real.sqrt n) ^ τ * ‖z‖ ^ τ) =
            (2 : ℝ) ^ (2 * n) * K₀ + K₂ * ‖z‖ ^ τ := by dsimp [K₂]; ring
        linarith [hD ‖z‖ (norm_nonneg z)]
      have hnorm_exp : ‖f z‖ ≤ Real.exp (Real.posLog ‖f z‖) := by
        rcases le_or_gt ‖f z‖ 1 with h1 | h1
        · exact h1.trans (Real.one_le_exp Real.posLog_nonneg)
        · rw [Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact h1.le),
            Real.exp_log (zero_lt_one.trans h1)]
      calc ‖f z‖ ≤ Real.exp (Real.posLog ‖f z‖) := hnorm_exp
        _ ≤ Real.exp ((2 : ℝ) ^ (2 * n) * K₀ + D + ‖z‖ ^ σ') := Real.exp_le_exp.mpr hpl'
        _ = Real.exp ((2 : ℝ) ^ (2 * n) * K₀ + D) * Real.exp (‖z‖ ^ σ') := Real.exp_add _ _
        _ ≤ C * Real.exp (‖z‖ ^ σ') :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · intro hbound σ' hσ'
    let τ := (σ + σ') / 2
    have hστ : σ < τ := by dsimp [τ]; linarith
    have hτσ' : τ < σ' := by dsimp [τ]; linarith
    have hτ_pos : 0 < τ := hσ.trans_lt hστ
    have hσ'_pos : 0 < σ' := hτ_pos.trans hτσ'
    obtain ⟨C, _, hC⟩ := hbound τ hστ
    let C₀ := max C 1
    have hC₀_ge : 1 ≤ C₀ := le_max_right _ _
    have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge
    refine IsBigO.of_bound (Real.log C₀ + 1) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    rw [Real.norm_of_nonneg (scvProximity_nonneg f r),
      Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le σ'),
      scvProximity_of_pos f hr_pos, average_eq, smul_eq_mul]
    have hcont_r : Continuous (fun ω : S ↦
        Real.posLog ‖f (fun j ↦ (r : ℂ) * ω.1.ofLp j)‖) := by
      refine Real.continuous_posLog.comp (continuous_norm.comp (hf.continuous.comp ?_))
      exact continuous_pi fun j ↦ continuous_const.mul
        ((continuous_apply j).comp (continuous_ofLp_euclidean.comp continuous_subtype_val))
    have hpt (ω : S) : Real.posLog ‖f (fun j ↦ (r : ℂ) * ω.1.ofLp j)‖ ≤
        Real.log C₀ + r ^ τ := by
      let z : Fin n → ℂ := fun j ↦ (r : ℂ) * ω.1.ofLp j
      have hzr : ‖z‖ ≤ r := by
        have heq_lp : z = (r • ω.1).ofLp := by
          ext j; exact (Complex.real_smul).symm
        rw [heq_lp]
        exact (norm_ofLp_le _).trans (by
          rw [norm_smul, mem_sphere_zero_iff_norm.mp ω.2, mul_one,
            Real.norm_of_nonneg hr_pos.le])
      have hfz : ‖f z‖ ≤ C₀ * Real.exp (r ^ τ) := calc
        ‖f z‖ ≤ C * Real.exp (‖z‖ ^ τ) := hC z
        _ ≤ C₀ * Real.exp (r ^ τ) := mul_le_mul (le_max_left C 1)
            (Real.exp_le_exp.mpr (Real.rpow_le_rpow (norm_nonneg z) hzr hτ_pos.le))
            (Real.exp_pos _).le hC₀_pos.le
      rcases le_or_gt ‖f z‖ 1 with hle1 | hgt1
      · rw [(Real.posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hle1)]
        exact add_nonneg (Real.log_nonneg hC₀_ge) (Real.rpow_nonneg hr_pos.le τ)
      · rw [Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hgt1.le)]
        calc Real.log ‖f z‖ ≤ Real.log (C₀ * Real.exp (r ^ τ)) :=
              Real.log_le_log (zero_lt_one.trans hgt1) hfz
          _ = Real.log C₀ + r ^ τ := by
              rw [Real.log_mul hC₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hint_le : (∫ ω : S, Real.posLog ‖f (fun j ↦ (r : ℂ) * ω.1.ofLp j)‖ ∂ν) ≤
        ν.real univ * (Real.log C₀ + r ^ τ) := by
      calc (∫ ω : S, Real.posLog ‖f (fun j ↦ (r : ℂ) * ω.1.ofLp j)‖ ∂ν)
          ≤ ∫ _ω : S, (Real.log C₀ + r ^ τ) ∂ν :=
            integral_mono
              (hcont_r.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) hpt
        _ = ν.real univ * (Real.log C₀ + r ^ τ) := by rw [integral_const, smul_eq_mul]
    calc (ν.real univ)⁻¹ * ∫ ω : S, Real.posLog ‖f (fun j ↦ (r : ℂ) * ω.1.ofLp j)‖ ∂ν
        ≤ Real.log C₀ + r ^ τ := (inv_mul_le_iff₀ hν_pos).mpr hint_le
      _ ≤ Real.log C₀ * r ^ σ' + r ^ σ' := add_le_add
          (le_mul_of_one_le_right (Real.log_nonneg hC₀_ge) (Real.one_le_rpow hr1 hσ'_pos.le))
          (Real.rpow_le_rpow_of_exponent_le hr1 hτσ'.le)
      _ = (Real.log C₀ + 1) * r ^ σ' := by ring

/-- **Equivalence of finite SCV Nevanlinna order and global exponential-of-power norm bounds**:
for `[NeZero n]` and an entire map `f : (Fin n → ℂ) → ℂ`, `IsFiniteSCVOrder f` holds if and only
if there exist `A > 0` and `C > 0` such that `‖f z‖ ≤ C * Real.exp (‖z‖ ^ A)` for all `z`. -/
theorem isFiniteSCVOrder_iff_exists_exp_norm_bound {n : ℕ} [NeZero n] {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) :
    IsFiniteSCVOrder f ↔
      ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧ ∀ z : Fin n → ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ A) := by
  rw [isFiniteSCVOrder_iff_exists_hasSCVOrderLE]
  constructor
  · rintro ⟨σ, hσ0, hσ⟩
    obtain ⟨C, hC, hb⟩ :=
      (hasSCVOrderLE_iff_forall_exp_norm_bound hf hσ0).mp hσ (σ + 1) (by linarith)
    exact ⟨σ + 1, by linarith, C, hC, hb⟩
  · rintro ⟨A, hA, C, hC, hb⟩
    refine ⟨A, hA.le, (hasSCVOrderLE_iff_forall_exp_norm_bound hf hA.le).mpr fun σ' hσ' ↦ ?_⟩
    obtain ⟨D, _, hD⟩ := const_mul_rpow_le_const_add_rpow zero_le_one hA hσ'
    refine ⟨C * Real.exp D, mul_pos hC (Real.exp_pos D), fun z ↦ ?_⟩
    have hle : ‖z‖ ^ A ≤ D + ‖z‖ ^ σ' := by simpa using hD ‖z‖ (norm_nonneg z)
    calc ‖f z‖ ≤ C * Real.exp (‖z‖ ^ A) := hb z
      _ ≤ C * Real.exp (D + ‖z‖ ^ σ') :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hC.le
      _ = (C * Real.exp D) * Real.exp (‖z‖ ^ σ') := by rw [Real.exp_add, mul_assoc]

/-- **Ray lower bound for SCV Nevanlinna order**: for `[NeZero n]`, an entire map
`f : (Fin n → ℂ) → ℂ`, `0 ≤ d`, `v ≠ 0`, and `c₀, c₁ > 0`, if
`c₀ * Real.exp (c₁ * t ^ d) ≤ ‖f ((t : ℂ) • v)‖` for all `t ≥ R₀`, then
`ENNReal.ofReal d ≤ scvOrder f`. -/
theorem ofReal_le_scvOrder_of_ray_exp_lower_bound {n : ℕ} [NeZero n]
    {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) {d : ℝ} (hd : 0 ≤ d)
    {v : Fin n → ℂ} (hv : v ≠ 0) {c₀ c₁ R₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hray : ∀ t : ℝ, R₀ ≤ t → c₀ * Real.exp (c₁ * t ^ d) ≤ ‖f ((t : ℂ) • v)‖) :
    ENNReal.ofReal d ≤ scvOrder f := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp
  · by_contra hnot
    push Not at hnot
    obtain ⟨σ, hσ0, hord_lt, hσd_enn⟩ := ENNReal.lt_iff_exists_real_btwn.mp hnot
    have hσd : σ < d := (ENNReal.ofReal_lt_ofReal_iff hd_pos).mp hσd_enn
    have hord : HasSCVOrderLE f σ := (scvOrder_le_ofReal_iff hσ0).mp hord_lt.le
    let σ' := (σ + d) / 2
    have hσσ' : σ < σ' := by dsimp [σ']; linarith
    have hσ'd : σ' < d := by dsimp [σ']; linarith
    have hσ'_pos : 0 < σ' := hσ0.trans_lt hσσ'
    obtain ⟨C, hC_pos, hC⟩ :=
      (hasSCVOrderLE_iff_forall_exp_norm_bound hf hσ0).mp hord σ' hσσ'
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨D, _, hD⟩ := const_mul_rpow_le_const_add_rpow
      (by positivity : 0 ≤ (2 / c₁) * ‖v‖ ^ σ') hσ'_pos hσ'd
    let M : ℝ := (2 / c₁) * (Real.log C - Real.log c₀ + (c₁ / 2) * D)
    have hev : ∀ᶠ t : ℝ in atTop, max 0 R₀ ≤ t ∧ M < t ^ d :=
      (eventually_ge_atTop (max 0 R₀)).and
        ((tendsto_rpow_atTop hd_pos).eventually (eventually_gt_atTop M))
    obtain ⟨t, ht_ge, ht_gt⟩ := hev.exists
    have ht0 : 0 ≤ t := (le_max_left 0 R₀).trans ht_ge
    have htR₀ : R₀ ≤ t := (le_max_right 0 R₀).trans ht_ge
    have hnorm_tv : ‖(t : ℂ) • v‖ = t * ‖v‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
    have hrpow_tv : ‖(t : ℂ) • v‖ ^ σ' = ‖v‖ ^ σ' * t ^ σ' := by
      rw [hnorm_tv, Real.mul_rpow ht0 hv_pos.le, mul_comm]
    have hcomb : c₀ * Real.exp (c₁ * t ^ d) ≤ C * Real.exp (‖v‖ ^ σ' * t ^ σ') := by
      rw [← hrpow_tv]
      exact (hray t htR₀).trans (hC ((t : ℂ) • v))
    have hlog := Real.log_le_log (mul_pos hc₀ (Real.exp_pos _)) hcomb
    rw [Real.log_mul hc₀.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hv_le : ‖v‖ ^ σ' * t ^ σ' ≤ (c₁ / 2) * D + (c₁ / 2) * t ^ d := by
      have hm := mul_le_mul_of_nonneg_left (hD t ht0) (by positivity : 0 ≤ c₁ / 2)
      have hlhs : (c₁ / 2) * ((2 / c₁) * ‖v‖ ^ σ' * t ^ σ') = ‖v‖ ^ σ' * t ^ σ' := by
        field_simp [hc₁.ne']
      linarith
    have ht_scaled : Real.log C - Real.log c₀ + (c₁ / 2) * D < (c₁ / 2) * t ^ d := by
      have hm := mul_lt_mul_of_pos_left ht_gt (by positivity : 0 < c₁ / 2)
      have hlhs : (c₁ / 2) * M = Real.log C - Real.log c₀ + (c₁ / 2) * D := by
        dsimp [M]; field_simp [hc₁.ne']
      linarith
    linarith

end PolarEquivalence

end Papers.arxiv_2404_11102
