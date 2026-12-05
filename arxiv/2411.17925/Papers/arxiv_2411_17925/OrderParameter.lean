module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiram Gorle, "Stability and
   Synchronization of Kuramoto Oscillators", arXiv:2411.17925, https://arxiv.org/abs/2411.17925.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Kuramoto and Winfree Models, Complex Order Parameter, and Global Flow

This module formalizes the foundational oscillator models, complex order parameter, and global
ordinary differential equation flow from Section 1 and Section 1.1 of Abhiram Gorle,
*Stability and Synchronization of Kuramoto Oscillators* (`arXiv:2411.17925`):

1. **Winfree model and translation non-invariance**: the Winfree coupled oscillator vector field
   `winfreeVectorField` and an explicit witness `not_translationInvariant_winfreeVectorField` on
   `Fin 2` showing that uniform phase translations fail to preserve the Winfree dynamics.
2. **Classical all-to-all Kuramoto vector field**: the coordinate vector field
   `kuramotoVectorField` and its `EuclideanSpace ℝ V` realization `kuramotoField`, together with
   uniform phase-translation invariance (`kuramotoVectorField_add_const`) and frequency-sum
   conservation (`sum_kuramotoVectorField`).
3. **Complex order parameter and centroid characterization**: the complex centroid
   `orderParameterComplex` and scalar magnitude `orderParameter`, nonnegativity and the unit bound
   `orderParameter_le_one`, exact phase-synchronization characterization
   `orderParameter_eq_one_iff`, and vanishing of the order parameter on uniform splay states
   `orderParameter_splay_eq_zero`.
4. **Order-parameter reformulation**: polar representation `exists_orderParameter_polar` and the
   mean-field reformulation `kuramotoVectorField_eq_orderParameter` of the all-to-all Kuramoto
   equations.
5. **Global Lipschitz continuity, smoothness, and ODE flow**: explicit global Lipschitz constant
   `lipschitzWith_kuramotoField`, smoothness `contDiff_kuramotoField`, and the induced global flow
   `kuramotoFlow` constructed via `TauCeti.flowOfLipschitz`, together with orbit differentiation,
   uniqueness, smoothness, and equilibrium characterization.

## Main declarations

* `Papers.«arxiv-2411.17925».winfreeVectorField`,
  `Papers.«arxiv-2411.17925».not_translationInvariant_winfreeVectorField`: Winfree oscillator
  vector field and failure of uniform phase-shift invariance.
* `Papers.«arxiv-2411.17925».kuramotoVectorField`, `Papers.«arxiv-2411.17925».kuramotoField`,
  `Papers.«arxiv-2411.17925».kuramotoVectorField_add_const`,
  `Papers.«arxiv-2411.17925».sum_kuramotoVectorField`: classical all-to-all Kuramoto vector field,
  translation invariance, and total frequency balance.
* `Papers.«arxiv-2411.17925».orderParameterComplex`, `Papers.«arxiv-2411.17925».orderParameter`,
  `Papers.«arxiv-2411.17925».orderParameter_nonneg`,
  `Papers.«arxiv-2411.17925».orderParameter_le_one`,
  `Papers.«arxiv-2411.17925».orderParameter_eq_one_of_phaseSynchronized`,
  `Papers.«arxiv-2411.17925».orderParameter_eq_one_iff`,
  `Papers.«arxiv-2411.17925».orderParameter_splay_eq_zero`: complex and scalar order parameters,
  unit-disk bounds, synchronization characterization, and splay-state cancellation.
* `Papers.«arxiv-2411.17925».exists_orderParameter_polar`,
  `Papers.«arxiv-2411.17925».kuramotoVectorField_eq_orderParameter`,
  `Papers.«arxiv-2411.17925».kuramotoVectorField_eq_orderParameter_arg`: polar decomposition and
  order-parameter form of the Kuramoto vector field.
* `Papers.«arxiv-2411.17925».lipschitzWith_kuramotoField`,
  `Papers.«arxiv-2411.17925».contDiff_kuramotoField`, `Papers.«arxiv-2411.17925».kuramotoFlow`,
  `Papers.«arxiv-2411.17925».hasDerivAt_kuramotoFlow`,
  `Papers.«arxiv-2411.17925».hasDerivAt_kuramotoFlow_coord`,
  `Papers.«arxiv-2411.17925».eq_kuramotoFlow`, `Papers.«arxiv-2411.17925».contDiff_kuramotoFlow`,
  `Papers.«arxiv-2411.17925».forall_kuramotoFlow_eq_self_iff`: global well-posedness and smooth
  flow API on `EuclideanSpace ℝ V`.

## Source correspondence

Formalizes Section 1 (Introduction) and Section 1.1 (Order parameter) of
`main.tex` (`arXiv:2411.17925`).
-/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2411_17925

/-! ### Winfree model and translation non-invariance -/

/-- The Winfree coupled oscillator vector field on a finite index type `V`, with natural frequencies
`ω`, coupling strength `K`, coupling matrix `A`, influence function `X`, sensitivity function `Z`,
and phase configuration `θ`. -/
def winfreeVectorField {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (A : Matrix V V ℝ) (X Z : ℝ → ℝ) (θ : V → ℝ) (i : V) : ℝ :=
  ω i + K * (∑ j : V, A j i * X (θ j)) * Z (θ i)

theorem winfreeVectorField_def {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (A : Matrix V V ℝ) (X Z : ℝ → ℝ) (θ : V → ℝ) :
    winfreeVectorField ω K A X Z θ =
      fun i ↦ ω i + K * (∑ j : V, A j i * X (θ j)) * Z (θ i) :=
  rfl

@[simp, grind =]
theorem winfreeVectorField_apply {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (A : Matrix V V ℝ) (X Z : ℝ → ℝ) (θ : V → ℝ) (i : V) :
    winfreeVectorField ω K A X Z θ i =
      ω i + K * (∑ j : V, A j i * X (θ j)) * Z (θ i) :=
  rfl

/-- For any natural frequency vector `ω : Fin 2 → ℝ`, uniform phase translations fail to preserve
the Winfree vector field with `X = Real.cos`, `Z = Real.sin`, `A = 1`, and `K = 1`. -/
theorem exists_not_translationInvariant_winfreeVectorField (ω : Fin 2 → ℝ) :
    ∃ (θ : Fin 2 → ℝ) (c : ℝ),
      winfreeVectorField ω 1 1 Real.cos Real.sin (fun i ↦ θ i + c) ≠
        winfreeVectorField ω 1 1 Real.cos Real.sin θ := by
  refine ⟨fun _ ↦ 0, Real.pi / 4, fun h ↦ ?_⟩
  have h0 := congr_fun h 0
  simp only [winfreeVectorField_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.one_apply_ne, zero_mul, add_zero,
    one_mul, zero_add, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sin_zero,
    mul_zero] at h0
  norm_num at h0

/-- Explicit witness on `Fin 2` showing that the Winfree vector field with `X = Real.cos`,
`Z = Real.sin`, `A = 1`, and `K = 1` is not invariant under uniform phase translations. -/
theorem not_translationInvariant_winfreeVectorField :
    ∃ (ω θ : Fin 2 → ℝ) (c : ℝ),
      winfreeVectorField ω 1 1 Real.cos Real.sin (fun i ↦ θ i + c) ≠
        winfreeVectorField ω 1 1 Real.cos Real.sin θ :=
  ⟨0, exists_not_translationInvariant_winfreeVectorField 0⟩

/-! ### Classical all-to-all Kuramoto vector field -/

/-- The classical all-to-all Kuramoto vector field on a finite oscillator population `V` with
natural frequencies `ω : V → ℝ` and coupling strength `K : ℝ`. -/
noncomputable def kuramotoVectorField {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : V → ℝ) (i : V) : ℝ :=
  ω i + (K / Fintype.card V) * ∑ j : V, Real.sin (θ j - θ i)

theorem kuramotoVectorField_def {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : V → ℝ) :
    kuramotoVectorField ω K θ =
      fun i ↦ ω i + (K / Fintype.card V) * ∑ j : V, Real.sin (θ j - θ i) :=
  rfl

@[simp, grind =]
theorem kuramotoVectorField_apply {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : V → ℝ) (i : V) :
    kuramotoVectorField ω K θ i =
      ω i + (K / Fintype.card V) * ∑ j : V, Real.sin (θ j - θ i) :=
  rfl

/-- The all-to-all Kuramoto vector field bundled as a self-map on `EuclideanSpace ℝ V`. -/
noncomputable def kuramotoField {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ) :
    EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
  fun θ ↦ WithLp.toLp 2 (kuramotoVectorField ω K θ)

theorem kuramotoField_def {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : EuclideanSpace ℝ V) :
    kuramotoField ω K θ = WithLp.toLp 2 (kuramotoVectorField ω K θ) :=
  rfl

@[simp, grind =]
theorem kuramotoField_apply {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : EuclideanSpace ℝ V) (i : V) :
    kuramotoField ω K θ i =
      ω i + (K / Fintype.card V) * ∑ j : V, Real.sin (θ j - θ i) :=
  rfl

/-- Uniform translation of all oscillator phases by a constant `c` leaves the Kuramoto vector
field invariant. -/
theorem kuramotoVectorField_add_const {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : V → ℝ) (c : ℝ) :
    kuramotoVectorField ω K (fun j ↦ θ j + c) = kuramotoVectorField ω K θ := by
  ext i
  simp only [kuramotoVectorField_apply, add_sub_add_right_eq_sub]

/-- Summing the all-to-all Kuramoto vector field over all oscillators eliminates the pairwise
coupling terms and recovers the sum of the natural frequencies `∑ i, ω i`. -/
theorem sum_kuramotoVectorField {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : V → ℝ) :
    ∑ i : V, kuramotoVectorField ω K θ i = ∑ i : V, ω i := by
  simp only [kuramotoVectorField_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsin : (∑ i : V, ∑ j : V, Real.sin (θ j - θ i)) = 0 := by
    have hneg : (∑ i : V, ∑ j : V, Real.sin (θ j - θ i)) =
        -(∑ i : V, ∑ j : V, Real.sin (θ j - θ i)) := by
      calc
        (∑ i : V, ∑ j : V, Real.sin (θ j - θ i))
            = ∑ j : V, ∑ i : V, Real.sin (θ j - θ i) := Finset.sum_comm
        _ = ∑ j : V, ∑ i : V, -Real.sin (θ i - θ j) := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Real.sin_neg, neg_sub]
        _ = -∑ j : V, ∑ i : V, Real.sin (θ i - θ j) := by
              simp only [Finset.sum_neg_distrib]
    linarith
  rw [hsin, mul_zero, add_zero]

/-! ### Complex order parameter and centroid characterization -/

/-- The complex Kuramoto order parameter `(1 / |V|) ∑ j, exp (i θ_j)`, representing the
centroid of the phase oscillators on the complex unit circle. -/
noncomputable def orderParameterComplex {V : Type*} [Fintype V] (θ : V → ℝ) : ℂ :=
  ((Fintype.card V : ℂ)⁻¹) * ∑ j : V, Complex.exp ((θ j : ℂ) * Complex.I)

theorem orderParameterComplex_def {V : Type*} [Fintype V] (θ : V → ℝ) :
    orderParameterComplex θ =
      ((Fintype.card V : ℂ)⁻¹) * ∑ j : V, Complex.exp ((θ j : ℂ) * Complex.I) :=
  rfl

/-- The scalar Kuramoto order parameter `r = ‖orderParameterComplex θ‖`, measuring phase
coherence in `[0, 1]`. -/
noncomputable def orderParameter {V : Type*} [Fintype V] (θ : V → ℝ) : ℝ :=
  ‖orderParameterComplex θ‖

theorem orderParameter_def {V : Type*} [Fintype V] (θ : V → ℝ) :
    orderParameter θ = ‖orderParameterComplex θ‖ :=
  rfl

/-- The scalar Kuramoto order parameter is always nonnegative. -/
theorem orderParameter_nonneg {V : Type*} [Fintype V] (θ : V → ℝ) :
    0 ≤ orderParameter θ :=
  norm_nonneg _

/-- On `Fin n`, `orderParameterComplex` coincides with `Dynamics.kuramotoMeanField n`. -/
theorem orderParameterComplex_fin_eq_kuramotoMeanField (n : ℕ) (θ : Fin n → ℝ) :
    orderParameterComplex θ = Dynamics.kuramotoMeanField n θ := by
  rw [orderParameterComplex_def, Dynamics.kuramotoMeanField_def, Fintype.card_fin,
    Complex.ofReal_natCast]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- On `Fin n`, `orderParameter` coincides with `Dynamics.kuramotoOrderParam n`. -/
theorem orderParameter_fin_eq_kuramotoOrderParam (n : ℕ) (θ : Fin n → ℝ) :
    orderParameter θ = Dynamics.kuramotoOrderParam n θ := by
  rw [orderParameter_def, Dynamics.kuramotoOrderParam_def,
    orderParameterComplex_fin_eq_kuramotoMeanField]

/-- Shifting all oscillator phases by a constant `c` rotates `orderParameterComplex θ` by
`exp (i c)`. -/
theorem orderParameterComplex_add_const {V : Type*} [Fintype V] (θ : V → ℝ) (c : ℝ) :
    orderParameterComplex (fun j ↦ θ j + c) =
      Complex.exp ((c : ℂ) * Complex.I) * orderParameterComplex θ := by
  rw [orderParameterComplex_def, orderParameterComplex_def]
  have hterm :
      (∑ j : V, Complex.exp (((θ j + c : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((c : ℂ) * Complex.I) *
          ∑ j : V, Complex.exp ((θ j : ℂ) * Complex.I) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]
  rw [hterm, mul_left_comm]

/-- The scalar Kuramoto order parameter is invariant under uniform phase translations. -/
@[simp]
theorem orderParameter_add_const {V : Type*} [Fintype V] (θ : V → ℝ) (c : ℝ) :
    orderParameter (fun j ↦ θ j + c) = orderParameter θ := by
  rw [orderParameter_def, orderParameterComplex_add_const, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, ← orderParameter_def]

/-- The scalar Kuramoto order parameter is bounded above by `1` for every finite oscillator
population `V` (including the empty population, where the totalized inverse yields `0`). -/
theorem orderParameter_le_one {V : Type*} [Fintype V] (θ : V → ℝ) :
    orderParameter θ ≤ 1 := by
  by_cases hV : Fintype.card V = 0
  · rw [orderParameter_def, orderParameterComplex_def, hV, Nat.cast_zero, inv_zero,
      zero_mul, norm_zero]
    exact zero_le_one
  · have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    rw [orderParameter_def, orderParameterComplex_def, norm_mul, norm_inv,
      Complex.norm_natCast]
    calc
      (Fintype.card V : ℝ)⁻¹ * ‖∑ j : V, Complex.exp ((θ j : ℂ) * Complex.I)‖
          ≤ (Fintype.card V : ℝ)⁻¹ * ∑ j : V, ‖Complex.exp ((θ j : ℂ) * Complex.I)‖ := by
            gcongr
            exact norm_sum_le _ _
      _ = (Fintype.card V : ℝ)⁻¹ * ∑ _j : V, (1 : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact Complex.norm_exp_ofReal_mul_I (θ j)
      _ = 1 := by
            simp [hpos.ne']

/-- For a nonempty oscillator population, the order parameter equals `1` if and only if all
oscillator unit-circle phasors `exp (i θ_j)` coincide with a common phasor `exp (i ψ)`. -/
theorem orderParameter_eq_one_iff {V : Type*} [Fintype V] [Nonempty V] (θ : V → ℝ) :
    orderParameter θ = 1 ↔
      ∃ ψ : ℝ, ∀ j : V,
        Complex.exp ((θ j : ℂ) * Complex.I) = Complex.exp ((ψ : ℂ) * Complex.I) := by
  have hN : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun h ↦ ?_, ?_⟩
  · set z := orderParameterComplex θ
    set ψ := Complex.arg z
    refine ⟨ψ, fun j ↦ ?_⟩
    have hz : z = Complex.exp ((ψ : ℂ) * Complex.I) := by
      have hpolar := Complex.norm_mul_exp_arg_mul_I z
      have hnorm : (‖z‖ : ℂ) = 1 := by
        have hr : ‖z‖ = 1 := h
        exact_mod_cast hr
      simpa [z, ψ, hnorm] using hpolar.symm
    have hsum_eq :
        (∑ k : V, Complex.exp (((θ k - ψ : ℝ) : ℂ) * Complex.I)) =
          (Fintype.card V : ℂ) := by
      have hmul :
          orderParameterComplex θ * Complex.exp (-(ψ : ℂ) * Complex.I) = 1 := by
        change z * Complex.exp (-(ψ : ℂ) * Complex.I) = 1
        rw [hz, ← Complex.exp_add]
        simp
      rw [orderParameterComplex_def] at hmul
      calc
        (∑ k : V, Complex.exp (((θ k - ψ : ℝ) : ℂ) * Complex.I))
            = ∑ k : V,
                Complex.exp ((θ k : ℂ) * Complex.I) *
                  Complex.exp (-(ψ : ℂ) * Complex.I) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Complex.ofReal_sub, sub_mul, neg_mul, ← Complex.exp_add, sub_eq_add_neg]
        _ = (Fintype.card V : ℂ) *
              (((Fintype.card V : ℂ)⁻¹ *
                  ∑ k : V, Complex.exp ((θ k : ℂ) * Complex.I)) *
                Complex.exp (-(ψ : ℂ) * Complex.I)) := by
              rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc (Fintype.card V : ℂ),
                mul_inv_cancel₀ hN, one_mul]
        _ = (Fintype.card V : ℂ) := by
              rw [hmul, mul_one]
    have hre_sum : ∑ k : V, (1 - Real.cos (θ k - ψ)) = 0 := by
      have hre := congrArg Complex.re hsum_eq
      simp only [Complex.re_sum, Complex.natCast_re] at hre
      have hcos : ∀ k : V,
          (Complex.exp (((θ k - ψ : ℝ) : ℂ) * Complex.I)).re = Real.cos (θ k - ψ) := by
        intro k
        rw [Complex.exp_ofReal_mul_I]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero]
        ring
      simp_rw [hcos] at hre
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, sub_eq_zero]
      exact hre.symm
    have hcos_j : Real.cos (θ j - ψ) = 1 := by
      have hnonneg : ∀ k ∈ (Finset.univ : Finset V), 0 ≤ 1 - Real.cos (θ k - ψ) :=
        fun k _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre_sum j
        (Finset.mem_univ j)
      linarith
    have hsin_j : Real.sin (θ j - ψ) = 0 := by
      have hsq := Real.sin_sq_add_cos_sq (θ j - ψ)
      rw [hcos_j, one_pow, add_eq_right, sq_eq_zero_iff] at hsq
      exact hsq
    have hexp_diff : Complex.exp (((θ j - ψ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_ofReal_mul_I, hcos_j, hsin_j]
      simp
    calc
      Complex.exp ((θ j : ℂ) * Complex.I)
          = Complex.exp (((θ j - ψ : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((ψ : ℂ) * Complex.I) := by
            rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel]
      _ = Complex.exp ((ψ : ℂ) * Complex.I) := by
            rw [hexp_diff, one_mul]
  · rintro ⟨ψ, hψ⟩
    rw [orderParameter_def, orderParameterComplex_def]
    have hsum : (∑ j : V, Complex.exp ((θ j : ℂ) * Complex.I)) =
        (Fintype.card V : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hψ j, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
    exact Complex.norm_exp_ofReal_mul_I ψ

/-- A perfectly phase-synchronized configuration on a nonempty population `V` achieves maximal
order parameter `orderParameter θ = 1`. -/
theorem orderParameter_eq_one_of_phaseSynchronized {V : Type*} [Fintype V] [Nonempty V]
    {θ : V → ℝ} (hθ : ∀ i j : V, θ i = θ j) :
    orderParameter θ = 1 := by
  rw [orderParameter_eq_one_iff]
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact ⟨θ i₀, fun j ↦ by rw [hθ j i₀]⟩

/-- Any configuration whose phases agree modulo `2π` on a nonempty population `V` achieves
maximal order parameter `orderParameter θ = 1`. -/
theorem orderParameter_eq_one_of_mod_two_pi {V : Type*} [Fintype V] [Nonempty V]
    {θ : V → ℝ} (hθ : ∃ c : ℝ, ∀ j : V, ∃ k : ℤ, θ j = c + 2 * Real.pi * k) :
    orderParameter θ = 1 := by
  rw [orderParameter_eq_one_iff]
  obtain ⟨c, hc⟩ := hθ
  refine ⟨c, fun j ↦ ?_⟩
  obtain ⟨k, hk⟩ := hc j
  rw [hk, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_intCast, add_mul, Complex.exp_add]
  have hper : Complex.exp (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) = 1 := by
    have harg : 2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [hper, mul_one]

/-- For `N ≥ 2` and any base phase `θ₀ : ℝ`, the uniform splay configuration
`j ↦ θ₀ + 2π j / N` has zero Kuramoto order parameter. -/
theorem orderParameter_splay_eq_zero {N : ℕ} (hN : 2 ≤ N) (θ₀ : ℝ) :
    orderParameter (fun j : Fin N ↦ θ₀ + 2 * Real.pi * (j : ℝ) / N) = 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp ((2 * (Real.pi : ℂ) / (N : ℂ)) * Complex.I)
  have hζ_pow : ζ ^ N = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * ((2 * (Real.pi : ℂ) / (N : ℂ)) * Complex.I) =
        2 * (Real.pi : ℂ) * Complex.I := by
      field_simp [hN0]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have harg : (2 * (Real.pi : ℂ) / (N : ℂ)) * Complex.I =
        (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    have hkarg : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, hkarg] at hk
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, add_zero] at him
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hinv : (1 : ℝ) / N = (k : ℝ) := by
      rw [div_eq_mul_inv, mul_comm (k : ℝ) (2 * Real.pi)] at him
      simpa [one_div] using mul_left_cancel₀ h2pi him
    have hkN : (k : ℤ) * (N : ℤ) = 1 := by
      have hreal : ((k : ℤ) * (N : ℤ) : ℝ) = 1 := by
        push_cast
        rw [← hinv]
        have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hNr]
      exact_mod_cast hreal
    have hle : (N : ℤ) ≤ 1 := by
      have hkpos : 0 < k := by nlinarith
      nlinarith
    omega
  have hgeom : (∑ j : Fin N, ζ ^ (j : ℕ)) = 0 := by
    have hmul : (∑ j ∈ Finset.range N, ζ ^ j) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζ_pow, sub_self]
    have hrange : (∑ j ∈ Finset.range N, ζ ^ j) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
    simpa [Fin.sum_univ_eq_sum_range] using hrange
  have hcomplex :
      orderParameterComplex (fun j : Fin N ↦ θ₀ + 2 * Real.pi * (j : ℝ) / N) = 0 := by
    rw [orderParameterComplex_def]
    have hsum :
        (∑ j : Fin N,
            Complex.exp (((θ₀ + 2 * Real.pi * (j : ℝ) / N : ℝ) : ℂ) * Complex.I)) =
          Complex.exp ((θ₀ : ℂ) * Complex.I) * ∑ j : Fin N, ζ ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hsum, hgeom, mul_zero, mul_zero]
  rw [orderParameter_def, hcomplex, norm_zero]

/-! ### Order-parameter reformulation of the Kuramoto ODE -/

/-- Polar representation of the complex Kuramoto order parameter:
`orderParameterComplex θ = r * exp (i ψ)` with `r = orderParameter θ` and
`ψ = Complex.arg (orderParameterComplex θ)`. -/
theorem exists_orderParameter_polar {V : Type*} [Fintype V] (θ : V → ℝ) :
    ∃ ψ : ℝ,
      orderParameterComplex θ =
        (orderParameter θ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) :=
  ⟨Complex.arg (orderParameterComplex θ),
    (Complex.norm_mul_exp_arg_mul_I (orderParameterComplex θ)).symm⟩

/-- Order-parameter reformulation of the all-to-all Kuramoto vector field: whenever
`orderParameterComplex θ = r * exp (i ψ)`, the `i`-th component of the Kuramoto vector field
equals `ω i + K * r * sin (ψ - θ i)`. -/
theorem kuramotoVectorField_eq_orderParameter {V : Type*} [Fintype V]
    (ω : V → ℝ) (K : ℝ) {θ : V → ℝ} {r ψ : ℝ}
    (h : orderParameterComplex θ = (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))
    (i : V) :
    kuramotoVectorField ω K θ i = ω i + K * r * Real.sin (ψ - θ i) := by
  have hN0 : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have hNC : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have hsum_complex :
      (∑ j : V, Complex.exp (((θ j - θ i : ℝ) : ℂ) * Complex.I)) =
        (Fintype.card V : ℂ) * (r : ℂ) * Complex.exp (((ψ - θ i : ℝ) : ℂ) * Complex.I) := by
    have hmul := congrArg (fun z : ℂ ↦
      (Fintype.card V : ℂ) * (z * Complex.exp (-(θ i : ℂ) * Complex.I))) h
    rw [orderParameterComplex_def] at hmul
    calc
      (∑ j : V, Complex.exp (((θ j - θ i : ℝ) : ℂ) * Complex.I))
          = ∑ j : V,
              Complex.exp ((θ j : ℂ) * Complex.I) * Complex.exp (-(θ i : ℂ) * Complex.I) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Complex.ofReal_sub, sub_mul, neg_mul, ← Complex.exp_add, sub_eq_add_neg]
      _ = (Fintype.card V : ℂ) *
            (((Fintype.card V : ℂ)⁻¹ *
                ∑ j : V, Complex.exp ((θ j : ℂ) * Complex.I)) *
              Complex.exp (-(θ i : ℂ) * Complex.I)) := by
            rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc (Fintype.card V : ℂ),
              mul_inv_cancel₀ hNC, one_mul]
      _ = (Fintype.card V : ℂ) *
            (((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) *
              Complex.exp (-(θ i : ℂ) * Complex.I)) := hmul
      _ = (Fintype.card V : ℂ) * (r : ℂ) *
            Complex.exp (((ψ - θ i : ℝ) : ℂ) * Complex.I) := by
            rw [mul_assoc ((r : ℂ)), ← Complex.exp_add, Complex.ofReal_sub, sub_mul, neg_mul,
              sub_eq_add_neg, mul_assoc]
  have him := congrArg Complex.im hsum_complex
  simp only [Complex.im_sum] at him
  have him_lhs :
      (∑ j : V, (Complex.exp (((θ j - θ i : ℝ) : ℂ) * Complex.I)).im) =
        ∑ j : V, Real.sin (θ j - θ i) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  have him_rhs :
      ((Fintype.card V : ℂ) * (r : ℂ) *
          Complex.exp (((ψ - θ i : ℝ) : ℂ) * Complex.I)).im =
        (Fintype.card V : ℝ) * r * Real.sin (ψ - θ i) := by
    have hcast : (Fintype.card V : ℂ) * (r : ℂ) = (((Fintype.card V : ℝ) * r : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, Complex.add_im, mul_one,
      zero_add, zero_mul]
  have hsin_sum :
      (∑ j : V, Real.sin (θ j - θ i)) =
        (Fintype.card V : ℝ) * r * Real.sin (ψ - θ i) := by
    rw [← him_lhs, ← him_rhs, him]
  rw [kuramotoVectorField_apply, hsin_sum]
  field_simp [hN0]

/-- Order-parameter reformulation of the all-to-all Kuramoto vector field using the principal
argument `ψ = Complex.arg (orderParameterComplex θ)`. -/
theorem kuramotoVectorField_eq_orderParameter_arg {V : Type*} [Fintype V]
    (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) (i : V) :
    kuramotoVectorField ω K θ i =
      ω i + K * orderParameter θ *
        Real.sin (Complex.arg (orderParameterComplex θ) - θ i) :=
  kuramotoVectorField_eq_orderParameter ω K
    (Complex.norm_mul_exp_arg_mul_I (orderParameterComplex θ)).symm i

/-! ### Global Lipschitz continuity, smoothness, and ODE flow -/

/-- The all-to-all Kuramoto vector field on `EuclideanSpace ℝ V` is globally Lipschitz with
Lipschitz constant `2 * ‖K‖₊`. -/
theorem lipschitzWith_kuramotoField {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ) :
    LipschitzWith (2 * ‖K‖₊) (kuramotoField ω K) := by
  refine LipschitzWith.of_dist_le_mul fun θ φ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    have hzero : kuramotoField ω K θ - kuramotoField ω K φ = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity
  · have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have hN0 : (Fintype.card V : ℝ) ≠ 0 := hNpos.ne'
    let a : EuclideanSpace ℝ V :=
      WithLp.toLp 2 fun _ : V ↦ (|K| / Fintype.card V) * ∑ j : V, |θ j - φ j|
    let b : EuclideanSpace ℝ V :=
      WithLp.toLp 2 fun i : V ↦ |K| * |θ i - φ i|
    have hcoord : ∀ i : V,
        |(kuramotoField ω K θ - kuramotoField ω K φ) i| ≤ |(a + b) i| := by
      intro i
      have ha_nn : 0 ≤ (|K| / Fintype.card V) * ∑ j : V, |θ j - φ j| := by positivity
      have hb_nn : 0 ≤ |K| * |θ i - φ i| := by positivity
      have hab_eq : |(a + b) i| =
          (|K| / Fintype.card V) * ∑ j : V, |θ j - φ j| + |K| * |θ i - φ i| :=
        abs_of_nonneg (add_nonneg ha_nn hb_nn)
      rw [hab_eq, PiLp.sub_apply, kuramotoField_apply, kuramotoField_apply]
      have hsub :
          ω i + (K / Fintype.card V) * ∑ j : V, Real.sin (θ j - θ i) -
              (ω i + (K / Fintype.card V) * ∑ j : V, Real.sin (φ j - φ i)) =
            (K / Fintype.card V) *
              ∑ j : V, (Real.sin (θ j - θ i) - Real.sin (φ j - φ i)) := by
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hsub, abs_mul, abs_div, Nat.abs_cast]
      calc
        (|K| / Fintype.card V) *
            |∑ j : V, (Real.sin (θ j - θ i) - Real.sin (φ j - φ i))|
            ≤ (|K| / Fintype.card V) *
                ∑ j : V, |Real.sin (θ j - θ i) - Real.sin (φ j - φ i)| := by
              gcongr
              exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (|K| / Fintype.card V) *
              ∑ j : V, |θ j - φ j| + |K| * |θ i - φ i| := by
              have hterm :
                  (∑ j : V, |Real.sin (θ j - θ i) - Real.sin (φ j - φ i)|) ≤
                    (∑ j : V, |θ j - φ j|) + Fintype.card V * |θ i - φ i| := by
                calc
                  (∑ j : V, |Real.sin (θ j - θ i) - Real.sin (φ j - φ i)|)
                      ≤ ∑ j : V, |(θ j - θ i) - (φ j - φ i)| := by
                        refine Finset.sum_le_sum fun j _ ↦ ?_
                        exact Real.abs_sin_sub_sin_le _ _
                  _ ≤ ∑ j : V, (|θ j - φ j| + |θ i - φ i|) := by
                        refine Finset.sum_le_sum fun j _ ↦ ?_
                        have hrearr : (θ j - θ i) - (φ j - φ i) =
                            (θ j - φ j) - (θ i - φ i) := by ring
                        rw [hrearr]
                        exact abs_sub _ _
                  _ = (∑ j : V, |θ j - φ j|) + Fintype.card V * |θ i - φ i| := by
                        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                          nsmul_eq_mul]
              calc
                (|K| / Fintype.card V) *
                    ∑ j : V, |Real.sin (θ j - θ i) - Real.sin (φ j - φ i)|
                    ≤ (|K| / Fintype.card V) *
                        ((∑ j : V, |θ j - φ j|) + Fintype.card V * |θ i - φ i|) := by
                      gcongr
                _ = (|K| / Fintype.card V) * ∑ j : V, |θ j - φ j| + |K| * |θ i - φ i| := by
                      field_simp [hN0]
    have hnorm_ab : ‖kuramotoField ω K θ - kuramotoField ω K φ‖ ≤ ‖a + b‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_le_sum fun i _ ↦ sq_le_sq.2 (hcoord i)
    have ha_norm : ‖a‖ ≤ |K| * ‖θ - φ‖ := by
      have hsq : ‖a‖ ^ 2 ≤ (|K| * ‖θ - φ‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hcs : (∑ j : V, (1 : ℝ) * |θ j - φ j|) ^ 2 ≤
            (∑ _j : V, (1 : ℝ) ^ 2) * ∑ j : V, |θ j - φ j| ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun j ↦ |θ j - φ j|)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, sq_abs] at hcs
        have hdiff_sq : (∑ j : V, (θ j - φ j) ^ 2) = ‖θ - φ‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          rfl
        rw [hdiff_sq] at hcs
        have ha_sum :
            (∑ _i : V, ((|K| / Fintype.card V) * ∑ j : V, |θ j - φ j|) ^ 2) =
              (K ^ 2 / Fintype.card V) * (∑ j : V, |θ j - φ j|) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hN0]
          rw [sq_abs]
          ring
        calc
          (∑ _i : V, ((|K| / Fintype.card V) * ∑ j : V, |θ j - φ j|) ^ 2)
              = (K ^ 2 / Fintype.card V) * (∑ j : V, |θ j - φ j|) ^ 2 := ha_sum
          _ ≤ (K ^ 2 / Fintype.card V) * ((Fintype.card V : ℝ) * ‖θ - φ‖ ^ 2) := by
                gcongr
          _ = (|K| * ‖θ - φ‖) ^ 2 := by
                field_simp [hN0]
                rw [sq_abs]
                ring
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hb_norm : ‖b‖ ≤ |K| * ‖θ - φ‖ := by
      have hsq : ‖b‖ ^ 2 ≤ (|K| * ‖θ - φ‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hb_sum :
            (∑ i : V, (|K| * |θ i - φ i|) ^ 2) = K ^ 2 * ‖θ - φ‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_pow, sq_abs, sq_abs]
          rfl
        rw [hb_sum, mul_pow, sq_abs]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hcoe : ((2 * ‖K‖₊ : ℝ≥0) : ℝ) = 2 * |K| := by
      simp [coe_nnNorm]
    rw [hcoe]
    calc
      ‖kuramotoField ω K θ - kuramotoField ω K φ‖
          ≤ ‖a + b‖ := hnorm_ab
      _ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ ≤ |K| * ‖θ - φ‖ + |K| * ‖θ - φ‖ := add_le_add ha_norm hb_norm
      _ = 2 * |K| * ‖θ - φ‖ := by ring

/-- The all-to-all Kuramoto vector field `kuramotoField ω K` is `C^⊤` (analytic and smooth) on
`EuclideanSpace ℝ V`. -/
theorem contDiff_kuramotoField {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ) :
    ContDiff ℝ ⊤ (kuramotoField ω K) := by
  have hpi : ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ V ↦ kuramotoVectorField ω K θ) := by
    rw [contDiff_pi]
    intro i
    have hsum : ContDiff ℝ ⊤
        (fun θ : EuclideanSpace ℝ V ↦ ∑ j : V, Real.sin (θ j - θ i)) := by
      refine ContDiff.sum fun j _ ↦ ?_
      have hcoord_j : ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ V ↦ θ j) :=
        (EuclideanSpace.proj j : EuclideanSpace ℝ V →L[ℝ] ℝ).contDiff
      have hcoord_i : ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ V ↦ θ i) :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ V →L[ℝ] ℝ).contDiff
      exact Real.contDiff_sin.comp (hcoord_j.sub hcoord_i)
    simpa [kuramotoVectorField_def] using
      contDiff_const.add (contDiff_const.mul hsum)
  exact ((EuclideanSpace.equiv V ℝ).symm : (V → ℝ) →L[ℝ] EuclideanSpace ℝ V).contDiff.comp hpi

/-- The global flow `ℝ → EuclideanSpace ℝ V → EuclideanSpace ℝ V` generated by the all-to-all
Kuramoto vector field via `TauCeti.flowOfLipschitz`. -/
noncomputable def kuramotoFlow {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ) :
    Flow ℝ (EuclideanSpace ℝ V) :=
  TauCeti.flowOfLipschitz (kuramotoField ω K) (lipschitzWith_kuramotoField ω K)

theorem kuramotoFlow_def {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ) :
    kuramotoFlow ω K =
      TauCeti.flowOfLipschitz (kuramotoField ω K) (lipschitzWith_kuramotoField ω K) :=
  rfl

theorem kuramotoFlow_eq_flowOfLipschitz {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (t : ℝ) (θ : EuclideanSpace ℝ V) :
    kuramotoFlow ω K t θ =
      TauCeti.flowOfLipschitz (kuramotoField ω K) (lipschitzWith_kuramotoField ω K) t θ :=
  rfl

@[simp]
theorem kuramotoFlow_apply {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (t : ℝ) (θ : EuclideanSpace ℝ V) :
    kuramotoFlow ω K t θ =
      ODE.globalSolution (kuramotoField ω K) (lipschitzWith_kuramotoField ω K) θ t :=
  TauCeti.flowOfLipschitz_apply (lipschitzWith_kuramotoField ω K) t θ

/-- Every orbit `s ↦ kuramotoFlow ω K s θ` differentiates to `kuramotoField ω K` at all times
`t : ℝ`. -/
theorem hasDerivAt_kuramotoFlow {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : EuclideanSpace ℝ V) (t : ℝ) :
    HasDerivAt (fun s ↦ kuramotoFlow ω K s θ)
      (kuramotoField ω K (kuramotoFlow ω K t θ)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_kuramotoField ω K) θ t

/-- In each coordinate `i : V`, the orbit `s ↦ kuramotoFlow ω K s θ i` satisfies the scalar
Kuramoto differential equation at all times `t : ℝ`. -/
theorem hasDerivAt_kuramotoFlow_coord {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : EuclideanSpace ℝ V) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ kuramotoFlow ω K s θ i)
      (kuramotoVectorField ω K (kuramotoFlow ω K t θ) i) t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_kuramotoFlow ω K θ t)

/-- Every global differentiable solution `γ : ℝ → EuclideanSpace ℝ V` of the Kuramoto ODE
coincides with the Kuramoto flow through `γ 0` at all times `t : ℝ`. -/
theorem eq_kuramotoFlow {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    {γ : ℝ → EuclideanSpace ℝ V}
    (hγ : ∀ t, HasDerivAt γ (kuramotoField ω K (γ t)) t) (t : ℝ) :
    γ t = kuramotoFlow ω K t (γ 0) :=
  TauCeti.eq_flowOfLipschitz (lipschitzWith_kuramotoField ω K) hγ t

/-- Coordinatewise uniqueness: every curve `γ : ℝ → EuclideanSpace ℝ V` whose coordinates satisfy
the scalar Kuramoto ODE for all `t : ℝ` coincides with `kuramotoFlow ω K t (γ 0)`. -/
theorem eq_kuramotoFlow_of_coord {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    {γ : ℝ → EuclideanSpace ℝ V}
    (hγ : ∀ t i, HasDerivAt (fun s ↦ γ s i) (kuramotoVectorField ω K (γ t) i) t) (t : ℝ) :
    γ t = kuramotoFlow ω K t (γ 0) := by
  refine eq_kuramotoFlow ω K (fun s ↦ ?_) t
  have hpi : HasDerivAt (fun r ↦ (γ r : V → ℝ)) (kuramotoVectorField ω K (γ s)) s :=
    hasDerivAt_pi.2 (hγ s)
  exact ((EuclideanSpace.equiv V ℝ).symm :
    (V → ℝ) →L[ℝ] EuclideanSpace ℝ V).hasFDerivAt.comp_hasDerivAt s hpi

/-- The Kuramoto flow is `C^∞` jointly in time and initial phase configuration. -/
theorem contDiff_kuramotoFlow {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (kuramotoFlow ω K)) := by
  have hvs : ContDiff ℝ ((⊤ : ℕ∞) + 1) (kuramotoField ω K) :=
    (contDiff_kuramotoField ω K).of_le le_top
  have hglob := ODE.contDiff_globalSolution (n := (⊤ : ℕ∞)) (kuramotoField ω K)
    (lipschitzWith_kuramotoField ω K) hvs
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  rw [htop] at hglob
  convert hglob.comp (contDiff_snd.prodMk contDiff_fst) using 1
  funext p
  rw [Function.comp_apply, Function.uncurry_apply_pair, kuramotoFlow_apply]

/-- At each fixed time `t : ℝ`, the time-`t` map `kuramotoFlow ω K t` is `C^∞`. -/
theorem contDiff_kuramotoFlow_apply {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (kuramotoFlow ω K t) :=
  (contDiff_kuramotoFlow ω K).comp (contDiff_const.prodMk contDiff_id)

/-- The rest points of `kuramotoFlow ω K` are precisely the zeros of `kuramotoField ω K`. -/
theorem forall_kuramotoFlow_eq_self_iff {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : EuclideanSpace ℝ V) :
    (∀ t, kuramotoFlow ω K t θ = θ) ↔ kuramotoField ω K θ = 0 :=
  TauCeti.forall_flowOfLipschitz_eq_self_iff (lipschitzWith_kuramotoField ω K) θ

/-- Coordinatewise rest-point characterization: `θ` is fixed by `kuramotoFlow ω K` for all
time if and only if `kuramotoVectorField ω K θ i = 0` for every oscillator `i : V`. -/
theorem forall_kuramotoFlow_eq_self_iff_coord {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : EuclideanSpace ℝ V) :
    (∀ t, kuramotoFlow ω K t θ = θ) ↔ ∀ i : V, kuramotoVectorField ω K θ i = 0 := by
  rw [forall_kuramotoFlow_eq_self_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi := congr_arg (fun x : EuclideanSpace ℝ V ↦ x i) h
    simpa [kuramotoField_apply] using hi
  · ext i
    simpa [kuramotoField_apply] using h i

end Papers.arxiv_2411_17925
