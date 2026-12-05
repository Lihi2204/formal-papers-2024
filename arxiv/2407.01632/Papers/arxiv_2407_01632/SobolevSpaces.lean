module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. P. Burskii, "On differential operators
   and linear differential equations on torus", arXiv:2407.01632,
   https://arxiv.org/abs/2407.01632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TorusSobolev.Basic
public import PaperLib.Analysis.TorusSobolev.Operators
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Periodic Sobolev Spaces and Homogeneous Differential Operators on the 2-Torus

This module formalizes under standard Lean axioms formal trigonometric series, real-order
periodic Sobolev Hilbert spaces $H^s(\mathbb{T}^2)$ ($s \in \mathbb{R}$), their canonical
isometric identification with `UnitAddTorus.TorusSobolev 2 (2 * Real.pi) m` for $m \in \mathbb{N}$,
and continuous homogeneous differential operators $\hat{P} : H^m \to H^{m - p}$ on the $2$-torus
$\mathbb{T}^2 = \mathbb{R}^2 / (2\pi\mathbb{Z})^2$.

## Main declarations

* `Papers.«arxiv-2407.01632».FormalSeries`, `Papers.«arxiv-2407.01632».seriesPair`,
  `Papers.«arxiv-2407.01632».seriesConv`, `Papers.«arxiv-2407.01632».freqSq`,
  `Papers.«arxiv-2407.01632».oneAddFreqSq`, `Papers.«arxiv-2407.01632».partialDeriv1`,
  `Papers.«arxiv-2407.01632».partialDeriv2`, `Papers.«arxiv-2407.01632».polyOp`: formal Fourier
  series, frequency weights, spectral derivatives, and polynomial differential operators.
* `Papers.«arxiv-2407.01632».MemRealSobolev`, `Papers.«arxiv-2407.01632».RealSobolev`,
  `Papers.«arxiv-2407.01632».RealSobolev.toLower`,
  `Papers.«arxiv-2407.01632».RealSobolev.coeffCLM`,
  `Papers.«arxiv-2407.01632».RealSobolev.monomial`,
  `Papers.«arxiv-2407.01632».RealSobolev.tendsto_freqTrunc`,
  `Papers.«arxiv-2407.01632».RealSobolev.tendsto_sphereBall_sum`: real-order periodic Sobolev
  Hilbert spaces $H^s(\mathbb{T}^2)$ with $s \in \mathbb{R}$, continuous inclusions, Hilbert
  duality pairing between $H^s$ and $H^{-s}$, and spherical Fourier convergence.
* `Papers.«arxiv-2407.01632».toTorusSobolev`: continuous linear equivalence between
  `RealSobolev (m : ℝ)` and `UnitAddTorus.TorusSobolev 2 (2 * Real.pi) m` for `m : ℕ`.
* `Papers.«arxiv-2407.01632».polyOpCLM`: continuous linear map
  `RealSobolev m →L[ℂ] RealSobolev (m - p)` for a homogeneous polynomial `P` of degree `p`.

## Source correspondence

* `main.tex` (Section 2.1, lines 115–153 and 242–251):
  * Real-order Sobolev spaces $H^s$: `MemRealSobolev`, `RealSobolev`, `toTorusSobolev`
  * Homogeneous operators $\hat{P} : H^m \to H^{m - p}$: `polyOp`, `polyOpCLM`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2407_01632

scoped instance instFactTwoPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Formal Trigonometric Series, Frequencies, and Differential Operators -/

section FormalSeries

/-- Formal two-dimensional trigonometric series indexed by Fourier modes `Fin 2 → ℤ`, equipped
with the product topology of `ℂ^{\mathbb{Z}^2}`. -/
abbrev FormalSeries : Type := (Fin 2 → ℤ) → ℂ

/-- Sesquilinear Fourier pairing `∑' k, u k * star (v k)` between formal trigonometric series. -/
def seriesPair (u v : FormalSeries) : ℂ :=
  ∑' k : Fin 2 → ℤ, u k * star (v k)

/-- Definitional unfolding of `seriesPair`. -/
theorem seriesPair_def (u v : FormalSeries) :
    seriesPair u v = ∑' k : Fin 2 → ℤ, u k * star (v k) := by rfl

/-- Finite partial sum of the sesquilinear Fourier pairing over `S : Finset (Fin 2 → ℤ)`. -/
def seriesPairTrunc (S : Finset (Fin 2 → ℤ)) (u v : FormalSeries) : ℂ :=
  ∑ k ∈ S, u k * star (v k)

/-- Definitional unfolding of `seriesPairTrunc`. -/
theorem seriesPairTrunc_def (S : Finset (Fin 2 → ℤ)) (u v : FormalSeries) :
    seriesPairTrunc S u v = ∑ k ∈ S, u k * star (v k) := by rfl

/-- Left additivity of `seriesPairTrunc`. -/
theorem seriesPairTrunc_add_left (S : Finset (Fin 2 → ℤ)) (u₁ u₂ v : FormalSeries) :
    seriesPairTrunc S (u₁ + u₂) v = seriesPairTrunc S u₁ v + seriesPairTrunc S u₂ v := by
  simp only [seriesPairTrunc_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Left homogeneity of `seriesPairTrunc`. -/
theorem seriesPairTrunc_smul_left (S : Finset (Fin 2 → ℤ)) (c : ℂ) (u v : FormalSeries) :
    seriesPairTrunc S (c • u) v = c * seriesPairTrunc S u v := by
  simp only [seriesPairTrunc_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Pointwise Fourier coefficient multiplication `(u * v) k = u k * v k`. -/
def seriesConv (u v : FormalSeries) : FormalSeries :=
  fun k ↦ u k * v k

/-- Definitional unfolding of `seriesConv`. -/
theorem seriesConv_def (u v : FormalSeries) :
    seriesConv u v = fun k ↦ u k * v k := by rfl

/-- Pointwise evaluation of `seriesConv`. -/
@[simp]
theorem seriesConv_apply (u v : FormalSeries) (k : Fin 2 → ℤ) :
    seriesConv u v k = u k * v k := by rfl

/-- Commutativity of `seriesConv`. -/
theorem seriesConv_comm (u v : FormalSeries) : seriesConv u v = seriesConv v u :=
  funext fun k ↦ mul_comm (u k) (v k)

/-- Associativity of `seriesConv`. -/
theorem seriesConv_assoc (u v w : FormalSeries) :
    seriesConv (seriesConv u v) w = seriesConv u (seriesConv v w) :=
  funext fun k ↦ mul_assoc (u k) (v k) (w k)

/-- Left distributivity of `seriesConv` over addition. -/
theorem add_seriesConv (u v w : FormalSeries) :
    seriesConv (u + v) w = seriesConv u w + seriesConv v w :=
  funext fun k ↦ add_mul (u k) (v k) (w k)

/-- Right distributivity of `seriesConv` over addition. -/
theorem seriesConv_add (u v w : FormalSeries) :
    seriesConv u (v + w) = seriesConv u v + seriesConv u w :=
  funext fun k ↦ mul_add (u k) (v k) (w k)

/-- Scalar compatibility of `seriesConv`. -/
theorem smul_seriesConv (c : ℂ) (u v : FormalSeries) :
    seriesConv (c • u) v = c • seriesConv u v :=
  funext fun k ↦ mul_assoc c (u k) (v k)

/-- Squared Euclidean frequency weight `k₀² + k₁²` on `Fin 2 → ℤ`. -/
def freqSq (k : Fin 2 → ℤ) : ℝ :=
  (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2

/-- Definitional unfolding of `freqSq`. -/
theorem freqSq_def (k : Fin 2 → ℤ) : freqSq k = (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by rfl

/-- `freqSq k` is nonnegative. -/
theorem freqSq_nonneg (k : Fin 2 → ℤ) : 0 ≤ freqSq k := by
  rw [freqSq_def]; positivity

/-- `freqSq 0 = 0`. -/
@[simp]
theorem freqSq_zero : freqSq 0 = 0 := by simp [freqSq_def]

/-- `freqSq (-k) = freqSq k`. -/
@[simp]
theorem freqSq_neg (k : Fin 2 → ℤ) : freqSq (-k) = freqSq k := by
  simp only [freqSq_def, Pi.neg_apply, Int.cast_neg, neg_sq]

/-- For `k ≠ 0`, `1 ≤ freqSq k`. -/
theorem one_le_freqSq_of_ne_zero {k : Fin 2 → ℤ} (hk : k ≠ 0) : 1 ≤ freqSq k := by
  have hne : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hk
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rw [freqSq_def]
  rcases hne with h0 | h1
  · have hge : (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 := by
      have hab : (1 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      rw [← sq_abs]
      nlinarith
    linarith [sq_nonneg (k 1 : ℝ)]
  · have hge : (1 : ℝ) ≤ (k 1 : ℝ) ^ 2 := by
      have hab : (1 : ℝ) ≤ |(k 1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
      rw [← sq_abs]
      nlinarith
    linarith [sq_nonneg (k 0 : ℝ)]

/-- For `k ≠ 0`, `0 < freqSq k`. -/
theorem freqSq_pos_of_ne_zero {k : Fin 2 → ℤ} (hk : k ≠ 0) : 0 < freqSq k :=
  lt_of_lt_of_le zero_lt_one (one_le_freqSq_of_ne_zero hk)

/-- The `UnitAddTorus.periodicFreqSq (2 * Real.pi)` weight equals `freqSq`. -/
theorem periodicFreqSq_two_pi_eq_freqSq (k : Fin 2 → ℤ) :
    UnitAddTorus.periodicFreqSq (2 * Real.pi) k = freqSq k := by
  rw [UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_two, freqSq_def]
  field_simp [Real.pi_ne_zero]

/-- Shifted Sobolev weight `1 + k₀² + k₁²`. -/
def oneAddFreqSq (k : Fin 2 → ℤ) : ℝ :=
  1 + freqSq k

/-- Definitional unfolding of `oneAddFreqSq`. -/
theorem oneAddFreqSq_def (k : Fin 2 → ℤ) : oneAddFreqSq k = 1 + freqSq k := by rfl

/-- `1 ≤ oneAddFreqSq k`. -/
theorem one_le_oneAddFreqSq (k : Fin 2 → ℤ) : 1 ≤ oneAddFreqSq k := by
  rw [oneAddFreqSq_def]; linarith [freqSq_nonneg k]

/-- `0 < oneAddFreqSq k`. -/
theorem oneAddFreqSq_pos (k : Fin 2 → ℤ) : 0 < oneAddFreqSq k :=
  lt_of_lt_of_le zero_lt_one (one_le_oneAddFreqSq k)

/-- `oneAddFreqSq k ≠ 0`. -/
theorem oneAddFreqSq_ne_zero (k : Fin 2 → ℤ) : oneAddFreqSq k ≠ 0 :=
  (oneAddFreqSq_pos k).ne'

/-- `oneAddFreqSq 0 = 1`. -/
@[simp]
theorem oneAddFreqSq_zero : oneAddFreqSq 0 = 1 := by
  simp [oneAddFreqSq_def]

/-- `oneAddFreqSq (-k) = oneAddFreqSq k`. -/
@[simp]
theorem oneAddFreqSq_neg (k : Fin 2 → ℤ) : oneAddFreqSq (-k) = oneAddFreqSq k := by
  simp [oneAddFreqSq_def]

/-- `0 < (oneAddFreqSq k) ^ s` for every `s : ℝ`. -/
theorem oneAddFreqSq_rpow_pos (s : ℝ) (k : Fin 2 → ℤ) : 0 < oneAddFreqSq k ^ s :=
  Real.rpow_pos_of_pos (oneAddFreqSq_pos k) s

/-- `1 ≤ (oneAddFreqSq k) ^ s` whenever `0 ≤ s`. -/
theorem one_le_oneAddFreqSq_rpow {s : ℝ} (hs : 0 ≤ s) (k : Fin 2 → ℤ) :
    1 ≤ oneAddFreqSq k ^ s :=
  Real.one_le_rpow (one_le_oneAddFreqSq k) hs

/-- First coordinate spectral partial derivative `(∂₁ u)_k = i k₀ u_k` on formal series. -/
def partialDeriv1 (u : FormalSeries) : FormalSeries :=
  fun k ↦ Complex.I * (k 0 : ℂ) * u k

/-- Second coordinate spectral partial derivative `(∂₂ u)_k = i k₁ u_k` on formal series. -/
def partialDeriv2 (u : FormalSeries) : FormalSeries :=
  fun k ↦ Complex.I * (k 1 : ℂ) * u k

/-- Definitional unfolding of `partialDeriv1`. -/
theorem partialDeriv1_def (u : FormalSeries) :
    partialDeriv1 u = fun k ↦ Complex.I * (k 0 : ℂ) * u k := by rfl

/-- Definitional unfolding of `partialDeriv2`. -/
theorem partialDeriv2_def (u : FormalSeries) :
    partialDeriv2 u = fun k ↦ Complex.I * (k 1 : ℂ) * u k := by rfl

/-- Pointwise evaluation of `partialDeriv1`. -/
@[simp]
theorem partialDeriv1_apply (u : FormalSeries) (k : Fin 2 → ℤ) :
    partialDeriv1 u k = Complex.I * (k 0 : ℂ) * u k := by rfl

/-- Pointwise evaluation of `partialDeriv2`. -/
@[simp]
theorem partialDeriv2_apply (u : FormalSeries) (k : Fin 2 → ℤ) :
    partialDeriv2 u k = Complex.I * (k 1 : ℂ) * u k := by rfl

/-- Additivity of `partialDeriv1`. -/
theorem partialDeriv1_add (u v : FormalSeries) :
    partialDeriv1 (u + v) = partialDeriv1 u + partialDeriv1 v :=
  funext fun k ↦ by simp [mul_add]

/-- Homogeneity of `partialDeriv1`. -/
theorem partialDeriv1_smul (c : ℂ) (u : FormalSeries) :
    partialDeriv1 (c • u) = c • partialDeriv1 u :=
  funext fun k ↦ by simp only [partialDeriv1_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Additivity of `partialDeriv2`. -/
theorem partialDeriv2_add (u v : FormalSeries) :
    partialDeriv2 (u + v) = partialDeriv2 u + partialDeriv2 v :=
  funext fun k ↦ by simp [mul_add]

/-- Homogeneity of `partialDeriv2`. -/
theorem partialDeriv2_smul (c : ℂ) (u : FormalSeries) :
    partialDeriv2 (c • u) = c • partialDeriv2 u :=
  funext fun k ↦ by simp only [partialDeriv2_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Constant-coefficient differential operator `P(-i ∂₁, -i ∂₂)` acting on formal Fourier series
by multiplication by `P(k₀, k₁)`. -/
def polyOp (P : MvPolynomial (Fin 2) ℂ) (u : FormalSeries) : FormalSeries :=
  fun k ↦ MvPolynomial.eval (fun i ↦ (k i : ℂ)) P * u k

/-- Definitional unfolding of `polyOp`. -/
theorem polyOp_def (P : MvPolynomial (Fin 2) ℂ) (u : FormalSeries) :
    polyOp P u = fun k ↦ MvPolynomial.eval (fun i ↦ (k i : ℂ)) P * u k := by rfl

/-- Pointwise evaluation of `polyOp`. -/
@[simp]
theorem polyOp_apply (P : MvPolynomial (Fin 2) ℂ) (u : FormalSeries) (k : Fin 2 → ℤ) :
    polyOp P u k = MvPolynomial.eval (fun i ↦ (k i : ℂ)) P * u k := by rfl

/-- Additivity of `polyOp` in the formal series argument. -/
theorem polyOp_add (P : MvPolynomial (Fin 2) ℂ) (u v : FormalSeries) :
    polyOp P (u + v) = polyOp P u + polyOp P v :=
  funext fun k ↦ by simp [mul_add]

/-- Homogeneity of `polyOp` in the formal series argument. -/
theorem polyOp_smul (P : MvPolynomial (Fin 2) ℂ) (c : ℂ) (u : FormalSeries) :
    polyOp P (c • u) = c • polyOp P u :=
  funext fun k ↦ by simp only [polyOp_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Multiplicativity of `polyOp` with respect to polynomial multiplication. -/
theorem polyOp_mul (P Q : MvPolynomial (Fin 2) ℂ) (u : FormalSeries) :
    polyOp (P * Q) u = polyOp P (polyOp Q u) :=
  funext fun k ↦ by simp only [polyOp_apply, map_mul, mul_assoc]

/-- Action of a constant polynomial under `polyOp`. -/
theorem polyOp_C (c : ℂ) (u : FormalSeries) : polyOp (MvPolynomial.C c) u = c • u :=
  funext fun k ↦ by simp

/-- Action of `X 0` equals `-i ∂₁`. -/
theorem polyOp_X_zero (u : FormalSeries) :
    polyOp (MvPolynomial.X 0) u = (-Complex.I) • partialDeriv1 u :=
  funext fun k ↦ by
    simp only [polyOp_apply, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, partialDeriv1_apply]
    have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    calc (k 0 : ℂ) * u k = ((-Complex.I) * Complex.I) * (k 0 : ℂ) * u k := by rw [hI, one_mul]
      _ = (-Complex.I) * (Complex.I * (k 0 : ℂ) * u k) := by ring

/-- Action of `X 1` equals `-i ∂₂`. -/
theorem polyOp_X_one (u : FormalSeries) :
    polyOp (MvPolynomial.X 1) u = (-Complex.I) • partialDeriv2 u :=
  funext fun k ↦ by
    simp only [polyOp_apply, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, partialDeriv2_apply]
    have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    calc (k 1 : ℂ) * u k = ((-Complex.I) * Complex.I) * (k 1 : ℂ) * u k := by rw [hI, one_mul]
      _ = (-Complex.I) * (Complex.I * (k 1 : ℂ) * u k) := by ring

end FormalSeries

/-! ### 2. Real-Order Periodic Sobolev Spaces `RealSobolev s` -/

section RealSobolevSpace

/-- Membership predicate for the real-order periodic Sobolev space $H^s(\mathbb{T}^2)$:
summability of `(1 + k₀² + k₁²) ^ s * ‖u k‖ ^ 2`. -/
def MemRealSobolev (s : ℝ) (u : FormalSeries) : Prop :=
  Summable fun k : Fin 2 → ℤ ↦ oneAddFreqSq k ^ s * ‖u k‖ ^ 2

/-- Definitional unfolding of `MemRealSobolev`. -/
theorem memRealSobolev_def (s : ℝ) (u : FormalSeries) :
    MemRealSobolev s u ↔ Summable fun k : Fin 2 → ℤ ↦ oneAddFreqSq k ^ s * ‖u k‖ ^ 2 := by rfl

/-- Characterization of `MemRealSobolev`. -/
@[simp, grind =]
theorem memRealSobolev_iff (s : ℝ) (u : FormalSeries) :
    MemRealSobolev s u ↔ Summable fun k : Fin 2 → ℤ ↦ oneAddFreqSq k ^ s * ‖u k‖ ^ 2 := by rfl

/-- The zero series belongs to `MemRealSobolev s` for every `s : ℝ`. -/
theorem memRealSobolev_zero (s : ℝ) : MemRealSobolev s 0 := by
  rw [memRealSobolev_iff]
  simp

/-- `MemRealSobolev` is closed under addition. -/
theorem MemRealSobolev.add {s : ℝ} {u v : FormalSeries}
    (hu : MemRealSobolev s u) (hv : MemRealSobolev s v) : MemRealSobolev s (u + v) := by
  rw [memRealSobolev_iff] at hu hv ⊢
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity [oneAddFreqSq_rpow_pos s k])
    (fun k ↦ ?_) ((hu.add hv).mul_left 2)
  have hw : 0 ≤ oneAddFreqSq k ^ s := (oneAddFreqSq_rpow_pos s k).le
  have htri : ‖u k + v k‖ ^ 2 ≤ 2 * (‖u k‖ ^ 2 + ‖v k‖ ^ 2) := by
    have hle := norm_add_le (u k) (v k)
    nlinarith [norm_nonneg (u k + v k), sq_nonneg (‖u k‖ - ‖v k‖)]
  simp only [Pi.add_apply]
  nlinarith

/-- `MemRealSobolev` is closed under complex scalar multiplication. -/
theorem MemRealSobolev.smul {s : ℝ} (c : ℂ) {u : FormalSeries}
    (hu : MemRealSobolev s u) : MemRealSobolev s (c • u) := by
  rw [memRealSobolev_iff] at hu ⊢
  refine (hu.mul_left (‖c‖ ^ 2)).congr fun k ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  ring

/-- `MemRealSobolev` is closed under negation. -/
theorem MemRealSobolev.neg {s : ℝ} {u : FormalSeries} (hu : MemRealSobolev s u) :
    MemRealSobolev s (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1)

/-- `MemRealSobolev` is closed under subtraction. -/
theorem MemRealSobolev.sub {s : ℝ} {u v : FormalSeries}
    (hu : MemRealSobolev s u) (hv : MemRealSobolev s v) : MemRealSobolev s (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- Monotonicity in the regularity order: `s₁ ≤ s₂` gives
`MemRealSobolev s₂ u → MemRealSobolev s₁ u`. -/
theorem MemRealSobolev.of_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {u : FormalSeries}
    (hu : MemRealSobolev s₂ u) : MemRealSobolev s₁ u := by
  rw [memRealSobolev_iff] at hu ⊢
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity [oneAddFreqSq_rpow_pos s₁ k])
    (fun k ↦ ?_) hu
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_oneAddFreqSq k) h) (sq_nonneg _)

/-- **Real-order periodic Sobolev Hilbert space** $H^s(\mathbb{T}^2)$ for `s : ℝ`. -/
@[ext]
structure RealSobolev (s : ℝ) where
  /-- Formal Fourier coefficient sequence. -/
  coeff : FormalSeries
  /-- Weighted `ℓ²` summability condition of order `s`. -/
  mem : MemRealSobolev s coeff

namespace RealSobolev

/-- Injectivity of `RealSobolev.coeff`. -/
theorem coeff_injective {s : ℝ} : Function.Injective (coeff : RealSobolev s → FormalSeries) :=
  fun _ _ h ↦ RealSobolev.ext h

section Instances

variable {s : ℝ}

instance instZero : Zero (RealSobolev s) := ⟨⟨0, memRealSobolev_zero s⟩⟩
instance instAdd : Add (RealSobolev s) := ⟨fun u v ↦ ⟨u.coeff + v.coeff, u.mem.add v.mem⟩⟩
instance instNeg : Neg (RealSobolev s) := ⟨fun u ↦ ⟨-u.coeff, u.mem.neg⟩⟩
instance instSub : Sub (RealSobolev s) := ⟨fun u v ↦ ⟨u.coeff - v.coeff, u.mem.sub v.mem⟩⟩
instance instSMulComplex : SMul ℂ (RealSobolev s) := ⟨fun c u ↦ ⟨c • u.coeff, u.mem.smul c⟩⟩
instance instSMulNat : SMul ℕ (RealSobolev s) := ⟨fun n u ↦ (n : ℂ) • u⟩
instance instSMulInt : SMul ℤ (RealSobolev s) := ⟨fun n u ↦ (n : ℂ) • u⟩

/-- Coefficients of `0`. -/
@[simp] theorem coeff_zero : (0 : RealSobolev s).coeff = 0 := by rfl
/-- Coefficients of `u + v`. -/
@[simp] theorem coeff_add (u v : RealSobolev s) : (u + v).coeff = u.coeff + v.coeff := by rfl
/-- Coefficients of `-u`. -/
@[simp] theorem coeff_neg (u : RealSobolev s) : (-u).coeff = -u.coeff := by rfl
/-- Coefficients of `u - v`. -/
@[simp] theorem coeff_sub (u v : RealSobolev s) : (u - v).coeff = u.coeff - v.coeff := by rfl
/-- Coefficients of `c • u`. -/
@[simp] theorem coeff_smul (c : ℂ) (u : RealSobolev s) :
    (c • u).coeff = c • u.coeff := by rfl

instance instAddCommGroup : AddCommGroup (RealSobolev s) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ by
      change (n : ℂ) • u.coeff = n • u.coeff
      exact Nat.cast_smul_eq_nsmul ℂ n u.coeff)
    (fun u n ↦ by
      change (n : ℂ) • u.coeff = n • u.coeff
      exact Int.cast_smul_eq_zsmul ℂ n u.coeff)

instance instModuleComplex : Module ℂ (RealSobolev s) :=
  coeff_injective.module ℂ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

private theorem oneAddFreqSq_half_sq (s : ℝ) (k : Fin 2 → ℤ) :
    (oneAddFreqSq k ^ (s / 2)) ^ 2 = oneAddFreqSq k ^ s := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (oneAddFreqSq_pos k).le]
  norm_num

private theorem memℓp_weightedCoeffs (u : RealSobolev s) :
    Memℓp (fun k : Fin 2 → ℤ ↦ ((oneAddFreqSq k ^ (s / 2) : ℝ) : ℂ) * u.coeff k) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine u.mem.congr fun k ↦ ?_
  have hsq : ‖((oneAddFreqSq k ^ (s / 2) : ℝ) : ℂ) * u.coeff k‖ ^ 2 =
      oneAddFreqSq k ^ s * ‖u.coeff k‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (oneAddFreqSq_rpow_pos (s / 2) k).le, mul_pow,
      oneAddFreqSq_half_sq]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq.symm

/-- Linear isometric isomorphism embedding `RealSobolev s` into `lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2`. -/
def toSeq : RealSobolev s →ₗ[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun k ↦ ((oneAddFreqSq k ^ (s / 2) : ℝ) : ℂ) * u.coeff k, memℓp_weightedCoeffs u⟩
  map_add' u v := by
    ext k
    simp only [lp.coeFn_add, Pi.add_apply, coeff_add, mul_add]
  map_smul' c u := by
    ext k
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, coeff_smul]
    ring

/-- Coordinate evaluation of `toSeq`. -/
@[simp]
theorem toSeq_apply (u : RealSobolev s) (k : Fin 2 → ℤ) :
    toSeq u k = ((oneAddFreqSq k ^ (s / 2) : ℝ) : ℂ) * u.coeff k := by rfl

/-- Injectivity of `toSeq`. -/
theorem toSeq_injective : Function.Injective (toSeq (s := s)) := by
  intro u v huv
  apply RealSobolev.ext
  ext k
  have hk := congrArg (fun x : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 ↦ x k) huv
  rw [toSeq_apply, toSeq_apply] at hk
  exact mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (oneAddFreqSq_rpow_pos (s / 2) k).ne') hk

/-- Surjectivity of `toSeq` onto `lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2`. -/
theorem toSeq_surjective : Function.Surjective (toSeq (s := s)) := by
  intro y
  let c : FormalSeries := fun k ↦ ((oneAddFreqSq k ^ (-(s / 2)) : ℝ) : ℂ) * y k
  have hc : MemRealSobolev s c := by
    rw [memRealSobolev_iff]
    have hy := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 y.2
    refine hy.congr fun k ↦ ?_
    have hmul : oneAddFreqSq k ^ s * (oneAddFreqSq k ^ (-(s / 2))) ^ 2 = 1 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (oneAddFreqSq_pos k).le,
        ← Real.rpow_add (oneAddFreqSq_pos k)]
      norm_num
    have hnorm : ‖c k‖ ^ 2 = (oneAddFreqSq k ^ (-(s / 2))) ^ 2 * ‖y k‖ ^ 2 := by
      simp only [c, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (oneAddFreqSq_rpow_pos (-(s / 2)) k).le, mul_pow]
    rw [ENNReal.toReal_ofNat, Real.rpow_two, hnorm, ← mul_assoc, hmul, one_mul]
  refine ⟨⟨c, hc⟩, ?_⟩
  ext k
  rw [toSeq_apply]
  change ((oneAddFreqSq k ^ (s / 2) : ℝ) : ℂ) *
      (((oneAddFreqSq k ^ (-(s / 2)) : ℝ) : ℂ) * y k) = y k
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (oneAddFreqSq_pos k), add_neg_cancel,
    Real.rpow_zero, Complex.ofReal_one, one_mul]

instance instNormedAddCommGroup : NormedAddCommGroup (RealSobolev s) :=
  fast_instance% NormedAddCommGroup.induced _ _ toSeq toSeq_injective

instance instNormedSpace : NormedSpace ℂ (RealSobolev s) :=
  fast_instance% NormedSpace.induced ℂ _ _ toSeq

instance instInnerProductSpace : InnerProductSpace ℂ (RealSobolev s) :=
  fast_instance% InnerProductSpace.induced (toSeq (s := s))

/-- Isometric equivalence `RealSobolev s ≃ₗᵢ[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2`. -/
def toSeqEquiv : RealSobolev s ≃ₗᵢ[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := toSeq, norm_map' := fun _ ↦ rfl }
    toSeq_surjective

/-- Parseval identity for the inner product on `RealSobolev s`. -/
theorem hasSum_inner (u v : RealSobolev s) :
    HasSum (fun k : Fin 2 → ℤ ↦ ((oneAddFreqSq k ^ s : ℝ) : ℂ) * ⟪u.coeff k, v.coeff k⟫_ℂ)
      ⟪u, v⟫_ℂ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (toSeq u) (toSeq v)).congr_fun fun k ↦ ?_
  symm
  rw [toSeq_apply, toSeq_apply, RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_mul, conj_ofReal]
  have hsq : ((oneAddFreqSq k ^ (s / 2) : ℝ) : ℂ) * ((oneAddFreqSq k ^ (s / 2) : ℝ) : ℂ) =
      ((oneAddFreqSq k ^ s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (oneAddFreqSq_pos k), add_halves]
  calc ((oneAddFreqSq k ^ (s / 2) : ℝ) : ℂ) * v.coeff k *
        (((oneAddFreqSq k ^ (s / 2) : ℝ) : ℂ) * conj (u.coeff k))
      = (((oneAddFreqSq k ^ (s / 2) : ℝ) : ℂ) * ((oneAddFreqSq k ^ (s / 2) : ℝ) : ℂ)) *
          (v.coeff k * conj (u.coeff k)) := by ring
    _ = ((oneAddFreqSq k ^ s : ℝ) : ℂ) * (v.coeff k * conj (u.coeff k)) := by rw [hsq]

/-- Inner product on `RealSobolev s` as an infinite series over Fourier modes. -/
theorem inner_eq_tsum (u v : RealSobolev s) :
    ⟪u, v⟫_ℂ = ∑' k : Fin 2 → ℤ, ((oneAddFreqSq k ^ s : ℝ) : ℂ) * ⟪u.coeff k, v.coeff k⟫_ℂ :=
  (hasSum_inner u v).tsum_eq.symm

/-- Plancherel identity for `‖u‖ ^ 2` on `RealSobolev s`. -/
theorem hasSum_norm_sq (u : RealSobolev s) :
    HasSum (fun k : Fin 2 → ℤ ↦ oneAddFreqSq k ^ s * ‖u.coeff k‖ ^ 2) (‖u‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hasSum_inner u u)
  have hL : (fun k : Fin 2 → ℤ ↦ Complex.reCLM
        (((oneAddFreqSq k ^ s : ℝ) : ℂ) * ⟪u.coeff k, u.coeff k⟫_ℂ)) =
      fun k ↦ oneAddFreqSq k ^ s * ‖u.coeff k‖ ^ 2 := by
    funext k
    have hi : ⟪u.coeff k, u.coeff k⟫_ℂ = ((‖u.coeff k‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.inner_apply, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    rw [hi, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]
  have hR : Complex.reCLM ⟪u, u⟫_ℂ = ‖u‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rwa [hL, hR] at h

/-- Squared-norm series formula on `RealSobolev s`. -/
theorem norm_sq_eq_tsum (u : RealSobolev s) :
    ‖u‖ ^ 2 = ∑' k : Fin 2 → ℤ, oneAddFreqSq k ^ s * ‖u.coeff k‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

/-- `RealSobolev s` is a complete complex Hilbert space. -/
instance instCompleteSpace : CompleteSpace (RealSobolev s) := by
  have hiso : Isometry (toSeq (s := s)) := AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
  refine (completeSpace_iff_isComplete_range hiso.isUniformInducing).2 ?_
  rw [Set.range_eq_univ.2 toSeq_surjective]
  exact isComplete_univ

private theorem norm_le_of_le_order {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : RealSobolev s₂) :
    ‖(⟨u.coeff, u.mem.of_le h⟩ : RealSobolev s₁)‖ ≤ ‖u‖ := by
  let u' : RealSobolev s₁ := ⟨u.coeff, u.mem.of_le h⟩
  have hsq : ‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq u') (hasSum_norm_sq u)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_oneAddFreqSq k) h) (sq_nonneg _)
  change ‖u'‖ ≤ ‖u‖
  nlinarith [norm_nonneg u', norm_nonneg u]

/-- Continuous complex-linear inclusion `RealSobolev s₂ →L[ℂ] RealSobolev s₁` for `s₁ ≤ s₂`. -/
def toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) : RealSobolev s₂ →L[ℂ] RealSobolev s₁ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.coeff, u.mem.of_le h⟩
      map_add' := fun _ _ ↦ RealSobolev.ext (coeff_add _ _)
      map_smul' := fun _ _ ↦ RealSobolev.ext (coeff_smul _ _) }
    1 (fun u ↦ by rw [one_mul]; exact norm_le_of_le_order h u)

/-- `toLower` preserves the underlying formal Fourier coefficients. -/
@[simp]
theorem coeff_toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : RealSobolev s₂) :
    (toLower h u).coeff = u.coeff := by rfl

/-- `toLower` is injective. -/
theorem toLower_injective {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    Function.Injective (toLower (s₁ := s₁) (s₂ := s₂) h) := by
  intro u v huv
  apply RealSobolev.ext
  simpa only [coeff_toLower] using congrArg RealSobolev.coeff huv

/-- `toLower` is contractive: `‖toLower h u‖ ≤ ‖u‖`. -/
theorem norm_toLower_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : RealSobolev s₂) :
    ‖toLower h u‖ ≤ ‖u‖ :=
  norm_le_of_le_order h u

/-- `toLower` at `le_rfl` is the identity. -/
@[simp]
theorem toLower_refl (u : RealSobolev s) : toLower le_rfl u = u := by rfl

/-- Transitivity of `toLower` inclusions. -/
@[simp]
theorem toLower_toLower {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃) (u : RealSobolev s₃) :
    toLower h₁ (toLower h₂ u) = toLower (h₁.trans h₂) u := by rfl

/-- The `k`-th Fourier coefficient as a continuous linear functional on `RealSobolev s`. -/
def coeffCLM (s : ℝ) (k : Fin 2 → ℤ) : RealSobolev s →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.coeff k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (oneAddFreqSq k ^ (-(s / 2))) fun u ↦ by
      have hpos : 0 < oneAddFreqSq k ^ (s / 2) := oneAddFreqSq_rpow_pos (s / 2) k
      have hts := hasSum_norm_sq u
      have hle : (oneAddFreqSq k ^ (s / 2)) ^ 2 * ‖u.coeff k‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [oneAddFreqSq_half_sq, ← hts.tsum_eq]
        exact hts.summable.le_tsum k fun j _ ↦
          mul_nonneg (oneAddFreqSq_rpow_pos s j).le (sq_nonneg _)
      have hmul : oneAddFreqSq k ^ (s / 2) * ‖u.coeff k‖ ≤ ‖u‖ := by
        nlinarith [mul_pow (oneAddFreqSq k ^ (s / 2)) ‖u.coeff k‖, norm_nonneg u,
          mul_nonneg hpos.le (norm_nonneg (u.coeff k))]
      have hinv : oneAddFreqSq k ^ (-(s / 2)) = (oneAddFreqSq k ^ (s / 2))⁻¹ :=
        Real.rpow_neg (oneAddFreqSq_pos k).le (s / 2)
      rw [hinv]
      exact (le_inv_mul_iff₀ hpos).2 hmul

/-- Evaluation of `coeffCLM`. -/
@[simp]
theorem coeffCLM_apply (s : ℝ) (k : Fin 2 → ℤ) (u : RealSobolev s) :
    coeffCLM s k u = u.coeff k := by rfl

/-- Operator-norm bound for `coeffCLM`. -/
theorem norm_coeffCLM_le (s : ℝ) (k : Fin 2 → ℤ) :
    ‖coeffCLM s k‖ ≤ oneAddFreqSq k ^ (-(s / 2)) :=
  LinearMap.mkContinuous_norm_le _ (oneAddFreqSq_rpow_pos (-(s / 2)) k).le _

/-- Continuous embedding of `RealSobolev s` into the product topology on `FormalSeries`. -/
theorem continuous_coeff (s : ℝ) : Continuous (RealSobolev.coeff : RealSobolev s → FormalSeries) :=
  continuous_pi fun k ↦ (coeffCLM s k).continuous

/-- Construct an element of `RealSobolev s` from coefficients satisfying `MemRealSobolev s c`. -/
def ofCoeffs {s : ℝ} (c : FormalSeries) (hc : MemRealSobolev s c) : RealSobolev s :=
  ⟨c, hc⟩

/-- Coefficients of `ofCoeffs`. -/
@[simp]
theorem coeff_ofCoeffs {s : ℝ} (c : FormalSeries) (hc : MemRealSobolev s c) :
    (ofCoeffs c hc).coeff = c := by rfl

/-- The `k`-th Fourier monomial `e^{i k x}` embedded in `RealSobolev s`. -/
def monomial (s : ℝ) (k : Fin 2 → ℤ) : RealSobolev s :=
  ⟨Pi.single k 1, by
    rw [memRealSobolev_iff]
    refine summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_
    rw [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hn)]
    simp⟩

/-- Coefficients of `monomial s k`. -/
@[simp]
theorem coeff_monomial (s : ℝ) (k n : Fin 2 → ℤ) :
    (monomial s k).coeff n = (Pi.single k 1 : FormalSeries) n := by rfl

/-- Squared Sobolev norm of `monomial s k`. -/
theorem norm_sq_monomial (s : ℝ) (k : Fin 2 → ℤ) :
    ‖monomial s k‖ ^ 2 = oneAddFreqSq k ^ s := by
  rw [← (hasSum_norm_sq (monomial s k)).tsum_eq, tsum_eq_single k]
  · simp [Pi.single_eq_same]
  · intro n hn
    simp [Pi.single_eq_of_ne hn]

/-- `toLower` maps `monomial s₂ k` to `monomial s₁ k`. -/
@[simp]
theorem toLower_monomial {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (k : Fin 2 → ℤ) :
    toLower h (monomial s₂ k) = monomial s₁ k := RealSobolev.ext rfl

/-- Inner product of `monomial s k` with `u : RealSobolev s`. -/
theorem inner_monomial_left (s : ℝ) (k : Fin 2 → ℤ) (u : RealSobolev s) :
    ⟪monomial s k, u⟫_ℂ = ((oneAddFreqSq k ^ s : ℝ) : ℂ) * u.coeff k := by
  rw [← (hasSum_inner (monomial s k) u).tsum_eq, tsum_eq_single k]
  · simp [Pi.single_eq_same, RCLike.inner_apply]
  · intro n hn
    simp [Pi.single_eq_of_ne hn, RCLike.inner_apply]

section Approximation

/-- Finite-frequency truncation of `u : RealSobolev s` to `S : Finset (Fin 2 → ℤ)`. -/
def freqTrunc (S : Finset (Fin 2 → ℤ)) (u : RealSobolev s) : RealSobolev s :=
  ofCoeffs (fun k ↦ if k ∈ S then u.coeff k else 0)
    (summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk])

/-- Coefficients of `freqTrunc S u`. -/
@[simp]
theorem coeff_freqTrunc (S : Finset (Fin 2 → ℤ)) (u : RealSobolev s) (k : Fin 2 → ℤ) :
    (freqTrunc S u).coeff k = if k ∈ S then u.coeff k else 0 := by rfl

/-- `freqTrunc S u` equals `∑ k ∈ S, u.coeff k • monomial s k`. -/
theorem freqTrunc_eq_sum_monomial (S : Finset (Fin 2 → ℤ)) (u : RealSobolev s) :
    freqTrunc S u = ∑ k ∈ S, u.coeff k • monomial s k := by
  classical
  apply RealSobolev.ext
  ext n
  rw [coeff_freqTrunc]
  have hsum : ∀ T : Finset (Fin 2 → ℤ),
      (∑ k ∈ T, u.coeff k • monomial s k).coeff n = if n ∈ T then u.coeff n else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
        rw [Finset.sum_insert ha, coeff_add, coeff_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, coeff_monomial, ih]
        by_cases hna : n = a
        · subst hna; simp [ha]
        · simp [hna]
  exact (hsum S).symm

/-- Finite-frequency truncations `freqTrunc S u` converge to `u` in `RealSobolev s`. -/
theorem tendsto_freqTrunc (u : RealSobolev s) :
    Tendsto (fun S : Finset (Fin 2 → ℤ) ↦ freqTrunc S u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hts := hasSum_norm_sq u
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.1 hts (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨S₀, fun S hS ↦ ?_⟩
  rw [dist_eq_norm]
  have hdiff_sq : ‖freqTrunc S u - u‖ ^ 2 < ε ^ 2 := by
    let a : (Fin 2 → ℤ) → ℝ := fun k ↦ oneAddFreqSq k ^ s * ‖u.coeff k‖ ^ 2
    have hsum_diff : HasSum (fun k : Fin 2 → ℤ ↦ if k ∈ S then (0 : ℝ) else a k)
        (‖freqTrunc S u - u‖ ^ 2) :=
      (hasSum_norm_sq (freqTrunc S u - u)).congr_fun fun k ↦ by
        rw [coeff_sub, Pi.sub_apply, coeff_freqTrunc]
        by_cases hk : k ∈ S <;> simp [a, hk]
    have hfin : HasSum (fun k : Fin 2 → ℤ ↦ if k ∈ S then a k else 0) (∑ k ∈ S, a k) := by
      simpa only [Finset.sum_ite_mem, Finset.inter_self] using
        hasSum_sum_of_ne_finset_zero (s := S) (fun k hk ↦ by simp [hk] :
          ∀ k ∉ S, (if k ∈ S then a k else 0) = 0)
    have hsplit : ∑ k ∈ S, a k + ‖freqTrunc S u - u‖ ^ 2 = ‖u‖ ^ 2 :=
      ((hfin.add hsum_diff).congr_fun fun k ↦ by
        dsimp only [a]; by_cases hk : k ∈ S <;> simp [hk]).unique hts
    have hclose := hS₀ S hS
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  nlinarith [norm_nonneg (freqTrunc S u - u)]

/-- The inclusion `toLower h : RealSobolev s₂ →L[ℂ] RealSobolev s₁` has dense range. -/
theorem dense_range_toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    DenseRange (toLower (s₁ := s₁) (s₂ := s₂) h) := by
  refine dense_iff_closure_eq.2 (Set.eq_univ_iff_forall.2 fun u ↦ ?_)
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨S, hS⟩ := ((tendsto_freqTrunc u).eventually hU).exists
  refine ⟨freqTrunc S u, hS, ∑ k ∈ S, u.coeff k • monomial s₂ k, ?_⟩
  rw [map_sum]
  simp only [map_smul, toLower_monomial]
  exact (freqTrunc_eq_sum_monomial S u).symm

end Approximation

section Duality

/-- The pairing `∑ k, u.coeff k * star (v.coeff k)` is unconditionally summable for
`u : RealSobolev s` and `v : RealSobolev (-s)`. -/
theorem summable_seriesPair (s : ℝ) (u : RealSobolev s) (v : RealSobolev (-s)) :
    Summable fun k : Fin 2 → ℤ ↦ u.coeff k * star (v.coeff k) := by
  let v' : RealSobolev s :=
    ⟨fun k ↦ ((oneAddFreqSq k ^ (-s) : ℝ) : ℂ) * v.coeff k, by
      rw [memRealSobolev_iff]
      refine v.mem.congr fun k ↦ ?_
      have hmul : oneAddFreqSq k ^ s * (oneAddFreqSq k ^ (-s)) ^ 2 = oneAddFreqSq k ^ (-s) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (oneAddFreqSq_pos k).le,
          ← Real.rpow_add (oneAddFreqSq_pos k)]
        ring_nf
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (oneAddFreqSq_rpow_pos (-s) k).le,
        mul_pow, ← mul_assoc, hmul]⟩
  have h1 : (fun k : Fin 2 → ℤ ↦ u.coeff k * star (v.coeff k)) =
      fun k ↦ ((oneAddFreqSq k ^ s : ℝ) : ℂ) * ⟪v'.coeff k, u.coeff k⟫_ℂ := by
    funext k
    rw [RCLike.inner_apply]
    simp only [v', map_mul, conj_ofReal, Complex.star_def]
    have hmul : ((oneAddFreqSq k ^ s : ℝ) : ℂ) * ((oneAddFreqSq k ^ (-s) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (oneAddFreqSq_pos k), add_neg_cancel,
        Real.rpow_zero, Complex.ofReal_one]
    calc u.coeff k * star (v.coeff k)
        = (((oneAddFreqSq k ^ s : ℝ) : ℂ) * ((oneAddFreqSq k ^ (-s) : ℝ) : ℂ)) *
            (u.coeff k * star (v.coeff k)) := by rw [hmul, one_mul]
      _ = ((oneAddFreqSq k ^ s : ℝ) : ℂ) *
            (u.coeff k * (((oneAddFreqSq k ^ (-s) : ℝ) : ℂ) * star (v.coeff k))) := by ring
  rw [h1]
  exact (hasSum_inner v' u).summable

/-- Cauchy–Schwarz bound for the duality pairing between `RealSobolev s` and `RealSobolev (-s)`. -/
theorem norm_seriesPair_le (s : ℝ) (u : RealSobolev s) (v : RealSobolev (-s)) :
    ‖seriesPair u.coeff v.coeff‖ ≤ ‖u‖ * ‖v‖ := by
  let v' : RealSobolev s :=
    ⟨fun k ↦ ((oneAddFreqSq k ^ (-s) : ℝ) : ℂ) * v.coeff k, by
      rw [memRealSobolev_iff]
      refine v.mem.congr fun k ↦ ?_
      have hmul : oneAddFreqSq k ^ s * (oneAddFreqSq k ^ (-s)) ^ 2 = oneAddFreqSq k ^ (-s) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (oneAddFreqSq_pos k).le,
          ← Real.rpow_add (oneAddFreqSq_pos k)]
        ring_nf
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (oneAddFreqSq_rpow_pos (-s) k).le,
        mul_pow, ← mul_assoc, hmul]⟩
  have hv'_norm : ‖v'‖ = ‖v‖ := by
    have hsq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      have hmul : oneAddFreqSq k ^ s * (oneAddFreqSq k ^ (-s)) ^ 2 = oneAddFreqSq k ^ (-s) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (oneAddFreqSq_pos k).le,
          ← Real.rpow_add (oneAddFreqSq_pos k)]
        ring_nf
      dsimp only [v']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (oneAddFreqSq_rpow_pos (-s) k).le,
        mul_pow, ← mul_assoc, hmul]
    nlinarith [norm_nonneg v', norm_nonneg v]
  have hpair : seriesPair u.coeff v.coeff = ⟪v', u⟫_ℂ := by
    rw [seriesPair_def, ← (hasSum_inner v' u).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [RCLike.inner_apply]
    simp only [v', map_mul, conj_ofReal, Complex.star_def]
    have hmul : ((oneAddFreqSq k ^ s : ℝ) : ℂ) * ((oneAddFreqSq k ^ (-s) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (oneAddFreqSq_pos k), add_neg_cancel,
        Real.rpow_zero, Complex.ofReal_one]
    calc u.coeff k * star (v.coeff k)
        = (((oneAddFreqSq k ^ s : ℝ) : ℂ) * ((oneAddFreqSq k ^ (-s) : ℝ) : ℂ)) *
            (u.coeff k * star (v.coeff k)) := by rw [hmul, one_mul]
      _ = ((oneAddFreqSq k ^ s : ℝ) : ℂ) *
            (u.coeff k * (((oneAddFreqSq k ^ (-s) : ℝ) : ℂ) * star (v.coeff k))) := by ring
  rw [hpair, ← hv'_norm, mul_comm]
  exact norm_inner_le_norm v' u

end Duality

end Instances

end RealSobolev

/-- Euclidean frequency ball `{k : Fin 2 → ℤ | k₀² + k₁² ≤ N}` for spherical Fourier summation. -/
def sphereBall (N : ℕ) : Finset (Fin 2 → ℤ) :=
  (((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).image
    (fun p : ℤ × ℤ ↦ ![p.1, p.2])).filter fun k ↦ (k 0).natAbs ^ 2 + (k 1).natAbs ^ 2 ≤ N

/-- Membership characterization for `sphereBall`. -/
@[simp]
theorem mem_sphereBall (N : ℕ) (k : Fin 2 → ℤ) :
    k ∈ sphereBall N ↔ (k 0).natAbs ^ 2 + (k 1).natAbs ^ 2 ≤ N := by
  rw [sphereBall, Finset.mem_filter, and_iff_right_iff_imp]
  intro hk
  have hle : ∀ a : ℤ, a.natAbs ≤ N → -(N : ℤ) ≤ a ∧ a ≤ N := fun a ha ↦ by
    rcases Int.natAbs_eq a with h | h <;> omega
  have hsq : ∀ n : ℕ, n ≤ n ^ 2 := fun n ↦ by
    rcases n with _ | n
    · simp
    · nlinarith
  have hk0 : (k 0).natAbs ≤ N := (hsq _).trans (hk.trans' (Nat.le_add_right _ _) |>.trans le_rfl)
  have hk1 : (k 1).natAbs ≤ N := (hsq _).trans (hk.trans' (Nat.le_add_left _ _) |>.trans le_rfl)
  refine Finset.mem_image.2 ⟨(k 0, k 1), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
  · simp only [Finset.mem_Icc]; exact hle (k 0) hk0
  · simp only [Finset.mem_Icc]; exact hle (k 1) hk1
  · ext i; fin_cases i <;> rfl

/-- Equivalent `freqSq` characterization of `sphereBall`. -/
theorem mem_sphereBall_iff_freqSq (N : ℕ) (k : Fin 2 → ℤ) :
    k ∈ sphereBall N ↔ freqSq k ≤ (N : ℝ) := by
  rw [mem_sphereBall, freqSq_def]
  have hcast : ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) =
      (((k 0).natAbs ^ 2 + (k 1).natAbs ^ 2 : ℕ) : ℝ) := by
    have h0 : ((k 0).natAbs : ℝ) ^ 2 = (k 0 : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    have h1 : ((k 1).natAbs : ℝ) ^ 2 = (k 1 : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    push_cast
    rw [h0, h1]
  rw [hcast]
  exact_mod_cast Iff.rfl

/-- Spherical balls `sphereBall N` exhaust all finite subsets of `Fin 2 → ℤ`. -/
theorem tendsto_sphereBall_atTop :
    Tendsto sphereBall atTop (atTop : Filter (Finset (Fin 2 → ℤ))) := by
  rw [Filter.tendsto_atTop_atTop]
  intro S
  refine ⟨S.sup fun k ↦ (k 0).natAbs ^ 2 + (k 1).natAbs ^ 2, fun N hN k hk ↦ ?_⟩
  rw [mem_sphereBall]
  exact (Finset.le_sup (f := fun j : Fin 2 → ℤ ↦ (j 0).natAbs ^ 2 + (j 1).natAbs ^ 2) hk).trans hN

/-- Spherical partial sums `∑ k ∈ sphereBall N, u.coeff k • monomial s k` converge to `u` in
`RealSobolev s`. -/
theorem RealSobolev.tendsto_sphereBall_sum (s : ℝ) (u : RealSobolev s) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, u.coeff k • RealSobolev.monomial s k)
      atTop (𝓝 u) := by
  have ht := (RealSobolev.tendsto_freqTrunc u).comp tendsto_sphereBall_atTop
  refine ht.congr fun N ↦ ?_
  exact RealSobolev.freqTrunc_eq_sum_monomial (sphereBall N) u

end RealSobolevSpace

/-! ### 3. Bridge to `UnitAddTorus.TorusSobolev` and Homogeneous Polynomial Operators -/

section TorusBridgeAndPolyOp

/-- For integer order `m : ℕ`, `MemRealSobolev (m : ℝ)` on Fourier coefficients of an `L²`
function coincides with `UnitAddTorus.MemTorusSobolev (2 * Real.pi) m`. -/
theorem memRealSobolev_nat_iff_memTorusSobolev (m : ℕ)
    (u : Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi))) :
    MemRealSobolev (m : ℝ) (fun k ↦ UnitAddTorus.mFourierCoeff (u : UnitAddTorus (Fin 2) → ℂ) k) ↔
      UnitAddTorus.MemTorusSobolev (2 * Real.pi) m u := by
  simp only [memRealSobolev_iff, UnitAddTorus.memTorusSobolev_iff,
    periodicFreqSq_two_pi_eq_freqSq, ← oneAddFreqSq_def, Real.rpow_natCast]

private def toTorusSobolevFun (m : ℕ) (u : RealSobolev (m : ℝ)) :
    UnitAddTorus.TorusSobolev 2 (2 * Real.pi) m :=
  UnitAddTorus.TorusSobolev.ofFourierCoeffs u.coeff <| by
    refine u.mem.congr fun k ↦ ?_
    rw [periodicFreqSq_two_pi_eq_freqSq, ← oneAddFreqSq_def, Real.rpow_natCast]

private def ofTorusSobolevFun (m : ℕ) (w : UnitAddTorus.TorusSobolev 2 (2 * Real.pi) m) :
    RealSobolev (m : ℝ) :=
  RealSobolev.ofCoeffs (fun k ↦ UnitAddTorus.mFourierCoeff w.val k) <|
    (memRealSobolev_nat_iff_memTorusSobolev m w.val).2 w.mem

/-- Canonical continuous complex-linear equivalence between `RealSobolev (m : ℝ)` and
`UnitAddTorus.TorusSobolev 2 (2 * Real.pi) m` for `m : ℕ`. -/
def toTorusSobolev (m : ℕ) :
    RealSobolev (m : ℝ) ≃L[ℂ] UnitAddTorus.TorusSobolev 2 (2 * Real.pi) m :=
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  let f : RealSobolev (m : ℝ) →L[ℂ] UnitAddTorus.TorusSobolev 2 (2 * Real.pi) m :=
    LinearMap.mkContinuous
      { toFun := toTorusSobolevFun m
        map_add' := fun u v ↦ by
          apply UnitAddTorus.TorusSobolev.ext
          refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic h2pi fun k ↦ ?_
          simp only [toTorusSobolevFun, UnitAddTorus.TorusSobolev.val_add,
            UnitAddTorus.mFourierCoeff_add_periodic h2pi,
            UnitAddTorus.TorusSobolev.mFourierCoeff_ofFourierCoeffs,
            RealSobolev.coeff_add, Pi.add_apply]
        map_smul' := fun c u ↦ by
          apply UnitAddTorus.TorusSobolev.ext
          refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic h2pi fun k ↦ ?_
          simp only [RingHom.id_apply, toTorusSobolevFun, UnitAddTorus.TorusSobolev.val_smul,
            UnitAddTorus.mFourierCoeff_smul_periodic h2pi,
            UnitAddTorus.TorusSobolev.mFourierCoeff_ofFourierCoeffs,
            RealSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul] }
      (2 * Real.pi) fun u ↦ by
        have hsq : ‖toTorusSobolevFun m u‖ ^ 2 = (2 * Real.pi * ‖u‖) ^ 2 := by
          rw [UnitAddTorus.TorusSobolev.norm_sq_eq_tsum, mul_pow (2 * Real.pi) ‖u‖,
            RealSobolev.norm_sq_eq_tsum]
          congr 1
          refine tsum_congr fun k ↦ ?_
          simp only [toTorusSobolevFun, UnitAddTorus.TorusSobolev.mFourierCoeff_ofFourierCoeffs,
            periodicFreqSq_two_pi_eq_freqSq, ← oneAddFreqSq_def, Real.rpow_natCast]
        have hnonneg : 0 ≤ 2 * Real.pi * ‖u‖ := mul_nonneg h2pi.le (norm_nonneg u)
        exact le_of_pow_le_pow_left₀ two_ne_zero hnonneg hsq.le
  let g : UnitAddTorus.TorusSobolev 2 (2 * Real.pi) m →L[ℂ] RealSobolev (m : ℝ) :=
    LinearMap.mkContinuous
      { toFun := ofTorusSobolevFun m
        map_add' := fun u v ↦ by
          apply RealSobolev.ext; ext k
          simp only [ofTorusSobolevFun, RealSobolev.coeff_ofCoeffs,
            UnitAddTorus.TorusSobolev.val_add, UnitAddTorus.mFourierCoeff_add_periodic h2pi,
            RealSobolev.coeff_add, Pi.add_apply]
        map_smul' := fun c u ↦ by
          apply RealSobolev.ext; ext k
          simp only [RingHom.id_apply, ofTorusSobolevFun, RealSobolev.coeff_ofCoeffs,
            UnitAddTorus.TorusSobolev.val_smul, UnitAddTorus.mFourierCoeff_smul_periodic h2pi,
            RealSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul] }
      (2 * Real.pi)⁻¹ fun w ↦ by
        have hsq : (2 * Real.pi * ‖ofTorusSobolevFun m w‖) ^ 2 = ‖w‖ ^ 2 := by
          rw [mul_pow, UnitAddTorus.TorusSobolev.norm_sq_eq_tsum, RealSobolev.norm_sq_eq_tsum]
          congr 1
          refine tsum_congr fun k ↦ ?_
          simp only [ofTorusSobolevFun, RealSobolev.coeff_ofCoeffs,
            periodicFreqSq_two_pi_eq_freqSq, ← oneAddFreqSq_def, Real.rpow_natCast]
        have hmul : 2 * Real.pi * ‖ofTorusSobolevFun m w‖ ≤ ‖w‖ :=
          le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg w) hsq.le
        exact (le_inv_mul_iff₀ h2pi).2 hmul
  { toLinearMap := f.toLinearMap
    invFun := g
    left_inv := fun u ↦ by
      apply RealSobolev.ext; ext k
      change (ofTorusSobolevFun m (toTorusSobolevFun m u)).coeff k = u.coeff k
      simp only [ofTorusSobolevFun, toTorusSobolevFun, RealSobolev.coeff_ofCoeffs,
        UnitAddTorus.TorusSobolev.mFourierCoeff_ofFourierCoeffs]
    right_inv := fun w ↦ by
      apply UnitAddTorus.TorusSobolev.ext
      refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic h2pi fun k ↦ ?_
      change UnitAddTorus.mFourierCoeff (toTorusSobolevFun m (ofTorusSobolevFun m w)).val k =
        UnitAddTorus.mFourierCoeff w.val k
      simp only [toTorusSobolevFun, ofTorusSobolevFun,
        UnitAddTorus.TorusSobolev.mFourierCoeff_ofFourierCoeffs, RealSobolev.coeff_ofCoeffs]
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }

/-- `toTorusSobolev m` preserves Fourier coefficients. -/
@[simp]
theorem mFourierCoeff_toTorusSobolev (m : ℕ) (u : RealSobolev (m : ℝ)) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (toTorusSobolev m u).val k = u.coeff k := by
  change UnitAddTorus.mFourierCoeff (toTorusSobolevFun m u).val k = u.coeff k
  simp [toTorusSobolevFun]

/-- `(toTorusSobolev m).symm` preserves Fourier coefficients. -/
@[simp]
theorem coeff_toTorusSobolev_symm (m : ℕ) (w : UnitAddTorus.TorusSobolev 2 (2 * Real.pi) m)
    (k : Fin 2 → ℤ) :
    ((toTorusSobolev m).symm w).coeff k = UnitAddTorus.mFourierCoeff w.val k := by
  rfl

/-- Exact norm scaling `‖toTorusSobolev m u‖ = 2 * Real.pi * ‖u‖` arising from `L^2 = (2π)^2`. -/
theorem norm_toTorusSobolev (m : ℕ) (u : RealSobolev (m : ℝ)) :
    ‖toTorusSobolev m u‖ = 2 * Real.pi * ‖u‖ := by
  have hsq : ‖toTorusSobolev m u‖ ^ 2 = (2 * Real.pi * ‖u‖) ^ 2 := by
    rw [UnitAddTorus.TorusSobolev.norm_sq_eq_tsum, mul_pow (2 * Real.pi) ‖u‖,
      RealSobolev.norm_sq_eq_tsum]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [mFourierCoeff_toTorusSobolev, periodicFreqSq_two_pi_eq_freqSq, ← oneAddFreqSq_def,
      Real.rpow_natCast]
  exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg Real.two_pi_pos.le (norm_nonneg _))
    two_ne_zero).1 hsq

/-- Inner-product scaling for `toTorusSobolev m`. -/
theorem inner_toTorusSobolev (m : ℕ) (u v : RealSobolev (m : ℝ)) :
    ⟪toTorusSobolev m u, toTorusSobolev m v⟫_ℂ = ((2 * Real.pi) ^ 2 : ℂ) * ⟪u, v⟫_ℂ := by
  have h1 := UnitAddTorus.TorusSobolev.hasSum_inner (toTorusSobolev m u) (toTorusSobolev m v)
  have h2 := (RealSobolev.hasSum_inner u v).mul_left ((2 * Real.pi : ℂ) ^ 2)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  rw [mFourierCoeff_toTorusSobolev, mFourierCoeff_toTorusSobolev, periodicFreqSq_two_pi_eq_freqSq]
  simp only [oneAddFreqSq_def, Real.rpow_natCast]
  push_cast
  ring

/-- `toTorusSobolev m` maps `RealSobolev.monomial (m : ℝ) k` to
`UnitAddTorus.TorusSobolev.monomial 2 (2 * Real.pi) m k`. -/
@[simp]
theorem toTorusSobolev_monomial (m : ℕ) (k : Fin 2 → ℤ) :
    toTorusSobolev m (RealSobolev.monomial (m : ℝ) k) =
      UnitAddTorus.TorusSobolev.monomial 2 (2 * Real.pi) m k := by
  apply UnitAddTorus.TorusSobolev.ext
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic Real.two_pi_pos fun n ↦ ?_
  rw [mFourierCoeff_toTorusSobolev, UnitAddTorus.TorusSobolev.mFourierCoeff_monomial,
    RealSobolev.coeff_monomial]

/-- Compatibility between `UnitAddTorus.partialDerivL 2 (2 * Real.pi) m 0` and `partialDeriv1`. -/
theorem mFourierCoeff_partialDerivL_zero_toTorusSobolev (m : ℕ) (u : RealSobolev ((m + 1 : ℕ) : ℝ))
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff
        (UnitAddTorus.partialDerivL 2 (2 * Real.pi) m 0 (toTorusSobolev (m + 1) u)).val k =
      partialDeriv1 u.coeff k := by
  rw [UnitAddTorus.mFourierCoeff_partialDerivL, mFourierCoeff_toTorusSobolev,
    UnitAddTorus.modeFreqL_def, partialDeriv1_apply]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  push_cast
  field_simp [hpi]

/-- Compatibility between `UnitAddTorus.partialDerivL 2 (2 * Real.pi) m 1` and `partialDeriv2`. -/
theorem mFourierCoeff_partialDerivL_one_toTorusSobolev (m : ℕ) (u : RealSobolev ((m + 1 : ℕ) : ℝ))
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff
        (UnitAddTorus.partialDerivL 2 (2 * Real.pi) m 1 (toTorusSobolev (m + 1) u)).val k =
      partialDeriv2 u.coeff k := by
  rw [UnitAddTorus.mFourierCoeff_partialDerivL, mFourierCoeff_toTorusSobolev,
    UnitAddTorus.modeFreqL_def, partialDeriv2_apply]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  push_cast
  field_simp [hpi]

/-- Quantitative growth bound `‖P(k)‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * (1 + k²) ^ (p / 2)`
for a homogeneous polynomial `P` of degree `p`. -/
theorem norm_eval_le_of_isHomogeneous (P : MvPolynomial (Fin 2) ℂ) (p : ℕ)
    (hP : P.IsHomogeneous p) (k : Fin 2 → ℤ) :
    ‖MvPolynomial.eval (fun i ↦ (k i : ℂ)) P‖ ≤
      (∑ d ∈ P.support, ‖P.coeff d‖) * oneAddFreqSq k ^ ((p : ℝ) / 2) := by
  have hk_coord : ∀ i : Fin 2, ‖(k i : ℂ)‖ ≤ oneAddFreqSq k ^ ((1 : ℝ) / 2) := fun i ↦ by
    have hsq : ‖(k i : ℂ)‖ ^ 2 ≤ oneAddFreqSq k := by
      rw [Complex.norm_intCast, sq_abs, oneAddFreqSq_def, freqSq_def]
      fin_cases i <;> dsimp
      · linarith [sq_nonneg (k 1 : ℝ)]
      · linarith [sq_nonneg (k 0 : ℝ)]
    have hsq2 : (oneAddFreqSq k ^ ((1 : ℝ) / 2)) ^ 2 = oneAddFreqSq k := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (oneAddFreqSq_pos k).le]
      norm_num
    nlinarith [norm_nonneg (k i : ℂ), oneAddFreqSq_rpow_pos ((1 : ℝ) / 2) k]
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [MvPolynomial.eval_monomial, norm_mul]
  have hdeg : d 0 + d 1 = p := by
    have h := hP (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
  have hprod : ‖d.prod fun i e ↦ (k i : ℂ) ^ e‖ ≤ oneAddFreqSq k ^ ((p : ℝ) / 2) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two, norm_mul, norm_pow, norm_pow]
    have hw0 : 0 ≤ oneAddFreqSq k ^ ((1 : ℝ) / 2) := (oneAddFreqSq_rpow_pos ((1 : ℝ) / 2) k).le
    have h0 : ‖(k 0 : ℂ)‖ ^ d 0 ≤ (oneAddFreqSq k ^ ((1 : ℝ) / 2)) ^ d 0 :=
      pow_le_pow_left₀ (norm_nonneg _) (hk_coord 0) (d 0)
    have h1 : ‖(k 1 : ℂ)‖ ^ d 1 ≤ (oneAddFreqSq k ^ ((1 : ℝ) / 2)) ^ d 1 :=
      pow_le_pow_left₀ (norm_nonneg _) (hk_coord 1) (d 1)
    calc ‖(k 0 : ℂ)‖ ^ d 0 * ‖(k 1 : ℂ)‖ ^ d 1
        ≤ (oneAddFreqSq k ^ ((1 : ℝ) / 2)) ^ d 0 *
            (oneAddFreqSq k ^ ((1 : ℝ) / 2)) ^ d 1 :=
          mul_le_mul h0 h1 (pow_nonneg (norm_nonneg _) _) (pow_nonneg hw0 _)
      _ = (oneAddFreqSq k ^ ((1 : ℝ) / 2)) ^ (d 0 + d 1) := by rw [← pow_add]
      _ = (oneAddFreqSq k ^ ((1 : ℝ) / 2)) ^ p := by rw [hdeg]
      _ = oneAddFreqSq k ^ ((p : ℝ) / 2) := by
          rw [← Real.rpow_natCast _ p, ← Real.rpow_mul (oneAddFreqSq_pos k).le]
          ring_nf
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-- Existential growth bound for a homogeneous polynomial `P` of degree `p`. -/
theorem exists_bound_eval_of_isHomogeneous (P : MvPolynomial (Fin 2) ℂ) (p : ℕ)
    (hP : P.IsHomogeneous p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin 2 → ℤ,
      ‖MvPolynomial.eval (fun i ↦ (k i : ℂ)) P‖ ≤ C * oneAddFreqSq k ^ ((p : ℝ) / 2) :=
  ⟨∑ d ∈ P.support, ‖P.coeff d‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    norm_eval_le_of_isHomogeneous P p hP⟩

private theorem polyOp_term_le (P : MvPolynomial (Fin 2) ℂ) (p : ℕ) (hP : P.IsHomogeneous p)
    (m : ℝ) (u : RealSobolev m) (k : Fin 2 → ℤ) :
    oneAddFreqSq k ^ (m - (p : ℝ)) * ‖polyOp P u.coeff k‖ ^ 2 ≤
      (∑ d ∈ P.support, ‖P.coeff d‖) ^ 2 * (oneAddFreqSq k ^ m * ‖u.coeff k‖ ^ 2) := by
  let C : ℝ := ∑ d ∈ P.support, ‖P.coeff d‖
  have hbd := norm_eval_le_of_isHomogeneous P p hP k
  have hsq : ‖MvPolynomial.eval (fun i ↦ (k i : ℂ)) P‖ ^ 2 ≤ C ^ 2 * oneAddFreqSq k ^ (p : ℝ) := by
    have hp : (oneAddFreqSq k ^ ((p : ℝ) / 2)) ^ 2 = oneAddFreqSq k ^ (p : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (oneAddFreqSq_pos k).le]
      ring_nf
    calc ‖MvPolynomial.eval (fun i ↦ (k i : ℂ)) P‖ ^ 2
        ≤ (C * oneAddFreqSq k ^ ((p : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbd 2
      _ = C ^ 2 * (oneAddFreqSq k ^ ((p : ℝ) / 2)) ^ 2 := by rw [mul_pow]
      _ = C ^ 2 * oneAddFreqSq k ^ (p : ℝ) := by rw [hp]
  have hexp : oneAddFreqSq k ^ (m - (p : ℝ)) * oneAddFreqSq k ^ (p : ℝ) = oneAddFreqSq k ^ m := by
    rw [← Real.rpow_add (oneAddFreqSq_pos k), sub_add_cancel]
  calc oneAddFreqSq k ^ (m - (p : ℝ)) * ‖polyOp P u.coeff k‖ ^ 2
      = oneAddFreqSq k ^ (m - (p : ℝ)) *
          (‖MvPolynomial.eval (fun i ↦ (k i : ℂ)) P‖ ^ 2 * ‖u.coeff k‖ ^ 2) := by
        rw [polyOp_apply, norm_mul, mul_pow]
    _ ≤ oneAddFreqSq k ^ (m - (p : ℝ)) *
          ((C ^ 2 * oneAddFreqSq k ^ (p : ℝ)) * ‖u.coeff k‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
          (oneAddFreqSq_rpow_pos (m - p) k).le
    _ = C ^ 2 * ((oneAddFreqSq k ^ (m - (p : ℝ)) * oneAddFreqSq k ^ (p : ℝ)) *
          ‖u.coeff k‖ ^ 2) := by ring
    _ = C ^ 2 * (oneAddFreqSq k ^ m * ‖u.coeff k‖ ^ 2) := by rw [hexp]

private theorem memRealSobolev_polyOp (P : MvPolynomial (Fin 2) ℂ) (p : ℕ)
    (hP : P.IsHomogeneous p) (m : ℝ) (u : RealSobolev m) :
    MemRealSobolev (m - p) (polyOp P u.coeff) := by
  rw [memRealSobolev_iff]
  exact Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (oneAddFreqSq_rpow_pos _ k).le (sq_nonneg _))
    (polyOp_term_le P p hP m u)
    (u.mem.mul_left ((∑ d ∈ P.support, ‖P.coeff d‖) ^ 2))

private theorem norm_polyOp_le (P : MvPolynomial (Fin 2) ℂ) (p : ℕ) (hP : P.IsHomogeneous p)
    (m : ℝ) (u : RealSobolev m) :
    ‖(⟨polyOp P u.coeff, memRealSobolev_polyOp P p hP m u⟩ : RealSobolev (m - p))‖ ≤
      (∑ d ∈ P.support, ‖P.coeff d‖) * ‖u‖ := by
  let C : ℝ := ∑ d ∈ P.support, ‖P.coeff d‖
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let out : RealSobolev (m - p) := ⟨polyOp P u.coeff, memRealSobolev_polyOp P p hP m u⟩
  have hsq : ‖out‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    exact hasSum_le (polyOp_term_le P p hP m u) (RealSobolev.hasSum_norm_sq out)
      ((RealSobolev.hasSum_norm_sq u).mul_left (C ^ 2))
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC0 (norm_nonneg u)) hsq

/-- Continuous linear differential operator `P(-i ∂₁, -i ∂₂) : RealSobolev m →L[ℂ]
RealSobolev (m - p)` associated to a homogeneous polynomial `P` of degree `p`. -/
def polyOpCLM (P : MvPolynomial (Fin 2) ℂ) (p : ℕ) (hP : P.IsHomogeneous p) (m : ℝ) :
    RealSobolev m →L[ℂ] RealSobolev (m - p) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨polyOp P u.coeff, memRealSobolev_polyOp P p hP m u⟩
      map_add' := fun u v ↦ RealSobolev.ext (polyOp_add P u.coeff v.coeff)
      map_smul' := fun c u ↦ RealSobolev.ext (polyOp_smul P c u.coeff) }
    (∑ d ∈ P.support, ‖P.coeff d‖) (norm_polyOp_le P p hP m)

/-- Coefficients of `polyOpCLM P p hP m u`. -/
@[simp]
theorem coeff_polyOpCLM (P : MvPolynomial (Fin 2) ℂ) (p : ℕ) (hP : P.IsHomogeneous p) (m : ℝ)
    (u : RealSobolev m) : (polyOpCLM P p hP m u).coeff = polyOp P u.coeff := by rfl

/-- Operator-norm bound for `polyOpCLM P p hP m`. -/
theorem norm_polyOpCLM_le (P : MvPolynomial (Fin 2) ℂ) (p : ℕ) (hP : P.IsHomogeneous p) (m : ℝ)
    (u : RealSobolev m) :
    ‖polyOpCLM P p hP m u‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * ‖u‖ :=
  norm_polyOp_le P p hP m u

end TorusBridgeAndPolyOp


end Papers.arxiv_2407_01632

end
