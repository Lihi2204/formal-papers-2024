module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangting Yu, Shiwei Lan, Kookjin Lee, Alex
   Mahalov, "The Reconstruction of the Space-Dependent Thermal Conductivity from Sparse
   Temperature Measurements", arXiv:2410.22822, https://arxiv.org/abs/2410.22822. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2410_22822.SemiDiscrete1D
public import Papers.arxiv_2410_22822.SensorOrbits2D

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Adaptive Fourier-Series Degree-of-Freedom Reduction, 2D Pixel Loss, and Benchmarks

This module formalizes Section 4 and the analytical benchmark definitions of Section 5 of Yu, Lan,
Lee, and Mahalov (`arXiv:2410.22822v1`):

1. **1D Fourier log-conductivity parameterization and Toeplitz band truncation**:
   `logConductivity1D` and `conductivity1D`, proving strict positivity (`conductivity1D_pos`),
   exact $1$-periodicity (`logConductivity1D_periodic`, `conductivity1D_periodic`), quotient lift
   `logConductivity1DCircle` to `AddCircle (1 : ℝ)`, and vanishing of Fourier modes beyond the
   truncation order (`logConductivity1D_fourierCoeff_eq_zero_of_gt`), corresponding to retaining
   only the main diagonal and its $K$ nearest sub- and super-diagonals in the bi-infinite Toeplitz
   operator.
2. **1D MSE objective and Adaptive Fourier Series Gradient Descent (Algorithm 1)**:
   `mseLoss1D`, `adaptiveFSGDStep`, and `adaptiveFSGD`, establishing positive dimension
   (`adaptiveFSGD_length_pos`), the dimension bound
   $\dim \theta \le \min(1 + \mathrm{epochs}, 2N + 1)$ (`adaptiveFSGD_length_le`, specializing to
   $\dim \theta \le 19$ for $N = 9$ in `adaptiveFSGD_length_le_nineteen`), and strict positivity of
   the reconstructed conductivity at every epoch (`adaptiveFSGD_conductivity_pos`).
3. **2D pixel log-conductivity and multi-sensor MSE objective**:
   `conductivity2D` (`conductivity2D_pos`) and `mseLoss2D` (`mseLoss2D_nonneg`).
4. **Relative error metrics and analytical benchmark profiles**:
   `relativeError1D` and `relativeError2D`, the three 1D test conductivities `aHeaviside`,
   `aPieceLinear3S`, and `aPieceLinear4W` (exact range bounds, continuity and periodic endpoint
   matching for the piecewise-linear profiles, and jump discontinuity at $x = 1/2$ for
   `aHeaviside`), and the 2D MNIST affine conductivity scaling `mnistToConductivity` and
   `mnistImageToConductivity`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- Section 4.1, log-conductivity Fourier parameterization: `logConductivity1D`, `conductivity1D`,
  `conductivity1D_pos`, `logConductivity1D_periodic`, `conductivity1D_periodic`.
- Equation `(16)` (`\eqref{eqn:loss1}`): `mseLoss1D`, `mseLoss1D_nonneg`.
- Section 4.1, Toeplitz diagonal truncation for $\dim\theta = 2K + 1$: `logConductivity1DCircle`,
  `logConductivity1D_fourierCoeff_eq_zero_of_gt`.
- Algorithm 1: `adaptiveFSGDStep`, `adaptiveFSGD`, `adaptiveFSGD_length_pos`,
  `adaptiveFSGD_length_le`, `adaptiveFSGD_length_le_nineteen`, `adaptiveFSGD_conductivity_pos`.
- Section 4.2 and Equation `(17)` (`\eqref{eqn:loss2}`): `conductivity2D`, `conductivity2D_pos`,
  `mseLoss2D`, `mseLoss2D_nonneg`.
- Equation `(18)` (`\eqref{eqn:relative-error}`): `relativeError1D`, `relativeError2D`.
- Section 5.1.1, 1D analytical test profiles: `aHeaviside`, `aPieceLinear3S`, `aPieceLinear4W`.
- Section 5.2, 2D MNIST affine conductivity scaling: `mnistToConductivity`,
  `mnistImageToConductivity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22822

/-! ### 1. 1D Fourier Log-Conductivity Parameterization & Toeplitz Band Truncation -/

/-- Reduced-DoF Fourier series parameterization of the log-conductivity $\ln a(x; \theta)$ on
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ from Section 4.1 of `arXiv:2410.22822v1`:
$$\ln a(x; \theta) = \theta_0 + \sum_{k=1}^{\lfloor \dim\theta / 2 \rfloor}
\bigl(\theta_{2k-1}\sin(2k\pi x) + \theta_{2k}\cos(2k\pi x)\bigr).$$ -/
def logConductivity1D (θ : List ℝ) (x : ℝ) : ℝ :=
  θ.getD 0 0 +
    ∑ k ∈ Finset.Icc 1 (θ.length / 2),
      (θ.getD (2 * k - 1) 0 * Real.sin (2 * (k : ℝ) * Real.pi * x) +
        θ.getD (2 * k) 0 * Real.cos (2 * (k : ℝ) * Real.pi * x))

/-- Pointwise evaluation of `logConductivity1D`. -/
@[simp]
theorem logConductivity1D_apply (θ : List ℝ) (x : ℝ) :
    logConductivity1D θ x =
      θ.getD 0 0 +
        ∑ k ∈ Finset.Icc 1 (θ.length / 2),
          (θ.getD (2 * k - 1) 0 * Real.sin (2 * (k : ℝ) * Real.pi * x) +
            θ.getD (2 * k) 0 * Real.cos (2 * (k : ℝ) * Real.pi * x)) := by rfl

/-- Unapplied definitional equation for `logConductivity1D`. -/
theorem logConductivity1D_def (θ : List ℝ) :
    logConductivity1D θ = fun x ↦
      θ.getD 0 0 +
        ∑ k ∈ Finset.Icc 1 (θ.length / 2),
          (θ.getD (2 * k - 1) 0 * Real.sin (2 * (k : ℝ) * Real.pi * x) +
            θ.getD (2 * k) 0 * Real.cos (2 * (k : ℝ) * Real.pi * x)) := by rfl

/-- Parameterized 1D thermal conductivity $a(x; \theta) = \exp(\ln a(x; \theta))$ from Section 4.1
of `arXiv:2410.22822v1`. -/
def conductivity1D (θ : List ℝ) (x : ℝ) : ℝ :=
  Real.exp (logConductivity1D θ x)

/-- Pointwise evaluation of `conductivity1D`. -/
@[simp]
theorem conductivity1D_apply (θ : List ℝ) (x : ℝ) :
    conductivity1D θ x = Real.exp (logConductivity1D θ x) := by rfl

/-- Unapplied definitional equation for `conductivity1D`. -/
theorem conductivity1D_def (θ : List ℝ) :
    conductivity1D θ = fun x ↦ Real.exp (logConductivity1D θ x) := by rfl

/-- Strict positivity of the exponential Fourier-parameterized conductivity $a(x; \theta) > 0$
for every coefficient vector $\theta$ and spatial coordinate $x \in \mathbb{R}$. -/
theorem conductivity1D_pos (θ : List ℝ) (x : ℝ) : 0 < conductivity1D θ x :=
  Real.exp_pos _

/-- Evaluating `logConductivity1D` at the initial parameter vector `[0]` yields `0`. -/
theorem logConductivity1D_singleton_zero (x : ℝ) : logConductivity1D [0] x = 0 := by
  simp [logConductivity1D_apply]

/-- Evaluating `conductivity1D` at the initial parameter vector `[0]` yields the unit
conductivity `1`. -/
theorem conductivity1D_singleton_zero (x : ℝ) : conductivity1D [0] x = 1 := by
  simp [conductivity1D_apply]

/-- Exact $1$-periodicity of `logConductivity1D θ`: $\ln a(x + 1; \theta) = \ln a(x; \theta)$. -/
theorem logConductivity1D_periodic (θ : List ℝ) (x : ℝ) :
    logConductivity1D θ (x + 1) = logConductivity1D θ x := by
  simp only [logConductivity1D_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg :
      2 * (k : ℝ) * Real.pi * (x + 1) =
        2 * (k : ℝ) * Real.pi * x + (k : ℕ) * (2 * Real.pi) := by
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

/-- Exact $1$-periodicity of `conductivity1D θ`: $a(x + 1; \theta) = a(x; \theta)$. -/
theorem conductivity1D_periodic (θ : List ℝ) (x : ℝ) :
    conductivity1D θ (x + 1) = conductivity1D θ x := by
  simp only [conductivity1D_apply, logConductivity1D_periodic]

private lemma logConductivity1D_add_nat (θ : List ℝ) (n : ℕ) (x : ℝ) :
    logConductivity1D θ (x + n) = logConductivity1D θ x := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [← add_assoc, logConductivity1D_periodic, ih]

private lemma logConductivity1D_add_int (θ : List ℝ) (n : ℤ) (x : ℝ) :
    logConductivity1D θ (x + n) = logConductivity1D θ x := by
  cases n with
  | ofNat k =>
    simpa using logConductivity1D_add_nat θ k x
  | negSucc k =>
    have h1 := logConductivity1D_add_nat θ (k + 1) (x + Int.negSucc k)
    have h2 : x + (Int.negSucc k : ℝ) + ((k + 1 : ℕ) : ℝ) = x := by
      push_cast
      ring
    rw [h2] at h1
    exact h1.symm

/-- Canonical descent of `logConductivity1D θ` to the quotient circle `AddCircle (1 : ℝ)`. -/
def logConductivity1DCircle (θ : List ℝ) (x : AddCircle (1 : ℝ)) : ℝ :=
  Quotient.liftOn' x (logConductivity1D θ) fun a b hab ↦ by
    rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hab
    obtain ⟨n, hn⟩ := hab
    have hba : a = b + ((-n : ℤ) : ℝ) := by
      simp only [zsmul_eq_mul, mul_one] at hn
      push_cast
      linarith
    rw [hba, logConductivity1D_add_int]

/-- Evaluation of `logConductivity1DCircle θ` at a real representative `(x : AddCircle (1 : ℝ))`. -/
@[simp]
theorem logConductivity1DCircle_coe (θ : List ℝ) (x : ℝ) :
    logConductivity1DCircle θ (x : AddCircle (1 : ℝ)) = logConductivity1D θ x := by
  unfold logConductivity1DCircle
  rfl

private lemma ofReal_cos_two_pi_mul_nat (k : ℕ) (x : ℝ) :
    (Real.cos (2 * (k : ℝ) * Real.pi * x) : ℂ) =
      (1 / 2 : ℂ) * (fourier (T := (1 : ℝ)) (k : ℤ) (x : AddCircle (1 : ℝ)) +
        fourier (T := (1 : ℝ)) (-(k : ℤ)) (x : AddCircle (1 : ℝ))) := by
  have hpos :
      fourier (T := (1 : ℝ)) (k : ℤ) (x : AddCircle (1 : ℝ)) =
        Complex.exp ((2 * (k : ℝ) * Real.pi * x : ℝ) * Complex.I) := by
    rw [fourier_coe_apply]
    push_cast
    congr 1
    ring
  have hneg :
      fourier (T := (1 : ℝ)) (-(k : ℤ)) (x : AddCircle (1 : ℝ)) =
        Complex.exp (-(2 * (k : ℝ) * Real.pi * x : ℝ) * Complex.I) := by
    rw [fourier_coe_apply]
    push_cast
    congr 1
    ring
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]
  ring

private lemma ofReal_sin_two_pi_mul_nat (k : ℕ) (x : ℝ) :
    (Real.sin (2 * (k : ℝ) * Real.pi * x) : ℂ) =
      (1 / (2 * Complex.I)) * (fourier (T := (1 : ℝ)) (k : ℤ) (x : AddCircle (1 : ℝ)) -
        fourier (T := (1 : ℝ)) (-(k : ℤ)) (x : AddCircle (1 : ℝ))) := by
  have hpos :
      fourier (T := (1 : ℝ)) (k : ℤ) (x : AddCircle (1 : ℝ)) =
        Complex.exp ((2 * (k : ℝ) * Real.pi * x : ℝ) * Complex.I) := by
    rw [fourier_coe_apply]
    push_cast
    congr 1
    ring
  have hneg :
      fourier (T := (1 : ℝ)) (-(k : ℤ)) (x : AddCircle (1 : ℝ)) =
        Complex.exp (-(2 * (k : ℝ) * Real.pi * x : ℝ) * Complex.I) := by
    rw [fourier_coe_apply]
    push_cast
    congr 1
    ring
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_sin]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

private lemma logConductivity1DCircle_eq_fourier_sum (θ : List ℝ) (z : AddCircle (1 : ℝ)) :
    (logConductivity1DCircle θ z : ℂ) =
      (θ.getD 0 0 : ℂ) * fourier (T := (1 : ℝ)) (0 : ℤ) z +
        ∑ k ∈ Finset.Icc 1 (θ.length / 2),
          (((θ.getD (2 * k) 0 : ℂ) / 2 + (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
              fourier (T := (1 : ℝ)) (k : ℤ) z +
            ((θ.getD (2 * k) 0 : ℂ) / 2 - (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
              fourier (T := (1 : ℝ)) (-(k : ℤ)) z) := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    rw [logConductivity1DCircle_coe, logConductivity1D_apply, Complex.ofReal_add,
      Complex.ofReal_sum, fourier_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
      ofReal_sin_two_pi_mul_nat, ofReal_cos_two_pi_mul_nat]
    ring

/-- **Toeplitz band truncation (`4_reduce_DoF.tex`, Section 4.1)**: for any reduced-DoF parameter
vector $\theta$, every Fourier coefficient of $\ln a(\cdot; \theta)$ at frequency $n \in \mathbb{Z}$
with $|n| > \lfloor \dim\theta / 2 \rfloor$ vanishes identically. -/
theorem logConductivity1D_fourierCoeff_eq_zero_of_length_div_two_lt (θ : List ℝ) {n : ℤ}
    (hn : θ.length / 2 < n.natAbs) :
    fourierCoeff (T := (1 : ℝ))
      (fun x : AddCircle (1 : ℝ) ↦ (logConductivity1DCircle θ x : ℂ)) n = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hfun :
      (fun x : AddCircle (1 : ℝ) ↦ (logConductivity1DCircle θ x : ℂ)) =
        (fun x : AddCircle (1 : ℝ) ↦ (θ.getD 0 0 : ℂ) * fourier (T := (1 : ℝ)) (0 : ℤ) x) +
          ∑ k ∈ Finset.Icc 1 (θ.length / 2),
            (fun x : AddCircle (1 : ℝ) ↦
              ((θ.getD (2 * k) 0 : ℂ) / 2 + (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
                  fourier (T := (1 : ℝ)) (k : ℤ) x +
                ((θ.getD (2 * k) 0 : ℂ) / 2 - (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
                  fourier (T := (1 : ℝ)) (-(k : ℤ)) x) := by
    ext x
    simp only [Pi.add_apply, Finset.sum_apply]
    exact logConductivity1DCircle_eq_fourier_sum θ x
  have hint_const :
      MeasureTheory.Integrable
        (fun x : AddCircle (1 : ℝ) ↦ (θ.getD 0 0 : ℂ) * fourier (T := (1 : ℝ)) (0 : ℤ) x)
        AddCircle.haarAddCircle :=
    (Continuous.const_mul (map_continuous (fourier (T := (1 : ℝ)) (0 : ℤ)))
      (θ.getD 0 0 : ℂ)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_term :
      ∀ k ∈ Finset.Icc 1 (θ.length / 2),
        MeasureTheory.Integrable
          (fun x : AddCircle (1 : ℝ) ↦
            ((θ.getD (2 * k) 0 : ℂ) / 2 + (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
                fourier (T := (1 : ℝ)) (k : ℤ) x +
              ((θ.getD (2 * k) 0 : ℂ) / 2 - (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
                fourier (T := (1 : ℝ)) (-(k : ℤ)) x)
          AddCircle.haarAddCircle := fun k _ ↦ by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    exact ((map_continuous (fourier (T := (1 : ℝ)) (k : ℤ))).const_mul _).add
      ((map_continuous (fourier (T := (1 : ℝ)) (-(k : ℤ)))).const_mul _)
  have hint_sum :
      MeasureTheory.Integrable
        (∑ k ∈ Finset.Icc 1 (θ.length / 2),
          (fun x : AddCircle (1 : ℝ) ↦
            ((θ.getD (2 * k) 0 : ℂ) / 2 + (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
                fourier (T := (1 : ℝ)) (k : ℤ) x +
              ((θ.getD (2 * k) 0 : ℂ) / 2 - (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
                fourier (T := (1 : ℝ)) (-(k : ℤ)) x))
        AddCircle.haarAddCircle :=
    MeasureTheory.integrable_finsetSum' _ hint_term
  rw [hfun, fourierCoeff.add hint_const hint_sum, Pi.add_apply,
    fourierCoeff.const_mul, fourierCoeff_fourier (T := (1 : ℝ)) (0 : ℤ),
    fourierCoeff.sum _ _ hint_term, Finset.sum_apply]
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at hn
  simp only [hn0, ne_eq, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_le : k ≤ θ.length / 2 := (Finset.mem_Icc.mp hk).2
  have hk_lt : k < n.natAbs := lt_of_le_of_lt hk_le hn
  have hnk : n ≠ (k : ℤ) := by
    intro h
    subst h
    simp at hk_lt
  have hnnegk : n ≠ -(k : ℤ) := by
    intro h
    subst h
    simp at hk_lt
  have hint1 :
      MeasureTheory.Integrable
        (fun x : AddCircle (1 : ℝ) ↦
          ((θ.getD (2 * k) 0 : ℂ) / 2 + (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
            fourier (T := (1 : ℝ)) (k : ℤ) x)
        AddCircle.haarAddCircle :=
    ((map_continuous (fourier (T := (1 : ℝ)) (k : ℤ))).const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint2 :
      MeasureTheory.Integrable
        (fun x : AddCircle (1 : ℝ) ↦
          ((θ.getD (2 * k) 0 : ℂ) / 2 - (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
            fourier (T := (1 : ℝ)) (-(k : ℤ)) x)
        AddCircle.haarAddCircle :=
    ((map_continuous (fourier (T := (1 : ℝ)) (-(k : ℤ)))).const_mul
      _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsplit :
      (fun x : AddCircle (1 : ℝ) ↦
        ((θ.getD (2 * k) 0 : ℂ) / 2 + (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
            fourier (T := (1 : ℝ)) (k : ℤ) x +
          ((θ.getD (2 * k) 0 : ℂ) / 2 - (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
            fourier (T := (1 : ℝ)) (-(k : ℤ)) x) =
        (fun x : AddCircle (1 : ℝ) ↦
          ((θ.getD (2 * k) 0 : ℂ) / 2 + (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
            fourier (T := (1 : ℝ)) (k : ℤ) x) +
        (fun x : AddCircle (1 : ℝ) ↦
          ((θ.getD (2 * k) 0 : ℂ) / 2 - (θ.getD (2 * k - 1) 0 : ℂ) / (2 * Complex.I)) *
            fourier (T := (1 : ℝ)) (-(k : ℤ)) x) := rfl
  rw [hsplit, fourierCoeff.add hint1 hint2, Pi.add_apply,
    fourierCoeff.const_mul, fourierCoeff_fourier (T := (1 : ℝ)) (k : ℤ),
    fourierCoeff.const_mul, fourierCoeff_fourier (T := (1 : ℝ)) (-(k : ℤ))]
  simp [hnk, hnnegk]

/-- **Toeplitz diagonal band-truncation theorem (`4_reduce_DoF.tex`, Section 4.1)**: when the
search dimension is $\dim\theta = 2K + 1$, the Fourier coefficients of $\ln a(\cdot; \theta)$
vanish for all $|n| > K$, activating only the main diagonal $\hat{a}(0)$ and its $K$ nearest
sub- and super-diagonals $\hat{a}(\pm 1), \dots, \hat{a}(\pm K)$. -/
theorem logConductivity1D_fourierCoeff_eq_zero_of_gt {K : ℕ} {θ : List ℝ}
    (hlen : θ.length = 2 * K + 1) {n : ℤ} (hn : K < n.natAbs) :
    fourierCoeff (T := (1 : ℝ))
      (fun x : AddCircle (1 : ℝ) ↦ (logConductivity1DCircle θ x : ℂ)) n = 0 := by
  apply logConductivity1D_fourierCoeff_eq_zero_of_length_div_two_lt
  have hdiv : θ.length / 2 = K := by omega
  rwa [hdiv]

/-! ### 2. 1D MSE Loss and Adaptive Fourier Series Gradient Descent (Algorithm 1) -/

/-- Mean-square error (MSE) data-misfit objective $L(\theta)$ for the 1D inverse conductivity
problem (`\eqref{eqn:loss1}` in `arXiv:2410.22822v1`):
$$L(\theta) = \frac{1}{M}\sum_{m=1}^{M} \bigl(u(t_m, s(t_m)) -
\mathtt{Extract}_{t_m, s(t_m)}(\mathbf{u}(t_m; a(\cdot; \theta)))\bigr)^2.$$ -/
def mseLoss1D {J M : ℕ} [NeZero J] (θ : List ℝ) (u₀ : Fin J → ℝ)
    (f : ℝ → Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ) (obs : Fin M → ℝ) : ℝ :=
  (1 / (M : ℝ)) *
    leastSquaresLoss1D (fun j ↦ conductivity1D θ (gridPoint1D J j)) u₀ f times sensor obs

/-- Pointwise evaluation of `mseLoss1D`. -/
@[simp]
theorem mseLoss1D_apply {J M : ℕ} [NeZero J] (θ : List ℝ) (u₀ : Fin J → ℝ)
    (f : ℝ → Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ) (obs : Fin M → ℝ) :
    mseLoss1D θ u₀ f times sensor obs =
      (1 / (M : ℝ)) *
        leastSquaresLoss1D (fun j ↦ conductivity1D θ (gridPoint1D J j)) u₀ f times sensor obs := by
  rfl

/-- Unapplied definitional equation for `mseLoss1D`. -/
theorem mseLoss1D_def {J M : ℕ} [NeZero J] (θ : List ℝ) (u₀ : Fin J → ℝ)
    (f : ℝ → Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ) (obs : Fin M → ℝ) :
    mseLoss1D θ u₀ f times sensor obs =
      (1 / (M : ℝ)) *
        leastSquaresLoss1D (fun j ↦ conductivity1D θ (gridPoint1D J j)) u₀ f times sensor obs := by
  rfl

/-- Non-negativity of the 1D MSE loss `mseLoss1D`. -/
theorem mseLoss1D_nonneg {J M : ℕ} [NeZero J] (θ : List ℝ) (u₀ : Fin J → ℝ)
    (f : ℝ → Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ) (obs : Fin M → ℝ) :
    0 ≤ mseLoss1D θ u₀ f times sensor obs := by
  rw [mseLoss1D_apply]
  exact mul_nonneg (by positivity) (leastSquaresLoss1D_nonneg _ _ _ _ _ _)

/-- Single epoch update of Adaptive Fourier Series Gradient Descent (`AdaptiveFS-GD`, Algorithm 1
in `arXiv:2410.22822v1`): when $\|g\|_2^2 < \varepsilon$ and $\dim\theta \le 2N$, append a zero
coefficient to activate the next Fourier basis function; otherwise perform a steepest-descent
update $\theta \gets \theta - \gamma g$. -/
def adaptiveFSGDStep (gradFn : List ℝ → List ℝ) (N : ℕ) (γ ε : ℝ) (θ : List ℝ) : List ℝ :=
  let g := gradFn θ
  if (∑ i ∈ Finset.range θ.length, (g.getD i 0) ^ 2) < ε ∧ θ.length ≤ 2 * N then
    θ ++ [0]
  else
    List.ofFn fun i : Fin θ.length ↦ θ.getD i.val 0 - γ * g.getD i.val 0

/-- Adaptive Fourier Series Gradient Descent (`AdaptiveFS-GD`, Algorithm 1 in `arXiv:2410.22822v1`),
iterating `adaptiveFSGDStep` for `epochs` steps starting from $\theta^{(0)} = [0]$ with
$\dim\theta^{(0)} = 1$. -/
def adaptiveFSGD (gradFn : List ℝ → List ℝ) (N : ℕ) (γ ε : ℝ) : ℕ → List ℝ
  | 0 => [0]
  | epochs + 1 => adaptiveFSGDStep gradFn N γ ε (adaptiveFSGD gradFn N γ ε epochs)

/-- Base-case evaluation of `adaptiveFSGD` at `0` epochs. -/
@[simp]
theorem adaptiveFSGD_zero (gradFn : List ℝ → List ℝ) (N : ℕ) (γ ε : ℝ) :
    adaptiveFSGD gradFn N γ ε 0 = [0] := by
  unfold adaptiveFSGD
  rfl

/-- Step evaluation of `adaptiveFSGD` at `epochs + 1`. -/
@[simp]
theorem adaptiveFSGD_succ (gradFn : List ℝ → List ℝ) (N : ℕ) (γ ε : ℝ) (epochs : ℕ) :
    adaptiveFSGD gradFn N γ ε (epochs + 1) =
      adaptiveFSGDStep gradFn N γ ε (adaptiveFSGD gradFn N γ ε epochs) := by
  conv_lhs => unfold adaptiveFSGD

private lemma adaptiveFSGDStep_length_ge (gradFn : List ℝ → List ℝ) (N : ℕ) (γ ε : ℝ)
    (θ : List ℝ) :
    θ.length ≤ (adaptiveFSGDStep gradFn N γ ε θ).length := by
  unfold adaptiveFSGDStep
  dsimp only
  split_ifs <;> simp

private lemma adaptiveFSGDStep_length_le_succ (gradFn : List ℝ → List ℝ) (N : ℕ) (γ ε : ℝ)
    (θ : List ℝ) :
    (adaptiveFSGDStep gradFn N γ ε θ).length ≤ θ.length + 1 := by
  unfold adaptiveFSGDStep
  dsimp only
  split_ifs <;> simp

private lemma adaptiveFSGDStep_length_le_two_mul_add_one (gradFn : List ℝ → List ℝ) (N : ℕ)
    (γ ε : ℝ) {θ : List ℝ} (hθ : θ.length ≤ 2 * N + 1) :
    (adaptiveFSGDStep gradFn N γ ε θ).length ≤ 2 * N + 1 := by
  unfold adaptiveFSGDStep
  dsimp only
  split_ifs with h
  · simp only [List.length_append, List.length_singleton]
    omega
  · simp only [List.length_ofFn]
    exact hθ

/-- At every epoch of `adaptiveFSGD`, the parameter dimension $\dim\theta$ is at least $1$. -/
theorem adaptiveFSGD_length_pos (gradFn : List ℝ → List ℝ) (N : ℕ) (γ ε : ℝ) (epochs : ℕ) :
    1 ≤ (adaptiveFSGD gradFn N γ ε epochs).length := by
  induction epochs with
  | zero => simp
  | succ k ih =>
    rw [adaptiveFSGD_succ]
    exact ih.trans (adaptiveFSGDStep_length_ge gradFn N γ ε _)

/-- At every epoch of `adaptiveFSGD`, the parameter dimension obeys
$1 \le \dim\theta \le \min(1 + \mathrm{epochs}, 2N + 1)$. -/
theorem adaptiveFSGD_length_le (gradFn : List ℝ → List ℝ) (N : ℕ) (γ ε : ℝ) (epochs : ℕ) :
    (adaptiveFSGD gradFn N γ ε epochs).length ≤ min (1 + epochs) (2 * N + 1) := by
  induction epochs with
  | zero =>
    simp
  | succ k ih =>
    rw [adaptiveFSGD_succ]
    refine le_min ?_ ?_
    · have h1 : (adaptiveFSGD gradFn N γ ε k).length ≤ 1 + k :=
        ih.trans (min_le_left _ _)
      have h2 := adaptiveFSGDStep_length_le_succ gradFn N γ ε (adaptiveFSGD gradFn N γ ε k)
      omega
    · have h1 : (adaptiveFSGD gradFn N γ ε k).length ≤ 2 * N + 1 :=
        ih.trans (min_le_right _ _)
      exact adaptiveFSGDStep_length_le_two_mul_add_one gradFn N γ ε h1

/-- In the 1D experimental regime $N = 9$ (Section 5.1 of `arXiv:2410.22822v1`), Algorithm 1
maintains $\dim\theta \le 19$ across all epochs. -/
theorem adaptiveFSGD_length_le_nineteen (gradFn : List ℝ → List ℝ) (γ ε : ℝ) (epochs : ℕ) :
    (adaptiveFSGD gradFn 9 γ ε epochs).length ≤ 19 :=
  (adaptiveFSGD_length_le gradFn 9 γ ε epochs).trans (min_le_right _ _)

/-- Strict positivity $a(x; \theta^{(n)}) > 0$ of the reconstructed conductivity at every epoch
$n$ of Algorithm 1 (`adaptiveFSGD`). -/
theorem adaptiveFSGD_conductivity_pos (gradFn : List ℝ → List ℝ) (N : ℕ) (γ ε : ℝ) (epochs : ℕ)
    (x : ℝ) :
    0 < conductivity1D (adaptiveFSGD gradFn N γ ε epochs) x :=
  conductivity1D_pos _ x

/-! ### 3. 2D Pixel Log-Conductivity and Multi-Sensor MSE Loss -/

/-- Pixel-wise 2D thermal conductivity $a(x_i, y_j; \theta) = \exp(\theta_{i,j})$ on the
$J \times J$ periodic torus grid from Section 4.2 of `arXiv:2410.22822v1`. -/
def conductivity2D {J : ℕ} (θ : Fin J × Fin J → ℝ) (p : Fin J × Fin J) : ℝ :=
  Real.exp (θ p)

/-- Pointwise evaluation of `conductivity2D`. -/
@[simp]
theorem conductivity2D_apply {J : ℕ} (θ : Fin J × Fin J → ℝ) (p : Fin J × Fin J) :
    conductivity2D θ p = Real.exp (θ p) := by rfl

/-- Unapplied definitional equation for `conductivity2D`. -/
theorem conductivity2D_def {J : ℕ} (θ : Fin J × Fin J → ℝ) :
    conductivity2D θ = fun p ↦ Real.exp (θ p) := by rfl

/-- Strict positivity of the 2D pixel conductivity $a(x_i, y_j; \theta) > 0$. -/
theorem conductivity2D_pos {J : ℕ} (θ : Fin J × Fin J → ℝ) (p : Fin J × Fin J) :
    0 < conductivity2D θ p :=
  Real.exp_pos _

/-- Multi-sensor mean-square error (MSE) data-misfit objective $L(\theta)$ for the 2D inverse
conductivity problem (`\eqref{eqn:loss2}` in `arXiv:2410.22822v1`):
$$L(\theta) = \frac{1}{MK} \sum_{k=1}^{K} \sum_{m=1}^{M} \bigl(u(t_m, s_k(t_m)) -
\mathtt{Extract}_{t_m, s_k(t_m)}(\mathbf{U}(t_m; a(\cdot; \theta)))\bigr)^2.$$ -/
def mseLoss2D {J M K : ℕ} [NeZero J] (θ : Fin J × Fin J → ℝ)
    (u₀ : Fin J × Fin J → ℝ) (f : ℝ → Fin J × Fin J → ℝ) (times : Fin M → ℝ)
    (sensors : Fin K → ℝ → ℝ × ℝ) (obs : Fin K → Fin M → ℝ) : ℝ :=
  (1 / ((M * K : ℕ) : ℝ)) *
    ∑ k : Fin K, leastSquaresLoss2D (conductivity2D θ) u₀ f times (sensors k) (obs k)

/-- Pointwise evaluation of `mseLoss2D`. -/
@[simp]
theorem mseLoss2D_apply {J M K : ℕ} [NeZero J] (θ : Fin J × Fin J → ℝ)
    (u₀ : Fin J × Fin J → ℝ) (f : ℝ → Fin J × Fin J → ℝ) (times : Fin M → ℝ)
    (sensors : Fin K → ℝ → ℝ × ℝ) (obs : Fin K → Fin M → ℝ) :
    mseLoss2D θ u₀ f times sensors obs =
      (1 / ((M * K : ℕ) : ℝ)) *
        ∑ k : Fin K, leastSquaresLoss2D (conductivity2D θ) u₀ f times (sensors k) (obs k) := by
  rfl

/-- Unapplied definitional equation for `mseLoss2D`. -/
theorem mseLoss2D_def {J M K : ℕ} [NeZero J] (θ : Fin J × Fin J → ℝ)
    (u₀ : Fin J × Fin J → ℝ) (f : ℝ → Fin J × Fin J → ℝ) (times : Fin M → ℝ)
    (sensors : Fin K → ℝ → ℝ × ℝ) (obs : Fin K → Fin M → ℝ) :
    mseLoss2D θ u₀ f times sensors obs =
      (1 / ((M * K : ℕ) : ℝ)) *
        ∑ k : Fin K, leastSquaresLoss2D (conductivity2D θ) u₀ f times (sensors k) (obs k) := by
  rfl

/-- Non-negativity of the 2D multi-sensor MSE loss `mseLoss2D`. -/
theorem mseLoss2D_nonneg {J M K : ℕ} [NeZero J] (θ : Fin J × Fin J → ℝ)
    (u₀ : Fin J × Fin J → ℝ) (f : ℝ → Fin J × Fin J → ℝ) (times : Fin M → ℝ)
    (sensors : Fin K → ℝ → ℝ × ℝ) (obs : Fin K → Fin M → ℝ) :
    0 ≤ mseLoss2D θ u₀ f times sensors obs := by
  rw [mseLoss2D_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ leastSquaresLoss2D_nonneg _ _ _ _ _ _)

/-! ### 4. Relative Error Metrics and Analytical Benchmark Profiles -/

/-- Discrete relative $\ell^2$ reconstruction error
$\|a_{\mathrm{rec}} - a_{\mathrm{truth}}\|_2 / \|a_{\mathrm{truth}}\|_2$ in $\mathbb{R}^J$
(`\eqref{eqn:relative-error}` in `arXiv:2410.22822v1`). -/
def relativeError1D {J : ℕ} (aRec aTruth : Fin J → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin J, (aRec j - aTruth j) ^ 2) / Real.sqrt (∑ j : Fin J, (aTruth j) ^ 2)

/-- Pointwise evaluation of `relativeError1D`. -/
@[simp]
theorem relativeError1D_apply {J : ℕ} (aRec aTruth : Fin J → ℝ) :
    relativeError1D aRec aTruth =
      Real.sqrt (∑ j : Fin J, (aRec j - aTruth j) ^ 2) /
        Real.sqrt (∑ j : Fin J, (aTruth j) ^ 2) := by rfl

/-- Unapplied definitional equation for `relativeError1D`. -/
theorem relativeError1D_def {J : ℕ} (aRec aTruth : Fin J → ℝ) :
    relativeError1D aRec aTruth =
      Real.sqrt (∑ j : Fin J, (aRec j - aTruth j) ^ 2) /
        Real.sqrt (∑ j : Fin J, (aTruth j) ^ 2) := by rfl

/-- Non-negativity of the 1D relative error `relativeError1D`. -/
theorem relativeError1D_nonneg {J : ℕ} (aRec aTruth : Fin J → ℝ) :
    0 ≤ relativeError1D aRec aTruth :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Exact vanishing of `relativeError1D` when the reconstruction equals the ground truth. -/
theorem relativeError1D_self {J : ℕ} (a : Fin J → ℝ) :
    relativeError1D a a = 0 := by
  simp [relativeError1D_apply]

/-- Discrete relative Frobenius reconstruction error
$\|a_{\mathrm{rec}} - a_{\mathrm{truth}}\|_F / \|a_{\mathrm{truth}}\|_F$ on
$\mathbb{R}^{J \times J}$ (`\eqref{eqn:relative-error}` in `arXiv:2410.22822v1`). -/
def relativeError2D {J : ℕ} (aRec aTruth : Fin J × Fin J → ℝ) : ℝ :=
  Real.sqrt (∑ p : Fin J × Fin J, (aRec p - aTruth p) ^ 2) /
    Real.sqrt (∑ p : Fin J × Fin J, (aTruth p) ^ 2)

/-- Pointwise evaluation of `relativeError2D`. -/
@[simp]
theorem relativeError2D_apply {J : ℕ} (aRec aTruth : Fin J × Fin J → ℝ) :
    relativeError2D aRec aTruth =
      Real.sqrt (∑ p : Fin J × Fin J, (aRec p - aTruth p) ^ 2) /
        Real.sqrt (∑ p : Fin J × Fin J, (aTruth p) ^ 2) := by rfl

/-- Unapplied definitional equation for `relativeError2D`. -/
theorem relativeError2D_def {J : ℕ} (aRec aTruth : Fin J × Fin J → ℝ) :
    relativeError2D aRec aTruth =
      Real.sqrt (∑ p : Fin J × Fin J, (aRec p - aTruth p) ^ 2) /
        Real.sqrt (∑ p : Fin J × Fin J, (aTruth p) ^ 2) := by rfl

/-- Non-negativity of the 2D relative error `relativeError2D`. -/
theorem relativeError2D_nonneg {J : ℕ} (aRec aTruth : Fin J × Fin J → ℝ) :
    0 ≤ relativeError2D aRec aTruth :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Exact vanishing of `relativeError2D` when the reconstruction equals the ground truth. -/
theorem relativeError2D_self {J : ℕ} (a : Fin J × Fin J → ℝ) :
    relativeError2D a a = 0 := by
  simp [relativeError2D_apply]

/-- 1D Heaviside step test conductivity $a^{\texttt{Heaviside}}(x)$ from Section 5.1.1 of
`arXiv:2410.22822v1`, taking value $1/100$ on $[0, 1/2)$ and $2/100$ on $[1/2, 1)$. -/
def aHeaviside (x : ℝ) : ℝ :=
  (1 / 100) * if x < 1 / 2 then 1 else 2

/-- Pointwise evaluation of `aHeaviside`. -/
@[simp]
theorem aHeaviside_apply (x : ℝ) :
    aHeaviside x = (1 / 100) * if x < 1 / 2 then 1 else 2 := by rfl

/-- Unapplied definitional equation for `aHeaviside`. -/
theorem aHeaviside_def :
    aHeaviside = fun x ↦ (1 / 100) * if x < 1 / 2 then 1 else 2 := by rfl

/-- Range bounds $1/100 \le a^{\texttt{Heaviside}}(x) \le 2/100$ for all $x \in \mathbb{R}$. -/
theorem aHeaviside_mem_Icc (x : ℝ) :
    aHeaviside x ∈ Set.Icc (1 / 100) (2 / 100) := by
  rw [aHeaviside_apply]
  split_ifs <;> constructor <;> norm_num

/-- Exact jump amplitude $a^{\texttt{Heaviside}}(1/2) - a^{\texttt{Heaviside}}(x) = 1/100$ for
every $x < 1/2$. -/
theorem aHeaviside_jump {x : ℝ} (hx : x < 1 / 2) :
    aHeaviside (1 / 2) - aHeaviside x = 1 / 100 := by
  rw [aHeaviside_apply, aHeaviside_apply,
    ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
  norm_num

/-- Discontinuity of `aHeaviside` at the jump interface $x = 1/2$. -/
theorem not_continuousAt_aHeaviside_half : ¬ ContinuousAt aHeaviside (1 / 2) := by
  rw [Metric.continuousAt_iff]
  push Not
  refine ⟨1 / 200, by norm_num, fun δ hδ ↦ ?_⟩
  let x : ℝ := 1 / 2 - min (δ / 2) (1 / 4)
  have hmin_pos : 0 < min (δ / 2) (1 / 4) := lt_min (half_pos hδ) (by norm_num)
  have hmin_le : min (δ / 2) (1 / 4) ≤ δ / 2 := min_le_left _ _
  have hx_lt : x < 1 / 2 := by dsimp [x]; linarith
  refine ⟨x, ?_, ?_⟩
  · rw [Real.dist_eq]
    dsimp [x]
    rw [abs_of_neg (by linarith)]
    linarith
  · rw [Real.dist_eq, abs_sub_comm]
    have hjump := aHeaviside_jump hx_lt
    rw [hjump, abs_of_pos (by norm_num)]
    norm_num

/-- 1D 3-piece S-shaped piecewise-linear test conductivity $a^{\texttt{PieceLinear3S}}(x)$
from Section 5.1.1 of `arXiv:2410.22822v1`. -/
def aPieceLinear3S (x : ℝ) : ℝ :=
  (1 / 100) *
    if x < 1 / 3 then 2 - 3 * x
    else if x < 2 / 3 then 6 * x - 1
    else 5 - 3 * x

/-- Pointwise evaluation of `aPieceLinear3S`. -/
@[simp]
theorem aPieceLinear3S_apply (x : ℝ) :
    aPieceLinear3S x =
      (1 / 100) *
        if x < 1 / 3 then 2 - 3 * x
        else if x < 2 / 3 then 6 * x - 1
        else 5 - 3 * x := by rfl

/-- Unapplied definitional equation for `aPieceLinear3S`. -/
theorem aPieceLinear3S_def :
    aPieceLinear3S = fun x ↦
      (1 / 100) *
        if x < 1 / 3 then 2 - 3 * x
        else if x < 2 / 3 then 6 * x - 1
        else 5 - 3 * x := by rfl

/-- Range bounds $1/100 \le a^{\texttt{PieceLinear3S}}(x) \le 3/100$ on $[0, 1]$. -/
theorem aPieceLinear3S_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    aPieceLinear3S x ∈ Set.Icc (1 / 100) (3 / 100) := by
  rw [aPieceLinear3S_apply]
  split_ifs with h1 h2 <;> constructor <;> linarith [hx.1, hx.2]

/-- Periodic endpoint matching $a^{\texttt{PieceLinear3S}}(0) = a^{\texttt{PieceLinear3S}}(1)$. -/
theorem aPieceLinear3S_endpoint_eq : aPieceLinear3S 0 = aPieceLinear3S 1 := by
  rw [aPieceLinear3S_apply, aPieceLinear3S_apply]
  norm_num

/-- Global continuity of `aPieceLinear3S` on $\mathbb{R}$. -/
theorem continuous_aPieceLinear3S : Continuous aPieceLinear3S := by
  rw [aPieceLinear3S_def]
  refine continuous_const.mul
    (Continuous.if ?_ (by fun_prop) (Continuous.if ?_ (by fun_prop) (by fun_prop)))
  · intro x hx
    change x ∈ frontier (Set.Iio (1 / 3)) at hx
    rw [frontier_Iio, Set.mem_singleton_iff] at hx
    subst hx
    norm_num
  · intro x hx
    change x ∈ frontier (Set.Iio (2 / 3)) at hx
    rw [frontier_Iio, Set.mem_singleton_iff] at hx
    subst hx
    norm_num

/-- Continuity of `aPieceLinear3S` on the unit interval $[0, 1]$. -/
theorem continuousOn_aPieceLinear3S_Icc : ContinuousOn aPieceLinear3S (Set.Icc 0 1) :=
  continuous_aPieceLinear3S.continuousOn

/-- 1D 4-piece W-shaped piecewise-linear test conductivity $a^{\texttt{PieceLinear4W}}(x)$
from Section 5.1.1 of `arXiv:2410.22822v1`. -/
def aPieceLinear4W (x : ℝ) : ℝ :=
  (1 / 100) *
    if x < 1 / 4 then 2 - 4 * x
    else if x < 1 / 2 then 8 * x - 1
    else if x < 3 / 4 then 7 - 8 * x
    else 4 * x - 2

/-- Pointwise evaluation of `aPieceLinear4W`. -/
@[simp]
theorem aPieceLinear4W_apply (x : ℝ) :
    aPieceLinear4W x =
      (1 / 100) *
        if x < 1 / 4 then 2 - 4 * x
        else if x < 1 / 2 then 8 * x - 1
        else if x < 3 / 4 then 7 - 8 * x
        else 4 * x - 2 := by rfl

/-- Unapplied definitional equation for `aPieceLinear4W`. -/
theorem aPieceLinear4W_def :
    aPieceLinear4W = fun x ↦
      (1 / 100) *
        if x < 1 / 4 then 2 - 4 * x
        else if x < 1 / 2 then 8 * x - 1
        else if x < 3 / 4 then 7 - 8 * x
        else 4 * x - 2 := by rfl

/-- Range bounds $1/100 \le a^{\texttt{PieceLinear4W}}(x) \le 3/100$ on $[0, 1]$. -/
theorem aPieceLinear4W_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    aPieceLinear4W x ∈ Set.Icc (1 / 100) (3 / 100) := by
  rw [aPieceLinear4W_apply]
  split_ifs with h1 h2 h3 <;> constructor <;> linarith [hx.1, hx.2]

/-- Periodic endpoint matching $a^{\texttt{PieceLinear4W}}(0) = a^{\texttt{PieceLinear4W}}(1)$. -/
theorem aPieceLinear4W_endpoint_eq : aPieceLinear4W 0 = aPieceLinear4W 1 := by
  rw [aPieceLinear4W_apply, aPieceLinear4W_apply]
  norm_num

/-- Global continuity of `aPieceLinear4W` on $\mathbb{R}$. -/
theorem continuous_aPieceLinear4W : Continuous aPieceLinear4W := by
  rw [aPieceLinear4W_def]
  refine continuous_const.mul
    (Continuous.if ?_ (by fun_prop)
      (Continuous.if ?_ (by fun_prop)
        (Continuous.if ?_ (by fun_prop) (by fun_prop))))
  · intro x hx
    change x ∈ frontier (Set.Iio (1 / 4)) at hx
    rw [frontier_Iio, Set.mem_singleton_iff] at hx
    subst hx
    norm_num
  · intro x hx
    change x ∈ frontier (Set.Iio (1 / 2)) at hx
    rw [frontier_Iio, Set.mem_singleton_iff] at hx
    subst hx
    norm_num
  · intro x hx
    change x ∈ frontier (Set.Iio (3 / 4)) at hx
    rw [frontier_Iio, Set.mem_singleton_iff] at hx
    subst hx
    norm_num

/-- Continuity of `aPieceLinear4W` on the unit interval $[0, 1]$. -/
theorem continuousOn_aPieceLinear4W_Icc : ContinuousOn aPieceLinear4W (Set.Icc 0 1) :=
  continuous_aPieceLinear4W.continuousOn

/-- Affine pixel-to-conductivity scaling map $a(x_i, y_j) = (p(i, j) + 1) / 100$ mapping
grayscale pixel intensities $p \in [0, 1]$ into $[1/100, 2/100]$ (Section 5.2 of
`arXiv:2410.22822v1`). -/
def mnistToConductivity (p : ℝ) : ℝ :=
  (p + 1) / 100

/-- Pointwise evaluation of `mnistToConductivity`. -/
@[simp]
theorem mnistToConductivity_apply (p : ℝ) :
    mnistToConductivity p = (p + 1) / 100 := by rfl

/-- Unapplied definitional equation for `mnistToConductivity`. -/
theorem mnistToConductivity_def :
    mnistToConductivity = fun p ↦ (p + 1) / 100 := by rfl

/-- Background pixels ($p = 0$) map to conductivity $1/100$. -/
theorem mnistToConductivity_zero : mnistToConductivity 0 = 1 / 100 := by
  rw [mnistToConductivity_apply]
  norm_num

/-- Foreground digit pixels ($p = 1$) map to conductivity $2/100$. -/
theorem mnistToConductivity_one : mnistToConductivity 1 = 2 / 100 := by
  rw [mnistToConductivity_apply]
  norm_num

/-- Any grayscale intensity $p \in [0, 1]$ is mapped by `mnistToConductivity` into the target
conductivity interval $[1/100, 2/100]$. -/
theorem mnistToConductivity_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    mnistToConductivity p ∈ Set.Icc (1 / 100) (2 / 100) := by
  rw [mnistToConductivity_apply]
  constructor <;> linarith [hp.1, hp.2]

/-- Entrywise MNIST image-to-conductivity conversion $a(x_i, y_j) = (p(i, j) + 1) / 100$ on a
$J \times J$ pixel grid. -/
def mnistImageToConductivity {J : ℕ} (img : Fin J × Fin J → ℝ) (q : Fin J × Fin J) : ℝ :=
  mnistToConductivity (img q)

/-- Pointwise evaluation of `mnistImageToConductivity`. -/
@[simp]
theorem mnistImageToConductivity_apply {J : ℕ} (img : Fin J × Fin J → ℝ) (q : Fin J × Fin J) :
    mnistImageToConductivity img q = mnistToConductivity (img q) := by rfl

/-- Unapplied definitional equation for `mnistImageToConductivity`. -/
theorem mnistImageToConductivity_def {J : ℕ} (img : Fin J × Fin J → ℝ) :
    mnistImageToConductivity img = fun q ↦ mnistToConductivity (img q) := by rfl

/-- Every pixel of a $[0, 1]$-valued grayscale image maps into $[1/100, 2/100]$ under
`mnistImageToConductivity`. -/
theorem mnistImageToConductivity_mem_Icc {J : ℕ} {img : Fin J × Fin J → ℝ}
    (himg : ∀ q : Fin J × Fin J, img q ∈ Set.Icc 0 1) (q : Fin J × Fin J) :
    mnistImageToConductivity img q ∈ Set.Icc (1 / 100) (2 / 100) :=
  mnistToConductivity_mem_Icc (himg q)

end Papers.arxiv_2410_22822
