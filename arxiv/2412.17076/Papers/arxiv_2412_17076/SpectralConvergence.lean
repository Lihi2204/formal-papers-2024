module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aymard, "Oscillating Turing
   patterns, chaos and strange attractors in a reaction-diffusion system augmented with self-
   and cross-diffusion terms", arXiv:2412.17076, https://arxiv.org/abs/2412.17076. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2412_17076.Model

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Fourier Spatial Approximation, Spectral Convergence, and Aliasing Analysis

This module formalizes Section 2.2.1 (`Spatial approximation`) of `arXiv:2412.17076`:
continuous and discrete Fourier representations on periodic domains, the Fourier-space
second-derivative and equilibrium identities (`\label{FS}`, `\label{Fc}`, `\label{FT_EDP}`),
discrete collocation aliasing via roots-of-unity orthogonality, Parseval orthogonality of
interpolation, aliasing, and truncation errors, the sharp Sobolev truncation bound
(repairing Proposition 1, `\label{convergence}`), and an explicit smooth trigonometric
equilibrium counterexample showing that aliasing need not vanish and that the literal
Proposition 1 bound fails for $N = 4$, $m = 0$.

## Main declarations

- `waveNumber`, `fourier_coe_apply_domain`, `fourierCoeffOn_domain_eq_integral`,
  `hasSum_fourierSeries_twoPi`: wave numbers $k_m = \pi m / L_x$, Fourier coefficients
  (`\label{Fc}`), and Fourier series synthesis (`\label{FS}`).
- `fourierCoeffOn_deriv_twoPi`, `fourierCoeffOn_secondDeriv_twoPi`,
  `fourierCoeffOn_equilibrium_twoPi`: Fourier-space differentiation (`\label{FT_EDP}`) and the
  equilibrium identity $k^2 \hat{\mu}_k = \hat{R}_k$.
- `discreteFourierCoeff`, `roots_of_unity_orthogonality`, `discreteFourierCoeff_eq_tsum_alias`,
  `fourierCoeff_sub_discreteFourierCoeff_eq_tsum`: collocation DFT and exact Poisson aliasing sum.
- `sobolevNormSq`, `fourierInterp`, `aliasingError`, `truncationError`,
  `integral_norm_sq_sub_fourierInterp_eq_add`: periodic $H^m$ norm squared and $L^2$
  orthogonality decomposition of the interpolation error.
- `tsum_tail_fourierCoeff_sq_le`, `integral_norm_sq_sub_fourierInterp_fullCutoff_le`,
  `integral_norm_sq_sub_fourierInterp_halfCutoff_le`: sharp $H^m$ spectral convergence bounds.
- `counterexampleParams`, `counterexample_isPeriodicClassicalSolution`,
  `counterexample_proposition1_violated`: explicit equilibrium $(u_1, u_2) = (\cos(3x), 0)$
  refuting literal Proposition 1 (`\label{convergence}`) and line 286.

## Source correspondence

- `spectral.tex` (`arXiv:2412.17076`, Section 2.2.1, equations
  `\label{FS}`, `\label{Fc}`, `\label{FT_EDP}`, `\label{eq}`, Proposition 1, Eq. (14)
  `\label{convergence}`).

## Formalization notes

- Proposition 1 and Eq. (14) (`\label{convergence}`), together with line 286 of `spectral.tex`,
  omit the aliasing error $A_N(\mu_i)$ (claiming it vanishes for large $N$) and use the
  denominator $(1 + N^2)^m N^4$ under the half-grid cutoff $|k| \le N/2$. The theorem
  `counterexample_proposition1_violated` at $N = 4, m = 0$ on $(u_1, u_2) = (\cos(3x), 0)$
  shows that $A_4(\mu_1) \ne 0$ and $\|\mu_1 - P_4(\mu_1)\|_{L^2}^2 = 1 > 81/512$, refuting
  the literal bound when $u_i$ may vary with $N$ or when aliasing is nonzero (rather than
  refuting the asymptotic $N \to \infty$ statement for a fixed equilibrium).
-/

public section

namespace Papers.arxiv_2412_17076

open AddCircle Complex MeasureTheory Set
open scoped Interval

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### Continuous Fourier Series and Wave Numbers (`\label{FS}`, `\label{Fc}`) -/

/-- Physical wave number $k_m = 2 \pi f_m = \pi m / L_x$ associated with mode $m \in \mathbb{Z}$
on $\Omega = [-L_x, L_x]$. -/
noncomputable def waveNumber (p : ModelParams) (m : ℤ) : ℝ :=
  Real.pi * (m : ℝ) / p.Lx

/-- Evaluation of the `AddCircle (2 * p.Lx)` Fourier basis character at $x \in \mathbb{R}$ in
terms of the wave number $k_m = \pi m / L_x$. -/
theorem fourier_coe_apply_domain (p : ModelParams) (m : ℤ) (x : ℝ) :
    @fourier (2 * p.Lx) m (x : AddCircle (2 * p.Lx)) =
      Complex.exp (Complex.I * (waveNumber p m : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  unfold waveNumber
  push_cast
  have hLx : (p.Lx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hLx.ne'
  field_simp [hLx]

/-- Evaluation of the `AddCircle (2 * Real.pi)` Fourier basis character at $x \in \mathbb{R}$. -/
theorem fourier_coe_apply_twoPi (k : ℤ) (x : ℝ) :
    @fourier (2 * Real.pi) k (x : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp [hpi]

/-- Integral representation (`\label{Fc}`) of Fourier coefficients on $\Omega = [-L_x, L_x]$
with wave number $k_m = \pi m / L_x$. -/
theorem fourierCoeffOn_domain_eq_integral (p : ModelParams) (f : ℝ → ℂ) (m : ℤ) :
    fourierCoeffOn (by linarith [p.hLx] : -p.Lx < p.Lx) f m =
      (1 / (2 * (p.Lx : ℂ))) *
        ∫ x in (-p.Lx)..p.Lx, Complex.exp (-Complex.I * (waveNumber p m : ℂ) * (x : ℂ)) * f x := by
  have hlen : p.Lx - -p.Lx = 2 * p.Lx := by ring
  have hcongr :
      (∫ x in (-p.Lx)..p.Lx, (fourier (-m)) (x : AddCircle (p.Lx - -p.Lx)) * f x) =
        ∫ x in (-p.Lx)..p.Lx,
          Complex.exp (-Complex.I * (waveNumber p m : ℂ) * (x : ℂ)) * f x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have h1 :
        (fourier (-m)) (x : AddCircle (p.Lx - -p.Lx)) =
          @fourier (2 * p.Lx) (-m) (x : AddCircle (2 * p.Lx)) := by
      rw [hlen]
    rw [h1, fourier_coe_apply_domain]
    congr 2
    unfold waveNumber
    push_cast
    ring
  simp only [fourierCoeffOn_eq_integral, smul_eq_mul, hcongr, hlen, Complex.real_smul]
  push_cast
  rfl

/-- Pointwise Fourier series synthesis (`\label{FS}`) on `AddCircle (2 * Real.pi)` for continuous
functions with summable Fourier coefficients. -/
theorem hasSum_fourierSeries_twoPi {f : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : Summable (fourierCoeff f)) (x : AddCircle (2 * Real.pi)) :
    HasSum (fun k : ℤ ↦ fourierCoeff f k * fourier k x) (f x) := by
  simpa [smul_eq_mul] using has_pointwise_sum_fourier_series_of_summable hf x

/-! ### Fourier-Space Differential and Equilibrium Identities (`\label{FT_EDP}`, `\label{eq}`) -/

private lemma periodic_deriv_twoPi {f : ℝ → ℂ} (hper : ∀ x, f (x + 2 * Real.pi) = f x) :
    ∀ x, deriv f (x + 2 * Real.pi) = deriv f x := by
  intro x
  have hshift : (fun y ↦ f (y + 2 * Real.pi)) = f := funext hper
  have hcomp : deriv (fun y ↦ f (y + 2 * Real.pi)) x = deriv f (x + 2 * Real.pi) :=
    deriv_comp_add_const f (2 * Real.pi) x
  rw [hshift] at hcomp
  exact hcomp.symm

/-- First-derivative identity in Fourier space on $[0, 2\pi]$ for $2\pi$-periodic functions. -/
theorem fourierCoeffOn_deriv_twoPi {f : ℝ → ℂ} (hper : ∀ x, f (x + 2 * Real.pi) = f x)
    (hf : ∀ x ∈ uIcc 0 (2 * Real.pi), HasDerivAt f (deriv f x) x)
    (hf' : IntervalIntegrable (deriv f) volume 0 (2 * Real.pi)) (k : ℤ) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) (deriv f) k =
      Complex.I * (k : ℂ) *
        fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f k := by
  have hbnd : f (2 * Real.pi) - f 0 = 0 := by
    have := hper 0
    rw [zero_add] at this
    rw [this, sub_self]
  by_cases hk : k = 0
  · subst hk
    simp only [fourierCoeffOn_eq_integral, smul_eq_mul]
    have hftc : ∫ x in (0 : ℝ)..(2 * Real.pi), deriv f x = f (2 * Real.pi) - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hf hf'
    have hcongr :
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          fourier (-(0 : ℤ)) (x : AddCircle (2 * Real.pi - 0)) * deriv f x) =
          ∫ x in (0 : ℝ)..(2 * Real.pi), deriv f x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp
    rw [hcongr, hftc, hbnd]
    simp
  · have hibp := fourierCoeffOn_of_hasDerivAt
      (by positivity : (0 : ℝ) < 2 * Real.pi) (f := f) (f' := deriv f) (n := k) hk hf hf'
    simp only [hbnd, mul_zero, zero_sub, sub_zero, ofReal_zero] at hibp
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [hibp]
    push_cast
    field_simp [hpi, hkC, hI]

/-- Second-derivative Fourier identity (`\label{FT_EDP}`): for a $2\pi$-periodic $C^2$ function
$f : \mathbb{R} \to \mathbb{C}$, $\widehat{f''}_k = -k^2 \hat{f}_k$. -/
theorem fourierCoeffOn_secondDeriv_twoPi {f : ℝ → ℂ} (hper : ∀ x, f (x + 2 * Real.pi) = f x)
    (hf1 : ∀ x ∈ uIcc 0 (2 * Real.pi), HasDerivAt f (deriv f x) x)
    (hf2 : ∀ x ∈ uIcc 0 (2 * Real.pi), HasDerivAt (deriv f) (deriv (deriv f) x) x)
    (hf' : IntervalIntegrable (deriv f) volume 0 (2 * Real.pi))
    (hf'' : IntervalIntegrable (deriv (deriv f)) volume 0 (2 * Real.pi)) (k : ℤ) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) (deriv (deriv f)) k =
      -((k : ℂ) ^ 2) * fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f k := by
  rw [fourierCoeffOn_deriv_twoPi (periodic_deriv_twoPi hper) hf2 hf'' k,
    fourierCoeffOn_deriv_twoPi hper hf1 hf' k]
  calc
    Complex.I * (k : ℂ) *
        (Complex.I * (k : ℂ) * fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f k) =
        (Complex.I ^ 2) * ((k : ℂ) ^ 2) *
          fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f k := by ring
    _ = -((k : ℂ) ^ 2) * fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f k := by
        rw [Complex.I_sq]
        ring

/-- Equilibrium identity (`\label{eq}`) in Fourier space: $-\partial_{xx} \mu = R$ implies
$k^2 \hat{\mu}_k = \hat{R}_k$ for every mode $k \in \mathbb{Z}$. -/
theorem fourierCoeffOn_equilibrium_twoPi {μ R : ℝ → ℂ}
    (hper : ∀ x, μ (x + 2 * Real.pi) = μ x)
    (hμ1 : ∀ x ∈ uIcc 0 (2 * Real.pi), HasDerivAt μ (deriv μ x) x)
    (hμ2 : ∀ x ∈ uIcc 0 (2 * Real.pi), HasDerivAt (deriv μ) (deriv (deriv μ) x) x)
    (hμ' : IntervalIntegrable (deriv μ) volume 0 (2 * Real.pi))
    (hμ'' : IntervalIntegrable (deriv (deriv μ)) volume 0 (2 * Real.pi))
    (heq : ∀ x ∈ uIcc 0 (2 * Real.pi), -deriv (deriv μ) x = R x) (k : ℤ) :
    (k : ℂ) ^ 2 * fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) μ k =
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) R k := by
  have h2 := fourierCoeffOn_secondDeriv_twoPi hper hμ1 hμ2 hμ' hμ'' k
  have hcongr :
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) R k =
        fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
          (fun x ↦ -deriv (deriv μ) x) k := by
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    congr 1
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [heq x hx]
  have hneg :
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
        (fun x ↦ -deriv (deriv μ) x) k =
        -fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) (deriv (deriv μ)) k := by
    simpa [neg_one_mul] using
      fourierCoeffOn.const_mul (deriv (deriv μ)) (-1 : ℂ) k
        (by positivity : (0 : ℝ) < 2 * Real.pi)
  rw [hcongr, hneg, h2]
  ring

/-! ### Discrete Collocation DFT and Exact Aliasing Formula -/

/-- Uniform $N$-point collocation node $x_j = 2 \pi j / N$ on `AddCircle (2 * Real.pi)`. -/
noncomputable def collocationPoint (N j : ℕ) : AddCircle (2 * Real.pi) :=
  ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi))

/-- Discrete Fourier transform $\tilde{f}_k = \frac{1}{N} \sum_{j=0}^{N-1} f(x_j) e^{-i k x_j}$
on the uniform $N$-point collocation grid of `AddCircle (2 * Real.pi)`. -/
noncomputable def discreteFourierCoeff (N : ℕ) (f : AddCircle (2 * Real.pi) → ℂ) (k : ℤ) : ℂ :=
  (1 / (N : ℂ)) * ∑ j ∈ Finset.range N,
    f (collocationPoint N j) * fourier (-k) (collocationPoint N j)

/-- Discrete orthogonality of roots of unity:
$\frac{1}{N} \sum_{j=0}^{N-1} \exp(i m \cdot 2\pi j / N) = 1$ if $N \mid m$ and $0$ otherwise. -/
theorem roots_of_unity_orthogonality {N : ℕ} (hN : 0 < N) (m : ℤ) :
    (1 / (N : ℂ)) * ∑ j ∈ Finset.range N,
      Complex.exp (Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ) * (j : ℂ) / (N : ℂ))) =
      if (N : ℤ) ∣ m then 1 else 0 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (N : ℂ))
  have hterm : ∀ j : ℕ,
      Complex.exp (Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ) * (j : ℂ) / (N : ℂ))) = ζ ^ j := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hζ1 : ζ = 1 := by
      have harg :
          2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) * q : ℤ) / (N : ℂ) =
            (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hNC]
      dsimp only [ζ]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1, hNC]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_pos.ne']
      have hmul : (m : ℂ) = ((N : ℤ) * q : ℤ) := by
        have hq' := congrArg (fun z ↦ z * (N : ℂ)) hq
        rw [div_mul_cancel₀ _ hNC] at hq'
        have hfac :
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) =
              (2 * (Real.pi : ℂ) * Complex.I) * ((q : ℂ) * (N : ℂ)) := by
          calc
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) =
                2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by ring
            _ = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := hq'
            _ = (2 * (Real.pi : ℂ) * Complex.I) * ((q : ℂ) * (N : ℂ)) := by ring
        have hcancel := mul_left_cancel₀ h2piI hfac
        push_cast
        calc
          (m : ℂ) = (q : ℂ) * (N : ℂ) := hcancel
          _ = (N : ℂ) * (q : ℂ) := mul_comm _ _
      exact hdvd ⟨q, Int.cast_injective hmul⟩
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg :
          (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (N : ℂ)) =
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hNC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hgeom := geom_sum_mul ζ N
    rw [hζN, sub_self] at hgeom
    have hsum0 : ∑ j ∈ Finset.range N, ζ ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
    rw [hsum0, mul_zero]

/-- Discrete Fourier transform of a pure Fourier monomial `fourier n`. -/
theorem discreteFourierCoeff_fourier {N : ℕ} (hN : 0 < N) (n k : ℤ) :
    discreteFourierCoeff N (fourier n) k = if (N : ℤ) ∣ n - k then 1 else 0 := by
  unfold discreteFourierCoeff collocationPoint
  have hterm : ∀ j ∈ Finset.range N,
      @fourier (2 * Real.pi) n ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi)) *
        fourier (-k) ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi)) =
        Complex.exp (Complex.I * ((n - k : ℤ) : ℂ) *
          (2 * (Real.pi : ℂ) * (j : ℂ) / (N : ℂ))) := by
    intro j _
    rw [← fourier_add, fourier_coe_apply_twoPi]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm]
  exact roots_of_unity_orthogonality hN (n - k)

private def aliasSubEquiv {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ℤ ≃ {n : ℤ // (N : ℤ) ∣ n - k} where
  toFun q := ⟨k + q * (N : ℤ), ⟨q, by ring⟩⟩
  invFun n := (n.1 - k) / (N : ℤ)
  left_inv q := by
    dsimp only
    have hNC : (N : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hN.ne'
    have hsub : k + q * (N : ℤ) - k = q * (N : ℤ) := by ring
    rw [hsub, Int.mul_ediv_cancel _ hNC]
  right_inv n := by
    ext
    rcases n.2 with ⟨q, hq⟩
    have hNC : (N : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hN.ne'
    dsimp only
    rw [hq, Int.mul_ediv_cancel_left _ hNC]
    linarith

/-- Exact Poisson aliasing summation formula: for an absolutely summable Fourier series
$f(x) = \sum_{n \in \mathbb{Z}} c_n e^{i n x}$, the collocation DFT satisfies
$\tilde{f}_k = \sum_{q \in \mathbb{Z}} c_{k + q N}$. -/
theorem discreteFourierCoeff_eq_tsum_alias {N : ℕ} (hN : 0 < N)
    {f : AddCircle (2 * Real.pi) → ℂ} {c : ℤ → ℂ}
    (hc : Summable (fun n : ℤ ↦ ‖c n‖))
    (hf : ∀ x : AddCircle (2 * Real.pi), f x = ∑' n : ℤ, c n * fourier n x)
    (k : ℤ) :
    discreteFourierCoeff N f k = ∑' q : ℤ, c (k + q * (N : ℤ)) := by
  have hhas : ∀ x : AddCircle (2 * Real.pi), HasSum (fun n : ℤ ↦ c n * fourier n x) (f x) := by
    intro x
    rw [hf x]
    refine (Summable.of_norm ?_).hasSum
    simpa [norm_mul, fourier_apply, Circle.norm_coe] using hc
  have hcolloc : ∀ j : ℕ,
      HasSum (fun n : ℤ ↦
        c n * (fourier n (collocationPoint N j) * fourier (-k) (collocationPoint N j)))
        (f (collocationPoint N j) * fourier (-k) (collocationPoint N j)) := fun j ↦ by
    simpa [mul_assoc] using
      (hhas (collocationPoint N j)).mul_right (fourier (-k) (collocationPoint N j))
  have hdft :
      HasSum (fun n : ℤ ↦ c n * discreteFourierCoeff N (fourier n) k)
        (discreteFourierCoeff N f k) := by
    refine ((hasSum_sum fun j _ ↦ hcolloc j).mul_left (1 / (N : ℂ))).congr_fun fun n ↦ ?_
    unfold discreteFourierCoeff
    rw [← Finset.mul_sum]
    ring
  have hrewrite :
      (fun n : ℤ ↦ c n * discreteFourierCoeff N (fourier n) k) =
        {n : ℤ | (N : ℤ) ∣ n - k}.indicator c := by
    ext n
    rw [discreteFourierCoeff_fourier hN n k]
    by_cases hdvd : (N : ℤ) ∣ n - k
    · simp [hdvd]
    · simp [hdvd]
  have hsum_eq :
      (∑' n : ℤ, {n : ℤ | (N : ℤ) ∣ n - k}.indicator c n) =
        ∑' q : ℤ, c (k + q * (N : ℤ)) := by
    rw [← tsum_subtype (s := {n : ℤ | (N : ℤ) ∣ n - k}) (f := c)]
    exact ((aliasSubEquiv hN k).tsum_eq (fun n : {n : ℤ // (N : ℤ) ∣ n - k} ↦ c n.1)).symm
  exact hdft.tsum_eq.symm.trans ((congrArg (tsum : (ℤ → ℂ) → ℂ) hrewrite).trans hsum_eq)

/-- Exact aliasing error expansion:
$\hat{f}_k - \tilde{f}_k = -\sum_{q \in \mathbb{Z},\, q \ne 0} \hat{f}_{k + q N}$. -/
theorem fourierCoeff_sub_discreteFourierCoeff_eq_tsum {N : ℕ} (hN : 0 < N)
    {f : AddCircle (2 * Real.pi) → ℂ}
    (hf_sum : Summable (fun n : ℤ ↦ ‖fourierCoeff f n‖))
    (hf : ∀ x : AddCircle (2 * Real.pi),
      f x = ∑' n : ℤ, fourierCoeff f n * fourier n x)
    (k : ℤ) :
    fourierCoeff f k - discreteFourierCoeff N f k =
      -∑' q : {q : ℤ // q ≠ 0}, fourierCoeff f (k + q.1 * (N : ℤ)) := by
  rw [discreteFourierCoeff_eq_tsum_alias hN hf_sum hf k]
  have hcomp : Summable (fun q : ℤ ↦ fourierCoeff f (k + q * (N : ℤ))) :=
    (Summable.of_norm hf_sum).comp_injective fun q1 q2 hq ↦ by
      have hNC : (N : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hN.ne'
      exact mul_right_cancel₀ hNC (add_left_cancel hq)
  have hsplit := hcomp.tsum_eq_add_tsum_ite (0 : ℤ)
  simp only [zero_mul, add_zero] at hsplit
  have hsub :
      (∑' q : ℤ, if q = 0 then (0 : ℂ) else fourierCoeff f (k + q * (N : ℤ))) =
        ∑' q : {q : ℤ // q ≠ 0}, fourierCoeff f (k + q.1 * (N : ℤ)) := by
    have h1 :
        (∑' q : ℤ, if q = 0 then (0 : ℂ) else fourierCoeff f (k + q * (N : ℤ))) =
          ∑' q : ℤ, {q : ℤ | q ≠ 0}.indicator (fun q ↦ fourierCoeff f (k + q * (N : ℤ))) q := by
      refine tsum_congr fun q ↦ ?_
      by_cases hq : q = 0
      · subst hq
        simp
      · simp [hq]
    rw [h1, ← tsum_subtype (s := {q : ℤ | q ≠ 0}) (f := fun q ↦ fourierCoeff f (k + q * (N : ℤ)))]
    rfl
  rw [hsplit, hsub]
  ring

/-! ### Periodic Sobolev $H^m$ Norm and $L^2$ Orthogonality Decomposition (`line 272`) -/

/-- Periodic Sobolev $H^m$ norm squared on `AddCircle (2 * Real.pi)`:
$\|f\|_{H^m}^2 = \sum_{k \in \mathbb{Z}} (1 + k^2)^m |\hat{f}_k|^2$. -/
noncomputable def sobolevNormSq (m : ℕ) (f : AddCircle (2 * Real.pi) → ℂ) : ℝ :=
  ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ m * ‖fourierCoeff f k‖ ^ 2

/-- Membership in the periodic Sobolev space $H^m(\mathbb{T})$. -/
def IsInSobolev (m : ℕ) (f : AddCircle (2 * Real.pi) → ℂ) : Prop :=
  MemLp f 2 haarAddCircle ∧
    Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ m * ‖fourierCoeff f k‖ ^ 2)

private lemma integral_norm_sq_eq_tsum_fourierCoeff {g : AddCircle (2 * Real.pi) → ℂ}
    (hg : MemLp g 2 haarAddCircle) :
    (∫ x : AddCircle (2 * Real.pi), ‖g x‖ ^ 2 ∂haarAddCircle) =
      ∑' n : ℤ, ‖fourierCoeff g n‖ ^ 2 := by
  have hint :
      (∫ x : AddCircle (2 * Real.pi), ‖g x‖ ^ 2 ∂haarAddCircle) =
        ∫ x : AddCircle (2 * Real.pi), ‖(hg.toLp g) x‖ ^ 2 ∂haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    simp [hx]
  rw [hint, ← tsum_sq_fourierCoeff (hg.toLp g)]
  refine tsum_congr fun n ↦ ?_
  rw [congrFun (fourierCoeff_congr_ae hg.coeFn_toLp) n]

/-- For $m = 0$, the Sobolev norm squared coincides with the normalized $L^2$ norm squared by
Parseval's identity. -/
theorem sobolevNormSq_zero_eq_integral_norm_sq {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : MemLp f 2 haarAddCircle) :
    sobolevNormSq 0 f = ∫ x : AddCircle (2 * Real.pi), ‖f x‖ ^ 2 ∂haarAddCircle := by
  unfold sobolevNormSq
  simp only [pow_zero, one_mul]
  exact (integral_norm_sq_eq_tsum_fourierCoeff hf).symm

/-- Fourier collocation interpolation polynomial
$P_N(f)(x) = \sum_{|k| \le M} \tilde{f}_k e^{ikx}$. -/
noncomputable def fourierInterp (N M : ℕ) (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) : ℂ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), discreteFourierCoeff N f k * fourier k x

/-- Aliasing error $A_N(f)(x) = \sum_{|k| \le M} (\hat{f}_k - \tilde{f}_k) e^{ikx}$. -/
noncomputable def aliasingError (N M : ℕ) (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) : ℂ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    (fourierCoeff f k - discreteFourierCoeff N f k) * fourier k x

/-- Fourier truncation tail $T_M(f)(x) = f(x) - \sum_{|k| \le M} \hat{f}_k e^{ikx}$. -/
noncomputable def truncationError (M : ℕ) (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) : ℂ :=
  f x - ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fourierCoeff f k * fourier k x

/-- Exact pointwise decomposition $f - P_N(f) = A_N(f) + T_M(f)$. -/
theorem sub_fourierInterp_eq_aliasingError_add_truncationError (N M : ℕ)
    (f : AddCircle (2 * Real.pi) → ℂ) (x : AddCircle (2 * Real.pi)) :
    f x - fourierInterp N M f x = aliasingError N M f x + truncationError M f x := by
  simp only [fourierInterp, aliasingError, truncationError, sub_mul, Finset.sum_sub_distrib]
  ring

private lemma mem_Icc_iff_abs_le (M : ℕ) (n : ℤ) :
    n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ↔ |n| ≤ (M : ℤ) := by
  simp [Finset.mem_Icc, abs_le]

/-- When the Fourier series of $f$ converges pointwise,
$T_M(f)(x) = \sum_{|k| > M} \hat{f}_k e^{ikx}$. -/
theorem truncationError_eq_tsum (M : ℕ) {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : ∀ x : AddCircle (2 * Real.pi),
      HasSum (fun k : ℤ ↦ fourierCoeff f k * fourier k x) (f x))
    (x : AddCircle (2 * Real.pi)) :
    truncationError M f x =
      ∑' k : {k : ℤ // (M : ℤ) < |k|}, fourierCoeff f k.1 * fourier k.1 x := by
  unfold truncationError
  have hsplit := (hf x).summable.sum_add_tsum_compl (s := Finset.Icc (-(M : ℤ)) (M : ℤ))
  rw [(hf x).tsum_eq] at hsplit
  let e : {k : ℤ // (M : ℤ) < |k|} ≃ ↑(Finset.Icc (-(M : ℤ)) (M : ℤ) : Set ℤ)ᶜ :=
    { toFun := fun k ↦ ⟨k.1, by
        simp only [Set.mem_compl_iff, Finset.mem_coe, mem_Icc_iff_abs_le, not_le]
        exact k.2⟩
      invFun := fun k ↦ ⟨k.1, by
        have hk := k.2
        simp only [Set.mem_compl_iff, Finset.mem_coe, mem_Icc_iff_abs_le, not_le] at hk
        exact hk⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp := e.tsum_eq
    (fun k : ↑(Finset.Icc (-(M : ℤ)) (M : ℤ) : Set ℤ)ᶜ ↦ fourierCoeff f k.1 * fourier k.1 x)
  rw [← hsplit, ← hcomp]
  change (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fourierCoeff f k * fourier k x) +
      (∑' k : {k : ℤ // (M : ℤ) < |k|}, fourierCoeff f k.1 * fourier k.1 x) -
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fourierCoeff f k * fourier k x =
    ∑' k : {k : ℤ // (M : ℤ) < |k|}, fourierCoeff f k.1 * fourier k.1 x
  ring

private lemma memLp_of_continuous {g : AddCircle (2 * Real.pi) → ℂ} (hg : Continuous g) :
    MemLp g 2 haarAddCircle := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x ↦ hC x (mem_univ x))

private lemma memLp_finsetSum_Icc (M : ℕ) (c : ℤ → ℂ) :
    MemLp (fun x : AddCircle (2 * Real.pi) ↦
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k * fourier k x) 2 haarAddCircle :=
  memLp_of_continuous (by fun_prop)

private lemma fourierCoeff_finsetSum_Icc (M : ℕ) (c : ℤ → ℂ) (n : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k * fourier k x) n =
      if |n| ≤ (M : ℤ) then c n else 0 := by
  have hint : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      Integrable (fun x : AddCircle (2 * Real.pi) ↦ c k * fourier k x) haarAddCircle :=
    fun k _ ↦ Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hsum := fourierCoeff.sum (Finset.Icc (-(M : ℤ)) (M : ℤ))
    (fun k x ↦ c k * fourier k x) hint
  have hfun :
      (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fun x : AddCircle (2 * Real.pi) ↦ c k * fourier k x) =
        fun x : AddCircle (2 * Real.pi) ↦
          ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k * fourier k x := by
    ext x
    simp
  rw [← hfun, congrFun hsum n, Finset.sum_apply]
  have hterm : ∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ c k * fourier k x) n =
        if k = n then c n else 0 := by
    intro k _
    rw [fourierCoeff.const_mul, fourierCoeff_fourier]
    split_ifs with hkn
    · rw [hkn, Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne (Ne.symm hkn), mul_zero]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', mem_Icc_iff_abs_le]

private lemma fourierCoeff_sub_of_memLp {f g : AddCircle (2 * Real.pi) → ℂ}
    (hf : MemLp f 2 haarAddCircle) (hg : MemLp g 2 haarAddCircle) (n : ℤ) :
    fourierCoeff (fun x ↦ f x - g x) n = fourierCoeff f n - fourierCoeff g n := by
  have heq : (fun x ↦ f x - g x) = f + (-g) := by
    ext x
    simp [sub_eq_add_neg]
  have hadd := fourierCoeff.add (hf.integrable one_le_two) (hg.neg.integrable one_le_two)
  have hneg : fourierCoeff (-g) n = -fourierCoeff g n := by
    change fourierCoeff (fun x ↦ -g x) n = -fourierCoeff g n
    simpa [neg_one_mul] using fourierCoeff.const_mul g (-1 : ℂ) n
  rw [heq, congrFun hadd n, Pi.add_apply, hneg, sub_eq_add_neg]

private lemma summable_norm_sq_fourierCoeff {g : AddCircle (2 * Real.pi) → ℂ}
    (hg : MemLp g 2 haarAddCircle) :
    Summable (fun n : ℤ ↦ ‖fourierCoeff g n‖ ^ 2) := by
  have hcongr : ∀ n : ℤ, fourierCoeff (hg.toLp g) n = fourierCoeff g n := fun n ↦
    congrFun (fourierCoeff_congr_ae hg.coeFn_toLp) n
  simpa [hcongr] using (hasSum_sq_fourierCoeff (hg.toLp g)).summable

/-- Parseval identity for the truncation error:
$\|T_M(f)\|_{L^2}^2 = \sum_{|k| > M} |\hat{f}_k|^2$. -/
theorem integral_norm_sq_truncationError_eq_tsum (M : ℕ) {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : MemLp f 2 haarAddCircle) :
    (∫ x : AddCircle (2 * Real.pi), ‖truncationError M f x‖ ^ 2 ∂haarAddCircle) =
      ∑' k : {k : ℤ // (M : ℤ) < |k|}, ‖fourierCoeff f k.1‖ ^ 2 := by
  have hS := memLp_finsetSum_Icc M (fourierCoeff f)
  have hT : MemLp (truncationError M f) 2 haarAddCircle := hf.sub hS
  rw [integral_norm_sq_eq_tsum_fourierCoeff hT]
  have hcoeff : ∀ n : ℤ,
      ‖fourierCoeff (truncationError M f) n‖ ^ 2 =
        {k : ℤ | (M : ℤ) < |k|}.indicator (fun k ↦ ‖fourierCoeff f k‖ ^ 2) n := by
    intro n
    change ‖fourierCoeff (fun x ↦ f x -
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fourierCoeff f k * fourier k x) n‖ ^ 2 = _
    rw [fourierCoeff_sub_of_memLp hf hS n, fourierCoeff_finsetSum_Icc, Set.indicator_apply]
    by_cases hlt : (M : ℤ) < |n|
    · have hmem : n ∈ {k : ℤ | (M : ℤ) < |k|} := hlt
      have hnle : ¬(|n| ≤ (M : ℤ)) := not_le.mpr hlt
      simp [hmem, hnle]
    · have hmem : n ∉ {k : ℤ | (M : ℤ) < |k|} := hlt
      have hle : |n| ≤ (M : ℤ) := not_lt.mp hlt
      simp [hmem, hle]
  simp_rw [hcoeff]
  rw [← tsum_subtype (s := {k : ℤ | (M : ℤ) < |k|}) (f := fun k ↦ ‖fourierCoeff f k‖ ^ 2)]
  rfl

/-- $L^2$ orthogonality decomposition (`line 272`):
$\|\mu - P_N(\mu)\|_{L^2}^2 = \|A_N(\mu)\|_{L^2}^2 + \|T_M(\mu)\|_{L^2}^2$. -/
theorem integral_norm_sq_sub_fourierInterp_eq_add (N M : ℕ)
    {μ : AddCircle (2 * Real.pi) → ℂ} (hμ : MemLp μ 2 haarAddCircle) :
    (∫ x : AddCircle (2 * Real.pi), ‖μ x - fourierInterp N M μ x‖ ^ 2 ∂haarAddCircle) =
      (∫ x : AddCircle (2 * Real.pi), ‖aliasingError N M μ x‖ ^ 2 ∂haarAddCircle) +
        ∫ x : AddCircle (2 * Real.pi), ‖truncationError M μ x‖ ^ 2 ∂haarAddCircle := by
  have hP := memLp_finsetSum_Icc M (discreteFourierCoeff N μ)
  have hA : MemLp (aliasingError N M μ) 2 haarAddCircle :=
    memLp_finsetSum_Icc M (fun k ↦ fourierCoeff μ k - discreteFourierCoeff N μ k)
  have hT : MemLp (truncationError M μ) 2 haarAddCircle :=
    hμ.sub (memLp_finsetSum_Icc M (fourierCoeff μ))
  have hdiff : MemLp (fun x ↦ μ x - fourierInterp N M μ x) 2 haarAddCircle := hμ.sub hP
  rw [integral_norm_sq_eq_tsum_fourierCoeff hdiff,
    integral_norm_sq_eq_tsum_fourierCoeff hA,
    integral_norm_sq_eq_tsum_fourierCoeff hT,
    ← (summable_norm_sq_fourierCoeff hA).tsum_add (summable_norm_sq_fourierCoeff hT)]
  refine tsum_congr fun n ↦ ?_
  have hdiff_c :
      fourierCoeff (fun x ↦ μ x - fourierInterp N M μ x) n =
        fourierCoeff μ n - (if |n| ≤ (M : ℤ) then discreteFourierCoeff N μ n else 0) := by
    change fourierCoeff (fun x ↦ μ x -
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), discreteFourierCoeff N μ k * fourier k x) n = _
    rw [fourierCoeff_sub_of_memLp hμ hP n, fourierCoeff_finsetSum_Icc]
  have hA_c :
      fourierCoeff (aliasingError N M μ) n =
        if |n| ≤ (M : ℤ) then fourierCoeff μ n - discreteFourierCoeff N μ n else 0 :=
    fourierCoeff_finsetSum_Icc M (fun k ↦ fourierCoeff μ k - discreteFourierCoeff N μ k) n
  have hT_c :
      fourierCoeff (truncationError M μ) n =
        if |n| ≤ (M : ℤ) then 0 else fourierCoeff μ n := by
    change fourierCoeff (fun x ↦ μ x -
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fourierCoeff μ k * fourier k x) n = _
    rw [fourierCoeff_sub_of_memLp hμ (memLp_finsetSum_Icc M (fourierCoeff μ)) n,
      fourierCoeff_finsetSum_Icc]
    split_ifs <;> ring
  rw [hdiff_c, hA_c, hT_c]
  split_ifs <;> simp

/-! ### Sharp Truncation Error Bound (Repair of Proposition 1, `\label{convergence}`) -/

/-- Sharp Sobolev truncation bound: if $k^2 \hat{\mu}_k = \hat{R}_k$ and $R \in H^m$, then for
every cutoff $M \ge 1$,
$\sum_{|k| > M} |\hat{\mu}_k|^2 \le \|R\|_{H^m}^2 / ((1 + M^2)^m M^4)$. -/
theorem tsum_tail_fourierCoeff_sq_le {m M : ℕ} (hM : 1 ≤ M)
    {μ R : AddCircle (2 * Real.pi) → ℂ}
    (heq : ∀ k : ℤ, (k : ℂ) ^ 2 * fourierCoeff μ k = fourierCoeff R k)
    (hR : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ m * ‖fourierCoeff R k‖ ^ 2)) :
    (∑' k : {k : ℤ // (M : ℤ) < |k|}, ‖fourierCoeff μ k.1‖ ^ 2) ≤
      sobolevNormSq m R / ((1 + (M : ℝ) ^ 2) ^ m * (M : ℝ) ^ 4) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let D : ℝ := (1 + (M : ℝ) ^ 2) ^ m * (M : ℝ) ^ 4
  have hDpos : 0 < D := by positivity
  have hRsub : Summable (fun k : {k : ℤ // (M : ℤ) < |k|} ↦
      ((1 + (k.1 : ℝ) ^ 2) ^ m * ‖fourierCoeff R k.1‖ ^ 2) / D) :=
    (hR.subtype _).div_const D
  have hpt : ∀ k : {k : ℤ // (M : ℤ) < |k|},
      ‖fourierCoeff μ k.1‖ ^ 2 ≤
        ((1 + (k.1 : ℝ) ^ 2) ^ m * ‖fourierCoeff R k.1‖ ^ 2) / D := by
    intro k
    have hlt : (M : ℝ) < |(k.1 : ℝ)| := by exact_mod_cast k.2
    have hsq : (M : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 := by
      nlinarith [abs_nonneg (k.1 : ℝ), sq_abs (k.1 : ℝ)]
    have hfour : (M : ℝ) ^ 4 ≤ (k.1 : ℝ) ^ 4 := by
      have hM2 : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg _
      have hk2 : 0 ≤ (k.1 : ℝ) ^ 2 := sq_nonneg _
      calc
        (M : ℝ) ^ 4 = ((M : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ ((k.1 : ℝ) ^ 2) ^ 2 := by nlinarith
        _ = (k.1 : ℝ) ^ 4 := by ring
    have hpow : (1 + (M : ℝ) ^ 2) ^ m ≤ (1 + (k.1 : ℝ) ^ 2) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    have hDle : D ≤ (1 + (k.1 : ℝ) ^ 2) ^ m * (k.1 : ℝ) ^ 4 :=
      mul_le_mul hpow hfour (by positivity) (by positivity)
    have hRnorm : ‖fourierCoeff R k.1‖ ^ 2 = (k.1 : ℝ) ^ 4 * ‖fourierCoeff μ k.1‖ ^ 2 := by
      rw [← heq k.1, norm_mul, norm_pow, Complex.norm_intCast, mul_pow]
      have habs4 : (|(k.1 : ℝ)| ^ 2) ^ 2 = (k.1 : ℝ) ^ 4 := by
        calc
          (|(k.1 : ℝ)| ^ 2) ^ 2 = ((k.1 : ℝ) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (k.1 : ℝ) ^ 4 := by ring
      rw [habs4]
    rw [le_div_iff₀ hDpos, hRnorm]
    calc
      ‖fourierCoeff μ k.1‖ ^ 2 * D ≤
          ‖fourierCoeff μ k.1‖ ^ 2 * ((1 + (k.1 : ℝ) ^ 2) ^ m * (k.1 : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hDle (sq_nonneg _)
      _ = (1 + (k.1 : ℝ) ^ 2) ^ m * ((k.1 : ℝ) ^ 4 * ‖fourierCoeff μ k.1‖ ^ 2) := by ring
  have hμsum : Summable (fun k : {k : ℤ // (M : ℤ) < |k|} ↦ ‖fourierCoeff μ k.1‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hRsub
  calc
    (∑' k : {k : ℤ // (M : ℤ) < |k|}, ‖fourierCoeff μ k.1‖ ^ 2) ≤
        ∑' k : {k : ℤ // (M : ℤ) < |k|},
          ((1 + (k.1 : ℝ) ^ 2) ^ m * ‖fourierCoeff R k.1‖ ^ 2) / D :=
      hμsum.tsum_le_tsum hpt hRsub
    _ = (∑' k : {k : ℤ // (M : ℤ) < |k|},
          (1 + (k.1 : ℝ) ^ 2) ^ m * ‖fourierCoeff R k.1‖ ^ 2) / D :=
      tsum_div_const
    _ ≤ sobolevNormSq m R / D := by
      refine div_le_div_of_nonneg_right ?_ hDpos.le
      exact Summable.tsum_subtype_le
        (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ m * ‖fourierCoeff R k‖ ^ 2)
        {k : ℤ | (M : ℤ) < |k|} (fun k ↦ by positivity) hR

/-- Sharp spectral error bound when aliasing vanishes ($A_N(\mu) = 0$) at cutoff $M \ge 1$. -/
theorem integral_norm_sq_sub_fourierInterp_le_of_aliasing_zero {N M m : ℕ} (hM : 1 ≤ M)
    {μ R : AddCircle (2 * Real.pi) → ℂ} (hμ : MemLp μ 2 haarAddCircle)
    (heq : ∀ k : ℤ, (k : ℂ) ^ 2 * fourierCoeff μ k = fourierCoeff R k)
    (hR : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ m * ‖fourierCoeff R k‖ ^ 2))
    (halias : aliasingError N M μ = 0) :
    (∫ x : AddCircle (2 * Real.pi), ‖μ x - fourierInterp N M μ x‖ ^ 2 ∂haarAddCircle) ≤
      sobolevNormSq m R / ((1 + (M : ℝ) ^ 2) ^ m * (M : ℝ) ^ 4) := by
  rw [integral_norm_sq_sub_fourierInterp_eq_add N M hμ, halias]
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, zero_add, integral_norm_sq_truncationError_eq_tsum M hμ]
  exact tsum_tail_fourierCoeff_sq_le hM heq hR

/-- Specialization of the sharp spectral bound to full cutoff $M = N$ when aliasing vanishes. -/
theorem integral_norm_sq_sub_fourierInterp_fullCutoff_le {N m : ℕ} (hN : 1 ≤ N)
    {μ R : AddCircle (2 * Real.pi) → ℂ} (hμ : MemLp μ 2 haarAddCircle)
    (heq : ∀ k : ℤ, (k : ℂ) ^ 2 * fourierCoeff μ k = fourierCoeff R k)
    (hR : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ m * ‖fourierCoeff R k‖ ^ 2))
    (halias : aliasingError N N μ = 0) :
    (∫ x : AddCircle (2 * Real.pi), ‖μ x - fourierInterp N N μ x‖ ^ 2 ∂haarAddCircle) ≤
      sobolevNormSq m R / ((1 + (N : ℝ) ^ 2) ^ m * (N : ℝ) ^ 4) :=
  integral_norm_sq_sub_fourierInterp_le_of_aliasing_zero hN hμ heq hR halias

/-- Sharp half-Nyquist cutoff bound ($M = N / 2$, $N \ge 2$) when aliasing vanishes: the
denominator is $(1 + (N/2)^2)^m (N/2)^4$, correcting Proposition 1 (`\label{convergence}`). -/
theorem integral_norm_sq_sub_fourierInterp_halfCutoff_le {N m : ℕ} (hN : 2 ≤ N)
    {μ R : AddCircle (2 * Real.pi) → ℂ} (hμ : MemLp μ 2 haarAddCircle)
    (heq : ∀ k : ℤ, (k : ℂ) ^ 2 * fourierCoeff μ k = fourierCoeff R k)
    (hR : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ m * ‖fourierCoeff R k‖ ^ 2))
    (halias : aliasingError N (N / 2) μ = 0) :
    (∫ x : AddCircle (2 * Real.pi), ‖μ x - fourierInterp N (N / 2) μ x‖ ^ 2 ∂haarAddCircle) ≤
      sobolevNormSq m R /
        ((1 + ((N / 2 : ℕ) : ℝ) ^ 2) ^ m * ((N / 2 : ℕ) : ℝ) ^ 4) :=
  integral_norm_sq_sub_fourierInterp_le_of_aliasing_zero (by omega) hμ heq hR halias

/-! ### Counterexample to Literal Proposition 1 (`\label{convergence}`) and Line 286 -/

/-- Parameter choice on $\Omega = [-\pi, \pi]$ ($2\pi$-periodic) with $d_1 = 1$, $\eta = 9$, and
$a = b = C = H = d_{11} = d_{22} = d_{12} = 0$. -/
noncomputable def counterexampleParams : ModelParams where
  Lx := Real.pi
  hLx := Real.pi_pos
  η := 9
  a := 0
  b := 0
  C := 0
  H := 0
  d1 := 1
  d2 := 1
  d11 := 0
  d22 := 0
  d12 := 0

/-- First equilibrium component $u_1(t, x) = \cos(3x)$ on $\Omega = [-\pi, \pi]$. -/
noncomputable def counterexampleU1 (_t x : ℝ) : ℝ :=
  Real.cos (3 * x)

/-- Second equilibrium component $u_2(t, x) = 0$. -/
def counterexampleU2 (_t _x : ℝ) : ℝ :=
  0

private lemma isLinearDiffusion_counterexampleParams :
    IsLinearDiffusion counterexampleParams :=
  ⟨rfl, rfl, rfl⟩

private lemma chemPot1_counterexampleParams (u1 u2 : ℝ) :
    chemPot1 counterexampleParams u1 u2 = u1 := by
  rw [chemPot1_of_isLinearDiffusion isLinearDiffusion_counterexampleParams]
  change (1 : ℝ) * u1 = u1
  ring

private lemma chemPot2_counterexampleParams (u1 : ℝ) :
    chemPot2 counterexampleParams u1 0 = 0 := by
  rw [chemPot2_of_isLinearDiffusion isLinearDiffusion_counterexampleParams]
  change (1 : ℝ) * 0 = 0
  ring

private lemma reaction1_counterexampleParams (u1 : ℝ) :
    reaction1 counterexampleParams u1 0 = 9 * u1 := by
  change (9 : ℝ) * (u1 + 0 * 0 - 0 * u1 * 0 - u1 * 0 ^ 2) = 9 * u1
  ring

private lemma reaction2_counterexampleParams (u1 : ℝ) :
    reaction2 counterexampleParams u1 0 = 0 := by
  change (9 : ℝ) * (0 * 0 + 0 * u1 + 0 * u1 * 0 + u1 * 0 ^ 2) = 0
  ring

private lemma hasDerivAt_cos_three (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (3 * y)) (-3 * Real.sin (3 * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 3 * y) 3 x := by
    simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
  exact ((Real.hasDerivAt_cos (3 * x)).comp x h1).congr_deriv (by ring)

private lemma hasDerivAt_neg_three_sin_three (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -3 * Real.sin (3 * y)) (-9 * Real.cos (3 * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 3 * y) 3 x := by
    simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
  exact (((Real.hasDerivAt_sin (3 * x)).comp x h1).const_mul (-3 : ℝ)).congr_deriv (by ring)

private lemma deriv_counterexampleMu1_real (t0 : ℝ) :
    deriv (fun y ↦ chemPot1 counterexampleParams (counterexampleU1 t0 y) (counterexampleU2 t0 y)) =
      fun y ↦ -3 * Real.sin (3 * y) := by
  ext x
  have hfn :
      (fun y ↦ chemPot1 counterexampleParams (counterexampleU1 t0 y) (counterexampleU2 t0 y)) =
        fun y ↦ Real.cos (3 * y) := by
    ext y
    exact chemPot1_counterexampleParams _ _
  rw [hfn]
  exact (hasDerivAt_cos_three x).deriv

private lemma secondDeriv_counterexampleMu1_real (t0 : ℝ) :
    deriv (deriv (fun y ↦
      chemPot1 counterexampleParams (counterexampleU1 t0 y) (counterexampleU2 t0 y))) =
      fun y ↦ -9 * Real.cos (3 * y) := by
  ext x
  rw [deriv_counterexampleMu1_real]
  exact (hasDerivAt_neg_three_sin_three x).deriv

/-- The pair $(u_1, u_2) = (\cos(3x), 0)$ satisfies the equilibrium equation (`\label{eq}`)
$-\partial_{xx} \mu_i(u_1, u_2) = R_i(u_1, u_2)$ identically on $\mathbb{R}$. -/
theorem counterexample_equilibrium (x : ℝ) :
    -deriv (deriv (fun y ↦
      chemPot1 counterexampleParams (counterexampleU1 0 y) (counterexampleU2 0 y))) x =
      reaction1 counterexampleParams (counterexampleU1 0 x) (counterexampleU2 0 x) ∧
    -deriv (deriv (fun y ↦
      chemPot2 counterexampleParams (counterexampleU1 0 y) (counterexampleU2 0 y))) x =
      reaction2 counterexampleParams (counterexampleU1 0 x) (counterexampleU2 0 x) := by
  refine ⟨?_, ?_⟩
  · rw [secondDeriv_counterexampleMu1_real 0]
    dsimp only [counterexampleU2]
    rw [reaction1_counterexampleParams]
    dsimp only [counterexampleU1]
    ring
  · have h0 :
        (fun y ↦ chemPot2 counterexampleParams (counterexampleU1 0 y) (counterexampleU2 0 y)) =
          fun _ ↦ (0 : ℝ) := funext fun y ↦ chemPot2_counterexampleParams _
    rw [h0]
    dsimp only [counterexampleU2]
    rw [reaction2_counterexampleParams]
    simp

/-- The equilibrium $(u_1, u_2) = (\cos(3x), 0)$ is a smooth $2\pi$-periodic classical solution
of (`\label{model}`) at every time $t_0 \in \mathbb{R}$. -/
noncomputable def counterexample_isPeriodicClassicalSolution (t0 : ℝ) :
    IsPeriodicClassicalSolution counterexampleParams counterexampleU1 counterexampleU2 t0 where
  δ := 1
  hδ := zero_lt_one
  per1 _ x := by
    unfold counterexampleU1 counterexampleParams
    have harg : 3 * (x + 2 * Real.pi) = 3 * x + 3 * (2 * Real.pi) := by ring
    rw [harg]
    exact Real.cos_add_nat_mul_two_pi (3 * x) 3
  per2 _ _ := rfl
  cont_u1 := by
    unfold Function.uncurry counterexampleU1
    fun_prop
  cont_u2 := continuous_const
  hasDerivAt_t1 t _ _ _ := (hasDerivAt_const t _).congr_deriv (by simp [counterexampleU1])
  hasDerivAt_t2 t _ _ _ := (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [counterexampleU2])
  cont_dt1 := by
    unfold counterexampleU1
    simp only [deriv_const']
    exact continuous_const
  cont_dt2 := by
    unfold counterexampleU2
    simp only [deriv_const']
    exact continuous_const
  hasDerivAt_x_mu1 x _ := by
    rw [deriv_counterexampleMu1_real t0]
    have hfn :
        (fun y ↦ chemPot1 counterexampleParams (counterexampleU1 t0 y) (counterexampleU2 t0 y)) =
          fun y ↦ Real.cos (3 * y) := funext fun y ↦ chemPot1_counterexampleParams _ _
    rw [hfn]
    exact hasDerivAt_cos_three x
  hasDerivAt_xx_mu1 x _ := by
    rw [secondDeriv_counterexampleMu1_real t0, deriv_counterexampleMu1_real t0]
    exact hasDerivAt_neg_three_sin_three x
  hasDerivAt_x_mu2 x _ := by
    have h0 :
        (fun y ↦ chemPot2 counterexampleParams (counterexampleU1 t0 y) (counterexampleU2 t0 y)) =
          fun _ ↦ (0 : ℝ) := funext fun y ↦ chemPot2_counterexampleParams _
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by simp)
  hasDerivAt_xx_mu2 x _ := by
    have h0 :
        deriv (fun y ↦
          chemPot2 counterexampleParams (counterexampleU1 t0 y) (counterexampleU2 t0 y)) =
          fun _ ↦ (0 : ℝ) := by
      have hfn :
          (fun y ↦ chemPot2 counterexampleParams (counterexampleU1 t0 y) (counterexampleU2 t0 y)) =
            fun _ ↦ (0 : ℝ) := funext fun y ↦ chemPot2_counterexampleParams _
      rw [hfn]
      simp
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by simp)
  cont_dx_mu1 := by
    rw [deriv_counterexampleMu1_real t0]
    fun_prop
  cont_dxx_mu1 := by
    rw [secondDeriv_counterexampleMu1_real t0]
    fun_prop
  cont_dx_mu2 := by
    have hfn :
        (fun y ↦ chemPot2 counterexampleParams (counterexampleU1 t0 y) (counterexampleU2 t0 y)) =
          fun _ ↦ (0 : ℝ) := funext fun y ↦ chemPot2_counterexampleParams _
    rw [hfn]
    simp only [deriv_const']
    exact continuousOn_const
  cont_dxx_mu2 := by
    have hfn :
        (fun y ↦ chemPot2 counterexampleParams (counterexampleU1 t0 y) (counterexampleU2 t0 y)) =
          fun _ ↦ (0 : ℝ) := funext fun y ↦ chemPot2_counterexampleParams _
    rw [hfn]
    simp only [deriv_const']
    exact continuousOn_const
  pde1 x _ := by
    have heq := (counterexample_equilibrium x).1
    change deriv (fun _ : ℝ ↦ counterexampleU1 0 x) t0 =
      deriv (deriv (fun y ↦
        chemPot1 counterexampleParams (counterexampleU1 0 y) (counterexampleU2 0 y))) x +
        reaction1 counterexampleParams (counterexampleU1 0 x) (counterexampleU2 0 x)
    simp only [deriv_const']
    linarith
  pde2 x _ := by
    have heq := (counterexample_equilibrium x).2
    change deriv (fun _ : ℝ ↦ counterexampleU2 0 x) t0 =
      deriv (deriv (fun y ↦
        chemPot2 counterexampleParams (counterexampleU1 0 y) (counterexampleU2 0 y))) x +
        reaction2 counterexampleParams (counterexampleU1 0 x) (counterexampleU2 0 x)
    simp only [deriv_const']
    linarith

/-- Chemical potential $\mu_1(x) = \cos(3x) = \frac{1}{2} e^{3ix} + \frac{1}{2} e^{-3ix}$
lifted to `AddCircle (2 * Real.pi)`. -/
noncomputable def counterexampleMu1 (x : AddCircle (2 * Real.pi)) : ℂ :=
  (1 / 2 : ℂ) * fourier 3 x + (1 / 2 : ℂ) * fourier (-3) x

/-- Reaction term $R_1(x) = 9\cos(3x) = \frac{9}{2} e^{3ix} + \frac{9}{2} e^{-3ix}$
lifted to `AddCircle (2 * Real.pi)`. -/
noncomputable def counterexampleR1 (x : AddCircle (2 * Real.pi)) : ℂ :=
  (9 / 2 : ℂ) * fourier 3 x + (9 / 2 : ℂ) * fourier (-3) x

/-- Agreement of `counterexampleMu1` with the real chemical potential $\mu_1(u_1(x), u_2(x))$. -/
theorem counterexampleMu1_coe (x : ℝ) :
    counterexampleMu1 (x : AddCircle (2 * Real.pi)) =
      (chemPot1 counterexampleParams (counterexampleU1 0 x) (counterexampleU2 0 x) : ℂ) := by
  rw [chemPot1_counterexampleParams]
  unfold counterexampleMu1 counterexampleU1
  rw [fourier_coe_apply_twoPi, fourier_coe_apply_twoPi, Complex.ofReal_cos,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  push_cast
  have h1 : Complex.I * 3 * (x : ℂ) = (3 * (x : ℂ)) * Complex.I := by ring
  have h2 : Complex.I * -3 * (x : ℂ) = (-(3 * (x : ℂ))) * Complex.I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- Agreement of `counterexampleR1` with the real reaction term $R_1(u_1(x), u_2(x))$. -/
theorem counterexampleR1_coe (x : ℝ) :
    counterexampleR1 (x : AddCircle (2 * Real.pi)) =
      (reaction1 counterexampleParams (counterexampleU1 0 x) (counterexampleU2 0 x) : ℂ) := by
  have h := counterexampleMu1_coe x
  rw [chemPot1_counterexampleParams] at h
  dsimp only [counterexampleU2]
  rw [reaction1_counterexampleParams]
  unfold counterexampleR1
  unfold counterexampleMu1 at h
  push_cast at h ⊢
  linear_combination 9 * h

private lemma fourierCoeff_counterexampleMu1 (k : ℤ) :
    fourierCoeff counterexampleMu1 k =
      (if k = 3 then (1 / 2 : ℂ) else 0) + (if k = -3 then (1 / 2 : ℂ) else 0) := by
  have h1 :
      Integrable (fun x : AddCircle (2 * Real.pi) ↦ (1 / 2 : ℂ) * fourier 3 x) haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have h2 :
      Integrable (fun x : AddCircle (2 * Real.pi) ↦ (1 / 2 : ℂ) * fourier (-3) x)
        haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hadd := fourierCoeff.add h1 h2
  have heq : counterexampleMu1 =
      (fun x : AddCircle (2 * Real.pi) ↦ (1 / 2 : ℂ) * fourier 3 x) +
        fun x : AddCircle (2 * Real.pi) ↦ (1 / 2 : ℂ) * fourier (-3) x := rfl
  rw [heq, congrFun hadd k]
  simp only [Pi.add_apply, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  split_ifs <;> simp

private lemma fourierCoeff_counterexampleR1 (k : ℤ) :
    fourierCoeff counterexampleR1 k =
      (if k = 3 then (9 / 2 : ℂ) else 0) + (if k = -3 then (9 / 2 : ℂ) else 0) := by
  have h1 :
      Integrable (fun x : AddCircle (2 * Real.pi) ↦ (9 / 2 : ℂ) * fourier 3 x) haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have h2 :
      Integrable (fun x : AddCircle (2 * Real.pi) ↦ (9 / 2 : ℂ) * fourier (-3) x)
        haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hadd := fourierCoeff.add h1 h2
  have heq : counterexampleR1 =
      (fun x : AddCircle (2 * Real.pi) ↦ (9 / 2 : ℂ) * fourier 3 x) +
        fun x : AddCircle (2 * Real.pi) ↦ (9 / 2 : ℂ) * fourier (-3) x := rfl
  rw [heq, congrFun hadd k]
  simp only [Pi.add_apply, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  split_ifs <;> simp

private lemma discreteFourierCoeff_counterexampleMu1_four (k : ℤ) :
    discreteFourierCoeff 4 counterexampleMu1 k =
      (if (4 : ℤ) ∣ 3 - k then (1 / 2 : ℂ) else 0) +
        (if (4 : ℤ) ∣ -3 - k then (1 / 2 : ℂ) else 0) := by
  have hf3 := discreteFourierCoeff_fourier (by norm_num : 0 < 4) 3 k
  have hfm3 := discreteFourierCoeff_fourier (by norm_num : 0 < 4) (-3) k
  change discreteFourierCoeff 4 (fourier 3) k = if (4 : ℤ) ∣ 3 - k then 1 else 0 at hf3
  change discreteFourierCoeff 4 (fourier (-3)) k = if (4 : ℤ) ∣ -3 - k then 1 else 0 at hfm3
  have hlin :
      discreteFourierCoeff 4 counterexampleMu1 k =
        (1 / 2 : ℂ) * discreteFourierCoeff 4 (fourier 3) k +
          (1 / 2 : ℂ) * discreteFourierCoeff 4 (fourier (-3)) k := by
    unfold discreteFourierCoeff counterexampleMu1
    have hsum :
        (∑ j ∈ Finset.range 4,
          ((1 / 2 : ℂ) * fourier 3 (collocationPoint 4 j) +
            (1 / 2 : ℂ) * fourier (-3) (collocationPoint 4 j)) *
            fourier (-k) (collocationPoint 4 j)) =
          (1 / 2 : ℂ) * (∑ j ∈ Finset.range 4,
            fourier 3 (collocationPoint 4 j) * fourier (-k) (collocationPoint 4 j)) +
          (1 / 2 : ℂ) * (∑ j ∈ Finset.range 4,
            fourier (-3) (collocationPoint 4 j) * fourier (-k) (collocationPoint 4 j)) := by
      rw [Finset.mul_sum]
      conv_rhs =>
        arg 2
        rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    ring
  rw [hlin, hf3, hfm3]
  split_ifs <;> simp

/-- Refutation of `spectral.tex` line 286: at $N = 4$ (cutoff $M = N / 2 = 2$), the aliasing
error $A_4(\mu_1)$ does not vanish ($A_4(\mu_1)(0) = -1 \ne 0$). -/
theorem counterexample_aliasingError_ne_zero :
    aliasingError 4 (4 / 2) counterexampleMu1 ≠ 0 := by
  intro h0
  have heval := congrFun h0 0
  unfold aliasingError at heval
  rw [show Finset.Icc (-(4 / 2 : ℕ) : ℤ) ((4 / 2 : ℕ) : ℤ) = {-2, -1, 0, 1, 2} by decide] at heval
  simp at heval
  simp only [fourierCoeff_counterexampleMu1, discreteFourierCoeff_counterexampleMu1_four] at heval
  norm_num at heval

/-- Exact $L^2$ error squared for $N = 4$, $M = N / 2 = 2$:
$\|\mu_1 - P_4(\mu_1)\|_{L^2}^2 = 1$. -/
theorem counterexample_integral_norm_sq_sub_fourierInterp :
    (∫ x : AddCircle (2 * Real.pi),
      ‖counterexampleMu1 x - fourierInterp 4 (4 / 2) counterexampleMu1 x‖ ^ 2 ∂haarAddCircle) =
      1 := by
  have hμ : MemLp counterexampleMu1 2 haarAddCircle :=
    memLp_of_continuous (by unfold counterexampleMu1; fun_prop)
  have hP := memLp_finsetSum_Icc (4 / 2) (discreteFourierCoeff 4 counterexampleMu1)
  have hdiff : MemLp
      (fun x ↦ counterexampleMu1 x - fourierInterp 4 (4 / 2) counterexampleMu1 x)
      2 haarAddCircle := hμ.sub hP
  rw [integral_norm_sq_eq_tsum_fourierCoeff hdiff]
  have hcoeff : ∀ n : ℤ,
      ‖fourierCoeff
        (fun x ↦ counterexampleMu1 x - fourierInterp 4 (4 / 2) counterexampleMu1 x) n‖ ^ 2 =
        if n ∈ ({-3, -1, 1, 3} : Finset ℤ) then (1 / 4 : ℝ) else 0 := by
    intro n
    change ‖fourierCoeff (fun x ↦ counterexampleMu1 x -
      ∑ k ∈ Finset.Icc (-(4 / 2 : ℕ) : ℤ) ((4 / 2 : ℕ) : ℤ),
        discreteFourierCoeff 4 counterexampleMu1 k * fourier k x) n‖ ^ 2 = _
    rw [fourierCoeff_sub_of_memLp hμ hP n, fourierCoeff_finsetSum_Icc,
      fourierCoeff_counterexampleMu1, discreteFourierCoeff_counterexampleMu1_four]
    by_cases hn3 : n = 3
    · subst hn3; norm_num
    · by_cases hnm3 : n = -3
      · subst hnm3; norm_num
      · by_cases hn1 : n = 1
        · subst hn1; norm_num
        · by_cases hnm1 : n = -1
          · subst hnm1; norm_num
          · have hnotin : n ∉ ({-3, -1, 1, 3} : Finset ℤ) := by simp [hn3, hnm3, hn1, hnm1]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotin]
            by_cases hle : |n| ≤ (2 : ℤ)
            · have hbnds : -2 ≤ n ∧ n ≤ 2 := abs_le.mp hle
              have hd1 : ¬((4 : ℤ) ∣ 3 - n) := by
                rintro ⟨q, hq⟩
                omega
              have hd2 : ¬((4 : ℤ) ∣ -3 - n) := by
                rintro ⟨q, hq⟩
                omega
              simp [hle, hd1, hd2, hn3, hnm3]
            · simp [hle, hn3, hnm3]
  simp_rw [hcoeff]
  rw [tsum_eq_sum (s := ({-3, -1, 1, 3} : Finset ℤ))]
  · norm_num
  · intro n hn
    simp [hn]

/-- Exact right-hand side of Proposition 1 (`\label{convergence}`) at $N = 4, m = 0$:
$\|R_1\|_{H^0}^2 / ((1 + 4^2)^0 \cdot 4^4) = 81 / 512$. -/
theorem counterexample_sobolevNormSq_bound_rhs :
    sobolevNormSq 0 counterexampleR1 / ((1 + (4 : ℝ) ^ 2) ^ 0 * (4 : ℝ) ^ 4) = 81 / 512 := by
  have hR : sobolevNormSq 0 counterexampleR1 = 81 / 2 := by
    unfold sobolevNormSq
    simp only [pow_zero, one_mul]
    have hcoeff : ∀ n : ℤ,
        ‖fourierCoeff counterexampleR1 n‖ ^ 2 =
          if n ∈ ({-3, 3} : Finset ℤ) then (81 / 4 : ℝ) else 0 := by
      intro n
      rw [fourierCoeff_counterexampleR1]
      by_cases hn3 : n = 3
      · subst hn3; norm_num
      · by_cases hnm3 : n = -3
        · subst hnm3; norm_num
        · simp [hn3, hnm3]
    simp_rw [hcoeff]
    rw [tsum_eq_sum (s := ({-3, 3} : Finset ℤ))]
    · norm_num
    · intro n hn
      simp [hn]
  rw [hR]
  norm_num

/-- Complete refutation of literal Proposition 1 (`\label{convergence}`) and line 286 on the
smooth periodic equilibrium $(u_1, u_2) = (\cos(3x), 0)$ at $N = 4, m = 0$:
$A_4(\mu_1) \ne 0$ and $\|\mu_1 - P_4(\mu_1)\|_{L^2}^2 = 1 > 81/512$. -/
theorem counterexample_proposition1_violated :
    aliasingError 4 (4 / 2) counterexampleMu1 ≠ 0 ∧
      sobolevNormSq 0 counterexampleR1 / ((1 + (4 : ℝ) ^ 2) ^ 0 * (4 : ℝ) ^ 4) <
        ∫ x : AddCircle (2 * Real.pi),
          ‖counterexampleMu1 x -
            fourierInterp 4 (4 / 2) counterexampleMu1 x‖ ^ 2 ∂haarAddCircle := by
  refine ⟨counterexample_aliasingError_ne_zero, ?_⟩
  rw [counterexample_sobolevNormSq_bound_rhs, counterexample_integral_norm_sq_sub_fourierInterp]
  norm_num

end Papers.arxiv_2412_17076
