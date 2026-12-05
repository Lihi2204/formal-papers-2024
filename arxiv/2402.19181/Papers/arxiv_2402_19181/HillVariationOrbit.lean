module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2402_19181.SystemParameters

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Symmetries, Parameter Derivatives, and Limits of Hill's Variation Orbit

This module proves the `π`-periodicity and reflection symmetries of Hill's variation orbit, exact
derivatives with respect to `m` and `M(m)`, the smooth gravitational mass-scale ratio
`hvoMassScaleRatio` cancelling `m^2 / a_0(m)^3`, and the `m → 0` CR3BP limits (`arXiv:2402.19181`).

## Main declarations

- **Periodicity and reflection symmetries**: `hillVariationOrbit_periodic`,
  `hillVariationOrbit_int_mul_pi_sub`, `hillVariationOrbit_int_mul_pi_sub_eq_add`,
  `hillVariationOrbit_two_mul_int_mul_pi_sub`, `hillVariationOrbit_two_mul_int_add_one_mul_pi_sub`,
  `hillVariationOrbit_int_mul_pi_add_pi_div_two_sub`.
- **Exact parameter derivatives**: `hvoParamMDeriv`, `hvoFactorG0Deriv`, `hvoScaleA0Deriv`,
  `hvoCoeffBDeriv`, `hillVariationOrbitDerivM`, `hasDerivAt_hvoParamM`, `hasDerivAt_hvoFactorG0`,
  `hasDerivAt_hvoScaleA0`, `hasDerivAt_hvoCoeffB`, `hasDerivAt_hillVariationOrbit_m`.
- **Mass-scale cancellation and `m → 0` limits**: `hvoMassScaleRatio`, `hvoMassScaleRatio_pos`,
  `div_hvoScaleA0_cube_eq_hvoMassScaleRatio`, `continuousAt_hvoMassScaleRatio_zero`,
  `tendsto_div_hvoScaleA0_cube`, `tendsto_hillVariationOrbit_zero`.

## Source correspondence

- `2_1_H4EM.tex`: `\label{eqn:HR4BPSym}` and `m → 0` limit
  (line 97).
- `A1_HEOM.tex`: `\label{eqn:EOMD4drhobardm}`, `\label{eqn:EOMD5}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_19181

/-! ### Periodicity and reflection symmetries of Hill's variation orbit -/

section Symmetries

private lemma cos_two_nat_add_pi (n : ℕ) (τ : ℝ) :
    Real.cos (2 * (n : ℝ) * (τ + Real.pi)) = Real.cos (2 * (n : ℝ) * τ) := by
  have h : 2 * (n : ℝ) * (τ + Real.pi) = 2 * (n : ℝ) * τ + (n : ℝ) * (2 * Real.pi) := by ring
  rw [h]
  exact Real.cos_add_nat_mul_two_pi (2 * (n : ℝ) * τ) n

private lemma sin_two_nat_add_pi (n : ℕ) (τ : ℝ) :
    Real.sin (2 * (n : ℝ) * (τ + Real.pi)) = Real.sin (2 * (n : ℝ) * τ) := by
  have h : 2 * (n : ℝ) * (τ + Real.pi) = 2 * (n : ℝ) * τ + (n : ℝ) * (2 * Real.pi) := by ring
  rw [h]
  exact Real.sin_add_nat_mul_two_pi (2 * (n : ℝ) * τ) n

/-- $\pi$-periodicity of Hill's variation orbit $\tau \mapsto \bar{\bm{\rho}}(\tau, m)$. -/
theorem hillVariationOrbit_periodic (m : ℝ) :
    Function.Periodic (fun τ ↦ hillVariationOrbit τ m) Real.pi := by
  intro τ
  ext i
  fin_cases i <;> simp [cos_two_nat_add_pi, sin_two_nat_add_pi]

/-- Invariance of Hill's variation orbit under integer multiples of $\pi$. -/
theorem hillVariationOrbit_add_int_mul_pi (τ m : ℝ) (k : ℤ) :
    hillVariationOrbit (τ + (k : ℝ) * Real.pi) m = hillVariationOrbit τ m := by
  simpa using (hillVariationOrbit_periodic m).int_mul k τ

/-- Time-reversal symmetry
$\bar{\bm{\rho}}(-\tau, m) = [\bar{\xi}(\tau, m), -\bar{\eta}(\tau, m), 0]^T$. -/
theorem hillVariationOrbit_neg_left (τ m : ℝ) :
    hillVariationOrbit (-τ) m =
      !₂[hillVariationOrbit τ m 0, -hillVariationOrbit τ m 1, 0] := by
  ext i
  fin_cases i <;> simp [Finset.sum_neg_distrib]

/-- Reflection of Hill's variation orbit across $\tau = k\pi / 2$ for integer shifts $k\pi - \tau$:
$\bar{\bm{\rho}}(k\pi - \tau, m) = [\bar{\xi}(\tau, m), -\bar{\eta}(\tau, m), 0]^T$. -/
theorem hillVariationOrbit_int_mul_pi_sub (k : ℤ) (τ m : ℝ) :
    hillVariationOrbit ((k : ℝ) * Real.pi - τ) m =
      !₂[hillVariationOrbit τ m 0, -hillVariationOrbit τ m 1, 0] := by
  have harg : (k : ℝ) * Real.pi - τ = -τ + (k : ℝ) * Real.pi := by ring
  rw [harg, hillVariationOrbit_add_int_mul_pi, hillVariationOrbit_neg_left]

/-- Reflection symmetry $S_1$ relating $k\pi - \tau$ and $k\pi + \tau$:
$\bar{\bm{\rho}}(k\pi - \tau, m) =
  [\bar{\xi}(k\pi + \tau, m), -\bar{\eta}(k\pi + \tau, m), 0]^T$. -/
theorem hillVariationOrbit_int_mul_pi_sub_eq_add (k : ℤ) (τ m : ℝ) :
    hillVariationOrbit ((k : ℝ) * Real.pi - τ) m =
      !₂[hillVariationOrbit ((k : ℝ) * Real.pi + τ) m 0,
        -hillVariationOrbit ((k : ℝ) * Real.pi + τ) m 1, 0] := by
  have hadd : hillVariationOrbit ((k : ℝ) * Real.pi + τ) m = hillVariationOrbit τ m := by
    rw [add_comm]
    exact hillVariationOrbit_add_int_mul_pi τ m k
  rw [hadd, hillVariationOrbit_int_mul_pi_sub]

/-- Even-multiple reflection identity
$\bar{\bm{\rho}}(2 k \pi - \tau, m) = [\bar{\xi}(\tau, m), -\bar{\eta}(\tau, m), 0]^T$. -/
theorem hillVariationOrbit_two_mul_int_mul_pi_sub (k : ℤ) (τ m : ℝ) :
    hillVariationOrbit (2 * (k : ℝ) * Real.pi - τ) m =
      !₂[hillVariationOrbit τ m 0, -hillVariationOrbit τ m 1, 0] := by
  simpa [Int.cast_mul, Int.cast_ofNat, mul_assoc] using
    hillVariationOrbit_int_mul_pi_sub (2 * k) τ m

/-- Odd-multiple reflection identity
$\bar{\bm{\rho}}((2 k + 1)\pi - \tau, m) = [\bar{\xi}(\tau, m), -\bar{\eta}(\tau, m), 0]^T$. -/
theorem hillVariationOrbit_two_mul_int_add_one_mul_pi_sub (k : ℤ) (τ m : ℝ) :
    hillVariationOrbit ((2 * (k : ℝ) + 1) * Real.pi - τ) m =
      !₂[hillVariationOrbit τ m 0, -hillVariationOrbit τ m 1, 0] := by
  simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using
    hillVariationOrbit_int_mul_pi_sub (2 * k + 1) τ m

/-- Half-period reflection symmetry $S_2$ relating $k\pi + \pi / 2 - \tau$ and
$k\pi + \pi / 2 + \tau$. -/
theorem hillVariationOrbit_int_mul_pi_add_pi_div_two_sub (k : ℤ) (τ m : ℝ) :
    hillVariationOrbit ((k : ℝ) * Real.pi + Real.pi / 2 - τ) m =
      !₂[hillVariationOrbit ((k : ℝ) * Real.pi + Real.pi / 2 + τ) m 0,
        -hillVariationOrbit ((k : ℝ) * Real.pi + Real.pi / 2 + τ) m 1, 0] := by
  have harg : (k : ℝ) * Real.pi + Real.pi / 2 - τ =
      ((2 * k + 1 : ℤ) : ℝ) * Real.pi - ((k : ℝ) * Real.pi + Real.pi / 2 + τ) := by
    push_cast
    ring
  rw [harg, hillVariationOrbit_int_mul_pi_sub]

end Symmetries

/-! ### Parameter derivatives with respect to $m$ and $M$ -/

section Derivatives

/-- Derivative $\partial M / \partial m = (1 - m / 3)^{-2}$ of the Wintner parameter $M(m)$. -/
noncomputable def hvoParamMDeriv (m : ℝ) : ℝ :=
  (1 - m / 3) ^ (-2 : ℤ)

lemma hvoParamMDeriv_def (m : ℝ) : hvoParamMDeriv m = (1 - m / 3) ^ (-2 : ℤ) := by rfl

@[simp]
lemma hvoParamMDeriv_zero : hvoParamMDeriv 0 = 1 := by
  norm_num [hvoParamMDeriv_def]

/-- Derivative $\partial g_0 / \partial M = \frac{2}{3} M^{-1/3}$ of $g_0(M) = M^{2/3}$. -/
noncomputable def hvoFactorG0Deriv (M : ℝ) : ℝ :=
  (2 / 3 : ℝ) * M ^ (-(1 : ℝ) / 3)

lemma hvoFactorG0Deriv_def (M : ℝ) :
    hvoFactorG0Deriv M = (2 / 3 : ℝ) * M ^ (-(1 : ℝ) / 3) := by rfl

/-- Derivative $\partial a_0 / \partial m$ of the Hill variation orbit scale factor $a_0(m)$. -/
noncomputable def hvoScaleA0Deriv (m : ℝ) : ℝ :=
  hvoFactorG0Deriv (hvoParamM m) * hvoParamMDeriv m * hvoPolyD (hvoParamM m) +
    hvoFactorG0 (hvoParamM m) * hvoParamMDeriv m *
      ∑ p ∈ Finset.Icc (1 : ℕ) 9, (p : ℝ) * hvoCoeffD p * hvoParamM m ^ (p - 1)

lemma hvoScaleA0Deriv_def (m : ℝ) :
    hvoScaleA0Deriv m =
      hvoFactorG0Deriv (hvoParamM m) * hvoParamMDeriv m * hvoPolyD (hvoParamM m) +
        hvoFactorG0 (hvoParamM m) * hvoParamMDeriv m *
          ∑ p ∈ Finset.Icc (1 : ℕ) 9, (p : ℝ) * hvoCoeffD p * hvoParamM m ^ (p - 1) := by rfl

/-- Derivative $\partial b_n / \partial m$ of the Hill variation orbit Fourier coefficient
$b_n(m)$. -/
noncomputable def hvoCoeffBDeriv (n : ℤ) (m : ℝ) : ℝ :=
  hvoParamMDeriv m *
    ∑ p ∈ Finset.Icc (1 : ℕ) 9, (p : ℝ) * hvoCoeffC n p * hvoParamM m ^ (p - 1)

lemma hvoCoeffBDeriv_def (n : ℤ) (m : ℝ) :
    hvoCoeffBDeriv n m =
      hvoParamMDeriv m *
        ∑ p ∈ Finset.Icc (1 : ℕ) 9, (p : ℝ) * hvoCoeffC n p * hvoParamM m ^ (p - 1) := by rfl

@[simp]
lemma hvoCoeffBDeriv_zero_right (n : ℤ) : hvoCoeffBDeriv n 0 = 0 := by
  have hsum : (∑ p ∈ Finset.Icc (1 : ℕ) 9,
      (p : ℝ) * hvoCoeffC n p * (0 : ℝ) ^ (p - 1)) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases eq_or_ne p 1 with rfl | hp1
    · simp
    · have hp_lo : 1 ≤ p := (Finset.mem_Icc.mp hp).1
      have hp_pos : p - 1 ≠ 0 := by omega
      simp [zero_pow hp_pos]
  simp [hvoCoeffBDeriv_def, hsum]

/-- Partial derivative $\partial \bar{\bm{\rho}} / \partial m$ of Hill's variation orbit with
respect to $m$. -/
noncomputable def hillVariationOrbitDerivM (τ m : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[∑ n ∈ Finset.Icc (1 : ℕ) 4,
      (hvoCoeffBDeriv (n : ℤ) m + hvoCoeffBDeriv (-(n : ℤ)) m) * Real.cos (2 * (n : ℝ) * τ),
    ∑ n ∈ Finset.Icc (1 : ℕ) 4,
      (hvoCoeffBDeriv (n : ℤ) m - hvoCoeffBDeriv (-(n : ℤ)) m) * Real.sin (2 * (n : ℝ) * τ),
    0]

lemma hillVariationOrbitDerivM_def (τ m : ℝ) :
    hillVariationOrbitDerivM τ m =
      !₂[∑ n ∈ Finset.Icc (1 : ℕ) 4,
          (hvoCoeffBDeriv (n : ℤ) m + hvoCoeffBDeriv (-(n : ℤ)) m) * Real.cos (2 * (n : ℝ) * τ),
        ∑ n ∈ Finset.Icc (1 : ℕ) 4,
          (hvoCoeffBDeriv (n : ℤ) m - hvoCoeffBDeriv (-(n : ℤ)) m) * Real.sin (2 * (n : ℝ) * τ),
        0] := by rfl

@[simp]
lemma hillVariationOrbitDerivM_apply_zero (τ m : ℝ) :
    hillVariationOrbitDerivM τ m 0 =
      ∑ n ∈ Finset.Icc (1 : ℕ) 4,
        (hvoCoeffBDeriv (n : ℤ) m + hvoCoeffBDeriv (-(n : ℤ)) m) *
          Real.cos (2 * (n : ℝ) * τ) := by rfl

@[simp]
lemma hillVariationOrbitDerivM_apply_one (τ m : ℝ) :
    hillVariationOrbitDerivM τ m 1 =
      ∑ n ∈ Finset.Icc (1 : ℕ) 4,
        (hvoCoeffBDeriv (n : ℤ) m - hvoCoeffBDeriv (-(n : ℤ)) m) *
          Real.sin (2 * (n : ℝ) * τ) := by rfl

@[simp]
lemma hillVariationOrbitDerivM_apply_two (τ m : ℝ) :
    hillVariationOrbitDerivM τ m 2 = 0 := by rfl

@[simp]
lemma hillVariationOrbitDerivM_zero_right (τ : ℝ) :
    hillVariationOrbitDerivM τ 0 = 0 := by
  ext i
  fin_cases i <;> simp

private lemma hasDerivAt_poly_range_ten (c : ℕ → ℝ) (M : ℝ) :
    HasDerivAt (fun x ↦ ∑ p ∈ Finset.range 10, c p * x ^ p)
      (∑ p ∈ Finset.Icc (1 : ℕ) 9, (p : ℝ) * c p * M ^ (p - 1)) M := by
  have hrange : Finset.range 10 = insert 0 (Finset.Icc (1 : ℕ) 9) := by
    ext p
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Icc (1 : ℕ) 9 := by simp
  have hfun : (fun x ↦ ∑ p ∈ Finset.range 10, c p * x ^ p) =
      fun x ↦ c 0 + ∑ p ∈ Finset.Icc (1 : ℕ) 9, c p * x ^ p := by
    ext x
    rw [hrange, Finset.sum_insert h0_not_mem, pow_zero, mul_one]
  rw [hfun]
  have hsum : HasDerivAt (fun x ↦ ∑ p ∈ Finset.Icc (1 : ℕ) 9, c p * x ^ p)
      (∑ p ∈ Finset.Icc (1 : ℕ) 9, (p : ℝ) * c p * M ^ (p - 1)) M := by
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow p M).const_mul (c p)
  simpa using (hasDerivAt_const M (c 0)).fun_add hsum

/-- Exact derivative of the polynomial factor $\sum_{p=0}^9 d_p M^p$. -/
theorem hasDerivAt_hvoPolyD (M : ℝ) :
    HasDerivAt hvoPolyD
      (∑ p ∈ Finset.Icc (1 : ℕ) 9, (p : ℝ) * hvoCoeffD p * M ^ (p - 1)) M := by
  rw [show hvoPolyD = fun x ↦ ∑ p ∈ Finset.range 10, hvoCoeffD p * x ^ p from funext hvoPolyD_def]
  exact hasDerivAt_poly_range_ten hvoCoeffD M

/-- Exact derivative of $M(m) = m / (1 - m / 3)$ for $m \neq 3$. -/
theorem hasDerivAt_hvoParamM {m : ℝ} (hm : m ≠ 3) :
    HasDerivAt hvoParamM (hvoParamMDeriv m) m := by
  have hden_ne : 1 - m / 3 ≠ 0 := by
    intro h0
    apply hm
    linarith
  have hden : HasDerivAt (fun x : ℝ ↦ 1 - x / 3) (-(1 / 3 : ℝ)) m := by
    simpa using (hasDerivAt_const m (1 : ℝ)).fun_sub ((hasDerivAt_id' m).div_const (3 : ℝ))
  have hdiv : HasDerivAt hvoParamM ((1 * (1 - m / 3) - m * -(1 / 3 : ℝ)) / (1 - m / 3) ^ 2) m := by
    rw [show hvoParamM = fun y ↦ y / (1 - y / 3) from funext hvoParamM_def]
    exact (hasDerivAt_id' m).fun_div hden hden_ne
  refine hdiv.congr_deriv ?_
  rw [hvoParamMDeriv_def, zpow_neg, zpow_two]
  field_simp
  ring

/-- Exact derivative of $g_0(M) = M^{2/3}$ for $M > 0$. -/
theorem hasDerivAt_hvoFactorG0 {M : ℝ} (hM : 0 < M) :
    HasDerivAt hvoFactorG0 (hvoFactorG0Deriv M) M := by
  rw [show hvoFactorG0 = fun x ↦ x ^ ((2 : ℝ) / 3) from funext hvoFactorG0_def]
  have h := Real.hasDerivAt_rpow_const (x := M) (p := (2 : ℝ) / 3) (Or.inl hM.ne')
  refine h.congr_deriv ?_
  rw [hvoFactorG0Deriv_def]
  have hexp : (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 := by ring
  rw [hexp, mul_comm]

/-- Exact derivative of $a_0(m)$ with respect to $m$ on $0 < m < 3$. -/
theorem hasDerivAt_hvoScaleA0 {m : ℝ} (hm0 : 0 < m) (hm3 : m < 3) :
    HasDerivAt hvoScaleA0 (hvoScaleA0Deriv m) m := by
  have hm_ne : m ≠ 3 := hm3.ne
  have hM_pos : 0 < hvoParamM m := hvoParamM_pos hm0 hm3
  have hg : HasDerivAt (fun x ↦ hvoFactorG0 (hvoParamM x))
      (hvoFactorG0Deriv (hvoParamM m) * hvoParamMDeriv m) m :=
    (hasDerivAt_hvoFactorG0 hM_pos).comp m (hasDerivAt_hvoParamM hm_ne)
  have hp : HasDerivAt (fun x ↦ hvoPolyD (hvoParamM x))
      ((∑ p ∈ Finset.Icc (1 : ℕ) 9, (p : ℝ) * hvoCoeffD p * hvoParamM m ^ (p - 1)) *
        hvoParamMDeriv m) m :=
    (hasDerivAt_hvoPolyD (hvoParamM m)).comp m (hasDerivAt_hvoParamM hm_ne)
  have hmul : HasDerivAt hvoScaleA0
      (hvoFactorG0Deriv (hvoParamM m) * hvoParamMDeriv m * hvoPolyD (hvoParamM m) +
        hvoFactorG0 (hvoParamM m) *
          ((∑ p ∈ Finset.Icc (1 : ℕ) 9, (p : ℝ) * hvoCoeffD p * hvoParamM m ^ (p - 1)) *
            hvoParamMDeriv m)) m := by
    rw [show hvoScaleA0 = fun i ↦ hvoFactorG0 (hvoParamM i) * hvoPolyD (hvoParamM i) from
      funext hvoScaleA0_def]
    exact hg.fun_mul hp
  refine hmul.congr_deriv ?_
  rw [hvoScaleA0Deriv_def]
  ring

/-- Exact derivative of $b_n(m)$ with respect to $m$ for $m \neq 3$. -/
theorem hasDerivAt_hvoCoeffB (n : ℤ) {m : ℝ} (hm : m ≠ 3) :
    HasDerivAt (hvoCoeffB n) (hvoCoeffBDeriv n m) m := by
  rw [show hvoCoeffB n = (fun x ↦ ∑ p ∈ Finset.range 10, hvoCoeffC n p * x ^ p) ∘ hvoParamM from
    funext fun m' ↦ hvoCoeffB_def n m']
  have hp := (hasDerivAt_poly_range_ten (hvoCoeffC n) (hvoParamM m)).comp m
    (hasDerivAt_hvoParamM hm)
  refine hp.congr_deriv ?_
  rw [hvoCoeffBDeriv_def, mul_comm]

private lemma vec3_planar_eq (x y : ℝ) :
    (!₂[x, y, 0] : EuclideanSpace ℝ (Fin 3)) =
      x • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        y • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  fin_cases i <;> simp

/-- Exact partial derivative of $\bar{\bm{\rho}}(\tau, m)$ with respect to $m$ for $m \neq 3$. -/
theorem hasDerivAt_hillVariationOrbit_m (τ : ℝ) {m : ℝ} (hm : m ≠ 3) :
    HasDerivAt (fun m' ↦ hillVariationOrbit τ m') (hillVariationOrbitDerivM τ m) m := by
  have hx : HasDerivAt
      (fun m' ↦ ∑ n ∈ Finset.Icc (1 : ℕ) 4,
        (hvoCoeffB (n : ℤ) m' + hvoCoeffB (-(n : ℤ)) m') * Real.cos (2 * (n : ℝ) * τ))
      (∑ n ∈ Finset.Icc (1 : ℕ) 4,
        (hvoCoeffBDeriv (n : ℤ) m + hvoCoeffBDeriv (-(n : ℤ)) m) *
          Real.cos (2 * (n : ℝ) * τ)) m := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    exact ((hasDerivAt_hvoCoeffB (n : ℤ) hm).fun_add
      (hasDerivAt_hvoCoeffB (-(n : ℤ)) hm)).mul_const _
  have hy : HasDerivAt
      (fun m' ↦ ∑ n ∈ Finset.Icc (1 : ℕ) 4,
        (hvoCoeffB (n : ℤ) m' - hvoCoeffB (-(n : ℤ)) m') * Real.sin (2 * (n : ℝ) * τ))
      (∑ n ∈ Finset.Icc (1 : ℕ) 4,
        (hvoCoeffBDeriv (n : ℤ) m - hvoCoeffBDeriv (-(n : ℤ)) m) *
          Real.sin (2 * (n : ℝ) * τ)) m := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    exact ((hasDerivAt_hvoCoeffB (n : ℤ) hm).fun_sub
      (hasDerivAt_hvoCoeffB (-(n : ℤ)) hm)).mul_const _
  have hcomb := (hx.smul_const (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).fun_add
    (hy.smul_const (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)))
  have hfun : (fun m' ↦ hillVariationOrbit τ m') = fun m' ↦
      (∑ n ∈ Finset.Icc (1 : ℕ) 4,
        (hvoCoeffB (n : ℤ) m' + hvoCoeffB (-(n : ℤ)) m') * Real.cos (2 * (n : ℝ) * τ)) •
          (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      (∑ n ∈ Finset.Icc (1 : ℕ) 4,
        (hvoCoeffB (n : ℤ) m' - hvoCoeffB (-(n : ℤ)) m') * Real.sin (2 * (n : ℝ) * τ)) •
          (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
    ext m' i
    fin_cases i <;> simp
  rw [hfun]
  refine hcomb.congr_deriv ?_
  rw [hillVariationOrbitDerivM_def]
  exact (vec3_planar_eq _ _).symm

end Derivatives

/-! ### Exact gravitational-scale cancellation and small-$m$ asymptotics -/

section Asymptotics

/-- Smooth rational HR4BP gravitational mass-scale ratio
$(1 - m / 3)^2 / \bigl(\sum_{p=0}^9 d_p M(m)^p\bigr)^3$, equal to $m^2 / a_0(m)^3$ for
$0 < m < 3$ and extending smoothly across $m = 0$. -/
noncomputable def hvoMassScaleRatio (m : ℝ) : ℝ :=
  (1 - m / 3) ^ 2 / (hvoPolyD (hvoParamM m)) ^ 3

lemma hvoMassScaleRatio_def (m : ℝ) :
    hvoMassScaleRatio m = (1 - m / 3) ^ 2 / (hvoPolyD (hvoParamM m)) ^ 3 := by rfl

@[simp]
lemma hvoMassScaleRatio_zero : hvoMassScaleRatio 0 = 1 := by
  simp [hvoMassScaleRatio_def]

/-- Strict positivity of `hvoMassScaleRatio m` on $0 \le m \le 1 / 2$. -/
theorem hvoMassScaleRatio_pos {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 2) :
    0 < hvoMassScaleRatio m := by
  rw [hvoMassScaleRatio_def]
  have hnum : 0 < (1 - m / 3) ^ 2 := sq_pos_of_pos (by linarith)
  have hden : 0 < (hvoPolyD (hvoParamM m)) ^ 3 :=
    pow_pos (hvoPolyD_hvoParamM_pos_of_nonneg hm0 hm) 3
  exact div_pos hnum hden

/-- Exact cancellation of the fractional $m^{2/3}$ singularity: for all $0 < m < 3$,
$m^2 / a_0(m)^3 = (1 - m / 3)^2 / \bigl(\sum_{p=0}^9 d_p M(m)^p\bigr)^3$. -/
theorem div_hvoScaleA0_cube_eq_hvoMassScaleRatio {m : ℝ} (hm0 : 0 < m) (hm3 : m < 3) :
    m ^ 2 / (hvoScaleA0 m) ^ 3 = hvoMassScaleRatio m := by
  have hM : 0 < hvoParamM m := hvoParamM_pos hm0 hm3
  have hg3 : (hvoFactorG0 (hvoParamM m)) ^ 3 = (hvoParamM m) ^ 2 := by
    rw [hvoFactorG0_def, ← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    norm_num
  rw [hvoScaleA0_def, mul_pow, hg3, hvoMassScaleRatio_def, hvoParamM_def]
  have hm_ne : m ≠ 0 := hm0.ne'
  have hden_ne : 1 - m / 3 ≠ 0 := by linarith
  by_cases hD : hvoPolyD (m / (1 - m / 3)) = 0
  · simp [hD]
  · field_simp

/-- Continuity of `hvoMassScaleRatio` at $m = 0$. -/
theorem continuousAt_hvoMassScaleRatio_zero : ContinuousAt hvoMassScaleRatio 0 := by
  have hM : ContinuousAt hvoParamM 0 := (hasDerivAt_hvoParamM (by norm_num)).continuousAt
  have hD : ContinuousAt (fun m ↦ hvoPolyD (hvoParamM m)) 0 :=
    ((hasDerivAt_hvoPolyD (hvoParamM 0)).continuousAt).comp hM
  have hD3 : ContinuousAt (fun m ↦ (hvoPolyD (hvoParamM m)) ^ 3) 0 := hD.pow 3
  have hnum : ContinuousAt (fun m : ℝ ↦ (1 - m / 3) ^ 2) 0 := by fun_prop
  have hD3_ne : (hvoPolyD (hvoParamM 0)) ^ 3 ≠ 0 := by simp
  exact hnum.div hD3 hD3_ne

/-- Right-hand CR3BP limit $\lim_{m \to 0^+} m^2 / a_0(m)^3 = 1$. -/
theorem tendsto_div_hvoScaleA0_cube :
    Filter.Tendsto (fun m ↦ m ^ 2 / (hvoScaleA0 m) ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h_tendsto : Filter.Tendsto hvoMassScaleRatio (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa [hvoMassScaleRatio_zero] using
      continuousAt_hvoMassScaleRatio_zero.tendsto.mono_left nhdsWithin_le_nhds
  refine h_tendsto.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3)] with m hm
  exact (div_hvoScaleA0_cube_eq_hvoMassScaleRatio hm.1 hm.2).symm

/-- Convergence of Hill's variation orbit to zero as $m \to 0$:
$\lim_{m \to 0} \bar{\bm{\rho}}(\tau, m) = 0$. -/
theorem tendsto_hillVariationOrbit_zero (τ : ℝ) :
    Filter.Tendsto (fun m ↦ hillVariationOrbit τ m) (nhds 0) (nhds 0) := by
  simpa [hillVariationOrbit_zero_right] using
    (hasDerivAt_hillVariationOrbit_m τ (by norm_num : (0 : ℝ) ≠ 3)).continuousAt.tendsto


end Asymptotics

end Papers.arxiv_2402_19181

end
