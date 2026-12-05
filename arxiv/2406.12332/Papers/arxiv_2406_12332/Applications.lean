module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tewodros Amdeberhan and Roberto Tauraso, "Congruences for sums of MacMahon's $q$-Catalan
polynomials", arXiv:2406.12332 (2024), https://arxiv.org/abs/2406.12332. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_12332/README.md. -/

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Papers.arxiv_2406_12332.OddCase

/-!
# Trigonometric and Dirichlet Character Sum Consequences (`arXiv:2406.12332`, Section 6)

This module formalizes Section 6 (`\label{fini}`, lines 474--516) of Tewodros Amdeberhan and
Roberto Tauraso, *Congruences for sums of MacMahon's $q$-Catalan polynomials*
(`arXiv:2406.12332v1`), deriving two consequences of the odd-order cyclotomic rational sum identity
`\label{odd4}`:

1. **Circular-function identity** (`main.tex:477--487`): converting each summand of `\label{odd4}`
   at $q = e^{2\pi i / (3(2N - 1))}$ and $\omega = -q^{2(2N - 1)} = e^{\pi i / 3}$ into cosecants
   and cotangents with $x = \pi / (6N - 3)$, yielding
   $$\sum_{k=1}^{N-1} \bigl(\csc(2kx) + \cot((2N - 1 - k)x) - \cot((2N - 1 - 2k)x)\bigr) = 0.$$
2. **Discrete sawtooth expansion and Terence Tao's Dirichlet character sum identity**
   (`main.tex:496--516`): expanding $(1 - q^{6k})^{-1}$ via the discrete
   sawtooth Fourier identity, separating the cube-root and $(2N - 1)$-th root of unity factors when
   $3 \nmid (2N - 1)$, and proving unconditionally for every $N > 1$ with $3 \nmid (2N - 1)$ and
   every non-principal Dirichlet character $\chi$ modulo $2N - 1$ that
   $$\left(\sum_{j=0}^{2N-2} j \chi(6j + 1)\right)
     \left(\sum_{k=1}^{2N-2} \epsilon^{(2N-1)k} \chi(k)\right) =
     -\left(\sum_{j=0}^{2N-2} j \chi(6j + 2)\right)
     \left(\sum_{k=1-N}^{N-1} \epsilon^{2(2N-1)k + 2} \chi(k)\right),$$
   where $\epsilon = e^{2\pi i / 3}$, together with a concrete non-vacuity instantiation on the
   quadratic Dirichlet character modulo $5$ ($N = 3$).

## Main declarations

- `Papers.arxiv_2406_12332.exp_mul_I_div_one_sub_exp_two_mul_I`: complex exponential identity
  $e^{i\theta} / (1 - e^{2i\theta}) = i \csc(\theta) / 2$ for $\sin \theta \ne 0$.
- `Papers.arxiv_2406_12332.one_div_one_add_exp_two_mul_I`: complex exponential identity
  $1 / (1 + e^{2i\theta}) = \frac{1}{2} - \frac{i \tan \theta}{2}$ for $\cos \theta \ne 0$.
- `Papers.arxiv_2406_12332.tan_pi_div_two_sub_eq_cot`: cofunction identity $\tan(\pi / 2 - t) =
  \cot t$.
- `Papers.arxiv_2406_12332.odd4_summand_eq_three_term`: three-term partial-fraction decomposition
  $\frac{q^k(1 + \omega q^{3k})(1 - \omega q^k)}{1 - q^{6k}} =
  \frac{1 - \omega^2}{3}\left(\frac{q^k}{1 - q^{2k}} - \frac{1}{1 + \omega q^k} +
  \frac{1}{1 + \omega q^{2k}}\right)$.
- `Papers.arxiv_2406_12332.odd4_summand_eq_csc_add_tan_sub_tan`,
  `Papers.arxiv_2406_12332.odd4_summand_eq_csc_add_cot_sub_cot`: pointwise trigonometric
  conversions of the
  `\label{odd4}` summand at $q = e^{2\pi i / (3(2N - 1))}$.
- `Papers.arxiv_2406_12332.sum_csc_add_cot_sub_cot_eq_zero`: circular-function sum identity
  $\sum_{k=1}^{N-1} (\csc(2kx) + \cot((2N - 1 - k)x) - \cot((2N - 1 - 2k)x)) = 0$.
- `Papers.arxiv_2406_12332.one_div_one_sub_eq_neg_inv_mul_sum_sawtooth`: discrete sawtooth Fourier
  series
  identity $(1 - z)^{-1} = -m^{-1} \sum_{j=0}^{m-1} j z^j$ for $z^m = 1$, $z \ne 1$.
- `Papers.arxiv_2406_12332.odd4_expanded_numerator_eq_zero`,
  `Papers.arxiv_2406_12332.odd4_sawtooth_double_sum_eq_zero`,
  `Papers.arxiv_2406_12332.odd4_primitiveRoot_double_sum_eq`: expanded numerator form and
  double-sum root-of-unity
  reductions of `\label{odd4}`.
- `Papers.arxiv_2406_12332.dirichletCharacter_sum_identity`: non-principal Dirichlet character sum
  identity
  modulo $2N - 1$ for $N > 1$ with $3 \nmid (2N - 1)$.
- `Papers.arxiv_2406_12332.dirichletCharacter_sum_identity_mod_five`: concrete intended-domain
  instantiation at
  $N = 3$ ($2N - 1 = 5$) for the complex quadratic Dirichlet character modulo $5$.

## Source correspondence

- Trigonometric conversion helper identities (`main.tex:478--479`):
  `Papers.arxiv_2406_12332.exp_mul_I_div_one_sub_exp_two_mul_I`,
  `Papers.arxiv_2406_12332.one_div_one_add_exp_two_mul_I`,
  `Papers.arxiv_2406_12332.tan_pi_div_two_sub_eq_cot`.
- Pointwise summand conversion (`main.tex:480--485`):
  `Papers.arxiv_2406_12332.odd4_summand_eq_three_term`,
  `Papers.arxiv_2406_12332.odd4_summand_eq_csc_add_tan_sub_tan`,
  `Papers.arxiv_2406_12332.odd4_summand_eq_csc_add_cot_sub_cot`.
- Trigonometric sum identity (`main.tex:487`):
  `Papers.arxiv_2406_12332.sum_csc_add_cot_sub_cot_eq_zero`.
- Expanded numerator form of `\label{odd4}` (`main.tex:497`):
  `Papers.arxiv_2406_12332.odd4_expanded_numerator_eq_zero`.
- Discrete sawtooth Fourier series identity (`main.tex:499`):
  `Papers.arxiv_2406_12332.one_div_one_sub_eq_neg_inv_mul_sum_sawtooth`.
- Double-sum reductions (`main.tex:501, 504--505`):
  `Papers.arxiv_2406_12332.odd4_sawtooth_double_sum_eq_zero`,
  `Papers.arxiv_2406_12332.odd4_primitiveRoot_double_sum_eq`.
- Corollary 6.1, `\label{TaoConj}` (`main.tex:509--516`):
  `Papers.arxiv_2406_12332.dirichletCharacter_sum_identity`,
  `Papers.arxiv_2406_12332.dirichletCharacter_sum_identity_mod_five`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12332

section TrigonometricConversion

private lemma exp_theta_mul_I_parts (θ : ℝ) :
    let u : ℂ := Complex.exp (θ * Complex.I)
    Complex.exp (2 * (θ : ℂ) * Complex.I) = u ^ 2 ∧
      u = Real.cos θ + Real.sin θ * Complex.I ∧
      u⁻¹ = Real.cos θ - Real.sin θ * Complex.I := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2 * (θ : ℂ) * Complex.I = (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I by ring,
      Complex.exp_add, sq]
  · simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (θ : ℂ)
  · rw [← Complex.exp_neg, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    simpa [Complex.ofReal_cos, Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
      using Complex.exp_mul_I ((-θ : ℝ) : ℂ)

/-- For any real angle $\theta$ with $\sin \theta \ne 0$,
$\frac{e^{i\theta}}{1 - e^{2i\theta}} = \frac{i}{2 \sin \theta}$. -/
theorem exp_mul_I_div_one_sub_exp_two_mul_I (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    Complex.exp (θ * Complex.I) / (1 - Complex.exp (2 * θ * Complex.I)) =
      Complex.I / (2 * Real.sin θ) := by
  obtain ⟨hu2, hu_pos, hu_inv⟩ := exp_theta_mul_I_parts θ
  set u : ℂ := Complex.exp (θ * Complex.I)
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hden_eq : 1 - u ^ 2 = -2 * (Real.sin θ : ℂ) * Complex.I * u := by
    have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
    have hdiff : u - u⁻¹ = 2 * (Real.sin θ : ℂ) * Complex.I := by rw [hu_inv, hu_pos]; ring
    calc
      1 - u ^ 2 = -(u - u⁻¹) * u := by linear_combination -h1
      _ = -2 * (Real.sin θ : ℂ) * Complex.I * u := by rw [hdiff]; ring
  have hden_ne : 1 - u ^ 2 ≠ 0 := by
    rw [hden_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsinC) Complex.I_ne_zero)
      (Complex.exp_ne_zero _)
  rw [hu2, div_eq_div_iff hden_ne (mul_ne_zero two_ne_zero hsinC), hden_eq]
  calc
    u * (2 * (Real.sin θ : ℂ)) = -(Complex.I ^ 2) * 2 * (Real.sin θ : ℂ) * u := by
      rw [Complex.I_sq]; ring
    _ = Complex.I * (-2 * (Real.sin θ : ℂ) * Complex.I * u) := by ring

/-- For any real angle $\theta$ with $\cos \theta \ne 0$,
$\frac{1}{1 + e^{2i\theta}} = \frac{1}{2} - \frac{i \tan \theta}{2}$. -/
theorem one_div_one_add_exp_two_mul_I (θ : ℝ) (hcos : Real.cos θ ≠ 0) :
    (1 : ℂ) / (1 + Complex.exp (2 * θ * Complex.I)) =
      1 / 2 - Complex.I * Real.tan θ / 2 := by
  obtain ⟨hu2, hu_pos, hu_inv⟩ := exp_theta_mul_I_parts θ
  set u : ℂ := Complex.exp (θ * Complex.I)
  have hcosC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hden_eq : 1 + u ^ 2 = 2 * (Real.cos θ : ℂ) * u := by
    have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
    have hsum : u + u⁻¹ = 2 * (Real.cos θ : ℂ) := by rw [hu_inv, hu_pos]; ring
    calc
      1 + u ^ 2 = (u + u⁻¹) * u := by linear_combination -h1
      _ = 2 * (Real.cos θ : ℂ) * u := by rw [hsum]
  have hden_ne : 1 + u ^ 2 ≠ 0 := by
    rw [hden_eq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hcosC) (Complex.exp_ne_zero _)
  rw [hu2, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  apply mul_right_cancel₀ hden_ne
  rw [div_mul_cancel₀ _ hden_ne, hden_eq]
  have hrhs : (1 / 2 - Complex.I * ((Real.sin θ : ℂ) / (Real.cos θ : ℂ)) / 2) *
      (2 * (Real.cos θ : ℂ) * u) =
      ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) * u := by
    field_simp [hcosC]
  rw [hrhs, hu_pos]
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  calc
    1 = (Real.cos θ : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin θ : ℂ) ^ 2 := by
      rw [Complex.I_sq]; linear_combination -hsc
    _ = ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) *
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by ring

/-- Cofunction identity $\tan(\pi / 2 - t) = \cot t$ for all real $t$. -/
theorem tan_pi_div_two_sub_eq_cot (t : ℝ) : Real.tan (Real.pi / 2 - t) = Real.cot t :=
  (Real.tan_pi_div_two_sub t).trans (Real.tan_inv_eq_cot t)

private lemma three_term_pfd_aux {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ω z : K}
    (hω : 1 - ω + ω ^ 2 = 0) (hz6 : 1 - z ^ 6 ≠ 0) :
    z * (1 + ω * z ^ 3) * (1 - ω * z) / (1 - z ^ 6) =
      (1 - ω ^ 2) / 3 * (z / (1 - z ^ 2) - 1 / (1 + ω * z) + 1 / (1 + ω * z ^ 2)) := by
  have hfac6 : (1 - z ^ 2) * (1 + ω * z ^ 2) * (1 + ω * z) * (1 - ω * z) = 1 - z ^ 6 := by
    linear_combination (-z ^ 2 + z ^ 6 - ω * z ^ 4 + ω * z ^ 6) * hω
  have hprod : (1 - z ^ 2) * (1 + ω * z ^ 2) * (1 + ω * z) * (1 - ω * z) ≠ 0 := by rwa [hfac6]
  have h123 : (1 - z ^ 2) * (1 + ω * z ^ 2) * (1 + ω * z) ≠ 0 := left_ne_zero_of_mul hprod
  have hwm : 1 - ω * z ≠ 0 := right_ne_zero_of_mul hprod
  have hwp : 1 + ω * z ≠ 0 := right_ne_zero_of_mul h123
  have h12 : (1 - z ^ 2) * (1 + ω * z ^ 2) ≠ 0 := left_ne_zero_of_mul h123
  have hz2 : 1 - z ^ 2 ≠ 0 := left_ne_zero_of_mul h12
  have hwx2 : 1 + ω * z ^ 2 ≠ 0 := right_ne_zero_of_mul h12
  apply mul_right_cancel₀ h123
  have hlhs : z * (1 + ω * z ^ 3) * (1 - ω * z) / (1 - z ^ 6) *
      ((1 - z ^ 2) * (1 + ω * z ^ 2) * (1 + ω * z)) = z * (1 + ω * z ^ 3) := by
    rw [← hfac6, mul_div_mul_right _ _ hwm, div_mul_cancel₀ _ h123]
  rw [hlhs, mul_assoc ((1 - ω ^ 2) / 3), add_mul, sub_mul,
    show z / (1 - z ^ 2) * ((1 - z ^ 2) * (1 + ω * z ^ 2) * (1 + ω * z)) =
      (z / (1 - z ^ 2) * (1 - z ^ 2)) * ((1 + ω * z ^ 2) * (1 + ω * z)) by ring,
    div_mul_cancel₀ _ hz2,
    show 1 / (1 + ω * z) * ((1 - z ^ 2) * (1 + ω * z ^ 2) * (1 + ω * z)) =
      (1 / (1 + ω * z) * (1 + ω * z)) * ((1 - z ^ 2) * (1 + ω * z ^ 2)) by ring,
    div_mul_cancel₀ _ hwp,
    show 1 / (1 + ω * z ^ 2) * ((1 - z ^ 2) * (1 + ω * z ^ 2) * (1 + ω * z)) =
      (1 / (1 + ω * z ^ 2) * (1 + ω * z ^ 2)) * ((1 - z ^ 2) * (1 + ω * z)) by ring,
    div_mul_cancel₀ _ hwx2]
  apply mul_left_cancel₀ h3
  rw [← mul_assoc 3 ((1 - ω ^ 2) / 3), mul_div_cancel₀ _ h3]
  linear_combination (2 * z + ω * z + 2 * ω * z ^ 4 + ω ^ 2 * z ^ 4) * hω

/-- Three-term partial-fraction decomposition of the odd-case rational summand over any field `K`:
for $N > 0$, a primitive $(3(2N - 1))$-th root of unity $q \in K$, $\omega = -q^{2(2N - 1)}$, and
$1 \le k \le N - 1$,
$$\frac{q^k (1 + \omega q^{3k})(1 - \omega q^k)}{1 - q^{6k}} =
  \frac{1 - \omega^2}{3}\left(\frac{q^k}{1 - q^{2k}} - \frac{1}{1 + \omega q^k} +
  \frac{1}{1 + \omega q^{2k}}\right).$$ -/
theorem odd4_summand_eq_three_term {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) {k : ℕ} (hk : k ∈ Finset.Icc 1 (N - 1)) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) =
      (1 - ω ^ 2) / 3 *
        (q ^ k / (1 - q ^ (2 * k)) - 1 / (1 + ω * q ^ k) + 1 / (1 + ω * q ^ (2 * k))) := by
  dsimp only
  let m : ℕ := 2 * N - 1
  have hm_def : m = 2 * N - 1 := rfl
  let ω : K := -q ^ (2 * m)
  have hm : 0 < m := by omega
  have h3 : (3 : K) ≠ 0 := by
    have hu : q ^ m ≠ 1 := hq.pow_ne_one_of_pos_of_lt hm.ne' (by omega)
    have hu3 : (q ^ m) ^ 3 = 1 := by rw [← pow_mul, mul_comm, hq.pow_eq_one]
    intro h30
    have hcube : (q ^ m - 1) ^ 3 = 0 := by
      linear_combination hu3 - (q ^ m) ^ 2 * h30 + q ^ m * h30
    exact hu (sub_eq_zero.mp ((pow_eq_zero_iff (by omega : 3 ≠ 0)).mp hcube))
  have hω_cyclo : 1 - ω + ω ^ 2 = 0 := by
    have hω_cube : ω ^ 3 = -1 := by
      have hexp : (-q ^ (2 * m)) ^ 3 = -((q ^ (3 * m)) ^ 2) := by
        rw [Odd.neg_pow ⟨1, by ring⟩, ← pow_mul, ← pow_mul]; congr 2; ring
      rw [show ω ^ 3 = (-q ^ (2 * m)) ^ 3 from rfl, hexp, hq.pow_eq_one, one_pow]
    have hω1 : 1 + ω ≠ 0 := fun h0 ↦
      hq.pow_ne_one_of_pos_of_lt (by omega : 2 * m ≠ 0) (by omega) (by linear_combination -h0)
    exact (mul_eq_zero.mp (by linear_combination hω_cube :
      (1 + ω) * (1 - ω + ω ^ 2) = 0)).resolve_left hω1
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
  have hz6 : 1 - (q ^ k) ^ 6 ≠ 0 := by
    rw [← pow_mul, mul_comm k 6]
    exact sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
  simpa only [← pow_mul, mul_comm k 3, mul_comm k 6, mul_comm k 2] using
    three_term_pfd_aux h3 hω_cyclo hz6

private lemma isPrimitiveRoot_exp_three_mul (m : ℕ) (hm : 0 < m) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (3 * (m : ℂ)))) (3 * m) := by
  rw [show (3 * (m : ℂ)) = ((3 * m : ℕ) : ℂ) by push_cast; rfl]
  exact Complex.isPrimitiveRoot_exp (3 * m) (by omega)

private lemma omega_eq_exp_pi_div_three {N : ℕ} (hN : 0 < N) :
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 * (2 * N - 1 : ℕ)))
    (-q ^ (2 * (2 * N - 1))) = Complex.exp (Real.pi / 3 * Complex.I) := by
  dsimp only
  let m : ℕ := 2 * N - 1
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : 2 * N - 1 ≠ 0)
  rw [← Complex.exp_nat_mul]
  have hexp : ((2 * m : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (3 * (m : ℂ))) =
      Real.pi / 3 * Complex.I + Real.pi * Complex.I := by
    push_cast
    field_simp [hm]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- Pointwise conversion of the rational summand at $q = e^{2\pi i / (3(2N - 1))}$ and
$\omega = -q^{2(2N - 1)}$ into cosecant and tangent terms with $x = \pi / (6N - 3)$: for $N > 0$
and $1 \le k \le N - 1$,
$$\frac{q^k (1 + \omega q^{3k})(1 - \omega q^k)}{1 - q^{6k}} =
  \frac{i(1 - \omega^2)}{6}\left(\csc(2kx) + \tan\left(\frac{\pi}{6} + kx\right) -
  \tan\left(\frac{\pi}{6} + 2kx\right)\right).$$ -/
theorem odd4_summand_eq_csc_add_tan_sub_tan {N : ℕ} (hN : 0 < N) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 (N - 1)) :
    let x : ℝ := Real.pi / (6 * (N : ℝ) - 3)
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 * (2 * N - 1 : ℕ)))
    let ω : ℂ := -q ^ (2 * (2 * N - 1))
    q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) =
      Complex.I * (1 - ω ^ 2) / 6 *
        (((Real.sin (2 * (k : ℝ) * x))⁻¹ +
          Real.tan (Real.pi / 6 + (k : ℝ) * x) -
          Real.tan (Real.pi / 6 + 2 * (k : ℝ) * x) : ℝ) : ℂ) := by
  dsimp only
  let m : ℕ := 2 * N - 1
  set x : ℝ := Real.pi / (6 * (N : ℝ) - 3)
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 * (m : ℕ)))
  set ω : ℂ := -q ^ (2 * m)
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
  have hm_real : (3 * (m : ℝ)) = 6 * (N : ℝ) - 3 := by
    rw [show m = 2 * N - 1 from rfl, Nat.cast_sub (by omega : 1 ≤ 2 * N)]
    push_cast; ring
  have hden_pos : 0 < 6 * (N : ℝ) - 3 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hx_pos : 0 < x := div_pos Real.pi_pos hden_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hprim : IsPrimitiveRoot q (3 * m) :=
    isPrimitiveRoot_exp_three_mul m (by omega : 0 < 2 * N - 1)
  have h3t : q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) =
      (1 - ω ^ 2) / 3 *
        (q ^ k / (1 - q ^ (2 * k)) - 1 / (1 + ω * q ^ k) + 1 / (1 + ω * q ^ (2 * k))) :=
    odd4_summand_eq_three_term hN hprim hk
  rw [h3t]
  have hq_eq : q = Complex.exp (2 * (x : ℂ) * Complex.I) := by
    dsimp only [q, x]
    congr 1
    have hdenC : (6 * (N : ℂ) - 3) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have hmC : (3 * ((m : ℕ) : ℂ)) = 6 * (N : ℂ) - 3 := by exact_mod_cast hm_real
    rw [hmC]
    push_cast
    field_simp [hdenC]
  have hω_eq : ω = Complex.exp (Real.pi / 3 * Complex.I) := omega_eq_exp_pi_div_three hN
  have hqk : q ^ k = Complex.exp (((2 * (k : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    rw [hq_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq2k : q ^ (2 * k) = Complex.exp ((2 * ((2 * (k : ℝ) * x : ℝ) : ℂ)) * Complex.I) := by
    rw [hq_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hωqk : ω * q ^ k =
      Complex.exp ((2 * ((Real.pi / 6 + (k : ℝ) * x : ℝ) : ℂ)) * Complex.I) := by
    rw [hω_eq, hqk, ← Complex.exp_add]; congr 1; push_cast; ring
  have hωq2k : ω * q ^ (2 * k) =
      Complex.exp ((2 * ((Real.pi / 6 + 2 * (k : ℝ) * x : ℝ) : ℂ)) * Complex.I) := by
    rw [hω_eq, hq2k, ← Complex.exp_add]; congr 1; push_cast; ring
  have hk_bound : (k : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (k : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hkN
    rw [Nat.cast_sub hN, Nat.cast_one] at h1
    exact h1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hkx_pos : 0 < (k : ℝ) * x := mul_pos hk_pos hx_pos
  have hkx_lt : (k : ℝ) * x < Real.pi / 6 := by
    rw [show x = Real.pi / (6 * (N : ℝ) - 3) from rfl, ← mul_div_assoc,
      div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 6)]
    nlinarith
  have hsin_ne : Real.sin (2 * (k : ℝ) * x) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos1_ne : Real.cos (Real.pi / 6 + (k : ℝ) * x) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcos2_ne : Real.cos (Real.pi / 6 + 2 * (k : ℝ) * x) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  rw [hωqk, hωq2k, hqk, hq2k,
    exp_mul_I_div_one_sub_exp_two_mul_I (2 * (k : ℝ) * x) hsin_ne,
    one_div_one_add_exp_two_mul_I (Real.pi / 6 + (k : ℝ) * x) hcos1_ne,
    one_div_one_add_exp_two_mul_I (Real.pi / 6 + 2 * (k : ℝ) * x) hcos2_ne]
  push_cast
  ring

/-- Pointwise conversion of the rational summand at $q = e^{2\pi i / (3(2N - 1))}$ and
$\omega = -q^{2(2N - 1)}$ into cosecant and cotangent terms with $x = \pi / (6N - 3)$: for $N > 0$
and $1 \le k \le N - 1$,
$$\frac{q^k (1 + \omega q^{3k})(1 - \omega q^k)}{1 - q^{6k}} =
  \frac{i(1 - \omega^2)}{6}\bigl(\csc(2kx) + \cot((2N - 1 - k)x) -
  \cot((2N - 1 - 2k)x)\bigr).$$ -/
theorem odd4_summand_eq_csc_add_cot_sub_cot {N : ℕ} (hN : 0 < N) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 (N - 1)) :
    let x : ℝ := Real.pi / (6 * (N : ℝ) - 3)
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 * (2 * N - 1 : ℕ)))
    let ω : ℂ := -q ^ (2 * (2 * N - 1))
    q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) =
      Complex.I * (1 - ω ^ 2) / 6 *
        (((Real.sin (2 * (k : ℝ) * x))⁻¹ +
          Real.cot (((2 * N - 1 - k : ℕ) : ℝ) * x) -
          Real.cot (((2 * N - 1 - 2 * k : ℕ) : ℝ) * x) : ℝ) : ℂ) := by
  dsimp only
  rw [odd4_summand_eq_csc_add_tan_sub_tan hN hk]
  rcases Finset.mem_Icc.mp hk with ⟨_, hkN⟩
  set x : ℝ := Real.pi / (6 * (N : ℝ) - 3)
  have hden_ne : (6 * (N : ℝ) - 3) ≠ 0 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hmx : (2 * (N : ℝ) - 1) * x = Real.pi / 3 := by
    apply mul_right_cancel₀ hden_ne
    rw [mul_assoc, show x * (6 * (N : ℝ) - 3) = Real.pi from div_mul_cancel₀ _ hden_ne]
    ring
  have hang (t : ℕ) (ht : t ≤ 2 * N - 1) :
      Real.pi / 6 + (t : ℝ) * x = Real.pi / 2 - ((2 * N - 1 - t : ℕ) : ℝ) * x := by
    rw [Nat.cast_sub ht, Nat.cast_sub (by omega : 1 ≤ 2 * N)]
    push_cast; linarith
  rw [hang k (by omega), show 2 * (k : ℝ) * x = ((2 * k : ℕ) : ℝ) * x by push_cast; ring,
    hang (2 * k) (by omega), tan_pi_div_two_sub_eq_cot, tan_pi_div_two_sub_eq_cot]

/-- For every positive integer $N$ and $x = \pi / (6N - 3)$,
$$\sum_{k=1}^{N-1} \bigl((\sin(2kx))^{-1} + \cot((2N - 1 - k)x) -
  \cot((2N - 1 - 2k)x)\bigr) = 0.$$ -/
theorem sum_csc_add_cot_sub_cot_eq_zero {N : ℕ} (hN : 0 < N) :
    let x : ℝ := Real.pi / (6 * (N : ℝ) - 3)
    ∑ k ∈ Finset.Icc 1 (N - 1),
      ((Real.sin (2 * (k : ℝ) * x))⁻¹ +
        Real.cot (((2 * N - 1 - k : ℕ) : ℝ) * x) -
        Real.cot (((2 * N - 1 - 2 * k : ℕ) : ℝ) * x)) = 0 := by
  dsimp only
  let m : ℕ := 2 * N - 1
  have hm_def : m = 2 * N - 1 := rfl
  set x : ℝ := Real.pi / (6 * (N : ℝ) - 3)
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 * (m : ℕ)))
  set ω : ℂ := -q ^ (2 * m)
  have hprim : IsPrimitiveRoot q (3 * m) := isPrimitiveRoot_exp_three_mul m (by omega)
  have hodd4 : ∑ k ∈ Finset.Icc 1 (N - 1),
      q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) = 0 :=
    odd_case_odd4_field hN hprim
  have hconv (k : ℕ) (hk : k ∈ Finset.Icc 1 (N - 1)) :
      q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) =
        Complex.I * (1 - ω ^ 2) / 6 *
          (((Real.sin (2 * (k : ℝ) * x))⁻¹ +
            Real.cot (((m - k : ℕ) : ℝ) * x) -
            Real.cot (((m - 2 * k : ℕ) : ℝ) * x) : ℝ) : ℂ) :=
    odd4_summand_eq_csc_add_cot_sub_cot hN hk
  rw [Finset.sum_congr rfl hconv, ← Finset.mul_sum, ← Complex.ofReal_sum] at hodd4
  have hω_sq : ω ^ 2 = q ^ m := by
    have hexp : (-q ^ (2 * m)) ^ 2 = q ^ (3 * m + m) := by
      rw [neg_sq, ← pow_mul]; congr 1; omega
    rw [show ω ^ 2 = (-q ^ (2 * m)) ^ 2 from rfl, hexp, pow_add, hprim.pow_eq_one, one_mul]
  have h1ω2 : 1 - ω ^ 2 ≠ 0 := by
    rw [hω_sq]
    exact sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt (by omega : m ≠ 0) (by omega)).symm
  have hcoef : Complex.I * (1 - ω ^ 2) / 6 ≠ 0 :=
    div_ne_zero (mul_ne_zero Complex.I_ne_zero h1ω2) (by norm_num)
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hodd4).resolve_left hcoef)

end TrigonometricConversion

section SawtoothAndDoubleSum

private lemma one_sub_mul_geom_sum {R : Type*} [CommRing R] (m : ℕ) (z : R) :
    (1 - z) * ∑ j ∈ Finset.range m, z ^ j = 1 - z ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma one_sub_mul_sawtooth_sum {R : Type*} [CommRing R] (m : ℕ) (z : R) :
    (1 - z) * ∑ j ∈ Finset.range m, (j : R) * z ^ j =
      (∑ j ∈ Finset.range m, z ^ j) - (m : R) * z ^ m - (1 - z ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Discrete sawtooth Fourier series identity over a field `K`: if $m \ne 0$ in `K`, $z^m = 1$,
and $z \ne 1$, then $(1 - z)^{-1} = -m^{-1} \sum_{j=0}^{m-1} j z^j$. -/
theorem one_div_one_sub_eq_neg_inv_mul_sum_sawtooth {K : Type*} [Field K] {m : ℕ}
    (hm : (m : K) ≠ 0) {z : K} (hzm : z ^ m = 1) (hz1 : z ≠ 1) :
    (1 - z)⁻¹ = -(m : K)⁻¹ * ∑ j ∈ Finset.range m, (j : K) * z ^ j := by
  have hz_sub : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hgeom : ∑ j ∈ Finset.range m, z ^ j = 0 := by
    have hg := one_sub_mul_geom_sum m z
    rw [hzm, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_left hz_sub
  have hsaw := one_sub_mul_sawtooth_sum m z
  rw [hgeom, hzm, sub_self, mul_one, zero_sub, sub_zero] at hsaw
  apply mul_left_cancel₀ hz_sub
  rw [mul_inv_cancel₀ hz_sub,
    show (1 - z) * (-(m : K)⁻¹ * ∑ j ∈ Finset.range m, (j : K) * z ^ j) =
      -(m : K)⁻¹ * ((1 - z) * ∑ j ∈ Finset.range m, (j : K) * z ^ j) by ring,
    hsaw, neg_mul_neg, inv_mul_cancel₀ hm]

private lemma sawtooth_weighted_sum_eq {K : Type*} [Field K] {m : ℕ} (hm : (m : K) ≠ 0) {z c : K}
    (hzm : z ^ m = 1) (hz1 : z ≠ 1) :
    ∑ j ∈ Finset.range m, (j : K) * (z ^ j * c) = -(m : K) * (c / (1 - z)) := by
  have hsaw := one_div_one_sub_eq_neg_inv_mul_sum_sawtooth hm hzm hz1
  have h1 : ∑ j ∈ Finset.range m, (j : K) * z ^ j = -(m : K) * (1 - z)⁻¹ := by
    calc
      ∑ j ∈ Finset.range m, (j : K) * z ^ j =
          -(m : K) * (-(m : K)⁻¹ * ∑ j ∈ Finset.range m, (j : K) * z ^ j) := by
        rw [← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hm, one_mul]
      _ = -(m : K) * (1 - z)⁻¹ := by rw [← hsaw]
  have hfac (j : ℕ) : (j : K) * (z ^ j * c) = ((j : K) * z ^ j) * c := by ring
  simp_rw [hfac]
  rw [← Finset.sum_mul, h1, div_eq_mul_inv]
  ring

private lemma odd4_numerator_expand_aux {R : Type*} [CommRing R] {ε z : R} (hε : ε ^ 3 = 1) :
    z * (1 + (-ε ^ 2) * z ^ 3) * (1 - (-ε ^ 2) * z) =
      z + ε ^ 2 * z ^ 2 - ε ^ 2 * z ^ 4 - ε * z ^ 5 := by
  linear_combination -ε * z ^ 5 * hε

/-- Expanded-numerator form of the odd-order cyclotomic sum identity: for $N > 0$,
$q = e^{2\pi i / (3(2N - 1))}$, and $\epsilon = e^{2\pi i / 3}$,
$$\sum_{k=1}^{N-1} \frac{q^k + \epsilon^2 q^{2k} - \epsilon^2 q^{4k} - \epsilon q^{5k}}
  {1 - q^{6k}} = 0.$$ -/
theorem odd4_expanded_numerator_eq_zero {N : ℕ} (hN : 0 < N) :
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 * (2 * N - 1 : ℕ)))
    let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    ∑ k ∈ Finset.Icc 1 (N - 1),
      (q ^ k + ε ^ 2 * q ^ (2 * k) - ε ^ 2 * q ^ (4 * k) - ε * q ^ (5 * k)) /
        (1 - q ^ (6 * k)) = 0 := by
  dsimp only
  let m : ℕ := 2 * N - 1
  have hm_def : m = 2 * N - 1 := rfl
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 * (m : ℕ)))
  set ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hprim : IsPrimitiveRoot q (3 * m) := isPrimitiveRoot_exp_three_mul m (by omega)
  have hqm : q ^ m = ε := by
    dsimp only [q, ε]
    rw [← Complex.exp_nat_mul]; congr 1
    have hmC : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hmC]
  have hε3 : ε ^ 3 = 1 := (Complex.isPrimitiveRoot_exp 3 (by omega)).pow_eq_one
  have hodd4 : ∑ k ∈ Finset.Icc 1 (N - 1),
      q ^ k * (1 + (-q ^ (2 * m)) * q ^ (3 * k)) * (1 - (-q ^ (2 * m)) * q ^ k) /
        (1 - q ^ (6 * k)) = 0 := odd_case_odd4_field hN hprim
  rw [show -q ^ (2 * m) = -ε ^ 2 by rw [show 2 * m = m * 2 by ring, pow_mul, hqm]] at hodd4
  have hterm (k : ℕ) (_ : k ∈ Finset.Icc 1 (N - 1)) :
      (q ^ k + ε ^ 2 * q ^ (2 * k) - ε ^ 2 * q ^ (4 * k) - ε * q ^ (5 * k)) /
        (1 - q ^ (6 * k)) =
        q ^ k * (1 + (-ε ^ 2) * q ^ (3 * k)) * (1 - (-ε ^ 2) * q ^ k) / (1 - q ^ (6 * k)) := by
    congr 1
    simpa only [← pow_mul, mul_comm k 2, mul_comm k 3, mul_comm k 4, mul_comm k 5] using
      (odd4_numerator_expand_aux (z := q ^ k) hε3).symm
  rwa [Finset.sum_congr rfl hterm]

/-- Discrete-sawtooth double-sum form of the odd-order cyclotomic identity: for $N > 0$,
$q = e^{2\pi i / (3(2N - 1))}$, and $\epsilon = e^{2\pi i / 3}$,
$$\sum_{j=0}^{2N-2} j \sum_{k=1}^{N-1}
  \bigl(q^{(6j + 1)k} + \epsilon^2 q^{(6j + 2)k} - \epsilon^2 q^{(6j + 4)k} -
    \epsilon q^{(6j + 5)k}\bigr) = 0.$$ -/
theorem odd4_sawtooth_double_sum_eq_zero {N : ℕ} (hN : 0 < N) :
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 * (2 * N - 1 : ℕ)))
    let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    ∑ j ∈ Finset.range (2 * N - 1), (j : ℂ) *
      ∑ k ∈ Finset.Icc 1 (N - 1),
        (q ^ ((6 * j + 1) * k) + ε ^ 2 * q ^ ((6 * j + 2) * k) -
          ε ^ 2 * q ^ ((6 * j + 4) * k) - ε * q ^ ((6 * j + 5) * k)) = 0 := by
  dsimp only
  let m : ℕ := 2 * N - 1
  have hm_def : m = 2 * N - 1 := rfl
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 * (m : ℕ)))
  set ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprim : IsPrimitiveRoot q (3 * m) := isPrimitiveRoot_exp_three_mul m (by omega)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 (N - 1)) :
      ∑ j ∈ Finset.range m, (j : ℂ) *
          (q ^ ((6 * j + 1) * k) + ε ^ 2 * q ^ ((6 * j + 2) * k) -
            ε ^ 2 * q ^ ((6 * j + 4) * k) - ε * q ^ ((6 * j + 5) * k)) =
        -(m : ℂ) *
          ((q ^ k + ε ^ 2 * q ^ (2 * k) - ε ^ 2 * q ^ (4 * k) - ε * q ^ (5 * k)) /
            (1 - q ^ (6 * k))) := by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hzm : (q ^ (6 * k)) ^ m = 1 := by
      rw [← pow_mul, show 6 * k * m = 3 * m * (2 * k) by ring, pow_mul, hprim.pow_eq_one, one_pow]
    have hz1 : q ^ (6 * k) ≠ 1 := fun h1 ↦ by
      have hdvd : 3 * m ∣ 6 * k := hprim.dvd_of_pow_eq_one (6 * k) h1
      have hdvd2 : m ∣ 2 * k := by
        rcases hdvd with ⟨c, hc⟩
        exact ⟨c, Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) (by linear_combination hc)⟩
      have hcop : Nat.Coprime m 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      have hle := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdvd2)
      omega
    have hfac (j : ℕ) :
        q ^ ((6 * j + 1) * k) + ε ^ 2 * q ^ ((6 * j + 2) * k) -
          ε ^ 2 * q ^ ((6 * j + 4) * k) - ε * q ^ ((6 * j + 5) * k) =
        (q ^ (6 * k)) ^ j *
          (q ^ k + ε ^ 2 * q ^ (2 * k) - ε ^ 2 * q ^ (4 * k) - ε * q ^ (5 * k)) := by
      have hp (a : ℕ) : q ^ ((6 * j + a) * k) = (q ^ (6 * k)) ^ j * q ^ (a * k) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [hp 1, hp 2, hp 4, hp 5, one_mul]; ring
    simp_rw [hfac]
    exact sawtooth_weighted_sum_eq hmC hzm hz1
  have hexp0 : ∑ k ∈ Finset.Icc 1 (N - 1),
      (q ^ k + ε ^ 2 * q ^ (2 * k) - ε ^ 2 * q ^ (4 * k) - ε * q ^ (5 * k)) /
        (1 - q ^ (6 * k)) = 0 := odd4_expanded_numerator_eq_zero hN
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hexp0, mul_zero]

private lemma pow_eq_of_mod_three_eq {M : Type*} [Monoid M] {ε : M} (hε : ε ^ 3 = 1)
    {a b : ℕ} (hab : a % 3 = b % 3) : ε ^ a = ε ^ b := by
  rw [← Nat.div_add_mod a 3, ← Nat.div_add_mod b 3, hab, pow_add, pow_add, pow_mul, pow_mul]
  simp only [hε, one_pow, one_mul]

private lemma cube_root_pow_sq_of_not_dvd {M : Type*} [Monoid M] {ε : M} (hε : ε ^ 3 = 1)
    {m : ℕ} (h3 : ¬ 3 ∣ m) : ε ^ (m * m) = ε := by
  have hm : (m * m) % 3 = 1 % 3 := by
    rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with h | h <;> simp [Nat.mul_mod, h]
  simpa only [pow_one] using pow_eq_of_mod_three_eq hε hm

private lemma decomposed_summand_eq {R : Type*} [CommRing R] {ε ζ : R} (hε : ε ^ 3 = 1)
    (m j k : ℕ) :
    let q : R := ε ^ m * ζ
    ε ^ (m * k) * ζ ^ ((6 * j + 1) * k) + ε ^ (2 * m * k + 2) * ζ ^ ((6 * j + 2) * k) -
        ε ^ (m * k + 2) * ζ ^ ((6 * j + 4) * k) -
        ε ^ (2 * m * k + 1) * ζ ^ ((6 * j + 5) * k) =
      (q ^ (6 * k)) ^ j *
        (q ^ k * (1 + (-ε ^ 2) * q ^ (3 * k)) * (1 - (-ε ^ 2) * q ^ k)) := by
  dsimp only
  set q : R := ε ^ m * ζ
  have h1 : q ^ ((6 * j + 1) * k) + ε ^ 2 * q ^ ((6 * j + 2) * k) -
      ε ^ 2 * q ^ ((6 * j + 4) * k) - ε * q ^ ((6 * j + 5) * k) =
      (q ^ (6 * k)) ^ j *
        (q ^ k * (1 + (-ε ^ 2) * q ^ (3 * k)) * (1 - (-ε ^ 2) * q ^ k)) := by
    have hpow (a : ℕ) : q ^ ((6 * j + a) * k) = (q ^ (6 * k)) ^ j * (q ^ k) ^ a := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    rw [hpow 1, hpow 2, hpow 4, hpow 5, pow_one,
      show q ^ (3 * k) = (q ^ k) ^ 3 by rw [← pow_mul, mul_comm],
      odd4_numerator_expand_aux hε]
    ring
  rw [← h1]
  have hqpow (n : ℕ) : q ^ n = ε ^ (m * n) * ζ ^ n := by
    rw [show q = ε ^ m * ζ from rfl, mul_pow, ← pow_mul]
  rw [hqpow, hqpow, hqpow, hqpow]
  have he1 : ε ^ (m * ((6 * j + 1) * k)) = ε ^ (m * k) :=
    pow_eq_of_mod_three_eq hε (by
      rw [show m * ((6 * j + 1) * k) = 3 * (2 * m * j * k) + m * k by ring,
        Nat.mul_add_mod_self_left])
  have he2 : ε ^ 2 * ε ^ (m * ((6 * j + 2) * k)) = ε ^ (2 * m * k + 2) := by
    rw [← pow_add]
    exact pow_eq_of_mod_three_eq hε (by
      rw [show 2 + m * ((6 * j + 2) * k) = 3 * (2 * m * j * k) + (2 * m * k + 2) by ring,
        Nat.mul_add_mod_self_left])
  have he4 : ε ^ 2 * ε ^ (m * ((6 * j + 4) * k)) = ε ^ (m * k + 2) := by
    rw [← pow_add]
    exact pow_eq_of_mod_three_eq hε (by
      rw [show 2 + m * ((6 * j + 4) * k) = 3 * (2 * m * j * k + m * k) + (m * k + 2) by ring,
        Nat.mul_add_mod_self_left])
  have he5 : ε * ε ^ (m * ((6 * j + 5) * k)) = ε ^ (2 * m * k + 1) := by
    rw [← pow_succ']
    exact pow_eq_of_mod_three_eq hε (by
      rw [show m * ((6 * j + 5) * k) + 1 = 3 * (2 * m * j * k + m * k) + (2 * m * k + 1) by ring,
        Nat.mul_add_mod_self_left])
  rw [he1, ← mul_assoc (ε ^ 2), he2, ← mul_assoc (ε ^ 2), he4, ← mul_assoc ε, he5]

private lemma coprime_six_odd_of_not_dvd {N : ℕ} (h3 : ¬ 3 ∣ (2 * N - 1)) :
    Nat.Coprime 6 (2 * N - 1) := by
  have h2 : Nat.Coprime 2 (2 * N - 1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h3' : Nat.Coprime 3 (2 * N - 1) := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3
  simpa only [show 2 * 3 = 6 from rfl] using h2.mul_left h3'

private lemma dvd_mul_iff_div_gcd_dvd {m : ℕ} (hm : 0 < m) (r n : ℕ) :
    m ∣ r * n ↔ (m / Nat.gcd r m) ∣ n := by
  let g : ℕ := Nat.gcd r m
  have hg : 0 < g := Nat.gcd_pos_of_pos_right r hm
  have hm_eq : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right r m)
  have hr_eq : g * (r / g) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r m)
  have hcop : Nat.Coprime (r / g) (m / g) := Nat.coprime_div_gcd_div_gcd hg
  calc
    m ∣ r * n ↔ g * (m / g) ∣ g * ((r / g) * n) := by rw [hm_eq, ← mul_assoc, hr_eq]
    _ ↔ (m / g) ∣ (r / g) * n := mul_dvd_mul_iff_left hg.ne'
    _ ↔ (m / g) ∣ n := ⟨hcop.symm.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h _⟩

private lemma sum_not_dvd_odd_bijection {M : Type*} [AddCommGroup M] (g : ℕ → M) {N d : ℕ}
    (hN : 0 < N) (hd : d ∣ 2 * N - 1) :
    ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ ¬ d ∣ k),
      (g (2 * k) + g (2 * N - 1 - 2 * k) - g k - g (2 * N - 1 - k)) = 0 := by
  let m : ℕ := 2 * N - 1
  have hm_def : m = 2 * N - 1 := rfl
  let P : ℕ → Prop := fun k ↦ ¬ d ∣ k
  have hd_sub (y : ℕ) (hy : d ∣ y) : d ∣ m - y := by
    rcases hd with ⟨a, ha⟩; rcases hy with ⟨b, hb⟩
    exact ⟨a - b, by rw [Nat.mul_sub, ← ha, ← hb]⟩
  have hP_refl (x : ℕ) (hx : x ∈ Finset.Icc 1 (2 * N - 2)) : P x ↔ P (m - x) := by
    have hxle : x ≤ m := by have := (Finset.mem_Icc.mp hx).2; omega
    refine not_congr ⟨hd_sub x, fun hsub ↦ ?_⟩
    exact (show m - (m - x) = x by omega) ▸ hd_sub (m - x) hsub
  have hP_mul2 (k : ℕ) : P k ↔ P (2 * k) := by
    have hnot2 : ¬ 2 ∣ d := fun h2d ↦ (by omega : ¬ 2 ∣ 2 * N - 1) (dvd_trans h2d hd)
    have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
    exact not_congr ⟨fun hk ↦ dvd_mul_of_dvd_right hk 2, hcop.dvd_of_dvd_mul_left⟩
  set S := (Finset.Icc 1 (N - 1)).filter P
  set T := (Finset.Icc 1 (2 * N - 2)).filter P
  have hpart1 : ∑ x ∈ T, g x = (∑ k ∈ S, g k) + ∑ k ∈ S, g (m - k) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun x ↦ x ≤ N - 1)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x; simp only [T, S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨⟨h1, _⟩, hP⟩, hle⟩ ↦ ⟨⟨h1, hle⟩, hP⟩,
        fun ⟨⟨h1, hle⟩, hP⟩ ↦ ⟨⟨⟨h1, by omega⟩, hP⟩, hle⟩⟩
    · symm
      refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkI, hkP⟩
        rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkN⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
          by omega⟩, (hP_refl k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)).mp hkP⟩, by omega⟩
      · intro a ha b hb hab
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1 with ⟨_, haN⟩
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1 with ⟨_, hbN⟩
        omega
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyT, hygt⟩
        rcases Finset.mem_filter.mp hyT with ⟨hyI, hyP⟩
        rcases Finset.mem_Icc.mp hyI with ⟨hy1, hy2N⟩
        exact ⟨m - y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          (hP_refl y hyI).mp hyP⟩, by omega⟩
  have hpart2 : ∑ x ∈ T, g x = (∑ k ∈ S, g (2 * k)) + ∑ k ∈ S, g (m - 2 * k) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun x ↦ x % 2 = 0)]
    congr 1
    · symm
      refine Finset.sum_bij (fun k _ ↦ 2 * k) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkI, hkP⟩
        rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkN⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
          by omega⟩, (hP_mul2 k).mp hkP⟩, by omega⟩
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyT, hyeven⟩
        rcases Finset.mem_filter.mp hyT with ⟨hyI, hyP⟩
        rcases Finset.mem_Icc.mp hyI with ⟨hy1, hy2N⟩
        have hkI : y / 2 ∈ Finset.Icc 1 (N - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hy_eq : 2 * (y / 2) = y := by omega
        exact ⟨y / 2, Finset.mem_filter.mpr ⟨hkI, (hP_mul2 (y / 2)).mpr (hy_eq.symm ▸ hyP)⟩, hy_eq⟩
    · symm
      refine Finset.sum_bij (fun k _ ↦ m - 2 * k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkI, hkP⟩
        rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkN⟩
        have h2kI : 2 * k ∈ Finset.Icc 1 (2 * N - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
          by omega⟩, (hP_refl (2 * k) h2kI).mp ((hP_mul2 k).mp hkP)⟩, by omega⟩
      · intro a ha b hb hab
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1 with ⟨_, haN⟩
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1 with ⟨_, hbN⟩
        omega
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyT, hyodd⟩
        rcases Finset.mem_filter.mp hyT with ⟨hyI, hyP⟩
        rcases Finset.mem_Icc.mp hyI with ⟨hy1, hy2N⟩
        let k := (m - y) / 2
        have hk2_eq : 2 * k = m - y := by omega
        have hkI : k ∈ Finset.Icc 1 (N - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨hkI,
          (hP_mul2 k).mpr (hk2_eq.symm ▸ (hP_refl y hyI).mp hyP)⟩, by omega⟩
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hpart2, hpart1]
  abel

private lemma filtered_not_dvd_odd4_eq_zero {N : ℕ} (hN : 0 < N) {d : ℕ} (hd : d ∣ (2 * N - 1))
    {q : ℂ} (hq0 : q ≠ 0) (hq3m : q ^ (3 * (2 * N - 1)) = 1) (hqm_ne : q ^ (2 * N - 1) ≠ 1)
    (hq6k : ∀ k ∈ Finset.Icc 1 (N - 1), ¬ d ∣ k → q ^ (6 * k) ≠ 1) :
    let ω : ℂ := -q ^ (2 * (2 * N - 1))
    ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ ¬ d ∣ k),
      q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) = 0 := by
  dsimp only
  let m : ℕ := 2 * N - 1
  have hm_def : m = 2 * N - 1 := rfl
  set ω : ℂ := -q ^ (2 * m)
  have hω_sq : ω ^ 2 = q ^ m := by
    have hexp : (-q ^ (2 * m)) ^ 2 = q ^ (3 * m + m) := by
      rw [neg_sq, ← pow_mul]; congr 1; omega
    rw [show ω ^ 2 = (-q ^ (2 * m)) ^ 2 from rfl, hexp, pow_add, hq3m, one_mul]
  have hω_cube : ω ^ 3 = -1 := by
    have hexp : (-q ^ (2 * m)) ^ 3 = -((q ^ (3 * m)) ^ 2) := by
      rw [Odd.neg_pow ⟨1, by ring⟩, ← pow_mul, ← pow_mul]; congr 2; ring
    rw [show ω ^ 3 = (-q ^ (2 * m)) ^ 3 from rfl, hexp, hq3m, one_pow]
  have hω1 : 1 + ω ≠ 0 := fun h0 ↦ hqm_ne <| by
    have hq2m : q ^ (2 * m) = 1 := by linear_combination -h0
    calc
      q ^ m = q ^ (3 * m) * (q ^ (2 * m))⁻¹ := by
        rw [show 3 * m = m + 2 * m by ring, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hq0)]
      _ = 1 := by rw [hq3m, hq2m, inv_one, mul_one]
  have hω_cyclo : 1 - ω + ω ^ 2 = 0 :=
    (mul_eq_zero.mp (by linear_combination hω_cube : (1 + ω) * (1 - ω + ω ^ 2) = 0)).resolve_left
      hω1
  have hcompl (t : ℕ) (ht : t ≤ m) : 1 + ω * q ^ t = 1 - q⁻¹ ^ (m - t) := by
    have hmul : (ω * q ^ t + q⁻¹ ^ (m - t)) * q ^ (m - t) = 0 := by
      rw [add_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hq0), mul_assoc, ← pow_add,
        Nat.add_sub_of_le ht, ← hω_sq]
      linear_combination hω_cube
    linear_combination (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ hq0)
  set g : ℕ → ℂ := fun t ↦ 1 / (1 - q⁻¹ ^ t)
  have hterm (k : ℕ) (hk : k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ ¬ d ∣ k)) :
      q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) =
        (1 - ω ^ 2) / 3 * (g (2 * k) + g (m - 2 * k) - g k - g (m - k)) := by
    rcases Finset.mem_filter.mp hk with ⟨hkI, hnd⟩
    rcases Finset.mem_Icc.mp hkI with ⟨_, hkN⟩
    have hz6 : 1 - (q ^ k) ^ 6 ≠ 0 := by
      rw [← pow_mul, mul_comm k 6]; exact sub_ne_zero.mpr (hq6k k hkI hnd).symm
    have hpfd := three_term_pfd_aux (by norm_num : (3 : ℂ) ≠ 0) hω_cyclo hz6
    rw [show q ^ (3 * k) = (q ^ k) ^ 3 by rw [← pow_mul, mul_comm],
      show q ^ (6 * k) = (q ^ k) ^ 6 by rw [← pow_mul, mul_comm], hpfd,
      show (q ^ k) ^ 2 = q ^ (2 * k) by rw [← pow_mul, mul_comm]]
    have h12 : q ^ k / (1 - q ^ (2 * k)) = g (2 * k) - g k := by
      have hdiv_id {x y : ℂ} (hxy : x * y = 1) (hx2 : 1 - x ^ 2 ≠ 0) (hx1 : 1 - x ≠ 0)
          (hy2 : 1 - y ^ 2 ≠ 0) : y / (1 - y ^ 2) = 1 / (1 - x ^ 2) - 1 / (1 - x) := by
        rw [div_sub_div _ _ hx2 hx1, div_eq_div_iff hy2 (mul_ne_zero hx2 hx1)]
        linear_combination -(1 - x) * (y + x) * hxy
      have hfac6 : (1 - (q ^ k) ^ 2) * (1 + ω * (q ^ k) ^ 2) *
          (1 + ω * q ^ k) * (1 - ω * q ^ k) = 1 - (q ^ k) ^ 6 := by
        linear_combination (-(q ^ k) ^ 2 + (q ^ k) ^ 6 - ω * (q ^ k) ^ 4 + ω * (q ^ k) ^ 6) *
          hω_cyclo
      have hy2 : 1 - (q ^ k) ^ 2 ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (hfac6.symm ▸ hz6)))
      have hxy : q⁻¹ ^ k * q ^ k = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hq0)]
      have hx2 : 1 - (q⁻¹ ^ k) ^ 2 ≠ 0 := fun h0 ↦ hy2 <| by
        have hm1 : (1 - (q⁻¹ ^ k) ^ 2) * (q ^ k) ^ 2 = 0 := by rw [h0, zero_mul]
        have hm2 : (1 - (q⁻¹ ^ k) ^ 2) * (q ^ k) ^ 2 = (q ^ k) ^ 2 - 1 := by
          linear_combination -(q⁻¹ ^ k * q ^ k + 1) * hxy
        linear_combination -hm1 + hm2
      have hx1 : 1 - q⁻¹ ^ k ≠ 0 := left_ne_zero_of_mul
        (by rwa [show (1 - q⁻¹ ^ k) * (1 + q⁻¹ ^ k) = 1 - (q⁻¹ ^ k) ^ 2 by ring])
      dsimp only [g]
      rw [show q ^ (2 * k) = (q ^ k) ^ 2 by rw [← pow_mul, mul_comm],
        show q⁻¹ ^ (2 * k) = (q⁻¹ ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
      exact hdiv_id hxy hx2 hx1 hy2
    rw [h12, hcompl (2 * k) (by omega), hcompl k (by omega)]
    dsimp only [g]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_not_dvd_odd_bijection g hN hd, mul_zero]

private lemma fourier_mode_eq_gcd_fn {N : ℕ} (hN : 0 < N) (h3 : ¬ 3 ∣ (2 * N - 1))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * N - 1)) (r : ℕ) :
    let m : ℕ := 2 * N - 1
    let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let d : ℕ := m / Nat.gcd r m
    ∑ j ∈ Finset.range m, (j : ℂ) * ∑ k ∈ Finset.Icc 1 (N - 1),
      (ε ^ (m * k) * ζ ^ (r * ((6 * j + 1) * k)) +
        ε ^ (2 * m * k + 2) * ζ ^ (r * ((6 * j + 2) * k)) -
        ε ^ (m * k + 2) * ζ ^ (r * ((6 * j + 4) * k)) -
        ε ^ (2 * m * k + 1) * ζ ^ (r * ((6 * j + 5) * k))) =
      (∑ j ∈ Finset.range m, (j : ℂ)) *
        ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ d ∣ k),
          (ε ^ (m * k) + ε ^ (2 * m * k + 2) - ε ^ (m * k + 2) - ε ^ (2 * m * k + 1)) := by
  dsimp only
  let m : ℕ := 2 * N - 1
  set ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  let d : ℕ := m / Nat.gcd r m
  have hm : 0 < m := by omega
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hε_prim : IsPrimitiveRoot ε 3 := Complex.isPrimitiveRoot_exp 3 (by omega)
  have hε3 : ε ^ 3 = 1 := hε_prim.pow_eq_one
  have hd_dvd : d ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r m)
  conv_lhs =>
    arg 2; ext j; rw [Finset.mul_sum]
  rw [Finset.sum_comm,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N - 1)) (fun k ↦ d ∣ k)]
  have hdvd_part : ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ d ∣ k),
      ∑ j ∈ Finset.range m, (j : ℂ) *
        (ε ^ (m * k) * ζ ^ (r * ((6 * j + 1) * k)) +
          ε ^ (2 * m * k + 2) * ζ ^ (r * ((6 * j + 2) * k)) -
          ε ^ (m * k + 2) * ζ ^ (r * ((6 * j + 4) * k)) -
          ε ^ (2 * m * k + 1) * ζ ^ (r * ((6 * j + 5) * k))) =
      (∑ j ∈ Finset.range m, (j : ℂ)) *
        ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ d ∣ k),
          (ε ^ (m * k) + ε ^ (2 * m * k + 2) - ε ^ (m * k + 2) - ε ^ (2 * m * k + 1)) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hrk : m ∣ r * k := (dvd_mul_iff_div_gcd_dvd hm r k).mpr (Finset.mem_filter.mp hk).2
    have hζ1 (c : ℕ) : ζ ^ (r * (c * k)) = 1 :=
      (hζ.pow_eq_one_iff_dvd (r * (c * k))).mpr (by
        rw [show r * (c * k) = c * (r * k) by ring]; exact dvd_mul_of_dvd_right hrk c)
    rw [hζ1 (6 * j + 1), hζ1 (6 * j + 2), hζ1 (6 * j + 4), hζ1 (6 * j + 5)]; ring
  have hnot_part : ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ ¬ d ∣ k),
      ∑ j ∈ Finset.range m, (j : ℂ) *
        (ε ^ (m * k) * ζ ^ (r * ((6 * j + 1) * k)) +
          ε ^ (2 * m * k + 2) * ζ ^ (r * ((6 * j + 2) * k)) -
          ε ^ (m * k + 2) * ζ ^ (r * ((6 * j + 4) * k)) -
          ε ^ (2 * m * k + 1) * ζ ^ (r * ((6 * j + 5) * k))) = 0 := by
    set qr : ℂ := ε ^ m * ζ ^ r
    have hqr0 : qr ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (hε_prim.ne_zero (by omega)))
        (pow_ne_zero _ (hζ.ne_zero hm.ne'))
    have hqrm : qr ^ m = ε := by
      have hζrm : (ζ ^ r) ^ m = 1 := by
        rw [← pow_mul, mul_comm r m, pow_mul, show ζ ^ m = 1 from hζ.pow_eq_one, one_pow]
      rw [show qr = ε ^ m * ζ ^ r from rfl, mul_pow, hζrm, mul_one, ← pow_mul,
        cube_root_pow_sq_of_not_dvd hε3 h3]
    have hqr3m : qr ^ (3 * m) = 1 := by rw [mul_comm 3 m, pow_mul, hqrm, hε3]
    have hqrm_ne : qr ^ m ≠ 1 := by rw [hqrm]; exact hε_prim.ne_one (by omega)
    have hcop6d : Nat.Coprime 6 d := (coprime_six_odd_of_not_dvd h3).coprime_dvd_right hd_dvd
    have hqr6_ne (k : ℕ) (_ : k ∈ Finset.Icc 1 (N - 1)) (hnd : ¬ d ∣ k) :
        qr ^ (6 * k) ≠ 1 := by
      rw [show qr = ε ^ m * ζ ^ r from rfl, mul_pow, ← pow_mul,
        show m * (6 * k) = 3 * (2 * m * k) by ring, pow_mul, hε3, one_pow, one_mul, ← pow_mul]
      exact fun h1 ↦ hnd (hcop6d.symm.dvd_of_dvd_mul_left
        ((dvd_mul_iff_div_gcd_dvd hm r (6 * k)).mp (hζ.dvd_of_pow_eq_one _ h1)))
    have hterm (k : ℕ) (hk : k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ ¬ d ∣ k)) :
        ∑ j ∈ Finset.range m, (j : ℂ) *
          (ε ^ (m * k) * ζ ^ (r * ((6 * j + 1) * k)) +
            ε ^ (2 * m * k + 2) * ζ ^ (r * ((6 * j + 2) * k)) -
            ε ^ (m * k + 2) * ζ ^ (r * ((6 * j + 4) * k)) -
            ε ^ (2 * m * k + 1) * ζ ^ (r * ((6 * j + 5) * k))) =
        -(m : ℂ) *
          (qr ^ k * (1 + (-qr ^ (2 * m)) * qr ^ (3 * k)) *
            (1 - (-qr ^ (2 * m)) * qr ^ k) / (1 - qr ^ (6 * k))) := by
      rcases Finset.mem_filter.mp hk with ⟨hkI, hnd⟩
      have hd_eq (j : ℕ) :
          ε ^ (m * k) * ζ ^ (r * ((6 * j + 1) * k)) +
            ε ^ (2 * m * k + 2) * ζ ^ (r * ((6 * j + 2) * k)) -
            ε ^ (m * k + 2) * ζ ^ (r * ((6 * j + 4) * k)) -
            ε ^ (2 * m * k + 1) * ζ ^ (r * ((6 * j + 5) * k)) =
          (qr ^ (6 * k)) ^ j *
            (qr ^ k * (1 + (-ε ^ 2) * qr ^ (3 * k)) * (1 - (-ε ^ 2) * qr ^ k)) := by
        simpa only [← pow_mul] using decomposed_summand_eq (ζ := ζ ^ r) hε3 m j k
      simp_rw [hd_eq]
      have hzm : (qr ^ (6 * k)) ^ m = 1 := by
        rw [← pow_mul, show 6 * k * m = 3 * m * (2 * k) by ring, pow_mul, hqr3m, one_pow]
      rw [sawtooth_weighted_sum_eq hmC hzm (hqr6_ne k hkI hnd),
        show -qr ^ (2 * m) = -ε ^ 2 by rw [show 2 * m = m * 2 by ring, pow_mul, hqrm]]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      filtered_not_dvd_odd4_eq_zero hN hd_dvd hqr0 hqr3m hqrm_ne hqr6_ne, mul_zero]
  rw [hdvd_part, hnot_part, add_zero]

/-- Separated cube-root and $(2N - 1)$-th primitive root of unity double-sum identity: for $N > 0$
with $3 \nmid (2N - 1)$, any complex primitive $(2N - 1)$-th root of unity $\zeta$, and
$\epsilon = e^{2\pi i / 3}$,
$$\sum_{j=0}^{2N-2} j \sum_{k=1}^{N-1}
    \bigl(\epsilon^{(2N - 1)k} \zeta^{(6j + 1)k} +
      \epsilon^{2(2N - 1)k + 2} \zeta^{(6j + 2)k}\bigr) =
  \sum_{j=0}^{2N-2} j \sum_{k=1}^{N-1}
    \bigl(\epsilon^{(2N - 1)k + 2} \zeta^{(6j + 4)k} +
      \epsilon^{2(2N - 1)k + 1} \zeta^{(6j + 5)k}\bigr).$$ -/
theorem odd4_primitiveRoot_double_sum_eq {N : ℕ} (hN : 0 < N) (h3 : ¬ 3 ∣ (2 * N - 1))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * N - 1)) :
    let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    ∑ j ∈ Finset.range (2 * N - 1), (j : ℂ) *
      ∑ k ∈ Finset.Icc 1 (N - 1),
        (ε ^ ((2 * N - 1) * k) * ζ ^ ((6 * j + 1) * k) +
          ε ^ (2 * (2 * N - 1) * k + 2) * ζ ^ ((6 * j + 2) * k)) =
    ∑ j ∈ Finset.range (2 * N - 1), (j : ℂ) *
      ∑ k ∈ Finset.Icc 1 (N - 1),
        (ε ^ ((2 * N - 1) * k + 2) * ζ ^ ((6 * j + 4) * k) +
          ε ^ (2 * (2 * N - 1) * k + 1) * ζ ^ ((6 * j + 5) * k)) := by
  dsimp only
  have hf := fourier_mode_eq_gcd_fn hN h3 hζ 1
  dsimp only at hf
  rw [Nat.gcd_one_left, Nat.div_one] at hf
  have hempty : (Finset.Icc 1 (N - 1)).filter (fun k ↦ (2 * N - 1) ∣ k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k hk hdvd
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  rw [hempty, Finset.sum_empty, mul_zero] at hf
  simp only [one_mul] at hf
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  convert hf using 2 with j
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end SawtoothAndDoubleSum

section DirichletCharacterIdentity

private lemma sum_range_zmod_eq_univ {M : Type*} [AddCommMonoid M] {m : ℕ} [NeZero m]
    (f : ZMod m → M) :
    ∑ j ∈ Finset.range m, f (j : ZMod m) = ∑ a : ZMod m, f a := by
  symm
  refine Finset.sum_bij (fun a _ ↦ a.val)
    (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
    (fun _ _ _ _ hab ↦ ZMod.val_injective m hab)
    (fun j hj ↦ ⟨(j : ZMod m), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
    (fun a _ ↦ by rw [ZMod.natCast_zmod_val])

private lemma sum_chi_six_mul_add_eq_zero {N : ℕ} (h3 : ¬ 3 ∣ (2 * N - 1))
    (χ : DirichletCharacter ℂ (2 * N - 1)) (hχ : χ ≠ 1) (c : ℕ) :
    ∑ j ∈ Finset.range (2 * N - 1), χ ((6 * j + c : ℕ) : ZMod (2 * N - 1)) = 0 := by
  have : NeZero (2 * N - 1) := ⟨by omega⟩
  set u6 : (ZMod (2 * N - 1))ˣ := ZMod.unitOfCoprime 6 (coprime_six_odd_of_not_dvd h3)
  have hcast (j : ℕ) : ((6 * j + c : ℕ) : ZMod (2 * N - 1)) =
      (u6 : ZMod (2 * N - 1)) * (j : ZMod (2 * N - 1)) + (c : ZMod (2 * N - 1)) := by
    simp [u6, ZMod.coe_unitOfCoprime]
  simp_rw [hcast]
  have hbij : Function.Bijective
      (fun a : ZMod (2 * N - 1) ↦ (u6 : ZMod (2 * N - 1)) * a + (c : ZMod (2 * N - 1))) :=
    (Equiv.addRight (c : ZMod (2 * N - 1))).bijective.comp u6.mulLeft_bijective
  rw [sum_range_zmod_eq_univ
      (fun a : ZMod (2 * N - 1) ↦ χ ((u6 : ZMod (2 * N - 1)) * a + (c : ZMod (2 * N - 1)))),
    hbij.sum_comp (fun b : ZMod (2 * N - 1) ↦ χ b)]
  exact MulChar.sum_eq_zero_of_ne_one hχ

private lemma sum_weighted_chi_six_reflect {N : ℕ} (h3 : ¬ 3 ∣ (2 * N - 1))
    (χ : DirichletCharacter ℂ (2 * N - 1)) (hχ : χ ≠ 1) {a b : ℕ} (hab : a + b = 6) :
    ∑ j ∈ Finset.range (2 * N - 1), (j : ℂ) * χ ((6 * j + b : ℕ) : ZMod (2 * N - 1)) =
      -χ (-1) * ∑ j ∈ Finset.range (2 * N - 1),
        (j : ℂ) * χ ((6 * j + a : ℕ) : ZMod (2 * N - 1)) := by
  let m : ℕ := 2 * N - 1
  have hm_def : m = 2 * N - 1 := rfl
  rw [← Finset.sum_range_reflect (fun j ↦ (j : ℂ) * χ ((6 * j + b : ℕ) : ZMod m)) m]
  have hterm (j : ℕ) (hj : j ∈ Finset.range m) :
      ((m - 1 - j : ℕ) : ℂ) * χ ((6 * (m - 1 - j) + b : ℕ) : ZMod m) =
        ((m - 1 : ℕ) : ℂ) * χ (-1) * χ ((6 * j + a : ℕ) : ZMod m) -
          χ (-1) * ((j : ℂ) * χ ((6 * j + a : ℕ) : ZMod m)) := by
    have hjle : j ≤ m - 1 := by have := Finset.mem_range.mp hj; omega
    have hzmod : ((6 * (m - 1 - j) + b : ℕ) : ZMod m) =
        (-1 : ZMod m) * ((6 * j + a : ℕ) : ZMod m) := by
      have h1 : 1 + j ≤ m := by omega
      have hb_eq : (b : ZMod m) = 6 - (a : ZMod m) := by
        have h6 : ((a + b : ℕ) : ZMod m) = 6 := by rw [hab]; norm_num
        rw [Nat.cast_add] at h6
        linear_combination h6
      rw [Nat.cast_add, Nat.cast_mul, show m - 1 - j = m - (1 + j) by omega,
        Nat.cast_sub h1, ZMod.natCast_self, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_mul,
        hb_eq]
      ring
    rw [hzmod, map_mul, Nat.cast_sub hjle]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_chi_six_mul_add_eq_zero h3 χ hχ a, mul_zero, zero_sub, neg_mul]

private lemma chi_zero_eq_zero {m : ℕ} (hm : 1 < m) (χ : DirichletCharacter ℂ m) :
    χ (0 : ZMod m) = 0 := by
  apply χ.map_nonunit
  rintro ⟨u, hu⟩
  have h01 : (0 : ZMod m) = (1 : ZMod m) := by
    calc
      (0 : ZMod m) = (0 : ZMod m) * (u⁻¹ : (ZMod m)ˣ) := (zero_mul _).symm
      _ = (u : ZMod m) * (u⁻¹ : (ZMod m)ˣ) := by rw [hu]
      _ = 1 := Units.mul_inv u
  have hv := congr_arg ZMod.val h01
  have : NeZero m := ⟨by omega⟩
  rw [ZMod.val_zero, ZMod.val_one'' hm.ne'] at hv
  exact one_ne_zero hv.symm

private lemma expand_dirichlet_products {N : ℕ} (hN : 1 < N) (h3 : ¬ 3 ∣ (2 * N - 1))
    (χ : DirichletCharacter ℂ (2 * N - 1)) (hχ : χ ≠ 1) {ε : ℂ} (hε0 : ε ≠ 0) (hε3 : ε ^ 3 = 1) :
    let m : ℕ := 2 * N - 1
    (∑ j ∈ Finset.range m, (j : ℂ) * χ ((6 * j + 1 : ℕ) : ZMod m)) *
        (∑ k ∈ Finset.Icc 1 (2 * N - 2), ε ^ (m * k) * χ (k : ZMod m)) +
      (∑ j ∈ Finset.range m, (j : ℂ) * χ ((6 * j + 2 : ℕ) : ZMod m)) *
        (∑ k ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1),
          ε ^ (2 * ((m : ℕ) : ℤ) * k + 2) * χ (k : ZMod m)) =
      ∑ j ∈ Finset.range m, (j : ℂ) * ∑ k ∈ Finset.Icc 1 (N - 1),
        (ε ^ (m * k) * χ (((6 * j + 1) * k : ℕ) : ZMod m) +
          ε ^ (2 * m * k + 2) * χ (((6 * j + 2) * k : ℕ) : ZMod m) -
          ε ^ (m * k + 2) * χ (((6 * j + 4) * k : ℕ) : ZMod m) -
          ε ^ (2 * m * k + 1) * χ (((6 * j + 5) * k : ℕ) : ZMod m)) := by
  dsimp only
  let m : ℕ := 2 * N - 1
  have hm_def : m = 2 * N - 1 := rfl
  have hm1 : 1 < m := by omega
  set A : ℂ := ∑ j ∈ Finset.range m, (j : ℂ) * χ ((6 * j + 1 : ℕ) : ZMod m)
  set C : ℂ := ∑ j ∈ Finset.range m, (j : ℂ) * χ ((6 * j + 2 : ℕ) : ZMod m)
  set A₅ : ℂ := ∑ j ∈ Finset.range m, (j : ℂ) * χ ((6 * j + 5 : ℕ) : ZMod m)
  set C₄ : ℂ := ∑ j ∈ Finset.range m, (j : ℂ) * χ ((6 * j + 4 : ℕ) : ZMod m)
  have hA₅ : A₅ = -χ (-1) * A := sum_weighted_chi_six_reflect h3 χ hχ (by omega : 1 + 5 = 6)
  have hC₄ : C₄ = -χ (-1) * C := sum_weighted_chi_six_reflect h3 χ hχ (by omega : 2 + 4 = 6)
  have hB : ∑ k ∈ Finset.Icc 1 (2 * N - 2), ε ^ (m * k) * χ (k : ZMod m) =
      (∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (m * k) * χ (k : ZMod m)) +
        χ (-1) * ∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (2 * m * k + 1) * χ (k : ZMod m) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * N - 2)) (fun k ↦ k ≤ N - 1)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha b hb hab
        rcases Finset.mem_Icc.mp ha with ⟨_, haN⟩
        rcases Finset.mem_Icc.mp hb with ⟨_, hbN⟩
        omega
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyI, hygt⟩
        rcases Finset.mem_Icc.mp hyI with ⟨hy1, hy2N⟩
        exact ⟨m - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨_, hkN⟩
        have hkm : k ≤ m := by omega
        have hχsub : χ ((m - k : ℕ) : ZMod m) = χ (-1) * χ (k : ZMod m) := by
          rw [Nat.cast_sub hkm, ZMod.natCast_self, zero_sub,
            show -(k : ZMod m) = (-1 : ZMod m) * (k : ZMod m) by ring, map_mul]
        have hεsub : ε ^ (m * (m - k)) = ε ^ (2 * m * k + 1) := by
          have h1 : ε ^ (m * (m - k)) * 1 = ε ^ (m * (m - k)) * (ε ^ 3) ^ (m * k) := by
            rw [hε3, one_pow]
          have hmk : m * k ≤ m * m := Nat.mul_le_mul_left m hkm
          have h2mk : 2 * m * k = 2 * (m * k) := by ring
          have hexp_eq : m * (m - k) + 3 * (m * k) = m * m + 2 * m * k := by
            rw [Nat.mul_sub, h2mk]; omega
          rw [mul_one, ← pow_mul, ← pow_add, hexp_eq, pow_add,
            cube_root_pow_sq_of_not_dvd hε3 h3, ← pow_succ'] at h1
          simpa only [add_comm 1 (2 * m * k)] using h1
        rw [hχsub, hεsub]; ring
  have hD : ∑ k ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1),
        ε ^ (2 * ((m : ℕ) : ℤ) * k + 2) * χ (k : ZMod m) =
      (∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (2 * m * k + 2) * χ (k : ZMod m)) +
        χ (-1) * ∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (m * k + 2) * χ (k : ZMod m) := by
    set S := Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun k : ℤ ↦ 0 ≤ k)]
    have hnonneg : ∑ k ∈ S.filter (fun k : ℤ ↦ 0 ≤ k),
          ε ^ (2 * ((m : ℕ) : ℤ) * k + 2) * χ (k : ZMod m) =
        ∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (2 * m * k + 2) * χ (k : ZMod m) := by
      rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun k : ℤ ↦ 0 ≤ k))
        (fun k : ℤ ↦ k = 0)]
      have h0 : ∑ k ∈ (S.filter (fun k : ℤ ↦ 0 ≤ k)).filter (fun k : ℤ ↦ k = 0),
            ε ^ (2 * ((m : ℕ) : ℤ) * k + 2) * χ (k : ZMod m) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [(Finset.mem_filter.mp hk).2, Int.cast_zero, chi_zero_eq_zero hm1 χ, mul_zero]
      rw [h0, zero_add]
      symm
      refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ)) ?_ (fun _ _ _ _ h ↦ Int.ofNat.inj h) ?_ ?_
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
          by omega⟩, by omega⟩, by omega⟩
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hy1, hyne0⟩
        rcases Finset.mem_filter.mp hy1 with ⟨hyS, hyge0⟩
        rcases Finset.mem_Icc.mp hyS with ⟨_, hyhi⟩
        exact ⟨y.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg hyge0⟩
      · intro k _
        rw [show (2 * ((m : ℕ) : ℤ) * (k : ℤ) + 2) = ((2 * m * k + 2 : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, Int.cast_natCast]
    have hneg : ∑ k ∈ S.filter (fun k : ℤ ↦ ¬ 0 ≤ k),
          ε ^ (2 * ((m : ℕ) : ℤ) * k + 2) * χ (k : ZMod m) =
        χ (-1) * ∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (m * k + 2) * χ (k : ZMod m) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun (k : ℕ) _ ↦ -(k : ℤ)) ?_ (fun _ _ _ _ h ↦ by omega) ?_ ?_
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyS, hylt⟩
        rcases Finset.mem_Icc.mp hyS with ⟨hylo, _⟩
        exact ⟨(-y).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _
        have hχneg : χ ((-(k : ℤ) : ℤ) : ZMod m) = χ (-1) * χ (k : ZMod m) := by
          rw [Int.cast_neg, Int.cast_natCast,
            show -(k : ZMod m) = (-1 : ZMod m) * (k : ZMod m) by ring, map_mul]
        have hεneg : ε ^ (2 * ((m : ℕ) : ℤ) * (-(k : ℤ)) + 2) = ε ^ (m * k + 2) := by
          have h2 : ε ^ (2 * ((m : ℕ) : ℤ) * (-(k : ℤ)) + 2) *
              ε ^ ((3 * (m * k) : ℕ) : ℤ) = ε ^ ((m * k + 2 : ℕ) : ℤ) := by
            rw [← zpow_add₀ hε0]; congr 1; push_cast; ring
          rw [zpow_natCast, pow_mul, hε3, one_pow, mul_one, zpow_natCast] at h2
          exact h2
        rw [hχneg, hεneg]; ring
    rw [hnonneg, hneg]
  change A * (∑ k ∈ Finset.Icc 1 (2 * N - 2), ε ^ (m * k) * χ (k : ZMod m)) +
      C * (∑ k ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1),
        ε ^ (2 * ((m : ℕ) : ℤ) * k + 2) * χ (k : ZMod m)) = _
  rw [hB, hD, show A * ((∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (m * k) * χ (k : ZMod m)) +
        χ (-1) * ∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (2 * m * k + 1) * χ (k : ZMod m)) +
      C * ((∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (2 * m * k + 2) * χ (k : ZMod m)) +
        χ (-1) * ∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (m * k + 2) * χ (k : ZMod m)) =
      A * (∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (m * k) * χ (k : ZMod m)) +
        C * (∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (2 * m * k + 2) * χ (k : ZMod m)) -
        C₄ * (∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (m * k + 2) * χ (k : ZMod m)) -
        A₅ * (∑ k ∈ Finset.Icc 1 (N - 1), ε ^ (2 * m * k + 1) * χ (k : ZMod m)) by
      rw [hA₅, hC₄]; ring]
  have hdist (c : ℕ) (f : ℕ → ℂ) :
      (∑ j ∈ Finset.range m, (j : ℂ) * χ ((6 * j + c : ℕ) : ZMod m)) *
          (∑ k ∈ Finset.Icc 1 (N - 1), f k * χ (k : ZMod m)) =
        ∑ j ∈ Finset.range m, (j : ℂ) *
          ∑ k ∈ Finset.Icc 1 (N - 1), f k * χ (((6 * j + c) * k : ℕ) : ZMod m) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul, map_mul]; ring
  dsimp only [A, C, C₄, A₅]
  rw [hdist 1, hdist 2, hdist 4, hdist 5, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_add, ← mul_sub, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]

private lemma zmod_fourier_inversion {m : ℕ} (hm : 0 < m) [NeZero m] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (χ : DirichletCharacter ℂ m) (a : ZMod m) :
    let G : ℕ → ℂ := fun r ↦ ∑ u : ZMod m, χ u * (ζ⁻¹) ^ (r * u.val)
    χ a = (m : ℂ)⁻¹ * ∑ r ∈ Finset.range m, G r * ζ ^ (r * a.val) := by
  dsimp only
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hsum : ∑ r ∈ Finset.range m, (∑ u : ZMod m, χ u * (ζ⁻¹) ^ (r * u.val)) * ζ ^ (r * a.val) =
      (m : ℂ) * χ a := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have horth (u : ZMod m) :
        ∑ r ∈ Finset.range m, χ u * ((ζ⁻¹) ^ (r * u.val) * ζ ^ (r * a.val)) =
          if u = a then (m : ℂ) * χ a else 0 := by
      rw [← Finset.mul_sum]
      set w : ℂ := (ζ⁻¹) ^ u.val * ζ ^ a.val
      have hwpow (r : ℕ) : (ζ⁻¹) ^ (r * u.val) * ζ ^ (r * a.val) = w ^ r := by
        rw [mul_comm r u.val, mul_comm r a.val, pow_mul, pow_mul, ← mul_pow]
      simp_rw [hwpow]
      split_ifs with hua
      · subst hua
        have hw1 : w = 1 := by dsimp only [w]; rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
        simp_rw [hw1, one_pow]
        rw [Finset.sum_const, Finset.card_range, nsmul_one, mul_comm]
      · have hwm : w ^ m = 1 := by
          dsimp only [w]
          rw [mul_pow, ← pow_mul, ← pow_mul, inv_pow, mul_comm u.val m, mul_comm a.val m,
            pow_mul, pow_mul, hζ.pow_eq_one, one_pow, inv_one, one_mul, one_pow]
        have hw_ne1 : w ≠ 1 := fun hw1 ↦ by
          have heq : ζ ^ a.val = ζ ^ u.val := by
            calc
              ζ ^ a.val = ζ ^ u.val * w := by
                dsimp only [w]; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, one_mul]
              _ = ζ ^ u.val := by rw [hw1, mul_one]
          rcases lt_or_gt_of_ne (fun hv ↦ hua (ZMod.val_injective m hv)) with hlt | hgt
          · have hsub : ζ ^ (a.val - u.val) = 1 := by
              apply mul_right_cancel₀ (pow_ne_zero u.val hζ0)
              rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, heq]
            have hle := Nat.le_of_dvd (by omega) (hζ.dvd_of_pow_eq_one _ hsub)
            have := ZMod.val_lt a; omega
          · have hsub : ζ ^ (u.val - a.val) = 1 := by
              apply mul_right_cancel₀ (pow_ne_zero a.val hζ0)
              rw [← pow_add, Nat.sub_add_cancel hgt.le, one_mul, heq]
            have hle := Nat.le_of_dvd (by omega) (hζ.dvd_of_pow_eq_one _ hsub)
            have := ZMod.val_lt u; omega
        have hg := one_sub_mul_geom_sum m w
        rw [hwm, sub_self] at hg
        rw [(mul_eq_zero.mp hg).resolve_left (sub_ne_zero.mpr hw_ne1.symm), mul_zero]
    simp_rw [horth]; simp
  rw [hsum, inv_mul_cancel_left₀ hmC]

private lemma pow_mul_val_natCast_eq {M : Type*} [Monoid M] {m : ℕ} (hm : 0 < m) {ζ : M}
    (hζm : ζ ^ m = 1) (r n : ℕ) :
    ζ ^ (r * (n : ZMod m).val) = ζ ^ (r * n) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [ZMod.val_natCast, mul_comm r, mul_comm r n, pow_mul, pow_mul]
  conv_rhs => rw [← Nat.div_add_mod n m]
  rw [pow_add, pow_mul, hζm, one_pow, one_mul]

private lemma unit_val_mul_inv_mod {m : ℕ} (hm : 1 < m) (u : (ZMod m)ˣ) :
    ((u : ZMod m).val * ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val) % m = 1 ∧
      Nat.Coprime (u : ZMod m).val m := by
  have : NeZero m := ⟨by omega⟩
  have hcast : (((u : ZMod m).val * ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℕ) : ZMod m) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.mul_inv]
  have hmod : ((u : ZMod m).val * ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val) % m = 1 := by
    have hv := congr_arg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_one'' hm.ne'] at hv
  refine ⟨hmod, Nat.eq_one_of_dvd_one ?_⟩
  let c := Nat.gcd (u : ZMod m).val m
  have h1 : c ∣ (u : ZMod m).val * ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have h2 : c ∣ m * (((u : ZMod m).val * ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val) / m) :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have heq : (u : ZMod m).val * ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val -
      m * (((u : ZMod m).val * ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val) / m) = 1 := by
    have := Nat.div_add_mod ((u : ZMod m).val * ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val) m; omega
  exact heq ▸ Nat.dvd_sub h1 h2

private lemma sum_gauss_gcd_stratum_eq_zero {m : ℕ} (hm : 1 < m) [NeZero m] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (g : ℕ) :
    let G : ℕ → ℂ := fun r ↦ ∑ u : ZMod m, χ u * (ζ⁻¹) ^ (r * u.val)
    ∑ r ∈ (Finset.range m).filter (fun r ↦ Nat.gcd r m = g), G r = 0 := by
  dsimp only
  have hm0 : 0 < m := by omega
  set G : ℕ → ℂ := fun r ↦ ∑ u : ZMod m, χ u * (ζ⁻¹) ^ (r * u.val)
  set Fg := (Finset.range m).filter (fun r ↦ Nat.gcd r m = g)
  rcases MulChar.ne_one_iff.mp hχ with ⟨v, hv⟩
  have hvinv : χ ((v⁻¹ : (ZMod m)ˣ) : ZMod m) ≠ 1 := fun h1 ↦ hv <| by
    have hmul : χ ((v : ZMod m) * (v⁻¹ : (ZMod m)ˣ)) = 1 := by rw [Units.mul_inv, map_one]
    rwa [map_mul, h1, mul_one] at hmul
  let a : ℕ := (v : ZMod m).val
  let b : ℕ := ((v⁻¹ : (ZMod m)ˣ) : ZMod m).val
  obtain ⟨hab_mod, hcop_a⟩ := unit_val_mul_inv_mod hm v
  obtain ⟨hba_mod, hcop_b⟩ := unit_val_mul_inv_mod hm v⁻¹
  rw [show (((v⁻¹⁻¹ : (ZMod m)ˣ) : ZMod m).val) = a by simp [a]] at hba_mod
  have hζinv_m : (ζ⁻¹) ^ m = 1 := by rw [inv_pow, hζ.pow_eq_one, inv_one]
  have hG_scale (r : ℕ) : G ((a * r) % m) = χ ((v⁻¹ : (ZMod m)ˣ) : ZMod m) * G r := by
    dsimp only [G]
    rw [Finset.mul_sum,
      ← (v⁻¹).mulLeft_bijective.sum_comp (fun u : ZMod m ↦ χ u * (ζ⁻¹) ^ (((a * r) % m) * u.val))]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hpow1 : (ζ⁻¹) ^ (((a * r) % m) * (((v⁻¹ : (ZMod m)ˣ) : ZMod m) * w).val) =
        (ζ⁻¹) ^ ((a * r) * (((v⁻¹ : (ZMod m)ˣ) : ZMod m) * w).val) := by
      have h1 := pow_mul_val_natCast_eq hm0 hζinv_m (((v⁻¹ : (ZMod m)ˣ) : ZMod m) * w).val (a * r)
      rwa [ZMod.val_natCast, mul_comm, mul_comm _ (a * r)] at h1
    have hpow2 : (ζ⁻¹) ^ ((a * r) * (((v⁻¹ : (ZMod m)ˣ) : ZMod m) * w).val) =
        (ζ⁻¹) ^ (r * w.val) := by
      rw [show (a * r) * (((v⁻¹ : (ZMod m)ˣ) : ZMod m) * w).val =
          r * (a * (((v⁻¹ : (ZMod m)ˣ) : ZMod m) * w).val) by ring,
        ← pow_mul_val_natCast_eq hm0 hζinv_m r (a * (((v⁻¹ : (ZMod m)ˣ) : ZMod m) * w).val)]
      congr 2
      have hz : ((a * (((v⁻¹ : (ZMod m)ˣ) : ZMod m) * w).val : ℕ) : ZMod m) = w := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← mul_assoc,
          show (v : ZMod m) * ((v⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 from Units.mul_inv v, one_mul]
      rw [hz]
    change χ (((v⁻¹ : (ZMod m)ˣ) : ZMod m) * w) *
        (ζ⁻¹) ^ (((a * r) % m) * (((v⁻¹ : (ZMod m)ˣ) : ZMod m) * w).val) = _
    rw [hpow1, hpow2, map_mul, mul_assoc]
  have hperm : ∑ r ∈ Fg, G r = ∑ r ∈ Fg, G ((a * r) % m) := by
    symm
    refine Finset.sum_nbij' (fun r ↦ (a * r) % m) (fun s ↦ (b * s) % m) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, hrg⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm0), ?_⟩
      rw [← Nat.gcd_rec m (a * r), Nat.gcd_comm m (a * r), hcop_a.gcd_mul_left_cancel r, hrg]
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, hsg⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm0), ?_⟩
      rw [← Nat.gcd_rec m (b * s), Nat.gcd_comm m (b * s), hcop_b.gcd_mul_left_cancel s, hsg]
    · intro r hr
      have hrm : r < m := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      calc
        (b * ((a * r) % m)) % m = (b * (a * r)) % m := Nat.mul_mod_mod b (a * r) m
        _ = ((b * a) * r) % m := by rw [mul_assoc]
        _ = (((b * a) % m) * (r % m)) % m := Nat.mul_mod (b * a) r m
        _ = r := by rw [hba_mod, one_mul, Nat.mod_eq_of_lt hrm, Nat.mod_eq_of_lt hrm]
    · intro s hs
      have hsm : s < m := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
      calc
        (a * ((b * s) % m)) % m = (a * (b * s)) % m := Nat.mul_mod_mod a (b * s) m
        _ = ((a * b) * s) % m := by rw [mul_assoc]
        _ = (((a * b) % m) * (s % m)) % m := Nat.mul_mod (a * b) s m
        _ = s := by rw [hab_mod, one_mul, Nat.mod_eq_of_lt hsm, Nat.mod_eq_of_lt hsm]
  have hfix : (1 - χ ((v⁻¹ : (ZMod m)ˣ) : ZMod m)) * ∑ r ∈ Fg, G r = 0 := by
    have h1 : ∑ r ∈ Fg, G r = χ ((v⁻¹ : (ZMod m)ˣ) : ZMod m) * ∑ r ∈ Fg, G r := by
      conv_lhs => rw [hperm]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ hG_scale r
    linear_combination h1
  exact (mul_eq_zero.mp hfix).resolve_left (sub_ne_zero.mpr hvinv.symm)

/-- For every integer $N > 1$ with $3 \nmid (2N - 1)$, every non-principal complex Dirichlet
character $\chi$ modulo $2N - 1$, and $\epsilon = e^{2\pi i / 3}$,
$$\left(\sum_{j=0}^{2N-2} j \chi(6j + 1)\right)
  \left(\sum_{k=1}^{2N-2} \epsilon^{(2N - 1)k} \chi(k)\right) =
  -\left(\sum_{j=0}^{2N-2} j \chi(6j + 2)\right)
  \left(\sum_{k=1-N}^{N-1} \epsilon^{2(2N - 1)k + 2} \chi(k)\right).$$ -/
theorem dirichletCharacter_sum_identity {N : ℕ} (hN : 1 < N) (h3 : ¬ 3 ∣ (2 * N - 1))
    (χ : DirichletCharacter ℂ (2 * N - 1)) (hχ : χ ≠ 1) :
    let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    (∑ j ∈ Finset.range (2 * N - 1), (j : ℂ) * χ ((6 * j + 1 : ℕ) : ZMod (2 * N - 1))) *
        (∑ k ∈ Finset.Icc 1 (2 * N - 2), ε ^ ((2 * N - 1) * k) * χ (k : ZMod (2 * N - 1))) =
      -(∑ j ∈ Finset.range (2 * N - 1), (j : ℂ) * χ ((6 * j + 2 : ℕ) : ZMod (2 * N - 1))) *
        (∑ k ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1),
          ε ^ (2 * ((2 * N - 1 : ℕ) : ℤ) * k + 2) * χ (k : ZMod (2 * N - 1))) := by
  dsimp only
  let m : ℕ := 2 * N - 1
  set ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hN0 : 0 < N := by omega
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have : NeZero (2 * N - 1) := ⟨hm0.ne'⟩
  have hε_prim : IsPrimitiveRoot ε 3 := Complex.isPrimitiveRoot_exp 3 (by omega)
  have hε3 : ε ^ 3 = 1 := hε_prim.pow_eq_one
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm0.ne'
  set G : ℕ → ℂ := fun r ↦ ∑ u : ZMod (2 * N - 1), χ u * (ζ⁻¹) ^ (r * u.val)
  have hexp := expand_dirichlet_products hN h3 χ hχ (Complex.exp_ne_zero _) hε3
  dsimp only at hexp
  suffices hsum0 : ∑ j ∈ Finset.range m, (j : ℂ) * ∑ k ∈ Finset.Icc 1 (N - 1),
      (ε ^ (m * k) * χ (((6 * j + 1) * k : ℕ) : ZMod m) +
        ε ^ (2 * m * k + 2) * χ (((6 * j + 2) * k : ℕ) : ZMod m) -
        ε ^ (m * k + 2) * χ (((6 * j + 4) * k : ℕ) : ZMod m) -
        ε ^ (2 * m * k + 1) * χ (((6 * j + 5) * k : ℕ) : ZMod m)) = 0 by
    change _ = _ at hexp
    rw [hsum0] at hexp
    linear_combination hexp
  have hχ_scale (c : ℂ) (n : ℕ) :
      c * χ ((n : ℕ) : ZMod m) = (m : ℂ)⁻¹ * ∑ r ∈ Finset.range m, G r * (c * ζ ^ (r * n)) := by
    rw [zmod_fourier_inversion hm0 hζ χ (n : ZMod m), ← mul_assoc, mul_comm c, mul_assoc,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_mul_val_natCast_eq hm0 hζ.pow_eq_one]; ring
  set F : ℕ → ℂ := fun r ↦ ∑ j ∈ Finset.range m, (j : ℂ) * ∑ k ∈ Finset.Icc 1 (N - 1),
    (ε ^ (m * k) * ζ ^ (r * ((6 * j + 1) * k)) +
      ε ^ (2 * m * k + 2) * ζ ^ (r * ((6 * j + 2) * k)) -
      ε ^ (m * k + 2) * ζ ^ (r * ((6 * j + 4) * k)) -
      ε ^ (2 * m * k + 1) * ζ ^ (r * ((6 * j + 5) * k)))
  have hpull : ∑ j ∈ Finset.range m, (j : ℂ) * ∑ k ∈ Finset.Icc 1 (N - 1),
      (ε ^ (m * k) * χ (((6 * j + 1) * k : ℕ) : ZMod m) +
        ε ^ (2 * m * k + 2) * χ (((6 * j + 2) * k : ℕ) : ZMod m) -
        ε ^ (m * k + 2) * χ (((6 * j + 4) * k : ℕ) : ZMod m) -
        ε ^ (2 * m * k + 1) * χ (((6 * j + 5) * k : ℕ) : ZMod m)) =
      (m : ℂ)⁻¹ * ∑ r ∈ Finset.range m, G r * F r := by
    have Dinner (j k : ℕ) :
        ε ^ (m * k) * χ (((6 * j + 1) * k : ℕ) : ZMod m) +
          ε ^ (2 * m * k + 2) * χ (((6 * j + 2) * k : ℕ) : ZMod m) -
          ε ^ (m * k + 2) * χ (((6 * j + 4) * k : ℕ) : ZMod m) -
          ε ^ (2 * m * k + 1) * χ (((6 * j + 5) * k : ℕ) : ZMod m) =
        (m : ℂ)⁻¹ * ∑ r ∈ Finset.range m, G r *
          (ε ^ (m * k) * ζ ^ (r * ((6 * j + 1) * k)) +
            ε ^ (2 * m * k + 2) * ζ ^ (r * ((6 * j + 2) * k)) -
            ε ^ (m * k + 2) * ζ ^ (r * ((6 * j + 4) * k)) -
            ε ^ (2 * m * k + 1) * ζ ^ (r * ((6 * j + 5) * k))) := by
      rw [hχ_scale, hχ_scale, hχ_scale, hχ_scale, ← mul_add, ← mul_sub, ← mul_sub,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    simp_rw [Dinner, ← Finset.mul_sum]
    have hcomm1 : ∑ j ∈ Finset.range m, (j : ℂ) * ((m : ℂ)⁻¹ *
        ∑ k ∈ Finset.Icc 1 (N - 1), ∑ r ∈ Finset.range m, G r *
          (ε ^ (m * k) * ζ ^ (r * ((6 * j + 1) * k)) +
            ε ^ (2 * m * k + 2) * ζ ^ (r * ((6 * j + 2) * k)) -
            ε ^ (m * k + 2) * ζ ^ (r * ((6 * j + 4) * k)) -
            ε ^ (2 * m * k + 1) * ζ ^ (r * ((6 * j + 5) * k)))) =
        (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range m, G r * ((j : ℂ) *
          ∑ k ∈ Finset.Icc 1 (N - 1),
            (ε ^ (m * k) * ζ ^ (r * ((6 * j + 1) * k)) +
              ε ^ (2 * m * k + 2) * ζ ^ (r * ((6 * j + 2) * k)) -
              ε ^ (m * k + 2) * ζ ^ (r * ((6 * j + 4) * k)) -
              ε ^ (2 * m * k + 1) * ζ ^ (r * ((6 * j + 5) * k)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_comm (j : ℂ) (m : ℂ)⁻¹, mul_assoc]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (j : ℂ) (G r), mul_assoc]
    rw [hcomm1]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hpull]
  set F₀ : ℕ → ℂ := fun g ↦ (∑ j ∈ Finset.range m, (j : ℂ)) *
    ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ (m / g) ∣ k),
      (ε ^ (m * k) + ε ^ (2 * m * k + 2) - ε ^ (m * k + 2) - ε ^ (2 * m * k + 1))
  have hF_eq (r : ℕ) : F r = F₀ (Nat.gcd r m) := fourier_mode_eq_gcd_fn hN0 h3 hζ r
  simp_rw [hF_eq]
  rw [(Finset.sum_fiberwise_of_maps_to
    (s := Finset.range m)
    (t := (Finset.range m).image (fun r ↦ Nat.gcd r m))
    (g := fun r ↦ Nat.gcd r m)
    (f := fun r ↦ G r * F₀ (Nat.gcd r m))
    (fun r hr ↦ Finset.mem_image_of_mem _ hr)).symm]
  have hzero : ∑ g ∈ (Finset.range m).image (fun r ↦ Nat.gcd r m),
      ∑ r ∈ (Finset.range m).filter (fun r ↦ Nat.gcd r m = g), G r * F₀ (Nat.gcd r m) = 0 :=
    Finset.sum_eq_zero fun g _ ↦ by
      have hcongr : ∑ r ∈ (Finset.range m).filter (fun r ↦ Nat.gcd r m = g),
            G r * F₀ (Nat.gcd r m) =
          (∑ r ∈ (Finset.range m).filter (fun r ↦ Nat.gcd r m = g), G r) * F₀ g := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      rw [hcongr, sum_gauss_gcd_stratum_eq_zero hm1 hζ χ hχ g, zero_mul]
  rw [hzero, mul_zero]

/-- Local primality witness `Fact (Nat.Prime 5)` for the modulus-$5$ quadratic character. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Intended-domain instantiation of the Dirichlet character sum identity at $N = 3$
($2N - 1 = 5$): the complex quadratic Dirichlet character modulo $5$ is non-principal and
satisfies the character sum identity. -/
theorem dirichletCharacter_sum_identity_mod_five :
    let χ : DirichletCharacter ℂ 5 := (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
    let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    χ ≠ 1 ∧
      (∑ j ∈ Finset.range 5, (j : ℂ) * χ ((6 * j + 1 : ℕ) : ZMod 5)) *
          (∑ k ∈ Finset.Icc (1 : ℕ) 4, ε ^ (5 * k) * χ ((k : ℕ) : ZMod 5)) =
        -(∑ j ∈ Finset.range 5, (j : ℂ) * χ ((6 * j + 2 : ℕ) : ZMod 5)) *
          (∑ k ∈ Finset.Icc (-2 : ℤ) 2, ε ^ (10 * k + 2) * χ ((k : ℤ) : ZMod 5)) := by
  dsimp only
  set χ : DirichletCharacter ℂ 5 := (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := by
    intro h1
    have h2 := congr_arg (fun ψ : DirichletCharacter ℂ 5 ↦ ψ (2 : ZMod 5)) h1
    have hq2 : quadraticChar (ZMod 5) (2 : ZMod 5) = -1 := by decide
    have hu2 : IsUnit (2 : ZMod 5) := (ZMod.unitOfCoprime 2 (by decide)).isUnit
    dsimp only [χ] at h2
    rw [MulChar.ringHomComp_apply, hq2, map_neg, map_one, MulChar.one_apply hu2] at h2
    norm_num at h2
  refine ⟨hχ, ?_⟩
  have hid := dirichletCharacter_sum_identity (N := 3) (by omega) (by omega) χ hχ
  simpa only [show 2 * 3 - 1 = 5 from rfl, show 2 * 3 - 2 = 4 from rfl,
    show (1 : ℤ) - (3 : ℕ) = -2 by norm_num, show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num,
    show 2 * ((5 : ℕ) : ℤ) = (10 : ℤ) by norm_num, Int.mul_assoc] using hid

end DirichletCharacterIdentity

end Papers.arxiv_2406_12332
