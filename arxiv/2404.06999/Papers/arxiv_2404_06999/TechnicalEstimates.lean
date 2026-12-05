module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Technical Estimates, Infinite-Matrix Operators, and Smooth Periodic Potentials

This module develops the foundational analytic estimates, canonical Hilbert-space carriers,
infinite-matrix operator constructors, and smooth potential function spaces for the study of the
one-dimensional time-periodic quantum Schrödinger equation on the circle
$\mathbb{T} = \mathbb{R} / 2\pi\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2404_06999.japaneseBracket`: Japanese bracket weight $\langle k \rangle = |k| + 1$
  for $k \in \mathbb{Z}$.
* `Papers.arxiv_2404_06999.inv_abs_sq_sub_sq_le` and
  `Papers.arxiv_2404_06999.inv_abs_sq_sub_sq_mul_le`: dyadic small-divisor bounds on
  $|k^2 - l^2|^{-1}$ and $|k_0^2 - j^2|^{-1} |k^2 - j^2|^{-1}$ in terms of Japanese brackets.
* `Papers.arxiv_2404_06999.convConst` and
  `Papers.arxiv_2404_06999.tsum_exp_japaneseBracket_rpow_le`: discrete convolution bound for
  exponentially-and-polynomially decaying weights on $\mathbb{Z}$.
* `Papers.arxiv_2404_06999.SeqL2`, `Papers.arxiv_2404_06999.TorusL2`,
  `Papers.arxiv_2404_06999.fourierIsometry`, and `Papers.arxiv_2404_06999.fourierConjEquiv`:
  canonical Hilbert spaces $\ell^2(\mathbb{Z}, \mathbb{C})$ and $L^2(\mathbb{R}/2\pi\mathbb{Z})$
  linked by the Fourier isometric isomorphism and its induced $\star$-algebra equivalence of bounded
  operators.
* `Papers.arxiv_2404_06999.seqBasis` and `Papers.arxiv_2404_06999.seqMatrixEntry`: standard
  orthonormal basis of $\ell^2(\mathbb{Z}, \mathbb{C})$ and infinite-matrix representation of
  bounded linear operators.
* `Papers.arxiv_2404_06999.mkHilbertSchmidtCLM`, `Papers.arxiv_2404_06999.mkDiagCLM`,
  `Papers.arxiv_2404_06999.mkUnitaryDiag`, `Papers.arxiv_2404_06999.mkSchurCLM`, and
  `Papers.arxiv_2404_06999.mkToeplitzCLM`: bounded operator constructors on
  $\ell^2(\mathbb{Z}, \mathbb{C})$ from Hilbert–Schmidt kernels (with compactness), bounded and
  unitary diagonal sequences, Schur kernels, and $\ell^1$-Toeplitz convolution sequences.
* `Papers.arxiv_2404_06999.spatialFourierCoeff`, `Papers.arxiv_2404_06999.periodicCGammaNorm`,
  `Papers.arxiv_2404_06999.IsSmoothPotential`, and `Papers.arxiv_2404_06999.HasZeroSpatialMean`:
  spatial Fourier modes, periodic $C^\gamma$-norms in time, and the $C^{\alpha,\beta,\gamma}$ smooth
  potential class with pointwise Fourier series reconstruction.

## Source correspondence

* Fourier basis expansion: `TorusL2`, `SeqL2`, `fourierIsometry`,
  `fourierConjEquiv`, `spatialFourierCoeff`, `hasSum_spatialFourierCoeff`.
* Smooth potential class $C^{\alpha,\beta,\gamma}$: `japaneseBracket`,
  `periodicCGammaNorm`, `IsSmoothPotential`, `HasZeroSpatialMean`.
* Divisor inequalities:
  `inv_abs_sq_sub_sq_le`, `inv_abs_sq_sub_sq_mul_le`.
* Exponential-polynomial convolution estimate:
  `convConst`, `summable_exp_japaneseBracket_rpow`, `tsum_exp_japaneseBracket_rpow_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Papers.arxiv_2404_06999

/-! ### 1. Japanese bracket weight -/

/-- The Japanese bracket weight $\langle k \rangle = |k| + 1$ for an integer mode
$k \in \mathbb{Z}$. -/
def japaneseBracket (k : ℤ) : ℝ := |(k : ℝ)| + 1

lemma japaneseBracket_def (k : ℤ) : japaneseBracket k = |(k : ℝ)| + 1 := by rfl

@[simp, grind =] lemma japaneseBracket_zero : japaneseBracket 0 = 1 := by simp [japaneseBracket]

@[simp, grind =] lemma japaneseBracket_neg (k : ℤ) : japaneseBracket (-k) = japaneseBracket k := by
  simp [japaneseBracket]

@[simp, grind =] lemma japaneseBracket_abs (k : ℤ) : japaneseBracket |k| = japaneseBracket k := by
  simp [japaneseBracket]

lemma japaneseBracket_sub_comm (j k : ℤ) :
    japaneseBracket (j - k) = japaneseBracket (k - j) := by rw [← japaneseBracket_neg, neg_sub]

lemma japaneseBracket_of_nonneg {k : ℤ} (hk : 0 ≤ k) : japaneseBracket k = (k : ℝ) + 1 := by
  have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  simp [japaneseBracket, abs_of_nonneg hk']

@[simp, grind =] lemma japaneseBracket_natCast (n : ℕ) : japaneseBracket n = (n : ℝ) + 1 := by
  simpa using japaneseBracket_of_nonneg (Int.natCast_nonneg n)

/-- Every integer mode $k$ satisfies $1 \le \langle k \rangle$. -/
lemma one_le_japaneseBracket (k : ℤ) : 1 ≤ japaneseBracket k := by
  linarith [japaneseBracket_def k, abs_nonneg (k : ℝ)]

/-- The Japanese bracket $\langle k \rangle$ is strictly positive for all $k \in \mathbb{Z}$. -/
lemma japaneseBracket_pos (k : ℤ) : 0 < japaneseBracket k :=
  lt_of_lt_of_le zero_lt_one (one_le_japaneseBracket k)

@[simp] lemma japaneseBracket_ne_zero (k : ℤ) : japaneseBracket k ≠ 0 :=
  (japaneseBracket_pos k).ne'

lemma abs_lt_japaneseBracket (k : ℤ) : |(k : ℝ)| < japaneseBracket k := by
  linarith [japaneseBracket_def k]

lemma abs_le_japaneseBracket (k : ℤ) : |(k : ℝ)| ≤ japaneseBracket k :=
  (abs_lt_japaneseBracket k).le

/-- Subadditivity of the Japanese bracket:
$\langle j + k \rangle \le \langle j \rangle + \langle k \rangle$. -/
lemma japaneseBracket_add_le (j k : ℤ) :
    japaneseBracket (j + k) ≤ japaneseBracket j + japaneseBracket k := by
  simp only [japaneseBracket_def, Int.cast_add]; linarith [abs_add_le (j : ℝ) (k : ℝ)]

/-- Submultiplicativity (Peetre inequality) of the Japanese bracket:
$\langle j + k \rangle \le \langle j \rangle \langle k \rangle$. -/
lemma japaneseBracket_add_le_mul (j k : ℤ) :
    japaneseBracket (j + k) ≤ japaneseBracket j * japaneseBracket k := by
  simp only [japaneseBracket_def, Int.cast_add]
  linarith [abs_add_le (j : ℝ) (k : ℝ), mul_nonneg (abs_nonneg (j : ℝ)) (abs_nonneg (k : ℝ))]

lemma japaneseBracket_sub_le_mul (j k : ℤ) :
    japaneseBracket (j - k) ≤ japaneseBracket j * japaneseBracket k := by
  simpa [sub_eq_add_neg] using japaneseBracket_add_le_mul j (-k)

/-- Monotonicity of the Japanese bracket with respect to absolute value. -/
lemma japaneseBracket_mono_abs {j k : ℤ} (h : |j| ≤ |k|) :
    japaneseBracket j ≤ japaneseBracket k := by
  have h' : |(j : ℝ)| ≤ |(k : ℝ)| := by exact_mod_cast h
  linarith [japaneseBracket_def j, japaneseBracket_def k]

lemma japaneseBracket_le_iff_abs_le {j k : ℤ} :
    japaneseBracket j ≤ japaneseBracket k ↔ |j| ≤ |k| := by
  simp only [japaneseBracket_def, add_le_add_iff_right]; exact_mod_cast Iff.rfl

lemma japaneseBracket_rpow_pos (k : ℤ) (ν : ℝ) : 0 < (japaneseBracket k) ^ ν :=
  Real.rpow_pos_of_pos (japaneseBracket_pos k) ν

lemma one_le_japaneseBracket_rpow (k : ℤ) {ν : ℝ} (hν : 0 ≤ ν) : 1 ≤ (japaneseBracket k) ^ ν :=
  Real.one_le_rpow (one_le_japaneseBracket k) hν

lemma japaneseBracket_pow_pos (k : ℤ) (n : ℕ) : 0 < (japaneseBracket k) ^ n :=
  pow_pos (japaneseBracket_pos k) n

lemma one_le_japaneseBracket_pow (k : ℤ) (n : ℕ) : 1 ≤ (japaneseBracket k) ^ n :=
  one_le_pow₀ (one_le_japaneseBracket k)

/-! ### 2. Small-divisor inequalities -/

private lemma abs_ne_abs_of_ne_and_ne_neg {k l : ℤ} (h1 : k ≠ l) (h2 : k ≠ -l) :
    |k| ≠ |l| := fun habs ↦ (abs_eq_abs.mp habs).elim h1 h2

private lemma one_le_abs_sq_sub_sq {k l : ℤ} (h1 : k ≠ l) (h2 : k ≠ -l) :
    (1 : ℝ) ≤ |(k : ℝ) ^ 2 - (l : ℝ) ^ 2| := by
  have hne : k ^ 2 - l ^ 2 ≠ 0 := fun hsub ↦
    (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hsub)).elim h1 h2
  exact_mod_cast Int.one_le_abs hne

private lemma inv_abs_sq_sub_sq_le_of_nonneg_lt {l k : ℤ} (hl : 0 ≤ l) (hlk : l < k) :
    (1 : ℝ) / |(k : ℝ) ^ 2 - (l : ℝ) ^ 2| ≤ 3 / (japaneseBracket k + japaneseBracket l) := by
  have hs_int : 1 ≤ k - l := by omega
  set lr : ℝ := (l : ℝ)
  set s : ℝ := (k : ℝ) - (l : ℝ)
  have hlr : 0 ≤ lr := by change (0 : ℝ) ≤ (l : ℝ); exact_mod_cast hl
  have hs : 1 ≤ s := by
    have : (1 : ℝ) ≤ ((k - l : ℤ) : ℝ) := by exact_mod_cast hs_int
    simpa [s] using this
  have hk_eq : (k : ℝ) = lr + s := by ring
  have hsq_pos : 0 < (k : ℝ) ^ 2 - (l : ℝ) ^ 2 := by rw [hk_eq]; nlinarith
  have hjb : japaneseBracket k + japaneseBracket l = 2 * lr + s + 2 := by
    rw [japaneseBracket_of_nonneg (hl.trans hlk.le), japaneseBracket_of_nonneg hl, hk_eq]; ring
  rw [abs_of_pos hsq_pos, hjb, div_le_div_iff₀ hsq_pos (by positivity), hk_eq]
  nlinarith [mul_nonneg hlr (by linarith : 0 ≤ s - 1)]

/-- For any integers $k, l \in \mathbb{Z}$ with $k \neq \pm l$, one has
$\frac{1}{|k^2 - l^2|} \le \frac{3}{\langle k \rangle + \langle l \rangle}$. -/
theorem inv_abs_sq_sub_sq_le {k l : ℤ} (h1 : k ≠ l) (h2 : k ≠ -l) :
    (1 : ℝ) / |(k : ℝ) ^ 2 - (l : ℝ) ^ 2| ≤ 3 / (japaneseBracket k + japaneseBracket l) := by
  have hk_sq : (k : ℝ) ^ 2 = ((|k| : ℤ) : ℝ) ^ 2 := by simp
  have hl_sq : (l : ℝ) ^ 2 = ((|l| : ℤ) : ℝ) ^ 2 := by simp
  rw [hk_sq, hl_sq, ← japaneseBracket_abs k, ← japaneseBracket_abs l]
  rcases lt_or_gt_of_ne (abs_ne_abs_of_ne_and_ne_neg h1 h2) with hlt | hgt
  · rw [← abs_neg (((|k| : ℤ) : ℝ) ^ 2 - ((|l| : ℤ) : ℝ) ^ 2), neg_sub,
      add_comm (japaneseBracket |k|)]
    exact inv_abs_sq_sub_sq_le_of_nonneg_lt (abs_nonneg k) hlt
  · exact inv_abs_sq_sub_sq_le_of_nonneg_lt (abs_nonneg l) hgt

/-- Variant of `inv_abs_sq_sub_sq_le` assuming $k^2 \neq l^2$. -/
theorem inv_abs_sq_sub_sq_le_of_sq_ne {k l : ℤ} (h : k ^ 2 ≠ l ^ 2) :
    (1 : ℝ) / |(k : ℝ) ^ 2 - (l : ℝ) ^ 2| ≤ 3 / (japaneseBracket k + japaneseBracket l) :=
  inv_abs_sq_sub_sq_le (fun hkl ↦ h (by rw [hkl])) (fun hkl ↦ h (by rw [hkl, neg_sq]))

/-- For any integers $k_0, k, j \in \mathbb{Z}$ with $j \neq \pm k_0$ and $j \neq \pm k$, one has
$\frac{1}{|k_0^2 - j^2| |k^2 - j^2|} \le \frac{12}{\langle k_0 \rangle^2}$. -/
theorem inv_abs_sq_sub_sq_mul_le {k₀ k j : ℤ} (hj₀ : j ≠ k₀) (hj₀' : j ≠ -k₀)
    (hjk : j ≠ k) (hjk' : j ≠ -k) :
    (1 : ℝ) / (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) ≤
      12 / (japaneseBracket k₀) ^ 2 := by
  have hk₀j1 : k₀ ≠ j := hj₀.symm
  have hk₀j2 : k₀ ≠ -j := fun h ↦ hj₀' (by omega)
  have hkj1 : k ≠ j := hjk.symm
  have hkj2 : k ≠ -j := fun h ↦ hjk' (by omega)
  set a : ℝ := |(k₀ : ℝ)|
  set b : ℝ := |(k : ℝ)|
  set c : ℝ := |(j : ℝ)|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hc : 0 ≤ c := abs_nonneg _
  by_cases hcase : a ≤ 2 * c
  · have h1 := inv_abs_sq_sub_sq_le hk₀j1 hk₀j2
    have h2 := inv_abs_sq_sub_sq_le hkj1 hkj2
    have hden1 : 0 < japaneseBracket k₀ + japaneseBracket j :=
      add_pos (japaneseBracket_pos k₀) (japaneseBracket_pos j)
    have hden2 : 0 < japaneseBracket k + japaneseBracket j :=
      add_pos (japaneseBracket_pos k) (japaneseBracket_pos j)
    have hprod :
        (1 : ℝ) / (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) ≤
          9 / ((japaneseBracket k₀ + japaneseBracket j) *
            (japaneseBracket k + japaneseBracket j)) := by
      calc
        (1 : ℝ) / (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) =
            ((1 : ℝ) / |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|) *
              ((1 : ℝ) / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) := (one_div_mul_one_div _ _).symm
        _ ≤ (3 / (japaneseBracket k₀ + japaneseBracket j)) *
              (3 / (japaneseBracket k + japaneseBracket j)) :=
          mul_le_mul h1 h2 (div_nonneg zero_le_one (abs_nonneg _))
            (div_nonneg (by norm_num) hden1.le)
        _ = 9 / ((japaneseBracket k₀ + japaneseBracket j) *
              (japaneseBracket k + japaneseBracket j)) := by rw [div_mul_div_comm]; norm_num
    refine hprod.trans ?_
    rw [div_le_div_iff₀ (mul_pos hden1 hden2) (japaneseBracket_pow_pos k₀ 2)]
    simp only [japaneseBracket_def]
    have f1 : 3 * (a + 1) ≤ 2 * (a + 1 + (c + 1)) := by linarith
    have f2 : a + 1 ≤ 2 * (b + 1 + (c + 1)) := by linarith
    have hmf := mul_le_mul f1 f2 (by positivity) (by positivity)
    nlinarith
  · push Not at hcase
    have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ by simp [a, h0] at hcase; linarith
    have ha1 : 1 ≤ a := by change (1 : ℝ) ≤ |(k₀ : ℝ)|; exact_mod_cast Int.one_le_abs hk₀_ne
    have hsq_k₀j : (3 / 16 : ℝ) * (japaneseBracket k₀) ^ 2 ≤ |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
      have hac_sq : c ^ 2 ≤ (1 / 4 : ℝ) * a ^ 2 := by nlinarith
      have hdiff_pos : 0 ≤ a ^ 2 - c ^ 2 := by nlinarith
      have hrewrite : (k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2 = a ^ 2 - c ^ 2 := by simp [a, c, sq_abs]
      rw [hrewrite, abs_of_nonneg hdiff_pos, japaneseBracket_def]
      nlinarith
    have hjb_pos : 0 < (japaneseBracket k₀) ^ 2 := japaneseBracket_pow_pos k₀ 2
    have hprod_ge :
        (1 / 12 : ℝ) * (japaneseBracket k₀) ^ 2 ≤
          |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
      have h16 := mul_le_mul hsq_k₀j (one_le_abs_sq_sub_sq hkj1 hkj2) zero_le_one (abs_nonneg _)
      linarith [hjb_pos.le]
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hprod_ge) hjb_pos]
    linarith

/-- Variant of `inv_abs_sq_sub_sq_mul_le` phrased with $j^2 \neq k_0^2$ and $j^2 \neq k^2$. -/
theorem inv_abs_sq_sub_sq_mul_le_of_sq_ne {k₀ k j : ℤ}
    (hj₀ : j ^ 2 ≠ k₀ ^ 2) (hjk : j ^ 2 ≠ k ^ 2) :
    (1 : ℝ) / (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) ≤
      12 / (japaneseBracket k₀) ^ 2 :=
  inv_abs_sq_sub_sq_mul_le
    (fun h ↦ hj₀ (by rw [h])) (fun h ↦ hj₀ (by rw [h, neg_sq]))
    (fun h ↦ hjk (by rw [h])) (fun h ↦ hjk (by rw [h, neg_sq]))

/-! ### 3. Exponential-polynomial convolution estimate -/

/-- The series $\sum_{k \in \mathbb{Z}} \langle k \rangle^{-\nu}$ converges for every $\nu > 1$. -/
theorem summable_inv_japaneseBracket_rpow {ν : ℝ} (hν : 1 < ν) :
    Summable (fun k : ℤ ↦ 1 / (japaneseBracket k) ^ ν) := by
  have hp : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ ν)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hν)
  have hnat : Summable (fun n : ℕ ↦ 1 / (japaneseBracket n) ^ ν) :=
    hp.congr fun n ↦ by simp [japaneseBracket_natCast, one_div]
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨hnat, hnat.congr fun n ↦ by rw [japaneseBracket_neg]⟩

theorem summable_japaneseBracket_rpow_inv {ν : ℝ} (hν : 1 < ν) :
    Summable (fun k : ℤ ↦ ((japaneseBracket k) ^ ν)⁻¹) := by
  simpa [one_div] using summable_inv_japaneseBracket_rpow hν

theorem summable_inv_japaneseBracket_pow {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun k : ℤ ↦ 1 / (japaneseBracket k) ^ n) := by
  have hν : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  simpa [Real.rpow_natCast] using summable_inv_japaneseBracket_rpow hν

/-- Universal constant $c_\nu = 2^{\nu + 1} \sum_{k \in \mathbb{Z}} \langle k \rangle^{-\nu}$
governing discrete convolution of Japanese bracket weights of order $\nu > 1$. -/
noncomputable def convConst (ν : ℝ) : ℝ :=
  2 ^ (ν + 1) * ∑' k : ℤ, 1 / (japaneseBracket k) ^ ν

lemma convConst_def (ν : ℝ) :
    convConst ν = 2 ^ (ν + 1) * ∑' k : ℤ, 1 / (japaneseBracket k) ^ ν := by rfl

lemma convConst_nonneg (ν : ℝ) : 0 ≤ convConst ν :=
  mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (tsum_nonneg fun k ↦ div_nonneg zero_le_one (japaneseBracket_rpow_pos k ν).le)

/-- For $\nu > 1$, the convolution constant $c_\nu$ is strictly positive. -/
theorem convConst_pos {ν : ℝ} (hν : 1 < ν) : 0 < convConst ν := by
  rw [convConst_def]
  refine mul_pos (Real.rpow_pos_of_pos two_pos _) ?_
  have hterm := (summable_inv_japaneseBracket_rpow hν).le_tsum 0
    (fun k _ ↦ div_nonneg zero_le_one (japaneseBracket_rpow_pos k ν).le)
  linarith [show (1 : ℝ) ≤ ∑' k : ℤ, 1 / (japaneseBracket k) ^ ν by simpa using hterm]

private lemma inv_jb_rpow_le_of_le_two_mul {a b : ℤ} {ν : ℝ} (hν : 0 ≤ ν)
    (h : japaneseBracket a ≤ 2 * japaneseBracket b) :
    1 / (japaneseBracket b) ^ ν ≤ 2 ^ ν / (japaneseBracket a) ^ ν := by
  have hrpow := Real.rpow_le_rpow (japaneseBracket_pos a).le h hν
  rw [Real.mul_rpow zero_le_two (japaneseBracket_pos b).le] at hrpow
  rw [div_le_div_iff₀ (japaneseBracket_rpow_pos b ν) (japaneseBracket_rpow_pos a ν)]
  linarith

private lemma pointwise_japaneseBracket_rpow_conv_le {ν : ℝ} (hν : 0 ≤ ν) (s m k : ℤ) :
    1 / ((japaneseBracket (s - k)) ^ ν * (japaneseBracket (k - m)) ^ ν) ≤
      (2 ^ ν / (japaneseBracket (s - m)) ^ ν) *
        (1 / (japaneseBracket (s - k)) ^ ν + 1 / (japaneseBracket (k - m)) ^ ν) := by
  have htri : japaneseBracket (s - m) ≤
      2 * japaneseBracket (s - k) ∨ japaneseBracket (s - m) ≤ 2 * japaneseBracket (k - m) := by
    by_contra! h
    have habs : |(s - m : ℝ)| ≤ |(s - k : ℝ)| + |(k - m : ℝ)| := by
      rw [show (s - m : ℝ) = (s - k : ℝ) + (k - m : ℝ) by ring]; exact abs_add_le _ _
    have ⟨h1, h2⟩ := h
    simp only [japaneseBracket_def, Int.cast_sub] at h1 h2
    linarith
  have hc_pos : 0 ≤ 2 ^ ν / (japaneseBracket (s - m)) ^ ν :=
    div_nonneg (Real.rpow_nonneg zero_le_two ν) (japaneseBracket_rpow_pos (s - m) ν).le
  have hsk_pos : 0 ≤ 1 / (japaneseBracket (s - k)) ^ ν :=
    div_nonneg zero_le_one (japaneseBracket_rpow_pos (s - k) ν).le
  have hkm_pos : 0 ≤ 1 / (japaneseBracket (k - m)) ^ ν :=
    div_nonneg zero_le_one (japaneseBracket_rpow_pos (k - m) ν).le
  rcases htri with hsk | hkm
  · calc
      1 / ((japaneseBracket (s - k)) ^ ν * (japaneseBracket (k - m)) ^ ν) =
          (1 / (japaneseBracket (s - k)) ^ ν) * (1 / (japaneseBracket (k - m)) ^ ν) := by ring
      _ ≤ (2 ^ ν / (japaneseBracket (s - m)) ^ ν) * (1 / (japaneseBracket (k - m)) ^ ν) :=
        mul_le_mul_of_nonneg_right (inv_jb_rpow_le_of_le_two_mul hν hsk) hkm_pos
      _ ≤ (2 ^ ν / (japaneseBracket (s - m)) ^ ν) *
            (1 / (japaneseBracket (s - k)) ^ ν + 1 / (japaneseBracket (k - m)) ^ ν) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_pos
  · calc
      1 / ((japaneseBracket (s - k)) ^ ν * (japaneseBracket (k - m)) ^ ν) =
          (1 / (japaneseBracket (k - m)) ^ ν) * (1 / (japaneseBracket (s - k)) ^ ν) := by ring
      _ ≤ (2 ^ ν / (japaneseBracket (s - m)) ^ ν) * (1 / (japaneseBracket (s - k)) ^ ν) :=
        mul_le_mul_of_nonneg_right (inv_jb_rpow_le_of_le_two_mul hν hkm) hsk_pos
      _ ≤ (2 ^ ν / (japaneseBracket (s - m)) ^ ν) *
            (1 / (japaneseBracket (s - k)) ^ ν + 1 / (japaneseBracket (k - m)) ^ ν) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_pos

private lemma pointwise_exp_japaneseBracket_rpow_conv_le {ν β : ℝ}
    (hν : 0 ≤ ν) (hβ : 0 ≤ β) (s m k : ℤ) :
    Real.exp (-β * |(s - k : ℝ)| - β * |(k - m : ℝ)|) /
        ((japaneseBracket (s - k)) ^ ν * (japaneseBracket (k - m)) ^ ν) ≤
      (2 ^ ν * Real.exp (-β * |(s - m : ℝ)|) / (japaneseBracket (s - m)) ^ ν) *
        (1 / (japaneseBracket (s - k)) ^ ν + 1 / (japaneseBracket (k - m)) ^ ν) := by
  have hexp :
      Real.exp (-β * |(s - k : ℝ)| - β * |(k - m : ℝ)|) ≤ Real.exp (-β * |(s - m : ℝ)|) := by
    apply Real.exp_le_exp.mpr
    have habs : |(s - m : ℝ)| ≤ |(s - k : ℝ)| + |(k - m : ℝ)| := by
      rw [show (s - m : ℝ) = (s - k : ℝ) + (k - m : ℝ) by ring]; exact abs_add_le _ _
    nlinarith
  have hden_pos : 0 ≤ 1 / ((japaneseBracket (s - k)) ^ ν * (japaneseBracket (k - m)) ^ ν) :=
    div_nonneg zero_le_one
      (mul_pos (japaneseBracket_rpow_pos _ ν) (japaneseBracket_rpow_pos _ ν)).le
  calc
    Real.exp (-β * |(s - k : ℝ)| - β * |(k - m : ℝ)|) /
        ((japaneseBracket (s - k)) ^ ν * (japaneseBracket (k - m)) ^ ν) =
        Real.exp (-β * |(s - k : ℝ)| - β * |(k - m : ℝ)|) *
          (1 / ((japaneseBracket (s - k)) ^ ν * (japaneseBracket (k - m)) ^ ν)) := by ring
    _ ≤ Real.exp (-β * |(s - m : ℝ)|) *
          ((2 ^ ν / (japaneseBracket (s - m)) ^ ν) *
            (1 / (japaneseBracket (s - k)) ^ ν + 1 / (japaneseBracket (k - m)) ^ ν)) :=
      mul_le_mul hexp (pointwise_japaneseBracket_rpow_conv_le hν s m k) hden_pos (Real.exp_pos _).le
    _ = (2 ^ ν * Real.exp (-β * |(s - m : ℝ)|) / (japaneseBracket (s - m)) ^ ν) *
          (1 / (japaneseBracket (s - k)) ^ ν + 1 / (japaneseBracket (k - m)) ^ ν) := by ring

/-- Summability of the exponential-polynomial convolution series for $\nu > 1$ and $\beta \ge 0$. -/
theorem summable_exp_japaneseBracket_rpow {ν β : ℝ} (hν : 1 < ν) (hβ : 0 ≤ β) (s m : ℤ) :
    Summable (fun k : ℤ ↦
      Real.exp (-β * |(s - k : ℝ)| - β * |(k - m : ℝ)|) /
        ((japaneseBracket (s - k)) ^ ν * (japaneseBracket (k - m)) ^ ν)) := by
  have hbase := summable_inv_japaneseBracket_rpow hν
  have hmaj := (((Equiv.subLeft s).summable_iff.mpr hbase).add
    ((Equiv.subRight m).summable_iff.mpr hbase)).mul_left
    (2 ^ ν * Real.exp (-β * |(s - m : ℝ)|) / (japaneseBracket (s - m)) ^ ν)
  refine Summable.of_nonneg_of_le
    (fun _ ↦ div_nonneg (Real.exp_pos _).le
      (mul_pos (japaneseBracket_rpow_pos _ ν) (japaneseBracket_rpow_pos _ ν)).le) ?_ hmaj
  intro k; simpa [Int.cast_sub] using
    pointwise_exp_japaneseBracket_rpow_conv_le (by linarith : 0 ≤ ν) hβ s m k

/-- Discrete convolution bound for exponential-polynomial Japanese bracket weights:
for $\nu > 1$ and $\beta \ge 0$,
$\sum_{k \in \mathbb{Z}} \frac{e^{-\beta|s-k| - \beta|k-m|}}
{\langle s-k \rangle^\nu \langle k-m \rangle^\nu}
\le \frac{c_\nu e^{-\beta|s-m|}}{\langle s-m \rangle^\nu}$. -/
theorem tsum_exp_japaneseBracket_rpow_le {ν β : ℝ} (hν : 1 < ν) (hβ : 0 ≤ β) (s m : ℤ) :
    (∑' k : ℤ, Real.exp (-β * |(s - k : ℝ)| - β * |(k - m : ℝ)|) /
        ((japaneseBracket (s - k)) ^ ν * (japaneseBracket (k - m)) ^ ν)) ≤
      convConst ν * Real.exp (-β * |(s - m : ℝ)|) / (japaneseBracket (s - m)) ^ ν := by
  have hbase := summable_inv_japaneseBracket_rpow hν
  have hleft : Summable (fun k : ℤ ↦ 1 / (japaneseBracket (s - k)) ^ ν) :=
    (Equiv.subLeft s).summable_iff.mpr hbase
  have hright : Summable (fun k : ℤ ↦ 1 / (japaneseBracket (k - m)) ^ ν) :=
    (Equiv.subRight m).summable_iff.mpr hbase
  set C : ℝ := 2 ^ ν * Real.exp (-β * |(s - m : ℝ)|) / (japaneseBracket (s - m)) ^ ν
  have hle := (summable_exp_japaneseBracket_rpow hν hβ s m).tsum_le_tsum
    (fun k ↦ by simpa [C, Int.cast_sub] using
      pointwise_exp_japaneseBracket_rpow_conv_le (by linarith : 0 ≤ ν) hβ s m k)
    ((hleft.add hright).mul_left C)
  refine hle.trans_eq ?_
  have htl : (∑' k : ℤ, 1 / (japaneseBracket (s - k)) ^ ν) =
      ∑' j : ℤ, 1 / (japaneseBracket j) ^ ν :=
    (Equiv.subLeft s).tsum_eq (fun j ↦ 1 / (japaneseBracket j) ^ ν)
  have htr : (∑' k : ℤ, 1 / (japaneseBracket (k - m)) ^ ν) =
      ∑' j : ℤ, 1 / (japaneseBracket j) ^ ν :=
    (Equiv.subRight m).tsum_eq (fun j ↦ 1 / (japaneseBracket j) ^ ν)
  rw [tsum_mul_left, hleft.tsum_add hright, htl, htr]
  simp only [C, convConst_def, Real.rpow_add_one two_ne_zero ν]; ring

/-- Natural-exponent specialization of `summable_exp_japaneseBracket_rpow` for $n \ge 2$. -/
theorem summable_exp_japaneseBracket_pow {n : ℕ} {β : ℝ} (hn : 2 ≤ n) (hβ : 0 ≤ β) (s m : ℤ) :
    Summable (fun k : ℤ ↦ Real.exp (-β * |(s - k : ℝ)| - β * |(k - m : ℝ)|) /
      ((japaneseBracket (s - k)) ^ n * (japaneseBracket (k - m)) ^ n)) := by
  simpa [Real.rpow_natCast] using
    summable_exp_japaneseBracket_rpow (show (1 : ℝ) < n by exact_mod_cast hn) hβ s m

/-- Natural-exponent specialization of `tsum_exp_japaneseBracket_rpow_le` for $n \ge 2$. -/
theorem tsum_exp_japaneseBracket_pow_le {n : ℕ} {β : ℝ} (hn : 2 ≤ n) (hβ : 0 ≤ β) (s m : ℤ) :
    (∑' k : ℤ, Real.exp (-β * |(s - k : ℝ)| - β * |(k - m : ℝ)|) /
        ((japaneseBracket (s - k)) ^ n * (japaneseBracket (k - m)) ^ n)) ≤
      convConst n * Real.exp (-β * |(s - m : ℝ)|) / (japaneseBracket (s - m)) ^ n := by
  simpa [Real.rpow_natCast] using
    tsum_exp_japaneseBracket_rpow_le (show (1 : ℝ) < n by exact_mod_cast hn) hβ s m

/-- Polynomial convolution bound ($\beta = 0$) for real exponent $\nu > 1$. -/
theorem tsum_inv_japaneseBracket_rpow_mul_le {ν : ℝ} (hν : 1 < ν) (s m : ℤ) :
    (∑' k : ℤ, 1 / ((japaneseBracket (s - k)) ^ ν * (japaneseBracket (k - m)) ^ ν)) ≤
      convConst ν / (japaneseBracket (s - m)) ^ ν := by
  simpa using tsum_exp_japaneseBracket_rpow_le hν le_rfl s m

/-- Polynomial convolution bound ($\beta = 0$) for integer exponent $n \ge 2$. -/
theorem tsum_inv_japaneseBracket_pow_mul_le {n : ℕ} (hn : 2 ≤ n) (s m : ℤ) :
    (∑' k : ℤ, 1 / ((japaneseBracket (s - k)) ^ n * (japaneseBracket (k - m)) ^ n)) ≤
      convConst n / (japaneseBracket (s - m)) ^ n := by
  simpa using tsum_exp_japaneseBracket_pow_le hn le_rfl s m

/-! ### 4. Hilbert space carriers, Fourier isometry, and infinite-matrix calculus -/

/-- The sequence Hilbert space $\ell^2(\mathbb{Z}, \mathbb{C})$ of Fourier coefficients. -/
abbrev SeqL2 : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- Positivity witness $0 < 2\pi$ for the period of the spatial circle
$\mathbb{R} / 2\pi\mathbb{Z}$. -/
noncomputable scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The spatial Hilbert space $L^2(\mathbb{R} / 2\pi\mathbb{Z}, \mathbb{C})$ with normalized Haar
measure. -/
abbrev TorusL2 : Type := MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))

/-- The canonical Fourier isometric isomorphism
$L^2(\mathbb{R}/2\pi\mathbb{Z}) \simeq \ell^2(\mathbb{Z})$ sending each square-integrable function
to its sequence of Fourier coefficients. -/
noncomputable def fourierIsometry : TorusL2 ≃ₗᵢ[ℂ] SeqL2 :=
  (@fourierBasis (2 * Real.pi) instFactTwoPiPos).repr

lemma fourierIsometry_apply (f : TorusL2) (k : ℤ) :
    fourierIsometry f k = fourierCoeff f k :=
  fourierBasis_repr f k

/-- The $\star$-algebra equivalence between bounded operators on $L^2(\mathbb{R}/2\pi\mathbb{Z})$
and bounded operators on $\ell^2(\mathbb{Z}, \mathbb{C})$ induced by `fourierIsometry`. -/
noncomputable def fourierConjEquiv : (TorusL2 →L[ℂ] TorusL2) ≃⋆ₐ[ℂ] (SeqL2 →L[ℂ] SeqL2) :=
  fourierIsometry.conjStarAlgEquiv

lemma fourierConjEquiv_apply (T : TorusL2 →L[ℂ] TorusL2) (x : SeqL2) :
    fourierConjEquiv T x = fourierIsometry (T (fourierIsometry.symm x)) := by rfl

lemma fourierConjEquiv_symm_apply (S : SeqL2 →L[ℂ] SeqL2) (f : TorusL2) :
    fourierConjEquiv.symm S f = fourierIsometry.symm (S (fourierIsometry f)) := by rfl

/-- Conjugation by the Fourier isometric isomorphism preserves the operator norm. -/
@[simp]
theorem norm_fourierConjEquiv (T : TorusL2 →L[ℂ] TorusL2) : ‖fourierConjEquiv T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
    rw [fourierConjEquiv_apply, fourierIsometry.norm_map]
    exact (T.le_opNorm _).trans_eq (by rw [fourierIsometry.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    have h : T f = fourierIsometry.symm (fourierConjEquiv T (fourierIsometry f)) := by
      simp [fourierConjEquiv_apply]
    rw [h, fourierIsometry.symm.norm_map]
    exact ((fourierConjEquiv T).le_opNorm _).trans_eq (by rw [fourierIsometry.norm_map])

@[simp, grind =]
theorem norm_fourierConjEquiv_symm (S : SeqL2 →L[ℂ] SeqL2) : ‖fourierConjEquiv.symm S‖ = ‖S‖ := by
  rw [← norm_fourierConjEquiv (fourierConjEquiv.symm S), StarAlgEquiv.apply_symm_apply]

/-- Conjugation by the Fourier isometric isomorphism preserves unitarity. -/
@[simp, grind =] theorem fourierConjEquiv_mem_unitary_iff (T : TorusL2 →L[ℂ] TorusL2) :
    fourierConjEquiv T ∈ unitary (SeqL2 →L[ℂ] SeqL2) ↔ T ∈ unitary (TorusL2 →L[ℂ] TorusL2) := by
  rw [Unitary.mem_iff, Unitary.mem_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · simpa [← map_star, ← map_mul] using congr_arg fourierConjEquiv.symm h1
  · simpa [← map_star, ← map_mul] using congr_arg fourierConjEquiv.symm h2
  · simpa [← map_star, ← map_mul] using congr_arg fourierConjEquiv h1
  · simpa [← map_star, ← map_mul] using congr_arg fourierConjEquiv h2

/-- Conjugation by the Fourier isometric isomorphism preserves operator compactness. -/
@[simp, grind =]
theorem isCompactOperator_fourierConjEquiv_iff (T : TorusL2 →L[ℂ] TorusL2) :
    IsCompactOperator (fourierConjEquiv T) ↔ IsCompactOperator T := by
  constructor
  · intro h
    have h' := (h.comp_clm (fourierIsometry : TorusL2 →L[ℂ] SeqL2)).clm_comp
      (fourierIsometry.symm : SeqL2 →L[ℂ] TorusL2)
    have heq :
        ⇑(fourierIsometry.symm : SeqL2 →L[ℂ] TorusL2) ∘
          (⇑(fourierConjEquiv T) ∘ ⇑(fourierIsometry : TorusL2 →L[ℂ] SeqL2)) = ⇑T := by
      ext f; simp [fourierConjEquiv_apply]
    rwa [heq] at h'
  · exact fun h ↦ (h.comp_clm (fourierIsometry.symm : SeqL2 →L[ℂ] TorusL2)).clm_comp
      (fourierIsometry : TorusL2 →L[ℂ] SeqL2)

/-- Standard orthonormal basis vector $e_k \in \ell^2(\mathbb{Z}, \mathbb{C})$ supported at $k$. -/
noncomputable def seqBasis (k : ℤ) : SeqL2 := lp.single 2 k (1 : ℂ)

lemma seqBasis_def (k : ℤ) : seqBasis k = lp.single 2 k (1 : ℂ) := by rfl

lemma seqBasis_apply (k j : ℤ) : seqBasis k j = if j = k then 1 else 0 := by
  rw [seqBasis_def, lp.single_apply, Pi.single_apply]

@[simp] lemma seqBasis_apply_self (k : ℤ) : seqBasis k k = 1 := by simp [seqBasis_apply]

lemma seqBasis_apply_of_ne {k j : ℤ} (h : j ≠ k) : seqBasis k j = 0 := by simp [seqBasis_apply, h]

@[simp] lemma norm_seqBasis (k : ℤ) : ‖seqBasis k‖ = 1 := by
  rw [seqBasis_def, lp.norm_single (by norm_num)]; simp

@[simp] lemma inner_seqBasis_left (j : ℤ) (x : SeqL2) : ⟪seqBasis j, x⟫_ℂ = x j := by
  rw [seqBasis_def, lp.inner_single_left]; simp

@[simp] lemma inner_seqBasis_right (x : SeqL2) (k : ℤ) : ⟪x, seqBasis k⟫_ℂ = star (x k) := by
  rw [seqBasis_def, lp.inner_single_right]; simp

lemma inner_seqBasis (j k : ℤ) : ⟪seqBasis j, seqBasis k⟫_ℂ = if j = k then 1 else 0 := by
  rw [inner_seqBasis_left, seqBasis_apply, eq_comm]

/-- Every vector $x \in \ell^2(\mathbb{Z}, \mathbb{C})$ expands unconditionally in `seqBasis`. -/
theorem hasSum_seqBasis (x : SeqL2) : HasSum (fun k : ℤ ↦ x k • seqBasis k) x := by
  refine (lp.hasSum_single (p := 2) (by simp) x).congr_fun fun k ↦ ?_
  rw [seqBasis_def, ← lp.single_smul, smul_eq_mul, mul_one]

lemma fourierIsometry_symm_seqBasis (k : ℤ) :
    fourierIsometry.symm (seqBasis k) = fourierLp (T := 2 * Real.pi) 2 k := by
  rw [fourierIsometry, seqBasis_def, HilbertBasis.repr_symm_single, coe_fourierBasis]

/-- The $(j, k)$ matrix entry $\langle e_j, T e_k \rangle$ of a bounded operator $T$ on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def seqMatrixEntry (T : SeqL2 →L[ℂ] SeqL2) (j k : ℤ) : ℂ :=
  ⟪seqBasis j, T (seqBasis k)⟫_ℂ

lemma seqMatrixEntry_def (T : SeqL2 →L[ℂ] SeqL2) (j k : ℤ) :
    seqMatrixEntry T j k = ⟪seqBasis j, T (seqBasis k)⟫_ℂ := by rfl

lemma seqMatrixEntry_apply (T : SeqL2 →L[ℂ] SeqL2) (j k : ℤ) :
    seqMatrixEntry T j k = (T (seqBasis k)) j := by rw [seqMatrixEntry_def, inner_seqBasis_left]

/-- Coordinatewise unconditional convergence of the matrix-vector product
$(Tx)_j = \sum_k T_{jk} x_k$. -/
theorem hasSum_seqMatrixEntry_mul (T : SeqL2 →L[ℂ] SeqL2) (x : SeqL2) (j : ℤ) :
    HasSum (fun k : ℤ ↦ seqMatrixEntry T j k * x k) ((T x) j) := by
  have h1 : HasSum (fun k : ℤ ↦ x k • T (seqBasis k)) (T x) := by
    simpa [map_smul] using T.hasSum (hasSum_seqBasis x)
  simpa only [innerSL_apply_apply, inner_seqBasis_left, map_smul, smul_eq_mul, mul_comm (x _),
    ← seqMatrixEntry_apply] using (innerSL ℂ (seqBasis j)).hasSum h1

theorem summable_seqMatrixEntry_mul (T : SeqL2 →L[ℂ] SeqL2) (x : SeqL2) (j : ℤ) :
    Summable (fun k : ℤ ↦ seqMatrixEntry T j k * x k) :=
  (hasSum_seqMatrixEntry_mul T x j).summable

theorem apply_eq_tsum_seqMatrixEntry (T : SeqL2 →L[ℂ] SeqL2) (x : SeqL2) (j : ℤ) :
    (T x) j = ∑' k : ℤ, seqMatrixEntry T j k * x k :=
  (hasSum_seqMatrixEntry_mul T x j).tsum_eq.symm

/-- Bounded linear operators on $\ell^2(\mathbb{Z}, \mathbb{C})$ are uniquely determined by their
infinite-matrix entries. -/
theorem ext_seqMatrixEntry {T₁ T₂ : SeqL2 →L[ℂ] SeqL2}
    (h : ∀ j k : ℤ, seqMatrixEntry T₁ j k = seqMatrixEntry T₂ j k) : T₁ = T₂ := by
  ext x j; rw [apply_eq_tsum_seqMatrixEntry, apply_eq_tsum_seqMatrixEntry]; simp_rw [h]

@[simp] lemma seqMatrixEntry_zero (j k : ℤ) : seqMatrixEntry 0 j k = 0 := by
  simp [seqMatrixEntry_apply]

@[simp] lemma seqMatrixEntry_add (T₁ T₂ : SeqL2 →L[ℂ] SeqL2) (j k : ℤ) :
    seqMatrixEntry (T₁ + T₂) j k = seqMatrixEntry T₁ j k + seqMatrixEntry T₂ j k := by
  simp [seqMatrixEntry_apply]

@[simp] lemma seqMatrixEntry_sub (T₁ T₂ : SeqL2 →L[ℂ] SeqL2) (j k : ℤ) :
    seqMatrixEntry (T₁ - T₂) j k = seqMatrixEntry T₁ j k - seqMatrixEntry T₂ j k := by
  simp [seqMatrixEntry_apply]

@[simp] lemma seqMatrixEntry_neg (T : SeqL2 →L[ℂ] SeqL2) (j k : ℤ) :
    seqMatrixEntry (-T) j k = -seqMatrixEntry T j k := by simp [seqMatrixEntry_apply]

@[simp] lemma seqMatrixEntry_smul (c : ℂ) (T : SeqL2 →L[ℂ] SeqL2) (j k : ℤ) :
    seqMatrixEntry (c • T) j k = c * seqMatrixEntry T j k := by simp [seqMatrixEntry_apply]

@[simp] lemma seqMatrixEntry_id (j k : ℤ) :
    seqMatrixEntry (ContinuousLinearMap.id ℂ SeqL2) j k = if j = k then 1 else 0 := by
  simp [seqMatrixEntry_apply, seqBasis_apply]

lemma seqMatrixEntry_one (j k : ℤ) :
    seqMatrixEntry (1 : SeqL2 →L[ℂ] SeqL2) j k = if j = k then 1 else 0 := seqMatrixEntry_id j k

theorem summable_seqMatrixEntry_comp (T₁ T₂ : SeqL2 →L[ℂ] SeqL2) (j k : ℤ) :
    Summable (fun s : ℤ ↦ seqMatrixEntry T₁ j s * seqMatrixEntry T₂ s k) := by
  simpa [seqMatrixEntry_apply] using summable_seqMatrixEntry_mul T₁ (T₂ (seqBasis k)) j

/-- Matrix entry of a composition of bounded operators on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem seqMatrixEntry_comp (T₁ T₂ : SeqL2 →L[ℂ] SeqL2) (j k : ℤ) :
    seqMatrixEntry (T₁.comp T₂) j k =
      ∑' s : ℤ, seqMatrixEntry T₁ j s * seqMatrixEntry T₂ s k := by
  rw [seqMatrixEntry_apply, ContinuousLinearMap.comp_apply, apply_eq_tsum_seqMatrixEntry]
  simp_rw [seqMatrixEntry_apply]

lemma seqMatrixEntry_mul (T₁ T₂ : SeqL2 →L[ℂ] SeqL2) (j k : ℤ) :
    seqMatrixEntry (T₁ * T₂) j k =
      ∑' s : ℤ, seqMatrixEntry T₁ j s * seqMatrixEntry T₂ s k := seqMatrixEntry_comp T₁ T₂ j k

@[simp] theorem seqMatrixEntry_adjoint (T : SeqL2 →L[ℂ] SeqL2) (j k : ℤ) :
    seqMatrixEntry (ContinuousLinearMap.adjoint T) j k = star (seqMatrixEntry T k j) := by
  rw [seqMatrixEntry_def, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (T (seqBasis j)) (seqBasis k), RCLike.star_def, seqMatrixEntry_def]

/-- Every matrix entry of a bounded operator on $\ell^2(\mathbb{Z}, \mathbb{C})$ is bounded in
modulus by the operator norm. -/
theorem norm_seqMatrixEntry_le_opNorm (T : SeqL2 →L[ℂ] SeqL2) (j k : ℤ) :
    ‖seqMatrixEntry T j k‖ ≤ ‖T‖ := by
  calc
    ‖seqMatrixEntry T j k‖ = ‖⟪seqBasis j, T (seqBasis k)⟫_ℂ‖ := by rfl
    _ ≤ ‖seqBasis j‖ * ‖T (seqBasis k)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖T‖ * ‖seqBasis k‖) := by
      rw [norm_seqBasis]; exact mul_le_mul_of_nonneg_left (T.le_opNorm _) zero_le_one
    _ = ‖T‖ := by simp

/-! ### 5. Hilbert–Schmidt, diagonal, and Schur / Toeplitz operator constructors -/

private lemma lp2_summable_sq {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : ℤ ↦ 𝕜) 2) :
    Summable (fun k : ℤ ↦ ‖x k‖ ^ 2) :=
  ((memℓp_gen_iff (p := 2) (by norm_num)).mp x.property).congr fun _ ↦ by norm_cast

private lemma lp2_norm_sq {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : ℤ ↦ 𝕜) 2) :
    ‖x‖ ^ 2 = ∑' k : ℤ, ‖x k‖ ^ 2 := by
  calc
    ‖x‖ ^ 2 = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by norm_cast
    _ = ∑' k : ℤ, ‖x k‖ ^ (2 : ℝ≥0∞).toReal := lp.norm_rpow_eq_tsum (by simp) x
    _ = ∑' k : ℤ, ‖x k‖ ^ 2 := by norm_cast

private lemma seqMatrixEntry_finset_sum {ι : Type*} (s : Finset ι)
    (G : ι → SeqL2 →L[ℂ] SeqL2) (j k : ℤ) :
    seqMatrixEntry (∑ i ∈ s, G i) j k = ∑ i ∈ s, seqMatrixEntry (G i) j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, seqMatrixEntry_add, ih, Finset.sum_insert ha]

section HilbertSchmidt

variable (K : ℤ → ℤ → ℂ) (hK : Summable (fun p : ℤ × ℤ ↦ ‖K p.1 p.2‖ ^ 2))

private noncomputable def hsRowVec (j : ℤ) : SeqL2 :=
  ⟨fun k ↦ star (K j k), memℓp_gen ((hK.prod_factor j).congr fun _ ↦ by norm_cast; simp)⟩

private lemma norm_sq_hsRowVec (j : ℤ) : ‖hsRowVec K hK j‖ ^ 2 = ∑' k : ℤ, ‖K j k‖ ^ 2 := by
  rw [lp2_norm_sq]; simp [hsRowVec]

private lemma inner_hsRowVec (j : ℤ) (x : SeqL2) :
    ⟪hsRowVec K hK j, x⟫_ℂ = ∑' k : ℤ, K j k * x k := by
  rw [lp.inner_eq_tsum]; exact tsum_congr fun k ↦ by simp [hsRowVec, RCLike.inner_apply, mul_comm]

private lemma hs_row_inner_sq_le (j : ℤ) (x : SeqL2) :
    ‖⟪hsRowVec K hK j, x⟫_ℂ‖ ^ 2 ≤ (∑' k : ℤ, ‖K j k‖ ^ 2) * ‖x‖ ^ 2 := by
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (hsRowVec K hK j) x
  simpa [mul_pow, norm_sq_hsRowVec] using pow_le_pow_left₀ (norm_nonneg _) hcs 2

private lemma memℓp_hs_apply (x : SeqL2) : Memℓp (fun j : ℤ ↦ ⟪hsRowVec K hK j, x⟫_ℂ) 2 := by
  have hsum : Summable (fun j : ℤ ↦ ‖⟪hsRowVec K hK j, x⟫_ℂ‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ hs_row_inner_sq_le K hK j x)
      (hK.prod.mul_right (‖x‖ ^ 2))
  exact memℓp_gen (hsum.congr fun _ ↦ by norm_cast)

private noncomputable def mkHilbertSchmidtLM : SeqL2 →ₗ[ℂ] SeqL2 where
  toFun x := ⟨fun j ↦ ⟪hsRowVec K hK j, x⟫_ℂ, memℓp_hs_apply K hK x⟩
  map_add' x y := by ext j; exact inner_add_right (hsRowVec K hK j) x y
  map_smul' c x := by ext j; exact inner_smul_right (hsRowVec K hK j) x c

private lemma mkHilbertSchmidtLM_bound (x : SeqL2) :
    ‖mkHilbertSchmidtLM K hK x‖ ≤ Real.sqrt (∑' p : ℤ × ℤ, ‖K p.1 p.2‖ ^ 2) * ‖x‖ := by
  have hnorm_sq :
      ‖mkHilbertSchmidtLM K hK x‖ ^ 2 ≤ (∑' p : ℤ × ℤ, ‖K p.1 p.2‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [lp2_norm_sq]
    refine ((lp2_summable_sq (mkHilbertSchmidtLM K hK x)).tsum_le_tsum
      (fun j ↦ hs_row_inner_sq_le K hK j x) (hK.prod.mul_right (‖x‖ ^ 2))).trans_eq ?_
    rw [tsum_mul_right, ← hK.tsum_prod]
  have hsq :
      ‖mkHilbertSchmidtLM K hK x‖ ^ 2 ≤
        (Real.sqrt (∑' p : ℤ × ℤ, ‖K p.1 p.2‖ ^ 2) * ‖x‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Bounded Hilbert–Schmidt operator on $\ell^2(\mathbb{Z}, \mathbb{C})$ associated with a
square-summable kernel $K : \mathbb{Z} \to \mathbb{Z} \to \mathbb{C}$. -/
noncomputable def mkHilbertSchmidtCLM : SeqL2 →L[ℂ] SeqL2 :=
  (mkHilbertSchmidtLM K hK).mkContinuous (Real.sqrt (∑' p : ℤ × ℤ, ‖K p.1 p.2‖ ^ 2))
    (mkHilbertSchmidtLM_bound K hK)

lemma mkHilbertSchmidtCLM_apply (x : SeqL2) (j : ℤ) :
    (mkHilbertSchmidtCLM K hK x) j = ∑' k : ℤ, K j k * x k := inner_hsRowVec K hK j x

@[simp]
theorem seqMatrixEntry_mkHilbertSchmidtCLM (j k : ℤ) :
    seqMatrixEntry (mkHilbertSchmidtCLM K hK) j k = K j k := by
  rw [seqMatrixEntry_apply]
  change ⟪hsRowVec K hK j, seqBasis k⟫_ℂ = K j k
  rw [inner_seqBasis_right]; simp [hsRowVec]

/-- The operator norm of `mkHilbertSchmidtCLM K hK` is bounded by its Hilbert–Schmidt norm
$\left(\sum_{p \in \mathbb{Z}^2} \|K_{p_1, p_2}\|^2\right)^{1/2}$. -/
theorem norm_mkHilbertSchmidtCLM_le :
    ‖mkHilbertSchmidtCLM K hK‖ ≤ Real.sqrt (∑' p : ℤ × ℤ, ‖K p.1 p.2‖ ^ 2) :=
  (mkHilbertSchmidtLM K hK).mkContinuous_norm_le (Real.sqrt_nonneg _)
    (mkHilbertSchmidtLM_bound K hK)

end HilbertSchmidt

private noncomputable def seqRankOneCLM (j k : ℤ) : SeqL2 →L[ℂ] SeqL2 :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℤ ↦ ℂ) 2 j).comp (innerSL ℂ (seqBasis k))

private lemma seqMatrixEntry_seqRankOneCLM (j k a b : ℤ) :
    seqMatrixEntry (seqRankOneCLM j k) a b = if a = j ∧ b = k then 1 else 0 := by
  rw [seqMatrixEntry_apply, seqRankOneCLM, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, inner_seqBasis, lp.singleContinuousLinearMap_apply,
    lp.single_apply, Pi.single_apply]
  split_ifs <;> simp_all

private lemma isCompactOperator_seqRankOneCLM (j k : ℤ) :
    IsCompactOperator (seqRankOneCLM j k) :=
  (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (seqBasis k))).clm_comp
    (lp.singleContinuousLinearMap ℂ (fun _ : ℤ ↦ ℂ) 2 j)

private lemma seqMatrixEntry_hsFiniteApprox (K : ℤ → ℤ → ℂ) (s : Finset (ℤ × ℤ)) (j k : ℤ) :
    seqMatrixEntry (∑ p ∈ s, K p.1 p.2 • seqRankOneCLM p.1 p.2) j k =
      if (j, k) ∈ s then K j k else 0 := by
  rw [seqMatrixEntry_finset_sum]
  simp_rw [seqMatrixEntry_smul, seqMatrixEntry_seqRankOneCLM]
  split_ifs with hjk
  · rw [Finset.sum_eq_single (j, k)]
    · simp
    · intro p _ hpne
      have : ¬(j = p.1 ∧ k = p.2) := fun ⟨hj, hk⟩ ↦ hpne (Prod.ext hj.symm hk.symm)
      simp [this]
    · exact fun hnot ↦ absurd hjk hnot
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    have : ¬(j = p.1 ∧ k = p.2) := fun ⟨hj, hk⟩ ↦ hjk (hj ▸ hk ▸ hp)
    simp [this]

private def hsRemKernel (K : ℤ → ℤ → ℂ) (s : Finset (ℤ × ℤ)) (j k : ℤ) : ℂ :=
  if (j, k) ∈ s then 0 else K j k

private lemma hs_tail_tsum_eq {K : ℤ → ℤ → ℂ}
    (hK : Summable (fun p : ℤ × ℤ ↦ ‖K p.1 p.2‖ ^ 2)) (s : Finset (ℤ × ℤ)) :
    (∑' p : ℤ × ℤ, ‖hsRemKernel K s p.1 p.2‖ ^ 2) =
      (∑' p : ℤ × ℤ, ‖K p.1 p.2‖ ^ 2) - ∑ p ∈ s, ‖K p.1 p.2‖ ^ 2 := by
  have hind : Summable (fun p : ℤ × ℤ ↦ if p ∈ s then ‖K p.1 p.2‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := s) fun p hp ↦ by simp [hp]
  have hfin : (∑' p : ℤ × ℤ, if p ∈ s then ‖K p.1 p.2‖ ^ 2 else 0) = ∑ p ∈ s, ‖K p.1 p.2‖ ^ 2 :=
    (tsum_eq_sum (s := s) fun p hp ↦ by simp [hp]).trans
      (Finset.sum_congr rfl fun p hp ↦ by simp [hp])
  have hadd : (fun p : ℤ × ℤ ↦ ‖hsRemKernel K s p.1 p.2‖ ^ 2) =
      (fun p : ℤ × ℤ ↦ ‖K p.1 p.2‖ ^ 2 - if p ∈ s then ‖K p.1 p.2‖ ^ 2 else 0) := by
    ext ⟨j, k⟩; simp only [hsRemKernel]; split_ifs <;> simp
  rw [hadd, hK.tsum_sub hind, hfin]

private lemma isCompactOperator_of_norm_tendsto {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ι → E →L[ℂ] E} {T : E →L[ℂ] E} {l : Filter ι} [l.NeBot]
    (hF : ∀ i, IsCompactOperator (F i))
    (hlim : Tendsto (fun i ↦ ‖T - F i‖) l (𝓝 0)) : IsCompactOperator T := by
  refine isCompactOperator_of_tendsto (l := l) (F := F) ?_ (Eventually.of_forall hF)
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with i hi
  rwa [dist_comm, dist_eq_norm]

private lemma isCompactOperator_hsFiniteApprox (K : ℤ → ℤ → ℂ) (s : Finset (ℤ × ℤ)) :
    IsCompactOperator ((∑ p ∈ s, K p.1 p.2 • seqRankOneCLM p.1 p.2 : SeqL2 →L[ℂ] SeqL2)) := by
  induction s using Finset.induction_on with
  | empty => simpa using isCompactOperator_zero (M₁ := SeqL2) (M₂ := SeqL2)
  | insert p t hp ih =>
    rw [Finset.sum_insert hp, FunLike.coe_add, FunLike.coe_smul]
    exact ((isCompactOperator_seqRankOneCLM p.1 p.2).smul (K p.1 p.2)).add ih

/-- Every Hilbert–Schmidt operator on $\ell^2(\mathbb{Z}, \mathbb{C})$ is compact. -/
theorem isCompactOperator_mkHilbertSchmidtCLM (K : ℤ → ℤ → ℂ)
    (hK : Summable (fun p : ℤ × ℤ ↦ ‖K p.1 p.2‖ ^ 2)) :
    IsCompactOperator (mkHilbertSchmidtCLM K hK) := by
  refine isCompactOperator_of_norm_tendsto (l := atTop) (isCompactOperator_hsFiniteApprox K) ?_
  have hhas : Tendsto (fun s : Finset (ℤ × ℤ) ↦ ∑ p ∈ s, ‖K p.1 p.2‖ ^ 2)
      atTop (𝓝 (∑' p : ℤ × ℤ, ‖K p.1 p.2‖ ^ 2)) := by
    simpa only [HasSum, SummationFilter.unconditional_filter] using hK.hasSum
  have hsub := (tendsto_const_nhds (x := ∑' p : ℤ × ℤ, ‖K p.1 p.2‖ ^ 2)).sub hhas
  rw [sub_self] at hsub
  have htail : Tendsto (fun s : Finset (ℤ × ℤ) ↦
      Real.sqrt ((∑' p : ℤ × ℤ, ‖K p.1 p.2‖ ^ 2) - ∑ p ∈ s, ‖K p.1 p.2‖ ^ 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsub
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) htail
  have hrem : Summable (fun p : ℤ × ℤ ↦ ‖hsRemKernel K s p.1 p.2‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ⟨j, k⟩ ↦ ?_) hK
    simp only [hsRemKernel]; split_ifs <;> simp
  have hdiff : mkHilbertSchmidtCLM K hK - ∑ p ∈ s, K p.1 p.2 • seqRankOneCLM p.1 p.2 =
      mkHilbertSchmidtCLM (hsRemKernel K s) hrem := by
    apply ext_seqMatrixEntry; intro j k
    rw [seqMatrixEntry_sub, seqMatrixEntry_mkHilbertSchmidtCLM,
      seqMatrixEntry_mkHilbertSchmidtCLM, seqMatrixEntry_hsFiniteApprox]
    simp only [hsRemKernel]; split_ifs <;> simp
  rw [hdiff]
  exact (norm_mkHilbertSchmidtCLM_le _ hrem).trans_eq (by rw [hs_tail_tsum_eq hK s])

private lemma memℓp_diag_apply {d : ℤ → ℂ}
    (hd : BddAbove (Set.range fun k ↦ ‖d k‖)) (x : SeqL2) :
    Memℓp (fun k : ℤ ↦ d k * x k) 2 := by
  let C : ℝ := ⨆ k : ℤ, ‖d k‖
  have hsum : Summable (fun k : ℤ ↦ ‖d k * x k‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((lp2_summable_sq x).mul_left (C ^ 2))
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (le_ciSup hd k) 2) (sq_nonneg _)
  exact memℓp_gen (hsum.congr fun _ ↦ by norm_cast)

private noncomputable def mkDiagLM (d : ℤ → ℂ)
    (hd : BddAbove (Set.range fun k ↦ ‖d k‖)) : SeqL2 →ₗ[ℂ] SeqL2 where
  toFun x := ⟨fun k ↦ d k * x k, memℓp_diag_apply hd x⟩
  map_add' x y := by ext k; exact mul_add (d k) (x k) (y k)
  map_smul' c x := by ext k; simp [mul_left_comm]

private lemma mkDiagLM_bound (d : ℤ → ℂ)
    (hd : BddAbove (Set.range fun k ↦ ‖d k‖)) (x : SeqL2) :
    ‖mkDiagLM d hd x‖ ≤ (⨆ k : ℤ, ‖d k‖) * ‖x‖ := by
  let C : ℝ := ⨆ k : ℤ, ‖d k‖
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (d 0)) (le_ciSup hd 0)
  have hsq : ‖mkDiagLM d hd x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [lp2_norm_sq, mul_pow, lp2_norm_sq, ← tsum_mul_left]
    refine (lp2_summable_sq (mkDiagLM d hd x)).tsum_le_tsum (fun k ↦ ?_)
      ((lp2_summable_sq x).mul_left (C ^ 2))
    change ‖d k * x k‖ ^ 2 ≤ C ^ 2 * ‖x k‖ ^ 2; rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (le_ciSup hd k) 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hC0 (norm_nonneg x))

/-- Bounded diagonal operator on $\ell^2(\mathbb{Z}, \mathbb{C})$ multiplying coordinate $k$ by
$d_k$. -/
noncomputable def mkDiagCLM (d : ℤ → ℂ)
    (hd : BddAbove (Set.range fun k ↦ ‖d k‖)) : SeqL2 →L[ℂ] SeqL2 :=
  (mkDiagLM d hd).mkContinuous (⨆ k : ℤ, ‖d k‖) (mkDiagLM_bound d hd)

@[simp, grind =] lemma mkDiagCLM_apply (d : ℤ → ℂ) (hd : BddAbove (Set.range fun k ↦ ‖d k‖))
    (x : SeqL2) (k : ℤ) : (mkDiagCLM d hd x) k = d k * x k := by rfl

@[simp, grind =] theorem seqMatrixEntry_mkDiagCLM (d : ℤ → ℂ)
    (hd : BddAbove (Set.range fun k ↦ ‖d k‖)) (j k : ℤ) :
    seqMatrixEntry (mkDiagCLM d hd) j k = if j = k then d j else 0 := by
  rw [seqMatrixEntry_apply, mkDiagCLM_apply, seqBasis_apply]; split_ifs <;> simp

/-- Norm bound for a bounded diagonal operator on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem norm_mkDiagCLM_le (d : ℤ → ℂ) (hd : BddAbove (Set.range fun k ↦ ‖d k‖))
    {C : ℝ} (hC : ∀ k : ℤ, ‖d k‖ ≤ C) : ‖mkDiagCLM d hd‖ ≤ C :=
  ((mkDiagLM d hd).mkContinuous_norm_le
    (le_trans (norm_nonneg (d 0)) (le_ciSup hd 0)) (mkDiagLM_bound d hd)).trans (ciSup_le hC)

theorem mkDiagCLM_comp (d₁ d₂ : ℤ → ℂ)
    (hd₁ : BddAbove (Set.range fun k ↦ ‖d₁ k‖)) (hd₂ : BddAbove (Set.range fun k ↦ ‖d₂ k‖))
    (hd₁₂ : BddAbove (Set.range fun k ↦ ‖d₁ k * d₂ k‖)) :
    (mkDiagCLM d₁ hd₁).comp (mkDiagCLM d₂ hd₂) = mkDiagCLM (fun k ↦ d₁ k * d₂ k) hd₁₂ := by
  ext x k
  change (mkDiagCLM d₁ hd₁ (mkDiagCLM d₂ hd₂ x)) k = (mkDiagCLM (fun k ↦ d₁ k * d₂ k) hd₁₂ x) k
  rw [mkDiagCLM_apply, mkDiagCLM_apply, mkDiagCLM_apply, mul_assoc]

theorem mkDiagCLM_adjoint (d : ℤ → ℂ) (hd : BddAbove (Set.range fun k ↦ ‖d k‖)) :
    ContinuousLinearMap.adjoint (mkDiagCLM d hd) =
      mkDiagCLM (fun k ↦ star (d k)) (by simpa using hd) := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_adjoint, seqMatrixEntry_mkDiagCLM, seqMatrixEntry_mkDiagCLM]
  rcases eq_or_ne j k with rfl | hjk
  · simp
  · simp [hjk, hjk.symm]

private lemma complex_star_mul_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    star z * z = 1 ∧ z * star z = 1 := by
  have h1 : z * star z = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  exact ⟨mul_comm (star z) z ▸ h1, h1⟩

/-- Linear isometric equivalence of $\ell^2(\mathbb{Z}, \mathbb{C})$ given by a unimodular
diagonal sequence $\|d_k\| = 1$. -/
noncomputable def mkUnitaryDiagLIE (d : ℤ → ℂ) (hd : ∀ k : ℤ, ‖d k‖ = 1) :
    SeqL2 ≃ₗᵢ[ℂ] SeqL2 :=
  let hbd : BddAbove (Set.range fun k ↦ ‖d k‖) := ⟨1, by rintro _ ⟨k, rfl⟩; exact (hd k).le⟩
  let hbd' : BddAbove (Set.range fun k ↦ ‖star (d k)‖) := ⟨1, by rintro _ ⟨k, rfl⟩; simp [hd k]⟩
  { toLinearEquiv :=
      { toFun := mkDiagCLM d hbd
        map_add' := map_add _
        map_smul' := map_smul _
        invFun := mkDiagCLM (fun k ↦ star (d k)) hbd'
        left_inv := fun x ↦ lp.ext <| funext fun k ↦ by
          rw [mkDiagCLM_apply, mkDiagCLM_apply, ← mul_assoc,
            (complex_star_mul_of_norm_eq_one (hd k)).1, one_mul]
        right_inv := fun x ↦ lp.ext <| funext fun k ↦ by
          rw [mkDiagCLM_apply, mkDiagCLM_apply, ← mul_assoc,
            (complex_star_mul_of_norm_eq_one (hd k)).2, one_mul] }
    norm_map' := fun x ↦ by
      change ‖mkDiagCLM d hbd x‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), lp2_norm_sq, lp2_norm_sq]
      refine tsum_congr fun k ↦ ?_
      have hk := mkDiagCLM_apply d hbd x k
      change ‖(mkDiagCLM d hbd x) k‖ ^ 2 = ‖x k‖ ^ 2
      rw [hk, norm_mul, hd k, one_mul] }

@[simp] lemma mkUnitaryDiagLIE_apply (d : ℤ → ℂ) (hd : ∀ k : ℤ, ‖d k‖ = 1) (x : SeqL2) (k : ℤ) :
    (mkUnitaryDiagLIE d hd x) k = d k * x k := by rfl

/-- Unitary element of $\mathcal{B}(\ell^2(\mathbb{Z}, \mathbb{C}))$ associated with a unimodular
diagonal sequence $\|d_k\| = 1$. -/
noncomputable def mkUnitaryDiag (d : ℤ → ℂ) (hd : ∀ k : ℤ, ‖d k‖ = 1) :
    unitary (SeqL2 →L[ℂ] SeqL2) :=
  Unitary.linearIsometryEquiv.symm (mkUnitaryDiagLIE d hd)

@[simp]
lemma coe_mkUnitaryDiag (d : ℤ → ℂ) (hd : ∀ k : ℤ, ‖d k‖ = 1) :
    (mkUnitaryDiag d hd : SeqL2 →L[ℂ] SeqL2) =
      mkDiagCLM d ⟨1, by rintro _ ⟨k, rfl⟩; exact (hd k).le⟩ := by ext x k; rfl

theorem mkDiagCLM_mem_unitary (d : ℤ → ℂ) (hd : BddAbove (Set.range fun k ↦ ‖d k‖))
    (hunit : ∀ k : ℤ, ‖d k‖ = 1) : mkDiagCLM d hd ∈ unitary (SeqL2 →L[ℂ] SeqL2) := by
  have heq : mkDiagCLM d hd = (mkUnitaryDiag d hunit : SeqL2 →L[ℂ] SeqL2) := by ext x k; rfl
  rw [heq]; exact (mkUnitaryDiag d hunit).property

section Schur

private lemma schur_row_mul_summable {K : ℤ → ℤ → ℂ}
    (hrow : ∀ j : ℤ, Summable (fun k : ℤ ↦ ‖K j k‖)) (x : SeqL2) (j : ℤ) :
    Summable (fun k : ℤ ↦ K j k * x k) := by
  refine Summable.of_norm_bounded ((hrow j).mul_right ‖x‖) fun k ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) x k) (norm_nonneg _)

private lemma schur_row_norm_sq_le {K : ℤ → ℤ → ℂ} {C₁ : ℝ}
    (hrow : ∀ j : ℤ, Summable (fun k : ℤ ↦ ‖K j k‖))
    (hC₁ : ∀ j : ℤ, (∑' k : ℤ, ‖K j k‖) ≤ C₁) (x : SeqL2) (j : ℤ) :
    ‖∑' k : ℤ, K j k * x k‖ ^ 2 ≤ C₁ * ∑' k : ℤ, ‖K j k‖ * ‖x k‖ ^ 2 := by
  have hsum_sq : Summable (fun k : ℤ ↦ ‖K j k‖ * ‖x k‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((hrow j).mul_right (‖x‖ ^ 2))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) x k) 2)
      (norm_nonneg _)
  let a : lp (fun _ : ℤ ↦ ℝ) 2 :=
    ⟨fun k ↦ Real.sqrt ‖K j k‖, memℓp_gen ((hrow j).congr fun k ↦ by
      norm_cast; simp [Real.sq_sqrt (norm_nonneg _)])⟩
  let b : lp (fun _ : ℤ ↦ ℝ) 2 :=
    ⟨fun k ↦ Real.sqrt ‖K j k‖ * ‖x k‖, memℓp_gen (hsum_sq.congr fun k ↦ by
      norm_cast; simp [mul_pow, Real.sq_sqrt (norm_nonneg _)])⟩
  have hnorm_tsum : ‖∑' k : ℤ, K j k * x k‖ ≤ ∑' k : ℤ, ‖K j k‖ * ‖x k‖ := by
    simpa [norm_mul] using norm_tsum_le_tsum_norm (schur_row_mul_summable hrow x j).norm
  have hinner_ab : ⟪a, b⟫_ℝ = ∑' k : ℤ, ‖K j k‖ * ‖x k‖ := by
    rw [lp.inner_eq_tsum]; refine tsum_congr fun k ↦ ?_
    change (Real.sqrt ‖K j k‖ * ‖x k‖) * Real.sqrt ‖K j k‖ = ‖K j k‖ * ‖x k‖
    rw [mul_right_comm, ← sq, Real.sq_sqrt (norm_nonneg _)]
  have ha_sq : ‖a‖ ^ 2 = ∑' k : ℤ, ‖K j k‖ := by
    rw [lp2_norm_sq]; exact tsum_congr fun k ↦ by simp [a, Real.sq_sqrt (norm_nonneg _)]
  have hb_sq : ‖b‖ ^ 2 = ∑' k : ℤ, ‖K j k‖ * ‖x k‖ ^ 2 := by
    rw [lp2_norm_sq]; exact tsum_congr fun k ↦ by simp [b, mul_pow, Real.sq_sqrt (norm_nonneg _)]
  calc
    ‖∑' k : ℤ, K j k * x k‖ ^ 2 ≤ (∑' k : ℤ, ‖K j k‖ * ‖x k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_tsum 2
    _ = ‖⟪a, b⟫_ℝ‖ ^ 2 := by rw [← hinner_ab, Real.norm_eq_abs, sq_abs]
    _ ≤ (‖a‖ * ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) a b) 2
    _ = (∑' k : ℤ, ‖K j k‖) * ∑' k : ℤ, ‖K j k‖ * ‖x k‖ ^ 2 := by rw [mul_pow, ha_sq, hb_sq]
    _ ≤ C₁ * ∑' k : ℤ, ‖K j k‖ * ‖x k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hC₁ j) (tsum_nonneg fun _ ↦ by positivity)

private lemma schur_finset_sum_sq_le {K : ℤ → ℤ → ℂ} {C₁ C₂ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hrow : ∀ j : ℤ, Summable (fun k : ℤ ↦ ‖K j k‖)) (hC₁ : ∀ j : ℤ, (∑' k : ℤ, ‖K j k‖) ≤ C₁)
    (hcol : ∀ k : ℤ, Summable (fun j : ℤ ↦ ‖K j k‖)) (hC₂ : ∀ k : ℤ, (∑' j : ℤ, ‖K j k‖) ≤ C₂)
    (x : SeqL2) (s : Finset ℤ) : (∑ j ∈ s, ‖∑' k : ℤ, K j k * x k‖ ^ 2) ≤ C₁ * C₂ * ‖x‖ ^ 2 := by
  have hterm_sum : ∀ j : ℤ, Summable (fun k : ℤ ↦ ‖K j k‖ * ‖x k‖ ^ 2) := fun j ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((hrow j).mul_right (‖x‖ ^ 2))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) x k) 2)
      (norm_nonneg _)
  calc
    (∑ j ∈ s, ‖∑' k : ℤ, K j k * x k‖ ^ 2) ≤
        ∑ j ∈ s, C₁ * ∑' k : ℤ, ‖K j k‖ * ‖x k‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ schur_row_norm_sq_le hrow hC₁ x j
    _ = C₁ * ∑' k : ℤ, ∑ j ∈ s, ‖K j k‖ * ‖x k‖ ^ 2 := by
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun j _ ↦ hterm_sum j)]
    _ ≤ C₁ * ∑' k : ℤ, C₂ * ‖x k‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hC₁0
      refine (summable_sum fun j _ ↦ hterm_sum j).tsum_le_tsum (fun k ↦ ?_)
        ((lp2_summable_sq x).mul_left C₂)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (((hcol k).sum_le_tsum s fun _ _ ↦ norm_nonneg _).trans (hC₂ k)) (sq_nonneg _)
    _ = C₁ * C₂ * ‖x‖ ^ 2 := by rw [tsum_mul_left, lp2_norm_sq]; ring

variable (K : ℤ → ℤ → ℂ) {C₁ C₂ : ℝ} (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
  (hrow : ∀ j : ℤ, Summable (fun k : ℤ ↦ ‖K j k‖))
  (hC₁ : ∀ j : ℤ, (∑' k : ℤ, ‖K j k‖) ≤ C₁)
  (hcol : ∀ k : ℤ, Summable (fun j : ℤ ↦ ‖K j k‖))
  (hC₂ : ∀ k : ℤ, (∑' j : ℤ, ‖K j k‖) ≤ C₂)

private noncomputable def mkSchurLM : SeqL2 →ₗ[ℂ] SeqL2 where
  toFun x := ⟨fun j ↦ ∑' k : ℤ, K j k * x k,
    memℓp_gen' (C := C₁ * C₂ * ‖x‖ ^ 2) fun s ↦ by
      convert schur_finset_sum_sq_le hC₁0 hrow hC₁ hcol hC₂ x s using 2; norm_cast⟩
  map_add' x y := by
    ext j
    change (∑' k : ℤ, K j k * (x k + y k)) =
      (∑' k : ℤ, K j k * x k) + ∑' k : ℤ, K j k * y k
    simp_rw [mul_add]
    exact (schur_row_mul_summable hrow x j).tsum_add (schur_row_mul_summable hrow y j)
  map_smul' c x := by
    ext j
    change (∑' k : ℤ, K j k * (c * x k)) = c * ∑' k : ℤ, K j k * x k
    simp_rw [mul_left_comm (K j _) c, tsum_mul_left]

include hC₂0

private lemma mkSchurLM_bound (x : SeqL2) :
    ‖mkSchurLM K hC₁0 hrow hC₁ hcol hC₂ x‖ ≤ Real.sqrt (C₁ * C₂) * ‖x‖ := by
  let y := mkSchurLM K hC₁0 hrow hC₁ hcol hC₂ x
  have htsum_le : (∑' j : ℤ, ‖y j‖ ^ 2) ≤ C₁ * C₂ * ‖x‖ ^ 2 :=
    (lp2_summable_sq y).tsum_le_of_sum_le fun s ↦
      schur_finset_sum_sq_le hC₁0 hrow hC₁ hcol hC₂ x s
  have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt (C₁ * C₂) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hC₁0 hC₂0), lp2_norm_sq]; exact htsum_le
  exact le_of_sq_le_sq hsq (by positivity)

/-- Schur-test operator constructor on $\ell^2(\mathbb{Z}, \mathbb{C})$ from uniform $\ell^1$
row and column bounds $C_1$ and $C_2$, yielding operator norm at most $\sqrt{C_1 C_2}$. -/
noncomputable def mkSchurCLM : SeqL2 →L[ℂ] SeqL2 :=
  (mkSchurLM K hC₁0 hrow hC₁ hcol hC₂).mkContinuous (Real.sqrt (C₁ * C₂))
    (mkSchurLM_bound K hC₁0 hC₂0 hrow hC₁ hcol hC₂)

lemma mkSchurCLM_apply (x : SeqL2) (j : ℤ) :
    (mkSchurCLM K hC₁0 hC₂0 hrow hC₁ hcol hC₂ x) j = ∑' k : ℤ, K j k * x k := by rfl

@[simp] theorem seqMatrixEntry_mkSchurCLM (j k : ℤ) :
    seqMatrixEntry (mkSchurCLM K hC₁0 hC₂0 hrow hC₁ hcol hC₂) j k = K j k := by
  rw [seqMatrixEntry_apply, mkSchurCLM_apply, tsum_eq_single k]
  · simp
  · exact fun m hm ↦ by simp [seqBasis_apply_of_ne hm]

/-- Schur operator norm bound $\|\mathrm{Schur}(K)\| \le \sqrt{C_1 C_2}$. -/
theorem norm_mkSchurCLM_le :
    ‖mkSchurCLM K hC₁0 hC₂0 hrow hC₁ hcol hC₂‖ ≤ Real.sqrt (C₁ * C₂) :=
  (mkSchurLM K hC₁0 hrow hC₁ hcol hC₂).mkContinuous_norm_le (Real.sqrt_nonneg _)
    (mkSchurLM_bound K hC₁0 hC₂0 hrow hC₁ hcol hC₂)

end Schur

section Toeplitz

variable (w : ℤ → ℂ) (hw : Summable (fun m : ℤ ↦ ‖w m‖))

/-- Bounded Toeplitz ($\ell^1$-convolution) operator on $\ell^2(\mathbb{Z}, \mathbb{C})$ with
matrix entry $T_{jk} = w_{j - k}$ for an absolutely summable symbol
$w : \mathbb{Z} \to \mathbb{C}$. -/
noncomputable def mkToeplitzCLM : SeqL2 →L[ℂ] SeqL2 :=
  mkSchurCLM (fun j k ↦ w (j - k)) (C₁ := ∑' m : ℤ, ‖w m‖) (C₂ := ∑' m : ℤ, ‖w m‖)
    (tsum_nonneg fun _ ↦ norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
    (fun j ↦ (Equiv.subLeft j).summable_iff.mpr hw)
    (fun j ↦ le_of_eq <| (Equiv.subLeft j).tsum_eq (fun m ↦ ‖w m‖))
    (fun k ↦ (Equiv.subRight k).summable_iff.mpr hw)
    (fun k ↦ le_of_eq <| (Equiv.subRight k).tsum_eq (fun m ↦ ‖w m‖))

lemma mkToeplitzCLM_apply (x : SeqL2) (j : ℤ) :
    (mkToeplitzCLM w hw x) j = ∑' k : ℤ, w (j - k) * x k := by rfl

@[simp] theorem seqMatrixEntry_mkToeplitzCLM (j k : ℤ) :
    seqMatrixEntry (mkToeplitzCLM w hw) j k = w (j - k) :=
  seqMatrixEntry_mkSchurCLM _ _ _ _ _ _ _ j k

/-- Young's $\ell^1 * \ell^2 \to \ell^2$ operator norm bound:
$\|\mathrm{Toeplitz}(w)\| \le \sum_{m \in \mathbb{Z}} \|w_m\|$. -/
theorem norm_mkToeplitzCLM_le : ‖mkToeplitzCLM w hw‖ ≤ ∑' m : ℤ, ‖w m‖ := by
  have h := norm_mkSchurCLM_le (fun j k ↦ w (j - k))
    (C₁ := ∑' m : ℤ, ‖w m‖) (C₂ := ∑' m : ℤ, ‖w m‖)
    (tsum_nonneg fun _ ↦ norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
    (fun j ↦ (Equiv.subLeft j).summable_iff.mpr hw)
    (fun j ↦ le_of_eq <| (Equiv.subLeft j).tsum_eq (fun m ↦ ‖w m‖))
    (fun k ↦ (Equiv.subRight k).summable_iff.mpr hw)
    (fun k ↦ le_of_eq <| (Equiv.subRight k).tsum_eq (fun m ↦ ‖w m‖))
  rwa [← sq, Real.sqrt_sq (tsum_nonneg fun _ ↦ norm_nonneg _)] at h

theorem mkToeplitzCLM_adjoint :
    ContinuousLinearMap.adjoint (mkToeplitzCLM w hw) =
      mkToeplitzCLM (fun m ↦ star (w (-m)))
        (((Equiv.neg ℤ).summable_iff.mpr hw).congr fun m ↦ by simp) := by
  apply ext_seqMatrixEntry; intro j k; simp [neg_sub]

end Toeplitz

/-! ### 6. Spatial Fourier coefficients and the $C^{\alpha,\beta,\gamma}$ smooth potential class -/

/-- The $k$-th spatial Fourier coefficient $v_k(t)$ of a real-valued potential
$V : (\mathbb{R}/2\pi\mathbb{Z}) \to \mathbb{R} \to \mathbb{R}$ at time $t$. -/
noncomputable def spatialFourierCoeff
    (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (k : ℤ) (t : ℝ) : ℂ :=
  fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (V x t : ℂ)) k

lemma spatialFourierCoeff_def (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (k : ℤ) (t : ℝ) :
    spatialFourierCoeff V k t =
      fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (V x t : ℂ)) k := by rfl

/-- Reality symmetry $v_{-k}(t) = \overline{v_k(t)}$ for spatial Fourier modes of a real-valued
potential $V$. -/
theorem spatialFourierCoeff_neg (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (k : ℤ) (t : ℝ) :
    spatialFourierCoeff V (-k) t = star (spatialFourierCoeff V k t) := by
  rw [spatialFourierCoeff_def, spatialFourierCoeff_def, fourierCoeff, fourierCoeff,
    RCLike.star_def, ← integral_conj]
  congr 1 with x
  rw [neg_neg, smul_eq_mul, smul_eq_mul, map_mul, fourier_neg, starRingEnd_self_apply,
    Complex.conj_ofReal]

/-- Interval-integral formula $v_k(t) = \frac{1}{2\pi} \int_0^{2\pi} e^{-ikx} V(x, t)\,dx$. -/
theorem spatialFourierCoeff_eq_intervalIntegral
    (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (k : ℤ) (t : ℝ) :
    spatialFourierCoeff V k t =
      (1 / (2 * Real.pi)) •
        ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * k * x) * (V x t : ℂ) := by
  rw [spatialFourierCoeff_def,
    fourierCoeff_eq_intervalIntegral (fun x : AddCircle (2 * Real.pi) ↦ (V x t : ℂ)) k 0,
    zero_add]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fourier_coe_apply, smul_eq_mul]; congr 2
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [h2pi]

/-- Time-periodicity of $V$ induces time-periodicity of every spatial Fourier mode $v_k$. -/
theorem periodic_spatialFourierCoeff {V : AddCircle (2 * Real.pi) → ℝ → ℝ}
    (hper : ∀ x : AddCircle (2 * Real.pi), Function.Periodic (V x) (2 * Real.pi)) (k : ℤ) :
    Function.Periodic (spatialFourierCoeff V k) (2 * Real.pi) := fun t ↦ by
  simp_rw [spatialFourierCoeff_def, hper _ t]

/-- The $C^\gamma$-norm on $2\pi$-periodic functions $f : \mathbb{R} \to \mathbb{C}$, defined as
$\max_{0 \le r \le \gamma} \sup_{t \in [0, 2\pi]} \|f^{(r)}(t)\|$. -/
noncomputable def periodicCGammaNorm (γ : ℕ) (f : ℝ → ℂ) : ℝ :=
  (Finset.range (γ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ γ)⟩
    (fun r ↦ sSup ((fun t ↦ ‖iteratedDeriv r f t‖) '' Set.Icc (0 : ℝ) (2 * Real.pi)))

lemma periodicCGammaNorm_def (γ : ℕ) (f : ℝ → ℂ) :
    periodicCGammaNorm γ f =
      (Finset.range (γ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ γ)⟩
        (fun r ↦ sSup ((fun t ↦ ‖iteratedDeriv r f t‖) '' Set.Icc (0 : ℝ) (2 * Real.pi))) := by rfl

/-- Monotonicity of `periodicCGammaNorm` in the differentiation order $\gamma$. -/
theorem periodicCGammaNorm_mono {γ₁ γ₂ : ℕ} (hγ : γ₁ ≤ γ₂) (f : ℝ → ℂ) :
    periodicCGammaNorm γ₁ f ≤ periodicCGammaNorm γ₂ f :=
  Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hγ 1))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ γ₁)⟩

/-- Upper bound criterion for `periodicCGammaNorm` from uniform bounds on $[0, 2\pi]$. -/
theorem periodicCGammaNorm_le_of_forall_le {γ : ℕ} {f : ℝ → ℂ} {C : ℝ}
    (hC : ∀ r ≤ γ, ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖iteratedDeriv r f t‖ ≤ C) :
    periodicCGammaNorm γ f ≤ C := by
  refine Finset.sup'_le _ _ fun r hr ↦ ?_
  have hr_le : r ≤ γ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  refine csSup_le ⟨‖iteratedDeriv r f 0‖, 0, ⟨le_rfl, Real.two_pi_pos.le⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩; exact hC r hr_le t ht

private lemma periodic_iteratedDeriv {f : ℝ → ℂ} {T : ℝ}
    (hper : Function.Periodic f T) : ∀ r : ℕ, Function.Periodic (iteratedDeriv r f) T
  | 0 => by simpa [iteratedDeriv_zero] using hper
  | r + 1 => fun t ↦ by
    rw [iteratedDeriv_succ]
    have hfun : (fun s : ℝ ↦ iteratedDeriv r f (s + T)) = iteratedDeriv r f :=
      funext (periodic_iteratedDeriv hper r)
    calc
      deriv (iteratedDeriv r f) (t + T) =
          deriv (fun s : ℝ ↦ iteratedDeriv r f (s + T)) t := (deriv_comp_add_const _ T t).symm
      _ = deriv (iteratedDeriv r f) t := by rw [hfun]

/-- Uniform pointwise derivative bound on $\mathbb{R}$ for $2\pi$-periodic $C^\gamma$ functions:
for every $r \le \gamma$ and $t \in \mathbb{R}$, $\|f^{(r)}(t)\| \le \|f\|_{C^\gamma}$. -/
theorem norm_iteratedDeriv_le_periodicCGammaNorm {γ r : ℕ} {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hdiff : ContDiff ℝ γ f)
    (hr : r ≤ γ) (t : ℝ) : ‖iteratedDeriv r f t‖ ≤ periodicCGammaNorm γ f := by
  have hcont : Continuous (fun s : ℝ ↦ ‖iteratedDeriv r f s‖) :=
    continuous_norm.comp (hdiff.continuous_iteratedDeriv r (by exact_mod_cast hr))
  have hbdd := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).image hcont).bddAbove
  let k : ℤ := ⌊t / (2 * Real.pi)⌋
  let t₀ : ℝ := t - k * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * Real.pi)))],
      by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))]⟩
  have ht₀_eq : iteratedDeriv r f t = iteratedDeriv r f t₀ := by
    have hz := (periodic_iteratedDeriv hper r).int_mul k t₀
    rwa [show t₀ + (k : ℝ) * (2 * Real.pi) = t from sub_add_cancel t _] at hz
  rw [ht₀_eq]
  exact (le_csSup hbdd ⟨t₀, ht₀_mem, rfl⟩).trans
    (Finset.le_sup' (fun m ↦ sSup ((fun s ↦ ‖iteratedDeriv m f s‖) '' Set.Icc 0 (2 * Real.pi)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))

/-- Nonnegativity of `periodicCGammaNorm` for $2\pi$-periodic $C^\gamma$ functions. -/
theorem periodicCGammaNorm_nonneg {γ : ℕ} {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hdiff : ContDiff ℝ γ f) :
    0 ≤ periodicCGammaNorm γ f :=
  (norm_nonneg _).trans (norm_iteratedDeriv_le_periodicCGammaNorm hper hdiff (Nat.zero_le γ) 0)

@[simp]
lemma periodicCGammaNorm_zero (γ : ℕ) : periodicCGammaNorm γ 0 = 0 :=
  le_antisymm (periodicCGammaNorm_le_of_forall_le fun _ _ _ _ ↦ by simp)
    (periodicCGammaNorm_nonneg (fun _ ↦ rfl) contDiff_const)

theorem norm_le_periodicCGammaNorm {γ : ℕ} {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hdiff : ContDiff ℝ γ f) (t : ℝ) :
    ‖f t‖ ≤ periodicCGammaNorm γ f := by
  simpa [iteratedDeriv_zero] using
    norm_iteratedDeriv_le_periodicCGammaNorm hper hdiff (Nat.zero_le γ) t

theorem norm_deriv_le_periodicCGammaNorm {γ : ℕ} {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hdiff : ContDiff ℝ γ f) (hγ : 1 ≤ γ) (t : ℝ) :
    ‖deriv f t‖ ≤ periodicCGammaNorm γ f := by
  simpa [iteratedDeriv_one] using norm_iteratedDeriv_le_periodicCGammaNorm hper hdiff hγ t

theorem norm_deriv_deriv_le_periodicCGammaNorm {γ : ℕ} {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hdiff : ContDiff ℝ γ f) (hγ : 2 ≤ γ) (t : ℝ) :
    ‖deriv (deriv f) t‖ ≤ periodicCGammaNorm γ f := by
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using
    norm_iteratedDeriv_le_periodicCGammaNorm hper hdiff hγ t

/-- Predicate characterizing real-valued time-periodic potentials $V$ on
$(\mathbb{R}/2\pi\mathbb{Z}) \times \mathbb{R}$ belonging to the smoothness class
$C^{\alpha,\beta,\gamma}$ with constant $c_v \ge 0$. -/
structure IsSmoothPotential (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    (α γ : ℕ) (β c_v : ℝ) : Prop where
  /-- Nonnegativity of the exponential spatial decay rate $\beta \ge 0$. -/
  beta_nonneg : 0 ≤ β
  /-- Nonnegativity of the Fourier-mode amplitude constant $c_v \ge 0$. -/
  cv_nonneg : 0 ≤ c_v
  /-- Continuity of $x \mapsto V(x, t)$ on $\mathbb{R}/2\pi\mathbb{Z}$ at each time $t$. -/
  continuous_space : ∀ t : ℝ, Continuous (fun x ↦ V x t)
  /-- $2\pi$-periodicity of $t \mapsto V(x, t)$ at each spatial point $x$. -/
  periodic_time : ∀ x : AddCircle (2 * Real.pi), Function.Periodic (V x) (2 * Real.pi)
  /-- $C^\gamma$-smoothness in time of every spatial Fourier coefficient $v_k$. -/
  contDiff_fourier : ∀ k : ℤ, ContDiff ℝ γ (spatialFourierCoeff V k)
  /-- Quantitative $C^\gamma$ decay bound
  $\|v_k\|_{C^\gamma} \le c_v e^{-\beta |k|} / \langle k \rangle^\alpha$. -/
  fourier_bound : ∀ k : ℤ,
    periodicCGammaNorm γ (spatialFourierCoeff V k) ≤
      c_v * Real.exp (-β * |(k : ℝ)|) / (japaneseBracket k) ^ α

/-- Predicate stating that the spatial mean $v_0(t) = \frac{1}{2\pi}\int_0^{2\pi} V(x, t)\,dx$
vanishes identically in time. -/
def HasZeroSpatialMean (V : AddCircle (2 * Real.pi) → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, spatialFourierCoeff V 0 t = 0

lemma hasZeroSpatialMean_def (V : AddCircle (2 * Real.pi) → ℝ → ℝ) :
    HasZeroSpatialMean V = ∀ t : ℝ, spatialFourierCoeff V 0 t = 0 := by rfl

@[simp, grind =] lemma hasZeroSpatialMean_iff (V : AddCircle (2 * Real.pi) → ℝ → ℝ) :
    HasZeroSpatialMean V ↔ ∀ t : ℝ, spatialFourierCoeff V 0 t = 0 := Iff.rfl

/-- Monotonicity of `IsSmoothPotential` in the temporal regularity index $\gamma$. -/
theorem IsSmoothPotential.mono_gamma {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ₁ γ₂ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ₂ β c_v) (hγ : γ₁ ≤ γ₂) : IsSmoothPotential V α γ₁ β c_v :=
  ⟨hV.beta_nonneg, hV.cv_nonneg, hV.continuous_space, hV.periodic_time,
    fun k ↦ (hV.contDiff_fourier k).of_le (by exact_mod_cast hγ),
    fun k ↦ (periodicCGammaNorm_mono hγ _).trans (hV.fourier_bound k)⟩

/-- Monotonicity of `IsSmoothPotential` in the spatial decay exponent $\alpha$. -/
theorem IsSmoothPotential.mono_alpha {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α₁ α₂ γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α₂ γ β c_v) (hα : α₁ ≤ α₂) : IsSmoothPotential V α₁ γ β c_v :=
  ⟨hV.beta_nonneg, hV.cv_nonneg, hV.continuous_space, hV.periodic_time, hV.contDiff_fourier,
    fun k ↦ (hV.fourier_bound k).trans <|
      div_le_div_of_nonneg_left (mul_nonneg hV.cv_nonneg (Real.exp_pos _).le)
        (japaneseBracket_pow_pos k α₁) (pow_le_pow_right₀ (one_le_japaneseBracket k) hα)⟩

section SmoothPotentialBounds

variable {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}

/-- Pointwise bound on the $r$-th time derivative of $v_k(t)$ for $r \le \gamma$. -/
theorem IsSmoothPotential.norm_iteratedDeriv_spatialFourierCoeff_le {r : ℕ}
    (hV : IsSmoothPotential V α γ β c_v) (hr : r ≤ γ) (k : ℤ) (t : ℝ) :
    ‖iteratedDeriv r (spatialFourierCoeff V k) t‖ ≤
      c_v * Real.exp (-β * |(k : ℝ)|) / (japaneseBracket k) ^ α :=
  (norm_iteratedDeriv_le_periodicCGammaNorm (periodic_spatialFourierCoeff hV.periodic_time k)
    (hV.contDiff_fourier k) hr t).trans (hV.fourier_bound k)

/-- Pointwise amplitude bound $\|v_k(t)\| \le c_v e^{-\beta|k|} / \langle k \rangle^\alpha$. -/
theorem norm_spatialFourierCoeff_le (hV : IsSmoothPotential V α γ β c_v) (k : ℤ) (t : ℝ) :
    ‖spatialFourierCoeff V k t‖ ≤ c_v * Real.exp (-β * |(k : ℝ)|) / (japaneseBracket k) ^ α := by
  simpa [iteratedDeriv_zero] using hV.norm_iteratedDeriv_spatialFourierCoeff_le (Nat.zero_le γ) k t

alias IsSmoothPotential.norm_spatialFourierCoeff_le := norm_spatialFourierCoeff_le

/-- Pointwise first-derivative bound
$\|\dot{v}_k(t)\| \le c_v e^{-\beta|k|} / \langle k \rangle^\alpha$ when $\gamma \ge 1$. -/
theorem norm_deriv_spatialFourierCoeff_le
    (hV : IsSmoothPotential V α γ β c_v) (hγ : 1 ≤ γ) (k : ℤ) (t : ℝ) :
    ‖deriv (spatialFourierCoeff V k) t‖ ≤
      c_v * Real.exp (-β * |(k : ℝ)|) / (japaneseBracket k) ^ α := by
  simpa [iteratedDeriv_one] using hV.norm_iteratedDeriv_spatialFourierCoeff_le hγ k t

alias IsSmoothPotential.norm_deriv_spatialFourierCoeff_le := norm_deriv_spatialFourierCoeff_le

/-- Pointwise second-derivative bound
$\|\ddot{v}_k(t)\| \le c_v e^{-\beta|k|} / \langle k \rangle^\alpha$ when $\gamma \ge 2$. -/
theorem norm_deriv_deriv_spatialFourierCoeff_le
    (hV : IsSmoothPotential V α γ β c_v) (hγ : 2 ≤ γ) (k : ℤ) (t : ℝ) :
    ‖deriv (deriv (spatialFourierCoeff V k)) t‖ ≤
      c_v * Real.exp (-β * |(k : ℝ)|) / (japaneseBracket k) ^ α := by
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using
    hV.norm_iteratedDeriv_spatialFourierCoeff_le hγ k t

alias IsSmoothPotential.norm_deriv_deriv_spatialFourierCoeff_le :=
  norm_deriv_deriv_spatialFourierCoeff_le

/-- Absolute summability of the spatial Fourier modes $\sum_{k \in \mathbb{Z}} \|v_k(t)\| < \infty$
whenever $\alpha \ge 2$. -/
theorem IsSmoothPotential.summable_norm_spatialFourierCoeff
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (t : ℝ) :
    Summable (fun k : ℤ ↦ ‖spatialFourierCoeff V k t‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_inv_japaneseBracket_pow hα).mul_left c_v)
  have hexp : Real.exp (-β * |(k : ℝ)|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg (k : ℝ)])
  refine (norm_spatialFourierCoeff_le hV k t).trans ?_
  calc
    c_v * Real.exp (-β * |(k : ℝ)|) / (japaneseBracket k) ^ α ≤
        (c_v * 1) / (japaneseBracket k) ^ α :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hV.cv_nonneg)
        (japaneseBracket_pow_pos k α).le
    _ = c_v * (1 / (japaneseBracket k) ^ α) := by ring

/-- Pointwise Fourier reconstruction $V(x, t) = \sum_{k \in \mathbb{Z}} v_k(t) e^{ikx}$ for every
potential $V \in C^{\alpha,\beta,\gamma}$ with $\alpha \ge 2$. -/
theorem hasSum_spatialFourierCoeff (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α)
    (x : AddCircle (2 * Real.pi)) (t : ℝ) :
    HasSum (fun k : ℤ ↦ spatialFourierCoeff V k t * fourier k x) (V x t : ℂ) := by
  let f : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun y ↦ (V y t : ℂ), Complex.continuous_ofReal.comp (hV.continuous_space t)⟩
  have hsum : Summable (fourierCoeff f) :=
    Summable.of_norm (hV.summable_norm_spatialFourierCoeff hα t)
  simpa [f, spatialFourierCoeff_def, smul_eq_mul] using
    has_pointwise_sum_fourier_series_of_summable hsum x

theorem tsum_spatialFourierCoeff (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α)
    (x : AddCircle (2 * Real.pi)) (t : ℝ) :
    (∑' k : ℤ, spatialFourierCoeff V k t * fourier k x) = (V x t : ℂ) :=
  (hasSum_spatialFourierCoeff hV hα x t).tsum_eq
end SmoothPotentialBounds

/-! ### 7. Non-degenerate smooth potential witness -/

/-- Canonical non-degenerate trigonometric potential $V(x, t) = \mathrm{Re}(e^{ix}) \cos t$ on
$(\mathbb{R}/2\pi\mathbb{Z}) \times \mathbb{R}$, demonstrating joint satisfiability of
`IsSmoothPotential` and `HasZeroSpatialMean` for arbitrary regularity indices $\alpha, \gamma$ and
analytic strip width $\beta \ge 0$. -/
noncomputable def exampleCosPotential (x : AddCircle (2 * Real.pi)) (t : ℝ) : ℝ :=
  (fourier 1 x).re * Real.cos t

private lemma complex_ofReal_re_eq (z : ℂ) : (z.re : ℂ) = (z + conj z) / 2 := by
  apply Complex.ext <;> simp

private lemma exampleCosPotential_ofReal (x : AddCircle (2 * Real.pi)) (t : ℝ) :
    (exampleCosPotential x t : ℂ) =
      ((Real.cos t : ℂ) / 2) • fourier 1 x + ((Real.cos t : ℂ) / 2) • fourier (-1) x := by
  simp only [exampleCosPotential, Complex.ofReal_mul, smul_eq_mul,
    complex_ofReal_re_eq (fourier 1 x), ← fourier_neg]
  ring

private lemma spatialFourierCoeff_exampleCosPotential (k : ℤ) (t : ℝ) :
    spatialFourierCoeff exampleCosPotential k t =
      if k = 1 ∨ k = -1 then (Real.cos t : ℂ) / 2 else 0 := by
  have hfun : (fun x : AddCircle (2 * Real.pi) ↦ (exampleCosPotential x t : ℂ)) =
      ((Real.cos t : ℂ) / 2) • ⇑(fourier (T := 2 * Real.pi) 1) +
        ((Real.cos t : ℂ) / 2) • ⇑(fourier (T := 2 * Real.pi) (-1)) :=
    funext fun x ↦ exampleCosPotential_ofReal x t
  have hint (m : ℤ) : Integrable (((Real.cos t : ℂ) / 2) • ⇑(fourier (T := 2 * Real.pi) m))
      AddCircle.haarAddCircle :=
    (fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      |>.smul _
  rw [spatialFourierCoeff_def, hfun, congr_fun (fourierCoeff.add (hint 1) (hint (-1))) k,
    Pi.add_apply, fourierCoeff.const_smul, fourierCoeff.const_smul, fourierCoeff_fourier,
    fourierCoeff_fourier]
  rcases eq_or_ne k 1 with rfl | hk1
  · simp [Pi.single_eq_same]
  · rcases eq_or_ne k (-1) with rfl | hkm1
    · simp [Pi.single_eq_same]
    · simp [hk1, hkm1, Pi.single_eq_of_ne]

private lemma norm_iteratedDeriv_half_cos_sin_le_one (r : ℕ) :
    (∀ t : ℝ, ‖iteratedDeriv r (fun u : ℝ ↦ (Real.cos u : ℂ) / 2) t‖ ≤ 1) ∧
      (∀ t : ℝ, ‖iteratedDeriv r (fun u : ℝ ↦ (Real.sin u : ℂ) / 2) t‖ ≤ 1) := by
  induction r with
  | zero =>
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩ <;>
      rw [iteratedDeriv_zero, norm_div, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_ofNat]
    · linarith [Real.abs_cos_le_one t]
    · linarith [Real.abs_sin_le_one t]
  | succ r ih =>
    have hd_cos : deriv (fun u : ℝ ↦ (Real.cos u : ℂ) / 2) = -(fun u : ℝ ↦ (Real.sin u : ℂ) / 2) :=
      funext fun u ↦ by
        have h : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ) / 2) (-(Real.sin u : ℂ) / 2) u := by
          simpa [div_eq_inv_mul, mul_neg] using
            ((Real.hasDerivAt_cos u).ofReal_comp.const_mul (2⁻¹ : ℂ))
        simpa [Pi.neg_apply, neg_div] using h.deriv
    have hd_sin : deriv (fun u : ℝ ↦ (Real.sin u : ℂ) / 2) = fun u : ℝ ↦ (Real.cos u : ℂ) / 2 :=
      funext fun u ↦ by
        have h : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ) / 2) ((Real.cos u : ℂ) / 2) u := by
          simpa [div_eq_inv_mul] using ((Real.hasDerivAt_sin u).ofReal_comp.const_mul (2⁻¹ : ℂ))
        exact h.deriv
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [iteratedDeriv_succ', hd_cos, iteratedDeriv_neg, norm_neg]; exact ih.2 t
    · rw [iteratedDeriv_succ', hd_sin]; exact ih.1 t

/-- The benchmark potential `exampleCosPotential` has identically vanishing spatial mean. -/
theorem hasZeroSpatialMean_exampleCosPotential : HasZeroSpatialMean exampleCosPotential := by
  intro t; rw [spatialFourierCoeff_exampleCosPotential]; simp

/-- The benchmark potential `exampleCosPotential` is nontrivial ($V(0, 0) = 1$) and belongs to
$C^{\alpha,\beta,\gamma}$ for every $\alpha, \gamma \in \mathbb{N}$ and $\beta \ge 0$. -/
theorem isSmoothPotential_exampleCosPotential (α γ : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    exampleCosPotential 0 0 = 1 ∧
      IsSmoothPotential exampleCosPotential α γ β (Real.exp β * 2 ^ α) := by
  refine ⟨by simp [exampleCosPotential], ?_⟩
  have hcos_smooth : ContDiff ℝ γ (fun t : ℝ ↦ (Real.cos t : ℂ) / 2) :=
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).div_const 2
  have hfn (k : ℤ) : spatialFourierCoeff exampleCosPotential k =
      if k = 1 ∨ k = -1 then (fun t : ℝ ↦ (Real.cos t : ℂ) / 2) else 0 := by
    ext t; rw [spatialFourierCoeff_exampleCosPotential]; split_ifs <;> rfl
  refine
    { beta_nonneg := hβ
      cv_nonneg := by positivity
      continuous_space := fun _ ↦
        (Complex.continuous_re.comp (fourier 1).continuous).mul continuous_const
      periodic_time := fun x t ↦ by simp [exampleCosPotential, Real.cos_periodic t]
      contDiff_fourier := fun k ↦ by rw [hfn k]; split_ifs; exacts [hcos_smooth, contDiff_const]
      fourier_bound := fun k ↦ ?_ }
  rw [hfn k]
  split_ifs with hk
  · have hnorm_le_one : periodicCGammaNorm γ (fun t : ℝ ↦ (Real.cos t : ℂ) / 2) ≤ 1 :=
      periodicCGammaNorm_le_of_forall_le fun r _ t _ ↦
        (norm_iteratedDeriv_half_cos_sin_le_one r).1 t
    have hk_abs : |(k : ℝ)| = 1 := by rcases hk with rfl | rfl <;> simp
    have hk_jb : japaneseBracket k = 2 := by rw [japaneseBracket_def, hk_abs]; norm_num
    have hexp : Real.exp β * Real.exp (-β) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrhs_eq_one :
        Real.exp β * 2 ^ α * Real.exp (-β * |(k : ℝ)|) / (japaneseBracket k) ^ α = 1 := by
      rw [hk_abs, hk_jb, mul_one]
      calc
        Real.exp β * 2 ^ α * Real.exp (-β) / 2 ^ α =
            (Real.exp β * Real.exp (-β)) * (2 ^ α / 2 ^ α) := by ring
        _ = 1 := by rw [hexp, div_self (pow_ne_zero α two_ne_zero), mul_one]
    exact hrhs_eq_one ▸ hnorm_le_one
  · rw [periodicCGammaNorm_zero]
    exact div_nonneg (by positivity) (japaneseBracket_pow_pos k α).le

end Papers.arxiv_2404_06999
