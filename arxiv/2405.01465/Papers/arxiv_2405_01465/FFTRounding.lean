module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadhir Ben Rached, Håkon Hoel, and Johannes Vincent Meo, "A Fast and Accurate Numerical Method for
the Left Tail of Sums of Independent Random Variables", arXiv:2405.01465 (v1),
https://arxiv.org/abs/2405.01465. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_01465.DiscreteConvolution
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Log

/-!
# FFT-Based Discrete Linear Convolution and Single-Step Rounding Error Analysis

This module formalizes the FFT-based discrete linear convolution and single-step rounding error
analysis from Section 2.3 (Equation (6), lines 292–310) and Section 3.1 (lines 564–626) of
Ben Rached, Hoel, and Meo (arXiv:2405.01465v1).

## Main declarations

- `Papers.arxiv_2405_01465.vecL1Norm`, `Papers.arxiv_2405_01465.vecLInfNorm`: Finite vector
  $\ell^1$ and $\ell^\infty$ norms on `Fin M → ℂ` (line 565).
- `Papers.arxiv_2405_01465.dftApply`, `Papers.arxiv_2405_01465.idftApply`,
  `Papers.arxiv_2405_01465.idftApply_dftApply_sq_eq_discreteConv`: Discrete Fourier Transform
  $D_M$, Inverse DFT $D_M^{-1}$, norm bounds, and exact linear convolution via zero-padded FFT
  (Equation (6), lines 294–300 and 566–568).
- `Papers.arxiv_2405_01465.radix2FFT`, `Papers.arxiv_2405_01465.radix2FFT_eq_dftApply`,
  `Papers.arxiv_2405_01465.IsFloatRadix2FFT`, `Papers.arxiv_2405_01465.IsFloatRadix2IFFT`,
  `Papers.arxiv_2405_01465.vecLInfNorm_flRadix2FFT_sub_le`,
  `Papers.arxiv_2405_01465.vecLInfNorm_flRadix2IFFT_sub_le`: Radix-2 Cooley--Tukey FFT/IFFT
  and Keich's (2005, Lemma 4) $6 k \varepsilon$ floating-point error bounds.
- `Papers.arxiv_2405_01465.IsFloatFFTConvStep`,
  `Papers.arxiv_2405_01465.singelFFTConvBound`,
  `Papers.arxiv_2405_01465.abs_flFFTConvStep_sub_discreteConv_le`: Lemma 3 (single FFT-based
  discrete linear convolution step error bound, lines 570–626, with uniform higher-order constant
  independent of $\varepsilon$).

## Source correspondence

- Equation (6) (`\eqref{eq:fftMethod}`, lines 294–300) and DFT definitions (lines 564–568):
  `vecL1Norm`, `vecLInfNorm`, `dftApply`, `idftApply`, `idftApply_dftApply_sq_eq_discreteConv`.
- Keich (2005) Lemma 4 (lines 580, 584, 614, 619): `radix2FFT`, `radix2FFT_eq_dftApply`,
  `IsFloatRadix2FFT`, `IsFloatRadix2IFFT`, `vecLInfNorm_flRadix2FFT_sub_le`,
  `vecLInfNorm_flRadix2IFFT_sub_le`.
- Lemma 3 (`\label{lem:singelFFTConvBound}`, lines 570–626): `IsFloatFFTConvStep`,
  `singelFFTConvBound`, `abs_flFFTConvStep_sub_discreteConv_le`.

## Formalization notes

- See `Papers/arxiv_2405_01465/README.md` (`## Formalization Notes`): when $N = 2^r$,
  $k = \lceil \log_2 N \rceil + 1$ gives $2^k = 2 N$ rather than $2^k > 2 N$, causing circular
  wrap-around of index $2N$ into index $0$. Requiring $2 N < 2^k$ (e.g.
  $k = \lceil \log_2(N + 1) \rceil + 1$) eliminates wrap-around for all $N \ge 1$.
-/

public section

namespace Papers.arxiv_2405_01465

open scoped BigOperators

/-! ### 1. Finite Vector Norms, DFT / IDFT Operators, and Exact Zero-Padded Convolution -/

/-- Discrete $\ell^1$ norm $\lVert v \rVert_1 = \sum_{i} \lVert v_i \rVert$ on `Fin M → ℂ`
(line 565). -/
noncomputable def vecL1Norm {M : ℕ} (v : Fin M → ℂ) : ℝ :=
  ∑ i : Fin M, ‖v i‖

/-- Definitional expansion of `vecL1Norm`. -/
theorem vecL1Norm_def {M : ℕ} (v : Fin M → ℂ) :
    vecL1Norm v = ∑ i : Fin M, ‖v i‖ := by
  unfold vecL1Norm; rfl

/-- `vecL1Norm` is always non-negative. -/
theorem vecL1Norm_nonneg {M : ℕ} (v : Fin M → ℂ) : 0 ≤ vecL1Norm v := by
  rw [vecL1Norm_def]
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Discrete $\ell^\infty$ norm $\lVert v \rVert_\infty = \max_i \lVert v_i \rVert$ on
`Fin M → ℂ` (line 565). -/
noncomputable def vecLInfNorm {M : ℕ} (v : Fin M → ℂ) : ℝ :=
  Finset.univ.fold max 0 fun i : Fin M ↦ ‖v i‖

/-- Definitional expansion of `vecLInfNorm`. -/
theorem vecLInfNorm_def {M : ℕ} (v : Fin M → ℂ) :
    vecLInfNorm v = Finset.univ.fold max 0 fun i : Fin M ↦ ‖v i‖ := by
  unfold vecLInfNorm; rfl

/-- `vecLInfNorm` is always non-negative. -/
theorem vecLInfNorm_nonneg {M : ℕ} (v : Fin M → ℂ) : 0 ≤ vecLInfNorm v := by
  rw [vecLInfNorm_def]
  induction (Finset.univ : Finset (Fin M)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.fold_cons]; exact le_max_of_le_right ih

/-- Every coordinate norm $\lVert v_i \rVert$ is bounded by `vecLInfNorm v`. -/
theorem norm_apply_le_vecLInfNorm {M : ℕ} (v : Fin M → ℂ) (i : Fin M) :
    ‖v i‖ ≤ vecLInfNorm v := by
  rw [vecLInfNorm_def]
  rw [← Finset.insert_erase (Finset.mem_univ i), Finset.fold_insert (Finset.notMem_erase i _)]
  exact le_max_left _ _

/-- Upper bound `vecLInfNorm v ≤ B` from coordinatewise bounds `∀ i, ‖v i‖ ≤ B` and `0 ≤ B`. -/
theorem vecLInfNorm_le_of_forall {M : ℕ} {v : Fin M → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ i : Fin M, ‖v i‖ ≤ B) :
    vecLInfNorm v ≤ B := by
  rw [vecLInfNorm_def]
  induction (Finset.univ : Finset (Fin M)) using Finset.cons_induction with
  | empty => simpa using hB
  | cons a s ha ih =>
    rw [Finset.fold_cons]
    exact max_le (hv a) ih

/-- $\lVert v \rVert_1 \le M \lVert v \rVert_\infty$ on `Fin M → ℂ` (line 595). -/
theorem vecL1Norm_le_mul_vecLInfNorm {M : ℕ} (v : Fin M → ℂ) :
    vecL1Norm v ≤ (M : ℝ) * vecLInfNorm v := by
  rw [vecL1Norm_def]
  calc
    ∑ i : Fin M, ‖v i‖ ≤ ∑ _i : Fin M, vecLInfNorm v :=
      Finset.sum_le_sum fun i _ ↦ norm_apply_le_vecLInfNorm v i
    _ = (M : ℝ) * vecLInfNorm v := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Triangle inequality for `vecLInfNorm`:
$\lVert u + v \rVert_\infty \le \lVert u \rVert_\infty + \lVert v \rVert_\infty$. -/
theorem vecLInfNorm_add_le {M : ℕ} (u v : Fin M → ℂ) :
    vecLInfNorm (fun i ↦ u i + v i) ≤ vecLInfNorm u + vecLInfNorm v := by
  refine vecLInfNorm_le_of_forall
    (add_nonneg (vecLInfNorm_nonneg u) (vecLInfNorm_nonneg v)) fun i ↦ ?_
  calc
    ‖u i + v i‖ ≤ ‖u i‖ + ‖v i‖ := norm_add_le _ _
    _ ≤ vecLInfNorm u + vecLInfNorm v :=
          add_le_add (norm_apply_le_vecLInfNorm u i) (norm_apply_le_vecLInfNorm v i)

/-- Discrete Fourier Transform $(D_M v)_k = \sum_{j=0}^{M-1} e^{2\pi i k j / M} v_j$
(line 567). -/
noncomputable def dftApply (M : ℕ) (v : Fin M → ℂ) (k : Fin M) : ℂ :=
  ∑ j : Fin M, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ)) * v j

/-- Definitional expansion of `dftApply`. -/
theorem dftApply_def (M : ℕ) (v : Fin M → ℂ) (k : Fin M) :
    dftApply M v k =
      ∑ j : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ)) * v j := by
  unfold dftApply; rfl

/-- Inverse Discrete Fourier Transform
$(D_M^{-1} w)_k = \frac{1}{M} \sum_{j=0}^{M-1} e^{-2\pi i k j / M} w_j$ (line 567). -/
noncomputable def idftApply (M : ℕ) (w : Fin M → ℂ) (k : Fin M) : ℂ :=
  (M : ℂ)⁻¹ *
    ∑ j : Fin M, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ)) * w j

/-- Definitional expansion of `idftApply`. -/
theorem idftApply_def (M : ℕ) (w : Fin M → ℂ) (k : Fin M) :
    idftApply M w k = (M : ℂ)⁻¹ *
      ∑ j : Fin M,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ)) * w j := by
  unfold idftApply; rfl

/-- Unit modulus of the DFT phase factor $e^{2\pi i k j / M}$. -/
private lemma norm_dft_phase (M : ℕ) (k j : Fin M) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ))‖ = 1 := by
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ) =
      ((2 * Real.pi * (k : ℝ) * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Unit modulus of the IDFT phase factor $e^{-2\pi i k j / M}$. -/
private lemma norm_idft_phase (M : ℕ) (k j : Fin M) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ))‖ = 1 := by
  have harg : -2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ) =
      ((-2 * Real.pi * (k : ℝ) * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Forward DFT $\ell^\infty$ operator bound: $\lVert D_M v \rVert_\infty \le \lVert v \rVert_1$
(line 584). -/
theorem vecLInfNorm_dftApply_le (M : ℕ) (v : Fin M → ℂ) :
    vecLInfNorm (dftApply M v) ≤ vecL1Norm v := by
  refine vecLInfNorm_le_of_forall (vecL1Norm_nonneg v) fun k ↦ ?_
  rw [dftApply_def, vecL1Norm_def]
  calc
    ‖∑ j : Fin M, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ)) * v j‖
        ≤ ∑ j : Fin M,
            ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ)) * v j‖ :=
          norm_sum_le _ _
    _ = ∑ j : Fin M, ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_dft_phase, one_mul]

/-- Inverse DFT $\ell^\infty$ operator bound:
$\lVert D_M^{-1} w \rVert_\infty \le \lVert w \rVert_1 / M$ (line 619). -/
theorem vecLInfNorm_idftApply_le (M : ℕ) (w : Fin M → ℂ) :
    vecLInfNorm (idftApply M w) ≤ vecL1Norm w / (M : ℝ) := by
  refine vecLInfNorm_le_of_forall (div_nonneg (vecL1Norm_nonneg w) (Nat.cast_nonneg M)) fun k ↦ ?_
  rw [idftApply_def, vecL1Norm_def, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg M))
  calc
    ‖∑ j : Fin M, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ)) * w j‖
        ≤ ∑ j : Fin M,
            ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ)) * w j‖ :=
          norm_sum_le _ _
    _ = ∑ j : Fin M, ‖w j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_idft_phase, one_mul]

/-- Linearity of `dftApply M`. -/
theorem dftApply_sub (M : ℕ) (u v : Fin M → ℂ) :
    dftApply M (fun j ↦ u j - v j) = fun k ↦ dftApply M u k - dftApply M v k := by
  ext k
  simp only [dftApply_def, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `idftApply M`. -/
theorem idftApply_sub (M : ℕ) (u v : Fin M → ℂ) :
    idftApply M (fun j ↦ u j - v j) = fun k ↦ idftApply M u k - idftApply M v k := by
  ext k
  simp only [idftApply_def, ← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ mul_sub _ _ _

/-- Root-of-unity orthogonality sum on `Fin M` for `M ≠ 0`. -/
private lemma sum_exp_fin_eq_ite {M : ℕ} [NeZero M] (d : ℤ) :
    ∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (m : ℂ) / (M : ℂ)) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    have h1 (m : Fin M) :
        Complex.exp (2 * Real.pi * Complex.I * ((M : ℂ) * (q : ℂ)) * (m : ℂ) / (M : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * ((M : ℂ) * (q : ℂ)) * (m : ℂ) / (M : ℂ) =
        ((q * (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hMne]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [h1]
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ))
    have hz_pow (m : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (m : ℂ) / (M : ℂ)) = z ^ m := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdm : (d : ℂ) / (M : ℂ) = (q : ℂ) := mul_left_cancel₀ h2piI <| by linear_combination hq
      exact hd ⟨q, by exact_mod_cast (show (d : ℂ) = (M : ℂ) * (q : ℂ) by rw [← hdm]; field_simp)⟩
    have hzM : z ^ M = 1 := by
      rw [← hz_pow M, show 2 * Real.pi * Complex.I * (d : ℂ) * (M : ℂ) / (M : ℂ) =
        (d : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hMne]]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [show ∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (m : ℂ) / (M : ℂ)) =
        ∑ m ∈ Finset.range M, z ^ m by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun m _ ↦ hz_pow m.1,
      geom_sum_eq hz_ne_one, hzM, sub_self, zero_div]

/-- Zero-padded complex vector of length $M$ representing $(q(0), \ldots, q(N), 0, \ldots, 0)$
(Equation (6), line 296). -/
noncomputable def zeroPadComplex (q : ℕ → ℝ) (N M : ℕ) : Fin M → ℂ :=
  fun i ↦ if i.1 ≤ N then (q i.1 : ℂ) else 0

/-- Definitional expansion of `zeroPadComplex`. -/
theorem zeroPadComplex_def (q : ℕ → ℝ) (N M : ℕ) (i : Fin M) :
    zeroPadComplex q N M i = if i.1 ≤ N then (q i.1 : ℂ) else 0 := by
  unfold zeroPadComplex; rfl

/-- When $N < M$, the $\ell^1$ norm of `zeroPadComplex q N M` equals $\sum_{i=0}^N |q(i)|$. -/
theorem vecL1Norm_zeroPadComplex_abs {q : ℕ → ℝ} {N M : ℕ} (hNM : N < M) :
    vecL1Norm (zeroPadComplex q N M) = ∑ i ∈ Finset.range (N + 1), |q i| := by
  rw [vecL1Norm_def]
  have hsum_eq : (∑ i : Fin M, ‖zeroPadComplex q N M i‖) =
      ∑ i : Fin M, if i.1 ≤ N then |q i.1| else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zeroPadComplex_def]
    split_ifs with hi
    · rw [Complex.norm_real, Real.norm_eq_abs]
    · simp
  rw [hsum_eq, Fin.sum_univ_eq_sum_range (fun i ↦ if i ≤ N then |q i| else 0)]
  have hsplit : Finset.range M = Finset.range (N + 1) ∪ Finset.Ico (N + 1) M := by
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega)]
  have hzero : ∑ i ∈ Finset.Ico (N + 1) M, (if i ≤ N then |q i| else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hgt : ¬ i ≤ N := by simp only [Finset.mem_Ico] at hi; omega
      simp [hgt]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp [hle]

/-- When $N < M$ and $q(i) \ge 0$ for $i \le N$, the $\ell^1$ norm of `zeroPadComplex q N M`
equals $\sum_{i=0}^N q(i)$. -/
theorem vecL1Norm_zeroPadComplex {q : ℕ → ℝ} {N M : ℕ} (hNM : N < M)
    (hq : ∀ i ≤ N, 0 ≤ q i) :
    vecL1Norm (zeroPadComplex q N M) = ∑ i ∈ Finset.range (N + 1), q i := by
  rw [vecL1Norm_zeroPadComplex_abs hNM]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact abs_of_nonneg (hq i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- Exact zero-padded FFT linear convolution identity (Equation (6), lines 294–300): for
$2 N < M$ and $j \le N$, $h \cdot \mathrm{Re}\big((D_M^{-1} ((D_M \tilde{q})^2))_j\big) =
(q \circledast q)(x_j)$. -/
theorem idftApply_dftApply_sq_eq_discreteConv (h : ℝ) (q : ℕ → ℝ) {N M j : ℕ}
    (h2NM : 2 * N < M) (hj : j ≤ N) :
    h * (idftApply M (fun m ↦ (dftApply M (zeroPadComplex q N M) m) ^ 2)
      ⟨j, by omega⟩).re = discreteConv h q q j := by
  have : NeZero M := ⟨by omega⟩
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let v := zeroPadComplex q N M
  have hidft :
      idftApply M (fun m ↦ (dftApply M v m) ^ 2) ⟨j, by omega⟩ =
        ∑ r : Fin M, ∑ s : Fin M,
          ((M : ℂ)⁻¹ *
            ∑ m : Fin M,
              Complex.exp (2 * Real.pi * Complex.I *
                (((r : ℤ) + (s : ℤ) - (j : ℤ) : ℤ) : ℂ) * (m : ℂ) / (M : ℂ))) *
            (v r * v s) := by
    rw [idftApply_def]
    have hterm :
        (∑ m : Fin M,
          Complex.exp (-2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) * (m : ℂ) / (M : ℂ)) *
            (dftApply M v m) ^ 2) =
        ∑ m : Fin M, ∑ r : Fin M, ∑ s : Fin M,
          Complex.exp (2 * Real.pi * Complex.I *
            (((r : ℤ) + (s : ℤ) - (j : ℤ) : ℤ) : ℂ) * (m : ℂ) / (M : ℂ)) * (v r * v s) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dftApply_def, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hexp :
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (M : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (M : ℂ)) * v r *
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (M : ℂ)) * v s)) =
            Complex.exp (2 * Real.pi * Complex.I *
              (((r : ℤ) + (s : ℤ) - (j : ℤ) : ℤ) : ℂ) * (m : ℂ) / (M : ℂ)) *
              (v r * v s) := by
        have h1 :
            Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (M : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (M : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (M : ℂ))) =
              Complex.exp (2 * Real.pi * Complex.I *
                (((r : ℤ) + (s : ℤ) - (j : ℤ) : ℤ) : ℂ) * (m : ℂ) / (M : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        calc
          _ = (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (M : ℂ)) *
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (M : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (M : ℂ)))) *
                (v r * v s) := by ring
          _ = _ := by rw [h1]
      exact hexp
    have hswap3 :
        (∑ m : Fin M, ∑ r : Fin M, ∑ s : Fin M,
          Complex.exp (2 * Real.pi * Complex.I *
            (((r : ℤ) + (s : ℤ) - (j : ℤ) : ℤ) : ℂ) * (m : ℂ) / (M : ℂ)) *
            (v r * v s)) =
        ∑ r : Fin M, ∑ s : Fin M, ∑ m : Fin M,
          Complex.exp (2 * Real.pi * Complex.I *
            (((r : ℤ) + (s : ℤ) - (j : ℤ) : ℤ) : ℂ) * (m : ℂ) / (M : ℂ)) *
            (v r * v s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    rw [hterm, hswap3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_mul, mul_assoc]
    ring
  have hsum_rs :
      (∑ r : Fin M, ∑ s : Fin M,
        ((M : ℂ)⁻¹ *
          ∑ m : Fin M,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r : ℤ) + (s : ℤ) - (j : ℤ) : ℤ) : ℂ) * (m : ℂ) / (M : ℂ))) *
          (v r * v s)) =
        ((∑ r ∈ Finset.range (j + 1), q r * q (j - r) : ℝ) : ℂ) := by
    simp_rw [sum_exp_fin_eq_ite]
    have hdiag : ∀ r s : Fin M,
        ((M : ℂ)⁻¹ * (if (M : ℤ) ∣ ((r : ℤ) + (s : ℤ) - (j : ℤ)) then (M : ℂ) else 0)) *
          (v r * v s) =
          if r.1 ≤ j ∧ s.1 = j - r.1 then ((q r.1 * q (j - r.1) : ℝ) : ℂ) else 0 := by
      intro r s
      by_cases hrN : r.1 ≤ N
      · by_cases hsN : s.1 ≤ N
        · have hdvd_iff : (M : ℤ) ∣ ((r : ℤ) + (s : ℤ) - (j : ℤ)) ↔
              r.1 ≤ j ∧ s.1 = j - r.1 := by
            constructor
            · rintro ⟨c, hc⟩
              have hc0 : c = 0 := by nlinarith
              rw [hc0, mul_zero] at hc
              omega
            · rintro ⟨hrj, hsr⟩
              refine ⟨0, ?_⟩
              omega
          by_cases hcond : r.1 ≤ j ∧ s.1 = j - r.1
          · have hjrN : j - r.1 ≤ N := by omega
            simp [v, zeroPadComplex_def, hcond, hrN, hjrN, inv_mul_cancel₀ hMne]
          · have hndvd : ¬ (M : ℤ) ∣ ((r : ℤ) + (s : ℤ) - (j : ℤ)) := fun h ↦ hcond (hdvd_iff.mp h)
            simp [hndvd, hcond]
        · have hvs : v s = 0 := by simp [v, zeroPadComplex_def, hsN]
          have hcond : ¬ (r.1 ≤ j ∧ s.1 = j - r.1) := by omega
          simp [hvs, hcond]
      · have hvr : v r = 0 := by simp [v, zeroPadComplex_def, hrN]
        have hcond : ¬ (r.1 ≤ j ∧ s.1 = j - r.1) := by omega
        simp [hvr, hcond]
    simp_rw [hdiag]
    have hinner : ∀ r : Fin M,
        (∑ s : Fin M,
          if r.1 ≤ j ∧ s.1 = j - r.1 then ((q r.1 * q (j - r.1) : ℝ) : ℂ) else 0) =
          if r.1 ≤ j then ((q r.1 * q (j - r.1) : ℝ) : ℂ) else 0 := by
      intro r
      by_cases hrj : r.1 ≤ j
      · have hs_lt : j - r.1 < M := by omega
        let s₀ : Fin M := ⟨j - r.1, hs_lt⟩
        rw [Finset.sum_eq_single s₀]
        · simp [s₀, hrj]
        · intro s _ hsne
          have hsval : s.1 ≠ j - r.1 := fun h ↦ hsne (Fin.ext h)
          simp [hrj, hsval]
        · intro hmem; exact absurd (Finset.mem_univ s₀) hmem
      · rw [ite_eq_right (fun h ↦ absurd h hrj)]
        exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right (fun hcond ↦ absurd hcond.1 hrj)
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r ≤ j then ((q r * q (j - r) : ℝ) : ℂ) else 0)]
    have hsplit : Finset.range M = Finset.range (j + 1) ∪ Finset.Ico (j + 1) M := by
      ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega)]
    have hzero : ∑ r ∈ Finset.Ico (j + 1) M,
        (if r ≤ j then ((q r * q (j - r) : ℝ) : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hgt : ¬ r ≤ j := by simp only [Finset.mem_Ico] at hr; omega
        simp [hgt]
    rw [hzero, add_zero, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp [hrj]
  rw [show idftApply M (fun m ↦ (dftApply M (zeroPadComplex q N M) m) ^ 2) ⟨j, by omega⟩ =
      idftApply M (fun m ↦ (dftApply M v m) ^ 2) ⟨j, by omega⟩ from rfl,
    hidft, hsum_rs, Complex.ofReal_re, discreteConv_apply]

/-! ### 2. Radix-2 Cooley--Tukey FFT/IFFT and Keich's Lemma 4 Rounding Bound -/

/-- Principal $2^m$-th root of unity twiddle factor $\omega_{2^m}^j = e^{2\pi i j / 2^m}$. -/
noncomputable def fftTwiddle (m j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((2 ^ m : ℕ) : ℂ))

/-- Definitional expansion of `fftTwiddle`. -/
theorem fftTwiddle_def (m j : ℕ) :
    fftTwiddle m j = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((2 ^ m : ℕ) : ℂ)) := by
  unfold fftTwiddle; rfl

/-- Every radix-2 twiddle factor lies on the unit circle: $\lVert \omega_{2^m}^j \rVert = 1$. -/
theorem norm_fftTwiddle (m j : ℕ) : ‖fftTwiddle m j‖ = 1 := by
  rw [fftTwiddle_def]
  have harg : 2 * Real.pi * Complex.I * (j : ℂ) / ((2 ^ m : ℕ) : ℂ) =
      ((2 * Real.pi * (j : ℝ) / ((2 ^ m : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Recursive decimation-in-time radix-2 Cooley--Tukey Fast Fourier Transform on length $2^k$. -/
noncomputable def radix2FFT : ∀ k : ℕ, (Fin (2 ^ k) → ℂ) → (Fin (2 ^ k) → ℂ)
  | 0, x => fun _ ↦ x 0
  | k + 1, x => fun idx ↦
      let xEven : Fin (2 ^ k) → ℂ := fun r ↦ x ⟨2 * r.1, by omega⟩
      let xOdd : Fin (2 ^ k) → ℂ := fun r ↦ x ⟨2 * r.1 + 1, by omega⟩
      let E := radix2FFT k xEven
      let O := radix2FFT k xOdd
      if h : idx.1 < 2 ^ k then
        E ⟨idx.1, h⟩ + fftTwiddle (k + 1) idx.1 * O ⟨idx.1, h⟩
      else
        E ⟨idx.1 - 2 ^ k, by omega⟩ -
          fftTwiddle (k + 1) (idx.1 - 2 ^ k) * O ⟨idx.1 - 2 ^ k, by omega⟩

/-- Even-odd summation splitting on `Finset.range (2 * M)`. -/
private lemma sum_range_twice {α : Type*} [AddCommMonoid α] (f : ℕ → α) (M : ℕ) :
    ∑ r ∈ Finset.range (2 * M), f r =
      ∑ r ∈ Finset.range M, (f (2 * r) + f (2 * r + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- Even-odd summation splitting on `Fin (2 ^ (k + 1))`. -/
private lemma sum_fin_two_pow {α : Type*} [AddCommMonoid α] (k : ℕ) (g : Fin (2 ^ (k + 1)) → α) :
    ∑ i : Fin (2 ^ (k + 1)), g i =
      ∑ r : Fin (2 ^ k), (g ⟨2 * r.1, by omega⟩ + g ⟨2 * r.1 + 1, by omega⟩) := by
  rw [Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
  have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  calc
    ∑ r ∈ Finset.range (2 ^ (k + 1)), (if h : r < 2 ^ (k + 1) then g ⟨r, h⟩ else 0)
        = ∑ r ∈ Finset.range (2 * 2 ^ k), (if h : r < 2 ^ (k + 1) then g ⟨r, h⟩ else 0) := by
            congr 1; rw [h2k1]
    _ = ∑ r ∈ Finset.range (2 ^ k),
          ((if h : 2 * r < 2 ^ (k + 1) then g ⟨2 * r, h⟩ else 0) +
           (if h : 2 * r + 1 < 2 ^ (k + 1) then g ⟨2 * r + 1, h⟩ else 0)) :=
          sum_range_twice _ _
    _ = ∑ r ∈ Finset.range (2 ^ k),
          if h : r < 2 ^ k then g ⟨2 * r, by omega⟩ + g ⟨2 * r + 1, by omega⟩ else 0 := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr_lt : r < 2 ^ k := Finset.mem_range.mp hr
          have h2r : 2 * r < 2 ^ (k + 1) := by omega
          have h2r1 : 2 * r + 1 < 2 ^ (k + 1) := by omega
          simp [hr_lt, h2r, h2r1]

/-- The radix-2 Cooley--Tukey FFT computes the exact Discrete Fourier Transform $D_{2^k}$. -/
theorem radix2FFT_eq_dftApply :
    ∀ (k : ℕ) (x : Fin (2 ^ k) → ℂ), radix2FFT k x = dftApply (2 ^ k) x
  | 0, x => by
    ext idx
    fin_cases idx
    simp [radix2FFT, dftApply_def]
  | k + 1, x => by
    ext idx
    rw [radix2FFT]
    dsimp only
    rw [dftApply_def, sum_fin_two_pow, Finset.sum_add_distrib]
    have h2k_ne : ((2 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hpow_cast : ((2 ^ (k + 1) : ℕ) : ℂ) = 2 * ((2 ^ k : ℕ) : ℂ) := by
      rw [pow_succ']; push_cast; ring
    let xEven : Fin (2 ^ k) → ℂ := fun r ↦ x ⟨2 * r.1, by omega⟩
    let xOdd : Fin (2 ^ k) → ℂ := fun r ↦ x ⟨2 * r.1 + 1, by omega⟩
    have ihE : radix2FFT k xEven = dftApply (2 ^ k) xEven := radix2FFT_eq_dftApply k xEven
    have ihO : radix2FFT k xOdd = dftApply (2 ^ k) xOdd := radix2FFT_eq_dftApply k xOdd
    rw [ihE, ihO]
    split_ifs with hlt
    · simp only [dftApply_def, fftTwiddle_def, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1; congr 1
        rw [hpow_cast]; push_cast; field_simp [h2k_ne]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← mul_assoc, ← Complex.exp_add]
        congr 1; congr 1
        rw [hpow_cast]; push_cast; field_simp [h2k_ne]; ring
    · set j : ℕ := idx.1 - 2 ^ k
      have hj_lt : j < 2 ^ k := by omega
      have hidx_eq : idx.1 = j + 2 ^ k := by omega
      simp only [dftApply_def, fftTwiddle_def, Finset.mul_sum, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hexp1 :
            Complex.exp (2 * Real.pi * Complex.I * (idx : ℂ) * ((2 * r.1 : ℕ) : ℂ) /
              ((2 ^ (k + 1) : ℕ) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / ((2 ^ k : ℕ) : ℂ)) *
              Complex.exp ((r : ℤ) * (2 * Real.pi * Complex.I)) := by
          rw [← Complex.exp_add]
          congr 1
          rw [hidx_eq, hpow_cast]; push_cast; field_simp [h2k_ne]
        rw [hexp1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hexp2 :
            Complex.exp (2 * Real.pi * Complex.I * (idx : ℂ) * ((2 * r.1 + 1 : ℕ) : ℂ) /
              ((2 ^ (k + 1) : ℕ) : ℂ)) =
            -(Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((2 ^ (k + 1) : ℕ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / ((2 ^ k : ℕ) : ℂ))) := by
          have hpi : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
          have h2pi : Complex.exp ((r : ℤ) * (2 * Real.pi * Complex.I)) = 1 :=
            Complex.exp_int_mul_two_pi_mul_I r
          have hdecomp :
              2 * Real.pi * Complex.I * (idx : ℂ) * ((2 * r.1 + 1 : ℕ) : ℂ) /
                ((2 ^ (k + 1) : ℕ) : ℂ) =
              ((2 * Real.pi * Complex.I * (j : ℂ) / ((2 ^ (k + 1) : ℕ) : ℂ) +
                2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / ((2 ^ k : ℕ) : ℂ)) +
              Real.pi * Complex.I) + (r : ℤ) * (2 * Real.pi * Complex.I) := by
            rw [hidx_eq, hpow_cast]; push_cast; field_simp [h2k_ne]; ring
          rw [hdecomp, Complex.exp_add, Complex.exp_add, Complex.exp_add, hpi, h2pi]
          ring
        rw [hexp2]
        dsimp [xOdd, j]
        ring

/-- Floating-point rounding model for a single radix-2 Cooley--Tukey butterfly
$(E \pm \omega O)$ with unit twiddle $\lVert \omega \rVert = 1$ (Keich 2005, Lemma 4). -/
@[expose] def IsFloatButterfly (ε : ℝ) (E_hat O_hat ω y_top y_bot : ℂ) : Prop :=
  ∃ ω_hat p_hat : ℂ,
    ‖ω_hat - ω‖ ≤ ε / 4 ∧
    ‖p_hat - ω_hat * O_hat‖ ≤ 2 * ε * ‖ω_hat‖ * ‖O_hat‖ ∧
    ‖y_top - (E_hat + p_hat)‖ ≤ ε * ‖E_hat + p_hat‖ ∧
    ‖y_bot - (E_hat - p_hat)‖ ≤ ε * ‖E_hat - p_hat‖

/-- Recursive floating-point evaluation of the radix-2 Cooley--Tukey FFT on length $2^k$. -/
@[expose] def IsFloatRadix2FFT (ε : ℝ) : ∀ k : ℕ, (Fin (2 ^ k) → ℂ) → (Fin (2 ^ k) → ℂ) → Prop
  | 0, x, y_hat => ∀ idx : Fin (2 ^ 0), y_hat idx = x 0
  | k + 1, x, y_hat =>
      let xEven : Fin (2 ^ k) → ℂ := fun r ↦ x ⟨2 * r.1, by omega⟩
      let xOdd : Fin (2 ^ k) → ℂ := fun r ↦ x ⟨2 * r.1 + 1, by omega⟩
      ∃ E_hat O_hat : Fin (2 ^ k) → ℂ,
        IsFloatRadix2FFT ε k xEven E_hat ∧
        IsFloatRadix2FFT ε k xOdd O_hat ∧
        ∀ j : Fin (2 ^ k),
          IsFloatButterfly ε (E_hat j) (O_hat j) (fftTwiddle (k + 1) j.1)
            (y_hat ⟨j.1, by omega⟩) (y_hat ⟨j.1 + 2 ^ k, by omega⟩)

/-- Floating-point evaluation of the inverse radix-2 FFT $D_{2^k}^{-1}$ via conjugation,
forward radix-2 FFT, and exact binary exponent scaling by $2^{-k}$. -/
@[expose] def IsFloatRadix2IFFT (ε : ℝ) (k : ℕ) (y inv_hat : Fin (2 ^ k) → ℂ) : Prop :=
  ∃ z_hat : Fin (2 ^ k) → ℂ,
    IsFloatRadix2FFT ε k (fun r ↦ star (y r)) z_hat ∧
    ∀ j : Fin (2 ^ k), inv_hat j = (((2 ^ k : ℕ) : ℂ)⁻¹) * star (z_hat j)

/-- Exact arithmetic satisfies `IsFloatButterfly` for any machine epsilon $\varepsilon \ge 0$. -/
theorem isFloatButterfly_exact {ε : ℝ} (hε : 0 ≤ ε) (E O ω : ℂ) :
    IsFloatButterfly ε E O ω (E + ω * O) (E - ω * O) := by
  refine ⟨ω, ω * O, ?_, ?_, ?_, ?_⟩ <;> simp only [sub_self, norm_zero] <;> positivity

/-- Exact `radix2FFT` satisfies `IsFloatRadix2FFT` for any $\varepsilon \ge 0$. -/
theorem isFloatRadix2FFT_exact {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (k : ℕ) (x : Fin (2 ^ k) → ℂ), IsFloatRadix2FFT ε k x (radix2FFT k x)
  | 0, x => fun _ ↦ rfl
  | k + 1, x => by
      let xEven : Fin (2 ^ k) → ℂ := fun r ↦ x ⟨2 * r.1, by omega⟩
      let xOdd : Fin (2 ^ k) → ℂ := fun r ↦ x ⟨2 * r.1 + 1, by omega⟩
      refine ⟨radix2FFT k xEven, radix2FFT k xOdd,
        isFloatRadix2FFT_exact hε k xEven, isFloatRadix2FFT_exact hε k xOdd, fun j ↦ ?_⟩
      have htop : radix2FFT (k + 1) x ⟨j.1, by omega⟩ =
          radix2FFT k xEven j + fftTwiddle (k + 1) j.1 * radix2FFT k xOdd j := by
        rw [radix2FFT]
        dsimp only
        split_ifs with hlt
        · rfl
        · exact absurd j.2 hlt
      have hbot : radix2FFT (k + 1) x ⟨j.1 + 2 ^ k, by omega⟩ =
          radix2FFT k xEven j - fftTwiddle (k + 1) j.1 * radix2FFT k xOdd j := by
        rw [radix2FFT]
        dsimp only
        split_ifs with hlt
        · omega
        · simp only [Nat.add_sub_cancel]
          rfl
      rw [htop, hbot]
      exact isFloatButterfly_exact hε _ _ _

/-- Inverse DFT expressed via conjugation and forward DFT. -/
private lemma idftApply_eq_inv_mul_star_dftApply (k : ℕ) (y : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ k)) :
    idftApply (2 ^ k) y j =
      (((2 ^ k : ℕ) : ℂ)⁻¹) * star (dftApply (2 ^ k) (fun r ↦ star (y r)) j) := by
  rw [idftApply_def, dftApply_def, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [star_mul, star_star, Complex.star_def, ← Complex.exp_conj, mul_comm]
  congr 2
  simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, neg_mul]

/-- Exact `idftApply (2 ^ k)` satisfies `IsFloatRadix2IFFT` for any $\varepsilon \ge 0$. -/
theorem isFloatRadix2IFFT_exact {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) (y : Fin (2 ^ k) → ℂ) :
    IsFloatRadix2IFFT ε k y (idftApply (2 ^ k) y) := by
  refine ⟨radix2FFT k (fun r ↦ star (y r)), isFloatRadix2FFT_exact hε k _, fun j ↦ ?_⟩
  rw [radix2FFT_eq_dftApply]
  exact idftApply_eq_inv_mul_star_dftApply k y j

/-- Keich's (2005, Lemma 4) forward radix-2 FFT rounding bound (line 580):
when $13 k \varepsilon \le 1$, $\lVert \mathrm{fl}[D_{2^k}] x - D_{2^k} x \rVert_\infty \le
6 k \varepsilon \lVert x \rVert_1$. -/
theorem vecLInfNorm_flRadix2FFT_sub_le {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ {k : ℕ} {x y_hat : Fin (2 ^ k) → ℂ},
      13 * (k : ℝ) * ε ≤ 1 →
      IsFloatRadix2FFT ε k x y_hat →
      vecLInfNorm (fun idx ↦ y_hat idx - dftApply (2 ^ k) x idx) ≤
        6 * (k : ℝ) * ε * vecL1Norm x
  | 0, x, y_hat, _, hfft => by
    rw [← radix2FFT_eq_dftApply]
    refine vecLInfNorm_le_of_forall (by simp) fun idx ↦ ?_
    rw [hfft idx, radix2FFT, sub_self, norm_zero]
    simp
  | k + 1, x, y_hat, hkε, hfft => by
    rw [← radix2FFT_eq_dftApply]
    rcases hfft with ⟨E_hat, O_hat, hfftE, hfftO, hbfly⟩
    let xEven : Fin (2 ^ k) → ℂ := fun r ↦ x ⟨2 * r.1, by omega⟩
    let xOdd : Fin (2 ^ k) → ℂ := fun r ↦ x ⟨2 * r.1 + 1, by omega⟩
    have hkε_prev : 13 * (k : ℝ) * ε ≤ 1 := by
      have : 13 * (k : ℝ) * ε ≤ 13 * ((k + 1 : ℕ) : ℝ) * ε := by push_cast; nlinarith
      linarith
    have ihE := vecLInfNorm_flRadix2FFT_sub_le hε hkε_prev hfftE
    have ihO := vecLInfNorm_flRadix2FFT_sub_le hε hkε_prev hfftO
    have hL1_split : vecL1Norm xEven + vecL1Norm xOdd = vecL1Norm x := by
      rw [vecL1Norm_def, vecL1Norm_def, vecL1Norm_def, sum_fin_two_pow, Finset.sum_add_distrib]
    have hE_bound : ∀ j : Fin (2 ^ k), ‖E_hat j‖ ≤ (1 + 6 * (k : ℝ) * ε) * vecL1Norm xEven := by
      intro j
      have hd : ‖E_hat j - dftApply (2 ^ k) xEven j‖ ≤ 6 * (k : ℝ) * ε * vecL1Norm xEven :=
        (norm_apply_le_vecLInfNorm _ j).trans ihE
      have hex : ‖dftApply (2 ^ k) xEven j‖ ≤ vecL1Norm xEven :=
        (norm_apply_le_vecLInfNorm _ j).trans (vecLInfNorm_dftApply_le _ _)
      have htri : ‖E_hat j‖ - ‖dftApply (2 ^ k) xEven j‖ ≤
          ‖E_hat j - dftApply (2 ^ k) xEven j‖ := norm_sub_norm_le _ _
      linarith
    have hO_bound : ∀ j : Fin (2 ^ k), ‖O_hat j‖ ≤ (1 + 6 * (k : ℝ) * ε) * vecL1Norm xOdd := by
      intro j
      have hd : ‖O_hat j - dftApply (2 ^ k) xOdd j‖ ≤ 6 * (k : ℝ) * ε * vecL1Norm xOdd :=
        (norm_apply_le_vecLInfNorm _ j).trans ihO
      have hex : ‖dftApply (2 ^ k) xOdd j‖ ≤ vecL1Norm xOdd :=
        (norm_apply_le_vecLInfNorm _ j).trans (vecLInfNorm_dftApply_le _ _)
      have htri : ‖O_hat j‖ - ‖dftApply (2 ^ k) xOdd j‖ ≤
          ‖O_hat j - dftApply (2 ^ k) xOdd j‖ := norm_sub_norm_le _ _
      linarith
    have hε_le : ε ≤ 1 / 13 := by
      have h1 : 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have h6kε_le : 6 * (k : ℝ) * ε ≤ 6 / 13 := by linarith
    refine vecLInfNorm_le_of_forall
      (mul_nonneg (by positivity) (vecL1Norm_nonneg x)) fun idx ↦ ?_
    have hbfly_bound : ∀ (j : Fin (2 ^ k)) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (y_res : ℂ)
        (ω_hat p_hat : ℂ),
          ‖ω_hat - fftTwiddle (k + 1) j.1‖ ≤ ε / 4 →
          ‖p_hat - ω_hat * O_hat j‖ ≤ 2 * ε * ‖ω_hat‖ * ‖O_hat j‖ →
          ‖y_res - (E_hat j + (sgn : ℂ) * p_hat)‖ ≤ ε * ‖E_hat j + (sgn : ℂ) * p_hat‖ →
          ‖y_res - (dftApply (2 ^ k) xEven j +
            (sgn : ℂ) * (fftTwiddle (k + 1) j.1 * dftApply (2 ^ k) xOdd j))‖ ≤
            6 * ((k + 1 : ℕ) : ℝ) * ε * vecL1Norm x := by
      intro j sgn hsgn y_res ω_hat p_hat hω_err hp_err hy_err
      have hω1 : ‖fftTwiddle (k + 1) j.1‖ = 1 := norm_fftTwiddle (k + 1) j.1
      have hω_hat_le : ‖ω_hat‖ ≤ 1 + ε / 4 := by
        have htri : ‖ω_hat‖ - ‖fftTwiddle (k + 1) j.1‖ ≤ ‖ω_hat - fftTwiddle (k + 1) j.1‖ :=
          norm_sub_norm_le _ _
        linarith
      have hp_ω_err : ‖p_hat - fftTwiddle (k + 1) j.1 * O_hat j‖ ≤
          (2 * ε * (1 + ε / 4) + ε / 4) * ‖O_hat j‖ := by
        have hsplit : p_hat - fftTwiddle (k + 1) j.1 * O_hat j =
            (p_hat - ω_hat * O_hat j) + (ω_hat - fftTwiddle (k + 1) j.1) * O_hat j := by ring
        rw [hsplit]
        calc
          ‖(p_hat - ω_hat * O_hat j) + (ω_hat - fftTwiddle (k + 1) j.1) * O_hat j‖
              ≤ ‖p_hat - ω_hat * O_hat j‖ + ‖(ω_hat - fftTwiddle (k + 1) j.1) * O_hat j‖ :=
                norm_add_le _ _
          _ = ‖p_hat - ω_hat * O_hat j‖ + ‖ω_hat - fftTwiddle (k + 1) j.1‖ * ‖O_hat j‖ := by
                rw [norm_mul]
          _ ≤ 2 * ε * ‖ω_hat‖ * ‖O_hat j‖ + (ε / 4) * ‖O_hat j‖ := by gcongr
          _ ≤ 2 * ε * (1 + ε / 4) * ‖O_hat j‖ + (ε / 4) * ‖O_hat j‖ := by gcongr
          _ = (2 * ε * (1 + ε / 4) + ε / 4) * ‖O_hat j‖ := by ring
      have hp_le : ‖p_hat‖ ≤ (1 + 2 * ε * (1 + ε / 4) + ε / 4) * ‖O_hat j‖ := by
        have htri : ‖p_hat‖ - ‖fftTwiddle (k + 1) j.1 * O_hat j‖ ≤
            ‖p_hat - fftTwiddle (k + 1) j.1 * O_hat j‖ := norm_sub_norm_le _ _
        rw [norm_mul, hω1, one_mul] at htri
        linarith
      have hsgn_norm : ‖(sgn : ℂ)‖ = 1 := by
        rcases hsgn with rfl | rfl <;> simp
      have hstep_norm : ‖y_res - (E_hat j + (sgn : ℂ) * (fftTwiddle (k + 1) j.1 * O_hat j))‖ ≤
          ε * ‖E_hat j‖ +
            (ε * (1 + 2 * ε * (1 + ε / 4) + ε / 4) + (2 * ε * (1 + ε / 4) + ε / 4)) *
              ‖O_hat j‖ := by
        have hsplit : y_res - (E_hat j + (sgn : ℂ) * (fftTwiddle (k + 1) j.1 * O_hat j)) =
            (y_res - (E_hat j + (sgn : ℂ) * p_hat)) +
              (sgn : ℂ) * (p_hat - fftTwiddle (k + 1) j.1 * O_hat j) := by ring
        have h1 : ‖E_hat j + (sgn : ℂ) * p_hat‖ ≤
            ‖E_hat j‖ + (1 + 2 * ε * (1 + ε / 4) + ε / 4) * ‖O_hat j‖ := by
          have ha := norm_add_le (E_hat j) ((sgn : ℂ) * p_hat)
          rw [norm_mul, hsgn_norm, one_mul] at ha
          linarith
        have h2 : ε * ‖E_hat j + (sgn : ℂ) * p_hat‖ ≤
            ε * (‖E_hat j‖ + (1 + 2 * ε * (1 + ε / 4) + ε / 4) * ‖O_hat j‖) :=
          mul_le_mul_of_nonneg_left h1 hε
        rw [hsplit]
        calc
          ‖(y_res - (E_hat j + (sgn : ℂ) * p_hat)) +
              (sgn : ℂ) * (p_hat - fftTwiddle (k + 1) j.1 * O_hat j)‖
              ≤ ‖y_res - (E_hat j + (sgn : ℂ) * p_hat)‖ +
                  ‖(sgn : ℂ) * (p_hat - fftTwiddle (k + 1) j.1 * O_hat j)‖ := norm_add_le _ _
          _ ≤ ε * ‖E_hat j + (sgn : ℂ) * p_hat‖ +
                ‖(sgn : ℂ)‖ * ‖p_hat - fftTwiddle (k + 1) j.1 * O_hat j‖ := by
                rw [norm_mul]; gcongr
          _ ≤ ε * (‖E_hat j‖ + (1 + 2 * ε * (1 + ε / 4) + ε / 4) * ‖O_hat j‖) +
                1 * ((2 * ε * (1 + ε / 4) + ε / 4) * ‖O_hat j‖) := by
                rw [hsgn_norm]; gcongr
          _ = _ := by ring
      have hcoef_le :
          ε * (1 + 2 * ε * (1 + ε / 4) + ε / 4) + (2 * ε * (1 + ε / 4) + ε / 4) ≤ 4 * ε := by
        nlinarith [sq_nonneg ε]
      have hE_diff : ‖E_hat j - dftApply (2 ^ k) xEven j‖ ≤ 6 * (k : ℝ) * ε * vecL1Norm xEven :=
        (norm_apply_le_vecLInfNorm _ j).trans ihE
      have hO_diff : ‖O_hat j - dftApply (2 ^ k) xOdd j‖ ≤ 6 * (k : ℝ) * ε * vecL1Norm xOdd :=
        (norm_apply_le_vecLInfNorm _ j).trans ihO
      have hEO_sum : ‖E_hat j‖ + ‖O_hat j‖ ≤ (1 + 6 * (k : ℝ) * ε) * vecL1Norm x := by
        rw [← hL1_split]
        linarith [hE_bound j, hO_bound j]
      have h4_prod : 4 * ε * ((1 + 6 * (k : ℝ) * ε) * vecL1Norm x) ≤ 6 * ε * vecL1Norm x := by
        have h4 : 4 * (1 + 6 * (k : ℝ) * ε) ≤ 6 := by linarith
        have hεL : 0 ≤ ε * vecL1Norm x := mul_nonneg hε (vecL1Norm_nonneg x)
        calc
          4 * ε * ((1 + 6 * (k : ℝ) * ε) * vecL1Norm x)
              = (4 * (1 + 6 * (k : ℝ) * ε)) * (ε * vecL1Norm x) := by ring
          _ ≤ 6 * (ε * vecL1Norm x) := mul_le_mul_of_nonneg_right h4 hεL
          _ = 6 * ε * vecL1Norm x := by ring
      have h4_mul : 4 * ε * (‖E_hat j‖ + ‖O_hat j‖) ≤
          4 * ε * ((1 + 6 * (k : ℝ) * ε) * vecL1Norm x) :=
        mul_le_mul_of_nonneg_left hEO_sum (by positivity)
      have htotal_split :
          y_res - (dftApply (2 ^ k) xEven j +
            (sgn : ℂ) * (fftTwiddle (k + 1) j.1 * dftApply (2 ^ k) xOdd j)) =
          (y_res - (E_hat j + (sgn : ℂ) * (fftTwiddle (k + 1) j.1 * O_hat j))) +
            (E_hat j - dftApply (2 ^ k) xEven j) +
            (sgn : ℂ) * (fftTwiddle (k + 1) j.1 * (O_hat j - dftApply (2 ^ k) xOdd j)) := by
        ring
      rw [htotal_split]
      calc
        ‖(y_res - (E_hat j + (sgn : ℂ) * (fftTwiddle (k + 1) j.1 * O_hat j))) +
            (E_hat j - dftApply (2 ^ k) xEven j) +
            (sgn : ℂ) * (fftTwiddle (k + 1) j.1 * (O_hat j - dftApply (2 ^ k) xOdd j))‖
            ≤ ‖y_res - (E_hat j + (sgn : ℂ) * (fftTwiddle (k + 1) j.1 * O_hat j))‖ +
                ‖E_hat j - dftApply (2 ^ k) xEven j‖ +
                ‖(sgn : ℂ) * (fftTwiddle (k + 1) j.1 * (O_hat j - dftApply (2 ^ k) xOdd j))‖ := by
              calc
                _ ≤ ‖(y_res - (E_hat j + (sgn : ℂ) * (fftTwiddle (k + 1) j.1 * O_hat j))) +
                      (E_hat j - dftApply (2 ^ k) xEven j)‖ +
                    ‖(sgn : ℂ) * (fftTwiddle (k + 1) j.1 * (O_hat j - dftApply (2 ^ k) xOdd j))‖ :=
                  norm_add_le _ _
                _ ≤ _ := by gcongr; exact norm_add_le _ _
        _ ≤ (ε * ‖E_hat j‖ + 4 * ε * ‖O_hat j‖) +
              6 * (k : ℝ) * ε * vecL1Norm xEven + 6 * (k : ℝ) * ε * vecL1Norm xOdd := by
              have hterm3 : ‖(sgn : ℂ) * (fftTwiddle (k + 1) j.1 *
                  (O_hat j - dftApply (2 ^ k) xOdd j))‖ ≤ 6 * (k : ℝ) * ε * vecL1Norm xOdd := by
                rw [norm_mul, norm_mul, hsgn_norm, hω1, one_mul, one_mul]; exact hO_diff
              have hterm1 : ‖y_res - (E_hat j + (sgn : ℂ) * (fftTwiddle (k + 1) j.1 * O_hat j))‖ ≤
                  ε * ‖E_hat j‖ + 4 * ε * ‖O_hat j‖ :=
                hstep_norm.trans (by gcongr)
              exact add_le_add (add_le_add hterm1 hE_diff) hterm3
        _ ≤ 4 * ε * (‖E_hat j‖ + ‖O_hat j‖) +
              6 * (k : ℝ) * ε * (vecL1Norm xEven + vecL1Norm xOdd) := by
              nlinarith [norm_nonneg (E_hat j)]
        _ ≤ 6 * ε * vecL1Norm x + 6 * (k : ℝ) * ε * vecL1Norm x := by
              rw [hL1_split]; linarith [h4_mul, h4_prod]
        _ = 6 * ((k + 1 : ℕ) : ℝ) * ε * vecL1Norm x := by push_cast; ring
    rw [radix2FFT]
    dsimp only
    split_ifs with hlt
    · let j : Fin (2 ^ k) := ⟨idx.1, hlt⟩
      rcases hbfly j with ⟨ω_hat, p_hat, hω_err, hp_err, hy_top, _⟩
      have hidx_fin : (⟨j.1, by omega⟩ : Fin (2 ^ (k + 1))) = idx := Fin.ext rfl
      rw [hidx_fin] at hy_top
      have hres := hbfly_bound j 1 (Or.inl rfl) (y_hat idx) ω_hat p_hat hω_err hp_err
        (by simpa using hy_top)
      rw [radix2FFT_eq_dftApply, radix2FFT_eq_dftApply]
      simpa [xEven, xOdd, j] using hres
    · let j : Fin (2 ^ k) := ⟨idx.1 - 2 ^ k, by omega⟩
      rcases hbfly j with ⟨ω_hat, p_hat, hω_err, hp_err, _, hy_bot⟩
      have hidx_fin : (⟨j.1 + 2 ^ k, by omega⟩ : Fin (2 ^ (k + 1))) = idx :=
        Fin.ext (by dsimp [j]; omega)
      rw [hidx_fin] at hy_bot
      have hres := hbfly_bound j (-1) (Or.inr rfl) (y_hat idx) ω_hat p_hat hω_err hp_err
        (by simpa [sub_eq_add_neg, neg_mul, one_mul] using hy_bot)
      rw [radix2FFT_eq_dftApply, radix2FFT_eq_dftApply]
      simpa [xEven, xOdd, j, sub_eq_add_neg, neg_mul, one_mul] using hres

/-- Keich's (2005, Lemma 4) inverse radix-2 FFT rounding bound (line 614):
when $13 k \varepsilon \le 1$,
$\lVert \mathrm{fl}[D_{2^k}^{-1}] y - D_{2^k}^{-1} y \rVert_\infty \le
\frac{6 k \varepsilon}{2^k} \lVert y \rVert_1$. -/
theorem vecLInfNorm_flRadix2IFFT_sub_le {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    {y inv_hat : Fin (2 ^ k) → ℂ} (hkε : 13 * (k : ℝ) * ε ≤ 1)
    (hifft : IsFloatRadix2IFFT ε k y inv_hat) :
    vecLInfNorm (fun j ↦ inv_hat j - idftApply (2 ^ k) y j) ≤
      (6 * (k : ℝ) * ε / ((2 ^ k : ℕ) : ℝ)) * vecL1Norm y := by
  rcases hifft with ⟨z_hat, hfft, hinv⟩
  have hfft_err := vecLInfNorm_flRadix2FFT_sub_le hε hkε hfft
  have hL1_star : vecL1Norm (fun r ↦ star (y r)) = vecL1Norm y := by
    simp [vecL1Norm_def]
  rw [hL1_star] at hfft_err
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  refine vecLInfNorm_le_of_forall
    (mul_nonneg (div_nonneg (by positivity) h2k_pos.le) (vecL1Norm_nonneg y)) fun j ↦ ?_
  have hidft_eq := idftApply_eq_inv_mul_star_dftApply k y j
  rw [hinv j, hidft_eq, ← mul_sub, ← star_sub, norm_mul, norm_inv, Complex.norm_natCast,
    norm_star, div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2k_pos.le)
  exact (norm_apply_le_vecLInfNorm _ j).trans hfft_err

/-! ### 3. Lemma 3: Single FFT-Based Discrete Linear Convolution Error Bound -/

/-- Floating-point evaluation of one FFT-based discrete linear convolution step (Equation (6) and
Lemma 3, lines 294–300 and 570–575) with transform size $2^k > 2N$. -/
def IsFloatFFTConvStep (ε h : ℝ) (q_hat : ℕ → ℝ) (N k : ℕ) (h2Nk : 2 * N < 2 ^ k)
    (q2_hat : ℕ → ℝ) : Prop :=
  ∃ (D_q_hat inv_r_hat : Fin (2 ^ k) → ℂ),
    IsFloatRadix2FFT ε k (zeroPadComplex q_hat N (2 ^ k)) D_q_hat ∧
    IsFloatRadix2IFFT ε k (fun m ↦ (D_q_hat m) ^ 2) inv_r_hat ∧
    ∀ (j : ℕ) (hj : j ≤ N),
      q2_hat j = h * (inv_r_hat ⟨j, by have := h2Nk; omega⟩).re

/-- Definitional expansion of `IsFloatFFTConvStep`. -/
theorem isFloatFFTConvStep_def (ε h : ℝ) (q_hat : ℕ → ℝ) (N k : ℕ) (h2Nk : 2 * N < 2 ^ k)
    (q2_hat : ℕ → ℝ) :
    IsFloatFFTConvStep ε h q_hat N k h2Nk q2_hat =
      ∃ (D_q_hat inv_r_hat : Fin (2 ^ k) → ℂ),
        IsFloatRadix2FFT ε k (zeroPadComplex q_hat N (2 ^ k)) D_q_hat ∧
        IsFloatRadix2IFFT ε k (fun m ↦ (D_q_hat m) ^ 2) inv_r_hat ∧
        ∀ (j : ℕ) (hj : j ≤ N),
          q2_hat j = h * (inv_r_hat ⟨j, by have := h2Nk; omega⟩).re := by
  unfold IsFloatFFTConvStep; rfl

/-- Characterization of `IsFloatFFTConvStep`. -/
@[simp, grind =]
theorem isFloatFFTConvStep_iff (ε h : ℝ) (q_hat : ℕ → ℝ) (N k : ℕ) (h2Nk : 2 * N < 2 ^ k)
    (q2_hat : ℕ → ℝ) :
    IsFloatFFTConvStep ε h q_hat N k h2Nk q2_hat ↔
      ∃ (D_q_hat inv_r_hat : Fin (2 ^ k) → ℂ),
        IsFloatRadix2FFT ε k (zeroPadComplex q_hat N (2 ^ k)) D_q_hat ∧
        IsFloatRadix2IFFT ε k (fun m ↦ (D_q_hat m) ^ 2) inv_r_hat ∧
        ∀ (j : ℕ) (hj : j ≤ N),
          q2_hat j = h * (inv_r_hat ⟨j, by have := h2Nk; omega⟩).re := by
  unfold IsFloatFFTConvStep; exact Iff.rfl

/-- Exact `discreteConv h q q` satisfies `IsFloatFFTConvStep` for any $\varepsilon \ge 0$. -/
theorem isFloatFFTConvStep_exact {ε : ℝ} (hε : 0 ≤ ε) (h : ℝ) (q : ℕ → ℝ)
    {N k : ℕ} (h2Nk : 2 * N < 2 ^ k) :
    IsFloatFFTConvStep ε h q N k h2Nk (discreteConv h q q) := by
  rw [isFloatFFTConvStep_iff]
  let v := zeroPadComplex q N (2 ^ k)
  refine ⟨dftApply (2 ^ k) v, idftApply (2 ^ k) (fun m ↦ (dftApply (2 ^ k) v m) ^ 2), ?_, ?_, ?_⟩
  · rw [← radix2FFT_eq_dftApply]
    exact isFloatRadix2FFT_exact hε k v
  · exact isFloatRadix2IFFT_exact hε k _
  · intro j hj
    exact (idftApply_dftApply_sq_eq_discreteConv h q h2Nk hj).symm

/-- Absorbing higher-order $k X \varepsilon^3$ terms into $k X \varepsilon^2$ when
$13 k \varepsilon \le 1$. -/
private lemma mul_pow_three_le_mul_sq {k : ℕ} {ε X : ℝ}
    (hkε : 13 * (k : ℝ) * ε ≤ 1) (hX : 0 ≤ X) :
    (k : ℝ) * X * ε ^ 3 ≤ (k : ℝ) * X * ε ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
    have hε_le1 : ε ≤ 1 := by nlinarith
    have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
    exact mul_le_mul_of_nonneg_left hε3 (by positivity)

/-- **Lemma 3 (`\label{lem:singelFFTConvBound}`, lines 570–626)**:
for $q \in \mathbb{R}_{\ge 0}^{N+1}$ with $c_\delta \ge 0$, transform exponent $k$ with
$2 N < 2^k$, and $h \ge 0$, there exists a constant $c > 0$ depending only on $k$, $c_\delta$,
and $Q_1 = \sum_{i=0}^N q_i$ (independent of $\varepsilon$, $\hat{q}$, and $\hat{q}_2$) such that
for all $\varepsilon \ge 0$ with $13 k \varepsilon \le 1$, any $\hat{q}$ satisfying
$|q_i - \hat{q}_i| \le q_i c_\delta \varepsilon$, and any floating-point FFT convolution output
$\hat{q}_2$, for all $j \le N$,
$|\mathrm{fl}[q^{\circledast 2}]_j - (q^{\circledast 2})_j| \le
2 h (c_\delta + 9 k) \varepsilon \left(\sum_{i=0}^N q_i\right)^2 + c h \varepsilon^2$. -/
theorem singelFFTConvBound {c_delta h : ℝ} {q : ℕ → ℝ} {N k : ℕ}
    (h2Nk : 2 * N < 2 ^ k) (hcd0 : 0 ≤ c_delta) (hh : 0 ≤ h)
    (hq_nonneg : ∀ i ≤ N, 0 ≤ q i) :
    ∃ c > 0, ∀ {ε : ℝ} {q_hat q2_hat : ℕ → ℝ},
      0 ≤ ε → 13 * (k : ℝ) * ε ≤ 1 →
      (∀ i ≤ N, |q_hat i - q i| ≤ c_delta * ε * q i) →
      IsFloatFFTConvStep ε h q_hat N k h2Nk q2_hat →
      ∀ j ≤ N,
        |q2_hat j - discreteConv h q q j| ≤
          2 * h * (c_delta + 9 * (k : ℝ)) * ε * (∑ i ∈ Finset.range (N + 1), q i) ^ 2 +
            c * h * ε ^ 2 := by
  set Q₁ : ℝ := ∑ i ∈ Finset.range (N + 1), q i
  have hQ1_nonneg : 0 ≤ Q₁ := Finset.sum_nonneg fun i hi ↦
    hq_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  set A₁ : ℝ := (c_delta + 6 * (k : ℝ)) * Q₁
  set A₂ : ℝ := 6 * (k : ℝ) * c_delta * Q₁
  have hA1_nonneg : 0 ≤ A₁ := by positivity
  have hA2_nonneg : 0 ≤ A₂ := by positivity
  set B₂ : ℝ := 2 * Q₁ * A₂ + A₁ ^ 2 + 2 * A₁ * A₂ + A₂ ^ 2
  have hB2_nonneg : 0 ≤ B₂ := by positivity
  set C₈ : ℝ := 12 * (k : ℝ) * (c_delta + 6 * (k : ℝ)) * Q₁ ^ 2 + (1 + 6 * (k : ℝ)) * B₂ + 1
  have hC8_pos : 0 < C₈ := by dsimp [C₈]; positivity
  refine ⟨C₈, hC8_pos, fun {ε q_hat q2_hat} hε hkε hq_err hstep j hj ↦ ?_⟩
  rcases hstep with ⟨D_q_hat, inv_r_hat, hfft, hifft, hq2_eq⟩
  let v := zeroPadComplex q N (2 ^ k)
  let v_hat := zeroPadComplex q_hat N (2 ^ k)
  have hNM : N < 2 ^ k := by omega
  have hv_L1 : vecL1Norm v = Q₁ := vecL1Norm_zeroPadComplex hNM hq_nonneg
  have hdiff_L1 : vecL1Norm (fun i ↦ v_hat i - v i) ≤ c_delta * ε * Q₁ := by
    rw [vecL1Norm_def]
    have hterm : ∀ i : Fin (2 ^ k),
        ‖v_hat i - v i‖ ≤ if i.1 ≤ N then c_delta * ε * q i.1 else 0 := by
      intro i
      dsimp [v_hat, v]
      rw [zeroPadComplex_def, zeroPadComplex_def]
      split_ifs with hi
      · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hq_err i.1 hi
      · simp
    calc
      ∑ i : Fin (2 ^ k), ‖v_hat i - v i‖
          ≤ ∑ i : Fin (2 ^ k), (if i.1 ≤ N then c_delta * ε * q i.1 else 0) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ∑ i ∈ Finset.range (2 ^ k), (if i ≤ N then c_delta * ε * q i else 0) := by
            rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i ≤ N then c_delta * ε * q i else 0)]
      _ = ∑ i ∈ Finset.range (N + 1), (c_delta * ε * q i) := by
            have hsplit : Finset.range (2 ^ k) =
                Finset.range (N + 1) ∪ Finset.Ico (N + 1) (2 ^ k) := by
              ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
            rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
              simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega)]
            have hzero : ∑ i ∈ Finset.Ico (N + 1) (2 ^ k),
                (if i ≤ N then c_delta * ε * q i else 0) = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by
                have hgt : ¬ i ≤ N := by simp only [Finset.mem_Ico] at hi; omega
                simp [hgt]
            rw [hzero, add_zero]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hle : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp [hle]
      _ = c_delta * ε * Q₁ := by rw [← Finset.mul_sum]
  have hvhat_L1 : vecL1Norm v_hat ≤ (1 + c_delta * ε) * Q₁ := by
    have htri : vecL1Norm v_hat ≤ vecL1Norm (fun i ↦ v_hat i - v i) + vecL1Norm v := by
      rw [vecL1Norm_def, vecL1Norm_def, vecL1Norm_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have heq : v_hat i = (v_hat i - v i) + v i := by ring
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    linarith [hv_L1]
  have hD_err : vecLInfNorm (fun m ↦ D_q_hat m - dftApply (2 ^ k) v m) ≤
      A₁ * ε + A₂ * ε ^ 2 := by
    have hfft_err := vecLInfNorm_flRadix2FFT_sub_le hε hkε hfft
    have hlin_err : vecLInfNorm (fun m ↦ dftApply (2 ^ k) v_hat m - dftApply (2 ^ k) v m) ≤
        c_delta * ε * Q₁ := by
      rw [← dftApply_sub]
      exact (vecLInfNorm_dftApply_le (2 ^ k) _).trans hdiff_L1
    have htri : vecLInfNorm (fun m ↦ D_q_hat m - dftApply (2 ^ k) v m) ≤
        vecLInfNorm (fun m ↦ D_q_hat m - dftApply (2 ^ k) v_hat m) +
          vecLInfNorm (fun m ↦ dftApply (2 ^ k) v_hat m - dftApply (2 ^ k) v m) := by
      have heq : (fun m ↦ D_q_hat m - dftApply (2 ^ k) v m) =
          fun m ↦ (D_q_hat m - dftApply (2 ^ k) v_hat m) +
            (dftApply (2 ^ k) v_hat m - dftApply (2 ^ k) v m) := by
        ext m; ring
      rw [heq]
      exact vecLInfNorm_add_le _ _
    have hmul_vhat : 6 * (k : ℝ) * ε * vecL1Norm v_hat ≤
        6 * (k : ℝ) * ε * ((1 + c_delta * ε) * Q₁) :=
      mul_le_mul_of_nonneg_left hvhat_L1 (by positivity)
    have hpoly : 6 * (k : ℝ) * ε * ((1 + c_delta * ε) * Q₁) + c_delta * ε * Q₁ =
        A₁ * ε + A₂ * ε ^ 2 := by
      dsimp [A₁, A₂]; ring
    linarith
  have hDq_inf : vecLInfNorm (dftApply (2 ^ k) v) ≤ Q₁ := by
    rw [← hv_L1]; exact vecLInfNorm_dftApply_le (2 ^ k) v
  have hDqhat_inf : vecLInfNorm D_q_hat ≤ Q₁ + (A₁ * ε + A₂ * ε ^ 2) := by
    refine vecLInfNorm_le_of_forall (by positivity) fun m ↦ ?_
    have htri : ‖D_q_hat m‖ - ‖dftApply (2 ^ k) v m‖ ≤ ‖D_q_hat m - dftApply (2 ^ k) v m‖ :=
      norm_sub_norm_le _ _
    have h1 := (norm_apply_le_vecLInfNorm _ m).trans hD_err
    have h2 := (norm_apply_le_vecLInfNorm _ m).trans hDq_inf
    linarith
  let r : Fin (2 ^ k) → ℂ := fun m ↦ (dftApply (2 ^ k) v m) ^ 2
  let r_hat : Fin (2 ^ k) → ℂ := fun m ↦ (D_q_hat m) ^ 2
  have hr_diff_inf : vecLInfNorm (fun m ↦ r_hat m - r m) ≤
      2 * (c_delta + 6 * (k : ℝ)) * Q₁ ^ 2 * ε + B₂ * ε ^ 2 := by
    refine vecLInfNorm_le_of_forall (by positivity) fun m ↦ ?_
    have hfac : r_hat m - r m =
        (D_q_hat m + dftApply (2 ^ k) v m) * (D_q_hat m - dftApply (2 ^ k) v m) := by
      dsimp [r_hat, r]; ring
    rw [hfac, norm_mul]
    have hsum_norm : ‖D_q_hat m + dftApply (2 ^ k) v m‖ ≤
        2 * Q₁ + (A₁ * ε + A₂ * ε ^ 2) := by
      have h1 := (norm_apply_le_vecLInfNorm _ m).trans hDqhat_inf
      have h2 := (norm_apply_le_vecLInfNorm _ m).trans hDq_inf
      exact (norm_add_le _ _).trans (by linarith)
    have hdiff_norm : ‖D_q_hat m - dftApply (2 ^ k) v m‖ ≤ A₁ * ε + A₂ * ε ^ 2 :=
      (norm_apply_le_vecLInfNorm _ m).trans hD_err
    have hprod : ‖D_q_hat m + dftApply (2 ^ k) v m‖ * ‖D_q_hat m - dftApply (2 ^ k) v m‖ ≤
        (2 * Q₁ + (A₁ * ε + A₂ * ε ^ 2)) * (A₁ * ε + A₂ * ε ^ 2) := by
      gcongr
    have hexp : (2 * Q₁ + (A₁ * ε + A₂ * ε ^ 2)) * (A₁ * ε + A₂ * ε ^ 2) =
        2 * (c_delta + 6 * (k : ℝ)) * Q₁ ^ 2 * ε +
          (2 * Q₁ * A₂ + A₁ ^ 2) * ε ^ 2 +
          (k : ℝ) * (12 * c_delta * Q₁ * A₁) * ε ^ 3 +
          (k : ℝ) * (6 * c_delta * Q₁ * A₂) * ε ^ 4 := by
      dsimp [A₁, A₂]; ring
    have h3 := mul_pow_three_le_mul_sq hkε (by positivity : 0 ≤ 12 * c_delta * Q₁ * A₁)
    have h4 : (k : ℝ) * (6 * c_delta * Q₁ * A₂) * ε ^ 4 ≤
        (k : ℝ) * (6 * c_delta * Q₁ * A₂) * ε ^ 2 := by
      have h4a := mul_pow_three_le_mul_sq hkε (by positivity : 0 ≤ 6 * c_delta * Q₁ * A₂ * ε)
      have h4b := mul_pow_three_le_mul_sq hkε (by positivity : 0 ≤ 6 * c_delta * Q₁ * A₂)
      linarith [show (k : ℝ) * (6 * c_delta * Q₁ * A₂) * ε ^ 4 =
        (k : ℝ) * (6 * c_delta * Q₁ * A₂ * ε) * ε ^ 3 by ring,
        show (k : ℝ) * (6 * c_delta * Q₁ * A₂ * ε) * ε ^ 2 =
        (k : ℝ) * (6 * c_delta * Q₁ * A₂) * ε ^ 3 by ring]
    have hB2_eq : B₂ * ε ^ 2 =
        (2 * Q₁ * A₂ + A₁ ^ 2) * ε ^ 2 +
          (k : ℝ) * (12 * c_delta * Q₁ * A₁) * ε ^ 2 +
          (k : ℝ) * (6 * c_delta * Q₁ * A₂) * ε ^ 2 := by
      dsimp [B₂, A₂]; ring
    linarith
  have hr_diff_L1 : vecL1Norm (fun m ↦ r_hat m - r m) ≤
      ((2 ^ k : ℕ) : ℝ) * (2 * (c_delta + 6 * (k : ℝ)) * Q₁ ^ 2 * ε + B₂ * ε ^ 2) :=
    (vecL1Norm_le_mul_vecLInfNorm _).trans
      (mul_le_mul_of_nonneg_left hr_diff_inf (Nat.cast_nonneg _))
  have hr_L1 : vecL1Norm r ≤ ((2 ^ k : ℕ) : ℝ) * Q₁ ^ 2 := by
    rw [vecL1Norm_def]
    calc
      ∑ m : Fin (2 ^ k), ‖r m‖ ≤ ∑ _m : Fin (2 ^ k), Q₁ ^ 2 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        dsimp [r]; rw [norm_pow]
        have h1 := (norm_apply_le_vecLInfNorm _ m).trans hDq_inf
        nlinarith [norm_nonneg (dftApply (2 ^ k) v m)]
      _ = ((2 ^ k : ℕ) : ℝ) * Q₁ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrhat_L1 : vecL1Norm r_hat ≤
      ((2 ^ k : ℕ) : ℝ) * ((1 + 2 * (c_delta + 6 * (k : ℝ)) * ε) * Q₁ ^ 2 + B₂ * ε ^ 2) := by
    have htri : vecL1Norm r_hat ≤ vecL1Norm (fun m ↦ r_hat m - r m) + vecL1Norm r := by
      rw [vecL1Norm_def, vecL1Norm_def, vecL1Norm_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have heq : r_hat m = (r_hat m - r m) + r m := by ring
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    linarith [show ((2 ^ k : ℕ) : ℝ) * (2 * (c_delta + 6 * (k : ℝ)) * Q₁ ^ 2 * ε + B₂ * ε ^ 2) +
        ((2 ^ k : ℕ) : ℝ) * Q₁ ^ 2 =
      ((2 ^ k : ℕ) : ℝ) * ((1 + 2 * (c_delta + 6 * (k : ℝ)) * ε) * Q₁ ^ 2 + B₂ * ε ^ 2) by ring]
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hidft_err : vecLInfNorm (fun m ↦ inv_r_hat m - idftApply (2 ^ k) r m) ≤
      2 * (c_delta + 9 * (k : ℝ)) * Q₁ ^ 2 * ε + C₈ * ε ^ 2 := by
    have hifft_err := vecLInfNorm_flRadix2IFFT_sub_le hε hkε hifft
    have hlin_err : vecLInfNorm (fun m ↦ idftApply (2 ^ k) r_hat m - idftApply (2 ^ k) r m) ≤
        2 * (c_delta + 6 * (k : ℝ)) * Q₁ ^ 2 * ε + B₂ * ε ^ 2 := by
      rw [← idftApply_sub]
      refine (vecLInfNorm_idftApply_le (2 ^ k) _).trans ?_
      rw [div_le_iff₀ h2k_pos]
      linarith [mul_comm (2 * (c_delta + 6 * (k : ℝ)) * Q₁ ^ 2 * ε + B₂ * ε ^ 2)
        ((2 ^ k : ℕ) : ℝ)]
    have hifft_err' : vecLInfNorm (fun m ↦ inv_r_hat m - idftApply (2 ^ k) r_hat m) ≤
        6 * (k : ℝ) * ε * ((1 + 2 * (c_delta + 6 * (k : ℝ)) * ε) * Q₁ ^ 2 + B₂ * ε ^ 2) := by
      refine hifft_err.trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ h2k_pos]
      have hmul := mul_le_mul_of_nonneg_left hrhat_L1 (by positivity : 0 ≤ 6 * (k : ℝ) * ε)
      linarith [mul_comm ((2 ^ k : ℕ) : ℝ)
        (6 * (k : ℝ) * ε * ((1 + 2 * (c_delta + 6 * (k : ℝ)) * ε) * Q₁ ^ 2 + B₂ * ε ^ 2))]
    have htri : vecLInfNorm (fun m ↦ inv_r_hat m - idftApply (2 ^ k) r m) ≤
        vecLInfNorm (fun m ↦ inv_r_hat m - idftApply (2 ^ k) r_hat m) +
          vecLInfNorm (fun m ↦ idftApply (2 ^ k) r_hat m - idftApply (2 ^ k) r m) := by
      have heq : (fun m ↦ inv_r_hat m - idftApply (2 ^ k) r m) =
          fun m ↦ (inv_r_hat m - idftApply (2 ^ k) r_hat m) +
            (idftApply (2 ^ k) r_hat m - idftApply (2 ^ k) r m) := by
        ext m; ring
      rw [heq]
      exact vecLInfNorm_add_le _ _
    have hexp :
        6 * (k : ℝ) * ε * ((1 + 2 * (c_delta + 6 * (k : ℝ)) * ε) * Q₁ ^ 2 + B₂ * ε ^ 2) +
          (2 * (c_delta + 6 * (k : ℝ)) * Q₁ ^ 2 * ε + B₂ * ε ^ 2) =
        2 * (c_delta + 9 * (k : ℝ)) * Q₁ ^ 2 * ε +
          (12 * (k : ℝ) * (c_delta + 6 * (k : ℝ)) * Q₁ ^ 2 + B₂) * ε ^ 2 +
          (k : ℝ) * (6 * B₂) * ε ^ 3 := by ring
    have h3 := mul_pow_three_le_mul_sq hkε (by positivity : 0 ≤ 6 * B₂)
    have hC8_eq : C₈ * ε ^ 2 =
        (12 * (k : ℝ) * (c_delta + 6 * (k : ℝ)) * Q₁ ^ 2 + B₂) * ε ^ 2 +
          (k : ℝ) * (6 * B₂) * ε ^ 2 + ε ^ 2 := by
      dsimp [C₈]; ring
    have hε2_nonneg : 0 ≤ ε ^ 2 := sq_nonneg ε
    linarith
  have hexact := idftApply_dftApply_sq_eq_discreteConv h q h2Nk hj
  rw [hq2_eq j hj, ← hexact, ← mul_sub, abs_mul, abs_of_nonneg hh, ← Complex.sub_re]
  calc
    h * |(inv_r_hat ⟨j, by omega⟩ - idftApply (2 ^ k) r ⟨j, by omega⟩).re|
        ≤ h * ‖inv_r_hat ⟨j, by omega⟩ - idftApply (2 ^ k) r ⟨j, by omega⟩‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hh
    _ ≤ h * (2 * (c_delta + 9 * (k : ℝ)) * Q₁ ^ 2 * ε + C₈ * ε ^ 2) :=
          mul_le_mul_of_nonneg_left
            ((norm_apply_le_vecLInfNorm _ _).trans hidft_err) hh
    _ = 2 * h * (c_delta + 9 * (k : ℝ)) * ε * Q₁ ^ 2 + C₈ * h * ε ^ 2 := by ring

/-- Signed-input single-step FFT convolution rounding error bound ($c_\delta = 0$):
for any $u : \mathbb{N} \to \mathbb{R}$ (allowing negative entries from prior FFT rounding) with
$\sum_{i=0}^N |u_i| \le Q_{\mathrm{bound}}$, there exists a uniform constant $C_8 > 0$ depending
only on $k$ and $Q_{\mathrm{bound}}$ (independent of $\varepsilon$, $u$, and $\hat{u}$) such that
for all $\varepsilon \ge 0$ with $13 k \varepsilon \le 1$ and all $j \le N$,
$|\hat{u}_j - (u \circledast u)_j| \le
18 h k \varepsilon \left(\sum_{i=0}^N |u_i|\right)^2 + C_8 h \varepsilon^2$. -/
theorem abs_flFFTConvStep_sub_discreteConv_le {h Q_bound : ℝ} {N k : ℕ}
    (h2Nk : 2 * N < 2 ^ k) (hh : 0 ≤ h) (hQb : 0 ≤ Q_bound) :
    ∃ C₈ > 0, ∀ {ε : ℝ} {u u_hat : ℕ → ℝ},
      0 ≤ ε → 13 * (k : ℝ) * ε ≤ 1 →
      (∑ i ∈ Finset.range (N + 1), |u i|) ≤ Q_bound →
      IsFloatFFTConvStep ε h u N k h2Nk u_hat →
      ∀ j ≤ N,
        |u_hat j - discreteConv h u u j| ≤
          18 * h * (k : ℝ) * ε * (∑ i ∈ Finset.range (N + 1), |u i|) ^ 2 +
            C₈ * h * ε ^ 2 := by
  set C₈ : ℝ :=
    12 * (k : ℝ) * (6 * (k : ℝ)) * Q_bound ^ 2 +
      (1 + 6 * (k : ℝ)) * (6 * (k : ℝ) * Q_bound) ^ 2 + 1
  have hC8_pos : 0 < C₈ := by dsimp [C₈]; positivity
  refine ⟨C₈, hC8_pos, fun {ε u u_hat} hε hkε hU_le hstep j hj ↦ ?_⟩
  set U₁ : ℝ := ∑ i ∈ Finset.range (N + 1), |u i|
  have hU1_nonneg : 0 ≤ U₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set A₁ : ℝ := 6 * (k : ℝ) * U₁
  have hA1_nonneg : 0 ≤ A₁ := by positivity
  rcases hstep with ⟨D_u_hat, inv_r_hat, hfft, hifft, hu_eq⟩
  let v := zeroPadComplex u N (2 ^ k)
  have hNM : N < 2 ^ k := by omega
  have hv_L1 : vecL1Norm v = U₁ := vecL1Norm_zeroPadComplex_abs hNM
  have hD_err : vecLInfNorm (fun m ↦ D_u_hat m - dftApply (2 ^ k) v m) ≤ A₁ * ε := by
    have hfft_err := vecLInfNorm_flRadix2FFT_sub_le hε hkε hfft
    rw [hv_L1] at hfft_err
    linarith [show 6 * (k : ℝ) * ε * U₁ = A₁ * ε by dsimp [A₁]; ring]
  have hDu_inf : vecLInfNorm (dftApply (2 ^ k) v) ≤ U₁ := by
    rw [← hv_L1]; exact vecLInfNorm_dftApply_le (2 ^ k) v
  have hDuhat_inf : vecLInfNorm D_u_hat ≤ U₁ + A₁ * ε := by
    refine vecLInfNorm_le_of_forall (by positivity) fun m ↦ ?_
    have htri : ‖D_u_hat m‖ - ‖dftApply (2 ^ k) v m‖ ≤ ‖D_u_hat m - dftApply (2 ^ k) v m‖ :=
      norm_sub_norm_le _ _
    have h1 := (norm_apply_le_vecLInfNorm _ m).trans hD_err
    have h2 := (norm_apply_le_vecLInfNorm _ m).trans hDu_inf
    linarith
  let r : Fin (2 ^ k) → ℂ := fun m ↦ (dftApply (2 ^ k) v m) ^ 2
  let r_hat : Fin (2 ^ k) → ℂ := fun m ↦ (D_u_hat m) ^ 2
  have hr_diff_inf : vecLInfNorm (fun m ↦ r_hat m - r m) ≤
      12 * (k : ℝ) * U₁ ^ 2 * ε + A₁ ^ 2 * ε ^ 2 := by
    refine vecLInfNorm_le_of_forall (by positivity) fun m ↦ ?_
    have hfac : r_hat m - r m =
        (D_u_hat m + dftApply (2 ^ k) v m) * (D_u_hat m - dftApply (2 ^ k) v m) := by
      dsimp [r_hat, r]; ring
    rw [hfac, norm_mul]
    have hsum_norm : ‖D_u_hat m + dftApply (2 ^ k) v m‖ ≤ 2 * U₁ + A₁ * ε := by
      have h1 := (norm_apply_le_vecLInfNorm _ m).trans hDuhat_inf
      have h2 := (norm_apply_le_vecLInfNorm _ m).trans hDu_inf
      exact (norm_add_le _ _).trans (by linarith)
    have hdiff_norm : ‖D_u_hat m - dftApply (2 ^ k) v m‖ ≤ A₁ * ε :=
      (norm_apply_le_vecLInfNorm _ m).trans hD_err
    have hprod : ‖D_u_hat m + dftApply (2 ^ k) v m‖ * ‖D_u_hat m - dftApply (2 ^ k) v m‖ ≤
        (2 * U₁ + A₁ * ε) * (A₁ * ε) := by gcongr
    have hexp : (2 * U₁ + A₁ * ε) * (A₁ * ε) = 12 * (k : ℝ) * U₁ ^ 2 * ε + A₁ ^ 2 * ε ^ 2 := by
      dsimp [A₁]; ring
    linarith
  have hr_diff_L1 : vecL1Norm (fun m ↦ r_hat m - r m) ≤
      ((2 ^ k : ℕ) : ℝ) * (12 * (k : ℝ) * U₁ ^ 2 * ε + A₁ ^ 2 * ε ^ 2) :=
    (vecL1Norm_le_mul_vecLInfNorm _).trans
      (mul_le_mul_of_nonneg_left hr_diff_inf (Nat.cast_nonneg _))
  have hr_L1 : vecL1Norm r ≤ ((2 ^ k : ℕ) : ℝ) * U₁ ^ 2 := by
    rw [vecL1Norm_def]
    calc
      ∑ m : Fin (2 ^ k), ‖r m‖ ≤ ∑ _m : Fin (2 ^ k), U₁ ^ 2 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        dsimp [r]; rw [norm_pow]
        have h1 := (norm_apply_le_vecLInfNorm _ m).trans hDu_inf
        nlinarith [norm_nonneg (dftApply (2 ^ k) v m)]
      _ = ((2 ^ k : ℕ) : ℝ) * U₁ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrhat_L1 : vecL1Norm r_hat ≤
      ((2 ^ k : ℕ) : ℝ) * ((1 + 12 * (k : ℝ) * ε) * U₁ ^ 2 + A₁ ^ 2 * ε ^ 2) := by
    have htri : vecL1Norm r_hat ≤ vecL1Norm (fun m ↦ r_hat m - r m) + vecL1Norm r := by
      rw [vecL1Norm_def, vecL1Norm_def, vecL1Norm_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have heq : r_hat m = (r_hat m - r m) + r m := by ring
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    linarith [show ((2 ^ k : ℕ) : ℝ) * (12 * (k : ℝ) * U₁ ^ 2 * ε + A₁ ^ 2 * ε ^ 2) +
        ((2 ^ k : ℕ) : ℝ) * U₁ ^ 2 =
      ((2 ^ k : ℕ) : ℝ) * ((1 + 12 * (k : ℝ) * ε) * U₁ ^ 2 + A₁ ^ 2 * ε ^ 2) by ring]
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hidft_err : vecLInfNorm (fun m ↦ inv_r_hat m - idftApply (2 ^ k) r m) ≤
      18 * (k : ℝ) * U₁ ^ 2 * ε + C₈ * ε ^ 2 := by
    have hifft_err := vecLInfNorm_flRadix2IFFT_sub_le hε hkε hifft
    have hlin_err : vecLInfNorm (fun m ↦ idftApply (2 ^ k) r_hat m - idftApply (2 ^ k) r m) ≤
        12 * (k : ℝ) * U₁ ^ 2 * ε + A₁ ^ 2 * ε ^ 2 := by
      rw [← idftApply_sub]
      refine (vecLInfNorm_idftApply_le (2 ^ k) _).trans ?_
      rw [div_le_iff₀ h2k_pos]
      linarith [mul_comm (12 * (k : ℝ) * U₁ ^ 2 * ε + A₁ ^ 2 * ε ^ 2) ((2 ^ k : ℕ) : ℝ)]
    have hifft_err' : vecLInfNorm (fun m ↦ inv_r_hat m - idftApply (2 ^ k) r_hat m) ≤
        6 * (k : ℝ) * ε * ((1 + 12 * (k : ℝ) * ε) * U₁ ^ 2 + A₁ ^ 2 * ε ^ 2) := by
      refine hifft_err.trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ h2k_pos]
      have hmul := mul_le_mul_of_nonneg_left hrhat_L1 (by positivity : 0 ≤ 6 * (k : ℝ) * ε)
      linarith [mul_comm ((2 ^ k : ℕ) : ℝ)
        (6 * (k : ℝ) * ε * ((1 + 12 * (k : ℝ) * ε) * U₁ ^ 2 + A₁ ^ 2 * ε ^ 2))]
    have htri : vecLInfNorm (fun m ↦ inv_r_hat m - idftApply (2 ^ k) r m) ≤
        vecLInfNorm (fun m ↦ inv_r_hat m - idftApply (2 ^ k) r_hat m) +
          vecLInfNorm (fun m ↦ idftApply (2 ^ k) r_hat m - idftApply (2 ^ k) r m) := by
      have heq : (fun m ↦ inv_r_hat m - idftApply (2 ^ k) r m) =
          fun m ↦ (inv_r_hat m - idftApply (2 ^ k) r_hat m) +
            (idftApply (2 ^ k) r_hat m - idftApply (2 ^ k) r m) := by
        ext m; ring
      rw [heq]
      exact vecLInfNorm_add_le _ _
    have hexp :
        6 * (k : ℝ) * ε * ((1 + 12 * (k : ℝ) * ε) * U₁ ^ 2 + A₁ ^ 2 * ε ^ 2) +
          (12 * (k : ℝ) * U₁ ^ 2 * ε + A₁ ^ 2 * ε ^ 2) =
        18 * (k : ℝ) * U₁ ^ 2 * ε +
          (12 * (k : ℝ) * (6 * (k : ℝ)) * U₁ ^ 2 + A₁ ^ 2) * ε ^ 2 +
          (k : ℝ) * (6 * A₁ ^ 2) * ε ^ 3 := by ring
    have h3 := mul_pow_three_le_mul_sq hkε (by positivity : 0 ≤ 6 * A₁ ^ 2)
    have hU2_le : U₁ ^ 2 ≤ Q_bound ^ 2 := by nlinarith
    have hA1_le : A₁ ^ 2 ≤ (6 * (k : ℝ) * Q_bound) ^ 2 := by
      have h1 : A₁ ≤ 6 * (k : ℝ) * Q_bound := by
        dsimp [A₁]; exact mul_le_mul_of_nonneg_left hU_le (by positivity)
      nlinarith
    have hC8_ge : 12 * (k : ℝ) * (6 * (k : ℝ)) * U₁ ^ 2 + (1 + 6 * (k : ℝ)) * A₁ ^ 2 ≤ C₈ := by
      dsimp [C₈]
      have h1 : 12 * (k : ℝ) * (6 * (k : ℝ)) * U₁ ^ 2 ≤
          12 * (k : ℝ) * (6 * (k : ℝ)) * Q_bound ^ 2 :=
        mul_le_mul_of_nonneg_left hU2_le (by positivity)
      have h2 : (1 + 6 * (k : ℝ)) * A₁ ^ 2 ≤
          (1 + 6 * (k : ℝ)) * (6 * (k : ℝ) * Q_bound) ^ 2 :=
        mul_le_mul_of_nonneg_left hA1_le (by positivity)
      linarith
    have hC8_mul : (12 * (k : ℝ) * (6 * (k : ℝ)) * U₁ ^ 2 + (1 + 6 * (k : ℝ)) * A₁ ^ 2) * ε ^ 2 ≤
        C₈ * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hC8_ge (sq_nonneg ε)
    have hgrp :
        (12 * (k : ℝ) * (6 * (k : ℝ)) * U₁ ^ 2 + A₁ ^ 2) * ε ^ 2 +
          (k : ℝ) * (6 * A₁ ^ 2) * ε ^ 2 =
        (12 * (k : ℝ) * (6 * (k : ℝ)) * U₁ ^ 2 + (1 + 6 * (k : ℝ)) * A₁ ^ 2) * ε ^ 2 := by ring
    linarith
  have hexact := idftApply_dftApply_sq_eq_discreteConv h u h2Nk hj
  rw [hu_eq j hj, ← hexact, ← mul_sub, abs_mul, abs_of_nonneg hh, ← Complex.sub_re]
  calc
    h * |(inv_r_hat ⟨j, by omega⟩ - idftApply (2 ^ k) r ⟨j, by omega⟩).re|
        ≤ h * ‖inv_r_hat ⟨j, by omega⟩ - idftApply (2 ^ k) r ⟨j, by omega⟩‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hh
    _ ≤ h * (18 * (k : ℝ) * U₁ ^ 2 * ε + C₈ * ε ^ 2) :=
          mul_le_mul_of_nonneg_left
            ((norm_apply_le_vecLInfNorm _ _).trans hidft_err) hh
    _ = 18 * h * (k : ℝ) * ε * U₁ ^ 2 + C₈ * h * ε ^ 2 := by ring

end Papers.arxiv_2405_01465
