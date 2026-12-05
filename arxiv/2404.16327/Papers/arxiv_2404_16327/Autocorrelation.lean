module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Du, Yi Jiang, "Generalized Step-Chirp
   Sequences With Flexible Bandwidth", arXiv:2404.16327 (v1), https://arxiv.org/abs/2404.16327v1,
   DOI: https://doi.org/10.1109/ISIT57864.2024.10619148. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2404_16327.Preliminaries
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Section II-B: Aperiodic Autocorrelation, ISL, Parseval Identity, and Mow Sequences

This module formalizes Section II-B of Cheng Du and Yi Jiang,
*Generalized Step-Chirp Sequences With Flexible Bandwidth* (`arXiv:2404.16327v1`, lines 169–225),
built on canonical `InformationTheory.aperiodicAutoCorr`, `InformationTheory.sequenceEnergy`,
and `InformationTheory.envelopePower` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_16327.aperiodicAutoCorr_eq_sum_zeroPad`: equivalence of canonical
  `InformationTheory.aperiodicAutoCorr` with Definition 1's zero-padded sum
  $R_a(\tau) = \sum_{n=0}^{N-1} a_n \overline{a_{n-\tau}}$.
* `Papers.arxiv_2404_16327.radiatedPower_eq_sum_aperiodicAutoCorr`: Wiener–Khinchin power
  spectrum expansion $y(u) = \sum_{\tau=1-N}^{N-1} R_a(\tau) e^{-j\pi u \tau}$ (Eq. (5)).
* `Papers.arxiv_2404_16327.half_integral_radiatedPower_eq_sequenceEnergy`: average received
  power identity $\frac{1}{2} \int_{-1}^{1} y(u)\,du = \lVert \mathbf{a} \rVert^2$.
* `Papers.arxiv_2404_16327.half_integral_radiatedPower_sub_one_sq_eq_double_sum`,
  `Papers.arxiv_2404_16327.half_integral_radiatedPower_sub_one_sq_eq_isl`: Parseval identity
  $\frac{1}{2} \int_{-1}^{1} (y(u) - 1)^2\,du = \mathrm{ISL}_a$ (Eq. (6)).
* `Papers.arxiv_2404_16327.MowSequence.s_pos`, `Papers.arxiv_2404_16327.MowSequence.length_pos`,
  `Papers.arxiv_2404_16327.MowSequence.α_lt_s_of_one_lt`,
  `Papers.arxiv_2404_16327.isConstantModulus_mowSeq`,
  `Papers.arxiv_2404_16327.sequenceEnergy_mowSeq`,
  `Papers.arxiv_2404_16327.fig1MowSequence`: Definition 2 Mow sequence properties and the
  length-$50$ ($s = 2, m = 5$) Figure 1(b) benchmark ($\beta(l) = l + 5 \equiv l - 25 \pmod{10}$).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_16327

open scoped BigOperators
open PaperLib.InformationTheory

/-! ### Aperiodic Autocorrelation, Wiener–Khinchin, Average Power, and Parseval / ISL -/

/-- Canonical `InformationTheory.aperiodicAutoCorr` matches Definition 1's zero-padded formula
$R_a(\tau) = \sum_{n=0}^{N-1} a_n \overline{a_{n-\tau}}$ (with $a_k = 0$ outside
$0 \le k < N$). -/
theorem aperiodicAutoCorr_eq_sum_zeroPad {N : ℕ} (a : Fin N → ℂ) (τ : ℤ) :
    aperiodicAutoCorr a τ =
      ∑ n : Fin N, a n * starRingEnd ℂ
        (if h : 0 ≤ (n.1 : ℤ) - τ ∧ (n.1 : ℤ) - τ < (N : ℤ) then
          a ⟨((n.1 : ℤ) - τ).toNat, by omega⟩
        else 0) := by
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_diffPairs, Finset.sum_filter,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : 0 ≤ (n.1 : ℤ) - τ ∧ (n.1 : ℤ) - τ < (N : ℤ)
  · rw [dite_eq_left h]
    let m₀ : Fin N := ⟨((n.1 : ℤ) - τ).toNat, by omega⟩
    rw [Finset.sum_eq_single m₀]
    · have hm₀ : (n.1 : ℤ) - (m₀.1 : ℤ) = τ := by dsimp [m₀]; omega
      rw [ite_eq_left hm₀]
      rfl
    · intro m _ hm
      have hne : (n.1 : ℤ) - (m.1 : ℤ) ≠ τ := by
        intro heq
        apply hm
        ext
        dsimp [m₀]
        omega
      simp [hne]
    · intro hm₀
      exact False.elim (hm₀ (Finset.mem_univ m₀))
  · rw [dite_eq_right h, map_zero, mul_zero]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hm : (m.1 : ℤ) < (N : ℤ) := by exact_mod_cast m.2
    have hne : (n.1 : ℤ) - (m.1 : ℤ) ≠ τ := by omega
    simp [hne]

/-- At lag $\tau = 0$, the canonical aperiodic autocorrelation equals the $\ell^2$ sequence
energy. -/
theorem aperiodicAutoCorr_zero_eq_sequenceEnergy {N : ℕ} (a : Fin N → ℂ) :
    aperiodicAutoCorr a 0 = (sequenceEnergy a : ℂ) := by
  rw [aperiodicAutoCorr_zero, sequenceEnergy_def, Complex.ofReal_sum]
  simp only [Complex.ofReal_pow]

theorem aperiodicAutoCorr_zero_of_sequenceEnergy_eq_one {N : ℕ} {a : Fin N → ℂ}
    (ha : sequenceEnergy a = 1) : aperiodicAutoCorr a 0 = 1 := by
  rw [aperiodicAutoCorr_zero_eq_sequenceEnergy, ha, Complex.ofReal_one]

/-- Wiener–Khinchin identity for the radiated power spectrum (Eq. (5)):
$y(u) = \sum_{\tau = 1 - N}^{N - 1} R_a(\tau) e^{-j \pi u \tau}$. -/
theorem radiatedPower_eq_sum_aperiodicAutoCorr {N : ℕ} (a : Fin N → ℂ) (u : ℝ) :
    (radiatedPower a u : ℂ) =
      ∑ τ ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1),
        aperiodicAutoCorr a τ * Complex.exp (-Complex.I * Real.pi * (u : ℂ) * (τ : ℂ)) := by
  rw [radiatedPower_eq_envelopePower, envelopePower_eq_sum_aperiodicAutoCorr]
  have hset : Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) =
      Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1) := by
    congr 1; ring
  rw [hset]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  congr 2
  push_cast
  ring

theorem isl_nonneg {N : ℕ} (a : Fin N → ℂ) : 0 ≤ isl a := by
  rw [isl_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem continuous_exp_fourier (k : ℤ) :
    Continuous (fun u : ℝ ↦ Complex.exp (-Complex.I * Real.pi * (u : ℂ) * (k : ℂ))) := by
  fun_prop

private theorem integral_exp_neg_I_pi_mul_int (k : ℤ) :
    (∫ u in (-1 : ℝ)..1, Complex.exp (-Complex.I * Real.pi * (u : ℂ) * (k : ℂ))) =
      if k = 0 then 2 else 0 := by
  split_ifs with hk
  · subst hk
    simp
    norm_num
  · set c : ℂ := -Complex.I * Real.pi * (k : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      exact mul_ne_zero (mul_ne_zero hI hpi) hkC
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (-Complex.I * Real.pi * (u : ℂ) * (k : ℂ))) u := by
      intro u _
      have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) u := by
        simpa using (hasDerivAt_id u).ofReal_comp
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c u := by
        simpa [mul_one] using h0.const_mul c
      have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (u : ℂ)) * c) u := h1.cexp
      have h3 : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (u : ℂ)) * c / c) u := h2.div_const c
      have h4 : Complex.exp (c * (u : ℂ)) * c / c =
          Complex.exp (-Complex.I * Real.pi * (u : ℂ) * (k : ℂ)) := by
        rw [mul_div_cancel_right₀ _ hc]
        dsimp [c]
        ring_nf
      rwa [h4] at h3
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ Complex.exp (-Complex.I * Real.pi * (u : ℂ) * (k : ℂ)))
        MeasureTheory.volume (-1 : ℝ) 1 :=
      (continuous_exp_fourier k).intervalIntegrable (-1 : ℝ) 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h_end : Complex.exp (c * ((1 : ℝ) : ℂ)) = Complex.exp (c * ((-1 : ℝ) : ℂ)) := by
      have h1 : c * ((1 : ℝ) : ℂ) = ((-Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
        dsimp [c]; push_cast; ring
      have h2 : c * ((-1 : ℝ) : ℂ) = ((Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
        dsimp [c]; push_cast; ring
      rw [h1, h2]
      apply Complex.ext
      · simp only [Complex.exp_ofReal_mul_I_re]
        have hneg : -Real.pi * (k : ℝ) = -(Real.pi * (k : ℝ)) := by ring
        rw [hneg, Real.cos_neg]
      · simp only [Complex.exp_ofReal_mul_I_im]
        have hneg : -Real.pi * (k : ℝ) = -(Real.pi * (k : ℝ)) := by ring
        have hcomm : Real.pi * (k : ℝ) = (k : ℝ) * Real.pi := mul_comm _ _
        rw [hneg, Real.sin_neg, hcomm, Real.sin_int_mul_pi, neg_zero]
    rw [h_end, sub_self]

/-- Average radiated power identity: for any length-$N$ ($N > 0$) complex sequence $\mathbf{a}$,
$\frac{1}{2} \int_{-1}^{1} y(u)\,du = \lVert \mathbf{a} \rVert^2$ (equal to $1$ for unit-energy
sequences, justifying the beamforming gain $N = \max y / \mathrm{avg}\, y$ and power-spectrum
variance around mean $1$). -/
theorem half_integral_radiatedPower_eq_sequenceEnergy {N : ℕ} (hN : 0 < N) (a : Fin N → ℂ) :
    (1 / 2 : ℝ) * (∫ u in (-1 : ℝ)..1, radiatedPower a u) = sequenceEnergy a := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    radiatedPower_eq_sum_aperiodicAutoCorr]
  rw [intervalIntegral.integral_finsetSum]
  · have h0_mem : (0 : ℤ) ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1) := by
      rw [Finset.mem_Icc]; omega
    have hsum :
        (∑ τ ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1),
          ∫ u in (-1 : ℝ)..1,
            aperiodicAutoCorr a τ * Complex.exp (-Complex.I * Real.pi * (u : ℂ) * (τ : ℂ))) =
        aperiodicAutoCorr a 0 * 2 := by
      rw [Finset.sum_eq_single (0 : ℤ)]
      · rw [intervalIntegral.integral_const_mul, integral_exp_neg_I_pi_mul_int]
        simp
      · intro τ _ hτ
        rw [intervalIntegral.integral_const_mul, integral_exp_neg_I_pi_mul_int]
        simp [hτ]
      · intro hnot
        exact False.elim (hnot h0_mem)
    rw [hsum, aperiodicAutoCorr_zero_eq_sequenceEnergy]
    ring
  · intro τ _
    exact ((continuous_exp_fourier τ).const_mul _).intervalIntegrable (-1 : ℝ) 1

private theorem radiatedPower_sub_one_eq_sum_erase_zero {N : ℕ} (hN : 0 < N) {a : Fin N → ℂ}
    (ha : sequenceEnergy a = 1) (u : ℝ) :
    ((radiatedPower a u - 1 : ℝ) : ℂ) =
      ∑ τ ∈ (Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)).erase 0,
        aperiodicAutoCorr a τ * Complex.exp (-Complex.I * Real.pi * (u : ℂ) * (τ : ℂ)) := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1) := by
    rw [Finset.mem_Icc]; omega
  rw [Complex.ofReal_sub, Complex.ofReal_one, radiatedPower_eq_sum_aperiodicAutoCorr a u,
    ← Finset.add_sum_erase _ _ h0_mem, aperiodicAutoCorr_zero_of_sequenceEnergy_eq_one ha]
  simp

/-- Double-sum autocorrelation expansion of the $L^2$ power-spectrum variance over $[-1, 1]$ for a
unit-energy sequence $\mathbf{a}$ (first step of Eq. (6)). -/
theorem half_integral_radiatedPower_sub_one_sq_eq_double_sum {N : ℕ} (hN : 0 < N)
    {a : Fin N → ℂ} (ha : sequenceEnergy a = 1) :
    (((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, (radiatedPower a u - 1) ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) *
        ∑ τ₁ ∈ (Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)).erase 0,
          ∑ τ₂ ∈ (Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)).erase 0,
            aperiodicAutoCorr a τ₁ * starRingEnd ℂ (aperiodicAutoCorr a τ₂) *
              ∫ u in (-1 : ℝ)..1,
                Complex.exp (-Complex.I * Real.pi * (u : ℂ) * ((τ₁ - τ₂ : ℤ) : ℂ)) := by
  let S : Finset ℤ := (Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)).erase 0
  have hpoint : ∀ u : ℝ,
      (((radiatedPower a u - 1) ^ 2 : ℝ) : ℂ) =
        ∑ τ₁ ∈ S, ∑ τ₂ ∈ S,
          aperiodicAutoCorr a τ₁ * starRingEnd ℂ (aperiodicAutoCorr a τ₂) *
            Complex.exp (-Complex.I * Real.pi * (u : ℂ) * ((τ₁ - τ₂ : ℤ) : ℂ)) := by
    intro u
    have hreal_conj :
        (((radiatedPower a u - 1) ^ 2 : ℝ) : ℂ) =
          ((radiatedPower a u - 1 : ℝ) : ℂ) *
            starRingEnd ℂ ((radiatedPower a u - 1 : ℝ) : ℂ) := by
      rw [Complex.conj_ofReal, ← sq, Complex.ofReal_pow]
    rw [hreal_conj, radiatedPower_sub_one_eq_sum_erase_zero hN ha u, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    have hexp_conj :
        starRingEnd ℂ (Complex.exp (-Complex.I * Real.pi * (u : ℂ) * (τ₂ : ℂ))) =
          Complex.exp (Complex.I * Real.pi * (u : ℂ) * (τ₂ : ℂ)) := by
      rw [← Complex.exp_conj]
      congr 1
      have h1 : -Complex.I * (Real.pi : ℂ) * (u : ℂ) * (τ₂ : ℂ) =
          -Complex.I * ((Real.pi * u * (τ₂ : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
      push_cast; ring
    rw [map_mul, hexp_conj]
    calc
      aperiodicAutoCorr a τ₁ * Complex.exp (-Complex.I * Real.pi * (u : ℂ) * (τ₁ : ℂ)) *
          (starRingEnd ℂ (aperiodicAutoCorr a τ₂) *
            Complex.exp (Complex.I * Real.pi * (u : ℂ) * (τ₂ : ℂ))) =
        aperiodicAutoCorr a τ₁ * starRingEnd ℂ (aperiodicAutoCorr a τ₂) *
          (Complex.exp (-Complex.I * Real.pi * (u : ℂ) * (τ₁ : ℂ)) *
            Complex.exp (Complex.I * Real.pi * (u : ℂ) * (τ₂ : ℂ))) := by ring
      _ = aperiodicAutoCorr a τ₁ * starRingEnd ℂ (aperiodicAutoCorr a τ₂) *
          Complex.exp (-Complex.I * Real.pi * (u : ℂ) * ((τ₁ - τ₂ : ℤ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 2; push_cast; ring
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, hpoint]
  congr 1
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
      exact intervalIntegral.integral_const_mul _ _
    · intro τ₂ _
      exact ((continuous_exp_fourier (τ₁ - τ₂)).const_mul _).intervalIntegrable (-1 : ℝ) 1
  · intro τ₁ _
    refine Continuous.intervalIntegrable ?_ (-1 : ℝ) 1
    fun_prop

/-- Parseval identity for the radiated power spectrum (Eq. (6)): for a unit-energy sequence
$\mathbf{a}$ of length $N > 0$, the $L^2$ variance $\frac{1}{2} \int_{-1}^{1} (y(u) - 1)^2 \, du$
equals the integrated sidelobe level $\mathrm{ISL}_a$. -/
theorem half_integral_radiatedPower_sub_one_sq_eq_isl {N : ℕ} (hN : 0 < N)
    {a : Fin N → ℂ} (ha : sequenceEnergy a = 1) :
    (1 / 2 : ℝ) * (∫ u in (-1 : ℝ)..1, (radiatedPower a u - 1) ^ 2) = isl a := by
  apply Complex.ofReal_injective
  rw [half_integral_radiatedPower_sub_one_sq_eq_double_sum hN ha]
  let S : Finset ℤ := (Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)).erase 0
  have hsum :
      (∑ τ₁ ∈ S, ∑ τ₂ ∈ S,
        aperiodicAutoCorr a τ₁ * starRingEnd ℂ (aperiodicAutoCorr a τ₂) *
          ∫ u in (-1 : ℝ)..1,
            Complex.exp (-Complex.I * Real.pi * (u : ℂ) * ((τ₁ - τ₂ : ℤ) : ℂ))) =
      ∑ τ ∈ S, (‖aperiodicAutoCorr a τ‖ ^ 2 : ℂ) * 2 := by
    refine Finset.sum_congr rfl fun τ₁ hτ₁ ↦ ?_
    rw [Finset.sum_eq_single τ₁]
    · rw [integral_exp_neg_I_pi_mul_int]
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro τ₂ _ hne
      rw [integral_exp_neg_I_pi_mul_int]
      have hsub_ne : τ₁ - τ₂ ≠ 0 := sub_ne_zero.mpr hne.symm
      simp [hsub_ne]
    · intro hnot
      exact False.elim (hnot hτ₁)
  change (1 / 2 : ℂ) * _ = (isl a : ℂ)
  rw [hsum, ← Finset.sum_mul, isl_def, Complex.ofReal_sum]
  simp only [Complex.ofReal_pow]
  ring

/-! ### Mow Sequence Properties and Figure 1(b) Benchmark -/

@[simp, grind =]
theorem mowC_of_even {s : ℕ} (hs : Even s) : mowC s = 1 / 2 := by
  simp [mowC_def, hs]

@[simp, grind =]
theorem mowC_of_odd {s : ℕ} (hs : Odd s) : mowC s = 1 := by
  simp [mowC_def, Nat.not_even_iff_odd.mpr hs]

theorem MowSequence.s_pos {s m : ℕ} (M : MowSequence s m) : 0 < s :=
  Nat.pos_of_ne_zero M.hs_squarefree.ne_zero

theorem MowSequence.length_pos {s m : ℕ} (M : MowSequence s m) : 0 < s * m ^ 2 :=
  Nat.mul_pos M.s_pos (pow_pos M.hm_pos 2)

/-- Whenever $s > 1$, the coprimality condition $\gcd(\alpha(l), s) = 1$ with
$1 \le \alpha(l) \le s$ forces $\alpha(l) \in \{1, \dots, s - 1\}$. -/
theorem MowSequence.α_lt_s_of_one_lt {s m : ℕ} (M : MowSequence s m) (hs : 1 < s) (l : Fin m) :
    M.α l < s := by
  rcases lt_or_eq_of_le (M.hα_le l) with hlt | heq
  · exact hlt
  · have hcop : Nat.Coprime (M.α l) s := M.hα_coprime l
    rw [heq, Nat.coprime_self] at hcop
    omega

theorem isConstantModulus_mowSeq {s m : ℕ} (M : MowSequence s m) :
    IsConstantModulus (mowSeq M) := by
  rw [isConstantModulus_def]
  intro n
  rw [mowSeq_def, norm_mul, norm_omegaNExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]

@[simp, grind =]
theorem sequenceEnergy_mowSeq {s m : ℕ} (M : MowSequence s m) :
    sequenceEnergy (mowSeq M) = 1 :=
  (isConstantModulus_mowSeq M).sequenceEnergy_eq_one M.length_pos

/-- Concrete Mow sequence for the length-$50$ ($s = 2, m = 5$) omnidirectional beamforming
benchmark in Section II-B (Figure 1(b)): $c(2) = 1/2$, $\alpha(l) = 1$,
$\beta(l) = l + 5 \equiv l - 25 \pmod{10}$, and $f_l(0) = -9.5 l$. -/
def fig1MowSequence : MowSequence 2 5 where
  hs_squarefree := Nat.prime_two.squarefree
  hm_pos := by decide
  α := fun _ ↦ 1
  hα_pos := fun _ ↦ le_rfl
  hα_le := fun _ ↦ by decide
  hα_coprime := fun _ ↦ Nat.coprime_one_left 2
  β := fun l ↦ l.1 + 5
  hβ_lt := fun l ↦ by omega
  hβ_perm := by
    have hfun : (fun l : Fin 5 ↦ (⟨(l.1 + 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = id := by
      ext l
      simp [Nat.add_mod_right, Nat.mod_eq_of_lt l.2]
    rw [hfun]
    exact Function.bijective_id
  f₀ := fun l ↦ (-19 / 2 : ℚ) * (l.1 : ℚ)

/-- The canonical $\mathbb{Z}_{10}$ representative $\beta(l) = l + 5$ of `fig1MowSequence` is
congruent modulo $s m = 10$ to the paper's $\beta(l) = l - 25$. -/
theorem realModEq_fig1MowSequence_beta (l : Fin 5) :
    RealModEq 10 (fig1MowSequence.β l : ℝ) ((l.1 : ℝ) - 25) := by
  rw [realModEq_def]
  refine ⟨3, ?_⟩
  change ((l.1 + 5 : ℕ) : ℝ) - ((l.1 : ℝ) - 25) = (3 : ℤ) * 10
  push_cast
  ring

theorem sequenceEnergy_fig1MowSequence : sequenceEnergy (mowSeq fig1MowSequence) = 1 :=
  sequenceEnergy_mowSeq fig1MowSequence

end Papers.arxiv_2404_16327
