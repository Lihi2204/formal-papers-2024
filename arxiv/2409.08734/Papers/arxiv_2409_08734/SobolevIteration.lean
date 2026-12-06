module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Stefan Kindermann, Elena
   Resmerita, Luminita Vese, "Applications of multiscale hierarchical decomposition to blind
   deconvolution", arXiv:2409.08734, https://arxiv.org/abs/2409.08734. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08734.SobolevMHDM

import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Sobolev-Regularized MHDM Iterations, Mean Constraints, and Convergence

This module formalizes the second half of Section 3 (`lines 371–457`) of Wolf, Kindermann,
Resmerita, and Vese, *Applications of multiscale hierarchical decomposition to blind deconvolution*
(`arXiv:2409.08734`), together with the Sobolev specializations of Theorems 2.1 and 2.2 and a
concrete non-zero 2D band-limited joint witness, under standard Lean axioms.

## Main declarations

* `sobolev_step_conj_symm`, `sobolevWeightU`, `sobolevWeightK`, `exists_real_sobolev_mhdmSequence`:
  frequency conjugation symmetry (Lemma 3.6) and existence of real-valued Sobolev MHDM sequences
  via half-plane Hermitian extension with positive semi-definite kernels $K_n$ and repaired
  cumulative invariant $\overline{\hat f}\hat U_n \in [0, \infty)$,
  $(\overline{\hat f}\hat U_n)\hat K_n \le |\hat f|^2$ (repaired Lemma 3.7).
* `sobolev_step_phase_psi_invariance`, `meanImageConstraint`, `meanKernelConstraint`,
  `fourier_zero_eq_integral`, `ae_eq_of_eq_on_compl_singleton`: unit-phase $\psi$-gauge invariance
  and Fourier behavior of mean constraints $S_1, S_2$.
* `sobolev_mhdm_noiseFree_convergence`, `sobolev_mhdm_noisy_convergence`,
  `exists_nontrivial_sobolev_mhdm_witness`: specialization of the noise-free and noisy residual
  convergence theorems to Bessel Sobolev regularizers and a concrete non-zero 2D band-limited
  joint witness.

## Source correspondence

* Section 3, Lemma 3.6 & repaired Lemma 3.7: `sobolev_step_conj_symm`,
  `sobolevWeightU`, `sobolevWeightK`, `exists_real_sobolev_mhdmSequence`.
* Section 3, Remark on $\psi$ & eq. `(3.16)`: `sobolev_step_phase_psi_invariance`,
  `meanImageConstraint`, `meanKernelConstraint`, `fourier_zero_eq_integral`,
  `ae_eq_of_eq_on_compl_singleton`.
* Section 2, Theorems 2.1 & 2.2 (Sobolev specialization):
  `sobolev_mhdm_noiseFree_convergence`, `sobolev_mhdm_noisy_convergence`.

## Formalization Notes

* In Lemma 3.7(ii) (`arXiv:2409.08734v1`, Section 3, p. 10), the statement writes
  $\mathrm{sgn}(\hat u_{n+1}) = \mathrm{sgn}(\hat f)$ while its proof establishes the invariant on
  the cumulative iterate $\hat U_n$. Whenever $0 < |\hat f(x)| \le \sqrt{a_0(x)b_0(x)}$, the
  initial increment vanishes so $\mathrm{sgn}(\hat u_0(x)) = 0 \ne \mathrm{sgn}(\hat f(x))$.
  `exists_real_sobolev_mhdmSequence` formalizes the repaired cumulative invariant
  $(\overline{\hat f(x)}\hat U_n(x)).\mathrm{im} = 0$,
  $0 \le (\overline{\hat f(x)}\hat U_n(x)).\mathrm{re}$, and
  $(\overline{\hat f(x)}\hat U_n(x)).\mathrm{re} \cdot \hat K_n(x) \le |\hat f(x)|^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_08734

open Complex ComplexConjugate Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform Topology

private theorem fourier_lp_zero : (𝓕 (0 : ComplexImageL2) : ComplexImageL2) = 0 := by simp
private theorem fourier_lp_add (u v : ComplexImageL2) :
    (𝓕 (u + v) : ComplexImageL2) = (𝓕 u : ComplexImageL2) + (𝓕 v : ComplexImageL2) :=
  map_add (Lp.fourierTransformₗᵢ Plane ℂ) u v
private theorem fourier_fourierInv_lp (u : ComplexImageL2) :
    (𝓕 (𝓕⁻ u : ComplexImageL2) : ComplexImageL2) = u := by simp
private theorem fourierInv_fourier_lp (u : ComplexImageL2) :
    (𝓕⁻ (𝓕 u : ComplexImageL2) : ComplexImageL2) = u := by simp

private theorem realPart_fourierInv_fourier_ae {g : Plane → ℂ} (hg_lp : MemLp g 2 volume)
    (hg_herm : ∀ x, g x = star (g (-x))) :
    ⇑(𝓕 (complexifyL2 (realPartL2 (𝓕⁻ (hg_lp.toLp g)))) : ComplexImageL2) =ᵐ[volume] g := by
  have him : ∀ᵐ x ∂volume, ((𝓕⁻ (hg_lp.toLp g) : ComplexImageL2) x).im = 0 := by
    rw [fourierInv_ae_im_eq_zero_iff]
    have hneg := (Measure.measurePreserving_neg (volume : Measure Plane)).quasiMeasurePreserving
    filter_upwards [hg_lp.coeFn_toLp, hneg.ae_eq_comp hg_lp.coeFn_toLp] with ξ h1 h2
    dsimp only [Function.comp_def] at h2; rw [h1, h2]; exact hg_herm ξ
  rw [complexifyL2_realPartL2_of_ae_im_eq_zero him, fourier_fourierInv_lp]; exact hg_lp.coeFn_toLp

private theorem fourierInv_toLp_ae_eq {g : Plane → ℂ} (hg_lp : MemLp g 2 volume)
    (hg_int : Integrable g volume) : ⇑(𝓕⁻ (hg_lp.toLp g) : ComplexImageL2) =ᵐ[volume] 𝓕⁻ g := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure Plane)).quasiMeasurePreserving
  rw [fourierInv_eq_reflectL2_fourier]
  filter_upwards [coeFn_reflectL2 (𝓕 (hg_lp.toLp g) : ComplexImageL2),
    hneg.ae_eq_comp (hg_int.coeFn_fourier_toLp hg_lp)] with x h1 h2
  dsimp only [Function.comp_def] at h2
  exact (h1.trans h2).trans (Real.fourierInv_eq_fourier_neg _ x).symm

private theorem integrable_of_memLp_two_of_support_subset_closedBall {g : Plane → ℂ} {R : ℝ}
    (hg_lp : MemLp g 2 volume) (hg_supp : ∀ x, x ∉ Metric.closedBall 0 R → g x = 0) :
    Integrable g volume := by
  have hfin : volume (Metric.closedBall (0 : Plane) R) < ⊤ :=
    (ProperSpace.isCompact_closedBall (0 : Plane) R).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Plane) R)) := ⟨by simp [hfin]⟩
  have hon : IntegrableOn g (Metric.closedBall 0 R) volume :=
    (hg_lp.restrict (Metric.closedBall 0 R)).integrable (by norm_num)
  rw [← integrable_indicator_iff Metric.isClosed_closedBall.measurableSet] at hon
  refine hon.congr (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : Plane) R <;> simp [hx, hg_supp x]

private theorem besselWeight_rpow_ge_on_closedBall (t R : ℝ) {x : Plane}
    (hx : x ∈ Metric.closedBall 0 R) : min 1 ((1 + max R 0 ^ 2) ^ t) ≤ besselWeight x ^ t := by
  have h1 : 1 ≤ besselWeight x := one_le_besselWeight x
  have h2 : besselWeight x ≤ 1 + max R 0 ^ 2 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx; rw [besselWeight_apply]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (hx.trans (le_max_left R 0)) 2]
  by_cases ht : 0 ≤ t
  · exact (min_le_left _ _).trans (Real.one_le_rpow h1 ht)
  · push Not at ht
    exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (besselWeight_pos x) h2 ht.le)

private theorem memLp_and_integrable_of_weighted_bound {g fHat : Plane → ℂ} {t w₀ R C : ℝ}
    (hw₀ : 0 < w₀) (hC : 0 ≤ C) (hg_meas : Measurable g) (hfHat_lp : MemLp fHat 2 volume)
    (hg_supp : ∀ x, x ∉ Metric.closedBall 0 R → g x = 0)
    (hbound : ∀ x ∈ Metric.closedBall (0 : Plane) R,
      (w₀ * besselWeight x ^ t) * ‖g x‖ ^ 2 ≤ C * ‖fHat x‖ ^ 2) :
    MemLp g 2 volume ∧ Integrable g volume := by
  set c := min 1 ((1 + max R 0 ^ 2) ^ t)
  have hc : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) t)
  have hden : 0 < w₀ * c := mul_pos hw₀ hc; set K := Real.sqrt (C / (w₀ * c))
  have hpt : ∀ x : Plane, ‖g x‖ ≤ K * ‖fHat x‖ := by
    intro x; by_cases hx : x ∈ Metric.closedBall (0 : Plane) R
    · have hw_ge : w₀ * c ≤ w₀ * besselWeight x ^ t :=
        mul_le_mul_of_nonneg_left (besselWeight_rpow_ge_on_closedBall t R hx) hw₀.le
      have h2 : (w₀ * c) * ‖g x‖ ^ 2 ≤ C * ‖fHat x‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right hw_ge (sq_nonneg _)).trans (hbound x hx)
      have hsq : ‖g x‖ ^ 2 ≤ (K * ‖fHat x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hC hden.le), div_mul_eq_mul_div, le_div_iff₀' hden]
        exact h2
      nlinarith [norm_nonneg (g x),
        mul_nonneg (Real.sqrt_nonneg (C / (w₀ * c))) (norm_nonneg (fHat x))]
    · rw [hg_supp x hx, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg (C / (w₀ * c))) (norm_nonneg (fHat x))
  have hg_lp : MemLp g 2 volume :=
    (hfHat_lp.norm.const_mul K).mono' hg_meas.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hpt x)
  exact ⟨hg_lp, integrable_of_memLp_two_of_support_subset_closedBall hg_lp hg_supp⟩

/-! ### 1. Conjugation symmetry (Lemma 3.6) and real Sobolev MHDM sequences (Lemma 3.7) -/

/-- **Lemma 3.6 (`lemma:real_valued_step`)**: when $\hat f, \hat U_n, \hat K_n$ are
Hermitian-symmetric, $(u^*, k^*)$ minimizes the pointwise step objective at $x$ if and only if
$(\overline{u^*}, \overline{k^*})$ minimizes it at $-x$. -/
theorem sobolev_step_conj_symm {r s lamₙ muₙ : ℝ} {fHat UHat KHat : Plane → ℂ}
    (hfHat : ∀ x, fHat x = star (fHat (-x))) (hUHat : ∀ x, UHat x = star (UHat (-x)))
    (hKHat : ∀ x, KHat x = star (KHat (-x))) (x : Plane) (uStar kStar : ℂ) :
    IsPointwiseMin (lamₙ * besselWeight x ^ r) (muₙ * besselWeight x ^ s)
        (UHat x) (KHat x) (fHat x) uStar kStar ↔
      IsPointwiseMin (lamₙ * besselWeight (-x) ^ r) (muₙ * besselWeight (-x) ^ s)
        (UHat (-x)) (KHat (-x)) (fHat (-x)) (star uStar) (star kStar) := by
  have h1 : fHat (-x) = star (fHat x) := by rw [hfHat x, star_star]
  have h2 : UHat (-x) = star (UHat x) := by rw [hUHat x, star_star]
  have h3 : KHat (-x) = star (KHat x) := by rw [hKHat x, star_star]
  rw [besselWeight_neg, h1, h2, h3]; exact (isPointwiseMin_conj_iff _ _ _ _ _ _ _).symm

/-- Frequency-dependent image Sobolev penalty weight $a_n(x) = \lambda_n \Delta(x)^r$. -/
def sobolevWeightU (r : ℝ) (lam : ℕ → ℝ) (n : ℕ) (x : Plane) : ℝ := lam n * besselWeight x ^ r
theorem sobolevWeightU_def (r : ℝ) (lam : ℕ → ℝ) (n : ℕ) (x : Plane) :
    sobolevWeightU r lam n x = lam n * besselWeight x ^ r := by rfl
@[simp, grind =] theorem sobolevWeightU_apply (r : ℝ) (lam : ℕ → ℝ) (n : ℕ) (x : Plane) :
    sobolevWeightU r lam n x = lam n * besselWeight x ^ r := by rfl

/-- Frequency-dependent kernel Sobolev penalty weight $b_n(x) = \mu_n \Delta(x)^s$. -/
def sobolevWeightK (s : ℝ) (mu : ℕ → ℝ) (n : ℕ) (x : Plane) : ℝ := mu n * besselWeight x ^ s
theorem sobolevWeightK_def (s : ℝ) (mu : ℕ → ℝ) (n : ℕ) (x : Plane) :
    sobolevWeightK s mu n x = mu n * besselWeight x ^ s := by rfl
@[simp, grind =] theorem sobolevWeightK_apply (s : ℝ) (mu : ℕ → ℝ) (n : ℕ) (x : Plane) :
    sobolevWeightK s mu n x = mu n * besselWeight x ^ s := by rfl

private def sobolevUIncHat (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : Plane → ℂ) (n : ℕ) (x : Plane) : ℂ :=
  pStarSeq (sobolevWeightU r lam · x) (sobolevWeightK s mu · x) (fHat x) n
private def sobolevKIncHat (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : Plane → ℂ) (n : ℕ) (x : Plane) : ℂ :=
  ((qStarSeq (sobolevWeightU r lam · x) (sobolevWeightK s mu · x) (fHat x) n : ℝ) : ℂ)
private def sobolevUCumHat (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : Plane → ℂ) (n : ℕ) (x : Plane) : ℂ :=
  pCumSeq (sobolevWeightU r lam · x) (sobolevWeightK s mu · x) (fHat x) n
private def sobolevKCumHat (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : Plane → ℂ) (n : ℕ) (x : Plane) : ℂ :=
  ((qCumSeq (sobolevWeightU r lam · x) (sobolevWeightK s mu · x) (fHat x) n : ℝ) : ℂ)

private theorem sobolevWeightU_neg (r : ℝ) (lam : ℕ → ℝ) (m : ℕ) (x : Plane) :
    sobolevWeightU r lam m (-x) = sobolevWeightU r lam m x := by simp [sobolevWeightU]
private theorem sobolevWeightK_neg (s : ℝ) (mu : ℕ → ℝ) (m : ℕ) (x : Plane) :
    sobolevWeightK s mu m (-x) = sobolevWeightK s mu m x := by simp [sobolevWeightK]

private theorem sobolevUIncHat_hermitian {r s : ℝ} {lam mu : ℕ → ℝ} {fHat : Plane → ℂ}
    (hfHat_herm : ∀ x, fHat x = star (fHat (-x))) (n : ℕ) (x : Plane) :
    sobolevUIncHat r s lam mu fHat n x = star (sobolevUIncHat r s lam mu fHat n (-x)) := by
  have hfn : fHat (-x) = star (fHat x) := by rw [hfHat_herm x, star_star]
  simp only [sobolevUIncHat, sobolevWeightU_neg, sobolevWeightK_neg, hfn, pStarSeq_conj, star_star]

private theorem sobolevKIncHat_hermitian {r s : ℝ} {lam mu : ℕ → ℝ} {fHat : Plane → ℂ}
    (hfHat_herm : ∀ x, fHat x = star (fHat (-x))) (n : ℕ) (x : Plane) :
    sobolevKIncHat r s lam mu fHat n x = star (sobolevKIncHat r s lam mu fHat n (-x)) := by
  have hfn : fHat (-x) = star (fHat x) := by rw [hfHat_herm x, star_star]
  simp only [sobolevKIncHat, sobolevWeightU_neg, sobolevWeightK_neg, hfn, Complex.star_def,
    Complex.conj_ofReal]
  exact congrArg Complex.ofReal (qStarSeq_conj _ _ _ _).symm

private theorem sobolevUCumHat_eq_sum (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : Plane → ℂ)
    (n : ℕ) (x : Plane) : sobolevUCumHat r s lam mu fHat n x =
      ∑ i ∈ Finset.range (n + 1), sobolevUIncHat r s lam mu fHat i x := pCumSeq_eq_sum _ _ _ n

private theorem sobolevKCumHat_eq_sum (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : Plane → ℂ)
    (n : ℕ) (x : Plane) : sobolevKCumHat r s lam mu fHat n x =
      ∑ i ∈ Finset.range (n + 1), sobolevKIncHat r s lam mu fHat i x := by
  simp only [sobolevKCumHat, sobolevKIncHat, qCumSeq_eq_sum, Complex.ofReal_sum]

private theorem fourier_sum_ae_eq {n : ℕ} {u : ℕ → ImageL2} {g : ℕ → Plane → ℂ}
    (h : ∀ i, ⇑(𝓕 (complexifyL2 (u i)) : ComplexImageL2) =ᵐ[volume] g i) :
    ⇑(𝓕 (complexifyL2 (∑ i ∈ Finset.range (n + 1), u i)) : ComplexImageL2) =ᵐ[volume]
      fun ξ ↦ ∑ i ∈ Finset.range (n + 1), g i ξ := by
  induction n with
  | zero => simp only [zero_add, Finset.range_one, Finset.sum_singleton]; exact h 0
  | succ m ih =>
    have hadd := Lp.coeFn_add (𝓕 (complexifyL2 (∑ i ∈ Finset.range (m + 1), u i)) : ComplexImageL2)
      (𝓕 (complexifyL2 (u (m + 1))) : ComplexImageL2)
    simp only [Finset.sum_range_succ (n := m + 1)]
    rw [complexifyL2_add, fourier_lp_add]
    filter_upwards [hadd, ih, h (m + 1)] with ξ h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]

private theorem norm_pCumSeq_mul_qCumSeq_le {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (z : ℂ) (m : ℕ) : ‖pCumSeq a b z m‖ * qCumSeq a b z m ≤ ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · obtain ⟨_, _, _, _, him, hre, _, hprod⟩ := pointwiseIter_properties ha hb z m
    have hsp : star z * pCumSeq a b z m = (((star z * pCumSeq a b z m).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa using him)
    have hnorm : ‖z‖ * ‖pCumSeq a b z m‖ = (star z * pCumSeq a b z m).re := by
      have h1 : ‖star z * pCumSeq a b z m‖ = ‖z‖ * ‖pCumSeq a b z m‖ := by rw [norm_mul, norm_star]
      conv_lhs => rw [← h1, hsp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre]
    have hprod' : (star z * pCumSeq a b z m).re * qCumSeq a b z m ≤ ‖z‖ ^ 2 := by
      have hp1 := hprod.1; rw [hsp, ← Complex.ofReal_mul, Complex.ofReal_re] at hp1; exact hp1
    have hmul : ‖z‖ * (‖pCumSeq a b z m‖ * qCumSeq a b z m) ≤ ‖z‖ * ‖z‖ := by
      calc ‖z‖ * (‖pCumSeq a b z m‖ * qCumSeq a b z m)
          = (‖z‖ * ‖pCumSeq a b z m‖) * qCumSeq a b z m := by ring
        _ = (star z * pCumSeq a b z m).re * qCumSeq a b z m := by rw [hnorm]
        _ ≤ ‖z‖ ^ 2 := hprod'
        _ = ‖z‖ * ‖z‖ := sq _
    exact le_of_mul_le_mul_left hmul (norm_pos_iff.mpr hz)

private theorem norm_pStarSeq_qStarSeq_le {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (z : ℂ) (n : ℕ) : a n * ‖pStarSeq a b z n‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 ∧
      b n * ‖(qStarSeq a b z n : ℂ)‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
  have hmin := (pointwiseIter_properties ha hb z n).1
  cases n with
  | zero =>
    simp only [↓reduceIte, isPointwiseMin_def] at hmin
    have h0 := hmin 0 0
    simp only [pointwiseObj_def, add_zero, zero_sub, norm_neg, norm_zero, sq, mul_zero] at h0
    have hnn1 : 0 ≤ ‖(pStarSeq a b z 0 + 0) * ((qStarSeq a b z 0 : ℂ) + 0) - z‖ *
        ‖(pStarSeq a b z 0 + 0) * ((qStarSeq a b z 0 : ℂ) + 0) - z‖ := mul_self_nonneg _
    have hnn2 : 0 ≤ b 0 * (‖(qStarSeq a b z 0 : ℂ)‖ * ‖(qStarSeq a b z 0 : ℂ)‖) :=
      mul_nonneg (hb 0).le (mul_self_nonneg _)
    have hnn3 : 0 ≤ a 0 * (‖pStarSeq a b z 0‖ * ‖pStarSeq a b z 0‖) :=
      mul_nonneg (ha 0).le (mul_self_nonneg _)
    refine ⟨?_, ?_⟩ <;> (rw [sq]; nlinarith [mul_self_nonneg ‖z‖])
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, isPointwiseMin_def] at hmin
    have h0 := hmin 0 0
    simp only [pointwiseObj_def, zero_add, norm_zero, sq, mul_zero, add_zero,
      Nat.add_sub_cancel] at h0
    have hq_nn := (pointwiseIter_properties ha hb z m).2.2.1
    have hres_bound : ‖pCumSeq a b z m * (qCumSeq a b z m : ℂ) - z‖ ≤ 2 * ‖z‖ := by
      calc ‖pCumSeq a b z m * (qCumSeq a b z m : ℂ) - z‖
          ≤ ‖pCumSeq a b z m * (qCumSeq a b z m : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ = ‖pCumSeq a b z m‖ * qCumSeq a b z m + ‖z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_nn]
        _ ≤ ‖z‖ + ‖z‖ := add_le_add_left (norm_pCumSeq_mul_qCumSeq_le ha hb z m) _
        _ = 2 * ‖z‖ := by ring
    have hres_sq : ‖pCumSeq a b z m * (qCumSeq a b z m : ℂ) - z‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hres_bound 2).trans_eq (by ring)
    have hnn1 : 0 ≤ ‖(pStarSeq a b z (m + 1) + pCumSeq a b z m) *
        ((qStarSeq a b z (m + 1) : ℂ) + (qCumSeq a b z m : ℂ)) - z‖ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ b (m + 1) * ‖(qStarSeq a b z (m + 1) : ℂ)‖ ^ 2 :=
      mul_nonneg (hb (m + 1)).le (sq_nonneg _)
    have hnn3 : 0 ≤ a (m + 1) * ‖pStarSeq a b z (m + 1)‖ ^ 2 :=
      mul_nonneg (ha (m + 1)).le (sq_nonneg _)
    rw [sq] at hres_sq hnn1 hnn2 hnn3
    refine ⟨?_, ?_⟩ <;> (rw [sq]; linarith)

private theorem memLp_and_integrable_sobolevIncHat {r s R : ℝ} {lam mu : ℕ → ℝ}
    (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu n) {fHat : Plane → ℂ}
    (hfHat_meas : Measurable fHat) (hfHat_lp : MemLp fHat 2 volume)
    (hfHat_supp : ∀ x, x ∉ Metric.closedBall 0 R → fHat x = 0) (n : ℕ) :
    MemLp (sobolevUIncHat r s lam mu fHat n) 2 volume ∧
      Integrable (sobolevUIncHat r s lam mu fHat n) volume ∧
      MemLp (sobolevKIncHat r s lam mu fHat n) 2 volume ∧
      Integrable (sobolevKIncHat r s lam mu fHat n) volume := by
  have ha_pos : ∀ m x, 0 < sobolevWeightU r lam m x := fun m x ↦
    mul_pos (hlam m) (Real.rpow_pos_of_pos (besselWeight_pos x) r)
  have hb_pos : ∀ m x, 0 < sobolevWeightK s mu m x := fun m x ↦
    mul_pos (hmu m) (Real.rpow_pos_of_pos (besselWeight_pos x) s)
  have hmeas_seqs := measurable_pointwiseSeqs
    (a := fun m x ↦ sobolevWeightU r lam m x) (b := fun m x ↦ sobolevWeightK s mu m x)
    (fun _ ↦ measurable_const.mul (measurable_besselWeight.pow_const r))
    (fun _ ↦ measurable_const.mul (measurable_besselWeight.pow_const s)) hfHat_meas n
  obtain ⟨hu_lp, hu_int⟩ := memLp_and_integrable_of_weighted_bound (hlam n) (by norm_num)
    hmeas_seqs.2.2.1 hfHat_lp (fun x hx ↦ by rw [hfHat_supp x hx, pStarSeq_at_zero])
    (fun x _ ↦ (norm_pStarSeq_qStarSeq_le (fun m ↦ ha_pos m x)
      (fun m ↦ hb_pos m x) (fHat x) n).1)
  obtain ⟨hk_lp, hk_int⟩ := memLp_and_integrable_of_weighted_bound (hmu n) (by norm_num)
    (Complex.continuous_ofReal.measurable.comp hmeas_seqs.2.2.2) hfHat_lp (fun x hx ↦ by
      change ((qStarSeq _ _ (fHat x) n : ℝ) : ℂ) = 0
      rw [hfHat_supp x hx, qStarSeq_at_zero _ _ (fun m ↦ ha_pos m x), Complex.ofReal_zero])
    (fun x _ ↦ (norm_pStarSeq_qStarSeq_le (fun m ↦ ha_pos m x)
      (fun m ↦ hb_pos m x) (fHat x) n).2)
  exact ⟨hu_lp, hu_int, hk_lp, hk_int⟩

/-- **Repaired Lemma 3.7 (`lemma:existene_real_solutions`)**: for any band-limited real image
$f \in L^2(\mathbb{R}^2)$ with Hermitian-symmetric spectrum $\hat f$ supported in
$\overline{B(0, R)}$, $r, s \ge 0$, and positive sequences $(\lambda_n), (\mu_n)$, there exist
real-valued iterate sequences $(u_n, k_n, U_n, K_n)$ solving the Sobolev MHDM hierarchy such that:
1. $K_n$ has non-negative real Fourier transform $\hat K_n$ and a continuous, real-valued, even,
   positive semi-definite inverse Fourier representative for every $n \in \mathbb{N}$;
2. the cumulative image spectrum $\hat U_n$ satisfies the repaired phase-alignment and energy
   bounds $(\overline{\hat f(x)}\hat U_n(x)).\mathrm{im} = 0$,
   $0 \le (\overline{\hat f(x)}\hat U_n(x)).\mathrm{re}$, and
   $(\overline{\hat f(x)}\hat U_n(x)).\mathrm{re} \cdot (\hat K_n(x)).\mathrm{re} \le
   \|\hat f(x)\|^2$ for all $x \in \mathbb{R}^2$. -/
theorem exists_real_sobolev_mhdmSequence {r s R : ℝ} {lam mu : ℕ → ℝ}
    (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu n) {f : ImageL2} {fHat : Plane → ℂ}
    (hfHat_meas : Measurable fHat)
    (hfHat_eq : ⇑(𝓕 (complexifyL2 f) : ComplexImageL2) =ᵐ[volume] fHat)
    (hfHat_herm : ∀ x, fHat x = star (fHat (-x)))
    (hfHat_supp : ∀ x, x ∉ Metric.closedBall 0 R → fHat x = 0) :
    ∃ (u k U K : ℕ → ImageL2) (KCont : ℕ → Plane → ℂ),
      IsMHDMSequence unconstrainedFidelity (besselSobolevNormSq r) (besselSobolevNormSq s)
        lam mu (f : Plane → ℝ) u k U K ∧
      (∀ n, Continuous (KCont n) ∧ IsPosSemidefFun (KCont n) ∧
        (∀ x, (KCont n x).im = 0) ∧ Function.Even (KCont n) ∧
        ((K n : Plane → ℝ) =ᵐ[volume] fun x ↦ (KCont n x).re)) ∧ (∀ n x,
        ((𝓕 (complexifyL2 (K n)) : ComplexImageL2) =ᵐ[volume] fun ξ ↦
          ((qCumSeq (sobolevWeightU r lam · ξ) (sobolevWeightK s mu · ξ)
            (fHat ξ) n : ℝ) : ℂ)) ∧ (star (fHat x) *
          pCumSeq (sobolevWeightU r lam · x) (sobolevWeightK s mu · x) (fHat x) n).im = 0 ∧
        0 ≤ (star (fHat x) *
          pCumSeq (sobolevWeightU r lam · x) (sobolevWeightK s mu · x) (fHat x) n).re ∧
        (star (fHat x) *
          pCumSeq (sobolevWeightU r lam · x) (sobolevWeightK s mu · x) (fHat x) n).re *
          qCumSeq (sobolevWeightU r lam · x) (sobolevWeightK s mu · x) (fHat x) n ≤
          ‖fHat x‖ ^ 2) := by
  have hfHat_lp : MemLp fHat 2 volume :=
    (Lp.memLp (𝓕 (complexifyL2 f) : ComplexImageL2)).ae_eq hfHat_eq
  have hmem : ∀ n, MemLp (sobolevUIncHat r s lam mu fHat n) 2 volume ∧
      Integrable (sobolevUIncHat r s lam mu fHat n) volume ∧
      MemLp (sobolevKIncHat r s lam mu fHat n) 2 volume ∧
      Integrable (sobolevKIncHat r s lam mu fHat n) volume :=
    fun n ↦ memLp_and_integrable_sobolevIncHat hlam hmu hfHat_meas hfHat_lp hfHat_supp n
  let u : ℕ → ImageL2 := fun n ↦
    realPartL2 (𝓕⁻ ((hmem n).1.toLp (sobolevUIncHat r s lam mu fHat n)))
  let k : ℕ → ImageL2 := fun n ↦
    realPartL2 (𝓕⁻ ((hmem n).2.2.1.toLp (sobolevKIncHat r s lam mu fHat n)))
  let U : ℕ → ImageL2 := fun n ↦ ∑ i ∈ Finset.range (n + 1), u i
  let K : ℕ → ImageL2 := fun n ↦ ∑ i ∈ Finset.range (n + 1), k i
  let KCont : ℕ → Plane → ℂ := fun n ↦ 𝓕⁻ (sobolevKCumHat r s lam mu fHat n)
  have hFu_inc : ∀ n,
      ⇑(𝓕 (complexifyL2 (u n)) : ComplexImageL2) =ᵐ[volume] sobolevUIncHat r s lam mu fHat n :=
    fun n ↦ realPart_fourierInv_fourier_ae (hmem n).1 (sobolevUIncHat_hermitian hfHat_herm n)
  have hFk_inc : ∀ n,
      ⇑(𝓕 (complexifyL2 (k n)) : ComplexImageL2) =ᵐ[volume] sobolevKIncHat r s lam mu fHat n :=
    fun n ↦ realPart_fourierInv_fourier_ae (hmem n).2.2.1 (sobolevKIncHat_hermitian hfHat_herm n)
  have hFU_cum : ∀ n,
      ⇑(𝓕 (complexifyL2 (U n)) : ComplexImageL2) =ᵐ[volume] sobolevUCumHat r s lam mu fHat n :=
    fun n ↦ (fourier_sum_ae_eq hFu_inc).trans
      (.of_forall fun ξ ↦ (sobolevUCumHat_eq_sum r s lam mu fHat n ξ).symm)
  have hFK_cum : ∀ n,
      ⇑(𝓕 (complexifyL2 (K n)) : ComplexImageL2) =ᵐ[volume] sobolevKCumHat r s lam mu fHat n :=
    fun n ↦ (fourier_sum_ae_eq hFk_inc).trans
      (.of_forall fun ξ ↦ (sobolevKCumHat_eq_sum r s lam mu fHat n ξ).symm)
  have ha_pos : ∀ m x, 0 < sobolevWeightU r lam m x := fun m x ↦
    mul_pos (hlam m) (Real.rpow_pos_of_pos (besselWeight_pos x) r)
  have hb_pos : ∀ m x, 0 < sobolevWeightK s mu m x := fun m x ↦
    mul_pos (hmu m) (Real.rpow_pos_of_pos (besselWeight_pos x) s)
  have hInit : IsMHDMInitialMin unconstrainedFidelity (besselSobolevNormSq r)
      (besselSobolevNormSq s) (lam 0) (mu 0) (f : Plane → ℝ) (u 0) (k 0) := by
    rw [isMHDMInitialMin_iff]; intro u' k'; rw [← mhdmStepObj_zero, ← mhdmStepObj_zero,
      mhdmStepObj_eq_fourier_lintegral (hlam 0).le (hmu 0).le,
      mhdmStepObj_eq_fourier_lintegral (hlam 0).le (hmu 0).le]
    refine lintegral_mono_ae ?_
    filter_upwards [hfHat_eq, hFu_inc 0, hFk_inc 0,
      Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with ξ hfz hFu0 hFk0 h0
    rw [hfz, hFu0, hFk0, complexifyL2_zero, fourier_lp_zero, h0, Pi.zero_apply]
    apply ENNReal.ofReal_le_ofReal
    have hpt := (pointwiseIter_properties (fun m ↦ ha_pos m ξ) (fun m ↦ hb_pos m ξ)
      (fHat ξ) 0).1
    simp only [↓reduceIte, isPointwiseMin_def] at hpt; exact hpt _ _
  have hStep : ∀ n, IsMHDMStepMin unconstrainedFidelity (besselSobolevNormSq r)
      (besselSobolevNormSq s) (lam (n + 1)) (mu (n + 1)) (f : Plane → ℝ)
      (U n) (K n) (u (n + 1)) (k (n + 1)) := by
    intro n; rw [isMHDMStepMin_iff]; intro u' k'
    rw [mhdmStepObj_eq_fourier_lintegral (hlam (n + 1)).le (hmu (n + 1)).le,
      mhdmStepObj_eq_fourier_lintegral (hlam (n + 1)).le (hmu (n + 1)).le]
    refine lintegral_mono_ae ?_
    filter_upwards [hfHat_eq, hFU_cum n, hFK_cum n, hFu_inc (n + 1), hFk_inc (n + 1)]
      with ξ hfz hFU hFK hFu hFk
    rw [hfz, hFU, hFK, hFu, hFk]
    apply ENNReal.ofReal_le_ofReal
    have hpt := (pointwiseIter_properties (fun m ↦ ha_pos m ξ) (fun m ↦ hb_pos m ξ)
      (fHat ξ) (n + 1)).1
    simp only [Nat.succ_ne_zero, ↓reduceIte, isPointwiseMin_def] at hpt; exact hpt _ _
  refine ⟨u, k, U, K, KCont,
    (isMHDMSequence_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl, hInit, hStep⟩, ?_, ?_⟩
  · intro n
    have hK_eq : sobolevKCumHat r s lam mu fHat n =
        ∑ i ∈ Finset.range (n + 1), sobolevKIncHat r s lam mu fHat i := by
      ext x; rw [Finset.sum_apply]; exact sobolevKCumHat_eq_sum r s lam mu fHat n x
    have hK_int : Integrable (sobolevKCumHat r s lam mu fHat n) volume := by
      rw [hK_eq]; clear hK_eq
      induction n with
      | zero => simp [(hmem 0).2.2.2]
      | succ m ih => rw [Finset.sum_range_succ]; exact ih.add (hmem (m + 1)).2.2.2
    have hK_lp : MemLp (sobolevKCumHat r s lam mu fHat n) 2 volume := by
      rw [hK_eq]; clear hK_eq hK_int
      induction n with
      | zero => simp [(hmem 0).2.2.1]
      | succ m ih => rw [Finset.sum_range_succ]; exact ih.add (hmem (m + 1)).2.2.1
    have hK_nonneg : ∀ᵐ ξ ∂volume, (sobolevKCumHat r s lam mu fHat n ξ).im = 0 ∧
          0 ≤ (sobolevKCumHat r s lam mu fHat n ξ).re :=
      .of_forall fun ξ ↦ ⟨Complex.ofReal_im _,
        (pointwiseIter_properties (fun m ↦ ha_pos m ξ) (fun m ↦ hb_pos m ξ) (fHat ξ) n).2.2.1⟩
    have hK_even : ∀ᵐ ξ ∂volume,
        sobolevKCumHat r s lam mu fHat n (-ξ) = sobolevKCumHat r s lam mu fHat n ξ :=
      .of_forall fun ξ ↦ by
        have hfn : fHat (-ξ) = star (fHat ξ) := by rw [hfHat_herm ξ, star_star]
        simp only [sobolevKCumHat, sobolevWeightU_neg, sobolevWeightK_neg, hfn, qCumSeq_conj]
    obtain ⟨hcont, hpsd, him, heven_k, -⟩ :=
      fourierInv_real_even_and_isPosSemidefFun_of_ae_nonneg_even hK_int hK_nonneg hK_even
    have hae_K : ((K n : Plane → ℝ)) =ᵐ[volume] fun x ↦ (KCont n x).re := by
      have hFK_lp : (𝓕 (complexifyL2 (K n)) : ComplexImageL2) =
          hK_lp.toLp (sobolevKCumHat r s lam mu fHat n) :=
        Lp.ext ((hFK_cum n).trans hK_lp.coeFn_toLp.symm)
      have h1 : complexifyL2 (K n) = 𝓕⁻ (hK_lp.toLp (sobolevKCumHat r s lam mu fHat n)) := by
        rw [← hFK_lp]; exact (fourierInv_fourier_lp _).symm
      filter_upwards [coeFn_complexifyL2 (K n),
        (by rw [h1]; exact fourierInv_toLp_ae_eq hK_lp hK_int :
          ⇑(complexifyL2 (K n)) =ᵐ[volume] KCont n)] with x h1' h2'
      exact congrArg Complex.re (h1'.symm.trans h2')
    exact ⟨hcont, hpsd, him, heven_k, hae_K⟩
  · intro n x
    obtain ⟨_, _, _, _, him, hre, _, hprod⟩ :=
      pointwiseIter_properties (fun m ↦ ha_pos m x) (fun m ↦ hb_pos m x) (fHat x) n
    have hsp : star (fHat x) *
        pCumSeq (sobolevWeightU r lam · x) (sobolevWeightK s mu · x) (fHat x) n =
        (((star (fHat x) * pCumSeq (sobolevWeightU r lam · x)
          (sobolevWeightK s mu · x) (fHat x) n).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa using him)
    rw [hsp, ← Complex.ofReal_mul, Complex.ofReal_re] at hprod
    exact ⟨hFK_cum n, him, hre, hprod.1⟩

/-! ### 2. Unit-phase $\psi$-gauge invariance and mean-constraint sets $S_1, S_2$ -/

/-- **Remark on phase $\psi$ (`lines 439–442`)**: replacing $(\hat u, \hat U_n, \hat k, \hat K_n)$
aligned with $(\mathrm{sgn}(\hat f), 1)$ by $(\mathrm{sgn}(\bar\psi\hat f)\hat u,
\mathrm{sgn}(\bar\psi\hat f)\hat U_n, \mathrm{sgn}(\psi)\hat k, \mathrm{sgn}(\psi)\hat K_n)$
for any non-vanishing phase $\psi : \mathbb{R}^2 \to \mathbb{C} \setminus \{0\}$ leaves the
Sobolev MHDM step objective invariant. -/
theorem sobolev_step_phase_psi_invariance {r s lamₙ muₙ : ℝ} (hlam : 0 ≤ lamₙ) (hmu : 0 ≤ muₙ)
    {f Uₙ Kₙ u k Uₙ_ψ Kₙ_ψ u_ψ k_ψ : ImageL2}
    {fHat ψ : Plane → ℂ} {UₙMag KₙMag uMag kMag : Plane → ℝ} (hψ : ∀ ξ, ψ ξ ≠ 0)
    (hfHat : ⇑(𝓕 (complexifyL2 f) : ComplexImageL2) =ᵐ[volume] fHat)
    (hUₙ : ⇑(𝓕 (complexifyL2 Uₙ) : ComplexImageL2) =ᵐ[volume]
      fun ξ ↦ complexSgn (fHat ξ) * (UₙMag ξ : ℂ))
    (hKₙ : ⇑(𝓕 (complexifyL2 Kₙ) : ComplexImageL2) =ᵐ[volume] fun ξ ↦ (KₙMag ξ : ℂ))
    (hu : ⇑(𝓕 (complexifyL2 u) : ComplexImageL2) =ᵐ[volume]
      fun ξ ↦ complexSgn (fHat ξ) * (uMag ξ : ℂ))
    (hk : ⇑(𝓕 (complexifyL2 k) : ComplexImageL2) =ᵐ[volume] fun ξ ↦ (kMag ξ : ℂ))
    (hUₙ_ψ : ⇑(𝓕 (complexifyL2 Uₙ_ψ) : ComplexImageL2) =ᵐ[volume]
      fun ξ ↦ complexSgn (star (ψ ξ) * fHat ξ) * (UₙMag ξ : ℂ))
    (hKₙ_ψ : ⇑(𝓕 (complexifyL2 Kₙ_ψ) : ComplexImageL2) =ᵐ[volume]
      fun ξ ↦ complexSgn (ψ ξ) * (KₙMag ξ : ℂ))
    (hu_ψ : ⇑(𝓕 (complexifyL2 u_ψ) : ComplexImageL2) =ᵐ[volume]
      fun ξ ↦ complexSgn (star (ψ ξ) * fHat ξ) * (uMag ξ : ℂ))
    (hk_ψ : ⇑(𝓕 (complexifyL2 k_ψ) : ComplexImageL2) =ᵐ[volume]
      fun ξ ↦ complexSgn (ψ ξ) * (kMag ξ : ℂ)) :
    mhdmStepObj unconstrainedFidelity (besselSobolevNormSq r) (besselSobolevNormSq s)
        lamₙ muₙ (f : Plane → ℝ) Uₙ_ψ Kₙ_ψ u_ψ k_ψ =
      mhdmStepObj unconstrainedFidelity (besselSobolevNormSq r) (besselSobolevNormSq s)
        lamₙ muₙ (f : Plane → ℝ) Uₙ Kₙ u k := by
  rw [mhdmStepObj_eq_fourier_lintegral hlam hmu, mhdmStepObj_eq_fourier_lintegral hlam hmu]
  refine lintegral_congr_ae ?_
  filter_upwards [hfHat, hUₙ, hKₙ, hu, hk, hUₙ_ψ, hKₙ_ψ, hu_ψ, hk_ψ]
    with ξ h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, pointwiseObj_phase_psi _ _ _ _ _ _ (hψ ξ) (fHat ξ)]

/-- Image mean-preservation constraint set
$S_1 = \{u \in L^2(\mathbb{R}^2) \cap L^1(\mathbb{R}^2) \mid \int_{\mathbb{R}^2} u =
\int_{\mathbb{R}^2} f\}$ (`eq:mean_constraints`). -/
def meanImageConstraint (f : Plane → ℝ) : Set ImageL2 :=
  {u : ImageL2 | Integrable (u : Plane → ℝ) volume ∧ ∫ x : Plane, (u : Plane → ℝ) x = ∫ x, f x}

theorem mem_meanImageConstraint_iff (f : Plane → ℝ) (u : ImageL2) :
    u ∈ meanImageConstraint f ↔
      Integrable (u : Plane → ℝ) volume ∧ ∫ x : Plane, (u : Plane → ℝ) x = ∫ x, f x := Iff.rfl

/-- Kernel unit-mass and non-negative-spectrum constraint set
$S_2 = \{k \in L^2(\mathbb{R}^2) \cap L^1(\mathbb{R}^2) \mid \int_{\mathbb{R}^2} k = 1,\;
\hat k \ge 0\}$ (`eq:mean_constraints`). -/
def meanKernelConstraint : Set ImageL2 :=
  {k : ImageL2 | Integrable (k : Plane → ℝ) volume ∧ (∫ x : Plane, (k : Plane → ℝ) x = 1) ∧
    ∀ᵐ ξ ∂volume, ((𝓕 (complexifyL2 k) : ComplexImageL2) ξ).im = 0 ∧
      0 ≤ ((𝓕 (complexifyL2 k) : ComplexImageL2) ξ).re}

theorem mem_meanKernelConstraint_iff (k : ImageL2) :
    k ∈ meanKernelConstraint ↔
      Integrable (k : Plane → ℝ) volume ∧ (∫ x : Plane, (k : Plane → ℝ) x = 1) ∧
        ∀ᵐ ξ ∂volume, ((𝓕 (complexifyL2 k) : ComplexImageL2) ξ).im = 0 ∧
          0 ≤ ((𝓕 (complexifyL2 k) : ComplexImageL2) ξ).re := Iff.rfl

/-- For any $u \in L^2(\mathbb{R}^2) \cap L^1(\mathbb{R}^2)$, the continuous Fourier transform at
$0$ equals the spatial integral $\int_{\mathbb{R}^2} u$, and agrees with any continuous Fourier
representative $\hat u$ at $0$. -/
theorem fourier_zero_eq_integral {u : ImageL2} (hu : Integrable (u : Plane → ℝ) volume) :
    𝓕 (fun x : Plane ↦ ((u : Plane → ℝ) x : ℂ)) 0 = ((∫ x : Plane, (u : Plane → ℝ) x : ℝ) : ℂ) ∧
      ∀ {uHat : Plane → ℂ}, Continuous uHat →
        ⇑(𝓕 (complexifyL2 u) : ComplexImageL2) =ᵐ[volume] uHat →
        uHat 0 = ((∫ x : Plane, (u : Plane → ℝ) x : ℝ) : ℂ) := by
  have h0 : 𝓕 (fun x : Plane ↦ ((u : Plane → ℝ) x : ℂ)) 0 =
      ((∫ x : Plane, (u : Plane → ℝ) x : ℝ) : ℂ) := by
    rw [Real.fourier_eq]; change ∫ x, _ = Complex.ofRealCLM (∫ x, (u : Plane → ℝ) x)
    rw [← Complex.ofRealCLM.integral_comp_comm hu]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp)
  refine ⟨h0, fun {uHat} huHat_cont hae ↦ ?_⟩
  have hu_c : Integrable (fun x : Plane ↦ ((u : Plane → ℝ) x : ℂ)) volume := hu.ofReal
  have hu_c_lp : MemLp (fun x : Plane ↦ ((u : Plane → ℝ) x : ℂ)) 2 volume :=
    (Lp.memLp (complexifyL2 u)).ae_eq (coeFn_complexifyL2 u)
  have htoLp : hu_c_lp.toLp _ = complexifyL2 u :=
    Lp.ext (hu_c_lp.coeFn_toLp.trans (coeFn_complexifyL2 u).symm)
  have hae_f : ⇑(𝓕 (complexifyL2 u) : ComplexImageL2) =ᵐ[volume]
      𝓕 (fun x : Plane ↦ ((u : Plane → ℝ) x : ℂ)) := by
    rw [← htoLp]; exact hu_c.coeFn_fourier_toLp hu_c_lp
  rw [(huHat_cont.ae_eq_iff_eq volume hu_c.continuous_fourier).mp (hae.symm.trans hae_f), h0]

/-- Because $\{0\} \subset \mathbb{R}^2$ has Lebesgue measure zero, altering a Fourier
representative at $\{0\}$ alone leaves the $L^2(\mathbb{R}^2)$ element and its spatial integral
unchanged (`lines 451–453`). -/
theorem ae_eq_of_eq_on_compl_singleton {U₁ U₂ : ImageL2}
    (h : ∀ᵐ ξ ∂volume, ξ ≠ 0 →
      (𝓕 (complexifyL2 U₁) : ComplexImageL2) ξ = (𝓕 (complexifyL2 U₂) : ComplexImageL2) ξ) :
    U₁ = U₂ ∧ ∫ x : Plane, (U₁ : Plane → ℝ) x = ∫ x : Plane, (U₂ : Plane → ℝ) x := by
  have h0 : ∀ᵐ ξ ∂volume, ξ ≠ (0 : Plane) := compl_mem_ae_iff.mpr (measure_singleton (0 : Plane))
  have hae_F : (𝓕 (complexifyL2 U₁) : ComplexImageL2) = (𝓕 (complexifyL2 U₂) : ComplexImageL2) := by
    apply Lp.ext; filter_upwards [h, h0] with ξ hξ hξ0; exact hξ hξ0
  have h_eq : U₁ = U₂ := complexifyL2.injective ((Lp.fourierTransformₗᵢ Plane ℂ).injective hae_F)
  exact ⟨h_eq, by rw [h_eq]⟩

/-! ### 3. Specialization to Theorems 2.1 & 2.2 and concrete 2D band-limited joint witness -/

private theorem step_decay_four {lam : ℕ → ℝ} (h : ∀ m, 4 * lam (m + 1) ≤ lam m) (m : ℕ) :
    2 * max (2 : ℝ) 2 * lam (m + 1) ≤ lam m := by
  have hmax : 2 * max (2 : ℝ) 2 = 4 := by norm_num
  rw [hmax]; exact h m

/-- **Sobolev specialization of Theorem 2.1 (`thm:Convergence_Residual`)**: for any noise-free
Sobolev MHDM sequence with $U^\dagger \in H^r(\mathbb{R}^2)$ and $K^\dagger \in H^s(\mathbb{R}^2)$
and step-size decay $4 \lambda_{n+1} \le \lambda_n$, $4 \mu_{n+1} \le \mu_n$, the squared $L^2$
residual $\|f - K_n * U_n\|_{L^2}^2$ is antitone, satisfies the $O((n+1)^{-1})$ rate bound, and
converges to $0$ as $n \to \infty$. -/
theorem sobolev_mhdm_noiseFree_convergence {r s : ℝ} {lam mu : ℕ → ℝ}
    {u k U K : ℕ → ImageL2} {U_dag K_dag : ImageL2}
    (hSeq : IsMHDMSequence unconstrainedFidelity (besselSobolevNormSq r) (besselSobolevNormSq s)
      lam mu (convL2 K_dag U_dag) u k U K)
    (hU_dom : U_dag ∈ effectiveDom (besselSobolevNormSq r))
    (hK_dom : K_dag ∈ effectiveDom (besselSobolevNormSq s))
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 4 * lam (m + 1) ≤ lam m) (hmu_step : ∀ m, 4 * mu (m + 1) ≤ mu m) :
    Antitone (fun n ↦ l2ResidualSq (K n) (U n) (convL2 K_dag U_dag)) ∧
      (∀ n : ℕ, l2ResidualSq (K n) (U n) (convL2 K_dag U_dag) ≤
        (4 * (ENNReal.ofReal (lam 0) * besselSobolevNormSq r U_dag +
          ENNReal.ofReal (mu 0) * besselSobolevNormSq s K_dag)) / (n + 1 : ℝ≥0∞)) ∧
      Tendsto (fun n ↦ l2ResidualSq (K n) (U n) (convL2 K_dag U_dag)) atTop (𝓝 0) := by
  have huf : unconstrainedFidelity = l2ResidualSq := by
    ext K' U' g; rw [unconstrainedFidelity_apply]
  rw [huf] at hSeq
  have hminU := (isMinimalAtZero_iff _).mp (isMinimalAtZero_besselSobolevNormSq r)
  have hminK := (isMinimalAtZero_iff _).mp (isMinimalAtZero_besselSobolevNormSq s)
  have hqU := (hasDiffQuasiSubadd_iff _ _).mp (hasDiffQuasiSubadd_besselSobolevNormSq r)
  have hqK := (hasDiffQuasiSubadd_iff _ _).mp (hasDiffQuasiSubadd_besselSobolevNormSq s)
  have hRate : ∀ n : ℕ, l2ResidualSq (K n) (U n) (convL2 K_dag U_dag) ≤
      (4 * (ENNReal.ofReal (lam 0) * besselSobolevNormSq r U_dag +
        ENNReal.ofReal (mu 0) * besselSobolevNormSq s K_dag)) / (n + 1 : ℝ≥0∞) := fun n ↦ by
    have h := mhdm_residual_le_noiseFree hSeq hminU hminK (by norm_num) (by norm_num) hqU hqK
      hU_dom hK_dom hlam_nonneg hmu_nonneg (step_decay_four hlam_step) (step_decay_four hmu_step)
      (l2ResidualSq_self K_dag U_dag) n
    have h4 : 2 * ENNReal.ofReal (max (2 : ℝ) 2) = 4 := by
      rw [max_self, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; norm_num
    simpa only [h4] using h
  exact ⟨mhdm_residual_antitone_noiseFree hSeq hminU hminK hU_dom hK_dom, hRate,
    mhdm_residual_tendsto_zero_noiseFree hSeq hminU hminK (by norm_num) (by norm_num) hqU hqK
      hU_dom hK_dom hlam_nonneg hmu_nonneg (step_decay_four hlam_step) (step_decay_four hmu_step)
      (l2ResidualSq_self K_dag U_dag)⟩

/-- **Sobolev specialization of Theorem 2.2 (`thm:noisy_residual`)**: for noisy Sobolev MHDM
sequences with $f^\delta = K^\dagger * U^\dagger + n^\delta$, $\|n^\delta\|_{L^2} \le \delta$,
and Morozov discrepancy stopping index $n^*(\delta)$ ($\tau > 1$), both the noisy residual
$\|f^\delta - K_{n^*(\delta)} * U_{n^*(\delta)}\|_{L^2}^2$ and the true residual
$\|K_{n^*(\delta)} * U_{n^*(\delta)} - K^\dagger * U^\dagger\|_{L^2}$ vanish as
$\delta \to 0^+$. -/
theorem sobolev_mhdm_noisy_convergence {r s τ : ℝ} {lam mu : ℕ → ℝ}
    {f_obs n_noise : ℝ → Plane → ℝ} {u k U K : ℝ → ℕ → ImageL2} {U_dag K_dag : ImageL2}
    (hSeq : ∀ δ > 0, IsMHDMSequence unconstrainedFidelity
      (besselSobolevNormSq r) (besselSobolevNormSq s) lam mu (f_obs δ) (u δ) (k δ) (U δ) (K δ))
    (hU_dom : U_dag ∈ effectiveDom (besselSobolevNormSq r))
    (hK_dom : K_dag ∈ effectiveDom (besselSobolevNormSq s))
    (hlam_nonneg : ∀ m, 0 ≤ lam m) (hmu_nonneg : ∀ m, 0 ≤ mu m)
    (hlam_step : ∀ m, 4 * lam (m + 1) ≤ lam m) (hmu_step : ∀ m, 4 * mu (m + 1) ≤ mu m)
    (hf_obs : ∀ δ > 0, f_obs δ =ᵐ[volume] fun x ↦ convL2 K_dag U_dag x + n_noise δ x)
    (hn : ∀ δ > 0, eLpNorm (n_noise δ) 2 volume ≤ ENNReal.ofReal δ) (hτ : 1 < τ) :
    Tendsto (fun δ : ℝ ↦
      let nStar := discrepancyIndex (fun n ↦ l2ResidualSq (K δ n) (U δ n) (f_obs δ)) τ δ
      l2ResidualSq (K δ nStar) (U δ nStar) (f_obs δ)) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun δ : ℝ ↦
      let nStar := discrepancyIndex (fun n ↦ l2ResidualSq (K δ n) (U δ n) (f_obs δ)) τ δ
      eLpNorm (fun x ↦ convL2 (K δ nStar) (U δ nStar) x - convL2 K_dag U_dag x) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  have huf : unconstrainedFidelity = l2ResidualSq := by
    ext K' U' g; rw [unconstrainedFidelity_apply]
  have huniv : dataFidelity Set.univ Set.univ = l2ResidualSq := by ext K' U' g; simp
  rw [huf] at hSeq
  have hSeq_univ : ∀ δ > 0, IsMHDMSequence (dataFidelity Set.univ Set.univ)
      (besselSobolevNormSq r) (besselSobolevNormSq s)
      lam mu (f_obs δ) (u δ) (k δ) (U δ) (K δ) := fun δ hδ ↦ by rw [huniv]; exact hSeq δ hδ
  have hminU := (isMinimalAtZero_iff _).mp (isMinimalAtZero_besselSobolevNormSq r)
  have hminK := (isMinimalAtZero_iff _).mp (isMinimalAtZero_besselSobolevNormSq s)
  have hqU := (hasDiffQuasiSubadd_iff _ _).mp (hasDiffQuasiSubadd_besselSobolevNormSq r)
  have hqK := (hasDiffQuasiSubadd_iff _ _).mp (hasDiffQuasiSubadd_besselSobolevNormSq s)
  have h1 := mhdm_discrepancy_residual_tendsto_zero hSeq hminU hminK (by norm_num) (by norm_num)
    hqU hqK hU_dom hK_dom hlam_nonneg hmu_nonneg (step_decay_four hlam_step)
    (step_decay_four hmu_step)
    (fun δ hδ ↦ l2ResidualSq_le_of_ae_eq_add_noise hδ.le (hf_obs δ hδ) (hn δ hδ)) hτ
  have h2 := mhdm_discrepancy_trueResidual_tendsto_zero hSeq_univ hminU hminK
    (by norm_num) (by norm_num) hqU hqK hU_dom hK_dom (Set.mem_univ U_dag) (Set.mem_univ K_dag)
    hlam_nonneg hmu_nonneg (step_decay_four hlam_step) (step_decay_four hmu_step) hf_obs hn hτ
  rw [huniv] at h2; exact ⟨h1, h2⟩

/-- Concrete non-zero 2D band-limited joint witness satisfying all hypotheses and conclusions of
`exists_real_sobolev_mhdmSequence` with non-zero initial iterates $u_0 \ne 0, k_0 \ne 0$ and
positive semi-definite continuous kernel representatives $K_{\mathrm{cont}, n}$. -/
theorem exists_nontrivial_sobolev_mhdm_witness :
    ∃ (f : ImageL2) (lam mu : ℕ → ℝ) (u k U K : ℕ → ImageL2) (KCont : ℕ → Plane → ℂ),
      f ≠ 0 ∧ u 0 ≠ 0 ∧ k 0 ≠ 0 ∧ f ∈ effectiveDom (besselSobolevNormSq 0) ∧
      (∀ n, 0 < lam n) ∧ (∀ n, 0 < mu n) ∧
      (∀ n, 4 * lam (n + 1) ≤ lam n) ∧ (∀ n, 4 * mu (n + 1) ≤ mu n) ∧
      IsMHDMSequence unconstrainedFidelity (besselSobolevNormSq 0) (besselSobolevNormSq 0)
        lam mu (f : Plane → ℝ) u k U K ∧
      (∀ n, Continuous (KCont n) ∧ IsPosSemidefFun (KCont n) ∧
        (∀ x, (KCont n x).im = 0) ∧ Function.Even (KCont n)) := by
  let B : Set Plane := Metric.closedBall 0 1
  let fHat : Plane → ℂ := B.indicator fun _ ↦ (1 : ℂ)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := (ProperSpace.isCompact_closedBall (0 : Plane) 1).measure_lt_top
  have hB_pos : 0 < volume B :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hfHat_lp : MemLp fHat 2 volume :=
    memLp_indicator_const 2 hB_meas.nullMeasurableSet (1 : ℂ) (Or.inr hB_fin.ne)
  have hfHat_herm : ∀ x : Plane, fHat x = star (fHat (-x)) := fun x ↦ by
    have hmem : -x ∈ B ↔ x ∈ B := by simp [B]
    by_cases hx : x ∈ B <;> simp [fHat, hx, hmem.mpr, mt hmem.mp]
  let f : ImageL2 := realPartL2 (𝓕⁻ (hfHat_lp.toLp fHat))
  have hfHat_eq : ⇑(𝓕 (complexifyL2 f) : ComplexImageL2) =ᵐ[volume] fHat :=
    realPart_fourierInv_fourier_ae hfHat_lp hfHat_herm
  let lam : ℕ → ℝ := fun n ↦ (4 : ℝ)⁻¹ ^ (n + 1)
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by dsimp [lam]; positivity
  have hlam_step : ∀ n, 4 * lam (n + 1) ≤ lam n := fun n ↦ by
    dsimp [lam]; rw [pow_succ']; linarith [hlam_pos n]
  obtain ⟨u, k, U, K, KCont, hSeq, hK_props, hInv⟩ :=
    exists_real_sobolev_mhdmSequence (r := 0) (s := 0) (R := 1) hlam_pos hlam_pos
      (measurable_const.indicator hB_meas) hfHat_eq hfHat_herm
      (fun x hx ↦ Set.indicator_of_notMem hx _)
  have hq_B : ∀ ξ ∈ B,
      qCumSeq (sobolevWeightU 0 lam · ξ) (sobolevWeightK 0 lam · ξ) (fHat ξ) 0 =
        Real.sqrt (3 / 4) := fun ξ hξ ↦ Complex.ofReal_injective <| by
    have hf1 : fHat ξ = 1 := Set.indicator_of_mem hξ _
    rw [qCumSeq_zero, qStarSeq_zero_coe, burgerScherzerK_def]
    simp only [sobolevWeightU_apply, sobolevWeightK_apply, besselWeight_apply,
      Real.rpow_zero, mul_one, hf1, norm_one, complexSgn_one, one_mul]
    have hlam0 : lam 0 = 1 / 4 := by norm_num [lam]
    have h11 : ((1 / 4 : ℝ) / (1 / 4 : ℝ) : ℝ) = 1 ^ 2 := by norm_num
    rw [hlam0, h11, Real.sqrt_sq zero_le_one, posPart_of_nonneg (by norm_num)]; congr 1; norm_num
  have hball_ne_zero : ∀ {g : Plane → ℂ}, (∀ ξ ∈ Metric.ball (0 : Plane) 1, g ξ ≠ 0) →
      ∀ (w : ImageL2), ⇑(𝓕 (complexifyL2 w) : ComplexImageL2) =ᵐ[volume] g → w ≠ 0 := by
    intro g hg w hw hw0
    have hF0 : ⇑(𝓕 (complexifyL2 w) : ComplexImageL2) =ᵐ[volume] 0 := by
      rw [hw0, complexifyL2_zero, fourier_lp_zero]; exact Lp.coeFn_zero ℂ 2 (volume : Measure Plane)
    have hsub : ∀ᵐ ξ ∂volume, ξ ∉ Metric.ball (0 : Plane) 1 := by
      filter_upwards [hw.symm.trans hF0] with ξ hξ hmem; exact hg ξ hmem (by simpa using hξ)
    have hset : {ξ : Plane | ¬ξ ∉ Metric.ball (0 : Plane) 1} = Metric.ball (0 : Plane) 1 := by
      ext ξ; exact Classical.not_not
    rw [ae_iff, hset] at hsub
    exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne' hsub
  have hf_ne : f ≠ 0 := hball_ne_zero (fun ξ hξ ↦ by
    dsimp only [fHat]; rw [Set.indicator_of_mem (Metric.ball_subset_closedBall hξ)]
    exact one_ne_zero) f hfHat_eq
  have hK0_ne : K 0 ≠ 0 := hball_ne_zero (fun ξ hξ ↦ by
    rw [hq_B ξ (Metric.ball_subset_closedBall hξ), Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne') (K 0) (hInv 0 0).1
  have hu0_ne : u 0 ≠ 0 := by
    intro hu0
    have hmin := (isMHDMInitialMin_iff _ _ _ _ _ _ _ _).mp hSeq.initialMin f (K 0)
    have hconv0 : MemLp (convL2 (k 0) (0 : ImageL2)) 2 volume := by
      rw [convL2_zero_right]; exact MemLp.zero
    rw [hu0, mhdmInitialObj_apply, mhdmInitialObj_apply, unconstrainedFidelity_apply,
      l2ResidualSq_coe_imageL2 _ _ _ hconv0] at hmin
    have h0_toLp : hconv0.toLp (convL2 (k 0) (0 : ImageL2)) = (0 : ImageL2) :=
      Lp.ext ((MemLp.coeFn_toLp _).trans
        (by rw [convL2_zero_right]; exact (Lp.coeFn_zero ℝ 2 volume).symm))
    rw [h0_toLp] at hmin
    simp only [besselSobolevNormSq_zero, mul_zero, add_zero, sub_zero] at hmin
    have hB_eq : (∫⁻ ξ : Plane, ‖fHat ξ‖ₑ ^ 2 ∂volume) = volume B := by
      have heq : (fun ξ : Plane ↦ ‖fHat ξ‖ₑ ^ 2) = B.indicator (fun _ ↦ 1) := by
        ext ξ; by_cases hξ : ξ ∈ B <;> simp [fHat, hξ]
      rw [heq, lintegral_indicator hB_meas, lintegral_const, one_mul, Measure.restrict_apply_univ]
    set c₀ : ℝ := (Real.sqrt (3 / 4) - 1) ^ 2 + 1 / 4
    have hc₀_lt : c₀ < 1 := by
      have hgt : (1 / 2 : ℝ) < Real.sqrt (3 / 4) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hle : Real.sqrt (3 / 4) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num⟩
      dsimp only [c₀]; nlinarith
    have hsum : (fun ξ : Plane ↦
        ‖((qCumSeq (sobolevWeightU 0 lam · ξ) (sobolevWeightK 0 lam · ξ) (fHat ξ) 0 : ℝ) : ℂ) *
          fHat ξ - fHat ξ‖ₑ ^ 2 + ENNReal.ofReal (lam 0) * ‖fHat ξ‖ₑ ^ 2) =
        B.indicator (fun _ ↦ ENNReal.ofReal c₀) := by
      ext ξ; by_cases hξ : ξ ∈ B
      · have hf1 : fHat ξ = 1 := Set.indicator_of_mem hξ _
        have hsub1 : (((Real.sqrt (3 / 4) : ℝ) : ℂ) - 1) =
            (((Real.sqrt (3 / 4) - 1 : ℝ) : ℂ)) := by push_cast; ring
        have hlam0 : lam 0 = 1 / 4 := by norm_num [lam]
        rw [Set.indicator_of_mem hξ, hq_B ξ hξ, hf1, mul_one, hsub1, ← ofReal_norm,
          Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
          eNorm_one, one_pow, mul_one, hlam0, ← ENNReal.ofReal_add (sq_nonneg _) (by norm_num)]
      · have hf0' : fHat ξ = 0 := Set.indicator_of_notMem hξ _
        simp [Set.indicator_of_notMem hξ, hf0']
    have hm_1 : AEMeasurable (fun ξ : Plane ↦
        ‖((qCumSeq (sobolevWeightU 0 lam · ξ) (sobolevWeightK 0 lam · ξ) (fHat ξ) 0 : ℝ) : ℂ) *
          fHat ξ - fHat ξ‖ₑ ^ 2) volume := by
      refine AEMeasurable.congr
        (measurable_const (a := ‖((Real.sqrt (3 / 4) : ℝ) : ℂ) - 1‖ₑ ^ 2).indicator
          hB_meas).aemeasurable (EventuallyEq.of_eq (funext fun ξ ↦ ?_))
      dsimp only [fHat]
      by_cases hξ : ξ ∈ B
      · rw [Set.indicator_of_mem hξ, hq_B ξ hξ, Set.indicator_of_mem hξ, mul_one]
      · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, mul_zero, sub_zero,
          eNorm_zero, zero_pow two_ne_zero]
    have h1 : (∫⁻ ξ : Plane, ENNReal.ofReal (besselWeight ξ ^ (0 : ℝ)) *
        ‖(𝓕 (complexifyL2 f) : ComplexImageL2) ξ‖ₑ ^ 2 ∂volume) =
        ∫⁻ ξ : Plane, ‖fHat ξ‖ₑ ^ 2 ∂volume :=
      lintegral_congr_ae (hfHat_eq.mono fun ξ hξ ↦ by simp [hξ])
    have h2 : (∫⁻ ξ : Plane, ‖(𝓕 (complexifyL2 (K 0)) : ComplexImageL2) ξ *
        (𝓕 (complexifyL2 f) : ComplexImageL2) ξ -
        (𝓕 (complexifyL2 f) : ComplexImageL2) ξ‖ₑ ^ 2 ∂volume) =
        ∫⁻ ξ : Plane, ‖((qCumSeq (sobolevWeightU 0 lam · ξ) (sobolevWeightK 0 lam · ξ)
          (fHat ξ) 0 : ℝ) : ℂ) * fHat ξ - fHat ξ‖ₑ ^ 2 ∂volume :=
      lintegral_congr_ae (by filter_upwards [(hInv 0 0).1, hfHat_eq] with ξ ha hb; rw [ha, hb])
    have hstrict : (∫⁻ ξ : Plane, ‖(𝓕 (complexifyL2 (K 0)) : ComplexImageL2) ξ *
          (𝓕 (complexifyL2 f) : ComplexImageL2) ξ -
          (𝓕 (complexifyL2 f) : ComplexImageL2) ξ‖ₑ ^ 2 ∂volume) +
          ENNReal.ofReal (lam 0) * ENNReal.ofReal (‖f‖ ^ 2) < ENNReal.ofReal (‖f‖ ^ 2) := by
      rw [← besselSobolevNormSq_zero_order f, besselSobolevNormSq_apply, h1, h2,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_add_left' hm_1, hsum, lintegral_indicator hB_meas, lintegral_const,
        Measure.restrict_apply_univ, hB_eq,
        ← ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_fin.ne) hB_fin.ne,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by dsimp [c₀]; positivity)]
      exact mul_lt_of_lt_one_left (ENNReal.toReal_pos hB_pos.ne' hB_fin.ne) hc₀_lt
    have hcmp : unconstrainedFidelity (K 0) f (f : Plane → ℝ) +
          ENNReal.ofReal (lam 0) * besselSobolevNormSq 0 f +
          ENNReal.ofReal (lam 0) * besselSobolevNormSq 0 (K 0) <
        ENNReal.ofReal (‖f‖ ^ 2) + ENNReal.ofReal (lam 0) * besselSobolevNormSq 0 (K 0) := by
      rw [unconstrainedFidelity_apply, l2ResidualSq_eq_fourier_lintegral,
        besselSobolevNormSq_zero_order, besselSobolevNormSq_zero_order]
      exact ENNReal.add_lt_add_right
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hstrict
    rw [← hSeq.K_zero] at hmin; exact not_lt_of_ge hmin hcmp
  have hf_dom : f ∈ effectiveDom (besselSobolevNormSq 0) := by
    rw [mem_effectiveDom, besselSobolevNormSq_zero_order]; exact ENNReal.ofReal_lt_top
  exact ⟨f, lam, lam, u, k, U, K, KCont, hf_ne, hu0_ne, by simpa [hSeq.K_zero] using hK0_ne,
    hf_dom, hlam_pos, hlam_pos, hlam_step, hlam_step, hSeq,
    fun n ↦ ⟨(hK_props n).1, (hK_props n).2.1, (hK_props n).2.2.1, (hK_props n).2.2.2.1⟩⟩

end Papers.arxiv_2409_08734
end
end
