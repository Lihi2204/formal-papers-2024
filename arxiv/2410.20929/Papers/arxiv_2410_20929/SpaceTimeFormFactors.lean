module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v4),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2410_20929.FredholmDeterminant
import TauCeti.GroupTheory.Perm.Inversion
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Fin.Rev
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tonks–Girardeau Wave Functions and Space-Time Form Factors

Formalization of Appendix A (`main.tex:604–705`) of Sant'Ana and Liu (`arXiv:2410.20929v4`):

- Tonks–Girardeau $N$-body wave function $\varphi_N(x_1, \dots, x_N \mid \{\lambda\})$
  (`main.tex:642`), its Slater determinant factorization, bosonic exchange symmetry under spatial
  permutations, and fermionic antisymmetry under rapidity permutations.
- Abel-regularized spatial overlap integral `tgOverlapIntegralReg` bridging the $(N + 1)$-body
  and $N$-body wave functions to $\mathcal{F}(x, 0)$ (`main.tex:637, 646–656`).
- Combinatorial Cauchy-with-$\xi$ permutation-to-determinant identity (`main.tex:663–685`) relating
  symmetrized $N \times (N + 1)$ rapidity sums to $(1 + \partial_\xi)\det_N(\mathcal{D})|_{\xi=0}$
  and the space-time form factor $\mathcal{F}(x, t)$, bilinear product
  $\mathcal{F}(x, t)\mathcal{F}^*(0, 0)$ (`main.tex:691–693`), and the exact $N = 1$ finite-$L$
  correlator (`main.tex:231, 691`).

All declarations are proved using standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20929

open scoped BigOperators Matrix Nat

/-! ### Tonks–Girardeau Eigenfunction and Bosonic Symmetry (`main.tex:642`) -/

/-- Tonks–Girardeau $N$-body wave function (`main.tex:642`):
$$
  \varphi_N(x_1, \dots, x_N \mid \{\lambda\})
  = \frac{1}{\sqrt{N!}} \prod_{j > \ell} \mathrm{sgn}(x_j - x_\ell)
    \sum_{\sigma \in \mathcal{P}_N} (-1)^\sigma
    \exp\!\left(i \sum_{j=1}^N x_j \lambda_{\sigma(j)}\right).
$$ -/
def tgWavefunction {N : ℕ} (lam x : Fin N → ℝ) : ℂ :=
  ((Real.sqrt (N ! : ℝ) : ℂ)⁻¹) *
    (∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (x j - x l) : ℂ)) *
    ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, (x j : ℂ) * (lam (σ j) : ℂ))

/-- Unapplied defining equation for `tgWavefunction`. -/
theorem tgWavefunction_def {N : ℕ} :
    @tgWavefunction N = fun lam x ↦
      ((Real.sqrt (N ! : ℝ) : ℂ)⁻¹) *
        (∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (x j - x l) : ℂ)) *
        ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin N, (x j : ℂ) * (lam (σ j) : ℂ)) := by
  ext lam x; simp [tgWavefunction]

/-- Evaluation of `tgWavefunction`. -/
@[simp]
theorem tgWavefunction_apply {N : ℕ} (lam x : Fin N → ℝ) :
    tgWavefunction lam x =
      ((Real.sqrt (N ! : ℝ) : ℂ)⁻¹) *
        (∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (x j - x l) : ℂ)) *
        ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin N, (x j : ℂ) * (lam (σ j) : ℂ)) := by
  simp [tgWavefunction]

/-- Slater determinant representation of `tgWavefunction`. -/
theorem tgWavefunction_eq_det {N : ℕ} (lam x : Fin N → ℝ) :
    tgWavefunction lam x =
      ((Real.sqrt (N ! : ℝ) : ℂ)⁻¹) *
        (∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (x j - x l) : ℂ)) *
        (Matrix.of fun j k : Fin N ↦ Complex.exp (Complex.I * (x j : ℂ) * (lam k : ℂ))).det := by
  rw [tgWavefunction_apply]
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, Finset.mul_sum, Complex.exp_sum]
  simp [Matrix.transpose_apply, Matrix.of_apply, mul_assoc]

private lemma vandermonde_det_eq_prod_sign_mul_abs {N : ℕ} (x : Fin N → ℝ) :
    (Matrix.vandermonde x).det =
      (∏ j : Fin N, ∏ l ∈ Finset.Iio j, Real.sign (x j - x l)) *
        (∏ j : Fin N, ∏ l ∈ Finset.Iio j, |x j - x l|) := by
  rw [Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
  have hcomm :
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) =
        ∏ j : Fin N, ∏ l ∈ Finset.Iio j, (x j - x l) := by
    simp only [Finset.prod_sigma']
    refine Finset.prod_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi,
        Finset.mem_Iio, true_and] at hp ⊢; exact hp)
      (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi,
        Finset.mem_Iio, true_and] at hp ⊢; exact hp)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hcomm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rcases lt_trichotomy (x j - x l) 0 with hlt | heq | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · rw [heq, Real.sign_zero, abs_zero, mul_zero]
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

private lemma prod_abs_sub_perm {N : ℕ} (x : Fin N → ℝ) (τ : Equiv.Perm (Fin N)) :
    (∏ j : Fin N, ∏ l ∈ Finset.Iio j, |x (τ j) - x (τ l)|) =
      ∏ j : Fin N, ∏ l ∈ Finset.Iio j, |x j - x l| := by
  have hsq : ∀ y : Fin N → ℝ,
      (∏ j : Fin N, ∏ l ∈ Finset.Iio j, |y j - y l|) ^ 2 =
        ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2), |y p.1 - y p.2| := by
    intro y
    have hlt :
        (∏ j : Fin N, ∏ l ∈ Finset.Iio j, |y j - y l|) =
          ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), |y p.1 - y p.2| := by
      rw [Finset.prod_sigma']
      refine Finset.prod_nbij' (fun s ↦ (s.1, s.2)) (fun p ↦ ⟨p.1, p.2⟩)
        (fun s hs ↦ by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio,
          true_and] at hs; simp [hs])
        (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                       simp [hp])
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hgt :
        (∏ j : Fin N, ∏ l ∈ Finset.Iio j, |y j - y l|) =
          ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), |y p.1 - y p.2| := by
      rw [hlt]
      refine Finset.prod_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1))
        (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
        (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ abs_sub_comm _ _)
    rw [sq]
    nth_rw 1 [hlt]
    nth_rw 1 [hgt]
    rw [← Finset.prod_union]
    · congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    · rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
  have hperm_all :
      (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2), |x (τ p.1) - x (τ p.2)|) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2), |x p.1 - x p.2| := by
    refine Finset.prod_nbij' (fun p ↦ (τ p.1, τ p.2)) (fun p ↦ (τ.symm p.1, τ.symm p.2))
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        EmbeddingLike.apply_eq_iff_eq] at hp ⊢; exact hp)
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        EmbeddingLike.apply_eq_iff_eq] at hp ⊢; exact hp)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
  have hnn1 : 0 ≤ ∏ j : Fin N, ∏ l ∈ Finset.Iio j, |x (τ j) - x (τ l)| :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
  have hnn2 : 0 ≤ ∏ j : Fin N, ∏ l ∈ Finset.Iio j, |x j - x l| :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
  have hsq_eq :
      (∏ j : Fin N, ∏ l ∈ Finset.Iio j, |x (τ j) - x (τ l)|) ^ 2 =
        (∏ j : Fin N, ∏ l ∈ Finset.Iio j, |x j - x l|) ^ 2 := by
    have h1 := hsq (x ∘ τ)
    simp only [Function.comp_apply] at h1
    rw [h1, hsq x]
    exact hperm_all
  nlinarith

private lemma prod_sign_sub_perm {N : ℕ} (x : Fin N → ℝ) (τ : Equiv.Perm (Fin N)) :
    (∏ j : Fin N, ∏ l ∈ Finset.Iio j, Real.sign (x (τ j) - x (τ l))) =
      (Equiv.Perm.sign τ : ℝ) *
        ∏ j : Fin N, ∏ l ∈ Finset.Iio j, Real.sign (x j - x l) := by
  by_cases hinj : Function.Injective x
  · have hdet_perm : (Matrix.vandermonde (x ∘ τ)).det =
        (Equiv.Perm.sign τ : ℝ) * (Matrix.vandermonde x).det := by
      have hmat : Matrix.vandermonde (x ∘ τ) = (Matrix.vandermonde x).submatrix τ id := by
        ext i j; simp [Matrix.vandermonde]
      rw [hmat, Matrix.det_permute]
    rw [vandermonde_det_eq_prod_sign_mul_abs (x ∘ τ),
      vandermonde_det_eq_prod_sign_mul_abs x] at hdet_perm
    simp only [Function.comp_apply] at hdet_perm
    rw [prod_abs_sub_perm x τ] at hdet_perm
    have habs_ne : (∏ j : Fin N, ∏ l ∈ Finset.Iio j, |x j - x l|) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_
      rw [Finset.mem_Iio] at hl
      exact abs_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hl.ne' (hinj h))
    apply mul_right_cancel₀ habs_ne
    calc
      (∏ j : Fin N, ∏ l ∈ Finset.Iio j, Real.sign (x (τ j) - x (τ l))) *
          ∏ j : Fin N, ∏ l ∈ Finset.Iio j, |x j - x l|
          = (Equiv.Perm.sign τ : ℝ) *
              ((∏ j : Fin N, ∏ l ∈ Finset.Iio j, Real.sign (x j - x l)) *
                ∏ j : Fin N, ∏ l ∈ Finset.Iio j, |x j - x l|) := hdet_perm
      _ = ((Equiv.Perm.sign τ : ℝ) *
              ∏ j : Fin N, ∏ l ∈ Finset.Iio j, Real.sign (x j - x l)) *
            ∏ j : Fin N, ∏ l ∈ Finset.Iio j, |x j - x l| := by ring
  · have hzero : ∀ y : Fin N → ℝ, ¬ Function.Injective y →
        (∏ j : Fin N, ∏ l ∈ Finset.Iio j, Real.sign (y j - y l)) = 0 := by
      intro y hy
      simp only [Function.Injective, not_forall] at hy
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hy
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
        refine Finset.prod_eq_zero (Finset.mem_Iio.mpr hlt) ?_
        rw [hab_eq, sub_self, Real.sign_zero]
      · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
        refine Finset.prod_eq_zero (Finset.mem_Iio.mpr hgt) ?_
        rw [hab_eq, sub_self, Real.sign_zero]
    have hinjτ : ¬ Function.Injective (x ∘ τ) := fun h ↦
      hinj (by simpa [Function.comp_def] using h.comp τ.symm.injective)
    have hzeroτ := hzero (x ∘ τ) hinjτ
    simp only [Function.comp_apply] at hzeroτ
    rw [hzeroτ, hzero x hinj, mul_zero]

/-- Bosonic exchange symmetry of `tgWavefunction` under arbitrary permutations of particle
coordinates $x_1, \dots, x_N$. -/
theorem tgWavefunction_perm {N : ℕ} (lam x : Fin N → ℝ) (τ : Equiv.Perm (Fin N)) :
    tgWavefunction lam (x ∘ τ) = tgWavefunction lam x := by
  rw [tgWavefunction_apply, tgWavefunction_apply]
  have hsign_prod :
      (∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (x (τ j) - x (τ l)) : ℂ)) =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (x j - x l) : ℂ) := by
    have hreal := congrArg Complex.ofReal (prod_sign_sub_perm x τ)
    simpa [Complex.ofReal_prod] using hreal
  have hslater :
      (∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin N, (x (τ j) : ℂ) * (lam (σ j) : ℂ))) =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∑ σ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin N, (x j : ℂ) * (lam (σ j) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Equiv.sum_comp (Equiv.mulRight τ) (fun σ ↦
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, (x (τ j) : ℂ) * (lam (σ j) : ℂ))) |>.symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply, map_mul,
      Units.val_mul, Int.cast_mul]
    have hsum :
        (∑ j : Fin N, (x (τ j) : ℂ) * (lam (σ (τ j)) : ℂ)) =
          ∑ i : Fin N, (x i : ℂ) * (lam (σ i) : ℂ) :=
      Equiv.sum_comp τ fun i ↦ (x i : ℂ) * (lam (σ i) : ℂ)
    rw [hsum]
    ring
  have hsign_sq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  simp only [Function.comp_apply]
  rw [hsign_prod, hslater]
  calc
    ((Real.sqrt (N ! : ℝ) : ℂ)⁻¹) *
        (((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (x j - x l) : ℂ)) *
        (((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∑ σ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin N, (x j : ℂ) * (lam (σ j) : ℂ)))
        = (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            (((Real.sqrt (N ! : ℝ) : ℂ)⁻¹) *
              (∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (x j - x l) : ℂ)) *
              ∑ σ : Equiv.Perm (Fin N),
                ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                  Complex.exp (Complex.I * ∑ j : Fin N, (x j : ℂ) * (lam (σ j) : ℂ))) := by ring
    _ = ((Real.sqrt (N ! : ℝ) : ℂ)⁻¹) *
          (∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (x j - x l) : ℂ)) *
          ∑ σ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin N, (x j : ℂ) * (lam (σ j) : ℂ)) := by
          rw [hsign_sq, one_mul]

/-- Fermionic antisymmetry of `tgWavefunction` under permutations of rapidities
$\lambda_1, \dots, \lambda_N$. -/
theorem tgWavefunction_antisymm_lam {N : ℕ} (lam x : Fin N → ℝ) (τ : Equiv.Perm (Fin N)) :
    tgWavefunction (lam ∘ τ) x = ((Equiv.Perm.sign τ : ℤ) : ℂ) * tgWavefunction lam x := by
  rw [tgWavefunction_apply, tgWavefunction_apply]
  have hslater :
      (∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin N, (x j : ℂ) * (lam (τ (σ j)) : ℂ))) =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∑ σ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin N, (x j : ℂ) * (lam (σ j) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Equiv.sum_comp (Equiv.mulLeft τ⁻¹) (fun σ ↦
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, (x j : ℂ) * (lam (τ (σ j)) : ℂ))) |>.symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Equiv.coe_mulLeft, ← Equiv.Perm.mul_apply, mul_inv_cancel_left,
      map_mul, map_inv, Units.val_mul, Int.cast_mul]
    have hinv : ((Equiv.Perm.sign τ)⁻¹ : ℤˣ) = Equiv.Perm.sign τ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [hinv]
    ring
  simp only [Function.comp_apply]
  rw [hslater]
  ring


/-! ### Cauchy-with-$\xi$ Permutation-to-Determinant Identity (`main.tex:663–685`) -/

/-- Rank-1 row-shifted $N \times N$ matrix $M_{j,\ell}(\xi) = A_{j,\ell} - \xi A_{N+1,\ell}$
appearing in `main.tex:667, 680`. -/
def rankOneRowShiftMatrix {N : ℕ} (A : Fin (N + 1) → Fin N → ℂ) (ξ : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j l ↦ A j.castSucc l - ξ * A (Fin.last N) l

/-- Unapplied defining equation for `rankOneRowShiftMatrix`. -/
theorem rankOneRowShiftMatrix_def {N : ℕ} :
    @rankOneRowShiftMatrix N = fun A ξ ↦
      Matrix.of fun j l ↦ A j.castSucc l - ξ * A (Fin.last N) l := by
  ext A ξ j l; simp [rankOneRowShiftMatrix]

/-- Evaluation of `rankOneRowShiftMatrix`. -/
@[simp]
theorem rankOneRowShiftMatrix_apply {N : ℕ} (A : Fin (N + 1) → Fin N → ℂ) (ξ : ℂ) (j l : Fin N) :
    rankOneRowShiftMatrix A ξ j l = A j.castSucc l - ξ * A (Fin.last N) l := by
  simp [rankOneRowShiftMatrix]

private noncomputable def insertLastPerm {N : ℕ} (k : Fin (N + 1)) (τ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin (N + 1)) :=
  match N with
  | 0 => 1
  | _ + 1 => (Equiv.Perm.decomposeFin'Symm k (τ * Fin.revPerm)) * Fin.revPerm

private lemma insertLastPerm_last {N : ℕ} (k : Fin (N + 1)) (τ : Equiv.Perm (Fin N)) :
    insertLastPerm k τ (Fin.last N) = k := by
  cases N with
  | zero => exact Fin.ext (by omega)
  | succ n =>
    simp [insertLastPerm, Equiv.Perm.mul_apply, Fin.revPerm, Equiv.Perm.decomposeFin'Symm_zero]

private lemma insertLastPerm_castSucc {N : ℕ} (k : Fin (N + 1)) (τ : Equiv.Perm (Fin N))
    (j : Fin N) :
    insertLastPerm k τ j.castSucc = k.succAbove (τ j) := by
  cases N with
  | zero => exact Fin.elim0 j
  | succ n =>
    simp [insertLastPerm, Equiv.Perm.mul_apply, Fin.revPerm, Fin.rev_castSucc,
      Equiv.Perm.decomposeFin'Symm_succ]

private lemma sign_insertLastPerm {N : ℕ} (k : Fin (N + 1)) (τ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign (insertLastPerm k τ) : ℤ) : ℂ) =
      (-1 : ℂ) ^ (N - (k : ℕ)) * ((Equiv.Perm.sign τ : ℤ) : ℂ) := by
  cases N with
  | zero =>
    have hτ : τ = 1 := Subsingleton.elim _ _
    subst hτ
    simp [insertLastPerm]
  | succ n =>
    simp only [insertLastPerm, map_mul, Equiv.Perm.sign_decomposeFin'Symm, Fin.sign_revPerm]
    rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    push_cast
    have hchoose : (n + 2).choose 2 + (n + 1).choose 2 = (n + 1) * (n + 1) := by
      clear k τ
      induction n with
      | zero => decide
      | succ m ih =>
        calc
          (m + 3).choose 2 + (m + 2).choose 2
              = ((m + 2).choose 1 + (m + 2).choose 2) + ((m + 1).choose 1 + (m + 1).choose 2) := by
                rw [Nat.choose_succ_succ (m + 2) 1, Nat.choose_succ_succ (m + 1) 1]
          _ = (m + 2) + (m + 1) + ((m + 2).choose 2 + (m + 1).choose 2) := by
                rw [Nat.choose_one_right, Nat.choose_one_right]; ring
          _ = (m + 2) + (m + 1) + (m + 1) * (m + 1) := by rw [ih]
          _ = (m + 2) * (m + 2) := by ring
    have hpow :
        (-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (n + 1).choose 2 * (-1 : ℂ) ^ (n + 2).choose 2 =
          (-1 : ℂ) ^ (n + 1 - (k : ℕ)) := by
      have hk : (k : ℕ) ≤ n + 1 := Nat.le_of_lt_succ k.2
      calc
        (-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (n + 1).choose 2 * (-1 : ℂ) ^ (n + 2).choose 2
            = (-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ ((n + 2).choose 2 + (n + 1).choose 2) := by
              rw [pow_add]; ring
        _ = (-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ ((n + 1) * (n + 1)) := by rw [hchoose]
        _ = (-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (n + 1) := by
              congr 1
              have hmod : (n + 1) * (n + 1) % 2 = (n + 1) % 2 := by
                rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
                · rw [hm]
                  have : (m + m) * (m + m) = 2 * (2 * m * m) := by ring
                  have : m + m = 2 * m := by ring
                  omega
                · rw [hm]
                  have : (2 * m + 1) * (2 * m + 1) = 2 * (2 * m * m + 2 * m) + 1 := by ring
                  omega
              rw [← Nat.div_add_mod ((n + 1) * (n + 1)) 2, hmod, pow_add, pow_mul]
              conv_rhs => rw [← Nat.div_add_mod (n + 1) 2, pow_add, pow_mul]
              norm_num
        _ = (-1 : ℂ) ^ (n + 1 - (k : ℕ)) := by
              have hn : n + 1 = (n + 1 - (k : ℕ)) + (k : ℕ) := (Nat.sub_add_cancel hk).symm
              conv_lhs => rhs; rw [hn, pow_add]
              rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ (k : ℕ)), mul_assoc, ← pow_add, ← two_mul,
                pow_mul]
              norm_num
    calc
      (-1 : ℂ) ^ (k : ℕ) * (((Equiv.Perm.sign τ : ℤ) : ℂ) * (-1 : ℂ) ^ (n + 1).choose 2) *
          (-1 : ℂ) ^ (n + 2).choose 2
          = ((-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (n + 1).choose 2 * (-1 : ℂ) ^ (n + 2).choose 2) *
              ((Equiv.Perm.sign τ : ℤ) : ℂ) := by ring
      _ = (-1 : ℂ) ^ (n + 1 - (k : ℕ)) * ((Equiv.Perm.sign τ : ℤ) : ℂ) := by rw [hpow]

private noncomputable def insertLastPermEquiv (N : ℕ) :
    Fin (N + 1) × Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin (N + 1)) :=
  match N with
  | 0 =>
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ (0, 1)
      left_inv := fun ⟨k, τ⟩ ↦ by
        have hk : k = 0 := Fin.ext (by omega)
        have hτ : τ = 1 := Subsingleton.elim τ 1
        subst hk; subst hτ; rfl
      right_inv := fun σ ↦ by
        ext i
        have hi : (i : ℕ) = 0 := Nat.lt_one_iff.mp i.2
        have hσ : (σ i : ℕ) = 0 := Nat.lt_one_iff.mp (σ i).2
        exact hi.trans hσ.symm }
  | _ + 1 =>
    (Equiv.prodCongr (Equiv.refl _) (Equiv.mulRight Fin.revPerm)).trans
      (Equiv.Perm.decomposeFin'.symm.trans (Equiv.mulRight Fin.revPerm))

private lemma insertLastPermEquiv_apply {N : ℕ} (p : Fin (N + 1) × Equiv.Perm (Fin N)) :
    insertLastPermEquiv N p = insertLastPerm p.1 p.2 := by
  cases N with
  | zero => rfl
  | succ n =>
    dsimp only [insertLastPermEquiv, insertLastPerm]
    ext i
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_mulRight]
    rw [Equiv.Perm.decomposeFin'_symm]
    rfl

/-- Permutation-to-determinant identity (`main.tex:664–668`): for any `N : ℕ` and
`A : Fin (N + 1) → Fin N → ℂ`,
$$
  \frac{1}{N!} \sum_{\sigma_1 \in \mathcal{P}_N} \sum_{\sigma_2 \in \mathcal{P}_{N+1}}
    (-1)^{\sigma_1 + \sigma_2} \prod_{j=1}^N A_{\sigma_2(j), \sigma_1(j)}
  = (1 + \partial_\xi)\det\bigl(A_{j,\ell} - \xi A_{N+1,\ell}\bigr)\big|_{\xi=0}.
$$ -/
theorem sum_perm_prod_eq_add_deriv_det {N : ℕ} (A : Fin (N + 1) → Fin N → ℂ) :
    ((N ! : ℂ)⁻¹) *
        ∑ σ₁ : Equiv.Perm (Fin N), ∑ σ₂ : Equiv.Perm (Fin (N + 1)),
          ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
            ∏ j : Fin N, A (σ₂ j.castSucc) (σ₁ j) =
      (rankOneRowShiftMatrix A 0).det +
        deriv (fun ξ ↦ (rankOneRowShiftMatrix A ξ).det) 0 := by
  have hsum_minor :
      ((N ! : ℂ)⁻¹) *
          ∑ σ₁ : Equiv.Perm (Fin N), ∑ σ₂ : Equiv.Perm (Fin (N + 1)),
            ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
              ∏ j : Fin N, A (σ₂ j.castSucc) (σ₁ j) =
        ∑ k : Fin (N + 1), (-1 : ℂ) ^ (N - (k : ℕ)) *
          (Matrix.of fun j l : Fin N ↦ A (k.succAbove j) l).det := by
    rw [Finset.sum_comm]
    have hdecomp :
        (∑ σ₂ : Equiv.Perm (Fin (N + 1)), ∑ σ₁ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
            ∏ j : Fin N, A (σ₂ j.castSucc) (σ₁ j)) =
        ∑ k : Fin (N + 1), ∑ τ : Equiv.Perm (Fin N), ∑ σ₁ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
            ((Equiv.Perm.sign (insertLastPerm k τ) : ℤ) : ℂ) *
              ∏ j : Fin N, A (insertLastPerm k τ j.castSucc) (σ₁ j) := by
      calc
        (∑ σ₂ : Equiv.Perm (Fin (N + 1)), ∑ σ₁ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
            ∏ j : Fin N, A (σ₂ j.castSucc) (σ₁ j))
            = ∑ p : Fin (N + 1) × Equiv.Perm (Fin N), ∑ σ₁ : Equiv.Perm (Fin N),
                ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
                  ((Equiv.Perm.sign (insertLastPermEquiv N p) : ℤ) : ℂ) *
                  ∏ j : Fin N, A (insertLastPermEquiv N p j.castSucc) (σ₁ j) :=
              (Equiv.sum_comp (insertLastPermEquiv N) fun σ₂ ↦
                ∑ σ₁ : Equiv.Perm (Fin N),
                  ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
                    ∏ j : Fin N, A (σ₂ j.castSucc) (σ₁ j)).symm
        _ = ∑ k : Fin (N + 1), ∑ τ : Equiv.Perm (Fin N), ∑ σ₁ : Equiv.Perm (Fin N),
              ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
                ((Equiv.Perm.sign (insertLastPerm k τ) : ℤ) : ℂ) *
                  ∏ j : Fin N, A (insertLastPerm k τ j.castSucc) (σ₁ j) := by
              simp only [insertLastPermEquiv_apply]
              exact Fintype.sum_prod_type _
    rw [hdecomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner :
        (∑ τ : Equiv.Perm (Fin N), ∑ σ₁ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
            ((Equiv.Perm.sign (insertLastPerm k τ) : ℤ) : ℂ) *
              ∏ j : Fin N, A (insertLastPerm k τ j.castSucc) (σ₁ j)) =
        (N ! : ℂ) * ((-1 : ℂ) ^ (N - (k : ℕ)) *
          (Matrix.of fun j l : Fin N ↦ A (k.succAbove j) l).det) := by
      have hterm : ∀ τ : Equiv.Perm (Fin N),
          (∑ σ₁ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
              ((Equiv.Perm.sign (insertLastPerm k τ) : ℤ) : ℂ) *
                ∏ j : Fin N, A (insertLastPerm k τ j.castSucc) (σ₁ j)) =
          (-1 : ℂ) ^ (N - (k : ℕ)) *
            (Matrix.of fun j l : Fin N ↦ A (k.succAbove j) l).det := by
        intro τ
        simp_rw [sign_insertLastPerm, insertLastPerm_castSucc]
        rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
        simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.of_apply]
        refine (Equiv.sum_comp (Equiv.mulRight τ) fun ρ ↦
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
            ((-1 : ℂ) ^ (N - (k : ℕ)) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            ∏ j : Fin N, A (k.succAbove (τ j)) (ρ j)).symm.trans ?_
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        have hsign_sq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        have hprod : (∏ j : Fin N, A (k.succAbove (τ j)) (ρ (τ j))) =
            ∏ i : Fin N, A (k.succAbove i) (ρ i) :=
          Equiv.prod_comp τ fun i ↦ A (k.succAbove i) (ρ i)
        simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply, map_mul,
          Units.val_mul, Int.cast_mul, hprod]
        calc
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ((-1 : ℂ) ^ (N - (k : ℕ)) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
              ∏ i : Fin N, A (k.succAbove i) (ρ i)
              = (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
                  ((-1 : ℂ) ^ (N - (k : ℕ)) *
                    (((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ i : Fin N, A (k.succAbove i) (ρ i))) := by
                ring
          _ = (-1 : ℂ) ^ (N - (k : ℕ)) *
                (((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ i : Fin N, A (k.succAbove i) (ρ i)) := by
                rw [hsign_sq, one_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hinner]
    have hfac : (N ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    field_simp [hfac]
  rw [hsum_minor]
  have hrhs :
      (rankOneRowShiftMatrix A 0).det +
          deriv (fun ξ ↦ (rankOneRowShiftMatrix A ξ).det) 0 =
        (Matrix.of fun j l : Fin N ↦ A j.castSucc l - A (Fin.last N) l).det := by
    have hmat : ∀ ξ : ℂ, rankOneRowShiftMatrix A ξ =
        (Matrix.of fun j l : Fin N ↦ A j.castSucc l) -
          ξ • (Matrix.of fun _ l : Fin N ↦ (1 : ℂ) * A (Fin.last N) l) := by
      intro ξ; ext j l; simp
    simp_rw [hmat]
    have h0 : (Matrix.of fun j l : Fin N ↦ A j.castSucc l) -
        (0 : ℂ) • (Matrix.of fun _ l : Fin N ↦ (1 : ℂ) * A (Fin.last N) l) =
        Matrix.of fun j l : Fin N ↦ A j.castSucc l := by ext j l; simp
    have h1 : (Matrix.of fun j l : Fin N ↦ A j.castSucc l) -
        (Matrix.of fun _ l : Fin N ↦ (1 : ℂ) * A (Fin.last N) l) =
        Matrix.of fun j l : Fin N ↦ A j.castSucc l - A (Fin.last N) l := by ext j l; simp
    have hadd := add_deriv_det_one_add_sub_rankOne
      ((Matrix.of fun j l : Fin N ↦ A j.castSucc l) - 1)
      (fun _ : Fin N ↦ (1 : ℂ)) (fun l : Fin N ↦ A (Fin.last N) l) 1
    dsimp only at hadd
    rw [add_sub_cancel, h1] at hadd
    simp only [sub_self, mul_zero, zero_add, zero_smul, sub_zero] at hadd
    have h1det : (1 : ℂ) * (Matrix.of fun j l : Fin N ↦ A j.castSucc l).det =
        (Matrix.of fun j l : Fin N ↦ A j.castSucc l).det := one_mul _
    rw [h1det] at hadd
    rw [h0]
    exact hadd
  rw [hrhs]
  cases N with
  | zero =>
    simp
  | succ n =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul, Fin.succAbove_last]
    have hrow_exp :
        (Matrix.of fun j l : Fin (n + 1) ↦ A j.castSucc l - A (Fin.last (n + 1)) l).det =
          (Matrix.of fun j l : Fin (n + 1) ↦ A j.castSucc l).det -
            ∑ m : Fin (n + 1),
              (Matrix.of fun j l : Fin (n + 1) ↦
                if j = m then A (Fin.last (n + 1)) l else A j.castSucc l).det := by
      rw [← Matrix.det_transpose, Matrix.det_apply, ← Matrix.det_transpose, Matrix.det_apply]
      simp only [Matrix.transpose_apply]
      have hprod : ∀ σ : Equiv.Perm (Fin (n + 1)),
          (∏ j : Fin (n + 1), (A j.castSucc (σ j) - A (Fin.last (n + 1)) (σ j))) =
            ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
              (∏ j ∈ Finset.univ \ s, A j.castSucc (σ j)) *
                (∏ j ∈ s, (-A (Fin.last (n + 1)) (σ j))) := by
        intro σ
        have hrew : (∏ j : Fin (n + 1), (A j.castSucc (σ j) - A (Fin.last (n + 1)) (σ j))) =
            ∏ j : Fin (n + 1), ((-A (Fin.last (n + 1)) (σ j)) + A j.castSucc (σ j)) :=
          Finset.prod_congr rfl fun j _ ↦ by ring
        rw [hrew, Finset.prod_add]
        refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
      simp_rw [Matrix.of_apply, hprod, Finset.smul_sum]
      rw [Finset.sum_comm]
      have hge2 : ∀ s ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, 2 ≤ s.card →
          (∑ σ : Equiv.Perm (Fin (n + 1)),
            Equiv.Perm.sign σ •
              ((∏ j ∈ Finset.univ \ s, A j.castSucc (σ j)) *
                (∏ j ∈ s, (-A (Fin.last (n + 1)) (σ j))))) = 0 := by
        intro s _ hs
        obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ :=
          Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hs)
        let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₁ i₂
        refine Finset.sum_involution (fun σ _ ↦ σ * τ) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _)
          (fun σ _ ↦ by simp [τ, mul_assoc])
        · intro σ _
          have hsign : Equiv.Perm.sign (σ * τ) = -Equiv.Perm.sign σ := by
            rw [map_mul, Equiv.Perm.sign_swap hne, mul_neg_one]
          have hout :
              (∏ j ∈ Finset.univ \ s, A j.castSucc ((σ * τ) j)) =
                ∏ j ∈ Finset.univ \ s, A j.castSucc (σ j) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hnot : j ∉ s := (Finset.mem_sdiff.mp hj).2
            have hfix : τ j = j :=
              Equiv.swap_apply_of_ne_of_ne (fun h ↦ hnot (h ▸ hi₁)) (fun h ↦ hnot (h ▸ hi₂))
            rw [Equiv.Perm.mul_apply, hfix]
          have hin :
              (∏ j ∈ s, (-A (Fin.last (n + 1)) ((σ * τ) j))) =
                ∏ j ∈ s, (-A (Fin.last (n + 1)) (σ j)) := by
            refine Finset.prod_nbij' (fun j ↦ τ j) (fun j ↦ τ j) ?_ ?_
              (fun j _ ↦ by simp [τ]) (fun j _ ↦ by simp [τ]) (fun j _ ↦ by simp)
            · intro j hj
              by_cases h1 : j = i₁
              · subst h1; simpa [τ] using hi₂
              · by_cases h2 : j = i₂
                · subst h2; simpa [τ] using hi₁
                · simpa [τ, Equiv.swap_apply_of_ne_of_ne h1 h2] using hj
            · intro j hj
              by_cases h1 : j = i₁
              · subst h1; simpa [τ] using hi₂
              · by_cases h2 : j = i₂
                · subst h2; simpa [τ] using hi₁
                · simpa [τ, Equiv.swap_apply_of_ne_of_ne h1 h2] using hj
          rw [hsign, hout, hin]
          simp only [Units.smul_def, Units.val_neg, Int.cast_neg, zsmul_eq_mul]
          ring
        · intro σ _ _ hfix
          have h1 : (σ * τ) i₁ = σ i₁ := congrFun (congrArg DFunLike.coe hfix) i₁
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ, Equiv.swap_apply_left] at h1
          exact hne (σ.injective h1).symm
      have hpow_split :
          (Finset.univ : Finset (Fin (n + 1))).powerset =
            ({∅} : Finset (Finset (Fin (n + 1)))) ∪
              ((Finset.univ : Finset (Fin (n + 1))).image singleton ∪
                (Finset.univ : Finset (Fin (n + 1))).powerset.filter (fun s ↦ 2 ≤ s.card)) := by
        ext s
        simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, true_iff]
        rcases Nat.lt_trichotomy s.card 1 with h0 | h1 | h2
        · left; exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
        · right; left
          obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h1
          exact ⟨m, hm.symm⟩
        · right; right; exact h2
      rw [hpow_split, Finset.sum_union, Finset.sum_union]
      · simp only [Finset.sum_singleton, Finset.sdiff_empty, Finset.prod_empty, mul_one]
        have hge2_sum :
            (∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.filter (fun s ↦ 2 ≤ s.card),
              ∑ σ : Equiv.Perm (Fin (n + 1)),
                Equiv.Perm.sign σ •
                  ((∏ j ∈ Finset.univ \ s, A j.castSucc (σ j)) *
                    (∏ j ∈ s, (-A (Fin.last (n + 1)) (σ j))))) = 0 :=
          Finset.sum_eq_zero fun s hs ↦
            hge2 s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
        rw [hge2_sum, add_zero, Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h),
          sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Matrix.det_transpose, Matrix.det_apply, ← Finset.sum_neg_distrib]
        simp only [Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← Finset.erase_eq, Finset.prod_singleton,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
        simp only [Matrix.of_apply, ↓reduceIte, Units.smul_def, zsmul_eq_mul]
        have herase :
            (∏ j ∈ Finset.univ.erase m,
                if j = m then A (Fin.last (n + 1)) (σ j) else A j.castSucc (σ j)) =
              ∏ j ∈ Finset.univ.erase m, A j.castSucc (σ j) :=
          Finset.prod_congr rfl fun j hj ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)
        rw [herase]
        ring
      · rw [Finset.disjoint_left]
        rintro s hs1 hs2
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hs1
        have hcard := (Finset.mem_filter.mp hs2).2
        simp at hcard
      · rw [Finset.disjoint_left]
        rintro s hs1 hs2
        rw [Finset.mem_singleton] at hs1
        subst hs1
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.card_empty] at hs2
        rcases hs2 with ⟨m, hm⟩ | h2
        · exact Finset.singleton_ne_empty m hm
        · omega
    rw [hrow_exp, sub_eq_add_neg]
    conv_lhs => rw [add_comm]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_le : (m : ℕ) ≤ n := Nat.le_of_lt_succ m.2
    let ψ : Equiv.Perm (Fin (n + 1)) :=
      { toFun := fun j ↦
          if h1 : (j : ℕ) = (m : ℕ) then ⟨n, Nat.lt_succ_self n⟩
          else if h2 : (j : ℕ) < (m : ℕ) then ⟨(j : ℕ), by omega⟩
          else ⟨(j : ℕ) - 1, by omega⟩
        invFun := fun i ↦
          if h1 : (i : ℕ) = n then m
          else if h2 : (i : ℕ) < (m : ℕ) then ⟨(i : ℕ), by omega⟩
          else ⟨(i : ℕ) + 1, by omega⟩
        left_inv := fun j ↦ by
          dsimp only
          by_cases h1 : (j : ℕ) = (m : ℕ)
          · simp only [h1, ↓reduceDIte]
            exact Fin.ext h1.symm
          · by_cases h2 : (j : ℕ) < (m : ℕ)
            · have hne_n : (j : ℕ) ≠ n := by omega
              simp [h1, h2, hne_n]
            · have hne_n : (j : ℕ) - 1 ≠ n := by omega
              have hnot_lt : ¬ ((j : ℕ) - 1 < (m : ℕ)) := by omega
              simp [h1, h2, hne_n, hnot_lt, Fin.ext_iff]
              omega
        right_inv := fun i ↦ by
          dsimp only
          by_cases h1 : (i : ℕ) = n
          · simp only [h1, ↓reduceDIte]
            exact Fin.ext h1.symm
          · by_cases h2 : (i : ℕ) < (m : ℕ)
            · have hne_m : (i : ℕ) ≠ (m : ℕ) := by omega
              simp [h1, h2, hne_m]
            · have hne_m : (i : ℕ) + 1 ≠ (m : ℕ) := by omega
              have hnot_lt : ¬ ((i : ℕ) + 1 < (m : ℕ)) := by omega
              simp [h1, h2, hne_m, hnot_lt] }
    have hψ_apply : ∀ j : Fin (n + 1),
        (m.castSucc).succAbove (ψ j) = if j = m then Fin.last (n + 1) else j.castSucc := by
      intro j
      by_cases hjm : j = m
      · subst hjm
        have hval : ψ j = ⟨n, Nat.lt_succ_self n⟩ := by
          simp only [ψ, Equiv.coe_fn_mk, ↓reduceDIte]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hval,
          Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hm_le)]
        exact Fin.ext rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjm)]
        have hne_val : (j : ℕ) ≠ (m : ℕ) := fun h ↦ hjm (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have hval : ψ j = ⟨(j : ℕ), by omega⟩ := by
            simp only [ψ, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
            rw [dite_eq_right fun h ↦ absurd h hne_val]
          rw [hval, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
        · have hnotlt : ¬ ((j : ℕ) < (m : ℕ)) := Nat.not_lt.mpr (Nat.le_of_lt hgt)
          have hval : ψ j = ⟨(j : ℕ) - 1, by omega⟩ := by
            simp only [ψ, Equiv.coe_fn_mk]
            rw [dite_eq_right fun h ↦ absurd h hne_val, dite_eq_right fun h ↦ absurd h hnotlt]
          have hle : m.castSucc ≤ (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1)).castSucc :=
            Fin.castSucc_le_castSucc_iff.mpr (by change (m : ℕ) ≤ (j : ℕ) - 1; omega)
          rw [hval, Fin.succAbove_of_le_castSucc _ _ hle]
          exact Fin.ext (by change ((j : ℕ) - 1) + 1 = (j : ℕ); omega)
    have hsubmat :
        (Matrix.of fun j l : Fin (n + 1) ↦
            if j = m then A (Fin.last (n + 1)) l else A j.castSucc l) =
          (Matrix.of fun j l : Fin (n + 1) ↦ A ((m.castSucc).succAbove j) l).submatrix ψ id := by
      ext j l
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, hψ_apply j]
      split_ifs <;> rfl
    rw [hsubmat, Matrix.det_permute]
    have hψ_symm : ψ.symm = insertLastPerm m (1 : Equiv.Perm (Fin n)) := by
      refine Equiv.ext fun i ↦ ?_
      rw [Equiv.symm_apply_eq]
      by_cases hi : i = Fin.last n
      · subst hi
        rw [insertLastPerm_last]
        simp only [ψ, Equiv.coe_fn_mk, ↓reduceDIte]
        exact Fin.ext rfl
      · have hlt_n : (i : ℕ) < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
          (fun h ↦ hi (Fin.ext h))
        let i₀ : Fin n := ⟨(i : ℕ), hlt_n⟩
        have hi_eq : i = i₀.castSucc := Fin.ext rfl
        rw [hi_eq, insertLastPerm_castSucc, Equiv.Perm.one_apply]
        simp only [ψ, Equiv.coe_fn_mk]
        rcases lt_or_ge (i₀ : ℕ) (m : ℕ) with hlt | hge
        · have hsucc : m.succAbove i₀ = i₀.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hlt)
          rw [hsucc]
          have hne : (i₀ : ℕ) ≠ (m : ℕ) := Nat.ne_of_lt hlt
          simp only [Fin.val_castSucc, hlt, ↓reduceDIte]
          rw [dite_eq_right fun h ↦ absurd h hne]
          exact Fin.ext rfl
        · have hsucc : m.succAbove i₀ = i₀.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hge)
          rw [hsucc]
          have hne : ((i₀.succ : Fin (n + 1)) : ℕ) ≠ (m : ℕ) := by
            simp only [Fin.val_succ]; omega
          have hnotlt : ¬ (((i₀.succ : Fin (n + 1)) : ℕ) < (m : ℕ)) := by
            simp only [Fin.val_succ]; omega
          rw [dite_eq_right fun h ↦ absurd h hne, dite_eq_right fun h ↦ absurd h hnotlt]
          exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
    have hψ_eq : ψ = (insertLastPerm m (1 : Equiv.Perm (Fin n))).symm := by
      rw [← hψ_symm]; rfl
    have hsign_ψ : ((Equiv.Perm.sign ψ : ℤ) : ℂ) = (-1 : ℂ) ^ (n - (m : ℕ)) := by
      rw [hψ_eq, Equiv.Perm.sign_symm, sign_insertLastPerm]
      simp
    rw [hsign_ψ]
    simp only [Fin.val_castSucc]
    have hpow_neg : (-1 : ℂ) ^ (n + 1 - (m : ℕ)) = -((-1 : ℂ) ^ (n - (m : ℕ))) := by
      have hm_le : (m : ℕ) ≤ n := Nat.le_of_lt_succ m.2
      rw [Nat.succ_sub hm_le, pow_succ]
      ring
    rw [hpow_neg]
    ring

/-- Cauchy-with-$\xi$ matrix $\mathcal{D}_{j,\ell}(\xi) = (\mu_j - \lambda_\ell)^{-1} -
\xi (\mu_{N+1} - \lambda_\ell)^{-1}$ from `main.tex:680`. -/
def cauchyShiftMatrix {N : ℕ} (mu : Fin (N + 1) → ℂ) (lam : Fin N → ℂ) (ξ : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  rankOneRowShiftMatrix (Matrix.of fun j l ↦ (mu j - lam l)⁻¹) ξ

/-- Unapplied defining equation for `cauchyShiftMatrix`. -/
theorem cauchyShiftMatrix_def {N : ℕ} :
    @cauchyShiftMatrix N = fun mu lam ξ ↦
      rankOneRowShiftMatrix (Matrix.of fun j l ↦ (mu j - lam l)⁻¹) ξ := by
  ext mu lam ξ j l; simp [cauchyShiftMatrix]

/-- Evaluation of `cauchyShiftMatrix`. -/
@[simp]
theorem cauchyShiftMatrix_apply {N : ℕ} (mu : Fin (N + 1) → ℂ) (lam : Fin N → ℂ) (ξ : ℂ)
    (j l : Fin N) :
    cauchyShiftMatrix mu lam ξ j l =
      (mu j.castSucc - lam l)⁻¹ - ξ * (mu (Fin.last N) - lam l)⁻¹ := by
  dsimp only [cauchyShiftMatrix, rankOneRowShiftMatrix]
  simp

/-- Space-time Tonks–Girardeau form factor $\mathcal{F}(x, t)$ in `main.tex:676`:
$$
  \mathcal{F}(x, t) = (2i)^N e^{it(E_\Lambda - E_{\mathcal{M}} - \eta)}
    e^{ix(\Lambda - \mathcal{M})}
    (1 + \partial_\xi)\det_N(\mathcal{D}_{j,\ell}(\xi))\big|_{\xi=0}.
$$ -/
def tgSpaceTimeFormFactor (x t eta : ℝ) {N : ℕ} (mu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) : ℂ :=
  let ELam : ℂ := ∑ j : Fin N, (lam j : ℂ) ^ 2
  let EMu : ℂ := ∑ j : Fin (N + 1), (mu j : ℂ) ^ 2
  let Lam : ℂ := ∑ j : Fin N, (lam j : ℂ)
  let Mu : ℂ := ∑ j : Fin (N + 1), (mu j : ℂ)
  let muc : Fin (N + 1) → ℂ := fun j ↦ (mu j : ℂ)
  let lamc : Fin N → ℂ := fun l ↦ (lam l : ℂ)
  (2 * Complex.I) ^ N *
    Complex.exp (Complex.I * (t : ℂ) * (ELam - EMu - (eta : ℂ))) *
    Complex.exp (Complex.I * (x : ℂ) * (Lam - Mu)) *
    ((cauchyShiftMatrix muc lamc 0).det +
      deriv (fun ξ ↦ (cauchyShiftMatrix muc lamc ξ).det) 0)

/-- Unapplied defining equation for `tgSpaceTimeFormFactor`. -/
theorem tgSpaceTimeFormFactor_def :
    @tgSpaceTimeFormFactor = fun (x t eta : ℝ) {N : ℕ} (mu : Fin (N + 1) → ℝ)
        (lam : Fin N → ℝ) ↦
      let ELam : ℂ := ∑ j : Fin N, (lam j : ℂ) ^ 2
      let EMu : ℂ := ∑ j : Fin (N + 1), (mu j : ℂ) ^ 2
      let Lam : ℂ := ∑ j : Fin N, (lam j : ℂ)
      let Mu : ℂ := ∑ j : Fin (N + 1), (mu j : ℂ)
      let muc : Fin (N + 1) → ℂ := fun j ↦ (mu j : ℂ)
      let lamc : Fin N → ℂ := fun l ↦ (lam l : ℂ)
      (2 * Complex.I) ^ N *
        Complex.exp (Complex.I * (t : ℂ) * (ELam - EMu - (eta : ℂ))) *
        Complex.exp (Complex.I * (x : ℂ) * (Lam - Mu)) *
        ((cauchyShiftMatrix muc lamc 0).det +
          deriv (fun ξ ↦ (cauchyShiftMatrix muc lamc ξ).det) 0) := by
  ext x t eta N mu lam; simp [tgSpaceTimeFormFactor]

/-- Evaluation of `tgSpaceTimeFormFactor`. -/
@[simp]
theorem tgSpaceTimeFormFactor_apply (x t eta : ℝ) {N : ℕ} (mu : Fin (N + 1) → ℝ)
    (lam : Fin N → ℝ) :
    tgSpaceTimeFormFactor x t eta mu lam =
      (2 * Complex.I) ^ N *
        Complex.exp (Complex.I * (t : ℂ) *
          ((∑ j : Fin N, (lam j : ℂ) ^ 2) - (∑ j : Fin (N + 1), (mu j : ℂ) ^ 2) - (eta : ℂ))) *
        Complex.exp (Complex.I * (x : ℂ) *
          ((∑ j : Fin N, (lam j : ℂ)) - (∑ j : Fin (N + 1), (mu j : ℂ)))) *
        ((cauchyShiftMatrix (fun j ↦ (mu j : ℂ)) (fun l ↦ (lam l : ℂ)) 0).det +
          deriv (fun ξ ↦
            (cauchyShiftMatrix (fun j ↦ (mu j : ℂ)) (fun l ↦ (lam l : ℂ)) ξ).det) 0) := by
  simp [tgSpaceTimeFormFactor]

/-- Permutation-sum expansion of `tgSpaceTimeFormFactor` (`main.tex:655, 676`). -/
theorem tgSpaceTimeFormFactor_eq_sum_perm (x t eta : ℝ) {N : ℕ} (mu : Fin (N + 1) → ℝ)
    (lam : Fin N → ℝ) :
    tgSpaceTimeFormFactor x t eta mu lam =
      ((2 * Complex.I) ^ N / (N ! : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) *
          ((∑ j : Fin N, (lam j : ℂ) ^ 2) - (∑ j : Fin (N + 1), (mu j : ℂ) ^ 2) - (eta : ℂ))) *
        Complex.exp (Complex.I * (x : ℂ) *
          ((∑ j : Fin N, (lam j : ℂ)) - (∑ j : Fin (N + 1), (mu j : ℂ)))) *
        ∑ σ₁ : Equiv.Perm (Fin N), ∑ σ₂ : Equiv.Perm (Fin (N + 1)),
          ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
            ∏ j : Fin N, ((mu (σ₂ j.castSucc) : ℂ) - (lam (σ₁ j) : ℂ))⁻¹ := by
  rw [tgSpaceTimeFormFactor_apply, cauchyShiftMatrix_def,
    ← sum_perm_prod_eq_add_deriv_det
      (Matrix.of fun j l ↦ ((mu j : ℂ) - (lam l : ℂ))⁻¹)]
  simp only [Matrix.of_apply, div_eq_mul_inv]
  ring


/-! ### Spatial Overlap Integral and Exact $N = 1$ Correlator (`main.tex:637, 646–656, 691–693`) -/

open Filter MeasureTheory
open scoped Topology

/-- Abel-regularized spatial overlap integral ($\varepsilon > 0$) bridging the $(N + 1)$-body
and $N$-body Tonks–Girardeau wave functions (`main.tex:637, 646`).
Note: `main.tex:637` misprints $\sqrt{N - 1}$ and $N - 1$ integration variables; the
normalized $(N + 1)$- and $N$-body wave functions carry $1/\sqrt{(N + 1)!}$ and $1/\sqrt{N!}$,
so the overlap normalization $\sqrt{N + 1}$ produces the exact $1 / N!$ prefactor in
`main.tex:646`. -/
def tgOverlapIntegralReg (ε x : ℝ) {N : ℕ} (mu : Fin (N + 1) → ℝ)
    (lam : Fin N → ℝ) : ℂ :=
  (Real.sqrt ((N + 1 : ℕ) : ℝ) : ℂ) *
    ∫ y : Fin N → ℝ,
      (∏ j : Fin N, (Real.exp (-ε * |x - y j|) : ℂ)) *
        star (tgWavefunction mu (Fin.snoc y x)) * tgWavefunction lam y

/-- Unapplied defining equation for `tgOverlapIntegralReg`. -/
theorem tgOverlapIntegralReg_def :
    @tgOverlapIntegralReg = fun (ε x : ℝ) {N : ℕ} (mu : Fin (N + 1) → ℝ)
        (lam : Fin N → ℝ) ↦
      (Real.sqrt ((N + 1 : ℕ) : ℝ) : ℂ) *
        ∫ y : Fin N → ℝ,
          (∏ j : Fin N, (Real.exp (-ε * |x - y j|) : ℂ)) *
            star (tgWavefunction mu (Fin.snoc y x)) * tgWavefunction lam y := by
  ext ε x N mu lam; simp [tgOverlapIntegralReg]

/-- Evaluation of `tgOverlapIntegralReg`. -/
@[simp]
theorem tgOverlapIntegralReg_apply (ε x : ℝ) {N : ℕ} (mu : Fin (N + 1) → ℝ)
    (lam : Fin N → ℝ) :
    tgOverlapIntegralReg ε x mu lam =
      (Real.sqrt ((N + 1 : ℕ) : ℝ) : ℂ) *
        ∫ y : Fin N → ℝ,
          (∏ j : Fin N, (Real.exp (-ε * |x - y j|) : ℂ)) *
            star (tgWavefunction mu (Fin.snoc y x)) * tgWavefunction lam y := by
  simp [tgOverlapIntegralReg]

/-- The union of coordinate-equality hyperplanes $\{y \in \mathbb{R}^N \mid \exists i \ne j,\,
y_i = y_j\}$ has zero $N$-dimensional Lebesgue measure. -/
theorem volume_hyperplane_not_pairwise_zero (N : ℕ) :
    MeasureTheory.volume {y : Fin N → ℝ | ¬ Pairwise fun i j : Fin N ↦ y i ≠ y j} = 0 := by
  have hsub : {y : Fin N → ℝ | ¬ Pairwise fun i j : Fin N ↦ y i ≠ y j} ⊆
      ⋃ p : {p : Fin N × Fin N // p.1 ≠ p.2}, {y : Fin N → ℝ | y p.1.1 = y p.1.2} := by
    intro y hy
    simp only [Pairwise, ne_eq, not_forall, not_not, Set.mem_ofPred_eq] at hy
    obtain ⟨i, j, hij, heq⟩ := hy
    exact Set.mem_iUnion.mpr ⟨⟨(i, j), hij⟩, heq⟩
  refine measure_mono_null hsub (measure_iUnion_null fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)
  let lin : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ y i - y j
      map_add' := fun a b ↦ by simp; ring
      map_smul' := fun c a ↦ by simp; ring }
  have hker : {y : Fin N → ℝ | y i = y j} = (LinearMap.ker lin : Set (Fin N → ℝ)) := by
    ext y; simp [lin, sub_eq_zero]
  have hne : LinearMap.ker lin ≠ ⊤ := by
    intro htop
    have h0 : lin (Pi.single i 1) = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
    simp [lin, hij.symm] at h0
  rw [hker]
  exact Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker lin) hne

/-- Off the coordinate-equality hyperplanes, the product of the $(N + 1)$-body and $N$-body sign
kernels at `Fin.snoc y x` collapses to $\prod_{j=1}^N \mathrm{sgn}(x - y_j)$ (`main.tex:646`). -/
theorem sign_snoc_mul_sign_ae (N : ℕ) (x : ℝ) :
    ∀ᵐ y : Fin N → ℝ,
      (∏ j : Fin (N + 1), ∏ l ∈ Finset.Iio j,
          (Real.sign ((Fin.snoc y x : Fin (N + 1) → ℝ) j -
            (Fin.snoc y x : Fin (N + 1) → ℝ) l) : ℂ)) *
        (∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (y j - y l) : ℂ)) =
      ∏ j : Fin N, (Real.sign (x - y j) : ℂ) := by
  have hae : ∀ᵐ y : Fin N → ℝ, Pairwise fun i j : Fin N ↦ y i ≠ y j :=
    ae_iff.mpr (volume_hyperplane_not_pairwise_zero N)
  filter_upwards [hae] with y hy
  rw [Fin.prod_univ_castSucc]
  have hcast :
      (∏ j : Fin N, ∏ l ∈ Finset.Iio j.castSucc,
          (Real.sign ((Fin.snoc y x : Fin (N + 1) → ℝ) j.castSucc -
            (Fin.snoc y x : Fin (N + 1) → ℝ) l) : ℂ)) =
        ∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (y j - y l) : ℂ) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have himg : Finset.Iio j.castSucc = (Finset.Iio j).image Fin.castSucc := by
      ext l
      simp only [Finset.mem_Iio, Finset.mem_image, Fin.lt_def]
      exact ⟨fun hl ↦ ⟨⟨l.1, Nat.lt_trans hl j.2⟩, hl, Fin.ext rfl⟩,
        fun ⟨_, hl₀, h⟩ ↦ h ▸ hl₀⟩
    rw [himg, Finset.prod_image (fun a _ b _ h ↦ Fin.castSucc_injective N h)]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp [Fin.snoc_castSucc]
  have hlast :
      (∏ l ∈ Finset.Iio (Fin.last N),
          (Real.sign ((Fin.snoc y x : Fin (N + 1) → ℝ) (Fin.last N) -
            (Fin.snoc y x : Fin (N + 1) → ℝ) l) : ℂ)) =
        ∏ j : Fin N, (Real.sign (x - y j) : ℂ) := by
    have himg : Finset.Iio (Fin.last N) = Finset.univ.image Fin.castSucc := by
      ext l
      simp only [Finset.mem_Iio, Finset.mem_image, Finset.mem_univ, true_and, Fin.lt_def,
        Fin.val_last]
      exact ⟨fun hl ↦ ⟨⟨l.1, hl⟩, Fin.ext rfl⟩, fun ⟨l₀, hl₀⟩ ↦ hl₀ ▸ l₀.2⟩
    rw [himg, Finset.prod_image (fun a _ b _ h ↦ Fin.castSucc_injective N h)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Fin.snoc_last, Fin.snoc_castSucc]
  rw [hcast, hlast, mul_assoc, mul_comm (∏ j : Fin N, (Real.sign (x - y j) : ℂ)), ← mul_assoc]
  have hsq :
      (∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (y j - y l) : ℂ)) *
          (∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (y j - y l) : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l hl ↦ ?_
    have hne : y j - y l ≠ 0 := sub_ne_zero.mpr (hy (Finset.mem_Iio.mp hl).ne')
    rcases Real.sign_apply_eq_of_ne_zero (y j - y l) hne with h | h <;> simp [h]
  rw [hsq, one_mul]

private lemma integrable_exp_neg_abs {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (-ε * |x - u|)) := by
  have h0 : Integrable (fun v : ℝ ↦ Real.exp (-ε * |v|)) := by
    have h1 : IntegrableOn (fun v : ℝ ↦ Real.exp (-ε * |v|)) (Set.Iic 0) :=
      (integrableOn_exp_mul_Iic hε 0).congr_fun
        (fun v hv ↦ by simp [abs_of_nonpos hv]) measurableSet_Iic
    have h2 : IntegrableOn (fun v : ℝ ↦ Real.exp (-ε * |v|)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).congr_fun
        (fun v hv ↦ by simp [abs_of_pos hv]) measurableSet_Ioi
    simpa [Set.Iic_union_Ioi] using h1.union h2
  simpa only [abs_sub_comm] using h0.comp_sub_right x

private lemma integral_exp_neg_abs_mul_sign_mul_exp {ε : ℝ} (hε : 0 < ε) (x ω : ℝ) :
    ∫ u : ℝ, (Real.exp (-ε * |x - u|) * Real.sign (x - u) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ)) =
      Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
        (2 * Complex.I * (ω : ℂ) / ((ε : ℂ) ^ 2 + (ω : ℂ) ^ 2)) := by
  rw [← integral_add_right_eq_self _ x]
  have hrew :
      (fun v : ℝ ↦ (Real.exp (-ε * |x - (v + x)|) * Real.sign (x - (v + x)) : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * ((v + x : ℝ) : ℂ))) =
        fun v : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
          ((Real.exp (-ε * |v|) * (-Real.sign v) : ℂ) *
            Complex.exp (-Complex.I * (ω : ℂ) * (v : ℂ))) := by
    ext v
    rw [show x - (v + x) = -v by ring, abs_neg, Real.sign_neg]
    push_cast
    rw [show -Complex.I * (ω : ℂ) * ((v : ℂ) + (x : ℂ)) =
        (-Complex.I * (ω : ℂ) * (x : ℂ)) + (-Complex.I * (ω : ℂ) * (v : ℂ)) by ring,
      Complex.exp_add]
    ring
  rw [hrew, integral_const_mul]
  congr 1
  set f : ℝ → ℂ := fun v ↦
    (Real.exp (-ε * |v|) * (-Real.sign v) : ℂ) *
      Complex.exp (-Complex.I * (ω : ℂ) * (v : ℂ))
  have ha1 : 0 < ((ε : ℂ) - Complex.I * (ω : ℂ)).re := by simpa using hε
  have ha2 : (-(ε : ℂ) - Complex.I * (ω : ℂ)).re < 0 := by simpa using neg_lt_zero.mpr hε
  have hf_left_eq : Set.EqOn f (fun v ↦ Complex.exp (((ε : ℂ) - Complex.I * (ω : ℂ)) * v))
      (Set.Iio 0) := by
    intro v hv
    dsimp only [f]
    rw [abs_of_neg hv, Real.sign_of_neg hv]
    push_cast
    rw [neg_neg, mul_one, ← Complex.exp_add]
    congr 1; ring
  have hf_right_eq : Set.EqOn f (fun v ↦ -Complex.exp ((-(ε : ℂ) - Complex.I * (ω : ℂ)) * v))
      (Set.Ioi 0) := by
    intro v hv
    dsimp only [f]
    rw [abs_of_pos hv, Real.sign_of_pos hv]
    push_cast
    rw [mul_neg_one, neg_mul, ← Complex.exp_add]
    congr 2; ring
  have hf_left : IntegrableOn f (Set.Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact ((integrableOn_exp_mul_complex_Iic ha1 0).mono_set
      Set.Iio_subset_Iic_self).congr_fun hf_left_eq.symm measurableSet_Iio
  have hf_right : IntegrableOn f (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi ha2 0).neg.congr_fun hf_right_eq.symm measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi hf_left hf_right, integral_Iic_eq_integral_Iio]
  have hint_left : (∫ v in Set.Iio 0, f v) = 1 / ((ε : ℂ) - Complex.I * (ω : ℂ)) := by
    rw [setIntegral_congr_fun measurableSet_Iio hf_left_eq, ← integral_Iic_eq_integral_Iio,
      integral_exp_mul_complex_Iic ha1 0]
    simp
  have hint_right : (∫ v in Set.Ioi 0, f v) = -(1 / ((ε : ℂ) + Complex.I * (ω : ℂ))) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hf_right_eq, integral_neg,
      integral_exp_mul_complex_Ioi ha2 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hne : (ε : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hne' : -(ε : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
      rw [show -(ε : ℂ) - Complex.I * (ω : ℂ) = -((ε : ℂ) + Complex.I * (ω : ℂ)) by ring]
      exact neg_ne_zero.mpr hne
    field_simp [hne, hne']; ring
  rw [hint_left, hint_right]
  have hne1 : (ε : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne2 : (ε : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hsq : (ε : ℂ) ^ 2 + (ω : ℂ) ^ 2 =
      ((ε : ℂ) - Complex.I * (ω : ℂ)) * ((ε : ℂ) + Complex.I * (ω : ℂ)) := by
    rw [show (ω : ℂ) ^ 2 = -(Complex.I * (ω : ℂ)) ^ 2 by rw [mul_pow, Complex.I_sq]; ring]
    ring
  have hne3 : (ε : ℂ) ^ 2 + (ω : ℂ) ^ 2 ≠ 0 := hsq ▸ mul_ne_zero hne1 hne2
  field_simp [hne1, hne2, hne3]
  rw [hsq]; ring

/-- Explicit permutation-sum evaluation of `tgOverlapIntegralReg` for $\varepsilon > 0$
(`main.tex:646–656`). -/
theorem tgOverlapIntegralReg_eq {ε : ℝ} (hε : 0 < ε) (x : ℝ) {N : ℕ}
    (mu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) :
    tgOverlapIntegralReg ε x mu lam =
      ((2 * Complex.I) ^ N / (N ! : ℂ)) *
        Complex.exp (Complex.I * (x : ℂ) *
          ((∑ j : Fin N, (lam j : ℂ)) - (∑ j : Fin (N + 1), (mu j : ℂ)))) *
        ∑ σ₁ : Equiv.Perm (Fin N), ∑ σ₂ : Equiv.Perm (Fin (N + 1)),
          ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
            ∏ j : Fin N, ((mu (σ₂ j.castSucc) : ℂ) - (lam (σ₁ j) : ℂ)) /
              ((ε : ℂ) ^ 2 + ((mu (σ₂ j.castSucc) : ℂ) - (lam (σ₁ j) : ℂ)) ^ 2) := by
  rw [tgOverlapIntegralReg_apply]
  let c₀ : ℂ := ((Real.sqrt ((N + 1)! : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N ! : ℝ) : ℂ)⁻¹)
  let g : Equiv.Perm (Fin N) → Equiv.Perm (Fin (N + 1)) → Fin N → ℝ → ℂ :=
    fun σ₁ σ₂ j u ↦
      (Real.exp (-ε * |x - u|) * Real.sign (x - u) : ℂ) *
        Complex.exp (-Complex.I * ((mu (σ₂ j.castSucc) - lam (σ₁ j) : ℝ) : ℂ) * (u : ℂ))
  let term : Equiv.Perm (Fin N) → Equiv.Perm (Fin (N + 1)) → (Fin N → ℝ) → ℂ :=
    fun σ₁ σ₂ y ↦
      ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
        Complex.exp (-Complex.I * (x : ℂ) * (mu (σ₂ (Fin.last N)) : ℂ)) *
        ∏ j : Fin N, g σ₁ σ₂ j (y j)
  have hint_g : ∀ σ₁ σ₂ j, Integrable (g σ₁ σ₂ j) := by
    intro σ₁ σ₂ j
    have hsign_eq : (fun u : ℝ ↦ Real.sign (x - u)) =
        fun u : ℝ ↦ if x - u < 0 then (-1 : ℝ) else if 0 < x - u then 1 else 0 := by
      ext u
      rcases lt_trichotomy (x - u) 0 with h | h | h
      · simp [Real.sign_of_neg h, h]
      · simp [h]
      · simp [Real.sign_of_pos h, h, h.not_gt]
    have hmeas_sign : Measurable (fun u : ℝ ↦ Real.sign (x - u)) := by
      rw [hsign_eq]
      exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
          measurable_const)
    have hm1 : Measurable (fun u : ℝ ↦ Real.exp (-ε * |x - u|)) :=
      Continuous.measurable (by fun_prop)
    have hm2 : Measurable (fun u : ℝ ↦
        Complex.exp (-Complex.I * ((mu (σ₂ j.castSucc) - lam (σ₁ j) : ℝ) : ℂ) * (u : ℂ))) :=
      Continuous.measurable (by fun_prop)
    have hmeas : Measurable (g σ₁ σ₂ j) :=
      ((Complex.continuous_ofReal.measurable.comp hm1).mul
        (Complex.continuous_ofReal.measurable.comp hmeas_sign)).mul hm2
    refine (integrable_exp_neg_abs hε x).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    dsimp only [g]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show -Complex.I * ((mu (σ₂ j.castSucc) - lam (σ₁ j) : ℝ) : ℂ) * (u : ℂ) =
        ((-((mu (σ₂ j.castSucc) - lam (σ₁ j)) * u) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsign_le : |Real.sign (x - u)| ≤ 1 := by
      rcases Real.sign_apply_eq (x - u) with h | h | h <;> simp [h]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hsign_le
  have hint_term : ∀ σ₁ σ₂, Integrable (term σ₁ σ₂) := fun σ₁ σ₂ ↦
    (Integrable.fin_nat_prod (fun j ↦ hint_g σ₁ σ₂ j)).const_mul _
  have hintegrand :
      (fun y : Fin N → ℝ ↦
          (∏ j : Fin N, (Real.exp (-ε * |x - y j|) : ℂ)) *
            star (tgWavefunction mu (Fin.snoc y x)) * tgWavefunction lam y) =ᵐ[volume]
        fun y : Fin N → ℝ ↦
          c₀ * ∑ σ₁ : Equiv.Perm (Fin N), ∑ σ₂ : Equiv.Perm (Fin (N + 1)), term σ₁ σ₂ y := by
    filter_upwards [sign_snoc_mul_sign_ae N x] with y hy
    rw [tgWavefunction_apply, tgWavefunction_apply]
    simp only [Complex.star_def, map_mul, map_inv₀, map_prod, map_sum, Complex.conj_ofReal,
      map_intCast, ← Complex.exp_conj, Complex.conj_I]
    set E : ℂ := ∏ j : Fin N, (Real.exp (-ε * |x - y j|) : ℂ)
    set Sg₁ : ℂ := ∏ j : Fin (N + 1), ∏ l ∈ Finset.Iio j,
      (Real.sign ((Fin.snoc y x : Fin (N + 1) → ℝ) j -
        (Fin.snoc y x : Fin (N + 1) → ℝ) l) : ℂ)
    set Sg₂ : ℂ := ∏ j : Fin N, ∏ l ∈ Finset.Iio j, (Real.sign (y j - y l) : ℂ)
    have hreord :
        E * ((Real.sqrt ((N + 1)! : ℝ) : ℂ)⁻¹ * Sg₁ *
            ∑ σ₂ : Equiv.Perm (Fin (N + 1)), ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
              Complex.exp (-Complex.I * ∑ j : Fin (N + 1),
                ((Fin.snoc y x : Fin (N + 1) → ℝ) j : ℂ) * (mu (σ₂ j) : ℂ))) *
            ((Real.sqrt (N ! : ℝ) : ℂ)⁻¹ * Sg₂ *
            ∑ σ₁ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin N, (y j : ℂ) * (lam (σ₁ j) : ℂ))) =
          c₀ * (E * (Sg₁ * Sg₂)) *
            ((∑ σ₁ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin N, (y j : ℂ) * (lam (σ₁ j) : ℂ))) *
              ∑ σ₂ : Equiv.Perm (Fin (N + 1)), ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
                Complex.exp (-Complex.I * ∑ j : Fin (N + 1),
                  ((Fin.snoc y x : Fin (N + 1) → ℝ) j : ℂ) * (mu (σ₂ j) : ℂ))) := by
      dsimp only [c₀]; ring
    rw [hreord, hy]
    dsimp only [E]
    rw [← Finset.prod_mul_distrib, mul_assoc c₀, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    dsimp only [term, g]
    have hexp_split :
        Complex.exp (Complex.I * ∑ j : Fin N, (y j : ℂ) * (lam (σ₁ j) : ℂ)) *
            Complex.exp (-Complex.I * ∑ j : Fin (N + 1),
              ((Fin.snoc y x : Fin (N + 1) → ℝ) j : ℂ) * (mu (σ₂ j) : ℂ)) =
          Complex.exp (-Complex.I * (x : ℂ) * (mu (σ₂ (Fin.last N)) : ℂ)) *
            ∏ j : Fin N, Complex.exp (-Complex.I *
              ((mu (σ₂ j.castSucc) - lam (σ₁ j) : ℝ) : ℂ) * (y j : ℂ)) := by
      rw [Fin.sum_univ_castSucc, Fin.snoc_last, mul_add, Complex.exp_add,
        ← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [Fin.snoc_castSucc, Finset.mul_sum]
      rw [← add_assoc, ← Finset.sum_add_distrib,
        add_comm (-Complex.I * (x : ℂ) * (mu (σ₂ (Fin.last N)) : ℂ))]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
      · ring
    rw [show (∏ j : Fin N, (Real.exp (-ε * |x - y j|) : ℂ) * (Real.sign (x - y j) : ℂ)) *
          (((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin N, (y j : ℂ) * (lam (σ₁ j) : ℂ)) *
            (((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
              Complex.exp (-Complex.I * ∑ j : Fin (N + 1),
                ((Fin.snoc y x : Fin (N + 1) → ℝ) j : ℂ) * (mu (σ₂ j) : ℂ)))) =
        ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
          ((Complex.exp (Complex.I * ∑ j : Fin N, (y j : ℂ) * (lam (σ₁ j) : ℂ)) *
            Complex.exp (-Complex.I * ∑ j : Fin (N + 1),
              ((Fin.snoc y x : Fin (N + 1) → ℝ) j : ℂ) * (mu (σ₂ j) : ℂ))) *
            ∏ j : Fin N, (Real.exp (-ε * |x - y j|) : ℂ) * (Real.sign (x - y j) : ℂ)) by ring,
      hexp_split]
    simp_rw [Finset.prod_mul_distrib]
    ring
  rw [integral_congr_ae hintegrand, integral_const_mul,
    integral_finsetSum _ fun σ₁ _ ↦ integrable_finsetSum _ fun σ₂ _ ↦ hint_term σ₁ σ₂]
  simp_rw [integral_finsetSum _ fun σ₂ _ ↦ hint_term _ σ₂]
  have heval : ∀ (σ₁ : Equiv.Perm (Fin N)) (σ₂ : Equiv.Perm (Fin (N + 1))),
      (∫ y : Fin N → ℝ, term σ₁ σ₂ y) =
        (2 * Complex.I) ^ N *
          Complex.exp (Complex.I * (x : ℂ) *
            ((∑ j : Fin N, (lam j : ℂ)) - (∑ j : Fin (N + 1), (mu j : ℂ)))) *
          (((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
            ∏ j : Fin N, ((mu (σ₂ j.castSucc) : ℂ) - (lam (σ₁ j) : ℂ)) /
              ((ε : ℂ) ^ 2 + ((mu (σ₂ j.castSucc) : ℂ) - (lam (σ₁ j) : ℂ)) ^ 2)) := by
    intro σ₁ σ₂
    dsimp only [term]
    rw [integral_const_mul, MeasureTheory.integral_fin_nat_prod_volume_eq_prod]
    simp_rw [g, integral_exp_neg_abs_mul_sign_mul_exp hε x, Finset.prod_mul_distrib]
    have hprod2 :
        (∏ j : Fin N,
            2 * Complex.I * ((mu (σ₂ j.castSucc) - lam (σ₁ j) : ℝ) : ℂ) /
              ((ε : ℂ) ^ 2 + ((mu (σ₂ j.castSucc) - lam (σ₁ j) : ℝ) : ℂ) ^ 2)) =
          (2 * Complex.I) ^ N *
            ∏ j : Fin N, ((mu (σ₂ j.castSucc) : ℂ) - (lam (σ₁ j) : ℂ)) /
              ((ε : ℂ) ^ 2 + ((mu (σ₂ j.castSucc) : ℂ) - (lam (σ₁ j) : ℂ)) ^ 2) := by
      simp_rw [mul_div_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      rw [← mul_pow]
      push_cast; rfl
    have hexp_x :
        Complex.exp (-Complex.I * (x : ℂ) * (mu (σ₂ (Fin.last N)) : ℂ)) *
            ∏ j : Fin N,
              Complex.exp (-Complex.I * ((mu (σ₂ j.castSucc) - lam (σ₁ j) : ℝ) : ℂ) *
                (x : ℂ)) =
          Complex.exp (Complex.I * (x : ℂ) *
            ((∑ j : Fin N, (lam j : ℂ)) - (∑ j : Fin (N + 1), (mu j : ℂ)))) := by
      rw [← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      rw [← Equiv.sum_comp σ₁ (fun k ↦ (lam k : ℂ)),
        ← Equiv.sum_comp σ₂ (fun k ↦ (mu k : ℂ)), Fin.sum_univ_castSucc]
      push_cast
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hprod2, ← hexp_x]
    ring
  simp_rw [heval, ← Finset.mul_sum]
  have hpref : (Real.sqrt ((N + 1 : ℕ) : ℝ) : ℂ) * c₀ = (N ! : ℂ)⁻¹ := by
    dsimp only [c₀]
    have hreal : Real.sqrt ((N + 1 : ℕ) : ℝ) *
        ((Real.sqrt ((N + 1)! : ℝ))⁻¹ * (Real.sqrt (N ! : ℝ))⁻¹) = (N ! : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg (N + 1))]
      have h1 : (Real.sqrt ((N + 1 : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have h2 : (Real.sqrt (N ! : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N))).ne'
      field_simp [h1, h2]
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    have hc := congrArg (Complex.ofReal : ℝ → ℂ) hreal
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] at hc
    exact hc
  rw [← mul_assoc, hpref]; ring

/-- As the Abel regulator $\varepsilon \to 0^+$, the regularized overlap integral converges to the
equal-time space-time form factor $\mathcal{F}(x, 0)$ whenever the rapidity sets $\{\mu\}$ and
$\{\lambda\}$ are disjoint (`main.tex:655–656, 676`). -/
theorem tendsto_tgOverlapIntegralReg (x eta : ℝ) {N : ℕ} {mu : Fin (N + 1) → ℝ}
    {lam : Fin N → ℝ} (hdisj : ∀ j l, mu j ≠ lam l) :
    Tendsto (fun ε : ℝ ↦ tgOverlapIntegralReg ε x mu lam) (𝓝[>] 0)
      (𝓝 (tgSpaceTimeFormFactor x 0 eta mu lam)) := by
  let G : ℝ → ℂ := fun ε ↦
    ((2 * Complex.I) ^ N / (N ! : ℂ)) *
      Complex.exp (Complex.I * (x : ℂ) *
        ((∑ j : Fin N, (lam j : ℂ)) - (∑ j : Fin (N + 1), (mu j : ℂ)))) *
      ∑ σ₁ : Equiv.Perm (Fin N), ∑ σ₂ : Equiv.Perm (Fin (N + 1)),
        ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
          ∏ j : Fin N, ((mu (σ₂ j.castSucc) : ℂ) - (lam (σ₁ j) : ℂ)) /
            ((ε : ℂ) ^ 2 + ((mu (σ₂ j.castSucc) : ℂ) - (lam (σ₁ j) : ℂ)) ^ 2)
  have hev : (fun ε : ℝ ↦ tgOverlapIntegralReg ε x mu lam) =ᶠ[𝓝[>] 0] G := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact tgOverlapIntegralReg_eq hε x mu lam
  have hG0 : G 0 = tgSpaceTimeFormFactor x 0 eta mu lam := by
    rw [tgSpaceTimeFormFactor_eq_sum_perm x 0 eta mu lam]
    simp only [G, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hω : (mu (σ₂ j.castSucc) : ℂ) - (lam (σ₁ j) : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (mt Complex.ofReal_inj.mp (hdisj (σ₂ j.castSucc) (σ₁ j)))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    field_simp [hω]
  have hG_cont : ContinuousAt G 0 := by
    refine ContinuousAt.const_mul ?_ _
    refine tendsto_finsetSum _ fun σ₁ _ ↦
      tendsto_finsetSum _ fun σ₂ _ ↦ ContinuousAt.const_mul ?_ _
    refine tendsto_finsetProd _ fun j _ ↦ ?_
    have hω : (mu (σ₂ j.castSucc) : ℂ) - (lam (σ₁ j) : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (mt Complex.ofReal_inj.mp (hdisj (σ₂ j.castSucc) (σ₁ j)))
    refine continuousAt_const.div
      ((Complex.continuous_ofReal.continuousAt.pow 2).add continuousAt_const) ?_
    simpa using pow_ne_zero 2 hω
  rw [← hG0]
  exact (hG_cont.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Bilinear form-factor product $\mathcal{F}(x, t)\mathcal{F}^*(0, 0)$ (`main.tex:691–693`). -/
theorem tgSpaceTimeFormFactor_mul_star_zero (x t eta : ℝ) {N : ℕ}
    (mu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) :
    tgSpaceTimeFormFactor x t eta mu lam *
        star (tgSpaceTimeFormFactor 0 0 eta mu lam) =
      (4 : ℂ) ^ N *
        Complex.exp (Complex.I * (t : ℂ) *
          ((∑ j : Fin N, (lam j : ℂ) ^ 2) - (∑ j : Fin (N + 1), (mu j : ℂ) ^ 2) -
            (eta : ℂ))) *
        Complex.exp (Complex.I * (x : ℂ) *
          ((∑ j : Fin N, (lam j : ℂ)) - (∑ j : Fin (N + 1), (mu j : ℂ)))) *
        ((‖(cauchyShiftMatrix (fun j ↦ (mu j : ℂ)) (fun l ↦ (lam l : ℂ)) 0).det +
          deriv (fun ξ ↦
            (cauchyShiftMatrix (fun j ↦ (mu j : ℂ)) (fun l ↦ (lam l : ℂ)) ξ).det) 0‖ ^ 2 :
              ℝ) : ℂ) := by
  rw [tgSpaceTimeFormFactor_apply, tgSpaceTimeFormFactor_apply]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, star_mul]
  set D : ℂ :=
    (cauchyShiftMatrix (fun j ↦ (mu j : ℂ)) (fun l ↦ (lam l : ℂ)) 0).det +
      deriv (fun ξ ↦
        (cauchyShiftMatrix (fun j ↦ (mu j : ℂ)) (fun l ↦ (lam l : ℂ)) ξ).det) 0
  have h4 : (2 * Complex.I) ^ N * star ((2 * Complex.I) ^ N) = (4 : ℂ) ^ N := by
    rw [star_pow, ← mul_pow]
    congr 1
    calc (2 * Complex.I) * star (2 * Complex.I)
        = (2 * Complex.I) * (-(2 * Complex.I)) := by simp [Complex.conj_I]
      _ = -(4 : ℂ) * Complex.I ^ 2 := by ring
      _ = 4 := by rw [Complex.I_sq]; ring
  have hD : D * star D = ((‖D‖ ^ 2 : ℝ) : ℂ) := by
    change D * starRingEnd ℂ D = ((‖D‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc (2 * Complex.I) ^ N *
          Complex.exp (Complex.I * (t : ℂ) *
            ((∑ j : Fin N, (lam j : ℂ) ^ 2) - (∑ j : Fin (N + 1), (mu j : ℂ) ^ 2) -
              (eta : ℂ))) *
          Complex.exp (Complex.I * (x : ℂ) *
            ((∑ j : Fin N, (lam j : ℂ)) - (∑ j : Fin (N + 1), (mu j : ℂ)))) *
          D * (star D * star ((2 * Complex.I) ^ N))
      = ((2 * Complex.I) ^ N * star ((2 * Complex.I) ^ N)) *
          Complex.exp (Complex.I * (t : ℂ) *
            ((∑ j : Fin N, (lam j : ℂ) ^ 2) - (∑ j : Fin (N + 1), (mu j : ℂ) ^ 2) -
              (eta : ℂ))) *
          Complex.exp (Complex.I * (x : ℂ) *
            ((∑ j : Fin N, (lam j : ℂ)) - (∑ j : Fin (N + 1), (mu j : ℂ)))) *
          (D * star D) := by ring
    _ = _ := by rw [h4, hD]

/-- Exact finite-$L$ Tonks–Girardeau field correlator for $N = 1$ particle in the rapidity
eigenstate $\{\lambda_0\}$ (`main.tex:230, 691`). -/
def tgExactOneParticleCorrelator (L eta x t lam₀ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((eta - lam₀ ^ 2) * t + lam₀ * x : ℝ) : ℂ)) / (L : ℂ)

/-- Unapplied defining equation for `tgExactOneParticleCorrelator`. -/
theorem tgExactOneParticleCorrelator_def :
    tgExactOneParticleCorrelator = fun L eta x t lam₀ : ℝ ↦
      Complex.exp (Complex.I * (((eta - lam₀ ^ 2) * t + lam₀ * x : ℝ) : ℂ)) / (L : ℂ) := by
  ext L eta x t lam₀; simp [tgExactOneParticleCorrelator]

/-- Evaluation of `tgExactOneParticleCorrelator`. -/
@[simp]
theorem tgExactOneParticleCorrelator_apply (L eta x t lam₀ : ℝ) :
    tgExactOneParticleCorrelator L eta x t lam₀ =
      Complex.exp (Complex.I * (((eta - lam₀ ^ 2) * t + lam₀ * x : ℝ) : ℂ)) / (L : ℂ) := by
  simp [tgExactOneParticleCorrelator]

/-- Spectral-sum representation of `tgExactOneParticleCorrelator` and its equal-space equal-time
normalization $1 / L$ (`main.tex:230, 691`). -/
theorem tgExactOneParticleCorrelator_eq_spectral (L eta x t lam₀ : ℝ) :
    (L : ℂ)⁻¹ *
        (Complex.exp (Complex.I * (((eta - lam₀ ^ 2) * t + lam₀ * x : ℝ) : ℂ)) *
          star (Complex.exp 0)) =
      tgExactOneParticleCorrelator L eta x t lam₀ ∧
    tgExactOneParticleCorrelator L eta 0 0 lam₀ = (L : ℂ)⁻¹ := by
  simp [tgExactOneParticleCorrelator_apply, div_eq_mul_inv, mul_comm]

/-- Modulus of `tgExactOneParticleCorrelator` for positive system size $L > 0$. -/
theorem norm_tgExactOneParticleCorrelator {L : ℝ} (hL : 0 < L) (eta x t lam₀ : ℝ) :
    ‖tgExactOneParticleCorrelator L eta x t lam₀‖ = L⁻¹ := by
  rw [tgExactOneParticleCorrelator_apply, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hL, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_div]

/-- Unit-length ($L = 1$), zero-rapidity ground-state value of `tgExactOneParticleCorrelator`. -/
theorem tgExactOneParticleCorrelator_unit_ground (t : ℝ) :
    tgExactOneParticleCorrelator 1 0 0 t 0 = 1 := by
  simp [tgExactOneParticleCorrelator_apply]


end Papers.arxiv_2410_20929

end
