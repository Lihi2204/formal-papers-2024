module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongshun Yao, Yingjian Liu, Tengxiang Lin,
   Xin Wang, "Sample-Efficient Estimation of Nonlinear Quantum State Functions",
   arXiv:2412.01696, https://arxiv.org/abs/2412.01696. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01696.Defs
public import Papers.arxiv_2412_01696.QSF
public import Papers.arxiv_2412_01696.LowerBounds
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Von Neumann entropy estimation and refutation of Proposition 1

This module formalizes Section 3.1 (`\label{sec:entropy}`, `main.tex:655-670`) of Yao et al.,
*Sample-Efficient Estimation of Nonlinear Quantum State Functions* (`arXiv:2412.01696`):

1. **Diagonal spectral bridge**: exact eigenvalue multiset characterization for real diagonal
   matrices on any finite index type, linking `Matrix.IsHermitian.eigenvalues`,
   `Matrix.vonNeumannEntropy`, `trace_diagonal_pow_re`, and `HasMinNonzeroEigenvalue`.
2. **Truncated Taylor series Eq. (5) (`main.tex:667`)**: `entropyTaylorCoeff`, exact binomial
   expansion $S_N(\rho) = \sum_{k=1}^N \frac{1}{k}\mathrm{Tr}(\rho (I - \rho)^k) = \sum_{j=0}^N
   \alpha_j \mathrm{Tr}(\rho^{j+1})$, Hockey-Stick closed form $\alpha_j = (-1)^j \binom{N}{j}/j$
   for $1 \le j \le N$, exponential $\ell_1$-norm lower bound $\gamma_N \ge (2^N - 1)/N$, and the
   Wang et al. (2023) truncation error bound $|S_N(\rho) - \mathcal{S}(\rho)| \le \varepsilon/2$
   for $N \ge \ln(2/(\varepsilon\kappa))/\ln(1/(1-\kappa))$.
3. **Valid explicit-$\gamma_N$ QSF entropy guarantee**: `entropy_qsf_estimate_explicit_gamma`
   combining Eq. (5) truncation with Theorem 1 at explicit $\gamma_N = \sum_{j=0}^N |\alpha_j|$.
4. **Refutation of Proposition 1 (`\label{co:entropy}`, `main.tex:659-661`)**:
   - `entropy_taylor_qsf_exponential_lower_bound`: for the paper's Taylor polynomial $S_N$,
     Algorithm 1 requires $\Omega((2^N - 1)^2 / N^2)$ measurement rounds even on 3-level states
     with exact minimal nonzero eigenvalue $1/4$.
   - `entropy_qsf_universal_copy_lower_bound` and `refute_proposition_entropy_sample_complexity`:
     for **any** degree $n \ge 1$, **any** state-preparation unitary $V \in U(n)$ (covering both
     Algorithm 1 and the Appendix A variant), **any** rotation angles $\theta$, and **any**
     classical post-processing estimator of $M$ QSF Pauli-$X$ measurements, estimating
     $\mathcal{S}(\rho)$ on states with exact minimal nonzero eigenvalue $\kappa$ requires
     $\Omega(1/\kappa^2)$ measurement rounds and $\Omega(1/\kappa^2)$ expected copies even under
     optimal state recycling, unconditionally refuting the claimed
     $\tilde{\mathcal{O}}(1/(\varepsilon^2 \kappa))$ sample complexity for every constant $C > 0$
     and every polylogarithmic power $p \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2412_01696

open Matrix
open scoped ComplexOrder MatrixOrder

section DiagonalSpectralBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Any real-valued diagonal complex matrix is Hermitian. -/
theorem isHermitian_diagonal_ofReal (d : ι → ℝ) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  exact Complex.conj_ofReal (d i)

/-- The eigenvalue multiset of a real diagonal matrix equals the multiset of its diagonal entries.
-/
theorem diagonal_eigenvalues_multiset (d : ι → ℝ) :
    Finset.univ.val.map (isHermitian_diagonal_ofReal d).eigenvalues = Finset.univ.val.map d := by
  have hchar : (Matrix.diagonal fun i ↦ (d i : ℂ)).charpoly =
      ∏ i : ι, (Polynomial.X - Polynomial.C (d i : ℂ)) := by
    rw [Matrix.charpoly]
    have hcm : (Matrix.diagonal fun i ↦ (d i : ℂ)).charmatrix =
        Matrix.diagonal fun i ↦ Polynomial.X - Polynomial.C (d i : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.charmatrix, Matrix.diagonal]
      · simp [Matrix.charmatrix, Matrix.diagonal, hij]
    rw [hcm, Matrix.det_diagonal]
  apply Multiset.map_injective Complex.ofReal_injective
  have hroots : (Matrix.diagonal fun i ↦ (d i : ℂ)).charpoly.roots =
      Finset.univ.val.map fun i ↦ (d i : ℂ) := by
    rw [hchar]
    have hprod : (∏ i : ι, (Polynomial.X - Polynomial.C (d i : ℂ))) =
        ((Finset.univ.val.map fun i ↦ (d i : ℂ)).map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
      by
      rw [Multiset.map_map]
      rfl
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  have heig := (isHermitian_diagonal_ofReal d).roots_charpoly_eq_eigenvalues
  rw [hroots] at heig
  simpa only [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using heig.symm

theorem diagonal_eigenvalues_mem (d : ι → ℝ) (i : ι) :
    ∃ j : ι, (isHermitian_diagonal_ofReal d).eigenvalues i = d j := by
  have hmem : (isHermitian_diagonal_ofReal d).eigenvalues i ∈
      Finset.univ.val.map (isHermitian_diagonal_ofReal d).eigenvalues :=
    Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  rw [diagonal_eigenvalues_multiset] at hmem
  rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
  exact ⟨j, hj.symm⟩

theorem exists_diagonal_eigenvalue_eq (d : ι → ℝ) (j : ι) :
    ∃ i : ι, (isHermitian_diagonal_ofReal d).eigenvalues i = d j := by
  have hmem : d j ∈ Finset.univ.val.map d := Multiset.mem_map_of_mem _ (Finset.mem_univ j)
  rw [← diagonal_eigenvalues_multiset] at hmem
  rcases Multiset.mem_map.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

theorem sum_comp_diagonal_eigenvalues (d : ι → ℝ) (f : ℝ → ℝ) :
    ∑ i : ι, f ((isHermitian_diagonal_ofReal d).eigenvalues i) = ∑ j : ι, f (d j) := by
  have h := congrArg (fun s : Multiset ℝ ↦ (s.map f).sum) (diagonal_eigenvalues_multiset d)
  simp only [Multiset.map_map, Function.comp_def] at h
  rwa [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]

theorem vonNeumannEntropy_diagonal (d : ι → ℝ) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)).vonNeumannEntropy = ∑ i : ι, Real.negMulLog (d i) := by
  rw [(isHermitian_diagonal_ofReal d).vonNeumannEntropy_eq_sum_negMulLog]
  exact sum_comp_diagonal_eigenvalues d Real.negMulLog

theorem isDensityMatrix_diagonal {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hsum : ∑ i, d i = 1) :
    Cslib.Quantum.IsDensityMatrix (Matrix.diagonal fun i ↦ (d i : ℂ)) :=
  { posSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      Complex.nonneg_iff.mpr ⟨by simp [hd0 i], by simp⟩
    trace_eq_one := by
      rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hsum, Complex.ofReal_one] }

theorem hasMinNonzeroEigenvalue_diagonal {d : ι → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hd0 : ∀ i, 0 ≤ d i) (hge : ∀ i, d i = 0 ∨ κ ≤ d i) (hex : ∃ i, d i = κ) :
    HasMinNonzeroEigenvalue (Matrix.diagonal fun i ↦ (d i : ℂ)) κ := by
  rw [hasMinNonzeroEigenvalue_iff]
  have hpsd : (Matrix.diagonal fun i ↦ (d i : ℂ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Complex.nonneg_iff.mpr ⟨by simp [hd0 i], by simp⟩
  refine ⟨hpsd, hκ, ?_, ?_⟩
  · intro i
    rcases diagonal_eigenvalues_mem d i with ⟨j, hj⟩
    rw [hj]
    exact hge j
  · rcases hex with ⟨j, hj⟩
    rcases exists_diagonal_eigenvalue_eq d j with ⟨i, hi⟩
    exact ⟨i, hi.trans hj⟩

theorem diagonal_pow_ofReal (d : ι → ℝ) (m : ℕ) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)) ^ m = Matrix.diagonal fun i ↦ ((d i ^ m : ℝ) : ℂ) := by
  rw [Matrix.diagonal_pow]
  congr 1
  ext i
  exact (Complex.ofReal_pow (d i) m).symm

theorem trace_diagonal_pow_re (d : ι → ℝ) (m : ℕ) :
    ((Matrix.diagonal fun i ↦ (d i : ℂ)) ^ m).trace.re = ∑ i : ι, d i ^ m := by
  rw [diagonal_pow_ofReal, Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]

end DiagonalSpectralBridge

section EntropyTaylorSeries

/-- Taylor coefficients $\alpha_j = \sum_{k=1}^N \frac{(-1)^j \binom{k}{j}}{k}$ of the $N$-th
truncated von Neumann entropy polynomial $S_N(\rho) = \sum_{j=0}^N \alpha_j \mathrm{Tr}(\rho^{j+1})$
(Eq. (5), `main.tex:667`). -/
noncomputable def entropyTaylorCoeff (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, ((-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ)) / (k : ℝ)

theorem entropyTaylorCoeff_eq_sum (N : ℕ) (j : Fin (N + 1)) :
    entropyTaylorCoeff N j =
      ∑ k ∈ Finset.Icc 1 N, ((-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ)) / (k : ℝ) := by
  rfl

/-- $N$-th truncated Taylor approximation $S_N(\rho) = \sum_{j=0}^N \alpha_j
\mathrm{Tr}(\rho^{j+1})$ to the von Neumann entropy (`main.tex:664-667`). -/
noncomputable def entropyTaylorPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (ρ : Matrix ι ι ℂ) : ℝ :=
  polyStateFn (entropyTaylorCoeff N) ρ

theorem entropyTaylorPoly_eq_polyStateFn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (ρ : Matrix ι ι ℂ) :
    entropyTaylorPoly N ρ = polyStateFn (entropyTaylorCoeff N) ρ := by
  rfl

/-- **Equation (5) (`main.tex:667`)**: binomial expansion identity
$\sum_{k=1}^N \frac{1}{k}\mathrm{Tr}(\rho (I - \rho)^k) = \sum_{j=0}^N \alpha_j
\mathrm{Tr}(\rho^{j+1}) = S_N(\rho)$. -/
theorem entropyTaylorPoly_eq_sum_sub_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (ρ : Matrix ι ι ℂ) :
    entropyTaylorPoly N ρ =
      ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * (ρ * (1 - ρ) ^ k).trace.re := by
  rw [entropyTaylorPoly_eq_polyStateFn, polyStateFn_eq_sum]
  have hbinom : ∀ k ∈ Finset.Icc 1 N,
      (ρ * (1 - ρ) ^ k).trace.re =
        ∑ j : Fin (N + 1), ((-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ)) * (ρ ^ (j.1 + 1)).trace.re :=
    by
    intro k hk
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hcomm : Commute (-ρ) (1 : Matrix ι ι ℂ) := Commute.one_right (-ρ)
    have hpow : (1 - ρ) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          ((((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) : ℝ) : ℂ) • ρ ^ j) := by
      rw [sub_eq_add_neg, add_comm (1 : Matrix ι ι ℂ) (-ρ), hcomm.add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, neg_pow]
      have hneg1 : (-1 : Matrix ι ι ℂ) ^ j = (((-1 : ℝ) ^ j : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        have h1 : (-1 : Matrix ι ι ℂ) = (-1 : ℂ) • (1 : Matrix ι ι ℂ) := by
          ext a b
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab]
        rw [h1, smul_pow, one_pow]
        push_cast
        rfl
      have hch : (Nat.choose k j : Matrix ι ι ℂ) =
          ((Nat.choose k j : ℂ) • (1 : Matrix ι ι ℂ)) := by
        induction (Nat.choose k j) with
        | zero => simp
        | succ m ih =>
          rw [Nat.cast_succ, Nat.cast_succ, add_smul, one_smul, ih]
      rw [hneg1, hch, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      congr 1
      push_cast
      ring
    have hpow_ext : (1 - ρ) ^ k =
        ∑ j : Fin (N + 1),
          ((((-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ) : ℝ) : ℂ) • ρ ^ j.1) := by
      rw [hpow]
      have hsub : Finset.range (k + 1) ⊆ Finset.range (N + 1) :=
        Finset.range_mono (Nat.succ_le_succ hkN)
      rw [Finset.sum_subset hsub]
      · exact (Fin.sum_univ_eq_sum_range
          (fun j ↦ ((((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) : ℝ) : ℂ) • ρ ^ j)) (N + 1)).symm
      · intro j _ hj
        have hlt : k < j := by
          simp only [Finset.mem_range] at hj
          omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    rw [hpow_ext, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← pow_succ', Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    ∑ j : Fin (N + 1), entropyTaylorCoeff N j * (ρ ^ (j.1 + 1)).trace.re
      = ∑ j : Fin (N + 1), ∑ k ∈ Finset.Icc 1 N,
          (((-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ)) / (k : ℝ)) * (ρ ^ (j.1 + 1)).trace.re := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [entropyTaylorCoeff_eq_sum, Finset.sum_mul]
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ j : Fin (N + 1),
          (((-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ)) / (k : ℝ)) * (ρ ^ (j.1 + 1)).trace.re :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * (ρ * (1 - ρ) ^ k).trace.re := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hbinom k hk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Spectral form of $S_N(\rho)$ for any Hermitian matrix $\rho$:
$S_N(\rho) = \sum_i \lambda_i \sum_{k=1}^N \frac{(1 - \lambda_i)^k}{k}$. -/
theorem entropyTaylorPoly_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    entropyTaylorPoly N ρ =
      ∑ i : ι, hρ.eigenvalues i *
        ∑ k ∈ Finset.Icc 1 N, (1 - hρ.eigenvalues i) ^ k / (k : ℝ) := by
  rw [entropyTaylorPoly_eq_polyStateFn, polyStateFn_eq_sum]
  have htr_pow : ∀ m : ℕ, (ρ ^ m).trace.re = ∑ i : ι, hρ.eigenvalues i ^ m := by
    intro m
    rw [hρ.trace_pow_eq_sum_eigenvalues_pow m, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [htr_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ j : Fin (N + 1), entropyTaylorCoeff N j * hρ.eigenvalues i ^ (j.1 + 1)
      = ∑ j : Fin (N + 1), ∑ k ∈ Finset.Icc 1 N,
          (((-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ)) / (k : ℝ)) *
            hρ.eigenvalues i ^ (j.1 + 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [entropyTaylorCoeff_eq_sum, Finset.sum_mul]
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ j : Fin (N + 1),
          (((-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ)) / (k : ℝ)) *
            hρ.eigenvalues i ^ (j.1 + 1) := Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 N, hρ.eigenvalues i * ((1 - hρ.eigenvalues i) ^ k / (k : ℝ)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
        have hbin : (1 - hρ.eigenvalues i) ^ k =
            ∑ j : Fin (N + 1), (-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ) *
              hρ.eigenvalues i ^ j.1 := by
          rw [sub_eq_add_neg, add_comm (1 : ℝ) (-hρ.eigenvalues i), add_pow]
          have hsub : Finset.range (k + 1) ⊆ Finset.range (N + 1) :=
            Finset.range_mono (Nat.succ_le_succ hkN)
          rw [Finset.sum_subset hsub]
          · rw [Fin.sum_univ_eq_sum_range (fun j ↦ (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
                hρ.eigenvalues i ^ j) (N + 1)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [one_pow, mul_one, neg_pow]
            ring
          · intro j _ hj
            have hlt : k < j := by
              simp only [Finset.mem_range] at hj
              omega
            simp [Nat.choose_eq_zero_of_lt hlt]
        rw [hbin, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
        ring

/-- Zeroth Taylor coefficient $\alpha_0 = H_N = \sum_{k=1}^N \frac{1}{k}$. -/
theorem entropyTaylorCoeff_zero (N : ℕ) :
    entropyTaylorCoeff N ⟨0, Nat.succ_pos N⟩ = ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
  rw [entropyTaylorCoeff_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by simp

private theorem nat_choose_absorption (m j' : ℕ) :
    (m + 1) * Nat.choose m j' = Nat.choose (m + 1) (j' + 1) * (j' + 1) := by
  induction m generalizing j' with
  | zero =>
    cases j' with
    | zero => simp
    | succ s =>
      simp [Nat.choose_eq_zero_of_lt (show 1 < s + 1 + 1 by omega)]
  | succ r ih =>
    cases j' with
    | zero => simp
    | succ s =>
      have h1 := ih s
      have h2 := ih (s + 1)
      have hpas1 := Nat.choose_succ_succ r s
      have hpas2 := Nat.choose_succ_succ (r + 1) (s + 1)
      simp only [Nat.succ_eq_add_one] at hpas1 hpas2
      calc
        (r + 1 + 1) * (r + 1).choose (s + 1)
          = (r + 1) * (r.choose s + r.choose (s + 1)) + (r + 1).choose (s + 1) := by
            rw [hpas1]; ring
        _ = (r + 1) * r.choose s + (r + 1) * r.choose (s + 1) + (r + 1).choose (s + 1) := by ring
        _ = (r + 1).choose (s + 1) * (s + 1) + (r + 1).choose (s + 1 + 1) * (s + 1 + 1) +
            (r + 1).choose (s + 1) := by rw [h1, h2]
        _ = ((r + 1).choose (s + 1) + (r + 1).choose (s + 1 + 1)) * (s + 1 + 1) := by ring
        _ = (r + 1 + 1).choose (s + 1 + 1) * (s + 1 + 1) := by rw [← hpas2]

private theorem sum_choose_div_eq (N j' : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (Nat.choose k (j' + 1) : ℝ) / (k : ℝ) =
      (Nat.choose N (j' + 1) : ℝ) / (j' + 1 : ℝ) := by
  induction N with
  | zero =>
    simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    have hpas : (Nat.choose (m + 1) (j' + 1) : ℝ) =
        (Nat.choose m j' : ℝ) + (Nat.choose m (j' + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ m j'
    have habs : ((m + 1 : ℕ) : ℝ) * (Nat.choose m j' : ℝ) =
        (Nat.choose (m + 1) (j' + 1) : ℝ) * ((j' + 1 : ℕ) : ℝ) := by
      exact_mod_cast nat_choose_absorption m j'
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hj1 : ((j' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hm1 hj1 habs ⊢
    field_simp [hm1, hj1]
    nlinarith [hpas, habs]

/-- **Hockey-Stick closed form** for the higher Taylor coefficients ($1 \le j \le N$):
$\alpha_j = (-1)^j \frac{1}{j} \binom{N}{j}$. -/
theorem entropyTaylorCoeff_succ (N : ℕ) (j' : ℕ) (hj : j' + 1 < N + 1) :
    entropyTaylorCoeff N ⟨j' + 1, hj⟩ =
      (-1 : ℝ) ^ (j' + 1) * (Nat.choose N (j' + 1) : ℝ) / (j' + 1 : ℝ) := by
  rw [entropyTaylorCoeff_eq_sum]
  have hmul : ∀ k ∈ Finset.Icc 1 N,
      ((-1 : ℝ) ^ (j' + 1) * (Nat.choose k (j' + 1) : ℝ)) / (k : ℝ) =
        (-1 : ℝ) ^ (j' + 1) * ((Nat.choose k (j' + 1) : ℝ) / (k : ℝ)) := fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, sum_choose_div_eq N j']
  ring

/-- The $\ell_1$-norm $\gamma_N$ of `entropyTaylorCoeff N` is strictly positive for $N \ge 1$. -/
theorem coeffL1Norm_entropyTaylorCoeff_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < coeffL1Norm (entropyTaylorCoeff N) := by
  rw [coeffL1Norm_eq_sum]
  have hle : |entropyTaylorCoeff N ⟨0, Nat.succ_pos N⟩| ≤
      ∑ j : Fin (N + 1), |entropyTaylorCoeff N j| :=
    Finset.single_le_sum (f := fun j : Fin (N + 1) ↦ |entropyTaylorCoeff N j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)))
  have h0 : 1 ≤ entropyTaylorCoeff N ⟨0, Nat.succ_pos N⟩ := by
    rw [entropyTaylorCoeff_zero]
    have hmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    have h1 := Finset.single_le_sum (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ))
      (fun k _ ↦ by positivity) hmem
    simpa using h1
  have habs0 : 1 ≤ |entropyTaylorCoeff N ⟨0, Nat.succ_pos N⟩| := by
    rw [abs_of_nonneg (by linarith)]
    exact h0
  linarith

/-- **Exponential $\ell_1$-norm explosion of Eq. (5)**: for every $N \in \mathbb{N}$, the
$\ell_1$-norm $\gamma_N = \sum_{j=0}^N |\alpha_j|$ of the truncated entropy Taylor polynomial
satisfies $\gamma_N \ge \frac{2^N - 1}{N}$. -/
theorem coeffL1Norm_entropyTaylorCoeff_ge (N : ℕ) :
    ((2 : ℝ) ^ N - 1) / (N : ℝ) ≤ coeffL1Norm (entropyTaylorCoeff N) := by
  rw [coeffL1Norm_eq_sum, Fin.sum_univ_succ]
  have htail : ((2 : ℝ) ^ N - 1) / (N : ℝ) ≤
      ∑ j : Fin N, |entropyTaylorCoeff N j.succ| := by
    have hterm : ∀ j : Fin N,
        (Nat.choose N (j.1 + 1) : ℝ) / (N : ℝ) ≤ |entropyTaylorCoeff N j.succ| := by
      intro j
      have hj : j.1 + 1 < N + 1 := Nat.succ_lt_succ j.2
      change (Nat.choose N (j.1 + 1) : ℝ) / (N : ℝ) ≤ |entropyTaylorCoeff N ⟨j.1 + 1, hj⟩|
      rw [entropyTaylorCoeff_succ N j.1 hj, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < j.1 + 1)]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (by exact_mod_cast j.2)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
    rw [← Finset.sum_div] at hsum
    have hbin : ∑ j : Fin N, (Nat.choose N (j.1 + 1) : ℝ) = (2 : ℝ) ^ N - 1 := by
      have hnat : ∑ j ∈ Finset.range (N + 1), Nat.choose N j = 2 ^ N := Nat.sum_range_choose N
      rw [Finset.sum_range_succ'] at hnat
      simp only [Nat.choose_zero_right] at hnat
      have hfin : ∑ j : Fin N, Nat.choose N (j.1 + 1) =
          ∑ j ∈ Finset.range N, Nat.choose N (j + 1) :=
        Fin.sum_univ_eq_sum_range (fun j ↦ Nat.choose N (j + 1)) N
      have hreal : ((∑ j : Fin N, Nat.choose N (j.1 + 1) : ℕ) : ℝ) + 1 = (2 : ℝ) ^ N := by
        rw [hfin]
        exact_mod_cast hnat
      push_cast at hreal
      linarith
    rwa [hbin] at hsum
  linarith [abs_nonneg (entropyTaylorCoeff N 0)]

/-- Stronger lower bound $\gamma_N \ge 4$ for $N \ge 3$ (useful for ensuring $|\langle X \rangle|
\le 1/2$ on small-dimensional states). -/
theorem coeffL1Norm_entropyTaylorCoeff_ge_four {N : ℕ} (hN : 3 ≤ N) :
    (4 : ℝ) ≤ coeffL1Norm (entropyTaylorCoeff N) := by
  rw [coeffL1Norm_eq_sum, Fin.sum_univ_succ]
  have h0 : (1 : ℝ) ≤ |entropyTaylorCoeff N 0| := by
    change (1 : ℝ) ≤ |entropyTaylorCoeff N ⟨0, Nat.succ_pos N⟩|
    have hval : 1 ≤ entropyTaylorCoeff N ⟨0, Nat.succ_pos N⟩ := by
      rw [entropyTaylorCoeff_zero]
      have hmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      simpa using Finset.single_le_sum (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ))
        (fun k _ ↦ by positivity) hmem
    rw [abs_of_nonneg (by linarith)]
    exact hval
  have h1 : (3 : ℝ) ≤ ∑ j : Fin N, |entropyTaylorCoeff N j.succ| := by
    have hmem : (⟨0, by omega⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
    have hsingle := Finset.single_le_sum (f := fun j : Fin N ↦ |entropyTaylorCoeff N j.succ|)
      (fun _ _ ↦ abs_nonneg _) hmem
    have hval : |entropyTaylorCoeff N (⟨0, by omega⟩ : Fin N).succ| = (N : ℝ) := by
      change |entropyTaylorCoeff N ⟨0 + 1, by omega⟩| = (N : ℝ)
      rw [entropyTaylorCoeff_succ N 0 (by omega)]
      simp only [zero_add, pow_one, Nat.choose_one_right, Nat.cast_zero, div_one, neg_mul, one_mul,
        abs_neg]
      exact abs_of_nonneg (Nat.cast_nonneg N)
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  linarith

/-- Scalar tail bound for the truncated Mercator series of $-x \ln x$: for $x \in (0, 1]$ and
$N \ge 0$, $0 \le -x \ln x - x \sum_{k=1}^N \frac{(1-x)^k}{k} \le \frac{(1-x)^{N+1}}{N+1}$. -/
theorem scalar_entropy_taylor_tail_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (N : ℕ) :
    0 ≤ Real.negMulLog x - x * ∑ k ∈ Finset.Icc 1 N, (1 - x) ^ k / (k : ℝ) ∧
    Real.negMulLog x - x * ∑ k ∈ Finset.Icc 1 N, (1 - x) ^ k / (k : ℝ) ≤
      (1 - x) ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := by
  have hu0 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hu1 : 1 - x < 1 := by linarith
  have habs : |1 - x| < 1 := by rwa [abs_of_nonneg hu0]
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have h1sub : 1 - (1 - x) = x := by ring
  rw [h1sub] at hsum
  have hpart : ∑ k ∈ Finset.Icc 1 N, (1 - x) ^ k / (k : ℝ) =
      ∑ m ∈ Finset.range N, (1 - x) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    induction N with
    | zero => simp
    | succ r ih =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : r + 1 ∉ Finset.Icc 1 r := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_range_succ, ih, add_comm]
  have hshift := (hasSum_nat_add_iff' N).mpr hsum
  have htail_eq : -Real.log x - ∑ k ∈ Finset.Icc 1 N, (1 - x) ^ k / (k : ℝ) =
      ∑' m : ℕ, (1 - x) ^ (m + N + 1) / ((m + N + 1 : ℕ) : ℝ) := by
    rw [hpart]
    have hts := hshift.tsum_eq
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hts.symm
  have hnegMul : Real.negMulLog x - x * ∑ k ∈ Finset.Icc 1 N, (1 - x) ^ k / (k : ℝ) =
      x * (-Real.log x - ∑ k ∈ Finset.Icc 1 N, (1 - x) ^ k / (k : ℝ)) := by
    rw [Real.negMulLog]
    ring
  rw [hnegMul, htail_eq]
  have hterm_nonneg : ∀ m : ℕ, 0 ≤ (1 - x) ^ (m + N + 1) / ((m + N + 1 : ℕ) : ℝ) :=
    fun m ↦ by positivity
  constructor
  · exact mul_nonneg hx0.le (tsum_nonneg hterm_nonneg)
  · have hgeom : HasSum (fun m : ℕ ↦ ((1 - x) ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) * (1 - x) ^ m)
        (((1 - x) ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) * (1 - (1 - x))⁻¹) :=
      (hasSum_geometric_of_lt_one hu0 hu1).mul_left _
    have hdom : ∀ m : ℕ, (1 - x) ^ (m + N + 1) / ((m + N + 1 : ℕ) : ℝ) ≤
        ((1 - x) ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) * (1 - x) ^ m := by
      intro m
      have hpow : (1 - x) ^ (m + N + 1) = (1 - x) ^ (N + 1) * (1 - x) ^ m := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast (show N + 1 ≤ m + N + 1 by omega))
    have hsumm : Summable fun m : ℕ ↦ (1 - x) ^ (m + N + 1) / ((m + N + 1 : ℕ) : ℝ) := by
      have h0 := hshift.summable
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h0
    have htsum_le : (∑' m : ℕ, (1 - x) ^ (m + N + 1) / ((m + N + 1 : ℕ) : ℝ)) ≤
        ((1 - x) ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) * x⁻¹ := by
      have hgeom_eq : ((1 - x) ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) * (1 - (1 - x))⁻¹ =
          ((1 - x) ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) * x⁻¹ := by rw [h1sub]
      exact (hsumm.tsum_le_tsum hdom hgeom.summable).trans_eq (hgeom.tsum_eq.trans hgeom_eq)
    calc
      x * ∑' m : ℕ, (1 - x) ^ (m + N + 1) / ((m + N + 1 : ℕ) : ℝ)
        ≤ x * (((1 - x) ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) * x⁻¹) :=
          mul_le_mul_of_nonneg_left htsum_le hx0.le
      _ = (1 - x) ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := by
          field_simp [hx0.ne']

/-- **Truncation bound (`main.tex:669`, Lemma 3 of Wang et al. 2023)**: for any density matrix
$\rho$ with nonzero eigenvalues $\ge \kappa \in (0, 1)$, precision $\varepsilon > 0$, and
$N \ge \frac{\ln(2/(\varepsilon\kappa))}{\ln(1/(1-\kappa))}$, the $N$-th truncated Taylor
polynomial satisfies $0 \le \mathcal{S}(\rho) - S_N(\rho) \le \varepsilon / 2$. -/
theorem abs_entropyTaylorPoly_sub_vonNeumannEntropy_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {κ ε : ℝ} (hκ : HasMinNonzeroEigenvalueGE ρ κ) (hκ1 : κ < 1) (hε : 0 < ε)
    {N : ℕ} (hN : Real.log (2 / (ε * κ)) / Real.log (1 / (1 - κ)) ≤ (N : ℝ)) :
    |entropyTaylorPoly N ρ - ρ.vonNeumannEntropy| ≤ ε / 2 := by
  rcases hasMinNonzeroEigenvalueGE_iff.mp hκ with ⟨hpsd, hκ0, hge⟩
  have hH : ρ.IsHermitian := hpsd.isHermitian
  have hsum_eig : ∑ i : ι, hH.eigenvalues i = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  have heig_le1 : ∀ i : ι, hH.eigenvalues i ≤ 1 := by
    intro i
    calc
      hH.eigenvalues i ≤ ∑ j : ι, hH.eigenvalues j :=
        Finset.single_le_sum (fun j _ ↦ hpsd.eigenvalues_nonneg j) (Finset.mem_univ i)
      _ = 1 := hsum_eig
  have hdiff : ρ.vonNeumannEntropy - entropyTaylorPoly N ρ =
      ∑ i : ι, (Real.negMulLog (hH.eigenvalues i) -
        hH.eigenvalues i * ∑ k ∈ Finset.Icc 1 N, (1 - hH.eigenvalues i) ^ k / (k : ℝ)) := by
    rw [hH.vonNeumannEntropy_eq_sum_negMulLog, entropyTaylorPoly_eq_sum_eigenvalues N hH,
      Finset.sum_sub_distrib]
  have hnonneg : 0 ≤ ρ.vonNeumannEntropy - entropyTaylorPoly N ρ := by
    rw [hdiff]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rcases hge i with h0 | hle
    · simp [h0]
    · exact (scalar_entropy_taylor_tail_bound (lt_of_lt_of_le hκ0 hle) (heig_le1 i) N).1
  have hle_pow : ρ.vonNeumannEntropy - entropyTaylorPoly N ρ ≤ (1 - κ) ^ N / κ := by
    rw [hdiff]
    have hterm : ∀ i : ι,
        Real.negMulLog (hH.eigenvalues i) -
          hH.eigenvalues i * ∑ k ∈ Finset.Icc 1 N, (1 - hH.eigenvalues i) ^ k / (k : ℝ) ≤
        ((1 - κ) ^ N / κ) * hH.eigenvalues i := by
      intro i
      rcases hge i with h0 | hle
      · simp [h0]
      · have hx0 : 0 < hH.eigenvalues i := lt_of_lt_of_le hκ0 hle
        have hsc := (scalar_entropy_taylor_tail_bound hx0 (heig_le1 i) N).2
        have h1sub : 1 - hH.eigenvalues i ≤ 1 - κ := by linarith
        have hpow1 : (1 - hH.eigenvalues i) ^ (N + 1) ≤ (1 - κ) ^ (N + 1) :=
          pow_le_pow_left₀ (sub_nonneg.mpr (heig_le1 i)) h1sub (N + 1)
        have hpow2 : (1 - κ) ^ (N + 1) ≤ (1 - κ) ^ N := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg (by linarith) N) (by linarith)
        have hdiv : (1 - hH.eigenvalues i) ^ (N + 1) / ((N + 1 : ℕ) : ℝ) ≤ (1 - κ) ^ N := by
          calc
            (1 - hH.eigenvalues i) ^ (N + 1) / ((N + 1 : ℕ) : ℝ)
              ≤ (1 - κ) ^ N / 1 :=
                div_le_div₀ (pow_nonneg (by linarith) N) (hpow1.trans hpow2) zero_lt_one
                  (by exact_mod_cast Nat.succ_pos N)
            _ = (1 - κ) ^ N := div_one _
        have hratio : 1 ≤ hH.eigenvalues i / κ := (one_le_div hκ0).mpr hle
        calc
          Real.negMulLog (hH.eigenvalues i) -
              hH.eigenvalues i * ∑ k ∈ Finset.Icc 1 N, (1 - hH.eigenvalues i) ^ k / (k : ℝ)
            ≤ (1 - κ) ^ N := hsc.trans hdiv
          _ ≤ (1 - κ) ^ N * (hH.eigenvalues i / κ) :=
              le_mul_of_one_le_right (pow_nonneg (by linarith) N) hratio
          _ = ((1 - κ) ^ N / κ) * hH.eigenvalues i := by ring
    calc
      ∑ i : ι, (Real.negMulLog (hH.eigenvalues i) -
          hH.eigenvalues i * ∑ k ∈ Finset.Icc 1 N, (1 - hH.eigenvalues i) ^ k / (k : ℝ))
        ≤ ∑ i : ι, ((1 - κ) ^ N / κ) * hH.eigenvalues i := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((1 - κ) ^ N / κ) * ∑ i : ι, hH.eigenvalues i := (Finset.mul_sum _ _ _).symm
      _ = (1 - κ) ^ N / κ := by rw [hsum_eig, mul_one]
  have h1k_pos : 0 < 1 - κ := sub_pos.mpr hκ1
  have hlog_den_pos : 0 < Real.log (1 / (1 - κ)) :=
    Real.log_pos ((one_lt_div h1k_pos).mpr (by linarith))
  have hlog_mul : Real.log (2 / (ε * κ)) ≤ (N : ℝ) * Real.log (1 / (1 - κ)) :=
    (div_le_iff₀ hlog_den_pos).mp hN
  have hpow_le : (1 - κ) ^ N ≤ ε * κ / 2 := by
    have hlog_eq : (N : ℝ) * Real.log (1 / (1 - κ)) = Real.log ((1 / (1 - κ)) ^ N) := by
      rw [Real.log_pow]
    rw [hlog_eq] at hlog_mul
    have hexp := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_mul
    rw [one_div, inv_pow] at hexp
    have hinv := inv_anti₀ (by positivity) hexp
    rw [inv_inv, inv_div] at hinv
    exact hinv
  have hle_eps : (1 - κ) ^ N / κ ≤ ε / 2 := by
    rw [div_le_iff₀ hκ0]
    linarith
  rw [abs_sub_comm, abs_of_nonneg hnonneg]
  exact hle_pow.trans hle_eps

/-- **Valid explicit-$\gamma_N$ QSF entropy estimation theorem** (the true theorem supported by the
proof of Proposition 1 at `main.tex:663-670` once the $\ell_1$-norm factor $\gamma_N^2$ from
Theorem 1 is retained): running Algorithm 1 on $S_N(\rho)$ with
$N \ge \ln(2/(\varepsilon\kappa))/\ln(1/(1-\kappa))$ and
$M \ge \frac{8 \gamma_N^2}{\varepsilon^2} \ln\frac{2}{\delta}$ produces an estimate within
$\varepsilon$ of $\mathcal{S}(\rho)$ with failure probability at most $\delta$. -/
theorem entropy_qsf_estimate_explicit_gamma {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {κ ε δ : ℝ} (hκ : HasMinNonzeroEigenvalueGE ρ κ) (hκ1 : κ < 1)
    (hε : 0 < ε) (hδ : 0 < δ)
    {N : ℕ} (hN1 : 1 ≤ N)
    (hN : Real.log (2 / (ε * κ)) / Real.log (1 / (1 - κ)) ≤ (N : ℝ))
    {M : ℕ}
    (hM : 8 * coeffL1Norm (entropyTaylorCoeff N) ^ 2 / ε ^ 2 * Real.log (2 / δ) ≤ M) :
    (Cslib.Probability.PMF.pi fun _ : Fin M ↦
      qsfOutcomePMF (Nat.succ_pos N) (entropyTaylorCoeff N)
        (fun j ↦ qsfAngle (entropyTaylorCoeff N j)) hρ).toOuterMeasure
      {ω | ε ≤ |qsfSampleMean (coeffL1Norm (entropyTaylorCoeff N)) ω - ρ.vonNeumannEntropy|} ≤
      ENNReal.ofReal δ := by
  have htrunc := abs_entropyTaylorPoly_sub_vonNeumannEntropy_le hρ hκ hκ1 hε hN
  have hsub :
      {ω : Fin M → Bool |
        ε ≤ |qsfSampleMean (coeffL1Norm (entropyTaylorCoeff N)) ω - ρ.vonNeumannEntropy|} ⊆
      {ω : Fin M → Bool |
        ε / 2 ≤ |qsfSampleMean (coeffL1Norm (entropyTaylorCoeff N)) ω -
          polyStateFn (entropyTaylorCoeff N) ρ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htri : |qsfSampleMean (coeffL1Norm (entropyTaylorCoeff N)) ω - ρ.vonNeumannEntropy| ≤
        |qsfSampleMean (coeffL1Norm (entropyTaylorCoeff N)) ω -
          polyStateFn (entropyTaylorCoeff N) ρ| +
        |entropyTaylorPoly N ρ - ρ.vonNeumannEntropy| := by
      rw [entropyTaylorPoly_eq_polyStateFn]
      simpa [sub_add_sub_cancel] using
        abs_add_le
          (qsfSampleMean (coeffL1Norm (entropyTaylorCoeff N)) ω -
            polyStateFn (entropyTaylorCoeff N) ρ)
          (polyStateFn (entropyTaylorCoeff N) ρ - ρ.vonNeumannEntropy)
    linarith
  have hM' : 2 * coeffL1Norm (entropyTaylorCoeff N) ^ 2 / (ε / 2) ^ 2 * Real.log (2 / δ) ≤ M := by
    have heq : 2 * coeffL1Norm (entropyTaylorCoeff N) ^ 2 / (ε / 2) ^ 2 * Real.log (2 / δ) =
        8 * coeffL1Norm (entropyTaylorCoeff N) ^ 2 / ε ^ 2 * Real.log (2 / δ) := by
      field_simp [hε.ne']
      ring
    rwa [heq]
  exact ((Cslib.Probability.PMF.pi _).toOuterMeasure.mono hsub).trans
    (theorem_polynomial_transform_general (Nat.succ_pos N)
      (coeffL1Norm_entropyTaylorCoeff_pos hN1) hρ (half_pos hε) hδ hM')

end EntropyTaylorSeries

section RefutationOfProposition1

/-- Pauli-$X$ outcome PMF of a general QSF circuit with arbitrary state-preparation unitary `V`
and rotation angles `θ` (encompassing both Algorithm 1 and the Appendix A variant). -/
noncomputable def generalQsfOutcomePMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 0 < n) {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (θ : Fin n → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) : PMF Bool :=
  pauliXPOVM.measureDensity
    (generalQsfReducedAncilla hn V (fun j ↦ j.1 + 1) θ (tensorPower n ρ))
    (isDensityMatrix_generalQsfReducedAncilla hn hV (fun j ↦ j.1 + 1) θ
      (isDensityMatrix_tensorPower n hρ))

/-- Nonnegative branch weight $w_j = |V_{j,0}|^2$ prepared by unitary `V` on register $A$. -/
noncomputable def prepWeight {n : ℕ} (hn : 0 < n) (V : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : ℝ :=
  (V j ⟨0, hn⟩ * star (V j ⟨0, hn⟩)).re

theorem prepWeight_eq {n : ℕ} (hn : 0 < n) (V : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    prepWeight hn V j = (V j ⟨0, hn⟩ * star (V j ⟨0, hn⟩)).re := by
  rfl

theorem prepWeight_nonneg {n : ℕ} (hn : 0 < n) (V : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    0 ≤ prepWeight hn V j := by
  rw [prepWeight, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  positivity

theorem sum_prepWeight_eq_one {n : ℕ} (hn : 0 < n) {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∑ j : Fin n, prepWeight hn V j = 1 := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp hV
  rw [Matrix.star_eq_conjTranspose] at hU
  have h00 := congrFun (congrFun hU ⟨0, hn⟩) ⟨0, hn⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at h00
  have hre := congrArg Complex.re h00
  rw [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [prepWeight, mul_comm]

/-- Expected number of copies of $\rho$ consumed per round of a general QSF circuit **even with
optimal state recycling**: branch $j = 0$ applies $P_1 = I$ (0 copies consumed), while each
higher-order branch $j \ge 1$ applies $P_{j+1}$ and consumes $j + 1 \ge 2$ copies (`main.tex:580`,
Algorithm 1 Step 4). -/
noncomputable def qsfExpectedCopiesPerRound {n : ℕ} (hn : 0 < n)
    (V : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ j : Fin n, prepWeight hn V j * (if j.1 = 0 then (0 : ℝ) else (j.1 + 1 : ℝ))

/-- Exact real Pauli-$X$ expectation value of `generalQsfReducedAncilla` for any unitary `V` and
angles `θ` on a Hermitian density matrix `ρ`. -/
theorem generalQsf_pauliX_expectation_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 0 < n) (V : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (Cslib.Quantum.pauliX *
      generalQsfReducedAncilla hn V (fun j ↦ j.1 + 1) θ (tensorPower n ρ)).trace.re =
      ∑ j : Fin n, prepWeight hn V j * Real.sin (θ j) * (ρ ^ (j.1 + 1)).trace.re := by
  rw [trace_pauliX_generalQsfReducedAncilla, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trace_cyclicPermMatrix_mul_tensorPower (by omega) (by omega) hρ.trace_eq_one,
    trace_tensorPower_mul_cyclicPermMatrix_conjTranspose (by omega) (by omega) hρ.trace_eq_one]
  have hw_im : (V j ⟨0, hn⟩ * star (V j ⟨0, hn⟩)).im = 0 := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_im]
  have hw_eq : V j ⟨0, hn⟩ * star (V j ⟨0, hn⟩) = ((prepWeight hn V j : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im, hw_im]
  rw [hw_eq]
  have hsimp :
      ((prepWeight hn V j : ℝ) : ℂ) *
        (((Real.sin (θ j) / 2 : ℝ) : ℂ) *
          ((ρ ^ (j.1 + 1)).trace + (ρ ^ (j.1 + 1)).trace)) =
      ((prepWeight hn V j * Real.sin (θ j) : ℝ) : ℂ) * (ρ ^ (j.1 + 1)).trace := by
    push_cast
    ring
  rw [hsimp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Variance-aware Bernoulli Le Cam sample lower bound for Pauli-$X$ measurements, valid even when
`p false` approaches `0` or `1` as long as `v_lo ≤ (p false) * (1 - p false)`. -/
theorem pauliX_leCam_variance_lower_bound {M : ℕ}
    {σ₁ σ₂ : Matrix Bool Bool ℂ}
    (hσ₁ : Cslib.Quantum.IsDensityMatrix σ₁) (hσ₂ : Cslib.Quantum.IsDensityMatrix σ₂)
    (est : (Fin M → Bool) → ℝ)
    {v₁ v₂ ε Δ v_lo : ℝ} (hΔ : 0 < Δ) (hv : 0 < v_lo) (hsep : 2 * ε < |v₁ - v₂|)
    (hvar : v_lo ≤ (pauliXPOVM.measureDensity σ₁ hσ₁ false).toReal *
      (1 - (pauliXPOVM.measureDensity σ₁ hσ₁ false).toReal))
    (hdiff : |(Cslib.Quantum.pauliX * σ₂).trace.re -
      (Cslib.Quantum.pauliX * σ₁).trace.re| ≤ 2 * Δ)
    (h1 : ((Cslib.Probability.PMF.pi fun _ : Fin M ↦
      pauliXPOVM.measureDensity σ₁ hσ₁).toOuterMeasure
      {ω | ε ≤ |est ω - v₁|}).toReal ≤ 1 / 3)
    (h2 : ((Cslib.Probability.PMF.pi fun _ : Fin M ↦
      pauliXPOVM.measureDensity σ₂ hσ₂).toOuterMeasure
      {ω | ε ≤ |est ω - v₂|}).toReal ≤ 1 / 3) :
    (4 : ℝ) * v_lo / (13 * Δ ^ 2) ≤ M := by
  set p := pauliXPOVM.measureDensity σ₁ hσ₁
  set q := pauliXPOVM.measureDensity σ₂ hσ₂
  have hp_sum : (p false).toReal + (p true).toReal = 1 := by
    have := sum_pmf_toReal p; rw [Fintype.sum_bool] at this; linarith
  have hq_sum : (q false).toReal + (q true).toReal = 1 := by
    have := sum_pmf_toReal q; rw [Fintype.sum_bool] at this; linarith
  have hpt : (p true).toReal = 1 - (p false).toReal := by linarith
  have hqt : (q true).toReal = 1 - (q false).toReal := by linarith
  have hp_nonneg0 : 0 ≤ (p false).toReal := ENNReal.toReal_nonneg
  have hp_nonneg1 : 0 ≤ 1 - (p false).toReal := by
    rw [← hpt]; exact ENNReal.toReal_nonneg
  have hp0 : 0 < (p false).toReal := by nlinarith
  have hp1 : 0 < 1 - (p false).toReal := by nlinarith
  have hp_pos : ∀ b : Bool, 0 < (p b).toReal := fun b ↦ by cases b <;> linarith
  have hbias : |(q false).toReal - (p false).toReal| ≤ Δ := by
    rw [pauliXPOVM_false_toReal hσ₁, pauliXPOVM_false_toReal hσ₂]
    have heq : (1 + (Cslib.Quantum.pauliX * σ₂).trace.re) / 2 -
        (1 + (Cslib.Quantum.pauliX * σ₁).trace.re) / 2 =
        ((Cslib.Quantum.pauliX * σ₂).trace.re - (Cslib.Quantum.pauliX * σ₁).trace.re) / 2 := by
      ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsq_le : ((q false).toReal - (p false).toReal) ^ 2 ≤ Δ ^ 2 := by
    have hab := abs_le.mp hbias; nlinarith
  have hchi_eq : ∑ b : Bool, (q b).toReal ^ 2 / (p b).toReal =
      1 + ((q false).toReal - (p false).toReal) ^ 2 /
        ((p false).toReal * (1 - (p false).toReal)) := by
    rw [Fintype.sum_bool, hpt, hqt]
    field_simp [hp0.ne', hp1.ne']
    ring
  have hchi_le : ∑ b : Bool, (q b).toReal ^ 2 / (p b).toReal ≤ 1 + Δ ^ 2 / v_lo := by
    rw [hchi_eq]
    have hdiv := div_le_div₀ (sq_nonneg Δ) hsq_le hv hvar
    linarith
  have htv := leCam_two_point_tv_ge
    (Cslib.Probability.PMF.pi fun _ : Fin M ↦ p)
    (Cslib.Probability.PMF.pi fun _ : Fin M ↦ q) est hsep h1 h2
  have hchi := tvDist_pi_sq_le_chiSq M p q hp_pos
  have hbase_nonneg : 0 ≤ ∑ b : Bool, (q b).toReal ^ 2 / (p b).toReal :=
    Finset.sum_nonneg fun b _ ↦ div_nonneg (sq_nonneg _) (hp_pos b).le
  have hpow_le : (∑ b : Bool, (q b).toReal ^ 2 / (p b).toReal) ^ M ≤
      Real.exp ((M : ℝ) * (Δ ^ 2 / v_lo)) := by
    calc
      (∑ b : Bool, (q b).toReal ^ 2 / (p b).toReal) ^ M
        ≤ (1 + Δ ^ 2 / v_lo) ^ M := pow_le_pow_left₀ hbase_nonneg hchi_le M
      _ ≤ (Real.exp (Δ ^ 2 / v_lo)) ^ M :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (Δ ^ 2 / v_lo)]) M
      _ = Real.exp ((M : ℝ) * (Δ ^ 2 / v_lo)) := by rw [← Real.exp_nat_mul]
  have h49 : (13 / 9 : ℝ) ≤ Real.exp ((M : ℝ) * (Δ ^ 2 / v_lo)) := by
    have h4tv : (4 / 9 : ℝ) ≤ 4 * tvDist (Cslib.Probability.PMF.pi fun _ : Fin M ↦ p)
        (Cslib.Probability.PMF.pi fun _ : Fin M ↦ q) ^ 2 := by nlinarith
    linarith
  have hlog : Real.log (13 / 9 : ℝ) ≤ (M : ℝ) * (Δ ^ 2 / v_lo) := by
    have := Real.log_le_log (by norm_num) h49
    rwa [Real.log_exp] at this
  have hlog_lb : (4 / 13 : ℝ) ≤ Real.log (13 / 9 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 13 / 9)
    norm_num at h
    exact h
  have hcomb : (4 / 13 : ℝ) ≤ (M : ℝ) * (Δ ^ 2 / v_lo) := le_trans hlog_lb hlog
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hcomb hv.le
  have hsimp : (M : ℝ) * (Δ ^ 2 / v_lo) * v_lo = (M : ℝ) * Δ ^ 2 := by
    field_simp [hv.ne']
  rw [hsimp] at hmul
  linarith

/-- Elementary polylogarithmic growth defeat: linear growth beats any polylogarithm
$C (\ln(A r))^p$ for $A \ge 1$. -/
theorem exists_nat_ge_mul_log_pow_lt (R₀ : ℕ) {A C c : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (p : ℕ) :
    ∃ r : ℕ, R₀ ≤ r ∧ C * Real.log (A * (r : ℝ)) ^ p < c * (r : ℝ) := by
  set m : ℕ := p + 1
  set a : ℕ := max 1 (Nat.ceil A)
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast le_max_left 1 (Nat.ceil A)
  have hAa : A ≤ (a : ℝ) := (Nat.le_ceil A).trans (by exact_mod_cast le_max_right 1 (Nat.ceil A))
  have hAam : A ≤ (a : ℝ) ^ m := hAa.trans (le_self_pow₀ ha1 (Nat.succ_ne_zero p))
  set B : ℝ := max 0 C * ((m : ℝ) * (a : ℝ)) ^ p
  set k : ℕ := max (max 1 R₀) (Nat.floor (B / c) + 1)
  have hk1 : 1 ≤ k := le_trans (le_max_left 1 R₀) (le_max_left _ _)
  have hkR : R₀ ≤ k := le_trans (le_max_right 1 R₀) (le_max_left _ _)
  have hkB : B / c < (k : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one (B / c))
    (by exact_mod_cast le_max_right (max 1 R₀) (Nat.floor (B / c) + 1))
  have hBck : B < c * (k : ℝ) := by
    have := (div_lt_iff₀ hc).mp hkB
    linarith
  refine ⟨k ^ m, hkR.trans (Nat.le_self_pow (Nat.succ_ne_zero p) k), ?_⟩
  have hkr_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hak_pos : (0 : ℝ) < (a : ℝ) * (k : ℝ) := by positivity
  have hkp1 : (1 : ℝ) ≤ ((k ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow m k hk1
  have harg_ge1 : (1 : ℝ) ≤ A * ((k ^ m : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hA hkp1
  have harg_le : A * ((k ^ m : ℕ) : ℝ) ≤ ((a : ℝ) * (k : ℝ)) ^ m := by
    rw [Nat.cast_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hAam (by positivity)
  have hlog_nonneg : 0 ≤ Real.log (A * ((k ^ m : ℕ) : ℝ)) := Real.log_nonneg harg_ge1
  have hlog_le : Real.log (A * ((k ^ m : ℕ) : ℝ)) ≤ (m : ℝ) * (a : ℝ) * (k : ℝ) := by
    calc
      Real.log (A * ((k ^ m : ℕ) : ℝ)) ≤ Real.log (((a : ℝ) * (k : ℝ)) ^ m) :=
        Real.log_le_log (by positivity) harg_le
      _ = (m : ℝ) * Real.log ((a : ℝ) * (k : ℝ)) := Real.log_pow _ m
      _ ≤ (m : ℝ) * ((a : ℝ) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hak_pos])
          (Nat.cast_nonneg m)
      _ = (m : ℝ) * (a : ℝ) * (k : ℝ) := by ring
  have hpow_le : Real.log (A * ((k ^ m : ℕ) : ℝ)) ^ p ≤
      ((m : ℝ) * (a : ℝ)) ^ p * (k : ℝ) ^ p := by
    calc
      Real.log (A * ((k ^ m : ℕ) : ℝ)) ^ p ≤ ((m : ℝ) * (a : ℝ) * (k : ℝ)) ^ p :=
        pow_le_pow_left₀ hlog_nonneg hlog_le p
      _ = ((m : ℝ) * (a : ℝ)) ^ p * (k : ℝ) ^ p := mul_pow _ _ p
  calc
    C * Real.log (A * ((k ^ m : ℕ) : ℝ)) ^ p
      ≤ max 0 C * Real.log (A * ((k ^ m : ℕ) : ℝ)) ^ p :=
        mul_le_mul_of_nonneg_right (le_max_right 0 C) (pow_nonneg hlog_nonneg p)
    _ ≤ max 0 C * (((m : ℝ) * (a : ℝ)) ^ p * (k : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_left hpow_le (le_max_left 0 C)
    _ = B * (k : ℝ) ^ p := by ring
    _ < (c * (k : ℝ)) * (k : ℝ) ^ p :=
        mul_lt_mul_of_pos_right hBck (pow_pos hkr_pos p)
    _ = c * ((k ^ m : ℕ) : ℝ) := by
        rw [Nat.cast_pow, show m = p + 1 by rfl, pow_succ']
        ring

theorem qsfExpectedCopiesPerRound_le_deg {n : ℕ} (hn : 0 < n) {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    qsfExpectedCopiesPerRound hn V ≤ (n : ℝ) := by
  rw [qsfExpectedCopiesPerRound]
  calc
    ∑ j : Fin n, prepWeight hn V j * (if j.1 = 0 then (0 : ℝ) else (j.1 + 1 : ℝ))
      ≤ ∑ j : Fin n, prepWeight hn V j * (n : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (prepWeight_nonneg hn V j)
        split_ifs
        · exact Nat.cast_nonneg n
        · exact_mod_cast j.2
    _ = (∑ j : Fin n, prepWeight hn V j) * (n : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (n : ℝ) := by rw [sum_prepWeight_eq_one hn hV, one_mul]

/-- **Exponential sample lower bound for Algorithm 1 on the truncated Taylor polynomial $S_N$
(`main.tex:667-669`)**: for every $N \ge 3$ and every precision $\varepsilon \in (0, 1/8]$, any
classical estimator from $M$ runs of Algorithm 1 on $S_N$ that estimates $\mathcal{S}(\rho)$ to
error $< \varepsilon$ with failure probability $\le 1/3$ on all 3-level states with exact minimal
nonzero eigenvalue $\kappa = 1/4$ requires $M \ge \frac{3}{52}\gamma_N^2 \ge \frac{3}{52}
\left(\frac{2^N - 1}{N}\right)^2$ measurement rounds. -/
theorem entropy_taylor_qsf_exponential_lower_bound {N : ℕ} (hN : 3 ≤ N)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8)
    {M : ℕ} (est : (Fin M → Bool) → ℝ)
    (hall : ∀ (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ),
      HasMinNonzeroEigenvalue ρ (1 / 4) →
      ((Cslib.Probability.PMF.pi fun _ : Fin M ↦
        qsfOutcomePMF (Nat.succ_pos N) (entropyTaylorCoeff N)
          (fun j ↦ qsfAngle (entropyTaylorCoeff N j)) hρ).toOuterMeasure
        {ω | ε ≤ |est ω - ρ.vonNeumannEntropy|}).toReal ≤ 1 / 3) :
    (3 : ℝ) / 52 * (((2 : ℝ) ^ N - 1) / (N : ℝ)) ^ 2 ≤ M := by
  let d₁ : Fin 3 → ℝ := ![1 / 4, 3 / 8, 3 / 8]
  let d₂ : Fin 3 → ℝ := ![1 / 4, 3 / 4, 0]
  let ρ₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i ↦ (d₁ i : ℂ)
  let ρ₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i ↦ (d₂ i : ℂ)
  have hρ₁ : Cslib.Quantum.IsDensityMatrix ρ₁ :=
    isDensityMatrix_diagonal (fun i ↦ by fin_cases i <;> norm_num [d₁])
      (by simp [d₁, Fin.sum_univ_three]; norm_num)
  have hρ₂ : Cslib.Quantum.IsDensityMatrix ρ₂ :=
    isDensityMatrix_diagonal (fun i ↦ by fin_cases i <;> norm_num [d₂])
      (by simp [d₂, Fin.sum_univ_three]; norm_num)
  have hκ₁ : HasMinNonzeroEigenvalue ρ₁ (1 / 4) :=
    hasMinNonzeroEigenvalue_diagonal (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num [d₁])
      (fun i ↦ by fin_cases i <;> norm_num [d₁])
      ⟨0, by simp [d₁]⟩
  have hκ₂ : HasMinNonzeroEigenvalue ρ₂ (1 / 4) :=
    hasMinNonzeroEigenvalue_diagonal (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num [d₂])
      (fun i ↦ by fin_cases i <;> norm_num [d₂])
      ⟨0, by simp [d₂]⟩
  have hS_diff : ρ₁.vonNeumannEntropy - ρ₂.vonNeumannEntropy = (3 / 4 : ℝ) * Real.log 2 := by
    rw [vonNeumannEntropy_diagonal, vonNeumannEntropy_diagonal, Fin.sum_univ_three,
      Fin.sum_univ_three]
    have hd1 : d₁ 0 = 1 / 4 ∧ d₁ 1 = 3 / 8 ∧ d₁ 2 = 3 / 8 := ⟨rfl, rfl, rfl⟩
    have hd2 : d₂ 0 = 1 / 4 ∧ d₂ 1 = 3 / 4 ∧ d₂ 2 = 0 := ⟨rfl, rfl, rfl⟩
    rw [hd1.1, hd1.2.1, hd1.2.2, hd2.1, hd2.2.1, hd2.2.2, Real.negMulLog_zero, add_zero]
    simp only [Real.negMulLog]
    have hlog : Real.log (3 / 4 : ℝ) - Real.log (3 / 8 : ℝ) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hsep : 2 * ε < |ρ₁.vonNeumannEntropy - ρ₂.vonNeumannEntropy| := by
    rw [hS_diff, abs_of_pos (by linarith)]
    linarith
  have hS₁_le2 : ρ₁.vonNeumannEntropy ≤ 2 := by
    rw [vonNeumannEntropy_diagonal, Fin.sum_univ_three]
    have hd1 : d₁ 0 = 1 / 4 ∧ d₁ 1 = 3 / 8 ∧ d₁ 2 = 3 / 8 := ⟨rfl, rfl, rfl⟩
    rw [hd1.1, hd1.2.1, hd1.2.2]
    simp only [Real.negMulLog]
    have h1 : -Real.log (1 / 4 : ℝ) ≤ 3 := by
      rw [one_div, Real.log_inv, neg_neg]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 : -Real.log (3 / 8 : ℝ) ≤ 5 / 3 := by
      have heq : -Real.log (3 / 8 : ℝ) = Real.log (8 / 3 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      rw [heq]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 3)]
    linarith
  have hS₂_le2 : ρ₂.vonNeumannEntropy ≤ 2 := by linarith
  have hSN_bounds : ∀ (d : Fin 3 → ℝ), (∀ i, 0 ≤ d i) → (∀ i, d i ≤ 1) →
      0 ≤ entropyTaylorPoly N (Matrix.diagonal fun i ↦ (d i : ℂ)) ∧
      entropyTaylorPoly N (Matrix.diagonal fun i ↦ (d i : ℂ)) ≤
        (Matrix.diagonal fun i ↦ (d i : ℂ)).vonNeumannEntropy := by
    intro d hd0 hd1
    rw [entropyTaylorPoly_eq_sum_eigenvalues N (isHermitian_diagonal_ofReal d),
      (isHermitian_diagonal_ofReal d).vonNeumannEntropy_eq_sum_negMulLog]
    constructor
    · refine Finset.sum_nonneg fun i _ ↦ ?_
      rcases diagonal_eigenvalues_mem d i with ⟨j, hj⟩
      rw [hj]
      refine mul_nonneg (hd0 j) (Finset.sum_nonneg fun k _ ↦ ?_)
      have h1 : 0 ≤ 1 - d j := sub_nonneg.mpr (hd1 j)
      positivity
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      rcases diagonal_eigenvalues_mem d i with ⟨j, hj⟩
      rw [hj]
      rcases (hd0 j).eq_or_lt with h0 | hpos
      · simp [← h0]
      · linarith [(scalar_entropy_taylor_tail_bound hpos (hd1 j) N).1]
  have hSN₁ := hSN_bounds d₁ (fun i ↦ by fin_cases i <;> norm_num [d₁])
    (fun i ↦ by fin_cases i <;> norm_num [d₁])
  have hSN₂ := hSN_bounds d₂ (fun i ↦ by fin_cases i <;> norm_num [d₂])
    (fun i ↦ by fin_cases i <;> norm_num [d₂])
  set γ := coeffL1Norm (entropyTaylorCoeff N)
  have hγ4 : (4 : ℝ) ≤ γ := coeffL1Norm_entropyTaylorCoeff_ge_four hN
  have hγpos : 0 < γ := by linarith
  have hmid : |(Cslib.Quantum.pauliX *
      qsfReducedAncilla (Nat.succ_pos N) (entropyTaylorCoeff N)
        (fun j ↦ qsfAngle (entropyTaylorCoeff N j)) ρ₁).trace.re| ≤ 1 / 2 := by
    rw [qsf_pauliX_expectation (Nat.succ_pos N) hγpos hρ₁, ← entropyTaylorPoly_eq_polyStateFn]
    rw [abs_div, abs_of_pos hγpos, abs_of_nonneg hSN₁.1, div_le_iff₀ hγpos]
    linarith [hSN₁.2, hS₁_le2]
  have hdiff : |(Cslib.Quantum.pauliX *
        qsfReducedAncilla (Nat.succ_pos N) (entropyTaylorCoeff N)
          (fun j ↦ qsfAngle (entropyTaylorCoeff N j)) ρ₂).trace.re -
      (Cslib.Quantum.pauliX *
        qsfReducedAncilla (Nat.succ_pos N) (entropyTaylorCoeff N)
          (fun j ↦ qsfAngle (entropyTaylorCoeff N j)) ρ₁).trace.re| ≤
      2 * (1 / γ) := by
    rw [qsf_pauliX_expectation (Nat.succ_pos N) hγpos hρ₁,
      qsf_pauliX_expectation (Nat.succ_pos N) hγpos hρ₂, ← entropyTaylorPoly_eq_polyStateFn,
      ← entropyTaylorPoly_eq_polyStateFn, ← sub_div, abs_div, abs_of_pos hγpos]
    have habs : |entropyTaylorPoly N ρ₂ - entropyTaylorPoly N ρ₁| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [hSN₁.1, hSN₁.2, hSN₂.1, hSN₂.2, hS₁_le2, hS₂_le2]
    have hdiv := div_le_div_of_nonneg_right habs hγpos.le
    rw [mul_one_div]
    exact hdiv
  have hall1 := hall ρ₁ hρ₁ hκ₁
  have hall2 := hall ρ₂ hρ₂ hκ₂
  simp_rw [qsfOutcomePMF_eq_measureDensity] at hall1 hall2
  have hM := pauliX_leCam_sample_lower_bound
    (isDensityMatrix_qsfReducedAncilla (Nat.succ_pos N) (entropyTaylorCoeff N) _ hρ₁)
    (isDensityMatrix_qsfReducedAncilla (Nat.succ_pos N) (entropyTaylorCoeff N) _ hρ₂)
    est (inv_pos.mpr hγpos |> fun h ↦ by simpa [one_div] using h) hsep hmid hdiff
    hall1 hall2
  have hMγ : (3 : ℝ) / 52 * γ ^ 2 ≤ M := by
    have heq : (3 : ℝ) / (52 * (1 / γ) ^ 2) = (3 : ℝ) / 52 * γ ^ 2 := by
      field_simp [hγpos.ne']
    linarith
  have hexp : ((2 : ℝ) ^ N - 1) / (N : ℝ) ≤ γ := coeffL1Norm_entropyTaylorCoeff_ge N
  have hexp_nonneg : 0 ≤ ((2 : ℝ) ^ N - 1) / (N : ℝ) := by
    have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    positivity
  have hsq : (((2 : ℝ) ^ N - 1) / (N : ℝ)) ^ 2 ≤ γ ^ 2 := by nlinarith
  nlinarith

/-- **Universal $\Omega(1/\kappa^2)$ QSF sample-complexity lower bound for von Neumann entropy**:
for every dimension $r \ge 16$ ($\kappa = 1/r$), every precision $\varepsilon \in (0, 1/8]$,
every polynomial degree $n \ge 1$, every state-preparation unitary $V \in U(n)$ (including both
Algorithm 1 and the Appendix A variant), every angle vector $\theta : \mathrm{Fin}\ n \to
\mathbb{R}$, and every classical post-processing estimator `est : (Fin M → Bool) → ℝ` achieving
error $< \varepsilon$ with failure probability $\le 1/3$ on all density matrices on `Fin r` with
exact minimal nonzero eigenvalue $\kappa$, both the raw measurement count $M$ and the expected
copies consumed per run **even under optimal state recycling** satisfy $\Omega(1/\kappa^2)$. -/
theorem entropy_qsf_universal_copy_lower_bound {r : ℕ} (hr : 16 ≤ r)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8)
    {n : ℕ} (hn : 0 < n) {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (θ : Fin n → ℝ)
    {M : ℕ} (est : (Fin M → Bool) → ℝ)
    (hall : ∀ (ρ : Matrix (Fin r) (Fin r) ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ),
      HasMinNonzeroEigenvalue ρ ((1 : ℝ) / (r : ℝ)) →
      ((Cslib.Probability.PMF.pi fun _ : Fin M ↦
        generalQsfOutcomePMF hn hV θ hρ).toOuterMeasure
        {ω | ε ≤ |est ω - ρ.vonNeumannEntropy|}).toReal ≤ 1 / 3) :
    (15 : ℝ) / (208 * ((1 : ℝ) / (r : ℝ)) ^ 2) ≤ (M : ℝ) ∧
    (15 : ℝ) / (104 * ((1 : ℝ) / (r : ℝ)) ^ 2) ≤ (M : ℝ) * qsfExpectedCopiesPerRound hn V := by
  set κ : ℝ := (1 : ℝ) / (r : ℝ)
  set r' : ℕ := r / 2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr'_ge : 8 ≤ r' := by omega
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (show 0 < r' by omega)
  have h2r'_le : (2 : ℝ) * (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 * r' ≤ r by omega)
  have hr_le_2r' : (r : ℝ) ≤ 2 * (r' : ℝ) + 1 := by exact_mod_cast (show r ≤ 2 * r' + 1 by omega)
  have hr16 : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hκ_pos : 0 < κ := by positivity
  let a : ℝ := ((r : ℝ) - 2) / ((r : ℝ) * (r' : ℝ))
  have ha_gt : κ < a := by
    change 1 / (r : ℝ) < ((r : ℝ) - 2) / ((r : ℝ) * (r' : ℝ))
    rw [div_lt_div_iff₀ hr_pos (mul_pos hr_pos hr'_pos)]
    nlinarith
  have ha_le : a ≤ 2 / (r : ℝ) := by
    change ((r : ℝ) - 2) / ((r : ℝ) * (r' : ℝ)) ≤ 2 / (r : ℝ)
    rw [div_le_div_iff₀ (mul_pos hr_pos hr'_pos) hr_pos]
    nlinarith
  let d₁ : Fin r → ℝ := fun _ ↦ κ
  let d₂ : Fin r → ℝ := fun i ↦ if i.1 < 2 then κ else if i.1 < 2 + r' then a else 0
  let ρ₁ : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (d₁ i : ℂ)
  let ρ₂ : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (d₂ i : ℂ)
  have hcard1 : (Finset.univ.filter fun i : Fin r ↦ i.1 < 2).card = 2 := by
    have hbij : (Finset.univ.filter fun i : Fin r ↦ i.1 < 2).card = (Finset.range 2).card :=
      Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    simpa using hbij
  have hcard2 : (Finset.univ.filter fun i : Fin r ↦ 2 ≤ i.1 ∧ i.1 < 2 + r').card = r' := by
    have hbij : (Finset.univ.filter fun i : Fin r ↦ 2 ≤ i.1 ∧ i.1 < 2 + r').card =
        (Finset.range r').card :=
      Finset.card_bij (fun i _ ↦ i.1 - 2)
        (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          omega))
        (fun k hk ↦ ⟨⟨k + 2, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only; have := Finset.mem_range.mp hk; omega⟩,
          by dsimp only; omega⟩)
    simpa using hbij
  have hsum_d2_fn : ∀ f : ℝ → ℝ, f 0 = 0 →
      ∑ i : Fin r, f (d₂ i) = 2 * f κ + (r' : ℝ) * f a := by
    intro f hf0
    have hpoint : ∀ i : Fin r,
        f (d₂ i) = (if i.1 < 2 then f κ else 0) +
          (if 2 ≤ i.1 ∧ i.1 < 2 + r' then f a else 0) := by
      intro i
      dsimp only [d₂]
      by_cases h1 : i.1 < 2
      · have h2 : ¬(2 ≤ i.1 ∧ i.1 < 2 + r') := by omega
        rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, add_zero]
      · by_cases h2 : i.1 < 2 + r'
        · have h2' : 2 ≤ i.1 ∧ i.1 < 2 + r' := ⟨by omega, h2⟩
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2', zero_add]
        · have h2' : ¬(2 ≤ i.1 ∧ i.1 < 2 + r') := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2', hf0, add_zero]
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, hcard1, hcard2]
    norm_num
  have hρ₁ : Cslib.Quantum.IsDensityMatrix ρ₁ :=
    isDensityMatrix_diagonal (fun _ ↦ hκ_pos.le) (by
      simp only [d₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, κ]
      field_simp [hr_pos.ne'])
  have hρ₂ : Cslib.Quantum.IsDensityMatrix ρ₂ :=
    isDensityMatrix_diagonal (fun i ↦ by
      simp only [d₂]; split_ifs <;> linarith)
      (by
        have h := hsum_d2_fn id rfl
        simp only [id_eq] at h
        rw [h]
        change 2 * (1 / (r : ℝ)) + (r' : ℝ) * (((r : ℝ) - 2) / ((r : ℝ) * (r' : ℝ))) = 1
        field_simp [hr_pos.ne', hr'_pos.ne']
        ring)
  have hκ₁ : HasMinNonzeroEigenvalue ρ₁ κ :=
    hasMinNonzeroEigenvalue_diagonal hκ_pos (fun _ ↦ hκ_pos.le) (fun _ ↦ Or.inr le_rfl)
      ⟨⟨0, by omega⟩, rfl⟩
  have hκ₂ : HasMinNonzeroEigenvalue ρ₂ κ :=
    hasMinNonzeroEigenvalue_diagonal hκ_pos
      (fun i ↦ by simp only [d₂]; split_ifs <;> linarith)
      (fun i ↦ by
        simp only [d₂]
        split_ifs
        · exact Or.inr le_rfl
        · exact Or.inr ha_gt.le
        · exact Or.inl rfl)
      ⟨⟨0, by omega⟩, by simp [d₂]⟩
  have hS₁ : ρ₁.vonNeumannEntropy = Real.log (r : ℝ) := by
    rw [vonNeumannEntropy_diagonal]
    simp only [d₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.negMulLog, κ, one_div, Real.log_inv]
    field_simp [hr_pos.ne']
  have hS₂ : ρ₂.vonNeumannEntropy =
      Real.log (r : ℝ) - (((r : ℝ) - 2) / (r : ℝ)) * Real.log (((r : ℝ) - 2) / (r' : ℝ)) := by
    rw [vonNeumannEntropy_diagonal, hsum_d2_fn Real.negMulLog Real.negMulLog_zero]
    simp only [Real.negMulLog, κ, a]
    have hlog1 : Real.log (1 / (r : ℝ)) = -Real.log (r : ℝ) := by
      rw [one_div, Real.log_inv]
    have hlog2 : Real.log (((r : ℝ) - 2) / ((r : ℝ) * (r' : ℝ))) =
        Real.log (((r : ℝ) - 2) / (r' : ℝ)) - Real.log (r : ℝ) := by
      have heq : ((r : ℝ) - 2) / ((r : ℝ) * (r' : ℝ)) =
          (((r : ℝ) - 2) / (r' : ℝ)) / (r : ℝ) := by ring
      rw [heq, Real.log_div (div_pos (by linarith) hr'_pos).ne' hr_pos.ne']
    rw [hlog1, hlog2]
    field_simp [hr_pos.ne', hr'_pos.ne']
    ring
  have hS_gap : (3 / 8 : ℝ) ≤ ρ₁.vonNeumannEntropy - ρ₂.vonNeumannEntropy := by
    rw [hS₁, hS₂, sub_sub_cancel]
    have hratio1 : (7 / 8 : ℝ) ≤ ((r : ℝ) - 2) / (r : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hr_pos]; linarith
    have hratio2 : (7 / 4 : ℝ) ≤ ((r : ℝ) - 2) / (r' : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hr'_pos]; linarith
    have hlog_lb : (3 / 7 : ℝ) ≤ Real.log (((r : ℝ) - 2) / (r' : ℝ)) := by
      have h1 : Real.log (7 / 4 : ℝ) ≤ Real.log (((r : ℝ) - 2) / (r' : ℝ)) :=
        Real.log_le_log (by norm_num) hratio2
      have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 7 / 4)
      norm_num at h2
      linarith
    nlinarith
  have hsep : 2 * ε < |ρ₁.vonNeumannEntropy - ρ₂.vonNeumannEntropy| := by
    rw [abs_of_pos (by linarith)]
    linarith
  have htr1_pow : ∀ m : ℕ, 2 ≤ m →
      0 ≤ (ρ₁ ^ m).trace.re ∧ (ρ₁ ^ m).trace.re ≤ κ := by
    intro m hm
    rw [trace_diagonal_pow_re]
    simp only [d₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm1 : m = (m - 1) + 1 := by omega
    have hpow : (r : ℝ) * κ ^ m = κ ^ (m - 1) := by
      rw [hm1, pow_succ']
      change (r : ℝ) * ((1 / (r : ℝ)) * κ ^ (m - 1)) = κ ^ (m - 1)
      field_simp [hr_pos.ne']
    rw [hpow]
    constructor
    · positivity
    · have hκ1 : κ ≤ 1 := by
        change 1 / (r : ℝ) ≤ 1; rw [div_le_one hr_pos]; linarith
      calc
        κ ^ (m - 1) ≤ κ ^ 1 := pow_le_pow_of_le_one hκ_pos.le hκ1 (by omega)
        _ = κ := pow_one κ
  have htr2_pow : ∀ m : ℕ, 2 ≤ m →
      0 ≤ (ρ₂ ^ m).trace.re ∧ (ρ₂ ^ m).trace.re ≤ 2 * κ := by
    intro m hm
    rw [trace_diagonal_pow_re]
    have hd2_nonneg : ∀ i : Fin r, 0 ≤ d₂ i := fun i ↦ by simp only [d₂]; split_ifs <;> linarith
    have hd2_le : ∀ i : Fin r, d₂ i ≤ 2 * κ := fun i ↦ by
      simp only [d₂]
      split_ifs
      · linarith
      · change a ≤ 2 * (1 / (r : ℝ)); rw [mul_one_div]; exact ha_le
      · positivity
    constructor
    · exact Finset.sum_nonneg fun i _ ↦ pow_nonneg (hd2_nonneg i) m
    · have h2κ_le1 : 2 * κ ≤ 1 := by
        change 2 * (1 / (r : ℝ)) ≤ 1; rw [mul_one_div, div_le_one hr_pos]; linarith
      have hterm : ∀ i : Fin r, d₂ i ^ m ≤ d₂ i * (2 * κ) := by
        intro i
        have hm1 : m = (m - 1) + 1 := by omega
        rw [hm1, pow_succ']
        have hpow : d₂ i ^ (m - 1) ≤ (2 * κ) ^ (m - 1) :=
          pow_le_pow_left₀ (hd2_nonneg i) (hd2_le i) (m - 1)
        have hpow2 : (2 * κ) ^ (m - 1) ≤ 2 * κ :=
          (pow_le_pow_of_le_one (by positivity) h2κ_le1 (by omega)).trans_eq (pow_one _)
        exact mul_le_mul_of_nonneg_left (hpow.trans hpow2) (hd2_nonneg i)
      calc
        ∑ i : Fin r, d₂ i ^ m ≤ ∑ i : Fin r, d₂ i * (2 * κ) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin r, d₂ i) * (2 * κ) := (Finset.sum_mul _ _ _).symm
        _ = 2 * κ := by
          have hsum := hsum_d2_fn id rfl
          simp only [id_eq] at hsum
          have hsum1 : ∑ i : Fin r, d₂ i = 1 := by
            rw [hsum]
            change 2 * (1 / (r : ℝ)) + (r' : ℝ) * (((r : ℝ) - 2) / ((r : ℝ) * (r' : ℝ))) = 1
            field_simp [hr_pos.ne', hr'_pos.ne']
            ring
          rw [hsum1, one_mul]
  set t : ℝ := ∑ j : Fin n, if 0 < j.1 then prepWeight hn V j else 0
  have ht_nonneg : 0 ≤ t :=
    Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact prepWeight_nonneg hn V j
      · exact le_rfl
  have ht_le1 : t ≤ 1 := by
    calc
      t ≤ ∑ j : Fin n, prepWeight hn V j :=
        Finset.sum_le_sum fun j _ ↦ by
          split_ifs
          · exact le_rfl
          · exact prepWeight_nonneg hn V j
      _ = 1 := sum_prepWeight_eq_one hn hV
  have hcopy_ge : 2 * t ≤ qsfExpectedCopiesPerRound hn V := by
    rw [qsfExpectedCopiesPerRound, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : 0 < j.1
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [hj, hj0, ↓reduceIte]
      have h2j : (2 : ℝ) ≤ (j.1 : ℝ) + 1 := by exact_mod_cast (show 2 ≤ j.1 + 1 by omega)
      nlinarith [prepWeight_nonneg hn V j]
    · have hj0 : j.1 = 0 := by omega
      simp [hj0]
  set σ₁ := generalQsfReducedAncilla hn V (fun j ↦ j.1 + 1) θ (tensorPower n ρ₁)
  set σ₂ := generalQsfReducedAncilla hn V (fun j ↦ j.1 + 1) θ (tensorPower n ρ₂)
  have hσ₁ := isDensityMatrix_generalQsfReducedAncilla hn hV (fun j ↦ j.1 + 1) θ
    (isDensityMatrix_tensorPower n hρ₁)
  have hσ₂ := isDensityMatrix_generalQsfReducedAncilla hn hV (fun j ↦ j.1 + 1) θ
    (isDensityMatrix_tensorPower n hρ₂)
  have hdiff_mu : |(Cslib.Quantum.pauliX * σ₂).trace.re -
      (Cslib.Quantum.pauliX * σ₁).trace.re| ≤ 2 * (κ * t) := by
    rw [generalQsf_pauliX_expectation_re hn V θ hρ₁, generalQsf_pauliX_expectation_re hn V θ hρ₂,
      ← Finset.sum_sub_distrib]
    calc
      |∑ j : Fin n, (prepWeight hn V j * Real.sin (θ j) * (ρ₂ ^ (j.1 + 1)).trace.re -
          prepWeight hn V j * Real.sin (θ j) * (ρ₁ ^ (j.1 + 1)).trace.re)|
        ≤ ∑ j : Fin n, |prepWeight hn V j * Real.sin (θ j) *
            ((ρ₂ ^ (j.1 + 1)).trace.re - (ρ₁ ^ (j.1 + 1)).trace.re)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun j _ ↦ by ring_nf
      _ ≤ ∑ j : Fin n, (if 0 < j.1 then prepWeight hn V j else 0) * (2 * κ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : 0 < j.1
          · simp only [hj, ↓reduceIte, abs_mul, abs_of_nonneg (prepWeight_nonneg hn V j)]
            have hsin : |Real.sin (θ j)| ≤ 1 := Real.abs_sin_le_one (θ j)
            have h1 := htr1_pow (j.1 + 1) (by omega)
            have h2 := htr2_pow (j.1 + 1) (by omega)
            have htr_diff : |(ρ₂ ^ (j.1 + 1)).trace.re - (ρ₁ ^ (j.1 + 1)).trace.re| ≤ 2 * κ := by
              rw [abs_le]; constructor <;> linarith
            calc
              prepWeight hn V j * |Real.sin (θ j)| *
                  |(ρ₂ ^ (j.1 + 1)).trace.re - (ρ₁ ^ (j.1 + 1)).trace.re|
                ≤ prepWeight hn V j * 1 * (2 * κ) := by
                  have hw := prepWeight_nonneg hn V j
                  have hle1 : prepWeight hn V j * |Real.sin (θ j)| ≤ prepWeight hn V j * 1 :=
                    mul_le_mul_of_nonneg_left hsin hw
                  exact mul_le_mul hle1 htr_diff (abs_nonneg _) (by linarith)
              _ = prepWeight hn V j * (2 * κ) := by ring
          · have hj0 : j.1 = 0 := by omega
            rw [ite_eq_right hj, zero_mul]
            simp only [hj0, zero_add, pow_one, hρ₁.trace_eq_one, hρ₂.trace_eq_one, sub_self,
              mul_zero, abs_zero, le_rfl]
      _ = t * (2 * κ) := (Finset.sum_mul _ _ _).symm
      _ = 2 * (κ * t) := by ring
  rcases ht_nonneg.eq_or_lt with ht0 | ht_pos
  · -- Impossible: if `t = 0`, the two outcome PMFs are identical, contradicting Le Cam's bound.
    exfalso
    have hmu_eq : (Cslib.Quantum.pauliX * σ₂).trace.re = (Cslib.Quantum.pauliX * σ₁).trace.re := by
      have h0 : |(Cslib.Quantum.pauliX * σ₂).trace.re -
          (Cslib.Quantum.pauliX * σ₁).trace.re| ≤ 0 := by
        simpa [← ht0] using hdiff_mu
      linarith [abs_nonpos_iff.mp h0]
    have hpmf_eq : generalQsfOutcomePMF hn hV θ hρ₁ = generalQsfOutcomePMF hn hV θ hρ₂ := by
      ext b
      have hfalse : (pauliXPOVM.measureDensity σ₁ hσ₁ false).toReal =
          (pauliXPOVM.measureDensity σ₂ hσ₂ false).toReal := by
        rw [pauliXPOVM_false_toReal hσ₁, pauliXPOVM_false_toReal hσ₂, hmu_eq]
      have hne_top1 : ∀ c : Bool, pauliXPOVM.measureDensity σ₁ hσ₁ c ≠ ⊤ :=
        fun c ↦ PMF.apply_ne_top _ c
      have hne_top2 : ∀ c : Bool, pauliXPOVM.measureDensity σ₂ hσ₂ c ≠ ⊤ :=
        fun c ↦ PMF.apply_ne_top _ c
      have hsum1 := sum_pmf_toReal (pauliXPOVM.measureDensity σ₁ hσ₁)
      have hsum2 := sum_pmf_toReal (pauliXPOVM.measureDensity σ₂ hσ₂)
      rw [Fintype.sum_bool] at hsum1 hsum2
      have htrue : (pauliXPOVM.measureDensity σ₁ hσ₁ true).toReal =
          (pauliXPOVM.measureDensity σ₂ hσ₂ true).toReal := by linarith
      cases b
      · exact (ENNReal.toReal_eq_toReal_iff' (hne_top1 false) (hne_top2 false)).mp hfalse
      · exact (ENNReal.toReal_eq_toReal_iff' (hne_top1 true) (hne_top2 true)).mp htrue
    have htv := leCam_two_point_tv_ge
      (Cslib.Probability.PMF.pi fun _ : Fin M ↦ generalQsfOutcomePMF hn hV θ hρ₁)
      (Cslib.Probability.PMF.pi fun _ : Fin M ↦ generalQsfOutcomePMF hn hV θ hρ₂)
      est hsep (hall ρ₁ hρ₁ hκ₁) (hall ρ₂ hρ₂ hκ₂)
    rw [hpmf_eq, tvDist_self] at htv
    linarith
  · -- Positive tail weight `t > 0`: bound variance `p₁(false) * (1 - p₁(false)) ≥ (15/64) * t`.
    have hmu1_abs : |(Cslib.Quantum.pauliX * σ₁).trace.re| ≤ 1 - (15 / 16 : ℝ) * t := by
      rw [generalQsf_pauliX_expectation_re hn V θ hρ₁]
      calc
        |∑ j : Fin n, prepWeight hn V j * Real.sin (θ j) * (ρ₁ ^ (j.1 + 1)).trace.re|
          ≤ ∑ j : Fin n, |prepWeight hn V j * Real.sin (θ j) * (ρ₁ ^ (j.1 + 1)).trace.re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, (prepWeight hn V j -
              (15 / 16 : ℝ) * (if 0 < j.1 then prepWeight hn V j else 0)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (prepWeight_nonneg hn V j)]
            have hsin : |Real.sin (θ j)| ≤ 1 := Real.abs_sin_le_one (θ j)
            have hw := prepWeight_nonneg hn V j
            by_cases hj : 0 < j.1
            · simp only [hj, ↓reduceIte]
              have h1 := htr1_pow (j.1 + 1) (by omega)
              have hκ16 : κ ≤ 1 / 16 := by
                change 1 / (r : ℝ) ≤ 1 / 16
                exact one_div_le_one_div_of_le (by norm_num) hr16
              have htr_abs : |(ρ₁ ^ (j.1 + 1)).trace.re| ≤ 1 / 16 := by
                rw [abs_of_nonneg h1.1]; linarith
              have hle1 : prepWeight hn V j * |Real.sin (θ j)| ≤ prepWeight hn V j := by
                nlinarith
              calc
                prepWeight hn V j * |Real.sin (θ j)| * |(ρ₁ ^ (j.1 + 1)).trace.re|
                  ≤ prepWeight hn V j * (1 / 16 : ℝ) :=
                    mul_le_mul hle1 htr_abs (abs_nonneg _) hw
                _ = prepWeight hn V j - (15 / 16 : ℝ) * prepWeight hn V j := by ring
            · have hj0 : j.1 = 0 := by omega
              rw [ite_eq_right hj, mul_zero, sub_zero]
              simp only [hj0, zero_add, pow_one, hρ₁.trace_eq_one, Complex.one_re, abs_one,
                mul_one]
              nlinarith
        _ = (∑ j : Fin n, prepWeight hn V j) - (15 / 16 : ℝ) * t := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 1 - (15 / 16 : ℝ) * t := by rw [sum_prepWeight_eq_one hn hV]
    have hp1_lo : (15 / 32 : ℝ) * t ≤ (pauliXPOVM.measureDensity σ₁ hσ₁ false).toReal := by
      rw [pauliXPOVM_false_toReal hσ₁]
      linarith [(abs_le.mp hmu1_abs).1]
    have hp1_hi : (pauliXPOVM.measureDensity σ₁ hσ₁ false).toReal ≤ 1 - (15 / 32 : ℝ) * t := by
      rw [pauliXPOVM_false_toReal hσ₁]
      linarith [(abs_le.mp hmu1_abs).2]
    have hvar : (15 / 64 : ℝ) * t ≤ (pauliXPOVM.measureDensity σ₁ hσ₁ false).toReal *
        (1 - (pauliXPOVM.measureDensity σ₁ hσ₁ false).toReal) := by
      have hquad : ((15 / 32 : ℝ) * t) * (1 - (15 / 32 : ℝ) * t) ≤
          (pauliXPOVM.measureDensity σ₁ hσ₁ false).toReal *
            (1 - (pauliXPOVM.measureDensity σ₁ hσ₁ false).toReal) := by
        nlinarith
      nlinarith
    have hM := pauliX_leCam_variance_lower_bound hσ₁ hσ₂ est (mul_pos hκ_pos ht_pos)
      (by positivity) hsep hvar hdiff_mu (hall ρ₁ hρ₁ hκ₁) (hall ρ₂ hρ₂ hκ₂)
    have hMt : (15 : ℝ) / (208 * κ ^ 2) ≤ (M : ℝ) * t := by
      have heq : (4 : ℝ) * ((15 / 64 : ℝ) * t) / (13 * (κ * t) ^ 2) =
          (15 : ℝ) / (208 * κ ^ 2) / t := by
        field_simp [hκ_pos.ne', ht_pos.ne']
        ring
      rw [heq, div_le_iff₀ ht_pos] at hM
      exact hM
    constructor
    · have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
    · have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have h2x : (15 : ℝ) / (104 * κ ^ 2) = 2 * ((15 : ℝ) / (208 * κ ^ 2)) := by ring
      nlinarith

/-- **Refutation of Proposition 1 (`\label{co:entropy}`, `main.tex:659-661`, `arXiv:2412.01696`)**:
for every constant $C > 0$ and every polylogarithmic power $p \in \mathbb{N}$, it is false that the
QSF framework (with any polynomial degree $n \ge 1$, any state-preparation unitary $V \in U(n)$,
any rotation angles $\theta$, and any classical post-processing estimator of $M$ Pauli-$X$
outcomes, even with optimal state recycling) can approximate the von Neumann entropy
$\mathcal{S}(\rho)$ up to precision $\varepsilon$ with failure probability $\le 1/3$ using at most
$C \cdot \frac{(\ln(2/(\varepsilon\kappa)))^p}{\varepsilon^2 \kappa}$ copies on all density
matrices with exact minimal nonzero eigenvalue $\kappa$. -/
theorem refute_proposition_entropy_sample_complexity (C : ℝ) (p : ℕ) :
    ¬ (∀ (r : ℕ), 16 ≤ r →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 8 →
      let κ : ℝ := (1 : ℝ) / (r : ℝ)
      ∃ (n : ℕ) (hn : 0 < n) (V : Matrix (Fin n) (Fin n) ℂ)
        (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (θ : Fin n → ℝ)
        (M : ℕ) (est : (Fin M → Bool) → ℝ),
        (M : ℝ) * qsfExpectedCopiesPerRound hn V ≤
          C * Real.log (2 / (ε * κ)) ^ p / (ε ^ 2 * κ) ∧
        ∀ (ρ : Matrix (Fin r) (Fin r) ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ),
          HasMinNonzeroEigenvalue ρ κ →
          ((Cslib.Probability.PMF.pi fun _ : Fin M ↦
            generalQsfOutcomePMF hn hV θ hρ).toOuterMeasure
            {ω | ε ≤ |est ω - ρ.vonNeumannEntropy|}).toReal ≤ 1 / 3) := by
  intro hclaim
  obtain ⟨r, hr16, hlt⟩ := exists_nat_ge_mul_log_pow_lt 16
    (A := 16) (C := 64 * C) (c := 15 / 104) (by norm_num) (by norm_num) p
  obtain ⟨n, hn, V, hV, θ, M, est, hbound, hall⟩ :=
    hclaim r hr16 (1 / 8) (by norm_num) le_rfl
  have hlb := (entropy_qsf_universal_copy_lower_bound hr16 (by norm_num) le_rfl hn hV θ est hall).2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h1 : (15 : ℝ) / (104 * ((1 : ℝ) / (r : ℝ)) ^ 2) = (15 / 104 : ℝ) * (r : ℝ) ^ 2 := by
    field_simp [hr_pos.ne']
  have h2 : C * Real.log (2 / ((1 / 8 : ℝ) * ((1 : ℝ) / (r : ℝ)))) ^ p /
      ((1 / 8 : ℝ) ^ 2 * ((1 : ℝ) / (r : ℝ))) =
      (64 * C * Real.log (16 * (r : ℝ)) ^ p) * (r : ℝ) := by
    have harg : (2 : ℝ) / ((1 / 8 : ℝ) * ((1 : ℝ) / (r : ℝ))) = 16 * (r : ℝ) := by
      field_simp [hr_pos.ne']
      ring
    rw [harg]
    field_simp [hr_pos.ne']
    ring
  rw [h1] at hlb
  rw [h2] at hbound
  have hle : (15 / 104 : ℝ) * (r : ℝ) ^ 2 ≤ (64 * C * Real.log (16 * (r : ℝ)) ^ p) * (r : ℝ) :=
    hlb.trans hbound
  have hcancel : (15 / 104 : ℝ) * (r : ℝ) ≤ 64 * C * Real.log (16 * (r : ℝ)) ^ p := by
    nlinarith
  linarith

/-- Concrete non-degenerate joint-hypothesis witness confirming the standing hypotheses of
Proposition 1 and `entropy_qsf_estimate_explicit_gamma` are jointly satisfiable:
$\rho = \mathrm{diag}(3/4, 1/4)$ with exact minimal nonzero eigenvalue $\kappa = 1/4$,
$\varepsilon = 1/4$, $\delta = 1/10$, and truncation degree $N = 15$. -/
theorem proposition_entropy_standing_witness :
    ∃ (ρ : Matrix Bool Bool ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ),
      HasMinNonzeroEigenvalue ρ (1 / 4) ∧
      |entropyTaylorPoly 15 ρ - ρ.vonNeumannEntropy| ≤ (1 / 4 : ℝ) / 2 ∧
      ∃ M : ℕ, 0 < M ∧
        (Cslib.Probability.PMF.pi fun _ : Fin M ↦
          qsfOutcomePMF (Nat.succ_pos 15) (entropyTaylorCoeff 15)
            (fun j ↦ qsfAngle (entropyTaylorCoeff 15 j)) hρ).toOuterMeasure
          {ω | (1 / 4 : ℝ) ≤ |qsfSampleMean (coeffL1Norm (entropyTaylorCoeff 15)) ω -
            ρ.vonNeumannEntropy|} ≤ ENNReal.ofReal (1 / 10 : ℝ) := by
  let d : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  let ρ : Matrix Bool Bool ℂ := Matrix.diagonal fun b ↦ (d b : ℂ)
  have hρ : Cslib.Quantum.IsDensityMatrix ρ :=
    isDensityMatrix_diagonal (fun b ↦ by cases b <;> norm_num [d])
      (by simp [d]; norm_num)
  have hκ : HasMinNonzeroEigenvalue ρ (1 / 4) :=
    hasMinNonzeroEigenvalue_diagonal (by norm_num)
      (fun b ↦ by cases b <;> norm_num [d])
      (fun b ↦ by cases b <;> norm_num [d])
      ⟨true, by simp [d]⟩
  have hN15 : Real.log (2 / ((1 / 4 : ℝ) * (1 / 4 : ℝ))) /
      Real.log (1 / (1 - (1 / 4 : ℝ))) ≤ (15 : ℝ) := by
    have hnum_eq : (2 : ℝ) / ((1 / 4 : ℝ) * (1 / 4 : ℝ)) = 32 := by norm_num
    have hden_eq : (1 : ℝ) / (1 - (1 / 4 : ℝ)) = 4 / 3 := by norm_num
    rw [hnum_eq, hden_eq]
    have hlog_den : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      norm_num at h
      exact h
    have hlog_num : Real.log 32 ≤ 15 / 4 := by
      have h32 : (32 : ℝ) ≤ (9 / 8 : ℝ) ^ 30 := by norm_num
      have h1 : Real.log 32 ≤ Real.log ((9 / 8 : ℝ) ^ 30) :=
        Real.log_le_log (by norm_num) h32
      rw [Real.log_pow] at h1
      have h98 : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  set M := max 1 (Nat.ceil (8 * coeffL1Norm (entropyTaylorCoeff 15) ^ 2 / (1 / 4 : ℝ) ^ 2 *
    Real.log (2 / (1 / 10 : ℝ))))
  refine ⟨ρ, hρ, hκ,
    abs_entropyTaylorPoly_sub_vonNeumannEntropy_le hρ hκ.toGE (by norm_num) (by norm_num) hN15,
    M, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  exact entropy_qsf_estimate_explicit_gamma hρ hκ.toGE (by norm_num) (by norm_num) (by norm_num)
    (by decide) hN15 (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _)))

end RefutationOfProposition1

end Papers.arxiv_2412_01696
