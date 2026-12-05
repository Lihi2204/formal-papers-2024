module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2412_05991.FockArithmetic

import Mathlib.Data.Nat.Prime.Nth
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Finite-Site Bose–Hubbard Spectrum and Ground-State Transitions

Polynomial Bargmann–Fock representation of the finite-$N$ prime-site Bose–Hubbard model, its
$s$-independent multi-particle partition spectrum, and interacting ground-state transitions.

## Source correspondence
`arXiv:2412.05991v1`, Subsection 6.4 (lines 1051–1055), Subsection 6.5, and Subsection 6.6
with Figure 1.

## Formalization Notes
In `arXiv:2412.05991v1`, Subsection 6.5, `\label{eigsn2}` (line 1105) writes $+2\tau$ instead of
$-2\tau$ on $|\vec{\alpha}\rangle$: under `\label{eigs1}` and `\label{LeibD}`, the operator acts
with $-2\tau$ (`finiteLinearHamiltonian_modePoly`, matching Subsection 6.6 and Figure 1),
preserving the eigenvalue set (`setOf_finiteLinearEigval_eq_add_cos`) while reversing state
assignments (`finiteLinearHamiltonian_dimer_sign_counterexample`).
-/

public section
noncomputable section
open Complex Finset MvPolynomial
open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2412_05991

private abbrev Poly (N : ℕ) := MvPolynomial (Fin N) ℂ
private abbrev HomPoly (N n : ℕ) := homogeneousSubmodule (Fin N) ℂ n

/-! ### Prime site labeling and ratio weights -/
/-- The $(j + 1)$-th prime site $p_{j+1}$ ($0$-indexed by $j \in \mathbb{N}$). -/
def nthPrimeSite (j : ℕ) : Nat.Primes := ⟨Nat.nth Nat.Prime j, Nat.prime_nth_prime j⟩
@[simp] theorem nthPrimeSite_zero : nthPrimeSite 0 = ⟨2, Nat.prime_two⟩ :=
  Subtype.ext Nat.nth_prime_zero_eq_two
@[simp] theorem nthPrimeSite_one : nthPrimeSite 1 = ⟨3, Nat.prime_three⟩ :=
  Subtype.ext Nat.nth_prime_one_eq_three
@[simp] theorem nthPrimeSite_two : nthPrimeSite 2 = ⟨5, Nat.prime_five⟩ :=
  Subtype.ext Nat.nth_prime_two_eq_five
/-- Prime-product Fock label $\prod_{j=0}^{N-1} p_{j+1}^{\alpha_j} \in \mathbb{N}_+$. -/
def siteOccupationPNat (N : ℕ) (α : Fin N → ℕ) : ℕ+ := ∏ j : Fin N, (nthPrimeSite j.1 : ℕ+) ^ α j
@[simp] theorem primeOmega_siteOccupationPNat (N : ℕ) (α : Fin N → ℕ) :
    primeOmega (siteOccupationPNat N α) = ∑ j : Fin N, α j := by
  rw [siteOccupationPNat]; induction (univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [prod_insert h, primeOmega_mul, primeOmega_pow, sum_insert h, ih]
/-- Nearest-neighbor prime ratio weight $a_j = (p_j / p_{j+1})^{-s^*}$ on an $N$-site array. -/
def primeRatioWeight (N : ℕ) (s : ℂ) (j : Fin (N - 1)) : ℂ :=
  (((nthPrimeSite j.1 : ℕ) : ℂ) / ((nthPrimeSite (j.1 + 1) : ℕ) : ℂ)) ^ (-star s)
/-- Every prime ratio weight $a_j = (p_j / p_{j+1})^{-s^*}$ is nonzero. -/
theorem primeRatioWeight_ne_zero (N : ℕ) (s : ℂ) (j : Fin (N - 1)) : primeRatioWeight N s j ≠ 0 :=
  by rw [primeRatioWeight, cpow_def_of_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr
       (nthPrimeSite j.1).2.ne_zero) (Nat.cast_ne_zero.mpr (nthPrimeSite (j.1 + 1)).2.ne_zero))]
     exact exp_ne_zero _
/-- Dimer ratio weight on sites $\{2, 3\}$: $a_0 = (2/3)^{-s^*}$ and $a_0^{-1} = (3/2)^{-s^*}$. -/
theorem primeRatioWeight_dimer (s : ℂ) :
    primeRatioWeight 2 s ⟨0, by omega⟩ = ((2 : ℂ) / 3) ^ (-star s) ∧
      (primeRatioWeight 2 s ⟨0, by omega⟩)⁻¹ = ((3 : ℂ) / 2) ^ (-star s) := by
  have h0 : primeRatioWeight 2 s ⟨0, by omega⟩ = ((2 : ℂ) / 3) ^ (-star s) := by
    simp [primeRatioWeight]
  refine ⟨h0, ?_⟩; rw [h0, show ((2 : ℂ) / 3) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show ((3 : ℂ) / 2) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by norm_num)),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by norm_num)), ← ofReal_log (by norm_num),
    ← ofReal_log (by norm_num), ← exp_neg, show (3 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ by norm_num,
    Real.log_inv, ofReal_neg]; congr 1; ring

/-! ### Polynomial hopping and number derivations -/
private lemma derivation_sum_apply {ι : Type*} {N : ℕ} (s : Finset ι)
    (F : ι → Derivation ℂ (Poly N) (Poly N)) (p : Poly N) : (∑ i ∈ s, F i) p = ∑ i ∈ s, F i p := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert _ _ h ih => simp [sum_insert h, ih]
/-- Nearest-neighbor hopping derivation on $N$-site polynomials. -/
def finiteHoppingDeriv (N : ℕ) (a : Fin (N - 1) → ℂ) :
    Derivation ℂ (MvPolynomial (Fin N) ℂ) (MvPolynomial (Fin N) ℂ) :=
  ∑ j : Fin (N - 1),
    (a j • ((X ⟨j.1, by omega⟩ : MvPolynomial (Fin N) ℂ) • pderiv ⟨j.1 + 1, by omega⟩) +
      (a j)⁻¹ • ((X ⟨j.1 + 1, by omega⟩ : MvPolynomial (Fin N) ℂ) • pderiv ⟨j.1, by omega⟩))
/-- Explicit partial-derivative expansion of `finiteHoppingDeriv`. -/
theorem finiteHoppingDeriv_eq_sum_pderiv (N : ℕ) (a : Fin (N - 1) → ℂ)
    (f : MvPolynomial (Fin N) ℂ) : finiteHoppingDeriv N a f = ∑ j : Fin (N - 1),
      (a j • (X ⟨j.1, by omega⟩ * pderiv ⟨j.1 + 1, by omega⟩ f) +
        (a j)⁻¹ • (X ⟨j.1 + 1, by omega⟩ * pderiv ⟨j.1, by omega⟩ f)) := by
  rw [finiteHoppingDeriv, derivation_sum_apply]; simp [smul_eq_mul, Algebra.smul_def, algebraMap_eq]
/-- Two-site dimer hopping operator on $\{2, 3\}$ with weights $(2/3)^{-s^*}$ and $(3/2)^{-s^*}$. -/
theorem finiteHoppingDeriv_dimer (s : ℂ) (τ : ℝ) (f : MvPolynomial (Fin 2) ℂ) :
    -((τ : ℂ) • finiteHoppingDeriv 2 (primeRatioWeight 2 s) f) = -((τ : ℂ) •
      (((2 : ℂ) / 3) ^ (-star s) • (X 0 * pderiv 1 f) +
        ((3 : ℂ) / 2) ^ (-star s) • (X 1 * pderiv 0 f))) := by
  rcases primeRatioWeight_dimer s with ⟨h0, hinv⟩
  rw [finiteHoppingDeriv_eq_sum_pderiv, Fin.sum_univ_one]; congr 2
  exact congrArg₂ _ (congrArg (· • _) h0) (congrArg (· • _) hinv)
/-- Leibniz product rule $D(f g) = D(f) g + f D(g)$ for `finiteHoppingDeriv`. -/
theorem finiteHoppingDeriv_leibniz (N : ℕ) (a : Fin (N - 1) → ℂ) (f g : MvPolynomial (Fin N) ℂ) :
    finiteHoppingDeriv N a (f * g) =
      finiteHoppingDeriv N a f * g + f * finiteHoppingDeriv N a g := by
  rw [(finiteHoppingDeriv N a).leibniz f g]; simp only [smul_eq_mul]; ring
/-- Total particle-number derivation $\hat{N} = \sum_{j=0}^{N-1} X_j \partial_{X_j}$. -/
def finiteNumberDeriv (N : ℕ) : Derivation ℂ (MvPolynomial (Fin N) ℂ) (MvPolynomial (Fin N) ℂ) :=
  ∑ j : Fin N, X (R := ℂ) j • pderiv j
/-- Explicit Euler operator representation $\hat{N} f = \sum_{j=0}^{N-1} X_j \partial_{X_j} f$. -/
theorem finiteNumberDeriv_eq_sum_pderiv (N : ℕ) (f : MvPolynomial (Fin N) ℂ) :
    finiteNumberDeriv N f = ∑ j : Fin N, X j * pderiv j f := by
  rw [finiteNumberDeriv, derivation_sum_apply]; simp [smul_eq_mul]
/-- Homogeneous degree-$n$ polynomials are eigenfunctions of `finiteNumberDeriv`. -/
theorem finiteNumberDeriv_apply_of_mem_homogeneous (N n : ℕ) {f : MvPolynomial (Fin N) ℂ}
    (hf : f ∈ homogeneousSubmodule (Fin N) ℂ n) : finiteNumberDeriv N f = (n : ℂ) • f := by
  rw [finiteNumberDeriv_eq_sum_pderiv, ((mem_homogeneousSubmodule n f).mp hf).sum_X_mul_pderiv,
    Nat.cast_smul_eq_nsmul]
/-- The hopping derivation preserves every $n$-particle homogeneous subspace. -/
theorem finiteHoppingDeriv_mem_homogeneous (N : ℕ) (a : Fin (N - 1) → ℂ) (n : ℕ)
    {f : MvPolynomial (Fin N) ℂ} (hf : f ∈ homogeneousSubmodule (Fin N) ℂ n) :
    finiteHoppingDeriv N a f ∈ homogeneousSubmodule (Fin N) ℂ n := by
  rw [mem_homogeneousSubmodule] at hf ⊢; rcases n with _ | m
  · rw [(homogeneousComponent_eq_self hf).symm.trans (homogeneousComponent_zero f), derivation_C]
    exact isHomogeneous_zero (Fin N) ℂ 0
  · have hp (i₁ i₂) : (X (R := ℂ) i₁ * pderiv i₂ f).IsHomogeneous (m + 1) := by
      simpa [Nat.add_comm] using (isHomogeneous_X (R := ℂ) i₁).mul hf.pderiv
    rw [finiteHoppingDeriv_eq_sum_pderiv]; refine IsHomogeneous.sum _ _ (m + 1) fun j _ ↦ ?_
    simpa [Algebra.smul_def, algebraMap_eq] using ((hp _ _).C_mul _).add ((hp _ _).C_mul _)

/-! ### One-particle hopping matrix and $s$-independent spectrum -/
/-- One-particle tridiagonal hopping matrix on $N$ sites with superdiagonal $a_j$. -/
def hoppingMatrix (N : ℕ) (a : Fin (N - 1) → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if h₁ : i.1 + 1 = j.1 then a ⟨i.1, by omega⟩
    else if h₂ : j.1 + 1 = i.1 then (a ⟨j.1, by omega⟩)⁻¹ else 0
@[simp] theorem hoppingMatrix_apply (N : ℕ) (a : Fin (N - 1) → ℂ) (i j : Fin N) :
    hoppingMatrix N a i j = if h₁ : i.1 + 1 = j.1 then a ⟨i.1, by omega⟩
      else if h₂ : j.1 + 1 = i.1 then (a ⟨j.1, by omega⟩)⁻¹ else 0 := by rfl
/-- `hoppingMatrix N a` represents `finiteHoppingDeriv N a` in the coordinate basis $\{X_k\}$. -/
theorem finiteHoppingDeriv_X (N : ℕ) (a : Fin (N - 1) → ℂ) (k : Fin N) :
    finiteHoppingDeriv N a (X k) = ∑ i : Fin N, hoppingMatrix N a i k • X i := by
  have := k.2; rw [finiteHoppingDeriv_eq_sum_pderiv]
  simp only [pderiv_X, Pi.single_apply, Fin.ext_iff, sum_add_distrib]
  have hsplit (i : Fin N) : hoppingMatrix N a i k • X (R := ℂ) i =
      (if h₁ : i.1 + 1 = k.1 then a ⟨i.1, by omega⟩ • X i else 0) +
        (if h₂ : k.1 + 1 = i.1 then (a ⟨k.1, by omega⟩)⁻¹ • X i else 0) := by
    rw [hoppingMatrix_apply]; split_ifs <;> first | omega | simp
  simp_rw [hsplit, sum_add_distrib]; congr 1
  · by_cases hk : 0 < k.1
    · rw [Fintype.sum_eq_single (⟨k.1 - 1, by omega⟩ : Fin (N - 1)) fun _ h ↦ by
          simp [Fin.ext_iff] at h ⊢; omega, Fintype.sum_eq_single (⟨k.1 - 1, by omega⟩ : Fin N)
          fun _ h ↦ by simp [Fin.ext_iff] at h ⊢; omega]; simp [show k.1 - 1 + 1 = k.1 by omega]
    · simp [show ∀ j : Fin (N - 1), k.1 ≠ j.1 + 1 by omega,
        show ∀ i : Fin N, ¬ (i.1 + 1 = k.1) by omega]
  · by_cases hk' : k.1 + 1 < N
    · rw [Fintype.sum_eq_single (⟨k.1, by omega⟩ : Fin (N - 1)) fun _ h ↦ by
          simp [Fin.ext_iff] at h ⊢; omega, Fintype.sum_eq_single (⟨k.1 + 1, hk'⟩ : Fin N)
          fun _ h ↦ by simp [Fin.ext_iff] at h ⊢; omega]; simp
    · simp [show ∀ j : Fin (N - 1), k.1 ≠ j.1 from fun j ↦ by have := j.2; omega,
        show ∀ i : Fin N, ¬ (k.1 + 1 = i.1) by omega]
/-- Cumulative diagonal gauge factor $d_k = \prod_{r < k} a_r^{-1}$. -/
def hoppingDiagScale (N : ℕ) (a : Fin (N - 1) → ℂ) (k : Fin N) : ℂ :=
  ∏ r : Fin k.1, (a ⟨r.1, by omega⟩)⁻¹
private lemma hoppingDiagScale_step (N : ℕ) (a : Fin (N - 1) → ℂ) {i j : Fin N}
    (h : i.1 + 1 = j.1) : hoppingDiagScale N a j = hoppingDiagScale N a i * (a ⟨i.1, by omega⟩)⁻¹ :=
  by rcases i with ⟨_, _⟩; rcases j with ⟨_, _⟩; cases h
     simp only [hoppingDiagScale, Fin.prod_univ_castSucc]; rfl
/-- Non-vanishing of `hoppingDiagScale` whenever all nearest-neighbor weights are nonzero. -/
theorem hoppingDiagScale_ne_zero (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0) (k : Fin N) :
    hoppingDiagScale N a k ≠ 0 := prod_ne_zero_iff.mpr fun r _ ↦ inv_ne_zero (ha ⟨r.1, by omega⟩)
private lemma diag_scale_props (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0) :
    (Matrix.diagonal (hoppingDiagScale N a))⁻¹ =
        Matrix.diagonal (fun k ↦ (hoppingDiagScale N a k)⁻¹) ∧
      Matrix.diagonal (hoppingDiagScale N a) * (Matrix.diagonal (hoppingDiagScale N a))⁻¹ = 1 ∧
      (Matrix.diagonal (hoppingDiagScale N a))⁻¹ * Matrix.diagonal (hoppingDiagScale N a) = 1 := by
  have hinv : (Matrix.diagonal (hoppingDiagScale N a))⁻¹ =
      Matrix.diagonal (fun k ↦ (hoppingDiagScale N a k)⁻¹) := Matrix.inv_eq_left_inv <| by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun i ↦ inv_mul_cancel₀ (hoppingDiagScale_ne_zero N ha i))
  refine ⟨hinv, ?_, ?_⟩ <;> rw [hinv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  · exact congrArg _ (funext fun i ↦ mul_inv_cancel₀ (hoppingDiagScale_ne_zero N ha i))
  · exact congrArg _ (funext fun i ↦ inv_mul_cancel₀ (hoppingDiagScale_ne_zero N ha i))
/-- Diagonal similarity reducing `hoppingMatrix N a` to `hoppingMatrix N 1`. -/
theorem diagonal_hoppingDiagScale_inv_mul_hoppingMatrix (N : ℕ) {a : Fin (N - 1) → ℂ}
    (ha : ∀ j, a j ≠ 0) : (Matrix.diagonal (hoppingDiagScale N a))⁻¹ * hoppingMatrix N a *
      Matrix.diagonal (hoppingDiagScale N a) = hoppingMatrix N (fun _ ↦ 1) := by
  rw [(diag_scale_props N ha).1]; ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hoppingMatrix_apply, hoppingMatrix_apply]
  by_cases h₁ : i.1 + 1 = j.1
  · have := hoppingDiagScale_ne_zero N ha i; have := ha ⟨i.1, by omega⟩
    simp only [h₁, ↓reduceDIte, hoppingDiagScale_step N a h₁]; field_simp
  · by_cases h₂ : j.1 + 1 = i.1
    · have := hoppingDiagScale_ne_zero N ha j; have := ha ⟨j.1, by omega⟩
      simp only [h₁, h₂, ↓reduceDIte, hoppingDiagScale_step N a h₂, inv_one]; field_simp
    · simp [h₁, h₂]
private lemma hoppingMatrix_eq_conj_one (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0) :
    hoppingMatrix N a = Matrix.diagonal (hoppingDiagScale N a) * hoppingMatrix N (fun _ ↦ 1) *
      (Matrix.diagonal (hoppingDiagScale N a))⁻¹ := by
  rw [← diagonal_hoppingDiagScale_inv_mul_hoppingMatrix N ha, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, (diag_scale_props N ha).2.1, Matrix.one_mul, Matrix.mul_assoc,
    (diag_scale_props N ha).2.1, Matrix.mul_one]
/-- Characteristic-polynomial invariance of `hoppingMatrix N a` for nonzero weights `a`. -/
theorem charpoly_hoppingMatrix_eq_one (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0) :
    (hoppingMatrix N a).charpoly = (hoppingMatrix N (fun _ ↦ 1)).charpoly := by
  rw [hoppingMatrix_eq_conj_one N ha, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    (diag_scale_props N ha).2.2, Matrix.one_mul]
/-- Invariance of `(hoppingMatrix N (primeRatioWeight N s)).charpoly` with respect to $s$. -/
theorem charpoly_hoppingMatrix_primeRatioWeight (N : ℕ) (s : ℂ) :
    (hoppingMatrix N (primeRatioWeight N s)).charpoly = (hoppingMatrix N (fun _ ↦ 1)).charpoly :=
  charpoly_hoppingMatrix_eq_one N (primeRatioWeight_ne_zero N s)
/-- Representation of `hoppingMatrix N 1` via `Matrix.poissonTridiag N`: $M_0 = 2 I_N - T_N$. -/
theorem hoppingMatrix_one_eq_two_sub_poissonTridiag (N : ℕ) : hoppingMatrix N (fun _ ↦ 1) =
    (2 • (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.poissonTridiag N).map Complex.ofReal := by
  ext i j; simp only [hoppingMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.poissonTridiag_apply, inv_one]; by_cases h0 : i = j
  · subst h0; simp
  · by_cases h1 : i.1 + 1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1 <;>
      simp [h0, show i.1 ≠ j.1 from Fin.val_ne_of_ne h0, h1, h2]
/-- Single-particle hopping eigenvalue $\lambda_k = 2 \cos((k + 1)\pi / (N + 1))$. -/
def hoppingSingleEigval (N : ℕ) (k : Fin N) : ℝ :=
  2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1))
@[simp] theorem hoppingSingleEigval_apply (N : ℕ) (k : Fin N) : hoppingSingleEigval N k =
    2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) := by rfl
/-- Gauge-scaled discrete sine eigenvector of `hoppingMatrix N a` associated with mode $k$. -/
def hoppingEigvec (N : ℕ) (a : Fin (N - 1) → ℂ) (k : Fin N) : Fin N → ℂ :=
  fun j ↦ hoppingDiagScale N a j * (Matrix.discreteSineMode N k j : ℂ)
/-- Every mode vector `hoppingEigvec N a k` is nonzero whenever `a` has nonzero entries. -/
theorem hoppingEigvec_ne_zero (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0) (k : Fin N) :
    hoppingEigvec N a k ≠ 0 := fun h0 ↦ Matrix.discreteSineMode_ne_zero N k <| funext fun j ↦
  ofReal_eq_zero.mp ((mul_eq_zero.mp (congr_fun h0 j)).resolve_left
    (hoppingDiagScale_ne_zero N ha j))
/-- Exact eigenpair action of `hoppingMatrix N a` on `hoppingEigvec N a k`. -/
theorem mulVec_hoppingMatrix_hoppingEigvec (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0)
    (k : Fin N) : hoppingMatrix N a *ᵥ hoppingEigvec N a k =
      (hoppingSingleEigval N k : ℂ) • hoppingEigvec N a k := by
  let S := Matrix.diagonal (hoppingDiagScale N a)
  let v₀ : Fin N → ℂ := fun j ↦ (Matrix.discreteSineMode N k j : ℂ)
  have hreal : (2 • (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.poissonTridiag N) *ᵥ
      Matrix.discreteSineMode N k = hoppingSingleEigval N k • Matrix.discreteSineMode N k := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_poissonTridiag_discreteSineMode]; ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hoppingSingleEigval_apply]
    rw [mul_comm (2 : ℝ), ← div_div, show (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) =
      2 * (((k.1 + 1 : ℝ) * Real.pi / ((N : ℝ) + 1)) / 2) by push_cast; ring,
      Real.cos_two_mul, Real.cos_sq']; ring
  have h0 : hoppingMatrix N (fun _ ↦ 1) *ᵥ v₀ = (hoppingSingleEigval N k : ℂ) • v₀ := by
    rw [hoppingMatrix_one_eq_two_sub_poissonTridiag]; ext i; have hi := congr_fun hreal i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, v₀] at hi ⊢
    exact_mod_cast hi
  rw [show hoppingEigvec N a k = S *ᵥ v₀ from funext fun _ ↦ by
    simp [hoppingEigvec, S, v₀, Matrix.mulVec_diagonal], hoppingMatrix_eq_conj_one N ha]
  change (S * hoppingMatrix N (fun _ ↦ 1) * S⁻¹) *ᵥ (S *ᵥ v₀) = _ • (S *ᵥ v₀)
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, (diag_scale_props N ha).2.2, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_smul]
/-- Strict decrease of single-particle eigenvalues $k \mapsto \lambda_k$. -/
theorem strictAnti_hoppingSingleEigval (N : ℕ) : StrictAnti (hoppingSingleEigval N) := by
  intro k₁ k₂ hk; rw [hoppingSingleEigval_apply, hoppingSingleEigval_apply]
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hmem (k : Fin N) : ((((k.1 + 1 : ℕ) : ℝ) * Real.pi) / ((N : ℝ) + 1)) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ hN).mpr (by
      have : ((k.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le k.isLt
      nlinarith [Real.pi_pos])⟩
  linarith [Real.strictAntiOn_cos (hmem k₁) (hmem k₂) (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hk) Real.pi_pos) hN)]
/-- Reflection antisymmetry $\lambda_{N + 1 - k} = -\lambda_k$ of single-particle eigenvalues. -/
theorem hoppingSingleEigval_rev (N : ℕ) (k : Fin N) :
    hoppingSingleEigval N (Fin.rev k) = -hoppingSingleEigval N k := by
  rw [hoppingSingleEigval_apply, hoppingSingleEigval_apply]
  have hk : (Fin.rev k).1 + 1 = N - k.1 := by rw [Fin.val_rev]; omega
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [show (((Fin.rev k).1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1) =
      Real.pi - (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) by
    rw [hk, Nat.cast_sub k.isLt.le]; push_cast; field_simp; ring, Real.cos_pi_sub]; ring
/-- Invariance of the single-particle eigenvalue set under $x \mapsto -x$. -/
theorem neg_mem_range_hoppingSingleEigval_iff (N : ℕ) (x : ℝ) :
    -x ∈ Set.range (hoppingSingleEigval N) ↔ x ∈ Set.range (hoppingSingleEigval N) :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨Fin.rev k, by rw [hoppingSingleEigval_rev, hk, neg_neg]⟩,
    fun ⟨k, hk⟩ ↦ ⟨Fin.rev k, by rw [hoppingSingleEigval_rev, hk]⟩⟩
/-- When $N = 2m + 1$ is odd, the middle single-particle eigenvalue vanishes. -/
theorem hoppingSingleEigval_odd_mid (m : ℕ) :
    hoppingSingleEigval (2 * m + 1) ⟨m, by omega⟩ = 0 := by
  have h := hoppingSingleEigval_rev (2 * m + 1) ⟨m, by omega⟩
  rw [show Fin.rev (⟨m, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ by
    ext; simp [Fin.val_rev]; omega] at h; linarith
/-- Linear independence of the $N$ eigenvectors `hoppingEigvec N a` of `hoppingMatrix N a`. -/
theorem linearIndependent_hoppingEigvec (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0) :
    LinearIndependent ℂ (hoppingEigvec N a) :=
  Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (hoppingMatrix N a))
    (fun k : Fin N ↦ (hoppingSingleEigval N k : ℂ))
    (fun _ _ h ↦ (strictAnti_hoppingSingleEigval N).injective (ofReal_injective h))
    (hoppingEigvec N a) fun k ↦ Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr
      (by simpa [Matrix.toLin'_apply] using mulVec_hoppingMatrix_hoppingEigvec N ha k),
      hoppingEigvec_ne_zero N ha k⟩
/-- Basis of $\mathbb{C}^N$ formed by the eigenvectors `hoppingEigvec N a`. -/
def hoppingEigvecBasis (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0) :
    Module.Basis (Fin N) ℂ (Fin N → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank' (hoppingEigvec N a)
    (linearIndependent_hoppingEigvec N ha) (by simp)
/-- Linear eigenform $f_k = \sum_{j=0}^{N-1} v_{k, j} X_j$ associated with mode $k$. -/
def hoppingEigenform (N : ℕ) (a : Fin (N - 1) → ℂ) (k : Fin N) : MvPolynomial (Fin N) ℂ :=
  ∑ j : Fin N, hoppingEigvec N a k j • X j
/-- Every linear eigenform `hoppingEigenform N a k` is homogeneous of degree $1$. -/
theorem hoppingEigenform_mem_homogeneous_one (N : ℕ) (a : Fin (N - 1) → ℂ) (k : Fin N) :
    hoppingEigenform N a k ∈ homogeneousSubmodule (Fin N) ℂ 1 := by
  rw [mem_homogeneousSubmodule, hoppingEigenform]; refine IsHomogeneous.sum _ _ 1 fun j _ ↦ ?_
  simpa [Algebra.smul_def, algebraMap_eq] using isHomogeneous_C_mul_X (hoppingEigvec N a k j) j
/-- Exact eigenform action $D(f_k) = \lambda_k f_k$ of `finiteHoppingDeriv N a`. -/
theorem finiteHoppingDeriv_hoppingEigenform (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0)
    (k : Fin N) : finiteHoppingDeriv N a (hoppingEigenform N a k) =
      (hoppingSingleEigval N k : ℂ) • hoppingEigenform N a k := by
  simp only [hoppingEigenform, map_sum, Derivation.map_smul, finiteHoppingDeriv_X, smul_sum,
    smul_smul]; rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_smul]; congr 1; have hi := congr_fun (mulVec_hoppingMatrix_hoppingEigvec N ha k) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi; simpa [mul_comm] using hi

/-! ### Multi-particle partition eigenbasis and exact spectrum -/
/-- Multi-particle product mode $|\vec{\alpha}\rangle = \prod_{k=0}^{N-1} f_k^{\alpha_k}$. -/
def modePoly (N : ℕ) (a : Fin (N - 1) → ℂ) (α : Fin N → ℕ) : MvPolynomial (Fin N) ℂ :=
  ∏ k : Fin N, hoppingEigenform N a k ^ α k
/-- If $\sum_k \alpha_k = n$, then `modePoly N a α` lies in the $n$-particle subspace. -/
theorem modePoly_mem_homogeneous (N : ℕ) (a : Fin (N - 1) → ℂ) {α : Fin N → ℕ} {n : ℕ}
    (hα : ∑ k, α k = n) : modePoly N a α ∈ homogeneousSubmodule (Fin N) ℂ n := by
  rw [mem_homogeneousSubmodule, modePoly, ← hα]; exact IsHomogeneous.prod _ _ α fun k _ ↦ by
    simpa using ((mem_homogeneousSubmodule 1 _).mp
      (hoppingEigenform_mem_homogeneous_one N a k)).pow (α k)
private def modeAlgEquiv (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0) :
    Poly N ≃ₐ[ℂ] Poly N :=
  (SymmetricAlgebra.equivMvPolynomial (hoppingEigvecBasis N ha)).symm.trans
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ (Fin N)))
private lemma modeAlgEquiv_monomial (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0)
    (α : Fin N → ℕ) :
    modeAlgEquiv N ha (monomial (Finsupp.equivFunOnFinite.symm α) 1) = modePoly N a α := by
  have hX (k : Fin N) : modeAlgEquiv N ha (X k) = hoppingEigenform N a k := by
    simp [modeAlgEquiv, SymmetricAlgebra.equivMvPolynomial_ι, Module.Basis.constr_apply_fintype,
      hoppingEigvecBasis, hoppingEigenform]
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
  simp [hX, modePoly]
private lemma degree_equivFunOnFinite_symm {N : ℕ} (α : Fin N → ℕ) :
    (Finsupp.equivFunOnFinite.symm α).degree = ∑ k : Fin N, α k := by
  simp only [Finsupp.degree_apply, Finsupp.equivFunOnFinite_symm_apply_support,
    Finsupp.equivFunOnFinite_symm_apply_apply]
  exact sum_subset (subset_univ _) fun _ _ hx ↦ by simpa using hx
/-- Non-vanishing of every multi-particle mode polynomial `modePoly N a α` when `a` is nonzero. -/
theorem modePoly_ne_zero (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0) (α : Fin N → ℕ) :
    modePoly N a α ≠ 0 := fun h0 ↦ by
  rw [← modeAlgEquiv_monomial N ha α] at h0
  have hmon := (modeAlgEquiv N ha).injective (h0.trans (map_zero _).symm)
  have hc := congrArg (fun p : Poly N ↦ p.coeff (Finsupp.equivFunOnFinite.symm α)) hmon; simp at hc
private lemma isHomogeneous_equiv_trans {N n : ℕ} (b₁ b₂ : Module.Basis (Fin N) ℂ (Fin N → ℂ))
    {p : Poly N} (hp : p ∈ HomPoly N n) :
    SymmetricAlgebra.equivMvPolynomial b₂ ((SymmetricAlgebra.equivMvPolynomial b₁).symm p) ∈
      HomPoly N n := by
  rw [mem_homogeneousSubmodule,
    SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℂ (Fin N → ℂ) b₂,
    ← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℂ (Fin N → ℂ) b₁,
    AlgEquiv.apply_symm_apply]; exact (mem_homogeneousSubmodule n p).mp hp
private def modeHomogeneousLinearEquiv (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) : ↥(HomPoly N n) ≃ₗ[ℂ] ↥(HomPoly N n) :=
  { (modeAlgEquiv N ha).toLinearMap.restrict fun _ ↦
      isHomogeneous_equiv_trans (hoppingEigvecBasis N ha) (Pi.basisFun ℂ (Fin N)) with
    invFun := (modeAlgEquiv N ha).symm.toLinearMap.restrict fun _ ↦
      isHomogeneous_equiv_trans (Pi.basisFun ℂ (Fin N)) (hoppingEigvecBasis N ha)
    left_inv x := Subtype.ext ((modeAlgEquiv N ha).symm_apply_apply x.1)
    right_inv x := Subtype.ext ((modeAlgEquiv N ha).apply_symm_apply x.1) }
private lemma coe_modeHomogeneousLinearEquiv {N n : ℕ} {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0)
    (q : ↥(HomPoly N n)) :
    (modeHomogeneousLinearEquiv N ha n q : Poly N) = modeAlgEquiv N ha q.1 := rfl
/-- Partition eigenbasis $\{|\vec{\alpha}\rangle : \sum_k \alpha_k = n\}$ of $n$-particle space. -/
def modePolyBasis (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0) (n : ℕ) :
    Module.Basis {α : Fin N → ℕ // ∑ k, α k = n} ℂ ↥(homogeneousSubmodule (Fin N) ℂ n) :=
  ((TauCeti.homogeneousMonomialBasis (σ := Fin N) (R := ℂ) n).reindex
    (Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun _ ↦ by
      rw [← degree_equivFunOnFinite_symm, Equiv.symm_apply_apply])).map
    (modeHomogeneousLinearEquiv N ha n)
@[simp] theorem coe_modePolyBasis (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0) (n : ℕ)
    (α : {α : Fin N → ℕ // ∑ k, α k = n}) :
    ((modePolyBasis N ha n α : ↥(homogeneousSubmodule (Fin N) ℂ n)) :
      MvPolynomial (Fin N) ℂ) = modePoly N a α.1 := by
  rw [modePolyBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    coe_modeHomogeneousLinearEquiv, Equiv.subtypeEquiv_symm, Equiv.subtypeEquiv_apply,
    TauCeti.coe_homogeneousMonomialBasis, modeAlgEquiv_monomial]
private def singleOneEquiv (N : ℕ) : Fin N ≃ {α : Fin N → ℕ // ∑ k, α k = 1} :=
  Equiv.ofBijective (fun k ↦ ⟨Pi.single k 1, by simp⟩) ⟨fun k₁ _ h ↦ by_contra fun hne ↦ by
    simpa [hne] using congr_fun (congrArg Subtype.val h) k₁, fun ⟨α, hα⟩ ↦ by
      rcases Function.ne_iff.mp (fun h0 ↦ by simp [h0] at hα : α ≠ 0) with ⟨k₀, hk₀⟩
      have hk₀' : α k₀ ≠ 0 := hk₀; have h1 := (add_sum_erase univ α (mem_univ k₀)).trans hα
      refine ⟨k₀, Subtype.ext (funext fun j ↦ ?_)⟩; by_cases hj : j = k₀
      · subst hj; simp; omega
      · have := add_sum_erase (univ.erase k₀) α (mem_erase.mpr ⟨hj, mem_univ j⟩); simp [hj]; omega⟩
/-- Basis of the $1$-particle homogeneous subspace formed by `hoppingEigenform N a`. -/
def hoppingEigenformBasis (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0) :
    Module.Basis (Fin N) ℂ ↥(homogeneousSubmodule (Fin N) ℂ 1) :=
  (modePolyBasis N ha 1).reindex (singleOneEquiv N).symm
@[simp] theorem coe_hoppingEigenformBasis (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0)
    (k : Fin N) : ((hoppingEigenformBasis N ha k : ↥(homogeneousSubmodule (Fin N) ℂ 1)) :
      MvPolynomial (Fin N) ℂ) = hoppingEigenform N a k := by
  have hs : singleOneEquiv N k = ⟨Pi.single k 1, by simp⟩ := Equiv.ofBijective_apply _ _ k
  simp only [hoppingEigenformBasis, Module.Basis.reindex_apply, Equiv.symm_symm, hs,
    coe_modePolyBasis, modePoly]; rw [Fintype.prod_eq_single k fun j hj ↦ by simp [hj]]; simp
/-- Linear independence of the $n$-particle mode polynomials `modePoly N a α`. -/
theorem linearIndependent_modePoly (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0) (n : ℕ) :
    LinearIndependent ℂ (fun α : {α : Fin N → ℕ // ∑ k, α k = n} ↦ modePoly N a α.1) := by
  simpa [Function.comp_def] using (modePolyBasis N ha n).linearIndependent.map'
    (HomPoly N n).subtype (Submodule.ker_subtype _)
/-- The $n$-particle mode polynomials `modePoly N a α` span `homogeneousSubmodule (Fin N) ℂ n`. -/
theorem span_modePoly_eq_homogeneousSubmodule (N : ℕ) {a : Fin (N - 1) → ℂ}
    (ha : ∀ j, a j ≠ 0) (n : ℕ) :
    Submodule.span ℂ {modePoly N a α | (α : Fin N → ℕ) (_ : ∑ k, α k = n)} =
      homogeneousSubmodule (Fin N) ℂ n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun p hp ↦ ?_
  · rintro _ ⟨α, hα, rfl⟩; exact modePoly_mem_homogeneous N a hα
  · have hmem : (⟨p, hp⟩ : ↥(HomPoly N n)) ∈ Submodule.span ℂ (Set.range (modePolyBasis N ha n)) :=
      by rw [(modePolyBasis N ha n).span_eq]; trivial
    have hmap := Submodule.mem_map_of_mem hmem (f := (HomPoly N n).subtype)
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact Submodule.span_mono (by rintro _ ⟨α, rfl⟩; exact ⟨α.1, α.2, by simp⟩) hmap
private lemma deriv_pow_eigen {N : ℕ} (D : Derivation ℂ (Poly N) (Poly N)) {g : Poly N} {μ : ℂ}
    (hg : D g = μ • g) (m : ℕ) : D (g ^ m) = ((m : ℂ) * μ) • (g ^ m) := by
  induction m with | zero => simp | succ m ih =>
    rw [pow_succ, D.leibniz]; simp only [smul_eq_mul]; rw [ih, hg]; push_cast
    simp only [Algebra.smul_def, algebraMap_eq, map_mul, map_add, map_one]; ring
/-- Multi-particle eigenmode action of `finiteHoppingDeriv` on `modePoly N a α`. -/
theorem finiteHoppingDeriv_modePoly (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0)
    (α : Fin N → ℕ) : finiteHoppingDeriv N a (modePoly N a α) =
      ((∑ k : Fin N, (α k : ℝ) * hoppingSingleEigval N k : ℝ) : ℂ) • modePoly N a α := by
  have hprod (s : Finset (Fin N)) :
      finiteHoppingDeriv N a (∏ k ∈ s, hoppingEigenform N a k ^ α k) =
        (∑ k ∈ s, (α k : ℂ) * (hoppingSingleEigval N k : ℂ)) •
          ∏ k ∈ s, hoppingEigenform N a k ^ α k := by
    induction s using Finset.induction_on with | empty => simp | @insert k s hks ih =>
      rw [prod_insert hks, finiteHoppingDeriv_leibniz, deriv_pow_eigen (finiteHoppingDeriv N a)
        (finiteHoppingDeriv_hoppingEigenform N ha k) (α k), ih, sum_insert hks]
      simp only [Algebra.smul_def, algebraMap_eq, map_add, map_mul]; ring
  rw [modePoly, hprod univ]; congr 1; push_cast; rfl
/-- Total number operator action on `modePoly N a α`. -/
theorem finiteNumberDeriv_modePoly (N : ℕ) (a : Fin (N - 1) → ℂ) (α : Fin N → ℕ) :
    finiteNumberDeriv N (modePoly N a α) = ((∑ k : Fin N, α k : ℕ) : ℂ) • modePoly N a α :=
  finiteNumberDeriv_apply_of_mem_homogeneous N (∑ k, α k) (modePoly_mem_homogeneous N a rfl)
private lemma eigenvalues_of_modePoly_action {N : ℕ} {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) (T : Module.End ℂ ↥(HomPoly N n)) (μ : (Fin N → ℕ) → ℂ)
    (hT : ∀ α : {α : Fin N → ℕ // ∑ k, α k = n},
      (T (modePolyBasis N ha n α) : Poly N) = μ α.1 • modePoly N a α.1) :
    {μ₀ : ℂ | T.HasEigenvalue μ₀} = {μ α | (α : Fin N → ℕ) (_ : ∑ k, α k = n)} := by
  let B := modePolyBasis N ha n
  have hTB (α : {α : Fin N → ℕ // ∑ k, α k = n}) : T (B α) = μ α.1 • B α :=
    Subtype.ext (by simpa [B] using hT α)
  ext μ₀; refine ⟨fun hμ₀ ↦ ?_, ?_⟩
  · rcases hμ₀.exists_hasEigenvector with ⟨v, hv⟩
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
    rcases DFunLike.ne_iff.mp (fun h ↦ hv.2 (B.repr.injective (h.trans (map_zero _).symm)) :
      B.repr v ≠ 0) with ⟨i, hi⟩
    have h1 := LinearMap.congr_fun (B.ext fun α ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, hTB, map_smul,
        Module.Basis.coord_apply, B.repr_self, smul_eq_mul, Finsupp.single_apply]
      by_cases h : α = i <;> simp [h] : B.coord i ∘ₗ T = μ i.1 • B.coord i) v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Module.Basis.coord_apply, hv.1, map_smul,
      smul_eq_mul] at h1
    exact ⟨i.1, i.2, sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h1 :
      B.repr v i * (μ i.1 - μ₀) = 0)).resolve_left hi)⟩
  · rintro ⟨α, hα, rfl⟩; exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hTB ⟨α, hα⟩),
        B.ne_zero ⟨α, hα⟩⟩)
/-- Restriction of `finiteHoppingDeriv N a` to the $n$-particle homogeneous subspace. -/
def finiteHoppingRestrict (N : ℕ) (a : Fin (N - 1) → ℂ) (n : ℕ) :
    Module.End ℂ ↥(homogeneousSubmodule (Fin N) ℂ n) :=
  (finiteHoppingDeriv N a).toLinearMap.restrict (fun _ ↦ finiteHoppingDeriv_mem_homogeneous N a n)
/-- Exact multi-particle partition spectrum of `finiteHoppingDeriv N a` at degree $n$. -/
theorem eigenvalues_finiteHoppingRestrict (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) : {μ : ℂ | (finiteHoppingRestrict N a n).HasEigenvalue μ} =
      {((2 * ∑ k : Fin N,
          (α k : ℝ) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) : ℝ) : ℂ) |
        (α : Fin N → ℕ) (_ : ∑ k, α k = n)} := by
  refine eigenvalues_of_modePoly_action ha n (finiteHoppingRestrict N a n) _ fun α ↦ ?_
  simp only [finiteHoppingRestrict, LinearMap.restrict_apply, Derivation.coeFn_coe,
    coe_modePolyBasis, finiteHoppingDeriv_modePoly N ha α.1, hoppingSingleEigval_apply, mul_sum]
  congr 2; exact sum_congr rfl fun _ _ ↦ by ring

/-! ### Linear and quadratic Bose–Hubbard Hamiltonians and sign analysis -/
/-- Finite-site linear Bose–Hubbard Hamiltonian $\gamma \hat{N} - \tau D$. -/
def finiteLinearHamiltonian (N : ℕ) (a : Fin (N - 1) → ℂ) (γ τ : ℝ) :
    Module.End ℂ (MvPolynomial (Fin N) ℂ) :=
  (γ : ℂ) • (finiteNumberDeriv N).toLinearMap - (τ : ℂ) • (finiteHoppingDeriv N a).toLinearMap
/-- Finite-site quadratic Bose–Hubbard Hamiltonian $\delta H^2 + H$. -/
def finiteQuadraticHamiltonian (N : ℕ) (a : Fin (N - 1) → ℂ) (δ γ τ : ℝ) :
    Module.End ℂ (MvPolynomial (Fin N) ℂ) :=
  (δ : ℂ) • (finiteLinearHamiltonian N a γ τ ∘ₗ finiteLinearHamiltonian N a γ τ) +
    finiteLinearHamiltonian N a γ τ
/-- Eigenvalue $\gamma |\vec{\alpha}| - 2\tau \sum_k \alpha_k \cos((k+1)\pi/(N+1))$. -/
def finiteLinearEigval (N : ℕ) (γ τ : ℝ) (α : Fin N → ℕ) : ℝ :=
  γ * ((∑ k, α k : ℕ) : ℝ) -
    2 * τ * ∑ k : Fin N, (α k : ℝ) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1))
/-- Eigenvalue $\delta \lambda_{\vec{\alpha}}^2 + \lambda_{\vec{\alpha}}$ on `modePoly N a α`. -/
def finiteQuadraticEigval (N : ℕ) (δ γ τ : ℝ) (α : Fin N → ℕ) : ℝ :=
  δ * (finiteLinearEigval N γ τ α) ^ 2 + finiteLinearEigval N γ τ α
private lemma finiteLinearEigval_eq_sum_hoppingSingleEigval (N : ℕ) (γ τ : ℝ) (α : Fin N → ℕ) :
    finiteLinearEigval N γ τ α =
      γ * ((∑ k, α k : ℕ) : ℝ) - τ * ∑ k : Fin N, (α k : ℝ) * hoppingSingleEigval N k := by
  rw [finiteLinearEigval]; congr 1; rw [mul_sum, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [hoppingSingleEigval_apply]; ring
/-- Exact eigenmode action of `finiteLinearHamiltonian N a γ τ` on `modePoly N a α`. -/
theorem finiteLinearHamiltonian_modePoly (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0)
    (γ τ : ℝ) (α : Fin N → ℕ) : finiteLinearHamiltonian N a γ τ (modePoly N a α) =
      (finiteLinearEigval N γ τ α : ℂ) • modePoly N a α := by
  simp only [finiteLinearHamiltonian, LinearMap.sub_apply, LinearMap.smul_apply,
    Derivation.coeFn_coe, finiteNumberDeriv_modePoly, finiteHoppingDeriv_modePoly N ha, smul_smul,
    ← sub_smul, finiteLinearEigval_eq_sum_hoppingSingleEigval]; congr 1; push_cast; rfl
/-- Exact eigenmode action of `finiteQuadraticHamiltonian N a δ γ τ` on `modePoly N a α`. -/
theorem finiteQuadraticHamiltonian_modePoly (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0)
    (δ γ τ : ℝ) (α : Fin N → ℕ) : finiteQuadraticHamiltonian N a δ γ τ (modePoly N a α) =
      (finiteQuadraticEigval N δ γ τ α : ℂ) • modePoly N a α := by
  simp only [finiteQuadraticHamiltonian, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, finiteLinearHamiltonian_modePoly N ha γ τ α, map_smul, smul_smul,
    ← add_smul, finiteQuadraticEigval]; congr 1; push_cast; ring
private lemma finiteLinearHamiltonian_mem_homogeneous (N : ℕ) (a : Fin (N - 1) → ℂ) (γ τ : ℝ)
    (n : ℕ) {f : Poly N} (hf : f ∈ HomPoly N n) : finiteLinearHamiltonian N a γ τ f ∈ HomPoly N n :=
  Submodule.sub_mem _ (Submodule.smul_mem _ _ (by
    simpa [finiteNumberDeriv_apply_of_mem_homogeneous N n hf] using
      Submodule.smul_mem _ (n : ℂ) hf))
    (Submodule.smul_mem _ _ (finiteHoppingDeriv_mem_homogeneous N a n hf))
/-- Restriction of `finiteLinearHamiltonian N a γ τ` to the $n$-particle homogeneous subspace. -/
def finiteLinearRestrict (N : ℕ) (a : Fin (N - 1) → ℂ) (γ τ : ℝ) (n : ℕ) :
    Module.End ℂ ↥(homogeneousSubmodule (Fin N) ℂ n) :=
  (finiteLinearHamiltonian N a γ τ).restrict
    (fun _ ↦ finiteLinearHamiltonian_mem_homogeneous N a γ τ n)
/-- Restriction of `finiteQuadraticHamiltonian N a δ γ τ` to the $n$-particle subspace. -/
def finiteQuadraticRestrict (N : ℕ) (a : Fin (N - 1) → ℂ) (δ γ τ : ℝ) (n : ℕ) :
    Module.End ℂ ↥(homogeneousSubmodule (Fin N) ℂ n) :=
  (finiteQuadraticHamiltonian N a δ γ τ).restrict fun _ hf ↦
    Submodule.add_mem _ (Submodule.smul_mem _ _ (finiteLinearHamiltonian_mem_homogeneous N a γ τ n
      (finiteLinearHamiltonian_mem_homogeneous N a γ τ n hf)))
      (finiteLinearHamiltonian_mem_homogeneous N a γ τ n hf)
/-- Exact $n$-particle eigenvalue set of `finiteLinearRestrict`. -/
theorem eigenvalues_finiteLinearRestrict (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0)
    (γ τ : ℝ) (n : ℕ) : {μ : ℂ | (finiteLinearRestrict N a γ τ n).HasEigenvalue μ} =
      {(finiteLinearEigval N γ τ α : ℂ) | (α : Fin N → ℕ) (_ : ∑ k, α k = n)} :=
  eigenvalues_of_modePoly_action ha n (finiteLinearRestrict N a γ τ n) _ fun α ↦ by
    change finiteLinearHamiltonian N a γ τ (modePolyBasis N ha n α) = _
    rw [coe_modePolyBasis]
    exact finiteLinearHamiltonian_modePoly N ha γ τ α.1
/-- Exact $n$-particle eigenvalue set of `finiteQuadraticRestrict`. -/
theorem eigenvalues_finiteQuadraticRestrict (N : ℕ) {a : Fin (N - 1) → ℂ} (ha : ∀ j, a j ≠ 0)
    (δ γ τ : ℝ) (n : ℕ) : {μ : ℂ | (finiteQuadraticRestrict N a δ γ τ n).HasEigenvalue μ} =
      {(finiteQuadraticEigval N δ γ τ α : ℂ) | (α : Fin N → ℕ) (_ : ∑ k, α k = n)} :=
  eigenvalues_of_modePoly_action ha n (finiteQuadraticRestrict N a δ γ τ n) _ fun α ↦ by
    change finiteQuadraticHamiltonian N a δ γ τ (modePolyBasis N ha n α) = _
    rw [coe_modePolyBasis]
    exact finiteQuadraticHamiltonian_modePoly N ha δ γ τ α.1
/-- Reflection invariance of the $n$-particle linear spectrum under sign reversal. -/
theorem setOf_finiteLinearEigval_eq_add_cos (N n : ℕ) (γ τ : ℝ) :
    {finiteLinearEigval N γ τ α | (α : Fin N → ℕ) (_ : ∑ k, α k = n)} =
      {γ * (n : ℝ) + 2 * τ * ∑ k : Fin N,
          (α k : ℝ) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) |
        (α : Fin N → ℕ) (_ : ∑ k, α k = n)} := by
  have hs (α : Fin N → ℕ) : (∑ k : Fin N, α (Fin.rev k)) = ∑ k : Fin N, α k :=
    Equiv.sum_comp Fin.revPerm α
  have hrev (α : Fin N → ℕ) : finiteLinearEigval N γ τ (α ∘ Fin.rev) =
      γ * ((∑ k, α k : ℕ) : ℝ) + 2 * τ * ∑ k : Fin N,
        (α k : ℝ) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) := by
    have h1 := Equiv.sum_comp Fin.revPerm fun k : Fin N ↦ (α k : ℝ) * hoppingSingleEigval N k.rev
    simp only [Fin.revPerm_apply, Fin.rev_rev] at h1
    rw [finiteLinearEigval_eq_sum_hoppingSingleEigval]; dsimp only [Function.comp_apply]
    rw [hs α, h1]; simp_rw [hoppingSingleEigval_rev, hoppingSingleEigval_apply]
    rw [mul_sum, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]; congr 1
    exact sum_congr rfl fun _ _ ↦ by ring
  ext x; refine ⟨fun ⟨α, hα, h⟩ ↦ ⟨α ∘ Fin.rev, (hs α).trans hα, ?_⟩,
    fun ⟨α, hα, h⟩ ↦ ⟨α ∘ Fin.rev, (hs α).trans hα, by rw [hrev, hα, h]⟩⟩
  have hr := hrev (α ∘ Fin.rev); rw [show (α ∘ Fin.rev) ∘ Fin.rev = α by ext; simp] at hr
  dsimp only [Function.comp_apply] at hr ⊢; rw [(hs α).trans hα] at hr; exact hr.symm.trans h
/-- Dimer sign check ($N = 2, n = \gamma = \tau = 1$): `modePoly 2 a ![1, 0]` has eigenvalue $0$. -/
theorem finiteLinearHamiltonian_dimer_sign_counterexample :
    let a := primeRatioWeight 2 1
    finiteLinearHamiltonian 2 a 1 1 (modePoly 2 a ![1, 0]) = 0 ∧
      finiteLinearHamiltonian 2 a 1 1 (modePoly 2 a ![1, 0]) ≠ (2 : ℂ) • modePoly 2 a ![1, 0] := by
  intro a; have ha := primeRatioWeight_ne_zero 2 1
  have hact : finiteLinearHamiltonian 2 a 1 1 (modePoly 2 a ![1, 0]) = 0 := by
    rw [finiteLinearHamiltonian_modePoly 2 ha 1 1 ![1, 0], finiteLinearEigval, Fin.sum_univ_two,
      Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, Fin.val_zero]
    rw [show (((0 + 1 : ℕ) : ℝ) * Real.pi / ((2 : ℕ) + 1 : ℝ)) = Real.pi / 3 by ring,
      Real.cos_pi_div_three]; norm_num
  exact ⟨hact, hact ▸ Ne.symm (smul_ne_zero (by norm_num) (modePoly_ne_zero 2 ha ![1, 0]))⟩

/-! ### Physical ground-state localization transitions -/
/-- Maximally delocalized $n$-particle occupation vector placing all $n$ bosons in mode $k = 0$. -/
def delocalizedMode (N : ℕ) (n : ℕ) : Fin N → ℕ := fun k ↦ if k.1 = 0 then n else 0
@[simp] theorem delocalizedMode_apply (N : ℕ) (n : ℕ) (k : Fin N) :
    delocalizedMode N n k = if k.1 = 0 then n else 0 := by rfl
/-- Total particle count $\sum_{k=0}^{N-1} (\mathrm{delocalizedMode}\, N\, n)_k = n$. -/
theorem sum_delocalizedMode (N : ℕ) [NeZero N] (n : ℕ) :
    (∑ k : Fin N, delocalizedMode N n k) = n := by
  rw [Fintype.sum_eq_single (⟨0, NeZero.pos N⟩ : Fin N) fun k hk ↦ by
    simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]]; simp
/-- The mode polynomial of `delocalizedMode N n` is the pure power $f_0^n$. -/
theorem modePoly_delocalizedMode (N : ℕ) [NeZero N] (a : Fin (N - 1) → ℂ) (n : ℕ) :
    modePoly N a (delocalizedMode N n) = hoppingEigenform N a ⟨0, NeZero.pos N⟩ ^ n := by
  rw [modePoly, Fintype.prod_eq_single (⟨0, NeZero.pos N⟩ : Fin N) fun k hk ↦ by
    simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]]; simp
/-- Non-interacting ground state: for $\tau > 0$, `delocalizedMode N n` minimizes linear energy. -/
theorem finiteLinearEigval_delocalizedMode_lt {N n : ℕ} [NeZero N] (γ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {α : Fin N → ℕ} (hsum : ∑ k, α k = n) (hne : α ≠ delocalizedMode N n) :
    finiteLinearEigval N γ τ (delocalizedMode N n) < finiteLinearEigval N γ τ α := by
  let k₀ : Fin N := ⟨0, NeZero.pos N⟩
  have hex : ∃ k : Fin N, k ≠ k₀ ∧ 0 < α k := by
    by_contra! hall; refine hne (funext fun k ↦ ?_)
    have hk0 := (Fintype.sum_eq_single k₀ fun j hj ↦
      Nat.eq_zero_of_le_zero (hall j hj)).symm.trans hsum
    by_cases hk : k = k₀
    · subst hk; simp only [delocalizedMode_apply, k₀, ↓reduceIte, hk0]
    · simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h), Nat.eq_zero_of_le_zero (hall k hk)]
  rcases hex with ⟨k₁, hk₁_ne, hk₁_pos⟩
  have hpos (k : Fin N) (hk : k ≠ k₀) : k₀ < k := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
  have hlt : (∑ k : Fin N, (α k : ℝ) * hoppingSingleEigval N k) <
      (n : ℝ) * hoppingSingleEigval N k₀ := by
    rw [show (n : ℝ) * hoppingSingleEigval N k₀ = ∑ k, (α k : ℝ) * hoppingSingleEigval N k₀ by
      rw [← sum_mul, ← Nat.cast_sum, hsum]]
    refine sum_lt_sum (fun k _ ↦ ?_) ⟨k₁, mem_univ k₁, mul_lt_mul_of_pos_left
      (strictAnti_hoppingSingleEigval N (hpos k₁ hk₁_ne)) (Nat.cast_pos.mpr hk₁_pos)⟩
    by_cases hk : k = k₀
    · exact hk ▸ le_rfl
    · exact mul_le_mul_of_nonneg_left (strictAnti_hoppingSingleEigval N (hpos k hk)).le
        (Nat.cast_nonneg _)
  rw [finiteLinearEigval_eq_sum_hoppingSingleEigval, finiteLinearEigval_eq_sum_hoppingSingleEigval,
    sum_delocalizedMode, hsum, Fintype.sum_eq_single k₀ fun k hk ↦ by
      simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]]
  simp only [delocalizedMode_apply, k₀, ↓reduceIte]; nlinarith
/-- Non-interacting ($\delta = 0$) optimality of `delocalizedMode N n` at every $\tau > 0$. -/
theorem finiteQuadraticEigval_zero_delocalizedMode_lt {N n : ℕ} [NeZero N] (γ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) {α : Fin N → ℕ} (hsum : ∑ k, α k = n) (hne : α ≠ delocalizedMode N n) :
    finiteQuadraticEigval N 0 γ τ (delocalizedMode N n) < finiteQuadraticEigval N 0 γ τ α := by
  simpa [finiteQuadraticEigval] using finiteLinearEigval_delocalizedMode_lt γ hτ hsum hne
/-- Non-vacuity of the non-interacting ground-state gap when $N \ge 2$ and $n \ge 1$. -/
theorem exists_excited_mode_gt_delocalizedMode {N n : ℕ} [NeZero N] (hN : 2 ≤ N) (hn : 1 ≤ n)
    (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) : ∃ α : Fin N → ℕ, (∑ k, α k = n) ∧ α ≠ delocalizedMode N n ∧
      finiteQuadraticEigval N 0 γ τ (delocalizedMode N n) < finiteQuadraticEigval N 0 γ τ α := by
  have hne : (Pi.single ⟨1, hN⟩ n : Fin N → ℕ) ≠ delocalizedMode N n := fun h ↦ by
    have hk := congr_fun h ⟨1, hN⟩; simp at hk; omega
  exact ⟨Pi.single ⟨1, hN⟩ n, by simp, hne,
    finiteQuadraticEigval_zero_delocalizedMode_lt γ hτ (by simp) hne⟩
/-- Exact single-particle eigenvalues on $N = 5$ sites: $(\sqrt{3}, 1, 0, -1, -\sqrt{3})$. -/
theorem hoppingSingleEigval_five :
    hoppingSingleEigval 5 0 = Real.sqrt 3 ∧ hoppingSingleEigval 5 1 = 1 ∧
      hoppingSingleEigval 5 2 = 0 ∧ hoppingSingleEigval 5 3 = -1 ∧
      hoppingSingleEigval 5 4 = -Real.sqrt 3 := by
  have h0 : hoppingSingleEigval 5 0 = Real.sqrt 3 := by
    rw [hoppingSingleEigval_apply, Fin.val_zero, show (((0 + 1 : ℕ) : ℝ) * Real.pi /
      ((5 : ℕ) + 1 : ℝ)) = Real.pi / 6 by ring, Real.cos_pi_div_six]; ring
  have h1 : hoppingSingleEigval 5 1 = 1 := by
    rw [hoppingSingleEigval_apply, Fin.val_one, show (((1 + 1 : ℕ) : ℝ) * Real.pi /
      ((5 : ℕ) + 1 : ℝ)) = Real.pi / 3 by push_cast; ring, Real.cos_pi_div_three]; ring
  exact ⟨h0, h1, hoppingSingleEigval_odd_mid 2,
    by rw [show (3 : Fin 5) = Fin.rev 1 by decide, hoppingSingleEigval_rev, h1],
    by rw [show (4 : Fin 5) = Fin.rev 0 by decide, hoppingSingleEigval_rev, h0]⟩
private def modeScore5 (α : Fin 5 → ℕ) : ℝ :=
  Real.sqrt 3 * ((α 0 : ℝ) - (α 4 : ℝ)) + ((α 1 : ℝ) - (α 3 : ℝ))
private lemma lin_five_three_eq (τ : ℝ) {α : Fin 5 → ℕ} (hα : ∑ k, α k = 3) :
    finiteLinearEigval 5 1 τ α = 3 - τ * modeScore5 α := by
  rcases hoppingSingleEigval_five with ⟨h0, h1, h2, h3, h4⟩
  rw [finiteLinearEigval_eq_sum_hoppingSingleEigval, hα, Fin.sum_univ_five, h0, h1, h2, h3, h4,
    modeScore5]; ring
private lemma quad_five_three_sub (τ : ℝ) {α β : Fin 5 → ℕ} (hα : ∑ k, α k = 3)
    (hβ : ∑ k, β k = 3) : finiteQuadraticEigval 5 1 1 τ α - finiteQuadraticEigval 5 1 1 τ β =
      τ * (modeScore5 β - modeScore5 α) * (7 - τ * (modeScore5 β + modeScore5 α)) := by
  rw [finiteQuadraticEigval, finiteQuadraticEigval, lin_five_three_eq τ hα,
    lin_five_three_eq τ hβ]; ring
private lemma modeScore5_special : modeScore5 (delocalizedMode 5 3) = 3 * Real.sqrt 3 ∧
    modeScore5 ![2, 1, 0, 0, 0] = 2 * Real.sqrt 3 + 1 := by
  have hv : (![2, 1, 0, 0, 0] : Fin 5 → ℕ) 0 = 2 ∧ (![2, 1, 0, 0, 0] : Fin 5 → ℕ) 1 = 1 ∧
      (![2, 1, 0, 0, 0] : Fin 5 → ℕ) 3 = 0 ∧ (![2, 1, 0, 0, 0] : Fin 5 → ℕ) 4 = 0 := by decide
  rcases hv with ⟨v0, v1, v3, v4⟩; refine ⟨?_, by rw [modeScore5, v0, v1, v3, v4]; push_cast; ring⟩
  simp only [modeScore5, delocalizedMode_apply, Fin.val_zero, Fin.isValue, ↓reduceIte,
    show (4 : Fin 5).1 ≠ 0 by decide, show (1 : Fin 5).1 ≠ 0 by decide,
    show (3 : Fin 5).1 ≠ 0 by decide, Nat.cast_ofNat, Nat.cast_zero]; ring
private lemma sqrt_three_bounds : (1 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 :=
  ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
private lemma modeScore5_le_of_ne {α : Fin 5 → ℕ} (hsum : ∑ k, α k = 3)
    (hdel : α ≠ delocalizedMode 5 3) (hexc : α ≠ ![2, 1, 0, 0, 0]) :
    modeScore5 α ≤ Real.sqrt 3 + 2 := by
  rcases sqrt_three_bounds with ⟨h1, h2⟩
  have hs : α 0 + α 1 + α 2 + α 3 + α 4 = 3 := by simpa [Fin.sum_univ_five, add_assoc] using hsum
  have h0 : α 0 ≤ 2 := by by_contra! h; exact hdel (funext fun k ↦ by
    fin_cases k <;> simp [delocalizedMode_apply] <;> omega)
  have hnn : (0 : ℝ) ≤ α 2 ∧ (0 : ℝ) ≤ α 3 ∧ (0 : ℝ) ≤ α 4 :=
    ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _⟩
  by_cases hα0 : α 0 = 2
  · have hα1 : α 1 = 0 := by by_contra h; exact hexc (funext fun k ↦ by
      fin_cases k <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega)
    rw [modeScore5, hα0, hα1]; push_cast; nlinarith
  · have : (α 0 : ℝ) ≤ 1 := by exact_mod_cast (by omega : α 0 ≤ 1)
    have : (α 0 : ℝ) + (α 1 : ℝ) + (α 2 : ℝ) + (α 3 : ℝ) + (α 4 : ℝ) = 3 := by exact_mod_cast hs
    have : (Real.sqrt 3 + 2) - modeScore5 α = (Real.sqrt 3 - 1) * (1 - (α 0 : ℝ)) + (α 2 : ℝ) +
        2 * (α 3 : ℝ) + (Real.sqrt 3 + 1) * (α 4 : ℝ) := by rw [modeScore5]; linarith
    nlinarith
/-- Non-monotonicity of the interacting energy of `delocalizedMode 5 3` on $[0, 1]$. -/
theorem not_monotoneOn_and_not_antitoneOn_delocalizedMode_five_three :
    ¬ MonotoneOn (fun τ : ℝ ↦ finiteQuadraticEigval 5 1 1 τ (delocalizedMode 5 3)) (Set.Icc 0 1) ∧
      ¬ AntitoneOn (fun τ : ℝ ↦ finiteQuadraticEigval 5 1 1 τ (delocalizedMode 5 3))
        (Set.Icc 0 1) := by
  have hev (τ : ℝ) : finiteQuadraticEigval 5 1 1 τ (delocalizedMode 5 3) =
      (3 - τ * (3 * Real.sqrt 3)) ^ 2 + (3 - τ * (3 * Real.sqrt 3)) := by
    rw [finiteQuadraticEigval, one_mul, lin_five_three_eq τ (sum_delocalizedMode 5 3),
      modeScore5_special.1]
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); rcases sqrt_three_bounds with ⟨h1, h2⟩
  refine ⟨fun hm ↦ ?_, fun ha ↦ ?_⟩
  · have h := hm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 2/3)
    dsimp at h; rw [hev, hev] at h; nlinarith
  · have h := ha ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (2/3 : ℝ) ≤ 1)
    dsimp at h; rw [hev, hev] at h; nlinarith
/-- Above $\tau > 7 / (5\sqrt{3} + 1)$, `![2, 1, 0, 0, 0]` beats `delocalizedMode 5 3`. -/
theorem finiteQuadraticEigval_five_excited_lt_delocalizedMode {τ : ℝ}
    (hτ : 7 / (5 * Real.sqrt 3 + 1) < τ) : finiteQuadraticEigval 5 1 1 τ ![2, 1, 0, 0, 0] <
      finiteQuadraticEigval 5 1 1 τ (delocalizedMode 5 3) := by
  have hsqrt := sqrt_three_bounds.1; have hd : 0 < 5 * Real.sqrt 3 + 1 := by linarith
  have hsub := quad_five_three_sub τ
    (by decide : ∑ k : Fin 5, (![2, 1, 0, 0, 0] : Fin 5 → ℕ) k = 3) (sum_delocalizedMode 5 3)
  rw [modeScore5_special.1, modeScore5_special.2] at hsub
  have hτ0 : 0 < τ := lt_trans (div_pos (by norm_num) hd) hτ; rw [div_lt_iff₀ hd] at hτ
  linarith [mul_neg_of_pos_of_neg (mul_pos hτ0 (by linarith :
    0 < 3 * Real.sqrt 3 - (2 * Real.sqrt 3 + 1)))
    (by linarith : 7 - τ * (3 * Real.sqrt 3 + (2 * Real.sqrt 3 + 1)) < 0)]
/-- Exact interacting phase-transition threshold $\tau > 7 / (5\sqrt{3} + 1)$ at $N = 5, n = 3$. -/
theorem exists_lt_delocalizedMode_five_three_iff {τ : ℝ} (hτ : 0 < τ) :
    (∃ α : Fin 5 → ℕ, (∑ k, α k = 3) ∧
      finiteQuadraticEigval 5 1 1 τ α < finiteQuadraticEigval 5 1 1 τ (delocalizedMode 5 3)) ↔
      7 / (5 * Real.sqrt 3 + 1) < τ := by
  refine ⟨fun ⟨α, hsum, hlt⟩ ↦ ?_, fun h ↦ ⟨![2, 1, 0, 0, 0], by decide,
    finiteQuadraticEigval_five_excited_lt_delocalizedMode h⟩⟩
  have h1 := sqrt_three_bounds.1; have hd : 0 < 5 * Real.sqrt 3 + 1 := by linarith
  have hS : modeScore5 α ≤ 2 * Real.sqrt 3 + 1 := by
    by_cases hexc : α = ![2, 1, 0, 0, 0]
    · rw [hexc, modeScore5_special.2]
    · linarith [modeScore5_le_of_ne hsum (fun h ↦ lt_irrefl _ (h ▸ hlt)) hexc]
  have hsub := quad_five_three_sub τ hsum (sum_delocalizedMode 5 3)
  rw [modeScore5_special.1] at hsub
  have hneg : 7 - τ * (3 * Real.sqrt 3 + modeScore5 α) < 0 := by
    by_contra! hnn
    linarith [mul_nonneg (mul_pos hτ (by linarith : 0 < 3 * Real.sqrt 3 - modeScore5 α)).le hnn]
  rw [div_lt_iff₀ hd]; nlinarith
/-- Explicit enclosure $0.72 < 7 / (5\sqrt{3} + 1) < 0.73$ of the critical hopping rate. -/
theorem seven_div_five_sqrt_three_add_one_mem_Ioo :
    7 / (5 * Real.sqrt 3 + 1) ∈ Set.Ioo (0.72 : ℝ) 0.73 := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); have h1 := sqrt_three_bounds.1
  have hd : 0 < 5 * Real.sqrt 3 + 1 := by linarith
  exact ⟨(lt_div_iff₀ hd).mpr (by nlinarith), (div_lt_iff₀ hd).mpr (by nlinarith)⟩
/-- Open sub-interval $(a, b) \subseteq (0.4, 1)$ where `![2, 1, 0, 0, 0]` is ground state. -/
theorem exists_Ioo_subset_interacting_transition :
    ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ Set.Ioo (0.4 : ℝ) 1 ∧ ∀ τ ∈ Set.Ioo a b,
      finiteQuadraticEigval 5 1 1 τ ![2, 1, 0, 0, 0] <
        finiteQuadraticEigval 5 1 1 τ (delocalizedMode 5 3) ∧
      ∀ α : Fin 5 → ℕ, ∑ k, α k = 3 → α ≠ ![2, 1, 0, 0, 0] →
        finiteQuadraticEigval 5 1 1 τ ![2, 1, 0, 0, 0] < finiteQuadraticEigval 5 1 1 τ α := by
  have h1 := sqrt_three_bounds.1; have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let a := 7 / (5 * Real.sqrt 3 + 1); let b := 7 / (3 * Real.sqrt 3 + 3)
  have hd1 : 0 < 5 * Real.sqrt 3 + 1 := by linarith
  have hd2 : 0 < 3 * Real.sqrt 3 + 3 := by linarith
  refine ⟨a, b, (div_lt_div_iff₀ hd1 hd2).mpr (by nlinarith), fun τ hτ ↦
    ⟨by linarith [seven_div_five_sqrt_three_add_one_mem_Ioo.1, hτ.1],
      lt_trans hτ.2 ((div_lt_iff₀ hd2).mpr (by nlinarith))⟩, fun τ hτ ↦ ?_⟩
  have hdeloc := finiteQuadraticEigval_five_excited_lt_delocalizedMode hτ.1
  refine ⟨hdeloc, fun α hsum hexc ↦ ?_⟩; by_cases hdel : α = delocalizedMode 5 3
  · exact hdel ▸ hdeloc
  · have hτ_pos : 0 < τ := by linarith [seven_div_five_sqrt_three_add_one_mem_Ioo.1, hτ.1]
    have hS := modeScore5_le_of_ne hsum hdel hexc; have hτ_ub := (lt_div_iff₀ hd2).mp hτ.2
    have hsub := quad_five_three_sub τ hsum
      (by decide : ∑ k : Fin 5, (![2, 1, 0, 0, 0] : Fin 5 → ℕ) k = 3)
    rw [modeScore5_special.2] at hsub
    linarith [mul_pos (mul_pos hτ_pos (by linarith : 0 < 2 * Real.sqrt 3 + 1 - modeScore5 α))
      (by nlinarith : 0 < 7 - τ * (2 * Real.sqrt 3 + 1 + modeScore5 α))]

end Papers.arxiv_2412_05991
end
