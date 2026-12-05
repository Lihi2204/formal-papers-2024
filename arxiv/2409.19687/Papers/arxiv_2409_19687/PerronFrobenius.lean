module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Omirov and U. A. Rozikov,
   "A many-loci system with evolution characterized by uncountable linear operators",
   arXiv:2409.19687 (v1), https://arxiv.org/abs/2409.19687v1. Copyright (c) 2024 B. A. Omirov
   and U. A. Rozikov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.Analysis.Convex.StdSimplex

import PaperLib.LinearAlgebra.Matrix.Substochastic

/-!
# Perron–Frobenius Theorems, Perron Projections, and Stochastic Specializations

This module formalizes the Perron–Frobenius spectral theory, stochastic matrix specializations,
rank-one Perron projection power limits, and peripheral-spectrum counterexamples from Section 2 of
B. A. Omirov and U. A. Rozikov, *A many-loci system with evolution characterized by uncountable
linear operators* (`arXiv:2409.19687v1`).

## Main declarations

* Irreducible and primitive Perron–Frobenius theorems:
  `exists_pos_eigenvector_perronRoot`,
  `exists_pos_and_neg_of_mulVec_eq_smul_ne_perronRoot`,
  `mem_spectrum_perronRoot_of_isIrreducible`,
  `norm_le_perronRoot_of_mem_spectrum`,
  `rootMultiplicity_perronRoot_eq_one`,
  `perronFrobenius_irreducible`,
  `norm_lt_perronRoot_of_mem_spectrum`,
  `perronFrobenius_primitive`.
* Row- and column-stochastic specializations on `Convexity.StdSimplex`:
  `perronRoot_eq_one_of_isIrreducible_rowStochastic`,
  `pos_of_mem_stdSimplex_vecMul_eq_self`,
  `existsUnique_stationary_stdSimplex_of_isIrreducible_rowStochastic`,
  `perronRoot_eq_one_of_isIrreducible_colStochastic`,
  `pos_of_mem_stdSimplex_mulVec_eq_self`,
  `existsUnique_stationary_stdSimplex_of_isIrreducible_colStochastic`.
* Primitivity criteria, normalized left eigenvectors, and Perron projection power limits:
  `isPrimitive_of_isIrreducible_pos_diag`,
  `isPrimitive_of_forall_pos`,
  `pos_of_left_eigenvector_dotProduct_eq_one`,
  `existsUnique_pos_left_eigenvector_dotProduct_eq_one`,
  `tendsto_pow_div_perronRoot_eq_vecMulVec`,
  `tendsto_pow_apply_div_perronRoot_pow`,
  `tendsto_pow_mulVec_of_isPrimitive_perronRoot_one`.
* Peripheral-spectrum and power-convergence sharpness counterexamples:
  `exists_irreducible_stochastic_eigenvalue_norm_eq_perronRoot`,
  `exists_irreducible_stochastic_nonreal_eigenvalue_no_real_eigenvector`.

## Source correspondence

* Section 2, Theorem `\label{PF}` (lines 537–547):
  `perronFrobenius_irreducible` (irreducible case with weak peripheral modulus bound and
  sign-changing real eigenvectors for real eigenvalues `\mu \neq \lambda_{\max}`) and
  `perronFrobenius_primitive` (primitive strengthening with strict peripheral modulus
  bound `|\lambda| < \lambda_{\max}`), together with component lemmas
  `mem_spectrum_perronRoot_of_isIrreducible`,
  `norm_le_perronRoot_of_mem_spectrum`,
  `rootMultiplicity_perronRoot_eq_one`,
  `exists_pos_eigenvector_perronRoot`,
  `exists_pos_and_neg_of_mulVec_eq_smul_ne_perronRoot`, and
  `norm_lt_perronRoot_of_mem_spectrum`.
* Section 2, stochastic specialization remarks (lines 549–554):
  `perronRoot_eq_one_of_isIrreducible_rowStochastic`,
  `existsUnique_stationary_stdSimplex_of_isIrreducible_rowStochastic`,
  `perronRoot_eq_one_of_isIrreducible_colStochastic`, and
  `existsUnique_stationary_stdSimplex_of_isIrreducible_colStochastic`.
* Section 2, Perron projection limit `\label{PP}` and trajectory limit `\label{oo}`
  (lines 564–588):
  `existsUnique_pos_left_eigenvector_dotProduct_eq_one`,
  `tendsto_pow_div_perronRoot_eq_vecMulVec`,
  `tendsto_pow_apply_div_perronRoot_pow`,
  `tendsto_pow_mulVec_of_isPrimitive_perronRoot_one`,
  `isPrimitive_of_isIrreducible_pos_diag`, and
  `isPrimitive_of_forall_pos`.

## Formalization Notes

Section 2 contains three classical Perron–Frobenius statement discrepancies when hypotheses are
stated solely under irreducibility rather than primitivity:
1. In `\label{PF}` part 2, strict inequality `|\lambda| < \lambda_{\max}` for every eigenvalue
   `\lambda \neq \lambda_{\max}` requires primitivity (`P.IsPrimitive`); under irreducibility alone,
   the sharp complex spectrum bound is `|\lambda| \le \lambda_{\max}`, as witnessed on `Fin 2` by
   `exists_irreducible_stochastic_eigenvalue_norm_eq_perronRoot`.
2. In `\label{PF}` part 3, the assertion that eigenvectors for eigenvalues `\lambda \neq
   \lambda_{\max}` have both positive and negative coordinates applies to real eigenvectors of real
   eigenvalues; an irreducible stochastic matrix on `Fin 3` can possess non-real complex eigenvalues
   on the peripheral circle with no real eigenvectors at all, as witnessed by
   `exists_irreducible_stochastic_nonreal_eigenvalue_no_real_eigenvector`.
3. In `\label{PP}`, convergence of `A^k / \lambda_{\max}^k` to `v w^T` requires primitivity (which
   holds in the paper's downstream application where `B_c` has strictly positive entries); for
   periodic irreducible stochastic matrices the rescaled powers oscillate without converging, also
   witnessed by `exists_irreducible_stochastic_eigenvalue_norm_eq_perronRoot`.
-/

@[expose] public section

open Convexity Matrix Filter Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2409_19687

/-! ### 1. Perron–Frobenius theorems for irreducible and primitive matrices -/

section IrreducibleVectors
variable {n : Type*} [Fintype n] [Nonempty n]

/-- Every irreducible real matrix `P` on a nonempty finite index type admits a strictly positive
right eigenvector `v` for `P.perronRoot`, unique up to positive scalar multiplication among nonzero
nonnegative eigenvectors for any real eigenvalue, and spanning the real eigenspace of
`P.perronRoot`. -/
theorem exists_pos_eigenvector_perronRoot {P : Matrix n n ℝ} (hP : P.IsIrreducible) :
    ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ P *ᵥ v = P.perronRoot • v ∧
      (∀ (μ : ℝ) (w : n → ℝ), 0 ≤ w → w ≠ 0 → P *ᵥ w = μ • w → ∃ c : ℝ, 0 < c ∧ w = c • v) ∧
      (∀ w : n → ℝ, P *ᵥ w = P.perronRoot • w → ∃ c : ℝ, w = c • v) := by
  obtain ⟨r, hr, v, hv, hPv⟩ := hP.exists_mulVec_eq_smul
  have hr_eq : P.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hP hr.le hv hPv
  rw [hr_eq]
  refine ⟨v, hv, hPv, fun μ w hw hw0 hPw ↦ ?_, fun w hPw ↦ ?_⟩
  · exact hP.exists_pos_eq_smul_of_mulVec_eq_smul hv hPv hw hw0 hPw
  · exact hP.exists_eq_smul_of_mulVec_eq_smul hv hPv hPw

/-- For an irreducible real matrix `P` on a nonempty finite index type, every nonzero real
eigenvector `u` corresponding to a real eigenvalue `μ ≠ P.perronRoot` has at least one strictly
positive coordinate and at least one strictly negative coordinate. -/
theorem exists_pos_and_neg_of_mulVec_eq_smul_ne_perronRoot {P : Matrix n n ℝ}
    (hP : P.IsIrreducible) {μ : ℝ} (hμ : μ ≠ P.perronRoot) {u : n → ℝ} (hu0 : u ≠ 0)
    (hPu : P *ᵥ u = μ • u) :
    (∃ i, 0 < u i) ∧ (∃ j, u j < 0) := by
  obtain ⟨r, hr, v, hv, hPv⟩ := hP.exists_mulVec_eq_smul
  have hr_eq : P.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hP hr.le hv hPv
  refine ⟨?_, ?_⟩
  · by_contra hno_pos
    push Not at hno_pos
    have hneg_nn : 0 ≤ -u := fun i ↦ neg_nonneg.mpr (hno_pos i)
    have hneg_ne : -u ≠ 0 := neg_ne_zero.mpr hu0
    have hP_neg : P *ᵥ (-u) = μ • (-u) := by
      rw [Matrix.mulVec_neg, hPu, smul_neg]
    have hμr : μ = r := hP.eq_of_mulVec_eq_smul_of_nonneg hv hPv hneg_nn hneg_ne hP_neg
    exact hμ (hμr.trans hr_eq.symm)
  · by_contra hno_neg
    push Not at hno_neg
    have hμr : μ = r := hP.eq_of_mulVec_eq_smul_of_nonneg hv hPv hno_neg hu0 hPu
    exact hμ (hμr.trans hr_eq.symm)

end IrreducibleVectors

section PerronFrobeniusSpectrum
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- For an irreducible real matrix `P` on a nonempty finite index type, `(P.perronRoot : ℂ)` lies in
the complex spectrum of `P.map (↑)`. -/
theorem mem_spectrum_perronRoot_of_isIrreducible {P : Matrix n n ℝ} (hP : P.IsIrreducible) :
    (P.perronRoot : ℂ) ∈ spectrum ℂ (P.map ((↑) : ℝ → ℂ)) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  obtain ⟨r, hr, v, hv, hPv⟩ := hP.exists_mulVec_eq_smul
  have hr_eq : P.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hP hr.le hv hPv
  let z : n → ℂ := fun i ↦ (v i : ℂ)
  have hz : z ≠ 0 := fun h ↦ (hv i₀).ne' (Complex.ofReal_eq_zero.mp (congrFun h i₀))
  have hPz : P.map ((↑) : ℝ → ℂ) *ᵥ z = (P.perronRoot : ℂ) • z := by
    rw [hr_eq]
    ext i
    simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hPv i)
  exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hPz⟩

/-- Every complex eigenvalue of an irreducible real matrix `P` on a nonempty finite index type has
modulus at most `P.perronRoot`. -/
theorem norm_le_perronRoot_of_mem_spectrum {P : Matrix n n ℝ} (hP : P.IsIrreducible)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (P.map ((↑) : ℝ → ℂ))) :
    ‖μ‖ ≤ P.perronRoot := by
  obtain ⟨r, hr, v, hv, hPv⟩ := hP.exists_mulVec_eq_smul
  have hr_eq : P.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hP hr.le hv hPv
  obtain ⟨z, hz, hPz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  rw [hr_eq]
  exact Matrix.norm_le_of_mulVec_le_smul hP.nonneg hv hPv.le hz hPz

/-- For an irreducible real matrix `P` on a nonempty finite index type, `P.perronRoot` is a simple
root (algebraic multiplicity `1`) of the characteristic polynomial `P.charpoly`. -/
theorem rootMultiplicity_perronRoot_eq_one {P : Matrix n n ℝ} (hP : P.IsIrreducible) :
    P.charpoly.rootMultiplicity P.perronRoot = 1 := by
  obtain ⟨r, hr, v, hv, hPv⟩ := hP.exists_mulVec_eq_smul
  have hr_eq : P.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hP hr.le hv hPv
  rw [hr_eq]
  exact hP.rootMultiplicity_charpoly_eq_one hv hPv

/-- **Perron–Frobenius theorem for irreducible matrices**: if `P : Matrix n n ℝ` is irreducible on a
nonempty finite index type, then:
1. `P.perronRoot > 0`, `(P.perronRoot : ℂ) ∈ spectrum ℂ (P.map (↑))`, and the complex spectral
   radius of `P` equals `ENNReal.ofReal P.perronRoot`;
2. `P.perronRoot` has algebraic multiplicity `1` in `P.charpoly`, and every complex eigenvalue `μ`
   satisfies `‖μ‖ ≤ P.perronRoot`;
3. there exists a strictly positive eigenvector `v` for `P.perronRoot`, unique up to positive scalar
   multiples among nonzero nonnegative eigenvectors and spanning the `P.perronRoot`-eigenspace, and
   every nonzero real eigenvector for any real eigenvalue `μ ≠ P.perronRoot` has both a strictly
   positive coordinate and a strictly negative coordinate. -/
theorem perronFrobenius_irreducible {P : Matrix n n ℝ} (hP : P.IsIrreducible) :
    0 < P.perronRoot ∧
      spectralRadius ℂ (P.map ((↑) : ℝ → ℂ)) = ENNReal.ofReal P.perronRoot ∧
      (P.perronRoot : ℂ) ∈ spectrum ℂ (P.map ((↑) : ℝ → ℂ)) ∧
      P.charpoly.rootMultiplicity P.perronRoot = 1 ∧
      (∀ μ ∈ spectrum ℂ (P.map ((↑) : ℝ → ℂ)), ‖μ‖ ≤ P.perronRoot) ∧
      (∃ v : n → ℝ, (∀ i, 0 < v i) ∧ P *ᵥ v = P.perronRoot • v ∧
        (∀ (μ : ℝ) (w : n → ℝ), 0 ≤ w → w ≠ 0 → P *ᵥ w = μ • w → ∃ c : ℝ, 0 < c ∧ w = c • v) ∧
        (∀ w : n → ℝ, P *ᵥ w = P.perronRoot • w → ∃ c : ℝ, w = c • v)) ∧
      (∀ μ : ℝ, μ ≠ P.perronRoot → ∀ u : n → ℝ, u ≠ 0 → P *ᵥ u = μ • u →
        (∃ i, 0 < u i) ∧ (∃ j, u j < 0)) :=
  ⟨Matrix.perronRoot_pos_of_isIrreducible hP,
    (Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot P).symm,
    mem_spectrum_perronRoot_of_isIrreducible hP,
    rootMultiplicity_perronRoot_eq_one hP,
    fun _ hμ ↦ norm_le_perronRoot_of_mem_spectrum hP hμ,
    exists_pos_eigenvector_perronRoot hP,
    fun _ hμ _ hu0 hPu ↦ exists_pos_and_neg_of_mulVec_eq_smul_ne_perronRoot hP hμ hu0 hPu⟩

/-- Every complex eigenvalue `μ ≠ P.perronRoot` of a primitive real matrix `P` on a nonempty finite
index type has modulus strictly less than `P.perronRoot`. -/
theorem norm_lt_perronRoot_of_mem_spectrum {P : Matrix n n ℝ} (hP : P.IsPrimitive)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (P.map ((↑) : ℝ → ℂ))) (hne : μ ≠ (P.perronRoot : ℂ)) :
    ‖μ‖ < P.perronRoot := by
  obtain ⟨r, hr, v, hv, hPv⟩ := hP.isIrreducible.exists_mulVec_eq_smul
  have hr_eq : P.perronRoot = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hP.isIrreducible hr.le hv hPv
  rw [hr_eq] at hne ⊢
  exact hP.norm_lt_of_mem_spectrum hv hPv hμ hne

/-- **Perron–Frobenius theorem for primitive matrices**: if `P : Matrix n n ℝ` is primitive on a
nonempty finite index type, then all conclusions of the irreducible Perron–Frobenius theorem hold,
and in addition `P.perronRoot` strictly dominates the modulus of every other complex eigenvalue
`μ ≠ P.perronRoot`. -/
theorem perronFrobenius_primitive {P : Matrix n n ℝ} (hP : P.IsPrimitive) :
    0 < P.perronRoot ∧
      spectralRadius ℂ (P.map ((↑) : ℝ → ℂ)) = ENNReal.ofReal P.perronRoot ∧
      (P.perronRoot : ℂ) ∈ spectrum ℂ (P.map ((↑) : ℝ → ℂ)) ∧
      P.charpoly.rootMultiplicity P.perronRoot = 1 ∧
      (∀ μ ∈ spectrum ℂ (P.map ((↑) : ℝ → ℂ)), ‖μ‖ ≤ P.perronRoot) ∧
      (∀ μ ∈ spectrum ℂ (P.map ((↑) : ℝ → ℂ)), μ ≠ (P.perronRoot : ℂ) → ‖μ‖ < P.perronRoot) ∧
      (∃ v : n → ℝ, (∀ i, 0 < v i) ∧ P *ᵥ v = P.perronRoot • v ∧
        (∀ (μ : ℝ) (w : n → ℝ), 0 ≤ w → w ≠ 0 → P *ᵥ w = μ • w → ∃ c : ℝ, 0 < c ∧ w = c • v) ∧
        (∀ w : n → ℝ, P *ᵥ w = P.perronRoot • w → ∃ c : ℝ, w = c • v)) ∧
      (∀ μ : ℝ, μ ≠ P.perronRoot → ∀ u : n → ℝ, u ≠ 0 → P *ᵥ u = μ • u →
        (∃ i, 0 < u i) ∧ (∃ j, u j < 0)) := by
  obtain ⟨hpos, hsrad, hmem, hmult, hle, heig, hsign⟩ :=
    perronFrobenius_irreducible hP.isIrreducible
  exact ⟨hpos, hsrad, hmem, hmult, hle,
    fun _ hμ hne ↦ norm_lt_perronRoot_of_mem_spectrum hP hμ hne, heig, hsign⟩

end PerronFrobeniusSpectrum

/-! ### 2. Stochastic matrix specializations -/

section StochasticSimplexPositivity
variable {n : Type*} [Fintype n]

/-- Any probability vector `π` in the standard simplex satisfying `π ᵥ* P = π` for an irreducible
real matrix `P` has strictly positive coordinates everywhere. -/
theorem pos_of_mem_stdSimplex_vecMul_eq_self {P : Matrix n n ℝ} (hP : P.IsIrreducible)
    {π : n → ℝ} (hπ : π ∈ Set.range fun s : Convexity.StdSimplex ℝ n => ⇑s.weights)
    (hπP : π ᵥ* P = π) (i : n) : 0 < π i := by
  obtain ⟨hπ_nn, hπ_sum⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hπ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    simp at hπ_sum
  have hTP : Pᵀ *ᵥ π = (1 : ℝ) • π := by
    rw [Matrix.mulVec_transpose, one_smul]
    exact hπP
  exact hP.transpose.pos_of_mulVec_eq_smul hπ_nn hπ0 hTP i

/-- Any probability vector `π` in the standard simplex satisfying `P *ᵥ π = π` for an irreducible
real matrix `P` has strictly positive coordinates everywhere. -/
theorem pos_of_mem_stdSimplex_mulVec_eq_self {P : Matrix n n ℝ} (hP : P.IsIrreducible)
    {π : n → ℝ} (hπ : π ∈ Set.range fun s : Convexity.StdSimplex ℝ n => ⇑s.weights)
    (hPπ : P *ᵥ π = π) (i : n) : 0 < π i := by
  obtain ⟨hπ_nn, hπ_sum⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hπ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    simp at hπ_sum
  have hPπ1 : P *ᵥ π = (1 : ℝ) • π := by
    rw [one_smul]
    exact hPπ
  exact hP.pos_of_mulVec_eq_smul hπ_nn hπ0 hPπ1 i

end StochasticSimplexPositivity

section StochasticSpecializations
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Every irreducible row-stochastic matrix `P` on a nonempty finite index type has Perron root
`P.perronRoot = 1`. -/
theorem perronRoot_eq_one_of_isIrreducible_rowStochastic {P : Matrix n n ℝ}
    (hP : P.IsIrreducible) (hP_sto : P ∈ Matrix.rowStochastic ℝ n) :
    P.perronRoot = 1 :=
  Matrix.perronRoot_eq_of_isIrreducible_mulVec hP zero_le_one (u := 1) (fun _ ↦ zero_lt_one)
    (by rw [one_smul]; exact Matrix.one_vecMul_of_mem_rowStochastic hP_sto)

/-- Every irreducible row-stochastic matrix `P` on a nonempty finite index type admits a unique
stationary probability distribution `π` in the standard simplex satisfying `π ᵥ* P = π` (and by
`pos_of_mem_stdSimplex_vecMul_eq_self`, every coordinate of `π` is strictly positive). -/
theorem existsUnique_stationary_stdSimplex_of_isIrreducible_rowStochastic {P : Matrix n n ℝ}
    (hP : P.IsIrreducible) (hP_sto : P ∈ Matrix.rowStochastic ℝ n) :
    ∃! π : n → ℝ,
      π ∈ (Set.range fun s : Convexity.StdSimplex ℝ n => ⇑s.weights) ∧ π ᵥ* P = π := by
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπP⟩, huniq⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hP_sto hP
  have hπ_mem : π ∈ Set.range fun s : Convexity.StdSimplex ℝ n => ⇑s.weights :=
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun i ↦ (hπ_pos i).le, hπ_sum⟩
  refine ⟨π, ⟨hπ_mem, hπP⟩, fun π' ⟨hπ'_mem, hπ'P⟩ ↦ ?_⟩
  obtain ⟨_, hπ'_sum⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hπ'_mem
  exact huniq π' ⟨pos_of_mem_stdSimplex_vecMul_eq_self hP hπ'_mem hπ'P, hπ'_sum, hπ'P⟩

/-- Every irreducible column-stochastic (left-stochastic) matrix `P` on a nonempty finite index type
has Perron root `P.perronRoot = 1`. -/
theorem perronRoot_eq_one_of_isIrreducible_colStochastic {P : Matrix n n ℝ}
    (hP : P.IsIrreducible) (hP_sto : P ∈ Matrix.colStochastic ℝ n) :
    P.perronRoot = 1 := by
  obtain ⟨r, hr, v, hv, hPv⟩ := hP.exists_mulVec_eq_smul
  have hr_eq : P.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hP hr.le hv hPv
  have hv_sum : 0 < ∑ i, v i := Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  have hsum : ∑ i, (P *ᵥ v) i = ∑ i, v i := Matrix.sum_mulVec_of_mem_colStochastic hP_sto
  rw [hPv] at hsum
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
  have hr1 : r = 1 := mul_right_cancel₀ hv_sum.ne' (by linarith)
  exact hr_eq.trans hr1

/-- Every irreducible column-stochastic (left-stochastic) matrix `P` on a nonempty finite index type
admits a unique stationary probability distribution `π` in the standard simplex satisfying
`P *ᵥ π = π` (and by `pos_of_mem_stdSimplex_mulVec_eq_self`, every coordinate of `π` is strictly
positive). -/
theorem existsUnique_stationary_stdSimplex_of_isIrreducible_colStochastic {P : Matrix n n ℝ}
    (hP : P.IsIrreducible) (hP_sto : P ∈ Matrix.colStochastic ℝ n) :
    ∃! π : n → ℝ,
      π ∈ (Set.range fun s : Convexity.StdSimplex ℝ n => ⇑s.weights) ∧ P *ᵥ π = π := by
  have hPT_sto : Pᵀ ∈ Matrix.rowStochastic ℝ n :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hP_sto
  obtain ⟨π, ⟨hπ_mem, hπPT⟩, huniq⟩ :=
    existsUnique_stationary_stdSimplex_of_isIrreducible_rowStochastic hP.transpose hPT_sto
  rw [Matrix.vecMul_transpose] at hπPT
  refine ⟨π, ⟨hπ_mem, hπPT⟩, fun π' ⟨hπ'_mem, hPπ'⟩ ↦ huniq π' ⟨hπ'_mem, ?_⟩⟩
  rwa [Matrix.vecMul_transpose]

end StochasticSpecializations

/-! ### 3. Primitivity criteria, normalized left eigenvectors, and Perron projection limits -/

section PrimitivityCriteria
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An irreducible real matrix `P` with at least one strictly positive diagonal entry is
primitive. -/
theorem isPrimitive_of_isIrreducible_pos_diag {P : Matrix n n ℝ} (hP : P.IsIrreducible)
    (hdiag : ∃ i, 0 < P i i) : P.IsPrimitive :=
  Matrix.isPrimitive_of_isIrreducible_of_pos_diag hP hdiag

/-- Every entrywise strictly positive real square matrix `P` is primitive. -/
theorem isPrimitive_of_forall_pos {P : Matrix n n ℝ} (hpos : ∀ i j, 0 < P i j) :
    P.IsPrimitive :=
  ⟨fun i j ↦ (hpos i j).le, 1, Nat.one_pos, fun i j ↦ by simpa only [pow_one] using hpos i j⟩

end PrimitivityCriteria

section NormalizedLeftEigenvector
variable {n : Type*} [Fintype n] [Nonempty n]

/-- For an irreducible real matrix `P` on a nonempty finite index type and a strictly positive right
`r`-eigenvector `v`, any left `r`-eigenvector `w` normalized by `w ⬝ᵥ v = 1` has strictly positive
coordinates everywhere. -/
theorem pos_of_left_eigenvector_dotProduct_eq_one {P : Matrix n n ℝ} (hP : P.IsIrreducible)
    {r : ℝ} {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hPv : P *ᵥ v = r • v) (hPw : Pᵀ *ᵥ w = r • w)
    (hwv : w ⬝ᵥ v = 1) (i : n) : 0 < w i := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  obtain ⟨r₀, _, _, v₀, w₀, hv₀, hw₀, hPv₀, hPw₀, _⟩ := hP.exists_normalized_perron_eigenvectors
  have hv0 : v ≠ 0 := fun h ↦ (hv i₀).ne' (congrFun h i₀)
  have hr_eq : r = r₀ :=
    hP.eq_of_mulVec_eq_smul_of_nonneg hv₀ hPv₀ (fun j ↦ (hv j).le) hv0 hPv
  rw [hr_eq] at hPw
  obtain ⟨c, rfl⟩ := hP.transpose.exists_eq_smul_of_mulVec_eq_smul hw₀ hPw₀ hPw
  have hw₀v : 0 < w₀ ⬝ᵥ v := Finset.sum_pos (fun j _ ↦ mul_pos (hw₀ j) (hv j)) Finset.univ_nonempty
  have hc_mul : c * (w₀ ⬝ᵥ v) = 1 := by
    simpa only [smul_dotProduct, smul_eq_mul] using hwv
  have hc : 0 < c := pos_of_mul_pos_left (by linarith) hw₀v.le
  exact mul_pos hc (hw₀ i)

end NormalizedLeftEigenvector

section PerronProjectionLimits
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- For a primitive real matrix `P` on a nonempty finite index type and any strictly positive right
`r`-eigenvector `v` (`r > 0`), there exists a unique left `r`-eigenvector `w` normalized by
`w ⬝ᵥ v = 1` (and by `pos_of_left_eigenvector_dotProduct_eq_one`, every coordinate of `w` is
strictly positive). -/
theorem existsUnique_pos_left_eigenvector_dotProduct_eq_one {P : Matrix n n ℝ}
    (hP : P.IsPrimitive) {r : ℝ} (hr : 0 < r) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hPv : P *ᵥ v = r • v) :
    ∃! w : n → ℝ, Pᵀ *ᵥ w = r • w ∧ w ⬝ᵥ v = 1 := by
  have hr_eq : P.perronRoot = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hP.isIrreducible hr.le hv hPv
  obtain ⟨r₀, _, hr₀_eq, _, w₀, _, hw₀, _, hPw₀, _⟩ :=
    hP.isIrreducible.exists_normalized_perron_eigenvectors
  have hr₀_r : r₀ = r := hr₀_eq.trans hr_eq
  rw [hr₀_r] at hPw₀
  have hw₀v : 0 < w₀ ⬝ᵥ v := Finset.sum_pos (fun i _ ↦ mul_pos (hw₀ i) (hv i)) Finset.univ_nonempty
  let w : n → ℝ := (w₀ ⬝ᵥ v)⁻¹ • w₀
  have hw_eig : Pᵀ *ᵥ w = r • w := by
    rw [Matrix.mulVec_smul, hPw₀, smul_comm]
  have hw_dot : w ⬝ᵥ v = 1 := by
    rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hw₀v.ne']
  have hw_pos : ∀ i, 0 < w i := fun i ↦ mul_pos (inv_pos.mpr hw₀v) (hw₀ i)
  refine ⟨w, ⟨hw_eig, hw_dot⟩, fun w' ⟨hPw', hw'v⟩ ↦ ?_⟩
  obtain ⟨c, rfl⟩ :=
    hP.isIrreducible.transpose.exists_eq_smul_of_mulVec_eq_smul hw_pos hw_eig hPw'
  have hc : c = 1 := by
    have h1 := hw'v
    rw [smul_dotProduct, smul_eq_mul, hw_dot, mul_one] at h1
    exact h1
  rw [hc, one_smul]

/-- **Perron projection power limit**: for a primitive real matrix `P` on a nonempty finite index
type, a strictly positive right `r`-eigenvector `v` (`r > 0`), and the left `r`-eigenvector `w`
normalized by `w ⬝ᵥ v = 1`, the rescaled matrix powers `(r⁻¹ • P) ^ k` converge to the rank-one
Perron projection `vecMulVec v w` as `k → ∞`. -/
theorem tendsto_pow_div_perronRoot_eq_vecMulVec {P : Matrix n n ℝ} (hP : P.IsPrimitive)
    {r : ℝ} (hr : 0 < r) {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hPv : P *ᵥ v = r • v)
    (hPw : Pᵀ *ᵥ w = r • w) (hwv : w ⬝ᵥ v = 1) :
    Tendsto (fun k : ℕ ↦ (r⁻¹ • P) ^ k) atTop (𝓝 (vecMulVec v w)) :=
  hP.tendsto_pow_smul_vecMulVec hr hv hPv hPw hwv

/-- Entrywise quotient form of the Perron projection power limit: for a primitive real matrix `P`,
`((P ^ k) i j) / r ^ k → v i * w j` as `k → ∞`. -/
theorem tendsto_pow_apply_div_perronRoot_pow {P : Matrix n n ℝ} (hP : P.IsPrimitive)
    {r : ℝ} (hr : 0 < r) {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hPv : P *ᵥ v = r • v)
    (hPw : Pᵀ *ᵥ w = r • w) (hwv : w ⬝ᵥ v = 1) (i j : n) :
    Tendsto (fun k : ℕ ↦ (P ^ k) i j / r ^ k) atTop (𝓝 (v i * w j)) := by
  have hmat := tendsto_pow_div_perronRoot_eq_vecMulVec hP hr hv hPv hPw hwv
  have hentry : Tendsto (fun k : ℕ ↦ ((r⁻¹ • P) ^ k) i j) atTop (𝓝 (vecMulVec v w i j)) :=
    ((continuous_apply_apply i j).tendsto _).comp hmat
  rw [Matrix.vecMulVec_apply] at hentry
  refine hentry.congr fun k ↦ ?_
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul, inv_pow, div_eq_inv_mul]

/-- **Trajectory convergence for primitive matrices of Perron root `1`**: if `P : Matrix n n ℝ` is
primitive with a strictly positive right fixed vector `v` (`P *ᵥ v = v`) and left fixed vector `w`
(`Pᵀ *ᵥ w = w`) normalized by `w ⬝ᵥ v = 1`, then for every initial vector `u₀ : n → ℝ`, the linear
trajectory `(P ^ k) *ᵥ u₀` converges to `(w ⬝ᵥ u₀) • v` as `k → ∞`. -/
theorem tendsto_pow_mulVec_of_isPrimitive_perronRoot_one {P : Matrix n n ℝ} (hP : P.IsPrimitive)
    {v w : n → ℝ} (hv : ∀ i, 0 < v i) (hPv : P *ᵥ v = v) (hPw : Pᵀ *ᵥ w = w) (hwv : w ⬝ᵥ v = 1)
    (u₀ : n → ℝ) :
    Tendsto (fun k : ℕ ↦ (P ^ k) *ᵥ u₀) atTop (𝓝 ((w ⬝ᵥ u₀) • v)) := by
  have hPv1 : P *ᵥ v = (1 : ℝ) • v := by rw [one_smul]; exact hPv
  have hPw1 : Pᵀ *ᵥ w = (1 : ℝ) • w := by rw [one_smul]; exact hPw
  have hpow : Tendsto (fun k : ℕ ↦ P ^ k) atTop (𝓝 (vecMulVec v w)) := by
    simpa only [inv_one, one_smul] using
      tendsto_pow_div_perronRoot_eq_vecMulVec hP zero_lt_one hv hPv1 hPw1 hwv
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ M *ᵥ u₀) :=
    continuous_id.matrix_mulVec continuous_const
  have hvec : vecMulVec v w *ᵥ u₀ = (w ⬝ᵥ u₀) • v := by
    ext i
    simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      mul_assoc, ← Finset.mul_sum]
    ring
  have hlim : Tendsto (fun k : ℕ ↦ (P ^ k) *ᵥ u₀) atTop (𝓝 (vecMulVec v w *ᵥ u₀)) :=
    (hcont.tendsto (vecMulVec v w)).comp hpow
  rwa [hvec] at hlim

end PerronProjectionLimits

/-! ### 4. Counterexamples to peripheral strictness, power convergence, and non-real eigenvectors -/

section Counterexamples

/-- **Counterexample on `Fin 2` (irreducible periodic doubly stochastic permutation matrix)**:
`P = [[0, 1], [1, 0]]` is irreducible, row-stochastic, and column-stochastic with
`P.perronRoot = 1`, yet `-1` is a complex eigenvalue distinct from `P.perronRoot` satisfying
`‖(-1 : ℂ)‖ = P.perronRoot` (showing `|λ| < λ_max` fails without primitivity), and the rescaled
powers `((P.perronRoot)⁻¹ • P) ^ k` do not converge to any matrix as `k → ∞` (showing the Perron
projection limit fails without primitivity). -/
theorem exists_irreducible_stochastic_eigenvalue_norm_eq_perronRoot :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      P.IsIrreducible ∧
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      P ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      P.perronRoot = 1 ∧
      (-1 : ℂ) ∈ spectrum ℂ (P.map ((↑) : ℝ → ℂ)) ∧
      (-1 : ℂ) ≠ (P.perronRoot : ℂ) ∧
      ‖(-1 : ℂ)‖ = P.perronRoot ∧
      ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
        Tendsto (fun k : ℕ ↦ ((P.perronRoot)⁻¹ • P) ^ k) atTop (𝓝 L) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  have hirr : P.IsIrreducible := Matrix.isIrreducible_fin_two_swap
  have hrow : P ∈ Matrix.rowStochastic ℝ (Fin 2) :=
    Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
       fun i ↦ by fin_cases i <;> norm_num [P, Fin.sum_univ_two]⟩
  have hcol : P ∈ Matrix.colStochastic ℝ (Fin 2) :=
    Matrix.mem_colStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
       fun j ↦ by fin_cases j <;> norm_num [P, Fin.sum_univ_two]⟩
  have hroot : P.perronRoot = 1 := Matrix.perronRoot_fin_two_swap
  have hspec : (-1 : ℂ) ∈ spectrum ℂ (P.map ((↑) : ℝ → ℂ)) := by
    refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![(1 : ℂ), -1], ?_, ?_⟩
    · intro h
      exact one_ne_zero (congrFun h 0)
    · ext i
      fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨P, hirr, hrow, hcol, hroot, hspec, ?_, ?_, Matrix.not_tendsto_pow_fin_two_swap⟩
  · rw [hroot]
    norm_num
  · rw [hroot]
    simp

/-- **Counterexample on `Fin 3` (irreducible `3`-cycle stochastic matrix)**:
`C₃ = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]` is irreducible and row-stochastic with
`C₃.perronRoot = 1`, admits a non-real cube root of unity `ω ∈ spectrum ℂ (C₃.map (↑))` with
`ω ≠ 1` and `‖ω‖ = 1`, yet every real eigenvalue of `C₃` equals `1` (showing non-real complex
eigenvalues have no real eigenvectors at all). -/
theorem exists_irreducible_stochastic_nonreal_eigenvalue_no_real_eigenvector :
    ∃ C₃ : Matrix (Fin 3) (Fin 3) ℝ,
      C₃.IsIrreducible ∧
      C₃ ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      C₃.perronRoot = 1 ∧
      (∃ ω ∈ spectrum ℂ (C₃.map ((↑) : ℝ → ℂ)), ω ≠ 1 ∧ ‖ω‖ = 1) ∧
      (∀ (μ : ℝ) (u : Fin 3 → ℝ), u ≠ 0 → C₃ *ᵥ u = μ • u → μ = 1) := by
  let C₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(0 : ℝ), 1, 0], ![0, 0, 1], ![1, 0, 0]]
  have hnn : ∀ i j : Fin 3, 0 ≤ C₃ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [C₃]
  have hC2 : C₃ ^ 2 = Matrix.of ![![(0 : ℝ), 0, 1], ![1, 0, 0], ![0, 1, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [C₃, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have hC3 : C₃ ^ 3 = 1 := by
    have h3 : C₃ ^ 3 = C₃ ^ 2 * C₃ := pow_succ C₃ 2
    rw [h3, hC2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C₃, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  have hirr : C₃.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨3, by omega, by rw [hC3]; norm_num⟩
    · exact ⟨1, le_rfl, by rw [pow_one]; norm_num [C₃]⟩
    · exact ⟨2, by omega, by rw [hC2]; norm_num⟩
    · exact ⟨2, by omega, by rw [hC2]; norm_num⟩
    · exact ⟨3, by omega, by rw [hC3]; norm_num⟩
    · exact ⟨1, le_rfl, by rw [pow_one]; norm_num [C₃]⟩
    · exact ⟨1, le_rfl, by rw [pow_one]; norm_num [C₃]⟩
    · exact ⟨2, by omega, by rw [hC2]; norm_num⟩
    · exact ⟨3, by omega, by rw [hC3]; norm_num⟩
  have hrow : C₃ ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨hnn, fun i ↦ by fin_cases i <;> norm_num [C₃, Fin.sum_univ_three]⟩
  have hroot : C₃.perronRoot = 1 := perronRoot_eq_one_of_isIrreducible_rowStochastic hirr hrow
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hω_ne : ω ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    norm_num [ω] at hre
  have hω_norm : ‖ω‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have hns : (-1 / 2 : ℝ) * (-1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1 := by
      nlinarith [hsq3]
    rw [hns, Real.sqrt_one]
  have hω2 : ω ^ 2 = ⟨-1 / 2, -Real.sqrt 3 / 2⟩ := by
    rw [sq]
    apply Complex.ext <;> simp only [ω, Complex.mul_re, Complex.mul_im] <;> nlinarith [hsq3]
  have hω3 : ω * ω ^ 2 = 1 := by
    rw [hω2]
    apply Complex.ext <;>
      simp only [ω, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] <;>
      nlinarith [hsq3]
  have hω_spec : ω ∈ spectrum ℂ (C₃.map ((↑) : ℝ → ℂ)) := by
    refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![1, ω, ω ^ 2], ?_, ?_⟩
    · intro h
      exact one_ne_zero (congrFun h 0)
    · ext i
      fin_cases i
      · simp [C₃, mulVec, dotProduct, Fin.sum_univ_three]
      · simp [C₃, mulVec, dotProduct, Fin.sum_univ_three, sq]
      · simp [C₃, mulVec, dotProduct, Fin.sum_univ_three, hω3]
  have hreal : ∀ (μ : ℝ) (u : Fin 3 → ℝ), u ≠ 0 → C₃ *ᵥ u = μ • u → μ = 1 := by
    intro μ u hu0 hCu
    have hC2u : (C₃ * C₃) *ᵥ u = (μ * μ) • u := by
      rw [← Matrix.mulVec_mulVec, hCu, Matrix.mulVec_smul, hCu, smul_smul]
    have hC3u : (C₃ ^ 3) *ᵥ u = (μ ^ 3) • u := by
      rw [pow_succ', sq, ← Matrix.mulVec_mulVec, hC2u, Matrix.mulVec_smul, hCu, smul_smul]
      ring_nf
    rw [hC3, Matrix.one_mulVec] at hC3u
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu0
    have hi_eq := congrFun hC3u i
    simp only [Pi.smul_apply, smul_eq_mul] at hi_eq
    have hμ3 : μ ^ 3 = 1 := mul_right_cancel₀ hi (by linarith)
    nlinarith [sq_nonneg (μ + 1 / 2)]
  exact ⟨C₃, hirr, hrow, hroot, ⟨ω, hω_spec, hω_ne, hω_norm⟩, hreal⟩

end Counterexamples

end Papers.arxiv_2409_19687
