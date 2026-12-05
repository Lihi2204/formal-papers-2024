module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Victor Bailey, Ilya
   Krishtal, Brendan Miller, Armenak Petrosyan, "Reconstructing Graph Signals from Noisy
   Dynamical Samples", arXiv:2411.12670 (v1), https://arxiv.org/abs/2411.12670v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.LinearAlgebra.End.Cyclic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2411_12670.PaleyWiener

/-!
# Vector Annihilators, Subspace Frames, and Block-Diagonal Krylov Frames

This module formalizes the Krylov annihilator polynomials, subspace and outer frame
characterizations, and block-diagonal Krylov frame theorem from Section 2 of Aldroubi, Bailey,
Krishtal, Miller, and Petrosyan, *Reconstructing Graph Signals from Noisy Dynamical Samples*
(`arXiv:2411.12670v1`), on canonical `Module.End.krylovAnnihilator`, `FiniteFrame.IsFrame ℂ`,
`Submodule.orthogonalProjectionOnto`, and `EuclideanSpace ℂ V` ($\ell^2(V)$) carriers.

## Main declarations

* `Papers.arxiv_2411_12670.vectorAnnihilator`, `Papers.arxiv_2411_12670.annihilatorDeg`:
  Monic $A$-annihilator polynomial $q_b$ and its degree $r_b = \deg(q_b)$ on $\ell^2(V)$.
* `Papers.arxiv_2411_12670.vectorAnnihilator_diagonal_block`,
  `Papers.arxiv_2411_12670.span_krylov_diagonal_eq_span_coordBlockProj`:
  Block-diagonal annihilator product formula and equality between Krylov and block-projection spans.
* `Papers.arxiv_2411_12670.IsOuterFrame`, `Papers.arxiv_2411_12670.IsSubspaceFrame`:
  Outer frames and subspace frames for subspaces $W \le \ell^2(V)$ via `FiniteFrame.IsFrame ℂ`.
* `Papers.arxiv_2411_12670.krylov_frame_coordPWProj_iff_block_proj_frame`,
  `Papers.arxiv_2411_12670.krylov_frame_iff_block_proj_frame`:
  Block-diagonal Krylov frame equivalences on spectral Paley-Wiener coordinates and on $\ell^2(V)$.

## Source correspondence

* Section 2 (`main.tex` lines 224–229): `vectorAnnihilator`, `annihilatorDeg`,
  `charpoly_mem_krylovAnnihilator`, `krylovAnnihilator_ne_bot`, `monic_vectorAnnihilator`,
  `vectorAnnihilator_ne_zero`, `dvd_iff_aeval_toEuclideanLin_eq_zero`,
  `dvd_iff_aeval_mulVec_eq_zero`, `aeval_vectorAnnihilator_eq_zero`,
  `aeval_vectorAnnihilator_mulVec_eq_zero`, `annihilatorDeg_le_natDegree_of_aeval_eq_zero`,
  `vectorAnnihilator_eq_of_monic_of_dvd_iff`, `vectorAnnihilator_zero`, `annihilatorDeg_zero`,
  `annihilatorDeg_pos_of_ne_zero`, `annihilatorDeg_le_card`,
  `krylovSubmodule_eq_span_fin_annihilatorDeg`, `pow_toEuclideanLin_mem_span_fin_annihilatorDeg`,
  `aeval_toEuclideanLin_mem_span_fin_annihilatorDeg`, `krylovAnnihilator_spectralMatrix`,
  `vectorAnnihilator_spectralMatrix`, `annihilatorDeg_spectralMatrix`,
  `vectorAnnihilator_diagonal_block`, `annihilatorDeg_diagonal_block`,
  `exists_aeval_diagonal_eq_coordBlockProj`, `span_krylov_diagonal_eq_span_coordBlockProj`.
* Section 2 (`main.tex` lines 233–235 & 279–281): `IsOuterFrame`, `IsSubspaceFrame`,
  `isOuterFrame_iff_bounds`, `isOuterFrame_iff_span_starProjection`,
  `isOuterFrame_iff_forall_orth_eq_zero`, `isOuterFrame_iff_span_eq_of_mem`,
  `isSubspaceFrame_iff_span_eq`, `isOuterFrame_top_iff`, `isSubspaceFrame_top_iff`,
  `isOuterFrame_map_toEuclideanLin_iff`, `isSubspaceFrame_map_toEuclideanLin_iff`.
* Section 2, Theorem 1 (`\label{TAD0}`, `main.tex` lines 233–235):
  `krylov_frame_coordPWProj_iff_block_proj_frame`, `krylov_frame_iff_block_proj_frame`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12670

open Finset Matrix Polynomial
open scoped ComplexOrder InnerProductSpace

section VectorAnnihilator

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

private lemma mul_conjTranspose_of_mem_unitaryGroup {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) : B * Bᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hB

/-! ## Vector Annihilator Polynomials via `Module.End.krylovAnnihilator` -/

private lemma pow_toEuclideanLin_eq (A : Matrix V V ℂ) (m : ℕ) :
    (A.toEuclideanLin : Module.End ℂ (EuclideanSpace ℂ V)) ^ m = (A ^ m).toEuclideanLin := by
  induction m with
  | zero => ext x i; simp
  | succ m ih =>
    rw [pow_succ', pow_succ', ih, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same 2]

private lemma aeval_toEuclideanLin_eq (A : Matrix V V ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval A.toEuclideanLin p = (Polynomial.aeval A p).toEuclideanLin := by
  refine Polynomial.induction_on' p (fun p q hp hq ↦ by rw [map_add, map_add, hp, hq, map_add])
    fun m a ↦ ?_
  simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    pow_toEuclideanLin_eq, map_smul]

private lemma aeval_toEuclideanLin_eq_zero_iff (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V)
    (p : Polynomial ℂ) :
    Polynomial.aeval A.toEuclideanLin p b = 0 ↔ (Polynomial.aeval A p) *ᵥ b.ofLp = 0 := by
  rw [aeval_toEuclideanLin_eq]
  exact ⟨fun h ↦ by simpa [Matrix.toLpLin_apply] using congr_arg WithLp.ofLp h,
    fun h ↦ by ext i; simpa [Matrix.toLpLin_apply] using congr_fun h i⟩

/-- The monic $A$-annihilator polynomial $q_b \in \mathbb{C}[X]$ of a vector $b \in \ell^2(V)$,
defined as the normalized generator of `Module.End.krylovAnnihilator A.toEuclideanLin b`. -/
noncomputable def vectorAnnihilator (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V) : Polynomial ℂ :=
  normalize (Submodule.IsPrincipal.generator (Module.End.krylovAnnihilator A.toEuclideanLin b))

theorem vectorAnnihilator_def (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V) :
    vectorAnnihilator A b = normalize
      (Submodule.IsPrincipal.generator (Module.End.krylovAnnihilator A.toEuclideanLin b)) := by
  rfl

/-- The degree $r_b = \deg(q_b)$ of the $A$-annihilator polynomial of $b \in \ell^2(V)$. -/
noncomputable def annihilatorDeg (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V) : ℕ :=
  (vectorAnnihilator A b).natDegree

theorem annihilatorDeg_def (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V) :
    annihilatorDeg A b = (vectorAnnihilator A b).natDegree := by rfl

/-- By the Cayley-Hamilton theorem, the characteristic polynomial of $A$ lies in the Krylov
annihilator ideal of every vector $b \in \ell^2(V)$. -/
theorem charpoly_mem_krylovAnnihilator (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V) :
    A.charpoly ∈ Module.End.krylovAnnihilator A.toEuclideanLin b := by
  rw [Module.End.mem_krylovAnnihilator_iff, aeval_toEuclideanLin_eq_zero_iff,
    Matrix.aeval_self_charpoly, zero_mulVec]

/-- The Krylov annihilator ideal of any vector $b \in \ell^2(V)$ under $A$ is nonzero. -/
theorem krylovAnnihilator_ne_bot (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V) :
    Module.End.krylovAnnihilator A.toEuclideanLin b ≠ ⊥ := fun hbot ↦ by
  have hmem : A.charpoly ∈ (⊥ : Ideal (Polynomial ℂ)) := hbot ▸ charpoly_mem_krylovAnnihilator A b
  rw [Submodule.mem_bot] at hmem
  exact (Matrix.charpoly_monic A).ne_zero hmem

/-- The $A$-annihilator polynomial of any vector $b \in \ell^2(V)$ is monic. -/
theorem monic_vectorAnnihilator (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V) :
    (vectorAnnihilator A b).Monic := by
  rw [vectorAnnihilator_def]
  refine Polynomial.monic_normalize fun hgen ↦ krylovAnnihilator_ne_bot A b ?_
  rwa [Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero]

/-- The $A$-annihilator polynomial of any vector $b \in \ell^2(V)$ is nonzero. -/
theorem vectorAnnihilator_ne_zero (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V) :
    vectorAnnihilator A b ≠ 0 := (monic_vectorAnnihilator A b).ne_zero

/-- A polynomial $p \in \mathbb{C}[X]$ is divisible by `vectorAnnihilator A b` if and only if
$p(A)b = 0$ in $\ell^2(V)$. -/
theorem dvd_iff_aeval_toEuclideanLin_eq_zero (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V)
    (p : Polynomial ℂ) :
    vectorAnnihilator A b ∣ p ↔ Polynomial.aeval A.toEuclideanLin p b = 0 := by
  rw [vectorAnnihilator_def, normalize_dvd_iff, ← Submodule.IsPrincipal.mem_iff_generator_dvd,
    Module.End.mem_krylovAnnihilator_iff]

/-- Matrix-vector form of the divisibility characterization: `vectorAnnihilator A b ∣ p` if and
only if `(p(A)) *ᵥ b = 0`. -/
theorem dvd_iff_aeval_mulVec_eq_zero (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V)
    (p : Polynomial ℂ) :
    vectorAnnihilator A b ∣ p ↔ (Polynomial.aeval A p) *ᵥ b.ofLp = 0 := by
  rw [dvd_iff_aeval_toEuclideanLin_eq_zero, aeval_toEuclideanLin_eq_zero_iff]

/-- Evaluating the $A$-annihilator polynomial at $A$ annihilates $b$ in $\ell^2(V)$. -/
@[simp, grind =]
theorem aeval_vectorAnnihilator_eq_zero (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V) :
    Polynomial.aeval A.toEuclideanLin (vectorAnnihilator A b) b = 0 :=
  (dvd_iff_aeval_toEuclideanLin_eq_zero A b _).mp dvd_rfl

/-- Matrix-vector form of `aeval_vectorAnnihilator_eq_zero`. -/
@[simp, grind =]
theorem aeval_vectorAnnihilator_mulVec_eq_zero (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V) :
    (Polynomial.aeval A (vectorAnnihilator A b)) *ᵥ b.ofLp = 0 :=
  (dvd_iff_aeval_mulVec_eq_zero A b _).mp dvd_rfl

/-- Minimality of `annihilatorDeg A b` among nonzero polynomials $p$ satisfying $p(A)b = 0$. -/
theorem annihilatorDeg_le_natDegree_of_aeval_eq_zero (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V)
    {p : Polynomial ℂ} (hp : p ≠ 0) (haeval : Polynomial.aeval A.toEuclideanLin p b = 0) :
    annihilatorDeg A b ≤ p.natDegree :=
  Polynomial.natDegree_le_of_dvd ((dvd_iff_aeval_toEuclideanLin_eq_zero A b p).mpr haeval) hp

/-- Uniqueness of `vectorAnnihilator A b`: any monic polynomial $q \in \mathbb{C}[X]$ dividing
precisely the polynomials that annihilate $b$ under $A$ equals `vectorAnnihilator A b`. -/
theorem vectorAnnihilator_eq_of_monic_of_dvd_iff (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V)
    {q : Polynomial ℂ} (hq : q.Monic)
    (hdvd : ∀ p : Polynomial ℂ, q ∣ p ↔ Polynomial.aeval A.toEuclideanLin p b = 0) :
    vectorAnnihilator A b = q := by
  have h1 := (dvd_iff_aeval_toEuclideanLin_eq_zero A b q).mpr ((hdvd q).mp dvd_rfl)
  have h2 := (hdvd (vectorAnnihilator A b)).mpr (aeval_vectorAnnihilator_eq_zero A b)
  exact Polynomial.eq_of_monic_of_associated (monic_vectorAnnihilator A b) hq
    (associated_of_dvd_dvd h1 h2)

/-- The $A$-annihilator polynomial of the zero vector is $1$. -/
@[simp, grind =]
theorem vectorAnnihilator_zero (A : Matrix V V ℂ) : vectorAnnihilator A 0 = 1 :=
  vectorAnnihilator_eq_of_monic_of_dvd_iff A 0 Polynomial.monic_one fun _ ↦ by simp

/-- The $A$-annihilator degree of the zero vector is $0$. -/
@[simp, grind =]
theorem annihilatorDeg_zero (A : Matrix V V ℂ) : annihilatorDeg A 0 = 0 := by
  rw [annihilatorDeg_def, vectorAnnihilator_zero, Polynomial.natDegree_one]

/-- Every nonzero vector $b \ne 0$ in $\ell^2(V)$ has positive $A$-annihilator degree. -/
theorem annihilatorDeg_pos_of_ne_zero (A : Matrix V V ℂ) {b : EuclideanSpace ℂ V} (hb : b ≠ 0) :
    0 < annihilatorDeg A b := by
  refine Nat.pos_of_ne_zero fun hdeg ↦ hb ?_
  have hq1 := Polynomial.eq_one_of_monic_natDegree_zero (monic_vectorAnnihilator A b) hdeg
  have hev := aeval_vectorAnnihilator_eq_zero A b
  rwa [hq1, map_one, one_apply_eq_self] at hev

/-- For every vector $b \in \ell^2(V)$, `annihilatorDeg A b ≤ Fintype.card V`. -/
theorem annihilatorDeg_le_card (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V) :
    annihilatorDeg A b ≤ Fintype.card V := by
  have hdeg := annihilatorDeg_le_natDegree_of_aeval_eq_zero A b (Matrix.charpoly_monic A).ne_zero
    (Module.End.mem_krylovAnnihilator_iff.mp (charpoly_mem_krylovAnnihilator A b))
  rwa [Matrix.charpoly_natDegree_eq_dim] at hdeg

/-- The Krylov orbit submodule $K_A(b)$ truncates to the span of the first `annihilatorDeg A b`
iterates $\{A^j b \mid 0 \le j < r_b\}$. -/
theorem krylovSubmodule_eq_span_fin_annihilatorDeg (A : Matrix V V ℂ) (b : EuclideanSpace ℂ V) :
    Module.End.krylovSubmodule A.toEuclideanLin b = Submodule.span ℂ
      (Set.range fun j : Fin (annihilatorDeg A b) ↦ (A ^ (j : ℕ)).toEuclideanLin b) := by
  have h := Module.End.krylovSubmodule_eq_span_fin_of_aeval_eq_zero
    (monic_vectorAnnihilator A b) (aeval_vectorAnnihilator_eq_zero A b)
  rw [← annihilatorDeg_def] at h
  rw [h]; congr 1; ext x; simp only [Set.mem_range, pow_toEuclideanLin_eq]

/-- Every iterate $A^m b$ ($m \in \mathbb{N}$) lies in the span of
$\{A^j b \mid 0 \le j < \mathrm{annihilatorDeg}(A, b)\}$. -/
theorem pow_toEuclideanLin_mem_span_fin_annihilatorDeg (A : Matrix V V ℂ)
    (b : EuclideanSpace ℂ V) (m : ℕ) :
    (A ^ m).toEuclideanLin b ∈ Submodule.span ℂ
      (Set.range fun j : Fin (annihilatorDeg A b) ↦ (A ^ (j : ℕ)).toEuclideanLin b) := by
  rw [← krylovSubmodule_eq_span_fin_annihilatorDeg, ← pow_toEuclideanLin_eq]
  exact Module.End.pow_apply_mem_krylovSubmodule A.toEuclideanLin b m

/-- For every polynomial $p \in \mathbb{C}[X]$, $p(A)b$ lies in the span of
$\{A^j b \mid 0 \le j < \mathrm{annihilatorDeg}(A, b)\}$. -/
theorem aeval_toEuclideanLin_mem_span_fin_annihilatorDeg (A : Matrix V V ℂ)
    (b : EuclideanSpace ℂ V) (p : Polynomial ℂ) :
    Polynomial.aeval A.toEuclideanLin p b ∈ Submodule.span ℂ
      (Set.range fun j : Fin (annihilatorDeg A b) ↦ (A ^ (j : ℕ)).toEuclideanLin b) := by
  rw [← krylovSubmodule_eq_span_fin_annihilatorDeg]
  exact Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨p, rfl⟩

private lemma aeval_diagonal_eq (f : V → ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal f) p = Matrix.diagonal (fun i ↦ p.eval (f i)) := by
  refine Polynomial.induction_on' p (fun p q hp hq ↦ ?_) (fun m a ↦ ?_)
  · rw [map_add, hp, hq]; ext i j; by_cases hij : i = j <;> simp [hij]
  · simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Matrix.diagonal_pow, ← Matrix.diagonal_smul]
    congr 1; ext i; simp

private lemma aeval_diagonal_mulVec_apply (f : V → ℂ) (p : Polynomial ℂ) (b : V → ℂ) (i : V) :
    ((Polynomial.aeval (Matrix.diagonal f) p) *ᵥ b) i = p.eval (f i) * b i := by
  rw [aeval_diagonal_eq, mulVec_diagonal]

private lemma aeval_spectralMatrix_eq {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (d : V → ℝ) (p : Polynomial ℂ) :
    Polynomial.aeval (spectralMatrix B d) p =
      Bᴴ * Polynomial.aeval (Matrix.diagonal (fun i ↦ (d i : ℂ))) p * B := by
  refine Polynomial.induction_on' p (fun p q hp hq ↦ ?_) (fun m a ↦ ?_)
  · rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  · simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [spectralMatrix_pow hB, spectralMatrix_def, Matrix.diagonal_pow, Matrix.mul_smul,
      Matrix.smul_mul]
    congr 2; ext i j; simp

/-- Unitary spectral invariance of the Krylov annihilator ideal: for
$B \in \mathrm{U}(V, \mathbb{C})$, the annihilator ideal of $b$ under $B^* \mathrm{diag}(d) B$
coincides with that of $B b$ under $\mathrm{diag}(d)$. -/
theorem krylovAnnihilator_spectralMatrix {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (d : V → ℝ) (b : EuclideanSpace ℂ V) :
    Module.End.krylovAnnihilator (spectralMatrix B d).toEuclideanLin b =
      Module.End.krylovAnnihilator
        (Matrix.diagonal (fun i ↦ (d i : ℂ))).toEuclideanLin (B.toEuclideanLin b) := by
  have hBB : B * Bᴴ = 1 := mul_conjTranspose_of_mem_unitaryGroup hB
  ext p
  rw [Module.End.mem_krylovAnnihilator_iff, Module.End.mem_krylovAnnihilator_iff,
    aeval_toEuclideanLin_eq_zero_iff, aeval_toEuclideanLin_eq_zero_iff, aeval_spectralMatrix_eq hB]
  change (Bᴴ * Polynomial.aeval (Matrix.diagonal (fun i ↦ (d i : ℂ))) p * B) *ᵥ b.ofLp = 0 ↔
    Polynomial.aeval (Matrix.diagonal (fun i ↦ (d i : ℂ))) p *ᵥ (B *ᵥ b.ofLp) = 0
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine ⟨fun hp ↦ ?_, fun hp ↦ by rw [hp, mulVec_zero]⟩
  simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hBB, Matrix.one_mul, mulVec_zero] using
    congr_arg (B *ᵥ ·) hp

/-- Unitary spectral invariance of `vectorAnnihilator`: for $B \in \mathrm{U}(V, \mathbb{C})$,
`vectorAnnihilator (spectralMatrix B d) b = vectorAnnihilator (diag d) (B b)`. -/
theorem vectorAnnihilator_spectralMatrix {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (d : V → ℝ) (b : EuclideanSpace ℂ V) :
    vectorAnnihilator (spectralMatrix B d) b =
      vectorAnnihilator (Matrix.diagonal (fun i ↦ (d i : ℂ))) (B.toEuclideanLin b) := by
  rw [vectorAnnihilator_def, vectorAnnihilator_def, krylovAnnihilator_spectralMatrix hB]

/-- Unitary spectral invariance of `annihilatorDeg`: for $B \in \mathrm{U}(V, \mathbb{C})$,
`annihilatorDeg (spectralMatrix B d) b = annihilatorDeg (diag d) (B b)`. -/
theorem annihilatorDeg_spectralMatrix {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (d : V → ℝ) (b : EuclideanSpace ℂ V) :
    annihilatorDeg (spectralMatrix B d) b =
      annihilatorDeg (Matrix.diagonal (fun i ↦ (d i : ℂ))) (B.toEuclideanLin b) := by
  rw [annihilatorDeg_def, annihilatorDeg_def, vectorAnnihilator_spectralMatrix hB]

/-- Explicit product formula for the vector annihilator polynomial of $b \in \ell^2(V)$ with
respect to $D = \mathrm{diag}(\lambda_{\mathrm{block}(i)})$ with distinct complex block eigenvalues:
$$q_b(X) = \prod_{j : P_j b \ne 0} (X - \lambda_j).$$ -/
theorem vectorAnnihilator_diagonal_block {eig : Fin n → ℂ} (heig : Function.Injective eig)
    (block : V → Fin n) (b : EuclideanSpace ℂ V) :
    vectorAnnihilator (Matrix.diagonal (fun i ↦ eig (block i))) b =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (coordBlockProj block j).toEuclideanLin b ≠ 0),
        (Polynomial.X - Polynomial.C (eig j)) := by
  let S := Finset.univ.filter (fun j : Fin n ↦ (coordBlockProj block j).toEuclideanLin b ≠ 0)
  refine vectorAnnihilator_eq_of_monic_of_dvd_iff _ b
    (Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _) fun p ↦ ?_
  have hcop : (S : Set (Fin n)).Pairwise
      (Function.onFun IsCoprime fun j : Fin n ↦ Polynomial.X - Polynomial.C (eig j)) :=
    (Polynomial.pairwise_coprime_X_sub_C heig).set_pairwise _
  have hdvd : (∏ j ∈ S, (Polynomial.X - Polynomial.C (eig j))) ∣ p ↔
      ∀ j ∈ S, (Polynomial.X - Polynomial.C (eig j)) ∣ p :=
    ⟨fun h j hj ↦ (Finset.dvd_prod_of_mem _ hj).trans h, Finset.prod_dvd_of_coprime hcop⟩
  rw [hdvd, aeval_toEuclideanLin_eq_zero_iff]
  simp only [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Finset.mem_filter,
    Finset.mem_univ, true_and, S, funext_iff, aeval_diagonal_mulVec_apply, Pi.zero_apply,
    mul_eq_zero]
  refine ⟨fun h i ↦ ?_, fun h j hj ↦ ?_⟩
  · by_cases hbi : b.ofLp i = 0
    · exact Or.inr hbi
    · refine Or.inl (h (block i) fun hproj ↦ hbi ?_)
      simpa [Matrix.toLpLin_apply, coordBlockProj_mulVec] using
        congr_fun (congr_arg WithLp.ofLp hproj) i
  · have hex : ∃ i : V, block i = j ∧ b.ofLp i ≠ 0 := by
      by_contra! hall
      apply hj; ext i
      by_cases hbi : block i = j <;> simp [Matrix.toLpLin_apply, coordBlockProj_mulVec, hbi, hall]
    rcases hex with ⟨i, rfl, hbi⟩
    exact (h i).resolve_right hbi

/-- The degree of the vector annihilator polynomial of $b \in \ell^2(V)$ under
$D = \mathrm{diag}(\lambda_{\mathrm{block}(i)})$ with distinct complex block eigenvalues equals the
number of spectral blocks $j$ on which $P_j b \ne 0$. -/
theorem annihilatorDeg_diagonal_block {eig : Fin n → ℂ} (heig : Function.Injective eig)
    (block : V → Fin n) (b : EuclideanSpace ℂ V) :
    annihilatorDeg (Matrix.diagonal (fun i ↦ eig (block i))) b =
      (Finset.univ.filter
        (fun j : Fin n ↦ (coordBlockProj block j).toEuclideanLin b ≠ 0)).card := by
  rw [annihilatorDeg_def, vectorAnnihilator_diagonal_block heig,
    Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
  simp

/-- Lagrange interpolation polynomial expressing the coordinate block projection $P_j$ as a
polynomial in $D = \mathrm{diag}(\lambda_{\mathrm{block}(i)})$ when the complex block eigenvalues
are distinct. -/
theorem exists_aeval_diagonal_eq_coordBlockProj {eig : Fin n → ℂ} (heig : Function.Injective eig)
    (block : V → Fin n) (j : Fin n) :
    ∃ q : Polynomial ℂ, Polynomial.aeval (Matrix.diagonal (fun i : V ↦ eig (block i))) q =
      coordBlockProj block j := by
  refine ⟨∏ j' ∈ Finset.univ.erase j, (Polynomial.C (eig j - eig j')⁻¹ *
    (Polynomial.X - Polynomial.C (eig j'))), ?_⟩
  rw [aeval_diagonal_eq, coordBlockProj_def]
  congr 1; ext i
  simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X]
  by_cases hij : block i = j
  · simp only [hij, ↓reduceIte]
    refine Finset.prod_eq_one fun j' hj' ↦ inv_mul_cancel₀ ?_
    rw [sub_ne_zero]
    exact heig.ne (Finset.ne_of_mem_erase hj').symm
  · simp only [hij, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩) (by simp)

/-- For $D = \mathrm{diag}(\lambda_{\mathrm{block}(i)})$ with distinct complex block eigenvalues,
the truncated Krylov span $\mathrm{span}\{D^l b \mid 0 \le l < r_b\}$ coincides with the span of
the coordinate block projections $\{P_j b \mid j \in \mathrm{Fin}\,n\}$. -/
theorem span_krylov_diagonal_eq_span_coordBlockProj {eig : Fin n → ℂ}
    (heig : Function.Injective eig) (block : V → Fin n) (b : EuclideanSpace ℂ V) :
    Submodule.span ℂ
        (Set.range fun l : Fin (annihilatorDeg
            (Matrix.diagonal (fun i : V ↦ eig (block i))) b) ↦
          ((Matrix.diagonal (fun i : V ↦ eig (block i))) ^ (l : ℕ)).toEuclideanLin b) =
      Submodule.span ℂ (Set.range fun j : Fin n ↦ (coordBlockProj block j).toEuclideanLin b) := by
  set D : Matrix V V ℂ := Matrix.diagonal (fun i : V ↦ eig (block i))
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨l, rfl⟩; dsimp only
    have hexp : (D ^ (l : ℕ)).toEuclideanLin b =
        ∑ j : Fin n, (eig j ^ (l : ℕ)) • (coordBlockProj block j).toEuclideanLin b := by
      calc
        (D ^ (l : ℕ)).toEuclideanLin b
          = (D ^ (l : ℕ) * ∑ j : Fin n, coordBlockProj block j).toEuclideanLin b := by
            rw [sum_coordBlockProj, Matrix.mul_one]
        _ = ∑ j : Fin n, (D ^ (l : ℕ) * coordBlockProj block j).toEuclideanLin b := by
            rw [Finset.mul_sum, map_sum, LinearMap.sum_apply]
        _ = ∑ j : Fin n, (eig j ^ (l : ℕ)) • (coordBlockProj block j).toEuclideanLin b :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [diagonal_pow_mul_coordBlockProj, map_smul, LinearMap.smul_apply]
    rw [hexp]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩; dsimp only
    rcases exists_aeval_diagonal_eq_coordBlockProj heig block j with ⟨q, hq⟩
    rw [← hq, ← aeval_toEuclideanLin_eq]
    exact aeval_toEuclideanLin_mem_span_fin_annihilatorDeg D b q

end VectorAnnihilator

/-! ## Subspace Frames and Outer Frames via `FiniteFrame.IsFrame ℂ` -/

section SubspaceFrames

variable {V : Type*} [Fintype V]

/-- A finite family $\Phi : \iota \to \ell^2(V)$ is an outer frame for a subspace
$W \le \ell^2(V)$ if its orthogonal projections `W.orthogonalProjectionOnto (Φ i)` form a finite
Hilbert frame on $W$. -/
def IsOuterFrame {ι : Type*} [Fintype ι] (W : Submodule ℂ (EuclideanSpace ℂ V))
    (Φ : ι → EuclideanSpace ℂ V) : Prop :=
  FiniteFrame.IsFrame ℂ (fun i ↦ W.orthogonalProjectionOnto (Φ i))

theorem isOuterFrame_def {ι : Type*} [Fintype ι] (W : Submodule ℂ (EuclideanSpace ℂ V))
    (Φ : ι → EuclideanSpace ℂ V) :
    IsOuterFrame W Φ = FiniteFrame.IsFrame ℂ (fun i ↦ W.orthogonalProjectionOnto (Φ i)) := by rfl

/-- A finite family $\Phi : \iota \to \ell^2(V)$ is a subspace frame for $W \le \ell^2(V)$ if every
vector $\Phi_i$ lies in $W$ and $\Phi$ is an outer frame for $W$. -/
def IsSubspaceFrame {ι : Type*} [Fintype ι] (W : Submodule ℂ (EuclideanSpace ℂ V))
    (Φ : ι → EuclideanSpace ℂ V) : Prop :=
  (∀ i, Φ i ∈ W) ∧ IsOuterFrame W Φ

theorem isSubspaceFrame_def {ι : Type*} [Fintype ι] (W : Submodule ℂ (EuclideanSpace ℂ V))
    (Φ : ι → EuclideanSpace ℂ V) :
    IsSubspaceFrame W Φ = ((∀ i, Φ i ∈ W) ∧ IsOuterFrame W Φ) := by rfl

/-- Equivalence between `IsOuterFrame W Φ` and two-sided quadratic frame bounds on $W$. -/
theorem isOuterFrame_iff_bounds {ι : Type*} [Fintype ι] (W : Submodule ℂ (EuclideanSpace ℂ V))
    (Φ : ι → EuclideanSpace ℂ V) :
    IsOuterFrame W Φ ↔ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ w ∈ W,
      c₁ * ‖w‖ ^ 2 ≤ ∑ i, ‖⟪Φ i, w⟫_ℂ‖ ^ 2 ∧ ∑ i, ‖⟪Φ i, w⟫_ℂ‖ ^ 2 ≤ c₂ * ‖w‖ ^ 2 := by
  rw [isOuterFrame_def, FiniteFrame.isFrame_iff]
  refine exists_congr fun c₁ ↦ exists_congr fun c₂ ↦ ?_
  rw [FiniteFrame.hasBounds_iff, Subtype.forall]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun w hw ↦ ?_
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]; rfl

/-- In finite dimension, $\Phi$ is an outer frame for $W \le \ell^2(V)$ if and only if the
orthogonal projections `W.starProjection (Φ i)` span $W$ in $\ell^2(V)$. -/
theorem isOuterFrame_iff_span_starProjection {ι : Type*} [Fintype ι]
    (W : Submodule ℂ (EuclideanSpace ℂ V)) (Φ : ι → EuclideanSpace ℂ V) :
    IsOuterFrame W Φ ↔ Submodule.span ℂ (Set.range fun i ↦ W.starProjection (Φ i)) = W := by
  rw [isOuterFrame_def, FiniteFrame.isFrame_iff_span_range_eq_top]
  have hmap :
      (Submodule.span ℂ (Set.range fun i ↦ W.orthogonalProjectionOnto (Φ i))).map W.subtype =
        Submodule.span ℂ (Set.range fun i ↦ W.starProjection (Φ i)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  refine ⟨fun htop ↦ by rw [← hmap, htop, Submodule.map_top, Submodule.range_subtype], fun hs ↦ ?_⟩
  apply Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective
  rw [hmap, hs, Submodule.map_top, Submodule.range_subtype]

/-- In finite dimension, $\Phi$ is an outer frame for $W \le \ell^2(V)$ if and only if no nonzero
vector in $W$ is orthogonal to every $\Phi_i$. -/
theorem isOuterFrame_iff_forall_orth_eq_zero {ι : Type*} [Fintype ι]
    (W : Submodule ℂ (EuclideanSpace ℂ V)) (Φ : ι → EuclideanSpace ℂ V) :
    IsOuterFrame W Φ ↔ ∀ w ∈ W, (∀ i, ⟪Φ i, w⟫_ℂ = 0) → w = 0 := by
  rw [isOuterFrame_iff_span_starProjection]
  set S := Submodule.span ℂ (Set.range fun i ↦ W.starProjection (Φ i))
  have hSW : S ≤ W := Submodule.span_le.mpr fun _ ⟨i, h⟩ ↦ h ▸ W.starProjection_apply_mem _
  refine ⟨fun hSW_eq w hw horth ↦ inner_self_eq_zero (𝕜 := ℂ).mp ?_,
    fun horth ↦ le_antisymm hSW fun w hw ↦ ?_⟩
  · refine Submodule.span_induction (p := fun u _ ↦ ⟪u, w⟫_ℂ = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) (hSW_eq ▸ hw)
    rintro u ⟨i, rfl⟩
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw]
    exact horth i
  · let z : EuclideanSpace ℂ V := w - S.starProjection w
    have hzW : z ∈ W := W.sub_mem hw (hSW (S.starProjection_apply_mem w))
    have hzS : z ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hz0 : z = 0 := horth z hzW fun i ↦ by
      have hiz := (S.mem_orthogonal z).mp hzS _ (Submodule.subset_span ⟨i, rfl⟩)
      rwa [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hzW] at hiz
    exact sub_eq_zero.mp hz0 ▸ S.starProjection_apply_mem w

/-- When every $\Phi_i \in W$, $\Phi$ is an outer frame for $W$ if and only if $\Phi$ spans $W$. -/
theorem isOuterFrame_iff_span_eq_of_mem {ι : Type*} [Fintype ι]
    {W : Submodule ℂ (EuclideanSpace ℂ V)} {Φ : ι → EuclideanSpace ℂ V} (hΦ : ∀ i, Φ i ∈ W) :
    IsOuterFrame W Φ ↔ Submodule.span ℂ (Set.range Φ) = W := by
  rw [isOuterFrame_iff_span_starProjection, show (fun i ↦ W.starProjection (Φ i)) = Φ from
    funext fun i ↦ Submodule.starProjection_eq_self_iff.mpr (hΦ i)]

/-- In finite dimension, $\Phi$ is a subspace frame for $W \le \ell^2(V)$ if and only if
$\mathrm{span}_{\mathbb{C}}(\mathrm{range}\,\Phi) = W$. -/
theorem isSubspaceFrame_iff_span_eq {ι : Type*} [Fintype ι]
    (W : Submodule ℂ (EuclideanSpace ℂ V)) (Φ : ι → EuclideanSpace ℂ V) :
    IsSubspaceFrame W Φ ↔ Submodule.span ℂ (Set.range Φ) = W := by
  rw [isSubspaceFrame_def]
  refine ⟨fun ⟨hΦ, hout⟩ ↦ (isOuterFrame_iff_span_eq_of_mem hΦ).mp hout, fun hspan ↦ ?_⟩
  have hΦ : ∀ i, Φ i ∈ W := fun i ↦ hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  exact ⟨hΦ, (isOuterFrame_iff_span_eq_of_mem hΦ).mpr hspan⟩

/-- An outer frame for $\top \le \ell^2(V)$ is a finite frame on $\ell^2(V)$. -/
@[simp, grind =]
theorem isOuterFrame_top_iff {ι : Type*} [Fintype ι] (Φ : ι → EuclideanSpace ℂ V) :
    IsOuterFrame ⊤ Φ ↔ FiniteFrame.IsFrame ℂ Φ := by
  rw [isOuterFrame_iff_span_eq_of_mem (fun _ ↦ trivial), FiniteFrame.isFrame_iff_span_range_eq_top]

/-- A subspace frame for $\top \le \ell^2(V)$ is a finite frame on $\ell^2(V)$. -/
@[simp, grind =]
theorem isSubspaceFrame_top_iff {ι : Type*} [Fintype ι] (Φ : ι → EuclideanSpace ℂ V) :
    IsSubspaceFrame ⊤ Φ ↔ FiniteFrame.IsFrame ℂ Φ := by
  rw [isSubspaceFrame_iff_span_eq, FiniteFrame.isFrame_iff_span_range_eq_top]

/-- Unitary operators $B \in \mathrm{U}(V, \mathbb{C})$ preserve `IsOuterFrame`. -/
theorem isOuterFrame_map_toEuclideanLin_iff [DecidableEq V] {ι : Type*} [Fintype ι]
    {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ V)) (Φ : ι → EuclideanSpace ℂ V) :
    IsOuterFrame (W.map B.toEuclideanLin) (fun i ↦ B.toEuclideanLin (Φ i)) ↔ IsOuterFrame W Φ := by
  rw [isOuterFrame_iff_forall_orth_eq_zero, isOuterFrame_iff_forall_orth_eq_zero]
  constructor
  · intro h w hw horth
    have hBw : B.toEuclideanLin w = 0 := h (B.toEuclideanLin w) ⟨w, hw, rfl⟩ fun i ↦ by
      rw [inner_toEuclideanLin_of_mem_unitaryGroup hB]; exact horth i
    exact norm_eq_zero.mp (by rw [← norm_toEuclideanLin_of_mem_unitaryGroup hB, hBw, norm_zero])
  · rintro h _ ⟨w, hw, rfl⟩ horth
    rw [h w hw fun i ↦ by rw [← inner_toEuclideanLin_of_mem_unitaryGroup hB]; exact horth i,
      map_zero]

/-- Unitary operators $B \in \mathrm{U}(V, \mathbb{C})$ preserve `IsSubspaceFrame`. -/
theorem isSubspaceFrame_map_toEuclideanLin_iff [DecidableEq V] {ι : Type*} [Fintype ι]
    {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ V)) (Φ : ι → EuclideanSpace ℂ V) :
    IsSubspaceFrame (W.map B.toEuclideanLin) (fun i ↦ B.toEuclideanLin (Φ i)) ↔
      IsSubspaceFrame W Φ := by
  rw [isSubspaceFrame_iff_span_eq, isSubspaceFrame_iff_span_eq]
  have hinj : Function.Injective B.toEuclideanLin := fun x y hxy ↦ by
    have hsub : B.toEuclideanLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (by rw [← norm_toEuclideanLin_of_mem_unitaryGroup hB, hsub, norm_zero]))
  have hmap : (Submodule.span ℂ (Set.range Φ)).map B.toEuclideanLin =
      Submodule.span ℂ (Set.range fun i ↦ B.toEuclideanLin (Φ i)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [← hmap]
  exact ⟨fun h ↦ Submodule.map_injective_of_injective hinj h, congr_arg _⟩

end SubspaceFrames

/-! ## Block-Diagonal Krylov Frame Characterization -/

section BlockDiagonalKrylovFrame

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

private lemma coordBlockProj_pow_diagonal_apply (eig : Fin n → ℂ) (block : V → Fin n)
    (j : Fin n) (l : ℕ) (b : EuclideanSpace ℂ V) :
    (coordBlockProj block j).toEuclideanLin
        (((Matrix.diagonal (fun v ↦ eig (block v))) ^ l).toEuclideanLin b) =
      (eig j ^ l) • (coordBlockProj block j).toEuclideanLin b := by
  set D : Matrix V V ℂ := Matrix.diagonal (fun v ↦ eig (block v))
  have hcomm : coordBlockProj block j * D ^ l = D ^ l * coordBlockProj block j := by
    rw [coordBlockProj_def, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext v; exact mul_comm _ _
  change ((coordBlockProj block j).toEuclideanLin ∘ₗ (D ^ l).toEuclideanLin) b = _
  rw [← Matrix.toLpLin_mul_same 2, hcomm, diagonal_pow_mul_coordBlockProj, map_smul,
    LinearMap.smul_apply]

/-- For a block-diagonal matrix $D = \mathrm{diag}(\lambda_{\mathrm{block}(v)})$ with distinct
complex block eigenvalues and vectors $\{b_i\}_{i \in \Omega}$ supported on the first $k$ coordinate
blocks, the truncated Krylov family $\{D^l b_i \mid i \in \Omega,\, 0 \le l < r_i\}$ is a subspace
frame for the coordinate Paley-Wiener subspace if and only if $\{P_j b_i \mid i \in \Omega\}$ is a
subspace frame for $P_j(\ell^2(V))$ for every $j < k$. -/
theorem krylov_frame_coordPWProj_iff_block_proj_frame {eig : Fin n → ℂ}
    (heig : Function.Injective eig) (block : V → Fin n) (k : ℕ)
    {b : V → EuclideanSpace ℂ V} {Ω : Finset V}
    (hb : ∀ i ∈ Ω, b i ∈ LinearMap.range (coordPWProj block k).toEuclideanLin) :
    IsSubspaceFrame (LinearMap.range (coordPWProj block k).toEuclideanLin)
        (fun p : (Σ i : Ω, Fin (annihilatorDeg
            (Matrix.diagonal (fun v ↦ eig (block v))) (b i.1))) ↦
          ((Matrix.diagonal (fun v ↦ eig (block v))) ^ (p.2 : ℕ)).toEuclideanLin (b p.1.1)) ↔
      ∀ j : Fin n, j.val < k →
        IsSubspaceFrame (LinearMap.range (coordBlockProj block j).toEuclideanLin)
          (fun i : Ω ↦ (coordBlockProj block j).toEuclideanLin (b i.1)) := by
  set D : Matrix V V ℂ := Matrix.diagonal (fun v ↦ eig (block v))
  set Wk : Submodule ℂ (EuclideanSpace ℂ V) := LinearMap.range (coordPWProj block k).toEuclideanLin
  let Φ : (Σ i : Ω, Fin (annihilatorDeg D (b i.1))) → EuclideanSpace ℂ V :=
    fun p ↦ (D ^ (p.2 : ℕ)).toEuclideanLin (b p.1.1)
  rw [isSubspaceFrame_iff_span_eq]
  constructor
  · intro hspan j hj
    rw [isSubspaceFrame_iff_span_eq]
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, h⟩ ↦ h ▸ ⟨b i.1, rfl⟩) ?_
    rintro y ⟨u, rfl⟩
    have hy_idem : (coordBlockProj block j).toEuclideanLin
        ((coordBlockProj block j).toEuclideanLin u) =
          (coordBlockProj block j).toEuclideanLin u := by
      change ((coordBlockProj block j).toEuclideanLin ∘ₗ
        (coordBlockProj block j).toEuclideanLin) u = _
      rw [← Matrix.toLpLin_mul_same 2, coordBlockProj_mul_self]
    have hy_Wk : (coordBlockProj block j).toEuclideanLin u ∈ Wk := by
      refine ⟨(coordBlockProj block j).toEuclideanLin u, ?_⟩
      change ((coordPWProj block k).toEuclideanLin ∘ₗ (coordBlockProj block j).toEuclideanLin) u = _
      rw [← Matrix.toLpLin_mul_same 2, coordPWProj_mul_coordBlockProj block hj]
    rw [← hspan] at hy_Wk
    rw [← hy_idem]
    refine Submodule.span_induction
      (p := fun z _ ↦ (coordBlockProj block j).toEuclideanLin z ∈
        Submodule.span ℂ (Set.range fun i : Ω ↦ (coordBlockProj block j).toEuclideanLin (b i.1)))
      ?_ (by simp)
      (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by rw [map_add]; exact add_mem hx₁ hx₂)
      (fun c x₁ _ hx₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx₁) hy_Wk
    rintro z ⟨⟨i, l⟩, rfl⟩; dsimp only [Φ]
    rw [coordBlockProj_pow_diagonal_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hblocks
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨⟨i, l⟩, rfl⟩; dsimp only [Φ]
      rcases hb i.1 i.2 with ⟨u, hu⟩
      have hcomm : coordPWProj block k * D ^ (l : ℕ) = D ^ (l : ℕ) * coordPWProj block k := by
        rw [coordPWProj_def, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
        congr 1; ext v; exact mul_comm _ _
      refine ⟨(D ^ (l : ℕ)).toEuclideanLin u, ?_⟩
      change ((coordPWProj block k).toEuclideanLin ∘ₗ (D ^ (l : ℕ)).toEuclideanLin) u = _
      rw [← Matrix.toLpLin_mul_same 2, hcomm, Matrix.toLpLin_mul_same 2, LinearMap.comp_apply, hu]
    · rintro w ⟨u, rfl⟩
      have hw_idem : (coordPWProj block k).toEuclideanLin ((coordPWProj block k).toEuclideanLin u) =
          (coordPWProj block k).toEuclideanLin u := by
        change ((coordPWProj block k).toEuclideanLin ∘ₗ (coordPWProj block k).toEuclideanLin) u = _
        rw [← Matrix.toLpLin_mul_same 2, coordPWProj_mul_self]
      set y := (coordPWProj block k).toEuclideanLin u
      rw [← hw_idem, coordPWProj_eq_sum_coordBlockProj, map_sum, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun j hj ↦ ?_
      have hj_frame := (isSubspaceFrame_iff_span_eq _ _).mp (hblocks j (Finset.mem_filter.mp hj).2)
      have hj_mem : (coordBlockProj block j).toEuclideanLin y ∈
          LinearMap.range (coordBlockProj block j).toEuclideanLin := ⟨y, rfl⟩
      rw [← hj_frame] at hj_mem
      refine Submodule.span_induction (p := fun z _ ↦ z ∈ Submodule.span ℂ (Set.range Φ))
        ?_ (zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun c _ _ hz ↦ Submodule.smul_mem _ c hz) hj_mem
      rintro z ⟨i, rfl⟩
      have hbi_mem : (coordBlockProj block j).toEuclideanLin (b i.1) ∈ Submodule.span ℂ
          (Set.range fun j' : Fin n ↦ (coordBlockProj block j').toEuclideanLin (b i.1)) :=
        Submodule.subset_span ⟨j, rfl⟩
      rw [← span_krylov_diagonal_eq_span_coordBlockProj heig block (b i.1)] at hbi_mem
      refine Submodule.span_induction (p := fun z _ ↦ z ∈ Submodule.span ℂ (Set.range Φ))
        ?_ (zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun c _ _ hz ↦ Submodule.smul_mem _ c hz) hbi_mem
      rintro z ⟨l, rfl⟩
      exact Submodule.subset_span ⟨⟨i, l⟩, rfl⟩

/-- Block-diagonal Krylov frame theorem on $\ell^2(V)$: for
$D = \mathrm{diag}(\lambda_{\mathrm{block}(v)})$ with distinct complex block eigenvalues
$\lambda_j$, the truncated Krylov family $\{D^l b_i \mid i \in \Omega,\, 0 \le l < r_i\}$ is a frame
of $\ell^2(V)$ if and only if $\{P_j b_i \mid i \in \Omega\}$ is a subspace frame for
$P_j(\ell^2(V))$ for every $j \in \mathrm{Fin}\,n$. -/
theorem krylov_frame_iff_block_proj_frame {eig : Fin n → ℂ}
    (heig : Function.Injective eig) (block : V → Fin n)
    (b : V → EuclideanSpace ℂ V) (Ω : Finset V) :
    FiniteFrame.IsFrame ℂ
        (fun p : (Σ i : Ω, Fin (annihilatorDeg
            (Matrix.diagonal (fun v ↦ eig (block v))) (b i.1))) ↦
          ((Matrix.diagonal (fun v ↦ eig (block v))) ^ (p.2 : ℕ)).toEuclideanLin (b p.1.1)) ↔
      ∀ j : Fin n,
        IsSubspaceFrame (LinearMap.range (coordBlockProj block j).toEuclideanLin)
          (fun i : Ω ↦ (coordBlockProj block j).toEuclideanLin (b i.1)) := by
  have hproj_n : coordPWProj block n = 1 := by
    ext v₁ v₂; by_cases hv : v₁ = v₂
    · subst hv; simp [(block v₁).isLt]
    · simp [hv]
  have hrange_top : LinearMap.range (coordPWProj block n).toEuclideanLin = ⊤ := by
    rw [hproj_n]; ext x; simp
  have hb : ∀ i ∈ Ω, b i ∈ LinearMap.range (coordPWProj block n).toEuclideanLin := by
    rw [hrange_top]; exact fun _ _ ↦ trivial
  have h := krylov_frame_coordPWProj_iff_block_proj_frame heig block n hb
  rw [hrange_top, isSubspaceFrame_top_iff] at h
  exact h.trans ⟨fun hall j ↦ hall j j.isLt, fun hall j _ ↦ hall j⟩

end BlockDiagonalKrylovFrame

end Papers.arxiv_2411_12670
