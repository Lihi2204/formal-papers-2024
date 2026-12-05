module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Clifford geometric
   algebra: Real and complex spinor data tables", arXiv:2412.14677 (v1),
   https://arxiv.org/abs/2412.14677. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Complex.Module
public import Papers.arxiv_2412_14677.SpinorNorms

/-!
# Unified Spinor Matrix Representation, Corner, and Trace-Norm Engine

This module provides reusable, canonical representation-theoretic theorems on `RealCl p q`,
`ComplexCl p q`, and `Matrix (Fin d) (Fin d) D` ($D \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$)
that power both the general spinor-norm / matrix-trace equivalence (Section IV.B) and the explicit
real and complex spinor data tables (Sections IV and V) of A. Acus and A. Dargys,
`arXiv:2412.14677v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_14677.realBlade_pair`, `Papers.arxiv_2412_14677.realBlade_triple`,
  `Papers.arxiv_2412_14677.realBlade_quad` (and complex counterparts): canonical factorization of
  sorted multi-index basis blades into products of vector generators.
* `Papers.arxiv_2412_14677.colMat`, `Papers.arxiv_2412_14677.monoMat_mul_colMat`,
  `Papers.arxiv_2412_14677.star_mul_self_quat`, `Papers.arxiv_2412_14677.star_mul_self_complex`,
  `Papers.arxiv_2412_14677.finrank_quaternion_real`, and
  `Papers.arxiv_2412_14677.finrank_matrix_over`: matrices supported in a single spinor column,
  fast $O(d)$ left action of row-monomial matrices, and division-ring norm/dimension identities.
* `Papers.arxiv_2412_14677.realClLiftAlgHom` and `Papers.arxiv_2412_14677.complexClLiftAlgHom`:
  universal lifts of Clifford generator families to $\mathbb{R}$- and $\mathbb{C}$-algebras.
* `Papers.arxiv_2412_14677.realClLift_realDagger` and
  `Papers.arxiv_2412_14677.complexClLift_complexDagger`: Hermitian adjoint equivariance
  $\rho(\Psi^\dagger) = \rho(\Psi)^H$.
* `Papers.arxiv_2412_14677.realClAlgEquivOfColSpan`,
  `Papers.arxiv_2412_14677.realClProdAlgEquivOfColSpan`,
  `Papers.arxiv_2412_14677.complexClAlgEquivOfColSpan`, and
  `Papers.arxiv_2412_14677.complexClProdAlgEquivOfColSpan`: upgrades generator lifts to full
  algebra isomorphisms onto $M_d(D)$ or $M_d(D) \times M_d(D)$ once the spinor column is spanned.
* `Papers.arxiv_2412_14677.realSpinorNormSq_eq_two_inv_pow_mul_trace` and
  `Papers.arxiv_2412_14677.complexSpinorNormSq_eq_two_inv_pow_mul_trace`: Section IV.B matrix
  trace theorem $\|\Psi\|^2 = 2^{-k} \mathrm{Tr}(\hat{\Psi}^\dagger \hat{\Psi})$.

## Source correspondence

* `AlgebraicSpinors.tex` Section III (`\label{realGAspinors}`, lines 376–415): construction of
  primitive idempotents, corner division rings, column-supported spinor matrices, and norms.
* `AlgebraicSpinors.tex` Section IV.B (`\label{spinorNorm}`, lines 622–625): equivalence between
  the multivector Hermitian norm $\langle\Psi^\dagger\Psi\rangle_0$ and the matrix trace norm
  $2^{-k}\mathrm{Tr}(\hat{\Psi}^\dagger\hat{\Psi})$.
* `AlgebraicSpinors.tex` Section V.B (lines 643–651): two-block diagonal matrix representations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate Quaternion symmDiff TensorProduct

/-! ### Canonical blade product unrolling for multi-indices of length 2, 3, and 4 -/

/-- Appending a strictly largest index $m$ on the right multiplies `realBlade p q s` by
`realGen p q m`. -/
theorem realBlade_insert_of_lt {p q : ℕ} {s : Finset (Fin (p + q))} {m : Fin (p + q)}
    (hm : ∀ a ∈ s, a < m) :
    realBlade p q (insert m s) = realBlade p q s * realGen p q m := by
  have hm_not : m ∉ s := fun hms ↦ lt_irrefl m (hm m hms)
  have hsymm : s ∆ ({m} : Finset (Fin (p + q))) = insert m s := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (⟨hxs, _⟩ | ⟨rfl, _⟩)
      · exact Or.inr hxs
      · exact Or.inl rfl
    · rintro (rfl | hxs)
      · exact Or.inr ⟨rfl, hm_not⟩
      · exact Or.inl ⟨hxs, fun hxm ↦ hm_not (hxm ▸ hxs)⟩
  have hinter : s ∩ ({m} : Finset (Fin (p + q))) = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro hxs rfl
    exact hm_not hxs
  have hinv : (∑ i ∈ s, (({m} : Finset (Fin (p + q))).filter (· < i)).card) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ Finset.card_eq_zero.mpr ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    exact not_lt_of_gt (hm a ha)
  rw [← realBlade_singleton, realBlade_mul_realBlade, hsymm, bladeMulSign_def, hinter, hinv]
  simp

/-- Canonical 2-blade factorization $\mathbf{e}_{\{i,j\}} = \mathbf{e}_i \mathbf{e}_j$ for
$i < j$. -/
theorem realBlade_pair {p q : ℕ} {i j : Fin (p + q)} (hij : i < j) :
    realBlade p q {i, j} = realGen p q i * realGen p q j := by
  have hset : ({i, j} : Finset (Fin (p + q))) = insert j {i} := by ext x; simp [or_comm]
  rw [hset, realBlade_insert_of_lt (by simpa using hij), realBlade_singleton]

/-- Canonical 3-blade factorization
$\mathbf{e}_{\{i,j,k\}} = \mathbf{e}_i \mathbf{e}_j \mathbf{e}_k$ for $i < j < k$. -/
theorem realBlade_triple {p q : ℕ} {i j k : Fin (p + q)} (hij : i < j) (hjk : j < k) :
    realBlade p q {i, j, k} = realGen p q i * realGen p q j * realGen p q k := by
  have hset : ({i, j, k} : Finset (Fin (p + q))) = insert k {i, j} := by
    ext x; simp [or_comm, or_left_comm]
  rw [hset, realBlade_insert_of_lt, realBlade_pair hij]
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · exact lt_trans hij hjk
  · rw [Finset.mem_singleton.mp ha']
    exact hjk

/-- Canonical 4-blade factorization
$\mathbf{e}_{\{i,j,k,l\}} = \mathbf{e}_i \mathbf{e}_j \mathbf{e}_k \mathbf{e}_l$ for
$i < j < k < l$. -/
theorem realBlade_quad {p q : ℕ} {i j k l : Fin (p + q)} (hij : i < j) (hjk : j < k)
    (hkl : k < l) :
    realBlade p q {i, j, k, l} =
      realGen p q i * realGen p q j * realGen p q k * realGen p q l := by
  have hset : ({i, j, k, l} : Finset (Fin (p + q))) = insert l {i, j, k} := by
    ext x; simp [or_comm, or_left_comm]
  rw [hset, realBlade_insert_of_lt, realBlade_triple hij hjk]
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha1
  · exact lt_trans (lt_trans hij hjk) hkl
  · rcases Finset.mem_insert.mp ha1 with rfl | ha2
    · exact lt_trans hjk hkl
    · rw [Finset.mem_singleton.mp ha2]
      exact hkl

/-- Complex 2-blade factorization $\mathbf{e}_{\{i,j\}} = \mathbf{e}_i \mathbf{e}_j$ for
$i < j$. -/
theorem complexBlade_pair {p q : ℕ} {i j : Fin (p + q)} (hij : i < j) :
    complexBlade p q {i, j} = complexGen p q i * complexGen p q j := by
  rw [← ofBaseChangeAux_realBlade, realBlade_pair hij, map_mul, ofBaseChangeAux_realGen,
    ofBaseChangeAux_realGen]

/-- Complex 3-blade factorization $\mathbf{e}_{\{i,j,k\}} = \mathbf{e}_i \mathbf{e}_j \mathbf{e}_k$
for $i < j < k$. -/
theorem complexBlade_triple {p q : ℕ} {i j k : Fin (p + q)} (hij : i < j) (hjk : j < k) :
    complexBlade p q {i, j, k} = complexGen p q i * complexGen p q j * complexGen p q k := by
  rw [← ofBaseChangeAux_realBlade, realBlade_triple hij hjk, map_mul, map_mul,
    ofBaseChangeAux_realGen, ofBaseChangeAux_realGen, ofBaseChangeAux_realGen]

/-- Complex 4-blade factorization
$\mathbf{e}_{\{i,j,k,l\}} = \mathbf{e}_i \mathbf{e}_j \mathbf{e}_k \mathbf{e}_l$ for
$i < j < k < l$. -/
theorem complexBlade_quad {p q : ℕ} {i j k l : Fin (p + q)} (hij : i < j) (hjk : j < k)
    (hkl : k < l) :
    complexBlade p q {i, j, k, l} =
      complexGen p q i * complexGen p q j * complexGen p q k * complexGen p q l := by
  rw [← ofBaseChangeAux_realBlade, realBlade_quad hij hjk hkl, map_mul, map_mul, map_mul,
    ofBaseChangeAux_realGen, ofBaseChangeAux_realGen, ofBaseChangeAux_realGen,
    ofBaseChangeAux_realGen]

/-! ### Column-supported spinor matrices (`colMat`) and division-ring norm helpers -/

/-- A $d \times d$ matrix supported strictly in column `j`, with column vector `v : Fin d → K`. -/
def colMat {d : ℕ} {K : Type*} [Zero K] (j : Fin d) (v : Fin d → K) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun r s ↦ if s = j then v r else 0

theorem colMat_def {d : ℕ} {K : Type*} [Zero K] (j : Fin d) (v : Fin d → K) :
    colMat j v = Matrix.of fun r s ↦ if s = j then v r else 0 := by
  rfl

@[simp]
theorem colMat_apply {d : ℕ} {K : Type*} [Zero K] (j : Fin d) (v : Fin d → K) (r s : Fin d) :
    colMat j v r s = if s = j then v r else 0 := by
  rfl

@[simp]
theorem colMat_zero {d : ℕ} {K : Type*} [Zero K] (j : Fin d) :
    colMat j (0 : Fin d → K) = 0 := by
  ext r s; simp

theorem colMat_add {d : ℕ} {K : Type*} [AddZeroClass K] (j : Fin d) (u v : Fin d → K) :
    colMat j u + colMat j v = colMat j (u + v) := by
  ext r s
  simp only [Matrix.add_apply, colMat_apply, Pi.add_apply]
  split_ifs <;> simp

theorem colMat_neg {d : ℕ} {K : Type*} [AddGroup K] (j : Fin d) (v : Fin d → K) :
    -colMat j v = colMat j (-v) := by
  ext r s
  simp only [Matrix.neg_apply, colMat_apply, Pi.neg_apply]
  split_ifs <;> simp

theorem colMat_sub {d : ℕ} {K : Type*} [AddGroup K] (j : Fin d) (u v : Fin d → K) :
    colMat j u - colMat j v = colMat j (u - v) := by
  ext r s
  simp only [Matrix.sub_apply, colMat_apply, Pi.sub_apply]
  split_ifs <;> simp

theorem smul_colMat {d : ℕ} {R K : Type*} [Zero K] [SMulZeroClass R K] (a : R) (j : Fin d)
    (v : Fin d → K) :
    a • colMat j v = colMat j (a • v) := by
  ext r s
  simp only [Matrix.smul_apply, colMat_apply, Pi.smul_apply]
  split_ifs <;> simp

/-- Every elementary matrix unit `matE i j` is `colMat j (Pi.single i 1)`. -/
theorem matE_eq_colMat {d : ℕ} {K : Type*} [Zero K] [One K] (i j : Fin d) :
    (matE i j : Matrix (Fin d) (Fin d) K) = colMat j (Pi.single i 1) := by
  ext r s
  simp only [matE_apply, colMat_apply, Pi.single_apply]
  by_cases hs : s = j
  · subst hs; simp [eq_comm]
  · simp [hs, Ne.symm hs]

/-- Fast $O(d)$ left multiplication of a row-monomial matrix on a column-supported matrix. -/
@[simp]
theorem monoMat_mul_colMat {d : ℕ} {K : Type*} [NonUnitalNonAssocSemiring K]
    (σ : Fin d → Fin d) (c : Fin d → K) (j : Fin d) (v : Fin d → K) :
    monoMat σ c * colMat j v = colMat j (fun r ↦ c r * v (σ r)) := by
  ext r s
  rw [Matrix.mul_apply, colMat_apply, Finset.sum_eq_single (σ r)]
  · by_cases hs : s = j
    · subst hs; simp
    · simp [hs]
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `colMat j` is injective on column vectors. -/
theorem colMat_injective {d : ℕ} {K : Type*} [Zero K] (j : Fin d) :
    Function.Injective (colMat j : (Fin d → K) → Matrix (Fin d) (Fin d) K) := by
  intro u v h
  ext r
  simpa using congrFun (congrFun h r) j

/-- Gram product `(colMat j v)ᴴ * colMat j v` concentrates at entry `(j, j)` with value
`∑ r, star (v r) * v r`. -/
theorem conjTranspose_colMat_mul_colMat {d : ℕ} {K : Type*} [Semiring K] [StarRing K]
    (j : Fin d) (v : Fin d → K) :
    (colMat j v)ᴴ * colMat j v = Matrix.single j j (∑ r : Fin d, star (v r) * v r) := by
  ext r s
  rw [Matrix.mul_apply, Matrix.single_apply]
  by_cases hrs : j = r ∧ j = s
  · rcases hrs with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrs]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, colMat_apply]
    by_cases hrj : r = j
    · have hsj : s ≠ j := fun hs ↦ hrs ⟨hrj.symm, hs.symm⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrj h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hsj, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrj, star_zero, zero_mul]

/-- Quaternion norm-square identity $\bar{q} q = q_0^2 + q_1^2 + q_2^2 + q_3^2$ in $\mathbb{H}$. -/
theorem star_mul_self_quat (q : ℍ[ℝ]) :
    star q * q = algebraMap ℝ ℍ[ℝ] (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
  rw [Algebra.algebraMap_eq_smul_one]
  ext <;> simp [pow_two] <;> ring

/-- Complex norm-square identity $\bar{z} z = (\mathrm{Re}\,z)^2 + (\mathrm{Im}\,z)^2$ in
$\mathbb{C}$. -/
theorem star_mul_self_complex (z : ℂ) :
    star z * z = algebraMap ℝ ℂ (z.re ^ 2 + z.im ^ 2) := by
  apply Complex.ext <;> simp [pow_two]; ring

/-- Real vector-space dimension of $\mathbb{H}$ is $4$. -/
@[simp]
theorem finrank_quaternion_real : Module.finrank ℝ ℍ[ℝ] = 4 := by
  let e : ℍ[ℝ] ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun q := ![q.re, q.imI, q.imJ, q.imK]
      map_add' p q := by ext i; fin_cases i <;> simp
      map_smul' r q := by ext i; fin_cases i <;> simp
      invFun v := ⟨v 0, v 1, v 2, v 3⟩
      left_inv q := by ext <;> simp
      right_inv v := by ext i; fin_cases i <;> simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_fin]

/-- Dimension of `Matrix (Fin m) (Fin n) D` over a division ring `R`. -/
theorem finrank_matrix_over (R D : Type*) [DivisionRing R] [AddCommGroup D] [Module R D]
    [Module.Finite R D] (m n : ℕ) :
    Module.finrank R (Matrix (Fin m) (Fin n) D) = m * n * Module.finrank R D := by
  change Module.finrank R (Fin m → Fin n → D) = _
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [Nat.mul_assoc]

/-! ### Universal Clifford generator lifts and Hermitian adjoint equivariance -/

private lemma sum_offDiag_eq_zero_of_anticomm {n : ℕ} {R A : Type*} [CommRing R]
    [Invertible (2 : R)] [Ring A] [Algebra R A] (v : Fin n → R) (G : Fin n → A)
    (hanti : ∀ i j : Fin n, i < j → G i * G j + G j * G i = 0) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (v i * v j) • (G i * G j) = 0 := by
  have hsymm : ∀ i j : Fin n, i ≠ j → G i * G j + G j * G i = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hanti i j hlt
    · rw [add_comm]; exact hanti j i hgt
  have h2 : (2 : R) • (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (v i * v j) • (G i * G j)) = 0 := by
    have hto_ite : ∀ F : Fin n → Fin n → A,
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j) =
          ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else F i j := by
      intro F
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)]
    have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (v i * v j) • (G i * G j)) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (v i * v j) • (G j * G i) := by
      rw [hto_ite, Finset.sum_comm, hto_ite]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij, mul_comm]
    rw [two_smul]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← smul_add, hsymm i j (Finset.ne_of_mem_erase hj).symm, smul_zero]
  have hinv := congrArg ((⅟(2 : R)) • ·) h2
  simpa [smul_smul] using hinv

/-- Lift a family of $p + q$ elements `G i` in an $\mathbb{R}$-algebra `A` satisfying
$G_i^2 = w_i \cdot 1$ and $G_i G_j + G_j G_i = 0$ ($i < j$) to an $\mathbb{R}$-algebra
homomorphism `RealCl p q →ₐ[ℝ] A`. -/
noncomputable def realClLiftAlgHom {p q : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (G : Fin (p + q) → A)
    (hsq : ∀ i, G i * G i = algebraMap ℝ A (TauCeti.realCliffordWeight p q i))
    (hanti : ∀ i j, i < j → G i * G j + G j * G i = 0) :
    RealCl p q →ₐ[ℝ] A :=
  CliffordAlgebra.lift (TauCeti.realCliffordForm p q)
    ⟨∑ i : Fin (p + q), (LinearMap.proj i).smulRight (G i), fun v ↦ by
      have happ : (∑ i : Fin (p + q),
          (LinearMap.proj i : (Fin (p + q) → ℝ) →ₗ[ℝ] ℝ).smulRight (G i)) v =
          ∑ i : Fin (p + q), v i • G i := by
        simp
      rw [happ, Finset.sum_mul, TauCeti.realCliffordForm_apply, map_sum]
      simp_rw [Finset.mul_sum, smul_mul_smul_comm]
      have hsplit2 : (∑ i : Fin (p + q), ∑ j : Fin (p + q), (v i * v j) • (G i * G j)) =
          (∑ i : Fin (p + q), (v i * v i) • (G i * G i)) +
            ∑ i : Fin (p + q), ∑ j ∈ Finset.univ.erase i, (v i * v j) • (G i * G j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      let _ : Invertible (2 : ℝ) := invertibleOfNonzero (two_ne_zero' ℝ)
      rw [hsplit2, sum_offDiag_eq_zero_of_anticomm v G hanti, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsq i, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
        mul_comm]⟩

@[simp]
theorem realClLiftAlgHom_gen {p q : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (G : Fin (p + q) → A)
    (hsq : ∀ i, G i * G i = algebraMap ℝ A (TauCeti.realCliffordWeight p q i))
    (hanti : ∀ i j, i < j → G i * G j + G j * G i = 0) (i : Fin (p + q)) :
    realClLiftAlgHom G hsq hanti (realGen p q i) = G i := by
  rw [realClLiftAlgHom, realGen_def, CliffordAlgebra.lift_ι_apply]
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbi, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Lift a family of $p + q$ elements `G i` in a $\mathbb{C}$-algebra `A` satisfying
$G_i^2 = w_i \cdot 1$ and $G_i G_j + G_j G_i = 0$ ($i < j$) to a $\mathbb{C}$-algebra
homomorphism `ComplexCl p q →ₐ[ℂ] A`. -/
noncomputable def complexClLiftAlgHom {p q : ℕ} {A : Type*} [Ring A] [Algebra ℝ A] [Algebra ℂ A]
    [IsScalarTower ℝ ℂ A] (G : Fin (p + q) → A)
    (hsq : ∀ i, G i * G i = algebraMap ℂ A (TauCeti.realCliffordWeight p q i : ℂ))
    (hanti : ∀ i j, i < j → G i * G j + G j * G i = 0) :
    ComplexCl p q →ₐ[ℂ] A :=
  have hsqR : ∀ i, G i * G i = algebraMap ℝ A (TauCeti.realCliffordWeight p q i) := fun i ↦ by
    rw [hsq i]
    change algebraMap ℂ A (algebraMap ℝ ℂ (TauCeti.realCliffordWeight p q i)) = _
    rw [← IsScalarTower.algebraMap_apply]
  (Algebra.TensorProduct.lift (Algebra.ofId ℂ A) (realClLiftAlgHom G hsqR hanti)
    (fun z y ↦ show Commute (Algebra.ofId ℂ A z) _ from Algebra.commutes z _)).comp
    (CliffordAlgebra.toBaseChange ℂ (TauCeti.realCliffordForm p q))

@[simp]
theorem complexClLiftAlgHom_gen {p q : ℕ} {A : Type*} [Ring A] [Algebra ℝ A] [Algebra ℂ A]
    [IsScalarTower ℝ ℂ A] (G : Fin (p + q) → A)
    (hsq : ∀ i, G i * G i = algebraMap ℂ A (TauCeti.realCliffordWeight p q i : ℂ))
    (hanti : ∀ i j, i < j → G i * G j + G j * G i = 0) (i : Fin (p + q)) :
    complexClLiftAlgHom G hsq hanti (complexGen p q i) = G i := by
  rw [← ofBaseChangeAux_realGen, complexClLiftAlgHom, AlgHom.comp_apply,
    CliffordAlgebra.toBaseChange_ofBaseChangeAux, Algebra.TensorProduct.lift_tmul, map_one,
    one_mul, realClLiftAlgHom_gen]

/-- Any $\mathbb{R}$-algebra map `ρ : RealCl p q →ₐ[ℝ] Matrix n n D` sending positive generators to
Hermitian matrices and negative generators to skew-Hermitian matrices intertwines `realDagger` with
`conjTranspose`. -/
theorem realClLift_realDagger {p q : ℕ} {n D : Type*} [Fintype n] [DecidableEq n] [Ring D]
    [StarRing D] [Algebra ℝ D] [StarModule ℝ D] (ρ : RealCl p q →ₐ[ℝ] Matrix n n D)
    (hadj : ∀ i : Fin (p + q),
      (ρ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ (realGen p q i))
    (x : RealCl p q) :
    ρ (realDagger p q x) = (ρ x)ᴴ := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [realDagger_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
  | ι v =>
    rw [← (Pi.basisFun ℝ (Fin (p + q))).sum_repr v]
    simp only [map_sum, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul, Matrix.conjTranspose_smul, star_trivial, Pi.basisFun_apply,
      ← realGen_def, realDagger_gen, hadj i]
  | add y z hy hz =>
    rw [map_add, map_add, map_add, Matrix.conjTranspose_add, hy, hz]
  | mul y z hy hz =>
    rw [realDagger_mul, map_mul, map_mul, Matrix.conjTranspose_mul, hy, hz]

/-- Complex counterpart of `realClLift_realDagger`: `ρ (complexDagger p q x) = (ρ x)ᴴ` whenever
`(ρ (complexGen p q i))ᴴ = w_i • ρ (complexGen p q i)`. -/
theorem complexClLift_complexDagger {p q : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix n n ℂ)
    (hadj : ∀ i : Fin (p + q),
      (ρ (complexGen p q i))ᴴ = (TauCeti.realCliffordWeight p q i : ℂ) • ρ (complexGen p q i))
    (x : ComplexCl p q) :
    ρ (complexDagger p q x) = (ρ x)ᴴ := by
  have hsum_dag : ∀ s : Finset (Finset (Fin (p + q))),
      complexDagger p q (∑ t ∈ s, (complexBasis p q).repr x t • complexBasis p q t) =
        ∑ t ∈ s, conj ((complexBasis p q).repr x t) • complexDagger p q (complexBasis p q t) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [complexDagger_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, complexDagger_add, complexDagger_smul, ih]
  conv_lhs => rw [← (complexBasis p q).sum_repr x]
  conv_rhs => rw [← (complexBasis p q).sum_repr x]
  rw [hsum_dag, map_sum, map_sum, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul, Matrix.conjTranspose_smul, Complex.star_def]
  congr 1
  rw [complexBasis_apply]
  rw [complexBlade_def,
    CliffordAlgebra.basis_eq_prod_map_sort (isOrtho_associated_baseChange_realCliffordForm p q)]
  set l := s.sort
  induction l with
  | nil => simp [Matrix.conjTranspose_one]
  | cons a as ihas =>
    simp only [List.map_cons, List.prod_cons, Module.Basis.baseChange_apply, Pi.basisFun_apply]
    rw [← complexGen_def, complexDagger_mul, map_mul, map_mul, Matrix.conjTranspose_mul,
      complexDagger_gen, map_smul, hadj a, ihas]

/-! ### Upgrading column-spanning Clifford lifts to `AlgEquiv` -/

private lemma matrix_eq_sum_single {d : ℕ} {D : Type*} [AddCommMonoid D]
    (M : Matrix (Fin d) (Fin d) D) :
    M = ∑ r : Fin d, ∑ c : Fin d, Matrix.single r c (M r c) := by
  ext u w
  rw [Matrix.sum_apply, Finset.sum_eq_single u]
  · rw [Matrix.sum_apply, Finset.sum_eq_single w]
    · simp
    · intro k _ hkw
      rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hkw]
    · intro hw; exact absurd (Finset.mem_univ w) hw
  · intro k _ hku
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hku]
  · intro hu; exact absurd (Finset.mem_univ u) hu

private lemma colMat_single_eq {d : ℕ} {D : Type*} [Zero D] (j r₀ : Fin d) (b : D) :
    colMat j (Pi.single r₀ b) = Matrix.single r₀ j b := by
  ext u w
  simp only [colMat_apply, Pi.single_apply, Matrix.single_apply]
  by_cases hw : w = j
  · subst hw; simp [eq_comm]
  · simp [hw, Ne.symm hw]

private lemma surjective_of_colSpan_and_adj {R A D : Type*} {d : ℕ} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring D] [StarRing D] [Algebra R D] (j : Fin d)
    (ρ : A →ₐ[R] Matrix (Fin d) (Fin d) D) (dag : A → A)
    (hdag : ∀ x, ρ (dag x) = (ρ x)ᴴ)
    (hcol : ∀ v : Fin d → D, ∃ x : A, ρ x = colMat j v) :
    Function.Surjective ρ.toLinearMap := by
  intro M
  change M ∈ LinearMap.range ρ.toLinearMap
  have hsingle : ∀ (r c : Fin d) (a : D),
      Matrix.single r c a ∈ LinearMap.range ρ.toLinearMap := by
    intro r c a
    obtain ⟨x, hx⟩ := hcol (Pi.single r a)
    obtain ⟨y, hy⟩ := hcol (Pi.single c 1)
    refine ⟨x * dag y, ?_⟩
    change ρ (x * dag y) = _
    rw [map_mul, hdag, hx, hy, colMat_single_eq, colMat_single_eq, Matrix.conjTranspose_single,
      star_one, Matrix.single_mul_single_same, mul_one]
  rw [matrix_eq_sum_single M]
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.sum_mem _ fun c _ ↦ hsingle r c (M r c)

private lemma surjective_prod_of_colSpan_and_adj {R A D : Type*} {d : ℕ} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring D] [StarRing D] [Algebra R D] (j : Fin d)
    (ρ₁ ρ₂ : A →ₐ[R] Matrix (Fin d) (Fin d) D) (dag : A → A)
    (hdag₁ : ∀ x, ρ₁ (dag x) = (ρ₁ x)ᴴ) (hdag₂ : ∀ x, ρ₂ (dag x) = (ρ₂ x)ᴴ)
    (hcol : ∀ v₁ v₂ : Fin d → D, ∃ x : A, ρ₁ x = colMat j v₁ ∧ ρ₂ x = colMat j v₂) :
    Function.Surjective (AlgHom.prod ρ₁ ρ₂).toLinearMap := by
  let ρ := AlgHom.prod ρ₁ ρ₂
  rintro ⟨M₁, M₂⟩
  change (M₁, M₂) ∈ LinearMap.range ρ.toLinearMap
  have hsingle₁ : ∀ (r c : Fin d) (a : D),
      (Matrix.single r c a, (0 : Matrix (Fin d) (Fin d) D)) ∈ LinearMap.range ρ.toLinearMap := by
    intro r c a
    obtain ⟨x, hx1, hx2⟩ := hcol (Pi.single r a) 0
    obtain ⟨y, hy1, hy2⟩ := hcol (Pi.single c 1) 0
    refine ⟨x * dag y, Prod.ext ?_ ?_⟩
    · change ρ₁ (x * dag y) = _
      rw [map_mul, hdag₁, hx1, hy1, colMat_single_eq, colMat_single_eq,
        Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
    · change ρ₂ (x * dag y) = _
      rw [map_mul, hdag₂, hx2, hy2, colMat_zero, zero_mul]
  have hsingle₂ : ∀ (r c : Fin d) (a : D),
      ((0 : Matrix (Fin d) (Fin d) D), Matrix.single r c a) ∈ LinearMap.range ρ.toLinearMap := by
    intro r c a
    obtain ⟨x, hx1, hx2⟩ := hcol 0 (Pi.single r a)
    obtain ⟨y, hy1, hy2⟩ := hcol 0 (Pi.single c 1)
    refine ⟨x * dag y, Prod.ext ?_ ?_⟩
    · change ρ₁ (x * dag y) = _
      rw [map_mul, hdag₁, hx1, hy1, colMat_zero, zero_mul]
    · change ρ₂ (x * dag y) = _
      rw [map_mul, hdag₂, hx2, hy2, colMat_single_eq, colMat_single_eq,
        Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
  have hsplit : (M₁, M₂) =
      (∑ r : Fin d, ∑ c : Fin d, (Matrix.single r c (M₁ r c), (0 : Matrix (Fin d) (Fin d) D))) +
        ∑ r : Fin d, ∑ c : Fin d, ((0 : Matrix (Fin d) (Fin d) D), Matrix.single r c (M₂ r c)) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum, Finset.sum_const_zero, add_zero]
      exact matrix_eq_sum_single M₁
    · simp only [Prod.snd_add, Prod.snd_sum, Finset.sum_const_zero, zero_add]
      exact matrix_eq_sum_single M₂
  rw [hsplit]
  exact Submodule.add_mem _
    (Submodule.sum_mem _ fun r _ ↦ Submodule.sum_mem _ fun c _ ↦ hsingle₁ r c (M₁ r c))
    (Submodule.sum_mem _ fun r _ ↦ Submodule.sum_mem _ fun c _ ↦ hsingle₂ r c (M₂ r c))

/-- If `ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D` is Hermitian-equivariant and spans column
`j`, and $2^{p+q} = d^2 \dim_{\mathbb{R}} D$, then `ρ` is an $\mathbb{R}$-algebra isomorphism. -/
noncomputable def realClAlgEquivOfColSpan {p q d : ℕ} {D : Type*} [DivisionRing D] [StarRing D]
    [Algebra ℝ D] [StarModule ℝ D] [FiniteDimensional ℝ D] (j : Fin d)
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    (hdim : 2 ^ (p + q) = d * d * Module.finrank ℝ D)
    (hadj : ∀ i : Fin (p + q),
      (ρ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ (realGen p q i))
    (hcol : ∀ v : Fin d → D, ∃ x : RealCl p q, ρ x = colMat j v) :
    RealCl p q ≃ₐ[ℝ] Matrix (Fin d) (Fin d) D := by
  have hsurj := surjective_of_colSpan_and_adj j ρ (realDagger p q)
    (realClLift_realDagger ρ hadj) hcol
  have hfin : Module.finrank ℝ (RealCl p q) = Module.finrank ℝ (Matrix (Fin d) (Fin d) D) := by
    rw [TauCeti.finrank_cliffordAlgebra_realCliffordForm, finrank_matrix_over, hdim]
  exact AlgEquiv.ofBijective ρ
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-- Semisimple counterpart of `realClAlgEquivOfColSpan` for product matrix algebras
$M_d(D) \times M_d(D)$. -/
noncomputable def realClProdAlgEquivOfColSpan {p q d : ℕ} {D : Type*} [DivisionRing D]
    [StarRing D] [Algebra ℝ D] [StarModule ℝ D] [FiniteDimensional ℝ D] (j : Fin d)
    (ρ₁ ρ₂ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    (hdim : 2 ^ (p + q) = 2 * (d * d * Module.finrank ℝ D))
    (hadj₁ : ∀ i : Fin (p + q),
      (ρ₁ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ₁ (realGen p q i))
    (hadj₂ : ∀ i : Fin (p + q),
      (ρ₂ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ₂ (realGen p q i))
    (hcol : ∀ v₁ v₂ : Fin d → D,
      ∃ x : RealCl p q, ρ₁ x = colMat j v₁ ∧ ρ₂ x = colMat j v₂) :
    RealCl p q ≃ₐ[ℝ] Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D := by
  have hsurj := surjective_prod_of_colSpan_and_adj j ρ₁ ρ₂ (realDagger p q)
    (realClLift_realDagger ρ₁ hadj₁) (realClLift_realDagger ρ₂ hadj₂) hcol
  have hfin : Module.finrank ℝ (RealCl p q) =
      Module.finrank ℝ (Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D) := by
    rw [TauCeti.finrank_cliffordAlgebra_realCliffordForm, Module.finrank_prod,
      finrank_matrix_over, hdim, Nat.two_mul]
  exact AlgEquiv.ofBijective (AlgHom.prod ρ₁ ρ₂)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-- Complex even-dimensional counterpart of `realClAlgEquivOfColSpan`. -/
noncomputable def complexClAlgEquivOfColSpan {p q d : ℕ} (j : Fin d)
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hdim : 2 ^ (p + q) = d * d)
    (hadj : ∀ i : Fin (p + q),
      (ρ (complexGen p q i))ᴴ = (TauCeti.realCliffordWeight p q i : ℂ) • ρ (complexGen p q i))
    (hcol : ∀ v : Fin d → ℂ, ∃ x : ComplexCl p q, ρ x = colMat j v) :
    ComplexCl p q ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ := by
  have hsurj := surjective_of_colSpan_and_adj j ρ (complexDagger p q)
    (complexClLift_complexDagger ρ hadj) hcol
  have hfin : Module.finrank ℂ (ComplexCl p q) = Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) := by
    rw [finrank_complexCl, finrank_matrix_over, Module.finrank_self, mul_one, hdim]
  exact AlgEquiv.ofBijective ρ
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-- Complex odd-dimensional counterpart of `realClProdAlgEquivOfColSpan` for
$M_d(\mathbb{C}) \times M_d(\mathbb{C})$. -/
noncomputable def complexClProdAlgEquivOfColSpan {p q d : ℕ} (j : Fin d)
    (ρ₁ ρ₂ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hdim : 2 ^ (p + q) = 2 * (d * d))
    (hadj₁ : ∀ i : Fin (p + q),
      (ρ₁ (complexGen p q i))ᴴ = (TauCeti.realCliffordWeight p q i : ℂ) • ρ₁ (complexGen p q i))
    (hadj₂ : ∀ i : Fin (p + q),
      (ρ₂ (complexGen p q i))ᴴ = (TauCeti.realCliffordWeight p q i : ℂ) • ρ₂ (complexGen p q i))
    (hcol : ∀ v₁ v₂ : Fin d → ℂ,
      ∃ x : ComplexCl p q, ρ₁ x = colMat j v₁ ∧ ρ₂ x = colMat j v₂) :
    ComplexCl p q ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ := by
  have hsurj := surjective_prod_of_colSpan_and_adj j ρ₁ ρ₂ (complexDagger p q)
    (complexClLift_complexDagger ρ₁ hadj₁) (complexClLift_complexDagger ρ₂ hadj₂) hcol
  have hfin : Module.finrank ℂ (ComplexCl p q) =
      Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) := by
    rw [finrank_complexCl, Module.finrank_prod, finrank_matrix_over, Module.finrank_self, mul_one,
      hdim, Nat.two_mul]
  exact AlgEquiv.ofBijective (AlgHom.prod ρ₁ ρ₂)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

@[simp]
theorem realClAlgEquivOfColSpan_apply {p q d : ℕ} {D : Type*} [DivisionRing D] [StarRing D]
    [Algebra ℝ D] [StarModule ℝ D] [FiniteDimensional ℝ D] (j : Fin d)
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    (hdim : 2 ^ (p + q) = d * d * Module.finrank ℝ D)
    (hadj : ∀ i : Fin (p + q),
      (ρ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ (realGen p q i))
    (hcol : ∀ v : Fin d → D, ∃ x : RealCl p q, ρ x = colMat j v) (x : RealCl p q) :
    realClAlgEquivOfColSpan j ρ hdim hadj hcol x = ρ x := by
  rfl

theorem realClAlgEquivOfColSpan_injective {p q d : ℕ} {D : Type*} [DivisionRing D] [StarRing D]
    [Algebra ℝ D] [StarModule ℝ D] [FiniteDimensional ℝ D] (j : Fin d)
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    (hdim : 2 ^ (p + q) = d * d * Module.finrank ℝ D)
    (hadj : ∀ i : Fin (p + q),
      (ρ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ (realGen p q i))
    (hcol : ∀ v : Fin d → D, ∃ x : RealCl p q, ρ x = colMat j v) :
    Function.Injective ρ :=
  (realClAlgEquivOfColSpan j ρ hdim hadj hcol).injective

@[simp]
theorem realClProdAlgEquivOfColSpan_apply {p q d : ℕ} {D : Type*} [DivisionRing D]
    [StarRing D] [Algebra ℝ D] [StarModule ℝ D] [FiniteDimensional ℝ D] (j : Fin d)
    (ρ₁ ρ₂ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    (hdim : 2 ^ (p + q) = 2 * (d * d * Module.finrank ℝ D))
    (hadj₁ : ∀ i : Fin (p + q),
      (ρ₁ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ₁ (realGen p q i))
    (hadj₂ : ∀ i : Fin (p + q),
      (ρ₂ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ₂ (realGen p q i))
    (hcol : ∀ v₁ v₂ : Fin d → D,
      ∃ x : RealCl p q, ρ₁ x = colMat j v₁ ∧ ρ₂ x = colMat j v₂)
    (x : RealCl p q) :
    realClProdAlgEquivOfColSpan j ρ₁ ρ₂ hdim hadj₁ hadj₂ hcol x = (ρ₁ x, ρ₂ x) := by
  rfl

theorem realClProdAlgEquivOfColSpan_injective {p q d : ℕ} {D : Type*} [DivisionRing D]
    [StarRing D] [Algebra ℝ D] [StarModule ℝ D] [FiniteDimensional ℝ D] (j : Fin d)
    (ρ₁ ρ₂ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    (hdim : 2 ^ (p + q) = 2 * (d * d * Module.finrank ℝ D))
    (hadj₁ : ∀ i : Fin (p + q),
      (ρ₁ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ₁ (realGen p q i))
    (hadj₂ : ∀ i : Fin (p + q),
      (ρ₂ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ₂ (realGen p q i))
    (hcol : ∀ v₁ v₂ : Fin d → D,
      ∃ x : RealCl p q, ρ₁ x = colMat j v₁ ∧ ρ₂ x = colMat j v₂) :
    Function.Injective (AlgHom.prod ρ₁ ρ₂) :=
  (realClProdAlgEquivOfColSpan j ρ₁ ρ₂ hdim hadj₁ hadj₂ hcol).injective

@[simp]
theorem complexClAlgEquivOfColSpan_apply {p q d : ℕ} (j : Fin d)
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hdim : 2 ^ (p + q) = d * d)
    (hadj : ∀ i : Fin (p + q),
      (ρ (complexGen p q i))ᴴ = (TauCeti.realCliffordWeight p q i : ℂ) • ρ (complexGen p q i))
    (hcol : ∀ v : Fin d → ℂ, ∃ x : ComplexCl p q, ρ x = colMat j v) (x : ComplexCl p q) :
    complexClAlgEquivOfColSpan j ρ hdim hadj hcol x = ρ x := by
  rfl

theorem complexClAlgEquivOfColSpan_injective {p q d : ℕ} (j : Fin d)
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hdim : 2 ^ (p + q) = d * d)
    (hadj : ∀ i : Fin (p + q),
      (ρ (complexGen p q i))ᴴ = (TauCeti.realCliffordWeight p q i : ℂ) • ρ (complexGen p q i))
    (hcol : ∀ v : Fin d → ℂ, ∃ x : ComplexCl p q, ρ x = colMat j v) :
    Function.Injective ρ :=
  (complexClAlgEquivOfColSpan j ρ hdim hadj hcol).injective

@[simp]
theorem complexClProdAlgEquivOfColSpan_apply {p q d : ℕ} (j : Fin d)
    (ρ₁ ρ₂ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hdim : 2 ^ (p + q) = 2 * (d * d))
    (hadj₁ : ∀ i : Fin (p + q),
      (ρ₁ (complexGen p q i))ᴴ = (TauCeti.realCliffordWeight p q i : ℂ) • ρ₁ (complexGen p q i))
    (hadj₂ : ∀ i : Fin (p + q),
      (ρ₂ (complexGen p q i))ᴴ = (TauCeti.realCliffordWeight p q i : ℂ) • ρ₂ (complexGen p q i))
    (hcol : ∀ v₁ v₂ : Fin d → ℂ,
      ∃ x : ComplexCl p q, ρ₁ x = colMat j v₁ ∧ ρ₂ x = colMat j v₂)
    (x : ComplexCl p q) :
    complexClProdAlgEquivOfColSpan j ρ₁ ρ₂ hdim hadj₁ hadj₂ hcol x = (ρ₁ x, ρ₂ x) := by
  rfl

theorem complexClProdAlgEquivOfColSpan_injective {p q d : ℕ} (j : Fin d)
    (ρ₁ ρ₂ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hdim : 2 ^ (p + q) = 2 * (d * d))
    (hadj₁ : ∀ i : Fin (p + q),
      (ρ₁ (complexGen p q i))ᴴ = (TauCeti.realCliffordWeight p q i : ℂ) • ρ₁ (complexGen p q i))
    (hadj₂ : ∀ i : Fin (p + q),
      (ρ₂ (complexGen p q i))ᴴ = (TauCeti.realCliffordWeight p q i : ℂ) • ρ₂ (complexGen p q i))
    (hcol : ∀ v₁ v₂ : Fin d → ℂ,
      ∃ x : ComplexCl p q, ρ₁ x = colMat j v₁ ∧ ρ₂ x = colMat j v₂) :
    Function.Injective (AlgHom.prod ρ₁ ρ₂) :=
  (complexClProdAlgEquivOfColSpan j ρ₁ ρ₂ hdim hadj₁ hadj₂ hcol).injective

/-! ### Block-diagonal injectivity and Section IV.B matrix-trace spinor norm theorems -/

/-- `blockDiagAlgHom R d` is injective. -/
theorem blockDiagAlgHom_injective (R : Type*) {K : Type*} [CommSemiring R] [Semiring K]
    [Algebra R K] (d : ℕ) :
    Function.Injective (blockDiagAlgHom R d :
      Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K →ₐ[R]
        Matrix (Fin (2 * d)) (Fin (2 * d)) K) := by
  rintro ⟨A₁, A₂⟩ ⟨B₁, B₂⟩ h
  rw [blockDiagAlgHom_apply, blockDiagAlgHom_apply] at h
  let e := finSumFinEquiv.trans (finCongr (Nat.two_mul d).symm)
  have hfb : Matrix.fromBlocks A₁ (0 : Matrix (Fin d) (Fin d) K) 0 A₂ =
      Matrix.fromBlocks B₁ 0 0 B₂ := by
    ext r s
    simpa [e] using congrFun (congrFun h (e r)) (e s)
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)
  · exact congrFun (congrFun hfb (Sum.inl i)) (Sum.inl j)
  · exact congrFun (congrFun hfb (Sum.inr i)) (Sum.inr j)

private lemma single_algebraMap_eq_smul_matE {d : ℕ} {R D : Type*} [CommSemiring R] [Semiring D]
    [Algebra R D] (j : Fin d) (a : R) :
    Matrix.single j j (algebraMap R D a) = a • (matE j j : Matrix (Fin d) (Fin d) D) := by
  ext r c
  simp only [Matrix.single_apply, Matrix.smul_apply, matE_apply, Algebra.algebraMap_eq_smul_one]
  split_ifs <;> simp

private lemma trace_single_diag {d : ℕ} {D : Type*} [AddCommMonoid D] (j : Fin d) (x : D) :
    Matrix.trace (Matrix.single j j x) = x := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hbj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Section IV.B matrix-trace spinor norm identity for a simple real spinor representation
(`AlgebraicSpinors.tex` lines 622–625): if `ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D` is
injective and Hermitian-equivariant with `ρ P₁ = matE j j`, `scalarTrace P₁ = 2^{-k}`, and
`ρ Ψ = colMat j v` where `∑ r, star (v r) * v r = algebraMap ℝ D a`, then
`realSpinorNormSq p q Ψ = 2^{-k} * a` and `Matrix.trace ((ρ Ψ)ᴴ * ρ Ψ) = algebraMap ℝ D a`. -/
theorem realSpinorNormSq_eq_two_inv_pow_mul_trace {p q d k : ℕ} {D : Type*} [Ring D] [StarRing D]
    [Algebra ℝ D] [StarModule ℝ D] {j : Fin d}
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D) (hinj : Function.Injective ρ)
    (hadj : ∀ i : Fin (p + q),
      (ρ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ (realGen p q i))
    {P₁ Ψ : RealCl p q} (hP₁ : ρ P₁ = matE j j)
    (htrP₁ : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P₁ = (2 : ℝ)⁻¹ ^ k)
    {v : Fin d → D} (hΨ : ρ Ψ = colMat j v) {a : ℝ}
    (hv : ∑ r : Fin d, star (v r) * v r = algebraMap ℝ D a) :
    realSpinorNormSq p q Ψ = (2 : ℝ)⁻¹ ^ k * a ∧
      Matrix.trace ((ρ Ψ)ᴴ * ρ Ψ) = algebraMap ℝ D a := by
  have hgram : (ρ Ψ)ᴴ * ρ Ψ = ρ (a • P₁) := by
    rw [hΨ, conjTranspose_colMat_mul_colMat, hv, map_smul, hP₁, single_algebraMap_eq_smul_matE]
  have hdag : realDagger p q Ψ * Ψ = a • P₁ := by
    apply hinj
    rw [map_mul, realClLift_realDagger ρ hadj, hgram]
  refine ⟨?_, ?_⟩
  · rw [realSpinorNormSq_def, hdag, map_smul, htrP₁, smul_eq_mul, mul_comm]
  · rw [hΨ, conjTranspose_colMat_mul_colMat, hv, trace_single_diag]

/-- Two-block semisimple counterpart of `realSpinorNormSq_eq_two_inv_pow_mul_trace`. -/
theorem realSpinorNormSq_semisimple_of_colMat {p q d k : ℕ} {D : Type*} [Ring D] [StarRing D]
    [Algebra ℝ D] [StarModule ℝ D] {j : Fin d}
    (ρ₁ ρ₂ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    (hinj : Function.Injective (AlgHom.prod ρ₁ ρ₂))
    (hadj₁ : ∀ i : Fin (p + q),
      (ρ₁ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ₁ (realGen p q i))
    (hadj₂ : ∀ i : Fin (p + q),
      (ρ₂ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ₂ (realGen p q i))
    {P₁ P₂ Ψ : RealCl p q}
    (hP₁ : ρ₁ P₁ = matE j j ∧ ρ₂ P₁ = 0)
    (hP₂ : ρ₁ P₂ = 0 ∧ ρ₂ P₂ = matE j j)
    (htr₁ : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P₁ = (2 : ℝ)⁻¹ ^ k)
    (htr₂ : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P₂ = (2 : ℝ)⁻¹ ^ k)
    {v₁ v₂ : Fin d → D} (hΨ : ρ₁ Ψ = colMat j v₁ ∧ ρ₂ Ψ = colMat j v₂) {a₁ a₂ : ℝ}
    (hv₁ : ∑ r : Fin d, star (v₁ r) * v₁ r = algebraMap ℝ D a₁)
    (hv₂ : ∑ r : Fin d, star (v₂ r) * v₂ r = algebraMap ℝ D a₂) :
    realSpinorNormSq p q Ψ = (2 : ℝ)⁻¹ ^ k * (a₁ + a₂) := by
  have hdag : realDagger p q Ψ * Ψ = a₁ • P₁ + a₂ • P₂ := by
    apply hinj
    refine Prod.ext ?_ ?_
    · change ρ₁ (realDagger p q Ψ * Ψ) = ρ₁ (a₁ • P₁ + a₂ • P₂)
      rw [map_mul, realClLift_realDagger ρ₁ hadj₁, hΨ.1, conjTranspose_colMat_mul_colMat, hv₁,
        map_add, map_smul, map_smul, hP₁.1, hP₂.1, smul_zero, add_zero,
        single_algebraMap_eq_smul_matE]
    · change ρ₂ (realDagger p q Ψ * Ψ) = ρ₂ (a₁ • P₁ + a₂ • P₂)
      rw [map_mul, realClLift_realDagger ρ₂ hadj₂, hΨ.2, conjTranspose_colMat_mul_colMat, hv₂,
        map_add, map_smul, map_smul, hP₁.2, hP₂.2, smul_zero, zero_add,
        single_algebraMap_eq_smul_matE]
  rw [realSpinorNormSq_def, hdag, map_add, map_smul, map_smul, htr₁, htr₂, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Complex even-dimensional counterpart of `realSpinorNormSq_eq_two_inv_pow_mul_trace`. -/
theorem complexSpinorNormSq_eq_two_inv_pow_mul_trace {p q d k : ℕ} {j : Fin d}
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ) (hinj : Function.Injective ρ)
    (hadj : ∀ i : Fin (p + q),
      (ρ (complexGen p q i))ᴴ = (TauCeti.realCliffordWeight p q i : ℂ) • ρ (complexGen p q i))
    {t Ψ : ComplexCl p q} (ht : ρ t = matE j j)
    (htr : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) t =
      (2 : ℂ)⁻¹ ^ k)
    {v : Fin d → ℂ} (hΨ : ρ Ψ = colMat j v) :
    complexSpinorNormSq p q Ψ =
      (2 : ℂ)⁻¹ ^ k * (∑ r : Fin d, (Complex.normSq (v r) : ℂ)) ∧
      Matrix.trace ((ρ Ψ)ᴴ * ρ Ψ) = ∑ r : Fin d, (Complex.normSq (v r) : ℂ) := by
  have hv : ∑ r : Fin d, star (v r) * v r = ∑ r : Fin d, (Complex.normSq (v r) : ℂ) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hdag : complexDagger p q Ψ * Ψ = (∑ r : Fin d, (Complex.normSq (v r) : ℂ)) • t := by
    apply hinj
    rw [map_mul, complexClLift_complexDagger ρ hadj, hΨ, conjTranspose_colMat_mul_colMat, hv,
      map_smul, ht, smul_matE]
  refine ⟨?_, ?_⟩
  · rw [complexSpinorNormSq_def, hdag, map_smul, htr, smul_eq_mul, mul_comm]
  · rw [hΨ, conjTranspose_colMat_mul_colMat, hv, trace_single_diag]

/-- Complex odd-dimensional two-block norm formula: if orthogonal central splits `t₁`, `t₂` map to
`(matE j j, 0)` and `(0, matE j j)` with scalar trace $2^{-(k+1)}$ each, then
$\langle\Psi^\dagger\Psi\rangle_0 = 2^{-(k+1)}(\sum_r |v_{1,r}|^2 + \sum_r |v_{2,r}|^2)$. -/
theorem complexSpinorNormSq_odd_of_colMat {p q d k : ℕ} {j : Fin d}
    (ρ₁ ρ₂ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hinj : Function.Injective (AlgHom.prod ρ₁ ρ₂))
    (hadj₁ : ∀ i : Fin (p + q),
      (ρ₁ (complexGen p q i))ᴴ = (TauCeti.realCliffordWeight p q i : ℂ) • ρ₁ (complexGen p q i))
    (hadj₂ : ∀ i : Fin (p + q),
      (ρ₂ (complexGen p q i))ᴴ = (TauCeti.realCliffordWeight p q i : ℂ) • ρ₂ (complexGen p q i))
    {t₁ t₂ Ψ : ComplexCl p q}
    (ht₁ : ρ₁ t₁ = matE j j ∧ ρ₂ t₁ = 0)
    (ht₂ : ρ₁ t₂ = 0 ∧ ρ₂ t₂ = matE j j)
    (htr₁ : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) t₁ =
      (2 : ℂ)⁻¹ ^ (k + 1))
    (htr₂ : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) t₂ =
      (2 : ℂ)⁻¹ ^ (k + 1))
    {v₁ v₂ : Fin d → ℂ} (hΨ : ρ₁ Ψ = colMat j v₁ ∧ ρ₂ Ψ = colMat j v₂) :
    complexSpinorNormSq p q Ψ =
      (2 : ℂ)⁻¹ ^ (k + 1) *
        ((∑ r : Fin d, (Complex.normSq (v₁ r) : ℂ)) +
          ∑ r : Fin d, (Complex.normSq (v₂ r) : ℂ)) := by
  have hv1 : ∑ r : Fin d, star (v₁ r) * v₁ r = ∑ r : Fin d, (Complex.normSq (v₁ r) : ℂ) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hv2 : ∑ r : Fin d, star (v₂ r) * v₂ r = ∑ r : Fin d, (Complex.normSq (v₂ r) : ℂ) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hdag : complexDagger p q Ψ * Ψ =
      (∑ r : Fin d, (Complex.normSq (v₁ r) : ℂ)) • t₁ +
        (∑ r : Fin d, (Complex.normSq (v₂ r) : ℂ)) • t₂ := by
    apply hinj
    refine Prod.ext ?_ ?_
    · change ρ₁ (complexDagger p q Ψ * Ψ) = ρ₁ _
      rw [map_mul, complexClLift_complexDagger ρ₁ hadj₁, hΨ.1, conjTranspose_colMat_mul_colMat,
        hv1, map_add, map_smul, map_smul, ht₁.1, ht₂.1, smul_zero, add_zero, smul_matE]
    · change ρ₂ (complexDagger p q Ψ * Ψ) = ρ₂ _
      rw [map_mul, complexClLift_complexDagger ρ₂ hadj₂, hΨ.2, conjTranspose_colMat_mul_colMat,
        hv2, map_add, map_smul, map_smul, ht₁.2, ht₂.2, smul_zero, zero_add, smul_matE]
  rw [complexSpinorNormSq_def, hdag, map_add, map_smul, map_smul, htr₁, htr₂, smul_eq_mul,
    smul_eq_mul]
  ring

end Papers.arxiv_2412_14677
