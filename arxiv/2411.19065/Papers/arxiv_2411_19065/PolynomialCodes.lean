module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Fidalgo-Díaz, Umberto
   Martínez-Peñas, "Distributed matrix multiplication with straggler tolerance over very small
   field", arXiv:2411.19065 (v1), https://arxiv.org/abs/2411.19065. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19065/README.md.
-/

public import Papers.arxiv_2411_19065.FootprintBound

import Mathlib.Algebra.BigOperators.Fin

/-!
# Multivariate Polynomial Codes: Framework, Decoding, and Hyperbolic Bound

This module formalizes Sections 3 and 3.1 ("Multivariate polynomial codes" and "A bound on the
recovery threshold") of Adrián Fidalgo-Díaz and Umberto Martínez-Peñas, *Distributed matrix
multiplication with straggler tolerance over very small fields* (`arXiv:2411.19065v1`).

## Main declarations

* `Papers.arxiv_2411_19065.evalPolyMatrixA`, `Papers.arxiv_2411_19065.evalPolyMatrixB`,
  `Papers.arxiv_2411_19065.workerPolyProduct`,
  `Papers.arxiv_2411_19065.workerPolyProduct_eq_sum`,
  `Papers.arxiv_2411_19065.IsNonColliding`,
  `Papers.arxiv_2411_19065.card_minkowskiSumMod_eq_mul_iff_isNonColliding`,
  `Papers.arxiv_2411_19065.polyBlockProduct_eq_monomialFunBasis_repr`,
  `Papers.arxiv_2411_19065.polyDecodeBlock`, `Papers.arxiv_2411_19065.polyDecodeMatrix`,
  `Papers.arxiv_2411_19065.polyDecodeBlock_eq_of_rightInverse`,
  `Papers.arxiv_2411_19065.polyDecodeMatrix_eq_mul_of_rightInverse`,
  `Papers.arxiv_2411_19065.exists_polyDecode_rightInverse`,
  `Papers.arxiv_2411_19065.eq_mul_of_workerPolyProduct_eq_on_points`:
  block-matrix encodings $p_A$ and $p_B$, worker product $h = p_A p_B$, non-colliding exponents,
  constructive right-inverse matrix decoding recovering $A_i B_j$ and $AB$, and uniqueness.
* `Papers.arxiv_2411_19065.polySubspaceFootprintDelta_eq`,
  `Papers.arxiv_2411_19065.recoveryThreshold_eq_subspaceFootprintDelta_add_one`:
  Equation (4) relating $\delta(\mathcal{V})$, $\mathrm{FB}(D_A +_q D_B)$, and recovery threshold.
* `Papers.arxiv_2411_19065.IsPolyCodeSolution`,
  `Papers.arxiv_2411_19065.IsOptimalPolyCodeSolution`,
  `Papers.arxiv_2411_19065.isOptimalPolyCodeSolution_nonvacuity`,
  `Papers.arxiv_2411_19065.shiftCoordDown`,
  `Papers.arxiv_2411_19065.not_setFootprint_lt_shiftCoordDown_without_bound`,
  `Papers.arxiv_2411_19065.not_setFootprint_lt_shiftCoordDown_two`,
  `Papers.arxiv_2411_19065.isPolyCodeSolution_shiftCoordDown`,
  `Papers.arxiv_2411_19065.setFootprint_lt_shiftCoordDown`:
  Problem 1 solutions, joint non-vacuity, counterexamples to unguarded Remark 3, and the sharp
  coordinate-$i_0$ axis-shifting repair.
* `Papers.arxiv_2411_19065.polyBoundXi`, `Papers.arxiv_2411_19065.polyBoundXi_spec`,
  `Papers.arxiv_2411_19065.polyBoundXi_eq_of_card`,
  `Papers.arxiv_2411_19065.mul_le_card_hyperbolicSet_setFootprint`,
  `Papers.arxiv_2411_19065.setFootprint_le_polyBoundXi`,
  `Papers.arxiv_2411_19065.sub_polyBoundXi_add_one_le_recoveryThreshold`:
  Proposition 1 (the hyperbolic bound $\xi(q, \ell, m, n)$ and recovery threshold lower bound).

## Source correspondence

* Sections 3 and 3.1 (`\label{section:polynomial}`, lines 116–232).

## Formalization Notes

* Section 3, unnumbered Remark (`main.tex` lines 196–198): claims that whenever
  $d_i := \min\{a_i \mid a \in D_A\} > 0$, shifting $D_A$ downward by $d_i$ in coordinate $i$
  strictly increases the footprint. Without the non-wraparound assumption $a_i + b_i < q$, shifting
  downward can strictly decrease $\mathrm{FB}(D_A +_q D_B)$ (proven in
  `not_setFootprint_lt_shiftCoordDown_without_bound` and `not_setFootprint_lt_shiftCoordDown_two`);
  under the sharp coordinate-$i_0$ bound $a_{i_0} + b_{i_0} < q$, the strict improvement holds
  (`isPolyCodeSolution_shiftCoordDown` and `setFootprint_lt_shiftCoordDown`).
-/

public section

noncomputable section

open Finset MvPolynomial Submodule
open scoped BigOperators MonomialOrder

namespace Papers.arxiv_2411_19065

/-! ### Part 1. Block-matrix encoding, non-colliding condition, and constructive DMM decoding -/

/-- The encoded left block-matrix evaluation $p_A(P) = \sum_{i=1}^m P^{a_i} A_i$ at a worker
evaluation point $P \in F^\ell$, for row blocks $A_i \in F^{r' \times s}$ and exponent tuples
$a_i \in \mathbb{N}^\ell$. -/
def evalPolyMatrixA {F : Type*} [CommRing F] {m r' s ℓ : ℕ}
    (A : Fin m → Matrix (Fin r') (Fin s) F) (a : Fin m → (Fin ℓ → ℕ)) (P : Fin ℓ → F) :
    Matrix (Fin r') (Fin s) F :=
  ∑ i : Fin m, TauCeti.monomialFun F (a i) P • A i

/-- Definitional formula for `evalPolyMatrixA`. -/
theorem evalPolyMatrixA_def {F : Type*} [CommRing F] {m r' s ℓ : ℕ}
    (A : Fin m → Matrix (Fin r') (Fin s) F) (a : Fin m → (Fin ℓ → ℕ)) (P : Fin ℓ → F) :
    evalPolyMatrixA A a P = ∑ i : Fin m, TauCeti.monomialFun F (a i) P • A i := (rfl)

/-- Matrix entry evaluation of `evalPolyMatrixA`. -/
@[simp, grind =]
theorem evalPolyMatrixA_apply {F : Type*} [CommRing F] {m r' s ℓ : ℕ}
    (A : Fin m → Matrix (Fin r') (Fin s) F) (a : Fin m → (Fin ℓ → ℕ)) (P : Fin ℓ → F)
    (u : Fin r') (w : Fin s) :
    evalPolyMatrixA A a P u w = ∑ i : Fin m, TauCeti.monomialFun F (a i) P * A i u w := by
  simp [evalPolyMatrixA, Matrix.sum_apply]

/-- The encoded right block-matrix evaluation $p_B(P) = \sum_{j=1}^n P^{b_j} B_j$ at a worker
evaluation point $P \in F^\ell$, for column blocks $B_j \in F^{s \times t'}$ and exponent tuples
$b_j \in \mathbb{N}^\ell$. -/
def evalPolyMatrixB {F : Type*} [CommRing F] {n s t' ℓ : ℕ}
    (B : Fin n → Matrix (Fin s) (Fin t') F) (b : Fin n → (Fin ℓ → ℕ)) (P : Fin ℓ → F) :
    Matrix (Fin s) (Fin t') F :=
  ∑ j : Fin n, TauCeti.monomialFun F (b j) P • B j

/-- Definitional formula for `evalPolyMatrixB`. -/
theorem evalPolyMatrixB_def {F : Type*} [CommRing F] {n s t' ℓ : ℕ}
    (B : Fin n → Matrix (Fin s) (Fin t') F) (b : Fin n → (Fin ℓ → ℕ)) (P : Fin ℓ → F) :
    evalPolyMatrixB B b P = ∑ j : Fin n, TauCeti.monomialFun F (b j) P • B j := (rfl)

/-- Matrix entry evaluation of `evalPolyMatrixB`. -/
@[simp, grind =]
theorem evalPolyMatrixB_apply {F : Type*} [CommRing F] {n s t' ℓ : ℕ}
    (B : Fin n → Matrix (Fin s) (Fin t') F) (b : Fin n → (Fin ℓ → ℕ)) (P : Fin ℓ → F)
    (w : Fin s) (v : Fin t') :
    evalPolyMatrixB B b P w v = ∑ j : Fin n, TauCeti.monomialFun F (b j) P * B j w v := by
  simp [evalPolyMatrixB, Matrix.sum_apply]

/-- The worker matrix product $h(P) = p_A(P) p_B(P) \in F^{r' \times t'}$ computed by a worker node
at evaluation point $P \in F^\ell$. -/
def workerPolyProduct {F : Type*} [CommRing F] {m n r' s t' ℓ : ℕ}
    (A : Fin m → Matrix (Fin r') (Fin s) F) (B : Fin n → Matrix (Fin s) (Fin t') F)
    (a : Fin m → (Fin ℓ → ℕ)) (b : Fin n → (Fin ℓ → ℕ)) (P : Fin ℓ → F) :
    Matrix (Fin r') (Fin t') F :=
  evalPolyMatrixA A a P * evalPolyMatrixB B b P

/-- Definitional formula for `workerPolyProduct`. -/
theorem workerPolyProduct_def {F : Type*} [CommRing F] {m n r' s t' ℓ : ℕ}
    (A : Fin m → Matrix (Fin r') (Fin s) F) (B : Fin n → Matrix (Fin s) (Fin t') F)
    (a : Fin m → (Fin ℓ → ℕ)) (b : Fin n → (Fin ℓ → ℕ)) (P : Fin ℓ → F) :
    workerPolyProduct A B a b P = evalPolyMatrixA A a P * evalPolyMatrixB B b P := (rfl)

/-- Over a finite field $F$, for reduced exponent tuples $a_i, b_j \in \mathbb{N}_{<|F|}^\ell$, the
worker product $h(P) = p_A(P) p_B(P)$ expands into the sum of block products $A_i B_j$ weighted by
the reduced monomials $P^{(a_i + b_j)_{|F|}}$. -/
theorem workerPolyProduct_eq_sum {F : Type*} [Field F] [Fintype F] {m n r' s t' ℓ : ℕ}
    (A : Fin m → Matrix (Fin r') (Fin s) F) (B : Fin n → Matrix (Fin s) (Fin t') F)
    {a : Fin m → (Fin ℓ → ℕ)} {b : Fin n → (Fin ℓ → ℕ)}
    (ha : ∀ i, a i ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : ∀ j, b j ∈ TauCeti.reducedExponents (Fintype.card F) ℓ) (P : Fin ℓ → F) :
    workerPolyProduct A B a b P =
      ∑ i : Fin m, ∑ j : Fin n,
        TauCeti.monomialFun F (reduceExpVec (Fintype.card F) (a i + b j)) P • (A i * B j) := by
  rw [workerPolyProduct_def, evalPolyMatrixA_def, evalPolyMatrixB_def, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmul := congrFun (monomialFun_mul_eq_monomialFun_reduceExpVec (ha i) (hb j)) P
  rw [Pi.mul_apply] at hmul; rw [hmul]

/-- The non-colliding condition on exponent sets $D_A, D_B \subseteq \mathbb{N}^\ell$ modulo
$x_k^q - x_k$: for all $a, a' \in D_A$ and $b, b' \in D_B$, equality of reduced sums
$(a + b)_q = (a' + b')_q$ implies $(a, b) = (a', b')$. -/
def IsNonColliding (q : ℕ) {ℓ : ℕ} (DA DB : Finset (Fin ℓ → ℕ)) : Prop :=
  ∀ a ∈ DA, ∀ a' ∈ DA, ∀ b ∈ DB, ∀ b' ∈ DB,
    reduceExpVec q (a + b) = reduceExpVec q (a' + b') → a = a' ∧ b = b'

/-- Definitional formula for `IsNonColliding`. -/
theorem isNonColliding_def (q : ℕ) {ℓ : ℕ} (DA DB : Finset (Fin ℓ → ℕ)) :
    IsNonColliding q DA DB ↔
      ∀ a ∈ DA, ∀ a' ∈ DA, ∀ b ∈ DB, ∀ b' ∈ DB,
        reduceExpVec q (a + b) = reduceExpVec q (a' + b') → a = a' ∧ b = b' :=
  Iff.rfl

/-- The $q$-reduced Minkowski sum $D_A +_q D_B$ has cardinality $|D_A| \cdot |D_B|$ if and only if
$D_A$ and $D_B$ satisfy the non-colliding condition `IsNonColliding q DA DB`. -/
theorem card_minkowskiSumMod_eq_mul_iff_isNonColliding {q ℓ : ℕ} (DA DB : Finset (Fin ℓ → ℕ)) :
    #(minkowskiSumMod q DA DB) = #DA * #DB ↔ IsNonColliding q DA DB := by
  rw [minkowskiSumMod_def, ← Finset.card_product, Finset.card_image_iff]; constructor
  · intro hinj a ha a' ha' b hb b' hb' heq
    have hprod := @hinj (a, b) (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha, hb⟩))
      (a', b') (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha', hb'⟩)) heq
    exact Prod.ext_iff.mp hprod
  · intro hnc p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨ha₁, hb₁⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨ha₂, hb₂⟩
    exact Prod.ext_iff.mpr (hnc p₁.1 ha₁ p₂.1 ha₂ p₁.2 hb₁ p₂.2 hb₂ heq)

/-- When the reduced exponent sum map $(i, j) \mapsto (a_i + b_j)_{|F|}$ is injective on
$\mathrm{Fin}\, m \times \mathrm{Fin}\, n$, each block product entry $(A_i B_j)_{u, v}$ equals the
coordinate of the $(u, v)$-th entry of `workerPolyProduct A B a b` with respect to the reduced
monomial function basis `TauCeti.monomialFunBasis F ℓ` at $(a_i + b_j)_{|F|}$. -/
theorem polyBlockProduct_eq_monomialFunBasis_repr {F : Type*} [Field F] [Fintype F]
    {m n r' s t' ℓ : ℕ} (A : Fin m → Matrix (Fin r') (Fin s) F)
    (B : Fin n → Matrix (Fin s) (Fin t') F) {a : Fin m → (Fin ℓ → ℕ)}
    {b : Fin n → (Fin ℓ → ℕ)} (ha : ∀ i, a i ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : ∀ j, b j ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hinj : Function.Injective
      (fun p : Fin m × Fin n ↦ reduceExpVec (Fintype.card F) (a p.1 + b p.2)))
    (u : Fin r') (v : Fin t') (i : Fin m) (j : Fin n) :
    (TauCeti.monomialFunBasis F ℓ).repr (fun P ↦ workerPolyProduct A B a b P u v)
        ⟨reduceExpVec (Fintype.card F) (a i + b j),
          reduceExpVec_add_mem_reducedExponents Fintype.one_lt_card (ha i) (hb j)⟩ =
      (A i * B j) u v := by
  classical
  let q := Fintype.card F
  let idx (i' : Fin m) (j' : Fin n) : {c // c ∈ TauCeti.reducedExponents q ℓ} :=
    ⟨reduceExpVec q (a i' + b j'),
      reduceExpVec_add_mem_reducedExponents Fintype.one_lt_card (ha i') (hb j')⟩
  have hfun : (fun P ↦ workerPolyProduct A B a b P u v) =
      ∑ i' : Fin m, ∑ j' : Fin n,
        ((A i' * B j') u v) • TauCeti.monomialFunBasis F ℓ (idx i' j') := by
    ext P; rw [workerPolyProduct_eq_sum A B ha hb P]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
      TauCeti.monomialFunBasis_apply, smul_eq_mul, idx, q]
    exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ mul_comm _ _
  let evalAt : ({c // c ∈ TauCeti.reducedExponents q ℓ} →₀ F) →ₗ[F] F :=
    Finsupp.lapply (idx i j)
  change evalAt ((TauCeti.monomialFunBasis F ℓ).repr
      (fun P ↦ workerPolyProduct A B a b P u v)) = (A i * B j) u v
  rw [hfun, map_sum, map_sum]
  simp only [map_sum, map_smul, Module.Basis.repr_self, evalAt, Finsupp.lapply_apply,
    smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single j]
    · simp
    · intro j' hj'
      have hne : idx i j' ≠ idx i j := fun h ↦ by
        have heq : (i, j') = (i, j) := hinj (congrArg Subtype.val h)
        exact hj' (Prod.ext_iff.mp heq).2
      simp [hne]
  · intro i' hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hne : idx i' j' ≠ idx i j := fun h ↦ by
      have heq : (i', j') = (i, j) := hinj (congrArg Subtype.val h)
      exact hi' (Prod.ext_iff.mp heq).1
    simp [hne]

/-- Master-node linear block decoder: given worker evaluations
`Y : Fin N → Matrix (Fin r') (Fin t') F` and a right-inverse matrix `R : Matrix (Fin N) (Fin κ) F`,
extracts the $k$-th monomial coefficient matrix $\sum_{w=1}^N R_{w, k} Y_w$. -/
def polyDecodeBlock {F : Type*} [CommRing F] {r' t' N κ : ℕ}
    (Y : Fin N → Matrix (Fin r') (Fin t') F) (R : Matrix (Fin N) (Fin κ) F)
    (k : Fin κ) : Matrix (Fin r') (Fin t') F :=
  ∑ w : Fin N, R w k • Y w

/-- Definitional formula for `polyDecodeBlock`. -/
theorem polyDecodeBlock_def {F : Type*} [CommRing F] {r' t' N κ : ℕ}
    (Y : Fin N → Matrix (Fin r') (Fin t') F) (R : Matrix (Fin N) (Fin κ) F) (k : Fin κ) :
    polyDecodeBlock Y R k = ∑ w : Fin N, R w k • Y w := (rfl)

/-- Master-node full product decoder: assembles the decoded block products
`polyDecodeBlock Y R (idx i j)` into a matrix of size $(m r') \times (n t')$. -/
def polyDecodeMatrix {F : Type*} [CommRing F] {m n r' t' N κ : ℕ}
    (Y : Fin N → Matrix (Fin r') (Fin t') F) (R : Matrix (Fin N) (Fin κ) F)
    (idx : Fin m → Fin n → Fin κ) : Matrix (Fin (m * r')) (Fin (n * t')) F :=
  Matrix.of fun row col ↦
    let p := finProdFinEquiv.symm row
    let q := finProdFinEquiv.symm col
    polyDecodeBlock Y R (idx p.1 q.1) p.2 q.2

/-- Blockwise decoding soundness: when $G R = I_\kappa$ for the interpolation matrix $G$ of a
basis `c : Fin κ → (Fin ℓ → ℕ)` at evaluation points $P$, and `(i, j) ↦ idx i j` injects into
`c` with `c (idx i j) = (a i + b j)_q`, `polyDecodeBlock` recovers $A_i B_j$ exactly. -/
theorem polyDecodeBlock_eq_of_rightInverse {F : Type*} [Field F] [Fintype F]
    {m n r' s t' ℓ N κ : ℕ} (A : Fin m → Matrix (Fin r') (Fin s) F)
    (B : Fin n → Matrix (Fin s) (Fin t') F) {a : Fin m → (Fin ℓ → ℕ)}
    {b : Fin n → (Fin ℓ → ℕ)} (ha : ∀ i, a i ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : ∀ j, b j ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    {c : Fin κ → (Fin ℓ → ℕ)} (idx : Fin m → Fin n → Fin κ)
    (hidx : ∀ i j, c (idx i j) = reduceExpVec (Fintype.card F) (a i + b j))
    (hidx_inj : Function.Injective (fun p : Fin m × Fin n ↦ idx p.1 p.2))
    {P : Fin N → (Fin ℓ → F)} (R : Matrix (Fin N) (Fin κ) F)
    (hR : interpMatrix (fun k ↦ MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (c k)) (1 : F)) P * R = 1)
    (i : Fin m) (j : Fin n) :
    polyDecodeBlock (fun w ↦ workerPolyProduct A B a b (P w)) R (idx i j) = A i * B j := by
  ext u v
  have hGR : ∀ k' k : Fin κ,
      ∑ w : Fin N, TauCeti.monomialFun F (c k') (P w) * R w k = if k' = k then 1 else 0 := by
    intro k' k
    have hmul := congrFun (congrFun hR k') k
    simp only [Matrix.mul_apply, interpMatrix_apply, Matrix.one_apply] at hmul
    refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans hmul
    rw [← TauCeti.evalFuncLinearMap_apply F ℓ, TauCeti.evalFuncLinearMap_monomial_one]
    simp
  simp only [polyDecodeBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hexp : ∀ w : Fin N,
      R w (idx i j) * workerPolyProduct A B a b (P w) u v =
        ∑ i' : Fin m, ∑ j' : Fin n,
          (TauCeti.monomialFun F (c (idx i' j')) (P w) * R w (idx i j)) *
            (A i' * B j') u v := by
    intro w
    rw [workerPolyProduct_eq_sum A B ha hb (P w)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [hidx i' j']; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  calc
    ∑ i' : Fin m, ∑ w : Fin N, ∑ j' : Fin n,
        (TauCeti.monomialFun F (c (idx i' j')) (P w) * R w (idx i j)) * (A i' * B j') u v
      = ∑ i' : Fin m, ∑ j' : Fin n, ∑ w : Fin N,
          (TauCeti.monomialFun F (c (idx i' j')) (P w) * R w (idx i j)) * (A i' * B j') u v :=
        Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm
    _ = ∑ i' : Fin m, ∑ j' : Fin n,
          (if idx i' j' = idx i j then (1 : F) else 0) * (A i' * B j') u v := by
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [← Finset.sum_mul, hGR (idx i' j') (idx i j)]
    _ = (A i * B j) u v := by
        rw [Fintype.sum_eq_single i]
        · rw [Fintype.sum_eq_single j]
          · simp
          · intro j' hj'
            have hne : idx i j' ≠ idx i j := fun h ↦ by
              have heq := hidx_inj (a₁ := (i, j')) (a₂ := (i, j)) h
              exact hj' (Prod.ext_iff.mp heq).2
            simp [hne]
        · intro i' hi'
          refine Finset.sum_eq_zero fun j' _ ↦ ?_
          have hne : idx i' j' ≠ idx i j := fun h ↦ by
            have heq := hidx_inj (a₁ := (i', j')) (a₂ := (i, j)) h
            exact hi' (Prod.ext_iff.mp heq).1
          simp [hne]

/-- Full matrix decoding soundness: under the hypotheses of `polyDecodeBlock_eq_of_rightInverse`,
`polyDecodeMatrix` reconstructs the full product `(fromRowBlocks A) * (fromColBlocks B)`. -/
theorem polyDecodeMatrix_eq_mul_of_rightInverse {F : Type*} [Field F] [Fintype F]
    {m n r' s t' ℓ N κ : ℕ} (A : Fin m → Matrix (Fin r') (Fin s) F)
    (B : Fin n → Matrix (Fin s) (Fin t') F) {a : Fin m → (Fin ℓ → ℕ)}
    {b : Fin n → (Fin ℓ → ℕ)} (ha : ∀ i, a i ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : ∀ j, b j ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    {c : Fin κ → (Fin ℓ → ℕ)} (idx : Fin m → Fin n → Fin κ)
    (hidx : ∀ i j, c (idx i j) = reduceExpVec (Fintype.card F) (a i + b j))
    (hidx_inj : Function.Injective (fun p : Fin m × Fin n ↦ idx p.1 p.2))
    {P : Fin N → (Fin ℓ → F)} (R : Matrix (Fin N) (Fin κ) F)
    (hR : interpMatrix (fun k ↦ MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (c k)) (1 : F)) P * R = 1) :
    polyDecodeMatrix (fun w ↦ workerPolyProduct A B a b (P w)) R idx =
      fromRowBlocks A * fromColBlocks B := by
  ext row col
  obtain ⟨⟨i, u⟩, hrow⟩ := finProdFinEquiv.surjective row
  obtain ⟨⟨j, v⟩, hcol⟩ := finProdFinEquiv.surjective col
  subst hrow hcol
  simp only [polyDecodeMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [polyDecodeBlock_eq_of_rightInverse A B ha hb idx hidx hidx_inj R hR i j,
    fromRowBlocks_mul_fromColBlocks_apply]

/-- Constructive existence of a polynomial-code right-inverse decoder whenever $N$ is at least the
recovery threshold of $D_A +_q D_B$. -/
theorem exists_polyDecode_rightInverse {F : Type*} [Field F] [Fintype F]
    {m n r' s t' ℓ N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {a : Fin m → (Fin ℓ → ℕ)}
    {b : Fin n → (Fin ℓ → ℕ)} (ha : ∀ i, a i ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : ∀ j, b j ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hinj : Function.Injective
      (fun p : Fin m × Fin n ↦ reduceExpVec (Fintype.card F) (a p.1 + b p.2)))
    {P : Fin N → (Fin ℓ → F)} (hP : Function.Injective P)
    (hN : recoveryThreshold (Fintype.card F) ℓ
      (minkowskiSumMod (Fintype.card F) (Finset.univ.image a) (Finset.univ.image b)) ≤ N) :
    let q := Fintype.card F
    let S := minkowskiSumMod q (Finset.univ.image a) (Finset.univ.image b)
    ∃ (c : Fin #S → (Fin ℓ → ℕ)) (idx : Fin m → Fin n → Fin #S) (R : Matrix (Fin N) (Fin #S) F),
      (∀ i j, c (idx i j) = reduceExpVec q (a i + b j)) ∧
      Function.Injective (fun p : Fin m × Fin n ↦ idx p.1 p.2) ∧
      (interpMatrix (fun k ↦ MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (c k)) (1 : F)) P * R = 1) ∧
      ∀ (A : Fin m → Matrix (Fin r') (Fin s) F) (B : Fin n → Matrix (Fin s) (Fin t') F),
        polyDecodeMatrix (fun w ↦ workerPolyProduct A B a b (P w)) R idx =
          fromRowBlocks A * fromColBlocks B := by
  classical
  intro q S
  have hDA_sub : Finset.univ.image a ⊆ TauCeti.reducedExponents q ℓ := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact ha i
  have hDB_sub : Finset.univ.image b ⊆ TauCeti.reducedExponents q ℓ := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩; exact hb j
  have hS_sub : S ⊆ TauCeti.reducedExponents q ℓ :=
    minkowskiSumMod_subset_reducedExponents Fintype.one_lt_card hDA_sub hDB_sub
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, hn⟩
  have hS_ne : S.Nonempty :=
    minkowskiSumMod_nonempty ⟨a i₀, Finset.mem_image_of_mem a (Finset.mem_univ i₀)⟩
      ⟨b j₀, Finset.mem_image_of_mem b (Finset.mem_univ j₀)⟩
  let basis := (monomialSubspaceBasis F hS_sub).reindex S.equivFin
  have hdelta : subspaceFootprintDelta F MonomialOrder.lex (monomialSubspace F S) < N := by
    rw [subspaceFootprintDelta_monomialSubspace_eq F MonomialOrder.lex hS_ne hS_sub]
    change recoveryThreshold (Fintype.card F) ℓ S ≤ N at hN
    rw [recoveryThreshold_def] at hN; omega
  obtain ⟨R, hR⟩ := exists_rightInverse_interpMatrix F MonomialOrder.lex
    (monomialSubspace F S) basis hP hdelta
  let c : Fin #S → (Fin ℓ → ℕ) := fun k ↦ (S.equivFin.symm k).1
  have hmem_S (i : Fin m) (j : Fin n) : reduceExpVec q (a i + b j) ∈ S :=
    mem_minkowskiSumMod_iff.mpr ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i),
      b j, Finset.mem_image_of_mem b (Finset.mem_univ j), rfl⟩
  let idx : Fin m → Fin n → Fin #S := fun i j ↦ S.equivFin ⟨reduceExpVec q (a i + b j), hmem_S i j⟩
  have hidx : ∀ i j, c (idx i j) = reduceExpVec q (a i + b j) := fun i j ↦ by
    simp [c, idx]
  have hidx_inj : Function.Injective (fun p : Fin m × Fin n ↦ idx p.1 p.2) := by
    intro p₁ p₂ hp
    apply hinj
    dsimp only at hp ⊢
    have h1 := hidx p₁.1 p₁.2
    have h2 := hidx p₂.1 p₂.2
    rw [← h1, ← h2, hp]
  have hG_eq : interpMatrix (fun k ↦ MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (c k)) (1 : F)) P =
      interpMatrix (fun k ↦ (basis k).1.1) P := by
    ext k w
    simp [basis, c, TauCeti.coe_reducedMvPolyBasis_apply]
  have hR' : interpMatrix (fun k ↦ MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (c k)) (1 : F)) P * R = 1 := by
    rw [hG_eq, hR]
  refine ⟨c, idx, R, hidx, hidx_inj, hR', fun A B ↦ ?_⟩
  exact polyDecodeMatrix_eq_mul_of_rightInverse A B ha hb idx hidx hidx_inj R hR'

/-- **Distributed Matrix Multiplication Recovery**: if the reduced exponent sum map $(i, j) \mapsto
(a_i + b_j)_{|F|}$ is injective and two block-matrix pairs $(A, B)$ and $(A', B')$ produce identical
worker matrix products on an injective family of $N$ responsive worker points $P : \mathrm{Fin}\, N
\to F^\ell$ with $N$ at least the recovery threshold of $D_A +_{|F|} D_B$, then $A_i B_j = A'_i
B'_j$ for all block indices $i$ and $j$. -/
theorem eq_mul_of_workerPolyProduct_eq_on_points {F : Type*} [Field F] [Fintype F]
    {m n r' s t' ℓ N : ℕ} (A A' : Fin m → Matrix (Fin r') (Fin s) F)
    (B B' : Fin n → Matrix (Fin s) (Fin t') F) {a : Fin m → (Fin ℓ → ℕ)}
    {b : Fin n → (Fin ℓ → ℕ)} (ha : ∀ i, a i ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : ∀ j, b j ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hinj : Function.Injective
      (fun p : Fin m × Fin n ↦ reduceExpVec (Fintype.card F) (a p.1 + b p.2)))
    {P : Fin N → (Fin ℓ → F)} (hP : Function.Injective P)
    (hN : recoveryThreshold (Fintype.card F) ℓ
      (minkowskiSumMod (Fintype.card F) (Finset.univ.image a) (Finset.univ.image b)) ≤ N)
    (hEq : ∀ w : Fin N, workerPolyProduct A B a b (P w) = workerPolyProduct A' B' a b (P w))
    (i : Fin m) (j : Fin n) : A i * B j = A' i * B' j := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h ↦ by subst h; exact j.elim0
  obtain ⟨c, idx, R, hidx, hidx_inj, hR, _⟩ :=
    exists_polyDecode_rightInverse (r' := r') (s := s) (t' := t') hm hn ha hb hinj hP hN
  rw [← polyDecodeBlock_eq_of_rightInverse A B ha hb idx hidx hidx_inj R hR i j,
    ← polyDecodeBlock_eq_of_rightInverse A' B' ha hb idx hidx hidx_inj R hR i j]
  simp only [polyDecodeBlock]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [hEq w]

/-- **Eq. (4), part 1**: for any nonempty reduced exponent set
$S \subseteq \mathbb{N}_{<|F|}^\ell$, the subspace footprint bound of `monomialSubspace F S`
equals the maximum of the monomial footprint bounds $\delta(x^c)$ over $c \in S$. -/
theorem subspaceFootprintDelta_monomialSubspace_eq_sup (F : Type*) [Field F] [Fintype F]
    {ℓ : ℕ} (m : MonomialOrder (Fin ℓ)) {S : Finset (Fin ℓ → ℕ)} (hS : S.Nonempty)
    (hSub : S ⊆ TauCeti.reducedExponents (Fintype.card F) ℓ) :
    subspaceFootprintDelta F m (monomialSubspace F S) =
      S.sup' hS (fun c ↦ footprintDelta F m
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c) (1 : F))) := by
  rw [subspaceFootprintDelta_monomialSubspace_eq F m hS hSub]
  obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_mem_eq_inf' hS (pointFootprint (Fintype.card F))
  have hpt : ∀ c ∈ S,
      footprintDelta F m (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c) (1 : F)) =
        Fintype.card F ^ ℓ - pointFootprint (Fintype.card F) c := by
    intro c hc
    let b := TauCeti.reducedMvPolyBasis F ℓ ⟨c, hSub hc⟩
    have hb_val : b.1 = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c) (1 : F) :=
      TauCeti.coe_reducedMvPolyBasis_apply F ℓ ⟨c, hSub hc⟩
    have hdeg : (fun i ↦ m.degree b.1 i) = c := by
      classical
      ext i
      rw [hb_val, m.degree_monomial, ite_eq_right one_ne_zero]; rfl
    rw [← hb_val, footprintDelta_eq_sub_pointFootprint F m b, hdeg]
  refine le_antisymm ?_ ?_
  · rw [← setFootprint_of_nonempty hS] at hmin
    rw [hmin]
    have hle := Finset.le_sup' (f := fun c ↦ footprintDelta F m
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c) (1 : F))) hc₀
    rwa [hpt c₀ hc₀] at hle
  · refine Finset.sup'_le hS _ fun c hc ↦ ?_
    rw [hpt c hc]
    exact Nat.sub_le_sub_left (setFootprint_le_pointFootprint hc) _

/-- **Eq. (4), part 2**: for nonempty $D_A, D_B \subseteq
\mathbb{N}_{<|F|}^\ell$, the subspace footprint bound of $\mathcal{V} = \langle x^{(a+b)_q} \mid
a \in D_A, b \in D_B \rangle$ equals $|F|^\ell - \mathrm{FB}(D_A +_{|F|} D_B)$. -/
theorem polySubspaceFootprintDelta_eq (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (m : MonomialOrder (Fin ℓ)) {DA DB : Finset (Fin ℓ → ℕ)}
    (hA : DA ⊆ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hB : DB ⊆ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hAne : DA.Nonempty) (hBne : DB.Nonempty) :
    subspaceFootprintDelta F m
        (monomialSubspace F (minkowskiSumMod (Fintype.card F) DA DB)) =
      Fintype.card F ^ ℓ -
        setFootprint (Fintype.card F) (minkowskiSumMod (Fintype.card F) DA DB) :=
  subspaceFootprintDelta_monomialSubspace_eq F m (minkowskiSumMod_nonempty hAne hBne)
    (minkowskiSumMod_subset_reducedExponents Fintype.one_lt_card hA hB)

/-- **Eq. (4), recovery threshold formula**: `recoveryThreshold (Fintype.card F) ℓ (D_A +_q D_B)`
coincides with $\delta(\mathcal{V}) + 1$. -/
theorem recoveryThreshold_eq_subspaceFootprintDelta_add_one (F : Type*) [Field F] [Fintype F]
    {ℓ : ℕ} (m : MonomialOrder (Fin ℓ)) {DA DB : Finset (Fin ℓ → ℕ)}
    (hA : DA ⊆ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hB : DB ⊆ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hAne : DA.Nonempty) (hBne : DB.Nonempty) :
    recoveryThreshold (Fintype.card F) ℓ (minkowskiSumMod (Fintype.card F) DA DB) =
      subspaceFootprintDelta F m
        (monomialSubspace F (minkowskiSumMod (Fintype.card F) DA DB)) + 1 := by
  rw [recoveryThreshold_def, polySubspaceFootprintDelta_eq F m hA hB hAne hBne]

/-! ### Part 2. Problem 1, Remark 3 erratum & sharp repair, and Hyperbolic Bound (Section 3.1) -/

/-- A pair of exponent finsets $(D_A, D_B)$ is a solution to Problem 1 for parameters $(q, \ell, m,
n)$ if $D_A, D_B \subseteq \mathbb{N}_{<q}^\ell$, $|D_A| = m$, $|D_B| = n$, and $|D_A +_q D_B| =
|D_A| \cdot |D_B|$. -/
def IsPolyCodeSolution (q ℓ m n : ℕ) (DA DB : Finset (Fin ℓ → ℕ)) : Prop :=
  DA ⊆ TauCeti.reducedExponents q ℓ ∧ DB ⊆ TauCeti.reducedExponents q ℓ ∧
    #DA = m ∧ #DB = n ∧ #(minkowskiSumMod q DA DB) = #DA * #DB

/-- Definitional formula for `IsPolyCodeSolution`. -/
theorem isPolyCodeSolution_def (q ℓ m n : ℕ) (DA DB : Finset (Fin ℓ → ℕ)) :
    IsPolyCodeSolution q ℓ m n DA DB ↔
      DA ⊆ TauCeti.reducedExponents q ℓ ∧ DB ⊆ TauCeti.reducedExponents q ℓ ∧
        #DA = m ∧ #DB = n ∧ #(minkowskiSumMod q DA DB) = #DA * #DB :=
  Iff.rfl

/-- A pair of exponent finsets $(D_A, D_B)$ is an optimal solution to Problem 1 if it is a solution
and maximizes the set footprint $\mathrm{FB}(D_A +_q D_B)$ among all solutions for $(q, \ell, m,
n)$. -/
def IsOptimalPolyCodeSolution (q ℓ m n : ℕ) (DA DB : Finset (Fin ℓ → ℕ)) : Prop :=
  IsPolyCodeSolution q ℓ m n DA DB ∧
    ∀ DA' DB', IsPolyCodeSolution q ℓ m n DA' DB' →
      setFootprint q (minkowskiSumMod q DA' DB') ≤ setFootprint q (minkowskiSumMod q DA DB)

/-- Definitional formula for `IsOptimalPolyCodeSolution`. -/
theorem isOptimalPolyCodeSolution_def (q ℓ m n : ℕ) (DA DB : Finset (Fin ℓ → ℕ)) :
    IsOptimalPolyCodeSolution q ℓ m n DA DB ↔
      IsPolyCodeSolution q ℓ m n DA DB ∧
        ∀ DA' DB', IsPolyCodeSolution q ℓ m n DA' DB' →
          setFootprint q (minkowskiSumMod q DA' DB') ≤
            setFootprint q (minkowskiSumMod q DA DB) :=
  Iff.rfl

/-- Shifting a finset of exponent tuples $D \subseteq \mathbb{N}^\ell$ downward by $d$ in
coordinate $i_0$. -/
def shiftCoordDown {ℓ : ℕ} (D : Finset (Fin ℓ → ℕ)) (i₀ : Fin ℓ) (d : ℕ) : Finset (Fin ℓ → ℕ) :=
  by classical exact D.image (fun a ↦ Function.update a i₀ (a i₀ - d))

/-- Membership in `shiftCoordDown D i₀ d`. -/
@[simp, grind =]
theorem mem_shiftCoordDown_iff {ℓ : ℕ} [DecidableEq (Fin ℓ)] {D : Finset (Fin ℓ → ℕ)}
    {i₀ : Fin ℓ} {d : ℕ} {c : Fin ℓ → ℕ} :
    c ∈ shiftCoordDown D i₀ d ↔ ∃ a ∈ D, Function.update a i₀ (a i₀ - d) = c := by
  classical unfold shiftCoordDown; convert Finset.mem_image

/-- When every $a \in D$ satisfies $d \le a_{i_0}$, shifting $D$ downward by $d$ in coordinate $i_0$
preserves cardinality. -/
theorem card_shiftCoordDown {ℓ : ℕ} {D : Finset (Fin ℓ → ℕ)} {i₀ : Fin ℓ} {d : ℕ}
    (hd : ∀ a ∈ D, d ≤ a i₀) : #(shiftCoordDown D i₀ d) = #D := by
  classical
  unfold shiftCoordDown
  refine Finset.card_image_of_injOn fun a ha a' ha' heq ↦ funext fun j ↦ ?_
  by_cases hj : j = i₀
  · subst hj; have hval := congrFun heq j; simp only [Function.update_self] at hval
    have h1 := hd a (Finset.mem_coe.mp ha); have h2 := hd a' (Finset.mem_coe.mp ha'); omega
  · simpa [Function.update_of_ne hj] using congrFun heq j

/-- **Counterexample to unguarded Remark 3 (`\label{section:polynomial}`, line 197) for
$\ell = 1$**: over $q = 3$, the sets $D_A = \{1\}$ and $D_B = \{2\}$ satisfy
`IsPolyCodeSolution 3 1 1 1 DA DB` with $d_0 = 1 > 0$ and $\mathrm{FB}(D_A +_3 D_B) = 2$, whereas
shifting $D_A$ downward by $1$ yields $D_A' = \{0\}$ with $\mathrm{FB}(D_A' +_3 D_B) = 1 < 2$. -/
theorem not_setFootprint_lt_shiftCoordDown_without_bound :
    let DA : Finset (Fin 1 → ℕ) := {![1]}
    let DB : Finset (Fin 1 → ℕ) := {![2]}
    IsPolyCodeSolution 3 1 1 1 DA DB ∧
      (∀ a ∈ DA, 1 ≤ a 0) ∧
      setFootprint 3 (minkowskiSumMod 3 (shiftCoordDown DA 0 1) DB) <
        setFootprint 3 (minkowskiSumMod 3 DA DB) := by
  intro DA DB
  have hsum1 : minkowskiSumMod 3 DA DB = {![1]} := by
    ext c; simp only [mem_minkowskiSumMod_iff, Finset.mem_singleton, DA, DB]
    constructor
    · rintro ⟨a, rfl, b, rfl, rfl⟩; ext i; rw [Fin.eq_zero i]
      simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide
    · rintro rfl; refine ⟨![1], rfl, ![2], rfl, ?_⟩
      ext i; rw [Fin.eq_zero i]; simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]
      decide
  have hshift : shiftCoordDown DA 0 1 = {![0]} := by
    ext c; simp only [mem_shiftCoordDown_iff, Finset.mem_singleton, DA]
    constructor
    · rintro ⟨a, rfl, rfl⟩; ext i; rw [Fin.eq_zero i]; simp
    · rintro rfl; refine ⟨![1], rfl, ?_⟩; ext i; rw [Fin.eq_zero i]; simp
  have hsum2 : minkowskiSumMod 3 (shiftCoordDown DA 0 1) DB = {![2]} := by
    rw [hshift]
    ext c; simp only [mem_minkowskiSumMod_iff, Finset.mem_singleton, DB]
    constructor
    · rintro ⟨a, rfl, b, rfl, rfl⟩; ext i; rw [Fin.eq_zero i]
      simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide
    · rintro rfl; refine ⟨![0], rfl, ![2], rfl, ?_⟩
      ext i; rw [Fin.eq_zero i]; simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]
      decide
  refine ⟨⟨?_, ?_, by decide, by decide, ?_⟩, ?_, ?_⟩
  · intro a ha; rw [Finset.mem_singleton.mp ha, TauCeti.mem_reducedExponents_iff]
    intro i; rw [Fin.eq_zero i]; decide
  · intro b hb; rw [Finset.mem_singleton.mp hb, TauCeti.mem_reducedExponents_iff]
    intro i; rw [Fin.eq_zero i]; decide
  · rw [hsum1]; decide
  · intro a ha; rw [Finset.mem_singleton.mp ha]; decide
  · rw [hsum1, hsum2, setFootprint_singleton, setFootprint_singleton, pointFootprint_def,
      pointFootprint_def, Fin.prod_univ_one, Fin.prod_univ_one]
    decide

/-- **Two-variable counterexample to unguarded Remark 3 (`main.tex` line 197)**: over $q = 5$,
$\ell = 2$, the sets $D_A = \{(2, 0), (3, 0)\}$ and $D_B = \{(3, 0), (3, 1)\}$ satisfy
`IsPolyCodeSolution 5 2 2 2 DA DB` with $\min_{a \in D_A} a_0 = 2 > 0$ and
$\mathrm{FB}(D_A +_5 D_B) = 12$, whereas shifting $D_A$ downward by $2$ in coordinate $0$ drops the
footprint to $4 < 12$. -/
theorem not_setFootprint_lt_shiftCoordDown_two :
    let DA : Finset (Fin 2 → ℕ) := {![2, 0], ![3, 0]}
    let DB : Finset (Fin 2 → ℕ) := {![3, 0], ![3, 1]}
    IsPolyCodeSolution 5 2 2 2 DA DB ∧
      (∀ a ∈ DA, 2 ≤ a 0) ∧
      setFootprint 5 (minkowskiSumMod 5 (shiftCoordDown DA 0 2) DB) <
        setFootprint 5 (minkowskiSumMod 5 DA DB) := by
  intro DA DB
  have hshift : shiftCoordDown DA 0 2 = {![0, 0], ![1, 0]} := by
    ext c; simp only [mem_shiftCoordDown_iff, Finset.mem_insert, Finset.mem_singleton, DA]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩
      · left; ext i; fin_cases i <;> decide
      · right; ext i; fin_cases i <;> decide
    · rintro (rfl | rfl)
      · refine ⟨![2, 0], Or.inl rfl, ?_⟩; ext i; fin_cases i <;> decide
      · refine ⟨![3, 0], Or.inr rfl, ?_⟩; ext i; fin_cases i <;> decide
  have hsum1 : minkowskiSumMod 5 DA DB = {![1, 0], ![2, 0], ![1, 1], ![2, 1]} := by
    ext c; simp only [mem_minkowskiSumMod_iff, Finset.mem_insert, Finset.mem_singleton, DA, DB]
    constructor
    · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
      · left; ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · right; right; left; ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · right; left; ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · right; right; right; ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨![2, 0], Or.inl rfl, ![3, 0], Or.inl rfl, ?_⟩
        ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · refine ⟨![3, 0], Or.inr rfl, ![3, 0], Or.inl rfl, ?_⟩
        ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · refine ⟨![2, 0], Or.inl rfl, ![3, 1], Or.inr rfl, ?_⟩
        ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · refine ⟨![3, 0], Or.inr rfl, ![3, 1], Or.inr rfl, ?_⟩
        ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
  have hsum2 : minkowskiSumMod 5 (shiftCoordDown DA 0 2) DB =
      {![3, 0], ![4, 0], ![3, 1], ![4, 1]} := by
    rw [hshift]
    ext c; simp only [mem_minkowskiSumMod_iff, Finset.mem_insert, Finset.mem_singleton, DB]
    constructor
    · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
      · left; ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · right; right; left; ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · right; left; ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · right; right; right; ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨![0, 0], Or.inl rfl, ![3, 0], Or.inl rfl, ?_⟩
        ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · refine ⟨![1, 0], Or.inr rfl, ![3, 0], Or.inl rfl, ?_⟩
        ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · refine ⟨![0, 0], Or.inl rfl, ![3, 1], Or.inr rfl, ?_⟩
        ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · refine ⟨![1, 0], Or.inr rfl, ![3, 1], Or.inr rfl, ?_⟩
        ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
  have hcardA : #DA = 2 := by
    have hne : (![2, 0] : Fin 2 → ℕ) ∉ ({![3, 0]} : Finset _) := fun h ↦
      absurd (congrFun (Finset.mem_singleton.mp h) 0) (by decide)
    rw [Finset.card_insert_of_notMem hne, Finset.card_singleton]
  have hcardB : #DB = 2 := by
    have hne : (![3, 0] : Fin 2 → ℕ) ∉ ({![3, 1]} : Finset _) := fun h ↦
      absurd (congrFun (Finset.mem_singleton.mp h) 1) (by decide)
    rw [Finset.card_insert_of_notMem hne, Finset.card_singleton]
  have hfp1_ge : 12 ≤ setFootprint 5 (minkowskiSumMod 5 DA DB) := by
    rw [hsum1, le_setFootprint_iff ⟨![1, 0], Finset.mem_insert_self _ _⟩]
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · rw [pointFootprint_def, Fin.prod_univ_two]; decide
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · rw [pointFootprint_def, Fin.prod_univ_two]; decide
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · rw [pointFootprint_def, Fin.prod_univ_two]; decide
        · rw [Finset.mem_singleton.mp hc, pointFootprint_def, Fin.prod_univ_two]; decide
  have hfp2_le : setFootprint 5 (minkowskiSumMod 5 (shiftCoordDown DA 0 2) DB) ≤ 4 := by
    have hmem : (![4, 1] : Fin 2 → ℕ) ∈ minkowskiSumMod 5 (shiftCoordDown DA 0 2) DB := by
      rw [hsum2]; simp
    have hle := setFootprint_le_pointFootprint (q := 5) hmem
    have hpf : pointFootprint 5 (![4, 1] : Fin 2 → ℕ) = 4 := by
      rw [pointFootprint_def, Fin.prod_univ_two]; decide
    omega
  refine ⟨⟨?_, ?_, hcardA, hcardB, ?_⟩, ?_, by omega⟩
  · intro a ha; rw [TauCeti.mem_reducedExponents_iff]
    rcases Finset.mem_insert.mp ha with rfl | ha
    · intro i; fin_cases i <;> decide
    · rw [Finset.mem_singleton.mp ha]; intro i; fin_cases i <;> decide
  · intro b hb; rw [TauCeti.mem_reducedExponents_iff]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · intro i; fin_cases i <;> decide
    · rw [Finset.mem_singleton.mp hb]; intro i; fin_cases i <;> decide
  · rw [hcardA, hcardB, hsum1]
    have hc1 : (![1, 0] : Fin 2 → ℕ) ∉ ({![2, 0], ![1, 1], ![2, 1]} : Finset _) := by
      intro h; rcases Finset.mem_insert.mp h with h | h
      · exact absurd (congrFun h 0) (by decide)
      · rcases Finset.mem_insert.mp h with h | h
        · exact absurd (congrFun h 1) (by decide)
        · exact absurd (congrFun (Finset.mem_singleton.mp h) 0) (by decide)
    have hc2 : (![2, 0] : Fin 2 → ℕ) ∉ ({![1, 1], ![2, 1]} : Finset _) := by
      intro h; rcases Finset.mem_insert.mp h with h | h
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun (Finset.mem_singleton.mp h) 1) (by decide)
    have hc3 : (![1, 1] : Fin 2 → ℕ) ∉ ({![2, 1]} : Finset _) := by
      intro h; exact absurd (congrFun (Finset.mem_singleton.mp h) 0) (by decide)
    rw [Finset.card_insert_of_notMem hc1, Finset.card_insert_of_notMem hc2,
      Finset.card_insert_of_notMem hc3, Finset.card_singleton]
  · intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha
    · decide
    · rw [Finset.mem_singleton.mp ha]; decide

/-- Under the sharp coordinate-$i_0$ non-wraparound condition $a_{i_0} + b_{i_0} < q$ for all
$a \in D_A, b \in D_B$, and $d \le a_{i_0}$ for all $a \in D_A$, the $q$-reduced Minkowski sum of
`shiftCoordDown DA i₀ d` and $D_B$ equals `shiftCoordDown (minkowskiSumMod q DA DB) i₀ d`. -/
theorem minkowskiSumMod_shiftCoordDown {q ℓ : ℕ} {DA DB : Finset (Fin ℓ → ℕ)} {i₀ : Fin ℓ}
    {d : ℕ} (hbound : ∀ a ∈ DA, ∀ b ∈ DB, a i₀ + b i₀ < q) (hd : ∀ a ∈ DA, d ≤ a i₀) :
    minkowskiSumMod q (shiftCoordDown DA i₀ d) DB =
      shiftCoordDown (minkowskiSumMod q DA DB) i₀ d := by
  classical
  ext c; simp only [mem_minkowskiSumMod_iff, mem_shiftCoordDown_iff]; constructor
  · rintro ⟨a', ⟨a, ha, rfl⟩, b, hb, rfl⟩
    refine ⟨reduceExpVec q (a + b), ⟨a, ha, b, hb, rfl⟩, funext fun k ↦ ?_⟩
    by_cases hk : k = i₀
    · subst hk
      have h1 : a k + b k < q := hbound a ha b hb
      have h2 : d ≤ a k := hd a ha
      simp only [reduceExpVec_apply, Pi.add_apply, Function.update_self]
      rw [reduceExp_of_lt h1, reduceExp_of_lt (by omega)]
      omega
    · simp only [Function.update_of_ne hk, reduceExpVec_apply, Pi.add_apply]
  · rintro ⟨ab, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨Function.update a i₀ (a i₀ - d), ⟨a, ha, rfl⟩, b, hb, funext fun k ↦ ?_⟩
    by_cases hk : k = i₀
    · subst hk
      have h1 : a k + b k < q := hbound a ha b hb
      have h2 : d ≤ a k := hd a ha
      simp only [reduceExpVec_apply, Pi.add_apply, Function.update_self]
      rw [reduceExp_of_lt h1, reduceExp_of_lt (by omega)]
      omega
    · simp only [Function.update_of_ne hk, reduceExpVec_apply, Pi.add_apply]

/-- **Sharp Remark 3, part 1**: if $(D_A, D_B)$ is a solution to Problem 1 satisfying the sharp
coordinate-$i_0$ bound $a_{i_0} + b_{i_0} < q$ and $d \le a_{i_0}$ for all $a \in D_A, b \in D_B$,
then shifting $D_A$ downward by $d$ in coordinate $i_0$ yields another solution to Problem 1 with
the same parameters $(q, \ell, m, n)$. -/
theorem isPolyCodeSolution_shiftCoordDown {q ℓ m n : ℕ} {DA DB : Finset (Fin ℓ → ℕ)}
    {i₀ : Fin ℓ} {d : ℕ} (hsol : IsPolyCodeSolution q ℓ m n DA DB)
    (hbound : ∀ a ∈ DA, ∀ b ∈ DB, a i₀ + b i₀ < q) (hd : ∀ a ∈ DA, d ≤ a i₀) :
    IsPolyCodeSolution q ℓ m n (shiftCoordDown DA i₀ d) DB := by
  classical
  rcases hsol with ⟨hDA, hDB, hcardA, hcardB, hcardSum⟩; refine ⟨?_, hDB, ?_, hcardB, ?_⟩
  · intro a' ha'; rcases mem_shiftCoordDown_iff.mp ha' with ⟨a, ha, rfl⟩
    rw [TauCeti.mem_reducedExponents_iff]; intro k
    have hak := TauCeti.mem_reducedExponents_iff.mp (hDA ha) k
    by_cases hk : k = i₀
    · subst hk; simp only [Function.update_self]; omega
    · simpa [Function.update_of_ne hk] using hak
  · rw [card_shiftCoordDown hd, hcardA]
  · rw [minkowskiSumMod_shiftCoordDown hbound hd, card_shiftCoordDown, hcardSum,
      card_shiftCoordDown hd]
    intro c hc
    rcases mem_minkowskiSumMod_iff.mp hc with ⟨a, ha, b, hb, rfl⟩
    have hlt := hbound a ha b hb
    have hda := hd a ha
    rw [reduceExpVec_apply, Pi.add_apply, reduceExp_of_lt hlt]; omega

/-- **Sharp Remark 3, part 2**: for nonempty $D_A, D_B \subseteq \mathbb{N}_{<q}^\ell$ with
$2 \le q$, if $a_{i_0} + b_{i_0} < q$ for all $a \in D_A, b \in D_B$ and $1 \le d \le a_{i_0}$ for
all $a \in D_A$, then shifting $D_A$ downward by $d$ in coordinate $i_0$ strictly increases the
footprint $\mathrm{FB}(D_A +_q D_B)$. -/
theorem setFootprint_lt_shiftCoordDown {q ℓ : ℕ} (hq : 2 ≤ q)
    {DA DB : Finset (Fin ℓ → ℕ)} {i₀ : Fin ℓ} {d : ℕ}
    (hA : DA ⊆ TauCeti.reducedExponents q ℓ) (hB : DB ⊆ TauCeti.reducedExponents q ℓ)
    (hDA_ne : DA.Nonempty) (hDB_ne : DB.Nonempty)
    (hbound : ∀ a ∈ DA, ∀ b ∈ DB, a i₀ + b i₀ < q) (hd_pos : 1 ≤ d)
    (hd : ∀ a ∈ DA, d ≤ a i₀) :
    setFootprint q (minkowskiSumMod q DA DB) <
      setFootprint q (minkowskiSumMod q (shiftCoordDown DA i₀ d) DB) := by
  classical
  rw [minkowskiSumMod_shiftCoordDown hbound hd]; let S := minkowskiSumMod q DA DB
  have hS_ne : S.Nonempty := minkowskiSumMod_nonempty hDA_ne hDB_ne
  have hS'_ne : (shiftCoordDown S i₀ d).Nonempty := by
    rcases hS_ne with ⟨c, hc⟩
    exact ⟨Function.update c i₀ (c i₀ - d), mem_shiftCoordDown_iff.mpr ⟨c, hc, rfl⟩⟩
  rw [setFootprint_of_nonempty hS'_ne, Finset.lt_inf'_iff]
  intro c' hc'; rcases mem_shiftCoordDown_iff.mp hc' with ⟨c, hc, rfl⟩
  refine lt_of_le_of_lt (setFootprint_le_pointFootprint hc) ?_
  have hS_sub : S ⊆ TauCeti.reducedExponents q ℓ :=
    minkowskiSumMod_subset_reducedExponents hq hA hB
  have hlt_q : ∀ k, c k < q := fun k ↦ TauCeti.mem_reducedExponents_iff.mp (hS_sub hc) k
  rcases mem_minkowskiSumMod_iff.mp hc with ⟨a, ha, b, hb, hc_eq⟩
  have hci₀_eq : c i₀ = a i₀ + b i₀ := by
    rw [← hc_eq, reduceExpVec_apply, Pi.add_apply, reduceExp_of_lt (hbound a ha b hb)]
  have hdc : d ≤ c i₀ := by have := hd a ha; omega
  rw [pointFootprint_def, pointFootprint_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have herase : ∏ x ∈ Finset.univ.erase i₀, (q - Function.update c i₀ (c i₀ - d) x) =
      ∏ x ∈ Finset.univ.erase i₀, (q - c x) :=
    Finset.prod_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [herase, Function.update_self]
  have hprod_pos : 0 < ∏ x ∈ Finset.univ.erase i₀, (q - c x) :=
    Nat.pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun x _ ↦ by have := hlt_q x; omega)
  have hfactor_lt : q - c i₀ < q - (c i₀ - d) := by have := hlt_q i₀; omega
  exact Nat.mul_lt_mul_of_pos_right hfactor_lt hprod_pos

/-- The hyperbolic footprint upper bound
$\xi(q, \ell, m, n) = \max \{F \in \{0, \ldots, q^\ell\} \mid
|\mathrm{Hyp}_q(F, \ell)| \ge m n\}$. -/
def polyBoundXi (q ℓ m n : ℕ) : ℕ :=
  ((Finset.range (q ^ ℓ + 1)).filter (fun F ↦ m * n ≤ #(hyperbolicSet q F ℓ))).sup id

/-- Definitional formula for `polyBoundXi`. -/
theorem polyBoundXi_def (q ℓ m n : ℕ) :
    polyBoundXi q ℓ m n =
      ((Finset.range (q ^ ℓ + 1)).filter (fun F ↦ m * n ≤ #(hyperbolicSet q F ℓ))).sup id :=
  (rfl)

/-- If $F \le q^\ell$ and $m n \le |\mathrm{Hyp}_q(F, \ell)|$, then $F \le \xi(q, \ell, m, n)$. -/
theorem le_polyBoundXi {q ℓ m n F : ℕ} (hF : F ≤ q ^ ℓ) (hcard : m * n ≤ #(hyperbolicSet q F ℓ)) :
    F ≤ polyBoundXi q ℓ m n :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcard⟩)

/-- Specification of `polyBoundXi`: when $1 \le m n \le q^\ell$, the value
$\xi = \mathrm{polyBoundXi}\, q\, \ell\, m\, n$ satisfies $|\mathrm{Hyp}_q(\xi, \ell)| \ge m n$,
and every $F > \xi$ satisfies $|\mathrm{Hyp}_q(F, \ell)| < m n$. -/
theorem polyBoundXi_spec {q ℓ m n : ℕ} (hpos : 1 ≤ m * n) (hle : m * n ≤ q ^ ℓ) :
    m * n ≤ #(hyperbolicSet q (polyBoundXi q ℓ m n) ℓ) ∧
      ∀ F > polyBoundXi q ℓ m n, #(hyperbolicSet q F ℓ) < m * n := by
  let S := (Finset.range (q ^ ℓ + 1)).filter (fun F ↦ m * n ≤ #(hyperbolicSet q F ℓ))
  have h0_eq : hyperbolicSet q 0 ℓ = TauCeti.reducedExponents q ℓ := by
    ext a; simp [mem_hyperbolicSet_iff]
  have hS_ne : S.Nonempty := ⟨0, by
    rw [Finset.mem_filter, Finset.mem_range, h0_eq, TauCeti.card_reducedExponents]
    exact ⟨by omega, hle⟩⟩
  have hsup_eq : polyBoundXi q ℓ m n = S.sup' hS_ne id := (Finset.sup'_eq_sup hS_ne id).symm
  obtain ⟨F₀, hF₀_mem, hF₀_eq⟩ := Finset.exists_mem_eq_sup' hS_ne id
  change S.sup' hS_ne id = F₀ at hF₀_eq
  refine ⟨by rw [hsup_eq, hF₀_eq]; exact (Finset.mem_filter.mp hF₀_mem).2, fun F hF ↦ ?_⟩
  by_contra hge; push Not at hge
  have hF_le_pow : F ≤ q ^ ℓ := by
    by_contra hgt; push Not at hgt
    rw [hyperbolicSet_eq_empty_of_gt hgt, Finset.card_empty] at hge; omega
  have hle_xi := le_polyBoundXi hF_le_pow hge; omega

/-- Fast characterization of `polyBoundXi`: if $F \le q^\ell$,
$m n \le |\mathrm{Hyp}_q(F, \ell)|$, and $|\mathrm{Hyp}_q(F + 1, \ell)| < m n$, then
$\xi(q, \ell, m, n) = F$. -/
theorem polyBoundXi_eq_of_card {q ℓ m n F : ℕ} (hF : F ≤ q ^ ℓ)
    (hle : m * n ≤ #(hyperbolicSet q F ℓ)) (hgt : #(hyperbolicSet q (F + 1) ℓ) < m * n) :
    polyBoundXi q ℓ m n = F := by
  refine le_antisymm ?_ (le_polyBoundXi hF hle)
  unfold polyBoundXi
  refine Finset.sup_le fun G hG ↦ ?_
  have hG_card : m * n ≤ #(hyperbolicSet q G ℓ) := (Finset.mem_filter.mp hG).2
  by_contra hlt; push Not at hlt; dsimp only [id] at hlt
  have hsub := Finset.card_le_card (hyperbolicSet_anti (q := q) (ℓ := ℓ) (by omega : F + 1 ≤ G))
  omega

/-- For any solution $(D_A, D_B)$ to Problem 1 with $2 \le q$, the hyperbolic set at threshold
$\mathrm{FB}(D_A +_q D_B)$ has cardinality at least $m n$. -/
theorem mul_le_card_hyperbolicSet_setFootprint {q ℓ m n : ℕ} {DA DB : Finset (Fin ℓ → ℕ)}
    (hq : 2 ≤ q) (hsol : IsPolyCodeSolution q ℓ m n DA DB) :
    m * n ≤ #(hyperbolicSet q (setFootprint q (minkowskiSumMod q DA DB)) ℓ) := by
  rcases hsol with ⟨hDA, hDB, hcardA, hcardB, hcardSum⟩
  have hle := card_le_card_hyperbolicSet_setFootprint
    (minkowskiSumMod_subset_reducedExponents hq hDA hDB)
  rw [hcardSum, hcardA, hcardB] at hle; exact hle

/-- **Proposition 1, footprint bound**: for any solution
$(D_A, D_B)$ to Problem 1 with $2 \le q$, $\mathrm{FB}(D_A +_q D_B) \le \xi(q, \ell, m, n)$. -/
theorem setFootprint_le_polyBoundXi {q ℓ m n : ℕ} {DA DB : Finset (Fin ℓ → ℕ)} (hq : 2 ≤ q)
    (hsol : IsPolyCodeSolution q ℓ m n DA DB) :
    setFootprint q (minkowskiSumMod q DA DB) ≤ polyBoundXi q ℓ m n :=
  le_polyBoundXi (setFootprint_le_pow _) (mul_le_card_hyperbolicSet_setFootprint hq hsol)

/-- **Proposition 1, recovery threshold lower bound**: for any solution $(D_A, D_B)$ to Problem 1
with $2 \le q$, $q^\ell - \xi(q, \ell, m, n) + 1 \le \mathrm{recoveryThreshold}\, q\, \ell\,
(D_A +_q D_B)$. -/
theorem sub_polyBoundXi_add_one_le_recoveryThreshold {q ℓ m n : ℕ} {DA DB : Finset (Fin ℓ → ℕ)}
    (hq : 2 ≤ q) (hsol : IsPolyCodeSolution q ℓ m n DA DB) :
    q ^ ℓ - polyBoundXi q ℓ m n + 1 ≤ recoveryThreshold q ℓ (minkowskiSumMod q DA DB) := by
  have hle := setFootprint_le_polyBoundXi hq hsol
  rw [recoveryThreshold_def]; omega

/-- Joint non-vacuity witness for `IsPolyCodeSolution` and `IsOptimalPolyCodeSolution`: over
$q = 5, \ell = 1, m = 2, n = 2$, $D_A = \{0, 1\}$ and $D_B = \{0, 2\}$ form an optimal solution
with $\mathrm{FB}(D_A +_5 D_B) = \xi(5, 1, 2, 2) = 2$. -/
theorem isOptimalPolyCodeSolution_nonvacuity :
    let DA : Finset (Fin 1 → ℕ) := {![0], ![1]}
    let DB : Finset (Fin 1 → ℕ) := {![0], ![2]}
    IsOptimalPolyCodeSolution 5 1 2 2 DA DB ∧
      setFootprint 5 (minkowskiSumMod 5 DA DB) = 2 := by
  intro DA DB
  have hsum : minkowskiSumMod 5 DA DB = {![0], ![1], ![2], ![3]} := by
    ext c; simp only [mem_minkowskiSumMod_iff, Finset.mem_insert, Finset.mem_singleton, DA, DB]
    constructor
    · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
      · left; ext i; rw [Fin.eq_zero i]
        simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide
      · right; right; left; ext i; rw [Fin.eq_zero i]
        simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide
      · right; left; ext i; rw [Fin.eq_zero i]
        simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide
      · right; right; right; ext i; rw [Fin.eq_zero i]
        simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨![0], Or.inl rfl, ![0], Or.inl rfl, ?_⟩
        ext i; rw [Fin.eq_zero i]; simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]
        decide
      · refine ⟨![1], Or.inr rfl, ![0], Or.inl rfl, ?_⟩
        ext i; rw [Fin.eq_zero i]; simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]
        decide
      · refine ⟨![0], Or.inl rfl, ![2], Or.inr rfl, ?_⟩
        ext i; rw [Fin.eq_zero i]; simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]
        decide
      · refine ⟨![1], Or.inr rfl, ![2], Or.inr rfl, ?_⟩
        ext i; rw [Fin.eq_zero i]; simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]
        decide
  have hcardA : #DA = 2 := by
    have hne : (![0] : Fin 1 → ℕ) ∉ ({![1]} : Finset _) := fun h ↦
      absurd (congrFun (Finset.mem_singleton.mp h) 0) (by decide)
    rw [Finset.card_insert_of_notMem hne, Finset.card_singleton]
  have hcardB : #DB = 2 := by
    have hne : (![0] : Fin 1 → ℕ) ∉ ({![2]} : Finset _) := fun h ↦
      absurd (congrFun (Finset.mem_singleton.mp h) 0) (by decide)
    rw [Finset.card_insert_of_notMem hne, Finset.card_singleton]
  have hcardS : #(minkowskiSumMod 5 DA DB) = 4 := by
    rw [hsum]
    have h0 : (![0] : Fin 1 → ℕ) ∉ ({![1], ![2], ![3]} : Finset _) := by
      intro h; rcases Finset.mem_insert.mp h with h | h
      · exact absurd (congrFun h 0) (by decide)
      · rcases Finset.mem_insert.mp h with h | h
        · exact absurd (congrFun h 0) (by decide)
        · exact absurd (congrFun (Finset.mem_singleton.mp h) 0) (by decide)
    have h1 : (![1] : Fin 1 → ℕ) ∉ ({![2], ![3]} : Finset _) := by
      intro h; rcases Finset.mem_insert.mp h with h | h
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun (Finset.mem_singleton.mp h) 0) (by decide)
    have h2 : (![2] : Fin 1 → ℕ) ∉ ({![3]} : Finset _) := by
      intro h; exact absurd (congrFun (Finset.mem_singleton.mp h) 0) (by decide)
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hsol : IsPolyCodeSolution 5 1 2 2 DA DB := by
    refine ⟨?_, ?_, hcardA, hcardB, by rw [hcardS, hcardA, hcardB]⟩
    · intro a ha; rw [TauCeti.mem_reducedExponents_iff]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · intro i; rw [Fin.eq_zero i]; decide
      · rw [Finset.mem_singleton.mp ha]; intro i; rw [Fin.eq_zero i]; decide
    · intro b hb; rw [TauCeti.mem_reducedExponents_iff]
      rcases Finset.mem_insert.mp hb with rfl | hb
      · intro i; rw [Fin.eq_zero i]; decide
      · rw [Finset.mem_singleton.mp hb]; intro i; rw [Fin.eq_zero i]; decide
  have hfp : setFootprint 5 (minkowskiSumMod 5 DA DB) = 2 := by
    refine le_antisymm ?_ ?_
    · have hmem : (![3] : Fin 1 → ℕ) ∈ minkowskiSumMod 5 DA DB := by rw [hsum]; simp
      have hle := setFootprint_le_pointFootprint (q := 5) hmem
      have hpf : pointFootprint 5 (![3] : Fin 1 → ℕ) = 2 := by
        rw [pointFootprint_def, Fin.prod_univ_one]; decide
      omega
    · rw [hsum, le_setFootprint_iff ⟨![0], Finset.mem_insert_self _ _⟩]
      intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc
      · rw [pointFootprint_def, Fin.prod_univ_one]; decide
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · rw [pointFootprint_def, Fin.prod_univ_one]; decide
        · rcases Finset.mem_insert.mp hc with rfl | hc
          · rw [pointFootprint_def, Fin.prod_univ_one]; decide
          · rw [Finset.mem_singleton.mp hc, pointFootprint_def, Fin.prod_univ_one]; decide
  have hcard_hyp3 : #(hyperbolicSet 5 3 1) < 2 * 2 := by
    have hbij : #(hyperbolicSet 5 3 1) = #{0, 1, 2} := by
      refine Finset.card_bij (fun a _ ↦ a 0) ?_
        (fun a₁ _ a₂ _ heq ↦ by ext i; rw [Fin.eq_zero i]; exact heq) ?_
      · intro a ha
        rcases mem_hyperbolicSet_iff.mp ha with ⟨ha1, ha2⟩
        have ha0 := TauCeti.mem_reducedExponents_iff.mp ha1 0
        rw [pointFootprint_def, Fin.prod_univ_one] at ha2
        have : a 0 = 0 ∨ a 0 = 1 ∨ a 0 = 2 := by omega
        rcases this with h | h | h <;> simp [h]
      · intro x hx
        refine ⟨fun _ ↦ x, mem_hyperbolicSet_iff.mpr ⟨TauCeti.mem_reducedExponents_iff.mpr ?_,
          ?_⟩, rfl⟩
        · intro i; rcases Finset.mem_insert.mp hx with rfl | hx
          · decide
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · decide
            · rw [Finset.mem_singleton.mp hx]; decide
        · rw [pointFootprint_def, Fin.prod_univ_one]
          rcases Finset.mem_insert.mp hx with rfl | hx
          · decide
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · decide
            · rw [Finset.mem_singleton.mp hx]
    rw [hbij]; decide
  have hxi : polyBoundXi 5 1 2 2 = 2 :=
    polyBoundXi_eq_of_card (by decide)
      (by have h := mul_le_card_hyperbolicSet_setFootprint (by decide) hsol; rw [hfp] at h; exact h)
      hcard_hyp3
  refine ⟨⟨hsol, fun DA' DB' hsol' ↦ ?_⟩, hfp⟩
  have hle := setFootprint_le_polyBoundXi (by decide) hsol'
  omega

end Papers.arxiv_2411_19065
