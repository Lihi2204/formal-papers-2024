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

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Multivariate Matdot Codes for Distributed Matrix Multiplication

This module formalizes Sections 4 and 4.1 of Adrián Fidalgo-Díaz and Umberto Martínez-Peñas,
*Distributed matrix multiplication with straggler tolerance over very small fields*
(`arXiv:2411.19065v1`), including:

* Multivariate matdot block-matrix encodings (`evalMatdotMatrixA`, `evalMatdotMatrixB`,
  `workerMatdotProduct`), coefficient recovery of $A B = \sum_{i=1}^m A_i B_i$
  (`matdotSumProduct_eq_monomialFunBasis_repr`), and constructive right-inverse matrix decoding
  (`matdotDecodeMatrix`, `matdotDecodeMatrix_eq_sum_of_rightInverse`,
  `exists_matdotDecode_rightInverse`, `eq_sum_of_workerMatdotProduct_eq_on_points`).
* Problem 2 (`IsMatdotSolution`, `IsUnreducedMatdotSolution`, `IsOptimalMatdotSolution`), exact
  $m$-pair equivalence (`isMatdotSolution_iff_exists_inj_pairs`), coordinate vanishing
  (`eq_zero_of_isMatdotSolution_of_target_eq_zero`), and Remark 8 coordinate projection
  (`dropCoord`, `isMatdotSolution_dropCoord`, `setFootprint_dropCoordSet`,
  `recoveryThreshold_dropCoordSet_lt`, `remark8_footprint_not_preserved`).
* Section 4.1 Construction 4 (`boxMatdotSet`, `boxMatdotTarget`, `boxMatdot_isMatdotSolution`,
  `boxMatdot_setFootprint_minkowskiSumMod`, `boxMatdot_two_isOptimalMatdotSolution`) and
  Proposition 5 (`coordSupport`, `matdot_setFootprint_two`,
  `matdot_setFootprint_two_of_full_support`).

Section 4.2 (Lemma 2, Propositions 6–8, and Construction 5) is formalized in
`Papers.arxiv_2411_19065.MatdotHalfHyperbolic` and
`Papers.arxiv_2411_19065.MatdotCardinality`.

## Source correspondence

* Section 4 (`\label{problem:matdot}`, lines 451–495).
* Section 4.1 (`\label{construction:box_matdot}`, lines 497–529).

## Formalization Notes

* Section 4, Remark 8 (`\label{remark:useless_variables}`, `main.tex` lines 491–493): claims that
  projecting onto $[\ell] \setminus \{i\}$ when $d_i = 0$ "maintains the footprint". Dropping a
  zero coordinate removes a factor of $q$ from $\mathrm{FB}$, so $\mathrm{FB}_{\mathrm{old}} =
  q \cdot \mathrm{FB}_{\mathrm{new}}$ (`setFootprint_dropCoordSet`,
  `remark8_footprint_not_preserved`). The recovery threshold still decreases strictly whenever
  $q \ge 2$ and the projected footprint is below $q^{\ell - 1}$
  (`recoveryThreshold_dropCoordSet_lt`).
-/

public section

noncomputable section

open Finset MvPolynomial Submodule
open scoped BigOperators MonomialOrder

namespace Papers.arxiv_2411_19065

/-! ### Part 1. Multivariate matdot encodings, constructive decoding, Problem 2, and Remark 8 -/

/-- Multivariate matdot encoding $p_A(P) = \sum_{i=1}^m P^{a_i} A_i$ of an $m$-tuple of column
blocks $A_i \in F^{r \times s'}$ at an evaluation point $P \in F^\ell$. -/
def evalMatdotMatrixA {F : Type*} [CommRing F] {m r s' ℓ : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin s') F) (a : Fin m → (Fin ℓ → ℕ)) (P : Fin ℓ → F) :
    Matrix (Fin r) (Fin s') F :=
  ∑ i : Fin m, TauCeti.monomialFun F (a i) P • A i

/-- Definitional formula for `evalMatdotMatrixA`. -/
theorem evalMatdotMatrixA_def {F : Type*} [CommRing F] {m r s' ℓ : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin s') F) (a : Fin m → (Fin ℓ → ℕ)) (P : Fin ℓ → F) :
    evalMatdotMatrixA A a P = ∑ i : Fin m, TauCeti.monomialFun F (a i) P • A i := (rfl)

/-- Entrywise evaluation of `evalMatdotMatrixA`. -/
@[simp, grind =]
theorem evalMatdotMatrixA_apply {F : Type*} [CommRing F] {m r s' ℓ : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin s') F) (a : Fin m → (Fin ℓ → ℕ)) (P : Fin ℓ → F)
    (u : Fin r) (w : Fin s') :
    evalMatdotMatrixA A a P u w = ∑ i : Fin m, TauCeti.monomialFun F (a i) P * A i u w := by
  simp [evalMatdotMatrixA, Matrix.sum_apply]

/-- Multivariate matdot encoding $p_B(P) = \sum_{j=1}^m P^{b_j} B_j$ of an $m$-tuple of row
blocks $B_j \in F^{s' \times t}$ at an evaluation point $P \in F^\ell$. -/
def evalMatdotMatrixB {F : Type*} [CommRing F] {m s' t ℓ : ℕ}
    (B : Fin m → Matrix (Fin s') (Fin t) F) (b : Fin m → (Fin ℓ → ℕ)) (P : Fin ℓ → F) :
    Matrix (Fin s') (Fin t) F :=
  ∑ j : Fin m, TauCeti.monomialFun F (b j) P • B j

/-- Definitional formula for `evalMatdotMatrixB`. -/
theorem evalMatdotMatrixB_def {F : Type*} [CommRing F] {m s' t ℓ : ℕ}
    (B : Fin m → Matrix (Fin s') (Fin t) F) (b : Fin m → (Fin ℓ → ℕ)) (P : Fin ℓ → F) :
    evalMatdotMatrixB B b P = ∑ j : Fin m, TauCeti.monomialFun F (b j) P • B j := (rfl)

/-- Entrywise evaluation of `evalMatdotMatrixB`. -/
@[simp, grind =]
theorem evalMatdotMatrixB_apply {F : Type*} [CommRing F] {m s' t ℓ : ℕ}
    (B : Fin m → Matrix (Fin s') (Fin t) F) (b : Fin m → (Fin ℓ → ℕ)) (P : Fin ℓ → F)
    (w : Fin s') (v : Fin t) :
    evalMatdotMatrixB B b P w v = ∑ j : Fin m, TauCeti.monomialFun F (b j) P * B j w v := by
  simp [evalMatdotMatrixB, Matrix.sum_apply]

/-- The worker node matrix product $h(P) = p_A(P) p_B(P) \in F^{r \times t}$ in a multivariate
matdot code at evaluation point $P \in F^\ell$. -/
def workerMatdotProduct {F : Type*} [CommRing F] {m r s' t ℓ : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin s') F) (B : Fin m → Matrix (Fin s') (Fin t) F)
    (a b : Fin m → (Fin ℓ → ℕ)) (P : Fin ℓ → F) : Matrix (Fin r) (Fin t) F :=
  evalMatdotMatrixA A a P * evalMatdotMatrixB B b P

/-- Definitional formula for `workerMatdotProduct`. -/
theorem workerMatdotProduct_def {F : Type*} [CommRing F] {m r s' t ℓ : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin s') F) (B : Fin m → Matrix (Fin s') (Fin t) F)
    (a b : Fin m → (Fin ℓ → ℕ)) (P : Fin ℓ → F) :
    workerMatdotProduct A B a b P = evalMatdotMatrixA A a P * evalMatdotMatrixB B b P := (rfl)

/-- Bilinear expansion of `workerMatdotProduct` over all block pairs $(i, j) \in \mathrm{Fin}\, m
\times \mathrm{Fin}\, m$. -/
theorem workerMatdotProduct_eq_sum {F : Type*} [CommRing F] {m r s' t ℓ : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin s') F) (B : Fin m → Matrix (Fin s') (Fin t) F)
    (a b : Fin m → (Fin ℓ → ℕ)) (P : Fin ℓ → F) :
    workerMatdotProduct A B a b P =
      ∑ i : Fin m, ∑ j : Fin m,
        (TauCeti.monomialFun F (a i) P * TauCeti.monomialFun F (b j) P) • (A i * B j) := by
  rw [workerMatdotProduct_def, evalMatdotMatrixA_def, evalMatdotMatrixB_def, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Over a finite field $F$, for reduced exponents $a_i, b_j \in \mathbb{N}_{<|F|}^\ell$,
`workerMatdotProduct` expands using the reduced monomials $P^{(a_i + b_j)_{|F|}}$. -/
theorem workerMatdotProduct_eq_sum_reduced {F : Type*} [Field F] [Fintype F] {m r s' t ℓ : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin s') F) (B : Fin m → Matrix (Fin s') (Fin t) F)
    {a b : Fin m → (Fin ℓ → ℕ)}
    (ha : ∀ i : Fin m, a i ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : ∀ j : Fin m, b j ∈ TauCeti.reducedExponents (Fintype.card F) ℓ) (P : Fin ℓ → F) :
    workerMatdotProduct A B a b P =
      ∑ i : Fin m, ∑ j : Fin m,
        TauCeti.monomialFun F (reduceExpVec (Fintype.card F) (a i + b j)) P • (A i * B j) := by
  rw [workerMatdotProduct_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul := congrFun (monomialFun_mul_eq_monomialFun_reduceExpVec (ha i) (hb j)) P
  rw [Pi.mul_apply] at hmul; rw [hmul]

/-- Entrywise expansion of `workerMatdotProduct`. -/
theorem workerMatdotProduct_apply {F : Type*} [CommRing F] {m r s' t ℓ : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin s') F) (B : Fin m → Matrix (Fin s') (Fin t) F)
    (a b : Fin m → (Fin ℓ → ℕ)) (P : Fin ℓ → F) (u : Fin r) (v : Fin t) :
    workerMatdotProduct A B a b P u v =
      ∑ i : Fin m, ∑ j : Fin m,
        (TauCeti.monomialFun F (a i) P * TauCeti.monomialFun F (b j) P) * (A i * B j) u v := by
  rw [workerMatdotProduct_eq_sum]; simp [Matrix.sum_apply]

/-- **Matdot Coefficient Recovery**: over a finite field $F$ with $q = |F|$, if $a, b :
\mathrm{Fin}\, m \to \mathbb{N}_{<q}^\ell$ and $d \in \mathbb{N}_{<q}^\ell$ satisfy
$(a_i + b_j)_q = d \iff i = j$, then the coefficient of $x^d$ in the reduced monomial expansion of
$P \mapsto (p_A(P) p_B(P))_{u, v}$ equals $(\sum_{i=1}^m A_i B_i)_{u, v}$. -/
theorem matdotSumProduct_eq_monomialFunBasis_repr {F : Type*} [Field F] [Fintype F]
    {m r s' t ℓ : ℕ} (A : Fin m → Matrix (Fin r) (Fin s') F)
    (B : Fin m → Matrix (Fin s') (Fin t) F) (a b : Fin m → (Fin ℓ → ℕ))
    (ha : ∀ i : Fin m, a i ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : ∀ j : Fin m, b j ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (d : {c // c ∈ TauCeti.reducedExponents (Fintype.card F) ℓ})
    (hd : ∀ i j : Fin m, reduceExpVec (Fintype.card F) (a i + b j) = d.1 ↔ i = j)
    (u : Fin r) (v : Fin t) :
    (TauCeti.monomialFunBasis F ℓ).repr (fun P ↦ workerMatdotProduct A B a b P u v) d =
      (∑ i : Fin m, A i * B i) u v := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let M : Fin m → Fin m → F := fun i j ↦ (A i * B j) u v
  let c : Fin m → Fin m → {c // c ∈ TauCeti.reducedExponents (Fintype.card F) ℓ} :=
    fun i j ↦ ⟨reduceExpVec (Fintype.card F) (a i + b j),
      reduceExpVec_add_mem_reducedExponents hq (ha i) (hb j)⟩
  have hfun : (fun P ↦ workerMatdotProduct A B a b P u v) =
      ∑ i : Fin m, ∑ j : Fin m, M i j • TauCeti.monomialFunBasis F ℓ (c i j) := by
    ext P; rw [workerMatdotProduct_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, TauCeti.monomialFunBasis_apply, smul_eq_mul, M, c]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul := congrFun (monomialFun_mul_eq_monomialFun_reduceExpVec (ha i) (hb j)) P
    simp only [Pi.mul_apply] at hmul; rw [← hmul, mul_comm]
  have hsum_apply : ∀ (s : Finset (Fin m))
      (f : Fin m → ({c // c ∈ TauCeti.reducedExponents (Fintype.card F) ℓ} →₀ F)),
      (∑ x ∈ s, f x) d = ∑ x ∈ s, f x d := by
    intro s f; induction s using Finset.cons_induction with
    | empty => rfl
    | cons x s hxs ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]
  have hrepr :
      (TauCeti.monomialFunBasis F ℓ).repr (fun P ↦ workerMatdotProduct A B a b P u v) d =
        ∑ i : Fin m, ∑ j : Fin m, M i j * (if c i j = d then (1 : F) else 0) := by
    rw [hfun, map_sum, hsum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, hsum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
  rw [hrepr]
  have hinner : ∀ i : Fin m,
      (∑ j : Fin m, M i j * (if c i j = d then (1 : F) else 0)) = M i i := by
    intro i; rw [Fintype.sum_eq_single i]
    · rw [ite_eq_left (Subtype.ext ((hd i i).mpr rfl)), mul_one]
    · intro j hji
      have hne : c i j ≠ d := fun h ↦ hji ((hd i j).mp (congrArg Subtype.val h)).symm
      rw [ite_eq_right hne, mul_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Matrix.sum_apply]

/-- Master-node linear matdot decoder: given worker evaluations
`Y : Fin N → Matrix (Fin r) (Fin t) F` and a right-inverse matrix `R : Matrix (Fin N) (Fin κ) F`,
extracts the `d_idx`-th monomial coefficient matrix $\sum_{w=1}^N R_{w, d_{\mathrm{idx}}} Y_w$. -/
def matdotDecodeMatrix {F : Type*} [CommRing F] {r t N κ : ℕ}
    (Y : Fin N → Matrix (Fin r) (Fin t) F) (R : Matrix (Fin N) (Fin κ) F) (d_idx : Fin κ) :
    Matrix (Fin r) (Fin t) F :=
  ∑ w : Fin N, R w d_idx • Y w

/-- Definitional formula for `matdotDecodeMatrix`. -/
theorem matdotDecodeMatrix_def {F : Type*} [CommRing F] {r t N κ : ℕ}
    (Y : Fin N → Matrix (Fin r) (Fin t) F) (R : Matrix (Fin N) (Fin κ) F) (d_idx : Fin κ) :
    matdotDecodeMatrix Y R d_idx = ∑ w : Fin N, R w d_idx • Y w := (rfl)

/-- Matdot matrix decoding soundness: when $G R = I_\kappa$ for the interpolation matrix $G$ of
basis monomials `c : Fin κ → (Fin ℓ → ℕ)` at evaluation points $P$, and every reduced pair sum
`(a i + b j)_q` maps to `c (idx i j)` with `idx i j = d_idx ↔ i = j`, `matdotDecodeMatrix`
recovers $\sum_{i=1}^m A_i B_i =
(\mathrm{fromColBlocks}\, A) \cdot (\mathrm{fromRowBlocks}\, B)$. -/
theorem matdotDecodeMatrix_eq_sum_of_rightInverse {F : Type*} [Field F] [Fintype F]
    {m r s' t ℓ N κ : ℕ} (A : Fin m → Matrix (Fin r) (Fin s') F)
    (B : Fin m → Matrix (Fin s') (Fin t) F) {a b : Fin m → (Fin ℓ → ℕ)}
    (ha : ∀ i, a i ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : ∀ j, b j ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    {c : Fin κ → (Fin ℓ → ℕ)} (idx : Fin m → Fin m → Fin κ) (d_idx : Fin κ)
    (hidx : ∀ i j, c (idx i j) = reduceExpVec (Fintype.card F) (a i + b j))
    (hidx_eq : ∀ i j, idx i j = d_idx ↔ i = j) {P : Fin N → (Fin ℓ → F)}
    (R : Matrix (Fin N) (Fin κ) F)
    (hR : interpMatrix (fun k ↦ MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (c k)) (1 : F)) P * R = 1) :
    matdotDecodeMatrix (fun w ↦ workerMatdotProduct A B a b (P w)) R d_idx =
        ∑ i : Fin m, A i * B i ∧
      matdotDecodeMatrix (fun w ↦ workerMatdotProduct A B a b (P w)) R d_idx =
        fromColBlocks A * fromRowBlocks B := by
  have hsum :
      matdotDecodeMatrix (fun w ↦ workerMatdotProduct A B a b (P w)) R d_idx =
        ∑ i : Fin m, A i * B i := by
    ext u v
    have hGR : ∀ k' : Fin κ,
        ∑ w : Fin N, TauCeti.monomialFun F (c k') (P w) * R w d_idx =
          if k' = d_idx then 1 else 0 := by
      intro k'
      have hmul := congrFun (congrFun hR k') d_idx
      simp only [Matrix.mul_apply, interpMatrix_apply, Matrix.one_apply] at hmul
      refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans hmul
      rw [← TauCeti.evalFuncLinearMap_apply F ℓ, TauCeti.evalFuncLinearMap_monomial_one]; simp
    simp only [matdotDecodeMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hexp : ∀ w : Fin N,
        R w d_idx * workerMatdotProduct A B a b (P w) u v =
          ∑ i : Fin m, ∑ j : Fin m,
            (TauCeti.monomialFun F (c (idx i j)) (P w) * R w d_idx) * (A i * B j) u v := by
      intro w; rw [workerMatdotProduct_eq_sum_reduced A B ha hb (P w)]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hidx i j]; ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    calc
      ∑ i : Fin m, ∑ w : Fin N, ∑ j : Fin m,
          (TauCeti.monomialFun F (c (idx i j)) (P w) * R w d_idx) * (A i * B j) u v
        = ∑ i : Fin m, ∑ j : Fin m, ∑ w : Fin N,
            (TauCeti.monomialFun F (c (idx i j)) (P w) * R w d_idx) * (A i * B j) u v :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m,
            (if idx i j = d_idx then (1 : F) else 0) * (A i * B j) u v := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, hGR (idx i j)]
      _ = ∑ i : Fin m, (A i * B i) u v := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_eq_single i]
          · rw [ite_eq_left ((hidx_eq i i).mpr rfl), one_mul]
          · intro j hji
            have hne : idx i j ≠ d_idx := fun h ↦ hji ((hidx_eq i j).mp h).symm
            rw [ite_eq_right hne, zero_mul]
  exact ⟨hsum, hsum.trans (fromColBlocks_mul_fromRowBlocks A B).symm⟩

/-- Constructive existence of a matdot right-inverse decoder whenever $1 \le m$ and $N$ is at
least the recovery threshold of $D_A +_q D_B$. -/
theorem exists_matdotDecode_rightInverse {F : Type*} [Field F] [Fintype F]
    {m r s' t ℓ N : ℕ} (hm : 1 ≤ m) {a b : Fin m → (Fin ℓ → ℕ)}
    (ha : ∀ i, a i ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : ∀ j, b j ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    {d : Fin ℓ → ℕ}
    (hd : ∀ i j : Fin m, reduceExpVec (Fintype.card F) (a i + b j) = d ↔ i = j)
    {P : Fin N → (Fin ℓ → F)} (hP : Function.Injective P)
    (hN : recoveryThreshold (Fintype.card F) ℓ
      (minkowskiSumMod (Fintype.card F) (Finset.univ.image a) (Finset.univ.image b)) ≤ N) :
    let q := Fintype.card F
    let S := minkowskiSumMod q (Finset.univ.image a) (Finset.univ.image b)
    ∃ (c : Fin #S → (Fin ℓ → ℕ)) (idx : Fin m → Fin m → Fin #S) (d_idx : Fin #S)
        (R : Matrix (Fin N) (Fin #S) F),
      (∀ i j, c (idx i j) = reduceExpVec q (a i + b j)) ∧ c d_idx = d ∧
      (∀ i j, idx i j = d_idx ↔ i = j) ∧
      (interpMatrix (fun k ↦ MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (c k)) (1 : F)) P * R = 1) ∧
      ∀ (A : Fin m → Matrix (Fin r) (Fin s') F) (B : Fin m → Matrix (Fin s') (Fin t) F),
        matdotDecodeMatrix (fun w ↦ workerMatdotProduct A B a b (P w)) R d_idx =
          fromColBlocks A * fromRowBlocks B := by
  classical
  intro q S
  have hDA_sub : Finset.univ.image a ⊆ TauCeti.reducedExponents q ℓ := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact ha i
  have hDB_sub : Finset.univ.image b ⊆ TauCeti.reducedExponents q ℓ := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩; exact hb j
  have hS_sub : S ⊆ TauCeti.reducedExponents q ℓ :=
    minkowskiSumMod_subset_reducedExponents Fintype.one_lt_card hDA_sub hDB_sub
  let i₀ : Fin m := ⟨0, hm⟩
  have hS_ne : S.Nonempty :=
    minkowskiSumMod_nonempty ⟨a i₀, Finset.mem_image_of_mem a (Finset.mem_univ i₀)⟩
      ⟨b i₀, Finset.mem_image_of_mem b (Finset.mem_univ i₀)⟩
  let basis := (monomialSubspaceBasis F hS_sub).reindex S.equivFin
  have hdelta : subspaceFootprintDelta F MonomialOrder.lex (monomialSubspace F S) < N := by
    rw [subspaceFootprintDelta_monomialSubspace_eq F MonomialOrder.lex hS_ne hS_sub]
    change recoveryThreshold (Fintype.card F) ℓ S ≤ N at hN
    rw [recoveryThreshold_def] at hN; omega
  obtain ⟨R, hR⟩ := exists_rightInverse_interpMatrix F MonomialOrder.lex
    (monomialSubspace F S) basis hP hdelta
  let c : Fin #S → (Fin ℓ → ℕ) := fun k ↦ (S.equivFin.symm k).1
  have hmem_S (i j : Fin m) : reduceExpVec q (a i + b j) ∈ S :=
    mem_minkowskiSumMod_iff.mpr ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i),
      b j, Finset.mem_image_of_mem b (Finset.mem_univ j), rfl⟩
  have hd_mem : d ∈ S := (hd i₀ i₀).mpr rfl ▸ hmem_S i₀ i₀
  let idx : Fin m → Fin m → Fin #S := fun i j ↦ S.equivFin ⟨reduceExpVec q (a i + b j), hmem_S i j⟩
  let d_idx : Fin #S := S.equivFin ⟨d, hd_mem⟩
  have hidx : ∀ i j, c (idx i j) = reduceExpVec q (a i + b j) := fun i j ↦ by simp [c, idx]
  have hcd : c d_idx = d := by simp [c, d_idx]
  have hidx_eq : ∀ i j, idx i j = d_idx ↔ i = j := fun i j ↦ by
    rw [← hd i j]; constructor
    · intro h; have := congrArg c h; rwa [hidx i j, hcd] at this
    · intro h; simp only [idx, d_idx]; congr 1; exact Subtype.ext h
  have hG_eq : interpMatrix (fun k ↦ MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (c k)) (1 : F)) P =
      interpMatrix (fun k ↦ (basis k).1.1) P := by
    ext k w; simp [basis, c, TauCeti.coe_reducedMvPolyBasis_apply]
  have hR' : interpMatrix (fun k ↦ MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (c k)) (1 : F)) P * R = 1 := by
    rw [hG_eq, hR]
  refine ⟨c, idx, d_idx, R, hidx, hcd, hidx_eq, hR', fun A B ↦ ?_⟩
  exact (matdotDecodeMatrix_eq_sum_of_rightInverse A B ha hb idx d_idx hidx hidx_eq R hR').2

/-- **Distributed Matrix Multiplication Recovery (Matdot)**: if $(a_i + b_j)_{|F|} = d \iff i = j$
and two block-matrix pairs produce identical worker matrix products on $N$ distinct worker points
with $N$ at least the recovery threshold of $D_A +_{|F|} D_B$, then they compute the same product
$A B = \sum_{i=1}^m A_i B_i$. -/
theorem eq_sum_of_workerMatdotProduct_eq_on_points {F : Type*} [Field F] [Fintype F]
    {m r s' t ℓ N : ℕ} (A A' : Fin m → Matrix (Fin r) (Fin s') F)
    (B B' : Fin m → Matrix (Fin s') (Fin t) F) {a b : Fin m → (Fin ℓ → ℕ)}
    (ha : ∀ i, a i ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : ∀ j, b j ∈ TauCeti.reducedExponents (Fintype.card F) ℓ) {d : Fin ℓ → ℕ}
    (hd : ∀ i j : Fin m, reduceExpVec (Fintype.card F) (a i + b j) = d ↔ i = j)
    {P : Fin N → (Fin ℓ → F)} (hP : Function.Injective P)
    (hN : recoveryThreshold (Fintype.card F) ℓ
      (minkowskiSumMod (Fintype.card F) (Finset.univ.image a) (Finset.univ.image b)) ≤ N)
    (hEq : ∀ w : Fin N, workerMatdotProduct A B a b (P w) = workerMatdotProduct A' B' a b (P w)) :
    fromColBlocks A * fromRowBlocks B = fromColBlocks A' * fromRowBlocks B' ∧
      ∑ i : Fin m, A i * B i = ∑ i : Fin m, A' i * B' i := by
  by_cases hm : 1 ≤ m
  · obtain ⟨c, idx, d_idx, R, hidx, _, hidx_eq, hR, _⟩ :=
      exists_matdotDecode_rightInverse (r := r) (s' := s') (t := t) hm ha hb hd hP hN
    have h1 := matdotDecodeMatrix_eq_sum_of_rightInverse A B ha hb idx d_idx hidx hidx_eq R hR
    have h2 := matdotDecodeMatrix_eq_sum_of_rightInverse A' B' ha hb idx d_idx hidx hidx_eq R hR
    have hdec : matdotDecodeMatrix (fun w ↦ workerMatdotProduct A B a b (P w)) R d_idx =
        matdotDecodeMatrix (fun w ↦ workerMatdotProduct A' B' a b (P w)) R d_idx := by
      simp only [matdotDecodeMatrix]; exact Finset.sum_congr rfl fun w _ ↦ by rw [hEq w]
    exact ⟨h1.2.symm.trans (hdec.trans h2.2), h1.1.symm.trans (hdec.trans h2.1)⟩
  · have hm0 : m = 0 := by omega
    subst hm0
    simp [fromColBlocks_mul_fromRowBlocks]

/-- A solution $(D_A, D_B, d)$ to Problem 2 with $q$-reduced exponent addition: $D_A, D_B
\subseteq \mathbb{N}_{<q}^\ell$ have cardinality $m$, $d \in \mathbb{N}_{<q}^\ell$, and there is
a bijection between $D_A$ and $D_B$ pairing each $a \in D_A$ with a unique $b \in D_B$ such that
$(a + b)_q = d$ (and vice versa). -/
def IsMatdotSolution (q ℓ m : ℕ) (DA DB : Finset (Fin ℓ → ℕ)) (d : Fin ℓ → ℕ) : Prop :=
  DA ⊆ TauCeti.reducedExponents q ℓ ∧ DB ⊆ TauCeti.reducedExponents q ℓ ∧
  d ∈ TauCeti.reducedExponents q ℓ ∧ #DA = m ∧ #DB = m ∧
  (∀ a ∈ DA, ∃! b, b ∈ DB ∧ reduceExpVec q (a + b) = d) ∧
  (∀ b ∈ DB, ∃! a, a ∈ DA ∧ reduceExpVec q (a + b) = d)

/-- Definitional formula for `IsMatdotSolution`. -/
theorem isMatdotSolution_def (q ℓ m : ℕ) (DA DB : Finset (Fin ℓ → ℕ)) (d : Fin ℓ → ℕ) :
    IsMatdotSolution q ℓ m DA DB d ↔
      DA ⊆ TauCeti.reducedExponents q ℓ ∧ DB ⊆ TauCeti.reducedExponents q ℓ ∧
      d ∈ TauCeti.reducedExponents q ℓ ∧ #DA = m ∧ #DB = m ∧
      (∀ a ∈ DA, ∃! b, b ∈ DB ∧ reduceExpVec q (a + b) = d) ∧
      (∀ b ∈ DB, ∃! a, a ∈ DA ∧ reduceExpVec q (a + b) = d) := Iff.rfl

/-- A solution $(D_A, D_B, d)$ to Problem 2 with unreduced exponent addition $a + b = d$. -/
def IsUnreducedMatdotSolution (q ℓ m : ℕ) (DA DB : Finset (Fin ℓ → ℕ)) (d : Fin ℓ → ℕ) : Prop :=
  DA ⊆ TauCeti.reducedExponents q ℓ ∧ DB ⊆ TauCeti.reducedExponents q ℓ ∧
  d ∈ TauCeti.reducedExponents q ℓ ∧ #DA = m ∧ #DB = m ∧
  (∀ a ∈ DA, ∃! b, b ∈ DB ∧ a + b = d) ∧
  (∀ b ∈ DB, ∃! a, a ∈ DA ∧ a + b = d)

/-- Definitional formula for `IsUnreducedMatdotSolution`. -/
theorem isUnreducedMatdotSolution_def (q ℓ m : ℕ) (DA DB : Finset (Fin ℓ → ℕ)) (d : Fin ℓ → ℕ) :
    IsUnreducedMatdotSolution q ℓ m DA DB d ↔
      DA ⊆ TauCeti.reducedExponents q ℓ ∧ DB ⊆ TauCeti.reducedExponents q ℓ ∧
      d ∈ TauCeti.reducedExponents q ℓ ∧ #DA = m ∧ #DB = m ∧
      (∀ a ∈ DA, ∃! b, b ∈ DB ∧ a + b = d) ∧
      (∀ b ∈ DB, ∃! a, a ∈ DA ∧ a + b = d) := Iff.rfl

/-- An optimal solution $(D_A, D_B, d)$ to Problem 2: a matdot solution maximizing $\mathrm{FB}(D_A
+_q D_B)$ among all solutions with parameters $(q, \ell, m)$. -/
def IsOptimalMatdotSolution (q ℓ m : ℕ) (DA DB : Finset (Fin ℓ → ℕ)) (d : Fin ℓ → ℕ) : Prop :=
  IsMatdotSolution q ℓ m DA DB d ∧
  ∀ DA' DB' d', IsMatdotSolution q ℓ m DA' DB' d' →
    setFootprint q (minkowskiSumMod q DA' DB') ≤ setFootprint q (minkowskiSumMod q DA DB)

/-- Definitional formula for `IsOptimalMatdotSolution`. -/
theorem isOptimalMatdotSolution_def (q ℓ m : ℕ) (DA DB : Finset (Fin ℓ → ℕ)) (d : Fin ℓ → ℕ) :
    IsOptimalMatdotSolution q ℓ m DA DB d ↔
      IsMatdotSolution q ℓ m DA DB d ∧
      ∀ DA' DB' d', IsMatdotSolution q ℓ m DA' DB' d' →
        setFootprint q (minkowskiSumMod q DA' DB') ≤ setFootprint q (minkowskiSumMod q DA DB) :=
  Iff.rfl

/-- Under `IsMatdotSolution q ℓ m DA DB d`, there are exactly $m$ pairs $(a, b) \in D_A \times D_B$
satisfying $(a + b)_q = d$. -/
theorem card_filter_eq_of_isMatdotSolution {q ℓ m : ℕ} {DA DB : Finset (Fin ℓ → ℕ)}
    {d : Fin ℓ → ℕ} (h : IsMatdotSolution q ℓ m DA DB d) :
    #((DA ×ˢ DB).filter (fun p ↦ reduceExpVec q (p.1 + p.2) = d)) = m := by
  rcases h with ⟨_, _, _, hcardA, _, huniqA, _⟩; rw [← hcardA]
  refine Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_prod, hp₁_sum⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂_prod, hp₂_sum⟩
    rcases Finset.mem_product.mp hp₁_prod with ⟨ha₁, hb₁⟩
    rcases Finset.mem_product.mp hp₂_prod with ⟨_, hb₂⟩
    exact Prod.ext heq ((huniqA p₁.1 ha₁).unique ⟨hb₁, hp₁_sum⟩ ⟨hb₂, heq ▸ hp₂_sum⟩)
  · intro a ha; obtain ⟨b, hb, hsum⟩ := (huniqA a ha).exists
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hsum⟩, rfl⟩

/-- Under `IsUnreducedMatdotSolution q ℓ m DA DB d`, there are exactly $m$ pairs
$(a, b) \in D_A \times D_B$ satisfying $a + b = d$. -/
theorem card_filter_eq_of_isUnreducedMatdotSolution {q ℓ m : ℕ} {DA DB : Finset (Fin ℓ → ℕ)}
    {d : Fin ℓ → ℕ} (h : IsUnreducedMatdotSolution q ℓ m DA DB d) :
    #((DA ×ˢ DB).filter (fun p ↦ p.1 + p.2 = d)) = m := by
  rcases h with ⟨_, _, _, hcardA, _, huniqA, _⟩; rw [← hcardA]
  refine Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_prod, hp₁_sum⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂_prod, hp₂_sum⟩
    rcases Finset.mem_product.mp hp₁_prod with ⟨ha₁, hb₁⟩
    rcases Finset.mem_product.mp hp₂_prod with ⟨_, hb₂⟩
    exact Prod.ext heq ((huniqA p₁.1 ha₁).unique ⟨hb₁, hp₁_sum⟩ ⟨hb₂, heq ▸ hp₂_sum⟩)
  · intro a ha; obtain ⟨b, hb, hsum⟩ := (huniqA a ha).exists
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hsum⟩, rfl⟩

/-- **Problem 2 Pair Equivalence (`main.tex` line 485)**: `IsMatdotSolution q ℓ m DA DB d` holds if
and only if `DA, DB` can be injectively enumerated by sequences $a_i, b_i$ satisfying
$(a_i + b_j)_q = d \iff i = j$. -/
theorem isMatdotSolution_iff_exists_inj_pairs {q ℓ m : ℕ} {DA DB : Finset (Fin ℓ → ℕ)}
    {d : Fin ℓ → ℕ} :
    IsMatdotSolution q ℓ m DA DB d ↔
      DA ⊆ TauCeti.reducedExponents q ℓ ∧ DB ⊆ TauCeti.reducedExponents q ℓ ∧
      d ∈ TauCeti.reducedExponents q ℓ ∧ #DA = m ∧ #DB = m ∧
      ∃ (a b : Fin m → (Fin ℓ → ℕ)), Function.Injective a ∧ Function.Injective b ∧
        (∀ i, a i ∈ DA) ∧ (∀ i, b i ∈ DB) ∧
        ∀ i j : Fin m, reduceExpVec q (a i + b j) = d ↔ i = j := by
  classical
  constructor
  · rintro ⟨hDA, hDB, hd, hcardA, hcardB, huniqA, huniqB⟩
    refine ⟨hDA, hDB, hd, hcardA, hcardB, ?_⟩
    let a : Fin m → (Fin ℓ → ℕ) := fun i ↦ (DA.equivFin.symm (finCongr hcardA.symm i)).1
    have ha_mem : ∀ i, a i ∈ DA := fun i ↦ (DA.equivFin.symm (finCongr hcardA.symm i)).2
    have ha_inj : Function.Injective a := fun i₁ i₂ heq ↦ by
      have := Subtype.ext heq; exact (finCongr hcardA.symm).injective
        (DA.equivFin.symm.injective this)
    have hb_ex : ∀ i, ∃ b ∈ DB, reduceExpVec q (a i + b) = d := fun i ↦
      (huniqA (a i) (ha_mem i)).exists
    choose b hb_mem hb_sum using hb_ex
    have hb_inj : Function.Injective b := fun i₁ i₂ heq ↦ by
      have h1 : a i₁ ∈ DA ∧ reduceExpVec q (a i₁ + b i₁) = d := ⟨ha_mem i₁, hb_sum i₁⟩
      have h2 : a i₂ ∈ DA ∧ reduceExpVec q (a i₂ + b i₁) = d :=
        ⟨ha_mem i₂, by rw [heq]; exact hb_sum i₂⟩
      exact ha_inj ((huniqB (b i₁) (hb_mem i₁)).unique h1 h2)
    refine ⟨a, b, ha_inj, hb_inj, ha_mem, hb_mem, fun i j ↦ ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩⟩
    · have h1 : a i ∈ DA ∧ reduceExpVec q (a i + b j) = d := ⟨ha_mem i, heq⟩
      have h2 : a j ∈ DA ∧ reduceExpVec q (a j + b j) = d := ⟨ha_mem j, hb_sum j⟩
      exact ha_inj ((huniqB (b j) (hb_mem j)).unique h1 h2)
    · subst heq; exact hb_sum i
  · rintro ⟨hDA, hDB, hd, hcardA, hcardB, a, b, ha_inj, hb_inj, ha_mem, hb_mem, hij⟩
    have himgA : Finset.univ.image a = DA :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ ↦ ha_mem i)
        (by rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin,
          hcardA])
    have himgB : Finset.univ.image b = DB :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun j _ ↦ hb_mem j)
        (by rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin,
          hcardB])
    refine ⟨hDA, hDB, hd, hcardA, hcardB, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rw [← himgA, Finset.mem_image] at hx; rcases hx with ⟨i, _, rfl⟩
      refine ⟨b i, ⟨hb_mem i, (hij i i).mpr rfl⟩, fun y' ⟨hy', hsum⟩ ↦ ?_⟩
      rw [← himgB, Finset.mem_image] at hy'; rcases hy' with ⟨j, _, rfl⟩
      rw [(hij i j).mp hsum]
    · rw [← himgB, Finset.mem_image] at hy; rcases hy with ⟨j, _, rfl⟩
      refine ⟨a j, ⟨ha_mem j, (hij j j).mpr rfl⟩, fun x' ⟨hx', hsum⟩ ↦ ?_⟩
      rw [← himgA, Finset.mem_image] at hx'; rcases hx' with ⟨i, _, rfl⟩
      rw [(hij i j).mp hsum]

/-- Characterization of `IsUnreducedMatdotSolution` in terms of coordinatewise subtraction. -/
theorem isUnreducedMatdotSolution_iff_sub_mem {q ℓ m : ℕ} {DA DB : Finset (Fin ℓ → ℕ)}
    {d : Fin ℓ → ℕ} :
    IsUnreducedMatdotSolution q ℓ m DA DB d ↔
      DA ⊆ TauCeti.reducedExponents q ℓ ∧ DB ⊆ TauCeti.reducedExponents q ℓ ∧
      d ∈ TauCeti.reducedExponents q ℓ ∧ #DA = m ∧ #DB = m ∧
      ∀ a ∈ DA, (∀ i : Fin ℓ, a i ≤ d i) ∧ d - a ∈ DB := by
  constructor
  · rintro ⟨hA, hB, hd, hcardA, hcardB, huniqA, _⟩
    refine ⟨hA, hB, hd, hcardA, hcardB, fun a ha ↦ ?_⟩
    obtain ⟨b, hb, hsum⟩ := (huniqA a ha).exists
    have hle : ∀ i : Fin ℓ, a i ≤ d i := fun i ↦ by
      have : a i + b i = d i := congrFun hsum i; omega
    have hsub : d - a = b := by
      ext i; have : a i + b i = d i := congrFun hsum i; simp only [Pi.sub_apply]; omega
    exact ⟨hle, hsub ▸ hb⟩
  · rintro ⟨hA, hB, hd, hcardA, hcardB, hsub⟩
    refine ⟨hA, hB, hd, hcardA, hcardB, ?_, ?_⟩
    · intro a ha; rcases hsub a ha with ⟨hle, hda_mem⟩
      refine ⟨d - a, ⟨hda_mem, ?_⟩, fun b ⟨_, hsum⟩ ↦ ?_⟩
      · ext i; simp only [Pi.add_apply, Pi.sub_apply]; have := hle i; omega
      · ext i; have : a i + b i = d i := congrFun hsum i; simp only [Pi.sub_apply]; omega
    · have hinj : Set.InjOn (fun a : Fin ℓ → ℕ ↦ d - a) DA := fun a₁ ha₁ a₂ ha₂ heq ↦ by
        ext i; have := (hsub a₁ ha₁).1 i; have := (hsub a₂ ha₂).1 i
        have : d i - a₁ i = d i - a₂ i := congrFun heq i; omega
      have himg_eq : DA.image (fun a : Fin ℓ → ℕ ↦ d - a) = DB :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun a ha ↦ (hsub a ha).2)
          (by rw [Finset.card_image_of_injOn hinj, hcardA, hcardB])
      intro b hb; rw [← himg_eq, Finset.mem_image] at hb; rcases hb with ⟨a, ha, rfl⟩
      have hle := (hsub a ha).1
      refine ⟨a, ⟨ha, ?_⟩, fun a' ⟨_, hsum⟩ ↦ ?_⟩
      · ext i; simp only [Pi.add_apply, Pi.sub_apply]; have := hle i; omega
      · ext i; have : a' i + (d i - a i) = d i := congrFun hsum i; have := hle i; omega

/-- When $a_i + b_i < q$ for all $a \in D_A$, $b \in D_B$, and $i \in \mathrm{Fin}\, \ell$,
unreduced and $q$-reduced matdot solutions coincide. -/
theorem isUnreducedMatdotSolution_iff_of_add_lt {q ℓ m : ℕ} {DA DB : Finset (Fin ℓ → ℕ)}
    {d : Fin ℓ → ℕ} (hadd : ∀ a ∈ DA, ∀ b ∈ DB, ∀ i : Fin ℓ, a i + b i < q) :
    IsUnreducedMatdotSolution q ℓ m DA DB d ↔ IsMatdotSolution q ℓ m DA DB d := by
  simp only [IsUnreducedMatdotSolution, IsMatdotSolution]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun a ha ↦ existsUnique_congr fun b ↦ and_congr_right fun _ ↦ ?_
    rw [reduceExpVec_add_eq_add (hadd a ha b ‹_›)]
  · refine forall₂_congr fun b hb ↦ existsUnique_congr fun a ↦ and_congr_right fun _ ↦ ?_
    rw [reduceExpVec_add_eq_add (hadd a ‹_› b hb)]

/-- When $2 \le q$, $D_A, D_B \subseteq \mathbb{N}_{<q}^\ell$, and $D_A +_q D_B = D_A + D_B$,
reduced and unreduced matdot solutions coincide. -/
theorem isMatdotSolution_iff_isUnreducedMatdotSolution_of_minkowskiSumMod_eq {q ℓ m : ℕ}
    (hq : 2 ≤ q) {DA DB : Finset (Fin ℓ → ℕ)} {d : Fin ℓ → ℕ}
    (hA : DA ⊆ TauCeti.reducedExponents q ℓ) (hB : DB ⊆ TauCeti.reducedExponents q ℓ)
    (heq : minkowskiSumMod q DA DB = minkowskiSum DA DB) :
    IsMatdotSolution q ℓ m DA DB d ↔ IsUnreducedMatdotSolution q ℓ m DA DB d :=
  (isUnreducedMatdotSolution_iff_of_add_lt
    (add_lt_of_minkowskiSumMod_eq_minkowskiSum hq hA hB heq)).symm

/-- **Coordinate Vanishing in Matdot Solutions**: in any solution $(D_A, D_B, d)$ to Problem 2,
if $d_{i_0} = 0$, then $a_{i_0} = 0$ for every $a \in D_A$ and $b_{i_0} = 0$ for every
$b \in D_B$. -/
theorem eq_zero_of_isMatdotSolution_of_target_eq_zero {q ℓ m : ℕ} {DA DB : Finset (Fin ℓ → ℕ)}
    {d : Fin ℓ → ℕ} (h : IsMatdotSolution q ℓ m DA DB d) {i₀ : Fin ℓ} (hdi₀ : d i₀ = 0) :
    (∀ a ∈ DA, a i₀ = 0) ∧ (∀ b ∈ DB, b i₀ = 0) := by
  rcases h with ⟨_, _, _, _, _, huniqA, huniqB⟩
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b, _, hsum⟩ := (huniqA a ha).exists
    have hi : reduceExp q (a i₀ + b i₀) = 0 := by simpa [hdi₀] using congrFun hsum i₀
    have hab := eq_zero_of_reduceExp_eq_zero hi; omega
  · obtain ⟨a, _, hsum⟩ := (huniqB b hb).exists
    have hi : reduceExp q (a i₀ + b i₀) = 0 := by simpa [hdi₀] using congrFun hsum i₀
    have hab := eq_zero_of_reduceExp_eq_zero hi; omega

/-- In any unreduced matdot solution $(D_A, D_B, d)$, if $d_{i_0} = 0$, then $a_{i_0} = 0$ for
every $a \in D_A$ and $b_{i_0} = 0$ for every $b \in D_B$. -/
theorem eq_zero_of_isUnreducedMatdotSolution_of_target_eq_zero {q ℓ m : ℕ}
    {DA DB : Finset (Fin ℓ → ℕ)} {d : Fin ℓ → ℕ} (h : IsUnreducedMatdotSolution q ℓ m DA DB d)
    {i₀ : Fin ℓ} (hdi₀ : d i₀ = 0) :
    (∀ a ∈ DA, a i₀ = 0) ∧ (∀ b ∈ DB, b i₀ = 0) := by
  rcases h with ⟨_, _, _, _, _, huniqA, huniqB⟩
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b, _, hsum⟩ := (huniqA a ha).exists
    have hi : a i₀ + b i₀ = 0 := by simpa [hdi₀] using congrFun hsum i₀
    omega
  · obtain ⟨a, _, hsum⟩ := (huniqB b hb).exists
    have hi : a i₀ + b i₀ = 0 := by simpa [hdi₀] using congrFun hsum i₀
    omega

/-- Drop coordinate `i₀ : Fin (ℓ + 1)` from an exponent tuple `a : Fin (ℓ + 1) → ℕ`. -/
def dropCoord {ℓ : ℕ} (i₀ : Fin (ℓ + 1)) (a : Fin (ℓ + 1) → ℕ) : Fin ℓ → ℕ :=
  i₀.removeNth a

/-- Coordinate evaluation of `dropCoord`. -/
@[simp, grind =]
theorem dropCoord_apply {ℓ : ℕ} (i₀ : Fin (ℓ + 1)) (a : Fin (ℓ + 1) → ℕ) (j : Fin ℓ) :
    dropCoord i₀ a j = a (i₀.succAbove j) := (rfl)

/-- Image of a finset $S \subseteq \mathbb{N}^{\ell + 1}$ under dropping coordinate `i₀`. -/
def dropCoordSet {ℓ : ℕ} (i₀ : Fin (ℓ + 1)) (S : Finset (Fin (ℓ + 1) → ℕ)) :
    Finset (Fin ℓ → ℕ) :=
  by classical exact S.image (dropCoord i₀)

/-- Membership in `dropCoordSet i₀ S`. -/
@[simp, grind =]
theorem mem_dropCoordSet_iff {ℓ : ℕ} {i₀ : Fin (ℓ + 1)} {S : Finset (Fin (ℓ + 1) → ℕ)}
    {b : Fin ℓ → ℕ} :
    b ∈ dropCoordSet i₀ S ↔ ∃ a ∈ S, dropCoord i₀ a = b := by
  classical simp [dropCoordSet]

private lemma dropCoord_injOn {ℓ : ℕ} {i₀ : Fin (ℓ + 1)} {S : Finset (Fin (ℓ + 1) → ℕ)}
    (h0 : ∀ a ∈ S, a i₀ = 0) : Set.InjOn (dropCoord i₀) S := by
  intro a₁ ha₁ a₂ ha₂ heq
  ext k
  refine Fin.succAboveCases i₀ ?_ (fun j ↦ ?_) k
  · exact (h0 a₁ (Finset.mem_coe.mp ha₁)).trans (h0 a₂ (Finset.mem_coe.mp ha₂)).symm
  · exact congrFun heq j

private lemma pointFootprint_eq_mul_dropCoord {q ℓ : ℕ} (i₀ : Fin (ℓ + 1))
    {c : Fin (ℓ + 1) → ℕ} (hc0 : c i₀ = 0) :
    pointFootprint q c = q * pointFootprint q (dropCoord i₀ c) := by
  rw [pointFootprint_def, pointFootprint_def, Fin.prod_univ_succAbove _ i₀, hc0, Nat.sub_zero]; rfl

/-- **Remark 8, part 1**: if $(D_A, D_B, d)$ solves Problem 2
in $\ell + 1$ variables with $d_{i_0} = 0$, then projecting onto $\mathrm{Fin}\, \ell$ preserves
`IsMatdotSolution` and `minkowskiSumMod`. -/
theorem isMatdotSolution_dropCoord {q ℓ m : ℕ} {DA DB : Finset (Fin (ℓ + 1) → ℕ)}
    {d : Fin (ℓ + 1) → ℕ} (hsol : IsMatdotSolution q (ℓ + 1) m DA DB d)
    {i₀ : Fin (ℓ + 1)} (hdi₀ : d i₀ = 0) :
    IsMatdotSolution q ℓ m (dropCoordSet i₀ DA) (dropCoordSet i₀ DB) (dropCoord i₀ d) ∧
      minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB) =
        dropCoordSet i₀ (minkowskiSumMod q DA DB) := by
  classical
  rcases eq_zero_of_isMatdotSolution_of_target_eq_zero hsol hdi₀ with ⟨ha0, hb0⟩
  rcases hsol with ⟨hDA, hDB, hd, hcardA, hcardB, huniqA, huniqB⟩
  have hinjA : Set.InjOn (dropCoord i₀) DA := dropCoord_injOn ha0
  have hinjB : Set.InjOn (dropCoord i₀) DB := dropCoord_injOn hb0
  have hq_pos : 0 < q := by have := TauCeti.mem_reducedExponents_iff.mp hd i₀; omega
  have hdrop_add : ∀ a b : Fin (ℓ + 1) → ℕ,
      dropCoord i₀ (reduceExpVec q (a + b)) =
        reduceExpVec q (dropCoord i₀ a + dropCoord i₀ b) := fun a b ↦ by
    ext j; simp only [dropCoord_apply, reduceExpVec_apply, Pi.add_apply]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a' ha'; rcases mem_dropCoordSet_iff.mp ha' with ⟨a, ha, rfl⟩
    exact TauCeti.mem_reducedExponents_iff.mpr fun j ↦
      TauCeti.mem_reducedExponents_iff.mp (hDA ha) (i₀.succAbove j)
  · intro b' hb'; rcases mem_dropCoordSet_iff.mp hb' with ⟨b, hb, rfl⟩
    exact TauCeti.mem_reducedExponents_iff.mpr fun j ↦
      TauCeti.mem_reducedExponents_iff.mp (hDB hb) (i₀.succAbove j)
  · exact TauCeti.mem_reducedExponents_iff.mpr fun j ↦
      TauCeti.mem_reducedExponents_iff.mp hd (i₀.succAbove j)
  · unfold dropCoordSet; rw [Finset.card_image_of_injOn hinjA, hcardA]
  · unfold dropCoordSet; rw [Finset.card_image_of_injOn hinjB, hcardB]
  · intro a' ha'; rcases mem_dropCoordSet_iff.mp ha' with ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hsum⟩ := (huniqA a ha).exists
    refine ⟨dropCoord i₀ b, ⟨mem_dropCoordSet_iff.mpr ⟨b, hb, rfl⟩,
      by rw [← hdrop_add, hsum]⟩, ?_⟩
    rintro b' ⟨hb', hsum'⟩; rcases mem_dropCoordSet_iff.mp hb' with ⟨b₁, hb₁, rfl⟩
    have hsum1 : reduceExpVec q (a + b₁) = d := by
      ext k; refine Fin.succAboveCases i₀ ?_ (fun j ↦ ?_) k
      · simp only [reduceExpVec_apply, Pi.add_apply, ha0 a ha, hb0 b₁ hb₁, hdi₀,
          Nat.add_zero, reduceExp_of_lt hq_pos]
      · have hsumj := congrFun hsum' j
        simp only [reduceExpVec_apply, Pi.add_apply, dropCoord_apply] at hsumj
        simpa only [reduceExpVec_apply, Pi.add_apply] using hsumj
    rw [(huniqA a ha).unique ⟨hb₁, hsum1⟩ ⟨hb, hsum⟩]
  · intro b' hb'; rcases mem_dropCoordSet_iff.mp hb' with ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hsum⟩ := (huniqB b hb).exists
    refine ⟨dropCoord i₀ a, ⟨mem_dropCoordSet_iff.mpr ⟨a, ha, rfl⟩,
      by rw [← hdrop_add, hsum]⟩, ?_⟩
    rintro a' ⟨ha', hsum'⟩; rcases mem_dropCoordSet_iff.mp ha' with ⟨a₁, ha₁, rfl⟩
    have hsum1 : reduceExpVec q (a₁ + b) = d := by
      ext k; refine Fin.succAboveCases i₀ ?_ (fun j ↦ ?_) k
      · simp only [reduceExpVec_apply, Pi.add_apply, ha0 a₁ ha₁, hb0 b hb, hdi₀,
          Nat.add_zero, reduceExp_of_lt hq_pos]
      · have hsumj := congrFun hsum' j
        simp only [reduceExpVec_apply, Pi.add_apply, dropCoord_apply] at hsumj
        simpa only [reduceExpVec_apply, Pi.add_apply] using hsumj
    rw [(huniqB b hb).unique ⟨ha₁, hsum1⟩ ⟨ha, hsum⟩]
  · ext c'; simp only [mem_minkowskiSumMod_iff, mem_dropCoordSet_iff]
    constructor
    · rintro ⟨a', ⟨a, ha, rfl⟩, b', ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨reduceExpVec q (a + b), ⟨a, ha, b, hb, rfl⟩, hdrop_add a b⟩
    · rintro ⟨c, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨dropCoord i₀ a, ⟨a, ha, rfl⟩, dropCoord i₀ b, ⟨b, hb, rfl⟩, (hdrop_add a b).symm⟩

/-- **Remark 8, part 2 (footprint scaling)**: dropping a zero coordinate divides `setFootprint` by
$q$: $\mathrm{FB}(D_A +_q D_B) = q \cdot \mathrm{FB}(\mathrm{dropCoordSet}\, i_0\, (D_A +_q D_B))$
(and similarly for the recovery threshold). -/
theorem setFootprint_dropCoordSet {q ℓ m : ℕ} {DA DB : Finset (Fin (ℓ + 1) → ℕ)}
    {d : Fin (ℓ + 1) → ℕ} (hsol : IsMatdotSolution q (ℓ + 1) m DA DB d)
    (hm : 1 ≤ m) {i₀ : Fin (ℓ + 1)} (hdi₀ : d i₀ = 0) :
    setFootprint q (minkowskiSumMod q DA DB) =
        q * setFootprint q
          (minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB)) ∧
      recoveryThreshold q ℓ
          (minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB)) ≤
        recoveryThreshold q (ℓ + 1) (minkowskiSumMod q DA DB) := by
  have hproj := (isMatdotSolution_dropCoord hsol hdi₀).2
  rcases eq_zero_of_isMatdotSolution_of_target_eq_zero hsol hdi₀ with ⟨ha0, hb0⟩
  rcases hsol with ⟨_, _, hd, hcardA, hcardB, _, _⟩
  have hq_pos : 0 < q := by have := TauCeti.mem_reducedExponents_iff.mp hd i₀; omega
  have hS_ne : (minkowskiSumMod q DA DB).Nonempty :=
    minkowskiSumMod_nonempty (Finset.card_pos.mp (hcardA.symm ▸ hm))
      (Finset.card_pos.mp (hcardB.symm ▸ hm))
  have hS'_ne : (minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB)).Nonempty := by
    rw [hproj]; rcases hS_ne with ⟨c, hc⟩
    exact ⟨dropCoord i₀ c, mem_dropCoordSet_iff.mpr ⟨c, hc, rfl⟩⟩
  have hc0 : ∀ c ∈ minkowskiSumMod q DA DB, c i₀ = 0 := by
    intro c hc; rcases mem_minkowskiSumMod_iff.mp hc with ⟨a, ha, b, hb, rfl⟩
    simp only [reduceExpVec_apply, Pi.add_apply, ha0 a ha, hb0 b hb, Nat.add_zero,
      reduceExp_of_lt hq_pos]
  have hfp_eq : setFootprint q (minkowskiSumMod q DA DB) =
      q * setFootprint q (minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB)) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨c', hc', hmin'⟩ := Finset.exists_mem_eq_inf' hS'_ne (pointFootprint q)
      rw [hproj] at hc'
      rcases mem_dropCoordSet_iff.mp hc' with ⟨c, hc, hdrop⟩
      have hle := setFootprint_le_pointFootprint (q := q) hc
      rw [pointFootprint_eq_mul_dropCoord i₀ (hc0 c hc), hdrop, ← hmin',
        ← setFootprint_of_nonempty hS'_ne] at hle
      exact hle
    · rw [le_setFootprint_iff hS_ne]; intro c hc
      rw [pointFootprint_eq_mul_dropCoord i₀ (hc0 c hc)]
      have hc' : dropCoord i₀ c ∈
          minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB) := by
        rw [hproj]; exact mem_dropCoordSet_iff.mpr ⟨c, hc, rfl⟩
      exact Nat.mul_le_mul_left q (setFootprint_le_pointFootprint hc')
  refine ⟨hfp_eq, ?_⟩
  rw [recoveryThreshold_def, recoveryThreshold_def, hfp_eq, pow_succ']
  have hle_pow := setFootprint_le_pow (q := q)
    (minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB))
  rw [← Nat.mul_sub_left_distrib]
  have : (q ^ ℓ - setFootprint q
      (minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB))) ≤
      q * (q ^ ℓ - setFootprint q
        (minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB))) :=
    Nat.le_mul_of_pos_left _ hq_pos
  omega

/-- **Remark 8, part 3 (strict recovery threshold improvement)**: whenever $2 \le q$, $1 \le m$,
and the projected footprint is strictly below $q^\ell$ (e.g., whenever $d \neq 0$ or $2 \le m$),
dropping the zero coordinate strictly decreases the recovery threshold. -/
theorem recoveryThreshold_dropCoordSet_lt {q ℓ m : ℕ} (hq : 2 ≤ q)
    {DA DB : Finset (Fin (ℓ + 1) → ℕ)} {d : Fin (ℓ + 1) → ℕ}
    (hsol : IsMatdotSolution q (ℓ + 1) m DA DB d) (hm : 1 ≤ m) {i₀ : Fin (ℓ + 1)}
    (hdi₀ : d i₀ = 0)
    (hlt : setFootprint q (minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB)) < q ^ ℓ) :
    recoveryThreshold q ℓ
        (minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB)) <
      recoveryThreshold q (ℓ + 1) (minkowskiSumMod q DA DB) := by
  have hfp := (setFootprint_dropCoordSet hsol hm hdi₀).1
  rw [recoveryThreshold_def, recoveryThreshold_def, hfp, pow_succ', ← Nat.mul_sub_left_distrib]
  have hpos : 0 < q ^ ℓ -
      setFootprint q (minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB)) := by omega
  have : 1 * (q ^ ℓ - setFootprint q
      (minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB))) <
      q * (q ^ ℓ - setFootprint q
        (minkowskiSumMod q (dropCoordSet i₀ DA) (dropCoordSet i₀ DB))) :=
    Nat.mul_lt_mul_of_pos_right hq hpos
  omega

/-- **Counterexample to "maintains the footprint" in Remark 8 (`main.tex` line 492)**: for
$q = 3, \ell = 2, D_A = D_B = \{(0, 0), (1, 0)\}, d = (1, 0)$ (so $d_1 = 0$), dropping
coordinate $1$ scales the footprint from $3$ down to $1 \neq 3$ (while strictly reducing the
recovery threshold from $7$ to $3$). -/
theorem remark8_footprint_not_preserved :
    let DA : Finset (Fin 2 → ℕ) := {![0, 0], ![1, 0]}
    let d : Fin 2 → ℕ := ![1, 0]
    IsMatdotSolution 3 2 2 DA DA d ∧ d 1 = 0 ∧
      setFootprint 3 (minkowskiSumMod 3 (dropCoordSet 1 DA) (dropCoordSet 1 DA)) ≠
        setFootprint 3 (minkowskiSumMod 3 DA DA) ∧
      recoveryThreshold 3 1 (minkowskiSumMod 3 (dropCoordSet 1 DA) (dropCoordSet 1 DA)) <
        recoveryThreshold 3 2 (minkowskiSumMod 3 DA DA) := by
  intro DA d
  have hsum : minkowskiSumMod 3 DA DA = {![0, 0], ![1, 0], ![2, 0]} := by
    ext c; simp only [mem_minkowskiSumMod_iff, Finset.mem_insert, Finset.mem_singleton, DA]
    constructor
    · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
      · left; ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · right; left; ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · right; left; ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · right; right; ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
    · rintro (rfl | rfl | rfl)
      · refine ⟨![0, 0], Or.inl rfl, ![0, 0], Or.inl rfl, ?_⟩
        ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · refine ⟨![0, 0], Or.inl rfl, ![1, 0], Or.inr rfl, ?_⟩
        ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
      · refine ⟨![1, 0], Or.inr rfl, ![1, 0], Or.inr rfl, ?_⟩
        ext i; fin_cases i <;>
          (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
  have hsol : IsMatdotSolution 3 2 2 DA DA d := by
    rw [isMatdotSolution_def]
    have hcard : #DA = 2 := by
      rw [Finset.card_insert_of_notMem (fun h ↦ by
        have h0 := congrFun (Finset.mem_singleton.mp h) 0; exfalso; revert h0; decide),
        Finset.card_singleton]
    refine ⟨?_, ?_, ?_, hcard, hcard, ?_, ?_⟩
    · intro a ha; rw [TauCeti.mem_reducedExponents_iff]; intro i
      rcases Finset.mem_insert.mp ha with rfl | ha
      · fin_cases i <;> decide
      · rw [Finset.mem_singleton.mp ha]; fin_cases i <;> decide
    · intro a ha; rw [TauCeti.mem_reducedExponents_iff]; intro i
      rcases Finset.mem_insert.mp ha with rfl | ha
      · fin_cases i <;> decide
      · rw [Finset.mem_singleton.mp ha]; fin_cases i <;> decide
    · rw [TauCeti.mem_reducedExponents_iff]; intro i; fin_cases i <;> decide
    · intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha
      · refine ⟨![1, 0], ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩, ?_⟩
        · ext i; fin_cases i <;>
            (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d]; decide)
        · rintro b ⟨hb, hsum⟩
          rcases Finset.mem_insert.mp hb with rfl | hb
          · have h0 := congrFun hsum 0
            simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d] at h0
            exfalso; revert h0; decide
          · exact Finset.mem_singleton.mp hb
      · rw [Finset.mem_singleton.mp ha]
        refine ⟨![0, 0], ⟨Finset.mem_insert_self _ _, ?_⟩, ?_⟩
        · ext i; fin_cases i <;>
            (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d]; decide)
        · rintro b ⟨hb, hsum⟩
          rcases Finset.mem_insert.mp hb with rfl | hb
          · rfl
          · rw [Finset.mem_singleton.mp hb] at hsum
            have h0 := congrFun hsum 0
            simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d] at h0
            exfalso; revert h0; decide
    · intro b hb; rcases Finset.mem_insert.mp hb with rfl | hb
      · refine ⟨![1, 0], ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩, ?_⟩
        · ext i; fin_cases i <;>
            (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d]; decide)
        · rintro a ⟨ha, hsum⟩
          rcases Finset.mem_insert.mp ha with rfl | ha
          · have h0 := congrFun hsum 0
            simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d] at h0
            exfalso; revert h0; decide
          · exact Finset.mem_singleton.mp ha
      · rw [Finset.mem_singleton.mp hb]
        refine ⟨![0, 0], ⟨Finset.mem_insert_self _ _, ?_⟩, ?_⟩
        · ext i; fin_cases i <;>
            (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d]; decide)
        · rintro a ⟨ha, hsum⟩
          rcases Finset.mem_insert.mp ha with rfl | ha
          · rfl
          · rw [Finset.mem_singleton.mp ha] at hsum
            have h0 := congrFun hsum 0
            simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply, d] at h0
            exfalso; revert h0; decide
  have hfp : setFootprint 3 (minkowskiSumMod 3 DA DA) = 3 := by
    refine le_antisymm ?_ ?_
    · have hle := setFootprint_le_pointFootprint (q := 3)
        (by rw [hsum]; simp : (![2, 0] : Fin 2 → ℕ) ∈ minkowskiSumMod 3 DA DA)
      have hpf : pointFootprint 3 (![2, 0] : Fin 2 → ℕ) = 3 := by
        rw [pointFootprint_def, Fin.prod_univ_two]; decide
      omega
    · rw [hsum, le_setFootprint_iff ⟨![0, 0], Finset.mem_insert_self _ _⟩]
      intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc
      · rw [pointFootprint_def, Fin.prod_univ_two]; decide
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · rw [pointFootprint_def, Fin.prod_univ_two]; decide
        · rw [Finset.mem_singleton.mp hc, pointFootprint_def, Fin.prod_univ_two]; decide
  have hscale := setFootprint_dropCoordSet hsol (by decide : 1 ≤ 2) (rfl : d 1 = 0)
  have hproj_fp :
      setFootprint 3 (minkowskiSumMod 3 (dropCoordSet 1 DA) (dropCoordSet 1 DA)) = 1 := by
    omega
  refine ⟨hsol, rfl, by rw [hfp, hproj_fp]; decide, ?_⟩
  exact recoveryThreshold_dropCoordSet_lt (by decide : 2 ≤ 3) hsol (by decide : 1 ≤ 2)
    (rfl : d 1 = 0) (by rw [hproj_fp]; decide)

/-! ### Part 2. Construction 4 (Box Matdot) and Proposition 5 ($q = 2$) -/

/-- The symmetric box exponent set $D_A = D_B = \{a \in \mathbb{N}^\ell \mid \forall i,\,
a_i < m_i\}$ of Construction 4 (Box Matdot). -/
def boxMatdotSet {ℓ : ℕ} (m : Fin ℓ → ℕ) : Finset (Fin ℓ → ℕ) :=
  Fintype.piFinset (fun i : Fin ℓ ↦ Finset.range (m i))

/-- Definitional formula for `boxMatdotSet`. -/
theorem boxMatdotSet_def {ℓ : ℕ} (m : Fin ℓ → ℕ) :
    boxMatdotSet m = Fintype.piFinset (fun i : Fin ℓ ↦ Finset.range (m i)) := (rfl)

/-- Membership in `boxMatdotSet m`. -/
@[simp, grind =]
theorem mem_boxMatdotSet_iff {ℓ : ℕ} {m a : Fin ℓ → ℕ} :
    a ∈ boxMatdotSet m ↔ ∀ i, a i < m i := by simp [boxMatdotSet]

/-- The cardinality of `boxMatdotSet m` is $\prod_{i=1}^\ell m_i$. -/
@[simp]
theorem card_boxMatdotSet {ℓ : ℕ} (m : Fin ℓ → ℕ) : #(boxMatdotSet m) = ∏ i : Fin ℓ, m i := by
  simp [boxMatdotSet]

/-- The target exponent tuple $\mathbf{d} = (m_1 - 1, \ldots, m_\ell - 1)$ for Construction 4. -/
def boxMatdotTarget {ℓ : ℕ} (m : Fin ℓ → ℕ) : Fin ℓ → ℕ := fun i ↦ m i - 1

/-- Definitional formula for `boxMatdotTarget`. -/
theorem boxMatdotTarget_def {ℓ : ℕ} (m : Fin ℓ → ℕ) :
    boxMatdotTarget m = fun i ↦ m i - 1 := (rfl)

/-- Coordinate evaluation of `boxMatdotTarget`. -/
@[simp, grind =]
theorem boxMatdotTarget_apply {ℓ : ℕ} (m : Fin ℓ → ℕ) (i : Fin ℓ) :
    boxMatdotTarget m i = m i - 1 := (rfl)

/-- When $1 \le m_i$ for every $i$, the classical Minkowski sum of `boxMatdotSet m` with itself
is the box `{c | ∀ i, c i < 2 * m i - 1}`. -/
theorem boxMatdot_minkowskiSum_eq {ℓ : ℕ} {m : Fin ℓ → ℕ} (hm : ∀ i, 1 ≤ m i) :
    minkowskiSum (boxMatdotSet m) (boxMatdotSet m) = boxMatdotSet (fun i ↦ 2 * m i - 1) := by
  ext c; simp only [mem_minkowskiSum_iff, mem_boxMatdotSet_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ i; have := ha i; have := hb i; have := hm i
    simp only [Pi.add_apply]; omega
  · intro hc
    refine ⟨fun i ↦ min (c i) (m i - 1), fun i ↦ ?_,
      fun i ↦ c i - min (c i) (m i - 1), fun i ↦ ?_, ?_⟩
    · have := hm i; by_cases hci : c i ≤ m i - 1 <;> simp [hci] <;> omega
    · have := hc i; have := hm i; by_cases hci : c i ≤ m i - 1 <;> simp [hci] <;> omega
    · ext i; simp only [Pi.add_apply]; omega

/-- When $2 (m_i - 1) < q$ for every $i$, the $q$-reduced Minkowski sum of `boxMatdotSet m` with
itself coincides with the classical Minkowski sum. -/
theorem boxMatdot_minkowskiSumMod_eq {q ℓ : ℕ} {m : Fin ℓ → ℕ} (hm2 : ∀ i, 2 * (m i - 1) < q) :
    minkowskiSumMod q (boxMatdotSet m) (boxMatdotSet m) =
      minkowskiSum (boxMatdotSet m) (boxMatdotSet m) :=
  minkowskiSumMod_eq_minkowskiSum fun a ha b hb i ↦ by
    have := mem_boxMatdotSet_iff.mp ha i; have := mem_boxMatdotSet_iff.mp hb i; have := hm2 i
    omega

/-- **Construction 4, solution**: for
$m \in \mathbb{N}_{<q}^\ell$ with $1 \le m_i$ and $2(m_i - 1) < q$, `(boxMatdotSet m,
boxMatdotSet m, boxMatdotTarget m)` solves Problem 2 with parameter $\prod_i m_i$. -/
theorem boxMatdot_isMatdotSolution {q ℓ : ℕ} {m : Fin ℓ → ℕ}
    (hm : m ∈ TauCeti.reducedExponents q ℓ) (hm1 : ∀ i, 1 ≤ m i)
    (hm2 : ∀ i, 2 * (m i - 1) < q) :
    IsMatdotSolution q ℓ (∏ i, m i) (boxMatdotSet m) (boxMatdotSet m) (boxMatdotTarget m) := by
  rw [isMatdotSolution_def]
  have hsub : boxMatdotSet m ⊆ TauCeti.reducedExponents q ℓ := fun a ha ↦
    TauCeti.mem_reducedExponents_iff.mpr fun i ↦
      (mem_boxMatdotSet_iff.mp ha i).trans (TauCeti.mem_reducedExponents_iff.mp hm i)
  have hd : boxMatdotTarget m ∈ TauCeti.reducedExponents q ℓ :=
    TauCeti.mem_reducedExponents_iff.mpr fun i ↦ by
      have := hm1 i; have := TauCeti.mem_reducedExponents_iff.mp hm i
      simp only [boxMatdotTarget_apply]; omega
  have hadd : ∀ a ∈ boxMatdotSet m, ∀ b ∈ boxMatdotSet m, ∀ i, a i + b i < q := fun a ha b hb i ↦ by
    have := mem_boxMatdotSet_iff.mp ha i; have := mem_boxMatdotSet_iff.mp hb i; have := hm2 i
    omega
  refine ⟨hsub, hsub, hd, card_boxMatdotSet m, card_boxMatdotSet m, ?_, ?_⟩
  · intro a ha
    refine ⟨boxMatdotTarget m - a, ⟨mem_boxMatdotSet_iff.mpr fun i ↦ ?_, ?_⟩, ?_⟩
    · have := hm1 i; simp only [Pi.sub_apply, boxMatdotTarget_apply]; omega
    · rw [reduceExpVec_add_eq_add fun i ↦ by
        have := mem_boxMatdotSet_iff.mp ha i; have := hm2 i
        simp only [Pi.sub_apply, boxMatdotTarget_apply]; omega]
      ext i; have := mem_boxMatdotSet_iff.mp ha i; have := hm1 i
      simp only [Pi.add_apply, Pi.sub_apply, boxMatdotTarget_apply]; omega
    · rintro b ⟨hb, hsum⟩
      rw [reduceExpVec_add_eq_add (hadd a ha b hb)] at hsum
      ext i; have hi : a i + b i = boxMatdotTarget m i := congrFun hsum i
      simp only [Pi.sub_apply, boxMatdotTarget_apply] at hi ⊢; omega
  · intro b hb
    refine ⟨boxMatdotTarget m - b, ⟨mem_boxMatdotSet_iff.mpr fun i ↦ ?_, ?_⟩, ?_⟩
    · have := hm1 i; simp only [Pi.sub_apply, boxMatdotTarget_apply]; omega
    · rw [reduceExpVec_add_eq_add fun i ↦ by
        have := mem_boxMatdotSet_iff.mp hb i; have := hm2 i
        simp only [Pi.sub_apply, boxMatdotTarget_apply]; omega]
      ext i; have := mem_boxMatdotSet_iff.mp hb i; have := hm1 i
      simp only [Pi.add_apply, Pi.sub_apply, boxMatdotTarget_apply]; omega
    · rintro a ⟨ha, hsum⟩
      rw [reduceExpVec_add_eq_add (hadd a ha b hb)] at hsum
      ext i; have hi : a i + b i = boxMatdotTarget m i := congrFun hsum i
      simp only [Pi.sub_apply, boxMatdotTarget_apply] at hi ⊢; omega

/-- **Construction 4, footprint and recovery threshold**: for
$1 \le m_i$ and $2(m_i - 1) < q$, the footprint of $D_A +_q D_B = D_A + D_B$ equals
$\prod_{i=1}^\ell (q - 2m_i + 2)$ (expressed in $\mathbb{N}$ without underflow as
$\prod_{i=1}^\ell (q + 2 - 2m_i)$). -/
theorem boxMatdot_setFootprint_minkowskiSumMod {q ℓ : ℕ} {m : Fin ℓ → ℕ}
    (hm1 : ∀ i, 1 ≤ m i) (hm2 : ∀ i, 2 * (m i - 1) < q) :
    setFootprint q (minkowskiSumMod q (boxMatdotSet m) (boxMatdotSet m)) =
        ∏ i : Fin ℓ, (q + 2 - 2 * m i) ∧
      ((setFootprint q (minkowskiSumMod q (boxMatdotSet m) (boxMatdotSet m)) : ℤ) =
        ∏ i : Fin ℓ, ((q : ℤ) - 2 * (m i : ℤ) + 2)) ∧
      recoveryThreshold q ℓ (minkowskiSumMod q (boxMatdotSet m) (boxMatdotSet m)) =
        q ^ ℓ - (∏ i : Fin ℓ, (q + 2 - 2 * m i)) + 1 := by
  rw [boxMatdot_minkowskiSumMod_eq hm2, boxMatdot_minkowskiSum_eq hm1]
  have hne : (boxMatdotSet (fun i ↦ 2 * m i - 1)).Nonempty :=
    ⟨0, mem_boxMatdotSet_iff.mpr fun i ↦ by have := hm1 i; simp only [Pi.zero_apply]; omega⟩
  let c₀ : Fin ℓ → ℕ := fun i ↦ 2 * m i - 2
  have hc₀_mem : c₀ ∈ boxMatdotSet (fun i ↦ 2 * m i - 1) :=
    mem_boxMatdotSet_iff.mpr fun i ↦ by have := hm1 i; dsimp [c₀]; omega
  have hc₀_fp : pointFootprint q c₀ = ∏ i : Fin ℓ, (q + 2 - 2 * m i) := by
    rw [pointFootprint_def]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have := hm1 i; have := hm2 i; dsimp [c₀]; omega
  have hfp : setFootprint q (boxMatdotSet (fun i ↦ 2 * m i - 1)) =
      ∏ i : Fin ℓ, (q + 2 - 2 * m i) := by
    refine le_antisymm (hc₀_fp ▸ setFootprint_le_pointFootprint hc₀_mem) ?_
    rw [le_setFootprint_iff hne]; intro c hc; rw [← hc₀_fp, pointFootprint_def, pointFootprint_def]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    have hci := mem_boxMatdotSet_iff.mp hc i; have := hm1 i; dsimp [c₀]; omega
  refine ⟨hfp, ?_, by rw [recoveryThreshold_def, hfp]⟩
  rw [hfp, Nat.cast_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have := hm1 i; have := hm2 i; omega

/-- Joint non-vacuity and optimality witness for `IsMatdotSolution` and
`IsOptimalMatdotSolution`: over $q = 5, \ell = 1, m = 2$, Construction 4 gives an optimal solution
$D_A = D_B = \{0, 1\}$, $d = 1$ with footprint $3$. -/
theorem boxMatdot_two_isOptimalMatdotSolution :
    let DA := boxMatdotSet (fun _ : Fin 1 ↦ 2)
    let d := boxMatdotTarget (fun _ : Fin 1 ↦ 2)
    IsOptimalMatdotSolution 5 1 2 DA DA d ∧
      setFootprint 5 (minkowskiSumMod 5 DA DA) = 3 := by
  intro DA d
  have hsol : IsMatdotSolution 5 1 2 DA DA d := by
    have h := boxMatdot_isMatdotSolution (q := 5) (m := fun _ : Fin 1 ↦ 2)
      (TauCeti.mem_reducedExponents_iff.mpr fun _ ↦ by decide) (fun _ ↦ by decide)
      (fun _ ↦ by decide)
    simpa [Fin.prod_univ_one] using h
  have hfp : setFootprint 5 (minkowskiSumMod 5 DA DA) = 3 := by
    have h := (boxMatdot_setFootprint_minkowskiSumMod (q := 5) (m := fun _ : Fin 1 ↦ 2)
      (fun _ ↦ by decide) (fun _ ↦ by decide)).1
    simpa [Fin.prod_univ_one] using h
  refine ⟨?_, hfp⟩
  rw [isOptimalMatdotSolution_def]; refine ⟨hsol, fun DA' DB' d' hsol' ↦ ?_⟩
  rw [hfp]; by_contra hgt; push Not at hgt
  have hsub4 : minkowskiSumMod 5 DA' DB' ⊆ {![0], ![1]} := by
    intro c hc
    have hc_mem := (isMatdotSolution_def _ _ _ _ _ _).mp hsol' |>.1
    have hsum_sub := minkowskiSumMod_subset_reducedExponents (by decide : 2 ≤ 5) hc_mem
      ((isMatdotSolution_def _ _ _ _ _ _).mp hsol' |>.2.1)
    have hc0 : c 0 < 5 := TauCeti.mem_reducedExponents_iff.mp (hsum_sub hc) 0
    have hle := hgt.trans_le (setFootprint_le_pointFootprint (q := 5) hc)
    rw [pointFootprint_def, Fin.prod_univ_one] at hle
    rw [Finset.mem_insert, Finset.mem_singleton]
    have h01 : c 0 = 0 ∨ c 0 = 1 := by omega
    rcases h01 with h | h
    · left; ext i; rw [Fin.eq_zero i]; exact h
    · right; ext i; rw [Fin.eq_zero i]; exact h
  have hcardA := (isMatdotSolution_def _ _ _ _ _ _).mp hsol' |>.2.2.2.1
  have hcardB := (isMatdotSolution_def _ _ _ _ _ _).mp hsol' |>.2.2.2.2.1
  have h2pt (x y₁ y₂ : Fin 5) (hne : y₁ ≠ y₂)
      (h1 : reduceExp 5 (x.1 + y₁.1) ≤ 1) (h2 : reduceExp 5 (x.1 + y₂.1) ≤ 1) :
      x.1 = 0 ∨ x.1 = 1 := by
    rw [reduceExp_def] at h1 h2
    have hx : x.1 < 5 := x.2; have hy₁ : y₁.1 < 5 := y₁.2; have hy₂ : y₂.1 < 5 := y₂.2
    have hne' : y₁.1 ≠ y₂.1 := Fin.val_ne_of_ne hne
    split_ifs at h1 h2 <;> omega
  have hA1 : ∀ a ∈ DA', a = ![0] ∨ a = ![1] := by
    intro a ha
    have ha0 := TauCeti.mem_reducedExponents_iff.mp
      ((isMatdotSolution_def _ _ _ _ _ _).mp hsol' |>.1 ha) 0
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by rw [hcardB]; decide)
    have hb₁0 := TauCeti.mem_reducedExponents_iff.mp
      ((isMatdotSolution_def _ _ _ _ _ _).mp hsol' |>.2.1 hb₁) 0
    have hb₂0 := TauCeti.mem_reducedExponents_iff.mp
      ((isMatdotSolution_def _ _ _ _ _ _).mp hsol' |>.2.1 hb₂) 0
    have hne0 : (⟨b₁ 0, hb₁0⟩ : Fin 5) ≠ ⟨b₂ 0, hb₂0⟩ := fun heq ↦
      hne (funext fun i ↦ by rw [Fin.eq_zero i]; exact congrArg Fin.val heq)
    have hred (b : Fin 1 → ℕ) (hb : b ∈ DB') : reduceExp 5 (a 0 + b 0) ≤ 1 := by
      have hc_mem := hsub4 (mem_minkowskiSumMod_iff.mpr ⟨a, ha, b, hb, rfl⟩)
      rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
      rcases hc_mem with h | h
      · have h0 := congrFun h 0
        have hv : (![0] : Fin 1 → ℕ) 0 = 0 := rfl
        simp only [reduceExpVec_apply, Pi.add_apply, hv] at h0; omega
      · have h0 := congrFun h 0
        have hv : (![1] : Fin 1 → ℕ) 0 = 1 := rfl
        simp only [reduceExpVec_apply, Pi.add_apply, hv] at h0; omega
    rcases h2pt ⟨a 0, ha0⟩ ⟨b₁ 0, hb₁0⟩ ⟨b₂ 0, hb₂0⟩ hne0 (hred b₁ hb₁) (hred b₂ hb₂) with
      h | h
    · left; ext i; rw [Fin.eq_zero i]; exact h
    · right; ext i; rw [Fin.eq_zero i]; exact h
  have hB1 : ∀ b ∈ DB', b = ![0] ∨ b = ![1] := by
    intro b hb
    have hb0 := TauCeti.mem_reducedExponents_iff.mp
      ((isMatdotSolution_def _ _ _ _ _ _).mp hsol' |>.2.1 hb) 0
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (by rw [hcardA]; decide)
    have ha₁0 := TauCeti.mem_reducedExponents_iff.mp
      ((isMatdotSolution_def _ _ _ _ _ _).mp hsol' |>.1 ha₁) 0
    have ha₂0 := TauCeti.mem_reducedExponents_iff.mp
      ((isMatdotSolution_def _ _ _ _ _ _).mp hsol' |>.1 ha₂) 0
    have hne0 : (⟨a₁ 0, ha₁0⟩ : Fin 5) ≠ ⟨a₂ 0, ha₂0⟩ := fun heq ↦
      hne (funext fun i ↦ by rw [Fin.eq_zero i]; exact congrArg Fin.val heq)
    have hred (a : Fin 1 → ℕ) (ha : a ∈ DA') : reduceExp 5 (b 0 + a 0) ≤ 1 := by
      have hc_mem := hsub4 (mem_minkowskiSumMod_iff.mpr ⟨a, ha, b, hb, rfl⟩)
      rw [Nat.add_comm (b 0) (a 0)]
      rw [Finset.mem_insert, Finset.mem_singleton] at hc_mem
      rcases hc_mem with h | h
      · have h0 := congrFun h 0
        have hv : (![0] : Fin 1 → ℕ) 0 = 0 := rfl
        simp only [reduceExpVec_apply, Pi.add_apply, hv] at h0; omega
      · have h0 := congrFun h 0
        have hv : (![1] : Fin 1 → ℕ) 0 = 1 := rfl
        simp only [reduceExpVec_apply, Pi.add_apply, hv] at h0; omega
    rcases h2pt ⟨b 0, hb0⟩ ⟨a₁ 0, ha₁0⟩ ⟨a₂ 0, ha₂0⟩ hne0 (hred a₁ ha₁) (hred a₂ ha₂) with
      h | h
    · left; ext i; rw [Fin.eq_zero i]; exact h
    · right; ext i; rw [Fin.eq_zero i]; exact h
  have hDA_eq : DA' = {![0], ![1]} := by
    refine Finset.eq_of_subset_of_card_le (fun a ha ↦ by
      rcases hA1 a ha with rfl | rfl <;> simp) ?_
    rw [hcardA]; exact Finset.card_le_two
  have hDB_eq : DB' = {![0], ![1]} := by
    refine Finset.eq_of_subset_of_card_le (fun b hb ↦ by
      rcases hB1 b hb with rfl | rfl <;> simp) ?_
    rw [hcardB]; exact Finset.card_le_two
  have h2_mem : reduceExpVec 5 ((![1] : Fin 1 → ℕ) + ![1]) ∈ minkowskiSumMod 5 DA' DB' :=
    mem_minkowskiSumMod_iff.mpr ⟨![1], hDA_eq ▸ by simp, ![1], hDB_eq ▸ by simp, rfl⟩
  have h2_in := hsub4 h2_mem
  have h0_eq : reduceExpVec 5 ((![1] : Fin 1 → ℕ) + ![1]) 0 = 2 := by
    simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide
  rcases Finset.mem_insert.mp h2_in with h | h
  · have h0 := congrFun h 0
    have hv : (![0] : Fin 1 → ℕ) 0 = 0 := rfl
    rw [h0_eq, hv] at h0; omega
  · have h0 := congrFun (Finset.mem_singleton.mp h) 0
    have hv : (![1] : Fin 1 → ℕ) 0 = 1 := rfl
    rw [h0_eq, hv] at h0; omega

/-- Coordinate support $\mathrm{supp}(S) = \{i \in \mathrm{Fin}\, \ell \mid \exists s \in S,\,
s_i \neq 0\}$ of a finset $S \subseteq \mathbb{N}^\ell$. -/
def coordSupport {ℓ : ℕ} (S : Finset (Fin ℓ → ℕ)) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i ↦ ∃ s ∈ S, s i ≠ 0

/-- Definitional formula for `coordSupport`. -/
theorem coordSupport_def {ℓ : ℕ} (S : Finset (Fin ℓ → ℕ)) :
    coordSupport S = Finset.univ.filter fun i ↦ ∃ s ∈ S, s i ≠ 0 := (rfl)

/-- Membership in `coordSupport S`. -/
@[simp, grind =]
theorem mem_coordSupport_iff {ℓ : ℕ} {S : Finset (Fin ℓ → ℕ)} {i : Fin ℓ} :
    i ∈ coordSupport S ↔ ∃ s ∈ S, s i ≠ 0 := by simp [coordSupport]

/-- **Proposition 5**: for any nonempty solution $(D_A, D_B, d)$
to Problem 2 over $q = 2$ (i.e., with $1 \le m$),
$\mathrm{FB}(D_A +_2 D_B) = 2^{\ell - |\mathrm{supp}(D_A +_2 D_B)|}$. -/
theorem matdot_setFootprint_two {ℓ m : ℕ} {DA DB : Finset (Fin ℓ → ℕ)} {d : Fin ℓ → ℕ}
    (hm : 1 ≤ m) (hsol : IsMatdotSolution 2 ℓ m DA DB d) :
    setFootprint 2 (minkowskiSumMod 2 DA DB) =
      2 ^ (ℓ - #(coordSupport (minkowskiSumMod 2 DA DB))) := by
  rcases (isMatdotSolution_def _ _ _ _ _ _).mp hsol with
    ⟨hDA, hDB, hd, hcardA, hcardB, huniqA, huniqB⟩
  have hDA_ne : DA.Nonempty := Finset.card_pos.mp (hcardA.symm ▸ hm)
  obtain ⟨a₀, ha₀⟩ := hDA_ne
  obtain ⟨b₀, hb₀, hd0⟩ := (huniqA a₀ ha₀).exists
  have hd_mem : d ∈ minkowskiSumMod 2 DA DB :=
    mem_minkowskiSumMod_iff.mpr ⟨a₀, ha₀, b₀, hb₀, hd0⟩
  have hc_le : ∀ c ∈ minkowskiSumMod 2 DA DB, ∀ i : Fin ℓ, c i ≤ d i := by
    intro c hc i
    rcases mem_minkowskiSumMod_iff.mp hc with ⟨a, ha, b, hb, rfl⟩
    by_cases hdi : d i = 0
    · rcases eq_zero_of_isMatdotSolution_of_target_eq_zero
        ((isMatdotSolution_def _ _ _ _ _ _).mpr
          ⟨hDA, hDB, hd, hcardA, hcardB, huniqA, huniqB⟩) hdi with ⟨ha0_z, hb0_z⟩
      simp [reduceExpVec_apply, ha0_z a ha, hb0_z b hb]
    · have hci := TauCeti.mem_reducedExponents_iff.mp
        (minkowskiSumMod_subset_reducedExponents le_rfl hDA hDB hc) i
      have hdi_lt := TauCeti.mem_reducedExponents_iff.mp hd i
      omega
  have hfp_eq : setFootprint 2 (minkowskiSumMod 2 DA DB) = pointFootprint 2 d := by
    refine le_antisymm (setFootprint_le_pointFootprint hd_mem) ?_
    rw [le_setFootprint_iff ⟨d, hd_mem⟩]; intro c hc
    rw [pointFootprint_def, pointFootprint_def]
    exact Finset.prod_le_prod fun i _ ↦ by have := hc_le c hc i; omega
  have hsupp_eq : coordSupport (minkowskiSumMod 2 DA DB) = Finset.univ.filter fun i ↦ d i ≠ 0 := by
    ext i; simp only [mem_coordSupport_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, hc, hci⟩ hdi ↦ hci (by have := hc_le c hc i; omega),
      fun hdi ↦ ⟨d, hd_mem, hdi⟩⟩
  rw [hfp_eq, hsupp_eq, pointFootprint_def,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin ℓ ↦ d i ≠ 0)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ d i ≠ 0), (2 - d i) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have := (Finset.mem_filter.mp hi).2; have := TauCeti.mem_reducedExponents_iff.mp hd i; omega
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ ¬ d i ≠ 0), (2 - d i) =
      ∏ _i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ ¬ d i ≠ 0), 2 :=
    Finset.prod_congr rfl fun i hi ↦ by
      have : d i = 0 := Classical.not_not.mp (Finset.mem_filter.mp hi).2; omega
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ)))
    (p := fun i : Fin ℓ ↦ d i ≠ 0)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hcard_not : #(Finset.univ.filter (fun i : Fin ℓ ↦ ¬ d i ≠ 0)) =
      ℓ - #(Finset.univ.filter (fun i : Fin ℓ ↦ d i ≠ 0)) := by omega
  rw [h1, h2, Finset.prod_const, hcard_not, one_mul]

/-- **Proposition 5, full-support corollary**: when $1 \le m$ and $\mathrm{supp}(D_A +_2 D_B) =
\mathrm{Fin}\, \ell$, $\mathrm{FB}(D_A +_2 D_B) = 1$ and the recovery threshold is $2^\ell$
(no straggler tolerance). -/
theorem matdot_setFootprint_two_of_full_support {ℓ m : ℕ} {DA DB : Finset (Fin ℓ → ℕ)}
    {d : Fin ℓ → ℕ} (hm : 1 ≤ m) (hsol : IsMatdotSolution 2 ℓ m DA DB d)
    (hfull : coordSupport (minkowskiSumMod 2 DA DB) = Finset.univ) :
    setFootprint 2 (minkowskiSumMod 2 DA DB) = 1 ∧
      recoveryThreshold 2 ℓ (minkowskiSumMod 2 DA DB) = 2 ^ ℓ := by
  have hfp := matdot_setFootprint_two hm hsol
  rw [hfull, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero] at hfp
  refine ⟨hfp, ?_⟩
  rw [recoveryThreshold_def, hfp]
  have hpos : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by decide)
  omega

end Papers.arxiv_2411_19065

