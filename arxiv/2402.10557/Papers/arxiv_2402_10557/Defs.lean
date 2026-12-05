module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ganeshbabu, G. Arunkumar, "On the
   spectrum of generalized H-join operation constrained by indexing maps -- I",
   arXiv:2402.10557, https://arxiv.org/abs/2402.10557. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
public import PaperLib.Combinatorics.SpectralGraph.SeidelSwitching
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Core Definitions and Matrix Forms for $H_m$-Joins and $E$-Main Eigenvalues

This module formalizes Section 1, Subsection 2.1, Subsection 2.3, and Subsection 2.4 of
R. Ganeshbabu and G. Arunkumar, *"On the spectrum of generalized $H$-join operation constrained
by indexing maps -- I"* (`arXiv:2402.10557`).

## Main declarations

* `hmJoin`: the $H_m$-join (more generally, $H_\kappa$-join) $\bigvee_{H}^{\mathcal{F},\mathcal{I}}$
  on `Σ i : ι, V i`, together with its equality with `SimpleGraph.subst` ($H$-join) when the
  indexing maps are constant (or `Unique κ`, e.g. `m = 1`).
* `charVec`, `indexingMatrix`: the characteristic vector $\mathbf{1}_U$ and $n_i \times m$
  indexing matrix $E_i$, plus column and outer-product identities.
* `joinAdjLift`, `hmJoin_adjMatrix`, `hmJoin_adjMatrix_apply_same`,
  `hmJoin_adjMatrix_apply_of_ne`: block adjacency decomposition of an $H_m$-join
  (Lemma `\ref{Adjlem}`, equations `\eqref{gen form}` and `\eqref{AoomfG}`).
* `universalAdjMatrix`: the universal adjacency matrix
  $U(G) = \alpha A(G) + \beta I + \gamma J + \delta D(G)$ and its specializations to $A(G)$,
  $L(G)$, $Q(G)$, $S(G)$, and $A_\alpha(G)$.
* `IsEMainEigenvalue`, `IsENonMainEigenvalue`: $E$-main and $E$-non-main eigenvalues
  (Definition `\ref{def E}`), together with all four parts of Remark `\ref{rem3}`, including
  existence of an $E_i$-main eigenvalue for any nonempty finite graph (`[sachs]` Theorem 0.2).
* `scalarMainFunc`, `ratMainFunc`: the main function
  $\Gamma_M(U, V) = V^{\mathsf{T}} (\lambda I_n - M)^{-1} U$ over commutative rings and over
  `RatFunc K`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10557`):
* Section 1 & Subsection 2.1 (`\label{h join}`, L301–318, L391): `hmJoin`,
  `hmJoin_eq_subst_of_const`, `hmJoin_unique_eq_subst`.
* Subsection 2.3 (`\label{Adjlem}`, L509–543): `indexingMatrix`, `hmJoin_adjMatrix`,
  `hmJoin_adjMatrix_apply_same`, `hmJoin_adjMatrix_apply_of_ne`.
* Subsection 2.4 (`\label{def E}`, L550–578): `IsEMainEigenvalue`,
  `IsENonMainEigenvalue`, `isEMainEigenvalue_finOne_iff_isMainEigenvalue`,
  `not_isENonMainEigenvalue_of_basis_cols`, `exists_isEMainEigenvalue_of_isHermitian`,
  `exists_isEMainEigenvalue_hmJoin`, `scalarMainFunc`, `ratMainFunc`.

## Formalization Notes

In `main.tex` L1153, the tuples listed for the Laplacian and Seidel matrices contain sign/constant
typos (`(1, 0, 0, -1)` and `(-2, 1, 1, 0)`); `universalAdjMatrix_lap` and
`universalAdjMatrix_seidel` verify the true parameter tuples `(-1, 0, 0, 1)` for
`L(G) = D(G) - A(G)` and `(-2, -1, 1, 0)` for `S(G) = J - I - 2 A(G)` matching `main.tex` L243.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2402_10557

/-! ### 1. $H$-join and $H_m$-join of graphs -/

section HmJoin

variable {ι κ : Type*} {V : ι → Type*}

/-- The **$H_m$-join** (more generally, $H_\kappa$-join) of a family of simple graphs
`G : ∀ i : ι, SimpleGraph (V i)` over a base graph `H : SimpleGraph ι` with indexing maps
`I : ∀ i : ι, V i → κ`. Two vertices `⟨i, u⟩` and `⟨j, v⟩` in `Σ i, V i` are adjacent iff either
`i = j` and `(G i).Adj u v`, or `i ≠ j`, `H.Adj i j`, and `I i u = I j v`. -/
def hmJoin (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) :
    SimpleGraph (Σ i : ι, V i) where
  Adj x y :=
    (∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)) ∨
      (x.1 ≠ y.1 ∧ H.Adj x.1 y.1 ∧ I x.1 x.2 = I y.1 y.2)
  symm.symm
    | ⟨i, u⟩, ⟨j, v⟩, Or.inl ⟨h, huv⟩ => by
        cases h; exact Or.inl ⟨rfl, (G i).adj_symm huv⟩
    | ⟨_, _⟩, ⟨_, _⟩, Or.inr ⟨hne, hij, hI⟩ =>
        Or.inr ⟨hne.symm, H.adj_symm hij, hI.symm⟩
  loopless.irrefl
    | ⟨i, u⟩, Or.inl ⟨h, huu⟩ => by cases h; exact (G i).loopless.irrefl u huu
    | ⟨_, _⟩, Or.inr ⟨hne, _⟩ => hne rfl

/-- Definitional expansion of adjacency in `hmJoin`. -/
theorem hmJoin_def (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i))
    (I : ∀ i : ι, V i → κ) :
    (hmJoin H G I).Adj = fun x y ↦
      (∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)) ∨
        (x.1 ≠ y.1 ∧ H.Adj x.1 y.1 ∧ I x.1 x.2 = I y.1 y.2) := by
  rfl

/-- Characterization of adjacency in `hmJoin`. -/
theorem hmJoin_adj_iff {H : SimpleGraph ι} {G : ∀ i : ι, SimpleGraph (V i)}
    {I : ∀ i : ι, V i → κ} {x y : Σ i : ι, V i} :
    (hmJoin H G I).Adj x y ↔
      (∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)) ∨
        (x.1 ≠ y.1 ∧ H.Adj x.1 y.1 ∧ I x.1 x.2 = I y.1 y.2) := by
  rfl

@[simp]
theorem hmJoin_adj_mk_same {H : SimpleGraph ι} {G : ∀ i : ι, SimpleGraph (V i)}
    {I : ∀ i : ι, V i → κ} {i : ι} {u v : V i} :
    (hmJoin H G I).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v := by
  simp [hmJoin_adj_iff]

@[simp]
theorem hmJoin_adj_mk_of_ne {H : SimpleGraph ι} {G : ∀ i : ι, SimpleGraph (V i)}
    {I : ∀ i : ι, V i → κ} {i j : ι} (hij : i ≠ j) {u : V i} {v : V j} :
    (hmJoin H G I).Adj ⟨i, u⟩ ⟨j, v⟩ ↔ H.Adj i j ∧ I i u = I j v := by
  simp [hmJoin_adj_iff, hij]

/-- Decidability of adjacency in `hmJoin H G I`. -/
instance instDecidableRelHmJoinAdj [DecidableEq ι] [DecidableEq κ] (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) [DecidableRel H.Adj]
    [∀ i, DecidableRel (G i).Adj] : DecidableRel (hmJoin H G I).Adj
  | ⟨i, u⟩, ⟨j, v⟩ => by
    by_cases hij : i = j
    · subst hij
      exact decidable_of_iff' ((G i).Adj u v) hmJoin_adj_mk_same
    · exact decidable_of_iff' (H.Adj i j ∧ I i u = I j v) (hmJoin_adj_mk_of_ne hij)

/-- When all indexing maps are mutually constant, `hmJoin H G I` coincides with the $H$-join
`H.subst G`. -/
theorem hmJoin_eq_subst_of_const {H : SimpleGraph ι} {G : ∀ i : ι, SimpleGraph (V i)}
    {I : ∀ i : ι, V i → κ} (hconst : ∀ i j u v, I i u = I j v) :
    hmJoin H G I = H.subst G := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, hconst i j u v]

/-- In particular, when the index codomain `κ` has a unique element (e.g. `Fin 1`, `m = 1`),
the $H_m$-join coincides with the $H$-join `H.subst G`. -/
theorem hmJoin_unique_eq_subst [Unique κ] (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) :
    hmJoin H G I = H.subst G :=
  hmJoin_eq_subst_of_const fun i j u v ↦ Subsingleton.elim (I i u) (I j v)

end HmJoin

/-! ### 2. Characteristic vectors and indexing matrices -/

section IndexingMatrices

variable {V κ R : Type*}

/-- Characteristic column vector $\mathbf{1}_U : V \to R$ of a subset `U : Set V`. -/
noncomputable def charVec (U : Set V) (R : Type*) [Zero R] [One R] : V → R :=
  Set.indicator U 1

/-- Definitional expansion of `charVec`. -/
theorem charVec_def (U : Set V) (R : Type*) [Zero R] [One R] :
    charVec U R = Set.indicator U 1 := by
  rfl

/-- Evaluation of `charVec U R` on a member `v ∈ U`. -/
@[simp]
theorem charVec_apply_of_mem {U : Set V} (R : Type*) [Zero R] [One R] {v : V} (hv : v ∈ U) :
    charVec U R v = 1 :=
  Set.indicator_of_mem hv 1

/-- Evaluation of `charVec U R` on a non-member `v ∉ U`. -/
@[simp]
theorem charVec_apply_of_notMem {U : Set V} (R : Type*) [Zero R] [One R] {v : V} (hv : v ∉ U) :
    charVec U R v = 0 :=
  Set.indicator_of_notMem hv 1

/-- Entry formula for `charVec U R` given any `Decidable` instance on `v ∈ U`. -/
theorem charVec_apply (U : Set V) (R : Type*) [Zero R] [One R] [DecidablePred (· ∈ U)]
    (v : V) : charVec U R v = if v ∈ U then 1 else 0 := by
  by_cases hv : v ∈ U <;> simp [hv]

/-- Characteristic vector of the full vertex set `Set.univ` is the all-ones vector `1`. -/
@[simp]
theorem charVec_univ (V R : Type*) [Zero R] [One R] :
    charVec (Set.univ : Set V) R = 1 :=
  Set.indicator_univ 1

/-- Characteristic vector of the empty set is `0`. -/
@[simp]
theorem charVec_empty (V R : Type*) [Zero R] [One R] :
    charVec (∅ : Set V) R = 0 :=
  Set.indicator_empty 1

/-- The $n_i \times m$ indexing matrix $E_i$ associated with an indexing map `I : V → κ`, with
entry `(s, t)` equal to `1` if `I s = t` and `0` otherwise. -/
def indexingMatrix (I : V → κ) (R : Type*) [Zero R] [One R] [DecidableEq κ] :
    Matrix V κ R :=
  Matrix.of fun s t ↦ if I s = t then 1 else 0

/-- Definitional expansion of `indexingMatrix`. -/
theorem indexingMatrix_def (I : V → κ) (R : Type*) [Zero R] [One R] [DecidableEq κ] :
    indexingMatrix I R = Matrix.of fun s t ↦ if I s = t then 1 else 0 := by
  rfl

@[simp]
theorem indexingMatrix_apply (I : V → κ) (R : Type*) [Zero R] [One R] [DecidableEq κ]
    (s : V) (t : κ) : indexingMatrix I R s t = if I s = t then 1 else 0 := by
  rfl

/-- The `t`-th column of `indexingMatrix I R` is the characteristic vector of `I ⁻¹' {t}`. -/
theorem indexingMatrix_col_eq_charVec (I : V → κ) (R : Type*) [Zero R] [One R] [DecidableEq κ]
    (t : κ) : (fun s ↦ indexingMatrix I R s t) = charVec (I ⁻¹' {t}) R := by
  ext s
  by_cases hs : I s = t <;> simp [hs]

/-- Mapping a ring homomorphism over `indexingMatrix I R` yields `indexingMatrix I S`. -/
@[simp]
theorem indexingMatrix_map {S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] [DecidableEq κ]
    (I : V → κ) (f : R →+* S) :
    (indexingMatrix I R).map f = indexingMatrix I S := by
  ext s t
  simp only [Matrix.map_apply, indexingMatrix_apply]
  split_ifs <;> simp

/-- For 0/1 indexing matrices, conjugate transpose coincides with transpose over any
`StarRing` where `star 0 = 0` and `star 1 = 1`. -/
@[simp]
theorem indexingMatrix_conjTranspose [NonAssocSemiring R] [StarRing R] [DecidableEq κ]
    (I : V → κ) :
    (indexingMatrix I R)ᴴ = (indexingMatrix I R)ᵀ := by
  ext t s
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, indexingMatrix_apply]
  split_ifs <;> simp

/-- Entrywise outer product formula: `(E_i * E_jᵀ)_{rs} = 1` if `I_i r = I_j s` and `0` otherwise.
-/
theorem indexingMatrix_mul_transpose_apply {W : Type*} [Fintype κ] [DecidableEq κ] [Semiring R]
    (I₁ : V → κ) (I₂ : W → κ) (r : V) (s : W) :
    (indexingMatrix I₁ R * (indexingMatrix I₂ R)ᵀ) r s = if I₁ r = I₂ s then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, indexingMatrix_apply]
  rw [Finset.sum_eq_single (I₁ r)]
  · by_cases h : I₁ r = I₂ s <;> simp [h, eq_comm]
  · intro q _ hq
    simp [hq.symm]
  · intro hmem
    exact absurd (Finset.mem_univ (I₁ r)) hmem

end IndexingMatrices

/-! ### 3. Block adjacency matrix of an $H_m$-join (Lemma `\ref{Adjlem}`) -/

section AdjMatrixHmJoin

variable {ι κ : Type*} {V : ι → Type*}

/-- Block lift of `H.adjMatrix R` to `Σ i : ι, κ`, equal to `H.adjMatrix R i j` on matching
index coordinates `a = b` and `0` otherwise. -/
def joinAdjLift (H : SimpleGraph ι) (R : Type*) [Zero R] [One R] [DecidableRel H.Adj]
    [DecidableEq κ] : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R :=
  Matrix.of fun (x y : Σ _ : ι, κ) ↦ if x.2 = y.2 then H.adjMatrix R x.1 y.1 else 0

/-- Definitional expansion of `joinAdjLift`. -/
theorem joinAdjLift_def (H : SimpleGraph ι) (R : Type*) [Zero R] [One R] [DecidableRel H.Adj]
    [DecidableEq κ] :
    (joinAdjLift H R : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R) =
      Matrix.of fun x y ↦ if x.2 = y.2 then H.adjMatrix R x.1 y.1 else 0 := by
  rfl

@[simp]
theorem joinAdjLift_apply (H : SimpleGraph ι) (R : Type*) [Zero R] [One R] [DecidableRel H.Adj]
    [DecidableEq κ] (i j : ι) (a b : κ) :
    (joinAdjLift H R : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R) ⟨i, a⟩ ⟨j, b⟩ =
      if a = b then H.adjMatrix R i j else 0 := by
  rfl

/-- Mapping a ring homomorphism over `joinAdjLift H R` yields `joinAdjLift H S`. -/
@[simp]
theorem joinAdjLift_map {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (H : SimpleGraph ι) [DecidableRel H.Adj] [DecidableEq κ] (f : R →+* S) :
    ((joinAdjLift H R : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R).map f) =
      (joinAdjLift H S : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) S) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.map_apply, joinAdjLift_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- Diagonal block `(i, i)` of `(hmJoin H G I).adjMatrix R` equals `(G i).adjMatrix R`
(Lemma `\ref{Adjlem}`). -/
theorem hmJoin_adjMatrix_apply_same [DecidableEq ι] [DecidableEq κ] (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) (R : Type*) [Zero R] [One R]
    [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] (i : ι) (u v : V i) :
    (hmJoin H G I).adjMatrix R ⟨i, u⟩ ⟨i, v⟩ = (G i).adjMatrix R u v := by
  simp [SimpleGraph.adjMatrix_apply]

/-- Off-diagonal block `(i, j)` (`i ≠ j`) of `(hmJoin H G I).adjMatrix R` equals
`(H.adjMatrix R i j) • (indexingMatrix (I i) R * (indexingMatrix (I j) R)ᵀ)`
(Lemma `\ref{Adjlem}`). -/
theorem hmJoin_adjMatrix_apply_of_ne [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) (R : Type*)
    [Semiring R] [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] {i j : ι} (hij : i ≠ j)
    (u : V i) (v : V j) :
    (hmJoin H G I).adjMatrix R ⟨i, u⟩ ⟨j, v⟩ =
      H.adjMatrix R i j * (indexingMatrix (I i) R * (indexingMatrix (I j) R)ᵀ) u v := by
  rw [indexingMatrix_mul_transpose_apply]
  simp only [SimpleGraph.adjMatrix_apply, hmJoin_adj_mk_of_ne hij]
  by_cases hH : H.Adj i j <;> by_cases hI : I i u = I j v <;> simp [hH, hI]

/-- Global block-matrix factorization of the adjacency matrix of an $H_m$-join
(Lemma `\ref{Adjlem}`, `\eqref{AoomfG}`):
`A(hmJoin H G I) = blockDiagonal' (fun i ↦ A(G i)) + E_diag * joinAdjLift H R * E_diagᵀ`. -/
theorem hmJoin_adjMatrix [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) (R : Type*)
    [CommSemiring R] [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] :
    (hmJoin H G I).adjMatrix R =
      Matrix.blockDiagonal' (fun i ↦ (G i).adjMatrix R) +
        Matrix.blockDiagonal' (fun i ↦ indexingMatrix (I i) R) *
          (joinAdjLift H R : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R) *
          (Matrix.blockDiagonal' (fun i ↦ indexingMatrix (I i) R))ᵀ := by
  ext ⟨i, u⟩ ⟨j, v⟩
  rw [Matrix.add_apply, Matrix.mul_apply]
  have hrow (b : Σ _ : ι, κ) :
      (Matrix.blockDiagonal' (fun k ↦ indexingMatrix (I k) R) *
          (joinAdjLift H R : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R)) ⟨i, u⟩ b =
        H.adjMatrix R i b.1 * (if I i u = b.2 then 1 else 0) := by
    rcases b with ⟨bi, bb⟩
    rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma,
      Finset.sum_eq_single i]
    · simp only [Matrix.blockDiagonal'_apply_eq, indexingMatrix_apply]
      rw [Finset.sum_eq_single (I i u)]
      · simp only [↓reduceIte, one_mul, joinAdjLift_apply]
        by_cases hb : I i u = bb <;> simp [hb]
      · intro a _ ha
        simp [ha.symm]
      · intro hmem
        exact absurd (Finset.mem_univ (I i u)) hmem
    · intro k _ hk
      exact Finset.sum_eq_zero fun a _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  simp_rw [hrow, Matrix.transpose_apply]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single j]
  · simp only [Matrix.blockDiagonal'_apply_eq, indexingMatrix_apply]
    rw [Finset.sum_eq_single (I j v)]
    · by_cases hij : i = j
      · subst hij
        have hself : H.adjMatrix R i i = 0 := by simp [SimpleGraph.adjMatrix_apply]
        simp only [Matrix.blockDiagonal'_apply_eq, hself, zero_mul, add_zero]
        exact hmJoin_adjMatrix_apply_same H G I R i u v
      · have hzero :
            Matrix.blockDiagonal' (fun k ↦ (G k).adjMatrix R) ⟨i, u⟩ ⟨j, v⟩ = 0 :=
          Matrix.blockDiagonal'_apply_ne _ _ _ hij
        rw [hzero, zero_add]
        have hm := hmJoin_adjMatrix_apply_of_ne H G I R hij u v
        rw [indexingMatrix_mul_transpose_apply] at hm
        rw [hm]
        by_cases hI : I i u = I j v <;> simp [hI]
    · intro b _ hb
      simp [hb.symm]
    · intro hmem
      exact absurd (Finset.mem_univ (I j v)) hmem
  · intro k _ hk
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne (fun m ↦ indexingMatrix (I m) R) _ _ hk.symm, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

end AdjMatrixHmJoin

/-! ### 4. Universal adjacency matrix -/

section UniversalAdj

variable {V : Type*}

/-- The **universal adjacency matrix** $U(G) = \alpha A(G) + \beta I_n + \gamma J_n + \delta D(G)$
of a finite simple graph `G` over a ring `R`. -/
def universalAdjMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R : Type*} [Ring R] (α β γ δ : R) : Matrix V V R :=
  α • G.adjMatrix R + β • (1 : Matrix V V R) + γ • AssociationScheme.allOnes V R +
    δ • G.degMatrix R

/-- Definitional expansion of `universalAdjMatrix`. -/
theorem universalAdjMatrix_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {R : Type*} [Ring R] (α β γ δ : R) :
    universalAdjMatrix G α β γ δ =
      α • G.adjMatrix R + β • (1 : Matrix V V R) + γ • AssociationScheme.allOnes V R +
        δ • G.degMatrix R := by
  rfl

@[simp]
theorem universalAdjMatrix_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {R : Type*} [Ring R] (α β γ δ : R) (u v : V) :
    universalAdjMatrix G α β γ δ u v =
      (if u = v then β + γ + δ * (G.degree u : R) else if G.Adj u v then α + γ else γ) := by
  by_cases huv : u = v
  · subst huv
    simp [universalAdjMatrix_def, SimpleGraph.degMatrix]
  · simp [universalAdjMatrix_def, SimpleGraph.degMatrix, huv, SimpleGraph.adjMatrix_apply]
    split_ifs <;> abel

/-- Over any ring `R`, `universalAdjMatrix G α β γ δ` is symmetric. -/
theorem isSymm_universalAdjMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {R : Type*} [Ring R] (α β γ δ : R) :
    (universalAdjMatrix G α β γ δ).IsSymm := by
  ext u v
  rw [Matrix.transpose_apply, universalAdjMatrix_apply, universalAdjMatrix_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · have hvu : v ≠ u := fun h ↦ huv h.symm
    simp [huv, hvu, G.adj_comm u v]

/-- Over `ℝ`, `universalAdjMatrix G α β γ δ` is Hermitian. -/
theorem isHermitian_universalAdjMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α β γ δ : ℝ) :
    (universalAdjMatrix G α β γ δ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_universalAdjMatrix G α β γ δ

/-- Specialization `(1, 0, 0, 0)` recovers the adjacency matrix `A(G)`. -/
@[simp]
theorem universalAdjMatrix_adj (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (R : Type*) [Ring R] :
    universalAdjMatrix G (1 : R) 0 0 0 = G.adjMatrix R := by
  simp [universalAdjMatrix_def]

/-- Specialization `(-1, 0, 0, 1)` recovers the Laplacian matrix `L(G) = D(G) - A(G)`. -/
@[simp]
theorem universalAdjMatrix_lap (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (R : Type*) [Ring R] :
    universalAdjMatrix G (-1 : R) 0 0 1 = G.lapMatrix R := by
  ext u v
  by_cases huv : u = v <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, huv,
    SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- Specialization `(1, 0, 0, 1)` recovers the signless Laplacian matrix `Q(G) = D(G) + A(G)`. -/
@[simp]
theorem universalAdjMatrix_signlessLap (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (R : Type*) [Ring R] :
    universalAdjMatrix G (1 : R) 0 0 1 = G.signlessLapMatrix R := by
  simp [universalAdjMatrix_def, SimpleGraph.signlessLapMatrix_def, add_comm]

/-- Specialization `(-2, -1, 1, 0)` recovers the Seidel matrix `S(G) = J - I - 2 A(G)`. -/
@[simp]
theorem universalAdjMatrix_seidel (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (R : Type*) [Ring R] :
    universalAdjMatrix G (-2 : R) (-1) 1 0 = G.seidelMatrix R := by
  rw [universalAdjMatrix_def, SimpleGraph.seidelMatrix_def]
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, neg_smul]

/-- Specialization `(1 - a, 0, 0, a)` recovers the $A_\alpha$-matrix
`(1 - a) • A(G) + a • D(G)`. -/
theorem universalAdjMatrix_aAlpha (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {R : Type*} [Ring R] (a : R) :
    universalAdjMatrix G (1 - a) 0 0 a = (1 - a) • G.adjMatrix R + a • G.degMatrix R := by
  simp [universalAdjMatrix_def]

end UniversalAdj

/-! ### 5. $E$-Main eigenvalues and Remark `\ref{rem3}` -/

section EMainEigenvalue

variable {V κ R : Type*}

/-- An element `μ : R` is an **$E$-main eigenvalue** of `M : Matrix V V R` with respect to
`E : Matrix V κ R` if its eigenspace is not orthogonal to the column space of `E`, i.e., there is
a `μ`-eigenvector `x` of `M` satisfying `Eᴴ *ᵥ x ≠ 0` (note `x ≠ 0` holds automatically). -/
def IsEMainEigenvalue [Fintype V] [CommRing R] [StarRing R]
    (M : Matrix V V R) (E : Matrix V κ R) (μ : R) : Prop :=
  ∃ x : V → R, M *ᵥ x = μ • x ∧ Eᴴ *ᵥ x ≠ 0

/-- Definitional expansion of `IsEMainEigenvalue`. -/
theorem isEMainEigenvalue_def [Fintype V] [CommRing R] [StarRing R]
    (M : Matrix V V R) (E : Matrix V κ R) (μ : R) :
    IsEMainEigenvalue M E μ = (∃ x : V → R, M *ᵥ x = μ • x ∧ Eᴴ *ᵥ x ≠ 0) := by
  rfl

/-- Equivalence characterization of `IsEMainEigenvalue`. -/
theorem isEMainEigenvalue_iff [Fintype V] [CommRing R] [StarRing R]
    {M : Matrix V V R} {E : Matrix V κ R} {μ : R} :
    IsEMainEigenvalue M E μ ↔ ∃ x : V → R, M *ᵥ x = μ • x ∧ Eᴴ *ᵥ x ≠ 0 := by
  rfl

/-- Over `ℝ` (where `star = id`), `IsEMainEigenvalue M E μ` is equivalent to the existence of a
`μ`-eigenvector `x` with `Eᵀ *ᵥ x ≠ 0`. -/
theorem isEMainEigenvalue_iff_transpose [Fintype V] {M : Matrix V V ℝ} {E : Matrix V κ ℝ}
    {μ : ℝ} :
    IsEMainEigenvalue M E μ ↔ ∃ x : V → ℝ, M *ᵥ x = μ • x ∧ Eᵀ *ᵥ x ≠ 0 := by
  simp [isEMainEigenvalue_iff, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Any `E`-main eigenvector `x` is nonzero, so `μ` is an eigenvalue of `M`. -/
theorem IsEMainEigenvalue.exists_eigenvector [Fintype V] [CommRing R] [StarRing R]
    {M : Matrix V V R} {E : Matrix V κ R} {μ : R} (h : IsEMainEigenvalue M E μ) :
    ∃ x : V → R, x ≠ 0 ∧ M *ᵥ x = μ • x := by
  obtain ⟨x, hx, hE⟩ := h
  refine ⟨x, ?_, hx⟩
  rintro rfl
  simp at hE

/-- When `μ` is an eigenvalue of `M` (`∃ x ≠ 0, M *ᵥ x = μ • x`), `μ` is an **$E$-non-main
eigenvalue** of `M` if every `μ`-eigenvector `x` of `M` is orthogonal to the columns of `E`. -/
def IsENonMainEigenvalue [Fintype V] [CommRing R] [StarRing R]
    (M : Matrix V V R) (E : Matrix V κ R) (μ : R) : Prop :=
  (∃ x : V → R, x ≠ 0 ∧ M *ᵥ x = μ • x) ∧ ¬ IsEMainEigenvalue M E μ

/-- Definitional expansion of `IsENonMainEigenvalue`. -/
theorem isENonMainEigenvalue_def [Fintype V] [CommRing R] [StarRing R]
    (M : Matrix V V R) (E : Matrix V κ R) (μ : R) :
    IsENonMainEigenvalue M E μ =
      ((∃ x : V → R, x ≠ 0 ∧ M *ᵥ x = μ • x) ∧ ¬ IsEMainEigenvalue M E μ) := by
  rfl

/-- Equivalence characterization of `IsENonMainEigenvalue`: `μ` has a nonzero eigenvector and every
`μ`-eigenvector satisfies `Eᴴ *ᵥ x = 0`. -/
theorem isENonMainEigenvalue_iff [Fintype V] [CommRing R] [StarRing R]
    {M : Matrix V V R} {E : Matrix V κ R} {μ : R} :
    IsENonMainEigenvalue M E μ ↔
      (∃ x : V → R, x ≠ 0 ∧ M *ᵥ x = μ • x) ∧ ∀ x : V → R, M *ᵥ x = μ • x → Eᴴ *ᵥ x = 0 := by
  simp [isENonMainEigenvalue_def, isEMainEigenvalue_iff]

/-- Remark `\ref{rem3}(1)` (graph-isomorphism invariance of `(G_i, I_i)`): if `e : G₁ ≃g G₂` and
`I₁ = I₂ ∘ e`, then `(G₁, I₁)` and `(G₂, I₂)` have the exact same $E$-main eigenvalues. -/
theorem isEMainEigenvalue_congr_iso [Fintype V] {W : Type*} [Fintype W] [DecidableEq κ]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) {I₁ : V → κ} {I₂ : W → κ} (hI : ∀ v, I₁ v = I₂ (e v)) (μ : ℝ) :
    IsEMainEigenvalue (G₁.adjMatrix ℝ) (indexingMatrix I₁ ℝ) μ ↔
      IsEMainEigenvalue (G₂.adjMatrix ℝ) (indexingMatrix I₂ ℝ) μ := by
  rw [isEMainEigenvalue_iff_transpose, isEMainEigenvalue_iff_transpose]
  constructor
  · rintro ⟨x, hx, hE⟩
    refine ⟨x ∘ e.symm, ?_, ?_⟩
    · ext w
      have hw := congrFun hx (e.symm w)
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Function.comp_apply,
        Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul] at hw ⊢
      have hsum :
          (∑ u : W, if G₂.Adj w u then x (e.symm u) else 0) =
            ∑ v : V, if G₁.Adj (e.symm w) v then x v else 0 := by
        refine Finset.sum_equiv e.symm.toEquiv (fun _ ↦ by simp) fun u _ ↦ ?_
        have hadj : G₂.Adj w u ↔ G₁.Adj (e.symm w) (e.symm u) := (e.symm.map_rel_iff).symm
        simp [hadj]
      rw [hsum]
      exact hw
    · intro hzero
      apply hE
      ext t
      have ht := congrFun hzero t
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Function.comp_apply, indexingMatrix_apply] at ht ⊢
      calc
        ∑ v : V, (if I₁ v = t then (1 : ℝ) else 0) * x v
            = ∑ w : W, (if I₂ w = t then (1 : ℝ) else 0) * x (e.symm w) :=
          Finset.sum_equiv e.toEquiv (fun _ ↦ by simp) fun v _ ↦ by simp [hI v]
        _ = 0 := ht
  · rintro ⟨y, hy, hE⟩
    refine ⟨y ∘ e, ?_, ?_⟩
    · ext v
      have hv := congrFun hy (e v)
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Function.comp_apply,
        Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul] at hv ⊢
      have hsum :
          (∑ u : V, if G₁.Adj v u then y (e u) else 0) =
            ∑ w : W, if G₂.Adj (e v) w then y w else 0 := by
        refine Finset.sum_equiv e.toEquiv (fun _ ↦ by simp) fun u _ ↦ ?_
        have hadj : G₁.Adj v u ↔ G₂.Adj (e v) (e u) := e.map_rel_iff.symm
        simp [hadj]
      rw [hsum]
      exact hv
    · intro hzero
      apply hE
      ext t
      have ht := congrFun hzero t
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Function.comp_apply, indexingMatrix_apply] at ht ⊢
      calc
        ∑ w : W, (if I₂ w = t then (1 : ℝ) else 0) * y w
            = ∑ v : V, (if I₁ v = t then (1 : ℝ) else 0) * y (e v) := by
          refine Finset.sum_equiv e.symm.toEquiv (fun _ ↦ by simp) fun w _ ↦ ?_
          have hIw : I₁ (e.symm w) = I₂ w := by simpa using hI (e.symm w)
          simp [hIw]
        _ = 0 := ht

/-- Remark `\ref{rem3}(2)`: when `m = 1` (`κ = Fin 1`), an eigenvalue of `A(G)` is $E$-main
if and only if it is a classical main eigenvalue `G.IsMainEigenvalue μ`. -/
theorem isEMainEigenvalue_finOne_iff_isMainEigenvalue [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : V → Fin 1) (μ : ℝ) :
    IsEMainEigenvalue (G.adjMatrix ℝ) (indexingMatrix I ℝ) μ ↔ G.IsMainEigenvalue μ := by
  rw [isEMainEigenvalue_iff_transpose, SimpleGraph.isMainEigenvalue_iff]
  refine exists_congr fun x ↦ and_congr Iff.rfl ?_
  have hcol : ∀ v : V, I v = 0 := fun v ↦ Fin.eq_zero (I v)
  have hvec : (indexingMatrix I ℝ)ᵀ *ᵥ x = fun _ : Fin 1 ↦ ∑ v : V, x v := by
    ext t
    rw [Fin.eq_zero t, Matrix.mulVec_eq_sum]
    simp [indexingMatrix_apply, hcol]
  rw [hvec]
  constructor
  · intro hne hsum
    exact hne (funext fun _ ↦ hsum)
  · intro hsum hzero
    exact hsum (congrFun hzero 0)

/-- Remark `\ref{rem3}(2)` (non-main form): for `m = 1`, `μ` is $E$-non-main iff `μ` is an
eigenvalue of `G` and not a main eigenvalue. -/
theorem isENonMainEigenvalue_finOne_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : V → Fin 1) (μ : ℝ) :
    IsENonMainEigenvalue (G.adjMatrix ℝ) (indexingMatrix I ℝ) μ ↔
      μ ∈ G.spectrumMultiset ∧ ¬ G.IsMainEigenvalue μ := by
  rw [isENonMainEigenvalue_def, isEMainEigenvalue_finOne_iff_isMainEigenvalue]
  refine and_congr ?_ Iff.rfl
  rw [SimpleGraph.mem_spectrumMultiset_iff_exists_eigenvector]
  simp [SimpleGraph.mem_eigenspace_iff]

/-- Remark `\ref{rem3}(3)`: if every standard basis vector of `R^V` appears as a column of `E`,
then `M` has no $E$-non-main eigenvalues. -/
theorem not_isENonMainEigenvalue_of_basis_cols [Fintype V] [DecidableEq V]
    [CommRing R] [StarRing R] {M : Matrix V V R} {E : Matrix V κ R}
    (hbasis : ∀ v : V, ∃ t : κ, ∀ u : V, E u t = if u = v then 1 else 0) (μ : R) :
    ¬ IsENonMainEigenvalue M E μ := by
  rintro ⟨⟨x, hxne, hx⟩, hnon⟩
  apply hnon
  refine ⟨x, hx, ?_⟩
  have hne : ∃ v : V, x v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hxne (funext hall)
  obtain ⟨v, hv⟩ := hne
  obtain ⟨t, ht⟩ := hbasis v
  intro hzero
  have h0 := congrFun hzero t
  rw [Pi.zero_apply] at h0
  simp only [Matrix.mulVec, dotProduct] at h0
  have hdot' : (∑ u : V, (if u = v then (1 : R) else 0) * x u) = x v := by simp
  have hEq : (∑ u : V, Eᴴ t u * x u) = x v := by
    refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_) hdot'
    rw [Matrix.conjTranspose_apply, ht u]
    split_ifs <;> simp
  exact hv (hEq.symm.trans h0)

/-- Remark `\ref{rem3}(4)` (`[sachs]` Theorem 0.2): for any real Hermitian matrix `M` and any
nonzero real matrix `E ≠ 0`, there exists an eigenvalue `μ` of `M` that is $E$-main. -/
theorem exists_isEMainEigenvalue_of_isHermitian [Fintype V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {E : Matrix V κ ℝ} (hE : E ≠ 0) :
    ∃ μ : ℝ, IsEMainEigenvalue M E μ := by
  classical
  have hne : ∃ v₀ t₀, E v₀ t₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hE (Matrix.ext hall)
  obtain ⟨v₀, t₀, hvt⟩ := hne
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ E v t₀
  have hu : u ≠ 0 := fun h ↦
    hvt (by simpa [u] using congrArg (fun z : EuclideanSpace ℝ V ↦ z v₀) h)
  let b := hM.eigenvectorBasis
  have hex : ∃ k : V, inner ℝ (b k) u ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu
    have hsum : (∑ k : V, inner ℝ (b k) u • b k) = u := b.sum_repr' u
    have hzero : (∑ k : V, inner ℝ (b k) u • b k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hall k]
    exact hsum.symm.trans hzero
  obtain ⟨k, hk⟩ := hex
  refine ⟨hM.eigenvalues k, ⇑(hM.eigenvectorBasis k), hM.mulVec_eigenvectorBasis k, ?_⟩
  intro hzero
  have h0 := congrFun hzero t₀
  rw [Pi.zero_apply] at h0
  apply hk
  have hinner :
      inner ℝ (b k) u = (Eᴴ *ᵥ ⇑(hM.eigenvectorBasis k)) t₀ := by
    rw [PiLp.inner_apply, Matrix.mulVec]
    simp only [RCLike.inner_apply, conj_trivial, u, dotProduct, Matrix.conjTranspose_apply,
      star_trivial]
    rfl
  exact hinner.trans h0

/-- Remark `\ref{rem3}(4)` for $H_m$-join component graphs: for any nonempty finite graph `G`
and indexing map `I : V → κ`, there exists an `E`-main eigenvalue of `A(G)`. -/
theorem exists_isEMainEigenvalue_hmJoin [Fintype V] [Nonempty V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : V → κ) :
    ∃ μ : ℝ, IsEMainEigenvalue (G.adjMatrix ℝ) (indexingMatrix I ℝ) μ := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine exists_isEMainEigenvalue_of_isHermitian G.isHermitian_adjMatrix_real ?_
  intro hzero
  have hentry := congrArg (fun M : Matrix V κ ℝ ↦ M v₀ (I v₀)) hzero
  simp [indexingMatrix_apply] at hentry

end EMainEigenvalue

/-! ### 6. The main function $\Gamma_M(U, V)$ -/

section MainFunction

variable {V κ R K : Type*}

/-- The scalar **main function** $\Gamma_M(U, V)(\lambda) = V^{\mathsf{T}}(\lambda I - M)^{-1} U$
over a commutative ring `R`. Note `Matrix.inv` defaults to `0` when $\lambda I - M$ is singular;
downstream determinant and evaluation results guard `IsUnit (lam • 1 - M)` explicitly. -/
noncomputable def scalarMainFunc [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (U Vmat : Matrix V κ R) (lam : R) : Matrix κ κ R :=
  Vmatᵀ * (lam • (1 : Matrix V V R) - M)⁻¹ * U

/-- Definitional expansion of `scalarMainFunc`. -/
theorem scalarMainFunc_def [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (U Vmat : Matrix V κ R) (lam : R) :
    scalarMainFunc M U Vmat lam = Vmatᵀ * (lam • (1 : Matrix V V R) - M)⁻¹ * U := by
  rfl

/-- Diagonal scalar main function $\Gamma_M(U)(\lambda) := \Gamma_M(U, U)(\lambda)$. -/
noncomputable abbrev scalarMainFuncDiag [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (U : Matrix V κ R) (lam : R) : Matrix κ κ R :=
  scalarMainFunc M U U lam

/-- For any square matrix `M` over a field `K`, the matrix `RatFunc.X • 1 - M.map RatFunc.C`
over `RatFunc K` has determinant equal to `algebraMap K[X] (RatFunc K) M.charpoly`. -/
theorem det_ratFuncCharmatrix [Fintype V] [DecidableEq V] [Field K] (M : Matrix V V K) :
    ((RatFunc.X : RatFunc K) • (1 : Matrix V V (RatFunc K)) -
        M.map (RatFunc.C : K →+* RatFunc K)).det =
      algebraMap K[X] (RatFunc K) M.charpoly := by
  have hmat :
      (RatFunc.X : RatFunc K) • (1 : Matrix V V (RatFunc K)) -
          M.map (RatFunc.C : K →+* RatFunc K) =
        M.charmatrix.map (algebraMap K[X] (RatFunc K)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.charmatrix_apply_eq, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    · simp [hij, RatFunc.algebraMap_C]
  rw [hmat, Matrix.charpoly, RingHom.map_det]
  rfl

/-- Over a field `K`, `(RatFunc.X • 1 - M.map RatFunc.C).det` is always a unit in `RatFunc K`. -/
theorem isUnit_det_ratFuncCharmatrix [Fintype V] [DecidableEq V] [Field K] (M : Matrix V V K) :
    IsUnit ((RatFunc.X : RatFunc K) • (1 : Matrix V V (RatFunc K)) -
      M.map (RatFunc.C : K →+* RatFunc K)).det := by
  rw [det_ratFuncCharmatrix]
  exact (RatFunc.algebraMap_ne_zero (Matrix.charpoly_monic M).ne_zero).isUnit

/-- Over a field `K`, the matrix `RatFunc.X • 1 - M.map RatFunc.C` is unconditionally invertible
over `RatFunc K`. -/
theorem isUnit_ratFuncCharmatrix [Fintype V] [DecidableEq V] [Field K] (M : Matrix V V K) :
    IsUnit ((RatFunc.X : RatFunc K) • (1 : Matrix V V (RatFunc K)) -
      M.map (RatFunc.C : K →+* RatFunc K)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_ratFuncCharmatrix M)

/-- The **rational main function**
$\Gamma_M(U, V) = V^{\mathsf{T}} (\lambda I_n - M)^{-1} U \in M_{\kappa}(K(\lambda))$ over a
field `K`. -/
noncomputable def ratMainFunc [Fintype V] [DecidableEq V] [Field K]
    (M : Matrix V V K) (U Vmat : Matrix V κ K) : Matrix κ κ (RatFunc K) :=
  (Vmat.map (RatFunc.C : K →+* RatFunc K))ᵀ *
    ((RatFunc.X : RatFunc K) • (1 : Matrix V V (RatFunc K)) -
      M.map (RatFunc.C : K →+* RatFunc K))⁻¹ *
    (U.map (RatFunc.C : K →+* RatFunc K))

/-- Definitional expansion of `ratMainFunc`. -/
theorem ratMainFunc_def [Fintype V] [DecidableEq V] [Field K]
    (M : Matrix V V K) (U Vmat : Matrix V κ K) :
    ratMainFunc M U Vmat =
      (Vmat.map (RatFunc.C : K →+* RatFunc K))ᵀ *
        ((RatFunc.X : RatFunc K) • (1 : Matrix V V (RatFunc K)) -
          M.map (RatFunc.C : K →+* RatFunc K))⁻¹ *
        (U.map (RatFunc.C : K →+* RatFunc K)) := by
  rfl

/-- Diagonal rational main function
$\Gamma_M(U) := \Gamma_M(U, U) \in M_{\kappa}(K(\lambda))$. -/
noncomputable abbrev ratMainFuncDiag [Fintype V] [DecidableEq V] [Field K]
    (M : Matrix V V K) (U : Matrix V κ K) : Matrix κ κ (RatFunc K) :=
  ratMainFunc M U U

/-- Characterization of `scalarMainFunc M U Vmat lam`: whenever `lam • 1 - M` is invertible and
`(lam • 1 - M) * W = U`, `scalarMainFunc M U Vmat lam = Vmatᵀ * W`. -/
theorem scalarMainFunc_eq_mul_of_isUnit [Fintype V] [DecidableEq V] [Field K]
    {M : Matrix V V K} {U Vmat : Matrix V κ K} {lam : K}
    (hlam : IsUnit (lam • (1 : Matrix V V K) - M)) {W : Matrix V κ K}
    (hW : (lam • (1 : Matrix V V K) - M) * W = U) :
    scalarMainFunc M U Vmat lam = Vmatᵀ * W := by
  have hW' : W = (lam • (1 : Matrix V V K) - M)⁻¹ * U := by
    calc W = 1 * W := (Matrix.one_mul W).symm
      _ = ((lam • 1 - M)⁻¹ * (lam • 1 - M)) * W := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hlam)]
      _ = (lam • 1 - M)⁻¹ * ((lam • 1 - M) * W) := Matrix.mul_assoc _ _ _
      _ = (lam • 1 - M)⁻¹ * U := by rw [hW]
  rw [scalarMainFunc_def, Matrix.mul_assoc, ← hW']

end MainFunction

end Papers.arxiv_2402_10557
