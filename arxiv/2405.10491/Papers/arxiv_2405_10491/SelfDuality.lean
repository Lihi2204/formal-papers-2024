module

public import PaperLib.Combinatorics.AssociationScheme.Krein

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symmetric Association Schemes, Formal Self-Duality, and Numerical Self-Duality

This module formalizes the foundational symmetric-scheme identities and eigenmatrix/Krein
reindexing theory from Sections 2–4 of Kazumasa Nomura and Paul Terwilliger, *"Formal self-duality
and numerical self-duality for symmetric association schemes"* (arXiv:2405.10491), on top of Layer 3
`PaperLib.Combinatorics.AssociationScheme.*`:

1. **Symmetric relational and matrix scheme formulas**: binary-relation intersection counts
   `card_inter_eq_intersectionNumber`, symmetric diagonal valencies `k_i = p^{i₀}_{i, i}` and
   `p^{i₀}_{i, j} = δ_{i, j} k_j`, symmetry and entrywise conjugation invariance
   `E_j^T = E_j = star E_j` of primitive idempotents, eigenmatrix expansion uniqueness, and the
   real-valued Bannai--Ito formulas for `p^h_{i, j}` and `q^h_{i, j}`.
2. **Permutation reindexing of primitive idempotents**: the pointed eigenmatrix laws
   `P'_{i, j} = P_{σ(i), j}`, `Q'_{i, j} = Q_{i, σ(j)}`, `P' = T P`, and `Q' = Q T^{-1}`, the Krein
   parameter reindexing law `q'^h_{i, j} = q^{σ(h)}_{σ(i), σ(j)}`, and componentwise
   characterizations of formal and numerical self-duality under pointed permutations `σ` fixing
   `i₀`.
3. **Intended-domain witnesses**: positive `d = 2 ≥ 1` symmetric scheme witnesses on
   `cycleFourSchemeAdj` (including binary-relation consistency) and sharpness witnesses showing that
   swapping non-trivial idempotents breaks both formal and numerical self-duality.

## Main declarations

* `IsSymmRelAssociationScheme.card_inter_eq_intersectionNumber`: relation witness count matches
  `intersectionNumber`.
* `IsSymmAssociationScheme.valency_eq_intersectionNumber_zero`,
  `IsSymmAssociationScheme.intersectionNumber_i₀_upper`: symmetric valency and diagonal intersection
  laws `k_i = p^{i₀}_{i, i}` and `p^{i₀}_{i, j} = δ_{i, j} k_j`.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.isSymm_idempotent`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.map_conj_idempotent`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.eq_firstEigenmatrix_of_adj_eq_sum`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.eq_secondEigenmatrix_of_idempotent_eq_sum`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.intersectionNumber_re_eq_sum_secondEigenmatrix`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.kreinParam_re_eq_sum_firstEigenmatrix`:
  symmetric primitive idempotent properties and real-valued eigenmatrix parameter formulas.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.reindex_perm_eigenmatrices`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.reindex_perm_kreinParam`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.isFormallySelfDual_reindex_iff`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.isNumericallySelfDual_reindex_iff`:
  eigenmatrix and Krein reindexing laws under pointed permutations `σ`.
* `AssociationScheme.symmRelScheme_cycleFourScheme`,
  `AssociationScheme.not_isFormallySelfDual_cycleFourScheme_swap`: concrete `d = 2` positive and
  sharpness witnesses.

## Source correspondence

Sections 2–4 (`\label{sec:pre}`, `\label{sec:scheme}`, `\label{sec:dual}`) of
`main.tex`:
* `\label{sec:pre}`: entrywise and Kronecker product identities use `Matrix.hadamard`,
  `Matrix.kronecker`, and `Matrix.mul_kronecker_mul` from Mathlib directly.
* `\label{sec:scheme}` (`\eqref{eq:Aj}`--`\eqref{eq:qhij0}`):
  `IsSymmRelAssociationScheme.card_inter_eq_intersectionNumber`,
  `IsSymmAssociationScheme.valency_eq_intersectionNumber_zero`,
  `IsSymmAssociationScheme.intersectionNumber_i₀_upper`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.isSymm_idempotent`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.map_conj_idempotent`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.eq_firstEigenmatrix_of_adj_eq_sum`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.eq_secondEigenmatrix_of_idempotent_eq_sum`,
  `intersectionNumber_re_eq_sum_secondEigenmatrix` and `kreinParam_re_eq_sum_firstEigenmatrix` in
  `IsAssociationScheme.IsPrimitiveIdempotentBasis` (building on `IsSymmAssociationScheme`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis`, `firstEigenmatrix`, `secondEigenmatrix`, and
  `kreinParam` from Layer 3).
* `\label{sec:dual}`:
  - Formal self-duality and `\eqref{eq:phij=qhij}`, `\label{def:num}`:
    `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsFormallySelfDual`,
    `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsNumericallySelfDual`,
    `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsFormallySelfDual.isNumericallySelfDual`
    (from `PaperLib.Combinatorics.AssociationScheme.Krein` / `Delsarte`).
  - `\label{lem:Ps}` (`\eqref{eq:Pdij}`, `\eqref{eq:TP}`):
    `IsAssociationScheme.IsPrimitiveIdempotentBasis.reindex_perm_eigenmatrices`.
  - `\label{lem:qd}` (`\eqref{eq:q}`):
    `IsAssociationScheme.IsPrimitiveIdempotentBasis.reindex_perm_kreinParam`.
-/

@[expose] public section

open scoped Matrix
open AssociationScheme

namespace Papers.arxiv_2405_10491

section RelationalBridge

variable {X I : Type*} [Fintype X]

namespace IsSymmRelAssociationScheme

/-- The binary-relation intersection count `|{z ∈ X | (x, z) ∈ R i ∧ (z, y) ∈ R j}|` for any
`(x, y) ∈ R h` agrees with `intersectionNumber (fun k ↦ relAdjMatrix ℂ (R k)) i j h`. -/
theorem card_inter_eq_intersectionNumber {i₀ : I} {R : I → Set (X × X)}
    (hR : IsSymmRelAssociationScheme i₀ R) {i j h : I} {x y : X} (hxy : (x, y) ∈ R h)
    [DecidablePred fun z : X ↦ (x, z) ∈ R i ∧ (z, y) ∈ R j] :
    (Finset.univ.filter fun z : X ↦ (x, z) ∈ R i ∧ (z, y) ∈ R j).card =
      intersectionNumber (fun k ↦ relAdjMatrix ℂ (R k)) i j h := by
  classical
  have hinj : Function.Injective fun k : I ↦ (hR.1.1 k).some := by
    intro k₁ k₂ heq
    dsimp only at heq
    have hk₁ := (hR.1.1 k₁).some_mem
    have hk₂ := (hR.1.1 k₂).some_mem
    rw [heq] at hk₁
    exact (hR.1.2.1 _ _).unique hk₁ hk₂
  have hfin : Finite I := Finite.of_injective _ hinj
  let fI : Fintype I := Fintype.ofFinite I
  have hsym := isSymmAssociationScheme_relAdjMatrix_iff.mpr hR
  have h1 : relAdjMatrix ℂ (R h) x y = 1 := relAdjMatrix_apply_of_mem hxy
  have hcard := hsym.1.card_filter_eq_intersectionNumber (i := i) (j := j) h1
  convert hcard using 2
  ext z
  simp [← mem_matrixRel_iff]

end IsSymmRelAssociationScheme

end RelationalBridge

section SymmetricSchemeIdentities

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I]

namespace IsSymmAssociationScheme

/-- In a symmetric association scheme, every valency equals the diagonal intersection number
$k_i = p_{i, i}^{i_0}$. -/
theorem valency_eq_intersectionNumber_zero {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) (i : I) :
    valency A i = intersectionNumber A i i i₀ := by
  rw [hsym.1.valency_eq_intersectionNumber i,
    hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm i)]

/-- In a symmetric association scheme, $p_{i, j}^{i_0} = \delta_{i, j} k_j$. -/
theorem intersectionNumber_i₀_upper [DecidableEq I] {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) (i j : I) :
    intersectionNumber A i j i₀ = if i = j then valency A j else 0 := by
  rw [hsym.1.intersectionNumber_i₀_upper i j,
    hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm i)]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

end IsSymmAssociationScheme

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis

variable [Fintype J] [DecidableEq J] {i₀ : I} {A : I → Matrix X X ℂ}
  {hsym : IsSymmAssociationScheme i₀ A} {j₀ : J} {E : J → Matrix X X ℂ}

/-- Every primitive idempotent of a symmetric association scheme is a symmetric matrix:
$E_j^{\mathsf{T}} = E_j$. -/
theorem isSymm_idempotent (hsym : IsSymmAssociationScheme i₀ A)
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    (E j).IsSymm :=
  hsym.isSymm_of_mem_boseMesnerSubmodule (hE.mem_boseMesner j)

/-- Every primitive idempotent of a symmetric association scheme has real entries, hence satisfies
$\overline{E_j} = E_j$. -/
theorem map_conj_idempotent (hsym : IsSymmAssociationScheme i₀ A)
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    (E j).map star = E j := by
  ext x y
  simp only [Matrix.map_apply, Complex.star_def]
  exact Complex.conj_eq_iff_im.mpr
    (hsym.im_apply_eq_zero_of_isIdempotentElem (hE.mem_boseMesner j) (hE.mul_self j) x y)

/-- Uniqueness of coefficients in the first eigenmatrix expansion: if
$A_j = \sum_i c_i E_i$, then $c_i = P_{i, j}$. -/
theorem eq_firstEigenmatrix_of_adj_eq_sum {hA : IsAssociationScheme i₀ A}
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) {j : I} {c : J → ℂ}
    (hc : A j = ∑ i, c i • E i) (i : J) :
    c i = firstEigenmatrix A E i j := by
  have hdiff : ∑ r, (c r - firstEigenmatrix A E r j) • E r = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact hc.symm.trans (hE.adj_eq_sum_firstEigenmatrix j)
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hE.linearIndependent _ hdiff i)

/-- Uniqueness of coefficients in the second eigenmatrix expansion: if
$E_j = |X|^{-1} \sum_i c_i A_i$, then $c_i = Q_{i, j}$. -/
theorem eq_secondEigenmatrix_of_idempotent_eq_sum {hA : IsAssociationScheme i₀ A}
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) {j : J} {c : I → ℂ}
    (hc : E j = ((Fintype.card X : ℂ)⁻¹) • ∑ i, c i • A i) (i : I) :
    c i = secondEigenmatrix A E i j := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have hdiff : ∑ r, (c r - secondEigenmatrix A E r j) • A r = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact smul_right_injective (Matrix X X ℂ) (inv_ne_zero hcard_ne)
      (hc.symm.trans (hE.idempotent_eq_sum_secondEigenmatrix j))
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hA.linearIndependent _ hdiff i)

/-- Every entry of the first eigenmatrix of a symmetric scheme equals the complex coercion of its
real part. -/
private lemma firstEigenmatrix_eq_ofReal_re (hsym : IsSymmAssociationScheme i₀ A)
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (j : J) (i : I) :
    firstEigenmatrix A E j i = ((firstEigenmatrix A E j i).re : ℂ) :=
  Complex.ext rfl (hE.im_firstEigenmatrix_eq_zero_of_isSymm hsym j i)

/-- Every entry of the second eigenmatrix of a symmetric scheme equals the complex coercion of its
real part. -/
private lemma secondEigenmatrix_eq_ofReal_re (hsym : IsSymmAssociationScheme i₀ A)
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (i : I) (j : J) :
    secondEigenmatrix A E i j = ((secondEigenmatrix A E i j).re : ℂ) :=
  Complex.ext rfl (hE.im_secondEigenmatrix_eq_zero_of_isSymm hsym i j)

/-- Real-valued dual $Q$-formula for intersection numbers of a symmetric association scheme:
$p_{i, j}^h = \frac{k_i k_j}{|X|} \sum_{r \in J} m_r^{-2} Q_{i, r} Q_{j, r} Q_{h, r}$. -/
theorem intersectionNumber_re_eq_sum_secondEigenmatrix (hsym : IsSymmAssociationScheme i₀ A)
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (i j h : I) :
    (intersectionNumber A i j h : ℝ) =
      (((valency A i * valency A j : ℕ) : ℝ) / (Fintype.card X : ℝ)) *
        ∑ r : J, ((AssociationScheme.multiplicity (E r) : ℝ) ^ 2)⁻¹ *
          (secondEigenmatrix A E i r).re * (secondEigenmatrix A E j r).re *
            (secondEigenmatrix A E h r).re := by
  have hc := hE.intersectionNumber_eq_sum_secondEigenmatrix_of_isSymm hsym i j h
  have hc_real : ((intersectionNumber A i j h : ℝ) : ℂ) =
      ((((((valency A i * valency A j : ℕ) : ℝ) / (Fintype.card X : ℝ)) *
        ∑ r : J, ((AssociationScheme.multiplicity (E r) : ℝ) ^ 2)⁻¹ *
          (secondEigenmatrix A E i r).re * (secondEigenmatrix A E j r).re *
            (secondEigenmatrix A E h r).re : ℝ) : ℂ)) := by
    rw [Complex.ofReal_natCast, hc]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← secondEigenmatrix_eq_ofReal_re hsym hE i r,
      ← secondEigenmatrix_eq_ofReal_re hsym hE j r,
      ← secondEigenmatrix_eq_ofReal_re hsym hE h r]
  exact_mod_cast hc_real

/-- Real-valued $P$-formula for Krein parameters of a symmetric association scheme:
$q_{i, j}^h = \frac{m_i m_j}{|X|} \sum_{r \in I} k_r^{-2} P_{i, r} P_{j, r} P_{h, r}$. -/
theorem kreinParam_re_eq_sum_firstEigenmatrix (hsym : IsSymmAssociationScheme i₀ A)
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (i j h : J) :
    (kreinParam E i j h).re =
      (((AssociationScheme.multiplicity (E i) *
          AssociationScheme.multiplicity (E j) : ℕ) : ℝ) / (Fintype.card X : ℝ)) *
        ∑ r : I, ((valency A r : ℝ) ^ 2)⁻¹ *
          (firstEigenmatrix A E i r).re * (firstEigenmatrix A E j r).re *
            (firstEigenmatrix A E h r).re := by
  have hc := hE.kreinParam_eq_sum_firstEigenmatrix_of_isSymm hsym i j h
  have hc_real : ((kreinParam E i j h).re : ℂ) =
      (((((AssociationScheme.multiplicity (E i) *
          AssociationScheme.multiplicity (E j) : ℕ) : ℝ) / (Fintype.card X : ℝ)) *
        ∑ r : I, ((valency A r : ℝ) ^ 2)⁻¹ *
          (firstEigenmatrix A E i r).re * (firstEigenmatrix A E j r).re *
            (firstEigenmatrix A E h r).re : ℝ) : ℂ) := by
    rw [← hE.kreinParam_eq_ofReal_re i j h, hc]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← firstEigenmatrix_eq_ofReal_re hsym hE i r,
      ← firstEigenmatrix_eq_ofReal_re hsym hE j r,
      ← firstEigenmatrix_eq_ofReal_re hsym hE h r]
  exact_mod_cast hc_real

end IsAssociationScheme.IsPrimitiveIdempotentBasis

end SymmetricSchemeIdentities

section ReindexingAndSelfDuality

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A} {E : I → Matrix X X ℂ}

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis

/-- Permutation reindexing of the eigenmatrices: for a permutation $\sigma$ of $I$ fixing $i_0$,
$(E_{\sigma(i)})_{i \in I}$ is a primitive idempotent basis with first and second eigenmatrices
$\mathbf{P}_{i, j} = P_{\sigma(i), j}$, $\mathbf{Q}_{i, j} = Q_{i, \sigma(j)}$, and in matrix form
$\mathbf{P} = T P$ and $\mathbf{Q} = Q T^{-1}$ for $T_{i, j} = \delta_{\sigma(i), j}$. -/
theorem reindex_perm_eigenmatrices (hE : hA.IsPrimitiveIdempotentBasis i₀ E)
    (σ : Equiv.Perm I) (hσ : σ i₀ = i₀) :
    let T : Matrix I I ℂ := Matrix.of fun i j ↦ if σ i = j then 1 else 0
    hA.IsPrimitiveIdempotentBasis i₀ (E ∘ σ) ∧
      ((∀ i j, firstEigenmatrix A (E ∘ σ) i j = firstEigenmatrix A E (σ i) j) ∧
       (∀ i j, secondEigenmatrix A (E ∘ σ) i j = secondEigenmatrix A E i (σ j))) ∧
      (firstEigenmatrix A (E ∘ σ) = T * firstEigenmatrix A E ∧
       secondEigenmatrix A (E ∘ σ) = secondEigenmatrix A E * T⁻¹) :=
  ⟨hE.reindex σ hσ,
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    firstEigenmatrix_reindex_eq_permMatrix_mul A E σ,
    secondEigenmatrix_reindex_eq_mul_permMatrix_inv A E σ⟩

/-- Permutation reindexing of Krein parameters: for a permutation $\sigma$ of $I$ fixing $i_0$,
$(E_{\sigma(i)})_{i \in I}$ is a primitive idempotent basis with Krein parameters
$\mathbf{q}_{i, j}^h = q_{\sigma(i), \sigma(j)}^{\sigma(h)}$. -/
theorem reindex_perm_kreinParam (hE : hA.IsPrimitiveIdempotentBasis i₀ E)
    (σ : Equiv.Perm I) (hσ : σ i₀ = i₀) :
    hA.IsPrimitiveIdempotentBasis i₀ (E ∘ σ) ∧
      ∀ h i j, kreinParam (E ∘ σ) i j h = kreinParam E (σ i) (σ j) (σ h) :=
  ⟨hE.reindex σ hσ, fun _ _ _ ↦ rfl⟩

/-- Entrywise characterization of formal self-duality under a pointed permutation $\sigma$ fixing
$i_0$. -/
theorem isFormallySelfDual_reindex_iff (hE : hA.IsPrimitiveIdempotentBasis i₀ E)
    (σ : Equiv.Perm I) (hσ : σ i₀ = i₀) :
    (hE.reindex σ hσ).IsFormallySelfDual ↔
      ∀ i j, firstEigenmatrix A E (σ i) j = secondEigenmatrix A E i (σ j) := by
  rw [(hE.reindex σ hσ).isFormallySelfDual_iff]
  exact ⟨fun h i j ↦ congr_fun (congr_fun h i) j, fun h ↦ Matrix.ext h⟩

/-- Entrywise characterization of numerical self-duality under a pointed permutation $\sigma$ fixing
$i_0$. -/
theorem isNumericallySelfDual_reindex_iff (hE : hA.IsPrimitiveIdempotentBasis i₀ E)
    (σ : Equiv.Perm I) (hσ : σ i₀ = i₀) :
    (hE.reindex σ hσ).IsNumericallySelfDual ↔
      ∀ h i j, (intersectionNumber A i j h : ℂ) = kreinParam E (σ i) (σ j) (σ h) := by
  rw [(hE.reindex σ hσ).isNumericallySelfDual_iff]
  simp only [kreinParam_reindex]

end IsAssociationScheme.IsPrimitiveIdempotentBasis

end ReindexingAndSelfDuality

section IntendedDomainWitnesses

namespace AssociationScheme

/-- Concrete positive $d = 2$ symmetric binary-relation scheme on `Bool × Bool`, witnessing joint
consistency of symmetric relational schemes, formal self-duality, numerical self-duality, and
non-trivial eigenmatrix/Krein parameter values. -/
theorem symmRelScheme_cycleFourScheme :
    let R : Fin 3 → Set ((Bool × Bool) × (Bool × Bool)) :=
      fun i ↦ {p | cycleFourClass p.1 p.2 = i}
    IsSymmRelAssociationScheme (0 : Fin 3) R ∧
      (∀ i, relAdjMatrix ℂ (R i) = cycleFourSchemeAdj i) ∧
      isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.IsFormallySelfDual ∧
      isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.IsNumericallySelfDual := by
  refine ⟨isSymmAssociationScheme_relAdjMatrix_iff.mp ?_, fun i ↦ (cycleFourSchemeAdj_def i).symm,
    isFormallySelfDual_cycleFourScheme, isNumericallySelfDual_cycleFourScheme⟩
  rw [show (fun i ↦ relAdjMatrix ℂ {p | cycleFourClass p.1 p.2 = i}) = cycleFourSchemeAdj from
    funext fun i ↦ (cycleFourSchemeAdj_def i).symm]
  exact isSymmAssociationScheme_cycleFourSchemeAdj

/-- Concrete sharpness witness: swapping the two non-trivial primitive idempotents of the $2$-class
Hamming scheme $H(2, 2)$ violates formal self-duality as well as numerical self-duality. -/
theorem not_isFormallySelfDual_cycleFourScheme_swap :
    ¬ (isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.reindex (k₀ := 0)
        (Equiv.swap (1 : Fin 3) 2) (by decide)).IsFormallySelfDual :=
  fun hsd ↦ not_isNumericallySelfDual_cycleFourScheme_swap hsd.isNumericallySelfDual

end AssociationScheme

end IntendedDomainWitnesses

end Papers.arxiv_2405_10491
