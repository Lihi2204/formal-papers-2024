module

public import PaperLib.Combinatorics.AssociationScheme.Krein
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2405_10491.SelfDuality
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Elementary Abelian $2$-Group Schemes, Kronecker Structure, and Self-Duality Criteria

This module formalizes the general-$m$ theory of the elementary abelian $2$-group association
scheme $\mathcal{X}^{(m)}$ on $G = (\mathbb{Z}/2\mathbb{Z})^m$ (`Fin m → ZMod 2`) from Section 5
(`\label{sec:ex}`, preceding Example `\label{example}`) of Kazumasa Nomura and Paul Terwilliger,
*"Formal self-duality and numerical self-duality for symmetric association schemes"*
(arXiv:2405.10491):

1. **Group scheme $\mathcal{X}^{(m)}$ and bicharacter eigenmatrices**: construction of the binary
   relations $R_x = \{(y, y + x) \mid y \in G\}$ (`elemAbelRel`), adjacency matrices
   `elemAbelAdj m x` (`translationSchemeAdj id x`), and primitive idempotents
   `elemAbelIdempotent m x` (`translationSchemeIdempotent id (elemAbelChar m) x`) via the symmetric
   nondegenerate bicharacter $\chi(x, y) = (-1)^{\langle x, y \rangle}$, yielding formal
   self-duality $P^{(m)} = Q^{(m)} = ((-1)^{\langle x, y \rangle})_{x, y}$ and numerical
   self-duality $p_{x, y}^z = q_{x, y}^z = \delta_{x + y, z}$ for all $m \in \mathbb{N}$.
2. **Base $m = 1$ and Kronecker product structure**: explicit $2 \times 2$ matrices $A_0^{(1)},
   A_1^{(1)}, E_0^{(1)}, E_1^{(1)}, P^{(1)} = Q^{(1)}$ on `ZMod 2`, entrywise and inductive
   Kronecker factorizations of $A_x^{(m)}$ and $E_x^{(m)}$, and Kronecker-power factorization
   $P^{(m)} = Q^{(m)} = (P^{(1)})^{\otimes m}$ via `Matrix.kroneckerPower`.
3. **Numerical vs. formal self-duality for reordered idempotents**: additivity equivalence for
   $\mathbb{Z}_2$-linear maps (`isLinearMap_zmod_two_iff_add`), exact characterization of
   numerically self-dual pointed orderings as $\mathbb{Z}_2$-linear bijections
   (`isNumericallySelfDual_elemAbel_reindex_iff`), self-adjointness and symmetric standard-basis
   matrix characterizations of formal self-duality (`isLinearMap_of_elemAbelBilin_adj`,
   `elemAbelBilin_adj_iff_exists_isLinearMap_isSymm`,
   `isFormallySelfDual_elemAbel_reindex_iff`, and `elemAbel_reindex_selfDuality_of_linear`).
4. **Intended-domain witnesses**: positive $m = 2$ non-identity symmetric linear reordering witness
   and $m = 3$ non-linear bijection counterexample failing numerical self-duality.

## Main declarations

* `AssociationScheme.elemAbelRel`, `AssociationScheme.elemAbelBilin`,
  `AssociationScheme.elemAbelChar`, `AssociationScheme.elemAbelAdj`,
  `AssociationScheme.elemAbelIdempotent`: elementary abelian $2$-group scheme carriers.
* `AssociationScheme.isSymmRelAssociationScheme_elemAbelRel`,
  `AssociationScheme.isSymmAssociationScheme_elemAbelAdj`,
  `AssociationScheme.isPrimitiveIdempotentBasis_elemAbel`,
  `AssociationScheme.isFormallySelfDual_elemAbel`,
  `AssociationScheme.isNumericallySelfDual_elemAbel`,
  `AssociationScheme.intersectionNumber_elemAbelAdj`,
  `AssociationScheme.kreinParam_elemAbelIdempotent`: scheme structure, eigenmatrices, self-duality,
  and structure constants $p_{x, y}^z = q_{x, y}^z = \delta_{x + y, z}$.
* `AssociationScheme.elemAbelAdjOne`, `AssociationScheme.elemAbelIdempotentOne`,
  `AssociationScheme.elemAbelEigenOne`, `AssociationScheme.elemAbelAdj_succ_reindex`,
  `AssociationScheme.elemAbelIdempotent_succ_reindex`,
  `AssociationScheme.firstEigenmatrix_elemAbel_eq_kroneckerPower`,
  `AssociationScheme.secondEigenmatrix_elemAbel_eq_kroneckerPower`: $m = 1$ evaluations and
  Kronecker factorizations.
* `AssociationScheme.isLinearMap_zmod_two_iff_add`,
  `AssociationScheme.isNumericallySelfDual_elemAbel_reindex_iff`,
  `AssociationScheme.isLinearMap_of_elemAbelBilin_adj`,
  `AssociationScheme.elemAbelBilin_adj_iff_exists_isLinearMap_isSymm`,
  `AssociationScheme.isFormallySelfDual_elemAbel_reindex_iff`,
  `AssociationScheme.elemAbel_reindex_selfDuality_of_linear`: classifications of numerically and
  formally self-dual orderings.

## Source correspondence

Section 5 (`\label{sec:ex}`, preceding `\label{example}`) of
`main.tex`:
* `\eqref{eq:defG}` and scheme structure: `card_fin_zmod_two`, `elemAbelRel`,
  `isSymmRelAssociationScheme_elemAbelRel`, `isSymmAssociationScheme_elemAbelAdj`,
  `isPrimitiveIdempotentBasis_elemAbel`.
* `m = 1` case and `\eqref{eq:P1xy}`: `elemAbelAdjOne`, `elemAbelIdempotentOne`,
  `elemAbelEigenOne`, `elemAbelAdjOne_zero`, `elemAbelAdjOne_one`, `elemAbelIdempotentOne_zero`,
  `elemAbelIdempotentOne_one`, `elemAbelAdj_one_reindex`, `elemAbelIdempotent_one_reindex`,
  `firstEigenmatrix_elemAbel_one_reindex`, `secondEigenmatrix_elemAbel_one_reindex`.
* `\eqref{eq:defAx}`, `\eqref{eq:defEx}`, products, `\eqref{eq:pcab}`, and `\eqref{eq:Qxy}`:
  `elemAbelAdj_apply_eq_prod`, `elemAbelAdj_succ_reindex`, `elemAbelIdempotent_apply_eq_prod`,
  `elemAbelIdempotent_succ_reindex`, `elemAbelAdj_mul`, `elemAbelIdempotent_hadamard`,
  `intersectionNumber_elemAbelAdj`, `kreinParam_elemAbelIdempotent`,
  `firstEigenmatrix_elemAbel_eq_kroneckerPower`, `secondEigenmatrix_elemAbel_eq_kroneckerPower`,
  `firstEigenmatrix_elemAbel_apply`, `secondEigenmatrix_elemAbel_apply`.
* `\label{lem:linear}`: `isLinearMap_zmod_two_iff_add`, `map_zero_of_isLinearMap_zmod_two`.
* `\label{thm:main1}`: `isNumericallySelfDual_elemAbel_reindex_iff`.
* `\eqref{eq:condsig}`, `\eqref{eq:xei}`, and `\label{lem:linear2}`:
  `eq_sum_elemAbelBilin_smul_single`, `isLinearMap_of_elemAbelBilin_adj`.
* `\eqref{eq:esamplepre}` and `\label{lem:example}`: `toMatrix'_elemAbel_apply`,
  `elemAbelBilin_adj_iff_exists_isLinearMap_isSymm`.
* `\label{thm:main3}`: `isFormallySelfDual_elemAbel_reindex_iff`.
* `\label{cor:main}`: `elemAbel_reindex_selfDuality_of_linear`.
-/

@[expose] public section

open scoped Matrix Kronecker
open _root_.AssociationScheme

namespace Papers.arxiv_2405_10491

namespace AssociationScheme

section ElemAbelGroupAndRel

private lemma zmod_two_neg (a : ZMod 2) : -a = a := by fin_cases a <;> rfl

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private lemma elemAbel_neg {m : ℕ} (x : Fin m → ZMod 2) : -x = x :=
  funext fun i ↦ zmod_two_neg (x i)

private lemma elemAbel_add_self {m : ℕ} (x : Fin m → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod_two_add_self (x i)

private lemma elemAbel_sub_eq_add {m : ℕ} (x y : Fin m → ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, elemAbel_neg]

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma neg_one_pow_zmod_two (a : ZMod 2) :
    (-1 : ℂ) ^ a.val = if a = 0 then 1 else -1 := by
  rcases zmod_two_cases a with rfl | rfl
  · rw [show (0 : ZMod 2).val = 0 from rfl, pow_zero, ite_eq_left rfl]
  · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, ite_eq_right (by decide)]

private lemma neg_one_pow_zmod_two_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [neg_one_pow_zmod_two, neg_one_pow_zmod_two, neg_one_pow_zmod_two]
  rcases zmod_two_cases a with rfl | rfl
  · rcases zmod_two_cases b with rfl | rfl
    · rw [zero_add, ite_eq_left rfl, mul_one]
    · rw [zero_add, ite_eq_left rfl, ite_eq_right (by decide), one_mul]
  · rcases zmod_two_cases b with rfl | rfl
    · rw [add_zero, ite_eq_right (by decide), ite_eq_left rfl, mul_one]
    · rw [ite_eq_left (by decide : (1 + 1 : ZMod 2) = 0), ite_eq_right (by decide), neg_mul_neg,
        mul_one]

private lemma zmod_two_eq_of_neg_one_pow_eq {a b : ZMod 2}
    (h : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val) : a = b := by
  rw [neg_one_pow_zmod_two, neg_one_pow_zmod_two] at h
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · rfl
  · rw [ite_eq_left rfl, ite_eq_right (by decide)] at h
    norm_num at h
  · rw [ite_eq_right (by decide), ite_eq_left rfl] at h
    norm_num at h
  · rfl

/-- Cardinality of the elementary abelian $2$-group $G^{(m)} = (\mathbb{Z}/2\mathbb{Z})^m$:
$|G^{(m)}| = 2^m$. -/
lemma card_fin_zmod_two (m : ℕ) : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
  simp

/-- Binary relation $R_x = \{(y, y + x) \mid y \in G^{(m)}\}$ of the elementary abelian
$2$-group scheme $\mathcal{X}^{(m)}$. -/
def elemAbelRel (m : ℕ) (x : Fin m → ZMod 2) : Set ((Fin m → ZMod 2) × (Fin m → ZMod 2)) :=
  {p | p.2 = p.1 + x}

/-- Definitional unfolding of `AssociationScheme.elemAbelRel`. -/
lemma elemAbelRel_def (m : ℕ) (x : Fin m → ZMod 2) :
    elemAbelRel m x = {p : (Fin m → ZMod 2) × (Fin m → ZMod 2) | p.2 = p.1 + x} := rfl

/-- Membership characterization of `AssociationScheme.elemAbelRel`. -/
@[simp, grind =] lemma mem_elemAbelRel_iff {m : ℕ} {x u v : Fin m → ZMod 2} :
    (u, v) ∈ elemAbelRel m x ↔ v = u + x := Iff.rfl

/-- Standard dot-product symmetric $\mathbb{Z}_2$-bilinear form
$\langle x, y \rangle = \sum_{i=1}^m x_i y_i$ on $G^{(m)} = (\mathbb{Z}/2\mathbb{Z})^m$. -/
def elemAbelBilin (m : ℕ) (x y : Fin m → ZMod 2) : ZMod 2 :=
  ∑ i : Fin m, x i * y i

/-- Definitional unfolding of `AssociationScheme.elemAbelBilin`. -/
lemma elemAbelBilin_def (m : ℕ) (x y : Fin m → ZMod 2) :
    elemAbelBilin m x y = ∑ i : Fin m, x i * y i := rfl

/-- Evaluation characterization of `AssociationScheme.elemAbelBilin`. -/
@[grind =] lemma elemAbelBilin_apply (m : ℕ) (x y : Fin m → ZMod 2) :
    elemAbelBilin m x y = ∑ i : Fin m, x i * y i := rfl

/-- Symmetry of the dot-product form on $G^{(m)}$: $\langle x, y \rangle = \langle y, x \rangle$. -/
lemma elemAbelBilin_symm (m : ℕ) (x y : Fin m → ZMod 2) :
    elemAbelBilin m x y = elemAbelBilin m y x := by
  simp only [elemAbelBilin_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

@[simp] lemma elemAbelBilin_zero_left (m : ℕ) (y : Fin m → ZMod 2) : elemAbelBilin m 0 y = 0 := by
  simp [elemAbelBilin_apply]

@[simp] lemma elemAbelBilin_zero_right (m : ℕ) (x : Fin m → ZMod 2) : elemAbelBilin m x 0 = 0 := by
  simp [elemAbelBilin_apply]

lemma elemAbelBilin_add_left (m : ℕ) (x₁ x₂ y : Fin m → ZMod 2) :
    elemAbelBilin m (x₁ + x₂) y = elemAbelBilin m x₁ y + elemAbelBilin m x₂ y := by
  simp only [elemAbelBilin_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma elemAbelBilin_add_right (m : ℕ) (x y₁ y₂ : Fin m → ZMod 2) :
    elemAbelBilin m x (y₁ + y₂) = elemAbelBilin m x y₁ + elemAbelBilin m x y₂ := by
  rw [elemAbelBilin_symm m x, elemAbelBilin_add_left, elemAbelBilin_symm m x,
    elemAbelBilin_symm m x]

lemma elemAbelBilin_smul_left (m : ℕ) (c : ZMod 2) (x y : Fin m → ZMod 2) :
    elemAbelBilin m (c • x) y = c * elemAbelBilin m x y := by
  simp only [elemAbelBilin_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma elemAbelBilin_smul_right (m : ℕ) (c : ZMod 2) (x y : Fin m → ZMod 2) :
    elemAbelBilin m x (c • y) = c * elemAbelBilin m x y := by
  rw [elemAbelBilin_symm m x, elemAbelBilin_smul_left, elemAbelBilin_symm m x]

/-- Evaluating `elemAbelBilin m` on standard basis vectors `Pi.single i 1` yields the Kronecker
delta $\delta_{i, j}$. -/
lemma elemAbelBilin_single_single (m : ℕ) (i j : Fin m) :
    elemAbelBilin m (Pi.single i 1 : Fin m → ZMod 2) (Pi.single j 1) = if i = j then 1 else 0 := by
  classical
  simp only [elemAbelBilin_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro k _ hki
    simp [hki]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Evaluating $\langle x, e_i \rangle$ extracts the $i$-th coordinate $x_i$. -/
@[simp] lemma elemAbelBilin_single_right (m : ℕ) (x : Fin m → ZMod 2) (i : Fin m) :
    elemAbelBilin m x (Pi.single i (1 : ZMod 2)) = x i := by
  classical
  simp only [elemAbelBilin_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Evaluating $\langle e_i, x \rangle$ extracts the $i$-th coordinate $x_i$. -/
@[simp] lemma elemAbelBilin_single_left (m : ℕ) (i : Fin m) (x : Fin m → ZMod 2) :
    elemAbelBilin m (Pi.single i (1 : ZMod 2)) x = x i := by
  rw [elemAbelBilin_symm, elemAbelBilin_single_right]

/-- Orthonormal basis expansion $x = \sum_{i=1}^m \langle x, e_i \rangle e_i$ on $G^{(m)}$. -/
theorem eq_sum_elemAbelBilin_smul_single {m : ℕ} (x : Fin m → ZMod 2) :
    x = ∑ i : Fin m, elemAbelBilin m x (Pi.single i (1 : ZMod 2)) • Pi.single i (1 : ZMod 2) := by
  classical
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, elemAbelBilin_single_right]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Nondegeneracy of the standard dot-product bilinear form on $G^{(m)}$. -/
lemma elemAbelBilin_nondeg {m : ℕ} {x : Fin m → ZMod 2} (hx : ∀ y, elemAbelBilin m x y = 0) :
    x = 0 :=
  funext fun i ↦ (elemAbelBilin_single_right m x i).symm.trans (hx (Pi.single i 1))

/-- Bicharacter $\chi(x, y) = (-1)^{\langle x, y \rangle} \in \mathbb{C}$ on $G^{(m)}$. -/
def elemAbelChar (m : ℕ) (x y : Fin m → ZMod 2) : ℂ :=
  (-1 : ℂ) ^ (elemAbelBilin m x y).val

/-- Definitional unfolding of `AssociationScheme.elemAbelChar`. -/
lemma elemAbelChar_def (m : ℕ) (x y : Fin m → ZMod 2) :
    elemAbelChar m x y = (-1 : ℂ) ^ (elemAbelBilin m x y).val := rfl

/-- Alternative case-split evaluation of `AssociationScheme.elemAbelChar`:
$(-1)^{\langle x, y \rangle}$ equals `1` if $\langle x, y \rangle = 0$ and `-1` otherwise. -/
lemma elemAbelChar_eq_ite (m : ℕ) (x y : Fin m → ZMod 2) :
    elemAbelChar m x y = if elemAbelBilin m x y = 0 then (1 : ℂ) else -1 :=
  (elemAbelChar_def m x y).trans (neg_one_pow_zmod_two _)

/-- Symmetry of the bicharacter: $(-1)^{\langle x, y \rangle} = (-1)^{\langle y, x \rangle}$. -/
lemma elemAbelChar_symm (m : ℕ) (x y : Fin m → ZMod 2) :
    elemAbelChar m x y = elemAbelChar m y x := by
  rw [elemAbelChar_def, elemAbelChar_def, elemAbelBilin_symm]

@[simp] lemma elemAbelChar_zero_left (m : ℕ) (y : Fin m → ZMod 2) : elemAbelChar m 0 y = 1 := by
  simp [elemAbelChar_def]

@[simp] lemma elemAbelChar_zero_right (m : ℕ) (x : Fin m → ZMod 2) : elemAbelChar m x 0 = 1 := by
  simp [elemAbelChar_def]

lemma elemAbelChar_add_left (m : ℕ) (x₁ x₂ y : Fin m → ZMod 2) :
    elemAbelChar m (x₁ + x₂) y = elemAbelChar m x₁ y * elemAbelChar m x₂ y := by
  rw [elemAbelChar_def, elemAbelChar_def, elemAbelChar_def, elemAbelBilin_add_left,
    neg_one_pow_zmod_two_add]

lemma elemAbelChar_add_right (m : ℕ) (x y₁ y₂ : Fin m → ZMod 2) :
    elemAbelChar m x (y₁ + y₂) = elemAbelChar m x y₁ * elemAbelChar m x y₂ := by
  rw [elemAbelChar_symm m x, elemAbelChar_add_left, elemAbelChar_symm m x, elemAbelChar_symm m x]

@[simp] lemma elemAbelChar_star (m : ℕ) (x y : Fin m → ZMod 2) :
    star (elemAbelChar m x y) = elemAbelChar m x y := by
  rw [elemAbelChar_eq_ite]
  split_ifs <;> simp

lemma elemAbelChar_eq_one_iff (m : ℕ) (x y : Fin m → ZMod 2) :
    elemAbelChar m x y = 1 ↔ elemAbelBilin m x y = 0 := by
  rw [elemAbelChar_eq_ite]
  split_ifs with h
  · simp only [true_iff]; exact h
  · constructor
    · intro h1; norm_num at h1
    · intro h0; exact absurd h0 h

lemma elemAbelChar_nondeg {m : ℕ} {x : Fin m → ZMod 2} (hx : ∀ y, elemAbelChar m x y = 1) :
    x = 0 :=
  elemAbelBilin_nondeg fun y ↦ (elemAbelChar_eq_one_iff m x y).mp (hx y)

/-- Product factorization $(-1)^{\langle x, y \rangle} = \prod_{i} (-1)^{x_i y_i}$ across the $m$
coordinates of $G^{(m)}$. -/
lemma elemAbelChar_prod (m : ℕ) (x y : Fin m → ZMod 2) :
    elemAbelChar m x y = ∏ i : Fin m, (-1 : ℂ) ^ (x i * y i).val := by
  have helper : ∀ (n : ℕ) (f : Fin n → ZMod 2),
      (-1 : ℂ) ^ (∑ i : Fin n, f i).val = ∏ i : Fin n, (-1 : ℂ) ^ (f i).val := by
    intro n f
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ, neg_one_pow_zmod_two_add, ih]
  simpa [elemAbelChar_def, elemAbelBilin_apply] using helper m (fun i ↦ x i * y i)

end ElemAbelGroupAndRel

section ElemAbelScheme

/-- Associate matrix $A_x^{(m)}$ of the elementary abelian $2$-group scheme $\mathcal{X}^{(m)}$
indexed by $x \in (\mathbb{Z}/2\mathbb{Z})^m$. -/
noncomputable def elemAbelAdj (m : ℕ) (x : Fin m → ZMod 2) :
    Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ :=
  translationSchemeAdj id x

/-- Definitional unfolding of `AssociationScheme.elemAbelAdj`. -/
lemma elemAbelAdj_def (m : ℕ) (x : Fin m → ZMod 2) :
    elemAbelAdj m x = translationSchemeAdj id x := rfl

/-- Entrywise characterization of `AssociationScheme.elemAbelAdj`:
$(A_x^{(m)})_{u, v} = 1$ iff $u + x = v$, and $0$ otherwise. -/
@[simp, grind =] lemma elemAbelAdj_apply (m : ℕ) (x u v : Fin m → ZMod 2) :
    elemAbelAdj m x u v = if u + x = v then (1 : ℂ) else 0 := by
  rw [elemAbelAdj_def, translationSchemeAdj_apply]
  have hiff : v - u = x ↔ u + x = v := by
    rw [sub_eq_iff_eq_add, add_comm u x, eq_comm]
  by_cases h : v - u = x
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- Correspondence between `elemAbelAdj` and the relational adjacency matrix `relAdjMatrix` of
`elemAbelRel`. -/
lemma elemAbelAdj_eq_relAdjMatrix (m : ℕ) (x : Fin m → ZMod 2) :
    elemAbelAdj m x = relAdjMatrix ℂ (elemAbelRel m x) := by
  ext u v
  rw [elemAbelAdj_apply]
  by_cases h : u + x = v
  · rw [ite_eq_left h, relAdjMatrix_apply_of_mem ((mem_elemAbelRel_iff).mpr h.symm)]
  · rw [ite_eq_right h, relAdjMatrix_apply_of_notMem (mt (mem_elemAbelRel_iff).mp (Ne.symm h))]

/-- Multiplication of associate matrices of $\mathcal{X}^{(m)}$:
$A_x^{(m)} A_y^{(m)} = A_{x + y}^{(m)}$. -/
@[simp] theorem elemAbelAdj_mul (m : ℕ) (x y : Fin m → ZMod 2) :
    elemAbelAdj m x * elemAbelAdj m y = elemAbelAdj m (x + y) := by
  classical
  ext u v
  simp only [Matrix.mul_apply, elemAbelAdj_apply]
  rw [Finset.sum_eq_single (u + x)]
  · rw [ite_eq_left rfl, one_mul, add_assoc]
  · intro z _ hzx
    rw [ite_eq_right (Ne.symm hzx), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For every $m \in \mathbb{N}$, $\mathcal{X}^{(m)}$ is a symmetric matrix association scheme. -/
theorem isSymmAssociationScheme_elemAbelAdj (m : ℕ) :
    IsSymmAssociationScheme (0 : Fin m → ZMod 2) (elemAbelAdj m) := by
  classical
  have hsym : ∀ x : Fin m → ZMod 2, (elemAbelAdj m x).IsSymm := fun x ↦ by
    ext u v
    rw [Matrix.transpose_apply, elemAbelAdj_apply, elemAbelAdj_apply]
    have hiff : v + x = u ↔ u + x = v :=
      ⟨fun h ↦ by rw [← h, add_assoc, elemAbel_add_self, add_zero],
       fun h ↦ by rw [← h, add_assoc, elemAbel_add_self, add_zero]⟩
    by_cases h : v + x = u
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  refine ⟨⟨fun x u v ↦ ?_, fun x h0 ↦ ?_, ?_, ?_, fun x ↦ ⟨x, hsym x⟩, fun x y ↦ ?_⟩, hsym⟩
  · rw [elemAbelAdj_apply]
    split_ifs <;> simp
  · have h0x := congr_fun (congr_fun h0 0) x
    rw [elemAbelAdj_apply, zero_add, ite_eq_left rfl, Matrix.zero_apply] at h0x
    exact one_ne_zero h0x
  · ext u v
    rw [elemAbelAdj_apply, add_zero, Matrix.one_apply]
  · ext u v
    rw [Matrix.sum_apply, allOnes_apply]
    rw [Finset.sum_eq_single (v - u)]
    · rw [elemAbelAdj_apply, ite_eq_left (add_sub_cancel u v)]
    · intro x _ hx
      have hne : u + x ≠ v := fun h ↦ hx (by rw [← h, add_sub_cancel_left])
      rw [elemAbelAdj_apply, ite_eq_right hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine ⟨fun z ↦ if z = x + y then (1 : ℂ) else 0, ?_⟩
    rw [elemAbelAdj_mul, Finset.sum_eq_single (x + y)]
    · simp
    · intro z _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- For every $m \in \mathbb{N}$, $(G^{(m)}, \{R_x\}_{x \in G^{(m)}})$ is a symmetric
binary-relation association scheme. -/
theorem isSymmRelAssociationScheme_elemAbelRel (m : ℕ) :
    IsSymmRelAssociationScheme (0 : Fin m → ZMod 2) (elemAbelRel m) := by
  refine isSymmAssociationScheme_relAdjMatrix_iff.mp ?_
  rw [show (fun x ↦ relAdjMatrix ℂ (elemAbelRel m x)) = elemAbelAdj m from
    funext fun x ↦ (elemAbelAdj_eq_relAdjMatrix m x).symm]
  exact isSymmAssociationScheme_elemAbelAdj m

/-- Every relation of $\mathcal{X}^{(m)}$ has valency $k_x = 1$. -/
@[simp] theorem valency_elemAbelAdj (m : ℕ) (x : Fin m → ZMod 2) :
    valency (elemAbelAdj m) x = 1 := by
  classical
  rw [← (isSymmAssociationScheme_elemAbelAdj m).1.card_row_eq_valency x 0]
  have hfilt : (Finset.univ.filter fun y : Fin m → ZMod 2 ↦ elemAbelAdj m x 0 y = 1) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      elemAbelAdj_apply, zero_add]
    split_ifs with hy <;> simp [hy, eq_comm]
  rw [hfilt, Finset.card_singleton]

/-- Every intersection number of $\mathcal{X}^{(m)}$ satisfies $p_{x, y}^z = \delta_{x + y, z}$. -/
@[simp] theorem intersectionNumber_elemAbelAdj (m : ℕ) (x y z : Fin m → ZMod 2) :
    intersectionNumber (elemAbelAdj m) x y z = if x + y = z then 1 else 0 := by
  classical
  have hmul : elemAbelAdj m x * elemAbelAdj m y =
      ∑ w : Fin m → ZMod 2, (if x + y = w then (1 : ℂ) else 0) • elemAbelAdj m w := by
    rw [elemAbelAdj_mul, Finset.sum_eq_single (x + y)]
    · simp
    · intro w _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hp := ((isSymmAssociationScheme_elemAbelAdj m).1.eq_intersectionNumber_of_mul_eq_sum
    hmul z).symm
  by_cases hxy : x + y = z
  · rw [ite_eq_left hxy] at hp ⊢
    exact_mod_cast hp
  · rw [ite_eq_right hxy] at hp ⊢
    exact_mod_cast hp

/-- Primitive idempotent $E_x^{(m)}$ of $\mathcal{X}^{(m)}$ indexed by
$x \in (\mathbb{Z}/2\mathbb{Z})^m$. -/
noncomputable def elemAbelIdempotent (m : ℕ) (x : Fin m → ZMod 2) :
    Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ :=
  translationSchemeIdempotent id (elemAbelChar m) x

/-- Definitional unfolding of `AssociationScheme.elemAbelIdempotent`. -/
lemma elemAbelIdempotent_def (m : ℕ) (x : Fin m → ZMod 2) :
    elemAbelIdempotent m x = translationSchemeIdempotent id (elemAbelChar m) x := rfl

/-- Entrywise characterization of `AssociationScheme.elemAbelIdempotent`:
$(E_x^{(m)})_{u, v} = 2^{-m} (-1)^{\langle x, u + v \rangle}$. -/
@[simp, grind =] lemma elemAbelIdempotent_apply (m : ℕ) (x u v : Fin m → ZMod 2) :
    elemAbelIdempotent m x u v = ((2 ^ m : ℂ)⁻¹) * elemAbelChar m x (u + v) := by
  classical
  rw [elemAbelIdempotent_def, translationSchemeIdempotent_apply]
  have hfilt : (Finset.univ.filter fun g : Fin m → ZMod 2 ↦ id g = x) = {x} := by
    ext g; simp
  rw [hfilt, Finset.sum_singleton, card_fin_zmod_two, elemAbel_sub_eq_add]
  norm_cast

private lemma elemAbel_primitive_and_eigen (m : ℕ) :
    (isSymmAssociationScheme_elemAbelAdj m).1.IsPrimitiveIdempotentBasis
      (0 : Fin m → ZMod 2) (elemAbelIdempotent m) ∧
    (∀ j i, firstEigenmatrix (elemAbelAdj m) (elemAbelIdempotent m) j i =
      elemAbelChar m j i) ∧
    (∀ i j, secondEigenmatrix (elemAbelAdj m) (elemAbelIdempotent m) i j =
      elemAbelChar m i j) := by
  classical
  have hP : ∀ g i : Fin m → ZMod 2,
      ∑ h ∈ Finset.univ.filter (fun h : Fin m → ZMod 2 ↦ id h = i), elemAbelChar m g h =
        elemAbelChar m (id g) i := fun g i ↦ by
    have hfilt : (Finset.univ.filter fun h : Fin m → ZMod 2 ↦ id h = i) = {i} := by
      ext h; simp
    rw [hfilt, Finset.sum_singleton]; rfl
  obtain ⟨hB, hPf, hQf⟩ := isPrimitiveIdempotentBasis_translationScheme
    (isSymmAssociationScheme_elemAbelAdj m) (fun _ ↦ Iff.rfl) (fun g ↦ elemAbel_neg g)
    Function.surjective_id (elemAbelChar_zero_left m) (elemAbelChar_add_left m)
    (elemAbelChar_symm m) (fun a b ↦ by rw [elemAbelChar_star, elemAbel_neg])
    (fun a ha ↦ elemAbelChar_nondeg ha) (elemAbelChar m) hP
  exact ⟨hB, hPf, fun i j ↦ hQf j i⟩

/-- `(elemAbelIdempotent m)` forms a primitive idempotent basis of `(elemAbelAdj m)` with
distinguished index `0`. -/
theorem isPrimitiveIdempotentBasis_elemAbel (m : ℕ) :
    (isSymmAssociationScheme_elemAbelAdj m).1.IsPrimitiveIdempotentBasis
      (0 : Fin m → ZMod 2) (elemAbelIdempotent m) :=
  (elemAbel_primitive_and_eigen m).1

/-- Entrywise formula for the first eigenmatrix of $\mathcal{X}^{(m)}$:
$P^{(m)}_{x, y} = (-1)^{\langle x, y \rangle}$. -/
theorem firstEigenmatrix_elemAbel_apply (m : ℕ) (x y : Fin m → ZMod 2) :
    firstEigenmatrix (elemAbelAdj m) (elemAbelIdempotent m) x y = elemAbelChar m x y :=
  (elemAbel_primitive_and_eigen m).2.1 x y

/-- Entrywise formula for the second eigenmatrix of $\mathcal{X}^{(m)}$:
$Q^{(m)}_{x, y} = (-1)^{\langle x, y \rangle}$. -/
theorem secondEigenmatrix_elemAbel_apply (m : ℕ) (x y : Fin m → ZMod 2) :
    secondEigenmatrix (elemAbelAdj m) (elemAbelIdempotent m) x y = elemAbelChar m x y :=
  (elemAbel_primitive_and_eigen m).2.2 x y

/-- The elementary abelian $2$-group scheme $\mathcal{X}^{(m)}$ is formally self-dual under its
standard idempotent ordering: $P^{(m)} = Q^{(m)}$. -/
theorem isFormallySelfDual_elemAbel (m : ℕ) :
    (isPrimitiveIdempotentBasis_elemAbel m).IsFormallySelfDual := by
  rw [(isPrimitiveIdempotentBasis_elemAbel m).isFormallySelfDual_iff]
  ext x y
  rw [firstEigenmatrix_elemAbel_apply, secondEigenmatrix_elemAbel_apply]

/-- The elementary abelian $2$-group scheme $\mathcal{X}^{(m)}$ is numerically self-dual under its
standard idempotent ordering. -/
theorem isNumericallySelfDual_elemAbel (m : ℕ) :
    (isPrimitiveIdempotentBasis_elemAbel m).IsNumericallySelfDual :=
  (isFormallySelfDual_elemAbel m).isNumericallySelfDual

/-- Every Krein parameter of $\mathcal{X}^{(m)}$ satisfies $q_{x, y}^z = \delta_{x + y, z}$. -/
@[simp] theorem kreinParam_elemAbelIdempotent (m : ℕ) (x y z : Fin m → ZMod 2) :
    kreinParam (elemAbelIdempotent m) x y z = if x + y = z then (1 : ℂ) else 0 := by
  have h := (isNumericallySelfDual_elemAbel m z x y).symm
  rw [h, intersectionNumber_elemAbelAdj]
  split_ifs <;> simp

/-- Hadamard product of primitive idempotents of $\mathcal{X}^{(m)}$:
$E_x^{(m)} \odot E_y^{(m)} = |G^{(m)}|^{-1} E_{x + y}^{(m)}$. -/
@[simp] theorem elemAbelIdempotent_hadamard (m : ℕ) (x y : Fin m → ZMod 2) :
    elemAbelIdempotent m x ⊙ elemAbelIdempotent m y =
      ((2 ^ m : ℂ)⁻¹) • elemAbelIdempotent m (x + y) := by
  classical
  rw [(isPrimitiveIdempotentBasis_elemAbel m).hadamard_eq_smul_sum_kreinParam x y,
    card_fin_zmod_two, Finset.sum_eq_single (x + y)]
  · simp
  · intro z _ hne
    simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end ElemAbelScheme

section ElemAbelKronecker

/-- Single-bit associate matrix $A_x^{(1)} \in \mathrm{Mat}_{\mathbb{Z}_2}(\mathbb{C})$ for
$x \in \mathbb{Z}_2$. -/
def elemAbelAdjOne (x : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun u v ↦ if u + x = v then 1 else 0

/-- Definitional unfolding of `AssociationScheme.elemAbelAdjOne`. -/
lemma elemAbelAdjOne_def (x : ZMod 2) :
    elemAbelAdjOne x = Matrix.of fun u v ↦ if u + x = v then 1 else 0 := rfl

@[simp, grind =] lemma elemAbelAdjOne_apply (x u v : ZMod 2) :
    elemAbelAdjOne x u v = if u + x = v then 1 else 0 := rfl

/-- Explicit $2 \times 2$ form $A_0^{(1)} = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$. -/
@[simp] theorem elemAbelAdjOne_zero :
    elemAbelAdjOne 0 = Matrix.of fun u v : ZMod 2 ↦ if u = v then 1 else 0 := by
  ext u v; simp

/-- Explicit $2 \times 2$ form $A_1^{(1)} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
@[simp] theorem elemAbelAdjOne_one :
    elemAbelAdjOne 1 = Matrix.of fun u v : ZMod 2 ↦ if u = v then 0 else 1 := by
  ext u v
  rw [elemAbelAdjOne_apply, Matrix.of_apply]
  have hiff : ∀ a b : ZMod 2, a + 1 = b ↔ a ≠ b := by decide
  by_cases h : u = v
  · rw [ite_eq_right (mt (hiff u v).mp (not_not.mpr h)), ite_eq_left h]
  · rw [ite_eq_left ((hiff u v).mpr h), ite_eq_right h]

/-- Single-bit primitive idempotent $E_x^{(1)} \in \mathrm{Mat}_{\mathbb{Z}_2}(\mathbb{C})$
for $x \in \mathbb{Z}_2$. -/
noncomputable def elemAbelIdempotentOne (x : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  ((2 : ℂ)⁻¹) • Matrix.of fun u v ↦ (-1 : ℂ) ^ (x * (u + v)).val

/-- Definitional unfolding of `AssociationScheme.elemAbelIdempotentOne`. -/
lemma elemAbelIdempotentOne_def (x : ZMod 2) :
    elemAbelIdempotentOne x =
      ((2 : ℂ)⁻¹) • Matrix.of fun u v ↦ (-1 : ℂ) ^ (x * (u + v)).val := rfl

@[simp, grind =] lemma elemAbelIdempotentOne_apply (x u v : ZMod 2) :
    elemAbelIdempotentOne x u v = ((2 : ℂ)⁻¹) * (-1 : ℂ) ^ (x * (u + v)).val := rfl

/-- Explicit $2 \times 2$ form
$E_0^{(1)} = \frac{1}{2} \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$. -/
@[simp] theorem elemAbelIdempotentOne_zero :
    elemAbelIdempotentOne 0 = ((2 : ℂ)⁻¹) • Matrix.of fun _ _ : ZMod 2 ↦ (1 : ℂ) := by
  ext u v; simp

/-- Explicit $2 \times 2$ form
$E_1^{(1)} = \frac{1}{2} \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$. -/
@[simp] theorem elemAbelIdempotentOne_one :
    elemAbelIdempotentOne 1 =
      ((2 : ℂ)⁻¹) • Matrix.of fun u v : ZMod 2 ↦ if u = v then (1 : ℂ) else -1 := by
  ext u v
  simp only [elemAbelIdempotentOne_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rcases zmod_two_cases u with rfl | rfl <;> rcases zmod_two_cases v with rfl | rfl
  · rw [add_zero, mul_zero, show (0 : ZMod 2).val = 0 from rfl, pow_zero, ite_eq_left rfl]
  · rw [zero_add, mul_one, show (1 : ZMod 2).val = 1 from rfl, pow_one, ite_eq_right (by decide)]
  · rw [add_zero, mul_one, show (1 : ZMod 2).val = 1 from rfl, pow_one, ite_eq_right (by decide)]
  · rw [show (1 : ZMod 2) * (1 + 1) = 0 from rfl, show (0 : ZMod 2).val = 0 from rfl, pow_zero,
      ite_eq_left rfl]

/-- Single-bit eigenmatrix $P^{(1)} = Q^{(1)} \in \mathrm{Mat}_{\mathbb{Z}_2}(\mathbb{C})$ with
entries $(P^{(1)})_{x, y} = (-1)^{xy}$. -/
def elemAbelEigenOne : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun x y ↦ (-1 : ℂ) ^ (x * y).val

/-- Definitional unfolding of `AssociationScheme.elemAbelEigenOne`. -/
lemma elemAbelEigenOne_def :
    elemAbelEigenOne = Matrix.of fun x y : ZMod 2 ↦ (-1 : ℂ) ^ (x * y).val := rfl

/-- Entrywise formula for $P^{(1)} = Q^{(1)}$: $(P^{(1)})_{x, y} = (-1)^{x y}$. -/
@[simp, grind =] lemma elemAbelEigenOne_apply (x y : ZMod 2) :
    elemAbelEigenOne x y = (-1 : ℂ) ^ (x * y).val := rfl

/-- Identification of $A^{(1)}$ under the unique-coordinate equivalence
`(Fin 1 → ZMod 2) ≃ ZMod 2`. -/
theorem elemAbelAdj_one_reindex (x : Fin 1 → ZMod 2) :
    (elemAbelAdj 1 x).reindex (Equiv.funUnique (Fin 1) (ZMod 2))
        (Equiv.funUnique (Fin 1) (ZMod 2)) =
      elemAbelAdjOne (x 0) := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, elemAbelAdj_apply, elemAbelAdjOne_apply]
  have hiff : (Equiv.funUnique (Fin 1) (ZMod 2)).symm u + x =
      (Equiv.funUnique (Fin 1) (ZMod 2)).symm v ↔ u + x 0 = v := by
    constructor
    · intro h; simpa using congr_fun h 0
    · intro h; ext i; fin_cases i; simpa using h
  by_cases h : (Equiv.funUnique (Fin 1) (ZMod 2)).symm u + x =
      (Equiv.funUnique (Fin 1) (ZMod 2)).symm v
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Identification of $E^{(1)}$ under `(Fin 1 → ZMod 2) ≃ ZMod 2`. -/
theorem elemAbelIdempotent_one_reindex (x : Fin 1 → ZMod 2) :
    (elemAbelIdempotent 1 x).reindex (Equiv.funUnique (Fin 1) (ZMod 2))
        (Equiv.funUnique (Fin 1) (ZMod 2)) =
      elemAbelIdempotentOne (x 0) := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, elemAbelIdempotent_apply,
    elemAbelIdempotentOne_apply, elemAbelChar_def, elemAbelBilin_apply, Fin.sum_univ_one]
  have hu0 : (Equiv.funUnique (Fin 1) (ZMod 2)).symm u 0 = u := rfl
  have hv0 : (Equiv.funUnique (Fin 1) (ZMod 2)).symm v 0 = v := rfl
  rw [Pi.add_apply, hu0, hv0, pow_one]

/-- Identification of $P^{(1)}$ under `(Fin 1 → ZMod 2) ≃ ZMod 2`, verifying
$P_{x, y}^{(1)} = (-1)^{x y}$. -/
theorem firstEigenmatrix_elemAbel_one_reindex :
    (firstEigenmatrix (elemAbelAdj 1) (elemAbelIdempotent 1)).reindex
        (Equiv.funUnique (Fin 1) (ZMod 2)) (Equiv.funUnique (Fin 1) (ZMod 2)) =
      elemAbelEigenOne := by
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, firstEigenmatrix_elemAbel_apply,
    elemAbelChar_def, elemAbelBilin_apply, Fin.sum_univ_one, Equiv.funUnique_symm_apply]
  rfl

/-- Identification of $Q^{(1)}$ under `(Fin 1 → ZMod 2) ≃ ZMod 2`, verifying
$Q_{x, y}^{(1)} = (-1)^{x y}$. -/
theorem secondEigenmatrix_elemAbel_one_reindex :
    (secondEigenmatrix (elemAbelAdj 1) (elemAbelIdempotent 1)).reindex
        (Equiv.funUnique (Fin 1) (ZMod 2)) (Equiv.funUnique (Fin 1) (ZMod 2)) =
      elemAbelEigenOne := by
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, secondEigenmatrix_elemAbel_apply,
    elemAbelChar_def, elemAbelBilin_apply, Fin.sum_univ_one, Equiv.funUnique_symm_apply]
  rfl

/-- Componentwise $m$-fold Kronecker product expansion of $A_x^{(m)}$:
$(A_x^{(m)})_{u, v} = \prod_{i=1}^m (A_{x_i}^{(1)})_{u_i, v_i}$. -/
theorem elemAbelAdj_apply_eq_prod (m : ℕ) (x u v : Fin m → ZMod 2) :
    elemAbelAdj m x u v = ∏ i : Fin m, elemAbelAdjOne (x i) (u i) (v i) := by
  classical
  simp only [elemAbelAdj_apply, elemAbelAdjOne_apply, Fintype.prod_ite_zero]
  have hiff : u + x = v ↔ ∀ i : Fin m, u i + x i = v i := ⟨fun h i ↦ congr_fun h i, funext⟩
  by_cases h : u + x = v
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- Recursive Kronecker product identity $A_x^{(m+1)} \cong A_{x_0}^{(1)} \otimes A_{x'}^{(m)}$. -/
theorem elemAbelAdj_succ_reindex (m : ℕ) (x : Fin (m + 1) → ZMod 2) :
    (elemAbelAdj (m + 1) x).reindex (Fin.consEquiv (fun _ ↦ ZMod 2)).symm
        (Fin.consEquiv (fun _ ↦ ZMod 2)).symm =
      elemAbelAdjOne (x 0) ⊗ₖ elemAbelAdj m (Fin.tail x) := by
  ext ⟨u₀, u'⟩ ⟨v₀, v'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    Equiv.symm_symm_apply, Fin.consEquiv_apply, elemAbelAdj_apply, elemAbelAdjOne_apply]
  have hiff : Fin.cons u₀ u' + x = Fin.cons v₀ v' ↔
      u₀ + x 0 = v₀ ∧ u' + Fin.tail x = v' := by
    constructor
    · intro h
      refine ⟨by simpa using congr_fun h 0, ?_⟩
      ext i
      simpa [Fin.tail] using congr_fun h i.succ
    · rintro ⟨h0, ht⟩
      ext i
      cases i using Fin.cases with
      | zero => simpa using h0
      | succ j => simpa [Fin.tail] using congr_fun ht j
  by_cases h : Fin.cons u₀ u' + x = Fin.cons v₀ v'
  · obtain ⟨h0, ht⟩ := hiff.mp h
    rw [ite_eq_left h, ite_eq_left h0, ite_eq_left ht, one_mul]
  · rw [ite_eq_right h]
    by_cases h0 : u₀ + x 0 = v₀
    · have ht : ¬ (u' + Fin.tail x = v') := fun ht' ↦ h (hiff.mpr ⟨h0, ht'⟩)
      rw [ite_eq_left h0, ite_eq_right ht, mul_zero]
    · rw [ite_eq_right h0, zero_mul]

/-- Componentwise $m$-fold Kronecker product expansion of $E_x^{(m)}$:
$(E_x^{(m)})_{u, v} = \prod_{i=1}^m (E_{x_i}^{(1)})_{u_i, v_i}$. -/
theorem elemAbelIdempotent_apply_eq_prod (m : ℕ) (x u v : Fin m → ZMod 2) :
    elemAbelIdempotent m x u v = ∏ i : Fin m, elemAbelIdempotentOne (x i) (u i) (v i) := by
  rw [elemAbelIdempotent_apply, elemAbelChar_prod]
  simp only [elemAbelIdempotentOne_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_fin, inv_pow, Pi.add_apply]

/-- Recursive Kronecker product identity
$E_x^{(m+1)} \cong E_{x_0}^{(1)} \otimes E_{x'}^{(m)}$. -/
theorem elemAbelIdempotent_succ_reindex (m : ℕ) (x : Fin (m + 1) → ZMod 2) :
    (elemAbelIdempotent (m + 1) x).reindex (Fin.consEquiv (fun _ ↦ ZMod 2)).symm
        (Fin.consEquiv (fun _ ↦ ZMod 2)).symm =
      elemAbelIdempotentOne (x 0) ⊗ₖ elemAbelIdempotent m (Fin.tail x) := by
  ext ⟨u₀, u'⟩ ⟨v₀, v'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    Equiv.symm_symm_apply, Fin.consEquiv_apply, elemAbelIdempotent_apply_eq_prod,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

/-- $m$-fold Kronecker power identity for the first eigenmatrix:
$P^{(m)} = (P^{(1)})^{\otimes m}$. -/
theorem firstEigenmatrix_elemAbel_eq_kroneckerPower (m : ℕ) :
    firstEigenmatrix (elemAbelAdj m) (elemAbelIdempotent m) =
      elemAbelEigenOne.kroneckerPower (Fin m) := by
  ext x y
  simp only [firstEigenmatrix_elemAbel_apply, elemAbelChar_prod, Matrix.kroneckerPower_apply,
    elemAbelEigenOne_apply]

/-- $m$-fold Kronecker power identity for the second eigenmatrix:
$Q^{(m)} = (Q^{(1)})^{\otimes m}$. -/
theorem secondEigenmatrix_elemAbel_eq_kroneckerPower (m : ℕ) :
    secondEigenmatrix (elemAbelAdj m) (elemAbelIdempotent m) =
      elemAbelEigenOne.kroneckerPower (Fin m) := by
  ext x y
  simp only [secondEigenmatrix_elemAbel_apply, elemAbelChar_prod, Matrix.kroneckerPower_apply,
    elemAbelEigenOne_apply]

/-- Recursive Kronecker factorization of $(P^{(1)})^{\otimes (m+1)}$. -/
theorem kroneckerPower_elemAbelEigenOne_succ (m : ℕ) :
    (elemAbelEigenOne.kroneckerPower (Fin (m + 1))).reindex
        (Fin.consEquiv (fun _ ↦ ZMod 2)).symm (Fin.consEquiv (fun _ ↦ ZMod 2)).symm =
      elemAbelEigenOne ⊗ₖ elemAbelEigenOne.kroneckerPower (Fin m) := by
  ext ⟨x₀, x'⟩ ⟨y₀, y'⟩
  simp [Matrix.kroneckerPower_apply, Fin.prod_univ_succ]

end ElemAbelKronecker

section SelfDualityCharacterization

/-- Over $\mathbb{Z}_2$, a map $\sigma : G^{(m)} \to G^{(m)}$ is $\mathbb{Z}_2$-linear if and
only if it is additive ($\sigma(x + y) = \sigma(x) + \sigma(y)$ for all $x, y \in G^{(m)}$). -/
theorem isLinearMap_zmod_two_iff_add {m : ℕ}
    {σ : (Fin m → ZMod 2) → (Fin m → ZMod 2)} :
    IsLinearMap (ZMod 2) σ ↔ ∀ x y, σ (x + y) = σ x + σ y := by
  refine ⟨fun hlin x y ↦ hlin.map_add x y, fun hadd ↦ ⟨hadd, fun c x ↦ ?_⟩⟩
  have hσ0 : σ 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    have hsub := congr_arg (· - σ 0) h
    simpa [sub_self] using hsub.symm
  rcases zmod_two_cases c with rfl | rfl
  · rw [zero_smul, zero_smul, hσ0]
  · rw [one_smul, one_smul]

/-- Any additive (hence $\mathbb{Z}_2$-linear) map on $G^{(m)}$ fixes `0`. -/
lemma map_zero_of_isLinearMap_zmod_two {m : ℕ}
    {σ : (Fin m → ZMod 2) → (Fin m → ZMod 2)} (hlin : IsLinearMap (ZMod 2) σ) :
    σ 0 = 0 :=
  hlin.map_zero

/-- Characterization of numerically self-dual reindexings of $\mathcal{X}^{(m)}$: a bijection
$\sigma$ fixes $0$ and makes $\mathcal{X}^{(m)}$ numerically self-dual with respect to
$(E^{(m)}_{\sigma(x)})_{x \in G}$ if and only if $\sigma$ is $\mathbb{Z}_2$-linear. -/
theorem isNumericallySelfDual_elemAbel_reindex_iff (m : ℕ)
    (σ : Equiv.Perm (Fin m → ZMod 2)) :
    (∃ hσ₀ : σ 0 = 0,
      ((isPrimitiveIdempotentBasis_elemAbel m).reindex σ hσ₀).IsNumericallySelfDual) ↔
      IsLinearMap (ZMod 2) σ := by
  rw [isLinearMap_zmod_two_iff_add]
  constructor
  · rintro ⟨hσ₀, hnsd⟩ x y
    rw [IsAssociationScheme.IsPrimitiveIdempotentBasis.isNumericallySelfDual_reindex_iff
      (isPrimitiveIdempotentBasis_elemAbel m) σ hσ₀] at hnsd
    have h := hnsd (x + y) x y
    simp only [intersectionNumber_elemAbelAdj, ↓reduceIte, Nat.cast_one,
      kreinParam_elemAbelIdempotent] at h
    by_cases heq : σ x + σ y = σ (x + y)
    · exact heq.symm
    · simp only [heq, ↓reduceIte] at h
      exact absurd h one_ne_zero
  · intro hadd
    have hσ₀ : σ 0 = 0 := (isLinearMap_zmod_two_iff_add.mpr hadd).map_zero
    refine ⟨hσ₀, ?_⟩
    rw [IsAssociationScheme.IsPrimitiveIdempotentBasis.isNumericallySelfDual_reindex_iff
      (isPrimitiveIdempotentBasis_elemAbel m) σ hσ₀]
    intro z x y
    simp only [intersectionNumber_elemAbelAdj, kreinParam_elemAbelIdempotent, ← hadd x y,
      σ.injective.eq_iff]
    split_ifs <;> simp

/-- Every map $\sigma : G^{(m)} \to G^{(m)}$ self-adjoint with respect to $\langle \cdot, \cdot
\rangle$ ($\langle \sigma(x), y \rangle = \langle x, \sigma(y) \rangle$) is
$\mathbb{Z}_2$-linear. -/
theorem isLinearMap_of_elemAbelBilin_adj {m : ℕ}
    {σ : (Fin m → ZMod 2) → (Fin m → ZMod 2)}
    (hadj : ∀ x y, elemAbelBilin m (σ x) y = elemAbelBilin m x (σ y)) :
    IsLinearMap (ZMod 2) σ := by
  rw [isLinearMap_zmod_two_iff_add]
  intro x y
  have hformula : ∀ u : Fin m → ZMod 2,
      σ u = ∑ i : Fin m,
        elemAbelBilin m u (σ (Pi.single i (1 : ZMod 2))) • Pi.single i (1 : ZMod 2) := by
    intro u
    calc σ u
        = ∑ i : Fin m, elemAbelBilin m (σ u) (Pi.single i (1 : ZMod 2)) •
            Pi.single i (1 : ZMod 2) := eq_sum_elemAbelBilin_smul_single (σ u)
      _ = ∑ i : Fin m, elemAbelBilin m u (σ (Pi.single i (1 : ZMod 2))) •
            Pi.single i (1 : ZMod 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hadj]
  rw [hformula (x + y), hformula x, hformula y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [elemAbelBilin_add_left, add_smul]

/-- Standard-basis matrix representation of a $\mathbb{Z}_2$-linear map $\sigma$ on $G^{(m)}$:
$S_{i, j} = \langle e_i, \sigma(e_j) \rangle = \langle \sigma(e_j), e_i \rangle$. -/
theorem toMatrix'_elemAbel_apply {m : ℕ}
    (σ : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (i j : Fin m) :
    LinearMap.toMatrix' σ i j = elemAbelBilin m (Pi.single i (1 : ZMod 2)) (σ (Pi.single j 1)) ∧
    LinearMap.toMatrix' σ i j = elemAbelBilin m (σ (Pi.single j 1)) (Pi.single i (1 : ZMod 2)) := by
  rw [LinearMap.toMatrix'_apply, elemAbelBilin_single_left, elemAbelBilin_single_right]
  exact ⟨rfl, rfl⟩

/-- A map $\sigma : G^{(m)} \to G^{(m)}$ satisfies $\langle \sigma(x), y \rangle =
\langle x, \sigma(y) \rangle$ for all $x, y$ if and only if $\sigma$ is $\mathbb{Z}_2$-linear and
its matrix representation with respect to the standard basis $\{e_i\}_{i=1}^m$ is symmetric. -/
theorem elemAbelBilin_adj_iff_exists_isLinearMap_isSymm {m : ℕ}
    {σ : (Fin m → ZMod 2) → (Fin m → ZMod 2)} :
    (∀ x y, elemAbelBilin m (σ x) y = elemAbelBilin m x (σ y)) ↔
      ∃ hlin : IsLinearMap (ZMod 2) σ, (LinearMap.toMatrix' (hlin.mk' σ)).IsSymm := by
  constructor
  · intro hadj
    have hlin : IsLinearMap (ZMod 2) σ := isLinearMap_of_elemAbelBilin_adj hadj
    refine ⟨hlin, Matrix.ext fun i j ↦ ?_⟩
    simp only [Matrix.transpose_apply, LinearMap.toMatrix'_apply, IsLinearMap.mk'_apply]
    calc σ (Pi.single i 1) j
        = elemAbelBilin m (σ (Pi.single i 1)) (Pi.single j 1) :=
          (elemAbelBilin_single_right m _ _).symm
      _ = elemAbelBilin m (Pi.single i 1) (σ (Pi.single j 1)) := hadj _ _
      _ = σ (Pi.single j 1) i := elemAbelBilin_single_left m _ _
  · rintro ⟨hlin, hsym⟩ x y
    let σl : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := hlin.mk' σ
    have hS : ∀ i j : Fin m, elemAbelBilin m (σ (Pi.single j 1)) (Pi.single i 1) =
        elemAbelBilin m (σ (Pi.single i 1)) (Pi.single j 1) := fun i j ↦ by
      have hij := congr_fun (congr_fun hsym j) i
      rw [Matrix.transpose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply,
        IsLinearMap.mk'_apply, IsLinearMap.mk'_apply] at hij
      rw [elemAbelBilin_single_right, elemAbelBilin_single_right]
      exact hij
    have hx : x = ∑ j : Fin m, elemAbelBilin m x (Pi.single j 1) • Pi.single j 1 :=
      eq_sum_elemAbelBilin_smul_single x
    have hy : y = ∑ i : Fin m, elemAbelBilin m y (Pi.single i 1) • Pi.single i 1 :=
      eq_sum_elemAbelBilin_smul_single y
    have hσx : σ x = ∑ j : Fin m, elemAbelBilin m x (Pi.single j 1) • σ (Pi.single j 1) := by
      calc σ x = σl x := rfl
        _ = σl (∑ j : Fin m, elemAbelBilin m x (Pi.single j 1) • Pi.single j 1) :=
            congr_arg σl hx
        _ = ∑ j : Fin m, σl (elemAbelBilin m x (Pi.single j 1) • Pi.single j 1) :=
            map_sum σl _ Finset.univ
        _ = ∑ j : Fin m, elemAbelBilin m x (Pi.single j 1) • σ (Pi.single j 1) :=
            Finset.sum_congr rfl fun j _ ↦ σl.map_smul _ _
    have hσy : σ y = ∑ i : Fin m, elemAbelBilin m y (Pi.single i 1) • σ (Pi.single i 1) := by
      calc σ y = σl y := rfl
        _ = σl (∑ i : Fin m, elemAbelBilin m y (Pi.single i 1) • Pi.single i 1) :=
            congr_arg σl hy
        _ = ∑ i : Fin m, σl (elemAbelBilin m y (Pi.single i 1) • Pi.single i 1) :=
            map_sum σl _ Finset.univ
        _ = ∑ i : Fin m, elemAbelBilin m y (Pi.single i 1) • σ (Pi.single i 1) :=
            Finset.sum_congr rfl fun i _ ↦ σl.map_smul _ _
    have hbilin_sum_r : ∀ (t : Finset (Fin m)) (u : Fin m → ZMod 2)
        (g : Fin m → Fin m → ZMod 2),
        elemAbelBilin m u (∑ i ∈ t, g i) = ∑ i ∈ t, elemAbelBilin m u (g i) := by
      intro t u g
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih =>
        rw [Finset.sum_insert hi, elemAbelBilin_add_right, ih, Finset.sum_insert hi]
    have hbilin_sum_l : ∀ (s : Finset (Fin m)) (f g : Fin m → Fin m → ZMod 2)
        (a : Fin m → ZMod 2),
        elemAbelBilin m (∑ j ∈ s, a j • f j) (∑ i : Fin m, g i) =
          ∑ j ∈ s, ∑ i : Fin m, a j * elemAbelBilin m (f j) (g i) := by
      intro s f g a
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, elemAbelBilin_add_left, ih, Finset.sum_insert hj,
          elemAbelBilin_smul_left, hbilin_sum_r, Finset.mul_sum]
    have hlhs : elemAbelBilin m (σ x) y =
        ∑ j : Fin m, ∑ i : Fin m,
          elemAbelBilin m x (Pi.single j 1) *
            (elemAbelBilin m y (Pi.single i 1) *
              elemAbelBilin m (σ (Pi.single j 1)) (Pi.single i 1)) := by
      conv_lhs => rw [hσx, hy]
      rw [hbilin_sum_l]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [elemAbelBilin_smul_right, mul_left_comm]
    have hrhs : elemAbelBilin m x (σ y) =
        ∑ i : Fin m, ∑ j : Fin m,
          elemAbelBilin m y (Pi.single i 1) *
            (elemAbelBilin m x (Pi.single j 1) *
              elemAbelBilin m (Pi.single j 1) (σ (Pi.single i 1))) := by
      conv_lhs => rw [elemAbelBilin_symm, hσy, hx]
      rw [hbilin_sum_l]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [elemAbelBilin_smul_right, elemAbelBilin_symm m (σ (Pi.single i 1)), mul_left_comm]
    rw [hlhs, hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [elemAbelBilin_symm m (Pi.single j 1), ← hS i j]
    ring

/-- Characterization of formally self-dual reindexings of $\mathcal{X}^{(m)}$: a bijection
$\sigma$ fixes $0$ and makes $\mathcal{X}^{(m)}$ formally self-dual with respect to
$(E^{(m)}_{\sigma(x)})_{x \in G}$ if and only if
$\langle \sigma(x), y \rangle = \langle x, \sigma(y) \rangle$ for all $x, y \in G^{(m)}$. -/
theorem isFormallySelfDual_elemAbel_reindex_iff (m : ℕ)
    (σ : Equiv.Perm (Fin m → ZMod 2)) :
    (∃ hσ₀ : σ 0 = 0,
      ((isPrimitiveIdempotentBasis_elemAbel m).reindex σ hσ₀).IsFormallySelfDual) ↔
      ∀ x y, elemAbelBilin m (σ x) y = elemAbelBilin m x (σ y) := by
  constructor
  · rintro ⟨hσ₀, hfsd⟩ x y
    rw [IsAssociationScheme.IsPrimitiveIdempotentBasis.isFormallySelfDual_reindex_iff
      (isPrimitiveIdempotentBasis_elemAbel m) σ hσ₀] at hfsd
    have h := hfsd x y
    simp only [firstEigenmatrix_elemAbel_apply, secondEigenmatrix_elemAbel_apply,
      elemAbelChar_def] at h
    exact zmod_two_eq_of_neg_one_pow_eq h
  · intro hadj
    have hσ₀ : σ 0 = 0 := (isLinearMap_of_elemAbelBilin_adj hadj).map_zero
    refine ⟨hσ₀, ?_⟩
    rw [IsAssociationScheme.IsPrimitiveIdempotentBasis.isFormallySelfDual_reindex_iff
      (isPrimitiveIdempotentBasis_elemAbel m) σ hσ₀]
    intro x y
    simp only [firstEigenmatrix_elemAbel_apply, secondEigenmatrix_elemAbel_apply,
      elemAbelChar_def, hadj x y]

/-- Corollary (`cor:main`): any $\mathbb{Z}_2$-linear bijection $\sigma : G^{(m)} \to G^{(m)}$
yields a numerically self-dual ordering $(E^{(m)}_{\sigma(x)})_{x \in G^{(m)}}$, which is formally
self-dual if and only if the standard-basis matrix representing $\sigma$ is symmetric. -/
theorem elemAbel_reindex_selfDuality_of_linear (m : ℕ) (σ : Equiv.Perm (Fin m → ZMod 2))
    (hlin : IsLinearMap (ZMod 2) σ) :
    let σl : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := hlin.mk' σ
    let S := LinearMap.toMatrix' σl
    ∃ hσ₀ : σ 0 = 0,
      ((isPrimitiveIdempotentBasis_elemAbel m).reindex σ hσ₀).IsNumericallySelfDual ∧
      (((isPrimitiveIdempotentBasis_elemAbel m).reindex σ hσ₀).IsFormallySelfDual ↔ S.IsSymm) := by
  intro σl S
  have hσ₀ : σ 0 = 0 := hlin.map_zero
  refine ⟨hσ₀, ?_, ?_⟩
  · exact ((isNumericallySelfDual_elemAbel_reindex_iff m σ).mpr hlin).choose_spec
  · constructor
    · intro hfsd
      have hadj := (isFormallySelfDual_elemAbel_reindex_iff m σ).mp ⟨hσ₀, hfsd⟩
      obtain ⟨_, hsym'⟩ := elemAbelBilin_adj_iff_exists_isLinearMap_isSymm.mp hadj
      exact hsym'
    · intro hsym
      have hadj : ∀ x y, elemAbelBilin m (σ x) y = elemAbelBilin m x (σ y) :=
        elemAbelBilin_adj_iff_exists_isLinearMap_isSymm.mpr ⟨hlin, hsym⟩
      exact ((isFormallySelfDual_elemAbel_reindex_iff m σ).mpr hadj).choose_spec

end SelfDualityCharacterization

section IntendedDomainWitnesses

/-- Concrete positive witness ($m = 2$, $\sigma$ = coordinate swap): a non-identity
$\mathbb{Z}_2$-linear permutation with symmetric matrix gives a distinct formally and numerically
self-dual idempotent ordering of $\mathcal{X}^{(2)}$. -/
theorem elemAbel_fin_two_coordSwap_selfDual :
    let σ : Equiv.Perm (Fin 2 → ZMod 2) :=
      Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (ZMod 2))
    σ ≠ 1 ∧ ∃ hσ₀ : σ 0 = 0,
      ((isPrimitiveIdempotentBasis_elemAbel 2).reindex σ hσ₀).IsFormallySelfDual ∧
      ((isPrimitiveIdempotentBasis_elemAbel 2).reindex σ hσ₀).IsNumericallySelfDual := by
  intro σ
  have hne : σ ≠ 1 := by
    intro heq
    have h0 := congr_fun (DFunLike.congr_fun heq (Pi.single 0 (1 : ZMod 2))) 1
    simp [σ, Equiv.arrowCongr_apply] at h0
  have hσ : ∀ u : Fin 2 → ZMod 2, σ u 0 = u 1 ∧ σ u 1 = u 0 := fun u ↦ by
    refine ⟨?_, ?_⟩
    · simp [σ, Equiv.arrowCongr_apply]
    · simp [σ, Equiv.arrowCongr_apply]
  have hadj : ∀ x y : Fin 2 → ZMod 2,
      elemAbelBilin 2 (σ x) y = elemAbelBilin 2 x (σ y) := fun x y ↦ by
    simp only [elemAbelBilin_apply, Fin.sum_univ_two, (hσ x).1, (hσ x).2,
      (hσ y).1, (hσ y).2]
    ring
  obtain ⟨hσ₀, h⟩ := (isFormallySelfDual_elemAbel_reindex_iff 2 σ).mpr hadj
  exact ⟨hne, hσ₀, h, h.isNumericallySelfDual⟩

/-- Concrete sharpness witness ($m = 3$, swapping `e₁` and `e₂` while fixing all other elements of
$G^{(3)}$): a bijection fixing $0$ that is not $\mathbb{Z}_2$-linear breaks numerical self-duality
of $\mathcal{X}^{(3)}$. -/
theorem not_isNumericallySelfDual_elemAbel_three_swap :
    let e₁ : Fin 3 → ZMod 2 := Pi.single 1 1
    let e₂ : Fin 3 → ZMod 2 := Pi.single 2 1
    let σ : Equiv.Perm (Fin 3 → ZMod 2) := Equiv.swap e₁ e₂
    ∃ hσ₀ : σ 0 = 0,
      ¬ ((isPrimitiveIdempotentBasis_elemAbel 3).reindex σ hσ₀).IsNumericallySelfDual := by
  intro e₁ e₂ σ
  have h0_ne1 : (0 : Fin 3 → ZMod 2) ≠ e₁ := fun h ↦ by
    have hv := congr_fun h 1
    simp [e₁] at hv
  have h0_ne2 : (0 : Fin 3 → ZMod 2) ≠ e₂ := fun h ↦ by
    have hv := congr_fun h 2
    simp [e₂] at hv
  have hσ₀ : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h0_ne1 h0_ne2
  refine ⟨hσ₀, fun hnsd ↦ ?_⟩
  have hlin := (isNumericallySelfDual_elemAbel_reindex_iff 3 σ).mp ⟨hσ₀, hnsd⟩
  let e₀ : Fin 3 → ZMod 2 := Pi.single 0 1
  have hadd := (isLinearMap_zmod_two_iff_add.mp hlin) e₀ e₁
  have he₀1_ne1 : e₀ + e₁ ≠ e₁ := fun h ↦ by
    have hv := congr_fun h 0
    simp [e₀, e₁] at hv
  have he₀1_ne2 : e₀ + e₁ ≠ e₂ := fun h ↦ by
    have hv := congr_fun h 0
    simp [e₀, e₁, e₂] at hv
  have he₀_ne1 : e₀ ≠ e₁ := fun h ↦ by
    have hv := congr_fun h 0
    simp [e₀, e₁] at hv
  have he₀_ne2 : e₀ ≠ e₂ := fun h ↦ by
    have hv := congr_fun h 0
    simp [e₀, e₂] at hv
  have h0 : σ (e₀ + e₁) 1 = 1 := by
    rw [Equiv.swap_apply_of_ne_of_ne he₀1_ne1 he₀1_ne2]
    simp [e₀, e₁]
  have h1 : (σ e₀ + σ e₁) 1 = 0 := by
    rw [Pi.add_apply, Equiv.swap_apply_of_ne_of_ne he₀_ne1 he₀_ne2, Equiv.swap_apply_left]
    simp [e₀, e₂]
  exact one_ne_zero (h0.symm.trans ((congr_fun hadd 1).trans h1))

end IntendedDomainWitnesses

end AssociationScheme

end Papers.arxiv_2405_10491
