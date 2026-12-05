module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Kravchuk, "One more proof about the
   spectrum of Transposition graph", arXiv:2407.14948 (v1), https://arxiv.org/abs/2407.14948v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2407_14948.Preliminaries

import PaperLib.RepresentationTheory.Symmetric.GelfandTsetlin
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Jucys–Murphy Elements, Complex Gelfand–Tsetlin Eigenbases, and the Spectrum of $J_\Sigma^n$

This module formalizes Section 3 of Artem Kravchuk, *"One more proof about the spectrum of
Transposition graph"* (`arXiv:2407.14948v1`), under standard Lean axioms:

1. **Jucys–Murphy elements and regular-representation action**:
   - Action of `Equiv.Perm.jucysMurphy ℂ i` on the canonical permutation basis `permBasis n σ` of
     the complex group algebra $\mathbb{C}[\mathfrak{S}_n]$ as
     $\sum_{j < i} e_{(j, i)\sigma}$, together with vanishing at index `0` and entry-content
     vanishing `tableauEntryContent t i = 0` at `i.val = 0`.
2. **Complex Gelfand–Tsetlin eigenbases and sign-convention reconciliation**:
   - Canonical complex Gelfand–Tsetlin basis `spechtGelfandTsetlinBasisℂ lam` of
     `TauCeti.spechtModuleℂ lam` indexed by standard Young tableaux of shape $\lambda$, on which
     $J_i^n$ acts by scalar multiplication by standard cell content
     $\mathrm{cellContent}(t^{-1}(i)) = -c_\lambda^t(i)$.
   - Conjugate-Specht basis `conjugateSpechtBasisℂ lam` of
     `TauCeti.spechtModuleℂ lam.conjugate` indexed by standard Young tableaux of shape $\lambda$,
     on which $J_i^n$ acts literally by $+c_\lambda^t(i)$ (`tableauEntryContent t i`).
   - Sharp obstruction `not_exists_basis_spechtModuleℂ_tableauEntryContent_of_totalContent_ne_zero`
     and concrete counterexamples `not_exists_basis_spechtModuleℂ_indiscrete_tableauEntryContent`
     ($n \ge 2$) and `not_exists_basis_spechtModuleℂ_indiscrete_two_tableauEntryContent` ($n = 2$)
     showing that on the canonical trivial Specht module $S^{(n)}$ no basis satisfies
     $J_i^n(v_t) = c_{(n)}^t(i) v_t$ with ordinate-minus-abscissa sign.
3. **Sum operator $J_\Sigma^n = \sum_{i=2}^n J_i^n$ and Specht eigenvalues**:
   - Group-algebra element `jucysMurphySum n`, identification with $\sum_{i=1}^n J_i^n$ and with
     the central all-transpositions sum `Equiv.Perm.transpositionSum ℂ n`, regular-representation
     endomorphism `jucysMurphySumEnd n`, action formulas on `permBasis n σ`, and scalar action by
     $-s_\lambda$ on `spechtGelfandTsetlinBasisℂ lam` and by $+s_\lambda$ on
     `conjugateSpechtBasisℂ lam`.
4. **Partition eigenvalues $\eta_\lambda$, full eigenbasis of $\mathbb{C}[\mathfrak{S}_n]$, and
   exact multiplicity formulas**:
   - Partition eigenvalue `partitionEigenvalueEta lam` ($\eta_\lambda = s_{\lambda'} = -s_\lambda$),
     identification with `lam.totalContent`, closed row-length expressions
     $\eta_\lambda = \sum_{j=1}^k n_j(n_j - 2j + 1)/2$ over $\mathbb{Z}$, $\mathbb{Q}$, and
     $\mathbb{R}$, extremal interval bound $|\eta_\lambda| \le \binom{n}{2}$, and concrete values
     on partitions of $4$, $5$, and $6$.
   - Full $\mathbb{C}$-basis `regularJucysMurphyBasis n` of $\mathbb{C}[\mathfrak{S}_n]$
     diagonalizing `jucysMurphySumEnd n` with eigenvalues $\eta_\lambda$, characteristic polynomial
     $\prod_{\lambda \vdash n} (X - \eta_\lambda)^{f_\lambda^2}$, multiset of roots, equality of
     geometric and algebraic multiplicities, multiplicity formulas for both $s_\lambda$ and
     $\eta_\lambda$ (including conjugation invariance $\mathrm{mul}(s_\lambda) =
     \mathrm{mul}(s_{\lambda'})$ and eigenvalue coalescence at $n = 6$), and complete spectral
     characterization of `jucysMurphySumEnd n`.

## Main declarations

- `Papers.arxiv_2407_14948.leftRegular_jucysMurphy_apply_permBasis`,
  `Papers.arxiv_2407_14948.jucysMurphy_two_one_eq_and_ne_inclusive_sum`,
  `Papers.arxiv_2407_14948.leftRegular_jucysMurphy_two_one_ne_inclusive_sum`.
- `Papers.arxiv_2407_14948.spechtGelfandTsetlinBasisℂ`,
  `Papers.arxiv_2407_14948.asAlgebraHom_jucysMurphy_spechtGelfandTsetlinBasisℂ`,
  `Papers.arxiv_2407_14948.exists_basis_spechtModuleℂ_jucysMurphy`,
  `Papers.arxiv_2407_14948.conjugateSpechtBasisℂ`,
  `Papers.arxiv_2407_14948.asAlgebraHom_jucysMurphy_conjugateSpechtBasisℂ`,
  `Papers.arxiv_2407_14948.exists_basis_spechtModuleℂ_conjugate_tableauEntryContent`,
  `Papers.arxiv_2407_14948.not_exists_basis_spechtModuleℂ_indiscrete_tableauEntryContent`,
  `Papers.arxiv_2407_14948.not_exists_basis_spechtModuleℂ_indiscrete_two_tableauEntryContent`.
- `Papers.arxiv_2407_14948.jucysMurphySum`,
  `Papers.arxiv_2407_14948.jucysMurphySum_eq_sum_univ`,
  `Papers.arxiv_2407_14948.jucysMurphySum_eq_transpositionSum`,
  `Papers.arxiv_2407_14948.jucysMurphySumEnd`,
  `Papers.arxiv_2407_14948.asAlgebraHom_jucysMurphySum_spechtGelfandTsetlinBasisℂ`,
  `Papers.arxiv_2407_14948.asAlgebraHom_jucysMurphySum_conjugateSpechtBasisℂ`.
- `Papers.arxiv_2407_14948.partitionEigenvalueEta`,
  `Papers.arxiv_2407_14948.partitionEigenvalueEta_eq_totalContent`,
  `Papers.arxiv_2407_14948.partitionEigenvalueEta_eq_sum_fin_ediv`,
  `Papers.arxiv_2407_14948.cast_rat_partitionEigenvalueEta_eq_sum_getD`,
  `Papers.arxiv_2407_14948.cast_real_partitionEigenvalueEta_eq_sum_getD`,
  `Papers.arxiv_2407_14948.RegEigenIdx`,
  `Papers.arxiv_2407_14948.regularJucysMurphyBasis`,
  `Papers.arxiv_2407_14948.jucysMurphySumEnd_apply_regularJucysMurphyBasis`,
  `Papers.arxiv_2407_14948.charpoly_jucysMurphySumEnd`,
  `Papers.arxiv_2407_14948.roots_charpoly_jucysMurphySumEnd`,
  `Papers.arxiv_2407_14948.finrank_eigenspace_jucysMurphySumEnd`,
  `Papers.arxiv_2407_14948.rootMultiplicity_charpoly_jucysMurphySumEnd`,
  `Papers.arxiv_2407_14948.finrank_eigenspace_jucysMurphySumEnd_contentSumS`,
  `Papers.arxiv_2407_14948.finrank_eigenspace_jucysMurphySumEnd_contentSumS_conjugate`,
  `Papers.arxiv_2407_14948.hasEigenvalue_jucysMurphySumEnd_iff`,
  `Papers.arxiv_2407_14948.hasEigenvalue_jucysMurphySumEnd_eta`,
  `Papers.arxiv_2407_14948.finrank_eigenspace_jucysMurphySumEnd_eta`,
  `Papers.arxiv_2407_14948.rootMultiplicity_charpoly_jucysMurphySumEnd_eta`.

## Source correspondence

Source file: `main.tex`, Section 3 (`\label{sec3}`, lines 245–301):

- Lines 246–258 (Jucys–Murphy elements $J_i^n$ and action on $e_{\sigma_k}$):
  `Equiv.Perm.jucysMurphy`, `leftRegular_jucysMurphy_apply_single`,
  `leftRegular_jucysMurphy_apply_permBasis`, `leftRegular_jucysMurphy_zero_apply`,
  `jucysMurphy_two_one_eq_and_ne_inclusive_sum`,
  `leftRegular_jucysMurphy_two_one_ne_inclusive_sum`.
- Theorem 1 (`\label{J-M-th}`, lines 260–266):
  `spechtGelfandTsetlinBasisℂ`, `asAlgebraHom_jucysMurphy_spechtGelfandTsetlinBasisℂ_cellContent`,
  `asAlgebraHom_jucysMurphy_spechtGelfandTsetlinBasisℂ`, `exists_basis_spechtModuleℂ_jucysMurphy`,
  `conjugateSpechtBasisℂ`, `asAlgebraHom_jucysMurphy_conjugateSpechtBasisℂ`,
  `exists_basis_spechtModuleℂ_conjugate_tableauEntryContent`,
  `not_exists_basis_spechtModuleℂ_indiscrete_tableauEntryContent`,
  `not_exists_basis_spechtModuleℂ_indiscrete_two_tableauEntryContent`.
- Equations (6)–(7), lines 267–278 ($J_\Sigma^n = \sum_{i=2}^n J_i^n$ and $J_\Sigma^n(v_t) =
  s_\lambda v_t$):
  `jucysMurphySum`, `jucysMurphySum_def`, `jucysMurphySum_eq_sum_univ`,
  `jucysMurphySum_eq_transpositionSum`, `jucysMurphySumEnd`, `jucysMurphySumEnd_def`,
  `jucysMurphySumEnd_apply_permBasis_sum_filter`, `jucysMurphySumEnd_apply_permBasis`,
  `asAlgebraHom_jucysMurphySum_spechtGelfandTsetlinBasisℂ`,
  `asAlgebraHom_jucysMurphySum_conjugateSpechtBasisℂ`.
- Lemma 3, lines 281–286 ($\mathrm{mul}(s_\lambda) =
  \sum_{\alpha : s_\alpha = s_\lambda} f_\alpha^2$ and $\mathrm{mul}(s_\lambda) =
  \mathrm{mul}(s_{\lambda'})$):
  `finrank_eigenspace_jucysMurphySumEnd_contentSumS`,
  `rootMultiplicity_jucysMurphySumEnd_contentSumS`,
  `finrank_eigenspace_jucysMurphySumEnd_contentSumS_conjugate`,
  `multiplicity_coalescence_witness_six`.
- Theorem 2 (`\label{js-th}`, lines 292–301):
  `partitionEigenvalueEta`, `partitionEigenvalueEta_def`,
  `partitionEigenvalueEta_eq_neg_contentSumS`, `partitionEigenvalueEta_eq_totalContent`,
  `partitionEigenvalueEta_conjugate`, `partitionEigenvalueEta_eq_sum_fin_ediv`,
  `cast_rat_partitionEigenvalueEta_eq_sum_getD`, `cast_rat_partitionEigenvalueEta_eq_sum_fin`,
  `cast_real_partitionEigenvalueEta_eq_sum_getD`, `cast_real_partitionEigenvalueEta_eq_sum_fin`,
  `RegEigenIdx`, `regularJucysMurphyBasis`, `jucysMurphySumEnd_apply_regularJucysMurphyBasis`,
  `charpoly_jucysMurphySumEnd`, `roots_charpoly_jucysMurphySumEnd`,
  `finrank_eigenspace_jucysMurphySumEnd`, `rootMultiplicity_charpoly_jucysMurphySumEnd`,
  `hasEigenvalue_jucysMurphySumEnd_iff`, `hasEigenvalue_jucysMurphySumEnd_eta`,
  `finrank_eigenspace_jucysMurphySumEnd_eta`, `rootMultiplicity_charpoly_jucysMurphySumEnd_eta`.

## Formalization Notes

- In Section 3, lines 249 and 257 (and Section 4, line 326) of `arXiv:2407.14948v1`, the upper
  summation limit in $\sum_{j=1}^i (j, i)$ and $\sum_{j=1}^i e_{(j, i)\cdot \sigma_k}$ is written
  as $i$ (`j ≤ i`) rather than $i - 1$ (`j < i`), whereas the left-hand side of display `(4)`
  expands $J_i^n = (1, i) + (2, i) + \dots + (i - 1, i)$ and an inclusive $j = i$ term contributes
  the identity permutation $(i, i) = 1$ (`jucysMurphy_two_one_eq_and_ne_inclusive_sum`,
  `leftRegular_jucysMurphy_two_one_ne_inclusive_sum`). The strict bound `j < i` is formalized via
  `Equiv.Perm.jucysMurphy` and `leftRegular_jucysMurphy_apply_permBasis`.
- In Section 3, Theorem 1 (`\label{J-M-th}`, lines 260–266) of `arXiv:2407.14948v1`,
  $c_\lambda^t(i)$ was defined in Section 2 (line 196) as ordinate minus abscissa $y - x = r - c$,
  whereas Jucys's content formula on the canonical Specht module $V_\lambda = S^\lambda$ (in which
  $\lambda = (n)$ is the trivial representation, matching Sagan (2001) and Jucys (1974) and
  $\eta_{(n)} = +\binom{n}{2}$ in Theorem 2) has eigenvalue abscissa minus ordinate
  $x - y = -c_\lambda^t(i)$. On the canonical Specht module
  `TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)` for $n \ge 2$ (in particular $n = 2$), no
  basis satisfies $J_i^n(v_t) = c_{(n)}^t(i) v_t$
  (`not_exists_basis_spechtModuleℂ_indiscrete_two_tableauEntryContent`,
  `not_exists_basis_spechtModuleℂ_indiscrete_tableauEntryContent`); the repaired canonical
  statement has $-c_\lambda^t(i)$ (`asAlgebraHom_jucysMurphy_spechtGelfandTsetlinBasisℂ`), while
  the literal $+c_\lambda^t(i)$ equation holds on the conjugate Specht module $V_{\lambda'}$ via
  `sytConjugateEquiv` (`asAlgebraHom_jucysMurphy_conjugateSpechtBasisℂ`), leaving Lemma 3 and
  Theorem 2 valid because $\eta_\lambda = s_{\lambda'} = -s_\lambda$ and $f_{\lambda'} = f_\lambda$.
-/

public section

open scoped BigOperators Nat DirectSum TensorProduct Polynomial

namespace Papers.arxiv_2407_14948

/-! ### 1. Jucys–Murphy Elements and Action on the Regular Representation -/

/-- Action of the $i$-th Jucys–Murphy element $J_i^n = \sum_{j < i} (j, i)$ on a group-algebra
basis element `MonoidAlgebra.single σ 1` in the left-regular representation over any commutative
semiring `k`. -/
theorem leftRegular_jucysMurphy_apply_single {k : Type*} [CommSemiring k] {n : ℕ}
    (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    (Representation.leftRegular k (Equiv.Perm (Fin n))).asAlgebraHom
        (Equiv.Perm.jucysMurphy k i) (MonoidAlgebra.single σ 1) =
      ∑ j ∈ Finset.univ.filter (· < i), MonoidAlgebra.single (Equiv.swap j i * σ) 1 := by
  rw [Equiv.Perm.jucysMurphy_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Representation.asAlgebraHom_single_one, leftRegular_apply_single]

/-- **Regular-representation action of Jucys–Murphy elements**: for every $i \in \mathrm{Fin}\,n$
and $\sigma \in \mathfrak{S}_n$, the Jucys–Murphy element $J_i^n \in \mathbb{C}[\mathfrak{S}_n]$
acts on the permutation basis vector $e_\sigma$ by
$J_i^n(e_\sigma) = \sum_{j < i} e_{(j, i)\sigma}$. -/
theorem leftRegular_jucysMurphy_apply_permBasis {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).asAlgebraHom
        (Equiv.Perm.jucysMurphy ℂ i) (permBasis n σ) =
      ∑ j ∈ Finset.univ.filter (· < i), permBasis n (Equiv.swap j i * σ) := by
  rw [Equiv.Perm.jucysMurphy_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Representation.asAlgebraHom_single_one, leftRegular_apply_permBasis]

/-- At `i.val = 0` ($i = 1$ in $1$-indexed coordinates), $J_i^n$ acts as zero on the complex
left-regular representation. -/
theorem leftRegular_jucysMurphy_zero_apply {n : ℕ} {i : Fin n} (hi : i.val = 0)
    (x : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :
    (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).asAlgebraHom
        (Equiv.Perm.jucysMurphy ℂ i) x = 0 := by
  rw [Equiv.Perm.jucysMurphy_eq_zero_of_val_eq_zero ℂ hi, map_zero, LinearMap.zero_apply]

/-- **Strict vs. inclusive upper summation limit for Jucys–Murphy elements at $n = 2$**: at
$i = (1 : \mathrm{Fin}\,2)$ ($i = 2$ in $1$-indexed coordinates), $J_2^2$ equals the single
transposition $(0, 1)$ and is distinct from the inclusive sum $\sum_{j \le i} (j, i)$ because the
$j = i$ term contributes the identity permutation $(i, i) = 1$. -/
theorem jucysMurphy_two_one_eq_and_ne_inclusive_sum :
    Equiv.Perm.jucysMurphy ℂ (1 : Fin 2) =
      MonoidAlgebra.single (Equiv.swap (0 : Fin 2) 1) 1 ∧
    Equiv.Perm.jucysMurphy ℂ (1 : Fin 2) ≠
      ∑ j ∈ Finset.univ.filter (· ≤ (1 : Fin 2)),
        MonoidAlgebra.single (Equiv.swap j (1 : Fin 2)) (1 : ℂ) := by
  have hj : Equiv.Perm.jucysMurphy ℂ (1 : Fin 2) =
      MonoidAlgebra.single (Equiv.swap (0 : Fin 2) 1) 1 := by
    have hlt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
    rw [Equiv.Perm.jucysMurphy_def, hlt, Finset.sum_singleton]
  refine ⟨hj, fun heq ↦ ?_⟩
  have hle : Finset.univ.filter (· ≤ (1 : Fin 2)) = {0, 1} := by decide
  rw [hj, hle, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Equiv.swap_self] at heq
  have h0 : MonoidAlgebra.single (1 : Equiv.Perm (Fin 2)) (1 : ℂ) = 0 :=
    add_left_cancel (heq.symm.trans (add_zero _).symm)
  rw [← permBasis_apply] at h0
  exact (permBasis 2).ne_zero 1 h0

/-- **Strict vs. inclusive regular-representation action at $n = 2$**: on the identity basis vector
`permBasis 2 1` of $\mathbb{C}[\mathfrak{S}_2]$, $J_2^2$ maps $e_1$ to $e_{(0, 1)}$ and differs
from the inclusive sum $\sum_{j \le i} e_{(j, i) \cdot 1}$. -/
theorem leftRegular_jucysMurphy_two_one_ne_inclusive_sum :
    (Representation.leftRegular ℂ (Equiv.Perm (Fin 2))).asAlgebraHom
        (Equiv.Perm.jucysMurphy ℂ (1 : Fin 2)) (permBasis 2 1) =
      permBasis 2 (Equiv.swap 0 1) ∧
    (Representation.leftRegular ℂ (Equiv.Perm (Fin 2))).asAlgebraHom
        (Equiv.Perm.jucysMurphy ℂ (1 : Fin 2)) (permBasis 2 1) ≠
      ∑ j ∈ Finset.univ.filter (· ≤ (1 : Fin 2)),
        permBasis 2 (Equiv.swap j 1 * 1) := by
  have hj :
      (Representation.leftRegular ℂ (Equiv.Perm (Fin 2))).asAlgebraHom
          (Equiv.Perm.jucysMurphy ℂ (1 : Fin 2)) (permBasis 2 1) =
        permBasis 2 (Equiv.swap 0 1) := by
    have hlt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
    rw [leftRegular_jucysMurphy_apply_permBasis, hlt, Finset.sum_singleton, mul_one]
  refine ⟨hj, fun heq ↦ ?_⟩
  have hle : Finset.univ.filter (· ≤ (1 : Fin 2)) = {0, 1} := by decide
  rw [hj, hle, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_one,
    Equiv.swap_self] at heq
  exact (permBasis 2).ne_zero 1 (add_left_cancel (heq.symm.trans (add_zero _).symm))

/-- In any standard Young tableau `t` of shape $\lambda \vdash n$, the minimum label `i` with
`i.val = 0` ($1$ in $1$-indexed notation) necessarily occupies the corner origin cell `(0, 0)`. -/
theorem cell_eq_zero_of_val_eq_zero {n : ℕ} {lam : n.Partition}
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) {i : Fin n}
    (hi : i.val = 0) :
    (t.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm i)).1 = (0, 0) := by
  let D := YoungDiagram.ofPartition lam
  let k : Fin D.card := Fin.cast (YoungDiagram.card_ofPartition lam).symm i
  let c : ↥D.cells := t.toTableau.symm k
  have htc : (t c).val = 0 := by
    have h1 : t c = k := t.toTableau.apply_symm_apply k
    rw [h1]
    exact hi
  have hc_mem : (c.1.1, c.1.2) ∈ D := by
    rw [Prod.mk.eta]
    exact (D.mem_cells c.1).mp c.2
  have hc_eta : (⟨(c.1.1, c.1.2), (D.mem_cells _).mpr hc_mem⟩ : ↥D.cells) = c :=
    Subtype.ext Prod.mk.eta
  have hr0 : c.1.1 = 0 := by
    by_contra hr
    have hpos : 0 < c.1.1 := Nat.pos_of_ne_zero hr
    have hlt := t.col_strict hpos hc_mem
    rw [hc_eta] at hlt
    have hlt_val : (t ⟨(0, c.1.2), D.up_left_mem hpos.le le_rfl hc_mem⟩).val < (t c).val := hlt
    omega
  have hc0 : c.1.2 = 0 := by
    by_contra hcol
    have hpos : 0 < c.1.2 := Nat.pos_of_ne_zero hcol
    have hlt := t.row_strict hpos hc_mem
    rw [hc_eta] at hlt
    have hlt_val : (t ⟨(c.1.1, 0), D.up_left_mem le_rfl hpos.le hc_mem⟩).val < (t c).val := hlt
    omega
  exact Prod.ext hr0 hc0

/-- At `i.val = 0` ($i = 1$ in $1$-indexed notation), `tableauEntryContent t i = 0` for every
standard Young tableau `t` of shape $\lambda \vdash n$. -/
@[grind =]
theorem tableauEntryContent_eq_zero_of_val_eq_zero {n : ℕ} {lam : n.Partition}
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) {i : Fin n}
    (hi : i.val = 0) :
    tableauEntryContent t i = 0 := by
  rw [tableauEntryContent_def, cell_eq_zero_of_val_eq_zero t hi, ordinateMinusAbscissa_mk, sub_self]

/-! ### 2. Complex Gelfand–Tsetlin Eigenbases and Sign-Discrepancy Counterexample -/

private theorem asAlgebraHom_equiv_apply {R G V W : Type*} [CommSemiring R] [Monoid G]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    {ρ : Representation R G V} {σ : Representation R G W}
    (e : ρ.Equiv σ) (a : MonoidAlgebra R G) (x : V) :
    e.toLinearEquiv (ρ.asAlgebraHom a x) = σ.asAlgebraHom a (e.toLinearEquiv x) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g r =>
    rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    exact congrArg (r • ·) (LinearMap.congr_fun (e.isIntertwining' g) x)

private theorem mapAlgHom_real_to_complex_jucysMurphy {n : ℕ} (i : Fin n) :
    MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℝ ℂ)
        (Equiv.Perm.jucysMurphy ℝ i) =
      Equiv.Perm.jucysMurphy ℂ i := by
  rw [Equiv.Perm.jucysMurphy_def, Equiv.Perm.jucysMurphy_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MonoidAlgebra.mapAlgHom_single, map_one]

private theorem asAlgebraHom_baseChange_one_tmul {G W : Type*} [Monoid G]
    [AddCommGroup W] [Module ℝ W] (ρ : Representation ℝ G W)
    (a : MonoidAlgebra ℝ G) (w : W) :
    (Representation.baseChange ℂ ρ).asAlgebraHom
        (MonoidAlgebra.mapAlgHom G (Algebra.ofId ℝ ℂ) a) (1 ⊗ₜ[ℝ] w) =
      1 ⊗ₜ[ℝ] (ρ.asAlgebraHom a w) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, hx, hy, map_add, LinearMap.add_apply,
      TensorProduct.tmul_add]
  | single g r =>
    rw [MonoidAlgebra.mapAlgHom_single, Representation.asAlgebraHom_single,
      Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.smul_apply,
      Representation.baseChange_apply, LinearMap.baseChange_tmul, Algebra.ofId_apply,
      IsScalarTower.algebraMap_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul]

private noncomputable def spechtOrthogonalEquivℝ {n : ℕ} (lam : n.Partition) :
    (TauCeti.spechtOrthogonalRep lam).Equiv (TauCeti.spechtModuleℝ lam).ρ :=
  (TauCeti.nonempty_equiv_spechtOrthogonalRep lam).some

private noncomputable def spechtRealFormEquivℂ {n : ℕ} (lam : n.Partition) :
    (Representation.baseChange ℂ (TauCeti.spechtModuleℝ lam).ρ).Equiv
      (TauCeti.spechtModuleℂ lam).ρ :=
  (Representation.isRealForm_iff_nonempty_equiv.mp (TauCeti.isRealForm_spechtModuleℂ lam)).some

/-- **Canonical complex Gelfand–Tsetlin basis** $(v_t)_{t \in \mathcal{T}_\lambda}$ of the complex
Specht module `TauCeti.spechtModuleℂ lam`, obtained by transporting the orthogonal Gelfand–Tsetlin
eigenbasis of `TauCeti.spechtOrthogonalRep lam` to `TauCeti.spechtModuleℝ lam` and extending
scalars from $\mathbb{R}$ to $\mathbb{C}$ via `TauCeti.isRealForm_spechtModuleℂ`. -/
noncomputable def spechtGelfandTsetlinBasisℂ {n : ℕ} (lam : n.Partition) :
    Module.Basis (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
      (TauCeti.spechtModuleℂ lam) :=
  (((EuclideanSpace.basisFun
        (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ).toBasis.map
      (spechtOrthogonalEquivℝ lam).toLinearEquiv).baseChange ℂ).map
    (spechtRealFormEquivℂ lam).toLinearEquiv

/-- On `spechtGelfandTsetlinBasisℂ lam t`, each Jucys–Murphy element $J_i^n$ acts by scalar
multiplication by the standard abscissa-minus-ordinate cell content
$\mathrm{cellContent}(t^{-1}(i))$. -/
theorem asAlgebraHom_jucysMurphy_spechtGelfandTsetlinBasisℂ_cellContent {n : ℕ}
    (lam : n.Partition)
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n) :
    Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ (Equiv.Perm.jucysMurphy ℂ i)
        (spechtGelfandTsetlinBasisℂ lam t) =
      (YoungDiagram.cellContent
        (t.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm i)).1 : ℂ) •
        spechtGelfandTsetlinBasisℂ lam t := by
  let c : ℤ :=
    YoungDiagram.cellContent
      (t.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm i)).1
  change Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ (Equiv.Perm.jucysMurphy ℂ i)
        (spechtGelfandTsetlinBasisℂ lam t) =
      (c : ℂ) • spechtGelfandTsetlinBasisℂ lam t
  dsimp only [spechtGelfandTsetlinBasisℂ]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, Module.Basis.map_apply,
    OrthonormalBasis.coe_toBasis,
    ← asAlgebraHom_equiv_apply (spechtRealFormEquivℂ lam),
    ← mapAlgHom_real_to_complex_jucysMurphy i, asAlgebraHom_baseChange_one_tmul,
    ← asAlgebraHom_equiv_apply (spechtOrthogonalEquivℝ lam),
    TauCeti.spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun, map_smul,
    ← TensorProduct.smul_tmul]
  have hsmul : ((c : ℝ) • (1 : ℂ)) ⊗ₜ[ℝ]
      (spechtOrthogonalEquivℝ lam).toLinearEquiv
        (EuclideanSpace.basisFun
          (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ t) =
      (c : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ]
        (spechtOrthogonalEquivℝ lam).toLinearEquiv
          (EuclideanSpace.basisFun
            (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ t)) := by
    rw [TensorProduct.smul_tmul']
    congr 1
  rw [hsmul, map_smul]

/-- **Repaired Jucys–Murphy eigenbasis action on the canonical Specht module**: for every partition
$\lambda \vdash n$, standard Young tableau $t \in \mathcal{T}_\lambda$, and index
$i \in \mathrm{Fin}\,n$, the $i$-th Jucys–Murphy element acts on `spechtGelfandTsetlinBasisℂ lam t`
by scalar multiplication by $-c_\lambda^t(i) = -\mathrm{tableauEntryContent}\,t\,i$. -/
theorem asAlgebraHom_jucysMurphy_spechtGelfandTsetlinBasisℂ {n : ℕ} (lam : n.Partition)
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n) :
    Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ (Equiv.Perm.jucysMurphy ℂ i)
        (spechtGelfandTsetlinBasisℂ lam t) =
      ((-tableauEntryContent t i : ℤ) : ℂ) • spechtGelfandTsetlinBasisℂ lam t := by
  rw [asAlgebraHom_jucysMurphy_spechtGelfandTsetlinBasisℂ_cellContent,
    tableauEntryContent_eq_neg_cellContent, neg_neg]

/-- **Existence of a Jucys–Murphy eigenbasis on `TauCeti.spechtModuleℂ lam`** indexed by standard
Young tableaux of shape $\lambda$, diagonalizing $J_i^n$ for all $i$ with $0 < i.\mathrm{val}$
($i \in \{2, \dots, n\}$ in $1$-indexed coordinates) with eigenvalue $-c_\lambda^t(i)$. -/
theorem exists_basis_spechtModuleℂ_jucysMurphy {n : ℕ} (lam : n.Partition) :
    ∃ v : Module.Basis (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
        (TauCeti.spechtModuleℂ lam),
      ∀ (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n),
        0 < i.val →
          Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ
              (Equiv.Perm.jucysMurphy ℂ i) (v t) =
            ((-tableauEntryContent t i : ℤ) : ℂ) • v t :=
  ⟨spechtGelfandTsetlinBasisℂ lam, fun t i _ ↦
    asAlgebraHom_jucysMurphy_spechtGelfandTsetlinBasisℂ lam t i⟩

/-- Unconditional form of `exists_basis_spechtModuleℂ_jucysMurphy` holding for every
$i \in \mathrm{Fin}\,n$ (including $i.\mathrm{val} = 0$, where both sides vanish). -/
theorem exists_basis_spechtModuleℂ_jucysMurphy_all {n : ℕ} (lam : n.Partition) :
    ∃ v : Module.Basis (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
        (TauCeti.spechtModuleℂ lam),
      ∀ (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n),
        Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ
            (Equiv.Perm.jucysMurphy ℂ i) (v t) =
          ((-tableauEntryContent t i : ℤ) : ℂ) • v t :=
  ⟨spechtGelfandTsetlinBasisℂ lam, asAlgebraHom_jucysMurphy_spechtGelfandTsetlinBasisℂ lam⟩

/-- **Conjugate-Specht basis** $(w_t)_{t \in \mathcal{T}_\lambda}$ of the conjugate complex Specht
module `TauCeti.spechtModuleℂ lam.conjugate`, obtained by reindexing
`spechtGelfandTsetlinBasisℂ lam.conjugate` along `(sytConjugateEquiv lam).symm`. -/
noncomputable def conjugateSpechtBasisℂ {n : ℕ} (lam : n.Partition) :
    Module.Basis (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
      (TauCeti.spechtModuleℂ lam.conjugate) :=
  (spechtGelfandTsetlinBasisℂ lam.conjugate).reindex (sytConjugateEquiv lam).symm

/-- Explicit definition of `conjugateSpechtBasisℂ`. -/
theorem conjugateSpechtBasisℂ_def {n : ℕ} (lam : n.Partition) :
    conjugateSpechtBasisℂ lam =
      (spechtGelfandTsetlinBasisℂ lam.conjugate).reindex (sytConjugateEquiv lam).symm :=
  (rfl)

/-- Evaluating `conjugateSpechtBasisℂ lam` at `t` gives the Gelfand–Tsetlin basis vector of
`TauCeti.spechtModuleℂ lam.conjugate` at the transposed tableau `sytConjugateEquiv lam t`. -/
@[simp, grind =]
theorem conjugateSpechtBasisℂ_apply {n : ℕ} (lam : n.Partition)
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    conjugateSpechtBasisℂ lam t =
      spechtGelfandTsetlinBasisℂ lam.conjugate (sytConjugateEquiv lam t) := by
  rw [conjugateSpechtBasisℂ_def, Module.Basis.reindex_apply, Equiv.symm_symm]

/-- **Literal ordinate-minus-abscissa Jucys–Murphy action on the conjugate Specht module**: on
`conjugateSpechtBasisℂ lam`, each $J_i^n$ acts literally by scalar multiplication by
`tableauEntryContent t i` ($+c_\lambda^t(i) = y - x$). -/
theorem asAlgebraHom_jucysMurphy_conjugateSpechtBasisℂ {n : ℕ} (lam : n.Partition)
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n) :
    Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam.conjugate).ρ
        (Equiv.Perm.jucysMurphy ℂ i) (conjugateSpechtBasisℂ lam t) =
      (tableauEntryContent t i : ℂ) • conjugateSpechtBasisℂ lam t := by
  rw [conjugateSpechtBasisℂ_apply,
    asAlgebraHom_jucysMurphy_spechtGelfandTsetlinBasisℂ_cellContent,
    cellContent_sytConjugateEquiv]

/-- **Existence of a basis on the conjugate Specht module `TauCeti.spechtModuleℂ lam.conjugate`**
indexed by $\mathcal{T}_\lambda$ on which $J_i^n(v_t) = c_\lambda^t(i) v_t$ holds literally for all
$i$ with $0 < i.\mathrm{val}$. -/
theorem exists_basis_spechtModuleℂ_conjugate_tableauEntryContent {n : ℕ} (lam : n.Partition) :
    ∃ v : Module.Basis (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
        (TauCeti.spechtModuleℂ lam.conjugate),
      ∀ (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n),
        0 < i.val →
          Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam.conjugate).ρ
              (Equiv.Perm.jucysMurphy ℂ i) (v t) =
            (tableauEntryContent t i : ℂ) • v t :=
  ⟨conjugateSpechtBasisℂ lam, fun t i _ ↦
    asAlgebraHom_jucysMurphy_conjugateSpechtBasisℂ lam t i⟩

/-- Unconditional form of `exists_basis_spechtModuleℂ_conjugate_tableauEntryContent` holding for all
$i \in \mathrm{Fin}\,n$. -/
theorem exists_basis_spechtModuleℂ_conjugate_tableauEntryContent_all {n : ℕ} (lam : n.Partition) :
    ∃ v : Module.Basis (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
        (TauCeti.spechtModuleℂ lam.conjugate),
      ∀ (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n),
        Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam.conjugate).ρ
            (Equiv.Perm.jucysMurphy ℂ i) (v t) =
          (tableauEntryContent t i : ℂ) • v t :=
  ⟨conjugateSpechtBasisℂ lam, asAlgebraHom_jucysMurphy_conjugateSpechtBasisℂ lam⟩

/-- **Necessary condition for literal $+c_\lambda^t(i)$ eigenvalues on `TauCeti.spechtModuleℂ`**:
if `TauCeti.spechtModuleℂ lam` admits a basis indexed by $\mathcal{T}_\lambda$ on which
$J_i^n(v_t) = c_\lambda^t(i) v_t$ for all $i$ with $0 < i.\mathrm{val}$, then
`lam.totalContent = 0`. -/
theorem totalContent_eq_zero_of_exists_basis_tableauEntryContent {n : ℕ} {lam : n.Partition}
    (h : ∃ v : Module.Basis (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
        (TauCeti.spechtModuleℂ lam),
      ∀ (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n),
        0 < i.val →
          Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ
              (Equiv.Perm.jucysMurphy ℂ i) (v t) =
            (tableauEntryContent t i : ℂ) • v t) :
    lam.totalContent = 0 := by
  obtain ⟨v, hv⟩ := h
  have hne : Nonempty (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
    Fintype.card_pos_iff.mp (by rw [← sytCount_def]; exact sytCount_pos lam)
  obtain ⟨t⟩ := hne
  have hall : ∀ i : Fin n,
      Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ
          (Equiv.Perm.jucysMurphy ℂ i) (v t) =
        (tableauEntryContent t i : ℂ) • v t := fun i ↦ by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · rw [Equiv.Perm.jucysMurphy_eq_zero_of_val_eq_zero ℂ hi0, map_zero, LinearMap.zero_apply,
        tableauEntryContent_eq_zero_of_val_eq_zero t hi0, Int.cast_zero, zero_smul]
    · exact hv t i hipos
  have hsum :
      Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ
          (Equiv.Perm.transpositionSum ℂ n) (v t) =
        (contentSumS lam : ℂ) • v t := by
    rw [← Equiv.Perm.sum_jucysMurphy_eq_transpositionSum ℂ n, map_sum, LinearMap.sum_apply]
    simp_rw [hall]
    rw [← Finset.sum_smul, ← Int.cast_sum, sum_tableauEntryContent_eq_contentSumS]
  rw [TauCeti.asAlgebraHom_spechtModuleℂ_transpositionSum, LinearMap.smul_apply,
    LinearMap.id_apply, contentSumS_eq_neg_totalContent] at hsum
  have heq : (lam.totalContent : ℂ) = ((-lam.totalContent : ℤ) : ℂ) :=
    smul_left_injective ℂ (v.ne_zero t) hsum
  have hint : lam.totalContent = -lam.totalContent := Int.cast_injective heq
  omega

/-- For any partition $\lambda \vdash n$ with `lam.totalContent ≠ 0`, no basis of the canonical
complex Specht module `TauCeti.spechtModuleℂ lam` satisfies $J_i^n(v_t) = c_\lambda^t(i) v_t$ for
all $i$ with $0 < i.\mathrm{val}$. -/
theorem not_exists_basis_spechtModuleℂ_tableauEntryContent_of_totalContent_ne_zero {n : ℕ}
    {lam : n.Partition} (hlam : lam.totalContent ≠ 0) :
    ¬∃ v : Module.Basis (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
        (TauCeti.spechtModuleℂ lam),
      ∀ (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) (i : Fin n),
        0 < i.val →
          Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ
              (Equiv.Perm.jucysMurphy ℂ i) (v t) =
            (tableauEntryContent t i : ℂ) • v t :=
  fun hex ↦ hlam (totalContent_eq_zero_of_exists_basis_tableauEntryContent hex)

/-- **Counterexample to the unflipped ordinate-minus-abscissa sign on the canonical Specht module**:
for every $n \ge 2$, on the single-row trivial Specht module
`TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)` ($\lambda = (n)$), no basis indexed by
$\mathcal{T}_{(n)}$ satisfies $J_i^n(v_t) = c_{(n)}^t(i) v_t$ for all $i \in \{2, \dots, n\}$. -/
theorem not_exists_basis_spechtModuleℂ_indiscrete_tableauEntryContent {n : ℕ} (hn : 2 ≤ n) :
    ¬∃ v : Module.Basis
        (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.indiscrete n))) ℂ
        (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)),
      ∀ (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)))
        (i : Fin n),
        0 < i.val →
          Representation.asAlgebraHom (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)).ρ
              (Equiv.Perm.jucysMurphy ℂ i) (v t) =
            (tableauEntryContent t i : ℂ) • v t := by
  apply not_exists_basis_spechtModuleℂ_tableauEntryContent_of_totalContent_ne_zero
  rw [Nat.Partition.totalContent_indiscrete]
  exact Int.natCast_ne_zero.mpr (Nat.choose_pos hn).ne'

/-- Hypothesis-free specialization of
`not_exists_basis_spechtModuleℂ_indiscrete_tableauEntryContent` at $n = 2$: on $S^{(2)}$, $J_2^2 =
(1, 2)$ acts as $+1$ whereas $c_{(2)}^t(2) = 1 - 2 = -1$, so no such basis exists. -/
theorem not_exists_basis_spechtModuleℂ_indiscrete_two_tableauEntryContent :
    ¬∃ v : Module.Basis
        (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2))) ℂ
        (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete 2)),
      ∀ (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)))
        (i : Fin 2),
        0 < i.val →
          Representation.asAlgebraHom (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete 2)).ρ
              (Equiv.Perm.jucysMurphy ℂ i) (v t) =
            (tableauEntryContent t i : ℂ) • v t :=
  not_exists_basis_spechtModuleℂ_indiscrete_tableauEntryContent (by decide)

/-! ### 3. The Sum Operator $J_\Sigma^n = \sum_{i=2}^n J_i^n$ and Specht Eigenvalue Equations -/

/-- **Sum of Jucys–Murphy elements** $J_\Sigma^n = \sum_{i=2}^n J_i^n \in
\mathbb{C}[\mathfrak{S}_n]$, defined over the $0$-indexed filter `{i : Fin n | 0 < i.val}`. -/
noncomputable def jucysMurphySum (n : ℕ) : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val), Equiv.Perm.jucysMurphy ℂ i

/-- Explicit definition of `jucysMurphySum`. -/
theorem jucysMurphySum_def (n : ℕ) :
    jucysMurphySum n =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val), Equiv.Perm.jucysMurphy ℂ i :=
  (rfl)

/-- Including the $i.\mathrm{val} = 0$ term ($J_1^n = 0$) leaves `jucysMurphySum n` unchanged:
$J_\Sigma^n = \sum_{i \in \mathrm{Fin}\,n} J_i^n$. -/
theorem jucysMurphySum_eq_sum_univ (n : ℕ) :
    jucysMurphySum n = ∑ i : Fin n, Equiv.Perm.jucysMurphy ℂ i := by
  rw [jucysMurphySum_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  rw [Finset.mem_filter] at hi
  push Not at hi
  have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero (hi (Finset.mem_univ i))
  exact Equiv.Perm.jucysMurphy_eq_zero_of_val_eq_zero ℂ hi0

/-- `jucysMurphySum n` equals the central sum `Equiv.Perm.transpositionSum ℂ n` of all
transpositions in $\mathbb{C}[\mathfrak{S}_n]$. -/
@[simp, grind =]
theorem jucysMurphySum_eq_transpositionSum (n : ℕ) :
    jucysMurphySum n = Equiv.Perm.transpositionSum ℂ n := by
  rw [jucysMurphySum_eq_sum_univ, Equiv.Perm.sum_jucysMurphy_eq_transpositionSum]

/-- `jucysMurphySum n` belongs to the center $Z(\mathbb{C}[\mathfrak{S}_n])$. -/
theorem jucysMurphySum_mem_center (n : ℕ) :
    jucysMurphySum n ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) := by
  rw [jucysMurphySum_eq_transpositionSum]
  exact Equiv.Perm.transpositionSum_mem_center ℂ n

/-- **Linear operator $J_\Sigma^n$** acting on the complex regular representation
$\mathbb{C}[\mathfrak{S}_n]$. -/
noncomputable def jucysMurphySumEnd (n : ℕ) :
    Module.End ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :=
  (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).asAlgebraHom (jucysMurphySum n)

/-- Explicit definition of `jucysMurphySumEnd`. -/
theorem jucysMurphySumEnd_def (n : ℕ) :
    jucysMurphySumEnd n =
      (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).asAlgebraHom (jucysMurphySum n) :=
  (rfl)

/-- `jucysMurphySumEnd n` agrees with the left-regular action of
`Equiv.Perm.transpositionSum ℂ n`. -/
theorem jucysMurphySumEnd_eq_asAlgebraHom_transpositionSum (n : ℕ) :
    jucysMurphySumEnd n =
      (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).asAlgebraHom
        (Equiv.Perm.transpositionSum ℂ n) := by
  rw [jucysMurphySumEnd_def, jucysMurphySum_eq_transpositionSum]

/-- Nested-sum action of `jucysMurphySumEnd n` on `permBasis n σ`:
$J_\Sigma^n(e_\sigma) = \sum_{i : 0 < i} \sum_{j < i} e_{(j, i)\sigma}$. -/
theorem jucysMurphySumEnd_apply_permBasis_sum_filter {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    jucysMurphySumEnd n (permBasis n σ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val),
        ∑ j ∈ Finset.univ.filter (· < i), permBasis n (Equiv.swap j i * σ) := by
  rw [jucysMurphySumEnd_def, jucysMurphySum_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact leftRegular_jucysMurphy_apply_permBasis i σ

/-- Transposition-pair action of `jucysMurphySumEnd n` on `permBasis n σ`:
$J_\Sigma^n(e_\sigma) = \sum_{j < i} e_{(j, i)\sigma}$. -/
theorem jucysMurphySumEnd_apply_permBasis {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    jucysMurphySumEnd n (permBasis n σ) =
      ∑ p ∈ Equiv.Perm.transpositionPairs n, permBasis n (Equiv.swap p.1 p.2 * σ) := by
  rw [jucysMurphySumEnd_eq_asAlgebraHom_transpositionSum, Equiv.Perm.transpositionSum_def,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Representation.asAlgebraHom_single_one, leftRegular_apply_permBasis]

/-- **Action of $J_\Sigma^n$ on the canonical Gelfand–Tsetlin basis**: for every $\lambda \vdash n$
and $t \in \mathcal{T}_\lambda$, $J_\Sigma^n$ acts on `spechtGelfandTsetlinBasisℂ lam t` by scalar
multiplication by $-s_\lambda$ (`= (-contentSumS lam : ℂ)`). -/
theorem asAlgebraHom_jucysMurphySum_spechtGelfandTsetlinBasisℂ {n : ℕ} (lam : n.Partition)
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam).ρ (jucysMurphySum n)
        (spechtGelfandTsetlinBasisℂ lam t) =
      ((-contentSumS lam : ℤ) : ℂ) • spechtGelfandTsetlinBasisℂ lam t := by
  rw [jucysMurphySum_eq_sum_univ, map_sum, LinearMap.sum_apply]
  simp_rw [asAlgebraHom_jucysMurphy_spechtGelfandTsetlinBasisℂ]
  rw [← Finset.sum_smul]
  congr 1
  simp only [Int.cast_neg, Finset.sum_neg_distrib, ← Int.cast_sum,
    sum_tableauEntryContent_eq_contentSumS]

/-- **Action of $J_\Sigma^n$ on the conjugate-Specht basis**: for every $\lambda \vdash n$ and
$t \in \mathcal{T}_\lambda$, $J_\Sigma^n$ acts on `conjugateSpechtBasisℂ lam t` literally by scalar
multiplication by $s_\lambda$ (`(contentSumS lam : ℂ)`). -/
theorem asAlgebraHom_jucysMurphySum_conjugateSpechtBasisℂ {n : ℕ} (lam : n.Partition)
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    Representation.asAlgebraHom (TauCeti.spechtModuleℂ lam.conjugate).ρ (jucysMurphySum n)
        (conjugateSpechtBasisℂ lam t) =
      (contentSumS lam : ℂ) • conjugateSpechtBasisℂ lam t := by
  rw [jucysMurphySum_eq_sum_univ, map_sum, LinearMap.sum_apply]
  simp_rw [asAlgebraHom_jucysMurphy_conjugateSpechtBasisℂ]
  rw [← Finset.sum_smul, ← Int.cast_sum, sum_tableauEntryContent_eq_contentSumS]

/-! ### 4. Partition Eigenvalues $\eta_\lambda$, Row-Sum Formulas, and Interval Bounds -/

/-- **Partition eigenvalue** $\eta_\lambda = s_{\lambda'} \in \mathbb{Z}$ associated to an integer
partition $\lambda \vdash n$. -/
def partitionEigenvalueEta {n : ℕ} (lam : n.Partition) : ℤ :=
  contentSumS lam.conjugate

/-- Explicit definition of `partitionEigenvalueEta`. -/
theorem partitionEigenvalueEta_def {n : ℕ} (lam : n.Partition) :
    partitionEigenvalueEta lam = contentSumS lam.conjugate :=
  (rfl)

/-- `partitionEigenvalueEta lam` equals $-s_\lambda$ (`-contentSumS lam`). -/
@[grind =]
theorem partitionEigenvalueEta_eq_neg_contentSumS {n : ℕ} (lam : n.Partition) :
    partitionEigenvalueEta lam = -contentSumS lam := by
  rw [partitionEigenvalueEta_def, contentSumS_conjugate]

/-- `partitionEigenvalueEta lam` agrees with the canonical total cell content `lam.totalContent`. -/
@[simp, grind =]
theorem partitionEigenvalueEta_eq_totalContent {n : ℕ} (lam : n.Partition) :
    partitionEigenvalueEta lam = lam.totalContent := by
  rw [partitionEigenvalueEta_eq_neg_contentSumS, contentSumS_eq_neg_totalContent, neg_neg]

/-- Conjugating a partition negates $\eta_\lambda$: $\eta_{\lambda'} = -\eta_\lambda$. -/
theorem partitionEigenvalueEta_conjugate {n : ℕ} (lam : n.Partition) :
    partitionEigenvalueEta lam.conjugate = -partitionEigenvalueEta lam := by
  rw [partitionEigenvalueEta_eq_totalContent, partitionEigenvalueEta_eq_totalContent,
    Nat.Partition.totalContent_conjugate]

/-- Evaluating `partitionEigenvalueEta` on the conjugate partition $\lambda'$ recovers
`contentSumS lam` ($s_\lambda$). -/
theorem partitionEigenvalueEta_conjugate_eq_contentSumS {n : ℕ} (lam : n.Partition) :
    partitionEigenvalueEta lam.conjugate = contentSumS lam := by
  rw [partitionEigenvalueEta_def, Nat.Partition.conjugate_conjugate]

/-- Every self-conjugate partition ($\lambda' = \lambda$) has $\eta_\lambda = 0$. -/
theorem partitionEigenvalueEta_eq_zero_of_conjugate_eq {n : ℕ} {lam : n.Partition}
    (hlam : lam.conjugate = lam) :
    partitionEigenvalueEta lam = 0 := by
  rw [partitionEigenvalueEta_eq_totalContent,
    Nat.Partition.totalContent_eq_zero_of_conjugate_eq hlam]

/-- Doubled `Fin`-indexed row-length formula for $\eta_\lambda$:
$2 \eta_\lambda = \sum_{r < k} n_r (n_r - 2(r + 1) + 1)$. -/
theorem two_mul_partitionEigenvalueEta_eq_sum_fin {n : ℕ} (lam : n.Partition) :
    2 * partitionEigenvalueEta lam =
      ∑ r : Fin (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·))[r] : ℤ) *
          (((lam.parts.sort (· ≥ ·))[r] : ℤ) - 2 * ((r.val + 1 : ℕ) : ℤ) + 1)) := by
  rw [partitionEigenvalueEta_eq_neg_contentSumS, mul_neg, two_mul_contentSumS_eq_neg_sum_fin,
    neg_neg]

/-- Doubled `Finset.range` row-length formula for $\eta_\lambda$. -/
theorem two_mul_partitionEigenvalueEta_eq_sum_range {n : ℕ} (lam : n.Partition) :
    2 * partitionEigenvalueEta lam =
      ∑ r ∈ Finset.range (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·)).getD r 0 : ℤ) *
          (((lam.parts.sort (· ≥ ·)).getD r 0 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) + 1)) := by
  rw [partitionEigenvalueEta_eq_neg_contentSumS, mul_neg, two_mul_contentSumS_eq_neg_sum_range,
    neg_neg]

/-- **Closed row-length formula for $\eta_\lambda$ over $\mathbb{Z}$ (`Fin`-indexed)**:
$\eta_\lambda = \sum_{j=1}^k \frac{n_j (n_j - 2j + 1)}{2}$ with exact integer division on each row
summand. -/
theorem partitionEigenvalueEta_eq_sum_fin_ediv {n : ℕ} (lam : n.Partition) :
    partitionEigenvalueEta lam =
      ∑ r : Fin (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·))[r] : ℤ) *
          (((lam.parts.sort (· ≥ ·))[r] : ℤ) - 2 * ((r.val + 1 : ℕ) : ℤ) + 1)) / 2 := by
  rw [partitionEigenvalueEta_eq_neg_contentSumS, contentSumS_eq_neg_sum_fin_ediv, neg_neg]

/-- **Closed row-length formula for $\eta_\lambda$ over $\mathbb{Z}$ (`Finset.range` form)**. -/
theorem partitionEigenvalueEta_eq_sum_range_ediv {n : ℕ} (lam : n.Partition) :
    partitionEigenvalueEta lam =
      ∑ r ∈ Finset.range (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·)).getD r 0 : ℤ) *
          (((lam.parts.sort (· ≥ ·)).getD r 0 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) + 1)) / 2 := by
  rw [partitionEigenvalueEta_eq_sum_fin_ediv, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [List.getD_eq_getElem _ _ r.isLt]
  rfl

/-- **Closed row-length formula for $\eta_\lambda$ over $\mathbb{Q}$ (`Fin`-indexed)**:
$(\eta_\lambda : \mathbb{Q}) = \sum_{j=1}^k \frac{n_j (n_j - 2j + 1)}{2}$. -/
theorem cast_rat_partitionEigenvalueEta_eq_sum_fin {n : ℕ} (lam : n.Partition) :
    (partitionEigenvalueEta lam : ℚ) =
      ∑ r : Fin (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·))[r] : ℚ) *
          (((lam.parts.sort (· ≥ ·))[r] : ℚ) - 2 * ((r.val + 1 : ℕ) : ℚ) + 1)) / 2 := by
  rw [partitionEigenvalueEta_eq_neg_contentSumS, Int.cast_neg, cast_rat_contentSumS_eq_neg_sum_fin,
    neg_neg]

/-- **Closed row-length formula for $\eta_\lambda$ over $\mathbb{Q}$ (`Finset.range` + `getD`)**:
$(\eta_\lambda : \mathbb{Q}) = \sum_{r=0}^{k-1} \frac{n_r (n_r - 2(r + 1) + 1)}{2}$. -/
theorem cast_rat_partitionEigenvalueEta_eq_sum_getD {n : ℕ} (lam : n.Partition) :
    (partitionEigenvalueEta lam : ℚ) =
      ∑ r ∈ Finset.range (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·)).getD r 0 : ℚ) *
          (((lam.parts.sort (· ≥ ·)).getD r 0 : ℚ) - 2 * ((r + 1 : ℕ) : ℚ) + 1)) / 2 := by
  rw [partitionEigenvalueEta_eq_neg_contentSumS, Int.cast_neg,
    cast_rat_contentSumS_eq_neg_sum_getD, neg_neg]

/-- **Closed row-length formula for $\eta_\lambda$ over $\mathbb{R}$ (`Fin`-indexed)**:
$(\eta_\lambda : \mathbb{R}) = \sum_{j=1}^k \frac{n_j (n_j - 2j + 1)}{2}$. -/
theorem cast_real_partitionEigenvalueEta_eq_sum_fin {n : ℕ} (lam : n.Partition) :
    (partitionEigenvalueEta lam : ℝ) =
      ∑ r : Fin (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·))[r] : ℝ) *
          (((lam.parts.sort (· ≥ ·))[r] : ℝ) - 2 * ((r.val + 1 : ℕ) : ℝ) + 1)) / 2 := by
  rw [partitionEigenvalueEta_eq_neg_contentSumS, Int.cast_neg,
    cast_real_contentSumS_eq_neg_sum_fin, neg_neg]

/-- **Closed row-length formula for $\eta_\lambda$ over $\mathbb{R}$ (`Finset.range` + `getD`)**:
$(\eta_\lambda : \mathbb{R}) = \sum_{r=0}^{k-1} \frac{n_r (n_r - 2(r + 1) + 1)}{2}$. -/
theorem cast_real_partitionEigenvalueEta_eq_sum_getD {n : ℕ} (lam : n.Partition) :
    (partitionEigenvalueEta lam : ℝ) =
      ∑ r ∈ Finset.range (lam.parts.sort (· ≥ ·)).length,
        (((lam.parts.sort (· ≥ ·)).getD r 0 : ℝ) *
          (((lam.parts.sort (· ≥ ·)).getD r 0 : ℝ) - 2 * ((r + 1 : ℕ) : ℝ) + 1)) / 2 := by
  rw [partitionEigenvalueEta_eq_neg_contentSumS, Int.cast_neg,
    cast_real_contentSumS_eq_neg_sum_getD, neg_neg]

/-- The single-row partition $(n)$ achieves the top eigenvalue $\eta_{(n)} = \binom{n}{2}$. -/
theorem partitionEigenvalueEta_indiscrete (n : ℕ) :
    partitionEigenvalueEta (Nat.Partition.indiscrete n) = (n.choose 2 : ℤ) := by
  rw [partitionEigenvalueEta_eq_totalContent, Nat.Partition.totalContent_indiscrete]

/-- The single-column partition $(1^n)$ achieves the bottom eigenvalue
$\eta_{(1^n)} = -\binom{n}{2}$. -/
theorem partitionEigenvalueEta_ones (n : ℕ) :
    partitionEigenvalueEta (TauCeti.Nat.Partition.ones n) = -(n.choose 2 : ℤ) := by
  rw [partitionEigenvalueEta_eq_totalContent, Nat.Partition.totalContent_ones]

/-- **Upper eigenvalue bound**: for every partition $\lambda \vdash n$,
$\eta_\lambda \le \binom{n}{2}$. -/
theorem partitionEigenvalueEta_le_choose_two {n : ℕ} (lam : n.Partition) :
    partitionEigenvalueEta lam ≤ (n.choose 2 : ℤ) := by
  let μ := YoungDiagram.ofPartition lam
  have hcard : μ.card = n := YoungDiagram.card_ofPartition lam
  have hrow_le : μ.rowLen 0 ≤ μ.card := by
    have hsum := YoungDiagram.card_eq_sum_range_rowLen μ (N := μ.colLen 0) le_rfl
    rcases Nat.eq_zero_or_pos (μ.colLen 0) with hcol0 | hcol_pos
    · have hr0 : μ.rowLen 0 = 0 := by
        by_contra hne
        have hmem : (0, 0) ∈ μ := μ.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
        have hcpos : 0 < μ.colLen 0 := μ.mem_iff_lt_colLen.mp hmem
        omega
      omega
    · rw [hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hcol_pos)
  have hbound := μ.card_mul_sub_rowLen_le_two_mul_choose_sub_contentSum
  have hnonneg : (0 : ℤ) ≤ (μ.card : ℤ) * ((μ.card : ℤ) - (μ.rowLen 0 : ℤ)) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hrow_le))
  rw [partitionEigenvalueEta_eq_totalContent, Nat.Partition.totalContent_def]
  change μ.contentSum ≤ (n.choose 2 : ℤ)
  rw [hcard] at hbound hnonneg
  omega

/-- **Lower eigenvalue bound**: for every partition $\lambda \vdash n$,
$-\binom{n}{2} \le \eta_\lambda$. -/
theorem neg_choose_two_le_partitionEigenvalueEta {n : ℕ} (lam : n.Partition) :
    -(n.choose 2 : ℤ) ≤ partitionEigenvalueEta lam := by
  have h := partitionEigenvalueEta_le_choose_two lam.conjugate
  rw [partitionEigenvalueEta_conjugate] at h
  omega

/-- **Symmetric interval bound**: for every partition $\lambda \vdash n$,
$|\eta_\lambda| \le \binom{n}{2}$. -/
theorem abs_partitionEigenvalueEta_le_choose_two {n : ℕ} (lam : n.Partition) :
    |partitionEigenvalueEta lam| ≤ (n.choose 2 : ℤ) :=
  abs_le.mpr
    ⟨neg_choose_two_le_partitionEigenvalueEta lam, partitionEigenvalueEta_le_choose_two lam⟩

/-- Concrete evaluations of $\eta_\lambda$ across all five partitions of $4$:
$\eta_{(4)} = 6$, $\eta_{(3, 1)} = 2$, $\eta_{(2, 2)} = 0$, $\eta_{(2, 1, 1)} = -2$, and
$\eta_{(1, 1, 1, 1)} = -6$. -/
theorem partitionEigenvalueEta_partitions_four :
    partitionEigenvalueEta partition4 = 6 ∧
      partitionEigenvalueEta partition31 = 2 ∧
      partitionEigenvalueEta partition22 = 0 ∧
      partitionEigenvalueEta partition211 = -2 ∧
      partitionEigenvalueEta partition1111 = -6 := by
  have eval_eta : ∀ (p : (4 : ℕ).Partition) (l : List ℕ),
      p.parts.sort (· ≥ ·) = l →
      2 * partitionEigenvalueEta p =
        ∑ r ∈ Finset.range l.length,
          ((l.getD r 0 : ℤ) * ((l.getD r 0 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) + 1)) :=
    fun p l hl ↦ by simpa only [hl] using two_mul_partitionEigenvalueEta_eq_sum_range p
  have h1 := eval_eta partition4 [4] sort_parts_partition4
  have h2 := eval_eta partition31 [3, 1] sort_parts_partition31
  have h3 := eval_eta partition22 [2, 2] sort_parts_partition22
  have h4 := eval_eta partition211 [2, 1, 1] sort_parts_partition211
  have h5 := eval_eta partition1111 [1, 1, 1, 1] sort_parts_partition1111
  have v1 : (∑ r ∈ Finset.range ([4] : List ℕ).length,
      ((([4] : List ℕ).getD r 0 : ℤ) *
        ((([4] : List ℕ).getD r 0 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) + 1))) = 12 := by decide
  have v2 : (∑ r ∈ Finset.range ([3, 1] : List ℕ).length,
      ((([3, 1] : List ℕ).getD r 0 : ℤ) *
        ((([3, 1] : List ℕ).getD r 0 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) + 1))) = 4 := by decide
  have v3 : (∑ r ∈ Finset.range ([2, 2] : List ℕ).length,
      ((([2, 2] : List ℕ).getD r 0 : ℤ) *
        ((([2, 2] : List ℕ).getD r 0 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) + 1))) = 0 := by decide
  have v4 : (∑ r ∈ Finset.range ([2, 1, 1] : List ℕ).length,
      ((([2, 1, 1] : List ℕ).getD r 0 : ℤ) *
        ((([2, 1, 1] : List ℕ).getD r 0 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) + 1))) = -4 := by decide
  have v5 : (∑ r ∈ Finset.range ([1, 1, 1, 1] : List ℕ).length,
      ((([1, 1, 1, 1] : List ℕ).getD r 0 : ℤ) *
        ((([1, 1, 1, 1] : List ℕ).getD r 0 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) + 1))) = -12 := by
    decide
  rw [v1] at h1; rw [v2] at h2; rw [v3] at h3; rw [v4] at h4; rw [v5] at h5
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- For $\lambda = (2, 2, 1) \vdash 5$, $\eta_{(2, 2, 1)} = -2$. -/
theorem partitionEigenvalueEta_partition221 : partitionEigenvalueEta partition221 = -2 := by
  rw [partitionEigenvalueEta_eq_neg_contentSumS, contentSumS_partition221]

/-- For $\lambda = (3, 3) \vdash 6$, $\eta_{(3, 3)} = 3$. -/
theorem partitionEigenvalueEta_partition33 : partitionEigenvalueEta partition33 = 3 := by
  rw [partitionEigenvalueEta_eq_neg_contentSumS, contentSumS_partition33]
  decide

/-- For $\lambda = (4, 1, 1) \vdash 6$, $\eta_{(4, 1, 1)} = 3$. -/
theorem partitionEigenvalueEta_partition411 : partitionEigenvalueEta partition411 = 3 := by
  rw [partitionEigenvalueEta_eq_neg_contentSumS, contentSumS_partition411]
  decide

/-! ### 5. Full Eigenbasis of $\mathbb{C}[\mathfrak{S}_n]$, Multiplicity Formulas, and Spectrum -/

private noncomputable def directSumBasis {R ι : Type*} [Semiring R]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {η : ι → Type*} (b : ∀ i, Module.Basis (η i) R (M i)) :
    Module.Basis (Σ i, η i) R (⨁ i, M i) :=
  DFinsupp.basis b

private theorem directSumBasis_apply {R ι : Type*} [Semiring R] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {η : ι → Type*} (b : ∀ i, Module.Basis (η i) R (M i)) (i : ι) (x : η i) :
    directSumBasis b ⟨i, x⟩ = DirectSum.lof R ι M i (b i x) := by
  classical
  apply Module.Basis.apply_eq_iff.mpr
  change (sigmaFinsuppLequivDFinsupp R).symm
      (DFinsupp.mapRange.linearEquiv (fun j ↦ (b j).repr) (DFinsupp.single i (b i x))) =
    Finsupp.single ⟨i, x⟩ 1
  rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single, Module.Basis.repr_self]
  apply (sigmaFinsuppLequivDFinsupp R).injective
  rw [LinearEquiv.apply_symm_apply]
  ext j y
  by_cases h : i = j
  · subst h
    simp [Finsupp.single_apply]
  · simp [h]

private theorem asAlgebraHom_directSum_lof {k G ι : Type*} [CommSemiring k] [Monoid G]
    [DecidableEq ι] {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) (a : MonoidAlgebra k G) (i : ι) (v : V i) :
    (Representation.directSum ρ).asAlgebraHom a (DirectSum.lof k ι V i v) =
      DirectSum.lof k ι V i ((ρ i).asAlgebraHom a v) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy, map_add]
  | single g r =>
    rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    refine congrArg (r • ·) ?_
    ext j
    simp only [Representation.directSum_apply, DirectSum.lmap_apply, DirectSum.lof_eq_of,
      DirectSum.of_apply]
    split_ifs with h
    · subst h; rfl
    · simp

/-- **Index type of the full Jucys–Murphy eigenbasis** of the regular representation
$\mathbb{C}[\mathfrak{S}_n]$: triples $(\lambda, j, t)$ where $\lambda \vdash n$ is a partition,
$j \in \mathrm{Fin}(f_\lambda)$ indexes the $f_\lambda$ isomorphic copies of $V_\lambda$ in
$\mathbb{C}[\mathfrak{S}_n]$, and $t \in \mathcal{T}_\lambda$ is a standard Young tableau of shape
$\lambda$. -/
abbrev RegEigenIdx (n : ℕ) : Type :=
  Σ lam : n.Partition, Fin (sytCount lam) ×
    TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)

private theorem card_prod_syt (n : ℕ) (lam : n.Partition) :
    Fintype.card
        (Fin (sytCount lam) × TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) =
      sytCount lam ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, ← sytCount_def, sq]

/-- **Full Jucys–Murphy eigenbasis of $\mathbb{C}[\mathfrak{S}_n]$**, constructed by assembling
`spechtGelfandTsetlinBasisℂ lam` across all $f_\lambda$ summands of each partition
$\lambda \vdash n$ and transporting along `(leftRegularSpechtDecompEquivSytCount n).symm`. -/
noncomputable def regularJucysMurphyBasis (n : ℕ) :
    Module.Basis (RegEigenIdx n) ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :=
  (directSumBasis fun lam : n.Partition ↦
    (directSumBasis fun _ : Fin (sytCount lam) ↦
      spechtGelfandTsetlinBasisℂ lam).reindex
      (Equiv.sigmaEquivProd (Fin (sytCount lam))
        (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)))).map
    (leftRegularSpechtDecompEquivSytCount n).symm.toLinearEquiv

/-- Explicit action of `regularJucysMurphyBasis n` on a triple `⟨lam, (j, t)⟩`. -/
theorem regularJucysMurphyBasis_apply (n : ℕ) (lam : n.Partition) (j : Fin (sytCount lam))
    (t : TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    regularJucysMurphyBasis n ⟨lam, (j, t)⟩ =
      (leftRegularSpechtDecompEquivSytCount n).symm.toLinearEquiv
        (DirectSum.lof ℂ n.Partition
          (fun μ ↦ ⨁ _ : Fin (sytCount μ), (TauCeti.spechtModuleℂ μ).V) lam
          (DirectSum.lof ℂ (Fin (sytCount lam))
            (fun _ ↦ (TauCeti.spechtModuleℂ lam).V) j
            (spechtGelfandTsetlinBasisℂ lam t))) := by
  dsimp only [regularJucysMurphyBasis]
  rw [Module.Basis.map_apply, directSumBasis_apply, Module.Basis.reindex_apply,
    Equiv.sigmaEquivProd_symm_apply, directSumBasis_apply]

/-- **Simultaneous diagonalization of $J_\Sigma^n$ on $\mathbb{C}[\mathfrak{S}_n]$**: every basis
vector `regularJucysMurphyBasis n idx` (`idx = ⟨lam, (j, t)⟩`) is an eigenvector of
`jucysMurphySumEnd n` with integer eigenvalue `partitionEigenvalueEta idx.1` ($\eta_\lambda$). -/
theorem jucysMurphySumEnd_apply_regularJucysMurphyBasis (n : ℕ) (idx : RegEigenIdx n) :
    jucysMurphySumEnd n (regularJucysMurphyBasis n idx) =
      (partitionEigenvalueEta idx.1 : ℂ) • regularJucysMurphyBasis n idx := by
  rcases idx with ⟨lam, ⟨j, t⟩⟩
  rw [regularJucysMurphyBasis_apply, jucysMurphySumEnd_def,
    ← asAlgebraHom_equiv_apply (leftRegularSpechtDecompEquivSytCount n).symm,
    asAlgebraHom_directSum_lof, asAlgebraHom_directSum_lof,
    asAlgebraHom_jucysMurphySum_spechtGelfandTsetlinBasisℂ,
    ← partitionEigenvalueEta_eq_neg_contentSumS, map_smul, map_smul, map_smul]

/-- Companion conjugate-partition eigenbasis of $\mathbb{C}[\mathfrak{S}_n]$ built from
`leftRegularSpechtDecompEquivConjugate n` and `conjugateSpechtBasisℂ`, on which $J_\Sigma^n$ acts
at index `⟨lam, (j, t)⟩` by `(contentSumS lam : ℂ)`. -/
noncomputable def regularJucysMurphyConjugateBasis (n : ℕ) :
    Module.Basis (RegEigenIdx n) ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :=
  (directSumBasis fun lam : n.Partition ↦
    (directSumBasis fun _ : Fin (sytCount lam) ↦
      conjugateSpechtBasisℂ lam).reindex
      (Equiv.sigmaEquivProd (Fin (sytCount lam))
        (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)))).map
    (leftRegularSpechtDecompEquivConjugate n).symm.toLinearEquiv

/-- On `regularJucysMurphyConjugateBasis n`, `jucysMurphySumEnd n` acts at `idx = ⟨lam, (j, t)⟩`
with eigenvalue `(contentSumS idx.1 : ℂ)` ($s_\lambda$). -/
theorem jucysMurphySumEnd_apply_regularJucysMurphyConjugateBasis (n : ℕ) (idx : RegEigenIdx n) :
    jucysMurphySumEnd n (regularJucysMurphyConjugateBasis n idx) =
      (contentSumS idx.1 : ℂ) • regularJucysMurphyConjugateBasis n idx := by
  rcases idx with ⟨lam, ⟨j, t⟩⟩
  have happ : regularJucysMurphyConjugateBasis n ⟨lam, (j, t)⟩ =
      (leftRegularSpechtDecompEquivConjugate n).symm.toLinearEquiv
        (DirectSum.lof ℂ n.Partition
          (fun μ ↦ ⨁ _ : Fin (sytCount μ), (TauCeti.spechtModuleℂ μ.conjugate).V) lam
          (DirectSum.lof ℂ (Fin (sytCount lam))
            (fun _ ↦ (TauCeti.spechtModuleℂ lam.conjugate).V) j
            (conjugateSpechtBasisℂ lam t))) := by
    dsimp only [regularJucysMurphyConjugateBasis]
    rw [Module.Basis.map_apply, directSumBasis_apply, Module.Basis.reindex_apply,
      Equiv.sigmaEquivProd_symm_apply, directSumBasis_apply]
  rw [happ, jucysMurphySumEnd_def,
    ← asAlgebraHom_equiv_apply (leftRegularSpechtDecompEquivConjugate n).symm,
    asAlgebraHom_directSum_lof, asAlgebraHom_directSum_lof,
    asAlgebraHom_jucysMurphySum_conjugateSpechtBasisℂ, map_smul, map_smul, map_smul]

private theorem toMatrix_diagonal_of_eigenbasis {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (T : Module.End K V)
    (d : ι → K) (hT : ∀ i, T (b i) = d i • b i) :
    LinearMap.toMatrix b b T = Matrix.diagonal d := by
  ext i j
  rw [LinearMap.toMatrix_apply, hT j, map_smul, Finsupp.smul_apply, smul_eq_mul,
    b.repr_self_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hne : i ≠ j := Ne.symm hij
    simp [hij, hne]

private theorem finrank_eigenspace_of_eigenbasis {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype ι] (b : Module.Basis ι K V) (T : Module.End K V)
    (d : ι → K) (hT : ∀ i, T (b i) = d i • b i) (θ : K) :
    Module.finrank K (Module.End.eigenspace T θ) =
      (let _ := Classical.propDecidable; (Finset.univ.filter fun i : ι ↦ d i = θ).card) := by
  classical
  let SubIdx := {i : ι // d i = θ}
  let v : SubIdx → Module.End.eigenspace T θ := fun i ↦
    ⟨b i.1, by rw [Module.End.mem_eigenspace_iff, hT i.1, i.2]⟩
  have hli : LinearIndependent K v := by
    have hcomp : LinearIndependent K ((Module.End.eigenspace T θ).subtype ∘ v) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    exact hcomp.of_comp (Module.End.eigenspace T θ).subtype
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro ⟨x, hx⟩ -
    rw [Module.End.mem_eigenspace_iff] at hx
    have hzero : ∀ i : ι, d i ≠ θ → b.repr x i = 0 := fun i hne ↦ by
      have hTx : T x = ∑ j : ι, (b.repr x j * d j) • b j := by
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, hT j, smul_smul]
      have hθx : θ • x = ∑ j : ι, (θ * b.repr x j) • b j := by
        conv_lhs => rw [← b.sum_repr x]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
      have hcoord := congrArg (fun u : V ↦ b.repr u i) (hTx.symm.trans (hx.trans hθx))
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        b.repr_self_apply, smul_eq_mul, mul_boole, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hcoord
      have hsub : (d i - θ) * b.repr x i = 0 := by linear_combination hcoord
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    have hsum_SubIdx :
        (∑ i : SubIdx, b.repr x i.1 • b i.1) = ∑ j : ι, b.repr x j • b j := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun j : ι ↦ d j = θ)
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
        (fun j ↦ b.repr x j • b j)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      rw [Finset.mem_filter] at hj
      push Not at hj
      rw [hzero j (hj (Finset.mem_univ j)), zero_smul]
    have hsum_eq : (⟨x, Module.End.mem_eigenspace_iff.mpr hx⟩ : Module.End.eigenspace T θ) =
        ∑ i : SubIdx, b.repr x i.1 • v i := by
      apply (Module.End.eigenspace T θ).subtype_injective
      rw [map_sum]
      simp only [map_smul, Submodule.coe_subtype]
      exact (b.sum_repr x).symm.trans hsum_SubIdx.symm
    rw [hsum_eq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bEig : Module.Basis SubIdx K (Module.End.eigenspace T θ) := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis bEig, Fintype.card_subtype]

/-- In the basis `regularJucysMurphyBasis n`, the matrix of `jucysMurphySumEnd n` is the diagonal
matrix with diagonal entries `fun idx ↦ (partitionEigenvalueEta idx.1 : ℂ)`. -/
theorem toMatrix_jucysMurphySumEnd_regularJucysMurphyBasis (n : ℕ)
    [DecidableEq (RegEigenIdx n)] :
    LinearMap.toMatrix (regularJucysMurphyBasis n) (regularJucysMurphyBasis n)
        (jucysMurphySumEnd n) =
      Matrix.diagonal (fun idx : RegEigenIdx n ↦ (partitionEigenvalueEta idx.1 : ℂ)) :=
  toMatrix_diagonal_of_eigenbasis (regularJucysMurphyBasis n) (jucysMurphySumEnd n) _
    (jucysMurphySumEnd_apply_regularJucysMurphyBasis n)

/-- **Characteristic polynomial of $J_\Sigma^n$**:
$$\chi_{J_\Sigma^n}(X) = \prod_{\lambda \vdash n} (X - \eta_\lambda)^{f_\lambda^2}.$$ -/
theorem charpoly_jucysMurphySumEnd (n : ℕ) :
    (jucysMurphySumEnd n).charpoly =
      ∏ lam : n.Partition,
        (Polynomial.X - Polynomial.C (partitionEigenvalueEta lam : ℂ)) ^ (sytCount lam ^ 2) := by
  classical
  have : Module.Finite ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :=
    Module.Finite.of_basis (permBasis n)
  rw [← LinearMap.charpoly_toMatrix (jucysMurphySumEnd n) (regularJucysMurphyBasis n),
    toMatrix_jucysMurphySumEnd_regularJucysMurphyBasis, Matrix.charpoly_diagonal,
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun lam _ ↦ ?_
  dsimp only
  rw [Finset.prod_const, Finset.card_univ, card_prod_syt]

private theorem roots_finset_prod {R ι : Type*} [CommRing R] [IsDomain R] (s : Finset ι)
    (f : ι → R[X]) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).roots = ∑ i ∈ s, (f i).roots := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Polynomial.roots_mul (mul_ne_zero ha0 hs0),
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **Multiset of roots (spectrum with multiplicities) of $\chi_{J_\Sigma^n}$**:
$$\mathrm{roots}(\chi_{J_\Sigma^n}) = \sum_{\lambda \vdash n} f_\lambda^2 \cdot \{\eta_\lambda\}.$$
-/
theorem roots_charpoly_jucysMurphySumEnd (n : ℕ) :
    ((jucysMurphySumEnd n).charpoly).roots =
      ∑ lam : n.Partition, (sytCount lam ^ 2) • {(partitionEigenvalueEta lam : ℂ)} := by
  rw [charpoly_jucysMurphySumEnd,
    roots_finset_prod Finset.univ _
      (fun lam _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C]

/-- The characteristic polynomial of `jucysMurphySumEnd n` splits into $n!$ roots counted with
multiplicity. -/
theorem card_roots_charpoly_jucysMurphySumEnd (n : ℕ) :
    ((jucysMurphySumEnd n).charpoly).roots.card = n ! := by
  rw [roots_charpoly_jucysMurphySumEnd, Multiset.card_sum]
  simp only [Multiset.card_nsmul, Multiset.card_singleton, mul_one]
  exact sum_sq_sytCount n

/-- **Algebraic multiplicity of any $\theta \in \mathbb{C}$ in $\chi_{J_\Sigma^n}$**:
$$\mathrm{rootMultiplicity}(\theta, \chi_{J_\Sigma^n}) =
  \sum_{\alpha \vdash n : \eta_\alpha = \theta} f_\alpha^2.$$ -/
theorem rootMultiplicity_charpoly_jucysMurphySumEnd (n : ℕ) (θ : ℂ) :
    ((jucysMurphySumEnd n).charpoly).rootMultiplicity θ =
      (let _ := Classical.propDecidable
       ∑ α : n.Partition, if (partitionEigenvalueEta α : ℂ) = θ then sytCount α ^ 2 else 0) := by
  classical
  dsimp only
  rw [← Polynomial.count_roots, roots_charpoly_jucysMurphySumEnd, Multiset.count_sum']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Multiset.count_nsmul, Multiset.count_singleton]
  by_cases h : (partitionEigenvalueEta α : ℂ) = θ
  · simp only [h, ↓reduceIte, mul_one]
  · have h' : ¬θ = (partitionEigenvalueEta α : ℂ) := fun heq ↦ h heq.symm
    simp only [h, h', ↓reduceIte, mul_zero]

/-- **Geometric multiplicity (eigenspace dimension) of any $\theta \in \mathbb{C}$ for
$J_\Sigma^n$**:
$$\dim_{\mathbb{C}} \ker(J_\Sigma^n - \theta I) =
  \sum_{\alpha \vdash n : \eta_\alpha = \theta} f_\alpha^2.$$ -/
theorem finrank_eigenspace_jucysMurphySumEnd (n : ℕ) (θ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (jucysMurphySumEnd n) θ) =
      (let _ := Classical.propDecidable
       ∑ α : n.Partition, if (partitionEigenvalueEta α : ℂ) = θ then sytCount α ^ 2 else 0) := by
  rw [finrank_eigenspace_of_eigenbasis (regularJucysMurphyBasis n) (jucysMurphySumEnd n)
    (fun idx ↦ (partitionEigenvalueEta idx.1 : ℂ))
    (jucysMurphySumEnd_apply_regularJucysMurphyBasis n) θ]
  dsimp only
  classical
  have hcard :
      (Finset.univ.filter fun idx : RegEigenIdx n ↦ (partitionEigenvalueEta idx.1 : ℂ) = θ).card =
        ∑ α : n.Partition, if (partitionEigenvalueEta α : ℂ) = θ then sytCount α ^ 2 else 0 := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp only
    by_cases h : (partitionEigenvalueEta α : ℂ) = θ
    · simp only [h, ↓reduceIte, Finset.sum_const, Finset.card_univ, card_prod_syt, nsmul_eq_mul,
        Nat.cast_id, mul_one]
    · simp only [h, ↓reduceIte, Finset.sum_const_zero]
  convert hcard

/-- Geometric multiplicity equals algebraic multiplicity at every scalar $\theta \in \mathbb{C}$ for
the diagonalizable operator `jucysMurphySumEnd n`. -/
theorem finrank_eigenspace_eq_rootMultiplicity_charpoly_jucysMurphySumEnd (n : ℕ) (θ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (jucysMurphySumEnd n) θ) =
      ((jucysMurphySumEnd n).charpoly).rootMultiplicity θ := by
  rw [finrank_eigenspace_jucysMurphySumEnd, rootMultiplicity_charpoly_jucysMurphySumEnd]

private def partitionConjugateEquiv (n : ℕ) : n.Partition ≃ n.Partition where
  toFun := Nat.Partition.conjugate
  invFun := Nat.Partition.conjugate
  left_inv := Nat.Partition.conjugate_conjugate
  right_inv := Nat.Partition.conjugate_conjugate

@[simp]
private theorem partitionConjugateEquiv_apply {n : ℕ} (lam : n.Partition) :
    partitionConjugateEquiv n lam = lam.conjugate :=
  rfl

/-- **Multiplicity of $s_\lambda$ for $J_\Sigma^n$ (eigenspace dimension form)**: for every
partition $\lambda \vdash n$,
$$\dim_{\mathbb{C}} \ker(J_\Sigma^n - s_\lambda I) =
  \sum_{\alpha \vdash n : s_\alpha = s_\lambda} f_\alpha^2.$$ -/
theorem finrank_eigenspace_jucysMurphySumEnd_contentSumS {n : ℕ} (lam : n.Partition) :
    Module.finrank ℂ (Module.End.eigenspace (jucysMurphySumEnd n) (contentSumS lam : ℂ)) =
      ∑ α : n.Partition, if contentSumS α = contentSumS lam then sytCount α ^ 2 else 0 := by
  rw [finrank_eigenspace_jucysMurphySumEnd]
  dsimp only
  classical
  refine Fintype.sum_equiv (partitionConjugateEquiv n) _ _ fun β ↦ ?_
  simp only [partitionConjugateEquiv_apply, partitionEigenvalueEta_def, Int.cast_inj,
    sytCount_conjugate]

/-- **Multiplicity of $s_\lambda$ for $J_\Sigma^n$ (characteristic-polynomial root-multiplicity
form)**: for every partition $\lambda \vdash n$,
$$\mathrm{rootMultiplicity}(s_\lambda, \chi_{J_\Sigma^n}) =
  \sum_{\alpha \vdash n : s_\alpha = s_\lambda} f_\alpha^2.$$ -/
theorem rootMultiplicity_jucysMurphySumEnd_contentSumS {n : ℕ} (lam : n.Partition) :
    ((jucysMurphySumEnd n).charpoly).rootMultiplicity (contentSumS lam : ℂ) =
      ∑ α : n.Partition, if contentSumS α = contentSumS lam then sytCount α ^ 2 else 0 := by
  rw [← finrank_eigenspace_eq_rootMultiplicity_charpoly_jucysMurphySumEnd,
    finrank_eigenspace_jucysMurphySumEnd_contentSumS]

/-- **Conjugate symmetry of $s_\lambda$-multiplicities**:
$\mathrm{mul}(s_\lambda) = \mathrm{mul}(s_{\lambda'})$. -/
theorem finrank_eigenspace_jucysMurphySumEnd_contentSumS_conjugate {n : ℕ} (lam : n.Partition) :
    Module.finrank ℂ (Module.End.eigenspace (jucysMurphySumEnd n) (contentSumS lam : ℂ)) =
      Module.finrank ℂ
        (Module.End.eigenspace (jucysMurphySumEnd n) (contentSumS lam.conjugate : ℂ)) := by
  rw [finrank_eigenspace_jucysMurphySumEnd_contentSumS,
    finrank_eigenspace_jucysMurphySumEnd_contentSumS]
  refine Fintype.sum_equiv (partitionConjugateEquiv n) _ _ fun α ↦ ?_
  simp only [partitionConjugateEquiv_apply, contentSumS_conjugate, neg_inj, sytCount_conjugate]

/-- **Every partition $\lambda \vdash n$ yields an eigenvalue $\eta_\lambda$ of $J_\Sigma^n$**. -/
theorem hasEigenvalue_jucysMurphySumEnd_eta {n : ℕ} (lam : n.Partition) :
    Module.End.HasEigenvalue (jucysMurphySumEnd n) (partitionEigenvalueEta lam : ℂ) := by
  have hj : Nonempty (Fin (sytCount lam)) := Fin.pos_iff_nonempty.mp (sytCount_pos lam)
  have ht : Nonempty (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
    Fintype.card_pos_iff.mp (by rw [← sytCount_def]; exact sytCount_pos lam)
  let idx : RegEigenIdx n := ⟨lam, (hj.some, ht.some)⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := regularJucysMurphyBasis n idx) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    exact jucysMurphySumEnd_apply_regularJucysMurphyBasis n idx
  · exact (regularJucysMurphyBasis n).ne_zero idx

/-- Every partition $\lambda \vdash n$ also yields an eigenvalue $s_\lambda = \eta_{\lambda'}$ of
$J_\Sigma^n$. -/
theorem hasEigenvalue_jucysMurphySumEnd_contentSumS {n : ℕ} (lam : n.Partition) :
    Module.End.HasEigenvalue (jucysMurphySumEnd n) (contentSumS lam : ℂ) := by
  rw [← partitionEigenvalueEta_conjugate_eq_contentSumS]
  exact hasEigenvalue_jucysMurphySumEnd_eta lam.conjugate

/-- **Complete spectral characterization of $J_\Sigma^n$**: a complex number $\theta \in \mathbb{C}$
is an eigenvalue of `jucysMurphySumEnd n` if and only if $\theta = \eta_\lambda$ for some partition
$\lambda \vdash n$. -/
theorem hasEigenvalue_jucysMurphySumEnd_iff (n : ℕ) (θ : ℂ) :
    Module.End.HasEigenvalue (jucysMurphySumEnd n) θ ↔
      ∃ lam : n.Partition, (partitionEigenvalueEta lam : ℂ) = θ := by
  constructor
  · intro hθ
    have hfin : Module.Finite ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :=
      Module.Finite.of_basis (permBasis n)
    have hroot : ((jucysMurphySumEnd n).charpoly).IsRoot θ :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly (jucysMurphySumEnd n) θ).mp hθ
    have hp_ne : (jucysMurphySumEnd n).charpoly ≠ 0 := by
      rw [charpoly_jucysMurphySumEnd]
      exact Finset.prod_ne_zero_iff.mpr fun lam _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    have hmem : θ ∈ ((jucysMurphySumEnd n).charpoly).roots :=
      (Polynomial.mem_roots hp_ne).mpr hroot
    rw [roots_charpoly_jucysMurphySumEnd, Multiset.mem_sum] at hmem
    obtain ⟨lam, -, hmem_lam⟩ := hmem
    have hpos : sytCount lam ^ 2 ≠ 0 := pow_ne_zero 2 (sytCount_pos lam).ne'
    rw [Multiset.mem_nsmul_of_ne_zero hpos, Multiset.mem_singleton] at hmem_lam
    exact ⟨lam, hmem_lam.symm⟩
  · rintro ⟨lam, rfl⟩
    exact hasEigenvalue_jucysMurphySumEnd_eta lam

/-- **Integrality and interval bound for the spectrum of $J_\Sigma^n$**: every eigenvalue
$\theta \in \mathbb{C}$ of `jucysMurphySumEnd n` is an integer $m \in \mathbb{Z}$ satisfying
$|m| \le \binom{n}{2}$. -/
theorem exists_int_eq_of_hasEigenvalue_jucysMurphySumEnd {n : ℕ} {θ : ℂ}
    (hθ : Module.End.HasEigenvalue (jucysMurphySumEnd n) θ) :
    ∃ m : ℤ, (m : ℂ) = θ ∧ |m| ≤ (n.choose 2 : ℤ) := by
  obtain ⟨lam, rfl⟩ := (hasEigenvalue_jucysMurphySumEnd_iff n θ).mp hθ
  exact ⟨partitionEigenvalueEta lam, rfl, abs_partitionEigenvalueEta_le_choose_two lam⟩

/-- **Sign symmetry of the spectrum of $J_\Sigma^n$**: $-\theta$ is an eigenvalue of
`jucysMurphySumEnd n` if and only if $\theta$ is an eigenvalue. -/
theorem hasEigenvalue_jucysMurphySumEnd_neg_iff (n : ℕ) (θ : ℂ) :
    Module.End.HasEigenvalue (jucysMurphySumEnd n) (-θ) ↔
      Module.End.HasEigenvalue (jucysMurphySumEnd n) θ := by
  rw [hasEigenvalue_jucysMurphySumEnd_iff, hasEigenvalue_jucysMurphySumEnd_iff]
  constructor
  · rintro ⟨lam, hlam⟩
    refine ⟨lam.conjugate, ?_⟩
    rw [partitionEigenvalueEta_conjugate, Int.cast_neg, hlam, neg_neg]
  · rintro ⟨lam, rfl⟩
    exact ⟨lam.conjugate, by rw [partitionEigenvalueEta_conjugate, Int.cast_neg]⟩

/-- **Sign symmetry of eigenspace multiplicities of $J_\Sigma^n$**:
$\dim_{\mathbb{C}} \ker(J_\Sigma^n + \theta I) = \dim_{\mathbb{C}} \ker(J_\Sigma^n - \theta I)$. -/
theorem finrank_eigenspace_jucysMurphySumEnd_neg (n : ℕ) (θ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (jucysMurphySumEnd n) (-θ)) =
      Module.finrank ℂ (Module.End.eigenspace (jucysMurphySumEnd n) θ) := by
  rw [finrank_eigenspace_jucysMurphySumEnd, finrank_eigenspace_jucysMurphySumEnd]
  dsimp only
  classical
  refine Fintype.sum_equiv (partitionConjugateEquiv n) _ _ fun α ↦ ?_
  simp only [partitionConjugateEquiv_apply, partitionEigenvalueEta_conjugate, Int.cast_neg,
    neg_eq_iff_eq_neg, sytCount_conjugate]

/-- **Multiplicity of $\eta_\lambda$ for $J_\Sigma^n$ (eigenspace dimension form)**: for every
partition $\lambda \vdash n$,
$$\dim_{\mathbb{C}} \ker(J_\Sigma^n - \eta_\lambda I) =
  \sum_{\alpha \vdash n : \eta_\alpha = \eta_\lambda} f_\alpha^2.$$ -/
theorem finrank_eigenspace_jucysMurphySumEnd_eta {n : ℕ} (lam : n.Partition) :
    Module.finrank ℂ
        (Module.End.eigenspace (jucysMurphySumEnd n) (partitionEigenvalueEta lam : ℂ)) =
      ∑ α : n.Partition,
        if partitionEigenvalueEta α = partitionEigenvalueEta lam then sytCount α ^ 2 else 0 := by
  rw [finrank_eigenspace_jucysMurphySumEnd]
  dsimp only
  classical
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Int.cast_inj]

/-- **Multiplicity of $\eta_\lambda$ for $J_\Sigma^n$ (characteristic-polynomial root-multiplicity
form)**: for every partition $\lambda \vdash n$,
$$\mathrm{rootMultiplicity}(\eta_\lambda, \chi_{J_\Sigma^n}) =
  \sum_{\alpha \vdash n : \eta_\alpha = \eta_\lambda} f_\alpha^2.$$ -/
theorem rootMultiplicity_charpoly_jucysMurphySumEnd_eta {n : ℕ} (lam : n.Partition) :
    ((jucysMurphySumEnd n).charpoly).rootMultiplicity (partitionEigenvalueEta lam : ℂ) =
      ∑ α : n.Partition,
        if partitionEigenvalueEta α = partitionEigenvalueEta lam then sytCount α ^ 2 else 0 := by
  rw [← finrank_eigenspace_eq_rootMultiplicity_charpoly_jucysMurphySumEnd,
    finrank_eigenspace_jucysMurphySumEnd_eta]

/-- Conjugating $\lambda$ preserves the multiplicity of $\eta_\lambda$:
$\mathrm{mul}(\eta_{\lambda'}) = \mathrm{mul}(\eta_\lambda)$. -/
theorem finrank_eigenspace_jucysMurphySumEnd_eta_conjugate {n : ℕ} (lam : n.Partition) :
    Module.finrank ℂ
        (Module.End.eigenspace (jucysMurphySumEnd n) (partitionEigenvalueEta lam.conjugate : ℂ)) =
      Module.finrank ℂ
        (Module.End.eigenspace (jucysMurphySumEnd n) (partitionEigenvalueEta lam : ℂ)) := by
  rw [partitionEigenvalueEta_conjugate, Int.cast_neg, finrank_eigenspace_jucysMurphySumEnd_neg]

/-- **Multiplicity coalescence witness at $n = 6$**: the distinct partitions $(3, 3)$ and
$(4, 1, 1)$ both have $\eta_\lambda = 3$, contributing $f_{(3, 3)}^2 + f_{(4, 1, 1)}^2 =
5^2 + 10^2 = 125$ linearly independent eigenvectors to the $\theta = 3$ eigenspace of $J_\Sigma^6$
(strictly exceeding the single-Specht-block contribution $f_{(3, 3)}^2 = 25$ or
$f_{(4, 1, 1)}^2 = 100$). -/
theorem multiplicity_coalescence_witness_six :
    125 ≤ Module.finrank ℂ (Module.End.eigenspace (jucysMurphySumEnd 6) 3) := by
  have h3 : (3 : ℂ) = (partitionEigenvalueEta partition33 : ℂ) := by
    rw [partitionEigenvalueEta_partition33]; norm_num
  rw [h3, finrank_eigenspace_jucysMurphySumEnd_eta]
  have hne : partition33 ≠ partition411 := partition33_ne_partition411_and_contentSumS_eq.1
  have hsub : ({partition33, partition411} : Finset (6 : ℕ).Partition) ⊆ Finset.univ :=
    Finset.subset_univ _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair hne]
  simp only [partitionEigenvalueEta_partition33, partitionEigenvalueEta_partition411, ↓reduceIte,
    sytCount_partition33, sytCount_partition411]
  omega

end Papers.arxiv_2407_14948
