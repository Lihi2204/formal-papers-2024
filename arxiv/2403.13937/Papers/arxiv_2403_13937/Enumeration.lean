module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "k-non-crossing trees and
   edge statistics modulo k", arXiv:2403.13937v1, https://arxiv.org/abs/2403.13937v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Papers.arxiv_2403_13937.BoundedDyckDecomp
public import Papers.arxiv_2403_13937.ButterflySeries
public import Papers.arxiv_2403_13937.DyckTreeBijection

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Generating-Function Differentiation, Lagrange Inversion, and Closed-Form Enumeration

Statistic-preserving `(t + 1)`-tree bijection for `-t`-bounded `k`-Dyck paths, generating series
factorization, product differentiation of geometric factors, division-free Lagrange–Bürmann
coefficient extraction, and closed-form multivariate enumeration formulas, proved under standard
Lean axioms.

## Main declarations

- **Composite `(t + 1)`-tree bijection**: `boundedRootSlot`, `boundedDyckTreesEquiv`,
  `sum_numEdges_boundedDyckTreesEquiv`, `sum_numNodes_boundedDyckTreesEquiv`,
  `downCountMod_eq_sum_edgeCountOfTypeAt_boundedDyckTreesEquiv`.
- **Bounded `k`-Dyck generating series**: `boundedDyckWeight`, `shiftedBoundedDyckSeries`,
  `boundedDyckSeries`, `coeff_coeff_shiftedBoundedDyckSeries`,
  `coeff_coeff_boundedDyckSeries_of_le`, `shiftedBoundedDyckSeries_eq_prod`,
  `boundedDyckSeries_eq_prod`, `boundedDyckSeries_zero`.
- **Geometric series powers, product derivative, and Lagrange inversion**: `geomVarSeries`,
  `coeff_geomVarSeries_pow`, `derivative_geomVarSeries`, `derivative_prod_geomVarSeries`,
  `nsmul_coeff_succ_shiftedBoundedDyckSeries`, `nsmul_coeff_boundedDyckSeries`,
  `nsmul_coeff_treeSeries`, `nsmul_coeff_treeSeries_two`.
- **Closed-form multivariate enumeration**: `coeff_coeff_prod_geomVarSeries_pow`,
  `mul_card_boundedKDyckPath_eq_sum`, `mul_card_boundedKDyckPath`, `dvd_boundedKDyckPath_numer`,
  `card_boundedKDyckPath`, `card_boundedKDyckPath_by_nodes`, `card_boundedKDyckPath_zero_numDown`,
  `mul_card_kNoncrossingTree`, `card_kNoncrossingTree`, `mul_card_boundedKDyckPath_zero`,
  `card_boundedKDyckPath_zero`, `mul_card_kNoncrossingTree_two`, `card_kNoncrossingTree_two`.

## Source correspondence

- `main.tex` (`arXiv:2403.13937v1`), Section 1 (`lines 228–242`)
  and Section 3 (`lines 496–511`, `lines 573–612`).

## Formalization Notes

- In `main.tex` (`arXiv:2403.13937v1`, Section 1, line 240), the
  displayed specialization for `k = 2` prints `\binom{n-2-j}{j}` instead of `\binom{n-2+j}{j}` when
  extracting `[v^j]` from `(1 - \ell v)^{-(n-1)}` on line 239 (compare the general `k` formula on
  line 508, which prints `\binom{n-2+a_1}{a_1}`). At `n = 3, j = 1`, there is `1` tree
  (`card_kNoncrossingTree_two_three_one`), whereas `\binom{3-2-1}{1} = 0`
  (`sub_two_sub_choose_counterexample`). We prove the sharp formula in
  `mul_card_kNoncrossingTree_two` and `card_kNoncrossingTree_two`.
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2403_13937

/-! ### 1. Composite `(t + 1)`-Tree Bijection for `-t`-Bounded `k`-Dyck Paths -/

/-- Root-slot residue index `k - 1 - j` in `Fin k` assigned to the `j`-th tree component
(`0 ≤ j ≤ t < k`), cycling from `k - 1` down to `k - 1 - t`. -/
def boundedRootSlot {k t : ℕ} (ht : t < k) (j : Fin (t + 1)) : Fin k :=
  ⟨k - 1 - j.1, by omega⟩

/-- Definitional unfolding of `boundedRootSlot`. -/
theorem boundedRootSlot_def {k t : ℕ} (ht : t < k) (j : Fin (t + 1)) :
    boundedRootSlot ht j = ⟨k - 1 - j.1, by omega⟩ := by rfl

/-- Underlying natural number value of `boundedRootSlot ht j`. -/
@[simp] theorem val_boundedRootSlot {k t : ℕ} (ht : t < k) (j : Fin (t + 1)) :
    (boundedRootSlot ht j).1 = k - 1 - j.1 := by rfl

/-- At `j = 0`, `boundedRootSlot` selects the canonical root slot `k - 1`. -/
@[simp] theorem boundedRootSlot_zero {k t : ℕ} (ht : t < k) :
    boundedRootSlot ht 0 = ⟨k - 1, by omega⟩ := by ext; simp

/-- `boundedRootSlot ht` is injective on `Fin (t + 1)`. -/
theorem boundedRootSlot_injective {k t : ℕ} (ht : t < k) :
    Function.Injective (boundedRootSlot ht) := by
  intro i j hij
  have hval := congrArg Fin.val hij
  simp only [val_boundedRootSlot] at hval
  ext; omega

/-- Identification of `boundedRootSlot ht j` with modular subtraction from `k - 1` in `Fin k`. -/
theorem boundedRootSlot_eq_sub {k t : ℕ} [NeZero k] (ht : t < k) (j : Fin (t + 1)) :
    boundedRootSlot ht j =
      ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ - ⟨j.1, Nat.lt_of_lt_of_le j.isLt ht⟩ := by
  rw [eq_sub_iff_add_eq]
  ext
  rw [Fin.val_add, val_boundedRootSlot]
  dsimp only
  rw [Nat.sub_add_cancel (by omega : j.1 ≤ k - 1), Nat.mod_eq_of_lt (by omega)]

/-- The image of `boundedRootSlot ht` is the upper interval `{i : Fin k | k - 1 - t ≤ i.1}`. -/
theorem map_univ_boundedRootSlot {k t : ℕ} (ht : t < k) :
    Finset.univ.map ⟨boundedRootSlot ht, boundedRootSlot_injective ht⟩ =
      Finset.univ.filter (fun i : Fin k ↦ k - 1 - t ≤ i.1) := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
    Finset.mem_filter]
  refine ⟨fun ⟨j, hj⟩ ↦ by subst hj; simp only [val_boundedRootSlot]; omega, fun hi ↦ ?_⟩
  refine ⟨⟨k - 1 - i.1, by omega⟩, ?_⟩
  ext; simp only [val_boundedRootSlot]; omega

/-- Statistic-preserving bijection between `-t`-bounded `k`-Dyck paths (for `t < k`) and
`(t + 1)`-tuples of `k`-non-crossing trees with root slots `k - 1, ..., k - 1 - t`. -/
def boundedDyckTreesEquiv {k t : ℕ} [NeZero k] (ht : t < k) :
    BoundedKDyckPath k t ≃ (Fin (t + 1) → KNoncrossingTree k) :=
  (boundedDyckEquiv ht).trans <|
    Equiv.piCongrRight fun j ↦
      (rotatedWalkEquiv k).symm.trans (relabelTreeEquiv ⟨j.1, Nat.lt_of_lt_of_le j.isLt ht⟩)

/-- Explicit component formula for `boundedDyckTreesEquiv`. -/
@[simp] theorem boundedDyckTreesEquiv_apply {k t : ℕ} [NeZero k] (ht : t < k)
    (p : BoundedKDyckPath k t) (j : Fin (t + 1)) :
    boundedDyckTreesEquiv ht p j =
      relabelTree ⟨j.1, Nat.lt_of_lt_of_le j.isLt ht⟩
        ((rotatedWalkEquiv k).symm (boundedDyckEquiv ht p j)) := by
  simp [boundedDyckTreesEquiv]

/-- The `j`-th tree in `boundedDyckTreesEquiv ht p` has as many edges as the `j`-th `0`-bounded
component path has down-steps. -/
theorem numEdges_boundedDyckTreesEquiv {k t : ℕ} [NeZero k] (ht : t < k)
    (p : BoundedKDyckPath k t) (j : Fin (t + 1)) :
    (boundedDyckTreesEquiv ht p j).numEdges = (boundedDyckEquiv ht p j).numDown := by
  rw [boundedDyckTreesEquiv_apply, numEdges_relabelTree, ← numDown_rotatedWalkEquiv,
    (rotatedWalkEquiv k).apply_symm_apply]

/-- The total number of edges across all `t + 1` trees in `boundedDyckTreesEquiv ht p` equals
`p.numDown`. -/
theorem sum_numEdges_boundedDyckTreesEquiv {k t : ℕ} [NeZero k] (ht : t < k)
    (p : BoundedKDyckPath k t) :
    ∑ j : Fin (t + 1), (boundedDyckTreesEquiv ht p j).numEdges = p.numDown := by
  simp_rw [numEdges_boundedDyckTreesEquiv]
  exact sum_numDown_boundedDyckEquiv ht p

/-- The total number of nodes across all `t + 1` trees in `boundedDyckTreesEquiv ht p` equals
`p.numDown + t + 1`. -/
theorem sum_numNodes_boundedDyckTreesEquiv {k t : ℕ} [NeZero k] (ht : t < k)
    (p : BoundedKDyckPath k t) :
    ∑ j : Fin (t + 1), (boundedDyckTreesEquiv ht p j).numNodes = p.numDown + t + 1 := by
  have hnodes : ∀ j : Fin (t + 1),
      (boundedDyckTreesEquiv ht p j).numNodes = (boundedDyckTreesEquiv ht p j).numEdges + 1 :=
    fun j ↦ (boundedDyckTreesEquiv ht p j).numEdges_add_one.symm
  simp_rw [hnodes, Finset.sum_add_distrib, sum_numEdges_boundedDyckTreesEquiv, Finset.sum_const,
    Finset.card_fin, smul_eq_mul, mul_one, add_assoc]

/-- Edge counts of the `j`-th tree at root slot `boundedRootSlot ht j` match shifted down-step
landing residues of the `j`-th decomposed `0`-bounded path. -/
theorem edgeCountOfTypeAt_boundedDyckTreesEquiv {k t : ℕ} [NeZero k] (ht : t < k)
    (p : BoundedKDyckPath k t) (j : Fin (t + 1)) (r : Fin k) :
    (boundedDyckTreesEquiv ht p j).edgeCountOfTypeAt (boundedRootSlot ht j) r =
      (boundedDyckEquiv ht p j).downCountMod (r + ⟨j.1, Nat.lt_of_lt_of_le j.isLt ht⟩) := by
  rw [boundedRootSlot_eq_sub, boundedDyckTreesEquiv_apply, edgeCountOfType_relabelTree_sub,
    ← downCountMod_rotatedWalkEquiv, (rotatedWalkEquiv k).apply_symm_apply]

/-- Down-step landing residue counts of a `-t`-bounded `k`-Dyck path decompose as the sum of
edge-type counts across the `t + 1` trees of `boundedDyckTreesEquiv ht p` with root slots
`boundedRootSlot ht j`. -/
theorem downCountMod_eq_sum_edgeCountOfTypeAt_boundedDyckTreesEquiv {k t : ℕ} [NeZero k]
    (ht : t < k) (p : BoundedKDyckPath k t) (r : Fin k) :
    p.downCountMod r =
      ∑ j : Fin (t + 1),
        (boundedDyckTreesEquiv ht p j).edgeCountOfTypeAt (boundedRootSlot ht j) r := by
  rw [downCountMod_boundedDyckEquiv ht p r]
  simp_rw [edgeCountOfTypeAt_boundedDyckTreesEquiv]

/-! ### 2. Generating Series of `-t`-Bounded `k`-Dyck Paths -/

/-- Multivariate monomial weight `∏ r, X_r ^ (p.downCountMod r)` of a `-t`-bounded `k`-Dyck path. -/
noncomputable def boundedDyckWeight {k t : ℕ} [NeZero k] (p : BoundedKDyckPath k t) :
    MvPolynomial (Fin k) ℤ :=
  ∏ r : Fin k, MvPolynomial.X r ^ p.downCountMod r

/-- Definitional unfolding of `boundedDyckWeight`. -/
theorem boundedDyckWeight_def {k t : ℕ} [NeZero k] (p : BoundedKDyckPath k t) :
    boundedDyckWeight p = ∏ r : Fin k, MvPolynomial.X r ^ p.downCountMod r := by rfl

/-- Monomial representation of `boundedDyckWeight p`. -/
theorem boundedDyckWeight_eq_monomial {k t : ℕ} [NeZero k] (p : BoundedKDyckPath k t) :
    boundedDyckWeight p =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.downCountMod) 1 := by
  rw [boundedDyckWeight_def]
  have hprod : (∏ r : Fin k, MvPolynomial.X r ^ p.downCountMod r : MvPolynomial (Fin k) ℤ) =
      MvPolynomial.monomial (Finsupp.indicator Finset.univ fun i _ ↦ p.downCountMod i) 1 := by
    simpa using (MvPolynomial.prod_X_pow (R := ℤ) p.downCountMod Finset.univ)
  rw [hprod]
  refine congrArg (fun s ↦ MvPolynomial.monomial s (1 : ℤ)) ?_
  ext r; simp

/-- Multiplicative decomposition of `boundedDyckWeight p` across the `t + 1` trees of
`boundedDyckTreesEquiv ht p`. -/
theorem boundedDyckWeight_eq_prod_treeWeightAt {k t : ℕ} [NeZero k] (ht : t < k)
    (p : BoundedKDyckPath k t) :
    boundedDyckWeight p =
      ∏ j : Fin (t + 1), treeWeightAt k (boundedRootSlot ht j) (boundedDyckTreesEquiv ht p j) := by
  rw [boundedDyckWeight_def]
  simp_rw [downCountMod_eq_sum_edgeCountOfTypeAt_boundedDyckTreesEquiv ht p,
    ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ ↦ (treeWeightAt_def _ _ _).symm

/-- Shifted multivariate generating series `F / z^(t + 1)` of `-t`-bounded `k`-Dyck paths indexed by
down-step count `N = n - t - 1`. -/
noncomputable def shiftedBoundedDyckSeries (k t : ℕ) [NeZero k] : (MvPolynomial (Fin k) ℤ)⟦X⟧ :=
  PowerSeries.mk fun N ↦ ∑ p : { p : BoundedKDyckPath k t // p.numDown = N }, boundedDyckWeight p.1

/-- Definitional unfolding of `shiftedBoundedDyckSeries`. -/
theorem shiftedBoundedDyckSeries_def (k t : ℕ) [NeZero k] :
    shiftedBoundedDyckSeries k t =
      PowerSeries.mk fun N ↦
        ∑ p : { p : BoundedKDyckPath k t // p.numDown = N }, boundedDyckWeight p.1 := by rfl

/-- Coefficient of `z^N` in `shiftedBoundedDyckSeries k t` as a weighted sum over `-t`-bounded
`k`-Dyck paths with `N` down-steps. -/
theorem coeff_shiftedBoundedDyckSeries_eq_sum (k t N : ℕ) [NeZero k] :
    PowerSeries.coeff N (shiftedBoundedDyckSeries k t) =
      ∑ p : { p : BoundedKDyckPath k t // p.numDown = N }, boundedDyckWeight p.1 := by
  rw [shiftedBoundedDyckSeries_def, PowerSeries.coeff_mk]

/-- Multivariate generating series `F = z^(t + 1) * shiftedBoundedDyckSeries k t` of `-t`-bounded
`k`-Dyck paths indexed by total node count `n = N + t + 1` of the `(t + 1)`-tree tuple. -/
noncomputable def boundedDyckSeries (k t : ℕ) [NeZero k] : (MvPolynomial (Fin k) ℤ)⟦X⟧ :=
  PowerSeries.X ^ (t + 1) * shiftedBoundedDyckSeries k t

/-- Definitional unfolding of `boundedDyckSeries`. -/
theorem boundedDyckSeries_def (k t : ℕ) [NeZero k] :
    boundedDyckSeries k t = PowerSeries.X ^ (t + 1) * shiftedBoundedDyckSeries k t := by rfl

/-- Coefficients of `boundedDyckSeries k t` below `z^(t + 1)` vanish. -/
@[simp] theorem coeff_boundedDyckSeries_of_lt {k t n : ℕ} [NeZero k] (hn : n < t + 1) :
    PowerSeries.coeff n (boundedDyckSeries k t) = 0 := by
  rw [boundedDyckSeries_def, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr]; omega

/-- Shifted-index coefficient identity `[z^(N + t + 1)] F = [z^N] (F / z^(t + 1))`. -/
@[simp] theorem coeff_boundedDyckSeries_add (k t N : ℕ) [NeZero k] :
    PowerSeries.coeff (N + (t + 1)) (boundedDyckSeries k t) =
      PowerSeries.coeff N (shiftedBoundedDyckSeries k t) := by
  rw [boundedDyckSeries_def, PowerSeries.coeff_X_pow_mul]

/-- Index-subtraction identity `[z^n] F = [z^(n - t - 1)] (F / z^(t + 1))` for `t + 1 ≤ n`. -/
theorem coeff_boundedDyckSeries_of_le {k t n : ℕ} [NeZero k] (hn : t + 1 ≤ n) :
    PowerSeries.coeff n (boundedDyckSeries k t) =
      PowerSeries.coeff (n - t - 1) (shiftedBoundedDyckSeries k t) := by
  have hsub : n - (t + 1) = n - t - 1 := by omega
  rw [boundedDyckSeries_def, PowerSeries.coeff_X_pow_mul',
    ite_eq_left_iff.mpr (fun h ↦ absurd hn h), hsub]

/-- Classical `Finite` instance on `-t`-bounded `k`-Dyck paths with `N` down-steps and residue
profile `a`. -/
instance instFiniteBoundedKDyckPathNumDownAndMod (k t N : ℕ) [NeZero k] (a : Fin k → ℕ) :
    Finite { p : BoundedKDyckPath k t // p.numDown = N ∧ p.downCountMod = a } :=
  Finite.of_injective
    (fun p ↦ (⟨p.1, p.2.1⟩ : { p : BoundedKDyckPath k t // p.numDown = N }))
    fun _ _ h ↦ Subtype.ext
      (congrArg (Subtype.val : { p : BoundedKDyckPath k t // p.numDown = N } → _) h)

/-- Classical `Fintype` instance on `-t`-bounded `k`-Dyck paths with `N` down-steps and residue
profile `a`. -/
noncomputable instance instFintypeBoundedKDyckPathNumDownAndMod (k t N : ℕ) [NeZero k]
    (a : Fin k → ℕ) :
    Fintype { p : BoundedKDyckPath k t // p.numDown = N ∧ p.downCountMod = a } :=
  Fintype.ofFinite _

private lemma fintype_card_congr_inst {α : Type*} (i₁ i₂ : Fintype α) :
    @Fintype.card α i₁ = @Fintype.card α i₂ := by
  rw [Subsingleton.elim i₁ i₂]

/-- The coefficient of `z^N` and monomial `a` in `shiftedBoundedDyckSeries k t` counts `-t`-bounded
`k`-Dyck paths with `N` down-steps and down-step residue profile `a`. -/
theorem coeff_coeff_shiftedBoundedDyckSeries (k t N : ℕ) [NeZero k] (a : Fin k →₀ ℕ) :
    (PowerSeries.coeff N (shiftedBoundedDyckSeries k t)).coeff a =
      (Fintype.card { p : BoundedKDyckPath k t // p.numDown = N ∧ p.downCountMod = a } : ℤ) := by
  classical
  rw [coeff_shiftedBoundedDyckSeries_eq_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ p : { p : BoundedKDyckPath k t // p.numDown = N },
      (boundedDyckWeight p.1).coeff a = if p.1.downCountMod = a then (1 : ℤ) else 0 := by
    intro p
    rw [boundedDyckWeight_eq_monomial, MvPolynomial.coeff_monomial]
    congr 1
    exact propext ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ by ext r; simpa using congrFun h r⟩
  simp_rw [hterm]
  rw [Finset.sum_boole, Nat.cast_inj, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- For `t + 1 ≤ n`, the coefficient of `z^n` and monomial `a` in `boundedDyckSeries k t` counts
`-t`-bounded `k`-Dyck paths with `n - t - 1` down-steps and residue profile `a`. -/
theorem coeff_coeff_boundedDyckSeries_of_le {k t n : ℕ} [NeZero k] (hn : t + 1 ≤ n)
    (a : Fin k →₀ ℕ) :
    (PowerSeries.coeff n (boundedDyckSeries k t)).coeff a =
      (Fintype.card
        { p : BoundedKDyckPath k t // p.numDown = n - t - 1 ∧ p.downCountMod = a } : ℤ) := by
  rw [coeff_boundedDyckSeries_of_le hn, coeff_coeff_shiftedBoundedDyckSeries]

private lemma subtype_heq_local {α : Type*} {p q : α → Prop} (hpq : p = q) {a b : α}
    (ha : p a) (hb : q b) (hab : a = b) :
    HEq (⟨a, ha⟩ : Subtype p) (⟨b, hb⟩ : Subtype q) := by
  subst hpq hab; rfl

private noncomputable def boundedDyckTreesNumDownEquiv {k t : ℕ} [NeZero k]
    (ht : t < k) (N : ℕ) :
    { p : BoundedKDyckPath k t // p.numDown = N } ≃
      Σ l : (Finset.univ.finsuppAntidiag N : Finset (Fin (t + 1) →₀ ℕ)),
        ∀ j : Fin (t + 1), { T : KNoncrossingTree k // T.numNodes = l.1 j + 1 } where
  toFun p :=
    let l : Fin (t + 1) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun j ↦ (boundedDyckTreesEquiv ht p.1 j).numEdges
    have hl : l ∈ Finset.univ.finsuppAntidiag N := by
      rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.subset_univ _⟩
      have hsum : (∑ j : Fin (t + 1), l j) = N := by
        simp only [l, Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [sum_numEdges_boundedDyckTreesEquiv ht p.1, p.2]
      simpa using hsum
    ⟨⟨l, hl⟩, fun j ↦ ⟨boundedDyckTreesEquiv ht p.1 j, by
      have hlj : l j = (boundedDyckTreesEquiv ht p.1 j).numEdges := by simp [l]
      rw [hlj, (boundedDyckTreesEquiv ht p.1 j).numEdges_add_one]⟩⟩
  invFun x :=
    ⟨(boundedDyckTreesEquiv ht).symm fun j ↦ (x.2 j).1, by
      have happ := (boundedDyckTreesEquiv ht).apply_symm_apply fun j ↦ (x.2 j).1
      rw [← sum_numEdges_boundedDyckTreesEquiv ht, happ]
      have hl : (∑ j : Fin (t + 1), x.1.1 j) = N := by
        simpa using (Finset.mem_finsuppAntidiag.mp x.1.2).1
      have hj : ∀ j : Fin (t + 1), (x.2 j).1.numEdges = x.1.1 j := fun j ↦ by
        have hnodes := (x.2 j).1.numEdges_add_one
        have hspec := (x.2 j).2
        omega
      simp_rw [hj, hl]⟩
  left_inv p := Subtype.ext ((boundedDyckTreesEquiv ht).symm_apply_apply p.1)
  right_inv := by
    rintro ⟨⟨l, hl⟩, g⟩
    dsimp only
    have happ := (boundedDyckTreesEquiv ht).apply_symm_apply fun j ↦ (g j).1
    have hl' : Finsupp.equivFunOnFinite.symm
        (fun j ↦ (boundedDyckTreesEquiv ht
          ((boundedDyckTreesEquiv ht).symm fun r ↦ (g r).1) j).numEdges) = l := by
      ext j
      rw [happ]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      have hnodes := (g j).1.numEdges_add_one
      have hspec : (g j).1.numNodes = l j + 1 := (g j).2
      omega
    refine Sigma.ext (Subtype.ext hl') (Function.hfunext rfl fun i j hij ↦ ?_)
    cases hij
    have hpeq :
        (fun T : KNoncrossingTree k ↦
            T.numNodes =
              (Finsupp.equivFunOnFinite.symm fun r ↦
                (boundedDyckTreesEquiv ht
                  ((boundedDyckTreesEquiv ht).symm fun s ↦ (g s).1) r).numEdges) i + 1) =
          (fun T : KNoncrossingTree k ↦ T.numNodes = l i + 1) := by ext T; rw [hl']
    exact subtype_heq_local hpeq _ _ (congrFun happ i)

/-- Combinatorial product factorization `F / z^(t + 1) = ∏ j, T_{k - 1 - j} / z` for `t < k`. -/
theorem shiftedBoundedDyckSeries_eq_prod {k t : ℕ} [NeZero k] (ht : t < k) :
    shiftedBoundedDyckSeries k t =
      ∏ j : Fin (t + 1), shiftedTreeSeriesAt k (boundedRootSlot ht j) := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_shiftedBoundedDyckSeries_eq_sum, PowerSeries.coeff_prod]
  rw [Fintype.sum_equiv (boundedDyckTreesNumDownEquiv ht N) _
    (fun x ↦ ∏ j : Fin (t + 1), treeWeightAt k (boundedRootSlot ht j) (x.2 j).1)]
  · rw [Fintype.sum_sigma, Finset.sum_coe_sort (Finset.univ.finsuppAntidiag N)
      (fun l ↦ ∑ g : (∀ j : Fin (t + 1), { T : KNoncrossingTree k // T.numNodes = l j + 1 }),
        ∏ j : Fin (t + 1), treeWeightAt k (boundedRootSlot ht j) (g j).1)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [coeff_shiftedTreeSeriesAt_eq_sum, Fintype.prod_sum]
  · intro p
    exact boundedDyckWeight_eq_prod_treeWeightAt ht p.1

/-- Combinatorial product factorization `F = ∏ j, T_{k - 1 - j}` of `boundedDyckSeries k t` for
`t < k`. -/
theorem boundedDyckSeries_eq_prod {k t : ℕ} [NeZero k] (ht : t < k) :
    boundedDyckSeries k t = ∏ j : Fin (t + 1), treeSeriesAt k (boundedRootSlot ht j) := by
  rw [boundedDyckSeries_def, shiftedBoundedDyckSeries_eq_prod ht]
  simp_rw [treeSeriesAt_eq_X_mul_shiftedTreeSeriesAt, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_fin]

/-- At `t = 0`, `shiftedBoundedDyckSeries k 0` coincides with `shiftedTreeSeries k`. -/
@[simp] theorem shiftedBoundedDyckSeries_zero (k : ℕ) [NeZero k] :
    shiftedBoundedDyckSeries k 0 = shiftedTreeSeries k := by
  rw [shiftedBoundedDyckSeries_eq_prod (NeZero.pos k), Fin.prod_univ_one, boundedRootSlot_zero,
    shiftedTreeSeries_def]

/-- At `t = 0`, `boundedDyckSeries k 0` coincides with `treeSeries k`. -/
@[simp] theorem boundedDyckSeries_zero (k : ℕ) [NeZero k] :
    boundedDyckSeries k 0 = treeSeries k := by
  rw [boundedDyckSeries_eq_prod (NeZero.pos k), Fin.prod_univ_one, boundedRootSlot_zero,
    treeSeries_def]

/-! ### 3. Geometric Series Powers, Product Derivative, and Lagrange Inversion -/

/-- Geometric formal power series `(1 - r_i v)⁻¹ = ∑ n, r_i^n v^n` in
`(MvPolynomial (Fin k) ℤ)⟦X⟧`. -/
noncomputable def geomVarSeries (k : ℕ) (i : Fin k) : (MvPolynomial (Fin k) ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ (MvPolynomial.X i) ^ n

/-- Definitional unfolding of `geomVarSeries`. -/
theorem geomVarSeries_def (k : ℕ) (i : Fin k) :
    geomVarSeries k i = PowerSeries.mk fun n ↦ (MvPolynomial.X i) ^ n := by rfl

/-- The `n`-th coefficient of `geomVarSeries k i` is `X_i ^ n`. -/
@[simp] theorem coeff_geomVarSeries (k : ℕ) (i : Fin k) (n : ℕ) :
    PowerSeries.coeff n (geomVarSeries k i) = (MvPolynomial.X i) ^ n := by
  rw [geomVarSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `geomVarSeries k i` is `1`. -/
@[simp] theorem constantCoeff_geomVarSeries (k : ℕ) (i : Fin k) :
    PowerSeries.constantCoeff (geomVarSeries k i) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_geomVarSeries, pow_zero]

/-- Multiplicative inverse identity `geomVarSeries k i * (1 - r_i X) = 1`. -/
theorem geomVarSeries_mul_one_sub (k : ℕ) (i : Fin k) :
    geomVarSeries k i * (1 - PowerSeries.C (MvPolynomial.X i) * PowerSeries.X) = 1 :=
  TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (MvPolynomial.X i)

/-- `butterflyPhi k` is the product of `geomVarSeries k i` over all `i : Fin k`. -/
theorem butterflyPhi_eq_prod_geomVarSeries (k : ℕ) :
    butterflyPhi k = ∏ i : Fin k, geomVarSeries k i := by
  rw [butterflyPhi_def]; simp_rw [geomVarSeries_def]

/-- Substitution representation `T_s / z = (1 - r_s B)⁻¹` via `geomVarSeries`. -/
theorem shiftedTreeSeriesAt_eq_subst_geomVarSeries (k : ℕ) (s : Fin k) :
    shiftedTreeSeriesAt k s = (geomVarSeries k s).subst (butterflySeries k) := by
  rw [geomVarSeries_def, shiftedTreeSeriesAt_eq_subst]

/-- Product substitution representation `F / z^(t + 1) = (∏_{l ≥ k - 1 - t} (1 - r_l v)⁻¹)(B)`
for `t < k`. -/
theorem shiftedBoundedDyckSeries_eq_subst {k t : ℕ} [NeZero k] (ht : t < k) :
    shiftedBoundedDyckSeries k t =
      (∏ l ∈ Finset.univ.filter (fun i : Fin k ↦ k - 1 - t ≤ i.1),
        geomVarSeries k l).subst (butterflySeries k) := by
  have hB : PowerSeries.HasSubst (butterflySeries k) :=
    .of_constantCoeff_zero' (constantCoeff_butterflySeries k)
  rw [shiftedBoundedDyckSeries_eq_prod ht, ← map_univ_boundedRootSlot ht, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [← PowerSeries.coe_substAlgHom hB, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coe_substAlgHom, shiftedTreeSeriesAt_eq_subst_geomVarSeries]

private theorem geomVarSeries_eq_rescale_mk_one (k : ℕ) (i : Fin k) :
    geomVarSeries k i =
      PowerSeries.rescale (MvPolynomial.X i)
        (PowerSeries.mk 1 : (MvPolynomial (Fin k) ℤ)⟦X⟧) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_geomVarSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Pi.one_apply, mul_one]

/-- Negative-binomial power expansion `[v^n] (1 - r_i v)^{-(d + 1)} = \binom{d + n}{n} r_i^n`. -/
theorem coeff_geomVarSeries_pow (k : ℕ) (i : Fin k) (d n : ℕ) :
    PowerSeries.coeff n (geomVarSeries k i ^ (d + 1)) =
      ((d + n).choose n : MvPolynomial (Fin k) ℤ) * (MvPolynomial.X i) ^ n := by
  rw [geomVarSeries_eq_rescale_mk_one, ← map_pow, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Nat.choose_symm_add, mul_comm]

/-- Formal derivative `d / d v (1 - r_i v)⁻¹ = r_i (1 - r_i v)⁻²`. -/
theorem derivative_geomVarSeries (k : ℕ) (i : Fin k) :
    d⁄dX (geomVarSeries k i) = PowerSeries.C (MvPolynomial.X i) * geomVarSeries k i ^ 2 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_derivative, coeff_geomVarSeries, PowerSeries.coeff_C_mul,
    coeff_geomVarSeries_pow k i 1 n, add_comm 1 n, Nat.choose_symm_add, Nat.choose_one_right]
  push_cast; ring

/-- Product differentiation identity
`d / d v ∏_{j ∈ S} (1 - r_j v)⁻¹ = (∏_{j ∈ S} (1 - r_j v)⁻¹) * ∑_{i ∈ S} r_i (1 - r_i v)⁻¹`. -/
theorem derivative_prod_geomVarSeries (k : ℕ) (S : Finset (Fin k)) :
    d⁄dX (∏ j ∈ S, geomVarSeries k j) =
      (∏ j ∈ S, geomVarSeries k j) *
        ∑ i ∈ S, PowerSeries.C (MvPolynomial.X i) * geomVarSeries k i := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Derivation.leibniz, ih, derivative_geomVarSeries, Finset.sum_cons,
      smul_eq_mul, smul_eq_mul]
    ring

/-- Specialization of `derivative_prod_geomVarSeries` to the upper root-slot range
`{i : Fin k | k - 1 - t ≤ i.1}`. -/
theorem derivative_prod_upper_geomVarSeries (k t : ℕ) :
    d⁄dX (∏ j ∈ Finset.univ.filter (fun i : Fin k ↦ k - 1 - t ≤ i.1), geomVarSeries k j) =
      (∏ j ∈ Finset.univ.filter (fun i : Fin k ↦ k - 1 - t ≤ i.1), geomVarSeries k j) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ k - 1 - t ≤ i.1),
          PowerSeries.C (MvPolynomial.X i) * geomVarSeries k i :=
  derivative_prod_geomVarSeries k _

/-- Division-free Lagrange–Bürmann series extraction for `shiftedBoundedDyckSeries k t` at
`N = m + 1` down-steps. -/
theorem nsmul_coeff_succ_shiftedBoundedDyckSeries {k t : ℕ} [NeZero k] (ht : t < k) (m : ℕ) :
    (m + 1) • PowerSeries.coeff (m + 1) (shiftedBoundedDyckSeries k t) =
      PowerSeries.coeff m
        ((∏ h ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < k - 1 - t),
            geomVarSeries k h ^ (m + 1)) *
          (∏ l ∈ Finset.univ.filter (fun i : Fin k ↦ k - 1 - t ≤ i.1),
            geomVarSeries k l ^ (m + 2)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ k - 1 - t ≤ i.1),
            PowerSeries.C (MvPolynomial.X i) * geomVarSeries k i) := by
  let S_up := Finset.univ.filter (fun i : Fin k ↦ k - 1 - t ≤ i.1)
  let S_lo := Finset.univ.filter (fun i : Fin k ↦ i.1 < k - 1 - t)
  have hS_not : Finset.univ.filter (fun i : Fin k ↦ ¬(k - 1 - t ≤ i.1)) = S_lo := by
    ext i; simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hphi_split : butterflyPhi k =
      (∏ h ∈ S_lo, geomVarSeries k h) * (∏ l ∈ S_up, geomVarSeries k l) := by
    rw [butterflyPhi_eq_prod_geomVarSeries,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k ↦ k - 1 - t ≤ i.1),
      hS_not, mul_comm]
  rw [shiftedBoundedDyckSeries_eq_subst ht, butterflySeries_eq_lagrangeSeries k,
    PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries, derivative_prod_geomVarSeries]
  congr 1
  rw [hphi_split, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  have hmul : (∏ l ∈ S_up, geomVarSeries k l) * (∏ l ∈ S_up, geomVarSeries k l ^ (m + 1)) =
      ∏ l ∈ S_up, geomVarSeries k l ^ (m + 2) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ ↦ (pow_succ' _ _).symm
  rw [← hmul]; ring

/-- Node-indexed Lagrange–Bürmann series extraction for `[z^n] boundedDyckSeries k t` when
`t + 2 ≤ n`. -/
theorem nsmul_coeff_boundedDyckSeries {k t n : ℕ} [NeZero k] (ht : t < k) (hn : t + 2 ≤ n) :
    (n - t - 1) • PowerSeries.coeff n (boundedDyckSeries k t) =
      PowerSeries.coeff (n - t - 2)
        ((∏ h ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < k - 1 - t),
            geomVarSeries k h ^ (n - t - 1)) *
          (∏ l ∈ Finset.univ.filter (fun i : Fin k ↦ k - 1 - t ≤ i.1),
            geomVarSeries k l ^ (n - t)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ k - 1 - t ≤ i.1),
            PowerSeries.C (MvPolynomial.X i) * geomVarSeries k i) := by
  rw [coeff_boundedDyckSeries_of_le (by omega), show n - t - 1 = (n - t - 2) + 1 by omega,
    show n - t = (n - t - 2) + 2 by omega]
  exact nsmul_coeff_succ_shiftedBoundedDyckSeries ht (n - t - 2)

/-- Specialization of Lagrange–Bürmann extraction to `treeSeries k` (`t = 0`) for `2 ≤ n`. -/
theorem nsmul_coeff_treeSeries {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    (n - 1) • PowerSeries.coeff n (treeSeries k) =
      PowerSeries.coeff (n - 2)
        ((∏ h ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < k - 1), geomVarSeries k h ^ (n - 1)) *
          PowerSeries.C (MvPolynomial.X ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩) *
          geomVarSeries k ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ ^ (n + 1)) := by
  let rk : Fin k := ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩
  have h := nsmul_coeff_boundedDyckSeries (k := k) (t := 0) (NeZero.pos k) (by omega : 0 + 2 ≤ n)
  rw [boundedDyckSeries_zero] at h; simp only [Nat.sub_zero] at h
  have hS_up : Finset.univ.filter (fun i : Fin k ↦ k - 1 ≤ i.1) = {rk} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hi ↦ Fin.ext (by dsimp [rk]; omega), fun hi ↦ by subst hi; exact le_rfl⟩
  rw [h, hS_up, Finset.prod_singleton, Finset.sum_singleton]
  congr 1
  dsimp [rk]
  rw [pow_succ (geomVarSeries k ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩) n]; ring

/-- Bivariate `k = 2` specialization of Lagrange–Bürmann extraction for `treeSeries 2` when
`2 ≤ n`. -/
theorem nsmul_coeff_treeSeries_two {n : ℕ} (hn : 2 ≤ n) :
    (n - 1) • PowerSeries.coeff n (treeSeries 2) =
      PowerSeries.coeff (n - 2)
        (PowerSeries.C (MvPolynomial.X 1) *
          geomVarSeries 2 0 ^ (n - 1) * geomVarSeries 2 1 ^ (n + 1)) := by
  have h := nsmul_coeff_treeSeries (k := 2) hn
  have hlo : Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 2 - 1) = {0} := by decide
  have hrk : (⟨2 - 1, Nat.sub_lt (NeZero.pos 2) one_pos⟩ : Fin 2) = 1 := rfl
  rw [h, hlo, Finset.prod_singleton, hrk]
  congr 1; ring

/-! ### 4. Closed-Form Multivariate Coefficient and Enumeration Formulas -/

/-- Multivariate negative-binomial coefficient formula for `[v^M r^b] ∏ j, (1 - r_j v)^{-e_j}`
when `1 ≤ e_j` for all `j`. -/
theorem coeff_coeff_prod_geomVarSeries_pow {k : ℕ} (e : Fin k → ℕ) (he : ∀ j, 1 ≤ e j)
    (M : ℕ) (b : Fin k →₀ ℕ) :
    (PowerSeries.coeff M (∏ j : Fin k, geomVarSeries k j ^ e j)).coeff b =
      if (∑ j : Fin k, b j) = M then ∏ j : Fin k, ((e j - 1 + b j).choose (b j) : ℤ) else 0 := by
  classical
  rw [PowerSeries.coeff_prod, MvPolynomial.coeff_sum]
  have hterm : ∀ l : Fin k →₀ ℕ,
      (∏ j : Fin k, PowerSeries.coeff (l j) (geomVarSeries k j ^ e j)).coeff b =
        if l = b then ∏ j : Fin k, ((e j - 1 + l j).choose (l j) : ℤ) else 0 := by
    intro l
    have hpow : ∀ j : Fin k, PowerSeries.coeff (l j) (geomVarSeries k j ^ e j) =
        (((e j - 1 + l j).choose (l j) : ℕ) : MvPolynomial (Fin k) ℤ) *
          MvPolynomial.X j ^ (l j) := by
      intro j
      have hej : e j = (e j - 1) + 1 := (Nat.sub_add_cancel (he j)).symm
      nth_rw 1 [hej]; rw [coeff_geomVarSeries_pow]
    simp_rw [hpow, Finset.prod_mul_distrib]
    have hX : (∏ j : Fin k, MvPolynomial.X j ^ (l j) : MvPolynomial (Fin k) ℤ) =
        MvPolynomial.monomial l 1 := by
      have hp : (∏ j : Fin k, MvPolynomial.X j ^ (l j) : MvPolynomial (Fin k) ℤ) =
          MvPolynomial.monomial (Finsupp.indicator Finset.univ fun i _ ↦ l i) 1 := by
        simpa using (MvPolynomial.prod_X_pow (R := ℤ) (fun i ↦ l i) Finset.univ)
      rw [hp]; refine congrArg (fun s ↦ MvPolynomial.monomial s (1 : ℤ)) ?_; ext j; simp
    have hC : (∏ j : Fin k, (((e j - 1 + l j).choose (l j) : ℕ) : MvPolynomial (Fin k) ℤ)) =
        MvPolynomial.C (∏ j : Fin k, ((e j - 1 + l j).choose (l j) : ℤ)) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ by simp
    rw [hX, hC, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  have hmem : b ∈ Finset.univ.finsuppAntidiag M ↔ (∑ j : Fin k, b j) = M := by
    rw [Finset.mem_finsuppAntidiag]; simp
  by_cases hb : (∑ j : Fin k, b j) = M
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hmem.mpr hb) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hb h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hmem.mp h) hb,
      ite_eq_right_iff.mpr fun h ↦ absurd h hb]

private theorem mul_choose_shift_identity (N c : ℕ) :
    (N + 1) * (N + 1 + c).choose c = (c + 1) * (N + 1 + c).choose (c + 1) := by
  have h1 : (c + 1) * ((N + c) + 1).choose (c + 1) = ((N + c) + 1) * (N + c).choose c := by
    rw [mul_comm, ← Nat.add_one_mul_choose_eq (N + c) c]
  have h2 : (N + 1) * ((c + N) + 1).choose (N + 1) = ((c + N) + 1) * (c + N).choose N := by
    rw [mul_comm, ← Nat.add_one_mul_choose_eq (c + N) N]
  have hsym1 : (N + 1 + c).choose c = ((c + N) + 1).choose (N + 1) := by
    rw [show N + 1 + c = (N + 1) + c by omega, show (c + N) + 1 = (N + 1) + c by omega]
    exact Nat.choose_symm_add.symm
  have hsym2 : (c + N).choose N = (N + c).choose c := by
    rw [add_comm c N]; exact Nat.choose_symm_add
  rw [hsym1, h2, hsym2, show (c + N) + 1 = (N + c) + 1 by omega, ← h1,
    show (N + c) + 1 = N + 1 + c by omega]

/-- If `∑ r, a r ≠ N`, there are no `-t`-bounded `k`-Dyck paths with `N` down-steps and residue
profile `a`. -/
theorem card_boundedKDyckPath_eq_zero_of_sum_ne {k t N : ℕ} [NeZero k] {a : Fin k → ℕ}
    (hne : (∑ r : Fin k, a r) ≠ N) :
    Fintype.card { p : BoundedKDyckPath k t // p.numDown = N ∧ p.downCountMod = a } = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨p, hpN, hpa⟩ ↦ hne ?_⟩
  rw [← hpa, p.sum_downCountMod, hpN]

/-- Base case `N = 0`: the empty path is the unique `-t`-bounded `k`-Dyck path with `0` down-steps,
and its residue profile is `0`. -/
theorem card_boundedKDyckPath_zero_numDown (k t : ℕ) [NeZero k] (a : Fin k → ℕ) :
    Fintype.card { p : BoundedKDyckPath k t // p.numDown = 0 ∧ p.downCountMod = a } =
      if a = 0 then 1 else 0 := by
  have hunique : ∀ p : BoundedKDyckPath k t, p.numDown = 0 → p = BoundedKDyckPath.empty := by
    intro p hp
    exact BoundedKDyckPath.ext (List.eq_nil_of_length_eq_zero (by rw [p.length_eq, hp, mul_zero]))
  split_ifs with ha
  · subst ha
    refine Fintype.card_eq_one_iff.mpr ⟨⟨BoundedKDyckPath.empty, rfl, by ext r; simp⟩, ?_⟩
    rintro ⟨p, hp, _⟩; exact Subtype.ext (hunique p hp)
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨p, hp, hpa⟩ ↦ ha ?_⟩
    rw [← hpa, hunique p hp]; ext r; simp

/-- Intermediate summation-form enumeration identity for `-t`-bounded `k`-Dyck paths with `1 ≤ N`
down-steps and residue profile `a` summing to `N`. -/
theorem mul_card_boundedKDyckPath_eq_sum {k t N : ℕ} [NeZero k] (ht : t < k) (hN : 1 ≤ N)
    {a : Fin k → ℕ} (ha : (∑ r : Fin k, a r) = N) :
    N * Fintype.card { p : BoundedKDyckPath k t // p.numDown = N ∧ p.downCountMod = a } =
      ∑ i ∈ Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1),
        if 1 ≤ a i then
          (∏ h ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < k - 1 - t),
              (N - 1 + a h).choose (a h)) *
            (∏ l ∈ Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1),
              (N + a l).choose (a l - if i = l then 1 else 0))
        else 0 := by
  classical
  let m := N - 1
  have hm : m + 1 = N := Nat.sub_add_cancel hN
  let af : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  have haf_apply : ∀ j : Fin k, af j = a j := fun _ ↦ by simp [af]
  have hlag := congrArg (fun p : MvPolynomial (Fin k) ℤ ↦ p.coeff af)
    (nsmul_coeff_succ_shiftedBoundedDyckSeries ht m)
  have haf_fn : (af : Fin k → ℕ) = a := funext haf_apply
  let S_up := Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1)
  let S_lo := Finset.univ.filter (fun j : Fin k ↦ j.1 < k - 1 - t)
  have hS_not : Finset.univ.filter (fun j : Fin k ↦ ¬(k - 1 - t ≤ j.1)) = S_lo := by
    ext j; simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hrhs_expand :
      (∏ h ∈ S_lo, geomVarSeries k h ^ (m + 1)) * (∏ l ∈ S_up, geomVarSeries k l ^ (m + 2)) *
          ∑ i ∈ S_up, PowerSeries.C (MvPolynomial.X i) * geomVarSeries k i =
        ∑ i ∈ S_up, PowerSeries.C (MvPolynomial.X i) *
          ∏ j : Fin k, geomVarSeries k j ^
            (if k - 1 - t ≤ j.1 then (if i = j then m + 3 else m + 2) else m + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_up : k - 1 - t ≤ i.1 := (Finset.mem_filter.mp hi).2
    have hprod_all :
        (∏ j : Fin k, geomVarSeries k j ^
            (if k - 1 - t ≤ j.1 then (if i = j then m + 3 else m + 2) else m + 1)) =
          (∏ h ∈ S_lo, geomVarSeries k h ^ (m + 1)) *
            ((∏ l ∈ S_up, geomVarSeries k l ^ (m + 2)) * geomVarSeries k i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k ↦ k - 1 - t ≤ j.1),
        hS_not, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun h hh ↦ ?_
        have hh_lt : h.1 < k - 1 - t := (Finset.mem_filter.mp hh).2
        simp [show ¬(k - 1 - t ≤ h.1) by omega]
      · rw [← Finset.prod_erase_mul S_up _ hi, ← Finset.prod_erase_mul S_up _ hi]
        have hrest : ∏ l ∈ S_up.erase i, geomVarSeries k l ^
              (if k - 1 - t ≤ l.1 then (if i = l then m + 3 else m + 2) else m + 1) =
            ∏ l ∈ S_up.erase i, geomVarSeries k l ^ (m + 2) := by
          refine Finset.prod_congr rfl fun l hl ↦ ?_
          have hl_ne : i ≠ l := (Finset.mem_erase.mp hl).1.symm
          have hl_up : k - 1 - t ≤ l.1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl)).2
          simp [hl_up, hl_ne]
        rw [hrest]; simp only [hi_up, ↓reduceIte]
        rw [mul_assoc, ← pow_succ]
    rw [hprod_all]; ring
  change ((m + 1) • PowerSeries.coeff (m + 1) (shiftedBoundedDyckSeries k t)).coeff af =
    (PowerSeries.coeff m ((∏ h ∈ S_lo, geomVarSeries k h ^ (m + 1)) *
      (∏ l ∈ S_up, geomVarSeries k l ^ (m + 2)) *
      ∑ i ∈ S_up, PowerSeries.C (MvPolynomial.X i) * geomVarSeries k i)).coeff af at hlag
  rw [hrhs_expand, MvPolynomial.coeff_smul, coeff_coeff_shiftedBoundedDyckSeries,
    map_sum, MvPolynomial.coeff_sum] at hlag
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul, ← nsmul_eq_mul]
  have hcard_eq :
      Fintype.card { p : BoundedKDyckPath k t // p.numDown = N ∧ p.downCountMod = a } =
        Fintype.card { p : BoundedKDyckPath k t // p.numDown = (m + 1) ∧ p.downCountMod = af } :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ by rw [hm, haf_fn])
  nth_rw 1 [← hm]
  rw [hcard_eq, hlag, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  let e : Fin k → ℕ := fun j ↦
    if k - 1 - t ≤ j.1 then (if i = j then m + 3 else m + 2) else m + 1
  have he_pos : ∀ j, 1 ≤ e j := fun j ↦ by dsimp [e]; split_ifs <;> omega
  rw [PowerSeries.coeff_C_mul, MvPolynomial.coeff_X_mul']
  have hsupp : i ∈ af.support ↔ 1 ≤ a i := by rw [Finsupp.mem_support_iff, haf_apply]; omega
  by_cases hai : 1 ≤ a i
  · let b : Fin k →₀ ℕ := af - Finsupp.single i 1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hsupp.mpr hai) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hai h,
      coeff_coeff_prod_geomVarSeries_pow e he_pos m b]
    have hb_apply : ∀ j : Fin k, b j = a j - if i = j then 1 else 0 := by
      intro j; rw [Finsupp.tsub_apply, haf_apply, Finsupp.single_apply]
    have hb_sum : (∑ j : Fin k, b j) = m := by
      simp_rw [hb_apply]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
      have herase : ∑ j ∈ Finset.univ.erase i, (a j - if i = j then 1 else 0) =
          ∑ j ∈ Finset.univ.erase i, a j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
      have ha_split := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
      rw [ha] at ha_split
      rw [herase]; simp only [↓reduceIte]; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hb_sum h, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k ↦ k - 1 - t ≤ j.1),
      hS_not, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun h hh ↦ ?_
      have hh_lt : h.1 < k - 1 - t := (Finset.mem_filter.mp hh).2
      have hi_up : k - 1 - t ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hne : i ≠ h := fun heq ↦ by subst heq; omega
      rw [hb_apply]
      simp only [e, show ¬(k - 1 - t ≤ h.1) by omega, ↓reduceIte, hne, Nat.sub_zero]
      rw [show m + 1 - 1 = N - 1 by omega]
    · refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hl_up : k - 1 - t ≤ l.1 := (Finset.mem_filter.mp hl).2
      rw [hb_apply]
      by_cases hil : i = l
      · subst hil; simp only [e, hl_up, ↓reduceIte]
        rw [show m + 3 - 1 + (a i - 1) = N + a i by omega]
      · simp only [e, hl_up, hil, ↓reduceIte, Nat.sub_zero]
        rw [show m + 2 - 1 + a l = N + a l by omega]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hsupp.mp h) hai,
      ite_eq_right_iff.mpr fun h ↦ absurd h hai, Nat.cast_zero]

/-- Cleared-denominator closed-form enumeration of `-t`-bounded `k`-Dyck paths with `N ≥ 1`
down-steps and residue profile `a` summing to `N`. -/
theorem mul_card_boundedKDyckPath {k t N : ℕ} [NeZero k] (ht : t < k) (hN : 1 ≤ N)
    {a : Fin k → ℕ} (ha : (∑ r : Fin k, a r) = N) :
    N * (N + 1) *
        Fintype.card { p : BoundedKDyckPath k t // p.numDown = N ∧ p.downCountMod = a } =
      (∑ i ∈ Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1), a i) *
        (∏ h ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < k - 1 - t), (N - 1 + a h).choose (a h)) *
        (∏ l ∈ Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1), (N + a l).choose (a l)) := by
  let S_up := Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1)
  let P_lo := ∏ h ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < k - 1 - t),
    (N - 1 + a h).choose (a h)
  let P_up := ∏ l ∈ S_up, (N + a l).choose (a l)
  calc
    N * (N + 1) * Fintype.card { p : BoundedKDyckPath k t // p.numDown = N ∧ p.downCountMod = a }
      = (N + 1) *
          (N * Fintype.card { p : BoundedKDyckPath k t // p.numDown = N ∧ p.downCountMod = a }) :=
        by ring
    _ = ∑ i ∈ S_up, (N + 1) *
          (if 1 ≤ a i then P_lo * ∏ l ∈ S_up, (N + a l).choose (a l - if i = l then 1 else 0)
           else 0) := by
        rw [mul_card_boundedKDyckPath_eq_sum ht hN ha, Finset.mul_sum]
    _ = ∑ i ∈ S_up, a i * P_lo * P_up := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        by_cases hai : 1 ≤ a i
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hai h]
          have hprod_split :
              ∏ l ∈ S_up, (N + a l).choose (a l - if i = l then 1 else 0) =
                (∏ l ∈ S_up.erase i, (N + a l).choose (a l)) * (N + a i).choose (a i - 1) := by
            rw [← Finset.prod_erase_mul S_up _ hi]
            congr 1
            · exact Finset.prod_congr rfl fun l hl ↦ by simp [(Finset.mem_erase.mp hl).1.symm]
            · simp
          have hup_split : P_up =
              (∏ l ∈ S_up.erase i, (N + a l).choose (a l)) * (N + a i).choose (a i) :=
            (Finset.prod_erase_mul S_up (fun l ↦ (N + a l).choose (a l)) hi).symm
          obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' hai
          have hchoose : (N + 1) * (N + a i).choose (a i - 1) = a i * (N + a i).choose (a i) := by
            rw [hc, Nat.add_sub_cancel, show N + (c + 1) = N + 1 + c by omega]
            exact mul_choose_shift_identity N c
          rw [hprod_split, hup_split]
          calc
            (N + 1) * (P_lo * ((∏ l ∈ S_up.erase i, (N + a l).choose (a l)) *
                (N + a i).choose (a i - 1)))
              = P_lo * (∏ l ∈ S_up.erase i, (N + a l).choose (a l)) *
                  ((N + 1) * (N + a i).choose (a i - 1)) := by ring
            _ = a i * P_lo *
                  ((∏ l ∈ S_up.erase i, (N + a l).choose (a l)) * (N + a i).choose (a i)) := by
                rw [hchoose]; ring
        · simp [show a i = 0 by omega]
    _ = (∑ i ∈ S_up, a i) * P_lo * P_up := by simp_rw [mul_assoc, ← Finset.sum_mul]

/-- Exact divisibility of the closed-form binomial numerator by `N * (N + 1)` for `t < k`, `1 ≤ N`,
and `∑ r, a r = N`. -/
theorem dvd_boundedKDyckPath_numer {k t N : ℕ} [NeZero k] (ht : t < k) (hN : 1 ≤ N)
    {a : Fin k → ℕ} (ha : (∑ r : Fin k, a r) = N) :
    N * (N + 1) ∣
      (∑ i ∈ Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1), a i) *
        (∏ h ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < k - 1 - t), (N - 1 + a h).choose (a h)) *
        (∏ l ∈ Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1), (N + a l).choose (a l)) :=
  ⟨_, (mul_card_boundedKDyckPath ht hN ha).symm⟩

/-- Exact closed-form enumeration of `-t`-bounded `k`-Dyck paths with `N ≥ 1` down-steps and
down-step landing residue profile `a` summing to `N`. -/
theorem card_boundedKDyckPath {k t N : ℕ} [NeZero k] (ht : t < k) (hN : 1 ≤ N)
    {a : Fin k → ℕ} (ha : (∑ r : Fin k, a r) = N) :
    Fintype.card { p : BoundedKDyckPath k t // p.numDown = N ∧ p.downCountMod = a } =
      ((∑ i ∈ Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1), a i) *
        (∏ h ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < k - 1 - t), (N - 1 + a h).choose (a h)) *
        (∏ l ∈ Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1),
          (N + a l).choose (a l))) / (N * (N + 1)) := by
  rw [← mul_card_boundedKDyckPath ht hN ha, Nat.mul_div_cancel_left _ (by positivity)]

/-- Cleared-denominator closed-form enumeration of `-t`-bounded `k`-Dyck paths parameterized by
total tree node count `n` (`N = n - t - 1`, `t + 2 ≤ n`). -/
theorem mul_card_boundedKDyckPath_by_nodes {k t n : ℕ} [NeZero k] (ht : t < k) (hn : t + 2 ≤ n)
    {a : Fin k → ℕ} (ha : (∑ r : Fin k, a r) = n - t - 1) :
    (n - t - 1) * (n - t) *
        Fintype.card { p : BoundedKDyckPath k t // p.numDown = n - t - 1 ∧ p.downCountMod = a } =
      (∑ i ∈ Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1), a i) *
        (∏ h ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < k - 1 - t),
          (n - t - 2 + a h).choose (a h)) *
        (∏ l ∈ Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1),
          (n - t - 1 + a l).choose (a l)) := by
  have h := mul_card_boundedKDyckPath ht (by omega : 1 ≤ n - t - 1) ha
  rwa [show n - t - 1 + 1 = n - t by omega, show n - t - 1 - 1 = n - t - 2 by omega] at h

/-- Closed-form enumeration of `-t`-bounded `k`-Dyck paths parameterized by total tree node count
`n` (`N = n - t - 1`, `t + 2 ≤ n`). -/
theorem card_boundedKDyckPath_by_nodes {k t n : ℕ} [NeZero k] (ht : t < k) (hn : t + 2 ≤ n)
    {a : Fin k → ℕ} (ha : (∑ r : Fin k, a r) = n - t - 1) :
    Fintype.card { p : BoundedKDyckPath k t // p.numDown = n - t - 1 ∧ p.downCountMod = a } =
      ((∑ i ∈ Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1), a i) *
        (∏ h ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < k - 1 - t),
          (n - t - 2 + a h).choose (a h)) *
        (∏ l ∈ Finset.univ.filter (fun j : Fin k ↦ k - 1 - t ≤ j.1),
          (n - t - 1 + a l).choose (a l))) / ((n - t - 1) * (n - t)) := by
  rw [← mul_card_boundedKDyckPath_by_nodes ht hn ha,
    Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) (by omega))]

/-- Cleared-denominator `t = 0` specialization for `0`-bounded `k`-Dyck paths with `n - 1`
down-steps (`2 ≤ n` and `1 ≤ a ⟨k - 1, _⟩`). -/
theorem mul_card_boundedKDyckPath_zero {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {a : Fin k → ℕ} (ha : (∑ r : Fin k, a r) = n - 1)
    (hak : 1 ≤ a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩) :
    (n - 1) * Fintype.card { p : BoundedKDyckPath k 0 // p.numDown = n - 1 ∧ p.downCountMod = a } =
      (∏ h ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < k - 1), (n - 2 + a h).choose (a h)) *
        (n - 1 + a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩).choose
          (a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ - 1) := by
  let rk : Fin k := ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩
  have h := mul_card_boundedKDyckPath_eq_sum (t := 0) (NeZero.pos k) (by omega : 1 ≤ n - 1) ha
  simp only [Nat.sub_zero] at h
  have hS_up : Finset.univ.filter (fun j : Fin k ↦ k - 1 ≤ j.1) = {rk} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ Fin.ext (by dsimp [rk]; omega), fun hj ↦ by subst hj; exact le_rfl⟩
  rw [fintype_card_congr_inst _ (instFintypeBoundedKDyckPathNumDownAndMod k 0 (n - 1) a),
    h, hS_up, Finset.sum_singleton, ite_eq_left_iff.mpr fun hc ↦ absurd hak hc,
    Finset.prod_singleton]
  simp only [show n - 1 - 1 = n - 2 by omega, ↓reduceIte]; rfl

/-- Exact division form of the `t = 0` enumeration formula for `0`-bounded `k`-Dyck paths
(`2 ≤ n` and `1 ≤ a ⟨k - 1, _⟩`). -/
theorem card_boundedKDyckPath_zero {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {a : Fin k → ℕ} (ha : (∑ r : Fin k, a r) = n - 1)
    (hak : 1 ≤ a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩) :
    Fintype.card { p : BoundedKDyckPath k 0 // p.numDown = n - 1 ∧ p.downCountMod = a } =
      ((∏ h ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < k - 1), (n - 2 + a h).choose (a h)) *
        (n - 1 + a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩).choose
          (a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ - 1)) / (n - 1) := by
  rw [← mul_card_boundedKDyckPath_zero hn ha hak, Nat.mul_div_cancel_left _ (by omega)]

/-- When `2 ≤ n` and `a ⟨k - 1, _⟩ = 0`, no `0`-bounded `k`-Dyck path has `n - 1` down-steps and
residue profile `a`. -/
theorem card_boundedKDyckPath_zero_of_last_eq_zero {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {a : Fin k → ℕ} (hak : a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ = 0) :
    Fintype.card { p : BoundedKDyckPath k 0 // p.numDown = n - 1 ∧ p.downCountMod = a } = 0 := by
  rw [fintype_card_congr_inst _ (instFintypeBoundedKDyckPathNumDownAndMod k 0 (n - 1) a)]
  by_cases ha : (∑ r : Fin k, a r) = n - 1
  · let rk : Fin k := ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩
    have h := mul_card_boundedKDyckPath_eq_sum (t := 0) (NeZero.pos k) (by omega : 1 ≤ n - 1) ha
    simp only [Nat.sub_zero] at h
    have hS_up : Finset.univ.filter (fun j : Fin k ↦ k - 1 ≤ j.1) = {rk} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj ↦ Fin.ext (by dsimp [rk]; omega), fun hj ↦ by subst hj; exact le_rfl⟩
    have hnot : ¬(1 ≤ a rk) := by dsimp [rk]; omega
    rw [hS_up, Finset.sum_singleton, ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot] at h
    exact (Nat.mul_eq_zero.mp h).resolve_left (by omega)
  · exact card_boundedKDyckPath_eq_zero_of_sum_ne ha

private theorem card_tree_eq_card_boundedDyckPath_zero {k n : ℕ} [NeZero k] (hn : 1 ≤ n)
    (a : Fin k → ℕ)
    [iT : Fintype { t : KNoncrossingTree k // t.numNodes = n ∧ t.edgeCountOfType = a }]
    [iP : Fintype { p : BoundedKDyckPath k 0 // p.numDown = n - 1 ∧ p.downCountMod = a }] :
    @Fintype.card _ iT = @Fintype.card _ iP := by
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hbij := (card_boundedKDyckPath_zero_eq_card_tree k (n - 1) a).symm
  exact (Fintype.card_congr (Equiv.subtypeEquivRight fun t ↦ by rw [hn1])).trans
    (hbij.trans (fintype_card_congr_inst _ _))

/-- Cleared-denominator closed-form enumeration of `k`-non-crossing trees with `n ≥ 2` nodes and
canonical edge-type profile `a` (`∑ r, a r = n - 1` and `1 ≤ a ⟨k - 1, _⟩`). -/
theorem mul_card_kNoncrossingTree {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {a : Fin k → ℕ} (ha : (∑ r : Fin k, a r) = n - 1)
    (hak : 1 ≤ a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩) :
    (n - 1) * Fintype.card { t : KNoncrossingTree k // t.numNodes = n ∧ t.edgeCountOfType = a } =
      (∏ h ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < k - 1), (n - 2 + a h).choose (a h)) *
        (n - 1 + a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩).choose
          (a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ - 1) := by
  rw [card_tree_eq_card_boundedDyckPath_zero (by omega) a]
  exact mul_card_boundedKDyckPath_zero hn ha hak

/-- Exact closed-form enumeration of `k`-non-crossing trees with `n ≥ 2` nodes and canonical
edge-type profile `a` (`∑ r, a r = n - 1` and `1 ≤ a ⟨k - 1, _⟩`). -/
theorem card_kNoncrossingTree {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {a : Fin k → ℕ} (ha : (∑ r : Fin k, a r) = n - 1)
    (hak : 1 ≤ a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩) :
    Fintype.card { t : KNoncrossingTree k // t.numNodes = n ∧ t.edgeCountOfType = a } =
      ((∏ h ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < k - 1), (n - 2 + a h).choose (a h)) *
        (n - 1 + a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩).choose
          (a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ - 1)) / (n - 1) := by
  rw [card_tree_eq_card_boundedDyckPath_zero (by omega) a]
  exact card_boundedKDyckPath_zero hn ha hak

/-- When `2 ≤ n` and `a ⟨k - 1, _⟩ = 0`, no `k`-non-crossing tree has `n` nodes and canonical
edge-type profile `a`. -/
theorem card_kNoncrossingTree_of_last_eq_zero {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {a : Fin k → ℕ} (hak : a ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ = 0) :
    Fintype.card { t : KNoncrossingTree k // t.numNodes = n ∧ t.edgeCountOfType = a } = 0 := by
  rw [card_tree_eq_card_boundedDyckPath_zero (by omega) a]
  exact card_boundedKDyckPath_zero_of_last_eq_zero hn hak

/-- If `1 ≤ n` and `∑ r, a r ≠ n - 1`, there are no `k`-non-crossing trees with `n` nodes and
canonical edge-type profile `a`. -/
theorem card_kNoncrossingTree_eq_zero_of_sum_ne {k n : ℕ} [NeZero k] (hn : 1 ≤ n)
    {a : Fin k → ℕ} (hne : (∑ r : Fin k, a r) ≠ n - 1) :
    Fintype.card { t : KNoncrossingTree k // t.numNodes = n ∧ t.edgeCountOfType = a } = 0 := by
  rw [card_tree_eq_card_boundedDyckPath_zero hn a,
    fintype_card_congr_inst _ (instFintypeBoundedKDyckPathNumDownAndMod k 0 (n - 1) a)]
  exact card_boundedKDyckPath_eq_zero_of_sum_ne hne

/-- Base case `n = 0`: there are no `k`-non-crossing trees with `0` nodes. -/
@[simp] theorem card_kNoncrossingTree_zero (k : ℕ) [NeZero k] (a : Fin k → ℕ) :
    Fintype.card { t : KNoncrossingTree k // t.numNodes = 0 ∧ t.edgeCountOfType = a } = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨t, ht, _⟩ ↦ by have := t.numNodes_pos; omega⟩

/-- Base case `n = 1`: the single-root tree is the unique `1`-node `k`-non-crossing tree, with
edge-count profile `0`. -/
theorem card_kNoncrossingTree_one (k : ℕ) [NeZero k] (a : Fin k → ℕ) :
    Fintype.card { t : KNoncrossingTree k // t.numNodes = 1 ∧ t.edgeCountOfType = a } =
      if a = 0 then 1 else 0 := by
  rw [card_tree_eq_card_boundedDyckPath_zero le_rfl a, Nat.sub_self,
    fintype_card_congr_inst _ (instFintypeBoundedKDyckPathNumDownAndMod k 0 0 a)]
  exact card_boundedKDyckPath_zero_numDown k 0 a

/-- Cleared-denominator `k = 2` closed-form enumeration of `2`-non-crossing trees with `n ≥ 2`
nodes, `j` left edges (`j ≤ n - 2`), and `n - 1 - j` right edges. -/
theorem mul_card_kNoncrossingTree_two {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2) :
    (n - 1) * Fintype.card
        { t : KNoncrossingTree 2 //
            t.numNodes = n ∧
              t.edgeCountOfType = fun i : Fin 2 ↦ if i = 0 then j else n - 1 - j } =
      (n - 2 + j).choose j * (2 * n - 2 - j).choose (n - 2 - j) := by
  let a : Fin 2 → ℕ := fun i ↦ if i = 0 then j else n - 1 - j
  have ha : (∑ i : Fin 2, a i) = n - 1 := by rw [Fin.sum_univ_two]; dsimp [a]; omega
  have hrk : (⟨2 - 1, Nat.sub_lt (NeZero.pos 2) one_pos⟩ : Fin 2) = 1 := rfl
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hak : 1 ≤ a ⟨2 - 1, Nat.sub_lt (NeZero.pos 2) one_pos⟩ := by
    rw [hrk]; simp only [a, h10, ↓reduceIte]; omega
  have hlo : Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 2 - 1) = {0} := by decide
  rw [mul_card_kNoncrossingTree hn ha hak, hlo, Finset.prod_singleton, hrk]
  simp only [a, ↓reduceIte, h10]
  rw [show n - 1 + (n - 1 - j) = 2 * n - 2 - j by omega, show n - 1 - j - 1 = n - 2 - j by omega]

/-- Exact closed-form enumeration of `2`-non-crossing trees with `n ≥ 2` nodes, `j` left edges
(`j ≤ n - 2`), and `n - 1 - j` right edges. -/
theorem card_kNoncrossingTree_two {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2) :
    Fintype.card
        { t : KNoncrossingTree 2 //
            t.numNodes = n ∧
              t.edgeCountOfType = fun i : Fin 2 ↦ if i = 0 then j else n - 1 - j } =
      ((n - 2 + j).choose j * (2 * n - 2 - j).choose (n - 2 - j)) / (n - 1) := by
  rw [← mul_card_kNoncrossingTree_two hn hj, Nat.mul_div_cancel_left _ (by omega)]

/-- For `2 ≤ n` and `n - 2 < j`, there are no `2`-non-crossing trees with `n` nodes and edge
profile `(j, n - 1 - j)`. -/
theorem card_kNoncrossingTree_two_of_gt {n j : ℕ} (hn : 2 ≤ n) (hj : n - 2 < j) :
    Fintype.card
        { t : KNoncrossingTree 2 //
            t.numNodes = n ∧
              t.edgeCountOfType = fun i : Fin 2 ↦ if i = 0 then j else n - 1 - j } = 0 := by
  have hrk : (⟨2 - 1, Nat.sub_lt (NeZero.pos 2) one_pos⟩ : Fin 2) = 1 := rfl
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hak :
      (fun i : Fin 2 ↦ if i = 0 then j else n - 1 - j)
        ⟨2 - 1, Nat.sub_lt (NeZero.pos 2) one_pos⟩ = 0 := by
    rw [hrk]; simp only [h10, ↓reduceIte]; omega
  exact card_kNoncrossingTree_of_last_eq_zero hn hak

/-! ### 5. Concrete Sanity Checks and Errata Counterexample -/

/-- At `n = 3, j = 1`, there is exactly `1` `2`-non-crossing tree with `3` nodes, `1` left edge,
and `1` right edge. -/
theorem card_kNoncrossingTree_two_three_one :
    Fintype.card { t : KNoncrossingTree 2 // t.numNodes = 3 ∧ t.edgeCountOfType = ![1, 1] } =
      1 := by
  have hprof : (![1, 1] : Fin 2 → ℕ) =
      fun i : Fin 2 ↦ if i = 0 then (1 : ℕ) else 3 - 1 - 1 := by
    ext i; fin_cases i <;> rfl
  have h2 := card_kNoncrossingTree_two (n := 3) (j := 1) (by decide) (by decide)
  exact (@Fintype.card_congr _ _ _ (instFintypeTreeNumNodesAndEdgeCount 2 3 _)
    (Equiv.subtypeEquivRight fun t ↦ by rw [hprof])).trans (h2.trans (by decide))

/-- Counterexample witnessing that replacing `n - 2 + j` by `n - 2 - j` in the first binomial
factor evaluates to `0` rather than the true count `1` at `n = 3, j = 1`. -/
theorem sub_two_sub_choose_counterexample :
    ((3 - 2 - 1).choose 1 * (2 * 3 - 2 - 1).choose (3 - 2 - 1)) / (3 - 1) ≠
      Fintype.card { t : KNoncrossingTree 2 // t.numNodes = 3 ∧ t.edgeCountOfType = ![1, 1] } := by
  rw [card_kNoncrossingTree_two_three_one]
  decide

/-- Non-vacuity check on the parameters `k = 3, t = 0, N = 10, a = ![1, 3, 6]` of
`figThreeDyckPath`: there are `960960` `0`-bounded `3`-Dyck paths with this residue profile. -/
theorem card_figThreeDyckPath_profile :
    Fintype.card { p : BoundedKDyckPath 3 0 // p.numDown = 10 ∧ p.downCountMod = ![1, 3, 6] } =
      960960 := by
  have h10 : (10 : ℕ) = 11 - 1 := rfl
  rw [h10, card_boundedKDyckPath_zero (n := 11) (by decide) (by decide) (by decide)]
  decide

/-- Non-vacuity check on the parameters `k = 2, t = 1, N = 7, a = ![4, 3]` of `figBlahPath`:
there are `4950` `-1`-bounded `2`-Dyck paths with `7` down-steps and this residue profile. -/
theorem card_figBlahPath_profile :
    Fintype.card { p : BoundedKDyckPath 2 1 // p.numDown = 7 ∧ p.downCountMod = ![4, 3] } =
      4950 := by
  rw [card_boundedKDyckPath (t := 1) (N := 7) (by decide) (by decide) (by decide)]
  decide

end Papers.arxiv_2403_13937
