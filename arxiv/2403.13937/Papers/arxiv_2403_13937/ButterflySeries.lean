module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Helmut Prodinger, "k-non-crossing trees and edge statistics modulo k", arXiv:2403.13937v1
(2024-03-20), https://arxiv.org/abs/2403.13937v1. Original paper copyright (c) 2024 Helmut
Prodinger,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Papers.arxiv_2403_13937.Defs

import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Butterfly and k-Non-Crossing Tree Generating Series

Multivariate and uniform-weight formal generating series for `k`-butterflies and
`k`-non-crossing trees over `MvPolynomial (Fin k) ℤ` and `ℤ`, their combinatorial functional
equations, and identification with `PowerSeries.lagrangeSeries`, proved under standard Lean axioms.

## Main declarations

- **Weights and series**: `butterflyWeight`, `treeWeightAt`, `butterflySeries`, `treeSeriesAt`,
  `shiftedTreeSeriesAt`, `treeSeries`, `shiftedTreeSeries`, monomial coefficient cardinalities
  `coeff_coeff_butterflySeries`, `coeff_coeff_treeSeriesAt`, `coeff_coeff_treeSeries`,
  `coeff_coeff_shiftedTreeSeriesAt`, and `coeff_coeff_shiftedTreeSeries`.
- **Functional equations**: `treeSeriesAt_mul_one_sub_eq_X`,
  `shiftedTreeSeriesAt_mul_one_sub_eq_one`, `butterflySeries_eq_X_mul_prod_shiftedTreeSeriesAt`,
  `butterflySeries_mul_prod_eq_X`, `X_pow_sub_one_mul_butterflySeries_eq_prod_treeSeriesAt`.
- **Lagrange inversion identification**: `butterflyPhi`, `butterflyPhi_mul_prod_eq_one`,
  `lagrangeParam_butterflyPhi`, `shiftedTreeSeriesAt_eq_subst`, `butterflySeries_eq_lagrangeSeries`,
  `deriv_lagrangeParam_butterflyPhi_two`.
- **Uniform specialization and errata counterexamples**: `butterflySeriesUniform`,
  `treeSeriesUniform`, `butterflySeriesUniform_mul_one_sub_pow`, `treeSeriesUniform_mul_one_sub`,
  `treeSeriesUniform_pow_eq_X_pow_mul_butterflySeriesUniform`, `treeSeriesUniform_two_sq`,
  `butterflySeriesUniform_two_mul_one_sub_sq`,
  `treeSeriesUniform_pow_ne_X_mul_butterflySeriesUniform`, `treeSeriesUniform_three_pow_ne_X_mul`,
  `X_mul_butterflySeries_ne_prod_treeSeriesAt`, `treeSeries_two_sq_ne_X_mul_butterflySeries`.

## Source correspondence

- `main.tex` (`arXiv:2403.13937v1`), Sections 1 and 3:
  the `k = 2` equations $T = z / (1 - B)$, $B = T^2 / z = z / (1 - B)^2$, the bivariate
  equations $B = z / ((1 - \ell B)(1 - r B))$ and $d z / d v = 1 - 2\ell v - 2 r v + 3\ell r v^2$,
  and the general `k`-variable butterfly equation
  $B = z / \prod_{i=1}^k (1 - r_i B)$ with $T = z / (1 - r_k B)$.

## Formalization Notes

- In `main.tex` (`arXiv:2403.13937v1`, Section 3, line 491), the
  first equality in $B = \frac{T^k}{z} = \frac{z}{(1 - r_1 B)\dots(1 - r_k B)}$ carries over $z$
  instead of $z^{k-1}$ in the denominator from $k = 2$ and writes $T^k$ in place of
  $\prod_{i=1}^k T_i$. Repaired in `X_pow_sub_one_mul_butterflySeries_eq_prod_treeSeriesAt`
  ($z^{k-1} B = \prod_{i=1}^k T_i$) and `treeSeriesUniform_pow_eq_X_pow_mul_butterflySeriesUniform`
  ($T^k = z^{k-1} B$), with genuine-carrier counterexamples in
  `treeSeriesUniform_pow_ne_X_mul_butterflySeriesUniform`, `treeSeriesUniform_three_pow_ne_X_mul`,
  `X_mul_butterflySeries_ne_prod_treeSeriesAt`, and `treeSeries_two_sq_ne_X_mul_butterflySeries`.
-/

@[expose] public section

open scoped PowerSeries

namespace Papers.arxiv_2403_13937

/-! ### 1. Multivariate Combinatorial Generating Series -/

/-- Edge-type monomial weight of a `k`-butterfly `b` in `MvPolynomial (Fin k) ℤ`. -/
noncomputable def butterflyWeight (k : ℕ) (b : KButterfly k) : MvPolynomial (Fin k) ℤ :=
  ∏ j : Fin k, MvPolynomial.X j ^ b.edgeCountOfType j

/-- Definitional unfolding of `butterflyWeight`. -/
theorem butterflyWeight_def (k : ℕ) (b : KButterfly k) :
    butterflyWeight k b = ∏ j : Fin k, MvPolynomial.X j ^ b.edgeCountOfType j := rfl

/-- Edge-type monomial weight of a `k`-non-crossing tree `t` with root edges assigned `rootSlot`. -/
noncomputable def treeWeightAt (k : ℕ) (rootSlot : Fin k) (t : KNoncrossingTree k) :
    MvPolynomial (Fin k) ℤ :=
  ∏ j : Fin k, MvPolynomial.X j ^ t.edgeCountOfTypeAt rootSlot j

/-- Definitional unfolding of `treeWeightAt`. -/
theorem treeWeightAt_def (k : ℕ) (rootSlot : Fin k) (t : KNoncrossingTree k) :
    treeWeightAt k rootSlot t =
      ∏ j : Fin k, MvPolynomial.X j ^ t.edgeCountOfTypeAt rootSlot j := rfl

/-- Monomial representation of `butterflyWeight k b`. -/
theorem butterflyWeight_eq_monomial (k : ℕ) (b : KButterfly k) :
    butterflyWeight k b =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm b.edgeCountOfType) 1 := by
  rw [butterflyWeight_def]
  have hprod :
      (∏ j : Fin k, MvPolynomial.X j ^ b.edgeCountOfType j : MvPolynomial (Fin k) ℤ) =
        MvPolynomial.monomial
          (Finsupp.indicator Finset.univ fun i _ ↦ b.edgeCountOfType i) 1 := by
    simpa using (MvPolynomial.prod_X_pow (R := ℤ) b.edgeCountOfType Finset.univ)
  rw [hprod]
  refine congrArg (fun s ↦ MvPolynomial.monomial s (1 : ℤ)) ?_
  ext j
  simp

/-- Monomial representation of `treeWeightAt k rootSlot t`. -/
theorem treeWeightAt_eq_monomial (k : ℕ) (rootSlot : Fin k) (t : KNoncrossingTree k) :
    treeWeightAt k rootSlot t =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (t.edgeCountOfTypeAt rootSlot)) 1 := by
  rw [treeWeightAt_def]
  have hprod :
      (∏ j : Fin k, MvPolynomial.X j ^ t.edgeCountOfTypeAt rootSlot j : MvPolynomial (Fin k) ℤ) =
        MvPolynomial.monomial
          (Finsupp.indicator Finset.univ fun i _ ↦ t.edgeCountOfTypeAt rootSlot i) 1 := by
    simpa using (MvPolynomial.prod_X_pow (R := ℤ) (t.edgeCountOfTypeAt rootSlot) Finset.univ)
  rw [hprod]
  refine congrArg (fun s ↦ MvPolynomial.monomial s (1 : ℤ)) ?_
  ext j
  simp

/-- Evaluating `butterflyWeight k b` at all `1`s gives `1`. -/
@[simp]
theorem eval_one_butterflyWeight (k : ℕ) (b : KButterfly k) :
    MvPolynomial.eval (fun _ ↦ 1) (butterflyWeight k b) = 1 := by
  rw [butterflyWeight_def, map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp

/-- Evaluating `treeWeightAt k rootSlot t` at all `1`s gives `1`. -/
@[simp]
theorem eval_one_treeWeightAt (k : ℕ) (rootSlot : Fin k) (t : KNoncrossingTree k) :
    MvPolynomial.eval (fun _ ↦ 1) (treeWeightAt k rootSlot t) = 1 := by
  rw [treeWeightAt_def, map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp

/-- The weight of the single-node `k`-non-crossing tree is `1`. -/
@[simp]
theorem treeWeightAt_nil (k : ℕ) (rootSlot : Fin k) :
    treeWeightAt k rootSlot ⟨[]⟩ = 1 := by
  rw [treeWeightAt_def]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp [KNoncrossingTree.edgeCountOfTypeAt_def]

/-- Multiplicative recurrence for `treeWeightAt` when prepending a child `k`-butterfly to the
root. -/
@[simp]
theorem treeWeightAt_cons (k : ℕ) (rootSlot : Fin k) (b : KButterfly k)
    (rest : List (KButterfly k)) :
    treeWeightAt k rootSlot ⟨b :: rest⟩ =
      MvPolynomial.X rootSlot * butterflyWeight k b * treeWeightAt k rootSlot ⟨rest⟩ := by
  rw [treeWeightAt_def, butterflyWeight_def, treeWeightAt_def]
  have hcount : ∀ j : Fin k,
      (KNoncrossingTree.mk (b :: rest)).edgeCountOfTypeAt rootSlot j =
        (if j = rootSlot then 1 else 0) + b.edgeCountOfType j +
          (KNoncrossingTree.mk rest).edgeCountOfTypeAt rootSlot j := by
    intro j
    simp only [KNoncrossingTree.edgeCountOfTypeAt_def, List.length_cons, List.map_cons,
      List.sum_cons]
    split_ifs <;> omega
  simp_rw [hcount, pow_add, Finset.prod_mul_distrib]
  have hroot : (∏ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) ℤ) ^
      (if j = rootSlot then 1 else 0)) = MvPolynomial.X rootSlot := by
    rw [Finset.prod_eq_single rootSlot]
    · simp
    · intro j _ hj; simp [hj]
    · intro hmem; exact absurd (Finset.mem_univ rootSlot) hmem
  rw [hroot]

/-- Decomposition of the butterfly weight of `.node children` over its `k` child lists. -/
theorem butterflyWeight_node (k : ℕ) (children : Fin k → List (KButterfly k)) :
    butterflyWeight k (.node children) =
      ∏ i : Fin k, treeWeightAt k i ⟨children i⟩ := by
  rw [butterflyWeight_def]
  have hcount : ∀ j : Fin k,
      (KButterfly.node children).edgeCountOfType j =
        ∑ i : Fin k, (KNoncrossingTree.mk (children i)).edgeCountOfTypeAt i j := by
    intro j
    rw [KButterfly.edgeCountOfType_node]
    simp_rw [KNoncrossingTree.edgeCountOfTypeAt_def, Finset.sum_add_distrib]
    congr 1
    simp [Finset.sum_ite_eq]
  simp_rw [hcount, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [treeWeightAt_def]

/-- Multivariate formal power series enumerating `k`-butterflies by node count and edge types. -/
noncomputable def butterflySeries (k : ℕ) : (MvPolynomial (Fin k) ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ b : { b : KButterfly k // b.numNodes = n }, butterflyWeight k b.1

/-- Definitional unfolding of `butterflySeries`. -/
theorem butterflySeries_def (k : ℕ) :
    butterflySeries k =
      PowerSeries.mk fun n ↦
        ∑ b : { b : KButterfly k // b.numNodes = n }, butterflyWeight k b.1 := rfl

/-- Multivariate formal power series enumerating `k`-non-crossing trees with root edges in
`rootSlot`. -/
noncomputable def treeSeriesAt (k : ℕ) (rootSlot : Fin k) : (MvPolynomial (Fin k) ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ t : { t : KNoncrossingTree k // t.numNodes = n }, treeWeightAt k rootSlot t.1

/-- Definitional unfolding of `treeSeriesAt`. -/
theorem treeSeriesAt_def (k : ℕ) (rootSlot : Fin k) :
    treeSeriesAt k rootSlot =
      PowerSeries.mk fun n ↦
        ∑ t : { t : KNoncrossingTree k // t.numNodes = n }, treeWeightAt k rootSlot t.1 := rfl

/-- Shifted generating series `treeSeriesAt k rootSlot / X`. -/
noncomputable def shiftedTreeSeriesAt (k : ℕ) (rootSlot : Fin k) : (MvPolynomial (Fin k) ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (treeSeriesAt k rootSlot)

/-- Definitional unfolding of `shiftedTreeSeriesAt`. -/
theorem shiftedTreeSeriesAt_def (k : ℕ) (rootSlot : Fin k) :
    shiftedTreeSeriesAt k rootSlot =
      PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (treeSeriesAt k rootSlot) := rfl

/-- Canonical multivariate generating series of `k`-non-crossing trees (root slot `k - 1`). -/
noncomputable def treeSeries (k : ℕ) [NeZero k] : (MvPolynomial (Fin k) ℤ)⟦X⟧ :=
  treeSeriesAt k ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩

/-- Definitional unfolding of `treeSeries`. -/
theorem treeSeries_def (k : ℕ) [NeZero k] :
    treeSeries k = treeSeriesAt k ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ := rfl

/-- Canonical shifted generating series `treeSeries k / X`. -/
noncomputable def shiftedTreeSeries (k : ℕ) [NeZero k] : (MvPolynomial (Fin k) ℤ)⟦X⟧ :=
  shiftedTreeSeriesAt k ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩

/-- Definitional unfolding of `shiftedTreeSeries`. -/
theorem shiftedTreeSeries_def (k : ℕ) [NeZero k] :
    shiftedTreeSeries k = shiftedTreeSeriesAt k ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ := rfl

/-- Coefficient of `z^n` in `butterflySeries k` as a weighted sum over `n`-node butterflies. -/
theorem coeff_butterflySeries_eq_sum (k n : ℕ) :
    PowerSeries.coeff n (butterflySeries k) =
      ∑ b : { b : KButterfly k // b.numNodes = n }, butterflyWeight k b.1 := by
  rw [butterflySeries_def, PowerSeries.coeff_mk]

/-- Coefficient of `z^n` in `treeSeriesAt k rootSlot` as a weighted sum over `n`-node trees. -/
theorem coeff_treeSeriesAt_eq_sum (k : ℕ) (rootSlot : Fin k) (n : ℕ) :
    PowerSeries.coeff n (treeSeriesAt k rootSlot) =
      ∑ t : { t : KNoncrossingTree k // t.numNodes = n }, treeWeightAt k rootSlot t.1 := by
  rw [treeSeriesAt_def, PowerSeries.coeff_mk]

/-- Coefficient of `z^n` in `shiftedTreeSeriesAt k rootSlot` as the `(n + 1)`-th coefficient of
`treeSeriesAt k rootSlot`. -/
theorem coeff_shiftedTreeSeriesAt (k : ℕ) (rootSlot : Fin k) (n : ℕ) :
    PowerSeries.coeff n (shiftedTreeSeriesAt k rootSlot) =
      PowerSeries.coeff (n + 1) (treeSeriesAt k rootSlot) := by
  rw [shiftedTreeSeriesAt_def, PowerSeries.coeff_mk]

/-- Coefficient of `z^n` in `shiftedTreeSeriesAt k rootSlot` as a weighted sum over
`(n + 1)`-node trees. -/
theorem coeff_shiftedTreeSeriesAt_eq_sum (k : ℕ) (rootSlot : Fin k) (n : ℕ) :
    PowerSeries.coeff n (shiftedTreeSeriesAt k rootSlot) =
      ∑ t : { t : KNoncrossingTree k // t.numNodes = n + 1 }, treeWeightAt k rootSlot t.1 := by
  rw [coeff_shiftedTreeSeriesAt, coeff_treeSeriesAt_eq_sum]

/-- The constant coefficient of `butterflySeries k` is `0`. -/
@[simp]
theorem constantCoeff_butterflySeries (k : ℕ) :
    PowerSeries.constantCoeff (butterflySeries k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_butterflySeries_eq_sum]
  exact Finset.sum_eq_zero fun ⟨b, hb⟩ _ ↦ by have := b.numNodes_pos; omega

/-- The constant coefficient of `treeSeriesAt k rootSlot` is `0`. -/
@[simp]
theorem constantCoeff_treeSeriesAt (k : ℕ) (rootSlot : Fin k) :
    PowerSeries.constantCoeff (treeSeriesAt k rootSlot) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_treeSeriesAt_eq_sum]
  exact Finset.sum_eq_zero fun ⟨t, ht⟩ _ ↦ by have := t.numNodes_pos; omega

/-- The constant coefficient of `treeSeries k` is `0`. -/
@[simp]
theorem constantCoeff_treeSeries (k : ℕ) [NeZero k] :
    PowerSeries.constantCoeff (treeSeries k) = 0 := by
  rw [treeSeries_def, constantCoeff_treeSeriesAt]

private lemma list_sum_numNodes_eq_zero_iff {k : ℕ} (l : List (KButterfly k)) :
    (l.map KButterfly.numNodes).sum = 0 ↔ l = [] := by
  cases l with
  | nil => simp
  | cons b bs =>
    have hpos := b.numNodes_pos
    simp only [List.map_cons, List.sum_cons, reduceCtorEq, iff_false]
    omega

private lemma unique_butterfly_numNodes_one (k : ℕ) :
    ∀ b : { b : KButterfly k // b.numNodes = 1 },
      b = ⟨KButterfly.node fun _ ↦ [], by simp⟩ := by
  rintro ⟨⟨children⟩, hb⟩
  have hsum0 : ∑ i : Fin k, ((children i).map KButterfly.numNodes).sum = 0 := by
    rw [KButterfly.numNodes_node] at hb; omega
  have hzero : ∀ i : Fin k, ((children i).map KButterfly.numNodes).sum = 0 :=
    fun i ↦ Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
  exact Subtype.ext (congrArg KButterfly.node
    (funext fun i ↦ (list_sum_numNodes_eq_zero_iff (children i)).mp (hzero i)))

/-- The coefficient of `z^1` in `butterflySeries k` is `1`. -/
@[simp]
theorem coeff_one_butterflySeries (k : ℕ) :
    PowerSeries.coeff 1 (butterflySeries k) = 1 := by
  rw [coeff_butterflySeries_eq_sum]
  let b₀ : { b : KButterfly k // b.numNodes = 1 } := ⟨KButterfly.node fun _ ↦ [], by simp⟩
  rw [Finset.sum_eq_single b₀]
  · rw [butterflyWeight_def]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp [b₀]
  · intro b _ hb
    exact absurd (unique_butterfly_numNodes_one k b) hb
  · intro hmem
    exact absurd (Finset.mem_univ b₀) hmem

private lemma unique_tree_numNodes_one {k : ℕ} :
    ∀ t : { t : KNoncrossingTree k // t.numNodes = 1 },
      t = ⟨⟨[]⟩, by simp [KNoncrossingTree.numNodes_def]⟩ := by
  rintro ⟨⟨rc⟩, ht⟩
  simp only [KNoncrossingTree.numNodes_def] at ht
  have hzero : (rc.map KButterfly.numNodes).sum = 0 := by omega
  have hnil : rc = [] := (list_sum_numNodes_eq_zero_iff rc).mp hzero
  exact Subtype.ext (KNoncrossingTree.ext hnil)

/-- The coefficient of `z^1` in `treeSeriesAt k rootSlot` is `1`. -/
@[simp]
theorem coeff_one_treeSeriesAt (k : ℕ) (rootSlot : Fin k) :
    PowerSeries.coeff 1 (treeSeriesAt k rootSlot) = 1 := by
  rw [coeff_treeSeriesAt_eq_sum]
  let t₀ : { t : KNoncrossingTree k // t.numNodes = 1 } :=
    ⟨⟨[]⟩, by simp [KNoncrossingTree.numNodes_def]⟩
  rw [Finset.sum_eq_single t₀]
  · simp [t₀]
  · intro t _ ht
    exact absurd (unique_tree_numNodes_one t) ht
  · intro hmem
    exact absurd (Finset.mem_univ t₀) hmem

/-- The constant coefficient of `shiftedTreeSeriesAt k rootSlot` is `1`. -/
@[simp]
theorem constantCoeff_shiftedTreeSeriesAt (k : ℕ) (rootSlot : Fin k) :
    PowerSeries.constantCoeff (shiftedTreeSeriesAt k rootSlot) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, shiftedTreeSeriesAt_def,
    PowerSeries.coeff_mk, coeff_one_treeSeriesAt]

/-- The constant coefficient of `shiftedTreeSeries k` is `1`. -/
@[simp]
theorem constantCoeff_shiftedTreeSeries (k : ℕ) [NeZero k] :
    PowerSeries.constantCoeff (shiftedTreeSeries k) = 1 := by
  rw [shiftedTreeSeries_def, constantCoeff_shiftedTreeSeriesAt]

/-- Relation `treeSeriesAt k rootSlot = X * shiftedTreeSeriesAt k rootSlot`. -/
theorem treeSeriesAt_eq_X_mul_shiftedTreeSeriesAt (k : ℕ) (rootSlot : Fin k) :
    treeSeriesAt k rootSlot = PowerSeries.X * shiftedTreeSeriesAt k rootSlot := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [shiftedTreeSeriesAt_def]

/-- Relation `treeSeries k = X * shiftedTreeSeries k`. -/
theorem treeSeries_eq_X_mul_shiftedTreeSeries (k : ℕ) [NeZero k] :
    treeSeries k = PowerSeries.X * shiftedTreeSeries k := by
  rw [treeSeries_def, shiftedTreeSeries_def, treeSeriesAt_eq_X_mul_shiftedTreeSeriesAt]

/-- Classical `Finite` instance on `k`-butterflies with `n` nodes and edge-count vector `a`. -/
instance instFiniteButterflyNumNodesAndEdgeCount (k n : ℕ) (a : Fin k → ℕ) :
    Finite { b : KButterfly k // b.numNodes = n ∧ b.edgeCountOfType = a } :=
  Finite.of_injective
    (fun b ↦ (⟨b.1, b.2.1⟩ : { b : KButterfly k // b.numNodes = n }))
    fun _ _ h ↦ Subtype.ext
      (congrArg (Subtype.val : { b : KButterfly k // b.numNodes = n } → KButterfly k) h)

/-- Classical `Fintype` instance on `k`-butterflies with `n` nodes and edge-count vector `a`. -/
noncomputable instance instFintypeButterflyNumNodesAndEdgeCount (k n : ℕ) (a : Fin k → ℕ) :
    Fintype { b : KButterfly k // b.numNodes = n ∧ b.edgeCountOfType = a } :=
  Fintype.ofFinite _

/-- Classical `Finite` instance on `k`-non-crossing trees with `n` nodes and edge-count vector `a`
at `rootSlot`. -/
instance instFiniteTreeNumNodesAndEdgeCountAt (k n : ℕ) (rootSlot : Fin k) (a : Fin k → ℕ) :
    Finite { t : KNoncrossingTree k // t.numNodes = n ∧ t.edgeCountOfTypeAt rootSlot = a } :=
  Finite.of_injective
    (fun t ↦ (⟨t.1, t.2.1⟩ : { t : KNoncrossingTree k // t.numNodes = n }))
    fun _ _ h ↦ Subtype.ext
      (congrArg (Subtype.val : { t : KNoncrossingTree k // t.numNodes = n } → _) h)

/-- Classical `Fintype` instance on `k`-non-crossing trees with `n` nodes and edge-count vector
`a` at `rootSlot`. -/
noncomputable instance instFintypeTreeNumNodesAndEdgeCountAt (k n : ℕ) (rootSlot : Fin k)
    (a : Fin k → ℕ) :
    Fintype { t : KNoncrossingTree k // t.numNodes = n ∧ t.edgeCountOfTypeAt rootSlot = a } :=
  Fintype.ofFinite _

/-- Classical `Finite` instance on `k`-non-crossing trees with `n` nodes and canonical edge-count
vector `a`. -/
instance instFiniteTreeNumNodesAndEdgeCount (k n : ℕ) [NeZero k] (a : Fin k → ℕ) :
    Finite { t : KNoncrossingTree k // t.numNodes = n ∧ t.edgeCountOfType = a } :=
  Finite.of_injective
    (fun t ↦ (⟨t.1, t.2.1⟩ : { t : KNoncrossingTree k // t.numNodes = n }))
    fun _ _ h ↦ Subtype.ext
      (congrArg (Subtype.val : { t : KNoncrossingTree k // t.numNodes = n } → _) h)

/-- Classical `Fintype` instance on `k`-non-crossing trees with `n` nodes and canonical
edge-count vector `a`. -/
noncomputable instance instFintypeTreeNumNodesAndEdgeCount (k n : ℕ) [NeZero k] (a : Fin k → ℕ) :
    Fintype { t : KNoncrossingTree k // t.numNodes = n ∧ t.edgeCountOfType = a } :=
  Fintype.ofFinite _

/-- The coefficient of `z^n` and monomial `a` in `butterflySeries k` counts `k`-butterflies with
`n` nodes and edge-count profile `a`. -/
theorem coeff_coeff_butterflySeries (k n : ℕ) (a : Fin k →₀ ℕ) :
    (PowerSeries.coeff n (butterflySeries k)).coeff a =
      (Fintype.card { b : KButterfly k // b.numNodes = n ∧ b.edgeCountOfType = a } : ℤ) := by
  classical
  rw [coeff_butterflySeries_eq_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ b : { b : KButterfly k // b.numNodes = n },
      (butterflyWeight k b.1).coeff a =
        if b.1.edgeCountOfType = a then (1 : ℤ) else 0 := by
    intro b
    rw [butterflyWeight_eq_monomial, MvPolynomial.coeff_monomial]
    congr 1
    exact propext ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ by
      ext j; simpa using congrFun h j⟩
  simp_rw [hterm]
  rw [Finset.sum_boole, Nat.cast_inj, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun b ↦ ⟨b.1.1, b.1.2, b.2⟩
      invFun := fun b ↦ ⟨⟨b.1, b.2.1⟩, b.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The coefficient of `z^n` and monomial `a` in `treeSeriesAt k rootSlot` counts
`k`-non-crossing trees with `n` nodes and edge-count profile `a` (for root slot `rootSlot`). -/
theorem coeff_coeff_treeSeriesAt (k n : ℕ) (rootSlot : Fin k) (a : Fin k →₀ ℕ) :
    (PowerSeries.coeff n (treeSeriesAt k rootSlot)).coeff a =
      (Fintype.card
        { t : KNoncrossingTree k // t.numNodes = n ∧ t.edgeCountOfTypeAt rootSlot = a } : ℤ) := by
  classical
  rw [coeff_treeSeriesAt_eq_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ t : { t : KNoncrossingTree k // t.numNodes = n },
      (treeWeightAt k rootSlot t.1).coeff a =
        if t.1.edgeCountOfTypeAt rootSlot = a then (1 : ℤ) else 0 := by
    intro t
    rw [treeWeightAt_eq_monomial, MvPolynomial.coeff_monomial]
    congr 1
    exact propext ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ by
      ext j; simpa using congrFun h j⟩
  simp_rw [hterm]
  rw [Finset.sum_boole, Nat.cast_inj, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun t ↦ ⟨t.1.1, t.1.2, t.2⟩
      invFun := fun t ↦ ⟨⟨t.1, t.2.1⟩, t.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The coefficient of `z^n` and monomial `a` in `treeSeries k` counts `k`-non-crossing trees
with `n` nodes and canonical edge-count profile `a`. -/
theorem coeff_coeff_treeSeries (k : ℕ) [NeZero k] (n : ℕ) (a : Fin k →₀ ℕ) :
    (PowerSeries.coeff n (treeSeries k)).coeff a =
      (Fintype.card
        { t : KNoncrossingTree k // t.numNodes = n ∧ t.edgeCountOfType = a } : ℤ) := by
  rw [treeSeries_def, coeff_coeff_treeSeriesAt]
  rw [Nat.cast_inj]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun t ↦ by
    simp only [funext_iff, KNoncrossingTree.edgeCountOfType_def])

/-- The coefficient of `z^n` and monomial `a` in `shiftedTreeSeriesAt k rootSlot` counts
`k`-non-crossing trees with `n + 1` nodes and edge-count profile `a` (for root slot
`rootSlot`). -/
theorem coeff_coeff_shiftedTreeSeriesAt (k n : ℕ) (rootSlot : Fin k) (a : Fin k →₀ ℕ) :
    (PowerSeries.coeff n (shiftedTreeSeriesAt k rootSlot)).coeff a =
      (Fintype.card
        { t : KNoncrossingTree k //
            t.numNodes = n + 1 ∧ t.edgeCountOfTypeAt rootSlot = a } : ℤ) := by
  rw [coeff_shiftedTreeSeriesAt, coeff_coeff_treeSeriesAt]

/-- The coefficient of `z^n` and monomial `a` in `shiftedTreeSeries k` counts `k`-non-crossing
trees with `n + 1` nodes and canonical edge-count profile `a`. -/
theorem coeff_coeff_shiftedTreeSeries (k : ℕ) [NeZero k] (n : ℕ) (a : Fin k →₀ ℕ) :
    (PowerSeries.coeff n (shiftedTreeSeries k)).coeff a =
      (Fintype.card
        { t : KNoncrossingTree k // t.numNodes = n + 1 ∧ t.edgeCountOfType = a } : ℤ) := by
  rw [shiftedTreeSeries_def, coeff_coeff_shiftedTreeSeriesAt]
  rw [Nat.cast_inj]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun t ↦ by
    simp only [funext_iff, KNoncrossingTree.edgeCountOfType_def])

/-! ### 2. Combinatorial Functional Equations -/

private lemma subtype_heq {α : Type*} {p q : α → Prop} (hpq : p = q) {a b : α}
    (ha : p a) (hb : q b) (hab : a = b) :
    HEq (⟨a, ha⟩ : Subtype p) (⟨b, hb⟩ : Subtype q) := by
  subst hpq hab; rfl

private lemma prod_subtype_heq {α β : Type*} {p₁ p₂ : α → Prop} {q₁ q₂ : β → Prop}
    (hp : p₁ = p₂) (hq : q₁ = q₂) {a : α} {b : β}
    (ha₁ : p₁ a) (ha₂ : p₂ a) (hb₁ : q₁ b) (hb₂ : q₂ b) :
    HEq ((⟨a, ha₁⟩ : Subtype p₁), (⟨b, hb₁⟩ : Subtype q₁))
      ((⟨a, ha₂⟩ : Subtype p₂), (⟨b, hb₂⟩ : Subtype q₂)) := by
  subst hp hq; rfl

private def treeSplitEquiv (k m : ℕ) :
    { t : KNoncrossingTree k // t.numNodes = m + 2 } ≃
      Σ p : Finset.antidiagonal (m + 2),
        { b : KButterfly k // b.numNodes = p.1.1 } ×
          { t' : KNoncrossingTree k // t'.numNodes = p.1.2 } where
  toFun
    | ⟨⟨[]⟩, ht⟩ =>
      False.elim (by rw [KNoncrossingTree.numNodes_def] at ht; simp at ht)
    | ⟨⟨b :: rest⟩, ht⟩ =>
      let t' : KNoncrossingTree k := ⟨rest⟩
      have hsum : b.numNodes + t'.numNodes = m + 2 := by
        rw [KNoncrossingTree.numNodes_def] at ht
        simp only [List.map_cons, List.sum_cons] at ht
        rw [KNoncrossingTree.numNodes_def]
        dsimp only [t']
        omega
      ⟨⟨(b.numNodes, t'.numNodes), Finset.mem_antidiagonal.mpr hsum⟩,
        ⟨b, rfl⟩, ⟨t', rfl⟩⟩
  invFun x :=
    ⟨⟨x.2.1.1 :: x.2.2.1.rootChildren⟩, by
      have hp := Finset.mem_antidiagonal.mp x.1.2
      rw [KNoncrossingTree.numNodes_def]
      simp only [List.map_cons, List.sum_cons]
      have hb := x.2.1.2
      have ht' := x.2.2.2
      rw [KNoncrossingTree.numNodes_def] at ht'
      omega⟩
  left_inv := by
    rintro ⟨⟨rc⟩, ht⟩
    cases rc with
    | nil =>
      rw [KNoncrossingTree.numNodes_def] at ht
      simp at ht
    | cons b rest =>
      rfl
  right_inv := by
    rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨b, hb⟩, ⟨⟨rest⟩, ht'⟩⟩
    dsimp only at hb ht'
    have hp : (b.numNodes, ({ rootChildren := rest } : KNoncrossingTree k).numNodes) = (i, j) :=
      Prod.ext hb ht'
    refine Sigma.ext (Subtype.ext hp) ?_
    exact prod_subtype_heq
      (congrArg (fun n (x : KButterfly k) ↦ x.numNodes = n) hb)
      (congrArg (fun n (y : KNoncrossingTree k) ↦ y.numNodes = n) ht')
      _ hb _ ht'

/-- Functional equation `T_rootSlot * (1 - r_rootSlot * B) = z` for `k`-non-crossing trees. -/
theorem treeSeriesAt_mul_one_sub_eq_X (k : ℕ) (rootSlot : Fin k) :
    treeSeriesAt k rootSlot *
        (1 - PowerSeries.C (MvPolynomial.X rootSlot) * butterflySeries k) = PowerSeries.X := by
  have heq : treeSeriesAt k rootSlot =
      PowerSeries.X +
        PowerSeries.C (MvPolynomial.X rootSlot) *
          (butterflySeries k * treeSeriesAt k rootSlot) := by
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | _ | m
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · simp [PowerSeries.coeff_one_mul]
    · rw [map_add, PowerSeries.coeff_X, ite_eq_right (by omega), zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, coeff_treeSeriesAt_eq_sum]
      simp_rw [coeff_butterflySeries_eq_sum, coeff_treeSeriesAt_eq_sum,
        Finset.sum_mul, Finset.mul_sum]
      rw [Fintype.sum_equiv (treeSplitEquiv k m) _
        (fun x ↦ MvPolynomial.X rootSlot * butterflyWeight k x.2.1.1 *
          treeWeightAt k rootSlot x.2.2.1)]
      · rw [Fintype.sum_sigma, Finset.sum_coe_sort (Finset.antidiagonal (m + 2))
          (fun p ↦ ∑ x : { b : KButterfly k // b.numNodes = p.1 } ×
              { t' : KNoncrossingTree k // t'.numNodes = p.2 },
            MvPolynomial.X rootSlot * butterflyWeight k x.1.1 *
              treeWeightAt k rootSlot x.2.1)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun t' _ ↦ ?_
        ring
      · rintro ⟨⟨rc⟩, ht⟩
        cases rc with
        | nil =>
          rw [KNoncrossingTree.numNodes_def] at ht
          simp at ht
        | cons b rest =>
          simp [treeSplitEquiv]
  calc
    treeSeriesAt k rootSlot * (1 - PowerSeries.C (MvPolynomial.X rootSlot) * butterflySeries k)
      = treeSeriesAt k rootSlot -
          PowerSeries.C (MvPolynomial.X rootSlot) *
            (butterflySeries k * treeSeriesAt k rootSlot) := by
        ring
    _ = PowerSeries.X := by nth_rw 1 [heq]; ring

/-- Shifted functional equation `(T_rootSlot / z) * (1 - r_rootSlot * B) = 1`. -/
theorem shiftedTreeSeriesAt_mul_one_sub_eq_one (k : ℕ) (rootSlot : Fin k) :
    shiftedTreeSeriesAt k rootSlot *
        (1 - PowerSeries.C (MvPolynomial.X rootSlot) * butterflySeries k) = 1 := by
  apply PowerSeries.X_mul_cancel
  rw [← mul_assoc, ← treeSeriesAt_eq_X_mul_shiftedTreeSeriesAt, mul_one]
  exact treeSeriesAt_mul_one_sub_eq_X k rootSlot

private noncomputable def butterflyChildrenEquiv (k n : ℕ) :
    { b : KButterfly k // b.numNodes = n + 1 } ≃
      Σ l : (Finset.univ.finsuppAntidiag n : Finset (Fin k →₀ ℕ)),
        ∀ i : Fin k, { t : KNoncrossingTree k // t.numNodes = l.1 i + 1 } where
  toFun
    | ⟨.node children, hb⟩ =>
      have hsum : ∑ i : Fin k, ((children i).map KButterfly.numNodes).sum = n := by
        rw [KButterfly.numNodes_node] at hb
        omega
      let l : Fin k →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun i ↦ ((children i).map KButterfly.numNodes).sum
      have hl : l ∈ Finset.univ.finsuppAntidiag n := by
        rw [Finset.mem_finsuppAntidiag]
        refine ⟨?_, Finset.subset_univ _⟩
        simpa [l] using hsum
      ⟨⟨l, hl⟩, fun i ↦ ⟨⟨children i⟩, by
        rw [KNoncrossingTree.numNodes_def]
        have hli : l i = ((children i).map KButterfly.numNodes).sum := by simp [l]
        dsimp only
        omega⟩⟩
  invFun x :=
    ⟨.node fun i ↦ (x.2 i).1.rootChildren, by
      rw [KButterfly.numNodes_node]
      have hl := (Finset.mem_finsuppAntidiag.mp x.1.2).1
      have hi : ∀ i : Fin k, ((x.2 i).1.rootChildren.map KButterfly.numNodes).sum = x.1.1 i := by
        intro i
        have hti := (x.2 i).2
        rw [KNoncrossingTree.numNodes_def] at hti
        omega
      simp_rw [hi, hl, add_comm]⟩
  left_inv := by
    rintro ⟨⟨children⟩, hb⟩
    rfl
  right_inv := by
    rintro ⟨⟨l, hl⟩, f⟩
    dsimp only
    have hl' : Finsupp.equivFunOnFinite.symm
        (fun i ↦ ((f i).1.rootChildren.map KButterfly.numNodes).sum) = l := by
      ext i
      have hti := (f i).2
      rw [KNoncrossingTree.numNodes_def] at hti
      dsimp only at hti
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      omega
    refine Sigma.ext (Subtype.ext hl') (Function.hfunext rfl fun i j hij ↦ ?_)
    cases hij
    have hpeq :
        (fun t : KNoncrossingTree k ↦
            t.numNodes =
              (Finsupp.equivFunOnFinite.symm
                (fun i ↦ ((f i).1.rootChildren.map KButterfly.numNodes).sum)) i + 1) =
          (fun t : KNoncrossingTree k ↦ t.numNodes = l i + 1) := by
      ext t
      rw [hl']
    exact subtype_heq hpeq _ _ (by simp)

private lemma butterflyChildrenEquiv_apply_snd (k n : ℕ)
    (children : Fin k → List (KButterfly k))
    (hb : (KButterfly.node children).numNodes = n + 1) (i : Fin k) :
    ((butterflyChildrenEquiv k n ⟨.node children, hb⟩).2 i).1 = ⟨children i⟩ := rfl

/-- Combinatorial butterfly decomposition `B = z * ∏ i, (T_i / z)`. -/
theorem butterflySeries_eq_X_mul_prod_shiftedTreeSeriesAt (k : ℕ) :
    butterflySeries k = PowerSeries.X * ∏ i : Fin k, shiftedTreeSeriesAt k i := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_butterflySeries_eq_sum, PowerSeries.coeff_prod]
    rw [Fintype.sum_equiv (butterflyChildrenEquiv k n) _
      (fun x ↦ ∏ i : Fin k, treeWeightAt k i (x.2 i).1)]
    · rw [Fintype.sum_sigma, Finset.sum_coe_sort (Finset.univ.finsuppAntidiag n)
        (fun l ↦ ∑ f : (∀ i : Fin k, { t : KNoncrossingTree k // t.numNodes = l i + 1 }),
          ∏ i : Fin k, treeWeightAt k i (f i).1)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp_rw [coeff_shiftedTreeSeriesAt_eq_sum, Fintype.prod_sum]
    · rintro ⟨⟨children⟩, hb⟩
      simp_rw [butterflyChildrenEquiv_apply_snd]
      exact butterflyWeight_node k children

/-- The multivariate butterfly equation `B * ∏ i, (1 - r_i * B) = z`. -/
theorem butterflySeries_mul_prod_eq_X (k : ℕ) :
    butterflySeries k *
        ∏ i : Fin k, (1 - PowerSeries.C (MvPolynomial.X i) * butterflySeries k) =
      PowerSeries.X := by
  nth_rw 1 [butterflySeries_eq_X_mul_prod_shiftedTreeSeriesAt]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [shiftedTreeSeriesAt_mul_one_sub_eq_one, Finset.prod_const_one, mul_one]

/-- Weighted relation `z^(k - 1) * B = ∏ i, T_i` for `0 < k`. -/
theorem X_pow_sub_one_mul_butterflySeries_eq_prod_treeSeriesAt {k : ℕ} (hk : 0 < k) :
    PowerSeries.X ^ (k - 1) * butterflySeries k = ∏ i : Fin k, treeSeriesAt k i := by
  simp_rw [treeSeriesAt_eq_X_mul_shiftedTreeSeriesAt, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_fin]
  have hpow : (PowerSeries.X : (MvPolynomial (Fin k) ℤ)⟦X⟧) ^ k =
      PowerSeries.X ^ (k - 1) * PowerSeries.X := by
    calc
      (PowerSeries.X : (MvPolynomial (Fin k) ℤ)⟦X⟧) ^ k
        = PowerSeries.X ^ ((k - 1) + 1) := congrArg (PowerSeries.X ^ ·) (Nat.sub_add_cancel hk).symm
      _ = PowerSeries.X ^ (k - 1) * PowerSeries.X := pow_succ _ _
  rw [hpow, mul_assoc, ← butterflySeries_eq_X_mul_prod_shiftedTreeSeriesAt]

/-! ### 3. Lagrange Parameter and Identification with `PowerSeries.lagrangeSeries` -/

/-- The Lagrange multiplier series `φ_k(v) = ∏ i, (1 - r_i v)⁻¹ = ∏ i, ∑ n, r_i^n v^n`. -/
noncomputable def butterflyPhi (k : ℕ) : (MvPolynomial (Fin k) ℤ)⟦X⟧ :=
  ∏ i : Fin k, PowerSeries.mk fun n ↦ (MvPolynomial.X i) ^ n

/-- Definitional unfolding of `butterflyPhi`. -/
theorem butterflyPhi_def (k : ℕ) :
    butterflyPhi k = ∏ i : Fin k, PowerSeries.mk fun n ↦ (MvPolynomial.X i) ^ n := rfl

/-- The constant coefficient of `butterflyPhi k` is `1`. -/
@[simp]
theorem constantCoeff_butterflyPhi (k : ℕ) :
    PowerSeries.constantCoeff (butterflyPhi k) = 1 := by
  rw [butterflyPhi_def, map_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp

/-- The constant coefficient of `butterflyPhi k` is a unit. -/
theorem isUnit_constantCoeff_butterflyPhi (k : ℕ) :
    IsUnit (PowerSeries.constantCoeff (butterflyPhi k)) := by
  simp

/-- `butterflyPhi k` is inverse to `∏ i, (1 - r_i * X)`. -/
theorem butterflyPhi_mul_prod_eq_one (k : ℕ) :
    butterflyPhi k * ∏ i : Fin k, (1 - PowerSeries.C (MvPolynomial.X i) * PowerSeries.X) = 1 := by
  rw [butterflyPhi_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (MvPolynomial.X i)

/-- Prodinger's substitution parameter `P_φ(v) = v * ∏ i, (1 - r_i v)`. -/
theorem lagrangeParam_butterflyPhi (k : ℕ) :
    PowerSeries.lagrangeParam (butterflyPhi k) (isUnit_constantCoeff_butterflyPhi k) =
      PowerSeries.X * ∏ i : Fin k, (1 - PowerSeries.C (MvPolynomial.X i) * PowerSeries.X) := by
  have hunit : IsUnit (butterflyPhi k) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_constantCoeff_butterflyPhi k)
  refine hunit.mul_right_cancel ?_
  rw [PowerSeries.lagrangeParam_mul_self, mul_assoc, mul_comm _ (butterflyPhi k),
    butterflyPhi_mul_prod_eq_one, mul_one]

/-- Identification `T_s / z = (1 - r_s v)⁻¹` evaluated at `v = butterflySeries k`. -/
theorem shiftedTreeSeriesAt_eq_subst (k : ℕ) (s : Fin k) :
    shiftedTreeSeriesAt k s =
      (PowerSeries.mk fun n ↦ (MvPolynomial.X s : MvPolynomial (Fin k) ℤ) ^ n).subst
        (butterflySeries k) := by
  have hB : PowerSeries.HasSubst (butterflySeries k) :=
    .of_constantCoeff_zero' (constantCoeff_butterflySeries k)
  let factor : (MvPolynomial (Fin k) ℤ)⟦X⟧ :=
    1 - PowerSeries.C (MvPolynomial.X s) * butterflySeries k
  have hfactor : IsUnit factor := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [factor]
  refine hfactor.mul_right_cancel ?_
  rw [shiftedTreeSeriesAt_mul_one_sub_eq_one]
  have hgeo :=
    TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one
      (MvPolynomial.X s : MvPolynomial (Fin k) ℤ)
  have hsub := congrArg (PowerSeries.substAlgHom hB) hgeo
  rw [map_mul, map_sub, map_one, map_mul] at hsub
  simp_rw [PowerSeries.coe_substAlgHom] at hsub
  rw [PowerSeries.subst_C, PowerSeries.subst_X hB] at hsub
  exact hsub.symm

/-- Identification of the multivariate butterfly series with `PowerSeries.lagrangeSeries`. -/
theorem butterflySeries_eq_lagrangeSeries (k : ℕ) :
    butterflySeries k =
      PowerSeries.lagrangeSeries (butterflyPhi k) (isUnit_constantCoeff_butterflyPhi k) := by
  rw [PowerSeries.eq_lagrangeSeries_iff]
  refine ⟨constantCoeff_butterflySeries k, ?_⟩
  have hB : PowerSeries.HasSubst (butterflySeries k) :=
    .of_constantCoeff_zero' (constantCoeff_butterflySeries k)
  have hphi : (butterflyPhi k).subst (butterflySeries k) =
      ∏ i : Fin k, shiftedTreeSeriesAt k i := by
    rw [butterflyPhi_def, ← PowerSeries.coe_substAlgHom hB, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.coe_substAlgHom, shiftedTreeSeriesAt_eq_subst]
  rw [hphi]
  exact butterflySeries_eq_X_mul_prod_shiftedTreeSeriesAt k

/-- Derivative `d z / d v = 1 - (2ℓ + 2r) v + 3 ℓ r v^2` for `k = 2`. -/
theorem deriv_lagrangeParam_butterflyPhi_two :
    d⁄dX (PowerSeries.lagrangeParam (butterflyPhi 2) (isUnit_constantCoeff_butterflyPhi 2)) =
      1 - PowerSeries.C (2 * MvPolynomial.X 0 + 2 * MvPolynomial.X 1) * PowerSeries.X +
        PowerSeries.C (3 * MvPolynomial.X 0 * MvPolynomial.X 1) * PowerSeries.X ^ 2 := by
  rw [lagrangeParam_butterflyPhi, Fin.prod_univ_two]
  have hexpand :
      (PowerSeries.X : (MvPolynomial (Fin 2) ℤ)⟦X⟧) *
          ((1 - PowerSeries.C (MvPolynomial.X 0) * PowerSeries.X) *
            (1 - PowerSeries.C (MvPolynomial.X 1) * PowerSeries.X)) =
        PowerSeries.X -
          PowerSeries.C (MvPolynomial.X 0 + MvPolynomial.X 1) * PowerSeries.X ^ 2 +
          PowerSeries.C (MvPolynomial.X 0 * MvPolynomial.X 1) * PowerSeries.X ^ 3 := by
    simp only [map_add, map_mul]
    ring
  rw [hexpand]
  simp only [map_add, map_sub, PowerSeries.derivative_X, Derivation.leibniz,
    PowerSeries.derivative_C, add_zero, PowerSeries.derivative_pow, mul_one]
  simp only [map_mul, map_ofNat]
  ring

/-! ### 4. Uniform-Weight Specialization (`ℤ⟦X⟧`) -/

/-- Uniform-weight ordinary generating series of `k`-butterflies in `ℤ⟦X⟧`. -/
noncomputable def butterflySeriesUniform (k : ℕ) : ℤ⟦X⟧ :=
  (butterflySeries k).map (MvPolynomial.eval fun _ ↦ 1)

/-- Definitional unfolding of `butterflySeriesUniform`. -/
theorem butterflySeriesUniform_def (k : ℕ) :
    butterflySeriesUniform k = (butterflySeries k).map (MvPolynomial.eval fun _ ↦ 1) := rfl

/-- Uniform-weight ordinary generating series of `k`-non-crossing trees in `ℤ⟦X⟧`. -/
noncomputable def treeSeriesUniform (k : ℕ) [NeZero k] : ℤ⟦X⟧ :=
  (treeSeries k).map (MvPolynomial.eval fun _ ↦ 1)

/-- Definitional unfolding of `treeSeriesUniform`. -/
theorem treeSeriesUniform_def (k : ℕ) [NeZero k] :
    treeSeriesUniform k = (treeSeries k).map (MvPolynomial.eval fun _ ↦ 1) := rfl

/-- The constant coefficient of `butterflySeriesUniform k` is `0`. -/
@[simp]
theorem constantCoeff_butterflySeriesUniform (k : ℕ) :
    PowerSeries.constantCoeff (butterflySeriesUniform k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, butterflySeriesUniform_def,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_butterflySeries, map_zero]

/-- The constant coefficient of `treeSeriesUniform k` is `0`. -/
@[simp]
theorem constantCoeff_treeSeriesUniform (k : ℕ) [NeZero k] :
    PowerSeries.constantCoeff (treeSeriesUniform k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, treeSeriesUniform_def,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_treeSeries, map_zero]

/-- The `n`-th coefficient of `butterflySeriesUniform k` counts `k`-butterflies with `n` nodes. -/
theorem coeff_butterflySeriesUniform (k n : ℕ) :
    PowerSeries.coeff n (butterflySeriesUniform k) =
      (Fintype.card { b : KButterfly k // b.numNodes = n } : ℤ) := by
  rw [butterflySeriesUniform_def, PowerSeries.coeff_map, coeff_butterflySeries_eq_sum, map_sum]
  simp [Finset.sum_const]

/-- The `n`-th coefficient of `treeSeriesUniform k` counts `k`-non-crossing trees with `n` nodes. -/
theorem coeff_treeSeriesUniform (k : ℕ) [NeZero k] (n : ℕ) :
    PowerSeries.coeff n (treeSeriesUniform k) =
      (Fintype.card { t : KNoncrossingTree k // t.numNodes = n } : ℤ) := by
  rw [treeSeriesUniform_def, treeSeries_def, PowerSeries.coeff_map, coeff_treeSeriesAt_eq_sum,
    map_sum]
  simp [Finset.sum_const]

private lemma map_eval_one_treeSeriesAt (k : ℕ) [NeZero k] (rootSlot : Fin k) :
    (treeSeriesAt k rootSlot).map (MvPolynomial.eval fun _ ↦ 1) = treeSeriesUniform k := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, coeff_treeSeriesAt_eq_sum, map_sum, coeff_treeSeriesUniform]
  simp [Finset.sum_const]

/-- Uniform butterfly equation `B * (1 - B)^k = z`. -/
theorem butterflySeriesUniform_mul_one_sub_pow (k : ℕ) :
    butterflySeriesUniform k * (1 - butterflySeriesUniform k) ^ k = PowerSeries.X := by
  have h := congrArg (PowerSeries.map (MvPolynomial.eval (fun _ : Fin k ↦ (1 : ℤ))))
    (butterflySeries_mul_prod_eq_X k)
  simpa only [map_mul, map_prod, map_sub, map_one, PowerSeries.map_C, MvPolynomial.eval_X,
    one_mul, Finset.prod_const, Finset.card_fin, PowerSeries.map_X,
    ← butterflySeriesUniform_def] using h

/-- Uniform tree-butterfly equation `T * (1 - B) = z`. -/
theorem treeSeriesUniform_mul_one_sub (k : ℕ) [NeZero k] :
    treeSeriesUniform k * (1 - butterflySeriesUniform k) = PowerSeries.X := by
  have h := congrArg (PowerSeries.map (MvPolynomial.eval (fun _ : Fin k ↦ (1 : ℤ))))
    (treeSeriesAt_mul_one_sub_eq_X k ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩)
  simpa only [map_mul, map_sub, map_one, PowerSeries.map_C, MvPolynomial.eval_X, one_mul,
    PowerSeries.map_X, ← treeSeries_def, ← treeSeriesUniform_def,
    ← butterflySeriesUniform_def] using h

/-- Uniform relation `T^k = z^(k - 1) * B` for `k ≥ 1`. -/
theorem treeSeriesUniform_pow_eq_X_pow_mul_butterflySeriesUniform (k : ℕ) [NeZero k] :
    treeSeriesUniform k ^ k = PowerSeries.X ^ (k - 1) * butterflySeriesUniform k := by
  have h := congrArg (PowerSeries.map (MvPolynomial.eval (fun _ : Fin k ↦ (1 : ℤ))))
    (X_pow_sub_one_mul_butterflySeries_eq_prod_treeSeriesAt (NeZero.pos k))
  simp only [map_mul, map_pow, PowerSeries.map_X, map_prod, map_eval_one_treeSeriesAt,
    Finset.prod_const, Finset.card_fin, ← butterflySeriesUniform_def] at h
  exact h.symm

/-- Case `k = 2` of the uniform tree-butterfly relation: `T^2 = z * B`. -/
theorem treeSeriesUniform_two_sq :
    treeSeriesUniform 2 ^ 2 = PowerSeries.X * butterflySeriesUniform 2 := by
  simpa using treeSeriesUniform_pow_eq_X_pow_mul_butterflySeriesUniform 2

/-- Case `k = 2` of the uniform butterfly equation: `B * (1 - B)^2 = z`. -/
theorem butterflySeriesUniform_two_mul_one_sub_sq :
    butterflySeriesUniform 2 * (1 - butterflySeriesUniform 2) ^ 2 = PowerSeries.X :=
  butterflySeriesUniform_mul_one_sub_pow 2

/-! ### 5. Source Statement Discrepancy Counterexamples -/

/-- The coefficient of `z^1` in `butterflySeriesUniform k` is `1`. -/
@[simp]
theorem coeff_one_butterflySeriesUniform (k : ℕ) :
    PowerSeries.coeff 1 (butterflySeriesUniform k) = 1 := by
  rw [butterflySeriesUniform_def, PowerSeries.coeff_map, coeff_one_butterflySeries, map_one]

/-- For every `k ≥ 3`, the uniform tree series satisfies `T^k ≠ z * B` (refuting the unedited
denominator `z` in place of `z^(k - 1)` when merging `k` rooted trees at a single butterfly
root). -/
theorem treeSeriesUniform_pow_ne_X_mul_butterflySeriesUniform {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    treeSeriesUniform k ^ k ≠ PowerSeries.X * butterflySeriesUniform k := by
  intro heq
  rw [treeSeriesUniform_pow_eq_X_pow_mul_butterflySeriesUniform] at heq
  have hk2 : k - 1 = 2 + (k - 3) := by omega
  rw [hk2, pow_add, mul_assoc] at heq
  have hcoeff := congrArg (PowerSeries.coeff 2) heq
  have hlhs :
      PowerSeries.coeff 2
        (PowerSeries.X ^ 2 * (PowerSeries.X ^ (k - 3) * butterflySeriesUniform k)) = 0 := by
    rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_butterflySeriesUniform,
      mul_zero]
  have hrhs : PowerSeries.coeff 2 (PowerSeries.X * butterflySeriesUniform k) = 1 := by
    rw [PowerSeries.coeff_succ_X_mul, coeff_one_butterflySeriesUniform]
  rw [hlhs, hrhs] at hcoeff
  exact zero_ne_one hcoeff

/-- Concrete `k = 3` uniform counterexample: `T^3 ≠ z * B` in `ℤ⟦X⟧` (`[z^2](T^3) = 0 ≠ 1 =
[z^2](z * B)`). -/
theorem treeSeriesUniform_three_pow_ne_X_mul :
    treeSeriesUniform 3 ^ 3 ≠ PowerSeries.X * butterflySeriesUniform 3 :=
  treeSeriesUniform_pow_ne_X_mul_butterflySeriesUniform (by decide)

/-- For every `k ≥ 3`, `z * B ≠ ∏ i, T_i` in `(MvPolynomial (Fin k) ℤ)⟦X⟧`. -/
theorem X_mul_butterflySeries_ne_prod_treeSeriesAt {k : ℕ} (hk : 3 ≤ k) :
    PowerSeries.X * butterflySeries k ≠ ∏ i : Fin k, treeSeriesAt k i := by
  let _ : NeZero k := ⟨by omega⟩
  intro heq
  have hmap :=
    congrArg (PowerSeries.map (MvPolynomial.eval (fun _ : Fin k ↦ (1 : ℤ)))) heq
  simp only [map_mul, PowerSeries.map_X, ← butterflySeriesUniform_def, map_prod,
    map_eval_one_treeSeriesAt, Finset.prod_const, Finset.card_fin] at hmap
  exact treeSeriesUniform_pow_ne_X_mul_butterflySeriesUniform hk hmap.symm

/-- Multivariate `k = 2` counterexample: `(treeSeries 2)^2 ≠ z * butterflySeries 2` in
`(MvPolynomial (Fin 2) ℤ)⟦X⟧`, witnessing that the weighted identity multiplies distinct slot
series `T_0 * T_1` rather than squaring `T_1`. -/
theorem treeSeries_two_sq_ne_X_mul_butterflySeries :
    treeSeries 2 ^ 2 ≠ PowerSeries.X * butterflySeries 2 := by
  intro heq
  let φ : MvPolynomial (Fin 2) ℤ →+* ℤ := MvPolynomial.eval ![1, 0]
  have hT_eq : (treeSeries 2).map φ = PowerSeries.X := by
    have h1 : (⟨2 - 1, Nat.sub_lt (NeZero.pos 2) one_pos⟩ : Fin 2) = 1 := rfl
    rw [treeSeries_def, h1]
    have hT := congrArg (PowerSeries.map φ) (treeSeriesAt_mul_one_sub_eq_X 2 1)
    have hX1 : φ (MvPolynomial.X 1) = 0 := by simp [φ]
    simpa only [map_mul, map_sub, map_one, PowerSeries.map_C, hX1, map_zero,
      zero_mul, sub_zero, mul_one, PowerSeries.map_X] using hT
  have hB_eq : (butterflySeries 2).map φ * (1 - (butterflySeries 2).map φ) = PowerSeries.X := by
    have hB := congrArg (PowerSeries.map φ) (butterflySeries_mul_prod_eq_X 2)
    rw [Fin.prod_univ_two] at hB
    have hX0 : φ (MvPolynomial.X 0) = 1 := by simp [φ]
    have hX1 : φ (MvPolynomial.X 1) = 0 := by simp [φ]
    simpa only [map_mul, map_sub, map_one, PowerSeries.map_C, hX0, hX1, map_one, map_zero,
      one_mul, zero_mul, sub_zero, mul_one, PowerSeries.map_X] using hB
  set Bφ : ℤ⟦X⟧ := (butterflySeries 2).map φ
  have hB0 : PowerSeries.coeff 0 Bφ = 0 := by
    simp [Bφ, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hB1 : PowerSeries.coeff 1 Bφ = 1 := by
    simp [Bφ, coeff_one_butterflySeries]
  have hB2 : PowerSeries.coeff 2 Bφ = 1 := by
    have hc2 := congrArg (PowerSeries.coeff 2) hB_eq
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_X, ite_eq_right_iff.mpr (by decide),
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hc2
    simp only [hB0, hB1, zero_mul, mul_zero, one_mul, zero_add, add_zero] at hc2
    omega
  have hmap := congrArg (fun f ↦ PowerSeries.coeff 3 (f.map φ)) heq
  have hlhs : PowerSeries.coeff 3 ((treeSeries 2 ^ 2).map φ) = 0 := by
    rw [map_pow, hT_eq, sq, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X, ite_eq_right_iff.mpr (by decide)]
  have hrhs : PowerSeries.coeff 3 ((PowerSeries.X * butterflySeries 2).map φ) = 1 := by
    rw [map_mul, PowerSeries.map_X, PowerSeries.coeff_succ_X_mul]
    exact hB2
  rw [hlhs, hrhs] at hmap
  exact zero_ne_one hmap

end Papers.arxiv_2403_13937
