module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import Mathlib.Topology.Instances.Int

import Mathlib.Data.Sym.Card

/-!
# Finite Multisets, the Euler Transform of Graded Sets, and Iterated Euler Transforms

This module formalizes Appendix B (`\label{sn: appx Euler transform}`) of Philip Boalch,
*Counting the fission trees and nonabelian Hodge graphs* (`arXiv:2410.23358v3`), establishing the
multiset foundation of the Euler transform on positively graded sets and its iterated action on a
single weight-$1$ generator:

1. **Finite multisets and stars-and-bars counts**: finite multisets with underlying set in $S$
   modeled as finitely supported multiplicity maps $\mu \colon S \to_0 \mathbb{N}$ of size
   $|\mu| = \sum_{s \in S} \mu(s)$, bridged to `Multiset S` and `Sym S n`, together with the closed
   form $\mathrm{MS}(k, n) = \binom{n + k - 1}{n} = \binom{n + k - 1}{k - 1}$ ($k \ge 1$).
2. **Euler transform of a positively graded set**: for a $\mathbb{Z}_{>0}$-graded family
   $A \colon \mathbb{N}_+ \to \mathrm{Type}\,u$, the total graded weight
   $w(\mu) = \sum_{x \in A} \mu(x)\,w(x)$, the weight-$i$ Euler transform component
   `EulerSet A i`, its finiteness when every $A(j)$ is finite, the bridge to
   `Combinatorics.weightedPartitionCount`, and the fiberwise multiset-product formula over
   weighted decompositions $\sum_{k=1}^i k\,s_k = i$.
3. **Generating series and the Euler product**: the formal power series
   $1 + \sum_{n \ge 1} b(n) X^n$, the negative-binomial identity
   $(1 - X^m)^{-a} = \sum_{n=0}^\infty \mathrm{MS}(a, n) X^{mn}$, and the infinite product
   identity $1 + \sum_{n \ge 1} b(n) X^n = \prod_{m=1}^\infty (1 - X^m)^{-a(m)}$ in
   $\mathbb{Z}\llbracket X \rrbracket$ equipped with `PowerSeries.WithPiTopology`.
4. **Natural singleton inclusion and iterated Euler transforms**: the canonical weight-preserving
   embedding $A(i) \hookrightarrow \mathrm{Euler}(A)(i)$, the iterated Euler transform
   $\mathrm{Euler}^k(A)$, and for the singleton weight-$1$ graded set $A = \{1\}$ the canonical
   identifications $\mathrm{Euler}(A) \simeq \mathbb{N}_+$ and
   $\mathrm{Euler}^2(A)(i) \simeq \mathrm{Partition}(i)$ (with $\mathrm{Euler}^2(A)(i) \setminus
   \mathrm{Euler}(A)(i)$ counting partitions of $i$ into more than one part).

## Main declarations

- `multisetSize`, `multisetOfSizeEquivSym`, `multisetCount`, `instFiniteMultisetOfSize`,
  `multisetCount_eq_choose`, `multisetCount_eq_choose_pred`:
  finite multiset size, bridge to `Multiset`/`Sym`, finiteness, and stars-and-bars formulas.
- `gradedWeight`, `EulerSet`, `gradedCount`, `instFiniteEulerSet`,
  `eulerSetEquivWeightedFinsuppAntidiag`, `card_eulerSet_eq_weightedPartitionCount`:
  graded multiset weight, Euler transform of a graded set, and weighted-partition bridge.
- `eulerSetFiberEquiv`, `card_eulerSet_eq_sum_prod_multisetCount`:
  weight-slice decomposition and multiset-product counting formula for `EulerSet A i`.
- `eulerGeneratingSeries`, `eulerGeneratingSeries_eq_weightedPartitionSeries`,
  `oneSubXPowUnit_inv_pow_eq_expand_multisetCount`,
  `oneSubXPowUnit_inv_pow_eq_tsum_multisetCount`, `hasProd_eulerGeneratingSeries`,
  `eulerGeneratingSeries_eq_tprod`, `one_add_tsum_card_eulerSet_eq_tprod`:
  generating series, negative-binomial series expansion, and infinite Euler product in
  $\mathbb{Z}\llbracket X \rrbracket$.
- `eulerSingle`, `mem_range_eulerSingle_iff`, `card_compl_range_eulerSingle`, `iteratedEulerSet`,
  `instFiniteIteratedEulerSet`, `seedGradedSet`, `instUniqueEulerSetSeedGradedSet`,
  `eulerTotalSeedEquivPNat`, `iteratedEulerSetTwoSeedEquivPartition`,
  `card_iteratedEulerSet_two_seedGradedSet`:
  natural inclusion $A \hookrightarrow \mathrm{Euler}(A)$, iterated Euler transforms, and
  canonical equivalences for $A = \{1\}$.

## Source correspondence

Source file: `counting.tex`, Appendix B
(`\label{sn: appx Euler transform}`, lines 1894–2010):

- Finite multisets and size $|\mu| = \sum_{s \in S} \mu(s)$ (lines 1902–1912):
  `multisetSize`, `multisetSize_def`, `multisetSize_zero`, `multisetSize_single`,
  `multisetSize_add`, `multisetSize_toFinsupp`, `multisetSize_eq_card_toMultiset`,
  `multisetOfSizeEquivSym`.
- Lemma 19 (lines 1914–1941): `multisetCount`, `multisetCount_def`,
  `instFiniteMultisetOfSizeOfFinite`, `instFiniteMultisetOfSize`,
  `natCard_multisetOfSize_eq_multisetCount`, `multisetCount_eq_choose`,
  `multisetCount_eq_choose_pred`, `multisetCount_zero_right`, `multisetCount_zero_left`,
  `multisetCount_one_left`, `multisetCount_one_right`, `multisetCount_five_six`.
- Graded sets and $\mathrm{Euler}(A)$ (lines 1943–1958): `gradedWeight`, `gradedWeight_def`,
  `gradedWeight_zero`, `gradedWeight_single`, `gradedWeight_add`, `EulerSet`, `gradedCount`,
  `gradedCount_def`, `gradedCount_zero`, `gradedCount_pnat`,
  `eulerSetEquivWeightedFinsuppAntidiag`, `instFiniteEulerSet`,
  `card_eulerSet_eq_weightedPartitionCount`.
- Lemma 20 (lines 1959–1973): `eulerSetFiberEquiv`, `card_eulerSet_eq_sum_prod_multisetCount`.
- Proposition 21 and negative-binomial expansion (lines 1976–1985):
  `eulerGeneratingSeries`, `eulerGeneratingSeries_def`, `coeff_eulerGeneratingSeries`,
  `constantCoeff_eulerGeneratingSeries`, `eulerGeneratingSeries_eq_weightedPartitionSeries`,
  `mk_one_pow_eq_mk_multisetCount`, `oneSubXPowUnit_inv_pow_eq_expand_multisetCount`,
  `hasSum_oneSubXPowUnit_inv_pow_multisetCount`, `oneSubXPowUnit_inv_pow_eq_tsum_multisetCount`,
  `hasProd_eulerGeneratingSeries`, `eulerGeneratingSeries_eq_tprod`,
  `eulerGeneratingSeries_eq_one_add_tsum`, `one_add_tsum_card_eulerSet_eq_tprod`.
- Singleton inclusion and iterated Euler transforms on $A = \{1\}$ (lines 1987–2010):
  `eulerSingle`, `mem_range_eulerSingle_iff`, `card_compl_range_eulerSingle`, `iteratedEulerSet`,
  `iteratedEulerSet_zero`, `iteratedEulerSet_succ_apply`, `instFiniteIteratedEulerSet`,
  `card_iteratedEulerSet_succ`, `seedGradedSet`, `instFiniteSeedGradedSet`,
  `instUniqueEulerSetSeedGradedSet`, `card_eulerSet_seedGradedSet`, `eulerTotalSeedEquivPNat`,
  `iteratedEulerSetTwoSeedEquivPartition`, `card_iteratedEulerSet_two_seedGradedSet`,
  `iteratedEulerSetTwoSeedEquivPartition_eulerSingle`,
  `card_compl_range_eulerSingle_eulerSet_seedGradedSet`.
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

open Combinatorics
open scoped Finset PowerSeries PowerSeries.WithPiTopology

universe u

/-! ### Finite multisets and their sizes -/

/-- The **size** $|\mu| = \sum_{s \in S} \mu(s)$ of a finite multiset represented by its finitely
supported multiplicity map $\mu \colon S \to_0 \mathbb{N}$. -/
def multisetSize {S : Type*} (μ : S →₀ ℕ) : ℕ := μ.sum fun _ m ↦ m
/-- Definitional unfolding of `multisetSize`. -/
theorem multisetSize_def {S : Type*} (μ : S →₀ ℕ) : multisetSize μ = μ.sum fun _ m ↦ m := rfl
/-- Support-sum representation of `multisetSize`. -/
theorem multisetSize_eq_sum_support {S : Type*} (μ : S →₀ ℕ) :
    multisetSize μ = ∑ s ∈ μ.support, μ s := rfl
/-- The empty multiset `0` has size `0`. -/
@[simp, grind =] theorem multisetSize_zero {S : Type*} : multisetSize (0 : S →₀ ℕ) = 0 :=
  Finsupp.sum_zero_index
/-- A single-element multiset `Finsupp.single s m` of multiplicity `m` has size `m`. -/
@[simp, grind =] theorem multisetSize_single {S : Type*} (s : S) (m : ℕ) :
    multisetSize (Finsupp.single s m) = m :=
  Finsupp.sum_single_index rfl
/-- Additivity of `multisetSize` under pointwise addition of multiplicity maps. -/
@[simp, grind =] theorem multisetSize_add {S : Type*} (μ ν : S →₀ ℕ) :
    multisetSize (μ + ν) = multisetSize μ + multisetSize ν :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- A finite multiset has size `0` if and only if its multiplicity map is identically `0`. -/
@[simp, grind =] theorem multisetSize_eq_zero {S : Type*} {μ : S →₀ ℕ} :
    multisetSize μ = 0 ↔ μ = 0 := by
  rw [multisetSize_eq_sum_support, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext s
  by_cases hs : s ∈ μ.support
  · exact h s hs
  · exact Finsupp.notMem_support_iff.mp hs

/-- Pushing a multiplicity map forward along an embedding preserves `multisetSize`. -/
@[simp, grind =] theorem multisetSize_embDomain {S T : Type*} (f : S ↪ T) (μ : S →₀ ℕ) :
    multisetSize (μ.embDomain f) = multisetSize μ :=
  Finsupp.sum_embDomain
/-- Pushing a multiplicity map forward along an equivalence preserves `multisetSize`. -/
@[simp, grind =] theorem multisetSize_equivMapDomain {S T : Type*} (e : S ≃ T) (μ : S →₀ ℕ) :
    multisetSize (μ.equivMapDomain e) = multisetSize μ :=
  Finsupp.sum_equivMapDomain e μ fun _ m ↦ m
/-- On a `Fintype`, `multisetSize μ` sums `μ s` over all `s : S`. -/
theorem multisetSize_eq_sum_fintype {S : Type*} [Fintype S] (μ : S →₀ ℕ) :
    multisetSize μ = ∑ s : S, μ s :=
  Finsupp.sum_fintype μ _ fun _ ↦ rfl
/-- Converting `s : Multiset S` to `S →₀ ℕ` via `Multiset.toFinsupp` carries `Multiset.card` to
`multisetSize`. -/
@[simp, grind =] theorem multisetSize_toFinsupp {S : Type*} [DecidableEq S] (s : Multiset S) :
    multisetSize s.toFinsupp = Multiset.card s :=
  Multiset.toFinsupp_sum_eq s
/-- For every finitely supported multiplicity map `μ : S →₀ ℕ`, `multisetSize μ` agrees with the
cardinality of `μ.toMultiset`. -/
theorem multisetSize_eq_card_toMultiset {S : Type*} (μ : S →₀ ℕ) :
    multisetSize μ = Multiset.card μ.toMultiset :=
  (Finsupp.card_toMultiset μ).symm

/-- Canonical equivalence between finitely supported multiplicity maps `μ : S →₀ ℕ` of size `n`
and `n`-element multisets `Sym S n` (`{s : Multiset S // Multiset.card s = n}`). -/
noncomputable def multisetOfSizeEquivSym (S : Type*) (n : ℕ) :
    {μ : S →₀ ℕ // multisetSize μ = n} ≃ Sym S n where
  toFun μ := ⟨μ.1.toMultiset, (multisetSize_eq_card_toMultiset μ.1).symm.trans μ.2⟩
  invFun s := by
    classical
    exact ⟨(s : Multiset S).toFinsupp, (multisetSize_toFinsupp (s : Multiset S)).trans s.2⟩
  left_inv μ := by classical ext1; exact Finsupp.toMultiset_toFinsupp μ.1
  right_inv s := by classical ext1; exact Multiset.toFinsupp_toMultiset (s : Multiset S)

/-- Forward evaluation of `multisetOfSizeEquivSym` on the underlying `Multiset S`. -/
@[simp] theorem coe_multisetOfSizeEquivSym_apply {S : Type*} {n : ℕ}
    (μ : {μ : S →₀ ℕ // multisetSize μ = n}) :
    ((multisetOfSizeEquivSym S n μ : Sym S n) : Multiset S) = μ.1.toMultiset := rfl
/-- Inverse evaluation of `multisetOfSizeEquivSym` at an element `a : S` when
`[DecidableEq S]` is available. -/
@[simp] theorem val_multisetOfSizeEquivSym_symm_apply {S : Type*} [DecidableEq S] {n : ℕ}
    (s : Sym S n) (a : S) :
    ((multisetOfSizeEquivSym S n).symm s).1 a = (s : Multiset S).count a := by
  have h := congrArg (fun m : Multiset S ↦ m.count a)
    (congrArg Sym.toMultiset ((multisetOfSizeEquivSym S n).apply_symm_apply s))
  rwa [coe_multisetOfSizeEquivSym_apply, Finsupp.count_toMultiset] at h

/-! ### Stars-and-bars multiset counts $\mathrm{MS}(k, n)$ -/

/-- Over any finite ground type `S`, the type of multiplicity maps `μ : S →₀ ℕ` of fixed size `n`
is finite. -/
instance instFiniteMultisetOfSizeOfFinite {S : Type*} [Finite S] (n : ℕ) :
    Finite {μ : S →₀ ℕ // multisetSize μ = n} := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  exact Finite.of_equiv (Sym S n) (multisetOfSizeEquivSym S n).symm
/-- Finiteness of `{μ : Fin k →₀ ℕ // multisetSize μ = n}`, ensuring `Nat.card` in
`multisetCount` never evaluates on an infinite type. -/
instance instFiniteMultisetOfSize (k n : ℕ) :
    Finite {μ : Fin k →₀ ℕ // multisetSize μ = n} := inferInstance
/-- The **multiset count** $\mathrm{MS}(k, n)$: the number of multisets of size $n$ with
underlying set contained in a $k$-element set (`Fin k`). -/
noncomputable def multisetCount (k n : ℕ) : ℕ :=
  Nat.card {μ : Fin k →₀ ℕ // multisetSize μ = n}
/-- Definitional unfolding of `multisetCount`. -/
theorem multisetCount_def (k n : ℕ) :
    multisetCount k n = Nat.card {μ : Fin k →₀ ℕ // multisetSize μ = n} := rfl
/-- For any finite type `S`, the number of multisets on `S` of size `n` equals
`multisetCount (Nat.card S) n`. -/
theorem natCard_multisetOfSize_eq_multisetCount (S : Type*) [Finite S] (n : ℕ) :
    Nat.card {μ : S →₀ ℕ // multisetSize μ = n} = multisetCount (Nat.card S) n := by
  let _ : Fintype S := Fintype.ofFinite S
  have e : S ≃ Fin (Nat.card S) :=
    (Fintype.equivFin S).trans (finCongr Nat.card_eq_fintype_card.symm)
  rw [multisetCount_def]
  exact Nat.card_congr ((Finsupp.equivCongrLeft e).subtypeEquiv fun μ ↦ by simp)
/-- **Stars-and-bars formula (first form)**: for all $k, n \in \mathbb{N}$ (including $k = 0$),
$\mathrm{MS}(k, n) = \binom{n + k - 1}{n}$. -/
theorem multisetCount_eq_choose (k n : ℕ) :
    multisetCount k n = (n + k - 1).choose n := by
  rw [multisetCount_def, Nat.card_congr (multisetOfSizeEquivSym (Fin k) n),
    Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin, add_comm k n]
/-- **Stars-and-bars formula (second form)**: for all $k \ge 1$ and $n \in \mathbb{N}$,
$\mathrm{MS}(k, n) = \binom{n + k - 1}{k - 1}$. -/
theorem multisetCount_eq_choose_pred {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    multisetCount k n = (n + k - 1).choose (k - 1) := by
  rw [multisetCount_eq_choose, ← Nat.choose_symm (by omega : n ≤ n + k - 1)]
  congr 1; omega
/-- For every `k : ℕ`, there is a unique multiset of size `0` (`multisetCount k 0 = 1`). -/
@[simp, grind =] theorem multisetCount_zero_right (k : ℕ) : multisetCount k 0 = 1 := by
  rw [multisetCount_eq_choose, Nat.choose_zero_right]
/-- Over an empty alphabet (`k = 0`), `multisetCount 0 n` is `1` at `n = 0` and `0` for `n ≥ 1`. -/
@[simp, grind =] theorem multisetCount_zero_left (n : ℕ) :
    multisetCount 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ m => rw [multisetCount_eq_choose]; simp
/-- Over a singleton alphabet (`k = 1`), there is a unique multiset of each size `n`. -/
@[simp, grind =] theorem multisetCount_one_left (n : ℕ) : multisetCount 1 n = 1 := by
  rw [multisetCount_eq_choose, Nat.add_sub_cancel, Nat.choose_self]
/-- There are `k` multisets of size `1` over a $k$-element alphabet. -/
@[simp, grind =] theorem multisetCount_one_right (k : ℕ) : multisetCount k 1 = k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [multisetCount_eq_choose, show 1 + (m + 1) - 1 = m + 1 by omega, Nat.choose_one_right]
/-- Concrete stars-and-bars evaluation at `k = 5, n = 6`:
`multisetCount 5 6 = (10).choose 6 = 210`. -/
theorem multisetCount_five_six : multisetCount 5 6 = 210 := by
  rw [multisetCount_eq_choose]; decide

/-! ### Positively graded sets and the Euler transform `EulerSet` -/

/-- The **graded weight** $w(\mu) = \sum_{x \in A} \mu(x)\,w(x)$ of a finite multiset $\mu$ on the
disjoint union $\bigsqcup_{j \ge 1} A(j)$ of a positively graded family
$A \colon \mathbb{N}_+ \to \mathrm{Type}\,u$. -/
def gradedWeight {A : ℕ+ → Type u} (μ : (Σ j : ℕ+, A j) →₀ ℕ) : ℕ :=
  μ.sum fun x m ↦ m * (x.1 : ℕ)
/-- Definitional unfolding of `gradedWeight`. -/
theorem gradedWeight_def {A : ℕ+ → Type u} (μ : (Σ j : ℕ+, A j) →₀ ℕ) :
    gradedWeight μ = μ.sum fun x m ↦ m * (x.1 : ℕ) := rfl
/-- The empty multiset on $\bigsqcup_{j \ge 1} A(j)$ has graded weight `0`. -/
@[simp, grind =] theorem gradedWeight_zero {A : ℕ+ → Type u} :
    gradedWeight (0 : (Σ j : ℕ+, A j) →₀ ℕ) = 0 :=
  Finsupp.sum_zero_index
/-- A single element `x` of weight `x.1` taken with multiplicity `m` has graded weight
`m * (x.1 : ℕ)`. -/
@[simp, grind =] theorem gradedWeight_single {A : ℕ+ → Type u} (x : Σ j : ℕ+, A j) (m : ℕ) :
    gradedWeight (Finsupp.single x m) = m * (x.1 : ℕ) :=
  Finsupp.sum_single_index (zero_mul _)
/-- Additivity of `gradedWeight` under multiset sum. -/
@[simp, grind =] theorem gradedWeight_add {A : ℕ+ → Type u} (μ ν : (Σ j : ℕ+, A j) →₀ ℕ) :
    gradedWeight (μ + ν) = gradedWeight μ + gradedWeight ν :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Every element in the support of `μ` has positive degree bounded above by `gradedWeight μ`. -/
theorem fst_le_gradedWeight_of_mem_support {A : ℕ+ → Type u} {μ : (Σ j : ℕ+, A j) →₀ ℕ}
    {x : Σ j : ℕ+, A j} (hx : x ∈ μ.support) : (x.1 : ℕ) ≤ gradedWeight μ := by
  have hpos : 1 ≤ μ x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  calc
    (x.1 : ℕ) = 1 * (x.1 : ℕ) := (one_mul _).symm
    _ ≤ μ x * (x.1 : ℕ) := Nat.mul_le_mul_right _ hpos
    _ ≤ ∑ y ∈ μ.support, μ y * (y.1 : ℕ) :=
      Finset.single_le_sum (f := fun y : Σ j : ℕ+, A j ↦ μ y * (y.1 : ℕ))
        (fun _ _ ↦ Nat.zero_le _) hx
    _ = gradedWeight μ := rfl
/-- Because every grade $j \in \mathbb{N}_+$ is strictly positive, `gradedWeight μ = 0` holds if
and only if `μ = 0`. -/
@[simp, grind =] theorem gradedWeight_eq_zero {A : ℕ+ → Type u} {μ : (Σ j : ℕ+, A j) →₀ ℕ} :
    gradedWeight μ = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext x; by_contra hx
  have hle := fst_le_gradedWeight_of_mem_support (Finsupp.mem_support_iff.mpr hx)
  have hpos := x.1.pos; omega

/-- The **Euler transform** $B(i) = \mathrm{Euler}(A)(i)$ at positive weight $i \in \mathbb{N}_+$
of a positively graded family $A \colon \mathbb{N}_+ \to \mathrm{Type}\,u$: the type of finite
multisets on $\bigsqcup_{j \ge 1} A(j)$ of total graded weight $i$. -/
def EulerSet (A : ℕ+ → Type u) (i : ℕ+) : Type u :=
  {μ : (Σ j : ℕ+, A j) →₀ ℕ // gradedWeight μ = (i : ℕ)}
/-- Definitional unfolding of `EulerSet`. -/
theorem eulerSet_def (A : ℕ+ → Type u) (i : ℕ+) :
    EulerSet A i = {μ : (Σ j : ℕ+, A j) →₀ ℕ // gradedWeight μ = (i : ℕ)} := rfl
/-- Extensionality for elements of `EulerSet A i`. -/
@[ext] theorem EulerSet.ext {A : ℕ+ → Type u} {i : ℕ+} {μ ν : EulerSet A i} (h : μ.1 = ν.1) :
    μ = ν := Subtype.ext h

/-- The grade-cardinality sequence $a \colon \mathbb{N} \to \mathbb{N}$ of a positively graded
family $A \colon \mathbb{N}_+ \to \mathrm{Type}\,u$, vanishing at $0$ and taking value
`Nat.card (A i)` at every positive weight $i$. -/
noncomputable def gradedCount (A : ℕ+ → Type u) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.card (A ⟨n + 1, Nat.succ_pos n⟩)
/-- Definitional unfolding of `gradedCount`. -/
theorem gradedCount_def (A : ℕ+ → Type u) (n : ℕ) :
    gradedCount A n = match n with | 0 => 0 | m + 1 => Nat.card (A ⟨m + 1, Nat.succ_pos m⟩) := by
  cases n <;> rfl
/-- At weight `0`, `gradedCount A 0 = 0`. -/
@[simp, grind =] theorem gradedCount_zero (A : ℕ+ → Type u) : gradedCount A 0 = 0 := rfl
/-- At weight `n + 1`, `gradedCount A (n + 1) = Nat.card (A ⟨n + 1, Nat.succ_pos n⟩)`. -/
@[simp, grind =] theorem gradedCount_succ (A : ℕ+ → Type u) (n : ℕ) :
    gradedCount A (n + 1) = Nat.card (A ⟨n + 1, Nat.succ_pos n⟩) := rfl
/-- At any positive integer `i : ℕ+`, `gradedCount A (i : ℕ) = Nat.card (A i)`. -/
@[simp, grind =] theorem gradedCount_pnat (A : ℕ+ → Type u) (i : ℕ+) :
    gradedCount A (i : ℕ) = Nat.card (A i) := by
  rcases i with ⟨_ | m, hm⟩; · omega
  · rfl

/-- Canonical equivalence truncating elements of `EulerSet A i` to finitely supported multiplicity
maps on the bounded disjoint union $\bigsqcup_{k < i} A(k + 1)$. -/
noncomputable def eulerSetEquivTruncSigma (A : ℕ+ → Type u) (i : ℕ+) :
    EulerSet A i ≃
      {ν : ((k : Fin (i : ℕ)) × A k.val.succPNat) →₀ ℕ //
        (ν.sum fun p m ↦ m * (p.1.val + 1)) = (i : ℕ)} := by
  let emb : ((k : Fin (i : ℕ)) × A k.val.succPNat) ↪ Σ j : ℕ+, A j :=
    { toFun := fun p ↦ ⟨p.1.val.succPNat, p.2⟩
      inj' := by
        rintro ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ h; dsimp at h; injection h with hj ha
        have hk : k₁ = k₂ := Fin.ext (Nat.succ.inj (Subtype.mk.inj hj))
        subst hk; exact Sigma.ext rfl ha }
  have hsupp : ∀ μ : EulerSet A i,
      (μ.1.support : Set (Σ j : ℕ+, A j)) ⊆ Set.range emb := by
    intro μ x hx
    have hle : (x.1 : ℕ) ≤ (i : ℕ) := μ.2 ▸ fst_le_gradedWeight_of_mem_support hx
    rcases x with ⟨j, a⟩; change (j : ℕ) ≤ (i : ℕ) at hle
    rcases j with ⟨_ | m, hm⟩; · omega
    · change m + 1 ≤ (i : ℕ) at hle; exact ⟨⟨⟨m, by omega⟩, a⟩, rfl⟩
  exact
    { toFun := fun μ ↦
        ⟨Finsupp.comapDomain emb μ.1 emb.injective.injOn, by
          have hemb := Finsupp.embDomain_comapDomain (f := emb) (hsupp μ)
          have hw : gradedWeight (Finsupp.embDomain emb
              (Finsupp.comapDomain emb μ.1 emb.injective.injOn)) = (i : ℕ) := by
            rw [hemb]; exact μ.2
          rwa [gradedWeight_def, Finsupp.sum_embDomain] at hw⟩
      invFun := fun ν ↦
        ⟨ν.1.embDomain emb, by rw [gradedWeight_def, Finsupp.sum_embDomain]; exact ν.2⟩
      left_inv := fun μ ↦ by
        ext1; dsimp only; exact Finsupp.embDomain_comapDomain (f := emb) (hsupp μ)
      right_inv := fun ν ↦ by
        ext1; ext p; dsimp only
        rw [Finsupp.comapDomain_apply, Finsupp.embDomain_apply_self] }

/-- Explicit equivalence between `EulerSet A i` (when every grade `A j` is finite) and the
`Finset.weightedFinsuppAntidiag` indexing `weightedPartitionCount (gradedCount A) i`. -/
noncomputable def eulerSetEquivWeightedFinsuppAntidiag (A : ℕ+ → Type u) [∀ j, Finite (A j)]
    (i : ℕ+) :
    EulerSet A i ≃
      Finset.univ.weightedFinsuppAntidiag
        (fun p : (k : Fin (i : ℕ)) × Fin (gradedCount A (k.val + 1)) ↦
          ⟨p.1.val + 1, Nat.succ_pos _⟩)
        (i : ℕ) := by
  have eGrade : ∀ k : Fin (i : ℕ),
      A k.val.succPNat ≃ Fin (gradedCount A (k.val + 1)) := fun k ↦ by
    let j : ℕ+ := k.val.succPNat
    let _ : Fintype (A j) := Fintype.ofFinite (A j)
    exact (Fintype.equivFin (A j)).trans (finCongr Nat.card_eq_fintype_card.symm)
  let eSigma : ((k : Fin (i : ℕ)) × A k.val.succPNat) ≃
      ((k : Fin (i : ℕ)) × Fin (gradedCount A (k.val + 1))) :=
    Equiv.sigmaCongrRight eGrade
  have hfst : ∀ a : ((k : Fin (i : ℕ)) × A k.val.succPNat),
      (eSigma a).1 = a.1 := fun ⟨_, _⟩ ↦ rfl
  have eStep :
      {ν : ((k : Fin (i : ℕ)) × A k.val.succPNat) →₀ ℕ //
        (ν.sum fun p m ↦ m * (p.1.val + 1)) = (i : ℕ)} ≃
      Finset.univ.weightedFinsuppAntidiag
        (fun p : (k : Fin (i : ℕ)) × Fin (gradedCount A (k.val + 1)) ↦ p.1.val.succPNat)
        (i : ℕ) :=
    (Finsupp.equivCongrLeft eSigma).subtypeEquiv fun ν ↦ by
      rw [Finset.mem_weightedFinsuppAntidiag]
      simp only [Finset.subset_univ, true_and, Finsupp.equivCongrLeft_apply]
      have hsum : (ν.equivMapDomain eSigma).sum (fun p m ↦ (p.1.val.succPNat : ℕ) * m) =
          ν.sum (fun p m ↦ m * (p.1.val + 1)) := by
        rw [Finsupp.sum_equivMapDomain]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only
        rw [hfst a, Nat.succPNat_coe, mul_comm]
      rw [← Finsupp.sum_fintype (ν.equivMapDomain eSigma) _ (fun _ ↦ by simp), hsum]
  exact (eulerSetEquivTruncSigma A i).trans eStep
/-- When every graded piece `A j` is finite, each Euler transform component `EulerSet A i` is
finite. -/
instance instFiniteEulerSet (A : ℕ+ → Type u) [∀ j, Finite (A j)] (i : ℕ+) :
    Finite (EulerSet A i) :=
  Finite.of_equiv _ (eulerSetEquivWeightedFinsuppAntidiag A i).symm
/-- **Weighted-partition bridge**: for any positively graded family `A` of finite sets and every
positive weight `i : ℕ+`, the cardinality $b(i) = |\mathrm{Euler}(A)(i)|$ equals
`weightedPartitionCount (gradedCount A) i`. -/
theorem card_eulerSet_eq_weightedPartitionCount (A : ℕ+ → Type u) [∀ j, Finite (A j)] (i : ℕ+) :
    Nat.card (EulerSet A i) = weightedPartitionCount (gradedCount A) (i : ℕ) := by
  rw [Nat.card_congr (eulerSetEquivWeightedFinsuppAntidiag A i), Nat.card_eq_finsetCard,
    weightedPartitionCount_def]

/-! ### Weight-slice decomposition and multiset-product formula -/

/-- Grouping an element `μ : EulerSet A i` by the total multiplicity $s_k = |\mu|_{A(k)}|$ in each
weight $1 \le k \le i$ decomposes `EulerSet A i` as a dependent sum over the weighted antidiagonal
$\sum_{k=1}^i k\,s_k = i$ of products of fixed-size multiset types on $A(k)$. -/
noncomputable def eulerSetFiberEquiv (A : ℕ+ → Type u) (i : ℕ+) :
    EulerSet A i ≃
      Σ s : Finset.univ.weightedFinsuppAntidiag (fun k : Fin (i : ℕ) ↦ k.val.succPNat) (i : ℕ),
        ∀ k : Fin (i : ℕ),
          {μ : A k.val.succPNat →₀ ℕ // multisetSize μ = s.1 k} := by
  let B (k : Fin (i : ℕ)) : Type u := A k.val.succPNat
  have ePi :
      {ν : (Σ k : Fin (i : ℕ), B k) →₀ ℕ //
        (ν.sum fun p m ↦ m * (p.1.val + 1)) = (i : ℕ)} ≃
      {φ : ∀ k : Fin (i : ℕ), B k →₀ ℕ //
        ∑ k : Fin (i : ℕ), (k.val + 1) * multisetSize (φ k) = (i : ℕ)} :=
    Finsupp.sigmaFinsuppEquivPiFinsupp.subtypeEquiv fun ν ↦ by
      have hsum : (ν.sum fun p m ↦ m * (p.1.val + 1)) =
          ∑ k : Fin (i : ℕ),
            (k.val + 1) * multisetSize (Finsupp.sigmaFinsuppEquivPiFinsupp ν k) := by
        rw [Finsupp.sigma_sum, Finset.sum_subset (Finset.subset_univ ν.splitSupport)]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          change ((ν.split k).sum fun _ m ↦ m * (k.val + 1)) =
            (k.val + 1) * multisetSize (ν.split k)
          rw [Finsupp.sum, ← Finset.sum_mul, mul_comm]; rfl
        · intro k _ hk
          have hz : ν.split k = 0 := by
            by_contra hne
            exact hk ((Finsupp.mem_splitSupport_iff_ne_zero ν k).mpr hne)
          rw [hz, Finsupp.sum_zero_index]
      rw [hsum]
  let S := Finset.univ.weightedFinsuppAntidiag (fun k : Fin (i : ℕ) ↦ k.val.succPNat) (i : ℕ)
  have hsigma : ∀ {s₁ s₂ : S} (hs' : s₁ = s₂)
      (g₁ : ∀ k : Fin (i : ℕ), {μ : B k →₀ ℕ // multisetSize μ = s₁.1 k})
      (g₂ : ∀ k : Fin (i : ℕ), {μ : B k →₀ ℕ // multisetSize μ = s₂.1 k}),
      (∀ k, (g₁ k).1 = (g₂ k).1) →
      (⟨s₁, g₁⟩ : Σ s : S, ∀ k : Fin (i : ℕ), {μ : B k →₀ ℕ // multisetSize μ = s.1 k}) =
        ⟨s₂, g₂⟩ := by
    rintro s₁ _ rfl g₁ g₂ hg
    congr 1; funext k; exact Subtype.ext (hg k)
  refine ((eulerSetEquivTruncSigma A i).trans ePi).trans
    { toFun := fun φ ↦
        ⟨⟨Finsupp.equivFunOnFinite.symm fun k ↦ multisetSize (φ.1 k),
            Finset.mem_weightedFinsuppAntidiag.mpr ⟨Finset.subset_univ _, by simpa using φ.2⟩⟩,
         fun k ↦ ⟨φ.1 k, rfl⟩⟩
      invFun := fun sf ↦
        ⟨fun k ↦ (sf.2 k).1, by
          have hmem := (Finset.mem_weightedFinsuppAntidiag.mp sf.1.2).2
          simpa [fun k ↦ (sf.2 k).2] using hmem⟩
      left_inv := fun _ ↦ by ext1; rfl
      right_inv := fun ⟨⟨s, hs⟩, f⟩ ↦ by
        have hs_eq : (Finsupp.equivFunOnFinite.symm fun k ↦ multisetSize (f k).1) = s := by
          ext k; exact (f k).2
        exact hsigma (Subtype.ext hs_eq) _ f fun _ ↦ rfl }

/-- **Fiberwise multiset-product formula for $|\mathrm{Euler}(A)(i)|$**: for any positively graded
family $A$ of finite sets and every $i \in \mathbb{N}_+$,
$$b(i) = \sum_{\sum_{k=1}^i k\,s_k = i} \prod_{k=1}^i \mathrm{MS}(|A(k)|, s_k).$$ -/
theorem card_eulerSet_eq_sum_prod_multisetCount (A : ℕ+ → Type u) [∀ j, Finite (A j)] (i : ℕ+) :
    Nat.card (EulerSet A i) =
      ∑ s ∈ Finset.univ.weightedFinsuppAntidiag
          (fun k : Fin i ↦ ⟨k.val + 1, Nat.succ_pos _⟩) (i : ℕ),
        ∏ k : Fin i,
          multisetCount (Nat.card (A ⟨k.val + 1, Nat.succ_pos _⟩)) (s k) := by
  change Nat.card (EulerSet A i) =
    ∑ s ∈ Finset.univ.weightedFinsuppAntidiag (fun k : Fin (i : ℕ) ↦ k.val.succPNat) (i : ℕ),
      ∏ k : Fin (i : ℕ), multisetCount (Nat.card (A k.val.succPNat)) (s k)
  rw [Nat.card_congr (eulerSetFiberEquiv A i), Nat.card_sigma, Finset.univ_eq_attach]
  conv_lhs =>
    arg 2; ext s
    rw [Nat.card_pi]
  rw [Finset.sum_attach _
    (fun s : Fin (i : ℕ) →₀ ℕ ↦
      ∏ k : Fin (i : ℕ), Nat.card {μ : A k.val.succPNat →₀ ℕ // multisetSize μ = s k})]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun k _ ↦
    natCard_multisetOfSize_eq_multisetCount (A k.val.succPNat) (s k)

/-! ### Generating series, negative-binomial expansion, and Euler product -/

/-- The **Euler-transform generating series**
$1 + \sum_{n = 1}^\infty |\mathrm{Euler}(A)(n)|\,X^n \in R\llbracket X \rrbracket$ of a positively
graded family $A \colon \mathbb{N}_+ \to \mathrm{Type}\,u$ over a semiring $R$. -/
noncomputable def eulerGeneratingSeries (R : Type*) [Semiring R] (A : ℕ+ → Type u) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦ if hn : 1 ≤ n then (Nat.card (EulerSet A ⟨n, hn⟩) : R) else 1
/-- Definitional unfolding of `eulerGeneratingSeries`. -/
theorem eulerGeneratingSeries_def (R : Type*) [Semiring R] (A : ℕ+ → Type u) :
    eulerGeneratingSeries R A =
      PowerSeries.mk fun n ↦ if hn : 1 ≤ n then (Nat.card (EulerSet A ⟨n, hn⟩) : R) else 1 := rfl
/-- The `n`-th coefficient of `eulerGeneratingSeries R A` is `Nat.card (EulerSet A ⟨n, hn⟩)` for
`1 ≤ n` and `1` at `n = 0`. -/
@[simp, grind =] theorem coeff_eulerGeneratingSeries (R : Type*) [Semiring R] (A : ℕ+ → Type u)
    (n : ℕ) :
    PowerSeries.coeff n (eulerGeneratingSeries R A) =
      if hn : 1 ≤ n then (Nat.card (EulerSet A ⟨n, hn⟩) : R) else 1 :=
  PowerSeries.coeff_mk n _
/-- The constant coefficient of `eulerGeneratingSeries R A` equals `1`. -/
@[simp, grind =] theorem constantCoeff_eulerGeneratingSeries (R : Type*) [Semiring R]
    (A : ℕ+ → Type u) :
    PowerSeries.constantCoeff (eulerGeneratingSeries R A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_eulerGeneratingSeries]; simp

/-- At any positive degree `i : ℕ+`, the `i`-th coefficient of `eulerGeneratingSeries R A` is
`(Nat.card (EulerSet A i) : R)`. -/
theorem coeff_pnat_eulerGeneratingSeries (R : Type*) [Semiring R] (A : ℕ+ → Type u) (i : ℕ+) :
    PowerSeries.coeff (i : ℕ) (eulerGeneratingSeries R A) = (Nat.card (EulerSet A i) : R) := by
  rcases i with ⟨n, hn⟩
  have h1 : 1 ≤ n := hn
  change PowerSeries.coeff n (eulerGeneratingSeries R A) = (Nat.card (EulerSet A ⟨n, h1⟩) : R)
  rw [coeff_eulerGeneratingSeries]; simp only [h1, ↓reduceDIte]
/-- Base change along any semiring homomorphism preserves `eulerGeneratingSeries`. -/
@[simp] theorem map_eulerGeneratingSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (A : ℕ+ → Type u) :
    PowerSeries.map φ (eulerGeneratingSeries R A) = eulerGeneratingSeries S A := by
  ext n
  rw [PowerSeries.coeff_map, coeff_eulerGeneratingSeries, coeff_eulerGeneratingSeries]
  split_ifs <;> simp
/-- When every graded piece `A j` is finite, `eulerGeneratingSeries R A` agrees with
`PowerSeries.weightedPartitionSeries R (gradedCount A)` over any semiring `R`. -/
theorem eulerGeneratingSeries_eq_weightedPartitionSeries (R : Type*) [Semiring R]
    (A : ℕ+ → Type u) [∀ j, Finite (A j)] :
    eulerGeneratingSeries R A = PowerSeries.weightedPartitionSeries R (gradedCount A) := by
  ext n
  rw [coeff_eulerGeneratingSeries, PowerSeries.coeff_weightedPartitionSeries]
  split_ifs with hn
  · rw [card_eulerSet_eq_weightedPartitionCount A ⟨n, hn⟩]; rfl
  · obtain rfl : n = 0 := by omega
    rw [weightedPartitionCount_zero, Nat.cast_one]
/-- Over any commutative ring `R` and for every `a : ℕ`, the `a`-th power of the geometric series
`(1 - X)⁻¹ = ∑_{n ≥ 0} X^n` has `n`-th coefficient `multisetCount a n`. -/
theorem mk_one_pow_eq_mk_multisetCount (R : Type*) [CommRing R] (a : ℕ) :
    (PowerSeries.mk 1 : PowerSeries R) ^ a =
      PowerSeries.mk fun n ↦ (multisetCount a n : R) := by
  cases a with
  | zero =>
    ext n
    rw [pow_zero, PowerSeries.coeff_one, PowerSeries.coeff_mk, multisetCount_zero_left]
    split_ifs <;> simp
  | succ d =>
    rw [PowerSeries.mk_one_pow_eq_mk_choose_add]
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, multisetCount_eq_choose,
      show n + (d + 1) - 1 = n + d by omega, Nat.choose_symm_add, add_comm d n]
/-- **Negative-binomial series identity (`expand` form)**: for $m \neq 0$ and $a \in \mathbb{N}$
over any commutative ring $R$, $(1 - X^m)^{-a} = \sum_{n=0}^\infty \mathrm{MS}(a, n)\,X^{mn}$
expressed via `PowerSeries.expand m`. -/
theorem oneSubXPowUnit_inv_pow_eq_expand_multisetCount (R : Type*) [CommRing R] {m : ℕ}
    (hm : m ≠ 0) (a : ℕ) :
    (((PowerSeries.oneSubXPowUnit R m hm)⁻¹ ^ a : (PowerSeries R)ˣ) : PowerSeries R) =
      PowerSeries.expand m hm (PowerSeries.mk fun n ↦ (multisetCount a n : R)) := by
  rw [Units.val_pow_eq_pow_val, PowerSeries.val_inv_oneSubXPowUnit, ← map_pow,
    mk_one_pow_eq_mk_multisetCount]
/-- **Negative-binomial series identity (`HasSum` form in $\mathbb{Z}\llbracket X \rrbracket$)**:
for $m \neq 0$ and $a \in \mathbb{N}$, the series $\sum_{n=0}^\infty \mathrm{MS}(a, n)\,X^{mn}$
converges coefficientwise to $(1 - X^m)^{-a}$ in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem hasSum_oneSubXPowUnit_inv_pow_multisetCount {m : ℕ} (hm : m ≠ 0) (a : ℕ) :
    HasSum
      (fun n : ℕ ↦ (multisetCount a n : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ (m * n))
      (((PowerSeries.oneSubXPowUnit ℤ m hm)⁻¹ ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  rw [oneSubXPowUnit_inv_pow_eq_expand_multisetCount ℤ hm a,
    PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  have hterm : ∀ n : ℕ,
      PowerSeries.coeff d
          ((multisetCount a n : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ (m * n)) =
        if d = m * n then (multisetCount a n : ℤ) else 0 := fun n ↦ by
    rw [map_zsmul, PowerSeries.coeff_X_pow]; split_ifs <;> simp
  simp_rw [hterm, PowerSeries.coeff_expand]
  by_cases hd : m ∣ d
  · obtain ⟨q, rfl⟩ := hd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hd' : m ∣ m * q := ⟨q, rfl⟩
    simp only [hd', ↓reduceIte, Nat.mul_div_cancel_left q hm_pos, PowerSeries.coeff_mk]
    have hite : (fun n : ℕ ↦ if m * q = m * n then (multisetCount a n : ℤ) else 0) =
        fun n : ℕ ↦ if n = q then (multisetCount a q : ℤ) else 0 := by
      ext n
      by_cases hnq : n = q
      · subst hnq; simp
      · have hne : m * q ≠ m * n := fun h ↦ hnq (Nat.mul_left_cancel hm_pos h).symm
        simp only [hne, hnq, ↓reduceIte]
    rw [hite]; exact hasSum_ite_eq q (multisetCount a q : ℤ)
  · simp only [hd, ↓reduceIte]
    have hzero : (fun n : ℕ ↦ if d = m * n then (multisetCount a n : ℤ) else 0) = 0 := by
      ext n
      have hne : d ≠ m * n := fun h ↦ hd ⟨n, h⟩
      simp only [Pi.zero_apply, hne, ↓reduceIte]
    rw [hzero]; exact hasSum_zero
/-- **Negative-binomial series identity (`tsum` form in $\mathbb{Z}\llbracket X \rrbracket$)**:
for $m \neq 0$ and $a \in \mathbb{N}$,
$(1 - X^m)^{-a} = \sum_{n=0}^\infty \mathrm{MS}(a, n)\,X^{mn}$ in
$\mathbb{Z}\llbracket X \rrbracket$. -/
theorem oneSubXPowUnit_inv_pow_eq_tsum_multisetCount {m : ℕ} (hm : m ≠ 0) (a : ℕ) :
    (((PowerSeries.oneSubXPowUnit ℤ m hm)⁻¹ ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      ∑' n : ℕ, (multisetCount a n : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ (m * n) :=
  (hasSum_oneSubXPowUnit_inv_pow_multisetCount hm a).tsum_eq.symm
/-- **Euler transform infinite product (`HasProd` form over topological commutative rings)**: for
any positively graded family $A$ of finite sets, the infinite product
$\prod_{m \ge 0} (1 - X^{m+1})^{-|A(m+1)|}$ converges coefficientwise to
`eulerGeneratingSeries R A`. -/
theorem hasProd_eulerGeneratingSeries_of_topologicalSpace {R : Type*} [CommRing R]
    [TopologicalSpace R] (A : ℕ+ → Type u) [∀ j, Finite (A j)] :
    HasProd
      (fun m : ℕ ↦
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
          Nat.card (A ⟨m + 1, m.succ_pos⟩) : (PowerSeries R)ˣ) : PowerSeries R))
      (eulerGeneratingSeries R A) := by
  rw [eulerGeneratingSeries_eq_weightedPartitionSeries R A]
  exact PowerSeries.hasProd_weightedPartitionSeries (gradedCount A)
/-- **Euler transform infinite product (`HasProd` form in $\mathbb{Z}\llbracket X \rrbracket$)**:
for any positively graded family $A$ of finite sets, $\prod_{m=1}^\infty (1 - X^m)^{-a(m)}$
converges in `PowerSeries.WithPiTopology` to `eulerGeneratingSeries ℤ A`. -/
theorem hasProd_eulerGeneratingSeries (A : ℕ+ → Type u) [∀ j, Finite (A j)] :
    HasProd
      (fun m : ℕ ↦
        (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
          Nat.card (A ⟨m + 1, m.succ_pos⟩) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ))
      (eulerGeneratingSeries ℤ A) :=
  hasProd_eulerGeneratingSeries_of_topologicalSpace A
/-- **Euler transform generating-function identity (`tprod` form in
$\mathbb{Z}\llbracket X \rrbracket$)**: for any positively graded family $A$ of finite sets,
$\mathrm{eulerGeneratingSeries}\,\mathbb{Z}\,A = \prod_{m=1}^\infty (1 - X^m)^{-|A(m)|}$. -/
theorem eulerGeneratingSeries_eq_tprod (A : ℕ+ → Type u) [∀ j, Finite (A j)] :
    eulerGeneratingSeries ℤ A =
      ∏' m : ℕ,
        (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
          Nat.card (A ⟨m + 1, m.succ_pos⟩) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) :=
  (hasProd_eulerGeneratingSeries A).tprod_eq.symm
/-- Explicit decomposition of `eulerGeneratingSeries ℤ A` in `PowerSeries.WithPiTopology` as
$1 + \sum_{n=1}^\infty b(n)\,X^n$. -/
theorem eulerGeneratingSeries_eq_one_add_tsum (A : ℕ+ → Type u) :
    eulerGeneratingSeries ℤ A =
      1 + ∑' n : ℕ+,
        (Nat.card (EulerSet A n) : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ (n : ℕ) := by
  have hsum : HasSum
      (fun n : ℕ+ ↦ (Nat.card (EulerSet A n) : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ (n : ℕ))
      (eulerGeneratingSeries ℤ A - 1) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro d
    have hterm : ∀ n : ℕ+,
        PowerSeries.coeff d
            ((Nat.card (EulerSet A n) : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ (n : ℕ)) =
          if d = (n : ℕ) then (Nat.card (EulerSet A n) : ℤ) else 0 := fun n ↦ by
      rw [map_zsmul, PowerSeries.coeff_X_pow]; split_ifs <;> simp
    simp_rw [hterm]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hzero : (fun n : ℕ+ ↦ if 0 = (n : ℕ) then (Nat.card (EulerSet A n) : ℤ) else 0) = 0 := by
        ext n
        have hne : 0 ≠ (n : ℕ) := (PNat.ne_zero n).symm
        simp only [Pi.zero_apply, hne, ↓reduceIte]
      rw [hzero, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_eulerGeneratingSeries, PowerSeries.coeff_one]
      simp only [↓reduceIte, sub_self]; exact hasSum_zero
    · let i : ℕ+ := Nat.toPNat d hd
      have hite : (fun n : ℕ+ ↦ if d = (n : ℕ) then (Nat.card (EulerSet A n) : ℤ) else 0) =
          fun n : ℕ+ ↦ if n = i then (Nat.card (EulerSet A i) : ℤ) else 0 := by
        ext n
        by_cases hni : n = i
        · subst hni
          have hd_eq : d = (i : ℕ) := rfl
          simp only [hd_eq, ↓reduceIte]
        · have hne : d ≠ (n : ℕ) := fun h ↦ hni (PNat.eq h.symm)
          simp only [hne, hni, ↓reduceIte]
      have hd1 : 1 ≤ d := hd
      rw [hite, map_sub, coeff_eulerGeneratingSeries]
      simp only [hd1, ↓reduceDIte, PowerSeries.coeff_one, hd.ne', ↓reduceIte, sub_zero]
      exact hasSum_ite_eq i (Nat.card (EulerSet A i) : ℤ)
  rw [hsum.tsum_eq]; ring

/-- **Euler transform generating-function identity (`1 + ∑ = ∏'` form in
$\mathbb{Z}\llbracket X \rrbracket$)**:
$1 + \sum_{n=1}^\infty b(n)\,X^n = \prod_{m=1}^\infty (1 - X^m)^{-a(m)}$. -/
theorem one_add_tsum_card_eulerSet_eq_tprod (A : ℕ+ → Type u) [∀ j, Finite (A j)] :
    1 + (∑' n : ℕ+, (Nat.card (EulerSet A n) : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ (n : ℕ)) =
      ∏' m : ℕ,
        (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
          Nat.card (A ⟨m + 1, m.succ_pos⟩) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  rw [← eulerGeneratingSeries_eq_one_add_tsum, eulerGeneratingSeries_eq_tprod]

/-! ### Natural singleton inclusion and iterated Euler transforms -/

/-- The natural grade-preserving inclusion $A(i) \hookrightarrow \mathrm{Euler}(A)(i)$ sending an
element $a \in A(i)$ to the singleton multiset $\mathrm{single}\,(i, a)\,1$ of multiplicity $1$. -/
noncomputable def eulerSingle (A : ℕ+ → Type u) (i : ℕ+) : A i ↪ EulerSet A i where
  toFun a := ⟨Finsupp.single ⟨i, a⟩ 1, by simp⟩
  inj' a₁ a₂ h := by
    have hs : (Finsupp.single (⟨i, a₁⟩ : Σ j : ℕ+, A j) (1 : ℕ)) = Finsupp.single ⟨i, a₂⟩ 1 :=
      congrArg Subtype.val h
    have hpair : (⟨i, a₁⟩ : Σ j : ℕ+, A j) = ⟨i, a₂⟩ := by
      classical
      by_contra hne
      have h1 := congrArg (fun f : (Σ j : ℕ+, A j) →₀ ℕ ↦ f ⟨i, a₁⟩) hs
      simp [hne] at h1
    exact eq_of_heq (Sigma.mk.inj_iff.mp hpair).2

/-- Definitional unfolding of `eulerSingle`. -/
theorem eulerSingle_def (A : ℕ+ → Type u) (i : ℕ+) (a : A i) :
    eulerSingle A i a = ⟨Finsupp.single ⟨i, a⟩ 1, by simp⟩ := rfl
/-- Underlying multiplicity map of `eulerSingle A i a`. -/
@[simp, grind =] theorem val_eulerSingle_apply (A : ℕ+ → Type u) (i : ℕ+) (a : A i) :
    (eulerSingle A i a).1 = Finsupp.single ⟨i, a⟩ 1 := rfl
/-- Every singleton multiset in the image of `eulerSingle` has multiset size `1`. -/
@[grind =] theorem multisetSize_eulerSingle (A : ℕ+ → Type u) (i : ℕ+) (a : A i) :
    multisetSize (eulerSingle A i a).1 = 1 := by simp
/-- An element `μ : EulerSet A i` belongs to the image of `eulerSingle A i` if and only if its
multiset size `multisetSize μ.1` equals `1`. -/
theorem mem_range_eulerSingle_iff {A : ℕ+ → Type u} {i : ℕ+} {μ : EulerSet A i} :
    μ ∈ Set.range (eulerSingle A i) ↔ multisetSize μ.1 = 1 := by
  refine ⟨fun ⟨a, ha⟩ ↦ by subst ha; simp, fun hsize ↦ ?_⟩
  classical
  rcases μ with ⟨m, hm⟩
  change multisetSize m = 1 at hsize
  have hsupp_ne : m.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    rw [Finsupp.support_eq_empty] at hemp; rw [hemp, multisetSize_zero] at hsize; omega
  obtain ⟨x, hx⟩ := hsupp_ne
  have hx_pos : 1 ≤ m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  have hrest : ∑ y ∈ m.support.erase x, m y = 0 := by
    have hadd := Finset.add_sum_erase m.support m hx
    rw [← multisetSize_eq_sum_support, hsize] at hadd; omega
  have hx_eq : m x = 1 := by
    have hadd := Finset.add_sum_erase m.support m hx
    rw [← multisetSize_eq_sum_support, hsize, hrest] at hadd; omega
  have hm_single : m = Finsupp.single x 1 := by
    ext y
    by_cases hyx : y = x
    · subst hyx; simp [hx_eq]
    · have hxy : x ≠ y := Ne.symm hyx
      simp only [Finsupp.single_apply, hxy, ↓reduceIte]
      by_cases hy : y ∈ m.support
      · exact (Finset.sum_eq_zero_iff.mp hrest) y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
      · exact Finsupp.notMem_support_iff.mp hy
  have hwt : (x.1 : ℕ) = (i : ℕ) := by rw [hm_single, gradedWeight_single, one_mul] at hm; exact hm
  rcases x with ⟨j, a⟩
  have hj : j = i := Subtype.ext hwt
  subst hj; exact ⟨a, Subtype.ext hm_single.symm⟩
/-- For finite graded pieces, the cardinality of `A i` is at most `Nat.card (EulerSet A i)`, and
the complement $\mathrm{Euler}(A)(i) \setminus A(i)$ has cardinality
`Nat.card (EulerSet A i) - Nat.card (A i)`. -/
theorem card_compl_range_eulerSingle (A : ℕ+ → Type u) [∀ j, Finite (A j)] (i : ℕ+) :
    Nat.card ↥(Set.range (eulerSingle A i))ᶜ = Nat.card (EulerSet A i) - Nat.card (A i) := by
  classical
  let _ : Fintype (EulerSet A i) := Fintype.ofFinite (EulerSet A i)
  have hsum : Nat.card ↥(Set.range (eulerSingle A i)) +
      Nat.card ↥(Set.range (eulerSingle A i))ᶜ = Nat.card (EulerSet A i) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl (Set.range (eulerSingle A i)))
  rw [Nat.card_range_of_injective (eulerSingle A i).injective] at hsum; omega

/-- The **$k$-fold iterated Euler transform** $\mathrm{Euler}^k(A)$ of a positively graded family
$A \colon \mathbb{N}_+ \to \mathrm{Type}\,u$. -/
def iteratedEulerSet (k : ℕ) (A : ℕ+ → Type u) : ℕ+ → Type u := EulerSet^[k] A
/-- Definitional unfolding of `iteratedEulerSet`. -/
theorem iteratedEulerSet_def (k : ℕ) (A : ℕ+ → Type u) :
    iteratedEulerSet k A = EulerSet^[k] A := rfl
/-- Zero iterations of `EulerSet` leave the graded family `A` unchanged. -/
@[simp, grind =] theorem iteratedEulerSet_zero (A : ℕ+ → Type u) : iteratedEulerSet 0 A = A := rfl
/-- One iteration of `EulerSet` equals `EulerSet A`. -/
@[simp, grind =] theorem iteratedEulerSet_one (A : ℕ+ → Type u) :
    iteratedEulerSet 1 A = EulerSet A := rfl
/-- Step identity $\mathrm{Euler}^{k+1}(A) = \mathrm{Euler}(\mathrm{Euler}^k(A))$ of graded
families. -/
theorem iteratedEulerSet_succ (k : ℕ) (A : ℕ+ → Type u) :
    iteratedEulerSet (k + 1) A = EulerSet (iteratedEulerSet k A) :=
  Function.iterate_succ_apply' EulerSet k A
/-- Pointwise step identity $\mathrm{Euler}^{k+1}(A)(i) = \mathrm{Euler}(\mathrm{Euler}^k(A))(i)$
at weight $i \in \mathbb{N}_+$. -/
theorem iteratedEulerSet_succ_apply (k : ℕ) (A : ℕ+ → Type u) (i : ℕ+) :
    iteratedEulerSet (k + 1) A i = EulerSet (iteratedEulerSet k A) i :=
  congrFun (iteratedEulerSet_succ k A) i
/-- Every iterated Euler transform `iteratedEulerSet k A i` of a degreewise finite graded family
is finite. -/
instance instFiniteIteratedEulerSet (k : ℕ) (A : ℕ+ → Type u) [∀ j, Finite (A j)] (i : ℕ+) :
    Finite (iteratedEulerSet k A i) := by
  induction k generalizing A with
  | zero => exact inferInstanceAs (Finite (A i))
  | succ k ih => exact @ih (EulerSet A) (instFiniteEulerSet A)
/-- Weighted-partition recurrence for iterated Euler transforms:
$|\mathrm{Euler}^{k+1}(A)(i)| = p_{|\mathrm{Euler}^k(A)|}(i)$. -/
theorem card_iteratedEulerSet_succ (k : ℕ) (A : ℕ+ → Type u) [∀ j, Finite (A j)] (i : ℕ+) :
    Nat.card (iteratedEulerSet (k + 1) A i) =
      weightedPartitionCount (gradedCount (iteratedEulerSet k A)) (i : ℕ) := by
  rw [iteratedEulerSet_succ k A]
  exact card_eulerSet_eq_weightedPartitionCount (iteratedEulerSet k A) i

/-! ### Seed graded set $A = \{1\}$ and bridges to $\mathbb{N}_+$ and integer partitions -/

/-- The **seed graded set** $A = \{1\}$ consisting of a single element of weight $1$ (`PUnit`) and
empty graded pieces (`PEmpty`) at all weights $j \ge 2$. -/
def seedGradedSet : ℕ+ → Type
  | ⟨1, _⟩ => PUnit
  | ⟨_ + 2, _⟩ => PEmpty
/-- Every graded piece of `seedGradedSet` is finite. -/
instance instFiniteSeedGradedSet (j : ℕ+) : Finite (seedGradedSet j) := by
  rcases j with ⟨_ | _ | m, hj⟩
  · omega
  · exact inferInstanceAs (Finite PUnit)
  · exact inferInstanceAs (Finite PEmpty)
/-- At weight `1`, `seedGradedSet 1` has a unique inhabitant `PUnit.unit`. -/
instance instUniqueSeedGradedSetOne : Unique (seedGradedSet 1) :=
  inferInstanceAs (Unique PUnit)
/-- For every weight `j ≠ 1`, `seedGradedSet j` is empty. -/
theorem isEmpty_seedGradedSet_of_ne_one {j : ℕ+} (hj : j ≠ 1) : IsEmpty (seedGradedSet j) := by
  rcases j with ⟨_ | _ | m, hpos⟩
  · omega
  · exact absurd rfl hj
  · exact inferInstanceAs (IsEmpty PEmpty)
/-- Grade cardinalities of `seedGradedSet`: `1` at weight `1` and `0` for `j ≠ 1`. -/
@[simp, grind =] theorem card_seedGradedSet (j : ℕ+) :
    Nat.card (seedGradedSet j) = if j = 1 then 1 else 0 := by
  by_cases hj : j = 1
  · subst hj; exact Nat.card_unique
  · have _ : IsEmpty (seedGradedSet j) := isEmpty_seedGradedSet_of_ne_one hj
    simp [hj]
/-- The sequence `gradedCount seedGradedSet` is the indicator `[0, 1, 0, 0, ...]`. -/
@[simp, grind =] theorem gradedCount_seedGradedSet (n : ℕ) :
    gradedCount seedGradedSet n = if n = 1 then 1 else 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    change Nat.card (seedGradedSet m.succPNat) = if m + 1 = 1 then 1 else 0
    rw [card_seedGradedSet m.succPNat]
    have heq : (m.succPNat = 1) ↔ m + 1 = 1 := PNat.coe_inj.symm
    simp only [heq]

/-- For every positive weight `i : ℕ+`, `EulerSet seedGradedSet i` has a unique inhabitant: the
multiset assigning multiplicity `i` to the unique weight-`1` element. -/
noncomputable instance instUniqueEulerSetSeedGradedSet (i : ℕ+) :
    Unique (EulerSet seedGradedSet i) where
  default := ⟨Finsupp.single ⟨1, PUnit.unit⟩ (i : ℕ), by simp⟩
  uniq μ := by
    have huniq_dom : ∀ x : Σ j : ℕ+, seedGradedSet j, x = ⟨1, PUnit.unit⟩ := by
      rintro ⟨⟨_ | _ | m, hj⟩, a⟩
      · omega
      · cases a; rfl
      · exact a.elim
    have hμ_single : μ.1 = Finsupp.single ⟨1, PUnit.unit⟩ (μ.1 ⟨1, PUnit.unit⟩) := by
      ext x; rw [huniq_dom x, Finsupp.single_eq_same]
    have hval : μ.1 ⟨1, PUnit.unit⟩ = (i : ℕ) := by
      have hw := μ.2
      rw [hμ_single, gradedWeight_single] at hw; simpa using hw
    rw [hval] at hμ_single
    exact Subtype.ext hμ_single
/-- For every `i : ℕ+`, `Nat.card (EulerSet seedGradedSet i) = 1`. -/
@[grind =] theorem card_eulerSet_seedGradedSet (i : ℕ+) :
    Nat.card (EulerSet seedGradedSet i) = 1 := Nat.card_unique
/-- The grade-cardinality sequence of `EulerSet seedGradedSet` equals `1` at every positive weight
and `0` at `0`. -/
@[simp, grind =] theorem gradedCount_eulerSet_seedGradedSet (n : ℕ) :
    gradedCount (EulerSet seedGradedSet) n = if n = 0 then 0 else 1 := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact card_eulerSet_seedGradedSet m.succPNat

/-- Canonical equivalence $\mathrm{Euler}(\{1\}) = \bigsqcup_{i \ge 1} \mathrm{Euler}(\{1\})(i)
\simeq \mathbb{N}_+$ sending each multiset to its positive weight. -/
noncomputable def eulerTotalSeedEquivPNat : (Σ i : ℕ+, EulerSet seedGradedSet i) ≃ ℕ+ where
  toFun p := p.1
  invFun i := ⟨i, default⟩
  left_inv p := Sigma.ext rfl (heq_of_eq (Unique.eq_default p.2).symm)
  right_inv _ := rfl
/-- Forward evaluation of `eulerTotalSeedEquivPNat`. -/
@[simp, grind =] theorem eulerTotalSeedEquivPNat_apply (p : Σ i : ℕ+, EulerSet seedGradedSet i) :
    eulerTotalSeedEquivPNat p = p.1 := rfl
/-- Inverse evaluation of `eulerTotalSeedEquivPNat`. -/
@[simp, grind =] theorem eulerTotalSeedEquivPNat_symm_apply (i : ℕ+) :
    eulerTotalSeedEquivPNat.symm i = ⟨i, default⟩ := rfl

/-- Canonical bijection $\mathrm{Euler}^2(\{1\})(i) \simeq \mathrm{Partition}(i)$ identifying the
weight-$i$ component of the twice-iterated Euler transform of $A = \{1\}$ with the type of integer
partitions of $i$. -/
noncomputable def iteratedEulerSetTwoSeedEquivPartition (i : ℕ+) :
    iteratedEulerSet 2 seedGradedSet i ≃ (i : ℕ).Partition :=
  let pnatValEmb : ℕ+ ↪ ℕ := ⟨PNat.val, PNat.coe_injective⟩
  { toFun := fun μ ↦
      let ν : ℕ →₀ ℕ := (μ.1.equivMapDomain eulerTotalSeedEquivPNat).embDomain pnatValEmb
      { parts := ν.toMultiset
        parts_pos := by
          intro k hk; rw [Finsupp.mem_toMultiset] at hk
          have hmem : k ∈ Set.range pnatValEmb :=
            (Finsupp.mem_range_embDomain_iff _ _).mp
              ⟨μ.1.equivMapDomain eulerTotalSeedEquivPNat, rfl⟩ (Finset.mem_coe.mpr hk)
          obtain ⟨p, rfl⟩ := hmem; exact p.pos
        parts_sum := by
          rw [Finsupp.sum_toMultiset]
          have hsum : ν.sum (fun k m ↦ m • k) = μ.1.sum (fun x m ↦ m * (x.1 : ℕ)) := by
            dsimp only [ν]; rw [Finsupp.sum_embDomain, Finsupp.sum_equivMapDomain]; rfl
          exact hsum.trans μ.2 }
    invFun := fun p ↦
      let ν₀ : ℕ+ →₀ ℕ := Finsupp.comapDomain pnatValEmb p.parts.toFinsupp
        pnatValEmb.injective.injOn
      let μ₀ : (Σ j : ℕ+, EulerSet seedGradedSet j) →₀ ℕ :=
        ν₀.equivMapDomain eulerTotalSeedEquivPNat.symm
      ⟨μ₀, by
        have hsupp : (p.parts.toFinsupp.support : Set ℕ) ⊆ Set.range pnatValEmb := by
          intro k hk; rw [Finset.mem_coe, Multiset.toFinsupp_support, Multiset.mem_toFinset] at hk
          exact ⟨Nat.toPNat k (p.parts_pos hk), rfl⟩
        have hemb : ν₀.embDomain pnatValEmb = p.parts.toFinsupp :=
          Finsupp.embDomain_comapDomain (f := pnatValEmb) hsupp
        rw [gradedWeight_def, Finsupp.sum_equivMapDomain]
        have hsum : ν₀.sum (fun j m ↦ m * (j : ℕ)) = (ν₀.embDomain pnatValEmb).toMultiset.sum := by
          rw [Finsupp.sum_toMultiset, Finsupp.sum_embDomain]; rfl
        change ν₀.sum (fun j m ↦ m * (j : ℕ)) = (i : ℕ)
        rw [hsum, hemb, Multiset.toFinsupp_toMultiset, p.parts_sum]⟩
    left_inv := fun μ ↦ by
      refine Subtype.ext ?_; ext x; dsimp only
      rw [Finsupp.equivMapDomain_apply, Finsupp.toMultiset_toFinsupp, Finsupp.comapDomain_apply,
        Finsupp.embDomain_apply_self, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
        Equiv.symm_apply_apply]
    right_inv := fun p ↦ by
      have hsupp : (p.parts.toFinsupp.support : Set ℕ) ⊆ Set.range pnatValEmb := by
        intro k hk; rw [Finset.mem_coe, Multiset.toFinsupp_support, Multiset.mem_toFinset] at hk
        exact ⟨Nat.toPNat k (p.parts_pos hk), rfl⟩
      ext1; dsimp only
      have hmap : ((Finsupp.comapDomain pnatValEmb p.parts.toFinsupp
            pnatValEmb.injective.injOn).equivMapDomain eulerTotalSeedEquivPNat.symm).equivMapDomain
          eulerTotalSeedEquivPNat =
          Finsupp.comapDomain pnatValEmb p.parts.toFinsupp pnatValEmb.injective.injOn := by
        ext j; simp
      rw [hmap, Finsupp.embDomain_comapDomain (f := pnatValEmb) hsupp,
        Multiset.toFinsupp_toMultiset] }
/-- For every positive weight `i : ℕ+`, the cardinality of `iteratedEulerSet 2 seedGradedSet i`
equals the integer partition count `Fintype.card (i : ℕ).Partition`. -/
theorem card_iteratedEulerSet_two_seedGradedSet (i : ℕ+) :
    Nat.card (iteratedEulerSet 2 seedGradedSet i) = Fintype.card (i : ℕ).Partition := by
  rw [Nat.card_congr (iteratedEulerSetTwoSeedEquivPartition i), Nat.card_eq_fintype_card]
/-- Under `iteratedEulerSetTwoSeedEquivPartition i`, the image of any element of
`EulerSet seedGradedSet i` along `eulerSingle` is the single-part partition
`Nat.Partition.indiscrete i`. -/
@[simp] theorem iteratedEulerSetTwoSeedEquivPartition_eulerSingle (i : ℕ+)
    (x : EulerSet seedGradedSet i) :
    iteratedEulerSetTwoSeedEquivPartition i (eulerSingle (EulerSet seedGradedSet) i x) =
      Nat.Partition.indiscrete (i : ℕ) := by
  ext1
  change (Finsupp.embDomain (⟨PNat.val, PNat.coe_injective⟩ : ℕ+ ↪ ℕ)
      ((Finsupp.single ⟨i, x⟩ 1).equivMapDomain eulerTotalSeedEquivPNat)).toMultiset =
    (Nat.Partition.indiscrete (i : ℕ)).parts
  rw [Finsupp.equivMapDomain_single, eulerTotalSeedEquivPNat_apply, Finsupp.embDomain_single,
    Finsupp.toMultiset_single, one_smul, Nat.Partition.indiscrete_parts i.ne_zero]; rfl
/-- The number of elements in $\mathrm{Euler}^2(\{1\})(i) \setminus \mathrm{Euler}(\{1\})(i)$
(partitions of $i$ with more than one part) equals `Fintype.card (i : ℕ).Partition - 1`. -/
theorem card_compl_range_eulerSingle_eulerSet_seedGradedSet (i : ℕ+) :
    Nat.card ↥(Set.range (eulerSingle (EulerSet seedGradedSet) i))ᶜ =
      Fintype.card (i : ℕ).Partition - 1 := by
  rw [card_compl_range_eulerSingle, card_eulerSet_seedGradedSet,
    ← card_iteratedEulerSet_two_seedGradedSet]; rfl

end Papers.arxiv_2410_23358
