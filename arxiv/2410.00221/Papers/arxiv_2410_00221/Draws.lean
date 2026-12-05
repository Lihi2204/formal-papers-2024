module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarif Ahsan, Xiran Liu, Noah A. Rosenberg,
   "Combinatorics of a dissimilarity measure for pairs of draws from discrete probability
   vectors on finite sets of objects", arXiv:2410.00221, https://arxiv.org/abs/2410.00221.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Sym.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Sym.Card
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Ordered and Unordered Draws and the Dissimilarity Measure $\mathcal{D}$

This module formalizes Section 1.3 ("Notation") and Table 1 of Zarif Ahsan, Xiran Liu, and
Noah A. Rosenberg, *Combinatorics of a dissimilarity measure for pairs of draws from discrete
probability vectors on finite sets of objects* (`arXiv:2410.00221`).

## Main declarations

* `Papers.arxiv_2410_00221.OrderedDraw`: ordered draws $\mathcal{A}_I^K = \mathrm{Fin}\,K \to
  \mathrm{Fin}\,I$ of size $K$ with replacement from $I$ objects.
* `Papers.arxiv_2410_00221.instMulActionOrderedDraw`: left action of $S_K$ on ordered draws
  given by $(\sigma \cdot X)_k = X_{\sigma^{-1}(k)}$.
* `Papers.arxiv_2410_00221.UnorderedDraw`: unordered draws $\mathcal{G}_I^K = \mathcal{A}_I^K /
  S_K$ as the orbit quotient, with `Fintype`, `DecidableEq`, and `Inhabited` instances.
* `Papers.arxiv_2410_00221.CountVector`, `Papers.arxiv_2410_00221.orderedDrawCount`,
  `Papers.arxiv_2410_00221.countVec`, `Papers.arxiv_2410_00221.unorderedDrawEquivCountVector`,
  `Papers.arxiv_2410_00221.unorderedDrawEquivSym`: unique count-vector representation
  $\mathbf{g} = (g^{(1)}, \dots, g^{(I)})$ with $\sum_{i=1}^I g^{(i)} = K$, and canonical
  bijections $\mathcal{G}_I^K \simeq \mathrm{CountVector}\,I\,K \simeq
  \mathrm{Sym}\,(\mathrm{Fin}\,I)\,K$.
* `Papers.arxiv_2410_00221.dissimilarityOrd`, `Papers.arxiv_2410_00221.dissimilarityVec`,
  `Papers.arxiv_2410_00221.dissimilarity`: the dissimilarity measure $\mathcal{D}$ on pairs of
  unordered draws and count vectors.
* `Papers.arxiv_2410_00221.dissimilarity_eq_vec`, `Papers.arxiv_2410_00221.dissimilarity_symm`,
  `Papers.arxiv_2410_00221.dissimilarity_nonneg`,
  `Papers.arxiv_2410_00221.dissimilarity_le_one`,
  `Papers.arxiv_2410_00221.dissimilarity_range_grid`,
  `Papers.arxiv_2410_00221.dissimilarity_not_metric`,
  `Papers.arxiv_2410_00221.dissimilarity_eq_zero_iff`,
  `Papers.arxiv_2410_00221.dissimilarity_eq_one_iff`: fundamental properties of $\mathcal{D}$.
* `Papers.arxiv_2410_00221.table1_countVectors`,
  `Papers.arxiv_2410_00221.table1_row1_dissimilarity` through
  `Papers.arxiv_2410_00221.table1_row7_dissimilarity`,
  `Papers.arxiv_2410_00221.table1_dissimilarities`: exact verification of all seven pairs in
  Table 1 for $K = 2, I = 4$.

## Source correspondence

* `main-arxivVersion.tex`:
  * Section `\label{sec:notation}` (`\mathcal{A}_I^K`, $\mathcal{G}_I^K$, count vectors
    $\mathbf{g}$, eqs. `\eqref{eq:dg1g2}` and `(2)`, metric failure, discrete range grid
    $\{0, 1/K^2, \dots, 1\}$, and extrema $\mathcal{D} = 0$ and $\mathcal{D} = 1$, lines 76–101)
  * Table `\label{tab:example-draws}` (seven example pairs for $K = 2, I = 4$, lines 103–118)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_00221

/-! ### 1. Ordered and Unordered Draws -/

section Draws

/-- An ordered draw of size $K$ with replacement from the $I$-element set $\mathrm{Fin}\,I$,
representing $\mathcal{A}_I^K$. -/
@[ext]
structure OrderedDraw (I K : ℕ) where
  /-- Constructor wrapping a sequence `Fin K → Fin I` as an ordered draw. -/
  ofFun ::
  /-- The underlying sequence of $K$ drawn objects in $\mathrm{Fin}\,I$. -/
  toFun : Fin K → Fin I
  deriving DecidableEq

instance instDFunLikeOrderedDraw (I K : ℕ) :
    DFunLike (OrderedDraw I K) (Fin K) (fun _ => Fin I) where
  coe := OrderedDraw.toFun
  coe_injective _ _ h := OrderedDraw.ext h

@[simp]
theorem orderedDraw_coe_ofFun {I K : ℕ} (f : Fin K → Fin I) (k : Fin K) :
    (OrderedDraw.ofFun f) k = f k :=
  rfl

instance instFintypeOrderedDraw (I K : ℕ) : Fintype (OrderedDraw I K) :=
  Fintype.ofEquiv (Fin K → Fin I)
    { toFun := OrderedDraw.ofFun, invFun := OrderedDraw.toFun,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

instance instInhabitedOrderedDraw (I K : ℕ) [NeZero I] : Inhabited (OrderedDraw I K) :=
  ⟨⟨fun _ => 0⟩⟩

/-- Canonical equivalence between `OrderedDraw I K` and `Fin K → Fin I`. -/
def orderedDrawEquivFun (I K : ℕ) : OrderedDraw I K ≃ (Fin K → Fin I) where
  toFun := OrderedDraw.toFun
  invFun := OrderedDraw.ofFun
  left_inv _ := rfl
  right_inv _ := rfl

/-- Left group action of the symmetric group $S_K$ on ordered draws $\mathcal{A}_I^K$ given by
$(\sigma \cdot X)_k = X_{\sigma^{-1}(k)}$. -/
instance instMulActionOrderedDraw (I K : ℕ) :
    MulAction (Equiv.Perm (Fin K)) (OrderedDraw I K) where
  smul σ X := ⟨fun k => X (σ⁻¹ k)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp]
theorem perm_smul_orderedDraw_apply {I K : ℕ} (σ : Equiv.Perm (Fin K))
    (X : OrderedDraw I K) (k : Fin K) : (σ • X) k = X (σ⁻¹ k) :=
  rfl

/-- The space of unordered draws of size $K$ with replacement from $\mathrm{Fin}\,I$, defined as
the quotient $\mathcal{G}_I^K = \mathcal{A}_I^K / S_K$. -/
def UnorderedDraw (I K : ℕ) : Type :=
  Quotient (MulAction.orbitRel (Equiv.Perm (Fin K)) (OrderedDraw I K))

/-- Canonical quotient map sending an ordered draw $X \in \mathcal{A}_I^K$ to its unordered draw
$[X] \in \mathcal{G}_I^K$. -/
def toUnorderedDraw {I K : ℕ} (X : OrderedDraw I K) : UnorderedDraw I K :=
  Quotient.mk'' X

@[simp]
theorem toUnorderedDraw_smul {I K : ℕ} (σ : Equiv.Perm (Fin K)) (X : OrderedDraw I K) :
    toUnorderedDraw (σ • X) = toUnorderedDraw X :=
  Quotient.sound ⟨σ, rfl⟩

theorem toUnorderedDraw_eq_iff {I K : ℕ} {X₁ X₂ : OrderedDraw I K} :
    toUnorderedDraw X₁ = toUnorderedDraw X₂ ↔ ∃ σ : Equiv.Perm (Fin K), σ • X₁ = X₂ := by
  constructor
  · intro h
    rcases Quotient.exact h with ⟨σ, hσ⟩
    exact ⟨σ⁻¹, by rw [← hσ, inv_smul_smul]⟩
  · rintro ⟨σ, rfl⟩
    exact (toUnorderedDraw_smul σ X₁).symm

/-- Induction principle for `UnorderedDraw I K` along `toUnorderedDraw`. -/
theorem unorderedDraw_ind {I K : ℕ} {motive : UnorderedDraw I K → Prop}
    (h : ∀ X : OrderedDraw I K, motive (toUnorderedDraw X)) (G : UnorderedDraw I K) :
    motive G :=
  Quotient.ind h G

/-- Binary induction principle for pairs in `UnorderedDraw I K` along `toUnorderedDraw`. -/
theorem unorderedDraw_ind₂ {I K : ℕ} {motive : UnorderedDraw I K → UnorderedDraw I K → Prop}
    (h : ∀ X₁ X₂ : OrderedDraw I K, motive (toUnorderedDraw X₁) (toUnorderedDraw X₂))
    (G₁ G₂ : UnorderedDraw I K) : motive G₁ G₂ :=
  Quotient.inductionOn₂ G₁ G₂ h

instance instDecidableEqUnorderedDraw (I K : ℕ) : DecidableEq (UnorderedDraw I K) :=
  let _ : DecidableRel (MulAction.orbitRel (Equiv.Perm (Fin K)) (OrderedDraw I K)).r :=
    fun X₁ X₂ =>
      decidable_of_iff (∃ σ : Equiv.Perm (Fin K), ∀ k : Fin K, (σ • X₂) k = X₁ k)
        ⟨fun ⟨σ, h⟩ => ⟨σ, OrderedDraw.ext (funext h)⟩,
         fun ⟨σ, h⟩ => ⟨σ, fun k => DFunLike.congr_fun h k⟩⟩
  Quotient.decidableEq

instance instFintypeUnorderedDraw (I K : ℕ) : Fintype (UnorderedDraw I K) :=
  let _ : DecidableRel (MulAction.orbitRel (Equiv.Perm (Fin K)) (OrderedDraw I K)).r :=
    fun X₁ X₂ =>
      decidable_of_iff (∃ σ : Equiv.Perm (Fin K), ∀ k : Fin K, (σ • X₂) k = X₁ k)
        ⟨fun ⟨σ, h⟩ => ⟨σ, OrderedDraw.ext (funext h)⟩,
         fun ⟨σ, h⟩ => ⟨σ, fun k => DFunLike.congr_fun h k⟩⟩
  Quotient.fintype _

/-- Default unordered draw obtained by repeating object $0$ when $0 < I$. -/
def defaultUnorderedDraw {I K : ℕ} (hI : 0 < I) : UnorderedDraw I K :=
  toUnorderedDraw ⟨fun _ => ⟨0, hI⟩⟩

instance instInhabitedUnorderedDraw (I K : ℕ) [NeZero I] : Inhabited (UnorderedDraw I K) :=
  ⟨toUnorderedDraw ⟨fun _ => 0⟩⟩

end Draws

/-! ### 2. Count Vectors and Canonical Equivalences -/

section CountVectors

/-- Count vector $\mathbf{g} = (g^{(1)}, \dots, g^{(I)}) \in \mathbb{N}^I$ with
$\sum_{i=1}^I g^{(i)} = K$, uniquely representing an unordered draw $G \in \mathcal{G}_I^K$. -/
@[ext]
structure CountVector (I K : ℕ) where
  /-- Multiplicity $g^{(i)}$ of object $i \in \mathrm{Fin}\,I$ in the draw. -/
  count : Fin I → ℕ
  /-- The multiplicities sum to the total draw size $K$. -/
  sum_eq : ∑ i : Fin I, count i = K

instance instDFunLikeCountVector (I K : ℕ) :
    DFunLike (CountVector I K) (Fin I) (fun _ => ℕ) where
  coe g := g.count
  coe_injective _ _ h := CountVector.ext h

@[simp]
theorem countVector_coe_apply {I K : ℕ} (g : CountVector I K) (i : Fin I) :
    (g : Fin I → ℕ) i = g.count i :=
  rfl

@[simp]
theorem countVector_sum_eq {I K : ℕ} (g : CountVector I K) : ∑ i : Fin I, g.count i = K :=
  g.sum_eq

theorem countVector_sum_coe {I K : ℕ} (g : CountVector I K) : ∑ i : Fin I, g i = K :=
  g.sum_eq

theorem countVector_count_le {I K : ℕ} (g : CountVector I K) (i : Fin I) : g.count i ≤ K :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq g.sum_eq

instance instDecidableEqCountVector (I K : ℕ) : DecidableEq (CountVector I K)
  | ⟨c₁, _⟩, ⟨c₂, _⟩ =>
    decidable_of_iff (∀ i : Fin I, c₁ i = c₂ i)
      ⟨fun h => by cases funext h; rfl, fun h i => by cases h; rfl⟩

instance instFintypeCountVector (I K : ℕ) : Fintype (CountVector I K) :=
  let e : CountVector I K ≃ { f : Fin I → Fin (K + 1) // ∑ i : Fin I, (f i : ℕ) = K } :=
    { toFun := fun g =>
        ⟨fun i => ⟨g.count i, Nat.lt_succ_of_le (countVector_count_le g i)⟩, g.sum_eq⟩
      invFun := fun f => ⟨fun i => (f.1 i).val, f.2⟩
      left_inv := fun g => by ext i; rfl
      right_inv := fun f => by ext i; rfl }
  Fintype.ofEquiv _ e.symm

instance instInhabitedCountVector (I K : ℕ) [NeZero I] : Inhabited (CountVector I K) where
  default :=
    { count := fun i => if i = 0 then K else 0
      sum_eq := by simp }

/-- Count vector of an ordered draw $X \in \mathcal{A}_I^K$, recording for each object
$i \in \mathrm{Fin}\,I$ the number of indices $k \in \mathrm{Fin}\,K$ with $X_k = i$. -/
def orderedDrawCount {I K : ℕ} (X : OrderedDraw I K) : CountVector I K where
  count i := (Finset.univ.filter fun k : Fin K => X k = i).card
  sum_eq :=
    (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm.trans
      (Fintype.card_fin K)

@[simp]
theorem orderedDrawCount_apply {I K : ℕ} (X : OrderedDraw I K) (i : Fin I) :
    (orderedDrawCount X).count i = (Finset.univ.filter fun k : Fin K => X k = i).card :=
  rfl

@[simp]
theorem orderedDrawCount_smul {I K : ℕ} (σ : Equiv.Perm (Fin K)) (X : OrderedDraw I K) :
    orderedDrawCount (σ • X) = orderedDrawCount X := by
  ext i
  simp only [orderedDrawCount_apply]
  refine Finset.card_bij (fun k _ => σ⁻¹ k) ?_ ?_ ?_
  · intro k hk
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, perm_smul_orderedDraw_apply]
      using hk
  · intro k₁ _ k₂ _ h
    exact σ⁻¹.injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨σ k, by simp [perm_smul_orderedDraw_apply, hk], σ.symm_apply_apply k⟩

/-- Canonical map sending an unordered draw $G \in \mathcal{G}_I^K$ to its count vector
$\mathbf{g} \in \mathrm{CountVector}\,I\,K$. -/
def countVec {I K : ℕ} : UnorderedDraw I K → CountVector I K :=
  Quotient.lift orderedDrawCount fun _ _ ⟨σ, hσ⟩ => by
    rw [← hσ, orderedDrawCount_smul]

@[simp]
theorem countVec_toUnorderedDraw {I K : ℕ} (X : OrderedDraw I K) :
    countVec (toUnorderedDraw X) = orderedDrawCount X :=
  rfl

/-- Canonical list of length $K$ over $\mathrm{Fin}\,I$ obtained by repeating each $i$ according
to `g.count i`. -/
def canonicalDrawList {I K : ℕ} (g : CountVector I K) : List (Fin I) :=
  (List.finRange I).flatMap fun i => List.replicate (g.count i) i

theorem canonicalDrawList_length {I K : ℕ} (g : CountVector I K) :
    (canonicalDrawList g).length = K := by
  rw [canonicalDrawList, List.length_flatMap]
  simp only [List.length_replicate]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  exact g.sum_eq

private lemma count_flatMap_replicate {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (f : α → ℕ) (a : α) :
    ((l.flatMap fun x => List.replicate (f x) x).count a) = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.count_append, ih hl.2, List.count_replicate]
    by_cases hab : a = b
    · subst hab
      simp [hl.1]
    · have hne : (b == a) = false := beq_false_of_ne (Ne.symm hab)
      simp [hne, hab]

theorem canonicalDrawList_count {I K : ℕ} (g : CountVector I K) (i : Fin I) :
    (canonicalDrawList g).count i = g.count i := by
  rw [canonicalDrawList, count_flatMap_replicate _ (List.nodup_finRange I)]
  simp [List.mem_finRange]

private lemma card_filter_eq_count_ofFn {I K : ℕ} (X : OrderedDraw I K) (i : Fin I) :
    (Finset.univ.filter fun k : Fin K => X k = i).card = (List.ofFn X).count i := by
  rw [Finset.card_filter]
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.count_cons]
    have hrest :
        (∑ k : Fin n, if X k.succ = i then 1 else 0) =
          (List.ofFn (fun k : Fin n => X k.succ)).count i :=
      ih ⟨fun k => X k.succ⟩
    rw [hrest, add_comm]
    congr 1
    by_cases h : X 0 = i
    · simp [h]
    · have hne : (X 0 == i) = false := beq_false_of_ne h
      simp [h, hne]

/-- Canonical ordered draw representative in $\mathcal{A}_I^K$ associated to a count vector
$\mathbf{g} \in \mathrm{CountVector}\,I\,K$. -/
def orderedDrawOfCountVector {I K : ℕ} (g : CountVector I K) : OrderedDraw I K :=
  ⟨fun k => (canonicalDrawList g)[k.val]'(by rw [canonicalDrawList_length]; exact k.isLt)⟩

theorem orderedDrawCount_orderedDrawOfCountVector {I K : ℕ} (g : CountVector I K) :
    orderedDrawCount (orderedDrawOfCountVector g) = g := by
  ext i
  rw [orderedDrawCount_apply, card_filter_eq_count_ofFn]
  have hofFn : List.ofFn (orderedDrawOfCountVector g) = canonicalDrawList g := by
    refine List.ext_getElem (by simp [canonicalDrawList_length]) fun m hm₁ hm₂ => ?_
    simp [orderedDrawOfCountVector]
  rw [hofFn, canonicalDrawList_count]

private theorem toUnorderedDraw_eq_of_orderedDrawCount_eq {I K : ℕ}
    {X₁ X₂ : OrderedDraw I K} (h : orderedDrawCount X₁ = orderedDrawCount X₂) :
    toUnorderedDraw X₁ = toUnorderedDraw X₂ := by
  rw [toUnorderedDraw_eq_iff]
  have hcard : ∀ i : Fin I,
      Fintype.card {k : Fin K // X₁ k = i} = Fintype.card {k : Fin K // X₂ k = i} := by
    intro i
    have hi := congrArg (fun g : CountVector I K => g.count i) h
    rw [orderedDrawCount_apply, orderedDrawCount_apply] at hi
    simpa only [Fintype.card_subtype] using hi
  let e : ∀ i : Fin I, {k : Fin K // X₁ k = i} ≃ {k : Fin K // X₂ k = i} :=
    fun i => Fintype.equivOfCardEq (hcard i)
  let τ : Equiv.Perm (Fin K) :=
    (Equiv.sigmaFiberEquiv X₁).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv X₂))
  refine ⟨τ, OrderedDraw.ext (funext fun m => ?_)⟩
  change (τ • X₁) m = X₂ m
  rw [perm_smul_orderedDraw_apply]
  have hm : X₂ (τ (τ⁻¹ m)) = X₁ (τ⁻¹ m) := (e (X₁ (τ⁻¹ m)) ⟨τ⁻¹ m, rfl⟩).2
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hm
  exact hm.symm

/-- Canonical equivalence $\mathcal{G}_I^K \simeq \mathrm{CountVector}\,I\,K$ between unordered
draws of size $K$ from $I$ objects and $I$-dimensional nonnegative integer vectors summing to $K$.
-/
noncomputable def unorderedDrawEquivCountVector (I K : ℕ) :
    UnorderedDraw I K ≃ CountVector I K where
  toFun := countVec
  invFun g := toUnorderedDraw (orderedDrawOfCountVector g)
  left_inv G := by
    induction G using unorderedDraw_ind with
    | h X =>
      exact toUnorderedDraw_eq_of_orderedDrawCount_eq
        (orderedDrawCount_orderedDrawOfCountVector (orderedDrawCount X))
  right_inv g := orderedDrawCount_orderedDrawOfCountVector g

@[simp]
theorem unorderedDrawEquivCountVector_apply {I K : ℕ} (G : UnorderedDraw I K) :
    unorderedDrawEquivCountVector I K G = countVec G :=
  rfl

@[simp]
theorem countVec_unorderedDrawEquivCountVector_symm {I K : ℕ} (g : CountVector I K) :
    countVec ((unorderedDrawEquivCountVector I K).symm g) = g :=
  (unorderedDrawEquivCountVector I K).right_inv g

@[simp]
theorem unorderedDrawEquivCountVector_symm_countVec {I K : ℕ} (G : UnorderedDraw I K) :
    (unorderedDrawEquivCountVector I K).symm (countVec G) = G :=
  (unorderedDrawEquivCountVector I K).left_inv G

theorem countVec_injective {I K : ℕ} : Function.Injective (@countVec I K) :=
  (unorderedDrawEquivCountVector I K).injective

theorem countVec_surjective {I K : ℕ} : Function.Surjective (@countVec I K) :=
  (unorderedDrawEquivCountVector I K).surjective

theorem countVec_bijective {I K : ℕ} : Function.Bijective (@countVec I K) :=
  (unorderedDrawEquivCountVector I K).bijective

/-- Canonical equivalence $\mathrm{CountVector}\,I\,K \simeq \mathrm{Sym}\,(\mathrm{Fin}\,I)\,K$
identifying count vectors summing to $K$ with size-$K$ multisets over $\mathrm{Fin}\,I$. -/
def countVectorEquivSym (I K : ℕ) : CountVector I K ≃ Sym (Fin I) K where
  toFun g := ⟨(canonicalDrawList g : Multiset (Fin I)), by
    rw [Multiset.coe_card, canonicalDrawList_length]⟩
  invFun s :=
    { count := fun i => Multiset.count i (s : Multiset (Fin I))
      sum_eq :=
        (Multiset.sum_count_eq_card fun _ _ => Finset.mem_univ _).trans s.2 }
  left_inv g := by
    ext i
    simp [canonicalDrawList_count]
  right_inv s := by
    apply Sym.ext
    ext i
    simp [canonicalDrawList_count]

@[simp]
theorem count_coe_countVectorEquivSym {I K : ℕ} (g : CountVector I K) (i : Fin I) :
    Multiset.count i (countVectorEquivSym I K g : Multiset (Fin I)) = g.count i := by
  change Multiset.count i (canonicalDrawList g : Multiset (Fin I)) = g.count i
  rw [Multiset.coe_count, canonicalDrawList_count]

@[simp]
theorem countVectorEquivSym_symm_count {I K : ℕ} (s : Sym (Fin I) K) (i : Fin I) :
    ((countVectorEquivSym I K).symm s).count i = Multiset.count i (s : Multiset (Fin I)) :=
  rfl

/-- Canonical equivalence $\mathcal{G}_I^K \simeq \mathrm{Sym}\,(\mathrm{Fin}\,I)\,K$ between
unordered draws of size $K$ from $\mathrm{Fin}\,I$ and Mathlib's $K$th symmetric power. -/
noncomputable def unorderedDrawEquivSym (I K : ℕ) : UnorderedDraw I K ≃ Sym (Fin I) K :=
  (unorderedDrawEquivCountVector I K).trans (countVectorEquivSym I K)

@[simp]
theorem count_coe_unorderedDrawEquivSym {I K : ℕ} (G : UnorderedDraw I K) (i : Fin I) :
    Multiset.count i (unorderedDrawEquivSym I K G : Multiset (Fin I)) = (countVec G).count i := by
  simp [unorderedDrawEquivSym]

/-- Cardinality of the space of unordered draws $\mathcal{G}_I^K$: $|\mathcal{G}_I^K| =
\binom{I + K - 1}{K}$. -/
theorem card_unorderedDraw (I K : ℕ) :
    Fintype.card (UnorderedDraw I K) = (I + K - 1).choose K := by
  rw [Fintype.card_congr (unorderedDrawEquivSym I K), Sym.card_sym_eq_choose, Fintype.card_fin]

end CountVectors

/-! ### 3. Dissimilarity Measure $\mathcal{D}$ -/

section Dissimilarity

/-- Pair-indicator dissimilarity on ordered draws $X_1, X_2 \in \mathcal{A}_I^K$:
$1 - \frac{1}{K^2} \sum_{i, j \in \mathrm{Fin}\,K} \mathbf{1}_{X_1(i) = X_2(j)}$. -/
noncomputable def dissimilarityOrd {I K : ℕ} (X₁ X₂ : OrderedDraw I K) : ℝ :=
  1 - (∑ i : Fin K, ∑ j : Fin K, if X₁ i = X₂ j then (1 : ℝ) else 0) / (K : ℝ) ^ 2

/-- Unfolding lemma for `dissimilarityOrd`. -/
theorem dissimilarityOrd_def {I K : ℕ} (X₁ X₂ : OrderedDraw I K) :
    dissimilarityOrd X₁ X₂ =
      1 - (∑ i : Fin K, ∑ j : Fin K, if X₁ i = X₂ j then (1 : ℝ) else 0) / (K : ℝ) ^ 2 :=
  rfl

/-- Inner-product dissimilarity on count vectors $\mathbf{g}_1, \mathbf{g}_2 \in
\mathrm{CountVector}\,I\,K$: $1 - \frac{1}{K^2} \langle \mathbf{g}_1, \mathbf{g}_2 \rangle$. -/
noncomputable def dissimilarityVec {I K : ℕ} (g₁ g₂ : CountVector I K) : ℝ :=
  1 - (∑ a : Fin I, (g₁.count a : ℝ) * (g₂.count a : ℝ)) / (K : ℝ) ^ 2

theorem dissimilarityOrd_smul {I K : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin K))
    (X₁ X₂ : OrderedDraw I K) :
    dissimilarityOrd (σ₁ • X₁) (σ₂ • X₂) = dissimilarityOrd X₁ X₂ := by
  simp only [dissimilarityOrd, perm_smul_orderedDraw_apply]
  congr 2
  refine Fintype.sum_equiv σ₁⁻¹ _ _ fun i => ?_
  exact Fintype.sum_equiv σ₂⁻¹ _ _ fun j => rfl

/-- Dissimilarity measure $\mathcal{D} : \mathcal{G}_I^K \times \mathcal{G}_I^K \to \mathbb{R}$
between pairs of unordered draws, descending from `dissimilarityOrd`. -/
noncomputable def dissimilarity {I K : ℕ} : UnorderedDraw I K → UnorderedDraw I K → ℝ :=
  Quotient.lift₂ dissimilarityOrd fun _ _ _ _ ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ => by
    rw [← h₁, ← h₂, dissimilarityOrd_smul]

@[simp]
theorem dissimilarity_toUnorderedDraw {I K : ℕ} (X₁ X₂ : OrderedDraw I K) :
    dissimilarity (toUnorderedDraw X₁) (toUnorderedDraw X₂) = dissimilarityOrd X₁ X₂ :=
  rfl

private lemma sum_indicator_eq_sum_count {I K : ℕ} (X₁ X₂ : OrderedDraw I K) :
    (∑ i : Fin K, ∑ j : Fin K, if X₁ i = X₂ j then (1 : ℕ) else 0) =
      ∑ a : Fin I, (orderedDrawCount X₁).count a * (orderedDrawCount X₂).count a := by
  have hterm : ∀ i j : Fin K,
      (if X₁ i = X₂ j then (1 : ℕ) else 0) =
        ∑ a : Fin I, (if X₁ i = a then (1 : ℕ) else 0) * (if X₂ j = a then (1 : ℕ) else 0) := by
    intro i j
    have hsingle := Finset.sum_eq_single (s := Finset.univ)
      (f := fun a : Fin I =>
        (if X₁ i = a then (1 : ℕ) else 0) * (if X₂ j = a then (1 : ℕ) else 0))
      (X₁ i) (fun a _ ha => by simp [ha.symm])
      (fun hmem => (hmem (Finset.mem_univ (X₁ i))).elim)
    rw [hsingle]
    simp [eq_comm]
  simp_rw [hterm]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (M := ℕ) rfl fun a _ => ?_
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  simp_rw [← Finset.card_filter, orderedDrawCount_apply]

/-- Equivalence between the pair-indicator definition and the inner-product definition of
dissimilarity: $\mathcal{D}(G_1, G_2) = 1 - \frac{1}{K^2} \langle \mathbf{g}_1, \mathbf{g}_2
\rangle$. -/
theorem dissimilarity_eq_vec {I K : ℕ} (G₁ G₂ : UnorderedDraw I K) :
    dissimilarity G₁ G₂ = dissimilarityVec (countVec G₁) (countVec G₂) := by
  induction G₁ using unorderedDraw_ind with
  | h X₁ =>
    induction G₂ using unorderedDraw_ind with
    | h X₂ =>
      simp only [dissimilarity_toUnorderedDraw, dissimilarityOrd, dissimilarityVec,
        countVec_toUnorderedDraw]
      congr 2
      have hcast :
          (∑ i : Fin K, ∑ j : Fin K, if X₁ i = X₂ j then (1 : ℝ) else 0) =
            ((∑ i : Fin K, ∑ j : Fin K, if X₁ i = X₂ j then (1 : ℕ) else 0 : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      rw [hcast, sum_indicator_eq_sum_count]
      push_cast
      rfl

/-- Symmetry of `dissimilarityVec`. -/
theorem dissimilarityVec_symm {I K : ℕ} (g₁ g₂ : CountVector I K) :
    dissimilarityVec g₁ g₂ = dissimilarityVec g₂ g₁ := by
  simp only [dissimilarityVec]
  congr 2
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- Symmetry of the dissimilarity measure: $\mathcal{D}(G_1, G_2) = \mathcal{D}(G_2, G_1)$. -/
theorem dissimilarity_symm {I K : ℕ} (G₁ G₂ : UnorderedDraw I K) :
    dissimilarity G₁ G₂ = dissimilarity G₂ G₁ := by
  rw [dissimilarity_eq_vec, dissimilarity_eq_vec, dissimilarityVec_symm]

/-- For $K > 0$, the dissimilarity $\mathcal{D}(G_1, G_2)$ takes values in the discrete grid
$\{m / K^2 \mid 0 \le m \le K^2\}$. -/
theorem dissimilarity_range_grid {I K : ℕ} (hK : 0 < K) (G₁ G₂ : UnorderedDraw I K) :
    ∃ m : ℕ, m ≤ K ^ 2 ∧ dissimilarity G₁ G₂ = (m : ℝ) / (K : ℝ) ^ 2 := by
  induction G₁ using unorderedDraw_ind with
  | h X₁ =>
    induction G₂ using unorderedDraw_ind with
    | h X₂ =>
      let c : ℕ := ∑ i : Fin K, ∑ j : Fin K, if X₁ i = X₂ j then (1 : ℕ) else 0
      have hc_le : c ≤ K ^ 2 := by
        calc
          c ≤ ∑ _i : Fin K, ∑ _j : Fin K, (1 : ℕ) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs <;> omega
          _ = K ^ 2 := by simp [sq]
      refine ⟨K ^ 2 - c, Nat.sub_le _ _, ?_⟩
      rw [dissimilarity_toUnorderedDraw, dissimilarityOrd]
      have hK_ne : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hK.ne')
      have hcast_c :
          (∑ i : Fin K, ∑ j : Fin K, if X₁ i = X₂ j then (1 : ℝ) else 0) = (c : ℝ) := by
        dsimp [c]
        push_cast
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      rw [hcast_c, Nat.cast_sub hc_le, Nat.cast_pow, sub_div, div_self hK_ne]

/-- Nonnegativity of dissimilarity: $0 \le \mathcal{D}(G_1, G_2)$ for $K > 0$. -/
theorem dissimilarity_nonneg {I K : ℕ} (hK : 0 < K) (G₁ G₂ : UnorderedDraw I K) :
    0 ≤ dissimilarity G₁ G₂ := by
  obtain ⟨m, _, hm⟩ := dissimilarity_range_grid hK G₁ G₂
  rw [hm]
  positivity

/-- Unit-interval upper bound on dissimilarity: $\mathcal{D}(G_1, G_2) \le 1$ for $K > 0$. -/
theorem dissimilarity_le_one {I K : ℕ} (hK : 0 < K) (G₁ G₂ : UnorderedDraw I K) :
    dissimilarity G₁ G₂ ≤ 1 := by
  obtain ⟨m, hm, h⟩ := dissimilarity_range_grid hK G₁ G₂
  rw [h]
  have hmR : (m : ℝ) ≤ (K : ℝ) ^ 2 := by
    simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hm
  exact div_le_one_of_le₀ hmR (sq_nonneg (K : ℝ))

/-- Failure of the identity-of-indiscernibles axiom: for $K \ge 2$ and $I \ge 2$, there exists an
unordered draw $G \in \mathcal{G}_I^K$ with $\mathcal{D}(G, G) \ne 0$. -/
theorem dissimilarity_not_metric {I K : ℕ} (hK : 2 ≤ K) (hI : 2 ≤ I) :
    ∃ G : UnorderedDraw I K, dissimilarity G G ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hK
  let a₀ : Fin I := ⟨0, by omega⟩
  let a₁ : Fin I := ⟨1, by omega⟩
  have ha_ne : a₀ ≠ a₁ := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  let X : OrderedDraw I (n + 2) := ⟨fun k => if k.val = 0 then a₀ else a₁⟩
  have hX0 : X 0 = a₀ := by simp [X]
  have hXs : ∀ i : Fin (n + 1), X i.succ = a₁ := by
    intro i
    simp [X]
  refine ⟨toUnorderedDraw X, ?_⟩
  rw [dissimilarity_toUnorderedDraw, dissimilarityOrd]
  have hsum :
      (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), if X i = X j then (1 : ℝ) else 0) =
        1 + ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_succ]
    simp_rw [hX0, hXs]
    have hrow0 :
        (∑ j : Fin (n + 2), if a₀ = X j then (1 : ℝ) else 0) = 1 := by
      rw [Fin.sum_univ_succ]
      simp only [hX0, hXs, ↓reduceIte, ha_ne, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_zero, add_zero]
    have hrows :
        (∑ _i : Fin (n + 1), ∑ j : Fin (n + 2), if a₁ = X j then (1 : ℝ) else 0) =
          ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      have hrow1 :
          (∑ j : Fin (n + 2), if a₁ = X j then (1 : ℝ) else 0) = ((n + 1 : ℕ) : ℝ) := by
        rw [Fin.sum_univ_succ]
        simp only [hX0, hXs, ha_ne.symm, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, zero_add]
      simp only [hrow1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrow0, hrows]
  rw [hsum]
  have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 - (1 + ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    push_cast
    nlinarith
  have hden : ((n + 2 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
  intro heq
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hden] at heq
  linarith

private lemma countVector_eq_single_of_mul_sum_eq_sq {I K : ℕ}
    (g₁ g₂ : CountVector I K) (hsum : ∑ a : Fin I, g₁.count a * g₂.count a = K ^ 2)
    {i : Fin I} (hi : g₁.count i ≠ 0) :
    ∀ a : Fin I, g₂.count a = if a = i then K else 0 := by
  have hcomp :
      (∑ a : Fin I, g₁.count a * (K - g₂.count a)) +
        ∑ a : Fin I, g₁.count a * g₂.count a = K ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ a : Fin I,
        g₁.count a * (K - g₂.count a) + g₁.count a * g₂.count a = g₁.count a * K := by
      intro a
      rw [← mul_add, Nat.sub_add_cancel (countVector_count_le g₂ a)]
    simp_rw [hterm, ← Finset.sum_mul, g₁.sum_eq, sq]
  rw [hsum, Nat.add_eq_right] at hcomp
  have hzero := Finset.sum_eq_zero_iff.mp hcomp
  have hi_sub : g₁.count i * (K - g₂.count i) = 0 := hzero i (Finset.mem_univ i)
  have hi₂ : g₂.count i = K := by
    rcases mul_eq_zero.mp hi_sub with h0 | hsub
    · exact (hi h0).elim
    · exact Nat.le_antisymm (countVector_count_le g₂ i) (Nat.sub_eq_zero_iff_le.mp hsub)
  intro a
  split_ifs with ha
  · subst ha; exact hi₂
  · have hle : g₂.count i + g₂.count a ≤ ∑ b : Fin I, g₂.count b :=
      Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        (Finset.mem_univ a) (Ne.symm ha)
    rw [g₂.sum_eq, hi₂] at hle
    omega

/-- Characterization of minimum dissimilarity $\mathcal{D}(\mathbf{g}_1, \mathbf{g}_2) = 0$
for $K > 0$: achieved if and only if $\mathbf{g}_1 = \mathbf{g}_2 = K \mathbf{e}_i$ for some
$i \in \mathrm{Fin}\,I$. -/
theorem dissimilarity_eq_zero_iff {I K : ℕ} (hK : 0 < K) (g₁ g₂ : CountVector I K) :
    dissimilarityVec g₁ g₂ = 0 ↔
      ∃ i : Fin I,
        (∀ a : Fin I, g₁.count a = if a = i then K else 0) ∧
        (∀ a : Fin I, g₂.count a = if a = i then K else 0) := by
  have hden : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hK.ne')
  rw [dissimilarityVec, sub_eq_zero, eq_comm, div_eq_one_iff_eq hden]
  have hcast :
      (∑ a : Fin I, (g₁.count a : ℝ) * (g₂.count a : ℝ)) = (K : ℝ) ^ 2 ↔
        ∑ a : Fin I, g₁.count a * g₂.count a = K ^ 2 := by
    have h1 :
        (∑ a : Fin I, (g₁.count a : ℝ) * (g₂.count a : ℝ)) =
          ((∑ a : Fin I, g₁.count a * g₂.count a : ℕ) : ℝ) := by
      push_cast
      rfl
    have h2 : (K : ℝ) ^ 2 = ((K ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    rw [h1, h2, Nat.cast_inj]
  rw [hcast]
  constructor
  · intro hsum
    have hne_sum : ∑ a : Fin I, g₁.count a ≠ 0 := by rw [g₁.sum_eq]; exact hK.ne'
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
    have hg₂ := countVector_eq_single_of_mul_sum_eq_sq g₁ g₂ hsum hi
    have hi₂ : g₂.count i ≠ 0 := by
      rw [hg₂ i, ite_eq_left rfl]
      exact hK.ne'
    have hsum' : ∑ a : Fin I, g₂.count a * g₁.count a = K ^ 2 := by
      simpa only [mul_comm] using hsum
    have hg₁ := countVector_eq_single_of_mul_sum_eq_sq g₂ g₁ hsum' hi₂
    exact ⟨i, hg₁, hg₂⟩
  · rintro ⟨i, hg₁, hg₂⟩
    have hprod : ∀ a : Fin I, g₁.count a * g₂.count a = if a = i then K ^ 2 else 0 := by
      intro a
      rw [hg₁ a, hg₂ a]
      split_ifs <;> simp [sq]
    simp_rw [hprod]
    simp

/-- Characterization of maximum dissimilarity $\mathcal{D}(\mathbf{g}_1, \mathbf{g}_2) = 1$
for $K > 0$: achieved if and only if $\mathbf{g}_1$ and $\mathbf{g}_2$ have disjoint supports. -/
theorem dissimilarity_eq_one_iff {I K : ℕ} (hK : 0 < K) (g₁ g₂ : CountVector I K) :
    dissimilarityVec g₁ g₂ = 1 ↔ ∀ i : Fin I, g₁.count i = 0 ∨ g₂.count i = 0 := by
  have hden : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hK.ne')
  rw [dissimilarityVec, sub_eq_self, div_eq_zero_iff, or_iff_left hden]
  have hcast :
      (∑ i : Fin I, (g₁.count i : ℝ) * (g₂.count i : ℝ)) =
        ((∑ i : Fin I, g₁.count i * g₂.count i : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, Nat.cast_eq_zero, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero]

/-- Characterization of $\mathcal{D}(G_1, G_2) = 0$ on `UnorderedDraw I K` for $K > 0$. -/
theorem dissimilarity_unordered_eq_zero_iff {I K : ℕ} (hK : 0 < K)
    (G₁ G₂ : UnorderedDraw I K) :
    dissimilarity G₁ G₂ = 0 ↔
      ∃ i : Fin I,
        (∀ a : Fin I, (countVec G₁).count a = if a = i then K else 0) ∧
        (∀ a : Fin I, (countVec G₂).count a = if a = i then K else 0) := by
  rw [dissimilarity_eq_vec]
  exact dissimilarity_eq_zero_iff hK (countVec G₁) (countVec G₂)

/-- Characterization of $\mathcal{D}(G_1, G_2) = 1$ on `UnorderedDraw I K` for $K > 0$. -/
theorem dissimilarity_unordered_eq_one_iff {I K : ℕ} (hK : 0 < K)
    (G₁ G₂ : UnorderedDraw I K) :
    dissimilarity G₁ G₂ = 1 ↔
      ∀ i : Fin I, (countVec G₁).count i = 0 ∨ (countVec G₂).count i = 0 := by
  rw [dissimilarity_eq_vec]
  exact dissimilarity_eq_one_iff hK (countVec G₁) (countVec G₂)

end Dissimilarity

/-! ### 4. Worked Examples for $K = 2, I = 4$ (Table 1) -/

section Table1Examples

/-- Ordered draw $(a, b) \in \mathcal{A}_4^2$ of size $2$ from $4$ objects. -/
def examplePairDraw (a b : Fin 4) : OrderedDraw 4 2 :=
  ⟨fun k => if k = 0 then a else b⟩

private lemma dissimilarityOrd_examplePairDraw (a b c d : Fin 4) :
    dissimilarityOrd (examplePairDraw a b) (examplePairDraw c d) =
      1 - ((if a = c then (1 : ℝ) else 0) + (if a = d then 1 else 0) +
        (if b = c then 1 else 0) + (if b = d then 1 else 0)) / 4 := by
  simp only [dissimilarityOrd, examplePairDraw, Fin.sum_univ_two]
  norm_num
  ring

/-- Four-dimensional natural-number vector $(a, b, c, d)$ for Table 1 count representations. -/
def exampleVec4 (a b c d : ℕ) : Fin 4 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private lemma count_examplePairDraw (a b i : Fin 4) :
    (countVec (toUnorderedDraw (examplePairDraw a b))).count i =
      (if a = i then 1 else 0) + (if b = i then 1 else 0) := by
  rw [countVec_toUnorderedDraw, orderedDrawCount_apply, Finset.card_filter, Fin.sum_univ_two]
  simp [examplePairDraw]

/-- Verification of the six distinct count vectors $\mathbf{g} \in \mathrm{CountVector}\,4\,2$
appearing in Table 1: $(2,0,0,0)$, $(1,1,0,0)$, $(0,2,0,0)$, $(0,1,1,0)$, $(1,0,1,0)$, and
$(0,0,1,1)$. -/
theorem table1_countVectors :
    (countVec (toUnorderedDraw (examplePairDraw 0 0))).count = exampleVec4 2 0 0 0 ∧
    (countVec (toUnorderedDraw (examplePairDraw 0 1))).count = exampleVec4 1 1 0 0 ∧
    (countVec (toUnorderedDraw (examplePairDraw 1 1))).count = exampleVec4 0 2 0 0 ∧
    (countVec (toUnorderedDraw (examplePairDraw 1 2))).count = exampleVec4 0 1 1 0 ∧
    (countVec (toUnorderedDraw (examplePairDraw 0 2))).count = exampleVec4 1 0 1 0 ∧
    (countVec (toUnorderedDraw (examplePairDraw 2 3))).count = exampleVec4 0 0 1 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext i
      rw [count_examplePairDraw]
      fin_cases i <;> simp [exampleVec4]

/-- Table 1, Row 1: $\mathcal{D}(A_1 A_1, A_1 A_1) = 0$. -/
theorem table1_row1_dissimilarity :
    dissimilarity (toUnorderedDraw (examplePairDraw 0 0))
      (toUnorderedDraw (examplePairDraw 0 0)) = 0 := by
  rw [dissimilarity_toUnorderedDraw, dissimilarityOrd_examplePairDraw]
  norm_num

/-- Table 1, Row 2: $\mathcal{D}(A_1 A_1, A_1 A_2) = 1/2$. -/
theorem table1_row2_dissimilarity :
    dissimilarity (toUnorderedDraw (examplePairDraw 0 0))
      (toUnorderedDraw (examplePairDraw 0 1)) = 1 / 2 := by
  rw [dissimilarity_toUnorderedDraw, dissimilarityOrd_examplePairDraw]
  norm_num

/-- Table 1, Row 3: $\mathcal{D}(A_1 A_1, A_2 A_2) = 1$. -/
theorem table1_row3_dissimilarity :
    dissimilarity (toUnorderedDraw (examplePairDraw 0 0))
      (toUnorderedDraw (examplePairDraw 1 1)) = 1 := by
  rw [dissimilarity_toUnorderedDraw, dissimilarityOrd_examplePairDraw]
  norm_num

/-- Table 1, Row 4: $\mathcal{D}(A_1 A_1, A_2 A_3) = 1$. -/
theorem table1_row4_dissimilarity :
    dissimilarity (toUnorderedDraw (examplePairDraw 0 0))
      (toUnorderedDraw (examplePairDraw 1 2)) = 1 := by
  rw [dissimilarity_toUnorderedDraw, dissimilarityOrd_examplePairDraw]
  norm_num

/-- Table 1, Row 5: $\mathcal{D}(A_1 A_2, A_1 A_2) = 1/2$. -/
theorem table1_row5_dissimilarity :
    dissimilarity (toUnorderedDraw (examplePairDraw 0 1))
      (toUnorderedDraw (examplePairDraw 0 1)) = 1 / 2 := by
  rw [dissimilarity_toUnorderedDraw, dissimilarityOrd_examplePairDraw]
  norm_num

/-- Table 1, Row 6: $\mathcal{D}(A_1 A_2, A_1 A_3) = 3/4$. -/
theorem table1_row6_dissimilarity :
    dissimilarity (toUnorderedDraw (examplePairDraw 0 1))
      (toUnorderedDraw (examplePairDraw 0 2)) = 3 / 4 := by
  rw [dissimilarity_toUnorderedDraw, dissimilarityOrd_examplePairDraw]
  norm_num

/-- Table 1, Row 7: $\mathcal{D}(A_1 A_2, A_3 A_4) = 1$. -/
theorem table1_row7_dissimilarity :
    dissimilarity (toUnorderedDraw (examplePairDraw 0 1))
      (toUnorderedDraw (examplePairDraw 2 3)) = 1 := by
  rw [dissimilarity_toUnorderedDraw, dissimilarityOrd_examplePairDraw]
  norm_num

/-- Combined verification of all seven dissimilarity values in Table 1 for $K = 2, I = 4$:
$0, 1/2, 1, 1, 1/2, 3/4, 1$. -/
theorem table1_dissimilarities :
    dissimilarity (toUnorderedDraw (examplePairDraw 0 0))
      (toUnorderedDraw (examplePairDraw 0 0)) = 0 ∧
    dissimilarity (toUnorderedDraw (examplePairDraw 0 0))
      (toUnorderedDraw (examplePairDraw 0 1)) = 1 / 2 ∧
    dissimilarity (toUnorderedDraw (examplePairDraw 0 0))
      (toUnorderedDraw (examplePairDraw 1 1)) = 1 ∧
    dissimilarity (toUnorderedDraw (examplePairDraw 0 0))
      (toUnorderedDraw (examplePairDraw 1 2)) = 1 ∧
    dissimilarity (toUnorderedDraw (examplePairDraw 0 1))
      (toUnorderedDraw (examplePairDraw 0 1)) = 1 / 2 ∧
    dissimilarity (toUnorderedDraw (examplePairDraw 0 1))
      (toUnorderedDraw (examplePairDraw 0 2)) = 3 / 4 ∧
    dissimilarity (toUnorderedDraw (examplePairDraw 0 1))
      (toUnorderedDraw (examplePairDraw 2 3)) = 1 :=
  ⟨table1_row1_dissimilarity, table1_row2_dissimilarity, table1_row3_dissimilarity,
    table1_row4_dissimilarity, table1_row5_dissimilarity, table1_row6_dissimilarity,
    table1_row7_dissimilarity⟩

end Table1Examples

end Papers.arxiv_2410_00221
