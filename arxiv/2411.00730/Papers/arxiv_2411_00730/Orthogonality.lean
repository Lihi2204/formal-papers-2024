module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Quasimodules over bounded lattices", arXiv:2411.00730,
https://arxiv.org/abs/2411.00730. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Lattice.ModularHeightTwo
public import PaperLib.Order.Lattice.ZeroDistributive
public import Papers.arxiv_2411_00730.Defs

import Mathlib.Order.CompleteLattice.Defs

/-!
# Inner Products, Orthogonality, and Closed Subquasimodules

This module formalizes the inner product, orthogonality relation, orthogonal complements,
orthogonal bases, $0$-distributive subquasimodule closure, and the complete lattice of closed
subquasimodules for quasimodules over bounded lattices.

## Main declarations

- `CanonicalQuasimodule.inner`, `CanonicalQuasimodule.inner_def`, `CanonicalQuasimodule.inner_comm`,
  `CanonicalQuasimodule.inner_bot_left`, `CanonicalQuasimodule.inner_bot_right`,
  `CanonicalQuasimodule.inner_self_eq_bot_iff`, `CanonicalQuasimodule.inner_eq_bot_iff_disjoint`:
  inner product on canonical quasimodules over a complete lattice and its equivalence with
  disjointness.
- `CanonicalQuasimodule.orth_iff_forall`, `Quasimodule.orthComp`,
  `Quasimodule.orthComp_eq_upperPolar`, `Quasimodule.orthCompVec`, `Quasimodule.IsOrthogonalSet`,
  `Subquasimodule.IsOrthogonalBasis`: coordinatewise orthogonality without completeness, orthogonal
  companions via `upperPolar Disjoint`, orthogonal sets, and orthogonal bases.
- `CanonicalQuasimodule.eq_of_inner_forall_eq`, `CanonicalQuasimodule.innerFin`,
  `CanonicalQuasimodule.eq_of_inner_basisVec_eq`: non-degeneracy of the inner product on products of
  principal ideals (over complete lattices and over general bounded lattices via finite supports).
- `CanonicalQuasimodule.instIsZeroDistributive`, `IdealQuasimodule.instIsZeroDistributive`,
  `CanonicalQuasimodule.orthCompSub`, `IdealQuasimodule.orthCompSub`: $0$-distributivity of
  canonical products and subquasimodule structure of orthogonal companions.
- `not_isZeroDistributive_modularM_finThree`, `m3IdealFamily`, `m3SubP`,
  `not_add_closed_orthComp_m3SubP`, `m3Basis`, `m3Basis_isOrthogonalBasis`: counterexample over
  $\mathcal{M}_3 \times [0, a]$ showing that $0$-distributivity of every factor cannot be omitted,
  together with its three-element orthogonal basis.
- `Quasimodule.IsClosed`, `Quasimodule.gc_orthComp`, `Quasimodule.subset_orthComp_orthComp`,
  `Quasimodule.orthComp_anti`, `Quasimodule.orthComp_orthComp_orthComp`,
  `Quasimodule.subset_orthComp_iff_subset_orthComp`, `Quasimodule.iInter_orthComp`,
  `Quasimodule.orthComp_orthComp_iInter_subset`, `Quasimodule.univ_orthComp`,
  `Quasimodule.inter_orthComp_subset_singleton_bot`,
  `Quasimodule.inter_orthComp_eq_singleton_bot_of_bot_mem`,
  `Quasimodule.inter_orthComp_eq_singleton_bot_iff`,
  `CanonicalQuasimodule.lem4_iv_counterexample_bool`, `Quasimodule.singleton_bot_orthComp`:
  Galois connection, closure properties, repaired intersection identity, and counterexample.
- `ClosedSubquasimodule`, `ClosedSubquasimodule.instCompleteLattice`, `ClosedSubquasimodule.orth`,
  `ClosedSubquasimodule.orthOrderIso`, `CanonicalQuasimodule.orthClosureSub`,
  `CanonicalQuasimodule.mem_closedSubquasimodule_iff_exists_orthComp`,
  `CanonicalQuasimodule.coe_sSup_closedSubquasimodule`,
  `CanonicalQuasimodule.coe_iSup_closedSubquasimodule`,
  `CanonicalQuasimodule.orthComp_span_eq`,
  `CanonicalQuasimodule.span_sdiff_le_orthCompSub_span` (and `IdealQuasimodule` counterparts):
  complete lattice of closed subquasimodules, antitone involution, and span/orthogonality laws.

## Source correspondence

From `main.tex` (lines 184–348, and line 664):

- Inner product and orthogonality (lines 186–208): `CanonicalQuasimodule.inner`,
  `CanonicalQuasimodule.orth_iff_forall`, `Quasimodule.orthComp`, `Quasimodule.orthCompVec`,
  `Quasimodule.IsOrthogonalSet`, `Subquasimodule.IsOrthogonalBasis`.
- Non-degeneracy lemma (lines 210–216): `CanonicalQuasimodule.eq_of_inner_forall_eq`,
  `CanonicalQuasimodule.eq_of_inner_basisVec_eq`.
- Orthogonal companion as subquasimodule (`\label{prop2}`, lines 220–226):
  `CanonicalQuasimodule.instIsZeroDistributive`, `CanonicalQuasimodule.orthCompSub`,
  `IdealQuasimodule.orthCompSub`.
- Counterexample over $\mathcal{M}_3 \times [0, a]$ (lines 230–266):
  `not_isZeroDistributive_modularM_finThree`, `m3IdealFamily`, `m3SubP`,
  `not_add_closed_orthComp_m3SubP`, `m3Basis`, `m3Basis_isOrthogonalBasis`.
- Closed sets and Galois correspondence (`\label{rem1}`, lines 270–284):
  `Quasimodule.IsClosed`, `Quasimodule.gc_orthComp`, `Quasimodule.subset_orthComp_orthComp`,
  `Quasimodule.orthComp_anti`, `Quasimodule.orthComp_orthComp_orthComp`,
  `Quasimodule.subset_orthComp_iff_subset_orthComp`.
- Elementary orthogonality properties (`\label{lem4}`, lines 288–297, and line 664):
  `Quasimodule.iInter_orthComp`, `Quasimodule.orthComp_orthComp_iInter_subset`,
  `Quasimodule.univ_orthComp`, `Quasimodule.inter_orthComp_subset_singleton_bot`,
  `Quasimodule.inter_orthComp_eq_singleton_bot_of_bot_mem`,
  `Quasimodule.inter_orthComp_eq_singleton_bot_iff`,
  `CanonicalQuasimodule.lem4_iv_counterexample_bool`, `Quasimodule.singleton_bot_orthComp`.
- Closed subquasimodules and complete lattice (`\label{th2}`, lines 319–347):
  `ClosedSubquasimodule`, `ClosedSubquasimodule.instCompleteLattice`, `ClosedSubquasimodule.orth`,
  `ClosedSubquasimodule.orthOrderIso`, `CanonicalQuasimodule.orthClosureSub`,
  `CanonicalQuasimodule.mem_closedSubquasimodule_iff_exists_orthComp`,
  `CanonicalQuasimodule.coe_sSup_closedSubquasimodule`,
  `CanonicalQuasimodule.coe_iSup_closedSubquasimodule`,
  `CanonicalQuasimodule.orthComp_span_eq`,
  `CanonicalQuasimodule.span_sdiff_le_orthCompSub_span`.

-/

@[expose] public section

namespace Papers.arxiv_2411_00730

section IdealAndCanonicalOrderHelpers

namespace IdealQuasimodule

variable {L : Type*} [Lattice L] [OrderBot L] {K : Order.Ideal L}

@[simp, grind =]
theorem zero_eq_bot : (0 : IdealQuasimodule K) = ⊥ := rfl

@[simp, grind =]
theorem add_eq_sup (x y : IdealQuasimodule K) : x + y = x ⊔ y := rfl

/-- Scalar multiplication by any `c : L` is contractive on `IdealQuasimodule K`. -/
theorem smul_le (c : L) (x : IdealQuasimodule K) : c • x ≤ x := inf_le_right

theorem orth_iff {x y : IdealQuasimodule K} : Disjoint x y ↔ x.val ⊓ y.val = ⊥ := by
  rw [disjoint_iff, ← val_inj, val_inf, val_bot]

end IdealQuasimodule

namespace CanonicalQuasimodule

variable {L I : Type*} [Lattice L] [OrderBot L] {K : I → Order.Ideal L}

@[simp]
theorem zero_eq_bot : (0 : CanonicalQuasimodule K) = ⊥ := rfl

@[simp]
theorem add_eq_sup (x y : CanonicalQuasimodule K) : x + y = x ⊔ y := rfl

/-- Scalar multiplication by any `c : L` is contractive on `CanonicalQuasimodule K`. -/
theorem smul_le (c : L) (x : CanonicalQuasimodule K) : c • x ≤ x :=
  fun i ↦ IdealQuasimodule.smul_le c (x i)

/-- Coordinatewise characterization of orthogonality (`Disjoint`) on a canonical quasimodule,
valid over any lattice with bottom without requiring completeness. -/
theorem orth_iff_forall (x y : CanonicalQuasimodule K) :
    Disjoint x y ↔ ∀ i : I, (x i).val ⊓ (y i).val = ⊥ := by
  rw [Pi.disjoint_iff]
  simp only [IdealQuasimodule.orth_iff]

end CanonicalQuasimodule

end IdealAndCanonicalOrderHelpers

section InnerProduct

namespace CanonicalQuasimodule

section CompleteLatticeInner

variable {L I : Type*} [CompleteLattice L] {K : I → Order.Ideal L}

/-- The inner product of two vectors in a canonical quasimodule over a complete lattice `L`,
defined by `⨆ i : I, (x i).val ⊓ (y i).val`. -/
noncomputable def inner (x y : CanonicalQuasimodule K) : L :=
  ⨆ i : I, (x i).val ⊓ (y i).val

theorem inner_def (x y : CanonicalQuasimodule K) :
    inner x y = ⨆ i : I, (x i).val ⊓ (y i).val := rfl

/-- The inner product on a canonical quasimodule is symmetric. -/
theorem inner_comm (x y : CanonicalQuasimodule K) : inner x y = inner y x := by
  simp only [inner_def, inf_comm]

@[simp, grind =]
theorem inner_bot_left (y : CanonicalQuasimodule K) : inner (⊥ : CanonicalQuasimodule K) y = ⊥ := by
  simp [inner_def]

@[simp, grind =]
theorem inner_bot_right (x : CanonicalQuasimodule K) :
    inner x (⊥ : CanonicalQuasimodule K) = ⊥ := by
  simp [inner_def]

/-- The inner product with `0` on the left vanishes. -/
theorem inner_zero_left (y : CanonicalQuasimodule K) : inner (0 : CanonicalQuasimodule K) y = ⊥ :=
  inner_bot_left y

/-- The inner product with `0` on the right vanishes. -/
theorem inner_zero_right (x : CanonicalQuasimodule K) : inner x (0 : CanonicalQuasimodule K) = ⊥ :=
  inner_bot_right x

/-- Two vectors in a canonical quasimodule over a complete lattice have inner product `⊥` if and
only if they are disjoint. -/
theorem inner_eq_bot_iff_disjoint (x y : CanonicalQuasimodule K) :
    inner x y = ⊥ ↔ Disjoint x y := by
  rw [inner_def, iSup_eq_bot, orth_iff_forall]

/-- The inner product `inner x x` vanishes if and only if `x = 0`. -/
theorem inner_self_eq_bot_iff (x : CanonicalQuasimodule K) : inner x x = ⊥ ↔ x = 0 := by
  rw [inner_eq_bot_iff_disjoint, disjoint_self, zero_eq_bot]

end CompleteLatticeInner

section Nondegeneracy

/-- Non-degeneracy of the inner product on a canonical product of principal ideals over a complete
lattice: two vectors having identical inner products with all vectors coincide. -/
theorem eq_of_inner_forall_eq {L I : Type*} [CompleteLattice L] (q : I → L)
    {x y : CanonicalQuasimodule (principalFamily q)}
    (h : ∀ z : CanonicalQuasimodule (principalFamily q), inner x z = inner y z) : x = y := by
  classical
  have hbasis : ∀ (w : CanonicalQuasimodule (principalFamily q)) (i : I),
      inner w (basisVec q i) = (w i).val := by
    intro w i
    refine le_antisymm (iSup_le fun j ↦ ?_) ?_
    · by_cases hji : j = i
      · subst hji; exact inf_le_left
      · simp [basisVec_apply_ne q hji]
    · refine le_trans ?_ (le_iSup (fun j ↦ (w j).val ⊓ (basisVec q i j).val) i)
      rw [basisVec_apply_self, inf_eq_left.2 (Order.Ideal.mem_principal.1 (w i).mem)]
  ext i
  rw [← hbasis x i, ← hbasis y i, h (basisVec q i)]

/-- Finite-support inner product on `CanonicalQuasimodule (principalFamily q)` over an arbitrary
bounded lattice `L`, taking the finite join of coordinate meets over the support of `z`. -/
noncomputable def innerFin {L I : Type*} [Lattice L] [BoundedOrder L] {q : I → L}
    (x : CanonicalQuasimodule (principalFamily q)) (z : finiteSupport q) : L :=
  let := Classical.propDecidable
  ((mem_finiteSupport_iff q z).1 z.mem).toFinset.sup fun i ↦
    (x i).val ⊓ ((z : CanonicalQuasimodule (principalFamily q)) i).val

theorem innerFin_def {L I : Type*} [Lattice L] [BoundedOrder L] {q : I → L}
    (x : CanonicalQuasimodule (principalFamily q)) (z : finiteSupport q) :
    innerFin x z =
      let := Classical.propDecidable
      ((mem_finiteSupport_iff q z).1 z.mem).toFinset.sup fun i ↦
        (x i).val ⊓ ((z : CanonicalQuasimodule (principalFamily q)) i).val := rfl

/-- Evaluating `innerFin` against the `i`-th basis vector recovers the `i`-th coordinate. -/
theorem innerFin_basisVec {L I : Type*} [Lattice L] [BoundedOrder L] (q : I → L)
    (x : CanonicalQuasimodule (principalFamily q)) (i : I) :
    innerFin x (basisVecIn q i) = (x i).val := by
  classical
  rw [innerFin_def]
  set s : Finset I := ((mem_finiteSupport_iff q (basisVecIn q i)).1 (basisVecIn q i).mem).toFinset
  have hs_sub : s ⊆ {i} := by
    intro j hj
    rw [Set.Finite.mem_toFinset] at hj
    simp only [Finset.mem_singleton]
    by_contra hji
    exact hj (by simp [basisVec_apply_ne q hji])
  refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) ?_
  · have hji : j = i := Finset.mem_singleton.1 (hs_sub hj); subst hji; exact inf_le_left
  · by_cases hmem : i ∈ s
    · refine le_trans ?_ (Finset.le_sup hmem)
      simp [inf_eq_left.2 (Order.Ideal.mem_principal.1 (x i).mem)]
    · dsimp only [s] at hmem
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hmem
      have hi0 : (basisVec q i i).val = ⊥ := by
        simpa using congrArg IdealQuasimodule.val hmem
      rw [basisVec_apply_self] at hi0
      have hxle : (x i).val ≤ ⊥ := hi0 ▸ Order.Ideal.mem_principal.1 (x i).mem
      exact hxle.trans bot_le

/-- When `L` is a complete lattice, `innerFin x z` agrees with `inner x z`. -/
theorem innerFin_eq_inner {L I : Type*} [CompleteLattice L] {q : I → L}
    (x : CanonicalQuasimodule (principalFamily q)) (z : finiteSupport q) :
    innerFin x z = inner x (z : CanonicalQuasimodule (principalFamily q)) := by
  classical
  rw [innerFin_def, inner_def]
  refine le_antisymm (Finset.sup_le fun i _ ↦ le_iSup (fun j ↦ (x j).val ⊓
      ((z : CanonicalQuasimodule (principalFamily q)) j).val) i) (iSup_le fun i ↦ ?_)
  by_cases hi : i ∈ ((mem_finiteSupport_iff q z).1 z.mem).toFinset
  · exact Finset.le_sup
      (f := fun j ↦ (x j).val ⊓ ((z : CanonicalQuasimodule (principalFamily q)) j).val)
      (by simpa using hi)
  · rw [Set.Finite.mem_toFinset] at hi
    simp only [Set.mem_ofPred_eq, not_not] at hi
    rw [hi, IdealQuasimodule.val_zero, inf_bot_eq]
    exact bot_le

/-- Over any bounded lattice `L`, vectors in `CanonicalQuasimodule (principalFamily q)` are
uniquely determined by their finite-support inner products against finitely supported vectors. -/
theorem eq_of_inner_basisVec_eq {L I : Type*} [Lattice L] [BoundedOrder L] (q : I → L)
    {x y : CanonicalQuasimodule (principalFamily q)}
    (h : ∀ z : finiteSupport q, innerFin x z = innerFin y z) : x = y := by
  ext i
  rw [← innerFin_basisVec q x i, ← innerFin_basisVec q y i, h (basisVecIn q i)]

end Nondegeneracy

end CanonicalQuasimodule

end InnerProduct

section OrthogonalityBasics

namespace Quasimodule

variable {Q : Type*} [Lattice Q] [OrderBot Q]

/-- The orthogonal companion `A^\perp` of a subset `A : Set Q`, consisting of all elements disjoint
from every element of `A`. -/
def orthComp (A : Set Q) : Set Q := {x : Q | ∀ y ∈ A, Disjoint x y}

theorem orthComp_def (A : Set Q) : orthComp A = {x : Q | ∀ y ∈ A, Disjoint x y} := rfl

@[simp, grind =]
theorem mem_orthComp_iff {A : Set Q} {x : Q} : x ∈ orthComp A ↔ ∀ y ∈ A, Disjoint x y := Iff.rfl

/-- `Quasimodule.orthComp` coincides with `upperPolar Disjoint`. -/
theorem orthComp_eq_upperPolar (A : Set Q) :
    orthComp A = upperPolar (Disjoint : Q → Q → Prop) A := by
  ext x; simp only [mem_orthComp_iff, mem_upperPolar_iff, disjoint_comm]

/-- The orthogonal companion `y^\perp` of a single vector `y : Q`. -/
def orthCompVec (y : Q) : Set Q := orthComp {y}

theorem orthCompVec_def (y : Q) : orthCompVec y = orthComp {y} := rfl

@[simp, grind =]
theorem mem_orthCompVec_iff {y x : Q} : x ∈ orthCompVec y ↔ Disjoint x y := by
  simp [orthCompVec_def]

/-- A subset `A : Set Q` is orthogonal if its distinct elements are pairwise disjoint. -/
def IsOrthogonalSet (A : Set Q) : Prop := A.Pairwise Disjoint

theorem isOrthogonalSet_def (A : Set Q) : IsOrthogonalSet A ↔ A.Pairwise Disjoint := Iff.rfl

theorem isOrthogonalSet_iff {A : Set Q} : IsOrthogonalSet A ↔ A.Pairwise Disjoint := Iff.rfl

end Quasimodule

namespace Subquasimodule

variable (L : Type*) {Q : Type*} [Lattice L] [BoundedOrder L] [AddCommMonoid Q] [SMul L Q]
  [Lattice Q] [OrderBot Q]

/-- A subset `A : Set Q` is an orthogonal basis of `Q` over `L` if it is both an orthogonal set
and a basis of `Q`. -/
def IsOrthogonalBasis (A : Set Q) : Prop := Quasimodule.IsOrthogonalSet A ∧ IsBasis L A

theorem isOrthogonalBasis_def (A : Set Q) :
    IsOrthogonalBasis L A ↔ Quasimodule.IsOrthogonalSet A ∧ IsBasis L A := Iff.rfl

theorem isOrthogonalBasis_iff {A : Set Q} :
    IsOrthogonalBasis L A ↔ Quasimodule.IsOrthogonalSet A ∧ IsBasis L A := Iff.rfl

end Subquasimodule

end OrthogonalityBasics

section ZeroDistributiveOrthComp

namespace IdealQuasimodule

/-- Every order ideal of a $0$-distributive lattice is itself a $0$-distributive lattice. -/
instance instIsZeroDistributive {L : Type*} [Lattice L] [OrderBot L] [IsZeroDistributive L]
    {K : Order.Ideal L} : IsZeroDistributive (IdealQuasimodule K) := by
  rw [isZeroDistributive_iff]
  intro x y z hx hy
  ext
  rw [val_inf, val_sup, val_bot]
  rw [← val_inj, val_inf, val_bot] at hx hy
  exact IsZeroDistributive.sup_inf_eq_bot hx hy

/-- For a $0$-distributive ideal quasimodule `IdealQuasimodule K`, the orthogonal companion
`Quasimodule.orthComp A` of any subset `A` forms a subquasimodule. -/
def orthCompSub {L : Type*} [Lattice L] [BoundedOrder L] {K : Order.Ideal L}
    [IsZeroDistributive (IdealQuasimodule K)] (A : Set (IdealQuasimodule K)) :
    Subquasimodule L (IdealQuasimodule K) where
  carrier := Quasimodule.orthComp A
  zero_mem' := fun _ _ ↦ disjoint_bot_left
  add_mem' hx hy z hz := IsZeroDistributive.disjoint_sup_left (hx z hz) (hy z hz)
  smul_mem' c _ hx z hz := (hx z hz).mono_left (smul_le c _)

@[simp, grind =]
theorem coe_orthCompSub {L : Type*} [Lattice L] [BoundedOrder L] {K : Order.Ideal L}
    [IsZeroDistributive (IdealQuasimodule K)] (A : Set (IdealQuasimodule K)) :
    (orthCompSub A : Set (IdealQuasimodule K)) = Quasimodule.orthComp A := rfl

@[simp, grind =]
theorem mem_orthCompSub_iff {L : Type*} [Lattice L] [BoundedOrder L] {K : Order.Ideal L}
    [IsZeroDistributive (IdealQuasimodule K)] {A : Set (IdealQuasimodule K)}
    {x : IdealQuasimodule K} :
    x ∈ orthCompSub A ↔ ∀ y ∈ A, Disjoint x y := Iff.rfl

end IdealQuasimodule

namespace CanonicalQuasimodule

/-- A canonical product `CanonicalQuasimodule K` of $0$-distributive ideal quasimodules is
$0$-distributive. -/
theorem instIsZeroDistributive {L I : Type*} [Lattice L] [OrderBot L] {K : I → Order.Ideal L}
    [∀ i, IsZeroDistributive (IdealQuasimodule (K i))] :
    IsZeroDistributive (CanonicalQuasimodule K) := inferInstance

/-- When every factor `IdealQuasimodule (K i)` is $0$-distributive, the orthogonal companion
`Quasimodule.orthComp A` of any subset `A` forms a subquasimodule of `CanonicalQuasimodule K`. -/
def orthCompSub {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}
    [∀ i, IsZeroDistributive (IdealQuasimodule (K i))] (A : Set (CanonicalQuasimodule K)) :
    Subquasimodule L (CanonicalQuasimodule K) where
  carrier := Quasimodule.orthComp A
  zero_mem' := fun _ _ ↦ disjoint_bot_left
  add_mem' hx hy z hz := IsZeroDistributive.disjoint_sup_left (hx z hz) (hy z hz)
  smul_mem' c _ hx z hz := (hx z hz).mono_left (smul_le c _)

@[simp, grind =]
theorem coe_orthCompSub {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}
    [∀ i, IsZeroDistributive (IdealQuasimodule (K i))] (A : Set (CanonicalQuasimodule K)) :
    (orthCompSub A : Set (CanonicalQuasimodule K)) = Quasimodule.orthComp A := rfl

@[simp, grind =]
theorem mem_orthCompSub_iff {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}
    [∀ i, IsZeroDistributive (IdealQuasimodule (K i))] {A : Set (CanonicalQuasimodule K)}
    {x : CanonicalQuasimodule K} :
    x ∈ orthCompSub A ↔ ∀ y ∈ A, Disjoint x y := Iff.rfl

end CanonicalQuasimodule

end ZeroDistributiveOrthComp

section ModularM3Counterexample

/-- The five-element modular lattice $\mathcal{M}_3$ (`ModularM (Fin 3)`) is not $0$-distributive,
witnessed by `a = atom 0`, `b = atom 1`, and `c = atom 2`. -/
theorem not_isZeroDistributive_modularM_finThree : ¬ IsZeroDistributive (ModularM (Fin 3)) := by
  intro h
  rw [isZeroDistributive_iff] at h
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hbot := h (.atom 0) (.atom 1) (.atom 2)
    (ModularM.atom_inf_atom_of_ne h02) (ModularM.atom_inf_atom_of_ne h12)
  rw [ModularM.atom_sup_atom_of_ne h01, ModularM.top_inf, ModularM.bot_eq] at hbot
  cases hbot

/-- The ideal family `[⊤, [0, atom 0]]` on `Fin 2` over $\mathcal{M}_3$, giving the canonical
quasimodule $\mathcal{M}_3 \times [0, a]$. -/
def m3IdealFamily : Fin 2 → Order.Ideal (ModularM (Fin 3)) :=
  fun i ↦ if i = 0 then ⊤ else Order.Ideal.principal (.atom 0)

@[simp, grind =]
theorem m3IdealFamily_zero : m3IdealFamily 0 = ⊤ :=
  rfl

@[simp, grind =]
theorem m3IdealFamily_one : m3IdealFamily 1 = Order.Ideal.principal (.atom 0) := by
  simp [m3IdealFamily]

private theorem m3_ideal_one_eq_bot_or_atom0 (x : IdealQuasimodule (m3IdealFamily 1)) :
    x.val = ⊥ ∨ x.val = .atom 0 := by
  have hx : x.val ∈ Order.Ideal.principal (.atom (0 : Fin 3)) := by
    rw [← m3IdealFamily_one]
    exact x.mem
  rw [Order.Ideal.mem_principal, ModularM.le_def] at hx
  rcases hx with h | h | h
  · exact Or.inl h
  · cases h
  · exact Or.inr h

/-- The second factor `[0, atom 0]` of `CanonicalQuasimodule m3IdealFamily` is $0$-distributive. -/
theorem isZeroDistributive_idealQuasimodule_m3_one :
    IsZeroDistributive (IdealQuasimodule (m3IdealFamily 1)) := by
  rw [isZeroDistributive_iff]
  intro x y z hx hy
  rcases m3_ideal_one_eq_bot_or_atom0 x with hx0 | hxa
  · have : x = ⊥ := IdealQuasimodule.ext hx0
    subst this
    simpa using hy
  · rcases m3_ideal_one_eq_bot_or_atom0 y with hy0 | hya
    · have : y = ⊥ := IdealQuasimodule.ext hy0
      subst this
      simpa using hx
    · rcases m3_ideal_one_eq_bot_or_atom0 z with hz0 | hza
      · have : z = ⊥ := IdealQuasimodule.ext hz0
        subst this
        simp
      · exfalso
        rw [← IdealQuasimodule.val_inj, IdealQuasimodule.val_inf, hxa, hza,
          IdealQuasimodule.val_bot, inf_idem, ModularM.bot_eq] at hx
        cases hx

/-- Subquasimodule `{w | (w 0).val ≤ c}` of `CanonicalQuasimodule m3IdealFamily`. -/
def m3FstLeSub (c : ModularM (Fin 3)) :
    Subquasimodule (ModularM (Fin 3)) (CanonicalQuasimodule m3IdealFamily) where
  carrier := {w | (w 0).val ≤ c}
  zero_mem' := by change ((0 : CanonicalQuasimodule m3IdealFamily) 0).val ≤ c; exact bot_le
  add_mem' {x y} hx hy := by
    change ((x + y) 0).val ≤ c
    rw [Pi.add_apply, IdealQuasimodule.val_add]
    exact sup_le hx hy
  smul_mem' a {x} hx := by
    change ((a • x) 0).val ≤ c
    rw [Pi.smul_apply, IdealQuasimodule.val_smul]
    exact inf_le_right.trans hx

/-- The subquasimodule $P = [0, a] \times [0, a]$ of $\mathcal{M}_3 \times [0, a]$. -/
def m3SubP : Subquasimodule (ModularM (Fin 3)) (CanonicalQuasimodule m3IdealFamily) :=
  m3FstLeSub (.atom 0)

@[simp, grind =]
theorem coe_m3SubP :
    (m3SubP : Set (CanonicalQuasimodule m3IdealFamily)) = {x | (x 0).val ≤ .atom 0} := rfl

@[simp, grind =]
theorem mem_m3SubP_iff {x : CanonicalQuasimodule m3IdealFamily} :
    x ∈ m3SubP ↔ (x 0).val ≤ .atom 0 := Iff.rfl

/-- Element `(a, 0)` of `CanonicalQuasimodule m3IdealFamily` for `a : ModularM (Fin 3)`. -/
noncomputable def m3VecFst (a : ModularM (Fin 3)) : CanonicalQuasimodule m3IdealFamily
  | 0 => ⟨a, trivial⟩
  | 1 => 0

@[simp, grind =]
theorem m3VecFst_zero_val (a : ModularM (Fin 3)) : (m3VecFst a 0).val = a := rfl

/-- The second coordinate of `m3VecFst a` vanishes. -/
theorem m3VecFst_one (a : ModularM (Fin 3)) : m3VecFst a 1 = 0 := rfl

@[simp, grind =]
theorem m3VecFst_one_val (a : ModularM (Fin 3)) : (m3VecFst a 1).val = ⊥ := rfl

/-- Element `(0, atom 0)` of `CanonicalQuasimodule m3IdealFamily`. -/
noncomputable def m3Vec0a : CanonicalQuasimodule m3IdealFamily
  | 0 => 0
  | 1 => ⟨.atom 0, by rw [m3IdealFamily_one]; exact Order.Ideal.mem_principal_self⟩

/-- The first coordinate of `m3Vec0a` vanishes. -/
theorem m3Vec0a_zero : m3Vec0a 0 = 0 := rfl

@[simp, grind =]
theorem m3Vec0a_zero_val : (m3Vec0a 0).val = ⊥ := rfl

@[simp, grind =]
theorem m3Vec0a_one_val : (m3Vec0a 1).val = .atom 0 := rfl

private theorem m3VecFst_atom_mem_orthComp_m3SubP {k : Fin 3} (hk : k ≠ 0) :
    m3VecFst (.atom k) ∈
      Quasimodule.orthComp (m3SubP : Set (CanonicalQuasimodule m3IdealFamily)) := by
  intro z hz
  rw [CanonicalQuasimodule.orth_iff_forall, Fin.forall_fin_two]
  refine ⟨?_, by simp [ModularM.bot_eq]⟩
  rw [m3VecFst_zero_val]
  rw [SetLike.mem_coe, mem_m3SubP_iff, ModularM.le_def] at hz
  rcases hz with h | h | h
  · simp [h, ModularM.bot_eq]
  · cases h
  · simpa [h] using ModularM.atom_inf_atom_of_ne hk

/-- When a factor fails $0$-distributivity, `Quasimodule.orthComp` need not be closed under
addition: in $\mathcal{M}_3 \times [0, a]$, `(b, 0)` and `(c, 0)` lie in `P^\perp` while
`(b, 0) + (c, 0) = (1, 0) ∉ P^\perp`. -/
theorem not_add_closed_orthComp_m3SubP :
    ∃ x ∈ Quasimodule.orthComp (m3SubP : Set (CanonicalQuasimodule m3IdealFamily)),
      ∃ y ∈ Quasimodule.orthComp (m3SubP : Set (CanonicalQuasimodule m3IdealFamily)),
        x + y ∉
          Quasimodule.orthComp (m3SubP : Set (CanonicalQuasimodule m3IdealFamily)) := by
  refine ⟨m3VecFst (.atom 1), m3VecFst_atom_mem_orthComp_m3SubP (by decide),
    m3VecFst (.atom 2), m3VecFst_atom_mem_orthComp_m3SubP (by decide), ?_⟩
  intro hmem
  have ha : m3VecFst (.atom 0) ∈ m3SubP := by rw [mem_m3SubP_iff, m3VecFst_zero_val]
  have hdisj := hmem (m3VecFst (.atom 0)) ha
  rw [CanonicalQuasimodule.orth_iff_forall] at hdisj
  have h0 := hdisj 0
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [Pi.add_apply, IdealQuasimodule.val_add, m3VecFst_zero_val, m3VecFst_zero_val,
    m3VecFst_zero_val, ModularM.atom_sup_atom_of_ne h12, ModularM.top_inf,
    ModularM.bot_eq] at h0
  cases h0

/-- Consequently, `Quasimodule.orthComp (m3SubP : Set _)` is not the carrier of any
subquasimodule of `CanonicalQuasimodule m3IdealFamily`. -/
theorem not_exists_subquasimodule_orthComp_m3SubP :
    ¬ ∃ R : Subquasimodule (ModularM (Fin 3)) (CanonicalQuasimodule m3IdealFamily),
      (R : Set (CanonicalQuasimodule m3IdealFamily)) =
        Quasimodule.orthComp (m3SubP : Set (CanonicalQuasimodule m3IdealFamily)) := by
  rintro ⟨R, hR⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := not_add_closed_orthComp_m3SubP
  rw [← hR] at hx hy hxy
  exact hxy (R.add_mem hx hy)

/-- The three-element orthogonal basis `{(0, a), (a, 0), (b, 0)}` of
$\mathcal{M}_3 \times [0, a]$. -/
noncomputable def m3Basis : Set (CanonicalQuasimodule m3IdealFamily) :=
  {m3Vec0a, m3VecFst (.atom 0), m3VecFst (.atom 1)}

private theorem m3Basis_orthogonal : Quasimodule.IsOrthogonalSet m3Basis := by
  rw [Quasimodule.isOrthogonalSet_iff]
  have h01 : Disjoint m3Vec0a (m3VecFst (.atom 0)) := by
    rw [CanonicalQuasimodule.orth_iff_forall, Fin.forall_fin_two]
    simp [ModularM.bot_eq]
  have h02 : Disjoint m3Vec0a (m3VecFst (.atom 1)) := by
    rw [CanonicalQuasimodule.orth_iff_forall, Fin.forall_fin_two]
    simp [ModularM.bot_eq]
  have h12 : Disjoint (m3VecFst (.atom 0)) (m3VecFst (.atom 1)) := by
    rw [CanonicalQuasimodule.orth_iff_forall, Fin.forall_fin_two]
    refine ⟨?_, by simp [ModularM.bot_eq]⟩
    simp [ModularM.atom_inf_atom_of_ne (by decide : (0 : Fin 3) ≠ 1), ModularM.bot_eq]
  intro x hx y hy hxy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact (hxy rfl).elim
  · exact h01
  · exact h02
  · exact h01.symm
  · exact (hxy rfl).elim
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact (hxy rfl).elim

private theorem span_m3Basis_eq_top :
    Subquasimodule.span (ModularM (Fin 3)) m3Basis = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have hv0 : m3Vec0a ∈ Subquasimodule.span (ModularM (Fin 3)) m3Basis :=
    Subquasimodule.subset_span (Or.inl rfl)
  have hva : m3VecFst (.atom 0) ∈ Subquasimodule.span (ModularM (Fin 3)) m3Basis :=
    Subquasimodule.subset_span (Or.inr (Or.inl rfl))
  have hvb : m3VecFst (.atom 1) ∈ Subquasimodule.span (ModularM (Fin 3)) m3Basis :=
    Subquasimodule.subset_span (Or.inr (Or.inr rfl))
  have htop_vec : m3VecFst ⊤ ∈ Subquasimodule.span (ModularM (Fin 3)) m3Basis := by
    have hsum : m3VecFst (.atom 0) + m3VecFst (.atom 1) = m3VecFst ⊤ := by
      ext i; revert i; rw [Fin.forall_fin_two]
      refine ⟨?_, by simp [ModularM.bot_eq]⟩
      rw [Pi.add_apply, IdealQuasimodule.val_add, m3VecFst_zero_val, m3VecFst_zero_val,
        m3VecFst_zero_val, ModularM.atom_sup_atom_of_ne (by decide : (0 : Fin 3) ≠ 1),
        ModularM.top_eq]
    rw [← hsum]; exact Subquasimodule.add_mem _ hva hvb
  have hfst : m3VecFst (u 0).val ∈ Subquasimodule.span (ModularM (Fin 3)) m3Basis := by
    have hsmul : (u 0).val • m3VecFst ⊤ = m3VecFst (u 0).val := by
      ext i; revert i; rw [Fin.forall_fin_two]
      refine ⟨?_, by simp [ModularM.bot_eq]⟩
      rw [Pi.smul_apply, IdealQuasimodule.val_smul, m3VecFst_zero_val, m3VecFst_zero_val,
        ModularM.top_eq, ModularM.inf_top]
    rw [← hsmul]; exact Subquasimodule.smul_mem _ _ htop_vec
  rcases m3_ideal_one_eq_bot_or_atom0 (u 1) with hu1 | hu1
  · have hu : u = m3VecFst (u 0).val := by
      ext i; revert i; rw [Fin.forall_fin_two]
      exact ⟨rfl, by rw [m3VecFst_one_val, hu1]⟩
    rwa [hu]
  · have hu : u = m3VecFst (u 0).val + m3Vec0a := by
      ext i; revert i; rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [Pi.add_apply, IdealQuasimodule.val_add, m3VecFst_zero_val, m3Vec0a_zero_val,
          sup_bot_eq]
      · rw [Pi.add_apply, IdealQuasimodule.val_add, m3VecFst_one_val, m3Vec0a_one_val,
          bot_sup_eq, hu1]
    rw [hu]; exact Subquasimodule.add_mem _ hfst hv0

/-- The set `m3Basis = {(0, a), (a, 0), (b, 0)}` is an orthogonal basis of the canonical
quasimodule $\mathcal{M}_3 \times [0, a]$. -/
theorem m3Basis_isOrthogonalBasis :
    Subquasimodule.IsOrthogonalBasis (ModularM (Fin 3)) m3Basis := by
  rw [Subquasimodule.isOrthogonalBasis_iff, Subquasimodule.isBasis_iff_erase]
  refine ⟨m3Basis_orthogonal, span_m3Basis_eq_top, fun v hv hspan ↦ ?_⟩
  rcases hv with rfl | rfl | rfl
  · let R : Subquasimodule (ModularM (Fin 3)) (CanonicalQuasimodule m3IdealFamily) :=
      { carrier := {w | w 1 = 0}
        zero_mem' := rfl
        add_mem' := fun {x y} hx hy ↦ by
          change (x + y) 1 = 0
          change x 1 = 0 at hx; change y 1 = 0 at hy
          simp [hx, hy]
        smul_mem' := fun a {x} hx ↦ by
          change (a • x) 1 = 0
          change x 1 = 0 at hx
          rw [Pi.smul_apply, hx, IsQuasimodule.smul_zero] }
    have hsub : Subquasimodule.span (ModularM (Fin 3)) (m3Basis \ {m3Vec0a}) ≤ R := by
      rw [Subquasimodule.span_le]
      rintro w ⟨hw, hwne⟩
      rcases hw with rfl | rfl | rfl
      · exact (hwne rfl).elim
      · exact m3VecFst_one (.atom 0)
      · exact m3VecFst_one (.atom 1)
    rw [hspan, top_le_iff] at hsub
    have hmem : m3Vec0a ∈ R := hsub ▸ Subquasimodule.mem_top
    have h1 := congrArg IdealQuasimodule.val hmem
    simp at h1
  · have hsub : Subquasimodule.span (ModularM (Fin 3)) (m3Basis \ {m3VecFst (.atom 0)}) ≤
        m3FstLeSub (.atom 1) := by
      rw [Subquasimodule.span_le]
      rintro w ⟨hw, hwne⟩
      rcases hw with rfl | rfl | rfl
      · change (m3Vec0a 0).val ≤ .atom 1; rw [m3Vec0a_zero_val]; exact bot_le
      · exact (hwne rfl).elim
      · change (m3VecFst (.atom 1) 0).val ≤ .atom 1; simp
    rw [hspan, top_le_iff] at hsub
    have hmem : m3VecFst (.atom 0) ∈ m3FstLeSub (.atom 1) := hsub ▸ Subquasimodule.mem_top
    change (m3VecFst (.atom 0) 0).val ≤ .atom 1 at hmem
    rw [m3VecFst_zero_val, ModularM.le_def] at hmem
    rcases hmem with h | h | h <;> cases h
  · have hsub :
        Subquasimodule.span (ModularM (Fin 3)) (m3Basis \ {m3VecFst (.atom 1)}) ≤ m3SubP := by
      rw [Subquasimodule.span_le]
      rintro w ⟨hw, hwne⟩
      rcases hw with rfl | rfl | rfl
      · rw [SetLike.mem_coe, mem_m3SubP_iff, m3Vec0a_zero_val]; exact bot_le
      · rw [SetLike.mem_coe, mem_m3SubP_iff, m3VecFst_zero_val]
      · exact (hwne rfl).elim
    rw [hspan, top_le_iff] at hsub
    have hmem : m3VecFst (.atom 1) ∈ m3SubP := hsub ▸ Subquasimodule.mem_top
    rw [mem_m3SubP_iff, m3VecFst_zero_val, ModularM.le_def] at hmem
    rcases hmem with h | h | h <;> cases h

end ModularM3Counterexample

section ClosedSetsAndLem4

namespace Quasimodule

variable {Q : Type*} [Lattice Q] [OrderBot Q]

/-- A subset `A : Set Q` is closed with respect to orthogonality if `orthComp (orthComp A) = A`. -/
def IsClosed (A : Set Q) : Prop := orthComp (orthComp A) = A

theorem isClosed_def (A : Set Q) : IsClosed A ↔ orthComp (orthComp A) = A := Iff.rfl

@[simp, grind =]
theorem isClosed_iff {A : Set Q} : IsClosed A ↔ orthComp (orthComp A) = A := Iff.rfl

/-- Symmetry of orthogonality yields `(orthComp, orthComp)` as a Galois connection between
`Set Q` and `(Set Q)ᵒᵈ`. -/
theorem gc_orthComp :
    GaloisConnection (OrderDual.toDual ∘ orthComp (Q := Q))
      (orthComp (Q := Q) ∘ OrderDual.ofDual) :=
  fun _ _ ↦ ⟨fun h _ hx _ hy ↦ (h hy _ hx).symm, fun h _ hy _ hx ↦ (h hx _ hy).symm⟩

/-- Every subset `A : Set Q` is contained in its double orthogonal companion `A^{\perp\perp}`. -/
theorem subset_orthComp_orthComp (A : Set Q) : A ⊆ orthComp (orthComp A) := gc_orthComp.le_u_l A

/-- `Quasimodule.orthComp` is antitone under set inclusion. -/
theorem orthComp_anti : Antitone (orthComp (Q := Q)) := gc_orthComp.monotone_l

/-- Triple orthogonal complement cancellation: `A^{\perp\perp\perp} = A^\perp`. -/
@[simp, grind =]
theorem orthComp_orthComp_orthComp (A : Set Q) :
    orthComp (orthComp (orthComp A)) = orthComp A := gc_orthComp.l_u_l_eq_l A

/-- Every orthogonal companion `orthComp A` is closed. -/
theorem isClosed_orthComp (A : Set Q) : IsClosed (orthComp A) := orthComp_orthComp_orthComp A

/-- Galois adjunction for `Quasimodule.orthComp`: `A ⊆ B^\perp ↔ B ⊆ A^\perp`. -/
theorem subset_orthComp_iff_subset_orthComp {A B : Set Q} :
    A ⊆ orthComp B ↔ B ⊆ orthComp A := gc_orthComp.le_iff_le.symm

@[simp, grind =]
theorem orthComp_empty : orthComp (∅ : Set Q) = Set.univ := by ext x; simp

@[simp, grind =]
theorem orthComp_union (A B : Set Q) : orthComp (A ∪ B) = orthComp A ∩ orthComp B := by
  ext x; simp [or_imp, forall_and]

/-- `Quasimodule.orthComp` turns indexed unions into indexed intersections. -/
theorem iInter_orthComp {ι : Sort*} (A : ι → Set Q) :
    (⋂ j, orthComp (A j)) = orthComp (⋃ j, A j) := by
  ext x
  simp only [mem_orthComp_iff, Set.mem_iInter, Set.mem_iUnion, forall_exists_index]
  exact ⟨fun h y j hy ↦ h j y hy, fun h j y hy ↦ h y j hy⟩

/-- Double orthogonal complement distributes sub-multiplicatively over intersections. -/
theorem orthComp_orthComp_iInter_subset {ι : Sort*} (A : ι → Set Q) :
    orthComp (orthComp (⋂ j, A j)) ⊆ ⋂ j, orthComp (orthComp (A j)) :=
  Set.subset_iInter fun j ↦ orthComp_anti (orthComp_anti (Set.iInter_subset A j))

/-- The orthogonal companion of the whole space `Set.univ` is `{⊥}`. -/
@[simp, grind =]
theorem univ_orthComp : orthComp (Set.univ : Set Q) = {⊥} := by
  ext x
  simp only [mem_orthComp_iff, Set.mem_univ, forall_true_left, Set.mem_singleton_iff]
  exact ⟨fun h ↦ disjoint_self.1 (h x), fun h y ↦ h ▸ disjoint_bot_left⟩

/-- For every subset `A : Set Q`, `A ∩ A^\perp ⊆ {⊥}`. -/
theorem inter_orthComp_subset_singleton_bot (A : Set Q) : A ∩ orthComp A ⊆ {⊥} :=
  fun x ⟨hxA, hxP⟩ ↦ Set.mem_singleton_iff.2 (disjoint_self.1 (hxP x hxA))

/-- Whenever `⊥ ∈ A`, `A ∩ A^\perp = {⊥}`. -/
theorem inter_orthComp_eq_singleton_bot_of_bot_mem {A : Set Q} (hbot : ⊥ ∈ A) :
    A ∩ orthComp A = {⊥} := by
  refine Set.Subset.antisymm (inter_orthComp_subset_singleton_bot A) ?_
  rw [Set.singleton_subset_iff]
  exact ⟨hbot, fun _ _ ↦ disjoint_bot_left⟩

/-- Exact criterion: `A ∩ A^\perp = {⊥}` if and only if `⊥ ∈ A`. -/
theorem inter_orthComp_eq_singleton_bot_iff (A : Set Q) : A ∩ orthComp A = {⊥} ↔ ⊥ ∈ A := by
  refine ⟨fun h ↦ ?_, inter_orthComp_eq_singleton_bot_of_bot_mem⟩
  have hmem : (⊥ : Q) ∈ A ∩ orthComp A := h ▸ Set.mem_singleton (⊥ : Q)
  exact hmem.1

/-- The orthogonal companion of `{⊥}` is `Set.univ`. -/
@[simp, grind =]
theorem singleton_bot_orthComp : orthComp ({⊥} : Set Q) = Set.univ := by ext x; simp

end Quasimodule

namespace IdealQuasimodule

variable {L : Type*} [Lattice L] [OrderBot L] {K : Order.Ideal L}

/-- The orthogonal companion of the whole ideal quasimodule `Set.univ` is `{0}`. -/
theorem univ_orthComp :
    Quasimodule.orthComp (Set.univ : Set (IdealQuasimodule K)) = {(0 : IdealQuasimodule K)} :=
  Quasimodule.univ_orthComp

/-- The orthogonal companion of `{0}` in `IdealQuasimodule K` is `Set.univ`. -/
theorem singleton_zero_orthComp :
    Quasimodule.orthComp ({(0 : IdealQuasimodule K)} : Set (IdealQuasimodule K)) = Set.univ :=
  Quasimodule.singleton_bot_orthComp

end IdealQuasimodule

namespace CanonicalQuasimodule

variable {L I : Type*} [Lattice L] [OrderBot L] {K : I → Order.Ideal L}

/-- The orthogonal companion of the whole canonical quasimodule `Set.univ` is `{0}`. -/
theorem univ_orthComp :
    Quasimodule.orthComp (Set.univ : Set (CanonicalQuasimodule K)) =
      {(0 : CanonicalQuasimodule K)} := Quasimodule.univ_orthComp

/-- The orthogonal companion of `{0}` in `CanonicalQuasimodule K` is `Set.univ`. -/
theorem singleton_zero_orthComp :
    Quasimodule.orthComp ({(0 : CanonicalQuasimodule K)} : Set (CanonicalQuasimodule K)) =
      Set.univ := Quasimodule.singleton_bot_orthComp

/-- Counterexample showing that `A.Nonempty` alone does not imply `A ∩ A^\perp = {0}`: for
`L = Bool`, `I = Unit`, `K := fun _ ↦ ⊤`, and `A = {1}`, `A` is nonempty while `A ∩ A^\perp = ∅`. -/
theorem lem4_iv_counterexample_bool :
    let K : Unit → Order.Ideal Bool := fun _ ↦ ⊤
    let v : CanonicalQuasimodule K := fun _ ↦ ⟨true, trivial⟩
    let A : Set (CanonicalQuasimodule K) := {v}
    A.Nonempty ∧
      A ∩ Quasimodule.orthComp A = ∅ ∧
      A ∩ Quasimodule.orthComp A ≠ {(0 : CanonicalQuasimodule K)} := by
  intro K v A
  refine ⟨⟨v, rfl⟩, ?_, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxA, hxP⟩
    rw [Set.mem_singleton_iff] at hxA
    subst hxA
    have hdisj := hxP v rfl
    rw [orth_iff_forall] at hdisj
    have hunit := hdisj ()
    simp [v] at hunit
  · intro h
    have hzero : (0 : CanonicalQuasimodule K) ∈ A ∩ Quasimodule.orthComp A := by
      rw [h]
      rfl
    have h0mem := hzero.1
    rw [Set.mem_singleton_iff] at h0mem
    have hunit := congrArg (fun f : CanonicalQuasimodule K ↦ (f ()).val) h0mem
    simp [v] at hunit

end CanonicalQuasimodule

namespace Subquasimodule

/-- For every subquasimodule `P` of `CanonicalQuasimodule K`, `P ∩ P^\perp = {0}`. -/
theorem inter_orthComp_eq_singleton_zero_canonical {L I : Type*} [Lattice L] [BoundedOrder L]
    {K : I → Order.Ideal L} (P : Subquasimodule L (CanonicalQuasimodule K)) :
    (P : Set (CanonicalQuasimodule K)) ∩ Quasimodule.orthComp (P : Set (CanonicalQuasimodule K)) =
      {(0 : CanonicalQuasimodule K)} :=
  Quasimodule.inter_orthComp_eq_singleton_bot_of_bot_mem P.zero_mem

/-- For every subquasimodule `P` of `IdealQuasimodule K`, `P ∩ P^\perp = {0}`. -/
theorem inter_orthComp_eq_singleton_zero_ideal {L : Type*} [Lattice L] [BoundedOrder L]
    {K : Order.Ideal L} (P : Subquasimodule L (IdealQuasimodule K)) :
    (P : Set (IdealQuasimodule K)) ∩ Quasimodule.orthComp (P : Set (IdealQuasimodule K)) =
      {(0 : IdealQuasimodule K)} :=
  Quasimodule.inter_orthComp_eq_singleton_bot_of_bot_mem P.zero_mem

end Subquasimodule

end ClosedSetsAndLem4

section ClosedSubquasimodules

/-- A closed subquasimodule of `Q` over a bounded lattice `L` is a subquasimodule `P` whose
underlying carrier is closed under the double orthogonal complement (`P^{\perp\perp} = P`). -/
structure ClosedSubquasimodule (L Q : Type*) [Lattice L] [BoundedOrder L] [AddCommMonoid Q]
    [SMul L Q] [Lattice Q] [OrderBot Q] extends Subquasimodule L Q where
  /-- Closedness under double orthogonal complement. -/
  isClosed' : Quasimodule.IsClosed carrier

namespace ClosedSubquasimodule

section Basic

variable {L Q : Type*} [Lattice L] [BoundedOrder L] [AddCommMonoid Q] [SMul L Q]
  [Lattice Q] [OrderBot Q]

/-- Coercion from `ClosedSubquasimodule L Q` to `Subquasimodule L Q` is injective. -/
theorem toSubquasimodule_injective :
    Function.Injective (toSubquasimodule : ClosedSubquasimodule L Q → Subquasimodule L Q) := by
  intro P₁ P₂ h; cases P₁; cases P₂; cases h; rfl

/-- `SetLike` instance on `ClosedSubquasimodule L Q`, identifying it with its carrier. -/
instance setLike : SetLike (ClosedSubquasimodule L Q) Q where
  coe P := (P.toSubquasimodule : Set Q)
  coe_injective _ _ h := toSubquasimodule_injective (SetLike.coe_injective h)

/-- Inclusion partial order on `ClosedSubquasimodule L Q`. -/
instance partialOrder : PartialOrder (ClosedSubquasimodule L Q) :=
  .ofSetLike (ClosedSubquasimodule L Q)

/-- `AddSubmonoidClass` instance for `ClosedSubquasimodule L Q`. -/
instance addSubmonoidClass : AddSubmonoidClass (ClosedSubquasimodule L Q) Q where
  zero_mem P := P.toSubquasimodule.zero_mem
  add_mem {P} := P.toSubquasimodule.add_mem

/-- `SMulMemClass` instance for `ClosedSubquasimodule L Q`. -/
instance smulMemClass : SMulMemClass (ClosedSubquasimodule L Q) L Q where
  smul_mem {P} := P.toSubquasimodule.smul_mem

@[ext]
theorem ext {P₁ P₂ : ClosedSubquasimodule L Q} (h : ∀ x, x ∈ P₁ ↔ x ∈ P₂) : P₁ = P₂ :=
  SetLike.ext h

@[simp, grind =]
theorem coe_toSubquasimodule (P : ClosedSubquasimodule L Q) :
    ((P.toSubquasimodule : Subquasimodule L Q) : Set Q) = P := rfl

@[simp, grind =]
theorem mem_toSubquasimodule {P : ClosedSubquasimodule L Q} {x : Q} :
    x ∈ P.toSubquasimodule ↔ x ∈ P := Iff.rfl

theorem le_def {P₁ P₂ : ClosedSubquasimodule L Q} :
    P₁ ≤ P₂ ↔ P₁.toSubquasimodule ≤ P₂.toSubquasimodule := Iff.rfl

/-- Every `ClosedSubquasimodule L Q` has closed underlying set. -/
theorem isClosed (P : ClosedSubquasimodule L Q) : Quasimodule.IsClosed (P : Set Q) := P.isClosed'

end Basic

section CompleteLatticeInst

variable {L Q : Type*} [Lattice L] [BoundedOrder L] [AddCommMonoid Q] [SMul L Q]
  [Lattice Q] [OrderBot Q]

/-- The set intersection of a family of closed subquasimodules is closed. -/
protected theorem isClosed_sInf (S : Set (ClosedSubquasimodule L Q)) :
    Quasimodule.IsClosed
      ((sInf (toSubquasimodule '' S) : Subquasimodule L Q) : Set Q) := by
  rw [Quasimodule.isClosed_iff]
  refine Set.Subset.antisymm ?_ (Quasimodule.subset_orthComp_orthComp _)
  rw [Subquasimodule.coe_sInf]
  intro x hx
  simp only [Set.mem_iInter, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  intro P hPS
  have hsub : ((sInf (toSubquasimodule '' S) : Subquasimodule L Q) : Set Q) ⊆ (P : Set Q) := by
    rw [Subquasimodule.coe_sInf]
    exact Set.biInter_subset_of_mem ⟨P, hPS, rfl⟩
  have hcc : Quasimodule.orthComp (Quasimodule.orthComp
      ((sInf (toSubquasimodule '' S) : Subquasimodule L Q) : Set Q)) ⊆
      Quasimodule.orthComp (Quasimodule.orthComp (P : Set Q)) :=
    Quasimodule.orthComp_anti (Quasimodule.orthComp_anti hsub)
  rw [P.isClosed] at hcc
  exact hcc hx

/-- `InfSet` instance on `ClosedSubquasimodule L Q` given by set-theoretic intersection. -/
instance instInfSet : InfSet (ClosedSubquasimodule L Q) :=
  ⟨fun S ↦
    { toSubquasimodule := sInf (toSubquasimodule '' S)
      isClosed' := ClosedSubquasimodule.isClosed_sInf S }⟩

/-- Binary meet `P₁ ⊓ P₂` on `ClosedSubquasimodule L Q`, given by intersection. -/
instance instMin : Min (ClosedSubquasimodule L Q) :=
  ⟨fun P₁ P₂ ↦
    { toSubquasimodule := P₁.toSubquasimodule ⊓ P₂.toSubquasimodule
      isClosed' := by
        rw [Quasimodule.isClosed_iff, Subquasimodule.carrier_eq_coe, Subquasimodule.coe_inf]
        refine Set.Subset.antisymm ?_ (Quasimodule.subset_orthComp_orthComp _)
        refine Set.subset_inter ?_ ?_
        · exact (Quasimodule.orthComp_anti (Quasimodule.orthComp_anti
            (Set.inter_subset_left : (P₁ : Set Q) ∩ (P₂ : Set Q) ⊆ (P₁ : Set Q)))).trans
            P₁.isClosed.le
        · exact (Quasimodule.orthComp_anti (Quasimodule.orthComp_anti
            (Set.inter_subset_right : (P₁ : Set Q) ∩ (P₂ : Set Q) ⊆ (P₂ : Set Q)))).trans
            P₂.isClosed.le }⟩

/-- Top closed subquasimodule `⊤`, given by the whole quasimodule. -/
instance instTop : Top (ClosedSubquasimodule L Q) :=
  ⟨{ toSubquasimodule := ⊤
     isClosed' := by
       rw [Quasimodule.isClosed_iff, Subquasimodule.carrier_eq_coe,
         Subquasimodule.coe_top (L := L) (Q := Q), Quasimodule.univ_orthComp (Q := Q)]
       exact Quasimodule.singleton_bot_orthComp }⟩

/-- `sInf S` is the greatest lower bound of `S` in `ClosedSubquasimodule L Q`. -/
protected theorem isGLB_sInf (S : Set (ClosedSubquasimodule L Q)) : IsGLB S (sInf S) := by
  refine ⟨fun P hP x hx ↦ ?_, fun R hR x hx ↦ ?_⟩
  · change x ∈ (sInf (toSubquasimodule '' S) : Subquasimodule L Q) at hx
    rw [Subquasimodule.mem_sInf] at hx
    exact hx P.toSubquasimodule ⟨P, hP, rfl⟩
  · change x ∈ (sInf (toSubquasimodule '' S) : Subquasimodule L Q)
    rw [Subquasimodule.mem_sInf]
    rintro _ ⟨P, hP, rfl⟩
    exact hR hP hx

/-- The closed subquasimodules of `Q` form a complete lattice under inclusion. -/
instance instCompleteLattice : CompleteLattice (ClosedSubquasimodule L Q) where
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  top := ⊤
  le_top _ _ _ := trivial
  __ := completeLatticeOfInf (ClosedSubquasimodule L Q) ClosedSubquasimodule.isGLB_sInf

@[simp, grind =]
theorem coe_top : ((⊤ : ClosedSubquasimodule L Q) : Set Q) = Set.univ := rfl

@[simp]
theorem mem_top {x : Q} : x ∈ (⊤ : ClosedSubquasimodule L Q) := trivial

@[simp, grind =]
theorem coe_inf (P₁ P₂ : ClosedSubquasimodule L Q) :
    ((P₁ ⊓ P₂ : ClosedSubquasimodule L Q) : Set Q) = (P₁ : Set Q) ∩ (P₂ : Set Q) := rfl

@[simp, grind =]
theorem mem_inf {P₁ P₂ : ClosedSubquasimodule L Q} {x : Q} :
    x ∈ P₁ ⊓ P₂ ↔ x ∈ P₁ ∧ x ∈ P₂ := Iff.rfl

@[simp, grind =]
theorem coe_sInf (S : Set (ClosedSubquasimodule L Q)) :
    ((sInf S : ClosedSubquasimodule L Q) : Set Q) = ⋂ P ∈ S, (P : Set Q) := by
  change ((sInf (toSubquasimodule '' S) : Subquasimodule L Q) : Set Q) = _
  rw [Subquasimodule.coe_sInf]; ext x; simp

@[simp, grind =]
theorem mem_sInf {S : Set (ClosedSubquasimodule L Q)} {x : Q} :
    x ∈ sInf S ↔ ∀ P ∈ S, x ∈ P := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl

@[simp, grind =]
theorem coe_iInf {ι : Sort*} (P : ι → ClosedSubquasimodule L Q) :
    ((⨅ i, P i : ClosedSubquasimodule L Q) : Set Q) = ⋂ i, (P i : Set Q) := by
  rw [iInf, coe_sInf]
  simp only [Set.mem_range, Set.iInter_exists, Set.iInter_iInter_eq']

@[simp, grind =]
theorem mem_iInf {ι : Sort*} {P : ι → ClosedSubquasimodule L Q} {x : Q} :
    x ∈ ⨅ i, P i ↔ ∀ i, x ∈ P i := by
  rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl

end CompleteLatticeInst

end ClosedSubquasimodule

end ClosedSubquasimodules

section TheoremTwo

private theorem th2_mem_iff_exists_orthComp_aux {L Q : Type*} [Lattice L] [BoundedOrder L]
    [AddCommMonoid Q] [SMul L Q] [Lattice Q] [OrderBot Q]
    (P : Subquasimodule L Q) :
    (∃ C : ClosedSubquasimodule L Q, C.toSubquasimodule = P) ↔
      ∃ D : Set Q, (P : Set Q) = Quasimodule.orthComp D := by
  constructor
  · rintro ⟨C, rfl⟩
    refine ⟨Quasimodule.orthComp (C : Set Q), ?_⟩
    rw [ClosedSubquasimodule.coe_toSubquasimodule, C.isClosed]
  · rintro ⟨D, hD⟩
    refine ⟨⟨P, ?_⟩, rfl⟩
    rw [Quasimodule.isClosed_iff, Subquasimodule.carrier_eq_coe, hD,
      Quasimodule.orthComp_orthComp_orthComp]

private theorem th2_setOf_closed_eq_range_aux {L Q : Type*} [Lattice L] [BoundedOrder L]
    [AddCommMonoid Q] [SMul L Q] [Lattice Q] [OrderBot Q]
    (orthSub : Set Q → Subquasimodule L Q)
    (horth : ∀ D : Set Q, (orthSub D : Set Q) = Quasimodule.orthComp D) :
    {A : Set Q | ∃ C : ClosedSubquasimodule L Q, (C : Set Q) = A} =
      Set.range (Quasimodule.orthComp (Q := Q)) := by
  ext A
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨Quasimodule.orthComp (C : Set Q), C.isClosed⟩
  · rintro ⟨D, rfl⟩
    refine ⟨⟨orthSub D, ?_⟩, horth D⟩
    rw [Quasimodule.isClosed_iff, Subquasimodule.carrier_eq_coe, horth,
      Quasimodule.orthComp_orthComp_orthComp]

private theorem th2_coe_sSup_aux {L Q : Type*} [Lattice L] [BoundedOrder L]
    [AddCommMonoid Q] [SMul L Q] [Lattice Q] [OrderBot Q]
    (closureSub : Set Q → ClosedSubquasimodule L Q)
    (hclosure_coe : ∀ A : Set Q,
      (closureSub A : Set Q) = Quasimodule.orthComp (Quasimodule.orthComp A))
    (hclosure_le : ∀ (A : Set Q) (R : ClosedSubquasimodule L Q), closureSub A ≤ R ↔ A ⊆ R)
    (S : Set (ClosedSubquasimodule L Q)) :
    ((sSup S : ClosedSubquasimodule L Q) : Set Q) =
      Quasimodule.orthComp (Quasimodule.orthComp (⋃ P ∈ S, (P : Set Q))) := by
  have heq : sSup S = closureSub (⋃ P ∈ S, (P : Set Q)) := by
    refine le_antisymm ?_ ?_
    · refine sSup_le fun P hP x hx ↦ ?_
      change x ∈ (closureSub (⋃ P ∈ S, (P : Set Q)) : Set Q)
      rw [hclosure_coe]
      exact Quasimodule.subset_orthComp_orthComp _ (Set.subset_biUnion_of_mem hP hx)
    · exact (hclosure_le _ _).2 (Set.iUnion₂_subset fun P hP ↦ le_sSup hP)
  rw [heq, hclosure_coe]

private theorem th2_orthComp_span_aux {L Q : Type*} [Lattice L] [BoundedOrder L]
    [AddCommMonoid Q] [SMul L Q] [Lattice Q] [OrderBot Q]
    (closureSub : Set Q → Subquasimodule L Q)
    (hclosure_coe : ∀ A : Set Q,
      (closureSub A : Set Q) = Quasimodule.orthComp (Quasimodule.orthComp A))
    (A : Set Q) :
    Quasimodule.orthComp (Subquasimodule.span L A : Set Q) = Quasimodule.orthComp A := by
  refine Set.Subset.antisymm (Quasimodule.orthComp_anti Subquasimodule.subset_span) ?_
  have hle : Subquasimodule.span L A ≤ closureSub A := by
    rw [Subquasimodule.span_le, hclosure_coe]
    exact Quasimodule.subset_orthComp_orthComp A
  have hanti : Quasimodule.orthComp (closureSub A : Set Q) ⊆
      Quasimodule.orthComp (Subquasimodule.span L A : Set Q) :=
    Quasimodule.orthComp_anti hle
  rwa [hclosure_coe, Quasimodule.orthComp_orthComp_orthComp] at hanti

private theorem th2_span_sdiff_aux {L Q : Type*} [Lattice L] [BoundedOrder L]
    [AddCommMonoid Q] [SMul L Q] [Lattice Q] [OrderBot Q]
    (orthSub : Set Q → Subquasimodule L Q)
    (horth : ∀ D : Set Q, (orthSub D : Set Q) = Quasimodule.orthComp D)
    (hspan_orth : ∀ D : Set Q,
      Quasimodule.orthComp (Subquasimodule.span L D : Set Q) = Quasimodule.orthComp D)
    {B C : Set Q} (hBC : B ⊆ C) (hC : Quasimodule.IsOrthogonalSet C) :
    Subquasimodule.span L (C \ B) ≤ orthSub (Subquasimodule.span L B : Set Q) := by
  rw [Subquasimodule.span_le, horth, hspan_orth]
  rintro x ⟨hxC, hxB⟩ y hyB
  refine hC hxC (hBC hyB) ?_
  rintro rfl
  exact hxB hyB

namespace CanonicalQuasimodule

section TheoremTwoCanonical

variable {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}

/-- On `CanonicalQuasimodule K`, the bottom closed subquasimodule has carrier `{0}`. -/
@[simp]
theorem coe_bot_closedSubquasimodule :
    ((⊥ : ClosedSubquasimodule L (CanonicalQuasimodule K)) : Set (CanonicalQuasimodule K)) =
      {(0 : CanonicalQuasimodule K)} := by
  let botClosed : ClosedSubquasimodule L (CanonicalQuasimodule K) :=
    { toSubquasimodule := ⊥
      isClosed' := by
        rw [Quasimodule.isClosed_iff, Subquasimodule.carrier_eq_coe, Subquasimodule.coe_bot,
          singleton_zero_orthComp, univ_orthComp] }
  have hbot : (⊥ : ClosedSubquasimodule L (CanonicalQuasimodule K)) = botClosed :=
    le_antisymm bot_le (le_sInf fun P _ x hx ↦ by
      change x ∈ (⊥ : Subquasimodule L (CanonicalQuasimodule K)) at hx
      rw [Subquasimodule.mem_bot] at hx
      exact hx ▸ P.zero_mem)
  rw [hbot]
  exact Subquasimodule.coe_bot

@[simp, grind =]
theorem mem_bot_closedSubquasimodule {x : CanonicalQuasimodule K} :
    x ∈ (⊥ : ClosedSubquasimodule L (CanonicalQuasimodule K)) ↔ x = 0 := by
  rw [← SetLike.mem_coe, coe_bot_closedSubquasimodule, Set.mem_singleton_iff]

/-- A subquasimodule `P` of `CanonicalQuasimodule K` is closed if and only if its carrier is of
the form `Quasimodule.orthComp D` for some `D`. -/
theorem mem_closedSubquasimodule_iff_exists_orthComp
    (P : Subquasimodule L (CanonicalQuasimodule K)) :
    (∃ C : ClosedSubquasimodule L (CanonicalQuasimodule K), C.toSubquasimodule = P) ↔
      ∃ D : Set (CanonicalQuasimodule K), (P : Set (CanonicalQuasimodule K)) =
        Quasimodule.orthComp D :=
  th2_mem_iff_exists_orthComp_aux P

variable [∀ i, IsZeroDistributive (IdealQuasimodule (K i))]

/-- The closure `A^{\perp\perp}` as a `ClosedSubquasimodule` of `CanonicalQuasimodule K`. -/
def orthClosureSub (A : Set (CanonicalQuasimodule K)) :
    ClosedSubquasimodule L (CanonicalQuasimodule K) where
  toSubquasimodule := orthCompSub (Quasimodule.orthComp A)
  isClosed' := by
    rw [Quasimodule.isClosed_iff, Subquasimodule.carrier_eq_coe, coe_orthCompSub,
      Quasimodule.orthComp_orthComp_orthComp]

@[simp, grind =]
theorem coe_orthClosureSub (A : Set (CanonicalQuasimodule K)) :
    (orthClosureSub A : Set (CanonicalQuasimodule K)) =
      Quasimodule.orthComp (Quasimodule.orthComp A) := rfl

@[simp, grind =]
theorem mem_orthClosureSub_iff {A : Set (CanonicalQuasimodule K)}
    {x : CanonicalQuasimodule K} :
    x ∈ orthClosureSub A ↔ x ∈ Quasimodule.orthComp (Quasimodule.orthComp A) := Iff.rfl

/-- `orthClosureSub A` is the smallest closed subquasimodule of `CanonicalQuasimodule K`
including `A`. -/
theorem orthClosureSub_le_iff {A : Set (CanonicalQuasimodule K)}
    {P : ClosedSubquasimodule L (CanonicalQuasimodule K)} :
    orthClosureSub A ≤ P ↔ A ⊆ P := by
  constructor
  · intro h; exact (Quasimodule.subset_orthComp_orthComp A).trans h
  · intro h
    change Quasimodule.orthComp (Quasimodule.orthComp A) ⊆ (P : Set (CanonicalQuasimodule K))
    rw [← P.isClosed]
    exact Quasimodule.orthComp_anti (Quasimodule.orthComp_anti h)

/-- Every subset `A` is contained in its closure `orthClosureSub A`. -/
theorem subset_orthClosureSub (A : Set (CanonicalQuasimodule K)) :
    A ⊆ (orthClosureSub A : Set (CanonicalQuasimodule K)) :=
  Quasimodule.subset_orthComp_orthComp A

/-- The collection of carriers of closed subquasimodules of `CanonicalQuasimodule K` coincides
with the range of `Quasimodule.orthComp`. -/
theorem setOf_closedSubquasimodule_eq_range_orthComp :
    {A : Set (CanonicalQuasimodule K) |
        ∃ C : ClosedSubquasimodule L (CanonicalQuasimodule K), (C : Set _) = A} =
      Set.range Quasimodule.orthComp :=
  th2_setOf_closed_eq_range_aux orthCompSub coe_orthCompSub

/-- Supremum formula in the complete lattice of closed subquasimodules of
`CanonicalQuasimodule K`. -/
theorem coe_sSup_closedSubquasimodule
    (S : Set (ClosedSubquasimodule L (CanonicalQuasimodule K))) :
    ((sSup S : ClosedSubquasimodule L (CanonicalQuasimodule K)) : Set (CanonicalQuasimodule K)) =
      Quasimodule.orthComp (Quasimodule.orthComp (⋃ P ∈ S, (P : Set (CanonicalQuasimodule K)))) :=
  th2_coe_sSup_aux orthClosureSub coe_orthClosureSub (fun _ _ ↦ orthClosureSub_le_iff) S

/-- Indexed supremum formula in the complete lattice of closed subquasimodules of
`CanonicalQuasimodule K`. -/
theorem coe_iSup_closedSubquasimodule {ι : Sort*}
    (P : ι → ClosedSubquasimodule L (CanonicalQuasimodule K)) :
    ((⨆ j, P j : ClosedSubquasimodule L (CanonicalQuasimodule K)) :
        Set (CanonicalQuasimodule K)) =
      Quasimodule.orthComp (Quasimodule.orthComp (⋃ j, (P j : Set (CanonicalQuasimodule K)))) := by
  rw [iSup, coe_sSup_closedSubquasimodule]
  simp only [Set.mem_range, Set.iUnion_exists, Set.iUnion_iUnion_eq']

/-- Orthogonal companion of a generated subquasimodule in `CanonicalQuasimodule K`. -/
theorem orthComp_span_eq (A : Set (CanonicalQuasimodule K)) :
    Quasimodule.orthComp (Subquasimodule.span L A : Set (CanonicalQuasimodule K)) =
      Quasimodule.orthComp A :=
  th2_orthComp_span_aux (fun S ↦ (orthClosureSub S).toSubquasimodule) coe_orthClosureSub A

/-- For an orthogonal subset `C` and `B ⊆ C` in `CanonicalQuasimodule K`, the subquasimodule
generated by `C \ B` is contained in the orthogonal companion of the subquasimodule generated by
`B`. -/
theorem span_sdiff_le_orthCompSub_span {B C : Set (CanonicalQuasimodule K)}
    (hBC : B ⊆ C) (hC : Quasimodule.IsOrthogonalSet C) :
    Subquasimodule.span L (C \ B) ≤ orthCompSub (Subquasimodule.span L B : Set _) :=
  th2_span_sdiff_aux orthCompSub coe_orthCompSub orthComp_span_eq hBC hC

end TheoremTwoCanonical

end CanonicalQuasimodule

namespace ClosedSubquasimodule

section CanonicalOrth

variable {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}
  [∀ i, IsZeroDistributive (IdealQuasimodule (K i))]

/-- The orthogonal companion of a closed subquasimodule of `CanonicalQuasimodule K`, viewed as a
closed subquasimodule. -/
def orth (P : ClosedSubquasimodule L (CanonicalQuasimodule K)) :
    ClosedSubquasimodule L (CanonicalQuasimodule K) where
  toSubquasimodule := CanonicalQuasimodule.orthCompSub (P : Set (CanonicalQuasimodule K))
  isClosed' := Quasimodule.isClosed_orthComp (P : Set (CanonicalQuasimodule K))

@[simp, grind =]
theorem coe_orth (P : ClosedSubquasimodule L (CanonicalQuasimodule K)) :
    (P.orth : Set (CanonicalQuasimodule K)) =
      Quasimodule.orthComp (P : Set (CanonicalQuasimodule K)) :=
  rfl

@[simp, grind =]
theorem orth_orth (P : ClosedSubquasimodule L (CanonicalQuasimodule K)) :
    P.orth.orth = P :=
  SetLike.coe_injective P.isClosed

/-- Taking the orthogonal companion reverses inclusion on `ClosedSubquasimodule`. -/
theorem orth_anti :
    Antitone (orth : ClosedSubquasimodule L (CanonicalQuasimodule K) →
      ClosedSubquasimodule L (CanonicalQuasimodule K)) :=
  fun _ _ h ↦ Quasimodule.orthComp_anti h

variable (L K) in
/-- Orthogonality defines an order-reversing involution (`OrderIso` onto the order dual) on the
complete lattice of closed subquasimodules of `CanonicalQuasimodule K`. -/
def orthOrderIso :
    ClosedSubquasimodule L (CanonicalQuasimodule K) ≃o
      (ClosedSubquasimodule L (CanonicalQuasimodule K))ᵒᵈ where
  toFun P := OrderDual.toDual P.orth
  invFun P := (OrderDual.ofDual P).orth
  left_inv P := P.orth_orth
  right_inv P := OrderDual.ext (OrderDual.ofDual P).orth_orth
  map_rel_iff' {P₁ P₂} := by
    change P₂.orth ≤ P₁.orth ↔ P₁ ≤ P₂
    refine ⟨fun h ↦ ?_, fun h ↦ orth_anti h⟩
    have h' := orth_anti h
    rwa [orth_orth, orth_orth] at h'

@[simp, grind =]
theorem orthOrderIso_apply (P : ClosedSubquasimodule L (CanonicalQuasimodule K)) :
    orthOrderIso L K P = OrderDual.toDual P.orth :=
  rfl

@[simp, grind =]
theorem orthOrderIso_symm_apply
    (P : (ClosedSubquasimodule L (CanonicalQuasimodule K))ᵒᵈ) :
    (orthOrderIso L K).symm P = (OrderDual.ofDual P).orth :=
  rfl

end CanonicalOrth

end ClosedSubquasimodule

namespace IdealQuasimodule

section TheoremTwoIdeal

variable {L : Type*} [Lattice L] [BoundedOrder L] {K : Order.Ideal L}

/-- On `IdealQuasimodule K`, the bottom closed subquasimodule has carrier `{0}`. -/
@[simp]
theorem coe_bot_closedSubquasimodule :
    ((⊥ : ClosedSubquasimodule L (IdealQuasimodule K)) : Set (IdealQuasimodule K)) =
      {(0 : IdealQuasimodule K)} := by
  let botClosed : ClosedSubquasimodule L (IdealQuasimodule K) :=
    { toSubquasimodule := ⊥
      isClosed' := by
        rw [Quasimodule.isClosed_iff, Subquasimodule.carrier_eq_coe, Subquasimodule.coe_bot,
          singleton_zero_orthComp, univ_orthComp] }
  have hbot : (⊥ : ClosedSubquasimodule L (IdealQuasimodule K)) = botClosed :=
    le_antisymm bot_le (le_sInf fun P _ x hx ↦ by
      change x ∈ (⊥ : Subquasimodule L (IdealQuasimodule K)) at hx
      rw [Subquasimodule.mem_bot] at hx
      exact hx ▸ P.zero_mem)
  rw [hbot]
  exact Subquasimodule.coe_bot

@[simp, grind =]
theorem mem_bot_closedSubquasimodule {x : IdealQuasimodule K} :
    x ∈ (⊥ : ClosedSubquasimodule L (IdealQuasimodule K)) ↔ x = 0 := by
  rw [← SetLike.mem_coe, coe_bot_closedSubquasimodule, Set.mem_singleton_iff]

/-- A subquasimodule `P` of `IdealQuasimodule K` is closed if and only if its carrier is of the
form `Quasimodule.orthComp D` for some `D`. -/
theorem mem_closedSubquasimodule_iff_exists_orthComp
    (P : Subquasimodule L (IdealQuasimodule K)) :
    (∃ C : ClosedSubquasimodule L (IdealQuasimodule K), C.toSubquasimodule = P) ↔
      ∃ D : Set (IdealQuasimodule K), (P : Set (IdealQuasimodule K)) =
        Quasimodule.orthComp D :=
  th2_mem_iff_exists_orthComp_aux P

variable [IsZeroDistributive (IdealQuasimodule K)]

/-- The closure `A^{\perp\perp}` as a `ClosedSubquasimodule` of `IdealQuasimodule K`. -/
def orthClosureSub (A : Set (IdealQuasimodule K)) :
    ClosedSubquasimodule L (IdealQuasimodule K) where
  toSubquasimodule := orthCompSub (Quasimodule.orthComp A)
  isClosed' := by
    rw [Quasimodule.isClosed_iff, Subquasimodule.carrier_eq_coe, coe_orthCompSub,
      Quasimodule.orthComp_orthComp_orthComp]

@[simp, grind =]
theorem coe_orthClosureSub (A : Set (IdealQuasimodule K)) :
    (orthClosureSub A : Set (IdealQuasimodule K)) =
      Quasimodule.orthComp (Quasimodule.orthComp A) := rfl

@[simp, grind =]
theorem mem_orthClosureSub_iff {A : Set (IdealQuasimodule K)} {x : IdealQuasimodule K} :
    x ∈ orthClosureSub A ↔ x ∈ Quasimodule.orthComp (Quasimodule.orthComp A) := Iff.rfl

/-- `orthClosureSub A` is the smallest closed subquasimodule of `IdealQuasimodule K`
including `A`. -/
theorem orthClosureSub_le_iff {A : Set (IdealQuasimodule K)}
    {P : ClosedSubquasimodule L (IdealQuasimodule K)} :
    orthClosureSub A ≤ P ↔ A ⊆ P := by
  constructor
  · intro h; exact (Quasimodule.subset_orthComp_orthComp A).trans h
  · intro h
    change Quasimodule.orthComp (Quasimodule.orthComp A) ⊆ (P : Set (IdealQuasimodule K))
    rw [← P.isClosed]
    exact Quasimodule.orthComp_anti (Quasimodule.orthComp_anti h)

/-- Every subset `A` is contained in its closure `orthClosureSub A`. -/
theorem subset_orthClosureSub (A : Set (IdealQuasimodule K)) :
    A ⊆ (orthClosureSub A : Set (IdealQuasimodule K)) :=
  Quasimodule.subset_orthComp_orthComp A

/-- The collection of carriers of closed subquasimodules of `IdealQuasimodule K` coincides with
the range of `Quasimodule.orthComp`. -/
theorem setOf_closedSubquasimodule_eq_range_orthComp :
    {A : Set (IdealQuasimodule K) |
        ∃ C : ClosedSubquasimodule L (IdealQuasimodule K), (C : Set _) = A} =
      Set.range Quasimodule.orthComp :=
  th2_setOf_closed_eq_range_aux orthCompSub coe_orthCompSub

/-- Supremum formula in the complete lattice of closed subquasimodules of `IdealQuasimodule K`. -/
theorem coe_sSup_closedSubquasimodule (S : Set (ClosedSubquasimodule L (IdealQuasimodule K))) :
    ((sSup S : ClosedSubquasimodule L (IdealQuasimodule K)) : Set (IdealQuasimodule K)) =
      Quasimodule.orthComp (Quasimodule.orthComp (⋃ P ∈ S, (P : Set (IdealQuasimodule K)))) :=
  th2_coe_sSup_aux orthClosureSub coe_orthClosureSub (fun _ _ ↦ orthClosureSub_le_iff) S

/-- Indexed supremum formula in the complete lattice of closed subquasimodules of
`IdealQuasimodule K`. -/
theorem coe_iSup_closedSubquasimodule {ι : Sort*}
    (P : ι → ClosedSubquasimodule L (IdealQuasimodule K)) :
    ((⨆ j, P j : ClosedSubquasimodule L (IdealQuasimodule K)) : Set (IdealQuasimodule K)) =
      Quasimodule.orthComp (Quasimodule.orthComp (⋃ j, (P j : Set (IdealQuasimodule K)))) := by
  rw [iSup, coe_sSup_closedSubquasimodule]
  simp only [Set.mem_range, Set.iUnion_exists, Set.iUnion_iUnion_eq']

/-- Orthogonal companion of a generated subquasimodule in `IdealQuasimodule K`. -/
theorem orthComp_span_eq (A : Set (IdealQuasimodule K)) :
    Quasimodule.orthComp (Subquasimodule.span L A : Set (IdealQuasimodule K)) =
      Quasimodule.orthComp A :=
  th2_orthComp_span_aux (fun S ↦ (orthClosureSub S).toSubquasimodule) coe_orthClosureSub A

/-- For an orthogonal subset `C` and `B ⊆ C` in `IdealQuasimodule K`, the subquasimodule
generated by `C \ B` is contained in the orthogonal companion of the subquasimodule generated by
`B`. -/
theorem span_sdiff_le_orthCompSub_span {B C : Set (IdealQuasimodule K)}
    (hBC : B ⊆ C) (hC : Quasimodule.IsOrthogonalSet C) :
    Subquasimodule.span L (C \ B) ≤ orthCompSub (Subquasimodule.span L B : Set _) :=
  th2_span_sdiff_aux orthCompSub coe_orthCompSub orthComp_span_eq hBC hC

/-- The orthogonal companion of a closed subquasimodule of `IdealQuasimodule K`, viewed as a
closed subquasimodule. -/
def closedOrth (P : ClosedSubquasimodule L (IdealQuasimodule K)) :
    ClosedSubquasimodule L (IdealQuasimodule K) where
  toSubquasimodule := orthCompSub (P : Set (IdealQuasimodule K))
  isClosed' := Quasimodule.isClosed_orthComp (P : Set (IdealQuasimodule K))

@[simp, grind =]
theorem coe_closedOrth (P : ClosedSubquasimodule L (IdealQuasimodule K)) :
    (closedOrth P : Set (IdealQuasimodule K)) =
      Quasimodule.orthComp (P : Set (IdealQuasimodule K)) :=
  rfl

@[simp, grind =]
theorem closedOrth_closedOrth (P : ClosedSubquasimodule L (IdealQuasimodule K)) :
    closedOrth (closedOrth P) = P :=
  SetLike.coe_injective P.isClosed

/-- Taking the orthogonal companion reverses inclusion on closed subquasimodules of
`IdealQuasimodule K`. -/
theorem closedOrth_anti :
    Antitone (closedOrth : ClosedSubquasimodule L (IdealQuasimodule K) →
      ClosedSubquasimodule L (IdealQuasimodule K)) :=
  fun _ _ h ↦ Quasimodule.orthComp_anti h

variable (L K) in
/-- Orthogonality defines an order-reversing involution on the complete lattice of closed
subquasimodules of `IdealQuasimodule K`. -/
def closedOrthOrderIso :
    ClosedSubquasimodule L (IdealQuasimodule K) ≃o
      (ClosedSubquasimodule L (IdealQuasimodule K))ᵒᵈ where
  toFun P := OrderDual.toDual (closedOrth P)
  invFun P := closedOrth (OrderDual.ofDual P)
  left_inv P := closedOrth_closedOrth P
  right_inv P := OrderDual.ext (closedOrth_closedOrth (OrderDual.ofDual P))
  map_rel_iff' {P₁ P₂} := by
    change closedOrth P₂ ≤ closedOrth P₁ ↔ P₁ ≤ P₂
    refine ⟨fun h ↦ ?_, fun h ↦ closedOrth_anti h⟩
    have h' := closedOrth_anti h
    rwa [closedOrth_closedOrth, closedOrth_closedOrth] at h'

@[simp, grind =]
theorem closedOrthOrderIso_apply (P : ClosedSubquasimodule L (IdealQuasimodule K)) :
    closedOrthOrderIso L K P = OrderDual.toDual (closedOrth P) :=
  rfl

@[simp, grind =]
theorem closedOrthOrderIso_symm_apply
    (P : (ClosedSubquasimodule L (IdealQuasimodule K))ᵒᵈ) :
    (closedOrthOrderIso L K).symm P = closedOrth (OrderDual.ofDual P) :=
  rfl

end TheoremTwoIdeal

end IdealQuasimodule

end TheoremTwo

end Papers.arxiv_2411_00730
