module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Quasimodules over bounded lattices", arXiv:2411.00730,
https://arxiv.org/abs/2411.00730. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Order.Hom.CompleteLattice
public import Papers.arxiv_2411_00730.Orthogonality

/-!
# Product Structure and Lattice Homomorphisms of Closed Subquasimodules

This module formalizes the product characterization of subquasimodules and closed subquasimodules
of canonical quasimodules over bounded lattices, the order isomorphism between the complete lattice
of closed subquasimodules of a canonical product and the product of the complete lattices of closed
subquasimodules of its ideal factors, criteria under which double orthogonal closure induces a
bounded or complete lattice homomorphism, and explicit finite and infinite separation witnesses.

## Main declarations

- `CanonicalQuasimodule.projSub`, `CanonicalQuasimodule.coe_projSub`,
  `CanonicalQuasimodule.mem_projSub_iff`, `CanonicalQuasimodule.proj_image_mem_subquasimodule`,
  `Subquasimodule.pi`, `Subquasimodule.coe_pi`, `Subquasimodule.mem_pi_iff`,
  `CanonicalQuasimodule.univ_pi_isSubquasimodule_iff`: coordinate projections and product
  characterization of subquasimodules of canonical quasimodules.
- `CanonicalQuasimodule.orthComp_eq_univ_pi`, `CanonicalQuasimodule.proj_image_orthComp`,
  `CanonicalQuasimodule.orthComp_orthComp_eq_univ_pi`: product decomposition of orthogonal
  companions and double orthogonal companions.
- `ClosedSubquasimodule.projClosed`, `ClosedSubquasimodule.coe_projClosed`,
  `ClosedSubquasimodule.mem_projClosed_iff`, `ClosedSubquasimodule.pi`,
  `ClosedSubquasimodule.coe_pi`, `ClosedSubquasimodule.mem_pi_iff`,
  `CanonicalQuasimodule.closedSubquasimodule_iff_exists_pi`,
  `ClosedSubquasimodule.pi_projClosed_eq`, `ClosedSubquasimodule.projClosed_pi_eq`:
  product characterization of closed subquasimodules.
- `CanonicalQuasimodule.closedSubquasimoduleOrderIsoPi`,
  `CanonicalQuasimodule.closedSubquasimoduleOrderIsoPi_def`,
  `CanonicalQuasimodule.coe_closedSubquasimoduleOrderIsoPi_apply`,
  `CanonicalQuasimodule.coe_closedSubquasimoduleOrderIsoPi_symm_apply`,
  `CanonicalQuasimodule.closedSubquasimoduleOrderIsoPi_orth`: order isomorphism from
  `ClosedSubquasimodule L (CanonicalQuasimodule K)` onto the product of factor lattices,
  intertwining orthogonality when factors are $0$-distributive.
- `CanonicalQuasimodule.orthClosureHomFun`, `CanonicalQuasimodule.orthClosureBoundedLatticeHom`,
  `CanonicalQuasimodule.orthClosureBoundedLatticeHom_map_orth`,
  `CanonicalQuasimodule.orthClosureBoundedLatticeHom_surjective`,
  `CanonicalQuasimodule.orthClosureCompleteLatticeHom`,
  `CanonicalQuasimodule.orthClosureCompleteLatticeHom_map_iSup`,
  `CanonicalQuasimodule.orthClosureCompleteLatticeHom_map_iInf`,
  `CanonicalQuasimodule.orthClosureCompleteLatticeHom_map_orth`,
  `CanonicalQuasimodule.orthClosureCompleteLatticeHom_surjective`,
  `CanonicalQuasimodule.orthClosureCompleteLatticeHomOfIInf`: sufficient conditions for double
  orthogonal closure to be a surjective bounded or complete lattice homomorphism.
- `CanonicalQuasimodule.finThreeMid`, `CanonicalQuasimodule.finThree_hsInf`,
  `CanonicalQuasimodule.finThree_hinf`, `CanonicalQuasimodule.finThree_witness`,
  `CanonicalQuasimodule.withBotWithTopNatDual_hinf`,
  `CanonicalQuasimodule.withBotWithTopNatDual_not_hsInf`,
  `CanonicalQuasimodule.hinf_not_implies_hsInf`: finite 3-element/2-element non-injective complete
  homomorphism witness on `Fin 3` and infinite separation witness on `WithBot (WithTop ℕᵒᵈ)`
  showing that binary meet preservation does not imply arbitrary meet preservation.

## Source correspondence

From `main.tex` (lines 349–420 and lines 626–657):

- Projections and products of subquasimodules (`\label{lem6}`, lines 349–363):
  `CanonicalQuasimodule.projSub`, `CanonicalQuasimodule.proj_image_mem_subquasimodule`,
  `Subquasimodule.pi`, `CanonicalQuasimodule.univ_pi_isSubquasimodule_iff`.
- Product decomposition of orthogonal companions (`\label{lem1}`, lines 367–381):
  `CanonicalQuasimodule.orthComp_eq_univ_pi`.
- Product characterization of closed subquasimodules (`\label{th3}`, lines 385–409):
  `ClosedSubquasimodule.projClosed`, `ClosedSubquasimodule.pi`,
  `CanonicalQuasimodule.closedSubquasimodule_iff_exists_pi`,
  `ClosedSubquasimodule.pi_projClosed_eq`, `ClosedSubquasimodule.projClosed_pi_eq`.
- Product order isomorphism for closed subquasimodules (`\label{cor1}`, lines 413–419):
  `CanonicalQuasimodule.closedSubquasimoduleOrderIsoPi`,
  `CanonicalQuasimodule.closedSubquasimoduleOrderIsoPi_orth`.
- Homomorphism and complete homomorphism criteria (lines 628–656):
  `CanonicalQuasimodule.orthClosureHomFun`, `CanonicalQuasimodule.orthClosureBoundedLatticeHom`,
  `CanonicalQuasimodule.orthClosureCompleteLatticeHom`,
  `CanonicalQuasimodule.orthClosureCompleteLatticeHomOfIInf`.

-/

@[expose] public section

namespace Papers.arxiv_2411_00730

section Helpers

private theorem proj_image_univ_pi_eq {L I : Type*} [Lattice L] [OrderBot L]
    {K : I → Order.Ideal L} (M : ∀ i : I, Set (IdealQuasimodule (K i)))
    (hzero : ∀ i : I, (0 : IdealQuasimodule (K i)) ∈ M i) (i : I) :
    CanonicalQuasimodule.proj i '' Set.pi Set.univ M = M i := by
  classical
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [CanonicalQuasimodule.proj_apply]
    exact hx i trivial
  · intro ha
    refine ⟨fun j ↦ if h : j = i then h ▸ a else 0, fun j _ ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hji
      · subst hji; exact ha
      · exact hzero j
    · simp [CanonicalQuasimodule.proj_apply]

end Helpers

section SubquasimoduleProduct

namespace CanonicalQuasimodule

variable {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}

/-- The `i`-th coordinate projection of a subquasimodule `P` of `CanonicalQuasimodule K`,
forming a subquasimodule of `IdealQuasimodule (K i)`. -/
def projSub (i : I) (P : Subquasimodule L (CanonicalQuasimodule K)) :
    Subquasimodule L (IdealQuasimodule (K i)) where
  carrier := proj i '' (P : Set (CanonicalQuasimodule K))
  zero_mem' := ⟨0, P.zero_mem, proj_zero i⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, P.add_mem hx hy, proj_add i x y⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, rfl⟩
    exact ⟨a • x, P.smul_mem a hx, proj_smul i a x⟩

@[simp, grind =]
theorem coe_projSub (i : I) (P : Subquasimodule L (CanonicalQuasimodule K)) :
    (projSub i P : Set (IdealQuasimodule (K i))) =
      proj i '' (P : Set (CanonicalQuasimodule K)) :=
  rfl

@[simp, grind =]
theorem mem_projSub_iff {i : I} {P : Subquasimodule L (CanonicalQuasimodule K)}
    {a : IdealQuasimodule (K i)} :
    a ∈ projSub i P ↔ ∃ x ∈ P, proj i x = a :=
  Iff.rfl

/-- For any subquasimodule `P` of `CanonicalQuasimodule K`, its `i`-th coordinate image
`proj i '' (P : Set _)` is the carrier of a subquasimodule of `IdealQuasimodule (K i)`. -/
theorem proj_image_mem_subquasimodule (i : I)
    (P : Subquasimodule L (CanonicalQuasimodule K)) :
    ∃ Pᵢ : Subquasimodule L (IdealQuasimodule (K i)),
      (Pᵢ : Set (IdealQuasimodule (K i))) = proj i '' (P : Set (CanonicalQuasimodule K)) :=
  ⟨projSub i P, coe_projSub i P⟩

end CanonicalQuasimodule

namespace Subquasimodule

variable {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}

/-- The Cartesian product of a family of subquasimodules `M i` of `IdealQuasimodule (K i)`,
forming a subquasimodule of `CanonicalQuasimodule K`. -/
def pi (M : ∀ i : I, Subquasimodule L (IdealQuasimodule (K i))) :
    Subquasimodule L (CanonicalQuasimodule K) where
  carrier := Set.pi Set.univ fun i ↦ (M i : Set (IdealQuasimodule (K i)))
  zero_mem' i _ := (M i).zero_mem
  add_mem' hx hy i hi := (M i).add_mem (hx i hi) (hy i hi)
  smul_mem' a _ hx i hi := (M i).smul_mem a (hx i hi)

@[simp, grind =]
theorem coe_pi (M : ∀ i : I, Subquasimodule L (IdealQuasimodule (K i))) :
    (Subquasimodule.pi M : Set (CanonicalQuasimodule K)) =
      Set.pi Set.univ fun i ↦ (M i : Set (IdealQuasimodule (K i))) :=
  rfl

@[simp, grind =]
theorem mem_pi_iff {M : ∀ i : I, Subquasimodule L (IdealQuasimodule (K i))}
    {x : CanonicalQuasimodule K} :
    x ∈ Subquasimodule.pi M ↔ ∀ i : I, x i ∈ M i :=
  ⟨fun h i ↦ h i trivial, fun h i _ ↦ h i⟩

end Subquasimodule

namespace CanonicalQuasimodule

variable {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}

/-- A product `Set.pi Set.univ M` is the carrier of a subquasimodule of `CanonicalQuasimodule K`
if and only if each `M i` is the carrier of a subquasimodule of `IdealQuasimodule (K i)`. -/
theorem univ_pi_isSubquasimodule_iff (M : ∀ i : I, Set (IdealQuasimodule (K i))) :
    (∃ P : Subquasimodule L (CanonicalQuasimodule K),
        (P : Set (CanonicalQuasimodule K)) = Set.pi Set.univ M) ↔
      ∀ i : I, ∃ Pᵢ : Subquasimodule L (IdealQuasimodule (K i)),
        (Pᵢ : Set (IdealQuasimodule (K i))) = M i := by
  constructor
  · rintro ⟨P, hP⟩ i
    refine ⟨projSub i P, ?_⟩
    have hzero : (0 : CanonicalQuasimodule K) ∈ Set.pi Set.univ M := by
      rw [← hP]
      exact P.zero_mem
    rw [coe_projSub, hP]
    exact proj_image_univ_pi_eq M (fun j ↦ hzero j trivial) i
  · intro h
    choose Pᵢ hPᵢ using h
    refine ⟨Subquasimodule.pi Pᵢ, ?_⟩
    rw [Subquasimodule.coe_pi]
    simp only [hPᵢ]

end CanonicalQuasimodule

end SubquasimoduleProduct

section OrthCompProduct

namespace CanonicalQuasimodule

variable {L I : Type*} [Lattice L] [OrderBot L] {K : I → Order.Ideal L}

/-- The orthogonal companion of a subset `P` of `CanonicalQuasimodule K` equals the Cartesian
product of the orthogonal companions of its coordinate projections. -/
theorem orthComp_eq_univ_pi (P : Set (CanonicalQuasimodule K)) :
    Quasimodule.orthComp P = Set.pi Set.univ fun i ↦ Quasimodule.orthComp (proj i '' P) := by
  ext a
  simp only [Quasimodule.mem_orthComp_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Pi.disjoint_iff,
    proj_apply]
  exact ⟨fun h i x hx ↦ h x hx i, fun h x hx i ↦ h i x hx⟩

/-- Coordinate projection commutes with taking the orthogonal companion in
`CanonicalQuasimodule K`. -/
theorem proj_image_orthComp (i : I) (P : Set (CanonicalQuasimodule K)) :
    proj i '' Quasimodule.orthComp P = Quasimodule.orthComp (proj i '' P) := by
  rw [orthComp_eq_univ_pi P]
  exact proj_image_univ_pi_eq (fun j ↦ Quasimodule.orthComp (proj j '' P))
    (fun j _ _ ↦ disjoint_bot_left) i

/-- The double orthogonal companion of a subset `P` of `CanonicalQuasimodule K` equals the
Cartesian product of the double orthogonal companions of its coordinate projections. -/
theorem orthComp_orthComp_eq_univ_pi (P : Set (CanonicalQuasimodule K)) :
    Quasimodule.orthComp (Quasimodule.orthComp P) =
      Set.pi Set.univ fun i ↦ Quasimodule.orthComp (Quasimodule.orthComp (proj i '' P)) := by
  rw [orthComp_eq_univ_pi (Quasimodule.orthComp P)]
  simp only [proj_image_orthComp]

end CanonicalQuasimodule

end OrthCompProduct

section ClosedProduct

namespace ClosedSubquasimodule

variable {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}

/-- The `i`-th coordinate projection of a closed subquasimodule `P` of `CanonicalQuasimodule K`,
forming a closed subquasimodule of `IdealQuasimodule (K i)`. -/
def projClosed (i : I) (P : ClosedSubquasimodule L (CanonicalQuasimodule K)) :
    ClosedSubquasimodule L (IdealQuasimodule (K i)) where
  toSubquasimodule := CanonicalQuasimodule.projSub i P.toSubquasimodule
  isClosed' := by
    classical
    rw [Quasimodule.isClosed_iff, Subquasimodule.carrier_eq_coe,
      CanonicalQuasimodule.coe_projSub, coe_toSubquasimodule]
    refine Set.Subset.antisymm ?_ (Quasimodule.subset_orthComp_orthComp _)
    intro y hy
    let x : CanonicalQuasimodule K := fun j ↦ if h : j = i then h ▸ y else 0
    have hx_pi : x ∈ Set.pi Set.univ fun j ↦
        Quasimodule.orthComp (Quasimodule.orthComp
          (CanonicalQuasimodule.proj j '' (P : Set (CanonicalQuasimodule K)))) := by
      intro j _
      dsimp only [x]
      split_ifs with hji
      · subst hji; exact hy
      · intro z _
        exact disjoint_bot_left
    rw [← CanonicalQuasimodule.orthComp_orthComp_eq_univ_pi, P.isClosed] at hx_pi
    refine ⟨x, hx_pi, ?_⟩
    simp [x, CanonicalQuasimodule.proj_apply]

@[simp, grind =]
theorem coe_projClosed (i : I) (P : ClosedSubquasimodule L (CanonicalQuasimodule K)) :
    (projClosed i P : Set (IdealQuasimodule (K i))) =
      CanonicalQuasimodule.proj i '' (P : Set (CanonicalQuasimodule K)) :=
  rfl

@[simp, grind =]
theorem mem_projClosed_iff {i : I} {P : ClosedSubquasimodule L (CanonicalQuasimodule K)}
    {a : IdealQuasimodule (K i)} :
    a ∈ projClosed i P ↔ ∃ x ∈ P, CanonicalQuasimodule.proj i x = a :=
  Iff.rfl

/-- The Cartesian product of a family of closed subquasimodules `Pᵢ i` of
`IdealQuasimodule (K i)`, forming a closed subquasimodule of `CanonicalQuasimodule K`. -/
def pi (Pᵢ : ∀ i : I, ClosedSubquasimodule L (IdealQuasimodule (K i))) :
    ClosedSubquasimodule L (CanonicalQuasimodule K) where
  toSubquasimodule := Subquasimodule.pi fun i ↦ (Pᵢ i).toSubquasimodule
  isClosed' := by
    rw [Quasimodule.isClosed_iff, Subquasimodule.carrier_eq_coe, Subquasimodule.coe_pi]
    simp only [coe_toSubquasimodule]
    rw [CanonicalQuasimodule.orthComp_orthComp_eq_univ_pi]
    ext x
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
    refine forall_congr' fun i ↦ ?_
    have himg : CanonicalQuasimodule.proj i ''
        (Set.pi Set.univ fun j ↦ (Pᵢ j : Set (IdealQuasimodule (K j)))) =
        (Pᵢ i : Set (IdealQuasimodule (K i))) :=
      proj_image_univ_pi_eq (fun j ↦ (Pᵢ j : Set (IdealQuasimodule (K j))))
        (fun j ↦ (Pᵢ j).toSubquasimodule.zero_mem) i
    rw [himg, (Pᵢ i).isClosed]

@[simp, grind =]
theorem coe_pi (Pᵢ : ∀ i : I, ClosedSubquasimodule L (IdealQuasimodule (K i))) :
    (ClosedSubquasimodule.pi Pᵢ : Set (CanonicalQuasimodule K)) =
      Set.pi Set.univ fun i ↦ (Pᵢ i : Set (IdealQuasimodule (K i))) :=
  rfl

@[simp, grind =]
theorem mem_pi_iff {Pᵢ : ∀ i : I, ClosedSubquasimodule L (IdealQuasimodule (K i))}
    {x : CanonicalQuasimodule K} :
    x ∈ ClosedSubquasimodule.pi Pᵢ ↔ ∀ i : I, x i ∈ Pᵢ i :=
  ⟨fun h i ↦ h i trivial, fun h i _ ↦ h i⟩

/-- Taking coordinate projections followed by the product recovers any closed subquasimodule of
`CanonicalQuasimodule K`. -/
theorem pi_projClosed_eq (P : ClosedSubquasimodule L (CanonicalQuasimodule K)) :
    ClosedSubquasimodule.pi (fun i ↦ projClosed i P) = P := by
  apply SetLike.coe_injective
  rw [coe_pi]
  refine Set.Subset.antisymm ?_ fun x hx i _ ↦ ⟨x, hx, rfl⟩
  intro x hx
  have hx' : x ∈ Set.pi Set.univ fun i ↦
      Quasimodule.orthComp (Quasimodule.orthComp
        (CanonicalQuasimodule.proj i '' (P : Set (CanonicalQuasimodule K)))) := by
    intro i _
    exact Quasimodule.subset_orthComp_orthComp _ (hx i trivial)
  rw [← CanonicalQuasimodule.orthComp_orthComp_eq_univ_pi, P.isClosed] at hx'
  exact hx'

/-- Projecting a product of closed subquasimodules onto the `i`-th coordinate recovers the `i`-th
factor. -/
theorem projClosed_pi_eq (Pᵢ : ∀ i : I, ClosedSubquasimodule L (IdealQuasimodule (K i))) (i : I) :
    projClosed i (ClosedSubquasimodule.pi Pᵢ) = Pᵢ i := by
  apply SetLike.coe_injective
  rw [coe_projClosed, coe_pi]
  exact proj_image_univ_pi_eq (fun j ↦ (Pᵢ j : Set (IdealQuasimodule (K j))))
    (fun j ↦ (Pᵢ j).toSubquasimodule.zero_mem) i

end ClosedSubquasimodule

namespace CanonicalQuasimodule

variable {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}

/-- A subset `P` of `CanonicalQuasimodule K` is the carrier of a closed subquasimodule if and
only if it is a Cartesian product of carriers of closed subquasimodules of the ideal factors. -/
theorem closedSubquasimodule_iff_exists_pi (P : Set (CanonicalQuasimodule K)) :
    (∃ C : ClosedSubquasimodule L (CanonicalQuasimodule K),
        (C : Set (CanonicalQuasimodule K)) = P) ↔
      ∃ Cᵢ : ∀ i : I, ClosedSubquasimodule L (IdealQuasimodule (K i)),
        Set.pi Set.univ (fun i ↦ (Cᵢ i : Set (IdealQuasimodule (K i)))) = P := by
  constructor
  · rintro ⟨C, rfl⟩
    refine ⟨fun i ↦ ClosedSubquasimodule.projClosed i C, ?_⟩
    rw [← ClosedSubquasimodule.coe_pi, ClosedSubquasimodule.pi_projClosed_eq]
  · rintro ⟨Cᵢ, rfl⟩
    exact ⟨ClosedSubquasimodule.pi Cᵢ, ClosedSubquasimodule.coe_pi Cᵢ⟩

variable (L K) in
/-- Order isomorphism between the complete lattice of closed subquasimodules of
`CanonicalQuasimodule K` and the dependent product of the complete lattices of closed
subquasimodules of the ideal factors `IdealQuasimodule (K i)`. -/
def closedSubquasimoduleOrderIsoPi :
    ClosedSubquasimodule L (CanonicalQuasimodule K) ≃o
      ∀ i : I, ClosedSubquasimodule L (IdealQuasimodule (K i)) where
  toFun P i := ClosedSubquasimodule.projClosed i P
  invFun Pᵢ := ClosedSubquasimodule.pi Pᵢ
  left_inv P := ClosedSubquasimodule.pi_projClosed_eq P
  right_inv Pᵢ := funext fun i ↦ ClosedSubquasimodule.projClosed_pi_eq Pᵢ i
  map_rel_iff' {P₁ P₂} := by
    constructor
    · intro h x hx
      have h' : ClosedSubquasimodule.pi (fun i ↦ ClosedSubquasimodule.projClosed i P₁) ≤
          ClosedSubquasimodule.pi (fun i ↦ ClosedSubquasimodule.projClosed i P₂) := by
        intro w hw i hi
        exact h i (hw i hi)
      rw [ClosedSubquasimodule.pi_projClosed_eq, ClosedSubquasimodule.pi_projClosed_eq] at h'
      exact h' hx
    · rintro h i _ ⟨x, hx, rfl⟩
      exact ⟨x, h hx, rfl⟩

/-- Definitional characterization of `closedSubquasimoduleOrderIsoPi`. -/
theorem closedSubquasimoduleOrderIsoPi_def
    (P : ClosedSubquasimodule L (CanonicalQuasimodule K)) :
    closedSubquasimoduleOrderIsoPi L K P = fun i ↦ ClosedSubquasimodule.projClosed i P :=
  rfl

theorem closedSubquasimoduleOrderIsoPi_apply
    (P : ClosedSubquasimodule L (CanonicalQuasimodule K)) (i : I) :
    closedSubquasimoduleOrderIsoPi L K P i = ClosedSubquasimodule.projClosed i P :=
  rfl

theorem closedSubquasimoduleOrderIsoPi_symm_apply
    (Pᵢ : ∀ i : I, ClosedSubquasimodule L (IdealQuasimodule (K i))) :
    (closedSubquasimoduleOrderIsoPi L K).symm Pᵢ = ClosedSubquasimodule.pi Pᵢ :=
  rfl

@[simp, grind =]
theorem coe_closedSubquasimoduleOrderIsoPi_apply
    (P : ClosedSubquasimodule L (CanonicalQuasimodule K)) (i : I) :
    (closedSubquasimoduleOrderIsoPi L K P i : Set (IdealQuasimodule (K i))) =
      proj i '' (P : Set (CanonicalQuasimodule K)) :=
  rfl

@[simp, grind =]
theorem coe_closedSubquasimoduleOrderIsoPi_symm_apply
    (Pᵢ : ∀ i : I, ClosedSubquasimodule L (IdealQuasimodule (K i))) :
    ((closedSubquasimoduleOrderIsoPi L K).symm Pᵢ : Set (CanonicalQuasimodule K)) =
      Set.pi Set.univ fun i ↦ (Pᵢ i : Set (IdealQuasimodule (K i))) :=
  rfl

/-- Under $0$-distributivity of every factor, `closedSubquasimoduleOrderIsoPi` intertwines
orthogonality `ClosedSubquasimodule.orth` with coordinatewise `IdealQuasimodule.closedOrth`. -/
theorem closedSubquasimoduleOrderIsoPi_orth
    [∀ i, IsZeroDistributive (IdealQuasimodule (K i))]
    (P : ClosedSubquasimodule L (CanonicalQuasimodule K)) :
    closedSubquasimoduleOrderIsoPi L K P.orth =
      fun i ↦ IdealQuasimodule.closedOrth (closedSubquasimoduleOrderIsoPi L K P i) := by
  funext i
  apply SetLike.coe_injective
  rw [coe_closedSubquasimoduleOrderIsoPi_apply, ClosedSubquasimodule.coe_orth,
    IdealQuasimodule.coe_closedOrth, coe_closedSubquasimoduleOrderIsoPi_apply]
  exact proj_image_orthComp i (P : Set (CanonicalQuasimodule K))

end CanonicalQuasimodule

end ClosedProduct

section HomomorphismCriteria

namespace CanonicalQuasimodule

section OrthClosureHom

variable {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}
  [∀ i, IsZeroDistributive (IdealQuasimodule (K i))]

/-- The double orthogonal closure map from `Subquasimodule L (CanonicalQuasimodule K)` to
`ClosedSubquasimodule L (CanonicalQuasimodule K)`. -/
def orthClosureHomFun (P : Subquasimodule L (CanonicalQuasimodule K)) :
    ClosedSubquasimodule L (CanonicalQuasimodule K) :=
  orthClosureSub (P : Set (CanonicalQuasimodule K))

theorem orthClosureHomFun_def (P : Subquasimodule L (CanonicalQuasimodule K)) :
    orthClosureHomFun P = orthClosureSub (P : Set (CanonicalQuasimodule K)) :=
  rfl

@[simp, grind =]
theorem coe_orthClosureHomFun (P : Subquasimodule L (CanonicalQuasimodule K)) :
    (orthClosureHomFun P : Set (CanonicalQuasimodule K)) =
      Quasimodule.orthComp (Quasimodule.orthComp (P : Set (CanonicalQuasimodule K))) :=
  rfl

@[simp, grind =]
theorem orthClosureHomFun_bot :
    orthClosureHomFun (⊥ : Subquasimodule L (CanonicalQuasimodule K)) = ⊥ := by
  apply SetLike.coe_injective
  rw [coe_orthClosureHomFun, Subquasimodule.coe_bot, singleton_zero_orthComp, univ_orthComp,
    coe_bot_closedSubquasimodule]

@[simp, grind =]
theorem orthClosureHomFun_top :
    orthClosureHomFun (⊤ : Subquasimodule L (CanonicalQuasimodule K)) = ⊤ := by
  apply SetLike.coe_injective
  rw [coe_orthClosureHomFun, Subquasimodule.coe_top, univ_orthComp, singleton_zero_orthComp,
    ClosedSubquasimodule.coe_top]

@[simp, grind =]
theorem orthClosureHomFun_sSup (S : Set (Subquasimodule L (CanonicalQuasimodule K))) :
    orthClosureHomFun (sSup S) = sSup (orthClosureHomFun '' S) := by
  refine le_antisymm ?_ ?_
  · rw [orthClosureHomFun_def, orthClosureSub_le_iff]
    change sSup S ≤ (sSup (orthClosureHomFun '' S)).toSubquasimodule
    refine sSup_le fun P hP x hx ↦ ?_
    have hle : orthClosureHomFun P ≤ sSup (orthClosureHomFun '' S) := le_sSup ⟨P, hP, rfl⟩
    exact hle (subset_orthClosureSub _ hx)
  · refine sSup_le ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [orthClosureHomFun_def, orthClosureSub_le_iff]
    exact fun x hx ↦ subset_orthClosureSub _ (le_sSup hP hx)

@[simp, grind =]
theorem orthClosureHomFun_iSup {ι : Sort*}
    (P : ι → Subquasimodule L (CanonicalQuasimodule K)) :
    orthClosureHomFun (⨆ j, P j) = ⨆ j, orthClosureHomFun (P j) := by
  rw [iSup, iSup, orthClosureHomFun_sSup, ← Set.range_comp]
  rfl

@[simp, grind =]
theorem orthClosureHomFun_sup (P R : Subquasimodule L (CanonicalQuasimodule K)) :
    orthClosureHomFun (P ⊔ R) = orthClosureHomFun P ⊔ orthClosureHomFun R := by
  have h := orthClosureHomFun_sSup ({P, R} : Set (Subquasimodule L (CanonicalQuasimodule K)))
  simpa only [sSup_pair, Set.image_insert_eq, Set.image_singleton] using h

@[simp, grind =]
theorem orthClosureHomFun_orthCompSub (P : Subquasimodule L (CanonicalQuasimodule K)) :
    orthClosureHomFun (orthCompSub (P : Set (CanonicalQuasimodule K))) =
      (orthClosureHomFun P).orth := by
  apply SetLike.coe_injective
  rw [coe_orthClosureHomFun, coe_orthCompSub, Quasimodule.orthComp_orthComp_orthComp,
    ClosedSubquasimodule.coe_orth, coe_orthClosureHomFun, Quasimodule.orthComp_orthComp_orthComp]

@[simp, grind =]
theorem orthClosureHomFun_toSubquasimodule
    (C : ClosedSubquasimodule L (CanonicalQuasimodule K)) :
    orthClosureHomFun C.toSubquasimodule = C := by
  apply SetLike.coe_injective
  rw [coe_orthClosureHomFun, ClosedSubquasimodule.coe_toSubquasimodule, C.isClosed]

/-- The double orthogonal closure map `orthClosureHomFun` is surjective onto
`ClosedSubquasimodule L (CanonicalQuasimodule K)`. -/
theorem orthClosureHomFun_surjective :
    Function.Surjective (orthClosureHomFun (L := L) (K := K)) :=
  fun C ↦ ⟨C.toSubquasimodule, orthClosureHomFun_toSubquasimodule C⟩

/-- If double orthogonal closure preserves binary intersections of subquasimodules, then
`orthClosureHomFun` defines a `BoundedLatticeHom` from `Subquasimodule L (CanonicalQuasimodule K)`
onto `ClosedSubquasimodule L (CanonicalQuasimodule K)`. -/
def orthClosureBoundedLatticeHom
    (hinf : ∀ P R : Subquasimodule L (CanonicalQuasimodule K),
      orthClosureSub ((P ⊓ R : Subquasimodule L (CanonicalQuasimodule K)) :
          Set (CanonicalQuasimodule K)) =
        orthClosureSub (P : Set (CanonicalQuasimodule K)) ⊓
          orthClosureSub (R : Set (CanonicalQuasimodule K))) :
    BoundedLatticeHom (Subquasimodule L (CanonicalQuasimodule K))
      (ClosedSubquasimodule L (CanonicalQuasimodule K)) where
  toFun := orthClosureHomFun
  map_sup' := orthClosureHomFun_sup
  map_inf' := hinf
  map_top' := orthClosureHomFun_top
  map_bot' := orthClosureHomFun_bot

theorem orthClosureBoundedLatticeHom_def
    (hinf : ∀ P R : Subquasimodule L (CanonicalQuasimodule K),
      orthClosureSub ((P ⊓ R : Subquasimodule L (CanonicalQuasimodule K)) :
          Set (CanonicalQuasimodule K)) =
        orthClosureSub (P : Set (CanonicalQuasimodule K)) ⊓
          orthClosureSub (R : Set (CanonicalQuasimodule K)))
    (P : Subquasimodule L (CanonicalQuasimodule K)) :
    orthClosureBoundedLatticeHom hinf P = orthClosureSub (P : Set (CanonicalQuasimodule K)) :=
  rfl

@[simp, grind =]
theorem orthClosureBoundedLatticeHom_apply
    (hinf : ∀ P R : Subquasimodule L (CanonicalQuasimodule K),
      orthClosureSub ((P ⊓ R : Subquasimodule L (CanonicalQuasimodule K)) :
          Set (CanonicalQuasimodule K)) =
        orthClosureSub (P : Set (CanonicalQuasimodule K)) ⊓
          orthClosureSub (R : Set (CanonicalQuasimodule K)))
    (P : Subquasimodule L (CanonicalQuasimodule K)) :
    orthClosureBoundedLatticeHom hinf P = orthClosureHomFun P :=
  rfl

/-- Under the binary intersection preservation hypothesis, `orthClosureBoundedLatticeHom` sends
the orthogonal companion subquasimodule `orthCompSub P` to `(orthClosureSub P).orth`. -/
theorem orthClosureBoundedLatticeHom_map_orth
    (hinf : ∀ P R : Subquasimodule L (CanonicalQuasimodule K),
      orthClosureSub ((P ⊓ R : Subquasimodule L (CanonicalQuasimodule K)) :
          Set (CanonicalQuasimodule K)) =
        orthClosureSub (P : Set (CanonicalQuasimodule K)) ⊓
          orthClosureSub (R : Set (CanonicalQuasimodule K)))
    (P : Subquasimodule L (CanonicalQuasimodule K)) :
    orthClosureBoundedLatticeHom hinf (orthCompSub (P : Set (CanonicalQuasimodule K))) =
      (orthClosureSub (P : Set (CanonicalQuasimodule K))).orth :=
  orthClosureHomFun_orthCompSub P

/-- Under the binary intersection preservation hypothesis, `orthClosureBoundedLatticeHom` is
surjective onto `ClosedSubquasimodule L (CanonicalQuasimodule K)`. -/
theorem orthClosureBoundedLatticeHom_surjective
    (hinf : ∀ P R : Subquasimodule L (CanonicalQuasimodule K),
      orthClosureSub ((P ⊓ R : Subquasimodule L (CanonicalQuasimodule K)) :
          Set (CanonicalQuasimodule K)) =
        orthClosureSub (P : Set (CanonicalQuasimodule K)) ⊓
          orthClosureSub (R : Set (CanonicalQuasimodule K))) :
    Function.Surjective (orthClosureBoundedLatticeHom hinf) :=
  orthClosureHomFun_surjective

/-- If double orthogonal closure preserves arbitrary set infima of subquasimodules, then
`orthClosureHomFun` defines a `CompleteLatticeHom` from
`Subquasimodule L (CanonicalQuasimodule K)` onto
`ClosedSubquasimodule L (CanonicalQuasimodule K)`. -/
def orthClosureCompleteLatticeHom
    (hsInf : ∀ S : Set (Subquasimodule L (CanonicalQuasimodule K)),
      orthClosureSub ((sInf S : Subquasimodule L (CanonicalQuasimodule K)) :
          Set (CanonicalQuasimodule K)) =
        sInf ((fun P : Subquasimodule L (CanonicalQuasimodule K) ↦
          orthClosureSub (P : Set (CanonicalQuasimodule K))) '' S)) :
    CompleteLatticeHom (Subquasimodule L (CanonicalQuasimodule K))
      (ClosedSubquasimodule L (CanonicalQuasimodule K)) where
  toFun := orthClosureHomFun
  map_sInf' := hsInf
  map_sSup' := orthClosureHomFun_sSup

theorem orthClosureCompleteLatticeHom_def
    (hsInf : ∀ S : Set (Subquasimodule L (CanonicalQuasimodule K)),
      orthClosureSub ((sInf S : Subquasimodule L (CanonicalQuasimodule K)) :
          Set (CanonicalQuasimodule K)) =
        sInf ((fun P : Subquasimodule L (CanonicalQuasimodule K) ↦
          orthClosureSub (P : Set (CanonicalQuasimodule K))) '' S))
    (P : Subquasimodule L (CanonicalQuasimodule K)) :
    orthClosureCompleteLatticeHom hsInf P = orthClosureSub (P : Set (CanonicalQuasimodule K)) :=
  rfl

@[simp, grind =]
theorem orthClosureCompleteLatticeHom_apply
    (hsInf : ∀ S : Set (Subquasimodule L (CanonicalQuasimodule K)),
      orthClosureSub ((sInf S : Subquasimodule L (CanonicalQuasimodule K)) :
          Set (CanonicalQuasimodule K)) =
        sInf ((fun P : Subquasimodule L (CanonicalQuasimodule K) ↦
          orthClosureSub (P : Set (CanonicalQuasimodule K))) '' S))
    (P : Subquasimodule L (CanonicalQuasimodule K)) :
    orthClosureCompleteLatticeHom hsInf P = orthClosureHomFun P :=
  rfl

/-- Under `hsInf`, `orthClosureCompleteLatticeHom` preserves arbitrary indexed joins `⨆`. -/
theorem orthClosureCompleteLatticeHom_map_iSup
    (hsInf : ∀ S : Set (Subquasimodule L (CanonicalQuasimodule K)),
      orthClosureSub ((sInf S : Subquasimodule L (CanonicalQuasimodule K)) :
          Set (CanonicalQuasimodule K)) =
        sInf ((fun P : Subquasimodule L (CanonicalQuasimodule K) ↦
          orthClosureSub (P : Set (CanonicalQuasimodule K))) '' S))
    {ι : Sort*} (P : ι → Subquasimodule L (CanonicalQuasimodule K)) :
    orthClosureCompleteLatticeHom hsInf (⨆ j, P j) =
      ⨆ j, orthClosureSub (P j : Set (CanonicalQuasimodule K)) :=
  map_iSup (orthClosureCompleteLatticeHom hsInf) P

/-- Under `hsInf`, `orthClosureCompleteLatticeHom` preserves arbitrary indexed meets `⨅`. -/
theorem orthClosureCompleteLatticeHom_map_iInf
    (hsInf : ∀ S : Set (Subquasimodule L (CanonicalQuasimodule K)),
      orthClosureSub ((sInf S : Subquasimodule L (CanonicalQuasimodule K)) :
          Set (CanonicalQuasimodule K)) =
        sInf ((fun P : Subquasimodule L (CanonicalQuasimodule K) ↦
          orthClosureSub (P : Set (CanonicalQuasimodule K))) '' S))
    {ι : Sort*} (P : ι → Subquasimodule L (CanonicalQuasimodule K)) :
    orthClosureCompleteLatticeHom hsInf (⨅ j, P j) =
      ⨅ j, orthClosureSub (P j : Set (CanonicalQuasimodule K)) :=
  map_iInf (orthClosureCompleteLatticeHom hsInf) P

/-- Under `hsInf`, `orthClosureCompleteLatticeHom` sends `orthCompSub P` to
`(orthClosureSub P).orth`. -/
theorem orthClosureCompleteLatticeHom_map_orth
    (hsInf : ∀ S : Set (Subquasimodule L (CanonicalQuasimodule K)),
      orthClosureSub ((sInf S : Subquasimodule L (CanonicalQuasimodule K)) :
          Set (CanonicalQuasimodule K)) =
        sInf ((fun P : Subquasimodule L (CanonicalQuasimodule K) ↦
          orthClosureSub (P : Set (CanonicalQuasimodule K))) '' S))
    (P : Subquasimodule L (CanonicalQuasimodule K)) :
    orthClosureCompleteLatticeHom hsInf (orthCompSub (P : Set (CanonicalQuasimodule K))) =
      (orthClosureSub (P : Set (CanonicalQuasimodule K))).orth :=
  orthClosureHomFun_orthCompSub P

/-- Under `hsInf`, `orthClosureCompleteLatticeHom` is surjective onto
`ClosedSubquasimodule L (CanonicalQuasimodule K)`. -/
theorem orthClosureCompleteLatticeHom_surjective
    (hsInf : ∀ S : Set (Subquasimodule L (CanonicalQuasimodule K)),
      orthClosureSub ((sInf S : Subquasimodule L (CanonicalQuasimodule K)) :
          Set (CanonicalQuasimodule K)) =
        sInf ((fun P : Subquasimodule L (CanonicalQuasimodule K) ↦
          orthClosureSub (P : Set (CanonicalQuasimodule K))) '' S)) :
    Function.Surjective (orthClosureCompleteLatticeHom hsInf) :=
  orthClosureHomFun_surjective

end OrthClosureHom

section IndexedCompleteCorollary

/-- Indexed-family corollary of `orthClosureCompleteLatticeHom`: assuming preservation of `⨅`
over all index types in `Type (max u v)`, `orthClosureHomFun` forms a `CompleteLatticeHom`. -/
def orthClosureCompleteLatticeHomOfIInf.{u, v} {L : Type u} {I : Type v}
    [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}
    [∀ i, IsZeroDistributive (IdealQuasimodule (K i))]
    (hiInf : ∀ (J : Type (max u v)) (P : J → Subquasimodule L (CanonicalQuasimodule K)),
      orthClosureSub ((⨅ j, P j : Subquasimodule L (CanonicalQuasimodule K)) :
          Set (CanonicalQuasimodule K)) =
        ⨅ j, orthClosureSub (P j : Set (CanonicalQuasimodule K))) :
    CompleteLatticeHom (Subquasimodule L (CanonicalQuasimodule K))
      (ClosedSubquasimodule L (CanonicalQuasimodule K)) :=
  orthClosureCompleteLatticeHom fun S ↦ by
    have h := hiInf S (fun P ↦ P.1)
    rw [sInf_eq_iInf, iInf_subtype']
    conv_rhs => rw [sInf_image, iInf_subtype']
    exact h

end IndexedCompleteCorollary

end CanonicalQuasimodule

end HomomorphismCriteria

section Witnesses

namespace CanonicalQuasimodule

section LinearHelpers

private theorem exists_ne_zero_of_ne_bot {L Q : Type*} [Lattice L] [BoundedOrder L]
    [AddCommMonoid Q] [SMul L Q] [IsQuasimodule L Q] {P : Subquasimodule L Q} (hne : P ≠ ⊥) :
    ∃ x ∈ P, x ≠ (0 : Q) := by
  by_contra h
  push Not at h
  exact hne (le_antisymm (fun x hx ↦ Subquasimodule.mem_bot.2 (h x hx)) bot_le)

private theorem orthClosureSub_eq_top_of_linear_unit_ne_bot
    {L : Type*} [LinearOrder L] [BoundedOrder L]
    (P : Subquasimodule L (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal L))))
    (hne : P ≠ ⊥) :
    orthClosureSub (P : Set (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal L)))) = ⊤ := by
  obtain ⟨x, hxP, hx0⟩ := exists_ne_zero_of_ne_bot hne
  have hxval : (x ()).val ≠ ⊥ := fun h0 ↦
    hx0 (by ext i; cases i; rw [Pi.zero_apply, IdealQuasimodule.val_zero]; exact h0)
  apply SetLike.coe_injective
  rw [coe_orthClosureSub, ClosedSubquasimodule.coe_top, ← singleton_zero_orthComp]
  congr 1
  ext y
  rw [Quasimodule.mem_orthComp_iff, Set.mem_singleton_iff]
  constructor
  · intro hy
    have hdisj := hy x hxP
    rw [orth_iff_forall] at hdisj
    have hinf := hdisj ()
    have hmin : (y ()).val = ⊥ ∨ (x ()).val = ⊥ := by
      rcases le_total (y ()).val (x ()).val with hle | hle
      · left; rwa [inf_eq_left.2 hle] at hinf
      · right; rwa [inf_eq_right.2 hle] at hinf
    rcases hmin with hy0 | hxbot
    · ext i; cases i; rw [Pi.zero_apply, IdealQuasimodule.val_zero]; exact hy0
    · exact absurd hxbot hxval
  · rintro rfl z _
    exact disjoint_bot_left

end LinearHelpers

section FinThreeWitness

/-- The intermediate subquasimodule `{x | (x ()).val ≤ 1}` of
`CanonicalQuasimodule (fun _ : Unit ↦ ⊤)` over `Fin 3`. -/
def finThreeMid :
    Subquasimodule (Fin 3)
      (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3)))) where
  carrier := {x | (x ()).val ≤ (1 : Fin 3)}
  zero_mem' := by
    change ((0 : CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3)))) ()).val ≤ 1
    exact bot_le
  add_mem' hx hy := by
    change ((_ + _ : CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3)))) ()).val ≤ 1
    rw [Pi.add_apply, IdealQuasimodule.val_add]
    exact sup_le hx hy
  smul_mem' a _ hx := by
    change ((a • _ : CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3)))) ()).val ≤ 1
    rw [Pi.smul_apply, IdealQuasimodule.val_smul]
    exact inf_le_right.trans hx

private theorem finThree_vec_eq_zero_iff (a : Fin 3) :
    (fun _ : Unit ↦ (⟨a, trivial⟩ : IdealQuasimodule (⊤ : Order.Ideal (Fin 3)))) = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hval := congrArg (fun f : CanonicalQuasimodule _ ↦ (f ()).val) h
    dsimp only at hval
    rwa [Pi.zero_apply, IdealQuasimodule.val_zero, bot_eq_zero] at hval
  · rintro rfl
    funext i; cases i; apply IdealQuasimodule.ext
    rw [Pi.zero_apply, IdealQuasimodule.val_zero, bot_eq_zero]

private theorem finThree_one_mem_of_ne_bot
    (P : Subquasimodule (Fin 3)
      (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3)))))
    (hne : P ≠ ⊥) :
    (fun _ : Unit ↦ ⟨(1 : Fin 3), trivial⟩) ∈ P := by
  obtain ⟨x, hxP, hx0⟩ := exists_ne_zero_of_ne_bot hne
  have h1le : (1 : Fin 3) ≤ (x ()).val := by
    have hne0 : (x ()).val ≠ 0 := fun h0 ↦ hx0 (by
      funext i; cases i; apply IdealQuasimodule.ext
      rw [Pi.zero_apply, IdealQuasimodule.val_zero, bot_eq_zero]; exact h0)
    have hlt : ((x ()).val : ℕ) < 3 := (x ()).val.isLt
    have hnz : ((x ()).val : ℕ) ≠ 0 := fun h ↦ hne0 (Fin.ext h)
    exact Fin.le_def.2 (by omega)
  have hsmul : (1 : Fin 3) • x = fun _ : Unit ↦ ⟨(1 : Fin 3), trivial⟩ := by
    funext i; cases i; apply IdealQuasimodule.ext
    rw [Pi.smul_apply, IdealQuasimodule.val_smul]
    change (1 : Fin 3) ⊓ (x ()).val = 1
    exact inf_eq_left.2 h1le
  rw [← hsmul]
  exact P.smul_mem 1 hxP

/-- On `L = Fin 3`, `I = Unit`, `K := fun _ ↦ ⊤`, double orthogonal closure preserves arbitrary
set infima `sInf` unconditionally. -/
theorem finThree_hsInf :
    ∀ S : Set (Subquasimodule (Fin 3)
        (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3))))),
      orthClosureSub ((sInf S : Subquasimodule (Fin 3)
            (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3))))) :
          Set (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3))))) =
        sInf ((fun P : Subquasimodule (Fin 3)
            (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3)))) ↦
          orthClosureSub (P :
            Set (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3)))))) '' S) := by
  intro S
  by_cases hbot : (⊥ : Subquasimodule (Fin 3) _) ∈ S
  · have hs : sInf S = ⊥ := le_antisymm (sInf_le hbot) bot_le
    have hbot_img : (⊥ : ClosedSubquasimodule (Fin 3) _) ∈
        (fun P : Subquasimodule (Fin 3) _ ↦ orthClosureSub (P :
          Set (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3)))))) '' S :=
      ⟨⊥, hbot, orthClosureHomFun_bot⟩
    have hrs : sInf ((fun P : Subquasimodule (Fin 3) _ ↦ orthClosureSub (P :
        Set (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3)))))) '' S) = ⊥ :=
      le_antisymm (sInf_le hbot_img) bot_le
    rw [hs, ← orthClosureHomFun_def, orthClosureHomFun_bot, hrs]
  · by_cases hS : S.Nonempty
    · have hs_ne : sInf S ≠ ⊥ := by
        intro hs0
        have hmem : (fun _ : Unit ↦ ⟨(1 : Fin 3), trivial⟩) ∈ sInf S :=
          Subquasimodule.mem_sInf.2 fun P hPS ↦
            finThree_one_mem_of_ne_bot P (fun hP0 ↦ hbot (hP0 ▸ hPS))
        rw [hs0, Subquasimodule.mem_bot, finThree_vec_eq_zero_iff] at hmem
        exact absurd hmem (by decide)
      have hlhs : orthClosureSub ((sInf S : Subquasimodule (Fin 3) _) :
          Set (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3))))) = ⊤ :=
        orthClosureSub_eq_top_of_linear_unit_ne_bot (sInf S) hs_ne
      have hrhs : sInf ((fun P : Subquasimodule (Fin 3) _ ↦ orthClosureSub (P :
          Set (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3)))))) '' S) = ⊤ := by
        rw [eq_top_iff]
        refine le_sInf ?_
        rintro _ ⟨P, hPS, rfl⟩
        dsimp only
        rw [orthClosureSub_eq_top_of_linear_unit_ne_bot P (fun hP0 ↦ hbot (hP0 ▸ hPS))]
      rw [hlhs, hrhs]
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      subst hS
      rw [sInf_empty, Set.image_empty, sInf_empty]
      exact orthClosureHomFun_top

/-- On `L = Fin 3`, `I = Unit`, `K := fun _ ↦ ⊤`, double orthogonal closure also preserves binary
meets `P ⊓ R`. -/
theorem finThree_hinf :
    ∀ P R : Subquasimodule (Fin 3)
        (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3)))),
      orthClosureSub ((P ⊓ R : Subquasimodule (Fin 3)
            (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3))))) :
          Set (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3))))) =
        orthClosureSub (P :
            Set (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3))))) ⊓
          orthClosureSub (R :
            Set (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3))))) := by
  intro P R
  have h := finThree_hsInf {P, R}
  simpa only [sInf_pair, Set.image_insert_eq, Set.image_singleton] using h

private theorem finThree_subquasimodule_eq (P : Subquasimodule (Fin 3)
    (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (Fin 3))))) :
    P = ⊥ ∨ P = finThreeMid ∨ P = ⊤ := by
  by_cases hP : P = ⊥
  · exact Or.inl hP
  · by_cases h2 : (fun _ : Unit ↦ ⟨(2 : Fin 3), trivial⟩) ∈ P
    · right; right
      rw [eq_top_iff]
      intro x _
      have hxle : (x ()).val ≤ 2 := Fin.le_def.2 (Nat.le_of_lt_succ (x ()).val.isLt)
      have hsmul : (x ()).val • (fun _ : Unit ↦ (⟨(2 : Fin 3), trivial⟩ :
          IdealQuasimodule (⊤ : Order.Ideal (Fin 3)))) = x := by
        funext i; cases i; apply IdealQuasimodule.ext
        rw [Pi.smul_apply, IdealQuasimodule.val_smul]
        change (x ()).val ⊓ 2 = (x ()).val
        exact inf_eq_left.2 hxle
      rw [← hsmul]
      exact P.smul_mem _ h2
    · right; left
      refine le_antisymm (fun x hxP ↦ ?_) (fun x hxM ↦ ?_)
      · change (x ()).val ≤ (1 : Fin 3)
        by_contra hlt
        have hx2 : (x ()).val = 2 := by
          have hlt3 : ((x ()).val : ℕ) < 3 := (x ()).val.isLt
          have hgt1 : 1 < ((x ()).val : ℕ) := Nat.lt_of_not_le (fun h ↦ hlt (Fin.le_def.2 h))
          exact Fin.ext (by omega)
        apply h2
        have heq : x = fun _ : Unit ↦ ⟨(2 : Fin 3), trivial⟩ := by
          funext i; cases i; exact IdealQuasimodule.ext hx2
        exact heq ▸ hxP
      · change (x ()).val ≤ (1 : Fin 3) at hxM
        have hsmul : (x ()).val • (fun _ : Unit ↦ (⟨(1 : Fin 3), trivial⟩ :
            IdealQuasimodule (⊤ : Order.Ideal (Fin 3)))) = x := by
          funext i; cases i; apply IdealQuasimodule.ext
          rw [Pi.smul_apply, IdealQuasimodule.val_smul]
          change (x ()).val ⊓ 1 = (x ()).val
          exact inf_eq_left.2 hxM
        rw [← hsmul]
        exact P.smul_mem _ (finThree_one_mem_of_ne_bot P hP)

/-- Non-vacuity and non-injectivity witness on `Fin 3` (`I = Unit`, `K := fun _ ↦ ⊤`):
`Subquasimodule` consists of `{⊥, finThreeMid, ⊤}` with `⊥ < finThreeMid < ⊤`,
`ClosedSubquasimodule` consists of `{⊥, ⊤}` and is nontrivial, `orthClosureHomFun` is
non-injective, and both `orthClosureBoundedLatticeHom finThree_hinf` and
`orthClosureCompleteLatticeHom finThree_hsInf` are surjective. -/
theorem finThree_witness :
    let K : Unit → Order.Ideal (Fin 3) := fun _ ↦ ⊤
    Nontrivial (ClosedSubquasimodule (Fin 3) (CanonicalQuasimodule K)) ∧
      (∀ P : Subquasimodule (Fin 3) (CanonicalQuasimodule K),
        P = ⊥ ∨ P = finThreeMid ∨ P = ⊤) ∧
      (∀ C : ClosedSubquasimodule (Fin 3) (CanonicalQuasimodule K), C = ⊥ ∨ C = ⊤) ∧
      (⊥ < finThreeMid ∧ finThreeMid < ⊤) ∧
      ¬ Function.Injective (orthClosureHomFun (L := Fin 3) (K := K)) ∧
      Function.Surjective (orthClosureBoundedLatticeHom finThree_hinf) ∧
      Function.Surjective (orthClosureCompleteLatticeHom finThree_hsInf) := by
  intro K
  have h1mem : (fun _ : Unit ↦ ⟨(1 : Fin 3), trivial⟩) ∈ finThreeMid := by
    change (1 : Fin 3) ≤ 1; exact le_rfl
  have hmid_ne_bot : finThreeMid ≠ (⊥ : Subquasimodule (Fin 3) (CanonicalQuasimodule K)) := by
    intro h
    have hmem := h1mem
    rw [h, Subquasimodule.mem_bot, finThree_vec_eq_zero_iff] at hmem
    exact absurd hmem (by decide)
  have hmid_ne_top : finThreeMid ≠ (⊤ : Subquasimodule (Fin 3) (CanonicalQuasimodule K)) := by
    intro h
    have hmem : (fun _ : Unit ↦ ⟨(2 : Fin 3), trivial⟩) ∈ finThreeMid := by rw [h]; trivial
    change (2 : Fin 3) ≤ 1 at hmem
    exact absurd hmem (by decide)
  have h01 : (⊥ : ClosedSubquasimodule (Fin 3) (CanonicalQuasimodule K)) ≠ ⊤ := by
    intro h
    have hmem : (fun _ : Unit ↦ ⟨(1 : Fin 3), trivial⟩) ∈
        (⊥ : ClosedSubquasimodule (Fin 3) (CanonicalQuasimodule K)) := by rw [h]; trivial
    rw [mem_bot_closedSubquasimodule, finThree_vec_eq_zero_iff] at hmem
    exact absurd hmem (by decide)
  refine ⟨⟨⟨⊥, ⊤, h01⟩⟩, finThree_subquasimodule_eq, fun C ↦ ?_,
    ⟨lt_of_le_of_ne bot_le hmid_ne_bot.symm, lt_of_le_of_ne le_top hmid_ne_top⟩, ?_,
    orthClosureBoundedLatticeHom_surjective finThree_hinf,
    orthClosureCompleteLatticeHom_surjective finThree_hsInf⟩
  · rcases finThree_subquasimodule_eq C.toSubquasimodule with hC | hC | hC
    · left; exact SetLike.coe_injective (by
        rw [← ClosedSubquasimodule.coe_toSubquasimodule, hC, Subquasimodule.coe_bot,
          coe_bot_closedSubquasimodule])
    · exfalso
      have heq : C = orthClosureHomFun C.toSubquasimodule :=
        (orthClosureHomFun_toSubquasimodule C).symm
      rw [hC, orthClosureHomFun_def,
        orthClosureSub_eq_top_of_linear_unit_ne_bot finThreeMid hmid_ne_bot] at heq
      have htop : C.toSubquasimodule = ⊤ := by
        apply SetLike.coe_injective
        rw [ClosedSubquasimodule.coe_toSubquasimodule, heq, ClosedSubquasimodule.coe_top,
          Subquasimodule.coe_top]
      exact hmid_ne_top (hC.symm.trans htop)
    · right; exact SetLike.coe_injective (by
        rw [← ClosedSubquasimodule.coe_toSubquasimodule, hC, Subquasimodule.coe_top,
          ClosedSubquasimodule.coe_top])
  · intro hinj
    have heq : orthClosureHomFun finThreeMid =
        orthClosureHomFun (⊤ : Subquasimodule (Fin 3) (CanonicalQuasimodule K)) := by
      rw [orthClosureHomFun_top, orthClosureHomFun_def,
        orthClosureSub_eq_top_of_linear_unit_ne_bot finThreeMid hmid_ne_bot]
    exact hmid_ne_top (hinj heq)

end FinThreeWitness

section InfiniteSeparationWitness

private def chainElem (n : ℕ) : WithBot (WithTop ℕᵒᵈ) :=
  ((OrderDual.toDual n : ℕᵒᵈ) : WithTop ℕᵒᵈ)

private theorem chainElem_ne_bot (n : ℕ) : chainElem n ≠ (⊥ : WithBot (WithTop ℕᵒᵈ)) :=
  WithBot.coe_ne_bot

private def chainSub (n : ℕ) :
    Subquasimodule (WithBot (WithTop ℕᵒᵈ))
      (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ))))) where
  carrier := {x | (x ()).val ≤ chainElem n}
  zero_mem' := by
    change ((0 : CanonicalQuasimodule
      (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ))))) ()).val ≤ chainElem n
    exact bot_le
  add_mem' hx hy := by
    change ((_ + _ : CanonicalQuasimodule
      (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ))))) ()).val ≤ chainElem n
    rw [Pi.add_apply, IdealQuasimodule.val_add]
    exact sup_le hx hy
  smul_mem' a _ hx := by
    change ((a • _ : CanonicalQuasimodule
      (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ))))) ()).val ≤ chainElem n
    rw [Pi.smul_apply, IdealQuasimodule.val_smul]
    exact inf_le_right.trans hx

private theorem chainSub_ne_bot (n : ℕ) : chainSub n ≠ ⊥ := by
  intro h
  have hmem : (fun _ : Unit ↦ ⟨chainElem n, trivial⟩) ∈ chainSub n := by
    change chainElem n ≤ chainElem n; exact le_rfl
  rw [h, Subquasimodule.mem_bot] at hmem
  have hval := congrArg (fun f : CanonicalQuasimodule _ ↦ (f ()).val) hmem
  dsimp only at hval
  rw [Pi.zero_apply, IdealQuasimodule.val_zero] at hval
  exact chainElem_ne_bot n hval

/-- On `L = WithBot (WithTop ℕᵒᵈ)`, `I = Unit`, `K := fun _ ↦ ⊤`, double orthogonal closure
preserves binary meets `P ⊓ R` unconditionally. -/
theorem withBotWithTopNatDual_hinf :
    ∀ P R : Subquasimodule (WithBot (WithTop ℕᵒᵈ))
        (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ))))),
      orthClosureSub ((P ⊓ R : Subquasimodule (WithBot (WithTop ℕᵒᵈ))
            (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ)))))) :
          Set (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ)))))) =
        orthClosureSub (P :
            Set (CanonicalQuasimodule
              (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ)))))) ⊓
          orthClosureSub (R :
            Set (CanonicalQuasimodule
              (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ)))))) := by
  intro P R
  by_cases hP : P = ⊥
  · subst hP
    rw [bot_inf_eq, ← orthClosureHomFun_def, orthClosureHomFun_bot, bot_inf_eq]
  · by_cases hR : R = ⊥
    · subst hR
      rw [inf_bot_eq, ← orthClosureHomFun_def, orthClosureHomFun_bot, inf_bot_eq]
    · obtain ⟨x, hxP, hx0⟩ := exists_ne_zero_of_ne_bot hP
      obtain ⟨y, hyR, hy0⟩ := exists_ne_zero_of_ne_bot hR
      have hxval : (x ()).val ≠ (⊥ : WithBot (WithTop ℕᵒᵈ)) := fun h0 ↦
        hx0 (by ext i; cases i; rw [Pi.zero_apply, IdealQuasimodule.val_zero]; exact h0)
      have hyval : (y ()).val ≠ (⊥ : WithBot (WithTop ℕᵒᵈ)) := fun h0 ↦
        hy0 (by ext i; cases i; rw [Pi.zero_apply, IdealQuasimodule.val_zero]; exact h0)
      let w : WithBot (WithTop ℕᵒᵈ) := (x ()).val ⊓ (y ()).val
      have hw_ne : w ≠ (⊥ : WithBot (WithTop ℕᵒᵈ)) := by
        dsimp only [w]
        rcases le_total (x ()).val (y ()).val with hxy | hyx
        · rwa [inf_eq_left.2 hxy]
        · rwa [inf_eq_right.2 hyx]
      have hPR_ne : P ⊓ R ≠ ⊥ := by
        intro hPR
        have hweq : w • x = w • y := by
          ext i; cases i
          rw [Pi.smul_apply, Pi.smul_apply, IdealQuasimodule.val_smul, IdealQuasimodule.val_smul]
          dsimp only [w]
          rw [inf_eq_left.2 inf_le_left, inf_eq_left.2 inf_le_right]
        have hzPR : w • x ∈ P ⊓ R := ⟨P.smul_mem w hxP, hweq ▸ R.smul_mem w hyR⟩
        rw [hPR, Subquasimodule.mem_bot] at hzPR
        have hval := congrArg (fun f : CanonicalQuasimodule _ ↦ (f ()).val) hzPR
        rw [Pi.smul_apply, IdealQuasimodule.val_smul, Pi.zero_apply,
          IdealQuasimodule.val_zero, inf_eq_left.2 inf_le_left] at hval
        exact hw_ne hval
      rw [orthClosureSub_eq_top_of_linear_unit_ne_bot (P ⊓ R) hPR_ne,
        orthClosureSub_eq_top_of_linear_unit_ne_bot P hP,
        orthClosureSub_eq_top_of_linear_unit_ne_bot R hR, top_inf_eq]

/-- On `L = WithBot (WithTop ℕᵒᵈ)`, `I = Unit`, `K := fun _ ↦ ⊤`, the descending chain
`chainSub n` has trivial intersection `{0}` while each `orthClosureSub (chainSub n)` equals `⊤`,
so double orthogonal closure fails to preserve arbitrary infima `sInf`. -/
theorem withBotWithTopNatDual_not_hsInf :
    ¬ ∀ S : Set (Subquasimodule (WithBot (WithTop ℕᵒᵈ))
        (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ)))))),
      orthClosureSub ((sInf S : Subquasimodule (WithBot (WithTop ℕᵒᵈ))
            (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ)))))) :
          Set (CanonicalQuasimodule
            (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ)))))) =
        sInf ((fun P : Subquasimodule (WithBot (WithTop ℕᵒᵈ))
            (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ))))) ↦
          orthClosureSub (P :
            Set (CanonicalQuasimodule
              (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ))))))) '' S) := by
  intro hsInf
  have hS := hsInf (Set.range chainSub)
  have hsInf_eq_bot : sInf (Set.range chainSub) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [Subquasimodule.mem_sInf] at hx
    rw [Subquasimodule.mem_bot]
    ext i; cases i; rw [Pi.zero_apply, IdealQuasimodule.val_zero]
    cases hval : (x ()).val with
    | bot => rfl
    | coe y =>
      cases y with
      | top =>
        have hle := hx (chainSub 0) ⟨0, rfl⟩
        change (x ()).val ≤ chainElem 0 at hle
        rw [hval] at hle
        exact absurd hle (not_le_of_gt (WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _)))
      | coe k =>
        have hle := hx (chainSub (OrderDual.ofDual k + 1)) ⟨OrderDual.ofDual k + 1, rfl⟩
        change (x ()).val ≤ chainElem (OrderDual.ofDual k + 1) at hle
        rw [hval] at hle
        simp only [chainElem, WithBot.coe_le_coe, WithTop.coe_le_coe,
          OrderDual.le_toDual] at hle
        omega
  have hrhs_eq_top :
      sInf ((fun P : Subquasimodule (WithBot (WithTop ℕᵒᵈ)) _ ↦ orthClosureSub (P :
          Set (CanonicalQuasimodule
            (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ))))))) ''
        Set.range chainSub) = ⊤ := by
    rw [eq_top_iff]
    refine le_sInf ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    dsimp only
    rw [orthClosureSub_eq_top_of_linear_unit_ne_bot (chainSub n) (chainSub_ne_bot n)]
  rw [hsInf_eq_bot, ← orthClosureHomFun_def, orthClosureHomFun_bot, hrhs_eq_top] at hS
  let topVec : CanonicalQuasimodule
      (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ)))) := fun _ ↦ ⟨⊤, trivial⟩
  have hmem : topVec ∈
      (⊥ : ClosedSubquasimodule (WithBot (WithTop ℕᵒᵈ))
        (CanonicalQuasimodule (fun _ : Unit ↦ (⊤ : Order.Ideal (WithBot (WithTop ℕᵒᵈ)))))) := by
    rw [hS]; trivial
  rw [mem_bot_closedSubquasimodule] at hmem
  have htop := congrArg (fun f : CanonicalQuasimodule _ ↦ (f ()).val) hmem
  change (⊤ : WithBot (WithTop ℕᵒᵈ)) = ⊥ at htop
  exact absurd htop top_ne_bot

/-- Separation theorem: binary meet preservation of `orthClosureSub` (the hypothesis of
`orthClosureBoundedLatticeHom`) does not imply arbitrary meet preservation (the hypothesis of
`orthClosureCompleteLatticeHom`), nor does `orthClosureHomFun` extend to a `CompleteLatticeHom`
in general. -/
theorem hinf_not_implies_hsInf :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (I : Type) (K : I → Order.Ideal L)
      (_ : ∀ i, IsZeroDistributive (IdealQuasimodule (K i))),
      (∀ P R : Subquasimodule L (CanonicalQuasimodule K),
        orthClosureSub ((P ⊓ R : Subquasimodule L (CanonicalQuasimodule K)) :
            Set (CanonicalQuasimodule K)) =
          orthClosureSub (P : Set (CanonicalQuasimodule K)) ⊓
            orthClosureSub (R : Set (CanonicalQuasimodule K))) ∧
      ¬ (∀ S : Set (Subquasimodule L (CanonicalQuasimodule K)),
        orthClosureSub ((sInf S : Subquasimodule L (CanonicalQuasimodule K)) :
            Set (CanonicalQuasimodule K)) =
          sInf ((fun P : Subquasimodule L (CanonicalQuasimodule K) ↦
            orthClosureSub (P : Set (CanonicalQuasimodule K))) '' S)) ∧
      ¬ ∃ f : CompleteLatticeHom (Subquasimodule L (CanonicalQuasimodule K))
          (ClosedSubquasimodule L (CanonicalQuasimodule K)),
        ⇑f = orthClosureHomFun := by
  refine ⟨WithBot (WithTop ℕᵒᵈ), inferInstance, inferInstance, Unit, (fun _ ↦ ⊤), inferInstance,
    withBotWithTopNatDual_hinf, withBotWithTopNatDual_not_hsInf, ?_⟩
  rintro ⟨f, hf⟩
  apply withBotWithTopNatDual_not_hsInf
  intro S
  have hmap := f.map_sInf' S
  change f (sInf S) = sInf (f '' S) at hmap
  rw [hf] at hmap
  exact hmap

end InfiniteSeparationWitness

end CanonicalQuasimodule

end Witnesses

end Papers.arxiv_2411_00730
