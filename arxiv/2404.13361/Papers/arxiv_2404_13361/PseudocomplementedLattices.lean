module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Miroslav Kolařík, Helmut
   Länger, "Induced orthogonality in semilattices with 0 and in pseudocomplemented lattices and
   posets", arXiv:2404.13361, https://arxiv.org/abs/2404.13361, DOI:
   https://doi.org/10.1007/s11083-025-09696-y. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13361.Defs
public import Papers.arxiv_2404_13361.Semilattices
public import Papers.arxiv_2404_13361.PseudocomplementedPosets
public import PaperLib.Algebra.Universal.DuallyBrouwerian
public import PaperLib.Order.ModularLattice.LinearMorphism.Continuity
public import PaperLib.Order.Lattice.PrimeLattice.FiniteCofinite
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.PNat.Basic

/-!
# Induced Orthogonality in Pseudocomplemented Lattices

This module formalizes Section 3 of Chajda, Kolařík, and Länger, *Induced orthogonality in
semilattices with 0 and in pseudocomplemented lattices and posets* (`arXiv:2404.13361`,
`main.tex`, lines 304–586), under standard Lean axioms:

1. **Suprema and polars (`lem1`, `cor1`)**: For any pseudocomplemented poset `P` and subset `A`
   admitting a supremum `s`, `sᶜ` is the infimum of `Compl.compl '' A` and
   `orthoPolar A = elemPolar s`. In a complete pseudocomplemented lattice `L`, every closed subset
   is a singleton polar `ofElemPolar x`.
2. **Glivenko's Theorem (`th3`) and `lem2`–`th2`**: For any pseudocomplemented meet-semilattice `S`,
   `Skeleton S` is a meet-semilattice sharing the ambient meet and hence a Boolean algebra via
   `Skeleton.booleanAlgebraOfSemilatticeInf`, with join `(x ⊔ y)ᶜᶜ` in the lattice case. Using
   `elemPolar aᶜ = orthoPolar (elemPolar a)` (`lem2`), `OrthogonalityClosed L` for any complete
   pseudocomplemented lattice `L` is ortholattice-isomorphic to `Skeleton L` and forms a
   `CompleteBooleanAlgebra` (`th2`).
3. **Separating examples**:
   - Open subsets `TopologicalSpace.Opens ℝ`: a non-atomic complete pseudocomplemented lattice
     whose closed-subset lattice is nevertheless a complete Boolean algebra.
   - Finite-or-cofinite subsets `Set.FiniteOrCofinite ℕ+`: a non-complete atomic Boolean
     algebra whose closed-subset lattice is isomorphic to `Set ℕ+`.
   - The non-distributive five-element pentagon `Order.Pentagon` ($\mathbf{L}_2$, Figs. 4–5) with
     `OrthogonalityClosed Order.Pentagon ≃ₒ (Bool × Bool)`, and the nine-element lattice `ExL3`
     ($\mathbf{L}_3$, Figs. 6–7) with `OrthogonalityClosed ExL3 ≃ₒ Set (Fin 3)`.
4. **Theorem `th4`**: For every bounded pseudocomplemented poset `P`, `OrthogonalityClosed P` is a
   `CompleteOrtholattice` satisfying `Disjoint x y ↔ y ≤ xᶜ`,
   `⨆ i, A i = closure (⋃ i, (A i : Set P))`, and `⨅ i, A i = ⋂ i, (A i : Set P)`.

## Main declarations

- `Papers.arxiv_2404_13361.isGLB_compl_image_of_isLUB`,
  `Papers.arxiv_2404_13361.orthoPolar_eq_elemPolar_of_isLUB`,
  `Papers.arxiv_2404_13361.cor1_closeds_eq_range_elemPolar`,
  `Papers.arxiv_2404_13361.cor1_isClosed_setOf_eq_range_elemPolar`: Lemma 3.1 and Corollary 3.2.
- `Papers.arxiv_2404_13361.Skeleton.semilatticeInf`,
  `Papers.arxiv_2404_13361.Skeleton.booleanAlgebraOfSemilatticeInf'`,
  `Papers.arxiv_2404_13361.lem2_elemPolar_compl`,
  `Papers.arxiv_2404_13361.th2OrderIso`, `Papers.arxiv_2404_13361.th2Equiv`,
  `Papers.arxiv_2404_13361.th2CompleteBooleanAlgebra`: Glivenko theorem, Lemma 3.4, and
  Theorem 3.5.
- `Papers.arxiv_2404_13361.opensReal_compl_eq_sSup`,
  `Papers.arxiv_2404_13361.opensReal_not_isAtomic`,
  `Papers.arxiv_2404_13361.finiteOrCofinite_isAtom_iff`,
  `Papers.arxiv_2404_13361.finiteOrCofinite_pnat_isAtomic`,
  `Papers.arxiv_2404_13361.finiteOrCofinite_pnat_not_complete`,
  `Papers.arxiv_2404_13361.finiteOrCofiniteClosedEquiv`: non-atomic and non-complete examples.
- `Papers.arxiv_2404_13361.pentagon_isPseudocomplemented`,
  `Papers.arxiv_2404_13361.pentagonClosedEquiv`,
  `Papers.arxiv_2404_13361.ExL3`, `Papers.arxiv_2404_13361.exL3ClosedEquiv`: finite
  lattice examples $\mathbf{L}_2$ and $\mathbf{L}_3$.
- `Papers.arxiv_2404_13361.th4_completeOrtholattice`,
  `Papers.arxiv_2404_13361.th4_disjoint_iff`,
  `Papers.arxiv_2404_13361.th4_iSup_eq_closure`,
  `Papers.arxiv_2404_13361.th4_coe_iInf`: Theorem 3.9.

## Source correspondence

- `main.tex`, Section 3 (`L304-586`):
  - Lemma `lem1` (`L334-352`): `isGLB_compl_image_of_isLUB`, `orthoPolar_eq_elemPolar_of_isLUB`.
  - Corollary `cor1` (`L356-366`): `cor1_closeds_eq_range_elemPolar`,
    `cor1_isClosed_setOf_eq_range_elemPolar`.
  - Theorem `th3` (`L370-380`) & Remark (`L382-384`): `Skeleton.semilatticeInf`,
    `Skeleton.booleanAlgebraOfSemilatticeInf'`, `th3_sup_eq`,
    `compl_sup_eq_of_isPseudocomplemented`, `compl_inf_compl_eq_compl_compl_sup`,
    `th3_skeleton_sup_eq_ofCompl_sup`.
  - Lemma `lem2` (`L388-394`): `lem2_elemPolar_compl`, `lem2_ofElemPolar_compl`.
  - Theorem `th2` (`L398-404`): `th2OrderIso`, `th2Equiv`, `th2CompleteBooleanAlgebra`.
  - Open sets of `ℝ` (`L408-410`): `opensReal_compl_eq_sSup`, `opensReal_not_isAtomic`,
    `opensRealClosedBooleanAlgebra`.
  - Finite-or-cofinite subsets of `ℕ+` (`L414-422`): `Set.FiniteOrCofinite`,
    `finiteOrCofinite_isAtom_iff`, `finiteOrCofinite_pnat_isAtomic`,
    `finiteOrCofinite_pnat_not_complete`, `finiteOrCofiniteClosedEquiv`.
  - Examples (a) and (b) (`L428-562`, Figs. 4–7): `pentagon_isPseudocomplemented`,
    `pentagon_not_isDistribLattice`, `pentagon_elemPolar_*`, `pentagonClosedEquiv`,
    `ExL3`, `exL3_covers`, `exL3_elemPolar_*`, `exL3ClosedEquiv`.
  - Theorem `th4` (`L566-585`): `th4_completeOrtholattice`, `th4_iInter_orthoPolar_eq`,
    `th4_iSup_eq_closure`, `th4_coe_iSup`, `th4_coe_iInf`, `th4_disjoint_iff`.

## Formalization Notes

- None in Section 3 statements (`L584` repeats the general `A ∩ A^\perp = {0}` slip already
  refuted and repaired in `Semilattices.lean` via `rem1_inter_polar_iff_bot_mem`; for every
  closed subset `A`, `A ∩ orthoPolar A = {⊥}` holds via
  `inter_orthoPolar_eq_singleton_bot_of_isClosed`).
-/

public section

namespace Papers.arxiv_2404_13361

open scoped Ortholattice
open PaperLib

/-! ### Helper Equivalence -/

/-- Lift an equivalence `α ≃ β` to an ortholattice isomorphism `Set α ≃ₒ Set β`. -/
private def setOrtholatticeEquivCongr' {α β : Type*} (e : α ≃ β) : Set α ≃ₒ Set β where
  toEquiv := Equiv.setCongr e
  map_rel_iff' := Set.image_subset_image_iff e.injective
  map_compl' s := by
    change Set.image e sᶜ = (Set.image e s)ᶜ
    ext y
    simp only [Set.mem_image, Set.mem_compl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
      exact hx (e.injective hxx' ▸ hx')
    · intro hy
      refine ⟨e.symm y, fun h ↦ hy ⟨e.symm y, h, e.apply_symm_apply y⟩, e.apply_symm_apply y⟩

/-! ### Lemma `lem1` (`L334-352`) and Corollary `cor1` (`L356-366`) -/

section Lemma1AndCorollary1

section Poset

variable {P : Type*} [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplemented P]

/-- If `s` is the supremum of `A` in a pseudocomplemented poset `P`, then `sᶜ` is the infimum of
`Compl.compl '' A`. -/
theorem isGLB_compl_image_of_isLUB {A : Set P} {s : P} (hs : IsLUB A s) :
    IsGLB (Compl.compl '' A) sᶜ := by
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact compl_antitone (hs.1 hx)
  · refine le_compl_comm.mp (hs.2 fun x hx ↦ ?_)
    exact le_compl_comm.mp (ha ⟨x, hx, rfl⟩)

/-- If `s` is the supremum of `A` in a pseudocomplemented poset `P`, then
`orthoPolar A = elemPolar s`. -/
theorem orthoPolar_eq_elemPolar_of_isLUB {A : Set P} {s : P} (hs : IsLUB A s) :
    orthoPolar A = elemPolar s := by
  have hglb := isGLB_compl_image_of_isLUB hs
  ext x
  rw [mem_orthoPolar_iff, mem_elemPolar_iff, disjoint_comm, ← le_compl_iff_disjoint]
  constructor
  · intro hx
    refine hglb.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [le_compl_iff_disjoint, disjoint_comm]
    exact hx a ha
  · intro hxs a ha
    rw [disjoint_comm, ← le_compl_iff_disjoint]
    exact hxs.trans (hglb.1 ⟨a, ha, rfl⟩)

end Poset

section CompleteLattice

variable {L : Type*} [CompleteLattice L] [Compl L] [IsPseudocomplemented L]

/-- Complete-lattice specialization: `(sSup A)ᶜ` is the infimum of `Compl.compl '' A`. -/
theorem isGLB_compl_image_sSup (A : Set L) : IsGLB (Compl.compl '' A) (sSup A)ᶜ :=
  isGLB_compl_image_of_isLUB (isLUB_sSup A)

/-- Complete-lattice specialization: `orthoPolar A = elemPolar (sSup A)`. -/
theorem orthoPolar_eq_elemPolar_sSup (A : Set L) : orthoPolar A = elemPolar (sSup A) :=
  orthoPolar_eq_elemPolar_of_isLUB (isLUB_sSup A)

/-- In a complete pseudocomplemented lattice `L`, every closed subset
`A : OrthogonalityClosed L` is a singleton polar `ofElemPolar x`. -/
theorem cor1_closeds_eq_range_elemPolar (A : OrthogonalityClosed L) :
    ∃ x : L, A = OrthogonalityClosed.ofElemPolar x := by
  refine ⟨sSup (orthoPolar (A : Set L)), OrthogonalityClosed.ext ?_⟩
  rw [OrthogonalityClosed.coe_ofElemPolar, ← orthoPolar_eq_elemPolar_sSup]
  exact (isClosed_orthoClosure_iff.mp A.isClosed).symm

/-- The family of closed subsets of a complete pseudocomplemented lattice `L` equals
`Set.range elemPolar`. -/
theorem cor1_isClosed_setOf_eq_range_elemPolar :
    {A : Set L | (orthoClosure L).IsClosed A} = Set.range (elemPolar : L → Set L) := by
  ext A
  constructor
  · intro hA
    obtain ⟨x, hx⟩ := cor1_closeds_eq_range_elemPolar ⟨A, hA⟩
    refine ⟨x, ?_⟩
    rw [← OrthogonalityClosed.coe_ofElemPolar x]
    exact congrArg (fun C : OrthogonalityClosed L ↦ (C : Set L)) hx.symm
  · rintro ⟨x, rfl⟩
    exact isClosed_elemPolar x

end CompleteLattice

end Lemma1AndCorollary1

/-! ### Theorem `th3` (Glivenko Theorem, `L370-380`) and Remark (`L382-384`) -/

section Glivenko

namespace Skeleton

variable {S : Type*} [SemilatticeInf S] [OrderBot S] [Compl S] [IsPseudocomplemented S]

/-- In a pseudocomplemented meet-semilattice `S`, the meet `(x : S) ⊓ (y : S)` of two skeleton
elements belongs to `Skeleton S`, equipping `Skeleton S` with a `SemilatticeInf` extending
`Skeleton.instPartialOrder`. -/
@[expose, instance_reducible]
def semilatticeInf : SemilatticeInf (Skeleton S) where
  toPartialOrder := Skeleton.instPartialOrder
  inf x y := ⟨(x : S) ⊓ (y : S), Skeleton.exists_compl_eq_iff_compl_compl_eq.mpr <|
    le_antisymm
      (le_inf
        ((Papers.arxiv_2404_13361.compl_antitone
            (Papers.arxiv_2404_13361.compl_antitone inf_le_left)).trans_eq x.coe_compl_compl)
        ((Papers.arxiv_2404_13361.compl_antitone
            (Papers.arxiv_2404_13361.compl_antitone inf_le_right)).trans_eq y.coe_compl_compl))
      (le_compl_compl _)⟩
  inf_le_left _ _ := Skeleton.coe_le_coe.mp (Skeleton.coe_mk.trans_le inf_le_left)
  inf_le_right _ _ := Skeleton.coe_le_coe.mp (Skeleton.coe_mk.trans_le inf_le_right)
  le_inf _ _ _ hab hac := Skeleton.coe_le_coe.mp
    ((le_inf (Skeleton.coe_le_coe.mpr hab) (Skeleton.coe_le_coe.mpr hac)).trans_eq
      Skeleton.coe_mk.symm)

/-- `Skeleton.semilatticeInf` shares `Skeleton.instPartialOrder` definitionally. -/
theorem semilatticeInf_toPartialOrder :
    (Skeleton.semilatticeInf (S := S)).toPartialOrder = Skeleton.instPartialOrder :=
  rfl

/-- Coercion of `x ⊓ y` under `Skeleton.semilatticeInf` is `(x : S) ⊓ (y : S)`. -/
@[simp, norm_cast]
theorem coe_inf_of_semilatticeInf (x y : Skeleton S) :
    ((let _ := Skeleton.semilatticeInf (S := S); x ⊓ y : Skeleton S) : S) = (x : S) ⊓ (y : S) :=
  Skeleton.coe_mk

/-- Glivenko's Theorem: for any pseudocomplemented meet-semilattice `S`, `Skeleton S` is a
`BooleanAlgebra` with meet `(x : S) ⊓ (y : S)` and join `(xᶜ ⊓ yᶜ)ᶜ`. -/
@[expose, instance_reducible]
def booleanAlgebraOfSemilatticeInf' : BooleanAlgebra (Skeleton S) :=
  Skeleton.booleanAlgebraOfSemilatticeInf (Skeleton.semilatticeInf (S := S)) rfl

end Skeleton

section Th3API

variable {S : Type*} [SemilatticeInf S] [OrderBot S] [Compl S] [IsPseudocomplemented S]

/-- Join formula `(xᶜ ⊓ yᶜ)ᶜ` in the Glivenko Boolean algebra `Skeleton S`. -/
theorem th3_sup_eq (x y : Skeleton S) :
    (let _ := Skeleton.booleanAlgebraOfSemilatticeInf' (S := S); x ⊔ y) =
      (let _ := Skeleton.semilatticeInf (S := S); (xᶜ ⊓ yᶜ)ᶜ) :=
  th5_sup_eq (Skeleton.semilatticeInf (S := S)) rfl x y

/-- Coercion of the Glivenko join `x ⊔ y` to `S` is `((x : S)ᶜ ⊓ (y : S)ᶜ)ᶜ`. -/
theorem th3_coe_sup (x y : Skeleton S) :
    ((let _ := Skeleton.booleanAlgebraOfSemilatticeInf' (S := S); x ⊔ y : Skeleton S) : S) =
      ((x : S)ᶜ ⊓ (y : S)ᶜ)ᶜ := by
  rw [th3_sup_eq, Skeleton.coe_compl, Skeleton.coe_inf_of_semilatticeInf, Skeleton.coe_compl,
    Skeleton.coe_compl]

/-- Coercion of the Glivenko meet `x ⊓ y` to `S` is `(x : S) ⊓ (y : S)`. -/
theorem th3_coe_inf (x y : Skeleton S) :
    ((let _ := Skeleton.booleanAlgebraOfSemilatticeInf' (S := S); x ⊓ y : Skeleton S) : S) =
      (x : S) ⊓ (y : S) :=
  Skeleton.coe_inf_of_semilatticeInf x y

end Th3API

section GlivenkoRemark

variable {L : Type*} [Lattice L] [OrderBot L] [Compl L] [IsPseudocomplemented L]

/-- First De Morgan identity `(x ⊔ y)ᶜ = xᶜ ⊓ yᶜ` in any pseudocomplemented lattice `L`. -/
theorem compl_sup_eq_of_isPseudocomplemented (x y : L) : (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ := by
  have hglb := isGLB_compl_image_of_isLUB (isLUB_pair (a := x) (b := y))
  rw [Set.image_pair] at hglb
  exact hglb.unique isGLB_pair

/-- In any pseudocomplemented lattice `L`, `(xᶜ ⊓ yᶜ)ᶜ = (x ⊔ y)ᶜᶜ`. -/
theorem compl_inf_compl_eq_compl_compl_sup (x y : L) : (xᶜ ⊓ yᶜ)ᶜ = (x ⊔ y)ᶜᶜ :=
  congrArg Compl.compl (compl_sup_eq_of_isPseudocomplemented x y).symm

/-- In `Skeleton L` for a pseudocomplemented lattice `L`, the Glivenko join equals
`Skeleton.ofCompl ((a : L) ⊔ (b : L))ᶜ`. -/
theorem th3_skeleton_sup_eq_ofCompl_sup (a b : Skeleton L) :
    (let _ := Skeleton.booleanAlgebraOfSemilatticeInf' (S := L); a ⊔ b) =
      Skeleton.ofCompl ((a : L) ⊔ (b : L))ᶜ := by
  apply Skeleton.ext
  rw [th3_coe_sup, Skeleton.coe_ofCompl, compl_inf_compl_eq_compl_compl_sup]

end GlivenkoRemark

end Glivenko

/-! ### Lemma `lem2` (`L388-394`) and Theorem `th2` (`L398-404`) -/

section Lemma2AndTheorem2

section Lemma2

variable {P : Type*} [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplemented P]

/-- In any pseudocomplemented poset `P`, `elemPolar aᶜ = orthoPolar (elemPolar a)`. -/
theorem lem2_elemPolar_compl (a : P) : elemPolar aᶜ = orthoPolar (elemPolar a) := by
  ext b
  rw [mem_elemPolar_iff, disjoint_comm, ← le_compl_iff_disjoint, mem_orthoPolar_iff]
  constructor
  · intro hb x hx
    rw [mem_elemPolar_iff, disjoint_comm, ← le_compl_iff_disjoint] at hx
    rw [← le_compl_iff_disjoint]
    exact hx.trans (le_compl_comm.mp hb)
  · intro hb
    exact le_compl_iff_disjoint.mpr
      (hb aᶜ (mem_elemPolar_iff.mpr (disjoint_compl_left a))).symm

/-- Closed-lattice polar identity: `ofElemPolar aᶜ = (ofElemPolar a)ᶜ`. -/
@[simp]
theorem lem2_ofElemPolar_compl (a : P) :
    OrthogonalityClosed.ofElemPolar aᶜ = (OrthogonalityClosed.ofElemPolar a)ᶜ :=
  OrthogonalityClosed.ext (by simp [lem2_elemPolar_compl])

end Lemma2

section Theorem2

variable {L : Type*} [CompleteLattice L] [Compl L] [IsPseudocomplemented L]

private lemma th2_ofElemPolar_compl_compl (x : L) :
    OrthogonalityClosed.ofElemPolar xᶜᶜ = OrthogonalityClosed.ofElemPolar x := by
  apply OrthogonalityClosed.ext
  rw [OrthogonalityClosed.coe_ofElemPolar, OrthogonalityClosed.coe_ofElemPolar,
    elemPolar_eq_Iic_compl, elemPolar_eq_Iic_compl, compl_compl_compl]

private lemma th2_ofElemPolar_compl_le_iff (u v : Skeleton L) :
    OrthogonalityClosed.ofElemPolar (u : L)ᶜ ≤ OrthogonalityClosed.ofElemPolar (v : L)ᶜ ↔
      u ≤ v := by
  rw [← OrthogonalityClosed.coe_le_coe, OrthogonalityClosed.coe_ofElemPolar,
    OrthogonalityClosed.coe_ofElemPolar, elemPolar_eq_Iic_compl, elemPolar_eq_Iic_compl,
    Skeleton.coe_compl_compl, Skeleton.coe_compl_compl, Set.Iic_subset_Iic,
    Skeleton.coe_le_coe]

/-- Order isomorphism `Skeleton L ≃o OrthogonalityClosed L`, sending `u ↦ ofElemPolar (u : L)ᶜ`. -/
noncomputable def th2OrderIso : Skeleton L ≃o OrthogonalityClosed L where
  toFun u := OrthogonalityClosed.ofElemPolar (u : L)ᶜ
  invFun A := Skeleton.ofCompl (Classical.choose (cor1_closeds_eq_range_elemPolar A))
  left_inv u := by
    have hround :
        OrthogonalityClosed.ofElemPolar
          ((Skeleton.ofCompl
            (Classical.choose (cor1_closeds_eq_range_elemPolar
              (OrthogonalityClosed.ofElemPolar (u : L)ᶜ))) : L)ᶜ) =
          OrthogonalityClosed.ofElemPolar (u : L)ᶜ := by
      rw [Skeleton.coe_ofCompl, th2_ofElemPolar_compl_compl,
        ← Classical.choose_spec
          (cor1_closeds_eq_range_elemPolar (OrthogonalityClosed.ofElemPolar (u : L)ᶜ))]
    exact le_antisymm ((th2_ofElemPolar_compl_le_iff _ u).mp hround.le)
      ((th2_ofElemPolar_compl_le_iff u _).mp hround.ge)
  right_inv A := by
    dsimp only
    rw [Skeleton.coe_ofCompl, th2_ofElemPolar_compl_compl,
      ← Classical.choose_spec (cor1_closeds_eq_range_elemPolar A)]
  map_rel_iff' := fun {u v} ↦ th2_ofElemPolar_compl_le_iff u v

/-- Evaluation of `th2OrderIso` at `u : Skeleton L`. -/
@[simp]
theorem th2OrderIso_apply (u : Skeleton L) :
    th2OrderIso u = OrthogonalityClosed.ofElemPolar (u : L)ᶜ := by
  rfl

/-- Evaluation of `th2OrderIso` at `Skeleton.ofCompl x`. -/
theorem th2OrderIso_ofCompl (x : L) :
    th2OrderIso (Skeleton.ofCompl x) = OrthogonalityClosed.ofElemPolar x := by
  rw [th2OrderIso_apply, Skeleton.coe_ofCompl, th2_ofElemPolar_compl_compl]

/-- For any complete pseudocomplemented lattice `L`, `Skeleton L` (with the Glivenko Boolean
algebra structure) is ortholattice-isomorphic to `OrthogonalityClosed L`. -/
noncomputable def th2Equiv :
    (let _ : Ortholattice (Skeleton L) :=
       @BooleanAlgebra.toOrtholattice _ (Skeleton.booleanAlgebraOfSemilatticeInf' (S := L))
     Skeleton L ≃ₒ OrthogonalityClosed L) :=
  let _ : Ortholattice (Skeleton L) :=
    @BooleanAlgebra.toOrtholattice _ (Skeleton.booleanAlgebraOfSemilatticeInf' (S := L))
  { toRelIso := th2OrderIso
    map_compl' := fun u ↦ by
      change th2OrderIso uᶜ = (th2OrderIso u)ᶜ
      rw [th2OrderIso_apply, th2OrderIso_apply, Skeleton.coe_compl, lem2_ofElemPolar_compl] }

/-- Evaluation of `th2Equiv` at `u : Skeleton L`. -/
@[simp]
theorem th2Equiv_apply (u : Skeleton L) :
    (let _ : Ortholattice (Skeleton L) :=
       @BooleanAlgebra.toOrtholattice _ (Skeleton.booleanAlgebraOfSemilatticeInf' (S := L))
     th2Equiv u) = OrthogonalityClosed.ofElemPolar (u : L)ᶜ := by
  rfl

/-- For any complete pseudocomplemented lattice `L`, `OrthogonalityClosed L` is a
`CompleteBooleanAlgebra` preserving `instCompleteLattice` and `instCompl`. -/
@[expose, instance_reducible]
noncomputable def th2CompleteBooleanAlgebra :
    CompleteBooleanAlgebra (OrthogonalityClosed L) :=
  let baSk := Skeleton.booleanAlgebraOfSemilatticeInf' (S := L)
  let e := th2OrderIso (L := L)
  { __ := OrthogonalityClosed.instCompleteLattice
    __ := Ortholattice.toBooleanAlgebraOfDistrib fun x y z ↦ by
      let _ : Lattice (Skeleton L) := baSk.toLattice
      rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.apply_symm_apply z,
        ← map_sup e, ← map_inf e, inf_sup_left, map_sup e, map_inf e, map_inf e] }

/-- `th2CompleteBooleanAlgebra` preserves `OrthogonalityClosed.instCompleteLattice`
definitionally. -/
theorem th2CompleteBooleanAlgebra_toCompleteLattice :
    (th2CompleteBooleanAlgebra (L := L)).toCompleteLattice =
      OrthogonalityClosed.instCompleteLattice :=
  rfl

/-- `th2CompleteBooleanAlgebra` preserves `OrthogonalityClosed.instCompl` definitionally. -/
theorem th2CompleteBooleanAlgebra_toCompl :
    (th2CompleteBooleanAlgebra (L := L)).toCompl = OrthogonalityClosed.instCompl :=
  rfl

end Theorem2

end Lemma2AndTheorem2

/-! ### Example: Open Subsets of `ℝ` (`L408-410`) -/

section OpensRealExample

/-- In `TopologicalSpace.Opens ℝ`, the Heyting pseudocomplement `Aᶜ` coincides with
`sSup {B | (B : Set ℝ) ⊆ (A : Set ℝ)ᶜ}`. -/
theorem opensReal_compl_eq_sSup (A : TopologicalSpace.Opens ℝ) :
    (Aᶜ : TopologicalSpace.Opens ℝ) =
      sSup {B : TopologicalSpace.Opens ℝ | (B : Set ℝ) ⊆ (A : Set ℝ)ᶜ} := by
  ext x
  rw [TopologicalSpace.Opens.coe_compl_eq_interior_compl, mem_interior, SetLike.mem_coe,
    TopologicalSpace.Opens.mem_sSup]
  constructor
  · rintro ⟨t, htA, htopen, hxt⟩
    exact ⟨⟨t, htopen⟩, htA, hxt⟩
  · rintro ⟨B, hBA, hxB⟩
    exact ⟨(B : Set ℝ), hBA, B.isOpen, hxB⟩

/-- `TopologicalSpace.Opens ℝ` is not atomic. -/
theorem opensReal_not_isAtomic : ¬ IsAtomic (TopologicalSpace.Opens ℝ) := by
  intro hAt
  let _ := hAt
  rcases IsAtomic.eq_bot_or_exists_atom_le (⊤ : TopologicalSpace.Opens ℝ) with
      hbot | ⟨U, hU, _⟩
  · exact top_ne_bot hbot
  · obtain ⟨x, hxU⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty U).mp hU.1
    let V : TopologicalSpace.Opens ℝ := U ⊓ ⟨{x}ᶜ, isOpen_compl_singleton⟩
    have hVU : V < U := lt_of_le_of_ne inf_le_left fun heq ↦ by
      have hxV : x ∈ V := heq.symm ▸ hxU
      exact hxV.2 (Set.mem_singleton x)
    have hVbot : V = ⊥ := hU.2 V hVU
    have hsub : (U : Set ℝ) ⊆ {x} := fun y hy ↦ by
      by_contra hyx
      have hyV : y ∈ V := ⟨hy, hyx⟩
      rw [hVbot] at hyV
      exact hyV
    have hU_eq : (U : Set ℝ) = {x} :=
      Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hxU)
    have hclopen : IsClopen ({x} : Set ℝ) :=
      ⟨isClosed_singleton, hU_eq ▸ U.isOpen⟩
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · have hxmem : x ∈ ({x} : Set ℝ) := Set.mem_singleton x
      rw [hemp] at hxmem
      exact hxmem
    · have hmem : x + 1 ∈ ({x} : Set ℝ) := huniv.symm ▸ Set.mem_univ (x + 1)
      have hxeq : x + 1 = x := Set.mem_singleton_iff.mp hmem
      linarith

/-- `OrthogonalityClosed (TopologicalSpace.Opens ℝ)` is a `CompleteBooleanAlgebra` despite
`TopologicalSpace.Opens ℝ` being non-atomic. -/
@[expose, instance_reducible]
noncomputable def opensRealClosedBooleanAlgebra :
    CompleteBooleanAlgebra (OrthogonalityClosed (TopologicalSpace.Opens ℝ)) :=
  th2CompleteBooleanAlgebra

end OpensRealExample

/-! ### Example: Finite-or-Cofinite Subsets of `ℕ+` (`L414-422`) -/

section FiniteOrCofiniteExample

/-- Characterization of atoms in `Order.FiniteOrCofinite α`: singletons
`Order.FiniteOrCofinite.singleton a`. -/
theorem finiteOrCofinite_isAtom_iff {α : Type*} {A : Order.FiniteOrCofinite α} :
    IsAtom A ↔ ∃ a : α, A = Order.FiniteOrCofinite.singleton a := by
  constructor
  · intro hA
    have hne : (A : Set α).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hA.1 (SetLike.coe_injective (hemp.trans Order.FiniteOrCofinite.coe_bot.symm))
    obtain ⟨a, ha⟩ := hne
    let S : Order.FiniteOrCofinite α := Order.FiniteOrCofinite.singleton a
    have hSA : S ≤ A := by
      rw [← SetLike.coe_subset_coe, Order.FiniteOrCofinite.coe_singleton]
      exact Set.singleton_subset_iff.mpr ha
    rcases hSA.lt_or_eq with hlt | heq
    · have hSbot : S = ⊥ := hA.2 S hlt
      have has : a ∈ S := Order.FiniteOrCofinite.mem_singleton.mpr rfl
      rw [hSbot] at has
      exact absurd has (by simp [← SetLike.mem_coe])
    · exact ⟨a, heq.symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨fun hbot ↦ ?_, fun B hBA ↦ ?_⟩
    · have ha' : a ∈ (⊥ : Order.FiniteOrCofinite α) :=
        hbot ▸ Order.FiniteOrCofinite.mem_singleton.mpr rfl
      rw [← SetLike.mem_coe, Order.FiniteOrCofinite.coe_bot] at ha'
      exact ha'
    · apply SetLike.coe_injective
      rw [Order.FiniteOrCofinite.coe_bot]
      have hsub : (B : Set α) ⊂ {a} := by
        rw [← Order.FiniteOrCofinite.coe_singleton a]
        exact hBA
      exact Set.ssubset_singleton_iff.mp hsub

/-- `Order.FiniteOrCofinite α` is atomic for every type `α`. -/
theorem finiteOrCofinite_isAtomic {α : Type*} : IsAtomic (Order.FiniteOrCofinite α) := by
  rw [isAtomic_iff]
  intro A
  by_cases hbot : A = ⊥
  · exact Or.inl hbot
  · have hne : (A : Set α).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hbot (SetLike.coe_injective (hemp.trans Order.FiniteOrCofinite.coe_bot.symm))
    obtain ⟨a, ha⟩ := hne
    refine Or.inr
      ⟨Order.FiniteOrCofinite.singleton a, finiteOrCofinite_isAtom_iff.mpr ⟨a, rfl⟩, ?_⟩
    rw [← SetLike.coe_subset_coe, Order.FiniteOrCofinite.coe_singleton]
    exact Set.singleton_subset_iff.mpr ha

/-- `Order.FiniteOrCofinite ℕ+` is atomic. -/
theorem finiteOrCofinite_pnat_isAtomic : IsAtomic (Order.FiniteOrCofinite ℕ+) :=
  finiteOrCofinite_isAtomic

/-- `Order.FiniteOrCofinite ℕ+` is not complete: some family of singletons has no least upper
bound in `Order.FiniteOrCofinite ℕ+`. -/
theorem finiteOrCofinite_pnat_not_complete :
    ∃ 𝒜 : Set (Order.FiniteOrCofinite ℕ+), ¬ ∃ S : Order.FiniteOrCofinite ℕ+, IsLUB 𝒜 S :=
  let _ : Infinite ℕ+ := Infinite.of_injective Nat.succPNat
    fun _ _ h ↦ Nat.succ_injective (congrArg PNat.val h)
  Order.FiniteOrCofinite.exists_no_isLUB_of_infinite

/-- `Order.FiniteOrCofinite ℕ+` admits no `CompleteLattice` extending its `PartialOrder`. -/
theorem finiteOrCofinite_pnat_not_exists_completeLattice :
    ¬ ∃ c : CompleteLattice (Order.FiniteOrCofinite ℕ+),
      c.toPartialOrder = (inferInstance : PartialOrder (Order.FiniteOrCofinite ℕ+)) := by
  rintro ⟨c, hc⟩
  obtain ⟨𝒜, h𝒜⟩ := finiteOrCofinite_pnat_not_complete
  refine h𝒜 ⟨@sSup _ c.toSupSet 𝒜, ?_⟩
  have hlub := @isLUB_sSup _ c.toCompleteSemilatticeSup 𝒜
  change @IsLUB _ c.toPartialOrder.toLE 𝒜 (@sSup _ c.toSupSet 𝒜) at hlub
  rwa [hc] at hlub

/-- `OrthogonalityClosed (Order.FiniteOrCofinite ℕ+)` is ortholattice-isomorphic to
`Set ℕ+`. -/
noncomputable def finiteOrCofiniteClosedEquiv :
    OrthogonalityClosed (Order.FiniteOrCofinite ℕ+) ≃ₒ Set ℕ+ :=
  let : IsAtomic (Order.FiniteOrCofinite ℕ+) := finiteOrCofinite_pnat_isAtomic
  let e : {A : Order.FiniteOrCofinite ℕ+ // IsAtom A} ≃ ℕ+ :=
    { toFun := fun ⟨_, hA⟩ ↦ (finiteOrCofinite_isAtom_iff.mp hA).choose
      invFun := fun n ↦
        ⟨Order.FiniteOrCofinite.singleton n, finiteOrCofinite_isAtom_iff.mpr ⟨n, rfl⟩⟩
      left_inv := fun ⟨_, hA⟩ ↦
        Subtype.ext (finiteOrCofinite_isAtom_iff.mp hA).choose_spec.symm
      right_inv := fun n ↦ by
        have h := (finiteOrCofinite_isAtom_iff.mp
          (finiteOrCofinite_isAtom_iff.mpr ⟨n, rfl⟩)).choose_spec
        have hset := congrArg (fun S : Order.FiniteOrCofinite ℕ+ ↦ (S : Set ℕ+)) h
        rw [Order.FiniteOrCofinite.coe_singleton, Order.FiniteOrCofinite.coe_singleton] at hset
        exact Set.singleton_injective hset.symm }
  th1Equiv.trans (setOrtholatticeEquivCongr' e)

/-- `OrthogonalityClosed (Order.FiniteOrCofinite ℕ+)` is a `CompleteAtomicBooleanAlgebra`. -/
@[expose, instance_reducible]
noncomputable def finiteOrCofiniteClosed_completeAtomicBooleanAlgebra :
    CompleteAtomicBooleanAlgebra (OrthogonalityClosed (Order.FiniteOrCofinite ℕ+)) :=
  let : IsAtomic (Order.FiniteOrCofinite ℕ+) := finiteOrCofinite_pnat_isAtomic
  completeAtomicBooleanAlgebraOfIsAtomic

end FiniteOrCofiniteExample

/-! ### Example (a): Non-Distributive Pentagon $\mathbf{L}_2$ (`L431-480`, Figs. 4–5) -/

section ExampleL2

/-- Pseudocomplement operation on `Order.Pentagon` matching Fig. 4 (`main.tex:454–459`, with
`x, y, z` representing the chain `0 < a < c < 1` and isolated element `b`). -/
@[expose] def pentagonComplFun : Order.Pentagon → Order.Pentagon
  | .bot => .top
  | .x => .z
  | .y => .z
  | .z => .y
  | .top => .bot

/-- Explicit `Compl` structure on `Order.Pentagon` (kept un-instanced globally). -/
@[expose, instance_reducible] def pentagonCompl : Compl Order.Pentagon := ⟨pentagonComplFun⟩

/-- The five-element pentagon lattice `Order.Pentagon` is pseudocomplemented under
`pentagonCompl`. -/
theorem pentagon_isPseudocomplemented :
    let _ : Compl Order.Pentagon := pentagonCompl
    IsPseudocomplemented Order.Pentagon := by
  let _ : Compl Order.Pentagon := pentagonCompl
  refine (isPseudocomplemented_iff_le_compl_iff_inf_eq_bot (S := Order.Pentagon)).mpr fun a b ↦ ?_
  cases a <;> cases b <;> decide

/-- `Order.Pentagon` is not distributive. -/
theorem pentagon_not_isDistribLattice : ¬ IsDistribLattice Order.Pentagon :=
  fun h ↦ Order.Pentagon.not_isModularLattice
    (@IsDistribLattice.toIsModularLattice Order.Pentagon _ h)

section PentagonLocal

/-- Section-local `Compl` instance on `Order.Pentagon` via `pentagonCompl`. -/
local instance : Compl Order.Pentagon := pentagonCompl

/-- Section-local `IsPseudocomplemented` instance on `Order.Pentagon`. -/
local instance : IsPseudocomplemented Order.Pentagon := pentagon_isPseudocomplemented

private lemma pentagon_bot_eq : (⊥ : Order.Pentagon) = .bot := rfl
private lemma pentagon_top_eq : (⊤ : Order.Pentagon) = .top := rfl
private lemma pentagon_compl_x : (Order.Pentagon.x)ᶜ = .z := rfl
private lemma pentagon_compl_y : (Order.Pentagon.y)ᶜ = .z := rfl
private lemma pentagon_compl_z : (Order.Pentagon.z)ᶜ = .y := rfl

/-- `elemPolar Order.Pentagon.bot = Set.univ`. -/
theorem pentagon_elemPolar_bot : elemPolar Order.Pentagon.bot = Set.univ := by
  rw [← pentagon_bot_eq, elemPolar_bot]

/-- `elemPolar Order.Pentagon.x = Set.Iic Order.Pentagon.z`. -/
theorem pentagon_elemPolar_x : elemPolar Order.Pentagon.x = Set.Iic Order.Pentagon.z := by
  rw [elemPolar_eq_Iic_compl, pentagon_compl_x]

/-- `elemPolar Order.Pentagon.y = Set.Iic Order.Pentagon.z`. -/
theorem pentagon_elemPolar_y : elemPolar Order.Pentagon.y = Set.Iic Order.Pentagon.z := by
  rw [elemPolar_eq_Iic_compl, pentagon_compl_y]

/-- `elemPolar Order.Pentagon.z = Set.Iic Order.Pentagon.y`. -/
theorem pentagon_elemPolar_z : elemPolar Order.Pentagon.z = Set.Iic Order.Pentagon.y := by
  rw [elemPolar_eq_Iic_compl, pentagon_compl_z]

/-- `elemPolar Order.Pentagon.top = {.bot}`. -/
theorem pentagon_elemPolar_top : elemPolar Order.Pentagon.top = {Order.Pentagon.bot} := by
  rw [← pentagon_top_eq, elemPolar_top, pentagon_bot_eq]

private lemma pentagon_not_le_compl_iff {u : Order.Pentagon} :
    (¬ u ≤ .z ↔ Order.Pentagon.x ≤ u) ∧ (¬ u ≤ .y ↔ Order.Pentagon.z ≤ u) := by
  cases u <;> decide

private lemma pentagon_le_compl_iff_atoms {u v : Order.Pentagon} :
    u ≤ vᶜ ↔ (Order.Pentagon.x ≤ v → u ≤ .z) ∧ (Order.Pentagon.z ≤ v → u ≤ .y) := by
  cases u <;> cases v <;> decide

private lemma pentagon_mem_closed_iff (A : OrthogonalityClosed Order.Pentagon)
    (u : Order.Pentagon) :
    u ∈ A ↔ (Order.Pentagon.x ∉ A → u ≤ .z) ∧ (Order.Pentagon.z ∉ A → u ≤ .y) := by
  constructor
  · intro hu
    refine ⟨fun hx ↦ by_contra fun hnz ↦ hx ?_, fun hz ↦ by_contra fun hny ↦ hz ?_⟩
    · have hxu : Order.Pentagon.x ≤ u := pentagon_not_le_compl_iff.1.mp hnz
      have hcl : (A : Set Order.Pentagon) = orthoPolar (orthoPolar A) :=
        (isClosed_orthoClosure_iff.mp A.isClosed).symm
      rw [← OrthogonalityClosed.mem_coe, hcl, mem_orthoPolar_iff] at hu ⊢
      exact fun w hw ↦ (hu w hw).mono_left hxu
    · have hzu : Order.Pentagon.z ≤ u := pentagon_not_le_compl_iff.2.mp hny
      have hcl : (A : Set Order.Pentagon) = orthoPolar (orthoPolar A) :=
        (isClosed_orthoClosure_iff.mp A.isClosed).symm
      rw [← OrthogonalityClosed.mem_coe, hcl, mem_orthoPolar_iff] at hu ⊢
      exact fun w hw ↦ (hu w hw).mono_left hzu
  · intro ⟨hzx, hyz⟩
    have hcl : (A : Set Order.Pentagon) = orthoPolar (orthoPolar A) :=
      (isClosed_orthoClosure_iff.mp A.isClosed).symm
    rw [← OrthogonalityClosed.mem_coe, hcl, mem_orthoPolar_iff]
    intro w hw
    rw [disjoint_comm, ← le_compl_iff_disjoint, pentagon_le_compl_iff_atoms]
    rw [mem_orthoPolar_iff] at hw
    refine ⟨fun hxw ↦ hzx fun hxA ↦ ?_, fun hzw ↦ hyz fun hzA ↦ ?_⟩
    · have hbot : Order.Pentagon.x = .bot := le_bot_iff.mp (hw .x hxA hxw le_rfl)
      cases hbot
    · have hbot : Order.Pentagon.z = .bot := le_bot_iff.mp (hw .z hzA hzw le_rfl)
      cases hbot

private def pentagonOfPair (p : Bool × Bool) : OrthogonalityClosed Order.Pentagon :=
  match p with
  | (false, false) => ⊥
  | (true, false) => OrthogonalityClosed.ofElemPolar .z
  | (false, true) => OrthogonalityClosed.ofElemPolar .x
  | (true, true) => ⊤

/-- Ortholattice isomorphism `OrthogonalityClosed Order.Pentagon ≃ₒ (Bool × Bool)`. -/
noncomputable def pentagonClosedEquiv :
    OrthogonalityClosed Order.Pentagon ≃ₒ (Bool × Bool) where
  toFun A := by
    classical exact (decide (Order.Pentagon.x ∈ A), decide (Order.Pentagon.z ∈ A))
  invFun := pentagonOfPair
  left_inv A := by
    classical
    apply SetLike.ext
    intro u
    change u ∈ pentagonOfPair (decide (Order.Pentagon.x ∈ A), decide (Order.Pentagon.z ∈ A)) ↔
      u ∈ A
    rw [pentagon_mem_closed_iff A u]
    by_cases hx : Order.Pentagon.x ∈ A <;> by_cases hz : Order.Pentagon.z ∈ A
    · simp only [hx, hz, decide_true, pentagonOfPair, ← OrthogonalityClosed.mem_coe,
        OrthogonalityClosed.coe_top, Set.mem_univ, not_true_eq_false, false_implies, and_self]
    · simp only [hx, hz, decide_true, decide_false, pentagonOfPair,
        ← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_ofElemPolar,
        pentagon_elemPolar_z, Set.mem_Iic, not_true_eq_false, not_false_eq_true, false_implies,
        true_implies, true_and]
    · simp only [hx, hz, decide_false, decide_true, pentagonOfPair,
        ← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_ofElemPolar,
        pentagon_elemPolar_x, Set.mem_Iic, not_false_eq_true, not_true_eq_false, true_implies,
        false_implies, and_true]
    · simp only [hx, hz, decide_false, pentagonOfPair, ← OrthogonalityClosed.mem_coe,
        OrthogonalityClosed.coe_bot, Set.mem_singleton_iff, not_false_eq_true, true_implies]
      cases u <;> decide
  right_inv p := by
    classical
    rcases p with ⟨_ | _, _ | _⟩ <;> ext <;>
      simp only [pentagonOfPair, decide_eq_true_eq, decide_eq_false_iff_not,
        ← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_bot, OrthogonalityClosed.coe_top,
        OrthogonalityClosed.coe_ofElemPolar, pentagon_elemPolar_x, pentagon_elemPolar_z,
        Set.mem_Iic, Set.mem_singleton_iff, Set.mem_univ] <;>
      decide
  map_rel_iff' := by
    classical
    intro A B
    dsimp
    constructor
    · intro ⟨hx, hz⟩ u hu
      rw [OrthogonalityClosed.mem_coe, pentagon_mem_closed_iff] at hu ⊢
      refine ⟨fun hxB ↦ hu.1 fun hxA ↦ hxB ?_, fun hzB ↦ hu.2 fun hzA ↦ hzB ?_⟩
      · by_contra hnx
        have hfalse : true ≤ false := by simpa [hxA, hnx] using hx
        revert hfalse; decide
      · by_contra hnz
        have hfalse : true ≤ false := by simpa [hzA, hnz] using hz
        revert hfalse; decide
    · intro hAB
      refine ⟨?_, ?_⟩
      · by_cases hx : Order.Pentagon.x ∈ A
        · have hx' : Order.Pentagon.x ∈ B := hAB hx
          simp [hx, hx']
        · simp [hx]
      · by_cases hz : Order.Pentagon.z ∈ A
        · have hz' : Order.Pentagon.z ∈ B := hAB hz
          simp [hz, hz']
        · simp [hz]
  map_compl' A := by
    classical
    have hct : (true : Bool)ᶜ = false := rfl
    have hcf : (false : Bool)ᶜ = true := rfl
    ext
    · change decide (Order.Pentagon.x ∈ Aᶜ) = (decide (Order.Pentagon.x ∈ A))ᶜ
      by_cases hx : Order.Pentagon.x ∈ A
      · rw [decide_eq_true hx, hct, decide_eq_false_iff_not,
          ← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_compl, mem_orthoPolar_iff]
        exact fun h ↦ nomatch (disjoint_self.mp (h .x hx))
      · rw [decide_eq_false hx, hcf, decide_eq_true_iff,
          ← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_compl, mem_orthoPolar_iff]
        intro u hu
        rw [← le_compl_iff_disjoint, pentagon_compl_x]
        exact ((pentagon_mem_closed_iff A u).mp hu).1 hx
    · change decide (Order.Pentagon.z ∈ Aᶜ) = (decide (Order.Pentagon.z ∈ A))ᶜ
      by_cases hz : Order.Pentagon.z ∈ A
      · rw [decide_eq_true hz, hct, decide_eq_false_iff_not,
          ← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_compl, mem_orthoPolar_iff]
        exact fun h ↦ nomatch (disjoint_self.mp (h .z hz))
      · rw [decide_eq_false hz, hcf, decide_eq_true_iff,
          ← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_compl, mem_orthoPolar_iff]
        intro u hu
        rw [← le_compl_iff_disjoint, pentagon_compl_z]
        exact ((pentagon_mem_closed_iff A u).mp hu).2 hz

/-- Classification of the four orthogonality-closed subsets of `Order.Pentagon`. -/
theorem pentagon_isClosed_iff (A : Set Order.Pentagon) :
    (orthoClosure Order.Pentagon).IsClosed A ↔
      A = {Order.Pentagon.bot} ∨ A = Set.Iic Order.Pentagon.z ∨
        A = Set.Iic Order.Pentagon.y ∨ A = Set.univ := by
  constructor
  · intro hA
    let A' : OrthogonalityClosed Order.Pentagon := ⟨A, hA⟩
    have heq : A = (pentagonOfPair (pentagonClosedEquiv A') : Set Order.Pentagon) :=
      congrArg (fun C : OrthogonalityClosed Order.Pentagon ↦ (C : Set Order.Pentagon))
        (pentagonClosedEquiv.symm_apply_apply A').symm
    rw [heq]
    rcases pentagonClosedEquiv A' with ⟨_ | _, _ | _⟩ <;>
      simp [pentagonOfPair, pentagon_elemPolar_x, pentagon_elemPolar_z, pentagon_bot_eq]
  · rintro (rfl | rfl | rfl | rfl)
    · rw [← pentagon_elemPolar_top]; exact isClosed_elemPolar _
    · rw [← pentagon_elemPolar_x]; exact isClosed_elemPolar _
    · rw [← pentagon_elemPolar_z]; exact isClosed_elemPolar _
    · rw [← pentagon_elemPolar_bot]; exact isClosed_elemPolar _

end PentagonLocal

end ExampleL2

/-! ### Example (b): Nine-Element Lattice $\mathbf{L}_3$ (`L481-561`, Figs. 6–7) -/

section ExampleL3

/-- Nine-element non-Boolean pseudocomplemented lattice with three atoms `a`, `b`, `c`,
three joins `d = a ⊔ b`, `e = a ⊔ c`, `f = b ⊔ c`, dense coatom `g`, and top `1`. -/
inductive ExL3 : Type
  /-- Bottom element `0`. -/ | bot
  /-- Atom `a`. -/ | a
  /-- Atom `b`. -/ | b
  /-- Atom `c`. -/ | c
  /-- Join `d = a ⊔ b`. -/ | d
  /-- Join `e = a ⊔ c`. -/ | e
  /-- Join `f = b ⊔ c`. -/ | f
  /-- Dense coatom `g = a ⊔ b ⊔ c`. -/ | g
  /-- Top element `1`. -/ | top
  deriving DecidableEq

namespace ExL3

/-- Explicit nine-element `Fintype` enumeration of `ExL3`. -/
instance instFintype : Fintype ExL3 where
  elems := ⟨([bot, a, b, c, d, e, f, g, top] : List ExL3), by decide⟩
  complete x := by cases x <;> decide

/-- `ExL3` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial ExL3 := ⟨⟨bot, top, by decide⟩⟩

/-- Boolean order relation on `ExL3`. -/
@[expose] def leBool : ExL3 → ExL3 → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a | .a, .d | .a, .e | .a, .g => true
  | .b, .b | .b, .d | .b, .f | .b, .g => true
  | .c, .c | .c, .e | .c, .f | .c, .g => true
  | .d, .d | .d, .g => true
  | .e, .e | .e, .g => true
  | .f, .f | .f, .g => true
  | .g, .g => true
  | _, _ => false

/-- Join operation on `ExL3`. -/
@[expose] def supOp : ExL3 → ExL3 → ExL3
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .g, _ => .g
  | _, .g => .g
  | .a, .a => .a
  | .a, .b | .b, .a => .d
  | .a, .c | .c, .a => .e
  | .a, .d | .d, .a => .d
  | .a, .e | .e, .a => .e
  | .b, .b => .b
  | .b, .c | .c, .b => .f
  | .b, .d | .d, .b => .d
  | .b, .f | .f, .b => .f
  | .c, .c => .c
  | .c, .e | .e, .c => .e
  | .c, .f | .f, .c => .f
  | .d, .d => .d
  | .e, .e => .e
  | .f, .f => .f
  | _, _ => .g

/-- Meet operation on `ExL3`. -/
@[expose] def infOp : ExL3 → ExL3 → ExL3
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, y => y
  | x, .top => x
  | .g, y => y
  | x, .g => x
  | .a, .a | .a, .d | .d, .a | .a, .e | .e, .a | .d, .e | .e, .d => .a
  | .b, .b | .b, .d | .d, .b | .b, .f | .f, .b | .d, .f | .f, .d => .b
  | .c, .c | .c, .e | .e, .c | .c, .f | .f, .c | .e, .f | .f, .e => .c
  | .d, .d => .d
  | .e, .e => .e
  | .f, .f => .f
  | _, _ => .bot

/-- Pseudocomplement operation on `ExL3`. -/
@[expose] def complFun : ExL3 → ExL3
  | .bot => .top
  | .a => .f
  | .b => .e
  | .c => .d
  | .d => .c
  | .e => .b
  | .f => .a
  | .g => .bot
  | .top => .bot

/-- Bottom element of `ExL3`. -/
instance instBot : Bot ExL3 := ⟨.bot⟩

/-- Top element of `ExL3`. -/
instance instTop : Top ExL3 := ⟨.top⟩

/-- Partial order on `ExL3`. -/
instance instPartialOrder : PartialOrder ExL3 where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by revert x y z; decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by revert x y; decide

/-- Decidable `≤` on `ExL3`. -/
instance instDecidableLE : DecidableLE ExL3 :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Decidable `<` on `ExL3`. -/
instance instDecidableLT : DecidableLT ExL3 :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true ∧ ¬ leBool y x = true))

/-- Definitional characterization of `≤` on `ExL3`. -/
lemma le_def {x y : ExL3} : x ≤ y ↔ leBool x y = true := Iff.rfl

/-- Bounded order on `ExL3`. -/
instance instBoundedOrder : BoundedOrder ExL3 where
  bot := .bot
  bot_le x := by cases x <;> rfl
  top := .top
  le_top x := by cases x <;> rfl

/-- `⊥` in `ExL3` is `ExL3.bot`. -/
@[simp] lemma bot_eq : (⊥ : ExL3) = .bot := rfl

/-- `⊤` in `ExL3` is `ExL3.top`. -/
@[simp] lemma top_eq : (⊤ : ExL3) = .top := rfl

/-- Lattice structure on `ExL3`. -/
instance instLattice : Lattice ExL3 where
  sup := supOp
  le_sup_left x y := by revert x y; decide
  le_sup_right x y := by revert x y; decide
  sup_le x y z := by revert x y z; decide
  inf := infOp
  inf_le_left x y := by revert x y; decide
  inf_le_right x y := by revert x y; decide
  le_inf x y z := by revert x y z; decide

/-- Definitional unfolding of `⊔` on `ExL3`. -/
lemma sup_def (x y : ExL3) : x ⊔ y = supOp x y := rfl

/-- Definitional unfolding of `⊓` on `ExL3`. -/
lemma inf_def (x y : ExL3) : x ⊓ y = infOp x y := rfl

/-- Pseudocomplement `Compl` instance on `ExL3`. -/
instance instCompl : Compl ExL3 := ⟨complFun⟩

/-- Pseudocomplement of `ExL3.bot`. -/ @[simp] lemma compl_bot : (ExL3.bot)ᶜ = .top := rfl
/-- Pseudocomplement of `ExL3.a`. -/ @[simp] lemma compl_a : (ExL3.a)ᶜ = .f := rfl
/-- Pseudocomplement of `ExL3.b`. -/ @[simp] lemma compl_b : (ExL3.b)ᶜ = .e := rfl
/-- Pseudocomplement of `ExL3.c`. -/ @[simp] lemma compl_c : (ExL3.c)ᶜ = .d := rfl
/-- Pseudocomplement of `ExL3.d`. -/ @[simp] lemma compl_d : (ExL3.d)ᶜ = .c := rfl
/-- Pseudocomplement of `ExL3.e`. -/ @[simp] lemma compl_e : (ExL3.e)ᶜ = .b := rfl
/-- Pseudocomplement of `ExL3.f`. -/ @[simp] lemma compl_f : (ExL3.f)ᶜ = .a := rfl
/-- Pseudocomplement of `ExL3.g`. -/ @[simp] lemma compl_g : (ExL3.g)ᶜ = .bot := rfl
/-- Pseudocomplement of `ExL3.top`. -/ @[simp] lemma compl_top : (ExL3.top)ᶜ = .bot := rfl

/-- `ExL3` is a pseudocomplemented lattice. -/
instance instIsPseudocomplemented : IsPseudocomplemented ExL3 :=
  (isPseudocomplemented_iff_le_compl_iff_inf_eq_bot (S := ExL3)).mpr fun x y ↦ by
    change leBool y (complFun x) = true ↔ infOp x y = .bot
    revert x y
    decide

end ExL3

/-- Exact cover relations of `ExL3`. -/
theorem exL3_covers :
    ExL3.bot ⋖ ExL3.a ∧ ExL3.bot ⋖ ExL3.b ∧ ExL3.bot ⋖ ExL3.c ∧
      ExL3.a ⋖ ExL3.d ∧ ExL3.a ⋖ ExL3.e ∧
      ExL3.b ⋖ ExL3.d ∧ ExL3.b ⋖ ExL3.f ∧
      ExL3.c ⋖ ExL3.e ∧ ExL3.c ⋖ ExL3.f ∧
      ExL3.d ⋖ ExL3.g ∧ ExL3.e ⋖ ExL3.g ∧ ExL3.f ⋖ ExL3.g ∧
      ExL3.g ⋖ ExL3.top := by
  have hcov : ∀ x y : ExL3, x < y → (∀ z : ExL3, ¬ (x < z ∧ z < y)) → x ⋖ y := fun x y hlt h ↦
    ⟨hlt, fun z hxz hzy ↦ h z ⟨hxz, hzy⟩⟩
  refine ⟨hcov _ _ (by decide) (by decide), hcov _ _ (by decide) (by decide),
    hcov _ _ (by decide) (by decide), hcov _ _ (by decide) (by decide),
    hcov _ _ (by decide) (by decide), hcov _ _ (by decide) (by decide),
    hcov _ _ (by decide) (by decide), hcov _ _ (by decide) (by decide),
    hcov _ _ (by decide) (by decide), hcov _ _ (by decide) (by decide),
    hcov _ _ (by decide) (by decide), hcov _ _ (by decide) (by decide),
    hcov _ _ (by decide) (by decide)⟩

/-- `ExL3.g` is not regular (`gᶜᶜ = top ≠ g`), so `ExL3` is not a Boolean algebra. -/
theorem exL3_not_compl_compl_g : (ExL3.g)ᶜᶜ ≠ ExL3.g := by
  decide

/-- Atoms of `ExL3` are precisely `a`, `b`, and `c`. -/
theorem exL3_isAtom_iff {x : ExL3} : IsAtom x ↔ x = .a ∨ x = .b ∨ x = .c := by
  constructor
  · intro ⟨hne, hlt⟩
    cases x with
    | bot => exact absurd ExL3.bot_eq.symm hne
    | a => exact Or.inl rfl
    | b => exact Or.inr (Or.inl rfl)
    | c => exact Or.inr (Or.inr rfl)
    | d => exact absurd (hlt ExL3.a (by decide)) (by decide)
    | e => exact absurd (hlt ExL3.a (by decide)) (by decide)
    | f => exact absurd (hlt ExL3.b (by decide)) (by decide)
    | g => exact absurd (hlt ExL3.a (by decide)) (by decide)
    | top => exact absurd (hlt ExL3.a (by decide)) (by decide)
  · rintro (rfl | rfl | rfl)
    · refine ⟨by decide, fun z hlt ↦ ?_⟩
      cases z <;> first | exact ExL3.bot_eq.symm | exact absurd hlt (by decide)
    · refine ⟨by decide, fun z hlt ↦ ?_⟩
      cases z <;> first | exact ExL3.bot_eq.symm | exact absurd hlt (by decide)
    · refine ⟨by decide, fun z hlt ↦ ?_⟩
      cases z <;> first | exact ExL3.bot_eq.symm | exact absurd hlt (by decide)

/-- `ExL3` is atomic. -/
theorem exL3_isAtomic : IsAtomic ExL3 := by
  rw [isAtomic_iff]
  intro x
  cases x with
  | bot => exact Or.inl rfl
  | a => exact Or.inr ⟨.a, exL3_isAtom_iff.mpr (Or.inl rfl), le_rfl⟩
  | b => exact Or.inr ⟨.b, exL3_isAtom_iff.mpr (Or.inr (Or.inl rfl)), le_rfl⟩
  | c => exact Or.inr ⟨.c, exL3_isAtom_iff.mpr (Or.inr (Or.inr rfl)), le_rfl⟩
  | d => exact Or.inr ⟨.a, exL3_isAtom_iff.mpr (Or.inl rfl), by decide⟩
  | e => exact Or.inr ⟨.a, exL3_isAtom_iff.mpr (Or.inl rfl), by decide⟩
  | f => exact Or.inr ⟨.b, exL3_isAtom_iff.mpr (Or.inr (Or.inl rfl)), by decide⟩
  | g => exact Or.inr ⟨.a, exL3_isAtom_iff.mpr (Or.inl rfl), by decide⟩
  | top => exact Or.inr ⟨.a, exL3_isAtom_iff.mpr (Or.inl rfl), le_top⟩

/-- `elemPolar ExL3.bot = Set.univ`. -/
theorem exL3_elemPolar_bot : elemPolar ExL3.bot = Set.univ := by
  rw [← ExL3.bot_eq, elemPolar_bot]

/-- `elemPolar ExL3.a = Set.Iic ExL3.f`. -/
theorem exL3_elemPolar_a : elemPolar ExL3.a = Set.Iic ExL3.f := by
  rw [elemPolar_eq_Iic_compl, ExL3.compl_a]

/-- `elemPolar ExL3.b = Set.Iic ExL3.e`. -/
theorem exL3_elemPolar_b : elemPolar ExL3.b = Set.Iic ExL3.e := by
  rw [elemPolar_eq_Iic_compl, ExL3.compl_b]

/-- `elemPolar ExL3.c = Set.Iic ExL3.d`. -/
theorem exL3_elemPolar_c : elemPolar ExL3.c = Set.Iic ExL3.d := by
  rw [elemPolar_eq_Iic_compl, ExL3.compl_c]

/-- `elemPolar ExL3.d = Set.Iic ExL3.c`. -/
theorem exL3_elemPolar_d : elemPolar ExL3.d = Set.Iic ExL3.c := by
  rw [elemPolar_eq_Iic_compl, ExL3.compl_d]

/-- `elemPolar ExL3.e = Set.Iic ExL3.b`. -/
theorem exL3_elemPolar_e : elemPolar ExL3.e = Set.Iic ExL3.b := by
  rw [elemPolar_eq_Iic_compl, ExL3.compl_e]

/-- `elemPolar ExL3.f = Set.Iic ExL3.a`. -/
theorem exL3_elemPolar_f : elemPolar ExL3.f = Set.Iic ExL3.a := by
  rw [elemPolar_eq_Iic_compl, ExL3.compl_f]

/-- `elemPolar ExL3.g = {.bot}`. -/
theorem exL3_elemPolar_g : elemPolar ExL3.g = {ExL3.bot} := by
  ext x
  rw [elemPolar_eq_Iic_compl, ExL3.compl_g, Set.mem_Iic, Set.mem_singleton_iff]
  exact le_bot_iff

/-- `elemPolar ExL3.top = {.bot}`. -/
theorem exL3_elemPolar_top : elemPolar ExL3.top = {ExL3.bot} := by
  rw [← ExL3.top_eq, elemPolar_top, ExL3.bot_eq]

/-- Ortholattice isomorphism `OrthogonalityClosed ExL3 ≃ₒ Set (Fin 3)`. -/
noncomputable def exL3ClosedEquiv : OrthogonalityClosed ExL3 ≃ₒ Set (Fin 3) :=
  let : IsAtomic ExL3 := exL3_isAtomic
  let toAtom : Fin 3 → {x : ExL3 // IsAtom x}
    | 0 => ⟨.a, exL3_isAtom_iff.mpr (Or.inl rfl)⟩
    | 1 => ⟨.b, exL3_isAtom_iff.mpr (Or.inr (Or.inl rfl))⟩
    | 2 => ⟨.c, exL3_isAtom_iff.mpr (Or.inr (Or.inr rfl))⟩
  let ofAtom : {x : ExL3 // IsAtom x} → Fin 3
    | ⟨.a, _⟩ => 0
    | ⟨.b, _⟩ => 1
    | ⟨.c, _⟩ => 2
    | ⟨.bot, hx⟩ => False.elim (by rcases exL3_isAtom_iff.mp hx with h | h | h <;> cases h)
    | ⟨.d, hx⟩ => False.elim (by rcases exL3_isAtom_iff.mp hx with h | h | h <;> cases h)
    | ⟨.e, hx⟩ => False.elim (by rcases exL3_isAtom_iff.mp hx with h | h | h <;> cases h)
    | ⟨.f, hx⟩ => False.elim (by rcases exL3_isAtom_iff.mp hx with h | h | h <;> cases h)
    | ⟨.g, hx⟩ => False.elim (by rcases exL3_isAtom_iff.mp hx with h | h | h <;> cases h)
    | ⟨.top, hx⟩ => False.elim (by rcases exL3_isAtom_iff.mp hx with h | h | h <;> cases h)
  let e : {x : ExL3 // IsAtom x} ≃ Fin 3 :=
    { toFun := ofAtom
      invFun := toAtom
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases exL3_isAtom_iff.mp hx with rfl | rfl | rfl <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  th1Equiv.trans (setOrtholatticeEquivCongr' e)

/-- `Fintype` instance on `OrthogonalityClosed ExL3` transferred from `Set (Fin 3)`. -/
noncomputable instance ExL3.instFintypeClosed : Fintype (OrthogonalityClosed ExL3) :=
  Fintype.ofEquiv (Set (Fin 3)) exL3ClosedEquiv.symm.toEquiv

/-- `OrthogonalityClosed ExL3` has cardinality 8. -/
theorem exL3Closed_card : Fintype.card (OrthogonalityClosed ExL3) = 8 := by
  rw [Fintype.card_congr exL3ClosedEquiv.toEquiv, Fintype.card_set, Fintype.card_fin]
  decide

/-- Classification of the eight orthogonality-closed subsets of `ExL3`: `{bot}`, the six
principal ideals `(a]`, `(b]`, `(c]`, `(d]`, `(e]`, `(f]`, and `Set.univ`. -/
theorem exL3_isClosed_iff (A : Set ExL3) :
    (orthoClosure ExL3).IsClosed A ↔
      A = {ExL3.bot} ∨ A = Set.Iic ExL3.a ∨ A = Set.Iic ExL3.b ∨ A = Set.Iic ExL3.c ∨
        A = Set.Iic ExL3.d ∨ A = Set.Iic ExL3.e ∨ A = Set.Iic ExL3.f ∨ A = Set.univ := by
  constructor
  · intro hA
    let clExL3 : CompleteLattice ExL3 := Fintype.toCompleteLattice ExL3
    let : IsPseudocomplemented ExL3 := ExL3.instIsPseudocomplemented
    obtain ⟨x, hx⟩ := @cor1_closeds_eq_range_elemPolar ExL3 clExL3 _ _ ⟨A, hA⟩
    have hAeq : A = elemPolar x := by
      change ((⟨A, hA⟩ : OrthogonalityClosed ExL3) : Set ExL3) = elemPolar x
      rw [hx, OrthogonalityClosed.coe_ofElemPolar]
    rw [hAeq]
    cases x with
    | bot => simp [exL3_elemPolar_bot]
    | a => simp [exL3_elemPolar_a]
    | b => simp [exL3_elemPolar_b]
    | c => simp [exL3_elemPolar_c]
    | d => simp [exL3_elemPolar_d]
    | e => simp [exL3_elemPolar_e]
    | f => simp [exL3_elemPolar_f]
    | g => simp [exL3_elemPolar_g]
    | top => simp [exL3_elemPolar_top]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [← exL3_elemPolar_top]; exact isClosed_elemPolar _
    · rw [← exL3_elemPolar_f]; exact isClosed_elemPolar _
    · rw [← exL3_elemPolar_e]; exact isClosed_elemPolar _
    · rw [← exL3_elemPolar_d]; exact isClosed_elemPolar _
    · rw [← exL3_elemPolar_c]; exact isClosed_elemPolar _
    · rw [← exL3_elemPolar_b]; exact isClosed_elemPolar _
    · rw [← exL3_elemPolar_a]; exact isClosed_elemPolar _
    · rw [← exL3_elemPolar_bot]; exact isClosed_elemPolar _

end ExampleL3

/-! ### Theorem `th4` (`L566-585`) -/

section Theorem4

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P] [IsPseudocomplemented P]

/-- For any bounded pseudocomplemented poset `P`, `OrthogonalityClosed P` is a
`CompleteOrtholattice`. -/
@[instance_reducible]
def th4_completeOrtholattice : CompleteOrtholattice (OrthogonalityClosed P) :=
  OrthogonalityClosed.instCompleteOrtholattice

omit [Compl P] [IsPseudocomplemented P] in
/-- Polar-union duality: `⋂ i, orthoPolar (A i : Set P) = orthoPolar (⋃ i, A i)`. -/
theorem th4_iInter_orthoPolar_eq {ι : Sort*} (A : ι → OrthogonalityClosed P) :
    (⋂ i, orthoPolar (A i : Set P)) = orthoPolar (⋃ i, (A i : Set P)) :=
  (orthoPolar_iUnion (fun i ↦ (A i : Set P))).symm

omit [Compl P] [IsPseudocomplemented P] in
/-- Indexed supremum formula in `OrthogonalityClosed P`:
`⨆ i, A i = closure (⋃ i, (A i : Set P))`. -/
theorem th4_iSup_eq_closure {ι : Sort*} (A : ι → OrthogonalityClosed P) :
    (⨆ i, A i) = OrthogonalityClosed.closure (⋃ i, (A i : Set P)) :=
  OrthogonalityClosed.ext (by simp)

omit [Compl P] [IsPseudocomplemented P] in
/-- Underlying set of `⨆ i, A i` in `OrthogonalityClosed P`. -/
theorem th4_coe_iSup {ι : Sort*} (A : ι → OrthogonalityClosed P) :
    ((⨆ i, A i : OrthogonalityClosed P) : Set P) =
      orthoPolar (orthoPolar (⋃ i, (A i : Set P))) :=
  OrthogonalityClosed.coe_iSup A

omit [Compl P] [IsPseudocomplemented P] in
/-- Indexed infimum formula in `OrthogonalityClosed P`:
`((⨅ i, A i : OrthogonalityClosed P) : Set P) = ⋂ i, (A i : Set P)`. -/
theorem th4_coe_iInf {ι : Sort*} (A : ι → OrthogonalityClosed P) :
    ((⨅ i, A i : OrthogonalityClosed P) : Set P) = ⋂ i, (A i : Set P) :=
  OrthogonalityClosed.coe_iInf A

omit [Compl P] [IsPseudocomplemented P] in
/-- In `OrthogonalityClosed P`, every closed subset is downward closed, so disjointness coincides
with `y ≤ xᶜ` (`Disjoint x y ↔ y ≤ xᶜ`). -/
theorem th4_disjoint_iff {x y : OrthogonalityClosed P} : Disjoint x y ↔ y ≤ xᶜ := by
  constructor
  · intro h
    have hbot : x ⊓ y = ⊥ := disjoint_iff.mp h
    have hinter : (x : Set P) ∩ (y : Set P) = {⊥} := by
      have hcoe := congrArg (fun C : OrthogonalityClosed P ↦ (C : Set P)) hbot
      simpa using hcoe
    intro b hb
    rw [OrthogonalityClosed.coe_compl, mem_orthoPolar_iff]
    intro a ha z hzb hza
    have hzx : z ∈ (x : Set P) := by
      have hcl : (x : Set P) = orthoPolar (orthoPolar (x : Set P)) :=
        (isClosed_orthoClosure_iff.mp x.isClosed).symm
      rw [hcl, mem_orthoPolar_iff]
      intro u hu
      exact (mem_orthoPolar_iff.mp ((hcl ▸ ha) : a ∈ orthoPolar (orthoPolar x)) u hu).mono_left
        hza
    have hzy : z ∈ (y : Set P) := by
      have hcl : (y : Set P) = orthoPolar (orthoPolar (y : Set P)) :=
        (isClosed_orthoClosure_iff.mp y.isClosed).symm
      rw [hcl, mem_orthoPolar_iff]
      intro u hu
      exact (mem_orthoPolar_iff.mp ((hcl ▸ hb) : b ∈ orthoPolar (orthoPolar y)) u hu).mono_left
        hzb
    have hz_mem : z ∈ ({⊥} : Set P) := hinter ▸ ⟨hzx, hzy⟩
    exact (Set.mem_singleton_iff.mp hz_mem).le
  · intro hy
    exact disjoint_iff.mpr
      (le_bot_iff.mp ((inf_le_inf_left x hy).trans_eq (Ortholattice.inf_compl_eq_bot x)))

end Theorem4

end Papers.arxiv_2404_13361
