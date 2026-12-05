module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17692.PrincipalIdeals

/-!
# Pentagon Sublattice and Non-Modularity of Free Magma Submagma Lattices

This module formalizes the explicit five-element pentagon sublattice $N_5$ in
`AddSubsemigroup (FreeAddMagma Unit)` and the non-modularity and non-distributivity of
`AddSubsemigroup (FreeAddMagma X)` for nonempty `X` in Section 5 (`\label{Pentagon}`, Corollary
5.3) of Carles Cardó, *Arithmetic and $k$-maximality of the cyclic free magma*
(`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.FreeAddMagma.pentagonSublattice`,
  `FreeAddMagma.ncard_pentagonSublattice`,
  `FreeAddMagma.pentagon_sup_inf_ne`,
  `FreeAddMagma.not_isModularLattice_addSubsemigroup_unit`,
  `FreeAddMagma.not_isModularLattice_addSubsemigroup`,
  `FreeAddMagma.isModularLattice_addSubsemigroup_iff`,
  `FreeAddMagma.not_forall_inf_sup_left_addSubsemigroup`

## Source correspondence

- `\label{Pentagon}`: `FreeAddMagma.pentagonSublattice`,
  `FreeAddMagma.ncard_pentagonSublattice`, `FreeAddMagma.pentagon_sup_inf_ne`,
  `FreeAddMagma.not_isModularLattice_addSubsemigroup`,
  `FreeAddMagma.isModularLattice_addSubsemigroup_iff`,
  `FreeAddMagma.not_forall_inf_sup_left_addSubsemigroup`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

universe u

namespace FreeAddMagma
open _root_.FreeAddMagma

/-! ### Part 4: Pentagon sublattice, non-modularity, and non-distributivity -/

/-- Disjointness $2\mathbb{M} \cap 3_+\mathbb{M} = \emptyset$ in the pentagon sublattice. -/
theorem principalSubmagma_two_inf_rightComb_three :
    principalSubmagma two ⊓ principalSubmagma (rightComb 3) = ⊥ :=
  principalSubmagma_inf_eq_bot_of_not_dvd not_two_dvd_rightComb_three not_rightComb_three_dvd_two

/-- Strict inclusion $3_+\mathbb{M} \subsetneq 3_+\mathbb{M} \vee (2 + 3_+)\mathbb{M}$ in the
pentagon sublattice. -/
theorem principalSubmagma_rightComb_three_lt_sup_two_add_rightComb_three :
    principalSubmagma (rightComb 3) <
      principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3) := by
  refine lt_of_le_of_ne le_sup_left fun heq ↦ ?_
  have hmem : two + rightComb 3 ∈ principalSubmagma (rightComb 3) := by
    rw [heq]
    exact (le_sup_right : principalSubmagma (two + rightComb 3) ≤ _)
      (mem_principalSubmagma_iff.mpr dvd_rfl)
  have hdvd := length_dvd_length_of_dvd (mem_principalSubmagma_iff.mp hmem)
  rw [length_add, length_two, length_rightComb (by omega : 1 ≤ 3)] at hdvd
  omega

private theorem three_le_length_of_mem_rightComb_three_sup_two_add {z : FreeAddMagma Unit}
    (hz : z ∈ principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3)) :
    3 ≤ z.length := by
  have hle : principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3) ≤
      tailSubmagma 3 := by
    refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [mem_tailSubmagma_iff]
      have h := length_le_of_dvd (mem_principalSubmagma_iff.mp hx)
      rw [length_rightComb (by omega : 1 ≤ 3)] at h
      exact h
    · rw [mem_tailSubmagma_iff]
      have h := length_le_of_dvd (mem_principalSubmagma_iff.mp hx)
      rw [length_add, length_two, length_rightComb (by omega : 1 ≤ 3)] at h
      omega
  exact mem_tailSubmagma_iff.mp (hle hz)

/-- No element of $3_+\mathbb{M} \vee (2 + 3_+)\mathbb{M}$ is left-divisible by `two`. -/
theorem not_two_dvd_of_mem_rightComb_three_sup_two_add {z : FreeAddMagma Unit}
    (hz : z ∈ principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3)) :
    ¬ two ∣ z := by
  have hcl : principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3) =
      AddSubsemigroup.closure {rightComb 3, two + rightComb 3} := by
    rw [principalSubmagma_eq_closure, principalSubmagma_eq_closure,
      ← AddSubsemigroup.closure_union, Set.singleton_union]
  have hzcl : z ∈ AddSubsemigroup.closure {rightComb 3, two + rightComb 3} := hcl ▸ hz
  clear hz
  induction hzcl using AddSubsemigroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact not_two_dvd_rightComb_three
    · intro hdvd
      have h := length_dvd_length_of_dvd hdvd
      rw [length_two, length_add, length_two, length_rightComb (by omega : 1 ≤ 3)] at h
      omega
  | add u v hu hv ihu _ =>
    intro hdvd
    rcases dvd_add_iff.mp hdvd with ⟨hdu, _⟩ | heq
    · exact ihu hdu
    · have hu3 := three_le_length_of_mem_rightComb_three_sup_two_add (hcl.symm ▸ hu)
      have hv3 := three_le_length_of_mem_rightComb_three_sup_two_add (hcl.symm ▸ hv)
      have hlen := congrArg length heq
      rw [length_two, length_add] at hlen
      omega

/-- Disjointness $2\mathbb{M} \cap (3_+\mathbb{M} \vee (2 + 3_+)\mathbb{M}) = \emptyset$ in the
pentagon sublattice. -/
theorem principalSubmagma_two_inf_rightComb_three_sup_two_add :
    principalSubmagma two ⊓
      (principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3)) = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨hz2, hzB⟩ ↦
    (not_two_dvd_of_mem_rightComb_three_sup_two_add hzB
      (mem_principalSubmagma_iff.mp hz2)).elim

/-- Join equality $2\mathbb{M} \vee (3_+\mathbb{M} \vee (2 + 3_+)\mathbb{M}) = 2\mathbb{M} \vee
3_+\mathbb{M}$ in the pentagon sublattice. -/
theorem principalSubmagma_two_sup_rightComb_three_sup_two_add :
    principalSubmagma two ⊔
      (principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3)) =
      principalSubmagma two ⊔ principalSubmagma (rightComb 3) := by
  refine le_antisymm (sup_le le_sup_left (sup_le le_sup_right ?_))
    (sup_le_sup_left le_sup_left _)
  rw [principalSubmagma_eq_closure, AddSubsemigroup.closure_singleton_le_iff_mem]
  exact add_mem
    ((le_sup_left : principalSubmagma two ≤ _) (mem_principalSubmagma_iff.mpr dvd_rfl))
    ((le_sup_right : principalSubmagma (rightComb 3) ≤ _) (mem_principalSubmagma_iff.mpr dvd_rfl))

/-- Explicit failure of the modular identity on `C = principalSubmagma (rightComb 3)`,
`A = principalSubmagma two`, and
`B = principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3)`. -/
theorem pentagon_sup_inf_ne :
    (principalSubmagma (rightComb 3) ⊔ principalSubmagma two) ⊓
      (principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3)) ≠
      principalSubmagma (rightComb 3) ⊔
        (principalSubmagma two ⊓
          (principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3))) := by
  have h1 : (principalSubmagma (rightComb 3) ⊔ principalSubmagma two) ⊓
      (principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3)) =
      principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3) := by
    rw [sup_comm (principalSubmagma (rightComb 3)) (principalSubmagma two),
      ← principalSubmagma_two_sup_rightComb_three_sup_two_add, inf_eq_right]
    exact le_sup_right
  have h2 : principalSubmagma (rightComb 3) ⊔
      (principalSubmagma two ⊓
        (principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3))) =
      principalSubmagma (rightComb 3) := by
    rw [principalSubmagma_two_inf_rightComb_three_sup_two_add, sup_bot_eq]
  rw [h1, h2]
  exact principalSubmagma_rightComb_three_lt_sup_two_add_rightComb_three.ne'

/-- The explicit $5$-element pentagon sublattice
$\{\emptyset, 2\mathbb{M}, 3_+\mathbb{M}, 3_+\mathbb{M} \vee (2 + 3_+)\mathbb{M},
2\mathbb{M} \vee 3_+\mathbb{M}\}$ inside `AddSubsemigroup (FreeAddMagma Unit)`. -/
def pentagonSublattice : Sublattice (AddSubsemigroup (FreeAddMagma Unit)) where
  carrier := {⊥, principalSubmagma two, principalSubmagma (rightComb 3),
    principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3),
    principalSubmagma two ⊔ principalSubmagma (rightComb 3)}
  supClosed' := by
    have hBI : principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3) ≤
        principalSubmagma two ⊔ principalSubmagma (rightComb 3) := by
      rw [← principalSubmagma_two_sup_rightComb_three_sup_two_add]; exact le_sup_right
    have hBA : (principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3)) ⊔
        principalSubmagma two = principalSubmagma two ⊔ principalSubmagma (rightComb 3) := by
      rw [sup_comm, principalSubmagma_two_sup_rightComb_three_sup_two_add]
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      simp [sup_eq_left.mpr hBI, sup_eq_right.mpr hBI,
        principalSubmagma_two_sup_rightComb_three_sup_two_add, hBA,
        sup_comm (principalSubmagma (rightComb 3)) (principalSubmagma two)]
  infClosed' := by
    have hBI : principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3) ≤
        principalSubmagma two ⊔ principalSubmagma (rightComb 3) := by
      rw [← principalSubmagma_two_sup_rightComb_three_sup_two_add]; exact le_sup_right
    have hCA : principalSubmagma (rightComb 3) ⊓ principalSubmagma two = ⊥ := by
      rw [inf_comm, principalSubmagma_two_inf_rightComb_three]
    have hBA : (principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3)) ⊓
        principalSubmagma two = ⊥ := by
      rw [inf_comm, principalSubmagma_two_inf_rightComb_three_sup_two_add]
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      simp [inf_eq_left.mpr hBI, inf_eq_right.mpr hBI,
        principalSubmagma_two_inf_rightComb_three,
        principalSubmagma_two_inf_rightComb_three_sup_two_add, hCA, hBA]

theorem pentagonSublattice_def :
    (pentagonSublattice : Set (AddSubsemigroup (FreeAddMagma Unit))) =
      {⊥, principalSubmagma two, principalSubmagma (rightComb 3),
        principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3),
        principalSubmagma two ⊔ principalSubmagma (rightComb 3)} := rfl

@[simp, grind =]
theorem mem_pentagonSublattice_iff {S : AddSubsemigroup (FreeAddMagma Unit)} :
    S ∈ pentagonSublattice ↔
      S = ⊥ ∨ S = principalSubmagma two ∨ S = principalSubmagma (rightComb 3) ∨
        S = principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3) ∨
        S = principalSubmagma two ⊔ principalSubmagma (rightComb 3) := Iff.rfl

/-- `pentagonSublattice` has exact cardinality `5`. -/
theorem ncard_pentagonSublattice :
    (pentagonSublattice : Set (AddSubsemigroup (FreeAddMagma Unit))).ncard = 5 := by
  let A := principalSubmagma two
  let C := principalSubmagma (rightComb 3)
  let B := C ⊔ principalSubmagma (two + rightComb 3)
  let I := A ⊔ C
  have hA0 : A ≠ ⊥ := principalSubmagma_ne_bot two
  have hC0 : C ≠ ⊥ := principalSubmagma_ne_bot (rightComb 3)
  have hCB : C < B := principalSubmagma_rightComb_three_lt_sup_two_add_rightComb_three
  have hAB0 : A ⊓ B = ⊥ := principalSubmagma_two_inf_rightComb_three_sup_two_add
  have hAC0 : A ⊓ C = ⊥ := principalSubmagma_two_inf_rightComb_three
  have hB0 : B ≠ ⊥ := fun h ↦ hC0 (le_bot_iff.mp (h ▸ hCB.le))
  have hI0 : I ≠ ⊥ := fun h ↦ hA0 (le_bot_iff.mp (h ▸ le_sup_left))
  have hAC : A ≠ C := fun h ↦ hA0 (by rw [← inf_idem A]; nth_rw 2 [h]; exact hAC0)
  have hAB : A ≠ B := fun h ↦ hA0 (by rw [← inf_idem A]; nth_rw 2 [h]; exact hAB0)
  have hAI : A ≠ I := fun h ↦ hC0 <| le_bot_iff.mp <| by
    have hCA : C ≤ A := h ▸ le_sup_right
    rw [← inf_eq_right.mpr hCA, hAC0]
  have hCI : C ≠ I := fun h ↦ hCB.ne <| le_antisymm hCB.le <| by
    rw [h]
    dsimp only [B, I, A, C]
    rw [← principalSubmagma_two_sup_rightComb_three_sup_two_add]
    exact le_sup_right
  have hBI : B ≠ I := fun h ↦ hA0 <| le_bot_iff.mp <| by
    have hAB_le : A ≤ B := h ▸ le_sup_left
    rw [← inf_eq_left.mpr hAB_le, hAB0]
  rw [pentagonSublattice_def]
  change ({⊥, A, C, B, I} : Set (AddSubsemigroup (FreeAddMagma Unit))).ncard = 5
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_pair hBI]
  · simp [hCB.ne, hCI]
  · simp [hAC, hAB, hAI]
  · simp [hA0.symm, hC0.symm, hB0.symm, hI0.symm]

/-- `pentagonSublattice` is not modular. -/
theorem not_isModularLattice_pentagonSublattice : ¬ IsModularLattice pentagonSublattice := by
  intro _
  let A : pentagonSublattice := ⟨principalSubmagma two, Or.inr (Or.inl rfl)⟩
  let C : pentagonSublattice := ⟨principalSubmagma (rightComb 3), Or.inr (Or.inr (Or.inl rfl))⟩
  let B : pentagonSublattice :=
    ⟨principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3),
      Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  have hCB : C ≤ B := le_sup_left (a := principalSubmagma (rightComb 3))
  exact pentagon_sup_inf_ne (congrArg Subtype.val (sup_inf_assoc_of_le A hCB))

/-- The submagma lattice `AddSubsemigroup (FreeAddMagma Unit)` of the cyclic free magma is not
modular. -/
theorem not_isModularLattice_addSubsemigroup_unit :
    ¬ IsModularLattice (AddSubsemigroup (FreeAddMagma Unit)) := fun _ ↦
  pentagon_sup_inf_ne
    (sup_inf_assoc_of_le (principalSubmagma two)
      (le_sup_left : principalSubmagma (rightComb 3) ≤
        principalSubmagma (rightComb 3) ⊔ principalSubmagma (two + rightComb 3)))

private def mapSubmagmaLatticeHom {M N : Type*} [Add M] [Add N] (f : M →ₙ+ N)
    (hf : Function.Injective f) :
    LatticeHom (AddSubsemigroup M) (AddSubsemigroup N) where
  toFun S := S.map f
  map_sup' S T := (AddSubsemigroup.gc_map_comap f).l_sup
  map_inf' S T := SetLike.ext fun x ↦ by
    simp only [AddSubsemigroup.mem_map, AddSubsemigroup.mem_inf]
    exact ⟨fun ⟨y, ⟨hyS, hyT⟩, hyx⟩ ↦ ⟨⟨y, hyS, hyx⟩, ⟨y, hyT, hyx⟩⟩,
      fun ⟨⟨y₁, hy₁, h₁⟩, ⟨y₂, hy₂, h₂⟩⟩ ↦
        ⟨y₁, ⟨hy₁, hf (h₁.trans h₂.symm) ▸ hy₂⟩, h₁⟩⟩

private theorem mapSubmagmaLatticeHom_injective {M N : Type*} [Add M] [Add N] (f : M →ₙ+ N)
    (hf : Function.Injective f) :
    Function.Injective (mapSubmagmaLatticeHom f hf) := fun S T h ↦
  le_antisymm ((AddSubsemigroup.map_le_map_iff_of_injective hf).mp h.le)
    ((AddSubmagma_aux : S.map f = T.map f → T ≤ S) h)
where
  AddSubmagma_aux {S T : AddSubsemigroup M} (h : S.map f = T.map f) : T ≤ S :=
    (AddSubsemigroup.map_le_map_iff_of_injective hf).mp h.ge

/-- For every nonempty generator type `X`, the submagma lattice
`AddSubsemigroup (FreeAddMagma X)` is not modular. -/
theorem not_isModularLattice_addSubsemigroup (X : Type u) [Nonempty X] :
    ¬ IsModularLattice (AddSubsemigroup (FreeAddMagma X)) := by
  intro _
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let f : FreeAddMagma Unit →ₙ+ FreeAddMagma X := FreeAddMagma.map (fun _ : Unit ↦ x₀)
  let g : FreeAddMagma X →ₙ+ FreeAddMagma Unit := FreeAddMagma.map (fun _ : X ↦ ())
  have hgf : Function.LeftInverse g f := fun t ↦ by
    induction t with
    | ih1 u => exact congrArg of (Subsingleton.elim () u)
    | ih2 u v ihu ihv => simp [f, g, map_add, ihu, ihv]
  let Φ := mapSubmagmaLatticeHom f hgf.injective
  have hΦ_inj := mapSubmagmaLatticeHom_injective f hgf.injective
  let A := principalSubmagma two
  let C := principalSubmagma (rightComb 3)
  let B := C ⊔ principalSubmagma (two + rightComb 3)
  have hCB : Φ C ≤ Φ B :=
    (AddSubsemigroup.map_le_map_iff_of_injective hgf.injective).mpr le_sup_left
  have hmod := sup_inf_assoc_of_le (Φ A) hCB
  rw [← map_sup Φ, ← map_inf Φ, ← map_inf Φ, ← map_sup Φ] at hmod
  exact pentagon_sup_inf_ne (hΦ_inj hmod)

private theorem isEmpty_freeAddMagma_of_isEmpty (X : Type u) [IsEmpty X] :
    IsEmpty (FreeAddMagma X) :=
  ⟨fun t ↦ by
    induction t with
    | ih1 x => exact IsEmpty.elim ‹IsEmpty X› x
    | ih2 _ _ ihu _ => exact ihu⟩

/-- Sharp modularity characterization across all generator types `X`:
`AddSubsemigroup (FreeAddMagma X)` is modular if and only if `X` is empty. -/
theorem isModularLattice_addSubsemigroup_iff (X : Type u) :
    IsModularLattice (AddSubsemigroup (FreeAddMagma X)) ↔ IsEmpty X := by
  refine ⟨fun hmod ↦ ?_, fun hemp ↦ ?_⟩
  · by_contra hne
    rw [not_isEmpty_iff] at hne
    exact not_isModularLattice_addSubsemigroup X hmod
  · have hm : IsEmpty (FreeAddMagma X) := isEmpty_freeAddMagma_of_isEmpty X
    have hsub : Subsingleton (AddSubsemigroup (FreeAddMagma X)) :=
      ⟨fun _ _ ↦ SetLike.ext fun x ↦ IsEmpty.elim hm x⟩
    exact ⟨fun _ _ _ ↦ (Subsingleton.elim _ _).le⟩

/-- The submagma lattice `AddSubsemigroup (FreeAddMagma Unit)` is not distributive. -/
theorem not_forall_inf_sup_left_addSubsemigroup_unit :
    ¬ ∀ S T U : AddSubsemigroup (FreeAddMagma Unit), S ⊓ (T ⊔ U) = (S ⊓ T) ⊔ (S ⊓ U) := by
  intro hdist
  have hmod : IsModularLattice (AddSubsemigroup (FreeAddMagma Unit)) :=
    ⟨fun {x} y {z} hxz ↦ by
      rw [inf_comm, hdist, inf_comm z x, inf_eq_left.mpr hxz, inf_comm z y]⟩
  exact not_isModularLattice_addSubsemigroup_unit hmod

/-- For every nonempty generator type `X`, the submagma lattice
`AddSubsemigroup (FreeAddMagma X)` fails the distributive law `S ⊓ (T ⊔ U) = (S ⊓ T) ⊔ (S ⊓ U)`.
-/
theorem not_forall_inf_sup_left_addSubsemigroup (X : Type u) [Nonempty X] :
    ¬ ∀ S T U : AddSubsemigroup (FreeAddMagma X), S ⊓ (T ⊔ U) = (S ⊓ T) ⊔ (S ⊓ U) := by
  intro hdist
  have hmod : IsModularLattice (AddSubsemigroup (FreeAddMagma X)) :=
    ⟨fun {x} y {z} hxz ↦ by
      rw [inf_comm, hdist, inf_comm z x, inf_eq_left.mpr hxz, inf_comm z y]⟩
  exact not_isModularLattice_addSubsemigroup X hmod

/-- Sharp distributivity characterization across all generator types `X`:
`AddSubsemigroup (FreeAddMagma X)` satisfies `S ⊓ (T ⊔ U) = (S ⊓ T) ⊔ (S ⊓ U)` for all `S, T, U`
if and only if `X` is empty. -/
theorem forall_inf_sup_left_addSubsemigroup_iff (X : Type u) :
    (∀ S T U : AddSubsemigroup (FreeAddMagma X), S ⊓ (T ⊔ U) = (S ⊓ T) ⊔ (S ⊓ U)) ↔
      IsEmpty X := by
  refine ⟨fun hdist ↦ ?_, fun hemp ↦ ?_⟩
  · by_contra hne
    rw [not_isEmpty_iff] at hne
    exact not_forall_inf_sup_left_addSubsemigroup X hdist
  · have hm : IsEmpty (FreeAddMagma X) := isEmpty_freeAddMagma_of_isEmpty X
    have hsub : Subsingleton (AddSubsemigroup (FreeAddMagma X)) :=
      ⟨fun _ _ ↦ SetLike.ext fun x ↦ IsEmpty.elim hm x⟩
    exact fun _ _ _ ↦ Subsingleton.elim _ _

end FreeAddMagma

end Papers.arxiv_2407_17692
