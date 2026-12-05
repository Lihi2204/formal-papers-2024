module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_12860.Orthogoval

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.Projectivization.Subspace

/-!
# Higher-Dimensional Generalizations: Hyperplanes, General Linear Position, Arcs, and Askewness

Section 5 generalizations of orthogovality for Mark Saaltink,
*Mutually orthogoval projective and affine spaces* (`arXiv:2403.12860v1`), building on
`Papers.«arxiv-2403.12860».Orthogoval` under standard Lean axioms.

## Main declarations

- `AffineSpaceOn.IsHyperplaneOrthogoval`, `AffineSpaceOn.exists_mem_subspaces_ofEquiv_subset_iff`,
  `AffineSpaceOn.InGeneralLinearPosition`, `AffineSpaceOn.inGeneralLinearPosition_ofEquiv_iff`,
  `AffineSpaceOn.IsArc`, `AffineSpaceOn.isArc_ofEquiv_iff`, `AffineSpaceOn.IsAskew`,
  `AffineSpaceOn.IsHalfDimOrthogoval`, `AffineSpaceOn.isHalfDimOrthogoval_one_iff`.
- `ProjectiveSpaceOn.IsHyperplaneOrthogoval`,
  `ProjectiveSpaceOn.exists_mem_flatsOfRank_ofEquiv_subset_iff`,
  `ProjectiveSpaceOn.InGeneralLinearPosition`,
  `ProjectiveSpaceOn.inGeneralLinearPosition_ofEquiv_iff`,
  `ProjectiveSpaceOn.inGeneralLinearPosition_iff_subspaces`,
  `ProjectiveSpaceOn.inGeneralLinearPosition_ofLinearEquiv_iff_inGeneralPosition`,
  `ProjectiveSpaceOn.IsArc`, `ProjectiveSpaceOn.isArc_ofEquiv_iff`, `ProjectiveSpaceOn.IsAskew`,
  `ProjectiveSpaceOn.IsHalfDimOrthogoval`, `ProjectiveSpaceOn.isHalfDimOrthogoval_one_iff`.

## Source correspondence

- `higher-dimensions.tex`:
  - Section 1 (`\label{def:askew}`) and Section 5 (`\label{sec:other-gen}`, `\label{sec:askew}`).

-/

@[expose] public section

namespace Papers.arxiv_2403_12860

open scoped Affine LinearAlgebra.Projectivization

/-! ### Private Helpers -/

private lemma finite_and_ncard_image_inter_iff {X Y : Type*} (f : X ≃ Y)
    (A B : Set X) (k : ℕ) :
    ((f '' A ∩ f '' B).Finite ∧ (f '' A ∩ f '' B).ncard ≤ k) ↔
      ((A ∩ B).Finite ∧ (A ∩ B).ncard ≤ k) := by
  rw [← Set.image_inter f.injective, Set.finite_image_iff f.injective.injOn,
    Set.ncard_image_of_injective _ f.injective]

private lemma forall_image_inter_iff {X Y : Type*} (f : X ≃ Y)
    (L₁ L₂ : Set (Set X)) (k : ℕ) :
    (∀ u₁ ∈ (Set.image f) '' L₁, ∀ u₂ ∈ (Set.image f) '' L₂,
        (u₁ ∩ u₂).Finite ∧ (u₁ ∩ u₂).ncard ≤ k) ↔
      (∀ l₁ ∈ L₁, ∀ l₂ ∈ L₂, (l₁ ∩ l₂).Finite ∧ (l₁ ∩ l₂).ncard ≤ k) := by
  refine ⟨fun h l₁ hl₁ l₂ hl₂ ↦ (finite_and_ncard_image_inter_iff f l₁ l₂ k).mp
    (h (f '' l₁) ⟨l₁, hl₁, rfl⟩ (f '' l₂) ⟨l₂, hl₂, rfl⟩), ?_⟩
  rintro h _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩
  exact (finite_and_ncard_image_inter_iff f l₁ l₂ k).mpr (h l₁ hl₁ l₂ hl₂)

private lemma exists_image_superset_iff {X Y : Type*} (f : X ≃ Y) (L : Set (Set X)) (T : Set X) :
    (∃ U ∈ (Set.image f) '' L, f '' T ⊆ U) ↔ ∃ U ∈ L, T ⊆ U :=
  ⟨by rintro ⟨_, ⟨U, hU, rfl⟩, hTU⟩; exact ⟨U, hU, (Set.image_subset_image_iff f.injective).mp hTU⟩,
   by rintro ⟨U, hU, hTU⟩; exact ⟨f '' U, ⟨U, hU, rfl⟩, Set.image_mono hTU⟩⟩

private lemma exists_submodule_ge_finrank {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Submodule K V) {r : ℕ} (hW : Module.finrank K W ≤ r) (hr : r ≤ Module.finrank K V) :
    ∃ E : Submodule K V, W ≤ E ∧ Module.finrank K E = r := by
  have hleV : Module.finrank K W ≤ Module.finrank K V := Submodule.finrank_le W
  obtain ⟨E, hEdim, hEW⟩ := Submodule.exists_finrank_eq_add_and_inf_eq W W le_rfl
    (d := r - Module.finrank K W) (by omega)
  exact ⟨E, inf_eq_right.mp hEW, by omega⟩

/-! ### 1. Affine Higher-Dimensional Generalizations -/

namespace AffineSpaceOn

section Generalizations

variable {K : Type*} [DivisionRing K] {d : ℕ} {X Y : Type*}

/-- Two $d$-dimensional affine spaces `S₁, S₂` on `X` are *hyperplane-orthogoval* if each line of
one space intersects each hyperplane of the other in a finite set of at most `d` points. -/
def IsHyperplaneOrthogoval (S₁ S₂ : AffineSpaceOn K d X) : Prop :=
  (∀ l ∈ S₁.lines, ∀ H ∈ S₂.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d) ∧
    (∀ l ∈ S₂.lines, ∀ H ∈ S₁.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d)

lemma isHyperplaneOrthogoval_def (S₁ S₂ : AffineSpaceOn K d X) :
    S₁.IsHyperplaneOrthogoval S₂ =
      ((∀ l ∈ S₁.lines, ∀ H ∈ S₂.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d) ∧
        (∀ l ∈ S₂.lines, ∀ H ∈ S₁.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d)) := rfl

@[grind =] lemma isHyperplaneOrthogoval_iff {S₁ S₂ : AffineSpaceOn K d X} :
    S₁.IsHyperplaneOrthogoval S₂ ↔
      (∀ l ∈ S₁.lines, ∀ H ∈ S₂.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d) ∧
        (∀ l ∈ S₂.lines, ∀ H ∈ S₁.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d) := Iff.rfl

lemma isHyperplaneOrthogoval_iff_of_finite [Finite X] {S₁ S₂ : AffineSpaceOn K d X} :
    S₁.IsHyperplaneOrthogoval S₂ ↔
      (∀ l ∈ S₁.lines, ∀ H ∈ S₂.hyperplanes, (l ∩ H).ncard ≤ d) ∧
        (∀ l ∈ S₂.lines, ∀ H ∈ S₁.hyperplanes, (l ∩ H).ncard ≤ d) :=
  and_congr
    (forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ and_iff_right (Set.toFinite _))
    (forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ and_iff_right (Set.toFinite _))

theorem IsHyperplaneOrthogoval.symm {S₁ S₂ : AffineSpaceOn K d X}
    (h : S₁.IsHyperplaneOrthogoval S₂) : S₂.IsHyperplaneOrthogoval S₁ := ⟨h.2, h.1⟩

theorem isHyperplaneOrthogoval_comm {S₁ S₂ : AffineSpaceOn K d X} :
    S₁.IsHyperplaneOrthogoval S₂ ↔ S₂.IsHyperplaneOrthogoval S₁ :=
  ⟨IsHyperplaneOrthogoval.symm, IsHyperplaneOrthogoval.symm⟩

@[simp] theorem isHyperplaneOrthogoval_map_iff (f : X ≃ Y) {S₁ S₂ : AffineSpaceOn K d X} :
    (S₁.map f).IsHyperplaneOrthogoval (S₂.map f) ↔ S₁.IsHyperplaneOrthogoval S₂ := by
  rw [isHyperplaneOrthogoval_iff, isHyperplaneOrthogoval_iff, lines_map, lines_map,
    hyperplanes_map, hyperplanes_map]
  exact and_congr (forall_image_inter_iff f S₁.lines S₂.hyperplanes d)
    (forall_image_inter_iff f S₂.lines S₁.hyperplanes d)

@[simp] theorem isHyperplaneOrthogoval_smul_iff (f : Equiv.Perm X) {S₁ S₂ : AffineSpaceOn K d X} :
    (f • S₁).IsHyperplaneOrthogoval (f • S₂) ↔ S₁.IsHyperplaneOrthogoval S₂ :=
  isHyperplaneOrthogoval_map_iff f

/-- Containment in a $j$-dimensional affine flat of `ofEquiv K d e` iff the `affineSpan` direction
has `finrank ≤ j`. -/
theorem exists_mem_subspaces_ofEquiv_subset_iff (e : (Fin d → K) ≃ X) {T : Set X}
    (hTne : T.Nonempty) {j : ℕ} (hj : j ≤ d) :
    (∃ U ∈ (ofEquiv K d e).subspaces j, T ⊆ U) ↔
      Module.finrank K (affineSpan K (e.symm '' T)).direction ≤ j := by
  constructor
  · rintro ⟨_, ⟨_, ⟨W, -, hWdim, rfl⟩, rfl⟩, hTU⟩
    have hsub : e.symm '' T ⊆ (W : Set (Fin d → K)) := by
      rintro _ ⟨x, hxT, rfl⟩
      obtain ⟨y, hyW, hyx⟩ := hTU hxT
      have hye : y = e.symm x := by simpa using congrArg e.symm hyx
      exact hye ▸ hyW
    exact hWdim ▸ Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_le.mpr hsub))
  · intro hle
    let W₀ := affineSpan K (e.symm '' T); obtain ⟨x₀, hx₀⟩ := hTne
    have hp₀ : e.symm x₀ ∈ W₀ := subset_affineSpan K _ ⟨x₀, hx₀, rfl⟩
    obtain ⟨E, hW₀E, hEdim⟩ := exists_submodule_ge_finrank W₀.direction hle
      (by simpa [Module.finrank_fin_fun] using hj)
    let W : AffineSubspace K (Fin d → K) := AffineSubspace.mk' (e.symm x₀) E
    have hW₀W : W₀ ≤ W := affineSpan_le.mpr <| by
      rintro _ ⟨x, hxT, rfl⟩; rw [SetLike.mem_coe, AffineSubspace.mem_mk']
      exact hW₀E (AffineSubspace.vsub_mem_direction (subset_affineSpan K _ ⟨x, hxT, rfl⟩) hp₀)
    exact ⟨e '' (W : Set (Fin d → K)), ⟨(W : Set (Fin d → K)),
      ⟨W, ⟨e.symm x₀, AffineSubspace.self_mem_mk' _ _⟩,
        by rw [AffineSubspace.direction_mk', hEdim], rfl⟩, rfl⟩,
      fun x hxT ↦ ⟨e.symm x, hW₀W (subset_affineSpan K _ ⟨x, hxT, rfl⟩), e.apply_symm_apply x⟩⟩

/-- A subset `A : Set X` is in *general linear position* in `S : AffineSpaceOn K d X` if every
finite nonempty subset `T ⊆ A` has affine span dimension `min (T.ncard - 1) d`. -/
def InGeneralLinearPosition (S : AffineSpaceOn K d X) (A : Set X) : Prop :=
  ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite → T.Nonempty →
    ∀ j ≤ d, (∃ U ∈ S.subspaces j, T ⊆ U) ↔ min (T.ncard - 1) d ≤ j

lemma inGeneralLinearPosition_def (S : AffineSpaceOn K d X) (A : Set X) :
    S.InGeneralLinearPosition A =
      ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite → T.Nonempty →
        ∀ j ≤ d, (∃ U ∈ S.subspaces j, T ⊆ U) ↔ min (T.ncard - 1) d ≤ j := rfl

@[grind =] lemma inGeneralLinearPosition_iff {S : AffineSpaceOn K d X} {A : Set X} :
    S.InGeneralLinearPosition A ↔
      ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite → T.Nonempty →
        ∀ j ≤ d, (∃ U ∈ S.subspaces j, T ⊆ U) ↔ min (T.ncard - 1) d ≤ j := Iff.rfl

/-- Coordinate characterization of `AffineSpaceOn.InGeneralLinearPosition` on `ofEquiv K d e`. -/
theorem inGeneralLinearPosition_ofEquiv_iff (e : (Fin d → K) ≃ X) {A : Set X} :
    (ofEquiv K d e).InGeneralLinearPosition A ↔
      ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite → T.Nonempty →
        Module.finrank K (affineSpan K (e.symm '' T)).direction = min (T.ncard - 1) d := by
  rw [inGeneralLinearPosition_iff]
  refine forall₄_congr fun T _ _ hTne ↦ ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
  · have hle_d : Module.finrank K (affineSpan K (e.symm '' T)).direction ≤ d := by
      simpa [Module.finrank_fin_fun] using
        Submodule.finrank_le (affineSpan K (e.symm '' T)).direction
    exact le_antisymm
      ((exists_mem_subspaces_ofEquiv_subset_iff e hTne (Nat.min_le_right _ _)).mp
        ((h _ (Nat.min_le_right _ _)).mpr le_rfl))
      ((h _ hle_d).mp ((exists_mem_subspaces_ofEquiv_subset_iff e hTne hle_d).mpr le_rfl))
  · rw [exists_mem_subspaces_ofEquiv_subset_iff e hTne hj, h]

@[simp] theorem inGeneralLinearPosition_map_iff (f : X ≃ Y) {S : AffineSpaceOn K d X} {A : Set X} :
    (S.map f).InGeneralLinearPosition (f '' A) ↔ S.InGeneralLinearPosition A := by
  rw [inGeneralLinearPosition_iff, inGeneralLinearPosition_iff]
  constructor
  · intro h T hTA hTfin hTne j hj
    rw [← exists_image_superset_iff f (S.subspaces j) T, ← subspaces_map,
      h (Set.image_mono hTA) (hTfin.image f) (hTne.image f) j hj,
      Set.ncard_image_of_injective _ f.injective]
  · intro h T hTA hTfin hTne j hj
    have heqT : f '' (f.symm '' T) = T := by ext y; simp
    have hsub : f.symm '' T ⊆ A := fun x ⟨y, hy, hyx⟩ ↦ by
      obtain ⟨z, hz, rfl⟩ := hTA hy; simpa [← hyx] using hz
    rw [subspaces_map, ← heqT, exists_image_superset_iff f (S.subspaces j) (f.symm '' T),
      Set.ncard_image_of_injective _ f.injective,
      h hsub (hTfin.image f.symm) (hTne.image f.symm) j hj]

@[simp] theorem inGeneralLinearPosition_smul_iff (f : Equiv.Perm X) {S : AffineSpaceOn K d X}
    {A : Set X} : (f • S).InGeneralLinearPosition (f '' A) ↔ S.InGeneralLinearPosition A :=
  inGeneralLinearPosition_map_iff f

/-- A subset `A : Set X` is an *arc* in `S : AffineSpaceOn K d X` if every subset `T ⊆ A` of
cardinality `d + 1` spans `S` (lies in no proper flat of dimension `j < d`). -/
def IsArc (S : AffineSpaceOn K d X) (A : Set X) : Prop :=
  ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite → T.ncard = d + 1 → ∀ j < d, ¬ ∃ U ∈ S.subspaces j, T ⊆ U

lemma isArc_def (S : AffineSpaceOn K d X) (A : Set X) :
    S.IsArc A =
      ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite → T.ncard = d + 1 → ∀ j < d, ¬ ∃ U ∈ S.subspaces j, T ⊆ U :=
  rfl

@[grind =] lemma isArc_iff {S : AffineSpaceOn K d X} {A : Set X} :
    S.IsArc A ↔
      ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite → T.ncard = d + 1 → ∀ j < d, ¬ ∃ U ∈ S.subspaces j, T ⊆ U :=
  Iff.rfl

/-- On `ofEquiv K d e`, `A` is an arc iff every `(d + 1)`-point subset `T ⊆ A` satisfies
`affineSpan K (e.symm '' T) = ⊤`. -/
theorem isArc_ofEquiv_iff (e : (Fin d → K) ≃ X) {A : Set X} :
    (ofEquiv K d e).IsArc A ↔
      ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite → T.ncard = d + 1 → affineSpan K (e.symm '' T) = ⊤ := by
  rw [isArc_iff]; refine forall₃_congr fun T _ _ ↦ forall_congr' fun hcard ↦ ?_
  have hTne : T.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  constructor
  · intro h
    have hle : Module.finrank K (affineSpan K (e.symm '' T)).direction ≤ d := by
      simpa [Module.finrank_fin_fun] using
        Submodule.finrank_le (affineSpan K (e.symm '' T)).direction
    have hdim : Module.finrank K (affineSpan K (e.symm '' T)).direction = d := by
      by_contra hne
      have hlt : Module.finrank K (affineSpan K (e.symm '' T)).direction < d := by omega
      exact h _ hlt ((exists_mem_subspaces_ofEquiv_subset_iff e hTne hlt.le).mpr le_rfl)
    obtain ⟨x₀, hx₀⟩ := hTne
    have hdir : (affineSpan K (e.symm '' T)).direction = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hdim, Module.finrank_fin_fun])
    exact AffineSubspace.ext_of_direction_eq
      (by rw [hdir, AffineSubspace.direction_top])
      ⟨e.symm x₀, subset_affineSpan K _ ⟨x₀, hx₀, rfl⟩, trivial⟩
  · intro htop j hj hex
    have hle := (exists_mem_subspaces_ofEquiv_subset_iff e hTne hj.le).mp hex
    rw [htop, AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun] at hle; omega

@[simp] theorem isArc_map_iff (f : X ≃ Y) {S : AffineSpaceOn K d X} {A : Set X} :
    (S.map f).IsArc (f '' A) ↔ S.IsArc A := by
  rw [isArc_iff, isArc_iff]
  constructor
  · intro h T hTA hTfin hcard j hj hex
    exact h (Set.image_mono hTA) (hTfin.image f)
      (by rwa [Set.ncard_image_of_injective _ f.injective]) j hj
      (subspaces_map f S j ▸ (exists_image_superset_iff f (S.subspaces j) T).mpr hex)
  · intro h T hTA hTfin hcard j hj hex
    have heqT : f '' (f.symm '' T) = T := by ext y; simp
    have hsub : f.symm '' T ⊆ A := fun x ⟨y, hy, hyx⟩ ↦ by
      obtain ⟨z, hz, rfl⟩ := hTA hy; simpa [← hyx] using hz
    exact h hsub (hTfin.image f.symm)
      (by rwa [Set.ncard_image_of_injective _ f.symm.injective]) j hj
      ((exists_image_superset_iff f (S.subspaces j) (f.symm '' T)).mp
        (by rwa [heqT, ← subspaces_map]))

@[simp] theorem isArc_smul_iff (f : Equiv.Perm X) {S : AffineSpaceOn K d X} {A : Set X} :
    (f • S).IsArc (f '' A) ↔ S.IsArc A := isArc_map_iff f

/-- Two $d$-dimensional affine spaces `S₁, S₂` on `X` are *askew* if the points of any line of one
space are in general linear position in the other. -/
def IsAskew (S₁ S₂ : AffineSpaceOn K d X) : Prop :=
  (∀ l ∈ S₁.lines, S₂.InGeneralLinearPosition l) ∧
    (∀ l ∈ S₂.lines, S₁.InGeneralLinearPosition l)

lemma isAskew_def (S₁ S₂ : AffineSpaceOn K d X) :
    S₁.IsAskew S₂ =
      ((∀ l ∈ S₁.lines, S₂.InGeneralLinearPosition l) ∧
        (∀ l ∈ S₂.lines, S₁.InGeneralLinearPosition l)) := rfl

@[grind =] lemma isAskew_iff {S₁ S₂ : AffineSpaceOn K d X} :
    S₁.IsAskew S₂ ↔
      (∀ l ∈ S₁.lines, S₂.InGeneralLinearPosition l) ∧
        (∀ l ∈ S₂.lines, S₁.InGeneralLinearPosition l) := Iff.rfl

theorem IsAskew.symm {S₁ S₂ : AffineSpaceOn K d X} (h : S₁.IsAskew S₂) : S₂.IsAskew S₁ :=
  ⟨h.2, h.1⟩

theorem isAskew_comm {S₁ S₂ : AffineSpaceOn K d X} : S₁.IsAskew S₂ ↔ S₂.IsAskew S₁ :=
  ⟨IsAskew.symm, IsAskew.symm⟩

@[simp] theorem isAskew_map_iff (f : X ≃ Y) {S₁ S₂ : AffineSpaceOn K d X} :
    (S₁.map f).IsAskew (S₂.map f) ↔ S₁.IsAskew S₂ := by
  have hhalf : ∀ A B : AffineSpaceOn K d X,
      (∀ l ∈ (A.map f).lines, (B.map f).InGeneralLinearPosition l) ↔
        (∀ l ∈ A.lines, B.InGeneralLinearPosition l) := fun A B ↦ by
    rw [lines_map]
    exact ⟨fun h l hl ↦ (inGeneralLinearPosition_map_iff f).mp (h (f '' l) ⟨l, hl, rfl⟩),
      by rintro h _ ⟨l, hl, rfl⟩; exact (inGeneralLinearPosition_map_iff f).mpr (h l hl)⟩
  exact and_congr (hhalf S₁ S₂) (hhalf S₂ S₁)

@[simp] theorem isAskew_smul_iff (f : Equiv.Perm X) {S₁ S₂ : AffineSpaceOn K d X} :
    (f • S₁).IsAskew (f • S₂) ↔ S₁.IsAskew S₂ := isAskew_map_iff f

/-- Two $2k$-dimensional affine spaces `S₁, S₂` on `X` are *half-dimension-orthogoval* if every
$k$-dimensional subspace of `S₁` meets every $k$-dimensional subspace of `S₂` in a finite set of
at most `k + 1` points. -/
def IsHalfDimOrthogoval {k : ℕ} (S₁ S₂ : AffineSpaceOn K (2 * k) X) : Prop :=
  ∀ U₁ ∈ S₁.subspaces k, ∀ U₂ ∈ S₂.subspaces k, (U₁ ∩ U₂).Finite ∧ (U₁ ∩ U₂).ncard ≤ k + 1

lemma isHalfDimOrthogoval_def {k : ℕ} (S₁ S₂ : AffineSpaceOn K (2 * k) X) :
    S₁.IsHalfDimOrthogoval S₂ =
      ∀ U₁ ∈ S₁.subspaces k, ∀ U₂ ∈ S₂.subspaces k, (U₁ ∩ U₂).Finite ∧ (U₁ ∩ U₂).ncard ≤ k + 1 :=
  rfl

@[grind =] lemma isHalfDimOrthogoval_iff {k : ℕ} {S₁ S₂ : AffineSpaceOn K (2 * k) X} :
    S₁.IsHalfDimOrthogoval S₂ ↔
      ∀ U₁ ∈ S₁.subspaces k, ∀ U₂ ∈ S₂.subspaces k, (U₁ ∩ U₂).Finite ∧ (U₁ ∩ U₂).ncard ≤ k + 1 :=
  Iff.rfl

lemma isHalfDimOrthogoval_iff_of_finite [Finite X] {k : ℕ} {S₁ S₂ : AffineSpaceOn K (2 * k) X} :
    S₁.IsHalfDimOrthogoval S₂ ↔
      ∀ U₁ ∈ S₁.subspaces k, ∀ U₂ ∈ S₂.subspaces k, (U₁ ∩ U₂).ncard ≤ k + 1 :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ and_iff_right (Set.toFinite _)

theorem IsHalfDimOrthogoval.symm {k : ℕ} {S₁ S₂ : AffineSpaceOn K (2 * k) X}
    (h : S₁.IsHalfDimOrthogoval S₂) : S₂.IsHalfDimOrthogoval S₁ :=
  fun U₂ hU₂ U₁ hU₁ ↦ by rw [Set.inter_comm]; exact h U₁ hU₁ U₂ hU₂

theorem isHalfDimOrthogoval_comm {k : ℕ} {S₁ S₂ : AffineSpaceOn K (2 * k) X} :
    S₁.IsHalfDimOrthogoval S₂ ↔ S₂.IsHalfDimOrthogoval S₁ :=
  ⟨IsHalfDimOrthogoval.symm, IsHalfDimOrthogoval.symm⟩

@[simp] theorem isHalfDimOrthogoval_map_iff (f : X ≃ Y) {k : ℕ}
    {S₁ S₂ : AffineSpaceOn K (2 * k) X} :
    (S₁.map f).IsHalfDimOrthogoval (S₂.map f) ↔ S₁.IsHalfDimOrthogoval S₂ := by
  rw [isHalfDimOrthogoval_iff, isHalfDimOrthogoval_iff, subspaces_map, subspaces_map]
  exact forall_image_inter_iff f (S₁.subspaces k) (S₂.subspaces k) (k + 1)

@[simp] theorem isHalfDimOrthogoval_smul_iff (f : Equiv.Perm X) {k : ℕ}
    {S₁ S₂ : AffineSpaceOn K (2 * k) X} :
    (f • S₁).IsHalfDimOrthogoval (f • S₂) ↔ S₁.IsHalfDimOrthogoval S₂ :=
  isHalfDimOrthogoval_map_iff f

/-- For $k = 1$, half-dimension-orthogovality of $2$-dimensional affine spaces coincides with
orthogovality. -/
theorem isHalfDimOrthogoval_one_iff {S₁ S₂ : AffineSpaceOn K (2 * 1) X} :
    S₁.IsHalfDimOrthogoval (k := 1) S₂ ↔ S₁.IsOrthogoval S₂ := by
  simp only [isHalfDimOrthogoval_iff, isOrthogoval_iff_isKOrthogoval_two, isKOrthogoval_iff,
    lines_def]

end Generalizations

end AffineSpaceOn

/-! ### 2. Projective Higher-Dimensional Generalizations -/

namespace ProjectiveSpaceOn

section Generalizations

variable {K : Type*} [DivisionRing K] {d : ℕ} {X Y : Type*}

/-- Two $d$-dimensional projective spaces `S₁, S₂` on `X` are *hyperplane-orthogoval* if each line
of one space intersects each hyperplane of the other in a finite set of at most `d` points. -/
def IsHyperplaneOrthogoval (S₁ S₂ : ProjectiveSpaceOn K d X) : Prop :=
  (∀ l ∈ S₁.lines, ∀ H ∈ S₂.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d) ∧
    (∀ l ∈ S₂.lines, ∀ H ∈ S₁.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d)

lemma isHyperplaneOrthogoval_def (S₁ S₂ : ProjectiveSpaceOn K d X) :
    S₁.IsHyperplaneOrthogoval S₂ =
      ((∀ l ∈ S₁.lines, ∀ H ∈ S₂.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d) ∧
        (∀ l ∈ S₂.lines, ∀ H ∈ S₁.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d)) := rfl

@[grind =] lemma isHyperplaneOrthogoval_iff {S₁ S₂ : ProjectiveSpaceOn K d X} :
    S₁.IsHyperplaneOrthogoval S₂ ↔
      (∀ l ∈ S₁.lines, ∀ H ∈ S₂.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d) ∧
        (∀ l ∈ S₂.lines, ∀ H ∈ S₁.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d) := Iff.rfl

lemma isHyperplaneOrthogoval_iff_of_finite [Finite X] {S₁ S₂ : ProjectiveSpaceOn K d X} :
    S₁.IsHyperplaneOrthogoval S₂ ↔
      (∀ l ∈ S₁.lines, ∀ H ∈ S₂.hyperplanes, (l ∩ H).ncard ≤ d) ∧
        (∀ l ∈ S₂.lines, ∀ H ∈ S₁.hyperplanes, (l ∩ H).ncard ≤ d) :=
  and_congr
    (forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ and_iff_right (Set.toFinite _))
    (forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ and_iff_right (Set.toFinite _))

theorem IsHyperplaneOrthogoval.symm {S₁ S₂ : ProjectiveSpaceOn K d X}
    (h : S₁.IsHyperplaneOrthogoval S₂) : S₂.IsHyperplaneOrthogoval S₁ := ⟨h.2, h.1⟩

theorem isHyperplaneOrthogoval_comm {S₁ S₂ : ProjectiveSpaceOn K d X} :
    S₁.IsHyperplaneOrthogoval S₂ ↔ S₂.IsHyperplaneOrthogoval S₁ :=
  ⟨IsHyperplaneOrthogoval.symm, IsHyperplaneOrthogoval.symm⟩

@[simp] theorem isHyperplaneOrthogoval_map_iff (f : X ≃ Y) {S₁ S₂ : ProjectiveSpaceOn K d X} :
    (S₁.map f).IsHyperplaneOrthogoval (S₂.map f) ↔ S₁.IsHyperplaneOrthogoval S₂ := by
  rw [isHyperplaneOrthogoval_iff, isHyperplaneOrthogoval_iff, lines_map, lines_map,
    hyperplanes_map, hyperplanes_map]
  exact and_congr (forall_image_inter_iff f S₁.lines S₂.hyperplanes d)
    (forall_image_inter_iff f S₂.lines S₁.hyperplanes d)

@[simp] theorem isHyperplaneOrthogoval_smul_iff (f : Equiv.Perm X)
    {S₁ S₂ : ProjectiveSpaceOn K d X} :
    (f • S₁).IsHyperplaneOrthogoval (f • S₂) ↔ S₁.IsHyperplaneOrthogoval S₂ :=
  isHyperplaneOrthogoval_map_iff f

/-- Containment in a rank-$r$ projective flat of `ofEquiv K d e` iff the projective span submodule
has `finrank ≤ r`. -/
theorem exists_mem_flatsOfRank_ofEquiv_subset_iff (e : ℙ K (Fin (d + 1) → K) ≃ X) {T : Set X}
    {r : ℕ} (hr : r ≤ d + 1) :
    (∃ U ∈ (ofEquiv K d e).flatsOfRank r, T ⊆ U) ↔
      Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule ≤ r := by
  constructor
  · rintro ⟨_, ⟨_, ⟨W, hWdim, rfl⟩, rfl⟩, hTU⟩
    have hsub : e.symm '' T ⊆ (W : Set (ℙ K (Fin (d + 1) → K))) := by
      rintro _ ⟨x, hxT, rfl⟩
      obtain ⟨y, hyW, hyx⟩ := hTU hxT
      have hye : y = e.symm x := by simpa using congrArg e.symm hyx
      exact hye ▸ hyW
    exact hWdim ▸ Submodule.finrank_mono
      (Projectivization.Subspace.submodule.monotone
        (Projectivization.Subspace.span_le_subspace_iff.mpr hsub))
  · intro hle
    let W₀ := Projectivization.Subspace.span (e.symm '' T)
    obtain ⟨E, hW₀E, hEdim⟩ := exists_submodule_ge_finrank W₀.submodule hle
      (by simpa [Module.finrank_fin_fun] using hr)
    let W : Projectivization.Subspace K (Fin (d + 1) → K) := E.projectivization
    have hW₀W : W₀ ≤ W := Projectivization.Subspace.submodule.le_symm_apply.mpr hW₀E
    exact ⟨e '' (W : Set _), ⟨(W : Set _),
      ⟨W, by rw [Projectivization.Subspace.submodule.apply_symm_apply, hEdim], rfl⟩, rfl⟩,
      fun x hxT ↦ ⟨e.symm x, hW₀W (Projectivization.Subspace.subset_span _ ⟨x, hxT, rfl⟩),
        e.apply_symm_apply x⟩⟩

/-- A subset `A : Set X` is in *general linear position* in `S : ProjectiveSpaceOn K d X` if every
finite subset `T ⊆ A` spans a projective flat of vector-space rank `min T.ncard (d + 1)`. -/
def InGeneralLinearPosition (S : ProjectiveSpaceOn K d X) (A : Set X) : Prop :=
  ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite →
    ∀ r ≤ d + 1, (∃ U ∈ S.flatsOfRank r, T ⊆ U) ↔ min T.ncard (d + 1) ≤ r

lemma inGeneralLinearPosition_def (S : ProjectiveSpaceOn K d X) (A : Set X) :
    S.InGeneralLinearPosition A =
      ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite →
        ∀ r ≤ d + 1, (∃ U ∈ S.flatsOfRank r, T ⊆ U) ↔ min T.ncard (d + 1) ≤ r := rfl

@[grind =] lemma inGeneralLinearPosition_iff {S : ProjectiveSpaceOn K d X} {A : Set X} :
    S.InGeneralLinearPosition A ↔
      ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite →
        ∀ r ≤ d + 1, (∃ U ∈ S.flatsOfRank r, T ⊆ U) ↔ min T.ncard (d + 1) ≤ r := Iff.rfl

/-- Coordinate characterization of `ProjectiveSpaceOn.InGeneralLinearPosition` on
`ofEquiv K d e`. -/
theorem inGeneralLinearPosition_ofEquiv_iff (e : ℙ K (Fin (d + 1) → K) ≃ X) {A : Set X} :
    (ofEquiv K d e).InGeneralLinearPosition A ↔
      ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite →
        Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule =
          min T.ncard (d + 1) := by
  rw [inGeneralLinearPosition_iff]
  refine forall₃_congr fun T _ _ ↦ ⟨fun h ↦ ?_, fun h r hr ↦ ?_⟩
  · have hle_d : Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule ≤
        d + 1 := by
      simpa [Module.finrank_fin_fun] using
        Submodule.finrank_le (Projectivization.Subspace.span (e.symm '' T)).submodule
    exact le_antisymm
      ((exists_mem_flatsOfRank_ofEquiv_subset_iff e (Nat.min_le_right _ _)).mp
        ((h _ (Nat.min_le_right _ _)).mpr le_rfl))
      ((h _ hle_d).mp ((exists_mem_flatsOfRank_ofEquiv_subset_iff e hle_d).mpr le_rfl))
  · rw [exists_mem_flatsOfRank_ofEquiv_subset_iff e hr, h]

/-- Geometric-dimension characterization of `ProjectiveSpaceOn.InGeneralLinearPosition` via
`S.subspaces`. -/
theorem inGeneralLinearPosition_iff_subspaces {S : ProjectiveSpaceOn K d X} {A : Set X} :
    S.InGeneralLinearPosition A ↔
      ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite → T.Nonempty →
        ∀ j ≤ d, (∃ U ∈ S.subspaces j, T ⊆ U) ↔ min (T.ncard - 1) d ≤ j := by
  obtain ⟨e, rfl⟩ := S.exists_equiv; rw [inGeneralLinearPosition_ofEquiv_iff]
  constructor
  · intro h T hTA hTfin hTne j hj
    have hpos : 1 ≤ T.ncard := (Set.ncard_pos hTfin).mpr hTne
    rw [subspaces_def, exists_mem_flatsOfRank_ofEquiv_subset_iff e (Nat.add_le_add_right hj 1),
      h hTA hTfin]; omega
  · intro h T hTA hTfin
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp
    · have hpos : 1 ≤ T.ncard := (Set.ncard_pos hTfin).mpr hTne
      have hspan_pos :
          1 ≤ Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule := by
        obtain ⟨x₀, hx₀⟩ := hTne
        have hsub : (e.symm x₀).submodule ≤
            (Projectivization.Subspace.span (e.symm '' T)).submodule :=
          (Submodule.mem_projectivization_iff_submodule_le _ _).mp <| by
            rw [Submodule.projectivization, Projectivization.Subspace.submodule.symm_apply_apply]
            exact Projectivization.Subspace.subset_span _ ⟨x₀, hx₀, rfl⟩
        simpa [Projectivization.finrank_submodule] using Submodule.finrank_mono hsub
      have hspan_le :
          Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule ≤ d + 1 := by
        simpa [Module.finrank_fin_fun] using
          Submodule.finrank_le (Projectivization.Subspace.span (e.symm '' T)).submodule
      have h1 := (h hTA hTfin hTne (min (T.ncard - 1) d) (Nat.min_le_right _ _)).mpr le_rfl
      rw [subspaces_def, exists_mem_flatsOfRank_ofEquiv_subset_iff e
        (Nat.add_le_add_right (Nat.min_le_right _ _) 1)] at h1
      set rk := Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule
      have h2 := (h hTA hTfin hTne (rk - 1) (by omega)).mp <| by
        rw [subspaces_def, Nat.sub_add_cancel hspan_pos,
          exists_mem_flatsOfRank_ofEquiv_subset_iff e hspan_le]
      omega

/-- Coordinate-free characterization of `InGeneralLinearPosition` on `ofLinearEquiv eV eX` via
`Projectivization.InGeneralPosition (d + 1)`. -/
theorem inGeneralLinearPosition_ofLinearEquiv_iff_inGeneralPosition
    {V : Type*} [AddCommGroup V] [Module K V]
    (eV : (Fin (d + 1) → K) ≃ₗ[K] V) (eX : ℙ K V ≃ X) {A : Set X} :
    (ofLinearEquiv eV eX).InGeneralLinearPosition A ↔
      Projectivization.InGeneralPosition (d + 1) (fun x : A ↦ eX.symm x.1) := by
  have : FiniteDimensional K V := Module.Finite.equiv eV
  rw [ofLinearEquiv_def, inGeneralLinearPosition_ofEquiv_iff,
    Projectivization.inGeneralPosition_iff]
  constructor
  · intro h s hs; classical
    let T : Set X := ((s : Set A).image Subtype.val)
    have hTA : T ⊆ A := by rintro _ ⟨a, -, rfl⟩; exact a.2
    have hTfin : T.Finite := s.finite_toSet.image Subtype.val
    have hTcard : T.ncard = s.card := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    let φ := ((Projectivization.mapEquiv eV).trans eX).symm
    have hdim : Module.finrank K (Projectivization.Subspace.span (φ '' T)).submodule = s.card :=
      (h hTA hTfin).trans (by rw [← hTcard]; exact Nat.min_eq_left (hTcard.symm ▸ hs))
    let g : s → ℙ K (Fin (d + 1) → K) := fun i ↦ φ i.1.1
    have hrange : Set.range (fun i : s ↦ (g i).rep) = Projectivization.rep '' (φ '' T) := by
      ext v; simp only [Set.mem_range, Set.mem_image, T, g]
      constructor
      · rintro ⟨⟨a, ha⟩, rfl⟩
        exact ⟨φ a.1, ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩
    have hrep_dim : (Set.range (fun i : s ↦ (g i).rep)).finrank K = s.card := by
      rw [Set.finrank, hrange, ← Projectivization.Subspace.submodule_span_eq_span_rep]; exact hdim
    have hli : LinearIndependent K (fun i : s ↦ (g i).rep) :=
      linearIndependent_iff_card_eq_finrank_span.mpr (by simpa using hrep_dim.symm)
    convert (Projectivization.independent_iff.mpr hli).map eV.toLinearMap eV.injective using 1
    ext i; exact ((Projectivization.mapEquiv eV).apply_symm_apply (eX.symm i.1.1)).symm
  · intro h T hTA hTfin
    let φ := ((Projectivization.mapEquiv eV).trans eX).symm
    have hupper :
        Module.finrank K (Projectivization.Subspace.span (φ '' T)).submodule ≤
          min T.ncard (d + 1) := by
      refine le_min ?_ (by simpa [Module.finrank_fin_fun] using
        Submodule.finrank_le (Projectivization.Subspace.span (φ '' T)).submodule)
      rw [Projectivization.Subspace.submodule_span_eq_span_rep]
      exact (finrank_span_le_ncard _ ((hTfin.image φ).image _)).trans
        ((Set.ncard_image_le (hTfin.image φ)).trans (Set.ncard_image_le hTfin))
    refine le_antisymm hupper ?_
    obtain ⟨T₀, hT₀T, hT₀card⟩ := Set.exists_subset_card_eq (Nat.min_le_left T.ncard (d + 1))
    have hT₀fin : T₀.Finite := hTfin.subset hT₀T; classical
    let s : Finset A := (hT₀fin.preimage Subtype.val_injective.injOn).toFinset
    have hs_img : ((s : Set A).image Subtype.val) = T₀ := by
      ext x; simp only [s, Set.Finite.coe_toFinset, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, hTA (hT₀T hx)⟩, hx, rfl⟩⟩
    have hs_card : s.card = min T.ncard (d + 1) := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective,
        hs_img, hT₀card]
    have hind : Projectivization.Independent (fun i : s ↦ φ i.1.1) :=
      (h s (hs_card ▸ Nat.min_le_right _ _)).map eV.symm.toLinearMap eV.symm.injective
    have hli : LinearIndependent K (fun i : s ↦ (φ i.1.1).rep) :=
      Projectivization.independent_iff.mp hind
    have hspan_s :
        Module.finrank K (Submodule.span K (Set.range fun i : s ↦ (φ i.1.1).rep)) = s.card := by
      have hcard := finrank_span_eq_card hli
      simpa using hcard
    have hsub_span :
        Submodule.span K (Set.range fun i : s ↦ (φ i.1.1).rep) ≤
          (Projectivization.Subspace.span (φ '' T)).submodule := by
      rw [Projectivization.Subspace.submodule_span_eq_span_rep]
      refine Submodule.span_mono ?_; rintro _ ⟨i, rfl⟩
      refine ⟨φ i.1.1, ⟨i.1.1, hT₀T ?_, rfl⟩, rfl⟩
      rw [← hs_img]; exact ⟨i.1, i.2, rfl⟩
    calc min T.ncard (d + 1)
      _ = s.card := hs_card.symm
      _ = Module.finrank K (Submodule.span K (Set.range fun i : s ↦ (φ i.1.1).rep)) :=
          hspan_s.symm
      _ ≤ Module.finrank K (Projectivization.Subspace.span (φ '' T)).submodule :=
        Submodule.finrank_mono hsub_span

@[simp] theorem inGeneralLinearPosition_map_iff (f : X ≃ Y) {S : ProjectiveSpaceOn K d X}
    {A : Set X} : (S.map f).InGeneralLinearPosition (f '' A) ↔ S.InGeneralLinearPosition A := by
  rw [inGeneralLinearPosition_iff, inGeneralLinearPosition_iff]
  constructor
  · intro h T hTA hTfin r hr
    rw [← exists_image_superset_iff f (S.flatsOfRank r) T, ← flatsOfRank_map,
      h (Set.image_mono hTA) (hTfin.image f) r hr, Set.ncard_image_of_injective _ f.injective]
  · intro h T hTA hTfin r hr
    have heqT : f '' (f.symm '' T) = T := by ext y; simp
    have hsub : f.symm '' T ⊆ A := fun x ⟨y, hy, hyx⟩ ↦ by
      obtain ⟨z, hz, rfl⟩ := hTA hy; simpa [← hyx] using hz
    rw [flatsOfRank_map, ← heqT, exists_image_superset_iff f (S.flatsOfRank r) (f.symm '' T),
      Set.ncard_image_of_injective _ f.injective, h hsub (hTfin.image f.symm) r hr]

@[simp] theorem inGeneralLinearPosition_smul_iff (f : Equiv.Perm X)
    {S : ProjectiveSpaceOn K d X} {A : Set X} :
    (f • S).InGeneralLinearPosition (f '' A) ↔ S.InGeneralLinearPosition A :=
  inGeneralLinearPosition_map_iff f

/-- A subset `A : Set X` is an *arc* in `S : ProjectiveSpaceOn K d X` if every subset `T ⊆ A` of
cardinality `d + 1` spans the entire projective space `S`. -/
def IsArc (S : ProjectiveSpaceOn K d X) (A : Set X) : Prop :=
  ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite → T.ncard = d + 1 → ∀ j < d, ¬ ∃ U ∈ S.subspaces j, T ⊆ U

lemma isArc_def (S : ProjectiveSpaceOn K d X) (A : Set X) :
    S.IsArc A =
      ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite → T.ncard = d + 1 → ∀ j < d, ¬ ∃ U ∈ S.subspaces j, T ⊆ U :=
  rfl

@[grind =] lemma isArc_iff {S : ProjectiveSpaceOn K d X} {A : Set X} :
    S.IsArc A ↔
      ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite → T.ncard = d + 1 → ∀ j < d, ¬ ∃ U ∈ S.subspaces j, T ⊆ U :=
  Iff.rfl

/-- On `ofEquiv K d e`, `A` is an arc iff every `(d + 1)`-point subset `T ⊆ A` satisfies
`Projectivization.Subspace.span (e.symm '' T) = ⊤`. -/
theorem isArc_ofEquiv_iff (e : ℙ K (Fin (d + 1) → K) ≃ X) {A : Set X} :
    (ofEquiv K d e).IsArc A ↔
      ∀ ⦃T : Set X⦄, T ⊆ A → T.Finite → T.ncard = d + 1 →
        Projectivization.Subspace.span (e.symm '' T) = ⊤ := by
  rw [isArc_iff]; refine forall₃_congr fun T _ _ ↦ forall_congr' fun hcard ↦ ?_
  have hTne : T.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  constructor
  · intro h
    have hle : Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule ≤
        d + 1 := by
      simpa [Module.finrank_fin_fun] using
        Submodule.finrank_le (Projectivization.Subspace.span (e.symm '' T)).submodule
    have hpos : 1 ≤ Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule := by
      obtain ⟨x₀, hx₀⟩ := hTne
      have hsub : (e.symm x₀).submodule ≤
          (Projectivization.Subspace.span (e.symm '' T)).submodule :=
        (Submodule.mem_projectivization_iff_submodule_le _ _).mp <| by
          rw [Submodule.projectivization, Projectivization.Subspace.submodule.symm_apply_apply]
          exact Projectivization.Subspace.subset_span _ ⟨x₀, hx₀, rfl⟩
      simpa [Projectivization.finrank_submodule] using Submodule.finrank_mono hsub
    have hdim : Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule =
        d + 1 := by
      by_contra hne
      set rk := Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule
      refine h (rk - 1) (by omega) ?_
      rw [subspaces_def, Nat.sub_add_cancel hpos]
      exact (exists_mem_flatsOfRank_ofEquiv_subset_iff e hle).mpr le_rfl
    exact Projectivization.Subspace.submodule.injective
      ((Submodule.eq_top_of_finrank_eq (by rw [hdim, Module.finrank_fin_fun])).trans
        Projectivization.Subspace.submodule.map_top.symm)
  · intro htop j hj hex
    rw [subspaces_def] at hex
    have hle := (exists_mem_flatsOfRank_ofEquiv_subset_iff e (Nat.add_le_add_right hj.le 1)).mp hex
    rw [htop, Projectivization.Subspace.submodule.map_top, finrank_top,
      Module.finrank_fin_fun] at hle; omega

@[simp] theorem isArc_map_iff (f : X ≃ Y) {S : ProjectiveSpaceOn K d X} {A : Set X} :
    (S.map f).IsArc (f '' A) ↔ S.IsArc A := by
  rw [isArc_iff, isArc_iff]
  constructor
  · intro h T hTA hTfin hcard j hj hex
    exact h (Set.image_mono hTA) (hTfin.image f)
      (by rwa [Set.ncard_image_of_injective _ f.injective]) j hj
      (subspaces_map f S j ▸ (exists_image_superset_iff f (S.subspaces j) T).mpr hex)
  · intro h T hTA hTfin hcard j hj hex
    have heqT : f '' (f.symm '' T) = T := by ext y; simp
    have hsub : f.symm '' T ⊆ A := fun x ⟨y, hy, hyx⟩ ↦ by
      obtain ⟨z, hz, rfl⟩ := hTA hy; simpa [← hyx] using hz
    exact h hsub (hTfin.image f.symm)
      (by rwa [Set.ncard_image_of_injective _ f.symm.injective]) j hj
      ((exists_image_superset_iff f (S.subspaces j) (f.symm '' T)).mp
        (by rwa [heqT, ← subspaces_map]))

@[simp] theorem isArc_smul_iff (f : Equiv.Perm X) {S : ProjectiveSpaceOn K d X} {A : Set X} :
    (f • S).IsArc (f '' A) ↔ S.IsArc A := isArc_map_iff f

/-- Two $d$-dimensional projective spaces `S₁, S₂` on `X` are *askew* if the points of any line of
one space are in general linear position in the other. -/
def IsAskew (S₁ S₂ : ProjectiveSpaceOn K d X) : Prop :=
  (∀ l ∈ S₁.lines, S₂.InGeneralLinearPosition l) ∧
    (∀ l ∈ S₂.lines, S₁.InGeneralLinearPosition l)

lemma isAskew_def (S₁ S₂ : ProjectiveSpaceOn K d X) :
    S₁.IsAskew S₂ =
      ((∀ l ∈ S₁.lines, S₂.InGeneralLinearPosition l) ∧
        (∀ l ∈ S₂.lines, S₁.InGeneralLinearPosition l)) := rfl

@[grind =] lemma isAskew_iff {S₁ S₂ : ProjectiveSpaceOn K d X} :
    S₁.IsAskew S₂ ↔
      (∀ l ∈ S₁.lines, S₂.InGeneralLinearPosition l) ∧
        (∀ l ∈ S₂.lines, S₁.InGeneralLinearPosition l) := Iff.rfl

theorem IsAskew.symm {S₁ S₂ : ProjectiveSpaceOn K d X} (h : S₁.IsAskew S₂) : S₂.IsAskew S₁ :=
  ⟨h.2, h.1⟩

theorem isAskew_comm {S₁ S₂ : ProjectiveSpaceOn K d X} : S₁.IsAskew S₂ ↔ S₂.IsAskew S₁ :=
  ⟨IsAskew.symm, IsAskew.symm⟩

@[simp] theorem isAskew_map_iff (f : X ≃ Y) {S₁ S₂ : ProjectiveSpaceOn K d X} :
    (S₁.map f).IsAskew (S₂.map f) ↔ S₁.IsAskew S₂ := by
  have hhalf : ∀ A B : ProjectiveSpaceOn K d X,
      (∀ l ∈ (A.map f).lines, (B.map f).InGeneralLinearPosition l) ↔
        (∀ l ∈ A.lines, B.InGeneralLinearPosition l) := fun A B ↦ by
    rw [lines_map]
    exact ⟨fun h l hl ↦ (inGeneralLinearPosition_map_iff f).mp (h (f '' l) ⟨l, hl, rfl⟩),
      by rintro h _ ⟨l, hl, rfl⟩; exact (inGeneralLinearPosition_map_iff f).mpr (h l hl)⟩
  exact and_congr (hhalf S₁ S₂) (hhalf S₂ S₁)

@[simp] theorem isAskew_smul_iff (f : Equiv.Perm X) {S₁ S₂ : ProjectiveSpaceOn K d X} :
    (f • S₁).IsAskew (f • S₂) ↔ S₁.IsAskew S₂ := isAskew_map_iff f

/-- Two $2k$-dimensional projective spaces `S₁, S₂` on `X` are *half-dimension-orthogoval* if every
$k$-dimensional subspace of `S₁` meets every $k$-dimensional subspace of `S₂` in a finite set of
at most `k + 1` points. -/
def IsHalfDimOrthogoval {k : ℕ} (S₁ S₂ : ProjectiveSpaceOn K (2 * k) X) : Prop :=
  ∀ U₁ ∈ S₁.subspaces k, ∀ U₂ ∈ S₂.subspaces k, (U₁ ∩ U₂).Finite ∧ (U₁ ∩ U₂).ncard ≤ k + 1

lemma isHalfDimOrthogoval_def {k : ℕ} (S₁ S₂ : ProjectiveSpaceOn K (2 * k) X) :
    S₁.IsHalfDimOrthogoval S₂ =
      ∀ U₁ ∈ S₁.subspaces k, ∀ U₂ ∈ S₂.subspaces k, (U₁ ∩ U₂).Finite ∧ (U₁ ∩ U₂).ncard ≤ k + 1 :=
  rfl

@[grind =] lemma isHalfDimOrthogoval_iff {k : ℕ} {S₁ S₂ : ProjectiveSpaceOn K (2 * k) X} :
    S₁.IsHalfDimOrthogoval S₂ ↔
      ∀ U₁ ∈ S₁.subspaces k, ∀ U₂ ∈ S₂.subspaces k, (U₁ ∩ U₂).Finite ∧ (U₁ ∩ U₂).ncard ≤ k + 1 :=
  Iff.rfl

lemma isHalfDimOrthogoval_iff_of_finite [Finite X] {k : ℕ}
    {S₁ S₂ : ProjectiveSpaceOn K (2 * k) X} :
    S₁.IsHalfDimOrthogoval S₂ ↔
      ∀ U₁ ∈ S₁.subspaces k, ∀ U₂ ∈ S₂.subspaces k, (U₁ ∩ U₂).ncard ≤ k + 1 :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ and_iff_right (Set.toFinite _)

theorem IsHalfDimOrthogoval.symm {k : ℕ} {S₁ S₂ : ProjectiveSpaceOn K (2 * k) X}
    (h : S₁.IsHalfDimOrthogoval S₂) : S₂.IsHalfDimOrthogoval S₁ :=
  fun U₂ hU₂ U₁ hU₁ ↦ by rw [Set.inter_comm]; exact h U₁ hU₁ U₂ hU₂

theorem isHalfDimOrthogoval_comm {k : ℕ} {S₁ S₂ : ProjectiveSpaceOn K (2 * k) X} :
    S₁.IsHalfDimOrthogoval S₂ ↔ S₂.IsHalfDimOrthogoval S₁ :=
  ⟨IsHalfDimOrthogoval.symm, IsHalfDimOrthogoval.symm⟩

@[simp] theorem isHalfDimOrthogoval_map_iff (f : X ≃ Y) {k : ℕ}
    {S₁ S₂ : ProjectiveSpaceOn K (2 * k) X} :
    (S₁.map f).IsHalfDimOrthogoval (S₂.map f) ↔ S₁.IsHalfDimOrthogoval S₂ := by
  rw [isHalfDimOrthogoval_iff, isHalfDimOrthogoval_iff, subspaces_map, subspaces_map]
  exact forall_image_inter_iff f (S₁.subspaces k) (S₂.subspaces k) (k + 1)

@[simp] theorem isHalfDimOrthogoval_smul_iff (f : Equiv.Perm X) {k : ℕ}
    {S₁ S₂ : ProjectiveSpaceOn K (2 * k) X} :
    (f • S₁).IsHalfDimOrthogoval (f • S₂) ↔ S₁.IsHalfDimOrthogoval S₂ :=
  isHalfDimOrthogoval_map_iff f

/-- For $k = 1$, half-dimension-orthogovality of projective planes coincides with orthogovality. -/
theorem isHalfDimOrthogoval_one_iff {S₁ S₂ : ProjectiveSpaceOn K (2 * 1) X} :
    S₁.IsHalfDimOrthogoval (k := 1) S₂ ↔ S₁.IsOrthogoval S₂ := by
  simp only [isHalfDimOrthogoval_iff, isOrthogoval_iff_isKOrthogoval_two, isKOrthogoval_iff,
    lines_def]

end Generalizations

end ProjectiveSpaceOn

end Papers.arxiv_2403_12860
