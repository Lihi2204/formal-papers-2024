module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "On Widmer’s
   criteria for the Northcott property", arXiv:2401.03730, https://arxiv.org/abs/2401.03730,
   DOI: https://doi.org/10.1090/proc/16926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Real
public import Papers.arxiv_2401_03730.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Int.Basic

/-!
# Upper Bound on $\gamma'(M / K)$ in Composita of Cyclic Prime-Degree Number Fields

This module formalizes Proposition 6 and the structural Galois properties
of infinite composita of cyclic prime-degree extensions with pairwise coprime discriminants from
Section 3 of Sara Checcoli and Arno Fehm, *On Widmer's criteria for the Northcott property*,
`arXiv:2401.03730`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_03730.isGalois_iSup`,
  `Papers.arxiv_2401_03730.mul_comm_aut_iSup_of_isCyclic`,
  `Papers.arxiv_2401_03730.isGalois_of_le_iSup_of_isCyclic`,
  `Papers.arxiv_2401_03730.isGalois_extendScalars_of_le_iSup_of_isCyclic`,
  `Papers.arxiv_2401_03730.not_finiteDimensional_iSup_of_injective_finrank`: infinite abelian
  Galois properties of the compositum $L = \bigsqcup_{i \in \mathbb{N}} L_i$ and normality of all
  finite intermediate extensions $M / K$.
- `Papers.arxiv_2401_03730.finrank_sup_finset_of_coprime_discr`,
  `Papers.arxiv_2401_03730.abs_discr_sup_union_of_disjoint`,
  `Papers.arxiv_2401_03730.abs_discr_sup_finset_eq_prod`: exact degree and absolute discriminant
  formulas for finite sub-composita $L_J = \sup_{i \in J} L_i$.
- `Papers.arxiv_2401_03730.eq_sup_filter_dvd_finrank_of_le_finset_sup`,
  `Papers.arxiv_2401_03730.exists_finset_eq_sup_of_le_iSup`: classification of all number fields
  $N \subseteq L$ as sub-composita $L_{I_N}$ with $I_N = \{i \in \mathbb{N} \mid p_i \mid
  [N : \mathbb{Q}]\}$.
- `Papers.arxiv_2401_03730.exists_index_widmerGammaSub_le`,
  `Papers.arxiv_2401_03730.ofReal_widmerGammaSub_le_iSup_of_cyclic_coprime`,
  `Papers.arxiv_2401_03730.coe_widmerGammaSub_le_iSup_ereal_of_cyclic_coprime`,
  `Papers.arxiv_2401_03730.widmerGammaSub_le_ciSup_of_cyclic_coprime`,
  `Papers.arxiv_2401_03730.widmerGammaSub_le_of_forall_le_of_cyclic_coprime`: Proposition 6 in
  single-index witness, unconditional `ENNReal` (`ℝ≥0∞`), unconditional `EReal`, `BddAbove` real
  `⨆`, and uniform upper-bound forms.

## Source correspondence

- `main.tex`, Section 3:
  - Proposition 6 (`\label{main-details}`, lines 251–301):
    `ofReal_widmerGammaSub_le_iSup_of_cyclic_coprime`,
    `coe_widmerGammaSub_le_iSup_ereal_of_cyclic_coprime`,
    `widmerGammaSub_le_ciSup_of_cyclic_coprime`,
    `widmerGammaSub_le_of_forall_le_of_cyclic_coprime`.
-/

public section

namespace Papers.arxiv_2401_03730

open scoped ENNReal NumberField
open Finset IntermediateField IsDedekindDomain Module NumberField

/-! ### Directed union of finite sub-composita and infinite abelian Galois properties -/

/-- Any finite supremum of finite-dimensional intermediate fields is finite-dimensional. -/
scoped instance instFiniteDimensionalFinsetSup {ι K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] (S : Finset ι) (f : ι → IntermediateField K Ω)
    [∀ i : ι, FiniteDimensional K (f i)] :
    FiniteDimensional K ↥(S.sup f) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · rw [Finset.sup_empty]
    infer_instance
  · intro i T _ ih
    rw [Finset.sup_insert]
    exact IntermediateField.finiteDimensional_sup (f i) (T.sup f)

private lemma exists_finset_mem_sup_of_mem_iSup {Ω : Type*} [Field Ω] [CharZero Ω]
    (L_seq : ℕ → IntermediateField ℚ Ω) {x : Ω} (hx : x ∈ ⨆ i : ℕ, L_seq i) :
    ∃ S : Finset ℕ, x ∈ S.sup L_seq := by
  let U_sub : Subfield Ω :=
    { carrier := {z : Ω | ∃ S : Finset ℕ, z ∈ S.sup L_seq}
      add_mem' := by
        rintro a b ⟨S₁, ha⟩ ⟨S₂, hb⟩
        classical
        have h₁ : S₁.sup L_seq ≤ (S₁ ∪ S₂).sup L_seq := Finset.sup_mono Finset.subset_union_left
        have h₂ : S₂.sup L_seq ≤ (S₁ ∪ S₂).sup L_seq := Finset.sup_mono Finset.subset_union_right
        exact ⟨S₁ ∪ S₂, add_mem (h₁ ha) (h₂ hb)⟩
      zero_mem' := ⟨∅, zero_mem _⟩
      neg_mem' := by
        rintro a ⟨S, ha⟩
        exact ⟨S, neg_mem ha⟩
      mul_mem' := by
        rintro a b ⟨S₁, ha⟩ ⟨S₂, hb⟩
        classical
        have h₁ : S₁.sup L_seq ≤ (S₁ ∪ S₂).sup L_seq := Finset.sup_mono Finset.subset_union_left
        have h₂ : S₂.sup L_seq ≤ (S₁ ∪ S₂).sup L_seq := Finset.sup_mono Finset.subset_union_right
        exact ⟨S₁ ∪ S₂, mul_mem (h₁ ha) (h₂ hb)⟩
      one_mem' := ⟨∅, one_mem _⟩
      inv_mem' := by
        rintro a ⟨S, ha⟩
        exact ⟨S, inv_mem ha⟩ }
  let U : IntermediateField ℚ Ω := U_sub.toIntermediateField fun q ↦
    ⟨∅, ((∅ : Finset ℕ).sup L_seq).algebraMap_mem q⟩
  have hle : (⨆ i : ℕ, L_seq i) ≤ U := by
    refine iSup_le fun i z hz ↦ ⟨{i}, ?_⟩
    rwa [Finset.sup_singleton]
  exact hle hx

private lemma exists_finset_le_sup_of_le_iSup {Ω : Type*} [Field Ω] [CharZero Ω]
    (L_seq : ℕ → IntermediateField ℚ Ω) {N : IntermediateField ℚ Ω}
    (hNL : N ≤ ⨆ i : ℕ, L_seq i) [FiniteDimensional ℚ N] :
    ∃ S : Finset ℕ, N ≤ S.sup L_seq := by
  classical
  let b := Module.finBasis ℚ N
  choose S_fn hS_fn using fun k : Fin (finrank ℚ N) ↦
    exists_finset_mem_sup_of_mem_iSup L_seq (hNL (b k).2)
  let S : Finset ℕ := Finset.univ.biUnion S_fn
  refine ⟨S, fun y hy ↦ ?_⟩
  let yN : N := ⟨y, hy⟩
  have hy_repr : yN = ∑ k : Fin (finrank ℚ N), (b.repr yN k) • b k := (b.sum_repr yN).symm
  have hy_val : y = ∑ k : Fin (finrank ℚ N), algebraMap ℚ Ω (b.repr yN k) * (b k : Ω) := by
    have h1 := congrArg (Subtype.val : N → Ω) hy_repr
    simpa [Algebra.smul_def] using h1
  rw [hy_val]
  refine sum_mem fun k _ ↦ mul_mem ((S.sup L_seq).algebraMap_mem _) ?_
  have hsub : (S_fn k).sup L_seq ≤ S.sup L_seq :=
    Finset.sup_mono (Finset.subset_biUnion_of_mem S_fn (Finset.mem_univ k))
  exact hsub (hS_fn k)

private lemma isGalois_sup_finset {Ω : Type*} [Field Ω] [CharZero Ω]
    (L_seq : ℕ → IntermediateField ℚ Ω) [∀ i : ℕ, IsGalois ℚ (L_seq i)] (S : Finset ℕ) :
    IsGalois ℚ ↥(S.sup L_seq) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · rw [Finset.sup_empty]
    exact IsGalois.of_algEquiv (IntermediateField.botEquiv ℚ Ω).symm
  · intro i T _ ih
    rw [Finset.sup_insert]
    have : Normal ℚ (L_seq i) := IsGalois.to_normal
    have : Normal ℚ ↥(T.sup L_seq) := @IsGalois.to_normal _ _ _ _ _ ih
    exact IsGalois.mk

private noncomputable def autSupToPiHom {Ω : Type*} [Field Ω] [CharZero Ω]
    (L_seq : ℕ → IntermediateField ℚ Ω) [∀ i : ℕ, IsGalois ℚ (L_seq i)] (S : Finset ℕ) :
    (↥(S.sup L_seq) ≃ₐ[ℚ] ↥(S.sup L_seq)) →* ∀ i : S, ((L_seq i.1) ≃ₐ[ℚ] (L_seq i.1)) :=
  MonoidHom.pi fun i : S ↦
    have hi : L_seq i.1 ≤ S.sup L_seq := Finset.le_sup (f := L_seq) i.2
    let e : L_seq i.1 ≃ₐ[ℚ] ↥((L_seq i.1).restrict hi) := IntermediateField.restrictAlgEquiv hi
    have : Normal ℚ ↥((L_seq i.1).restrict hi) :=
      @Normal.of_algEquiv ℚ _ (L_seq i.1) _ _ ↥((L_seq i.1).restrict hi) _ _ IsGalois.to_normal e
    (AlgEquiv.autCongr e.symm).toMonoidHom.comp
      (AlgEquiv.restrictNormalHom ↥((L_seq i.1).restrict hi))

private lemma autSupToPiHom_apply_val {Ω : Type*} [Field Ω] [CharZero Ω]
    (L_seq : ℕ → IntermediateField ℚ Ω) [∀ i : ℕ, IsGalois ℚ (L_seq i)] (S : Finset ℕ)
    (σ : ↥(S.sup L_seq) ≃ₐ[ℚ] ↥(S.sup L_seq)) (i : S) (x : L_seq i.1) :
    (autSupToPiHom L_seq S σ i x : Ω) =
      (σ ⟨x.1, (Finset.le_sup (f := L_seq) i.2) x.2⟩ : Ω) := by
  have hi : L_seq i.1 ≤ S.sup L_seq := Finset.le_sup (f := L_seq) i.2
  let e : L_seq i.1 ≃ₐ[ℚ] ↥((L_seq i.1).restrict hi) := IntermediateField.restrictAlgEquiv hi
  have : Normal ℚ ↥((L_seq i.1).restrict hi) :=
    @Normal.of_algEquiv ℚ _ (L_seq i.1) _ _ ↥((L_seq i.1).restrict hi) _ _ IsGalois.to_normal e
  change (e.symm ((AlgEquiv.restrictNormalHom ↥((L_seq i.1).restrict hi) σ) (e x)) : Ω) =
    (σ ⟨x.1, hi x.2⟩ : Ω)
  have hcomm :
      ((AlgEquiv.restrictNormalHom ↥((L_seq i.1).restrict hi) σ) (e x) : ↥(S.sup L_seq)) =
        σ (e x) :=
    AlgEquiv.restrictNormal_commutes σ ↥((L_seq i.1).restrict hi) (e x)
  have he_symm : ∀ y : ↥((L_seq i.1).restrict hi), (e.symm y : Ω) = (y : Ω) := by
    intro y
    have hy : e (e.symm y) = y := e.apply_symm_apply y
    exact congrArg (fun z : ↥((L_seq i.1).restrict hi) ↦ (z : Ω)) hy
  rw [he_symm]
  exact congrArg (Subtype.val : ↥(S.sup L_seq) → Ω) hcomm

private lemma autSupToPiHom_injective {Ω : Type*} [Field Ω] [CharZero Ω]
    (L_seq : ℕ → IntermediateField ℚ Ω) [∀ i : ℕ, IsGalois ℚ (L_seq i)] (S : Finset ℕ) :
    Function.Injective (autSupToPiHom L_seq S) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  let E := S.sup L_seq
  let K_sub : Subfield E :=
    { carrier := {y : E | σ y = y}
      add_mem' := fun {a b} ha hb ↦ by change σ (a + b) = a + b; rw [map_add, ha, hb]
      zero_mem' := map_zero σ
      neg_mem' := fun {a} ha ↦ by change σ (-a) = -a; rw [map_neg, ha]
      mul_mem' := fun {a b} ha hb ↦ by change σ (a * b) = a * b; rw [map_mul, ha, hb]
      one_mem' := map_one σ
      inv_mem' := fun {a} ha ↦ by change σ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
  let K_fix : IntermediateField ℚ E := K_sub.toIntermediateField fun q ↦ σ.commutes q
  have hsup_le : E ≤ K_fix.map E.val := by
    refine Finset.sup_le fun j hj x hx ↦ ?_
    have hj_eq := congrFun hσ ⟨j, hj⟩
    have hx_eq := congrArg (fun f : L_seq j ≃ₐ[ℚ] L_seq j ↦ (f ⟨x, hx⟩ : Ω)) hj_eq
    rw [autSupToPiHom_apply_val] at hx_eq
    dsimp only [Pi.one_apply, AlgEquiv.one_apply] at hx_eq
    let y : E := ⟨x, (Finset.le_sup (f := L_seq) hj) hx⟩
    exact ⟨y, Subtype.ext hx_eq, rfl⟩
  ext y
  obtain ⟨z, hz_fix, hz_eq⟩ := hsup_le y.2
  have hyz : y = z := Subtype.ext hz_eq.symm
  rw [hyz]
  exact congrArg (Subtype.val : E → Ω) hz_fix

private lemma mul_comm_aut_sup_finset {Ω : Type*} [Field Ω] [CharZero Ω]
    (L_seq : ℕ → IntermediateField ℚ Ω) [∀ i : ℕ, IsGalois ℚ (L_seq i)]
    [∀ i : ℕ, IsCyclic ((L_seq i) ≃ₐ[ℚ] (L_seq i))] (S : Finset ℕ)
    (σ τ : ↥(S.sup L_seq) ≃ₐ[ℚ] ↥(S.sup L_seq)) :
    σ * τ = τ * σ := by
  apply autSupToPiHom_injective L_seq S
  rw [map_mul, map_mul]
  ext i x
  let _ : CommGroup ((L_seq i.1) ≃ₐ[ℚ] (L_seq i.1)) := IsCyclic.commGroup
  exact congrArg (fun f : (L_seq i.1) ≃ₐ[ℚ] (L_seq i.1) ↦ (f x : Ω))
    (mul_comm (autSupToPiHom L_seq S σ i) (autSupToPiHom L_seq S τ i))

/-- The compositum $\bigsqcup_{i \in \mathbb{N}} L_i$ of a sequence of Galois extensions
$L_i / \mathbb{Q}$ inside $\Omega$ is Galois over $\mathbb{Q}$. -/
theorem isGalois_iSup {Ω : Type*} [Field Ω] [CharZero Ω]
    (L_seq : ℕ → IntermediateField ℚ Ω) [∀ i : ℕ, IsGalois ℚ (L_seq i)] :
    IsGalois ℚ ↥(⨆ i : ℕ, L_seq i) := by
  have : ∀ i : ℕ, Normal ℚ (L_seq i) := fun _ ↦ IsGalois.to_normal
  exact IsGalois.mk

/-- When each $L_i / \mathbb{Q}$ is a cyclic Galois extension, the Galois group
$\mathrm{Gal}((\bigsqcup_{i \in \mathbb{N}} L_i) / \mathbb{Q})$ is commutative. -/
theorem mul_comm_aut_iSup_of_isCyclic {Ω : Type*} [Field Ω] [CharZero Ω]
    (L_seq : ℕ → IntermediateField ℚ Ω) [∀ i : ℕ, IsGalois ℚ (L_seq i)]
    [∀ i : ℕ, IsCyclic ((L_seq i) ≃ₐ[ℚ] (L_seq i))]
    (σ τ : ↥(⨆ i : ℕ, L_seq i) ≃ₐ[ℚ] ↥(⨆ i : ℕ, L_seq i)) :
    σ * τ = τ * σ := by
  let L := ⨆ i : ℕ, L_seq i
  ext x
  obtain ⟨S, hxS⟩ := exists_finset_mem_sup_of_mem_iSup L_seq x.2
  have hSL : S.sup L_seq ≤ L := Finset.sup_le fun i _ ↦ le_iSup L_seq i
  let E' : IntermediateField ℚ L := (S.sup L_seq).restrict hSL
  let e : ↥(S.sup L_seq) ≃ₐ[ℚ] E' := IntermediateField.restrictAlgEquiv hSL
  have hGalS : IsGalois ℚ ↥(S.sup L_seq) := isGalois_sup_finset L_seq S
  have : Normal ℚ E' := @Normal.of_algEquiv ℚ _ ↥(S.sup L_seq) _ _ E' _ _ hGalS.to_normal e
  let ρ : (L ≃ₐ[ℚ] L) →* (↥(S.sup L_seq) ≃ₐ[ℚ] ↥(S.sup L_seq)) :=
    (AlgEquiv.autCongr e.symm).toMonoidHom.comp (AlgEquiv.restrictNormalHom E')
  have hcomm_S : ρ (σ * τ) = ρ (τ * σ) := by
    rw [map_mul, map_mul]
    exact mul_comm_aut_sup_finset L_seq S (ρ σ) (ρ τ)
  let xE : E' := ⟨x, (IntermediateField.mem_restrict hSL x).mpr hxS⟩
  have hcomm_E' : AlgEquiv.restrictNormalHom E' (σ * τ) xE =
      AlgEquiv.restrictNormalHom E' (τ * σ) xE := by
    have h1 := congrArg (fun f ↦ e (f (e.symm xE))) hcomm_S
    simpa [ρ, AlgEquiv.autCongr_apply] using h1
  have hlhs : ((AlgEquiv.restrictNormalHom E' (σ * τ) xE : E') : L) = (σ * τ) x :=
    AlgEquiv.restrictNormal_commutes (σ * τ) E' xE
  have hrhs : ((AlgEquiv.restrictNormalHom E' (τ * σ) xE : E') : L) = (τ * σ) x :=
    AlgEquiv.restrictNormal_commutes (τ * σ) E' xE
  have hEqL : (σ * τ) x = (τ * σ) x := by
    have hval := congrArg (Subtype.val : E' → L) hcomm_E'
    exact hlhs.symm.trans (hval.trans hrhs)
  exact congrArg (Subtype.val : L → Ω) hEqL

/-- Every finite-dimensional subfield $M$ contained in the compositum of cyclic Galois extensions
$L_i / \mathbb{Q}$ is itself Galois over $\mathbb{Q}$. -/
theorem isGalois_of_le_iSup_of_isCyclic {Ω : Type*} [Field Ω] [CharZero Ω]
    (L_seq : ℕ → IntermediateField ℚ Ω)
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] [∀ i : ℕ, IsCyclic ((L_seq i) ≃ₐ[ℚ] (L_seq i))]
    {M : IntermediateField ℚ Ω} (hML : M ≤ ⨆ i : ℕ, L_seq i) [FiniteDimensional ℚ M] :
    IsGalois ℚ M := by
  obtain ⟨S, hMS⟩ := exists_finset_le_sup_of_le_iSup L_seq hML
  let E := S.sup L_seq
  have : IsGalois ℚ E := isGalois_sup_finset L_seq S
  let M' : IntermediateField ℚ E := M.restrict hMS
  let e : M ≃ₐ[ℚ] M' := IntermediateField.restrictAlgEquiv hMS
  have hnorm_sub : M'.fixingSubgroup.Normal :=
    ⟨fun g hg h ↦ by
      have hcomm := mul_comm_aut_sup_finset L_seq S h g
      change (h * g * h⁻¹) ∈ M'.fixingSubgroup
      rwa [hcomm, mul_assoc, mul_inv_cancel, mul_one]⟩
  have hGal_fix : IsGalois ℚ ↥(IntermediateField.fixedField M'.fixingSubgroup) :=
    IsGalois.of_fixedField_normal_subgroup M'.fixingSubgroup
  have hEq : IntermediateField.fixedField M'.fixingSubgroup = M' :=
    IntermediateField.fixedField_fixingSubgroup M'
  have hGal_M' : IsGalois ℚ M' :=
    @IsGalois.of_algEquiv ℚ _ _ _ _ _ _ _ hGal_fix (IntermediateField.equivOfEq hEq)
  exact IsGalois.of_algEquiv e.symm

/-- Any finite intermediate extension $M / K$ inside the compositum of cyclic Galois extensions
$L_i / \mathbb{Q}$ is Galois over $K$. -/
theorem isGalois_extendScalars_of_le_iSup_of_isCyclic {Ω : Type*} [Field Ω] [CharZero Ω]
    (L_seq : ℕ → IntermediateField ℚ Ω)
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] [∀ i : ℕ, IsCyclic ((L_seq i) ≃ₐ[ℚ] (L_seq i))]
    {K M : IntermediateField ℚ Ω} (hKM : K ≤ M) (hML : M ≤ ⨆ i : ℕ, L_seq i)
    [FiniteDimensional ℚ M] :
    IsGalois K ↥(IntermediateField.extendScalars hKM) := by
  have : IsGalois ℚ ↥(IntermediateField.extendScalars hKM) :=
    isGalois_of_le_iSup_of_isCyclic L_seq hML
  exact IsGalois.tower_top_of_isGalois ℚ K ↥(IntermediateField.extendScalars hKM)

/-- If the degrees $[L_i : \mathbb{Q}] = p_i$ are pairwise distinct, then the compositum
$\bigsqcup_{i \in \mathbb{N}} L_i$ is infinite-dimensional over $\mathbb{Q}$. -/
theorem not_finiteDimensional_iSup_of_injective_finrank {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) (hp_inj : Function.Injective p)
    (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i) :
    ¬ FiniteDimensional ℚ ↥(⨆ i : ℕ, L_seq i) := by
  intro hfd
  let L := ⨆ i : ℕ, L_seq i
  let d : ℕ := finrank ℚ L
  have hmaps : Set.MapsTo p (Finset.range (d + 2) : Set ℕ) (Finset.range (d + 1) : Set ℕ) := by
    intro i _
    rw [Finset.mem_coe, Finset.mem_range]
    have hi : L_seq i ≤ L := le_iSup L_seq i
    let e : L_seq i ≃ₐ[ℚ] ↥((L_seq i).restrict hi) := IntermediateField.restrictAlgEquiv hi
    have hle : p i ≤ d := by
      rw [← hdeg i, e.toLinearEquiv.finrank_eq]
      exact Submodule.finrank_le ((L_seq i).restrict hi).toSubalgebra.toSubmodule
    omega
  have hcard := Finset.card_le_card_of_injOn p hmaps hp_inj.injOn
  simp only [Finset.card_range] at hcard
  omega

/-! ### Coprime-discriminant Galois composita and finite sub-composita formulas -/

private lemma finrank_empty_sup {Ω : Type*} [Field Ω] [CharZero Ω]
    (L_seq : ℕ → IntermediateField ℚ Ω) :
    finrank ℚ ↥((∅ : Finset ℕ).sup L_seq) = 1 :=
  (IntermediateField.equivOfEq (Finset.sup_empty : (∅ : Finset ℕ).sup L_seq = ⊥)).toLinearEquiv
    |>.finrank_eq.trans
      ((IntermediateField.botEquiv ℚ Ω).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ))

private lemma coprime_discr_sup_props {Ω : Type*} [Field Ω] [CharZero Ω]
    (E₁ E₂ : IntermediateField ℚ Ω) [FiniteDimensional ℚ E₁] [FiniteDimensional ℚ E₂]
    [IsGalois ℚ E₁] (hcop : IsCoprime (discr E₁) (discr E₂)) :
    E₁.LinearDisjoint E₂ ∧
      finrank ℚ ↥(E₁ ⊔ E₂) = finrank ℚ E₁ * finrank ℚ E₂ ∧
      (discr ↥(E₁ ⊔ E₂)).natAbs =
        (discr E₁).natAbs ^ finrank ℚ E₂ * (discr E₂).natAbs ^ finrank ℚ E₁ := by
  let M : IntermediateField ℚ Ω := E₁ ⊔ E₂
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup E₁ E₂
  have h₁ : E₁ ≤ M := le_sup_left
  have h₂ : E₂ ≤ M := le_sup_right
  let E₁' : IntermediateField ℚ M := E₁.restrict h₁
  let E₂' : IntermediateField ℚ M := E₂.restrict h₂
  let e₁ : E₁ ≃ₐ[ℚ] E₁' := IntermediateField.restrictAlgEquiv h₁
  let e₂ : E₂ ≃ₐ[ℚ] E₂' := IntermediateField.restrictAlgEquiv h₂
  have : IsGalois ℚ E₁' := IsGalois.of_algEquiv e₁
  have hdiscr₁ : discr E₁' = discr E₁ := discr_eq_discr_of_algEquiv E₁' e₁.symm
  have hdiscr₂ : discr E₂' = discr E₂ := discr_eq_discr_of_algEquiv E₂' e₂.symm
  have hcop' : IsCoprime (discr E₁') (discr E₂') := by rwa [hdiscr₁, hdiscr₂]
  have hld' : E₁'.LinearDisjoint E₂' :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr M E₁' E₂' hcop'
  have hsup_top : E₁' ⊔ E₂' = ⊤ := by
    rw [eq_top_iff]
    intro m _
    have h₁' : E₁' ≤ E₁' ⊔ E₂' := le_sup_left
    have h₂' : E₂' ≤ E₁' ⊔ E₂' := le_sup_right
    have hm_le : M ≤ (E₁' ⊔ E₂').map M.val := by
      refine sup_le ?_ ?_
      · intro x hx
        exact ⟨⟨x, h₁ hx⟩, h₁' ((IntermediateField.mem_restrict h₁ ⟨x, h₁ hx⟩).mpr hx), rfl⟩
      · intro y hy
        exact ⟨⟨y, h₂ hy⟩, h₂' ((IntermediateField.mem_restrict h₂ ⟨y, h₂ hy⟩).mpr hy), rfl⟩
    obtain ⟨z, hz, hzeq⟩ := hm_le m.2
    have hmz : m = z := Subtype.ext hzeq.symm
    exact hmz ▸ hz
  have hfin : finrank ℚ M = finrank ℚ E₁ * finrank ℚ E₂ := by
    calc finrank ℚ M = finrank ℚ ↥(E₁' ⊔ E₂') := by
          rw [(IntermediateField.equivOfEq hsup_top).toLinearEquiv.finrank_eq]
          exact (IntermediateField.topEquiv (F := ℚ) (E := M)).toLinearEquiv.finrank_eq.symm
      _ = finrank ℚ E₁' * finrank ℚ E₂' := hld'.finrank_sup
      _ = finrank ℚ E₁ * finrank ℚ E₂ := by
          rw [e₁.toLinearEquiv.finrank_eq, e₂.toLinearEquiv.finrank_eq]
  have hld : E₁.LinearDisjoint E₂ := IntermediateField.LinearDisjoint.of_finrank_sup hfin
  have hdiff_cop := NumberField.isCoprime_differentIdeal_of_isCoprime_discr M hcop'
  have hnat :=
    NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow M E₁' E₂' hld' hsup_top
      hdiff_cop
  rw [hdiscr₁, hdiscr₂, ← e₁.toLinearEquiv.finrank_eq, ← e₂.toLinearEquiv.finrank_eq] at hnat
  exact ⟨hld, hfin, hnat⟩

private lemma isCoprime_of_natAbs_mul_pow {a b₁ b₂ : ℤ} {e₁ e₂ n : ℕ}
    (hn : n = b₁.natAbs ^ e₁ * b₂.natAbs ^ e₂)
    (h₁ : IsCoprime a b₁) (h₂ : IsCoprime a b₂) :
    Nat.Coprime a.natAbs n := by
  rw [hn]
  exact ((Int.isCoprime_iff_nat_coprime.mp h₁).pow_right e₁).mul_right
    ((Int.isCoprime_iff_nat_coprime.mp h₂).pow_right e₂)

private lemma sup_finset_inductive_props {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)]
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    (J : Finset ℕ) :
    finrank ℚ ↥(J.sup L_seq) = (∏ i ∈ J, p i) ∧
      (∀ k ∉ J, IsCoprime (discr (L_seq k)) (discr ↥(J.sup L_seq))) ∧
      (discr ↥(J.sup L_seq)).natAbs =
        ∏ i ∈ J, (discr (L_seq i)).natAbs ^ (∏ k ∈ J.erase i, p k) := by
  classical
  refine Finset.induction_on J ?_ ?_
  · have hfin1 : finrank ℚ ↥((∅ : Finset ℕ).sup L_seq) = 1 := finrank_empty_sup L_seq
    have hnat1 : (discr ↥((∅ : Finset ℕ).sup L_seq)).natAbs = 1 :=
      natAbs_discr_eq_one_iff_finrank_eq_one.mpr hfin1
    refine ⟨by simp [hfin1], ?_, by simp [hnat1]⟩
    intro k _
    rw [Int.isCoprime_iff_nat_coprime, hnat1]
    exact Nat.coprime_one_right _
  · intro i S hiS ih
    have : IsGalois ℚ ↥(S.sup L_seq) := isGalois_sup_finset L_seq S
    obtain ⟨hfinS, hcopS, hdiscrS⟩ := ih
    have hcop_iS : IsCoprime (discr (L_seq i)) (discr ↥(S.sup L_seq)) := hcopS i hiS
    obtain ⟨_, hfin_sup, hnat_sup⟩ := coprime_discr_sup_props (L_seq i) (S.sup L_seq) hcop_iS
    have hsup_eq : (insert i S).sup L_seq = L_seq i ⊔ S.sup L_seq := Finset.sup_insert
    have heq_fin : finrank ℚ ↥((insert i S).sup L_seq) = finrank ℚ ↥(L_seq i ⊔ S.sup L_seq) :=
      (IntermediateField.equivOfEq hsup_eq).toLinearEquiv.finrank_eq
    have heq_discr : discr ↥((insert i S).sup L_seq) = discr ↥(L_seq i ⊔ S.sup L_seq) :=
      discr_eq_discr_of_algEquiv ↥((insert i S).sup L_seq) (IntermediateField.equivOfEq hsup_eq)
    refine ⟨?_, ?_, ?_⟩
    · rw [heq_fin, hfin_sup, hdeg i, hfinS, Finset.prod_insert hiS]
    · intro k hk
      rw [Finset.mem_insert, not_or] at hk
      rw [heq_discr, Int.isCoprime_iff_nat_coprime]
      exact isCoprime_of_natAbs_mul_pow hnat_sup (hdiscr hk.1) (hcopS k hk.2)
    · rw [heq_discr, hnat_sup, hfinS, hdeg i, hdiscrS, Finset.prod_insert hiS,
        Finset.erase_insert hiS, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [← pow_mul]
      congr 1
      have hij : i ≠ j := fun h ↦ hiS (h ▸ hj)
      rw [Finset.erase_insert_of_ne hij,
        Finset.prod_insert (fun hmem ↦ hiS (Finset.mem_of_mem_erase hmem)), mul_comm]

private lemma isCoprime_discr_sup_of_disjoint {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)]
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    {J₁ J₂ : Finset ℕ} (hdisj : Disjoint J₁ J₂) :
    IsCoprime (discr ↥(J₁.sup L_seq)) (discr ↥(J₂.sup L_seq)) := by
  classical
  have hcop₂ := (sup_finset_inductive_props L_seq hdeg hdiscr J₂).2.1
  revert hdisj
  refine Finset.induction_on J₁ ?_ ?_
  · intro _
    have hnat1 : (discr ↥((∅ : Finset ℕ).sup L_seq)).natAbs = 1 :=
      natAbs_discr_eq_one_iff_finrank_eq_one.mpr (finrank_empty_sup L_seq)
    rw [Int.isCoprime_iff_nat_coprime, hnat1]
    exact Nat.coprime_one_left _
  · intro i S hiS ih hdisj
    rw [Finset.disjoint_insert_left] at hdisj
    have : IsGalois ℚ ↥(S.sup L_seq) := isGalois_sup_finset L_seq S
    have hcop_iS := (sup_finset_inductive_props L_seq hdeg hdiscr S).2.1 i hiS
    obtain ⟨_, _, hnat_sup⟩ := coprime_discr_sup_props (L_seq i) (S.sup L_seq) hcop_iS
    have heq_discr : discr ↥((insert i S).sup L_seq) = discr ↥(L_seq i ⊔ S.sup L_seq) :=
      discr_eq_discr_of_algEquiv ↥((insert i S).sup L_seq)
        (IntermediateField.equivOfEq Finset.sup_insert)
    rw [isCoprime_comm, heq_discr, Int.isCoprime_iff_nat_coprime]
    exact isCoprime_of_natAbs_mul_pow hnat_sup (hcop₂ i hdisj.1).symm (ih hdisj.2).symm

/-- For any finite index set $J$, the degree of the sub-compositum $\sup_{i \in J} L_i$ over
$\mathbb{Q}$ equals $\prod_{i \in J} p_i$. -/
theorem finrank_sup_finset_of_coprime_discr {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)]
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    (J : Finset ℕ) :
    finrank ℚ ↥(J.sup L_seq) = ∏ i ∈ J, p i :=
  (sup_finset_inductive_props L_seq hdeg hdiscr J).1

/-- For disjoint finite index sets $J_1$ and $J_2$, the absolute discriminant of the compositum
$\sup_{i \in J_1 \cup J_2} L_i$ factors as
$|\Delta_{L_{J_1}}|^{[L_{J_2}:\mathbb{Q}]} \cdot |\Delta_{L_{J_2}}|^{[L_{J_1}:\mathbb{Q}]}$. -/
theorem abs_discr_sup_union_of_disjoint {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)]
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    {J₁ J₂ : Finset ℕ} (hdisj : Disjoint J₁ J₂) :
    |(discr ↥((J₁ ∪ J₂).sup L_seq) : ℝ)| =
      |(discr ↥(J₁.sup L_seq) : ℝ)| ^ finrank ℚ ↥(J₂.sup L_seq) *
        |(discr ↥(J₂.sup L_seq) : ℝ)| ^ finrank ℚ ↥(J₁.sup L_seq) := by
  have : IsGalois ℚ ↥(J₁.sup L_seq) := isGalois_sup_finset L_seq J₁
  have hcop := isCoprime_discr_sup_of_disjoint L_seq hdeg hdiscr hdisj
  obtain ⟨_, _, hnat⟩ := coprime_discr_sup_props (J₁.sup L_seq) (J₂.sup L_seq) hcop
  have heq_discr : discr ↥((J₁ ∪ J₂).sup L_seq) = discr ↥(J₁.sup L_seq ⊔ J₂.sup L_seq) :=
    discr_eq_discr_of_algEquiv ↥((J₁ ∪ J₂).sup L_seq)
      (IntermediateField.equivOfEq Finset.sup_union)
  have habs : ∀ K : Type _, [Field K] → [NumberField K] →
      |(discr K : ℝ)| = ((discr K).natAbs : ℝ) := fun K _ _ ↦ by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [heq_discr, habs, habs, habs, hnat]
  push_cast
  rfl

/-- Explicit product formula $|\Delta_{L_J}| = \prod_{i \in J} |\Delta_{L_i}|^{\prod_{k \in J
\setminus \{i\}} p_k}$ for the absolute discriminant of a finite sub-compositum. -/
theorem abs_discr_sup_finset_eq_prod {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)]
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    (J : Finset ℕ) :
    |(discr ↥(J.sup L_seq) : ℝ)| =
      ∏ i ∈ J, |(discr (L_seq i) : ℝ)| ^ (∏ k ∈ J.erase i, p k) := by
  have hnat := (sup_finset_inductive_props L_seq hdeg hdiscr J).2.2
  have habs : ∀ K : Type _, [Field K] → [NumberField K] →
      |(discr K : ℝ)| = ((discr K).natAbs : ℝ) := fun K _ _ ↦ by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs, hnat, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_pow, habs]

/-! ### Subfield classification in $L = \bigsqcup_{i \in \mathbb{N}} L_i$ -/

private lemma dvd_prod_primes_iff_mem {p : ℕ → ℕ} (hp_prime : ∀ i : ℕ, (p i).Prime)
    (hp_inj : Function.Injective p) {J : Finset ℕ} {i : ℕ} :
    p i ∣ (∏ k ∈ J, p k) ↔ i ∈ J := by
  classical
  refine Finset.induction_on J ?_ ?_
  · simp [(hp_prime i).ne_one]
  · intro k S hkS ih
    rw [Finset.prod_insert hkS, (hp_prime i).dvd_mul, ih, Finset.mem_insert]
    refine or_congr ?_ Iff.rfl
    rw [Nat.prime_dvd_prime_iff_eq (hp_prime i) (hp_prime k)]
    exact hp_inj.eq_iff

private lemma card_subgroup_pi_prime_le {S : Finset ℕ} {p : ℕ → ℕ}
    (hp_prime : ∀ i : ℕ, (p i).Prime) (hp_inj : Function.Injective p)
    (G : S → Type*) [∀ i : S, CommGroup (G i)] [∀ i : S, Fintype (G i)]
    (hcard : ∀ i : S, Fintype.card (G i) = p i.1) :
    Nat.card (Subgroup (∀ i : S, G i)) ≤ 2 ^ S.card := by
  classical
  have hmem_iff : ∀ (H : Subgroup (∀ i : S, G i)) (g : ∀ i : S, G i),
      g ∈ H ↔ ∀ i : S, g i ≠ 1 → ∃ h ∈ H, h i ≠ 1 := by
    intro H g
    constructor
    · exact fun hg i hgi ↦ ⟨g, hg, hgi⟩
    · intro hcond
      have hg_prod : g = ∏ i : S, Pi.mulSingle i (g i) := by
        ext j
        rw [Finset.prod_apply, Finset.prod_eq_single j]
        · simp
        · intro i _ hij
          exact Pi.mulSingle_eq_of_ne hij.symm (g i)
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      rw [hg_prod]
      refine Subgroup.prod_mem H fun i _ ↦ ?_
      by_cases hgi : g i = 1
      · rw [hgi, Pi.mulSingle_one]
        exact H.one_mem
      · obtain ⟨h, hhH, hhi⟩ := hcond i hgi
        let m : ℕ := ∏ j ∈ (Finset.univ.erase i).map ⟨Subtype.val, Subtype.val_injective⟩, p j
        have hm_eq : m = ∏ j ∈ Finset.univ.erase i, p j.1 := by
          simp [m]
        have hhm_other : ∀ j : S, j ≠ i → (h ^ m) j = 1 := by
          intro j hji
          change (h j) ^ m = 1
          have hdvd : p j.1 ∣ m := by
            rw [hm_eq]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, pow_mul, ← hcard j, pow_card_eq_one, one_pow]
        have hord_hi : orderOf (h i) = p i.1 := by
          have hdvd : orderOf (h i) ∣ p i.1 := hcard i ▸ orderOf_dvd_card
          rcases (hp_prime i.1).eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
          · exact (hhi (orderOf_eq_one_iff.mp h1)).elim
          · exact hp_eq
        have hhm_self_ne : (h i) ^ m ≠ 1 := by
          intro heq1
          have hdvd_m : p i.1 ∣ m := hord_hi ▸ orderOf_dvd_iff_pow_eq_one.mpr heq1
          have hi_mem := (dvd_prod_primes_iff_mem hp_prime hp_inj).mp hdvd_m
          rw [Finset.mem_map] at hi_mem
          obtain ⟨j, hj_er, hj_eq⟩ := hi_mem
          have hij : j = i := Subtype.ext hj_eq
          exact (Finset.mem_erase.mp hj_er).1 hij
        have hord_hm : orderOf ((h i) ^ m) = p i.1 := by
          have hdvd : orderOf ((h i) ^ m) ∣ p i.1 := hcard i ▸ orderOf_dvd_card
          rcases (hp_prime i.1).eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
          · exact (hhm_self_ne (orderOf_eq_one_iff.mp h1)).elim
          · exact hp_eq
        have htop : Subgroup.zpowers ((h i) ^ m) = ⊤ := by
          apply Subgroup.eq_top_of_card_eq
          rw [Nat.card_zpowers, hord_hm, Nat.card_eq_fintype_card, hcard i]
        have hg_mem : g i ∈ Subgroup.zpowers ((h i) ^ m) := htop ▸ Subgroup.mem_top (g i)
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg_mem
        have hsingle : Pi.mulSingle i (g i) = (h ^ m) ^ k := by
          ext j
          have heval : ((h ^ m) ^ k) j = ((h ^ m) j) ^ k :=
            map_zpow (Pi.evalMonoidHom G j) (h ^ m) k
          by_cases hji : j = i
          · subst hji
            rw [Pi.mulSingle_eq_same, heval]
            exact hk.symm
          · rw [Pi.mulSingle_eq_of_ne hji, heval, hhm_other j hji, one_zpow]
        rw [hsingle]
        exact H.zpow_mem (H.pow_mem hhH m) k
  let π : Subgroup (∀ i : S, G i) → (S → Bool) := fun H i ↦ decide (∃ h ∈ H, h i ≠ 1)
  have hπ_inj : Function.Injective π := by
    intro H₁ H₂ hEq
    ext g
    rw [hmem_iff H₁ g, hmem_iff H₂ g]
    refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
    simpa [π] using congrFun hEq i
  calc Nat.card (Subgroup (∀ i : S, G i))
      ≤ Nat.card (S → Bool) := Nat.card_le_card_of_injective π hπ_inj
    _ = 2 ^ S.card := by simp [Nat.card_eq_fintype_card]

/-- Every intermediate field $N \subseteq \sup_{i \in S} L_i$ equals the sub-compositum over those
$i \in S$ for which $p_i \mid [N : \mathbb{Q}]$. -/
theorem eq_sup_filter_dvd_finrank_of_le_finset_sup {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) (hp_prime : ∀ i : ℕ, (p i).Prime)
    (hp_inj : Function.Injective p) [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)]
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] [∀ i : ℕ, IsCyclic ((L_seq i) ≃ₐ[ℚ] (L_seq i))]
    (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    {S : Finset ℕ} {N : IntermediateField ℚ Ω} (hNS : N ≤ S.sup L_seq) :
    N = (S.filter fun i ↦ p i ∣ finrank ℚ N).sup L_seq := by
  classical
  let E := S.sup L_seq
  have : IsGalois ℚ E := isGalois_sup_finset L_seq S
  let G : S → Type _ := fun i ↦ (L_seq i.1) ≃ₐ[ℚ] (L_seq i.1)
  let _ : ∀ i : S, CommGroup (G i) := fun _ ↦ IsCyclic.commGroup
  let _ : ∀ i : S, Fintype (G i) := fun i ↦ Fintype.ofFinite (G i)
  have hcardG : ∀ i : S, Fintype.card (G i) = p i.1 := by
    intro i
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ (L_seq i.1), hdeg i.1]
  have hΦ_inj : Function.Injective (autSupToPiHom L_seq S) := autSupToPiHom_injective L_seq S
  let _ : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  have hcard_dom : Fintype.card (E ≃ₐ[ℚ] E) = Fintype.card (∀ i : S, G i) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ E,
      finrank_sup_finset_of_coprime_discr L_seq hdeg hdiscr S, Fintype.card_pi]
    simp_rw [hcardG]
    exact (Finset.prod_attach S p).symm
  let eGal : (E ≃ₐ[ℚ] E) ≃* ∀ i : S, G i :=
    MulEquiv.ofBijective (autSupToPiHom L_seq S)
      ((Fintype.bijective_iff_injective_and_card (autSupToPiHom L_seq S)).mpr ⟨hΦ_inj, hcard_dom⟩)
  let eSub : IntermediateField ℚ E ≃ Subgroup (∀ i : S, G i) :=
    (IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := E)).toEquiv.trans
      (OrderDual.ofDual.trans (MulEquiv.mapSubgroup eGal).toEquiv)
  have : Finite (Subgroup (∀ i : S, G i)) := inferInstance
  have : Finite (IntermediateField ℚ E) := Finite.of_equiv _ eSub.symm
  let _ : Fintype (IntermediateField ℚ E) := Fintype.ofFinite (IntermediateField ℚ E)
  have hcard_IF_le : Fintype.card (IntermediateField ℚ E) ≤ 2 ^ S.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr eSub]
    exact card_subgroup_pi_prime_le hp_prime hp_inj G hcardG
  let ψ : {J : Finset ℕ // J ∈ S.powerset} → IntermediateField ℚ E := fun J ↦
    (J.1.sup L_seq).restrict (Finset.sup_mono (Finset.mem_powerset.mp J.2))
  have hψ_inj : Function.Injective ψ := by
    intro J₁ J₂ hEq
    have hsup_eq : J₁.1.sup L_seq = J₂.1.sup L_seq := by
      have h1 := congrArg IntermediateField.lift hEq
      simpa only [ψ, IntermediateField.lift_restrict] using h1
    have hfin_eq : (∏ k ∈ J₁.1, p k) = ∏ k ∈ J₂.1, p k := by
      rw [← finrank_sup_finset_of_coprime_discr L_seq hdeg hdiscr J₁.1,
        ← finrank_sup_finset_of_coprime_discr L_seq hdeg hdiscr J₂.1, hsup_eq]
    apply Subtype.ext
    ext i
    rw [← dvd_prod_primes_iff_mem hp_prime hp_inj, hfin_eq,
      dvd_prod_primes_iff_mem hp_prime hp_inj]
  have hcard_pow : Fintype.card {J : Finset ℕ // J ∈ S.powerset} = 2 ^ S.card := by
    rw [Fintype.card_coe, Finset.card_powerset]
  have hcard_ge : 2 ^ S.card ≤ Fintype.card (IntermediateField ℚ E) :=
    hcard_pow ▸ Fintype.card_le_of_injective ψ hψ_inj
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by omega⟩
  obtain ⟨⟨J, hJ_mem⟩, hJ_eq⟩ := hψ_bij.2 (N.restrict hNS)
  have hN_eq : N = J.sup L_seq := by
    have h1 := congrArg IntermediateField.lift hJ_eq.symm
    simpa only [ψ, IntermediateField.lift_restrict] using h1
  have hJS : J ⊆ S := Finset.mem_powerset.mp hJ_mem
  have hJ_filter : J = S.filter fun i ↦ p i ∣ finrank ℚ N := by
    ext i
    rw [Finset.mem_filter, hN_eq, finrank_sup_finset_of_coprime_discr L_seq hdeg hdiscr J,
      dvd_prod_primes_iff_mem hp_prime hp_inj]
    exact ⟨fun hiJ ↦ ⟨hJS hiJ, hiJ⟩, fun h ↦ h.2⟩
  rwa [← hJ_filter]

/-- Every finite-dimensional subfield $N \subseteq \bigsqcup_{i \in \mathbb{N}} L_i$ equals
$\sup_{i \in I} L_i$ for a unique finite set $I \subseteq \mathbb{N}$, characterized by
$i \in I \iff p_i \mid [N : \mathbb{Q}]$. -/
theorem exists_finset_eq_sup_of_le_iSup {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) (hp_prime : ∀ i : ℕ, (p i).Prime)
    (hp_inj : Function.Injective p) [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)]
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] [∀ i : ℕ, IsCyclic ((L_seq i) ≃ₐ[ℚ] (L_seq i))]
    (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    {N : IntermediateField ℚ Ω} (hNL : N ≤ ⨆ i : ℕ, L_seq i) [FiniteDimensional ℚ N] :
    ∃ I : Finset ℕ, N = I.sup L_seq ∧ ∀ i : ℕ, i ∈ I ↔ p i ∣ finrank ℚ N := by
  classical
  obtain ⟨S, hNS⟩ := exists_finset_le_sup_of_le_iSup L_seq hNL
  let I := S.filter fun i ↦ p i ∣ finrank ℚ N
  have hN_eq : N = I.sup L_seq :=
    eq_sup_filter_dvd_finrank_of_le_finset_sup L_seq hp_prime hp_inj hdeg hdiscr hNS
  refine ⟨I, hN_eq, fun i ↦ ?_⟩
  constructor
  · exact fun hi ↦ (Finset.mem_filter.mp hi).2
  · intro hdvd
    rw [hN_eq, finrank_sup_finset_of_coprime_discr L_seq hdeg hdiscr I,
      dvd_prod_primes_iff_mem hp_prime hp_inj] at hdvd
    exact hdvd

/-! ### Proposition 6: upper bound on $\gamma'(M / K)$ in the compositum -/

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a t hat ih hf
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      Real.mul_rpow ha (Finset.prod_nonneg ht), ih ht]

private lemma sum_le_prod_of_two_le {J : Finset ℕ} (hJ : J.Nonempty) {f : ℕ → ℕ}
    (hf : ∀ i ∈ J, 2 ≤ f i) :
    ∑ i ∈ J, f i ≤ ∏ i ∈ J, f i := by
  revert hf
  refine Finset.Nonempty.cons_induction (fun a hf ↦ ?_) (fun a s ha hs ih hf ↦ ?_) hJ
  · simp
  · rw [Finset.sum_cons, Finset.prod_cons]
    have ha2 : 2 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hs_sub : ∀ i ∈ s, 2 ≤ f i := fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi))
    have hs_ih : ∑ i ∈ s, f i ≤ ∏ i ∈ s, f i := ih hs_sub
    obtain ⟨b, hb⟩ := hs
    have hsum_ge2 : 2 ≤ ∑ i ∈ s, f i :=
      (hs_sub b hb).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hb)
    have hprod_ge2 : 2 ≤ ∏ i ∈ s, f i := hsum_ge2.trans hs_ih
    nlinarith

private lemma one_lt_abs_discr_rpow_sq {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) (hp_prime : ∀ i : ℕ, (p i).Prime)
    [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)] (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (i : ℕ) :
    1 < |(discr (L_seq i) : ℝ)| ^ (1 / ((p i : ℝ) ^ 2)) := by
  have hgt1_deg : 1 < finrank ℚ (L_seq i) := hdeg i ▸ (hp_prime i).one_lt
  have hge1 : 1 ≤ |(discr (L_seq i) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero (L_seq i))
  have hne1 : |(discr (L_seq i) : ℝ)| ≠ 1 := by
    rw [ne_eq, abs_discr_eq_one_iff_finrank_eq_one]
    omega
  have hgt1_discr : 1 < |(discr (L_seq i) : ℝ)| := lt_of_le_of_ne hge1 hne1.symm
  have hp_pos : (0 : ℝ) < p i := Nat.cast_pos.mpr (hp_prime i).pos
  exact Real.one_lt_rpow hgt1_discr (by positivity)

private lemma abs_discr_sup_rpow_le_sup' {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) (hp_prime : ∀ i : ℕ, (p i).Prime)
    [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)] [∀ i : ℕ, IsGalois ℚ (L_seq i)]
    (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    {J : Finset ℕ} (hJ : J.Nonempty) :
    |(discr ↥(J.sup L_seq) : ℝ)| ^ (1 / ((finrank ℚ ↥(J.sup L_seq) : ℝ) ^ 2)) ≤
      J.sup' hJ (fun i ↦ |(discr (L_seq i) : ℝ)| ^ (1 / ((p i : ℝ) ^ 2))) := by
  let α : ℕ → ℝ := fun i ↦ |(discr (L_seq i) : ℝ)| ^ (1 / ((p i : ℝ) ^ 2))
  let B : ℝ := J.sup' hJ α
  have ⟨j₀, hj₀⟩ := hJ
  have h1_lt_j₀ : 1 < α j₀ := one_lt_abs_discr_rpow_sq L_seq hp_prime hdeg j₀
  have h1_le_B : 1 ≤ B := h1_lt_j₀.le.trans (Finset.le_sup' α hj₀)
  have hB_pos : 0 < B := zero_lt_one.trans_le h1_le_B
  let N : ℕ := ∏ k ∈ J, p k
  have hfinJ : finrank ℚ ↥(J.sup L_seq) = N :=
    finrank_sup_finset_of_coprime_discr L_seq hdeg hdiscr J
  have hN_pos_nat : 0 < N := Finset.prod_pos fun k _ ↦ (hp_prime k).pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
  rw [hfinJ, abs_discr_sup_finset_eq_prod L_seq hdeg hdiscr J,
    prod_rpow_nonneg J _ _ (fun i _ ↦ pow_nonneg (abs_nonneg _) _)]
  have hterm_eq : ∀ i ∈ J,
      (|(discr (L_seq i) : ℝ)| ^ (∏ k ∈ J.erase i, p k)) ^ (1 / ((N : ℝ) ^ 2)) =
        (α i) ^ ((p i : ℝ) / (N : ℝ)) := by
    intro i hi
    have hp_pos : (0 : ℝ) < p i := Nat.cast_pos.mpr (hp_prime i).pos
    have hmul_N : p i * (∏ k ∈ J.erase i, p k) = N := Finset.mul_prod_erase J p hi
    have hmul_R : (p i : ℝ) * ((∏ k ∈ J.erase i, p k : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast hmul_N
    rw [← Real.rpow_natCast |(discr (L_seq i) : ℝ)|, ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    have hprod_ne : ((∏ k ∈ J.erase i, p k : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.prod_pos fun k _ ↦ (hp_prime k).pos).ne'
    rw [← hmul_R]
    field_simp [hp_pos.ne', hprod_ne]
  calc ∏ i ∈ J, (|(discr (L_seq i) : ℝ)| ^ (∏ k ∈ J.erase i, p k)) ^ (1 / ((N : ℝ) ^ 2))
      = ∏ i ∈ J, (α i) ^ ((p i : ℝ) / (N : ℝ)) := Finset.prod_congr rfl hterm_eq
    _ ≤ ∏ i ∈ J, B ^ ((p i : ℝ) / (N : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
        exact Real.rpow_le_rpow (by positivity) (Finset.le_sup' α hi) (by positivity)
    _ = B ^ ((∑ i ∈ J, (p i : ℝ)) / (N : ℝ)) := by
        rw [← Real.rpow_sum_of_pos hB_pos, Finset.sum_div]
    _ ≤ B ^ (1 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le h1_le_B ?_
        rw [div_le_one hN_pos]
        exact_mod_cast sum_le_prod_of_two_le hJ fun i _ ↦ (hp_prime i).two_le
    _ = B := Real.rpow_one B

private lemma widmerGammaAux_sup_eq_rpow_sdiff {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)]
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    {I_F I_M : Finset ℕ} (hsub : I_F ⊆ I_M) :
    widmerGammaAux (I_M.sup L_seq) (I_F.sup L_seq) =
      |(discr ↥((I_M \ I_F).sup L_seq) : ℝ)| ^
        (1 / ((finrank ℚ ↥((I_M \ I_F).sup L_seq) : ℝ) ^ 2)) := by
  classical
  let J := I_M \ I_F
  let F := I_F.sup L_seq
  let M := I_M.sup L_seq
  let M' := J.sup L_seq
  have hFM : F ≤ M := Finset.sup_mono hsub
  have hunion : I_F ∪ J = I_M := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint I_F J := disjoint_sdiff_self_right
  have hdiscr_M : |(discr M : ℝ)| =
      |(discr F : ℝ)| ^ finrank ℚ M' * |(discr M' : ℝ)| ^ finrank ℚ F := by
    have h := abs_discr_sup_union_of_disjoint L_seq hdeg hdiscr hdisj
    have hunion_sup : (I_F ∪ J).sup L_seq = M := congrArg (fun T : Finset ℕ ↦ T.sup L_seq) hunion
    have heq : discr ↥((I_F ∪ J).sup L_seq) = discr M :=
      discr_eq_discr_of_algEquiv ↥((I_F ∪ J).sup L_seq) (IntermediateField.equivOfEq hunion_sup)
    rwa [heq] at h
  have hfin_M : finrank ℚ M = finrank ℚ F * finrank ℚ M' := by
    rw [finrank_sup_finset_of_coprime_discr L_seq hdeg hdiscr I_M,
      finrank_sup_finset_of_coprime_discr L_seq hdeg hdiscr I_F,
      finrank_sup_finset_of_coprime_discr L_seq hdeg hdiscr J, ← hunion,
      Finset.prod_union hdisj]
  have hrel_deg : finrank F ↥(IntermediateField.extendScalars hFM) = finrank ℚ M' := by
    have hmul : finrank ℚ F * finrank F ↥(IntermediateField.extendScalars hFM) = finrank ℚ M := by
      rw [← IntermediateField.relfinrank_eq_finrank_of_le]
      exact IntermediateField.finrank_bot_mul_relfinrank hFM
    exact Nat.mul_left_cancel finrank_pos (hmul.trans hfin_M)
  rw [widmerGammaAux_eq_discr_div_of_le hFM, hrel_deg, hdiscr_M]
  have hposF : 0 < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hposM' : 0 < |(discr M' : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero M'))
  have hdF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have hdM' : (0 : ℝ) < finrank ℚ M' := Nat.cast_pos.mpr finrank_pos
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast |(discr F : ℝ)|, ← Real.rpow_mul hposF.le,
    ← Real.rpow_natCast |(discr M' : ℝ)|, ← Real.rpow_mul hposM'.le]
  have hexpF : (finrank ℚ M' : ℝ) * (1 / ((finrank ℚ M * finrank ℚ M' : ℕ) : ℝ)) =
      1 / (finrank ℚ M : ℝ) := by
    rw [hfin_M]
    push_cast
    field_simp [hdF.ne', hdM'.ne']
  have hexpM' : (finrank ℚ F : ℝ) * (1 / ((finrank ℚ M * finrank ℚ M' : ℕ) : ℝ)) =
      1 / ((finrank ℚ M' : ℝ) ^ 2) := by
    rw [hfin_M]
    push_cast
    field_simp [hdF.ne', hdM'.ne']
  rw [hexpF, hexpM', mul_comm, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hposF _).ne']

/-- **Single-index upper bound witness for Proposition 6**: for any sequence of distinct primes
$(p_i)_{i \in \mathbb{N}}$ and cyclic Galois extensions $L_i / \mathbb{Q}$ of degree $p_i$ with
pairwise coprime discriminants, and any number fields $K \subseteq M$ contained in
$L = \bigsqcup_{i \in \mathbb{N}} L_i$, there exists an index $i \in \mathbb{N}$ such that
$\gamma'(M / K) \le |\Delta_{L_i}|^{1 / p_i^2}$. -/
theorem exists_index_widmerGammaSub_le {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) (hp_prime : ∀ i : ℕ, (p i).Prime)
    (hp_inj : Function.Injective p) [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)]
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] [∀ i : ℕ, IsCyclic ((L_seq i) ≃ₐ[ℚ] (L_seq i))]
    (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    {K M : IntermediateField ℚ Ω} (hKM : K ≤ M) (hML : M ≤ ⨆ i : ℕ, L_seq i)
    [FiniteDimensional ℚ M] :
    ∃ i : ℕ, widmerGammaSub K M ≤ |(discr (L_seq i) : ℝ)| ^ (1 / ((p i : ℝ) ^ 2)) := by
  classical
  let α : ℕ → ℝ := fun i ↦ |(discr (L_seq i) : ℝ)| ^ (1 / ((p i : ℝ) ^ 2))
  obtain ⟨S, hMS⟩ := exists_finset_le_sup_of_le_iSup L_seq hML
  let I_M := S.filter fun i ↦ p i ∣ finrank ℚ M
  have hM_eq : M = I_M.sup L_seq :=
    eq_sup_filter_dvd_finrank_of_le_finset_sup L_seq hp_prime hp_inj hdeg hdiscr hMS
  let T : Finset ℕ := insert 0 I_M
  have hT_ne : T.Nonempty := Finset.insert_nonempty 0 I_M
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hT_ne α
  refine ⟨i₀, (widmerGammaSub_le_iff hKM).mpr fun F _ hFM ↦ ?_⟩
  have : FiniteDimensional ℚ F :=
    Module.Finite.of_injective (IntermediateField.inclusion hFM).toLinearMap
      (IntermediateField.inclusion hFM).injective
  have hFS : F ≤ S.sup L_seq := hFM.trans hMS
  let I_F := S.filter fun i ↦ p i ∣ finrank ℚ F
  have hF_eq : F = I_F.sup L_seq :=
    eq_sup_filter_dvd_finrank_of_le_finset_sup L_seq hp_prime hp_inj hdeg hdiscr hFS
  have hsub : I_F ⊆ I_M := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, hi.2.trans ?_⟩
    have hmul := IntermediateField.finrank_bot_mul_relfinrank hFM
    exact ⟨F.relfinrank M, hmul.symm⟩
  let J := I_M \ I_F
  rw [hM_eq, hF_eq, widmerGammaAux_sup_eq_rpow_sdiff L_seq hdeg hdiscr hsub]
  rcases J.eq_empty_or_nonempty with hJ_emp | hJ_ne
  · have hfin1 : finrank ℚ ↥(J.sup L_seq) = 1 := by
      have heq_emp : J.sup L_seq = (∅ : Finset ℕ).sup L_seq :=
        congrArg (fun U : Finset ℕ ↦ U.sup L_seq) hJ_emp
      exact (IntermediateField.equivOfEq heq_emp).toLinearEquiv.finrank_eq.trans
        (finrank_empty_sup L_seq)
    have habs1 : |(discr ↥(J.sup L_seq) : ℝ)| = 1 :=
      abs_discr_eq_one_iff_finrank_eq_one.mpr hfin1
    rw [habs1, Real.one_rpow]
    have h1_lt : 1 < α 0 := one_lt_abs_discr_rpow_sq L_seq hp_prime hdeg 0
    have h0_le : α 0 ≤ α i₀ := hi₀_eq ▸ Finset.le_sup' α (Finset.mem_insert_self 0 I_M)
    exact h1_lt.le.trans h0_le
  · calc |(discr ↥(J.sup L_seq) : ℝ)| ^ (1 / ((finrank ℚ ↥(J.sup L_seq) : ℝ) ^ 2))
        ≤ J.sup' hJ_ne α := abs_discr_sup_rpow_le_sup' L_seq hp_prime hdeg hdiscr hJ_ne
      _ ≤ α i₀ := by
          rw [Finset.sup'_le_iff]
          intro j hj
          have hj_IM : j ∈ I_M := (Finset.mem_sdiff.mp hj).1
          exact hi₀_eq ▸ Finset.le_sup' α (Finset.mem_insert_of_mem hj_IM)

/-- **Proposition 6 (`ENNReal` supremum form)**: for a sequence of distinct primes $(p_i)$ and
cyclic Galois extensions $L_i / \mathbb{Q}$ of degree $p_i$ with pairwise coprime discriminants,
every finite intermediate extension $K \subseteq M \subseteq \bigsqcup_{i \in \mathbb{N}} L_i$
satisfies $\gamma'(M / K) \le \sup_{i \in \mathbb{N}} |\Delta_{L_i}|^{1 / p_i^2}$ in
$\mathbb{R}_{\ge 0}^\infty$ without boundedness hypotheses on the sequence. -/
theorem ofReal_widmerGammaSub_le_iSup_of_cyclic_coprime {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) (hp_prime : ∀ i : ℕ, (p i).Prime)
    (hp_inj : Function.Injective p) [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)]
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] [∀ i : ℕ, IsCyclic ((L_seq i) ≃ₐ[ℚ] (L_seq i))]
    (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    {K M : IntermediateField ℚ Ω} (hKM : K ≤ M) (hML : M ≤ ⨆ i : ℕ, L_seq i)
    [FiniteDimensional ℚ M] :
    ENNReal.ofReal (widmerGammaSub K M) ≤
      ⨆ i : ℕ, ENNReal.ofReal (|(discr (L_seq i) : ℝ)| ^ (1 / ((p i : ℝ) ^ 2))) := by
  obtain ⟨i, hi⟩ :=
    exists_index_widmerGammaSub_le L_seq hp_prime hp_inj hdeg hdiscr hKM hML
  exact (ENNReal.ofReal_le_ofReal hi).trans
    (le_iSup (fun j : ℕ ↦ ENNReal.ofReal (|(discr (L_seq j) : ℝ)| ^ (1 / ((p j : ℝ) ^ 2)))) i)

/-- **Proposition 6 (`EReal` supremum form)**: unconditional upper bound
$\gamma'(M / K) \le \sup_{i \in \mathbb{N}} |\Delta_{L_i}|^{1 / p_i^2}$ in
$\overline{\mathbb{R}}$. -/
theorem coe_widmerGammaSub_le_iSup_ereal_of_cyclic_coprime {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) (hp_prime : ∀ i : ℕ, (p i).Prime)
    (hp_inj : Function.Injective p) [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)]
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] [∀ i : ℕ, IsCyclic ((L_seq i) ≃ₐ[ℚ] (L_seq i))]
    (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    {K M : IntermediateField ℚ Ω} (hKM : K ≤ M) (hML : M ≤ ⨆ i : ℕ, L_seq i)
    [FiniteDimensional ℚ M] :
    (widmerGammaSub K M : EReal) ≤
      ⨆ i : ℕ, ((|(discr (L_seq i) : ℝ)| ^ (1 / ((p i : ℝ) ^ 2)) : ℝ) : EReal) := by
  obtain ⟨i, hi⟩ :=
    exists_index_widmerGammaSub_le L_seq hp_prime hp_inj hdeg hdiscr hKM hML
  exact (EReal.coe_le_coe_iff.mpr hi).trans
    (le_iSup (fun j : ℕ ↦ ((|(discr (L_seq j) : ℝ)| ^ (1 / ((p j : ℝ) ^ 2)) : ℝ) : EReal)) i)

/-- **Proposition 6 (real `⨆` form under `BddAbove`)**: when $\{|\Delta_{L_i}|^{1 / p_i^2} \mid
i \in \mathbb{N}\}$ is bounded above in $\mathbb{R}$, every finite intermediate extension
$K \subseteq M \subseteq \bigsqcup_{i \in \mathbb{N}} L_i$ satisfies
$\gamma'(M / K) \le \sup_{i \in \mathbb{N}} |\Delta_{L_i}|^{1 / p_i^2}$. -/
theorem widmerGammaSub_le_ciSup_of_cyclic_coprime {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) (hp_prime : ∀ i : ℕ, (p i).Prime)
    (hp_inj : Function.Injective p) [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)]
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] [∀ i : ℕ, IsCyclic ((L_seq i) ≃ₐ[ℚ] (L_seq i))]
    (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    (hBdd : BddAbove (Set.range fun i : ℕ ↦ |(discr (L_seq i) : ℝ)| ^ (1 / ((p i : ℝ) ^ 2))))
    {K M : IntermediateField ℚ Ω} (hKM : K ≤ M) (hML : M ≤ ⨆ i : ℕ, L_seq i)
    [FiniteDimensional ℚ M] :
    widmerGammaSub K M ≤ ⨆ i : ℕ, |(discr (L_seq i) : ℝ)| ^ (1 / ((p i : ℝ) ^ 2)) := by
  obtain ⟨i, hi⟩ :=
    exists_index_widmerGammaSub_le L_seq hp_prime hp_inj hdeg hdiscr hKM hML
  exact hi.trans (le_ciSup hBdd i)

/-- **Uniform upper-bound corollary of Proposition 6**: if $|\Delta_{L_i}|^{1 / p_i^2} \le C$ for
every $i \in \mathbb{N}$, then $\gamma'(M / K) \le C$ for all number fields $K \subseteq M$
contained in $\bigsqcup_{i \in \mathbb{N}} L_i$. -/
theorem widmerGammaSub_le_of_forall_le_of_cyclic_coprime {Ω : Type*} [Field Ω] [CharZero Ω]
    {p : ℕ → ℕ} (L_seq : ℕ → IntermediateField ℚ Ω) (hp_prime : ∀ i : ℕ, (p i).Prime)
    (hp_inj : Function.Injective p) [∀ i : ℕ, FiniteDimensional ℚ (L_seq i)]
    [∀ i : ℕ, IsGalois ℚ (L_seq i)] [∀ i : ℕ, IsCyclic ((L_seq i) ≃ₐ[ℚ] (L_seq i))]
    (hdeg : ∀ i : ℕ, finrank ℚ (L_seq i) = p i)
    (hdiscr : Pairwise (fun i j ↦ IsCoprime (discr (L_seq i)) (discr (L_seq j))))
    {C : ℝ} (hC : ∀ i : ℕ, |(discr (L_seq i) : ℝ)| ^ (1 / ((p i : ℝ) ^ 2)) ≤ C)
    {K M : IntermediateField ℚ Ω} (hKM : K ≤ M) (hML : M ≤ ⨆ i : ℕ, L_seq i)
    [FiniteDimensional ℚ M] :
    widmerGammaSub K M ≤ C := by
  obtain ⟨i, hi⟩ :=
    exists_index_widmerGammaSub_le L_seq hp_prime hp_inj hdeg hdiscr hKM hML
  exact hi.trans (hC i)

end Papers.arxiv_2401_03730
