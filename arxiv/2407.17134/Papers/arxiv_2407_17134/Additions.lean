module

public import PaperLib.LinearAlgebra.NearVectorSpace.Decomposition
public import Papers.arxiv_2407_17134.NearFieldExamples
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leandro Boonzaaier, Sophie Marques,
   Daniella Moore, "Distributive decomposition of near-vector spaces", arXiv:2407.17134,
   https://arxiv.org/abs/2407.17134, DOI: https://doi.org/10.1142/s021949882650088x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Preliminary Near-Vector Space Notions, Induced Additions, and Distributive Elements

Formalization of Sections 2 and 3 of *Distributive decomposition of near-vector spaces*
(`arXiv:2407.17134v1`) on canonical `PaperLib.LinearAlgebra.NearVectorSpace` carriers under
standard Lean axioms:

1. **Section 2 (Definitions 2.1–2.5)**: bridges to `ScalarGroup`
   (`def_2_1_scalarGroup_sq_eq_one_iff`, `def_2_1_neg_eq_signConj`), `NearVectorSpace`
   (`def_2_2_closure_quasiKernel`, `def_2_2_trivial_nearVectorSpace`), `quasiKernel`,
   `Compatible`, `IsRegular` (`def_2_3_isRegular_iff`), `IsRegularDecompFamily`
   (`def_2_4_isRegularDecompFamily`), regular component families `IsRegularComponents` with unique
   existence (`existsUnique_regularComponents`), and morphisms `NearVectorSpaceHom` /
   `NearVectorSpaceEquiv`.
2. **Section 3 (Definitions 3.1–3.9, Remarks 3.5 & 3.7, Lemmas 3.6 & 3.10)**:
   distributive elements `IsDistributiveElem` and `DistributiveSubring`, coordinate space
   `ι →₀ F` and its quasi-kernel, induced addition `addAt`, `InducedNearField`, finite `+ᵤ`-sum
   `inducedFinSum`, right module structure, quasi-kernel fibers `quasiKernelAt`, subspace
   restriction (Remark 3.5), left-coset addition criterion and conjugation (Lemma 3.6(1)–(5), with
   sharp repairs and `0-sorry` counterexamples to the literal `λ γ⁻¹` and missing-`i ≠ j`
   statements of Lemma 3.6(3) and Lemma 3.6(4)), regular conjugation (Remark 3.7), addition set
   `additionsSet` and left-coset quotient map `additionQuotMap` (Definition 3.8), distributive
   coordinate subgroup `distributiveFinsupp` (Definition 3.9), and Lemma 3.10.
-/

public section

namespace Papers.arxiv_2407_17134

open NearVectorSpace LeftNearField
open scoped NearVectorSpace.CoordinateSpace NearVectorSpace.Decomposition

/-! ### 1. Section 2: Preliminary material and notation (Definitions 2.1–2.5) -/

section Section2

/-- Definition 2.1 (`\label{scalargroup}`): the solution set of `x ^ 2 = 1` in a scalar group
`F` is `{1, ScalarGroup.signElem}`. -/
theorem def_2_1_scalarGroup_sq_eq_one_iff {F : Type*} [ScalarGroup F] (x : F) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = ScalarGroup.signElem :=
  ScalarGroup.sq_eq_one_iff x

/-- Definition 2.1 (`\label{scalargroup}`): zero is two-sided absorbing in a scalar group `F`. -/
theorem def_2_1_scalarGroup_zero_mul {F : Type*} [ScalarGroup F] (α : F) :
    (0 : F) * α = 0 ∧ α * (0 : F) = 0 :=
  ⟨zero_mul α, mul_zero α⟩

/-- Definition 2.1 (`\label{scalargroup}`): sign conjugation in a scalar group `F` is left
multiplication by the distinguished sign involution `ScalarGroup.signElem`. -/
theorem def_2_1_neg_eq_signConj {F : Type*} [ScalarGroup F] (α : F) :
    ScalarGroup.signConj α = ScalarGroup.signElem * α :=
  ScalarGroup.signConj_def α

/-- Definition 2.1 (`\label{scalargroup}`): in a left near-field `F`, additive negation agrees
with `ScalarGroup.signConj` and with left multiplication by `-1`. -/
theorem def_2_1_leftNearField_signConj {F : Type*} [LeftNearField F] (α : F) :
    (-α) = ScalarGroup.signConj α ∧ ScalarGroup.signConj α = (-1 : F) * α :=
  ⟨(LeftNearField.signConj_eq_neg α).symm,
    (LeftNearField.signConj_eq_neg α).trans (LeftNearField.neg_one_mul α).symm⟩

/-- Definition 2.2 (`\label{NVS2}`): elementwise characterization of the quasi-kernel `Q(V)`. -/
theorem def_2_2_quasiKernel_iff {F V : Type*} [AddCommGroup V] [SMul F V] (v : V) :
    v ∈ quasiKernel F V ↔ ∀ α β : F, ∃ γ : F, α • v + β • v = γ • v :=
  mem_quasiKernel_iff

/-- Definition 2.2 (`\label{NVS2}`): the quasi-kernel `Q(V)` generates `V` as an additive
subgroup. -/
theorem def_2_2_closure_quasiKernel {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] : AddSubgroup.closure (quasiKernel F V) = ⊤ :=
  NearVectorSpace.closure_quasiKernel

/-- Definition 2.2 (`\label{NVS2}`): any trivial additive group (`∀ v : V, v = 0`) carries a
near-vector space structure over `F`. -/
theorem def_2_2_trivial_nearVectorSpace {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    (h0 : ∀ v : V, v = 0) : NearVectorSpace F V :=
  NearVectorSpace.ofSubsingleton h0

/-- Definition 2.3(1) (`\label{def4}`): characterization of compatibility `u ~ v`. -/
theorem def_2_3_compatible_iff {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    (u v : V) :
    Compatible F u v ↔ ∃ lam : F, lam ≠ 0 ∧ u + lam • v ∈ quasiKernel F V :=
  compatible_iff F u v

/-- Definition 2.3(2) (`\label{def4}`): characterization of regularity of `V`. -/
theorem def_2_3_isRegular_iff {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] :
    IsRegular F V ↔
      ∀ u ∈ quasiKernel F V, u ≠ 0 → ∀ v ∈ quasiKernel F V, v ≠ 0 → Compatible F u v := by
  rw [isRegular_def]

/-- Definition 2.4(1) (`\label{decompfamily}`): characterization of a regular decomposition
family for `V` over `F`. -/
theorem def_2_4_isRegularDecompFamily {F V ι : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] [DecidableEq ι] (W : ι → NearSubspace F V) :
    IsRegularDecompFamily F W ↔
      (∀ i, IsMaximalRegular F (W i)) ∧ DirectSum.IsInternal W := by
  rw [isRegularDecompFamily_def]

/-- Definition 2.4(2) (`\label{decompfamily}`): `c : ι → V` is the family of regular components
of `v : V` with respect to `W : ι → NearSubspace F V` when `W` is a regular decomposition family,
each `c i ∈ W i`, `{i | c i ≠ 0}` is finite, and `∑ᶠ i, c i = v`. -/
def IsRegularComponents (F : Type*) {V ι : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] [DecidableEq ι] (W : ι → NearSubspace F V) (v : V) (c : ι → V) :
    Prop :=
  IsRegularDecompFamily F W ∧ (∀ i, c i ∈ W i) ∧ Set.Finite {i | c i ≠ 0} ∧
    (∑ᶠ i, c i) = v

/-- Definitional expansion of `IsRegularComponents`. -/
theorem isRegularComponents_def (F : Type*) {V ι : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [DecidableEq ι] (W : ι → NearSubspace F V) (v : V)
    (c : ι → V) :
    IsRegularComponents F W v c =
      (IsRegularDecompFamily F W ∧ (∀ i, c i ∈ W i) ∧ Set.Finite {i | c i ≠ 0} ∧
        (∑ᶠ i, c i) = v) := by
  rfl

/-- Characterization of `IsRegularComponents`. -/
@[simp]
theorem isRegularComponents_iff (F : Type*) {V ι : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [DecidableEq ι] (W : ι → NearSubspace F V) (v : V)
    (c : ι → V) :
    IsRegularComponents F W v c ↔
      IsRegularDecompFamily F W ∧ (∀ i, c i ∈ W i) ∧ Set.Finite {i | c i ≠ 0} ∧
        (∑ᶠ i, c i) = v := by
  rfl

/-- Every vector `v : V` admits a unique family of regular components with respect to any
regular decomposition family `W : ι → NearSubspace F V`. -/
theorem existsUnique_regularComponents {F V ι : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] [DecidableEq ι] {W : ι → NearSubspace F V}
    (hW : IsRegularDecompFamily F W) (v : V) :
    ∃! c : ι → V, IsRegularComponents F W v c := by
  classical
  have hW' : (∀ i, IsMaximalRegular F (W i)) ∧ DirectSum.IsInternal W :=
    (isRegularDecompFamily_def F W).mp hW
  obtain ⟨z, hz⟩ := hW'.2.2 v
  refine ⟨fun i ↦ (z i : V), ⟨hW, fun i ↦ (z i).2, ?_, ?_⟩, ?_⟩
  · have hsub : {i : ι | (z i : V) ≠ 0} ⊆ (z.support : Set ι) := by
      intro i hi
      exact (DFinsupp.mem_support_toFun z i).mpr fun h0 ↦ hi (congrArg Subtype.val h0)
    exact z.support.finite_toSet.subset hsub
  · have hsub : Function.support (fun i ↦ (z i : V)) ⊆ z.support := by
      intro i hi
      exact (DFinsupp.mem_support_toFun z i).mpr fun h0 ↦ hi (congrArg Subtype.val h0)
    rw [finsum_eq_sum_of_support_subset _ hsub]
    change (DFinsupp.sum z fun _ x ↦ (x : V)) = v
    rw [← DirectSum.coeAddMonoidHom_eq_dfinsuppSum, hz]
  · intro c hc
    rcases hc with ⟨_, hcW, hcfin, hcsum⟩
    let z' : DirectSum ι (fun i ↦ ↥(W i)) :=
      ∑ i ∈ hcfin.toFinset, DirectSum.of (fun j ↦ ↥(W j)) i ⟨c i, hcW i⟩
    have hz'_apply : ∀ j : ι, (z' j : V) = c j := by
      intro j
      have hj : z' j =
          ∑ i ∈ hcfin.toFinset, (DirectSum.of (fun k ↦ ↥(W k)) i ⟨c i, hcW i⟩) j := by
        simp only [z', DirectSum.sum_apply]
      by_cases hjm : j ∈ hcfin.toFinset
      · rw [hj, Finset.sum_eq_single j]
        · simp [DirectSum.of_eq_same]
        · intro i _ hij
          simp [DirectSum.of_eq_of_ne (β := fun k ↦ ↥(W k)) i j _ hij.symm]
        · intro hjn
          exact absurd hjm hjn
      · have hcj : c j = 0 := by
          by_contra hne
          exact hjm (hcfin.mem_toFinset.mpr hne)
        rw [hj, Finset.sum_eq_zero]
        · simp [hcj]
        · intro i hi
          have hij : j ≠ i := fun heq ↦ hjm (heq ▸ hi)
          simp [DirectSum.of_eq_of_ne (β := fun k ↦ ↥(W k)) i j _ hij]
    have hmap_z' : DirectSum.coeAddMonoidHom W z' = v := by
      rw [← hcsum]
      simp only [z', map_sum, DirectSum.coeAddMonoidHom_of]
      have hsupp : Function.support c ⊆ hcfin.toFinset := fun i hi ↦ hcfin.mem_toFinset.mpr hi
      exact (finsum_eq_sum_of_support_subset c hsupp).symm
    have hz_eq : z' = z := hW'.2.1 (hmap_z'.trans hz.symm)
    funext j
    rw [← hz'_apply j, hz_eq]

/-- Definition 2.5(1)–(2) (`\label{homo}`): scalar semilinearity for a near-vector space
homomorphism `(θ, η)`, specializing to `F`-linearity when `η = MulEquiv.refl F`. -/
theorem def_2_5_hom_smul {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] {η : F₁ ≃* F₂}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]
    (θ : NearVectorSpaceHom η V₁ V₂) (α : F₁) (v : V₁) :
    θ (α • v) = η α • θ v :=
  θ.map_smul α v

/-- Definition 2.5(2) (`\label{homo}`): scalar linearity for an `F`-linear map. -/
theorem def_2_5_linearMap_smul {F V₁ V₂ : Type*} [ScalarGroup F] [AddCommGroup V₁]
    [AddCommGroup V₂] [SMul F V₁] [SMul F V₂] (θ : NearVectorSpaceLinearMap F V₁ V₂)
    (α : F) (v : V₁) : θ (α • v) = α • θ v :=
  θ.map_smul α v

/-- Definition 2.5(3)–(4) (`\label{homo}`): inverse properties of a near-vector space
isomorphism `(θ, η)`. -/
theorem def_2_5_equiv_symm {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] {η : F₁ ≃* F₂}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]
    (θ : NearVectorSpaceEquiv η V₁ V₂) :
    (∀ v : V₁, θ.symm (θ v) = v) ∧ (∀ w : V₂, θ (θ.symm w) = w) ∧
      (∀ (β : F₂) (w : V₂), θ.symm (β • w) = η.symm β • θ.symm w) :=
  ⟨θ.symm_apply_apply, θ.apply_symm_apply, fun β w ↦ θ.symm.map_smul β w⟩

end Section2

/-! ### 2. Section 3: Quasi-kernel's additions and their distributive elements -/

section Section3Defs

/-- Definition 3.1: an element `γ : F` of a left near-field `F` is (left) distributive if
`(α + β) * γ = α * γ + β * γ` for all `α, β : F`. -/
theorem def_3_1_isDistributiveElem_iff {F : Type*} [LeftNearField F] (γ : F) :
    IsDistributiveElem F γ ↔ ∀ α β : F, (α + β) * γ = α * γ + β * γ :=
  isDistributiveElem_iff F γ

/-- Definition 3.1: characterization of the distributive locus `distributiveSet F`. -/
theorem def_3_1_mem_distributiveSet_iff {F : Type*} [LeftNearField F] (γ : F) :
    γ ∈ distributiveSet F ↔ IsDistributiveElem F γ :=
  mem_distributiveSet_iff

/-- Definition 3.1: `DistributiveSubring F` realizes the distributive subring of `F`. -/
theorem def_3_1_distributiveSubring_def (F : Type*) [LeftNearField F] :
    DistributiveSubring F = {γ : F // IsDistributiveElem F γ} :=
  distributiveSubring_def F

/-- Definition-Lemma 3.2 (`\label{F^I}`): `ι →₀ F` is a left near-vector space over `F`. -/
theorem def_lem_3_2_finsupp_nearVectorSpace (F ι : Type*) [LeftNearField F] :
    NearVectorSpace F (ι →₀ F) :=
  NearVectorSpace.finsupp F ι

/-- Definition-Lemma 3.2 (`\label{F^I}`): characterization of `Q(F^{(I)})` as scalar multiples of
vectors whose coordinates are all distributive. -/
theorem def_lem_3_2_finsupp_quasiKernel {F ι : Type*} [LeftNearField F] (x : ι →₀ F) :
    x ∈ quasiKernel F (ι →₀ F) ↔
      ∃ (lam : F) (k : ι →₀ F), (∀ i : ι, IsDistributiveElem F (k i)) ∧ x = lam • k := by
  rw [mem_quasiKernel_finsupp_iff]
  simp only [mem_distributiveFinsupp_iff]

/-- Definition 3.3 (`\label{+u}`): for `u ∈ Q(V)*`, `addAt F u α β` is the unique scalar `γ`
satisfying `α • u + β • u = γ • u`. -/
theorem def_3_3_addAt_spec {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (α β γ : F) :
    α • u + β • u = γ • u ↔ addAt F u α β = γ :=
  (addAt_eq_iff hu hu0).symm

/-- Definition 3.3 (`\label{+u}`): finite `+ᵤ`-sum `{}^u ∑_{i=1}^n α_i` of a finite family
`α : Fin n → F` in the induced near-field `InducedNearField F u hu hu0`. -/
noncomputable def inducedFinSum {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {n : ℕ} (α : Fin n → F) : F :=
  (∑ i : Fin n, (⟨α i⟩ : InducedNearField F u hu hu0)).val

/-- Definitional expansion of `inducedFinSum`. -/
theorem inducedFinSum_def {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {n : ℕ} (α : Fin n → F) :
    inducedFinSum hu hu0 α = (∑ i : Fin n, (⟨α i⟩ : InducedNearField F u hu hu0)).val := by
  rfl

/-- The empty `+ᵤ`-sum equals `0`. -/
@[simp]
theorem inducedFinSum_zero {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    (α : Fin 0 → F) : inducedFinSum hu hu0 α = 0 := by
  simp [inducedFinSum_def]

/-- Inductive recurrence for `inducedFinSum` peeling off the last term via `+ᵤ`. -/
@[simp]
theorem inducedFinSum_succ {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {n : ℕ} (α : Fin (n + 1) → F) :
    inducedFinSum hu hu0 α =
      addAt F u (inducedFinSum hu hu0 (α ∘ Fin.castSucc)) (α (Fin.last n)) := by
  simp [inducedFinSum_def, Fin.sum_univ_castSucc, Function.comp_apply]

/-- Scaling `u` by `inducedFinSum hu hu0 α` equals the ambient sum `∑ i : Fin n, α i • u`. -/
theorem inducedFinSum_smul {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {n : ℕ} (α : Fin n → F) :
    inducedFinSum hu hu0 α • u = ∑ i : Fin n, α i • u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [inducedFinSum_succ, addAt_spec hu hu0, ih, Fin.sum_univ_castSucc]
    rfl

/-- Proposition 3.3(1): scaling formula `α +_{λ u} β = (α λ +_u β λ) λ⁻¹` for `λ ≠ 0`. -/
theorem prop_3_3_addAt_smul {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) (α β : F) :
    addAt F (lam • u) α β = addAt F u (α * lam) (β * lam) * lam⁻¹ :=
  addAt_smul hu hu0 hlam α β

/-- Proposition 3.3(2) & structural properties: `DistributiveSubring (InducedNearField F u hu hu0)`
is a division ring forming a subnear-field of `InducedNearField F u hu hu0`, and
`InducedNearField F u hu hu0` is a right vector space over it. -/
theorem prop_3_3_distributiveSubring_rightModule {F V : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) :
    IsDistributiveElem (InducedNearField F u hu hu0) 0 ∧
      IsDistributiveElem (InducedNearField F u hu hu0) 1 ∧
      (∀ a b : InducedNearField F u hu hu0,
        IsDistributiveElem (InducedNearField F u hu hu0) a →
        IsDistributiveElem (InducedNearField F u hu hu0) b →
        IsDistributiveElem (InducedNearField F u hu hu0) (a + b) ∧
        IsDistributiveElem (InducedNearField F u hu hu0) (-a) ∧
        IsDistributiveElem (InducedNearField F u hu hu0) (a * b) ∧
        IsDistributiveElem (InducedNearField F u hu hu0) a⁻¹) ∧
      (∀ (d : (DistributiveSubring (InducedNearField F u hu hu0))ᵐᵒᵖ)
        (a : InducedNearField F u hu hu0),
        d • a = a *
          ((MulOpposite.unop d : DistributiveSubring (InducedNearField F u hu hu0)) :
            InducedNearField F u hu hu0)) :=
  ⟨isDistributiveElem_zero, isDistributiveElem_one,
    fun _ _ ha hb ↦ ⟨ha.add hb, ha.neg, ha.mul hb, ha.inv⟩,
    fun d a ↦ by rw [← MulOpposite.op_unop d, LeftNearField.op_smul_eq_mul]; rfl⟩

/-- Definition 3.4: elementwise characterization of the quasi-kernel addition fiber `Q_u(V)`. -/
theorem def_3_4_mem_quasiKernelAt_iff {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) {v : V} :
    v ∈ quasiKernelAt F u hu hu0 ↔
      v = 0 ∨ ∃ (_ : v ∈ quasiKernel F V), v ≠ 0 ∧ addAt F v = addAt F u :=
  mem_quasiKernelAt_iff hu hu0

/-- **Remark 3.5**: for any near-subspace `W` of `V`, `u ∈ W ∩ Q(V)*`, and `δ ∈ F*`,
`Q_{δ u}(W) = Q_{δ u}(V) ∩ W` (expressed via canonical coercion `Subtype.val '' ...`). -/
theorem remark_3_5 {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] (W : NearSubspace F V) {u : V} (huW : u ∈ W)
    (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) {δ : F} (hδ : δ ≠ 0) :
    Subtype.val ''
        (quasiKernelAt F (⟨δ • u, W.smul_mem δ huW⟩ : W)
          ((NearSubspace.mem_quasiKernel_coe_iff W).mpr (smul_mem_quasiKernel hu δ))
          (Subtype.coe_ne_coe.mp (NearVectorSpace.smul_ne_zero hδ hu0)) : Set W) =
      (quasiKernelAt F (δ • u) (smul_mem_quasiKernel hu δ)
        (NearVectorSpace.smul_ne_zero hδ hu0) : Set V) ∩ W :=
  NearSubspace.coe_quasiKernelAt W
    ((NearSubspace.mem_quasiKernel_coe_iff W).mpr (smul_mem_quasiKernel hu δ))
    (Subtype.coe_ne_coe.mp (NearVectorSpace.smul_ne_zero hδ hu0))

end Section3Defs

section Lemma36AndRemark37

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

/-- **Lemma 3.6(1)**: if `+ᵤ = +ᵥ` for `u, v ∈ Q(V)*`, then `+_{γ u} = +_{γ v}` for all `γ ≠ 0`. -/
theorem lemma_3_6_1 {u v : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    (hv : v ∈ quasiKernel F V) (hv0 : v ≠ 0) (huv : addAt F u = addAt F v)
    {γ : F} (hγ : γ ≠ 0) : addAt F (γ • u) = addAt F (γ • v) := by
  funext α β
  rw [addAt_smul hu hu0 hγ, addAt_smul hv hv0 hγ, huv]

/-- **Lemma 3.6(2)**: for all `lam ∈ (F_u)_d*`, `+_{lam u} = +_u`. -/
theorem lemma_3_6_2 {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0)
    (hdist : IsDistributiveElem (InducedNearField F u hu hu0) ⟨lam⟩) :
    addAt F (lam • u) = addAt F u :=
  (addAt_smul_eq_iff_isDistributiveElem hu hu0 hlam).mpr hdist

/-- **Lemma 3.6(3) (sharp left-coset repair)**: `+_{lam u} = +_{γ u}` if and only if
`γ⁻¹ * lam ∈ (F_u)_d*` (left coset `lam ∈ γ (F_u)_d*`). -/
theorem lemma_3_6_3 {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam γ : F} (hlam : lam ≠ 0) (hγ : γ ≠ 0) :
    addAt F (lam • u) = addAt F (γ • u) ↔
      IsDistributiveElem (InducedNearField F u hu hu0) ⟨γ⁻¹ * lam⟩ :=
  addAt_smul_eq_addAt_smul_iff hu hu0 hlam hγ

private theorem isDistributiveElem_inducedNearField_one_iff {K : Type*} [LeftNearField K]
    (h1Q : (1 : K) ∈ quasiKernel K K) (x : K) :
    IsDistributiveElem (InducedNearField K (1 : K) h1Q one_ne_zero) ⟨x⟩ ↔
      IsDistributiveElem K x := by
  rw [isDistributiveElem_iff, isDistributiveElem_iff]
  constructor
  · intro h α β
    have hval := congrArg InducedNearField.val (h ⟨α⟩ ⟨β⟩)
    simpa [InducedNearField.add_val, InducedNearField.mul_val, addAt_self_one] using hval
  · intro h a b
    apply InducedNearField.ext
    simpa [InducedNearField.add_val, InducedNearField.mul_val, addAt_self_one] using h a.val b.val

/-- **Counterexample to the literal `λ γ⁻¹` formulation of Lemma 3.6(3) on `QuatNearField`**:
with `u = 1`, `lam = quatLambda`, and `γ = quatGamma`, we have `+_{lam u} = +_{γ u}` whereas
`lam * γ⁻¹` is not distributive in `QuatNearField_1`. -/
theorem lemma_3_6_3_quat_counterexample :
    let h1Q : (1 : QuatNearField) ∈ quasiKernel QuatNearField QuatNearField := by
      rw [quasiKernel_self]; trivial
    quatLambda ≠ 0 ∧ quatGamma ≠ 0 ∧
      addAt QuatNearField (quatLambda • (1 : QuatNearField)) =
        addAt QuatNearField (quatGamma • (1 : QuatNearField)) ∧
      ¬ IsDistributiveElem
          (InducedNearField QuatNearField (1 : QuatNearField) h1Q one_ne_zero)
          ⟨quatLambda * quatGamma⁻¹⟩ ∧
      ¬ (addAt QuatNearField (quatLambda • (1 : QuatNearField)) =
          addAt QuatNearField (quatGamma • (1 : QuatNearField)) ↔
        IsDistributiveElem
          (InducedNearField QuatNearField (1 : QuatNearField) h1Q one_ne_zero)
          ⟨quatLambda * quatGamma⁻¹⟩) := by
  intro h1Q
  have heq : addAt QuatNearField (quatLambda • (1 : QuatNearField)) =
      addAt QuatNearField (quatGamma • (1 : QuatNearField)) := by
    funext α β
    simpa [smul_eq_mul, mul_one] using quatNearField_addAt_lambda_eq_gamma α β
  have hndist : ¬ IsDistributiveElem
      (InducedNearField QuatNearField (1 : QuatNearField) h1Q one_ne_zero)
      ⟨quatLambda * quatGamma⁻¹⟩ := by
    rw [isDistributiveElem_inducedNearField_one_iff h1Q]
    exact not_isDistributiveElem_quatLambda_mul_quatGamma_inv
  exact ⟨quatLambda_ne_zero, quatGamma_ne_zero, heq, hndist, fun hiff ↦ hndist (hiff.mp heq)⟩

/-- **Formal counterexample refuting the literal `λ γ⁻¹` statement of Lemma 3.6(3)**. -/
theorem lemma_3_6_3_literal_counterexample :
    ∃ (F : Type) (_ : LeftNearField F) (V : Type) (_ : AddCommGroup V) (_ : SMul F V)
      (_ : NearVectorSpace F V) (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
      (lam γ : F), lam ≠ 0 ∧ γ ≠ 0 ∧
      ¬ (addAt F (lam • u) = addAt F (γ • u) ↔
        IsDistributiveElem (InducedNearField F u hu hu0) ⟨lam * γ⁻¹⟩) := by
  have h1Q : (1 : QuatNearField) ∈ quasiKernel QuatNearField QuatNearField := by
    rw [quasiKernel_self]; trivial
  obtain ⟨hlam, hγ, _, _, hnot⟩ := lemma_3_6_3_quat_counterexample
  exact ⟨QuatNearField, inferInstance, QuatNearField, inferInstance, inferInstance,
    inferInstance, (1 : QuatNearField), h1Q, one_ne_zero, quatLambda, quatGamma, hlam, hγ, hnot⟩

/-- **Lemma 3.6(4) (sharp repair with `i ≠ j` and right-`(F_u)_d`-linear independence)**: if
`δ : J → F_u` is right-`(F_u)_d`-linearly independent, then `+_{δ_i u} ≠ +_{δ_j u}` whenever
`i ≠ j`. -/
theorem lemma_3_6_4 {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) {J : Type*}
    {δ : J → InducedNearField F u hu hu0}
    (hδ : LinearIndependent (DistributiveSubring (InducedNearField F u hu hu0))ᵐᵒᵖ δ)
    {i j : J} (hij : i ≠ j) :
    addAt F ((δ i).val • u) ≠ addAt F ((δ j).val • u) := by
  intro heq
  have hi0 : (δ i).val ≠ 0 := fun h ↦ hδ.ne_zero i (InducedNearField.ext h)
  have hj0 : (δ j).val ≠ 0 := fun h ↦ hδ.ne_zero j (InducedNearField.ext h)
  have hdist : IsDistributiveElem (InducedNearField F u hu hu0) ⟨(δ j).val⁻¹ * (δ i).val⟩ :=
    (addAt_smul_eq_addAt_smul_iff hu hu0 hi0 hj0).mp heq
  let d : DistributiveSubring (InducedNearField F u hu hu0) :=
    ⟨⟨(δ j).val⁻¹ * (δ i).val⟩, hdist⟩
  have hsmul : MulOpposite.op d • δ j = δ i := by
    rw [LeftNearField.op_smul_eq_mul]
    ext
    simp [d, InducedNearField.mul_val, mul_inv_cancel_left₀ hj0]
  have hcomb : (Finsupp.single j (MulOpposite.op d) - Finsupp.single i (1 :
      (DistributiveSubring (InducedNearField F u hu hu0))ᵐᵒᵖ)).sum
      (fun k c ↦ c • δ k) = 0 := by
    rw [Finsupp.sum_sub_index (fun _ b₁ b₂ ↦ _root_.sub_smul b₁ b₂ _),
      Finsupp.sum_single_index (_root_.zero_smul _ (δ j)),
      Finsupp.sum_single_index (_root_.zero_smul _ (δ i)), one_smul, hsmul, sub_self]
  have hcoeff := (linearIndependent_iff.mp hδ) _ hcomb
  have hi_eval := congrArg
    (fun f : J →₀ (DistributiveSubring (InducedNearField F u hu hu0))ᵐᵒᵖ ↦ f i) hcoeff
  rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_same,
    Finsupp.zero_apply, zero_sub, neg_eq_zero] at hi_eval
  exact one_ne_zero hi_eval

/-- **Concrete `ℚ` counterexample for the missing-`i ≠ j` literal statement of Lemma 3.6(4)**:
on `ℚ` over `ℚ` with `u = 1` and `J = Fin 1`, `δ 0 = 1` is linearly independent, yet `i = j = 0`
gives `+_{δ_0 u} = +_{δ_0 u}`. -/
theorem lemma_3_6_4_rat_counterexample :
    let h1Q : (1 : ℚ) ∈ quasiKernel ℚ ℚ := by rw [quasiKernel_self]; trivial
    let δ : Fin 1 → InducedNearField ℚ (1 : ℚ) h1Q one_ne_zero := fun _ ↦ 1
    LinearIndependent (DistributiveSubring (InducedNearField ℚ (1 : ℚ) h1Q one_ne_zero))ᵐᵒᵖ δ ∧
      ¬ (∀ i j : Fin 1,
        addAt ℚ ((δ i).val • (1 : ℚ)) ≠ addAt ℚ ((δ j).val • (1 : ℚ))) := by
  intro h1Q δ
  refine ⟨?_, fun h ↦ h 0 0 rfl⟩
  rw [linearIndependent_iff]
  intro l hl
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (fun i ↦ _root_.zero_smul _ (δ i))] at hl
  have h0 : l 0 • (1 : InducedNearField ℚ (1 : ℚ) h1Q one_ne_zero) = 0 := by
    simpa [δ] using hl
  rw [← MulOpposite.op_unop (l 0), LeftNearField.op_smul_eq_mul, one_mul] at h0
  have h0' : MulOpposite.unop (l 0) = 0 := DistributiveSubring.ext h0
  have hl0 : l 0 = 0 := MulOpposite.unop_injective h0'
  apply Finsupp.ext
  intro i
  fin_cases i
  exact hl0

/-- **Formal counterexample refuting the missing-`i ≠ j` literal statement of Lemma 3.6(4)**. -/
theorem lemma_3_6_4_literal_counterexample :
    ¬ ∀ (F : Type) [LeftNearField F] (V : Type) [AddCommGroup V] [SMul F V]
      [NearVectorSpace F V] (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (J : Type)
      (δ : J → InducedNearField F u hu hu0),
      LinearIndependent (DistributiveSubring (InducedNearField F u hu hu0))ᵐᵒᵖ δ →
      ∀ i j : J, addAt F ((δ i).val • u) ≠ addAt F ((δ j).val • u) := by
  intro h
  have h1Q : (1 : ℚ) ∈ quasiKernel ℚ ℚ := by rw [quasiKernel_self]; trivial
  exact lemma_3_6_4_rat_counterexample.2
    (h ℚ ℚ (1 : ℚ) h1Q one_ne_zero (Fin 1) (fun _ ↦ 1) lemma_3_6_4_rat_counterexample.1)

/-- **Lemma 3.6(5) (membership conjugation)**: for `lam ≠ 0`, an element `⟨x⟩` is distributive
in `F_{lam u}` if and only if `x = lam * d * lam⁻¹` for some distributive `⟨d⟩` in `F_u`. -/
theorem lemma_3_6_5_mem_iff {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) (x : F) :
    IsDistributiveElem
        (InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam)
          (NearVectorSpace.smul_ne_zero hlam hu0))
        ⟨x⟩ ↔
      ∃ d : F, IsDistributiveElem (InducedNearField F u hu hu0) ⟨d⟩ ∧ x = lam * d * lam⁻¹ := by
  constructor
  · intro hx
    refine ⟨lam⁻¹ * x * lam, (isDistributiveElem_smul_iff hu hu0 hlam (lam⁻¹ * x * lam)).mp ?_,
      ?_⟩
    · simpa [mul_assoc, mul_inv_cancel_left₀ hlam, mul_inv_cancel₀ hlam] using hx
    · simp [mul_assoc, mul_inv_cancel_left₀ hlam, mul_inv_cancel₀ hlam]
  · rintro ⟨d, hd, rfl⟩
    exact (isDistributiveElem_smul_iff hu hu0 hlam d).mpr hd

/-- **Lemma 3.6(5) (ring isomorphism)**: conjugation `d ↦ lam * d * lam⁻¹` defines a ring
isomorphism `(F_u)_d ≃+* (F_{lam u})_d`. -/
noncomputable def lemma_3_6_5_ringEquiv {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) :
    DistributiveSubring (InducedNearField F u hu hu0) ≃+*
      DistributiveSubring
        (InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam)
          (NearVectorSpace.smul_ne_zero hlam hu0)) :=
  inducedNearFieldDistributiveRingEquiv hu hu0 hlam

/-- Evaluation of `lemma_3_6_5_ringEquiv`. -/
@[simp]
theorem lemma_3_6_5_ringEquiv_apply {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) (d : DistributiveSubring (InducedNearField F u hu hu0)) :
    (lemma_3_6_5_ringEquiv hu hu0 hlam d :
        InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam)
          (NearVectorSpace.smul_ne_zero hlam hu0)) =
      ⟨lam * (d : InducedNearField F u hu hu0).val * lam⁻¹⟩ :=
  inducedNearFieldDistributiveRingEquiv_apply hu hu0 hlam d

/-- **Remark 3.7**: in a regular near-vector space `V`, for any `u, v ∈ Q(V)*`, there exists
`lam ≠ 0` with `+ᵥ = +_{lam u}`, yielding identical distributive elements in `F_v` and
`F_{lam u}` and conjugation `(F_v)_d = lam (F_u)_d lam⁻¹`. -/
theorem remark_3_7 (hreg : IsRegular F V) {u v : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    (hv : v ∈ quasiKernel F V) (hv0 : v ≠ 0) :
    ∃ (lam : F) (hlam : lam ≠ 0),
      addAt F v = addAt F (lam • u) ∧
      (∀ x : F,
        IsDistributiveElem (InducedNearField F v hv hv0) ⟨x⟩ ↔
          IsDistributiveElem
            (InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam) (smul_ne_zero hlam hu0))
            ⟨x⟩) ∧
      (∀ x : F,
        IsDistributiveElem (InducedNearField F v hv hv0) ⟨x⟩ ↔
          ∃ d : F, IsDistributiveElem (InducedNearField F u hu hu0) ⟨d⟩ ∧
            x = lam * d * lam⁻¹) := by
  obtain ⟨lam, hlam, hadd⟩ := isRegular_iff_forall_exists_addAt_eq.mp hreg v hv hv0 u hu hu0
  have hdist_eq : ∀ x : F,
      IsDistributiveElem (InducedNearField F v hv hv0) ⟨x⟩ ↔
        IsDistributiveElem
          (InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam) (smul_ne_zero hlam hu0))
          ⟨x⟩ := by
    intro x
    simp only [isDistributiveElem_iff]
    refine ⟨fun h a b ↦ InducedNearField.ext ?_, fun h a b ↦ InducedNearField.ext ?_⟩
    · have hval := congrArg InducedNearField.val (h ⟨a.val⟩ ⟨b.val⟩)
      simpa [InducedNearField.add_val, InducedNearField.mul_val, hadd] using hval
    · have hval := congrArg InducedNearField.val (h ⟨a.val⟩ ⟨b.val⟩)
      simpa [InducedNearField.add_val, InducedNearField.mul_val, hadd] using hval
  refine ⟨lam, hlam, hadd, hdist_eq, fun x ↦ ?_⟩
  rw [hdist_eq x]
  exact lemma_3_6_5_mem_iff hu hu0 hlam x

end Lemma36AndRemark37

section Definition38ToLemma310

/-- Definition 3.8(1): the set `A_V = {+_u | u ∈ Q(V)*}` of induced additions in `V`. -/
def additionsSet (F V : Type*) [ScalarGroup F] [AddCommGroup V] [SMul F V] :
    Set (F → F → F) :=
  {f : F → F → F | ∃ (u : V) (_ : u ∈ quasiKernel F V) (_ : u ≠ 0), addAt F u = f}

/-- Definitional expansion of `additionsSet`. -/
theorem additionsSet_def (F V : Type*) [ScalarGroup F] [AddCommGroup V] [SMul F V] :
    additionsSet F V =
      {f : F → F → F | ∃ (u : V) (_ : u ∈ quasiKernel F V) (_ : u ≠ 0), addAt F u = f} := by
  rfl

/-- Elementwise characterization of `additionsSet`. -/
@[simp]
theorem mem_additionsSet_iff {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    {f : F → F → F} :
    f ∈ additionsSet F V ↔
      ∃ (u : V) (_ : u ∈ quasiKernel F V) (_ : u ≠ 0), addAt F u = f := by
  rfl

/-- Definition 3.8(2): the left-coset quotient `F_u* / (F_u)_d*` formed via
`QuotientGroup.leftRel` (without requiring normality of `(F_u)_d*`). -/
abbrev leftCosetQuotient (F : Type*) {V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) : Type _ :=
  Quotient (QuotientGroup.leftRel (distributiveUnitsSubgroup (InducedNearField F u hu hu0)))

/-- Definition 3.8(2): the canonical map `a_u : F_u* / (F_u)_d* → A_V` sending `[α]_{u, d}` to
`+_{α u}`. -/
noncomputable def additionQuotMap {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) :
    leftCosetQuotient F u hu hu0 → additionsSet F V :=
  Quotient.lift
    (fun α ↦
      ⟨addAt F ((α : InducedNearField F u hu hu0).val • u),
        (α : InducedNearField F u hu hu0).val • u,
        smul_mem_quasiKernel hu _,
        NearVectorSpace.smul_ne_zero (fun h ↦ α.ne_zero (InducedNearField.ext h)) hu0,
        rfl⟩)
    (fun α β hrel ↦ by
      apply Subtype.ext
      have hα0 : (α : InducedNearField F u hu hu0).val ≠ 0 :=
        fun h ↦ α.ne_zero (InducedNearField.ext h)
      have hβ0 : (β : InducedNearField F u hu hu0).val ≠ 0 :=
        fun h ↦ β.ne_zero (InducedNearField.ext h)
      change QuotientGroup.leftRel _ α β at hrel
      rw [QuotientGroup.leftRel_apply, mem_distributiveUnitsSubgroup_iff] at hrel
      have hcoe : (↑(α⁻¹ * β) : InducedNearField F u hu hu0) =
          ⟨(α : InducedNearField F u hu hu0).val⁻¹ * (β : InducedNearField F u hu hu0).val⟩ :=
        InducedNearField.ext (by simp)
      rw [hcoe] at hrel
      exact (addAt_smul_eq_addAt_smul_iff' hu hu0 hα0 hβ0).mpr hrel)

/-- Evaluating `additionQuotMap` on a coset representative `Quotient.mk'' α` yields
`addAt F (α.val • u)`. -/
@[simp]
theorem additionQuotMap_mk {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    (α : (InducedNearField F u hu hu0)ˣ) :
    (additionQuotMap hu hu0 (Quotient.mk'' α) : F → F → F) =
      addAt F ((α : InducedNearField F u hu hu0).val • u) := by
  rfl

/-- The map `additionQuotMap` is always injective. -/
theorem additionQuotMap_injective {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) :
    Function.Injective (additionQuotMap hu hu0) := by
  intro x y hxy
  refine Quotient.inductionOn₂ x y (fun α β h ↦ Quotient.sound ?_) hxy
  have hα0 : (α : InducedNearField F u hu hu0).val ≠ 0 :=
    fun h0 ↦ α.ne_zero (InducedNearField.ext h0)
  have hβ0 : (β : InducedNearField F u hu hu0).val ≠ 0 :=
    fun h0 ↦ β.ne_zero (InducedNearField.ext h0)
  have hadd : addAt F ((α : InducedNearField F u hu hu0).val • u) =
      addAt F ((β : InducedNearField F u hu hu0).val • u) :=
    congrArg Subtype.val h
  change QuotientGroup.leftRel _ α β
  rw [QuotientGroup.leftRel_apply, mem_distributiveUnitsSubgroup_iff]
  have hcoe : (↑(α⁻¹ * β) : InducedNearField F u hu hu0) =
      ⟨(α : InducedNearField F u hu hu0).val⁻¹ * (β : InducedNearField F u hu hu0).val⟩ :=
    InducedNearField.ext (by simp)
  rw [hcoe]
  exact (addAt_smul_eq_addAt_smul_iff' hu hu0 hα0 hβ0).mp hadd

/-- Definition 3.9: elementwise characterization of the distributive coordinate subgroup
`K(F^{(I)}) = distributiveFinsupp F ι`. -/
theorem def_3_9_mem_distributiveFinsupp_iff {F ι : Type*} [LeftNearField F] (k : ι →₀ F) :
    k ∈ distributiveFinsupp F ι ↔ ∀ i : ι, IsDistributiveElem F (k i) :=
  mem_distributiveFinsupp_iff

/-- **Lemma 3.10(1)** (`\label{Lem1}`): for `u ∈ Q(V)*`, `δ ∈ F*`, and any nonzero
`k ∈ K(F_u^{(I)})`, we have `+_{δ u} = +_{δ k}`. -/
theorem lemma_3_10_1 {F V ι : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {δ : F} (hδ : δ ≠ 0) {k : ι →₀ InducedNearField F u hu hu0}
    (hk : k ∈ distributiveFinsupp (InducedNearField F u hu hu0) ι) (hk0 : k ≠ 0) :
    addAt F (δ • u) = addAt F (δ • k) := by
  funext α β
  rw [addAt_smul hu hu0 hδ, addAt_finsuppInducedNearField_smul_distributive hk hk0 hδ]

/-- **Lemma 3.10(2)** (`\label{Lem1}`): under an `F`-isomorphism `φ : V ≃ F_u^{(I)}`,
`φ '' Q_{δ u}(V) = {v ∈ Q(F_u^{(I)})* | +ᵥ = +_{δ u}} ∪ {0} = {δ • k | k ∈ K(F_u^{(I)})}`. -/
theorem lemma_3_10_2 {F V ι : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {δ : F} (hδ : δ ≠ 0)
    (φ : NearVectorSpaceLinearEquiv F V (ι →₀ InducedNearField F u hu hu0)) :
    φ '' (quasiKernelAt F (δ • u) (smul_mem_quasiKernel hu δ)
        (NearVectorSpace.smul_ne_zero hδ hu0) : Set V) =
      {v : ι →₀ InducedNearField F u hu hu0 |
        v = 0 ∨ ∃ (_ : v ∈ quasiKernel F (ι →₀ InducedNearField F u hu hu0)),
          v ≠ 0 ∧ addAt F v = addAt F (δ • u)} ∧
    {v : ι →₀ InducedNearField F u hu hu0 |
        v = 0 ∨ ∃ (_ : v ∈ quasiKernel F (ι →₀ InducedNearField F u hu hu0)),
          v ≠ 0 ∧ addAt F v = addAt F (δ • u)} =
      {δ • k | k ∈ distributiveFinsupp (InducedNearField F u hu hu0) ι} := by
  have hδuQ := smul_mem_quasiKernel hu δ
  have hδu0 := NearVectorSpace.smul_ne_zero hδ hu0
  have hadd_φ : addAt F (φ (δ • u)) = addAt F (δ • u) :=
    funext fun α ↦ funext fun β ↦ φ.addAt_map hδuQ hδu0 α β
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmap := (φ.map_mem_quasiKernelAt_iff hδuQ hδu0).mp hx
      rw [mem_quasiKernelAt_iff, hadd_φ] at hmap
      exact hmap
    · intro hv
      refine ⟨φ.symm v, ?_, φ.apply_symm_apply v⟩
      rw [φ.map_mem_quasiKernelAt_iff hδuQ hδu0, φ.apply_symm_apply, mem_quasiKernelAt_iff,
        hadd_φ]
      exact hv
  · ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨hvQ, hv0, hvadd⟩)
      · exact ⟨0, zero_mem _, NearVectorSpace.smul_zero δ⟩
      · obtain ⟨lam, k, hk, rfl⟩ := mem_quasiKernel_finsuppInducedNearField_iff.mp hvQ
        have hlam0 : lam ≠ 0 := fun h0 ↦ hv0 (by simp [h0])
        have hk0 : k ≠ 0 := fun h0 ↦ hv0 (by simp [h0])
        have hlam_eq : addAt F (lam • u) = addAt F (δ • u) := by
          rw [lemma_3_10_1 hu hu0 hlam0 hk hk0, hvadd]
        have hdist : IsDistributiveElem (InducedNearField F u hu hu0) ⟨δ⁻¹ * lam⟩ :=
          (lemma_3_6_3 hu hu0 hlam0 hδ).mp hlam_eq
        let d : DistributiveSubring (InducedNearField F u hu hu0) := ⟨⟨δ⁻¹ * lam⟩, hdist⟩
        let dk : distributiveFinsupp (InducedNearField F u hu hu0) ι :=
          d • (⟨k, hk⟩ : distributiveFinsupp (InducedNearField F u hu hu0) ι)
        refine ⟨dk.1, dk.2, ?_⟩
        ext i
        rw [smul_finsuppInducedNearField_eq, smul_finsuppInducedNearField_eq]
        dsimp only [dk]
        rw [distributiveFinsupp_coe_smul]
        simp only [Finsupp.smul_apply, smul_eq_mul, InducedNearField.mul_val]
        dsimp only [d]
        rw [← mul_assoc, mul_inv_cancel_left₀ hδ]
    · rintro ⟨k, hk, rfl⟩
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl (NearVectorSpace.smul_zero δ)
      · exact Or.inr ⟨mem_quasiKernel_finsuppInducedNearField_iff.mpr ⟨δ, k, hk, rfl⟩,
          NearVectorSpace.smul_ne_zero hδ hk0, (lemma_3_10_1 hu hu0 hδ hk hk0).symm⟩

end Definition38ToLemma310

end Papers.arxiv_2407_17134
