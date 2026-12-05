module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Gould, Tim Stokes, "D-inverse
   constellations", arXiv:2403.17282, https://arxiv.org/abs/2403.17282. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.InverseStructure
public import Papers.arxiv_2403_17282.Constellation

/-!
# D-Regular and D-Inverse Constellations

Theory of D-regular constellations, right cancellative constellations, D-inverse constellations,
and inverse subconstellations following Gould and Stokes (`arXiv:2403.17282`, Section 3),
formalized in Lean under standard Lean axioms using left-to-right composition (`x · y` means
"first `x`, then `y`"):

1. **D-regularity and right cancellativity**: `Constellation.IsDRegular`, equality of partial
   idempotents, right identities, and projections in D-regular constellations, concrete separation
   on $\mathcal{C}_{\mathrm{Bool}}$ (`partialIdempotents_pfunConstellation_ne_rightIdentities`),
   `Constellation.IsRightCancellative`, D-regularity implies right cancellativity, Cayley embedding
   characterization of normal right-cancellative constellations into $\mathcal{I}_P$, and
   preservation of D-regularity under surjective radiants.
2. **D-inverses and D-inverse constellations**: `Constellation.IsDInverseOf`, normality
   characterization of D-inverse uniqueness, `Constellation.IsDInverse`, bundled
   `DInverseConstellation`, preservation of D-inverses under radiants and surjective radiants onto
   normal constellations, group/monoid, poset, $\mathcal{I}_X$, `PEquiv`, and inverse semigroup
   constructions (`DInverseConstellation.ofInverseSemigroup`).
3. **Cayley–Vagner–Preston representation and inverse of products**: `InverseSubconstellation`,
   isomorphism of every small D-inverse constellation onto an inverse subconstellation of
   $\mathcal{I}_Q$ (and `pequivDInverseConstellation Q`), failure of unconditional composability of
   `t' · s'` when `s · t` exists on `Bool`, and conditional anti-multiplicativity `(s · t)' =
   t' · s'` (`DInverseConstellation.inv_mul`).

## Main declarations
`Constellation.IsDRegular`, `partialIdempotents_pfunConstellation_ne_rightIdentities`,
`Constellation.partialIdempotents_eq_rightIdentities_of_isDRegular`,
`Constellation.partialIdempotents_eq_projections_of_isDRegular`,
`Constellation.IsRightCancellative`, `Constellation.IsDRegular.isRightCancellative`,
`Constellation.cayleyEmbeddingInjPFun`,
`Constellation.isNormal_and_isRightCancellative_iff_nonempty_embedding_injPFun`,
`Constellation.IsDRegular.of_surjective_isRadiant`, `Constellation.IsDInverseOf`,
`Constellation.forall_unique_isDInverseOf_iff_isNormal`, `Constellation.IsDInverse`,
`DInverseConstellation`, `DInverseConstellation.equivIsDInverse`,
`Constellation.isDInverse_iff_forall_exists_and_isNormal`,
`DInverseConstellation.map_inv_of_isRadiant`, `Constellation.isDInverse_of_surjective_isRadiant`,
`DInverseConstellation.ofGroup`, `DInverseConstellation.ofPartialOrder`,
`injPFunDInverseConstellation`, `pequivDInverseConstellation`,
`DInverseConstellation.ofInverseSemigroup`, `InverseSubconstellation`,
`DInverseConstellation.cayleyInverseSubconstellation`,
`DInverseConstellation.isoCayleyInverseSubconstellation`,
`Constellation.isDInverse_iff_exists_iso_inverseSubconstellation_injPFun`,
`DInverseConstellation.inv_mul`.

## Source correspondence
`invconst_resub.tex`, Section 3:
Subsection 3.1 and Subsection 3.2.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17282

universe u v w

/-! ### 1. D-Regular Constellations and Partial Idempotents -/

namespace Constellation
section DRegular
variable {P : Type u} (𝒬 : Constellation P)

/-- A constellation `𝒬` is D-regular if for every `a : P` there exists `b : P` with
`a · b = D(a)`. -/
def IsDRegular : Prop := ∀ a : P, ∃ b : P, 𝒬.mul? a b = some (𝒬.dom a)
lemma isDRegular_def : 𝒬.IsDRegular = (∀ a : P, ∃ b : P, 𝒬.mul? a b = some (𝒬.dom a)) := rfl
@[grind =]
theorem isDRegular_iff {𝒬 : Constellation P} :
    𝒬.IsDRegular ↔ ∀ a : P, ∃ b : P, 𝒬.mul? a b = some (𝒬.dom a) := Iff.rfl

/-- Right identities of any constellation are partial idempotents:
$\mathrm{RI}(\mathcal{Q}) \subseteq E(\mathcal{Q})$. -/
theorem rightIdentities_subset_partialIdempotents :
    rightIdentities 𝒬.mul? ⊆ partialIdempotents 𝒬.mul? := by
  rw [← 𝒬.projections_eq_rightIdentities]
  exact 𝒬.projections_subset_partialIdempotents

/-- In a D-regular constellation, every partial idempotent is a right identity:
$E(\mathcal{P}) \subseteq \mathrm{RI}(\mathcal{P})$. -/
theorem partialIdempotents_subset_rightIdentities_of_isDRegular (hD : 𝒬.IsDRegular) :
    partialIdempotents 𝒬.mul? ⊆ rightIdentities 𝒬.mul? := by
  intro e he
  rw [mem_partialIdempotents_iff, isPartialIdempotent_iff] at he
  obtain ⟨b, heb⟩ := hD e
  have hee_c : 𝒬.Comp e e := 𝒬.comp_iff_isSome.mpr (by rw [he]; rfl)
  have heb_c : 𝒬.Comp e b := 𝒬.comp_iff_isSome.mpr (by rw [heb]; rfl)
  have hed_c : 𝒬.Comp e (𝒬.dom e) := by
    have ha := 𝒬.comp_assoc hee_c heb_c
    rwa [heb, Option.bind_some] at ha
  have hr : (𝒬.mul? e b).bind (𝒬.mul? e ·) = some e := by
    rw [heb, Option.bind_some, 𝒬.mul?_dom_right hed_c]
  have hl := 𝒬.mul?_assoc_of_right hr
  rw [he, Option.bind_some, heb] at hl
  rw [← 𝒬.projections_eq_rightIdentities]
  exact ⟨e, Option.some.inj hl⟩

/-- In a D-regular constellation, partial idempotents coincide with right identities:
$E(\mathcal{P}) = \mathrm{RI}(\mathcal{P})$. -/
theorem partialIdempotents_eq_rightIdentities_of_isDRegular (hD : 𝒬.IsDRegular) :
    partialIdempotents 𝒬.mul? = rightIdentities 𝒬.mul? :=
  Set.Subset.antisymm (𝒬.partialIdempotents_subset_rightIdentities_of_isDRegular hD)
    𝒬.rightIdentities_subset_partialIdempotents

/-- In a D-regular constellation, partial idempotents coincide with projections:
$E(\mathcal{P}) = D(\mathcal{P})$. -/
theorem partialIdempotents_eq_projections_of_isDRegular (hD : 𝒬.IsDRegular) :
    partialIdempotents 𝒬.mul? = 𝒬.projections := by
  rw [𝒬.partialIdempotents_eq_rightIdentities_of_isDRegular hD, 𝒬.projections_eq_rightIdentities]

end DRegular
end Constellation

/-- In the partial-function constellation $\mathcal{C}_{\mathrm{Bool}}$, the set of right
identities is strictly smaller than the set of partial idempotents (witnessed by the constant map
`x ↦ Part.some false`). -/
theorem partialIdempotents_pfunConstellation_ne_rightIdentities :
    rightIdentities (pfunConstellation Bool).mul? ≠
      partialIdempotents (pfunConstellation Bool).mul? := by
  intro heq
  let c : Bool →. Bool := fun _ ↦ Part.some false
  have hsub : c.ran ⊆ c.Dom := fun _ _ ↦ (PFun.mem_dom c _).mpr ⟨false, Part.mem_some_iff.mpr rfl⟩
  have hcc : c.comp c = c := by
    refine PFun.ext fun x y ↦ ?_
    rw [PFun.comp_apply]
    refine (Part.mem_bind_iff (f := c x) (g := c) (b := y)).trans ?_
    simp [c]
  have hc_idem : c ∈ partialIdempotents (pfunConstellation Bool).mul? := by
    rw [mem_partialIdempotents_iff, isPartialIdempotent_iff,
      pfunConstellation_mul?_of_subset hsub, hcc]
  have hc_proj : c ∈ (pfunConstellation Bool).projections := by
    rw [(pfunConstellation Bool).projections_eq_rightIdentities, heq]
    exact hc_idem
  have hdom : (pfunConstellation Bool).dom c = c :=
    (pfunConstellation Bool).dom_eq_self_iff_mem_projections.mpr hc_proj
  rw [pfunConstellation_dom] at hdom
  have ht_dom : true ∈ c.Dom := (PFun.mem_dom c true).mpr ⟨false, Part.mem_some_iff.mpr rfl⟩
  have ht_mem : true ∈ pfunIdOn c.Dom true := mem_pfunIdOn_iff.mpr ⟨ht_dom, rfl⟩
  rw [hdom] at ht_mem
  exact Bool.noConfusion (Part.mem_some_iff.mp ht_mem)

/-- The partial-function constellation $\mathcal{C}_{\mathrm{Bool}}$ is not D-regular. -/
theorem not_isDRegular_pfunConstellation_bool : ¬ (pfunConstellation Bool).IsDRegular :=
  fun hD ↦ partialIdempotents_pfunConstellation_ne_rightIdentities
    ((pfunConstellation Bool).partialIdempotents_eq_rightIdentities_of_isDRegular hD).symm

/-! ### 2. Right Cancellative Constellations, $\mathcal{I}_X$, and Cayley Embedding -/

/-- Right cancellativity in an object-free category: `a ∘ c = b ∘ c → a = b` on composable pairs. -/
def ObjFreeCategory.IsRightCancellative {C : Type u} (𝒞 : ObjFreeCategory C) : Prop :=
  ∀ ⦃a b c : C⦄ (h₁ : 𝒞.Comp a c) (h₂ : 𝒞.Comp b c), 𝒞.comp a c h₁ = 𝒞.comp b c h₂ → a = b
lemma ObjFreeCategory.isRightCancellative_def {C : Type u} (𝒞 : ObjFreeCategory C) :
    𝒞.IsRightCancellative =
      (∀ ⦃a b c : C⦄ (h₁ : 𝒞.Comp a c) (h₂ : 𝒞.Comp b c),
        𝒞.comp a c h₁ = 𝒞.comp b c h₂ → a = b) := rfl
@[grind =]
theorem ObjFreeCategory.isRightCancellative_iff {C : Type u} {𝒞 : ObjFreeCategory C} :
    𝒞.IsRightCancellative ↔
      ∀ ⦃a b c : C⦄ (h₁ : 𝒞.Comp a c) (h₂ : 𝒞.Comp b c),
        𝒞.comp a c h₁ = 𝒞.comp b c h₂ → a = b := Iff.rfl

namespace Constellation
section RightCancellative
variable {P : Type u} (𝒬 : Constellation P)

/-- A constellation `𝒬` is right cancellative if `a · c = b · c` implies `a = b` whenever both
products are defined. -/
def IsRightCancellative : Prop :=
  ∀ ⦃a b c : P⦄ (h₁ : 𝒬.Comp a c) (h₂ : 𝒬.Comp b c), 𝒬.mul a c h₁ = 𝒬.mul b c h₂ → a = b
lemma isRightCancellative_def :
    𝒬.IsRightCancellative =
      (∀ ⦃a b c : P⦄ (h₁ : 𝒬.Comp a c) (h₂ : 𝒬.Comp b c),
        𝒬.mul a c h₁ = 𝒬.mul b c h₂ → a = b) := rfl
@[grind =]
theorem isRightCancellative_iff {𝒬 : Constellation P} :
    𝒬.IsRightCancellative ↔
      ∀ ⦃a b c : P⦄ (h₁ : 𝒬.Comp a c) (h₂ : 𝒬.Comp b c),
        𝒬.mul a c h₁ = 𝒬.mul b c h₂ → a = b := Iff.rfl

/-- `Option`-level characterization of right cancellativity: `mul? a c = some w` and
`mul? b c = some w` imply `a = b`. -/
theorem isRightCancellative_iff_mul?_eq_some :
    𝒬.IsRightCancellative ↔
      ∀ ⦃a b c w : P⦄, 𝒬.mul? a c = some w → 𝒬.mul? b c = some w → a = b := by
  refine ⟨fun hRC a b c w ha hb ↦ ?_, fun h a b c h₁ h₂ heq ↦ ?_⟩
  · have h₁ : 𝒬.Comp a c := 𝒬.comp_iff_isSome.mpr (by rw [ha]; rfl)
    have h₂ : 𝒬.Comp b c := 𝒬.comp_iff_isSome.mpr (by rw [hb]; rfl)
    exact hRC h₁ h₂ ((𝒬.mul_eq_of_mul?_eq_some ha h₁).trans (𝒬.mul_eq_of_mul?_eq_some hb h₂).symm)
  · exact h (𝒬.mul?_eq_some h₁) (heq ▸ 𝒬.mul?_eq_some h₂)

/-- Every D-regular constellation is right cancellative. -/
theorem IsDRegular.isRightCancellative {𝒬 : Constellation P} (hD : 𝒬.IsDRegular) :
    𝒬.IsRightCancellative := by
  rw [𝒬.isRightCancellative_iff_mul?_eq_some]
  intro a b c w hac hbc
  obtain ⟨d, hcd⟩ := hD c
  have had : 𝒬.Comp a (𝒬.dom c) :=
    𝒬.comp_iff_comp_dom.mp (𝒬.comp_iff_isSome.mpr (by rw [hac]; rfl))
  have hbd : 𝒬.Comp b (𝒬.dom c) :=
    𝒬.comp_iff_comp_dom.mp (𝒬.comp_iff_isSome.mpr (by rw [hbc]; rfl))
  have hra : (𝒬.mul? c d).bind (𝒬.mul? a ·) = some a := by
    rw [hcd, Option.bind_some, 𝒬.mul?_dom_right had]
  have hrb : (𝒬.mul? c d).bind (𝒬.mul? b ·) = some b := by
    rw [hcd, Option.bind_some, 𝒬.mul?_dom_right hbd]
  have hla := 𝒬.mul?_assoc_of_right hra
  have hlb := 𝒬.mul?_assoc_of_right hrb
  rw [hac, Option.bind_some] at hla
  rw [hbc, Option.bind_some] at hlb
  exact Option.some.inj (hla.symm.trans hlb)

end RightCancellative
end Constellation

/-- On the constellation reduct `𝒞.toConstellation` of an object-free category `𝒞`, constellation
right cancellativity agrees with category right cancellativity. -/
@[simp, grind =]
theorem ObjFreeCategory.isRightCancellative_toConstellation_iff {C : Type u}
    (𝒞 : ObjFreeCategory C) :
    𝒞.toConstellation.IsRightCancellative ↔ 𝒞.IsRightCancellative := Iff.rfl

/-- Every subconstellation of a right-cancellative constellation is right cancellative. -/
theorem Subconstellation.isRightCancellative_toConstellation {P : Type u} {𝒬 : Constellation P}
    (S : Subconstellation 𝒬) (hRC : 𝒬.IsRightCancellative) :
    S.toConstellation.IsRightCancellative := by
  intro a b c h₁ h₂ heq
  apply Subtype.ext
  have hval := congrArg Subtype.val heq
  rw [S.toConstellation_coe_mul h₁, S.toConstellation_coe_mul h₂] at hval
  exact hRC ((S.toConstellation_comp_iff).mp h₁) ((S.toConstellation_comp_iff).mp h₂) hval

section EmbeddingInheritance
variable {P₁ : Type u} {P₂ : Type v} {P₃ : Type w}
variable {𝒬₁ : Constellation P₁} {𝒬₂ : Constellation P₂} {𝒬₃ : Constellation P₃}

/-- Composition of constellation embeddings. -/
def ConstellationEmbedding.trans (f : ConstellationEmbedding 𝒬₁ 𝒬₂)
    (g : ConstellationEmbedding 𝒬₂ 𝒬₃) : ConstellationEmbedding 𝒬₁ 𝒬₃ where
  toFun := g ∘ f
  injective' := g.injective.comp f.injective
  isStrongRadiant' :=
    ⟨g.isRadiant.comp f.isRadiant,
      fun s t ↦ (f.isStrongRadiant.2 s t).trans (g.isStrongRadiant.2 (f s) (f t))⟩

@[simp, grind =]
theorem ConstellationEmbedding.trans_apply (f : ConstellationEmbedding 𝒬₁ 𝒬₂)
    (g : ConstellationEmbedding 𝒬₂ 𝒬₃) (x : P₁) : f.trans g x = g (f x) := rfl

/-- Every constellation isomorphism is canonically a constellation embedding. -/
def ConstellationIso.toConstellationEmbedding (e : ConstellationIso 𝒬₁ 𝒬₂) :
    ConstellationEmbedding 𝒬₁ 𝒬₂ where
  toFun := e
  injective' := EquivLike.injective e
  isStrongRadiant' := e.isStrongRadiant

@[simp, grind =]
theorem ConstellationIso.coe_toConstellationEmbedding (e : ConstellationIso 𝒬₁ 𝒬₂) :
    (e.toConstellationEmbedding : P₁ → P₂) = e := rfl

/-- Restrict the codomain of a constellation embedding `f : 𝒬₁ → 𝒬₂` to a subconstellation
`S : Subconstellation 𝒬₂` containing the range of `f`. -/
noncomputable def ConstellationEmbedding.codRestrict (f : ConstellationEmbedding 𝒬₁ 𝒬₂)
    (S : Subconstellation 𝒬₂) (hf : ∀ x : P₁, f x ∈ S) :
    ConstellationEmbedding 𝒬₁ S.toConstellation where
  toFun x := ⟨f x, hf x⟩
  injective' _ _ h := f.injective (congrArg Subtype.val h)
  isStrongRadiant' := by
    have hcomp : ∀ s t : P₁,
        𝒬₁.Comp s t ↔ S.toConstellation.Comp ⟨f s, hf s⟩ ⟨f t, hf t⟩ :=
      fun s t ↦ (f.isStrongRadiant.2 s t).trans
        (S.toConstellation_comp_iff (x := ⟨f s, hf s⟩) (y := ⟨f t, hf t⟩)).symm
    refine ⟨⟨?_, ?_⟩, hcomp⟩
    · intro s t hst
      have hsc : S.toConstellation.Comp ⟨f s, hf s⟩ ⟨f t, hf t⟩ := (hcomp s t).mp hst
      rw [𝒬₁.mul?_eq_some hst, Option.map_some, S.toConstellation.mul?_eq_some hsc]
      congr 1
      apply Subtype.ext
      rw [S.toConstellation_coe_mul hsc]
      exact (f.isRadiant.map_mul hst).symm
    · intro s
      apply Subtype.ext
      rw [S.toConstellation_coe_dom]
      exact (f.isRadiant.map_dom s).symm

@[simp, grind =]
theorem ConstellationEmbedding.coe_codRestrict_apply (f : ConstellationEmbedding 𝒬₁ 𝒬₂)
    (S : Subconstellation 𝒬₂) (hf : ∀ x : P₁, f x ∈ S) (x : P₁) :
    ((f.codRestrict S hf x : S) : P₂) = f x := rfl

/-- Normality pulls back along any constellation embedding. -/
theorem Constellation.IsNormal.of_embedding (f : ConstellationEmbedding 𝒬₁ 𝒬₂)
    (hN : 𝒬₂.IsNormal) : 𝒬₁.IsNormal := by
  intro e₁ e₂ he₁ he₂ h12 h21
  apply f.injective
  exact hN (f.isRadiant.map_mem_projections he₁) (f.isRadiant.map_mem_projections he₂)
    (f.isRadiant.comp_map h12) (f.isRadiant.comp_map h21)

/-- Right cancellativity pulls back along any constellation embedding. -/
theorem Constellation.IsRightCancellative.of_embedding (f : ConstellationEmbedding 𝒬₁ 𝒬₂)
    (hRC : 𝒬₂.IsRightCancellative) : 𝒬₁.IsRightCancellative := by
  intro a b c h₁ h₂ heq
  apply f.injective
  have hmap := congrArg f heq
  rw [f.isRadiant.map_mul h₁, f.isRadiant.map_mul h₂] at hmap
  exact hRC (f.isRadiant.comp_map h₁) (f.isRadiant.comp_map h₂) hmap

end EmbeddingInheritance

/-- The subconstellation $\mathcal{I}_X$ of injective partial maps on `X` is normal. -/
theorem isNormal_injPFunSubconstellation (X : Type u) :
    (injPFunSubconstellation X).toConstellation.IsNormal :=
  (injPFunSubconstellation X).isNormal_toConstellation (isNormal_pfunConstellation X)

/-- The subconstellation $\mathcal{I}_X$ of injective partial maps on `X` is right
cancellative. -/
theorem isRightCancellative_injPFunSubconstellation (X : Type u) :
    (injPFunSubconstellation X).toConstellation.IsRightCancellative := by
  intro a b c h₁ h₂ heq
  have hval := congrArg Subtype.val heq
  rw [(injPFunSubconstellation X).toConstellation_coe_mul h₁,
    (injPFunSubconstellation X).toConstellation_coe_mul h₂,
    pfunConstellation_mul, pfunConstellation_mul] at hval
  have ha_sub : a.1.ran ⊆ c.1.Dom :=
    pfunConstellation_comp_iff.mp (((injPFunSubconstellation X).toConstellation_comp_iff).mp h₁)
  have hb_sub : b.1.ran ⊆ c.1.Dom :=
    pfunConstellation_comp_iff.mp (((injPFunSubconstellation X).toConstellation_comp_iff).mp h₂)
  apply Subtype.ext
  refine PFun.ext fun x y ↦ ⟨fun hya ↦ ?_, fun hyb ↦ ?_⟩
  · obtain ⟨z, hzc⟩ := (PFun.mem_dom c.1 y).mp (ha_sub ⟨x, hya⟩)
    have hcomp : z ∈ (c.1.comp a.1) x := Part.mem_bind_iff.mpr ⟨y, hya, hzc⟩
    rw [hval] at hcomp
    obtain ⟨y', hy'b, hzc'⟩ := Part.mem_bind_iff.mp hcomp
    exact (c.2 hzc hzc') ▸ hy'b
  · obtain ⟨z, hzc⟩ := (PFun.mem_dom c.1 y).mp (hb_sub ⟨x, hyb⟩)
    have hcomp : z ∈ (c.1.comp b.1) x := Part.mem_bind_iff.mpr ⟨y, hyb, hzc⟩
    rw [← hval] at hcomp
    obtain ⟨y', hy'a, hzc'⟩ := Part.mem_bind_iff.mp hcomp
    exact (c.2 hzc hzc') ▸ hy'a

/-- The partial-bijection constellation `pequivConstellation X` is normal. -/
theorem isNormal_pequivConstellation (X : Type u) : (pequivConstellation X).IsNormal :=
  Constellation.IsNormal.of_embedding
    (injPFunConstellationIsoPEquiv X).symm.toConstellationEmbedding
    (isNormal_injPFunSubconstellation X)

/-- The partial-bijection constellation `pequivConstellation X` is right cancellative. -/
theorem isRightCancellative_pequivConstellation (X : Type u) :
    (pequivConstellation X).IsRightCancellative :=
  Constellation.IsRightCancellative.of_embedding
    (injPFunConstellationIsoPEquiv X).symm.toConstellationEmbedding
    (isRightCancellative_injPFunSubconstellation X)

namespace Constellation
section CayleyRightCancellative
variable {P : Type u} (𝒬 : Constellation P)

/-- Every Cayley partial map `x ↦ x · s` is injective if and only if `𝒬` is right cancellative. -/
theorem isInjPFun_cayleyMap_iff :
    (∀ s : P, IsInjPFun (𝒬.cayleyMap s)) ↔ 𝒬.IsRightCancellative := by
  rw [𝒬.isRightCancellative_iff_mul?_eq_some]
  simp only [isInjPFun_iff, mem_cayleyMap_iff]
  exact ⟨fun h a b c w hac hbc ↦ h c hac hbc, fun h s x₁ x₂ y hx₁ hx₂ ↦ h hx₁ hx₂⟩

/-- Cayley embedding of a normal right-cancellative constellation `𝒬 : Constellation P` into the
constellation $\mathcal{I}_P$ of injective partial maps on `P`. -/
noncomputable def cayleyEmbeddingInjPFun (hN : 𝒬.IsNormal) (hRC : 𝒬.IsRightCancellative) :
    ConstellationEmbedding 𝒬 (injPFunSubconstellation P).toConstellation :=
  (𝒬.cayleyEmbedding hN).codRestrict (injPFunSubconstellation P)
    (fun s ↦ 𝒬.isInjPFun_cayleyMap_iff.mpr hRC s)

@[simp, grind =]
theorem cayleyEmbeddingInjPFun_coe_apply (hN : 𝒬.IsNormal) (hRC : 𝒬.IsRightCancellative) (s : P) :
    ((𝒬.cayleyEmbeddingInjPFun hN hRC s : injPFunSubconstellation P) : P →. P) =
      𝒬.cayleyMap s := rfl

/-- Cayley embedding of a normal right-cancellative constellation `𝒬 : Constellation P` into
`pequivConstellation P`. -/
noncomputable def cayleyEmbeddingPEquiv (hN : 𝒬.IsNormal) (hRC : 𝒬.IsRightCancellative) :
    ConstellationEmbedding 𝒬 (pequivConstellation P) :=
  (𝒬.cayleyEmbeddingInjPFun hN hRC).trans
    (injPFunConstellationIsoPEquiv P).toConstellationEmbedding

/-- A small constellation `𝒬 : Constellation P` is normal and right cancellative if and only if it
embeds in $\mathcal{I}_P$. -/
theorem isNormal_and_isRightCancellative_iff_nonempty_embedding_injPFun :
    (𝒬.IsNormal ∧ 𝒬.IsRightCancellative) ↔
      Nonempty (ConstellationEmbedding 𝒬 (injPFunSubconstellation P).toConstellation) :=
  ⟨fun ⟨hN, hRC⟩ ↦ ⟨𝒬.cayleyEmbeddingInjPFun hN hRC⟩,
    fun ⟨f⟩ ↦
      ⟨IsNormal.of_embedding f (isNormal_injPFunSubconstellation P),
        IsRightCancellative.of_embedding f (isRightCancellative_injPFunSubconstellation P)⟩⟩

/-- Equivalent `PEquiv` formulation: `𝒬` is normal and right cancellative if and only if it embeds
in `pequivConstellation P`. -/
theorem isNormal_and_isRightCancellative_iff_nonempty_embedding_pequiv :
    (𝒬.IsNormal ∧ 𝒬.IsRightCancellative) ↔
      Nonempty (ConstellationEmbedding 𝒬 (pequivConstellation P)) :=
  ⟨fun ⟨hN, hRC⟩ ↦ ⟨𝒬.cayleyEmbeddingPEquiv hN hRC⟩,
    fun ⟨f⟩ ↦
      ⟨IsNormal.of_embedding f (isNormal_pequivConstellation P),
        IsRightCancellative.of_embedding f (isRightCancellative_pequivConstellation P)⟩⟩

/-- Surjective radiant images of D-regular constellations are D-regular. -/
theorem IsDRegular.of_surjective_isRadiant {Q : Type v} {𝒬₁ : Constellation P}
    {𝒬₂ : Constellation Q} (h₁ : 𝒬₁.IsDRegular) {ρ : P → Q} (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ)
    (hsurj : Function.Surjective ρ) : 𝒬₂.IsDRegular := by
  intro q
  obtain ⟨s, rfl⟩ := hsurj q
  obtain ⟨t, hst⟩ := h₁ s
  have hst_c : 𝒬₁.Comp s t := 𝒬₁.comp_iff_isSome.mpr (by rw [hst]; rfl)
  refine ⟨ρ t, ?_⟩
  rw [hρ.map_mul? hst_c, hst, Option.map_some, hρ.map_dom s]

end CayleyRightCancellative
end Constellation

/-! ### 3. D-Inverses, Normality Characterization, and `DInverseConstellation` -/

namespace Constellation
section DInversePredicate
variable {P : Type u} (𝒬 : Constellation P)

/-- Element `t` is a D-inverse of `s` in `𝒬` if `s · t = D(s)` and `t · s = D(t)`. -/
def IsDInverseOf (s t : P) : Prop :=
  𝒬.mul? s t = some (𝒬.dom s) ∧ 𝒬.mul? t s = some (𝒬.dom t)
lemma isDInverseOf_def (s t : P) :
    𝒬.IsDInverseOf s t = (𝒬.mul? s t = some (𝒬.dom s) ∧ 𝒬.mul? t s = some (𝒬.dom t)) := rfl
@[grind =]
theorem isDInverseOf_iff {𝒬 : Constellation P} {s t : P} :
    𝒬.IsDInverseOf s t ↔ 𝒬.mul? s t = some (𝒬.dom s) ∧ 𝒬.mul? t s = some (𝒬.dom t) := Iff.rfl

/-- Symmetry of the D-inverse relation. -/
@[symm]
theorem IsDInverseOf.symm {𝒬 : Constellation P} {s t : P} (h : 𝒬.IsDInverseOf s t) :
    𝒬.IsDInverseOf t s := ⟨h.2, h.1⟩

/-- `s` has D-inverse `t` if and only if `t` has D-inverse `s`. -/
theorem isDInverseOf_comm {s t : P} : 𝒬.IsDInverseOf s t ↔ 𝒬.IsDInverseOf t s :=
  ⟨IsDInverseOf.symm, IsDInverseOf.symm⟩

theorem IsDInverseOf.comp_right {𝒬 : Constellation P} {s t : P} (h : 𝒬.IsDInverseOf s t) :
    𝒬.Comp s t := 𝒬.comp_iff_isSome.mpr (by rw [h.1]; rfl)

theorem IsDInverseOf.comp_left {𝒬 : Constellation P} {s t : P} (h : 𝒬.IsDInverseOf s t) :
    𝒬.Comp t s := 𝒬.comp_iff_isSome.mpr (by rw [h.2]; rfl)

/-- Every projection $e \in D(\mathcal{Q})$ is a D-inverse of itself. -/
theorem isDInverseOf_self_of_mem_projections {e : P} (he : e ∈ 𝒬.projections) :
    𝒬.IsDInverseOf e e := by
  have hd : 𝒬.dom e = e := 𝒬.dom_eq_self_iff_mem_projections.mpr he
  have hm : 𝒬.mul? e e = some e := 𝒬.mul?_self_of_mem_projections he
  exact ⟨hd.symm ▸ hm, hd.symm ▸ hm⟩

/-- For every `s : P`, `D(s)` is a D-inverse of itself. -/
theorem isDInverseOf_dom (s : P) : 𝒬.IsDInverseOf (𝒬.dom s) (𝒬.dom s) :=
  𝒬.isDInverseOf_self_of_mem_projections (𝒬.dom_mem_projections s)

private lemma natLE_of_isDInverseOf {s t₁ t₂ : P} (h₁ : 𝒬.IsDInverseOf s t₁)
    (h₂ : 𝒬.IsDInverseOf s t₂) : 𝒬.NatLE t₁ t₂ := by
  have ht₁d : 𝒬.Comp t₁ (𝒬.dom s) := by
    have ha := 𝒬.comp_assoc h₁.comp_left h₂.comp_right
    rwa [h₂.1, Option.bind_some] at ha
  have hr : (𝒬.mul? s t₂).bind (𝒬.mul? t₁ ·) = some t₁ := by
    rw [h₂.1, Option.bind_some, 𝒬.mul?_dom_right ht₁d]
  have hl := 𝒬.mul?_assoc_of_right hr
  rw [h₁.2, Option.bind_some] at hl
  exact 𝒬.natLE_iff_mul?_dom.mpr hl

/-- Each element of `𝒬` has at most one D-inverse if and only if `𝒬` is normal. -/
theorem forall_unique_isDInverseOf_iff_isNormal :
    (∀ s t₁ t₂ : P, 𝒬.IsDInverseOf s t₁ → 𝒬.IsDInverseOf s t₂ → t₁ = t₂) ↔ 𝒬.IsNormal := by
  refine ⟨fun huniq e f he hf hef hfe ↦ ?_, fun hN s t₁ t₂ h₁ h₂ ↦ ?_⟩
  · have hef_inv : 𝒬.IsDInverseOf e f := by
      refine ⟨?_, ?_⟩
      · rw [𝒬.dom_eq_self_iff_mem_projections.mpr he]
        exact 𝒬.mul?_right_of_mem_projections hf hef
      · rw [𝒬.dom_eq_self_iff_mem_projections.mpr hf]
        exact 𝒬.mul?_right_of_mem_projections he hfe
    exact huniq e e f (𝒬.isDInverseOf_self_of_mem_projections he) hef_inv
  · exact 𝒬.natLE_antisymm hN (𝒬.natLE_of_isDInverseOf h₁ h₂) (𝒬.natLE_of_isDInverseOf h₂ h₁)

/-- `Set.Subsingleton` form of D-inverse uniqueness: every D-inverse fiber is a subsingleton if and
only if `𝒬` is normal. -/
theorem subsingleton_isDInverseOf_iff_isNormal :
    (∀ s : P, {t : P | 𝒬.IsDInverseOf s t}.Subsingleton) ↔ 𝒬.IsNormal := by
  rw [← 𝒬.forall_unique_isDInverseOf_iff_isNormal]
  exact ⟨fun h s t₁ t₂ h₁ h₂ ↦ h s h₁ h₂, fun h s t₁ ht₁ t₂ ht₂ ↦ h s t₁ t₂ ht₁ ht₂⟩

/-- A constellation `𝒬` is a D-inverse constellation if every element has a unique D-inverse. -/
def IsDInverse : Prop := ∀ s : P, ∃! t : P, 𝒬.IsDInverseOf s t
lemma isDInverse_def : 𝒬.IsDInverse = (∀ s : P, ∃! t : P, 𝒬.IsDInverseOf s t) := rfl
@[grind =] theorem isDInverse_iff {𝒬 : Constellation P} :
    𝒬.IsDInverse ↔ ∀ s : P, ∃! t : P, 𝒬.IsDInverseOf s t := Iff.rfl

/-- Every D-inverse constellation is D-regular. -/
theorem IsDInverse.isDRegular {𝒬 : Constellation P} (h : 𝒬.IsDInverse) : 𝒬.IsDRegular :=
  fun a ↦ let ⟨b, hb, _⟩ := h a; ⟨b, hb.1⟩

/-- Every D-inverse constellation is normal. -/
theorem IsDInverse.isNormal {𝒬 : Constellation P} (h : 𝒬.IsDInverse) : 𝒬.IsNormal :=
  𝒬.forall_unique_isDInverseOf_iff_isNormal.mp fun s _ _ h₁ h₂ ↦ (h s).unique h₁ h₂

/-- Every D-inverse constellation is right cancellative. -/
theorem IsDInverse.isRightCancellative {𝒬 : Constellation P} (h : 𝒬.IsDInverse) :
    𝒬.IsRightCancellative := h.isDRegular.isRightCancellative

/-- Chosen unique D-inverse `s'` of `s` under `h : 𝒬.IsDInverse`. -/
noncomputable def IsDInverse.dinv {𝒬 : Constellation P} (h : 𝒬.IsDInverse) (s : P) : P :=
  Classical.choose (h s)
theorem IsDInverse.isDInverseOf_dinv {𝒬 : Constellation P} (h : 𝒬.IsDInverse) (s : P) :
    𝒬.IsDInverseOf s (h.dinv s) := (Classical.choose_spec (h s)).1
theorem IsDInverse.dinv_unique {𝒬 : Constellation P} (h : 𝒬.IsDInverse) {s t : P}
    (hst : 𝒬.IsDInverseOf s t) : t = h.dinv s := (Classical.choose_spec (h s)).2 t hst

/-- A constellation `𝒬` is D-inverse if and only if every element has at least one D-inverse and `𝒬`
is normal. -/
theorem isDInverse_iff_forall_exists_and_isNormal :
    𝒬.IsDInverse ↔ (∀ s : P, ∃ t : P, 𝒬.IsDInverseOf s t) ∧ 𝒬.IsNormal :=
  ⟨fun h ↦ ⟨fun s ↦ ⟨h.dinv s, h.isDInverseOf_dinv s⟩, h.isNormal⟩,
    fun ⟨hex, hN⟩ s ↦
      let ⟨t, ht⟩ := hex s
      ⟨t, ht, fun t' ht' ↦ 𝒬.forall_unique_isDInverseOf_iff_isNormal.mpr hN s t' t ht' ht⟩⟩

end DInversePredicate
end Constellation

/-- A bundled D-inverse constellation on `Q`: a constellation equipped with a unary D-inverse
operation `inv` (`s ↦ s'`) such that `s'` is the unique D-inverse of `s`. -/
@[ext]
structure DInverseConstellation (Q : Type u) extends Constellation Q where
  /-- Unary D-inverse operation $s \mapsto s'$. -/
  inv : Q → Q
  /-- Right D-inverse law: $s \cdot s' = D(s)$. -/
  mul?_self_inv : ∀ s : Q, toConstellation.mul? s (inv s) = some (toConstellation.dom s)
  /-- Left D-inverse law: $s' \cdot s = D(s')$. -/
  mul?_inv_self : ∀ s : Q, toConstellation.mul? (inv s) s = some (toConstellation.dom (inv s))
  /-- Uniqueness of the D-inverse of `s`. -/
  inv_unique : ∀ ⦃s t : Q⦄, toConstellation.IsDInverseOf s t → t = inv s

/-- Promote a constellation `𝒬` satisfying `𝒬.IsDInverse` to a bundled `DInverseConstellation`. -/
noncomputable def Constellation.IsDInverse.toDInverseConstellation {Q : Type u}
    {𝒬 : Constellation Q} (h : 𝒬.IsDInverse) : DInverseConstellation Q where
  toConstellation := 𝒬
  inv := h.dinv
  mul?_self_inv s := by exact (h.isDInverseOf_dinv s).1
  mul?_inv_self s := by exact (h.isDInverseOf_dinv s).2
  inv_unique {_ _} hst := by exact h.dinv_unique hst

@[simp, grind =] theorem Constellation.IsDInverse.toDInverseConstellation_toConstellation
    {Q : Type u} {𝒬 : Constellation Q} (h : 𝒬.IsDInverse) :
    h.toDInverseConstellation.toConstellation = 𝒬 := rfl
@[simp, grind =] theorem Constellation.IsDInverse.toDInverseConstellation_inv {Q : Type u}
    {𝒬 : Constellation Q} (h : 𝒬.IsDInverse) (s : Q) :
    h.toDInverseConstellation.inv s = h.dinv s := rfl

namespace DInverseConstellation
section Basic
variable {Q : Type u} (𝒬 : DInverseConstellation Q)

/-- For every `s : Q`, `𝒬.inv s` is a D-inverse of `s`. -/
theorem isDInverseOf_inv (s : Q) : 𝒬.IsDInverseOf s (𝒬.inv s) :=
  ⟨𝒬.mul?_self_inv s, 𝒬.mul?_inv_self s⟩

/-- `t` is a D-inverse of `s` in `𝒬` if and only if `t = 𝒬.inv s`. -/
theorem isDInverseOf_iff_eq_inv {s t : Q} : 𝒬.IsDInverseOf s t ↔ t = 𝒬.inv s :=
  ⟨fun h ↦ 𝒬.inv_unique h, fun h ↦ h ▸ 𝒬.isDInverseOf_inv s⟩

/-- Two bundled D-inverse constellations with the same underlying constellation are equal. -/
theorem ext_toConstellation {𝒬₁ 𝒬₂ : DInverseConstellation Q}
    (h : 𝒬₁.toConstellation = 𝒬₂.toConstellation) : 𝒬₁ = 𝒬₂ := by
  rcases 𝒬₁ with ⟨𝒞₁, i₁, hs₁, hi₁, hu₁⟩
  rcases 𝒬₂ with ⟨𝒞₂, i₂, hs₂, hi₂, hu₂⟩
  dsimp only at h; subst h
  have hinv : i₁ = i₂ := funext fun s ↦ hu₂ ⟨hs₁ s, hi₁ s⟩
  subst hinv; rfl

/-- Two bundled D-inverse constellations with the same partial binary operation `mul?` are equal. -/
theorem ext_mul? {𝒬₁ 𝒬₂ : DInverseConstellation Q} (h : 𝒬₁.mul? = 𝒬₂.mul?) : 𝒬₁ = 𝒬₂ :=
  ext_toConstellation (Constellation.ext h)

/-- The underlying constellation of a `DInverseConstellation` satisfies
`Constellation.IsDInverse`. -/
theorem isDInverse : 𝒬.IsDInverse :=
  fun s ↦ ⟨𝒬.inv s, 𝒬.isDInverseOf_inv s, fun _ ht ↦ 𝒬.inv_unique ht⟩

/-- Canonical equivalence between bundled `DInverseConstellation Q` and subtypes
`{𝒬 : Constellation Q // 𝒬.IsDInverse}`. -/
noncomputable def equivIsDInverse :
    DInverseConstellation Q ≃ {𝒬 : Constellation Q // 𝒬.IsDInverse} where
  toFun 𝒬 := ⟨𝒬.toConstellation, 𝒬.isDInverse⟩
  invFun p := p.2.toDInverseConstellation
  left_inv _ := ext_toConstellation rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =] theorem equivIsDInverse_coe (𝒬 : DInverseConstellation Q) :
    (equivIsDInverse 𝒬 : Constellation Q) = 𝒬.toConstellation := rfl
@[simp, grind =] theorem equivIsDInverse_symm_toConstellation
    (p : {𝒬 : Constellation Q // 𝒬.IsDInverse}) :
    ((equivIsDInverse (Q := Q)).symm p).toConstellation = p.1 := rfl

/-- Every `DInverseConstellation` is D-regular. -/
theorem isDRegular : 𝒬.IsDRegular := 𝒬.isDInverse.isDRegular
/-- Every `DInverseConstellation` is normal. -/
theorem isNormal : 𝒬.IsNormal := 𝒬.isDInverse.isNormal
/-- Every `DInverseConstellation` is right cancellative. -/
theorem isRightCancellative : 𝒬.IsRightCancellative := 𝒬.isDInverse.isRightCancellative

/-- D-inversion is involutive: $(s')' = s$. -/
@[simp, grind =] theorem inv_inv (s : Q) : 𝒬.inv (𝒬.inv s) = s :=
  (𝒬.inv_unique (𝒬.isDInverseOf_inv s).symm).symm

/-- Every projection $e \in D(\mathcal{Q})$ is its own D-inverse: $e' = e$. -/
theorem inv_eq_self_of_mem_projections {e : Q} (he : e ∈ 𝒬.projections) : 𝒬.inv e = e :=
  (𝒬.inv_unique (𝒬.isDInverseOf_self_of_mem_projections he)).symm

/-- Every domain projection $D(s)$ is fixed by D-inversion: $D(s)' = D(s)$. -/
@[simp, grind =] theorem inv_dom (s : Q) : 𝒬.inv (𝒬.dom s) = 𝒬.dom s :=
  𝒬.inv_eq_self_of_mem_projections (𝒬.dom_mem_projections s)

/-- `s · s'` is always defined in a D-inverse constellation. -/
theorem comp_self_inv (s : Q) : 𝒬.Comp s (𝒬.inv s) := (𝒬.isDInverseOf_inv s).comp_right
/-- `s' · s` is always defined in a D-inverse constellation. -/
theorem comp_inv_self (s : Q) : 𝒬.Comp (𝒬.inv s) s := (𝒬.isDInverseOf_inv s).comp_left

/-- Right D-inverse product formula: $s \cdot s' = D(s)$. -/
@[simp, grind =]
theorem mul_self_inv (s : Q) (h : 𝒬.Comp s (𝒬.inv s) := 𝒬.comp_self_inv s) :
    𝒬.mul s (𝒬.inv s) h = 𝒬.dom s :=
  𝒬.mul_eq_of_mul?_eq_some (𝒬.mul?_self_inv s) h

/-- Left D-inverse product formula: $s' \cdot s = D(s')$. -/
@[simp, grind =]
theorem mul_inv_self (s : Q) (h : 𝒬.Comp (𝒬.inv s) s := 𝒬.comp_inv_self s) :
    𝒬.mul (𝒬.inv s) s h = 𝒬.dom (𝒬.inv s) :=
  𝒬.mul_eq_of_mul?_eq_some (𝒬.mul?_inv_self s) h

/-- `s · D(s')` is always defined in a D-inverse constellation. -/
theorem comp_self_dom_inv (s : Q) : 𝒬.Comp s (𝒬.dom (𝒬.inv s)) := by
  have ha := 𝒬.comp_assoc (𝒬.comp_self_inv s) (𝒬.comp_inv_self s)
  rwa [𝒬.mul?_inv_self s, Option.bind_some] at ha

/-- Right identity action of `D(s')` on `s`: $s \cdot D(s') = s$. -/
@[simp, grind =]
theorem mul?_self_dom_inv (s : Q) : 𝒬.mul? s (𝒬.dom (𝒬.inv s)) = some s :=
  𝒬.mul?_dom_right (𝒬.comp_self_dom_inv s)

/-- `(s · s') · s = s` at the `Option` level. -/
theorem mul?_mul_self_inv_self (s : Q) : (𝒬.mul? s (𝒬.inv s)).bind (𝒬.mul? · s) = some s := by
  rw [𝒬.mul?_self_inv s, Option.bind_some, 𝒬.mul?_dom_self s]

/-- `s · (s' · s) = s` at the `Option` level. -/
theorem mul?_self_mul_inv_self (s : Q) : (𝒬.mul? (𝒬.inv s) s).bind (𝒬.mul? s ·) = some s := by
  rw [𝒬.mul?_inv_self s, Option.bind_some, 𝒬.mul?_self_dom_inv s]

/-- Totalized triple product identity: $(s \cdot s') \cdot s = s$. -/
theorem mul_self_inv_mul_self (s : Q) :
    𝒬.mul (𝒬.mul s (𝒬.inv s) (𝒬.comp_self_inv s)) s
      (𝒬.comp_mul_left (𝒬.comp_self_inv s) (𝒬.comp_inv_self s)) = s := by
  simp

/-- Totalized triple product identity: $s \cdot (s' \cdot s) = s$. -/
theorem mul_self_mul_inv_self (s : Q) :
    𝒬.mul s (𝒬.mul (𝒬.inv s) s (𝒬.comp_inv_self s))
      (𝒬.comp_mul_right (𝒬.comp_self_inv s) (𝒬.comp_inv_self s)) = s := by
  simp

/-- D-inversion is monotone with respect to the natural order `NatLE`:
`s ≤ t → s' ≤ t'`. -/
theorem inv_natLE_inv {s t : Q} (hst : 𝒬.NatLE s t) : 𝒬.NatLE (𝒬.inv s) (𝒬.inv t) := by
  have hdom : 𝒬.mul? (𝒬.dom s) (𝒬.dom t) = some (𝒬.dom s) :=
    (𝒬.natLE_projections_iff_mul?_eq (𝒬.dom_mem_projections s) (𝒬.dom_mem_projections t)).mp
      (𝒬.dom_natLE_dom hst)
  have hr1 : (𝒬.mul? t (𝒬.inv t)).bind (𝒬.mul? (𝒬.dom s) ·) = some (𝒬.dom s) := by
    rw [𝒬.mul?_self_inv t, Option.bind_some, hdom]
  have hl1 := 𝒬.mul?_assoc_of_right hr1
  rw [𝒬.natLE_iff_mul?_dom.mp hst, Option.bind_some] at hl1
  have hst'_c : 𝒬.Comp s (𝒬.inv t) := 𝒬.comp_iff_isSome.mpr (by rw [hl1]; rfl)
  have hsd_c : 𝒬.Comp (𝒬.inv s) (𝒬.dom s) := by
    have ha := 𝒬.comp_assoc (𝒬.comp_inv_self s) hst'_c
    rwa [hl1, Option.bind_some] at ha
  have hr2 : (𝒬.mul? s (𝒬.inv t)).bind (𝒬.mul? (𝒬.inv s) ·) = some (𝒬.inv s) := by
    rw [hl1, Option.bind_some, 𝒬.mul?_dom_right hsd_c]
  have hl2 := 𝒬.mul?_assoc_of_right hr2
  rw [𝒬.mul?_inv_self s, Option.bind_some] at hl2
  exact 𝒬.natLE_iff_mul?_dom.mpr hl2

end Basic
end DInverseConstellation

/-! ### 4. Radiant Preservation of D-Inverses -/

section RadiantDInverse
variable {P : Type u} {Q : Type v}

/-- Every radiant preserves the D-inverse relation `IsDInverseOf`. -/
theorem IsRadiant.map_isDInverseOf {𝒬₁ : Constellation P} {𝒬₂ : Constellation Q} {ρ : P → Q}
    (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) {s t : P} (hst : 𝒬₁.IsDInverseOf s t) :
    𝒬₂.IsDInverseOf (ρ s) (ρ t) := by
  refine ⟨?_, ?_⟩
  · rw [hρ.map_mul? hst.comp_right, hst.1, Option.map_some, hρ.map_dom s]
  · rw [hρ.map_mul? hst.comp_left, hst.2, Option.map_some, hρ.map_dom t]

/-- Every radiant between bundled D-inverse constellations preserves D-inverses:
$\rho(s') = (\rho s)'$. -/
theorem DInverseConstellation.map_inv_of_isRadiant (𝒬₁ : DInverseConstellation P)
    (𝒬₂ : DInverseConstellation Q) {ρ : P → Q}
    (hρ : IsRadiant 𝒬₁.toConstellation 𝒬₂.toConstellation ρ) (s : P) :
    ρ (𝒬₁.inv s) = 𝒬₂.inv (ρ s) :=
  𝒬₂.inv_unique (hρ.map_isDInverseOf (𝒬₁.isDInverseOf_inv s))

/-- Bundled `Radiant` preservation of D-inverses. -/
@[simp, grind =]
theorem Radiant.map_inv {𝒬₁ : DInverseConstellation P} {𝒬₂ : DInverseConstellation Q}
    (f : Radiant 𝒬₁.toConstellation 𝒬₂.toConstellation) (s : P) :
    f (𝒬₁.inv s) = 𝒬₂.inv (f s) :=
  𝒬₁.map_inv_of_isRadiant 𝒬₂ f.isRadiant s

/-- If `𝒬₁` is a D-inverse constellation, `𝒬₂` is normal, and `ρ : P → Q` is a surjective radiant,
then `𝒬₂` is D-inverse and `(ρ s)' = ρ (s')`. -/
theorem Constellation.isDInverse_of_surjective_isRadiant {𝒬₁ : Constellation P}
    {𝒬₂ : Constellation Q} (h₁ : 𝒬₁.IsDInverse) (h₂ : 𝒬₂.IsNormal) {ρ : P → Q}
    (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) (hsurj : Function.Surjective ρ) :
    𝒬₂.IsDInverse ∧
      ∀ (h₂D : 𝒬₂.IsDInverse) (s : P), h₂D.dinv (ρ s) = ρ (h₁.dinv s) := by
  have h₂D : 𝒬₂.IsDInverse := by
    rw [𝒬₂.isDInverse_iff_forall_exists_and_isNormal]
    refine ⟨fun q ↦ ?_, h₂⟩
    obtain ⟨s, rfl⟩ := hsurj q
    exact ⟨ρ (h₁.dinv s), hρ.map_isDInverseOf (h₁.isDInverseOf_dinv s)⟩
  exact ⟨h₂D, fun hD s ↦ (hD.dinv_unique (hρ.map_isDInverseOf (h₁.isDInverseOf_dinv s))).symm⟩

end RadiantDInverse

/-! ### 5. Examples: Groups vs Monoids, Posets, $\mathcal{I}_X$, and Inverse Semigroups -/

section Examples

/-- Every object-free groupoid forms a D-inverse constellation under its category reduct. -/
noncomputable def ObjFreeGroupoid.toDInverseConstellation {Q : Type u} (𝒬 : ObjFreeGroupoid Q) :
    DInverseConstellation Q where
  toConstellation := 𝒬.toObjFreeCategory.toConstellation
  inv := 𝒬.inv
  mul?_self_inv s := by simp [𝒬.comp?_self_inv s]
  mul?_inv_self s := by simp [𝒬.comp?_inv_self s, 𝒬.dom_inv s]
  inv_unique {s t} hst := by
    have h : 𝒬.comp? s t = some (𝒬.dom s) := by
      simpa [ObjFreeCategory.toConstellation_dom] using hst.1
    exact 𝒬.inv_eq_of_comp?_eq_dom h

@[simp, grind =]
theorem ObjFreeGroupoid.toDInverseConstellation_toConstellation {Q : Type u}
    (𝒬 : ObjFreeGroupoid Q) :
    𝒬.toDInverseConstellation.toConstellation = 𝒬.toObjFreeCategory.toConstellation := rfl

@[simp, grind =]
theorem ObjFreeGroupoid.toDInverseConstellation_inv {Q : Type u} (𝒬 : ObjFreeGroupoid Q) (s : Q) :
    𝒬.toDInverseConstellation.inv s = 𝒬.inv s := rfl

/-- A monoid viewed as a constellation is D-inverse if and only if every element is a unit. -/
theorem Constellation.isDInverse_ofMonoid_iff_forall_isUnit (M : Type u) [Monoid M] :
    (ObjFreeCategory.ofMonoid M).toConstellation.IsDInverse ↔ ∀ m : M, IsUnit m := by
  let 𝒬 := (ObjFreeCategory.ofMonoid M).toConstellation
  have hinv_iff : ∀ s t : M, 𝒬.IsDInverseOf s t ↔ s * t = 1 ∧ t * s = 1 := by
    intro s t
    simp [𝒬, Constellation.IsDInverseOf]
  refine ⟨fun hD m ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨t, ht, _⟩ := hD m
    obtain ⟨h1, h2⟩ := (hinv_iff m t).mp ht
    exact ⟨⟨m, t, h1, h2⟩, rfl⟩
  · rw [𝒬.isDInverse_iff_forall_exists_and_isNormal]
    refine ⟨fun m ↦ ⟨↑(hu m).unit⁻¹, (hinv_iff m _).mpr ?_⟩,
      Constellation.isNormal_toConstellation (ObjFreeCategory.ofMonoid M)⟩
    exact ⟨(hu m).mul_val_inv, (hu m).val_inv_mul⟩

/-- A monoid viewed as a constellation is D-inverse if and only if it extends to a `Group`
structure on the same `Monoid`. -/
theorem Constellation.isDInverse_ofMonoid_iff_nonempty_group (M : Type u) [Monoid M] :
    (ObjFreeCategory.ofMonoid M).toConstellation.IsDInverse ↔
      Nonempty {G : Group M // G.toMonoid = ‹Monoid M›} := by
  rw [Constellation.isDInverse_ofMonoid_iff_forall_isUnit]
  refine ⟨fun hu ↦ ?_, fun ⟨⟨G, hG⟩⟩ m ↦ ?_⟩
  · refine ⟨⟨{ ‹Monoid M› with
      inv := fun m ↦ ↑(hu m).unit⁻¹
      inv_mul_cancel := fun m ↦ (hu m).val_inv_mul }, rfl⟩⟩
  · let instG : Group M := G
    have hmul : ∀ a b : M, @HMul.hMul M M M (@instHMul M ‹Monoid M›.toMul) a b =
        @HMul.hMul M M M (@instHMul M G.toMul) a b := by
      rw [← hG]; intro _ _; rfl
    have hone : @OfNat.ofNat M 1 (@One.toOfNat1 M ‹Monoid M›.toOne) =
        @OfNat.ofNat M 1 (@One.toOfNat1 M G.toOne) := by
      rw [← hG]
    exact ⟨⟨m, @Inv.inv M G.toInv m,
      by rw [hmul, hone]; exact @mul_inv_cancel M G m,
      by rw [hmul, hone]; exact @inv_mul_cancel M G m⟩, rfl⟩

/-- Every group `G` forms a D-inverse constellation with single projection `1` and `inv g = g⁻¹`. -/
noncomputable def DInverseConstellation.ofGroup (G : Type u) [Group G] :
    DInverseConstellation G :=
  (ObjFreeGroupoid.ofGroup G).toDInverseConstellation

@[simp, grind =]
theorem DInverseConstellation.ofGroup_toConstellation (G : Type u) [Group G] :
    (ofGroup G).toConstellation = (ObjFreeCategory.ofMonoid G).toConstellation := rfl

@[simp, grind =]
theorem DInverseConstellation.ofGroup_inv (G : Type u) [Group G] (g : G) :
    (ofGroup G).inv g = g⁻¹ := rfl

/-- The preorder constellation `Constellation.ofPreorder P` is D-inverse if and only if `(P, ≤)`
is antisymmetric. -/
theorem Constellation.isDInverse_ofPreorder_iff (P : Type u) [Preorder P] :
    (Constellation.ofPreorder P).IsDInverse ↔ Std.Antisymm (fun a b : P ↦ a ≤ b) := by
  rw [(Constellation.ofPreorder P).isDInverse_iff_forall_exists_and_isNormal,
    Constellation.isNormal_ofPreorder_iff]
  refine ⟨And.right, fun hanti ↦ ⟨fun e ↦ ⟨e, ?_⟩, hanti⟩⟩
  exact (Constellation.ofPreorder P).isDInverseOf_self_of_mem_projections (by simp)

/-- Every poset `P` forms a D-inverse constellation under `Constellation.ofPartialOrder P`. -/
theorem Constellation.isDInverse_ofPartialOrder (P : Type u) [PartialOrder P] :
    (Constellation.ofPartialOrder P).IsDInverse :=
  (Constellation.isDInverse_ofPreorder_iff P).mpr inferInstance

/-- Bundled D-inverse constellation associated with a poset `(P, ≤)`, with `inv e = e`. -/
noncomputable def DInverseConstellation.ofPartialOrder (P : Type u) [PartialOrder P] :
    DInverseConstellation P where
  toConstellation := Constellation.ofPartialOrder P
  inv e := e
  mul?_self_inv e := by
    change (Constellation.ofPreorder P).mul? e e = some ((Constellation.ofPreorder P).dom e)
    simp
  mul?_inv_self e := by
    change (Constellation.ofPreorder P).mul? e e = some ((Constellation.ofPreorder P).dom e)
    simp
  inv_unique {s t} hst := by
    exact (Constellation.ofPartialOrder P).forall_unique_isDInverseOf_iff_isNormal.mpr
      (Constellation.isNormal_ofPartialOrder P) s t s hst
      ((Constellation.ofPartialOrder P).isDInverseOf_self_of_mem_projections
        (by change s ∈ (Constellation.ofPreorder P).projections; simp))

@[simp, grind =]
theorem DInverseConstellation.ofPartialOrder_toConstellation (P : Type u) [PartialOrder P] :
    (ofPartialOrder P).toConstellation = Constellation.ofPartialOrder P := rfl

@[simp, grind =]
theorem DInverseConstellation.ofPartialOrder_inv (P : Type u) [PartialOrder P] (e : P) :
    (ofPartialOrder P).inv e = e := rfl

private lemma pequiv_comp_symm {X : Type u} (f : X ≃. X) :
    ∀ x : X, (f x).isSome → ((f x).bind f.symm).isSome := by
  intro x hx
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
  have hsymm : f.symm y = some x := Option.mem_def.mp (f.mem_iff_mem.mpr hy)
  simp [hy, hsymm]

private lemma pequiv_trans_symm_eq_dom {X : Type u} (f : X ≃. X) :
    f.trans f.symm = (pequivConstellation X).dom f := by
  classical
  rw [pequivConstellation_dom f]
  refine PEquiv.ext fun x ↦ ?_
  by_cases hx : (f x).isSome
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
    have hsymm : f.symm y = some x := Option.mem_def.mp (f.mem_iff_mem.mpr hy)
    rw [(PEquiv.trans_eq_some f f.symm x x).mpr ⟨y, hy, hsymm⟩,
      PEquiv.ofSet_eq_some_iff.mpr ⟨rfl, hx⟩]
  · have h1 : (f.trans f.symm) x = none := by
      change (f x).bind f.symm = none
      cases h : f x <;> simp_all
    have h2 : PEquiv.ofSet {a : X | (f a).isSome} x = none := by
      rw [Option.eq_none_iff_forall_not_mem]
      intro z hz
      obtain ⟨rfl, hzf⟩ := PEquiv.ofSet_eq_some_iff.mp hz
      exact hx hzf
    rw [h1, h2]

private lemma pequiv_isDInverseOf_symm {X : Type u} (f : X ≃. X) :
    (pequivConstellation X).IsDInverseOf f f.symm := by
  refine ⟨?_, ?_⟩
  · rw [pequivConstellation_mul?_of_comp (pequiv_comp_symm f), pequiv_trans_symm_eq_dom f]
  · have h := pequiv_trans_symm_eq_dom f.symm
    have hc := pequiv_comp_symm f.symm
    rw [PEquiv.symm_symm] at h hc
    rw [pequivConstellation_mul?_of_comp hc, h]

/-- Bundled D-inverse constellation structure on `X ≃. X` with `inv f = f.symm`. -/
noncomputable def pequivDInverseConstellation (X : Type u) : DInverseConstellation (X ≃. X) where
  toConstellation := pequivConstellation X
  inv f := f.symm
  mul?_self_inv f := by exact (pequiv_isDInverseOf_symm f).1
  mul?_inv_self f := by exact (pequiv_isDInverseOf_symm f).2
  inv_unique {f g} hfg := by
    exact (pequivConstellation X).forall_unique_isDInverseOf_iff_isNormal.mpr
      (isNormal_pequivConstellation X) f g f.symm hfg (pequiv_isDInverseOf_symm f)

/-- The constellation `pequivConstellation X` of partial bijections on `X` is D-inverse. -/
theorem isDInverse_pequivConstellation (X : Type u) : (pequivConstellation X).IsDInverse :=
  (pequivDInverseConstellation X).isDInverse

@[simp, grind =]
theorem pequivDInverseConstellation_toConstellation (X : Type u) :
    (pequivDInverseConstellation X).toConstellation = pequivConstellation X := rfl

@[simp, grind =]
theorem pequivDInverseConstellation_inv (X : Type u) (f : X ≃. X) :
    (pequivDInverseConstellation X).inv f = f.symm := rfl

/-- Relational inverse of an injective partial map `f ∈ injPFunSubconstellation X`. -/
noncomputable def injPFunInv {X : Type u} (f : injPFunSubconstellation X) :
    injPFunSubconstellation X :=
  ⟨fun y ↦ ⟨∃ x : X, y ∈ f.1 x, fun h ↦ Classical.choose h⟩, by
    intro y₁ y₂ x hx₁ hx₂
    obtain ⟨h₁, rfl⟩ := Part.mem_mk_iff.mp hx₁
    obtain ⟨h₂, hEq⟩ := Part.mem_mk_iff.mp hx₂
    exact Part.mem_unique (Classical.choose_spec h₁) (hEq ▸ Classical.choose_spec h₂)⟩

lemma injPFunInv_coe_apply {X : Type u} (f : injPFunSubconstellation X) (y : X) :
    (injPFunInv f).1 y = ⟨∃ x : X, y ∈ f.1 x, fun h ↦ Classical.choose h⟩ := rfl

@[simp, grind =]
theorem mem_injPFunInv_iff {X : Type u} {f : injPFunSubconstellation X} {x y : X} :
    x ∈ (injPFunInv f).1 y ↔ y ∈ f.1 x := by
  rw [injPFunInv_coe_apply, Part.mem_mk_iff]
  refine ⟨fun ⟨h, hEq⟩ ↦ hEq ▸ Classical.choose_spec h, fun hy ↦ ?_⟩
  let hex : ∃ x' : X, y ∈ f.1 x' := ⟨x, hy⟩
  exact ⟨hex, f.2 (Classical.choose_spec hex) hy⟩

private lemma injPFunInv_inv {X : Type u} (f : injPFunSubconstellation X) :
    injPFunInv (injPFunInv f) = f := by
  apply Subtype.ext
  refine PFun.ext fun x y ↦ ?_
  rw [mem_injPFunInv_iff, mem_injPFunInv_iff]

private lemma injPFun_mul?_self_inv {X : Type u} (f : injPFunSubconstellation X) :
    (injPFunSubconstellation X).toConstellation.mul? f (injPFunInv f) =
      some ((injPFunSubconstellation X).toConstellation.dom f) := by
  have hsub : f.1.ran ⊆ (injPFunInv f).1.Dom := by
    rintro y ⟨x, hy⟩
    exact (PFun.mem_dom _ y).mpr ⟨x, mem_injPFunInv_iff.mpr hy⟩
  have hc : (injPFunSubconstellation X).toConstellation.Comp f (injPFunInv f) :=
    ((injPFunSubconstellation X).toConstellation_comp_iff).mpr
      (pfunConstellation_comp_iff.mpr hsub)
  rw [(injPFunSubconstellation X).toConstellation.mul?_eq_some hc]
  congr 1
  apply Subtype.ext
  rw [(injPFunSubconstellation X).toConstellation_coe_mul hc, pfunConstellation_mul,
    (injPFunSubconstellation X).toConstellation_coe_dom, pfunConstellation_dom]
  refine PFun.ext fun x z ↦ ?_
  rw [PFun.comp_apply]
  refine (Part.mem_bind_iff (f := f.1 x) (g := (injPFunInv f).1) (b := z)).trans ?_
  simp only [mem_injPFunInv_iff, mem_pfunIdOn_iff, PFun.mem_dom]
  exact ⟨fun ⟨y, hyx, hyz⟩ ↦ ⟨⟨y, hyx⟩, f.2 hyx hyz⟩,
    fun ⟨⟨y, hyx⟩, hxz⟩ ↦ ⟨y, hyx, hxz ▸ hyx⟩⟩

private lemma injPFun_isDInverseOf_inv {X : Type u} (f : injPFunSubconstellation X) :
    (injPFunSubconstellation X).toConstellation.IsDInverseOf f (injPFunInv f) := by
  refine ⟨injPFun_mul?_self_inv f, ?_⟩
  have h := injPFun_mul?_self_inv (injPFunInv f)
  rwa [injPFunInv_inv f] at h

/-- Bundled D-inverse constellation $\mathcal{I}_X$ of injective partial maps on `X`. -/
noncomputable def injPFunDInverseConstellation (X : Type u) :
    DInverseConstellation (injPFunSubconstellation X) where
  toConstellation := (injPFunSubconstellation X).toConstellation
  inv := injPFunInv
  mul?_self_inv f := by exact (injPFun_isDInverseOf_inv f).1
  mul?_inv_self f := by exact (injPFun_isDInverseOf_inv f).2
  inv_unique {f g} hfg := by
    exact (injPFunSubconstellation X).toConstellation.forall_unique_isDInverseOf_iff_isNormal.mpr
      (isNormal_injPFunSubconstellation X) f g (injPFunInv f) hfg (injPFun_isDInverseOf_inv f)

/-- The constellation $\mathcal{I}_X$ (`(injPFunSubconstellation X).toConstellation`) of injective
partial maps on `X` is D-inverse. -/
theorem isDInverse_injPFunSubconstellation (X : Type u) :
    (injPFunSubconstellation X).toConstellation.IsDInverse :=
  (injPFunDInverseConstellation X).isDInverse

@[simp, grind =]
theorem injPFunDInverseConstellation_toConstellation (X : Type u) :
    (injPFunDInverseConstellation X).toConstellation =
      (injPFunSubconstellation X).toConstellation := rfl

@[simp, grind =]
theorem injPFunDInverseConstellation_inv (X : Type u) (f : injPFunSubconstellation X) :
    (injPFunDInverseConstellation X).inv f = injPFunInv f := rfl

/-! #### Inverse Semigroups as D-Inverse Constellations -/

section InverseSemigroupConstellation

/-- Underlying constellation structure on an inverse semigroup `S`, where `s · t = s * t` is
defined precisely when `s * t * star t = s`, with domain `dom s = s * star s`. -/
noncomputable def Constellation.ofInverseSemigroup (S : Type u) [InverseSemigroup S] :
    Constellation S where
  mul? s t := by classical exact if s * t * star t = s then some (s * t) else none
  mul?_assoc_of_right {x y z w} hw := by
    classical
    by_cases hyz : y * z * star z = y
    · rw [ite_eq_left hyz, Option.bind_some] at hw
      by_cases hx_yz : x * (y * z) * star (y * z) = x
      · rw [ite_eq_left hx_yz] at hw
        have hxy : x * y * star y = x := by
          calc x * y * star y = x * (y * z * star z) * star y := by rw [hyz]
            _ = x * (y * z) * star (y * z) := by simp only [star_mul, _root_.mul_assoc]
            _ = x := hx_yz
        have hxy_z : (x * y) * z * star z = x * y := by
          rw [_root_.mul_assoc x y z, _root_.mul_assoc x (y * z) (star z), hyz]
        rw [ite_eq_left hxy, Option.bind_some, ite_eq_left hxy_z, _root_.mul_assoc]
        exact hw
      · rw [ite_eq_right hx_yz] at hw; simp at hw
    · rw [ite_eq_right hyz] at hw; simp at hw
  comp_assoc {x y z} hxy hyz := by
    classical
    have hxy' : x * y * star y = x := by by_contra h; rw [ite_eq_right h] at hxy; simp at hxy
    have hyz' : y * z * star z = y := by by_contra h; rw [ite_eq_right h] at hyz; simp at hyz
    rw [ite_eq_left hyz', Option.bind_some]
    have hx_yz : x * (y * z) * star (y * z) = x := by
      calc x * (y * z) * star (y * z) = x * (y * z * star z) * star y := by
            simp only [star_mul, _root_.mul_assoc]
        _ = x * y * star y := by rw [hyz']
        _ = x := hxy'
    rw [ite_eq_left hx_yz]; simp
  existsUnique_dom x := by
    classical
    have hri_idem : ∀ {e : S}, e ∈ InverseSemigroup.idempotents S →
        IsRightIdentity (fun a b : S ↦ if a * b * star b = a then some (a * b) else none) e := by
      intro e he a ha
      dsimp only at ha ⊢
      have hae : a * e * star e = a := by by_contra h; rw [ite_eq_right h] at ha; simp at ha
      rw [ite_eq_left hae]
      have hae_eq : a * e = a := by
        calc a * e = a * (e * e) := by rw [InverseSemigroup.mem_idempotents_iff.mp he]
          _ = a * e * e := (_root_.mul_assoc a e e).symm
          _ = a * e * star e := by rw [InverseSemigroup.star_eq_self_of_mem_idempotents he]
          _ = a := hae
      rw [hae_eq]
    have hdx_cond : (x * star x) * x * star x = x * star x := by
      rw [InverseSemigroup.mul_star_mul_self x]
    refine ⟨x * star x,
      ⟨hri_idem (InverseSemigroup.mul_star_self_mem_idempotents x), ?_⟩, fun e he ↦ ?_⟩
    · rw [ite_eq_left hdx_cond, InverseSemigroup.mul_star_mul_self x]
    · have hex := he.2
      have hex_cond : e * x * star x = e := by
        by_contra h; rw [ite_eq_right h] at hex; simp at hex
      rw [ite_eq_left hex_cond] at hex
      have hex_eq : e * x = x := Option.some.inj hex
      exact hex_cond.symm.trans (by rw [hex_eq])

@[simp, grind =]
theorem Constellation.ofInverseSemigroup_dom (S : Type u) [InverseSemigroup S] (s : S) :
    (Constellation.ofInverseSemigroup S).dom s = s * star s := by
  classical
  symm
  apply (Constellation.ofInverseSemigroup S).dom_unique
  · intro a ha
    change (if a * (s * star s) * star (s * star s) = a then some (a * (s * star s)) else none) =
      some a
    have hae : a * (s * star s) * star (s * star s) = a := by
      change (if a * (s * star s) * star (s * star s) = a then some _ else none).isSome = true at ha
      by_contra h; rw [ite_eq_right h] at ha; simp at ha
    have hidem := InverseSemigroup.mul_star_self_mem_idempotents s
    rw [ite_eq_left hae]
    congr 1
    calc a * (s * star s) = a * ((s * star s) * (s * star s)) := by
          rw [InverseSemigroup.mem_idempotents_iff.mp hidem]
      _ = a * (s * star s) * (s * star s) := (_root_.mul_assoc a (s * star s) (s * star s)).symm
      _ = a * (s * star s) * star (s * star s) := by
          rw [InverseSemigroup.star_eq_self_of_mem_idempotents hidem]
      _ = a := hae
  · change (if (s * star s) * s * star s = s * star s then some ((s * star s) * s) else none) =
      some s
    have hc : (s * star s) * s * star s = s * star s := by
      rw [InverseSemigroup.mul_star_mul_self s]
    rw [ite_eq_left hc, InverseSemigroup.mul_star_mul_self s]

/-- Every inverse semigroup `S` forms a D-inverse constellation by defining `s · t = s * t`
precisely when `s * t * star t = s`, with `dom s = s * star s` and `inv s = star s`. -/
noncomputable def DInverseConstellation.ofInverseSemigroup (S : Type u) [InverseSemigroup S] :
    DInverseConstellation S where
  toConstellation := Constellation.ofInverseSemigroup S
  inv := star
  mul?_self_inv s := by
    classical
    rw [Constellation.ofInverseSemigroup_dom]
    change (if s * star s * star (star s) = s then some (s * star s) else none) = some (s * star s)
    have hc : s * star s * star (star s) = s := by
      rw [star_star, InverseSemigroup.mul_star_mul_self s]
    exact ite_eq_left hc
  mul?_inv_self s := by
    classical
    rw [Constellation.ofInverseSemigroup_dom]
    change (if star s * s * star s = star s then some (star s * s) else none) =
      some (star s * star (star s))
    rw [star_star, ite_eq_left (InverseSemigroup.star_mul_self_mul_star s)]
  inv_unique {s t} hst := by
    classical
    have h1 := hst.1
    have h2 := hst.2
    rw [Constellation.ofInverseSemigroup_dom] at h1 h2
    change (if s * t * star t = s then some (s * t) else none) = some (s * star s) at h1
    change (if t * s * star s = t then some (t * s) else none) = some (t * star t) at h2
    have hc1 : s * t * star t = s := by by_contra h; rw [ite_eq_right h] at h1; simp at h1
    have hc2 : t * s * star s = t := by by_contra h; rw [ite_eq_right h] at h2; simp at h2
    rw [ite_eq_left hc1] at h1
    rw [ite_eq_left hc2] at h2
    have hst_eq : s * t = s * star s := Option.some.inj h1
    have hts_eq : t * s = t * star t := Option.some.inj h2
    refine (InverseSemigroup.isSemigroupInverse_iff_eq_star s t).mp ⟨?_, ?_⟩
    · rw [hst_eq, InverseSemigroup.mul_star_mul_self s]
    · rw [hts_eq, InverseSemigroup.mul_star_mul_self t]

namespace DInverseConstellation
section InverseSemigroupAPI
variable {S : Type u} [InverseSemigroup S]

@[simp, grind =]
theorem ofInverseSemigroup_toConstellation :
    (ofInverseSemigroup S).toConstellation = Constellation.ofInverseSemigroup S := rfl

@[simp, grind =]
theorem ofInverseSemigroup_comp_iff {s t : S} :
    (Constellation.ofInverseSemigroup S).Comp s t ↔ s * t * star t = s := by
  classical
  change (if s * t * star t = s then some (s * t) else none).isSome = true ↔ s * t * star t = s
  split_ifs with h <;> simp [h]

theorem ofInverseSemigroup_mul?_of_eq {s t : S} (h : s * t * star t = s) :
    (Constellation.ofInverseSemigroup S).mul? s t = some (s * t) := by
  classical exact ite_eq_left h

@[simp, grind =]
theorem ofInverseSemigroup_mul {s t : S} (h : (Constellation.ofInverseSemigroup S).Comp s t) :
    (Constellation.ofInverseSemigroup S).mul s t h = s * t :=
  (Constellation.ofInverseSemigroup S).mul_eq_of_mul?_eq_some
    (ofInverseSemigroup_mul?_of_eq (ofInverseSemigroup_comp_iff.mp h)) h

theorem ofInverseSemigroup_dom (s : S) :
    (ofInverseSemigroup S).dom s = s * star s :=
  Constellation.ofInverseSemigroup_dom S s

@[simp, grind =]
theorem ofInverseSemigroup_projections :
    (Constellation.ofInverseSemigroup S).projections = InverseSemigroup.idempotents S := by
  ext e
  simp only [Constellation.mem_projections_iff, Constellation.ofInverseSemigroup_dom,
    InverseSemigroup.mem_idempotents_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ InverseSemigroup.mul_star_self_mem_idempotents s, fun he ↦ ⟨e, ?_⟩⟩
  rw [InverseSemigroup.star_eq_self_of_mem_idempotents he, he]

@[simp, grind =]
theorem ofInverseSemigroup_inv (s : S) :
    (ofInverseSemigroup S).inv s = star s := rfl

@[simp, grind =]
theorem ofInverseSemigroup_natLE_iff {s t : S} :
    (Constellation.ofInverseSemigroup S).NatLE s t ↔ InverseSemigroup.NaturalLE s t := by
  have htfae : InverseSemigroup.NaturalLE s t ↔ s = s * star s * t :=
    (InverseSemigroup.naturalLE_tfae s t).out 1 3
  rw [(Constellation.ofInverseSemigroup S).natLE_iff_mul?_dom,
    Constellation.ofInverseSemigroup_dom, htfae]
  refine ⟨fun hm ↦ ?_, fun hs ↦ ?_⟩
  · have hc : (Constellation.ofInverseSemigroup S).Comp (s * star s) t :=
      (Constellation.ofInverseSemigroup S).comp_iff_isSome.mpr (by rw [hm]; rfl)
    exact ((ofInverseSemigroup_mul hc).symm.trans
      ((Constellation.ofInverseSemigroup S).mul_eq_of_mul?_eq_some hm hc)).symm
  · have hcond : (s * star s) * t * star t = s * star s := by
      have hidem_s := InverseSemigroup.mul_star_self_mem_idempotents s
      have hidem_t := InverseSemigroup.mul_star_self_mem_idempotents t
      calc (s * star s) * t * star t
          = ((s * star s) * (s * star s)) * (t * star t) := by
            rw [InverseSemigroup.mem_idempotents_iff.mp hidem_s, mul_assoc]
        _ = (s * star s) * ((t * star t) * (s * star s)) := by
            rw [mul_assoc (s * star s) (s * star s),
              InverseSemigroup.comm_of_idempotent hidem_s hidem_t]
        _ = ((s * star s) * t) * star ((s * star s) * t) := by
            simp only [star_mul, star_star, mul_assoc]
        _ = s * star s := by rw [← hs]
    rw [ofInverseSemigroup_mul?_of_eq hcond, ← hs]

end InverseSemigroupAPI
end DInverseConstellation
end InverseSemigroupConstellation
end Examples

/-! ### 6. Inverse Subconstellations and Cayley–Vagner–Preston Representation -/

/-- An inverse subconstellation of a D-inverse constellation `𝒬 : DInverseConstellation Q`: a
subconstellation of `𝒬.toConstellation` that is closed under `𝒬.inv`. -/
@[ext]
structure InverseSubconstellation {Q : Type u} (𝒬 : DInverseConstellation Q) extends
    Subconstellation 𝒬.toConstellation where
  /-- Closure under D-inversion `𝒬.inv`. -/
  inv_mem' : ∀ ⦃x : Q⦄, x ∈ carrier → 𝒬.inv x ∈ carrier

namespace InverseSubconstellation
variable {Q : Type u} {𝒬 : DInverseConstellation Q}

/-- `SetLike` instance on `InverseSubconstellation 𝒬`. -/
instance instSetLike (𝒬 : DInverseConstellation Q) :
    SetLike (InverseSubconstellation 𝒬) Q where
  coe S := S.carrier
  coe_injective S T h := by
    rcases S with ⟨⟨c₁, _, _⟩, _⟩
    rcases T with ⟨⟨c₂, _, _⟩, _⟩
    dsimp only at h
    subst h
    rfl

@[grind =]
theorem mem_carrier {S : InverseSubconstellation 𝒬} {x : Q} :
    x ∈ S.carrier ↔ x ∈ (S : Set Q) := Iff.rfl

@[simp, grind =]
theorem mem_toSubconstellation_iff {S : InverseSubconstellation 𝒬} {x : Q} :
    x ∈ S.toSubconstellation ↔ x ∈ S := Iff.rfl

theorem inv_mem (S : InverseSubconstellation 𝒬) {x : Q} (hx : x ∈ S) : 𝒬.inv x ∈ S :=
  S.inv_mem' hx

/-- Induced `DInverseConstellation` structure on an inverse subconstellation `S` of `𝒬`. -/
noncomputable def toDInverseConstellation (S : InverseSubconstellation 𝒬) :
    DInverseConstellation S where
  toConstellation := S.toSubconstellation.toConstellation
  inv x := ⟨𝒬.inv x.1, S.inv_mem x.2⟩
  mul?_self_inv x := by
    have hc : S.toSubconstellation.toConstellation.Comp x ⟨𝒬.inv x.1, S.inv_mem x.2⟩ :=
      (S.toSubconstellation.toConstellation_comp_iff).mpr (𝒬.comp_self_inv x.1)
    rw [S.toSubconstellation.toConstellation.mul?_eq_some hc]
    congr 1
    apply Subtype.ext
    rw [S.toSubconstellation.toConstellation_coe_mul hc, 𝒬.mul_self_inv x.1,
      S.toSubconstellation.toConstellation_coe_dom]
  mul?_inv_self x := by
    have hc : S.toSubconstellation.toConstellation.Comp ⟨𝒬.inv x.1, S.inv_mem x.2⟩ x :=
      (S.toSubconstellation.toConstellation_comp_iff).mpr (𝒬.comp_inv_self x.1)
    rw [S.toSubconstellation.toConstellation.mul?_eq_some hc]
    congr 1
    apply Subtype.ext
    rw [S.toSubconstellation.toConstellation_coe_mul hc, 𝒬.mul_inv_self x.1,
      S.toSubconstellation.toConstellation_coe_dom]
  inv_unique {x y} hxy := by
    have h₁ : S.toSubconstellation.toConstellation.Comp x y := hxy.comp_right
    have h₂ : S.toSubconstellation.toConstellation.Comp y x := hxy.comp_left
    have hm₁ : 𝒬.mul x.1 y.1 ((S.toSubconstellation.toConstellation_comp_iff).mp h₁) =
        𝒬.dom x.1 := by
      have h := congrArg Subtype.val
        (S.toSubconstellation.toConstellation.mul_eq_of_mul?_eq_some hxy.1 h₁)
      rwa [S.toSubconstellation.toConstellation_coe_mul h₁,
        S.toSubconstellation.toConstellation_coe_dom] at h
    have hm₂ : 𝒬.mul y.1 x.1 ((S.toSubconstellation.toConstellation_comp_iff).mp h₂) =
        𝒬.dom y.1 := by
      have h := congrArg Subtype.val
        (S.toSubconstellation.toConstellation.mul_eq_of_mul?_eq_some hxy.2 h₂)
      rwa [S.toSubconstellation.toConstellation_coe_mul h₂,
        S.toSubconstellation.toConstellation_coe_dom] at h
    apply Subtype.ext
    exact 𝒬.inv_unique
      ⟨(𝒬.mul_eq_iff _).mp hm₁, (𝒬.mul_eq_iff _).mp hm₂⟩

@[simp, grind =]
theorem toDInverseConstellation_toConstellation (S : InverseSubconstellation 𝒬) :
    S.toDInverseConstellation.toConstellation = S.toSubconstellation.toConstellation := rfl

@[simp, grind =]
theorem toDInverseConstellation_coe_inv (S : InverseSubconstellation 𝒬) (x : S) :
    (S.toDInverseConstellation.inv x : Q) = 𝒬.inv x.1 := rfl

end InverseSubconstellation

/-- The image of a constellation embedding between D-inverse constellations is an inverse
subconstellation of the codomain. -/
def ConstellationEmbedding.rangeInverseSubconstellation {P : Type u} {Q : Type v}
    (𝒬₁ : DInverseConstellation P) (𝒬₂ : DInverseConstellation Q)
    (f : ConstellationEmbedding 𝒬₁.toConstellation 𝒬₂.toConstellation) :
    InverseSubconstellation 𝒬₂ where
  toSubconstellation := f.rangeSubconstellation
  inv_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨𝒬₁.inv s, 𝒬₁.map_inv_of_isRadiant 𝒬₂ f.isRadiant s⟩

namespace DInverseConstellation
section Representation
variable {Q : Type u} (𝒬 : DInverseConstellation Q)

/-- Cayley inverse subconstellation of $\mathcal{I}_Q$ (`injPFunDInverseConstellation Q`)
consisting of the Cayley action maps of elements of `𝒬`. -/
noncomputable def cayleyInverseSubconstellation :
    InverseSubconstellation (injPFunDInverseConstellation Q) :=
  ConstellationEmbedding.rangeInverseSubconstellation 𝒬 (injPFunDInverseConstellation Q)
    (𝒬.cayleyEmbeddingInjPFun 𝒬.isNormal 𝒬.isRightCancellative)

/-- Constellation isomorphism from a D-inverse constellation `𝒬` onto its Cayley inverse
subconstellation of $\mathcal{I}_Q$. -/
noncomputable def isoCayleyInverseSubconstellation :
    ConstellationIso 𝒬.toConstellation
      𝒬.cayleyInverseSubconstellation.toDInverseConstellation.toConstellation :=
  (𝒬.cayleyEmbeddingInjPFun 𝒬.isNormal 𝒬.isRightCancellative).isoRangeSubconstellation

@[simp, grind =]
theorem isoCayleyInverseSubconstellation_map_inv (s : Q) :
    𝒬.isoCayleyInverseSubconstellation (𝒬.inv s) =
      𝒬.cayleyInverseSubconstellation.toDInverseConstellation.inv
        (𝒬.isoCayleyInverseSubconstellation s) :=
  𝒬.map_inv_of_isRadiant 𝒬.cayleyInverseSubconstellation.toDInverseConstellation
    𝒬.isoCayleyInverseSubconstellation.isRadiant_toFun s

/-- Cayley inverse subconstellation of `pequivDInverseConstellation Q` associated with `𝒬`. -/
noncomputable def cayleyInverseSubconstellationPEquiv :
    InverseSubconstellation (pequivDInverseConstellation Q) :=
  ConstellationEmbedding.rangeInverseSubconstellation 𝒬 (pequivDInverseConstellation Q)
    (𝒬.cayleyEmbeddingPEquiv 𝒬.isNormal 𝒬.isRightCancellative)

/-- Constellation isomorphism from `𝒬` onto its Cayley inverse subconstellation of
`pequivDInverseConstellation Q`. -/
noncomputable def isoCayleyInverseSubconstellationPEquiv :
    ConstellationIso 𝒬.toConstellation
      𝒬.cayleyInverseSubconstellationPEquiv.toDInverseConstellation.toConstellation :=
  (𝒬.cayleyEmbeddingPEquiv 𝒬.isNormal 𝒬.isRightCancellative).isoRangeSubconstellation

end Representation
end DInverseConstellation

/-- Representation theorem for small D-inverse constellations: a constellation `𝒬 : Constellation Q`
is D-inverse if and only if it is isomorphic to an inverse subconstellation of $\mathcal{I}_Q$. -/
theorem Constellation.isDInverse_iff_exists_iso_inverseSubconstellation_injPFun
    {Q : Type u} (𝒬 : Constellation Q) :
    𝒬.IsDInverse ↔
      ∃ S : InverseSubconstellation (injPFunDInverseConstellation Q),
        Nonempty (ConstellationIso 𝒬 S.toDInverseConstellation.toConstellation) := by
  refine ⟨fun hD ↦ ⟨hD.toDInverseConstellation.cayleyInverseSubconstellation,
    ⟨hD.toDInverseConstellation.isoCayleyInverseSubconstellation⟩⟩, ?_⟩
  rintro ⟨S, ⟨e⟩⟩
  have hN : 𝒬.IsNormal :=
    Constellation.IsNormal.of_embedding e.toConstellationEmbedding
      S.toDInverseConstellation.isNormal
  exact (Constellation.isDInverse_of_surjective_isRadiant
    S.toDInverseConstellation.isDInverse hN e.isRadiant_invFun e.symm.toEquiv.surjective).1

/-- Equivalent `PEquiv` representation theorem: `𝒬 : Constellation Q` is D-inverse if and only if
it is isomorphic to an inverse subconstellation of `pequivDInverseConstellation Q`. -/
theorem Constellation.isDInverse_iff_exists_iso_inverseSubconstellation_pequiv
    {Q : Type u} (𝒬 : Constellation Q) :
    𝒬.IsDInverse ↔
      ∃ S : InverseSubconstellation (pequivDInverseConstellation Q),
        Nonempty (ConstellationIso 𝒬 S.toDInverseConstellation.toConstellation) := by
  refine ⟨fun hD ↦ ⟨hD.toDInverseConstellation.cayleyInverseSubconstellationPEquiv,
    ⟨hD.toDInverseConstellation.isoCayleyInverseSubconstellationPEquiv⟩⟩, ?_⟩
  rintro ⟨S, ⟨e⟩⟩
  have hN : 𝒬.IsNormal :=
    Constellation.IsNormal.of_embedding e.toConstellationEmbedding
      S.toDInverseConstellation.isNormal
  exact (Constellation.isDInverse_of_surjective_isRadiant
    S.toDInverseConstellation.isDInverse hN e.isRadiant_invFun e.symm.toEquiv.surjective).1

/-! ### 7. Conditional Anti-Multiplicativity `(s · t)' = t' · s'` and Bool Counterexample -/

/-- In `pequivDInverseConstellation Bool`, let `s = PEquiv.ofSet {true}` and `t = PEquiv.refl Bool`:
`s · t` exists and equals `s`, whereas `t' · s'` does not exist. -/
theorem comp_and_not_comp_inv_pequivDInverseConstellation_bool :
    let 𝒬 := pequivDInverseConstellation Bool
    let s : Bool ≃. Bool := PEquiv.ofSet ({true} : Set Bool)
    let t : Bool ≃. Bool := PEquiv.refl Bool
    𝒬.Comp s t ∧ ¬ 𝒬.Comp (𝒬.inv t) (𝒬.inv s) := by
  dsimp only [pequivDInverseConstellation_toConstellation, pequivDInverseConstellation_inv]
  rw [pequivConstellation_comp_iff, pequivConstellation_comp_iff]
  refine ⟨fun x hx ↦ ?_, fun hbad ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
    simp [hy]
  · have hf : ((PEquiv.refl Bool).symm false).isSome := by simp
    have hbind := hbad false hf
    have htr : (PEquiv.refl Bool).symm false = some false := rfl
    rw [htr, Option.bind_some] at hbind
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hbind
    have hmem : false ∈ PEquiv.ofSet ({true} : Set Bool) z :=
      ((PEquiv.ofSet ({true} : Set Bool)).mem_iff_mem).mp hz
    obtain ⟨_, hft⟩ := PEquiv.ofSet_eq_some_iff.mp (Option.mem_def.mp hmem)
    exact Bool.noConfusion hft

namespace DInverseConstellation
section InvMul
variable {Q : Type u} (𝒬 : DInverseConstellation Q)

private lemma mul?_mul_mul_inv {s t : Q} (hst : 𝒬.Comp s t)
    (hts : 𝒬.Comp (𝒬.inv t) (𝒬.inv s)) :
    𝒬.mul? (𝒬.mul s t hst) (𝒬.mul (𝒬.inv t) (𝒬.inv s) hts) =
      some (𝒬.dom (𝒬.mul s t hst)) := by
  let u := 𝒬.mul (𝒬.inv t) (𝒬.inv s) hts
  have hts_eq : 𝒬.mul? (𝒬.inv t) (𝒬.inv s) = some u := 𝒬.mul?_eq_some hts
  have htu : 𝒬.Comp t u := by
    have ha := 𝒬.comp_assoc (𝒬.comp_self_inv t) hts
    rwa [hts_eq, Option.bind_some] at ha
  let v := 𝒬.mul t u htu
  have htu_eq : 𝒬.mul? t u = some v := 𝒬.mul?_eq_some htu
  have hr1 : (𝒬.mul? (𝒬.inv t) (𝒬.inv s)).bind (𝒬.mul? t ·) = some v := by
    rw [hts_eq, Option.bind_some, htu_eq]
  have hl1 := 𝒬.mul?_assoc_of_right hr1
  rw [𝒬.mul?_self_inv t, Option.bind_some] at hl1
  have hs_domt : 𝒬.Comp s (𝒬.dom t) := 𝒬.comp_iff_comp_dom.mp hst
  have h_domt_s' : 𝒬.Comp (𝒬.dom t) (𝒬.inv s) :=
    𝒬.comp_iff_isSome.mpr (by rw [hl1]; rfl)
  have hsv_c : 𝒬.Comp s v := by
    have ha := 𝒬.comp_assoc hs_domt h_domt_s'
    rwa [hl1, Option.bind_some] at ha
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsv_c
  have hr2 : (𝒬.mul? (𝒬.dom t) (𝒬.inv s)).bind (𝒬.mul? s ·) = some w := by
    rw [hl1, Option.bind_some, hw]
  have hl2 := 𝒬.mul?_assoc_of_right hr2
  rw [𝒬.mul?_dom_right hs_domt, Option.bind_some, 𝒬.mul?_self_inv s] at hl2
  have hw_eq : w = 𝒬.dom s := Option.some.inj hl2.symm
  have hr3 : (𝒬.mul? t u).bind (𝒬.mul? s ·) = some (𝒬.dom s) := by
    rw [htu_eq, Option.bind_some, hw, hw_eq]
  have hl3 := 𝒬.mul?_assoc_of_right hr3
  rw [𝒬.mul?_eq_some hst, Option.bind_some] at hl3
  rw [𝒬.dom_mul hst]
  exact hl3

/-- Conditional anti-multiplicativity of D-inversion: whenever both `s · t` and `t' · s'` exist in
a D-inverse constellation, `(s · t)' = t' · s'`. -/
theorem inv_mul {s t : Q} (hst : 𝒬.Comp s t) (hts : 𝒬.Comp (𝒬.inv t) (𝒬.inv s)) :
    𝒬.inv (𝒬.mul s t hst) = 𝒬.mul (𝒬.inv t) (𝒬.inv s) hts := by
  symm
  apply 𝒬.inv_unique
  refine ⟨𝒬.mul?_mul_mul_inv hst hts, ?_⟩
  have hst' : 𝒬.Comp (𝒬.inv (𝒬.inv s)) (𝒬.inv (𝒬.inv t)) := by
    simpa only [𝒬.inv_inv] using hst
  have hmul_eq : 𝒬.mul (𝒬.inv (𝒬.inv s)) (𝒬.inv (𝒬.inv t)) hst' = 𝒬.mul s t hst := by
    refine 𝒬.mul_eq_of_mul?_eq_some ?_ hst'
    rw [𝒬.inv_inv, 𝒬.inv_inv]
    exact 𝒬.mul?_eq_some hst
  simpa only [hmul_eq] using 𝒬.mul?_mul_mul_inv hts hst'

end InvMul
end DInverseConstellation

end Papers.arxiv_2403_17282
