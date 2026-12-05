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

public import PaperLib.CategoryTheory.Groupoid.InductiveGroupoid
public import PaperLib.GroupTheory.Semigroup.InversePremorphism
public import Papers.arxiv_2403_17282.OrderedGroupoidEquiv

/-!
# Inductive D-Inverse Constellations and the Inverse Semigroup Correspondence

Specialization of the D-inverse constellation / ordered groupoid isomorphism to inductive
D-inverse constellations and inverse semigroups under left-to-right composition (`x · y` means
"first `x`, then `y`"), following Gould and Stokes (`arXiv:2403.17282`, Section 4.2,
`\label{corinv}` and the coincidence remark on lines 527–528), formalized under standard Lean
axioms:

1. **Inverse semigroup ordered-groupoid coincidence**: `ObjFreeGroupoid.ofInverseSemigroup`,
   `OrderedGroupoid.ofInverseSemigroup`, and strict agreement
   `DInverseConstellation.ofInverseSemigroup_toOrderedGroupoid`.
2. **Inductive D-inverse constellations**: `DInverseConstellation.HasProjectionMeets`, bridge
   `DInverseConstellation.hasProjectionMeets_iff_isInductiveGroupoid` to
   `CategoryTheory.PartialGroupoid.IsInductiveGroupoid`, bundled
   `InductiveDInverseConstellation`, and round-trip ESN equivalences `toInverseSemigroup`,
   `ofInverseSemigroup_toInverseSemigroup`, and `toInverseSemigroup_ofInverseSemigroup`.
3. **Inductive radiants, strict category isomorphism, and benchmarks**: `IsInductiveRadiant`,
   `InductiveRadiant`, `inductiveDInvConstellationIsoInverseSemigroupCat`, a `Bool × Bool` radiant
   not preserving binary meets (`exists_isRadiant_not_isInductiveRadiant_bool_prod`), and a finite
   four-element crown poset D-inverse constellation without projection meets
   (`not_hasProjectionMeets_bowtie`).

## Main declarations
`ObjFreeGroupoid.ofInverseSemigroup`, `OrderedGroupoid.ofInverseSemigroup`,
`DInverseConstellation.ofInverseSemigroup_toOrderedGroupoid`,
`DInverseConstellation.HasProjectionMeets`,
`DInverseConstellation.hasProjectionMeets_iff_isInductiveGroupoid`,
`InductiveDInverseConstellation`, `IsInductiveRadiant`, `InductiveRadiant`,
`inductiveDInvConstellationIsoInverseSemigroupCat`,
`exists_isRadiant_not_isInductiveRadiant_bool_prod`, `BowtiePoset`,
`not_hasProjectionMeets_bowtie`, `not_isInductiveGroupoid_bowtie`.

## Source correspondence
`invconst_resub.tex`, Section 4.2 (`\label{corinv}` and lines
527–528).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17282

open scoped CategoryTheory
universe u v w

/-! ### 1. Inverse Semigroup Ordered-Groupoid Coincidence -/

section InverseSemigroupCoincidence
open InverseSemigroup

/-- Left-to-right partial groupoid directly associated with an inverse semigroup `S`, with
`mul? t s = some (s * t)` iff `star s * s = t * star t` and `inv s = star s`. -/
noncomputable def invSemigroupLeftPartialGroupoid (S : Type u) [InverseSemigroup S] :
    CategoryTheory.PartialGroupoid S :=
  CategoryTheory.PartialGroupoid.ofRenaultGroupoid
    { mul? := fun t s ↦ by classical exact if star s * s = t * star t then some (s * t) else none
      inv := star, inv_inv := star_star
      mul?_assoc_of_comp := fun z y x hzy hyx ↦ by
        classical simp only [Option.isSome_ite] at hzy hyx
        simp only [hzy, hyx, ↓reduceIte, Option.bind_some,
          CategoryTheory.PartialGroupoid.mul_mul_star_of_dom_eq_ran hzy,
          CategoryTheory.PartialGroupoid.star_mul_mul_of_dom_eq_ran hyx]
        exact ⟨rfl, congrArg some (_root_.mul_assoc x y z)⟩
      comp_inv_self := fun _ ↦ by classical simp [star_star]
      inv_mul_cancel_left := fun y x hyx ↦ by
        classical simp only [Option.isSome_ite] at hyx
        have hdom : star (x * y) * (x * y) = star y * star (star y) := by
          rw [star_star, CategoryTheory.PartialGroupoid.star_mul_mul_of_dom_eq_ran hyx]
        simp only [hyx, ↓reduceIte, Option.bind_some, hdom]
        exact congrArg some (by
          rw [_root_.mul_assoc, ← hyx, ← _root_.mul_assoc, InverseSemigroup.mul_star_mul_self])
      comp_self_inv := fun _ ↦ by classical simp [star_star]
      mul_inv_cancel_right := fun y x hyx ↦ by
        classical simp only [Option.isSome_ite] at hyx
        have hran : star (star x) * star x = (x * y) * star (x * y) := by
          rw [star_star, CategoryTheory.PartialGroupoid.mul_mul_star_of_dom_eq_ran hyx]
        simp only [hyx, ↓reduceIte, Option.bind_some, hran]
        exact congrArg some (by
          rw [← _root_.mul_assoc, hyx, InverseSemigroup.mul_star_mul_self]) }

/-- Left-to-right object-free groupoid directly associated with an inverse semigroup `S`, with
`s ∘ t = s * t` iff `star s * s = t * star t`, `D(s) = s * star s`, `R(s) = star s * s`, and
`inv s = star s`. -/
noncomputable def ObjFreeGroupoid.ofInverseSemigroup (S : Type u) [InverseSemigroup S] :
    ObjFreeGroupoid S :=
  ObjFreeGroupoid.equivPartialGroupoid.symm (invSemigroupLeftPartialGroupoid S)

private lemma objFreeGroupoid_ofInverseSemigroup_comp? {S : Type u} [InverseSemigroup S]
    (s t : S) :
    (ObjFreeGroupoid.ofInverseSemigroup S).comp? s t =
      by classical exact if star s * s = t * star t then some (s * t) else none := rfl

private lemma objFreeGroupoid_ofInverseSemigroup_inv {S : Type u} [InverseSemigroup S] (s : S) :
    (ObjFreeGroupoid.ofInverseSemigroup S).inv s = star s := by
  rw [← ObjFreeGroupoid.equivPartialGroupoid_inv, ObjFreeGroupoid.ofInverseSemigroup,
    ObjFreeGroupoid.equivPartialGroupoid.apply_symm_apply, invSemigroupLeftPartialGroupoid]
  exact CategoryTheory.PartialGroupoid.ofRenaultGroupoid_inv _ s

private lemma objFreeGroupoid_ofInverseSemigroup_comp?_of_eq {S : Type u} [InverseSemigroup S]
    {s t : S} (h : star s * s = t * star t) :
    (ObjFreeGroupoid.ofInverseSemigroup S).comp? s t = some (s * t) := by
  classical
  rw [objFreeGroupoid_ofInverseSemigroup_comp?, ite_eq_left h]

private lemma objFreeGroupoid_ofInverseSemigroup_dom {S : Type u} [InverseSemigroup S] (s : S) :
    (ObjFreeGroupoid.ofInverseSemigroup S).dom s = s * star s :=
  Option.some.inj (((ObjFreeGroupoid.ofInverseSemigroup S).comp?_self_inv s).symm.trans
    (by
      rw [objFreeGroupoid_ofInverseSemigroup_inv]
      exact objFreeGroupoid_ofInverseSemigroup_comp?_of_eq
        (congrArg (star s * ·) (star_star s).symm)))

/-- Direct ordered groupoid structure on an inverse semigroup `S` under left-to-right composition:
`D(s) = s * star s`, `R(s) = star s * s`, `s ∘ t = s * t` when `star s * s = t * star t`, and
`s ≤ t` iff `s = s * star s * t`. -/
noncomputable def OrderedGroupoid.ofInverseSemigroup (S : Type u) [InverseSemigroup S] :
    OrderedGroupoid S :=
  let 𝒬 := ObjFreeGroupoid.ofInverseSemigroup S
  have hcomp_val : ∀ {s t : S} (h : 𝒬.Comp s t), 𝒬.comp s t h = s * t := fun {s t} h ↦ by
    classical
    have hc : star s * s = t * star t := by
      have h' : (𝒬.comp? s t).isSome := h
      rw [show 𝒬.comp? s t = if star s * s = t * star t then some (s * t) else none from rfl] at h'
      by_contra hn; rw [ite_eq_right hn] at h'; simp at h'
    exact 𝒬.comp_eq_of_comp?_eq_some (objFreeGroupoid_ofInverseSemigroup_comp?_of_eq hc) h
  have hle_tfae : ∀ s t : S, (s = s * star s * t) ↔ NaturalLE s t :=
    fun s t ↦ ((naturalLE_tfae s t).out 1 3).symm
  { toObjFreeGroupoid := 𝒬
    le := fun s t ↦ s = s * star s * t
    le_refl := fun s ↦ (InverseSemigroup.mul_star_mul_self s).symm
    le_trans := fun a b c hab hbc ↦
      (hle_tfae a c).mpr (((hle_tfae a b).mp hab).trans ((hle_tfae b c).mp hbc))
    le_antisymm := fun a b hab hba ↦
      NaturalLE.antisymm ((hle_tfae a b).mp hab) ((hle_tfae b a).mp hba)
    inv_mono := fun a b hab ↦ by
      rw [objFreeGroupoid_ofInverseSemigroup_inv, objFreeGroupoid_ofInverseSemigroup_inv]
      exact (hle_tfae (star a) (star b)).mpr (((hle_tfae a b).mp hab).star_mono)
    comp_mono := fun x₁ x₂ y₁ y₂ h₁ h₂ hx hy ↦ by
      rw [hcomp_val h₁, hcomp_val h₂]
      exact (hle_tfae _ _).mpr (((hle_tfae _ _).mp hx).mul_mono ((hle_tfae _ _).mp hy))
    existsUnique_restrict := fun e x he hle ↦ by
      have he_idem : e ∈ idempotents S := by
        have hdom := 𝒬.dom_eq_of_isIdentity he
        rw [objFreeGroupoid_ofInverseSemigroup_dom] at hdom
        exact hdom ▸ mul_star_self_mem_idempotents e
      have he_star := star_eq_self_of_mem_idempotents he_idem
      have he_mul := mem_idempotents_iff.mp he_idem
      have he_eq : e = e * (x * star x) := by
        have h : e = e * star e * (x * star x) := by
          rwa [objFreeGroupoid_ofInverseSemigroup_dom x] at hle
        rwa [he_star, he_mul] at h
      have hdom_ex : (e * x) * star (e * x) = e := by
        calc (e * x) * star (e * x) = (e * (x * star x)) * e := by
              rw [star_mul, he_star]; simp only [_root_.mul_assoc]
          _ = e := by rw [← he_eq, he_mul]
      refine ⟨e * x, ⟨(hle_tfae (e * x) x).mpr
          ((exists_idempotent_mul_iff (e * x) x).mp ⟨e, he_idem, rfl⟩),
        by rw [objFreeGroupoid_ofInverseSemigroup_dom, hdom_ex]⟩, fun y ⟨hyx, hyd⟩ ↦ ?_⟩
      rw [objFreeGroupoid_ofInverseSemigroup_dom] at hyd; exact hyx.trans (by rw [hyd]) }

namespace OrderedGroupoid
section InverseSemigroupAPI
variable {S : Type u} [InverseSemigroup S]

@[simp, grind =] theorem ofInverseSemigroup_inv (s : S) : (ofInverseSemigroup S).inv s = star s :=
  objFreeGroupoid_ofInverseSemigroup_inv s
theorem ofInverseSemigroup_le_def (s t : S) :
    (ofInverseSemigroup S).le s t = (s = s * star s * t) := rfl
@[simp, grind =] theorem ofInverseSemigroup_le_iff {s t : S} :
    (ofInverseSemigroup S).le s t ↔ s = s * star s * t := Iff.rfl
theorem ofInverseSemigroup_le_iff_naturalLE {s t : S} :
    (ofInverseSemigroup S).le s t ↔ InverseSemigroup.NaturalLE s t :=
  ((InverseSemigroup.naturalLE_tfae s t).out 1 3).symm

@[simp, grind =] theorem ofInverseSemigroup_comp_iff {s t : S} :
    (ofInverseSemigroup S).Comp s t ↔ star s * s = t * star t := by
  classical
  change ((ObjFreeGroupoid.ofInverseSemigroup S).comp? s t).isSome = true ↔ _
  rw [objFreeGroupoid_ofInverseSemigroup_comp?]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by simp) h

theorem ofInverseSemigroup_comp?_of_eq {s t : S} (h : star s * s = t * star t) :
    (ofInverseSemigroup S).comp? s t = some (s * t) :=
  objFreeGroupoid_ofInverseSemigroup_comp?_of_eq h

@[simp, grind =] theorem ofInverseSemigroup_comp {s t : S} (h : (ofInverseSemigroup S).Comp s t) :
    (ofInverseSemigroup S).comp s t h = s * t :=
  (ofInverseSemigroup S).comp_eq_of_comp?_eq_some
    (ofInverseSemigroup_comp?_of_eq (ofInverseSemigroup_comp_iff.mp h)) h

@[simp, grind =] theorem ofInverseSemigroup_dom (s : S) :
    (ofInverseSemigroup S).dom s = s * star s := objFreeGroupoid_ofInverseSemigroup_dom s

@[simp, grind =] theorem ofInverseSemigroup_ran (s : S) :
    (ofInverseSemigroup S).ran s = star s * s := by
  rw [← (ofInverseSemigroup S).dom_inv, ofInverseSemigroup_inv, ofInverseSemigroup_dom, star_star]

@[simp, grind =] theorem ofInverseSemigroup_isIdentity_iff {e : S} :
    (ofInverseSemigroup S).IsIdentity e ↔ e ∈ InverseSemigroup.idempotents S := by
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · have hdom := (ofInverseSemigroup S).dom_eq_of_isIdentity he
    rw [ofInverseSemigroup_dom] at hdom
    exact hdom ▸ InverseSemigroup.mul_star_self_mem_idempotents e
  · have he_dom : (ofInverseSemigroup S).dom e = e := by
      rw [ofInverseSemigroup_dom, InverseSemigroup.star_eq_self_of_mem_idempotents he,
        InverseSemigroup.mem_idempotents_iff.mp he]
    exact he_dom ▸ (ofInverseSemigroup S).isIdentity_dom e

end InverseSemigroupAPI
end OrderedGroupoid

/-- **Two-way coincidence on inverse semigroups**: viewing an inverse semigroup `S` first as a
D-inverse constellation (`DInverseConstellation.ofInverseSemigroup S`) and then as an ordered
groupoid (`toOrderedGroupoid`) coincides strictly with the direct ordered groupoid
`OrderedGroupoid.ofInverseSemigroup S`. -/
@[simp, grind =] theorem DInverseConstellation.ofInverseSemigroup_toOrderedGroupoid (S : Type u)
    [InverseSemigroup S] :
    (DInverseConstellation.ofInverseSemigroup S).toOrderedGroupoid =
      OrderedGroupoid.ofInverseSemigroup S := by
  refine OrderedGroupoid.ext_comp?_le (funext fun s ↦ funext fun t ↦ ?_) (fun s t ↦ ?_)
  · let 𝒢₁ := (DInverseConstellation.ofInverseSemigroup S).toOrderedGroupoid
    let 𝒢₂ := OrderedGroupoid.ofInverseSemigroup S
    by_cases h : star s * s = t * star t
    · have hc₁ : 𝒢₁.Comp s t := by
        rw [DInverseConstellation.toOrderedGroupoid_comp_iff,
          DInverseConstellation.ofInverseSemigroup_inv,
          DInverseConstellation.ofInverseSemigroup_dom,
          DInverseConstellation.ofInverseSemigroup_dom, star_star]; exact h
      have hst_c : (Constellation.ofInverseSemigroup S).Comp s t :=
        DInverseConstellation.ofInverseSemigroup_comp_iff.mpr
          (by rw [_root_.mul_assoc, ← h, ← _root_.mul_assoc, InverseSemigroup.mul_star_mul_self])
      rw [𝒢₁.comp?_eq_some hc₁, OrderedGroupoid.ofInverseSemigroup_comp?_of_eq h,
        (DInverseConstellation.ofInverseSemigroup S).toOrderedGroupoid_comp_eq_mul hc₁ hst_c]
      exact congrArg some (DInverseConstellation.ofInverseSemigroup_mul hst_c)
    · have hnc₁ : ¬ 𝒢₁.Comp s t := by
        rw [DInverseConstellation.toOrderedGroupoid_comp_iff,
          DInverseConstellation.ofInverseSemigroup_inv,
          DInverseConstellation.ofInverseSemigroup_dom,
          DInverseConstellation.ofInverseSemigroup_dom, star_star]; exact h
      rw [𝒢₁.comp?_eq_none_iff.mpr hnc₁,
        𝒢₂.comp?_eq_none_iff.mpr (mt OrderedGroupoid.ofInverseSemigroup_comp_iff.mp h)]
  · rw [DInverseConstellation.toOrderedGroupoid_le_iff,
      OrderedGroupoid.ofInverseSemigroup_le_iff_naturalLE]
    exact DInverseConstellation.ofInverseSemigroup_natLE_iff

end InverseSemigroupCoincidence

/-! ### 2. Inductive D-Inverse Constellations and Equivalence with Inverse Semigroups -/

namespace DInverseConstellation

/-- Predicate asserting that the projections $D(\mathcal{Q})$ of a D-inverse constellation `𝒬` form
a meet-semilattice under the natural order `𝒬.NatLE`. -/
def HasProjectionMeets {Q : Type u} (𝒬 : DInverseConstellation Q) : Prop :=
  ∀ e ∈ 𝒬.projections, ∀ f ∈ 𝒬.projections,
    ∃ m ∈ 𝒬.projections, 𝒬.NatLE m e ∧ 𝒬.NatLE m f ∧
      ∀ u ∈ 𝒬.projections, 𝒬.NatLE u e → 𝒬.NatLE u f → 𝒬.NatLE u m

lemma hasProjectionMeets_def {Q : Type u} (𝒬 : DInverseConstellation Q) :
    𝒬.HasProjectionMeets = (∀ e ∈ 𝒬.projections, ∀ f ∈ 𝒬.projections,
      ∃ m ∈ 𝒬.projections, 𝒬.NatLE m e ∧ 𝒬.NatLE m f ∧
        ∀ u ∈ 𝒬.projections, 𝒬.NatLE u e → 𝒬.NatLE u f → 𝒬.NatLE u m) := rfl

@[grind =] theorem hasProjectionMeets_iff {Q : Type u} {𝒬 : DInverseConstellation Q} :
    𝒬.HasProjectionMeets ↔ ∀ e ∈ 𝒬.projections, ∀ f ∈ 𝒬.projections,
      ∃ m ∈ 𝒬.projections, 𝒬.NatLE m e ∧ 𝒬.NatLE m f ∧
        ∀ u ∈ 𝒬.projections, 𝒬.NatLE u e → 𝒬.NatLE u f → 𝒬.NatLE u m := Iff.rfl

/-- Bridge theorem: a D-inverse constellation `𝒬` has binary projection meets if and only if its
associated partial groupoid is an inductive groupoid in the sense of Ehresmann–Schein–Nambooripad
(`CategoryTheory.PartialGroupoid.IsInductiveGroupoid`). -/
theorem hasProjectionMeets_iff_isInductiveGroupoid {Q : Type u} (𝒬 : DInverseConstellation Q) :
    𝒬.HasProjectionMeets ↔
      @CategoryTheory.PartialGroupoid.IsInductiveGroupoid Q
        (ObjFreeGroupoid.equivPartialGroupoid 𝒬.toOrderedGroupoid.toObjFreeGroupoid)
        𝒬.toOrderedGroupoid.toPartialOrder := by
  let _ : PartialOrder Q := 𝒬.toOrderedGroupoid.toPartialOrder
  let 𝒢_L := ObjFreeGroupoid.equivPartialGroupoid 𝒬.toOrderedGroupoid.toObjFreeGroupoid
  have hid : ∀ x : Q, 𝒢_L.IsIdentity x ↔ x ∈ 𝒬.projections := fun x ↦
    (ObjFreeGroupoid.equivPartialGroupoid_isIdentity_iff 𝒬.toOrderedGroupoid.toObjFreeGroupoid x)
      |>.trans 𝒬.toOrderedGroupoid_isIdentity_iff
  rw [CategoryTheory.PartialGroupoid.isInductiveGroupoid_iff, hasProjectionMeets_iff]
  refine ⟨fun hM ↦ ⟨𝒬.toOrderedGroupoid.isOrderedGroupoid_equivPartialGroupoid,
      fun e f he hf ↦ ?_⟩, fun ⟨_, hM⟩ e he f hf ↦ ?_⟩
  · obtain ⟨m, hm, hme, hmf, hglb⟩ := hM e ((hid e).mp he) f ((hid f).mp hf)
    exact ⟨m, (hid m).mpr hm, hme, hmf, fun u hu hue huf ↦ hglb u ((hid u).mp hu) hue huf⟩
  · obtain ⟨m, hm, hme, hmf, hglb⟩ := hM e f ((hid e).mpr he) ((hid f).mpr hf)
    exact ⟨m, (hid m).mp hm, hme, hmf, fun u hu hue huf ↦ hglb u ((hid u).mpr hu) hue huf⟩

/-- Every inverse semigroup `S` viewed as a D-inverse constellation has projection meets given by
idempotent multiplication. -/
theorem hasProjectionMeets_ofInverseSemigroup (S : Type u) [InverseSemigroup S] :
    (DInverseConstellation.ofInverseSemigroup S).HasProjectionMeets := by
  intro e he f hf
  rw [ofInverseSemigroup_toConstellation, ofInverseSemigroup_projections] at he hf ⊢
  obtain ⟨h1, h2, h3⟩ := InverseSemigroup.isGLB_pair_of_mem_idempotents he hf
  exact ⟨e * f, InverseSemigroup.mul_mem_idempotents he hf,
    ofInverseSemigroup_natLE_iff.mpr h1, ofInverseSemigroup_natLE_iff.mpr h2,
    fun u _ hue huf ↦ ofInverseSemigroup_natLE_iff.mpr
      (h3 u (ofInverseSemigroup_natLE_iff.mp hue) (ofInverseSemigroup_natLE_iff.mp huf))⟩

end DInverseConstellation

/-- A bundled inductive D-inverse constellation on `Q`: a D-inverse constellation equipped with a
`SemilatticeInf` structure on $D(\mathcal{Q})$ whose partial order agrees with the natural order
`NatLE`. -/
structure InductiveDInverseConstellation (Q : Type u) extends DInverseConstellation Q where
  /-- Meet-semilattice structure on the projections $D(\mathcal{Q})$. -/
  semilatticeInfProjections : SemilatticeInf toConstellation.projections
  /-- Compatibility of the semilattice order on $D(\mathcal{Q})$ with `NatLE`. -/
  le_projections_iff : ∀ e f : toConstellation.projections,
    @LE.le toConstellation.projections semilatticeInfProjections.toLE e f ↔
      toConstellation.NatLE e.1 f.1

/-- Promote `hM : 𝒬.HasProjectionMeets` to a bundled `InductiveDInverseConstellation`. -/
noncomputable def DInverseConstellation.HasProjectionMeets.toInductiveDInverseConstellation
    {Q : Type u} {𝒬 : DInverseConstellation Q} (hM : 𝒬.HasProjectionMeets) :
    InductiveDInverseConstellation Q :=
  let po : PartialOrder 𝒬.projections :=
    @PartialOrder.lift 𝒬.projections Q (𝒬.partialOrderOfIsNormal 𝒬.isNormal)
      Subtype.val Subtype.coe_injective
  InductiveDInverseConstellation.mk 𝒬
    { po with
      inf := fun e f ↦
        ⟨Classical.choose (hM e.1 e.2 f.1 f.2), (Classical.choose_spec (hM e.1 e.2 f.1 f.2)).1⟩
      inf_le_left := fun e f ↦ (Classical.choose_spec (hM e.1 e.2 f.1 f.2)).2.1
      inf_le_right := fun e f ↦ (Classical.choose_spec (hM e.1 e.2 f.1 f.2)).2.2.1
      le_inf := fun u e f hue huf ↦
        (Classical.choose_spec (hM e.1 e.2 f.1 f.2)).2.2.2 u.1 u.2 hue huf }
    (fun _ _ ↦ Iff.rfl)

namespace InductiveDInverseConstellation
section Basic
variable {Q : Type u}

/-- Underlying ordered groupoid of an inductive D-inverse constellation. -/
noncomputable abbrev toOrderedGroupoid (ℐ : InductiveDInverseConstellation Q) :
    OrderedGroupoid Q := ℐ.toDInverseConstellation.toOrderedGroupoid

/-- Two bundled inductive D-inverse constellations with the same underlying D-inverse constellation
are equal. -/
theorem ext_toDInverseConstellation {ℐ₁ ℐ₂ : InductiveDInverseConstellation Q}
    (h : ℐ₁.toDInverseConstellation = ℐ₂.toDInverseConstellation) : ℐ₁ = ℐ₂ := by
  rcases ℐ₁ with ⟨𝒬₁, sl₁, hle₁⟩; rcases ℐ₂ with ⟨𝒬₂, sl₂, hle₂⟩
  dsimp only at h; subst h
  have hsl : sl₁ = sl₂ := SemilatticeInf.ext fun e f ↦ (hle₁ e f).trans (hle₂ e f).symm
  subst hsl; rfl

/-- Two bundled inductive D-inverse constellations with the same partial binary operation `mul?`
are equal. -/
theorem ext_mul? {ℐ₁ ℐ₂ : InductiveDInverseConstellation Q} (h : ℐ₁.mul? = ℐ₂.mul?) :
    ℐ₁ = ℐ₂ := ext_toDInverseConstellation (DInverseConstellation.ext_mul? h)

/-- Binary meet `e ∧ f` of two projections `e, f ∈ ℐ.projections`. -/
def projInf (ℐ : InductiveDInverseConstellation Q) (e f : Q)
    (he : e ∈ ℐ.projections) (hf : f ∈ ℐ.projections) : Q :=
  let _ : SemilatticeInf ℐ.projections := ℐ.semilatticeInfProjections
  ((⟨e, he⟩ : ℐ.projections) ⊓ ⟨f, hf⟩).1

lemma projInf_def (ℐ : InductiveDInverseConstellation Q) (e f : Q)
    (he : e ∈ ℐ.projections) (hf : f ∈ ℐ.projections) :
    ℐ.projInf e f he hf = (let _ : SemilatticeInf ℐ.projections := ℐ.semilatticeInfProjections
      ((⟨e, he⟩ : ℐ.projections) ⊓ ⟨f, hf⟩).1) := rfl

theorem projInf_mem_projections (ℐ : InductiveDInverseConstellation Q) (e f : Q)
    (he : e ∈ ℐ.projections) (hf : f ∈ ℐ.projections) : ℐ.projInf e f he hf ∈ ℐ.projections :=
  let _ : SemilatticeInf ℐ.projections := ℐ.semilatticeInfProjections
  ((⟨e, he⟩ : ℐ.projections) ⊓ ⟨f, hf⟩).2

theorem projInf_natLE_left (ℐ : InductiveDInverseConstellation Q) (e f : Q)
    (he : e ∈ ℐ.projections) (hf : f ∈ ℐ.projections) : ℐ.NatLE (ℐ.projInf e f he hf) e := by
  let _ : SemilatticeInf ℐ.projections := ℐ.semilatticeInfProjections
  exact (ℐ.le_projections_iff (⟨e, he⟩ ⊓ ⟨f, hf⟩) ⟨e, he⟩).mp inf_le_left

theorem projInf_natLE_right (ℐ : InductiveDInverseConstellation Q) (e f : Q)
    (he : e ∈ ℐ.projections) (hf : f ∈ ℐ.projections) : ℐ.NatLE (ℐ.projInf e f he hf) f := by
  let _ : SemilatticeInf ℐ.projections := ℐ.semilatticeInfProjections
  exact (ℐ.le_projections_iff (⟨e, he⟩ ⊓ ⟨f, hf⟩) ⟨f, hf⟩).mp inf_le_right

theorem natLE_projInf (ℐ : InductiveDInverseConstellation Q) {u e f : Q}
    (hu : u ∈ ℐ.projections) (he : e ∈ ℐ.projections) (hf : f ∈ ℐ.projections)
    (hue : ℐ.NatLE u e) (huf : ℐ.NatLE u f) : ℐ.NatLE u (ℐ.projInf e f he hf) := by
  let _ : SemilatticeInf ℐ.projections := ℐ.semilatticeInfProjections
  exact (ℐ.le_projections_iff ⟨u, hu⟩ (⟨e, he⟩ ⊓ ⟨f, hf⟩)).mp
    (le_inf ((ℐ.le_projections_iff ⟨u, hu⟩ ⟨e, he⟩).mpr hue)
      ((ℐ.le_projections_iff ⟨u, hu⟩ ⟨f, hf⟩).mpr huf))

theorem projInf_unique (ℐ : InductiveDInverseConstellation Q) {m e f : Q}
    (hm : m ∈ ℐ.projections) (he : e ∈ ℐ.projections) (hf : f ∈ ℐ.projections)
    (hme : ℐ.NatLE m e) (hmf : ℐ.NatLE m f)
    (hglb : ∀ u ∈ ℐ.projections, ℐ.NatLE u e → ℐ.NatLE u f → ℐ.NatLE u m) :
    m = ℐ.projInf e f he hf :=
  ℐ.natLE_antisymm ℐ.isNormal (ℐ.natLE_projInf hm he hf hme hmf)
    (hglb _ (ℐ.projInf_mem_projections e f he hf)
      (ℐ.projInf_natLE_left e f he hf) (ℐ.projInf_natLE_right e f he hf))

/-- Every `InductiveDInverseConstellation` satisfies `HasProjectionMeets`. -/
theorem hasProjectionMeets (ℐ : InductiveDInverseConstellation Q) : ℐ.HasProjectionMeets :=
  fun e he f hf ↦ ⟨ℐ.projInf e f he hf, ℐ.projInf_mem_projections e f he hf,
    ℐ.projInf_natLE_left e f he hf, ℐ.projInf_natLE_right e f he hf,
    fun _ hu hue huf ↦ ℐ.natLE_projInf hu he hf hue huf⟩

/-- Canonical equivalence between bundled `InductiveDInverseConstellation Q` and subtypes
`{𝒬 : DInverseConstellation Q // 𝒬.HasProjectionMeets}`. -/
noncomputable def equivHasProjectionMeets :
    InductiveDInverseConstellation Q ≃ {𝒬 : DInverseConstellation Q // 𝒬.HasProjectionMeets} where
  toFun ℐ := ⟨ℐ.toDInverseConstellation, ℐ.hasProjectionMeets⟩
  invFun p := p.2.toInductiveDInverseConstellation
  left_inv _ := ext_toDInverseConstellation rfl; right_inv _ := Subtype.ext rfl

/-- Associated Ehresmann–Schein–Nambooripad `IsInductiveGroupoid` proof. -/
theorem isInductiveGroupoid_equivPartialGroupoid (ℐ : InductiveDInverseConstellation Q) :
    @CategoryTheory.PartialGroupoid.IsInductiveGroupoid Q
      (ObjFreeGroupoid.equivPartialGroupoid ℐ.toOrderedGroupoid.toObjFreeGroupoid)
      ℐ.toOrderedGroupoid.toPartialOrder :=
  (ℐ.hasProjectionMeets_iff_isInductiveGroupoid).mp ℐ.hasProjectionMeets

/-- Agreement of `projInf` with ESN `idemInf` on the associated inductive groupoid. -/
theorem projInf_eq_idemInf (ℐ : InductiveDInverseConstellation Q) {e f : Q}
    (he : e ∈ ℐ.projections) (hf : f ∈ ℐ.projections)
    (he' : (ObjFreeGroupoid.equivPartialGroupoid
      ℐ.toOrderedGroupoid.toObjFreeGroupoid).IsIdentity e :=
        (ObjFreeGroupoid.equivPartialGroupoid_isIdentity_iff _ e).mpr
          (ℐ.toOrderedGroupoid_isIdentity_iff.mpr he))
    (hf' : (ObjFreeGroupoid.equivPartialGroupoid
      ℐ.toOrderedGroupoid.toObjFreeGroupoid).IsIdentity f :=
        (ObjFreeGroupoid.equivPartialGroupoid_isIdentity_iff _ f).mpr
          (ℐ.toOrderedGroupoid_isIdentity_iff.mpr hf)) :
    ℐ.projInf e f he hf =
      @CategoryTheory.PartialGroupoid.IsInductiveGroupoid.idemInf Q
        (ObjFreeGroupoid.equivPartialGroupoid ℐ.toOrderedGroupoid.toObjFreeGroupoid)
        ℐ.toOrderedGroupoid.toPartialOrder (isInductiveGroupoid_equivPartialGroupoid ℐ)
        e f he' hf' := by
  let _ : PartialOrder Q := ℐ.toOrderedGroupoid.toPartialOrder
  exact (isInductiveGroupoid_equivPartialGroupoid ℐ).idemInf_unique he' hf'
    (ℐ.projInf_natLE_left e f he hf) (ℐ.projInf_natLE_right e f he hf) fun u hu hue huf ↦
      ℐ.natLE_projInf (ℐ.toOrderedGroupoid_isIdentity_iff.mp
        ((ObjFreeGroupoid.equivPartialGroupoid_isIdentity_iff _ u).mp hu)) he hf hue huf

end Basic

section SemilatticeAndInverseSemigroup

/-- Every meet-semilattice `L` forms an inductive D-inverse constellation via
`DInverseConstellation.ofPartialOrder L` with `projInf e f = e ⊓ f`. -/
noncomputable def ofSemilatticeInf (L : Type u) [SemilatticeInf L] :
    InductiveDInverseConstellation L :=
  InductiveDInverseConstellation.mk (DInverseConstellation.ofPartialOrder L)
    { PartialOrder.lift (Subtype.val : (DInverseConstellation.ofPartialOrder L).projections → L)
        Subtype.coe_injective with
      inf := fun e f ↦
        ⟨e.1 ⊓ f.1, by change e.1 ⊓ f.1 ∈ (Constellation.ofPreorder L).projections; simp⟩
      inf_le_left := fun _ _ ↦ inf_le_left
      inf_le_right := fun _ _ ↦ inf_le_right
      le_inf := fun _ _ _ ↦ le_inf }
    (fun e f ↦ by
      change e.1 ≤ f.1 ↔ (Constellation.ofPreorder L).NatLE e.1 f.1
      exact (Constellation.ofPreorder_natLE_iff L).symm)

@[simp, grind =] theorem ofSemilatticeInf_toDInverseConstellation (L : Type u)
    [SemilatticeInf L] :
    (ofSemilatticeInf L).toDInverseConstellation = DInverseConstellation.ofPartialOrder L := rfl
@[simp, grind =] theorem ofSemilatticeInf_projInf (L : Type u) [SemilatticeInf L] (e f : L)
    (he : e ∈ (ofSemilatticeInf L).projections) (hf : f ∈ (ofSemilatticeInf L).projections) :
    (ofSemilatticeInf L).projInf e f he hf = e ⊓ f := rfl

/-- Every inverse semigroup `S` forms an inductive D-inverse constellation via
`DInverseConstellation.ofInverseSemigroup S` with projection meet `e * f`. -/
noncomputable def ofInverseSemigroup (S : Type u) [InverseSemigroup S] :
    InductiveDInverseConstellation S :=
  let po : PartialOrder (Constellation.ofInverseSemigroup S).projections :=
    @PartialOrder.lift (Constellation.ofInverseSemigroup S).projections S
      (InverseSemigroup.naturalPartialOrder S) Subtype.val Subtype.coe_injective
  have hmem : ∀ e : (Constellation.ofInverseSemigroup S).projections,
      e.1 ∈ InverseSemigroup.idempotents S := fun e ↦
    DInverseConstellation.ofInverseSemigroup_projections.subset e.2
  InductiveDInverseConstellation.mk (DInverseConstellation.ofInverseSemigroup S)
    { po with
      inf := fun e f ↦ ⟨e.1 * f.1,
        DInverseConstellation.ofInverseSemigroup_projections.symm.subset
          (InverseSemigroup.mul_mem_idempotents (hmem e) (hmem f))⟩
      inf_le_left := fun e f ↦
        (InverseSemigroup.isGLB_pair_of_mem_idempotents (hmem e) (hmem f)).1
      inf_le_right := fun e f ↦
        (InverseSemigroup.isGLB_pair_of_mem_idempotents (hmem e) (hmem f)).2.1
      le_inf := fun u e f hue huf ↦
        (InverseSemigroup.isGLB_pair_of_mem_idempotents (hmem e) (hmem f)).2.2 u.1 hue huf }
    (fun _ _ ↦ DInverseConstellation.ofInverseSemigroup_natLE_iff.symm)

@[simp, grind =] theorem ofInverseSemigroup_toDInverseConstellation (S : Type u)
    [InverseSemigroup S] :
    (ofInverseSemigroup S).toDInverseConstellation = DInverseConstellation.ofInverseSemigroup S :=
  rfl
@[simp, grind =] theorem ofInverseSemigroup_projInf {S : Type u} [InverseSemigroup S] (e f : S)
    (he : e ∈ (ofInverseSemigroup S).projections) (hf : f ∈ (ofInverseSemigroup S).projections) :
    (ofInverseSemigroup S).projInf e f he hf = e * f := rfl

/-- Canonical `InverseSemigroup` structure on an inductive D-inverse constellation `ℐ`, obtained as
the multiplicative opposite of the Ehresmann–Schein–Nambooripad pseudoproduct on
`ObjFreeGroupoid.equivPartialGroupoid ℐ.toOrderedGroupoid.toObjFreeGroupoid`. -/
@[instance_reducible]
noncomputable def toInverseSemigroup {Q : Type u} (ℐ : InductiveDInverseConstellation Q) :
    InverseSemigroup Q :=
  let _ : PartialOrder Q := ℐ.toOrderedGroupoid.toPartialOrder
  let hI := isInductiveGroupoid_equivPartialGroupoid ℐ
  let _ : InverseSemigroup Q := hI.toInverseSemigroup
  let _ : InverseSemigroup Qᵐᵒᵖ := InverseSemigroup.instMulOpposite
  { mul := fun x y ↦ (MulOpposite.op x * MulOpposite.op y).unop
    mul_assoc := fun x y z ↦ congrArg MulOpposite.unop
      (_root_.mul_assoc (MulOpposite.op x) (MulOpposite.op y) (MulOpposite.op z))
    star := fun x ↦ (star (MulOpposite.op x)).unop
    star_involutive := fun x ↦ congrArg MulOpposite.unop (star_star (MulOpposite.op x))
    star_mul := fun x y ↦ congrArg MulOpposite.unop (star_mul (MulOpposite.op x) (MulOpposite.op y))
    mul_star_mul_self := fun x ↦
      congrArg MulOpposite.unop (InverseSemigroup.mul_star_mul_self (MulOpposite.op x))
    comm_of_idempotent := fun {_ _} he hf ↦ congrArg MulOpposite.unop
      (InverseSemigroup.comm_of_idempotent (congrArg MulOpposite.op he)
        (congrArg MulOpposite.op hf)) }

theorem toInverseSemigroup_mul_def {Q : Type u} (ℐ : InductiveDInverseConstellation Q) (x y : Q) :
    @HMul.hMul Q Q Q (@instHMul Q ℐ.toInverseSemigroup.toMul) x y =
      @CategoryTheory.PartialGroupoid.IsInductiveGroupoid.pseudoproduct Q
        (ObjFreeGroupoid.equivPartialGroupoid ℐ.toOrderedGroupoid.toObjFreeGroupoid)
        ℐ.toOrderedGroupoid.toPartialOrder (isInductiveGroupoid_equivPartialGroupoid ℐ) y x := rfl

theorem toInverseSemigroup_star_def {Q : Type u} (ℐ : InductiveDInverseConstellation Q) (x : Q) :
    @Star.star Q ℐ.toInverseSemigroup.toStar x = ℐ.inv x :=
  (ObjFreeGroupoid.equivPartialGroupoid_inv ℐ.toOrderedGroupoid.toObjFreeGroupoid x).trans
    (ℐ.toDInverseConstellation.toOrderedGroupoid_inv x)

private lemma semigroup_ext_mul {S : Type u} {s₁ s₂ : Semigroup S}
    (h : @Mul.mul S s₁.toMul = @Mul.mul S s₂.toMul) : s₁ = s₂ := by
  rcases s₁ with @⟨⟨m₁⟩, _⟩; rcases s₂ with @⟨⟨m₂⟩, _⟩; subst h; rfl
private lemma starMul_ext_star {S : Type u} {m : Mul S} {sm₁ sm₂ : @StarMul S m}
    (h : @Star.star S sm₁.toStar = @Star.star S sm₂.toStar) : sm₁ = sm₂ := by
  rcases sm₁ with @⟨@⟨⟨st₁⟩, _⟩, _⟩; rcases sm₂ with @⟨@⟨⟨st₂⟩, _⟩, _⟩; subst h; rfl

private lemma inverseSemigroup_ext_mul {S : Type u} {i₁ i₂ : InverseSemigroup S}
    (hmul : ∀ x y : S,
      @HMul.hMul S S S (@instHMul S i₁.toMul) x y =
        @HMul.hMul S S S (@instHMul S i₂.toMul) x y) : i₁ = i₂ := by
  have hm_fn : @Mul.mul S i₁.toMul = @Mul.mul S i₂.toMul := funext fun x ↦ funext fun y ↦ hmul x y
  have hs_fn : @Star.star S i₁.toStar = @Star.star S i₂.toStar := funext fun x ↦ by
    let s₁ := @Star.star S i₁.toStar x
    have hinv₁ := @InverseSemigroup.isSemigroupInverse_star S i₁ x
    exact (@InverseSemigroup.isSemigroupInverse_iff_eq_star S i₂ x s₁).mp
      ⟨by simpa only [hmul] using hinv₁.1, by simpa only [hmul] using hinv₁.2⟩
  rcases i₁ with @⟨sem₁, sm₁, _, _⟩; rcases i₂ with @⟨sem₂, sm₂, _, _⟩
  have hsem : sem₁ = sem₂ := semigroup_ext_mul hm_fn; subst hsem
  have hsm : sm₁ = sm₂ := starMul_ext_star hs_fn; subst hsm; rfl

/-- **Object round-trip**: for any inductive D-inverse constellation `ℐ`, constructing its inverse
semigroup `ℐ.toInverseSemigroup` and viewing it again as an inductive D-inverse constellation
recovers `ℐ` strictly. -/
theorem ofInverseSemigroup_toInverseSemigroup {Q : Type u}
    (ℐ : InductiveDInverseConstellation Q) : @ofInverseSemigroup Q ℐ.toInverseSemigroup = ℐ := by
  let _ : PartialOrder Q := ℐ.toOrderedGroupoid.toPartialOrder
  let 𝒢_L := ObjFreeGroupoid.equivPartialGroupoid ℐ.toOrderedGroupoid.toObjFreeGroupoid
  let hI := isInductiveGroupoid_equivPartialGroupoid ℐ
  let _ : InverseSemigroup Q := ℐ.toInverseSemigroup
  have hgroupoid_R : @CategoryTheory.PartialGroupoid.ofInverseSemigroup Q hI.toInverseSemigroup =
      𝒢_L := hI.ofInverseSemigroup_toInverseSemigroup_eq
  have hord_eq : OrderedGroupoid.ofInverseSemigroup Q = ℐ.toOrderedGroupoid := by
    refine OrderedGroupoid.ext_comp?_le (funext fun s ↦ funext fun t ↦ ?_) (fun s t ↦ ?_)
    · have hmul_ts : (@CategoryTheory.PartialGroupoid.ofInverseSemigroup Q
          hI.toInverseSemigroup).mul? t s = ℐ.toOrderedGroupoid.comp? s t :=
        congrFun (congrFun (congrArg CategoryTheory.PartialGroupoid.mul? hgroupoid_R) t) s
      rw [← hmul_ts]
      have hcond : (star s * s = t * star t) ↔
          (hI.pseudoproduct (𝒢_L.inv t) t = hI.pseudoproduct s (𝒢_L.inv s)) := eq_comm
      by_cases hc : star s * s = t * star t
      · rw [OrderedGroupoid.ofInverseSemigroup_comp?_of_eq hc,
          @CategoryTheory.PartialGroupoid.ofInverseSemigroup_mul?_of_eq Q hI.toInverseSemigroup
            t s (hcond.mp hc)]; rfl
      · have hnc₁ : ¬ (OrderedGroupoid.ofInverseSemigroup Q).Comp s t := by
          rwa [OrderedGroupoid.ofInverseSemigroup_comp_iff]
        have hnc₂ : ¬ (@CategoryTheory.PartialGroupoid.ofInverseSemigroup Q
            hI.toInverseSemigroup).Comp t s := by
          rw [@CategoryTheory.PartialGroupoid.ofInverseSemigroup_comp_iff Q hI.toInverseSemigroup]
          exact mt hcond.mpr hc
        rw [(OrderedGroupoid.ofInverseSemigroup Q).comp?_eq_none_iff.mpr hnc₁,
          (@CategoryTheory.PartialGroupoid.ofInverseSemigroup Q
            hI.toInverseSemigroup).mul?_eq_none_iff.mpr hnc₂]
    · rw [OrderedGroupoid.ofInverseSemigroup_le_iff_naturalLE]
      have hop : InverseSemigroup.NaturalLE s t ↔
          @InverseSemigroup.NaturalLE Qᵐᵒᵖ
            (@InverseSemigroup.instMulOpposite Q hI.toInverseSemigroup)
            (MulOpposite.op s) (MulOpposite.op t) := by
        rw [InverseSemigroup.naturalLE_iff, @InverseSemigroup.naturalLE_iff Qᵐᵒᵖ
          (@InverseSemigroup.instMulOpposite Q hI.toInverseSemigroup)]
        exact ⟨congrArg MulOpposite.op, congrArg MulOpposite.unop⟩
      exact hop.trans ((@InverseSemigroup.naturalLE_op_iff Q hI.toInverseSemigroup s t).trans
        hI.naturalLE_toInverseSemigroup_iff)
  apply ext_toDInverseConstellation
  rw [ofInverseSemigroup_toDInverseConstellation,
    ← (DInverseConstellation.ofInverseSemigroup Q).toDInverseConstellation_toOrderedGroupoid,
    DInverseConstellation.ofInverseSemigroup_toOrderedGroupoid Q, hord_eq,
    ℐ.toDInverseConstellation.toDInverseConstellation_toOrderedGroupoid]

/-- **Semigroup round-trip**: for any inverse semigroup `S`, viewing `S` as an inductive D-inverse
constellation and taking `toInverseSemigroup` recovers the original `InverseSemigroup S` structure
strictly. -/
@[simp, grind =] theorem toInverseSemigroup_ofInverseSemigroup (S : Type u)
    [inst : InverseSemigroup S] : (ofInverseSemigroup S).toInverseSemigroup = inst := by
  refine inverseSemigroup_ext_mul fun x y ↦ ?_
  rw [toInverseSemigroup_mul_def]
  let ℐ := ofInverseSemigroup S; let _ : PartialOrder S := ℐ.toOrderedGroupoid.toPartialOrder
  let 𝒢_L := ObjFreeGroupoid.equivPartialGroupoid ℐ.toOrderedGroupoid.toObjFreeGroupoid
  let hI := isInductiveGroupoid_equivPartialGroupoid ℐ; let hOG := hI.toIsOrderedGroupoid
  have hord : ℐ.toOrderedGroupoid = OrderedGroupoid.ofInverseSemigroup S :=
    DInverseConstellation.ofInverseSemigroup_toOrderedGroupoid S
  have hdom_L : ∀ a : S, 𝒢_L.dom a = a * star a := fun a ↦ by
    rw [ObjFreeGroupoid.equivPartialGroupoid_dom, hord, OrderedGroupoid.ofInverseSemigroup_dom]
  have hran_L : ∀ a : S, 𝒢_L.ran a = star a * a := fun a ↦ by
    rw [ObjFreeGroupoid.equivPartialGroupoid_ran, hord, OrderedGroupoid.ofInverseSemigroup_ran]
  let e := hI.idemInf (𝒢_L.dom y) (𝒢_L.ran x) (𝒢_L.isIdentity_dom y) (𝒢_L.isIdentity_ran x)
  have he_id := hI.idemInf_isIdentity (𝒢_L.dom y) (𝒢_L.ran x)
    (𝒢_L.isIdentity_dom y) (𝒢_L.isIdentity_ran x)
  have he_le₁ := hI.idemInf_le_left (𝒢_L.dom y) (𝒢_L.ran x)
    (𝒢_L.isIdentity_dom y) (𝒢_L.isIdentity_ran x)
  have he_le₂ := hI.idemInf_le_right (𝒢_L.dom y) (𝒢_L.ran x)
    (𝒢_L.isIdentity_dom y) (𝒢_L.isIdentity_ran x)
  have he_eq : e = (y * star y) * (star x * x) := by
    have hdy_proj : 𝒢_L.dom y ∈ ℐ.projections :=
      DInverseConstellation.ofInverseSemigroup_projections.symm.subset
        (hdom_L y ▸ InverseSemigroup.mul_star_self_mem_idempotents y)
    have hrx_proj : 𝒢_L.ran x ∈ ℐ.projections :=
      DInverseConstellation.ofInverseSemigroup_projections.symm.subset
        (hran_L x ▸ InverseSemigroup.star_mul_self_mem_idempotents x)
    change hI.idemInf (𝒢_L.dom y) (𝒢_L.ran x) _ _ = (y * star y) * (star x * x)
    rw [← ℐ.projInf_eq_idemInf hdy_proj hrx_proj (𝒢_L.isIdentity_dom y) (𝒢_L.isIdentity_ran x),
      ofInverseSemigroup_projInf, hdom_L, hran_L]
  have he_idem : e ∈ InverseSemigroup.idempotents S := he_eq ▸
    InverseSemigroup.mul_mem_idempotents (InverseSemigroup.mul_star_self_mem_idempotents y)
      (InverseSemigroup.star_mul_self_mem_idempotents x)
  have he_star := InverseSemigroup.star_eq_self_of_mem_idempotents he_idem
  have he_mul := InverseSemigroup.mem_idempotents_iff.mp he_idem
  have he_comm : e = (star x * x) * (y * star y) := he_eq.trans
    (InverseSemigroup.comm_of_idempotent (InverseSemigroup.mul_star_self_mem_idempotents y)
      (InverseSemigroup.star_mul_self_mem_idempotents x))
  have hres_y : hOG.restrict y e he_id he_le₁ = e * y := by
    symm; refine hOG.restrict_unique he_id he_le₁
      (DInverseConstellation.ofInverseSemigroup_natLE_iff.mpr
        ((InverseSemigroup.exists_idempotent_mul_iff (e * y) y).mp ⟨e, he_idem, rfl⟩)) ?_
    rw [hdom_L, star_mul, he_star]
    calc (e * y) * (star y * e) = ((star x * x) * ((y * star y) * (y * star y))) * e := by
          rw [he_comm]; simp only [_root_.mul_assoc]
      _ = e := by
          rw [InverseSemigroup.mem_idempotents_iff.mp
            (InverseSemigroup.mul_star_self_mem_idempotents y), ← he_comm, he_mul]
  have hcores_x : hOG.corestrict x e he_id he_le₂ = x * e := by
    symm; refine hOG.corestrict_unique he_id he_le₂
      (DInverseConstellation.ofInverseSemigroup_natLE_iff.mpr
        ((InverseSemigroup.exists_mul_idempotent_iff (x * e) x).mp ⟨e, he_idem, rfl⟩)) ?_
    rw [hran_L, star_mul, he_star]
    calc (e * star x) * (x * e) = e * (((star x * x) * (star x * x)) * (y * star y)) := by
          rw [he_comm]; simp only [_root_.mul_assoc]
      _ = e := by
          rw [InverseSemigroup.mem_idempotents_iff.mp
            (InverseSemigroup.star_mul_self_mem_idempotents x), ← he_comm, he_mul]
  rw [CategoryTheory.PartialGroupoid.IsInductiveGroupoid.pseudoproduct_def]
  have hcomp_xe_ey : (OrderedGroupoid.ofInverseSemigroup S).Comp (x * e) (e * y) := by
    rw [OrderedGroupoid.ofInverseSemigroup_comp_iff]
    exact (by rw [← hran_L, ← hcores_x, hOG.ran_corestrict] : star (x * e) * (x * e) = e).trans
      (by rw [← hdom_L, ← hres_y, hOG.dom_restrict] : (e * y) * star (e * y) = e).symm
  have hc_L : 𝒢_L.Comp (hOG.restrict y e he_id he_le₁) (hOG.corestrict x e he_id he_le₂) :=
    𝒢_L.comp_iff_dom_eq_ran.mpr
      ((hOG.dom_restrict y e he_id he_le₁).trans (hOG.ran_corestrict x e he_id he_le₂).symm)
  have hmul_val : 𝒢_L.mul (hOG.restrict y e he_id he_le₁)
      (hOG.corestrict x e he_id he_le₂) hc_L = (x * e) * (e * y) := by
    refine 𝒢_L.mul_eq_of_mul?_eq_some ?_ hc_L
    rw [hres_y, hcores_x, ObjFreeGroupoid.equivPartialGroupoid_mul?, hord]
    exact OrderedGroupoid.ofInverseSemigroup_comp?_of_eq
      (OrderedGroupoid.ofInverseSemigroup_comp_iff.mp hcomp_xe_ey)
  rw [hmul_val]
  calc (x * e) * (e * y) = x * (e * e) * y := by simp only [_root_.mul_assoc]
    _ = (x * star x * x) * (y * star y * y) := by
          rw [he_mul, he_comm]; simp only [_root_.mul_assoc]
    _ = x * y := by rw [InverseSemigroup.mul_star_mul_self, InverseSemigroup.mul_star_mul_self]

end SemilatticeAndInverseSemigroup
end InductiveDInverseConstellation

/-! ### 3. Inductive Radiants, Category Isomorphism, and Sharpness Benchmarks -/

section InductiveRadiantsAndCategoryIso

/-- An inductive radiant `ρ : P → Q` between inductive D-inverse constellations: a radiant of
underlying constellations that also preserves binary meets on projections. -/
def IsInductiveRadiant {P : Type u} {Q : Type v}
    (ℐ₁ : InductiveDInverseConstellation P) (ℐ₂ : InductiveDInverseConstellation Q)
    (ρ : P → Q) : Prop :=
  IsRadiant ℐ₁.toConstellation ℐ₂.toConstellation ρ ∧
    ∀ (hρ : IsRadiant ℐ₁.toConstellation ℐ₂.toConstellation ρ)
      ⦃e f : P⦄ (he : e ∈ ℐ₁.projections) (hf : f ∈ ℐ₁.projections),
      ρ (ℐ₁.projInf e f he hf) =
        ℐ₂.projInf (ρ e) (ρ f) (hρ.map_mem_projections he) (hρ.map_mem_projections hf)

lemma isInductiveRadiant_def {P : Type u} {Q : Type v}
    (ℐ₁ : InductiveDInverseConstellation P) (ℐ₂ : InductiveDInverseConstellation Q) (ρ : P → Q) :
    IsInductiveRadiant ℐ₁ ℐ₂ ρ =
      (IsRadiant ℐ₁.toConstellation ℐ₂.toConstellation ρ ∧
        ∀ (hρ : IsRadiant ℐ₁.toConstellation ℐ₂.toConstellation ρ)
          ⦃e f : P⦄ (he : e ∈ ℐ₁.projections) (hf : f ∈ ℐ₁.projections),
          ρ (ℐ₁.projInf e f he hf) =
            ℐ₂.projInf (ρ e) (ρ f) (hρ.map_mem_projections he) (hρ.map_mem_projections hf)) := rfl

@[grind =] theorem isInductiveRadiant_iff {P : Type u} {Q : Type v}
    {ℐ₁ : InductiveDInverseConstellation P} {ℐ₂ : InductiveDInverseConstellation Q} {ρ : P → Q} :
    IsInductiveRadiant ℐ₁ ℐ₂ ρ ↔
      IsRadiant ℐ₁.toConstellation ℐ₂.toConstellation ρ ∧
      ∀ (hρ : IsRadiant ℐ₁.toConstellation ℐ₂.toConstellation ρ)
        ⦃e f : P⦄ (he : e ∈ ℐ₁.projections) (hf : f ∈ ℐ₁.projections),
        ρ (ℐ₁.projInf e f he hf) =
          ℐ₂.projInf (ρ e) (ρ f) (hρ.map_mem_projections he) (hρ.map_mem_projections hf) := Iff.rfl

namespace IsInductiveRadiant
variable {P : Type u} {Q : Type v} {R : Type w}
variable {ℐ₁ : InductiveDInverseConstellation P} {ℐ₂ : InductiveDInverseConstellation Q}
variable {ℐ₃ : InductiveDInverseConstellation R} {ρ : P → Q}

theorem isRadiant (h : IsInductiveRadiant ℐ₁ ℐ₂ ρ) :
    IsRadiant ℐ₁.toConstellation ℐ₂.toConstellation ρ := h.1
theorem map_projInf (h : IsInductiveRadiant ℐ₁ ℐ₂ ρ) {e f : P}
    (he : e ∈ ℐ₁.projections) (hf : f ∈ ℐ₁.projections) :
    ρ (ℐ₁.projInf e f he hf) =
      ℐ₂.projInf (ρ e) (ρ f) (h.1.map_mem_projections he) (h.1.map_mem_projections hf) :=
  h.2 h.1 he hf
theorem id (ℐ : InductiveDInverseConstellation P) : IsInductiveRadiant ℐ ℐ _root_.id :=
  ⟨IsRadiant.id ℐ.toConstellation, fun _ _ _ _ _ ↦ rfl⟩
theorem comp {σ : Q → R} (hσ : IsInductiveRadiant ℐ₂ ℐ₃ σ) (hρ : IsInductiveRadiant ℐ₁ ℐ₂ ρ) :
    IsInductiveRadiant ℐ₁ ℐ₃ (σ ∘ ρ) :=
  ⟨hσ.1.comp hρ.1, fun _ _ _ he hf ↦ by
    simp only [Function.comp_apply, hρ.map_projInf he hf, hσ.map_projInf]⟩

end IsInductiveRadiant

/-- Bundled inductive radiant between inductive D-inverse constellations. -/
@[ext] structure InductiveRadiant {P : Type u} {Q : Type v}
    (ℐ₁ : InductiveDInverseConstellation P) (ℐ₂ : InductiveDInverseConstellation Q) where
  /-- Underlying map. -/ toFun : P → Q
  /-- Inductive radiant property. -/ isInductiveRadiant' : IsInductiveRadiant ℐ₁ ℐ₂ toFun

/-- `FunLike` instance on `InductiveRadiant ℐ₁ ℐ₂`. -/
instance instFunLikeInductiveRadiant {P : Type u} {Q : Type v}
    (ℐ₁ : InductiveDInverseConstellation P) (ℐ₂ : InductiveDInverseConstellation Q) :
    FunLike (InductiveRadiant ℐ₁ ℐ₂) P Q where
  coe := InductiveRadiant.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace InductiveRadiant
variable {P : Type u} {Q : Type v} {R : Type w}
variable {ℐ₁ : InductiveDInverseConstellation P} {ℐ₂ : InductiveDInverseConstellation Q}
variable {ℐ₃ : InductiveDInverseConstellation R}

theorem isInductiveRadiant (f : InductiveRadiant ℐ₁ ℐ₂) : IsInductiveRadiant ℐ₁ ℐ₂ f :=
  f.isInductiveRadiant'
/-- Forgetful map to a constellation `Radiant`. -/
def toRadiant (f : InductiveRadiant ℐ₁ ℐ₂) : Radiant ℐ₁.toConstellation ℐ₂.toConstellation :=
  ⟨f, f.isInductiveRadiant.1⟩
/-- Identity inductive radiant. -/
def id (ℐ : InductiveDInverseConstellation P) : InductiveRadiant ℐ ℐ :=
  ⟨_root_.id, IsInductiveRadiant.id ℐ⟩
/-- Composition of bundled inductive radiants. -/
def comp (g : InductiveRadiant ℐ₂ ℐ₃) (f : InductiveRadiant ℐ₁ ℐ₂) : InductiveRadiant ℐ₁ ℐ₃ :=
  ⟨g ∘ f, g.isInductiveRadiant.comp f.isInductiveRadiant⟩
@[simp, grind =] theorem id_apply (ℐ : InductiveDInverseConstellation P) (x : P) :
    (InductiveRadiant.id ℐ : P → P) x = x := rfl
@[simp, grind =] theorem comp_apply (g : InductiveRadiant ℐ₂ ℐ₃) (f : InductiveRadiant ℐ₁ ℐ₂)
    (x : P) : g.comp f x = g (f x) := rfl

end InductiveRadiant

/-- Bridge between radiants of D-inverse constellations and ordered groupoid homomorphisms
`CategoryTheory.PartialGroupoid.IsOrderedHom`. -/
theorem DInverseConstellation.isRadiant_iff_isOrderedHom {P : Type u} {Q : Type v}
    (𝒬₁ : DInverseConstellation P) (𝒬₂ : DInverseConstellation Q) {ρ : P → Q} :
    IsRadiant 𝒬₁.toConstellation 𝒬₂.toConstellation ρ ↔
      @CategoryTheory.PartialGroupoid.IsOrderedHom P Q
        (ObjFreeGroupoid.equivPartialGroupoid 𝒬₁.toOrderedGroupoid.toObjFreeGroupoid)
        𝒬₁.toOrderedGroupoid.toPartialOrder
        (ObjFreeGroupoid.equivPartialGroupoid 𝒬₂.toOrderedGroupoid.toObjFreeGroupoid)
        𝒬₂.toOrderedGroupoid.toPartialOrder ρ := by
  let _ : PartialOrder P := 𝒬₁.toOrderedGroupoid.toPartialOrder
  let _ : PartialOrder Q := 𝒬₂.toOrderedGroupoid.toPartialOrder
  rw [𝒬₁.isRadiant_iff_isOrdCatFunctor 𝒬₂, isOrdCatFunctor_iff,
    CategoryTheory.PartialGroupoid.isOrderedHom_iff]
  refine and_congr ?_ Iff.rfl
  rw [isObjFreeFunctor_iff]
  refine ⟨fun ⟨_, _, hm⟩ g h hgh ↦ hm hgh, fun hφ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y hxy ↦ hφ hxy⟩⟩
  · change ρ (𝒬₁.toOrderedGroupoid.dom x) = 𝒬₂.toOrderedGroupoid.dom (ρ x)
    simpa only [ObjFreeGroupoid.equivPartialGroupoid_dom] using hφ.map_dom x
  · change ρ (𝒬₁.toOrderedGroupoid.ran x) = 𝒬₂.toOrderedGroupoid.ran (ρ x)
    simpa only [ObjFreeGroupoid.equivPartialGroupoid_ran] using hφ.map_ran x

/-- Bridge between `IsInductiveRadiant` and Ehresmann–Schein–Nambooripad
`CategoryTheory.PartialGroupoid.IsInductiveHom`. -/
theorem isInductiveRadiant_iff_isInductiveHom {P : Type u} {Q : Type v}
    (ℐ₁ : InductiveDInverseConstellation P) (ℐ₂ : InductiveDInverseConstellation Q) {ρ : P → Q} :
    IsInductiveRadiant ℐ₁ ℐ₂ ρ ↔
      @CategoryTheory.PartialGroupoid.IsInductiveHom P Q
        (ObjFreeGroupoid.equivPartialGroupoid ℐ₁.toOrderedGroupoid.toObjFreeGroupoid)
        ℐ₁.toOrderedGroupoid.toPartialOrder
        (ObjFreeGroupoid.equivPartialGroupoid ℐ₂.toOrderedGroupoid.toObjFreeGroupoid)
        ℐ₂.toOrderedGroupoid.toPartialOrder
        (InductiveDInverseConstellation.isInductiveGroupoid_equivPartialGroupoid ℐ₁)
        (InductiveDInverseConstellation.isInductiveGroupoid_equivPartialGroupoid ℐ₂) ρ := by
  let _ : PartialOrder P := ℐ₁.toOrderedGroupoid.toPartialOrder
  let _ : PartialOrder Q := ℐ₂.toOrderedGroupoid.toPartialOrder
  let 𝒢₁_L := ObjFreeGroupoid.equivPartialGroupoid ℐ₁.toOrderedGroupoid.toObjFreeGroupoid
  have hid₁ : ∀ x : P, 𝒢₁_L.IsIdentity x ↔ x ∈ ℐ₁.projections := fun x ↦
    (ObjFreeGroupoid.equivPartialGroupoid_isIdentity_iff _ x).trans
      ℐ₁.toDInverseConstellation.toOrderedGroupoid_isIdentity_iff
  rw [isInductiveRadiant_iff, CategoryTheory.PartialGroupoid.isInductiveHom_iff]
  refine ⟨fun ⟨hρ, hinf⟩ ↦ ⟨(ℐ₁.toDInverseConstellation.isRadiant_iff_isOrderedHom
      ℐ₂.toDInverseConstellation).mp hρ, fun hφ e f he hf ↦ ?_⟩, fun ⟨hord, hinf⟩ ↦ ?_⟩
  · have he' := (hid₁ e).mp he; have hf' := (hid₁ f).mp hf
    rw [← ℐ₁.projInf_eq_idemInf he' hf' he hf,
      ← ℐ₂.projInf_eq_idemInf (hρ.map_mem_projections he') (hρ.map_mem_projections hf')
        (hφ.map_isIdentity he) (hφ.map_isIdentity hf)]
    exact hinf hρ he' hf'
  · have hρ :=
      (ℐ₁.toDInverseConstellation.isRadiant_iff_isOrderedHom ℐ₂.toDInverseConstellation).mpr hord
    refine ⟨hρ, fun _ e f he hf ↦ ?_⟩
    have he' := (hid₁ e).mpr he; have hf' := (hid₁ f).mpr hf
    rw [ℐ₁.projInf_eq_idemInf he hf he' hf',
      ℐ₂.projInf_eq_idemInf (hρ.map_mem_projections he) (hρ.map_mem_projections hf)
        (hord.1.map_isIdentity he') (hord.1.map_isIdentity hf')]
    exact hinf hord.1 e f he' hf'

/-- Morphism theorem for inductive D-inverse constellations: `ρ` is an inductive radiant between
`ℐ₁` and `ℐ₂` if and only if `ρ` is a semigroup homomorphism between `ℐ₁.toInverseSemigroup` and
`ℐ₂.toInverseSemigroup`. -/
theorem isInductiveRadiant_iff_map_mul {P : Type u} {Q : Type v}
    (ℐ₁ : InductiveDInverseConstellation P) (ℐ₂ : InductiveDInverseConstellation Q) {ρ : P → Q} :
    IsInductiveRadiant ℐ₁ ℐ₂ ρ ↔
      ∀ x y : P,
        ρ (@HMul.hMul P P P (@instHMul P ℐ₁.toInverseSemigroup.toMul) x y) =
          @HMul.hMul Q Q Q (@instHMul Q ℐ₂.toInverseSemigroup.toMul) (ρ x) (ρ y) := by
  let _ : PartialOrder P := ℐ₁.toOrderedGroupoid.toPartialOrder
  let _ : PartialOrder Q := ℐ₂.toOrderedGroupoid.toPartialOrder
  rw [isInductiveRadiant_iff_isInductiveHom ℐ₁ ℐ₂,
    CategoryTheory.PartialGroupoid.isInductiveHom_iff_map_pseudoproduct
      (InductiveDInverseConstellation.isInductiveGroupoid_equivPartialGroupoid ℐ₁)
      (InductiveDInverseConstellation.isInductiveGroupoid_equivPartialGroupoid ℐ₂)]
  exact ⟨fun h x y ↦ h y x, fun h y x ↦ h x y⟩

/-- Dual morphism theorem: a map between inverse semigroups `S` and `T` is a semigroup homomorphism
if and only if it is an inductive radiant between their associated inductive D-inverse
constellations. -/
theorem isMulHom_iff_isInductiveRadiant {S : Type u} {T : Type v}
    [InverseSemigroup S] [InverseSemigroup T] {ρ : S → T} :
    (∀ x y : S, ρ (x * y) = ρ x * ρ y) ↔
      IsInductiveRadiant (InductiveDInverseConstellation.ofInverseSemigroup S)
        (InductiveDInverseConstellation.ofInverseSemigroup T) ρ := by
  rw [isInductiveRadiant_iff_map_mul,
    InductiveDInverseConstellation.toInverseSemigroup_ofInverseSemigroup S,
    InductiveDInverseConstellation.toInverseSemigroup_ofInverseSemigroup T]

/-- Bundled object of the category of inductive D-inverse constellations in universe `u`. -/
@[ext] structure InductiveDInvConstellationObj : Type (u + 1) where
  /-- Underlying carrier type. -/ carrier : Type u
  /-- Inductive D-inverse constellation structure on `carrier`. -/
  str : InductiveDInverseConstellation carrier

/-- Category instance on `InductiveDInvConstellationObj.{u}` with morphisms `InductiveRadiant`. -/
instance instCategoryInductiveDInvConstellationObj :
    CategoryTheory.Category.{u} InductiveDInvConstellationObj.{u} where
  Hom X Y := InductiveRadiant X.str Y.str
  id X := InductiveRadiant.id X.str; comp f g := g.comp f
  id_comp _ := InductiveRadiant.ext rfl; comp_id _ := InductiveRadiant.ext rfl
  assoc _ _ _ := InductiveRadiant.ext rfl

/-- Bundled object of the category of inverse semigroups in universe `u`. -/
@[ext] structure InverseSemigroupObj : Type (u + 1) where
  /-- Underlying carrier type. -/ carrier : Type u
  /-- Inverse semigroup structure on `carrier`. -/ str : InverseSemigroup carrier

/-- Canonical `InverseSemigroup` instance on the carrier of `X : InverseSemigroupObj`. -/
instance instInverseSemigroupObjCarrier (X : InverseSemigroupObj.{u}) :
    InverseSemigroup X.carrier := X.str

/-- Category instance on `InverseSemigroupObj.{u}` with semigroup homomorphisms as arrows. -/
instance instCategoryInverseSemigroupObj :
    CategoryTheory.Category.{u} InverseSemigroupObj.{u} where
  Hom X Y := @MulHom X.carrier Y.carrier X.str.toMul Y.str.toMul
  id X := @MulHom.id X.carrier X.str.toMul
  comp {X Y Z} f g :=
    @MulHom.comp X.carrier Y.carrier Z.carrier X.str.toMul Y.str.toMul Z.str.toMul g f
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc _ _ _ := by rfl

/-- Functor from inductive D-inverse constellations to inverse semigroups. -/
noncomputable def inductiveDInvToInverseSemigroupFunctor :
    InductiveDInvConstellationObj.{u} ⥤ InverseSemigroupObj.{u} where
  obj X := ⟨X.carrier, X.str.toInverseSemigroup⟩
  map {X Y} f :=
    @MulHom.mk X.carrier Y.carrier X.str.toInverseSemigroup.toMul Y.str.toInverseSemigroup.toMul
      f.toFun ((isInductiveRadiant_iff_map_mul X.str Y.str).mp f.isInductiveRadiant)
  map_id _ := by rfl
  map_comp _ _ := by rfl

/-- Functor from inverse semigroups to inductive D-inverse constellations. -/
noncomputable def inverseSemigroupToInductiveDInvFunctor :
    InverseSemigroupObj.{u} ⥤ InductiveDInvConstellationObj.{u} where
  obj X := ⟨X.carrier, @InductiveDInverseConstellation.ofInverseSemigroup X.carrier X.str⟩
  map {X Y} f :=
    { toFun := f.toFun
      isInductiveRadiant' :=
        (@isMulHom_iff_isInductiveRadiant X.carrier Y.carrier X.str Y.str f.toFun).mp f.map_mul' }
  map_id _ := InductiveRadiant.ext rfl; map_comp _ _ := InductiveRadiant.ext rfl

private lemma inductiveRadiant_heq {P : Type u} {Q : Type v}
    {ℐ₁ ℐ₂ : InductiveDInverseConstellation P} {𝒥₁ 𝒥₂ : InductiveDInverseConstellation Q}
    (hℐ : ℐ₁ = ℐ₂) (h𝒥 : 𝒥₁ = 𝒥₂) (f : InductiveRadiant ℐ₁ 𝒥₁) (g : InductiveRadiant ℐ₂ 𝒥₂)
    (hfg : f.toFun = g.toFun) : f ≍ g := by
  subst hℐ; subst h𝒥; exact heq_of_eq (InductiveRadiant.ext hfg)

private lemma mulHom_heq {A : Type u} {B : Type v} {i₁ i₂ : InverseSemigroup A}
    {j₁ j₂ : InverseSemigroup B} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (f : @MulHom A B i₁.toMul j₁.toMul) (g : @MulHom A B i₂.toMul j₂.toMul)
    (hfg : @MulHom.toFun A B i₁.toMul j₁.toMul f = @MulHom.toFun A B i₂.toMul j₂.toMul g) :
    f ≍ g := by
  subst hi; subst hj; cases f; cases g; dsimp only at hfg; subst hfg; rfl

/-- Strict functor composition identity on `InductiveDInvConstellationObj`. -/
theorem inductiveDInvToInverseSemigroupFunctor_comp_inv :
    inductiveDInvToInverseSemigroupFunctor.{u} ⋙ inverseSemigroupToInductiveDInvFunctor.{u} =
      𝟭 InductiveDInvConstellationObj.{u} :=
  CategoryTheory.Functor.hext
    (fun X ↦ congrArg (InductiveDInvConstellationObj.mk X.carrier)
      X.str.ofInverseSemigroup_toInverseSemigroup)
    fun X Y _ ↦ inductiveRadiant_heq X.str.ofInverseSemigroup_toInverseSemigroup
      Y.str.ofInverseSemigroup_toInverseSemigroup _ _ rfl

/-- Strict functor composition identity on `InverseSemigroupObj`. -/
theorem inverseSemigroupToInductiveDInvFunctor_comp_hom :
    inverseSemigroupToInductiveDInvFunctor.{u} ⋙ inductiveDInvToInverseSemigroupFunctor.{u} =
      𝟭 InverseSemigroupObj.{u} :=
  CategoryTheory.Functor.hext
    (fun X ↦ congrArg (InverseSemigroupObj.mk X.carrier)
      (@InductiveDInverseConstellation.toInverseSemigroup_ofInverseSemigroup X.carrier X.str))
    fun X Y _ ↦ mulHom_heq
      (@InductiveDInverseConstellation.toInverseSemigroup_ofInverseSemigroup X.carrier X.str)
      (@InductiveDInverseConstellation.toInverseSemigroup_ofInverseSemigroup Y.carrier Y.str)
      _ _ rfl

/-- Strict isomorphism in `CategoryTheory.Cat` between the category of inductive D-inverse
constellations (with inductive radiants as arrows) and the category of inverse semigroups. -/
noncomputable def inductiveDInvConstellationIsoInverseSemigroupCat :
    CategoryTheory.Cat.of InductiveDInvConstellationObj.{u} ≅
      CategoryTheory.Cat.of InverseSemigroupObj.{u} where
  hom := inductiveDInvToInverseSemigroupFunctor.{u}.toCatHom
  inv := inverseSemigroupToInductiveDInvFunctor.{u}.toCatHom
  hom_inv_id := CategoryTheory.Cat.ext inductiveDInvToInverseSemigroupFunctor_comp_inv.{u}
  inv_hom_id := CategoryTheory.Cat.ext inverseSemigroupToInductiveDInvFunctor_comp_hom.{u}

/-! #### Concrete Benchmarks: Plain Radiant vs Inductive Radiant, and Non-Inductive Poset -/

/-- On the four-element Boolean diamond `Bool × Bool`, there exists a plain `IsRadiant` on
`InductiveDInverseConstellation.ofSemilatticeInf (Bool × Bool)` that does not preserve binary meets
(hence is not an `IsInductiveRadiant`). -/
theorem exists_isRadiant_not_isInductiveRadiant_bool_prod :
    ∃ ρ : Bool × Bool → Bool × Bool,
      IsRadiant (InductiveDInverseConstellation.ofSemilatticeInf (Bool × Bool)).toConstellation
        (InductiveDInverseConstellation.ofSemilatticeInf (Bool × Bool)).toConstellation ρ ∧
      ¬ IsInductiveRadiant (InductiveDInverseConstellation.ofSemilatticeInf (Bool × Bool))
        (InductiveDInverseConstellation.ofSemilatticeInf (Bool × Bool)) ρ := by
  let ℐ := InductiveDInverseConstellation.ofSemilatticeInf (Bool × Bool)
  let ρ : Bool × Bool → Bool × Bool := fun p ↦ if p.1 || p.2 then (true, true) else (false, false)
  have hmono : Monotone ρ := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨h₁, h₂⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [ρ]
  have hrad : IsRadiant ℐ.toConstellation ℐ.toConstellation ρ := by
    rw [isRadiant_iff]
    refine ⟨fun s t hst ↦ ?_, fun s ↦ ?_⟩
    · have hle : s ≤ t := (Constellation.ofPreorder_comp_iff (Bool × Bool)).mp hst
      change (Constellation.ofPreorder (Bool × Bool)).mul? (ρ s) (ρ t) =
        ((Constellation.ofPreorder (Bool × Bool)).mul? s t).map ρ
      rw [Constellation.ofPreorder_mul?_of_le (Bool × Bool) (hmono hle),
        Constellation.ofPreorder_mul?_of_le (Bool × Bool) hle, Option.map_some]
    · change (Constellation.ofPreorder (Bool × Bool)).dom (ρ s) =
        ρ ((Constellation.ofPreorder (Bool × Bool)).dom s)
      rw [Constellation.ofPreorder_dom, Constellation.ofPreorder_dom]
  refine ⟨ρ, hrad, fun hind ↦ ?_⟩
  have he : ((true, false) : Bool × Bool) ∈ ℐ.projections := by
    change (true, false) ∈ (Constellation.ofPreorder (Bool × Bool)).projections; simp
  have hf : ((false, true) : Bool × Bool) ∈ ℐ.projections := by
    change (false, true) ∈ (Constellation.ofPreorder (Bool × Bool)).projections; simp
  have hmeet := hind.map_projInf he hf
  rw [InductiveDInverseConstellation.ofSemilatticeInf_projInf,
    InductiveDInverseConstellation.ofSemilatticeInf_projInf] at hmeet
  exact Bool.noConfusion (congrArg Prod.fst (hmeet : (false, false) = (true, true)))

/-- Four-element crown (bowtie) poset with two minimal elements `bot₀, bot₁` and two maximal
elements `top₀, top₁` satisfying `botᵢ ≤ topⱼ` for all `i, j`. -/
inductive BowtiePoset : Type
  /-- First minimal element. -/ | bot₀
  /-- Second minimal element. -/ | bot₁
  /-- First maximal element. -/ | top₀
  /-- Second maximal element. -/ | top₁
  deriving DecidableEq

namespace BowtiePoset

/-- Crown partial order relation: reflexivity plus `botᵢ ≤ topⱼ`. -/
def Rel (x y : BowtiePoset) : Prop :=
  x = y ∨ ((x = bot₀ ∨ x = bot₁) ∧ (y = top₀ ∨ y = top₁))

instance instPartialOrder : PartialOrder BowtiePoset where
  le := Rel
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [Rel]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [Rel]

@[simp] theorem le_iff {x y : BowtiePoset} : x ≤ y ↔ Rel x y := Iff.rfl

instance instFintype : Fintype BowtiePoset where
  elems := {.bot₀, .bot₁, .top₀, .top₁}
  complete x := by cases x <;> simp

end BowtiePoset

/-- Finite non-inductive intended-domain witness: the D-inverse constellation associated with the
four-element crown poset `BowtiePoset` does not have binary projection meets, showing that
`DInverseConstellation` and `OrderedGroupoid` strictly generalize `InductiveDInverseConstellation`
and `InverseSemigroup`. -/
theorem not_hasProjectionMeets_bowtie :
    ¬ (DInverseConstellation.ofPartialOrder BowtiePoset).HasProjectionMeets := by
  let 𝒬 := DInverseConstellation.ofPartialOrder BowtiePoset
  intro hM
  have hproj : ∀ x : BowtiePoset, x ∈ 𝒬.projections := fun x ↦ by
    change x ∈ (Constellation.ofPreorder BowtiePoset).projections; simp
  obtain ⟨m, _, hmt₀, hmt₁, hglb⟩ := hM .top₀ (hproj .top₀) .top₁ (hproj .top₁)
  have hm_t₀ := (Constellation.ofPreorder_natLE_iff BowtiePoset).mp hmt₀
  have hm_t₁ := (Constellation.ofPreorder_natLE_iff BowtiePoset).mp hmt₁
  have hb₀_m := (Constellation.ofPreorder_natLE_iff BowtiePoset).mp (hglb _ (hproj .bot₀)
    ((Constellation.ofPreorder_natLE_iff BowtiePoset).mpr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
    ((Constellation.ofPreorder_natLE_iff BowtiePoset).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)))
  have hb₁_m := (Constellation.ofPreorder_natLE_iff BowtiePoset).mp (hglb _ (hproj .bot₁)
    ((Constellation.ofPreorder_natLE_iff BowtiePoset).mpr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))
    ((Constellation.ofPreorder_natLE_iff BowtiePoset).mpr (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)))
  cases m <;> simp_all [BowtiePoset.le_iff, BowtiePoset.Rel]

/-- Corollary: the ordered groupoid derived from `DInverseConstellation.ofPartialOrder BowtiePoset`
is not an inductive groupoid. -/
theorem not_isInductiveGroupoid_bowtie :
    ¬ @CategoryTheory.PartialGroupoid.IsInductiveGroupoid BowtiePoset
        (ObjFreeGroupoid.equivPartialGroupoid
          (DInverseConstellation.ofPartialOrder BowtiePoset).toOrderedGroupoid.toObjFreeGroupoid)
        (DInverseConstellation.ofPartialOrder BowtiePoset).toOrderedGroupoid.toPartialOrder :=
  fun h ↦ not_hasProjectionMeets_bowtie
    ((DInverseConstellation.ofPartialOrder BowtiePoset).hasProjectionMeets_iff_isInductiveGroupoid
      |>.mpr h)

end InductiveRadiantsAndCategoryIso

end Papers.arxiv_2403_17282
