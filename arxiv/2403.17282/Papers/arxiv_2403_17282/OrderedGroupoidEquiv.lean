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

public import Papers.arxiv_2403_17282.DInverse
public import Papers.arxiv_2403_17282.RangeConstellation

/-!
# D-Inverse Constellations and Ordered Groupoids

Equivalence of D-inverse constellations with D-regular constellations with range and with ordered
groupoids under left-to-right composition (`x · y` means "first `x`, then `y`"), following Gould
and Stokes (`arXiv:2403.17282`, Section 4.2), formalized under standard Lean axioms:

1. **Range structure and cancellativity**: `DInverseConstellation.toConstellationWithRange` with
   `R(s) = s' · s = D(s')`, left cancellativity (`isLeftCancellative_toConstellationWithRange`),
   and object-free groupoid characterization (`exists_objFreeGroupoid_iff`).
2. **Strong right cancellativity**: `isStronglyRightCancellative_iff_isRightCancellative_and` and
   `DInverseConstellation.isStronglyRightCancellative_toConstellationWithRange`.
3. **D-regular constellations with range**: `ConstellationWithRange.isDInverse_iff_isDRegular` and
   `ConstellationWithRange.toDInverseConstellationOfIsDRegular` with `R(s) = D(s')`.
4. **Category isomorphism with ordered groupoids**: `DInverseConstellation.toOrderedGroupoid`,
   `OrderedGroupoid.toDInverseConstellation`, `isRangeRadiant_iff_isRadiant`, and the strict
   `CategoryTheory.Cat` isomorphism `dInvConstellationIsoOrderedGroupoidCat`.

## Main declarations
`DInverseConstellation.toConstellationWithRange`,
`DInverseConstellation.isLeftCancellative_toConstellationWithRange`,
`DInverseConstellation.exists_objFreeGroupoid_iff`,
`DInverseConstellation.isStronglyRightCancellative_toConstellationWithRange`,
`ConstellationWithRange.toDInverseConstellationOfIsDRegular`,
`ConstellationWithRange.isDInverse_iff_isDRegular`, `DInverseConstellation.toOrderedGroupoid`,
`OrderedGroupoid.toDInverseConstellation`, `dInvConstellationIsoOrderedGroupoidCat`.

## Source correspondence
`invconst_resub.tex`, Section 4.2 (`\label{isopro}`, and `\label{invcorresp}`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17282

open scoped CategoryTheory
universe u v w

private lemma mul_congr {Q : Type u} {𝒬 : Constellation Q} {a₁ a₂ b₁ b₂ : Q}
    (h₁ : 𝒬.Comp a₁ b₁) (h₂ : 𝒬.Comp a₂ b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    𝒬.mul a₁ b₁ h₁ = 𝒬.mul a₂ b₂ h₂ := by subst ha; subst hb; rfl

/-! ### 1. Range Structure, Cancellativity, and Groupoid Reducts on D-Inverse Constellations -/

namespace DInverseConstellation
section RangeAndCancellativity
variable {Q : Type u} (𝒬 : DInverseConstellation Q)

/-- Canonical `ConstellationWithPreRange` on a D-inverse constellation `𝒬` with
`ran s = D(s') = s' · s`. -/
noncomputable def toConstellationWithPreRange : ConstellationWithPreRange Q :=
  ConstellationWithPreRange.ofNormalRan 𝒬.toConstellation 𝒬.isNormal (fun s ↦ 𝒬.dom (𝒬.inv s))
    (fun s ↦ 𝒬.dom_mem_projections (𝒬.inv s)) (fun s ↦ 𝒬.comp_self_dom_inv s)
    (fun {s f} hf hsf ↦ by
      have hc : 𝒬.Comp (𝒬.mul (𝒬.inv s) s (𝒬.comp_inv_self s)) f :=
        𝒬.comp_mul_left (𝒬.comp_inv_self s) hsf
      rw [𝒬.mul_inv_self s] at hc
      exact (𝒬.natLE_projections_iff_comp (𝒬.dom_mem_projections (𝒬.inv s)) hf).mpr hc)

/-- Every D-inverse constellation `𝒬` forms a constellation with range in which
`R(s) = D(s') = s' · s`. -/
noncomputable def toConstellationWithRange : ConstellationWithRange Q where
  toConstellationWithPreRange := 𝒬.toConstellationWithPreRange
  ran_mul_eq := fun {s t} hst ↦ by
    let R₀ := 𝒬.toConstellationWithPreRange
    have hrt : 𝒬.Comp (R₀.ran s) t := R₀.comp_iff_comp_ran_left.mp hst
    have hle₁ : 𝒬.NatLE (R₀.ran (𝒬.mul s t hst)) (R₀.ran (𝒬.mul (R₀.ran s) t hrt)) := by
      have heq : 𝒬.mul s t hst =
          𝒬.mul s (𝒬.mul (R₀.ran s) t hrt) (𝒬.comp_mul_right (R₀.comp_self_ran s) hrt) := by
        rw [𝒬.mul_assoc (R₀.comp_self_ran s) hrt]
        exact mul_congr hst _ (R₀.mul_self_ran s).symm rfl
      change 𝒬.NatLE (R₀.ran (𝒬.mul s t hst)) (R₀.ran (𝒬.mul (R₀.ran s) t hrt))
      rw [heq]; exact R₀.natLE_ran_mul (𝒬.comp_mul_right (R₀.comp_self_ran s) hrt)
    have hle₂ : 𝒬.NatLE (R₀.ran (𝒬.mul (R₀.ran s) t hrt)) (R₀.ran (𝒬.mul s t hst)) := by
      have heq : 𝒬.mul (R₀.ran s) t hrt =
          𝒬.mul (𝒬.inv s) (𝒬.mul s t hst) (𝒬.comp_mul_right (𝒬.comp_inv_self s) hst) := by
        rw [𝒬.mul_assoc (𝒬.comp_inv_self s) hst]
        exact mul_congr hrt _ (𝒬.mul_inv_self s).symm rfl
      change 𝒬.NatLE (R₀.ran (𝒬.mul (R₀.ran s) t hrt)) (R₀.ran (𝒬.mul s t hst))
      rw [heq]; exact R₀.natLE_ran_mul (𝒬.comp_mul_right (𝒬.comp_inv_self s) hst)
    exact 𝒬.natLE_antisymm 𝒬.isNormal hle₁ hle₂

@[simp, grind =] theorem toConstellationWithRange_toConstellation :
    𝒬.toConstellationWithRange.toConstellation = 𝒬.toConstellation := rfl
@[simp, grind =] theorem toConstellationWithRange_ran (s : Q) :
    𝒬.toConstellationWithRange.ran s = 𝒬.dom (𝒬.inv s) := rfl

/-- In a D-inverse constellation `𝒬`, the range satisfies $R(s) = s' \cdot s$. -/
theorem toConstellationWithRange_ran_eq_mul_inv_self (s : Q)
    (h : 𝒬.Comp (𝒬.inv s) s := 𝒬.comp_inv_self s) :
    𝒬.toConstellationWithRange.ran s = 𝒬.mul (𝒬.inv s) s h := (𝒬.mul_inv_self s h).symm

@[grind =] theorem toConstellationWithRange_ran_inv (s : Q) :
    𝒬.toConstellationWithRange.ran (𝒬.inv s) = 𝒬.dom s := by simp

/-- Every D-inverse constellation is left cancellative when viewed as a constellation with
range. -/
theorem isLeftCancellative_toConstellationWithRange :
    𝒬.toConstellationWithRange.IsLeftCancellative := by
  rw [ConstellationWithRange.isLeftCancellative_iff]
  intro a b c h₁ h₂ heq
  have hr₁ := 𝒬.toConstellationWithRange.comp_iff_comp_ran_left.mp h₁
  have hr₂ := 𝒬.toConstellationWithRange.comp_iff_comp_ran_left.mp h₂
  have hrb : 𝒬.mul (𝒬.toConstellationWithRange.ran a) b hr₁ =
      𝒬.mul (𝒬.inv a) (𝒬.mul a b h₁) (𝒬.comp_mul_right (𝒬.comp_inv_self a) h₁) := by
    rw [𝒬.mul_assoc (𝒬.comp_inv_self a) h₁]
    exact mul_congr hr₁ _ (𝒬.toConstellationWithRange_ran_eq_mul_inv_self a) rfl
  have hrc : 𝒬.mul (𝒬.toConstellationWithRange.ran a) c hr₂ =
      𝒬.mul (𝒬.inv a) (𝒬.mul a c h₂) (𝒬.comp_mul_right (𝒬.comp_inv_self a) h₂) := by
    rw [𝒬.mul_assoc (𝒬.comp_inv_self a) h₂]
    exact mul_congr hr₂ _ (𝒬.toConstellationWithRange_ran_eq_mul_inv_self a) rfl
  exact hrb.trans ((mul_congr _ _ rfl heq).trans hrc.symm)

/-- Promote an object-free category `𝒞` whose constellation reduct equals `𝒬.toConstellation` to an
object-free groupoid with inversion `𝒬.inv`. -/
def toObjFreeGroupoidOfCategory (𝒞 : ObjFreeCategory Q)
    (h𝒞 : 𝒞.toConstellation = 𝒬.toConstellation) : ObjFreeGroupoid Q where
  toObjFreeCategory := 𝒞
  inv := 𝒬.inv
  comp?_self_inv := fun s ↦ by
    have hmul : 𝒞.comp? s (𝒬.inv s) = 𝒬.mul? s (𝒬.inv s) :=
      congrFun (congrFun (congrArg Constellation.mul? h𝒞) s) (𝒬.inv s)
    rw [hmul, 𝒬.mul?_self_inv s, show 𝒬.dom s = 𝒞.dom s by rw [← h𝒞, 𝒞.toConstellation_dom]]
  comp?_inv_self := fun s ↦ by
    have hmul : 𝒞.comp? (𝒬.inv s) s = 𝒬.mul? (𝒬.inv s) s :=
      congrFun (congrFun (congrArg Constellation.mul? h𝒞) (𝒬.inv s)) s
    have hdom_mem : 𝒬.dom (𝒬.inv s) ∈ 𝒞.toConstellation.projections :=
      h𝒞.symm ▸ 𝒬.dom_mem_projections (𝒬.inv s)
    have hcomp : 𝒞.toConstellation.Comp s (𝒬.dom (𝒬.inv s)) :=
      h𝒞.symm ▸ 𝒬.comp_self_dom_inv s
    rw [hmul, 𝒬.mul?_inv_self s, Constellation.ran_eq_of_toConstellation hdom_mem hcomp]

@[simp, grind =] theorem toObjFreeGroupoidOfCategory_toObjFreeCategory (𝒞 : ObjFreeCategory Q)
    (h𝒞 : 𝒞.toConstellation = 𝒬.toConstellation) :
    (𝒬.toObjFreeGroupoidOfCategory 𝒞 h𝒞).toObjFreeCategory = 𝒞 := rfl
@[simp, grind =] theorem toObjFreeGroupoidOfCategory_toDInverseConstellation (𝒞 : ObjFreeCategory Q)
    (h𝒞 : 𝒞.toConstellation = 𝒬.toConstellation) :
    (𝒬.toObjFreeGroupoidOfCategory 𝒞 h𝒞).toDInverseConstellation = 𝒬 := ext_toConstellation h𝒞

/-- A D-inverse constellation `𝒬` arises from an object-free groupoid if and only if its underlying
constellation arises from an object-free category. -/
theorem exists_objFreeGroupoid_iff :
    (∃ 𝒢 : ObjFreeGroupoid Q, 𝒢.toDInverseConstellation = 𝒬) ↔
      ∃ 𝒞 : ObjFreeCategory Q, 𝒞.toConstellation = 𝒬.toConstellation :=
  ⟨fun ⟨𝒢, h𝒢⟩ ↦ ⟨𝒢.toObjFreeCategory, congrArg DInverseConstellation.toConstellation h𝒢⟩,
    fun ⟨𝒞, h𝒞⟩ ↦ ⟨𝒬.toObjFreeGroupoidOfCategory 𝒞 h𝒞,
      𝒬.toObjFreeGroupoidOfCategory_toDInverseConstellation 𝒞 h𝒞⟩⟩

end RangeAndCancellativity
end DInverseConstellation

@[simp, grind =] theorem ObjFreeGroupoid.toDInverseConstellation_toConstellationWithRange
    {Q : Type u} (𝒢 : ObjFreeGroupoid Q) :
    𝒢.toDInverseConstellation.toConstellationWithRange =
      𝒢.toObjFreeCategory.toConstellationWithRange := ConstellationWithRange.ext_mul? rfl

/-! ### 2. Strong Right Cancellativity of D-Inverse Constellations -/

/-- Bridge expressing `ConstellationWithRange.IsStronglyRightCancellative` in terms of
`Constellation.IsRightCancellative` and range injectivity on left projection multiples. -/
theorem ConstellationWithRange.isStronglyRightCancellative_iff_isRightCancellative_and
    {Q : Type u} (𝒬 : ConstellationWithRange Q) :
    𝒬.IsStronglyRightCancellative ↔
      𝒬.toConstellation.IsRightCancellative ∧
        ∀ ⦃e f s : Q⦄, e ∈ 𝒬.projections → f ∈ 𝒬.projections → (hes : 𝒬.Comp e s) →
          (hfs : 𝒬.Comp f s) → 𝒬.ran (𝒬.mul e s hes) = 𝒬.ran (𝒬.mul f s hfs) → e = f := by
  rw [𝒬.isStronglyRightCancellative_iff, 𝒬.toConstellation.isRightCancellative_iff]

namespace DInverseConstellation

private lemma mul?_ran_mul_proj_inv {Q : Type u} (𝒬 : DInverseConstellation Q) {g s : Q}
    (hg : g ∈ 𝒬.projections) (hgs : 𝒬.Comp g s) :
    𝒬.mul? (𝒬.toConstellationWithRange.ran (𝒬.mul g s hgs)) (𝒬.inv s) =
      some (𝒬.inv (𝒬.mul g s hgs)) := by
  let u := 𝒬.mul g s hgs
  have hu_inv_s : 𝒬.mul? u (𝒬.inv s) = some g := by
    have hc : 𝒬.Comp u (𝒬.inv s) := 𝒬.comp_mul_left hgs (𝒬.comp_self_inv s)
    rw [𝒬.mul?_eq_some hc, ← 𝒬.mul_assoc hgs (𝒬.comp_self_inv s)]
    have hgd : 𝒬.Comp g (𝒬.dom s) := 𝒬.comp_iff_comp_dom.mp hgs
    exact congrArg some ((mul_congr _ hgd rfl (𝒬.mul_self_inv s)).trans (𝒬.mul_dom_right hgd))
  have hu'_g : 𝒬.mul? (𝒬.inv u) g = some (𝒬.inv u) := by
    have ha := 𝒬.comp_assoc (𝒬.comp_inv_self u) (𝒬.comp_iff_isSome.mpr (by rw [hu_inv_s]; rfl))
    rw [hu_inv_s, Option.bind_some] at ha; exact 𝒬.mul?_right_of_mem_projections hg ha
  have hr : (𝒬.mul? u (𝒬.inv s)).bind (𝒬.mul? (𝒬.inv u) ·) = some (𝒬.inv u) := by
    rw [hu_inv_s, Option.bind_some, hu'_g]
  have hl := 𝒬.mul?_assoc_of_right hr
  rwa [𝒬.mul?_inv_self u, Option.bind_some, ← 𝒬.toConstellationWithRange_ran u] at hl

/-- When viewed as a constellation with range, every D-inverse constellation `𝒬` is strongly right
cancellative. -/
theorem isStronglyRightCancellative_toConstellationWithRange {Q : Type u}
    (𝒬 : DInverseConstellation Q) :
    𝒬.toConstellationWithRange.IsStronglyRightCancellative := by
  rw [𝒬.toConstellationWithRange.isStronglyRightCancellative_iff_isRightCancellative_and]
  refine ⟨𝒬.isRightCancellative, fun e f s he hf hes hfs hran ↦ ?_⟩
  have h₁ := 𝒬.mul?_ran_mul_proj_inv he hes; have h₂ := 𝒬.mul?_ran_mul_proj_inv hf hfs
  have hran' : 𝒬.toConstellationWithRange.ran (𝒬.mul e s hes) =
      𝒬.toConstellationWithRange.ran (𝒬.mul f s hfs) := hran
  rw [hran'] at h₁
  have hinv_eq := Option.some.inj (h₁.symm.trans h₂)
  exact 𝒬.isRightCancellative hes hfs (by simpa only [𝒬.inv_inv] using congrArg 𝒬.inv hinv_eq)

end DInverseConstellation

/-! ### 3. Characterization of D-Regular Constellations with Range -/

namespace ConstellationWithRange
section DRegularCharacterization
variable {Q : Type u} (𝒬 : ConstellationWithRange Q)

/-- Every D-regular constellation with range is a D-inverse constellation. -/
theorem isDInverse_of_isDRegular (hD : 𝒬.IsDRegular) : 𝒬.IsDInverse := by
  rw [𝒬.isDInverse_iff_forall_exists_and_isNormal]
  refine ⟨fun s ↦ ?_, 𝒬.isNormal⟩
  obtain ⟨t, hst_eq⟩ := hD s
  have hst : 𝒬.Comp s t := 𝒬.comp_iff_isSome.mpr (by rw [hst_eq]; rfl)
  have hst_val : 𝒬.mul s t hst = 𝒬.dom s := 𝒬.mul_eq_of_mul?_eq_some hst_eq hst
  have hrt : 𝒬.Comp (𝒬.ran s) t := 𝒬.comp_iff_comp_ran_left.mp hst
  let t' := 𝒬.mul (𝒬.ran s) t hrt
  obtain ⟨u, htu_eq⟩ := hD t
  have htu : 𝒬.Comp t u := 𝒬.comp_iff_isSome.mpr (by rw [htu_eq]; rfl)
  have hs_tu : 𝒬.mul? s (𝒬.mul t u htu) = some s := by
    rw [𝒬.mul_eq_of_mul?_eq_some htu_eq htu]; exact 𝒬.mul?_dom_right (𝒬.comp_iff_comp_dom.mp hst)
  have hdsu : 𝒬.mul? (𝒬.dom s) u = some s := by
    have hr : (𝒬.mul? t u).bind (𝒬.mul? s ·) = some s := by
      rw [𝒬.mul?_eq_some htu, Option.bind_some, hs_tu]
    have hl := 𝒬.mul?_assoc_of_right hr; rwa [hst_eq, Option.bind_some] at hl
  have ht's : 𝒬.Comp t' s := by
    have hran_st_s := 𝒬.comp_iff_comp_ran_left.mp (hst_val.symm ▸ 𝒬.comp_dom_self s)
    rw [𝒬.ran_mul_eq hst] at hran_st_s; exact 𝒬.comp_iff_comp_ran_left.mpr hran_st_s
  have ht'u_lhs : 𝒬.mul? t' u = some (𝒬.mul t' s ht's) := by
    have hr : (𝒬.mul? (𝒬.dom s) u).bind (𝒬.mul? t' ·) = some (𝒬.mul t' s ht's) := by
      rw [hdsu, Option.bind_some, 𝒬.mul?_eq_some ht's]
    have hl := 𝒬.mul?_assoc_of_right hr
    have ht'd := 𝒬.comp_left_of_bind_right (by rw [hdsu, Option.bind_some]; exact ht's)
    rwa [𝒬.mul?_dom_right ht'd, Option.bind_some] at hl
  have ht'u_rhs : 𝒬.mul? t' u = some (𝒬.ran s) := by
    rw [𝒬.mul?_eq_some (𝒬.comp_mul_left hrt htu), ← 𝒬.mul_assoc hrt htu]
    have hrdt : 𝒬.Comp (𝒬.ran s) (𝒬.dom t) := 𝒬.comp_iff_comp_dom.mp hrt
    exact congrArg some
      ((mul_congr _ hrdt rfl (𝒬.mul_eq_of_mul?_eq_some htu_eq htu)).trans (𝒬.mul_dom_right hrdt))
  have ht's_eq_ran : 𝒬.mul? t' s = some (𝒬.ran s) := by
    rw [𝒬.mul?_eq_some ht's, Option.some.inj (ht'u_lhs.symm.trans ht'u_rhs)]
  have hdom_t' : 𝒬.dom t' = 𝒬.ran s := by
    rw [← 𝒬.dom_mul ht's, 𝒬.mul_eq_of_mul?_eq_some ht's_eq_ran ht's, 𝒬.dom_ran]
  have hst'_eq : 𝒬.mul? s t' = some (𝒬.dom s) := by
    rw [𝒬.mul?_eq_some (𝒬.comp_mul_right (𝒬.comp_self_ran s) hrt),
      𝒬.mul_assoc (𝒬.comp_self_ran s) hrt]
    exact congrArg some ((mul_congr _ hst (𝒬.mul_self_ran s) rfl).trans hst_val)
  exact ⟨t', hst'_eq, hdom_t' ▸ ht's_eq_ran⟩

/-- For a constellation with range `𝒬`, being D-inverse is equivalent to being D-regular. -/
theorem isDInverse_iff_isDRegular : 𝒬.IsDInverse ↔ 𝒬.IsDRegular :=
  ⟨Constellation.IsDInverse.isDRegular, 𝒬.isDInverse_of_isDRegular⟩

/-- Promote a D-regular constellation with range `𝒬` to a bundled `DInverseConstellation`. -/
noncomputable def toDInverseConstellationOfIsDRegular (hD : 𝒬.IsDRegular) :
    DInverseConstellation Q := (𝒬.isDInverse_of_isDRegular hD).toDInverseConstellation

@[simp, grind =] theorem toDInverseConstellationOfIsDRegular_toConstellation (hD : 𝒬.IsDRegular) :
    (𝒬.toDInverseConstellationOfIsDRegular hD).toConstellation = 𝒬.toConstellation := rfl

/-- Converting a D-regular constellation with range `𝒬` to a `DInverseConstellation` and back
recovers `𝒬` strictly. -/
@[simp, grind =] theorem toConstellationWithRange_toDInverseConstellationOfIsDRegular
    (hD : 𝒬.IsDRegular) :
    (𝒬.toDInverseConstellationOfIsDRegular hD).toConstellationWithRange = 𝒬 :=
  ConstellationWithRange.ext_mul? rfl

/-- In a D-regular constellation with range `𝒬`, the range satisfies $R(s) = D(s')$ for all
`s : Q`. -/
theorem ran_eq_dom_inv_of_isDRegular (hD : 𝒬.IsDRegular) (s : Q) :
    𝒬.ran s = (𝒬.toDInverseConstellationOfIsDRegular hD).dom
      ((𝒬.toDInverseConstellationOfIsDRegular hD).inv s) :=
  congrArg (fun ℛ ↦ ℛ.ran s)
    (𝒬.toConstellationWithRange_toDInverseConstellationOfIsDRegular hD).symm

end DRegularCharacterization
end ConstellationWithRange

@[simp, grind =]
theorem DInverseConstellation.toDInverseConstellationOfIsDRegular_toConstellationWithRange
    {Q : Type u} (𝒬 : DInverseConstellation Q) :
    𝒬.toConstellationWithRange.toDInverseConstellationOfIsDRegular 𝒬.isDRegular = 𝒬 :=
  DInverseConstellation.ext_mul? rfl

/-! ### 4. Equivalence of Categories: D-Inverse Constellations and Ordered Groupoids -/

namespace DInverseConstellation
section ToOrderedGroupoid
variable {Q : Type u} (𝒬 : DInverseConstellation Q)

/-- Derived ordered groupoid ${\bf C}(\mathcal{Q})$ associated with a D-inverse constellation `𝒬`,
where `s ∘ t = s · t` iff `D(s') = D(t)`, inversion is `𝒬.inv`, and `≤` is `𝒬.NatLE`. -/
noncomputable def toOrderedGroupoid : OrderedGroupoid Q where
  toObjFreeCategory := 𝒬.toConstellationWithRange.toOrderedCatWithRestrictions.toObjFreeCategory
  inv := 𝒬.inv
  comp?_self_inv := fun s ↦ by
    let 𝒞 := 𝒬.toConstellationWithRange.toOrderedCatWithRestrictions
    have hc : 𝒞.Comp s (𝒬.inv s) :=
      𝒬.toConstellationWithRange.toOrderedCatWithRestrictions_comp_iff.mpr rfl
    rw [𝒞.comp?_eq_some hc, 𝒬.toConstellationWithRange.toOrderedCatWithRestrictions_dom,
      𝒬.toConstellationWithRange.toOrderedCatWithRestrictions_comp_eq_mul hc (𝒬.comp_self_inv s)]
    exact congrArg some (𝒬.mul_self_inv s)
  comp?_inv_self := fun s ↦ by
    let 𝒞 := 𝒬.toConstellationWithRange.toOrderedCatWithRestrictions
    have hc : 𝒞.Comp (𝒬.inv s) s :=
      𝒬.toConstellationWithRange.toOrderedCatWithRestrictions_comp_iff.mpr
        (𝒬.toConstellationWithRange_ran_inv s)
    rw [𝒞.comp?_eq_some hc, 𝒬.toConstellationWithRange.toOrderedCatWithRestrictions_ran,
      𝒬.toConstellationWithRange.toOrderedCatWithRestrictions_comp_eq_mul hc (𝒬.comp_inv_self s),
      𝒬.toConstellationWithRange_ran]
    exact congrArg some (𝒬.mul_inv_self s)
  toPartialOrder := 𝒬.toConstellationWithRange.toOrderedCatWithRestrictions.toPartialOrder
  inv_mono := fun {_ _} h ↦ 𝒬.inv_natLE_inv h
  comp_mono := 𝒬.toConstellationWithRange.toOrderedCatWithRestrictions.comp_mono
  existsUnique_restrict :=
    𝒬.toConstellationWithRange.toOrderedCatWithRestrictions.existsUnique_restrict

/-- The ordered category with restrictions underlying `𝒬.toOrderedGroupoid` coincides with
`𝒬.toConstellationWithRange.toOrderedCatWithRestrictions`. -/
@[simp, grind =] theorem toOrderedGroupoid_toOrderedCatWithRestrictions :
    𝒬.toOrderedGroupoid.toOrderedCatWithRestrictions =
      𝒬.toConstellationWithRange.toOrderedCatWithRestrictions := rfl
@[simp, grind =] theorem toOrderedGroupoid_inv (s : Q) : 𝒬.toOrderedGroupoid.inv s = 𝒬.inv s := rfl
@[simp, grind =] theorem toOrderedGroupoid_dom (s : Q) : 𝒬.toOrderedGroupoid.dom s = 𝒬.dom s :=
  𝒬.toConstellationWithRange.toOrderedCatWithRestrictions_dom s
@[simp, grind =] theorem toOrderedGroupoid_ran (s : Q) :
    𝒬.toOrderedGroupoid.ran s = 𝒬.dom (𝒬.inv s) :=
  𝒬.toConstellationWithRange.toOrderedCatWithRestrictions_ran s
@[simp] theorem toOrderedGroupoid_le_iff {s t : Q} : 𝒬.toOrderedGroupoid.le s t ↔ 𝒬.NatLE s t :=
  Iff.rfl
@[simp, grind =] theorem toOrderedGroupoid_isIdentity_iff {e : Q} :
    𝒬.toOrderedGroupoid.IsIdentity e ↔ e ∈ 𝒬.projections :=
  𝒬.toConstellationWithRange.toOrderedCatWithRestrictions_isIdentity_iff
@[simp, grind =] theorem toOrderedGroupoid_comp_iff {s t : Q} :
    𝒬.toOrderedGroupoid.Comp s t ↔ 𝒬.dom (𝒬.inv s) = 𝒬.dom t :=
  𝒬.toConstellationWithRange.toOrderedCatWithRestrictions_comp_iff
theorem toOrderedGroupoid_comp_eq_mul {s t : Q} (h : 𝒬.toOrderedGroupoid.Comp s t)
    (hst : 𝒬.Comp s t := 𝒬.toConstellationWithRange.comp_of_ran_eq_dom
      (𝒬.toOrderedGroupoid_comp_iff.mp h)) :
    𝒬.toOrderedGroupoid.comp s t h = 𝒬.mul s t hst :=
  𝒬.toConstellationWithRange.toOrderedCatWithRestrictions_comp_eq_mul h hst

end ToOrderedGroupoid
end DInverseConstellation

namespace OrderedGroupoid
section ToDInverseConstellation
variable {Q : Type u} (𝒢 : OrderedGroupoid Q)

/-- Two ordered groupoids on `Q` with the same partial composition and partial order are equal. -/
theorem ext_comp?_le {𝒢₁ 𝒢₂ : OrderedGroupoid Q} (hc : 𝒢₁.comp? = 𝒢₂.comp?)
    (hle : ∀ x y : Q, 𝒢₁.le x y ↔ 𝒢₂.le x y) : 𝒢₁ = 𝒢₂ := by
  have hg := ObjFreeGroupoid.ext_comp? hc; have hp := PartialOrder.ext hle
  rcases 𝒢₁ with ⟨g₁, p₁, _, _, _⟩; rcases 𝒢₂ with ⟨g₂, p₂, _, _, _⟩
  dsimp only at hg hp; subst hg; subst hp; rfl

/-- Two ordered groupoids with the same underlying `OrderedCatWithRestrictions` are equal. -/
theorem ext_toOrderedCatWithRestrictions {𝒢₁ 𝒢₂ : OrderedGroupoid Q}
    (h : 𝒢₁.toOrderedCatWithRestrictions = 𝒢₂.toOrderedCatWithRestrictions) : 𝒢₁ = 𝒢₂ :=
  ext_comp?_le (congrArg (fun 𝒞 ↦ 𝒞.comp?) h)
    (fun x y ↦ by rw [show 𝒢₁.le = 𝒢₁.toOrderedCatWithRestrictions.le from rfl, h]; rfl)

private lemma toConstellationWithRange_mul?_eq_comp? {s t : Q} (h : 𝒢.Comp s t) :
    𝒢.toOrderedCatWithRestrictions.toConstellationWithRange.mul? s t = 𝒢.comp? s t := by
  let 𝒞 := 𝒢.toOrderedCatWithRestrictions; let ℛ := 𝒞.toConstellationWithRange
  have hrd : ℛ.ran s = ℛ.dom t := by
    rw [𝒞.toConstellationWithRange_ran, 𝒞.toConstellationWithRange_dom]
    exact 𝒢.comp_iff_ran_eq_dom.mp h
  have hcR := ℛ.toOrderedCatWithRestrictions_comp_iff.mpr hrd
  have hcomp_eq : ℛ.toOrderedCatWithRestrictions.comp? s t = 𝒢.comp? s t :=
    congrFun (congrFun (congrArg (fun X ↦ X.comp?) 𝒞.toOrderedCat_toConstellationWithRange) s) t
  rw [← hcomp_eq, ℛ.toOrderedCatWithRestrictions.comp?_eq_some hcR,
    ℛ.toOrderedCatWithRestrictions_comp_eq_mul hcR (ℛ.comp_of_ran_eq_dom hrd), ← ℛ.mul?_eq_some]

/-- D-inverse constellation ${\bf Q}(\mathcal{G})$ associated with an ordered groupoid `𝒢`, via
`𝒢.toOrderedCatWithRestrictions.toConstellationWithRange` with `inv = 𝒢.inv`. -/
noncomputable def toDInverseConstellation : DInverseConstellation Q where
  toConstellation := 𝒢.toOrderedCatWithRestrictions.toConstellationWithRange.toConstellation
  inv := 𝒢.inv
  mul?_self_inv := fun s ↦ by
    rw [𝒢.toConstellationWithRange_mul?_eq_comp? (𝒢.comp_self_inv s), 𝒢.comp?_self_inv s,
      𝒢.toOrderedCatWithRestrictions.toConstellationWithRange_dom]; rfl
  mul?_inv_self := fun s ↦ by
    rw [𝒢.toConstellationWithRange_mul?_eq_comp? (𝒢.comp_inv_self s), 𝒢.comp?_inv_self s,
      𝒢.toOrderedCatWithRestrictions.toConstellationWithRange_dom]
    exact congrArg some (𝒢.dom_inv s).symm
  inv_unique := fun {s t} hst ↦ by
    let ℛ := 𝒢.toOrderedCatWithRestrictions.toConstellationWithRange
    refine ℛ.forall_unique_isDInverseOf_iff_isNormal.mpr ℛ.isNormal s t (𝒢.inv s) hst ⟨?_, ?_⟩
    · rw [𝒢.toConstellationWithRange_mul?_eq_comp? (𝒢.comp_self_inv s), 𝒢.comp?_self_inv s,
        𝒢.toOrderedCatWithRestrictions.toConstellationWithRange_dom]; rfl
    · rw [𝒢.toConstellationWithRange_mul?_eq_comp? (𝒢.comp_inv_self s), 𝒢.comp?_inv_self s,
        𝒢.toOrderedCatWithRestrictions.toConstellationWithRange_dom]
      exact congrArg some (𝒢.dom_inv s).symm

@[simp, grind =] theorem toDInverseConstellation_toConstellation :
    𝒢.toDInverseConstellation.toConstellation =
      𝒢.toOrderedCatWithRestrictions.toConstellationWithRange.toConstellation := rfl
@[simp, grind =] theorem toDInverseConstellation_inv (s : Q) :
    𝒢.toDInverseConstellation.inv s = 𝒢.inv s := rfl

/-- The constellation with range associated with `𝒢.toDInverseConstellation` coincides with
`𝒢.toOrderedCatWithRestrictions.toConstellationWithRange`. -/
@[simp, grind =] theorem toDInverseConstellation_toConstellationWithRange :
    𝒢.toDInverseConstellation.toConstellationWithRange =
      𝒢.toOrderedCatWithRestrictions.toConstellationWithRange :=
  ConstellationWithRange.ext_mul? rfl

/-- Round-trip identity ${\bf C}({\bf Q}(\mathcal{G})) = \mathcal{G}$ for ordered groupoids. -/
@[simp, grind =] theorem toOrderedGroupoid_toDInverseConstellation :
    𝒢.toDInverseConstellation.toOrderedGroupoid = 𝒢 := by
  apply ext_toOrderedCatWithRestrictions
  rw [DInverseConstellation.toOrderedGroupoid_toOrderedCatWithRestrictions,
    𝒢.toDInverseConstellation_toConstellationWithRange,
    𝒢.toOrderedCatWithRestrictions.toOrderedCat_toConstellationWithRange]

end ToDInverseConstellation
end OrderedGroupoid

/-- Round-trip identity ${\bf Q}({\bf C}(\mathcal{Q})) = \mathcal{Q}$ for D-inverse
constellations. -/
@[simp, grind =] theorem DInverseConstellation.toDInverseConstellation_toOrderedGroupoid
    {Q : Type u} (𝒬 : DInverseConstellation Q) :
    𝒬.toOrderedGroupoid.toDInverseConstellation = 𝒬 := by
  apply DInverseConstellation.ext_toConstellation
  rw [OrderedGroupoid.toDInverseConstellation_toConstellation,
    𝒬.toOrderedGroupoid_toOrderedCatWithRestrictions,
    𝒬.toConstellationWithRange.toConstellationWithRange_toOrderedCat,
    𝒬.toConstellationWithRange_toConstellation]

section OrderedGroupoidCategoryIsomorphism

/-- Every radiant between D-inverse constellations automatically preserves `ran`, so range radiants
coincide with plain radiants. -/
theorem DInverseConstellation.isRangeRadiant_iff_isRadiant {P : Type u} {Q : Type v}
    (𝒬₁ : DInverseConstellation P) (𝒬₂ : DInverseConstellation Q) {ρ : P → Q} :
    IsRangeRadiant 𝒬₁.toConstellationWithRange 𝒬₂.toConstellationWithRange ρ ↔
      IsRadiant 𝒬₁.toConstellation 𝒬₂.toConstellation ρ := by
  rw [isRangeRadiant_iff]
  refine ⟨And.left, fun hρ ↦ ⟨hρ, fun s ↦ ?_⟩⟩
  rw [𝒬₁.toConstellationWithRange_ran, 𝒬₂.toConstellationWithRange_ran,
    ← 𝒬₁.map_inv_of_isRadiant 𝒬₂ hρ s, hρ.map_dom]

/-- A map between D-inverse constellations is a radiant if and only if it is an order-preserving
functor between their derived ordered groupoids. -/
theorem DInverseConstellation.isRadiant_iff_isOrdCatFunctor {P : Type u} {Q : Type v}
    (𝒬₁ : DInverseConstellation P) (𝒬₂ : DInverseConstellation Q) {ρ : P → Q} :
    IsRadiant 𝒬₁.toConstellation 𝒬₂.toConstellation ρ ↔
      IsOrdCatFunctor 𝒬₁.toOrderedGroupoid.toOrderedCatWithRestrictions
        𝒬₂.toOrderedGroupoid.toOrderedCatWithRestrictions ρ := by
  rw [← 𝒬₁.isRangeRadiant_iff_isRadiant 𝒬₂, isRangeRadiant_iff_isOrdCatFunctor,
    𝒬₁.toOrderedGroupoid_toOrderedCatWithRestrictions,
    𝒬₂.toOrderedGroupoid_toOrderedCatWithRestrictions]

/-- Dual morphism correspondence: a map between ordered groupoids is an order-preserving functor if
and only if it is a radiant between their associated D-inverse constellations. -/
theorem OrderedGroupoid.isOrdCatFunctor_iff_isRadiant {P : Type u} {Q : Type v}
    (𝒢₁ : OrderedGroupoid P) (𝒢₂ : OrderedGroupoid Q) {ρ : P → Q} :
    IsOrdCatFunctor 𝒢₁.toOrderedCatWithRestrictions 𝒢₂.toOrderedCatWithRestrictions ρ ↔
      IsRadiant 𝒢₁.toDInverseConstellation.toConstellation
        𝒢₂.toDInverseConstellation.toConstellation ρ := by
  rw [isOrdCatFunctor_iff_isRangeRadiant,
    ← 𝒢₁.toDInverseConstellation_toConstellationWithRange,
    ← 𝒢₂.toDInverseConstellation_toConstellationWithRange,
    DInverseConstellation.isRangeRadiant_iff_isRadiant]

/-- Bundled object of the category of D-inverse constellations in universe `u`. -/
@[ext] structure DInvConstellationObj : Type (u + 1) where
  /-- Underlying carrier type. -/ carrier : Type u
  /-- D-inverse constellation structure on `carrier`. -/ str : DInverseConstellation carrier

/-- Category instance on `DInvConstellationObj.{u}` with morphisms `Radiant`. -/
instance instCategoryDInvConstellationObj :
    CategoryTheory.Category.{u} DInvConstellationObj.{u} where
  Hom X Y := Radiant X.str.toConstellation Y.str.toConstellation
  id X := Radiant.id X.str.toConstellation; comp f g := g.comp f
  id_comp _ := Radiant.ext rfl; comp_id _ := Radiant.ext rfl; assoc _ _ _ := Radiant.ext rfl

/-- Bundled object of the category of ordered groupoids in universe `u`. -/
@[ext] structure OrderedGroupoidObj : Type (u + 1) where
  /-- Underlying carrier type. -/ carrier : Type u
  /-- Ordered groupoid structure on `carrier`. -/ str : OrderedGroupoid carrier

/-- Category instance on `OrderedGroupoidObj.{u}` with morphisms `OrdCatFunctor`. -/
instance instCategoryOrderedGroupoidObj :
    CategoryTheory.Category.{u} OrderedGroupoidObj.{u} where
  Hom X Y := OrdCatFunctor X.str.toOrderedCatWithRestrictions Y.str.toOrderedCatWithRestrictions
  id X := OrdCatFunctor.id X.str.toOrderedCatWithRestrictions; comp f g := g.comp f
  id_comp _ := OrdCatFunctor.ext rfl; comp_id _ := OrdCatFunctor.ext rfl
  assoc _ _ _ := OrdCatFunctor.ext rfl

/-- Full and faithful inclusion functor from D-inverse constellations into constellations with
range. -/
noncomputable def dInvToRangeConstFunctor :
    DInvConstellationObj.{u} ⥤ RangeConstellationObj.{u} where
  obj X := ⟨X.carrier, X.str.toConstellationWithRange⟩
  map {X Y} f := ⟨f.toFun, (X.str.isRangeRadiant_iff_isRadiant Y.str).mpr f.isRadiant⟩
  map_id _ := RangeRadiant.ext rfl; map_comp _ _ := RangeRadiant.ext rfl

/-- Full and faithful inclusion functor from ordered groupoids into ordered categories with
restrictions. -/
def ordGroupoidToOrdCatFunctor : OrderedGroupoidObj.{u} ⥤ OrdCatWithRestrObj.{u} where
  obj X := ⟨X.carrier, X.str.toOrderedCatWithRestrictions⟩; map f := f
  map_id _ := OrdCatFunctor.ext rfl; map_comp _ _ := OrdCatFunctor.ext rfl

/-- Functor ${\bf C}$ from D-inverse constellations to ordered groupoids. -/
noncomputable def dInvToOrdGroupoidFunctor :
    DInvConstellationObj.{u} ⥤ OrderedGroupoidObj.{u} where
  obj X := ⟨X.carrier, X.str.toOrderedGroupoid⟩
  map {X Y} f := ⟨f.toFun, (X.str.isRadiant_iff_isOrdCatFunctor Y.str).mp f.isRadiant⟩
  map_id _ := OrdCatFunctor.ext rfl; map_comp _ _ := OrdCatFunctor.ext rfl

/-- Functor ${\bf Q}$ from ordered groupoids to D-inverse constellations. -/
noncomputable def ordGroupoidToDInvFunctor :
    OrderedGroupoidObj.{u} ⥤ DInvConstellationObj.{u} where
  obj X := ⟨X.carrier, X.str.toDInverseConstellation⟩
  map {X Y} f := ⟨f.toFun, (X.str.isOrdCatFunctor_iff_isRadiant Y.str).mp f.isOrdCatFunctor⟩
  map_id _ := Radiant.ext rfl; map_comp _ _ := Radiant.ext rfl

private lemma radiant_heq {P : Type u} {Q : Type v} {𝒬₁ 𝒬₂ : Constellation P}
    {ℛ₁ ℛ₂ : Constellation Q} (h𝒬 : 𝒬₁ = 𝒬₂) (hℛ : ℛ₁ = ℛ₂)
    (f : Radiant 𝒬₁ ℛ₁) (g : Radiant 𝒬₂ ℛ₂) (hfg : f.toFun = g.toFun) : f ≍ g := by
  subst h𝒬; subst hℛ; exact heq_of_eq (Radiant.ext hfg)
private lemma ordCatFunctor_heq' {C : Type u} {D : Type v}
    {𝒞₁ 𝒞₂ : OrderedCatWithRestrictions C} {𝒟₁ 𝒟₂ : OrderedCatWithRestrictions D}
    (h𝒞 : 𝒞₁ = 𝒞₂) (h𝒟 : 𝒟₁ = 𝒟₂) (f : OrdCatFunctor 𝒞₁ 𝒟₁) (g : OrdCatFunctor 𝒞₂ 𝒟₂)
    (hfg : f.toFun = g.toFun) : f ≍ g := by
  subst h𝒞; subst h𝒟; exact heq_of_eq (OrdCatFunctor.ext hfg)
private lemma rangeRadiant_heq' {P : Type u} {Q : Type v}
    {𝒬₁ 𝒬₂ : ConstellationWithRange P} {ℛ₁ ℛ₂ : ConstellationWithRange Q}
    (h𝒬 : 𝒬₁ = 𝒬₂) (hℛ : ℛ₁ = ℛ₂) (f : RangeRadiant 𝒬₁ ℛ₁) (g : RangeRadiant 𝒬₂ ℛ₂)
    (hfg : f.toFun = g.toFun) : f ≍ g := by
  subst h𝒬; subst hℛ; exact heq_of_eq (RangeRadiant.ext hfg)

/-- Compatibility of `dInvToOrdGroupoidFunctor` with `rangeConstToOrdCatFunctor`. -/
theorem dInvToOrdGroupoidFunctor_comp_forget :
    dInvToOrdGroupoidFunctor.{u} ⋙ ordGroupoidToOrdCatFunctor.{u} =
      dInvToRangeConstFunctor.{u} ⋙ rangeConstToOrdCatFunctor.{u} :=
  CategoryTheory.Functor.hext
    (fun X ↦ congrArg (OrdCatWithRestrObj.mk X.carrier)
      X.str.toOrderedGroupoid_toOrderedCatWithRestrictions)
    fun X Y _ ↦ ordCatFunctor_heq' X.str.toOrderedGroupoid_toOrderedCatWithRestrictions
      Y.str.toOrderedGroupoid_toOrderedCatWithRestrictions _ _ rfl

/-- Compatibility of `ordGroupoidToDInvFunctor` with `ordCatToRangeConstFunctor`. -/
theorem ordGroupoidToDInvFunctor_comp_forget :
    ordGroupoidToDInvFunctor.{u} ⋙ dInvToRangeConstFunctor.{u} =
      ordGroupoidToOrdCatFunctor.{u} ⋙ ordCatToRangeConstFunctor.{u} :=
  CategoryTheory.Functor.hext
    (fun X ↦ congrArg (RangeConstellationObj.mk X.carrier)
      X.str.toDInverseConstellation_toConstellationWithRange)
    fun X Y _ ↦ rangeRadiant_heq' X.str.toDInverseConstellation_toConstellationWithRange
      Y.str.toDInverseConstellation_toConstellationWithRange _ _ rfl

/-- Strict functor composition identity ${\bf C} \ggg {\bf Q} = \mathbf{1}$ on
`DInvConstellationObj`. -/
theorem dInvToOrdGroupoidFunctor_comp_inv :
    dInvToOrdGroupoidFunctor.{u} ⋙ ordGroupoidToDInvFunctor.{u} = 𝟭 DInvConstellationObj.{u} :=
  CategoryTheory.Functor.hext
    (fun X ↦ congrArg (DInvConstellationObj.mk X.carrier)
      X.str.toDInverseConstellation_toOrderedGroupoid)
    fun X Y _ ↦ radiant_heq
      (congrArg DInverseConstellation.toConstellation
        X.str.toDInverseConstellation_toOrderedGroupoid)
      (congrArg DInverseConstellation.toConstellation
        Y.str.toDInverseConstellation_toOrderedGroupoid) _ _ rfl

/-- Strict functor composition identity ${\bf Q} \ggg {\bf C} = \mathbf{1}$ on
`OrderedGroupoidObj`. -/
theorem ordGroupoidToDInvFunctor_comp_hom :
    ordGroupoidToDInvFunctor.{u} ⋙ dInvToOrdGroupoidFunctor.{u} = 𝟭 OrderedGroupoidObj.{u} :=
  CategoryTheory.Functor.hext
    (fun X ↦ congrArg (OrderedGroupoidObj.mk X.carrier)
      X.str.toOrderedGroupoid_toDInverseConstellation)
    fun X Y _ ↦ ordCatFunctor_heq'
      (congrArg OrderedGroupoid.toOrderedCatWithRestrictions
        X.str.toOrderedGroupoid_toDInverseConstellation)
      (congrArg OrderedGroupoid.toOrderedCatWithRestrictions
        Y.str.toOrderedGroupoid_toDInverseConstellation) _ _ rfl

/-- Strict isomorphism in `CategoryTheory.Cat` between the category of D-inverse constellations
(with radiants as arrows) and the category of ordered groupoids (with order-preserving functors as
arrows). -/
noncomputable def dInvConstellationIsoOrderedGroupoidCat :
    CategoryTheory.Cat.of DInvConstellationObj.{u} ≅
      CategoryTheory.Cat.of OrderedGroupoidObj.{u} where
  hom := dInvToOrdGroupoidFunctor.{u}.toCatHom; inv := ordGroupoidToDInvFunctor.{u}.toCatHom
  hom_inv_id := CategoryTheory.Cat.ext dInvToOrdGroupoidFunctor_comp_inv.{u}
  inv_hom_id := CategoryTheory.Cat.ext ordGroupoidToDInvFunctor_comp_hom.{u}

end OrderedGroupoidCategoryIsomorphism

end Papers.arxiv_2403_17282
