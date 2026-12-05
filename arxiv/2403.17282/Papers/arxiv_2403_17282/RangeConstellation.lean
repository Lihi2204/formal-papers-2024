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

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2403_17282.Constellation

/-!
# Constellations with Range and Ordered Categories with Restrictions

Theory of constellations with pre-range and constellations with range, range radiants, left and
strong right cancellativity, and the isomorphism of categories between ordered categories with
restrictions and constellations with range under left-to-right composition, following Gould and
Stokes (`arXiv:2403.17282`, Sections 4.1–4.2), formalized in Lean with standard Lean axioms:

1. **Pre-range and range constellations**: `Constellation.ranSet` ($s_D$),
   `ConstellationWithPreRange`, `comp_tfae`, `natLE_ran_mul`, `isNormal`, `ConstellationWithRange`,
   `pfunConstellationWithRange`, `exists_mul?_eq_ran_pfunConstellation`,
   `not_rightCancellative_pfunConstellation_bool`, and `ObjFreeCategory.toConstellationWithRange`.
2. **Range radiants and cancellativity**: `IsRangeRadiant`, `IsStrongRangeRadiant`, `RangeRadiant`,
   `RangeConstellationEmbedding`, `RangeConstellationIso`,
   `isObjFreeFunctor_iff_isRadiant_toConstellation`, `ConstellationWithRange.IsLeftCancellative`,
   `OrderedCatWithRestrictions.IsLeftCancellative`, `isLeftCancellative_pfunConstellationWithRange`,
   `ConstellationWithRange.IsStronglyRightCancellative`, and `counterexample410`.
3. **Correspondence with ordered categories with restrictions**: mutually inverse constructions
   `ConstellationWithRange.toOrderedCatWithRestrictions` (${\bf C}(\mathcal{Q})$) and
   `OrderedCatWithRestrictions.toConstellationWithRange` (${\bf Q}(\mathcal{C})$), morphism
   correspondence (`isOrdCatFunctor_iff_isRangeRadiant`, `isRangeRadiant_iff_isOrdCatFunctor`), and
   the strict category isomorphism `ordCatIsoRangeConstCat` in `CategoryTheory.Cat`.

## Main declarations
`Constellation.ranSet`, `ConstellationWithPreRange`, `ConstellationWithPreRange.comp_tfae`,
`ConstellationWithPreRange.natLE_ran_mul`, `ConstellationWithPreRange.isNormal`,
`ConstellationWithRange`, `pfunConstellationWithRange`, `exists_mul?_eq_ran_pfunConstellation`,
`not_rightCancellative_pfunConstellation_bool`, `ObjFreeCategory.toConstellationWithRange`,
`IsRangeRadiant`, `IsStrongRangeRadiant`, `RangeRadiant`, `RangeConstellationEmbedding`,
`RangeConstellationIso`, `isObjFreeFunctor_iff_isRadiant_toConstellation`,
`ConstellationWithRange.IsLeftCancellativeElem`, `ConstellationWithRange.IsLeftCancellative`,
`OrderedCatWithRestrictions.IsLeftCancellative`, `isLeftCancellative_pfunConstellationWithRange`,
`ConstellationWithRange.IsStronglyRightCancellative`, `counterexample410`,
`counterexample410_right_cancel`, `not_isStronglyRightCancellative_counterexample410`,
`ConstellationWithRange.toOrderedCatWithRestrictions`,
`OrderedCatWithRestrictions.toConstellationWithRange`,
`OrderedCatWithRestrictions.toOrderedCat_toConstellationWithRange`,
`ConstellationWithRange.toConstellationWithRange_toOrderedCat`,
`isOrdCatFunctor_iff_isRangeRadiant`, `isRangeRadiant_iff_isOrdCatFunctor`,
`OrdCatWithRestrObj`, `RangeConstellationObj`, `ordCatToRangeConstFunctor`,
`rangeConstToOrdCatFunctor`, `ordCatIsoRangeConstCat`.

## Source correspondence
`invconst_resub.tex`, Section 4.1 and Section 4.2 (`\label{counter2}` and $\mathcal{C}_X$ remarks).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17282

open scoped CategoryTheory
universe u v w

/-! ### 1. Constellations with Pre-Range and Range -/

namespace Constellation
/-- The pre-range candidate set $s_D$ of `s` in a constellation `𝒬`: projections `e ∈ D(𝒬)` such
that `s · e` exists and `e ≤ f` for every projection `f ∈ D(𝒬)` with `s · f` defined. -/
def ranSet {Q : Type u} (𝒬 : Constellation Q) (s : Q) : Set Q :=
  {e ∈ 𝒬.projections | 𝒬.Comp s e ∧ ∀ f ∈ 𝒬.projections, 𝒬.Comp s f → 𝒬.NatLE e f}
lemma ranSet_def {Q : Type u} (𝒬 : Constellation Q) (s : Q) :
    𝒬.ranSet s =
      {e ∈ 𝒬.projections | 𝒬.Comp s e ∧ ∀ f ∈ 𝒬.projections, 𝒬.Comp s f → 𝒬.NatLE e f} := rfl
@[simp, grind =] theorem mem_ranSet_iff {Q : Type u} {𝒬 : Constellation Q} {s e : Q} :
    e ∈ 𝒬.ranSet s ↔
      e ∈ 𝒬.projections ∧ 𝒬.Comp s e ∧ ∀ f ∈ 𝒬.projections, 𝒬.Comp s f → 𝒬.NatLE e f := Iff.rfl
end Constellation

/-- A constellation with pre-range on `Q`: a constellation equipped with a unary operation `ran`
(`R`) such that `s_D = {R(s)}` for every `s : Q`. -/
@[ext]
structure ConstellationWithPreRange (Q : Type u) extends Constellation Q where
  /-- Pre-range unary operation $s \mapsto R(s)$. -/
  ran : Q → Q
  /-- `R(s)` belongs to the projections $D(\mathcal{Q})$. -/
  ran_mem_projections : ∀ s : Q, ran s ∈ toConstellation.projections
  /-- `s · R(s)` is defined for every `s`. -/
  comp_self_ran : ∀ s : Q, toConstellation.Comp s (ran s)
  /-- Minimality of `R(s)` among projections composable on the right of `s`. -/
  ran_le_of_comp :
    ∀ ⦃s f : Q⦄, f ∈ toConstellation.projections →
      toConstellation.Comp s f → toConstellation.NatLE (ran s) f
  /-- Uniqueness of `R(s)` as an element of `s_D`. -/
  ran_unique : ∀ ⦃s e : Q⦄, e ∈ toConstellation.ranSet s → e = ran s

namespace ConstellationWithPreRange
section Basic
variable {Q : Type u} (𝒬 : ConstellationWithPreRange Q)

/-- `R(s)` belongs to `𝒬.ranSet s`. -/
theorem ran_mem_ranSet (s : Q) : 𝒬.ran s ∈ 𝒬.ranSet s :=
  ⟨𝒬.ran_mem_projections s, 𝒬.comp_self_ran s, fun _ hf hsf ↦ 𝒬.ran_le_of_comp hf hsf⟩
/-- In a constellation with pre-range, $s_D = \{R(s)\}$. -/
theorem ranSet_eq_singleton (s : Q) : 𝒬.ranSet s = {𝒬.ran s} := by
  ext e; exact ⟨fun he ↦ 𝒬.ran_unique he, fun he ↦ he.symm ▸ 𝒬.ran_mem_ranSet s⟩

/-- Construct a `ConstellationWithPreRange` from singleton `ranSet`s. -/
noncomputable def ofExistsUniqueRanSet (𝒬₀ : Constellation Q)
    (h : ∀ s : Q, ∃! e : Q, e ∈ 𝒬₀.ranSet s) : ConstellationWithPreRange Q where
  toConstellation := 𝒬₀; ran s := Classical.choose (h s)
  ran_mem_projections := by intro s; exact (Classical.choose_spec (h s)).1.1
  comp_self_ran := by intro s; exact (Classical.choose_spec (h s)).1.2.1
  ran_le_of_comp := by intro s f hf hsf; exact (Classical.choose_spec (h s)).1.2.2 f hf hsf
  ran_unique := by intro s e he; exact (Classical.choose_spec (h s)).2 e he

/-- Construct a `ConstellationWithPreRange` on a normal constellation from an explicit `ran` map
satisfying projection membership, right composability, and minimality. -/
def ofNormalRan (𝒬₀ : Constellation Q) (hN : 𝒬₀.IsNormal) (ran : Q → Q)
    (hmem : ∀ s : Q, ran s ∈ 𝒬₀.projections) (hcomp : ∀ s : Q, 𝒬₀.Comp s (ran s))
    (hle : ∀ ⦃s f : Q⦄, f ∈ 𝒬₀.projections → 𝒬₀.Comp s f → 𝒬₀.NatLE (ran s) f) :
    ConstellationWithPreRange Q where
  toConstellation := 𝒬₀; ran := ran
  ran_mem_projections := by exact hmem
  comp_self_ran := by exact hcomp
  ran_le_of_comp := by exact hle
  ran_unique := by
    intro s e he; rw [Constellation.mem_ranSet_iff] at he
    exact 𝒬₀.natLE_antisymm hN (he.2.2 (ran s) (hmem s) (hcomp s)) (hle he.1 he.2.1)

/-- Two constellations with pre-range having the same partial multiplication are equal. -/
theorem ext_mul? {𝒬₁ 𝒬₂ : ConstellationWithPreRange Q} (h : 𝒬₁.mul? = 𝒬₂.mul?) : 𝒬₁ = 𝒬₂ := by
  have hc : 𝒬₁.toConstellation = 𝒬₂.toConstellation := Constellation.ext h
  rcases 𝒬₁ with ⟨𝒞₁, r₁, hm₁, hc₁, hl₁, hu₁⟩; rcases 𝒬₂ with ⟨𝒞₂, r₂, hm₂, hc₂, hl₂, hu₂⟩
  dsimp only at hc; subst hc
  have hran : r₁ = r₂ := funext fun s ↦ hu₂ ⟨hm₁ s, hc₁ s, fun f hf hsf ↦ hl₁ hf hsf⟩
  subst hran; rfl

@[simp, grind =] theorem dom_ran (s : Q) : 𝒬.dom (𝒬.ran s) = 𝒬.ran s :=
  𝒬.dom_eq_self_iff_mem_projections.mpr (𝒬.ran_mem_projections s)
/-- Every projection `e ∈ D(𝒬)` satisfies `R(e) = e`. -/
theorem ran_eq_self_of_mem_projections {e : Q} (he : e ∈ 𝒬.projections) : 𝒬.ran e = e := by
  symm; apply 𝒬.ran_unique; rw [Constellation.mem_ranSet_iff]
  exact ⟨he, 𝒬.comp_self_of_mem_projections he,
    fun f hf hef ↦ (𝒬.natLE_projections_iff_comp he hf).mpr hef⟩
@[simp, grind =] theorem ran_dom (s : Q) : 𝒬.ran (𝒬.dom s) = 𝒬.dom s :=
  𝒬.ran_eq_self_of_mem_projections (𝒬.dom_mem_projections s)
@[simp, grind =] theorem ran_ran (s : Q) : 𝒬.ran (𝒬.ran s) = 𝒬.ran s :=
  𝒬.ran_eq_self_of_mem_projections (𝒬.ran_mem_projections s)
@[simp, grind =] theorem mul?_self_ran (s : Q) : 𝒬.mul? s (𝒬.ran s) = some s :=
  𝒬.mul?_right_of_mem_projections (𝒬.ran_mem_projections s) (𝒬.comp_self_ran s)
@[simp, grind =] theorem mul_self_ran (s : Q) (h : 𝒬.Comp s (𝒬.ran s) := 𝒬.comp_self_ran s) :
    𝒬.mul s (𝒬.ran s) h = s := 𝒬.mul_eq_of_mul?_eq_some (𝒬.mul?_self_ran s) h

/-- Composability criterion via `ran` and `dom`: `s · t` exists iff `R(s) · D(t)` exists. -/
theorem comp_iff_comp_ran_dom {s t : Q} : 𝒬.Comp s t ↔ 𝒬.Comp (𝒬.ran s) (𝒬.dom t) := by
  rw [𝒬.comp_iff_comp_dom]
  refine ⟨fun hsd ↦ (𝒬.natLE_projections_iff_comp (𝒬.ran_mem_projections s)
      (𝒬.dom_mem_projections t)).mp (𝒬.ran_le_of_comp (𝒬.dom_mem_projections t) hsd), fun hrd ↦ ?_⟩
  have hc := 𝒬.comp_mul_left (𝒬.comp_self_ran s) hrd; rwa [𝒬.mul_self_ran s] at hc
/-- Composability criterion via `ran` on the left: `s · t` exists iff `R(s) · t` exists. -/
theorem comp_iff_comp_ran_left {s t : Q} : 𝒬.Comp s t ↔ 𝒬.Comp (𝒬.ran s) t :=
  𝒬.comp_iff_comp_ran_dom.trans (𝒬.comp_iff_comp_dom (s := 𝒬.ran s) (t := t)).symm
/-- Order-theoretic composability criterion: `s · t` exists iff `R(s) ≤ D(t)` under `NatLE`. -/
theorem comp_iff_natLE_ran_dom {s t : Q} : 𝒬.Comp s t ↔ 𝒬.NatLE (𝒬.ran s) (𝒬.dom t) :=
  𝒬.comp_iff_comp_ran_dom.trans
    (𝒬.natLE_projections_iff_comp (𝒬.ran_mem_projections s) (𝒬.dom_mem_projections t)).symm
/-- If `R(s) = D(t)`, then `s · t` is defined. -/
theorem comp_of_ran_eq_dom {s t : Q} (h : 𝒬.ran s = 𝒬.dom t) : 𝒬.Comp s t :=
  𝒬.comp_iff_comp_ran_dom.mpr
    (by rw [h]; exact 𝒬.comp_self_of_mem_projections (𝒬.dom_mem_projections t))

/-- Four-way equivalence of composability conditions in a constellation with pre-range. -/
theorem comp_tfae (s t : Q) : List.TFAE
    [𝒬.Comp s t, 𝒬.Comp s (𝒬.dom t), 𝒬.Comp (𝒬.ran s) (𝒬.dom t), 𝒬.Comp (𝒬.ran s) t] := by
  have h12 := 𝒬.comp_iff_comp_dom (s := s) (t := t)
  have h13 := 𝒬.comp_iff_comp_ran_dom (s := s) (t := t)
  have h14 := 𝒬.comp_iff_comp_ran_left (s := s) (t := t)
  intro p hp q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> tauto

/-- Submultiplicativity of pre-range on right factors: if `s · t` exists, then `R(s · t) ≤ R(t)`. -/
theorem natLE_ran_mul {s t : Q} (hst : 𝒬.Comp s t) :
    𝒬.NatLE (𝒬.ran (𝒬.mul s t hst)) (𝒬.ran t) :=
  𝒬.ran_le_of_comp (𝒬.ran_mem_projections t) (𝒬.comp_mul_left hst (𝒬.comp_self_ran t))
/-- Monotonicity of `ran` with respect to the natural quasiorder `NatLE`. -/
theorem ran_natLE_ran {s t : Q} (hst : 𝒬.NatLE s t) : 𝒬.NatLE (𝒬.ran s) (𝒬.ran t) := by
  have hm := 𝒬.natLE_iff_mul?_dom.mp hst
  have hc : 𝒬.Comp (𝒬.dom s) t := 𝒬.comp_iff_isSome.mpr (by rw [hm]; rfl)
  simpa only [𝒬.mul_eq_of_mul?_eq_some hm hc] using 𝒬.natLE_ran_mul hc
/-- Every constellation with pre-range is normal. -/
theorem isNormal : 𝒬.IsNormal := by
  rw [Constellation.isNormal_iff]; intro e f he hf hef hfe
  have hf_ran : f ∈ 𝒬.ranSet e := by
    rw [Constellation.mem_ranSet_iff]; refine ⟨hf, hef, fun g hg heg ↦ ?_⟩
    have hfg := 𝒬.comp_mul_left hfe heg; rw [𝒬.mul_right_of_mem_projections he hfe] at hfg
    exact (𝒬.natLE_projections_iff_comp hf hg).mpr hfg
  exact (𝒬.ran_eq_self_of_mem_projections he).symm.trans (𝒬.ran_unique hf_ran).symm
end Basic
end ConstellationWithPreRange

/-- A constellation with range on `Q`: a constellation with pre-range satisfying the range
congruence condition $R(s \cdot t) = R(R(s) \cdot t)$ whenever $s \cdot t$ exists. -/
@[ext] structure ConstellationWithRange (Q : Type u) extends ConstellationWithPreRange Q where
  /-- Congruence condition: $R(s \cdot t) = R(R(s) \cdot t)$ whenever $s \cdot t$ is defined. -/
  ran_mul_eq : ∀ ⦃s t : Q⦄ (hst : toConstellation.Comp s t),
    ran (toConstellation.mul s t hst) =
      ran (toConstellation.mul (ran s) t
        (toConstellationWithPreRange.comp_iff_comp_ran_left.mp hst))

namespace ConstellationWithRange
variable {Q : Type u} (𝒬 : ConstellationWithRange Q)
/-- Two constellations with range having the same partial multiplication are equal. -/
theorem ext_mul? {𝒬₁ 𝒬₂ : ConstellationWithRange Q} (h : 𝒬₁.mul? = 𝒬₂.mul?) : 𝒬₁ = 𝒬₂ := by
  have hp := ConstellationWithPreRange.ext_mul? h
  rcases 𝒬₁ with ⟨𝒫₁, _⟩; rcases 𝒬₂ with ⟨𝒫₂, _⟩; dsimp only at hp; subst hp; rfl
/-- When `R(s) = D(t)`, the composite `s · t` satisfies `R(s · t) = R(t)`. -/
theorem ran_mul_of_ran_eq_dom {s t : Q} (h : 𝒬.ran s = 𝒬.dom t)
    (hst : 𝒬.Comp s t := 𝒬.comp_of_ran_eq_dom h) : 𝒬.ran (𝒬.mul s t hst) = 𝒬.ran t := by
  rw [𝒬.ran_mul_eq hst]
  have hm : 𝒬.mul? (𝒬.ran s) t = some t := by rw [h]; exact 𝒬.mul?_dom_self t
  rw [𝒬.mul_eq_of_mul?_eq_some hm (𝒬.comp_iff_comp_ran_left.mp hst)]
end ConstellationWithRange

/-! ### 2. Partial-Function Constellation $\mathcal{C}_X$, Subconstellations, and Categories -/

section Examples

/-- The constellation $\mathcal{C}_X$ of partial maps `X →. X` equipped with range
`ran s = pfunIdOn s.ran`. -/
noncomputable def pfunConstellationWithRange (X : Type u) : ConstellationWithRange (X →. X) where
  toConstellationWithPreRange :=
    ConstellationWithPreRange.ofNormalRan (pfunConstellation X) (isNormal_pfunConstellation X)
      (fun s ↦ pfunIdOn s.ran)
      (by intro s; exact ⟨pfunIdOn s.ran, by rw [pfunConstellation_dom, dom_pfunIdOn]⟩)
      (by intro s; rw [pfunConstellation_comp_iff, dom_pfunIdOn])
      (by
        rintro s f ⟨t, rfl⟩ hsf
        have hr : pfunIdOn s.ran ∈ (pfunConstellation X).projections :=
          ⟨pfunIdOn s.ran, by rw [pfunConstellation_dom, dom_pfunIdOn]⟩
        rw [(pfunConstellation X).natLE_projections_iff_comp hr
          ((pfunConstellation X).dom_mem_projections t)]
        rw [pfunConstellation_dom, pfunConstellation_comp_iff, dom_pfunIdOn] at hsf ⊢
        rwa [ran_pfunIdOn])
  ran_mul_eq := by
    intro s t hst
    have hrt : (pfunConstellation X).Comp (pfunIdOn s.ran) t := by
      rw [pfunConstellation_comp_iff, ran_pfunIdOn]; exact pfunConstellation_comp_iff.mp hst
    change pfunIdOn ((pfunConstellation X).mul s t hst).ran =
      pfunIdOn ((pfunConstellation X).mul (pfunIdOn s.ran) t hrt).ran
    rw [pfunConstellation_mul hst, pfunConstellation_mul hrt]
    congr 1; ext z; simp only [PFun.ran, Set.mem_ofPred_eq, PFun.comp_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨y, hys, hzt⟩ := (Part.mem_bind_iff (f := s x) (g := t) (b := z)).mp hx
      exact ⟨y, (Part.mem_bind_iff (f := pfunIdOn s.ran y) (g := t) (b := z)).mpr
        ⟨y, mem_pfunIdOn_iff.mpr ⟨⟨x, hys⟩, rfl⟩, hzt⟩⟩
    · obtain ⟨w, hwy, hzt⟩ := (Part.mem_bind_iff (f := pfunIdOn s.ran y) (g := t) (b := z)).mp hy
      obtain ⟨⟨x, hys⟩, rfl⟩ := mem_pfunIdOn_iff.mp hwy
      exact ⟨x, (Part.mem_bind_iff (f := s x) (g := t) (b := z)).mpr ⟨y, hys, hzt⟩⟩

@[simp] theorem pfunConstellationWithRange_toConstellation (X : Type u) :
    (pfunConstellationWithRange X).toConstellation = pfunConstellation X := rfl
@[simp, grind =] theorem pfunConstellationWithRange_ran {X : Type u} (s : X →. X) :
    (pfunConstellationWithRange X).ran s = pfunIdOn s.ran := rfl

/-- Right-section property on $\mathcal{C}_X$: for every partial function `a : X →. X`, there exists
`b : X →. X` such that `b · a = R(a)`. -/
theorem exists_mul?_eq_ran_pfunConstellation (X : Type u) (a : X →. X) :
    ∃ b : X →. X,
      (pfunConstellation X).mul? b a = some ((pfunConstellationWithRange X).ran a) := by
  let b : X →. X := fun y ↦ ⟨y ∈ a.ran, fun hy ↦ Classical.choose hy⟩
  have hsub : b.ran ⊆ a.Dom := by
    rintro x ⟨y, hxb⟩; obtain ⟨hy, rfl⟩ := Part.mem_mk_iff.mp hxb
    exact (PFun.mem_dom a _).mpr ⟨y, Classical.choose_spec hy⟩
  refine ⟨b, ?_⟩
  rw [pfunConstellation_mul?_of_subset hsub, pfunConstellationWithRange_ran]
  congr 1; refine PFun.ext fun y w ↦ ?_
  rw [PFun.comp_apply, mem_pfunIdOn_iff]
  refine (Part.mem_bind_iff (f := b y) (g := a) (b := w)).trans ?_
  exact ⟨fun ⟨_, hxb, hwa⟩ ↦
      let ⟨hy, hx⟩ := Part.mem_mk_iff.mp hxb
      ⟨hy, Part.mem_unique (hx ▸ Classical.choose_spec hy) hwa⟩,
    fun ⟨hy, hyw⟩ ↦ ⟨Classical.choose hy, Part.mem_mk_iff.mpr ⟨hy, rfl⟩,
      hyw ▸ Classical.choose_spec hy⟩⟩

/-- $\mathcal{C}_{\mathrm{Bool}}$ is not right cancellative as a constellation (hence not
D-regular). -/
theorem not_rightCancellative_pfunConstellation_bool :
    ∃ s t u : Bool →. Bool,
      ∃ (h₁ : (pfunConstellation Bool).Comp s u) (h₂ : (pfunConstellation Bool).Comp t u),
        s ≠ t ∧ (pfunConstellation Bool).mul s u h₁ = (pfunConstellation Bool).mul t u h₂ := by
  let s : Bool →. Bool := PFun.lift id
  let t : Bool →. Bool := PFun.lift (fun _ ↦ true)
  let u : Bool →. Bool := PFun.lift (fun _ ↦ true)
  have h₁ : (pfunConstellation Bool).Comp s u := pfunConstellation_comp_iff.mpr fun x _ ↦
    (PFun.mem_dom u x).mpr ⟨true, Part.mem_some_iff.mpr rfl⟩
  have h₂ : (pfunConstellation Bool).Comp t u := pfunConstellation_comp_iff.mpr fun x _ ↦
    (PFun.mem_dom u x).mpr ⟨true, Part.mem_some_iff.mpr rfl⟩
  refine ⟨s, t, u, h₁, h₂, fun hst ↦ ?_, ?_⟩
  · have hmem : false ∈ t false := hst ▸ Part.mem_some_iff.mpr rfl
    change false ∈ Part.some true at hmem; simp at hmem
  · rw [pfunConstellation_mul h₁, pfunConstellation_mul h₂]
    refine PFun.ext fun x y ↦ ?_; rw [PFun.comp_apply, PFun.comp_apply]
    exact ((Part.mem_bind_iff (f := s x) (g := u) (b := y)).trans
      (by change (∃ a ∈ Part.some x, y ∈ Part.some true) ↔ y = true; simp)).trans
      ((Part.mem_bind_iff (f := t x) (g := u) (b := y)).trans
        (by change (∃ a ∈ Part.some true, y ∈ Part.some true) ↔ y = true; simp)).symm

/-- Every object-free category carries a canonical `ConstellationWithRange` structure with
`ran = 𝒞.ran`. -/
noncomputable def ObjFreeCategory.toConstellationWithRange {C : Type u} (𝒞 : ObjFreeCategory C) :
    ConstellationWithRange C where
  toConstellationWithPreRange :=
    ConstellationWithPreRange.ofNormalRan 𝒞.toConstellation
      (Constellation.isNormal_toConstellation 𝒞) 𝒞.ran
      (by
        intro s; rw [𝒞.toConstellation_projections, 𝒞.mem_identities_iff]
        exact 𝒞.isIdentity_ran s)
      (by intro s; exact 𝒞.comp_self_ran s)
      (by
        intro s f hf hsf
        have hfeq : f = 𝒞.ran s := Constellation.ran_eq_of_toConstellation hf hsf
        subst hfeq; exact 𝒞.toConstellation.natLE_refl _)
  ran_mul_eq := by
    intro s t hst
    have hrt : 𝒞.Comp (𝒞.ran s) t := by
      have hc : 𝒞.toConstellation.Comp (𝒞.ran s) (𝒞.toConstellation.dom t) := by
        rw [𝒞.toConstellation_dom, ← 𝒞.comp_iff_ran_eq_dom.mp hst]
        exact 𝒞.comp_self_of_isIdentity (𝒞.isIdentity_ran s)
      exact 𝒞.toConstellation.comp_iff_comp_dom.mpr hc
    change 𝒞.ran (𝒞.comp s t hst) = 𝒞.ran (𝒞.comp (𝒞.ran s) t hrt)
    rw [𝒞.ran_comp hst, 𝒞.ran_comp hrt]

@[simp] theorem ObjFreeCategory.toConstellationWithRange_toConstellation {C : Type u}
    (𝒞 : ObjFreeCategory C) : 𝒞.toConstellationWithRange.toConstellation = 𝒞.toConstellation := rfl
@[simp, grind =] theorem ObjFreeCategory.toConstellationWithRange_ran {C : Type u}
    (𝒞 : ObjFreeCategory C) (s : C) : 𝒞.toConstellationWithRange.ran s = 𝒞.ran s := rfl

/-- In a subconstellation `S` of `𝒬`, an element `e : S` is a projection of `S.toConstellation` if
and only if `e.1` is a projection of `𝒬`. -/
theorem Subconstellation.mem_toConstellation_projections_iff {P : Type u} {𝒬 : Constellation P}
    (S : Subconstellation 𝒬) {e : S} :
    e ∈ S.toConstellation.projections ↔ (e : P) ∈ 𝒬.projections := by
  rw [← S.toConstellation.dom_eq_self_iff_mem_projections,
    ← 𝒬.dom_eq_self_iff_mem_projections, Subtype.ext_iff, S.toConstellation_coe_dom]

/-- Any subconstellation of a constellation with range that is also closed under `ran` inherits a
`ConstellationWithRange` structure. -/
noncomputable def Subconstellation.toConstellationWithRange {P : Type u}
    {𝒬 : ConstellationWithRange P} (S : Subconstellation 𝒬.toConstellation)
    (hran : ∀ ⦃x : P⦄, x ∈ S → 𝒬.ran x ∈ S) : ConstellationWithRange S where
  toConstellationWithPreRange :=
    ConstellationWithPreRange.ofNormalRan S.toConstellation
      (S.isNormal_toConstellation 𝒬.isNormal) (fun x ↦ ⟨𝒬.ran x.1, hran x.2⟩)
      (by intro x; rw [S.mem_toConstellation_projections_iff]; exact 𝒬.ran_mem_projections x.1)
      (by intro x; rw [S.toConstellation_comp_iff]; exact 𝒬.comp_self_ran x.1)
      (by
        intro x f hf hxf
        have hr_mem : (⟨𝒬.ran x.1, hran x.2⟩ : S) ∈ S.toConstellation.projections :=
          (S.mem_toConstellation_projections_iff).mpr (𝒬.ran_mem_projections x.1)
        rw [S.toConstellation.natLE_projections_iff_comp hr_mem hf, S.toConstellation_comp_iff]
        have hf' : f.1 ∈ 𝒬.projections := (S.mem_toConstellation_projections_iff).mp hf
        exact (𝒬.natLE_projections_iff_comp (𝒬.ran_mem_projections x.1) hf').mp
          (𝒬.ran_le_of_comp hf' ((S.toConstellation_comp_iff).mp hxf)))
  ran_mul_eq := by
    intro s t hst; apply Subtype.ext
    have hst' : 𝒬.Comp s.1 t.1 := (S.toConstellation_comp_iff).mp hst
    have hrt : S.toConstellation.Comp ⟨𝒬.ran s.1, hran s.2⟩ t :=
      (S.toConstellation_comp_iff).mpr (𝒬.comp_iff_comp_ran_left.mp hst')
    change 𝒬.ran (S.toConstellation.mul s t hst : P) =
      𝒬.ran (S.toConstellation.mul ⟨𝒬.ran s.1, hran s.2⟩ t hrt : P)
    rw [S.toConstellation_coe_mul hst, S.toConstellation_coe_mul hrt]
    exact 𝒬.ran_mul_eq hst'

@[simp, grind =] theorem Subconstellation.toConstellationWithRange_coe_ran {P : Type u}
    {𝒬 : ConstellationWithRange P} (S : Subconstellation 𝒬.toConstellation)
    (hran : ∀ ⦃x : P⦄, x ∈ S → 𝒬.ran x ∈ S) (x : S) :
    ((S.toConstellationWithRange hran).ran x : P) = 𝒬.ran x.1 := rfl

end Examples

/-! ### 3. Range Radiants, Embeddings, Isomorphisms, and Category Functors -/

section RangeRadiants
variable {P₁ : Type u} {P₂ : Type v} {P₃ : Type w}

/-- A range radiant `ρ : P₁ → P₂` between constellations with range: a radiant of underlying
constellations that also preserves `ran` (`R(ρ s) = ρ (R s)`). -/
def IsRangeRadiant (𝒬₁ : ConstellationWithRange P₁) (𝒬₂ : ConstellationWithRange P₂)
    (ρ : P₁ → P₂) : Prop :=
  IsRadiant 𝒬₁.toConstellation 𝒬₂.toConstellation ρ ∧ ∀ s : P₁, 𝒬₂.ran (ρ s) = ρ (𝒬₁.ran s)
lemma isRangeRadiant_def (𝒬₁ : ConstellationWithRange P₁) (𝒬₂ : ConstellationWithRange P₂)
    (ρ : P₁ → P₂) :
    IsRangeRadiant 𝒬₁ 𝒬₂ ρ =
      (IsRadiant 𝒬₁.toConstellation 𝒬₂.toConstellation ρ ∧
        ∀ s : P₁, 𝒬₂.ran (ρ s) = ρ (𝒬₁.ran s)) := rfl
@[grind =] theorem isRangeRadiant_iff {𝒬₁ : ConstellationWithRange P₁}
    {𝒬₂ : ConstellationWithRange P₂} {ρ : P₁ → P₂} :
    IsRangeRadiant 𝒬₁ 𝒬₂ ρ ↔
      IsRadiant 𝒬₁.toConstellation 𝒬₂.toConstellation ρ ∧
      ∀ s : P₁, 𝒬₂.ran (ρ s) = ρ (𝒬₁.ran s) := Iff.rfl

/-- A strong range radiant `ρ : P₁ → P₂`: a range radiant reflecting composability. -/
def IsStrongRangeRadiant (𝒬₁ : ConstellationWithRange P₁) (𝒬₂ : ConstellationWithRange P₂)
    (ρ : P₁ → P₂) : Prop :=
  IsRangeRadiant 𝒬₁ 𝒬₂ ρ ∧ ∀ s t : P₁, (𝒬₁.Comp s t ↔ 𝒬₂.Comp (ρ s) (ρ t))
lemma isStrongRangeRadiant_def (𝒬₁ : ConstellationWithRange P₁) (𝒬₂ : ConstellationWithRange P₂)
    (ρ : P₁ → P₂) :
    IsStrongRangeRadiant 𝒬₁ 𝒬₂ ρ =
      (IsRangeRadiant 𝒬₁ 𝒬₂ ρ ∧ ∀ s t : P₁, (𝒬₁.Comp s t ↔ 𝒬₂.Comp (ρ s) (ρ t))) := rfl
@[grind =] theorem isStrongRangeRadiant_iff {𝒬₁ : ConstellationWithRange P₁}
    {𝒬₂ : ConstellationWithRange P₂} {ρ : P₁ → P₂} :
    IsStrongRangeRadiant 𝒬₁ 𝒬₂ ρ ↔
      IsRangeRadiant 𝒬₁ 𝒬₂ ρ ∧ ∀ s t : P₁, (𝒬₁.Comp s t ↔ 𝒬₂.Comp (ρ s) (ρ t)) := Iff.rfl

theorem isStrongRangeRadiant_iff_isStrongRadiant {𝒬₁ : ConstellationWithRange P₁}
    {𝒬₂ : ConstellationWithRange P₂} {ρ : P₁ → P₂} :
    IsStrongRangeRadiant 𝒬₁ 𝒬₂ ρ ↔
      IsStrongRadiant 𝒬₁.toConstellation 𝒬₂.toConstellation ρ ∧
      ∀ s : P₁, 𝒬₂.ran (ρ s) = ρ (𝒬₁.ran s) := by
  rw [isStrongRangeRadiant_iff, isRangeRadiant_iff, isStrongRadiant_iff]; tauto

namespace IsRangeRadiant
variable {𝒬₁ : ConstellationWithRange P₁} {𝒬₂ : ConstellationWithRange P₂}
variable {𝒬₃ : ConstellationWithRange P₃} {ρ : P₁ → P₂}
theorem isRadiant (hρ : IsRangeRadiant 𝒬₁ 𝒬₂ ρ) :
    IsRadiant 𝒬₁.toConstellation 𝒬₂.toConstellation ρ := hρ.1
theorem map_dom (hρ : IsRangeRadiant 𝒬₁ 𝒬₂ ρ) (s : P₁) : ρ (𝒬₁.dom s) = 𝒬₂.dom (ρ s) :=
  hρ.1.map_dom s
theorem map_ran (hρ : IsRangeRadiant 𝒬₁ 𝒬₂ ρ) (s : P₁) : ρ (𝒬₁.ran s) = 𝒬₂.ran (ρ s) :=
  (hρ.2 s).symm
theorem id (𝒬 : ConstellationWithRange P₁) : IsRangeRadiant 𝒬 𝒬 _root_.id :=
  ⟨IsRadiant.id 𝒬.toConstellation, fun _ ↦ rfl⟩
theorem comp {σ : P₂ → P₃} (hσ : IsRangeRadiant 𝒬₂ 𝒬₃ σ) (hρ : IsRangeRadiant 𝒬₁ 𝒬₂ ρ) :
    IsRangeRadiant 𝒬₁ 𝒬₃ (σ ∘ ρ) :=
  ⟨hσ.1.comp hρ.1, fun s ↦ by simp [hσ.2 (ρ s), hρ.2 s]⟩
end IsRangeRadiant

/-- Bundled range radiant between constellations with range. -/
@[ext] structure RangeRadiant (𝒬₁ : ConstellationWithRange P₁)
    (𝒬₂ : ConstellationWithRange P₂) where
  /-- Underlying function. -/
  toFun : P₁ → P₂
  /-- Range radiant property. -/
  isRangeRadiant' : IsRangeRadiant 𝒬₁ 𝒬₂ toFun

/-- `FunLike` instance on `RangeRadiant 𝒬₁ 𝒬₂`. -/
instance instFunLikeRangeRadiant (𝒬₁ : ConstellationWithRange P₁)
    (𝒬₂ : ConstellationWithRange P₂) : FunLike (RangeRadiant 𝒬₁ 𝒬₂) P₁ P₂ where
  coe := RangeRadiant.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace RangeRadiant
variable {𝒬₁ : ConstellationWithRange P₁} {𝒬₂ : ConstellationWithRange P₂}
variable {𝒬₃ : ConstellationWithRange P₃}
theorem isRangeRadiant (f : RangeRadiant 𝒬₁ 𝒬₂) : IsRangeRadiant 𝒬₁ 𝒬₂ f := f.isRangeRadiant'
/-- Forgetful map to a constellation `Radiant`. -/
def toRadiant (f : RangeRadiant 𝒬₁ 𝒬₂) : Radiant 𝒬₁.toConstellation 𝒬₂.toConstellation :=
  ⟨f, f.isRangeRadiant.1⟩
@[simp, grind =] theorem map_dom (f : RangeRadiant 𝒬₁ 𝒬₂) (s : P₁) :
    f (𝒬₁.dom s) = 𝒬₂.dom (f s) := f.isRangeRadiant.map_dom s
@[simp, grind =] theorem map_ran (f : RangeRadiant 𝒬₁ 𝒬₂) (s : P₁) :
    f (𝒬₁.ran s) = 𝒬₂.ran (f s) := f.isRangeRadiant.map_ran s
/-- Identity range radiant. -/
def id (𝒬 : ConstellationWithRange P₁) : RangeRadiant 𝒬 𝒬 := ⟨_root_.id, IsRangeRadiant.id 𝒬⟩
/-- Composition of bundled range radiants. -/
def comp (g : RangeRadiant 𝒬₂ 𝒬₃) (f : RangeRadiant 𝒬₁ 𝒬₂) : RangeRadiant 𝒬₁ 𝒬₃ :=
  ⟨g ∘ f, g.isRangeRadiant.comp f.isRangeRadiant⟩
@[simp, grind =] theorem id_apply (𝒬 : ConstellationWithRange P₁) (s : P₁) :
    (RangeRadiant.id 𝒬 : P₁ → P₁) s = s := rfl
@[simp, grind =] theorem comp_apply (g : RangeRadiant 𝒬₂ 𝒬₃) (f : RangeRadiant 𝒬₁ 𝒬₂) (s : P₁) :
    g.comp f s = g (f s) := rfl
end RangeRadiant

/-- Bundled embedding of constellations with range: an injective strong range radiant. -/
@[ext] structure RangeConstellationEmbedding (𝒬₁ : ConstellationWithRange P₁)
    (𝒬₂ : ConstellationWithRange P₂) where
  /-- Underlying injective map. -/
  toFun : P₁ → P₂
  /-- Injectivity of `toFun`. -/
  injective' : Function.Injective toFun
  /-- Strong range radiant property. -/
  isStrongRangeRadiant' : IsStrongRangeRadiant 𝒬₁ 𝒬₂ toFun

/-- `FunLike` instance on `RangeConstellationEmbedding 𝒬₁ 𝒬₂`. -/
instance instFunLikeRangeConstellationEmbedding (𝒬₁ : ConstellationWithRange P₁)
    (𝒬₂ : ConstellationWithRange P₂) : FunLike (RangeConstellationEmbedding 𝒬₁ 𝒬₂) P₁ P₂ where
  coe := RangeConstellationEmbedding.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace RangeConstellationEmbedding
variable {𝒬₁ : ConstellationWithRange P₁} {𝒬₂ : ConstellationWithRange P₂}
theorem injective (f : RangeConstellationEmbedding 𝒬₁ 𝒬₂) : Function.Injective f := f.injective'
theorem isStrongRangeRadiant (f : RangeConstellationEmbedding 𝒬₁ 𝒬₂) :
    IsStrongRangeRadiant 𝒬₁ 𝒬₂ f := f.isStrongRangeRadiant'
theorem isRangeRadiant (f : RangeConstellationEmbedding 𝒬₁ 𝒬₂) : IsRangeRadiant 𝒬₁ 𝒬₂ f :=
  f.isStrongRangeRadiant.1
/-- Underlying constellation embedding forgetting `ran`. -/
def toConstellationEmbedding (f : RangeConstellationEmbedding 𝒬₁ 𝒬₂) :
    ConstellationEmbedding 𝒬₁.toConstellation 𝒬₂.toConstellation :=
  ⟨f, f.injective, (isStrongRangeRadiant_iff_isStrongRadiant.mp f.isStrongRangeRadiant).1⟩
end RangeConstellationEmbedding

/-- Bundled isomorphism of constellations with range: an equivalence that is a range radiant in
both directions. -/
@[ext] structure RangeConstellationIso (𝒬₁ : ConstellationWithRange P₁)
    (𝒬₂ : ConstellationWithRange P₂) extends P₁ ≃ P₂ where
  /-- Forward range radiant property. -/
  isRangeRadiant_toFun : IsRangeRadiant 𝒬₁ 𝒬₂ toEquiv
  /-- Inverse range radiant property. -/
  isRangeRadiant_invFun : IsRangeRadiant 𝒬₂ 𝒬₁ toEquiv.symm

/-- `EquivLike` instance on `RangeConstellationIso 𝒬₁ 𝒬₂`. -/
instance instEquivLikeRangeConstellationIso (𝒬₁ : ConstellationWithRange P₁)
    (𝒬₂ : ConstellationWithRange P₂) : EquivLike (RangeConstellationIso 𝒬₁ 𝒬₂) P₁ P₂ where
  coe e := e.toEquiv; inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv; right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h)

/-- A map between constellations with range is a strong bijective range radiant if and only if it
is a range radiant with a range radiant inverse. -/
theorem isRangeIso_iff_isStrongRangeRadiant_and_bijective {𝒬₁ : ConstellationWithRange P₁}
    {𝒬₂ : ConstellationWithRange P₂} {ρ : P₁ → P₂} :
    (IsStrongRangeRadiant 𝒬₁ 𝒬₂ ρ ∧ Function.Bijective ρ) ↔
      ∃ e : P₁ ≃ P₂,
        (e : P₁ → P₂) = ρ ∧ IsRangeRadiant 𝒬₁ 𝒬₂ e ∧ IsRangeRadiant 𝒬₂ 𝒬₁ e.symm := by
  rw [isStrongRangeRadiant_iff_isStrongRadiant]
  refine ⟨fun ⟨⟨hstr, hran⟩, hbij⟩ ↦ ?_, fun ⟨e, hρ, he, he_symm⟩ ↦ ?_⟩
  · obtain ⟨e, rfl, he_rad, he_symm_rad⟩ :=
      (isIso_iff_isStrongRadiant_and_bijective).mp ⟨hstr, hbij⟩
    refine ⟨e, rfl, ⟨he_rad, hran⟩, ⟨he_symm_rad, fun y ↦ e.injective ?_⟩⟩
    rw [e.apply_symm_apply, ← hran (e.symm y), e.apply_symm_apply]
  · subst hρ
    exact ⟨⟨((isIso_iff_isStrongRadiant_and_bijective).mpr ⟨e, rfl, he.1, he_symm.1⟩).1, he.2⟩,
      e.bijective⟩

namespace RangeConstellationIso
variable {𝒬₁ : ConstellationWithRange P₁} {𝒬₂ : ConstellationWithRange P₂}
variable {𝒬₃ : ConstellationWithRange P₃}
/-- Identity range constellation isomorphism. -/
def refl (𝒬 : ConstellationWithRange P₁) : RangeConstellationIso 𝒬 𝒬 :=
  ⟨Equiv.refl P₁, IsRangeRadiant.id 𝒬, IsRangeRadiant.id 𝒬⟩
/-- Inverse of a range constellation isomorphism. -/
def symm (e : RangeConstellationIso 𝒬₁ 𝒬₂) : RangeConstellationIso 𝒬₂ 𝒬₁ :=
  ⟨e.toEquiv.symm, e.isRangeRadiant_invFun, e.isRangeRadiant_toFun⟩
/-- Composition of range constellation isomorphisms. -/
def trans (e₁ : RangeConstellationIso 𝒬₁ 𝒬₂) (e₂ : RangeConstellationIso 𝒬₂ 𝒬₃) :
    RangeConstellationIso 𝒬₁ 𝒬₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.isRangeRadiant_toFun.comp e₁.isRangeRadiant_toFun,
    e₁.isRangeRadiant_invFun.comp e₂.isRangeRadiant_invFun⟩
/-- Forgetful isomorphism of underlying constellations. -/
def toConstellationIso (e : RangeConstellationIso 𝒬₁ 𝒬₂) :
    ConstellationIso 𝒬₁.toConstellation 𝒬₂.toConstellation :=
  ⟨e.toEquiv, e.isRangeRadiant_toFun.1, e.isRangeRadiant_invFun.1⟩
/-- Construct a `RangeConstellationIso` from a strong bijective range radiant. -/
noncomputable def ofStrongBijective {ρ : P₁ → P₂} (hstr : IsStrongRangeRadiant 𝒬₁ 𝒬₂ ρ)
    (hbij : Function.Bijective ρ) : RangeConstellationIso 𝒬₁ 𝒬₂ :=
  let h := (isRangeIso_iff_isStrongRangeRadiant_and_bijective).mp ⟨hstr, hbij⟩
  ⟨Classical.choose h, (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2⟩
theorem isStrongRangeRadiant (e : RangeConstellationIso 𝒬₁ 𝒬₂) : IsStrongRangeRadiant 𝒬₁ 𝒬₂ e :=
  ((isRangeIso_iff_isStrongRangeRadiant_and_bijective).mpr
    ⟨e.toEquiv, rfl, e.isRangeRadiant_toFun, e.isRangeRadiant_invFun⟩).1
end RangeConstellationIso

/-- A map between object-free categories is a functor if and only if it is a radiant between their
constellation reducts (since any radiant between categories automatically preserves `ran`). -/
theorem isObjFreeFunctor_iff_isRadiant_toConstellation {C₁ : Type u} {C₂ : Type v}
    {𝒞₁ : ObjFreeCategory C₁} {𝒞₂ : ObjFreeCategory C₂} {ρ : C₁ → C₂} :
    IsObjFreeFunctor 𝒞₁ 𝒞₂ ρ ↔ IsRadiant 𝒞₁.toConstellation 𝒞₂.toConstellation ρ := by
  rw [isObjFreeFunctor_iff, isRadiant_iff]
  refine ⟨fun ⟨hd, _, hm⟩ ↦ ⟨fun s t hst ↦ hm hst, fun s ↦ ?_⟩, fun ⟨hm, hd⟩ ↦ ?_⟩
  · rw [𝒞₁.toConstellation_dom, 𝒞₂.toConstellation_dom, hd s]
  · have hrad : IsRadiant 𝒞₁.toConstellation 𝒞₂.toConstellation ρ := isRadiant_iff.mpr ⟨hm, hd⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y hxy ↦ hm hxy⟩
    · simpa only [ObjFreeCategory.toConstellation_dom] using (hd x).symm
    · have hmem : ρ (𝒞₁.ran x) ∈ 𝒞₂.toConstellation.projections :=
        hrad.map_mem_projections (by
          rw [𝒞₁.toConstellation_projections, 𝒞₁.mem_identities_iff]; exact 𝒞₁.isIdentity_ran x)
      rw [𝒞₂.toConstellation_projections, 𝒞₂.mem_identities_iff] at hmem
      exact 𝒞₂.ran_unique hmem (hrad.comp_map (𝒞₁.comp_self_ran x))

/-- A map between object-free categories is a functor if and only if it is a range radiant between
their associated constellations with range. -/
theorem isObjFreeFunctor_iff_isRangeRadiant_toConstellationWithRange {C₁ : Type u} {C₂ : Type v}
    {𝒞₁ : ObjFreeCategory C₁} {𝒞₂ : ObjFreeCategory C₂} {ρ : C₁ → C₂} :
    IsObjFreeFunctor 𝒞₁ 𝒞₂ ρ ↔
      IsRangeRadiant 𝒞₁.toConstellationWithRange 𝒞₂.toConstellationWithRange ρ := by
  rw [isRangeRadiant_iff]
  exact ⟨fun h ↦ ⟨isObjFreeFunctor_iff_isRadiant_toConstellation.mp h, fun s ↦ (h.map_ran s).symm⟩,
    fun h ↦ isObjFreeFunctor_iff_isRadiant_toConstellation.mpr h.1⟩

end RangeRadiants

/-! ### 4. Left Cancellativity, Strong Right Cancellativity, and Five-Element Counterexample -/

section Cancellativity

/-- Left-cancellative element `a` in a constellation with range `𝒬`: whenever `a · b = a · c`,
`R(a) · b = R(a) · c`. -/
def ConstellationWithRange.IsLeftCancellativeElem {Q : Type u} (𝒬 : ConstellationWithRange Q)
    (a : Q) : Prop :=
  ∀ ⦃b c : Q⦄ (h₁ : 𝒬.Comp a b) (h₂ : 𝒬.Comp a c), 𝒬.mul a b h₁ = 𝒬.mul a c h₂ →
    𝒬.mul (𝒬.ran a) b (𝒬.comp_iff_comp_ran_left.mp h₁) =
      𝒬.mul (𝒬.ran a) c (𝒬.comp_iff_comp_ran_left.mp h₂)
lemma ConstellationWithRange.isLeftCancellativeElem_def {Q : Type u}
    (𝒬 : ConstellationWithRange Q) (a : Q) :
    𝒬.IsLeftCancellativeElem a = (∀ ⦃b c : Q⦄ (h₁ : 𝒬.Comp a b) (h₂ : 𝒬.Comp a c),
      𝒬.mul a b h₁ = 𝒬.mul a c h₂ →
      𝒬.mul (𝒬.ran a) b (𝒬.comp_iff_comp_ran_left.mp h₁) =
        𝒬.mul (𝒬.ran a) c (𝒬.comp_iff_comp_ran_left.mp h₂)) := rfl
@[grind =] theorem ConstellationWithRange.isLeftCancellativeElem_iff {Q : Type u}
    {𝒬 : ConstellationWithRange Q} {a : Q} :
    𝒬.IsLeftCancellativeElem a ↔ ∀ ⦃b c : Q⦄ (h₁ : 𝒬.Comp a b) (h₂ : 𝒬.Comp a c),
      𝒬.mul a b h₁ = 𝒬.mul a c h₂ →
      𝒬.mul (𝒬.ran a) b (𝒬.comp_iff_comp_ran_left.mp h₁) =
        𝒬.mul (𝒬.ran a) c (𝒬.comp_iff_comp_ran_left.mp h₂) := Iff.rfl

/-- A constellation with range `𝒬` is left cancellative if every element of `Q` is left
cancellative. -/
def ConstellationWithRange.IsLeftCancellative {Q : Type u} (𝒬 : ConstellationWithRange Q) : Prop :=
  ∀ a : Q, 𝒬.IsLeftCancellativeElem a
lemma ConstellationWithRange.isLeftCancellative_def {Q : Type u} (𝒬 : ConstellationWithRange Q) :
    𝒬.IsLeftCancellative = ∀ a : Q, 𝒬.IsLeftCancellativeElem a := rfl
@[grind =] theorem ConstellationWithRange.isLeftCancellative_iff {Q : Type u}
    {𝒬 : ConstellationWithRange Q} :
    𝒬.IsLeftCancellative ↔ ∀ a : Q, 𝒬.IsLeftCancellativeElem a := Iff.rfl

/-- Left cancellativity of an object-free category (every morphism is an epimorphism). -/
def ObjFreeCategory.IsLeftCancellative {C : Type u} (𝒞 : ObjFreeCategory C) : Prop :=
  ∀ ⦃a b c : C⦄ (h₁ : 𝒞.Comp a b) (h₂ : 𝒞.Comp a c), 𝒞.comp a b h₁ = 𝒞.comp a c h₂ → b = c
lemma ObjFreeCategory.isLeftCancellative_def {C : Type u} (𝒞 : ObjFreeCategory C) :
    𝒞.IsLeftCancellative = (∀ ⦃a b c : C⦄ (h₁ : 𝒞.Comp a b) (h₂ : 𝒞.Comp a c),
      𝒞.comp a b h₁ = 𝒞.comp a c h₂ → b = c) := rfl

/-- Left cancellativity of an ordered category with restrictions. -/
def OrderedCatWithRestrictions.IsLeftCancellative {C : Type u}
    (𝒞 : OrderedCatWithRestrictions C) : Prop :=
  ∀ ⦃a b c : C⦄ (h₁ : 𝒞.Comp a b) (h₂ : 𝒞.Comp a c), 𝒞.comp a b h₁ = 𝒞.comp a c h₂ → b = c
lemma OrderedCatWithRestrictions.isLeftCancellative_def {C : Type u}
    (𝒞 : OrderedCatWithRestrictions C) :
    𝒞.IsLeftCancellative = (∀ ⦃a b c : C⦄ (h₁ : 𝒞.Comp a b) (h₂ : 𝒞.Comp a c),
      𝒞.comp a b h₁ = 𝒞.comp a c h₂ → b = c) := rfl
@[grind =] theorem OrderedCatWithRestrictions.isLeftCancellative_iff {C : Type u}
    {𝒞 : OrderedCatWithRestrictions C} :
    𝒞.IsLeftCancellative ↔ ∀ ⦃a b c : C⦄ (h₁ : 𝒞.Comp a b) (h₂ : 𝒞.Comp a c),
      𝒞.comp a b h₁ = 𝒞.comp a c h₂ → b = c := Iff.rfl

/-- An element of an object-free category is left cancellative in `𝒞.toConstellationWithRange` if
and only if it is an epimorphism in `𝒞`. -/
theorem ObjFreeCategory.isLeftCancellativeElem_toConstellationWithRange_iff {C : Type u}
    (𝒞 : ObjFreeCategory C) (a : C) :
    𝒞.toConstellationWithRange.IsLeftCancellativeElem a ↔
      ∀ ⦃b c : C⦄ (h₁ : 𝒞.Comp a b) (h₂ : 𝒞.Comp a c), 𝒞.comp a b h₁ = 𝒞.comp a c h₂ → b = c := by
  rw [ConstellationWithRange.isLeftCancellativeElem_iff]
  refine ⟨fun h b c h₁ h₂ heq ↦ ?_, fun h b c h₁ h₂ heq ↦ ?_⟩
  · have hrb : 𝒞.Comp (𝒞.ran a) b := 𝒞.toConstellationWithRange.comp_iff_comp_ran_left.mp h₁
    have hrc : 𝒞.Comp (𝒞.ran a) c := 𝒞.toConstellationWithRange.comp_iff_comp_ran_left.mp h₂
    have hm : 𝒞.comp (𝒞.ran a) b hrb = 𝒞.comp (𝒞.ran a) c hrc := h h₁ h₂ heq
    rwa [𝒞.comp_left_of_isIdentity (𝒞.isIdentity_ran a) hrb,
      𝒞.comp_left_of_isIdentity (𝒞.isIdentity_ran a) hrc] at hm
  · have hbc : b = c := h h₁ h₂ heq; subst hbc; rfl

/-- Agreement of constellation left cancellativity with category left cancellativity on
`𝒞.toConstellationWithRange`. -/
theorem ObjFreeCategory.isLeftCancellative_toConstellationWithRange_iff {C : Type u}
    (𝒞 : ObjFreeCategory C) :
    𝒞.toConstellationWithRange.IsLeftCancellative ↔ 𝒞.IsLeftCancellative := by
  rw [ConstellationWithRange.isLeftCancellative_iff, ObjFreeCategory.isLeftCancellative_def]
  exact forall_congr' fun a ↦ 𝒞.isLeftCancellativeElem_toConstellationWithRange_iff a

/-- The partial-function constellation with range $\mathcal{C}_X$ is left cancellative. -/
theorem isLeftCancellative_pfunConstellationWithRange (X : Type u) :
    (pfunConstellationWithRange X).IsLeftCancellative := by
  intro a b c h₁ h₂ heq
  have hr₁ : (pfunConstellation X).Comp (pfunIdOn a.ran) b :=
    (pfunConstellationWithRange X).comp_iff_comp_ran_left.mp h₁
  have hr₂ : (pfunConstellation X).Comp (pfunIdOn a.ran) c :=
    (pfunConstellationWithRange X).comp_iff_comp_ran_left.mp h₂
  change (pfunConstellation X).mul (pfunIdOn a.ran) b hr₁ =
    (pfunConstellation X).mul (pfunIdOn a.ran) c hr₂
  rw [pfunConstellation_mul hr₁, pfunConstellation_mul hr₂]
  have hcomp : b.comp a = c.comp a := by
    have hm : (pfunConstellation X).mul a b h₁ = (pfunConstellation X).mul a c h₂ := heq
    rwa [pfunConstellation_mul h₁, pfunConstellation_mul h₂] at hm
  have haux : ∀ {p q : X →. X}, p.comp a = q.comp a →
      ∀ y z : X, y ∈ a.ran → z ∈ p y → z ∈ q y := by
    rintro p q hpq y z ⟨x, hyx⟩ hzp
    have hz_pa : z ∈ (p.comp a) x :=
      (Part.mem_bind_iff (f := a x) (g := p) (b := z)).mpr ⟨y, hyx, hzp⟩
    rw [hpq] at hz_pa
    obtain ⟨y', hy'x, hzy'⟩ := (Part.mem_bind_iff (f := a x) (g := q) (b := z)).mp hz_pa
    exact Part.mem_unique hyx hy'x ▸ hzy'
  refine PFun.ext fun y z ↦ ?_; rw [PFun.comp_apply, PFun.comp_apply]
  refine ((Part.mem_bind_iff (f := pfunIdOn a.ran y) (g := b) (b := z)).trans ?_).trans
    (Part.mem_bind_iff (f := pfunIdOn a.ran y) (g := c) (b := z)).symm
  exact ⟨fun ⟨w, hwy, hzw⟩ ↦ let ⟨hy, hyw⟩ := mem_pfunIdOn_iff.mp hwy
      ⟨y, mem_pfunIdOn_iff.mpr ⟨hy, rfl⟩, haux hcomp y z hy (hyw ▸ hzw)⟩,
    fun ⟨w, hwy, hzw⟩ ↦ let ⟨hy, hyw⟩ := mem_pfunIdOn_iff.mp hwy
      ⟨y, mem_pfunIdOn_iff.mpr ⟨hy, rfl⟩, haux hcomp.symm y z hy (hyw ▸ hzw)⟩⟩

/-- A constellation with range `𝒬` is strongly right cancellative if its underlying constellation
is right cancellative and for all projections `e, f ∈ D(𝒬)` and `s : Q` with `e · s` and `f · s`
defined, `R(e · s) = R(f · s)` implies `e = f`. -/
def ConstellationWithRange.IsStronglyRightCancellative {Q : Type u}
    (𝒬 : ConstellationWithRange Q) : Prop :=
  (∀ ⦃a b c : Q⦄ (h₁ : 𝒬.Comp a c) (h₂ : 𝒬.Comp b c), 𝒬.mul a c h₁ = 𝒬.mul b c h₂ → a = b) ∧
  (∀ ⦃e f s : Q⦄, e ∈ 𝒬.projections → f ∈ 𝒬.projections → (hes : 𝒬.Comp e s) →
    (hfs : 𝒬.Comp f s) → 𝒬.ran (𝒬.mul e s hes) = 𝒬.ran (𝒬.mul f s hfs) → e = f)
lemma ConstellationWithRange.isStronglyRightCancellative_def {Q : Type u}
    (𝒬 : ConstellationWithRange Q) :
    𝒬.IsStronglyRightCancellative =
      ((∀ ⦃a b c : Q⦄ (h₁ : 𝒬.Comp a c) (h₂ : 𝒬.Comp b c), 𝒬.mul a c h₁ = 𝒬.mul b c h₂ → a = b) ∧
      (∀ ⦃e f s : Q⦄, e ∈ 𝒬.projections → f ∈ 𝒬.projections → (hes : 𝒬.Comp e s) →
        (hfs : 𝒬.Comp f s) → 𝒬.ran (𝒬.mul e s hes) = 𝒬.ran (𝒬.mul f s hfs) → e = f)) := rfl
@[grind =] theorem ConstellationWithRange.isStronglyRightCancellative_iff {Q : Type u}
    {𝒬 : ConstellationWithRange Q} :
    𝒬.IsStronglyRightCancellative ↔
      (∀ ⦃a b c : Q⦄ (h₁ : 𝒬.Comp a c) (h₂ : 𝒬.Comp b c), 𝒬.mul a c h₁ = 𝒬.mul b c h₂ → a = b) ∧
      (∀ ⦃e f s : Q⦄, e ∈ 𝒬.projections → f ∈ 𝒬.projections → (hes : 𝒬.Comp e s) →
        (hfs : 𝒬.Comp f s) → 𝒬.ran (𝒬.mul e s hes) = 𝒬.ran (𝒬.mul f s hfs) → e = f) := Iff.rfl

/-! #### Five-Element Counterexample Separating Right and Strong Right Cancellativity -/

namespace Counterexample410
/-- Partial identity on `{0}` in `Fin 3 →. Fin 3`. -/
abbrev f : Fin 3 →. Fin 3 := pfunIdOn {0}
/-- Partial identity on `{0, 1}` in `Fin 3 →. Fin 3`. -/
abbrev i : Fin 3 →. Fin 3 := pfunIdOn {0, 1}
/-- Partial identity on `{2}` in `Fin 3 →. Fin 3`. -/
abbrev g : Fin 3 →. Fin 3 := pfunIdOn {2}
/-- Partial map `{(0, 2)}` in `Fin 3 →. Fin 3`. -/
def a : Fin 3 →. Fin 3 := fun u ↦ ⟨u = 0, fun _ ↦ 2⟩
/-- Partial map `{(0, 2), (1, 2)}` in `Fin 3 →. Fin 3`. -/
def b : Fin 3 →. Fin 3 := fun u ↦ ⟨u = 0 ∨ u = 1, fun _ ↦ 2⟩
private lemma a_dom : a.Dom = ({0} : Set (Fin 3)) := by ext u; simp [a, PFun.mem_dom]
private lemma b_dom : b.Dom = ({0, 1} : Set (Fin 3)) := by ext u; simp [b, PFun.mem_dom]
private lemma a_ran : a.ran = ({2} : Set (Fin 3)) := by
  ext v; simp only [a, PFun.ran, Set.mem_ofPred_eq, Part.mem_mk_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hv⟩ ↦ hv.symm, fun hv ↦ ⟨0, rfl, hv.symm⟩⟩
private lemma b_ran : b.ran = ({2} : Set (Fin 3)) := by
  ext v; simp only [b, PFun.ran, Set.mem_ofPred_eq, Part.mem_mk_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hv⟩ ↦ hv.symm, fun hv ↦ ⟨0, Or.inl rfl, hv.symm⟩⟩
private lemma b_comp_f : b.comp f = a := by
  refine PFun.ext fun u v ↦ ?_; rw [PFun.comp_apply]
  refine (Part.mem_bind_iff (f := f u) (g := b) (b := v)).trans ?_
  refine ⟨fun ⟨_, hwu, hvw⟩ ↦ ?_, fun huv ↦ ?_⟩
  · exact Part.mem_mk_iff.mpr ⟨Set.mem_singleton_iff.mp (mem_pfunIdOn_iff.mp hwu).1,
      (Part.mem_mk_iff.mp hvw).2⟩
  · obtain ⟨rfl, hv⟩ := Part.mem_mk_iff.mp huv
    exact ⟨0, mem_pfunIdOn_iff.mpr ⟨Set.mem_singleton 0, rfl⟩, Part.mem_mk_iff.mpr ⟨Or.inl rfl, hv⟩⟩
private lemma b_comp_i : b.comp i = b := by
  have hm := (pfunConstellation (Fin 3)).mul_dom_self b
  rwa [pfunConstellation_mul, pfunConstellation_dom, b_dom] at hm
private lemma not_one_mem_zero : (1 : Fin 3) ∉ ({0} : Set (Fin 3)) := by simp
private lemma not_two_mem_zero : (2 : Fin 3) ∉ ({0} : Set (Fin 3)) := by simp
private lemma not_two_mem_zero_one : (2 : Fin 3) ∉ ({0, 1} : Set (Fin 3)) := by simp
private lemma proj_mem (S : Set (Fin 3)) :
    pfunIdOn S ∈ (pfunConstellation (Fin 3)).projections :=
  ⟨pfunIdOn S, by rw [pfunConstellation_dom, dom_pfunIdOn]⟩
private lemma two_mem_ran_of_mem {x : Fin 3 →. Fin 3} (hx : x = g ∨ x = a ∨ x = b) :
    (2 : Fin 3) ∈ x.ran := by
  rcases hx with rfl | rfl | rfl <;> simp [ran_pfunIdOn, a_ran, b_ran]
end Counterexample410

/-- Five-element subconstellation $P = \{f, i, g, a, b\} \subseteq \mathcal{C}_{\mathrm{Fin}\,3}$
with $f = \{(0,0)\}$, $i = \{(0,0),(1,1)\}$, $g = \{(2,2)\}$, $a = \{(0,2)\}$, and
$b = \{(0,2),(1,2)\}$. -/
noncomputable def counterexample410Subconstellation :
    Subconstellation (pfunConstellation (Fin 3)) where
  carrier := {Counterexample410.f, Counterexample410.i, Counterexample410.g,
    Counterexample410.a, Counterexample410.b}
  mul_mem' := by
    open Counterexample410 in
    intro x y hxy hx hy; rcases hy with rfl | rfl | rfl | rfl | rfl
    · rw [(pfunConstellation (Fin 3)).mul_right_of_mem_projections (proj_mem _) hxy]; exact hx
    · rw [(pfunConstellation (Fin 3)).mul_right_of_mem_projections (proj_mem _) hxy]; exact hx
    · rw [(pfunConstellation (Fin 3)).mul_right_of_mem_projections (proj_mem _) hxy]; exact hx
    · have hsub : x.ran ⊆ ({0} : Set (Fin 3)) := a_dom ▸ pfunConstellation_comp_iff.mp hxy
      rcases hx with rfl | rfl | hgab
      · have hd : f = (pfunConstellation (Fin 3)).dom a := by rw [pfunConstellation_dom, a_dom]
        simp only [hd, Constellation.mul_dom_self]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact absurd (@hsub 1 (by rw [ran_pfunIdOn]; simp)) not_one_mem_zero
      · exact absurd (hsub (two_mem_ran_of_mem hgab)) not_two_mem_zero
    · have hsub : x.ran ⊆ ({0, 1} : Set (Fin 3)) := b_dom ▸ pfunConstellation_comp_iff.mp hxy
      rcases hx with rfl | rfl | hgab
      · rw [pfunConstellation_mul hxy, b_comp_f]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [pfunConstellation_mul hxy, b_comp_i]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact absurd (hsub (two_mem_ran_of_mem hgab)) not_two_mem_zero_one
  dom_mem' := by
    open Counterexample410 in
    intro x hx; rw [pfunConstellation_dom]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [dom_pfunIdOn, a_dom, b_dom]

/-- Five-element range-closed subconstellation of $\mathcal{C}_{\mathrm{Fin}\,3}$ that is right
cancellative yet not strongly right cancellative. -/
noncomputable def counterexample410 :
    ConstellationWithRange counterexample410Subconstellation :=
  counterexample410Subconstellation.toConstellationWithRange
    (𝒬 := pfunConstellationWithRange (Fin 3)) (by
      open Counterexample410 in
      intro x hx; rw [pfunConstellationWithRange_ran]
      change x ∈ ({f, i, g, a, b} : Set (Fin 3 →. Fin 3)) at hx
      change pfunIdOn x.ran ∈ ({f, i, g, a, b} : Set (Fin 3 →. Fin 3))
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [ran_pfunIdOn, a_ran, b_ran])

private lemma counterexample410_mem_projections_of_comp_nonproj
    {s u : counterexample410Subconstellation}
    (hu : u ∉ counterexample410.projections) (hsu : counterexample410.Comp s u) :
    s ∈ counterexample410.projections := by
  open Counterexample410 in
  have hu' : (u : Fin 3 →. Fin 3) ∉ (pfunConstellation (Fin 3)).projections := fun h ↦
    hu ((counterexample410Subconstellation.mem_toConstellation_projections_iff).mpr h)
  have hsub : s.1.ran ⊆ u.1.Dom := pfunConstellation_comp_iff.mp
    ((counterexample410Subconstellation.toConstellation_comp_iff).mp hsu)
  have hu_mem : u.1 ∈ ({f, i, g, a, b} : Set (Fin 3 →. Fin 3)) := u.2
  have hs_mem : s.1 ∈ ({f, i, g, a, b} : Set (Fin 3 →. Fin 3)) := s.2
  have hudom : u.1.Dom ⊆ ({0, 1} : Set (Fin 3)) := by
    rcases hu_mem with hu1 | hu1 | hu1 | hu1 | hu1
    · exact absurd (hu1 ▸ proj_mem {0}) hu'
    · exact absurd (hu1 ▸ proj_mem {0, 1}) hu'
    · exact absurd (hu1 ▸ proj_mem {2}) hu'
    · rw [hu1, a_dom]; intro z hz; exact Or.inl hz
    · rw [hu1, b_dom]
  change s ∈ counterexample410Subconstellation.toConstellation.projections
  rw [counterexample410Subconstellation.mem_toConstellation_projections_iff]
  rcases hs_mem with hs1 | hs1 | hs1 | hs1 | hs1
  · exact hs1 ▸ proj_mem {0}
  · exact hs1 ▸ proj_mem {0, 1}
  · exact hs1 ▸ proj_mem {2}
  · exact absurd (hudom (hsub (two_mem_ran_of_mem (Or.inr (Or.inl hs1))))) not_two_mem_zero_one
  · exact absurd (hudom (hsub (two_mem_ran_of_mem (Or.inr (Or.inr hs1))))) not_two_mem_zero_one

/-- `counterexample410` is right cancellative as a constellation. -/
theorem counterexample410_right_cancel :
    ∀ ⦃a b c : counterexample410Subconstellation⦄
      (h₁ : counterexample410.Comp a c) (h₂ : counterexample410.Comp b c),
      counterexample410.mul a c h₁ = counterexample410.mul b c h₂ → a = b := by
  intro a b c h₁ h₂ heq; by_cases hc : c ∈ counterexample410.projections
  · rwa [counterexample410.mul_right_of_mem_projections hc h₁,
      counterexample410.mul_right_of_mem_projections hc h₂] at heq
  · have ha := counterexample410_mem_projections_of_comp_nonproj hc h₁
    have hb := counterexample410_mem_projections_of_comp_nonproj hc h₂
    have hdom := congrArg counterexample410.dom heq
    rwa [counterexample410.dom_mul h₁, counterexample410.dom_mul h₂,
      counterexample410.dom_eq_self_iff_mem_projections.mpr ha,
      counterexample410.dom_eq_self_iff_mem_projections.mpr hb] at hdom

/-- `counterexample410` is not strongly right cancellative: `R(f · b) = g = R(i · b)` whereas
`f ≠ i`. -/
theorem not_isStronglyRightCancellative_counterexample410 :
    ¬ counterexample410.IsStronglyRightCancellative := by
  open Counterexample410 in
  intro hsrc; rw [ConstellationWithRange.isStronglyRightCancellative_iff] at hsrc
  let fElem : counterexample410Subconstellation := ⟨f, Or.inl rfl⟩
  let iElem : counterexample410Subconstellation := ⟨i, Or.inr (Or.inl rfl)⟩
  let bElem : counterexample410Subconstellation := ⟨b, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hf_proj : fElem ∈ counterexample410.projections :=
    (counterexample410Subconstellation.mem_toConstellation_projections_iff).mpr (proj_mem {0})
  have hi_proj : iElem ∈ counterexample410.projections :=
    (counterexample410Subconstellation.mem_toConstellation_projections_iff).mpr (proj_mem {0, 1})
  have hfb : counterexample410.Comp fElem bElem := by
    change counterexample410Subconstellation.toConstellation.Comp fElem bElem
    rw [counterexample410Subconstellation.toConstellation_comp_iff, pfunConstellation_comp_iff,
      ran_pfunIdOn, b_dom]; intro _ hz; exact Or.inl hz
  have hib : counterexample410.Comp iElem bElem := by
    change counterexample410Subconstellation.toConstellation.Comp iElem bElem
    rw [counterexample410Subconstellation.toConstellation_comp_iff, pfunConstellation_comp_iff,
      ran_pfunIdOn, b_dom]
  have hran_eq : counterexample410.ran (counterexample410.mul fElem bElem hfb) =
      counterexample410.ran (counterexample410.mul iElem bElem hib) := by
    apply Subtype.ext
    change pfunIdOn (counterexample410Subconstellation.toConstellation.mul fElem bElem hfb :
        Fin 3 →. Fin 3).ran =
      pfunIdOn (counterexample410Subconstellation.toConstellation.mul iElem bElem hib :
        Fin 3 →. Fin 3).ran
    rw [counterexample410Subconstellation.toConstellation_coe_mul hfb,
      counterexample410Subconstellation.toConstellation_coe_mul hib,
      pfunConstellation_mul, pfunConstellation_mul, b_comp_f, b_comp_i, a_ran, b_ran]
  have hdom_eq : f.Dom = i.Dom :=
    congrArg (fun x : counterexample410Subconstellation ↦ x.1.Dom)
      (hsrc.2 hf_proj hi_proj hfb hib hran_eq)
  rw [dom_pfunIdOn, dom_pfunIdOn] at hdom_eq; exact not_one_mem_zero (by rw [hdom_eq]; simp)

end Cancellativity

/-! ### 5. Correspondence with Ordered Categories with Restrictions -/

section Correspondence
namespace ConstellationWithRange
variable {Q : Type u} (𝒬 : ConstellationWithRange Q)

/-- Derived partial category composition `s ∘ t` on a constellation with range `𝒬`, defined iff
`R(s) = D(t)` and then equal to `s · t`. -/
noncomputable def derivedComp? (s t : Q) : Option Q := by
  classical exact if 𝒬.ran s = 𝒬.dom t then 𝒬.mul? s t else none
private lemma derivedComp?_isSome_iff {s t : Q} :
    (𝒬.derivedComp? s t).isSome ↔ 𝒬.ran s = 𝒬.dom t := by
  classical dsimp [derivedComp?]; split_ifs with h
  · exact iff_of_true (𝒬.comp_of_ran_eq_dom h) h
  · exact iff_of_false (by simp) h
private lemma derivedComp?_of_ran_eq_dom {s t : Q} (h : 𝒬.ran s = 𝒬.dom t) :
    𝒬.derivedComp? s t = 𝒬.mul? s t := by classical exact ite_eq_left h
private lemma derivedComp?_eq_none_of_ne {s t : Q} (h : 𝒬.ran s ≠ 𝒬.dom t) :
    𝒬.derivedComp? s t = none := by classical exact ite_eq_right h
private lemma isTwoSidedIdentity_derivedComp?_of_mem_projections {e : Q} (he : e ∈ 𝒬.projections) :
    IsTwoSidedIdentity 𝒬.derivedComp? e := by
  rw [isTwoSidedIdentity_iff, isLeftIdentity_iff, isRightIdentity_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hre := (𝒬.derivedComp?_isSome_iff).mp hx
    rw [𝒬.derivedComp?_of_ran_eq_dom hre]; rw [𝒬.ran_eq_self_of_mem_projections he] at hre
    rw [hre]; exact 𝒬.mul?_dom_self x
  · have hrx := (𝒬.derivedComp?_isSome_iff).mp hx; rw [𝒬.derivedComp?_of_ran_eq_dom hrx]
    exact 𝒬.mul?_right_of_mem_projections he (𝒬.comp_of_ran_eq_dom hrx)

/-- Derived object-free category on a constellation with range `𝒬`. -/
noncomputable def toObjFreeCategory : ObjFreeCategory Q where
  comp? := 𝒬.derivedComp?
  comp?_assoc := by
    intro x y z; by_cases hxy : 𝒬.ran x = 𝒬.dom y
    · have hxy_c := 𝒬.comp_of_ran_eq_dom hxy
      rw [𝒬.derivedComp?_of_ran_eq_dom hxy, 𝒬.mul?_eq_some hxy_c, Option.bind_some]
      by_cases hyz : 𝒬.ran y = 𝒬.dom z
      · have hyz_c := 𝒬.comp_of_ran_eq_dom hyz
        have hdom_yz : 𝒬.ran x = 𝒬.dom (𝒬.mul y z hyz_c) := by rw [𝒬.dom_mul hyz_c]; exact hxy
        have hran_xy : 𝒬.ran (𝒬.mul x y hxy_c) = 𝒬.dom z := by
          rw [𝒬.ran_mul_of_ran_eq_dom hxy hxy_c]; exact hyz
        rw [𝒬.derivedComp?_of_ran_eq_dom hyz, 𝒬.mul?_eq_some hyz_c, Option.bind_some,
          𝒬.derivedComp?_of_ran_eq_dom hdom_yz, 𝒬.derivedComp?_of_ran_eq_dom hran_xy,
          𝒬.mul?_eq_some (𝒬.comp_mul_right hxy_c hyz_c),
          𝒬.mul?_eq_some (𝒬.comp_mul_left hxy_c hyz_c), 𝒬.mul_assoc hxy_c hyz_c]
      · rw [𝒬.derivedComp?_eq_none_of_ne hyz,
          𝒬.derivedComp?_eq_none_of_ne (by rw [𝒬.ran_mul_of_ran_eq_dom hxy hxy_c]; exact hyz),
          Option.bind_none]
    · rw [𝒬.derivedComp?_eq_none_of_ne hxy, Option.bind_none]
      by_cases hyz : 𝒬.ran y = 𝒬.dom z
      · have hyz_c := 𝒬.comp_of_ran_eq_dom hyz
        rw [𝒬.derivedComp?_of_ran_eq_dom hyz, 𝒬.mul?_eq_some hyz_c, Option.bind_some,
          𝒬.derivedComp?_eq_none_of_ne (by rw [𝒬.dom_mul hyz_c]; exact hxy)]
      · rw [𝒬.derivedComp?_eq_none_of_ne hyz, Option.bind_none]
  comp_assoc := by
    intro x y z hxy hyz
    have hyz' := (𝒬.derivedComp?_isSome_iff).mp hyz; have hyz_c := 𝒬.comp_of_ran_eq_dom hyz'
    rw [𝒬.derivedComp?_of_ran_eq_dom hyz', 𝒬.mul?_eq_some hyz_c, Option.bind_some]
    exact (𝒬.derivedComp?_isSome_iff).mpr (by
      rw [𝒬.dom_mul hyz_c]; exact (𝒬.derivedComp?_isSome_iff).mp hxy)
  exists_id := by
    intro x; exact
      ⟨⟨𝒬.dom x, 𝒬.isTwoSidedIdentity_derivedComp?_of_mem_projections (𝒬.dom_mem_projections x),
          (𝒬.derivedComp?_isSome_iff).mpr (𝒬.ran_dom x)⟩,
        ⟨𝒬.ran x, 𝒬.isTwoSidedIdentity_derivedComp?_of_mem_projections (𝒬.ran_mem_projections x),
          (𝒬.derivedComp?_isSome_iff).mpr (𝒬.dom_ran x).symm⟩⟩

private lemma toObjFreeCategory_dom_eq (s : Q) : 𝒬.toObjFreeCategory.dom s = 𝒬.dom s :=
  (𝒬.toObjFreeCategory.dom_unique
    (𝒬.isTwoSidedIdentity_derivedComp?_of_mem_projections (𝒬.dom_mem_projections s))
    ((𝒬.derivedComp?_isSome_iff).mpr (𝒬.ran_dom s))).symm
private lemma toObjFreeCategory_ran_eq (s : Q) : 𝒬.toObjFreeCategory.ran s = 𝒬.ran s :=
  (𝒬.toObjFreeCategory.ran_unique
    (𝒬.isTwoSidedIdentity_derivedComp?_of_mem_projections (𝒬.ran_mem_projections s))
    ((𝒬.derivedComp?_isSome_iff).mpr (𝒬.dom_ran s).symm)).symm
private lemma toObjFreeCategory_isIdentity_iff {e : Q} :
    𝒬.toObjFreeCategory.IsIdentity e ↔ e ∈ 𝒬.projections := by
  rw [← 𝒬.toObjFreeCategory.mem_identities_iff, 𝒬.toObjFreeCategory.identities_eq_range_dom,
    Constellation.projections_def]
  simp only [Set.mem_range, toObjFreeCategory_dom_eq]
private lemma toObjFreeCategory_comp_eq_mul {s t : Q} (h : 𝒬.toObjFreeCategory.Comp s t)
    (hst : 𝒬.Comp s t := 𝒬.comp_of_ran_eq_dom (𝒬.derivedComp?_isSome_iff.mp h)) :
    𝒬.toObjFreeCategory.comp s t h = 𝒬.mul s t hst := by
  apply 𝒬.toObjFreeCategory.comp_eq_of_comp?_eq_some _ h
  change 𝒬.derivedComp? s t = some (𝒬.mul s t hst)
  rw [𝒬.derivedComp?_of_ran_eq_dom (𝒬.derivedComp?_isSome_iff.mp h)]; exact 𝒬.mul?_eq_some hst

/-- Derived ordered category with restrictions ${\bf C}(\mathcal{Q})$ associated with a
constellation with range `𝒬`, where `s ∘ t = s · t` iff `R(s) = D(t)`, `≤` is `𝒬.NatLE`, and
`e | s = e · s`. -/
noncomputable def toOrderedCatWithRestrictions : OrderedCatWithRestrictions Q where
  toObjFreeCategory := 𝒬.toObjFreeCategory
  toPartialOrder := 𝒬.partialOrderOfIsNormal 𝒬.isNormal
  dom_mono := by
    intro x y hxy; simp only [𝒬.toObjFreeCategory_dom_eq]
    exact 𝒬.dom_natLE_dom hxy
  ran_mono := by
    intro x y hxy; simp only [𝒬.toObjFreeCategory_ran_eq]
    exact 𝒬.ran_natLE_ran hxy
  comp_mono := by
    intro x₁ x₂ y₁ y₂ h₁ h₂ hx hy
    have h₁' := 𝒬.comp_of_ran_eq_dom (𝒬.derivedComp?_isSome_iff.mp h₁)
    have h₂' := 𝒬.comp_of_ran_eq_dom (𝒬.derivedComp?_isSome_iff.mp h₂)
    change 𝒬.NatLE (𝒬.toObjFreeCategory.comp x₁ y₁ h₁) (𝒬.toObjFreeCategory.comp x₂ y₂ h₂)
    rw [𝒬.toObjFreeCategory_comp_eq_mul h₁ h₁', 𝒬.toObjFreeCategory_comp_eq_mul h₂ h₂',
      𝒬.natLE_iff_mul?_dom, 𝒬.dom_mul h₁']
    have hx_m := 𝒬.natLE_iff_mul?_dom.mp hx; have hy_m := 𝒬.natLE_iff_mul?_dom.mp hy
    have hx_c : 𝒬.Comp (𝒬.dom x₁) x₂ := 𝒬.comp_iff_isSome.mpr (by rw [hx_m]; rfl)
    have hy_c : 𝒬.Comp (𝒬.dom y₁) y₂ := 𝒬.comp_iff_isSome.mpr (by rw [hy_m]; rfl)
    have hx₁_dy₁ : 𝒬.mul? x₁ (𝒬.dom y₁) = some x₁ := by
      rw [← 𝒬.derivedComp?_isSome_iff.mp h₁]; exact 𝒬.mul?_self_ran x₁
    have hx₁_dy₁_c : 𝒬.Comp x₁ (𝒬.dom y₁) := 𝒬.comp_iff_isSome.mpr (by rw [hx₁_dy₁]; rfl)
    calc 𝒬.mul? (𝒬.dom x₁) (𝒬.mul x₂ y₂ h₂')
        = (𝒬.mul? x₂ y₂).bind (𝒬.mul? (𝒬.dom x₁) ·) := by
          rw [𝒬.mul?_eq_some h₂', Option.bind_some]
      _ = (𝒬.mul? (𝒬.dom x₁) x₂).bind (𝒬.mul? · y₂) :=
          (𝒬.bind_left_eq_of_bind_right_isSome (𝒬.comp_assoc hx_c h₂')).symm
      _ = 𝒬.mul? x₁ y₂ := by rw [hx_m, Option.bind_some]
      _ = (𝒬.mul? x₁ (𝒬.dom y₁)).bind (𝒬.mul? · y₂) := by rw [hx₁_dy₁, Option.bind_some]
      _ = (𝒬.mul? (𝒬.dom y₁) y₂).bind (𝒬.mul? x₁ ·) :=
          𝒬.bind_left_eq_of_bind_right_isSome (𝒬.comp_assoc hx₁_dy₁_c hy_c)
      _ = some (𝒬.mul x₁ y₁ h₁') := by rw [hy_m, Option.bind_some, 𝒬.mul?_eq_some h₁']
  eq_of_dom_ran_le := by
    intro x y hd _ hxy; simp only [𝒬.toObjFreeCategory_dom_eq] at hd
    have hm := 𝒬.natLE_iff_mul?_dom.mp hxy; rw [hd, 𝒬.mul?_dom_self y] at hm
    exact Option.some.inj hm.symm
  existsUnique_restrict := by
    intro e s he hle
    have he' : e ∈ 𝒬.projections := 𝒬.toObjFreeCategory_isIdentity_iff.mp he
    have hle' : 𝒬.NatLE e (𝒬.dom s) := by
      change 𝒬.NatLE e (𝒬.toObjFreeCategory.dom s) at hle; rwa [𝒬.toObjFreeCategory_dom_eq] at hle
    have hes : 𝒬.Comp e s := 𝒬.comp_iff_comp_dom.mpr
      ((𝒬.natLE_projections_iff_comp he' (𝒬.dom_mem_projections s)).mp hle')
    refine ⟨𝒬.mul e s hes, ⟨⟨e, he', 𝒬.mul?_eq_some hes⟩, ?_⟩, fun y ⟨hys, hyd⟩ ↦ ?_⟩
    · simp only [𝒬.toObjFreeCategory_dom_eq, 𝒬.dom_mul hes]
      exact 𝒬.dom_eq_self_iff_mem_projections.mpr he'
    · simp only [𝒬.toObjFreeCategory_dom_eq] at hyd
      have hm := 𝒬.natLE_iff_mul?_dom.mp hys; rw [hyd] at hm
      exact (𝒬.mul_eq_of_mul?_eq_some hm hes).symm

@[simp, grind =] theorem toOrderedCatWithRestrictions_dom (s : Q) :
    𝒬.toOrderedCatWithRestrictions.dom s = 𝒬.dom s := 𝒬.toObjFreeCategory_dom_eq s
@[simp, grind =] theorem toOrderedCatWithRestrictions_ran (s : Q) :
    𝒬.toOrderedCatWithRestrictions.ran s = 𝒬.ran s := 𝒬.toObjFreeCategory_ran_eq s
theorem toOrderedCatWithRestrictions_le_iff {s t : Q} :
    𝒬.toOrderedCatWithRestrictions.le s t ↔ 𝒬.NatLE s t := Iff.rfl
@[simp, grind =] theorem toOrderedCatWithRestrictions_isIdentity_iff {e : Q} :
    𝒬.toOrderedCatWithRestrictions.IsIdentity e ↔ e ∈ 𝒬.projections :=
  𝒬.toObjFreeCategory_isIdentity_iff
@[simp, grind =] theorem toOrderedCatWithRestrictions_comp_iff {s t : Q} :
    𝒬.toOrderedCatWithRestrictions.Comp s t ↔ 𝒬.ran s = 𝒬.dom t := 𝒬.derivedComp?_isSome_iff
theorem toOrderedCatWithRestrictions_comp_eq_mul {s t : Q}
    (h : 𝒬.toOrderedCatWithRestrictions.Comp s t)
    (hst : 𝒬.Comp s t := 𝒬.comp_of_ran_eq_dom (𝒬.toOrderedCatWithRestrictions_comp_iff.mp h)) :
    𝒬.toOrderedCatWithRestrictions.comp s t h = 𝒬.mul s t hst :=
  𝒬.toObjFreeCategory_comp_eq_mul h hst

/-- In ${\bf C}(\mathcal{Q})$, the restriction `e | s` equals the constellation product `e · s`. -/
theorem toOrderedCatWithRestrictions_restrict_eq (e s : Q)
    (he : 𝒬.toOrderedCatWithRestrictions.IsIdentity e)
    (hle : 𝒬.toOrderedCatWithRestrictions.le e (𝒬.toOrderedCatWithRestrictions.dom s))
    (hes : 𝒬.Comp e s := 𝒬.comp_iff_comp_dom.mpr
      ((𝒬.natLE_projections_iff_comp (𝒬.toOrderedCatWithRestrictions_isIdentity_iff.mp he)
        (𝒬.dom_mem_projections s)).mp
        ((𝒬.toOrderedCatWithRestrictions_dom s) ▸
          (𝒬.toOrderedCatWithRestrictions_le_iff.mp hle)))) :
    𝒬.toOrderedCatWithRestrictions.restrict e s he hle = 𝒬.mul e s hes := by
  symm; refine 𝒬.toOrderedCatWithRestrictions.restrict_unique he hle
    ⟨e, 𝒬.toOrderedCatWithRestrictions_isIdentity_iff.mp he, 𝒬.mul?_eq_some hes⟩ ?_
  rw [𝒬.toOrderedCatWithRestrictions_dom, 𝒬.dom_mul hes]
  exact 𝒬.dom_eq_self_iff_mem_projections.mpr
    (𝒬.toOrderedCatWithRestrictions_isIdentity_iff.mp he)

/-- ${\bf C}(\mathcal{Q})$ is left cancellative as an ordered category with restrictions if and
only if $\mathcal{Q}$ is left cancellative as a constellation with range. -/
theorem isLeftCancellative_toOrderedCatWithRestrictions_iff :
    𝒬.toOrderedCatWithRestrictions.IsLeftCancellative ↔ 𝒬.IsLeftCancellative := by
  rw [OrderedCatWithRestrictions.isLeftCancellative_iff,
    ConstellationWithRange.isLeftCancellative_iff]
  refine ⟨fun hC a b c h₁ h₂ heq ↦ ?_, fun hQ a b c h₁ h₂ heq ↦ ?_⟩
  · let hr₁ := 𝒬.comp_iff_comp_ran_left.mp h₁; let hr₂ := 𝒬.comp_iff_comp_ran_left.mp h₂
    have hc₁ : 𝒬.toOrderedCatWithRestrictions.Comp a (𝒬.mul (𝒬.ran a) b hr₁) := by
      rw [𝒬.toOrderedCatWithRestrictions_comp_iff, 𝒬.dom_mul hr₁, 𝒬.dom_ran]
    have hc₂ : 𝒬.toOrderedCatWithRestrictions.Comp a (𝒬.mul (𝒬.ran a) c hr₂) := by
      rw [𝒬.toOrderedCatWithRestrictions_comp_iff, 𝒬.dom_mul hr₂, 𝒬.dom_ran]
    apply hC hc₁ hc₂
    rw [𝒬.toOrderedCatWithRestrictions_comp_eq_mul hc₁ (𝒬.comp_mul_right (𝒬.comp_self_ran a) hr₁),
      𝒬.toOrderedCatWithRestrictions_comp_eq_mul hc₂ (𝒬.comp_mul_right (𝒬.comp_self_ran a) hr₂),
      𝒬.mul_assoc (𝒬.comp_self_ran a) hr₁, 𝒬.mul_assoc (𝒬.comp_self_ran a) hr₂]
    apply Option.some.inj
    rw [← 𝒬.mul?_eq_some (𝒬.comp_mul_left (𝒬.comp_self_ran a) hr₁),
      ← 𝒬.mul?_eq_some (𝒬.comp_mul_left (𝒬.comp_self_ran a) hr₂),
      𝒬.mul_self_ran a, 𝒬.mul?_eq_some h₁, 𝒬.mul?_eq_some h₂, heq]
  · have hran_b := 𝒬.toOrderedCatWithRestrictions_comp_iff.mp h₁
    have hran_c := 𝒬.toOrderedCatWithRestrictions_comp_iff.mp h₂
    have h₁' := 𝒬.comp_of_ran_eq_dom hran_b; have h₂' := 𝒬.comp_of_ran_eq_dom hran_c
    have hm : 𝒬.mul a b h₁' = 𝒬.mul a c h₂' := by
      rwa [𝒬.toOrderedCatWithRestrictions_comp_eq_mul h₁ h₁',
        𝒬.toOrderedCatWithRestrictions_comp_eq_mul h₂ h₂'] at heq
    have hrc := hQ a h₁' h₂' hm
    have hb_eq : 𝒬.mul (𝒬.ran a) b (𝒬.comp_iff_comp_ran_left.mp h₁') = b :=
      𝒬.mul_eq_of_mul?_eq_some (by rw [hran_b]; exact 𝒬.mul?_dom_self b) _
    have hc_eq : 𝒬.mul (𝒬.ran a) c (𝒬.comp_iff_comp_ran_left.mp h₂') = c :=
      𝒬.mul_eq_of_mul?_eq_some (by rw [hran_c]; exact 𝒬.mul?_dom_self c) _
    rwa [hb_eq, hc_eq] at hrc

end ConstellationWithRange

namespace OrderedCatWithRestrictions
variable {C : Type u} (𝒞 : OrderedCatWithRestrictions C)

private lemma ext_comp?_le {𝒞₁ 𝒞₂ : OrderedCatWithRestrictions C}
    (hc : 𝒞₁.comp? = 𝒞₂.comp?) (hle : ∀ x y : C, 𝒞₁.le x y ↔ 𝒞₂.le x y) : 𝒞₁ = 𝒞₂ := by
  have hcat : 𝒞₁.toObjFreeCategory = 𝒞₂.toObjFreeCategory := ObjFreeCategory.ext hc
  have hpo : 𝒞₁.toPartialOrder = 𝒞₂.toPartialOrder := PartialOrder.ext hle
  rcases 𝒞₁ with ⟨cat₁, po₁, _, _, _, _, _⟩; rcases 𝒞₂ with ⟨cat₂, po₂, _, _, _, _, _⟩
  dsimp only at hcat hpo; subst hcat; subst hpo; rfl
private lemma restrict_congr_left {e₁ e₂ x : C} (heq : e₁ = e₂)
    (he₁ : 𝒞.IsIdentity e₁) (hle₁ : 𝒞.le e₁ (𝒞.dom x))
    (he₂ : 𝒞.IsIdentity e₂) (hle₂ : 𝒞.le e₂ (𝒞.dom x)) :
    𝒞.restrict e₁ x he₁ hle₁ = 𝒞.restrict e₂ x he₂ hle₂ := by subst heq; rfl

/-- Constellation partial product `s · t := s ∘ (R(s) | t)` on an ordered category with
restrictions `𝒞`, defined iff `R(s) ≤ D(t)`. -/
noncomputable def qMul? (s t : C) : Option C := by
  classical
  exact if h : 𝒞.le (𝒞.ran s) (𝒞.dom t) then
    some (𝒞.comp s (𝒞.restrict (𝒞.ran s) t (𝒞.isIdentity_ran s) h)
      (𝒞.comp_iff_ran_eq_dom.mpr (𝒞.dom_restrict (𝒞.ran s) t (𝒞.isIdentity_ran s) h).symm))
  else none

private lemma qMul?_of_le {s t : C} (h : 𝒞.le (𝒞.ran s) (𝒞.dom t)) :
    𝒞.qMul? s t =
      some (𝒞.comp s (𝒞.restrict (𝒞.ran s) t (𝒞.isIdentity_ran s) h)
        (𝒞.comp_iff_ran_eq_dom.mpr (𝒞.dom_restrict (𝒞.ran s) t (𝒞.isIdentity_ran s) h).symm)) := by
  classical exact dite_eq_left h
private lemma qMul?_of_not_le {s t : C} (h : ¬ 𝒞.le (𝒞.ran s) (𝒞.dom t)) :
    𝒞.qMul? s t = none := by classical exact dite_eq_right h
private lemma qMul?_isSome_iff {s t : C} :
    (𝒞.qMul? s t).isSome ↔ 𝒞.le (𝒞.ran s) (𝒞.dom t) := by
  classical dsimp [qMul?]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by simp) h
private lemma qMul?_of_isIdentity_left {e t : C} (he : 𝒞.IsIdentity e)
    (hle : 𝒞.le e (𝒞.dom t)) :
    𝒞.qMul? e t = some (𝒞.restrict e t he hle) := by
  have hle' : 𝒞.le (𝒞.ran e) (𝒞.dom t) := (𝒞.ran_eq_of_isIdentity he).symm ▸ hle
  rw [𝒞.qMul?_of_le hle']; congr 1; rw [𝒞.comp_left_of_isIdentity he]
  exact restrict_congr_left 𝒞 (𝒞.ran_eq_of_isIdentity he) (𝒞.isIdentity_ran e) hle' he hle
private lemma isRightIdentity_qMul?_of_isIdentity {e : C} (he : 𝒞.IsIdentity e) :
    IsRightIdentity 𝒞.qMul? e := by
  rw [isRightIdentity_iff]; intro x hx; have hle := (qMul?_isSome_iff 𝒞).mp hx
  rw [qMul?_of_le 𝒞 hle]; congr 1
  have hres := 𝒞.restrict_of_isIdentity (𝒞.isIdentity_ran x) he hle
  exact (𝒞.comp_eq_iff _).mpr (by rw [hres]; exact 𝒞.comp?_self_ran x)

/-- Underlying constellation of ${\bf Q}(\mathcal{C})$ on an ordered category with restrictions
`𝒞`. -/
noncomputable def toConstellation : Constellation C where
  mul? := 𝒞.qMul?
  mul?_assoc_of_right := by
    intro x y z w hw; by_cases hyz : 𝒞.le (𝒞.ran y) (𝒞.dom z)
    · rw [qMul?_of_le 𝒞 hyz, Option.bind_some] at hw
      set ryz := 𝒞.restrict (𝒞.ran y) z (𝒞.isIdentity_ran y) hyz
      have hryz_c : 𝒞.Comp y ryz := 𝒞.comp_iff_ran_eq_dom.mpr (𝒞.dom_restrict _ _ _ _).symm
      set yz := 𝒞.comp y ryz hryz_c
      by_cases hx_yz : 𝒞.le (𝒞.ran x) (𝒞.dom yz)
      · rw [qMul?_of_le 𝒞 hx_yz] at hw
        have hxy : 𝒞.le (𝒞.ran x) (𝒞.dom y) := by
          simpa only [yz, 𝒞.dom_comp hryz_c] using hx_yz
        set rxy := 𝒞.restrict (𝒞.ran x) y (𝒞.isIdentity_ran x) hxy
        have hrxy_c : 𝒞.Comp x rxy := 𝒞.comp_iff_ran_eq_dom.mpr (𝒞.dom_restrict _ _ _ _).symm
        set xy := 𝒞.comp x rxy hrxy_c
        have hran_xy : 𝒞.ran xy = 𝒞.ran rxy := 𝒞.ran_comp hrxy_c
        have hrxy_le_ry := 𝒞.ran_mono (𝒞.restrict_le (𝒞.ran x) y (𝒞.isIdentity_ran x) hxy)
        have hxy_z : 𝒞.le (𝒞.ran xy) (𝒞.dom z) := hran_xy ▸ 𝒞.le_trans _ _ _ hrxy_le_ry hyz
        rw [qMul?_of_le 𝒞 hxy, Option.bind_some, qMul?_of_le 𝒞 hxy_z, ← Option.some.inj hw,
          ← 𝒞.comp?_eq_some, ← 𝒞.comp?_eq_some]
        have hrc := 𝒞.restrict_comp hryz_c (𝒞.isIdentity_ran x) hx_yz; dsimp only at hrc
        set r_iter := 𝒞.restrict (𝒞.ran rxy) ryz (𝒞.isIdentity_ran rxy)
          (𝒞.le_trans _ _ _ hrxy_le_ry
            (by rw [𝒞.comp_iff_ran_eq_dom.mp hryz_c]; exact 𝒞.le_refl _))
        have hr_iter : r_iter = 𝒞.restrict (𝒞.ran xy) z (𝒞.isIdentity_ran xy) hxy_z := by
          dsimp [r_iter]
          rw [𝒞.restrict_restrict (𝒞.isIdentity_ran rxy) (𝒞.isIdentity_ran y) hyz hrxy_le_ry]
          exact restrict_congr_left 𝒞 hran_xy.symm (𝒞.isIdentity_ran rxy) _
            (𝒞.isIdentity_ran xy) hxy_z
        have hrxy_iter : 𝒞.Comp rxy r_iter :=
          𝒞.comp_iff_ran_eq_dom.mpr (𝒞.dom_restrict (𝒞.ran rxy) ryz _ _).symm
        calc 𝒞.comp? xy (𝒞.restrict (𝒞.ran xy) z (𝒞.isIdentity_ran xy) hxy_z)
            = 𝒞.comp? xy r_iter := congrArg (𝒞.comp? xy) hr_iter.symm
          _ = (𝒞.comp? x rxy).bind (𝒞.comp? · r_iter) := by
              rw [𝒞.comp?_eq_some hrxy_c, Option.bind_some]
          _ = (𝒞.comp? rxy r_iter).bind (𝒞.comp? x ·) := (𝒞.comp?_assoc x rxy r_iter).symm
          _ = 𝒞.comp? x (𝒞.comp rxy r_iter hrxy_iter) := by
              rw [𝒞.comp?_eq_some hrxy_iter, Option.bind_some]
          _ = 𝒞.comp? x (𝒞.restrict (𝒞.ran x) yz (𝒞.isIdentity_ran x) hx_yz) :=
              congrArg (𝒞.comp? x) hrc.symm
      · rw [qMul?_of_not_le 𝒞 hx_yz] at hw; simp at hw
    · rw [qMul?_of_not_le 𝒞 hyz] at hw; simp at hw
  comp_assoc := by
    intro x y z hxy hyz
    rw [qMul?_of_le 𝒞 ((qMul?_isSome_iff 𝒞).mp hyz), Option.bind_some]
    exact (qMul?_isSome_iff 𝒞).mpr (by rw [𝒞.dom_comp]; exact (qMul?_isSome_iff 𝒞).mp hxy)
  existsUnique_dom := by
    intro x
    have hdx_x : 𝒞.qMul? (𝒞.dom x) x = some x := by
      rw [qMul?_of_isIdentity_left 𝒞 (𝒞.isIdentity_dom x) (𝒞.le_refl _), 𝒞.restrict_dom]
    refine ⟨𝒞.dom x, ⟨isRightIdentity_qMul?_of_isIdentity 𝒞 (𝒞.isIdentity_dom x), hdx_x⟩,
      fun e ⟨he_ri, hex⟩ ↦ ?_⟩
    have hde_e : 𝒞.qMul? (𝒞.dom e) e = some e := by
      rw [qMul?_of_isIdentity_left 𝒞 (𝒞.isIdentity_dom e) (𝒞.le_refl _), 𝒞.restrict_dom]
    have he_id : 𝒞.IsIdentity e :=
      Option.some.inj ((he_ri (𝒞.dom e) (by rw [hde_e]; rfl)).symm.trans hde_e) ▸ 𝒞.isIdentity_dom e
    have hle := (qMul?_isSome_iff 𝒞).mp (by rw [hex]; rfl); rw [qMul?_of_le 𝒞 hle] at hex
    have hdom_x := congrArg 𝒞.dom (Option.some.inj hex)
    rwa [𝒞.dom_comp, 𝒞.dom_eq_of_isIdentity he_id] at hdom_x

private lemma toConstellation_dom_eq (s : C) :
    (OrderedCatWithRestrictions.toConstellation 𝒞).dom s = 𝒞.dom s := by
  symm; apply (OrderedCatWithRestrictions.toConstellation 𝒞).dom_unique
    (isRightIdentity_qMul?_of_isIdentity 𝒞 (𝒞.isIdentity_dom s))
  change 𝒞.qMul? (𝒞.dom s) s = some s
  rw [qMul?_of_isIdentity_left 𝒞 (𝒞.isIdentity_dom s) (𝒞.le_refl _), 𝒞.restrict_dom]
private lemma toConstellation_projections_eq :
    (OrderedCatWithRestrictions.toConstellation 𝒞).projections = 𝒞.identities := by
  rw [Constellation.projections_def, 𝒞.identities_eq_range_dom]
  ext e; simp only [Set.mem_range, toConstellation_dom_eq]
private lemma toConstellation_natLE_iff_le {s t : C} :
    (OrderedCatWithRestrictions.toConstellation 𝒞).NatLE s t ↔ 𝒞.le s t := by
  rw [(OrderedCatWithRestrictions.toConstellation 𝒞).natLE_iff_mul?_dom, toConstellation_dom_eq 𝒞]
  change 𝒞.qMul? (𝒞.dom s) t = some s ↔ 𝒞.le s t
  refine ⟨fun hm ↦ ?_, fun hst ↦ ?_⟩
  · have hle : 𝒞.le (𝒞.dom s) (𝒞.dom t) := by
      have h1 := (qMul?_isSome_iff 𝒞).mp (by rw [hm]; rfl); rwa [𝒞.ran_dom] at h1
    rw [qMul?_of_isIdentity_left 𝒞 (𝒞.isIdentity_dom s) hle] at hm
    rw [← Option.some.inj hm]; exact 𝒞.restrict_le (𝒞.dom s) t (𝒞.isIdentity_dom s) hle
  · rw [qMul?_of_isIdentity_left 𝒞 (𝒞.isIdentity_dom s) (𝒞.dom_mono hst),
      ← 𝒞.eq_restrict_of_le hst]

/-- Normality of the underlying constellation of ${\bf Q}(\mathcal{C})$. -/
theorem isNormal_toConstellation :
    (OrderedCatWithRestrictions.toConstellation 𝒞).IsNormal := by
  rw [(OrderedCatWithRestrictions.toConstellation 𝒞).isNormal_iff_antisymm]; intro s t hst hts
  rw [toConstellation_natLE_iff_le 𝒞] at hst hts; exact 𝒞.le_antisymm s t hst hts

/-- Constellation with range ${\bf Q}(\mathcal{C})$ associated with an ordered category with
restrictions `𝒞`, where `s · t = s ∘ (R(s) | t)` whenever `R(s) ≤ D(t)`. -/
noncomputable def toConstellationWithRange : ConstellationWithRange C where
  toConstellationWithPreRange :=
    ConstellationWithPreRange.ofNormalRan
      (OrderedCatWithRestrictions.toConstellation 𝒞) 𝒞.isNormal_toConstellation 𝒞.ran
      (by
        intro s; rw [toConstellation_projections_eq 𝒞, 𝒞.mem_identities_iff]
        exact 𝒞.isIdentity_ran s)
      (by
        intro s; change (𝒞.qMul? s (𝒞.ran s)).isSome
        rw [qMul?_isSome_iff 𝒞, 𝒞.dom_ran]; exact 𝒞.le_refl _)
      (by
        intro s f hf hsf; rw [toConstellation_natLE_iff_le 𝒞]
        rw [toConstellation_projections_eq 𝒞, 𝒞.mem_identities_iff] at hf
        have hle := (qMul?_isSome_iff 𝒞).mp hsf; rwa [𝒞.dom_eq_of_isIdentity hf] at hle)
  ran_mul_eq := by
    intro s t hst; have hle := (qMul?_isSome_iff 𝒞).mp hst
    have hrt : (OrderedCatWithRestrictions.toConstellation 𝒞).Comp (𝒞.ran s) t :=
      (qMul?_isSome_iff 𝒞).mpr (by rw [𝒞.ran_ran]; exact hle)
    change 𝒞.ran ((OrderedCatWithRestrictions.toConstellation 𝒞).mul s t hst) =
      𝒞.ran ((OrderedCatWithRestrictions.toConstellation 𝒞).mul (𝒞.ran s) t hrt)
    rw [(OrderedCatWithRestrictions.toConstellation 𝒞).mul_eq_of_mul?_eq_some
        (qMul?_of_le 𝒞 hle) hst,
      (OrderedCatWithRestrictions.toConstellation 𝒞).mul_eq_of_mul?_eq_some
        (qMul?_of_isIdentity_left 𝒞 (𝒞.isIdentity_ran s) hle) hrt, 𝒞.ran_comp]

@[simp, grind =] theorem toConstellationWithRange_dom (s : C) :
    𝒞.toConstellationWithRange.dom s = 𝒞.dom s := toConstellation_dom_eq 𝒞 s
@[simp, grind =] theorem toConstellationWithRange_ran (s : C) :
    𝒞.toConstellationWithRange.ran s = 𝒞.ran s := rfl
@[simp, grind =] theorem toConstellationWithRange_natLE_iff {s t : C} :
    𝒞.toConstellationWithRange.NatLE s t ↔ 𝒞.le s t := toConstellation_natLE_iff_le 𝒞
@[simp, grind =] theorem toConstellationWithRange_comp_iff {s t : C} :
    𝒞.toConstellationWithRange.Comp s t ↔ 𝒞.le (𝒞.ran s) (𝒞.dom t) := qMul?_isSome_iff 𝒞

/-- Round-trip identity ${\bf C}({\bf Q}(\mathcal{C})) = \mathcal{C}$ for ordered categories with
restrictions. -/
theorem toOrderedCat_toConstellationWithRange :
    𝒞.toConstellationWithRange.toOrderedCatWithRestrictions = 𝒞 := by
  refine ext_comp?_le ?_ (fun x y ↦ 𝒞.toConstellationWithRange_natLE_iff)
  funext s t; change 𝒞.toConstellationWithRange.derivedComp? s t = 𝒞.comp? s t
  by_cases h : 𝒞.ran s = 𝒞.dom t
  · have h' : 𝒞.toConstellationWithRange.ran s = 𝒞.toConstellationWithRange.dom t := by
      rw [𝒞.toConstellationWithRange_ran, 𝒞.toConstellationWithRange_dom]; exact h
    rw [ConstellationWithRange.derivedComp?_of_ran_eq_dom _ h']; change 𝒞.qMul? s t = 𝒞.comp? s t
    have hle : 𝒞.le (𝒞.ran s) (𝒞.dom t) := h ▸ 𝒞.le_refl _
    rw [qMul?_of_le 𝒞 hle, ← 𝒞.comp?_eq_some
      (𝒞.comp_iff_ran_eq_dom.mpr (𝒞.dom_restrict _ _ _ _).symm)]
    refine congrArg (𝒞.comp? s) ?_
    rw [restrict_congr_left 𝒞 h (𝒞.isIdentity_ran s) hle (𝒞.isIdentity_dom t) (𝒞.le_refl _)]
    exact 𝒞.restrict_dom t
  · have h' : 𝒞.toConstellationWithRange.ran s ≠ 𝒞.toConstellationWithRange.dom t := by
      rw [𝒞.toConstellationWithRange_ran, 𝒞.toConstellationWithRange_dom]; exact h
    rw [ConstellationWithRange.derivedComp?_eq_none_of_ne _ h',
      𝒞.comp?_eq_none_iff.mpr (mt 𝒞.comp_iff_ran_eq_dom.mp h)]

/-- ${\bf Q}(\mathcal{C})$ is left cancellative as a constellation with range if and only if
$\mathcal{C}$ is left cancellative as an ordered category with restrictions. -/
theorem isLeftCancellative_toConstellationWithRange_iff :
    𝒞.toConstellationWithRange.IsLeftCancellative ↔ 𝒞.IsLeftCancellative := by
  rw [← 𝒞.toConstellationWithRange.isLeftCancellative_toOrderedCatWithRestrictions_iff,
    𝒞.toOrderedCat_toConstellationWithRange]

end OrderedCatWithRestrictions

/-- Round-trip identity ${\bf Q}({\bf C}(\mathcal{Q})) = \mathcal{Q}$ for constellations with
range. -/
theorem ConstellationWithRange.toConstellationWithRange_toOrderedCat {Q : Type u}
    (𝒬 : ConstellationWithRange Q) :
    𝒬.toOrderedCatWithRestrictions.toConstellationWithRange = 𝒬 := by
  apply ConstellationWithRange.ext_mul?; funext s t
  let 𝒞 := 𝒬.toOrderedCatWithRestrictions; change 𝒞.qMul? s t = 𝒬.mul? s t
  by_cases hst : 𝒬.Comp s t
  · have hle : 𝒞.le (𝒞.ran s) (𝒞.dom t) := by
      rw [𝒬.toOrderedCatWithRestrictions_le_iff, 𝒬.toOrderedCatWithRestrictions_ran,
        𝒬.toOrderedCatWithRestrictions_dom]; exact 𝒬.comp_iff_natLE_ran_dom.mp hst
    rw [OrderedCatWithRestrictions.qMul?_of_le 𝒞 hle, 𝒬.mul?_eq_some hst]; congr 1
    have hrt : 𝒬.Comp (𝒬.ran s) t := 𝒬.comp_iff_comp_ran_left.mp hst
    have hle' : 𝒞.le (𝒬.ran s) (𝒞.dom t) := by
      rw [𝒬.toOrderedCatWithRestrictions_le_iff, 𝒬.toOrderedCatWithRestrictions_dom]
      exact 𝒬.comp_iff_natLE_ran_dom.mp hst
    have hres : 𝒞.restrict (𝒞.ran s) t (𝒞.isIdentity_ran s) hle = 𝒬.mul (𝒬.ran s) t hrt := by
      rw [OrderedCatWithRestrictions.restrict_congr_left 𝒞 (𝒬.toOrderedCatWithRestrictions_ran s)
        (𝒞.isIdentity_ran s) hle
        (𝒬.toOrderedCatWithRestrictions_isIdentity_iff.mpr (𝒬.ran_mem_projections s)) hle']
      exact 𝒬.toOrderedCatWithRestrictions_restrict_eq (𝒬.ran s) t _ hle' hrt
    rw [𝒬.toOrderedCatWithRestrictions_comp_eq_mul
      (𝒞.comp_iff_ran_eq_dom.mpr (𝒞.dom_restrict _ _ _ _).symm)]
    apply Option.some.inj
    rw [← 𝒬.mul?_eq_some, hres, 𝒬.mul?_eq_some (𝒬.comp_mul_right (𝒬.comp_self_ran s) hrt),
      𝒬.mul_assoc (𝒬.comp_self_ran s) hrt, ← 𝒬.mul?_eq_some, 𝒬.mul_self_ran s,
      𝒬.mul?_eq_some hst]
  · have hnle : ¬ 𝒞.le (𝒞.ran s) (𝒞.dom t) := by
      rw [𝒬.toOrderedCatWithRestrictions_le_iff, 𝒬.toOrderedCatWithRestrictions_ran,
        𝒬.toOrderedCatWithRestrictions_dom]; exact mt 𝒬.comp_iff_natLE_ran_dom.mpr hst
    rw [OrderedCatWithRestrictions.qMul?_of_not_le 𝒞 hnle, 𝒬.mul?_eq_none_iff.mpr hst]

end Correspondence

/-! ### 6. Morphism Correspondence and Strict Category Isomorphism -/

section CategoryIsomorphism

private lemma isOrdCatFunctor_of_isRangeRadiant {Q₁ : Type u} {Q₂ : Type v}
    {𝒬₁ : ConstellationWithRange Q₁} {𝒬₂ : ConstellationWithRange Q₂} {ρ : Q₁ → Q₂}
    (hρ : IsRangeRadiant 𝒬₁ 𝒬₂ ρ) :
    IsOrdCatFunctor 𝒬₁.toOrderedCatWithRestrictions 𝒬₂.toOrderedCatWithRestrictions ρ := by
  rw [isOrdCatFunctor_iff, isObjFreeFunctor_iff]
  refine ⟨⟨fun x ↦ ?_, fun x ↦ ?_, fun x y hxy ↦ ?_⟩, fun x y hle ↦ hρ.1.map_natLE hle⟩
  · simp only [ConstellationWithRange.toOrderedCatWithRestrictions_dom]; exact hρ.map_dom x
  · simp only [ConstellationWithRange.toOrderedCatWithRestrictions_ran]; exact hρ.map_ran x
  · have hran₁ := (𝒬₁.toOrderedCatWithRestrictions_comp_iff).mp hxy
    have hran₂ : 𝒬₂.ran (ρ x) = 𝒬₂.dom (ρ y) := by rw [← hρ.map_ran, hran₁, hρ.map_dom]
    change 𝒬₂.derivedComp? (ρ x) (ρ y) = (𝒬₁.derivedComp? x y).map ρ
    rw [ConstellationWithRange.derivedComp?_of_ran_eq_dom _ hran₂,
      ConstellationWithRange.derivedComp?_of_ran_eq_dom _ hran₁]
    exact hρ.1.map_mul? (𝒬₁.comp_of_ran_eq_dom hran₁)

private lemma isRangeRadiant_of_isOrdCatFunctor {C₁ : Type u} {C₂ : Type v}
    {𝒞₁ : OrderedCatWithRestrictions C₁} {𝒞₂ : OrderedCatWithRestrictions C₂} {ρ : C₁ → C₂}
    (hρ : IsOrdCatFunctor 𝒞₁ 𝒞₂ ρ) :
    IsRangeRadiant 𝒞₁.toConstellationWithRange 𝒞₂.toConstellationWithRange ρ := by
  have hF : IsObjFreeFunctor 𝒞₁.toObjFreeCategory 𝒞₂.toObjFreeCategory ρ := hρ.1
  have hmono : ∀ ⦃x y : C₁⦄, 𝒞₁.le x y → 𝒞₂.le (ρ x) (ρ y) := hρ.2
  rw [isRangeRadiant_iff, isRadiant_iff]
  refine ⟨⟨fun s t hst ↦ ?_, fun s ↦ ?_⟩, fun s ↦ ?_⟩
  · have hle₁ : 𝒞₁.le (𝒞₁.ran s) (𝒞₁.dom t) := (𝒞₁.toConstellationWithRange_comp_iff).mp hst
    have hle₂ : 𝒞₂.le (𝒞₂.ran (ρ s)) (𝒞₂.dom (ρ t)) := by
      simp only [← hF.map_ran, ← hF.map_dom]; exact hmono hle₁
    change 𝒞₂.qMul? (ρ s) (ρ t) = (𝒞₁.qMul? s t).map ρ
    rw [OrderedCatWithRestrictions.qMul?_of_le 𝒞₂ hle₂,
      OrderedCatWithRestrictions.qMul?_of_le 𝒞₁ hle₁, Option.map_some, hF.map_comp,
      ← 𝒞₂.comp?_eq_some, ← 𝒞₂.comp?_eq_some]
    apply congrArg (𝒞₂.comp? (ρ s))
    have hd : ρ (𝒞₁.dom t) = 𝒞₂.dom (ρ t) := hF.map_dom t
    rw [hρ.map_restrict (𝒞₁.ran s) t (𝒞₁.isIdentity_ran s) hle₁]
    exact (OrderedCatWithRestrictions.restrict_congr_left 𝒞₂ (hF.map_ran s)
      (hF.map_isIdentity (𝒞₁.isIdentity_ran s)) (hd ▸ hmono hle₁)
      (𝒞₂.isIdentity_ran (ρ s)) hle₂).symm
  · simp only [OrderedCatWithRestrictions.toConstellationWithRange_dom]; exact (hF.map_dom s).symm
  · simp only [OrderedCatWithRestrictions.toConstellationWithRange_ran]; exact (hF.map_ran s).symm

/-- A map between ordered categories with restrictions is an order-preserving functor if and only
if it is a range radiant between their associated constellations with range. -/
theorem isOrdCatFunctor_iff_isRangeRadiant {C₁ : Type u} {C₂ : Type v}
    {𝒞₁ : OrderedCatWithRestrictions C₁} {𝒞₂ : OrderedCatWithRestrictions C₂} {ρ : C₁ → C₂} :
    IsOrdCatFunctor 𝒞₁ 𝒞₂ ρ ↔
      IsRangeRadiant 𝒞₁.toConstellationWithRange 𝒞₂.toConstellationWithRange ρ :=
  ⟨isRangeRadiant_of_isOrdCatFunctor, fun h ↦ by
    have hF := isOrdCatFunctor_of_isRangeRadiant h
    rwa [𝒞₁.toOrderedCat_toConstellationWithRange,
      𝒞₂.toOrderedCat_toConstellationWithRange] at hF⟩

/-- A map between constellations with range is a range radiant if and only if it is an
order-preserving functor between their derived ordered categories with restrictions. -/
theorem isRangeRadiant_iff_isOrdCatFunctor {Q₁ : Type u} {Q₂ : Type v}
    {𝒬₁ : ConstellationWithRange Q₁} {𝒬₂ : ConstellationWithRange Q₂} {ρ : Q₁ → Q₂} :
    IsRangeRadiant 𝒬₁ 𝒬₂ ρ ↔
      IsOrdCatFunctor 𝒬₁.toOrderedCatWithRestrictions 𝒬₂.toOrderedCatWithRestrictions ρ :=
  ⟨isOrdCatFunctor_of_isRangeRadiant, fun h ↦ by
    have hR := isRangeRadiant_of_isOrdCatFunctor h
    rwa [𝒬₁.toConstellationWithRange_toOrderedCat,
      𝒬₂.toConstellationWithRange_toOrderedCat] at hR⟩

/-- Bundled object of the category of ordered categories with restrictions in universe `u`. -/
@[ext] structure OrdCatWithRestrObj : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Ordered category with restrictions structure on `carrier`. -/
  str : OrderedCatWithRestrictions carrier

/-- Category instance on `OrdCatWithRestrObj.{u}` with morphisms `OrdCatFunctor`. -/
instance instCategoryOrdCatWithRestrObj : CategoryTheory.Category.{u} OrdCatWithRestrObj.{u} where
  Hom X Y := OrdCatFunctor X.str Y.str; id X := OrdCatFunctor.id X.str; comp f g := g.comp f
  id_comp _ := OrdCatFunctor.ext rfl; comp_id _ := OrdCatFunctor.ext rfl
  assoc _ _ _ := OrdCatFunctor.ext rfl

/-- Bundled object of the category of constellations with range in universe `u`. -/
@[ext] structure RangeConstellationObj : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Constellation with range structure on `carrier`. -/
  str : ConstellationWithRange carrier

/-- Category instance on `RangeConstellationObj.{u}` with morphisms `RangeRadiant`. -/
instance instCategoryRangeConstellationObj :
    CategoryTheory.Category.{u} RangeConstellationObj.{u} where
  Hom X Y := RangeRadiant X.str Y.str; id X := RangeRadiant.id X.str; comp f g := g.comp f
  id_comp _ := RangeRadiant.ext rfl; comp_id _ := RangeRadiant.ext rfl
  assoc _ _ _ := RangeRadiant.ext rfl

/-- Functor ${\bf Q}$ from ordered categories with restrictions to constellations with range. -/
noncomputable def ordCatToRangeConstFunctor :
    OrdCatWithRestrObj.{u} ⥤ RangeConstellationObj.{u} where
  obj X := ⟨X.carrier, X.str.toConstellationWithRange⟩
  map f := ⟨f.toFun, isOrdCatFunctor_iff_isRangeRadiant.mp f.isOrdCatFunctor⟩
  map_id _ := RangeRadiant.ext rfl; map_comp _ _ := RangeRadiant.ext rfl

/-- Functor ${\bf C}$ from constellations with range to ordered categories with restrictions. -/
noncomputable def rangeConstToOrdCatFunctor :
    RangeConstellationObj.{u} ⥤ OrdCatWithRestrObj.{u} where
  obj X := ⟨X.carrier, X.str.toOrderedCatWithRestrictions⟩
  map f := ⟨f.toFun, isRangeRadiant_iff_isOrdCatFunctor.mp f.isRangeRadiant⟩
  map_id _ := OrdCatFunctor.ext rfl; map_comp _ _ := OrdCatFunctor.ext rfl

private lemma ordCatFunctor_heq {C : Type u} {D : Type v}
    {𝒞₁ 𝒞₂ : OrderedCatWithRestrictions C} {𝒟₁ 𝒟₂ : OrderedCatWithRestrictions D}
    (h𝒞 : 𝒞₁ = 𝒞₂) (h𝒟 : 𝒟₁ = 𝒟₂) (f : OrdCatFunctor 𝒞₁ 𝒟₁) (g : OrdCatFunctor 𝒞₂ 𝒟₂)
    (hfg : f.toFun = g.toFun) : f ≍ g := by
  subst h𝒞; subst h𝒟; exact heq_of_eq (OrdCatFunctor.ext hfg)
private lemma rangeRadiant_heq {Q₁ : Type u} {Q₂ : Type v}
    {𝒬₁ 𝒬₂ : ConstellationWithRange Q₁} {ℛ₁ ℛ₂ : ConstellationWithRange Q₂}
    (h𝒬 : 𝒬₁ = 𝒬₂) (hℛ : ℛ₁ = ℛ₂) (f : RangeRadiant 𝒬₁ ℛ₁) (g : RangeRadiant 𝒬₂ ℛ₂)
    (hfg : f.toFun = g.toFun) : f ≍ g := by
  subst h𝒬; subst hℛ; exact heq_of_eq (RangeRadiant.ext hfg)

/-- Strict functor composition identity ${\bf Q} \ggg {\bf C} = \mathbf{1}$. -/
theorem ordCatToRangeConstFunctor_comp_inv :
    ordCatToRangeConstFunctor.{u} ⋙ rangeConstToOrdCatFunctor.{u} = 𝟭 OrdCatWithRestrObj.{u} :=
  CategoryTheory.Functor.hext
    (fun X ↦ congrArg (OrdCatWithRestrObj.mk X.carrier)
      X.str.toOrderedCat_toConstellationWithRange)
    fun X Y _ ↦ ordCatFunctor_heq X.str.toOrderedCat_toConstellationWithRange
      Y.str.toOrderedCat_toConstellationWithRange _ _ rfl

/-- Strict functor composition identity ${\bf C} \ggg {\bf Q} = \mathbf{1}$. -/
theorem rangeConstToOrdCatFunctor_comp_hom :
    rangeConstToOrdCatFunctor.{u} ⋙ ordCatToRangeConstFunctor.{u} =
      𝟭 RangeConstellationObj.{u} :=
  CategoryTheory.Functor.hext
    (fun X ↦ congrArg (RangeConstellationObj.mk X.carrier)
      X.str.toConstellationWithRange_toOrderedCat)
    fun X Y _ ↦ rangeRadiant_heq X.str.toConstellationWithRange_toOrderedCat
      Y.str.toConstellationWithRange_toOrderedCat _ _ rfl

/-- Strict isomorphism in `CategoryTheory.Cat` between the category of ordered categories with
restrictions and the category of constellations with range. -/
noncomputable def ordCatIsoRangeConstCat :
    CategoryTheory.Cat.of OrdCatWithRestrObj.{u} ≅
      CategoryTheory.Cat.of RangeConstellationObj.{u} where
  hom := ordCatToRangeConstFunctor.{u}.toCatHom; inv := rangeConstToOrdCatFunctor.{u}.toCatHom
  hom_inv_id := CategoryTheory.Cat.ext ordCatToRangeConstFunctor_comp_inv.{u}
  inv_hom_id := CategoryTheory.Cat.ext rangeConstToOrdCatFunctor_comp_hom.{u}

end CategoryIsomorphism

end Papers.arxiv_2403_17282
