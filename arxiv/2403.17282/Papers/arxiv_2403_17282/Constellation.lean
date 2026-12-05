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

public import Mathlib.Basic.PEquiv
public import Mathlib.Data.PFun
public import Papers.arxiv_2403_17282.Background

/-!
# Constellations, Normality, Partial Functions, Radiants, and Cayley Embedding

Foundational theory of constellations following Gould and Stokes (`arXiv:2403.17282`, Section 2),
formalized in Lean under standard Lean axioms using left-to-right composition (`x · y` means
"first `x`, then `y`"):

1. **Constellations**: `Constellation` with unique domain projection `dom`, `projections =
   rightIdentities`, composability and domain laws (`comp_iff_comp_dom`, `dom_mul`), and
   characterization of category reducts (`ObjFreeCategory.toConstellation`,
   `exists_objFreeCategory_iff`).
2. **Natural quasiorder and normality**: `NatLE`, `natLE_iff_mul?_dom`, `IsNormal`,
   `isNormal_iff_antisymm`, `partialOrderOfIsNormal`, and preorder/poset constellations
   (`ofPreorder`, `ofPartialOrder`).
3. **Partial-function and partial-bijection constellations**: `pfunConstellation`,
   `Subconstellation`, `injPFunSubconstellation`, and `pequivConstellation`.
4. **Radiants and Cayley's theorem**: `IsRadiant`, `IsStrongRadiant`, `Radiant`,
   `ConstellationEmbedding`, `ConstellationIso`, `injPFunConstellationIsoPEquiv`, and
   `Constellation.cayleyEmbedding`.

## Main declarations
`Constellation`, `Constellation.dom`, `Constellation.projections`,
`Constellation.comp_iff_comp_dom`, `Constellation.dom_mul`, `ObjFreeCategory.toConstellation`,
`Constellation.exists_objFreeCategory_iff`, `Constellation.NatLE`, `Constellation.IsNormal`,
`Constellation.isNormal_iff_antisymm`, `Constellation.partialOrderOfIsNormal`,
`Constellation.ofPreorder`, `Constellation.ofPartialOrder`, `pfunConstellation`, `Subconstellation`,
`injPFunSubconstellation`, `pequivConstellation`, `IsRadiant`, `IsStrongRadiant`, `Radiant`,
`ConstellationEmbedding`, `ConstellationIso`, `injPFunConstellationIsoPEquiv`,
`Constellation.cayleyEmbedding`.

## Source correspondence
`invconst_resub.tex`, Section 2,
constellations, radiants, $\mathcal{C}_X$, $\mathcal{I}_X$,
and Cayley's theorem.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17282

universe u v w

/-! ### 1. Constellations and Basic Identities -/

/-- A constellation on `Q`: a set/type equipped with a partial binary operation `mul?` satisfying
one-way associativity `(Const1)`, composable chain closure `(Const2)`, and unique right-identity
domain existence `(Const3)`. -/
@[ext]
structure Constellation (Q : Type u) where
  /-- Left-to-right partial product `x · y`, returning `none` when undefined. -/
  mul? : Q → Q → Option Q
  /-- `(Const1)`: if `x · (y · z) = w`, then `(x · y) · z = w`. -/
  mul?_assoc_of_right :
    ∀ ⦃x y z w : Q⦄, (mul? y z).bind (mul? x ·) = some w → (mul? x y).bind (mul? · z) = some w
  /-- `(Const2)`: if `x · y` and `y · z` exist, then `x · (y · z)` exists. -/
  comp_assoc :
    ∀ ⦃x y z : Q⦄, (mul? x y).isSome → (mul? y z).isSome → ((mul? y z).bind (mul? x ·)).isSome
  /-- `(Const3)`: every `x` admits a unique right identity `e` such that `e · x = x`. -/
  existsUnique_dom : ∀ x : Q, ∃! e : Q, IsRightIdentity mul? e ∧ mul? e x = some x

namespace Constellation
section Basic
variable {P : Type u} (𝒬 : Constellation P)

/-- Composability predicate `𝒬.Comp x y` asserting that `x · y` is defined. -/
def Comp (x y : P) : Prop := (𝒬.mul? x y).isSome
lemma comp_def (x y : P) : 𝒬.Comp x y = ((𝒬.mul? x y).isSome = true) := rfl
@[grind =] theorem comp_iff_isSome {x y : P} : 𝒬.Comp x y ↔ (𝒬.mul? x y).isSome := Iff.rfl
theorem comp_iff_exists {x y : P} : 𝒬.Comp x y ↔ ∃ z, 𝒬.mul? x y = some z :=
  Option.isSome_iff_exists

/-- Totalized constellation product `x · y` on composable pairs. -/
def mul (x y : P) (h : 𝒬.Comp x y) : P := (𝒬.mul? x y).get h
lemma mul_def (x y : P) (h : 𝒬.Comp x y) : 𝒬.mul x y h = (𝒬.mul? x y).get h := rfl
theorem mul?_eq_some {x y : P} (h : 𝒬.Comp x y) : 𝒬.mul? x y = some (𝒬.mul x y h) :=
  (Option.some_get h).symm
theorem mul?_eq_some_iff {x y z : P} : 𝒬.mul? x y = some z ↔ ∃ h, 𝒬.mul x y h = z :=
  ⟨fun hz ↦ ⟨by simp [Comp, hz], by simp [mul, hz]⟩,
    fun ⟨h, hz⟩ ↦ (𝒬.mul?_eq_some h).trans (congrArg some hz)⟩
theorem mul?_eq_none_iff {x y : P} : 𝒬.mul? x y = none ↔ ¬ 𝒬.Comp x y := by simp [Comp]
theorem mul_eq_of_mul?_eq_some {x y z : P} (hz : 𝒬.mul? x y = some z)
    (h : 𝒬.Comp x y := by simp [Comp, hz]) : 𝒬.mul x y h = z :=
  Option.some.inj ((𝒬.mul?_eq_some h).symm.trans hz)
theorem mul_eq_iff {x y z : P} (h : 𝒬.Comp x y) : 𝒬.mul x y h = z ↔ 𝒬.mul? x y = some z :=
  ⟨fun hz ↦ (𝒬.mul?_eq_some h).trans (congrArg some hz), fun hz ↦ 𝒬.mul_eq_of_mul?_eq_some hz h⟩

/-- If `x · (y · z)` exists, then `x · y` exists. -/
theorem comp_left_of_bind_right {x y z : P} (h : ((𝒬.mul? y z).bind (𝒬.mul? x ·)).isSome) :
    𝒬.Comp x y := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  have hl := 𝒬.mul?_assoc_of_right hw
  cases hxy : 𝒬.mul? x y <;> simp_all [Comp]

/-- If `x · (y · z)` exists, then `(x · y) · z` exists and equals `x · (y · z)`. -/
theorem bind_left_eq_of_bind_right_isSome {x y z : P}
    (h : ((𝒬.mul? y z).bind (𝒬.mul? x ·)).isSome) :
    (𝒬.mul? x y).bind (𝒬.mul? · z) = (𝒬.mul? y z).bind (𝒬.mul? x ·) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [hw]; exact 𝒬.mul?_assoc_of_right hw

/-- When `Comp x y` and `Comp y z`, `x · (y · z)` is composable. -/
theorem comp_mul_right {x y z : P} (hxy : 𝒬.Comp x y) (hyz : 𝒬.Comp y z) :
    𝒬.Comp x (𝒬.mul y z hyz) := by
  simpa [Comp, 𝒬.mul?_eq_some hyz] using 𝒬.comp_assoc hxy hyz

/-- When `Comp x y` and `Comp y z`, `(x · y) · z` is composable. -/
theorem comp_mul_left {x y z : P} (hxy : 𝒬.Comp x y) (hyz : 𝒬.Comp y z) :
    𝒬.Comp (𝒬.mul x y hxy) z := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (𝒬.comp_assoc hxy hyz)
  have hl := 𝒬.mul?_assoc_of_right hw
  rw [𝒬.mul?_eq_some hxy, Option.bind_some] at hl
  simp [Comp, hl]

/-- Full associativity of `mul` whenever `Comp x y` and `Comp y z` hold: both `x · (y · z)` and
`(x · y) · z` exist and are equal. -/
theorem mul_assoc {x y z : P} (hxy : 𝒬.Comp x y) (hyz : 𝒬.Comp y z) :
    𝒬.mul x (𝒬.mul y z hyz) (𝒬.comp_mul_right hxy hyz) =
      𝒬.mul (𝒬.mul x y hxy) z (𝒬.comp_mul_left hxy hyz) := by
  have hr : (𝒬.mul? y z).bind (𝒬.mul? x ·) =
      some (𝒬.mul x (𝒬.mul y z hyz) (𝒬.comp_mul_right hxy hyz)) := by
    rw [𝒬.mul?_eq_some hyz, Option.bind_some, 𝒬.mul?_eq_some (𝒬.comp_mul_right hxy hyz)]
  have hl := 𝒬.mul?_assoc_of_right hr
  rw [𝒬.mul?_eq_some hxy, Option.bind_some, 𝒬.mul?_eq_some (𝒬.comp_mul_left hxy hyz)] at hl
  exact Option.some.inj hl.symm

/-- Unique domain projection $D(x)$ of `x` in a constellation. -/
noncomputable def dom (x : P) : P := Classical.choose (𝒬.existsUnique_dom x)
theorem isRightIdentity_dom (x : P) : IsRightIdentity 𝒬.mul? (𝒬.dom x) :=
  (Classical.choose_spec (𝒬.existsUnique_dom x)).1.1
@[simp, grind =] theorem mul?_dom_self (x : P) : 𝒬.mul? (𝒬.dom x) x = some x :=
  (Classical.choose_spec (𝒬.existsUnique_dom x)).1.2
theorem comp_dom_self (x : P) : 𝒬.Comp (𝒬.dom x) x := by simp [Comp, 𝒬.mul?_dom_self x]
@[simp, grind =]
theorem mul_dom_self (x : P) (h : 𝒬.Comp (𝒬.dom x) x := 𝒬.comp_dom_self x) :
    𝒬.mul (𝒬.dom x) x h = x := 𝒬.mul_eq_of_mul?_eq_some (𝒬.mul?_dom_self x) h
theorem dom_unique {x e : P} (he : IsRightIdentity 𝒬.mul? e) (hex : 𝒬.mul? e x = some x) :
    e = 𝒬.dom x := (Classical.choose_spec (𝒬.existsUnique_dom x)).2 e ⟨he, hex⟩
theorem mul?_dom_right {x y : P} (h : 𝒬.Comp x (𝒬.dom y)) : 𝒬.mul? x (𝒬.dom y) = some x :=
  𝒬.isRightIdentity_dom y x h
@[simp, grind =]
theorem mul_dom_right {x y : P} (h : 𝒬.Comp x (𝒬.dom y)) : 𝒬.mul x (𝒬.dom y) h = x :=
  𝒬.mul_eq_of_mul?_eq_some (𝒬.mul?_dom_right h) h

/-- The set $D(\mathcal{Q})$ of projections of `𝒬`, defined as `Set.range 𝒬.dom`. -/
noncomputable def projections : Set P := Set.range 𝒬.dom
lemma projections_def : 𝒬.projections = Set.range 𝒬.dom := rfl
@[simp, grind =] theorem mem_projections_iff {e : P} :
    e ∈ 𝒬.projections ↔ ∃ x : P, 𝒬.dom x = e := Iff.rfl
theorem dom_mem_projections (x : P) : 𝒬.dom x ∈ 𝒬.projections := ⟨x, rfl⟩
theorem dom_eq_self_of_isRightIdentity {e : P} (he : IsRightIdentity 𝒬.mul? e) : 𝒬.dom e = e :=
  Option.some.inj ((he (𝒬.dom e) (𝒬.comp_dom_self e)).symm.trans (𝒬.mul?_dom_self e))

/-- Projections coincide with right identities: $D(\mathcal{Q}) = \mathrm{RI}(\mathcal{Q})$. -/
theorem projections_eq_rightIdentities : 𝒬.projections = rightIdentities 𝒬.mul? := by
  ext e
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ 𝒬.isRightIdentity_dom x,
    fun he ↦ ⟨e, 𝒬.dom_eq_self_of_isRightIdentity he⟩⟩

theorem isRightIdentity_iff_mem_projections {e : P} :
    IsRightIdentity 𝒬.mul? e ↔ e ∈ 𝒬.projections := by
  rw [𝒬.projections_eq_rightIdentities, mem_rightIdentities_iff]
theorem dom_eq_self_iff_mem_projections {e : P} : 𝒬.dom e = e ↔ e ∈ 𝒬.projections :=
  ⟨fun h ↦ ⟨e, h⟩, fun he ↦ 𝒬.dom_eq_self_of_isRightIdentity
    (𝒬.isRightIdentity_iff_mem_projections.mpr he)⟩
@[simp, grind =] theorem dom_dom (x : P) : 𝒬.dom (𝒬.dom x) = 𝒬.dom x :=
  𝒬.dom_eq_self_iff_mem_projections.mpr (𝒬.dom_mem_projections x)
theorem mul?_self_of_mem_projections {e : P} (he : e ∈ 𝒬.projections) : 𝒬.mul? e e = some e := by
  have hd := 𝒬.dom_eq_self_iff_mem_projections.mpr he
  simpa [hd] using 𝒬.mul?_dom_self e
theorem comp_self_of_mem_projections {e : P} (he : e ∈ 𝒬.projections) : 𝒬.Comp e e := by
  simp [Comp, 𝒬.mul?_self_of_mem_projections he]
/-- Projections are partial idempotents: $D(\mathcal{Q}) \subseteq E(\mathcal{Q})$. -/
theorem projections_subset_partialIdempotents : 𝒬.projections ⊆ partialIdempotents 𝒬.mul? :=
  fun _ he ↦ 𝒬.mul?_self_of_mem_projections he

/-- Composability in a constellation is controlled by `dom`: `s · t` exists if and only if
`s · D(t)` exists. -/
theorem comp_iff_comp_dom {s t : P} : 𝒬.Comp s t ↔ 𝒬.Comp s (𝒬.dom t) := by
  refine ⟨fun hst ↦ ?_, fun hsd ↦ ?_⟩
  · have hdt : (𝒬.mul? (𝒬.dom t) t).bind (𝒬.mul? s ·) = 𝒬.mul? s t := by
      rw [𝒬.mul?_dom_self t, Option.bind_some]
    exact 𝒬.comp_left_of_bind_right (by rw [hdt]; exact hst)
  · have ha := 𝒬.comp_assoc hsd (𝒬.comp_dom_self t)
    rwa [𝒬.mul?_dom_self t, Option.bind_some] at ha

/-- Domain of a constellation product: $D(s \cdot t) = D(s)$ whenever $s \cdot t$ exists. -/
@[simp, grind =]
theorem dom_mul {s t : P} (hst : 𝒬.Comp s t) : 𝒬.dom (𝒬.mul s t hst) = 𝒬.dom s := by
  symm
  apply 𝒬.dom_unique (𝒬.isRightIdentity_dom s)
  have ha : (𝒬.mul? s t).bind (𝒬.mul? (𝒬.dom s) ·) =
      some (𝒬.mul (𝒬.dom s) (𝒬.mul s t hst) (𝒬.comp_mul_right (𝒬.comp_dom_self s) hst)) := by
    rw [𝒬.mul?_eq_some hst, Option.bind_some,
      𝒬.mul?_eq_some (𝒬.comp_mul_right (𝒬.comp_dom_self s) hst)]
  have hl := 𝒬.mul?_assoc_of_right ha
  rw [𝒬.mul?_dom_self s, Option.bind_some, 𝒬.mul?_eq_some hst] at hl
  have heq := Option.some.inj hl.symm
  rw [𝒬.mul?_eq_some (𝒬.comp_mul_right (𝒬.comp_dom_self s) hst), heq]

theorem mul_right_of_mem_projections {s e : P} (he : e ∈ 𝒬.projections) (hse : 𝒬.Comp s e) :
    𝒬.mul s e hse = s :=
  𝒬.mul_eq_of_mul?_eq_some ((𝒬.isRightIdentity_iff_mem_projections.mpr he) s hse) hse
theorem mul?_right_of_mem_projections {s e : P} (he : e ∈ 𝒬.projections) (hse : 𝒬.Comp s e) :
    𝒬.mul? s e = some s :=
  (𝒬.isRightIdentity_iff_mem_projections.mpr he) s hse

end Basic
end Constellation

/-! ### 2. Category Reduct Characterization -/

/-- Every object-free category becomes a constellation when its range operation `R` is ignored. -/
def ObjFreeCategory.toConstellation {C : Type u} (𝒞 : ObjFreeCategory C) : Constellation C where
  mul? := 𝒞.comp?
  mul?_assoc_of_right {x y z w} hw := by rwa [← 𝒞.comp?_assoc x y z]
  comp_assoc {x y z} hxy hyz := 𝒞.comp_assoc x y z hxy hyz
  existsUnique_dom x := by
    refine ⟨𝒞.dom x, ⟨(𝒞.isIdentity_dom x).2, 𝒞.comp?_dom_self x⟩, fun e ⟨he, hex⟩ ↦ ?_⟩
    exact 𝒞.dom_unique (𝒞.isIdentity_of_isRightIdentity he)
      ((𝒞.comp_iff_isSome).mpr (by simp [hex]))

@[simp, grind =] theorem ObjFreeCategory.toConstellation_mul? {C : Type u} (𝒞 : ObjFreeCategory C)
    (x y : C) : 𝒞.toConstellation.mul? x y = 𝒞.comp? x y := rfl
@[simp, grind =] theorem ObjFreeCategory.toConstellation_dom {C : Type u} (𝒞 : ObjFreeCategory C)
    (x : C) : 𝒞.toConstellation.dom x = 𝒞.dom x :=
  (𝒞.toConstellation.dom_unique (𝒞.isIdentity_dom x).2 (𝒞.comp?_dom_self x)).symm
@[simp, grind =] theorem ObjFreeCategory.toConstellation_projections {C : Type u}
    (𝒞 : ObjFreeCategory C) : 𝒞.toConstellation.projections = 𝒞.identities := by
  rw [Constellation.projections_eq_rightIdentities]
  exact 𝒞.rightIdentities_eq_identities

namespace Constellation
section CategoryReduct
variable {P : Type u} (𝒬 : Constellation P)

/-- A constellation `𝒬` arises as the reduct `𝒞.toConstellation` of a (necessarily unique)
object-free category `𝒞` if and only if for every `s : P` there is a unique projection
`e ∈ 𝒬.projections` such that `s · e` exists, in which case `𝒞.ran s = e`. -/
theorem exists_objFreeCategory_iff :
    (∃ 𝒞 : ObjFreeCategory P, 𝒞.toConstellation = 𝒬) ↔
      ∀ s : P, ∃! e : P, e ∈ 𝒬.projections ∧ 𝒬.Comp s e := by
  refine ⟨fun ⟨𝒞, h𝒞⟩ s ↦ ?_, fun huniq ↦ ?_⟩
  · subst h𝒞
    refine ⟨𝒞.ran s, ⟨?_, 𝒞.comp_self_ran s⟩, fun e ⟨he, hse⟩ ↦ ?_⟩
    · rw [ObjFreeCategory.toConstellation_projections]; exact 𝒞.isIdentity_ran s
    · rw [ObjFreeCategory.toConstellation_projections] at he; exact 𝒞.ran_unique he hse
  · have hid : ∀ e ∈ 𝒬.projections, IsTwoSidedIdentity 𝒬.mul? e := by
      intro e he
      refine ⟨fun x hex ↦ ?_, 𝒬.isRightIdentity_iff_mem_projections.mpr he⟩
      have hee : 𝒬.Comp e e := 𝒬.comp_self_of_mem_projections he
      have hed : 𝒬.Comp e (𝒬.dom x) := 𝒬.comp_iff_comp_dom.mp hex
      have he_eq : 𝒬.dom x = e :=
        (Classical.choose_spec (huniq e)).2 (𝒬.dom x) ⟨𝒬.dom_mem_projections x, hed⟩ |>.trans
          ((Classical.choose_spec (huniq e)).2 e ⟨he, hee⟩).symm
      rw [← he_eq]; exact 𝒬.mul?_dom_self x
    refine ⟨{
      comp? := 𝒬.mul?
      comp?_assoc := fun x y z ↦ by
        rcases hr : (𝒬.mul? y z).bind (𝒬.mul? x ·) with _ | w
        · rcases hl : (𝒬.mul? x y).bind (𝒬.mul? · z) with _ | u
          · rfl
          · exfalso
            rcases hxy : 𝒬.mul? x y with _ | xy
            · simp [hxy] at hl
            · rw [hxy, Option.bind_some] at hl
              have hxy_c : 𝒬.Comp x y := by simp [Comp, hxy]
              have hxy_d : 𝒬.Comp xy (𝒬.dom z) :=
                𝒬.comp_iff_comp_dom.mp (by simp [Comp, hl])
              let ry := Classical.choose (huniq y)
              have hry : ry ∈ 𝒬.projections ∧ 𝒬.Comp y ry :=
                (Classical.choose_spec (huniq y)).1
              have hxy_ry : 𝒬.Comp (𝒬.mul x y hxy_c) ry := 𝒬.comp_mul_left hxy_c hry.2
              rw [𝒬.mul_eq_of_mul?_eq_some hxy hxy_c] at hxy_ry
              have hu_xy := (Classical.choose_spec (huniq xy)).2
              have hdomz_eq_ry : 𝒬.dom z = ry :=
                (hu_xy (𝒬.dom z) ⟨𝒬.dom_mem_projections z, hxy_d⟩).trans
                  (hu_xy ry ⟨hry.1, hxy_ry⟩).symm
              have hbind := 𝒬.comp_assoc hxy_c (𝒬.comp_iff_comp_dom.mpr (hdomz_eq_ry ▸ hry.2))
              simp [hr] at hbind
        · exact (𝒬.mul?_assoc_of_right hr).symm
      comp_assoc := fun x y z hxy hyz ↦ 𝒬.comp_assoc hxy hyz
      exists_id := fun x ↦
        let rx := Classical.choose (huniq x)
        have hrx := (Classical.choose_spec (huniq x)).1
        ⟨⟨𝒬.dom x, hid _ (𝒬.dom_mem_projections x), 𝒬.comp_dom_self x⟩,
         ⟨rx, hid _ hrx.1, hrx.2⟩⟩ }, Constellation.ext rfl⟩

/-- When `𝒬 = 𝒞.toConstellation`, the category range `𝒞.ran s` is the unique projection `e` with
`s · e` defined. -/
theorem ran_eq_of_toConstellation {𝒞 : ObjFreeCategory P} {s e : P}
    (he : e ∈ 𝒞.toConstellation.projections) (hse : 𝒞.toConstellation.Comp s e) :
    e = 𝒞.ran s := by
  rw [ObjFreeCategory.toConstellation_projections] at he; exact 𝒞.ran_unique he hse

end CategoryReduct

/-! ### 3. Natural Quasiorder, Normality, and Preorder Constellations -/

section NaturalOrder
variable {P : Type u} (𝒬 : Constellation P)

/-- Natural quasiorder on a constellation: `s ≤ t` iff `s = e · t` for some projection
`e ∈ D(𝒬)`. -/
def NatLE (s t : P) : Prop := ∃ e ∈ 𝒬.projections, 𝒬.mul? e t = some s
lemma natLE_def (s t : P) : 𝒬.NatLE s t = (∃ e ∈ 𝒬.projections, 𝒬.mul? e t = some s) := rfl

/-- Equivalent characterization of the natural quasiorder: `s ≤ t` iff `D(s) · t = s`. -/
@[grind =]
theorem natLE_iff_mul?_dom {s t : P} : 𝒬.NatLE s t ↔ 𝒬.mul? (𝒬.dom s) t = some s := by
  refine ⟨fun ⟨e, he, het⟩ ↦ ?_, fun h ↦ ⟨𝒬.dom s, 𝒬.dom_mem_projections s, h⟩⟩
  have het_c : 𝒬.Comp e t := by simp [Comp, het]
  have hs_eq : 𝒬.mul e t het_c = s := 𝒬.mul_eq_of_mul?_eq_some het het_c
  have hdom : 𝒬.dom s = e := by
    rw [← hs_eq, 𝒬.dom_mul het_c, 𝒬.dom_eq_self_iff_mem_projections.mpr he]
  rwa [hdom]

/-- Standard quasiorder on projections: when `e, f ∈ D(𝒬)`, `e ≤ f` iff `e · f` exists. -/
theorem natLE_projections_iff_comp {e f : P} (he : e ∈ 𝒬.projections) (hf : f ∈ 𝒬.projections) :
    𝒬.NatLE e f ↔ 𝒬.Comp e f := by
  rw [𝒬.natLE_iff_mul?_dom, 𝒬.dom_eq_self_iff_mem_projections.mpr he]
  exact ⟨fun h ↦ by simp [Comp, h], fun hef ↦ 𝒬.mul?_right_of_mem_projections hf hef⟩

theorem natLE_projections_iff_mul?_eq {e f : P} (he : e ∈ 𝒬.projections)
    (hf : f ∈ 𝒬.projections) : 𝒬.NatLE e f ↔ 𝒬.mul? e f = some e := by
  rw [𝒬.natLE_projections_iff_comp he hf]
  exact ⟨fun hef ↦ 𝒬.mul?_right_of_mem_projections hf hef, fun h ↦ by simp [Comp, h]⟩

/-- Reflexivity of the natural quasiorder `NatLE`. -/
@[refl]
theorem natLE_refl (s : P) : 𝒬.NatLE s s := 𝒬.natLE_iff_mul?_dom.mpr (𝒬.mul?_dom_self s)

/-- Transitivity of the natural quasiorder `NatLE`. -/
theorem natLE_trans {s t u : P} (hst : 𝒬.NatLE s t) (htu : 𝒬.NatLE t u) : 𝒬.NatLE s u := by
  rw [𝒬.natLE_iff_mul?_dom] at hst htu ⊢
  have hr : (𝒬.mul? (𝒬.dom t) u).bind (𝒬.mul? (𝒬.dom s) ·) = some s := by
    rw [htu, Option.bind_some, hst]
  have hl := 𝒬.mul?_assoc_of_right hr
  have hdt : 𝒬.Comp (𝒬.dom s) (𝒬.dom t) :=
    𝒬.comp_iff_comp_dom.mp (by simp [Comp, hst])
  rw [𝒬.mul?_dom_right hdt, Option.bind_some] at hl
  exact hl

/-- If `s ≤ t` under `NatLE`, then `D(s) ≤ D(t)` under `NatLE`. -/
theorem dom_natLE_dom {s t : P} (hst : 𝒬.NatLE s t) : 𝒬.NatLE (𝒬.dom s) (𝒬.dom t) := by
  rw [𝒬.natLE_projections_iff_comp (𝒬.dom_mem_projections s) (𝒬.dom_mem_projections t)]
  exact 𝒬.comp_iff_comp_dom.mp (by simp [Comp, 𝒬.natLE_iff_mul?_dom.mp hst])

/-- Preorder structure induced on `P` by the natural quasiorder `𝒬.NatLE`. -/
@[instance_reducible]
def toPreorder : Preorder P where
  le := 𝒬.NatLE
  le_refl := 𝒬.natLE_refl
  le_trans _ _ _ := 𝒬.natLE_trans

/-- Normality of a constellation: for all projections `e, f ∈ D(𝒬)`, if `e · f` and `f · e` both
exist, then `e = f`. -/
def IsNormal : Prop :=
  ∀ ⦃e f : P⦄, e ∈ 𝒬.projections → f ∈ 𝒬.projections → 𝒬.Comp e f → 𝒬.Comp f e → e = f
lemma isNormal_def :
    𝒬.IsNormal =
      (∀ ⦃e f : P⦄, e ∈ 𝒬.projections → f ∈ 𝒬.projections →
        𝒬.Comp e f → 𝒬.Comp f e → e = f) := rfl
@[simp, grind =]
theorem isNormal_iff :
    𝒬.IsNormal ↔
      ∀ ⦃e f : P⦄, e ∈ 𝒬.projections → f ∈ 𝒬.projections →
        𝒬.Comp e f → 𝒬.Comp f e → e = f := Iff.rfl

/-- Antisymmetry of `NatLE` on a normal constellation. -/
theorem natLE_antisymm (hN : 𝒬.IsNormal) {s t : P} (hst : 𝒬.NatLE s t) (hts : 𝒬.NatLE t s) :
    s = t := by
  have hdeq : 𝒬.dom s = 𝒬.dom t :=
    hN (𝒬.dom_mem_projections s) (𝒬.dom_mem_projections t)
      ((𝒬.natLE_projections_iff_comp (𝒬.dom_mem_projections s) (𝒬.dom_mem_projections t)).mp
        (𝒬.dom_natLE_dom hst))
      ((𝒬.natLE_projections_iff_comp (𝒬.dom_mem_projections t) (𝒬.dom_mem_projections s)).mp
        (𝒬.dom_natLE_dom hts))
  have hm := 𝒬.natLE_iff_mul?_dom.mp hst
  rw [hdeq, 𝒬.mul?_dom_self t] at hm
  exact Option.some.inj hm.symm

/-- `𝒬` is normal if and only if the natural quasiorder `NatLE` is antisymmetric on all of `P`. -/
theorem isNormal_iff_antisymm :
    𝒬.IsNormal ↔ ∀ ⦃s t : P⦄, 𝒬.NatLE s t → 𝒬.NatLE t s → s = t :=
  ⟨fun hN _ _ hst hts ↦ 𝒬.natLE_antisymm hN hst hts,
    fun hanti _ _ he hf hef hfe ↦
      hanti ((𝒬.natLE_projections_iff_comp he hf).mpr hef)
        ((𝒬.natLE_projections_iff_comp hf he).mpr hfe)⟩

/-- `𝒬` is normal if and only if the standard quasiorder (`NatLE` restricted to `𝒬.projections`)
is antisymmetric. -/
theorem isNormal_iff_antisymm_on_projections :
    𝒬.IsNormal ↔
      ∀ ⦃e f : P⦄, e ∈ 𝒬.projections → f ∈ 𝒬.projections →
        𝒬.NatLE e f → 𝒬.NatLE f e → e = f :=
  ⟨fun hN _ _ _ _ hef hfe ↦ 𝒬.natLE_antisymm hN hef hfe, fun hanti _ _ he hf hef hfe ↦
    hanti he hf ((𝒬.natLE_projections_iff_comp he hf).mpr hef)
      ((𝒬.natLE_projections_iff_comp hf he).mpr hfe)⟩

/-- Partial order induced on `P` by the natural order of a normal constellation. -/
@[instance_reducible]
def partialOrderOfIsNormal (hN : 𝒬.IsNormal) : PartialOrder P :=
  { 𝒬.toPreorder with le_antisymm := fun _ _ hst hts ↦ 𝒬.natLE_antisymm hN hst hts }

/-- Every object-free category has a normal constellation reduct. -/
theorem isNormal_toConstellation {C : Type u} (𝒞 : ObjFreeCategory C) :
    𝒞.toConstellation.IsNormal := by
  intro e f he hf hef _
  rw [ObjFreeCategory.toConstellation_projections] at he hf
  exact 𝒞.eq_of_isIdentity_comp he hf hef

end NaturalOrder

section PreorderConstellation

/-- Any preordered type `(P, ≤)` carries a constellation structure where `x · y = x` iff `x ≤ y`,
with `D(x) = x` for all `x`. -/
noncomputable def ofPreorder (P : Type u) [Preorder P] : Constellation P where
  mul? x y := by classical exact if x ≤ y then some x else none
  mul?_assoc_of_right {x y z w} hw := by
    classical
    by_cases hyz : y ≤ z
    · rw [ite_eq_left hyz, Option.bind_some] at hw
      by_cases hxy : x ≤ y
      · rw [ite_eq_left hxy] at hw ⊢
        simp only [Option.bind_some]
        rwa [ite_eq_left (hxy.trans hyz)]
      · rw [ite_eq_right hxy] at hw; simp at hw
    · rw [ite_eq_right hyz] at hw; simp at hw
  comp_assoc {x y z} hxy hyz := by
    classical
    have hxy' : x ≤ y := by by_contra h; rw [ite_eq_right h] at hxy; simp at hxy
    have hyz' : y ≤ z := by by_contra h; rw [ite_eq_right h] at hyz; simp at hyz
    rw [ite_eq_left hyz', Option.bind_some, ite_eq_left hxy']
    simp
  existsUnique_dom x := by
    classical
    have hri : ∀ e : P, IsRightIdentity (fun a b : P ↦ if a ≤ b then some a else none) e := by
      intro e a ha
      dsimp only at ha ⊢
      have hae : a ≤ e := by by_contra h; rw [ite_eq_right h] at ha; simp at ha
      exact ite_eq_left hae
    refine ⟨x, ⟨hri x, ite_eq_left le_rfl⟩, fun e ⟨_, hex⟩ ↦ ?_⟩
    by_cases h : e ≤ x
    · rw [ite_eq_left h] at hex; exact Option.some.inj hex
    · rw [ite_eq_right h] at hex; simp at hex

@[simp, grind =] theorem ofPreorder_comp_iff (P : Type u) [Preorder P] {x y : P} :
    (ofPreorder P).Comp x y ↔ x ≤ y := by
  classical
  change (if x ≤ y then some x else none).isSome ↔ x ≤ y
  split_ifs with h <;> simp [h]
@[simp, grind =] theorem ofPreorder_mul?_of_le (P : Type u) [Preorder P] {x y : P} (h : x ≤ y) :
    (ofPreorder P).mul? x y = some x := by classical exact ite_eq_left h
@[simp, grind =] theorem ofPreorder_dom (P : Type u) [Preorder P] (x : P) :
    (ofPreorder P).dom x = x := by
  symm
  apply (ofPreorder P).dom_unique
  · intro a ha; exact ofPreorder_mul?_of_le P ((ofPreorder_comp_iff P).mp ha)
  · exact ofPreorder_mul?_of_le P le_rfl
@[simp, grind =] theorem ofPreorder_projections (P : Type u) [Preorder P] :
    (ofPreorder P).projections = Set.univ := by ext x; simp
@[simp, grind =] theorem ofPreorder_natLE_iff (P : Type u) [Preorder P] {x y : P} :
    (ofPreorder P).NatLE x y ↔ x ≤ y := by
  rw [(ofPreorder P).natLE_iff_mul?_dom, ofPreorder_dom]
  exact ⟨fun h ↦ (ofPreorder_comp_iff P).mp (by simp [Comp, h]), ofPreorder_mul?_of_le P⟩

/-- `ofPreorder P` is normal if and only if `(P, ≤)` is antisymmetric (hence a poset). -/
theorem isNormal_ofPreorder_iff (P : Type u) [Preorder P] :
    (ofPreorder P).IsNormal ↔ Std.Antisymm (fun a b : P ↦ a ≤ b) := by
  rw [(ofPreorder P).isNormal_iff_antisymm]
  simp only [ofPreorder_natLE_iff]
  exact ⟨fun h ↦ ⟨fun x y hxy hyx ↦ h hxy hyx⟩, fun ⟨h⟩ _ _ hxy hyx ↦ h _ _ hxy hyx⟩

/-- Normal constellation associated with a partially ordered set `(P, ≤)`. -/
noncomputable def ofPartialOrder (P : Type u) [PartialOrder P] : Constellation P := ofPreorder P

theorem isNormal_ofPartialOrder (P : Type u) [PartialOrder P] : (ofPartialOrder P).IsNormal :=
  (isNormal_ofPreorder_iff P).mpr inferInstance

end PreorderConstellation
end Constellation

/-! ### 4. Partial-Function Constellation $\mathcal{C}_X$, $\mathcal{I}_X$, and `PEquiv` -/

section PartialFunctions
variable {X : Type u}

/-- Partial identity function on a subset `S : Set X`, defined as `PFun.res id S`. -/
def pfunIdOn (S : Set X) : X →. X := PFun.res id S
lemma pfunIdOn_def (S : Set X) : pfunIdOn S = PFun.res id S := rfl
@[simp, grind =] theorem mem_pfunIdOn_iff {S : Set X} {x y : X} :
    y ∈ pfunIdOn S x ↔ x ∈ S ∧ x = y := by simp [pfunIdOn, PFun.mem_res]
@[simp, grind =] theorem dom_pfunIdOn (S : Set X) : (pfunIdOn S).Dom = S := by
  ext x; simp [PFun.mem_dom]
@[simp, grind =] theorem ran_pfunIdOn (S : Set X) : (pfunIdOn S).ran = S := by
  ext x; simp [PFun.ran]

private lemma pfun_comp_pfunIdOn_left {S : Set X} (s : X →. X) (hS : s.Dom = S) :
    s.comp (pfunIdOn S) = s := by
  refine PFun.ext fun x y ↦ ?_
  rw [PFun.comp_apply]
  refine (Part.mem_bind_iff (f := pfunIdOn S x) (g := s) (b := y)).trans ?_
  refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hxy ↦ ⟨x, ?_, hxy⟩⟩
  · exact (mem_pfunIdOn_iff.mp hz).2 ▸ hzy
  · refine mem_pfunIdOn_iff.mpr ⟨?_, rfl⟩
    rw [← hS]; exact (PFun.mem_dom s x).mpr ⟨y, hxy⟩

private lemma pfun_comp_pfunIdOn_right {S : Set X} (a : X →. X) (hsub : a.ran ⊆ S) :
    (pfunIdOn S).comp a = a := by
  refine PFun.ext fun x y ↦ ?_
  rw [PFun.comp_apply]
  refine (Part.mem_bind_iff (f := a x) (g := pfunIdOn S) (b := y)).trans ?_
  refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hxy ↦ ⟨y, hxy, mem_pfunIdOn_iff.mpr ⟨hsub ⟨x, hxy⟩, rfl⟩⟩⟩
  exact (mem_pfunIdOn_iff.mp hzy).2 ▸ hz

/-- The constellation $\mathcal{C}_X$ of partial functions `X →. X`, where `s · t` is defined iff
`s.ran ⊆ t.Dom`, in which case `s · t = t.comp s` ("first `s`, then `t`"), and `D(s)` is the
restriction of `id` to `s.Dom`. -/
noncomputable def pfunConstellation (X : Type u) : Constellation (X →. X) where
  mul? s t := by classical exact if s.ran ⊆ t.Dom then some (t.comp s) else none
  mul?_assoc_of_right {x y z w} hw := by
    classical
    by_cases hyz : y.ran ⊆ z.Dom
    · rw [ite_eq_left hyz, Option.bind_some] at hw
      by_cases hx_yz : x.ran ⊆ (z.comp y).Dom
      · rw [ite_eq_left hx_yz] at hw
        have hxy : x.ran ⊆ y.Dom := fun b hb ↦ by
          obtain ⟨c, hc⟩ := (PFun.mem_dom _ _).mp (hx_yz hb)
          obtain ⟨b', hb', _⟩ := Part.mem_bind_iff.mp hc
          exact Part.dom_iff_mem.mpr ⟨b', hb'⟩
        have hxy_z : (y.comp x).ran ⊆ z.Dom := by
          rintro b ⟨a, hb⟩
          obtain ⟨m, _, hbm⟩ := Part.mem_bind_iff.mp hb
          exact hyz ⟨m, hbm⟩
        rw [ite_eq_left hxy, Option.bind_some, ite_eq_left hxy_z, ← PFun.comp_assoc]
        exact hw
      · rw [ite_eq_right hx_yz] at hw; simp at hw
    · rw [ite_eq_right hyz] at hw; simp at hw
  comp_assoc {x y z} hxy hyz := by
    classical
    have hxy' : x.ran ⊆ y.Dom := by by_contra h; rw [ite_eq_right h] at hxy; simp at hxy
    have hyz' : y.ran ⊆ z.Dom := by by_contra h; rw [ite_eq_right h] at hyz; simp at hyz
    rw [ite_eq_left hyz', Option.bind_some]
    have hx_yz : x.ran ⊆ (z.comp y).Dom := by
      intro b hb
      obtain ⟨c, hbc⟩ := (PFun.mem_dom _ _).mp (hxy' hb)
      obtain ⟨d, hcd⟩ := (PFun.mem_dom _ _).mp (hyz' ⟨b, hbc⟩)
      exact (PFun.mem_dom _ _).mpr ⟨d, Part.mem_bind_iff.mpr ⟨c, hbc, hcd⟩⟩
    rw [ite_eq_left hx_yz]; simp
  existsUnique_dom s := by
    classical
    have hri_id : ∀ S : Set X,
        IsRightIdentity (fun a b : X →. X ↦ if a.ran ⊆ b.Dom then some (b.comp a) else none)
          (pfunIdOn S) := by
      intro S a ha
      dsimp only at ha ⊢
      have hsub : a.ran ⊆ (pfunIdOn S).Dom := by
        by_contra h; rw [ite_eq_right h] at ha; simp at ha
      rw [ite_eq_left hsub, pfun_comp_pfunIdOn_right a (dom_pfunIdOn S ▸ hsub)]
    have hds : (if (pfunIdOn s.Dom).ran ⊆ s.Dom then some (s.comp (pfunIdOn s.Dom)) else none) =
        some s := by
      rw [ran_pfunIdOn, ite_eq_left Set.Subset.rfl, pfun_comp_pfunIdOn_left s rfl]
    refine ⟨pfunIdOn s.Dom, ⟨hri_id s.Dom, hds⟩, fun e ⟨he, hes⟩ ↦ ?_⟩
    have heran : e.ran ⊆ s.Dom := by by_contra h; rw [ite_eq_right h] at hes; simp at hes
    rw [ite_eq_left heran] at hes
    have hcomp : s.comp e = s := Option.some.inj hes
    have hde : (if (pfunIdOn e.Dom).ran ⊆ e.Dom then some (e.comp (pfunIdOn e.Dom)) else none) =
        some (pfunIdOn e.Dom) := by
      apply he (pfunIdOn e.Dom)
      dsimp only
      rw [ran_pfunIdOn, ite_eq_left Set.Subset.rfl]
      simp
    rw [ran_pfunIdOn, ite_eq_left Set.Subset.rfl, pfun_comp_pfunIdOn_left e rfl] at hde
    have he_eq_id : e = pfunIdOn e.Dom := Option.some.inj hde
    have hdom_eq : e.Dom = s.Dom := by
      apply Set.Subset.antisymm
      · intro x hx
        rw [he_eq_id, dom_pfunIdOn] at hx
        exact heran (by rw [he_eq_id, ran_pfunIdOn]; exact hx)
      · intro x hx
        obtain ⟨y, hxy⟩ := (PFun.mem_dom s x).mp hx
        rw [← hcomp] at hxy
        obtain ⟨z, hxz, _⟩ := Part.mem_bind_iff.mp hxy
        exact (PFun.mem_dom e x).mpr ⟨z, hxz⟩
    rw [he_eq_id, hdom_eq]

@[simp, grind =] theorem pfunConstellation_comp_iff {s t : X →. X} :
    (pfunConstellation X).Comp s t ↔ s.ran ⊆ t.Dom := by
  classical
  change (if s.ran ⊆ t.Dom then some (t.comp s) else none).isSome ↔ s.ran ⊆ t.Dom
  split_ifs with h <;> simp [h]

theorem pfunConstellation_mul?_of_subset {s t : X →. X} (h : s.ran ⊆ t.Dom) :
    (pfunConstellation X).mul? s t = some (t.comp s) := by classical exact ite_eq_left h

@[simp, grind =] theorem pfunConstellation_mul {s t : X →. X}
    (h : (pfunConstellation X).Comp s t) :
    (pfunConstellation X).mul s t h = t.comp s :=
  (pfunConstellation X).mul_eq_of_mul?_eq_some
    (pfunConstellation_mul?_of_subset (pfunConstellation_comp_iff.mp h)) h

@[simp, grind =] theorem pfunConstellation_dom (s : X →. X) :
    (pfunConstellation X).dom s = pfunIdOn s.Dom := by
  symm
  apply (pfunConstellation X).dom_unique
  · intro a ha
    have hsub := pfunConstellation_comp_iff.mp ha
    rw [pfunConstellation_mul?_of_subset hsub]
    exact congrArg some (pfun_comp_pfunIdOn_right a (dom_pfunIdOn s.Dom ▸ hsub))
  · rw [pfunConstellation_mul?_of_subset (by simp), pfun_comp_pfunIdOn_left s rfl]

/-- The partial-function constellation $\mathcal{C}_X$ is normal. -/
theorem isNormal_pfunConstellation (X : Type u) : (pfunConstellation X).IsNormal := by
  rintro e f ⟨s, rfl⟩ ⟨t, rfl⟩ hef hfe
  simp only [pfunConstellation_dom, pfunConstellation_comp_iff, ran_pfunIdOn,
    dom_pfunIdOn] at hef hfe ⊢
  rw [Set.Subset.antisymm hef hfe]

end PartialFunctions

/-! ### 5. Subconstellations, $\mathcal{I}_X$, and `PEquiv` -/

/-- A subconstellation of a constellation `𝒬 : Constellation P`: a subset of `P` closed under the
constellation product wherever defined in `𝒬`, and closed under `𝒬.dom`. -/
@[ext]
structure Subconstellation {P : Type u} (𝒬 : Constellation P) where
  /-- Underlying carrier subset. -/
  carrier : Set P
  /-- Closure under `𝒬.mul` whenever the product is defined in `𝒬`. -/
  mul_mem' : ∀ ⦃x y : P⦄ (h : 𝒬.Comp x y), x ∈ carrier → y ∈ carrier → 𝒬.mul x y h ∈ carrier
  /-- Closure under `𝒬.dom`. -/
  dom_mem' : ∀ ⦃x : P⦄, x ∈ carrier → 𝒬.dom x ∈ carrier

namespace Subconstellation
variable {P : Type u} {𝒬 : Constellation P}

/-- `SetLike` instance on `Subconstellation 𝒬`. -/
instance instSetLike (𝒬 : Constellation P) : SetLike (Subconstellation 𝒬) P where
  coe := Subconstellation.carrier
  coe_injective S T h := by cases S; cases T; congr

@[simp, grind =] theorem mem_carrier {S : Subconstellation 𝒬} {x : P} :
    x ∈ S.carrier ↔ x ∈ (S : Set P) := Iff.rfl
theorem mul_mem (S : Subconstellation 𝒬) {x y : P} (h : 𝒬.Comp x y) (hx : x ∈ S) (hy : y ∈ S) :
    𝒬.mul x y h ∈ S := S.mul_mem' h hx hy
theorem dom_mem (S : Subconstellation 𝒬) {x : P} (hx : x ∈ S) : 𝒬.dom x ∈ S := S.dom_mem' hx

/-- Restricted partial multiplication on `S`. -/
noncomputable def subMul? (S : Subconstellation 𝒬) (x y : S) : Option S := by
  classical
  exact if h : 𝒬.Comp x.1 y.1 then some ⟨𝒬.mul x.1 y.1 h, S.mul_mem h x.2 y.2⟩ else none

/-- Induced constellation structure on a subconstellation `S` of `𝒬`. -/
noncomputable def toConstellation (S : Subconstellation 𝒬) : Constellation S where
  mul? := S.subMul?
  mul?_assoc_of_right {x y z w} hw := by
    classical
    dsimp [subMul?] at hw ⊢
    by_cases hyz : 𝒬.Comp y.1 z.1
    · rw [dite_eq_left hyz, Option.bind_some] at hw
      by_cases hx_yz : 𝒬.Comp x.1 (𝒬.mul y.1 z.1 hyz)
      · rw [dite_eq_left hx_yz] at hw
        have hw_val : 𝒬.mul x.1 (𝒬.mul y.1 z.1 hyz) hx_yz = w.1 :=
          congrArg Subtype.val (Option.some.inj hw)
        have hr : (𝒬.mul? y.1 z.1).bind (𝒬.mul? x.1 ·) = some w.1 := by
          rw [𝒬.mul?_eq_some hyz, Option.bind_some, 𝒬.mul?_eq_some hx_yz, hw_val]
        have hl := 𝒬.mul?_assoc_of_right hr
        have hxy : 𝒬.Comp x.1 y.1 := by
          cases h : 𝒬.mul? x.1 y.1 <;> simp_all [Constellation.Comp]
        rw [𝒬.mul?_eq_some hxy, Option.bind_some] at hl
        have hxy_z : 𝒬.Comp (𝒬.mul x.1 y.1 hxy) z.1 := by simp [Constellation.Comp, hl]
        rw [dite_eq_left hxy, Option.bind_some, dite_eq_left hxy_z]
        exact congrArg some (Subtype.ext (𝒬.mul_eq_of_mul?_eq_some hl hxy_z))
      · rw [dite_eq_right hx_yz] at hw; simp at hw
    · rw [dite_eq_right hyz] at hw; simp at hw
  comp_assoc {x y z} hxy hyz := by
    classical
    dsimp [subMul?] at hxy hyz ⊢
    have hxy' : 𝒬.Comp x.1 y.1 := by by_contra h; rw [dite_eq_right h] at hxy; simp at hxy
    have hyz' : 𝒬.Comp y.1 z.1 := by by_contra h; rw [dite_eq_right h] at hyz; simp at hyz
    rw [dite_eq_left hyz', Option.bind_some, dite_eq_left (𝒬.comp_mul_right hxy' hyz')]
    simp
  existsUnique_dom x := by
    classical
    let dx : S := ⟨𝒬.dom x.1, S.dom_mem x.2⟩
    have hri : IsRightIdentity S.subMul? dx := by
      intro a ha
      dsimp [subMul?] at ha ⊢
      have had : 𝒬.Comp a.1 (𝒬.dom x.1) := by by_contra h; rw [dite_eq_right h] at ha; simp at ha
      rw [dite_eq_left had]
      exact congrArg some (Subtype.ext (𝒬.mul_dom_right had))
    have hdx : S.subMul? dx x = some x := by
      dsimp [subMul?]
      rw [dite_eq_left (𝒬.comp_dom_self x.1)]
      exact congrArg some (Subtype.ext (𝒬.mul_dom_self x.1))
    refine ⟨dx, ⟨hri, hdx⟩, fun e ⟨he, hex⟩ ↦ Subtype.ext ?_⟩
    dsimp [subMul?] at hex
    have hex_c : 𝒬.Comp e.1 x.1 := by by_contra h; rw [dite_eq_right h] at hex; simp at hex
    rw [dite_eq_left hex_c] at hex
    have hex_eq : 𝒬.mul? e.1 x.1 = some x.1 :=
      (𝒬.mul?_eq_some hex_c).trans (congrArg some (congrArg Subtype.val (Option.some.inj hex)))
    have he_de : S.subMul? ⟨𝒬.dom e.1, S.dom_mem e.2⟩ e = some ⟨𝒬.dom e.1, S.dom_mem e.2⟩ := by
      apply he ⟨𝒬.dom e.1, S.dom_mem e.2⟩
      dsimp [subMul?]
      rw [dite_eq_left (𝒬.comp_dom_self e.1)]
      simp
    dsimp [subMul?] at he_de
    rw [dite_eq_left (𝒬.comp_dom_self e.1)] at he_de
    have he_eq_mul : 𝒬.dom e.1 = 𝒬.mul (𝒬.dom e.1) e.1 (𝒬.comp_dom_self e.1) :=
      congrArg Subtype.val (Option.some.inj he_de).symm
    have hdom_e : 𝒬.dom e.1 = e.1 := he_eq_mul.trans (𝒬.mul_dom_self e.1)
    have he_ri : IsRightIdentity 𝒬.mul? e.1 :=
      𝒬.isRightIdentity_iff_mem_projections.mpr ⟨e.1, hdom_e⟩
    exact 𝒬.dom_unique he_ri hex_eq

@[simp, grind =] theorem toConstellation_comp_iff (S : Subconstellation 𝒬) {x y : S} :
    S.toConstellation.Comp x y ↔ 𝒬.Comp x.1 y.1 := by
  classical
  change (S.subMul? x y).isSome = true ↔ 𝒬.Comp x.1 y.1
  dsimp [subMul?]
  split_ifs with h <;> simp [h]

@[simp, grind =] theorem toConstellation_coe_mul (S : Subconstellation 𝒬) {x y : S}
    (h : S.toConstellation.Comp x y) :
    (S.toConstellation.mul x y h : P) = 𝒬.mul x.1 y.1 ((S.toConstellation_comp_iff).mp h) := by
  classical
  have h' : 𝒬.Comp x.1 y.1 := (S.toConstellation_comp_iff).mp h
  have hm : S.toConstellation.mul? x y = some ⟨𝒬.mul x.1 y.1 h', S.mul_mem h' x.2 y.2⟩ :=
    dite_eq_left h'
  exact congrArg Subtype.val (S.toConstellation.mul_eq_of_mul?_eq_some hm h)

@[simp, grind =] theorem toConstellation_coe_dom (S : Subconstellation 𝒬) (x : S) :
    (S.toConstellation.dom x : P) = 𝒬.dom x.1 := by
  symm
  have hri : IsRightIdentity S.toConstellation.mul? ⟨𝒬.dom x.1, S.dom_mem x.2⟩ := by
    intro a ha
    have had : 𝒬.Comp a.1 (𝒬.dom x.1) := (S.toConstellation_comp_iff).mp ha
    rw [S.toConstellation.mul?_eq_some ha]
    exact congrArg some (Subtype.ext ((S.toConstellation_coe_mul ha).trans (𝒬.mul_dom_right had)))
  have hdx : S.toConstellation.mul? ⟨𝒬.dom x.1, S.dom_mem x.2⟩ x = some x := by
    have hc : S.toConstellation.Comp ⟨𝒬.dom x.1, S.dom_mem x.2⟩ x :=
      (S.toConstellation_comp_iff).mpr (𝒬.comp_dom_self x.1)
    rw [S.toConstellation.mul?_eq_some hc]
    exact congrArg some (Subtype.ext ((S.toConstellation_coe_mul hc).trans (𝒬.mul_dom_self x.1)))
  exact congrArg Subtype.val (S.toConstellation.dom_unique hri hdx)

theorem isNormal_toConstellation (S : Subconstellation 𝒬) (hN : 𝒬.IsNormal) :
    S.toConstellation.IsNormal := by
  rintro e f ⟨x, rfl⟩ ⟨y, rfl⟩ hef hfe
  ext
  simp only [toConstellation_coe_dom]
  exact hN (𝒬.dom_mem_projections x.1) (𝒬.dom_mem_projections y.1)
    (by simpa using (S.toConstellation_comp_iff).mp hef)
    (by simpa using (S.toConstellation_comp_iff).mp hfe)

end Subconstellation

section InjectivePFunAndPEquiv

/-- Predicate asserting that a partial map `f : X →. X` is one-to-one on its domain. -/
def IsInjPFun {X : Type u} (f : X →. X) : Prop :=
  ∀ ⦃x₁ x₂ y : X⦄, y ∈ f x₁ → y ∈ f x₂ → x₁ = x₂
lemma isInjPFun_def {X : Type u} (f : X →. X) :
    IsInjPFun f = (∀ ⦃x₁ x₂ y : X⦄, y ∈ f x₁ → y ∈ f x₂ → x₁ = x₂) := rfl
@[simp, grind =] theorem isInjPFun_iff {X : Type u} {f : X →. X} :
    IsInjPFun f ↔ ∀ ⦃x₁ x₂ y : X⦄, y ∈ f x₁ → y ∈ f x₂ → x₁ = x₂ := Iff.rfl

/-- The subconstellation $\mathcal{I}_X$ of $\mathcal{C}_X$ consisting of injective partial maps on
`X`. -/
noncomputable def injPFunSubconstellation (X : Type u) :
    Subconstellation (pfunConstellation X) where
  carrier := {f : X →. X | IsInjPFun f}
  mul_mem' {s t} h hs ht := by
    rw [pfunConstellation_mul h]
    intro x₁ x₂ z hz₁ hz₂
    obtain ⟨y₁, hy₁, hzy₁⟩ := Part.mem_bind_iff.mp hz₁
    obtain ⟨y₂, hy₂, hzy₂⟩ := Part.mem_bind_iff.mp hz₂
    exact hs hy₁ ((ht hzy₁ hzy₂) ▸ hy₂)
  dom_mem' {s} _ := by
    rw [pfunConstellation_dom]
    intro x₁ x₂ y hy₁ hy₂
    simp only [mem_pfunIdOn_iff] at hy₁ hy₂
    exact hy₁.2.trans hy₂.2.symm

@[simp, grind =] theorem mem_injPFunSubconstellation_iff {X : Type u} {f : X →. X} :
    f ∈ injPFunSubconstellation X ↔ IsInjPFun f := Iff.rfl

private lemma pequiv_trans_ofSet_right {X : Type u} (a : X ≃. X) {S : Set X}
    [DecidablePred (· ∈ S)] (ha : ∀ x : X, (a x).isSome → ((a x).bind (PEquiv.ofSet S)).isSome) :
    a.trans (PEquiv.ofSet S) = a := by
  refine PEquiv.ext fun x ↦ ?_
  rcases hax : a x with _ | y
  · change (a x).bind (PEquiv.ofSet S) = none; simp [hax]
  · have hyS : ((a x).bind (PEquiv.ofSet S)).isSome := ha x (by simp [hax])
    rw [hax, Option.bind_some] at hyS
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hyS
    obtain ⟨rfl, hzS⟩ := PEquiv.ofSet_eq_some_iff.mp hz
    exact (PEquiv.trans_eq_some a (PEquiv.ofSet S) x z).mpr
      ⟨z, hax, PEquiv.ofSet_eq_some_self_iff.mpr hzS⟩

private lemma pequiv_ofSet_dom_trans {X : Type u} (f : X ≃. X)
    [DecidablePred (· ∈ {x : X | (f x).isSome})] :
    (PEquiv.ofSet {x : X | (f x).isSome}).trans f = f := by
  refine PEquiv.ext fun x ↦ ?_
  rcases hfx : f x with _ | y
  · have hdx : PEquiv.ofSet {x : X | (f x).isSome} x = none := by
      rw [Option.eq_none_iff_forall_not_mem]
      intro z hz; obtain ⟨rfl, hzf⟩ := PEquiv.ofSet_eq_some_iff.mp hz; simp [hfx] at hzf
    change (PEquiv.ofSet {x : X | (f x).isSome} x).bind f = none; simp [hdx]
  · have hdx : PEquiv.ofSet {x : X | (f x).isSome} x = some x :=
      PEquiv.ofSet_eq_some_iff.mpr ⟨rfl, by simp [hfx]⟩
    exact (PEquiv.trans_eq_some _ f x y).mpr ⟨x, hdx, hfx⟩

private lemma pequiv_ofSet_dom_comp {X : Type u} (f : X ≃. X)
    [DecidablePred (· ∈ {x : X | (f x).isSome})] :
    ∀ x : X, (PEquiv.ofSet {x : X | (f x).isSome} x).isSome →
      ((PEquiv.ofSet {x : X | (f x).isSome} x).bind f).isSome := by
  intro x hx
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨rfl, hyf⟩ := PEquiv.ofSet_eq_some_iff.mp hy
  rwa [hy, Option.bind_some]

/-- Constellation structure on `X ≃. X` (`PEquiv X X`), where `f · g = f.trans g` is defined iff
every `x` with `(f x).isSome` satisfies `((f x).bind g).isSome`, and `D(f) = PEquiv.ofSet` of the
domain of `f`. -/
noncomputable def pequivConstellation (X : Type u) : Constellation (X ≃. X) where
  mul? f g := by
    classical
    exact if ∀ x : X, (f x).isSome → ((f x).bind g).isSome then some (f.trans g) else none
  mul?_assoc_of_right {f g h w} hw := by
    classical
    by_cases hgh : ∀ x : X, (g x).isSome → ((g x).bind h).isSome
    · rw [ite_eq_left hgh, Option.bind_some] at hw
      by_cases hf_gh : ∀ x : X, (f x).isSome → ((f x).bind (g.trans h)).isSome
      · rw [ite_eq_left hf_gh] at hw
        have hfg : ∀ x : X, (f x).isSome → ((f x).bind g).isSome := by
          intro x hx
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
          have h1 := hf_gh x hx; rw [hy, Option.bind_some] at h1
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h1
          obtain ⟨b, hb, _⟩ := (PEquiv.trans_eq_some g h y z).mp hz
          simp [hy, hb]
        have hfg_h : ∀ x : X, ((f.trans g) x).isSome → (((f.trans g) x).bind h).isSome := by
          intro x hx
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hx
          obtain ⟨y, hy, hzy⟩ := (PEquiv.trans_eq_some f g x z).mp hz
          rw [hz, Option.bind_some]
          have h1 := hgh y (by simp [hzy])
          rwa [hzy, Option.bind_some] at h1
        rw [ite_eq_left hfg, Option.bind_some, ite_eq_left hfg_h, PEquiv.trans_assoc]
        exact hw
      · rw [ite_eq_right hf_gh] at hw; simp at hw
    · rw [ite_eq_right hgh] at hw; simp at hw
  comp_assoc {f g h} hfg hgh := by
    classical
    have hfg' : ∀ x : X, (f x).isSome → ((f x).bind g).isSome := by
      by_contra hn; rw [ite_eq_right hn] at hfg; simp at hfg
    have hgh' : ∀ x : X, (g x).isSome → ((g x).bind h).isSome := by
      by_contra hn; rw [ite_eq_right hn] at hgh; simp at hgh
    rw [ite_eq_left hgh', Option.bind_some]
    have hf_gh : ∀ x : X, (f x).isSome → ((f x).bind (g.trans h)).isSome := by
      intro x hx
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
      have h1 := hfg' x hx; rw [hy, Option.bind_some] at h1
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h1
      have h2 := hgh' y (by simp [hz])
      rw [hz, Option.bind_some] at h2
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h2
      rw [hy, Option.bind_some]
      simp [(PEquiv.trans_eq_some g h y w).mpr ⟨z, hz, hw⟩]
    rw [ite_eq_left hf_gh]; simp
  existsUnique_dom f := by
    classical
    let df : X ≃. X := PEquiv.ofSet {x : X | (f x).isSome}
    have hri_set : ∀ (S : Set X) [DecidablePred (· ∈ S)],
        IsRightIdentity
          (fun a b : X ≃. X ↦
            if ∀ x : X, (a x).isSome → ((a x).bind b).isSome then some (a.trans b) else none)
          (PEquiv.ofSet S) := by
      intro S _ a ha
      dsimp only at ha ⊢
      have ha' : ∀ x : X, (a x).isSome → ((a x).bind (PEquiv.ofSet S)).isSome := by
        by_contra hn; rw [ite_eq_right hn] at ha; simp at ha
      rw [ite_eq_left ha', pequiv_trans_ofSet_right a ha']
    have hdf_f :
        (if ∀ x : X, (df x).isSome → ((df x).bind f).isSome then some (df.trans f) else none) =
          some f := by
      rw [ite_eq_left (pequiv_ofSet_dom_comp f), pequiv_ofSet_dom_trans f]
    refine ⟨df, ⟨hri_set _, hdf_f⟩, fun e ⟨he, hef⟩ ↦ ?_⟩
    have hef_c : ∀ x : X, (e x).isSome → ((e x).bind f).isSome := by
      by_contra hn; rw [ite_eq_right hn] at hef; simp at hef
    rw [ite_eq_left hef_c] at hef
    have htr : e.trans f = f := Option.some.inj hef
    let de : X ≃. X := PEquiv.ofSet {x : X | (e x).isSome}
    have hde_e :
        (if ∀ x : X, (de x).isSome → ((de x).bind e).isSome then some (de.trans e) else none) =
          some de := by
      apply he de
      dsimp only
      rw [ite_eq_left (pequiv_ofSet_dom_comp e)]; simp
    rw [ite_eq_left (pequiv_ofSet_dom_comp e), pequiv_ofSet_dom_trans e] at hde_e
    have he_eq_de : e = de := Option.some.inj hde_e
    ext x
    rw [he_eq_de]
    have hiff : (e x).isSome ↔ (f x).isSome := by
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have h1 := hef_c x hx
        rw [he_eq_de] at hx h1
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
        obtain ⟨rfl, _⟩ := PEquiv.ofSet_eq_some_iff.mp hy
        rwa [hy, Option.bind_some] at h1
      · rw [← htr] at hx
        change ((e x).bind f).isSome at hx
        cases h : e x <;> simp_all
    by_cases hfx : (f x).isSome
    · rw [PEquiv.ofSet_eq_some_iff.mpr ⟨rfl, hiff.mpr hfx⟩,
        PEquiv.ofSet_eq_some_iff.mpr ⟨rfl, hfx⟩]
    · have hex : ¬ (e x).isSome := fun h ↦ hfx (hiff.mp h)
      have h1 : de x = none := by
        rw [Option.eq_none_iff_forall_not_mem]
        intro z hz; obtain ⟨rfl, hze⟩ := PEquiv.ofSet_eq_some_iff.mp hz; exact hex hze
      have h2 : df x = none := by
        rw [Option.eq_none_iff_forall_not_mem]
        intro z hz; obtain ⟨rfl, hzf⟩ := PEquiv.ofSet_eq_some_iff.mp hz; exact hfx hzf
      simp [h1, h2]

@[simp, grind =] theorem pequivConstellation_comp_iff {X : Type u} {f g : X ≃. X} :
    (pequivConstellation X).Comp f g ↔ ∀ x : X, (f x).isSome → ((f x).bind g).isSome := by
  classical
  change (if ∀ x : X, (f x).isSome → ((f x).bind g).isSome then some (f.trans g) else none).isSome =
    true ↔ _
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by simp) h

theorem pequivConstellation_mul?_of_comp {X : Type u} {f g : X ≃. X}
    (h : ∀ x : X, (f x).isSome → ((f x).bind g).isSome) :
    (pequivConstellation X).mul? f g = some (f.trans g) := by
  classical exact ite_eq_left h

@[simp, grind =] theorem pequivConstellation_mul {X : Type u} {f g : X ≃. X}
    (h : (pequivConstellation X).Comp f g) :
    (pequivConstellation X).mul f g h = f.trans g :=
  (pequivConstellation X).mul_eq_of_mul?_eq_some
    (pequivConstellation_mul?_of_comp (pequivConstellation_comp_iff.mp h)) h

@[simp, grind =] theorem pequivConstellation_dom {X : Type u} (f : X ≃. X)
    [DecidablePred (· ∈ {x : X | (f x).isSome})] :
    (pequivConstellation X).dom f = PEquiv.ofSet {x : X | (f x).isSome} := by
  symm
  apply (pequivConstellation X).dom_unique
  · intro a ha
    have hc := pequivConstellation_comp_iff.mp ha
    rw [pequivConstellation_mul?_of_comp hc, pequiv_trans_ofSet_right a hc]
  · rw [pequivConstellation_mul?_of_comp (pequiv_ofSet_dom_comp f), pequiv_ofSet_dom_trans f]

end InjectivePFunAndPEquiv

/-! ### 6. Radiants, Embeddings, Isomorphisms, and Cayley's Theorem -/

section Radiants
variable {P₁ : Type u} {P₂ : Type v} {P₃ : Type w}
variable (𝒬₁ : Constellation P₁) (𝒬₂ : Constellation P₂) (𝒬₃ : Constellation P₃)

/-- A radiant `ρ : P₁ → P₂` between constellations: preserves `dom` and maps composable products to
composable products with `ρ (s · t) = ρ s · ρ t`. -/
def IsRadiant (ρ : P₁ → P₂) : Prop :=
  (∀ ⦃s t : P₁⦄, 𝒬₁.Comp s t → 𝒬₂.mul? (ρ s) (ρ t) = (𝒬₁.mul? s t).map ρ) ∧
  (∀ s : P₁, 𝒬₂.dom (ρ s) = ρ (𝒬₁.dom s))
lemma isRadiant_def (ρ : P₁ → P₂) :
    IsRadiant 𝒬₁ 𝒬₂ ρ =
      ((∀ ⦃s t : P₁⦄, 𝒬₁.Comp s t → 𝒬₂.mul? (ρ s) (ρ t) = (𝒬₁.mul? s t).map ρ) ∧
        (∀ s : P₁, 𝒬₂.dom (ρ s) = ρ (𝒬₁.dom s))) := rfl
@[simp, grind =] theorem isRadiant_iff {𝒬₁ : Constellation P₁} {𝒬₂ : Constellation P₂}
    {ρ : P₁ → P₂} :
    IsRadiant 𝒬₁ 𝒬₂ ρ ↔
      (∀ ⦃s t : P₁⦄, 𝒬₁.Comp s t → 𝒬₂.mul? (ρ s) (ρ t) = (𝒬₁.mul? s t).map ρ) ∧
      (∀ s : P₁, 𝒬₂.dom (ρ s) = ρ (𝒬₁.dom s)) := Iff.rfl

/-- A strong radiant `ρ : P₁ → P₂`: a radiant for which `s · t` exists iff `ρ s · ρ t` exists. -/
def IsStrongRadiant (ρ : P₁ → P₂) : Prop :=
  IsRadiant 𝒬₁ 𝒬₂ ρ ∧ ∀ s t : P₁, (𝒬₁.Comp s t ↔ 𝒬₂.Comp (ρ s) (ρ t))
lemma isStrongRadiant_def (ρ : P₁ → P₂) :
    IsStrongRadiant 𝒬₁ 𝒬₂ ρ =
      (IsRadiant 𝒬₁ 𝒬₂ ρ ∧ ∀ s t : P₁, (𝒬₁.Comp s t ↔ 𝒬₂.Comp (ρ s) (ρ t))) := rfl
@[simp, grind =] theorem isStrongRadiant_iff {𝒬₁ : Constellation P₁} {𝒬₂ : Constellation P₂}
    {ρ : P₁ → P₂} :
    IsStrongRadiant 𝒬₁ 𝒬₂ ρ ↔
      IsRadiant 𝒬₁ 𝒬₂ ρ ∧ ∀ s t : P₁, (𝒬₁.Comp s t ↔ 𝒬₂.Comp (ρ s) (ρ t)) := Iff.rfl

namespace IsRadiant
variable {𝒬₁ : Constellation P₁} {𝒬₂ : Constellation P₂} {𝒬₃ : Constellation P₃} {ρ : P₁ → P₂}
theorem map_mul? (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) {s t : P₁} (hst : 𝒬₁.Comp s t) :
    𝒬₂.mul? (ρ s) (ρ t) = (𝒬₁.mul? s t).map ρ := hρ.1 hst
theorem map_dom (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) (s : P₁) : ρ (𝒬₁.dom s) = 𝒬₂.dom (ρ s) := (hρ.2 s).symm
theorem comp_map (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) {s t : P₁} (hst : 𝒬₁.Comp s t) :
    𝒬₂.Comp (ρ s) (ρ t) := by
  rw [Constellation.comp_iff_isSome, hρ.map_mul? hst, Option.isSome_map]; exact hst
theorem map_mul (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) {s t : P₁} (hst : 𝒬₁.Comp s t) :
    ρ (𝒬₁.mul s t hst) = 𝒬₂.mul (ρ s) (ρ t) (hρ.comp_map hst) := by
  symm
  refine 𝒬₂.mul_eq_of_mul?_eq_some ?_ (hρ.comp_map hst)
  have hm := hρ.map_mul? hst
  rwa [𝒬₁.mul?_eq_some hst, Option.map_some] at hm
theorem map_mem_projections (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) {e : P₁} (he : e ∈ 𝒬₁.projections) :
    ρ e ∈ 𝒬₂.projections := by
  rcases he with ⟨s, rfl⟩; rw [hρ.map_dom s]; exact 𝒬₂.dom_mem_projections (ρ s)
theorem map_natLE (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) {s t : P₁} (hst : 𝒬₁.NatLE s t) :
    𝒬₂.NatLE (ρ s) (ρ t) := by
  rw [𝒬₁.natLE_iff_mul?_dom] at hst
  rw [𝒬₂.natLE_iff_mul?_dom, ← hρ.map_dom]
  have hm := hρ.map_mul? (by simp [Constellation.Comp, hst] : 𝒬₁.Comp (𝒬₁.dom s) t)
  rwa [hst, Option.map_some] at hm
theorem id (𝒬 : Constellation P₁) : IsRadiant 𝒬 𝒬 _root_.id :=
  ⟨fun _ _ _ ↦ by simp, fun _ ↦ rfl⟩
theorem comp {σ : P₂ → P₃} (hσ : IsRadiant 𝒬₂ 𝒬₃ σ) (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) :
    IsRadiant 𝒬₁ 𝒬₃ (σ ∘ ρ) :=
  ⟨fun _ _ hst ↦ by simp [hσ.map_mul? (hρ.comp_map hst), hρ.map_mul? hst, Option.map_map],
   fun s ↦ by simp [hσ.2 (ρ s), hρ.2 s]⟩
end IsRadiant

theorem isStrongRadiant_iff_mul?_eq {𝒬₁ : Constellation P₁} {𝒬₂ : Constellation P₂} {ρ : P₁ → P₂} :
    IsStrongRadiant 𝒬₁ 𝒬₂ ρ ↔
      (∀ s t : P₁, 𝒬₂.mul? (ρ s) (ρ t) = (𝒬₁.mul? s t).map ρ) ∧
      (∀ s : P₁, 𝒬₂.dom (ρ s) = ρ (𝒬₁.dom s)) := by
  refine ⟨fun ⟨hρ, hrefl⟩ ↦ ⟨fun s t ↦ ?_, hρ.2⟩, fun ⟨hm, hd⟩ ↦ ⟨⟨fun _ _ _ ↦ hm _ _, hd⟩, ?_⟩⟩
  · by_cases hst : 𝒬₁.Comp s t
    · exact hρ.1 hst
    · rw [𝒬₁.mul?_eq_none_iff.mpr hst, 𝒬₂.mul?_eq_none_iff.mpr (mt (hrefl s t).mpr hst),
        Option.map_none]
  · intro s t
    rw [Constellation.comp_iff_isSome, Constellation.comp_iff_isSome, hm s t, Option.isSome_map]

/-- Bundled radiant between constellations. -/
@[ext]
structure Radiant (𝒬₁ : Constellation P₁) (𝒬₂ : Constellation P₂) where
  /-- Underlying function. -/
  toFun : P₁ → P₂
  /-- Radiant property. -/
  isRadiant' : IsRadiant 𝒬₁ 𝒬₂ toFun

/-- `FunLike` instance on `Radiant 𝒬₁ 𝒬₂`. -/
instance instFunLikeRadiant (𝒬₁ : Constellation P₁) (𝒬₂ : Constellation P₂) :
    FunLike (Radiant 𝒬₁ 𝒬₂) P₁ P₂ where
  coe := Radiant.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace Radiant
variable {𝒬₁ : Constellation P₁} {𝒬₂ : Constellation P₂} {𝒬₃ : Constellation P₃}
theorem isRadiant (f : Radiant 𝒬₁ 𝒬₂) : IsRadiant 𝒬₁ 𝒬₂ f := f.isRadiant'
@[simp, grind =] theorem map_dom (f : Radiant 𝒬₁ 𝒬₂) (s : P₁) : f (𝒬₁.dom s) = 𝒬₂.dom (f s) :=
  f.isRadiant.map_dom s
/-- Identity radiant. -/
def id (𝒬 : Constellation P₁) : Radiant 𝒬 𝒬 := ⟨_root_.id, IsRadiant.id 𝒬⟩
/-- Composition of radiants. -/
def comp (g : Radiant 𝒬₂ 𝒬₃) (f : Radiant 𝒬₁ 𝒬₂) : Radiant 𝒬₁ 𝒬₃ :=
  ⟨g ∘ f, g.isRadiant.comp f.isRadiant⟩
@[simp, grind =] theorem id_apply (𝒬 : Constellation P₁) (s : P₁) :
    (Radiant.id 𝒬 : P₁ → P₁) s = s := rfl
@[simp, grind =] theorem comp_apply (g : Radiant 𝒬₂ 𝒬₃) (f : Radiant 𝒬₁ 𝒬₂) (s : P₁) :
    g.comp f s = g (f s) := rfl
end Radiant

/-- Bundled constellation embedding: a strong injective radiant. -/
@[ext]
structure ConstellationEmbedding (𝒬₁ : Constellation P₁) (𝒬₂ : Constellation P₂) where
  /-- Underlying injective map. -/
  toFun : P₁ → P₂
  /-- Injectivity of `toFun`. -/
  injective' : Function.Injective toFun
  /-- Strong radiant property of `toFun`. -/
  isStrongRadiant' : IsStrongRadiant 𝒬₁ 𝒬₂ toFun

/-- `FunLike` instance on `ConstellationEmbedding 𝒬₁ 𝒬₂`. -/
instance instFunLikeConstellationEmbedding (𝒬₁ : Constellation P₁) (𝒬₂ : Constellation P₂) :
    FunLike (ConstellationEmbedding 𝒬₁ 𝒬₂) P₁ P₂ where
  coe := ConstellationEmbedding.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Bundled constellation isomorphism: an equivalence that is a radiant in both directions
(equivalently, a strong bijective radiant). -/
@[ext]
structure ConstellationIso (𝒬₁ : Constellation P₁) (𝒬₂ : Constellation P₂) extends P₁ ≃ P₂ where
  /-- Forward radiant property. -/
  isRadiant_toFun : IsRadiant 𝒬₁ 𝒬₂ toEquiv
  /-- Inverse radiant property. -/
  isRadiant_invFun : IsRadiant 𝒬₂ 𝒬₁ toEquiv.symm

/-- `EquivLike` instance on `ConstellationIso 𝒬₁ 𝒬₂`. -/
instance instEquivLikeConstellationIso (𝒬₁ : Constellation P₁) (𝒬₂ : Constellation P₂) :
    EquivLike (ConstellationIso 𝒬₁ 𝒬₂) P₁ P₂ where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h)

/-- An isomorphism of constellations is a strong bijective radiant if and only if it is a radiant
with a radiant inverse. -/
theorem isIso_iff_isStrongRadiant_and_bijective {𝒬₁ : Constellation P₁} {𝒬₂ : Constellation P₂}
    {ρ : P₁ → P₂} :
    (IsStrongRadiant 𝒬₁ 𝒬₂ ρ ∧ Function.Bijective ρ) ↔
      ∃ e : P₁ ≃ P₂, (e : P₁ → P₂) = ρ ∧ IsRadiant 𝒬₁ 𝒬₂ e ∧ IsRadiant 𝒬₂ 𝒬₁ e.symm := by
  refine ⟨fun ⟨⟨hρ, hrefl⟩, hbij⟩ ↦ ?_, fun ⟨e, hρ, he, he_symm⟩ ↦ ?_⟩
  · let e := Equiv.ofBijective ρ hbij
    have he_coe : (e : P₁ → P₂) = ρ := rfl
    refine ⟨e, rfl, hρ, ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩⟩
    · have hc : 𝒬₁.Comp (e.symm x) (e.symm y) := by
        rw [hrefl (e.symm x) (e.symm y)]
        change 𝒬₂.Comp (e (e.symm x)) (e (e.symm y))
        rwa [e.apply_symm_apply, e.apply_symm_apply]
      have hm := hρ.1 hc
      change 𝒬₂.mul? (e (e.symm x)) (e (e.symm y)) = (𝒬₁.mul? (e.symm x) (e.symm y)).map ρ at hm
      rw [e.apply_symm_apply, e.apply_symm_apply, 𝒬₁.mul?_eq_some hc] at hm
      rw [𝒬₂.mul?_eq_some hxy] at hm
      have hval := congrArg e.symm (Option.some.inj hm)
      rw [← he_coe, e.symm_apply_apply] at hval
      rw [𝒬₂.mul?_eq_some hxy, Option.map_some, hval, 𝒬₁.mul?_eq_some hc]
    · apply e.injective
      rw [e.apply_symm_apply]
      change ρ (𝒬₁.dom (e.symm x)) = 𝒬₂.dom x
      rw [hρ.map_dom]
      change 𝒬₂.dom (e (e.symm x)) = 𝒬₂.dom x
      rw [e.apply_symm_apply]
  · subst hρ
    refine ⟨⟨he, fun s t ↦ ⟨he.comp_map, fun hst ↦ ?_⟩⟩, e.bijective⟩
    simpa using he_symm.comp_map hst

namespace ConstellationIso
variable {𝒬₁ : Constellation P₁} {𝒬₂ : Constellation P₂} {𝒬₃ : Constellation P₃}

/-- Identity constellation isomorphism. -/
def refl (𝒬 : Constellation P₁) : ConstellationIso 𝒬 𝒬 :=
  ⟨Equiv.refl P₁, IsRadiant.id 𝒬, IsRadiant.id 𝒬⟩

/-- Inverse of a constellation isomorphism. -/
def symm (e : ConstellationIso 𝒬₁ 𝒬₂) : ConstellationIso 𝒬₂ 𝒬₁ :=
  ⟨e.toEquiv.symm, e.isRadiant_invFun, e.isRadiant_toFun⟩

/-- Composition of constellation isomorphisms. -/
def trans (e₁ : ConstellationIso 𝒬₁ 𝒬₂) (e₂ : ConstellationIso 𝒬₂ 𝒬₃) : ConstellationIso 𝒬₁ 𝒬₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.isRadiant_toFun.comp e₁.isRadiant_toFun,
    e₁.isRadiant_invFun.comp e₂.isRadiant_invFun⟩

/-- Construct a `ConstellationIso` from a strong bijective radiant. -/
noncomputable def ofStrongBijective {ρ : P₁ → P₂} (hstr : IsStrongRadiant 𝒬₁ 𝒬₂ ρ)
    (hbij : Function.Bijective ρ) : ConstellationIso 𝒬₁ 𝒬₂ :=
  let h := (isIso_iff_isStrongRadiant_and_bijective).mp ⟨hstr, hbij⟩
  ⟨Classical.choose h, (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2⟩

theorem isStrongRadiant (e : ConstellationIso 𝒬₁ 𝒬₂) : IsStrongRadiant 𝒬₁ 𝒬₂ e :=
  ((isIso_iff_isStrongRadiant_and_bijective).mpr ⟨e.toEquiv, rfl, e.isRadiant_toFun,
    e.isRadiant_invFun⟩).1

end ConstellationIso

namespace ConstellationEmbedding
variable {𝒬₁ : Constellation P₁} {𝒬₂ : Constellation P₂}

theorem injective (f : ConstellationEmbedding 𝒬₁ 𝒬₂) : Function.Injective f := f.injective'
theorem isStrongRadiant (f : ConstellationEmbedding 𝒬₁ 𝒬₂) : IsStrongRadiant 𝒬₁ 𝒬₂ f :=
  f.isStrongRadiant'
theorem isRadiant (f : ConstellationEmbedding 𝒬₁ 𝒬₂) : IsRadiant 𝒬₁ 𝒬₂ f := f.isStrongRadiant.1

/-- The image of a constellation embedding `f : 𝒬₁ → 𝒬₂` is a subconstellation of `𝒬₂`. -/
def rangeSubconstellation (f : ConstellationEmbedding 𝒬₁ 𝒬₂) : Subconstellation 𝒬₂ where
  carrier := Set.range f
  mul_mem' {_ _} h := by
    rintro ⟨s, rfl⟩ ⟨t, rfl⟩
    have hst : 𝒬₁.Comp s t := (f.isStrongRadiant.2 s t).mpr h
    exact ⟨𝒬₁.mul s t hst, f.isRadiant.map_mul hst⟩
  dom_mem' {_} := by rintro ⟨s, rfl⟩; exact ⟨𝒬₁.dom s, f.isRadiant.map_dom s⟩

/-- A constellation embedding induces a constellation isomorphism onto its range
subconstellation. -/
noncomputable def isoRangeSubconstellation (f : ConstellationEmbedding 𝒬₁ 𝒬₂) :
    ConstellationIso 𝒬₁ f.rangeSubconstellation.toConstellation := by
  let e : P₁ ≃ f.rangeSubconstellation :=
    ⟨fun s ↦ ⟨f s, ⟨s, rfl⟩⟩, (Equiv.ofInjective f f.injective).symm,
      fun s ↦ (Equiv.ofInjective f f.injective).left_inv s,
      fun y ↦ Subtype.ext (congrArg Subtype.val
        ((Equiv.ofInjective f f.injective).right_inv ⟨y.1, y.2⟩))⟩
  refine ConstellationIso.ofStrongBijective (ρ := e) ⟨⟨?_, ?_⟩, ?_⟩ e.bijective
  · intro s t hst
    have hec : f.rangeSubconstellation.toConstellation.Comp (e s) (e t) :=
      (f.rangeSubconstellation.toConstellation_comp_iff).mpr (f.isRadiant.comp_map hst)
    rw [𝒬₁.mul?_eq_some hst, Option.map_some,
      f.rangeSubconstellation.toConstellation.mul?_eq_some hec]
    congr 1
    apply Subtype.ext
    rw [f.rangeSubconstellation.toConstellation_coe_mul hec]
    exact (f.isRadiant.map_mul hst).symm
  · intro s
    apply Subtype.ext
    rw [f.rangeSubconstellation.toConstellation_coe_dom]
    exact (f.isRadiant.map_dom s).symm
  · intro s t
    rw [f.rangeSubconstellation.toConstellation_comp_iff]
    exact f.isStrongRadiant.2 s t

end ConstellationEmbedding
end Radiants

section PEquivIsoAndCayley

/-- Equivalence between injective partial maps `{f : X →. X // IsInjPFun f}` and `X ≃. X`. -/
noncomputable def injPFunEquivPEquiv (X : Type u) :
    (injPFunSubconstellation X) ≃ (X ≃. X) where
  toFun f := by
    classical
    exact
      { toFun := fun x ↦ @Part.toOption _ (f.1 x) (Classical.dec _)
        invFun := fun y ↦
          if h : ∃ x, y ∈ f.1 x then some (Classical.choose h) else none
        inv := fun x y ↦ by
          by_cases h : ∃ x', y ∈ f.1 x'
          · rw [dite_eq_left h]
            simp only [Option.some.injEq]
            refine ⟨fun hc ↦ ?_, fun hopt ↦ ?_⟩
            · subst hc; exact Part.mem_toOption.mpr (Classical.choose_spec h)
            · exact f.2 (Classical.choose_spec h) (Part.mem_toOption.mp hopt)
          · rw [dite_eq_right h]
            simp only [reduceCtorEq, false_iff]
            intro hopt; exact h ⟨x, Part.mem_toOption.mp hopt⟩ }
  invFun g :=
    ⟨fun x ↦ Part.ofOption (g x), fun _ _ _ hy₁ hy₂ ↦
      g.inj (Part.mem_ofOption.mp hy₁) (Part.mem_ofOption.mp hy₂)⟩
  left_inv f := by
    classical
    ext x y
    change y ∈ Part.ofOption (@Part.toOption _ (f.1 x) (Classical.dec _)) ↔ y ∈ f.1 x
    rw [Part.mem_ofOption, Part.mem_toOption]
  right_inv g := by
    classical
    refine PEquiv.ext fun x ↦ ?_
    have hmem : ∀ a : X, (@Part.toOption _ (Part.ofOption (g x)) (Classical.propDecidable _)) =
        some a ↔ g x = some a := fun a ↦ by
      rw [@Part.toOption_eq_some_iff _ (Part.ofOption (g x)) (Classical.propDecidable _) a,
        Part.mem_ofOption, Option.mem_def]
    rcases hgx : g x with _ | y
    · change @Part.toOption _ (Part.ofOption (g x)) (Classical.propDecidable _) = none
      rw [Option.eq_none_iff_forall_not_mem]
      intro a ha
      rw [Option.mem_def, hmem a, hgx] at ha
      simp at ha
    · change @Part.toOption _ (Part.ofOption (g x)) (Classical.propDecidable _) = some y
      exact (hmem y).mpr hgx

/-- Constellation isomorphism between $\mathcal{I}_X$
(`(injPFunSubconstellation X).toConstellation`) and `pequivConstellation X`. -/
noncomputable def injPFunConstellationIsoPEquiv (X : Type u) :
    ConstellationIso (injPFunSubconstellation X).toConstellation (pequivConstellation X) := by
  classical
  let e := injPFunEquivPEquiv X
  have hmem : ∀ (f : injPFunSubconstellation X) (x y : X), (e f) x = some y ↔ y ∈ f.1 x :=
    fun f x y ↦ @Part.toOption_eq_some_iff X (f.1 x) (Classical.propDecidable _) y
  have hcomp : ∀ s t : injPFunSubconstellation X,
      (injPFunSubconstellation X).toConstellation.Comp s t ↔
        (pequivConstellation X).Comp (e s) (e t) := by
    intro s t
    rw [(injPFunSubconstellation X).toConstellation_comp_iff, pfunConstellation_comp_iff,
      pequivConstellation_comp_iff]
    refine ⟨fun hsub x hx ↦ ?_, fun hall y ⟨x, hy⟩ ↦ ?_⟩
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
      obtain ⟨z, hz⟩ := (PFun.mem_dom t.1 y).mp (hsub ⟨x, (hmem s x y).mp hy⟩)
      rw [hy, Option.bind_some]
      simp [(hmem t y z).mpr hz]
    · have hys : (e s) x = some y := (hmem s x y).mpr hy
      have h1 := hall x (by simp [hys])
      rw [hys, Option.bind_some] at h1
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h1
      exact (PFun.mem_dom t.1 y).mpr ⟨z, (hmem t y z).mp hz⟩
  refine ConstellationIso.ofStrongBijective (ρ := e) ⟨⟨?_, ?_⟩, hcomp⟩ e.bijective
  · intro s t hst
    have hec : (pequivConstellation X).Comp (e s) (e t) := (hcomp s t).mp hst
    rw [(injPFunSubconstellation X).toConstellation.mul?_eq_some hst, Option.map_some,
      (pequivConstellation X).mul?_eq_some hec, pequivConstellation_mul hec]
    congr 1
    refine PEquiv.ext fun x ↦ ?_
    rcases htr : ((e s).trans (e t)) x with _ | z
    · rw [eq_comm, Option.eq_none_iff_forall_not_mem]
      intro z hz
      have hz' := (hmem _ x z).mp hz
      rw [(injPFunSubconstellation X).toConstellation_coe_mul hst, pfunConstellation_mul] at hz'
      obtain ⟨y, hys, hzt⟩ := Part.mem_bind_iff.mp hz'
      have htr' : ((e s).trans (e t)) x = some z :=
        (PEquiv.trans_eq_some _ _ x z).mpr ⟨y, (hmem s x y).mpr hys, (hmem t y z).mpr hzt⟩
      simp [htr] at htr'
    · obtain ⟨y, hys, hzt⟩ := (PEquiv.trans_eq_some _ _ x z).mp htr
      symm
      rw [hmem, (injPFunSubconstellation X).toConstellation_coe_mul hst, pfunConstellation_mul]
      exact Part.mem_bind_iff.mpr ⟨y, (hmem s x y).mp hys, (hmem t y z).mp hzt⟩
  · intro s
    rw [pequivConstellation_dom (e s)]
    refine PEquiv.ext fun x ↦ ?_
    by_cases hxs : ((e s) x).isSome
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hxs
      have hxdom : x ∈ s.1.Dom := (PFun.mem_dom s.1 x).mpr ⟨y, (hmem s x y).mp hy⟩
      have h1 : PEquiv.ofSet {x | ((e s) x).isSome} x = some x :=
        PEquiv.ofSet_eq_some_iff.mpr ⟨rfl, hxs⟩
      have h2 : (e ((injPFunSubconstellation X).toConstellation.dom s)) x = some x := by
        rw [hmem, (injPFunSubconstellation X).toConstellation_coe_dom, pfunConstellation_dom,
          mem_pfunIdOn_iff]
        exact ⟨hxdom, rfl⟩
      rw [h1, h2]
    · have h1 : PEquiv.ofSet {x | ((e s) x).isSome} x = none := by
        rw [Option.eq_none_iff_forall_not_mem]
        intro z hz; obtain ⟨rfl, hzs⟩ := PEquiv.ofSet_eq_some_iff.mp hz; exact hxs hzs
      have h2 : (e ((injPFunSubconstellation X).toConstellation.dom s)) x = none := by
        rw [Option.eq_none_iff_forall_not_mem]
        intro z hz
        have hz' : z ∈ ((injPFunSubconstellation X).toConstellation.dom s).1 x := (hmem _ x z).mp hz
        rw [(injPFunSubconstellation X).toConstellation_coe_dom, pfunConstellation_dom,
          mem_pfunIdOn_iff] at hz'
        obtain ⟨y, hy⟩ := (PFun.mem_dom s.1 x).mp hz'.1
        exact hxs (by simp [(hmem s x y).mpr hy])
      rw [h1, h2]

/-- Cayley action map sending `s : P` to the partial function `x ↦ x · s` on `P`. -/
def Constellation.cayleyMap {P : Type u} (𝒬 : Constellation P) (s : P) : P →. P :=
  fun x ↦ ⟨𝒬.Comp x s, fun h ↦ 𝒬.mul x s h⟩

@[simp, grind =] theorem Constellation.mem_cayleyMap_iff {P : Type u} (𝒬 : Constellation P)
    {s x y : P} : y ∈ 𝒬.cayleyMap s x ↔ 𝒬.mul? x s = some y := by
  simp [cayleyMap, Part.mem_mk_iff, 𝒬.mul?_eq_some_iff]

@[simp, grind =] theorem Constellation.dom_cayleyMap {P : Type u} (𝒬 : Constellation P) (s : P) :
    (𝒬.cayleyMap s).Dom = {x : P | 𝒬.Comp x s} := by
  ext x; simp [PFun.mem_dom, 𝒬.comp_iff_exists]

/-- Cayley's theorem for normal constellations (Gould–Stokes): every small normal constellation
`𝒬 : Constellation P` embeds as a subconstellation of $\mathcal{C}_P$ (`pfunConstellation P`) via
`s ↦ (x ↦ x · s)`. -/
noncomputable def Constellation.cayleyEmbedding {P : Type u} (𝒬 : Constellation P)
    (hN : 𝒬.IsNormal) : ConstellationEmbedding 𝒬 (pfunConstellation P) where
  toFun := 𝒬.cayleyMap
  injective' s t hst := by
    have hmem : ∀ x y : P, 𝒬.mul? x s = some y ↔ 𝒬.mul? x t = some y := fun x y ↦ by
      simpa [Constellation.mem_cayleyMap_iff] using congrArg (y ∈ ·) (congrFun hst x)
    have hds : 𝒬.mul? (𝒬.dom s) t = some s := (hmem (𝒬.dom s) s).mp (𝒬.mul?_dom_self s)
    have hdt : 𝒬.mul? (𝒬.dom t) s = some t := (hmem (𝒬.dom t) t).mpr (𝒬.mul?_dom_self t)
    exact 𝒬.natLE_antisymm hN (𝒬.natLE_iff_mul?_dom.mpr hds) (𝒬.natLE_iff_mul?_dom.mpr hdt)
  isStrongRadiant' := by
    have hcomp : ∀ s t : P,
        𝒬.Comp s t ↔ (pfunConstellation P).Comp (𝒬.cayleyMap s) (𝒬.cayleyMap t) := by
      intro s t
      rw [pfunConstellation_comp_iff, 𝒬.dom_cayleyMap]
      refine ⟨fun hst y ⟨x, hxy⟩ ↦ ?_, fun hsub ↦ ?_⟩
      · rw [𝒬.mem_cayleyMap_iff] at hxy
        have hxs : 𝒬.Comp x s := by simp [Constellation.Comp, hxy]
        rw [← 𝒬.mul_eq_of_mul?_eq_some hxy hxs]
        exact 𝒬.comp_mul_left hxs hst
      · exact hsub ⟨𝒬.dom s, (𝒬.mem_cayleyMap_iff).mpr (𝒬.mul?_dom_self s)⟩
    refine ⟨⟨?_, ?_⟩, hcomp⟩
    · intro s t hst
      have hec := (hcomp s t).mp hst
      rw [𝒬.mul?_eq_some hst, Option.map_some, (pfunConstellation P).mul?_eq_some hec,
        pfunConstellation_mul hec]
      congr 1
      refine PFun.ext fun x z ↦ ?_
      rw [PFun.comp_apply]
      refine (Part.mem_bind_iff (f := 𝒬.cayleyMap s x) (g := 𝒬.cayleyMap t) (b := z)).trans ?_
      refine ⟨fun ⟨y, hxs, hyt⟩ ↦ ?_, fun hx_st ↦ ?_⟩
      · rw [𝒬.mem_cayleyMap_iff] at hxs hyt ⊢
        have hxs_c : 𝒬.Comp x s := by simp [Constellation.Comp, hxs]
        have hr : (𝒬.mul? s t).bind (𝒬.mul? x ·) =
            some (𝒬.mul x (𝒬.mul s t hst) (𝒬.comp_mul_right hxs_c hst)) := by
          rw [𝒬.mul?_eq_some hst, Option.bind_some,
            𝒬.mul?_eq_some (𝒬.comp_mul_right hxs_c hst)]
        have hl := 𝒬.mul?_assoc_of_right hr
        rw [hxs, Option.bind_some, hyt] at hl
        rw [𝒬.mul?_eq_some (𝒬.comp_mul_right hxs_c hst), Option.some.inj hl]
      · rw [𝒬.mem_cayleyMap_iff] at hx_st
        have hr : (𝒬.mul? s t).bind (𝒬.mul? x ·) = some z := by
          rw [𝒬.mul?_eq_some hst, Option.bind_some, hx_st]
        have hl := 𝒬.mul?_assoc_of_right hr
        rcases hxs : 𝒬.mul? x s with _ | y
        · simp [hxs] at hl
        · rw [hxs, Option.bind_some] at hl
          exact ⟨y, (𝒬.mem_cayleyMap_iff).mpr hxs, (𝒬.mem_cayleyMap_iff).mpr hl⟩
    · intro s
      rw [pfunConstellation_dom, 𝒬.dom_cayleyMap]
      refine PFun.ext fun x y ↦ ?_
      simp only [mem_pfunIdOn_iff, Set.mem_ofPred_eq, 𝒬.mem_cayleyMap_iff]
      refine ⟨fun ⟨hxs, hxy⟩ ↦ ?_, fun hxd ↦ ?_⟩
      · subst hxy; exact 𝒬.mul?_dom_right (𝒬.comp_iff_comp_dom.mp hxs)
      · have hxd_c : 𝒬.Comp x (𝒬.dom s) := by simp [Constellation.Comp, hxd]
        exact ⟨𝒬.comp_iff_comp_dom.mpr hxd_c,
          Option.some.inj ((𝒬.mul?_dom_right hxd_c).symm.trans hxd)⟩

end PEquivIsoAndCayley

end Papers.arxiv_2403_17282
