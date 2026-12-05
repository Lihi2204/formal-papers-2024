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

/-!
# Inverse Constellations via Pre-Constellations

Domain-free characterization of D-inverse constellations via pre-constellations following Gould and
Stokes (`arXiv:2403.17282`, Section 6), formalized in Lean under standard Lean axioms using
left-to-right composition (`x · y` means "first `x`, then `y`"):

1. **Pre-constellations and reducts**: `PreConstellation` satisfying `(Const1)` and `(Const2)`,
   semigroup correspondence (`PreConstellation.ofSemigroup`,
   `PreConstellation.toSemigroupOfForallComp`, `PreConstellation.exists_semigroup_iff_forall_comp`),
   and constellation reduct uniqueness (`Constellation.toPreConstellation`,
   `Constellation.toPreConstellation_injective`,
   `PreConstellation.subsingleton_constellation_reduct`,
   `PreConstellation.exists_constellation_iff`).
2. **Regular pre-constellations and pre-inverses**: `PreConstellation.IsRegular`, left-associated
   consequence `(x · y) · x = x` (`PreConstellation.bind_left_self_of_bind_right_self`),
   `PreConstellation.IsPreInverseOf`, partial idempotence of `s · t` and `t · s`, and equivalence
   between regularity and existence of pre-inverses
   (`PreConstellation.isRegular_iff_exists_isPreInverseOf`).
3. **Inverse pre-constellations and idempotent sandwich criterion**: `PreConstellation.IsInverse`,
   chosen pre-inverse `PreConstellation.IsInverse.preInv`, semigroup specializations to regular and
   inverse semigroups, characterization of inverse pre-constellations among regular
   pre-constellations via `e = e · (f · e) ∧ f = f · (e · f) → e = f`
   (`PreConstellation.isInverse_iff_of_isRegular`), and equivalence with commuting idempotents in
   regular semigroups (`idempotents_sandwich_eq_iff_comm_of_regular`).
4. **Domain-free characterization of D-inverse constellations**: `PreConstellation.IdemCommOnComp`,
   `PreConstellation.IdemAreRightIdentities`, inverse pre-constellation reduct properties of any
   `DInverseConstellation`, strict separation of inverse pre-constellations from D-inverse
   constellations on inverse semigroups with multiple idempotents (`boolSemilatticePreConstellation`
   and `InverseSemigroup.PartialPerm`), reconstruction `PreConstellation.toDInverseConstellation`,
   and full characterization `PreConstellation.exists_dInverseConstellation_iff`.

## Main declarations
`PreConstellation`, `PreConstellation.ofSemigroup`, `PreConstellation.toSemigroupOfForallComp`,
`Constellation.toPreConstellation`, `Constellation.toPreConstellation_injective`,
`PreConstellation.subsingleton_constellation_reduct`, `PreConstellation.exists_constellation_iff`,
`PreConstellation.IsRegular`, `PreConstellation.IsPreInverseOf`,
`PreConstellation.isRegular_iff_exists_isPreInverseOf`, `PreConstellation.IsInverse`,
`PreConstellation.IsInverse.preInv`, `PreConstellation.isInverse_iff_of_isRegular`,
`idempotents_sandwich_eq_iff_comm_of_regular`, `PreConstellation.IdemCommOnComp`,
`PreConstellation.IdemAreRightIdentities`, `DInverseConstellation.isInverse_toPreConstellation`,
`DInverseConstellation.isInverse_toPreConstellation_preInv`,
`DInverseConstellation.idemCommOnComp_toPreConstellation`,
`DInverseConstellation.idemAreRightIdentities_toPreConstellation`,
`PreConstellation.toDInverseConstellation`, `PreConstellation.exists_dInverseConstellation_iff`.

## Source correspondence
`invconst_resub.tex`, Section 6:
pre-constellations, pre-inverses, and
the domain-free characterization theorem for D-inverse constellations.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17282

universe u

/-! ### 1. Pre-Constellations, Semigroups, and Constellation Reducts -/

/-- A pre-constellation on `P`: a set/type equipped with a partial binary operation `mul?`
satisfying one-way associativity `(Const1)` and composable chain closure `(Const2)`. -/
@[ext] structure PreConstellation (P : Type u) where
  /-- Left-to-right partial product `x · y`, returning `none` when undefined. -/
  mul? : P → P → Option P
  /-- `(Const1)`: if `x · (y · z) = w`, then `(x · y) · z = w`. -/
  mul?_assoc_of_right :
    ∀ ⦃x y z w : P⦄, (mul? y z).bind (mul? x ·) = some w → (mul? x y).bind (mul? · z) = some w
  /-- `(Const2)`: if `x · y` and `y · z` exist, then `x · (y · z)` exists. -/
  comp_assoc :
    ∀ ⦃x y z : P⦄, (mul? x y).isSome → (mul? y z).isSome → ((mul? y z).bind (mul? x ·)).isSome

namespace PreConstellation
section Basic
variable {P : Type u} (𝒞 : PreConstellation P)

/-- Composability predicate `𝒞.Comp x y` asserting that `x · y` is defined. -/
def Comp (x y : P) : Prop := (𝒞.mul? x y).isSome
lemma comp_def (x y : P) : 𝒞.Comp x y = ((𝒞.mul? x y).isSome = true) := rfl
/-- `𝒞.Comp x y` holds iff `(𝒞.mul? x y).isSome`. -/
@[grind =] theorem comp_iff_isSome {x y : P} : 𝒞.Comp x y ↔ (𝒞.mul? x y).isSome := Iff.rfl
/-- `𝒞.Comp x y` holds iff `𝒞.mul? x y = some z` for some `z : P`. -/
theorem comp_iff_exists {x y : P} : 𝒞.Comp x y ↔ ∃ z, 𝒞.mul? x y = some z :=
  Option.isSome_iff_exists
/-- Totalized pre-constellation product `x · y` on composable pairs. -/
def mul (x y : P) (h : 𝒞.Comp x y) : P := (𝒞.mul? x y).get h
lemma mul_def (x y : P) (h : 𝒞.Comp x y) : 𝒞.mul x y h = (𝒞.mul? x y).get h := rfl
/-- Evaluation of `𝒞.mul? x y` on a composable pair equals `some (𝒞.mul x y h)`. -/
theorem mul?_eq_some {x y : P} (h : 𝒞.Comp x y) : 𝒞.mul? x y = some (𝒞.mul x y h) :=
  (Option.some_get h).symm
/-- `𝒞.mul? x y = some z` iff `x, y` are composable with `𝒞.mul x y h = z`. -/
theorem mul?_eq_some_iff {x y z : P} : 𝒞.mul? x y = some z ↔ ∃ h, 𝒞.mul x y h = z :=
  ⟨fun hz ↦ ⟨by simp [Comp, hz], by simp [mul, hz]⟩,
    fun ⟨h, hz⟩ ↦ (𝒞.mul?_eq_some h).trans (congrArg some hz)⟩
/-- `𝒞.mul? x y = none` iff `x` and `y` are not composable. -/
theorem mul?_eq_none_iff {x y : P} : 𝒞.mul? x y = none ↔ ¬ 𝒞.Comp x y := by simp [Comp]
/-- Extract the totalized value `𝒞.mul x y h = z` from `𝒞.mul? x y = some z`. -/
theorem mul_eq_of_mul?_eq_some {x y z : P} (hz : 𝒞.mul? x y = some z)
    (h : 𝒞.Comp x y := by simp [Comp, hz]) : 𝒞.mul x y h = z :=
  Option.some.inj ((𝒞.mul?_eq_some h).symm.trans hz)
/-- `𝒞.mul x y h = z` iff `𝒞.mul? x y = some z`. -/
theorem mul_eq_iff {x y z : P} (h : 𝒞.Comp x y) : 𝒞.mul x y h = z ↔ 𝒞.mul? x y = some z :=
  ⟨fun hz ↦ (𝒞.mul?_eq_some h).trans (congrArg some hz), fun hz ↦ 𝒞.mul_eq_of_mul?_eq_some hz h⟩
/-- If `x · (y · z)` exists, then `x · y` exists. -/
theorem comp_left_of_bind_right {x y z : P} (h : ((𝒞.mul? y z).bind (𝒞.mul? x ·)).isSome) :
    𝒞.Comp x y := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  have hl := 𝒞.mul?_assoc_of_right hw
  cases hxy : 𝒞.mul? x y <;> simp_all [Comp]
/-- If `x · (y · z)` exists, then `y · z` exists. -/
theorem comp_right_of_bind_right {x y z : P} (h : ((𝒞.mul? y z).bind (𝒞.mul? x ·)).isSome) :
    𝒞.Comp y z := by
  cases hyz : 𝒞.mul? y z <;> simp_all [Comp]
/-- If `(x · y) · z` exists, then `x · y` exists. -/
theorem comp_left_of_bind_left {x y z : P} (h : ((𝒞.mul? x y).bind (𝒞.mul? · z)).isSome) :
    𝒞.Comp x y := by
  cases hxy : 𝒞.mul? x y <;> simp_all [Comp]
/-- If `x · (y · z)` exists, then `(x · y) · z` exists and equals `x · (y · z)`. -/
theorem bind_left_eq_of_bind_right_isSome {x y z : P}
    (h : ((𝒞.mul? y z).bind (𝒞.mul? x ·)).isSome) :
    (𝒞.mul? x y).bind (𝒞.mul? · z) = (𝒞.mul? y z).bind (𝒞.mul? x ·) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [hw]
  exact 𝒞.mul?_assoc_of_right hw

/-- When `Comp x y` and `Comp y z`, `(x · y) · z` and `x · (y · z)` agree as `Option P` values. -/
theorem bind_eq_of_comp {x y z : P} (hxy : 𝒞.Comp x y) (hyz : 𝒞.Comp y z) :
    (𝒞.mul? x y).bind (𝒞.mul? · z) = (𝒞.mul? y z).bind (𝒞.mul? x ·) :=
  𝒞.bind_left_eq_of_bind_right_isSome (𝒞.comp_assoc hxy hyz)
/-- When `Comp x y` and `Comp y z`, `x · (y · z)` is composable. -/
theorem comp_mul_right {x y z : P} (hxy : 𝒞.Comp x y) (hyz : 𝒞.Comp y z) :
    𝒞.Comp x (𝒞.mul y z hyz) := by
  simpa [Comp, 𝒞.mul?_eq_some hyz] using 𝒞.comp_assoc hxy hyz
/-- When `Comp x y` and `Comp y z`, `(x · y) · z` is composable. -/
theorem comp_mul_left {x y z : P} (hxy : 𝒞.Comp x y) (hyz : 𝒞.Comp y z) :
    𝒞.Comp (𝒞.mul x y hxy) z := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (𝒞.comp_assoc hxy hyz)
  have hl := 𝒞.mul?_assoc_of_right hw
  rw [𝒞.mul?_eq_some hxy, Option.bind_some] at hl
  simp [Comp, hl]

/-- Full associativity of `mul` whenever `Comp x y` and `Comp y z` hold: both `x · (y · z)` and
`(x · y) · z` exist and are equal. -/
theorem mul_assoc {x y z : P} (hxy : 𝒞.Comp x y) (hyz : 𝒞.Comp y z) :
    𝒞.mul x (𝒞.mul y z hyz) (𝒞.comp_mul_right hxy hyz) =
      𝒞.mul (𝒞.mul x y hxy) z (𝒞.comp_mul_left hxy hyz) := by
  have hr : (𝒞.mul? y z).bind (𝒞.mul? x ·) =
      some (𝒞.mul x (𝒞.mul y z hyz) (𝒞.comp_mul_right hxy hyz)) := by
    rw [𝒞.mul?_eq_some hyz, Option.bind_some, 𝒞.mul?_eq_some (𝒞.comp_mul_right hxy hyz)]
  have hl := 𝒞.mul?_assoc_of_right hr
  rw [𝒞.mul?_eq_some hxy, Option.bind_some, 𝒞.mul?_eq_some (𝒞.comp_mul_left hxy hyz)] at hl
  exact Option.some.inj hl.symm

end Basic

/-! #### Semigroup Correspondence -/

section SemigroupCorrespondence

/-- Every semigroup `S` forms a pre-constellation in which all products are defined. -/
def ofSemigroup (S : Type u) [Semigroup S] : PreConstellation S where
  mul? x y := some (x * y)
  mul?_assoc_of_right {x y z w} hw := by
    simp only [Option.bind_some] at hw ⊢
    rwa [_root_.mul_assoc]
  comp_assoc {_ _ _} _ _ := by simp

/-- Partial multiplication in `PreConstellation.ofSemigroup S` is total semigroup multiplication. -/
@[simp, grind =] theorem ofSemigroup_mul? (S : Type u) [Semigroup S] (x y : S) :
    (ofSemigroup S).mul? x y = some (x * y) := rfl
/-- Every pair of elements in `PreConstellation.ofSemigroup S` is composable. -/
@[simp]
theorem ofSemigroup_comp (S : Type u) [Semigroup S] (x y : S) : (ofSemigroup S).Comp x y := by
  simp [Comp]
/-- Totalized multiplication in `PreConstellation.ofSemigroup S` agrees with `*`. -/
@[simp, grind =] theorem ofSemigroup_mul (S : Type u) [Semigroup S] (x y : S)
    (h : (ofSemigroup S).Comp x y) :
    (ofSemigroup S).mul x y h = x * y := by
  simp [mul]
/-- Partial idempotents of `PreConstellation.ofSemigroup S` coincide with `idempotents S`. -/
@[simp, grind =] theorem partialIdempotents_ofSemigroup (S : Type u) [Semigroup S] :
    partialIdempotents (ofSemigroup S).mul? = InverseSemigroup.idempotents S := by
  ext e
  simp
/-- Any pre-constellation in which all products are defined carries a canonical `Semigroup`
structure whose multiplication is totalized pre-constellation multiplication. -/
@[instance_reducible] def toSemigroupOfForallComp {P : Type u} (𝒞 : PreConstellation P)
    (hall : ∀ x y : P, 𝒞.Comp x y) : Semigroup P where
  mul x y := 𝒞.mul x y (hall x y)
  mul_assoc x y z := by exact (𝒞.mul_assoc (hall x y) (hall y z)).symm

/-- Rebuilding a pre-constellation from `𝒞.toSemigroupOfForallComp hall` recovers `𝒞`. -/
theorem ofSemigroup_toSemigroupOfForallComp {P : Type u} (𝒞 : PreConstellation P)
    (hall : ∀ x y : P, 𝒞.Comp x y) :
    @ofSemigroup P (𝒞.toSemigroupOfForallComp hall) = 𝒞 :=
  PreConstellation.ext <| funext₂ fun x y ↦ (𝒞.mul?_eq_some (hall x y)).symm
/-- Extracting the semigroup from `ofSemigroup S` recovers the original `Semigroup S` instance. -/
@[simp, grind =] theorem toSemigroupOfForallComp_ofSemigroup (S : Type u) [Semigroup S] :
    (ofSemigroup S).toSemigroupOfForallComp (ofSemigroup_comp S) = ‹Semigroup S› := rfl
/-- A pre-constellation arises from a semigroup structure on `P` if and only if all products are
defined. -/
theorem exists_semigroup_iff_forall_comp {P : Type u} (𝒞 : PreConstellation P) :
    (∃ inst : Semigroup P, @ofSemigroup P inst = 𝒞) ↔ ∀ x y : P, 𝒞.Comp x y :=
  ⟨fun ⟨_, h⟩ x y ↦ h ▸ ofSemigroup_comp P x y,
    fun hall ↦ ⟨𝒞.toSemigroupOfForallComp hall, 𝒞.ofSemigroup_toSemigroupOfForallComp hall⟩⟩

end SemigroupCorrespondence
end PreConstellation

/-! #### Constellation Reduct and Uniqueness -/

/-- Forgetful reduct of a constellation `𝒬 : Constellation P` to its underlying pre-constellation
`(P, ·)`. -/
def Constellation.toPreConstellation {P : Type u} (𝒬 : Constellation P) : PreConstellation P where
  mul? := 𝒬.mul?
  mul?_assoc_of_right := by exact 𝒬.mul?_assoc_of_right
  comp_assoc := by exact 𝒬.comp_assoc
/-- Partial multiplication on `𝒬.toPreConstellation` agrees with `𝒬.mul?`. -/
@[simp, grind =] theorem Constellation.toPreConstellation_mul? {P : Type u} (𝒬 : Constellation P) :
    𝒬.toPreConstellation.mul? = 𝒬.mul? := rfl
/-- Composability on `𝒬.toPreConstellation` agrees with `𝒬.Comp`. -/
@[simp, grind =]
theorem Constellation.toPreConstellation_comp_iff {P : Type u} (𝒬 : Constellation P) {x y : P} :
    𝒬.toPreConstellation.Comp x y ↔ 𝒬.Comp x y := Iff.rfl
/-- Totalized multiplication on `𝒬.toPreConstellation` agrees with `𝒬.mul`. -/
@[simp, grind =]
theorem Constellation.toPreConstellation_mul {P : Type u} (𝒬 : Constellation P) {x y : P}
    (h : 𝒬.toPreConstellation.Comp x y) :
    𝒬.toPreConstellation.mul x y h = 𝒬.mul x y h := rfl
/-- A pre-constellation is a constellation in at most one way: `Constellation.toPreConstellation`
is injective. -/
theorem Constellation.toPreConstellation_injective {P : Type u} :
    Function.Injective (Constellation.toPreConstellation (P := P)) :=
  fun _ _ h ↦ Constellation.ext (congrArg PreConstellation.mul? h)

namespace PreConstellation
section ConstellationReduct
variable {P : Type u} (𝒞 : PreConstellation P)

/-- The fiber of constellations having pre-constellation reduct `𝒞` is a subsingleton. -/
theorem subsingleton_constellation_reduct :
    {𝒬 : Constellation P | 𝒬.toPreConstellation = 𝒞}.Subsingleton :=
  fun _ h₁ _ h₂ ↦ Constellation.toPreConstellation_injective (h₁.trans h₂.symm)
/-- A pre-constellation `𝒞` extends to a (necessarily unique) constellation on `P` if and only if
every element admits a unique right-identity left unit `(Const3)`. -/
theorem exists_constellation_iff :
    (∃ 𝒬 : Constellation P, 𝒬.toPreConstellation = 𝒞) ↔
      ∀ x : P, ∃! e : P, IsRightIdentity 𝒞.mul? e ∧ 𝒞.mul? e x = some x :=
  ⟨fun ⟨𝒬, h𝒬⟩ ↦ h𝒬 ▸ 𝒬.existsUnique_dom,
    fun hdom ↦ ⟨{
      mul? := 𝒞.mul?
      mul?_assoc_of_right := by exact 𝒞.mul?_assoc_of_right
      comp_assoc := by exact 𝒞.comp_assoc
      existsUnique_dom := by exact hdom }, rfl⟩⟩

end ConstellationReduct

/-! ### 2. Regular Pre-Constellations, Pre-Inverses, and Existence of Pre-Inverses -/

section RegularAndPreInverses
variable {P : Type u} (𝒞 : PreConstellation P)

/-- A pre-constellation `𝒞` is regular if for every `x : P` there exists `y : P` such that
`x · (y · x)` exists and equals `x`. -/
def IsRegular : Prop :=
  ∀ x : P, ∃ y : P, (𝒞.mul? y x).bind (𝒞.mul? x ·) = some x
lemma isRegular_def :
    𝒞.IsRegular = (∀ x : P, ∃ y : P, (𝒞.mul? y x).bind (𝒞.mul? x ·) = some x) := rfl
/-- Characterization of regularity in a pre-constellation. -/
@[grind =] theorem isRegular_iff {𝒞 : PreConstellation P} :
    𝒞.IsRegular ↔ ∀ x : P, ∃ y : P, (𝒞.mul? y x).bind (𝒞.mul? x ·) = some x := Iff.rfl
/-- Given `x · (y · x) = x` in a pre-constellation, `(Const1)` yields `(x · y) · x = x`. -/
theorem bind_left_self_of_bind_right_self {x y : P}
    (h : (𝒞.mul? y x).bind (𝒞.mul? x ·) = some x) :
    (𝒞.mul? x y).bind (𝒞.mul? · x) = some x :=
  𝒞.mul?_assoc_of_right h
/-- If `x · (y · x) = x`, then `y · x` is composable. -/
theorem comp_other_self_of_bind_right_self {x y : P}
    (h : (𝒞.mul? y x).bind (𝒞.mul? x ·) = some x) : 𝒞.Comp y x :=
  𝒞.comp_right_of_bind_right (by rw [h]; rfl)
/-- If `x · (y · x) = x`, then `x · y` is composable. -/
theorem comp_self_other_of_bind_right_self {x y : P}
    (h : (𝒞.mul? y x).bind (𝒞.mul? x ·) = some x) : 𝒞.Comp x y :=
  𝒞.comp_left_of_bind_right (by rw [h]; rfl)
/-- If `x · (y · x) = x`, then `x · y` is a partial idempotent (`(x · y) · (x · y) = x · y`). -/
theorem mul_mem_partialIdempotents_of_bind_right_self {x y : P}
    (h : (𝒞.mul? y x).bind (𝒞.mul? x ·) = some x) :
    𝒞.mul x y (𝒞.comp_self_other_of_bind_right_self h) ∈ partialIdempotents 𝒞.mul? := by
  let hxy := 𝒞.comp_self_other_of_bind_right_self h
  let xy := 𝒞.mul x y hxy
  have hxy_eq : 𝒞.mul? x y = some xy := 𝒞.mul?_eq_some hxy
  have hxy_x : 𝒞.mul? xy x = some x := by
    have hl := 𝒞.bind_left_self_of_bind_right_self h
    rwa [hxy_eq, Option.bind_some] at hl
  have hxy_x_c : 𝒞.Comp xy x := 𝒞.comp_iff_isSome.mpr (by rw [hxy_x]; rfl)
  have ha := 𝒞.bind_eq_of_comp hxy_x_c hxy
  rw [hxy_x, Option.bind_some, hxy_eq, Option.bind_some] at ha
  rw [mem_partialIdempotents_iff, isPartialIdempotent_iff]
  exact ha.symm

/-- Element `t` is an inverse (pre-inverse) of `s` in a pre-constellation `𝒞` if `s · (t · s) = s`
and `t · (s · t) = t`. -/
def IsPreInverseOf (s t : P) : Prop :=
  (𝒞.mul? t s).bind (𝒞.mul? s ·) = some s ∧ (𝒞.mul? s t).bind (𝒞.mul? t ·) = some t
lemma isPreInverseOf_def (s t : P) :
    𝒞.IsPreInverseOf s t =
      ((𝒞.mul? t s).bind (𝒞.mul? s ·) = some s ∧ (𝒞.mul? s t).bind (𝒞.mul? t ·) = some t) := rfl
/-- Characterization of `PreConstellation.IsPreInverseOf`. -/
@[grind =] theorem isPreInverseOf_iff {𝒞 : PreConstellation P} {s t : P} :
    𝒞.IsPreInverseOf s t ↔
      (𝒞.mul? t s).bind (𝒞.mul? s ·) = some s ∧ (𝒞.mul? s t).bind (𝒞.mul? t ·) = some t :=
  Iff.rfl
/-- Symmetry of the pre-inverse relation. -/
@[symm] theorem IsPreInverseOf.symm {𝒞 : PreConstellation P} {s t : P} (h : 𝒞.IsPreInverseOf s t) :
    𝒞.IsPreInverseOf t s :=
  ⟨h.2, h.1⟩
/-- `t` is a pre-inverse of `s` if and only if `s` is a pre-inverse of `t`. -/
theorem isPreInverseOf_comm {s t : P} : 𝒞.IsPreInverseOf s t ↔ 𝒞.IsPreInverseOf t s :=
  ⟨IsPreInverseOf.symm, IsPreInverseOf.symm⟩
/-- Left-associated triple identity `(s · t) · s = s` at the `Option` level. -/
theorem IsPreInverseOf.bind_left_self {𝒞 : PreConstellation P} {s t : P}
    (h : 𝒞.IsPreInverseOf s t) : (𝒞.mul? s t).bind (𝒞.mul? · s) = some s :=
  𝒞.bind_left_self_of_bind_right_self h.1
/-- Left-associated triple identity `(t · s) · t = t` at the `Option` level. -/
theorem IsPreInverseOf.bind_right_self {𝒞 : PreConstellation P} {s t : P}
    (h : 𝒞.IsPreInverseOf s t) : (𝒞.mul? t s).bind (𝒞.mul? · t) = some t :=
  𝒞.bind_left_self_of_bind_right_self h.2
/-- If `t` is a pre-inverse of `s`, then `s · t` exists. -/
theorem IsPreInverseOf.comp_right {𝒞 : PreConstellation P} {s t : P} (h : 𝒞.IsPreInverseOf s t) :
    𝒞.Comp s t := 𝒞.comp_self_other_of_bind_right_self h.1
/-- If `t` is a pre-inverse of `s`, then `t · s` exists. -/
theorem IsPreInverseOf.comp_left {𝒞 : PreConstellation P} {s t : P} (h : 𝒞.IsPreInverseOf s t) :
    𝒞.Comp t s := 𝒞.comp_other_self_of_bind_right_self h.1
/-- If `t` is a pre-inverse of `s`, then `(s · t) · s = some s`. -/
theorem IsPreInverseOf.mul?_mul_right_self {𝒞 : PreConstellation P} {s t : P}
    (h : 𝒞.IsPreInverseOf s t) : 𝒞.mul? (𝒞.mul s t h.comp_right) s = some s := by
  have hl := h.bind_left_self; rwa [𝒞.mul?_eq_some h.comp_right, Option.bind_some] at hl
/-- If `t` is a pre-inverse of `s`, then `(s · t) · s = s`. -/
theorem IsPreInverseOf.mul_right_mul_self {𝒞 : PreConstellation P} {s t : P}
    (h : 𝒞.IsPreInverseOf s t) :
    𝒞.mul (𝒞.mul s t h.comp_right) s (𝒞.comp_mul_left h.comp_right h.comp_left) = s :=
  𝒞.mul_eq_of_mul?_eq_some h.mul?_mul_right_self (𝒞.comp_mul_left h.comp_right h.comp_left)
/-- If `t` is a pre-inverse of `s`, then `s · (t · s) = some s`. -/
theorem IsPreInverseOf.mul?_self_mul_left {𝒞 : PreConstellation P} {s t : P}
    (h : 𝒞.IsPreInverseOf s t) : 𝒞.mul? s (𝒞.mul t s h.comp_left) = some s := by
  have hr := h.1; rwa [𝒞.mul?_eq_some h.comp_left, Option.bind_some] at hr
/-- If `t` is a pre-inverse of `s`, then `s · (t · s) = s`. -/
theorem IsPreInverseOf.mul_self_mul_left {𝒞 : PreConstellation P} {s t : P}
    (h : 𝒞.IsPreInverseOf s t) :
    𝒞.mul s (𝒞.mul t s h.comp_left) (𝒞.comp_mul_right h.comp_right h.comp_left) = s :=
  𝒞.mul_eq_of_mul?_eq_some h.mul?_self_mul_left (𝒞.comp_mul_right h.comp_right h.comp_left)
/-- If `t` is a pre-inverse of `s`, then `(t · s) · t = some t`. -/
theorem IsPreInverseOf.mul?_mul_left_self {𝒞 : PreConstellation P} {s t : P}
    (h : 𝒞.IsPreInverseOf s t) : 𝒞.mul? (𝒞.mul t s h.comp_left) t = some t :=
  h.symm.mul?_mul_right_self
/-- If `t` is a pre-inverse of `s`, then `(t · s) · t = t`. -/
theorem IsPreInverseOf.mul_left_mul_self {𝒞 : PreConstellation P} {s t : P}
    (h : 𝒞.IsPreInverseOf s t) :
    𝒞.mul (𝒞.mul t s h.comp_left) t (𝒞.comp_mul_left h.comp_left h.comp_right) = t :=
  h.symm.mul_right_mul_self
/-- If `t` is a pre-inverse of `s`, then `t · (s · t) = some t`. -/
theorem IsPreInverseOf.mul?_other_mul_right {𝒞 : PreConstellation P} {s t : P}
    (h : 𝒞.IsPreInverseOf s t) : 𝒞.mul? t (𝒞.mul s t h.comp_right) = some t :=
  h.symm.mul?_self_mul_left
/-- If `t` is a pre-inverse of `s`, then `t · (s · t) = t`. -/
theorem IsPreInverseOf.mul_other_mul_right {𝒞 : PreConstellation P} {s t : P}
    (h : 𝒞.IsPreInverseOf s t) :
    𝒞.mul t (𝒞.mul s t h.comp_right) (𝒞.comp_mul_right h.comp_left h.comp_right) = t :=
  h.symm.mul_self_mul_left
/-- If `t` is a pre-inverse of `s`, then `s · t` belongs to `partialIdempotents 𝒞.mul?`. -/
theorem IsPreInverseOf.mul_right_mem_partialIdempotents {𝒞 : PreConstellation P} {s t : P}
    (h : 𝒞.IsPreInverseOf s t) : 𝒞.mul s t h.comp_right ∈ partialIdempotents 𝒞.mul? :=
  𝒞.mul_mem_partialIdempotents_of_bind_right_self h.1
/-- If `t` is a pre-inverse of `s`, then `t · s` belongs to `partialIdempotents 𝒞.mul?`. -/
theorem IsPreInverseOf.mul_left_mem_partialIdempotents {𝒞 : PreConstellation P} {s t : P}
    (h : 𝒞.IsPreInverseOf s t) : 𝒞.mul t s h.comp_left ∈ partialIdempotents 𝒞.mul? :=
  h.symm.mul_right_mem_partialIdempotents
/-- Every partial idempotent `e ∈ E(𝒞)` is a pre-inverse of itself. -/
theorem isPreInverseOf_self_of_mem_partialIdempotents {e : P}
    (he : e ∈ partialIdempotents 𝒞.mul?) : 𝒞.IsPreInverseOf e e := by
  rw [mem_partialIdempotents_iff, isPartialIdempotent_iff] at he
  exact ⟨by rw [he, Option.bind_some, he], by rw [he, Option.bind_some, he]⟩
/-- Given `x = x · (y · x)`, the element `z = y · (x · y)` is a pre-inverse of `x`. -/
theorem isPreInverseOf_mul_mul_of_bind_right_self {x y : P}
    (hy : (𝒞.mul? y x).bind (𝒞.mul? x ·) = some x) :
    𝒞.IsPreInverseOf x
      (𝒞.mul y (𝒞.mul x y (𝒞.comp_self_other_of_bind_right_self hy))
        (𝒞.comp_mul_right (𝒞.comp_other_self_of_bind_right_self hy)
          (𝒞.comp_self_other_of_bind_right_self hy))) := by
  let hyx := 𝒞.comp_other_self_of_bind_right_self hy
  let hxy := 𝒞.comp_self_other_of_bind_right_self hy
  let xy := 𝒞.mul x y hxy
  have hxy_eq : 𝒞.mul? x y = some xy := 𝒞.mul?_eq_some hxy
  have hxy_idem : 𝒞.mul? xy xy = some xy :=
    (mem_partialIdempotents_iff _).mp (𝒞.mul_mem_partialIdempotents_of_bind_right_self hy)
  have hxy_idem_c : 𝒞.Comp xy xy := 𝒞.comp_iff_isSome.mpr (by rw [hxy_idem]; rfl)
  have hxy_x : 𝒞.mul? xy x = some x := by
    have hl := 𝒞.bind_left_self_of_bind_right_self hy
    rwa [hxy_eq, Option.bind_some] at hl
  have hxy_x_c : 𝒞.Comp xy x := 𝒞.comp_iff_isSome.mpr (by rw [hxy_x]; rfl)
  let hy_xy := 𝒞.comp_mul_right hyx hxy
  let z := 𝒞.mul y xy hy_xy
  have hz_eq : 𝒞.mul? y xy = some z := 𝒞.mul?_eq_some hy_xy
  have hzx : 𝒞.mul? z x = 𝒞.mul? y x := by
    have ha := 𝒞.bind_eq_of_comp hy_xy hxy_x_c
    rwa [hz_eq, Option.bind_some, hxy_x, Option.bind_some] at ha
  have hxz : 𝒞.mul? x z = some xy := by
    have ha := (𝒞.bind_eq_of_comp hxy hy_xy).symm
    rwa [hz_eq, Option.bind_some, hxy_eq, Option.bind_some, hxy_idem] at ha
  have hz_xy : 𝒞.mul? z xy = some z := by
    have ha := 𝒞.bind_eq_of_comp hy_xy hxy_idem_c
    rwa [hz_eq, Option.bind_some, hxy_idem, Option.bind_some, hz_eq] at ha
  refine ⟨?_, ?_⟩
  · rw [hzx]
    exact hy
  · rw [hxz, Option.bind_some, hz_xy]

/-- A pre-constellation `𝒞` is regular if and only if every element has at least one pre-inverse. -/
theorem isRegular_iff_exists_isPreInverseOf :
    𝒞.IsRegular ↔ ∀ x : P, ∃ z : P, 𝒞.IsPreInverseOf x z :=
  ⟨fun hreg x ↦
    let ⟨y, hy⟩ := hreg x
    ⟨_, 𝒞.isPreInverseOf_mul_mul_of_bind_right_self (y := y) hy⟩,
   fun hex x ↦
    let ⟨z, hz⟩ := hex x
    ⟨z, hz.1⟩⟩

end RegularAndPreInverses

/-! ### 3. Inverse Pre-Constellations and Idempotent Sandwich Criterion -/

section InversePreConstellation
variable {P : Type u} (𝒞 : PreConstellation P)

/-- A pre-constellation `𝒞` is an inverse pre-constellation if every element has a unique
pre-inverse. -/
def IsInverse : Prop := ∀ s : P, ∃! t : P, 𝒞.IsPreInverseOf s t
lemma isInverse_def : 𝒞.IsInverse = (∀ s : P, ∃! t : P, 𝒞.IsPreInverseOf s t) := rfl
/-- Characterization of `PreConstellation.IsInverse`. -/
@[grind =] theorem isInverse_iff {𝒞 : PreConstellation P} :
    𝒞.IsInverse ↔ ∀ s : P, ∃! t : P, 𝒞.IsPreInverseOf s t := Iff.rfl
/-- Every inverse pre-constellation is regular. -/
theorem IsInverse.isRegular {𝒞 : PreConstellation P} (h : 𝒞.IsInverse) : 𝒞.IsRegular :=
  𝒞.isRegular_iff_exists_isPreInverseOf.mpr fun s ↦ (h s).exists
/-- Chosen unique pre-inverse `s'` of `s` in an inverse pre-constellation. -/
noncomputable def IsInverse.preInv {𝒞 : PreConstellation P} (h : 𝒞.IsInverse) (s : P) : P :=
  Classical.choose (h s)
/-- `h.preInv s` is a pre-inverse of `s`. -/
theorem IsInverse.isPreInverseOf_preInv {𝒞 : PreConstellation P} (h : 𝒞.IsInverse) (s : P) :
    𝒞.IsPreInverseOf s (h.preInv s) :=
  (Classical.choose_spec (h s)).1
/-- Uniqueness of `h.preInv s`: any pre-inverse `t` of `s` equals `h.preInv s`. -/
theorem IsInverse.preInv_unique {𝒞 : PreConstellation P} (h : 𝒞.IsInverse) {s t : P}
    (hst : 𝒞.IsPreInverseOf s t) : t = h.preInv s :=
  (Classical.choose_spec (h s)).2 t hst
/-- `t` is a pre-inverse of `s` under `h : 𝒞.IsInverse` iff `t = h.preInv s`. -/
theorem IsInverse.isPreInverseOf_iff_eq_preInv {𝒞 : PreConstellation P} (h : 𝒞.IsInverse)
    {s t : P} : 𝒞.IsPreInverseOf s t ↔ t = h.preInv s :=
  ⟨fun hst ↦ h.preInv_unique hst, fun ht ↦ ht ▸ h.isPreInverseOf_preInv s⟩
/-- Pre-inversion in an inverse pre-constellation is involutive: `(s')' = s`. -/
@[simp, grind =]
theorem IsInverse.preInv_preInv {𝒞 : PreConstellation P} (h : 𝒞.IsInverse) (s : P) :
    h.preInv (h.preInv s) = s :=
  (h.preInv_unique (h.isPreInverseOf_preInv s).symm).symm
/-- Every partial idempotent `e ∈ E(𝒞)` is fixed by `preInv`: `e' = e`. -/
theorem IsInverse.preInv_eq_self_of_mem_partialIdempotents {𝒞 : PreConstellation P}
    (h : 𝒞.IsInverse) {e : P} (he : e ∈ partialIdempotents 𝒞.mul?) : h.preInv e = e :=
  (h.preInv_unique (𝒞.isPreInverseOf_self_of_mem_partialIdempotents he)).symm
/-- `s · s'` is always defined in an inverse pre-constellation. -/
theorem IsInverse.comp_self_preInv {𝒞 : PreConstellation P} (h : 𝒞.IsInverse) (s : P) :
    𝒞.Comp s (h.preInv s) :=
  (h.isPreInverseOf_preInv s).comp_right
/-- `s' · s` is always defined in an inverse pre-constellation. -/
theorem IsInverse.comp_preInv_self {𝒞 : PreConstellation P} (h : 𝒞.IsInverse) (s : P) :
    𝒞.Comp (h.preInv s) s :=
  (h.isPreInverseOf_preInv s).comp_left
/-- For every `s : P`, `s · s'` is a partial idempotent. -/
theorem IsInverse.mul_self_preInv_mem_partialIdempotents {𝒞 : PreConstellation P}
    (h : 𝒞.IsInverse) (s : P) :
    𝒞.mul s (h.preInv s) (h.comp_self_preInv s) ∈ partialIdempotents 𝒞.mul? :=
  (h.isPreInverseOf_preInv s).mul_right_mem_partialIdempotents
/-- In an inverse pre-constellation, $E(\mathcal{P}) = \{s \cdot s' \mid s \in P\}$. -/
theorem IsInverse.partialIdempotents_eq_range_mul_preInv {𝒞 : PreConstellation P}
    (h : 𝒞.IsInverse) :
    partialIdempotents 𝒞.mul? =
      Set.range (fun s : P ↦ 𝒞.mul s (h.preInv s) (h.comp_self_preInv s)) := by
  ext e
  refine ⟨fun he ↦ ⟨e, ?_⟩, fun ⟨s, hs⟩ ↦ hs ▸ h.mul_self_preInv_mem_partialIdempotents s⟩
  have hinv : h.preInv e = e := h.preInv_eq_self_of_mem_partialIdempotents he
  have hm : 𝒞.mul? e (h.preInv e) = some e := by
    rw [hinv]
    exact (mem_partialIdempotents_iff _).mp he
  exact 𝒞.mul_eq_of_mul?_eq_some hm (h.comp_self_preInv e)

private lemma mul?_mul_right_mul_right {s t u : P} (ht : 𝒞.IsPreInverseOf s t)
    (hu : 𝒞.IsPreInverseOf s u) :
    𝒞.mul? (𝒞.mul s t ht.comp_right) (𝒞.mul s u hu.comp_right) =
      some (𝒞.mul s u hu.comp_right) := by
  have hst_s : 𝒞.mul? (𝒞.mul s t ht.comp_right) s = some s := ht.mul?_mul_right_self
  have hst_s_c : 𝒞.Comp (𝒞.mul s t ht.comp_right) s :=
    𝒞.comp_iff_isSome.mpr (by rw [hst_s]; rfl)
  have ha := (𝒞.bind_eq_of_comp hst_s_c hu.comp_right).symm
  rwa [𝒞.mul?_eq_some hu.comp_right, Option.bind_some, hst_s, Option.bind_some,
    𝒞.mul?_eq_some hu.comp_right] at ha

private lemma mul?_mul_left_mul_left {s t u : P} (ht : 𝒞.IsPreInverseOf s t)
    (hu : 𝒞.IsPreInverseOf s u) :
    𝒞.mul? (𝒞.mul t s ht.comp_left) (𝒞.mul u s hu.comp_left) =
      some (𝒞.mul t s ht.comp_left) := by
  have hs_us : 𝒞.mul? s (𝒞.mul u s hu.comp_left) = some s := hu.mul?_self_mul_left
  have hs_us_c : 𝒞.Comp s (𝒞.mul u s hu.comp_left) :=
    𝒞.comp_iff_isSome.mpr (by rw [hs_us]; rfl)
  have ha := 𝒞.bind_eq_of_comp ht.comp_left hs_us_c
  rwa [𝒞.mul?_eq_some ht.comp_left, Option.bind_some, hs_us, Option.bind_some,
    𝒞.mul?_eq_some ht.comp_left] at ha

/-- A regular pre-constellation `𝒞` is inverse if and only if for all partial idempotents
`e, f ∈ E(𝒞)`, `e = e · (f · e)` and `f = f · (e · f)` imply `e = f`. -/
theorem isInverse_iff_of_isRegular {𝒞 : PreConstellation P} (hreg : 𝒞.IsRegular) :
    𝒞.IsInverse ↔
      ∀ ⦃e f : P⦄, e ∈ partialIdempotents 𝒞.mul? → f ∈ partialIdempotents 𝒞.mul? →
        (𝒞.mul? f e).bind (𝒞.mul? e ·) = some e →
        (𝒞.mul? e f).bind (𝒞.mul? f ·) = some f → e = f := by
  refine ⟨fun hInv e f he _ hefe hfef ↦ ?_, fun hidem s ↦ ?_⟩
  · exact (hInv e).unique (𝒞.isPreInverseOf_self_of_mem_partialIdempotents he) ⟨hefe, hfef⟩
  · obtain ⟨t, ht⟩ := (𝒞.isRegular_iff_exists_isPreInverseOf.mp hreg) s
    refine ⟨t, ht, fun u hu ↦ ?_⟩
    let st := 𝒞.mul s t ht.comp_right
    let su := 𝒞.mul s u hu.comp_right
    let ts := 𝒞.mul t s ht.comp_left
    let us := 𝒞.mul u s hu.comp_left
    have hst_idem : st ∈ partialIdempotents 𝒞.mul? := ht.mul_right_mem_partialIdempotents
    have hsu_idem : su ∈ partialIdempotents 𝒞.mul? := hu.mul_right_mem_partialIdempotents
    have hts_idem : ts ∈ partialIdempotents 𝒞.mul? := ht.mul_left_mem_partialIdempotents
    have hus_idem : us ∈ partialIdempotents 𝒞.mul? := hu.mul_left_mem_partialIdempotents
    have hsu_eq_st : su = st := by
      refine hidem hsu_idem hst_idem ?_ ?_
      · rw [𝒞.mul?_mul_right_mul_right ht hu, Option.bind_some]
        exact (mem_partialIdempotents_iff _).mp hsu_idem
      · rw [𝒞.mul?_mul_right_mul_right hu ht, Option.bind_some]
        exact (mem_partialIdempotents_iff _).mp hst_idem
    have hus_eq_ts : us = ts := by
      refine hidem hus_idem hts_idem ?_ ?_
      · rw [𝒞.mul?_mul_left_mul_left ht hu, Option.bind_some]
        exact 𝒞.mul?_mul_left_mul_left hu ht
      · rw [𝒞.mul?_mul_left_mul_left hu ht, Option.bind_some]
        exact 𝒞.mul?_mul_left_mul_left ht hu
    have hts_u : 𝒞.mul? ts u = some u := by
      have h := hu.mul?_mul_left_self
      change 𝒞.mul? us u = some u at h
      rwa [hus_eq_ts] at h
    have ht_su : 𝒞.mul? t su = some u := by
      have ha := (𝒞.bind_eq_of_comp ht.comp_left hu.comp_right).symm
      rw [𝒞.mul?_eq_some hu.comp_right, Option.bind_some, 𝒞.mul?_eq_some ht.comp_left,
        Option.bind_some] at ha
      exact ha.trans hts_u
    rw [hsu_eq_st] at ht_su
    exact Option.some.inj (ht_su.symm.trans ht.mul?_other_mul_right)

end InversePreConstellation

/-! #### Specialization to Regular and Inverse Semigroups -/

section SemigroupSpecialization
variable (S : Type u) [Semigroup S]

/-- In `PreConstellation.ofSemigroup S`, `IsPreInverseOf a b` is the standard semigroup inverse
relation `a * b * a = a ∧ b * a * b = b`. -/
@[simp, grind =] theorem isPreInverseOf_ofSemigroup_iff {a b : S} :
    (ofSemigroup S).IsPreInverseOf a b ↔ a * b * a = a ∧ b * a * b = b := by
  simp [IsPreInverseOf, _root_.mul_assoc]
/-- Equivalence between `(ofSemigroup S).IsPreInverseOf` and `IsSemigroupInverse`. -/
theorem isPreInverseOf_ofSemigroup_iff_isSemigroupInverse {a b : S} :
    (ofSemigroup S).IsPreInverseOf a b ↔ IsSemigroupInverse a b := by
  rw [isPreInverseOf_ofSemigroup_iff, isSemigroupInverse_iff]
/-- `(PreConstellation.ofSemigroup S).IsRegular` specializes to semigroup regularity
`∀ a : S, ∃ b : S, a * b * a = a`. -/
theorem isRegular_ofSemigroup_iff :
    (ofSemigroup S).IsRegular ↔ ∀ a : S, ∃ b : S, a * b * a = a := by
  simp [IsRegular, _root_.mul_assoc]
/-- `(PreConstellation.ofSemigroup S).IsRegular` is equivalent to `Semigroup.IsRegular S`. -/
theorem isRegular_ofSemigroup_iff_isRegular :
    (ofSemigroup S).IsRegular ↔ Semigroup.IsRegular S := by
  rw [(ofSemigroup S).isRegular_iff_exists_isPreInverseOf, Semigroup.isRegular_iff]
  refine forall_congr' fun a ↦ ?_
  rw [isVonNeumannRegularElem_iff_exists_isSemigroupInverse]
  exact exists_congr fun b ↦ isPreInverseOf_ofSemigroup_iff_isSemigroupInverse S

/-- `(PreConstellation.ofSemigroup S).IsInverse` specializes to unique semigroup inverses
`∀ a : S, ∃! b : S, a * b * a = a ∧ b * a * b = b`. -/
theorem isInverse_ofSemigroup_iff :
    (ofSemigroup S).IsInverse ↔ ∀ a : S, ∃! b : S, a * b * a = a ∧ b * a * b = b := by
  simp only [IsInverse, isPreInverseOf_ofSemigroup_iff]
/-- `(PreConstellation.ofSemigroup S).IsInverse` is equivalent to
`Semigroup.HasUniqueInverses S`. -/
theorem isInverse_ofSemigroup_iff_hasUniqueInverses :
    (ofSemigroup S).IsInverse ↔ Semigroup.HasUniqueInverses S := by
  rw [isInverse_ofSemigroup_iff, Semigroup.hasUniqueInverses_iff]
  simp only [isSemigroupInverse_iff]
/-- Every inverse semigroup `S` forms an inverse pre-constellation under `ofSemigroup S`. -/
theorem isInverse_ofSemigroup {T : Type u} [InverseSemigroup T] : (ofSemigroup T).IsInverse :=
  (isInverse_ofSemigroup_iff_hasUniqueInverses T).mpr (InverseSemigroup.hasUniqueInverses T)
/-- In `ofSemigroup T` for an inverse semigroup `T`, `preInv` agrees with `star`. -/
@[simp, grind =] theorem isInverse_ofSemigroup_preInv {T : Type u} [InverseSemigroup T] (s : T) :
    (isInverse_ofSemigroup (T := T)).preInv s = star s := by
  symm
  apply (isInverse_ofSemigroup (T := T)).preInv_unique
  rw [isPreInverseOf_ofSemigroup_iff_isSemigroupInverse]
  exact InverseSemigroup.isSemigroupInverse_star s

end SemigroupSpecialization
end PreConstellation

/-- In any regular semigroup `S` (`∀ a : S, ∃ b : S, a = a * b * a`), the idempotent sandwich
antisymmetry condition `e = e * f * e → f = f * e * f → e = f` is equivalent to commutativity of
all idempotents `e * f = f * e`. -/
theorem idempotents_sandwich_eq_iff_comm_of_regular {S : Type u} [Semigroup S]
    (hreg : ∀ a : S, ∃ b : S, a = a * b * a) :
    (∀ e ∈ InverseSemigroup.idempotents S, ∀ f ∈ InverseSemigroup.idempotents S,
      e = e * f * e → f = f * e * f → e = f) ↔
      ∀ e ∈ InverseSemigroup.idempotents S, ∀ f ∈ InverseSemigroup.idempotents S,
        e * f = f * e := by
  have hregP : (PreConstellation.ofSemigroup S).IsRegular := by
    rw [PreConstellation.isRegular_ofSemigroup_iff]
    exact fun a ↦ let ⟨b, hb⟩ := hreg a; ⟨b, hb.symm⟩
  have hregS : Semigroup.IsRegular S :=
    (PreConstellation.isRegular_ofSemigroup_iff_isRegular S).mp hregP
  have h1 := PreConstellation.isInverse_iff_of_isRegular hregP
  rw [PreConstellation.isInverse_ofSemigroup_iff_hasUniqueInverses,
    Semigroup.hasUniqueInverses_iff_isRegular_and_comm] at h1
  refine ⟨fun hsand e he f hf ↦ ?_, fun hcomm e he f hf hefe hfef ↦ ?_⟩
  · have hU := h1.mpr fun {e' f'} he' hf' h1' h2' ↦ by
      rw [PreConstellation.partialIdempotents_ofSemigroup] at he' hf'
      simp only [PreConstellation.ofSemigroup_mul?, Option.bind_some, Option.some.injEq,
        ← _root_.mul_assoc] at h1' h2'
      exact hsand e' he' f' hf' h1'.symm h2'.symm
    exact hU.2 (InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp he)
      (InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp hf)
  · have hsand := h1.mp ⟨hregS, fun {x y} hx hy ↦
      hcomm x (InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mpr hx)
        y (InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mpr hy)⟩
    apply @hsand e f
    · rwa [PreConstellation.partialIdempotents_ofSemigroup]
    · rwa [PreConstellation.partialIdempotents_ofSemigroup]
    · simp [← _root_.mul_assoc, ← hefe]
    · simp [← _root_.mul_assoc, ← hfef]

/-- `Semigroup.IsRegular` formulation of the equivalence between idempotent sandwich antisymmetry
and commuting idempotents. -/
theorem Semigroup.IsRegular.idempotents_sandwich_eq_iff_comm {S : Type u} [Semigroup S]
    (hreg : Semigroup.IsRegular S) :
    (∀ e ∈ InverseSemigroup.idempotents S, ∀ f ∈ InverseSemigroup.idempotents S,
      e = e * f * e → f = f * e * f → e = f) ↔
      ∀ e ∈ InverseSemigroup.idempotents S, ∀ f ∈ InverseSemigroup.idempotents S,
        e * f = f * e := by
  refine idempotents_sandwich_eq_iff_comm_of_regular fun a ↦ ?_
  have hp := (PreConstellation.isRegular_ofSemigroup_iff S).mp
    ((PreConstellation.isRegular_ofSemigroup_iff_isRegular S).mpr hreg) a
  obtain ⟨b, hb⟩ := hp
  exact ⟨b, hb.symm⟩

/-! ### 4. Domain-Free Characterization of D-Inverse Constellations -/

namespace PreConstellation
section DomainFreeConditions
variable {P : Type u} (𝒞 : PreConstellation P)

/-- Commutativity of composable partial idempotents: for all `e, f ∈ E(𝒞)`, if `e · f` and `f · e`
both exist, then `e · f = f · e`. -/
def IdemCommOnComp : Prop :=
  ∀ ⦃e f : P⦄, e ∈ partialIdempotents 𝒞.mul? → f ∈ partialIdempotents 𝒞.mul? →
    (hef : 𝒞.Comp e f) → (hfe : 𝒞.Comp f e) → 𝒞.mul e f hef = 𝒞.mul f e hfe
lemma idemCommOnComp_def :
    𝒞.IdemCommOnComp =
      (∀ ⦃e f : P⦄, e ∈ partialIdempotents 𝒞.mul? → f ∈ partialIdempotents 𝒞.mul? →
        (hef : 𝒞.Comp e f) → (hfe : 𝒞.Comp f e) → 𝒞.mul e f hef = 𝒞.mul f e hfe) := rfl
/-- Characterization of `PreConstellation.IdemCommOnComp`. -/
@[grind =] theorem idemCommOnComp_iff {𝒞 : PreConstellation P} :
    𝒞.IdemCommOnComp ↔
      ∀ ⦃e f : P⦄, e ∈ partialIdempotents 𝒞.mul? → f ∈ partialIdempotents 𝒞.mul? →
        (hef : 𝒞.Comp e f) → (hfe : 𝒞.Comp f e) → 𝒞.mul e f hef = 𝒞.mul f e hfe := Iff.rfl
/-- `Option`-level characterization of `IdemCommOnComp`. -/
theorem idemCommOnComp_iff_mul? :
    𝒞.IdemCommOnComp ↔
      ∀ ⦃e f : P⦄, e ∈ partialIdempotents 𝒞.mul? → f ∈ partialIdempotents 𝒞.mul? →
        𝒞.Comp e f → 𝒞.Comp f e → 𝒞.mul? e f = 𝒞.mul? f e := by
  refine ⟨fun h e f he hf hef hfe ↦ ?_, fun h e f he hf hef hfe ↦ ?_⟩
  · rw [𝒞.mul?_eq_some hef, 𝒞.mul?_eq_some hfe, h he hf hef hfe]
  · exact Option.some.inj
      ((𝒞.mul?_eq_some hef).symm.trans ((h he hf hef hfe).trans (𝒞.mul?_eq_some hfe)))

/-- Partial idempotents act as right identities wherever defined: if `s · e` exists for `s : P` and
`e ∈ E(𝒞)`, then `s · e = s`. -/
def IdemAreRightIdentities : Prop :=
  ∀ ⦃s e : P⦄, e ∈ partialIdempotents 𝒞.mul? → 𝒞.Comp s e → 𝒞.mul? s e = some s
lemma idemAreRightIdentities_def :
    𝒞.IdemAreRightIdentities =
      (∀ ⦃s e : P⦄, e ∈ partialIdempotents 𝒞.mul? → 𝒞.Comp s e → 𝒞.mul? s e = some s) := rfl
/-- Characterization of `PreConstellation.IdemAreRightIdentities`. -/
@[grind =] theorem idemAreRightIdentities_iff {𝒞 : PreConstellation P} :
    𝒞.IdemAreRightIdentities ↔
      ∀ ⦃s e : P⦄, e ∈ partialIdempotents 𝒞.mul? → 𝒞.Comp s e → 𝒞.mul? s e = some s := Iff.rfl
/-- Totalized right-identity action of a partial idempotent under `IdemAreRightIdentities`. -/
theorem IdemAreRightIdentities.mul_eq_self {𝒞 : PreConstellation P}
    (hRI : 𝒞.IdemAreRightIdentities) {s e : P} (he : e ∈ partialIdempotents 𝒞.mul?)
    (hse : 𝒞.Comp s e) : 𝒞.mul s e hse = s :=
  𝒞.mul_eq_of_mul?_eq_some (hRI he hse) hse
/-- `IdemAreRightIdentities` is equivalent to the inclusion
$E(\mathcal{P}) \subseteq \mathrm{RI}(\mathcal{P})$. -/
theorem idemAreRightIdentities_iff_subset_rightIdentities :
    𝒞.IdemAreRightIdentities ↔ partialIdempotents 𝒞.mul? ⊆ rightIdentities 𝒞.mul? :=
  ⟨fun h e he s hse ↦ @h s e he hse, fun h s e he hse ↦ @h e he s hse⟩

end DomainFreeConditions
end PreConstellation

/-! #### Reduct of a D-Inverse Constellation -/

namespace DInverseConstellation
section PreConstellationReduct
variable {P : Type u} (𝒬 : DInverseConstellation P)

/-- In a D-inverse constellation, $E(\mathcal{Q}) = \mathrm{RI}(\mathcal{Q})$. -/
theorem partialIdempotents_eq_rightIdentities :
    partialIdempotents 𝒬.mul? = rightIdentities 𝒬.mul? :=
  𝒬.partialIdempotents_eq_rightIdentities_of_isDRegular 𝒬.isDRegular
/-- In a D-inverse constellation, $E(\mathcal{Q}) = D(\mathcal{Q})$. -/
theorem partialIdempotents_eq_projections :
    partialIdempotents 𝒬.mul? = 𝒬.projections :=
  𝒬.partialIdempotents_eq_projections_of_isDRegular 𝒬.isDRegular
/-- Every D-inverse `𝒬.inv s` is a pre-inverse of `s` in `𝒬.toPreConstellation`. -/
theorem isPreInverseOf_inv (s : P) : 𝒬.toPreConstellation.IsPreInverseOf s (𝒬.inv s) := by
  refine ⟨𝒬.mul?_self_mul_inv_self s, ?_⟩
  have h := 𝒬.mul?_self_mul_inv_self (𝒬.inv s)
  rwa [𝒬.inv_inv s] at h
/-- The pre-constellation reduct of any `DInverseConstellation` is regular. -/
theorem isRegular_toPreConstellation : 𝒬.toPreConstellation.IsRegular :=
  𝒬.toPreConstellation.isRegular_iff_exists_isPreInverseOf.mpr fun s ↦
    ⟨𝒬.inv s, 𝒬.isPreInverseOf_inv s⟩
/-- The pre-constellation reduct of any `DInverseConstellation` is an inverse pre-constellation. -/
theorem isInverse_toPreConstellation : 𝒬.toPreConstellation.IsInverse := by
  rw [PreConstellation.isInverse_iff_of_isRegular 𝒬.isRegular_toPreConstellation]
  intro e f he hf hefe hfef
  have hfe_c : 𝒬.Comp f e :=
    (Constellation.toPreConstellation_comp_iff 𝒬.toConstellation).mp
      (𝒬.toPreConstellation.comp_right_of_bind_right (by rw [hefe]; rfl))
  have hef_c : 𝒬.Comp e f :=
    (Constellation.toPreConstellation_comp_iff 𝒬.toConstellation).mp
      (𝒬.toPreConstellation.comp_right_of_bind_right (by rw [hfef]; rfl))
  rw [Constellation.toPreConstellation_mul?, 𝒬.partialIdempotents_eq_projections] at he hf
  exact 𝒬.isNormal he hf hef_c hfe_c

/-- In the pre-constellation reduct of a `DInverseConstellation`, the unique pre-inverse of `s`
coincides with its D-inverse `𝒬.inv s`. -/
@[simp, grind =] theorem isInverse_toPreConstellation_preInv (s : P) :
    𝒬.isInverse_toPreConstellation.preInv s = 𝒬.inv s :=
  (𝒬.isInverse_toPreConstellation.preInv_unique (𝒬.isPreInverseOf_inv s)).symm
/-- Every `DInverseConstellation` satisfies `IdemCommOnComp` on its pre-constellation reduct. -/
theorem idemCommOnComp_toPreConstellation : 𝒬.toPreConstellation.IdemCommOnComp := by
  intro e f he hf hef hfe
  rw [Constellation.toPreConstellation_mul?, 𝒬.partialIdempotents_eq_projections] at he hf
  have heq : e = f := 𝒬.isNormal he hf hef hfe
  change 𝒬.mul e f hef = 𝒬.mul f e hfe
  rw [𝒬.mul_right_of_mem_projections hf hef, 𝒬.mul_right_of_mem_projections he hfe, heq]

/-- Every `DInverseConstellation` satisfies `IdemAreRightIdentities` on its pre-constellation
reduct. -/
theorem idemAreRightIdentities_toPreConstellation :
    𝒬.toPreConstellation.IdemAreRightIdentities := by
  rw [𝒬.toPreConstellation.idemAreRightIdentities_iff_subset_rightIdentities]
  exact 𝒬.partialIdempotents_subset_rightIdentities_of_isDRegular 𝒬.isDRegular

end PreConstellationReduct
end DInverseConstellation

/-! #### Separation of Inverse Pre-Constellations from D-Inverse Constellations -/

namespace PreConstellation
section InverseSemigroupSeparation

/-- Every inverse semigroup `S`, viewed as a pre-constellation via `ofSemigroup S`, satisfies
`IdemCommOnComp`. -/
theorem idemCommOnComp_ofSemigroup (S : Type u) [InverseSemigroup S] :
    (ofSemigroup S).IdemCommOnComp := by
  intro e f he hf hef hfe
  rw [partialIdempotents_ofSemigroup, InverseSemigroup.mem_idempotents_iff] at he hf
  simp only [ofSemigroup_mul]
  exact InverseSemigroup.comm_of_idempotent he hf

/-- For an inverse semigroup `S`, `(ofSemigroup S).IdemAreRightIdentities` holds if and only if
`InverseSemigroup.idempotents S` has at most one element. -/
theorem idemAreRightIdentities_ofSemigroup_iff_subsingleton_idempotents (S : Type u)
    [InverseSemigroup S] :
    (ofSemigroup S).IdemAreRightIdentities ↔ (InverseSemigroup.idempotents S).Subsingleton := by
  refine ⟨fun hRI e he f hf ↦ ?_, fun hsub s e he ↦ ?_⟩
  · have hef : e * f = e := Option.some.inj
      (hRI (by rwa [partialIdempotents_ofSemigroup]) (ofSemigroup_comp S e f))
    have hfe : f * e = f := Option.some.inj
      (hRI (by rwa [partialIdempotents_ofSemigroup]) (ofSemigroup_comp S f e))
    have hcomm : e * f = f * e := InverseSemigroup.comm_of_idempotent he hf
    exact hef.symm.trans (hcomm.trans hfe)
  · rw [partialIdempotents_ofSemigroup] at he
    have heq : e = star s * s := hsub he (InverseSemigroup.star_mul_self_mem_idempotents s)
    intro _
    simp only [ofSemigroup_mul?, Option.some.injEq]
    rw [heq, ← _root_.mul_assoc, InverseSemigroup.mul_star_mul_self]

/-- For any nonempty type `X`, the symmetric inverse semigroup `InverseSemigroup.PartialPerm X`
forms an inverse pre-constellation satisfying `IdemCommOnComp` that fails
`IdemAreRightIdentities`. -/
theorem not_idemAreRightIdentities_ofSemigroup_partialPerm (X : Type u) [Nonempty X] :
    ¬ (ofSemigroup (InverseSemigroup.PartialPerm X)).IdemAreRightIdentities := by
  rw [idemAreRightIdentities_ofSemigroup_iff_subsingleton_idempotents]
  intro hsub
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1 := InverseSemigroup.PartialPerm.partialId_mem_idempotents (Set.univ : Set X)
  have h0 := InverseSemigroup.PartialPerm.partialId_mem_idempotents (∅ : Set X)
  have heq : (Set.univ : Set X) = ∅ :=
    InverseSemigroup.PartialPerm.partialId_inj.mp (hsub h1 h0)
  have hx : x₀ ∈ (∅ : Set X) := heq ▸ Set.mem_univ x₀
  exact Set.notMem_empty x₀ hx

end InverseSemigroupSeparation
end PreConstellation

/-- Two-element semilattice inverse semigroup structure on `Bool` with `mul := Bool.and` and
`star := id`. -/
@[instance_reducible] def boolSemilatticeInverseSemigroup : InverseSemigroup Bool where
  mul := Bool.and
  mul_assoc := by exact Bool.and_assoc
  star := id
  star_involutive := by intro b; cases b <;> rfl
  star_mul := by intro a b; cases a <;> cases b <;> rfl
  mul_star_mul_self := by intro b; cases b <;> rfl
  comm_of_idempotent := by intro e f _ _; cases e <;> cases f <;> rfl

/-- Pre-constellation associated with the two-element semilattice inverse semigroup on `Bool`
(`mul := Bool.and`). -/
def boolSemilatticePreConstellation : PreConstellation Bool :=
  @PreConstellation.ofSemigroup Bool boolSemilatticeInverseSemigroup.toSemigroup
/-- Partial multiplication in `boolSemilatticePreConstellation` is `some (a && b)`. -/
@[simp, grind =] theorem boolSemilatticePreConstellation_mul? (a b : Bool) :
    boolSemilatticePreConstellation.mul? a b = some (a && b) := rfl
/-- `boolSemilatticePreConstellation` is an inverse pre-constellation satisfying `IdemCommOnComp`,
yet fails `IdemAreRightIdentities` (and hence is not the reduct of any `DInverseConstellation`). -/
theorem isInverse_and_idemCommOnComp_and_not_idemAreRightIdentities_bool :
    boolSemilatticePreConstellation.IsInverse ∧
      boolSemilatticePreConstellation.IdemCommOnComp ∧
      ¬ boolSemilatticePreConstellation.IdemAreRightIdentities := by
  let inst : InverseSemigroup Bool := boolSemilatticeInverseSemigroup
  refine ⟨@PreConstellation.isInverse_ofSemigroup Bool inst,
    @PreConstellation.idemCommOnComp_ofSemigroup Bool inst, ?_⟩
  intro hRI
  have hf_idem : false ∈ partialIdempotents boolSemilatticePreConstellation.mul? := by
    rw [mem_partialIdempotents_iff, isPartialIdempotent_iff]
    rfl
  have hcomp : boolSemilatticePreConstellation.Comp true false := by
    rw [PreConstellation.comp_iff_isSome]
    rfl
  have htf := hRI hf_idem hcomp
  rw [boolSemilatticePreConstellation_mul?] at htf
  exact Bool.noConfusion (Option.some.inj htf)

/-- `boolSemilatticePreConstellation` does not arise as `𝒬.toPreConstellation` for any
`DInverseConstellation Bool`. -/
theorem not_exists_dInverseConstellation_boolSemilatticePreConstellation :
    ¬ ∃ 𝒬 : DInverseConstellation Bool, 𝒬.toPreConstellation = boolSemilatticePreConstellation := by
  rintro ⟨𝒬, h𝒬⟩
  exact isInverse_and_idemCommOnComp_and_not_idemAreRightIdentities_bool.2.2
    (h𝒬 ▸ 𝒬.idemAreRightIdentities_toPreConstellation)

/-! #### Reconstruction of a D-Inverse Constellation from an Inverse Pre-Constellation -/

namespace PreConstellation
section Reconstruction
variable {P : Type u}

/-- In an inverse pre-constellation satisfying `IdemAreRightIdentities`, right identities coincide
with partial idempotents: $\mathrm{RI}(\mathcal{P}) = E(\mathcal{P})$. -/
theorem IsInverse.rightIdentities_eq_partialIdempotents {𝒞 : PreConstellation P}
    (hInv : 𝒞.IsInverse) (hRI : 𝒞.IdemAreRightIdentities) :
    rightIdentities 𝒞.mul? = partialIdempotents 𝒞.mul? := by
  refine Set.Subset.antisymm (fun s hs ↦ ?_)
    (𝒞.idemAreRightIdentities_iff_subset_rightIdentities.mp hRI)
  let ds := 𝒞.mul s (hInv.preInv s) (hInv.comp_self_preInv s)
  have hds_s : 𝒞.mul? ds s = some s := (hInv.isPreInverseOf_preInv s).mul?_mul_right_self
  have hds_c : (𝒞.mul? ds s).isSome := by rw [hds_s]; rfl
  have hri_eq : 𝒞.mul? ds s = some ds := hs ds hds_c
  have hs_eq : s = ds := Option.some.inj (hds_s.symm.trans hri_eq)
  rw [hs_eq]
  exact hInv.mul_self_preInv_mem_partialIdempotents s

/-- Remark: in an inverse pre-constellation, `IdemAreRightIdentities` already implies
`IdemCommOnComp` via the idempotent sandwich characterization. -/
theorem IsInverse.idemCommOnComp_of_idemAreRightIdentities {𝒞 : PreConstellation P}
    (hInv : 𝒞.IsInverse) (hRI : 𝒞.IdemAreRightIdentities) : 𝒞.IdemCommOnComp := by
  intro e f he hf hef hfe
  have hef_eq : 𝒞.mul? e f = some e := hRI hf hef
  have hfe_eq : 𝒞.mul? f e = some f := hRI he hfe
  have heq : e = f :=
    (𝒞.isInverse_iff_of_isRegular hInv.isRegular).mp hInv he hf
      (by rw [hfe_eq, Option.bind_some, hef_eq])
      (by rw [hef_eq, Option.bind_some, hfe_eq])
  exact (𝒞.mul_eq_of_mul?_eq_some hef_eq hef).trans
    (heq.trans (𝒞.mul_eq_of_mul?_eq_some hfe_eq hfe).symm)

private lemma dom_unique_of_mul?_eq_self {𝒞 : PreConstellation P} (hInv : 𝒞.IsInverse)
    (hRI : 𝒞.IdemAreRightIdentities) {s e : P} (hes : 𝒞.mul? e s = some s) :
    e = 𝒞.mul s (hInv.preInv s) (hInv.comp_self_preInv s) := by
  let ds := 𝒞.mul s (hInv.preInv s) (hInv.comp_self_preInv s)
  have hes_c : 𝒞.Comp e s := 𝒞.comp_iff_isSome.mpr (by rw [hes]; rfl)
  have ha := (𝒞.bind_eq_of_comp hes_c (hInv.comp_self_preInv s)).symm
  rw [𝒞.mul?_eq_some (hInv.comp_self_preInv s), Option.bind_some, hes, Option.bind_some] at ha
  have he_ds : 𝒞.mul? e ds = some ds := ha.trans (𝒞.mul?_eq_some (hInv.comp_self_preInv s))
  have he_ds_c : 𝒞.Comp e ds := 𝒞.comp_iff_isSome.mpr (by rw [he_ds]; rfl)
  have he_eq : 𝒞.mul? e ds = some e := hRI (hInv.mul_self_preInv_mem_partialIdempotents s) he_ds_c
  exact Option.some.inj (he_eq.symm.trans he_ds)

/-- Every inverse pre-constellation `𝒞` satisfying `IdemCommOnComp` and `IdemAreRightIdentities`
carries a unique `DInverseConstellation` structure with `inv s = hInv.preInv s` and
`dom s = s · hInv.preInv s`. -/
noncomputable def toDInverseConstellation (𝒞 : PreConstellation P) (hInv : 𝒞.IsInverse)
    (hComm : 𝒞.IdemCommOnComp) (hRI : 𝒞.IdemAreRightIdentities) :
    DInverseConstellation P :=
  let 𝒬₀ : Constellation P :=
    { mul? := 𝒞.mul?
      mul?_assoc_of_right := by exact 𝒞.mul?_assoc_of_right
      comp_assoc := by exact 𝒞.comp_assoc
      existsUnique_dom := by
        intro s
        refine ⟨𝒞.mul s (hInv.preInv s) (hInv.comp_self_preInv s), ⟨?_, ?_⟩, fun e he ↦ ?_⟩
        · exact (𝒞.idemAreRightIdentities_iff_subset_rightIdentities.mp hRI)
            (hInv.mul_self_preInv_mem_partialIdempotents s)
        · exact (hInv.isPreInverseOf_preInv s).mul?_mul_right_self
        · exact dom_unique_of_mul?_eq_self hInv hRI he.2 }
  have hdom : ∀ s : P, 𝒬₀.dom s = 𝒞.mul s (hInv.preInv s) (hInv.comp_self_preInv s) := fun s ↦
    (𝒬₀.dom_unique
      ((𝒞.idemAreRightIdentities_iff_subset_rightIdentities.mp hRI)
        (hInv.mul_self_preInv_mem_partialIdempotents s))
      (hInv.isPreInverseOf_preInv s).mul?_mul_right_self).symm
  have hms : ∀ s : P, 𝒬₀.mul? s (hInv.preInv s) = some (𝒬₀.dom s) := fun s ↦ by
    rw [hdom s]
    exact 𝒞.mul?_eq_some (hInv.comp_self_preInv s)
  have hmi : ∀ s : P, 𝒬₀.mul? (hInv.preInv s) s = some (𝒬₀.dom (hInv.preInv s)) := fun s ↦ by
    have h := hms (hInv.preInv s)
    rwa [hInv.preInv_preInv s] at h
  have hN : 𝒬₀.IsNormal := fun e f he hf hef hfe ↦ by
    have he_idem : e ∈ partialIdempotents 𝒞.mul? := 𝒬₀.projections_subset_partialIdempotents he
    have hf_idem : f ∈ partialIdempotents 𝒞.mul? := 𝒬₀.projections_subset_partialIdempotents hf
    have heq := hComm he_idem hf_idem hef hfe
    exact (𝒬₀.mul_right_of_mem_projections hf hef).symm.trans
      (heq.trans (𝒬₀.mul_right_of_mem_projections he hfe))
  { toConstellation := 𝒬₀
    inv := hInv.preInv
    mul?_self_inv := by exact hms
    mul?_inv_self := by exact hmi
    inv_unique := by
      intro s t hst
      exact 𝒬₀.forall_unique_isDInverseOf_iff_isNormal.mpr hN s t (hInv.preInv s) hst
        ⟨hms s, hmi s⟩ }

/-- The pre-constellation reduct of `𝒞.toDInverseConstellation hInv hComm hRI` is `𝒞`. -/
@[simp, grind =]
theorem toDInverseConstellation_toPreConstellation (𝒞 : PreConstellation P) (hInv : 𝒞.IsInverse)
    (hComm : 𝒞.IdemCommOnComp) (hRI : 𝒞.IdemAreRightIdentities) :
    (𝒞.toDInverseConstellation hInv hComm hRI).toPreConstellation = 𝒞 := rfl
/-- Partial multiplication on `𝒞.toDInverseConstellation hInv hComm hRI` is `𝒞.mul?`. -/
@[simp, grind =] theorem toDInverseConstellation_mul? (𝒞 : PreConstellation P) (hInv : 𝒞.IsInverse)
    (hComm : 𝒞.IdemCommOnComp) (hRI : 𝒞.IdemAreRightIdentities) (x y : P) :
    (𝒞.toDInverseConstellation hInv hComm hRI).mul? x y = 𝒞.mul? x y := rfl
/-- D-inversion on `𝒞.toDInverseConstellation hInv hComm hRI` is `hInv.preInv`. -/
@[simp, grind =] theorem toDInverseConstellation_inv (𝒞 : PreConstellation P) (hInv : 𝒞.IsInverse)
    (hComm : 𝒞.IdemCommOnComp) (hRI : 𝒞.IdemAreRightIdentities) (s : P) :
    (𝒞.toDInverseConstellation hInv hComm hRI).inv s = hInv.preInv s := rfl
/-- Domain operation on `𝒞.toDInverseConstellation hInv hComm hRI` satisfies
`dom s = s · hInv.preInv s`. -/
@[simp, grind =] theorem toDInverseConstellation_dom (𝒞 : PreConstellation P) (hInv : 𝒞.IsInverse)
    (hComm : 𝒞.IdemCommOnComp) (hRI : 𝒞.IdemAreRightIdentities) (s : P) :
    (𝒞.toDInverseConstellation hInv hComm hRI).dom s =
      𝒞.mul s (hInv.preInv s) (hInv.comp_self_preInv s) := by
  symm
  exact (𝒞.toDInverseConstellation hInv hComm hRI).dom_unique
    ((𝒞.idemAreRightIdentities_iff_subset_rightIdentities.mp hRI)
      (hInv.mul_self_preInv_mem_partialIdempotents s))
    (hInv.isPreInverseOf_preInv s).mul?_mul_right_self

/-- Projections of `𝒞.toDInverseConstellation hInv hComm hRI` coincide with
`partialIdempotents 𝒞.mul?`. -/
@[simp, grind =]
theorem toDInverseConstellation_projections (𝒞 : PreConstellation P) (hInv : 𝒞.IsInverse)
    (hComm : 𝒞.IdemCommOnComp) (hRI : 𝒞.IdemAreRightIdentities) :
    (𝒞.toDInverseConstellation hInv hComm hRI).projections = partialIdempotents 𝒞.mul? :=
  (𝒞.toDInverseConstellation hInv hComm hRI).partialIdempotents_eq_projections.symm

end Reconstruction
end PreConstellation

namespace DInverseConstellation
/-- Two `DInverseConstellation`s with the same pre-constellation reduct are equal. -/
theorem toPreConstellation_injective {P : Type u} :
    Function.Injective (fun 𝒬 : DInverseConstellation P ↦ 𝒬.toPreConstellation) :=
  fun _ _ h ↦ DInverseConstellation.ext_mul? (congrArg PreConstellation.mul? h)
end DInverseConstellation

namespace PreConstellation
section Reconstruction
variable {P : Type u}

/-- The fiber of `DInverseConstellation`s over a pre-constellation `𝒞` is a subsingleton. -/
theorem subsingleton_dInverseConstellation_reduct (𝒞 : PreConstellation P) :
    {𝒬 : DInverseConstellation P | 𝒬.toPreConstellation = 𝒞}.Subsingleton :=
  fun _ h₁ _ h₂ ↦ DInverseConstellation.toPreConstellation_injective (h₁.trans h₂.symm)
/-- Domain-free characterization of D-inverse constellations: a pre-constellation `𝒞` is the reduct
of a (necessarily unique) `DInverseConstellation` if and only if `𝒞` is inverse and satisfies
`IdemCommOnComp` and `IdemAreRightIdentities`. -/
theorem exists_dInverseConstellation_iff (𝒞 : PreConstellation P) :
    (∃ 𝒬 : DInverseConstellation P, 𝒬.toPreConstellation = 𝒞) ↔
      𝒞.IsInverse ∧ 𝒞.IdemCommOnComp ∧ 𝒞.IdemAreRightIdentities :=
  ⟨fun ⟨𝒬, h𝒬⟩ ↦ h𝒬 ▸
    ⟨𝒬.isInverse_toPreConstellation,
      𝒬.idemCommOnComp_toPreConstellation,
      𝒬.idemAreRightIdentities_toPreConstellation⟩,
   fun ⟨hInv, hComm, hRI⟩ ↦
    ⟨𝒞.toDInverseConstellation hInv hComm hRI, rfl⟩⟩

/-- Predicate-level domain-free characterization: a pre-constellation `𝒞` extends to a
constellation satisfying `Constellation.IsDInverse` if and only if `𝒞` is inverse and satisfies
`IdemCommOnComp` and `IdemAreRightIdentities`. -/
theorem exists_constellation_isDInverse_iff (𝒞 : PreConstellation P) :
    (∃ 𝒬 : Constellation P, 𝒬.toPreConstellation = 𝒞 ∧ 𝒬.IsDInverse) ↔
      𝒞.IsInverse ∧ 𝒞.IdemCommOnComp ∧ 𝒞.IdemAreRightIdentities := by
  rw [← 𝒞.exists_dInverseConstellation_iff]
  exact ⟨fun ⟨𝒬, h𝒬, hD⟩ ↦ ⟨hD.toDInverseConstellation, h𝒬⟩,
    fun ⟨𝒬, h𝒬⟩ ↦ ⟨𝒬.toConstellation, h𝒬, 𝒬.isDInverse⟩⟩

end Reconstruction
end PreConstellation

end Papers.arxiv_2403_17282
