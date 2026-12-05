module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali,
   "On the isomorphism problem for power semigroups", arXiv:2402.11475 (2024-02-18),
   https://arxiv.org/abs/2402.11475.
   Original paper copyright (c) 2024 Salvatore Tringali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2402_11475.DownwardComplete
public import Mathlib.Algebra.Regular.Basic

/-!
# Morphisms and Invariants of Power Semigroups

This module establishes the basic morphism and invariant properties for power semigroups:
preservation and reflection of left/right/two-sided regularity under multiplicative and additive
isomorphisms, transfer of commutativity across isomorphisms between downward complete
subsemigroups of power semigroups, and functoriality of the large and finitary power semigroup
constructions along homomorphisms and isomorphisms.

## Main declarations

- `mulEquiv_isLeftRegular_iff`, `isLeftRegular_map_mulEquiv`, `mulEquiv_isRightRegular_iff`,
  `isRightRegular_map_mulEquiv`, `mulEquiv_isRegular_iff`, `isRegular_map_mulEquiv` (and
  additive counterparts `addEquiv_isAddLeftRegular_iff`, `isAddLeftRegular_map_addEquiv`,
  `addEquiv_isAddRightRegular_iff`, `isAddRightRegular_map_addEquiv`, `addEquiv_isAddRegular_iff`,
  `isAddRegular_map_addEquiv`): preservation and reflection of cancellative (regular) elements
  under isomorphisms.
- `instPowerSemigroupIsMulCommutative`, `isMulCommutative_of_mulEquiv_left`,
  `isMulCommutative_of_mulEquiv_right`, `mul_comm_of_mulEquiv_left`,
  `mul_comm_of_mulEquiv_right` (and additive counterparts): commutativity of $\mathcal{P}(S)$ and
  transfer of commutativity across any isomorphism between downward complete subsemigroups.
- `powerSemigroupMap`, `addPowerSemigroupMap`, `powerSemigroupCongr`, `addPowerSemigroupCongr`:
  functorial pushforward homomorphisms and induced isomorphisms on large power semigroups, with
  full `@[simp, grind =]` APIs.
- `finPowerSemigroupMap`, `finAddPowerSemigroupMap`, `finPowerSemigroupCongr`,
  `finAddPowerSemigroupCongr`: functorial pushforward homomorphisms and induced isomorphisms on
  finitary power semigroups, compatible with `FinPowerSemigroup.toPowerSemigroup`.

## Source correspondence

- Specification file: `tringali.tex` (`arXiv:2402.11475`):
  - Section 2, Remark 2.1(1) (`\label{rem:2.1(1)}`, lines 197–204):
    `mulEquiv_isLeftRegular_iff`, `isLeftRegular_map_mulEquiv`, `mulEquiv_isRightRegular_iff`,
    `isRightRegular_map_mulEquiv`, `mulEquiv_isRegular_iff`, `isRegular_map_mulEquiv`.
  - Section 2, Remark 2.1(3) (`\label{rem:2.1(3)}`, lines 215–219):
    `instPowerSemigroupIsMulCommutative`, `isMulCommutative_of_mulEquiv_left`,
    `isMulCommutative_of_mulEquiv_right`, `mul_comm_of_mulEquiv_left`,
    `mul_comm_of_mulEquiv_right`.
  - Section 1 & Section 2, Remark 2.1(4) (`\label{rem:2.1(4)}`, lines 85–89, 222–241):
    `powerSemigroupMap`, `powerSemigroupCongr`, `finPowerSemigroupMap`,
    `finPowerSemigroupCongr`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_11475

section RegularityMorphisms

/-- A multiplicative isomorphism preserves and reflects left-regularity. -/
@[to_additive
/-- An additive isomorphism preserves and reflects additive left-regularity. -/]
theorem mulEquiv_isLeftRegular_iff {H K : Type*} [Mul H] [Mul K] (f : H ≃* K) {x : H} :
    IsLeftRegular (f x) ↔ IsLeftRegular x := by
  refine ⟨fun h y z hyz ↦ f.injective (h (by simp only [← map_mul, hyz])),
    fun h u v huv ↦ ?_⟩
  obtain ⟨y, rfl⟩ := f.surjective u
  obtain ⟨z, rfl⟩ := f.surjective v
  simp only [← map_mul] at huv
  exact congrArg f (h (f.injective huv))

/-- A multiplicative isomorphism preserves and reflects right-regularity. -/
@[to_additive
/-- An additive isomorphism preserves and reflects additive right-regularity. -/]
theorem mulEquiv_isRightRegular_iff {H K : Type*} [Mul H] [Mul K] (f : H ≃* K) {x : H} :
    IsRightRegular (f x) ↔ IsRightRegular x := by
  refine ⟨fun h y z hyz ↦ f.injective (h (by simp only [← map_mul, hyz])),
    fun h u v huv ↦ ?_⟩
  obtain ⟨y, rfl⟩ := f.surjective u
  obtain ⟨z, rfl⟩ := f.surjective v
  simp only [← map_mul] at huv
  exact congrArg f (h (f.injective huv))

/-- A multiplicative isomorphism preserves and reflects regularity. -/
@[to_additive
/-- An additive isomorphism preserves and reflects additive regularity. -/]
theorem mulEquiv_isRegular_iff {H K : Type*} [Mul H] [Mul K] (f : H ≃* K) {x : H} :
    IsRegular (f x) ↔ IsRegular x := by
  simp only [_root_.isRegular_iff, mulEquiv_isLeftRegular_iff f, mulEquiv_isRightRegular_iff f]

/-- The image of a left-regular element under a multiplicative isomorphism is left-regular. -/
@[to_additive
/-- The image of an additive left-regular element under an additive isomorphism is additive
left-regular. -/]
theorem isLeftRegular_map_mulEquiv {H K : Type*} [Mul H] [Mul K] {x : H}
    (hx : IsLeftRegular x) (f : H ≃* K) : IsLeftRegular (f x) :=
  (mulEquiv_isLeftRegular_iff f).mpr hx

/-- The image of a right-regular element under a multiplicative isomorphism is right-regular. -/
@[to_additive
/-- The image of an additive right-regular element under an additive isomorphism is additive
right-regular. -/]
theorem isRightRegular_map_mulEquiv {H K : Type*} [Mul H] [Mul K] {x : H}
    (hx : IsRightRegular x) (f : H ≃* K) : IsRightRegular (f x) :=
  (mulEquiv_isRightRegular_iff f).mpr hx

/-- The image of a regular element under a multiplicative isomorphism is regular. -/
@[to_additive
/-- The image of an additive regular element under an additive isomorphism is additive
regular. -/]
theorem isRegular_map_mulEquiv {H K : Type*} [Mul H] [Mul K] {x : H}
    (hx : IsRegular x) (f : H ≃* K) : IsRegular (f x) :=
  (mulEquiv_isRegular_iff f).mpr hx

end RegularityMorphisms

section CommutativityTransfer

/-- The large power semigroup $\mathcal{P}(S)$ is commutative whenever $S$ has commutative
multiplication. -/
@[to_additive instAddPowerSemigroupIsAddCommutative
/-- The large additive power semigroup $\mathcal{P}(S)$ is additively commutative whenever $S$
has commutative addition. -/]
scoped instance instPowerSemigroupIsMulCommutative {S : Type*} [Mul S] [IsMulCommutative S] :
    IsMulCommutative (PowerSemigroup S) :=
  ⟨⟨fun X Y ↦ PowerSemigroup.ext fun z ↦ by
    simp only [PowerSemigroup.mem_mul]
    exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨y, hy, x, hx, hxy ▸ mul_comm' y x⟩,
      fun ⟨y, hy, x, hx, hyx⟩ ↦ ⟨x, hx, y, hy, hyx ▸ mul_comm' x y⟩⟩⟩⟩

/-- If $H$ has commutative multiplication and $P \le \mathcal{P}(H)$ is multiplicatively
isomorphic to a downward complete subsemigroup $Q \le \mathcal{P}(K)$, then multiplication in $K$
is commutative. -/
@[to_additive
/-- If $H$ has commutative addition and $P \le \mathcal{P}(H)$ is additively isomorphic to a
downward complete additive subsemigroup $Q \le \mathcal{P}(K)$, then addition in $K$ is
commutative. -/]
theorem mul_comm_of_mulEquiv_left {H K : Type*} [Mul H] [Mul K] [IsMulCommutative H]
    {P : Subsemigroup (PowerSemigroup H)} {Q : Subsemigroup (PowerSemigroup K)}
    (hQ : IsDownwardComplete Q) (f : P ≃* Q) (u v : K) : u * v = v * u := by
  let U : Q := ⟨PowerSemigroup.singleton u, hQ.singleton_mem u⟩
  let V : Q := ⟨PowerSemigroup.singleton v, hQ.singleton_mem v⟩
  have hcomm : f.symm U * f.symm V = f.symm V * f.symm U :=
    Subtype.ext (mul_comm' (f.symm U : PowerSemigroup H) (f.symm V : PowerSemigroup H))
  have hUV : U * V = V * U := by
    calc
      U * V = f (f.symm U) * f (f.symm V) := by simp only [f.apply_symm_apply]
      _ = f (f.symm U * f.symm V) := (map_mul f _ _).symm
      _ = f (f.symm V * f.symm U) := congrArg f hcomm
      _ = f (f.symm V) * f (f.symm U) := map_mul f _ _
      _ = V * U := by simp only [f.apply_symm_apply]
  have hsing :
      PowerSemigroup.singleton u * PowerSemigroup.singleton v =
        PowerSemigroup.singleton v * PowerSemigroup.singleton u :=
    congrArg Subtype.val hUV
  rw [PowerSemigroup.singleton_mul_singleton, PowerSemigroup.singleton_mul_singleton,
    PowerSemigroup.singleton_inj] at hsing
  exact hsing

/-- If $H$ has commutative multiplication and $P \le \mathcal{P}(H)$ is multiplicatively
isomorphic to a downward complete subsemigroup $Q \le \mathcal{P}(K)$, then $K$ has commutative
multiplication. -/
@[to_additive
/-- If $H$ has commutative addition and $P \le \mathcal{P}(H)$ is additively isomorphic to a
downward complete additive subsemigroup $Q \le \mathcal{P}(K)$, then $K$ has commutative
addition. -/]
theorem isMulCommutative_of_mulEquiv_left {H K : Type*} [Mul H] [Mul K] [IsMulCommutative H]
    {P : Subsemigroup (PowerSemigroup H)} {Q : Subsemigroup (PowerSemigroup K)}
    (hQ : IsDownwardComplete Q) (f : P ≃* Q) : IsMulCommutative K :=
  IsMulCommutative.of_comm (mul_comm_of_mulEquiv_left hQ f)

/-- If $K$ has commutative multiplication and a downward complete subsemigroup
$P \le \mathcal{P}(H)$ is multiplicatively isomorphic to $Q \le \mathcal{P}(K)$, then
multiplication in $H$ is commutative. -/
@[to_additive
/-- If $K$ has commutative addition and a downward complete additive subsemigroup
$P \le \mathcal{P}(H)$ is additively isomorphic to $Q \le \mathcal{P}(K)$, then addition in $H$
is commutative. -/]
theorem mul_comm_of_mulEquiv_right {H K : Type*} [Mul H] [Mul K] [IsMulCommutative K]
    {P : Subsemigroup (PowerSemigroup H)} {Q : Subsemigroup (PowerSemigroup K)}
    (hP : IsDownwardComplete P) (f : P ≃* Q) (u v : H) : u * v = v * u :=
  mul_comm_of_mulEquiv_left hP f.symm u v

/-- If $K$ has commutative multiplication and a downward complete subsemigroup
$P \le \mathcal{P}(H)$ is multiplicatively isomorphic to $Q \le \mathcal{P}(K)$, then $H$ has
commutative multiplication. -/
@[to_additive
/-- If $K$ has commutative addition and a downward complete additive subsemigroup
$P \le \mathcal{P}(H)$ is additively isomorphic to $Q \le \mathcal{P}(K)$, then $H$ has
commutative addition. -/]
theorem isMulCommutative_of_mulEquiv_right {H K : Type*} [Mul H] [Mul K] [IsMulCommutative K]
    {P : Subsemigroup (PowerSemigroup H)} {Q : Subsemigroup (PowerSemigroup K)}
    (hP : IsDownwardComplete P) (f : P ≃* Q) : IsMulCommutative H :=
  isMulCommutative_of_mulEquiv_left hP f.symm

end CommutativityTransfer

section PowerSemigroupFunctoriality

/-- Functorial pushforward homomorphism $\mathcal{P}(H) \to \mathcal{P}(K)$ induced by a
multiplicative homomorphism $f : H \to K$, sending $X \mapsto f[X]$. -/
@[to_additive addPowerSemigroupMap
/-- Functorial pushforward additive homomorphism $\mathcal{P}(H) \to \mathcal{P}(K)$ induced by
an additive homomorphism $f : H \to K$, sending $X \mapsto f[X]$. -/]
def powerSemigroupMap {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K) :
    PowerSemigroup H →ₙ* PowerSemigroup K where
  toFun X := ⟨f '' (X : Set H), X.coe_nonempty.image f⟩
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul f)

/-- Definitional unfolding of `powerSemigroupMap`. -/
@[to_additive addPowerSemigroupMap_def
/-- Definitional unfolding of `addPowerSemigroupMap`. -/]
lemma powerSemigroupMap_def {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K)
    (X : PowerSemigroup H) :
    powerSemigroupMap f X = ⟨f '' (X : Set H), X.coe_nonempty.image f⟩ := by
  rfl

/-- The underlying set of `powerSemigroupMap f X` is the direct image `f '' X`. -/
@[to_additive (attr := simp, grind =) coe_addPowerSemigroupMap
/-- The underlying set of `addPowerSemigroupMap f X` is the direct image `f '' X`. -/]
lemma coe_powerSemigroupMap {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K)
    (X : PowerSemigroup H) :
    (powerSemigroupMap f X : Set K) = f '' (X : Set H) := by
  rfl

/-- Membership in `powerSemigroupMap f X` holds if and only if the element is the image of
some member of `X`. -/
@[to_additive (attr := simp, grind =) mem_addPowerSemigroupMap
/-- Membership in `addPowerSemigroupMap f X` holds if and only if the element is the image of
some member of `X`. -/]
lemma mem_powerSemigroupMap {H K : Type*} [Mul H] [Mul K] {f : H →ₙ* K}
    {X : PowerSemigroup H} {y : K} :
    y ∈ powerSemigroupMap f X ↔ ∃ x ∈ X, f x = y :=
  Set.mem_image f X y

/-- Pushing forward a singleton $\{a\}$ along $f : H \to K$ yields $\{f(a)\}$. -/
@[to_additive (attr := simp, grind =) addPowerSemigroupMap_singleton
/-- Pushing forward a singleton $\{a\}$ along $f : H \to K$ yields $\{f(a)\}$. -/]
lemma powerSemigroupMap_singleton {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K) (a : H) :
    powerSemigroupMap f (PowerSemigroup.singleton a) = PowerSemigroup.singleton (f a) :=
  SetLike.coe_injective Set.image_singleton

/-- Pushing forward along the identity homomorphism $\mathrm{id}_H$ yields the identity
homomorphism on $\mathcal{P}(H)$. -/
@[to_additive (attr := simp, grind =) addPowerSemigroupMap_id
/-- Pushing forward along the identity additive homomorphism $\mathrm{id}_H$ yields the identity
additive homomorphism on $\mathcal{P}(H)$. -/]
lemma powerSemigroupMap_id {H : Type*} [Mul H] :
    powerSemigroupMap (MulHom.id H) = MulHom.id (PowerSemigroup H) :=
  MulHom.ext fun _ ↦ SetLike.coe_injective (Set.image_id _)

/-- Pushing forward $X \in \mathcal{P}(H)$ along the identity homomorphism fixes $X$. -/
@[to_additive addPowerSemigroupMap_id_apply
/-- Pushing forward $X \in \mathcal{P}(H)$ along the identity additive homomorphism fixes
$X$. -/]
lemma powerSemigroupMap_id_apply {H : Type*} [Mul H] (X : PowerSemigroup H) :
    powerSemigroupMap (MulHom.id H) X = X := by
  rw [powerSemigroupMap_id, MulHom.id_apply]

/-- Pushforward on `PowerSemigroup` preserves composition of multiplicative homomorphisms. -/
@[to_additive (attr := simp, grind =) addPowerSemigroupMap_comp
/-- Pushforward on `AddPowerSemigroup` preserves composition of additive homomorphisms. -/]
lemma powerSemigroupMap_comp {H K L : Type*} [Mul H] [Mul K] [Mul L]
    (g : K →ₙ* L) (f : H →ₙ* K) :
    powerSemigroupMap (g.comp f) = (powerSemigroupMap g).comp (powerSemigroupMap f) :=
  MulHom.ext fun _ ↦ SetLike.coe_injective (Set.image_image g f _).symm

/-- Applied form of `powerSemigroupMap_comp`:
`powerSemigroupMap (g.comp f) X = powerSemigroupMap g (powerSemigroupMap f X)`. -/
@[to_additive addPowerSemigroupMap_comp_apply
/-- Applied form of `addPowerSemigroupMap_comp`:
`addPowerSemigroupMap (g.comp f) X = addPowerSemigroupMap g (addPowerSemigroupMap f X)`. -/]
lemma powerSemigroupMap_comp_apply {H K L : Type*} [Mul H] [Mul K] [Mul L]
    (g : K →ₙ* L) (f : H →ₙ* K) (X : PowerSemigroup H) :
    powerSemigroupMap (g.comp f) X = powerSemigroupMap g (powerSemigroupMap f X) := by
  rw [powerSemigroupMap_comp, MulHom.comp_apply]

/-- Pushforward `powerSemigroupMap f` is monotone with respect to subset inclusion. -/
@[to_additive addPowerSemigroupMap_mono
/-- Pushforward `addPowerSemigroupMap f` is monotone with respect to subset inclusion. -/]
lemma powerSemigroupMap_mono {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K) :
    Monotone (powerSemigroupMap f) :=
  fun _ _ h ↦ Set.image_mono h

/-- If $f : H \to K$ is injective, then `powerSemigroupMap f` is injective. -/
@[to_additive addPowerSemigroupMap_injective
/-- If $f : H \to K$ is injective, then `addPowerSemigroupMap f` is injective. -/]
theorem powerSemigroupMap_injective {H K : Type*} [Mul H] [Mul K] {f : H →ₙ* K}
    (hf : Function.Injective f) : Function.Injective (powerSemigroupMap f) :=
  fun _ _ h ↦ SetLike.coe_injective (Set.image_injective.mpr hf (congrArg SetLike.coe h))

/-- If $f : H \to K$ is surjective, then `powerSemigroupMap f` is surjective. -/
@[to_additive addPowerSemigroupMap_surjective
/-- If $f : H \to K$ is surjective, then `addPowerSemigroupMap f` is surjective. -/]
theorem powerSemigroupMap_surjective {H K : Type*} [Mul H] [Mul K] {f : H →ₙ* K}
    (hf : Function.Surjective f) : Function.Surjective (powerSemigroupMap f) := by
  intro Y
  obtain ⟨y, hy⟩ := Y.coe_nonempty
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨⟨f ⁻¹' (Y : Set K), ⟨x, hy⟩⟩, SetLike.coe_injective (Set.image_preimage_eq Y hf)⟩

/-- Functorial multiplicative isomorphism $\mathcal{P}(H) \simeq^* \mathcal{P}(K)$ induced by
a multiplicative isomorphism $f : H \simeq^* K$. -/
@[to_additive addPowerSemigroupCongr
/-- Functorial additive isomorphism $\mathcal{P}(H) \simeq^+ \mathcal{P}(K)$ induced by an
additive isomorphism $f : H \simeq^+ K$. -/]
def powerSemigroupCongr {H K : Type*} [Mul H] [Mul K] (f : H ≃* K) :
    PowerSemigroup H ≃* PowerSemigroup K where
  toFun := powerSemigroupMap f.toMulHom
  invFun := powerSemigroupMap f.symm.toMulHom
  left_inv X := SetLike.coe_injective (f.toEquiv.symm_image_image X)
  right_inv Y := SetLike.coe_injective (f.toEquiv.image_symm_image Y)
  map_mul' := map_mul (powerSemigroupMap f.toMulHom)

/-- Definitional unfolding of `powerSemigroupCongr`. -/
@[to_additive addPowerSemigroupCongr_def
/-- Definitional unfolding of `addPowerSemigroupCongr`. -/]
lemma powerSemigroupCongr_def {H K : Type*} [Mul H] [Mul K] (f : H ≃* K)
    (X : PowerSemigroup H) :
    powerSemigroupCongr f X = powerSemigroupMap (f : H →ₙ* K) X := by
  rfl

/-- The underlying set of `powerSemigroupCongr f X` is the direct image `f '' X`. -/
@[to_additive (attr := simp, grind =) coe_addPowerSemigroupCongr
/-- The underlying set of `addPowerSemigroupCongr f X` is the direct image `f '' X`. -/]
lemma coe_powerSemigroupCongr {H K : Type*} [Mul H] [Mul K] (f : H ≃* K)
    (X : PowerSemigroup H) :
    (powerSemigroupCongr f X : Set K) = f '' (X : Set H) := by
  rfl

/-- Membership in `powerSemigroupCongr f X` holds if and only if the element is the image of
some member of `X`. -/
@[to_additive (attr := simp, grind =) mem_addPowerSemigroupCongr
/-- Membership in `addPowerSemigroupCongr f X` holds if and only if the element is the image of
some member of `X`. -/]
lemma mem_powerSemigroupCongr {H K : Type*} [Mul H] [Mul K] {f : H ≃* K}
    {X : PowerSemigroup H} {y : K} :
    y ∈ powerSemigroupCongr f X ↔ ∃ x ∈ X, f x = y :=
  Set.mem_image f X y

/-- Applying `powerSemigroupCongr f` to a singleton $\{a\}$ yields $\{f(a)\}$. -/
@[to_additive (attr := simp, grind =) addPowerSemigroupCongr_singleton
/-- Applying `addPowerSemigroupCongr f` to a singleton $\{a\}$ yields $\{f(a)\}$. -/]
lemma powerSemigroupCongr_singleton {H K : Type*} [Mul H] [Mul K] (f : H ≃* K) (a : H) :
    powerSemigroupCongr f (PowerSemigroup.singleton a) = PowerSemigroup.singleton (f a) :=
  powerSemigroupMap_singleton f.toMulHom a

/-- The induced isomorphism for the identity isomorphism on $H$ is the identity isomorphism on
$\mathcal{P}(H)$. -/
@[to_additive (attr := simp, grind =) addPowerSemigroupCongr_refl
/-- The induced additive isomorphism for the identity additive isomorphism on $H$ is the identity
additive isomorphism on $\mathcal{P}(H)$. -/]
lemma powerSemigroupCongr_refl {H : Type*} [Mul H] :
    powerSemigroupCongr (MulEquiv.refl H) = MulEquiv.refl (PowerSemigroup H) :=
  MulEquiv.ext fun _ ↦ powerSemigroupMap_id_apply _

/-- The inverse of `powerSemigroupCongr f` is `powerSemigroupCongr f.symm`. -/
@[to_additive (attr := simp, grind =) addPowerSemigroupCongr_symm
/-- The inverse of `addPowerSemigroupCongr f` is `addPowerSemigroupCongr f.symm`. -/]
lemma powerSemigroupCongr_symm {H K : Type*} [Mul H] [Mul K] (f : H ≃* K) :
    (powerSemigroupCongr f).symm = powerSemigroupCongr f.symm := by
  rfl

/-- `powerSemigroupCongr` preserves composition of multiplicative isomorphisms. -/
@[to_additive (attr := simp, grind =) addPowerSemigroupCongr_trans
/-- `addPowerSemigroupCongr` preserves composition of additive isomorphisms. -/]
lemma powerSemigroupCongr_trans {H K L : Type*} [Mul H] [Mul K] [Mul L]
    (f₁ : H ≃* K) (f₂ : K ≃* L) :
    powerSemigroupCongr (f₁.trans f₂) =
      (powerSemigroupCongr f₁).trans (powerSemigroupCongr f₂) :=
  MulEquiv.ext fun X ↦ powerSemigroupMap_comp_apply f₂.toMulHom f₁.toMulHom X

end PowerSemigroupFunctoriality

section FinPowerSemigroupFunctoriality

/-- Functorial pushforward homomorphism $\mathcal{P}_{\mathrm{fin}}(H) \to
\mathcal{P}_{\mathrm{fin}}(K)$ induced by $f : H \to K$, sending $X \mapsto f[X]$. -/
@[to_additive finAddPowerSemigroupMap
/-- Functorial pushforward additive homomorphism $\mathcal{P}_{\mathrm{fin}}(H) \to
\mathcal{P}_{\mathrm{fin}}(K)$ induced by $f : H \to K$, sending $X \mapsto f[X]$. -/]
def finPowerSemigroupMap {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K) :
    FinPowerSemigroup H →ₙ* FinPowerSemigroup K where
  toFun X := ⟨f '' (X : Set H), X.coe_finite.image f, X.coe_nonempty.image f⟩
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul f)

/-- Definitional unfolding of `finPowerSemigroupMap`. -/
@[to_additive finAddPowerSemigroupMap_def
/-- Definitional unfolding of `finAddPowerSemigroupMap`. -/]
lemma finPowerSemigroupMap_def {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K)
    (X : FinPowerSemigroup H) :
    finPowerSemigroupMap f X =
      ⟨f '' (X : Set H), X.coe_finite.image f, X.coe_nonempty.image f⟩ := by
  rfl

/-- The underlying set of `finPowerSemigroupMap f X` is the direct image `f '' X`. -/
@[to_additive (attr := simp, grind =) coe_finAddPowerSemigroupMap
/-- The underlying set of `finAddPowerSemigroupMap f X` is the direct image `f '' X`. -/]
lemma coe_finPowerSemigroupMap {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K)
    (X : FinPowerSemigroup H) :
    (finPowerSemigroupMap f X : Set K) = f '' (X : Set H) := by
  rfl

/-- Membership in `finPowerSemigroupMap f X` holds if and only if the element is the image of
some member of `X`. -/
@[to_additive (attr := simp, grind =) mem_finAddPowerSemigroupMap
/-- Membership in `finAddPowerSemigroupMap f X` holds if and only if the element is the image of
some member of `X`. -/]
lemma mem_finPowerSemigroupMap {H K : Type*} [Mul H] [Mul K] {f : H →ₙ* K}
    {X : FinPowerSemigroup H} {y : K} :
    y ∈ finPowerSemigroupMap f X ↔ ∃ x ∈ X, f x = y :=
  Set.mem_image f X y

/-- Forgetting finiteness commutes with pushforward along $f : H \to K$. -/
@[to_additive (attr := simp, grind =) toAddPowerSemigroup_finAddPowerSemigroupMap
/-- Forgetting finiteness commutes with pushforward along $f : H \to K$. -/]
lemma toPowerSemigroup_finPowerSemigroupMap {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K)
    (X : FinPowerSemigroup H) :
    FinPowerSemigroup.toPowerSemigroup (finPowerSemigroupMap f X) =
      powerSemigroupMap f (FinPowerSemigroup.toPowerSemigroup X) := by
  rfl

/-- Pushing forward a finitary singleton $\{a\}$ along $f : H \to K$ yields $\{f(a)\}$. -/
@[to_additive (attr := simp, grind =) finAddPowerSemigroupMap_singleton
/-- Pushing forward a finitary singleton $\{a\}$ along $f : H \to K$ yields $\{f(a)\}$. -/]
lemma finPowerSemigroupMap_singleton {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K) (a : H) :
    finPowerSemigroupMap f (FinPowerSemigroup.singleton a) =
      FinPowerSemigroup.singleton (f a) :=
  SetLike.coe_injective Set.image_singleton

/-- Pushing forward along the identity homomorphism $\mathrm{id}_H$ yields the identity
homomorphism on $\mathcal{P}_{\mathrm{fin}}(H)$. -/
@[to_additive (attr := simp, grind =) finAddPowerSemigroupMap_id
/-- Pushing forward along the identity additive homomorphism $\mathrm{id}_H$ yields the identity
additive homomorphism on $\mathcal{P}_{\mathrm{fin}}(H)$. -/]
lemma finPowerSemigroupMap_id {H : Type*} [Mul H] :
    finPowerSemigroupMap (MulHom.id H) = MulHom.id (FinPowerSemigroup H) :=
  MulHom.ext fun _ ↦ SetLike.coe_injective (Set.image_id _)

/-- Pushing forward $X \in \mathcal{P}_{\mathrm{fin}}(H)$ along the identity homomorphism fixes
$X$. -/
@[to_additive finAddPowerSemigroupMap_id_apply
/-- Pushing forward $X \in \mathcal{P}_{\mathrm{fin}}(H)$ along the identity additive homomorphism
fixes $X$. -/]
lemma finPowerSemigroupMap_id_apply {H : Type*} [Mul H] (X : FinPowerSemigroup H) :
    finPowerSemigroupMap (MulHom.id H) X = X := by
  rw [finPowerSemigroupMap_id, MulHom.id_apply]

/-- Pushforward on `FinPowerSemigroup` preserves composition of multiplicative homomorphisms. -/
@[to_additive (attr := simp, grind =) finAddPowerSemigroupMap_comp
/-- Pushforward on `FinAddPowerSemigroup` preserves composition of additive homomorphisms. -/]
lemma finPowerSemigroupMap_comp {H K L : Type*} [Mul H] [Mul K] [Mul L]
    (g : K →ₙ* L) (f : H →ₙ* K) :
    finPowerSemigroupMap (g.comp f) =
      (finPowerSemigroupMap g).comp (finPowerSemigroupMap f) :=
  MulHom.ext fun _ ↦ SetLike.coe_injective (Set.image_image g f _).symm

/-- Applied form of `finPowerSemigroupMap_comp`:
`finPowerSemigroupMap (g.comp f) X = finPowerSemigroupMap g (finPowerSemigroupMap f X)`. -/
@[to_additive finAddPowerSemigroupMap_comp_apply
/-- Applied form of `finAddPowerSemigroupMap_comp`:
`finAddPowerSemigroupMap (g.comp f) X =`
`finAddPowerSemigroupMap g (finAddPowerSemigroupMap f X)`. -/]
lemma finPowerSemigroupMap_comp_apply {H K L : Type*} [Mul H] [Mul K] [Mul L]
    (g : K →ₙ* L) (f : H →ₙ* K) (X : FinPowerSemigroup H) :
    finPowerSemigroupMap (g.comp f) X =
      finPowerSemigroupMap g (finPowerSemigroupMap f X) := by
  rw [finPowerSemigroupMap_comp, MulHom.comp_apply]

/-- Pushforward `finPowerSemigroupMap f` is monotone with respect to subset inclusion. -/
@[to_additive finAddPowerSemigroupMap_mono
/-- Pushforward `finAddPowerSemigroupMap f` is monotone with respect to subset inclusion. -/]
lemma finPowerSemigroupMap_mono {H K : Type*} [Mul H] [Mul K] (f : H →ₙ* K) :
    Monotone (finPowerSemigroupMap f) :=
  fun _ _ h ↦ Set.image_mono h

/-- If $f : H \to K$ is injective, then `finPowerSemigroupMap f` is injective. -/
@[to_additive finAddPowerSemigroupMap_injective
/-- If $f : H \to K$ is injective, then `finAddPowerSemigroupMap f` is injective. -/]
theorem finPowerSemigroupMap_injective {H K : Type*} [Mul H] [Mul K] {f : H →ₙ* K}
    (hf : Function.Injective f) : Function.Injective (finPowerSemigroupMap f) :=
  fun _ _ h ↦ SetLike.coe_injective (Set.image_injective.mpr hf (congrArg SetLike.coe h))

/-- If $f : H \to K$ is surjective, then `finPowerSemigroupMap f` is surjective. -/
@[to_additive finAddPowerSemigroupMap_surjective
/-- If $f : H \to K$ is surjective, then `finAddPowerSemigroupMap f` is surjective. -/]
theorem finPowerSemigroupMap_surjective {H K : Type*} [Mul H] [Mul K] {f : H →ₙ* K}
    (hf : Function.Surjective f) : Function.Surjective (finPowerSemigroupMap f) := by
  intro Y
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  let X : FinPowerSemigroup H := ⟨g '' (Y : Set K), Y.coe_finite.image g, Y.coe_nonempty.image g⟩
  refine ⟨X, SetLike.coe_injective ?_⟩
  rw [coe_finPowerSemigroupMap]
  change f '' (g '' (Y : Set K)) = (Y : Set K)
  rw [Set.image_image]
  simpa only [Set.image_id'] using Set.image_congr fun y _ ↦ hg y

/-- Functorial multiplicative isomorphism
$\mathcal{P}_{\mathrm{fin}}(H) \simeq^* \mathcal{P}_{\mathrm{fin}}(K)$ induced by
$f : H \simeq^* K$. -/
@[to_additive finAddPowerSemigroupCongr
/-- Functorial additive isomorphism
$\mathcal{P}_{\mathrm{fin}}(H) \simeq^+ \mathcal{P}_{\mathrm{fin}}(K)$ induced by
$f : H \simeq^+ K$. -/]
def finPowerSemigroupCongr {H K : Type*} [Mul H] [Mul K] (f : H ≃* K) :
    FinPowerSemigroup H ≃* FinPowerSemigroup K where
  toFun := finPowerSemigroupMap f.toMulHom
  invFun := finPowerSemigroupMap f.symm.toMulHom
  left_inv X := SetLike.coe_injective (f.toEquiv.symm_image_image X)
  right_inv Y := SetLike.coe_injective (f.toEquiv.image_symm_image Y)
  map_mul' := map_mul (finPowerSemigroupMap f.toMulHom)

/-- Definitional unfolding of `finPowerSemigroupCongr`. -/
@[to_additive finAddPowerSemigroupCongr_def
/-- Definitional unfolding of `finAddPowerSemigroupCongr`. -/]
lemma finPowerSemigroupCongr_def {H K : Type*} [Mul H] [Mul K] (f : H ≃* K)
    (X : FinPowerSemigroup H) :
    finPowerSemigroupCongr f X = finPowerSemigroupMap (f : H →ₙ* K) X := by
  rfl

/-- The underlying set of `finPowerSemigroupCongr f X` is the direct image `f '' X`. -/
@[to_additive (attr := simp, grind =) coe_finAddPowerSemigroupCongr
/-- The underlying set of `finAddPowerSemigroupCongr f X` is the direct image `f '' X`. -/]
lemma coe_finPowerSemigroupCongr {H K : Type*} [Mul H] [Mul K] (f : H ≃* K)
    (X : FinPowerSemigroup H) :
    (finPowerSemigroupCongr f X : Set K) = f '' (X : Set H) := by
  rfl

/-- Membership in `finPowerSemigroupCongr f X` holds if and only if the element is the image of
some member of `X`. -/
@[to_additive (attr := simp, grind =) mem_finAddPowerSemigroupCongr
/-- Membership in `finAddPowerSemigroupCongr f X` holds if and only if the element is the image
of some member of `X`. -/]
lemma mem_finPowerSemigroupCongr {H K : Type*} [Mul H] [Mul K] {f : H ≃* K}
    {X : FinPowerSemigroup H} {y : K} :
    y ∈ finPowerSemigroupCongr f X ↔ ∃ x ∈ X, f x = y :=
  Set.mem_image f X y

/-- Forgetting finiteness commutes with `finPowerSemigroupCongr`. -/
@[to_additive (attr := simp, grind =) toAddPowerSemigroup_finAddPowerSemigroupCongr
/-- Forgetting finiteness commutes with `finAddPowerSemigroupCongr`. -/]
lemma toPowerSemigroup_finPowerSemigroupCongr {H K : Type*} [Mul H] [Mul K] (f : H ≃* K)
    (X : FinPowerSemigroup H) :
    FinPowerSemigroup.toPowerSemigroup (finPowerSemigroupCongr f X) =
      powerSemigroupCongr f (FinPowerSemigroup.toPowerSemigroup X) := by
  rfl

/-- Applying `finPowerSemigroupCongr f` to a finitary singleton $\{a\}$ yields $\{f(a)\}$. -/
@[to_additive (attr := simp, grind =) finAddPowerSemigroupCongr_singleton
/-- Applying `finAddPowerSemigroupCongr f` to a finitary singleton $\{a\}$ yields
$\{f(a)\}$. -/]
lemma finPowerSemigroupCongr_singleton {H K : Type*} [Mul H] [Mul K] (f : H ≃* K) (a : H) :
    finPowerSemigroupCongr f (FinPowerSemigroup.singleton a) =
      FinPowerSemigroup.singleton (f a) :=
  finPowerSemigroupMap_singleton f.toMulHom a

/-- The induced isomorphism for the identity isomorphism on $H$ is the identity isomorphism on
$\mathcal{P}_{\mathrm{fin}}(H)$. -/
@[to_additive (attr := simp, grind =) finAddPowerSemigroupCongr_refl
/-- The induced additive isomorphism for the identity additive isomorphism on $H$ is the identity
additive isomorphism on $\mathcal{P}_{\mathrm{fin}}(H)$. -/]
lemma finPowerSemigroupCongr_refl {H : Type*} [Mul H] :
    finPowerSemigroupCongr (MulEquiv.refl H) = MulEquiv.refl (FinPowerSemigroup H) :=
  MulEquiv.ext fun _ ↦ finPowerSemigroupMap_id_apply _

/-- The inverse of `finPowerSemigroupCongr f` is `finPowerSemigroupCongr f.symm`. -/
@[to_additive (attr := simp, grind =) finAddPowerSemigroupCongr_symm
/-- The inverse of `finAddPowerSemigroupCongr f` is `finAddPowerSemigroupCongr f.symm`. -/]
lemma finPowerSemigroupCongr_symm {H K : Type*} [Mul H] [Mul K] (f : H ≃* K) :
    (finPowerSemigroupCongr f).symm = finPowerSemigroupCongr f.symm := by
  rfl

/-- `finPowerSemigroupCongr` preserves composition of multiplicative isomorphisms. -/
@[to_additive (attr := simp, grind =) finAddPowerSemigroupCongr_trans
/-- `finAddPowerSemigroupCongr` preserves composition of additive isomorphisms. -/]
lemma finPowerSemigroupCongr_trans {H K L : Type*} [Mul H] [Mul K] [Mul L]
    (f₁ : H ≃* K) (f₂ : K ≃* L) :
    finPowerSemigroupCongr (f₁.trans f₂) =
      (finPowerSemigroupCongr f₁).trans (finPowerSemigroupCongr f₂) :=
  MulEquiv.ext fun X ↦ finPowerSemigroupMap_comp_apply f₂.toMulHom f₁.toMulHom X

end FinPowerSemigroupFunctoriality

end Papers.arxiv_2402_11475
