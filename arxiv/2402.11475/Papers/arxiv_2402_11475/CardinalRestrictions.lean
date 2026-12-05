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

public import Papers.arxiv_2402_11475.PowerMorphisms

/-!
# Cardinal Restrictions for Power Semigroup Isomorphisms

This module restricts the functorial isomorphism `powerSemigroupCongr f` (and its additive
counterpart `addPowerSemigroupCongr f`) induced by a multiplicative (resp. additive) isomorphism
$f : H \simeq^* K$ (resp. $f : H \simeq^+ K$) between types with multiplication (resp. addition)
to the cardinal-bounded subsemigroups `ltCardSubsemigroup` and `leCardSubsemigroup` for infinite
cardinals $\kappa$ and $\kappa'$ satisfying $\mathrm{lift}(\kappa) = \mathrm{lift}(\kappa')$,
along with their same-universe specializations and `@[simp, grind =]` APIs.

## Main declarations

- `congr_mem_ltCardSubsemigroup_iff`, `congr_mem_leCardSubsemigroup_iff` (and additive
  counterparts `congr_mem_ltCardAddSubsemigroup_iff`, `congr_mem_leCardAddSubsemigroup_iff`):
  invariance of the strict and non-strict cardinal bounds under `powerSemigroupCongr f`.
- `ltCardSubsemigroupCongr`, `ltCardSubsemigroupCongr'` (and additive counterparts
  `ltCardAddSubsemigroupCongr`, `ltCardAddSubsemigroupCongr'`): restriction of
  `powerSemigroupCongr f` to $\mathcal{P}_{<\kappa}(H) \simeq^* \mathcal{P}_{<\kappa'}(K)$
  (and same-universe $\mathcal{P}_{<\kappa}(H) \simeq^* \mathcal{P}_{<\kappa}(K)$), with
  coercion, inverse, identity, and composition lemmas.
- `leCardSubsemigroupCongr`, `leCardSubsemigroupCongr'` (and additive counterparts
  `leCardAddSubsemigroupCongr`, `leCardAddSubsemigroupCongr'`): restriction of
  `powerSemigroupCongr f` to $\mathcal{P}_{\le\kappa}(H) \simeq^* \mathcal{P}_{\le\kappa'}(K)$
  (and same-universe $\mathcal{P}_{\le\kappa}(H) \simeq^* \mathcal{P}_{\le\kappa}(K)$), with
  coercion, inverse, identity, and composition lemmas.

## Source correspondence

- Specification file: `tringali.tex` (`arXiv:2402.11475`):
  - Section 2, Remark 2.1(4) (`\label{rem:2.1(4)}`, lines 238–241):
    `congr_mem_ltCardSubsemigroup_iff`, `congr_mem_leCardSubsemigroup_iff`,
    `ltCardSubsemigroupCongr`, `ltCardSubsemigroupCongr'`, `leCardSubsemigroupCongr`,
    `leCardSubsemigroupCongr'`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_11475

section CardinalRestrictions

open Cardinal

universe u v w

@[to_additive lift_mk_coe_addPowerSemigroupCongr]
private lemma lift_mk_coe_powerSemigroupCongr {H : Type u} {K : Type v} [Mul H] [Mul K]
    (f : H ≃* K) (X : PowerSemigroup H) :
    Cardinal.lift.{v} #(X : Set H) =
      Cardinal.lift.{u} #((powerSemigroupCongr f X : PowerSemigroup K) : Set K) := by
  rw [coe_powerSemigroupCongr]
  exact Cardinal.lift_mk_eq'.mpr ⟨f.toEquiv.image (X : Set H)⟩

/-- For types $H$ and $K$ with multiplication, `powerSemigroupCongr f X` belongs to
`ltCardSubsemigroup κ' hκ'` if and only if `X` belongs to `ltCardSubsemigroup κ hκ`, when
$\mathrm{lift}(\kappa) = \mathrm{lift}(\kappa')$. -/
@[to_additive congr_mem_ltCardAddSubsemigroup_iff
/-- For types $H$ and $K$ with addition, `addPowerSemigroupCongr f X` belongs to
`ltCardAddSubsemigroup κ' hκ'` if and only if `X` belongs to `ltCardAddSubsemigroup κ hκ`, when
$\mathrm{lift}(\kappa) = \mathrm{lift}(\kappa')$. -/]
lemma congr_mem_ltCardSubsemigroup_iff {H : Type u} {K : Type v} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {κ' : Cardinal.{v}} {hκ : ℵ₀ ≤ κ} {hκ' : ℵ₀ ≤ κ'}
    (hκ_eq : Cardinal.lift.{v} κ = Cardinal.lift.{u} κ') (f : H ≃* K)
    (X : PowerSemigroup H) :
    powerSemigroupCongr f X ∈ ltCardSubsemigroup (S := K) κ' hκ' ↔
      X ∈ ltCardSubsemigroup (S := H) κ hκ := by
  rw [mem_ltCardSubsemigroup, mem_ltCardSubsemigroup, ← lift_lt.{u, v}, ← lift_lt.{v, u},
    ← lift_mk_coe_powerSemigroupCongr f X, ← hκ_eq]

/-- For types $H$ and $K$ with multiplication, `powerSemigroupCongr f X` belongs to
`leCardSubsemigroup κ' hκ'` if and only if `X` belongs to `leCardSubsemigroup κ hκ`, when
$\mathrm{lift}(\kappa) = \mathrm{lift}(\kappa')$. -/
@[to_additive congr_mem_leCardAddSubsemigroup_iff
/-- For types $H$ and $K$ with addition, `addPowerSemigroupCongr f X` belongs to
`leCardAddSubsemigroup κ' hκ'` if and only if `X` belongs to `leCardAddSubsemigroup κ hκ`, when
$\mathrm{lift}(\kappa) = \mathrm{lift}(\kappa')$. -/]
lemma congr_mem_leCardSubsemigroup_iff {H : Type u} {K : Type v} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {κ' : Cardinal.{v}} {hκ : ℵ₀ ≤ κ} {hκ' : ℵ₀ ≤ κ'}
    (hκ_eq : Cardinal.lift.{v} κ = Cardinal.lift.{u} κ') (f : H ≃* K)
    (X : PowerSemigroup H) :
    powerSemigroupCongr f X ∈ leCardSubsemigroup (S := K) κ' hκ' ↔
      X ∈ leCardSubsemigroup (S := H) κ hκ := by
  rw [mem_leCardSubsemigroup, mem_leCardSubsemigroup, ← lift_le.{u, v}, ← lift_le.{v, u},
    ← lift_mk_coe_powerSemigroupCongr f X, ← hκ_eq]

/-- Restriction of `powerSemigroupCongr f` to a multiplicative isomorphism
$\mathcal{P}_{<\kappa}(H) \simeq^* \mathcal{P}_{<\kappa'}(K)$ for types $H$ and $K$ with
multiplication when $\mathrm{lift}(\kappa) = \mathrm{lift}(\kappa')$. -/
@[to_additive ltCardAddSubsemigroupCongr
/-- Restriction of `addPowerSemigroupCongr f` to an additive isomorphism
$\mathcal{P}_{<\kappa}(H) \simeq^+ \mathcal{P}_{<\kappa'}(K)$ for types $H$ and $K$ with
addition when $\mathrm{lift}(\kappa) = \mathrm{lift}(\kappa')$. -/]
def ltCardSubsemigroupCongr {H : Type u} {K : Type v} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {κ' : Cardinal.{v}} (hκ : ℵ₀ ≤ κ) (hκ' : ℵ₀ ≤ κ')
    (hκ_eq : Cardinal.lift.{v} κ = Cardinal.lift.{u} κ') (f : H ≃* K) :
    ltCardSubsemigroup (S := H) κ hκ ≃* ltCardSubsemigroup (S := K) κ' hκ' where
  toFun X := ⟨powerSemigroupCongr f (X : PowerSemigroup H),
    (congr_mem_ltCardSubsemigroup_iff hκ_eq f X.1).mpr X.2⟩
  invFun Y := ⟨powerSemigroupCongr f.symm (Y : PowerSemigroup K),
    (congr_mem_ltCardSubsemigroup_iff hκ_eq.symm f.symm Y.1).mpr Y.2⟩
  left_inv X := Subtype.ext <| by
    dsimp only
    rw [← powerSemigroupCongr_symm]
    exact (powerSemigroupCongr f).symm_apply_apply X.1
  right_inv Y := Subtype.ext <| by
    dsimp only
    rw [← powerSemigroupCongr_symm]
    exact (powerSemigroupCongr f).apply_symm_apply Y.1
  map_mul' X Y := Subtype.ext (map_mul (powerSemigroupCongr f) X.1 Y.1)

/-- Coercing `ltCardSubsemigroupCongr hκ hκ' hκ_eq f X` to `PowerSemigroup K` equals
`powerSemigroupCongr f (X : PowerSemigroup H)`. -/
@[to_additive (attr := simp, grind =) coe_ltCardAddSubsemigroupCongr_apply
/-- Coercing `ltCardAddSubsemigroupCongr hκ hκ' hκ_eq f X` to `AddPowerSemigroup K` equals
`addPowerSemigroupCongr f (X : AddPowerSemigroup H)`. -/]
lemma coe_ltCardSubsemigroupCongr_apply {H : Type u} {K : Type v} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {κ' : Cardinal.{v}} {hκ : ℵ₀ ≤ κ} {hκ' : ℵ₀ ≤ κ'}
    {hκ_eq : Cardinal.lift.{v} κ = Cardinal.lift.{u} κ'} (f : H ≃* K)
    (X : ltCardSubsemigroup (S := H) κ hκ) :
    (ltCardSubsemigroupCongr hκ hκ' hκ_eq f X : PowerSemigroup K) =
      powerSemigroupCongr f (X : PowerSemigroup H) := by
  rfl

/-- The inverse of `ltCardSubsemigroupCongr hκ hκ' hκ_eq f` is
`ltCardSubsemigroupCongr hκ' hκ hκ_eq.symm f.symm`. -/
@[to_additive (attr := simp, grind =) ltCardAddSubsemigroupCongr_symm
/-- The inverse of `ltCardAddSubsemigroupCongr hκ hκ' hκ_eq f` is
`ltCardAddSubsemigroupCongr hκ' hκ hκ_eq.symm f.symm`. -/]
lemma ltCardSubsemigroupCongr_symm {H : Type u} {K : Type v} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {κ' : Cardinal.{v}} {hκ : ℵ₀ ≤ κ} {hκ' : ℵ₀ ≤ κ'}
    {hκ_eq : Cardinal.lift.{v} κ = Cardinal.lift.{u} κ'} (f : H ≃* K) :
    (ltCardSubsemigroupCongr hκ hκ' hκ_eq f).symm =
      ltCardSubsemigroupCongr hκ' hκ hκ_eq.symm f.symm := by
  rfl

/-- Coercing `(ltCardSubsemigroupCongr hκ hκ' hκ_eq f).symm Y` to `PowerSemigroup H` equals
`powerSemigroupCongr f.symm (Y : PowerSemigroup K)`. -/
@[to_additive coe_ltCardAddSubsemigroupCongr_symm_apply
/-- Coercing `(ltCardAddSubsemigroupCongr hκ hκ' hκ_eq f).symm Y` to `AddPowerSemigroup H`
equals `addPowerSemigroupCongr f.symm (Y : AddPowerSemigroup K)`. -/]
lemma coe_ltCardSubsemigroupCongr_symm_apply {H : Type u} {K : Type v} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {κ' : Cardinal.{v}} {hκ : ℵ₀ ≤ κ} {hκ' : ℵ₀ ≤ κ'}
    {hκ_eq : Cardinal.lift.{v} κ = Cardinal.lift.{u} κ'} (f : H ≃* K)
    (Y : ltCardSubsemigroup (S := K) κ' hκ') :
    ((ltCardSubsemigroupCongr hκ hκ' hκ_eq f).symm Y : PowerSemigroup H) =
      powerSemigroupCongr f.symm (Y : PowerSemigroup K) := by
  rfl

/-- `ltCardSubsemigroupCongr` sends the identity multiplicative isomorphism on $H$ to the identity
multiplicative isomorphism on $\mathcal{P}_{<\kappa}(H)$. -/
@[to_additive (attr := simp, grind =) ltCardAddSubsemigroupCongr_refl
/-- `ltCardAddSubsemigroupCongr` sends the identity additive isomorphism on $H$ to the identity
additive isomorphism on $\mathcal{P}_{<\kappa}(H)$. -/]
lemma ltCardSubsemigroupCongr_refl {H : Type u} [Mul H]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {hκ_eq : Cardinal.lift.{u} κ = Cardinal.lift.{u} κ} :
    ltCardSubsemigroupCongr hκ hκ hκ_eq (MulEquiv.refl H) =
      MulEquiv.refl (ltCardSubsemigroup (S := H) κ hκ) := by
  exact MulEquiv.ext fun X ↦
    Subtype.ext (DFunLike.congr_fun powerSemigroupCongr_refl (X : PowerSemigroup H))

/-- `ltCardSubsemigroupCongr` preserves composition of multiplicative isomorphisms. -/
@[to_additive ltCardAddSubsemigroupCongr_trans
/-- `ltCardAddSubsemigroupCongr` preserves composition of additive isomorphisms. -/]
lemma ltCardSubsemigroupCongr_trans {H : Type u} {K : Type v} {L : Type w}
    [Mul H] [Mul K] [Mul L]
    {κ₁ : Cardinal.{u}} {κ₂ : Cardinal.{v}} {κ₃ : Cardinal.{w}}
    {hκ₁ : ℵ₀ ≤ κ₁} {hκ₂ : ℵ₀ ≤ κ₂} {hκ₃ : ℵ₀ ≤ κ₃}
    {hκ₁₂ : Cardinal.lift.{v} κ₁ = Cardinal.lift.{u} κ₂}
    {hκ₂₃ : Cardinal.lift.{w} κ₂ = Cardinal.lift.{v} κ₃}
    {hκ₁₃ : Cardinal.lift.{w} κ₁ = Cardinal.lift.{u} κ₃}
    (f₁ : H ≃* K) (f₂ : K ≃* L) :
    (ltCardSubsemigroupCongr hκ₁ hκ₂ hκ₁₂ f₁).trans
        (ltCardSubsemigroupCongr hκ₂ hκ₃ hκ₂₃ f₂) =
      ltCardSubsemigroupCongr hκ₁ hκ₃ hκ₁₃ (f₁.trans f₂) := by
  exact MulEquiv.ext fun X ↦
    Subtype.ext (DFunLike.congr_fun (powerSemigroupCongr_trans f₁ f₂) (X : PowerSemigroup H)).symm

/-- Same-universe specialization of `ltCardSubsemigroupCongr`: restriction of
`powerSemigroupCongr f` to $\mathcal{P}_{<\kappa}(H) \simeq^* \mathcal{P}_{<\kappa}(K)$. -/
@[to_additive ltCardAddSubsemigroupCongr'
/-- Same-universe specialization of `ltCardAddSubsemigroupCongr`: restriction of
`addPowerSemigroupCongr f` to $\mathcal{P}_{<\kappa}(H) \simeq^+ \mathcal{P}_{<\kappa}(K)$. -/]
def ltCardSubsemigroupCongr' {H K : Type u} [Mul H] [Mul K]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (f : H ≃* K) :
    ltCardSubsemigroup (S := H) κ hκ ≃* ltCardSubsemigroup (S := K) κ hκ :=
  ltCardSubsemigroupCongr hκ hκ rfl f

/-- Definitional unfolding of `ltCardSubsemigroupCongr'`. -/
@[to_additive ltCardAddSubsemigroupCongr'_def
/-- Definitional unfolding of `ltCardAddSubsemigroupCongr'`. -/]
lemma ltCardSubsemigroupCongr'_def {H K : Type u} [Mul H] [Mul K]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (f : H ≃* K) :
    ltCardSubsemigroupCongr' hκ f = ltCardSubsemigroupCongr hκ hκ rfl f := by
  rfl

/-- Coercing `ltCardSubsemigroupCongr' hκ f X` to `PowerSemigroup K` equals
`powerSemigroupCongr f (X : PowerSemigroup H)`. -/
@[to_additive (attr := simp, grind =) coe_ltCardAddSubsemigroupCongr'_apply
/-- Coercing `ltCardAddSubsemigroupCongr' hκ f X` to `AddPowerSemigroup K` equals
`addPowerSemigroupCongr f (X : AddPowerSemigroup H)`. -/]
lemma coe_ltCardSubsemigroupCongr'_apply {H K : Type u} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {hκ : ℵ₀ ≤ κ} (f : H ≃* K)
    (X : ltCardSubsemigroup (S := H) κ hκ) :
    (ltCardSubsemigroupCongr' hκ f X : PowerSemigroup K) =
      powerSemigroupCongr f (X : PowerSemigroup H) := by
  rfl

/-- `ltCardSubsemigroupCongr'` sends the identity multiplicative isomorphism on $H$ to the
identity multiplicative isomorphism on $\mathcal{P}_{<\kappa}(H)$. -/
@[to_additive (attr := simp, grind =) ltCardAddSubsemigroupCongr'_refl
/-- `ltCardAddSubsemigroupCongr'` sends the identity additive isomorphism on $H$ to the identity
additive isomorphism on $\mathcal{P}_{<\kappa}(H)$. -/]
lemma ltCardSubsemigroupCongr'_refl {H : Type u} [Mul H] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ltCardSubsemigroupCongr' hκ (MulEquiv.refl H) =
      MulEquiv.refl (ltCardSubsemigroup (S := H) κ hκ) := by
  exact ltCardSubsemigroupCongr_refl hκ

/-- The inverse of `ltCardSubsemigroupCongr' hκ f` is `ltCardSubsemigroupCongr' hκ f.symm`. -/
@[to_additive (attr := simp, grind =) ltCardAddSubsemigroupCongr'_symm
/-- The inverse of `ltCardAddSubsemigroupCongr' hκ f` is
`ltCardAddSubsemigroupCongr' hκ f.symm`. -/]
lemma ltCardSubsemigroupCongr'_symm {H K : Type u} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {hκ : ℵ₀ ≤ κ} (f : H ≃* K) :
    (ltCardSubsemigroupCongr' hκ f).symm = ltCardSubsemigroupCongr' hκ f.symm := by
  rfl

/-- Coercing `(ltCardSubsemigroupCongr' hκ f).symm Y` to `PowerSemigroup H` equals
`powerSemigroupCongr f.symm (Y : PowerSemigroup K)`. -/
@[to_additive coe_ltCardAddSubsemigroupCongr'_symm_apply
/-- Coercing `(ltCardAddSubsemigroupCongr' hκ f).symm Y` to `AddPowerSemigroup H` equals
`addPowerSemigroupCongr f.symm (Y : AddPowerSemigroup K)`. -/]
lemma coe_ltCardSubsemigroupCongr'_symm_apply {H K : Type u} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {hκ : ℵ₀ ≤ κ} (f : H ≃* K)
    (Y : ltCardSubsemigroup (S := K) κ hκ) :
    ((ltCardSubsemigroupCongr' hκ f).symm Y : PowerSemigroup H) =
      powerSemigroupCongr f.symm (Y : PowerSemigroup K) := by
  rfl

/-- `ltCardSubsemigroupCongr'` preserves composition of multiplicative isomorphisms. -/
@[to_additive (attr := simp, grind =) ltCardAddSubsemigroupCongr'_trans
/-- `ltCardAddSubsemigroupCongr'` preserves composition of additive isomorphisms. -/]
lemma ltCardSubsemigroupCongr'_trans {H K L : Type u} [Mul H] [Mul K] [Mul L]
    {κ : Cardinal.{u}} {hκ : ℵ₀ ≤ κ} (f₁ : H ≃* K) (f₂ : K ≃* L) :
    ltCardSubsemigroupCongr' hκ (f₁.trans f₂) =
      (ltCardSubsemigroupCongr' hκ f₁).trans (ltCardSubsemigroupCongr' hκ f₂) := by
  exact (ltCardSubsemigroupCongr_trans f₁ f₂).symm

/-- Restriction of `powerSemigroupCongr f` to a multiplicative isomorphism
$\mathcal{P}_{\le\kappa}(H) \simeq^* \mathcal{P}_{\le\kappa'}(K)$ for types $H$ and $K$ with
multiplication when $\mathrm{lift}(\kappa) = \mathrm{lift}(\kappa')$. -/
@[to_additive leCardAddSubsemigroupCongr
/-- Restriction of `addPowerSemigroupCongr f` to an additive isomorphism
$\mathcal{P}_{\le\kappa}(H) \simeq^+ \mathcal{P}_{\le\kappa'}(K)$ for types $H$ and $K$ with
addition when $\mathrm{lift}(\kappa) = \mathrm{lift}(\kappa')$. -/]
def leCardSubsemigroupCongr {H : Type u} {K : Type v} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {κ' : Cardinal.{v}} (hκ : ℵ₀ ≤ κ) (hκ' : ℵ₀ ≤ κ')
    (hκ_eq : Cardinal.lift.{v} κ = Cardinal.lift.{u} κ') (f : H ≃* K) :
    leCardSubsemigroup (S := H) κ hκ ≃* leCardSubsemigroup (S := K) κ' hκ' where
  toFun X := ⟨powerSemigroupCongr f (X : PowerSemigroup H),
    (congr_mem_leCardSubsemigroup_iff hκ_eq f X.1).mpr X.2⟩
  invFun Y := ⟨powerSemigroupCongr f.symm (Y : PowerSemigroup K),
    (congr_mem_leCardSubsemigroup_iff hκ_eq.symm f.symm Y.1).mpr Y.2⟩
  left_inv X := Subtype.ext <| by
    dsimp only
    rw [← powerSemigroupCongr_symm]
    exact (powerSemigroupCongr f).symm_apply_apply X.1
  right_inv Y := Subtype.ext <| by
    dsimp only
    rw [← powerSemigroupCongr_symm]
    exact (powerSemigroupCongr f).apply_symm_apply Y.1
  map_mul' X Y := Subtype.ext (map_mul (powerSemigroupCongr f) X.1 Y.1)

/-- Coercing `leCardSubsemigroupCongr hκ hκ' hκ_eq f X` to `PowerSemigroup K` equals
`powerSemigroupCongr f (X : PowerSemigroup H)`. -/
@[to_additive (attr := simp, grind =) coe_leCardAddSubsemigroupCongr_apply
/-- Coercing `leCardAddSubsemigroupCongr hκ hκ' hκ_eq f X` to `AddPowerSemigroup K` equals
`addPowerSemigroupCongr f (X : AddPowerSemigroup H)`. -/]
lemma coe_leCardSubsemigroupCongr_apply {H : Type u} {K : Type v} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {κ' : Cardinal.{v}} {hκ : ℵ₀ ≤ κ} {hκ' : ℵ₀ ≤ κ'}
    {hκ_eq : Cardinal.lift.{v} κ = Cardinal.lift.{u} κ'} (f : H ≃* K)
    (X : leCardSubsemigroup (S := H) κ hκ) :
    (leCardSubsemigroupCongr hκ hκ' hκ_eq f X : PowerSemigroup K) =
      powerSemigroupCongr f (X : PowerSemigroup H) := by
  rfl

/-- The inverse of `leCardSubsemigroupCongr hκ hκ' hκ_eq f` is
`leCardSubsemigroupCongr hκ' hκ hκ_eq.symm f.symm`. -/
@[to_additive (attr := simp, grind =) leCardAddSubsemigroupCongr_symm
/-- The inverse of `leCardAddSubsemigroupCongr hκ hκ' hκ_eq f` is
`leCardAddSubsemigroupCongr hκ' hκ hκ_eq.symm f.symm`. -/]
lemma leCardSubsemigroupCongr_symm {H : Type u} {K : Type v} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {κ' : Cardinal.{v}} {hκ : ℵ₀ ≤ κ} {hκ' : ℵ₀ ≤ κ'}
    {hκ_eq : Cardinal.lift.{v} κ = Cardinal.lift.{u} κ'} (f : H ≃* K) :
    (leCardSubsemigroupCongr hκ hκ' hκ_eq f).symm =
      leCardSubsemigroupCongr hκ' hκ hκ_eq.symm f.symm := by
  rfl

/-- Coercing `(leCardSubsemigroupCongr hκ hκ' hκ_eq f).symm Y` to `PowerSemigroup H` equals
`powerSemigroupCongr f.symm (Y : PowerSemigroup K)`. -/
@[to_additive coe_leCardAddSubsemigroupCongr_symm_apply
/-- Coercing `(leCardAddSubsemigroupCongr hκ hκ' hκ_eq f).symm Y` to `AddPowerSemigroup H`
equals `addPowerSemigroupCongr f.symm (Y : AddPowerSemigroup K)`. -/]
lemma coe_leCardSubsemigroupCongr_symm_apply {H : Type u} {K : Type v} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {κ' : Cardinal.{v}} {hκ : ℵ₀ ≤ κ} {hκ' : ℵ₀ ≤ κ'}
    {hκ_eq : Cardinal.lift.{v} κ = Cardinal.lift.{u} κ'} (f : H ≃* K)
    (Y : leCardSubsemigroup (S := K) κ' hκ') :
    ((leCardSubsemigroupCongr hκ hκ' hκ_eq f).symm Y : PowerSemigroup H) =
      powerSemigroupCongr f.symm (Y : PowerSemigroup K) := by
  rfl

/-- `leCardSubsemigroupCongr` sends the identity multiplicative isomorphism on $H$ to the identity
multiplicative isomorphism on $\mathcal{P}_{\le\kappa}(H)$. -/
@[to_additive (attr := simp, grind =) leCardAddSubsemigroupCongr_refl
/-- `leCardAddSubsemigroupCongr` sends the identity additive isomorphism on $H$ to the identity
additive isomorphism on $\mathcal{P}_{\le\kappa}(H)$. -/]
lemma leCardSubsemigroupCongr_refl {H : Type u} [Mul H]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {hκ_eq : Cardinal.lift.{u} κ = Cardinal.lift.{u} κ} :
    leCardSubsemigroupCongr hκ hκ hκ_eq (MulEquiv.refl H) =
      MulEquiv.refl (leCardSubsemigroup (S := H) κ hκ) := by
  exact MulEquiv.ext fun X ↦
    Subtype.ext (DFunLike.congr_fun powerSemigroupCongr_refl (X : PowerSemigroup H))

/-- `leCardSubsemigroupCongr` preserves composition of multiplicative isomorphisms. -/
@[to_additive leCardAddSubsemigroupCongr_trans
/-- `leCardAddSubsemigroupCongr` preserves composition of additive isomorphisms. -/]
lemma leCardSubsemigroupCongr_trans {H : Type u} {K : Type v} {L : Type w}
    [Mul H] [Mul K] [Mul L]
    {κ₁ : Cardinal.{u}} {κ₂ : Cardinal.{v}} {κ₃ : Cardinal.{w}}
    {hκ₁ : ℵ₀ ≤ κ₁} {hκ₂ : ℵ₀ ≤ κ₂} {hκ₃ : ℵ₀ ≤ κ₃}
    {hκ₁₂ : Cardinal.lift.{v} κ₁ = Cardinal.lift.{u} κ₂}
    {hκ₂₃ : Cardinal.lift.{w} κ₂ = Cardinal.lift.{v} κ₃}
    {hκ₁₃ : Cardinal.lift.{w} κ₁ = Cardinal.lift.{u} κ₃}
    (f₁ : H ≃* K) (f₂ : K ≃* L) :
    (leCardSubsemigroupCongr hκ₁ hκ₂ hκ₁₂ f₁).trans
        (leCardSubsemigroupCongr hκ₂ hκ₃ hκ₂₃ f₂) =
      leCardSubsemigroupCongr hκ₁ hκ₃ hκ₁₃ (f₁.trans f₂) := by
  exact MulEquiv.ext fun X ↦
    Subtype.ext (DFunLike.congr_fun (powerSemigroupCongr_trans f₁ f₂) (X : PowerSemigroup H)).symm

/-- Same-universe specialization of `leCardSubsemigroupCongr`: restriction of
`powerSemigroupCongr f` to $\mathcal{P}_{\le\kappa}(H) \simeq^* \mathcal{P}_{\le\kappa}(K)$. -/
@[to_additive leCardAddSubsemigroupCongr'
/-- Same-universe specialization of `leCardAddSubsemigroupCongr`: restriction of
`addPowerSemigroupCongr f` to
$\mathcal{P}_{\le\kappa}(H) \simeq^+ \mathcal{P}_{\le\kappa}(K)$. -/]
def leCardSubsemigroupCongr' {H K : Type u} [Mul H] [Mul K]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (f : H ≃* K) :
    leCardSubsemigroup (S := H) κ hκ ≃* leCardSubsemigroup (S := K) κ hκ :=
  leCardSubsemigroupCongr hκ hκ rfl f

/-- Definitional unfolding of `leCardSubsemigroupCongr'`. -/
@[to_additive leCardAddSubsemigroupCongr'_def
/-- Definitional unfolding of `leCardAddSubsemigroupCongr'`. -/]
lemma leCardSubsemigroupCongr'_def {H K : Type u} [Mul H] [Mul K]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (f : H ≃* K) :
    leCardSubsemigroupCongr' hκ f = leCardSubsemigroupCongr hκ hκ rfl f := by
  rfl

/-- Coercing `leCardSubsemigroupCongr' hκ f X` to `PowerSemigroup K` equals
`powerSemigroupCongr f (X : PowerSemigroup H)`. -/
@[to_additive (attr := simp, grind =) coe_leCardAddSubsemigroupCongr'_apply
/-- Coercing `leCardAddSubsemigroupCongr' hκ f X` to `AddPowerSemigroup K` equals
`addPowerSemigroupCongr f (X : AddPowerSemigroup H)`. -/]
lemma coe_leCardSubsemigroupCongr'_apply {H K : Type u} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {hκ : ℵ₀ ≤ κ} (f : H ≃* K)
    (X : leCardSubsemigroup (S := H) κ hκ) :
    (leCardSubsemigroupCongr' hκ f X : PowerSemigroup K) =
      powerSemigroupCongr f (X : PowerSemigroup H) := by
  rfl

/-- `leCardSubsemigroupCongr'` sends the identity multiplicative isomorphism on $H$ to the
identity multiplicative isomorphism on $\mathcal{P}_{\le\kappa}(H)$. -/
@[to_additive (attr := simp, grind =) leCardAddSubsemigroupCongr'_refl
/-- `leCardAddSubsemigroupCongr'` sends the identity additive isomorphism on $H$ to the identity
additive isomorphism on $\mathcal{P}_{\le\kappa}(H)$. -/]
lemma leCardSubsemigroupCongr'_refl {H : Type u} [Mul H] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    leCardSubsemigroupCongr' hκ (MulEquiv.refl H) =
      MulEquiv.refl (leCardSubsemigroup (S := H) κ hκ) := by
  exact leCardSubsemigroupCongr_refl hκ

/-- The inverse of `leCardSubsemigroupCongr' hκ f` is `leCardSubsemigroupCongr' hκ f.symm`. -/
@[to_additive (attr := simp, grind =) leCardAddSubsemigroupCongr'_symm
/-- The inverse of `leCardAddSubsemigroupCongr' hκ f` is
`leCardAddSubsemigroupCongr' hκ f.symm`. -/]
lemma leCardSubsemigroupCongr'_symm {H K : Type u} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {hκ : ℵ₀ ≤ κ} (f : H ≃* K) :
    (leCardSubsemigroupCongr' hκ f).symm = leCardSubsemigroupCongr' hκ f.symm := by
  rfl

/-- Coercing `(leCardSubsemigroupCongr' hκ f).symm Y` to `PowerSemigroup H` equals
`powerSemigroupCongr f.symm (Y : PowerSemigroup K)`. -/
@[to_additive coe_leCardAddSubsemigroupCongr'_symm_apply
/-- Coercing `(leCardAddSubsemigroupCongr' hκ f).symm Y` to `AddPowerSemigroup H` equals
`addPowerSemigroupCongr f.symm (Y : AddPowerSemigroup K)`. -/]
lemma coe_leCardSubsemigroupCongr'_symm_apply {H K : Type u} [Mul H] [Mul K]
    {κ : Cardinal.{u}} {hκ : ℵ₀ ≤ κ} (f : H ≃* K)
    (Y : leCardSubsemigroup (S := K) κ hκ) :
    ((leCardSubsemigroupCongr' hκ f).symm Y : PowerSemigroup H) =
      powerSemigroupCongr f.symm (Y : PowerSemigroup K) := by
  rfl

/-- `leCardSubsemigroupCongr'` preserves composition of multiplicative isomorphisms. -/
@[to_additive (attr := simp, grind =) leCardAddSubsemigroupCongr'_trans
/-- `leCardAddSubsemigroupCongr'` preserves composition of additive isomorphisms. -/]
lemma leCardSubsemigroupCongr'_trans {H K L : Type u} [Mul H] [Mul K] [Mul L]
    {κ : Cardinal.{u}} {hκ : ℵ₀ ≤ κ} (f₁ : H ≃* K) (f₂ : K ≃* L) :
    leCardSubsemigroupCongr' hκ (f₁.trans f₂) =
      (leCardSubsemigroupCongr' hκ f₁).trans (leCardSubsemigroupCongr' hκ f₂) := by
  exact (leCardSubsemigroupCongr_trans f₁ f₂).symm

end CardinalRestrictions

end Papers.arxiv_2402_11475
