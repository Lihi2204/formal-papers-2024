module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Rajan, S. Sheena, C. S. Preenu,
   "Semiring arising as Lattice of Groupsemirings", arXiv:2402.10103,
   https://arxiv.org/abs/2402.10103. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10103.GroupSemiringLattice
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Strong Distributive Lattice Construction, Final Structure Theorem, and Sharpness Witness

External construction of strong distributive lattices of group semirings from a single family of
downward connecting isomorphisms, bidirectional equivalence with internal strong decompositions,
the final structure theorem characterizing multiplicative idempotents, Clifford semigroup
structure, and additive left normal band structure, a concrete 3-element counterexample showing
strongness is necessary for the additive left normal band conclusion, and a twisted non-abelian
24-element witness over `Bool × Bool` with fiber `Equiv.Perm (Fin 3)` under standard Lean axioms.

## Main declarations

- `IsoLatticeBundle`, `IsoLatticeBundle.psi`, `IsoLatticeBundle.fiberRingEquiv`,
  `IsoLatticeBundle.compatibility`, `IsoLatticeBundle.ofGroupEquiv`, `IsoLatticeBundle.const`.
- `StrongDistributiveLattice`, `instSemigroupStrongDistributiveLattice`,
  `instAddSemigroupStrongDistributiveLattice`, `instDistribStrongDistributiveLattice`,
  `instSemigroupSemiringStrongDistributiveLattice`, `StrongDistributiveLattice.of`,
  `StrongDistributiveLattice.fiberSubsemiring`,
  `StrongDistributiveLattice.fiberRingEquivSubsemiring`,
  `StrongDistributiveLattice.strongStructure`,
  `StrongDistributiveLatticeOfGroupSemirings.toIsoLatticeBundle`,
  `StrongDistributiveLatticeOfGroupSemirings.ringEquivStrongDistributiveLattice`.
- `IsLeftNormalBand`, `isLeftNormalBand_iff_isLeftRegularBand_and_isNormalBand`,
  `IsAddLeftNormalBand`, `isAddLeftNormalBand_iff_multiplicative`, `mulIdempotents`.
- `IsDistributiveLatticeOfGroupSemirings.mulIdempotents_eq_range_fiberId`,
  `IsDistributiveLatticeOfGroupSemirings.idempotentSubsemiring`,
  `IsDistributiveLatticeOfGroupSemirings.idempotentDistribLattice`,
  `IsDistributiveLatticeOfGroupSemirings.idempotentOrderIso`,
  `IsDistributiveLatticeOfGroupSemirings.toInverseSemigroup`,
  `IsDistributiveLatticeOfGroupSemirings.isCliffordSemigroup_multiplicative`.
- `StrongDistributiveLatticeOfGroupSemirings.structure_theorem`,
  `IsStrongDistributiveLatticeOfGroupSemirings.structure_theorem`,
  `StrongDistributiveLattice.structure_theorem`.
- `NonStrongGroupSemiringCounterexample`, `nonStrongFiber`,
  `isDistributiveLatticeOfGroupSemirings_nonStrongFiber`,
  `not_isAddLeftNormalBand_nonStrong`, `not_isNormalBand_multiplicative_nonStrong`,
  `not_isStrongDistributiveLatticeOfGroupSemirings_nonStrongFiber`.
- `s3SwapConj`, `s3TwistedGroupEquiv`, `s3TwistedBundle`, `S3TwistedSemiring`,
  `s3TwistedSemiring_nonvacuity`.

## Source correspondence

- `main.tex`:
  - Section 3.1 construction (`\label{sdl}`, `\label{compatibility}`, lines 317–382):
    `IsoLatticeBundle`, `IsoLatticeBundle.compatibility`, `StrongDistributiveLattice`,
    `instSemigroupSemiringStrongDistributiveLattice`, `StrongDistributiveLattice.of`,
    `StrongDistributiveLattice.strongStructure`,
    `StrongDistributiveLatticeOfGroupSemirings.ringEquivStrongDistributiveLattice`.
  - Final structure theorem (lines 385–400):
    `IsDistributiveLatticeOfGroupSemirings.mulIdempotents_eq_range_fiberId` (part (i)),
    `IsDistributiveLatticeOfGroupSemirings.idempotentSubsemiring` and
    `IsDistributiveLatticeOfGroupSemirings.idempotentOrderIso` (part (ii)),
    `IsDistributiveLatticeOfGroupSemirings.isCliffordSemigroup_multiplicative` (part (iii)),
    `IsAddLeftNormalBand` and `StrongDistributiveLatticeOfGroupSemirings.structure_theorem`
    (parts (i)–(iv)).
-/

@[expose] public section

namespace Papers.arxiv_2402_10103

/-! ### 1. External Isomorphism Bundles and Strong Distributive Lattice Construction -/

section ExternalConstruction

/-- External isomorphism bundle over a distributive lattice `D` with fiber constant-free semirings
`G α` and downward semiring isomorphisms `φ_{α,β} : G_α ≃+* G_β` (`β ≤ α`) satisfying identity
and composition compatibility. -/
structure IsoLatticeBundle (D : Type*) [DistribLattice D] (G : D → Type*)
    [∀ α, SemigroupSemiring (G α)] where
  /-- Downward connecting semiring isomorphism `φ_{α,β} : G_α ≃+* G_β` for `β ≤ α`. -/
  phi : ∀ ⦃α β : D⦄, β ≤ α → G α ≃+* G β
  /-- Identity axiom: `φ_{α,α} = id` on `G_α`. -/
  phi_refl : ∀ (α : D) (x : G α), phi le_rfl x = x
  /-- Functoriality axiom: `φ_{β,γ}(φ_{α,β}(x)) = φ_{α,γ}(x)` for `γ ≤ β ≤ α`. -/
  phi_comp : ∀ ⦃α β γ : D⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : G α),
    phi h₂ (phi h₁ x) = phi (h₂.trans h₁) x

attribute [simp, grind =] IsoLatticeBundle.phi_refl

namespace IsoLatticeBundle
section BasicAPI
variable {D : Type*} [DistribLattice D] {G : D → Type*} [∀ α, SemigroupSemiring (G α)]

/-- Upward connecting isomorphism `ψ_{β,α} : G_β ≃+* G_α` defined as `φ_{α,β}⁻¹` for `β ≤ α`. -/
def psi (B : IsoLatticeBundle D G) {α β : D} (h : β ≤ α) : G β ≃+* G α := (B.phi h).symm
lemma psi_def (B : IsoLatticeBundle D G) {α β : D} (h : β ≤ α) :
    B.psi h = (B.phi h).symm := rfl
@[simp, grind =] theorem psi_phi_cancel (B : IsoLatticeBundle D G) {α β : D} (h : β ≤ α)
    (x : G α) : B.psi h (B.phi h x) = x := (B.phi h).symm_apply_apply x
@[simp, grind =] theorem phi_psi_cancel (B : IsoLatticeBundle D G) {α β : D} (h : β ≤ α)
    (y : G β) : B.phi h (B.psi h y) = y := (B.phi h).apply_symm_apply y
@[simp, grind =] theorem psi_refl (B : IsoLatticeBundle D G) (α : D) (x : G α) :
    B.psi le_rfl x = x := (B.phi (le_rfl : α ≤ α)).symm_apply_eq.mpr (B.phi_refl α x).symm

/-- Functoriality for upward maps: `ψ_{β,α}(ψ_{γ,β}(x)) = ψ_{γ,α}(x)` for `γ ≤ β ≤ α`. -/
theorem psi_comp (B : IsoLatticeBundle D G) {α β γ : D} (h₁ : γ ≤ β) (h₂ : β ≤ α) (x : G γ) :
    B.psi h₂ (B.psi h₁ x) = B.psi (h₁.trans h₂) x := by
  apply (B.phi (h₁.trans h₂)).injective
  rw [← B.phi_comp h₂ h₁, B.phi_psi_cancel, B.phi_psi_cancel, B.phi_psi_cancel]

/-- Mutual isomorphism between any two fibers `G_α` and `G_β` via `G_{α ⊔ β}`. -/
def fiberRingEquiv (B : IsoLatticeBundle D G) (α β : D) : G α ≃+* G β :=
  (B.psi (le_sup_left : α ≤ α ⊔ β)).trans (B.phi (le_sup_right : β ≤ α ⊔ β))

/-- Every pair of fibers in an `IsoLatticeBundle` is isomorphic. -/
theorem nonempty_fiberRingEquiv (B : IsoLatticeBundle D G) (α β : D) : Nonempty (G α ≃+* G β) :=
  ⟨B.fiberRingEquiv α β⟩

/-- Compatibility law for `IsoLatticeBundle`: for `α ⊔ β ≤ δ` and `γ ≤ α ⊓ β`,
`ψ_{γ,β}(φ_{α,γ}(x)) = φ_{δ,β}(ψ_{α,δ}(x))`. -/
theorem compatibility (B : IsoLatticeBundle D G) {α β γ δ : D} (hδ : α ⊔ β ≤ δ)
    (hγ : γ ≤ α ⊓ β) (x : G α) :
    B.psi (hγ.trans inf_le_right) (B.phi (hγ.trans inf_le_left) x) =
      B.phi (le_sup_right.trans hδ) (B.psi (le_sup_left.trans hδ) x) := by
  have h1 : B.phi (hγ.trans inf_le_right)
      (B.phi (le_sup_right.trans hδ) (B.psi (le_sup_left.trans hδ) x)) =
      B.phi (hγ.trans inf_le_left) x := by
    rw [B.phi_comp (le_sup_right.trans hδ) (hγ.trans inf_le_right),
      ← B.phi_comp (le_sup_left.trans hδ) (hγ.trans inf_le_left), B.phi_psi_cancel]
  rw [← h1, B.psi_phi_cancel]

/-- Forgetful conversion from `IsoLatticeBundle` to `Semigroup.StrongSemilatticeBundle`. -/
def toStrongSemilatticeBundle (B : IsoLatticeBundle D G) :
    Semigroup.StrongSemilatticeBundle D G where
  map _ _ h := (B.phi h).toMulHom
  map_refl := B.phi_refl
  map_comp _ _ _ h₁ h₂ x := B.phi_comp h₁ h₂ x
end BasicAPI

/-- Construct an `IsoLatticeBundle` of `GroupSemiring`s from a functorial family of group
isomorphisms `φ_{α,β} : H_α ≃* H_β` (`β ≤ α`). -/
def ofGroupEquiv {D : Type*} [DistribLattice D] {H : D → Type*} [∀ α, Group (H α)]
    (φ : ∀ ⦃α β : D⦄, β ≤ α → H α ≃* H β)
    (h_refl : ∀ (α : D) (x : H α), φ le_rfl x = x)
    (h_comp : ∀ ⦃α β γ : D⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : H α),
      φ h₂ (φ h₁ x) = φ (h₂.trans h₁) x) :
    IsoLatticeBundle D (fun α ↦ GroupSemiring (H α)) where
  phi _ _ h := GroupSemiring.mulEquivEquivRingEquiv (φ h)
  phi_refl α x := GroupSemiring.ext (h_refl α x.val)
  phi_comp _ _ _ h₁ h₂ x := GroupSemiring.ext (h_comp h₁ h₂ x.val)

@[simp, grind =] lemma ofGroupEquiv_phi_apply {D : Type*} [DistribLattice D] {H : D → Type*}
    [∀ α, Group (H α)] (φ : ∀ ⦃α β : D⦄, β ≤ α → H α ≃* H β)
    (h_refl : ∀ (α : D) (x : H α), φ le_rfl x = x)
    (h_comp : ∀ ⦃α β γ : D⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : H α),
      φ h₂ (φ h₁ x) = φ (h₂.trans h₁) x)
    {α β : D} (h : β ≤ α) (x : GroupSemiring (H α)) :
    (ofGroupEquiv φ h_refl h_comp).phi h x = ⟨φ h x.val⟩ := rfl
@[simp, grind =] lemma ofGroupEquiv_psi_apply {D : Type*} [DistribLattice D] {H : D → Type*}
    [∀ α, Group (H α)] (φ : ∀ ⦃α β : D⦄, β ≤ α → H α ≃* H β)
    (h_refl : ∀ (α : D) (x : H α), φ le_rfl x = x)
    (h_comp : ∀ ⦃α β γ : D⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : H α),
      φ h₂ (φ h₁ x) = φ (h₂.trans h₁) x)
    {α β : D} (h : β ≤ α) (y : GroupSemiring (H β)) :
    (ofGroupEquiv φ h_refl h_comp).psi h y = ⟨(φ h).symm y.val⟩ := rfl

/-- Constant `IsoLatticeBundle` over `D` with every fiber equal to `G₀` and identity maps. -/
def const (D G₀ : Type*) [DistribLattice D] [SemigroupSemiring G₀] :
    IsoLatticeBundle D (fun _ ↦ G₀) where
  phi _ _ _ := RingEquiv.refl G₀; phi_refl _ _ := rfl; phi_comp _ _ _ _ _ _ := rfl

@[simp, grind =] lemma const_phi_apply {D G₀ : Type*} [DistribLattice D] [SemigroupSemiring G₀]
    {α β : D} (h : β ≤ α) (x : G₀) : (const D G₀).phi h x = x := rfl
@[simp, grind =] lemma const_psi_apply {D G₀ : Type*} [DistribLattice D] [SemigroupSemiring G₀]
    {α β : D} (h : β ≤ α) (y : G₀) : (const D G₀).psi h y = y := rfl
end IsoLatticeBundle

/-- Total semiring `⋃_{α ∈ D} G_α` constructed from an `IsoLatticeBundle D G`. -/
@[ext] structure StrongDistributiveLattice {D : Type*} [DistribLattice D] {G : D → Type*}
    [∀ α, SemigroupSemiring (G α)] (B : IsoLatticeBundle D G) where
  /-- The distributive lattice index `α ∈ D`. -/
  idx : D
  /-- The fiber element in `G α`. -/
  val : G idx

namespace StrongDistributiveLattice
section BasicOps
variable {D : Type*} [DistribLattice D] {G : D → Type*} [∀ α, SemigroupSemiring (G α)]
variable {B : IsoLatticeBundle D G}

/-- Nonemptiness of `StrongDistributiveLattice B` when `D` and every fiber are nonempty. -/
instance instNonempty [Nonempty D] [∀ α, Nonempty (G α)] :
    Nonempty (StrongDistributiveLattice B) :=
  let α : D := Classical.arbitrary D; ⟨⟨α, Classical.arbitrary (G α)⟩⟩

/-- Nontriviality of `StrongDistributiveLattice B` when `D` is nontrivial and fibers are
nonempty. -/
instance instNontrivial [Nontrivial D] [∀ α, Nonempty (G α)] :
    Nontrivial (StrongDistributiveLattice B) :=
  let ⟨α, β, hab⟩ := exists_pair_ne D
  ⟨⟨⟨α, Classical.arbitrary (G α)⟩, ⟨β, Classical.arbitrary (G β)⟩, fun h ↦ hab (congrArg idx h)⟩⟩

omit [DistribLattice D] in
private lemma mul_heq {α β : D} (h : α = β) {a₁ a₂ : G α} {b₁ b₂ : G β}
    (h₁ : HEq a₁ b₁) (h₂ : HEq a₂ b₂) : HEq (a₁ * a₂) (b₁ * b₂) := by
  subst h; cases h₁; cases h₂; rfl
private lemma phi_heq {α β γ : D} (h₁ : β ≤ α) (h₂ : γ ≤ α) (h : β = γ) (x : G α) :
    HEq (B.phi h₁ x) (B.phi h₂ x) := by subst h; rfl
private lemma psi_heq {α β γ : D} (h₁ : α ≤ β) (h₂ : α ≤ γ) (h : β = γ) (x : G α) :
    HEq (B.psi h₁ x) (B.psi h₂ x) := by subst h; rfl

/-- Elements of `StrongDistributiveLattice B` in the same fiber are equal iff their fiber
values coincide. -/
theorem mk_inj_iff {α : D} {a b : G α} :
    (⟨α, a⟩ : StrongDistributiveLattice B) = ⟨α, b⟩ ↔ a = b :=
  ⟨fun h ↦ by injection h, fun h ↦ congrArg (mk α) h⟩

/-- Multiplication on `StrongDistributiveLattice B` via `φ_{α, α ⊓ β}(x) * φ_{β, α ⊓ β}(y)`. -/
instance instMul : Mul (StrongDistributiveLattice B) :=
  ⟨fun x y ↦ ⟨x.idx ⊓ y.idx, B.phi inf_le_left x.val * B.phi inf_le_right y.val⟩⟩
@[simp, grind =] lemma mul_idx (x y : StrongDistributiveLattice B) :
    (x * y).idx = x.idx ⊓ y.idx := rfl
@[simp, grind =] lemma mul_val (x y : StrongDistributiveLattice B) :
    (x * y).val = B.phi inf_le_left x.val * B.phi inf_le_right y.val := rfl

/-- Multiplication in `StrongDistributiveLattice B` when `β ≤ α`. -/
theorem mul_of_le {α β : D} (h : β ≤ α) (a : G α) (b : G β) :
    (⟨α, a⟩ : StrongDistributiveLattice B) * ⟨β, b⟩ = ⟨β, B.phi h a * b⟩ := by
  have hidx : α ⊓ β = β := inf_eq_right.mpr h
  refine StrongDistributiveLattice.ext hidx ?_
  have hb : HEq (B.phi (inf_le_right (a := α) (b := β)) b) b := by
    simpa only [B.phi_refl] using phi_heq (B := B) (inf_le_right (a := α) (b := β)) le_rfl hidx b
  exact mul_heq hidx (phi_heq (inf_le_left (a := α) (b := β)) h hidx a) hb

/-- Multiplication in `StrongDistributiveLattice B` when `α ≤ β`. -/
theorem mul_of_ge {α β : D} (h : α ≤ β) (a : G α) (b : G β) :
    (⟨α, a⟩ : StrongDistributiveLattice B) * ⟨β, b⟩ = ⟨α, a * B.phi h b⟩ := by
  have hidx : α ⊓ β = α := inf_eq_left.mpr h
  refine StrongDistributiveLattice.ext hidx ?_
  have ha : HEq (B.phi (inf_le_left (a := α) (b := β)) a) a := by
    simpa only [B.phi_refl] using phi_heq (B := B) (inf_le_left (a := α) (b := β)) le_rfl hidx a
  exact mul_heq hidx ha (phi_heq (inf_le_right (a := α) (b := β)) h hidx b)

/-- Multiplication within the same fiber coincides with fiber multiplication. -/
@[simp, grind =] theorem mk_mul_mk {α : D} (a b : G α) :
    (⟨α, a⟩ : StrongDistributiveLattice B) * ⟨α, b⟩ = ⟨α, a * b⟩ := by
  simpa only [B.phi_refl] using mul_of_le (B := B) le_rfl a b

/-- Addition on `StrongDistributiveLattice B` via `ψ_{α, α ⊔ β}(x)`. -/
instance instAdd : Add (StrongDistributiveLattice B) :=
  ⟨fun x y ↦ ⟨x.idx ⊔ y.idx, B.psi le_sup_left x.val⟩⟩
@[simp, grind =] lemma add_idx (x y : StrongDistributiveLattice B) :
    (x + y).idx = x.idx ⊔ y.idx := rfl
@[simp, grind =] lemma add_val (x y : StrongDistributiveLattice B) :
    (x + y).val = B.psi le_sup_left x.val := rfl

/-- Addition in `StrongDistributiveLattice B` when `β ≤ α`. -/
theorem add_of_le {α β : D} (h : β ≤ α) (a : G α) (b : G β) :
    (⟨α, a⟩ : StrongDistributiveLattice B) + ⟨β, b⟩ = ⟨α, a⟩ := by
  have hidx : α ⊔ β = α := sup_eq_left.mpr h
  refine StrongDistributiveLattice.ext hidx ?_
  change HEq (B.psi (le_sup_left : α ≤ α ⊔ β) a) a
  simpa only [B.psi_refl] using psi_heq (B := B) (le_sup_left (a := α) (b := β)) le_rfl hidx a

/-- Addition in `StrongDistributiveLattice B` when `α ≤ β`. -/
theorem add_of_ge {α β : D} (h : α ≤ β) (a : G α) (b : G β) :
    (⟨α, a⟩ : StrongDistributiveLattice B) + ⟨β, b⟩ = ⟨β, B.psi h a⟩ := by
  have hidx : α ⊔ β = β := sup_eq_right.mpr h
  exact StrongDistributiveLattice.ext hidx (psi_heq (le_sup_left (a := α) (b := β)) h hidx a)

/-- Addition within the same fiber is left-zero: `⟨α, a⟩ + ⟨α, b⟩ = ⟨α, a⟩`. -/
@[simp, grind =] theorem mk_add_mk {α : D} (a b : G α) :
    (⟨α, a⟩ : StrongDistributiveLattice B) + ⟨α, b⟩ = ⟨α, a⟩ := add_of_le le_rfl a b

/-- When every fiber is a group semiring, addition matches `ψ_{α, α ⊔ β}(x) + ψ_{β, α ⊔ β}(y)`. -/
theorem mk_add_mk_eq_psi_add_psi (hG : ∀ α, IsGroupSemiring (G α)) {α β : D}
    (x : G α) (y : G β) :
    (⟨α, x⟩ : StrongDistributiveLattice B) + ⟨β, y⟩ =
      ⟨α ⊔ β, B.psi le_sup_left x + B.psi le_sup_right y⟩ := by
  rw [(hG (α ⊔ β)).add_eq_left (B.psi le_sup_left x) (B.psi le_sup_right y)]; rfl
end BasicOps
end StrongDistributiveLattice

section SemiringStructure
variable {D : Type*} [DistribLattice D] {G : D → Type*} [∀ α, SemigroupSemiring (G α)]
variable {B : IsoLatticeBundle D G}

/-- Multiplicative semigroup instance on `StrongDistributiveLattice B`. -/
instance instSemigroupStrongDistributiveLattice : Semigroup (StrongDistributiveLattice B) where
  mul_assoc x y z := by
    have hidx : (x.idx ⊓ y.idx) ⊓ z.idx = x.idx ⊓ (y.idx ⊓ z.idx) := inf_assoc _ _ _
    refine StrongDistributiveLattice.ext hidx ?_
    simp only [StrongDistributiveLattice.mul_val, map_mul, B.phi_comp, mul_assoc]
    exact StrongDistributiveLattice.mul_heq hidx (StrongDistributiveLattice.phi_heq _ _ hidx x.val)
      (StrongDistributiveLattice.mul_heq hidx (StrongDistributiveLattice.phi_heq _ _ hidx y.val)
        (StrongDistributiveLattice.phi_heq _ _ hidx z.val))

/-- Additive semigroup instance on `StrongDistributiveLattice B`. -/
instance instAddSemigroupStrongDistributiveLattice :
    AddSemigroup (StrongDistributiveLattice B) where
  add_assoc x y z := by
    have hidx : (x.idx ⊔ y.idx) ⊔ z.idx = x.idx ⊔ (y.idx ⊔ z.idx) := sup_assoc _ _ _
    refine StrongDistributiveLattice.ext hidx ?_
    simp only [StrongDistributiveLattice.add_val, B.psi_comp]
    exact StrongDistributiveLattice.psi_heq _ _ hidx x.val

/-- Left and right distributivity on `StrongDistributiveLattice B` via
`IsoLatticeBundle.compatibility`. -/
instance instDistribStrongDistributiveLattice : Distrib (StrongDistributiveLattice B) where
  left_distrib x y z := by
    rcases x with ⟨α, a⟩; rcases y with ⟨β, b⟩; rcases z with ⟨σ, c⟩
    have hidx : α ⊓ (β ⊔ σ) = (α ⊓ β) ⊔ (α ⊓ σ) := inf_sup_left α β σ
    refine StrongDistributiveLattice.ext hidx ?_
    change HEq (B.phi (inf_le_left : α ⊓ (β ⊔ σ) ≤ α) a *
        B.phi (inf_le_right : α ⊓ (β ⊔ σ) ≤ β ⊔ σ) (B.psi (le_sup_left : β ≤ β ⊔ σ) b))
      (B.psi (le_sup_left : α ⊓ β ≤ (α ⊓ β) ⊔ (α ⊓ σ))
        (B.phi (inf_le_left : α ⊓ β ≤ α) a * B.phi (inf_le_right : α ⊓ β ≤ β) b))
    rw [map_mul (B.psi (le_sup_left : α ⊓ β ≤ (α ⊓ β) ⊔ (α ⊓ σ)))]
    let γ : D := (α ⊓ β) ⊔ (α ⊓ σ)
    have hγα : γ ≤ α := sup_le inf_le_left inf_le_left
    have hγβσ : γ ≤ β ⊔ σ :=
      sup_le (inf_le_right.trans le_sup_left) (inf_le_right.trans le_sup_right)
    have hf1 : B.phi hγα a =
        B.psi (le_sup_left : α ⊓ β ≤ γ) (B.phi (inf_le_left : α ⊓ β ≤ α) a) := by
      have hc := B.phi_comp hγα (le_sup_left : α ⊓ β ≤ γ) a; rw [← hc, B.psi_phi_cancel]
    have hf2 : B.phi hγβσ (B.psi (le_sup_left : β ≤ β ⊔ σ) b) =
        B.psi (le_sup_left : α ⊓ β ≤ γ) (B.phi (inf_le_right : α ⊓ β ≤ β) b) :=
      (B.compatibility (α := β) (β := γ) (γ := α ⊓ β) (δ := β ⊔ σ)
        (sup_le le_sup_left hγβσ) (le_inf inf_le_right le_sup_left) b).symm
    exact StrongDistributiveLattice.mul_heq hidx
      ((StrongDistributiveLattice.phi_heq _ hγα hidx a).trans (heq_of_eq hf1))
      ((StrongDistributiveLattice.phi_heq _ hγβσ hidx _).trans (heq_of_eq hf2))
  right_distrib x y z := by
    rcases x with ⟨α, a⟩; rcases y with ⟨β, b⟩; rcases z with ⟨σ, c⟩
    have hidx : (α ⊔ β) ⊓ σ = (α ⊓ σ) ⊔ (β ⊓ σ) := inf_sup_right α β σ
    refine StrongDistributiveLattice.ext hidx ?_
    change HEq (B.phi (inf_le_left : (α ⊔ β) ⊓ σ ≤ α ⊔ β) (B.psi (le_sup_left : α ≤ α ⊔ β) a) *
        B.phi (inf_le_right : (α ⊔ β) ⊓ σ ≤ σ) c)
      (B.psi (le_sup_left : α ⊓ σ ≤ (α ⊓ σ) ⊔ (β ⊓ σ))
        (B.phi (inf_le_left : α ⊓ σ ≤ α) a * B.phi (inf_le_right : α ⊓ σ ≤ σ) c))
    rw [map_mul (B.psi (le_sup_left : α ⊓ σ ≤ (α ⊓ σ) ⊔ (β ⊓ σ)))]
    let γ : D := (α ⊓ σ) ⊔ (β ⊓ σ)
    have hγαβ : γ ≤ α ⊔ β :=
      sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right)
    have hγσ : γ ≤ σ := sup_le inf_le_right inf_le_right
    have hf1 : B.phi hγαβ (B.psi (le_sup_left : α ≤ α ⊔ β) a) =
        B.psi (le_sup_left : α ⊓ σ ≤ γ) (B.phi (inf_le_left : α ⊓ σ ≤ α) a) :=
      (B.compatibility (α := α) (β := γ) (γ := α ⊓ σ) (δ := α ⊔ β)
        (sup_le le_sup_left hγαβ) (le_inf inf_le_left le_sup_left) a).symm
    have hf2 : B.phi hγσ c =
        B.psi (le_sup_left : α ⊓ σ ≤ γ) (B.phi (inf_le_right : α ⊓ σ ≤ σ) c) := by
      have hc := B.phi_comp hγσ (le_sup_left : α ⊓ σ ≤ γ) c; rw [← hc, B.psi_phi_cancel]
    exact StrongDistributiveLattice.mul_heq hidx
      ((StrongDistributiveLattice.phi_heq _ hγαβ hidx _).trans (heq_of_eq hf1))
      ((StrongDistributiveLattice.phi_heq _ hγσ hidx c).trans (heq_of_eq hf2))

/-- Constant-free semiring instance on `StrongDistributiveLattice B`. This holds unconditionally for
any `IsoLatticeBundle D G`; when fibers satisfy `IsGroupSemiring`, each fiber embeds as a group
subsemiring. -/
instance instSemigroupSemiringStrongDistributiveLattice :
    SemigroupSemiring (StrongDistributiveLattice B) where
end SemiringStructure

namespace StrongDistributiveLattice
section FiberEmbeddings
variable {D : Type*} [DistribLattice D] {G : D → Type*} [∀ α, SemigroupSemiring (G α)]

/-- Canonical injective semiring embedding `G_α → StrongDistributiveLattice B` when `G_α` is
a group semiring. -/
def of (B : IsoLatticeBundle D G) (α : D) (hG : IsGroupSemiring (G α)) :
    SemiringHom (G α) (StrongDistributiveLattice B) where
  toFun x := ⟨α, x⟩
  map_mul' x y := (mk_mul_mk x y).symm
  map_add' x y := by rw [hG.add_eq_left x y, mk_add_mk]

@[simp, grind =] lemma of_apply (B : IsoLatticeBundle D G) (α : D) (hG : IsGroupSemiring (G α))
    (x : G α) : of B α hG x = ⟨α, x⟩ := rfl

/-- The canonical fiber embedding `StrongDistributiveLattice.of B α hG` is injective. -/
theorem of_injective (B : IsoLatticeBundle D G) (α : D) (hG : IsGroupSemiring (G α)) :
    Function.Injective (of B α hG) := fun _ _ h ↦ mk_inj_iff.mp h

/-- The `α`-fiber of `StrongDistributiveLattice B` as a `SubsemiringSet`. -/
def fiberSubsemiring (B : IsoLatticeBundle D G) (α : D) :
    SubsemiringSet (StrongDistributiveLattice B) where
  carrier := {x : StrongDistributiveLattice B | x.idx = α}
  mul_mem' {a b} ha hb := by change (a * b).idx = α; rw [mul_idx, ha, hb, inf_idem]
  add_mem' {a b} ha hb := by change (a + b).idx = α; rw [add_idx, ha, hb, sup_idem]

lemma fiberSubsemiring_def (B : IsoLatticeBundle D G) (α : D) :
    (fiberSubsemiring B α : Set (StrongDistributiveLattice B)) =
      {x : StrongDistributiveLattice B | x.idx = α} := rfl
@[simp, grind =] lemma mem_fiberSubsemiring_iff (B : IsoLatticeBundle D G) {α : D}
    {x : StrongDistributiveLattice B} : x ∈ fiberSubsemiring B α ↔ x.idx = α := Iff.rfl

/-- Canonical semiring isomorphism between `G_α` and `fiberSubsemiring B α` when `G_α` is a
group semiring. -/
def fiberRingEquivSubsemiring (B : IsoLatticeBundle D G) {α : D} (hG : IsGroupSemiring (G α)) :
    G α ≃+* fiberSubsemiring B α where
  toFun x := ⟨⟨α, x⟩, rfl⟩
  invFun p := p.2 ▸ p.1.val
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨β, b⟩, h⟩; cases h; rfl
  map_mul' x y := Subtype.ext (mk_mul_mk x y).symm
  map_add' x y := Subtype.ext <| by
    change (⟨α, x + y⟩ : StrongDistributiveLattice B) = ⟨α, x⟩ + ⟨α, y⟩
    rw [mk_add_mk, hG.add_eq_left x y]

@[simp, grind =] lemma fiberRingEquivSubsemiring_apply (B : IsoLatticeBundle D G) {α : D}
    (hG : IsGroupSemiring (G α)) (x : G α) :
    ((fiberRingEquivSubsemiring B hG x : fiberSubsemiring B α) :
      StrongDistributiveLattice B) = ⟨α, x⟩ := rfl
@[simp, grind =] lemma fiberRingEquivSubsemiring_symm_apply (B : IsoLatticeBundle D G) {α : D}
    (hG : IsGroupSemiring (G α)) (x : G α) :
    (fiberRingEquivSubsemiring B hG).symm ⟨⟨α, x⟩, rfl⟩ = x := rfl

/-- Each `fiberSubsemiring B α` is a group semiring whenever `G_α` is. -/
theorem isGroupSemiring_fiberSubsemiring (B : IsoLatticeBundle D G) {α : D}
    (hG : IsGroupSemiring (G α)) : IsGroupSemiring (fiberSubsemiring B α) := by
  let e := fiberRingEquivSubsemiring B hG
  refine ⟨⟨e hG.id, fun p ↦ ⟨?_, ?_⟩, fun p ↦ ⟨e (hG.inv (e.symm p)), ?_, ?_⟩⟩, fun p q ↦ ?_⟩
  · calc e hG.id * p = e hG.id * e (e.symm p) := congrArg (e hG.id * ·) (e.apply_symm_apply p).symm
      _ = e (hG.id * e.symm p) := (map_mul e _ _).symm
      _ = p := by rw [hG.id_mul, e.apply_symm_apply]
  · calc p * e hG.id = e (e.symm p) * e hG.id := congrArg (· * e hG.id) (e.apply_symm_apply p).symm
      _ = e (e.symm p * hG.id) := (map_mul e _ _).symm
      _ = p := by rw [hG.mul_id, e.apply_symm_apply]
  · calc p * e (hG.inv (e.symm p)) = e (e.symm p) * e (hG.inv (e.symm p)) :=
          congrArg (· * e (hG.inv (e.symm p))) (e.apply_symm_apply p).symm
      _ = e (e.symm p * hG.inv (e.symm p)) := (map_mul e _ _).symm
      _ = e hG.id := by rw [hG.mul_inv]
  · calc e (hG.inv (e.symm p)) * p = e (hG.inv (e.symm p)) * e (e.symm p) :=
          congrArg (e (hG.inv (e.symm p)) * ·) (e.apply_symm_apply p).symm
      _ = e (hG.inv (e.symm p) * e.symm p) := (map_mul e _ _).symm
      _ = e hG.id := by rw [hG.inv_mul]
  · rw [← e.apply_symm_apply p, ← e.apply_symm_apply q, ← map_add e, hG.add_eq_left]

/-- Every `StrongDistributiveLattice B` with group semiring fibers carries a canonical internal
`StrongDistributiveLatticeOfGroupSemirings` structure on `fiberSubsemiring B`. -/
def strongStructure (B : IsoLatticeBundle D G) (hG : ∀ α, IsGroupSemiring (G α)) :
    StrongDistributiveLatticeOfGroupSemirings (fiberSubsemiring B) where
  partition :=
    ⟨fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hne (ha.symm.trans hb),
     fun s ↦ ⟨s.idx, rfl⟩,
     fun _ _ _ _ ha hb ↦ by rw [mem_fiberSubsemiring_iff] at ha hb ⊢; rw [add_idx, ha, hb],
     fun _ _ _ _ ha hb ↦ by rw [mem_fiberSubsemiring_iff] at ha hb ⊢; rw [mul_idx, ha, hb]⟩
  phi α β h :=
    let cast : fiberSubsemiring B α → G β := fun x ↦ B.phi (h.trans x.2.ge) x.1.val
    { toFun := fun x ↦ ⟨⟨β, cast x⟩, rfl⟩
      map_mul' := fun ⟨⟨α₁, a⟩, ha⟩ ⟨⟨α₂, b⟩, hb⟩ ↦ by
        cases ha; cases hb
        have hxy : (⟨⟨α₁, a⟩, rfl⟩ : fiberSubsemiring B α₁) * ⟨⟨α₁, b⟩, rfl⟩ =
            ⟨⟨α₁, a * b⟩, rfl⟩ := Subtype.ext (mk_mul_mk a b)
        refine Subtype.ext ?_
        change (⟨β, cast (⟨⟨α₁, a⟩, rfl⟩ * ⟨⟨α₁, b⟩, rfl⟩)⟩ : StrongDistributiveLattice B) =
          ⟨β, B.phi h a⟩ * ⟨β, B.phi h b⟩
        rw [mk_mul_mk, congrArg cast hxy]
        exact StrongDistributiveLattice.ext rfl (heq_of_eq (map_mul (B.phi h) a b))
      map_add' := fun ⟨⟨α₁, a⟩, ha⟩ ⟨⟨α₂, b⟩, hb⟩ ↦ by
        cases ha; cases hb
        have hxy : (⟨⟨α₁, a⟩, rfl⟩ : fiberSubsemiring B α₁) + ⟨⟨α₁, b⟩, rfl⟩ =
            ⟨⟨α₁, a⟩, rfl⟩ := Subtype.ext (mk_add_mk a b)
        refine Subtype.ext ?_
        change (⟨β, cast (⟨⟨α₁, a⟩, rfl⟩ + ⟨⟨α₁, b⟩, rfl⟩)⟩ : StrongDistributiveLattice B) =
          ⟨β, B.phi h a⟩ + ⟨β, B.phi h b⟩
        rw [mk_add_mk, congrArg cast hxy] }
  psi α β h :=
    let cast : fiberSubsemiring B β → G α := fun y ↦ B.psi (y.2.le.trans h) y.1.val
    { toFun := fun y ↦ ⟨⟨α, cast y⟩, rfl⟩
      map_mul' := fun ⟨⟨β₁, a⟩, ha⟩ ⟨⟨β₂, b⟩, hb⟩ ↦ by
        cases ha; cases hb
        have hxy : (⟨⟨β₁, a⟩, rfl⟩ : fiberSubsemiring B β₁) * ⟨⟨β₁, b⟩, rfl⟩ =
            ⟨⟨β₁, a * b⟩, rfl⟩ := Subtype.ext (mk_mul_mk a b)
        refine Subtype.ext ?_
        change (⟨α, cast (⟨⟨β₁, a⟩, rfl⟩ * ⟨⟨β₁, b⟩, rfl⟩)⟩ : StrongDistributiveLattice B) =
          ⟨α, B.psi h a⟩ * ⟨α, B.psi h b⟩
        rw [mk_mul_mk, congrArg cast hxy]
        exact StrongDistributiveLattice.ext rfl (heq_of_eq (map_mul (B.psi h) a b))
      map_add' := fun ⟨⟨β₁, a⟩, ha⟩ ⟨⟨β₂, b⟩, hb⟩ ↦ by
        cases ha; cases hb
        have hxy : (⟨⟨β₁, a⟩, rfl⟩ : fiberSubsemiring B β₁) + ⟨⟨β₁, b⟩, rfl⟩ =
            ⟨⟨β₁, a⟩, rfl⟩ := Subtype.ext (mk_add_mk a b)
        refine Subtype.ext ?_
        change (⟨α, cast (⟨⟨β₁, a⟩, rfl⟩ + ⟨⟨β₁, b⟩, rfl⟩)⟩ : StrongDistributiveLattice B) =
          ⟨α, B.psi h a⟩ + ⟨α, B.psi h b⟩
        rw [mk_add_mk, congrArg cast hxy] }
  phi_refl α x := by
    rcases x with ⟨⟨_, a⟩, ha⟩; cases ha
    exact Subtype.ext <| StrongDistributiveLattice.ext rfl (heq_of_eq (B.phi_refl _ a))
  phi_comp α β γ h₁ h₂ x := by
    rcases x with ⟨⟨_, a⟩, ha⟩; cases ha
    exact Subtype.ext <| StrongDistributiveLattice.ext rfl (heq_of_eq (B.phi_comp h₁ h₂ a))
  psi_refl α x := by
    rcases x with ⟨⟨_, a⟩, ha⟩; cases ha
    exact Subtype.ext <| StrongDistributiveLattice.ext rfl (heq_of_eq (B.psi_refl _ a))
  psi_comp α β γ h₁ h₂ x := by
    rcases x with ⟨⟨_, a⟩, ha⟩; cases ha
    exact Subtype.ext <| StrongDistributiveLattice.ext rfl (heq_of_eq (B.psi_comp h₁ h₂ a))
  comm α β δ hδ x := by
    rcases x with ⟨⟨_, a⟩, ha⟩; cases ha
    exact Subtype.ext <| StrongDistributiveLattice.ext rfl
      (heq_of_eq (B.compatibility hδ (le_refl _) a))
  mul_eq := by
    rintro α β ⟨α', a⟩ ⟨β', b⟩ hx hy; cases hx; cases hy
    change (⟨α', a⟩ : StrongDistributiveLattice B) * ⟨β', b⟩ =
      ⟨α' ⊓ β', B.phi inf_le_left a⟩ * ⟨α' ⊓ β', B.phi inf_le_right b⟩
    rw [mk_mul_mk]; rfl
  add_eq := by
    rintro α β ⟨α', a⟩ ⟨β', b⟩ hx hy; cases hx; cases hy
    change (⟨α', a⟩ : StrongDistributiveLattice B) + ⟨β', b⟩ =
      ⟨α' ⊔ β', B.psi le_sup_left a⟩ + ⟨α' ⊔ β', B.psi le_sup_right b⟩
    rw [mk_add_mk]; rfl
  isGroupSemiring α := isGroupSemiring_fiberSubsemiring B (hG α)

/-- In `StrongDistributiveLattice.strongStructure B hG`, the `α`-fiber identity is `⟨α, e_α⟩`. -/
@[simp, grind =] theorem strongStructure_fiberId (B : IsoLatticeBundle D G)
    (hG : ∀ α, IsGroupSemiring (G α)) (α : D) :
    (strongStructure B hG).fiberId α = ⟨α, (hG α).id⟩ := by
  refine ((strongStructure B hG).toDistributiveLattice.fiberId_unique (α := α) rfl ?_).symm
  rintro ⟨β, b⟩ hb
  have hβα : β = α := (mem_fiberSubsemiring_iff B).mp hb
  subst hβα
  exact ⟨by rw [mk_mul_mk, (hG β).id_mul], by rw [mk_mul_mk, (hG β).mul_id]⟩

/-- The fiber partition of `StrongDistributiveLattice B` satisfies
`IsStrongDistributiveLatticeOfGroupSemirings` when all fibers are group semirings. -/
theorem isStrongDistributiveLatticeOfGroupSemirings_fiberSubsemiring (B : IsoLatticeBundle D G)
    (hG : ∀ α, IsGroupSemiring (G α)) :
    IsStrongDistributiveLatticeOfGroupSemirings (fiberSubsemiring B) :=
  isStrongDistributiveLatticeOfGroupSemirings_iff_nonempty.mpr ⟨strongStructure B hG⟩

end FiberEmbeddings
end StrongDistributiveLattice

namespace StrongDistributiveLatticeOfGroupSemirings
variable {S D : Type*} [SemigroupSemiring S] [DistribLattice D] {G : D → SubsemiringSet S}

/-- Extract the external `IsoLatticeBundle` from an internal
`StrongDistributiveLatticeOfGroupSemirings`. -/
def toIsoLatticeBundle (H : StrongDistributiveLatticeOfGroupSemirings G) :
    IsoLatticeBundle D (fun α ↦ G α) where
  phi _ _ h := H.phiRingEquiv h
  phi_refl α x := H.phi_refl α x
  phi_comp _ _ _ h₁ h₂ x := H.phi_comp h₁ h₂ x

@[simp, grind =] lemma toIsoLatticeBundle_phi (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) (x : G α) : H.toIsoLatticeBundle.phi h x = H.phi h x := rfl
@[simp, grind =] lemma toIsoLatticeBundle_psi (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) (y : G β) : H.toIsoLatticeBundle.psi h y = H.psi h y := rfl

private lemma strongDistributiveLattice_ext_sub
    (H : StrongDistributiveLatticeOfGroupSemirings G) {α β : D} {a : G α} {b : G β}
    (h : α = β) (hv : (a : S) = (b : S)) :
    (⟨α, a⟩ : StrongDistributiveLattice H.toIsoLatticeBundle) = ⟨β, b⟩ := by
  cases h; exact congrArg (StrongDistributiveLattice.mk α) (Subtype.ext hv)

/-- Converse structure equivalence: any internal strong distributive lattice of group semirings `S`
is isomorphic as a constant-free semiring (`≃+*`) to `StrongDistributiveLattice
H.toIsoLatticeBundle`. -/
noncomputable def ringEquivStrongDistributiveLattice
    (H : StrongDistributiveLatticeOfGroupSemirings G) :
    S ≃+* StrongDistributiveLattice H.toIsoLatticeBundle where
  toFun s := ⟨H.partition.idxOf s, ⟨s, H.partition.mem_idxOf s⟩⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨α, ⟨s, hs⟩⟩
    exact strongDistributiveLattice_ext_sub H (H.partition.idxOf_of_mem hs) rfl
  map_mul' a b := by
    exact strongDistributiveLattice_ext_sub H (H.partition.idxOf_mul a b)
      (H.mul_eq (H.partition.mem_idxOf a) (H.partition.mem_idxOf b))
  map_add' a b := by
    exact strongDistributiveLattice_ext_sub H (H.partition.idxOf_add a b)
      (H.add_eq_psi_left (H.partition.mem_idxOf a) (H.partition.mem_idxOf b))

@[simp, grind =] lemma ringEquivStrongDistributiveLattice_apply_idx
    (H : StrongDistributiveLatticeOfGroupSemirings G) (s : S) :
    (H.ringEquivStrongDistributiveLattice s).idx = H.partition.idxOf s := rfl
@[simp, grind =] lemma ringEquivStrongDistributiveLattice_apply_val
    (H : StrongDistributiveLatticeOfGroupSemirings G) (s : S) :
    ((H.ringEquivStrongDistributiveLattice s).val : S) = s := rfl
@[simp, grind =] lemma ringEquivStrongDistributiveLattice_symm_apply
    (H : StrongDistributiveLatticeOfGroupSemirings G)
    (p : StrongDistributiveLattice H.toIsoLatticeBundle) :
    H.ringEquivStrongDistributiveLattice.symm p = (p.val : S) := rfl

end StrongDistributiveLatticeOfGroupSemirings
end ExternalConstruction

/-! ### 2. Final Structure Theorem and Sharpness Counterexample -/

section FinalStructureTheorem

/-- A semigroup `B` is a *left normal band* if it is a band (`x * x = x`) satisfying the left
normality identity `a * b * c = a * c * b`. -/
def IsLeftNormalBand (B : Type*) [Semigroup B] : Prop :=
  Semigroup.IsBand B ∧ ∀ a b c : B, a * b * c = a * c * b

lemma isLeftNormalBand_def (B : Type*) [Semigroup B] :
    IsLeftNormalBand B = (Semigroup.IsBand B ∧ ∀ a b c : B, a * b * c = a * c * b) := rfl
@[simp, grind =] theorem isLeftNormalBand_iff {B : Type*} [Semigroup B] :
    IsLeftNormalBand B ↔ Semigroup.IsBand B ∧ ∀ a b c : B, a * b * c = a * c * b := Iff.rfl

/-- A semigroup is a left normal band if and only if it is simultaneously a left regular band
(`e * f * e = e * f`) and a normal band (`a * b * c * a = a * c * b * a`). -/
theorem isLeftNormalBand_iff_isLeftRegularBand_and_isNormalBand {B : Type*} [Semigroup B] :
    IsLeftNormalBand B ↔ Semigroup.IsLeftRegularBand B ∧ Semigroup.IsNormalBand B := by
  refine ⟨fun ⟨hB, hLN⟩ ↦ ⟨⟨hB, fun e f ↦ by rw [hLN e f e, hB e]⟩,
      ⟨hB, fun a b c ↦ by rw [hLN a b c]⟩⟩,
    fun ⟨hLRB, hNB⟩ ↦ ⟨hNB.isBand, fun a b c ↦ ?_⟩⟩
  calc a * b * c = a * (b * c) := mul_assoc a b c
    _ = a * (b * c) * a := (hLRB.2 a (b * c)).symm
    _ = a * b * c * a := by rw [← mul_assoc a b c]
    _ = a * c * b * a := hNB.mul_normal a b c
    _ = a * (c * b) * a := by rw [mul_assoc a c b]
    _ = a * (c * b) := hLRB.2 a (c * b)
    _ = a * c * b := (mul_assoc a c b).symm

/-- An additive semigroup `S` is an *additive left normal band* if every element is additively
idempotent (`a + a = a`) and addition satisfies `a + b + c = a + c + b`. -/
def IsAddLeftNormalBand (S : Type*) [AddSemigroup S] : Prop :=
  (∀ a : S, a + a = a) ∧ ∀ a b c : S, a + b + c = a + c + b

lemma isAddLeftNormalBand_def (S : Type*) [AddSemigroup S] :
    IsAddLeftNormalBand S = ((∀ a : S, a + a = a) ∧ ∀ a b c : S, a + b + c = a + c + b) := rfl
@[simp, grind =] theorem isAddLeftNormalBand_iff {S : Type*} [AddSemigroup S] :
    IsAddLeftNormalBand S ↔ (∀ a : S, a + a = a) ∧ ∀ a b c : S, a + b + c = a + c + b := Iff.rfl

/-- `IsAddLeftNormalBand S` holds if and only if `Multiplicative S` is a multiplicative left
normal band. -/
theorem isAddLeftNormalBand_iff_multiplicative {S : Type*} [AddSemigroup S] :
    IsAddLeftNormalBand S ↔ IsLeftNormalBand (Multiplicative S) :=
  ⟨fun ⟨hidem, hcomm⟩ ↦ ⟨fun x ↦ hidem (Multiplicative.toAdd x),
      fun a b c ↦ Multiplicative.toAdd.injective
        (hcomm (Multiplicative.toAdd a) (Multiplicative.toAdd b) (Multiplicative.toAdd c))⟩,
   fun ⟨hband, hLN⟩ ↦ ⟨fun a ↦ hband (Multiplicative.ofAdd a), fun a b c ↦
      Multiplicative.ofAdd.injective
        (hLN (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) (Multiplicative.ofAdd c))⟩⟩

/-- The set `E(S) = {e ∈ S | e * e = e}` of all multiplicative idempotents of `S`. -/
def mulIdempotents (S : Type*) [Mul S] : Set S := {e : S | IsIdempotentElem e}
lemma mulIdempotents_def (S : Type*) [Mul S] :
    mulIdempotents S = {e : S | IsIdempotentElem e} := rfl
@[simp, grind =] theorem mem_mulIdempotents_iff {S : Type*} [Mul S] {e : S} :
    e ∈ mulIdempotents S ↔ IsIdempotentElem e := Iff.rfl

namespace IsDistributiveLatticeOfGroupSemirings
variable {S D : Type*} [SemigroupSemiring S] [DistribLattice D] {G : D → SubsemiringSet S}

/-- Part (i): in any distributive lattice of group semirings `S = ⋃_{α ∈ D} G_α`, the set of
multiplicative idempotents `mulIdempotents S` equals the set of fiber group identities
`{e_α : α ∈ D}`. -/
theorem mulIdempotents_eq_range_fiberId (hG : IsDistributiveLatticeOfGroupSemirings G) :
    mulIdempotents S = Set.range hG.fiberId :=
  Set.ext fun _ ↦ hG.isIdempotentElem_iff_exists_fiberId.trans
    ⟨fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩, fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩⟩

/-- Distinct lattice indices yield distinct fiber identities. -/
theorem fiberId_injective (hG : IsDistributiveLatticeOfGroupSemirings G) :
    Function.Injective hG.fiberId :=
  fun _ _ h ↦ hG.1.eq_of_mem (hG.fiberId_mem _) (h ▸ hG.fiberId_mem _)

private lemma isMonoidDecomp_id_eq_fiberId (hG : IsDistributiveLatticeOfGroupSemirings G)
    (γ : D) : hG.isSemilatticeOfGroups.isMonoidDecomp.id γ = hG.fiberId γ := by
  let hS := hG.isSemilatticeOfGroups
  let hM := hS.isMonoidDecomp
  have h1 : hM.id γ = (hS.2 γ).id := (hS.2 γ).id_unique
    (by simpa only [Semigroup.SemilatticeDecomp.fiber_ofPartition] using hM.id_mem_fiber γ)
    fun _ ha ↦ ⟨hM.id_mul_of_mem_fiber
        (by simpa only [Semigroup.SemilatticeDecomp.fiber_ofPartition] using ha),
      hM.mul_id_of_mem_fiber
        (by simpa only [Semigroup.SemilatticeDecomp.fiber_ofPartition] using ha)⟩
  have h2 : hG.fiberId γ = (hS.2 γ).id := (hS.2 γ).id_unique (hG.fiberId_mem γ)
    fun _ hx ↦ ⟨hG.fiberId_mul hx, hG.mul_fiberId hx⟩
  exact h1.trans h2.symm

/-- In any distributive lattice of group semirings, every fiber identity `e_α` is central in `S`. -/
theorem fiberId_mul_comm (hG : IsDistributiveLatticeOfGroupSemirings G) (x : S) (α : D) :
    x * hG.fiberId α = hG.fiberId α * x := by
  rw [← isMonoidDecomp_id_eq_fiberId hG α]
  exact hG.isSemilatticeOfGroups.isMonoidDecomp.mul_id_comm x α

/-- Part (ii): the set of multiplicative idempotents `mulIdempotents S` forms a subsemiring of `S`.
-/
def idempotentSubsemiring (hG : IsDistributiveLatticeOfGroupSemirings G) : SubsemiringSet S where
  carrier := mulIdempotents S
  mul_mem' := by
    rintro a b ha hb
    obtain ⟨α, rfl⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp ha
    obtain ⟨β, rfl⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp hb
    rw [mem_mulIdempotents_iff, hG.fiberId_mul_fiberId]; exact hG.fiberId_isIdempotentElem (α ⊓ β)
  add_mem' := by
    rintro a b ha hb
    obtain ⟨α, rfl⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp ha
    obtain ⟨β, rfl⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp hb
    rw [mem_mulIdempotents_iff, hG.fiberId_add_fiberId]; exact hG.fiberId_isIdempotentElem (α ⊔ β)

@[simp, grind =] lemma coe_idempotentSubsemiring (hG : IsDistributiveLatticeOfGroupSemirings G) :
    (hG.idempotentSubsemiring : Set S) = mulIdempotents S := rfl
@[simp, grind =] lemma mem_idempotentSubsemiring_iff (hG : IsDistributiveLatticeOfGroupSemirings G)
    {x : S} : x ∈ hG.idempotentSubsemiring ↔ IsIdempotentElem x := Iff.rfl

private theorem idempotent_add_comm_coe (hG : IsDistributiveLatticeOfGroupSemirings G)
    (e f : hG.idempotentSubsemiring) : (e : S) + f = f + e := by
  obtain ⟨α, hα⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp e.2
  obtain ⟨β, hβ⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp f.2
  rw [hα, hβ, hG.fiberId_add_fiberId, hG.fiberId_add_fiberId, sup_comm]

private theorem idempotent_add_self_coe (hG : IsDistributiveLatticeOfGroupSemirings G)
    (e : hG.idempotentSubsemiring) : (e : S) + e = e := by
  obtain ⟨α, hα⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp e.2
  rw [hα, hG.fiberId_add_fiberId, sup_idem]

/-- Semiring-induced distributive lattice structure on `hG.idempotentSubsemiring` (`⊔ = (+)`,
`⊓ = (*)`, and `e ≤ f ↔ e + f = f`). -/
instance idempotentDistribLattice (hG : IsDistributiveLatticeOfGroupSemirings G) :
    DistribLattice hG.idempotentSubsemiring where
  sup := (· + ·)
  inf := (· * ·)
  le e f := (e : S) + f = f
  le_refl e := by exact idempotent_add_self_coe hG e
  le_trans e f g hef hfg := by
    change (e : S) + f = f at hef; change (f : S) + g = g at hfg
    rw [← hfg, ← add_assoc, hef]
  le_antisymm e f hef hfe := by
    change (e : S) + f = f at hef; change (f : S) + e = e at hfe
    exact Subtype.ext (hfe.symm.trans ((idempotent_add_comm_coe hG e f).symm.trans hef))
  le_sup_left e f := by
    change (e : S) + ((e : S) + f) = (e : S) + f
    rw [← add_assoc, idempotent_add_self_coe hG e]
  le_sup_right e f := by
    change (f : S) + ((e : S) + f) = (e : S) + f
    rw [idempotent_add_comm_coe hG e f, ← add_assoc, idempotent_add_self_coe hG f]
  sup_le e f g heg hfg := by
    change (e : S) + g = g at heg; change (f : S) + g = g at hfg
    change ((e : S) + f) + g = g; rw [add_assoc, hfg, heg]
  inf_le_left e f := by
    obtain ⟨α, hα⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp e.2
    obtain ⟨β, hβ⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp f.2
    change (e : S) * f + e = e
    rw [hα, hβ, hG.fiberId_mul_fiberId, hG.fiberId_add_fiberId, sup_comm, sup_inf_self]
  inf_le_right e f := by
    obtain ⟨α, hα⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp e.2
    obtain ⟨β, hβ⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp f.2
    change (e : S) * f + f = f
    rw [hα, hβ, hG.fiberId_mul_fiberId, hG.fiberId_add_fiberId, inf_comm, sup_comm, sup_inf_self]
  le_inf e f g hef heg := by
    obtain ⟨α, hα⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp e.2
    obtain ⟨β, hβ⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp f.2
    obtain ⟨γ, hγ⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp g.2
    change (e : S) + f = f at hef; change (e : S) + g = g at heg
    change (e : S) + (f : S) * g = (f : S) * g
    rw [hα, hβ, hG.fiberId_add_fiberId] at hef; rw [hα, hγ, hG.fiberId_add_fiberId] at heg
    rw [hα, hβ, hγ, hG.fiberId_mul_fiberId, hG.fiberId_add_fiberId,
      sup_eq_right.mpr (le_inf (sup_eq_right.mp (hG.fiberId_injective hef))
        (sup_eq_right.mp (hG.fiberId_injective heg)))]
  le_sup_inf e f g := by
    obtain ⟨α, hα⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp e.2
    obtain ⟨β, hβ⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp f.2
    obtain ⟨γ, hγ⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp g.2
    change ((e : S) + f) * ((e : S) + g) + ((e : S) + (f : S) * g) = (e : S) + (f : S) * g
    rw [hα, hβ, hγ, hG.fiberId_add_fiberId, hG.fiberId_add_fiberId, hG.fiberId_mul_fiberId,
      hG.fiberId_mul_fiberId, hG.fiberId_add_fiberId, ← sup_inf_left α β γ,
      hG.fiberId_add_fiberId, sup_idem]

@[simp, grind =] lemma idempotentSubsemiring_sup_eq_add
    (hG : IsDistributiveLatticeOfGroupSemirings G) (e f : hG.idempotentSubsemiring) :
    e ⊔ f = e + f := rfl
@[simp, grind =] lemma idempotentSubsemiring_inf_eq_mul
    (hG : IsDistributiveLatticeOfGroupSemirings G) (e f : hG.idempotentSubsemiring) :
    e ⊓ f = e * f := rfl
@[simp, grind =] lemma idempotentSubsemiring_le_iff_add
    (hG : IsDistributiveLatticeOfGroupSemirings G) {e f : hG.idempotentSubsemiring} :
    e ≤ f ↔ e + f = f := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- In `hG.idempotentSubsemiring`, `e ≤ f` is equivalently characterized by `e * f = e`. -/
theorem idempotentSubsemiring_le_iff_mul (hG : IsDistributiveLatticeOfGroupSemirings G)
    {e f : hG.idempotentSubsemiring} : e ≤ f ↔ e * f = e := by
  obtain ⟨α, hα⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp e.2
  obtain ⟨β, hβ⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp f.2
  rw [idempotentSubsemiring_le_iff_add, Subtype.ext_iff, Subtype.ext_iff]
  change (e : S) + f = f ↔ (e : S) * f = e
  rw [hα, hβ, hG.fiberId_add_fiberId, hG.fiberId_mul_fiberId]
  exact ⟨fun h ↦ by rw [inf_eq_left.mpr (sup_eq_right.mp (hG.fiberId_injective h))],
    fun h ↦ by rw [sup_eq_right.mpr (inf_eq_left.mp (hG.fiberId_injective h))]⟩

/-- Part (ii): canonical distributive-lattice order isomorphism `D ≃o hG.idempotentSubsemiring`
mapping `α ↦ e_α` (carrying join `⊔` to `+` and meet `⊓` to `*`). -/
noncomputable def idempotentOrderIso (hG : IsDistributiveLatticeOfGroupSemirings G) :
    D ≃o hG.idempotentSubsemiring where
  toFun α := ⟨hG.fiberId α, hG.fiberId_isIdempotentElem α⟩
  invFun e := hG.1.idxOf (e : S)
  left_inv α := hG.1.idxOf_of_mem (hG.fiberId_mem α)
  right_inv e := by
    apply Subtype.ext; dsimp only
    obtain ⟨α, hα⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp e.2
    rw [hα, hG.1.idxOf_of_mem (hG.fiberId_mem α)]
  map_rel_iff' {α β} := by
    change hG.fiberId α + hG.fiberId β = hG.fiberId β ↔ α ≤ β
    rw [hG.fiberId_add_fiberId]
    exact ⟨fun h ↦ sup_eq_right.mp (hG.fiberId_injective h), fun h ↦ by rw [sup_eq_right.mpr h]⟩

@[simp, grind =] lemma idempotentOrderIso_apply_coe
    (hG : IsDistributiveLatticeOfGroupSemirings G) (α : D) :
    (hG.idempotentOrderIso α : S) = hG.fiberId α := rfl

/-- `idempotentOrderIso` carries lattice joins `α ⊔ β` to semiring addition `+`. -/
theorem idempotentOrderIso_map_sup (hG : IsDistributiveLatticeOfGroupSemirings G) (α β : D) :
    hG.idempotentOrderIso (α ⊔ β) = hG.idempotentOrderIso α + hG.idempotentOrderIso β :=
  Subtype.ext (hG.fiberId_add_fiberId α β).symm

/-- `idempotentOrderIso` carries lattice meets `α ⊓ β` to semiring multiplication `*`. -/
theorem idempotentOrderIso_map_inf (hG : IsDistributiveLatticeOfGroupSemirings G) (α β : D) :
    hG.idempotentOrderIso (α ⊓ β) = hG.idempotentOrderIso α * hG.idempotentOrderIso β :=
  Subtype.ext (hG.fiberId_mul_fiberId α β).symm

/-- The inverse lattice isomorphism `hG.idempotentSubsemiring ≃o D` carries `+` to `⊔`. -/
theorem idempotentOrderIso_symm_map_add (hG : IsDistributiveLatticeOfGroupSemirings G)
    (e f : hG.idempotentSubsemiring) :
    hG.idempotentOrderIso.symm (e + f) =
      hG.idempotentOrderIso.symm e ⊔ hG.idempotentOrderIso.symm f :=
  hG.idempotentOrderIso.symm.map_sup e f

/-- The inverse lattice isomorphism `hG.idempotentSubsemiring ≃o D` carries `*` to `⊓`. -/
theorem idempotentOrderIso_symm_map_mul (hG : IsDistributiveLatticeOfGroupSemirings G)
    (e f : hG.idempotentSubsemiring) :
    hG.idempotentOrderIso.symm (e * f) =
      hG.idempotentOrderIso.symm e ⊓ hG.idempotentOrderIso.symm f :=
  hG.idempotentOrderIso.symm.map_inf e f

/-- Part (iii): canonical `InverseSemigroup` structure on `(S, *)` for any distributive lattice of
group semirings, where `star x` is the group inverse of `x` in its fiber `G_α`. -/
@[instance_reducible]
noncomputable def toInverseSemigroup (hG : IsDistributiveLatticeOfGroupSemirings G) :
    InverseSemigroup S :=
  let s : S → S := fun x ↦ ((hG.2 (hG.1.idxOf x)).inv ⟨x, hG.1.mem_idxOf x⟩ : S)
  have hs_mem : ∀ x : S, s x ∈ G (hG.1.idxOf x) :=
    fun x ↦ ((hG.2 (hG.1.idxOf x)).inv ⟨x, hG.1.mem_idxOf x⟩).2
  have hs_mul : ∀ x : S, x * s x = hG.fiberId (hG.1.idxOf x) := fun x ↦
    congrArg Subtype.val ((hG.2 (hG.1.idxOf x)).mul_inv ⟨x, hG.1.mem_idxOf x⟩)
  have hmul_s : ∀ x : S, s x * x = hG.fiberId (hG.1.idxOf x) := fun x ↦
    congrArg Subtype.val ((hG.2 (hG.1.idxOf x)).inv_mul ⟨x, hG.1.mem_idxOf x⟩)
  { star := s
    star_involutive := fun x ↦ by
      have hidx : hG.1.idxOf (s x) = hG.1.idxOf x := hG.1.idxOf_of_mem (hs_mem x)
      have hsx_mul : s x * x = (hG.2 (hG.1.idxOf (s x))).id.1 := by rw [hmul_s x, hidx]; rfl
      exact (congrArg Subtype.val ((hG.2 (hG.1.idxOf (s x))).inv_unique
        (x := ⟨s x, hG.1.mem_idxOf (s x)⟩) (y := ⟨x, hidx ▸ hG.1.mem_idxOf x⟩)
        (Subtype.ext hsx_mul))).symm
    star_mul := fun x y ↦ by
      have hidx_xy : hG.1.idxOf (x * y) = hG.1.idxOf x ⊓ hG.1.idxOf y := hG.1.idxOf_mul x y
      have hsy_sx : s y * s x ∈ G (hG.1.idxOf (x * y)) := by
        rw [hidx_xy, inf_comm]; exact hG.1.mul_mem (hs_mem y) (hs_mem x)
      have hprod : (x * y) * (s y * s x) = (hG.2 (hG.1.idxOf (x * y))).id.1 := by
        calc (x * y) * (s y * s x) = x * ((y * s y) * s x) := by simp only [mul_assoc]
          _ = x * (hG.fiberId (hG.1.idxOf y) * s x) := by rw [hs_mul y]
          _ = x * (s x * hG.fiberId (hG.1.idxOf y)) := by rw [hG.fiberId_mul_comm (s x)]
          _ = (x * s x) * hG.fiberId (hG.1.idxOf y) := by simp only [mul_assoc]
          _ = hG.fiberId (hG.1.idxOf (x * y)) := by
              rw [hs_mul x, hG.fiberId_mul_fiberId, hidx_xy]
      exact (congrArg Subtype.val ((hG.2 (hG.1.idxOf (x * y))).inv_unique
        (x := ⟨x * y, hG.1.mem_idxOf (x * y)⟩) (y := ⟨s y * s x, hsy_sx⟩)
        (Subtype.ext hprod))).symm
    mul_star_mul_self := fun x ↦ by
      change (x * s x) * x = x; rw [hs_mul x]; exact hG.fiberId_mul (hG.1.mem_idxOf x)
    comm_of_idempotent := fun {e f} he hf ↦ by
      obtain ⟨α, rfl⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp he
      obtain ⟨β, rfl⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp hf
      rw [hG.fiberId_mul_fiberId, hG.fiberId_mul_fiberId, inf_comm] }

/-- Specification of `star` in `hG.toInverseSemigroup` on any fiber element `x ∈ G_α`. -/
theorem toInverseSemigroup_star_of_mem (hG : IsDistributiveLatticeOfGroupSemirings G)
    {α : D} {x : S} (hx : x ∈ G α) :
    @Star.star S hG.toInverseSemigroup.toStar x = ((hG.2 α).inv ⟨x, hx⟩ : S) := by
  have hidx : hG.1.idxOf x = α := hG.1.idxOf_of_mem hx
  change ((hG.2 (hG.1.idxOf x)).inv ⟨x, hG.1.mem_idxOf x⟩ : S) = ((hG.2 α).inv ⟨x, hx⟩ : S)
  cases hidx; rfl

/-- In `hG.toInverseSemigroup`, `x * star x` equals the fiber identity `e_{idxOf x}`. -/
theorem toInverseSemigroup_mul_star (hG : IsDistributiveLatticeOfGroupSemirings G) (x : S) :
    x * @Star.star S hG.toInverseSemigroup.toStar x = hG.fiberId (hG.1.idxOf x) :=
  congrArg Subtype.val ((hG.2 (hG.1.idxOf x)).mul_inv ⟨x, hG.1.mem_idxOf x⟩)

/-- In `hG.toInverseSemigroup`, `star x * x` equals the fiber identity `e_{idxOf x}`. -/
theorem toInverseSemigroup_star_mul (hG : IsDistributiveLatticeOfGroupSemirings G) (x : S) :
    @Star.star S hG.toInverseSemigroup.toStar x * x = hG.fiberId (hG.1.idxOf x) :=
  congrArg Subtype.val ((hG.2 (hG.1.idxOf x)).inv_mul ⟨x, hG.1.mem_idxOf x⟩)

/-- Part (iii): the multiplicative semigroup `(S, *)` of any distributive lattice of group
semirings is a Clifford semigroup. -/
theorem isCliffordSemigroup_multiplicative (hG : IsDistributiveLatticeOfGroupSemirings G) :
    @Semigroup.IsCliffordSemigroup S hG.toInverseSemigroup := fun e he x ↦ by
  obtain ⟨α, rfl⟩ := hG.isIdempotentElem_iff_exists_fiberId.mp he
  exact (hG.fiberId_mul_comm x α).symm

end IsDistributiveLatticeOfGroupSemirings

namespace StrongDistributiveLatticeOfGroupSemirings
variable {S D : Type*} [SemigroupSemiring S] [DistribLattice D] {G : D → SubsemiringSet S}

/-- Part (iv): `(S, +)` is an additive left normal band for any strong distributive lattice of
group semirings. -/
theorem isAddLeftNormalBand (H : StrongDistributiveLatticeOfGroupSemirings G) :
    IsAddLeftNormalBand S := H.isLeftNormalBand_additive

/-- Part (iv) (multiplicative view): `Multiplicative S` is a left normal band. -/
theorem isLeftNormalBand_multiplicative (H : StrongDistributiveLatticeOfGroupSemirings G) :
    IsLeftNormalBand (Multiplicative S) :=
  isAddLeftNormalBand_iff_multiplicative.mp H.isAddLeftNormalBand

/-- **Final structure theorem (bundled strong decomposition)**: for any strong distributive lattice
of group semirings `S = ⋃_{α ∈ D} G_α`,
(i) `E(S) = {e_α : α ∈ D}`,
(ii) `E(S)` is a subsemiring whose induced distributive lattice is isomorphic to `D`,
(iii) `(S, *)` is a Clifford semigroup, and
(iv) `(S, +)` is a left normal band. -/
theorem structure_theorem (H : StrongDistributiveLatticeOfGroupSemirings G) :
    mulIdempotents S = Set.range H.fiberId ∧
      ((H.toDistributiveLattice.idempotentSubsemiring : Set S) = mulIdempotents S ∧
        Nonempty (H.toDistributiveLattice.idempotentSubsemiring ≃o D)) ∧
      @Semigroup.IsCliffordSemigroup S H.toDistributiveLattice.toInverseSemigroup ∧
      (IsAddLeftNormalBand S ∧ IsLeftNormalBand (Multiplicative S)) :=
  ⟨H.toDistributiveLattice.mulIdempotents_eq_range_fiberId,
   ⟨rfl, ⟨H.toDistributiveLattice.idempotentOrderIso.symm⟩⟩,
   H.toDistributiveLattice.isCliffordSemigroup_multiplicative,
   ⟨H.isAddLeftNormalBand, H.isLeftNormalBand_multiplicative⟩⟩

end StrongDistributiveLatticeOfGroupSemirings

/-- **Final structure theorem (predicate form)**: for any
`hS : IsStrongDistributiveLatticeOfGroupSemirings G`, parts (i)–(iv) hold for `S`. -/
theorem IsStrongDistributiveLatticeOfGroupSemirings.structure_theorem {S D : Type*}
    [SemigroupSemiring S] [DistribLattice D] {G : D → SubsemiringSet S}
    (hS : IsStrongDistributiveLatticeOfGroupSemirings G) :
    mulIdempotents S = Set.range hS.1.fiberId ∧
      ((hS.1.idempotentSubsemiring : Set S) = mulIdempotents S ∧
        Nonempty (hS.1.idempotentSubsemiring ≃o D)) ∧
      @Semigroup.IsCliffordSemigroup S hS.1.toInverseSemigroup ∧
      (IsAddLeftNormalBand S ∧ IsLeftNormalBand (Multiplicative S)) := by
  obtain ⟨H⟩ := isStrongDistributiveLatticeOfGroupSemirings_iff_nonempty.mp hS
  exact H.structure_theorem

/-- **Final structure theorem (external construction)**: for any `IsoLatticeBundle D G` with group
semiring fibers, `StrongDistributiveLattice B` satisfies all conclusions (i)–(iv). -/
theorem StrongDistributiveLattice.structure_theorem {D : Type*} [DistribLattice D]
    {G : D → Type*} [∀ α, SemigroupSemiring (G α)] (B : IsoLatticeBundle D G)
    (hG : ∀ α, IsGroupSemiring (G α)) :
    let H := StrongDistributiveLattice.strongStructure B hG
    mulIdempotents (StrongDistributiveLattice B) =
        Set.range (fun α : D ↦ (⟨α, (hG α).id⟩ : StrongDistributiveLattice B)) ∧
      ((H.toDistributiveLattice.idempotentSubsemiring :
          Set (StrongDistributiveLattice B)) = mulIdempotents (StrongDistributiveLattice B) ∧
        Nonempty (H.toDistributiveLattice.idempotentSubsemiring ≃o D)) ∧
      @Semigroup.IsCliffordSemigroup (StrongDistributiveLattice B)
        H.toDistributiveLattice.toInverseSemigroup ∧
      (IsAddLeftNormalBand (StrongDistributiveLattice B) ∧
        IsLeftNormalBand (Multiplicative (StrongDistributiveLattice B))) := by
  let H := StrongDistributiveLattice.strongStructure B hG
  have hst := H.structure_theorem
  have hrange : Set.range (StrongDistributiveLattice.strongStructure B hG).fiberId =
      Set.range (fun α : D ↦ (⟨α, (hG α).id⟩ : StrongDistributiveLattice B)) := by
    ext x
    simp only [Set.mem_range, StrongDistributiveLattice.strongStructure_fiberId]
  exact ⟨hst.1.trans hrange, hst.2⟩

section SharpnessCounterexample

/-- Three-element counterexample semiring `{bot, topId, topGen}` forming a distributive lattice
of group semirings over `Bool` (`false < true`) whose additive semigroup fails to be a left
normal band (and hence is not strong). -/
inductive NonStrongGroupSemiringCounterexample : Type
  /-- The bottom-fiber (`false`) element: multiplicative zero and two-sided additive zero. -/
  | bot : NonStrongGroupSemiringCounterexample
  /-- The identity element of the top (`true`) group fiber. -/
  | topId : NonStrongGroupSemiringCounterexample
  /-- The order-two generator of the top (`true`) group fiber. -/
  | topGen : NonStrongGroupSemiringCounterexample
  deriving DecidableEq

namespace NonStrongGroupSemiringCounterexample

/-- Addition: `bot` is a two-sided additive identity; `{topId, topGen}` is left-zero. -/
def add : NonStrongGroupSemiringCounterexample → NonStrongGroupSemiringCounterexample →
    NonStrongGroupSemiringCounterexample
  | bot, x => x
  | x, bot => x
  | x, _ => x

/-- Multiplication: `bot` is zero; `{topId, topGen}` is the 2-element cyclic group. -/
def mul : NonStrongGroupSemiringCounterexample → NonStrongGroupSemiringCounterexample →
    NonStrongGroupSemiringCounterexample
  | bot, _ => bot
  | _, bot => bot
  | topId, x => x
  | x, topId => x
  | topGen, topGen => topId

instance : Add NonStrongGroupSemiringCounterexample := ⟨add⟩
instance : Mul NonStrongGroupSemiringCounterexample := ⟨mul⟩

/-- Constant-free semiring structure on `NonStrongGroupSemiringCounterexample`. -/
instance instSemigroupSemiring : SemigroupSemiring NonStrongGroupSemiringCounterexample where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
end NonStrongGroupSemiringCounterexample

open NonStrongGroupSemiringCounterexample in
/-- Fiber subsemirings of `NonStrongGroupSemiringCounterexample` indexed by `Bool`:
`false ↦ {bot}` and `true ↦ {topId, topGen}`. -/
def nonStrongFiber : Bool → SubsemiringSet NonStrongGroupSemiringCounterexample
  | false =>
    { carrier := {bot}
      mul_mem' := by rintro a b rfl rfl; rfl
      add_mem' := by rintro a b rfl rfl; rfl }
  | true =>
    { carrier := {topId, topGen}
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> first | exact Or.inl rfl | exact Or.inr rfl
      add_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> first | exact Or.inl rfl | exact Or.inr rfl }

/-- `nonStrongFiber` is a genuine distributive lattice of group semirings over `Bool`. -/
theorem isDistributiveLatticeOfGroupSemirings_nonStrongFiber :
    IsDistributiveLatticeOfGroupSemirings nonStrongFiber := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro α β hne; refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
    cases α <;> cases β
    · exact hne rfl
    · cases hx; rcases hy with hy | hy <;> cases hy
    · rcases hx with hx | hx <;> cases hx <;> cases hy
    · exact hne rfl
  · rintro (_ | _ | _)
    · exact ⟨false, rfl⟩
    · exact ⟨true, Or.inl rfl⟩
    · exact ⟨true, Or.inr rfl⟩
  · intro α β x y hx hy; cases α <;> cases β
    · cases hx; cases hy; rfl
    · cases hx; exact hy
    · cases hy; rcases hx with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl
  · intro α β x y hx hy; cases α <;> cases β
    · cases hx; cases hy; rfl
    · cases hx; rfl
    · cases hy; rcases hx with rfl | rfl <;> rfl
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl
  · rintro (_ | _)
    · refine ⟨⟨⟨NonStrongGroupSemiringCounterexample.bot, rfl⟩,
          fun ⟨x, hx⟩ ↦ by cases hx; exact ⟨rfl, rfl⟩,
          fun ⟨x, hx⟩ ↦ ⟨⟨NonStrongGroupSemiringCounterexample.bot, rfl⟩,
            by cases hx; exact ⟨rfl, rfl⟩⟩⟩,
        fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by cases hx; cases hy; rfl⟩
    · refine ⟨⟨⟨NonStrongGroupSemiringCounterexample.topId, Or.inl rfl⟩,
          fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩, fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
      · rcases hx with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · rcases hx with rfl | rfl
        · exact ⟨⟨NonStrongGroupSemiringCounterexample.topId, Or.inl rfl⟩, rfl, rfl⟩
        · exact ⟨⟨NonStrongGroupSemiringCounterexample.topGen, Or.inr rfl⟩, rfl, rfl⟩
      · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl

/-- `NonStrongGroupSemiringCounterexample` fails to be an additive left normal band, showing that
strongness cannot be dropped from part (iv) of the final structure theorem. -/
theorem not_isAddLeftNormalBand_nonStrong :
    ¬ IsAddLeftNormalBand NonStrongGroupSemiringCounterexample := fun h ↦ by
  have heq := h.2 NonStrongGroupSemiringCounterexample.bot
    NonStrongGroupSemiringCounterexample.topId NonStrongGroupSemiringCounterexample.topGen
  cases heq

/-- `Multiplicative NonStrongGroupSemiringCounterexample` fails to be a normal band. -/
theorem not_isNormalBand_multiplicative_nonStrong :
    ¬ Semigroup.IsNormalBand (Multiplicative NonStrongGroupSemiringCounterexample) := fun h ↦ by
  have heq := congrArg Multiplicative.toAdd
    (h.mul_normal (Multiplicative.ofAdd NonStrongGroupSemiringCounterexample.bot)
      (Multiplicative.ofAdd NonStrongGroupSemiringCounterexample.topId)
      (Multiplicative.ofAdd NonStrongGroupSemiringCounterexample.topGen))
  cases heq

/-- `nonStrongFiber` is not a strong distributive lattice of group semirings over `Bool`. -/
theorem not_isStrongDistributiveLatticeOfGroupSemirings_nonStrongFiber :
    ¬ IsStrongDistributiveLatticeOfGroupSemirings nonStrongFiber := fun h ↦
  not_isAddLeftNormalBand_nonStrong
    (let ⟨H⟩ := isStrongDistributiveLatticeOfGroupSemirings_iff_nonempty.mp h
     H.isAddLeftNormalBand)

end SharpnessCounterexample
end FinalStructureTheorem

/-! ### 3. Non-Degenerate Twisted Witness on `Bool × Bool` with Fiber `Equiv.Perm (Fin 3)` -/

section NonDegenerateWitness

private lemma s3_swap01_sq : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 0 1 = 1 := by
  ext i; fin_cases i <;> decide

/-- Involutive conjugation automorphism of `Equiv.Perm (Fin 3)` by `Equiv.swap 0 1`. -/
def s3SwapConj : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3) where
  toFun σ := Equiv.swap 0 1 * σ * Equiv.swap 0 1
  invFun σ := Equiv.swap 0 1 * σ * Equiv.swap 0 1
  left_inv σ := by
    dsimp only
    calc Equiv.swap 0 1 * (Equiv.swap 0 1 * σ * Equiv.swap 0 1) * Equiv.swap 0 1
        = (Equiv.swap 0 1 * Equiv.swap 0 1) * σ * (Equiv.swap 0 1 * Equiv.swap 0 1) := by
          simp only [mul_assoc]
      _ = σ := by rw [s3_swap01_sq, one_mul, mul_one]
  right_inv σ := by
    dsimp only
    calc Equiv.swap 0 1 * (Equiv.swap 0 1 * σ * Equiv.swap 0 1) * Equiv.swap 0 1
        = (Equiv.swap 0 1 * Equiv.swap 0 1) * σ * (Equiv.swap 0 1 * Equiv.swap 0 1) := by
          simp only [mul_assoc]
      _ = σ := by rw [s3_swap01_sq, one_mul, mul_one]
  map_mul' σ₁ σ₂ := by
    calc Equiv.swap 0 1 * (σ₁ * σ₂) * Equiv.swap 0 1
        = Equiv.swap 0 1 * σ₁ * (Equiv.swap 0 1 * Equiv.swap 0 1) * σ₂ * Equiv.swap 0 1 := by
          rw [s3_swap01_sq, mul_one]; simp only [mul_assoc]
      _ = (Equiv.swap 0 1 * σ₁ * Equiv.swap 0 1) * (Equiv.swap 0 1 * σ₂ * Equiv.swap 0 1) := by
          simp only [mul_assoc]

@[simp, grind =] lemma s3SwapConj_apply (σ : Equiv.Perm (Fin 3)) :
    s3SwapConj σ = Equiv.swap 0 1 * σ * Equiv.swap 0 1 := rfl
lemma s3SwapConj_involutive (σ : Equiv.Perm (Fin 3)) : s3SwapConj (s3SwapConj σ) = σ :=
  s3SwapConj.left_inv σ

/-- `s3SwapConj` is a nontrivial automorphism of `Equiv.Perm (Fin 3)`. -/
theorem s3SwapConj_ne_swap12 : s3SwapConj (Equiv.swap 1 2) ≠ Equiv.swap 1 2 := fun h ↦ by
  have h0 : (s3SwapConj (Equiv.swap 1 2)) 0 = (Equiv.swap (1 : Fin 3) 2) 0 :=
    congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h
  revert h0; decide

/-- Twisted connecting group isomorphism over `Bool × Bool` applying `s3SwapConj` whenever the
first coordinate drops from `true` to `false`. -/
def s3TwistedGroupEquiv ⦃α β : Bool × Bool⦄ (_ : β ≤ α) :
    Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3) :=
  if α.1 = β.1 then MulEquiv.refl (Equiv.Perm (Fin 3)) else s3SwapConj

/-- Twisted `IsoLatticeBundle` over the 4-element non-chain distributive lattice `Bool × Bool`
with fiber `GroupSemiring (Equiv.Perm (Fin 3))`. -/
def s3TwistedBundle : IsoLatticeBundle (Bool × Bool) (fun _ ↦ GroupSemiring (Equiv.Perm (Fin 3))) :=
  IsoLatticeBundle.ofGroupEquiv (H := fun _ ↦ Equiv.Perm (Fin 3)) s3TwistedGroupEquiv
    (fun _ x ↦ by simp [s3TwistedGroupEquiv])
    (fun α β γ h₁ h₂ x ↦ by
      have h1 : β.1 ≤ α.1 := h₁.1
      have h2 : γ.1 ≤ β.1 := h₂.1
      cases hα : α.1 <;> cases hβ : β.1 <;> cases hγ : γ.1 <;>
        first
        | exact absurd (by simpa [hα, hβ] using h1 : (true : Bool) ≤ false) (by decide)
        | exact absurd (by simpa [hβ, hγ] using h2 : (true : Bool) ≤ false) (by decide)
        | simp [s3TwistedGroupEquiv, hα, hβ, hγ])

/-- The 24-element non-abelian strong distributive lattice of group semirings built from
`s3TwistedBundle`. -/
abbrev S3TwistedSemiring : Type := StrongDistributiveLattice s3TwistedBundle

/-- Intended-domain joint non-vacuity witness on `S3TwistedSemiring`:
`fiberSubsemiring s3TwistedBundle` forms an internal strong distributive lattice of group semirings
over `Bool × Bool` with nontrivial connecting maps (`φ ≠ id`), non-commutative multiplication,
non-commutative and non-left-zero addition, and satisfies all four structural conclusions (i)–(iv).
-/
theorem s3TwistedSemiring_nonvacuity :
    let H := StrongDistributiveLattice.strongStructure s3TwistedBundle
      fun _ ↦ GroupSemiring.isGroupSemiring_groupSemiring (Equiv.Perm (Fin 3))
    IsStrongDistributiveLatticeOfGroupSemirings
        (StrongDistributiveLattice.fiberSubsemiring s3TwistedBundle) ∧
      (∃ (α β : Bool × Bool) (h : β ≤ α) (x : GroupSemiring (Equiv.Perm (Fin 3))),
        s3TwistedBundle.phi h x ≠ x) ∧
      (∃ x y : S3TwistedSemiring, x * y ≠ y * x) ∧
      ((∃ x y : S3TwistedSemiring, x + y ≠ y + x) ∧
        (∃ x y : S3TwistedSemiring, x + y ≠ x)) ∧
      (IsAddLeftNormalBand S3TwistedSemiring ∧
        IsLeftNormalBand (Multiplicative S3TwistedSemiring) ∧
        @Semigroup.IsCliffordSemigroup S3TwistedSemiring
          H.toDistributiveLattice.toInverseSemigroup ∧
        Nonempty (H.toDistributiveLattice.idempotentSubsemiring ≃o Bool × Bool)) := by
  let H := StrongDistributiveLattice.strongStructure s3TwistedBundle
    fun _ ↦ GroupSemiring.isGroupSemiring_groupSemiring (Equiv.Perm (Fin 3))
  refine ⟨StrongDistributiveLattice.isStrongDistributiveLatticeOfGroupSemirings_fiberSubsemiring
      s3TwistedBundle fun _ ↦ GroupSemiring.isGroupSemiring_groupSemiring _,
    ⟨(true, false), (false, false), by decide, ⟨Equiv.swap 1 2⟩, fun h ↦ ?_⟩,
    ⟨⟨(true, false), ⟨Equiv.swap 0 1⟩⟩, ⟨(true, false), ⟨Equiv.swap 1 2⟩⟩, fun h ↦ ?_⟩,
    ⟨⟨⟨(true, false), ⟨Equiv.swap 1 2⟩⟩, ⟨(false, true), ⟨1⟩⟩, fun h ↦ ?_⟩,
      ⟨⟨(false, false), ⟨1⟩⟩, ⟨(true, false), ⟨1⟩⟩, fun h ↦ ?_⟩⟩,
    H.isAddLeftNormalBand, H.isLeftNormalBand_multiplicative,
    H.toDistributiveLattice.isCliffordSemigroup_multiplicative,
    ⟨H.toDistributiveLattice.idempotentOrderIso.symm⟩⟩
  · have hv : s3SwapConj (Equiv.swap (1 : Fin 3) 2) = Equiv.swap 1 2 := by
      simpa [s3TwistedBundle, s3TwistedGroupEquiv] using congrArg GroupSemiring.val h
    exact s3SwapConj_ne_swap12 hv
  · have hv := StrongDistributiveLattice.mk_inj_iff.mp
      (by simpa only [StrongDistributiveLattice.mk_mul_mk] using h)
    have h0 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0) =
        ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 0) :=
      congrArg (fun p : GroupSemiring (Equiv.Perm (Fin 3)) ↦ p.val 0) hv
    revert h0; decide
  · have hxy : (⟨(true, false), ⟨Equiv.swap 1 2⟩⟩ : S3TwistedSemiring) +
        ⟨(false, true), ⟨1⟩⟩ = ⟨(true, true), ⟨Equiv.swap 1 2⟩⟩ :=
      StrongDistributiveLattice.ext rfl (heq_of_eq (by
        change s3TwistedBundle.psi _ ⟨Equiv.swap 1 2⟩ = ⟨Equiv.swap 1 2⟩
        simp [s3TwistedBundle, s3TwistedGroupEquiv]))
    have hyx : (⟨(false, true), ⟨1⟩⟩ : S3TwistedSemiring) +
        ⟨(true, false), ⟨Equiv.swap 1 2⟩⟩ = ⟨(true, true), ⟨1⟩⟩ :=
      StrongDistributiveLattice.ext rfl (heq_of_eq (by
        change s3TwistedBundle.psi _ ⟨1⟩ = ⟨1⟩
        simp [s3TwistedBundle, s3TwistedGroupEquiv]))
    rw [hxy, hyx] at h
    have hv := StrongDistributiveLattice.mk_inj_iff.mp h
    have h0 : (Equiv.swap (1 : Fin 3) 2) 1 = (1 : Equiv.Perm (Fin 3)) 1 :=
      congrArg (fun p : GroupSemiring (Equiv.Perm (Fin 3)) ↦ p.val 1) hv
    revert h0; decide
  · have hidx := congrArg StrongDistributiveLattice.idx h
    simp only [StrongDistributiveLattice.add_idx] at hidx
    revert hidx; decide

end NonDegenerateWitness

end Papers.arxiv_2402_10103
