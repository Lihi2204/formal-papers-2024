module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruba Prakash Biswas, Priti Sharma, Sandip
   Jana, Jens Schwaiger, "Comparability of Metrics and Norms in terms of Basis of Exponential
   Vector Space", arXiv:2411.15141, https://arxiv.org/abs/2411.15141. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Exponential Vector Spaces, Morphisms, Testing Sets, and Comparing Function

Core definitions and basic API for `arXiv:2411.15141`: closed orders, exponential vector spaces,
topological exponential vector spaces, sub-exponential vector spaces, order-morphisms and
isomorphisms, primitive spaces, balanced/homogeneous/convex properties, testing sets, orderly
independence, bases, feasible sets, comparing spectra, and comparing functions.

## Main declarations

- `ExponentialVectorSpace`: algebraic exponential vector space over a field `K` (`d:evs`).
- `TopologicalEVS`: topological exponential vector space over `𝕜` (`[RCLike 𝕜]`).
- `SubEVS`, `EVSOrderHom`, `EVSOrderIso`, `EVSTopOrderIso`: sub-evses and morphisms (`d:subevs`,
  `d:mor`).
- `testingSet`, `IsGenerator`, `OrderlyDependent`, `OrderlyIndependent`, `SetOrderlyIndependent`,
  `IsEVSBasis`, `feasibleSet`: testing sets, orderly independence, bases, and feasible sets
  (`d:gen`, `d:basis`, `d:feasible`).
- `comparingSpectrum`, `comparingFun`: comparing spectrum and comparing function (`p:specbdd`).

## Source correspondence

- `main.tex`: Definitions `d:evs`, `d:subevs`, `d:mor`,
  `d:primitive`, `d:sp`, `d:zp`, `d:ap`, `d:balanced`, `d:homo`, `d:convex`, `d:gen`, `d:basis`,
  `d:feasible`; Theorem `t:partcl`; Remark `rm:topvec`; Proposition `p:rangesubevs`.
-/

public section

namespace Papers.arxiv_2411_15141

open Filter Topology

section OrderClosures

variable {X : Type*} [Preorder X]

/-- Upward closure `↑A := {x ∈ X | ∃ a ∈ A, a ≤ x}` of a subset `A ⊆ X`. -/
def upperClosureSet (A : Set X) : Set X :=
  {x : X | ∃ a ∈ A, a ≤ x}

/-- Downward closure `↓A := {x ∈ X | ∃ a ∈ A, x ≤ a}` of a subset `A ⊆ X`. -/
def lowerClosureSet (A : Set X) : Set X :=
  {x : X | ∃ a ∈ A, x ≤ a}

@[simp]
theorem mem_upperClosureSet {A : Set X} {x : X} :
    x ∈ upperClosureSet A ↔ ∃ a ∈ A, a ≤ x :=
  Iff.rfl

@[simp]
theorem mem_lowerClosureSet {A : Set X} {x : X} :
    x ∈ lowerClosureSet A ↔ ∃ a ∈ A, x ≤ a :=
  Iff.rfl

theorem subset_upperClosureSet (A : Set X) : A ⊆ upperClosureSet A :=
  fun x hx => ⟨x, hx, le_rfl⟩

theorem subset_lowerClosureSet (A : Set X) : A ⊆ lowerClosureSet A :=
  fun x hx => ⟨x, hx, le_rfl⟩

/-- Nachbin's topological characterization of a closed partial order (`t:partcl`). -/
theorem orderClosedTopology_iff_disjoint_up_down {Z : Type*} [PartialOrder Z]
    [TopologicalSpace Z] :
    OrderClosedTopology Z ↔
      ∀ x y : Z, ¬(x ≤ y) →
        ∃ U V : Set Z, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
          Disjoint (upperClosureSet U) (lowerClosureSet V) := by
  constructor
  · intro h x y hxy
    have hopen : IsOpen {p : Z × Z | p.1 ≤ p.2}ᶜ := h.isClosed_le'.isOpen_compl
    rcases isOpen_prod_iff.mp hopen x y hxy with ⟨U, V, hU, hV, hxU, hyV, hUV⟩
    refine ⟨U, V, hU, hV, hxU, hyV, Set.disjoint_left.mpr ?_⟩
    rintro z ⟨u, hu, huz⟩ ⟨v, hv, hzv⟩
    exact hUV (Set.mk_mem_prod hu hv) (huz.trans hzv)
  · intro h
    refine ⟨isOpen_compl_iff.mp (isOpen_prod_iff.mpr ?_)⟩
    intro x y hxy
    rcases h x y hxy with ⟨U, V, hU, hV, hxU, hyV, hdisj⟩
    refine ⟨U, V, hU, hV, hxU, hyV, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv⟩ huv
    exact Set.disjoint_left.mp hdisj ⟨u, hu, huv⟩ ⟨v, hv, le_rfl⟩

end OrderClosures

section EVS

/-- The primitive space (zero space) `X₀` of minimal elements in a partial order (`d:evs`). -/
def primitiveSpace (X : Type*) [PartialOrder X] : Set X :=
  {z : X | ∀ y : X, y ≤ z → y = z}

@[simp]
theorem mem_primitiveSpace {X : Type*} [PartialOrder X] {z : X} :
    z ∈ primitiveSpace X ↔ ∀ y : X, y ≤ z → y = z :=
  Iff.rfl

/-- An exponential vector space `(X, +, ·, ≤)` over a field `K` (`d:evs`). -/
class ExponentialVectorSpace (K : Type*) (X : Type*) [Field K] extends
    AddCommMonoid X, PartialOrder X, SMul K X where
  /-- Order compatibility of addition (`A₂`). -/
  add_le_add_right : ∀ {x y : X}, x ≤ y → ∀ z : X, x + z ≤ y + z
  /-- Order compatibility of scalar multiplication (`A₂`). -/
  smul_le_smul : ∀ {x y : X}, x ≤ y → ∀ α : K, α • x ≤ α • y
  /-- Distributivity over vector addition (`A₃(i)`). -/
  smul_add : ∀ (α : K) (x y : X), α • (x + y) = α • x + α • y
  /-- Associativity of scalar multiplication (`A₃(ii)`). -/
  mul_smul : ∀ (α β : K) (x : X), (α * β) • x = α • (β • x)
  /-- Subadditivity in the scalar (`A₃(iii)`). -/
  add_smul_le : ∀ (α β : K) (x : X), (α + β) • x ≤ α • x + β • x
  /-- Unital scalar action (`A₃(iv)`). -/
  one_smul : ∀ x : X, (1 : K) • x = x
  /-- Zero-product property (`A₄`). -/
  smul_eq_zero_iff : ∀ (α : K) (x : X), α • x = 0 ↔ α = 0 ∨ x = 0
  /-- Characterization of the primitive space (`A₅`). -/
  add_neg_one_smul_eq_zero_iff : ∀ x : X, x + (-1 : K) • x = 0 ↔ x ∈ primitiveSpace X
  /-- Existence of a primitive element below every element (`A₆`). -/
  exists_primitive_le : ∀ x : X, ∃ p ∈ primitiveSpace X, p ≤ x

attribute [local simp] ExponentialVectorSpace.one_smul ExponentialVectorSpace.smul_eq_zero_iff

section BasicEVS

/-- The primitive set `P_x := {p ∈ X₀ | p ≤ x}` of `x ∈ X` (`d:primitive`). -/
def primitiveSet (K : Type*) {X : Type*} [Field K] [ExponentialVectorSpace K X] (x : X) :
    Set X :=
  {p ∈ primitiveSpace X | p ≤ x}

/-- Single primitive exponential vector space (`d:sp`). -/
def IsSinglePrimitive (K : Type*) (X : Type*) [Field K] [ExponentialVectorSpace K X] : Prop :=
  ∀ x : X, (primitiveSet K x).Subsingleton

/-- Zero primitive exponential vector space (`d:zp`). -/
def IsZeroPrimitive (K : Type*) (X : Type*) [Field K] [ExponentialVectorSpace K X] : Prop :=
  ∀ x : X, primitiveSet K x = {0}

/-- Additive primitive exponential vector space (`d:ap`). -/
def IsAdditivePrimitive (K : Type*) (X : Type*) [Field K] [ExponentialVectorSpace K X] : Prop :=
  ∀ x y : X, primitiveSet K (x + y) =
    {z : X | ∃ p ∈ primitiveSet K x, ∃ q ∈ primitiveSet K y, z = p + q}

@[simp]
theorem isSinglePrimitive_iff {K X : Type*} [Field K] [ExponentialVectorSpace K X] :
    IsSinglePrimitive K X ↔ ∀ x : X, (primitiveSet K x).Subsingleton :=
  Iff.rfl

@[simp]
theorem isZeroPrimitive_iff {K X : Type*} [Field K] [ExponentialVectorSpace K X] :
    IsZeroPrimitive K X ↔ ∀ x : X, primitiveSet K x = {0} :=
  Iff.rfl

@[simp]
theorem isAdditivePrimitive_iff {K X : Type*} [Field K] [ExponentialVectorSpace K X] :
    IsAdditivePrimitive K X ↔
      ∀ x y : X, primitiveSet K (x + y) =
        {z : X | ∃ p ∈ primitiveSet K x, ∃ q ∈ primitiveSet K y, z = p + q} :=
  Iff.rfl

variable {K : Type*} {X : Type*} [Field K] [ExponentialVectorSpace K X]

@[simp]
theorem zero_smul_evs (x : X) : (0 : K) • x = 0 :=
  (ExponentialVectorSpace.smul_eq_zero_iff (0 : K) x).mpr (Or.inl rfl)

@[simp]
theorem smul_zero_evs (α : K) : α • (0 : X) = 0 :=
  (ExponentialVectorSpace.smul_eq_zero_iff α (0 : X)).mpr (Or.inr rfl)

theorem zero_mem_primitiveSpace : (0 : X) ∈ primitiveSpace X := by
  rw [← ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff (K := K)]
  simp

theorem add_le_add_evs {a b c d : X} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  calc
    a + c ≤ b + c := ExponentialVectorSpace.add_le_add_right hab c
    _ = c + b := add_comm _ _
    _ ≤ d + b := ExponentialVectorSpace.add_le_add_right hcd b
    _ = b + d := add_comm _ _

theorem add_mem_primitiveSpace {p q : X} (hp : p ∈ primitiveSpace X)
    (hq : q ∈ primitiveSpace X) : p + q ∈ primitiveSpace X := by
  rw [← ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff (K := K)] at hp hq ⊢
  calc
    (p + q) + (-1 : K) • (p + q)
      = (p + (-1 : K) • p) + (q + (-1 : K) • q) := by
          rw [ExponentialVectorSpace.smul_add]
          abel
    _ = 0 + 0 := by rw [hp, hq]
    _ = 0 := add_zero 0

theorem smul_mem_primitiveSpace (α : K) {p : X} (hp : p ∈ primitiveSpace X) :
    α • p ∈ primitiveSpace X := by
  rw [← ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff (K := K)] at hp ⊢
  calc
    α • p + (-1 : K) • (α • p)
      = α • p + ((-1 : K) * α) • p := by rw [ExponentialVectorSpace.mul_smul]
    _ = α • p + (α * (-1 : K)) • p := by rw [mul_comm]
    _ = α • p + α • ((-1 : K) • p) := by rw [ExponentialVectorSpace.mul_smul]
    _ = α • (p + (-1 : K) • p) := by rw [← ExponentialVectorSpace.smul_add]
    _ = α • (0 : X) := by rw [hp]
    _ = 0 := smul_zero_evs α

instance instZeroPrimitiveSpace : Zero (primitiveSpace X) where
  zero := ⟨0, zero_mem_primitiveSpace (K := K)⟩

instance instAddPrimitiveSpace : Add (primitiveSpace X) where
  add p q := ⟨p.1 + q.1, add_mem_primitiveSpace (K := K) p.2 q.2⟩

instance instNegPrimitiveSpace : Neg (primitiveSpace X) where
  neg p := ⟨(-1 : K) • p.1, smul_mem_primitiveSpace (-1 : K) p.2⟩

noncomputable instance instAddCommGroupPrimitiveSpace : AddCommGroup (primitiveSpace X) where
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  neg_add_cancel a := Subtype.ext <| by
    change (-1 : K) • a.1 + a.1 = 0
    rw [add_comm]
    exact (ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff a.1).mpr a.2
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

noncomputable instance instModulePrimitiveSpace : Module K (primitiveSpace X) where
  smul α p := ⟨α • p.1, smul_mem_primitiveSpace α p.2⟩
  one_smul p := Subtype.ext (ExponentialVectorSpace.one_smul p.1)
  mul_smul α β p := Subtype.ext (ExponentialVectorSpace.mul_smul α β p.1)
  smul_zero α := Subtype.ext (smul_zero_evs α)
  smul_add α p q := Subtype.ext (ExponentialVectorSpace.smul_add α p.1 q.1)
  add_smul α β p := Subtype.ext <|
    mem_primitiveSpace.mp
      (add_mem_primitiveSpace (smul_mem_primitiveSpace α p.2) (smul_mem_primitiveSpace β p.2))
      ((α + β) • p.1) (ExponentialVectorSpace.add_smul_le α β p.1)
  zero_smul p := Subtype.ext (zero_smul_evs p.1)

@[simp]
theorem mem_primitiveSet {x p : X} :
    p ∈ primitiveSet K x ↔ p ∈ primitiveSpace X ∧ p ≤ x :=
  Iff.rfl

theorem primitiveSet_nonempty (x : X) : (primitiveSet K x).Nonempty :=
  ExponentialVectorSpace.exists_primitive_le (K := K) x

theorem smul_image_primitiveSet (α : K) (x : X) :
    (α • ·) '' primitiveSet K x = primitiveSet K (α • x) := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp0, hpx⟩, rfl⟩
    exact ⟨smul_mem_primitiveSpace α hp0, ExponentialVectorSpace.smul_le_smul hpx α⟩
  · rintro ⟨hq0, hqx⟩
    by_cases hα : α = 0
    · subst hα
      rw [zero_smul_evs] at hqx
      have hq : q = 0 := zero_mem_primitiveSpace (K := K) q hqx
      rcases primitiveSet_nonempty (K := K) x with ⟨p, hp⟩
      exact ⟨p, hp, by simp [hq]⟩
    · refine ⟨α⁻¹ • q, ⟨smul_mem_primitiveSpace α⁻¹ hq0, ?_⟩, ?_⟩
      · calc
          α⁻¹ • q ≤ α⁻¹ • (α • x) := ExponentialVectorSpace.smul_le_smul hqx α⁻¹
          _ = (α⁻¹ * α) • x := (ExponentialVectorSpace.mul_smul α⁻¹ α x).symm
          _ = (1 : K) • x := by rw [inv_mul_cancel₀ hα]
          _ = x := ExponentialVectorSpace.one_smul x
      · calc
          α • (α⁻¹ • q) = (α * α⁻¹) • q := (ExponentialVectorSpace.mul_smul α α⁻¹ q).symm
          _ = (1 : K) • q := by rw [mul_inv_cancel₀ hα]
          _ = q := ExponentialVectorSpace.one_smul q

theorem IsZeroPrimitive.toIsSinglePrimitive (h : IsZeroPrimitive K X) :
    IsSinglePrimitive K X := by
  intro x
  rw [h x]
  exact Set.subsingleton_singleton

theorem IsZeroPrimitive.zero_le (h : IsZeroPrimitive K X) (x : X) : (0 : X) ≤ x := by
  have hmem : (0 : X) ∈ primitiveSet K x := by rw [h x]; exact rfl
  exact hmem.2

theorem IsZeroPrimitive.primitiveSpace_eq_singleton (h : IsZeroPrimitive K X) :
    primitiveSpace X = {0} := by
  ext p
  constructor
  · intro hp
    have hmem : p ∈ primitiveSet K p := ⟨hp, le_rfl⟩
    rw [h p] at hmem
    exact hmem
  · rintro rfl
    exact zero_mem_primitiveSpace (K := K)

theorem IsSinglePrimitive.toIsAdditivePrimitive (h : IsSinglePrimitive K X) :
    IsAdditivePrimitive K X := by
  intro x y
  rcases primitiveSet_nonempty (K := K) x with ⟨px, hpx⟩
  rcases primitiveSet_nonempty (K := K) y with ⟨py, hpy⟩
  have hxy : px + py ∈ primitiveSet K (x + y) :=
    ⟨add_mem_primitiveSpace (K := K) hpx.1 hpy.1, add_le_add_evs (K := K) hpx.2 hpy.2⟩
  ext z
  constructor
  · intro hz
    refine ⟨px, hpx, py, hpy, ?_⟩
    exact h (x + y) hz hxy
  · rintro ⟨p, hp, q, hq, rfl⟩
    rw [h x hp hpx, h y hq hpy]
    exact hxy

end BasicEVS

section TopologicalEVS

/-- A topological exponential vector space over `𝕜` (`[RCLike 𝕜]`) (`d:evs`). -/
class TopologicalEVS (𝕜 : Type*) (X : Type*) [RCLike 𝕜] [TopologicalSpace X]
    [ExponentialVectorSpace 𝕜 X] : Prop where
  continuousAdd : ContinuousAdd X
  continuousSMul : ContinuousSMul 𝕜 X
  orderClosedTopology : OrderClosedTopology X

attribute [local instance] TopologicalEVS.continuousAdd TopologicalEVS.continuousSMul
  TopologicalEVS.orderClosedTopology

/-- In a topological evs, the space and its primitive space are Hausdorff, and `X₀` is a
topological vector space (`rm:topvec`). -/
theorem topologicalEVS_t2_and_primitive_tvs (𝕜 : Type*) (X : Type*) [RCLike 𝕜]
    [TopologicalSpace X] [ExponentialVectorSpace 𝕜 X] [TopologicalEVS 𝕜 X] :
    T2Space X ∧ T2Space (primitiveSpace X) ∧ IsTopologicalAddGroup (primitiveSpace X) ∧
      ContinuousSMul 𝕜 (primitiveSpace X) := by
  have hT2 : T2Space X := inferInstance
  have hT2_0 : T2Space (primitiveSpace X) := inferInstance
  have hAdd0 : ContinuousAdd (primitiveSpace X) :=
    ⟨IsInducing.subtypeVal.continuous_iff.mpr
      (continuous_fst.subtype_val.add continuous_snd.subtype_val)⟩
  have hSMul0 : ContinuousSMul 𝕜 (primitiveSpace X) :=
    ⟨IsInducing.subtypeVal.continuous_iff.mpr
      (continuous_fst.smul continuous_snd.subtype_val)⟩
  have hNeg0 : ContinuousNeg (primitiveSpace X) :=
    ⟨IsInducing.subtypeVal.continuous_iff.mpr
      (continuous_const.smul continuous_subtype_val)⟩
  exact ⟨hT2, hT2_0, { toContinuousAdd := hAdd0, toContinuousNeg := hNeg0 }, hSMul0⟩

/-- Balanced element in an evs over `𝕜` (`d:balanced`). -/
def IsBalancedElem (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X]
    (x : X) : Prop :=
  ∀ α : 𝕜, ‖α‖ ≤ 1 → α • x ≤ x

@[simp]
theorem isBalancedElem_iff {𝕜 X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X] {x : X} :
    IsBalancedElem 𝕜 x ↔ ∀ α : 𝕜, ‖α‖ ≤ 1 → α • x ≤ x :=
  Iff.rfl

/-- Balanced exponential vector space (`d:balanced`). -/
def IsBalancedEVS (𝕜 : Type*) (X : Type*) [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X] : Prop :=
  ∀ x : X, IsBalancedElem 𝕜 x

@[simp]
theorem isBalancedEVS_iff {𝕜 X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X] :
    IsBalancedEVS 𝕜 X ↔ ∀ x : X, IsBalancedElem 𝕜 x :=
  Iff.rfl

/-- Homogeneous element in an evs over `𝕜` (`d:homo`). -/
def IsHomogeneousElem (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X]
    (x : X) : Prop :=
  ∀ α : 𝕜, α • x = (‖α‖ : 𝕜) • x

@[simp]
theorem isHomogeneousElem_iff {𝕜 X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X] {x : X} :
    IsHomogeneousElem 𝕜 x ↔ ∀ α : 𝕜, α • x = (‖α‖ : 𝕜) • x :=
  Iff.rfl

/-- Homogeneous exponential vector space (`d:homo`). -/
def IsHomogeneousEVS (𝕜 : Type*) (X : Type*) [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X] : Prop :=
  ∀ x : X, IsHomogeneousElem 𝕜 x

@[simp]
theorem isHomogeneousEVS_iff {𝕜 X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X] :
    IsHomogeneousEVS 𝕜 X ↔ ∀ x : X, IsHomogeneousElem 𝕜 x :=
  Iff.rfl

/-- A balanced evs is homogeneous (`d:homo`). -/
theorem IsBalancedEVS.toIsHomogeneousEVS {𝕜 : Type*} {X : Type*} [RCLike 𝕜]
    [ExponentialVectorSpace 𝕜 X] (h : IsBalancedEVS 𝕜 X) : IsHomogeneousEVS 𝕜 X := by
  intro x α
  by_cases hα : α = 0
  · simp [hα]
  · have hnorm : (‖α‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα)
    have h1 : ‖α / (‖α‖ : 𝕜)‖ ≤ 1 := by
      rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr hα)]
    have h2 : ‖(‖α‖ : 𝕜) / α‖ ≤ 1 := by
      rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr hα)]
    have hle1 : α • x ≤ (‖α‖ : 𝕜) • x := by
      have step := ExponentialVectorSpace.smul_le_smul (h x (α / (‖α‖ : 𝕜)) h1) (‖α‖ : 𝕜)
      rw [← ExponentialVectorSpace.mul_smul, mul_div_cancel₀ _ hnorm] at step
      exact step
    have hle2 : (‖α‖ : 𝕜) • x ≤ α • x := by
      have step := h (α • x) ((‖α‖ : 𝕜) / α) h2
      rw [← ExponentialVectorSpace.mul_smul, div_mul_cancel₀ _ hα] at step
      exact step
    exact le_antisymm hle1 hle2

/-- Convex element in an evs over `𝕜` (`d:convex`). -/
def IsConvexElem (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X]
    (x : X) : Prop :=
  ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
    ((r : 𝕜) + (s : 𝕜)) • x = (r : 𝕜) • x + (s : 𝕜) • x

@[simp]
theorem isConvexElem_iff {𝕜 X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X] {x : X} :
    IsConvexElem 𝕜 x ↔
      ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ((r : 𝕜) + (s : 𝕜)) • x = (r : 𝕜) • x + (s : 𝕜) • x :=
  Iff.rfl

/-- Convex exponential vector space (`d:convex`). -/
def IsConvexEVS (𝕜 : Type*) (X : Type*) [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X] : Prop :=
  ∀ x : X, IsConvexElem 𝕜 x

@[simp]
theorem isConvexEVS_iff {𝕜 X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X] :
    IsConvexEVS 𝕜 X ↔ ∀ x : X, IsConvexElem 𝕜 x :=
  Iff.rfl

end TopologicalEVS
attribute [local instance] TopologicalEVS.continuousAdd TopologicalEVS.continuousSMul
  TopologicalEVS.orderClosedTopology

section Morphisms

/-- Sub-exponential vector space (`d:subevs`). -/
structure SubEVS (K : Type*) (X : Type*) [Field K] [ExponentialVectorSpace K X] where
  /-- Carrier subset of `X`. -/
  carrier : Set X
  /-- Closure under `0`. -/
  zero_mem' : (0 : X) ∈ carrier
  /-- Closure under addition. -/
  add_mem' : ∀ {x y : X}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  /-- Closure under scalar multiplication. -/
  smul_mem' : ∀ (α : K) {x : X}, x ∈ carrier → α • x ∈ carrier
  /-- Induced primitive space characterization (`A₅`). -/
  primitive_iff' : ∀ x ∈ carrier, x + (-1 : K) • x = 0 ↔ ∀ y ∈ carrier, y ≤ x → y = x
  /-- Existence of an induced primitive element below every element (`A₆`). -/
  exists_primitive_le' : ∀ x ∈ carrier,
    ∃ p ∈ carrier, (∀ y ∈ carrier, y ≤ p → y = p) ∧ p ≤ x

instance {K X : Type*} [Field K] [ExponentialVectorSpace K X] : SetLike (SubEVS K X) X where
  coe := SubEVS.carrier
  coe_injective p q h := by cases p; cases q; congr

instance SubEVS.instZero {K X : Type*} [Field K] [ExponentialVectorSpace K X]
    (S : SubEVS K X) : Zero S where
  zero := ⟨0, S.zero_mem'⟩

instance SubEVS.instAdd {K X : Type*} [Field K] [ExponentialVectorSpace K X]
    (S : SubEVS K X) : Add S where
  add x y := ⟨x.1 + y.1, S.add_mem' x.2 y.2⟩

instance SubEVS.instSMul {K X : Type*} [Field K] [ExponentialVectorSpace K X]
    (S : SubEVS K X) : SMul K S where
  smul α x := ⟨α • x.1, S.smul_mem' α x.2⟩

/-- Induced `ExponentialVectorSpace` instance on a `SubEVS`. -/
instance SubEVS.instExponentialVectorSpace {K X : Type*} [Field K] [ExponentialVectorSpace K X]
    (S : SubEVS K X) : ExponentialVectorSpace K S where
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  add_le_add_right h z := ExponentialVectorSpace.add_le_add_right h z.1
  smul_le_smul h α := ExponentialVectorSpace.smul_le_smul h α
  smul_add α x y := Subtype.ext (ExponentialVectorSpace.smul_add α x.1 y.1)
  mul_smul α β x := Subtype.ext (ExponentialVectorSpace.mul_smul α β x.1)
  add_smul_le α β x := ExponentialVectorSpace.add_smul_le α β x.1
  one_smul x := Subtype.ext (ExponentialVectorSpace.one_smul x.1)
  smul_eq_zero_iff α x := by
    simp only [Subtype.ext_iff]
    exact ExponentialVectorSpace.smul_eq_zero_iff α x.1
  add_neg_one_smul_eq_zero_iff x := by
    rw [Subtype.ext_iff]
    refine (S.primitive_iff' x.1 x.2).trans ?_
    exact ⟨fun h y hyx => Subtype.ext (h y.1 y.2 hyx),
      fun h y hy hyx => congrArg Subtype.val (h ⟨y, hy⟩ hyx)⟩
  exists_primitive_le x := by
    rcases S.exists_primitive_le' x.1 x.2 with ⟨p, hpS, hpmin, hpx⟩
    exact ⟨⟨p, hpS⟩, fun y hyx => Subtype.ext (hpmin y.1 y.2 hyx), hpx⟩

/-- Induced `TopologicalEVS` instance on a `SubEVS` of a topological evs. -/
instance SubEVS.instTopologicalEVS {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [ExponentialVectorSpace 𝕜 X] [TopologicalEVS 𝕜 X] (S : SubEVS 𝕜 X) :
    TopologicalEVS 𝕜 S where
  continuousAdd :=
    ⟨IsInducing.subtypeVal.continuous_iff.mpr
      (continuous_fst.subtype_val.add continuous_snd.subtype_val)⟩
  continuousSMul :=
    ⟨IsInducing.subtypeVal.continuous_iff.mpr
      (continuous_fst.smul continuous_snd.subtype_val)⟩
  orderClosedTopology :=
    ⟨IsClosed.preimage (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val)
      OrderClosedTopology.isClosed_le'⟩

/-- Order-morphism between exponential vector spaces (`d:mor`). -/
structure EVSOrderHom (K : Type*) (X : Type*) (Y : Type*) [Field K]
    [ExponentialVectorSpace K X] [ExponentialVectorSpace K Y] where
  /-- Underlying function. -/
  toFun : X → Y
  /-- Preservation of addition. -/
  map_add' : ∀ x y : X, toFun (x + y) = toFun x + toFun y
  /-- Preservation of scalar multiplication. -/
  map_smul' : ∀ (α : K) (x : X), toFun (α • x) = α • toFun x
  /-- Monotonicity. -/
  monotone' : Monotone toFun
  /-- Downward fiber lifting (`d:mor(iv)`). -/
  lift_le' : ∀ x y : X, toFun x ≤ toFun y → ∃ y' : X, toFun y' = toFun y ∧ x ≤ y'
  /-- Upward fiber lifting (`d:mor(iv)`). -/
  lift_ge' : ∀ x y : X, toFun x ≤ toFun y → ∃ x' : X, toFun x' = toFun x ∧ x' ≤ y

instance {K X Y : Type*} [Field K] [ExponentialVectorSpace K X] [ExponentialVectorSpace K Y] :
    CoeFun (EVSOrderHom K X Y) (fun _ => X → Y) :=
  ⟨EVSOrderHom.toFun⟩

@[simp]
theorem EVSOrderHom.map_zero {K X Y : Type*} [Field K] [ExponentialVectorSpace K X]
    [ExponentialVectorSpace K Y] (f : EVSOrderHom K X Y) : f 0 = 0 := by
  calc
    f 0 = f ((0 : K) • (0 : X)) := by rw [zero_smul_evs]
    _ = (0 : K) • f 0 := f.map_smul' 0 0
    _ = 0 := zero_smul_evs _

/-- Image of a subevs under an order-morphism is a subevs (`p:rangesubevs`). -/
def EVSOrderHom.rangeSubEVS {K X Y : Type*} [Field K] [ExponentialVectorSpace K X]
    [ExponentialVectorSpace K Y] (f : EVSOrderHom K X Y) (M : SubEVS K X) : SubEVS K Y where
  carrier := f '' (M : Set X)
  zero_mem' := ⟨0, M.zero_mem', f.map_zero⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, M.add_mem' ha hb, f.map_add' a b⟩
  smul_mem' := by
    rintro α _ ⟨a, ha, rfl⟩
    exact ⟨α • a, M.smul_mem' α ha, f.map_smul' α a⟩
  primitive_iff' := by
    rintro _ ⟨x, hxM, rfl⟩
    constructor
    · rintro h0 _ ⟨y, hyM, rfl⟩ hyx
      exact (ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff (f x)).mp h0 (f y) hyx
    · intro hmin
      rcases M.exists_primitive_le' x hxM with ⟨p, hpM, hpmin, hpx⟩
      have hfp_eq : f p = f x := hmin (f p) ⟨p, hpM, rfl⟩ (f.monotone' hpx)
      have hp0 : p + (-1 : K) • p = 0 := (M.primitive_iff' p hpM).mpr hpmin
      rw [← hfp_eq, ← f.map_smul', ← f.map_add', hp0, f.map_zero]
  exists_primitive_le' := by
    rintro _ ⟨x, hxM, rfl⟩
    rcases M.exists_primitive_le' x hxM with ⟨p, hpM, hpmin, hpx⟩
    refine ⟨f p, ⟨p, hpM, rfl⟩, ?_, f.monotone' hpx⟩
    have hp0 : p + (-1 : K) • p = 0 := (M.primitive_iff' p hpM).mpr hpmin
    have hfp0 : f p + (-1 : K) • f p = 0 := by
      rw [← f.map_smul', ← f.map_add', hp0, f.map_zero]
    rintro _ ⟨y, hyM, rfl⟩ hyfp
    exact (ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff (f p)).mp hfp0 (f y) hyfp

/-- Order-isomorphism between exponential vector spaces (`d:mor`). -/
structure EVSOrderIso (K : Type*) (X : Type*) (Y : Type*) [Field K]
    [ExponentialVectorSpace K X] [ExponentialVectorSpace K Y] extends X ≃ Y where
  /-- Preservation of addition. -/
  map_add' : ∀ x y : X, toEquiv (x + y) = toEquiv x + toEquiv y
  /-- Preservation of scalar multiplication. -/
  map_smul' : ∀ (α : K) (x : X), toEquiv (α • x) = α • toEquiv x
  /-- Order equivalence. -/
  map_le_map_iff' : ∀ {x y : X}, toEquiv x ≤ toEquiv y ↔ x ≤ y

/-- Topological order-isomorphism between topological exponential vector spaces (`d:mor`). -/
structure EVSTopOrderIso (𝕜 : Type*) (X : Type*) (Y : Type*) [RCLike 𝕜]
    [TopologicalSpace X] [TopologicalSpace Y]
    [ExponentialVectorSpace 𝕜 X] [ExponentialVectorSpace 𝕜 Y] extends X ≃ₜ Y where
  /-- Preservation of addition. -/
  map_add' : ∀ x y : X, toHomeomorph (x + y) = toHomeomorph x + toHomeomorph y
  /-- Preservation of scalar multiplication. -/
  map_smul' : ∀ (α : 𝕜) (x : X), toHomeomorph (α • x) = α • toHomeomorph x
  /-- Order equivalence. -/
  map_le_map_iff' : ∀ {x y : X}, toHomeomorph x ≤ toHomeomorph y ↔ x ≤ y

/-- An evs property is a property invariant under order-isomorphisms (`d:evs`). -/
def IsEVSProperty.{u} (K : Type*) [Field K]
    (P : ∀ (X : Type u), [ExponentialVectorSpace K X] → Prop) : Prop :=
  ∀ (X Y : Type u) [ExponentialVectorSpace K X] [ExponentialVectorSpace K Y],
    Nonempty (EVSOrderIso K X Y) → (P X ↔ P Y)

@[simp]
theorem isEVSProperty_iff.{u} {K : Type*} [Field K]
    {P : ∀ (X : Type u), [ExponentialVectorSpace K X] → Prop} :
    IsEVSProperty K P ↔
      ∀ (X Y : Type u) [ExponentialVectorSpace K X] [ExponentialVectorSpace K Y],
        Nonempty (EVSOrderIso K X Y) → (P X ↔ P Y) :=
  Iff.rfl

end Morphisms

section TestingSetsAndBasis

/-- Non-primitive elements `X \ X₀` of an exponential vector space. -/
def nonPrimitiveSet (X : Type*) [PartialOrder X] : Set X :=
  (primitiveSpace X)ᶜ

@[simp]
theorem mem_nonPrimitiveSet {X : Type*} [PartialOrder X] {x : X} :
    x ∈ nonPrimitiveSet X ↔ x ∉ primitiveSpace X :=
  Iff.rfl

/-- Testing set `L(x) := {z ∈ X | ∃ α ∈ K*, ∃ p ∈ X₀, z ≥ α • x + p}` for `x ∈ X \ X₀`. -/
def testingSet (K : Type*) {X : Type*} [Field K] [ExponentialVectorSpace K X] (x : X) :
    Set X :=
  {z : X | ∃ α : K, α ≠ 0 ∧ ∃ p ∈ primitiveSpace X, α • x + p ≤ z}

@[simp]
theorem mem_testingSet {K X : Type*} [Field K] [ExponentialVectorSpace K X] {x z : X} :
    z ∈ testingSet K x ↔ ∃ α : K, α ≠ 0 ∧ ∃ p ∈ primitiveSpace X, α • x + p ≤ z :=
  Iff.rfl

/-- Generator of `X \ X₀` (`d:gen`). -/
def IsGenerator (K : Type*) {X : Type*} [Field K] [ExponentialVectorSpace K X] (B : Set X) :
    Prop :=
  B ⊆ nonPrimitiveSet X ∧ nonPrimitiveSet X = ⋃ x ∈ B, testingSet K x

@[simp]
theorem isGenerator_iff {K X : Type*} [Field K] [ExponentialVectorSpace K X] {B : Set X} :
    IsGenerator K B ↔ B ⊆ nonPrimitiveSet X ∧ nonPrimitiveSet X = ⋃ x ∈ B, testingSet K x :=
  Iff.rfl

/-- Orderly dependence of two non-primitive elements. -/
def OrderlyDependent (K : Type*) {X : Type*} [Field K] [ExponentialVectorSpace K X]
    (x y : X) : Prop :=
  x ∈ testingSet K y ∨ y ∈ testingSet K x

@[simp]
theorem orderlyDependent_iff {K X : Type*} [Field K] [ExponentialVectorSpace K X] {x y : X} :
    OrderlyDependent K x y ↔ x ∈ testingSet K y ∨ y ∈ testingSet K x :=
  Iff.rfl

/-- Orderly independence of two non-primitive elements. -/
def OrderlyIndependent (K : Type*) {X : Type*} [Field K] [ExponentialVectorSpace K X]
    (x y : X) : Prop :=
  x ∉ testingSet K y ∧ y ∉ testingSet K x

@[simp]
theorem orderlyIndependent_iff {K X : Type*} [Field K] [ExponentialVectorSpace K X] {x y : X} :
    OrderlyIndependent K x y ↔ x ∉ testingSet K y ∧ y ∉ testingSet K x :=
  Iff.rfl

/-- Pairwise orderly independence of a subset `B ⊆ X \ X₀`. -/
def SetOrderlyIndependent (K : Type*) {X : Type*} [Field K] [ExponentialVectorSpace K X]
    (B : Set X) : Prop :=
  B ⊆ nonPrimitiveSet X ∧ B.Pairwise (OrderlyIndependent K)

@[simp]
theorem setOrderlyIndependent_iff {K X : Type*} [Field K] [ExponentialVectorSpace K X]
    {B : Set X} :
    SetOrderlyIndependent K B ↔ B ⊆ nonPrimitiveSet X ∧ B.Pairwise (OrderlyIndependent K) :=
  Iff.rfl

/-- Basis of `X \ X₀` (`d:basis`). -/
def IsEVSBasis (K : Type*) {X : Type*} [Field K] [ExponentialVectorSpace K X] (B : Set X) :
    Prop :=
  SetOrderlyIndependent K B ∧ IsGenerator K B

@[simp]
theorem isEVSBasis_iff {K X : Type*} [Field K] [ExponentialVectorSpace K X] {B : Set X} :
    IsEVSBasis K B ↔ SetOrderlyIndependent K B ∧ IsGenerator K B :=
  Iff.rfl

/-- Feasible set `Q(X) := {x ∈ X \ X₀ | (↓x \ X₀) ⊆ L(x)}` (`d:feasible`). -/
def feasibleSet (K : Type*) (X : Type*) [Field K] [ExponentialVectorSpace K X] : Set X :=
  {x ∈ nonPrimitiveSet X | lowerClosureSet {x} ∩ nonPrimitiveSet X ⊆ testingSet K x}

@[simp]
theorem mem_feasibleSet {K X : Type*} [Field K] [ExponentialVectorSpace K X] {x : X} :
    x ∈ feasibleSet K X ↔
      x ∈ nonPrimitiveSet X ∧ ∀ y ∈ nonPrimitiveSet X, y ≤ x → y ∈ testingSet K x := by
  constructor
  · rintro ⟨hx, hsub⟩
    exact ⟨hx, fun y hy hyx => hsub ⟨⟨x, rfl, hyx⟩, hy⟩⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rintro y ⟨⟨z, rfl, hyz⟩, hy⟩
    exact h y hy hyz

end TestingSetsAndBasis

section ComparingFunction

/-- Comparing spectrum `σ_x(y) := {λ ∈ 𝕜 | λ • x ≤ y}` (`p:specbdd`). -/
def comparingSpectrum (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X]
    (x y : X) : Set 𝕜 :=
  {α : 𝕜 | α • x ≤ y}

@[simp]
theorem mem_comparingSpectrum {𝕜 : Type*} {X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X]
    {x y : X} {α : 𝕜} :
    α ∈ comparingSpectrum 𝕜 x y ↔ α • x ≤ y :=
  Iff.rfl

/-- Comparing function `C_x(y) := sup {‖λ‖ | λ ∈ σ_x(y)}` (`p:specbdd`). -/
noncomputable def comparingFun (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X]
    (x y : X) : ℝ :=
  sSup (norm '' comparingSpectrum 𝕜 x y)

theorem comparingFun_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X]
    (x y : X) :
    comparingFun 𝕜 x y = sSup (norm '' comparingSpectrum 𝕜 x y) := by
  rfl

end ComparingFunction

end EVS

end Papers.arxiv_2411_15141
end
