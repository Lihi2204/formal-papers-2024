module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talia Fernós, "Le Conte de la Mesure sur
   les Complexes Cubiques CAT(0)", arXiv:2403.16360v1, https://arxiv.org/abs/2403.16360. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16360.MedianAlgebra
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Data.Set.Card
import Mathlib.Topology.Constructions

/-!
# Core Definitions (arXiv:2403.16360v1): Halfspaces, Roller Compactification, and Actions

Foundational objects and API for the formalization of Talia Fernós, *Le Conte de la Mesure sur les
Complexes Cubiques CAT(0)* (`arXiv:2403.16360v1`), built on the canonical
`CubicalComplex.IsMedianCubeSet`, `CubicalComplex.MedianCubeSpace`, `Wallspace.IndexedWallspace`,
and `MedianAlgebra` carriers.

## Main declarations

- `Papers.arxiv_2403_16360.HalfspaceIdx`, `halfspaceFlip`, `cubeHalfspace`, `cubeWall`,
  `cubeWallspace`, `IsConsistentHalfspaceSet`: combinatorial halfspace structure and wallspace of
  a median cube set `V ⊆ (H → Bool)`.
- `Papers.arxiv_2403_16360.Roller`, `rollerIncl`, `rollerHalfspace`, `rollerHalfspacesOf`,
  `rollerDist`, `halfspaceExtendedDist`: Roller compactification $\overline{X}$ as the closure of
  `V` in the Tychonoff space `H → Bool`, with clopen halfspaces, `ContinuousMedian`, `BorelSpace`,
  and extended combinatorial metric $\frac{1}{2}|S \triangle T| \in [0, \infty]$.
- `Papers.arxiv_2403_16360.SubcubeIn`, `HasDimAtMost`, `IsFiniteDimCubeSet`, `rollerInterval`,
  `sepHalfspaces`, `containingHalfspaces`, `disjointHalfspaces`, `IsRollerInterval`,
  `rollerEndpoints`: cube dimension, Roller intervals, halfspace decomposition, and endpoints.
- `Papers.arxiv_2403_16360.IsHammingAction`, `rollerSMul`, `rollerMulAction`, `halfspaceSMul`,
  `halfspaceMulAction`: canonical extension of Hamming-isometric group actions on `V` to continuous
  median-preserving isometric actions on `Roller V` and `HalfspaceIdx V`.

## Source correspondence

- `LeConte.tex`:
  - Section 2.1 (`LeConte.tex:192-215`): `cubeWall`, `cubeWallspace`, `HalfspaceIdx`.
  - Section 2.2 (`LeConte.tex:224-237`): `Roller`, `rollerIncl`, `rollerHalfspace`,
    `rollerHalfspacesOf`, `rollerDist`, `halfspaceExtendedDist`.
  - Section 2.3 (`LeConte.tex:301-303`): `SubcubeIn`, `HasDimAtMost`, `IsFiniteDimCubeSet`.
  - Section 2.4 (`LeConte.tex:317-325`): `sepHalfspaces`, `containingHalfspaces`,
    `disjointHalfspaces`, `rollerInterval`, `IsRollerInterval`, `rollerEndpoints`.
  - Section 3 (`LeConte.tex:376-381`, `391-393`): `IsConsistentHalfspaceSet`, `IsHammingAction`,
    `rollerMulAction`, `halfspaceMulAction`.

## Formalization notes

None in the definitions (the Case-2 counterexamples to Main Theorem Part 1 and Tits' Alternative are
formalized in downstream modules).
-/

public section

open Set Topology
open scoped ENNReal

open PaperLib

namespace Papers.arxiv_2403_16360

/-! ### Halfspace structure and wallspace of a median cube set -/

section Halfspaces

variable {H : Type*}

/-- Oriented halfspace index `(h, b)` of a median cube set `V ⊆ (H → Bool)`, pairing an active
hyperplane `h ∈ CubicalComplex.activeCoords V` with a side `b : Bool`. -/
abbrev HalfspaceIdx (V : Set (H → Bool)) : Type _ :=
  CubicalComplex.activeCoords V × Bool

/-- Complement involution `p ↦ p*` reversing the Boolean side of an oriented halfspace index. -/
def halfspaceFlip {V : Set (H → Bool)} (p : HalfspaceIdx V) : HalfspaceIdx V :=
  (p.1, !p.2)

lemma halfspaceFlip_def {V : Set (H → Bool)} (p : HalfspaceIdx V) :
    halfspaceFlip p = (p.1, !p.2) := by rfl

@[simp, grind =] lemma halfspaceFlip_fst {V : Set (H → Bool)} (p : HalfspaceIdx V) :
    (halfspaceFlip p).1 = p.1 := by rfl

@[simp, grind =] lemma halfspaceFlip_snd {V : Set (H → Bool)} (p : HalfspaceIdx V) :
    (halfspaceFlip p).2 = !p.2 := by rfl

@[simp] lemma halfspaceFlip_flip {V : Set (H → Bool)} (p : HalfspaceIdx V) :
    halfspaceFlip (halfspaceFlip p) = p := by
  ext <;> simp

theorem halfspaceFlip_ne {V : Set (H → Bool)} (p : HalfspaceIdx V) :
    halfspaceFlip p ≠ p := by
  intro h
  have h2 := congrArg Prod.snd h
  cases hp : p.2 <;> simp [hp] at h2

/-- The vertex halfspace `{v ∈ V | v p.1 = p.2}` indexed by `p : HalfspaceIdx V`. -/
def cubeHalfspace (V : Set (H → Bool)) (p : HalfspaceIdx V) : Set (H → Bool) :=
  CubicalComplex.halfspace V p.1.1 p.2

lemma cubeHalfspace_def (V : Set (H → Bool)) (p : HalfspaceIdx V) :
    cubeHalfspace V p = CubicalComplex.halfspace V p.1.1 p.2 := by rfl

@[simp, grind =] lemma mem_cubeHalfspace_iff {V : Set (H → Bool)} {p : HalfspaceIdx V}
    {v : H → Bool} : v ∈ cubeHalfspace V p ↔ v ∈ V ∧ v p.1.1 = p.2 := by
  exact Iff.rfl

theorem cubeHalfspace_subset (V : Set (H → Bool)) (p : HalfspaceIdx V) :
    cubeHalfspace V p ⊆ V :=
  fun _ hv ↦ hv.1

theorem cubeHalfspace_disjoint_flip (V : Set (H → Bool)) (p : HalfspaceIdx V) :
    Disjoint (cubeHalfspace V p) (cubeHalfspace V (halfspaceFlip p)) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  simp only [mem_cubeHalfspace_iff, halfspaceFlip_fst, halfspaceFlip_snd] at hv₁ hv₂
  have hcontr : p.2 = !p.2 := hv₁.2.symm.trans hv₂.2
  cases hp : p.2 <;> simp [hp] at hcontr

theorem cubeHalfspace_union_flip (V : Set (H → Bool)) (p : HalfspaceIdx V) :
    cubeHalfspace V p ∪ cubeHalfspace V (halfspaceFlip p) = V := by
  ext v
  simp only [Set.mem_union, mem_cubeHalfspace_iff, halfspaceFlip_fst, halfspaceFlip_snd]
  constructor
  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  · intro hv
    cases p.2 <;> cases v p.1.1 <;> simp [hv]

theorem cubeHalfspace_nonempty (V : Set (H → Bool)) (p : HalfspaceIdx V) :
    (cubeHalfspace V p).Nonempty := by
  obtain ⟨u, hu, v, hv, hne⟩ := p.1.2
  cases hp : p.2 <;> cases hu' : u p.1.1 <;> cases hv' : v p.1.1
  · exact ⟨u, hu, by simp [hp, hu']⟩
  · exact ⟨u, hu, by simp [hp, hu']⟩
  · exact ⟨v, hv, by simp [hp, hv']⟩
  · exact absurd (hu'.trans hv'.symm) hne
  · exact absurd (hu'.trans hv'.symm) hne
  · exact ⟨v, hv, by simp [hp, hv']⟩
  · exact ⟨u, hu, by simp [hp, hu']⟩
  · exact ⟨u, hu, by simp [hp, hu']⟩

/-- The two-sided wall `{v ∈ V | v h = false}` vs `{v ∈ V | v h = true}` on `V` determined by an
active coordinate `h ∈ CubicalComplex.activeCoords V`. -/
def cubeWall (V : Set (H → Bool)) (h : CubicalComplex.activeCoords V) :
    Wallspace.HalfspacePair V where
  left := {v : V | v.1 h.1 = false}
  right := {v : V | v.1 h.1 = true}

lemma cubeWall_def (V : Set (H → Bool)) (h : CubicalComplex.activeCoords V) :
    cubeWall V h = ⟨{v : V | v.1 h.1 = false}, {v : V | v.1 h.1 = true}⟩ := by rfl

@[simp, grind =] lemma mem_cubeWall_left_iff {V : Set (H → Bool)}
    {h : CubicalComplex.activeCoords V} {v : V} :
    v ∈ (cubeWall V h).left ↔ v.1 h.1 = false := by exact Iff.rfl

@[simp, grind =] lemma mem_cubeWall_right_iff {V : Set (H → Bool)}
    {h : CubicalComplex.activeCoords V} {v : V} :
    v ∈ (cubeWall V h).right ↔ v.1 h.1 = true := by exact Iff.rfl

/-- The hyperplane wallspace of a median cube set `V ⊆ (H → Bool)` indexed by
`CubicalComplex.activeCoords V`. -/
def cubeWallspace (V : Set (H → Bool)) :
    Wallspace.IndexedWallspace V (CubicalComplex.activeCoords V) where
  wall := cubeWall V

lemma cubeWallspace_def (V : Set (H → Bool)) :
    cubeWallspace V = ⟨cubeWall V⟩ := by rfl

@[simp, grind =] lemma cubeWallspace_wall (V : Set (H → Bool))
    (h : CubicalComplex.activeCoords V) :
    (cubeWallspace V).wall h = cubeWall V h := by rfl

/-- A subset `S ⊆ HalfspaceIdx V` is **consistent** (`LeConte.tex:376-381`) if `p ∈ S → p* ∉ S`
and `p ⊆ q → p ∈ S → q ∈ S` (where `⊆` is inclusion of vertex halfspaces in `V`). -/
def IsConsistentHalfspaceSet (V : Set (H → Bool)) (S : Set (HalfspaceIdx V)) : Prop :=
  (∀ p ∈ S, halfspaceFlip p ∉ S) ∧
    ∀ ⦃p q : HalfspaceIdx V⦄, cubeHalfspace V p ⊆ cubeHalfspace V q → p ∈ S → q ∈ S

lemma isConsistentHalfspaceSet_def (V : Set (H → Bool)) (S : Set (HalfspaceIdx V)) :
    IsConsistentHalfspaceSet V S =
      ((∀ p ∈ S, halfspaceFlip p ∉ S) ∧
        ∀ ⦃p q : HalfspaceIdx V⦄, cubeHalfspace V p ⊆ cubeHalfspace V q → p ∈ S → q ∈ S) := by rfl

@[simp, grind =] lemma isConsistentHalfspaceSet_iff {V : Set (H → Bool)}
    {S : Set (HalfspaceIdx V)} :
    IsConsistentHalfspaceSet V S ↔
      (∀ p ∈ S, halfspaceFlip p ∉ S) ∧
        ∀ ⦃p q : HalfspaceIdx V⦄, cubeHalfspace V p ⊆ cubeHalfspace V q → p ∈ S → q ∈ S := by
  exact Iff.rfl

end Halfspaces

/-! ### The Roller compactification -/

section RollerDef

variable {H : Type*}

/-- The **Roller compactification** $\overline{X}$ of a median cube set `V ⊆ (H → Bool)`,
modeled as the topological closure of `V` inside the compact Hausdorff Tychonoff cube `H → Bool`
(`LeConte.tex:234`). -/
@[ext] structure Roller (V : Set (H → Bool)) where
  /-- Underlying coordinate map `H → Bool`. -/
  toFun : H → Bool
  /-- Membership in the closure of `V` in `H → Bool`. -/
  mem_closure' : toFun ∈ _root_.closure V

instance instCoeFunRoller {V : Set (H → Bool)} : CoeFun (Roller V) (fun _ ↦ H → Bool) where
  coe := Roller.toFun

@[simp] lemma roller_coe_mk_apply {V : Set (H → Bool)} (f : H → Bool)
    (hf : f ∈ _root_.closure V) (h : H) : (⟨f, hf⟩ : Roller V) h = f h := by rfl

lemma roller_coe_mk {V : Set (H → Bool)} (f : H → Bool)
    (hf : f ∈ _root_.closure V) : ⇑(⟨f, hf⟩ : Roller V) = f := by rfl

theorem roller_mem_closure {V : Set (H → Bool)} (u : Roller V) :
    (u : H → Bool) ∈ _root_.closure V := u.mem_closure'

theorem roller_toFun_injective {V : Set (H → Bool)} :
    Function.Injective (Roller.toFun : Roller V → H → Bool) :=
  fun _ _ h ↦ Roller.ext h

/-- Product-induced compact Hausdorff totally disconnected topology on `Roller V`. -/
instance instTopologicalSpaceRoller {V : Set (H → Bool)} : TopologicalSpace (Roller V) :=
  TopologicalSpace.induced Roller.toFun inferInstance

theorem isInducing_rollerToFun {V : Set (H → Bool)} :
    Topology.IsInducing (Roller.toFun : Roller V → H → Bool) := ⟨rfl⟩

theorem isEmbedding_rollerToFun {V : Set (H → Bool)} :
    Topology.IsEmbedding (Roller.toFun : Roller V → H → Bool) :=
  ⟨isInducing_rollerToFun, roller_toFun_injective⟩

theorem isClosedEmbedding_rollerToFun {V : Set (H → Bool)} :
    Topology.IsClosedEmbedding (Roller.toFun : Roller V → H → Bool) where
  toIsEmbedding := isEmbedding_rollerToFun
  isClosed_range := by
    have hr : Set.range (Roller.toFun : Roller V → H → Bool) = _root_.closure V := by
      ext f
      exact ⟨by rintro ⟨u, rfl⟩; exact u.mem_closure', fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
    rw [hr]
    exact isClosed_closure

instance instT2SpaceRoller {V : Set (H → Bool)} : T2Space (Roller V) :=
  isEmbedding_rollerToFun.t2Space

instance instCompactSpaceRoller {V : Set (H → Bool)} : CompactSpace (Roller V) :=
  isClosedEmbedding_rollerToFun.compactSpace

instance instTotallyDisconnectedSpaceRoller {V : Set (H → Bool)} :
    TotallyDisconnectedSpace (Roller V) :=
  isEmbedding_rollerToFun.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- Canonical Borel `MeasurableSpace` on `Roller V` ensuring `BorelSpace (Roller V)` even when
`H` is uncountable. -/
instance instMeasurableSpaceRoller {V : Set (H → Bool)} : MeasurableSpace (Roller V) :=
  borel (Roller V)

instance instBorelSpaceRoller {V : Set (H → Bool)} : BorelSpace (Roller V) := ⟨rfl⟩

instance instNonemptyRoller {V : Set (H → Bool)} [Nonempty V] : Nonempty (Roller V) :=
  let ⟨v⟩ := ‹Nonempty V›
  ⟨⟨v.1, subset_closure v.2⟩⟩

theorem nonempty_roller_iff {V : Set (H → Bool)} : Nonempty (Roller V) ↔ V.Nonempty := by
  constructor
  · rintro ⟨u⟩
    exact closure_nonempty_iff.mp ⟨u.1, u.mem_closure'⟩
  · rintro ⟨v, hv⟩
    exact ⟨⟨v, subset_closure hv⟩⟩

/-- Canonical inclusion `V → Roller V` of vertices into the Roller compactification. -/
def rollerIncl {V : Set (H → Bool)} (v : V) : Roller V :=
  ⟨v.1, subset_closure v.2⟩

lemma rollerIncl_def {V : Set (H → Bool)} (v : V) :
    rollerIncl v = ⟨v.1, subset_closure v.2⟩ := by rfl

@[simp, grind =] lemma rollerIncl_apply {V : Set (H → Bool)} (v : V) (h : H) :
    rollerIncl v h = v.1 h := by rfl

theorem rollerIncl_injective {V : Set (H → Bool)} :
    Function.Injective (rollerIncl (V := V)) :=
  fun _ _ h ↦ Subtype.ext (funext fun k ↦ congrArg (fun u : Roller V ↦ u k) h)

theorem denseRange_rollerIncl {V : Set (H → Bool)} :
    DenseRange (rollerIncl (V := V)) := by
  intro u
  have himg : Set.range (Roller.toFun ∘ rollerIncl (V := V)) = V := by
    ext f
    exact ⟨by rintro ⟨⟨v, hv⟩, rfl⟩; exact hv, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  have hcl : (u : H → Bool) ∈
      _root_.closure (Roller.toFun '' Set.range (rollerIncl (V := V))) := by
    rw [← Set.range_comp, himg]
    exact u.mem_closure'
  rw [isInducing_rollerToFun.closure_eq_preimage_closure_image]
  exact hcl

private lemma continuous_subcubeMedian :
    Continuous (fun p : (H → Bool) × (H → Bool) × (H → Bool) ↦
      Subcube.median p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun h ↦ ?_
  have h1 : Continuous (fun p : (H → Bool) × (H → Bool) × (H → Bool) ↦ p.1 h) :=
    (continuous_apply h).comp continuous_fst
  have h2 : Continuous (fun p : (H → Bool) × (H → Bool) × (H → Bool) ↦ p.2.1 h) :=
    (continuous_apply h).comp (continuous_fst.comp continuous_snd)
  have h3 : Continuous (fun p : (H → Bool) × (H → Bool) × (H → Bool) ↦ p.2.2 h) :=
    (continuous_apply h).comp (continuous_snd.comp continuous_snd)
  have hmed : Continuous (fun t : Bool × Bool × Bool ↦ Bool.median3 t.1 t.2.1 t.2.2) :=
    continuous_of_discreteTopology
  exact hmed.comp (h1.prodMk (h2.prodMk h3))

theorem isMedianClosed_closure {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] :
    Subcube.IsMedianClosed (_root_.closure V) := by
  intro x y z hx hy hz
  have hmaps : Set.MapsTo
      (fun p : (H → Bool) × (H → Bool) × (H → Bool) ↦ Subcube.median p.1 p.2.1 p.2.2)
      (V ×ˢ (V ×ˢ V)) V := by
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩
    exact CubicalComplex.IsMedianCubeSet.isMedianClosed ha hb hc
  have hmem : ((x, y, z) : (H → Bool) × (H → Bool) × (H → Bool)) ∈
      _root_.closure (V ×ˢ (V ×ˢ V)) := by
    rw [closure_prod_eq, closure_prod_eq]
    exact ⟨hx, hy, hz⟩
  exact hmaps.closure continuous_subcubeMedian hmem

/-- Coordinatewise Boolean median algebra structure on `Roller V`. -/
instance instMedianAlgebraRoller {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] :
    MedianAlgebra (Roller V) where
  median x y z := ⟨Subcube.median x y z, isMedianClosed_closure x.2 y.2 z.2⟩
  median_comm_right x y z := Roller.ext (Subcube.median_comm_right x y z)
  median_comm_left x y z := Roller.ext (Subcube.median_comm_left x y z)
  median_self_left x y := Roller.ext (Subcube.median_self_left x y)
  median_distrib x y z u v := Roller.ext (by
    ext h
    exact MedianAlgebra.median_distrib (x h) (y h) (z h) (u h) (v h))

@[simp, grind =] theorem roller_median_apply {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] (x y z : Roller V) (h : H) :
    MedianAlgebra.median x y z h = Bool.median3 (x h) (y h) (z h) := by rfl

/-- The median operation on `Roller V` is jointly continuous. -/
instance instContinuousMedianRoller {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] :
    MedianAlgebra.ContinuousMedian (Roller V) where
  continuous_median := by
    rw [isInducing_rollerToFun.continuous_iff]
    exact continuous_subcubeMedian.comp
      ((isInducing_rollerToFun.continuous.comp continuous_fst).prodMk
        ((isInducing_rollerToFun.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (isInducing_rollerToFun.continuous.comp (continuous_snd.comp continuous_snd))))

/-- Canonical extension of the halfspace `p : HalfspaceIdx V` to a clopen subset of `Roller V`. -/
def rollerHalfspace (V : Set (H → Bool)) (p : HalfspaceIdx V) : Set (Roller V) :=
  {u : Roller V | u p.1.1 = p.2}

lemma rollerHalfspace_def (V : Set (H → Bool)) (p : HalfspaceIdx V) :
    rollerHalfspace V p = {u : Roller V | u p.1.1 = p.2} := by rfl

@[simp, grind =] lemma mem_rollerHalfspace_iff {V : Set (H → Bool)} {p : HalfspaceIdx V}
    {u : Roller V} : u ∈ rollerHalfspace V p ↔ u p.1.1 = p.2 := by exact Iff.rfl

@[simp] lemma rollerHalfspace_flip_eq_compl (V : Set (H → Bool)) (p : HalfspaceIdx V) :
    rollerHalfspace V (halfspaceFlip p) = (rollerHalfspace V p)ᶜ := by
  ext u
  simp only [mem_rollerHalfspace_iff, halfspaceFlip_fst, halfspaceFlip_snd, Set.mem_compl_iff]
  cases p.2 <;> cases u p.1.1 <;> simp

theorem isClopen_rollerHalfspace (V : Set (H → Bool)) (p : HalfspaceIdx V) :
    IsClopen (rollerHalfspace V p) := by
  have heq : rollerHalfspace V p = (fun u : Roller V ↦ u p.1.1) ⁻¹' {p.2} := by rfl
  rw [heq]
  exact (isClopen_discrete {p.2}).preimage
    ((continuous_apply p.1.1).comp isInducing_rollerToFun.continuous)

theorem measurableSet_rollerHalfspace (V : Set (H → Bool)) (p : HalfspaceIdx V) :
    MeasurableSet (rollerHalfspace V p) :=
  (isClopen_rollerHalfspace V p).isOpen.measurableSet

theorem rollerIncl_mem_rollerHalfspace_iff {V : Set (H → Bool)} {p : HalfspaceIdx V} {v : V} :
    rollerIncl v ∈ rollerHalfspace V p ↔ v.1 ∈ cubeHalfspace V p := by
  simp [v.2]

theorem rollerHalfspace_subset_iff {V : Set (H → Bool)} {p q : HalfspaceIdx V} :
    rollerHalfspace V p ⊆ rollerHalfspace V q ↔ cubeHalfspace V p ⊆ cubeHalfspace V q := by
  constructor
  · intro hsub v hv
    refine ⟨hv.1, ?_⟩
    have hv' : (⟨v, hv.1⟩ : V).1 ∈ cubeHalfspace V p := hv
    exact (rollerIncl_mem_rollerHalfspace_iff.mp
      (hsub (rollerIncl_mem_rollerHalfspace_iff.mpr hv'))).2
  · intro hsub u hu
    by_contra hnot
    have hopen : IsOpen (rollerHalfspace V p ∩ (rollerHalfspace V q)ᶜ) :=
      (isClopen_rollerHalfspace V p).isOpen.inter (isClopen_rollerHalfspace V q).compl.isOpen
    obtain ⟨v, hvp, hvq⟩ :=
      denseRange_rollerIncl.exists_mem_open hopen ⟨u, hu, hnot⟩
    have hv_in : v.1 ∈ cubeHalfspace V p := rollerIncl_mem_rollerHalfspace_iff.mp hvp
    exact hvq (rollerIncl_mem_rollerHalfspace_iff.mpr (hsub hv_in))

theorem isHalfSpace_rollerHalfspace {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (p : HalfspaceIdx V) : MedianAlgebra.IsHalfSpace (rollerHalfspace V p) := by
  obtain ⟨u, hu⟩ := cubeHalfspace_nonempty V p
  obtain ⟨w, hw⟩ := cubeHalfspace_nonempty V (halfspaceFlip p)
  refine ⟨⟨rollerIncl ⟨u, hu.1⟩, hu.2⟩, ⟨rollerIncl ⟨w, hw.1⟩, ?_⟩, ?_, ?_⟩
  · rw [← rollerHalfspace_flip_eq_compl]
    exact rollerIncl_mem_rollerHalfspace_iff.mpr hw
  · intro x hx y hy z hz
    have hzk := congrArg (fun a : Roller V ↦ a p.1.1) (MedianAlgebra.mem_interval_iff.mp hz)
    rw [roller_median_apply] at hzk
    rw [mem_rollerHalfspace_iff] at hx hy ⊢
    rw [hx, hy, Bool.median3_self_left] at hzk
    exact hzk.symm
  · intro x hx y hy z hz
    have hzk := congrArg (fun a : Roller V ↦ a p.1.1) (MedianAlgebra.mem_interval_iff.mp hz)
    rw [roller_median_apply] at hzk
    rw [← rollerHalfspace_flip_eq_compl, mem_rollerHalfspace_iff,
      halfspaceFlip_fst, halfspaceFlip_snd] at hx hy ⊢
    rw [hx, hy, Bool.median3_self_left] at hzk
    exact hzk.symm

/-- The ultrafilter of halfspaces containing `u : Roller V` (`LeConte.tex:228`). -/
def rollerHalfspacesOf {V : Set (H → Bool)} (u : Roller V) : Set (HalfspaceIdx V) :=
  {p : HalfspaceIdx V | u ∈ rollerHalfspace V p}

lemma rollerHalfspacesOf_def {V : Set (H → Bool)} (u : Roller V) :
    rollerHalfspacesOf u = {p : HalfspaceIdx V | u ∈ rollerHalfspace V p} := by rfl

@[simp, grind =] lemma mem_rollerHalfspacesOf_iff {V : Set (H → Bool)} {u : Roller V}
    {p : HalfspaceIdx V} : p ∈ rollerHalfspacesOf u ↔ u ∈ rollerHalfspace V p := by
  exact Iff.rfl

/-- Extended wall-separation distance between points of `Roller V` in `ℕ∞`. -/
noncomputable def rollerDist {V : Set (H → Bool)} (u v : Roller V) : ℕ∞ :=
  Set.encard {h : CubicalComplex.activeCoords V | u h.1 ≠ v h.1}

lemma rollerDist_def {V : Set (H → Bool)} (u v : Roller V) :
    rollerDist u v = Set.encard {h : CubicalComplex.activeCoords V | u h.1 ≠ v h.1} := by rfl

@[simp] theorem rollerDist_self {V : Set (H → Bool)} (u : Roller V) : rollerDist u u = 0 := by
  simp [rollerDist_def]

theorem rollerDist_comm {V : Set (H → Bool)} (u v : Roller V) :
    rollerDist u v = rollerDist v u := by
  have heq : {h : CubicalComplex.activeCoords V | u h.1 ≠ v h.1} =
      {h : CubicalComplex.activeCoords V | v h.1 ≠ u h.1} := by
    ext h; exact ne_comm
  rw [rollerDist_def, rollerDist_def, heq]

theorem eq_on_inactive_of_mem_closure {V : Set (H → Bool)} {k : H}
    (hk : k ∉ CubicalComplex.activeCoords V) {a b : H → Bool}
    (ha : a ∈ _root_.closure V) (hb : b ∈ _root_.closure V) : a k = b k := by
  have hmeet (x : H → Bool) (hx : x ∈ _root_.closure V) : ∃ w ∈ V, w k = x k := by
    have hopen : IsOpen ((fun w : H → Bool ↦ w k) ⁻¹' {x k}) :=
      (isOpen_discrete {x k}).preimage (continuous_apply k)
    obtain ⟨w, hwk, hwV⟩ :=
      mem_closure_iff.mp hx ((fun w : H → Bool ↦ w k) ⁻¹' {x k}) hopen rfl
    exact ⟨w, hwV, hwk⟩
  obtain ⟨wa, hwa, heqa⟩ := hmeet a ha
  obtain ⟨wb, hwb, heqb⟩ := hmeet b hb
  by_contra hne
  exact hk ⟨wa, hwa, wb, hwb, by rw [heqa, heqb]; exact hne⟩

theorem rollerDist_eq_zero_iff {V : Set (H → Bool)} (u v : Roller V) :
    rollerDist u v = 0 ↔ u = v := by
  constructor
  · intro h0
    rw [rollerDist_def, Set.encard_eq_zero] at h0
    ext k
    by_cases hk : k ∈ CubicalComplex.activeCoords V
    · by_contra hne
      have : (⟨k, hk⟩ : CubicalComplex.activeCoords V) ∈
          {h : CubicalComplex.activeCoords V | u h.1 ≠ v h.1} := hne
      rw [h0] at this; exact this
    · exact eq_on_inactive_of_mem_closure hk u.mem_closure' v.mem_closure'
  · rintro rfl; exact rollerDist_self u

theorem rollerDist_triangle {V : Set (H → Bool)} (u v w : Roller V) :
    rollerDist u w ≤ rollerDist u v + rollerDist v w := by
  have hsub : {h : CubicalComplex.activeCoords V | u h.1 ≠ w h.1} ⊆
      {h : CubicalComplex.activeCoords V | u h.1 ≠ v h.1} ∪
      {h : CubicalComplex.activeCoords V | v h.1 ≠ w h.1} := by
    intro h huw
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact huw (hnot.1.trans hnot.2)
  exact (Set.encard_mono hsub).trans (Set.encard_union_le _ _)

theorem rollerDist_rollerIncl {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] (u v : V) :
    rollerDist (rollerIncl u) (rollerIncl v) = (CubicalComplex.diffSet u.1 v.1).ncard := by
  let A : Set (CubicalComplex.activeCoords V) := {h | u.1 h.1 ≠ v.1 h.1}
  have heq : (Subtype.val '' A) = CubicalComplex.diffSet u.1 v.1 := by
    ext k
    simp only [A, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists,
      CubicalComplex.mem_diffSet_iff]
    exact ⟨by rintro ⟨h, _, hne, rfl⟩; exact hne,
      fun hne ↦ ⟨k, ⟨u.1, u.2, v.1, v.2, hne⟩, hne, rfl⟩⟩
  have hA : {h : CubicalComplex.activeCoords V | rollerIncl u h.1 ≠ rollerIncl v h.1} = A := by
    ext h; simp [A]
  rw [rollerDist_def, hA, ← Subtype.val_injective.encard_image A, heq]
  exact ((CubicalComplex.IsMedianCubeSet.finite_diffSet u.2 v.2).cast_ncard_eq).symm

/-- Extended metric $d(S, T) = \frac{1}{2} |S \triangle T| \in [0, \infty]$ on $2^{\mathfrak{H}}$
(`LeConte.tex:231`). -/
noncomputable def halfspaceExtendedDist {V : Set (H → Bool)}
    (S T : Set (HalfspaceIdx V)) : ℝ≥0∞ :=
  ((Set.encard (symmDiff S T) : ℕ∞) : ℝ≥0∞) / 2

lemma halfspaceExtendedDist_def {V : Set (H → Bool)} (S T : Set (HalfspaceIdx V)) :
    halfspaceExtendedDist S T = ((Set.encard (symmDiff S T) : ℕ∞) : ℝ≥0∞) / 2 := by rfl

theorem halfspaceExtendedDist_rollerHalfspacesOf {V : Set (H → Bool)} (u v : Roller V) :
    halfspaceExtendedDist (rollerHalfspacesOf u) (rollerHalfspacesOf v) =
      (rollerDist u v : ℝ≥0∞) := by
  let A : Set (CubicalComplex.activeCoords V) := {h | u h.1 ≠ v h.1}
  let fF : CubicalComplex.activeCoords V → HalfspaceIdx V := fun h ↦ (h, false)
  let fT : CubicalComplex.activeCoords V → HalfspaceIdx V := fun h ↦ (h, true)
  have hfF : Function.Injective fF := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hfT : Function.Injective fT := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hdisj : Disjoint (fF '' A) (fT '' A) := by
    rw [Set.disjoint_left]
    rintro p ⟨_, _, rfl⟩ ⟨_, _, h⟩
    exact Bool.false_ne_true (congrArg Prod.snd h).symm
  have hunion : symmDiff (rollerHalfspacesOf u) (rollerHalfspacesOf v) =
      (fF '' A) ∪ (fT '' A) := by
    ext ⟨h, b⟩
    simp only [Set.mem_symmDiff, mem_rollerHalfspacesOf_iff, mem_rollerHalfspace_iff,
      Set.mem_union, Set.mem_image, A, Set.mem_ofPred_eq, fF, fT]
    cases hu : u h.1 <;> cases hv : v h.1 <;> cases b <;> simp [hu, hv]
  have hcard : Set.encard (symmDiff (rollerHalfspacesOf u) (rollerHalfspacesOf v)) =
      2 * rollerDist u v := by
    rw [hunion, Set.encard_union_eq hdisj, hfF.encard_image A,
      hfT.encard_image A, rollerDist_def, ← two_mul]
  rw [halfspaceExtendedDist_def, hcard]
  cases hd : rollerDist u v with
  | top => simp [ENNReal.div_eq_top]
  | coe n =>
    simp only [ENat.toENNReal_mul, ENat.toENNReal_ofNat, ENat.toENNReal_coe]
    rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

end RollerDef

/-! ### Dimension, intervals, and separating halfspaces -/

section DimAndIntervals

variable {H : Type*}

/-- `V` contains an embedded `d`-dimensional subcube (`LeConte.tex:301`). -/
def SubcubeIn (V : Set (H → Bool)) (d : ℕ) : Prop :=
  ∃ c : Subcube H, c.IsFiniteDim ∧ c.verts ⊆ V ∧ c.dim = d

lemma subcubeIn_def (V : Set (H → Bool)) (d : ℕ) :
    SubcubeIn V d = (∃ c : Subcube H, c.IsFiniteDim ∧ c.verts ⊆ V ∧ c.dim = d) := by rfl

@[simp, grind =] lemma subcubeIn_iff {V : Set (H → Bool)} {d : ℕ} :
    SubcubeIn V d ↔ ∃ c : Subcube H, c.IsFiniteDim ∧ c.verts ⊆ V ∧ c.dim = d := by
  exact Iff.rfl

/-- `V` has cube dimension at most `D`. -/
def HasDimAtMost (V : Set (H → Bool)) (D : ℕ) : Prop :=
  ∀ d : ℕ, SubcubeIn V d → d ≤ D

lemma hasDimAtMost_def (V : Set (H → Bool)) (D : ℕ) :
    HasDimAtMost V D = (∀ d : ℕ, SubcubeIn V d → d ≤ D) := by rfl

@[simp, grind =] lemma hasDimAtMost_iff {V : Set (H → Bool)} {D : ℕ} :
    HasDimAtMost V D ↔ ∀ d : ℕ, SubcubeIn V d → d ≤ D := by exact Iff.rfl

/-- `V` is finite-dimensional (`∃ D, HasDimAtMost V D`). -/
def IsFiniteDimCubeSet (V : Set (H → Bool)) : Prop :=
  ∃ D : ℕ, HasDimAtMost V D

lemma isFiniteDimCubeSet_def (V : Set (H → Bool)) :
    IsFiniteDimCubeSet V = (∃ D : ℕ, HasDimAtMost V D) := by rfl

@[simp, grind =] lemma isFiniteDimCubeSet_iff {V : Set (H → Bool)} :
    IsFiniteDimCubeSet V ↔ ∃ D : ℕ, HasDimAtMost V D := by exact Iff.rfl

/-- The median interval $\mathcal{I}(x, y)$ in `Roller V`. -/
def rollerInterval {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (x y : Roller V) : Set (Roller V) :=
  MedianAlgebra.interval x y

lemma rollerInterval_def {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (x y : Roller V) : rollerInterval x y = MedianAlgebra.interval x y := by rfl

@[simp, grind =] lemma mem_rollerInterval_iff {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {x y z : Roller V} :
    z ∈ rollerInterval x y ↔ MedianAlgebra.median x y z = z := by exact Iff.rfl

theorem left_mem_rollerInterval {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (x y : Roller V) : x ∈ rollerInterval x y :=
  MedianAlgebra.left_mem_interval x y

theorem right_mem_rollerInterval {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (x y : Roller V) : y ∈ rollerInterval x y :=
  MedianAlgebra.right_mem_interval x y

theorem rollerInterval_comm {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (x y : Roller V) : rollerInterval x y = rollerInterval y x :=
  MedianAlgebra.interval_comm x y

theorem isClosed_rollerInterval {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (x y : Roller V) : IsClosed (rollerInterval x y) :=
  MedianAlgebra.isClosed_interval x y

theorem isCompact_rollerInterval {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (x y : Roller V) : IsCompact (rollerInterval x y) :=
  (isClosed_rollerInterval x y).isCompact

/-- Halfspace characterization (`LeConte.tex:324`): `z ∈ rollerInterval x y` iff `z` belongs to
every halfspace containing both `x` and `y`. -/
theorem mem_rollerInterval_iff_forall_halfspace {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {x y z : Roller V} :
    z ∈ rollerInterval x y ↔
      ∀ p : HalfspaceIdx V, x ∈ rollerHalfspace V p → y ∈ rollerHalfspace V p →
        z ∈ rollerHalfspace V p := by
  constructor
  · intro hz p hx hy
    have hmed := congrArg (fun a : Roller V ↦ a p.1.1) (mem_rollerInterval_iff.mp hz)
    rw [roller_median_apply] at hmed
    rw [mem_rollerHalfspace_iff] at hx hy ⊢
    rw [hx, hy, Bool.median3_self_left] at hmed
    exact hmed.symm
  · intro hforall
    rw [mem_rollerInterval_iff]
    ext k
    rw [roller_median_apply]
    by_cases hk : k ∈ CubicalComplex.activeCoords V
    · by_cases hxy : x k = y k
      · have hx : x ∈ rollerHalfspace V (⟨k, hk⟩, x k) := by
          simp [mem_rollerHalfspace_iff]
        have hy : y ∈ rollerHalfspace V (⟨k, hk⟩, x k) := by
          simp [mem_rollerHalfspace_iff, hxy]
        have hz : z ∈ rollerHalfspace V (⟨k, hk⟩, x k) := hforall _ hx hy
        rw [mem_rollerHalfspace_iff] at hz
        dsimp only at hz
        rw [hxy, hz, Bool.median3_self_left]
        exact hxy.symm
      · cases hx' : x k <;> cases hy' : y k <;> simp_all
    · have hzx : z k = x k := eq_on_inactive_of_mem_closure hk z.mem_closure' x.mem_closure'
      have hyx : y k = x k := eq_on_inactive_of_mem_closure hk y.mem_closure' x.mem_closure'
      rw [hzx, hyx, Bool.median3_self_left]

/-- Halfspaces $\mathfrak{H}_I$ separating at least two points of `I ⊆ Roller V`
(`LeConte.tex:318`). -/
def sepHalfspaces (V : Set (H → Bool)) (I : Set (Roller V)) : Set (HalfspaceIdx V) :=
  {p | (rollerHalfspace V p ∩ I).Nonempty ∧ (rollerHalfspace V (halfspaceFlip p) ∩ I).Nonempty}

lemma sepHalfspaces_def (V : Set (H → Bool)) (I : Set (Roller V)) :
    sepHalfspaces V I =
      {p | (rollerHalfspace V p ∩ I).Nonempty ∧
        (rollerHalfspace V (halfspaceFlip p) ∩ I).Nonempty} := by rfl

/-- Halfspaces $\mathfrak{H}_I^+$ containing all of `I ⊆ Roller V` (`LeConte.tex:320`). -/
def containingHalfspaces (V : Set (H → Bool)) (I : Set (Roller V)) : Set (HalfspaceIdx V) :=
  {p | I ⊆ rollerHalfspace V p}

lemma containingHalfspaces_def (V : Set (H → Bool)) (I : Set (Roller V)) :
    containingHalfspaces V I = {p | I ⊆ rollerHalfspace V p} := by rfl

/-- Halfspaces $\mathfrak{H}_I^-$ disjoint from `I ⊆ Roller V` (`LeConte.tex:320`). -/
def disjointHalfspaces (V : Set (H → Bool)) (I : Set (Roller V)) : Set (HalfspaceIdx V) :=
  {p | Disjoint (rollerHalfspace V p) I}

lemma disjointHalfspaces_def (V : Set (H → Bool)) (I : Set (Roller V)) :
    disjointHalfspaces V I = {p | Disjoint (rollerHalfspace V p) I} := by rfl

@[simp, grind =] lemma mem_sepHalfspaces_iff {V : Set (H → Bool)} {I : Set (Roller V)}
    {p : HalfspaceIdx V} :
    p ∈ sepHalfspaces V I ↔
      (rollerHalfspace V p ∩ I).Nonempty ∧
      (rollerHalfspace V (halfspaceFlip p) ∩ I).Nonempty := by exact Iff.rfl

@[simp, grind =] lemma mem_containingHalfspaces_iff {V : Set (H → Bool)} {I : Set (Roller V)}
    {p : HalfspaceIdx V} :
    p ∈ containingHalfspaces V I ↔ I ⊆ rollerHalfspace V p := by exact Iff.rfl

@[simp, grind =] lemma mem_disjointHalfspaces_iff {V : Set (H → Bool)} {I : Set (Roller V)}
    {p : HalfspaceIdx V} :
    p ∈ disjointHalfspaces V I ↔ Disjoint (rollerHalfspace V p) I := by exact Iff.rfl

/-- `I ⊆ Roller V` is an **interval** if `I = rollerInterval x y` for some `x, y : Roller V`. -/
def IsRollerInterval {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (I : Set (Roller V)) : Prop :=
  ∃ x y : Roller V, I = rollerInterval x y

lemma isRollerInterval_def {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (I : Set (Roller V)) : IsRollerInterval I = (∃ x y : Roller V, I = rollerInterval x y) := by
  rfl

@[simp, grind =] lemma isRollerInterval_iff {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {I : Set (Roller V)} :
    IsRollerInterval I ↔ ∃ x y : Roller V, I = rollerInterval x y := by exact Iff.rfl

/-- The set of endpoints of `I ⊆ Roller V` (`LeConte.tex:324, 336`). -/
def rollerEndpoints {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (I : Set (Roller V)) : Set (Roller V) :=
  {x ∈ I | ∃ y ∈ I, I = rollerInterval x y}

lemma rollerEndpoints_def {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (I : Set (Roller V)) :
    rollerEndpoints I = {x ∈ I | ∃ y ∈ I, I = rollerInterval x y} := by rfl

@[simp, grind =] lemma mem_rollerEndpoints_iff {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {I : Set (Roller V)} {x : Roller V} :
    x ∈ rollerEndpoints I ↔ x ∈ I ∧ ∃ y ∈ I, I = rollerInterval x y := by exact Iff.rfl

end DimAndIntervals

/-! ### Equivariant Hamming-isometric group actions on `Roller V` and `HalfspaceIdx V` -/

section GroupActions

variable {Γ H : Type*} [Group Γ] {V : Set (H → Bool)}

/-- A `MulAction Γ V` acts by **Hamming isometries** on `V` if every `g : Γ` preserves the
combinatorial Hamming distance `(CubicalComplex.diffSet u.1 v.1).ncard`. -/
def IsHammingAction (Γ : Type*) [Monoid Γ] {H : Type*} (V : Set (H → Bool))
    [MulAction Γ V] : Prop :=
  ∀ (g : Γ) (u v : V),
    (CubicalComplex.diffSet (g • u).1 (g • v).1).ncard =
      (CubicalComplex.diffSet u.1 v.1).ncard

lemma isHammingAction_def (Γ : Type*) [Monoid Γ] {H : Type*} (V : Set (H → Bool))
    [MulAction Γ V] :
    IsHammingAction Γ V =
      (∀ (g : Γ) (u v : V),
        (CubicalComplex.diffSet (g • u).1 (g • v).1).ncard =
          (CubicalComplex.diffSet u.1 v.1).ncard) := by rfl

@[simp, grind =] lemma isHammingAction_iff {Γ : Type*} [Monoid Γ] {H : Type*}
    {V : Set (H → Bool)} [MulAction Γ V] :
    IsHammingAction Γ V ↔
      ∀ (g : Γ) (u v : V),
        (CubicalComplex.diffSet (g • u).1 (g • v).1).ncard =
          (CubicalComplex.diffSet u.1 v.1).ncard := by exact Iff.rfl

private lemma signedPerm_unique_local [CubicalComplex.IsMedianCubeSet V] (f : V ≃ V)
    (σ₁ σ₂ : CubicalComplex.activeCoords V ≃ CubicalComplex.activeCoords V)
    (ε₁ ε₂ : CubicalComplex.activeCoords V → Bool)
    (h₁ : ∀ (v : H → Bool) (hv : v ∈ V) (h : CubicalComplex.activeCoords V),
      (f ⟨v, hv⟩).1 (σ₁ h).1 = xor (v h.1) (ε₁ h))
    (h₂ : ∀ (v : H → Bool) (hv : v ∈ V) (h : CubicalComplex.activeCoords V),
      (f ⟨v, hv⟩).1 (σ₂ h).1 = xor (v h.1) (ε₂ h)) :
    σ₁ = σ₂ ∧ ε₁ = ε₂ := by
  have hσ : σ₁ = σ₂ := by
    ext1 h
    obtain ⟨u, hu⟩ := CubicalComplex.nonempty_carrier_of_mem_activeCoords h.2
    let k := σ₂.symm (σ₁ h)
    have hk_eq : k = h := by
      by_contra hne
      have hk1 := h₂ u hu.1 k
      have hk2 := h₂ (CubicalComplex.flipCoord u h.1) hu.2.2 k
      have hflip_k : CubicalComplex.flipCoord u h.1 k.1 = u k.1 :=
        CubicalComplex.flipCoord_ne u fun heq ↦ hne (Subtype.ext heq)
      have hσ2k : (σ₂ k).1 = (σ₁ h).1 := congrArg Subtype.val (σ₂.apply_symm_apply (σ₁ h))
      rw [hflip_k] at hk2
      have hsame : (f ⟨CubicalComplex.flipCoord u h.1, hu.2.2⟩).1 (σ₁ h).1 =
          (f ⟨u, hu.1⟩).1 (σ₁ h).1 := by
        rw [← hσ2k, hk2, hk1]
      have hdiff1 := h₁ u hu.1 h
      have hdiff2 := h₁ (CubicalComplex.flipCoord u h.1) hu.2.2 h
      rw [CubicalComplex.flipCoord_self] at hdiff2
      rw [hdiff1, hdiff2] at hsame
      cases hu0 : u h.1 <;> cases hε0 : ε₁ h <;> simp [hu0, hε0] at hsame
    exact (Equiv.eq_symm_apply σ₂).mp hk_eq.symm |>.symm
  subst hσ
  refine ⟨rfl, funext fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := CubicalComplex.nonempty_carrier_of_mem_activeCoords h.2
  have heq := (h₁ u hu.1 h).symm.trans (h₂ u hu.1 h)
  exact Bool.xor_right_inj.mp heq

private noncomputable def actPerm [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) :
    CubicalComplex.activeCoords V ≃ CubicalComplex.activeCoords V :=
  (exists_signedPerm_of_hammingIso (MulAction.toPerm g)
    (hact g)).choose

private noncomputable def actSign [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) : CubicalComplex.activeCoords V → Bool :=
  (exists_signedPerm_of_hammingIso (MulAction.toPerm g)
    (hact g)).choose_spec.choose

private lemma actPerm_spec [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (v : H → Bool) (hv : v ∈ V)
    (h : CubicalComplex.activeCoords V) :
    (g • (⟨v, hv⟩ : V)).1 (actPerm hact g h).1 = xor (v h.1) (actSign hact g h) :=
  (exists_signedPerm_of_hammingIso (MulAction.toPerm g)
    (hact g)).choose_spec.choose_spec v hv h

private noncomputable def actFun [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (f : H → Bool) : H → Bool :=
  fun k ↦
    @dite _ (k ∈ CubicalComplex.activeCoords V) (Classical.propDecidable _)
      (fun hk ↦ xor (f ((actPerm hact g).symm ⟨k, hk⟩).1)
        (actSign hact g ((actPerm hact g).symm ⟨k, hk⟩)))
      (fun _ ↦ f k)

private lemma continuous_actFun [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) : Continuous (actFun hact g) := by
  refine continuous_pi fun k ↦ ?_
  dsimp only [actFun]
  split_ifs with hk
  · have hxor :
        Continuous (fun t : Bool ↦ xor t (actSign hact g ((actPerm hact g).symm ⟨k, hk⟩))) :=
      continuous_of_discreteTopology
    exact hxor.comp (continuous_apply ((actPerm hact g).symm ⟨k, hk⟩).1)
  · exact continuous_apply k

private lemma actFun_mem_V [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) {v : H → Bool} (hv : v ∈ V) :
    actFun hact g v = (g • (⟨v, hv⟩ : V)).1 := by
  ext k
  dsimp only [actFun]
  split_ifs with hk
  · let h := (actPerm hact g).symm ⟨k, hk⟩
    have hσh : (actPerm hact g h).1 = k :=
      congrArg Subtype.val ((actPerm hact g).apply_symm_apply ⟨k, hk⟩)
    have hs := actPerm_spec hact g v hv h
    rw [hσh] at hs
    exact hs.symm
  · by_contra hne
    exact hk ⟨v, hv, (g • (⟨v, hv⟩ : V)).1, (g • (⟨v, hv⟩ : V)).2, hne⟩

/-- Action of `g : Γ` on `Roller V` induced by a Hamming-isometric `MulAction Γ V`. -/
noncomputable def rollerSMul [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (u : Roller V) : Roller V where
  toFun := actFun hact g u
  mem_closure' := by
    have hmaps : Set.MapsTo (actFun hact g) V V := fun v hv ↦ by
      rw [actFun_mem_V hact g hv]; exact (g • (⟨v, hv⟩ : V)).2
    exact hmaps.closure (continuous_actFun hact g) u.mem_closure'

@[simp] theorem rollerSMul_rollerIncl [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (v : V) :
    rollerSMul hact g (rollerIncl v) = rollerIncl (g • v) := by
  ext k
  exact congrFun (actFun_mem_V hact g v.2) k

theorem rollerSMul_inactive [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (u : Roller V) {k : H}
    (hk : k ∉ CubicalComplex.activeCoords V) :
    rollerSMul hact g u k = u k :=
  eq_on_inactive_of_mem_closure hk (rollerSMul hact g u).mem_closure' u.mem_closure'

theorem continuous_rollerSMul [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) : Continuous (rollerSMul hact g) := by
  rw [isInducing_rollerToFun.continuous_iff]
  exact (continuous_actFun hact g).comp isInducing_rollerToFun.continuous

theorem rollerSMul_one [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (u : Roller V) : rollerSMul hact (1 : Γ) u = u := by
  have heq : (rollerSMul hact (1 : Γ) : Roller V → Roller V) = id :=
    denseRange_rollerIncl.equalizer (continuous_rollerSMul hact 1) continuous_id
      (funext fun v ↦ by simp)
  exact congrFun heq u

theorem rollerSMul_mul [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g₁ g₂ : Γ) (u : Roller V) :
    rollerSMul hact (g₁ * g₂) u = rollerSMul hact g₁ (rollerSMul hact g₂ u) := by
  have heq : (rollerSMul hact (g₁ * g₂) : Roller V → Roller V) =
      rollerSMul hact g₁ ∘ rollerSMul hact g₂ :=
    denseRange_rollerIncl.equalizer (continuous_rollerSMul hact (g₁ * g₂))
      ((continuous_rollerSMul hact g₁).comp (continuous_rollerSMul hact g₂))
      (funext fun v ↦ by simp only [Function.comp_apply, rollerSMul_rollerIncl, mul_smul])
  exact congrFun heq u

/-- Canonical `MulAction Γ (Roller V)` induced by a Hamming-isometric action on `V`. -/
@[instance_reducible]
noncomputable def rollerMulAction [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) : MulAction Γ (Roller V) where
  smul := rollerSMul hact
  one_smul := rollerSMul_one hact
  mul_smul := rollerSMul_mul hact

@[simp, grind =] theorem rollerMulAction_smul [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (u : Roller V) :
    (let _ := rollerMulAction hact; g • u) = rollerSMul hact g u := by rfl

theorem continuousConstSMul_roller [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) :
    let _ := rollerMulAction hact
    ContinuousConstSMul Γ (Roller V) :=
  let _ := rollerMulAction hact
  ⟨fun g ↦ continuous_rollerSMul hact g⟩

theorem rollerSMul_median [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (x y z : Roller V) :
    rollerSMul hact g (MedianAlgebra.median x y z) =
      MedianAlgebra.median (rollerSMul hact g x) (rollerSMul hact g y) (rollerSMul hact g z) := by
  ext k
  rw [roller_median_apply]
  dsimp only [rollerSMul, actFun]
  split_ifs with hk
  · rw [roller_median_apply]
    cases x ((actPerm hact g).symm ⟨k, hk⟩).1 <;>
      cases y ((actPerm hact g).symm ⟨k, hk⟩).1 <;>
      cases z ((actPerm hact g).symm ⟨k, hk⟩).1 <;>
      cases actSign hact g ((actPerm hact g).symm ⟨k, hk⟩) <;> rfl
  · rw [roller_median_apply]

theorem rollerDist_rollerSMul [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (u v : Roller V) :
    rollerDist (rollerSMul hact g u) (rollerSMul hact g v) = rollerDist u v := by
  let σ := actPerm hact g
  have himg : (σ : _ → _) '' {h : CubicalComplex.activeCoords V | u h.1 ≠ v h.1} =
      {h : CubicalComplex.activeCoords V |
        rollerSMul hact g u h.1 ≠ rollerSMul hact g v h.1} := by
    ext ⟨k, hk⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hne, heq⟩
      have hsymm : σ.symm ⟨k, hk⟩ = h := σ.symm_apply_eq.mpr heq.symm
      dsimp only [rollerSMul, actFun]
      split_ifs
      rw [hsymm]
      intro hxor
      exact hne (Bool.xor_left_inj.mp hxor)
    · intro hne
      refine ⟨σ.symm ⟨k, hk⟩, ?_, σ.apply_symm_apply ⟨k, hk⟩⟩
      dsimp only [rollerSMul, actFun] at hne
      split_ifs at hne
      intro heq
      exact hne (by rw [heq])
  rw [rollerDist_def, rollerDist_def, ← himg, σ.injective.encard_image _]

/-- Induced action of `g : Γ` on oriented halfspaces `HalfspaceIdx V`. -/
noncomputable def halfspaceSMul [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (p : HalfspaceIdx V) : HalfspaceIdx V :=
  (actPerm hact g p.1, xor p.2 (actSign hact g p.1))

@[simp] theorem halfspaceSMul_flip [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (p : HalfspaceIdx V) :
    halfspaceSMul hact g (halfspaceFlip p) = halfspaceFlip (halfspaceSMul hact g p) := by
  ext <;> simp only [halfspaceSMul, halfspaceFlip_fst, halfspaceFlip_snd]
  cases p.2 <;> cases actSign hact g p.1 <;> rfl

theorem mem_rollerHalfspace_rollerSMul_iff [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (p : HalfspaceIdx V) (u : Roller V) :
    rollerSMul hact g u ∈ rollerHalfspace V (halfspaceSMul hact g p) ↔
      u ∈ rollerHalfspace V p := by
  simp only [mem_rollerHalfspace_iff]
  dsimp only [rollerSMul, halfspaceSMul, actFun]
  split_ifs with hk
  · have hsymm : (actPerm hact g).symm ⟨(actPerm hact g p.1).1, hk⟩ = p.1 := by simp
    rw [hsymm]
    exact Bool.xor_left_inj
  · exact absurd (actPerm hact g p.1).2 hk

theorem smul_rollerHalfspace [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (p : HalfspaceIdx V) :
    rollerSMul hact g '' rollerHalfspace V p = rollerHalfspace V (halfspaceSMul hact g p) := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_rollerHalfspace_rollerSMul_iff hact g p w).mpr hw
  · intro hu
    refine ⟨rollerSMul hact g⁻¹ u, ?_, ?_⟩
    · rw [← mem_rollerHalfspace_rollerSMul_iff hact g p]
      rwa [← rollerSMul_mul, mul_inv_cancel, rollerSMul_one]
    · rw [← rollerSMul_mul, mul_inv_cancel, rollerSMul_one]

theorem halfspaceSMul_one [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (p : HalfspaceIdx V) :
    halfspaceSMul hact (1 : Γ) p = p := by
  have hun : actPerm hact (1 : Γ) = Equiv.refl _ ∧
      actSign hact (1 : Γ) = fun _ ↦ false :=
    signedPerm_unique_local (MulAction.toPerm (1 : Γ))
      (actPerm hact 1) (Equiv.refl _) (actSign hact 1) (fun _ ↦ false)
      (actPerm_spec hact 1) (fun v _ h ↦ by simp)
  simp only [halfspaceSMul, hun.1, hun.2, Equiv.refl_apply, Bool.xor_false, Prod.mk.eta]

theorem halfspaceSMul_mul [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g₁ g₂ : Γ) (p : HalfspaceIdx V) :
    halfspaceSMul hact (g₁ * g₂) p = halfspaceSMul hact g₁ (halfspaceSMul hact g₂ p) := by
  have hun := signedPerm_unique_local (MulAction.toPerm (g₁ * g₂))
    (actPerm hact (g₁ * g₂)) ((actPerm hact g₂).trans (actPerm hact g₁))
    (actSign hact (g₁ * g₂)) (fun h ↦ xor (actSign hact g₂ h) (actSign hact g₁ (actPerm hact g₂ h)))
    (actPerm_spec hact (g₁ * g₂)) (fun v hv h ↦ by
      have h2 := actPerm_spec hact g₂ v hv h
      have h1 := actPerm_spec hact g₁ (g₂ • (⟨v, hv⟩ : V)).1 (g₂ • (⟨v, hv⟩ : V)).2
        (actPerm hact g₂ h)
      change ((g₁ * g₂) • (⟨v, hv⟩ : V)).1 (actPerm hact g₁ (actPerm hact g₂ h)).1 = _
      rw [mul_smul, h1, h2, Bool.xor_assoc])
  simp only [halfspaceSMul, hun.1, hun.2, Equiv.trans_apply, Bool.xor_assoc]

/-- Canonical `MulAction Γ (HalfspaceIdx V)` induced by a Hamming-isometric action on `V`. -/
@[instance_reducible]
noncomputable def halfspaceMulAction [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) : MulAction Γ (HalfspaceIdx V) where
  smul := halfspaceSMul hact
  one_smul := halfspaceSMul_one hact
  mul_smul := halfspaceSMul_mul hact

@[simp, grind =] theorem halfspaceMulAction_smul [CubicalComplex.IsMedianCubeSet V] [MulAction Γ V]
    (hact : IsHammingAction Γ V) (g : Γ) (p : HalfspaceIdx V) :
    (let _ := halfspaceMulAction hact; g • p) = halfspaceSMul hact g p := by rfl

end GroupActions

end Papers.arxiv_2403_16360
