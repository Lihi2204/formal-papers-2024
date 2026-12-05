module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Homotopy.ReducedSuspension
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
public import Papers.arxiv_2406_02526.Ensembles

import PaperLib.AlgebraicTopology.Homotopy.ReducedSuspensionAdjunction
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Similarity Filtration and N-Series for an Admissible Couple

Let `(X, x₀)` and `(Y, y₀)` be based topological spaces equipped with pointed comultiplication
`μ : (X, x₀) → (X ∨ X, base)` and coinversion `ν : (X, x₀) → (X, x₀)` such that the pointed
homotopy set `[X, Y]_* = PointedHomotopySet X x₀ Y y₀` forms a group with identity `1 = [const]`,
multiplication `[a] * [b] = [(a ∨̲̅ b) ∘ μ]`, and inversion `[a]⁻¹ = [a ∘ ν]`. Following Podkorytov,
we bundle such data into `class AdmissibleCouple X x₀ Y y₀` together with the scoped `Group`
instance `instGroupPointedHomotopySetOfAdmissibleCouple` on `PointedHomotopySet X x₀ Y y₀`.

For any admissible couple `[AdmissibleCouple X x₀ Y y₀]`, we formalize the filtration subsets
`[X, Y]^{(r + 1)} = {α ∈ [X, Y]_* | 1 ~_r α}` and establish all results of §4:
1. `[X, Y]^{(r + 1)}` is a subgroup of `[X, Y]_*` (`similaritySubgroup`).
2. `α ~_r β ↔ α⁻¹ * β ∈ [X, Y]^{(r + 1)}` (`isHomotopySimilar_iff_inv_mul_mem`) and
   `α ~_r β ↔ β * α⁻¹ ∈ [X, Y]^{(r + 1)}` (`isHomotopySimilar_iff_mul_inv_mem`), making
   `IsHomotopySimilar r` an equivalence relation on `[X, Y]_*` and `[X, Y]^{(r + 1)}` a normal
   subgroup (`normal_similaritySubgroup`).
3. Putting `M^s = similarityFiltration X x₀ Y y₀ s` (`M^0 = ⊤` and `M^{r + 1} = [X, Y]^{(r + 1)}`),
   the group commutator subgroups satisfy `⁅M^p, M^q⁆ ≤ M^{p + q}`
   (`commutator_similarityFiltration_le`), proved via the 4-fold comultiplication commutator map
   `commutatorComulBasedMap`. Consequently, the lower central series satisfies
   `γ^{r + 1}[X, Y]_* ≤ [X, Y]^{(r + 1)}` (`lowerCentralSeries_le_similaritySubgroup`).

We also instantiate `AdmissibleCouple` concretely on every reduced suspension
`ReducedSuspension W w₀` (`AdmissibleCouple.instReducedSuspension`), verify non-vacuous
infinite-cyclic habitation on `(ReducedSuspension Bool false, basepoint false, Circle, 1)`, and
construct contravariant pointed-homeomorphism transport (`AdmissibleCouple.ofPointedHomeomorphLeft`)
ready to transport `(ReducedSuspension Bool false, basepoint false)` to `(Circle, 1)`.

## Main declarations

* `Papers.arxiv_2406_02526.AdmissibleCouple`,
  `Papers.arxiv_2406_02526.AdmissibleCouple.mapMul`,
  `Papers.arxiv_2406_02526.AdmissibleCouple.mapInv`: admissible couple typeclass `(X, μ, ν; Y)`
  and induced pointed-map multiplication `a * b = (a ∨̲̅ b) ∘ μ` and inversion `a^† = a ∘ ν`.
* `Papers.arxiv_2406_02526.AdmissibleCouple.instReducedSuspension`,
  `Papers.arxiv_2406_02526.AdmissibleCouple.ofPointedHomeomorphLeft`,
  `Papers.arxiv_2406_02526.nontrivial_reducedSuspensionBoolCircleAdmissible`: canonical
  instantiation on `ReducedSuspension W w₀`, transport along pointed homeomorphisms, and
  nontriviality witness on `[Σ S^0, S^1]_* ≅ ℤ`.
* `Papers.arxiv_2406_02526.similaritySet`, `Papers.arxiv_2406_02526.similaritySubgroup`,
  `Papers.arxiv_2406_02526.similarityFiltration`: the similarity filtration `[X, Y]^{(r + 1)}`
  as a subset, subgroup, and descending filtration `M^s`.
* `Papers.arxiv_2406_02526.isHomotopySimilar_iff_inv_mul_mem`,
  `Papers.arxiv_2406_02526.isHomotopySimilar_iff_mul_inv_mem`,
  `Papers.arxiv_2406_02526.isEquiv_isHomotopySimilar`,
  `Papers.arxiv_2406_02526.normal_similaritySubgroup`,
  `Papers.arxiv_2406_02526.normal_similarityFiltration`: subgroup characterization of
  `r`-similarity, equivalence relation property, and normality.
* `Papers.arxiv_2406_02526.AdmissibleCouple.commutatorComulBasedMap`,
  `Papers.arxiv_2406_02526.commutator_similarityFiltration_le`,
  `Papers.arxiv_2406_02526.lowerCentralSeries_le_similaritySubgroup`: 4-fold comultiplication
  map `ζ`, N-series commutator property `⁅M^p, M^q⁆ ≤ M^{p + q}`, and lower central series
  inclusion `γ^{r + 1}[X, Y]_* ≤ [X, Y]^{(r + 1)}`.

## Source correspondence

* Source file: `sim-1.tex` (`arXiv:2406.02526`)
* §1 (admissible couple definition and filtration `[X, Y]^{(r + 1)}`): `AdmissibleCouple`,
  `AdmissibleCouple.mapMul`, `AdmissibleCouple.mapInv`, `similaritySet`.
* §4, Theorem 4.1: `similaritySubgroup`, `similarityFiltration`.
* §4, Theorem 4.2, `\eqref{cri}`, `\eqref{cri-1}`, equivalence & normality:
  `isHomotopySimilar_iff_inv_mul_mem`, `isHomotopySimilar_iff_mul_inv_mem`,
  `isEquiv_isHomotopySimilar`, `normal_similaritySubgroup`, `normal_similarityFiltration`.
* §4, Theorem 4.3, `\eqref{ctr}`, and lower central series inclusion:
  `AdmissibleCouple.commutatorComulBasedMap`, `AdmissibleCouple.mk_comp_commutatorComulBasedMap`,
  `commutator_similarityFiltration_le`, `lowerCentralSeries_le_similaritySubgroup`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy TauCeti
open scoped commutatorElement TensorProduct

namespace Papers.arxiv_2406_02526

/-! ### 1. Admissible couples, suspension instantiation, and pointed homeomorphism transport -/

/-- An admissible couple `(X, μ, ν; Y)` equips pointed spaces `(X, x₀)` and `(Y, y₀)` with
comultiplication `comul : (X, x₀) → (X ∨ X, base)` and coinversion `coinv : (X, x₀) → (X, x₀)`
and a `Group` structure on `PointedHomotopySet X x₀ Y y₀` whose identity is
`PointedHomotopySet.const X x₀ Y y₀`, multiplication is induced by `(a, b) ↦ (a ∨̲̅ b) ∘ comul`, and
inversion is induced by `a ↦ a ∘ coinv`. -/
class AdmissibleCouple (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Y : Type*) [TopologicalSpace Y] (y₀ : Y) where
  /-- Underlying `Group` structure on `PointedHomotopySet X x₀ Y y₀`. -/
  toGroup : Group (PointedHomotopySet X x₀ Y y₀)
  /-- Pointed comultiplication `μ : (X, x₀) → (X ∨ X, base)`. -/
  comul : BasedMap X (WedgeSum (fun _ : Bool ↦ x₀)) x₀ (WedgeSum.base (fun _ : Bool ↦ x₀))
  /-- Pointed coinversion `ν : (X, x₀) → (X, x₀)`. -/
  coinv : BasedMap X X x₀ x₀
  /-- The group identity `1` equals the constant pointed homotopy class `[const]`. -/
  one_eq_const' : toGroup.one = PointedHomotopySet.const X x₀ Y y₀
  /-- Group multiplication on classes agrees with `[a] * [b] = [(a ∨̲̅ b) ∘ comul]`. -/
  mk_mul_mk' : ∀ a b : BasedMap X Y x₀ y₀,
    toGroup.mul (PointedHomotopySet.mk a) (PointedHomotopySet.mk b) =
      PointedHomotopySet.mk (compBasedMap (wedgeBasedMap a b) comul)
  /-- Group inversion on classes agrees with `[a]⁻¹ = [a ∘ coinv]`. -/
  inv_mk' : ∀ a : BasedMap X Y x₀ y₀,
    toGroup.inv (PointedHomotopySet.mk a) = PointedHomotopySet.mk (compBasedMap a coinv)

/-- Scoped `Group` instance on `PointedHomotopySet X x₀ Y y₀` induced by an admissible couple
within `namespace Papers.arxiv_2406_02526`. -/
scoped instance instGroupPointedHomotopySetOfAdmissibleCouple
    (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Y : Type*) [TopologicalSpace Y] (y₀ : Y) [h : AdmissibleCouple X x₀ Y y₀] :
    Group (PointedHomotopySet X x₀ Y y₀) :=
  h.toGroup

namespace AdmissibleCouple

section BasicAPI
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
  [AdmissibleCouple X x₀ Y y₀]

/-- The group identity `1` in `PointedHomotopySet X x₀ Y y₀` equals `[const]`. -/
theorem one_eq_const :
    (1 : PointedHomotopySet X x₀ Y y₀) = PointedHomotopySet.const X x₀ Y y₀ :=
  AdmissibleCouple.one_eq_const'

/-- Group multiplication on pointed homotopy classes agrees with `[(a ∨̲̅ b) ∘ comul]`. -/
theorem mk_mul_mk (a b : BasedMap X Y x₀ y₀) :
    PointedHomotopySet.mk a * PointedHomotopySet.mk b =
      PointedHomotopySet.mk
        (compBasedMap (wedgeBasedMap a b) (comul (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀))) :=
  AdmissibleCouple.mk_mul_mk' a b

/-- Group inversion on pointed homotopy classes agrees with `[a ∘ coinv]`. -/
theorem inv_mk (a : BasedMap X Y x₀ y₀) :
    (PointedHomotopySet.mk a)⁻¹ =
      PointedHomotopySet.mk (compBasedMap a (coinv (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀))) :=
  AdmissibleCouple.inv_mk' a

/-- Pointed-map multiplication `a * b = (a ∨̲̅ b) ∘ μ` associated to an admissible couple. -/
def mapMul (a b : BasedMap X Y x₀ y₀) : BasedMap X Y x₀ y₀ :=
  compBasedMap (wedgeBasedMap a b) (comul (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀))

/-- Definitional unfolding of `AdmissibleCouple.mapMul`. -/
theorem mapMul_def (a b : BasedMap X Y x₀ y₀) :
    mapMul a b =
      compBasedMap (wedgeBasedMap a b) (comul (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)) := by
  rw [mapMul]

/-- Pointed-map coinversion `a^† = a ∘ ν` associated to an admissible couple. -/
def mapInv (a : BasedMap X Y x₀ y₀) : BasedMap X Y x₀ y₀ :=
  compBasedMap a (coinv (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀))

/-- Definitional unfolding of `AdmissibleCouple.mapInv`. -/
theorem mapInv_def (a : BasedMap X Y x₀ y₀) :
    mapInv a = compBasedMap a (coinv (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)) := by
  rw [mapInv]

@[simp, grind =]
theorem mapMul_const_const :
    mapMul (constBasedMap X Y x₀ y₀) (constBasedMap X Y x₀ y₀) = constBasedMap X Y x₀ y₀ := by
  rw [mapMul_def, wedgeBasedMap_const, compBasedMap_const_left]

@[simp, grind =]
theorem mapInv_const :
    mapInv (constBasedMap X Y x₀ y₀) = constBasedMap X Y x₀ y₀ := by
  rw [mapInv_def, compBasedMap_const_left]

theorem homotopicRel_mapMul {a₁ a₂ b₁ b₂ : BasedMap X Y x₀ y₀}
    (ha : a₁.1.HomotopicRel a₂.1 {x₀}) (hb : b₁.1.HomotopicRel b₂.1 {x₀}) :
    (mapMul a₁ b₁).1.HomotopicRel (mapMul a₂ b₂).1 {x₀} := by
  rw [mapMul_def, mapMul_def]
  exact homotopicRel_compBasedMap_right (homotopicRel_wedgeBasedMap ha hb) _

theorem homotopicRel_mapInv {a₁ a₂ : BasedMap X Y x₀ y₀}
    (ha : a₁.1.HomotopicRel a₂.1 {x₀}) :
    (mapInv a₁).1.HomotopicRel (mapInv a₂).1 {x₀} := by
  rw [mapInv_def, mapInv_def]
  exact homotopicRel_compBasedMap_right ha _

theorem mk_mapMul_eq (a b : BasedMap X Y x₀ y₀) :
    PointedHomotopySet.mk (mapMul a b) = PointedHomotopySet.mk a * PointedHomotopySet.mk b := by
  rw [mapMul_def, mk_mul_mk]

theorem mk_mapInv_eq (a : BasedMap X Y x₀ y₀) :
    PointedHomotopySet.mk (mapInv a) = (PointedHomotopySet.mk a)⁻¹ := by
  rw [mapInv_def, inv_mk]

theorem const_eq_one :
    PointedHomotopySet.const X x₀ Y y₀ = (1 : PointedHomotopySet X x₀ Y y₀) :=
  one_eq_const.symm

end BasicAPI

/-! #### Canonical instantiation on reduced suspensions -/

/-- For every pointed topological space `(W, w₀)` and target `(Y, y₀)`, the reduced suspension
`(ReducedSuspension W w₀, ReducedSuspension.basepoint w₀)` with pinch comultiplication
`ReducedSuspension.comul w₀` and time-reversal coinversion `ReducedSuspension.coinv w₀` forms an
admissible couple with `(Y, y₀)` whose underlying `Group` structure is definitionally
`PointedHomotopySet.instGroupReducedSuspension`. -/
instance instReducedSuspension (W : Type*) [TopologicalSpace W] (w₀ : W)
    (Y : Type*) [TopologicalSpace Y] (y₀ : Y) :
    AdmissibleCouple (ReducedSuspension W w₀) (ReducedSuspension.basepoint w₀) Y y₀ where
  toGroup := PointedHomotopySet.instGroupReducedSuspension
  comul := ⟨ReducedSuspension.comul w₀, ReducedSuspension.comul_basepoint w₀⟩
  coinv := ⟨ReducedSuspension.coinv w₀, ReducedSuspension.coinv_basepoint w₀⟩
  one_eq_const' := PointedHomotopySet.one_reducedSuspension_def
  mk_mul_mk' a b := by
    change PointedHomotopySet.mk a * PointedHomotopySet.mk b = _
    rw [PointedHomotopySet.mk_mul_mk_reducedSuspension]
    congr 1; apply Subtype.ext
    rw [compBasedMap_def, ReducedSuspension.wedgeMul_def]
    congr 1
    refine WedgeSum.hom_ext (by simp) fun i ↦ ?_
    ext z; cases i
    · rw [ContinuousMap.comp_apply, WedgeSum.lift_incl, ContinuousMap.comp_apply,
        wedgeBasedMap_incl_false]
    · rw [ContinuousMap.comp_apply, WedgeSum.lift_incl, ContinuousMap.comp_apply,
        wedgeBasedMap_incl_true]
  inv_mk' a := by
    change (PointedHomotopySet.mk a)⁻¹ = _
    rw [PointedHomotopySet.inv_eq_mapLeft_coinv, PointedHomotopySet.mapLeft_mk]
    exact congrArg PointedHomotopySet.mk (Subtype.ext (ContinuousMap.ext fun x ↦ by simp))

@[simp, grind =]
theorem instReducedSuspension_toGroup (W : Type*) [TopologicalSpace W] (w₀ : W)
    (Y : Type*) [TopologicalSpace Y] (y₀ : Y) :
    (instReducedSuspension W w₀ Y y₀).toGroup = PointedHomotopySet.instGroupReducedSuspension := by
  rw [instReducedSuspension]; rfl

/-! #### Transport of admissible couples along pointed homeomorphisms -/

section Transport
variable {X' X Y : Type*} [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y]
  {x'₀ : X'} {x₀ : X} {y₀ : Y}

/-- Functorial map `(X' ∨ X', base) → (X ∨ X, base)` induced on binary self-wedge sums by a
pointed map `f : BasedMap X' X x'₀ x₀`. -/
def wedgeDiagBasedMap (f : BasedMap X' X x'₀ x₀) :
    BasedMap (WedgeSum (fun _ : Bool ↦ x'₀)) (WedgeSum (fun _ : Bool ↦ x₀))
      (WedgeSum.base _) (WedgeSum.base _) :=
  wedgeFoldBasedMap fun b ↦
    compBasedMap (wedgeInclBasedMap (fun _ : Bool ↦ x₀) b) f

@[simp, grind =]
theorem wedgeDiagBasedMap_incl (f : BasedMap X' X x'₀ x₀) (b : Bool) (z : X') :
    (wedgeDiagBasedMap f).1 (WedgeSum.incl _ b z) = WedgeSum.incl _ b (f.1 z) := by
  rw [wedgeDiagBasedMap, wedgeFoldBasedMap_incl, compBasedMap_apply, wedgeInclBasedMap_apply]

@[simp, grind =]
theorem wedgeDiagBasedMap_base (f : BasedMap X' X x'₀ x₀) :
    (wedgeDiagBasedMap f).1 (WedgeSum.base _) = WedgeSum.base _ := by
  rw [wedgeDiagBasedMap, wedgeFoldBasedMap_base]

@[simp, grind =]
theorem compBasedMap_wedgeBasedMap_wedgeDiag (f : BasedMap X' X x'₀ x₀)
    (a b : BasedMap X Y x₀ y₀) :
    compBasedMap (wedgeBasedMap a b) (wedgeDiagBasedMap f) =
      wedgeBasedMap (compBasedMap a f) (compBasedMap b f) := by
  apply Subtype.ext
  refine WedgeSum.hom_ext (by simp) fun i ↦ ?_
  ext z; cases i <;> simp

/-- Pointed homotopy equivalence associated to a pointed homeomorphism `e : X' ≃ₜ X` with
`he : e x'₀ = x₀`. -/
def pointedHomotopyEquivOfHomeomorph (e : X' ≃ₜ X) (he : e x'₀ = x₀) :
    PointedHomotopyEquiv X' x'₀ X x₀ where
  toFun := ⟨e, e.continuous⟩
  map_basepoint_toFun := he
  invFun := ⟨e.symm, e.continuous_symm⟩
  map_basepoint_invFun := e.symm_apply_eq.mpr he.symm
  left_inv := by
    have hid : ContinuousMap.comp ⟨e.symm, e.continuous_symm⟩ ⟨e, e.continuous⟩ =
        ContinuousMap.id X' := by
      ext x'; exact e.symm_apply_apply x'
    rw [hid]; exact .refl _
  right_inv := by
    have hid : ContinuousMap.comp ⟨e, e.continuous⟩ ⟨e.symm, e.continuous_symm⟩ =
        ContinuousMap.id X := by
      ext x; exact e.apply_symm_apply x
    rw [hid]; exact .refl _

/-- Transport an admissible couple `[AdmissibleCouple X x₀ Y y₀]` along a pointed homeomorphism
`e : X' ≃ₜ X` (`he : e x'₀ = x₀`) to an `AdmissibleCouple X' x'₀ Y y₀` instance. -/
@[instance_reducible]
def ofPointedHomeomorphLeft [AdmissibleCouple X x₀ Y y₀] (e : X' ≃ₜ X) (he : e x'₀ = x₀) :
    AdmissibleCouple X' x'₀ Y y₀ :=
  let ef : BasedMap X' X x'₀ x₀ := ⟨⟨e, e.continuous⟩, he⟩
  let einv : BasedMap X X' x₀ x'₀ := ⟨⟨e.symm, e.continuous_symm⟩, e.symm_apply_eq.mpr he.symm⟩
  let peqv : PointedHomotopyEquiv X' x'₀ X x₀ := pointedHomotopyEquivOfHomeomorph e he
  let eqv : PointedHomotopySet X' x'₀ Y y₀ ≃ PointedHomotopySet X x₀ Y y₀ :=
    (peqv.pointedHomotopySetCongrLeft Y y₀).symm
  { toGroup := eqv.group
    comul := compBasedMap (wedgeDiagBasedMap einv)
      (compBasedMap (comul (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)) ef)
    coinv := compBasedMap einv
      (compBasedMap (coinv (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)) ef)
    one_eq_const' := by
      change eqv.symm (1 : PointedHomotopySet X x₀ Y y₀) = PointedHomotopySet.const X' x'₀ Y y₀
      rw [one_eq_const]
      exact peqv.pointedHomotopySetCongrLeft_const
    mk_mul_mk' := fun a' b' ↦ by
      change eqv.symm (eqv (PointedHomotopySet.mk a') * eqv (PointedHomotopySet.mk b')) = _
      have heqv (u : BasedMap X' Y x'₀ y₀) :
          eqv (PointedHomotopySet.mk u) = PointedHomotopySet.mk (compBasedMap u einv) := by
        change (peqv.pointedHomotopySetCongrLeft Y y₀).symm (PointedHomotopySet.mk u) = _
        rw [PointedHomotopyEquiv.pointedHomotopySetCongrLeft_symm_apply,
          PointedHomotopySet.mapLeft_mk]
        exact congrArg PointedHomotopySet.mk (Subtype.ext (ContinuousMap.ext fun x ↦ by
          simp [peqv, pointedHomotopyEquivOfHomeomorph, einv]))
      rw [heqv a', heqv b', mk_mul_mk]
      change peqv.pointedHomotopySetCongrLeft Y y₀ (PointedHomotopySet.mk _) = _
      rw [PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply, PointedHomotopySet.mapLeft_mk]
      congr 1; apply Subtype.ext; ext x'
      simp only [ContinuousMap.comp_apply, compBasedMap_apply, peqv,
        pointedHomotopyEquivOfHomeomorph]
      have h := congrArg (fun m : BasedMap _ Y _ y₀ ↦
          m.1 ((comul (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)).1 (ef.1 x')))
        (compBasedMap_wedgeBasedMap_wedgeDiag einv a' b')
      simpa only [compBasedMap_apply, ef] using h.symm
    inv_mk' := fun a' ↦ by
      change eqv.symm (eqv (PointedHomotopySet.mk a'))⁻¹ = _
      have heqv :
          eqv (PointedHomotopySet.mk a') = PointedHomotopySet.mk (compBasedMap a' einv) := by
        change (peqv.pointedHomotopySetCongrLeft Y y₀).symm (PointedHomotopySet.mk a') = _
        rw [PointedHomotopyEquiv.pointedHomotopySetCongrLeft_symm_apply,
          PointedHomotopySet.mapLeft_mk]
        exact congrArg PointedHomotopySet.mk (Subtype.ext (ContinuousMap.ext fun x ↦ by
          simp [peqv, pointedHomotopyEquivOfHomeomorph, einv]))
      rw [heqv, inv_mk]
      change peqv.pointedHomotopySetCongrLeft Y y₀ (PointedHomotopySet.mk _) = _
      rw [PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply, PointedHomotopySet.mapLeft_mk]
      exact congrArg PointedHomotopySet.mk (Subtype.ext (ContinuousMap.ext fun x' ↦ by
        simp [peqv, pointedHomotopyEquivOfHomeomorph, ef])) }

/-- Canonical group isomorphism `[X, Y]_* ≃* [X', Y]_*` induced by `ofPointedHomeomorphLeft`. -/
def mulEquivOfPointedHomeomorphLeft [AdmissibleCouple X x₀ Y y₀]
    (e : X' ≃ₜ X) (he : e x'₀ = x₀) :
    let _ : Group (PointedHomotopySet X' x'₀ Y y₀) :=
      (ofPointedHomeomorphLeft (Y := Y) (y₀ := y₀) e he).toGroup
    PointedHomotopySet X x₀ Y y₀ ≃* PointedHomotopySet X' x'₀ Y y₀ :=
  let _ : Group (PointedHomotopySet X' x'₀ Y y₀) :=
    (ofPointedHomeomorphLeft (Y := Y) (y₀ := y₀) e he).toGroup
  (((pointedHomotopyEquivOfHomeomorph e he).pointedHomotopySetCongrLeft Y y₀).symm.mulEquiv).symm

@[simp, grind =]
theorem mulEquivOfPointedHomeomorphLeft_apply [AdmissibleCouple X x₀ Y y₀]
    (e : X' ≃ₜ X) (he : e x'₀ = x₀) (α : PointedHomotopySet X x₀ Y y₀) :
    mulEquivOfPointedHomeomorphLeft (Y := Y) (y₀ := y₀) e he α =
      PointedHomotopySet.mapLeft ⟨e, e.continuous⟩ he α := by
  let _ : Group (PointedHomotopySet X' x'₀ Y y₀) :=
    (ofPointedHomeomorphLeft (Y := Y) (y₀ := y₀) e he).toGroup
  change ((((pointedHomotopyEquivOfHomeomorph e he).pointedHomotopySetCongrLeft
    Y y₀).symm.mulEquiv).symm : PointedHomotopySet X x₀ Y y₀ ≃* _) α = _
  rw [MulEquiv.symm_apply_eq, Equiv.mulEquiv_apply]
  have hrhs :
      PointedHomotopySet.mapLeft ⟨e, e.continuous⟩ he α =
        (pointedHomotopyEquivOfHomeomorph e he).pointedHomotopySetCongrLeft Y y₀ α := by
    rw [PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply, pointedHomotopyEquivOfHomeomorph]
  rw [hrhs, Equiv.symm_apply_apply]

end Transport

end AdmissibleCouple

/-! #### Non-vacuity witness on `(ReducedSuspension Bool false, basepoint false, Circle, 1)` -/

/-- Non-degenerate admissible couple on `Σ S^0 = ReducedSuspension Bool false` and `S^1 = Circle`
whose underlying pointed homotopy group `[Σ S^0, S^1]_* ≅ ℤ` is nontrivial (infinite cyclic). -/
@[instance_reducible]
def reducedSuspensionBoolCircleAdmissible :
    AdmissibleCouple (ReducedSuspension Bool false) (ReducedSuspension.basepoint false)
      Circle 1 :=
  AdmissibleCouple.instReducedSuspension Bool false Circle 1

/-- Non-vacuity witness: the pointed homotopy group of `reducedSuspensionBoolCircleAdmissible`
is nontrivial (`≃* Multiplicative ℤ`). -/
theorem nontrivial_reducedSuspensionBoolCircleAdmissible :
    Nontrivial
      (PointedHomotopySet (ReducedSuspension Bool false) (ReducedSuspension.basepoint false)
        Circle 1) := by
  let e : PointedHomotopySet (ReducedSuspension Bool false) (ReducedSuspension.basepoint false)
      Circle 1 ≃* Multiplicative ℤ :=
    ((PointedHomotopySet.suspensionLoopMulEquiv Bool false Circle 1).trans
      (PointedHomotopySet.boolLoopMulEquivFundamentalGroup Circle 1)).trans
      (Circle.fundamentalGroupMulEquiv 1)
  exact e.toEquiv.nontrivial

/-! ### 2. Similarity subgroups, equivalence relation, and normality (§4, Theorems 4.1–4.2) -/

/-- The subset `[X, Y]^{(r + 1)} = {α ∈ [X, Y]_* | 1 ~_r α}` of pointed homotopy classes `r`-similar
to the group identity `1 = [const]` for an admissible couple `(X; Y)`. -/
def similaritySet (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Y : Type*) [TopologicalSpace Y] (y₀ : Y) [AdmissibleCouple X x₀ Y y₀] (r : ℕ) :
    Set (PointedHomotopySet X x₀ Y y₀) :=
  {α | IsHomotopySimilar r 1 α}

section SimilarityFiltration
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
  [AdmissibleCouple X x₀ Y y₀]

@[simp, grind =]
theorem mem_similaritySet_iff {r : ℕ} {α : PointedHomotopySet X x₀ Y y₀} :
    α ∈ similaritySet X x₀ Y y₀ r ↔ IsHomotopySimilar r 1 α := by
  rw [similaritySet]; rfl

theorem mem_similaritySet_iff_exists_map {r : ℕ} {α : PointedHomotopySet X x₀ Y y₀} :
    α ∈ similaritySet X x₀ Y y₀ r ↔
      ∃ a : BasedMap X Y x₀ y₀,
        PointedHomotopySet.mk a = α ∧ IsMapSimilar r (constBasedMap X Y x₀ y₀) a := by
  rw [mem_similaritySet_iff, AdmissibleCouple.one_eq_const, isHomotopySimilar_const_left_iff]

/-- Map-level left multiplication invariance of `r`-similarity:
for any pointed maps `a, b, c`, if `a ~_r b` then `(c * a) ~_r (c * b)`. -/
theorem AdmissibleCouple.isMapSimilar_mapMul_left {r : ℕ}
    (c : BasedMap X Y x₀ y₀) {a b : BasedMap X Y x₀ y₀} (hab : IsMapSimilar r a b) :
    IsMapSimilar r (AdmissibleCouple.mapMul c a) (AdmissibleCouple.mapMul c b) := by
  rcases (isMapSimilar_def r a b).mp hab with ⟨A, hsupp, hcoh⟩
  let F := wedgeEnsembleBilin (x₀ := fun _ : Bool ↦ x₀) (singleMap c) A
  have hF_supp : ∀ g ∈ F.support,
      g.1.HomotopicRel (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) c a).1
        {WedgeSum.base (fun _ : Bool ↦ x₀)} := by
    intro g hg
    rcases mem_support_wedgeEnsembleBilin hg with ⟨c', hc', a', ha', rfl⟩
    rw [support_singleMap, Finset.mem_singleton] at hc'
    rw [hc']
    exact homotopicRel_wedgeBasedMap (.refl c.1) (hsupp a' ha')
  have hF_coh : IsCoherent r F (singleMap (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) c b)) := by
    rw [isCoherent_def]
    have hdiff : F - singleMap (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) c b) =
        wedgeEnsembleBilin (x₀ := fun _ : Bool ↦ x₀) (singleMap c) (A - singleMap b) := by
      rw [map_sub, wedgeEnsembleBilin_singleMap]
    rw [hdiff, show r + 1 = 0 + (r + 1) by omega]
    exact wedgeEnsembleBilin_mem_coherentSubgroup (mem_coherentSubgroup_zero _)
      ((isCoherent_def r A (singleMap b)).mp hcoh)
  have hwedge : IsMapSimilar r (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) c a)
      (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) c b) :=
    (isMapSimilar_def r _ _).mpr ⟨F, hF_supp, hF_coh⟩
  rw [AdmissibleCouple.mapMul_def, AdmissibleCouple.mapMul_def]
  exact isMapSimilar_precomp _ hwedge

/-- Map-level right multiplication invariance of `r`-similarity:
for any pointed maps `a, b, c`, if `a ~_r b` then `(a * c) ~_r (b * c)`. -/
theorem AdmissibleCouple.isMapSimilar_mapMul_right {r : ℕ}
    (c : BasedMap X Y x₀ y₀) {a b : BasedMap X Y x₀ y₀} (hab : IsMapSimilar r a b) :
    IsMapSimilar r (AdmissibleCouple.mapMul a c) (AdmissibleCouple.mapMul b c) := by
  rcases (isMapSimilar_def r a b).mp hab with ⟨A, hsupp, hcoh⟩
  let F := wedgeEnsembleBilin (x₀ := fun _ : Bool ↦ x₀) A (singleMap c)
  have hF_supp : ∀ g ∈ F.support,
      g.1.HomotopicRel (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) a c).1
        {WedgeSum.base (fun _ : Bool ↦ x₀)} := by
    intro g hg
    rcases mem_support_wedgeEnsembleBilin hg with ⟨a', ha', c', hc', rfl⟩
    rw [support_singleMap, Finset.mem_singleton] at hc'
    rw [hc']
    exact homotopicRel_wedgeBasedMap (hsupp a' ha') (.refl c.1)
  have hF_coh : IsCoherent r F (singleMap (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) b c)) := by
    rw [isCoherent_def]
    have hdiff : F - singleMap (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) b c) =
        wedgeEnsembleBilin (x₀ := fun _ : Bool ↦ x₀) (A - singleMap b) (singleMap c) := by
      rw [map_sub, LinearMap.sub_apply, wedgeEnsembleBilin_singleMap]
    rw [hdiff, show r + 1 = (r + 1) + 0 by omega]
    exact wedgeEnsembleBilin_mem_coherentSubgroup
      ((isCoherent_def r A (singleMap b)).mp hcoh) (mem_coherentSubgroup_zero _)
  have hwedge : IsMapSimilar r (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) a c)
      (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) b c) :=
    (isMapSimilar_def r _ _).mpr ⟨F, hF_supp, hF_coh⟩
  rw [AdmissibleCouple.mapMul_def, AdmissibleCouple.mapMul_def]
  exact isMapSimilar_precomp _ hwedge

/-- Map-level closure of `const ~_r ·` under `AdmissibleCouple.mapMul`. -/
theorem AdmissibleCouple.isMapSimilar_const_mapMul {r : ℕ}
    {a b : BasedMap X Y x₀ y₀}
    (ha : IsMapSimilar r (constBasedMap X Y x₀ y₀) a)
    (hb : IsMapSimilar r (constBasedMap X Y x₀ y₀) b) :
    IsMapSimilar r (constBasedMap X Y x₀ y₀) (AdmissibleCouple.mapMul a b) := by
  rcases (isMapSimilar_def r _ a).mp ha with ⟨D, hD_supp, hD_coh⟩
  rcases (isMapSimilar_def r _ b).mp hb with ⟨E, hE_supp, hE_coh⟩
  let F := wedgeEnsembleBilin (x₀ := fun _ : Bool ↦ x₀) D E
  have hF_supp : ∀ g ∈ F.support,
      g.1.HomotopicRel
        (constBasedMap (WedgeSum (fun _ : Bool ↦ x₀)) Y (WedgeSum.base _) y₀).1
        {WedgeSum.base (fun _ : Bool ↦ x₀)} := by
    intro g hg
    rcases mem_support_wedgeEnsembleBilin hg with ⟨d, hd, e, he, rfl⟩
    rw [← wedgeBasedMap_const]
    exact homotopicRel_wedgeBasedMap (hD_supp d hd) (hE_supp e he)
  have hF_coh : IsCoherent r F (singleMap (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) a b)) := by
    rw [isCoherent_def]
    have hident : F - singleMap (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) a b) =
        wedgeEnsembleBilin (x₀ := fun _ : Bool ↦ x₀) (D - singleMap a) E +
          wedgeEnsembleBilin (x₀ := fun _ : Bool ↦ x₀) (singleMap a) (E - singleMap b) := by
      simp only [F, map_sub, LinearMap.sub_apply, wedgeEnsembleBilin_singleMap]
      abel
    rw [hident]
    refine add_mem ?_ ?_
    · rw [show r + 1 = (r + 1) + 0 by omega]
      exact wedgeEnsembleBilin_mem_coherentSubgroup
        ((isCoherent_def r D (singleMap a)).mp hD_coh) (mem_coherentSubgroup_zero _)
    · rw [show r + 1 = 0 + (r + 1) by omega]
      exact wedgeEnsembleBilin_mem_coherentSubgroup (mem_coherentSubgroup_zero _)
        ((isCoherent_def r E (singleMap b)).mp hE_coh)
  have hwedge : IsMapSimilar r
      (constBasedMap (WedgeSum (fun _ : Bool ↦ x₀)) Y (WedgeSum.base _) y₀)
      (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) a b) :=
    (isMapSimilar_def r _ _).mpr ⟨F, hF_supp, hF_coh⟩
  simpa only [compBasedMap_const_left, AdmissibleCouple.mapMul_def] using
    isMapSimilar_precomp (AdmissibleCouple.comul (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)) hwedge

/-- Map-level closure of `const ~_r ·` under `AdmissibleCouple.mapInv`. -/
theorem AdmissibleCouple.isMapSimilar_const_mapInv {r : ℕ}
    {a : BasedMap X Y x₀ y₀}
    (ha : IsMapSimilar r (constBasedMap X Y x₀ y₀) a) :
    IsMapSimilar r (constBasedMap X Y x₀ y₀) (AdmissibleCouple.mapInv a) := by
  simpa only [compBasedMap_const_left, AdmissibleCouple.mapInv_def] using
    isMapSimilar_precomp (AdmissibleCouple.coinv (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)) ha

end SimilarityFiltration

/-- `[X, Y]^{(r + 1)}` is a subgroup of `[X, Y]_*` for every admissible couple and `r : ℕ`. -/
def similaritySubgroup (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Y : Type*) [TopologicalSpace Y] (y₀ : Y) [AdmissibleCouple X x₀ Y y₀] (r : ℕ) :
    Subgroup (PointedHomotopySet X x₀ Y y₀) where
  carrier := similaritySet X x₀ Y y₀ r
  one_mem' := mem_similaritySet_iff.mpr (IsHomotopySimilar.refl r 1)
  mul_mem' {α β} hα hβ := by
    rw [mem_similaritySet_iff_exists_map] at hα hβ ⊢
    rcases hα with ⟨a, rfl, ha⟩
    rcases hβ with ⟨b, rfl, hb⟩
    exact ⟨AdmissibleCouple.mapMul a b, AdmissibleCouple.mk_mapMul_eq a b,
      AdmissibleCouple.isMapSimilar_const_mapMul ha hb⟩
  inv_mem' {α} hα := by
    rw [mem_similaritySet_iff_exists_map] at hα ⊢
    rcases hα with ⟨a, rfl, ha⟩
    exact ⟨AdmissibleCouple.mapInv a, AdmissibleCouple.mk_mapInv_eq a,
      AdmissibleCouple.isMapSimilar_const_mapInv ha⟩

/-- The descending similarity filtration `M^s = similarityFiltration X x₀ Y y₀ s` on `[X, Y]_*`,
given by `M^0 = ⊤` (`[X, Y]_*`) and `M^{r + 1} = similaritySubgroup X x₀ Y y₀ r`
(`[X, Y]^{(r + 1)}`). -/
def similarityFiltration (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Y : Type*) [TopologicalSpace Y] (y₀ : Y) [AdmissibleCouple X x₀ Y y₀] :
    ℕ → Subgroup (PointedHomotopySet X x₀ Y y₀)
  | 0 => ⊤
  | r + 1 => similaritySubgroup X x₀ Y y₀ r

section SimilaritySubgroupTheorems
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
  [AdmissibleCouple X x₀ Y y₀]

@[simp, grind =]
theorem coe_similaritySubgroup (r : ℕ) :
    ((similaritySubgroup X x₀ Y y₀ r : Subgroup (PointedHomotopySet X x₀ Y y₀)) :
      Set (PointedHomotopySet X x₀ Y y₀)) = similaritySet X x₀ Y y₀ r := by
  rw [similaritySubgroup]; rfl

@[simp, grind =]
theorem mem_similaritySubgroup_iff {r : ℕ} {α : PointedHomotopySet X x₀ Y y₀} :
    α ∈ similaritySubgroup X x₀ Y y₀ r ↔ IsHomotopySimilar r 1 α := by
  rw [← SetLike.mem_coe, coe_similaritySubgroup, mem_similaritySet_iff]

/-- Antitone monotonicity `[X, Y]^{(r₂ + 1)} ≤ [X, Y]^{(r₁ + 1)}` for `r₁ ≤ r₂`. -/
theorem similaritySubgroup_antitone :
    Antitone (similaritySubgroup X x₀ Y y₀) := by
  intro r₁ r₂ hr α hα
  rw [mem_similaritySubgroup_iff] at hα ⊢
  exact hα.anti hr

@[simp, grind =]
theorem similarityFiltration_zero :
    similarityFiltration X x₀ Y y₀ 0 = ⊤ := by
  rw [similarityFiltration]

@[simp, grind =]
theorem similarityFiltration_succ (r : ℕ) :
    similarityFiltration X x₀ Y y₀ (r + 1) = similaritySubgroup X x₀ Y y₀ r := by
  rw [similarityFiltration]

/-- For `r = 0`, every pointed homotopy class belongs to `similaritySubgroup X x₀ Y y₀ 0`, because
on `T : FinPointedSet 0 X x₀` (`T = {x₀}`) every pointed map restricts to the unique constant
pointed map `{x₀} → Y`. -/
@[simp]
theorem similaritySubgroup_zero_eq_top :
    similaritySubgroup X x₀ Y y₀ 0 = ⊤ := by
  ext α
  simp only [Subgroup.mem_top, iff_true, mem_similaritySubgroup_iff]
  rw [AdmissibleCouple.one_eq_const, isHomotopySimilar_const_left_iff]
  induction α with
  | hmk a =>
    refine ⟨a, rfl, (isMapSimilar_def 0 _ a).mpr ⟨singleMap (constBasedMap X Y x₀ y₀), ?_, ?_⟩⟩
    · intro c hc
      rw [support_singleMap, Finset.mem_singleton] at hc
      subst hc
      exact .refl _
    · rw [isCoherent_iff_restrictEnsemble_eq]
      intro T
      rw [restrictEnsemble_singleMap, restrictEnsemble_singleMap]
      congr 1
      rw [restrictBasedMap_eq_iff]
      intro x hx
      have hxx₀ : x = x₀ := by
        by_contra hne
        have hmem : x ∈ T.carrier \ {x₀} := ⟨hx, hne⟩
        have hpos : 0 < (T.carrier \ {x₀}).ncard :=
          (ncard_pos T.finite_diff).mpr ⟨x, hmem⟩
        exact Nat.not_lt_zero _ (hpos.trans_le T.ncard_diff_le)
      rw [hxx₀, constBasedMap_apply, a.2]

theorem similarityFiltration_one :
    similarityFiltration X x₀ Y y₀ 1 = ⊤ := by
  rw [similarityFiltration_succ, similaritySubgroup_zero_eq_top]

theorem similarityFiltration_antitone :
    Antitone (similarityFiltration X x₀ Y y₀) := by
  intro s₁ s₂ hs
  cases s₁ with
  | zero => rw [similarityFiltration_zero]; exact le_top
  | succ r₁ =>
    cases s₂ with
    | zero => exact absurd hs (Nat.not_succ_le_zero r₁)
    | succ r₂ =>
      rw [similarityFiltration_succ, similarityFiltration_succ]
      exact similaritySubgroup_antitone (Nat.succ_le_succ_iff.mp hs)

/-- Homotopy-class left multiplication invariance of `IsHomotopySimilar r`:
if `α ~_r β`, then `(γ * α) ~_r (γ * β)`. -/
theorem isHomotopySimilar_mul_left {r : ℕ}
    (γ : PointedHomotopySet X x₀ Y y₀) {α β : PointedHomotopySet X x₀ Y y₀}
    (hab : IsHomotopySimilar r α β) :
    IsHomotopySimilar r (γ * α) (γ * β) := by
  induction γ with
  | hmk c =>
    rcases (isHomotopySimilar_def r α β).mp hab with ⟨a, b, rfl, rfl, hsim⟩
    exact (isHomotopySimilar_def r _ _).mpr
      ⟨AdmissibleCouple.mapMul c a, AdmissibleCouple.mapMul c b,
        AdmissibleCouple.mk_mapMul_eq c a, AdmissibleCouple.mk_mapMul_eq c b,
        AdmissibleCouple.isMapSimilar_mapMul_left c hsim⟩

/-- Homotopy-class right multiplication invariance of `IsHomotopySimilar r`:
if `α ~_r β`, then `(α * γ) ~_r (β * γ)`. -/
theorem isHomotopySimilar_mul_right {r : ℕ}
    (γ : PointedHomotopySet X x₀ Y y₀) {α β : PointedHomotopySet X x₀ Y y₀}
    (hab : IsHomotopySimilar r α β) :
    IsHomotopySimilar r (α * γ) (β * γ) := by
  induction γ with
  | hmk c =>
    rcases (isHomotopySimilar_def r α β).mp hab with ⟨a, b, rfl, rfl, hsim⟩
    exact (isHomotopySimilar_def r _ _).mpr
      ⟨AdmissibleCouple.mapMul a c, AdmissibleCouple.mapMul b c,
        AdmissibleCouple.mk_mapMul_eq a c, AdmissibleCouple.mk_mapMul_eq b c,
        AdmissibleCouple.isMapSimilar_mapMul_right c hsim⟩

/-- Left-quotient subgroup characterization of `r`-similarity on `[X, Y]_*`:
`α ~_r β ↔ α⁻¹ * β ∈ similaritySubgroup X x₀ Y y₀ r`. -/
theorem isHomotopySimilar_iff_inv_mul_mem {r : ℕ}
    {α β : PointedHomotopySet X x₀ Y y₀} :
    IsHomotopySimilar r α β ↔ α⁻¹ * β ∈ similaritySubgroup X x₀ Y y₀ r := by
  rw [mem_similaritySubgroup_iff]
  constructor
  · intro h
    simpa [inv_mul_cancel] using isHomotopySimilar_mul_left α⁻¹ h
  · intro h
    simpa [mul_inv_cancel_left] using isHomotopySimilar_mul_left α h

/-- Right-quotient subgroup characterization of `r`-similarity on `[X, Y]_*`:
`α ~_r β ↔ β * α⁻¹ ∈ similaritySubgroup X x₀ Y y₀ r`. -/
theorem isHomotopySimilar_iff_mul_inv_mem {r : ℕ}
    {α β : PointedHomotopySet X x₀ Y y₀} :
    IsHomotopySimilar r α β ↔ β * α⁻¹ ∈ similaritySubgroup X x₀ Y y₀ r := by
  rw [mem_similaritySubgroup_iff]
  constructor
  · intro h
    simpa [mul_inv_cancel] using isHomotopySimilar_mul_right α⁻¹ h
  · intro h
    simpa [inv_mul_cancel_right] using isHomotopySimilar_mul_right α h

/-- For any admissible couple, `IsHomotopySimilar r` is an equivalence relation on
`PointedHomotopySet X x₀ Y y₀`. -/
theorem isEquiv_isHomotopySimilar (r : ℕ) :
    Equivalence (IsHomotopySimilar r :
      PointedHomotopySet X x₀ Y y₀ → PointedHomotopySet X x₀ Y y₀ → Prop) := by
  refine ⟨IsHomotopySimilar.refl r, ?_, ?_⟩
  · intro α β h
    rw [isHomotopySimilar_iff_inv_mul_mem] at h ⊢
    have hinv : (α⁻¹ * β)⁻¹ ∈ similaritySubgroup X x₀ Y y₀ r := inv_mem h
    simpa [mul_inv_rev, inv_inv] using hinv
  · intro α β γ hαβ hβγ
    rw [isHomotopySimilar_iff_inv_mul_mem] at hαβ hβγ ⊢
    have hmul : (α⁻¹ * β) * (β⁻¹ * γ) ∈ similaritySubgroup X x₀ Y y₀ r := mul_mem hαβ hβγ
    simpa [mul_assoc, mul_inv_cancel_left] using hmul

/-- For every admissible couple and `r : ℕ`, `similaritySubgroup X x₀ Y y₀ r` is a normal subgroup
of `PointedHomotopySet X x₀ Y y₀`. -/
theorem normal_similaritySubgroup (r : ℕ) :
    (similaritySubgroup X x₀ Y y₀ r).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  have h1 : (g⁻¹)⁻¹ * (n * g⁻¹) ∈ similaritySubgroup X x₀ Y y₀ r := by
    rw [← isHomotopySimilar_iff_inv_mul_mem, isHomotopySimilar_iff_mul_inv_mem]
    simpa [mul_assoc] using hn
  simpa [inv_inv, mul_assoc] using h1

/-- `Subgroup.Normal` instance for `similaritySubgroup X x₀ Y y₀ r`. -/
instance instNormalSimilaritySubgroup (r : ℕ) :
    (similaritySubgroup X x₀ Y y₀ r).Normal :=
  normal_similaritySubgroup r

/-- Every term `similarityFiltration X x₀ Y y₀ s` of the similarity filtration is a normal subgroup
of `PointedHomotopySet X x₀ Y y₀`. -/
theorem normal_similarityFiltration (s : ℕ) :
    (similarityFiltration X x₀ Y y₀ s).Normal := by
  cases s with
  | zero => rw [similarityFiltration_zero]; infer_instance
  | succ r => rw [similarityFiltration_succ]; infer_instance

/-- `Subgroup.Normal` instance for `similarityFiltration X x₀ Y y₀ s`. -/
instance instNormalSimilarityFiltration (s : ℕ) :
    (similarityFiltration X x₀ Y y₀ s).Normal :=
  normal_similarityFiltration s

end SimilaritySubgroupTheorems

/-! ### 3. N-series commutator theorem and lower central series (§4, Theorem 4.3) -/

/-- The 4-fold comultiplication commutator map `ζ : (X, x₀) → (X ∨ X, base)` constructed from
`comul` and `coinv` so that `[(a ∨̲̅ b) ∘ ζ] = [a] * [b] * [a]⁻¹ * [b]⁻¹ = ⁅[a], [b]⁆` in
`PointedHomotopySet X x₀ Y y₀`. -/
def AdmissibleCouple.commutatorComulBasedMap (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Y : Type*) [TopologicalSpace Y] (y₀ : Y) [AdmissibleCouple X x₀ Y y₀] :
    BasedMap X (WedgeSum (fun _ : Bool ↦ x₀)) x₀ (WedgeSum.base (fun _ : Bool ↦ x₀)) :=
  let μ := AdmissibleCouple.comul (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)
  let ν := AdmissibleCouple.coinv (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)
  let i₀ := wedgeInclBasedMap (fun _ : Bool ↦ x₀) false
  let i₁ := wedgeInclBasedMap (fun _ : Bool ↦ x₀) true
  let j₀ := compBasedMap i₀ ν
  let j₁ := compBasedMap i₁ ν
  let w₁₂ := compBasedMap (wedgeBasedMap i₀ i₁) μ
  let w₁₂₃ := compBasedMap (wedgeBasedMap w₁₂ j₀) μ
  compBasedMap (wedgeBasedMap w₁₂₃ j₁) μ

section CommutatorAndLCS
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
  [AdmissibleCouple X x₀ Y y₀]

namespace AdmissibleCouple

/-- Commutator identity for `commutatorComulBasedMap`: for any `a, b : BasedMap X Y x₀ y₀`,
`[(a ∨̲̅ b) ∘ ζ] = ⁅[a], [b]⁆` in `[X, Y]_*`. -/
theorem mk_comp_commutatorComulBasedMap (a b : BasedMap X Y x₀ y₀) :
    PointedHomotopySet.mk
      (compBasedMap (wedgeBasedMap a b) (commutatorComulBasedMap X x₀ Y y₀)) =
      ⁅PointedHomotopySet.mk a, PointedHomotopySet.mk b⁆ := by
  have hcomp :
      compBasedMap (wedgeBasedMap a b) (commutatorComulBasedMap X x₀ Y y₀) =
        mapMul (mapMul (mapMul a b) (mapInv a)) (mapInv b) := by
    let μ := comul (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)
    let ν := coinv (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)
    let i₀ := wedgeInclBasedMap (fun _ : Bool ↦ x₀) false
    let i₁ := wedgeInclBasedMap (fun _ : Bool ↦ x₀) true
    let j₀ := compBasedMap i₀ ν
    let j₁ := compBasedMap i₁ ν
    let w₁₂ := compBasedMap (wedgeBasedMap i₀ i₁) μ
    let w₁₂₃ := compBasedMap (wedgeBasedMap w₁₂ j₀) μ
    have h_i₀ : compBasedMap (wedgeBasedMap a b) i₀ = a := by
      apply Subtype.ext; ext z; simp [i₀]
    have h_i₁ : compBasedMap (wedgeBasedMap a b) i₁ = b := by
      apply Subtype.ext; ext z; simp [i₁]
    have h_j₀ : compBasedMap (wedgeBasedMap a b) j₀ = mapInv a := by
      rw [mapInv_def]; apply Subtype.ext; ext z; simp [j₀, i₀, ν]
    have h_j₁ : compBasedMap (wedgeBasedMap a b) j₁ = mapInv b := by
      rw [mapInv_def]; apply Subtype.ext; ext z; simp [j₁, i₁, ν]
    have hw_dist (u v : BasedMap X (WedgeSum (fun _ : Bool ↦ x₀)) x₀ (WedgeSum.base _)) :
        compBasedMap (wedgeBasedMap a b) (compBasedMap (wedgeBasedMap u v) μ) =
          mapMul (compBasedMap (wedgeBasedMap a b) u)
            (compBasedMap (wedgeBasedMap a b) v) := by
      rw [mapMul_def]; apply Subtype.ext; ext z
      simp only [compBasedMap_apply, μ]
      generalize (comul (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)).1 z = w
      induction w using WedgeSum.ind with
      | base => simp
      | incl k y => cases k <;> simp
    rw [commutatorComulBasedMap]
    change compBasedMap (wedgeBasedMap a b) (compBasedMap (wedgeBasedMap w₁₂₃ j₁) μ) = _
    rw [hw_dist w₁₂₃ j₁, h_j₁]
    congr 1
    change compBasedMap (wedgeBasedMap a b) (compBasedMap (wedgeBasedMap w₁₂ j₀) μ) = _
    rw [hw_dist w₁₂ j₀, h_j₀]
    congr 1
    change compBasedMap (wedgeBasedMap a b) (compBasedMap (wedgeBasedMap i₀ i₁) μ) = _
    rw [hw_dist i₀ i₁, h_i₀, h_i₁]
  rw [hcomp, mk_mapMul_eq, mk_mapMul_eq, mk_mapMul_eq, mk_mapInv_eq, mk_mapInv_eq,
    commutatorElement_def]

/-- Whenever either `d` or `e` is pointed-nullhomotopic (`[d] = 1` or `[e] = 1` in `[X, Y]_*`),
`(d ∨̲̅ e) ∘ ζ` is pointed-nullhomotopic (`[(d ∨̲̅ e) ∘ ζ] = 1`). -/
theorem homotopicRel_const_comp_commutatorComulBasedMap {d e : BasedMap X Y x₀ y₀}
    (hde : d.1.HomotopicRel (constBasedMap X Y x₀ y₀).1 {x₀} ∨
      e.1.HomotopicRel (constBasedMap X Y x₀ y₀).1 {x₀}) :
    (compBasedMap (wedgeBasedMap d e) (commutatorComulBasedMap X x₀ Y y₀)).1.HomotopicRel
      (constBasedMap X Y x₀ y₀).1 {x₀} := by
  rw [← PointedHomotopySet.mk_eq_mk_iff, mk_constBasedMap, const_eq_one,
    mk_comp_commutatorComulBasedMap]
  rcases hde with hd | he
  · have hd1 : PointedHomotopySet.mk d = 1 := by
      rw [one_eq_const, ← mk_constBasedMap, PointedHomotopySet.mk_eq_mk_iff]
      exact hd
    rw [hd1, commutatorElement_one_left]
  · have he1 : PointedHomotopySet.mk e = 1 := by
      rw [one_eq_const, ← mk_constBasedMap, PointedHomotopySet.mk_eq_mk_iff]
      exact he
    rw [he1, commutatorElement_one_right]

end AdmissibleCouple

/-- The similarity filtration `M^s = similarityFiltration X x₀ Y y₀ s` is an N-series on `[X, Y]_*`:
for all `p, q : ℕ`, `⁅M^p, M^q⁆ ≤ M^{p + q}`. -/
theorem commutator_similarityFiltration_le (p q : ℕ) :
    ⁅similarityFiltration X x₀ Y y₀ p, similarityFiltration X x₀ Y y₀ q⁆ ≤
      similarityFiltration X x₀ Y y₀ (p + q) := by
  rcases p with _ | r₁
  · rw [zero_add, similarityFiltration_zero]
    exact Subgroup.commutator_le.mpr fun g _ h hh ↦ by
      rw [commutatorElement_def]
      exact mul_mem ((normal_similarityFiltration q).conj_mem h hh g) (inv_mem hh)
  · rcases q with _ | r₂
    · rw [add_zero, similarityFiltration_zero]
      exact Subgroup.commutator_le.mpr fun g hg h _ ↦ by
        have hconj : h * g⁻¹ * h⁻¹ ∈ similarityFiltration X x₀ Y y₀ (r₁ + 1) :=
          (normal_similarityFiltration (r₁ + 1)).conj_mem g⁻¹ (inv_mem hg) h
        have hprod := mul_mem hg hconj
        simpa only [commutatorElement_def, mul_assoc] using hprod
    · refine Subgroup.commutator_le.mpr fun α hα β hβ ↦ ?_
      rw [similarityFiltration_succ, mem_similaritySubgroup_iff, AdmissibleCouple.one_eq_const,
        isHomotopySimilar_const_left_iff] at hα hβ
      rcases hα with ⟨a, rfl, ha⟩
      rcases hβ with ⟨b, rfl, hb⟩
      rcases (isMapSimilar_def r₁ _ a).mp ha with ⟨D, hD_supp, hD_coh⟩
      rcases (isMapSimilar_def r₂ _ b).mp hb with ⟨E, hE_supp, hE_coh⟩
      rw [show r₁ + 1 + (r₂ + 1) = (r₁ + r₂ + 1) + 1 by omega, similarityFiltration_succ,
        mem_similaritySubgroup_iff, AdmissibleCouple.one_eq_const, isHomotopySimilar_const_left_iff]
      let ζ := AdmissibleCouple.commutatorComulBasedMap X x₀ Y y₀
      refine ⟨compBasedMap (wedgeBasedMap a b) ζ,
        AdmissibleCouple.mk_comp_commutatorComulBasedMap a b, ?_⟩
      classical
      let F₁ := wedgeEnsembleBilin (x₀ := fun _ : Bool ↦ x₀) D (singleMap b)
      let F₂ := wedgeEnsembleBilin (x₀ := fun _ : Bool ↦ x₀) (singleMap a) E
      let F₃ := wedgeEnsembleBilin (x₀ := fun _ : Bool ↦ x₀) D E
      let F := F₁ + F₂ - F₃
      have hF_coh :
          IsCoherent (r₁ + r₂ + 1) F
            (singleMap (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) a b)) := by
        rw [isCoherent_def]
        have hident : F - singleMap (wedgeBasedMap (x₀ := fun _ : Bool ↦ x₀) a b) =
            -(wedgeEnsembleBilin (x₀ := fun _ : Bool ↦ x₀)
              (D - singleMap a) (E - singleMap b)) := by
          simp only [F, F₁, F₂, F₃, map_sub, LinearMap.sub_apply, wedgeEnsembleBilin_singleMap]
          abel
        rw [hident]
        refine neg_mem ?_
        rw [show r₁ + r₂ + 1 + 1 = (r₁ + 1) + (r₂ + 1) by omega]
        exact wedgeEnsembleBilin_mem_coherentSubgroup
          ((isCoherent_def r₁ D (singleMap a)).mp hD_coh)
          ((isCoherent_def r₂ E (singleMap b)).mp hE_coh)
      refine (isMapSimilar_def (r₁ + r₂ + 1) _ _).mpr ⟨precompEnsemble ζ F, ?_, ?_⟩
      · intro g hg
        rw [precompEnsemble_def] at hg
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hg) with ⟨w, hw, rfl⟩
        have hw_or : w ∈ F₁.support ∨ w ∈ F₂.support ∨ w ∈ F₃.support := by
          rcases Finset.mem_union.mp (Finsupp.support_sub hw) with hw12 | hw3
          · rcases Finset.mem_union.mp (Finsupp.support_add hw12) with hw1 | hw2
            · exact .inl hw1
            · exact .inr (.inl hw2)
          · exact .inr (.inr hw3)
        rcases hw_or with hw1 | hw2 | hw3
        · rcases mem_support_wedgeEnsembleBilin hw1 with ⟨d, hd, b', hb', rfl⟩
          rw [support_singleMap, Finset.mem_singleton] at hb'
          rw [hb']
          exact AdmissibleCouple.homotopicRel_const_comp_commutatorComulBasedMap
            (.inl (hD_supp d hd))
        · rcases mem_support_wedgeEnsembleBilin hw2 with ⟨a', ha', e, he, rfl⟩
          rw [support_singleMap, Finset.mem_singleton] at ha'
          rw [ha']
          exact AdmissibleCouple.homotopicRel_const_comp_commutatorComulBasedMap
            (.inr (hE_supp e he))
        · rcases mem_support_wedgeEnsembleBilin hw3 with ⟨d, hd, _, _, rfl⟩
          exact AdmissibleCouple.homotopicRel_const_comp_commutatorComulBasedMap
            (.inl (hD_supp d hd))
      · simpa only [precompEnsemble_singleMap] using hF_coh.precomp ζ

/-- For every admissible couple and `r : ℕ`, the `(r + 1)`-th term of the lower central series
`(⊤ : Subgroup [X, Y]_*).lowerCentralSeries r` is contained in `similaritySubgroup X x₀ Y y₀ r`
(`γ^{r + 1}[X, Y]_* ⊆ [X, Y]^{(r + 1)}`). -/
theorem lowerCentralSeries_le_similaritySubgroup (r : ℕ) :
    (⊤ : Subgroup (PointedHomotopySet X x₀ Y y₀)).lowerCentralSeries r ≤
      similaritySubgroup X x₀ Y y₀ r := by
  induction r with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero, similaritySubgroup_zero_eq_top]
  | succ r ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    refine (Subgroup.commutator_mono ih le_rfl).trans ?_
    rw [← similarityFiltration_succ r, ← similarityFiltration_one,
      ← similarityFiltration_succ (r + 1)]
    exact commutator_similarityFiltration_le (r + 1) 1

end CommutatorAndLCS

end Papers.arxiv_2406_02526
