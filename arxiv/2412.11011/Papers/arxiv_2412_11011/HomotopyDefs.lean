module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v1), https://arxiv.org/abs/2412.11011v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.ConstructionsDefs

/-!
# Limit-Space Subspaces, Paths, Homotopies, and Fundamental Groupoid Carriers

Limit-space subspaces and topological-notions bridges, preconvergence and limit-space paths and
loops, path concatenation function `pathConcatFun`, homotopies, the homotopy category carrier
`HoLimCat`, relative path homotopies, and the fundamental groupoid object wrapper for Chapters 3
and 4 of `arXiv:2412.11011v1` (Rodrigo Santos Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.pathConcatFun`, `Preconvergence.Path`, `Preconvergence.Loop`:
  piecewise path concatenation on `[0, 1]` and paths/loops in preconvergence spaces.
- `Papers.arxiv_2412_11011.ConvergenceSpace.subspace`, `Path`, `Loop`, `Homotopy`, `Homotopic`,
  `CategoryTheory.HoLimCat`, `Path.Homotopy`, `Path.Homotopic`, `FundamentalGroupoid`: limit-space
  subspaces, paths, free and relative homotopies, homotopy category carrier, and fundamental
  groupoid objects.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v1` (`TCC-Arxiv.tex`): `\label{sec3.1}`,
  `\label{symbol:groupoid}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology Topology
open scoped Filter


section PreconvergencePaths

universe u

/-- Piecewise concatenation `(γ * γ')(t)` on `unitInterval`, traversing `γ` on `[0, 1/2]` and
`γ'` on `[1/2, 1]`. -/
noncomputable def pathConcatFun {X : Type u} (γ γ' : unitInterval → X) (t : unitInterval) : X :=
  if h : (t : ℝ) ≤ 1 / 2 then
    γ ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩
  else
    γ' ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩

theorem pathConcatFun_def {X : Type u} (γ γ' : unitInterval → X) (t : unitInterval) :
    pathConcatFun γ γ' t =
      if h : (t : ℝ) ≤ 1 / 2 then
        γ ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩
      else
        γ' ⟨2 * (t : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩ := rfl

@[simp] theorem pathConcatFun_zero {X : Type u} (γ γ' : unitInterval → X) :
    pathConcatFun γ γ' 0 = γ 0 := by
  have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by change (0 : ℝ) ≤ 1 / 2; norm_num
  rw [pathConcatFun_def, dite_eq_left_of_eq_true (eq_true h0)]
  congr 1; ext; simp

@[simp] theorem pathConcatFun_one {X : Type u} (γ γ' : unitInterval → X) :
    pathConcatFun γ γ' 1 = γ' 1 := by
  have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by change ¬ (1 : ℝ) ≤ 1 / 2; norm_num
  rw [pathConcatFun_def, dite_eq_right_of_eq_false (eq_false h1)]
  congr 1; ext; change 2 * (1 : ℝ) - 1 = 1; norm_num

theorem pathConcatFun_of_le_half {X : Type u} (γ γ' : unitInterval → X) {t : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 2) :
    pathConcatFun γ γ' t =
      γ ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ :=
  dite_eq_left_of_eq_true (eq_true ht)

theorem pathConcatFun_of_half_lt {X : Type u} (γ γ' : unitInterval → X) {t : unitInterval}
    (ht : 1 / 2 < (t : ℝ)) :
    pathConcatFun γ γ' t =
      γ' ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht.le, t.2.2⟩⟩ :=
  dite_eq_right_of_eq_false (eq_false (not_le.2 ht))

theorem pathConcatFun_of_half_le {X : Type u} (γ γ' : unitInterval → X) (hjoin : γ 1 = γ' 0)
    {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    pathConcatFun γ γ' t =
      γ' ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩ := by
  by_cases hle : (t : ℝ) ≤ 1 / 2
  · have heq : (t : ℝ) = 1 / 2 := le_antisymm hle ht
    rw [pathConcatFun_of_le_half γ γ' hle]
    have h1 : (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, hle⟩⟩ :
        unitInterval) = 1 := by ext; simp [heq]
    have h0 : (⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩ :
        unitInterval) = 0 := by ext; simp [heq]
    rw [h1, h0, hjoin]
  · exact pathConcatFun_of_half_lt γ γ' (not_le.1 hle)

namespace Preconvergence

/-- A path from `x` to `y` in a preconvergence space `(X, L)`, i.e., a continuous map from
`(unitInterval, ofTopologicalSpace unitInterval)` to `(X, L)` sending `0` to `x` and `1` to `y`. -/
@[ext]
structure Path {X : Type u} (L : Preconvergence X) (x y : X) where
  /-- Underlying bundled continuous map from `[0, 1]` to `(X, L)`. -/
  toContinuousMap : ContinuousMap (ofTopologicalSpace unitInterval) L
  /-- Initial endpoint condition `γ(0) = x`. -/
  source' : toContinuousMap 0 = x
  /-- Terminal endpoint condition `γ(1) = y`. -/
  target' : toContinuousMap 1 = y

/-- A loop at `x` in a preconvergence space `(X, L)` is a path from `x` to `x`. -/
abbrev Loop {X : Type u} (L : Preconvergence X) (x : X) : Type u := Path L x x
theorem loop_def {X : Type u} (L : Preconvergence X) (x : X) : Loop L x = Path L x x := rfl

namespace Path

variable {X : Type u} {L : Preconvergence X} {x y : X}

/-- Coercion of a `Preconvergence.Path` to a function `unitInterval → X`. -/
instance instFunLike : FunLike (Path L x y) unitInterval X where
  coe γ := ⇑γ.toContinuousMap
  coe_injective _ _ h := by ext t; exact congrFun h t

@[simp, grind =] theorem coe_toContinuousMap (γ : Path L x y) : ⇑γ.toContinuousMap = ⇑γ := rfl
@[simp, grind =] theorem apply_zero (γ : Path L x y) : γ 0 = x := γ.source'
@[simp, grind =] theorem apply_one (γ : Path L x y) : γ 1 = y := γ.target'
/-- Continuity of the underlying function of `γ : Preconvergence.Path L x y`. -/
theorem isContinuous (γ : Path L x y) : IsContinuous (ofTopologicalSpace unitInterval) L ⇑γ :=
  γ.toContinuousMap.isContinuous

end Path

end Preconvergence

end PreconvergencePaths

/-! ### Chapters 3 and 4: Limit-Space Subspaces, Paths, Homotopies, and Fundamental Groupoid -/

section LimitSpaceHomotopy

universe u v w

namespace ConvergenceSpace
open _root_.ConvergenceSpace
open _root_.ConvergenceSpace (ContinuousMap)

section SubspaceAndTopologicalNotions

variable {X : Type u} [ConvergenceSpace X]

/-- Subspace `ConvergenceSpace` structure on `S : Set X`, induced by `Subtype.val : ↥S → X`. -/
@[instance_reducible]
def subspace (S : Set X) : ConvergenceSpace ↥S :=
  induced (fun _ : PUnit.{1} ↦ (Subtype.val : ↥S → X))
theorem subspace_def (S : Set X) :
    subspace S = induced (fun _ : PUnit.{1} ↦ (Subtype.val : ↥S → X)) := rfl
@[grind norm] theorem converges_subspace_iff (S : Set X) (𝔵 : Filter ↥S) (x : ↥S) :
    @Converges ↥S (subspace S) 𝔵 x ↔ Converges (Filter.map Subtype.val 𝔵) x.1 := by
  rw [subspace_def, converges_induced_iff]; exact ⟨fun h ↦ h PUnit.unit, fun h _ ↦ h⟩
/-- Inclusion `Subtype.val : ↥S → X` is continuous from `(↥S, subspace S)` to `X`. -/
theorem isContinuous_subtype_val (S : Set X) : @IsContinuous ↥S X (subspace S) _ Subtype.val :=
  isContinuous_induced_apply (fun _ : PUnit.{1} ↦ (Subtype.val : ↥S → X)) PUnit.unit
/-- Universal property of `ConvergenceSpace.subspace` for maps into `↥S`. -/
theorem isContinuous_subspace_iff {Y : Type v} [ConvergenceSpace Y] (S : Set X) (f : Y → ↥S) :
    @IsContinuous Y ↥S _ (subspace S) f ↔ IsContinuous (Subtype.val ∘ f) := by
  rw [subspace_def, isContinuous_induced_iff]; exact ⟨fun h ↦ h PUnit.unit, fun h _ ↦ h⟩

/-- Inherence of `S : Set X` in a `ConvergenceSpace X`. -/
def inherence (S : Set X) : Set X := (Preconvergence.ofConvergenceSpace X).inherence S
theorem inherence_def (S : Set X) :
    inherence S = (Preconvergence.ofConvergenceSpace X).inherence S := rfl
@[simp, grind =] theorem preconvergence_inherence_ofConvergenceSpace (S : Set X) :
    (Preconvergence.ofConvergenceSpace X).inherence S = inherence S := rfl
@[simp, grind =] theorem mem_inherence_iff {S : Set X} {x : X} :
    x ∈ inherence S ↔ ∀ (F : Filter X) [F.NeBot], Converges F x → S ∈ F := Iff.rfl

/-- Openness of `S : Set X` in a `ConvergenceSpace X` (`S ⊆ inherence S`). -/
def IsOpen (S : Set X) : Prop := (Preconvergence.ofConvergenceSpace X).IsOpen S
theorem isOpen_def (S : Set X) : IsOpen S = (Preconvergence.ofConvergenceSpace X).IsOpen S := rfl
@[simp, grind =] theorem preconvergence_isOpen_ofConvergenceSpace_iff (S : Set X) :
    (Preconvergence.ofConvergenceSpace X).IsOpen S ↔ IsOpen S := Iff.rfl
@[grind =] theorem isOpen_iff {S : Set X} : IsOpen S ↔ S ⊆ inherence S := Iff.rfl

variable (X) in
/-- Topological modification `𝒪(X)` of a `ConvergenceSpace X`. -/
@[instance_reducible]
def topologicalModification : TopologicalSpace X :=
  (Preconvergence.ofConvergenceSpace X).topologicalModification
variable (X) in
theorem topologicalModification_def :
    topologicalModification X = (Preconvergence.ofConvergenceSpace X).topologicalModification := rfl
variable (X) in
@[simp] theorem preconvergence_topologicalModification_ofConvergenceSpace :
    (Preconvergence.ofConvergenceSpace X).topologicalModification = topologicalModification X := rfl
@[grind norm] theorem isOpen_topologicalModification_iff (S : Set X) :
    @TopologicalSpace.IsOpen X (topologicalModification X) S ↔ IsOpen S := Iff.rfl

/-- Adherence `adh(S)` of `S : Set X` in a `ConvergenceSpace X`. -/
def adherence (S : Set X) : Set X := (Preconvergence.ofConvergenceSpace X).adherence S
theorem adherence_def (S : Set X) :
    adherence S = (Preconvergence.ofConvergenceSpace X).adherence S := rfl
@[simp, grind =] theorem preconvergence_adherence_ofConvergenceSpace (S : Set X) :
    (Preconvergence.ofConvergenceSpace X).adherence S = adherence S := rfl
@[simp, grind =] theorem mem_adherence_iff {S : Set X} {x : X} :
    x ∈ adherence S ↔ ∃ (F : Filter X), F.NeBot ∧ Filter.Meshes F S ∧ Converges F x := by
  rw [adherence, Preconvergence.mem_adherence_iff]
  exact exists_congr fun _ ↦
    ⟨fun ⟨hF, hm, hc⟩ ↦ ⟨hF, hm, hc⟩, fun ⟨hF, hm, hc⟩ ↦ ⟨hF, hm, hc⟩⟩

/-- Closedness of `S : Set X` in a `ConvergenceSpace X` (`IsOpen Sᶜ`). -/
def IsClosed (S : Set X) : Prop := (Preconvergence.ofConvergenceSpace X).IsClosed S
theorem isClosed_def (S : Set X) :
    IsClosed S = (Preconvergence.ofConvergenceSpace X).IsClosed S := rfl
@[simp, grind =] theorem preconvergence_isClosed_ofConvergenceSpace_iff (S : Set X) :
    (Preconvergence.ofConvergenceSpace X).IsClosed S ↔ IsClosed S := Iff.rfl
@[grind =] theorem isClosed_iff {S : Set X} : IsClosed S ↔ IsOpen Sᶜ := Iff.rfl

variable (X) in
/-- Compactness of a `ConvergenceSpace X` via convergent Aarnes--Andenaes subnets. -/
def IsCompact : Prop := (Preconvergence.ofConvergenceSpace X).IsCompact
variable (X) in
theorem isCompact_def : IsCompact X = (Preconvergence.ofConvergenceSpace X).IsCompact := rfl
variable (X) in
@[simp, grind =] theorem preconvergence_isCompact_ofConvergenceSpace_iff :
    (Preconvergence.ofConvergenceSpace X).IsCompact ↔ IsCompact X := Iff.rfl
variable (X) in
@[grind =] theorem isCompact_iff :
    IsCompact X ↔ ∀ φ : Net X, ∃ (ψ : Net X) (x : X),
      IsAASubnet φ.toFun ψ.toFun ∧ Converges ψ.inducedFilter x := Iff.rfl

/-- Local convergence cover (local convergence system) at `x : X` in a `ConvergenceSpace X`. -/
def isLocalConvergenceCover (𝒞 : Set (Set X)) (x : X) : Prop :=
  (Preconvergence.ofConvergenceSpace X).isLocalConvergenceCover 𝒞 x
theorem isLocalConvergenceCover_def (𝒞 : Set (Set X)) (x : X) :
    isLocalConvergenceCover 𝒞 x =
      (Preconvergence.ofConvergenceSpace X).isLocalConvergenceCover 𝒞 x := rfl
@[simp, grind =] theorem preconvergence_isLocalConvergenceCover_ofConvergenceSpace_iff
    (𝒞 : Set (Set X)) (x : X) :
    (Preconvergence.ofConvergenceSpace X).isLocalConvergenceCover 𝒞 x ↔
      isLocalConvergenceCover 𝒞 x := Iff.rfl
@[grind =] theorem isLocalConvergenceCover_iff {𝒞 : Set (Set X)} {x : X} :
    isLocalConvergenceCover 𝒞 x ↔
      ∀ (F : Filter X) [F.NeBot], Converges F x → ∃ C ∈ 𝒞, C ∈ F := Iff.rfl

/-- Global convergence cover (convergence system) on a `ConvergenceSpace X`. -/
def isConvergenceCover (𝒞 : Set (Set X)) : Prop :=
  (Preconvergence.ofConvergenceSpace X).isConvergenceCover 𝒞
theorem isConvergenceCover_def (𝒞 : Set (Set X)) :
    isConvergenceCover 𝒞 = (Preconvergence.ofConvergenceSpace X).isConvergenceCover 𝒞 := rfl
@[simp, grind =] theorem preconvergence_isConvergenceCover_ofConvergenceSpace_iff
    (𝒞 : Set (Set X)) :
    (Preconvergence.ofConvergenceSpace X).isConvergenceCover 𝒞 ↔ isConvergenceCover 𝒞 := Iff.rfl
@[grind =] theorem isConvergenceCover_iff {𝒞 : Set (Set X)} :
    isConvergenceCover 𝒞 ↔ ∀ x : X, isLocalConvergenceCover 𝒞 x := Iff.rfl

end SubspaceAndTopologicalNotions

section PathsAndHomotopy

/-- A path from `x` to `y` in a `ConvergenceSpace X`, i.e., a continuous map from `unitInterval`
(with `ofTopologicalSpace unitInterval`) to `X` sending `0` to `x` and `1` to `y`. -/
@[ext]
structure Path {X : Type u} [ConvergenceSpace X] (x y : X) where
  /-- Underlying bundled continuous map from `[0, 1]` to `X`. -/
  toContinuousMap : @ContinuousMap unitInterval X (ofTopologicalSpace unitInterval) _
  /-- Initial endpoint condition `γ(0) = x`. -/
  source' : toContinuousMap 0 = x
  /-- Terminal endpoint condition `γ(1) = y`. -/
  target' : toContinuousMap 1 = y

/-- A loop based at `x` in a `ConvergenceSpace X` is a path from `x` to `x`. -/
abbrev Loop {X : Type u} [ConvergenceSpace X] (x : X) : Type u := Path x x
theorem loop_def {X : Type u} [ConvergenceSpace X] (x : X) : Loop x = Path x x := rfl

namespace Path

variable {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y] {x y : X}

/-- Coercion of a `ConvergenceSpace.Path` to a function `unitInterval → X`. -/
instance instFunLike : FunLike (Path x y) unitInterval X where
  coe γ := ⇑γ.toContinuousMap
  coe_injective _ _ h := by ext t; exact congrFun h t

@[simp, grind =] theorem coe_toContinuousMap (γ : Path x y) : ⇑γ.toContinuousMap = ⇑γ := rfl
@[simp, grind =] theorem coe_mk
    (f : @ContinuousMap unitInterval X (ofTopologicalSpace unitInterval) _)
    (h₀ : f 0 = x) (h₁ : f 1 = y) : ⇑(Path.mk f h₀ h₁) = ⇑f := rfl
@[simp, grind =] theorem apply_zero (γ : Path x y) : γ 0 = x := γ.source'
@[simp, grind =] theorem apply_one (γ : Path x y) : γ 1 = y := γ.target'
/-- Continuity of the underlying function of a `ConvergenceSpace.Path`. -/
theorem isContinuous (γ : Path x y) :
    @IsContinuous unitInterval X (ofTopologicalSpace unitInterval) _ ⇑γ :=
  @_root_.ConvergenceSpace.ContinuousMap.isContinuous_toFun
    unitInterval X (ofTopologicalSpace unitInterval) _ γ.toContinuousMap

/-- Constant path at `x : X`. -/
def refl (x : X) : Path x x where
  toContinuousMap :=
    @_root_.ConvergenceSpace.ContinuousMap.mk unitInterval X (ofTopologicalSpace unitInterval) _
      (fun _ ↦ x) (@isContinuous_const unitInterval X (ofTopologicalSpace unitInterval) _ x)
  source' := rfl
  target' := rfl
theorem refl_def (x : X) :
    Path.refl x =
      { toContinuousMap :=
          @_root_.ConvergenceSpace.ContinuousMap.mk
            unitInterval X (ofTopologicalSpace unitInterval) _
            (fun _ ↦ x) (@isContinuous_const unitInterval X (ofTopologicalSpace unitInterval) _ x)
        source' := rfl, target' := rfl } := rfl
@[simp, grind =] theorem refl_apply (x : X) (t : unitInterval) : Path.refl x t = x := rfl

/-- Reversed path from `y` to `x`, precomposing `γ` with `unitInterval.symm` (`t ↦ 1 - t`). -/
def symm (γ : Path x y) : Path y x where
  toContinuousMap :=
    @_root_.ConvergenceSpace.ContinuousMap.comp unitInterval unitInterval X
      (ofTopologicalSpace unitInterval) (ofTopologicalSpace unitInterval) _ γ.toContinuousMap
      (@_root_.ConvergenceSpace.ContinuousMap.mk unitInterval unitInterval
        (ofTopologicalSpace unitInterval) (ofTopologicalSpace unitInterval) unitInterval.symm
        ((isContinuous_ofTopologicalSpace_iff unitInterval.symm).mpr unitInterval.continuous_symm))
  source' := by change γ (unitInterval.symm 0) = y; rw [unitInterval.symm_zero, γ.apply_one]
  target' := by change γ (unitInterval.symm 1) = x; rw [unitInterval.symm_one, γ.apply_zero]
theorem symm_def (γ : Path x y) :
    γ.symm.toContinuousMap =
      @_root_.ConvergenceSpace.ContinuousMap.comp unitInterval unitInterval X
        (ofTopologicalSpace unitInterval) (ofTopologicalSpace unitInterval) _ γ.toContinuousMap
        (@_root_.ConvergenceSpace.ContinuousMap.mk unitInterval unitInterval
          (ofTopologicalSpace unitInterval) (ofTopologicalSpace unitInterval) unitInterval.symm
          ((isContinuous_ofTopologicalSpace_iff unitInterval.symm).mpr
            unitInterval.continuous_symm)) := rfl
@[simp, grind =] theorem symm_apply (γ : Path x y) (t : unitInterval) :
    γ.symm t = γ (unitInterval.symm t) := rfl
@[simp, grind =] theorem symm_symm (γ : Path x y) : γ.symm.symm = γ := by
  ext t; change γ (unitInterval.symm (unitInterval.symm t)) = γ t; rw [unitInterval.symm_symm]

/-- Pushforward of `γ : Path x y` along `f : ContinuousMap X Y`. -/
def map (f : ContinuousMap X Y) (γ : Path x y) : Path (f x) (f y) where
  toContinuousMap :=
    @_root_.ConvergenceSpace.ContinuousMap.comp
      unitInterval X Y (ofTopologicalSpace unitInterval) _ _ f γ.toContinuousMap
  source' := by change f (γ 0) = f x; rw [γ.apply_zero]
  target' := by change f (γ 1) = f y; rw [γ.apply_one]
theorem map_def (f : ContinuousMap X Y) (γ : Path x y) :
    (Path.map f γ).toContinuousMap =
      @_root_.ConvergenceSpace.ContinuousMap.comp unitInterval X Y
        (ofTopologicalSpace unitInterval) _ _ f γ.toContinuousMap := rfl
@[simp, grind =] theorem map_apply (f : ContinuousMap X Y) (γ : Path x y) (t : unitInterval) :
    Path.map f γ t = f (γ t) := rfl

end Path

/-- A homotopy between `f g : ContinuousMap X Y`, defined directly as a continuous map
`H : [0, 1] → ContinuousMap X Y` into the continuous-convergence function space with `H 0 = f` and
`H 1 = g`. -/
@[ext]
structure Homotopy {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]
    (f g : ContinuousMap X Y) where
  /-- Underlying path in the exponential object `ContinuousMap X Y`. -/
  toContinuousMap :
    @ContinuousMap unitInterval (ContinuousMap X Y) (ofTopologicalSpace unitInterval) _
  /-- Initial value `H(0) = f`. -/
  map_zero : toContinuousMap 0 = f
  /-- Terminal value `H(1) = g`. -/
  map_one : toContinuousMap 1 = g

namespace Homotopy

variable {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]
variable {f g : ContinuousMap X Y}

/-- Coercion of a `ConvergenceSpace.Homotopy` to `unitInterval → ContinuousMap X Y`. -/
instance instFunLike : FunLike (Homotopy f g) unitInterval (ContinuousMap X Y) where
  coe H := ⇑H.toContinuousMap
  coe_injective _ _ h := by ext t x; exact DFunLike.congr_fun (congrFun h t) x

@[simp, grind =] theorem coe_toContinuousMap (H : Homotopy f g) : ⇑H.toContinuousMap = ⇑H := rfl
@[simp, grind =] theorem coe_mk
    (H : @ContinuousMap unitInterval (ContinuousMap X Y) (ofTopologicalSpace unitInterval) _)
    (h₀ : H 0 = f) (h₁ : H 1 = g) : ⇑(Homotopy.mk H h₀ h₁) = ⇑H := rfl
@[simp, grind =] theorem apply_zero (H : Homotopy f g) : H 0 = f := H.map_zero
@[simp, grind =] theorem apply_one (H : Homotopy f g) : H 1 = g := H.map_one
/-- Continuity of `H : [0, 1] → ContinuousMap X Y` with respect to continuous convergence. -/
theorem isContinuous (H : Homotopy f g) :
    @IsContinuous unitInterval (ContinuousMap X Y) (ofTopologicalSpace unitInterval) _ ⇑H :=
  @_root_.ConvergenceSpace.ContinuousMap.isContinuous_toFun
    unitInterval (ContinuousMap X Y) (ofTopologicalSpace unitInterval) _ H.toContinuousMap

end Homotopy

/-- Two continuous maps `f g : ContinuousMap X Y` are homotopic if `Homotopy f g` is nonempty. -/
def Homotopic {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]
    (f g : ContinuousMap X Y) : Prop := Nonempty (Homotopy f g)
@[grind =] theorem homotopic_iff {X : Type u} {Y : Type v} [ConvergenceSpace X]
    [ConvergenceSpace Y] (f g : ContinuousMap X Y) : Homotopic f g ↔ Nonempty (Homotopy f g) :=
  Iff.rfl

end PathsAndHomotopy

end ConvergenceSpace

namespace CategoryTheory
open _root_.CategoryTheory

/-- Object wrapper for the homotopy category `HoLim` of limit spaces. -/
@[ext]
structure HoLimCat where
  /-- Construct an object of `CategoryTheory.HoLimCat` from a bundled convergence space. -/
  of ::
  /-- Underlying bundled convergence space in `CategoryTheory.ConvCat`. -/
  as : ConvCat.{u}

namespace HoLimCat

/-- Coercion of an object of `CategoryTheory.HoLimCat` to its underlying carrier type. -/
instance : CoeSort HoLimCat.{u} (Type u) := ⟨fun X ↦ X.as.carrier⟩
@[simp, grind =] theorem coe_of (X : ConvCat.{u}) : (HoLimCat.of X : Type u) = X := rfl

end HoLimCat

end CategoryTheory

namespace ConvergenceSpace
open _root_.ConvergenceSpace
open _root_.ConvergenceSpace (ContinuousMap)

namespace Path

/-- Relative homotopy between paths `γ γ' : Path x y`, consisting of a homotopy in
`C([0, 1], X)` fixing both endpoints `x` and `y` at every parameter `t : unitInterval`. -/
@[ext]
structure Homotopy {X : Type u} [ConvergenceSpace X] {x y : X} (γ γ' : Path x y) where
  /-- Underlying free homotopy in `C([0, 1], X)` between `γ` and `γ'`. -/
  toHomotopy :
    @ConvergenceSpace.Homotopy unitInterval X (ofTopologicalSpace unitInterval) _
      γ.toContinuousMap γ'.toContinuousMap
  /-- Left-endpoint preservation `H(t)(0) = x` for all `t ∈ [0, 1]`. -/
  prop_zero : ∀ t : unitInterval, toHomotopy t 0 = x
  /-- Right-endpoint preservation `H(t)(1) = y` for all `t ∈ [0, 1]`. -/
  prop_one : ∀ t : unitInterval, toHomotopy t 1 = y

namespace Homotopy

variable {X : Type u} [ConvergenceSpace X] {x y : X} {γ γ' : Path x y}

/-- Coercion of `H : Path.Homotopy γ γ'` to a family of continuous maps indexed by `[0, 1]`. -/
instance instFunLike :
    FunLike (Path.Homotopy γ γ') unitInterval
      (@ContinuousMap unitInterval X (ofTopologicalSpace unitInterval) _) where
  coe H := ⇑H.toHomotopy
  coe_injective _ _ h := by ext t s; exact DFunLike.congr_fun (congrFun h t) s

@[simp, grind =] theorem coe_toHomotopy (H : Path.Homotopy γ γ') : ⇑H.toHomotopy = ⇑H := rfl
@[simp, grind =] theorem apply_zero (H : Path.Homotopy γ γ') : H 0 = γ.toContinuousMap :=
  @ConvergenceSpace.Homotopy.map_zero unitInterval X (ofTopologicalSpace unitInterval) _
    γ.toContinuousMap γ'.toContinuousMap H.toHomotopy
@[simp, grind =] theorem apply_one (H : Path.Homotopy γ γ') : H 1 = γ'.toContinuousMap :=
  @ConvergenceSpace.Homotopy.map_one unitInterval X (ofTopologicalSpace unitInterval) _
    γ.toContinuousMap γ'.toContinuousMap H.toHomotopy
@[simp, grind =] theorem apply_zero_right (H : Path.Homotopy γ γ') (t : unitInterval) :
    H t 0 = x := H.prop_zero t
@[simp, grind =] theorem apply_one_right (H : Path.Homotopy γ γ') (t : unitInterval) :
    H t 1 = y := H.prop_one t

/-- Evaluation of `H : Path.Homotopy γ γ'` at `t : unitInterval` as a bundled `Path x y`. -/
def evalAt (H : Path.Homotopy γ γ') (t : unitInterval) : Path x y :=
  ⟨H t, H.prop_zero t, H.prop_one t⟩
theorem evalAt_def (H : Path.Homotopy γ γ') (t : unitInterval) :
    H.evalAt t = ⟨H t, H.prop_zero t, H.prop_one t⟩ := rfl
@[simp, grind =] theorem evalAt_apply (H : Path.Homotopy γ γ') (t s : unitInterval) :
    H.evalAt t s = H t s := rfl
@[simp, grind =] theorem evalAt_zero (H : Path.Homotopy γ γ') : H.evalAt 0 = γ := by
  ext s; change H 0 s = γ s; rw [H.apply_zero]; rfl
@[simp, grind =] theorem evalAt_one (H : Path.Homotopy γ γ') : H.evalAt 1 = γ' := by
  ext s; change H 1 s = γ' s; rw [H.apply_one]; rfl

end Homotopy

/-- Two paths `γ γ' : Path x y` are homotopic relative to endpoints if `Path.Homotopy γ γ'` is
nonempty. -/
def Homotopic {X : Type u} [ConvergenceSpace X] {x y : X} (γ γ' : Path x y) : Prop :=
  Nonempty (Path.Homotopy γ γ')
@[grind =] theorem homotopic_iff {X : Type u} [ConvergenceSpace X] {x y : X} (γ γ' : Path x y) :
    Path.Homotopic γ γ' ↔ Nonempty (Path.Homotopy γ γ') := Iff.rfl

end Path

/-- Wrapper around `X` serving as the object type of the fundamental groupoid `Π(X)`. -/
@[ext]
structure FundamentalGroupoid (X : Type u) where
  /-- Underlying point of `X`. -/
  as : X

namespace FundamentalGroupoid

/-- Canonical bijection between `ConvergenceSpace.FundamentalGroupoid X` and `X`. -/
@[simps]
def equiv (X : Type u) : FundamentalGroupoid X ≃ X where
  toFun x := x.as
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem equiv_def (X : Type u) :
    equiv X =
      { toFun := fun x ↦ x.as, invFun := fun x ↦ ⟨x⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := rfl

end FundamentalGroupoid

end ConvergenceSpace

end LimitSpaceHomotopy

end Papers.arxiv_2412_11011
