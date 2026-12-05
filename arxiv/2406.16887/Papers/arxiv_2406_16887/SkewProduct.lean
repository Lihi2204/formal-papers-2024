module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Emir Molina, "Generalized
   nonautonomous dynamics through groupoid morphisms", arXiv:2406.16887,
   https://arxiv.org/abs/2406.16887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.Topology.CompactOpen
public import Papers.arxiv_2406_16887.GroupoidCotranslation

/-!
# Skew-Product Dynamical Systems and Correspondence with Cotranslations

This module formalizes Section 2, Theorem 3.7, and Proposition 3.12
of Néstor Jara and Emir Molina, *Generalized nonautonomous dynamics through groupoid morphisms*
(`arXiv:2406.16887`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_16887.evalGroupMap`, `Papers.arxiv_2406_16887.evalSpaceMap`,
  `Papers.arxiv_2406_16887.partialEvalGroup`, `Papers.arxiv_2406_16887.partialEvalSpace`,
  `Papers.arxiv_2406_16887.hullSpaceSet`, `Papers.arxiv_2406_16887.hullGroupSet`:
  evaluation and partial evaluation maps on compact-open function spaces and hull projections
  `Y_X` and `Y_G`.
- `Papers.arxiv_2406_16887.IsAdmissibleHull`: admissibility condition for a hull
  `Y ⊆ C(G × X, X)` (Section 2, Definition 2.1).
- `Papers.arxiv_2406_16887.rightTranslationLift`,
  `Papers.arxiv_2406_16887.hullSpaceSaturation`, `Papers.arxiv_2406_16887.thetaTilted`:
  lifted right translation action `Θ`, invariant saturation `\widetilde{Y}_X`, and tilted
  evaluation `\widetilde{Θ}` (Section 2, eq. `(2.1)` / `\label{192}`).
- `Papers.arxiv_2406_16887.SkewProductSystem`, `Papers.arxiv_2406_16887.skewFlow`,
  `Papers.arxiv_2406_16887.skewFlowIter`: topological skew-product dynamical systems
  `(X, G, Y, σ)` and skew-flow compatibility (Section 2, Definition 2.2 / `\label{300}`).
- `Papers.arxiv_2406_16887.autonomousSkewProductSystem`: singleton-hull skew-product system
  associated to a continuous left action (Section 2, Remark 2.3).
- `Papers.arxiv_2406_16887.diffCocycle`, `Papers.arxiv_2406_16887.IsDiffEqSolution`,
  `Papers.arxiv_2406_16887.diffCocycle_isDiffEqSolution`,
  `Papers.arxiv_2406_16887.eq_diffCocycle_of_isDiffEqSolution`,
  `Papers.arxiv_2406_16887.diffSkewMap_eq_solution`,
  `Papers.arxiv_2406_16887.diffSkewProductSystem`:
  discrete nonautonomous cocycle `x(n + m, m, ξ)`, explicit solution characterization, and shift
  skew-product system on `ℤ` (Section 2, Example 2.4).
- `Papers.arxiv_2406_16887.cotranslationOfSkewProduct`,
  `Papers.arxiv_2406_16887.skewProductOfCotranslation`,
  `Papers.arxiv_2406_16887.pointedTransitiveSkewProductEquivContinuousCotranslation`,
  `Papers.arxiv_2406_16887.skewProductOfCotranslation_eq_iff`: correspondence between
  transitive skew-product dynamical systems and continuous cotranslations (Section 3,
  Theorem 3.7 / `\label{325}`).
- `Papers.arxiv_2406_16887.cotranslationEquivSkewGroupHom`: equivalence between continuous
  cotranslations `Z : G → G → (X ≃ₜ X)` and continuous group morphisms
  `W : G →* ((G × X) ≃ₜ (G × X))` covering left multiplication on `G` (Section 3,
  Proposition 3.12 / `\label{202}`).
-/

@[expose] public section

namespace Papers.arxiv_2406_16887

open Filter Set Topology TopologicalSpace

/-! ### 1. Evaluation maps, partial evaluation maps, and admissible hulls (Section 2) -/

section EvaluationAndHulls

variable {G X : Type*} [TopologicalSpace G] [TopologicalSpace X]

/-- The evaluation map `C(G, X) × G → X`, `(φ, g) ↦ φ g` (Section 2). -/
def evalGroupMap (p : C(G, X) × G) : X :=
  p.1 p.2

@[simp, grind =]
theorem evalGroupMap_apply (φ : C(G, X)) (g : G) :
    evalGroupMap (φ, g) = φ g :=
  rfl

/-- Joint continuity of `evalGroupMap` when `(G, X)` is a locally compact pair. -/
theorem continuous_evalGroupMap [LocallyCompactPair G X] :
    Continuous (evalGroupMap : C(G, X) × G → X) :=
  continuous_eval

/-- The evaluation map `C(X, X) × X → X`, `(φ, x) ↦ φ x` (Section 2). -/
def evalSpaceMap (p : C(X, X) × X) : X :=
  p.1 p.2

@[simp, grind =]
theorem evalSpaceMap_apply (φ : C(X, X)) (x : X) :
    evalSpaceMap (φ, x) = φ x :=
  rfl

/-- Joint continuity of `evalSpaceMap` when `(X, X)` is a locally compact pair. -/
theorem continuous_evalSpaceMap [LocallyCompactPair X X] :
    Continuous (evalSpaceMap : C(X, X) × X → X) :=
  continuous_eval

/-- Partial evaluation in the group variable: `(ψ, g) ↦ ψ(g, ·)` as a map
`C(G × X, X) × G → C(X, X)` (Section 2). -/
def partialEvalGroup (p : C(G × X, X) × G) : C(X, X) where
  toFun x := p.1 (p.2, x)
  continuous_toFun := p.1.continuous.comp (continuous_const.prodMk continuous_id)

@[simp, grind =]
theorem partialEvalGroup_apply (ψ : C(G × X, X)) (g : G) (x : X) :
    partialEvalGroup (ψ, g) x = ψ (g, x) :=
  rfl

/-- Joint continuity of `partialEvalGroup` when `G` and `X` are locally compact. -/
theorem continuous_partialEvalGroup [LocallyCompactSpace G] [LocallyCompactSpace X] :
    Continuous (partialEvalGroup : C(G × X, X) × G → C(X, X)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Function.uncurry (fun p : C(G × X, X) × G ↦ partialEvalGroup p) =
      fun q : (C(G × X, X) × G) × X ↦ q.1.1 (q.1.2, q.2) := rfl
  rw [h]
  exact continuous_eval.comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))

/-- Partial evaluation in the state variable: `(ψ, x) ↦ ψ(·, x)` as a map
`C(G × X, X) × X → C(G, X)` (Section 2). -/
def partialEvalSpace (p : C(G × X, X) × X) : C(G, X) where
  toFun g := p.1 (g, p.2)
  continuous_toFun := p.1.continuous.comp (continuous_id.prodMk continuous_const)

@[simp, grind =]
theorem partialEvalSpace_apply (ψ : C(G × X, X)) (x : X) (g : G) :
    partialEvalSpace (ψ, x) g = ψ (g, x) :=
  rfl

/-- Joint continuity of `partialEvalSpace` when `G` and `X` are locally compact. -/
theorem continuous_partialEvalSpace [LocallyCompactSpace G] [LocallyCompactSpace X] :
    Continuous (partialEvalSpace : C(G × X, X) × X → C(G, X)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Function.uncurry (fun p : C(G × X, X) × X ↦ partialEvalSpace p) =
      fun q : (C(G × X, X) × X) × G ↦ q.1.1 (q.2, q.1.2) := rfl
  rw [h]
  exact continuous_eval.comp
    (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))

/-- The space-fiber projection `Y_X := partialEvalSpace '' (Y ×ˢ Set.univ) ⊆ C(G, X)`
of a subset `Y ⊆ C(G × X, X)` (Section 2). -/
def hullSpaceSet (Y : Set C(G × X, X)) : Set C(G, X) :=
  partialEvalSpace '' (Y ×ˢ Set.univ)

@[simp, grind =]
theorem mem_hullSpaceSet_iff {Y : Set C(G × X, X)} {φ : C(G, X)} :
    φ ∈ hullSpaceSet Y ↔ ∃ ψ ∈ Y, ∃ x : X, partialEvalSpace (ψ, x) = φ := by
  simp [hullSpaceSet]

/-- The group-fiber projection `Y_G := partialEvalGroup '' (Y ×ˢ Set.univ) ⊆ C(X, X)`
of a subset `Y ⊆ C(G × X, X)` (Section 2). -/
def hullGroupSet (Y : Set C(G × X, X)) : Set C(X, X) :=
  partialEvalGroup '' (Y ×ˢ Set.univ)

@[simp, grind =]
theorem mem_hullGroupSet_iff {Y : Set C(G × X, X)} {φ : C(X, X)} :
    φ ∈ hullGroupSet Y ↔ ∃ ψ ∈ Y, ∃ g : G, partialEvalGroup (ψ, g) = φ := by
  simp [hullGroupSet]

/-- A subset `Y ⊆ C(G × X, X)` is **admissible** (a *hull*, Section 2, Definition 2.1) if every
slice `ψ(g, ·)` belongs to `X ≃ₜ X` (`Y_G ⊆ 𝔸_X`) and `ψ(1, x) = x` for all `ψ ∈ Y`, `x : X`. -/
def IsAdmissibleHull [One G] (Y : Set C(G × X, X)) : Prop :=
  (∀ ψ ∈ Y, ∀ g : G, ∃ e : X ≃ₜ X, e.toContinuousMap = partialEvalGroup (ψ, g)) ∧
  (∀ ψ ∈ Y, ∀ x : X, ψ (1, x) = x)

/-- Equivalence between `IsAdmissibleHull Y` and the set-inclusion formulation
`hullGroupSet Y ⊆ Set.range Homeomorph.toContinuousMap` together with `ψ(1, x) = x`. -/
theorem isAdmissibleHull_iff_hullGroupSet_subset [One G] {Y : Set C(G × X, X)} :
    IsAdmissibleHull Y ↔
      hullGroupSet Y ⊆ Set.range Homeomorph.toContinuousMap ∧ ∀ ψ ∈ Y, ∀ x : X, ψ (1, x) = x := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
  · rintro φ hφ
    obtain ⟨ψ, hψ, g, rfl⟩ := mem_hullGroupSet_iff.mp hφ
    exact h1 ψ hψ g
  · intro ψ hψ g
    exact h1 (mem_hullGroupSet_iff.mpr ⟨ψ, hψ, g, rfl⟩)

end EvaluationAndHulls

/-! ### 2. Lifted right translations, saturation, and skew-product systems (Section 2) -/

section SkewProducts

/-- The left action `Θ : G → C(G, X) → C(G, X)` lifting right translation on `G`:
`rightTranslationLift h φ g = φ (g * h)` (Section 2). -/
def rightTranslationLift {G X : Type*} [Mul G] [TopologicalSpace G] [TopologicalSpace X]
    [ContinuousMul G] (h : G) (φ : C(G, X)) : C(G, X) where
  toFun g := φ (g * h)
  continuous_toFun := φ.continuous.comp (continuous_id.mul continuous_const)

@[simp, grind =]
theorem rightTranslationLift_apply {G X : Type*} [Mul G] [TopologicalSpace G]
    [TopologicalSpace X] [ContinuousMul G] (h : G) (φ : C(G, X)) (g : G) :
    rightTranslationLift h φ g = φ (g * h) :=
  rfl

/-- Identity law for `rightTranslationLift`. -/
@[simp]
theorem rightTranslationLift_one {G X : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [ContinuousMul G] (φ : C(G, X)) :
    rightTranslationLift (1 : G) φ = φ := by
  ext g
  simp

/-- Left-action composition law `Θ(h₁, Θ(h₂, φ)) = Θ(h₁ * h₂, φ)` for `rightTranslationLift`. -/
theorem rightTranslationLift_mul {G X : Type*} [Semigroup G] [TopologicalSpace G]
    [TopologicalSpace X] [ContinuousMul G] (h₁ h₂ : G) (φ : C(G, X)) :
    rightTranslationLift (h₁ * h₂) φ = rightTranslationLift h₁ (rightTranslationLift h₂ φ) := by
  ext g
  simp [mul_assoc]

/-- Joint continuity of `rightTranslationLift` on `G × C(G, X)` when `(G, X)` is a locally
compact pair and `G` has continuous multiplication. -/
theorem continuous_rightTranslationLift {G X : Type*} [Mul G] [TopologicalSpace G]
    [TopologicalSpace X] [LocallyCompactPair G X] [ContinuousMul G] :
    Continuous (Function.uncurry (rightTranslationLift : G → C(G, X) → C(G, X))) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_eval.comp
    (continuous_fst.snd.prodMk (continuous_snd.mul continuous_fst.fst))

/-- The saturation `\widetilde{Y}_X := Θ(G × Y_X)` of `hullSpaceSet Y` under
`rightTranslationLift` (Section 2). -/
def hullSpaceSaturation {G X : Type*} [Mul G] [TopologicalSpace G] [TopologicalSpace X]
    [ContinuousMul G] (Y : Set C(G × X, X)) : Set C(G, X) :=
  Set.image2 rightTranslationLift Set.univ (hullSpaceSet Y)

/-- `hullSpaceSaturation Y` is invariant under `rightTranslationLift h` for every `h : G`. -/
theorem mapsTo_rightTranslationLift_hullSpaceSaturation {G X : Type*} [Semigroup G]
    [TopologicalSpace G] [TopologicalSpace X] [ContinuousMul G] (Y : Set C(G × X, X)) (h : G) :
    Set.MapsTo (rightTranslationLift h) (hullSpaceSaturation Y) (hullSpaceSaturation Y) := by
  rintro _ ⟨k, -, φ, hφ, rfl⟩
  refine ⟨h * k, trivial, φ, hφ, ?_⟩
  rw [rightTranslationLift_mul]

/-- The tilted evaluation map `\widetilde{Θ}(x, ψ, g, h) := [Θ(h, \widetilde{e}_X(ψ, x))](g) =
ψ(g * h, x)` (Section 2, eq. `(2.1)` / `\label{192}`). -/
def thetaTilted {G X : Type*} [Mul G] [TopologicalSpace G] [TopologicalSpace X]
    (x : X) (ψ : C(G × X, X)) (g h : G) : X :=
  ψ (g * h, x)

@[simp, grind =]
theorem thetaTilted_apply {G X : Type*} [Mul G] [TopologicalSpace G] [TopologicalSpace X]
    (x : X) (ψ : C(G × X, X)) (g h : G) :
    thetaTilted x ψ g h = ψ (g * h, x) :=
  rfl

theorem thetaTilted_eq_rightTranslationLift {G X : Type*} [Mul G] [TopologicalSpace G]
    [TopologicalSpace X] [ContinuousMul G] (x : X) (ψ : C(G × X, X)) (g h : G) :
    thetaTilted x ψ g h = rightTranslationLift h (partialEvalSpace (ψ, x)) g :=
  rfl

/-- A **skew-product dynamical system** `(X, G, Y, σ)` (Section 2, Definition 2.2 / `\label{300}`),
consisting of an admissible hull `Y ⊆ C(G × X, X)` and a continuous left group action
`σ : G → Y → Y` satisfying `[σ(h, ψ)](g, ψ(h, x)) = ψ(g * h, x)`. -/
@[ext]
structure SkewProductSystem (X G : Type*) [TopologicalSpace X] [TopologicalSpace G]
    [Group G] where
  /-- The admissible hull `Y ⊆ C(G × X, X)`. -/
  Y : Set C(G × X, X)
  /-- The left action `σ : G → Y → Y` on the hull. -/
  σ : G → Y → Y
  /-- Admissibility of `Y` (Definition 2.1). -/
  admissible : IsAdmissibleHull Y
  /-- Identity axiom `σ 1 ψ = ψ`. -/
  one_action : ∀ ψ : Y, σ 1 ψ = ψ
  /-- Associativity axiom `σ (h₁ * h₂) ψ = σ h₁ (σ h₂ ψ)`. -/
  mul_action : ∀ (h₁ h₂ : G) (ψ : Y), σ (h₁ * h₂) ψ = σ h₁ (σ h₂ ψ)
  /-- Joint continuity of `σ : G × Y → Y` in the subspace compact-open topology on `Y`. -/
  continuous_action : Continuous (fun p : G × Y ↦ σ p.1 p.2)
  /-- Skew-product cocycle compatibility `[σ(h, ψ)](g, ψ(h, x)) = ψ(g * h, x)`. -/
  cocycle : ∀ (ψ : Y) (g h : G) (x : X), (σ h ψ).1 (g, ψ.1 (h, x)) = ψ.1 (g * h, x)

namespace SkewProductSystem

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G]
  (S : SkewProductSystem X G)

/-- The `MulAction G S.Y` bundled in a `SkewProductSystem`. -/
@[instance_reducible]
def mulAction : MulAction G S.Y where
  smul := S.σ
  one_smul := S.one_action
  mul_smul := S.mul_action

/-- Transitivity of the action `S.σ` on the nonempty hull `S.Y`. -/
def IsTransitive : Prop :=
  Nonempty S.Y ∧ @MulAction.IsPretransitive G S.Y S.mulAction.toSMul

theorem isTransitive_iff :
    S.IsTransitive ↔ Nonempty S.Y ∧ ∀ ψ₁ ψ₂ : S.Y, ∃ h : G, S.σ h ψ₁ = ψ₂ :=
  ⟨fun ⟨hne, h⟩ ↦
      ⟨hne, fun ψ₁ ψ₂ ↦ @MulAction.exists_smul_eq G S.Y S.mulAction.toSMul h ψ₁ ψ₂⟩,
   fun ⟨hne, h⟩ ↦ ⟨hne, @MulAction.IsPretransitive.mk G S.Y S.mulAction.toSMul h⟩⟩

/-- Every slice `(ψ.1)(g, ·)` for `ψ : S.Y` and `g : G` is realized by a homeomorphism
of `X`. -/
noncomputable def sliceHomeomorph (ψ : S.Y) (g : G) : X ≃ₜ X :=
  Classical.choose (S.admissible.1 ψ.1 ψ.2 g)

@[simp]
theorem sliceHomeomorph_toContinuousMap (ψ : S.Y) (g : G) :
    (S.sliceHomeomorph ψ g).toContinuousMap = partialEvalGroup (ψ.1, g) :=
  Classical.choose_spec (S.admissible.1 ψ.1 ψ.2 g)

@[simp, grind =]
theorem sliceHomeomorph_apply (ψ : S.Y) (g : G) (x : X) :
    S.sliceHomeomorph ψ g x = ψ.1 (g, x) := by
  have h := congrArg (fun f : C(X, X) ↦ f x) (S.sliceHomeomorph_toContinuousMap ψ g)
  rw [Homeomorph.toContinuousMap_apply, partialEvalGroup_apply] at h
  exact h

end SkewProductSystem

/-- The skew-flow `π : X × Y × G → X × Y`, `(x, ψ, h) ↦ (ψ(h, x), σ(h, ψ))` associated to a
skew-product system (Section 2). -/
def skewFlow {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G]
    (S : SkewProductSystem X G) (p : X × S.Y × G) : X × S.Y :=
  (p.2.1.1 (p.2.2, p.1), S.σ p.2.2 p.2.1)

@[simp, grind =]
theorem skewFlow_apply {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G]
    (S : SkewProductSystem X G) (x : X) (ψ : S.Y) (h : G) :
    skewFlow S (x, ψ, h) = (ψ.1 (h, x), S.σ h ψ) :=
  rfl

/-- Iterated skew-flow evaluation `\widetilde{π}(x, ψ, g, h) := [σ(h, ψ)](g, ψ(h, x))`
(Section 2, eq. `(2.2)` / `\label{193}`). -/
def skewFlowIter {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G]
    (S : SkewProductSystem X G) (x : X) (ψ : S.Y) (g h : G) : X :=
  (S.σ h ψ).1 (g, ψ.1 (h, x))

@[simp, grind =]
theorem skewFlowIter_apply {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G]
    (S : SkewProductSystem X G) (x : X) (ψ : S.Y) (g h : G) :
    skewFlowIter S x ψ g h = (S.σ h ψ).1 (g, ψ.1 (h, x)) :=
  rfl

/-- Compatibility of `skewFlowIter` and `thetaTilted` in any skew-product system (Section 2). -/
theorem skewFlowIter_eq_thetaTilted {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]
    [Group G] (S : SkewProductSystem X G) (x : X) (ψ : S.Y) (g h : G) :
    skewFlowIter S x ψ g h = thetaTilted x ψ.1 g h :=
  S.cocycle ψ g h x

/-! ### 3. Autonomous actions as singleton-hull skew-products (Remark 2.3) -/

section Remark23

variable (G X : Type*) [TopologicalSpace G] [TopologicalSpace X]
  [Group G] [MulAction G X] [ContinuousSMul G X]

/-- The uncurried continuous action map `(g, x) ↦ g • x` in `C(G × X, X)`. -/
def smulContinuousMap : C(G × X, X) where
  toFun p := p.1 • p.2
  continuous_toFun := continuous_smul

@[simp, grind =]
theorem smulContinuousMap_apply (g : G) (x : X) :
    smulContinuousMap G X (g, x) = g • x :=
  rfl

/-- Singleton-hull skew-product system `(X, G, {α}, q)` associated to a continuous left action
`α` of `G` on `X`, where `q : G × {α} → {α}` is the trivial action (Section 2, Remark 2.3). -/
def autonomousSkewProductSystem : SkewProductSystem X G where
  Y := {smulContinuousMap G X}
  σ _ y := y
  admissible := by
    refine ⟨?_, ?_⟩
    · rintro ψ hψ g
      rw [Set.mem_singleton_iff] at hψ
      subst hψ
      refine ⟨Homeomorph.smul g, ?_⟩
      ext x
      simp [Homeomorph.toContinuousMap_apply, partialEvalGroup_apply]
    · rintro ψ hψ x
      rw [Set.mem_singleton_iff] at hψ
      subst hψ
      exact one_smul G x
  one_action _ := rfl
  mul_action _ _ _ := rfl
  continuous_action := continuous_snd
  cocycle ψ g h x := by
    obtain ⟨_, hψ⟩ := ψ
    rw [Set.mem_singleton_iff] at hψ
    simp [hψ, mul_smul]

theorem autonomousSkewProductSystem_isTransitive :
    (autonomousSkewProductSystem G X).IsTransitive := by
  rw [SkewProductSystem.isTransitive_iff]
  refine ⟨⟨⟨smulContinuousMap G X, rfl⟩⟩, fun ψ₁ ψ₂ ↦ ⟨1, ?_⟩⟩
  ext1
  exact ψ₁.2.trans ψ₂.2.symm

end Remark23

/-! ### 4. Discrete nonautonomous difference equations as skew-products (Example 2.4) -/

section Example24

variable {X : Type*} [TopologicalSpace X]

/-- Forward `k`-step transition homeomorphism `F(m + k - 1) ∘ ⋯ ∘ F(m)` for
`x(n + 1) = F(n, x(n))` starting at time `m` (Section 2, Example 2.4). -/
def diffCocycleNat (F : ℤ → (X ≃ₜ X)) (m : ℤ) : ℕ → (X ≃ₜ X)
  | 0 => Homeomorph.refl X
  | k + 1 => (diffCocycleNat F m k).trans (F (m + k))

@[simp]
theorem diffCocycleNat_zero (F : ℤ → (X ≃ₜ X)) (m : ℤ) :
    diffCocycleNat F m 0 = Homeomorph.refl X :=
  rfl

@[simp]
theorem diffCocycleNat_succ (F : ℤ → (X ≃ₜ X)) (m : ℤ) (k : ℕ) :
    diffCocycleNat F m (k + 1) = (diffCocycleNat F m k).trans (F (m + k)) :=
  rfl

private theorem diffCocycleNat_succ_left (F : ℤ → (X ≃ₜ X)) (m : ℤ) (k : ℕ) :
    diffCocycleNat F m (k + 1) = (F m).trans (diffCocycleNat F (m + 1) k) := by
  induction k generalizing m with
  | zero =>
    ext x
    simp
  | succ k ih =>
    calc
      diffCocycleNat F m (k + 2)
          = (diffCocycleNat F m (k + 1)).trans (F (m + ((k + 1 : ℕ) : ℤ))) := rfl
      _ = ((F m).trans (diffCocycleNat F (m + 1) k)).trans (F ((m + 1) + k)) := by
          rw [ih m]
          congr 2
          push_cast
          ring
      _ = (F m).trans ((diffCocycleNat F (m + 1) k).trans (F ((m + 1) + k))) := by
          ext x
          rfl
      _ = (F m).trans (diffCocycleNat F (m + 1) (k + 1)) := rfl

/-- Two-parameter transition homeomorphism `diffCocycle F m n : X ≃ₜ X` (`x(n + m, m, ξ)`) for the
nonautonomous difference equation `x(n + 1) = F(n, x(n))` (Section 2, Example 2.4). -/
def diffCocycle (F : ℤ → (X ≃ₜ X)) (m : ℤ) : ℤ → (X ≃ₜ X)
  | Int.ofNat k => diffCocycleNat F m k
  | Int.negSucc k => (diffCocycleNat F (m - (k + 1)) (k + 1)).symm

@[simp]
theorem diffCocycle_zero (F : ℤ → (X ≃ₜ X)) (m : ℤ) :
    diffCocycle F m 0 = Homeomorph.refl X :=
  rfl

@[simp]
theorem diffCocycle_ofNat (F : ℤ → (X ≃ₜ X)) (m : ℤ) (k : ℕ) :
    diffCocycle F m (k : ℤ) = diffCocycleNat F m k :=
  rfl

/-- One-step forward shift `diffCocycle F m (n + 1) = (diffCocycle F m n).trans (F (m + n))`. -/
theorem diffCocycle_add_one (F : ℤ → (X ≃ₜ X)) (m n : ℤ) :
    diffCocycle F m (n + 1) = (diffCocycle F m n).trans (F (m + n)) := by
  cases n with
  | ofNat k =>
    have h : (Int.ofNat k) + 1 = Int.ofNat (k + 1) := rfl
    rw [h, diffCocycle, diffCocycle, diffCocycleNat_succ]
    rfl
  | negSucc k =>
    cases k with
    | zero =>
      have h : (Int.negSucc 0) + 1 = 0 := rfl
      rw [h, diffCocycle_zero]
      ext x
      have hm : m + Int.negSucc 0 = m - 1 := rfl
      rw [hm]
      simp only [diffCocycle, Nat.cast_zero, zero_add, diffCocycleNat_succ, diffCocycleNat_zero,
        Homeomorph.trans_apply, Homeomorph.symm_trans_apply, Homeomorph.refl_symm,
        Homeomorph.refl_apply, id_eq, add_zero]
      exact ((F (m - 1)).apply_symm_apply x).symm
    | succ k =>
      have h : (Int.negSucc (k + 1)) + 1 = Int.negSucc k := rfl
      rw [h]
      simp only [diffCocycle, Nat.cast_add, Nat.cast_one]
      have hsub : m - ((k : ℤ) + 1 + 1) + 1 = m - ((k : ℤ) + 1) := by ring
      have harg : m + Int.negSucc (k + 1) = m - ((k : ℤ) + 1 + 1) := by
        rw [Int.negSucc_eq]
        push_cast
        ring
      rw [harg, diffCocycleNat_succ_left (m := m - ((k : ℤ) + 1 + 1)) (k := k + 1), hsub]
      ext x
      simp

/-- One-step backward shift
`diffCocycle F m (n - 1) = (diffCocycle F m n).trans (F (m + n - 1)).symm`. -/
theorem diffCocycle_sub_one (F : ℤ → (X ≃ₜ X)) (m n : ℤ) :
    diffCocycle F m (n - 1) = (diffCocycle F m n).trans (F (m + n - 1)).symm := by
  have h := diffCocycle_add_one F m (n - 1)
  have hn : n - 1 + 1 = n := sub_add_cancel n 1
  have hm : m + (n - 1) = m + n - 1 := by ring
  rw [hn, hm] at h
  ext x
  have hx := congrArg (fun e : X ≃ₜ X ↦ (F (m + n - 1)).symm (e x)) h
  simpa using hx.symm

/-- Discrete cocycle property `diffCocycle F m (p + n) = (diffCocycle F m n).trans
(diffCocycle F (n + m) p)` (equivalently `x(p + n + m, n + m, x(n + m, m, ξ)) = x(p + n + m, m, ξ)`
in Section 2, Example 2.4). -/
theorem diffCocycle_add (F : ℤ → (X ≃ₜ X)) (m n p : ℤ) :
    diffCocycle F m (p + n) = (diffCocycle F m n).trans (diffCocycle F (n + m) p) := by
  induction p using Int.induction_on with
  | zero =>
    ext x
    simp
  | succ p ih =>
    calc
      diffCocycle F m ((p + 1) + n)
          = diffCocycle F m ((p + n) + 1) := by ring_nf
      _ = (diffCocycle F m (p + n)).trans (F (m + (p + n))) := diffCocycle_add_one F m (p + n)
      _ = ((diffCocycle F m n).trans (diffCocycle F (n + m) p)).trans (F ((n + m) + p)) := by
          rw [ih]
          congr 2
          ring
      _ = (diffCocycle F m n).trans ((diffCocycle F (n + m) p).trans (F ((n + m) + p))) := by
          ext x
          rfl
      _ = (diffCocycle F m n).trans (diffCocycle F (n + m) (p + 1)) := by
          rw [diffCocycle_add_one]
  | pred p ih =>
    calc
      diffCocycle F m ((-↑p - 1) + n)
          = diffCocycle F m ((-↑p + n) - 1) := by ring_nf
      _ = (diffCocycle F m (-↑p + n)).trans (F (m + (-↑p + n) - 1)).symm :=
          diffCocycle_sub_one F m (-↑p + n)
      _ = ((diffCocycle F m n).trans (diffCocycle F (n + m) (-↑p))).trans
            (F ((n + m) + (-↑p) - 1)).symm := by
          rw [ih]
          congr 3
          ring
      _ = (diffCocycle F m n).trans
            ((diffCocycle F (n + m) (-↑p)).trans (F ((n + m) + (-↑p) - 1)).symm) := by
          ext x
          rfl
      _ = (diffCocycle F m n).trans (diffCocycle F (n + m) (-↑p - 1)) := by
          rw [diffCocycle_sub_one]

/-- The hull element `ψ_m : ℤ × X → X`, `(n, ξ) ↦ diffCocycle F m n ξ` (Section 2, Example 2.4). -/
def diffSkewMap (F : ℤ → (X ≃ₜ X)) (m : ℤ) : C(ℤ × X, X) where
  toFun p := diffCocycle F m p.1 p.2
  continuous_toFun := continuous_prod_of_discrete_left.mpr fun n ↦ (diffCocycle F m n).continuous

@[simp, grind =]
theorem diffSkewMap_apply (F : ℤ → (X ≃ₜ X)) (m n : ℤ) (ξ : X) :
    diffSkewMap F m (n, ξ) = diffCocycle F m n ξ :=
  rfl

/-- Solution predicate for the nonautonomous difference equation `x(n + 1) = F(n, x(n))` with
initial condition `x(m) = ξ` (Section 2, Example 2.4, eq. `(2.3)` / `\label{121}`). -/
def IsDiffEqSolution (F : ℤ → (X ≃ₜ X)) (m : ℤ) (ξ : X) (x : ℤ → X) : Prop :=
  x m = ξ ∧ ∀ n : ℤ, x (n + 1) = F n (x n)

theorem isDiffEqSolution_def {F : ℤ → (X ≃ₜ X)} {m : ℤ} {ξ : X} {x : ℤ → X} :
    IsDiffEqSolution F m ξ x ↔ x m = ξ ∧ ∀ n : ℤ, x (n + 1) = F n (x n) :=
  Iff.rfl

/-- The cocycle trajectory `n ↦ diffCocycle F m (n - m) ξ` solves `x(n + 1) = F(n, x(n))` with
initial condition `x(m) = ξ` (Section 2, Example 2.4). -/
theorem diffCocycle_isDiffEqSolution (F : ℤ → (X ≃ₜ X)) (m : ℤ) (ξ : X) :
    IsDiffEqSolution F m ξ (fun n ↦ diffCocycle F m (n - m) ξ) := by
  refine ⟨by simp, fun n ↦ ?_⟩
  dsimp only
  have hsub : (n + 1) - m = (n - m) + 1 := by ring
  have hadd : m + (n - m) = n := by ring
  rw [hsub, diffCocycle_add_one, hadd]
  rfl

/-- Uniqueness of solutions to `x(n + 1) = F(n, x(n))` with `x(m) = ξ`: every solution agrees
with `n ↦ diffCocycle F m (n - m) ξ` at all times `n : ℤ` (Section 2, Example 2.4). -/
theorem eq_diffCocycle_of_isDiffEqSolution {F : ℤ → (X ≃ₜ X)} {m : ℤ} {ξ : X} {x : ℤ → X}
    (hx : IsDiffEqSolution F m ξ x) (n : ℤ) :
    x n = diffCocycle F m (n - m) ξ := by
  have hstep_sub : ∀ j : ℤ, x (j - 1) = (F (j - 1)).symm (x j) := by
    intro j
    have hj : (j - 1) + 1 = j := sub_add_cancel j 1
    have hrec := hx.2 (j - 1)
    rw [hj] at hrec
    exact ((F (j - 1)).symm_apply_eq.mpr hrec).symm
  have hshift : ∀ k : ℤ, x (m + k) = diffCocycle F m k ξ := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      simp [hx.1]
    | succ k ih =>
      have hk : m + (k + 1) = (m + k) + 1 := by ring
      rw [hk, hx.2 (m + k), ih, diffCocycle_add_one]
      rfl
    | pred k ih =>
      have hk1 : m + (-↑k - 1) = (m + (-↑k)) - 1 := by ring
      have hk2 : (m + (-↑k)) - 1 = m + (-↑k) - 1 := by ring
      rw [hk1, hstep_sub (m + (-↑k)), hk2, ih, diffCocycle_sub_one]
      rfl
  calc
    x n = x (m + (n - m)) := by rw [add_sub_cancel]
    _ = diffCocycle F m (n - m) ξ := hshift (n - m)

/-- The hull element `ψ_m(n, ξ) = diffSkewMap F m (n, ξ)` equals `x(n + m)` for the unique
solution `x` of `x(k + 1) = F(k, x(k))` with `x(m) = ξ` (Section 2, Example 2.4). -/
theorem diffSkewMap_eq_solution {F : ℤ → (X ≃ₜ X)} {m : ℤ} {ξ : X} {x : ℤ → X}
    (hx : IsDiffEqSolution F m ξ x) (n : ℤ) :
    diffSkewMap F m (n, ξ) = x (n + m) := by
  have hn : n = (n + m) - m := by ring
  rw [diffSkewMap_apply, eq_diffCocycle_of_isDiffEqSolution hx (n + m), ← hn]

/-- The hull `Y = {ψ_m : m ∈ ℤ} ⊆ C(ℤ × X, X)` of a discrete nonautonomous system (Example 2.4). -/
def diffHull (F : ℤ → (X ≃ₜ X)) : Set C(ℤ × X, X) :=
  Set.range (diffSkewMap F)

/-- Multiplicative-group hull element `ψ_m : Multiplicative ℤ × X → X` for `G = ℤ` viewed as a
multiplicative topological group. -/
def diffSkewMapMul (F : ℤ → (X ≃ₜ X)) (m : ℤ) : C(Multiplicative ℤ × X, X) where
  toFun p := diffCocycle F m (Multiplicative.toAdd p.1) p.2
  continuous_toFun :=
    continuous_prod_of_discrete_left.mpr fun n ↦
      (diffCocycle F m (Multiplicative.toAdd n)).continuous

@[simp, grind =]
theorem diffSkewMapMul_apply (F : ℤ → (X ≃ₜ X)) (m : ℤ) (n : Multiplicative ℤ) (ξ : X) :
    diffSkewMapMul F m (n, ξ) = diffCocycle F m (Multiplicative.toAdd n) ξ :=
  rfl

/-- The multiplicative-group hull `Y = {ψ_m : m ∈ ℤ} ⊆ C(Multiplicative ℤ × X, X)`
(Section 2, Example 2.4). -/
def diffHullMul (F : ℤ → (X ≃ₜ X)) : Set C(Multiplicative ℤ × X, X) :=
  Set.range (diffSkewMapMul F)

/-- `diffHullMul F` is an admissible hull (Definition 2.1). -/
theorem isAdmissibleHull_diffHullMul (F : ℤ → (X ≃ₜ X)) :
    IsAdmissibleHull (diffHullMul F) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ n
    refine ⟨diffCocycle F m (Multiplicative.toAdd n), ?_⟩
    ext ξ
    simp [Homeomorph.toContinuousMap_apply, partialEvalGroup_apply]
  · rintro _ ⟨m, rfl⟩ ξ
    simp

private theorem diffSkewMapMul_add_wellDefined (F : ℤ → (X ≃ₜ X)) {m₁ m₂ : ℤ}
    (hm : diffSkewMapMul F m₁ = diffSkewMapMul F m₂) (n : ℤ) :
    diffSkewMapMul F (n + m₁) = diffSkewMapMul F (n + m₂) := by
  ext ⟨p, y⟩
  have h1 : diffCocycle F m₁ n = diffCocycle F m₂ n := by
    ext x
    exact congrArg (fun f : C(Multiplicative ℤ × X, X) ↦ f (Multiplicative.ofAdd n, x)) hm
  have h2 : diffCocycle F m₁ (Multiplicative.toAdd p + n) =
      diffCocycle F m₂ (Multiplicative.toAdd p + n) := by
    ext x
    exact congrArg (fun f : C(Multiplicative ℤ × X, X) ↦
      f (Multiplicative.ofAdd (Multiplicative.toAdd p + n), x)) hm
  let x : X := (diffCocycle F m₂ n).symm y
  have hy : diffCocycle F m₂ n x = y := (diffCocycle F m₂ n).apply_symm_apply y
  have hy₁ : diffCocycle F m₁ n x = y := by rw [h1, hy]
  calc
    diffSkewMapMul F (n + m₁) (p, y)
        = diffCocycle F (n + m₁) (Multiplicative.toAdd p) (diffCocycle F m₁ n x) := by
          rw [hy₁]; rfl
    _ = diffCocycle F m₁ (Multiplicative.toAdd p + n) x :=
        (congrArg (fun e : X ≃ₜ X ↦ e x) (diffCocycle_add F m₁ n (Multiplicative.toAdd p))).symm
    _ = diffCocycle F m₂ (Multiplicative.toAdd p + n) x := by rw [h2]
    _ = diffCocycle F (n + m₂) (Multiplicative.toAdd p) (diffCocycle F m₂ n x) :=
        congrArg (fun e : X ≃ₜ X ↦ e x) (diffCocycle_add F m₂ n (Multiplicative.toAdd p))
    _ = diffSkewMapMul F (n + m₂) (p, y) := by rw [hy]; rfl

/-- The shift action `σ(n, ψ_m) = ψ_{n + m}` on `diffHullMul F` (Section 2, Example 2.4). -/
noncomputable def diffActionMul (F : ℤ → (X ≃ₜ X)) (n : Multiplicative ℤ)
    (ψ : diffHullMul F) : diffHullMul F :=
  ⟨diffSkewMapMul F (Multiplicative.toAdd n + Classical.choose ψ.2),
    ⟨Multiplicative.toAdd n + Classical.choose ψ.2, rfl⟩⟩

@[simp]
theorem diffActionMul_diffSkewMapMul (F : ℤ → (X ≃ₜ X)) (n : Multiplicative ℤ) (m : ℤ) :
    diffActionMul F n ⟨diffSkewMapMul F m, ⟨m, rfl⟩⟩ =
      ⟨diffSkewMapMul F (Multiplicative.toAdd n + m), ⟨Multiplicative.toAdd n + m, rfl⟩⟩ := by
  ext1
  exact diffSkewMapMul_add_wellDefined F
    (Classical.choose_spec (⟨m, rfl⟩ : diffSkewMapMul F m ∈ diffHullMul F))
    (Multiplicative.toAdd n)

/-- The skew-product dynamical system `(X, ℤ, {ψ_m : m ∈ ℤ}, σ)` induced by a sequence of
homeomorphisms `F : ℤ → (X ≃ₜ X)` when `X` is locally compact and
`bilateralCompactOpen = forwardCompactOpen` (e.g. `X = ℝ^d` in Section 2, Example 2.4). -/
noncomputable def diffSkewProductSystem [LocallyCompactSpace X] (F : ℤ → (X ≃ₜ X))
    (hArens : (Homeomorph.bilateralCompactOpen : TopologicalSpace (X ≃ₜ X)) =
      Homeomorph.forwardCompactOpen) :
    SkewProductSystem X (Multiplicative ℤ) where
  Y := diffHullMul F
  σ := diffActionMul F
  admissible := isAdmissibleHull_diffHullMul F
  one_action := by
    rintro ⟨_, ⟨m, rfl⟩⟩
    rw [diffActionMul_diffSkewMapMul]
    simp
  mul_action := by
    rintro n₁ n₂ ⟨_, ⟨m, rfl⟩⟩
    simp only [diffActionMul_diffSkewMapMul, toAdd_mul]
    congr 2
    ring
  continuous_action := by
    let _ : LocallyCompactSpace (Multiplicative ℤ) :=
      ⟨fun x U hU ↦ ⟨{x}, (isOpen_discrete _).mem_nhds (mem_singleton x),
        singleton_subset_iff.mpr (mem_of_mem_nhds hU), isCompact_singleton⟩⟩
    let _ : ContinuousMul (Multiplicative ℤ) := ⟨continuous_of_discreteTopology⟩
    refine continuous_prod_of_discrete_left.mpr fun n ↦ ?_
    refine continuous_induced_rng.mpr ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    dsimp only [Function.comp_apply]
    let slice : diffHullMul F → (X ≃ₜ X) :=
      fun ψ ↦ Classical.choose ((isAdmissibleHull_diffHullMul F).1 ψ.1 ψ.2 n)
    have hslice_fwd : Continuous[instTopologicalSpaceSubtype, Homeomorph.forwardCompactOpen]
        slice := by
      let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
      rw [Homeomorph.isInducing_toContinuousMap_forwardCompactOpen.continuous_iff]
      have heq : Homeomorph.toContinuousMap ∘ slice =
          fun ψ : diffHullMul F ↦ partialEvalGroup (ψ.1, n) := by
        ext ψ x
        exact congrArg (fun f : C(X, X) ↦ f x)
          (Classical.choose_spec ((isAdmissibleHull_diffHullMul F).1 ψ.1 ψ.2 n))
      rw [heq]
      exact continuous_partialEvalGroup.comp (continuous_subtype_val.prodMk continuous_const)
    have hslice_cont : Continuous slice := by
      change Continuous[instTopologicalSpaceSubtype, Homeomorph.bilateralCompactOpen] slice
      rwa [hArens]
    have huncurry_eq :
        Function.uncurry (fun ψ : diffHullMul F ↦ (diffActionMul F n ψ).1) =
          fun q : diffHullMul F × (Multiplicative ℤ × X) ↦
            q.1.1 (q.2.1 * n, (slice q.1).symm q.2.2) := by
      ext ⟨⟨_, ⟨m, rfl⟩⟩, p, y⟩
      simp only [Function.uncurry_apply_pair, diffActionMul_diffSkewMapMul, diffSkewMapMul_apply,
        toAdd_mul]
      have hsm : slice ⟨diffSkewMapMul F m, ⟨m, rfl⟩⟩ =
          diffCocycle F m (Multiplicative.toAdd n) := by
        ext z
        have h := congrArg (fun f : C(X, X) ↦ f z)
          (Classical.choose_spec
            ((isAdmissibleHull_diffHullMul F).1 (diffSkewMapMul F m) ⟨m, rfl⟩ n))
        rw [Homeomorph.toContinuousMap_apply, partialEvalGroup_apply] at h
        exact h
      rw [hsm]
      let x : X := (diffCocycle F m (Multiplicative.toAdd n)).symm y
      have hy : diffCocycle F m (Multiplicative.toAdd n) x = y :=
        (diffCocycle F m (Multiplicative.toAdd n)).apply_symm_apply y
      calc
        diffCocycle F (Multiplicative.toAdd n + m) (Multiplicative.toAdd p) y
            = diffCocycle F (Multiplicative.toAdd n + m) (Multiplicative.toAdd p)
                (diffCocycle F m (Multiplicative.toAdd n) x) := by rw [hy]
        _ = diffCocycle F m (Multiplicative.toAdd p + Multiplicative.toAdd n) x :=
            (congrArg (fun e : X ≃ₜ X ↦ e x)
              (diffCocycle_add F m (Multiplicative.toAdd n) (Multiplicative.toAdd p))).symm
    rw [huncurry_eq]
    have hinv_eval : Continuous (fun q : diffHullMul F × (Multiplicative ℤ × X) ↦
        (slice q.1).symm q.2.2) :=
      Homeomorph.instContinuousEval.continuous_eval.comp
        ((Homeomorph.continuous_symm_bilateral.comp (hslice_cont.comp continuous_fst)).prodMk
          continuous_snd.snd)
    exact continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_snd.fst.mul continuous_const).prodMk hinv_eval))
  cocycle := by
    rintro ⟨_, ⟨m, rfl⟩⟩ p n ξ
    simp only [diffActionMul_diffSkewMapMul, diffSkewMapMul_apply, toAdd_mul]
    exact (congrArg (fun e : X ≃ₜ X ↦ e ξ)
      (diffCocycle_add F m (Multiplicative.toAdd n) (Multiplicative.toAdd p))).symm

theorem diffSkewProductSystem_isTransitive [LocallyCompactSpace X] (F : ℤ → (X ≃ₜ X))
    (hArens : (Homeomorph.bilateralCompactOpen : TopologicalSpace (X ≃ₜ X)) =
      Homeomorph.forwardCompactOpen) :
    (diffSkewProductSystem F hArens).IsTransitive := by
  rw [SkewProductSystem.isTransitive_iff]
  dsimp only [diffSkewProductSystem]
  refine ⟨⟨⟨diffSkewMapMul F 0, ⟨0, rfl⟩⟩⟩, ?_⟩
  rintro ⟨_, ⟨m₁, rfl⟩⟩ ⟨_, ⟨m₂, rfl⟩⟩
  refine ⟨Multiplicative.ofAdd (m₂ - m₁), ?_⟩
  simp only [diffActionMul_diffSkewMapMul, toAdd_ofAdd]
  congr 2
  ring

/-- Locally-connected regular specialization of `diffSkewProductSystem`, discharging Arens's
compact-open coincidence automatically. -/
noncomputable def diffSkewProductSystemOfLocallyConnected [LocallyCompactSpace X]
    [LocallyConnectedSpace X] [RegularSpace X] (F : ℤ → (X ≃ₜ X)) :
    SkewProductSystem X (Multiplicative ℤ) :=
  diffSkewProductSystem F Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_locallyConnected

theorem diffSkewProductSystemOfLocallyConnected_isTransitive [LocallyCompactSpace X]
    [LocallyConnectedSpace X] [RegularSpace X] (F : ℤ → (X ≃ₜ X)) :
    (diffSkewProductSystemOfLocallyConnected F).IsTransitive :=
  diffSkewProductSystem_isTransitive F
    Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_locallyConnected

/-- Euclidean-space `ℝ^d` specialization of `diffSkewProductSystem` for nonautonomous difference
equations `x(n + 1) = F(n, x(n))` (Section 2, Example 2.4). -/
noncomputable def diffSkewProductSystemEuclidean (d : ℕ)
    (F : ℤ → (EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))) :
    SkewProductSystem (EuclideanSpace ℝ (Fin d)) (Multiplicative ℤ) :=
  diffSkewProductSystemOfLocallyConnected F

theorem diffSkewProductSystemEuclidean_isTransitive (d : ℕ)
    (F : ℤ → (EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))) :
    (diffSkewProductSystemEuclidean d F).IsTransitive :=
  diffSkewProductSystemOfLocallyConnected_isTransitive F

end Example24

/-! ### 5. Equivalence between transitive skew-products and cotranslations (Theorem 3.7) -/

section Theorem37

/-- A skew-product dynamical system `(X, G, Y, σ)` equipped with a transitive action and a
chosen basepoint `basepoint : Y` (Section 3, Theorem 3.7 / `\label{325}`). -/
@[ext]
structure PointedTransitiveSkewProduct (X G : Type*) [TopologicalSpace X] [TopologicalSpace G]
    [Group G] where
  /-- The underlying skew-product dynamical system. -/
  sys : SkewProductSystem X G
  /-- Basepoint in the hull `sys.Y`. -/
  basepoint : sys.Y
  /-- Transitivity of the action `sys.σ` on `sys.Y`. -/
  transitive : sys.IsTransitive

/-- The bundled subtype of continuous cotranslations `Z : G → G → (X ≃ₜ X)`. -/
abbrev ContinuousCotranslation (X G : Type*) [TopologicalSpace X] [TopologicalSpace G] [Group G] :=
  {Z : G → G → (X ≃ₜ X) // IsCotranslation Z ∧ Continuous (Function.uncurry Z)}

section FromSkewProduct

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G]

/-- Cotranslation `Z_{ψ₀} : G → G → (X ≃ₜ X)` associated to a skew-product system `S` and
basepoint `ψ₀ : S.Y`, defined by `Z_{ψ₀} g h x = (S.σ g ψ₀).1 (h, x)` with explicit inverse
`y ↦ (S.σ (h * g) ψ₀).1 (h⁻¹, y)` (Section 3, Theorem 3.7). -/
def cotranslationOfSkewProduct (S : SkewProductSystem X G) (ψ₀ : S.Y) (g h : G) : X ≃ₜ X where
  toFun x := (S.σ g ψ₀).1 (h, x)
  invFun y := (S.σ (h * g) ψ₀).1 (h⁻¹, y)
  left_inv x := by
    dsimp only
    rw [S.mul_action h g ψ₀, S.cocycle (S.σ g ψ₀) h⁻¹ h x, inv_mul_cancel]
    exact S.admissible.2 (S.σ g ψ₀).1 (S.σ g ψ₀).2 x
  right_inv y := by
    dsimp only
    have hg : S.σ g ψ₀ = S.σ h⁻¹ (S.σ (h * g) ψ₀) := by
      rw [← S.mul_action h⁻¹ (h * g) ψ₀, inv_mul_cancel_left]
    rw [hg, S.cocycle (S.σ (h * g) ψ₀) h h⁻¹ y, mul_inv_cancel]
    exact S.admissible.2 (S.σ (h * g) ψ₀).1 (S.σ (h * g) ψ₀).2 y
  continuous_toFun := (S.σ g ψ₀).1.continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (S.σ (h * g) ψ₀).1.continuous.comp (continuous_const.prodMk continuous_id)

@[simp, grind =]
theorem cotranslationOfSkewProduct_apply (S : SkewProductSystem X G) (ψ₀ : S.Y)
    (g h : G) (x : X) :
    cotranslationOfSkewProduct S ψ₀ g h x = (S.σ g ψ₀).1 (h, x) :=
  rfl

/-- `cotranslationOfSkewProduct S ψ₀` is a cotranslation (Section 3, Theorem 3.7). -/
theorem isCotranslation_cotranslationOfSkewProduct (S : SkewProductSystem X G) (ψ₀ : S.Y) :
    IsCotranslation (cotranslationOfSkewProduct S ψ₀) := by
  intro g h k
  ext x
  simp only [cotranslationOfSkewProduct_apply, Homeomorph.mul_apply]
  rw [S.mul_action h g ψ₀]
  exact (S.cocycle (S.σ g ψ₀) k h x).symm

/-- `Function.uncurry (cotranslationOfSkewProduct S ψ₀)` is jointly continuous into
`Homeomorph.instTopologicalSpace` (`bilateralCompactOpen`) whenever `X` and `G` are locally
compact and `G` is a topological group. -/
theorem continuous_cotranslationOfSkewProduct [LocallyCompactSpace X] [LocallyCompactSpace G]
    [IsTopologicalGroup G] (S : SkewProductSystem X G) (ψ₀ : S.Y) :
    Continuous (Function.uncurry (cotranslationOfSkewProduct S ψ₀)) := by
  rw [continuous_cotranslation_bilateral_iff_forward
    (isCotranslation_cotranslationOfSkewProduct S ψ₀)]
  let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
  rw [Homeomorph.isInducing_toContinuousMap_forwardCompactOpen.continuous_iff]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  dsimp only [Function.comp_apply]
  have huncurry :
      Function.uncurry (fun p : G × G ↦
        (Function.uncurry (cotranslationOfSkewProduct S ψ₀) p).toContinuousMap) =
      fun q : (G × G) × X ↦ (S.σ q.1.1 ψ₀).1 (q.1.2, q.2) := by
    ext ⟨⟨g, h⟩, x⟩
    simp
  rw [huncurry]
  have horb : Continuous (fun g : G ↦ (S.σ g ψ₀).1) :=
    continuous_subtype_val.comp (S.continuous_action.comp (continuous_id.prodMk continuous_const))
  exact continuous_eval.comp
    ((horb.comp continuous_fst.fst).prodMk (continuous_fst.snd.prodMk continuous_snd))

end FromSkewProduct

section FromCotranslation

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G]

/-- The hull element `ψ_g : G × X → X`, `(h, x) ↦ Z g h x` induced by a continuous cotranslation
`Z` (Section 3, Theorem 3.7). -/
def cotranslationSkewMap {Z : G → G → (X ≃ₜ X)} (hZ_cont : Continuous (Function.uncurry Z))
    [LocallyCompactPair X X] (g : G) : C(G × X, X) where
  toFun p := Z g p.1 p.2
  continuous_toFun :=
    Homeomorph.instContinuousEval.continuous_eval.comp
      ((hZ_cont.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)

omit [Group G] in
@[simp, grind =]
theorem cotranslationSkewMap_apply {Z : G → G → (X ≃ₜ X)}
    (hZ_cont : Continuous (Function.uncurry Z)) [LocallyCompactPair X X] (g h : G) (x : X) :
    cotranslationSkewMap hZ_cont g (h, x) = Z g h x :=
  rfl

/-- The orbit hull `Y_Z := Set.range (cotranslationSkewMap hZ_cont)` is admissible whenever `Z` is
a cotranslation (Section 3, Theorem 3.7). -/
theorem isAdmissibleHull_range_cotranslationSkewMap [LocallyCompactPair X X]
    {Z : G → G → (X ≃ₜ X)} (hZ : IsCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry Z)) :
    IsAdmissibleHull (Set.range (cotranslationSkewMap hZ_cont)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨g, rfl⟩ h
    refine ⟨Z g h, ?_⟩
    ext x
    simp [Homeomorph.toContinuousMap_apply, partialEvalGroup_apply]
  · rintro _ ⟨g, rfl⟩ x
    simp [cotranslation_one_right hZ g]

private theorem cotranslationSkewMap_mul_wellDefined [LocallyCompactPair X X]
    {Z : G → G → (X ≃ₜ X)} (hZ : IsCotranslation Z) (hZ_cont : Continuous (Function.uncurry Z))
    {g₁ g₂ : G} (hg : cotranslationSkewMap hZ_cont g₁ = cotranslationSkewMap hZ_cont g₂) (h : G) :
    cotranslationSkewMap hZ_cont (h * g₁) = cotranslationSkewMap hZ_cont (h * g₂) := by
  have hZeq : ∀ k : G, Z g₁ k = Z g₂ k := fun k ↦ by
    ext x
    exact congrArg (fun f : C(G × X, X) ↦ f (k, x)) hg
  ext ⟨k, x⟩
  simp only [cotranslationSkewMap_apply]
  rw [cotranslation_shift_left hZ g₁ h k, cotranslation_shift_left hZ g₂ h k, hZeq (k * h), hZeq h]

/-- The left action `σ_Z(h, ψ_g) = ψ_{h * g}` on `Set.range (cotranslationSkewMap hZ_cont)`
(Section 3, Theorem 3.7). -/
noncomputable def cotranslationSkewAction [LocallyCompactPair X X] {Z : G → G → (X ≃ₜ X)}
    (hZ_cont : Continuous (Function.uncurry Z)) (h : G)
    (y : Set.range (cotranslationSkewMap hZ_cont)) :
    Set.range (cotranslationSkewMap hZ_cont) :=
  ⟨cotranslationSkewMap hZ_cont (h * Classical.choose y.2),
    ⟨h * Classical.choose y.2, rfl⟩⟩

@[simp]
theorem cotranslationSkewAction_apply [LocallyCompactPair X X] {Z : G → G → (X ≃ₜ X)}
    (hZ : IsCotranslation Z) (hZ_cont : Continuous (Function.uncurry Z)) (h g : G) :
    cotranslationSkewAction hZ_cont h
        ⟨cotranslationSkewMap hZ_cont g, ⟨g, rfl⟩⟩ =
      ⟨cotranslationSkewMap hZ_cont (h * g), ⟨h * g, rfl⟩⟩ := by
  apply Subtype.ext
  exact cotranslationSkewMap_mul_wellDefined hZ hZ_cont
    (Classical.choose_spec
      (⟨g, rfl⟩ : cotranslationSkewMap hZ_cont g ∈ Set.range (cotranslationSkewMap hZ_cont))) h

/-- The transitive skew-product dynamical system `(X, G, Y_Z, σ_Z)` constructed from a
continuous cotranslation `Z : G → G → (X ≃ₜ X)` when `X` and `G` are locally compact, `G` is a
topological group, and `bilateralCompactOpen = forwardCompactOpen` (Section 3, Theorem 3.7 /
`\label{325}`). -/
noncomputable def skewProductOfCotranslation [LocallyCompactSpace X] [LocallyCompactSpace G]
    [IsTopologicalGroup G] {Z : G → G → (X ≃ₜ X)} (hZ : IsCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry Z))
    (hArens : (Homeomorph.bilateralCompactOpen : TopologicalSpace (X ≃ₜ X)) =
      Homeomorph.forwardCompactOpen) :
    SkewProductSystem X G where
  Y := Set.range (cotranslationSkewMap hZ_cont)
  σ := cotranslationSkewAction hZ_cont
  admissible := isAdmissibleHull_range_cotranslationSkewMap hZ hZ_cont
  one_action := by
    rintro ⟨_, ⟨g, rfl⟩⟩
    rw [cotranslationSkewAction_apply hZ]
    simp
  mul_action := by
    rintro h₁ h₂ ⟨_, ⟨g, rfl⟩⟩
    simp only [cotranslationSkewAction_apply hZ]
    congr 2
    exact mul_assoc h₁ h₂ g
  continuous_action := by
    refine continuous_induced_rng.mpr ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    let Y_Z := Set.range (cotranslationSkewMap hZ_cont)
    let slice : Y_Z × G → (X ≃ₜ X) :=
      fun p ↦ Classical.choose
        ((isAdmissibleHull_range_cotranslationSkewMap hZ hZ_cont).1 p.1.1 p.1.2 p.2)
    have hslice_fwd : Continuous[instTopologicalSpaceProd, Homeomorph.forwardCompactOpen]
        slice := by
      let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
      rw [Homeomorph.isInducing_toContinuousMap_forwardCompactOpen.continuous_iff]
      have heq : Homeomorph.toContinuousMap ∘ slice =
          fun p : Y_Z × G ↦ partialEvalGroup (p.1.1, p.2) := by
        ext p x
        exact congrArg (fun f : C(X, X) ↦ f x)
          (Classical.choose_spec
            ((isAdmissibleHull_range_cotranslationSkewMap hZ hZ_cont).1 p.1.1 p.1.2 p.2))
      rw [heq]
      exact continuous_partialEvalGroup.comp (continuous_subtype_val.prodMap continuous_id)
    have hslice_cont : Continuous slice := by
      change Continuous[instTopologicalSpaceProd, Homeomorph.bilateralCompactOpen] slice
      rwa [hArens]
    have huncurry_eq :
        Function.uncurry
            (fun p : G × Y_Z ↦ ((Subtype.val ∘ fun q : G × Y_Z ↦
              cotranslationSkewAction hZ_cont q.1 q.2) p)) =
          fun q : (G × Y_Z) × (G × X) ↦
            q.1.2.1 (q.2.1 * q.1.1, (slice (q.1.2, q.1.1)).symm q.2.2) := by
      ext ⟨⟨h, ⟨_, ⟨g, rfl⟩⟩⟩, k, x⟩
      simp only [Function.uncurry_apply_pair, Function.comp_apply, cotranslationSkewAction_apply hZ,
        cotranslationSkewMap_apply]
      have hsg : slice (⟨cotranslationSkewMap hZ_cont g, ⟨g, rfl⟩⟩, h) = Z g h := by
        ext z
        have hspec := congrArg (fun f : C(X, X) ↦ f z)
          (Classical.choose_spec
            ((isAdmissibleHull_range_cotranslationSkewMap hZ hZ_cont).1
              (cotranslationSkewMap hZ_cont g) ⟨g, rfl⟩ h))
        rw [Homeomorph.toContinuousMap_apply, partialEvalGroup_apply] at hspec
        exact hspec
      rw [hsg]
      change Z (h * g) k x = Z g (k * h) ((Z g h).symm x)
      rw [cotranslation_shift_left hZ g h k]
      rfl
    rw [huncurry_eq]
    have hinv_eval : Continuous (fun q : (G × Y_Z) × (G × X) ↦
        (slice (q.1.2, q.1.1)).symm q.2.2) :=
      Homeomorph.instContinuousEval.continuous_eval.comp
        ((Homeomorph.continuous_symm_bilateral.comp
            (hslice_cont.comp (continuous_fst.snd.prodMk continuous_fst.fst))).prodMk
          continuous_snd.snd)
    exact continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst.snd).prodMk
        ((continuous_snd.fst.mul continuous_fst.fst).prodMk hinv_eval))
  cocycle := by
    rintro ⟨_, ⟨g, rfl⟩⟩ k h x
    simp only [cotranslationSkewAction_apply hZ, cotranslationSkewMap_apply]
    rw [hZ g h k]
    rfl

theorem skewProductOfCotranslation_isTransitive [LocallyCompactSpace X] [LocallyCompactSpace G]
    [IsTopologicalGroup G] {Z : G → G → (X ≃ₜ X)} (hZ : IsCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry Z))
    (hArens : (Homeomorph.bilateralCompactOpen : TopologicalSpace (X ≃ₜ X)) =
      Homeomorph.forwardCompactOpen) :
    (skewProductOfCotranslation hZ hZ_cont hArens).IsTransitive := by
  rw [SkewProductSystem.isTransitive_iff]
  dsimp only [skewProductOfCotranslation]
  refine ⟨⟨⟨cotranslationSkewMap hZ_cont 1, ⟨1, rfl⟩⟩⟩, ?_⟩
  rintro ⟨_, ⟨g₁, rfl⟩⟩ ⟨_, ⟨g₂, rfl⟩⟩
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  simp only [cotranslationSkewAction_apply hZ]
  congr 2
  exact inv_mul_cancel_right g₂ g₁

private theorem skewProductSystem_ext {S₁ S₂ : SkewProductSystem X G}
    (hY : S₁.Y = S₂.Y)
    (hσ : ∀ (h : G) (y₁ : S₁.Y) (y₂ : S₂.Y), y₁.1 = y₂.1 → (S₁.σ h y₁).1 = (S₂.σ h y₂).1) :
    S₁ = S₂ := by
  rcases S₁ with ⟨Y₁, σ₁, adm₁, one₁, mul₁, cont₁, coc₁⟩
  rcases S₂ with ⟨Y₂, σ₂, adm₂, one₂, mul₂, cont₂, coc₂⟩
  dsimp only at hY hσ
  subst hY
  have hσ_eq : σ₁ = σ₂ := by
    funext h y
    exact Subtype.ext (hσ h y y rfl)
  subst hσ_eq
  rfl

private theorem pointedTransitiveSkewProduct_ext {P₁ P₂ : PointedTransitiveSkewProduct X G}
    (hsys : P₁.sys = P₂.sys) (hbp : P₁.basepoint.1 = P₂.basepoint.1) : P₁ = P₂ := by
  rcases P₁ with ⟨S₁, bp₁, tr₁⟩
  rcases P₂ with ⟨S₂, bp₂, tr₂⟩
  dsimp only at hsys hbp
  subst hsys
  congr 1
  exact Subtype.ext hbp

/-- **Theorem 3.7 (`\label{325}`, pointed bijection)**: when `X` and `G` are locally compact, `G`
is a topological group, and `bilateralCompactOpen = forwardCompactOpen`, there is an explicit
bijection between pointed transitive skew-product dynamical systems `(S, ψ₀)` and continuous
cotranslations `Z : G → G → (X ≃ₜ X)`. -/
noncomputable def pointedTransitiveSkewProductEquivContinuousCotranslation
    [LocallyCompactSpace X] [LocallyCompactSpace G] [IsTopologicalGroup G]
    (hArens : (Homeomorph.bilateralCompactOpen : TopologicalSpace (X ≃ₜ X)) =
      Homeomorph.forwardCompactOpen) :
    PointedTransitiveSkewProduct X G ≃ ContinuousCotranslation X G where
  toFun P :=
    ⟨cotranslationOfSkewProduct P.sys P.basepoint,
      isCotranslation_cotranslationOfSkewProduct P.sys P.basepoint,
      continuous_cotranslationOfSkewProduct P.sys P.basepoint⟩
  invFun Z :=
    { sys := skewProductOfCotranslation Z.2.1 Z.2.2 hArens
      basepoint := ⟨cotranslationSkewMap Z.2.2 1, ⟨1, rfl⟩⟩
      transitive := skewProductOfCotranslation_isTransitive Z.2.1 Z.2.2 hArens }
  left_inv P := by
    have hY : Set.range (cotranslationSkewMap
        (continuous_cotranslationOfSkewProduct P.sys P.basepoint)) = P.sys.Y := by
      ext φ
      refine ⟨?_, ?_⟩
      · rintro ⟨g, rfl⟩
        have h1 : cotranslationSkewMap
            (continuous_cotranslationOfSkewProduct P.sys P.basepoint) g =
            (P.sys.σ g P.basepoint).1 := by
          ext ⟨h, x⟩
          rfl
        rw [h1]
        exact (P.sys.σ g P.basepoint).2
      · intro hφ
        obtain ⟨g, hg⟩ := (P.sys.isTransitive_iff.mp P.transitive).2 P.basepoint ⟨φ, hφ⟩
        refine ⟨g, ?_⟩
        ext ⟨h, x⟩
        exact congrArg (fun ψ : P.sys.Y ↦ ψ.1 (h, x)) hg
    have hsys : skewProductOfCotranslation
        (isCotranslation_cotranslationOfSkewProduct P.sys P.basepoint)
        (continuous_cotranslationOfSkewProduct P.sys P.basepoint) hArens = P.sys := by
      refine skewProductSystem_ext hY fun h y₁ y₂ hyval ↦ ?_
      obtain ⟨g, hg⟩ := y₁.2
      have hy₁ : y₁ = ⟨cotranslationSkewMap
          (continuous_cotranslationOfSkewProduct P.sys P.basepoint) g, ⟨g, rfl⟩⟩ :=
        Subtype.ext hg.symm
      have hy₂ : P.sys.σ g P.basepoint = y₂ := by
        apply Subtype.ext
        rw [← hyval, ← hg]
        ext ⟨k, x⟩
        rfl
      rw [hy₁]
      simp only [skewProductOfCotranslation, cotranslationSkewAction_apply
        (isCotranslation_cotranslationOfSkewProduct P.sys P.basepoint)]
      rw [← hy₂, ← P.sys.mul_action h g P.basepoint]
      ext ⟨k, x⟩
      rfl
    refine pointedTransitiveSkewProduct_ext hsys ?_
    ext ⟨h, x⟩
    exact congrArg (fun ψ : P.sys.Y ↦ ψ.1 (h, x)) (P.sys.one_action P.basepoint)
  right_inv Z := by
    ext g h x
    simp [cotranslationOfSkewProduct, skewProductOfCotranslation,
      cotranslationSkewAction_apply Z.2.1]

/-- Specialized bijection of Theorem 3.7 when `X` is locally compact, locally connected, and
regular (such as `X = ℝ^d`), discharging Arens's coincidence condition automatically. -/
noncomputable def pointedTransitiveSkewProductEquivContinuousCotranslationOfLocallyConnected
    [LocallyCompactSpace X] [LocallyConnectedSpace X] [RegularSpace X]
    [LocallyCompactSpace G] [IsTopologicalGroup G] :
    PointedTransitiveSkewProduct X G ≃ ContinuousCotranslation X G :=
  pointedTransitiveSkewProductEquivContinuousCotranslation
    Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_locallyConnected

/-- Specialized bijection of Theorem 3.7 when `X` is compact Hausdorff and `G` is a locally
compact topological group. -/
noncomputable def pointedTransitiveSkewProductEquivContinuousCotranslationOfCompact
    [CompactSpace X] [T2Space X] [LocallyCompactSpace G] [IsTopologicalGroup G] :
    PointedTransitiveSkewProduct X G ≃ ContinuousCotranslation X G :=
  pointedTransitiveSkewProductEquivContinuousCotranslation
    Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2

private theorem skewProductSystem_action_congr {S₁ S₂ : SkewProductSystem X G}
    (hEq : S₁ = S₂) (g : G) (y₁ : S₁.Y) (y₂ : S₂.Y) (hy : y₁.1 = y₂.1) :
    (S₁.σ g y₁).1 = (S₂.σ g y₂).1 := by
  subst hEq
  have hy' : y₁ = y₂ := Subtype.ext hy
  subst hy'
  rfl

/-- **Theorem 3.7 (`\label{325}`, unpointed fiber characterization)**: two continuous
cotranslations `Z₁, Z₂ : G → G → (X ≃ₜ X)` induce the exact same unpointed transitive
skew-product system if and only if they differ by right translation of the initial state
`Z₂ g h = Z₁ (g * k) h` for some `k : G`. -/
theorem skewProductOfCotranslation_eq_iff [LocallyCompactSpace X] [LocallyCompactSpace G]
    [IsTopologicalGroup G]
    (hArens : (Homeomorph.bilateralCompactOpen : TopologicalSpace (X ≃ₜ X)) =
      Homeomorph.forwardCompactOpen)
    {Z₁ Z₂ : G → G → (X ≃ₜ X)}
    (hZ₁ : IsCotranslation Z₁) (hZ₁_cont : Continuous (Function.uncurry Z₁))
    (hZ₂ : IsCotranslation Z₂) (hZ₂_cont : Continuous (Function.uncurry Z₂)) :
    skewProductOfCotranslation hZ₁ hZ₁_cont hArens =
      skewProductOfCotranslation hZ₂ hZ₂_cont hArens ↔
      ∃ k : G, ∀ g h : G, Z₂ g h = Z₁ (g * k) h := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · have hY : Set.range (cotranslationSkewMap hZ₁_cont) =
        Set.range (cotranslationSkewMap hZ₂_cont) :=
      congrArg SkewProductSystem.Y hEq
    have hmem : cotranslationSkewMap hZ₂_cont 1 ∈ Set.range (cotranslationSkewMap hZ₁_cont) := by
      rw [hY]
      exact ⟨1, rfl⟩
    obtain ⟨k, hk⟩ := hmem
    refine ⟨k, fun g h ↦ ?_⟩
    have hval := skewProductSystem_action_congr hEq g
      (⟨cotranslationSkewMap hZ₁_cont k, ⟨k, rfl⟩⟩ :
        (skewProductOfCotranslation hZ₁ hZ₁_cont hArens).Y)
      (⟨cotranslationSkewMap hZ₂_cont 1, ⟨1, rfl⟩⟩ :
        (skewProductOfCotranslation hZ₂ hZ₂_cont hArens).Y)
      hk
    have hmap : cotranslationSkewMap hZ₁_cont (g * k) = cotranslationSkewMap hZ₂_cont g := by
      simpa [skewProductOfCotranslation, cotranslationSkewAction_apply hZ₁,
        cotranslationSkewAction_apply hZ₂] using hval
    ext x
    exact (congrArg (fun f : C(G × X, X) ↦ f (h, x)) hmap).symm
  · rintro ⟨k, hk⟩
    have hmap : ∀ g : G,
        cotranslationSkewMap hZ₂_cont g = cotranslationSkewMap hZ₁_cont (g * k) := by
      intro g
      ext ⟨h, x⟩
      simp [hk g h]
    have hY : Set.range (cotranslationSkewMap hZ₁_cont) =
        Set.range (cotranslationSkewMap hZ₂_cont) := by
      ext φ
      refine ⟨?_, ?_⟩
      · rintro ⟨g, rfl⟩
        refine ⟨g * k⁻¹, ?_⟩
        rw [hmap, inv_mul_cancel_right]
      · rintro ⟨g, rfl⟩
        exact ⟨g * k, (hmap g).symm⟩
    refine skewProductSystem_ext hY fun h y₁ y₂ hyval ↦ ?_
    obtain ⟨g, hg⟩ := y₂.2
    have hy₁ : y₁ = ⟨cotranslationSkewMap hZ₁_cont (g * k), ⟨g * k, rfl⟩⟩ :=
      Subtype.ext (hyval.trans (hg.symm.trans (hmap g)))
    have hy₂ : y₂ = ⟨cotranslationSkewMap hZ₂_cont g, ⟨g, rfl⟩⟩ :=
      Subtype.ext hg.symm
    have hL : ((skewProductOfCotranslation hZ₁ hZ₁_cont hArens).σ h y₁).1 =
        cotranslationSkewMap hZ₁_cont (h * (g * k)) := by
      rw [hy₁]
      simp only [skewProductOfCotranslation, cotranslationSkewAction_apply hZ₁]
    have hR : ((skewProductOfCotranslation hZ₂ hZ₂_cont hArens).σ h y₂).1 =
        cotranslationSkewMap hZ₁_cont ((h * g) * k) := by
      rw [hy₂]
      dsimp only [skewProductOfCotranslation]
      rw [cotranslationSkewAction_apply hZ₂]
      exact hmap (h * g)
    rw [hL, hR, mul_assoc]

end FromCotranslation

end Theorem37

/-! ### 6. Skew-product group homomorphisms on `G × X` (Proposition 3.12) -/

section Proposition311

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G]

/-- The homeomorphism `W_Z(g) : (G × X) ≃ₜ (G × X)` sending `(h, x) ↦ (g * h, Z h g x)`
associated to a continuous cotranslation `Z : G → G → (X ≃ₜ X)` (Section 3, Proposition 3.12 /
`\label{202}`). -/
def skewHomeomorphOfCotranslation [LocallyCompactPair X X] [IsTopologicalGroup G]
    {Z : G → G → (X ≃ₜ X)} (hZ_cont : Continuous (Function.uncurry Z)) (g : G) :
    (G × X) ≃ₜ (G × X) where
  toFun p := (g * p.1, Z p.1 g p.2)
  invFun q := (g⁻¹ * q.1, (Z (g⁻¹ * q.1) g).symm q.2)
  left_inv p := by
    dsimp only
    ext
    · exact inv_mul_cancel_left g p.1
    · dsimp only
      rw [inv_mul_cancel_left]
      exact (Z p.1 g).symm_apply_apply p.2
  right_inv q := by
    dsimp only
    ext
    · exact mul_inv_cancel_left g q.1
    · dsimp only
      exact (Z (g⁻¹ * q.1) g).apply_symm_apply q.2
  continuous_toFun :=
    (continuous_const.mul continuous_fst).prodMk
      (Homeomorph.instContinuousEval.continuous_eval.comp
        ((hZ_cont.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd))
  continuous_invFun :=
    (continuous_const.mul continuous_fst).prodMk
      (Homeomorph.instContinuousEval.continuous_eval.comp
        ((Homeomorph.continuous_symm_bilateral.comp
          (hZ_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_const))).prodMk
          continuous_snd))

/-- The group homomorphism `W_Z : G →* ((G × X) ≃ₜ (G × X))` induced by a continuous
cotranslation `Z` (Section 3, Proposition 3.12 / `\label{202}`). -/
def skewMonoidHomOfCotranslation [LocallyCompactPair X X] [IsTopologicalGroup G]
    {Z : G → G → (X ≃ₜ X)} (hZ : IsCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry Z)) :
    G →* ((G × X) ≃ₜ (G × X)) where
  toFun := skewHomeomorphOfCotranslation hZ_cont
  map_one' := by
    refine Homeomorph.ext fun p ↦ ?_
    rcases p with ⟨h, x⟩
    refine Prod.ext ?_ ?_
    · simp [skewHomeomorphOfCotranslation]
    · simp [skewHomeomorphOfCotranslation, cotranslation_one_right hZ h]
  map_mul' g₂ g₁ := by
    refine Homeomorph.ext fun p ↦ ?_
    rcases p with ⟨h, x⟩
    refine Prod.ext ?_ ?_
    · simp [skewHomeomorphOfCotranslation, mul_assoc]
    · simp only [skewHomeomorphOfCotranslation, Homeomorph.mul_apply]
      change Z h (g₂ * g₁) x = (Z (g₁ * h) g₂ * Z h g₁) x
      rw [hZ h g₁ g₂]

@[simp, grind =]
theorem skewMonoidHomOfCotranslation_apply [LocallyCompactPair X X] [IsTopologicalGroup G]
    {Z : G → G → (X ≃ₜ X)} (hZ : IsCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry Z)) (g h : G) (x : X) :
    skewMonoidHomOfCotranslation hZ hZ_cont g (h, x) = (g * h, Z h g x) :=
  rfl

/-- Joint continuity of `skewMonoidHomOfCotranslation` into `Homeomorph.instTopologicalSpace`
(`bilateralCompactOpen`) whenever `X` is locally compact and `G` is a topological group. -/
theorem continuous_skewMonoidHomOfCotranslation [LocallyCompactSpace X]
    [IsTopologicalGroup G] {Z : G → G → (X ≃ₜ X)} (hZ : IsCotranslation Z)
    (hZ_cont : Continuous (Function.uncurry Z)) :
    Continuous (skewMonoidHomOfCotranslation hZ hZ_cont) := by
  rw [Homeomorph.isInducing_bilateralEmbedding.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have huncurry :
        Function.uncurry (fun g : G ↦
          (skewMonoidHomOfCotranslation hZ hZ_cont g).bilateralEmbedding.1) =
        fun q : G × (G × X) ↦ (q.1 * q.2.1, Z q.2.1 q.1 q.2.2) := by
      ext ⟨g, h, x⟩ <;> simp
    rw [huncurry]
    exact (continuous_fst.mul continuous_snd.fst).prodMk
      (Homeomorph.instContinuousEval.continuous_eval.comp
        ((hZ_cont.comp (continuous_snd.fst.prodMk continuous_fst)).prodMk continuous_snd.snd))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have huncurry :
        Function.uncurry (fun g : G ↦
          (skewMonoidHomOfCotranslation hZ hZ_cont g).bilateralEmbedding.2) =
        fun q : G × (G × X) ↦ (q.1⁻¹ * q.2.1, (Z (q.1⁻¹ * q.2.1) q.1).symm q.2.2) := by
      ext ⟨g, h, x⟩ <;> simp [skewMonoidHomOfCotranslation, skewHomeomorphOfCotranslation]
    rw [huncurry]
    exact (continuous_fst.inv.mul continuous_snd.fst).prodMk
      (Homeomorph.instContinuousEval.continuous_eval.comp
        ((Homeomorph.continuous_symm_bilateral.comp
          (hZ_cont.comp
            ((continuous_fst.inv.mul continuous_snd.fst).prodMk continuous_fst))).prodMk
          continuous_snd.snd))

/-- The cotranslation `Z_W h g : X ≃ₜ X` extracted from a group morphism
`W : G →* ((G × X) ≃ₜ (G × X))` satisfying `(W g (h, x)).1 = g * h` (Section 3,
Proposition 3.12 / `\label{202}`). -/
def cotranslationOfSkewGroupHom (W : G →* ((G × X) ≃ₜ (G × X)))
    (hW_proj : ∀ g h x, (W g (h, x)).1 = g * h) (h g : G) : X ≃ₜ X where
  toFun x := (W g (h, x)).2
  invFun y := (W g⁻¹ (g * h, y)).2
  left_inv x := by
    have h1 : W g (h, x) = (g * h, (W g (h, x)).2) := Prod.ext (hW_proj g h x) rfl
    have h2 : (W g⁻¹ * W g) (h, x) = (h, x) := by rw [← map_mul, inv_mul_cancel, map_one]; rfl
    have h3 : W g⁻¹ (g * h, (W g (h, x)).2) = (h, x) := by
      calc
        W g⁻¹ (g * h, (W g (h, x)).2) = W g⁻¹ (W g (h, x)) := by rw [← h1]
        _ = (W g⁻¹ * W g) (h, x) := rfl
        _ = (h, x) := h2
    exact congrArg Prod.snd h3
  right_inv y := by
    have h1 : W g⁻¹ (g * h, y) = (h, (W g⁻¹ (g * h, y)).2) := by
      refine Prod.ext ?_ rfl
      rw [hW_proj g⁻¹ (g * h) y, inv_mul_cancel_left]
    have h2 : (W g * W g⁻¹) (g * h, y) = (g * h, y) := by
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    have h3 : W g (h, (W g⁻¹ (g * h, y)).2) = (g * h, y) := by
      calc
        W g (h, (W g⁻¹ (g * h, y)).2) = W g (W g⁻¹ (g * h, y)) := by rw [← h1]
        _ = (W g * W g⁻¹) (g * h, y) := rfl
        _ = (g * h, y) := h2
    exact congrArg Prod.snd h3
  continuous_toFun :=
    continuous_snd.comp ((W g).continuous.comp (continuous_const.prodMk continuous_id))
  continuous_invFun :=
    continuous_snd.comp ((W g⁻¹).continuous.comp (continuous_const.prodMk continuous_id))

@[simp, grind =]
theorem cotranslationOfSkewGroupHom_apply (W : G →* ((G × X) ≃ₜ (G × X)))
    (hW_proj : ∀ g h x, (W g (h, x)).1 = g * h) (h g : G) (x : X) :
    cotranslationOfSkewGroupHom W hW_proj h g x = (W g (h, x)).2 :=
  rfl

/-- `cotranslationOfSkewGroupHom W hW_proj` is a cotranslation (Section 3, Proposition 3.12). -/
theorem isCotranslation_cotranslationOfSkewGroupHom (W : G →* ((G × X) ≃ₜ (G × X)))
    (hW_proj : ∀ g h x, (W g (h, x)).1 = g * h) :
    IsCotranslation (cotranslationOfSkewGroupHom W hW_proj) := by
  intro h g₁ g₂
  ext x
  simp only [cotranslationOfSkewGroupHom_apply, Homeomorph.mul_apply, map_mul]
  have h1 : W g₁ (h, x) = (g₁ * h, (W g₁ (h, x)).2) := Prod.ext (hW_proj g₁ h x) rfl
  exact congrArg (fun p : G × X ↦ (W g₂ p).2) h1

/-- Joint continuity of `Function.uncurry (cotranslationOfSkewGroupHom W hW_proj)` into
`Homeomorph.instTopologicalSpace` (`bilateralCompactOpen`). -/
theorem continuous_cotranslationOfSkewGroupHom [LocallyCompactSpace X] [LocallyCompactSpace G]
    [IsTopologicalGroup G] (W : G →* ((G × X) ≃ₜ (G × X))) (hW_cont : Continuous W)
    (hW_proj : ∀ g h x, (W g (h, x)).1 = g * h) :
    Continuous (Function.uncurry (cotranslationOfSkewGroupHom W hW_proj)) := by
  rw [continuous_cotranslation_bilateral_iff_forward
    (isCotranslation_cotranslationOfSkewGroupHom W hW_proj)]
  let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
  rw [Homeomorph.isInducing_toContinuousMap_forwardCompactOpen.continuous_iff]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  dsimp only [Function.comp_apply]
  have huncurry :
      Function.uncurry (fun p : G × G ↦
        (Function.uncurry (cotranslationOfSkewGroupHom W hW_proj) p).toContinuousMap) =
      fun q : (G × G) × X ↦ (W q.1.2 (q.1.1, q.2)).2 := by
    ext ⟨⟨h, g⟩, x⟩
    simp
  rw [huncurry]
  exact continuous_snd.comp
    (Homeomorph.instContinuousEval.continuous_eval.comp
      ((hW_cont.comp continuous_fst.snd).prodMk (continuous_fst.fst.prodMk continuous_snd)))

/-- **Proposition 3.12**: when `X` and `G` are locally compact and `G` is a
topological group, there is an explicit bijection between continuous cotranslations
`Z : G → G → (X ≃ₜ X)` and continuous group morphisms `W : G →* ((G × X) ≃ₜ (G × X))`
covering left multiplication `(W g (h, x)).1 = g * h`. -/
def cotranslationEquivSkewGroupHom [LocallyCompactSpace X] [LocallyCompactSpace G]
    [IsTopologicalGroup G] :
    ContinuousCotranslation X G ≃
      {W : G →* ((G × X) ≃ₜ (G × X)) // Continuous W ∧ ∀ g h x, (W g (h, x)).1 = g * h} where
  toFun Z :=
    ⟨skewMonoidHomOfCotranslation Z.2.1 Z.2.2,
      continuous_skewMonoidHomOfCotranslation Z.2.1 Z.2.2,
      fun _ _ _ ↦ rfl⟩
  invFun W :=
    ⟨cotranslationOfSkewGroupHom W.1 W.2.2,
      isCotranslation_cotranslationOfSkewGroupHom W.1 W.2.2,
      continuous_cotranslationOfSkewGroupHom W.1 W.2.1 W.2.2⟩
  left_inv Z := by
    ext h g x
    rfl
  right_inv W := by
    ext g ⟨h, x⟩
    · exact (W.2.2 g h x).symm
    · rfl

end Proposition311

end SkewProducts

end Papers.arxiv_2406_16887
