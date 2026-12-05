module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v1), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12270.FrameBundle
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Change

/-!
# Geometric Diffusion and Quadratic Casimir on `SO⁺(M)`

This module formalizes Section 2.2 (`\label{fp_om1}`) and the quadratic Casimir operator of
Basquens, Lasanta, Mompó, Varo, and Villaseñor (`arXiv:2403.12270v1`, *Spacetime symmetries and
geometric diffusion*):

1. **Differential operators on `C^∞(SO⁺(M))`**:
   Directional derivatives `frameDirectionalDeriv` along `FrameTangentVec u` via the canonical
   tangent bundle trivialization and Levi-Civita Christoffel symbols, ambient extension
   `extendAmbientFrameDeriv`, first-order fundamental and basic operators
   `fundamentalAmbientDeriv`, `basicAmbientDeriv`, and second-order operators
   `fundamentalAmbientSq`, `boostSqDeriv`, `rotationSqDeriv`.
2. **Quadratic Casimir operator `𝒞`**:
   `frameCasimirOp F = ∑_{0 ≤ I < J ≤ n} η_{II} η_{JJ} λ(X_{IJ})² F` and its decomposition
   `frameCasimirOp_eq_rotation_sub_boost`:
   `𝒞 F = ∑_{1 ≤ i < j ≤ n} V_{ij}² F - ∑_{i=1}^n V_i² F`.
3. **Franchi–Le Jan generator `ℒ` and Fokker–Planck equation (`\label{fp_om1}`)**:
   `frameDiffusionGenerator σ F = H_0 F + (σ² / 2) ∑_{i=1}^n V_i² F` and the frame-bundle
   Fokker–Planck equation `(H_0 - (σ² / 2) ∑_{i=1}^n V_i²) F = 0` (`SatisfiesFrameFokkerPlanck`).

## Main declarations

* `Papers.«arxiv-2403.12270».AmbientFrameMap`,
  `Papers.«arxiv-2403.12270».toAmbientFrame`,
  `Papers.«arxiv-2403.12270».frameCoordVel`,
  `Papers.«arxiv-2403.12270».frameDirectionalDeriv`,
  `Papers.«arxiv-2403.12270».frameVecFieldApply`,
  `Papers.«arxiv-2403.12270».extendAmbientFrameDeriv`,
  `Papers.«arxiv-2403.12270».fundamentalAmbientDeriv`,
  `Papers.«arxiv-2403.12270».basicAmbientDeriv`,
  `Papers.«arxiv-2403.12270».fundamentalAmbientDeriv_toAmbientFrame`,
  `Papers.«arxiv-2403.12270».basicAmbientDeriv_toAmbientFrame`
* `Papers.«arxiv-2403.12270».fundamentalAmbientSq`,
  `Papers.«arxiv-2403.12270».boostSqDeriv`,
  `Papers.«arxiv-2403.12270».rotationSqDeriv`,
  `Papers.«arxiv-2403.12270».frameCasimirOp`,
  `Papers.«arxiv-2403.12270».frameCasimirOp_eq_rotation_sub_boost`
* `Papers.«arxiv-2403.12270».frameDiffusionGenerator`,
  `Papers.«arxiv-2403.12270».SatisfiesFrameFokkerPlanck`,
  `Papers.«arxiv-2403.12270».satisfiesFrameFokkerPlanck_def`,
  `Papers.«arxiv-2403.12270».satisfiesFrameFokkerPlanck_iff`

## Source correspondence

* `main.tex` (`arXiv:2403.12270v1`, Section 2.1–2.2):
  - Casimir operator `𝒞 = ∑_{0 ≤ I < J ≤ n} η_{II} η_{JJ} λ(X_{IJ})² = ∑ V_{ij}² - ∑ V_i²`:
    `frameCasimirOp`, `frameCasimirOp_eq_rotation_sub_boost`.
  - Franchi–Le Jan generator `ℒ = H_0 + (σ² / 2) ∑_{i=1}^n V_i²` and Fokker–Planck equation
    `\label{fp_om1}`: `frameDiffusionGenerator`, `SatisfiesFrameFokkerPlanck`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric MulOpposite Set Topology
open TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix

namespace Papers.arxiv_2403_12270

/-- Ambient linear-frame fiber type `(Fin (1 + n) → ℝ) →ₗ[ℝ] T_x M` used to extend scalar
functions on `SO⁺(M)` off the submanifold when taking coordinate directional derivatives. -/
abbrev AmbientFrameMap (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (x : M) :=
  (Fin (1 + n) → ℝ) →ₗ[ℝ] TangentSpace I x

section FrameDifferentialOperators

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
  {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}

/-- Embed `SO⁺(M)` into the ambient linear-frame bundle `Σ x : M, AmbientFrameMap n I M x`. -/
@[expose] def toAmbientFrame (u : RestrictedFrameBundle hg τ_or o) :
    Σ x : M, AmbientFrameMap n I M x :=
  ⟨u.1, u.2.1.toLinearMap⟩

theorem toAmbientFrame_def (u : RestrictedFrameBundle hg τ_or o) :
    toAmbientFrame u = ⟨u.1, u.2.1.toLinearMap⟩ :=
  rfl

/-- Covariant frame velocity `φ̇(w) = φ(Y w) - Γ_{u.1}(X, φ(w))` in the canonical bundle
trivialization at `u.1` associated to `W = (X, Y) ∈ FrameTangentVec u`. -/
@[expose] def frameCoordVel (u : RestrictedFrameBundle hg τ_or o) (W : FrameTangentVec u) :
    (Fin (1 + n) → ℝ) →L[ℝ] E :=
  let e := trivializationAt E (TangentSpace I) u.1
  let Γ := christoffelMap (Module.finBasis ℝ E)
    (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) u.1
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦
        e.continuousLinearMapAt ℝ u.1 (u.2.1 (W.vertGen.1 *ᵥ w)) -
          Γ W.baseVec (e.continuousLinearMapAt ℝ u.1 (u.2.1 w))
      map_add' := fun w₁ w₂ ↦ by
        simp only [Matrix.mulVec_add, map_add]
        abel
      map_smul' := fun r w ↦ by
        simp only [Matrix.mulVec_smul, map_smul, RingHom.id_apply]
        module }

theorem frameCoordVel_def (u : RestrictedFrameBundle hg τ_or o) (W : FrameTangentVec u) :
    frameCoordVel u W =
      let e := trivializationAt E (TangentSpace I) u.1
      let Γ := christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) u.1
      LinearMap.toContinuousLinearMap
        { toFun := fun w ↦
            e.continuousLinearMapAt ℝ u.1 (u.2.1 (W.vertGen.1 *ᵥ w)) -
              Γ W.baseVec (e.continuousLinearMapAt ℝ u.1 (u.2.1 w))
          map_add' := fun w₁ w₂ ↦ by
            simp only [Matrix.mulVec_add, map_add]
            abel
          map_smul' := fun r w ↦ by
            simp only [Matrix.mulVec_smul, map_smul, RingHom.id_apply]
            module } :=
  rfl

/-- Directional derivative `W(F)(u)` of an ambiently extended smooth function
`F : (Σ x : M, AmbientFrameMap n I M x) → ℝ` along `W = (X, Y) ∈ FrameTangentVec u`:
`W(F)(u) = X^α ∂_{x^α} F + (φ(Y) - Γ(X, φ))^α_I ∂_{e^α_I} F`. -/
@[expose] def frameDirectionalDeriv
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (W : FrameTangentVec u) : ℝ :=
  let e := trivializationAt E (TangentSpace I) u.1
  let E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E :=
    (e.continuousLinearMapAt ℝ u.1).toLinearMap.comp u.2.1.toLinearMap
  mvfderiv I
      (fun y : M ↦ F ⟨y, (e.symmL ℝ y).toLinearMap.comp E₀⟩)
      u.1 W.baseVec +
    fderiv ℝ
      (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
        F ⟨u.1, (e.symmL ℝ u.1).toLinearMap.comp (E₀ + A.toLinearMap)⟩)
      0 (frameCoordVel u W)

theorem frameDirectionalDeriv_def
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (W : FrameTangentVec u) :
    frameDirectionalDeriv F u W =
      let e := trivializationAt E (TangentSpace I) u.1
      let E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E :=
        (e.continuousLinearMapAt ℝ u.1).toLinearMap.comp u.2.1.toLinearMap
      mvfderiv I
          (fun y : M ↦ F ⟨y, (e.symmL ℝ y).toLinearMap.comp E₀⟩)
          u.1 W.baseVec +
        fderiv ℝ
          (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
            F ⟨u.1, (e.symmL ℝ u.1).toLinearMap.comp (E₀ + A.toLinearMap)⟩)
          0 (frameCoordVel u W) :=
  rfl

/-- Action of a vector field `X` on `SO⁺(M)` on an ambiently extended scalar function `F`. -/
@[expose] def frameVecFieldApply
    (X : ∀ u : RestrictedFrameBundle hg τ_or o, FrameTangentVec u)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) : ℝ :=
  frameDirectionalDeriv F u (X u)

theorem frameVecFieldApply_def
    (X : ∀ u : RestrictedFrameBundle hg τ_or o, FrameTangentVec u)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    frameVecFieldApply X F u = frameDirectionalDeriv F u (X u) :=
  rfl

/-- Extension of `X(F)` to the ambient linear-frame bundle using the coordinate formula
`X_ext(F)(y, φ) = X_base(F) + φ̇(F)` so second-order operators `X²(F)` are well-defined. -/
@[expose] def extendAmbientFrameDeriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X_base : (y : M) → AmbientFrameMap n I M y → TangentSpace I y)
    (X_vert : (y : M) → AmbientFrameMap n I M y → lorentzLieSubalgebra n)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) : ℝ :=
  let e := trivializationAt E (TangentSpace I) p.1
  let E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E :=
    (e.continuousLinearMapAt ℝ p.1).toLinearMap.comp p.2
  let Γ := christoffelMap (Module.finBasis ℝ E)
    (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) p.1
  let dφ : (Fin (1 + n) → ℝ) →L[ℝ] E :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦
          e.continuousLinearMapAt ℝ p.1 (p.2 ((X_vert p.1 p.2).1 *ᵥ w)) -
            Γ (X_base p.1 p.2) (e.continuousLinearMapAt ℝ p.1 (p.2 w))
        map_add' := fun w₁ w₂ ↦ by simp only [Matrix.mulVec_add, map_add]; abel
        map_smul' := fun r w ↦ by
          simp only [Matrix.mulVec_smul, map_smul, RingHom.id_apply]; module }
  mvfderiv I
      (fun y : M ↦ F ⟨y, (e.symmL ℝ y).toLinearMap.comp E₀⟩)
      p.1 (X_base p.1 p.2) +
    fderiv ℝ
      (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
        F ⟨p.1, (e.symmL ℝ p.1).toLinearMap.comp (E₀ + A.toLinearMap)⟩)
      0 dφ

theorem extendAmbientFrameDeriv_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X_base : (y : M) → AmbientFrameMap n I M y → TangentSpace I y)
    (X_vert : (y : M) → AmbientFrameMap n I M y → lorentzLieSubalgebra n)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) :
    extendAmbientFrameDeriv g X_base X_vert F p =
      let e := trivializationAt E (TangentSpace I) p.1
      let E₀ : (Fin (1 + n) → ℝ) →ₗ[ℝ] E :=
        (e.continuousLinearMapAt ℝ p.1).toLinearMap.comp p.2
      let Γ := christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) p.1
      let dφ : (Fin (1 + n) → ℝ) →L[ℝ] E :=
        LinearMap.toContinuousLinearMap
          { toFun := fun w ↦
              e.continuousLinearMapAt ℝ p.1 (p.2 ((X_vert p.1 p.2).1 *ᵥ w)) -
                Γ (X_base p.1 p.2) (e.continuousLinearMapAt ℝ p.1 (p.2 w))
            map_add' := fun w₁ w₂ ↦ by simp only [Matrix.mulVec_add, map_add]; abel
            map_smul' := fun r w ↦ by
              simp only [Matrix.mulVec_smul, map_smul, RingHom.id_apply]; module }
      mvfderiv I
          (fun y : M ↦ F ⟨y, (e.symmL ℝ y).toLinearMap.comp E₀⟩)
          p.1 (X_base p.1 p.2) +
        fderiv ℝ
          (fun A : (Fin (1 + n) → ℝ) →L[ℝ] E ↦
            F ⟨p.1, (e.symmL ℝ p.1).toLinearMap.comp (E₀ + A.toLinearMap)⟩)
          0 dφ :=
  rfl

/-- Fundamental vector field `λ(Y)` extended to `AmbientFrameMap`: `(y, φ) ↦ φ ∘ Y`. -/
@[expose] def fundamentalAmbientDeriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Y : lorentzLieSubalgebra n)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) : ℝ :=
  extendAmbientFrameDeriv g (fun _ _ ↦ 0) (fun _ _ ↦ Y) F p

theorem fundamentalAmbientDeriv_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Y : lorentzLieSubalgebra n)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) :
    fundamentalAmbientDeriv g Y F p =
      extendAmbientFrameDeriv g (fun _ _ ↦ 0) (fun _ _ ↦ Y) F p :=
  rfl

/-- Basic horizontal vector field `H_v` extended to `AmbientFrameMap`: `(y, φ) ↦ φ(v)`. -/
@[expose] def basicAmbientDeriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Fin (1 + n) → ℝ)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) : ℝ :=
  extendAmbientFrameDeriv g (fun _ φ ↦ φ v) (fun _ _ ↦ 0) F p

theorem basicAmbientDeriv_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Fin (1 + n) → ℝ)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) :
    basicAmbientDeriv g v F p =
      extendAmbientFrameDeriv g (fun _ φ ↦ φ v) (fun _ _ ↦ 0) F p :=
  rfl

/-- Agreement of `fundamentalAmbientDeriv g Y F` along `toAmbientFrame u` with
`frameVecFieldApply (frameFundamentalVec Y) F u`. -/
theorem fundamentalAmbientDeriv_toAmbientFrame (Y : lorentzLieSubalgebra n)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    fundamentalAmbientDeriv g Y F (toAmbientFrame u) =
      frameVecFieldApply (frameFundamentalVec Y) F u := by
  rw [frameVecFieldApply_def, frameFundamentalVec_def]
  dsimp only [fundamentalAmbientDeriv, extendAmbientFrameDeriv, frameDirectionalDeriv,
    frameCoordVel, toAmbientFrame]
  rfl

/-- Agreement of `basicAmbientDeriv g v F` along `toAmbientFrame u` with
`frameVecFieldApply (frameBasicVec v) F u`. -/
theorem basicAmbientDeriv_toAmbientFrame (v : Fin (1 + n) → ℝ)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    basicAmbientDeriv g v F (toAmbientFrame u) =
      frameVecFieldApply (frameBasicVec v) F u := by
  rw [frameVecFieldApply_def, frameBasicVec_def]
  dsimp only [basicAmbientDeriv, extendAmbientFrameDeriv, frameDirectionalDeriv,
    frameCoordVel, toAmbientFrame]
  rfl

/-- Second-order fundamental differential operator `λ(Y)² F = λ(Y)(λ(Y)(F))`. -/
@[expose] def fundamentalAmbientSq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Y : lorentzLieSubalgebra n)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ) :
    (Σ x : M, AmbientFrameMap n I M x) → ℝ :=
  fundamentalAmbientDeriv g Y (fundamentalAmbientDeriv g Y F)

theorem fundamentalAmbientSq_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Y : lorentzLieSubalgebra n)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ) :
    fundamentalAmbientSq g Y F = fundamentalAmbientDeriv g Y (fundamentalAmbientDeriv g Y F) :=
  rfl

/-- Second-order boost operator `V_i² F = λ(X_{0i})² F`. -/
@[expose] def boostSqDeriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (i : Fin n) (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ) :
    (Σ x : M, AmbientFrameMap n I M x) → ℝ :=
  fundamentalAmbientSq g (lorentzGenerator n 0 (Fin.natAdd 1 i)) F

theorem boostSqDeriv_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (i : Fin n) (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ) :
    boostSqDeriv g i F = fundamentalAmbientSq g (lorentzGenerator n 0 (Fin.natAdd 1 i)) F :=
  rfl

/-- Second-order rotation operator `V_{ij}² F = λ(X_{ij})² F`. -/
@[expose] def rotationSqDeriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (i j : Fin n) (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ) :
    (Σ x : M, AmbientFrameMap n I M x) → ℝ :=
  fundamentalAmbientSq g (lorentzGenerator n (Fin.natAdd 1 i) (Fin.natAdd 1 j)) F

theorem rotationSqDeriv_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (i j : Fin n) (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ) :
    rotationSqDeriv g i j F =
      fundamentalAmbientSq g (lorentzGenerator n (Fin.natAdd 1 i) (Fin.natAdd 1 j)) F :=
  rfl

/-- The quadratic Casimir operator `𝒞 F = ∑_{0 ≤ I < J ≤ n} η_{II} η_{JJ} λ(X_{IJ})² F`
on `C^∞(SO⁺(M))`. -/
@[expose] def frameCasimirOp
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) : ℝ :=
  ∑ idx ∈ Finset.univ.filter (fun idx : Fin (1 + n) × Fin (1 + n) ↦ idx.1 < idx.2),
    minkowskiSign n idx.1 * minkowskiSign n idx.2 *
      fundamentalAmbientSq g (lorentzGenerator n idx.1 idx.2) F p

theorem frameCasimirOp_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) :
    frameCasimirOp g F p =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin (1 + n) × Fin (1 + n) ↦ idx.1 < idx.2),
        minkowskiSign n idx.1 * minkowskiSign n idx.2 *
          fundamentalAmbientSq g (lorentzGenerator n idx.1 idx.2) F p :=
  rfl

/-- Decomposition of the quadratic Casimir operator into rotations minus boosts:
`𝒞 F = ∑_{1 ≤ i < j ≤ n} V_{ij}² F - ∑_{i=1}^n V_i² F`. -/
theorem frameCasimirOp_eq_rotation_sub_boost
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) :
    frameCasimirOp g F p =
      (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2),
        rotationSqDeriv g q.1 q.2 F p) -
      ∑ i : Fin n, boostSqDeriv g i F p := by
  classical
  dsimp only [frameCasimirOp, rotationSqDeriv, boostSqDeriv]
  let S := Finset.univ.filter (fun idx : Fin (1 + n) × Fin (1 + n) ↦ idx.1 < idx.2)
  have hsplit : S = S.filter (fun idx ↦ idx.1 = 0) ∪ S.filter (fun idx ↦ ¬idx.1 = 0) :=
    (Finset.filter_union_filter_not_eq _ S).symm
  have hdisj : Disjoint (S.filter (fun idx ↦ idx.1 = 0)) (S.filter (fun idx ↦ ¬idx.1 = 0)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  change ∑ idx ∈ S,
      minkowskiSign n idx.1 * minkowskiSign n idx.2 *
        fundamentalAmbientSq g (lorentzGenerator n idx.1 idx.2) F p = _
  rw [hsplit, Finset.sum_union hdisj]
  have hboost : ∑ idx ∈ S.filter (fun idx ↦ idx.1 = 0),
      minkowskiSign n idx.1 * minkowskiSign n idx.2 *
        fundamentalAmbientSq g (lorentzGenerator n idx.1 idx.2) F p =
      -∑ i : Fin n,
        fundamentalAmbientSq g (lorentzGenerator n 0 (Fin.natAdd 1 i)) F p := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun (i : Fin n) _ ↦ ((0 : Fin (1 + n)), Fin.natAdd 1 i))
      ?_ ?_ ?_ ?_).symm
    · intro i _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, trivial⟩
      rw [Fin.lt_def]
      simp [Nat.add_comm]
    · intro i₁ _ i₂ _ h
      have hv := congrArg (fun x ↦ x.2.val) h
      simp only [Fin.natAdd] at hv
      exact Fin.ext (by omega)
    · intro idx hidx
      simp only [Finset.mem_filter] at hidx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      obtain ⟨hlt, hidx1⟩ := hidx
      have hidx2_pos : 0 < idx.2.val := by rw [hidx1, Fin.lt_def] at hlt; exact hlt
      refine ⟨⟨idx.2.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      · exact congrArg Fin.val hidx1.symm
      · dsimp [Fin.natAdd]; omega
    · intro i _
      simp only [minkowskiSign_zero, minkowskiSign_natAdd]
      ring
  have hrot : ∑ idx ∈ S.filter (fun idx ↦ idx.1 ≠ 0),
      minkowskiSign n idx.1 * minkowskiSign n idx.2 *
        fundamentalAmbientSq g (lorentzGenerator n idx.1 idx.2) F p =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2),
        fundamentalAmbientSq g
          (lorentzGenerator n (Fin.natAdd 1 q.1) (Fin.natAdd 1 q.2)) F p := by
    refine (Finset.sum_bij
      (fun (q : Fin n × Fin n) _ ↦ (Fin.natAdd 1 q.1, Fin.natAdd 1 q.2))
      ?_ ?_ ?_ ?_).symm
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [Fin.lt_def] at hq ⊢; simp only [Fin.natAdd]; omega
      · intro h; have hv := congrArg Fin.val h; simp [Fin.natAdd] at hv
    · intro q₁ _ q₂ _ h
      have hv1 := congrArg (fun x ↦ x.1.val) h
      have hv2 := congrArg (fun x ↦ x.2.val) h
      simp only [Fin.natAdd] at hv1 hv2
      ext <;> omega
    · intro idx hidx
      simp only [Finset.mem_filter] at hidx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      obtain ⟨hlt, hidx1⟩ := hidx
      have hidx1_pos : 0 < idx.1.val := Nat.pos_of_ne_zero (fun h ↦ hidx1 (Fin.ext h))
      have hidx2_pos : 0 < idx.2.val := lt_trans hidx1_pos (Fin.lt_def.mp hlt)
      refine ⟨(⟨idx.1.val - 1, by omega⟩, ⟨idx.2.val - 1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hlt ⊢
        omega
      · ext <;> dsimp [Fin.natAdd] <;> omega
    · intro q _
      simp only [minkowskiSign_natAdd, one_mul]
  rw [hboost, hrot]
  ring

/-- The Franchi–Le Jan infinitesimal generator `ℒ F = H_0 F + (σ² / 2) ∑_{i=1}^n V_i² F` on
`SO⁺(M)` with diffusion strength `σ : ℝ`. -/
def frameDiffusionGenerator
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (σ : ℝ)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ)
    (p : Σ x : M, AmbientFrameMap n I M x) : ℝ :=
  basicAmbientDeriv g (Pi.single 0 1) F p +
    (σ ^ 2 / 2) * ∑ i : Fin n, boostSqDeriv g i F p

/-- The Fokker–Planck equation `(H_0 - (σ² / 2) ∑_{i=1}^n V_i²) F = 0` (`\label{fp_om1}`) on
the restricted Lorentz orthonormal frame bundle `SO⁺(M)`. -/
def SatisfiesFrameFokkerPlanck (σ : ℝ)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ) : Prop :=
  ∀ u : RestrictedFrameBundle hg τ_or o,
    basicAmbientDeriv g (Pi.single 0 1) F (toAmbientFrame u) -
      (σ ^ 2 / 2) * ∑ i : Fin n, boostSqDeriv g i F (toAmbientFrame u) = 0

theorem satisfiesFrameFokkerPlanck_def (σ : ℝ)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ) :
    SatisfiesFrameFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) σ F ↔
      ∀ u : RestrictedFrameBundle hg τ_or o,
        basicAmbientDeriv g (Pi.single 0 1) F (toAmbientFrame u) -
          (σ ^ 2 / 2) * ∑ i : Fin n, boostSqDeriv g i F (toAmbientFrame u) = 0 :=
  Iff.rfl

@[simp]
theorem satisfiesFrameFokkerPlanck_iff (σ : ℝ)
    (F : (Σ x : M, AmbientFrameMap n I M x) → ℝ) :
    SatisfiesFrameFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) σ F ↔
      ∀ u : RestrictedFrameBundle hg τ_or o,
        basicAmbientDeriv g (Pi.single 0 1) F (toAmbientFrame u) =
          (σ ^ 2 / 2) * ∑ i : Fin n, boostSqDeriv g i F (toAmbientFrame u) := by
  simp only [SatisfiesFrameFokkerPlanck, sub_eq_zero]

end FrameDifferentialOperators

end Papers.arxiv_2403_12270
