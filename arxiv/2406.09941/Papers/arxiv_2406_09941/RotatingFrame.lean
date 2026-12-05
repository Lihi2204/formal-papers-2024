module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2406_09941.CyclotronRotation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Magnetized Vlasov PDEs and Rotating Velocity Frame (`arXiv:2406.09941`)

Formalizes the species Vlasov PDE, normalized magnetized Vlasov PDE, adiabatic-electron
quasineutral coupling, moving-mesh gradient and time-derivative chain rules, and exact equivalence
between the physical-frame and rotating-frame Vlasov equations.

## Main declarations

- `IsSpeciesVlasovOn`, `IsMagnetizedVlasovOn`, `particleDensity`, `quasiNeutralElectricField`,
  `IsQuasiNeutralVlasovOn`, `IsRotationalVlasovOn`, `IsRotatingFrameVlasovOn`.
- `gradient_movingGrid_eq_adjoint`, `gradient_movingGrid_eq_sum`, `deriv_movingGrid_eq`,
  `deriv_movingGrid_eq_sum`, `rotationalVlasov_movingGrid_cancel`,
  `cyclotronRotEquiv_movingGrid_pde_coords`.
- `toRotatingVelDist`, `fromRotatingVelDist`, `toRotatingDist`, `fromRotatingDist`,
  `isRotationalVlasovOn_zAxis_iff`, `isSpeciesVlasovOn_zAxis_iff_isRotatingFrameVlasovOn`,
  `isMagnetizedVlasovOn_zAxis_iff_isRotatingFrameVlasovOn`, `particleDensity_toRotatingDist`,
  `isQuasiNeutralVlasovOn_zAxis_iff`, `maxwellianDist`, `isQuasiNeutralVlasovOn_maxwellianDist`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 1 and Section 2.1,
  `\label{num:equ:VlasovEquation}`, `\label{num:equ:QuasiNeutralWithAdiabaticElectrons}`,
  `\label{num:equ:VlasovEquationRotationPart}`, `\label{num:equ:MappingMovingMeshToCompDomain}`,
  `\label{num:equ:GradientMovingGrid}`, `\label{num:equ:TimeDerivativeMovingGrid}`,
  `\label{num:equ:VlasovEquationRotationPartCompDomain}`,
  `\label{num:equ:VlasovEquationRotatingFrame}` (lines 182–387).

-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_09941

private noncomputable def euclidCoord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i


/-! ### 3. Magnetized Vlasov PDEs, moving-mesh chain rules, and rotating-frame equivalence -/

private lemma hasDerivAt_comp2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E × ℝ → ℝ} {γ : ℝ → E} {T : ℝ → ℝ} {du : E} {dt s : ℝ}
    (hG : DifferentiableAt ℝ G (γ s, T s)) (hγ : HasDerivAt γ du s) (hT : HasDerivAt T dt s) :
    HasDerivAt (fun r ↦ G (γ r, T r))
      (fderiv ℝ (fun w ↦ G (w, T s)) (γ s) du + dt * deriv (fun r ↦ G (γ s, r)) (T s)) s := by
  have hcomp := hG.hasFDerivAt.comp_hasDerivAt s (hγ.prodMk hT)
  have hu_hd := hG.hasFDerivAt.comp (γ s) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (γ s) (T s))
  have ht_hd := hG.hasFDerivAt.comp_hasDerivAt (T s)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (γ s) (T s)).hasDerivAt
  have hu : fderiv ℝ (fun w ↦ G (w, T s)) (γ s) =
      fderiv ℝ G (γ s, T s) ∘SL ContinuousLinearMap.inl ℝ E ℝ := hu_hd.fderiv
  have ht : deriv (fun r ↦ G (γ s, r)) (T s) =
      fderiv ℝ G (γ s, T s) (ContinuousLinearMap.inr ℝ E ℝ 1) := ht_hd.deriv
  refine hcomp.congr_deriv ?_
  have hsplit : (du, dt) = (du, (0 : ℝ)) + dt • ((0 : E), (1 : ℝ)) := by ext <;> simp
  rw [hu, ht, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, hsplit, map_add, map_smul, smul_eq_mul]

private lemma hasDerivAt_comp3 {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H : E₁ × E₂ × ℝ → ℝ} {X : ℝ → E₁} {V : ℝ → E₂} {T : ℝ → ℝ} {dx : E₁} {dv : E₂} {dt s : ℝ}
    (hH : DifferentiableAt ℝ H (X s, V s, T s))
    (hX : HasDerivAt X dx s) (hV : HasDerivAt V dv s) (hT : HasDerivAt T dt s) :
    HasDerivAt (fun r ↦ H (X r, V r, T r))
      (fderiv ℝ (fun y ↦ H (y, V s, T s)) (X s) dx +
        fderiv ℝ (fun w ↦ H (X s, w, T s)) (V s) dv +
        dt * deriv (fun r ↦ H (X s, V s, r)) (T s)) s := by
  have hcomp := hH.hasFDerivAt.comp_hasDerivAt s (hX.prodMk (hV.prodMk hT))
  have hx_hd := hH.hasFDerivAt.comp (X s) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (X s) (V s, T s))
  have hvt := hH.hasFDerivAt.comp (V s, T s) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (X s) (V s, T s))
  have hv_hd := hvt.comp (V s) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (V s) (T s))
  have ht_hd := hvt.comp_hasDerivAt (T s)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (V s) (T s)).hasDerivAt
  have hx : fderiv ℝ (fun y ↦ H (y, V s, T s)) (X s) =
      fderiv ℝ H (X s, V s, T s) ∘SL ContinuousLinearMap.inl ℝ E₁ (E₂ × ℝ) := hx_hd.fderiv
  have hv : fderiv ℝ (fun w ↦ H (X s, w, T s)) (V s) =
      (fderiv ℝ H (X s, V s, T s) ∘SL ContinuousLinearMap.inr ℝ E₁ (E₂ × ℝ)).comp
        (ContinuousLinearMap.inl ℝ E₂ ℝ) := hv_hd.fderiv
  have ht : deriv (fun r ↦ H (X s, V s, r)) (T s) =
      (fderiv ℝ H (X s, V s, T s) ∘SL ContinuousLinearMap.inr ℝ E₁ (E₂ × ℝ)) (0, 1) := ht_hd.deriv
  refine hcomp.congr_deriv ?_
  have hsplit : (dx, dv, dt) =
      (dx, (0 : E₂), (0 : ℝ)) + ((0 : E₁), dv, (0 : ℝ)) + dt • ((0 : E₁), (0 : E₂), (1 : ℝ)) := by
    ext <;> simp
  rw [hx, hv, ht, hsplit, map_add, map_add, map_smul, smul_eq_mul]; rfl

/-- Classical solution predicate for the species Vlasov equation with charge-to-mass ratio `qm`
and electromagnetic fields `E` and `B` on `I`, guarded by ambient joint differentiability. -/
def IsSpeciesVlasovOn (qm : ℝ)
    (E B : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  ∀ x v, ∀ t ∈ I, DifferentiableAt ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        f xvt.1 xvt.2.1 xvt.2.2) (x, v, t) ∧
    deriv (f x v) t + fderiv ℝ (fun y ↦ f y v t) x v +
      fderiv ℝ (fun w ↦ f x w t) v (qm • (E x t + euclidCross v (B x t))) = 0
theorem isSpeciesVlasovOn_def (qm : ℝ)
    (E B : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsSpeciesVlasovOn qm E B I f ↔ ∀ x v, ∀ t ∈ I, DifferentiableAt ℝ
        (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          f xvt.1 xvt.2.1 xvt.2.2) (x, v, t) ∧
      deriv (f x v) t + fderiv ℝ (fun y ↦ f y v t) x v +
        fderiv ℝ (fun w ↦ f x w t) v (qm • (E x t + euclidCross v (B x t))) = 0 := Iff.rfl
/-- Gradient and Euclidean inner-product reformulation of `IsSpeciesVlasovOn`. -/
theorem isSpeciesVlasovOn_iff_gradient (qm : ℝ)
    (E B : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsSpeciesVlasovOn qm E B I f ↔ ∀ x v, ∀ t ∈ I, DifferentiableAt ℝ
        (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          f xvt.1 xvt.2.1 xvt.2.2) (x, v, t) ∧
      deriv (f x v) t + ⟪v, gradient (fun y ↦ f y v t) x⟫_ℝ +
        ⟪qm • (E x t + euclidCross v (B x t)), gradient (fun w ↦ f x w t) v⟫_ℝ = 0 := by
  simp [IsSpeciesVlasovOn]

/-- Normalized magnetized Vlasov equation (`q = m = 1`) in a constant magnetic field `B₀`. -/
def IsMagnetizedVlasovOn (B₀ : EuclideanSpace ℝ (Fin 3))
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  IsSpeciesVlasovOn 1 E (fun _ _ ↦ B₀) I f
@[simp, grind =] theorem isMagnetizedVlasovOn_iff (B₀ : EuclideanSpace ℝ (Fin 3))
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsMagnetizedVlasovOn B₀ E I f ↔ IsSpeciesVlasovOn 1 E (fun _ _ ↦ B₀) I f := Iff.rfl

/-- Velocity-space Lebesgue moment `n(x, t) = ∫ v, f(x, v, t)` defining the particle density. -/
noncomputable def particleDensity
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ := ∫ v, f x v t
theorem particleDensity_def (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : particleDensity f x t = ∫ v, f x v t := rfl

/-- Electrostatic field `E(x, t) = -∇_x φ(x, t)` associated with a scalar potential `φ`. -/
noncomputable def quasiNeutralElectricField (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  -gradient (fun y ↦ φ y t) x
theorem quasiNeutralElectricField_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    quasiNeutralElectricField φ x t = -gradient (fun y ↦ φ y t) x := rfl

/-- Coupled normalized magnetized Vlasov equation with adiabatic-electron quasineutrality
`φ = n = ∫ f dv` and `E = -∇_x φ`, guarded by velocity integrability and density
differentiability. -/
def IsQuasiNeutralVlasovOn (B₀ : EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  (∀ x, ∀ t ∈ I, Integrable (fun v ↦ f x v t) ∧
    DifferentiableAt ℝ (fun y ↦ particleDensity f y t) x) ∧
  IsMagnetizedVlasovOn B₀ (quasiNeutralElectricField (particleDensity f)) I f
theorem isQuasiNeutralVlasovOn_def (B₀ : EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsQuasiNeutralVlasovOn B₀ I f ↔
      (∀ x, ∀ t ∈ I, Integrable (fun v ↦ f x v t) ∧
        DifferentiableAt ℝ (fun y ↦ particleDensity f y t) x) ∧
      IsMagnetizedVlasovOn B₀ (quasiNeutralElectricField (particleDensity f)) I f := Iff.rfl

/-- Rotational velocity-space Vlasov sub-equation `∂_t f(v, t) + (v × ω_c) · ∇_v f(v, t) = 0`,
guarded by ambient joint differentiability of `Function.uncurry f`. -/
def IsRotationalVlasovOn (ωVec : EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  ∀ v, ∀ t ∈ I, DifferentiableAt ℝ (Function.uncurry f) (v, t) ∧
    deriv (f v) t + fderiv ℝ (fun w ↦ f w t) v (euclidCross v ωVec) = 0
theorem isRotationalVlasovOn_def (ωVec : EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsRotationalVlasovOn ωVec I f ↔ ∀ v, ∀ t ∈ I, DifferentiableAt ℝ (Function.uncurry f) (v, t) ∧
      deriv (f v) t + fderiv ℝ (fun w ↦ f w t) v (euclidCross v ωVec) = 0 := Iff.rfl
/-- Gradient and Euclidean inner-product reformulation of `IsRotationalVlasovOn`. -/
theorem isRotationalVlasovOn_iff_gradient (ωVec : EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsRotationalVlasovOn ωVec I f ↔ ∀ v, ∀ t ∈ I, DifferentiableAt ℝ (Function.uncurry f) (v, t) ∧
      deriv (f v) t + ⟪euclidCross v ωVec, gradient (fun w ↦ f w t) v⟫_ℝ = 0 := by
  simp [IsRotationalVlasovOn]

/-- Vlasov equation in the rotating velocity frame with angular frequency `ω` on `I`, guarded by
ambient joint differentiability of `fRot` at `(x, vTilde, t)`. -/
def IsRotatingFrameVlasovOn (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  ∀ x vTilde, ∀ t ∈ I, DifferentiableAt ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        fRot xvt.1 xvt.2.1 xvt.2.2) (x, vTilde, t) ∧
    deriv (fRot x vTilde) t +
      fderiv ℝ (fun y ↦ fRot y vTilde t) x ((cyclotronRotEquiv ω t).symm vTilde) +
      fderiv ℝ (fun w ↦ fRot x w t) vTilde (cyclotronRotEquiv ω t (qm • E x t)) = 0
theorem isRotatingFrameVlasovOn_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsRotatingFrameVlasovOn qm ω E I fRot ↔ ∀ x vTilde, ∀ t ∈ I, DifferentiableAt ℝ
        (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          fRot xvt.1 xvt.2.1 xvt.2.2) (x, vTilde, t) ∧
      deriv (fRot x vTilde) t +
        fderiv ℝ (fun y ↦ fRot y vTilde t) x ((cyclotronRotEquiv ω t).symm vTilde) +
        fderiv ℝ (fun w ↦ fRot x w t) vTilde (cyclotronRotEquiv ω t (qm • E x t)) = 0 := Iff.rfl
/-- Gradient and Euclidean inner-product reformulation of `IsRotatingFrameVlasovOn`. -/
theorem isRotatingFrameVlasovOn_iff_gradient (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsRotatingFrameVlasovOn qm ω E I fRot ↔ ∀ x vTilde, ∀ t ∈ I, DifferentiableAt ℝ
        (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          fRot xvt.1 xvt.2.1 xvt.2.2) (x, vTilde, t) ∧
      deriv (fRot x vTilde) t +
        ⟪(cyclotronRotEquiv ω t).symm vTilde, gradient (fun y ↦ fRot y vTilde t) x⟫_ℝ +
        ⟪cyclotronRotEquiv ω t (qm • E x t), gradient (fun w ↦ fRot x w t) vTilde⟫_ℝ = 0 := by
  simp [IsRotatingFrameVlasovOn]

/-- Moving-grid velocity gradient chain rule in adjoint Jacobian form:
`∇_v (fComp(vTilde(v, t), t)) = (∂vTilde/∂v)† ∇_{vTilde} fComp`. -/
theorem gradient_movingGrid_eq_adjoint
    (vTildeMap : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (fComp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hv : DifferentiableAt ℝ (fun w ↦ vTildeMap w t) v)
    (hf : DifferentiableAt ℝ (fun z ↦ fComp z t) (vTildeMap v t)) :
    gradient (fun w ↦ fComp (vTildeMap w t) t) v =
      (ContinuousLinearMap.adjoint (fderiv ℝ (fun w ↦ vTildeMap w t) v))
        (gradient (fun z ↦ fComp z t) (vTildeMap v t)) := by
  apply ext_inner_right ℝ; intro u
  have hcomp := hf.hasFDerivAt.comp v hv.hasFDerivAt
  rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L u) hcomp.fderiv

/-- Moving-grid velocity gradient chain rule in Cartesian coordinate sum form. -/
theorem gradient_movingGrid_eq_sum
    (vTildeMap : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (fComp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hv : DifferentiableAt ℝ (fun w ↦ vTildeMap w t) v)
    (hf : DifferentiableAt ℝ (fun z ↦ fComp z t) (vTildeMap v t)) :
    gradient (fun w ↦ fComp (vTildeMap w t) t) v =
      ∑ i : Fin 3, gradient (fun z ↦ fComp z t) (vTildeMap v t) i •
        gradient (fun w ↦ vTildeMap w t i) v := by
  rw [gradient_movingGrid_eq_adjoint vTildeMap fComp v t hv hf]
  apply ext_inner_right ℝ; intro u
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_hd : HasFDerivAt (fun w ↦ vTildeMap w t i)
      ((euclidCoord i).comp (fderiv ℝ (fun w ↦ vTildeMap w t) v)) v :=
    (euclidCoord i).hasFDerivAt.comp v hv.hasFDerivAt
  rw [real_inner_smul_left, inner_gradient_left, hi_hd.fderiv]
  simp [euclidCoord, PiLp.proj_apply, mul_comm]

/-- Moving-grid partial time derivative chain rule in inner-product form. -/
theorem deriv_movingGrid_eq
    (vTildeMap : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (fComp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hv : DifferentiableAt ℝ (vTildeMap v) t)
    (hf : DifferentiableAt ℝ (Function.uncurry fComp) (vTildeMap v t, t)) :
    deriv (fun s ↦ fComp (vTildeMap v s) s) t =
      deriv (fComp (vTildeMap v t)) t +
        ⟪gradient (fun z ↦ fComp z t) (vTildeMap v t), deriv (vTildeMap v) t⟫_ℝ := by
  have hd := hasDerivAt_comp2 (G := Function.uncurry fComp) (γ := vTildeMap v) (T := id)
    hf hv.hasDerivAt (hasDerivAt_id t)
  change HasDerivAt (fun r ↦ fComp (vTildeMap v r) r)
    (fderiv ℝ (fun w ↦ fComp w t) (vTildeMap v t) (deriv (vTildeMap v) t) +
      1 * deriv (fComp (vTildeMap v t)) t) t at hd
  rw [hd.deriv, inner_gradient_left]; ring

/-- Moving-grid partial time derivative chain rule in Cartesian coordinate sum form. -/
theorem deriv_movingGrid_eq_sum
    (vTildeMap : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (fComp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hv : DifferentiableAt ℝ (vTildeMap v) t)
    (hf : DifferentiableAt ℝ (Function.uncurry fComp) (vTildeMap v t, t)) :
    deriv (fun s ↦ fComp (vTildeMap v s) s) t =
      deriv (fComp (vTildeMap v t)) t +
        ∑ i : Fin 3, gradient (fun z ↦ fComp z t) (vTildeMap v t) i *
          deriv (fun s ↦ vTildeMap v s i) t := by
  rw [deriv_movingGrid_eq vTildeMap fComp v t hv hf, PiLp.inner_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_hd : HasDerivAt (fun s ↦ vTildeMap v s i) (deriv (vTildeMap v) t i) t :=
    (euclidCoord i).hasFDerivAt.comp_hasDerivAt t hv.hasDerivAt
  rw [hi_hd.deriv]; simp [mul_comm]

/-- Transformed rotational Vlasov operator on a general moving velocity grid `vTildeMap`. -/
theorem rotationalVlasov_movingGrid_eq (ωVec : EuclideanSpace ℝ (Fin 3))
    (vTildeMap : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (fComp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hv_space : DifferentiableAt ℝ (fun w ↦ vTildeMap w t) v)
    (hv_time : DifferentiableAt ℝ (vTildeMap v) t)
    (hf : DifferentiableAt ℝ (Function.uncurry fComp) (vTildeMap v t, t)) :
    deriv (fun s ↦ fComp (vTildeMap v s) s) t +
        fderiv ℝ (fun w ↦ fComp (vTildeMap w t) t) v (euclidCross v ωVec) =
      deriv (fComp (vTildeMap v t)) t +
        ⟪deriv (vTildeMap v) t, gradient (fun z ↦ fComp z t) (vTildeMap v t)⟫_ℝ +
        ⟪fderiv ℝ (fun w ↦ vTildeMap w t) v (euclidCross v ωVec),
          gradient (fun z ↦ fComp z t) (vTildeMap v t)⟫_ℝ := by
  have hf_hd := hf.hasFDerivAt.comp (vTildeMap v t)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (vTildeMap v t) t)
  have hf_space : DifferentiableAt ℝ (fun z ↦ fComp z t) (vTildeMap v t) := hf_hd.differentiableAt
  rw [deriv_movingGrid_eq vTildeMap fComp v t hv_time hf,
    ← inner_gradient_left (f := fun w ↦ fComp (vTildeMap w t) t),
    gradient_movingGrid_eq_adjoint vTildeMap fComp v t hv_space hf_space,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm (gradient _ _),
    real_inner_comm (gradient _ _) (fderiv ℝ (fun w ↦ vTildeMap w t) v (euclidCross v ωVec))]

/-- General moving-grid cancellation theorem: when `∂_t vTilde = -(∂vTilde/∂v)(v × ω_c)`,
the rotational Vlasov operator reduces identically to `∂_τ fComp(vTilde, t)`. -/
theorem rotationalVlasov_movingGrid_cancel (ωVec : EuclideanSpace ℝ (Fin 3))
    (vTildeMap : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (fComp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hv_space : DifferentiableAt ℝ (fun w ↦ vTildeMap w t) v)
    (hv_time : DifferentiableAt ℝ (vTildeMap v) t)
    (hf : DifferentiableAt ℝ (Function.uncurry fComp) (vTildeMap v t, t))
    (hcancel : deriv (vTildeMap v) t = -fderiv ℝ (fun w ↦ vTildeMap w t) v (euclidCross v ωVec)) :
    deriv (fun s ↦ fComp (vTildeMap v s) s) t +
        fderiv ℝ (fun w ↦ fComp (vTildeMap w t) t) v (euclidCross v ωVec) =
      deriv (fComp (vTildeMap v t)) t := by
  rw [rotationalVlasov_movingGrid_eq ωVec vTildeMap fComp v t hv_space hv_time hf,
    hcancel, inner_neg_left]; ring

/-- Verification that `v ↦ cyclotronRotEquiv ω t v` satisfies both the vector moving-grid
cancellation identity and the explicit three-component moving-grid PDE system for `ω_c = ω e_z`. -/
theorem cyclotronRotEquiv_movingGrid_pde_coords (ω t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    deriv (fun s ↦ cyclotronRotEquiv ω s v) t =
      -fderiv ℝ (fun w ↦ cyclotronRotEquiv ω t w) v (euclidCross v (zAxisVec ω)) ∧
    ∀ i : Fin 3, deriv (fun s ↦ cyclotronRotEquiv ω s v i) t =
      -(fderiv ℝ (fun w ↦ cyclotronRotEquiv ω t w i) v (euclidVec3 1 0 0)) * ω * v 1 +
        (fderiv ℝ (fun w ↦ cyclotronRotEquiv ω t w i) v (euclidVec3 0 1 0)) * ω * v 0 := by
  have hlin_hd : HasFDerivAt (fun w ↦ cyclotronRotEquiv ω t w)
      (cyclotronRotEquiv ω t).toLinearIsometry.toContinuousLinearMap v :=
    (cyclotronRotEquiv ω t).toLinearIsometry.toContinuousLinearMap.hasFDerivAt
  refine ⟨by rw [(hasDerivAt_cyclotronRotEquiv ω t v).deriv, hlin_hd.fderiv]; rfl, fun i ↦ ?_⟩
  have hdi_hd : HasDerivAt (fun s ↦ cyclotronRotEquiv ω s v i)
      ((-cyclotronRotEquiv ω t (euclidCross v (zAxisVec ω))) i) t :=
    (euclidCoord i).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_cyclotronRotEquiv ω t v)
  have hfi_hd : HasFDerivAt (fun w ↦ cyclotronRotEquiv ω t w i)
      ((euclidCoord i).comp (cyclotronRotEquiv ω t).toLinearIsometry.toContinuousLinearMap) v :=
    (euclidCoord i).hasFDerivAt.comp v hlin_hd
  rw [hdi_hd.deriv, hfi_hd.fderiv]
  fin_cases i <;> simp [euclidCoord, PiLp.proj_apply] <;> ring

/-- Map a physical velocity distribution `f(v, t)` to `fRot(vTilde, t) = f(D_ω(t)⁻¹ vTilde, t)`. -/
noncomputable def toRotatingVelDist (ω : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (vTilde : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  f ((cyclotronRotEquiv ω t).symm vTilde) t
theorem toRotatingVelDist_def (ω : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (vTilde : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    toRotatingVelDist ω f vTilde t = f ((cyclotronRotEquiv ω t).symm vTilde) t := rfl
/-- Map a rotating velocity distribution `fRot(vTilde, t)` back to `f(v, t) = fRot(D_ω(t) v, t)`. -/
noncomputable def fromRotatingVelDist (ω : ℝ) (fRot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  fRot (cyclotronRotEquiv ω t v) t
theorem fromRotatingVelDist_def (ω : ℝ) (fRot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    fromRotatingVelDist ω fRot v t = fRot (cyclotronRotEquiv ω t v) t := rfl
@[simp, grind =] theorem fromRotatingVelDist_toRotatingVelDist (ω : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    fromRotatingVelDist ω (toRotatingVelDist ω f) = f := by
  ext v t; simp [fromRotatingVelDist_def, toRotatingVelDist_def]
@[simp, grind =] theorem toRotatingVelDist_fromRotatingVelDist (ω : ℝ)
    (fRot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    toRotatingVelDist ω (fromRotatingVelDist ω fRot) = fRot := by
  ext vTilde t; simp [fromRotatingVelDist_def, toRotatingVelDist_def]

/-- Map a phase-space distribution `f(x, v, t)` to
`fRot(x, vTilde, t) = f(x, D_ω(t)⁻¹ vTilde, t)`. -/
noncomputable def toRotatingDist (ω : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x vTilde : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  f x ((cyclotronRotEquiv ω t).symm vTilde) t
theorem toRotatingDist_def (ω : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x vTilde : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    toRotatingDist ω f x vTilde t = f x ((cyclotronRotEquiv ω t).symm vTilde) t := rfl
/-- Map a rotating phase-space distribution `fRot(x, vTilde, t)` back to `fRot(x, D_ω(t) v, t)`. -/
noncomputable def fromRotatingDist (ω : ℝ)
    (fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  fRot x (cyclotronRotEquiv ω t v) t
theorem fromRotatingDist_def (ω : ℝ)
    (fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    fromRotatingDist ω fRot x v t = fRot x (cyclotronRotEquiv ω t v) t := rfl
@[simp, grind =] theorem fromRotatingDist_toRotatingDist (ω : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    fromRotatingDist ω (toRotatingDist ω f) = f := by
  ext x v t; simp [fromRotatingDist_def, toRotatingDist_def]
@[simp, grind =] theorem toRotatingDist_fromRotatingDist (ω : ℝ)
    (fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    toRotatingDist ω (fromRotatingDist ω fRot) = fRot := by
  ext x vTilde t; simp [fromRotatingDist_def, toRotatingDist_def]

private lemma differentiable_velFrameMap (ω : ℝ) : Differentiable ℝ
    (fun vt : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (cyclotronRotEquiv ω vt.2 vt.1, vt.2)) :=
  (((contDiff_cyclotronRotEquiv (n := 1) ω).comp
    (contDiff_snd.prodMk contDiff_fst)).differentiable one_ne_zero).prodMk differentiable_snd

private lemma differentiable_phaseFrameMap (ω : ℝ) : Differentiable ℝ
    (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (xvt.1, cyclotronRotEquiv ω xvt.2.2 xvt.2.1, xvt.2.2)) :=
  differentiable_fst.prodMk ((((contDiff_cyclotronRotEquiv (n := 1) ω).comp
    ((contDiff_snd.comp contDiff_snd).prodMk
      (contDiff_fst.comp contDiff_snd))).differentiable one_ne_zero).prodMk
    (differentiable_snd.comp differentiable_snd))

/-- In the rotating velocity frame, the axial rotational Vlasov sub-equation reduces identically
to `∂_τ (toRotatingVelDist ω f vTilde) t = 0`. -/
theorem isRotationalVlasovOn_zAxis_iff (ω : ℝ) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsRotationalVlasovOn (zAxisVec ω) I f ↔ ∀ vTilde, ∀ t ∈ I,
      DifferentiableAt ℝ (Function.uncurry (toRotatingVelDist ω f)) (vTilde, t) ∧
      deriv (toRotatingVelDist ω f vTilde) t = 0 := by
  refine ⟨fun hf vTilde t ht ↦ ?_, fun hfRot v t ht ↦ ?_⟩
  · let v := (cyclotronRotEquiv ω t).symm vTilde; obtain ⟨hdiff, hpde⟩ := hf v t ht
    have hdiffRot : DifferentiableAt ℝ (Function.uncurry (toRotatingVelDist ω f)) (vTilde, t) := by
      have hcomp : Function.uncurry (toRotatingVelDist ω f) = (Function.uncurry f) ∘
          (fun ut : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            (cyclotronRotEquiv (-ω) ut.2 ut.1, ut.2)) := by
        funext ut; simp [Function.uncurry, toRotatingVelDist_def, cyclotronRotEquiv_symm,
          cyclotronRotEquiv_neg_freq]
      have hpt : (cyclotronRotEquiv (-ω) t vTilde, t) = (v, t) := by
        simp [v, cyclotronRotEquiv_symm, cyclotronRotEquiv_neg_freq]
      rw [hcomp]; exact (hpt ▸ hdiff).comp (vTilde, t) (differentiable_velFrameMap (-ω) (vTilde, t))
    refine ⟨hdiffRot, ?_⟩
    have hd := hasDerivAt_comp2 (G := Function.uncurry f)
      (γ := fun s ↦ (cyclotronRotEquiv ω s).symm vTilde) (T := id)
      hdiff (hasDerivAt_cyclotronRotEquiv_symm ω t vTilde) (hasDerivAt_id t)
    change HasDerivAt (toRotatingVelDist ω f vTilde)
      (fderiv ℝ (fun w ↦ f w t) v (euclidCross v (zAxisVec ω)) + 1 * deriv (f v) t) t at hd
    linarith [hpde, hd.deriv]
  · let vTilde := cyclotronRotEquiv ω t v; obtain ⟨hdiffRot, hpdeRot⟩ := hfRot vTilde t ht
    have hdiff : DifferentiableAt ℝ (Function.uncurry f) (v, t) := by
      have hcomp : Function.uncurry f = (Function.uncurry (toRotatingVelDist ω f)) ∘
          (fun vt : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (cyclotronRotEquiv ω vt.2 vt.1, vt.2)) := by
        funext vt; simp [Function.uncurry, toRotatingVelDist_def]
      rw [hcomp]; exact hdiffRot.comp (v, t) (differentiable_velFrameMap ω (v, t))
    refine ⟨hdiff, ?_⟩
    have hmov := rotationalVlasov_movingGrid_cancel (zAxisVec ω)
      (fun w s ↦ cyclotronRotEquiv ω s w) (toRotatingVelDist ω f) v t
      (cyclotronRotEquiv ω t).toLinearIsometry.toContinuousLinearMap.differentiableAt
      (hasDerivAt_cyclotronRotEquiv ω t v).differentiableAt hdiffRot
      (cyclotronRotEquiv_movingGrid_pde_coords ω t v).1
    have hf_eq : f = fun w s ↦ toRotatingVelDist ω f (cyclotronRotEquiv ω s w) s := by
      nth_rw 1 [← fromRotatingVelDist_toRotatingVelDist ω f]; rfl
    have h1 : deriv (f v) t =
        deriv (fun s ↦ toRotatingVelDist ω f (cyclotronRotEquiv ω s v) s) t := by nth_rw 1 [hf_eq]
    have h2 : fderiv ℝ (fun w ↦ f w t) v =
        fderiv ℝ (fun w ↦ toRotatingVelDist ω f (cyclotronRotEquiv ω t w) t) v := by
      nth_rw 1 [hf_eq]
    rw [h1, h2]; exact hmov.trans hpdeRot

private lemma rotatingFrameVlasov_operator_eq (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hfRot : DifferentiableAt ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        fRot xvt.1 xvt.2.1 xvt.2.2) (x, cyclotronRotEquiv (qm * B₀) t v, t)) :
    let ω := qm * B₀; let vTilde := cyclotronRotEquiv ω t v; let f := fromRotatingDist ω fRot
    deriv (f x v) t + fderiv ℝ (fun y ↦ f y v t) x v +
        fderiv ℝ (fun w ↦ f x w t) v (qm • (E x t + euclidCross v (zAxisVec B₀))) =
      deriv (fRot x vTilde) t +
        fderiv ℝ (fun y ↦ fRot y vTilde t) x ((cyclotronRotEquiv ω t).symm vTilde) +
        fderiv ℝ (fun w ↦ fRot x w t) vTilde (cyclotronRotEquiv ω t (qm • E x t)) := by
  intro ω vTilde f
  have htime_hd := hasDerivAt_comp3 (H := fun xvt : EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3) × ℝ ↦ fRot xvt.1 xvt.2.1 xvt.2.2)
    (X := fun _ : ℝ ↦ x) (V := fun s ↦ cyclotronRotEquiv ω s v) (T := id)
    hfRot (hasDerivAt_const t x) (hasDerivAt_cyclotronRotEquiv ω t v) (hasDerivAt_id t)
  have htime : deriv (f x v) t = deriv (fRot x vTilde) t - fderiv ℝ (fun w ↦ fRot x w t) vTilde
      (cyclotronRotEquiv ω t (euclidCross v (zAxisVec ω))) := by
    change HasDerivAt (f x v) (fderiv ℝ (fun y ↦ fRot y vTilde t) x 0 +
      fderiv ℝ (fun w ↦ fRot x w t) vTilde (-cyclotronRotEquiv ω t (euclidCross v (zAxisVec ω))) +
      1 * deriv (fRot x vTilde) t) t at htime_hd
    rw [htime_hd.deriv, map_zero, map_neg, one_mul]; ring
  have hx : fderiv ℝ (fun y ↦ f y v t) x v =
      fderiv ℝ (fun y ↦ fRot y vTilde t) x ((cyclotronRotEquiv ω t).symm vTilde) := by
    simp [f, fromRotatingDist_def, vTilde]
  have hvt := hfRot.hasFDerivAt.comp (vTilde, t) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (vTilde, t))
  have hf_vel_hd := hvt.comp vTilde (hasFDerivAt_prodMk_left (𝕜 := ℝ) vTilde t)
  have hf_vel_diff : DifferentiableAt ℝ (fun u ↦ fRot x u t) vTilde := hf_vel_hd.differentiableAt
  have hvel_hd : HasFDerivAt (fun w ↦ f x w t) ((fderiv ℝ (fun u ↦ fRot x u t) vTilde).comp
      (cyclotronRotEquiv ω t).toLinearIsometry.toContinuousLinearMap) v := by
    change HasFDerivAt ((fun u ↦ fRot x u t) ∘ ⇑(cyclotronRotEquiv ω t)) _ v
    exact hf_vel_diff.hasFDerivAt.comp v
      (cyclotronRotEquiv ω t).toLinearIsometry.toContinuousLinearMap.hasFDerivAt
  have hforce : qm • (E x t + euclidCross v (zAxisVec B₀)) =
      qm • E x t + euclidCross v (zAxisVec ω) := by
    rw [smul_add, ← euclidCross_smul_right, zAxisVec_smul]
  have hvel : fderiv ℝ (fun w ↦ f x w t) v (qm • (E x t + euclidCross v (zAxisVec B₀))) =
      fderiv ℝ (fun u ↦ fRot x u t) vTilde (cyclotronRotEquiv ω t (qm • E x t)) +
        fderiv ℝ (fun u ↦ fRot x u t) vTilde
          (cyclotronRotEquiv ω t (euclidCross v (zAxisVec ω))) := by
    rw [hvel_hd.fderiv, hforce, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (fun u ↦ fRot x u t) vTilde
      (cyclotronRotEquiv ω t (qm • E x t + euclidCross v (zAxisVec ω))) = _
    rw [map_add, map_add]
  rw [htime, hx, hvel]; ring

/-- Exact equivalence between the physical species Vlasov equation in a constant axial magnetic
field `zAxisVec B₀` and `IsRotatingFrameVlasovOn` with cyclotron frequency `ω = qm * B₀`. -/
theorem isSpeciesVlasovOn_zAxis_iff_isRotatingFrameVlasovOn (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsSpeciesVlasovOn qm E (fun _ _ ↦ zAxisVec B₀) I f ↔
      IsRotatingFrameVlasovOn qm (qm * B₀) E I (toRotatingDist (qm * B₀) f) := by
  let ω := qm * B₀; refine ⟨fun hf x vTilde t ht ↦ ?_, fun hfRot x v t ht ↦ ?_⟩
  · let v := (cyclotronRotEquiv ω t).symm vTilde; obtain ⟨hdiff, hpde⟩ := hf x v t ht
    have hdiffRot : DifferentiableAt ℝ
        (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          toRotatingDist ω f xvt.1 xvt.2.1 xvt.2.2) (x, vTilde, t) := by
      have hcomp : (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          toRotatingDist ω f xvt.1 xvt.2.1 xvt.2.2) = (fun xvt : EuclideanSpace ℝ (Fin 3) ×
            EuclideanSpace ℝ (Fin 3) × ℝ ↦ f xvt.1 xvt.2.1 xvt.2.2) ∘
          (fun xvt ↦ (xvt.1, cyclotronRotEquiv (-ω) xvt.2.2 xvt.2.1, xvt.2.2)) := by
        funext xvt; simp [toRotatingDist_def, cyclotronRotEquiv_symm, cyclotronRotEquiv_neg_freq]
      have hpt : (x, cyclotronRotEquiv (-ω) t vTilde, t) = (x, v, t) := by
        simp [v, cyclotronRotEquiv_symm, cyclotronRotEquiv_neg_freq]
      rw [hcomp]
      exact (hpt ▸ hdiff).comp (x, vTilde, t) (differentiable_phaseFrameMap (-ω) (x, vTilde, t))
    refine ⟨hdiffRot, ?_⟩
    have hvT : cyclotronRotEquiv ω t v = vTilde := (cyclotronRotEquiv ω t).apply_symm_apply vTilde
    have hop := rotatingFrameVlasov_operator_eq qm B₀ E (toRotatingDist ω f) x v t
      (by simpa [ω, hvT] using hdiffRot)
    dsimp only at hop; rw [fromRotatingDist_toRotatingDist] at hop
    simpa only [ω, hvT] using hop.symm.trans hpde
  · let vTilde := cyclotronRotEquiv ω t v; obtain ⟨hdiffRot, hpdeRot⟩ := hfRot x vTilde t ht
    have hdiff : DifferentiableAt ℝ
        (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          f xvt.1 xvt.2.1 xvt.2.2) (x, v, t) := by
      have hcomp : (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          f xvt.1 xvt.2.1 xvt.2.2) = (fun xvt : EuclideanSpace ℝ (Fin 3) ×
            EuclideanSpace ℝ (Fin 3) × ℝ ↦ toRotatingDist ω f xvt.1 xvt.2.1 xvt.2.2) ∘
          (fun xvt ↦ (xvt.1, cyclotronRotEquiv ω xvt.2.2 xvt.2.1, xvt.2.2)) := by
        funext xvt; simp [toRotatingDist_def]
      rw [hcomp]; exact hdiffRot.comp (x, v, t) (differentiable_phaseFrameMap ω (x, v, t))
    refine ⟨hdiff, ?_⟩
    have hop := rotatingFrameVlasov_operator_eq qm B₀ E (toRotatingDist ω f) x v t hdiffRot
    dsimp only at hop; rw [fromRotatingDist_toRotatingDist] at hop
    exact hop.trans hpdeRot

/-- Inverse direction of `isSpeciesVlasovOn_zAxis_iff_isRotatingFrameVlasovOn` via
`fromRotatingDist`. -/
theorem isRotatingFrameVlasovOn_iff_isSpeciesVlasovOn_zAxis (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsRotatingFrameVlasovOn qm (qm * B₀) E I fRot ↔
      IsSpeciesVlasovOn qm E (fun _ _ ↦ zAxisVec B₀) I (fromRotatingDist (qm * B₀) fRot) := by
  rw [isSpeciesVlasovOn_zAxis_iff_isRotatingFrameVlasovOn, toRotatingDist_fromRotatingDist]

/-- Normalized (`qm = 1`) magnetized Vlasov equivalence with the rotating velocity frame. -/
theorem isMagnetizedVlasovOn_zAxis_iff_isRotatingFrameVlasovOn (B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsMagnetizedVlasovOn (zAxisVec B₀) E I f ↔
      IsRotatingFrameVlasovOn 1 B₀ E I (toRotatingDist B₀ f) := by
  simpa [IsMagnetizedVlasovOn, one_mul] using
    isSpeciesVlasovOn_zAxis_iff_isRotatingFrameVlasovOn 1 B₀ E I f

/-- Velocity integrability is preserved identically under `toRotatingDist`. -/
theorem integrable_toRotatingDist_iff (ω : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Integrable (fun vTilde ↦ toRotatingDist ω f x vTilde t) ↔ Integrable (fun v ↦ f x v t) :=
  (((cyclotronRotEquiv ω t).symm).measurePreserving).integrable_comp_emb
    (g := fun v ↦ f x v t) ((cyclotronRotEquiv ω t).symm).toMeasurableEquiv.measurableEmbedding

/-- Velocity-space particle density `∫ v, f(x, v, t)` is identically invariant under transforming
to the rotating velocity frame. -/
@[simp] theorem particleDensity_toRotatingDist (ω : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    particleDensity (toRotatingDist ω f) x t = particleDensity f x t :=
  (show MeasurePreserving ((cyclotronRotEquiv ω t).symm).toMeasurableEquiv volume volume from
    ((cyclotronRotEquiv ω t).symm).measurePreserving).integral_comp' (fun v ↦ f x v t)

@[simp] theorem particleDensity_fromRotatingDist (ω : ℝ)
    (fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    particleDensity (fromRotatingDist ω fRot) x t = particleDensity fRot x t := by
  simpa using (particleDensity_toRotatingDist ω (fromRotatingDist ω fRot) x t).symm

/-- Equivalence of the nonlinear coupled quasineutral magnetized Vlasov system with its
rotating-frame formulation. -/
theorem isQuasiNeutralVlasovOn_zAxis_iff (B₀ : ℝ) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsQuasiNeutralVlasovOn (zAxisVec B₀) I f ↔
      (∀ x, ∀ t ∈ I, Integrable (fun vTilde ↦ toRotatingDist B₀ f x vTilde t) ∧
        DifferentiableAt ℝ (fun y ↦ particleDensity (toRotatingDist B₀ f) y t) x) ∧
      IsRotatingFrameVlasovOn 1 B₀
        (quasiNeutralElectricField (particleDensity (toRotatingDist B₀ f))) I
        (toRotatingDist B₀ f) := by
  have hdens : particleDensity (toRotatingDist B₀ f) = particleDensity f := by
    ext x t; exact particleDensity_toRotatingDist B₀ f x t
  simp only [IsQuasiNeutralVlasovOn, integrable_toRotatingDist_iff, hdens,
    isMagnetizedVlasovOn_zAxis_iff_isRotatingFrameVlasovOn]

/-- Canonical three-dimensional Maxwellian equilibrium distribution `exp(-‖v‖²)`. -/
noncomputable def maxwellianDist : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
  fun _ v _ ↦ Real.exp (-‖v‖ ^ 2)
theorem maxwellianDist_def (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    maxwellianDist x v t = Real.exp (-‖v‖ ^ 2) := rfl

/-- Intended-domain non-vacuity benchmark: the 3D Maxwellian `maxwellianDist` is strictly
positive, velocity-integrable, and satisfies `IsQuasiNeutralVlasovOn B₀ univ maxwellianDist`. -/
theorem isQuasiNeutralVlasovOn_maxwellianDist (B₀ : EuclideanSpace ℝ (Fin 3)) :
    (∀ x v t, 0 < maxwellianDist x v t) ∧ IsQuasiNeutralVlasovOn B₀ univ maxwellianDist := by
  refine ⟨fun _ v _ ↦ Real.exp_pos _, ⟨fun x t _ ↦ ⟨?_, ?_⟩, ?_⟩⟩
  · have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    change Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (fun r : ℝ ↦ Real.exp (-r ^ 2)) ‖v‖) volume
    rw [integrable_fun_norm_addHaar volume (f := fun r : ℝ ↦ Real.exp (-r ^ 2)), hfin]
    refine (integrableOn_rpow_mul_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 2)).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioi
    rw [mem_Ioi] at hy; simp only [smul_eq_mul, Real.rpow_two, show (3 : ℕ) - 1 = 2 by rfl]
    norm_num
  · exact differentiableAt_const (∫ v : EuclideanSpace ℝ (Fin 3), Real.exp (-‖v‖ ^ 2))
  · rw [isMagnetizedVlasovOn_iff]; intro x v t _
    have hnsq (w : EuclideanSpace ℝ (Fin 3)) : -‖w‖ ^ 2 = -(w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp
    have hjoint : Differentiable ℝ (fun xvt : EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 3) × ℝ ↦ Real.exp (-‖xvt.2.1‖ ^ 2)) := by
      simp_rw [hnsq]
      have c (i : Fin 3) : Differentiable ℝ
          (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦ xvt.2.1 i) :=
        (euclidCoord i).differentiable.comp (differentiable_fst.comp differentiable_snd)
      exact Real.differentiable_exp.comp ((((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)).neg
    refine ⟨hjoint (x, v, t), ?_⟩
    have hE0 : quasiNeutralElectricField (particleDensity maxwellianDist) x t = 0 := by
      simp [quasiNeutralElectricField_def, particleDensity_def, maxwellianDist_def,
        gradient_fun_const]
    have hvel_quad : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ -‖w‖ ^ 2)
        (-((2 : ℝ) • innerSL ℝ v)) v :=
      (hasStrictFDerivAt_norm_sq v).hasFDerivAt.neg.congr_fderiv (by simp [two_smul])
    have hvel_hd : HasFDerivAt (fun w ↦ maxwellianDist x w t)
        (Real.exp (-‖v‖ ^ 2) • (-((2 : ℝ) • innerSL ℝ v))) v :=
      (Real.hasDerivAt_exp (-‖v‖ ^ 2)).comp_hasFDerivAt v hvel_quad
    have ht0 : deriv (maxwellianDist x v) t = 0 := deriv_const t (Real.exp (-‖v‖ ^ 2))
    have hx0 : fderiv ℝ (fun y ↦ maxwellianDist y v t) x = 0 :=
      (hasFDerivAt_const (Real.exp (-‖v‖ ^ 2)) x).fderiv
    rw [ht0, hx0, hE0, zero_add, one_smul, hvel_hd.fderiv]
    simp [smul_apply, neg_apply, inner_self_euclidCross]

end Papers.arxiv_2406_09941
