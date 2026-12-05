module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Shiozaki, "A discrete formulation for
   three-dimensional winding number", arXiv:2403.05291 (v3), https://arxiv.org/abs/2403.05291,
   DOI: https://doi.org/10.21468/SciPostPhysCore.9.2.026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cubic Lattice Geometry and Face/Box Stokes Theorems

Geometric foundations and Stokes theorems on axis-aligned rectangles and cubes in `ℝ³`, together
with the periodic `Lx × Ly × Lz` cubic lattice (`arXiv:2403.05291v3`, Section II, Fig. 1(a)–(b)):
1. Standard basis vectors on `ℝ × ℝ × ℝ`, rectangular boxes `boxSet3`, oriented face integrals
   (`faceIntegralYZ`, `faceIntegralZX`, `faceIntegralXY`), and cyclic boundary line integrals
   (`boundaryIntegralYZ`, `boundaryIntegralZX`, `boundaryIntegralXY`).
2. 2D face Stokes theorems (`faceIntegralYZ_extDeriv`, `faceIntegralZX_extDeriv`,
   `faceIntegralXY_extDeriv`) and 3D rectangular box Stokes theorem (`integral_cube_extDeriv`) from
   `TauCeti.integral_extDeriv_prod_Icc`.
3. Periodic `Lx × Ly × Lz` cubic lattice (`Lx, Ly, Lz ≥ 2`), oriented plaquettes, canonical edges,
   adjacent cube relations, and exact incidence bijection `plaquetteSideEquivEdgeIncidence`.
-/

public section

open MeasureTheory Set
open scoped Real

namespace Papers.arxiv_2403_05291

/-! ### 1. Basis Vectors, Axis-Aligned Boxes, and Oriented Face/Line Integrals on `ℝ³` -/

/-- First standard basis vector `(1, 0, 0)` of `ℝ × ℝ × ℝ`. -/
def stdBasis3X : ℝ × ℝ × ℝ := (1, 0, 0)
/-- Second standard basis vector `(0, 1, 0)` of `ℝ × ℝ × ℝ`. -/
def stdBasis3Y : ℝ × ℝ × ℝ := (0, 1, 0)
/-- Third standard basis vector `(0, 0, 1)` of `ℝ × ℝ × ℝ`. -/
def stdBasis3Z : ℝ × ℝ × ℝ := (0, 0, 1)

@[simp] theorem stdBasis3X_eq : stdBasis3X = (1, 0, 0) := by rfl
@[simp] theorem stdBasis3Y_eq : stdBasis3Y = (0, 1, 0) := by rfl
@[simp] theorem stdBasis3Z_eq : stdBasis3Z = (0, 0, 1) := by rfl

/-- Closed axis-aligned rectangular box `[a₁, b₁] × [a₂, b₂] × [a₃, b₃]` in `ℝ × ℝ × ℝ`. -/
def boxSet3 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc a₁ b₁ ×ˢ Icc a₂ b₂ ×ˢ Icc a₃ b₃

theorem boxSet3_def (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    boxSet3 a₁ b₁ a₂ b₂ a₃ b₃ = Icc a₁ b₁ ×ˢ Icc a₂ b₂ ×ˢ Icc a₃ b₃ := by rfl

@[simp] theorem mem_boxSet3 {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ boxSet3 a₁ b₁ a₂ b₂ a₃ b₃ ↔
      p.1 ∈ Icc a₁ b₁ ∧ p.2.1 ∈ Icc a₂ b₂ ∧ p.2.2 ∈ Icc a₃ b₃ := by rfl

/-- Oriented surface integral of a 2-form `β` over `{x} × [a₂, b₂] × [a₃, b₃]` with normal `+x`. -/
noncomputable def faceIntegralYZ (β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ))
    (x a₂ b₂ a₃ b₃ : ℝ) : ℂ :=
  ∫ q in Icc (a₂, a₃) (b₂, b₃), β (x, q.1, q.2) ![stdBasis3Y, stdBasis3Z]

theorem faceIntegralYZ_def (β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ))
    (x a₂ b₂ a₃ b₃ : ℝ) : faceIntegralYZ β x a₂ b₂ a₃ b₃ =
      ∫ q in Icc (a₂, a₃) (b₂, b₃), β (x, q.1, q.2) ![stdBasis3Y, stdBasis3Z] := by rfl

/-- Oriented surface integral of a 2-form `β` over `[a₁, b₁] × {y} × [a₃, b₃]` with normal `+y`. -/
noncomputable def faceIntegralZX (β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ))
    (y a₃ b₃ a₁ b₁ : ℝ) : ℂ :=
  ∫ q in Icc (a₃, a₁) (b₃, b₁), β (q.2, y, q.1) ![stdBasis3Z, stdBasis3X]

theorem faceIntegralZX_def (β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ))
    (y a₃ b₃ a₁ b₁ : ℝ) : faceIntegralZX β y a₃ b₃ a₁ b₁ =
      ∫ q in Icc (a₃, a₁) (b₃, b₁), β (q.2, y, q.1) ![stdBasis3Z, stdBasis3X] := by rfl

/-- Oriented surface integral of a 2-form `β` over `[a₁, b₁] × [a₂, b₂] × {z}` with normal `+z`. -/
noncomputable def faceIntegralXY (β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ))
    (z a₁ b₁ a₂ b₂ : ℝ) : ℂ :=
  ∫ q in Icc (a₁, a₂) (b₁, b₂), β (q.1, q.2, z) ![stdBasis3X, stdBasis3Y]

theorem faceIntegralXY_def (β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ))
    (z a₁ b₁ a₂ b₂ : ℝ) : faceIntegralXY β z a₁ b₁ a₂ b₂ =
      ∫ q in Icc (a₁, a₂) (b₁, b₂), β (q.1, q.2, z) ![stdBasis3X, stdBasis3Y] := by rfl

/-- Oriented line integral of a 1-form `α` along `(s, y, z)` for `s ∈ [a₁, b₁]`. -/
noncomputable def lineIntegralX (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ))
    (y z a₁ b₁ : ℝ) : ℂ :=
  ∫ s in a₁..b₁, α (s, y, z) (fun _ ↦ stdBasis3X)

theorem lineIntegralX_def (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ))
    (y z a₁ b₁ : ℝ) :
    lineIntegralX α y z a₁ b₁ = ∫ s in a₁..b₁, α (s, y, z) (fun _ ↦ stdBasis3X) := by rfl

/-- Oriented line integral of a 1-form `α` along `(x, t, z)` for `t ∈ [a₂, b₂]`. -/
noncomputable def lineIntegralY (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ))
    (x z a₂ b₂ : ℝ) : ℂ :=
  ∫ t in a₂..b₂, α (x, t, z) (fun _ ↦ stdBasis3Y)

theorem lineIntegralY_def (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ))
    (x z a₂ b₂ : ℝ) :
    lineIntegralY α x z a₂ b₂ = ∫ t in a₂..b₂, α (x, t, z) (fun _ ↦ stdBasis3Y) := by rfl

/-- Oriented line integral of a 1-form `α` along `(x, y, u)` for `u ∈ [a₃, b₃]`. -/
noncomputable def lineIntegralZ (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ))
    (x y a₃ b₃ : ℝ) : ℂ :=
  ∫ u in a₃..b₃, α (x, y, u) (fun _ ↦ stdBasis3Z)

theorem lineIntegralZ_def (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ))
    (x y a₃ b₃ : ℝ) :
    lineIntegralZ α x y a₃ b₃ = ∫ u in a₃..b₃, α (x, y, u) (fun _ ↦ stdBasis3Z) := by rfl

/-- Cyclic boundary line integral `v₀ → v₁ → v₂ → v₃ → v₀` around a `yz`-rectangle. -/
noncomputable def boundaryIntegralYZ (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ))
    (x a₂ b₂ a₃ b₃ : ℝ) : ℂ :=
  lineIntegralY α x a₃ a₂ b₂ + lineIntegralZ α x b₂ a₃ b₃ -
    lineIntegralY α x b₃ a₂ b₂ - lineIntegralZ α x a₂ a₃ b₃

theorem boundaryIntegralYZ_def (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ))
    (x a₂ b₂ a₃ b₃ : ℝ) : boundaryIntegralYZ α x a₂ b₂ a₃ b₃ =
      lineIntegralY α x a₃ a₂ b₂ + lineIntegralZ α x b₂ a₃ b₃ -
        lineIntegralY α x b₃ a₂ b₂ - lineIntegralZ α x a₂ a₃ b₃ := by rfl

/-- Cyclic boundary line integral `v₀ → v₁ → v₂ → v₃ → v₀` around a `zx`-rectangle. -/
noncomputable def boundaryIntegralZX (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ))
    (y a₃ b₃ a₁ b₁ : ℝ) : ℂ :=
  lineIntegralZ α a₁ y a₃ b₃ + lineIntegralX α y b₃ a₁ b₁ -
    lineIntegralZ α b₁ y a₃ b₃ - lineIntegralX α y a₃ a₁ b₁

theorem boundaryIntegralZX_def (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ))
    (y a₃ b₃ a₁ b₁ : ℝ) : boundaryIntegralZX α y a₃ b₃ a₁ b₁ =
      lineIntegralZ α a₁ y a₃ b₃ + lineIntegralX α y b₃ a₁ b₁ -
        lineIntegralZ α b₁ y a₃ b₃ - lineIntegralX α y a₃ a₁ b₁ := by rfl

/-- Cyclic boundary line integral `v₀ → v₁ → v₂ → v₃ → v₀` around an `xy`-rectangle. -/
noncomputable def boundaryIntegralXY (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ))
    (z a₁ b₁ a₂ b₂ : ℝ) : ℂ :=
  lineIntegralX α a₂ z a₁ b₁ + lineIntegralY α b₁ z a₂ b₂ -
    lineIntegralX α b₂ z a₁ b₁ - lineIntegralY α a₁ z a₂ b₂

theorem boundaryIntegralXY_def (α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ))
    (z a₁ b₁ a₂ b₂ : ℝ) : boundaryIntegralXY α z a₁ b₁ a₂ b₂ =
      lineIntegralX α a₂ z a₁ b₁ + lineIntegralY α b₁ z a₂ b₂ -
        lineIntegralX α b₂ z a₁ b₁ - lineIntegralY α a₁ z a₂ b₂ := by rfl

/-! ### 2. 2D Face Stokes and 3D Box Stokes Theorems from `TauCeti.integral_extDeriv_prod_Icc` -/

private theorem integral_extDeriv_affineFace
    {α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)}
    (φ : (ℝ × ℝ) → (ℝ × ℝ × ℝ)) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) {a b : ℝ × ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ' : ∀ q, fderiv ℝ φ q = L)
    (hab : a ≤ b) (hα : ∀ q ∈ Icc a b, ContDiffAt ℝ 1 α (φ q)) :
    (∫ q in Icc a b, extDeriv α (φ q) ![L (1, 0), L (0, 1)]) =
      (∫ s in a.1..b.1, α (φ (s, a.2)) (fun _ ↦ L (1, 0))) +
      (∫ t in a.2..b.2, α (φ (b.1, t)) (fun _ ↦ L (0, 1))) -
      (∫ s in a.1..b.1, α (φ (s, b.2)) (fun _ ↦ L (1, 0))) -
      (∫ t in a.2..b.2, α (φ (a.1, t)) (fun _ ↦ L (0, 1))) := by
  let C := ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℂ) (ι := Fin 1) L
  have hω : ∀ q ∈ Icc a b, ContDiffAt ℝ 1 (fun z ↦ (α (φ z)).compContinuousLinearMap L) q :=
    fun q hq ↦ C.contDiff.contDiffAt.comp q ((hα q hq).comp q hφ.contDiffAt)
  have hdω : ∀ q ∈ Icc a b,
      extDeriv (fun z ↦ (α (φ z)).compContinuousLinearMap L) q ![(1, 0), (0, 1)] =
        extDeriv α (φ q) ![L (1, 0), L (0, 1)] := by
    intro q hq
    have hαd : DifferentiableAt ℝ α (φ q) := (hα q hq).differentiableAt one_ne_zero
    have hφd : DifferentiableAt ℝ φ q := hφ.differentiable one_ne_zero q
    have hfd : fderiv ℝ (fun z ↦ α (φ z)) q = (fderiv ℝ α (φ q)).comp L := by
      rw [← hφ' q]; exact fderiv_comp q hαd hφd
    have hC : fderiv ℝ (fun z ↦ (α (φ z)).compContinuousLinearMap L) q =
        C.comp ((fderiv ℝ α (φ q)).comp L) := by
      have hc := C.hasFDerivAt.comp q (hαd.comp q hφd).hasFDerivAt
      have hfd' : fderiv ℝ (α ∘ φ) q = (fderiv ℝ α (φ q)).comp L := hfd
      exact hc.fderiv.trans (by rw [hfd'])
    rw [extDeriv, extDeriv, hC]
    simp only [C, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    fin_cases i <;> (congr 2; funext j; fin_cases j; rfl)
  have hstokes := TauCeti.integral_extDeriv_prod_Icc hab hω
  rw [setIntegral_congr_fun measurableSet_Icc hdω] at hstokes
  rw [hstokes]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
  abel

private noncomputable def linYZ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
private noncomputable def linZX : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
private noncomputable def linXY : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))

/-- Stokes' theorem on a `yz`-rectangle with cyclic perimeter `v₀ → v₁ → v₂ → v₃ → v₀`. -/
theorem faceIntegralYZ_extDeriv {α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)}
    {x a₂ b₂ a₃ b₃ : ℝ} (ha₂ : a₂ ≤ b₂) (ha₃ : a₃ ≤ b₃)
    (hα : ∀ q ∈ Icc (a₂, a₃) (b₂, b₃), ContDiffAt ℝ 1 α (x, q.1, q.2)) :
    faceIntegralYZ (extDeriv α) x a₂ b₂ a₃ b₃ = boundaryIntegralYZ α x a₂ b₂ a₃ b₃ := by
  have h := integral_extDeriv_affineFace (fun q : ℝ × ℝ ↦ (x, q.1, q.2)) linYZ
    (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
    (fun q ↦ (hasFDerivAt_const x q |>.prodMk (hasFDerivAt_fst.prodMk hasFDerivAt_snd)).fderiv)
    ⟨ha₂, ha₃⟩ hα
  simpa [faceIntegralYZ, boundaryIntegralYZ, lineIntegralY, lineIntegralZ, linYZ] using h

/-- Stokes' theorem on a `zx`-rectangle with cyclic perimeter `v₀ → v₁ → v₂ → v₃ → v₀`. -/
theorem faceIntegralZX_extDeriv {α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)}
    {y a₃ b₃ a₁ b₁ : ℝ} (ha₃ : a₃ ≤ b₃) (ha₁ : a₁ ≤ b₁)
    (hα : ∀ q ∈ Icc (a₃, a₁) (b₃, b₁), ContDiffAt ℝ 1 α (q.2, y, q.1)) :
    faceIntegralZX (extDeriv α) y a₃ b₃ a₁ b₁ = boundaryIntegralZX α y a₃ b₃ a₁ b₁ := by
  have h := integral_extDeriv_affineFace (fun q : ℝ × ℝ ↦ (q.2, y, q.1)) linZX
    (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))
    (fun q ↦ (hasFDerivAt_snd.prodMk ((hasFDerivAt_const y q).prodMk hasFDerivAt_fst)).fderiv)
    ⟨ha₃, ha₁⟩ hα
  simpa [faceIntegralZX, boundaryIntegralZX, lineIntegralZ, lineIntegralX, linZX] using h

/-- Stokes' theorem on an `xy`-rectangle with cyclic perimeter `v₀ → v₁ → v₂ → v₃ → v₀`. -/
theorem faceIntegralXY_extDeriv {α : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)}
    {z a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hα : ∀ q ∈ Icc (a₁, a₂) (b₁, b₂), ContDiffAt ℝ 1 α (q.1, q.2, z)) :
    faceIntegralXY (extDeriv α) z a₁ b₁ a₂ b₂ = boundaryIntegralXY α z a₁ b₁ a₂ b₂ := by
  have h := integral_extDeriv_affineFace (fun q : ℝ × ℝ ↦ (q.1, q.2, z)) linXY
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    (fun q ↦ (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const z q))).fderiv)
    ⟨ha₁, ha₂⟩ hα
  simpa [faceIntegralXY, boundaryIntegralXY, lineIntegralX, lineIntegralY, linXY] using h

private theorem extDeriv_apply_triple_of_differentiableAt
    {β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)} {p : ℝ × ℝ × ℝ}
    (hβ : DifferentiableAt ℝ β p) :
    extDeriv β p ![stdBasis3X, stdBasis3Y, stdBasis3Z] =
      fderiv ℝ (fun q ↦ β q ![stdBasis3Y, stdBasis3Z]) p stdBasis3X +
      fderiv ℝ (fun q ↦ β q ![stdBasis3Z, stdBasis3X]) p stdBasis3Y +
      fderiv ℝ (fun q ↦ β q ![stdBasis3X, stdBasis3Y]) p stdBasis3Z := by
  have h0 : (0 : Fin 3).removeNth ![stdBasis3X, stdBasis3Y, stdBasis3Z] =
      ![stdBasis3Y, stdBasis3Z] := by funext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth ![stdBasis3X, stdBasis3Y, stdBasis3Z] =
      ![stdBasis3X, stdBasis3Z] := by funext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth ![stdBasis3X, stdBasis3Y, stdBasis3Z] =
      ![stdBasis3X, stdBasis3Y] := by funext i; fin_cases i <;> rfl
  have hswap : -(fderiv ℝ β p stdBasis3Y ![stdBasis3X, stdBasis3Z]) =
      fderiv ℝ β p stdBasis3Y ![stdBasis3Z, stdBasis3X] := by
    have hs := (fderiv ℝ β p stdBasis3Y).toAlternatingMap.map_swap
      (v := ![stdBasis3X, stdBasis3Z]) (i := 0) (j := 1) (by decide)
    have hv : (![stdBasis3X, stdBasis3Z] ∘ Equiv.swap (0 : Fin 2) 1 : Fin 2 → ℝ × ℝ × ℝ) =
        ![stdBasis3Z, stdBasis3X] := by funext i; fin_cases i <;> rfl
    change (fderiv ℝ β p stdBasis3Y) (![stdBasis3X, stdBasis3Z] ∘ Equiv.swap 0 1) =
      -(fderiv ℝ β p stdBasis3Y) ![stdBasis3X, stdBasis3Z] at hs
    rw [hv] at hs; exact hs.symm
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, neg_one_sq,
    Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    h0, h1, h2, fderiv_continuousAlternatingMap_apply_const_apply hβ]
  rw [← sub_eq_add_neg, sub_eq_add_neg, hswap]

private theorem integral_Icc_fderiv_line {h : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hh : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 h x) :
    (∫ x in Icc a b, fderiv ℝ h x 1) = h b - h a := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hint : IntervalIntegrable (fun x ↦ fderiv ℝ h x 1) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (ContinuousOn.integrableOn_compact isCompact_Icc fun x hx ↦ ?_).mono_set
      Ioc_subset_Icc_self
    exact (((hh x hx).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ ((hh x (uIcc_of_le hab ▸ hx)).differentiableAt one_ne_zero).hasDerivAt) hint

private theorem integral_box3_fderiv_x {g : ℝ × ℝ × ℝ → ℂ} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : a₁ ≤ b₁) (hg : ∀ p ∈ boxSet3 a₁ b₁ a₂ b₂ a₃ b₃, ContDiffAt ℝ 1 g p) :
    (∫ p in boxSet3 a₁ b₁ a₂ b₂ a₃ b₃, fderiv ℝ g p stdBasis3X) =
      (∫ q in Icc (a₂, a₃) (b₂, b₃), g (b₁, q.1, q.2)) -
      (∫ q in Icc (a₂, a₃) (b₂, b₃), g (a₁, q.1, q.2)) := by
  have hB : boxSet3 a₁ b₁ a₂ b₂ a₃ b₃ = Icc a₁ b₁ ×ˢ Icc (a₂, a₃) (b₂, b₃) := by
    ext ⟨x, y, z⟩; simp [boxSet3, and_assoc]
  have hint : IntegrableOn (fun p ↦ fderiv ℝ g p stdBasis3X)
      (Icc a₁ b₁ ×ˢ Icc (a₂, a₃) (b₂, b₃)) := by
    rw [← hB]
    exact ContinuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) fun p hp ↦
        (((hg p hp).continuousAt_fderiv one_ne_zero).clm_apply
          continuousAt_const).continuousWithinAt
  rw [hB, Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hint_u : Integrable (Function.uncurry fun x q ↦ fderiv ℝ g (x, q) stdBasis3X)
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc (a₂, a₃) (b₂, b₃)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint.integrable
  rw [MeasureTheory.integral_integral_swap hint_u]
  have hinner : (fun q : ℝ × ℝ ↦ ∫ x in Icc a₁ b₁, fderiv ℝ g (x, q.1, q.2) stdBasis3X) =ᶠ[
      ae (volume.restrict (Icc (a₂, a₃) (b₂, b₃)))]
      fun q : ℝ × ℝ ↦ g (b₁, q.1, q.2) - g (a₁, q.1, q.2) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    have hfd (x : ℝ) (hx : x ∈ Icc a₁ b₁) :
        fderiv ℝ g (x, q.1, q.2) stdBasis3X = fderiv ℝ (fun s ↦ g (s, q.1, q.2)) x 1 := by
      have hline : HasDerivAt (fun s : ℝ ↦ (s, q.1, q.2)) stdBasis3X x :=
        (hasDerivAt_id x).prodMk ((hasDerivAt_const x q.1).prodMk (hasDerivAt_const x q.2))
      exact (((hg _ ⟨hx, ⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩⟩).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt x hline).deriv.symm
    rw [setIntegral_congr_fun measurableSet_Icc hfd]
    exact integral_Icc_fderiv_line ha₁ fun x hx ↦
      (hg _ ⟨hx, ⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩⟩).comp x
        (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)).contDiffAt
  rw [integral_congr_ae hinner]
  have hint_face (x : ℝ) (hx : x ∈ Icc a₁ b₁) :
      IntegrableOn (fun q : ℝ × ℝ ↦ g (x, q.1, q.2)) (Icc (a₂, a₃) (b₂, b₃)) :=
    ContinuousOn.integrableOn_compact isCompact_Icc fun q hq ↦
      ((hg _ ⟨hx, ⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩⟩).continuousAt.comp
        (continuous_const.prodMk
          (continuous_fst.prodMk continuous_snd)).continuousAt).continuousWithinAt
  exact integral_sub (hint_face b₁ (right_mem_Icc.mpr ha₁)) (hint_face a₁ (left_mem_Icc.mpr ha₁))

private theorem integral_box3_fderiv_perm {g : ℝ × ℝ × ℝ → ℂ} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    {c₁ d₁ c₂ d₂ c₃ d₃ : ℝ} (hc₁ : c₁ ≤ d₁)
    (rot : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ)) (hmp : MeasurePreserving rot volume volume)
    (hset : rot ⁻¹' boxSet3 c₁ d₁ c₂ d₂ c₃ d₃ = boxSet3 a₁ b₁ a₂ b₂ a₃ b₃) (u : ℝ × ℝ × ℝ)
    (hderiv_rot : ∀ p, HasDerivAt
      (fun s : ℝ ↦ rot.symm ((rot p).1 + s, (rot p).2.1, (rot p).2.2)) u 0)
    (hrot_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ rot.symm q))
    (hg : ∀ p ∈ boxSet3 a₁ b₁ a₂ b₂ a₃ b₃, ContDiffAt ℝ 1 g p) :
    (∫ p in boxSet3 a₁ b₁ a₂ b₂ a₃ b₃, fderiv ℝ g p u) =
      (∫ q in Icc (c₂, c₃) (d₂, d₃), g (rot.symm (d₁, q.1, q.2))) -
      (∫ q in Icc (c₂, c₃) (d₂, d₃), g (rot.symm (c₁, q.1, q.2))) := by
  have hpre := hmp.setIntegral_preimage_emb rot.measurableEmbedding
    (fun r ↦ fderiv ℝ (fun q ↦ g (rot.symm q)) r stdBasis3X) (boxSet3 c₁ d₁ c₂ d₂ c₃ d₃)
  rw [hset] at hpre
  have heq : (∫ p in boxSet3 a₁ b₁ a₂ b₂ a₃ b₃, fderiv ℝ g p u) =
      ∫ r in boxSet3 c₁ d₁ c₂ d₂ c₃ d₃, fderiv ℝ (fun q ↦ g (rot.symm q)) r stdBasis3X := by
    rw [← hpre]
    refine setIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
      fun p hp ↦ ?_
    have h0 : rot.symm ((rot p).1 + (0 : ℝ), (rot p).2.1, (rot p).2.2) = p := by
      simp [rot.symm_apply_apply]
    have hd1 : DifferentiableAt ℝ g (rot.symm ((rot p).1 + (0 : ℝ), (rot p).2.1, (rot p).2.2)) := by
      rw [h0]; exact (hg p hp).differentiableAt one_ne_zero
    have hc1 := (hd1.hasFDerivAt.comp_hasDerivAt 0 (hderiv_rot p)).deriv
    rw [h0] at hc1
    have hcd2 : ContDiffAt ℝ 1 (fun q ↦ g (rot.symm q)) (rot p) :=
      (hg (rot.symm (rot p)) (by rwa [rot.symm_apply_apply])).comp (rot p) hrot_cd.contDiffAt
    have h0' : ((rot p).1 + (0 : ℝ), (rot p).2.1, (rot p).2.2) = rot p := by simp
    have hd2 : DifferentiableAt ℝ (fun q ↦ g (rot.symm q))
        ((rot p).1 + (0 : ℝ), (rot p).2.1, (rot p).2.2) := by
      rw [h0']; exact hcd2.differentiableAt one_ne_zero
    have hlin2 : HasDerivAt (fun s : ℝ ↦ ((rot p).1 + s, (rot p).2.1, (rot p).2.2)) stdBasis3X 0 :=
      (hasDerivAt_id (0 : ℝ) |>.const_add (rot p).1).prodMk
        ((hasDerivAt_const (0 : ℝ) (rot p).2.1).prodMk (hasDerivAt_const (0 : ℝ) (rot p).2.2))
    have hc2 := (hd2.hasFDerivAt.comp_hasDerivAt 0 hlin2).deriv
    simpa using hc1.symm.trans hc2
  rw [heq, integral_box3_fderiv_x hc₁]
  intro r hr
  have hr' : rot.symm r ∈ boxSet3 a₁ b₁ a₂ b₂ a₃ b₃ := by
    rw [← hset]; simpa [mem_preimage] using hr
  exact (hg _ hr').comp r hrot_cd.contDiffAt

/-- **Three-dimensional rectangular box Stokes theorem**: for a `C¹` two-form `β` on
`[a₁, b₁] × [a₂, b₂] × [a₃, b₃]`, the integral of `dβ` over the box equals the signed sum of
integrals of `β` over its six oriented faces. -/
theorem integral_cube_extDeriv
    {β : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) (ha₃ : a₃ ≤ b₃)
    (hβ : ∀ p ∈ boxSet3 a₁ b₁ a₂ b₂ a₃ b₃, ContDiffAt ℝ 1 β p) :
    (∫ p in boxSet3 a₁ b₁ a₂ b₂ a₃ b₃,
        extDeriv β p ![stdBasis3X, stdBasis3Y, stdBasis3Z]) =
      (faceIntegralYZ β b₁ a₂ b₂ a₃ b₃ - faceIntegralYZ β a₁ a₂ b₂ a₃ b₃) +
      (faceIntegralZX β b₂ a₃ b₃ a₁ b₁ - faceIntegralZX β a₂ a₃ b₃ a₁ b₁) +
      (faceIntegralXY β b₃ a₁ b₁ a₂ b₂ - faceIntegralXY β a₃ a₁ b₁ a₂ b₂) := by
  let B := boxSet3 a₁ b₁ a₂ b₂ a₃ b₃
  have hcomp : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hmeas : MeasurableSet B := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hcd (v w : ℝ × ℝ × ℝ) : ∀ p ∈ B, ContDiffAt ℝ 1 (fun q ↦ β q ![v, w]) p := fun p hp ↦
    (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ × ℝ) ℂ ![v, w]).contDiff.contDiffAt.comp p (hβ p hp)
  have hint (g : (ℝ × ℝ × ℝ) → ℂ) (hg : ∀ p ∈ B, ContDiffAt ℝ 1 g p) (u : ℝ × ℝ × ℝ) :
      IntegrableOn (fun p ↦ fderiv ℝ g p u) B :=
    ContinuousOn.integrableOn_compact hcomp fun p hp ↦
      (((hg p hp).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  let rotR : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
    MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm
  have hrotR (p : ℝ × ℝ × ℝ) : rotR p = (p.2.2, p.1, p.2.1) := by rfl
  have hrotR_symm (p : ℝ × ℝ × ℝ) : rotR.symm p = (p.2.1, p.2.2, p.1) := by rfl
  have hmpR : MeasurePreserving rotR volume volume := by
    have h1 := (MeasureTheory.measurePreserving_prodAssoc
      (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ)).symm
    have h2 := MeasureTheory.Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ).prod (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have h12 : MeasurePreserving rotR
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
      h1.trans h2
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]; exact h12
  let rotL : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) := rotR.trans rotR
  have hrotL (p : ℝ × ℝ × ℝ) : rotL p = (p.2.1, p.2.2, p.1) := by rfl
  have hrotL_symm (p : ℝ × ℝ × ℝ) : rotL.symm p = (p.2.2, p.1, p.2.1) := by rfl
  have hy := integral_box3_fderiv_perm ha₂ rotL (hmpR.trans hmpR)
    (by ext ⟨x, y, z⟩; simp only [hrotL, boxSet3, mem_preimage, mem_prod, mem_Icc]; tauto)
    stdBasis3Y
    (fun p ↦ by
      have hfn : (fun s : ℝ ↦ rotL.symm ((rotL p).1 + s, (rotL p).2.1, (rotL p).2.2)) =
          fun s : ℝ ↦ (p.1, p.2.1 + s, p.2.2) := by funext s; simp only [hrotL, hrotL_symm]
      rw [hfn]; exact (hasDerivAt_const (0 : ℝ) p.1).prodMk
        ((hasDerivAt_id (0 : ℝ) |>.const_add p.2.1).prodMk (hasDerivAt_const (0 : ℝ) p.2.2)))
    (contDiff_snd.snd.prodMk (contDiff_fst.prodMk contDiff_snd.fst))
    (hcd stdBasis3Z stdBasis3X)
  have hz := integral_box3_fderiv_perm ha₃ rotR hmpR
    (by ext ⟨x, y, z⟩; simp only [hrotR, boxSet3, mem_preimage, mem_prod, mem_Icc]; tauto)
    stdBasis3Z
    (fun p ↦ by
      have hfn : (fun s : ℝ ↦ rotR.symm ((rotR p).1 + s, (rotR p).2.1, (rotR p).2.2)) =
          fun s : ℝ ↦ (p.1, p.2.1, p.2.2 + s) := by funext s; simp only [hrotR, hrotR_symm]
      rw [hfn]; exact (hasDerivAt_const (0 : ℝ) p.1).prodMk
        ((hasDerivAt_const (0 : ℝ) p.2.1).prodMk (hasDerivAt_id (0 : ℝ) |>.const_add p.2.2)))
    (contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk contDiff_fst))
    (hcd stdBasis3X stdBasis3Y)
  have hint12 : IntegrableOn
      (fun x ↦ fderiv ℝ (fun q ↦ β q ![stdBasis3Y, stdBasis3Z]) x stdBasis3X +
        fderiv ℝ (fun q ↦ β q ![stdBasis3Z, stdBasis3X]) x stdBasis3Y) B :=
    (hint _ (hcd stdBasis3Y stdBasis3Z) stdBasis3X).add
      (hint _ (hcd stdBasis3Z stdBasis3X) stdBasis3Y)
  rw [setIntegral_congr_fun hmeas fun p hp ↦
      extDeriv_apply_triple_of_differentiableAt ((hβ p hp).differentiableAt one_ne_zero),
    integral_add hint12 (hint _ (hcd stdBasis3X stdBasis3Y) stdBasis3Z),
    integral_add
      (hint _ (hcd stdBasis3Y stdBasis3Z) stdBasis3X)
      (hint _ (hcd stdBasis3Z stdBasis3X) stdBasis3Y),
    integral_box3_fderiv_x ha₁ (hcd stdBasis3Y stdBasis3Z), hy, hz]
  rfl

/-! ### 3. Periodic 3D Cubic Lattice and Combinatorial Incidence Identities -/

/-- A periodic three-dimensional cubic lattice of dimensions `Lx × Ly × Lz` with `Lx, Ly, Lz ≥ 2`
modeling the 3-torus `ℝ³ / (Lx ℤ × Ly ℤ × Lz ℤ)`. -/
@[ext]
structure PeriodicCubicLattice3 where
  /-- Number of lattice sites along the `x`-axis (`Lx ≥ 2`). -/
  Lx : ℕ
  /-- Number of lattice sites along the `y`-axis (`Ly ≥ 2`). -/
  Ly : ℕ
  /-- Number of lattice sites along the `z`-axis (`Lz ≥ 2`). -/
  Lz : ℕ
  two_le_lx : 2 ≤ Lx
  two_le_ly : 2 ≤ Ly
  two_le_lz : 2 ≤ Lz

instance instNeZeroPeriodicCubicLattice3Lx (L : PeriodicCubicLattice3) : NeZero L.Lx :=
  ⟨by have := L.two_le_lx; omega⟩
instance instNeZeroPeriodicCubicLattice3Ly (L : PeriodicCubicLattice3) : NeZero L.Ly :=
  ⟨by have := L.two_le_ly; omega⟩
instance instNeZeroPeriodicCubicLattice3Lz (L : PeriodicCubicLattice3) : NeZero L.Lz :=
  ⟨by have := L.two_le_lz; omega⟩

/-- Vertex `(i, j, k)` of the periodic `Lx × Ly × Lz` cubic lattice. -/
abbrev LatticeVertex (Lx Ly Lz : ℕ) := Fin Lx × Fin Ly × Fin Lz
/-- Oriented plaquette `(dir, (i, j, k))` (`dir = 0, 1, 2` for `yz`-, `zx`-, `xy`-plaquettes). -/
abbrev LatticePlaquette (Lx Ly Lz : ℕ) := Fin 3 × LatticeVertex Lx Ly Lz
/-- Canonical directed edge `(dir, (i, j, k))` from `(i, j, k)` in direction `+x, +y, +z`. -/
abbrev LatticeEdge (Lx Ly Lz : ℕ) := Fin 3 × LatticeVertex Lx Ly Lz

section Lattice

variable {Lx Ly Lz : ℕ}

/-- Adjacent cube `c⁺(p)` in the positive normal direction of plaquette `p`
(`fig:plaquette` (a)). -/
def plaquettePosCube (p : LatticePlaquette Lx Ly Lz) : LatticeVertex Lx Ly Lz := p.2

theorem plaquettePosCube_def (p : LatticePlaquette Lx Ly Lz) : plaquettePosCube p = p.2 := by rfl
@[simp] theorem plaquettePosCube_apply (p : LatticePlaquette Lx Ly Lz) :
    plaquettePosCube p = p.2 := by rfl

variable [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-- Unit forward step along axis `dir : Fin 3` (`0 ↦ +x`, `1 ↦ +y`, `2 ↦ +z`). -/
def stepPos (dir : Fin 3) (v : LatticeVertex Lx Ly Lz) : LatticeVertex Lx Ly Lz :=
  match dir with
  | 0 => (v.1 + 1, v.2.1, v.2.2) | 1 => (v.1, v.2.1 + 1, v.2.2) | 2 => (v.1, v.2.1, v.2.2 + 1)

/-- Unit backward step along axis `dir : Fin 3` (`0 ↦ -x`, `1 ↦ -y`, `2 ↦ -z`). -/
def stepNeg (dir : Fin 3) (v : LatticeVertex Lx Ly Lz) : LatticeVertex Lx Ly Lz :=
  match dir with
  | 0 => (v.1 - 1, v.2.1, v.2.2) | 1 => (v.1, v.2.1 - 1, v.2.2) | 2 => (v.1, v.2.1, v.2.2 - 1)

theorem stepPos_def (dir : Fin 3) (v : LatticeVertex Lx Ly Lz) : stepPos dir v = match dir with
    | 0 => (v.1 + 1, v.2.1, v.2.2) | 1 => (v.1, v.2.1 + 1, v.2.2)
    | 2 => (v.1, v.2.1, v.2.2 + 1) := by rfl

theorem stepNeg_def (dir : Fin 3) (v : LatticeVertex Lx Ly Lz) : stepNeg dir v = match dir with
    | 0 => (v.1 - 1, v.2.1, v.2.2) | 1 => (v.1, v.2.1 - 1, v.2.2)
    | 2 => (v.1, v.2.1, v.2.2 - 1) := by rfl

@[simp] theorem stepPos_zero (v : LatticeVertex Lx Ly Lz) :
    stepPos 0 v = (v.1 + 1, v.2.1, v.2.2) := by rfl
@[simp] theorem stepPos_one (v : LatticeVertex Lx Ly Lz) :
    stepPos 1 v = (v.1, v.2.1 + 1, v.2.2) := by rfl
@[simp] theorem stepPos_two (v : LatticeVertex Lx Ly Lz) :
    stepPos 2 v = (v.1, v.2.1, v.2.2 + 1) := by rfl
@[simp] theorem stepNeg_zero (v : LatticeVertex Lx Ly Lz) :
    stepNeg 0 v = (v.1 - 1, v.2.1, v.2.2) := by rfl
@[simp] theorem stepNeg_one (v : LatticeVertex Lx Ly Lz) :
    stepNeg 1 v = (v.1, v.2.1 - 1, v.2.2) := by rfl
@[simp] theorem stepNeg_two (v : LatticeVertex Lx Ly Lz) :
    stepNeg 2 v = (v.1, v.2.1, v.2.2 - 1) := by rfl

@[simp] theorem stepPos_stepNeg (dir : Fin 3) (v : LatticeVertex Lx Ly Lz) :
    stepPos dir (stepNeg dir v) = v := by
  fin_cases dir <;> simp only [stepPos, stepNeg, sub_add_cancel]

@[simp] theorem stepNeg_stepPos (dir : Fin 3) (v : LatticeVertex Lx Ly Lz) :
    stepNeg dir (stepPos dir v) = v := by
  fin_cases dir <;> simp only [stepPos, stepNeg, add_sub_cancel_right]

/-- Bijection given by `stepPos dir` on `LatticeVertex Lx Ly Lz`. -/
def stepPosEquiv (dir : Fin 3) : LatticeVertex Lx Ly Lz ≃ LatticeVertex Lx Ly Lz where
  toFun := stepPos dir
  invFun := stepNeg dir
  left_inv := stepNeg_stepPos dir
  right_inv := stepPos_stepNeg dir

@[simp] theorem stepPosEquiv_apply (dir : Fin 3) (v : LatticeVertex Lx Ly Lz) :
    stepPosEquiv dir v = stepPos dir v := by rfl
@[simp] theorem stepPosEquiv_symm_apply (dir : Fin 3) (v : LatticeVertex Lx Ly Lz) :
    (stepPosEquiv dir).symm v = stepNeg dir v := by rfl

/-- Eight corner vertices `c + (dx, dy, dz)` of the 3-cube indexed by `c = (i, j, k)`. -/
def cubeCorner (c : LatticeVertex Lx Ly Lz) (d : Fin 2 × Fin 2 × Fin 2) :
    LatticeVertex Lx Ly Lz :=
  (c.1 + Fin.ofNat Lx d.1.val, c.2.1 + Fin.ofNat Ly d.2.1.val, c.2.2 + Fin.ofNat Lz d.2.2.val)

theorem cubeCorner_def (c : LatticeVertex Lx Ly Lz) (d : Fin 2 × Fin 2 × Fin 2) :
    cubeCorner c d = (c.1 + Fin.ofNat Lx d.1.val,
      c.2.1 + Fin.ofNat Ly d.2.1.val, c.2.2 + Fin.ofNat Lz d.2.2.val) := by rfl
@[simp] theorem cubeCorner_apply (c : LatticeVertex Lx Ly Lz) (d : Fin 2 × Fin 2 × Fin 2) :
    cubeCorner c d = (c.1 + Fin.ofNat Lx d.1.val,
      c.2.1 + Fin.ofNat Ly d.2.1.val, c.2.2 + Fin.ofNat Lz d.2.2.val) := by rfl

/-- Adjacent cube `c⁻(p)` in the negative normal direction of plaquette `p`
(`fig:plaquette` (a)). -/
def plaquetteNegCube (p : LatticePlaquette Lx Ly Lz) : LatticeVertex Lx Ly Lz := stepNeg p.1 p.2

theorem plaquetteNegCube_def (p : LatticePlaquette Lx Ly Lz) :
    plaquetteNegCube p = stepNeg p.1 p.2 := by rfl
@[simp] theorem plaquetteNegCube_apply (p : LatticePlaquette Lx Ly Lz) :
    plaquetteNegCube p = stepNeg p.1 p.2 := by rfl

/-- Cyclically ordered corner vertices `v₀, v₁, v₂, v₃` around plaquette `p`
(`fig:plaquette` (a)). -/
def plaquetteVertex (p : LatticePlaquette Lx Ly Lz) (a : Fin 4) : LatticeVertex Lx Ly Lz :=
  match a with
  | 0 => p.2 | 1 => stepPos (p.1 + 1) p.2
  | 2 => stepPos (p.1 + 2) (stepPos (p.1 + 1) p.2) | 3 => stepPos (p.1 + 2) p.2

theorem plaquetteVertex_def (p : LatticePlaquette Lx Ly Lz) (a : Fin 4) :
    plaquetteVertex p a = match a with
      | 0 => p.2 | 1 => stepPos (p.1 + 1) p.2
      | 2 => stepPos (p.1 + 2) (stepPos (p.1 + 1) p.2) | 3 => stepPos (p.1 + 2) p.2 := by rfl

@[simp] theorem plaquetteVertex_zero (p : LatticePlaquette Lx Ly Lz) :
    plaquetteVertex p 0 = p.2 := by rfl
@[simp] theorem plaquetteVertex_one (p : LatticePlaquette Lx Ly Lz) :
    plaquetteVertex p 1 = stepPos (p.1 + 1) p.2 := by rfl
@[simp] theorem plaquetteVertex_two (p : LatticePlaquette Lx Ly Lz) :
    plaquetteVertex p 2 = stepPos (p.1 + 2) (stepPos (p.1 + 1) p.2) := by rfl
@[simp] theorem plaquetteVertex_three (p : LatticePlaquette Lx Ly Lz) :
    plaquetteVertex p 3 = stepPos (p.1 + 2) p.2 := by rfl

/-- Boundary side `v_a → v_{a+1}` of plaquette `p` as `(e, sgn)` with `sgn ∈ {1, -1}`. -/
def plaquetteSide (p : LatticePlaquette Lx Ly Lz) (a : Fin 4) : LatticeEdge Lx Ly Lz × ℤ :=
  match a with
  | 0 => ((p.1 + 1, p.2), 1) | 1 => ((p.1 + 2, stepPos (p.1 + 1) p.2), 1)
  | 2 => ((p.1 + 1, stepPos (p.1 + 2) p.2), -1) | 3 => ((p.1 + 2, p.2), -1)

theorem plaquetteSide_def (p : LatticePlaquette Lx Ly Lz) (a : Fin 4) :
    plaquetteSide p a = match a with
      | 0 => ((p.1 + 1, p.2), 1) | 1 => ((p.1 + 2, stepPos (p.1 + 1) p.2), 1)
      | 2 => ((p.1 + 1, stepPos (p.1 + 2) p.2), -1) | 3 => ((p.1 + 2, p.2), -1) := by rfl

@[simp] theorem plaquetteSide_zero (p : LatticePlaquette Lx Ly Lz) :
    plaquetteSide p 0 = ((p.1 + 1, p.2), 1) := by rfl
@[simp] theorem plaquetteSide_one (p : LatticePlaquette Lx Ly Lz) :
    plaquetteSide p 1 = ((p.1 + 2, stepPos (p.1 + 1) p.2), 1) := by rfl
@[simp] theorem plaquetteSide_two (p : LatticePlaquette Lx Ly Lz) :
    plaquetteSide p 2 = ((p.1 + 1, stepPos (p.1 + 2) p.2), -1) := by rfl
@[simp] theorem plaquetteSide_three (p : LatticePlaquette Lx Ly Lz) :
    plaquetteSide p 3 = ((p.1 + 2, p.2), -1) := by rfl

/-- Four cyclically ordered cubes `(c₀(e), c₁(e), c₂(e), c₃(e))` around `e`
(`fig:plaquette` (b)). -/
def edgeCube (e : LatticeEdge Lx Ly Lz) (m : Fin 4) : LatticeVertex Lx Ly Lz :=
  match m with
  | 0 => stepNeg (e.1 + 1) e.2 | 1 => e.2
  | 2 => stepNeg (e.1 + 2) e.2 | 3 => stepNeg (e.1 + 2) (stepNeg (e.1 + 1) e.2)

theorem edgeCube_def (e : LatticeEdge Lx Ly Lz) (m : Fin 4) : edgeCube e m = match m with
    | 0 => stepNeg (e.1 + 1) e.2 | 1 => e.2
    | 2 => stepNeg (e.1 + 2) e.2 | 3 => stepNeg (e.1 + 2) (stepNeg (e.1 + 1) e.2) := by rfl

@[simp] theorem edgeCube_zero (e : LatticeEdge Lx Ly Lz) :
    edgeCube e 0 = stepNeg (e.1 + 1) e.2 := by rfl
@[simp] theorem edgeCube_one (e : LatticeEdge Lx Ly Lz) : edgeCube e 1 = e.2 := by rfl
@[simp] theorem edgeCube_two (e : LatticeEdge Lx Ly Lz) :
    edgeCube e 2 = stepNeg (e.1 + 2) e.2 := by rfl
@[simp] theorem edgeCube_three (e : LatticeEdge Lx Ly Lz) :
    edgeCube e 3 = stepNeg (e.1 + 2) (stepNeg (e.1 + 1) e.2) := by rfl

/-- Four cyclically ordered plaquettes `(p₀₁(e), p₁₂(e), p₂₃(e), p₃₀(e))` incident to `e`
(`fig:plaquette` (b), Eq. (18)). -/
def edgePlaquette (e : LatticeEdge Lx Ly Lz) (m : Fin 4) : LatticePlaquette Lx Ly Lz :=
  match m with
  | 0 => (e.1 + 1, e.2) | 1 => (e.1 + 2, e.2)
  | 2 => (e.1 + 1, stepNeg (e.1 + 2) e.2) | 3 => (e.1 + 2, stepNeg (e.1 + 1) e.2)

theorem edgePlaquette_def (e : LatticeEdge Lx Ly Lz) (m : Fin 4) :
    edgePlaquette e m = match m with
      | 0 => (e.1 + 1, e.2) | 1 => (e.1 + 2, e.2)
      | 2 => (e.1 + 1, stepNeg (e.1 + 2) e.2) | 3 => (e.1 + 2, stepNeg (e.1 + 1) e.2) := by rfl

@[simp] theorem edgePlaquette_zero (e : LatticeEdge Lx Ly Lz) :
    edgePlaquette e 0 = (e.1 + 1, e.2) := by rfl
@[simp] theorem edgePlaquette_one (e : LatticeEdge Lx Ly Lz) :
    edgePlaquette e 1 = (e.1 + 2, e.2) := by rfl
@[simp] theorem edgePlaquette_two (e : LatticeEdge Lx Ly Lz) :
    edgePlaquette e 2 = (e.1 + 1, stepNeg (e.1 + 2) e.2) := by rfl
@[simp] theorem edgePlaquette_three (e : LatticeEdge Lx Ly Lz) :
    edgePlaquette e 3 = (e.1 + 2, stepNeg (e.1 + 1) e.2) := by rfl

private theorem fin3_add_one_add_two (d : Fin 3) : d + 1 + 2 = d := by fin_cases d <;> rfl
private theorem fin3_add_two_add_one (d : Fin 3) : d + 2 + 1 = d := by fin_cases d <;> rfl
private theorem fin3_add_one_add_one (d : Fin 3) : d + 1 + 1 = d + 2 := by fin_cases d <;> rfl
private theorem fin3_add_two_add_two (d : Fin 3) : d + 2 + 2 = d + 1 := by fin_cases d <;> rfl
private theorem stepNeg_comm (d₁ d₂ : Fin 3) (v : LatticeVertex Lx Ly Lz) :
    stepNeg d₁ (stepNeg d₂ v) = stepNeg d₂ (stepNeg d₁ v) := by
  fin_cases d₁ <;> fin_cases d₂ <;> rfl

/-- Adjacent cubes of the four incident plaquettes around a canonical edge `e`. -/
theorem edgePlaquette_cubes_zero (e : LatticeEdge Lx Ly Lz) :
    plaquettePosCube (edgePlaquette e 0) = edgeCube e 1 ∧
      plaquetteNegCube (edgePlaquette e 0) = edgeCube e 0 := ⟨rfl, rfl⟩
theorem edgePlaquette_cubes_one (e : LatticeEdge Lx Ly Lz) :
    plaquettePosCube (edgePlaquette e 1) = edgeCube e 1 ∧
      plaquetteNegCube (edgePlaquette e 1) = edgeCube e 2 := ⟨rfl, rfl⟩
theorem edgePlaquette_cubes_two (e : LatticeEdge Lx Ly Lz) :
    plaquettePosCube (edgePlaquette e 2) = edgeCube e 2 ∧
      plaquetteNegCube (edgePlaquette e 2) = edgeCube e 3 := ⟨rfl, stepNeg_comm _ _ _⟩
theorem edgePlaquette_cubes_three (e : LatticeEdge Lx Ly Lz) :
    plaquettePosCube (edgePlaquette e 3) = edgeCube e 0 ∧
      plaquetteNegCube (edgePlaquette e 3) = edgeCube e 3 := ⟨rfl, rfl⟩

/-- Boundary side incidence of a canonical edge `e` in its four incident plaquettes. -/
theorem plaquetteSide_edgePlaquette_zero (e : LatticeEdge Lx Ly Lz) :
    plaquetteSide (edgePlaquette e 0) 3 = (e, -1) := by
  rcases e with ⟨d, v⟩; simp [plaquetteSide, edgePlaquette, fin3_add_one_add_two]
theorem plaquetteSide_edgePlaquette_one (e : LatticeEdge Lx Ly Lz) :
    plaquetteSide (edgePlaquette e 1) 0 = (e, 1) := by
  rcases e with ⟨d, v⟩; simp [plaquetteSide, edgePlaquette, fin3_add_two_add_one]
theorem plaquetteSide_edgePlaquette_two (e : LatticeEdge Lx Ly Lz) :
    plaquetteSide (edgePlaquette e 2) 1 = (e, 1) := by
  rcases e with ⟨d, v⟩
  simp [plaquetteSide, edgePlaquette, fin3_add_one_add_two, fin3_add_one_add_one]
theorem plaquetteSide_edgePlaquette_three (e : LatticeEdge Lx Ly Lz) :
    plaquetteSide (edgePlaquette e 3) 2 = (e, -1) := by
  rcases e with ⟨d, v⟩
  simp [plaquetteSide, edgePlaquette, fin3_add_two_add_one, fin3_add_two_add_two]

/-- Exact bijection between `(plaquette, 4 boundary sides)` and `(edge, 4 incident plaquettes)`. -/
def plaquetteSideEquivEdgeIncidence :
    (LatticePlaquette Lx Ly Lz × Fin 4) ≃ (LatticeEdge Lx Ly Lz × Fin 4) where
  toFun
    | (p, 0) => ((plaquetteSide p 0).1, 1) | (p, 1) => ((plaquetteSide p 1).1, 2)
    | (p, 2) => ((plaquetteSide p 2).1, 3) | (p, 3) => ((plaquetteSide p 3).1, 0)
  invFun
    | (e, 0) => (edgePlaquette e 0, 3) | (e, 1) => (edgePlaquette e 1, 0)
    | (e, 2) => (edgePlaquette e 2, 1) | (e, 3) => (edgePlaquette e 3, 2)
  left_inv := by
    rintro ⟨⟨d, v⟩, a⟩; fin_cases a <;>
      simp [plaquetteSide, edgePlaquette, fin3_add_one_add_two, fin3_add_two_add_one,
        fin3_add_one_add_one, fin3_add_two_add_two]
  right_inv := by
    rintro ⟨⟨d, v⟩, m⟩; fin_cases m <;>
      simp [plaquetteSide, edgePlaquette, fin3_add_one_add_two, fin3_add_two_add_one,
        fin3_add_one_add_one, fin3_add_two_add_two]

@[simp] theorem plaquetteSideEquivEdgeIncidence_apply_zero (p : LatticePlaquette Lx Ly Lz) :
    plaquetteSideEquivEdgeIncidence (p, 0) = ((plaquetteSide p 0).1, 1) := by rfl
@[simp] theorem plaquetteSideEquivEdgeIncidence_apply_one (p : LatticePlaquette Lx Ly Lz) :
    plaquetteSideEquivEdgeIncidence (p, 1) = ((plaquetteSide p 1).1, 2) := by rfl
@[simp] theorem plaquetteSideEquivEdgeIncidence_apply_two (p : LatticePlaquette Lx Ly Lz) :
    plaquetteSideEquivEdgeIncidence (p, 2) = ((plaquetteSide p 2).1, 3) := by rfl
@[simp] theorem plaquetteSideEquivEdgeIncidence_apply_three (p : LatticePlaquette Lx Ly Lz) :
    plaquetteSideEquivEdgeIncidence (p, 3) = ((plaquetteSide p 3).1, 0) := by rfl
@[simp] theorem plaquetteSideEquivEdgeIncidence_symm_apply_zero (e : LatticeEdge Lx Ly Lz) :
    plaquetteSideEquivEdgeIncidence.symm (e, 0) = (edgePlaquette e 0, 3) := by rfl
@[simp] theorem plaquetteSideEquivEdgeIncidence_symm_apply_one (e : LatticeEdge Lx Ly Lz) :
    plaquetteSideEquivEdgeIncidence.symm (e, 1) = (edgePlaquette e 1, 0) := by rfl
@[simp] theorem plaquetteSideEquivEdgeIncidence_symm_apply_two (e : LatticeEdge Lx Ly Lz) :
    plaquetteSideEquivEdgeIncidence.symm (e, 2) = (edgePlaquette e 2, 1) := by rfl
@[simp] theorem plaquetteSideEquivEdgeIncidence_symm_apply_three (e : LatticeEdge Lx Ly Lz) :
    plaquetteSideEquivEdgeIncidence.symm (e, 3) = (edgePlaquette e 3, 2) := by rfl

end Lattice

end Papers.arxiv_2403_05291
