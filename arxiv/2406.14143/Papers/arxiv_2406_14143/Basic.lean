module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Kirisits, Kemal Raik, Otmar
   Scherzer, Christina Strohmenger, Jikai Yan, "Using the Transport of Intensity and the
   Transport of Phase Equation for Phase Retrieval", arXiv:2406.14143,
   https://arxiv.org/abs/2406.14143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Canonical Domains, Differential Operators, and PDE Predicates for TIE and TPE

Foundational definitions on canonical Euclidean spaces (`EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 3)`), Mathlib's `Laplacian.laplacian` and `gradient`, and `LinearMap.trace`
of the Fréchet derivative for the phase retrieval paper `arXiv:2406.14143`:

1. **Three-dimensional vs. transverse-longitudinal coordinates**: `joinSpace3`, `splitSpace3XY`,
   `splitSpace3Z`, the continuous linear equivalence `joinSpace3Equiv`, and the 3D-to-(2+1)D
   Laplacian splitting theorem `laplacian_joinSpace3`.
2. **Computational domains**: the unit cube `unitCube` ($\Omega = [0,1]^3$), transverse slices
   `omegaSlice` ($\Omega_z = [0,1]^2 \times \{z\}$), slice boundaries `gammaSlice` ($\Gamma_z$),
   and lateral boundary `lateralBoundary` ($\Gamma = \bigcup_{0 \le z \le 1} \Gamma_z$).
3. **Differential operators**: coordinate partial derivatives `partialXY`, transverse divergence
   `divXY` with its Leibniz rule `divXY_smul` and `divXY_gradient_eq_laplacian`, and longitudinal
   derivatives `derivZ`, `derivZZ`.
4. **PDE predicates**: `SolvesWaveEqAt`, `SolvesHelmholtzAt`, `SolvesFullParaxialAt`,
   `SolvesParaxialHelmholtzAt`, `intensityHat` ($\hat{I}$), `SolvesTIEAt`, `SolvesTPEAt`,
   `polarWave`, and `SolvesTeaguePoissonAt`.

## Main declarations

* `Papers.arxiv_2406_14143.joinSpace3`, `Papers.arxiv_2406_14143.joinSpace3Equiv`,
  `Papers.arxiv_2406_14143.laplacian_joinSpace3`
* `Papers.arxiv_2406_14143.unitSquare`, `Papers.arxiv_2406_14143.unitCube`,
  `Papers.arxiv_2406_14143.omegaSlice`, `Papers.arxiv_2406_14143.gammaSlice`,
  `Papers.arxiv_2406_14143.lateralBoundary`
* `Papers.arxiv_2406_14143.partialXY`, `Papers.arxiv_2406_14143.partialXY_comm`,
  `Papers.arxiv_2406_14143.laplacian_eq_sum_partialXY`,
  `Papers.arxiv_2406_14143.divXY`, `Papers.arxiv_2406_14143.divXY_smul`,
  `Papers.arxiv_2406_14143.divXY_gradient_eq_laplacian`,
  `Papers.arxiv_2406_14143.derivZ`, `Papers.arxiv_2406_14143.derivZZ`
* `Papers.arxiv_2406_14143.SolvesWaveEqAt`, `Papers.arxiv_2406_14143.SolvesHelmholtzAt`,
  `Papers.arxiv_2406_14143.SolvesFullParaxialAt`,
  `Papers.arxiv_2406_14143.SolvesParaxialHelmholtzAt`,
  `Papers.arxiv_2406_14143.intensityHat`, `Papers.arxiv_2406_14143.SolvesTIEAt`,
  `Papers.arxiv_2406_14143.SolvesTPEAt`, `Papers.arxiv_2406_14143.polarWave`,
  `Papers.arxiv_2406_14143.SolvesTeaguePoissonAt`

## Source correspondence

- `\label{eq:AI}`: `polarWave`
- `\label{eq:TIE}`: `SolvesTIEAt`
- `\label{eq:poissontrick}`: `SolvesTeaguePoissonAt`
- `\label{eq:TPE}`: `intensityHat`, `SolvesTPEAt`
- `\label{sec:introduction}` domains: `unitSquare`, `unitCube`, `omegaSlice`, `gammaSlice`,
  `lateralBoundary`
- `\label{eq:wave}`: `SolvesWaveEqAt`
- `\label{eq:helmholtz}`: `SolvesHelmholtzAt`
- `\label{eq:Afull}`: `SolvesFullParaxialAt`
- `\label{eq:A}`: `SolvesParaxialHelmholtzAt`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_14143

open Complex Filter InnerProductSpace Laplacian Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Coordinates and Splitting of 3D Space -/

section Coordinates

/-- Embeds transverse coordinates `x : EuclideanSpace ℝ (Fin 2)` and longitudinal coordinate
`z : ℝ` into `EuclideanSpace ℝ (Fin 3)`. -/
def joinSpace3 (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x 0, x 1, z]

/-- Definitional unfolding of `joinSpace3`. -/
theorem joinSpace3_def (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    joinSpace3 x z = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x 0, x 1, z] := rfl

@[simp, grind =]
theorem joinSpace3_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    joinSpace3 x z 0 = x 0 := rfl

@[simp, grind =]
theorem joinSpace3_apply_one (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    joinSpace3 x z 1 = x 1 := rfl

@[simp, grind =]
theorem joinSpace3_apply_two (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    joinSpace3 x z 2 = z := rfl

/-- Extracts the transverse `xy`-projection from a point in `EuclideanSpace ℝ (Fin 3)`. -/
def splitSpace3XY (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, p 1]

/-- Definitional unfolding of `splitSpace3XY`. -/
theorem splitSpace3XY_def (p : EuclideanSpace ℝ (Fin 3)) :
    splitSpace3XY p = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, p 1] := rfl

@[simp, grind =]
theorem splitSpace3XY_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    splitSpace3XY p 0 = p 0 := rfl

@[simp, grind =]
theorem splitSpace3XY_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    splitSpace3XY p 1 = p 1 := rfl

@[simp]
theorem splitSpace3XY_joinSpace3 (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    splitSpace3XY (joinSpace3 x z) = x := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem joinSpace3_splitSpace3 (p : EuclideanSpace ℝ (Fin 3)) :
    joinSpace3 (splitSpace3XY p) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

/-- Continuous linear equivalence between `(EuclideanSpace ℝ (Fin 2) × ℝ)` and
`EuclideanSpace ℝ (Fin 3)`. -/
def joinSpace3Equiv : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let e : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p ↦ joinSpace3 p.1 p.2
      invFun := fun q ↦ (splitSpace3XY q, q 2)
      left_inv := fun p ↦ Prod.ext (splitSpace3XY_joinSpace3 p.1 p.2) rfl
      right_inv := fun q ↦ joinSpace3_splitSpace3 q
      map_add' := fun p q ↦ by
        ext i; fin_cases i <;> simp
      map_smul' := fun r p ↦ by
        ext i; fin_cases i <;> simp }
  e.toContinuousLinearEquiv

@[simp]
theorem joinSpace3Equiv_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    joinSpace3Equiv p = joinSpace3 p.1 p.2 := rfl

@[simp]
theorem joinSpace3Equiv_symm_apply (q : EuclideanSpace ℝ (Fin 3)) :
    joinSpace3Equiv.symm q = (splitSpace3XY q, q 2) := rfl

/-- Smoothness of `joinSpace3` in `(x, z)`. -/
theorem contDiff_joinSpace3 {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ joinSpace3 p.1 p.2) :=
  joinSpace3Equiv.contDiff

@[simp]
theorem joinSpace3_add (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (z₁ z₂ : ℝ) :
    joinSpace3 (x₁ + x₂) (z₁ + z₂) = joinSpace3 x₁ z₁ + joinSpace3 x₂ z₂ :=
  joinSpace3Equiv.map_add (x₁, z₁) (x₂, z₂)

@[simp]
theorem joinSpace3_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    joinSpace3 (r • x) (r * z) = r • joinSpace3 x z :=
  joinSpace3Equiv.map_smul r (x, z)

theorem joinSpace3_basisFun_zero :
    joinSpace3 (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 =
      EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem joinSpace3_basisFun_one :
    joinSpace3 (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 =
      EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

@[simp]
theorem joinSpace3_zero_one :
    joinSpace3 0 1 = EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

end Coordinates

/-! ### 2. Computational Domains ($\Omega$, $\Omega_z$, $\Gamma_z$, $\Gamma$) -/

section Domains

/-- The two-dimensional unit square $[0,1]^2 \subseteq \mathbb{R}^2$. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc 0 1}

/-- The three-dimensional computational cube $\Omega = [0,1]^3 \subseteq \mathbb{R}^2 \times
\mathbb{R}$. -/
def unitCube : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  unitSquare ×ˢ Set.Icc 0 1

/-- The $z$-slice $\Omega_z = [0,1]^2 \times \{z\}$. -/
def omegaSlice (z : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  unitSquare ×ˢ {z}

/-- The boundary $\Gamma_z = \partial \Omega_z = (\partial [0,1]^2) \times \{z\}$ of the
two-dimensional square $\Omega_z$. -/
def gammaSlice (z : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  frontier unitSquare ×ˢ {z}

/-- The lateral boundary $\Gamma = \bigcup_{0 \le z \le 1} \Gamma_z =
(\partial [0,1]^2) \times [0,1]$. -/
def lateralBoundary : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  frontier unitSquare ×ˢ Set.Icc 0 1

theorem unitSquare_def :
    unitSquare = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc 0 1} := rfl

theorem unitCube_def : unitCube = unitSquare ×ˢ Set.Icc 0 1 := rfl

theorem omegaSlice_def (z : ℝ) : omegaSlice z = unitSquare ×ˢ {z} := rfl

theorem gammaSlice_def (z : ℝ) : gammaSlice z = frontier unitSquare ×ˢ {z} := rfl

theorem lateralBoundary_def : lateralBoundary = frontier unitSquare ×ˢ Set.Icc 0 1 := rfl

/-- The lateral boundary $\Gamma$ is the union of $\Gamma_z$ over $z \in [0,1]$. -/
theorem lateralBoundary_eq_biUnion_gammaSlice :
    lateralBoundary = ⋃ z ∈ Set.Icc (0 : ℝ) 1, gammaSlice z := by
  ext ⟨x, z⟩
  simp [lateralBoundary_def, gammaSlice_def]

end Domains

/-! ### 3. Transverse and Longitudinal Differential Operators -/

section DifferentialOperators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The $i$-th transverse partial derivative $\partial_i f(x)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def partialXY (i : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

theorem partialXY_def (i : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → F) :
    partialXY i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

@[grind =]
theorem partialXY_apply (i : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    partialXY i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

@[simp]
theorem partialXY_const (i : Fin 2) (c : F) (x : EuclideanSpace ℝ (Fin 2)) :
    partialXY i (fun _ ↦ c) x = 0 := by
  simp [partialXY_apply]

theorem partialXY_add {f g : EuclideanSpace ℝ (Fin 2) → F} {x : EuclideanSpace ℝ (Fin 2)}
    (i : Fin 2) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialXY i (fun y ↦ f y + g y) x = partialXY i f x + partialXY i g x := by
  simp [partialXY_apply, fderiv_fun_add hf hg]

theorem partialXY_sub {f g : EuclideanSpace ℝ (Fin 2) → F} {x : EuclideanSpace ℝ (Fin 2)}
    (i : Fin 2) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialXY i (fun y ↦ f y - g y) x = partialXY i f x - partialXY i g x := by
  simp [partialXY_apply, fderiv_fun_sub hf hg]

theorem partialXY_const_smul {f : EuclideanSpace ℝ (Fin 2) → F} {x : EuclideanSpace ℝ (Fin 2)}
    (i : Fin 2) (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    partialXY i (fun y ↦ c • f y) x = c • partialXY i f x := by
  change fderiv ℝ (c • f) x (EuclideanSpace.single i 1) = c • partialXY i f x
  rw [(hf.hasFDerivAt.const_smul c).fderiv]
  simp [partialXY_apply]

theorem partialXY_fun_mul {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (i : Fin 2) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialXY i (fun y ↦ f y * g y) x =
      partialXY i f x * g x + f x * partialXY i g x := by
  simp only [partialXY_apply, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

theorem partialXY_congr_nhds {f g : EuclideanSpace ℝ (Fin 2) → F}
    {x : EuclideanSpace ℝ (Fin 2)} (i : Fin 2) (h : f =ᶠ[𝓝 x] g) :
    partialXY i f x = partialXY i g x := by
  simp [partialXY_apply, h.fderiv_eq]

/-- Partial differentiation reduces `ContDiffAt` regularity by one order. -/
theorem contDiffAt_partialXY {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 2) → F}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ n f x) (hm : m + 1 ≤ n) (i : Fin 2) :
    ContDiffAt ℝ m (partialXY i f) x := by
  let ev : (EuclideanSpace ℝ (Fin 2) →L[ℝ] F) →L[ℝ] F :=
    ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))
  exact ev.contDiff.contDiffAt.comp x (hf.fderiv_right hm)

/-- Schwarz's symmetry for transverse partial derivatives of a `C²` function. -/
theorem partialXY_comm {f : EuclideanSpace ℝ (Fin 2) → F} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin 2) :
    partialXY i (partialXY j f) x = partialXY j (partialXY i f) x := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : ∀ a b : Fin 2, partialXY a (partialXY b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    rw [partialXY_apply, partialXY_def, fderiv_clm_apply hf' (differentiableAt_const _)]
    simp
  rw [h1 i j, h1 j i, (hf.isSymmSndFDerivAt (by simp)).eq]

/-- Transverse Laplacian expressed as the sum of second coordinate partial derivatives. -/
theorem laplacian_eq_sum_partialXY {f : EuclideanSpace ℝ (Fin 2) → F}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = partialXY 0 (partialXY 0 f) x + partialXY 1 (partialXY 1 f) x := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hf',
    Fin.sum_univ_two]
  simp [partialXY_def, EuclideanSpace.basisFun_apply]

/-- Relates the 3D Laplacian $\Delta u$ at `joinSpace3 x z` to the transverse 2D Laplacian
$\Delta_{\vx} u$ plus the second longitudinal derivative $\partial_{zz} u$. -/
theorem laplacian_joinSpace3 {u : EuclideanSpace ℝ (Fin 3) → F}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hu : ContDiffAt ℝ 2 u (joinSpace3 x z)) :
    Δ u (joinSpace3 x z) =
      Δ (fun y ↦ u (joinSpace3 y z)) x +
        deriv (fun s ↦ deriv (fun t ↦ u (joinSpace3 x t)) s) z := by
  have huf : DifferentiableAt ℝ (fderiv ℝ u) (joinSpace3 x z) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let Lxy : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    joinSpace3Equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ ℝ)
  let Lz : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    joinSpace3Equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ ℝ)
  have hLxy (y : EuclideanSpace ℝ (Fin 2)) : Lxy y = joinSpace3 y 0 := rfl
  have hLz (t : ℝ) : Lz t = joinSpace3 0 t := rfl
  have hLxy_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u (joinSpace3 y z) := by
    have hcont : ContinuousAt (fun y ↦ joinSpace3 y z) x :=
      (joinSpace3Equiv.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    exact hcont.eventually ((hu.eventually (by simp)).mono fun q hq ↦
      hq.differentiableAt (by simp))
  have huxy : ContDiffAt ℝ 2 (fun y ↦ u (joinSpace3 y z)) x :=
    hu.comp x (joinSpace3Equiv.contDiff.contDiffAt.comp x
      (contDiffAt_id.prodMk contDiffAt_const))
  have huxy' : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u (joinSpace3 y z))) x :=
    (huxy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hxy_term : ∀ i : Fin 2,
      fderiv ℝ (fun p ↦ fderiv ℝ u p (EuclideanSpace.basisFun (Fin 3) ℝ (Fin.castSucc i)))
        (joinSpace3 x z) (EuclideanSpace.basisFun (Fin 3) ℝ (Fin.castSucc i)) =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ u (joinSpace3 w z)) y
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) x (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    intro i
    have hbi : EuclideanSpace.basisFun (Fin 3) ℝ (Fin.castSucc i) =
        Lxy (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      ext k; fin_cases i <;> fin_cases k <;> simp [Lxy, EuclideanSpace.basisFun_apply]
    have hinner : (fun y ↦ fderiv ℝ (fun w ↦ u (joinSpace3 w z)) y
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ u (joinSpace3 y z) (Lxy (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
      filter_upwards [hLxy_diff] with y hy
      have hcomp : HasFDerivAt (fun w ↦ u (joinSpace3 w z))
          ((fderiv ℝ u (joinSpace3 y z)).comp Lxy) y := by
        have haff : HasFDerivAt (fun w ↦ joinSpace3 w z) Lxy y := by
          have : (fun w ↦ joinSpace3 w z) = fun w ↦ Lxy w + joinSpace3 0 z := by
            ext w k; fin_cases k <;> simp [Lxy]
          rw [this]
          exact Lxy.hasFDerivAt.add_const (joinSpace3 0 z)
        exact hy.hasFDerivAt.comp y haff
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have houter : HasFDerivAt (fun y ↦ joinSpace3 y z) Lxy x := by
      have : (fun w ↦ joinSpace3 w z) = fun w ↦ Lxy w + joinSpace3 0 z := by
        ext w k; fin_cases k <;> simp [Lxy]
      rw [this]
      exact Lxy.hasFDerivAt.add_const (joinSpace3 0 z)
    have hdiff_u_dir : DifferentiableAt ℝ
        (fun p ↦ fderiv ℝ u p (Lxy (EuclideanSpace.basisFun (Fin 2) ℝ i)))
        (joinSpace3 x z) :=
      huf.clm_apply (differentiableAt_const _)
    have hcomp' := hdiff_u_dir.hasFDerivAt.comp x houter
    change HasFDerivAt
        (fun y ↦ fderiv ℝ u (joinSpace3 y z) (Lxy (EuclideanSpace.basisFun (Fin 2) ℝ i)))
        ((fderiv ℝ (fun p ↦ fderiv ℝ u p (Lxy (EuclideanSpace.basisFun (Fin 2) ℝ i)))
          (joinSpace3 x z)).comp Lxy) x at hcomp'
    rw [hbi, hinner.fderiv_eq, hcomp'.fderiv]
    simp
  have hz_diff : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ u (joinSpace3 x t) := by
    have hcont : ContinuousAt (fun t ↦ joinSpace3 x t) z :=
      (joinSpace3Equiv.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    exact hcont.eventually ((hu.eventually (by simp)).mono fun q hq ↦
      hq.differentiableAt (by simp))
  have hz_term :
      fderiv ℝ (fun p ↦ fderiv ℝ u p (EuclideanSpace.basisFun (Fin 3) ℝ 2))
        (joinSpace3 x z) (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      deriv (fun s ↦ deriv (fun t ↦ u (joinSpace3 x t)) s) z := by
    have h2 : EuclideanSpace.basisFun (Fin 3) ℝ 2 = Lz 1 := by
      ext k; fin_cases k <;> simp [Lz, EuclideanSpace.basisFun_apply]
    have hinner : (fun s ↦ deriv (fun t ↦ u (joinSpace3 x t)) s) =ᶠ[𝓝 z]
        fun s ↦ fderiv ℝ u (joinSpace3 x s) (Lz 1) := by
      filter_upwards [hz_diff] with s hs
      have haff : HasDerivAt (fun t ↦ joinSpace3 x t) (Lz 1) s := by
        have : (fun t ↦ joinSpace3 x t) = fun t ↦ joinSpace3 x 0 + Lz t := by
          ext t k; fin_cases k <;> simp [Lz]
        rw [this]
        simpa using (Lz.hasFDerivAt.hasDerivAt).const_add (joinSpace3 x 0)
      exact (hs.hasFDerivAt.comp_hasDerivAt s haff).deriv
    have houter : HasDerivAt (fun s ↦ joinSpace3 x s) (Lz 1) z := by
      have : (fun t ↦ joinSpace3 x t) = fun t ↦ joinSpace3 x 0 + Lz t := by
        ext t k; fin_cases k <;> simp [Lz]
      rw [this]
      simpa using (Lz.hasFDerivAt.hasDerivAt).const_add (joinSpace3 x 0)
    have hdiff_z : DifferentiableAt ℝ (fun p ↦ fderiv ℝ u p (Lz 1)) (joinSpace3 x z) :=
      huf.clm_apply (differentiableAt_const _)
    have hcomp' := hdiff_z.hasFDerivAt.comp_hasDerivAt z houter
    change HasDerivAt (fun s ↦ fderiv ℝ u (joinSpace3 x s) (Lz 1))
        ((fderiv ℝ (fun p ↦ fderiv ℝ u p (Lz 1)) (joinSpace3 x z)) (Lz 1)) z at hcomp'
    rw [h2, hinner.deriv_eq, hcomp'.deriv]
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) huf,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) huxy',
    Fin.sum_univ_three, Fin.sum_univ_two]
  rw [← hxy_term 0, ← hxy_term 1, ← hz_term]
  rfl

/-- Pointwise transverse divergence $\nabla_{\vx} \cdot u(\vx) = \mathrm{tr}(D u(\vx))$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def divXY (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ u x : _ →ₗ[ℝ] _)

theorem divXY_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    divXY u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ u x : _ →ₗ[ℝ] _) := rfl

/-- Leibniz product rule for transverse divergence:
$\nabla_{\vx} \cdot (f u) = f \nabla_{\vx} \cdot u + \nabla_{\vx} f \cdot u$. -/
theorem divXY_smul {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    divXY (fun y ↦ f y • u y) x = f x * divXY u x + ⟪∇ f x, u x⟫_ℝ := by
  rw [divXY_def, TauCeti.trace_fderiv_smul hf hu, divXY_def, inner_gradient_left]

/-- Divergence of the transverse gradient equals the transverse Laplacian:
$\nabla_{\vx} \cdot (\nabla_{\vx} f) = \Delta_{\vx} f$. -/
theorem divXY_gradient_eq_laplacian {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    divXY (∇ f) x = Δ f x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ (∇ f) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
      |>.differentiableAt.comp x hfd)
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [divXY_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : HasFDerivAt (fun y ↦ ⟪b i, ∇ f y⟫_ℝ)
      ((innerSL ℝ (b i)).comp (fderiv ℝ (∇ f) x)) x :=
    (innerSL ℝ (b i)).hasFDerivAt.comp x hgd.hasFDerivAt
  have hfun : (fun y ↦ fderiv ℝ f y (b i)) = fun y ↦ ⟪b i, ∇ f y⟫_ℝ := by
    ext y; rw [real_inner_comm, inner_gradient_left]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply, hfun, hinner.fderiv]
  simp

/-- Coordinate sum formula for `divXY` at a differentiability point. -/
theorem divXY_eq_sum_partialXY {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) :
    divXY u x = partialXY 0 (fun y ↦ u y 0) x + partialXY 1 (fun y ↦ u y 1) x := by
  rw [divXY_def,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.trace, Fin.sum_univ_two]
  have hterm : ∀ i : Fin 2,
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ u x : _ →ₗ[ℝ] _) i i =
      partialXY i (fun y ↦ u y i) x := fun i ↦ by
    have hcomp : HasFDerivAt (fun y ↦ u y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ u x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, partialXY_apply, hcomp.fderiv]
    simp [EuclideanSpace.single]
  simp only [Matrix.diag_apply, hterm]

/-- Longitudinal derivative $\partial_z f(\vx, z)$ with respect to the propagation axis $z$. -/
def derivZ (f : EuclideanSpace ℝ (Fin 2) → ℝ → F) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : F :=
  deriv (f x) z

theorem derivZ_def (f : EuclideanSpace ℝ (Fin 2) → ℝ → F) (x : EuclideanSpace ℝ (Fin 2))
    (z : ℝ) : derivZ f x z = deriv (f x) z := rfl

@[simp, grind =]
theorem derivZ_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ → F) (x : EuclideanSpace ℝ (Fin 2))
    (z : ℝ) : derivZ f x z = deriv (f x) z := rfl

/-- Second longitudinal derivative $\partial_{zz} f(\vx, z)$ with respect to $z$. -/
def derivZZ (f : EuclideanSpace ℝ (Fin 2) → ℝ → F) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : F :=
  deriv (derivZ f x) z

theorem derivZZ_def (f : EuclideanSpace ℝ (Fin 2) → ℝ → F) (x : EuclideanSpace ℝ (Fin 2))
    (z : ℝ) : derivZZ f x z = deriv (fun s ↦ deriv (f x) s) z := rfl

@[simp, grind =]
theorem derivZZ_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ → F) (x : EuclideanSpace ℝ (Fin 2))
    (z : ℝ) : derivZZ f x z = deriv (fun s ↦ deriv (f x) s) z := rfl

end DifferentialOperators

/-! ### 4. Governing Equations (Wave, Helmholtz, Paraxial, TIE, TPE) -/

section Equations

/-- The scalar wave equation $\frac{n^2}{c^2} u_{tt}(\vx, z, t) - \Delta u(\vx, z, t) = 0$ at
`(p, t)`. -/
def SolvesWaveEqAt (n c : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  ((n ^ 2 / c ^ 2 : ℝ) : ℂ) * deriv (fun s ↦ deriv (u p) s) t - Δ (fun q ↦ u q t) p = 0

theorem solvesWaveEqAt_iff (n c : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    SolvesWaveEqAt n c u p t ↔
      ((n ^ 2 / c ^ 2 : ℝ) : ℂ) * deriv (fun s ↦ deriv (u p) s) t - Δ (fun q ↦ u q t) p = 0 :=
  Iff.rfl

/-- The time-harmonic (monochromatic) wave $u(p, t) = u_0(p) \exp(i \omega_0 t)$. -/
def timeHarmonicWave (ω₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℂ :=
  u₀ p * Complex.exp (Complex.I * (ω₀ * t : ℝ))

theorem timeHarmonicWave_def (ω₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    timeHarmonicWave ω₀ u₀ p t = u₀ p * Complex.exp (Complex.I * (ω₀ * t : ℝ)) := rfl

/-- The Helmholtz equation $\Delta u_0 + k^2 u_0 = 0$ at `p`. -/
def SolvesHelmholtzAt (k : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  Δ u₀ p + ((k ^ 2 : ℝ) : ℂ) * u₀ p = 0

theorem solvesHelmholtzAt_iff (k : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    SolvesHelmholtzAt k u₀ p ↔ Δ u₀ p + ((k ^ 2 : ℝ) : ℂ) * u₀ p = 0 := Iff.rfl

/-- The paraxial envelope ansatz $u_0(\vx, z) = A(\vx, z) \exp(-i k z)$. -/
def paraxialAnsatz (k : ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  A (splitSpace3XY p) (p 2) * Complex.exp (-Complex.I * (k * p 2 : ℝ))

theorem paraxialAnsatz_def (k : ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    paraxialAnsatz k A p =
      A (splitSpace3XY p) (p 2) * Complex.exp (-Complex.I * (k * p 2 : ℝ)) := rfl

@[simp]
theorem paraxialAnsatz_joinSpace3 (k : ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    paraxialAnsatz k A (joinSpace3 x z) =
      A x z * Complex.exp (-Complex.I * (k * z : ℝ)) := by
  simp [paraxialAnsatz_def]

/-- The exact reduced Helmholtz equation $\Delta_{\vx} A + A_{zz} - 2 i k A_z = 0$ at `(x, z)`. -/
def SolvesFullParaxialAt (k : ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : Prop :=
  Δ (fun y ↦ A y z) x + derivZZ A x z - 2 * Complex.I * (k : ℂ) * derivZ A x z = 0

theorem solvesFullParaxialAt_iff (k : ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesFullParaxialAt k A x z ↔
      Δ (fun y ↦ A y z) x + derivZZ A x z - 2 * Complex.I * (k : ℂ) * derivZ A x z = 0 :=
  Iff.rfl

/-- The paraxial Helmholtz equation $\Delta_{\vx} A - 2 i k A_z = 0$ at `(x, z)`. -/
def SolvesParaxialHelmholtzAt (k : ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : Prop :=
  Δ (fun y ↦ A y z) x - 2 * Complex.I * (k : ℂ) * derivZ A x z = 0

theorem solvesParaxialHelmholtzAt_iff (k : ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesParaxialHelmholtzAt k A x z ↔
      Δ (fun y ↦ A y z) x - 2 * Complex.I * (k : ℂ) * derivZ A x z = 0 :=
  Iff.rfl

/-- Complex wave in polar representation $A(\vx, z) = \sqrt{I(\vx, z)} \exp(i \phi(\vx, z))$. -/
def polarWave (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℂ :=
  (Real.sqrt (I x z) : ℂ) * Complex.exp (Complex.I * (φ x z : ℂ))

theorem polarWave_def (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    polarWave I φ x z = (Real.sqrt (I x z) : ℂ) * Complex.exp (Complex.I * (φ x z : ℂ)) := rfl

/-- The normalized transverse Laplacian of amplitude,
$\hat{I}(\vx, z) = \frac{\Delta_{\vx} \sqrt{I}(\vx, z)}{\sqrt{I}(\vx, z)}$.
Outside `{I > 0}`, Mathlib's totalized division returns `0`; callers require `0 < I x z`. -/
def intensityHat (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  Δ (fun y ↦ Real.sqrt (I y z)) x / Real.sqrt (I x z)

theorem intensityHat_def (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    intensityHat I x z = Δ (fun y ↦ Real.sqrt (I y z)) x / Real.sqrt (I x z) := rfl

/-- The Transport of Intensity Equation (TIE):
$\nabla_{\vx} \cdot [I(\vx, z) \nabla_{\vx} \phi(\vx, z)] = k I_z(\vx, z)$. -/
def SolvesTIEAt (k : ℝ) (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : Prop :=
  divXY (fun y ↦ I y z • ∇ (fun w ↦ φ w z) y) x = k * derivZ I x z

theorem solvesTIEAt_iff (k : ℝ) (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTIEAt k I φ x z ↔
      divXY (fun y ↦ I y z • ∇ (fun w ↦ φ w z) y) x = k * derivZ I x z :=
  Iff.rfl

/-- Teague's auxiliary Poisson equation $\Delta_{\vx} \psi(\vx, z) = k I_z(\vx, z)$. -/
def SolvesTeaguePoissonAt (k : ℝ) (I ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : Prop :=
  Δ (fun y ↦ ψ y z) x = k * derivZ I x z

theorem solvesTeaguePoissonAt_iff (k : ℝ) (I ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTeaguePoissonAt k I ψ x z ↔ Δ (fun y ↦ ψ y z) x = k * derivZ I x z :=
  Iff.rfl

/-- The Transport of Phase Equation (TPE):
$2 k \phi_z(\vx, z) - \|\nabla_{\vx} \phi(\vx, z)\|^2 = -\hat{I}(\vx, z)$. -/
def SolvesTPEAt (k : ℝ) (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : Prop :=
  2 * k * derivZ φ x z - ‖∇ (fun y ↦ φ y z) x‖ ^ 2 = -intensityHat I x z

theorem solvesTPEAt_iff (k : ℝ) (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTPEAt k I φ x z ↔
      2 * k * derivZ φ x z - ‖∇ (fun y ↦ φ y z) x‖ ^ 2 = -intensityHat I x z :=
  Iff.rfl

/-! ### 5. Sanity Checks on Constant Fields -/

theorem solvesHelmholtzAt_zero (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    SolvesHelmholtzAt k 0 p := by
  rw [solvesHelmholtzAt_iff, show (0 : EuclideanSpace ℝ (Fin 3) → ℂ) = fun _ ↦ 0 from rfl,
    InnerProductSpace.laplacian_const]
  simp

theorem solvesTIEAt_const (k : ℝ) (c d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTIEAt k (fun _ _ ↦ c) (fun _ _ ↦ d) x z := by
  simp [solvesTIEAt_iff, divXY_def]

theorem solvesTPEAt_const (k : ℝ) (c d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTPEAt k (fun _ _ ↦ c) (fun _ _ ↦ d) x z := by
  simp [solvesTPEAt_iff, intensityHat_def]

end Equations

end Papers.arxiv_2406_14143
