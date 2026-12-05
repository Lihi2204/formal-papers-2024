module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alcántara-Ávila, Luis Miguel
   García-Raffi, Sergio Hoyas, Martin Oberlack, "Validation of symmetry-induced high moment
   velocity and temperature scaling laws in a turbulent channel flow", arXiv:2401.16047 (v1),
   https://arxiv.org/abs/2401.16047v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16047.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Lie Symmetries of Governing Equations and the MPC Hierarchy

Formalization of Section 3 (`thermal_symmetries_review.tex:252-420`) of Alcántara-Ávila,
García-Raffi, Hoyas, and Oberlack (`arXiv:2401.16047v1`): PDE symmetries, 1-parameter Lie
groups, invariant surfaces, Euler/Navier–Stokes/energy scalings, and MPC symmetries/generators.

## Main declarations

* Section 3.1–3.2: `IsSymmetryOf`, `LieGroupAction1P`, `LieGroupAction1P.littleO_infinitesimal`,
  `infinitesimalGen`, `infinitesimalGen_invariantSurface_iff`,
  `hasDerivAt_characteristic_of_invariantSurface`, `invariant_const_along_characteristic`.
* Section 3.3: `eulerSpaceScale`, `eulerTimeScale`, `fluidScale`, `tempTransform`, `tempScale`,
  `isClassicalChannelSystem_fluidScale`, `MPCGroupParams`, `mpcTransform`, `IsRegularMPC`,
  `isMPCSolution_mpcTransform`, `mpcInfinitesimal_eq_deriv`.

## Formalization Notes

* None in Section 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16047

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace MeasureTheory Set TauCeti.PDE
open PaperLib.PDE
open scoped Gradient Laplacian Topology

/-! ### 1. PDE symmetries, one-parameter Lie groups, and invariant surfaces -/

section AbstractLieSymmetry

/-- A transformation `T : Sol → Sol` is a symmetry of `P : Sol → Prop` iff `P s ↔ P (T s)`. -/
def IsSymmetryOf {Sol : Type*} (P : Sol → Prop) (T : Sol → Sol) : Prop := ∀ s, P s ↔ P (T s)

/-- Unfolding lemma for `IsSymmetryOf`. -/
lemma isSymmetryOf_def {Sol : Type*} (P : Sol → Prop) (T : Sol → Sol) :
    IsSymmetryOf P T = (∀ s, P s ↔ P (T s)) := by rfl

/-- Characterization of `IsSymmetryOf`. -/
@[simp, grind =] lemma isSymmetryOf_iff {Sol : Type*} {P : Sol → Prop} {T : Sol → Sol} :
    IsSymmetryOf P T ↔ ∀ s, P s ↔ P (T s) := by exact Iff.rfl

/-- The identity map is a symmetry of every PDE predicate. -/
theorem isSymmetryOf_id {Sol : Type*} (P : Sol → Prop) : IsSymmetryOf P id := fun _ ↦ Iff.rfl

/-- Composition of symmetries is a symmetry. -/
theorem IsSymmetryOf.comp {Sol : Type*} {P : Sol → Prop} {T₁ T₂ : Sol → Sol}
    (h₁ : IsSymmetryOf P T₁) (h₂ : IsSymmetryOf P T₂) : IsSymmetryOf P (T₁ ∘ T₂) :=
  fun s ↦ (h₂ s).trans (h₁ (T₂ s))

/-- One-parameter Lie group action of `(ℝ, +)` on `α`: `g 0 = id`, `g (ε₁+ε₂) = g ε₁ ∘ g ε₂`. -/
structure LieGroupAction1P (α : Type*) where
  /-- Action map `ε ↦ a ↦ g ε a`. -/
  toFun : ℝ → α → α
  /-- Identity element at `ε = 0`. -/
  map_zero' : ∀ a, toFun 0 a = a
  /-- Additive group law `g (ε₁ + ε₂) = g ε₁ ∘ g ε₂`. -/
  map_add' : ∀ ε₁ ε₂ a, toFun (ε₁ + ε₂) a = toFun ε₁ (toFun ε₂ a)

instance {α : Type*} : CoeFun (LieGroupAction1P α) (fun _ ↦ ℝ → α → α) :=
  ⟨LieGroupAction1P.toFun⟩

/-- Definitional evaluation at parameter `0`. -/
@[simp, grind =] theorem LieGroupAction1P.map_zero {α : Type*} (g : LieGroupAction1P α)
    (a : α) : g 0 a = a := g.map_zero' a

/-- Additive composition law for a one-parameter Lie group action. -/
@[simp, grind =] theorem LieGroupAction1P.map_add {α : Type*} (g : LieGroupAction1P α)
    (ε₁ ε₂ : ℝ) (a : α) : g (ε₁ + ε₂) a = g ε₁ (g ε₂ a) := g.map_add' ε₁ ε₂ a

/-- Inverse property `g (-ε) (g ε a) = a` for a one-parameter Lie group action. -/
@[simp] theorem LieGroupAction1P.map_neg_map {α : Type*} (g : LieGroupAction1P α)
    (ε : ℝ) (a : α) : g (-ε) (g ε a) = a := by rw [← g.map_add, neg_add_cancel, g.map_zero]

/-- Right inverse property `g ε (g (-ε) a) = a`. -/
@[simp] theorem LieGroupAction1P.map_map_neg {α : Type*} (g : LieGroupAction1P α)
    (ε : ℝ) (a : α) : g ε (g (-ε) a) = a := by rw [← g.map_add, add_neg_cancel, g.map_zero]

/-- Forward invariance for every parameter `ε` implies two-way symmetry for every `g ε`. -/
theorem LieGroupAction1P.isSymmetryOf_of_forward {Sol : Type*} (g : LieGroupAction1P Sol)
    {P : Sol → Prop} (h : ∀ ε s, P s → P (g ε s)) (ε : ℝ) : IsSymmetryOf P (g ε) :=
  fun s ↦ ⟨h ε s, fun hs ↦ by simpa using h (-ε) (g ε s) hs⟩

/-- First-order infinitesimal Taylor approximation at `ε = 0`: `g ε z = z + ε • ξ(z) + o(ε)`. -/
theorem LieGroupAction1P.littleO_infinitesimal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : LieGroupAction1P E) (z : E)
    (hd : DifferentiableAt ℝ (fun ε ↦ g ε z) 0) :
    (fun ε : ℝ ↦ g ε z - (z + ε • deriv (fun s ↦ g s z) 0)) =o[𝓝 0] (fun ε : ℝ ↦ ε) := by
  simpa [g.map_zero, sub_add_eq_sub_sub] using hasDerivAt_iff_isLittleO_nhds_zero.mp hd.hasDerivAt

end AbstractLieSymmetry

section InvariantSurface

/-- Infinitesimal generator `X(Φ)(x,y) = ∑ ξ_i ∂_{x_i} Φ + ∑ η_j ∂_{y_j} Φ`. -/
def infinitesimalGen {d l : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → (Fin d → ℝ))
    (η : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → (Fin l → ℝ))
    (Φ : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin l → ℝ) : ℝ :=
  (∑ i : Fin d, ξ x y i * fderiv ℝ (fun x' ↦ Φ x' y) x (single i 1)) +
  (∑ j : Fin l, η x y j * fderiv ℝ (fun y' ↦ Φ x y') y (Pi.single j 1))

/-- Definitional formula for `infinitesimalGen`. -/
lemma infinitesimalGen_def {d l : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → (Fin d → ℝ))
    (η : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → (Fin l → ℝ))
    (Φ : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (y : Fin l → ℝ) :
    infinitesimalGen ξ η Φ x y =
      (∑ i : Fin d, ξ x y i * fderiv ℝ (fun x' ↦ Φ x' y) x (single i 1)) +
      (∑ j : Fin l, η x y j * fderiv ℝ (fun y' ↦ Φ x y') y (Pi.single j 1)) := by rfl

/-- Evaluation formula for `infinitesimalGen`. -/
@[simp, grind =] lemma infinitesimalGen_apply {d l : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → (Fin d → ℝ))
    (η : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → (Fin l → ℝ))
    (Φ : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (y : Fin l → ℝ) :
    infinitesimalGen ξ η Φ x y =
      (∑ i : Fin d, ξ x y i * fderiv ℝ (fun x' ↦ Φ x' y) x (single i 1)) +
      (∑ j : Fin l, η x y j * fderiv ℝ (fun y' ↦ Φ x y') y (Pi.single j 1)) := by rfl

private lemma fderiv_graph_sub_y {d l : ℕ} (Ψ : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin l → ℝ) (m j : Fin l) :
    fderiv ℝ (fun y' : Fin l → ℝ ↦ y' m - Ψ x m) y (Pi.single j (1 : ℝ)) =
      (Pi.single j (1 : ℝ) : Fin l → ℝ) m := by
  let L : (Fin l → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) m
  change fderiv ℝ (fun y' ↦ L y' - Ψ x m) y (Pi.single j 1) = _
  rw [fderiv_sub_const, L.fderiv]; rfl

/-- **Invariant surface characterization**: `X(y_m - Ψ_m) = 0` iff `∑ ξ_i ∂_{x_i} Ψ_m = η_m`. -/
theorem infinitesimalGen_invariantSurface_iff {d l : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → (Fin d → ℝ))
    (η : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → (Fin l → ℝ))
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    (∀ m : Fin l, infinitesimalGen ξ η (fun x' y' ↦ y' m - Ψ x' m) x (Ψ x) = 0) ↔
      ∀ m : Fin l,
        ∑ i : Fin d, ξ x (Ψ x) i * fderiv ℝ (fun x' ↦ Ψ x' m) x (single i 1) =
          η x (Ψ x) m := by
  refine forall_congr' fun m ↦ ?_; rw [infinitesimalGen_apply]
  have hx : (∑ i : Fin d, ξ x (Ψ x) i * fderiv ℝ (fun x' ↦ Ψ x m - Ψ x' m) x (single i 1)) =
      -(∑ i : Fin d, ξ x (Ψ x) i * fderiv ℝ (fun x' ↦ Ψ x' m) x (single i 1)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_const_sub (Ψ x m)]; simp
  have hy : (∑ j : Fin l,
      η x (Ψ x) j * fderiv ℝ (fun y' ↦ y' m - Ψ x m) (Ψ x) (Pi.single j (1 : ℝ))) =
      η x (Ψ x) m := by simp_rw [fderiv_graph_sub_y, Pi.single_apply]; simp
  rw [hx, hy, neg_add_eq_zero, eq_comm]

private lemma hasDerivAt_eucl_of_coord {d : ℕ} {xCurve : ℝ → EuclideanSpace ℝ (Fin d)}
    {v : Fin d → ℝ} {s : ℝ} (hx : ∀ i : Fin d, HasDerivAt (fun τ ↦ xCurve τ i) (v i) s) :
    HasDerivAt xCurve (∑ i : Fin d, v i • single i (1 : ℝ)) s := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hx i).smul_const (single i (1 : ℝ))
  rwa [show (fun τ ↦ ∑ i : Fin d, xCurve τ i • single i (1 : ℝ)) = xCurve from
    by ext τ j; simp [Pi.single_apply]] at hsum

/-- **Method of characteristics (forward)**: if `Ψ` solves the invariant surface PDE and
`xCurve` solves `dx_i/ds = ξ_i(x, Ψ(x))` at `s`, then `dy_m/ds = η_m(x, y)` at `s`. -/
theorem hasDerivAt_characteristic_of_invariantSurface {d l : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → (Fin d → ℝ))
    (η : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → (Fin l → ℝ))
    {Ψ : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ)}
    {xCurve : ℝ → EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ (xCurve s))
    (hx : ∀ i : Fin d, HasDerivAt (fun τ ↦ xCurve τ i) (ξ (xCurve s) (Ψ (xCurve s)) i) s)
    (hpde : ∀ m : Fin l,
      ∑ i : Fin d,
        ξ (xCurve s) (Ψ (xCurve s)) i * fderiv ℝ (fun x' ↦ Ψ x' m) (xCurve s) (single i 1) =
        η (xCurve s) (Ψ (xCurve s)) m) :
    ∀ m : Fin l,
      HasDerivAt (fun τ ↦ Ψ (xCurve τ) m) (η (xCurve s) (Ψ (xCurve s)) m) s := by
  intro m
  have hcomp := (show DifferentiableAt ℝ (fun x' ↦ Ψ x' m) (xCurve s) from
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) m).differentiableAt.comp
      (xCurve s) hΨ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_eucl_of_coord hx)
  rw [map_sum] at hcomp
  rwa [show (∑ i : Fin d, (fderiv ℝ (fun x' ↦ Ψ x' m) (xCurve s))
        (ξ (xCurve s) (Ψ (xCurve s)) i • single i 1)) = η (xCurve s) (Ψ (xCurve s)) m from by
    rw [← hpde m]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]] at hcomp

/-- **Invariants are constant along characteristic curves** when `X(J) = 0` on convex `I`. -/
theorem invariant_const_along_characteristic {d l : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → (Fin d → ℝ))
    (η : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → (Fin l → ℝ))
    {J : EuclideanSpace ℝ (Fin d) → (Fin l → ℝ) → ℝ}
    {xCurve : ℝ → EuclideanSpace ℝ (Fin d)} {yCurve : ℝ → (Fin l → ℝ)}
    {I : Set ℝ} (hI : Convex ℝ I)
    (hJ : ∀ s ∈ I, DifferentiableAt ℝ (Function.uncurry J) (xCurve s, yCurve s))
    (hx : ∀ s ∈ I, ∀ i : Fin d,
      HasDerivAt (fun τ ↦ xCurve τ i) (ξ (xCurve s) (yCurve s) i) s)
    (hy : ∀ s ∈ I, ∀ j : Fin l,
      HasDerivAt (fun τ ↦ yCurve τ j) (η (xCurve s) (yCurve s) j) s)
    (hinv : ∀ s ∈ I, infinitesimalGen ξ η J (xCurve s) (yCurve s) = 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    J (xCurve s₁) (yCurve s₁) = J (xCurve s₂) (yCurve s₂) := by
  have hderiv : ∀ s ∈ I, HasDerivAt (fun τ ↦ J (xCurve τ) (yCurve τ)) 0 s := by
    intro s hs
    have hcomp := (hJ s hs).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_eucl_of_coord (hx s hs)).prodMk (hasDerivAt_pi.mpr (hy s hs)))
    have hfst (v) : fderiv ℝ (fun x' ↦ J x' (yCurve s)) (xCurve s) v =
        fderiv ℝ (Function.uncurry J) (xCurve s, yCurve s) (v, 0) :=
      congr_arg (· v) ((hJ s hs).hasFDerivAt.comp (xCurve s)
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (xCurve s) (yCurve s))).fderiv
    have hsnd (w) : fderiv ℝ (fun y' ↦ J (xCurve s) y') (yCurve s) w =
        fderiv ℝ (Function.uncurry J) (xCurve s, yCurve s) (0, w) :=
      congr_arg (· w) ((hJ s hs).hasFDerivAt.comp (yCurve s)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (xCurve s) (yCurve s))).fderiv
    have hzero : fderiv ℝ (Function.uncurry J) (xCurve s, yCurve s)
        (∑ i : Fin d, ξ (xCurve s) (yCurve s) i • single i 1, η (xCurve s) (yCurve s)) = 0 := by
      rw [show (∑ i : Fin d, ξ (xCurve s) (yCurve s) i • single i (1 : ℝ),
            η (xCurve s) (yCurve s)) =
          (∑ i : Fin d, ξ (xCurve s) (yCurve s) i • (single i (1 : ℝ), (0 : Fin l → ℝ))) +
          ∑ j : Fin l, η (xCurve s) (yCurve s) j • ((0 : EuclideanSpace ℝ (Fin d)),
            (Pi.single j (1 : ℝ) : Fin l → ℝ)) by
          apply Prod.ext <;> [simp [Prod.fst_sum]; (ext m; simp [Prod.snd_sum, Pi.single_apply])],
        map_add, map_sum, map_sum]
      simp_rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← hfst, ← hsnd]; exact hinv s hs
    rwa [hzero] at hcomp
  simpa [sub_eq_zero, eq_comm] using hI.norm_image_sub_le_of_norm_fderiv_le' (φ := 0) (C := 0)
    (fun s hs ↦ (hderiv s hs).differentiableAt)
    (fun s hs ↦ by simp [(hderiv s hs).hasFDerivAt.fderiv]) hs₁ hs₂

end InvariantSurface

/-! ### 2. Symmetries of the Euler, Navier–Stokes, and thermal energy equations -/

section GoverningSymmetries

/-- Spatial scaling transformation `T_{Sx}` of `(u, p, theta)`. -/
def eulerSpaceScale (aSx : ℝ) (u : Vec3 → ℝ → Vec3) (p theta : Vec3 → ℝ → ℝ) :
    (Vec3 → ℝ → Vec3) × (Vec3 → ℝ → ℝ) × (Vec3 → ℝ → ℝ) :=
  (fun x t ↦ Real.exp aSx • u (Real.exp (-aSx) • x) t,
   fun x t ↦ Real.exp (2 * aSx) * p (Real.exp (-aSx) • x) t,
   fun x t ↦ theta (Real.exp (-aSx) • x) t)

/-- Temporal scaling transformation `T_{St}` of `(u, p, theta)`. -/
def eulerTimeScale (aSt : ℝ) (u : Vec3 → ℝ → Vec3) (p theta : Vec3 → ℝ → ℝ) :
    (Vec3 → ℝ → Vec3) × (Vec3 → ℝ → ℝ) × (Vec3 → ℝ → ℝ) :=
  (fun x t ↦ Real.exp (-aSt) • u x (Real.exp (-aSt) * t),
   fun x t ↦ Real.exp (-2 * aSt) * p x (Real.exp (-aSt) * t),
   fun x t ↦ theta x (Real.exp (-aSt) * t))

/-- Combined spacetime scaling transformation `T_{Sx} ∘ T_{St}` of `(u, p, theta)`. -/
def fluidScale (aSx aSt : ℝ) (u : Vec3 → ℝ → Vec3) (p theta : Vec3 → ℝ → ℝ) :
    (Vec3 → ℝ → Vec3) × (Vec3 → ℝ → ℝ) × (Vec3 → ℝ → ℝ) :=
  (fun x t ↦ Real.exp (aSx - aSt) • u (Real.exp (-aSx) • x) (Real.exp (-aSt) * t),
   fun x t ↦ Real.exp (2 * (aSx - aSt)) * p (Real.exp (-aSx) • x) (Real.exp (-aSt) * t),
   fun x t ↦ theta (Real.exp (-aSx) • x) (Real.exp (-aSt) * t))

/-- General temperature reparametrization `T_Θ : Θ* = f(Θ)`. -/
def tempTransform (f : ℝ → ℝ) (theta : Vec3 → ℝ → ℝ) : Vec3 → ℝ → ℝ :=
  fun x t ↦ f (theta x t)

/-- Linear temperature scaling `T_{SΘ} : Θ* = exp aTheta * Θ`. -/
def tempScale (aTheta : ℝ) (theta : Vec3 → ℝ → ℝ) : Vec3 → ℝ → ℝ :=
  tempTransform (fun s ↦ Real.exp aTheta * s) theta

/-- Definitional formula for `eulerSpaceScale`. -/
lemma eulerSpaceScale_def (aSx : ℝ) (u : Vec3 → ℝ → Vec3) (p theta : Vec3 → ℝ → ℝ) :
    eulerSpaceScale aSx u p theta = (fun x t ↦ Real.exp aSx • u (Real.exp (-aSx) • x) t,
      fun x t ↦ Real.exp (2 * aSx) * p (Real.exp (-aSx) • x) t,
      fun x t ↦ theta (Real.exp (-aSx) • x) t) := by rfl

/-- Definitional formula for `eulerTimeScale`. -/
lemma eulerTimeScale_def (aSt : ℝ) (u : Vec3 → ℝ → Vec3) (p theta : Vec3 → ℝ → ℝ) :
    eulerTimeScale aSt u p theta = (fun x t ↦ Real.exp (-aSt) • u x (Real.exp (-aSt) * t),
      fun x t ↦ Real.exp (-2 * aSt) * p x (Real.exp (-aSt) * t),
      fun x t ↦ theta x (Real.exp (-aSt) * t)) := by rfl

/-- Definitional formula for `fluidScale`. -/
lemma fluidScale_def (aSx aSt : ℝ) (u : Vec3 → ℝ → Vec3) (p theta : Vec3 → ℝ → ℝ) :
    fluidScale aSx aSt u p theta =
      (fun x t ↦ Real.exp (aSx - aSt) • u (Real.exp (-aSx) • x) (Real.exp (-aSt) * t),
       fun x t ↦ Real.exp (2 * (aSx - aSt)) * p (Real.exp (-aSx) • x) (Real.exp (-aSt) * t),
       fun x t ↦ theta (Real.exp (-aSx) • x) (Real.exp (-aSt) * t)) := by rfl

/-- Definitional formula for `tempTransform`. -/
lemma tempTransform_def (f : ℝ → ℝ) (theta : Vec3 → ℝ → ℝ) :
    tempTransform f theta = fun x t ↦ f (theta x t) := by rfl

/-- Evaluation formula for `tempTransform`. -/
@[simp, grind =] lemma tempTransform_apply (f : ℝ → ℝ) (theta : Vec3 → ℝ → ℝ) (x : Vec3)
    (t : ℝ) : tempTransform f theta x t = f (theta x t) := by rfl

/-- Definitional formula for `tempScale`. -/
lemma tempScale_def (aTheta : ℝ) (theta : Vec3 → ℝ → ℝ) :
    tempScale aTheta theta = fun x t ↦ Real.exp aTheta * theta x t := by rfl

/-- Evaluation formula for `tempScale`. -/
@[simp, grind =] lemma tempScale_apply (aTheta : ℝ) (theta : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    tempScale aTheta theta x t = Real.exp aTheta * theta x t := by rfl

/-- `eulerSpaceScale` is `fluidScale` with `aSt = 0`. -/
@[simp] lemma eulerSpaceScale_eq_fluidScale (aSx : ℝ) (u : Vec3 → ℝ → Vec3)
    (p theta : Vec3 → ℝ → ℝ) : eulerSpaceScale aSx u p theta = fluidScale aSx 0 u p theta := by
  simp [eulerSpaceScale_def, fluidScale_def]

/-- `eulerTimeScale` is `fluidScale` with `aSx = 0`. -/
@[simp] lemma eulerTimeScale_eq_fluidScale (aSt : ℝ) (u : Vec3 → ℝ → Vec3)
    (p theta : Vec3 → ℝ → ℝ) : eulerTimeScale aSt u p theta = fluidScale 0 aSt u p theta := by
  simp [eulerTimeScale_def, fluidScale_def]

/-- `fluidScale 0 0` is the identity. -/
@[simp] lemma fluidScale_zero_zero (u : Vec3 → ℝ → Vec3) (p theta : Vec3 → ℝ → ℝ) :
    fluidScale 0 0 u p theta = (u, p, theta) := by simp [fluidScale_def]

/-- Composition law for `fluidScale`. -/
lemma fluidScale_comp (aSx₁ aSt₁ aSx₂ aSt₂ : ℝ) (u : Vec3 → ℝ → Vec3) (p theta : Vec3 → ℝ → ℝ) :
    fluidScale aSx₁ aSt₁ (fluidScale aSx₂ aSt₂ u p theta).1
      (fluidScale aSx₂ aSt₂ u p theta).2.1 (fluidScale aSx₂ aSt₂ u p theta).2.2 =
      fluidScale (aSx₁ + aSx₂) (aSt₁ + aSt₂) u p theta := by
  simp only [fluidScale_def, smul_smul, ← Real.exp_add, ← mul_assoc,
    show -aSx₂ + -aSx₁ = -(aSx₁ + aSx₂) by ring, show -aSt₂ + -aSt₁ = -(aSt₁ + aSt₂) by ring]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> funext x t <;> dsimp only
  · congr 2; ring
  · rw [show 2 * (aSx₁ - aSt₁) + 2 * (aSx₂ - aSt₂) = 2 * (aSx₁ + aSx₂ - (aSt₁ + aSt₂)) by ring]

private lemma exp_neg_mul_exp (a t : ℝ) : Real.exp (-a) * (Real.exp a * t) = t := by
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private lemma exp_neg_smul_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (x : E) : Real.exp (-a) • (Real.exp a • x) = x := by
  rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

private lemma exp_smul_exp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (x : E) : Real.exp a • (Real.exp (-a) • x) = x := by
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

private lemma mapsTo_exp_neg_smul (aSx : ℝ) (Ω : Set Vec3) :
    MapsTo (fun y : Vec3 ↦ Real.exp (-aSx) • y) ((fun x ↦ Real.exp aSx • x) '' Ω) Ω := by
  rintro y' ⟨y, hy, rfl⟩; dsimp only; rwa [exp_neg_smul_exp]

private lemma laplacian_add_const_left {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (d : F) (x : E) : Δ (fun y ↦ f y + d) x = Δ f x := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
    show fderiv ℝ (fun y ↦ f y + d) = fderiv ℝ f from funext fun y ↦ fderiv_add_const d]

private lemma laplacian_const_smul_left {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (f : E → F) (x : E) : Δ (fun y ↦ c • f y) x = c • Δ f x := by
  by_cases hc : c = 0
  · subst hc; simp
  · have := invertibleOfNonzero hc
    have hf : fderiv ℝ (fun y ↦ c • f y) = fun y ↦ c • fderiv ℝ f y := funext fun y ↦ by
      rw [show (fun z ↦ c • f z) = c • f from rfl, fderiv_const_smul_of_invertible c]
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hf,
      show fderiv ℝ (fun y ↦ c • fderiv ℝ f y) x = c • fderiv ℝ (fderiv ℝ f) x from by
        rw [show (fun y ↦ c • fderiv ℝ f y) = c • fderiv ℝ f from rfl,
          fderiv_const_smul_of_invertible c], map_smul]

private lemma laplacian_affine_scale (c d aSx : ℝ) (ax x : Vec3) (g : Vec3 → ℝ) :
    Δ (fun z ↦ c * g (Real.exp (-aSx) • (z - ax)) + d) (Real.exp aSx • x + ax) =
      c * Real.exp (-2 * aSx) * Δ g x := by
  rw [laplacian_add_const_left]; change Δ (fun y ↦ c • g (Real.exp (-aSx) • (y - ax))) _ = _
  rw [laplacian_const_smul_left,
    show (fun y : Vec3 ↦ g (Real.exp (-aSx) • (y - ax))) =
      fun y ↦ (fun z ↦ g (Real.exp (-aSx) • z)) (y + (-ax)) from
        funext fun y ↦ by simp [sub_eq_add_neg],
    congr_fun (TauCeti.laplacian_comp_add_right (fun z ↦ g (Real.exp (-aSx) • z)) (-ax))
      (Real.exp aSx • x + ax),
    congr_fun (TauCeti.laplacian_comp_smul_right (Real.exp (-aSx)) g) _]
  have hsq : (Real.exp (-aSx)) ^ 2 = Real.exp (-2 * aSx) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp [smul_eq_mul, mul_assoc, exp_neg_smul_exp, hsq]

private lemma fderiv_smul_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c r : ℝ) {f : Vec3 → E} {x : Vec3} (hf : DifferentiableAt ℝ f (r • x)) :
    fderiv ℝ (fun y ↦ c • f (r • y)) x = (c * r) • fderiv ℝ f (r • x) :=
  (((hf.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)).const_smul c).fderiv).trans
    (by ext v; simp [mul_smul])

private lemma deriv_smul_comp_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c τ : ℝ) {f : ℝ → E} {t : ℝ} (hf : DifferentiableAt ℝ f (τ * t)) :
    deriv (fun s ↦ c • f (τ * s)) t = (c * τ) • deriv f (τ * t) := by
  have hs : HasDerivAt (fun s : ℝ ↦ τ * s) τ t := by simpa using (hasDerivAt_id t).const_mul τ
  exact (((hf.hasDerivAt.scomp t hs).const_smul c).deriv).trans (by rw [smul_smul])

private lemma coordDeriv_affine_scale {c d aSx : ℝ} {ax x : Vec3} {g : Vec3 → ℝ}
    (hg : DifferentiableAt ℝ g x) (k : Fin 3) :
    coordDeriv (fun z ↦ c * g (Real.exp (-aSx) • (z - ax)) + d) k (Real.exp aSx • x + ax) =
      (c * Real.exp (-aSx)) * coordDeriv g k x := by
  have hg' : DifferentiableAt ℝ g (Real.exp (-aSx) • (Real.exp aSx • x + ax - ax)) := by
    rwa [add_sub_cancel_right, exp_neg_smul_exp]
  have hfd := (((hg'.hasFDerivAt.comp (Real.exp aSx • x + ax)
    (((hasFDerivAt_id _).sub_const ax).const_smul (Real.exp (-aSx)))).const_mul c).add_const
    d).fderiv
  change fderiv ℝ (fun y ↦ c * g (Real.exp (-aSx) • (y - ax)) + d) _ = _ at hfd
  rw [coordDeriv_apply, coordDeriv_apply, hfd]
  simp [smul_eq_mul, mul_assoc, add_sub_cancel_right, exp_neg_smul_exp]

private lemma timeDeriv_scale_add {c τ d : ℝ} {f : Vec3 → ℝ → ℝ} {x : Vec3} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f x s) (τ * t)) :
    timeDeriv (fun y s ↦ c * f y (τ * s) + d) x t = (c * τ) * timeDeriv f x (τ * t) := by
  have hd := (((hf.hasDerivAt.comp t
    (by simpa using (hasDerivAt_id t).const_mul τ)).const_mul c).add_const d).deriv
  change deriv (fun s ↦ c * f x (τ * s) + d) t = _ at hd
  rw [timeDeriv_apply, timeDeriv_apply, hd]; ring

/-- **Arbitrary reparametrization symmetry of inviscid thermal energy (`T_Θ`)**. -/
theorem isClassicalThermalEnergyOn_tempTransform {I : Set ℝ} {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {u : Vec3 → ℝ → Vec3} {theta : Vec3 → ℝ → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hth : IsClassicalThermalEnergyOn 0 I Ω u theta) :
    IsClassicalThermalEnergyOn 0 I Ω u (tempTransform f theta) := by
  rw [isClassicalThermalEnergyOn_iff]; intro t ht; have hcd := hth.contDiffOn ht
  refine ⟨hf.comp_contDiffOn hcd, fun x hx ↦ ?_⟩
  have hdt := hth.differentiableAt_time ht hx
  have hf_diff : DifferentiableAt ℝ f (theta x t) := (hf.differentiable (by norm_num)) (theta x t)
  have hfx : DifferentiableAt ℝ (fun y ↦ theta y t) x :=
    (hcd.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
  refine ⟨hf_diff.comp t hdt, ?_⟩
  have hspace (k : Fin 3) : coordDeriv (fun y ↦ tempTransform f theta y t) k x =
      deriv f (theta x t) * coordDeriv (fun y ↦ theta y t) k x := by
    have hfd := (hf_diff.hasDerivAt.comp_hasFDerivAt x hfx.hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ tempTransform f theta y t) x = _ at hfd
    rw [coordDeriv_apply, coordDeriv_apply, hfd]; simp [smul_eq_mul]
  have hpde := hth.energy_eq ht hx; simp only [zero_mul, sub_zero] at hpde ⊢
  rw [timeDeriv_apply, show deriv (fun s ↦ tempTransform f theta x s) t =
      deriv f (theta x t) * timeDeriv theta x t by
    rw [timeDeriv_apply]; exact (hf_diff.hasDerivAt.comp t hdt.hasDerivAt).deriv]
  simp_rw [hspace, mul_left_comm (u x t _), ← Finset.mul_sum]; rw [← mul_add, hpde, mul_zero]

/-- **Two-way equivalence for invertible temperature reparametrizations**. -/
theorem isClassicalThermalEnergyOn_tempTransform_iff {I : Set ℝ} {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {u : Vec3 → ℝ → Vec3} {theta : Vec3 → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hgf : ∀ s, g (f s) = s) :
    IsClassicalThermalEnergyOn 0 I Ω u (tempTransform f theta) ↔
      IsClassicalThermalEnergyOn 0 I Ω u theta := by
  refine ⟨fun h ↦ ?_, isClassicalThermalEnergyOn_tempTransform hΩ hf⟩
  simpa [show tempTransform g (tempTransform f theta) = theta by ext x t; simp [hgf]] using
    isClassicalThermalEnergyOn_tempTransform hΩ hg h

/-- **Linear temperature scaling symmetry (`T_{SΘ}`) for arbitrary diffusivity `α`**. -/
theorem isClassicalThermalEnergyOn_tempScale (alpha aTheta : ℝ) {I : Set ℝ} {Ω : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {theta : Vec3 → ℝ → ℝ} :
    IsClassicalThermalEnergyOn alpha I Ω u (tempScale aTheta theta) ↔
      IsClassicalThermalEnergyOn alpha I Ω u theta := by
  have hiff (c : ℝ) (hc : c ≠ 0) (th : Vec3 → ℝ → ℝ)
      (hth : IsClassicalThermalEnergyOn alpha I Ω u th) :
      IsClassicalThermalEnergyOn alpha I Ω u (fun x t ↦ c * th x t) := by
    rw [isClassicalThermalEnergyOn_iff]; intro t ht
    refine ⟨(contDiffOn_const (c := c)).mul (hth.contDiffOn ht), fun x hx ↦ ?_⟩
    have hdt := hth.differentiableAt_time ht hx; refine ⟨hdt.const_mul c, ?_⟩
    have := invertibleOfNonzero hc
    have hfd : fderiv ℝ (fun y ↦ c • th y t) x = c • fderiv ℝ (fun y ↦ th y t) x := by
      rw [show (fun y ↦ c • th y t) = c • (fun y ↦ th y t) from rfl,
        fderiv_const_smul_of_invertible c]
    have hx_eq (k : Fin 3) :
        coordDeriv (fun y ↦ c * th y t) k x = c * coordDeriv (fun y ↦ th y t) k x := by
      rw [coordDeriv_apply, coordDeriv_apply]
      change (fderiv ℝ (fun y ↦ c • th y t) x) (single k 1) = _; rw [hfd, smul_apply, smul_eq_mul]
    rw [timeDeriv_apply, deriv_const_mul c hdt, ← timeDeriv_apply,
      show Δ (fun y ↦ c * th y t) x = c * Δ (fun y ↦ th y t) x by
        simpa [smul_eq_mul] using laplacian_const_smul_left c (fun y ↦ th y t) x]
    simp_rw [hx_eq, mul_left_comm (u x t _), ← Finset.mul_sum]
    linear_combination c * hth.energy_eq ht hx
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa [tempScale_def] using hiff _ (Real.exp_ne_zero _) _ h⟩
  simpa [tempScale_apply, exp_neg_mul_exp] using
    hiff (Real.exp (-aTheta)) (Real.exp_ne_zero _) _ h

private lemma isClassicalThermalEnergyOn_fluidScale_fwd
    {alpha aSx aSt : ℝ} (hα : alpha = 0 ∨ aSt = 2 * aSx)
    {I : Set ℝ} {Ω : Set Vec3} (hΩ : IsOpen Ω) {u : Vec3 → ℝ → Vec3} {theta : Vec3 → ℝ → ℝ}
    (hth : IsClassicalThermalEnergyOn alpha I Ω u theta) :
    IsClassicalThermalEnergyOn alpha
      ((fun t ↦ Real.exp aSt * t) '' I) ((fun x ↦ Real.exp aSx • x) '' Ω)
      (fun x t ↦ Real.exp (aSx - aSt) • u (Real.exp (-aSx) • x) (Real.exp (-aSt) * t))
      (fun x t ↦ theta (Real.exp (-aSx) • x) (Real.exp (-aSt) * t)) := by
  rw [isClassicalThermalEnergyOn_iff]; rintro t' ⟨t, ht, rfl⟩; have hcd := hth.contDiffOn ht
  refine ⟨?_, ?_⟩
  · simp_rw [exp_neg_mul_exp]
    exact hcd.comp (contDiff_id.const_smul (Real.exp (-aSx))).contDiffOn
      (mapsTo_exp_neg_smul aSx Ω)
  rintro x' ⟨x, hx, rfl⟩
  have hdt' : DifferentiableAt ℝ (fun s ↦ theta x s) (Real.exp (-aSt) * (Real.exp aSt * t)) :=
    by rw [exp_neg_mul_exp]; exact hth.differentiableAt_time ht hx
  refine ⟨?_, ?_⟩
  · simp_rw [exp_neg_smul_exp]
    exact hdt'.comp _ ((differentiableAt_id (𝕜 := ℝ)).const_mul (Real.exp (-aSt)))
  simp only [PiLp.smul_apply, smul_eq_mul, exp_neg_smul_exp, exp_neg_mul_exp]
  have hfx : DifferentiableAt ℝ (fun y ↦ theta y t) x :=
    (hcd.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
  have htime : timeDeriv (fun y s ↦ theta (Real.exp (-aSx) • y) (Real.exp (-aSt) * s))
      (Real.exp aSx • x) (Real.exp aSt * t) = Real.exp (-aSt) * timeDeriv theta x t := by
    simpa [exp_neg_smul_exp, exp_neg_mul_exp] using timeDeriv_scale_add (c := 1)
      (τ := Real.exp (-aSt)) (d := 0) (f := theta) (x := x) (t := Real.exp aSt * t) hdt'
  have hspace (k : Fin 3) : coordDeriv (fun y ↦ theta (Real.exp (-aSx) • y) t) k
      (Real.exp aSx • x) = Real.exp (-aSx) * coordDeriv (fun y ↦ theta y t) k x := by
    simpa using coordDeriv_affine_scale (c := 1) (d := 0) (aSx := aSx) (ax := 0) hfx k
  have hlap : Δ (fun y ↦ theta (Real.exp (-aSx) • y) t) (Real.exp aSx • x) =
      Real.exp (-2 * aSx) * Δ (fun y ↦ theta y t) x := by
    simpa using laplacian_affine_scale 1 0 aSx 0 x (fun y ↦ theta y t)
  rw [htime, hlap]; simp_rw [hspace]
  have hconv : (∑ k : Fin 3, Real.exp (aSx - aSt) * u x t k *
        (Real.exp (-aSx) * coordDeriv (fun y ↦ theta y t) k x)) =
      Real.exp (-aSt) * ∑ k : Fin 3, u x t k * coordDeriv (fun y ↦ theta y t) k x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← show Real.exp (aSx - aSt) * Real.exp (-aSx) = Real.exp (-aSt) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  rw [hconv]
  have hpar_eq : alpha * Real.exp (-2 * aSx) = alpha * Real.exp (-aSt) := by
    rcases hα with rfl | rfl <;> [simp; (congr 2; ring)]
  rw [← mul_assoc alpha, hpar_eq, mul_assoc]
  linear_combination Real.exp (-aSt) * hth.energy_eq ht hx

private lemma momentum_scale_identity {nu aSx aSt : ℝ} {I : Set ℝ} {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokesOn nu 0 I Ω (fun z ↦ u z.2 z.1) (fun z ↦ p z.2 z.1))
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    let uS : Vec3 → ℝ → Vec3 :=
      fun y s ↦ Real.exp (aSx - aSt) • u (Real.exp (-aSx) • y) (Real.exp (-aSt) * s)
    let pS : Vec3 → ℝ → ℝ :=
      fun y s ↦ Real.exp (2 * (aSx - aSt)) * p (Real.exp (-aSx) • y) (Real.exp (-aSt) * s)
    deriv (fun s ↦ uS (Real.exp aSx • x) s) (Real.exp aSt * t) +
      directionalConvection (fun y ↦ uS y (Real.exp aSt * t))
        (fun y ↦ uS y (Real.exp aSt * t)) (Real.exp aSx • x) -
      nu • Δ (fun y ↦ uS y (Real.exp aSt * t)) (Real.exp aSx • x) +
      ∇ (fun y ↦ pS y (Real.exp aSt * t)) (Real.exp aSx • x) =
      (nu * (Real.exp (aSx - 2 * aSt) - Real.exp (-aSx - aSt))) • Δ (fun y ↦ u y t) x := by
  intro uS pS; obtain ⟨hcd, _, hp, hmom⟩ := hns t ht; obtain ⟨_, hpde⟩ := hmom x hx
  have hu_x : (fun y ↦ uS y (Real.exp aSt * t)) =
      fun y ↦ Real.exp (aSx - aSt) • u (Real.exp (-aSx) • y) t := by
    ext y k; simp [uS, exp_neg_mul_exp]
  have hdt_eq : deriv (fun s ↦ uS (Real.exp aSx • x) s) (Real.exp aSt * t) =
      Real.exp (aSx - 2 * aSt) • deriv (fun s ↦ u x s) t := by
    rw [show (fun s ↦ uS (Real.exp aSx • x) s) =
        fun s ↦ Real.exp (aSx - aSt) • u x (Real.exp (-aSt) * s) from by
        ext s k; simp [uS, exp_neg_smul_exp],
      deriv_smul_comp_mul (Real.exp (aSx - aSt)) (Real.exp (-aSt)) (by rwa [exp_neg_mul_exp]),
      exp_neg_mul_exp, ← Real.exp_add]; congr 2; ring
  have hfderiv_u : fderiv ℝ (fun y ↦ uS y (Real.exp aSt * t)) (Real.exp aSx • x) =
      Real.exp (-aSt) • fderiv ℝ (fun y ↦ u y t) x := by
    have hu' : DifferentiableAt ℝ (fun y ↦ u y t) (Real.exp (-aSx) • (Real.exp aSx • x)) := by
      rw [exp_neg_smul_exp]; exact (hcd.differentiableOn (by norm_num)).differentiableAt
        (hΩ.mem_nhds hx)
    rw [hu_x, fderiv_smul_comp_smul _ _ hu', exp_neg_smul_exp, ← Real.exp_add]; congr 2; ring
  have hconv_eq : directionalConvection (fun y ↦ uS y (Real.exp aSt * t))
      (fun y ↦ uS y (Real.exp aSt * t)) (Real.exp aSx • x) =
      Real.exp (aSx - 2 * aSt) • directionalConvection (fun y ↦ u y t) (fun y ↦ u y t) x := by
    rw [directionalConvection_apply, directionalConvection_apply, hfderiv_u,
      show uS (Real.exp aSx • x) (Real.exp aSt * t) = Real.exp (aSx - aSt) • u x t from by
        simp [uS, exp_neg_smul_exp, exp_neg_mul_exp],
      smul_apply, map_smul, smul_smul, ← Real.exp_add]; congr 2; ring
  have hlap_eq : Δ (fun y ↦ uS y (Real.exp aSt * t)) (Real.exp aSx • x) =
      Real.exp (-aSx - aSt) • Δ (fun y ↦ u y t) x := by
    rw [hu_x, laplacian_const_smul_left, congr_fun (TauCeti.laplacian_comp_smul_right
      (Real.exp (-aSx)) (fun y ↦ u y t)) (Real.exp aSx • x), exp_neg_smul_exp, smul_smul,
      show Real.exp (aSx - aSt) * (Real.exp (-aSx)) ^ 2 = Real.exp (-aSx - aSt) by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring]
  have hgrad_eq : ∇ (fun y ↦ pS y (Real.exp aSt * t)) (Real.exp aSx • x) =
      Real.exp (aSx - 2 * aSt) • ∇ (fun y ↦ p y t) x := by
    have hp' : DifferentiableAt ℝ (fun y ↦ p y t) (Real.exp (-aSx) • (Real.exp aSx • x)) := by
      rw [exp_neg_smul_exp]; exact hp.differentiableAt (hΩ.mem_nhds hx)
    rw [show (fun y ↦ pS y (Real.exp aSt * t)) = fun y ↦ Real.exp (2 * (aSx - aSt)) •
      p (Real.exp (-aSx) • y) t from by ext y; simp [pS, exp_neg_mul_exp, smul_eq_mul]]
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_left, inner_smul_left, inner_gradient_left, fderiv_smul_comp_smul _ _ hp',
      exp_neg_smul_exp, show Real.exp (2 * (aSx - aSt)) * Real.exp (-aSx) =
        Real.exp (aSx - 2 * aSt) by rw [← Real.exp_add]; congr 1; ring,
      smul_apply, smul_eq_mul, conj_trivial]
  rw [hdt_eq, hconv_eq, hlap_eq, hgrad_eq]; change _ = _ at hpde; ext k
  have hpk := congr_arg (fun v : Vec3 ↦ v k) hpde
  simp only [Pi.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.zero_apply, smul_eq_mul] at hpk ⊢
  linear_combination Real.exp (aSx - 2 * aSt) * hpk

private lemma isClassicalNavierStokesOn_fluidScale_fwd
    {nu aSx aSt : ℝ} (hν : nu = 0 ∨ aSt = 2 * aSx)
    {I : Set ℝ} {Ω : Set Vec3} (hΩ : IsOpen Ω) {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokesOn nu 0 I Ω (fun z ↦ u z.2 z.1) (fun z ↦ p z.2 z.1)) :
    IsClassicalNavierStokesOn nu 0
      ((fun t ↦ Real.exp aSt * t) '' I) ((fun x ↦ Real.exp aSx • x) '' Ω)
      (fun z ↦ Real.exp (aSx - aSt) • u (Real.exp (-aSx) • z.2) (Real.exp (-aSt) * z.1))
      (fun z ↦
        Real.exp (2 * (aSx - aSt)) * p (Real.exp (-aSx) • z.2) (Real.exp (-aSt) * z.1)) := by
  rw [isClassicalNavierStokesOn_iff]; rintro t' ⟨t, ht, rfl⟩
  have hmap := mapsTo_exp_neg_smul aSx Ω; obtain ⟨hcd, hdiv, hp, hmom⟩ := hns t ht
  have hcd_s : ContDiffOn ℝ 2 (fun y ↦ Real.exp (aSx - aSt) •
      u (Real.exp (-aSx) • y) (Real.exp (-aSt) * (Real.exp aSt * t)))
      ((fun x ↦ Real.exp aSx • x) '' Ω) := by
    simp_rw [exp_neg_mul_exp]
    exact (contDiff_id.const_smul (Real.exp (aSx - aSt))).comp_contDiffOn
      (hcd.comp (contDiff_id.const_smul (Real.exp (-aSx))).contDiffOn hmap)
  refine ⟨hcd_s, ?_, ?_, ?_⟩
  · rw [isClassicalDivergenceFreeOn_iff]; refine ⟨hcd_s.differentiableOn (by norm_num), ?_⟩
    rintro x' ⟨x, hx, rfl⟩
    have hfd := fderiv_smul_comp_smul (Real.exp (aSx - aSt)) (Real.exp (-aSx)) (by
      rw [exp_neg_smul_exp]
      exact (hcd.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx))
    rw [exp_neg_smul_exp, show Real.exp (aSx - aSt) * Real.exp (-aSx) = Real.exp (-aSt) by
      rw [← Real.exp_add]; congr 1; ring] at hfd
    rw [pointwiseDiv_apply, show (fun y ↦ Real.exp (aSx - aSt) •
        u (Real.exp (-aSx) • y) (Real.exp (-aSt) * (Real.exp aSt * t))) =
        fun y ↦ Real.exp (aSx - aSt) • u (Real.exp (-aSx) • y) t from by
      ext y k; simp [exp_neg_mul_exp], hfd,
      show ((Real.exp (-aSt) • fderiv ℝ (fun y ↦ u y t) x : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3) =
        Real.exp (-aSt) • ((fderiv ℝ (fun y ↦ u y t) x : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3) from
        rfl,
      LinearMap.map_smul, smul_eq_mul, ← pointwiseDiv_apply,
      hdiv.pointwiseDiv_eq_zero hx, mul_zero]
  · simp_rw [exp_neg_mul_exp]; exact (hp.comp ((differentiable_id (𝕜 := ℝ).const_smul
      (Real.exp (-aSx))).differentiableOn) hmap).const_mul _
  · rintro x' ⟨x, hx, rfl⟩
    have hdt' : DifferentiableAt ℝ (fun s ↦ u x s) (Real.exp (-aSt) * (Real.exp aSt * t)) :=
      by rw [exp_neg_mul_exp]; exact (hmom x hx).1
    refine ⟨?_, ?_⟩
    · simp_rw [exp_neg_smul_exp]
      exact (hdt'.comp (Real.exp aSt * t)
        ((differentiableAt_id (𝕜 := ℝ)).const_mul (Real.exp (-aSt)))).const_smul
        (Real.exp (aSx - aSt))
    · rw [momentum_scale_identity (aSx := aSx) (aSt := aSt) hΩ hns ht hx]
      rcases hν with rfl | hpar <;> [simp; simp [show Real.exp (aSx - 2 * aSt) -
        Real.exp (-aSx - aSt) = 0 by rw [hpar, sub_eq_zero]; congr 1; ring]]

/-- **Spacetime scaling symmetry and viscous breaking** for `IsClassicalChannelSystem`. -/
theorem isClassicalChannelSystem_fluidScale {nu alpha aSx aSt : ℝ}
    (hν : nu = 0 ∨ aSt = 2 * aSx) (hα : alpha = 0 ∨ aSt = 2 * aSx)
    {I : Set ℝ} {Ω : Set Vec3} (hΩ : IsOpen Ω) {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ} :
    IsClassicalChannelSystem nu alpha I Ω u p theta ↔
      IsClassicalChannelSystem nu alpha
        ((fun t ↦ Real.exp aSt * t) '' I) ((fun x ↦ Real.exp aSx • x) '' Ω)
        (fluidScale aSx aSt u p theta).1 (fluidScale aSx aSt u p theta).2.1
        (fluidScale aSx aSt u p theta).2.2 := by
  constructor
  · intro hsys; rw [isClassicalChannelSystem_iff]
    exact ⟨by simpa [fluidScale_def] using
        isClassicalNavierStokesOn_fluidScale_fwd hν hΩ hsys.navierStokes,
      by simpa [fluidScale_def] using
        isClassicalThermalEnergyOn_fluidScale_fwd hα hΩ hsys.thermalEnergy⟩
  · intro hsys'
    have hΩ' : IsOpen ((fun x : Vec3 ↦ Real.exp aSx • x) '' Ω) :=
      Homeomorph.isOpenMap ⟨⟨_, _, exp_neg_smul_exp aSx, exp_smul_exp_neg aSx⟩,
        continuous_id.const_smul _, continuous_id.const_smul _⟩ Ω hΩ
    have hb1 := isClassicalNavierStokesOn_fluidScale_fwd (aSx := -aSx) (aSt := -aSt)
      (hν.imp id fun h ↦ by linarith) hΩ' hsys'.navierStokes
    have hb2 := isClassicalThermalEnergyOn_fluidScale_fwd (aSx := -aSx) (aSt := -aSt)
      (hα.imp id fun h ↦ by linarith) hΩ' hsys'.thermalEnergy
    have hinv := fluidScale_comp (-aSx) (-aSt) aSx aSt u p theta
    simp only [neg_add_cancel, fluidScale_zero_zero] at hinv
    let fs := fluidScale aSx aSt u p theta
    change IsClassicalNavierStokesOn nu 0 _ _
      (fun z ↦ (fluidScale (-aSx) (-aSt) fs.1 fs.2.1 fs.2.2).1 z.2 z.1)
      (fun z ↦ (fluidScale (-aSx) (-aSt) fs.1 fs.2.1 fs.2.2).2.1 z.2 z.1) at hb1
    change IsClassicalThermalEnergyOn alpha _ _
      (fluidScale (-aSx) (-aSt) fs.1 fs.2.1 fs.2.2).1
      (fluidScale (-aSx) (-aSt) fs.1 fs.2.1 fs.2.2).2.2 at hb2
    rw [show (fun t ↦ Real.exp (-aSt) * t) '' ((fun t ↦ Real.exp aSt * t) '' I) = I by
        ext t; simp [exp_neg_mul_exp],
      show (fun x : Vec3 ↦ Real.exp (-aSx) • x) '' ((fun x ↦ Real.exp aSx • x) '' Ω) = Ω by
        ext x; simp [exp_neg_smul_exp], hinv] at hb1 hb2
    exact isClassicalChannelSystem_iff.mpr ⟨hb1, hb2⟩

/-- **Inviscid spatial scaling symmetry `T_{Sx}`**: `ν = 0, α = 0`. -/
theorem isClassicalChannelSystem_eulerSpaceScale (aSx : ℝ) {I : Set ℝ} {Ω : Set Vec3}
    (hΩ : IsOpen Ω) {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ} :
    IsClassicalChannelSystem 0 0 I Ω u p theta ↔
      IsClassicalChannelSystem 0 0 I ((fun x ↦ Real.exp aSx • x) '' Ω)
        (eulerSpaceScale aSx u p theta).1 (eulerSpaceScale aSx u p theta).2.1
        (eulerSpaceScale aSx u p theta).2.2 := by
  simpa [eulerSpaceScale_eq_fluidScale] using
    isClassicalChannelSystem_fluidScale (nu := 0) (alpha := 0) (aSx := aSx) (aSt := 0)
      (Or.inl rfl) (Or.inl rfl) hΩ (u := u) (p := p) (theta := theta)

/-- **Inviscid temporal scaling symmetry `T_{St}`**: `ν = 0, α = 0`. -/
theorem isClassicalChannelSystem_eulerTimeScale (aSt : ℝ) {I : Set ℝ} {Ω : Set Vec3}
    (hΩ : IsOpen Ω) {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ} :
    IsClassicalChannelSystem 0 0 I Ω u p theta ↔
      IsClassicalChannelSystem 0 0 ((fun t ↦ Real.exp aSt * t) '' I) Ω
        (eulerTimeScale aSt u p theta).1 (eulerTimeScale aSt u p theta).2.1
        (eulerTimeScale aSt u p theta).2.2 := by
  simpa [eulerTimeScale_eq_fluidScale] using
    isClassicalChannelSystem_fluidScale (nu := 0) (alpha := 0) (aSx := 0) (aSt := aSt)
      (Or.inl rfl) (Or.inl rfl) hΩ (u := u) (p := p) (theta := theta)

/-- **Viscous symmetry breaking** for `fluidScale aSx aSt` (`ν ≠ 0`, `aSt ≠ 2 * aSx`). -/
theorem not_isClassicalChannelSystem_fluidScale_of_viscous
    {nu alpha aSx aSt : ℝ} (hν : nu ≠ 0) (hbreak : aSt ≠ 2 * aSx)
    {I : Set ℝ} {Ω : Set Vec3} (hΩ : IsOpen Ω) {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha I Ω u p theta)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) (hlap : Δ (fun y ↦ u y t) x ≠ 0) :
    ¬ IsClassicalChannelSystem nu alpha
        ((fun s ↦ Real.exp aSt * s) '' I) ((fun y ↦ Real.exp aSx • y) '' Ω)
        (fluidScale aSx aSt u p theta).1 (fluidScale aSx aSt u p theta).2.1
        (fluidScale aSx aSt u p theta).2.2 := by
  intro hsys'
  have heq0 := ((hsys'.navierStokes (Real.exp aSt * t) ⟨t, ht, rfl⟩).2.2.2
    (Real.exp aSx • x) ⟨x, hx, rfl⟩).2
  have hid := momentum_scale_identity (aSx := aSx) (aSt := aSt) hΩ hsys.navierStokes ht hx
  dsimp only at hid; simp only [fluidScale_def, Pi.zero_apply] at heq0; rw [heq0] at hid
  exact hlap ((smul_eq_zero.mp hid.symm).resolve_left
    (mul_ne_zero hν (sub_ne_zero.mpr fun h ↦ hbreak (by linarith [Real.exp_eq_exp.mp h]))))

/-- Non-vacuity witness for viscous symmetry breaking using a quadratic shear flow. -/
theorem exists_viscous_symmetry_breaking :
    ∃ (u : Vec3 → ℝ → Vec3) (p theta : Vec3 → ℝ → ℝ),
      IsClassicalChannelSystem 1 0 univ univ u p theta ∧
      ¬ IsClassicalChannelSystem 1 0 ((fun s ↦ Real.exp (0 : ℝ) * s) '' univ)
          ((fun y : Vec3 ↦ Real.exp (1 : ℝ) • y) '' univ)
          (fluidScale 1 0 u p theta).1 (fluidScale 1 0 u p theta).2.1
          (fluidScale 1 0 u p theta).2.2 := by
  let f : ℝ → ℝ → ℝ := fun r s ↦ r ^ 2 + 2 * s; let u : Vec3 → ℝ → Vec3 := shearVel3D f
  have hcd2 : ∀ t, ContDiff ℝ 2 (fun r ↦ f r t) := fun t ↦
    ((contDiff_id (𝕜 := ℝ) : ContDiff ℝ 2 id).pow 2).add contDiff_const
  have hns : IsClassicalNavierStokes3D 1 1 univ u 0 :=
    isClassicalNavierStokes3D_shearVel3D (ρ := 1) (ν := 1) zero_lt_one (fun t _ ↦ hcd2 t)
      (fun r t _ ↦ (differentiableAt_const (r ^ 2)).add (differentiableAt_id.const_mul 2))
      fun r t _ ↦ by
        rw [show deriv (fun s : ℝ ↦ r ^ 2 + 2 * s) t = 2 by simp,
          show deriv (fun x : ℝ ↦ x ^ 2 + 2 * t) = fun x ↦ 2 * x by ext x; simp]; simp
  have hth : IsClassicalThermalEnergyOn 0 univ univ u 0 := by
    rw [isClassicalThermalEnergyOn_iff]; intro t _
    exact ⟨contDiffOn_const, fun x _ ↦ ⟨differentiableAt_const _, by simp [timeDeriv_apply]⟩⟩
  have hsys : IsClassicalChannelSystem 1 0 univ univ u 0 0 :=
    isClassicalChannelSystem_univ_iff.mpr ⟨hns, hth⟩
  have hlap : Δ (fun y ↦ u y 0) 0 ≠ 0 := by
    dsimp only [u]; rw [laplacian_shearVel3D (t := 0) (hcd2 0)]; intro h0
    have h1 := congr_arg (fun v : Vec3 ↦ v 1) h0
    rw [show deriv (fun x : ℝ ↦ f x 0) = fun x ↦ 2 * x by ext x; simp [f]] at h1; simp at h1
  exact ⟨u, 0, 0, hsys, not_isClassicalChannelSystem_fluidScale_of_viscous (nu := 1) (alpha := 0)
    (aSx := 1) (aSt := 0) one_ne_zero (by norm_num) isOpen_univ hsys (mem_univ 0) (mem_univ 0)
    hlap⟩

end GoverningSymmetries

/-! ### 3. Lie symmetries of the MPC hierarchy and infinitesimal generators -/

section MPCLieSymmetries

/-- Parameter tuple for the multi-parameter Lie symmetry group `T` on the MPC hierarchy. -/
@[ext]
structure MPCGroupParams where
  /-- Spatial scaling parameter `a_{Sx}`. -/
  aSx : ℝ
  /-- Temporal scaling parameter `a_{St}`. -/
  aSt : ℝ
  /-- Temperature scaling parameter `a_\Theta`. -/
  aTheta : ℝ
  /-- Statistical scaling parameter `a_{Ss}` (intermittency). -/
  aSs : ℝ
  /-- Spatial translation vector `a_x`. -/
  ax : Vec3
  /-- Translation shift `a^H` for velocity–temperature correlation `H`. -/
  aH : (n m : ℕ) → (Fin n → Fin 3) → ℝ
  /-- Translation shift `a^I` for pressure correlation `I`. -/
  aI : (n m : ℕ) → Fin n → (Fin n → Fin 3) → ℝ

namespace MPCGroupParams

/-- Identity element `0` of `MPCGroupParams`. -/
def zero : MPCGroupParams := ⟨0, 0, 0, 0, 0, fun _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩

/-- Semidirect-product composition `p ∘ q` of two `MPCGroupParams` actions. -/
def comp (p q : MPCGroupParams) : MPCGroupParams where
  aSx := p.aSx + q.aSx; aSt := p.aSt + q.aSt
  aTheta := p.aTheta + q.aTheta; aSs := p.aSs + q.aSs; ax := p.ax + Real.exp p.aSx • q.ax
  aH n m i := Real.exp (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) * q.aH n m i + p.aH n m i
  aI n m a i := Real.exp (((n : ℝ) + 1) * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) *
    q.aI n m a i + p.aI n m a i

/-- Group inverse `p⁻¹` of `p : MPCGroupParams`. -/
def inv (p : MPCGroupParams) : MPCGroupParams where
  aSx := -p.aSx; aSt := -p.aSt; aTheta := -p.aTheta; aSs := -p.aSs
  ax := -(Real.exp (-p.aSx) • p.ax)
  aH n m i := -(Real.exp (-(n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs)) * p.aH n m i)
  aI n m a i :=
    -(Real.exp (-(((n : ℝ) + 1) * (p.aSx - p.aSt) + m * p.aTheta + p.aSs)) * p.aI n m a i)

/-- Scalar multiple `ε • p` generating flow curves at parameter `ε`. -/
def smul (ε : ℝ) (p : MPCGroupParams) : MPCGroupParams where
  aSx := ε * p.aSx; aSt := ε * p.aSt; aTheta := ε * p.aTheta; aSs := ε * p.aSs; ax := ε • p.ax
  aH n m i := ε * p.aH n m i; aI n m a i := ε * p.aI n m a i

/-- Right identity law for `MPCGroupParams.comp`. -/
@[simp] theorem comp_zero (p : MPCGroupParams) : p.comp zero = p := by ext <;> simp [comp, zero]

/-- Left identity law for `MPCGroupParams.comp`. -/
@[simp] theorem zero_comp (p : MPCGroupParams) : zero.comp p = p := by ext <;> simp [comp, zero]

/-- Associativity of `MPCGroupParams.comp`. -/
theorem comp_assoc (p q r : MPCGroupParams) : (p.comp q).comp r = p.comp (q.comp r) := by
  refine MPCGroupParams.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (by simp [comp, smul_add, smul_smul, ← Real.exp_add, add_assoc]) ?_ ?_ <;>
  · ext; simp only [comp, mul_add, ← mul_assoc, ← Real.exp_add]
    rw [add_assoc _ (Real.exp _ * _) _]; congr 3; ring

/-- Right inverse law for `MPCGroupParams.comp`. -/
@[simp] theorem comp_inv (p : MPCGroupParams) : p.comp p.inv = zero := by
  refine MPCGroupParams.ext (add_neg_cancel _) (add_neg_cancel _) (add_neg_cancel _)
    (add_neg_cancel _) (by simp [comp, inv, zero, smul_neg, exp_smul_exp_neg]) ?_ ?_ <;>
  · ext; simp only [comp, inv, zero]
    rw [mul_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      neg_add_cancel]

/-- Left inverse law for `MPCGroupParams.comp`. -/
@[simp] theorem inv_comp (p : MPCGroupParams) : p.inv.comp p = zero := by
  refine MPCGroupParams.ext (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _) (by simp [comp, inv, zero]) ?_ ?_ <;>
  · ext; simp only [comp, inv, zero]; rw [add_neg_eq_zero]; congr 2; ring

end MPCGroupParams

/-- Spatial scaling subgroup parameters `\overline{T}_{Sx}`. -/
def mpcScaleSpace (aSx : ℝ) : MPCGroupParams := ⟨aSx, 0, 0, 0, 0, fun _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩

/-- Temporal scaling subgroup parameters `\overline{T}_{St}`. -/
def mpcScaleTime (aSt : ℝ) : MPCGroupParams := ⟨0, aSt, 0, 0, 0, fun _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩

/-- Temperature scaling subgroup parameters `\overline{T}_{S\Theta}`. -/
def mpcScaleTemp (aTheta : ℝ) : MPCGroupParams :=
  ⟨0, 0, aTheta, 0, 0, fun _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩

/-- Statistical scaling subgroup parameters `\overline{T}_{Ss}`. -/
def mpcScaleStat (aSs : ℝ) : MPCGroupParams := ⟨0, 0, 0, aSs, 0, fun _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩

/-- Moment translation subgroup parameters `\overline{T}_{tra,H}`. -/
def mpcTranslateStat (aH : (n m : ℕ) → (Fin n → Fin 3) → ℝ)
    (aI : (n m : ℕ) → Fin n → (Fin n → Fin 3) → ℝ) : MPCGroupParams := ⟨0, 0, 0, 0, 0, aH, aI⟩

/-- Spatial translation subgroup parameters `\overline{T}_{tra,x}`. -/
def mpcTranslateSpace (ax : Vec3) : MPCGroupParams :=
  ⟨0, 0, 0, 0, ax, fun _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩

/-- Combined multi-parameter Lie group action `T` on an `MPCHierarchy`. -/
def mpcTransform (p : MPCGroupParams) (M : MPCHierarchy) : MPCHierarchy where
  H n m i s yv yt :=
    Real.exp (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) *
      M.H n m i (Real.exp (-p.aSt) * s) (fun c ↦ Real.exp (-p.aSx) • (yv c - p.ax))
        (fun d ↦ Real.exp (-p.aSx) • (yt d - p.ax)) + p.aH n m i
  I n m a i s yv yt :=
    Real.exp (((n : ℝ) + 1) * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) *
      M.I n m a i (Real.exp (-p.aSt) * s) (fun c ↦ Real.exp (-p.aSx) • (yv c - p.ax))
        (fun d ↦ Real.exp (-p.aSx) • (yt d - p.ax)) + p.aI n m a i

/-- Evaluation of `(mpcTransform p M).H`. -/
@[simp, grind =] lemma mpcTransform_H (p : MPCGroupParams) (M : MPCHierarchy) (n m : ℕ)
    (i : Fin n → Fin 3) (s : ℝ) (yv : Fin n → Vec3) (yt : Fin m → Vec3) :
    (mpcTransform p M).H n m i s yv yt =
      Real.exp (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) *
        M.H n m i (Real.exp (-p.aSt) * s) (fun c ↦ Real.exp (-p.aSx) • (yv c - p.ax))
          (fun d ↦ Real.exp (-p.aSx) • (yt d - p.ax)) + p.aH n m i := by rfl

/-- Evaluation of `(mpcTransform p M).I`. -/
@[simp, grind =] lemma mpcTransform_I (p : MPCGroupParams) (M : MPCHierarchy) (n m : ℕ)
    (a : Fin n) (i : Fin n → Fin 3) (s : ℝ) (yv : Fin n → Vec3) (yt : Fin m → Vec3) :
    (mpcTransform p M).I n m a i s yv yt =
      Real.exp (((n : ℝ) + 1) * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) *
        M.I n m a i (Real.exp (-p.aSt) * s) (fun c ↦ Real.exp (-p.aSx) • (yv c - p.ax))
          (fun d ↦ Real.exp (-p.aSx) • (yt d - p.ax)) + p.aI n m a i := by rfl

/-- Identity action of `mpcTransform`. -/
@[simp] theorem mpcTransform_zero (M : MPCHierarchy) :
    mpcTransform MPCGroupParams.zero M = M := by ext <;> simp [MPCGroupParams.zero]

private lemma affine_inv_comp (a₁ a₂ : ℝ) (b₁ b₂ x : Vec3) :
    Real.exp (-a₂) • (Real.exp (-a₁) • (x - b₁) - b₂) =
      Real.exp (-(a₁ + a₂)) • (x - (b₁ + Real.exp a₁ • b₂)) := by
  have h2 : Real.exp (-(a₁ + a₂)) • (Real.exp a₁ • b₂) = Real.exp (-a₂) • b₂ := by
    rw [smul_smul, ← Real.exp_add]; congr 2; ring
  rw [smul_sub, smul_smul, ← Real.exp_add, show -a₂ + -a₁ = -(a₁ + a₂) by ring,
    sub_add_eq_sub_sub, smul_sub, smul_sub, h2, ← smul_sub]

/-- Composition law `mpcTransform p (mpcTransform q M) = mpcTransform (p.comp q) M`. -/
theorem mpcTransform_comp (p q : MPCGroupParams) (M : MPCHierarchy) :
    mpcTransform p (mpcTransform q M) = mpcTransform (p.comp q) M := by
  have ht : -q.aSt + -p.aSt = -(p.aSt + q.aSt) := by ring
  refine MPCHierarchy.ext ?_ ?_ <;> [funext n m i s yv yt; funext n m a i s yv yt] <;>
  · simp only [mpcTransform_H, mpcTransform_I, MPCGroupParams.comp, affine_inv_comp]
    rw [mul_add, ← mul_assoc, ← Real.exp_add, ← mul_assoc (Real.exp (-q.aSt)),
      ← Real.exp_add, add_assoc, ht]; congr 3; ring

/-- Left inverse action for `mpcTransform`. -/
@[simp] theorem mpcTransform_inv_left (p : MPCGroupParams) (M : MPCHierarchy) :
    mpcTransform p.inv (mpcTransform p M) = M := by
  rw [mpcTransform_comp, p.inv_comp, mpcTransform_zero]

/-- Right inverse action for `mpcTransform`. -/
@[simp] theorem mpcTransform_inv_right (p : MPCGroupParams) (M : MPCHierarchy) :
    mpcTransform p (mpcTransform p.inv M) = M := by
  rw [mpcTransform_comp, p.comp_inv, mpcTransform_zero]

private def mpcActionOf (f : ℝ → MPCGroupParams) (h0 : f 0 = MPCGroupParams.zero)
    (hadd : ∀ ε₁ ε₂, (f ε₁).comp (f ε₂) = f (ε₁ + ε₂)) : LieGroupAction1P MPCHierarchy where
  toFun ε := mpcTransform (f ε)
  map_zero' M := by rw [h0, mpcTransform_zero]
  map_add' ε₁ ε₂ M := by rw [mpcTransform_comp, hadd]

/-- One-parameter Lie group action `\overline{T}_{Sx}` on `MPCHierarchy`. -/
def mpcSpaceAction : LieGroupAction1P MPCHierarchy :=
  mpcActionOf mpcScaleSpace rfl fun _ _ ↦ by ext <;> simp [MPCGroupParams.comp, mpcScaleSpace]

/-- One-parameter Lie group action `\overline{T}_{St}` on `MPCHierarchy`. -/
def mpcTimeAction : LieGroupAction1P MPCHierarchy :=
  mpcActionOf mpcScaleTime rfl fun _ _ ↦ by ext <;> simp [MPCGroupParams.comp, mpcScaleTime]

/-- One-parameter Lie group action `\overline{T}_{S\Theta}` on `MPCHierarchy`. -/
def mpcTempAction : LieGroupAction1P MPCHierarchy :=
  mpcActionOf mpcScaleTemp rfl fun _ _ ↦ by ext <;> simp [MPCGroupParams.comp, mpcScaleTemp]

/-- One-parameter Lie group action `\overline{T}_{Ss}` on `MPCHierarchy`. -/
def mpcStatScaleAction : LieGroupAction1P MPCHierarchy :=
  mpcActionOf mpcScaleStat rfl fun _ _ ↦ by ext <;> simp [MPCGroupParams.comp, mpcScaleStat]

/-- One-parameter Lie group action `\overline{T}_{tra,H}` on `MPCHierarchy`. -/
def mpcStatTranslateAction (aH : (n m : ℕ) → (Fin n → Fin 3) → ℝ)
    (aI : (n m : ℕ) → Fin n → (Fin n → Fin 3) → ℝ) : LieGroupAction1P MPCHierarchy :=
  mpcActionOf (fun ε ↦ mpcTranslateStat (fun n m i ↦ ε * aH n m i) (fun n m a i ↦ ε * aI n m a i))
    (by ext <;> simp [mpcTranslateStat, MPCGroupParams.zero])
    fun _ _ ↦ by ext <;> simp [MPCGroupParams.comp, mpcTranslateStat, add_mul, add_comm]

/-- One-parameter Lie group action `\overline{T}_{tra,x}` on `MPCHierarchy`. -/
def mpcSpaceTranslateAction (ax : Vec3) : LieGroupAction1P MPCHierarchy :=
  mpcActionOf (fun ε ↦ mpcTranslateSpace (ε • ax))
    (by ext <;> simp [mpcTranslateSpace, MPCGroupParams.zero])
    fun _ _ ↦ by ext <;> simp [MPCGroupParams.comp, mpcTranslateSpace, add_smul]

/-- **Microscopic-to-MPC transfer**: `fluidScale` and `tempScale` induce `mpcTransform`. -/
theorem ensembleMPCHierarchy_fluidScale_tempScale {Ωp : Type*} [MeasureSpace Ωp]
    (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3) (p theta : Ωp → Vec3 → ℝ → ℝ)
    (aSx aSt aTheta : ℝ) :
    ensembleMPCHierarchy μ (fun w ↦ (fluidScale aSx aSt (u w) (p w) (theta w)).1)
        (fun w ↦ (fluidScale aSx aSt (u w) (p w) (theta w)).2.1)
        (fun w ↦ tempScale aTheta (fluidScale aSx aSt (u w) (p w) (theta w)).2.2) =
      mpcTransform ⟨aSx, aSt, aTheta, 0, 0, fun _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩
        (ensembleMPCHierarchy μ u p theta) := by
  refine MPCHierarchy.ext ?_ ?_ <;> [funext n m i s yv yt; funext n m a i s yv yt]
  · simp only [ensembleMPCHierarchy_H, mpcCorr_apply, mpcVelProd_apply, mpcTempProd_apply,
      fluidScale_def, tempScale_apply, PiLp.smul_apply, smul_eq_mul, mpcTransform_H, sub_zero,
      add_zero, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      ← show (Real.exp (aSx - aSt)) ^ n * (Real.exp aTheta) ^ m =
          Real.exp (n * (aSx - aSt) + m * aTheta) by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add],
      ensembleAvg_apply, ← MeasureTheory.integral_const_mul]
    congr 1; funext w; ring
  · simp only [ensembleMPCHierarchy_I, mpcPressCorr_apply, mpcTempProd_apply, fluidScale_def,
      tempScale_apply, PiLp.smul_apply, smul_eq_mul, mpcTransform_I, sub_zero, add_zero,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_fin,
      ← show Real.exp (2 * (aSx - aSt)) * (Real.exp (aSx - aSt)) ^ (n - 1) *
          (Real.exp aTheta) ^ m = Real.exp (((n : ℝ) + 1) * (aSx - aSt) + m * aTheta) by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
          Nat.cast_sub (Nat.succ_le_of_lt (Nat.zero_lt_of_lt a.isLt))]; congr 1; ring,
      ensembleAvg_apply, ← MeasureTheory.integral_const_mul]
    congr 1; funext w; ring

/-- Microscopic `eulerSpaceScale aSx` (`T_{Sx}`) induces `mpcScaleSpace aSx`. -/
theorem ensembleMPCHierarchy_eulerSpaceScale {Ωp : Type*} [MeasureSpace Ωp]
    (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3) (p theta : Ωp → Vec3 → ℝ → ℝ) (aSx : ℝ) :
    ensembleMPCHierarchy μ (fun w ↦ (eulerSpaceScale aSx (u w) (p w) (theta w)).1)
        (fun w ↦ (eulerSpaceScale aSx (u w) (p w) (theta w)).2.1)
        (fun w ↦ (eulerSpaceScale aSx (u w) (p w) (theta w)).2.2) =
      mpcTransform (mpcScaleSpace aSx) (ensembleMPCHierarchy μ u p theta) := by
  simpa [eulerSpaceScale_eq_fluidScale, tempScale_def, mpcScaleSpace] using
    ensembleMPCHierarchy_fluidScale_tempScale μ u p theta aSx 0 0

/-- Microscopic `eulerTimeScale aSt` (`T_{St}`) induces `mpcScaleTime aSt`. -/
theorem ensembleMPCHierarchy_eulerTimeScale {Ωp : Type*} [MeasureSpace Ωp]
    (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3) (p theta : Ωp → Vec3 → ℝ → ℝ) (aSt : ℝ) :
    ensembleMPCHierarchy μ (fun w ↦ (eulerTimeScale aSt (u w) (p w) (theta w)).1)
        (fun w ↦ (eulerTimeScale aSt (u w) (p w) (theta w)).2.1)
        (fun w ↦ (eulerTimeScale aSt (u w) (p w) (theta w)).2.2) =
      mpcTransform (mpcScaleTime aSt) (ensembleMPCHierarchy μ u p theta) := by
  simpa [eulerTimeScale_eq_fluidScale, tempScale_def, mpcScaleTime] using
    ensembleMPCHierarchy_fluidScale_tempScale μ u p theta 0 aSt 0

/-- Microscopic `tempScale aTheta` (`T_{S\Theta}`) induces `mpcScaleTemp aTheta`. -/
theorem ensembleMPCHierarchy_tempScale {Ωp : Type*} [MeasureSpace Ωp]
    (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3) (p theta : Ωp → Vec3 → ℝ → ℝ) (aTheta : ℝ) :
    ensembleMPCHierarchy μ u p (fun w ↦ tempScale aTheta (theta w)) =
      mpcTransform (mpcScaleTemp aTheta) (ensembleMPCHierarchy μ u p theta) := by
  simpa [fluidScale_zero_zero, mpcScaleTemp] using
    ensembleMPCHierarchy_fluidScale_tempScale μ u p theta 0 0 aTheta

/-- Pointwise slice differentiability regularity for an `MPCHierarchy` on `TSet × XSet`. -/
structure IsRegularMPC (M : MPCHierarchy) (TSet : Set ℝ) (XSet : Set Vec3) : Prop where
  /-- Temporal slice differentiability of `H`. -/
  time_diff : ∀ (n m : ℕ) (i : Fin n → Fin 3) (t : ℝ), t ∈ TSet →
    ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
      DifferentiableAt ℝ (fun s ↦ M.H n m i s xv xt) t
  /-- Velocity-slot spatial slice differentiability of `H`. -/
  vel_diff : ∀ (n m : ℕ) (i : Fin n → Fin 3) (a : Fin n) (t : ℝ), t ∈ TSet →
    ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
      DifferentiableAt ℝ (fun z ↦ M.H n m i t (Function.update xv a z) xt) (xv a)
  /-- Diagonal `(n + 1)`-point velocity convective slice differentiability of `H`. -/
  velDiag_diff : ∀ (n m : ℕ) (i : Fin n → Fin 3) (a : Fin n) (k : Fin 3) (t : ℝ), t ∈ TSet →
    ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
      DifferentiableAt ℝ
        (fun z ↦ M.H (n + 1) m (Fin.snoc i k) t (Fin.snoc (Function.update xv a z) z) xt) (xv a)
  /-- Diagonal `(n + 1)`-point temperature convective slice differentiability of `H`. -/
  tempDiag_diff : ∀ (n m : ℕ) (i : Fin n → Fin 3) (b : Fin m) (k : Fin 3) (t : ℝ), t ∈ TSet →
    ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
      DifferentiableAt ℝ
        (fun z ↦ M.H (n + 1) m (Fin.snoc i k) t (Fin.snoc xv z) (Function.update xt b z)) (xt b)
  /-- Pressure-correlation velocity-slot spatial slice differentiability of `I`. -/
  press_diff : ∀ (n m : ℕ) (i : Fin n → Fin 3) (a l : Fin n) (t : ℝ), t ∈ TSet →
    ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
      DifferentiableAt ℝ (fun z ↦ M.I n m a i t (Function.update xv l z) xt) (xv l)

private lemma exp_sub_inv_self (a : ℝ) (b x : Vec3) :
    Real.exp (-a) • (Real.exp a • x + b - b) = x := by rw [add_sub_cancel_right, exp_neg_smul_exp]

private lemma mpc_inv_const {k : ℕ} (a : ℝ) (b : Vec3) (x : Fin k → Vec3) :
    (fun c ↦ Real.exp (-a) • ((Real.exp a • x c + b) - b)) = x :=
  funext fun c ↦ exp_sub_inv_self a b (x c)

private lemma mpc_inv_update {k : ℕ} (a : ℝ) (b : Vec3) (x : Fin k → Vec3)
    (j : Fin k) (z : Vec3) :
    (fun c ↦ Real.exp (-a) • (Function.update (fun c' ↦ Real.exp a • x c' + b) j z c - b)) =
      Function.update x j (Real.exp (-a) • (z - b)) := by
  funext c; by_cases hc : c = j <;> simp [hc, exp_neg_smul_exp]

private lemma mpc_inv_snoc {k : ℕ} (a : ℝ) (b : Vec3) (x : Fin k → Vec3) (z : Vec3) :
    (fun c ↦ Real.exp (-a) •
        (Fin.snoc (α := fun _ ↦ Vec3) (fun c' ↦ Real.exp a • x c' + b) z c - b)) =
      Fin.snoc (α := fun _ ↦ Vec3) x (Real.exp (-a) • (z - b)) := by
  funext c; cases c using Fin.lastCases <;> simp [exp_neg_smul_exp]

private lemma mpc_inv_snoc_update {k : ℕ} (a : ℝ) (b : Vec3) (x : Fin k → Vec3)
    (j : Fin k) (z : Vec3) :
    (fun c ↦ Real.exp (-a) • (Fin.snoc (α := fun _ ↦ Vec3)
        (Function.update (fun c' ↦ Real.exp a • x c' + b) j z) z c - b)) =
      Fin.snoc (α := fun _ ↦ Vec3)
        (Function.update x j (Real.exp (-a) • (z - b))) (Real.exp (-a) • (z - b)) := by
  funext c; cases c using Fin.lastCases <;>
    [simp; (simp only [Fin.snoc_castSucc]; exact congr_fun (mpc_inv_update a b x j z) _)]

private lemma exists_preimage_pair {n m : ℕ} (a : ℝ) (b : Vec3) {XSet : Set Vec3}
    {yv : Fin n → Vec3} {yt : Fin m → Vec3}
    (hyv : ∀ c, yv c ∈ (fun x ↦ Real.exp a • x + b) '' XSet)
    (hyt : ∀ d, yt d ∈ (fun x ↦ Real.exp a • x + b) '' XSet) :
    ∃ (xv : Fin n → Vec3) (xt : Fin m → Vec3), (∀ c, xv c ∈ XSet) ∧ (∀ d, xt d ∈ XSet) ∧
      yv = (fun c ↦ Real.exp a • xv c + b) ∧ yt = (fun d ↦ Real.exp a • xt d + b) :=
  ⟨fun c ↦ (hyv c).choose, fun d ↦ (hyt d).choose,
    fun c ↦ (hyv c).choose_spec.1, fun d ↦ (hyt d).choose_spec.1,
    funext fun c ↦ (hyv c).choose_spec.2.symm, funext fun d ↦ (hyt d).choose_spec.2.symm⟩

private lemma diff_affine_comp {g : Vec3 → ℝ} {a : ℝ} {b x₀ : Vec3} {c d : ℝ}
    (hg : DifferentiableAt ℝ g x₀) : DifferentiableAt ℝ
      (fun z : Vec3 ↦ c * g (Real.exp (-a) • (z - b)) + d) (Real.exp a • x₀ + b) :=
  (((show DifferentiableAt ℝ g (Real.exp (-a) • (Real.exp a • x₀ + b - b)) by
    rwa [exp_sub_inv_self]).comp (Real.exp a • x₀ + b)
    ((differentiableAt_id.sub_const b).const_smul (Real.exp (-a)))).const_mul c).add_const d

/-- `IsRegularMPC` is preserved by `mpcTransform`. -/
theorem IsRegularMPC.mpcTransform {M : MPCHierarchy} {TSet : Set ℝ} {XSet : Set Vec3}
    (hreg : IsRegularMPC M TSet XSet) (p : MPCGroupParams) :
    IsRegularMPC (mpcTransform p M)
      ((fun t ↦ Real.exp p.aSt * t) '' TSet) ((fun x ↦ Real.exp p.aSx • x + p.ax) '' XSet) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro n m i t' ⟨t, ht, rfl⟩ xv' hxv' xt' hxt'
    rcases exists_preimage_pair p.aSx p.ax hxv' hxt' with ⟨xv, xt, hxv, hxt, rfl, rfl⟩
    simp only [mpcTransform_H, mpc_inv_const]
    exact (((show DifferentiableAt ℝ (fun s ↦ M.H n m i s xv xt)
        (Real.exp (-p.aSt) * (Real.exp p.aSt * t)) by
        rw [exp_neg_mul_exp]; exact hreg.time_diff n m i t ht xv hxv xt hxt).comp
      (Real.exp p.aSt * t)
      ((differentiableAt_id (𝕜 := ℝ)).const_mul (Real.exp (-p.aSt)))).const_mul _).add_const _
  · rintro n m i a t' ⟨t, ht, rfl⟩ xv' hxv' xt' hxt'
    rcases exists_preimage_pair p.aSx p.ax hxv' hxt' with ⟨xv, xt, hxv, hxt, rfl, rfl⟩
    simp only [mpcTransform_H, exp_neg_mul_exp, mpc_inv_const, mpc_inv_update]
    exact diff_affine_comp (hreg.vel_diff n m i a t ht xv hxv xt hxt)
  · rintro n m i a k t' ⟨t, ht, rfl⟩ xv' hxv' xt' hxt'
    rcases exists_preimage_pair p.aSx p.ax hxv' hxt' with ⟨xv, xt, hxv, hxt, rfl, rfl⟩
    simp only [mpcTransform_H, exp_neg_mul_exp, mpc_inv_const, mpc_inv_snoc_update]
    exact diff_affine_comp (hreg.velDiag_diff n m i a k t ht xv hxv xt hxt)
  · rintro n m i b k t' ⟨t, ht, rfl⟩ xv' hxv' xt' hxt'
    rcases exists_preimage_pair p.aSx p.ax hxv' hxt' with ⟨xv, xt, hxv, hxt, rfl, rfl⟩
    simp only [mpcTransform_H, exp_neg_mul_exp, mpc_inv_snoc, mpc_inv_update]
    exact diff_affine_comp (hreg.tempDiag_diff n m i b k t ht xv hxv xt hxt)
  · rintro n m i a l t' ⟨t, ht, rfl⟩ xv' hxv' xt' hxt'
    rcases exists_preimage_pair p.aSx p.ax hxv' hxt' with ⟨xv, xt, hxv, hxt, rfl, rfl⟩
    simp only [mpcTransform_I, exp_neg_mul_exp, mpc_inv_const, mpc_inv_update]
    exact diff_affine_comp (hreg.press_diff n m i a l t ht xv hxv xt hxt)

private lemma mpcEq_transform_identity {M : MPCHierarchy} {nu alpha : ℝ} (p : MPCGroupParams)
    {TSet : Set ℝ} {XSet : Set Vec3} (hreg : IsRegularMPC M TSet XSet)
    {n m : ℕ} {i : Fin n → Fin 3} {t : ℝ} (ht : t ∈ TSet)
    {xv : Fin n → Vec3} (hxv : ∀ c, xv c ∈ XSet) {xt : Fin m → Vec3} (hxt : ∀ d, xt d ∈ XSet) :
    let t' := Real.exp p.aSt * t
    let xv' := fun c ↦ Real.exp p.aSx • xv c + p.ax
    let xt' := fun d ↦ Real.exp p.aSx • xt d + p.ax
    let C := Real.exp (n * (p.aSx - p.aSt) - p.aSt + m * p.aTheta + p.aSs)
    let ELap := Real.exp (n * (p.aSx - p.aSt) - 2 * p.aSx + m * p.aTheta + p.aSs)
    deriv (fun s ↦ (mpcTransform p M).H n m i s xv' xt') t' +
        (∑ a : Fin n, mpcVelTerm (mpcTransform p M) nu n m i t' xv' xt' a) +
        (∑ b : Fin m, mpcTempTerm (mpcTransform p M) alpha n m i t' xv' xt' b) =
      C * (deriv (fun s ↦ M.H n m i s xv xt) t +
          (∑ a : Fin n, mpcVelTerm M nu n m i t xv xt a) +
          (∑ b : Fin m, mpcTempTerm M alpha n m i t xv xt b)) +
        (C - ELap) * (nu * (∑ a : Fin n, Δ (fun z ↦ M.H n m i t
            (Function.update xv a z) xt) (xv a)) +
          alpha * (∑ b : Fin m, Δ (fun z ↦ M.H n m i t
            xv (Function.update xt b z)) (xt b))) := by
  intro t' xv' xt' C ELap
  have hexp_t : Real.exp (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) * Real.exp (-p.aSt) = C :=
    by rw [← Real.exp_add]; congr 1; ring
  have hexp_c : Real.exp (((n : ℝ) + 1) * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) *
      Real.exp (-p.aSx) = C := by rw [← Real.exp_add]; congr 1; ring
  have hexp_lap : Real.exp (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) *
      Real.exp (-2 * p.aSx) = ELap := by rw [← Real.exp_add]; congr 1; ring
  have hdt_eq : deriv (fun s ↦ (mpcTransform p M).H n m i s xv' xt') t' =
      C * deriv (fun s ↦ M.H n m i s xv xt) t := by
    have htd := timeDeriv_scale_add (c := Real.exp (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs))
      (τ := Real.exp (-p.aSt)) (d := p.aH n m i) (f := fun _ s ↦ M.H n m i s xv xt) (x := 0)
      (t := t') (by simpa [t', exp_neg_mul_exp] using hreg.time_diff n m i t ht xv hxv xt hxt)
    simp only [timeDeriv_apply, t', exp_neg_mul_exp] at htd
    simp only [mpcTransform_H, xv', xt', mpc_inv_const]; rw [htd, hexp_t]
  have hvel_eq (a : Fin n) : mpcVelTerm (mpcTransform p M) nu n m i t' xv' xt' a =
      C * mpcVelTerm M nu n m i t xv xt a +
        (C - ELap) * (nu * Δ (fun z ↦ M.H n m i t (Function.update xv a z) xt) (xv a)) := by
    rw [mpcVelTerm_apply, mpcVelTerm_apply]
    simp only [mpcTransform_H, mpcTransform_I, t', exp_neg_mul_exp, xv', xt', mpc_inv_const,
      mpc_inv_update, mpc_inv_snoc_update]
    rw [Finset.sum_congr rfl fun k _ ↦ coordDeriv_affine_scale
        (d := p.aH (n + 1) m (Fin.snoc i k))
        (g := fun z ↦ M.H (n + 1) m (Fin.snoc i k) t (Fin.snoc (Function.update xv a z) z) xt)
        (hreg.velDiag_diff n m i a k t ht xv hxv xt hxt) k,
      coordDeriv_affine_scale (g := fun z ↦ M.I n m a i t (Function.update xv a z) xt)
        (hreg.press_diff n m i a a t ht xv hxv xt hxt) (i a),
      laplacian_affine_scale (g := fun z ↦ M.H n m i t (Function.update xv a z) xt)]
    push_cast; rw [hexp_c, hexp_lap, ← Finset.mul_sum]; ring
  have htemp_eq (b : Fin m) : mpcTempTerm (mpcTransform p M) alpha n m i t' xv' xt' b =
      C * mpcTempTerm M alpha n m i t xv xt b +
        (C - ELap) * (alpha * Δ (fun z ↦ M.H n m i t xv (Function.update xt b z)) (xt b)) := by
    rw [mpcTempTerm_apply, mpcTempTerm_apply]
    simp only [mpcTransform_H, t', exp_neg_mul_exp, xv', xt', mpc_inv_const, mpc_inv_snoc,
      mpc_inv_update]
    rw [Finset.sum_congr rfl fun k _ ↦ coordDeriv_affine_scale
        (d := p.aH (n + 1) m (Fin.snoc i k))
        (g := fun z ↦ M.H (n + 1) m (Fin.snoc i k) t (Fin.snoc xv z) (Function.update xt b z))
        (hreg.tempDiag_diff n m i b k t ht xv hxv xt hxt) k,
      laplacian_affine_scale (g := fun z ↦ M.H n m i t xv (Function.update xt b z))]
    push_cast; rw [hexp_c, hexp_lap, ← Finset.mul_sum]; ring
  simp_rw [hvel_eq, htemp_eq, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hdt_eq]; ring

private lemma isMPCSolution_mpcTransform_fwd {nu alpha : ℝ} (p : MPCGroupParams)
    (hν : nu = 0 ∨ p.aSt = 2 * p.aSx) (hα : alpha = 0 ∨ p.aSt = 2 * p.aSx)
    {M : MPCHierarchy} {TSet : Set ℝ} {XSet : Set Vec3}
    (hreg : IsRegularMPC M TSet XSet) (hsol : IsMPCSolution M nu alpha TSet XSet) :
    IsMPCSolution (mpcTransform p M) nu alpha
      ((fun t ↦ Real.exp p.aSt * t) '' TSet) ((fun x ↦ Real.exp p.aSx • x + p.ax) '' XSet) := by
  obtain ⟨heq, hc1, hc2⟩ := isMPCSolution_iff.mp hsol; rw [isMPCSolution_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesMPCEq_iff]; rintro n m i t' ⟨t, ht, rfl⟩ xv' hxv' xt' hxt'
    rcases exists_preimage_pair p.aSx p.ax hxv' hxt' with ⟨xv, xt, hxv, hxt, rfl, rfl⟩
    rw [mpcEq_transform_identity p hreg ht hxv hxt,
      (satisfiesMPCEq_iff.mp heq) n m i t ht xv hxv xt hxt, mul_zero, zero_add]
    rcases hν with rfl | hpar <;> rcases hα with rfl | hpar' <;> simp_all
  · rw [satisfiesMPCCont1_iff]; rintro n m i l t' ⟨t, ht, rfl⟩ xv' hxv' xt' hxt'
    rcases exists_preimage_pair p.aSx p.ax hxv' hxt' with ⟨xv, xt, hxv, hxt, rfl, rfl⟩
    rw [← mul_zero (Real.exp (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) * Real.exp (-p.aSx)),
      ← (satisfiesMPCCont1_iff.mp hc1) n m i l t ht xv hxv xt hxt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [mpcTransform_H, exp_neg_mul_exp, mpc_inv_const, mpc_inv_update]
      exact coordDeriv_affine_scale
        (hreg.vel_diff n m (Function.update i l k) l t ht xv hxv xt hxt) k
  · rw [satisfiesMPCCont2_iff]; rintro n m hn i a l hal t' ⟨t, ht, rfl⟩ xv' hxv' xt' hxt'
    rcases exists_preimage_pair p.aSx p.ax hxv' hxt' with ⟨xv, xt, hxv, hxt, rfl, rfl⟩
    rw [← mul_zero (Real.exp (((n : ℝ) + 1) * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) *
        Real.exp (-p.aSx)), ← (satisfiesMPCCont2_iff.mp hc2) n m hn i a l hal t ht xv hxv xt hxt,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [mpcTransform_I, exp_neg_mul_exp, mpc_inv_const, mpc_inv_update]
      exact coordDeriv_affine_scale
        (hreg.press_diff n m (Function.update i l k) a l t ht xv hxv xt hxt) k

/-- **Main MPC symmetry invariance theorem**: under `(nu = 0 ∨ p.aSt = 2 * p.aSx)`,
`(alpha = 0 ∨ p.aSt = 2 * p.aSx)`, and `IsRegularMPC M`, `mpcTransform p` is a symmetry. -/
theorem isMPCSolution_mpcTransform {nu alpha : ℝ} (p : MPCGroupParams)
    (hν : nu = 0 ∨ p.aSt = 2 * p.aSx) (hα : alpha = 0 ∨ p.aSt = 2 * p.aSx)
    {M : MPCHierarchy} {TSet : Set ℝ} {XSet : Set Vec3} (hreg : IsRegularMPC M TSet XSet) :
    IsMPCSolution M nu alpha TSet XSet ↔
      IsMPCSolution (mpcTransform p M) nu alpha
        ((fun t ↦ Real.exp p.aSt * t) '' TSet) ((fun x ↦ Real.exp p.aSx • x + p.ax) '' XSet) := by
  refine ⟨isMPCSolution_mpcTransform_fwd p hν hα hreg, fun hsol' ↦ ?_⟩
  have hback := isMPCSolution_mpcTransform_fwd p.inv
    (hν.imp id fun h ↦ by simp only [MPCGroupParams.inv]; linarith)
    (hα.imp id fun h ↦ by simp only [MPCGroupParams.inv]; linarith) (hreg.mpcTransform p) hsol'
  rwa [mpcTransform_inv_left,
    show (fun t ↦ Real.exp p.inv.aSt * t) '' ((fun t ↦ Real.exp p.aSt * t) '' TSet) = TSet by
      ext t; simp [MPCGroupParams.inv, exp_neg_mul_exp],
    show (fun x ↦ Real.exp p.inv.aSx • x + p.inv.ax) ''
        ((fun x ↦ Real.exp p.aSx • x + p.ax) '' XSet) = XSet by
      ext x; simp [MPCGroupParams.inv, smul_add, exp_neg_smul_exp, add_neg_cancel_right]] at hback

/-- **Inviscid MPC multi-parameter symmetry (`ν = 0, α = 0`)**. -/
theorem isMPCSolution_mpcTransform_inviscid (p : MPCGroupParams)
    {M : MPCHierarchy} {TSet : Set ℝ} {XSet : Set Vec3} (hreg : IsRegularMPC M TSet XSet) :
    IsMPCSolution M 0 0 TSet XSet ↔
      IsMPCSolution (mpcTransform p M) 0 0
        ((fun t ↦ Real.exp p.aSt * t) '' TSet) ((fun x ↦ Real.exp p.aSx • x + p.ax) '' XSet) :=
  isMPCSolution_mpcTransform p (Or.inl rfl) (Or.inl rfl) hreg

/-- **Viscous/diffusive MPC scaling symmetry** (`p.aSt = 2 * p.aSx`). -/
theorem isMPCSolution_mpcTransform_viscous {nu alpha : ℝ} (p : MPCGroupParams)
    (hpar : p.aSt = 2 * p.aSx) {M : MPCHierarchy} {TSet : Set ℝ} {XSet : Set Vec3}
    (hreg : IsRegularMPC M TSet XSet) :
    IsMPCSolution M nu alpha TSet XSet ↔
      IsMPCSolution (mpcTransform p M) nu alpha
        ((fun t ↦ Real.exp p.aSt * t) '' TSet) ((fun x ↦ Real.exp p.aSx • x + p.ax) '' XSet) :=
  isMPCSolution_mpcTransform p (Or.inr hpar) (Or.inr hpar) hreg

/-- Subgroup symmetry `\overline{T}_{Sx}` for inviscid/non-diffusive MPC equations. -/
theorem isMPCSolution_mpcScaleSpace (aSx : ℝ) {M : MPCHierarchy} {TSet : Set ℝ}
    {XSet : Set Vec3} (hreg : IsRegularMPC M TSet XSet) :
    IsMPCSolution M 0 0 TSet XSet ↔ IsMPCSolution (mpcTransform (mpcScaleSpace aSx) M) 0 0
      TSet ((fun x ↦ Real.exp aSx • x) '' XSet) := by
  simpa [mpcScaleSpace] using isMPCSolution_mpcTransform_inviscid (mpcScaleSpace aSx) hreg

/-- Subgroup symmetry `\overline{T}_{St}` for inviscid/non-diffusive MPC equations. -/
theorem isMPCSolution_mpcScaleTime (aSt : ℝ) {M : MPCHierarchy} {TSet : Set ℝ}
    {XSet : Set Vec3} (hreg : IsRegularMPC M TSet XSet) :
    IsMPCSolution M 0 0 TSet XSet ↔ IsMPCSolution (mpcTransform (mpcScaleTime aSt) M) 0 0
      ((fun t ↦ Real.exp aSt * t) '' TSet) XSet := by
  simpa [mpcScaleTime] using isMPCSolution_mpcTransform_inviscid (mpcScaleTime aSt) hreg

/-- Subgroup symmetry `\overline{T}_{S\Theta}` for arbitrary viscosity and diffusivity. -/
theorem isMPCSolution_mpcScaleTemp {nu alpha : ℝ} (aTheta : ℝ) {M : MPCHierarchy}
    {TSet : Set ℝ} {XSet : Set Vec3} (hreg : IsRegularMPC M TSet XSet) :
    IsMPCSolution M nu alpha TSet XSet ↔
      IsMPCSolution (mpcTransform (mpcScaleTemp aTheta) M) nu alpha TSet XSet := by
  simpa [mpcScaleTemp] using isMPCSolution_mpcTransform_viscous (nu := nu) (alpha := alpha)
    (mpcScaleTemp aTheta) (by simp [mpcScaleTemp]) hreg

/-- Statistical scaling symmetry `\overline{T}_{Ss}` for arbitrary viscosity and diffusivity. -/
theorem isMPCSolution_mpcScaleStat {nu alpha : ℝ} (aSs : ℝ) {M : MPCHierarchy}
    {TSet : Set ℝ} {XSet : Set Vec3} (hreg : IsRegularMPC M TSet XSet) :
    IsMPCSolution M nu alpha TSet XSet ↔
      IsMPCSolution (mpcTransform (mpcScaleStat aSs) M) nu alpha TSet XSet := by
  simpa [mpcScaleStat] using isMPCSolution_mpcTransform_viscous (nu := nu) (alpha := alpha)
    (mpcScaleStat aSs) (by simp [mpcScaleStat]) hreg

/-- Moment translation symmetry `\overline{T}_{tra,H}` for arbitrary parameters. -/
theorem isMPCSolution_mpcTranslateStat {nu alpha : ℝ}
    (aH : (n m : ℕ) → (Fin n → Fin 3) → ℝ) (aI : (n m : ℕ) → Fin n → (Fin n → Fin 3) → ℝ)
    {M : MPCHierarchy} {TSet : Set ℝ} {XSet : Set Vec3} (hreg : IsRegularMPC M TSet XSet) :
    IsMPCSolution M nu alpha TSet XSet ↔
      IsMPCSolution (mpcTransform (mpcTranslateStat aH aI) M) nu alpha TSet XSet := by
  simpa [mpcTranslateStat] using isMPCSolution_mpcTransform_viscous (nu := nu) (alpha := alpha)
    (mpcTranslateStat aH aI) (by simp [mpcTranslateStat]) hreg

/-- Spatial translation symmetry `\overline{T}_{tra,x}` for arbitrary parameters. -/
theorem isMPCSolution_mpcTranslateSpace {nu alpha : ℝ} (ax : Vec3)
    {M : MPCHierarchy} {TSet : Set ℝ} {XSet : Set Vec3} (hreg : IsRegularMPC M TSet XSet) :
    IsMPCSolution M nu alpha TSet XSet ↔
      IsMPCSolution (mpcTransform (mpcTranslateSpace ax) M) nu alpha
        TSet ((fun x ↦ x + ax) '' XSet) := by
  simpa [mpcTranslateSpace] using isMPCSolution_mpcTransform_viscous (nu := nu) (alpha := alpha)
    (mpcTranslateSpace ax) (by simp [mpcTranslateSpace]) hreg

/-- **Viscous and thermal-diffusive symmetry breaking in the MPC hierarchy**. -/
theorem not_isMPCSolution_mpcTransform_of_viscous {nu alpha : ℝ} (p : MPCGroupParams)
    (hbreak : p.aSt ≠ 2 * p.aSx) {M : MPCHierarchy} {TSet : Set ℝ} {XSet : Set Vec3}
    (hreg : IsRegularMPC M TSet XSet) (hsol : IsMPCSolution M nu alpha TSet XSet)
    {n m : ℕ} {i : Fin n → Fin 3} {t : ℝ} (ht : t ∈ TSet)
    {xv : Fin n → Vec3} (hxv : ∀ c, xv c ∈ XSet) {xt : Fin m → Vec3} (hxt : ∀ d, xt d ∈ XSet)
    (hlap : nu * (∑ a : Fin n, Δ (fun z ↦ M.H n m i t (Function.update xv a z) xt) (xv a)) +
        alpha * (∑ b : Fin m, Δ (fun z ↦ M.H n m i t xv (Function.update xt b z)) (xt b)) ≠ 0) :
    ¬ IsMPCSolution (mpcTransform p M) nu alpha
        ((fun s ↦ Real.exp p.aSt * s) '' TSet) ((fun x ↦ Real.exp p.aSx • x + p.ax) '' XSet) := by
  intro hsol'
  have heq := (satisfiesMPCEq_iff.mp (isMPCSolution_iff.mp hsol').1) n m i (Real.exp p.aSt * t)
    ⟨t, ht, rfl⟩ (fun c ↦ Real.exp p.aSx • xv c + p.ax) (fun c ↦ ⟨xv c, hxv c, rfl⟩)
    (fun d ↦ Real.exp p.aSx • xt d + p.ax) (fun d ↦ ⟨xt d, hxt d, rfl⟩)
  rw [mpcEq_transform_identity p hreg ht hxv hxt,
    (satisfiesMPCEq_iff.mp (isMPCSolution_iff.mp hsol).1) n m i t ht xv hxv xt hxt,
    mul_zero, zero_add] at heq
  exact hlap ((mul_eq_zero.mp heq).resolve_left
    (sub_ne_zero.mpr fun h ↦ hbreak (by linarith [Real.exp_eq_exp.mp h])))

/-- Non-vacuity witness for MPC viscous symmetry breaking using a quadratic `(1, 0)` moment. -/
theorem exists_mpc_viscous_symmetry_breaking :
    ∃ M : MPCHierarchy, IsRegularMPC M univ univ ∧ IsMPCSolution M 1 0 univ univ ∧
      ¬ IsMPCSolution (mpcTransform (mpcScaleSpace 1) M) 1 0
          ((fun s ↦ Real.exp (0 : ℝ) * s) '' univ)
          ((fun x : Vec3 ↦ Real.exp (1 : ℝ) • x + 0) '' univ) := by
  let L₁ : Vec3 →L[ℝ] ℝ :=
    { toFun := fun y ↦ y 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1 }
  have hL1_s (k : Fin 3) : L₁ (single k 1) = if k = 1 then 1 else 0 := by
    change (single k (1 : ℝ)).ofLp 1 = _; rw [PiLp.single_apply]; simp [eq_comm]
  let f : Vec3 → ℝ → ℝ := fun z s ↦ (L₁ z) ^ 2 + 2 * s
  let M : MPCHierarchy :=
    { H := fun n m i t xv _ ↦
        match n, m with | 1, 0 => if i 0 = 0 then f (xv 0) t else 0 | _, _ => 0
      I := fun _ _ _ _ _ _ ↦ 0 }
  have hf_fd (s z) : fderiv ℝ (fun y ↦ f y s) z = (2 * L₁ z) • L₁ := by
    simpa [f, nsmul_eq_mul] using ((L₁.hasFDerivAt.pow 2).add_const (2 * s)).fderiv
  have hf_lap (s z) : Δ (fun y ↦ f y s) z = 2 := by
    have hc (k : Fin 3) : coordSecondDeriv (fun y ↦ f y s) k z = if k = 1 then 2 else 0 := by
      rw [coordSecondDeriv_apply, show (fun y ↦ fderiv ℝ (fun w ↦ f w s) y (single k 1)) =
          fun y ↦ if k = 1 then 2 * L₁ y else 0 from funext fun y ↦ by
        rw [hf_fd, smul_apply, smul_eq_mul, hL1_s k]; split_ifs <;> simp]
      split_ifs with hk
      · subst hk; rw [(L₁.hasFDerivAt.const_mul 2).fderiv, smul_apply, smul_eq_mul, hL1_s 1]
        norm_num
      · simp
    rw [laplacian_eq_sum_coordSecondDeriv (by
        rw [show fderiv ℝ (fun y ↦ f y s) = fun y ↦ (2 * L₁ y) • L₁ from funext (hf_fd s)]
        exact (L₁.differentiableAt.const_mul 2).smul_const L₁),
      Fin.sum_univ_three, hc 0, hc 1, hc 2]
    norm_num
  have hreg : IsRegularMPC M univ univ := by
    refine ⟨?_, ?_, ?_, ?_, fun _ _ _ _ _ _ _ _ _ _ _ ↦ differentiableAt_const 0⟩
    · rintro (_ | _ | n) (_ | m) i t _ xv _ xt _ <;> simp only [M] <;>
        try exact differentiableAt_const 0
      split_ifs <;> [exact (differentiableAt_const _).add (differentiableAt_id.const_mul 2);
        exact differentiableAt_const 0]
    · rintro (_ | _ | n) (_ | m) i a t _ xv _ xt _ <;> simp only [M] <;>
        try exact differentiableAt_const 0
      split_ifs <;> [simpa only [Fin.eq_zero a, Function.update_self] using
          (show DifferentiableAt ℝ (fun y ↦ f y t) (xv 0) from
            (L₁.differentiableAt.pow 2).add_const (2 * t));
        exact differentiableAt_const 0]
    · rintro (_ | n) m i a _ _ _ _ _ _ _ <;>
        [exact a.elim0; (simp only [M]; exact differentiableAt_const 0)]
    · rintro n (_ | m) i b _ _ _ _ _ _ _ <;>
        [exact b.elim0; (simp only [M]; exact differentiableAt_const 0)]
  have hsol : IsMPCSolution M 1 0 univ univ := by
    rw [isMPCSolution_iff]; refine ⟨?_, ?_, ?_⟩
    · rw [satisfiesMPCEq_iff]; rintro (_ | _ | n) (_ | m) i t _ xv _ xt _
      · simp [M]
      · simp [M, mpcTempTerm_apply]
      · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, mpcVelTerm_apply, M]
        split_ifs <;> try rw [show deriv (fun s ↦ f (xv 0) s) t = 2 by simp [f]]
        all_goals simp [hf_lap]
      all_goals simp [M, mpcVelTerm_apply, mpcTempTerm_apply]
    · rw [satisfiesMPCCont1_iff]; rintro (_ | _ | n) (_ | m) i l t _ xv _ xt _ <;>
        try exact l.elim0
      · rw [Fin.eq_zero l]; refine Finset.sum_eq_zero fun k _ ↦ ?_; fin_cases k <;>
          [simp [M, coordDeriv_apply, hf_fd, smul_apply, hL1_s 0]; simp [M]; simp [M]]
      all_goals simp [M]
    · rw [satisfiesMPCCont2_iff]; intro n m _ i a l _ t _ xv _ xt _; simp [M]
  have hbrk := not_isMPCSolution_mpcTransform_of_viscous (nu := 1) (alpha := 0)
    (mpcScaleSpace 1) (by simp [mpcScaleSpace]) hreg hsol (n := 1) (m := 0)
    (i := fun _ ↦ 0) (mem_univ 0) (fun _ ↦ mem_univ 0) (xt := Fin.elim0)
    (fun d ↦ d.elim0) (by simp [M, hf_lap])
  exact ⟨M, hreg, hsol, by simpa [mpcScaleSpace] using hbrk⟩

/-- Parameterized time flow `t*(ε) = exp (ε * a_{St}) * t`. -/
def mpcTimeFlow (p : MPCGroupParams) (t ε : ℝ) : ℝ := Real.exp (ε * p.aSt) * t

/-- Definitional formula for `mpcTimeFlow`. -/
lemma mpcTimeFlow_def (p : MPCGroupParams) (t : ℝ) :
    mpcTimeFlow p t = fun ε ↦ Real.exp (ε * p.aSt) * t := by rfl

/-- Parameterized spatial flow `x*(ε) = exp (ε * a_{Sx}) • x + ε • a_x`. -/
def mpcSpaceFlow (p : MPCGroupParams) (x : Vec3) (ε : ℝ) : Vec3 :=
  Real.exp (ε * p.aSx) • x + ε • p.ax

/-- Definitional formula for `mpcSpaceFlow`. -/
lemma mpcSpaceFlow_def (p : MPCGroupParams) (x : Vec3) :
    mpcSpaceFlow p x = fun ε ↦ Real.exp (ε * p.aSx) • x + ε • p.ax := by rfl

/-- Parameterized `H`-moment flow `H*(ε)`. -/
def mpcHValFlow (p : MPCGroupParams) (n m : ℕ) (i : Fin n → Fin 3) (hVal ε : ℝ) : ℝ :=
  Real.exp (ε * (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs)) * hVal + ε * p.aH n m i

/-- Definitional formula for `mpcHValFlow`. -/
lemma mpcHValFlow_def (p : MPCGroupParams) (n m : ℕ) (i : Fin n → Fin 3) (hVal : ℝ) :
    mpcHValFlow p n m i hVal = fun ε ↦ Real.exp
      (ε * (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs)) * hVal + ε * p.aH n m i := by rfl

/-- Parameterized `I`-moment flow `I*(ε)`. -/
def mpcIValFlow (p : MPCGroupParams) (n m : ℕ) (a : Fin n) (i : Fin n → Fin 3)
    (iVal ε : ℝ) : ℝ :=
  Real.exp (ε * (((n : ℝ) + 1) * (p.aSx - p.aSt) + m * p.aTheta + p.aSs)) * iVal +
    ε * p.aI n m a i

/-- Definitional formula for `mpcIValFlow`. -/
lemma mpcIValFlow_def (p : MPCGroupParams) (n m : ℕ) (a : Fin n) (i : Fin n → Fin 3)
    (iVal : ℝ) : mpcIValFlow p n m a i iVal = fun ε ↦ Real.exp
      (ε * (((n : ℝ) + 1) * (p.aSx - p.aSt) + m * p.aTheta + p.aSs)) * iVal +
        ε * p.aI n m a i := by rfl

/-- Infinitesimal generator `\xi_t = a_{St} t`. -/
def mpcInfinitesimalTime (p : MPCGroupParams) (t : ℝ) : ℝ := p.aSt * t

/-- Evaluation formula for `mpcInfinitesimalTime`. -/
@[simp, grind =] lemma mpcInfinitesimalTime_apply (p : MPCGroupParams) (t : ℝ) :
    mpcInfinitesimalTime p t = p.aSt * t := by rfl

/-- Infinitesimal generator `\xi_x = a_{Sx} x + a_x`. -/
def mpcInfinitesimalSpace (p : MPCGroupParams) (x : Vec3) : Vec3 := p.aSx • x + p.ax

/-- Evaluation formula for `mpcInfinitesimalSpace`. -/
@[simp, grind =] lemma mpcInfinitesimalSpace_apply (p : MPCGroupParams) (x : Vec3) :
    mpcInfinitesimalSpace p x = p.aSx • x + p.ax := by rfl

/-- Infinitesimal generator `\eta_H`. -/
def mpcInfinitesimalH (p : MPCGroupParams) (n m : ℕ) (i : Fin n → Fin 3) (hVal : ℝ) : ℝ :=
  (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) * hVal + p.aH n m i

/-- Evaluation formula for `mpcInfinitesimalH`. -/
@[simp, grind =] lemma mpcInfinitesimalH_apply (p : MPCGroupParams) (n m : ℕ)
    (i : Fin n → Fin 3) (hVal : ℝ) : mpcInfinitesimalH p n m i hVal =
      (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) * hVal + p.aH n m i := by rfl

/-- Infinitesimal generator `\eta_I`. -/
def mpcInfinitesimalI (p : MPCGroupParams) (n m : ℕ) (a : Fin n) (i : Fin n → Fin 3)
    (iVal : ℝ) : ℝ :=
  (((n : ℝ) + 1) * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) * iVal + p.aI n m a i

/-- Evaluation formula for `mpcInfinitesimalI`. -/
@[simp, grind =] lemma mpcInfinitesimalI_apply (p : MPCGroupParams) (n m : ℕ) (a : Fin n)
    (i : Fin n → Fin 3) (iVal : ℝ) : mpcInfinitesimalI p n m a i iVal =
      (((n : ℝ) + 1) * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) * iVal + p.aI n m a i := by rfl

/-- Evaluating `mpcTransform (p.smul ε) M` on flows yields `mpcHValFlow` and `mpcIValFlow`. -/
theorem mpcTransform_smul_eval (p : MPCGroupParams) (M : MPCHierarchy) (ε t : ℝ)
    (n m : ℕ) (i : Fin n → Fin 3) (xv : Fin n → Vec3) (xt : Fin m → Vec3) :
    (mpcTransform (p.smul ε) M).H n m i (mpcTimeFlow p t ε)
        (fun c ↦ mpcSpaceFlow p (xv c) ε) (fun d ↦ mpcSpaceFlow p (xt d) ε) =
      mpcHValFlow p n m i (M.H n m i t xv xt) ε ∧
    ∀ a : Fin n,
      (mpcTransform (p.smul ε) M).I n m a i (mpcTimeFlow p t ε)
          (fun c ↦ mpcSpaceFlow p (xv c) ε) (fun d ↦ mpcSpaceFlow p (xt d) ε) =
        mpcIValFlow p n m a i (M.I n m a i t xv xt) ε := by
  simp only [mpcTransform_H, mpcTransform_I, MPCGroupParams.smul, mpcTimeFlow, mpcSpaceFlow,
    mpcHValFlow, mpcIValFlow, exp_neg_mul_exp, mpc_inv_const,
    show (n : ℝ) * (ε * p.aSx - ε * p.aSt) + m * (ε * p.aTheta) + ε * p.aSs =
      ε * (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) by ring,
    show ((n : ℝ) + 1) * (ε * p.aSx - ε * p.aSt) + m * (ε * p.aTheta) + ε * p.aSs =
      ε * (((n : ℝ) + 1) * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) by ring]
  exact ⟨trivial, fun _ ↦ trivial⟩

private lemma hasDerivAt_exp_add_lin (c v a : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ Real.exp (ε * c) * v + ε * a) (c * v + a) 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const c).exp.mul_const v).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const a)

/-- **Infinitesimal generator derivatives**: `ε = 0` derivatives give the MPC infinitesimals. -/
theorem mpcInfinitesimal_eq_deriv (p : MPCGroupParams) (t : ℝ) (x : Vec3)
    (n m : ℕ) (i : Fin n → Fin 3) (hVal iVal : ℝ) :
    HasDerivAt (mpcTimeFlow p t) (mpcInfinitesimalTime p t) 0 ∧
    deriv (mpcTimeFlow p t) 0 = mpcInfinitesimalTime p t ∧
    HasDerivAt (mpcSpaceFlow p x) (mpcInfinitesimalSpace p x) 0 ∧
    deriv (mpcSpaceFlow p x) 0 = mpcInfinitesimalSpace p x ∧
    HasDerivAt (mpcHValFlow p n m i hVal) (mpcInfinitesimalH p n m i hVal) 0 ∧
    deriv (mpcHValFlow p n m i hVal) 0 = mpcInfinitesimalH p n m i hVal ∧
    ∀ a : Fin n,
      HasDerivAt (mpcIValFlow p n m a i iVal) (mpcInfinitesimalI p n m a i iVal) 0 ∧
      deriv (mpcIValFlow p n m a i iVal) 0 = mpcInfinitesimalI p n m a i iVal := by
  have ht : HasDerivAt (mpcTimeFlow p t) (mpcInfinitesimalTime p t) 0 := by
    rw [mpcTimeFlow_def, mpcInfinitesimalTime_apply]; simpa using hasDerivAt_exp_add_lin p.aSt t 0
  have hx : HasDerivAt (mpcSpaceFlow p x) (mpcInfinitesimalSpace p x) 0 := by
    rw [mpcSpaceFlow_def, mpcInfinitesimalSpace_apply]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const p.aSx).exp.smul_const x).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const p.ax)
  have hh : HasDerivAt (mpcHValFlow p n m i hVal) (mpcInfinitesimalH p n m i hVal) 0 := by
    rw [mpcHValFlow_def, mpcInfinitesimalH_apply]; exact hasDerivAt_exp_add_lin _ hVal _
  refine ⟨ht, ht.deriv, hx, hx.deriv, hh, hh.deriv, fun a ↦ ?_⟩
  have hi : HasDerivAt (mpcIValFlow p n m a i iVal) (mpcInfinitesimalI p n m a i iVal) 0 := by
    rw [mpcIValFlow_def, mpcInfinitesimalI_apply]; exact hasDerivAt_exp_add_lin _ iVal _
  exact ⟨hi, hi.deriv⟩

end MPCLieSymmetries

end Papers.arxiv_2401_16047

end
